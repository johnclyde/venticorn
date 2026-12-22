// Modified for Venticorn.

use crate::acorn_type::{AcornType, TypeParam};
use crate::acorn_value::AcornValue;
use crate::binding_map::BindingMap;
use crate::block::{Block, Node, NodeCursor};
use crate::compilation;
use crate::fact::{DefinitionFact, Fact};
use crate::module::ModuleId;
use crate::names::{GlobalName, LocalName};
use crate::project::Project;
use crate::proof_step::Truthiness;
use crate::proposition::Proposition;
use crate::source::Source;
use crate::statement::Statement;
use crate::token::{Token, TokenIter};
use crate::token_map::{TokenInfo, TokenMap};
use std::collections::{BTreeSet, HashSet};
use tower_lsp::lsp_types::{CompletionItem, Position, Range};

#[derive(Default)]
struct PendingDocs {
    last_line: Option<u32>,
    text: String,
}

impl PendingDocs {
    fn push(&mut self, line: u32, text: &str) {
        if self.last_line.and_then(|n| n.checked_add(1)) == Some(line) {
            self.text.push('\n');
        } else {
            self.text.clear();
        }
        self.text.push_str(text);
        self.last_line = Some(line);
    }

    fn take(&mut self, line: u32) -> Option<String> {
        let pending = std::mem::take(self);
        (pending.last_line.and_then(|n| n.checked_add(1)) == Some(line)
            && !pending.text.trim().is_empty())
        .then_some(pending.text)
    }
}

/// Each line has a LineType, to handle line-based user interface.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LineType {
    /// Only used within subenvironments.
    /// The line relates to the block, but is outside the opening brace for this block.
    Opening,

    /// This line corresponds to a node inside the environment.
    /// The usize is an index into the nodes array.
    /// If the node represents a block, this line should also have a line type in the
    /// subenvironment within the block.
    Node(usize),

    /// Either only whitespace is here, or a comment.
    Empty,

    /// Lines with other sorts of statements besides prop statements.
    Other,

    /// Only used within subenvironments.
    /// The line has the closing brace for this block.
    Closing,
}

/// The Environment takes Statements as input and processes them.
/// It does not prove anything directly, but it is responsible for determining which
/// things need to be proved, and which statements are usable in which proofs.
/// It creates subenvironments for nested blocks.
/// It does not have to be efficient enough to run in the inner loop of the prover.
pub struct Environment {
    pub module_id: ModuleId,

    /// What all the names mean in this environment
    pub bindings: BindingMap,

    /// The nodes structure is fundamentally linear.
    /// Each node depends only on the nodes before it.
    pub nodes: Vec<Node>,

    // Source locations belong to this scope and must not follow cloned bindings.
    module_docs: String,
    in_preamble: bool,
    pending_docs: PendingDocs,
    token_map: TokenMap<TokenInfo>,

    /// Whether a plain "false" is anywhere in this environment.
    /// This indicates that the environment is supposed to have contradictory facts.
    pub includes_explicit_false: bool,

    /// For the base environment, first_line is zero.
    /// first_line is usually nonzero when the environment is a subenvironment.
    /// line_types[0] corresponds to first_line in the source document.
    first_line: u32,
    line_types: Vec<LineType>,

    /// Implicit blocks aren't written in the code; they are created for theorems that
    /// the user has asserted without proof.
    pub implicit: bool,

    /// Whether this environment is at the top level of a module.
    pub top_level: bool,

    /// Actual lexical block depth; staging a declaration does not create a new scope.
    pub depth: u32,
}

impl Environment {
    pub fn new(module_id: ModuleId) -> Self {
        Environment {
            module_id,
            bindings: BindingMap::new(module_id),
            nodes: Vec::new(),
            token_map: TokenMap::default(),
            module_docs: String::new(),
            in_preamble: true,
            pending_docs: PendingDocs::default(),
            includes_explicit_false: false,
            first_line: 0,
            line_types: Vec::new(),
            implicit: false,
            top_level: true,
            depth: 0,
        }
    }

    /// Create a child environment.
    pub fn child(&self, first_line: u32, implicit: bool) -> Self {
        Environment {
            module_id: self.module_id,
            bindings: self.bindings.clone(),
            nodes: Vec::new(),
            token_map: TokenMap::default(),
            module_docs: String::new(),
            in_preamble: false,
            pending_docs: PendingDocs::default(),
            includes_explicit_false: false,
            first_line,
            line_types: Vec::new(),
            implicit,
            top_level: false,
            depth: self.depth + 1,
        }
    }

    /// Look up a reference in this scope using zero-based UTF-16 coordinates.
    pub fn get_token_info(&self, line: u32, character: u32) -> Option<&TokenInfo> {
        self.token_map
            .get(Position::new(line, character))
            .map(|(_, info)| info)
    }

    /// Return the scope that evaluated the token and its exact UTF-16 span.
    /// A header may belong to the enclosing scope on a line shared with a proof.
    pub(crate) fn find_token(&self, pos: Position) -> Option<(&Environment, Range, &TokenInfo)> {
        if let Some(found) = self
            .env_for_line_step(pos.line)
            .and_then(|env| env.find_token(pos))
        {
            return Some(found);
        }
        self.token_map
            .get(pos)
            .map(|(range, info)| (self, range, info))
    }

    pub(crate) fn module_docs(&self) -> Option<&str> {
        if self.in_preamble && !self.pending_docs.text.is_empty() {
            return Some(&self.pending_docs.text);
        }
        (!self.module_docs.is_empty()).then_some(self.module_docs.as_str())
    }

    fn next_line(&self) -> u32 {
        self.line_types.len() as u32 + self.first_line
    }

    pub fn first_line(&self) -> u32 {
        self.first_line
    }

    pub fn last_line(&self) -> u32 {
        self.next_line() - 1
    }

    /// Add line types for the given range, inserting empties as needed.
    /// If the line already has a type, do nothing.
    pub fn add_line_types(&mut self, line_type: LineType, first: u32, last: u32) {
        while self.next_line() < first {
            self.line_types.push(LineType::Empty);
        }
        while self.next_line() <= last {
            self.line_types.push(line_type);
        }
    }

    fn add_other_lines(&mut self, statement: &Statement) {
        self.add_line_types(
            LineType::Other,
            statement.first_line(),
            statement.last_line(),
        );
    }

    /// Associate a proof node with the source range that selects it.
    fn add_node_lines(&mut self, index: usize, range: &Range) {
        self.add_line_types(LineType::Node(index), range.start.line, range.end.line);
    }

    fn get_line_type(&self, line: u32) -> Option<LineType> {
        if line < self.first_line {
            return None;
        }
        let index = (line - self.first_line) as usize;
        if index < self.line_types.len() {
            Some(self.line_types[index])
        } else {
            None
        }
    }

    // Adds a node to the environment tree.
    // This also macro-expands theorem names into their definitions.
    // Ideally, that would happen during expression parsing.
    // However, it needs to work with templated theorems, which makes it tricky/hacky to do the
    // type inference.
    pub fn add_node(
        &mut self,
        project: &Project,
        structural: bool,
        proposition: Proposition,
        block: Option<Block>,
    ) -> usize {
        let node = Node::new(project, self, structural, proposition, block);
        self.push_node(node)
    }

    /// Insert a node after its construction and admission checks are complete.
    /// Returns its index in the environment.
    pub fn push_node(&mut self, node: Node) -> usize {
        self.nodes.push(node);
        self.nodes.len() - 1
    }

    /// Adds a proposition, or multiple propositions, to represent the definition of the provided
    /// constant.
    pub fn add_definition(&mut self, project: &Project, name: &str) {
        if let Some(stored) = self.bindings.stored_constant_name(name).cloned() {
            self.add_definition_named(project, &stored);
        }
    }

    pub fn add_definition_named(&mut self, project: &Project, name: &LocalName) {
        let Some((potential, definition)) = self.bindings.definition_entry(name) else {
            return;
        };
        let range = *self.bindings.definition_ranges.get(name).unwrap();
        let source = Source::constant_definition(
            self.module_id,
            range,
            self.depth,
            potential.clone().to_generic_value(),
            name.to_string(),
        );
        let definition = DefinitionFact::new(potential.clone(), definition.clone(), source)
            .expect("a validated declaration must have a consistent defining equation");
        self.push_node(Node::definition(project, self, definition));
    }

    // Compatibility entry points retain the existing public signatures.
    pub fn add_identity(&mut self, project: &Project, name: &str) {
        self.add_definition(project, name);
    }

    pub fn add_identity_named(&mut self, project: &Project, name: &LocalName) {
        self.add_definition_named(project, name);
    }

    pub fn add_identity_props(&mut self, project: &Project, name: &str) {
        self.add_identity(project, name);
    }

    pub fn add_identity_props_named(&mut self, project: &Project, name: &LocalName) {
        self.add_identity_named(project, name);
    }

    /// Store a validated declaration, its source range, and its defining equations.
    fn define_constant(
        &mut self,
        project: &Project,
        name: LocalName,
        params: Vec<TypeParam>,
        constant_type: AcornType,
        definition: Option<AcornValue>,
        range: Range,
    ) {
        self.bindings.insert_declaration(
            GlobalName::new(self.module_id, name.clone()),
            params,
            constant_type,
            definition,
            None,
        );
        self.bindings.definition_ranges.insert(name.clone(), range);
        self.add_definition_named(project, &name);
    }

    pub fn get_definition(&self, name: &str) -> Option<&AcornValue> {
        self.bindings.get_definition(name)
    }

    pub fn get_definition_named(&self, name: &LocalName) -> Option<&AcornValue> {
        self.bindings.get_definition_named(name)
    }

    /// Return the proof scope of a named theorem declared in this environment.
    /// Axioms and citations have no proof block. An empty block still has bindings.
    pub fn get_bindings(&self, theorem_name: &str) -> Option<&BindingMap> {
        self.nodes.iter().find_map(|node| {
            let (name, _) = node.as_theorem()?;
            if name != theorem_name {
                return None;
            }
            Some(&node.get_block()?.env.bindings)
        })
    }

    pub fn get_theorem_claim(&self, name: &str) -> Option<AcornValue> {
        self.nodes.iter().find_map(|node| {
            let (theorem_name, value) = node.as_theorem()?;
            (theorem_name == name).then(|| value.clone())
        })
    }

    fn env_for_line_step(&self, line: u32) -> Option<&Environment> {
        let LineType::Node(index) = self.get_line_type(line)? else {
            return None;
        };
        self.nodes[index].get_block().map(|block| &block.env)
    }

    /// Find the innermost proof environment containing this saved source line.
    pub fn env_for_line(&self, line: u32) -> &Environment {
        let mut scope = self;
        while let Some(child) = scope.env_for_line_step(line) {
            // A completion after the closing brace belongs to the parent.
            if child.get_line_type(line) == Some(LineType::Closing) {
                break;
            }
            scope = child;
        }
        scope
    }

    pub fn get_completions(
        &self,
        project: &Project,
        line: u32,
        prefix: &str,
    ) -> Option<Vec<CompletionItem>> {
        self.bindings
            .get_completions_visible(project, prefix, false, &|name| {
                // The spelling index returns the actual inserted constant key.
                // Types and modules have explicitly unqualified range entries.
                let unqualified;
                let key = if let Some(stored) = self.bindings.stored_constant_name(name) {
                    stored
                } else {
                    unqualified = LocalName::unqualified(name);
                    &unqualified
                };
                self.bindings
                    .definition_ranges
                    .get(key)
                    .map_or(true, |range| range.start.line <= line)
            })
    }

    /// Parse these tokens and add them to the environment.
    /// The project resolves imports and other referenced modules.
    pub fn add_tokens(
        &mut self,
        project: &mut Project,
        tokens: Vec<Token>,
    ) -> compilation::Result<()> {
        let mut tokens = TokenIter::new(tokens);
        loop {
            match Statement::parse(&mut tokens, false) {
                Ok((Some(statement), _)) => {
                    if let Err(e) = self.add_statement(project, &statement) {
                        return Err(e);
                    }
                }
                Ok((None, _)) => return Ok(()),
                Err(e) => {
                    self.pending_docs = PendingDocs::default();
                    return Err(e);
                }
            }
        }
    }

    // Every module imported anywhere in this file contributes to proof identity,
    // including imports local to a nested proof. This inventory does not grant
    // any fact visibility outside the lexical scope of its import.
    pub(crate) fn proof_dependencies(&self) -> Vec<ModuleId> {
        fn collect(env: &Environment, dependencies: &mut BTreeSet<ModuleId>) {
            dependencies.extend(env.bindings.direct_dependencies());
            for node in &env.nodes {
                if let Some(block) = node.get_block() {
                    collect(&block.env, dependencies);
                }
            }
        }
        let mut dependencies = BTreeSet::new();
        collect(self, &mut dependencies);
        dependencies.into_iter().collect()
    }

    // Get all facts that this environment exports.
    // Compatibility names for callers collecting cross-module facts.
    pub fn exported_facts(&self) -> Vec<Fact> {
        self.importable_facts()
    }

    pub fn exported_facts_filtered(&self, filter: Option<&HashSet<String>>) -> Vec<Fact> {
        self.importable_facts_filtered(filter)
    }

    pub fn importable_facts(&self) -> Vec<Fact> {
        self.importable_facts_filtered(None)
    }

    // All principles with a selected source remain available, including several
    // facts generated from one datatype member. Anonymous facts use their line ID.
    pub fn importable_facts_filtered(&self, filter: Option<&HashSet<String>>) -> Vec<Fact> {
        assert!(self.top_level);
        let mut facts = vec![];
        for node in &self.nodes {
            if !node.importable() {
                continue;
            }
            if filter
                .is_some_and(|names| !node.source_name().is_some_and(|name| names.contains(&name)))
            {
                continue;
            }
            if let Some(fact) = node.get_fact_with_truthiness(Truthiness::Factual) {
                facts.push(fact);
            }
        }
        facts
    }

    /// Returns a NodeCursor for all nodes that correspond to a goal within this environment,
    /// or subenvironments, recursively.
    /// The order is "proving order", ie the goals inside the block are listed before the
    /// root goal of a block.
    pub fn iter_goals(&self) -> impl Iterator<Item = NodeCursor> {
        let mut answer = vec![];
        for i in 0..self.nodes.len() {
            let mut cursor = NodeCursor::new(self, i);
            cursor.find_goals(&mut answer);
        }
        answer.into_iter()
    }

    // Compatibility alias: this lookup has always used the displayed description.
    pub fn get_node_by_name(&self, name: &str) -> NodeCursor {
        self.get_node_by_description(name)
    }

    /// Testing helper, not a stable source-identity lookup.
    pub fn get_node_by_description(&self, description: &str) -> NodeCursor {
        let mut descriptions = Vec::new();
        for node in self.iter_goals() {
            let context = node.goal_context().unwrap();
            if context.description() == description {
                return node;
            }
            descriptions.push(context.name);
        }

        panic!(
            "no context found for {} in:\n{}\n",
            description,
            descriptions.join("\n")
        );
    }

    /// Returns the path to a given zero-based line.
    /// This is a UI heuristic.
    /// Either returns a path to a proposition, or an error message explaining why this
    /// line is unusable.
    /// Error messages use one-based line numbers.
    pub fn path_for_line(&self, line: u32) -> Result<Vec<usize>, String> {
        let mut path = vec![];
        let mut block: Option<&Block> = None;
        let mut env = self;
        loop {
            match env.get_line_type(line) {
                Some(LineType::Node(i)) => {
                    path.push(i);
                    let node = &env.nodes[i];
                    if node.is_axiom() {
                        return Err(format!("line {} is an axiom", line + 1));
                    }
                    match node.get_block() {
                        Some(b) => {
                            block = Some(b);
                            env = &b.env;
                            continue;
                        }
                        None => {
                            return Ok(path);
                        }
                    }
                }
                Some(LineType::Opening) | Some(LineType::Closing) => match block {
                    Some(block) => {
                        if block.goal.is_none() {
                            return Err(format!("no claim for block at line {}", line + 1));
                        }
                        return Ok(path);
                    }
                    None => return Err(format!("brace but no block, line {}", line + 1)),
                },
                Some(LineType::Other) => return Err(format!("line {} is not a prop", line + 1)),
                None => return Err(format!("line {} is out of range", line + 1)),
                Some(LineType::Empty) => {
                    // We let the user insert a proof in an area by clicking on an empty
                    // line where the proof would go.
                    // To find the statement we're proving, we "slide" into the next prop.
                    let mut slide = line;
                    loop {
                        slide += 1;
                        match env.get_line_type(slide) {
                            Some(LineType::Node(i)) => {
                                let node = &env.nodes[i];
                                if node.is_axiom() {
                                    return Err(format!("slide to axiom, line {}", slide + 1));
                                }
                                if node.get_block().is_none() {
                                    path.push(i);
                                    return Ok(path);
                                }
                                // We can't slide into a block, because the proof would be
                                // inserted into the block, rather than here.
                                return Err(format!("blocked slide {} -> {}", line + 1, slide + 1));
                            }
                            Some(LineType::Empty) => {
                                // Keep sliding
                                continue;
                            }
                            Some(LineType::Closing) => {
                                // Sliding into the end of our block is okay
                                match block {
                                    Some(block) => {
                                        if block.goal.is_none() {
                                            return Err("slide to end but no claim".to_string());
                                        }
                                        return Ok(path);
                                    }
                                    None => {
                                        return Err(format!(
                                            "close brace but no block, line {}",
                                            slide + 1
                                        ))
                                    }
                                }
                            }
                            Some(LineType::Opening) => {
                                return Err(format!("slide to open brace, line {}", slide + 1));
                            }
                            Some(LineType::Other) => {
                                return Err(format!("slide to non-prop {}", slide + 1));
                            }
                            None => return Err(format!("slide to end, line {}", slide + 1)),
                        }
                    }
                }
            }
        }
    }

    pub fn covers_line(&self, line: u32) -> bool {
        if line < self.first_line {
            return false;
        }
        if line >= self.next_line() {
            return false;
        }
        true
    }
}

mod add_statement;
mod test_support;

#[cfg(test)]
mod theorem_scope_tests;

#[cfg(test)]
mod definition_range_tests;

#[cfg(test)]
mod reference_tests;
