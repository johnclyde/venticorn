use crate::acorn_type::Class;
// Modified for Venticorn.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use tower_lsp::lsp_types::{CompletionItem, Position, Range};

use crate::acorn_type::{AcornType, PotentialType, TypeParam, Typeclass};
use crate::acorn_value::{AcornValue, BinaryOp};
use crate::atom::AtomId;
use crate::binding_map::{BindingMap, PotentialValue, Stack, TypeclassCondition, TypeclassInfo};
use crate::block::{Block, BlockParams, Node, NodeCursor};
use crate::compilation::{self, Error, ErrorSource};
use crate::evaluator::Evaluator;
use crate::fact::{DefinitionFact, Fact};
use crate::module::ModuleId;
use crate::named_entity::NamedEntity;
use crate::names::{DefinedName, GlobalName, LocalName};
use crate::project::{ImportError, Project};
use crate::proof_step::Truthiness;
use crate::proposition::Proposition;
use crate::source::Source;
use crate::statement::{
    Body, ClassStatement, DefineStatement, LetStatement, Statement, StatementInfo,
    TypeclassStatement, VariableSatisfyStatement,
};
use crate::token::{Token, TokenIter, TokenType};
use crate::token_map::{TokenInfo, TokenMap};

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
    pending_docs: PendingDocs,
    token_map: TokenMap<TokenInfo>,

    /// The region in the source document where a name was defined
    definition_ranges: HashMap<LocalName, Range>,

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
            pending_docs: PendingDocs::default(),
            definition_ranges: HashMap::new(),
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
            pending_docs: PendingDocs::default(),
            definition_ranges: self.definition_ranges.clone(),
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
        let range = *self.definition_ranges.get(name).unwrap();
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
        self.definition_ranges.insert(name.clone(), range);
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
                self.definition_ranges
                    .get(key)
                    .map_or(true, |range| range.start.line <= line)
            })
    }

    /// Adds a conditional block to the environment.
    /// Takes the condition, the range to associate with the condition, the first line of
    /// the conditional block, and finally the body itself.
    /// If this is an "else" block, we pass in the claim from the "if" part of the block.
    /// This way, if the claim is the same, we can simplify by combining them when exported.
    /// Returns the last claim in the block, if we didn't have an if-claim to match against.
    fn add_conditional(
        &mut self,
        project: &mut Project,
        condition: AcornValue,
        range: Range,
        first_line: u32,
        last_line: u32,
        body: &Body,
        if_claim: Option<AcornValue>,
    ) -> compilation::Result<Option<AcornValue>> {
        if body.is_empty() {
            // Conditional blocks with an empty body can just be ignored
            return Ok(None);
        }
        let block = Block::new(
            project,
            &self,
            vec![],
            vec![],
            BlockParams::Conditional(&condition, range),
            first_line,
            last_line,
            Some(body),
        )?;
        let (outer_claim, claim_range) = block.externalize_last_claim(self, &body.right_brace)?;

        let matching_branches = if let Some(if_claim) = if_claim {
            if outer_claim == if_claim {
                true
            } else {
                false
            }
        } else {
            false
        };
        let (external_claim, last_claim) = if matching_branches {
            (outer_claim, None)
        } else {
            (
                AcornValue::Binary(
                    BinaryOp::Implies,
                    Box::new(condition),
                    Box::new(outer_claim.clone()),
                ),
                Some(outer_claim),
            )
        };
        let index = self.push_node(Node::new_block(
            project,
            self,
            block,
            Some(
                Proposition::monomorphic(
                    external_claim,
                    Source::anonymous(self.module_id, claim_range, self.depth),
                )
                .map_err(|error| body.right_brace.error(&error))?,
            ),
        ));
        self.add_line_types(
            LineType::Node(index),
            first_line,
            body.right_brace.line_number,
        );
        Ok(last_claim)
    }

    /// The implementation belongs to this module. Its target must match
    /// the canonical data declaration actually in scope here.
    fn declaration_identity(&self, name: DefinedName) -> Result<LocalName, &'static str> {
        if let DefinedName::Instance(instance) = &name {
            let target = &instance.class;
            if !matches!(self.bindings.get_type_for_name(&target.name),
                 Some(AcornType::Data(class, args)) if class == target && args.is_empty())
            {
                return Err("instance declaration target belongs to a different module");
            }
            return Ok(name.into_identity());
        }
        name.into_identity_in(self.module_id)
    }

    /// Adds a "let" statement to the environment, that may be within a class block.
    fn add_let_statement(
        &mut self,
        project: &Project,
        defined_name: DefinedName,
        class_params: &[TypeParam],
        ls: &LetStatement,
        range: Range,
    ) -> compilation::Result<()> {
        let constant_name = self
            .declaration_identity(defined_name)
            .map_err(|message| ls.name_token.error(message))?;
        if !class_params.is_empty() && ls.name_token.token_type == TokenType::Numeral {
            return Err(ls
                .name_token
                .error("numeric literals cannot have type parameters"));
        }
        if !constant_name.is_qualified() && ls.name_token.token_type == TokenType::Numeral {
            return Err(ls
                .name_token
                .error("numeric literals may not be defined outside of a class"));
        }
        if ls.name == "self" || ls.name == "new" || ls.name == "read" {
            return Err(ls.name_token.error(&format!(
                "'{}' is a reserved word. use a different name",
                ls.name
            )));
        }
        let name = constant_name.to_string();
        if self.bindings.constant_name_in_use(&constant_name) {
            return Err(ls.name_token.error(&format!(
                "constant name '{}' already defined in this scope",
                name
            )));
        }
        if ls.type_expr.is_none() && ls.value.is_axiom() {
            return Err(ls.value.error("axiom constants require an explicit type"));
        }
        if !ls.type_params.is_empty() {
            if self.depth > 0 || constant_name.is_qualified() {
                return Err(ls
                    .name_token
                    .error("parametrized constants may only be defined at the top level"));
            }
            if ls
                .type_params
                .iter()
                .any(|param| param.name.text() == ls.name)
            {
                return Err(ls
                    .name_token
                    .error("constant name conflicts with a type parameter"));
            }
            // A constant cannot refer to itself. Evaluate without a recursive function binding.
            let (params, value, ty) = if let Some(annotation) = &ls.type_expr {
                let (params, _, _, value, ty) = self.bindings.evaluate_scoped_with_tokens(
                    &ls.type_params,
                    &[],
                    Some(annotation),
                    &ls.value,
                    None,
                    None,
                    project,
                    Some(&mut self.token_map),
                )?;
                (params, value, ty)
            } else {
                let (params, value) = self.bindings.infer_constant(
                    &ls.type_params,
                    &ls.value,
                    project,
                    &mut self.token_map,
                )?;
                let ty = value.get_type();
                (params, Some(value), ty)
            };
            // Even a simple alias may have parameters that appear only in the declaration.
            self.define_constant(project, constant_name, params, ty, value, range);
            return Ok(());
        }
        let (acorn_type, value) = if let Some(annotation) = &ls.type_expr {
            let ty = self.evaluator(project).evaluate_type(annotation)?;
            let value = if ls.value.is_axiom() {
                None
            } else {
                Some(
                    self.evaluator(project)
                        .evaluate_value(&ls.value, Some(&ty))?,
                )
            };
            (ty, value)
        } else {
            let value = self.evaluator(project).evaluate_value(&ls.value, None)?;
            (value.get_type(), Some(value))
        };
        let type_source = ls.type_expr.as_ref().unwrap_or(&ls.value);
        if constant_name.is_qualified()
            && TokenType::from_magic_method_name(&ls.name).is_some()
            && !matches!(&acorn_type, AcornType::Function(_))
        {
            return Err(type_source.error("operator members must have a function type"));
        }
        if ls.name_token.token_type == TokenType::Numeral {
            // An instance member belongs to its concrete target. Its declared
            // signature is independently checked against the interface.
            let class_name = match &constant_name {
                LocalName::Attribute(owner, _) | LocalName::Instance(_, _, owner) => owner,
                LocalName::Unqualified(_) => {
                    return Err(ls
                        .name_token
                        .error("numeric literals must be class members"));
                }
            };
            if self.bindings.get_type_for_name(class_name) != Some(&acorn_type) {
                return Err(type_source.error("numeric class variables must be the class type"));
            }
        }
        // A direct alias of a closed constant needs no class arguments. Keep
        // all formals on real definitions, including phantom parameters.
        let closed_alias = value
            .as_ref()
            .is_some_and(|v| v.simple_constant_name().is_some() && !v.has_arbitrary());
        if !class_params.is_empty() && !closed_alias {
            let constant_type = acorn_type.genericize(class_params);
            let definition = value.map(|v| v.genericize(class_params));
            if constant_type.has_arbitrary()
                || definition.as_ref().is_some_and(AcornValue::has_arbitrary)
            {
                return Err(ls
                    .name_token
                    .error("generic member cannot capture arbitrary types"));
            }
            self.define_constant(
                project,
                constant_name,
                class_params.to_vec(),
                constant_type,
                definition,
                range,
            );
            return Ok(());
        }
        if let Some(value) = &value {
            if let Some(canonical_name) = value.simple_constant_name() {
                // 'let x = y' creates an alias for y, not a new constant.
                if matches!(&constant_name, LocalName::Instance(..)) {
                    self.bindings.add_checked_instance_alias(
                        &constant_name,
                        canonical_name.clone(),
                        PotentialValue::Resolved(value.clone()),
                    );
                } else {
                    self.bindings.add_alias_named(
                        &constant_name,
                        canonical_name.clone(),
                        PotentialValue::Resolved(value.clone()),
                    );
                }
                self.definition_ranges.insert(constant_name.clone(), range);
                return Ok(());
            }
        }

        self.define_constant(project, constant_name, vec![], acorn_type, value, range);
        Ok(())
    }

    /// Adds a "define" statement to the environment, that may be within a class block.
    fn add_define_statement(
        &mut self,
        project: &Project,
        defined_name: DefinedName,
        self_type: Option<&AcornType>,
        class_params: &[TypeParam],
        ds: &DefineStatement,
        range: Range,
    ) -> compilation::Result<()> {
        let allow_recursive_binding = defined_name.as_local().is_some();
        let constant_name = self
            .declaration_identity(defined_name)
            .map_err(|message| ds.name_token.error(message))?;
        if ds.name == "new" || ds.name == "self" {
            return Err(ds.name_token.error(&format!(
                "'{}' is a reserved word. use a different name",
                ds.name
            )));
        }
        if !class_params.is_empty() && !ds.type_params.is_empty() {
            return Err(ds.type_params[0]
                .error("generic class members cannot declare additional type parameters"));
        }
        match self_type {
            Some(AcornType::Data(..)) if constant_name.is_qualified() => {}
            None if !constant_name.is_qualified() => {}
            _ => return Err(ds.name_token.error("class type must be a data type")),
        }
        let name = constant_name.to_string();
        if self.bindings.constant_name_in_use(&constant_name) {
            return Err(ds.name_token.error(&format!(
                "function name '{}' already defined in this scope",
                name
            )));
        }

        if self_type.is_some() && ds.args.is_empty() {
            return Err(ds
                .name_token
                .error("a member function must have a 'self' argument"));
        }

        // Calculate the function value
        let (param_names, _, arg_types, unbound_value, value_type) =
            self.bindings.evaluate_scoped_with_tokens(
                &ds.type_params,
                &ds.args,
                Some(&ds.return_type),
                &ds.return_value,
                self_type,
                allow_recursive_binding.then_some(&constant_name),
                project,
                Some(&mut self.token_map),
            )?;

        if let Some(class_type) = self_type {
            if &arg_types[0] != class_type {
                return Err(ds.args[0].token().error("self must be the class type"));
            }

            if ds.name == "read" {
                if arg_types.len() != 2 || &arg_types[1] != class_type || &value_type != class_type
                {
                    return Err(ds.name_token.error(&format!(
                        "{}.read should be type ({}, {}) -> {}",
                        class_type, class_type, class_type, class_type
                    )));
                }
            }
        }

        let (mut constant_type, mut definition) = match unbound_value {
            Some(value) => {
                let definition = AcornValue::lambda(arg_types, value);
                (definition.get_type(), Some(definition))
            }
            None => (AcornType::functional(arg_types, value_type), None),
        };
        let param_names = if class_params.is_empty() {
            param_names
        } else {
            // Only the class's declared fixed types become generic. Outer proof types
            // must remain fixed and are rejected if this declaration would capture them.
            constant_type = constant_type.genericize(class_params);
            // Only the recursive reference needs the enclosing class arguments.
            // Inferring them from the signature would lose phantom parameters.
            let recursive_name = GlobalName::new(self.module_id, constant_name.clone());
            definition = definition.map(|value| {
                value
                    .genericize(class_params)
                    .replace_constants(0, &|constant, _| {
                        if constant.global_name() == &recursive_name && constant.params.is_empty() {
                            Some(AcornValue::constant_named(
                                constant.key(),
                                class_params
                                    .iter()
                                    .cloned()
                                    .map(AcornType::Variable)
                                    .collect(),
                                constant.instance_type.clone(),
                            ))
                        } else {
                            None
                        }
                    })
            });
            if constant_type.has_arbitrary()
                || definition.as_ref().is_some_and(AcornValue::has_arbitrary)
            {
                return Err(ds
                    .name_token
                    .error("generic member cannot capture arbitrary types"));
            }
            class_params.to_vec()
        };
        self.define_constant(
            project,
            constant_name,
            param_names,
            constant_type,
            definition,
            range,
        );
        Ok(())
    }

    fn add_theorem_statement(
        &mut self,
        project: &mut Project,
        statement: &Statement,
        ts: &crate::statement::TheoremStatement,
    ) -> compilation::Result<()> {
        if let Some(name) = &ts.name {
            self.bindings
                .check_unqualified_name_available(name, &statement.first_token)?;
        }
        if ts.axiomatic && ts.body.is_some() {
            return Err(statement.error("axioms cannot have proof blocks"));
        }

        // Figure out the range for this theorem definition.
        // It's smaller than the whole theorem statement because it doesn't
        // include the proof block.
        let range = Range {
            start: statement.first_token.start_pos(),
            end: ts.claim_right_brace.end_pos(),
        };

        let (type_params, arg_names, arg_types, value, _) =
            self.bindings.evaluate_scoped_with_tokens(
                &ts.type_params,
                &ts.args,
                None,
                &ts.claim,
                None,
                None,
                project,
                Some(&mut self.token_map),
            )?;

        let unbound_claim = value.ok_or_else(|| ts.claim.error("theorems must have values"))?;

        let is_citation = self.bindings.is_citation(&unbound_claim, project);
        if is_citation && ts.body.is_some() {
            return Err(statement.error("citations do not need proof blocks"));
        }

        let mut block_args = vec![];
        for (arg_name, arg_type) in arg_names.iter().zip(&arg_types) {
            block_args.push((arg_name.clone(), arg_type.clone()));
        }

        // Externally we use the theorem in unnamed, "forall" form
        let external_claim = AcornValue::forall(arg_types.clone(), unbound_claim.clone());

        let (premise, goal) = match &unbound_claim {
            AcornValue::Binary(BinaryOp::Implies, left, right) => {
                let premise_range = match ts.claim.premise() {
                    Some(p) => p.range(),
                    None => {
                        // I don't think this should happen, but it's awkward for the
                        // compiler to enforce, so pick a not-too-wrong default.
                        ts.claim.range()
                    }
                };
                (Some((*left.clone(), premise_range)), *right.clone())
            }
            c => (None, c.clone()),
        };

        // Stage only the new binding and range. Existing proof nodes are not cloned.
        // A malformed body must not leave an axiom-like theorem name behind.
        let mut staged = self.child(statement.first_line(), true);
        // This transaction stays in the caller's lexical scope. Actual proof
        // blocks still create child environments with top_level set to false.
        staged.top_level = self.top_level;
        staged.depth = self.depth;
        if let Some(name) = &ts.name {
            if arg_names.contains(name) || type_params.iter().any(|p| &p.name == name) {
                return Err(statement.error("theorem name conflicts with a parameter"));
            }
            let lambda_claim = AcornValue::lambda(arg_types, unbound_claim);
            staged.bindings.add_unqualified_constant(
                name,
                type_params.clone(),
                lambda_claim.get_type(),
                Some(lambda_claim),
            );
            staged
                .definition_ranges
                .insert(LocalName::unqualified(name), range);
        }

        let already_proven = ts.axiomatic || is_citation;
        // A checked theorem may use a parameter only inside its proof. Its
        // proposition retains that formal and cannot become a ground fact
        // without a checked substitution. Never drop a bound through expansion,
        // or admit an unused bound on a declaration that skips the proof.
        let required_bounds: Vec<_> = ts
            .type_params
            .iter()
            .filter(|param| {
                param.typeclass.is_some()
                    && (already_proven || external_claim.has_type_variable(param.name.text()))
            })
            .collect();

        let block = if already_proven {
            None
        } else {
            Some(Block::new(
                project,
                &staged,
                type_params.clone(),
                block_args,
                BlockParams::Theorem(ts.name.as_deref(), range, premise, goal),
                statement.first_line(),
                statement.last_line(),
                ts.body.as_ref(),
            )?)
        };

        let node = {
            let proposition = Proposition::generic(
                external_claim,
                type_params,
                Source::theorem(
                    ts.axiomatic,
                    self.module_id,
                    range,
                    self.depth,
                    ts.name.clone(),
                ),
            );
            match block {
                Some(block) => Node::new_block(project, &staged, block, Some(proposition)),
                None => Node::structural(project, &staged, proposition),
            }
        };
        for param in required_bounds {
            if !node
                .proposition()
                .expect("a newly constructed theorem has a proposition")
                .value
                .has_type_variable(param.name.text())
            {
                return Err(
                    param.error("bounded theorem parameter must occur in the exported proposition")
                );
            }
        }
        let theorem = ts.name.as_deref().map(LocalName::unqualified);
        if theorem.is_some() {
            self.bindings = staged.bindings;
            self.definition_ranges = staged.definition_ranges;
        }
        let index = self.push_node(node);
        self.add_node_lines(index, &statement.range());
        if let Some(name) = theorem {
            self.bindings.mark_as_theorem_named(&name);
        }

        Ok(())
    }

    fn add_function_satisfy_statement(
        &mut self,
        project: &mut Project,
        statement: &Statement,
        fss: &crate::statement::FunctionSatisfyStatement,
    ) -> compilation::Result<()> {
        if fss.name == "new" || fss.name == "self" {
            return Err(fss.name_token.error(&format!(
                "'{}' is a reserved word. use a different name",
                fss.name
            )));
        }
        self.bindings
            .check_unqualified_name_available(&fss.name, statement)?;

        // Figure out the range for this function definition.
        // It's smaller than the whole function statement because it doesn't
        // include the proof block.
        let definition_range = Range {
            start: statement.first_token.start_pos(),
            end: fss.satisfy_token.end_pos(),
        };
        self.definition_ranges
            .insert(LocalName::unqualified(&fss.name), definition_range);

        let (_, mut arg_names, mut arg_types, condition, _) =
            self.bindings.evaluate_scoped_with_tokens(
                &[],
                &fss.declarations,
                None,
                &fss.condition,
                None,
                None,
                project,
                Some(&mut self.token_map),
            )?;

        let unbound_condition = condition.ok_or_else(|| statement.error("missing condition"))?;
        if unbound_condition.get_type() != AcornType::Bool {
            return Err(fss.condition.error("condition must be a boolean"));
        }

        // The return variable shouldn't become a block arg, because we're trying to
        // prove its existence.
        let _return_name = arg_names.pop().unwrap();
        let return_type = arg_types.pop().unwrap();
        let block_args: Vec<_> = arg_names
            .iter()
            .cloned()
            .zip(arg_types.iter().cloned())
            .collect();
        let num_args = block_args.len() as AtomId;

        let block = Block::new(
            project,
            &self,
            vec![],
            block_args,
            BlockParams::FunctionSatisfy(
                unbound_condition.clone(),
                return_type.clone(),
                fss.condition.range(),
            ),
            statement.first_line(),
            statement.last_line(),
            fss.body.as_ref(),
        )?;

        // We define this function not with an equality, but via the condition.
        let function_type = AcornType::functional(arg_types.clone(), return_type);
        let function_constant = self
            .bindings
            .add_unqualified_constant(&fss.name, vec![], function_type, None)
            .clone()
            .resolved()
            .expect("satisfy declarations are monomorphic");
        let function_term = AcornValue::apply(
            function_constant.clone(),
            arg_types
                .iter()
                .enumerate()
                .map(|(i, t)| AcornValue::Variable(i as AtomId, t.clone()))
                .collect(),
        );
        let return_bound = unbound_condition.bind_values(num_args, num_args, &[function_term]);
        let external_condition = AcornValue::ForAll(arg_types, Box::new(return_bound));

        let prop = Proposition::monomorphic(
            external_condition,
            Source::constant_definition(
                self.module_id,
                definition_range,
                self.depth,
                function_constant,
                fss.name.clone(),
            ),
        )
        .map_err(|error| statement.error(&error))?;

        let index = self.push_node(Node::new_block(project, self, block, Some(prop)));
        self.add_node_lines(index, &statement.range());
        Ok(())
    }

    fn add_structure_statement(
        &mut self,
        project: &mut Project,
        statement: &Statement,
        ss: &crate::statement::StructureStatement,
    ) -> compilation::Result<()> {
        self.bindings
            .check_typename_available(&ss.name, statement)?;

        let formals = self
            .evaluator(project)
            .evaluate_type_params(&ss.type_params)?;
        if let Some(param) = ss
            .type_params
            .iter()
            .find(|param| param.name.text() == ss.name)
        {
            return Err(param
                .name
                .error("type parameter already defined in this scope"));
        }
        let mut arbitrary_params = Vec::with_capacity(formals.len());
        for param in &formals {
            arbitrary_params.push(self.bindings.add_arbitrary_type_param(param.clone()));
        }

        // Parse the fields before adding the struct type so that we can't have
        // self-referential structs.
        let mut field_names = HashSet::with_capacity(ss.fields.len());
        let mut field_types = vec![];
        for (field_name_token, field_type_expr) in &ss.fields {
            let field_type = self.evaluator(project).evaluate_type(&field_type_expr)?;
            field_types.push(field_type);
            if field_name_token.text() == "new"
                || TokenType::from_magic_method_name(field_name_token.text()).is_some()
            {
                return Err(field_name_token.error(&format!(
                    "'{}' is a reserved word. use a different name",
                    field_name_token.text()
                )));
            }
            if !field_names.insert(field_name_token.text()) {
                return Err(field_name_token.error("structure fields must have distinct names"));
            }
        }

        if !formals.is_empty()
            && field_types
                .iter()
                .any(|t| t.genericize(&formals).has_arbitrary())
        {
            return Err(ss
                .name_token
                .error("generic structures cannot capture outer arbitrary types"));
        }

        // If there's a constraint, add a block to prove it can be satisfied.
        // Validate the complete constraint and its proof before changing parent state.
        let (unbound_constraint, constraint_block) = if let Some(constraint) = &ss.constraint {
            let mut stack = Stack::new();
            for ((name_token, _), t) in ss.fields.iter().zip(&field_types) {
                stack.insert(name_token.to_string(), t.clone());
            }
            let unbound = self.evaluator(project).evaluate_value_with_stack(
                &mut stack,
                &constraint,
                Some(&AcornType::Bool),
            )?;
            let inhabited = AcornValue::Exists(field_types.clone(), Box::new(unbound.clone()));
            let params = BlockParams::Constraint(inhabited, constraint.range());
            let block = Block::new(
                project,
                &self,
                vec![], // no type params
                vec![], // no args, because we already handled them
                params,
                statement.first_line(),
                statement.last_line(),
                ss.body.as_ref(),
            )?;
            (Some(unbound), Some(block))
        } else {
            (None, None)
        };

        self.add_line_types(
            LineType::Other,
            statement.first_line(),
            ss.first_right_brace.line_number,
        );
        if let Some(block) = constraint_block {
            let block = block.with_advisory_name(format!("{}.constraint", ss.name));
            let index = self.push_node(Node::new_block(project, self, block, None));
            self.add_node_lines(index, &statement.range());
        }

        // The member functions take the type itself to a particular member.
        let struct_type = self
            .bindings
            .add_type_family(&ss.name, formals.clone())
            .resolve(arbitrary_params.clone(), &ss.name_token)?;
        self.definition_ranges
            .insert(LocalName::unqualified(&ss.name), statement.range());
        let AcornType::Data(owner, _) = &struct_type else {
            return Err(ss.name_token.error("expected a structure type"));
        };
        let mut member_fns = Vec::with_capacity(field_types.len());
        for ((field, _), field_type) in ss.fields.iter().zip(&field_types) {
            let member_fn_type =
                AcornType::functional(vec![struct_type.clone()], field_type.clone());
            let member = self.bindings.add_class_attribute(
                owner,
                field.text(),
                formals.clone(),
                member_fn_type.genericize(&formals),
                None,
                None,
            );
            member_fns.push(member.clone());
        }

        // A "new" function to create one of these struct types.
        let new_fn_type = AcornType::functional(field_types.clone(), struct_type.clone());
        let constructor = self
            .bindings
            .add_class_attribute(
                owner,
                "new",
                formals.clone(),
                new_fn_type.genericize(&formals),
                None,
                // Invalid inputs can map to the same constrained object. They cannot
                // provide the unique constructor arguments required by match patterns.
                if unbound_constraint.is_none() {
                    Some((struct_type.genericize(&formals), 0, 1))
                } else {
                    None
                },
            )
            .clone();
        // The declaration fixes every actual here, including phantom parameters
        // that a constructor's ordinary field arguments cannot infer.
        let new_fn = constructor.resolve_constant(
            &ss.name_token,
            arbitrary_params,
            self.bindings.proof_scope(),
        )?;

        // Each object of this new type has certain properties.
        let object_var = AcornValue::Variable(0, struct_type.clone());
        let mut member_args = vec![];
        for ((name, _), member) in ss.fields.iter().zip(&member_fns) {
            member_args.push(self.bindings.apply_potential(
                name,
                member.clone(),
                vec![object_var.clone()],
                None,
            )?);
        }
        let range = Range {
            start: statement.first_token.start_pos(),
            end: ss.name_token.end_pos(),
        };

        // If there is a constraint, it applies to all instances of the type.
        // constraint(Pair.first(p), Pair.second(p))
        // This is the "constraint equation".
        if let Some(unbound_constraint) = &unbound_constraint {
            // Reserve slot zero for the object before substituting its projections.
            // Quantifiers inside the constraint must stay above that object.
            let bound_constraint =
                unbound_constraint
                    .clone()
                    .insert_stack(0, 1)
                    .bind_values(1, 1, &member_args);
            let constraint_claim =
                AcornValue::ForAll(vec![struct_type.clone()], Box::new(bound_constraint));
            self.push_node(Node::structural(
                project,
                self,
                Proposition::generic(
                    constraint_claim.genericize(&formals),
                    formals.clone(),
                    Source::type_definition(
                        self.module_id,
                        range,
                        self.depth,
                        ss.name.clone(),
                        "constraint".into(),
                    ),
                ),
            ));
        }

        // An object can be recreated by new'ing from its members. Ie:
        // Pair.new(Pair.first(p), Pair.second(p)) = p.
        // This is the "new equation" for a struct type.
        let recreated = self.bindings.apply_potential(
            &ss.name_token,
            crate::binding_map::PotentialValue::Resolved(new_fn.clone()),
            member_args,
            None,
        )?;
        let new_eq =
            AcornValue::Binary(BinaryOp::Equals, Box::new(recreated), Box::new(object_var));
        let new_claim =
            AcornValue::ForAll(vec![struct_type], Box::new(new_eq)).genericize(&formals);

        self.push_node(Node::structural(
            project,
            self,
            Proposition::generic(
                new_claim,
                formals.clone(),
                Source::type_definition(
                    self.module_id,
                    range,
                    self.depth,
                    ss.name.clone(),
                    "new".into(),
                ),
            ),
        ));

        // There are also formulas for new followed by member functions. Ie:
        //   Pair.first(Pair.new(a, b)) = a.
        // These are the "member equations".
        //
        // When there's a constraint, we need to add it as a condition here, like:
        //   constraint(a, b) -> Pair.first(Pair.new(a, b)) = a.
        let var_args = (0..ss.fields.len())
            .map(|i| AcornValue::Variable(i as AtomId, field_types[i].clone()))
            .collect::<Vec<_>>();
        let new_application = self.bindings.apply_potential(
            &ss.name_token,
            crate::binding_map::PotentialValue::Resolved(new_fn),
            var_args,
            None,
        )?;
        for i in 0..ss.fields.len() {
            let (field_name_token, field_type_expr) = &ss.fields[i];
            let member_fn = &member_fns[i];
            let member_eq = AcornValue::Binary(
                BinaryOp::Equals,
                Box::new(self.bindings.apply_potential(
                    field_name_token,
                    member_fn.clone(),
                    vec![new_application.clone()],
                    None,
                )?),
                Box::new(AcornValue::Variable(i as AtomId, field_types[i].clone())),
            );
            let unbound_member_claim = if let Some(constraint) = &unbound_constraint {
                AcornValue::implies(constraint.clone(), member_eq)
            } else {
                member_eq
            };
            let member_claim =
                AcornValue::ForAll(field_types.clone(), Box::new(unbound_member_claim));
            let range = Range {
                start: field_name_token.start_pos(),
                end: field_type_expr.last_token().end_pos(),
            };
            self.push_node(Node::structural(
                project,
                self,
                Proposition::generic(
                    member_claim.genericize(&formals),
                    formals.clone(),
                    Source::type_definition(
                        self.module_id,
                        range,
                        self.depth,
                        ss.name.clone(),
                        field_name_token.text().to_string(),
                    ),
                ),
            ));
        }

        for formal in &formals {
            self.bindings.remove_data_type(&formal.name);
        }
        Ok(())
    }

    fn add_inductive_statement(
        &mut self,
        project: &mut Project,
        statement: &Statement,
        is: &crate::statement::InductiveStatement,
    ) -> compilation::Result<()> {
        self.bindings
            .check_typename_available(&is.name, statement)?;
        let formals = self
            .evaluator(project)
            .evaluate_type_params(&is.type_params)?;
        if let Some(param) = is.type_params.iter().find(|p| p.name.text() == is.name) {
            return Err(param
                .name
                .error("type parameter shadows the inductive type"));
        }
        let mut seen = HashSet::with_capacity(is.constructors.len());
        for (name, _) in &is.constructors {
            if name.text() == "induction" || !seen.insert(name.text()) {
                return Err(name.error("duplicate or reserved constructor name"));
            }
        }
        let actuals = formals
            .iter()
            .map(|param| self.bindings.add_arbitrary_type_param(param.clone()))
            .collect::<Vec<_>>();
        self.add_other_lines(statement);
        let range = Range {
            start: statement.first_token.start_pos(),
            end: is.name_token.end_pos(),
        };

        // Add the new type first, because we can have self-reference in the inductive type.
        let inductive_type = self
            .bindings
            .add_type_family(&is.name, formals.clone())
            .resolve_in_scope(actuals.clone(), &is.name_token, self.bindings.proof_scope())?;

        // Parse (member name, list of arg types) for each constructor.
        let mut constructors = vec![];
        let mut has_base = false;
        for (name_token, type_list_expr) in &is.constructors {
            let type_list = match type_list_expr {
                Some(expr) => {
                    let mut type_list = vec![];
                    self.evaluator(project)
                        .evaluate_type_list(expr, &mut type_list)?;
                    type_list
                }
                None => vec![],
            };
            if type_list
                .iter()
                .any(|field| field != &inductive_type && field.refers_to(self.module_id, &is.name))
            {
                return Err(name_token
                    .error("recursive constructor fields must use the inductive type directly"));
            }
            if !type_list.contains(&inductive_type) {
                // This provides a base case
                has_base = true;
            }
            constructors.push((name_token.text(), type_list));
        }
        if !has_base {
            return Err(statement.error("inductive type must have a base case"));
        }

        // Export polymorphic signatures, but construct the laws at the fixed
        // parameters of this declaration, including any phantom arguments.
        let AcornType::Data(owner, _) = &inductive_type else {
            return Err(is.name_token.error("expected an inductive data type"));
        };
        let generic_type = inductive_type.genericize(&formals);
        let mut constructor_fns = Vec::with_capacity(constructors.len());
        let total = constructors.len();
        for (i, (constructor_name, type_list)) in constructors.iter().enumerate() {
            let signature = AcornType::functional(type_list.clone(), inductive_type.clone())
                .genericize(&formals);
            if !formals.is_empty() && signature.has_arbitrary() {
                return Err(is
                    .name_token
                    .error("generic constructor captures a fixed outer type"));
            }
            let constructor = self.bindings.add_class_attribute(
                owner,
                constructor_name,
                formals.clone(),
                signature,
                None,
                Some((generic_type.clone(), i, total)),
            );
            let value = constructor.clone().resolve_constant(
                &is.name_token,
                actuals.clone(),
                self.bindings.proof_scope(),
            )?;
            constructor_fns.push(value);
        }

        let law = |claim: AcornValue, source| {
            Proposition::generic(claim.genericize(&formals), formals.clone(), source)
        };

        // The "no confusion" property. Different constructors give different results.
        for i in 0..constructors.len() {
            let (member_name, i_arg_types) = &constructors[i];
            let i_fn = constructor_fns[i].clone();
            let i_vars: Vec<_> = i_arg_types
                .iter()
                .enumerate()
                .map(|(k, t)| AcornValue::Variable(k as AtomId, t.clone()))
                .collect();
            let i_app = AcornValue::apply(i_fn, i_vars);
            for j in 0..i {
                let (_, j_arg_types) = &constructors[j];
                let j_fn = constructor_fns[j].clone();
                let j_vars: Vec<_> = j_arg_types
                    .iter()
                    .enumerate()
                    .map(|(k, t)| {
                        AcornValue::Variable((k + i_arg_types.len()) as AtomId, t.clone())
                    })
                    .collect();
                let j_app = AcornValue::apply(j_fn, j_vars);
                let inequality = AcornValue::not_equals(i_app.clone(), j_app);
                let mut quantifiers = i_arg_types.clone();
                quantifiers.extend(j_arg_types.clone());
                let claim = AcornValue::forall(quantifiers, inequality);
                self.push_node(Node::structural(
                    project,
                    self,
                    law(
                        claim,
                        Source::type_definition(
                            self.module_id,
                            range,
                            self.depth,
                            is.name.clone(),
                            member_name.to_string(),
                        ),
                    ),
                ));
            }
        }

        // The "canonical form" principle. Any item of this type must be created by one
        // of the constructors.
        // It seems like this is implied by induction but let's just stick it in.
        // x0 is going to be the "generic item of this type".
        let mut disjuncts = vec![];
        for (i, constructor_fn) in constructor_fns.iter().enumerate() {
            let (_, arg_types) = &constructors[i];
            let args = arg_types
                .iter()
                .enumerate()
                .map(|(k, t)| AcornValue::Variable((k + 1) as AtomId, t.clone()))
                .collect();
            let app = AcornValue::apply(constructor_fn.clone(), args);
            let var = AcornValue::Variable(0, inductive_type.clone());
            let equality = AcornValue::equals(var, app);
            let exists = AcornValue::exists(arg_types.clone(), equality);
            disjuncts.push(exists);
        }
        let disjunction = AcornValue::reduce(BinaryOp::Or, disjuncts);
        let claim = AcornValue::forall(vec![inductive_type.clone()], disjunction);
        self.push_node(Node::structural(
            project,
            self,
            law(
                claim,
                Source::type_definition(
                    self.module_id,
                    range,
                    self.depth,
                    is.name.clone(),
                    "new".into(),
                ),
            ),
        ));

        // The next principle is that each constructor is injective.
        // Ie if Type.construct(x0, x1) = Type.construct(x2, x3) then x0 = x2 and x1 = x3.
        for (i, constructor_fn) in constructor_fns.iter().enumerate() {
            let (member_name, arg_types) = &constructors[i];
            if arg_types.is_empty() {
                continue;
            }

            // First construct the equality.
            // "Type.construct(x0, x1) = Type.construct(x2, x3)"
            let left_args = arg_types
                .iter()
                .enumerate()
                .map(|(k, t)| AcornValue::Variable(k as AtomId, t.clone()))
                .collect();
            let lhs = AcornValue::apply(constructor_fn.clone(), left_args);
            let right_args = arg_types
                .iter()
                .enumerate()
                .map(|(k, t)| AcornValue::Variable((k + arg_types.len()) as AtomId, t.clone()))
                .collect();
            let rhs = AcornValue::apply(constructor_fn.clone(), right_args);
            let equality = AcornValue::equals(lhs, rhs);

            // Then construct the implication, that the corresponding args are equal.
            let mut conjuncts = vec![];
            for (i, arg_type) in arg_types.iter().enumerate() {
                let left = AcornValue::Variable(i as AtomId, arg_type.clone());
                let right = AcornValue::Variable((i + arg_types.len()) as AtomId, arg_type.clone());
                let arg_equality = AcornValue::equals(left, right);
                conjuncts.push(arg_equality);
            }
            let conjunction = AcornValue::reduce(BinaryOp::And, conjuncts);
            let mut forall_types = arg_types.clone();
            forall_types.extend_from_slice(&arg_types);
            let claim =
                AcornValue::forall(forall_types, AcornValue::implies(equality, conjunction));
            self.push_node(Node::structural(
                project,
                self,
                law(
                    claim,
                    Source::type_definition(
                        self.module_id,
                        range,
                        self.depth,
                        is.name.clone(),
                        member_name.to_string(),
                    ),
                ),
            ));
        }

        // Structural induction.
        // The type for the inductive hypothesis.
        let hyp_type = AcornType::functional(vec![inductive_type.clone()], AcornType::Bool);
        // x0 represents the inductive hypothesis.
        // Think of the inductive principle as (conjunction) -> (conclusion).
        // The conjunction is a case for each constructor.
        // The conclusion is that x0 holds for all items of the type.
        let mut conjuncts = vec![];
        for (i, constructor_fn) in constructor_fns.iter().enumerate() {
            let (_, arg_types) = &constructors[i];
            let mut args = vec![];
            let mut conditions = vec![];
            for (j, arg_type) in arg_types.iter().enumerate() {
                // x0 is the inductive hypothesis so we start at 1 for the
                // constructor arguments.
                let id = (j + 1) as AtomId;
                args.push(AcornValue::Variable(id, arg_type.clone()));
                if arg_type == &inductive_type {
                    // The inductive case for this constructor includes a condition
                    // that the inductive hypothesis holds for this argument.
                    conditions.push(AcornValue::apply(
                        AcornValue::Variable(0, hyp_type.clone()),
                        vec![AcornValue::Variable(id, arg_type.clone())],
                    ));
                }
            }

            let new_instance = AcornValue::apply(constructor_fn.clone(), args);
            let instance_claim = AcornValue::apply(
                AcornValue::Variable(0, hyp_type.clone()),
                vec![new_instance],
            );
            let unbound = if conditions.is_empty() {
                // This is a base case. We just need to show that the inductive hypothesis
                // holds for this constructor.
                instance_claim
            } else {
                // This is an inductive case. Given the conditions, we show that
                // the inductive hypothesis holds for this constructor.
                AcornValue::implies(
                    AcornValue::reduce(BinaryOp::And, conditions),
                    instance_claim,
                )
            };
            let conjunction_part = AcornValue::forall(arg_types.clone(), unbound);
            conjuncts.push(conjunction_part);
        }
        let conjunction = AcornValue::reduce(BinaryOp::And, conjuncts);
        let conclusion = AcornValue::forall(
            vec![inductive_type.clone()],
            AcornValue::apply(
                AcornValue::Variable(0, hyp_type.clone()),
                vec![AcornValue::Variable(1, inductive_type.clone())],
            ),
        );
        // The callable induction rule and its universally quantified law share
        // the same generalized body. No declaration-local fixed type can escape.
        let body = AcornValue::implies(conjunction, conclusion).genericize(&formals);
        let predicate = hyp_type.genericize(&formals);
        let name = LocalName::attribute(&owner.name, "induction");
        let lambda_claim = AcornValue::lambda(vec![predicate.clone()], body.clone());
        self.bindings.add_class_attribute(
            owner,
            "induction",
            formals.clone(),
            lambda_claim.get_type(),
            Some(lambda_claim),
            None,
        );
        self.bindings.mark_as_theorem_named(&name);
        self.push_node(Node::structural(
            project,
            self,
            Proposition::generic(
                AcornValue::forall(vec![predicate], body),
                formals.clone(),
                Source::theorem(
                    true,
                    self.module_id,
                    range,
                    self.depth,
                    Some(name.to_string()),
                ),
            ),
        ));
        self.definition_ranges
            .insert(LocalName::unqualified(&is.name), statement.range());

        for formal in &formals {
            self.bindings.remove_data_type(&formal.name);
        }
        Ok(())
    }

    fn evaluator<'a>(&'a mut self, project: &'a Project) -> Evaluator<'a> {
        Evaluator::with_token_map(&self.bindings, project, &mut self.token_map)
    }

    fn typeclass_scope(
        &self,
        ts: &TypeclassStatement,
    ) -> compilation::Result<(BindingMap, TypeParam)> {
        if let Some(name) = &ts.instance_name {
            self.bindings.check_typename_available(name.text(), name)?;
            if name.text() == ts.typeclass_name.text() {
                return Err(ts
                    .typeclass_name
                    .error("instance and typeclass names must be distinct"));
            }
        } else if ts.extends.is_empty() || !ts.constants.is_empty() || !ts.conditions.is_empty() {
            return Err(ts
                .typeclass_name
                .error("a typeclass without a body requires only base interfaces"));
        }
        let mut scope = self.bindings.clone();
        let class = scope.declare_typeclass(&ts.typeclass_name)?;
        // An inherited-only interface has no local templates to specialize.
        // Its metadata still identifies the class, without reserving a source name.
        let param = TypeParam {
            name: ts
                .instance_name
                .as_ref()
                .unwrap_or(&ts.typeclass_name)
                .text()
                .to_owned(),
            typeclass: Some(class),
        };
        if ts.instance_name.is_some() {
            scope.add_arbitrary_type_param(param.clone());
        }
        Ok((scope, param))
    }

    fn prepare_typeclass(
        &mut self,
        project: &Project,
        ts: &TypeclassStatement,
    ) -> compilation::Result<(BindingMap, TypeParam, BTreeMap<String, AcornType>)> {
        let (scope, param) = self.typeclass_scope(ts)?;
        let owner = param.typeclass.as_ref().expect("declared typeclass");
        let mut members = BTreeMap::new();
        for (name, expression) in &ts.constants {
            if members.contains_key(name.text()) {
                return Err(name.error("typeclass member already defined in this scope"));
            }
            scope.available_typeclass_member(owner, name)?;
            let member_type = Evaluator::with_token_map(&scope, project, &mut self.token_map)
                .evaluate_type(expression)?
                .genericize(std::slice::from_ref(&param));
            if member_type.has_arbitrary() {
                return Err(
                    expression.error("typeclass member cannot capture an outer arbitrary type")
                );
            }
            members.insert(name.text().to_owned(), member_type);
        }
        Ok((scope, param, members))
    }

    /// Validate ownership before any class or instance member is introduced.
    fn check_canonical_classname(
        &self,
        name_token: &Token,
        potential: &PotentialType,
    ) -> compilation::Result<()> {
        let canonical = potential
            .base_class()
            .ok_or_else(|| name_token.error("we can only bind members to data types"))?;
        if canonical.name != name_token.text() {
            return Err(name_token.error("we cannot bind members to type aliases"));
        }
        Ok(())
    }

    fn add_class_statement(
        &mut self,
        project: &mut Project,
        statement: &Statement,
        cs: &ClassStatement,
    ) -> compilation::Result<()> {
        self.add_other_lines(statement);
        let potential = self
            .bindings
            .get_type_for_typename(&cs.name)
            .cloned()
            .ok_or_else(|| {
                cs.name_token
                    .error(&format!("undefined type name '{}'", cs.name))
            })?;
        self.check_canonical_classname(&cs.name_token, &potential)?;
        let declared = match &potential {
            PotentialType::Unresolved(family) => family.params.as_slice(),
            _ => &[],
        };
        if cs.type_params.len() != declared.len() {
            return Err(cs.name_token.error(&format!(
                "type {} expects {} parameters, but got {}",
                cs.name,
                declared.len(),
                cs.type_params.len()
            )));
        }
        let mut params = self
            .evaluator(project)
            .evaluate_type_params(&cs.type_params)?;
        let mut actuals = Vec::with_capacity(params.len());
        for ((param, expression), formal) in params.iter_mut().zip(&cs.type_params).zip(declared) {
            if let Some(bound) = &expression.typeclass {
                if param.typeclass != formal.typeclass {
                    return Err(
                        bound.error("class parameter bound conflicts with the type declaration")
                    );
                }
            }
            // A renamed class parameter inherits its bound even when the body omits it.
            param.typeclass = formal.typeclass.clone();
            actuals.push(self.bindings.add_arbitrary_type_param(param.clone()));
        }
        let class_type = potential.resolve(actuals, &cs.name_token)?;
        let AcornType::Data(family, _) = &class_type else {
            return Err(cs.name_token.error("expected a data type"));
        };
        let mut member_docs = PendingDocs::default();
        for substatement in &cs.body.statements {
            match &substatement.statement {
                StatementInfo::DocComment(text) => {
                    member_docs.push(substatement.first_line(), text);
                    continue;
                }
                StatementInfo::Let(ls) => {
                    self.bindings
                        .check_extension(family, &ls.name, project, &ls.name_token)?;
                    self.add_let_statement(
                        project,
                        GlobalName::class_attribute(self.module_id, family, &ls.name).into(),
                        &params,
                        ls,
                        substatement.range(),
                    )?;
                }
                StatementInfo::Define(ds) => {
                    self.bindings
                        .check_extension(family, &ds.name, project, &ds.name_token)?;
                    self.add_define_statement(
                        project,
                        GlobalName::class_attribute(self.module_id, family, &ds.name).into(),
                        Some(&class_type),
                        &params,
                        ds,
                        substatement.range(),
                    )?;
                }
                _ => {
                    return Err(substatement
                        .error("only let and define statements are allowed in class bodies"))
                }
            }
            if let Some(text) = member_docs.take(substatement.first_line()) {
                let member = match &substatement.statement {
                    StatementInfo::Let(ls) => &ls.name,
                    StatementInfo::Define(ds) => &ds.name,
                    _ => unreachable!(),
                };
                self.bindings
                    .document(LocalName::attribute(&family.name, member), text);
            }
        }
        for param in params {
            self.bindings.remove_data_type(&param.name);
        }
        Ok(())
    }

    fn add_typeclass_statement(
        &mut self,
        project: &mut Project,
        statement: &Statement,
        ts: &TypeclassStatement,
    ) -> compilation::Result<()> {
        if !self.top_level {
            return Err(statement
                .first_token
                .error("typeclass declarations are only supported at the top level"));
        }
        let (scope, param, members) = self.prepare_typeclass(project, ts)?;
        let mut staged = self.child(statement.first_line(), true);
        // This transaction stays in the caller's lexical scope. Actual proof
        // blocks still create child environments with top_level set to false.
        staged.top_level = self.top_level;
        staged.depth = self.depth;
        staged.bindings = scope;
        let params = vec![param.clone()];
        let mut info = TypeclassInfo::new(param, members);
        for expression in &ts.extends {
            let base = self.evaluator(project).evaluate_typeclass(expression)?;
            let inherited = self
                .bindings
                .bindings_for_module(base.module_id, project)
                .and_then(|bindings| bindings.get_typeclass_info(&base))
                .ok_or_else(|| expression.error("missing base typeclass declaration"))?;
            info.inherit(base, inherited, expression)?;
        }
        for name in ts
            .constants
            .iter()
            .map(|(token, _)| token)
            .chain(ts.conditions.iter().map(|condition| &condition.name))
        {
            if info.member_origin(name.text()).is_some() {
                return Err(name.error(&format!(
                    "typeclass member conflicts with an inherited declaration of '{}'",
                    name.text()
                )));
            }
        }
        let class = info
            .instance_param
            .typeclass
            .clone()
            .expect("declared interface");
        let inherited = !info.direct_bases().is_empty();
        staged.bindings.stage_typeclass_bases(&class, &info);
        if inherited {
            let source = Source::new(
                self.module_id,
                statement.range(),
                crate::source::SourceType::Extends(class.name.clone()),
                true,
                self.depth,
            );
            let relation =
                Fact::Extends(class.clone(), info.ancestors().cloned().collect(), source);
            staged.push_node(Node::extension(project, &staged, relation));
        }
        for (token, _) in &ts.constants {
            let name = token.text();
            staged.bindings.add_typeclass_attribute(
                &class,
                name,
                &info.instance_param,
                info.attributes[name].clone(),
                None,
            );
        }
        for condition in &ts.conditions {
            let name = condition.name.text();
            if info.attributes.contains_key(name) || info.conditions.contains_key(name) {
                return Err(condition
                    .name
                    .error("typeclass member already defined in this scope"));
            }
            let constant_name = staged
                .bindings
                .available_typeclass_member(&class, &condition.name)?;
            let full_name = constant_name.to_string();
            let range = Range {
                start: condition.name.start_pos(),
                end: condition.claim.last_token().end_pos(),
            };
            let (_, _, arg_types, value, _) = staged.bindings.evaluate_scoped_with_tokens(
                &[],
                &condition.args,
                None,
                &condition.claim,
                None,
                None,
                project,
                Some(&mut self.token_map),
            )?;
            let unbound_claim = value.ok_or_else(|| {
                condition
                    .claim
                    .error("typeclass conditions must have values")
            })?;
            let claim =
                AcornValue::forall(arg_types.clone(), unbound_claim.clone()).genericize(&params);
            let definition = AcornValue::lambda(arg_types, unbound_claim).genericize(&params);
            if claim.has_arbitrary() || definition.has_arbitrary() {
                return Err(condition
                    .claim
                    .error("typeclass condition cannot capture an outer arbitrary type"));
            }
            claim
                .validate()
                .map_err(|error| condition.claim.error(&error))?;
            definition
                .validate()
                .map_err(|error| condition.claim.error(&error))?;
            staged.bindings.add_typeclass_attribute(
                &class,
                name,
                &info.instance_param,
                definition.get_type(),
                Some(definition.clone()),
            );
            let node = Node::structural(
                project,
                &staged,
                Proposition::generic(
                    claim,
                    params.clone(),
                    Source::theorem(
                        true,
                        self.module_id,
                        range,
                        self.depth,
                        Some(full_name.clone()),
                    ),
                ),
            );
            // Inspect the actual exported proposition after theorem-name expansion,
            // exactly as for ordinary bounded theorems. Keep the supported declaration
            // boundary even though the proposition now retains explicit formals.
            if !node
                .proposition()
                .expect("newly constructed theorem or condition has a proposition")
                .value
                .has_type_variable(&info.instance_param.name)
            {
                return Err(condition
                    .name
                    .error("bounded typeclass condition must occur in the exported proposition"));
            }
            staged.bindings.mark_as_theorem_named(&constant_name);
            info.conditions.insert(
                name.to_string(),
                TypeclassCondition {
                    claim: node
                        .proposition()
                        .expect("newly constructed theorem or condition has a proposition")
                        .value
                        .clone(),
                    definition,
                    range,
                },
            );
            staged
                .definition_ranges
                .insert(constant_name.clone(), range);
            staged.push_node(node);
        }
        info.record_local_members(&class);
        staged.bindings.add_typeclass_info(class, info);
        if let Some(name) = &ts.instance_name {
            staged.bindings.remove_data_type(name.text());
        }
        self.bindings = staged.bindings;
        self.definition_ranges = staged.definition_ranges;
        self.nodes.extend(staged.nodes);
        self.add_other_lines(statement);
        Ok(())
    }

    fn add_variable_satisfy_statement(
        &mut self,
        project: &mut Project,
        statement: &Statement,
        vss: &VariableSatisfyStatement,
    ) -> compilation::Result<()> {
        // We need to prove the general existence claim
        let mut stack = Stack::new();
        let (quant_names, quant_types) =
            self.evaluator(project)
                .bind_args(&mut stack, &vss.declarations, None)?;
        // The existential uses temporary stack variables. Only the second pass
        // resolves the chosen constants that are visible in the source.
        let general_claim_value = Evaluator::new(&self.bindings, project)
            .evaluate_value_with_stack(&mut stack, &vss.condition, Some(&AcornType::Bool))?;
        let general_claim = AcornValue::Exists(quant_types.clone(), Box::new(general_claim_value));
        let index = self.push_node(Node::claim(
            project,
            self,
            Proposition::monomorphic(
                general_claim,
                Source::anonymous(self.module_id, statement.range(), self.depth),
            )
            .map_err(|error| statement.error(&error))?,
        ));
        self.add_node_lines(index, &statement.range());

        // Define the quantifiers as constants
        for (quant_name, quant_type) in quant_names.iter().zip(quant_types.iter()) {
            self.bindings
                .add_unqualified_constant(quant_name, vec![], quant_type.clone(), None);
            self.definition_ranges
                .insert(LocalName::unqualified(quant_name), statement.range());
        }

        // We can then assume the specific existence claim with the named constants
        let specific_claim = self
            .evaluator(project)
            .evaluate_value(&vss.condition, Some(&AcornType::Bool))?;
        let mut condition = Proposition::monomorphic(
            specific_claim,
            Source::anonymous(self.module_id, statement.range(), self.depth),
        )
        .map_err(|error| statement.error(&error))?;
        // The named witness has no value definition: this condition is its public
        // declaration contract. Node admission still restricts nested declarations.
        condition.source.importable = true;
        self.push_node(Node::structural(project, self, condition));

        Ok(())
    }

    // Privately lower already-validated generic law templates to the checked
    // concrete implementations. Public bound resolution cannot be used here:
    // this is the obligation that must justify the membership in the first place.
    fn lower_instance_conditions(
        &self,
        source: &dyn ErrorSource,
        class: &Typeclass,
        target: &AcornType,
        checked: &BTreeMap<String, (AcornValue, AcornValue)>,
        info: &TypeclassInfo,
    ) -> compilation::Result<Vec<AcornValue>> {
        if info.instance_param.typeclass.as_ref() != Some(class) {
            return Err(source.error("invalid typeclass condition metadata"));
        }
        let substitution = [(info.instance_param.name.clone(), target.clone())];
        let mut implementations = HashMap::new();
        for (member, template_type) in &info.attributes {
            let (_, value) = checked
                .get(member)
                .ok_or_else(|| source.error("invalid instance implementation metadata"))?;
            if value.get_type() != template_type.instantiate(&substitution) {
                return Err(
                    source.error("instance implementation does not match its class signature")
                );
            }
            implementations.insert(GlobalName::typeclass_attribute(class, member), value);
        }
        let mut conditions = Vec::with_capacity(info.conditions.len());
        for condition in info.conditions.values() {
            let specialized = condition.claim.instantiate(&substitution);
            let mut references = vec![];
            specialized.find_constants(
                &|constant| {
                    constant.global_name().module_id == class.module_id
                        && implementations.contains_key(constant.global_name())
                        && constant.params.len() == 1
                        && constant.params[0] == *target
                },
                &mut references,
            );
            for reference in references {
                let implementation = implementations[reference.global_name()];
                if reference.instance_type != implementation.get_type() {
                    return Err(source.error("invalid class member in instance condition"));
                }
            }
            let lowered = specialized.replace_constants(0, &|constant, depth| {
                if constant.global_name().module_id == class.module_id
                    && constant.params.len() == 1
                    && constant.params[0] == *target
                {
                    implementations
                        .get(constant.global_name())
                        .map(|value| (*value).clone().insert_stack(0, depth))
                } else {
                    None
                }
            });
            if lowered.get_type() != AcornType::Bool
                || lowered.is_generic()
                || lowered.has_arbitrary()
            {
                return Err(source.error("instance condition must be a concrete Boolean claim"));
            }
            lowered.validate().map_err(|error| source.error(&error))?;
            conditions.push(lowered);
        }
        Ok(conditions)
    }

    fn add_instance_statement(
        &mut self,
        project: &mut Project,
        statement: &Statement,
        instance: &crate::statement::InstanceStatement,
    ) -> compilation::Result<()> {
        if !self.top_level {
            return Err(statement
                .first_token
                .error("instance declarations are only supported at the top level"));
        }
        let name = instance.type_name.text();
        let potential = self
            .bindings
            .get_type_for_typename(name)
            .cloned()
            .ok_or_else(|| {
                instance
                    .type_name
                    .error(&format!("undefined type name '{}'", name))
            })?;
        self.check_canonical_classname(&instance.type_name, &potential)?;
        let target = match potential {
            PotentialType::Resolved(AcornType::Data(
                Class {
                    module_id: module,
                    name: canonical,
                },
                actuals,
            )) if actuals.is_empty() => AcornType::Data(
                Class {
                    module_id: module,
                    name: canonical,
                },
                actuals,
            ),
            _ => {
                return Err(instance
                    .type_name
                    .error("instance target must be a canonical nongeneric data type"))
            }
        };
        let AcornType::Data(target_class, _) = &target else {
            unreachable!("validated concrete instance target")
        };
        self.token_map.record(
            &instance.type_name,
            TokenInfo::resolved(&instance.type_name, NamedEntity::Type(target.clone())),
        );
        let class = self
            .evaluator(project)
            .evaluate_typeclass(&instance.typeclass)?;
        if self
            .bindings
            .proof_scope()
            .implementation(target_class, &class)
            .is_some()
        {
            return Err(instance.typeclass.error("instance already defined"));
        }
        let scope_name = format!("{}.{}", name, class.name);
        if self.bindings.instance_scope_in_use(&scope_name) {
            return Err(instance
                .typeclass
                .error("instance namespace conflicts with a different typeclass"));
        }
        let class_bindings = self
            .bindings
            .bindings_for_module(class.module_id, project)
            .ok_or_else(|| {
                instance
                    .typeclass
                    .error("could not load bindings for typeclass module")
            })?;
        let info = class_bindings
            .get_typeclass_info(&class)
            .cloned()
            .ok_or_else(|| {
                instance
                    .typeclass
                    .error("invalid typeclass member metadata")
            })?;
        // Never admit membership by checking only the child's own obligations.
        for base in info.ancestors() {
            if !self
                .bindings
                .proof_scope()
                .has_class_membership(target_class, base)
            {
                return Err(instance.typeclass.error(&format!(
                    "instance requires an implementation of {}",
                    base.name
                )));
            }
        }
        let mut required = class_bindings
            .instance_member_types(&class, &target)
            .ok_or_else(|| {
                instance
                    .typeclass
                    .error("invalid typeclass member metadata")
            })?;
        let mut checked_members = BTreeMap::new();
        let mut member_docs = PendingDocs::default();
        for member in instance.body.iter().flat_map(|body| &body.statements) {
            if let StatementInfo::DocComment(text) = &member.statement {
                member_docs.push(member.first_line(), text);
                continue;
            }
            let (member_name, member_token) = match &member.statement {
                StatementInfo::Let(ls) => (&ls.name, &ls.name_token),
                StatementInfo::Define(ds) => (&ds.name, &ds.name_token),
                _ => {
                    return Err(member
                        .error("only let and define statements are allowed in instance bodies"))
                }
            };
            required
                .remove(member_name)
                .ok_or_else(|| member_token.error("unknown or duplicate instance member"))?;
            match &member.statement {
                StatementInfo::Let(ls) => {
                    self.add_let_statement(
                        project,
                        DefinedName::instance(&class, &ls.name, target_class.clone()),
                        &[],
                        ls,
                        member.range(),
                    )?;
                }
                StatementInfo::Define(ds) => {
                    if !ds.type_params.is_empty() {
                        return Err(ds.type_params[0]
                            .error("instance members cannot declare type parameters"));
                    }
                    self.add_define_statement(
                        project,
                        DefinedName::instance(&class, &ds.name, target_class.clone()),
                        Some(&target),
                        &[],
                        ds,
                        member.range(),
                    )?;
                }
                _ => unreachable!(),
            }
            let owner = self
                .bindings
                .bindings_for_module(class.module_id, project)
                .ok_or_else(|| {
                    instance
                        .typeclass
                        .error("could not load bindings for typeclass module")
                })?;
            let pair = self.bindings.check_instance_attribute(
                owner,
                &class,
                &target,
                member_name,
                member_token,
            )?;
            if let Some(text) = member_docs.take(member.first_line()) {
                self.bindings.document(
                    LocalName::instance(&class, member_name, &target_class.name),
                    text,
                );
            }
            checked_members.insert(member_name.clone(), pair);
        }
        if let Some(missing) = required.keys().next() {
            return Err(instance.typeclass.error(&format!(
                "instance is missing required member '{}'",
                missing
            )));
        }
        let conditions = self.lower_instance_conditions(
            &instance.typeclass,
            &class,
            &target,
            &checked_members,
            &info,
        )?;
        // Every validated declaration has a source node, including law-free instances.
        let relation = Fact::Instance(
            target_class.clone(),
            class.clone(),
            Source::instance(
                self.module_id,
                statement.range(),
                self.depth,
                name,
                &class.name,
            ),
        );
        if !conditions.is_empty() || instance.proof.is_some() {
            let goal = if conditions.is_empty() {
                // An optional law-free proof body is still checked in full.
                AcornValue::Bool(true)
            } else {
                AcornValue::reduce(BinaryOp::And, conditions)
            };
            let mut proof_env = self.child(statement.first_line(), instance.proof.is_none());
            // This denied-scope overlay stages the same declaration; Block creates the lexical child.
            proof_env.depth = self.depth;
            // Permit the concrete implementation namespace in the proof body,
            // while denying every generic use of this provisional membership.
            // Block::new must capture this denied scope before any body children.
            proof_env
                .bindings
                .add_instance_scope(name, class.clone(), scope_name.clone());
            proof_env
                .bindings
                .deny_instance(target_class.module_id, name, &class);
            let range = Range {
                start: statement.first_token.start_pos(),
                end: instance.body.as_ref().map_or_else(
                    || instance.typeclass.last_token().end_pos(),
                    |body| body.right_brace.end_pos(),
                ),
            };
            let block = Block::new(
                project,
                &proof_env,
                vec![],
                vec![],
                BlockParams::Instance(goal, range),
                statement.first_line(),
                statement.last_line(),
                instance.proof.as_ref(),
            )?;
            // The relation reflects this declaration; its lowered law is never a premise
            // inside its own block, and only the captured scope authorizes specialization.
            let index = self.push_node(Node::instance(project, self, Some(block), relation));
            self.add_node_lines(index, &statement.range());
        } else {
            let index = self.push_node(Node::instance(project, self, None, relation));
            self.add_node_lines(index, &statement.range());
        }
        // Later goals may use this declaration conditionally on the whole module
        // verifying; a failed obligation prevents completed module publication.
        self.bindings
            .add_instance_scope(name, class.clone(), scope_name.clone());
        // These definitions are available only after the obligation boundary.
        // The proof block was already captured under its own denied membership;
        // neither these facts nor this widened outer scope can enter that block.
        for (member, (generic, implementation)) in checked_members {
            // Retain the checked implementation identity. A canonical definition can
            // also provide its equation at the generic head, avoiding dependence on
            // search rewriting between two distinct function heads. Alias members
            // have no owning definition and retain only the original bridge below.
            let implementation_name = LocalName::instance(&class, &member, name);
            let generic_definition = if let Some((definition, params)) = self
                .bindings
                .get_definition_and_params_named(&implementation_name)
            {
                if !params.is_empty()
                    || implementation.simple_constant_name()
                        != Some(&crate::names::GlobalName::new(
                            self.module_id,
                            implementation_name,
                        ))
                    || definition.get_type() != generic.get_type()
                {
                    return Err(instance
                        .typeclass
                        .error("invalid canonical instance definition metadata"));
                }
                let claim = if let AcornValue::Lambda(types, body) = definition {
                    let args = types
                        .iter()
                        .enumerate()
                        .map(|(i, t)| AcornValue::Variable(i as AtomId, t.clone()))
                        .collect();
                    AcornValue::forall(
                        types.clone(),
                        AcornValue::equals(AcornValue::apply(generic.clone(), args), *body.clone()),
                    )
                } else {
                    AcornValue::equals(generic.clone(), definition.clone())
                };
                claim
                    .validate()
                    .map_err(|error| instance.typeclass.error(&error))?;
                Some(claim)
            } else {
                None
            };
            let definition = DefinitionFact::checked_instance_alias(
                PotentialValue::Resolved(generic),
                implementation,
                Source::type_definition(
                    self.module_id,
                    statement.range(),
                    self.depth,
                    name.to_string(),
                    format!("instance.{}.{}", class.name, member),
                ),
                target_class.clone(),
                class.clone(),
                &member,
                self.bindings.proof_scope(),
            )
            .map_err(|error| instance.typeclass.error(&error))?;
            self.push_node(Node::definition(project, self, definition));
            if let Some(claim) = generic_definition {
                self.push_node(Node::structural(
                    project,
                    self,
                    Proposition::new(
                        claim,
                        Source::type_definition(
                            self.module_id,
                            statement.range(),
                            self.depth,
                            name.to_string(),
                            format!("instance.{}.{}", class.name, member),
                        ),
                    ),
                ));
            }
        }
        self.add_other_lines(statement);
        Ok(())
    }

    /// Adds a statement to the environment.
    /// If the statement has a body, this call creates a sub-environment and adds the body
    /// to that sub-environment.
    pub fn add_statement(
        &mut self,
        project: &mut Project,
        statement: &Statement,
    ) -> compilation::Result<()> {
        if let StatementInfo::DocComment(text) = &statement.statement {
            self.pending_docs.push(statement.first_line(), text);
            self.add_other_lines(statement);
            return Ok(());
        }
        let docs = self.pending_docs.take(statement.first_line());
        // Failed statements must not leak partially resolved references. Move
        // the index aside so rollback never copies the module's earlier tokens.
        let previous = std::mem::take(&mut self.token_map);
        let line_count = self.line_types.len();
        let result = self.admit_statement(project, statement);
        let pending = std::mem::replace(&mut self.token_map, previous);
        if result.is_ok() {
            if let Some(text) = docs {
                self.document_declaration(statement, text);
            }
            self.token_map.commit(pending);
        } else {
            // Some declarations reserve their source lines before resolving the body.
            self.line_types.truncate(line_count);
        }
        result
    }

    fn document_declaration(&mut self, statement: &Statement, text: String) {
        let name = match &statement.statement {
            StatementInfo::Typeclass(ts) => {
                self.bindings
                    .document(LocalName::unqualified(ts.typeclass_name.text()), text);
                return;
            }
            StatementInfo::Type(ts) if ts.type_expr.is_axiom() => &ts.name,
            StatementInfo::Structure(ss) => &ss.name,
            StatementInfo::Inductive(is) => &is.name,
            StatementInfo::Let(ls) => &ls.name,
            StatementInfo::Define(ds) => &ds.name,
            StatementInfo::Theorem(ts) => match &ts.name {
                Some(name) => name,
                None => return,
            },
            StatementInfo::FunctionSatisfy(fs) => &fs.name,
            StatementInfo::VariableSatisfy(vs) => {
                for declaration in &vs.declarations {
                    self.bindings.document(
                        LocalName::unqualified(declaration.token().text()),
                        text.clone(),
                    );
                }
                return;
            }
            _ => return,
        };
        self.bindings.document(LocalName::unqualified(name), text);
    }

    fn admit_statement(
        &mut self,
        project: &mut Project,
        statement: &Statement,
    ) -> compilation::Result<()> {
        if !matches!(
            statement.statement,
            StatementInfo::Structure(_)
                | StatementInfo::Inductive(_)
                | StatementInfo::Class(_)
                | StatementInfo::Instance(_)
                | StatementInfo::Import(_)
        ) {
            return self.add_statement_inner(project, statement);
        }
        // Declaration admission is transactional; failures cannot leak temporary parameters,
        // generated members, proof facts, or source visibility into the parent environment.
        let bindings = self.bindings.clone();
        let definitions = self.definition_ranges.clone();
        let node_count = self.nodes.len();
        let explicit_false = self.includes_explicit_false;
        let result = self.add_statement_inner(project, statement);
        if result.is_err() {
            self.bindings = bindings;
            self.definition_ranges = definitions;
            self.nodes.truncate(node_count);
            self.includes_explicit_false = explicit_false;
        }
        result
    }

    fn add_claim_statement(
        &mut self,
        project: &Project,
        statement: &Statement,
        ps: &crate::statement::ClaimStatement,
    ) -> compilation::Result<()> {
        let claim = self
            .evaluator(project)
            .evaluate_value(&ps.claim, Some(&AcornType::Bool))?;
        let citation = self.bindings.is_citation(&claim, project);
        let proposition = Proposition::monomorphic(
            claim,
            Source::anonymous(self.module_id, statement.range(), self.depth),
        )
        .map_err(|error| statement.error(&error))?;
        self.includes_explicit_false = proposition.value == AcornValue::Bool(false);
        if citation {
            self.push_node(Node::structural(project, self, proposition));
            self.add_other_lines(statement);
        } else {
            let index = self.push_node(Node::claim(project, self, proposition));
            self.add_node_lines(index, &statement.range());
        }
        Ok(())
    }

    fn add_type_statement(
        &mut self,
        project: &Project,
        statement: &Statement,
        ts: &crate::statement::TypeStatement,
    ) -> compilation::Result<()> {
        self.add_other_lines(statement);
        self.bindings
            .check_typename_available(&ts.name, statement)?;
        if ts.type_expr.is_axiom() {
            self.bindings.add_data_type(&ts.name);
        } else {
            let potential = self
                .evaluator(project)
                .evaluate_potential_type(&ts.type_expr)?;
            self.bindings.add_potential_type_alias(&ts.name, potential);
        };
        self.definition_ranges
            .insert(LocalName::unqualified(&ts.name), statement.range());
        Ok(())
    }

    fn add_forall_statement(
        &mut self,
        project: &mut Project,
        statement: &Statement,
        fas: &crate::statement::ForAllStatement,
    ) -> compilation::Result<()> {
        if fas.body.is_empty() {
            // ForAll statements with an empty body can just be ignored
            return Ok(());
        }
        let mut args = vec![];
        for quantifier in &fas.quantifiers {
            let (arg_name, arg_type) = self.evaluator(project).evaluate_declaration(quantifier)?;
            args.push((arg_name, arg_type));
        }

        let block = Block::new(
            project,
            &self,
            vec![],
            args,
            BlockParams::ForAll,
            statement.first_line(),
            statement.last_line(),
            Some(&fas.body),
        )?;

        let (outer_claim, range) = block.externalize_last_claim(self, &fas.body.right_brace)?;

        let index = self.push_node(Node::new_block(
            project,
            self,
            block,
            Some(
                Proposition::monomorphic(
                    outer_claim,
                    Source::anonymous(self.module_id, range, self.depth),
                )
                .map_err(|error| statement.error(&error))?,
            ),
        ));
        self.add_node_lines(index, &statement.range());
        Ok(())
    }

    fn add_if_statement(
        &mut self,
        project: &mut Project,
        statement: &Statement,
        is: &crate::statement::IfStatement,
    ) -> compilation::Result<()> {
        let condition = self
            .evaluator(project)
            .evaluate_value(&is.condition, Some(&AcornType::Bool))?;
        let range = is.condition.range();
        let if_claim = self.add_conditional(
            project,
            condition.clone(),
            range,
            statement.first_line(),
            statement.last_line(),
            &is.body,
            None,
        )?;
        if let Some(else_body) = &is.else_body {
            self.add_conditional(
                project,
                condition.negate(),
                range,
                else_body.left_brace.line_number as u32,
                else_body.right_brace.line_number as u32,
                else_body,
                if_claim,
            )?;
        }
        Ok(())
    }

    fn add_import_statement(
        &mut self,
        project: &mut Project,
        statement: &Statement,
        is: &crate::statement::ImportStatement,
    ) -> compilation::Result<()> {
        self.add_other_lines(statement);

        // Give a local name to the imported module
        let component = is
            .components
            .last()
            .ok_or_else(|| statement.error("missing module name"))?;
        let local_name = component.text();
        self.bindings
            .check_unqualified_name_available(local_name, statement)?;
        let full_name = is.module_path();
        let module_id = match project.load_module_by_name(&full_name) {
            Ok(module_id) => module_id,
            Err(ImportError::Unavailable(error)) => {
                return Err(statement.error(&format!("import error: {error}")));
            }
            Err(ImportError::Circular(id)) => {
                let mut error =
                    statement.error(&format!("circular import of '{full_name}' module"));
                error.circular = Some(id);
                return Err(error);
            }
        };
        let Some(owner) = project.get_bindings(module_id) else {
            // The fundamental error is in the other module, not this one.
            return Err(Error::secondary(
                &statement.first_token,
                &statement.last_token,
                &format!("error in '{}' module", full_name),
            ));
        };
        self.token_map.record(
            component,
            TokenInfo::resolved(component, NamedEntity::Module(module_id)),
        );
        self.bindings.import_module(local_name, module_id);
        self.bindings
            .import_extensions(owner, local_name, statement)?;
        self.bindings.import_typeclass_signatures(owner);
        self.bindings.import_instance_members(owner);
        self.definition_ranges
            .insert(LocalName::unqualified(local_name), statement.range());

        // Bring the imported names into this environment
        for name in &is.names {
            self.bindings.import_name_with_tokens(
                project,
                module_id,
                name,
                Some(&mut self.token_map),
            )?;
            self.definition_ranges
                .insert(LocalName::unqualified(name.text()), statement.range());
        }

        Ok(())
    }

    fn add_numerals_statement(
        &mut self,
        project: &Project,
        statement: &Statement,
        ds: &crate::statement::NumeralsStatement,
    ) -> compilation::Result<()> {
        self.add_other_lines(statement);
        let acorn_type = self.evaluator(project).evaluate_type(&ds.type_expr)?;
        if let AcornType::Data(class, actuals) = acorn_type {
            if !actuals.is_empty() {
                return Err(ds
                    .type_expr
                    .error("numerals type cannot have type parameters"));
            }
            self.bindings.set_numerals(class);
            Ok(())
        } else {
            Err(ds.type_expr.error("numerals type must be a data type"))
        }
    }

    fn add_solve_statement(
        &mut self,
        project: &mut Project,
        statement: &Statement,
        ss: &crate::statement::SolveStatement,
    ) -> compilation::Result<()> {
        let target = self.evaluator(project).evaluate_value(&ss.target, None)?;
        let solve_range = Range {
            start: statement.first_token.start_pos(),
            end: ss.target.last_token().end_pos(),
        };

        let mut block = Block::new(
            project,
            &self,
            vec![],
            vec![],
            BlockParams::Solve(target.clone(), solve_range),
            statement.first_line(),
            statement.last_line(),
            Some(&ss.body),
        )?;

        let prop = match block.solves(self, &target) {
            Some((outer_claim, claim_range)) => {
                block.goal = None;
                Some(
                    Proposition::monomorphic(
                        outer_claim,
                        Source::anonymous(self.module_id, claim_range, self.depth),
                    )
                    .map_err(|error| statement.error(&error))?,
                )
            }
            None => None,
        };

        let index = self.push_node(Node::new_block(project, self, block, prop));
        self.add_node_lines(index, &statement.range());
        Ok(())
    }

    fn add_problem_statement(
        &mut self,
        project: &mut Project,
        statement: &Statement,
        body: &crate::statement::Body,
    ) -> compilation::Result<()> {
        let block = Block::new(
            project,
            &self,
            vec![],
            vec![],
            BlockParams::Problem,
            statement.first_line(),
            statement.last_line(),
            Some(body),
        )?;

        let index = self.push_node(Node::new_block(project, self, block, None));
        self.add_node_lines(index, &statement.range());
        Ok(())
    }

    fn add_match_statement(
        &mut self,
        project: &mut Project,
        statement: &Statement,
        ms: &crate::statement::MatchStatement,
    ) -> compilation::Result<()> {
        let scrutinee = self
            .evaluator(project)
            .evaluate_value(&ms.scrutinee, None)?;
        let scrutinee_type = scrutinee.get_type();
        let mut cases = vec![];
        let mut indices = vec![];
        let mut all_cases = false;
        for (pattern, body) in &ms.cases {
            let (constructor, args, index, total) = self
                .evaluator(project)
                .evaluate_pattern(&scrutinee_type, pattern)?;
            if indices.contains(&index) {
                return Err(pattern.error("duplicate pattern in match statement"));
            }
            indices.push(index);
            if total == indices.len() {
                all_cases = true;
            }
            cases.push((constructor, args, pattern, body));
        }
        if !all_cases {
            return Err(ms
                .scrutinee
                .error("not all cases are covered in match statement"));
        }
        // Build every case before changing the parent. A rejected body must not
        // leave earlier case claims or partial proof obligations behind.
        let mut blocks = vec![];
        let mut disjuncts = vec![];
        for (constructor, args, pattern, body) in cases {
            let params =
                BlockParams::MatchCase(scrutinee.clone(), constructor, args, pattern.range());
            let block = Block::new(
                project,
                self,
                vec![],
                vec![],
                params,
                body.left_brace.line_number,
                body.right_brace.line_number,
                Some(body),
            )?;
            let (claim, _) = block.externalize_last_claim(self, &body.right_brace)?;
            disjuncts.push(claim);
            blocks.push((block, body.range()));
        }

        // All branches are exhaustive and retain their own proof obligations.
        // Only their disjunction is usable after the complete case split.
        let mut exported = Some(AcornValue::reduce(BinaryOp::Or, disjuncts));
        let last = blocks.len() - 1;
        for (index, (block, range)) in blocks.into_iter().enumerate() {
            let proposition = if index == last {
                Some(
                    Proposition::monomorphic(
                        exported.take().unwrap(),
                        Source::anonymous(self.module_id, statement.range(), self.depth),
                    )
                    .map_err(|error| statement.error(&error))?,
                )
            } else {
                None
            };
            let node_index = self.push_node(Node::new_block(project, self, block, proposition));
            self.add_node_lines(node_index, &range);
        }
        self.add_line_types(
            LineType::Other,
            statement.last_line(),
            statement.last_line(),
        );
        Ok(())
    }

    fn add_statement_inner(
        &mut self,
        project: &mut Project,
        statement: &Statement,
    ) -> compilation::Result<()> {
        if self.includes_explicit_false {
            return Err(
                statement.error("an explicit 'false' may not be followed by other statements")
            );
        }
        match &statement.statement {
            StatementInfo::DocComment(_) => unreachable!("handled before proof statements"),
            StatementInfo::Type(ts) => self.add_type_statement(project, statement, ts),

            StatementInfo::Let(ls) => {
                self.add_other_lines(statement);
                self.add_let_statement(
                    project,
                    GlobalName::unqualified(self.module_id, ls.name.clone()).into(),
                    &[],
                    ls,
                    statement.range(),
                )
            }

            StatementInfo::Define(ds) => {
                self.add_other_lines(statement);
                self.add_define_statement(
                    project,
                    GlobalName::unqualified(self.module_id, ds.name.clone()).into(),
                    None,
                    &[],
                    ds,
                    statement.range(),
                )
            }

            StatementInfo::Theorem(ts) => self.add_theorem_statement(project, statement, ts),

            StatementInfo::Claim(ps) => self.add_claim_statement(project, statement, ps),

            StatementInfo::ForAll(fas) => self.add_forall_statement(project, statement, fas),

            StatementInfo::If(is) => self.add_if_statement(project, statement, is),

            StatementInfo::VariableSatisfy(vss) => {
                self.add_variable_satisfy_statement(project, statement, vss)
            }

            StatementInfo::FunctionSatisfy(fss) => {
                self.add_function_satisfy_statement(project, statement, fss)
            }

            StatementInfo::Structure(ss) => self.add_structure_statement(project, statement, ss),

            StatementInfo::Inductive(is) => self.add_inductive_statement(project, statement, is),

            StatementInfo::Import(is) => self.add_import_statement(project, statement, is),

            StatementInfo::Class(cs) => self.add_class_statement(project, statement, cs),

            StatementInfo::Numerals(ds) => self.add_numerals_statement(project, statement, ds),

            StatementInfo::Solve(ss) => self.add_solve_statement(project, statement, ss),

            StatementInfo::Problem(body) => self.add_problem_statement(project, statement, body),

            StatementInfo::Typeclass(ts) => self.add_typeclass_statement(project, statement, ts),

            StatementInfo::Instance(instance) => {
                self.add_instance_statement(project, statement, instance)
            }

            StatementInfo::Match(ms) => self.add_match_statement(project, statement, ms),
        }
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

/// Methods used for integration testing.
impl Environment {
    /// Create a test version of the environment.
    pub fn test() -> Self {
        use crate::module::FIRST_NORMAL;
        Environment::new(FIRST_NORMAL)
    }

    // Compatibility entry point for callers using the original constructor name.
    pub fn new_test() -> Self {
        Self::test()
    }

    /// Adds a possibly multi-line statement to the environment.
    /// Panics on failure.
    pub fn add(&mut self, input: &str) {
        let tokens = Token::scan_with_start_line(input, self.next_line());
        if let Err(e) = self.add_tokens(&mut Project::new_mock(), tokens) {
            panic!("error in add_tokens: {}", e);
        }
    }

    /// Makes sure the lines are self-consistent
    pub fn check_lines(&self) {
        // Check that each proposition's block covers the lines it claims to cover
        for (line, line_type) in self.line_types.iter().enumerate() {
            if let LineType::Node(prop_index) = line_type {
                let prop = &self.nodes[*prop_index];
                if let Some(block) = prop.get_block() {
                    assert!(block.env.covers_line(self.first_line + line as u32));
                }
            }
        }

        // Recurse
        for prop in &self.nodes {
            if let Some(block) = prop.get_block() {
                block.env.check_lines();
            }
        }
    }

    /// Expects the given line to be bad
    pub fn bad(&mut self, input: &str) {
        let mut tokens = TokenIter::new(Token::scan_with_start_line(input, self.next_line()));
        if let Ok((Some(statement), _)) = Statement::parse(&mut tokens, false) {
            assert!(
                self.add_statement(&mut Project::new_mock(), &statement)
                    .is_err(),
                "expected error in: {}",
                input
            );
        }
    }

    /// Check that the given name actually does have this type in the environment.
    pub fn expect_type(&mut self, name: &str, type_string: &str) {
        self.bindings.expect_type(name, type_string)
    }

    /// Check that the given name is defined to be this value
    pub fn expect_def(&mut self, name: &str, value_string: &str) {
        let env_value = match self.bindings.get_definition(name) {
            Some(t) => t,
            None => panic!("{} not found in environment", name),
        };
        assert_eq!(env_value.to_string(), value_string);
    }

    /// Assert that these two names are defined to equal the same thing
    pub fn assert_def_eq(&self, name1: &str, name2: &str) {
        let def1 = self.bindings.get_definition(name1).unwrap();
        let def2 = self.bindings.get_definition(name2).unwrap();
        assert_eq!(def1, def2);
    }

    /// Assert that these two names are defined to be different things
    pub fn assert_def_ne(&self, name1: &str, name2: &str) {
        let def1 = self.bindings.get_definition(name1).unwrap();
        let def2 = self.bindings.get_definition(name2).unwrap();
        assert_ne!(def1, def2);
    }
}

#[cfg(test)]
mod theorem_scope_tests {
    use super::*;

    #[test]
    fn lookup_does_not_require_a_child_node_or_a_generated_definition() {
        let mut env = Environment::new_test();
        env.add("theorem goal<T> { true }");
        // Model an empty proof block without the synthesized theorem identity.
        env.nodes
            .last_mut()
            .unwrap()
            .block_mut()
            .unwrap()
            .env
            .nodes
            .clear();
        assert!(env.get_bindings("goal").unwrap().has_type_name("T"));
    }
}

#[cfg(test)]
mod definition_range_tests {
    use super::*;
    use crate::constant_name::LocalConstantName;

    #[test]
    fn failed_member_admission_restores_the_complete_typed_range_map() {
        let mut env = Environment::new_test();
        env.add(
            "inductive State {
 clean
}",
        );
        let before = env.definition_ranges.clone();
        env.bad(
            "class State {
 let temporary: Bool = true
 let invalid: Missing = axiom
}",
        );
        assert_eq!(env.definition_ranges, before);
        assert!(!env.bindings.has_constant_name("State.temporary"));
        env.add(
            "class State {
 let temporary: Bool = true
}",
        );
        assert!(env
            .definition_ranges
            .contains_key(&LocalConstantName::attribute("State", "temporary")));
        assert!(!env
            .definition_ranges
            .contains_key(&LocalConstantName::unqualified("State.temporary")));
    }
}

#[cfg(test)]
mod declaration_owner_tests {
    use super::*;

    #[test]
    fn a_foreign_ordinary_definition_cannot_capture_a_local_spelling() {
        let env = Environment::new_test();
        let owned = GlobalName::unqualified(env.module_id, "flag".into());
        let other = GlobalName::unqualified(env.module_id + 1, "flag".into());
        assert!(env.declaration_identity(other.into()).is_err());
        assert_eq!(
            env.declaration_identity(owned.into()),
            Ok(LocalName::unqualified("flag"))
        );
    }

    #[test]
    fn foreign_instance_descriptors_fail_before_let_or_define_publication() {
        for source in [
            "let flag: Bool = true",
            "define flag(self) -> Bool { true }",
        ] {
            let mut env = Environment::new_test();
            env.add("typeclass T: Marked {\n flag: Bool\n}\ninductive State {\n only\n}");
            let project = Project::new_mock();
            let statement = Statement::parse_str(source).unwrap();
            let nodes = env.nodes.len();
            let line = env.last_line();
            let ranges = env.definition_ranges.clone();
            let scope = env.bindings.proof_scope().clone();
            let class = Typeclass {
                module_id: env.module_id,
                name: "Marked".into(),
            };
            let descriptor = DefinedName::instance(
                &class,
                "flag",
                Class::new(env.module_id + 1, "State".into()),
            );
            let target = env.bindings.get_type_for_name("State").unwrap().clone();
            let error = match &statement.statement {
                StatementInfo::Let(ls) => env
                    .add_let_statement(&project, descriptor, &[], ls, statement.range())
                    .unwrap_err(),
                StatementInfo::Define(ds) => env
                    .add_define_statement(
                        &project,
                        descriptor,
                        Some(&target),
                        &[],
                        ds,
                        statement.range(),
                    )
                    .unwrap_err(),
                _ => unreachable!(),
            };
            assert_eq!(
                error.message(),
                "instance declaration target belongs to a different module"
            );
            assert_eq!(env.nodes.len(), nodes);
            assert_eq!(env.last_line(), line);
            assert_eq!(env.definition_ranges, ranges);
            assert_eq!(env.bindings.proof_scope(), &scope);
            assert!(!env.bindings.name_in_use("State.Marked.flag"));
            env.add("instance State: Marked {\n let flag: Bool = true\n}");
            assert!(env
                .bindings
                .get_constant_value("State.Marked.flag")
                .is_some());
        }
    }
}

#[cfg(test)]
mod reference_tests {
    use super::*;

    #[test]
    fn constructor_reference_keeps_its_resolved_value() {
        let mut env = Environment::test();
        env.add("inductive Nat {\n 0\n suc(Nat)\n}\nlet one: Nat = Nat.suc(Nat.0)\nlet two: Nat = Nat.suc(one)");
        let constructor = env.get_token_info(4, 19).unwrap();
        assert_eq!(constructor.text, "suc");
        assert!(constructor.value().is_some());
        assert_eq!(env.get_token_info(5, 24).unwrap().text, "one");
    }

    #[test]
    fn child_references_are_visible_only_inside_their_proof() {
        let mut env = Environment::test();
        env.add("theorem identity(p: Bool) { p implies p } by {\n p\n}");
        let position = Position::new(1, 1);
        assert!(env.get_token_info(1, 1).is_none());
        let (scope, range, info) = env.find_token(position).unwrap();
        assert!(std::ptr::eq(scope, env.env_for_line(1)));
        assert!(!std::ptr::eq(scope, &env));
        assert_eq!(range.start, position);
        assert_eq!(info.text, "p");
        assert!(env.find_token(Position::new(2, 1)).is_none());
    }

    #[test]
    fn comments_separators_and_end_positions_are_not_references() {
        let mut env = Environment::test();
        env.add("inductive Nat {\n 0\n suc(Nat)\n}\n// Nat.suc\n// padding\nlet one: Nat = Nat.suc(Nat.0)");
        assert!(env.get_token_info(4, 7).is_none());
        for (column, name) in [
            (15, "Nat"),
            (19, "suc"),
            (21, "suc"),
            (23, "Nat"),
            (27, "0"),
        ] {
            assert_eq!(env.get_token_info(6, column).unwrap().text, name);
        }
        for column in [14, 18, 22, 26, 28, 30] {
            assert!(env.get_token_info(6, column).is_none());
        }
    }

    #[test]
    fn scoped_function_body_records_locals_and_qualified_calls() {
        let mut env = Environment::test();
        env.add("inductive Nat {\n 0\n suc(Nat)\n}\nlet one: Nat = Nat.suc(Nat.0)\ndefine make_nat(odd: Bool) -> Nat {\n if odd {\n  one\n } else {\n  Nat.suc(one)\n }\n}");
        assert_eq!(
            env.get_token_info(5, 21).unwrap().entity,
            NamedEntity::Type(AcornType::Bool)
        );
        assert!(env.get_token_info(5, 25).is_none());
        assert_eq!(env.get_token_info(5, 30).unwrap().to_string(), "type Nat");
        assert_eq!(env.get_token_info(6, 4).unwrap().to_string(), "odd: Bool");
        let one = env
            .get_token_info(7, 2)
            .unwrap()
            .value()
            .unwrap()
            .constant_name()
            .unwrap();
        assert_eq!(one.module_id, env.module_id);
        assert_eq!(one.to_string(), "one");
        assert_eq!(
            env.get_token_info(9, 2).unwrap().entity,
            env.get_token_info(5, 30).unwrap().entity
        );
        assert!(env.get_token_info(9, 5).is_none());
        let constructor = env.get_token_info(9, 6).unwrap();
        assert_eq!(constructor.text, "suc");
        assert_eq!(
            constructor.entity,
            env.get_token_info(4, 19).unwrap().entity
        );
        assert_eq!(
            env.get_token_info(9, 10)
                .unwrap()
                .value()
                .unwrap()
                .constant_name(),
            Some(one)
        );
    }

    #[test]
    fn additional_fragments_keep_previous_source_positions() {
        let mut env = Environment::test();
        env.add("let p: Bool = axiom\nlet q: Bool = p");
        env.add("// next fragment\n\nlet r: Bool = q");
        assert_eq!(env.get_token_info(1, 14).unwrap().text, "p");
        assert!(env.get_token_info(2, 14).is_none());
        assert_eq!(env.get_token_info(4, 14).unwrap().text, "q");
        assert_eq!(env.last_line(), 4);
    }

    #[test]
    fn witness_references_use_the_named_constant() {
        let mut env = Environment::test();
        let source = "let chosen: Bool satisfy { chosen = true }";
        env.add(source);
        let info = env
            .get_token_info(0, source.rfind("chosen").unwrap() as u32)
            .unwrap();
        let name = info.value().unwrap().constant_name().unwrap();
        assert_eq!(name.to_string(), "chosen");
        assert_eq!(name.module_id, env.module_id);
    }

    #[test]
    fn match_constructor_and_arm_references_are_recorded_once() {
        let mut env = Environment::test();
        env.add("inductive Foo {\n bar(Bool)\n baz(Bool)\n}\ndefine extract(v: Foo) -> Bool {\n match v {\n  Foo.bar(b) { b }\n  Foo.baz(c) { c }\n }\n}");
        assert_eq!(env.get_token_info(6, 6).unwrap().text, "bar");
        assert_eq!(env.get_token_info(6, 15).unwrap().to_string(), "b: Bool");
        assert_eq!(env.get_token_info(7, 6).unwrap().text, "baz");
        assert_eq!(env.get_token_info(7, 15).unwrap().to_string(), "c: Bool");
    }

    #[test]
    fn annotations_and_body_references_share_source_coordinates() {
        let mut env = Environment::test();
        env.add("inductive Nat {\n 0\n suc(Nat)\n}\n// marker\n// columns\nlet one: Nat = Nat.suc(Nat.0)");
        assert_eq!(env.get_token_info(6, 9).unwrap().to_string(), "type Nat");
        assert_eq!(env.get_token_info(6, 19).unwrap().text, "suc");
        env.add("define identity(n: Nat) -> Nat { n }");
        assert_eq!(env.get_token_info(7, 19).unwrap().to_string(), "type Nat");
        assert_eq!(env.get_token_info(7, 27).unwrap().to_string(), "type Nat");
        assert_eq!(env.get_token_info(7, 33).unwrap().to_string(), "n: Nat");
    }

    #[test]
    fn generic_annotation_records_constructor_and_actual_type() {
        let mut env = Environment::test();
        env.add("inductive Box<T> {\n new(T)\n}\nlet boxed: Box<Bool> = axiom");
        assert_eq!(env.get_token_info(3, 11).unwrap().to_string(), "type Box");
        assert_eq!(env.get_token_info(3, 15).unwrap().to_string(), "type Bool");
    }

    #[test]
    fn a_rejected_fragment_preserves_the_previous_index() {
        let mut env = Environment::test();
        env.add("let p: Bool = axiom\nlet q: Bool = p");
        env.bad("let x: Bool = q and missing");
        assert_eq!(env.get_token_info(1, 14).unwrap().text, "p");
        assert!(env.get_token_info(2, 14).is_none());
        assert_eq!(env.last_line(), 1);
        assert!(env.get_token_info(0, 14).is_none());
        env.add("let r: Bool = q");
        assert_eq!(env.get_token_info(2, 14).unwrap().text, "q");
    }

    #[test]
    fn nested_binders_record_their_own_argument_types() {
        let mut env = Environment::test();
        env.add("define constant(p: Bool) -> Bool -> Bool { function(q: Bool) { p } }");
        assert_eq!(env.get_token_info(0, 19).unwrap().text, "Bool");
        assert_eq!(env.get_token_info(0, 28).unwrap().text, "Bool");
        assert!(env.get_token_info(0, 33).is_none());
        assert_eq!(env.get_token_info(0, 36).unwrap().text, "Bool");
        assert_eq!(env.get_token_info(0, 55).unwrap().text, "Bool");
        assert_eq!(env.get_token_info(0, 63).unwrap().to_string(), "p: Bool");
    }
    #[test]
    fn inferred_generic_body_keeps_type_and_local_references() {
        let mut env = Environment::test();
        env.add("let id<T> = function(x: T) { x }");
        assert_eq!(env.get_token_info(0, 24).unwrap().text, "T");
        assert!(matches!(
            env.get_token_info(0, 29).unwrap().value(),
            Some(AcornValue::Variable(..))
        ));
    }
    fn zero_instance() -> Environment {
        let mut env = Environment::test();
        env.add("inductive Nat {\n 0\n suc(Nat)\n}\ntypeclass Z: HasZero {\n 0: Z\n}\ninstance Nat: HasZero {\n let 0 = Nat.0\n}");
        env
    }

    #[test]
    fn instance_target_records_the_validated_concrete_type() {
        let env = zero_instance();
        assert_eq!(env.get_token_info(7, 9).unwrap().to_string(), "type Nat");
        assert!(env.get_token_info(7, 12).is_none());
    }
    #[test]
    fn instance_references_distinguish_interface_from_implementation() {
        let env = zero_instance();
        assert_eq!(
            env.get_token_info(7, 14).unwrap().to_string(),
            "typeclass HasZero"
        );
        assert_eq!(
            env.get_token_info(8, 9).unwrap().entity,
            env.get_token_info(7, 9).unwrap().entity
        );
        let zero = env.get_token_info(8, 13).unwrap();
        assert_eq!(zero.text, "0");
        assert_eq!(
            zero.value().unwrap().constant_name().unwrap().module_id,
            env.module_id
        );
    }
    fn bounded_proof() -> Environment {
        let mut env = zero_instance();
        env.add("theorem keep<Z: HasZero>(a: Z) {\n a = a and Z.0 = Z.0\n} by {\n let b: Z = a\n}");
        env
    }

    #[test]
    fn proof_references_stay_out_of_the_module_index() {
        let env = bounded_proof();
        assert!(env.get_token_info(13, 8).is_none());
        assert!(env.get_token_info(13, 12).is_none());
        assert!(env.get_token_info(11, 1).unwrap().value().is_some());
    }
    #[test]
    fn bounds_in_signatures_and_inferred_constants_keep_their_class() {
        let mut env = bounded_proof();
        env.add("let id<T: HasZero> = function(x: T) { x }");
        let class = &env.get_token_info(7, 14).unwrap().entity;
        assert_eq!(&env.get_token_info(10, 16).unwrap().entity, class);
        assert_eq!(&env.get_token_info(15, 10).unwrap().entity, class);
    }
    #[test]
    fn bounded_claim_and_body_are_indexed_in_their_evaluation_scopes() {
        let env = bounded_proof();
        assert_eq!(env.get_token_info(10, 28).unwrap().text, "Z");
        for (col, name) in [(1, "a"), (11, "Z"), (13, "0")] {
            assert_eq!(env.get_token_info(11, col).unwrap().text, name);
        }
        let proof = env.env_for_line(13);
        assert_eq!(proof.get_token_info(13, 8).unwrap().text, "Z");
        assert!(std::ptr::eq(env.env_for_line(14), &env));
    }
    #[test]
    fn lookup_returns_the_proof_scope_for_type_and_value_uses() {
        let env = bounded_proof();
        let (scope, _, ty) = env.find_token(Position::new(13, 8)).unwrap();
        let (value_scope, _, arg) = env.find_token(Position::new(13, 12)).unwrap();
        assert!(std::ptr::eq(scope, value_scope));
        assert!(!std::ptr::eq(scope, &env));
        assert_eq!(ty.text, "Z");
        assert_eq!(arg.text, "a");
        assert!(arg.value().is_some());
    }
    #[test]
    fn adjacent_documentation_is_stored_once_per_binding() {
        let mut env = Environment::test();
        env.add(
            "/// First line\n///\n/// Last line\nlet flag: Bool = axiom\nlet other: Bool = axiom",
        );
        let flag = LocalName::unqualified("flag");
        assert_eq!(
            env.bindings.documentation(&flag),
            Some("First line\n\nLast line")
        );
        assert_eq!(
            env.bindings.documentation(&LocalName::unqualified("other")),
            None
        );
        let mut child = env.child(5, false);
        child.add("/// Child\nlet local: Bool = axiom");
        assert_eq!(
            child.bindings.documentation(&flag),
            env.bindings.documentation(&flag)
        );
        assert!(env
            .bindings
            .documentation(&LocalName::unqualified("local"))
            .is_none());
    }
    #[test]
    fn documentation_is_scoped_to_named_declarations_and_members() {
        let mut env = Environment::test();
        env.add("/// Negate\ndefine flip(p: Bool) -> Bool { not p }\n/// Identity\ntheorem identity(p: Bool) { p implies p }\n/// Chosen\nlet chosen: Bool satisfy { chosen = true }\ntype Nat: axiom\nclass Nat {\n /// Origin\n let zero: Nat = axiom\n}");
        for (name, doc) in [
            ("flip", "Negate"),
            ("identity", "Identity"),
            ("chosen", "Chosen"),
        ] {
            assert_eq!(
                env.bindings.documentation(&LocalName::unqualified(name)),
                Some(doc)
            );
        }
        assert_eq!(
            env.bindings
                .documentation(&LocalName::attribute("Nat", "zero")),
            Some("Origin")
        );
    }
    #[test]
    fn unused_documentation_never_leaks_past_a_boundary() {
        for gap in ["\n", "// stop\n", "theorem { true }\n"] {
            let mut env = Environment::test();
            env.add(&format!("/// Detached\n{gap}let next: Bool = axiom"));
            assert!(env
                .bindings
                .documentation(&LocalName::unqualified("next"))
                .is_none());
        }
        for bad in ["let failed: Bool = missing", "let ="] {
            let mut env = Environment::test();
            let input = format!("/// Rejected\n{bad}");
            assert!(env
                .add_tokens(&mut Project::new_mock(), Token::scan(&input))
                .is_err());
            env.add("let next: Bool = axiom");
            assert!(env
                .bindings
                .documentation(&LocalName::unqualified("next"))
                .is_none());
        }
    }
    #[test]
    fn rejected_statement_does_not_publish_partial_references() {
        let mut env = Environment::test();
        env.add("let p: Bool = axiom\nlet q: Bool = p");
        let reference = env.get_token_info(1, 14).unwrap();
        assert_eq!(reference.text, "p");
        let child = env.child(2, false);
        assert!(child.get_token_info(1, 14).is_none());
        let tokens = Token::scan("\n\nlet r: Bool = q and missing");
        assert!(env.add_tokens(&mut Project::new_mock(), tokens).is_err());
        assert!(env.get_token_info(2, 14).is_none());
        assert_eq!(env.get_token_info(1, 14).unwrap().text, "p");
    }
}
