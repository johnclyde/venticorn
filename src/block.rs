// Modified for Venticorn.

use std::borrow::Cow;
use std::collections::{BTreeMap, HashMap};
use std::fmt;

use tower_lsp::lsp_types::Range;

use crate::acorn_type::{AcornType, TypeParam};
use crate::acorn_value::AcornValue;
use crate::atom::AtomId;
use crate::compilation::{self, ErrorSource};
use crate::environment::{Environment, LineType};
use crate::fact::{DefinitionFact, Fact};
use crate::goal::Goal;
use crate::names::LocalName;
use crate::project::{ImportFilter, Project};
use crate::proof_step::Truthiness;
use crate::proposition::Proposition;
use crate::source::Source;
use crate::statement::Body;
use crate::token::Token;
use std::sync::Arc;

/// A proof scope with its own declarations and obligations. The enclosing
/// environment sees the exported claim, while local helpers stay in the block.
pub struct Block {
    // Advice identity does not require an exported Boolean fact.
    advisory_name: Option<String>,
    // Scope before entering any child; the containing goal uses the final block scope.
    proof_scope: crate::proof_scope::ProofScope,
    // The generic types that this block is polymorphic over.
    // Internally to the block, these are fixed arbitrary types.
    // Externally, these are generic data types.
    type_params: Vec<String>,

    // The arguments to this block, from forall or theorem parameters.
    // Pattern variables are constrained by their match case and are stored separately.
    // Internally to the block, the arguments are constants.
    // Externally, these arguments are variables.
    args: Vec<(String, AcornType)>,

    /// Terminal obligations follow every body statement. They share its final
    /// lexical scope but cannot supply premises to themselves or each other.
    pub goals: Box<[Goal]>,

    // The environment created inside the block.
    pub env: Environment,
}

// The different ways to construct a block
pub enum BlockParams<'a> {
    // (theorem name, theorem range, premise, goal)
    //
    // The premise and goal are unbound, to be proved based on the args of the theorem.
    //
    // The theorem should already be defined by this name in the external environment.
    // It is either a bool, or a function from something -> bool.
    // The meaning of the theorem is that it is true for all args.
    //
    // The premise is optional.
    Theorem(
        Option<&'a str>,
        Range,
        Option<(AcornValue, Range)>,
        AcornValue,
    ),

    // The assumption to be used by the block, and the range of this assumption.
    Conditional(&'a AcornValue, Range),

    // (unbound goal, function return type, range of condition)
    // This goal has one more unbound variable than the block args account for.
    // The last one, we are trying to prove there exists a variable that satisfies the goal.
    FunctionSatisfy(AcornValue, AcornType, Range),

    // MatchCase represents a single case within a match statement.
    // The scrutinee, constructor, pattern arguments, and source range of the pattern.
    MatchCase(AcornValue, AcornValue, Vec<(String, AcornType)>, Range),

    // The value is the boolean existence condition that we must prove is true, in order
    // for the constraint to express an inhabited type.
    // The range is of the constraint portion of the statement.
    Constraint(AcornValue, Range),

    // A concrete instance must establish every lowered class condition. The
    // caller has already denied the instance's own membership in the parent
    // environment, before this block and any of its children are constructed.
    // The goal itself is never introduced as a premise or identity definition.
    Instance(AcornValue, Range),

    // No special params needed
    ForAll,
    Problem,
}

impl Block {
    pub(crate) fn proof_nodes(&self) -> &[Node] {
        &self.env.nodes
    }

    pub(crate) fn with_advisory_name(mut self, name: String) -> Self {
        self.advisory_name = Some(name);
        self
    }

    /// Membership evidence available before the first statement in this block.
    pub fn entry_scope(&self) -> &crate::proof_scope::ProofScope {
        &self.proof_scope
    }

    pub fn new(
        project: &mut Project,
        env: &Environment,
        type_params: Vec<TypeParam>,
        args: Vec<(String, AcornType)>,
        params: BlockParams,
        first_token: &Token,
        last_token: &Token,
        body: Option<&Body>,
    ) -> compilation::Result<Block> {
        let (first_line, last_line) = (first_token.line_number, last_token.line_number);
        let mut subenv = env.child(first_line, body.is_none());

        // Inside the block, each declared type parameter is fixed but arbitrary.
        let param_pairs: Vec<(String, AcornType)> = type_params
            .iter()
            .map(|param| {
                (
                    param.name.clone(),
                    subenv.bindings.add_arbitrary_type_param(param.clone()),
                )
            })
            .collect();

        // Inside the block, the arguments are constants. Keep values only for
        // goal kinds that bind them, rather than cloning every local declaration.
        let needs_internal_args = matches!(
            &params,
            BlockParams::Theorem(..) | BlockParams::FunctionSatisfy(..)
        );
        let mut internal_args = Vec::new();
        for (arg_name, generic_arg_type) in &args {
            let specific_arg_type = generic_arg_type.instantiate(&param_pairs);
            let value = subenv.bindings.bind_parameter(arg_name, specific_arg_type);
            if needs_internal_args {
                internal_args.push(
                    value.clone().resolved().ok_or_else(|| {
                        first_token.error("expected a monomorphic block argument")
                    })?,
                );
            }
        }

        // A theorem's bound goal belongs to its proof scope. Existential and
        // instance/constraint obligations are declared in the containing scope.
        let goal_depth = if matches!(&params, BlockParams::Theorem(..)) {
            subenv.depth
        } else {
            env.depth
        };
        let mut goal = match params {
            BlockParams::Conditional(condition, range) => {
                subenv.push_node(Node::structural(
                    project,
                    &subenv,
                    Proposition::new(
                        condition.clone(),
                        Source::premise(env.module_id, range, subenv.depth),
                    ),
                ));
                None
            }
            BlockParams::Theorem(theorem_name, theorem_range, premise, unbound_goal) => {
                if let Some(name) = theorem_name {
                    // Within the theorem block, the theorem is treated like a function,
                    // with propositions to define its identity.
                    // This makes it less annoying to define inductive hypotheses.
                    subenv
                        .try_add_definition_named(project, &LocalName::unqualified(name))
                        .map_err(|message| first_token.error(&message))?;
                }

                if let Some((unbound_premise, premise_range)) = premise {
                    // Add the premise to the environment, when proving the theorem.
                    // The premise is unbound, so we need to bind the block's arg values.
                    let bound =
                        unbound_premise
                            .instantiate(&param_pairs)
                            .bind_values(0, 0, &internal_args);

                    subenv.push_node(Node::structural(
                        project,
                        &subenv,
                        Proposition::new(
                            bound,
                            Source::premise(env.module_id, premise_range, subenv.depth),
                        ),
                    ));
                }

                // We can prove the goal either in bound or in function form
                let bound_goal =
                    unbound_goal
                        .instantiate(&param_pairs)
                        .bind_values(0, 0, &internal_args);
                Some(Proposition::new(
                    bound_goal,
                    Source::theorem(
                        false,
                        env.module_id,
                        theorem_range,
                        goal_depth,
                        theorem_name.map(|s| s.to_string()),
                    ),
                ))
            }
            BlockParams::FunctionSatisfy(unbound_goal, return_type, range) => {
                // In the block, we need to prove this goal in bound form, so bind args to it.
                // The partial goal has variables 0..args.len() bound to the block's args,
                // but there is one last variable that needs to be existentially quantified.
                let partial_goal = unbound_goal.bind_values(0, 0, &internal_args);
                let bound_goal = AcornValue::exists(vec![return_type], partial_goal);
                let prop = Proposition::new(
                    bound_goal,
                    Source::anonymous(env.module_id, range, goal_depth),
                );
                Some(prop)
            }
            BlockParams::MatchCase(scrutinee, constructor, pattern_args, range) => {
                // Each pattern variable is a local constant constrained by this case.
                let mut arg_values = vec![];
                for (arg_name, arg_type) in pattern_args {
                    let value = subenv.bindings.bind_parameter(&arg_name, arg_type).clone();
                    arg_values.push(value.resolved().ok_or_else(|| {
                        first_token.error("expected a monomorphic pattern argument")
                    })?);
                }
                let applied = AcornValue::apply(constructor, arg_values);
                let equality = AcornValue::equals(scrutinee, applied);
                subenv.push_node(Node::structural(
                    project,
                    &subenv,
                    Proposition::new(
                        equality,
                        Source::premise(env.module_id, range, subenv.depth),
                    ),
                ));
                None
            }
            BlockParams::Constraint(constraint, range)
            | BlockParams::Instance(constraint, range) => {
                // The condition is a goal only, never an assumed theorem.
                Some(Proposition::new(
                    constraint,
                    Source::anonymous(env.module_id, range, goal_depth),
                ))
            }
            BlockParams::ForAll | BlockParams::Problem => None,
        };

        if let Some(goal) = &mut goal {
            goal.source.depth = goal_depth;
        }

        match body {
            Some(body) => {
                subenv.add_line_types(
                    LineType::Opening,
                    first_line,
                    body.left_brace.line_number as u32,
                );
                for s in &body.statements {
                    subenv.add_statement(project, s)?;
                }
                subenv.add_line_types(
                    LineType::Closing,
                    body.right_brace.line_number as u32,
                    body.right_brace.line_number as u32,
                );
            }
            None => {
                // The subenv is an implicit block, so consider all the lines to be "opening".
                subenv.add_line_types(LineType::Opening, first_line, last_line);
            }
        };
        // Capture the scope and inconsistency policy only after processing the body.
        let goal = goal
            .map(|g| Goal::block(&subenv, g))
            .transpose()
            .map_err(|message| first_token.error(&message))?;
        Ok(Block {
            advisory_name: None,
            proof_scope: env.bindings.proof_scope().clone(),
            type_params: type_params.into_iter().map(|p| p.name).collect(),
            args,
            env: subenv,
            goals: goal.into_iter().collect(),
        })
    }

    // Convert a boolean value from the block's environment to a value in the outer environment.
    fn externalize_bool(
        &self,
        outer_env: &Environment,
        inner_value: &AcornValue,
    ) -> Result<AcornValue, String> {
        // The constants that were block arguments will export as "forall" variables.
        let mut forall_names: Vec<String> = vec![];
        let mut forall_types: Vec<AcornType> = vec![];
        for (name, t) in &self.args {
            forall_names.push(name.clone());
            forall_types.push(t.clone());
        }

        // Find all unexportable constants
        let mut unexportable = BTreeMap::new();
        outer_env
            .bindings
            .find_unknown_local_constants(inner_value, &mut unexportable)?;

        // Unexportable constants that are not arguments export as "exists" variables.
        let mut exists_names = vec![];
        let mut exists_types = vec![];
        // Witness positions are part of the exported proposition and certificate.
        // Collect in name order so the slots survive project reloads.
        for (name, t) in unexportable {
            if forall_names.contains(&name) {
                continue;
            }
            exists_names.push(name);
            exists_types.push(t);
        }

        // Internal variables need to be shifted over
        let shift_amount = (forall_names.len() + exists_names.len()) as AtomId;

        // The forall must be outside the exists, so order stack variables appropriately
        let mut map: HashMap<String, AtomId> = HashMap::new();
        for (i, name) in forall_names
            .into_iter()
            .chain(exists_names.into_iter())
            .enumerate()
        {
            map.insert(name, i as AtomId);
        }

        // Replace all of the constants that only exist in the inside environment
        let replaced = inner_value.clone().insert_stack(0, shift_amount);
        let replaced = replaced.replace_constants(0, &|c, _depth| {
            // These variables already refer to the enclosing exported quantifiers.
            if c.global_name().module_id == outer_env.module_id {
                let LocalName::Unqualified(name) = &c.global_name().local_name else {
                    return None;
                };
                map.get(name)
                    .map(|i| AcornValue::Variable(*i, c.instance_type.clone()))
            } else {
                None
            }
        });
        Ok(
            AcornValue::forall(forall_types, AcornValue::exists(exists_types, replaced))
                .parametrize(self.env.module_id, &self.type_params),
        )
    }

    // Returns a claim usable in the outer environment, and a range where it comes from.
    // Compatibility name for moving a block result into the enclosing scope.
    pub fn export_last_claim(
        &self,
        outer_env: &Environment,
        token: &Token,
    ) -> compilation::Result<(AcornValue, Range)> {
        self.externalize_last_claim(outer_env, token)
    }

    pub fn externalize_last_claim(
        &self,
        outer_env: &Environment,
        token: &Token,
    ) -> compilation::Result<(AcornValue, Range)> {
        let proposition = self
            .env
            .nodes
            .last()
            .and_then(Node::proposition)
            .ok_or_else(|| token.error("expected a claim in this block"))?;
        let (inner_claim, range) = (&proposition.value, proposition.source.range);
        let outer_claim = self
            .externalize_bool(outer_env, inner_claim)
            .map_err(|message| token.error(&message))?;
        Ok((outer_claim, range))
    }
}

// Logically, the Environment is arranged like a tree structure.
// There are three types of nodes.
// 1. Structural nodes, that we can assume without proof
// 2. Plain claims, that we need to prove
// 3. Nodes with blocks, where we need to recurse into the block and prove those nodes.
pub struct Node {
    codegen_position: usize,
    // Captured before the declaration enters the enclosing scope.
    proof_scope: crate::proof_scope::ProofScope,
    kind: NodeKind,
}

// Private variants prevent constructing a node without its captured scope.
enum NodeKind {
    Structural(Fact),
    Claim(Arc<Proposition>),
    Block(Block, Option<Fact>),
}

impl fmt::Display for Node {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.kind {
            NodeKind::Structural(fact) => write!(f, "structural: {fact}"),
            NodeKind::Claim(prop) => write!(f, "claim: {prop}"),
            NodeKind::Block(_, Some(fact)) => write!(f, "block: {fact}"),
            NodeKind::Block(_, None) => f.write_str("block without an exported fact"),
        }
    }
}

impl Node {
    // The declaration's stored fact, preserving its source and effective role.
    pub fn get_fact(&self) -> Option<Fact> {
        match &self.kind {
            NodeKind::Structural(fact) => Some(fact.clone()),
            NodeKind::Claim(proposition) => Some(Fact::Proposition(proposition.clone())),
            NodeKind::Block(_, fact) => fact.clone(),
        }
    }

    pub(crate) fn get_fact_with_truthiness(&self, truthiness: Truthiness) -> Option<Fact> {
        self.get_fact().map(|fact| match fact {
            Fact::Proposition(proposition) => {
                if proposition.truthiness() == truthiness {
                    Fact::Proposition(proposition)
                } else {
                    Fact::new(Arc::unwrap_or_clone(proposition), truthiness)
                }
            }
            Fact::Definition(definition) => {
                Fact::Definition(definition.with_truthiness(truthiness))
            }
            relation @ (Fact::Instance(..) | Fact::Extends(..)) => relation,
        })
    }

    // Inspect the stored fact before cloning it. Only checked definitions can
    // affect atom identity when their source is absent from a premise list.
    pub(crate) fn supplies_alias(&self, scope: &crate::proof_scope::ProofScope) -> bool {
        match &self.kind {
            NodeKind::Structural(fact) | NodeKind::Block(_, Some(fact)) => {
                fact.normalization_alias(scope).is_some()
            }
            _ => false,
        }
    }

    pub fn is_structural(&self) -> bool {
        matches!(&self.kind, NodeKind::Structural(_))
    }

    pub fn get_block(&self) -> Option<&Block> {
        match &self.kind {
            NodeKind::Block(block, _) => Some(block),
            _ => None,
        }
    }

    // Compatibility accessor for a node's proof block.
    pub fn block(&self) -> Option<&Block> {
        self.get_block()
    }

    #[cfg(test)]
    pub(crate) fn block_mut(&mut self) -> Option<&mut Block> {
        match &mut self.kind {
            NodeKind::Block(block, _) => Some(block),
            _ => None,
        }
    }

    pub fn as_theorem(&self) -> Option<(&str, &AcornValue)> {
        let proposition = self.proposition()?;
        proposition
            .theorem_name()
            .map(|name| (name, &proposition.value))
    }

    pub fn importable(&self) -> bool {
        self.source().is_some_and(|source| source.importable)
    }

    // Stable premise identity, when this source has one.
    pub fn source_name(&self) -> Option<String> {
        self.source()?.name()
    }

    // Compatibility name for callers selecting a premise source.
    pub fn fact_name(&self) -> Option<String> {
        self.source_name()
    }

    pub fn proposition(&self) -> Option<&Proposition> {
        match &self.kind {
            NodeKind::Structural(fact) => fact.as_proposition(),
            NodeKind::Claim(proposition) => Some(proposition),
            NodeKind::Block(_, fact) => fact.as_ref().and_then(Fact::as_proposition),
        }
    }

    /// Zero-based opening line, including blocks that export no fact.
    pub fn first_line(&self) -> u32 {
        match &self.kind {
            NodeKind::Structural(fact) => fact.source().range.start.line,
            NodeKind::Claim(prop) => prop.source.range.start.line,
            NodeKind::Block(block, _) => block.env.first_line(),
        }
    }

    /// Inclusive closing line of a declaration or proof block.
    pub fn last_line(&self) -> u32 {
        match &self.kind {
            NodeKind::Structural(fact) => fact.source().range.end.line,
            NodeKind::Claim(prop) => prop.source.range.end.line,
            NodeKind::Block(block, _) => block.env.last_line(),
        }
    }

    pub fn source(&self) -> Option<&Source> {
        match &self.kind {
            NodeKind::Structural(fact) => Some(fact.source()),
            NodeKind::Claim(proposition) => Some(&proposition.source),
            NodeKind::Block(_, fact) => fact.as_ref().map(Fact::source),
        }
    }

    pub fn is_axiom(&self) -> bool {
        self.source().is_some_and(Source::is_axiom)
    }

    pub fn proof_scope(&self) -> &crate::proof_scope::ProofScope {
        &self.proof_scope
    }

    pub fn structural(project: &Project, env: &Environment, proposition: Proposition) -> Self {
        Self::from_parts(project, env, true, Some(Fact::from(proposition)), None)
    }

    /// A checked defining equation uses the same lexical capture as other structural facts.
    pub fn definition(project: &Project, env: &Environment, definition: DefinitionFact) -> Self {
        Self::from_parts(project, env, true, Some(Fact::Definition(definition)), None)
    }

    pub fn claim(project: &Project, env: &Environment, proposition: Proposition) -> Self {
        Self::from_parts(project, env, false, Some(Fact::from(proposition)), None)
    }

    pub fn new_block(
        project: &Project,
        env: &Environment,
        block: Block,
        proposition: Option<Proposition>,
    ) -> Self {
        Self::from_parts(
            project,
            env,
            false,
            proposition.map(Fact::from),
            Some(block),
        )
    }

    // Compatibility constructor; all paths share expansion and metadata capture.
    pub fn new(
        project: &Project,
        env: &Environment,
        structural: bool,
        proposition: Proposition,
        block: Option<Block>,
    ) -> Self {
        Self::from_parts(
            project,
            env,
            structural,
            Some(Fact::from(proposition)),
            block,
        )
    }

    pub(crate) fn extension(project: &Project, env: &Environment, fact: Fact) -> Self {
        assert!(matches!(fact, Fact::Extends(..)));
        Self::from_parts(project, env, true, Some(fact), None)
    }

    // Relation nodes share the same lexical metadata capture as propositions.
    pub fn instance(
        project: &Project,
        env: &Environment,
        block: Option<Block>,
        fact: Fact,
    ) -> Self {
        assert!(matches!(fact, Fact::Instance(..)));
        Self::from_parts(project, env, block.is_none(), Some(fact), block)
    }

    fn from_parts(
        project: &Project,
        env: &Environment,
        structural: bool,
        fact: Option<Fact>,
        block: Option<Block>,
    ) -> Self {
        if structural {
            assert!(block.is_none());
        }
        let fact = fact.map(|fact| match fact {
            Fact::Proposition(proposition) => {
                let mut proposition = env
                    .bindings
                    .expand_theorems(Arc::unwrap_or_clone(proposition), project);
                proposition.source.importable &= env.top_level;
                proposition.source.depth = env.depth;
                Fact::from(proposition)
            }
            Fact::Definition(definition) => definition.prepare(|proposition| {
                let mut proposition = env.bindings.expand_theorems(proposition, project);
                proposition.source.importable &= env.top_level;
                proposition.source.depth = env.depth;
                proposition
            }),
            Fact::Extends(child, bases, mut source) => {
                source.importable &= env.top_level;
                source.depth = env.depth;
                Fact::Extends(child, bases, source)
            }
            Fact::Instance(data, class, mut source) => {
                source.importable &= env.top_level;
                source.depth = env.depth;
                Fact::Instance(data, class, source)
            }
        });
        Node {
            codegen_position: env.bindings.codegen_position(),
            proof_scope: env.bindings.proof_scope().clone(),
            kind: match (block, fact) {
                (Some(block), fact) => NodeKind::Block(block, fact),
                (None, Some(fact)) if structural => NodeKind::Structural(fact),
                (None, Some(Fact::Proposition(proposition))) => NodeKind::Claim(proposition),
                _ => unreachable!("plain claims require a proposition"),
            },
        }
    }

    // A block key selects advisory premises only. It never authorizes goal reuse.
    pub(crate) fn block_name(&self) -> Cow<'_, str> {
        if let Some(name) = self
            .get_block()
            .and_then(|block| block.advisory_name.as_deref())
        {
            return Cow::Borrowed(name);
        }
        use crate::source::SourceType;
        let Some(source) = self.source() else {
            return Cow::Owned((self.first_line() + 1).to_string());
        };
        match &source.source_type {
            SourceType::Theorem(Some(name)) | SourceType::ConstantDefinition(_, name) => {
                Cow::Borrowed(name)
            }
            SourceType::TypeDefinition(name, member) => Cow::Owned(format!("{name}.{member}")),
            SourceType::Extends(name) => Cow::Owned(format!("{name}.extends")),
            SourceType::Instance(name, class) => Cow::Owned(format!("{name}.instance.{class}")),
            // Preserve the one-based identity of anonymous theorems, including
            // those whose proof block starts below the declaration.
            SourceType::Theorem(None) => Cow::Owned(source.user_visible_line().to_string()),
            _ => Cow::Owned((self.first_line() + 1).to_string()),
        }
    }

    // Goal traversal is postorder, so every subtree occupies a contiguous slice.
    pub(crate) fn num_goals(&self) -> usize {
        self.terminal_count()
            + self.get_block().map_or(0, |block| {
                block
                    .proof_nodes()
                    .iter()
                    .map(Node::num_goals)
                    .sum::<usize>()
            })
    }

    pub fn has_goal(&self) -> bool {
        self.terminal_count() != 0
    }

    pub fn terminal_count(&self) -> usize {
        if self.is_structural() {
            return 0;
        }
        self.get_block().map_or(1, |block| block.goals.len())
    }
}

// A NodeCursor points at a node. It is used to traverse the nodes in an environment.
#[derive(Clone)]
pub struct NodeCursor<'a> {
    // All the environments that surround this node.
    // (env, index) pairs tell you that the node env.nodes[index] to get to
    // the next environment.
    annotated_path: Vec<(&'a Environment, usize)>,
    terminal_index: usize,
}

impl fmt::Display for NodeCursor<'_> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{:?}", self.path())
    }
}

impl fmt::Debug for NodeCursor<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("NodeCursor")
            .field("path", &self.path())
            .field("obligation", &self.terminal_index)
            .field("has_goal", &self.node().has_goal())
            .field("children", &self.num_children())
            .finish()
    }
}

impl<'a> NodeCursor<'a> {
    pub fn from_path(env: &'a Environment, path: &[usize]) -> Self {
        assert!(path.len() > 0);
        let mut iter = NodeCursor::new(env, path[0]);
        for &i in &path[1..] {
            iter.descend(i);
        }
        iter
    }

    // Only call this on a module level environment.
    // Returns None if there are no nodes in the environment.
    pub fn new(env: &'a Environment, index: usize) -> Self {
        assert!(env.top_level);
        assert!(env.nodes.len() > index);
        NodeCursor {
            annotated_path: vec![(env, index)],
            terminal_index: 0,
        }
    }

    pub fn env(&self) -> &'a Environment {
        self.annotated_path.last().unwrap().0
    }

    pub fn node(&self) -> &'a Node {
        let (env, index) = self.annotated_path.last().unwrap();
        &env.nodes[*index]
    }

    // Compatibility accessor for the selected node.
    pub fn current(&self) -> &'a Node {
        self.node()
    }

    pub(crate) fn module_position(&self) -> (&'a Environment, usize) {
        self.annotated_path[0]
    }

    pub(crate) fn root_node(&self) -> &Node {
        let (env, index) = self.annotated_path[0];
        &env.nodes[index]
    }

    // All nested goals contribute to the enclosing declaration's advice.
    pub(crate) fn top_block_name(&self) -> Cow<'_, str> {
        self.root_node().block_name()
    }

    // Can use this as an identifier for the iterator, to compare two of them
    pub fn path(&self) -> Vec<usize> {
        self.annotated_path.iter().map(|(_, i)| *i).collect()
    }

    /// A node needs traversal if it has a goal or contains child nodes.
    pub fn requires_verification(&self) -> bool {
        self.node().has_goal() || self.num_children() > 0
    }

    pub fn num_children(&self) -> usize {
        match self.node().get_block() {
            Some(b) => b.proof_nodes().len(),
            None => 0,
        }
    }

    // child_index must be less than num_children
    pub fn descend(&mut self, child_index: usize) {
        let new_env = match self.node().get_block() {
            Some(b) => &b.env,
            None => panic!("descend called on a node without a block"),
        };
        assert!(child_index < self.num_children());
        self.annotated_path.push((new_env, child_index));
        self.terminal_index = 0;
    }

    // Whether we can advance to the next sibling, keeping environment the same.
    pub fn has_next(&self) -> bool {
        let (env, index) = self.annotated_path.last().unwrap();
        index + 1 < env.nodes.len()
    }

    // Advances to the next sibling, keeping environment the same.
    pub fn next(&mut self) {
        let (env, index) = self.annotated_path.last_mut().unwrap();
        assert!(*index + 1 < env.nodes.len());
        *index += 1;
        self.terminal_index = 0;
    }

    pub fn can_ascend(&self) -> bool {
        self.annotated_path.len() > 1
    }

    pub fn ascend(&mut self) {
        assert!(self.can_ascend());
        self.annotated_path.pop();
        self.terminal_index = 0;
    }

    // The fact at the current node.
    pub fn get_fact(&self) -> Option<Fact> {
        let truthiness = if self.env().top_level {
            Truthiness::Factual
        } else {
            Truthiness::Hypothetical
        };
        self.node().get_fact_with_truthiness(truthiness)
    }

    // All facts that can be used to prove the current node.
    // This includes imported facts.
    pub fn usable_facts(&self, project: &Project) -> Vec<Fact> {
        self.usable_facts_filtered(project, None)
    }

    pub fn usable_facts_filtered(
        &self,
        project: &Project,
        filter: Option<&ImportFilter>,
    ) -> Vec<Fact> {
        self.facts_in_scope(project, self.goal_scope(), filter, true)
    }

    pub(crate) fn entry_scope(&self) -> &crate::proof_scope::ProofScope {
        self.node()
            .get_block()
            .map_or(self.node().proof_scope(), |b| b.entry_scope())
    }

    pub fn bindings_for_codegen(&self) -> crate::binding_map::BindingMap {
        match self.node().get_block() {
            Some(block) => block
                .env
                .bindings
                .for_codegen_at(block.env.bindings.codegen_position(), self.goal_scope()),
            None => self
                .env()
                .bindings
                .for_codegen_at(self.node().codegen_position, self.goal_scope()),
        }
    }

    pub fn goal_scope(&self) -> &crate::proof_scope::ProofScope {
        self.node()
            .get_block()
            .map_or(self.node().proof_scope(), |b| b.env.bindings.proof_scope())
    }

    pub(crate) fn local_nodes(&self, include_children: bool) -> Vec<(&Node, Truthiness)> {
        let mut nodes = vec![];
        for (env, index) in &self.annotated_path {
            let truthiness = if env.top_level {
                Truthiness::Factual
            } else {
                Truthiness::Hypothetical
            };
            nodes.extend(env.nodes[..*index].iter().map(|n| (n, truthiness)));
        }
        if include_children {
            if let Some(block) = self.node().get_block() {
                nodes.extend(
                    block
                        .proof_nodes()
                        .iter()
                        .map(|n| (n, Truthiness::Hypothetical)),
                );
            }
        }
        nodes
    }

    pub(crate) fn facts_in_scope(
        &self,
        project: &Project,
        scope: &crate::proof_scope::ProofScope,
        filter: Option<&ImportFilter>,
        include_children: bool,
    ) -> Vec<Fact> {
        let mut facts = project.imported_facts_in_scope(scope, filter);
        facts.extend(
            self.local_nodes(include_children)
                .into_iter()
                .filter_map(|(node, truthiness)| node.get_fact_with_truthiness(truthiness)),
        );
        facts
    }

    /// The lexical environment that owns the selected goal. Use
    /// bindings_for_codegen to restrict visibility to the insertion point.
    pub fn goal_env(&self) -> Result<&'a Environment, String> {
        if self.node().is_structural() {
            return Err("a structural node has no proof goal".into());
        }
        if let Some(block) = self.node().get_block() {
            if block.goals.is_empty() {
                return Err("block has no proof goal".into());
            }
            Ok(&block.env)
        } else if self.node().proposition().is_some() {
            Ok(self.env())
        } else {
            Err("node has no proof proposition".into())
        }
    }

    /// Insert before the closing line of a block, or above a standalone claim.
    pub fn proof_insertion_line(&self) -> Result<u32, String> {
        let env = self.goal_env()?;
        if self.node().get_block().is_some() {
            Ok(env.last_line())
        } else {
            Ok(self
                .node()
                .proposition()
                .ok_or("missing proof claim")?
                .source
                .range
                .start
                .line)
        }
    }

    /// Compatibility accessor for the current proof obligation.
    pub fn goal_context(&self) -> Result<Goal, String> {
        self.goal()
    }

    /// Resolve the current proof obligation in its lexical environment.
    pub fn goal(&self) -> Result<Goal, String> {
        let node = self.node();
        if node.is_structural() {
            return Err(format!(
                "node {} does not need a proof, so it has no goal context",
                self
            ));
        }

        let mut context = if let Some(block) = node.get_block() {
            let mut goal = block
                .goals
                .get(self.terminal_index)
                .cloned()
                .ok_or_else(|| format!("block at {} has no goal", self))?;
            // Policy is live even when the source, name and proposition have not changed.
            // A previously verified cache entry must never acquire a new scope.
            goal.proof_scope = block.env.bindings.proof_scope().clone();
            goal.inconsistency_okay = block.env.includes_explicit_false;
            goal
        } else {
            let proposition = node
                .proposition()
                .ok_or_else(|| format!("node {} has no proposition", self))?;
            Goal::interior(self.env(), proposition, &node.proof_scope)?
        };
        for (env, _) in &self.annotated_path {
            if !env.top_level {
                context.cache_last_line = context.cache_last_line.max(env.last_line());
            }
        }
        Ok(context)
    }

    /// Select each obligation at this path after its children. The index is
    /// local to the declaration, distinct from its position in the module.
    pub fn terminal_goals(&self) -> impl Iterator<Item = Self> + '_ {
        (0..self.node().terminal_count()).map(move |terminal_index| Self {
            annotated_path: self.annotated_path.clone(),
            terminal_index,
        })
    }

    // Does a postorder traversal of everything with a goal, at and below this node
    pub fn find_goals(&mut self, output: &mut Vec<NodeCursor<'a>>) {
        for i in 0..self.num_children() {
            self.descend(i);
            self.find_goals(output);
            self.ascend();
        }
        output.extend(self.terminal_goals());
    }
}
