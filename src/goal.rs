// Modified for Venticorn: preserve anonymous goal identity when code generation is unavailable.
use tower_lsp::lsp_types::Range;

use crate::acorn_value::AcornValue;
use crate::environment::Environment;
use crate::module::ModuleId;
use crate::proposition::Proposition;

#[derive(Debug, Clone)]
pub struct Goal {
    pub proposition: Proposition,
}

impl Goal {
    pub fn new(proposition: Proposition) -> Self {
        Self { proposition }
    }

    // Fixed-goal verification must account for phantom declaration metadata too.
    pub fn has_generic(&self) -> bool {
        self.proposition.has_generic()
    }
    pub fn value(&self) -> &AcornValue {
        &self.proposition.value
    }
    pub fn range(&self) -> Range {
        self.proposition.source.range
    }
}

// A goal along with some information related to it.
#[derive(Clone)]
pub struct GoalContext {
    // Immutable interpretation of process-local IDs, never a memoized goal digest.
    pub(crate) cache_modules: Option<std::sync::Arc<Vec<crate::module::ModuleRef>>>,
    pub proof_scope: crate::proof_scope::ProofScope,
    pub module_id: ModuleId,

    // Legacy storage for the human-readable description. Use description() when displaying it.
    pub name: String,

    // The goal itself.
    pub goal: Goal,

    // The zero-based line where we would insert a proof for this goal.
    // The last line of a proof block, or the first line of a blockless claim.
    pub proof_insertion_line: u32,

    // Whether we need to insert a block, if we do insert a proof.
    pub insert_block: bool,

    // Whether it's okay if we discover an inconsistency in the provided facts.
    // If it's not okay, we warn the user.
    pub inconsistency_okay: bool,

    // Inclusive source bounds, including the entire proof block.
    pub first_line: u32,
    pub last_line: u32,

    // Cache identity includes every enclosing proof block, whose later statements
    // may affect this goal’s hypotheses or inconsistency policy.
    pub(crate) cache_last_line: u32,
}

impl GoalContext {
    pub fn value(&self) -> &AcornValue {
        self.goal.value()
    }
    pub fn range(&self) -> Range {
        self.goal.range()
    }
    pub fn has_generic(&self) -> bool {
        self.goal.has_generic()
    }
    /// Claims without their own block receive proofs at the start of the claim.
    pub fn interior(
        env: &Environment,
        prop: &Proposition,
        scope: &crate::proof_scope::ProofScope,
    ) -> Self {
        let range = prop.source.range;
        let mut context = Self::new(
            env,
            Goal::new(prop.clone()),
            range.start.line,
            range.start.line,
            range.end.line,
        );
        context.proof_scope = scope.clone();
        context
    }
    /// A block proof is inserted immediately before its closing line.
    pub fn block(env: &Environment, goal: Goal) -> Self {
        Self::new(
            env,
            goal,
            env.last_line(),
            env.first_line(),
            env.last_line(),
        )
    }
    pub(crate) fn canonical_cache_policy(&self) -> Option<[u8; 32]> {
        let modules = self.cache_modules.as_ref()?;
        crate::persistent_cache::goal_policy(std::slice::from_ref(self), &|id| {
            modules.get(id.index()).cloned()
        })
    }

    // Human-readable text is separate from the stable source identifier used by fact selection.
    pub fn description(&self) -> &str {
        &self.name
    }

    pub fn new(
        env: &Environment,
        goal: Goal,
        proof_insertion_line: u32,
        first_line: u32,
        last_line: u32,
    ) -> GoalContext {
        let proposition = &goal.proposition;
        let name = match proposition.theorem_name() {
            Some(name) => name.to_string(),
            None => env
                .bindings
                .value_to_code(&proposition.value)
                .unwrap_or_else(|_| {
                    format!("claim at line {}", proposition.source.range.start.line + 1)
                }),
        };
        GoalContext {
            cache_modules: None,
            proof_scope: env.bindings.proof_scope().clone(),
            module_id: env.module_id,
            name,
            goal,
            proof_insertion_line,
            insert_block: env.implicit,
            inconsistency_okay: env.includes_explicit_false,
            first_line,
            last_line,
            cache_last_line: last_line,
        }
    }
}
