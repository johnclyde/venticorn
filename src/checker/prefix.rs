//! Reuse premises along the exact lexical path of one immutable build.
use super::{CheckError, Checker};
use crate::block::{Node, NodeCursor};
use crate::module::ModuleId;
use crate::normalizer::Normalizer;
use crate::project::Project;
use crate::proof_scope::ProofScope;
use crate::proof_step::Truthiness;
use crate::source::{Source, SourceType};
use tower_lsp::lsp_types::Range;

pub(crate) struct ReplayCache<'p> {
    project: &'p Project,
    prefix: Option<Prefix>,
    local: Option<Local>,
}

// The project borrow keeps every node alive at a stable address. Compare
// identities only inside the same module, declaration and proof scope.
// A range or a child index alone can coincide in two sibling branches.
struct Local {
    nodes: Vec<(usize, Truthiness)>,
    definitions: Vec<(ModuleId, Range)>,
    symbols: Normalizer,
    checker: Checker,
}

struct Prefix {
    module: ModuleId,
    end: usize,
    definitions: Vec<(ModuleId, Range)>,
    symbols: Normalizer,
    checker: Checker,
}

impl<'p> ReplayCache<'p> {
    pub(crate) fn new(project: &'p Project) -> Self {
        Self {
            project,
            prefix: None,
            local: None,
        }
    }

    // Only facts from the source tree may extend the saved context.
    // Goal-specific demands, negations and submitted lines stay in the copy.
    pub(super) fn prepare(
        &mut self,
        project: &Project,
        node: &NodeCursor<'_>,
        scope: &ProofScope,
        goal: &Source,
    ) -> Result<Option<(Normalizer, Checker, usize)>, CheckError> {
        let (env, end) = node.module_position();
        if !std::ptr::eq(project, self.project)
            || !project
                .get_env_by_id(env.module_id)
                .is_some_and(|e| std::ptr::eq(e, env))
        {
            return Ok(None);
        }
        // Take the entry before extending it. An error discards partial work.
        let prior = self.prefix.take().filter(|p| {
            p.module == env.module_id && p.end <= end && p.symbols.proof_scope() == scope
        });
        let prior_local = self
            .local
            .take()
            .filter(|_| prior.as_ref().is_some_and(|p| p.end == end));
        let imports = if prior.is_some() {
            Vec::new()
        } else {
            project.imported_facts_in_scope(scope, None)
        };
        let mut prefix = prior.unwrap_or_else(|| Prefix {
            module: env.module_id,
            end: 0,
            definitions: Vec::new(),
            symbols: Normalizer::with_scope(scope.clone()),
            checker: Checker::new(),
        });
        let origin = (goal.module, goal.range);
        // A named goal may share a range with its own definition. Let the
        // ordinary path apply the induction and nullary-goal rules in full.
        if prefix.definitions.contains(&origin) {
            return Ok(None);
        }
        let earlier = env.nodes[prefix.end..end]
            .iter()
            .filter_map(|n| n.get_fact_with_truthiness(Truthiness::Factual));
        let mut steps = Vec::new();
        for fact in imports.into_iter().chain(earlier) {
            let source = fact.source();
            match &source.source_type {
                SourceType::NegatedGoal => continue,
                SourceType::ConstantDefinition(..) => {
                    let location = (source.module, source.range);
                    if location == origin {
                        return Ok(None);
                    }
                    prefix.definitions.push(location);
                }
                _ => {}
            }
            prefix
                .symbols
                .append_search_fact(fact, &mut steps)
                .map_err(|e| CheckError::Normalization(e.message))?;
        }
        prefix.checker.seed_more(&steps);
        prefix.end = end;
        let nodes = node.local_nodes(true);
        let tail = &nodes[end..];
        let local = if tail.is_empty() {
            None
        } else {
            prefix.extend_local(prior_local, tail, origin)?
        };
        // A definition at the goal's own location requires the ordinary
        // induction checks. Retain the module prefix and replay all locals.
        let prepared = match &local {
            Some(l) => (l.symbols.clone(), l.checker.clone(), nodes.len()),
            None => (prefix.symbols.clone(), prefix.checker.fork_for_goal(), end),
        };
        self.local = local;
        self.prefix = Some(prefix);
        Ok(Some(prepared))
    }
}

impl Prefix {
    fn extend_local(
        &self,
        prior: Option<Local>,
        tail: &[(&Node, Truthiness)],
        origin: (ModuleId, Range),
    ) -> Result<Option<Local>, CheckError> {
        let ids: Vec<_> = tail
            .iter()
            .map(|(node, role)| (std::ptr::from_ref(*node).addr(), *role))
            .collect();
        // Retracing the path, leaving a branch or changing a fact's role
        // discards the old suffix. Cache no derived claims from the attempt.
        let mut local = prior
            .filter(|l| ids.starts_with(&l.nodes))
            .unwrap_or_else(|| Local {
                nodes: Vec::new(),
                definitions: Vec::new(),
                symbols: self.symbols.clone(),
                checker: self.checker.fork_for_goal(),
            });
        if local.definitions.contains(&origin) {
            return Ok(None);
        }
        let mut steps = Vec::new();
        for (node, role) in &tail[local.nodes.len()..] {
            let Some(fact) = node.get_fact_with_truthiness(*role) else {
                continue;
            };
            let source = fact.source();
            match &source.source_type {
                SourceType::NegatedGoal => continue,
                SourceType::ConstantDefinition(..) => {
                    let location = (source.module, source.range);
                    if location == origin {
                        return Ok(None);
                    }
                    local.definitions.push(location);
                }
                _ => {}
            }
            local
                .symbols
                .append_search_fact(fact, &mut steps)
                .map_err(|e| CheckError::Normalization(e.message))?;
        }
        local.nodes = ids;
        local.checker.seed_more(&steps);
        Ok(Some(local))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{certificate::Certificate, checker::CertificateReplay};
    fn compare(
        cache: &mut ReplayCache<'_>,
        project: &Project,
        node: &NodeCursor<'_>,
        lines: &[&str],
    ) -> bool {
        let cert = Certificate::new(
            node.goal().unwrap().name,
            Some(lines.iter().map(|s| s.to_string()).collect()),
        );
        let mut replay = CertificateReplay::new(project, node);
        let cold = replay.check(&cert);
        let warm = replay.check_cached(&cert, cache);
        assert_eq!(cold, warm);
        warm.is_ok()
    }

    #[test]
    fn reversing_order_and_changing_modules_rebuilds_the_lexical_prefix() {
        let mut p = Project::new_mock();
        p.mock("/mock/main.ac","let flag: Bool = axiom\ntheorem before { flag }\naxiom later { flag }\ntheorem after { flag }");
        p.mock(
            "/mock/other.ac",
            "let flag: Bool = axiom\ntheorem goal { flag }",
        );
        let id = p.expect_ok("main");
        let other = p.expect_ok("other");
        let env = p.get_env_by_id(id).unwrap();
        let mut cache = ReplayCache::new(&p);
        let before = env.get_node_by_name("before");
        let after = env.get_node_by_name("after");
        assert!(compare(&mut cache, &p, &after, &[]));
        assert!(!compare(&mut cache, &p, &before, &[]));
        assert!(!compare(&mut cache, &p, &before, &["before"]));
        assert!(compare(&mut cache, &p, &after, &[]));
        assert!(!compare(
            &mut cache,
            &p,
            &p.get_env_by_id(other).unwrap().get_node_by_name("goal"),
            &[]
        ));
    }

    #[test]
    fn proof_lines_and_hypotheses_never_become_premises() {
        let mut p = Project::new_mock();
        p.mock(
            "/mock/main.ac",
            "let flag: Bool = axiom\ntheorem first { flag implies flag }\ntheorem second { flag }",
        );
        let id = p.expect_ok("main");
        let env = p.get_env_by_id(id).unwrap();
        let mut cache = ReplayCache::new(&p);
        assert!(compare(&mut cache, &p, &env.get_node_by_name("first"), &[]));
        let node = env.get_node_by_name("second");
        for lines in [&["flag"][..], &["false"], &[], &["second"]] {
            assert!(!compare(&mut cache, &p, &node, lines));
        }
    }

    #[test]
    fn nested_goals_use_only_their_own_lexical_hypotheses() {
        let mut p = Project::new_mock();
        p.mock("/mock/main.ac","let flag: Bool = axiom\ntheorem first { flag implies flag } by {\n if flag {\n  flag\n }\n}\ntheorem second { flag }");
        let id = p.expect_ok("main");
        let env = p.get_env_by_id(id).unwrap();
        let mut cache = ReplayCache::new(&p);
        let nodes: Vec<_> = env.iter_goals().collect();
        assert!(nodes.len() >= 3);
        for node in &nodes[..nodes.len() - 1] {
            compare(&mut cache, &p, node, &[]);
        }
        assert!(cache.prefix.is_some());
        assert!(!compare(&mut cache, &p, nodes.last().unwrap(), &[]));
    }

    #[test]
    fn a_conflict_requires_evidence_from_the_enclosing_proof() {
        let mut p = Project::new_mock();
        p.mock(
            "/mock/main.ac",
            r#"let flag: Bool = axiom
let other: Bool = axiom
if not flag {
    not flag
    if flag {
        not flag
        other
        flag
    }
}
if not flag {
    if flag {
        not flag
    }
}"#,
        );
        let id = p.expect_ok("main");
        let env = p.get_env_by_id(id).unwrap();
        let goal = |line| {
            env.iter_goals()
                .find(|n| n.node().first_line() == line)
                .unwrap()
        };
        let mut cache = ReplayCache::new(&p);
        assert!(compare(&mut cache, &p, &goal(3), &[]));
        let repeated = goal(5);
        assert!(compare(&mut cache, &p, &repeated, &[]));
        for lines in [&["unbound"][..], &["false"], &["not flag", "other"]] {
            assert!(!compare(&mut cache, &p, &repeated, lines));
        }
        // An unrelated statement, a branch assumption, and a claim
        // from a sibling scope cannot bypass the inconsistency check.
        for line in [6, 7, 12] {
            assert!(!compare(&mut cache, &p, &goal(line), &[]));
        }
    }

    #[test]
    fn an_equality_rewrites_only_the_matching_enclosing_fact() {
        let mut p = Project::new_mock();
        p.mock(
            "/mock/main.ac",
            r#"type T: axiom
let x: T = axiom
let y: T = axiom
let z: T = axiom
let p: T -> Bool = axiom
let q: T -> Bool = axiom
if p(x) {
    if not p(y) {
        if x = y {
            p(y)
            q(y)
            p(z)
        }
        if y = x {
            p(y)
        }
    }
}
if q(x) {
    if not q(y) {
        if x = y {
            p(y)
        }
    }
}"#,
        );
        let id = p.expect_ok("main");
        let env = p.get_env_by_id(id).unwrap();
        let goal = |line| {
            env.iter_goals()
                .find(|n| n.node().first_line() == line)
                .unwrap()
        };
        let mut cache = ReplayCache::new(&p);
        for line in [9, 14] {
            let node = goal(line);
            assert!(compare(&mut cache, &p, &node, &[]));
            assert!(!compare(&mut cache, &p, &node, &["unbound"]));
        }
        for line in [10, 11, 21] {
            assert!(!compare(&mut cache, &p, &goal(line), &[]));
        }
    }

    #[test]
    fn cached_and_fresh_decisions_agree_across_sibling_branches() {
        let mut p = Project::new_mock();
        p.mock(
            "/mock/main.ac",
            r#"
            let a: Bool = axiom
            let b: Bool = axiom
            theorem want { true } by {
                if a {
                    a
                    a or b
                }
                if b {
                    a
                    b
                }
                if not a {
                    a
                }
            }
            theorem outside { a }
        "#,
        );
        let id = p.expect_ok("main");
        let env = p.get_env_by_id(id).unwrap();
        let mut cache = ReplayCache::new(&p);
        let nodes: Vec<_> = env.iter_goals().collect();
        assert!(nodes.len() >= 7);
        let mut saw_local = false;
        let mut accepted = false;
        let mut refused = false;
        for i in (0..nodes.len())
            .chain((0..nodes.len()).rev())
            .chain([0, 1, 3, 1, 4, 0, 2, 4, 1, 0])
        {
            for lines in [&[][..], &["false"], &["a"], &["b"]] {
                let result = compare(&mut cache, &p, &nodes[i], lines);
                if cache.local.is_some() {
                    saw_local = true;
                    accepted |= result;
                    refused |= !result;
                }
            }
        }
        assert!(saw_local && accepted && refused);
        assert!(!compare(&mut cache, &p, nodes.last().unwrap(), &[]));
        assert!(cache.local.is_none());
    }
}
