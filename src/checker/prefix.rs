//! Share only imports and earlier top-level declarations of one immutable build.
use super::{CheckError, Checker};
use crate::block::NodeCursor;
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
        }
    }

    // The caller owns the copy. Local hypotheses, negated goals, and proof
    // lines can never enter the prefix, even on a rejected candidate.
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
        let prepared = (prefix.symbols.clone(), prefix.checker.fork_for_goal(), end);
        self.prefix = Some(prefix);
        Ok(Some(prepared))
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
}
