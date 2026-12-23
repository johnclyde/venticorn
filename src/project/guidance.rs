//! Select and retain theorem premises using the scope of the current node.
use super::*;

impl Project {
    // Resolve advisory names against current facts only. Body sources are recognized
    // as metadata here, then admitted in their ordinary lexical order by traversal.
    // The public ImportFilter continues to affect imports only.
    // Nested goals share the enclosing theorem's recommendation, while
    // their own proof scope determines which of those facts may be used.
    pub(super) fn cached_premises<'a>(
        builder: &'a Builder,
        target: &ModuleRef,
        node: &NodeCursor,
    ) -> Option<&'a PremiseSet> {
        builder
            .previous_cache()
            .theorem_premises(target, &node.top_block_name())
    }

    /// Only consult hints for the selected theorem. Never treat a cached
    /// success as evidence for the interactive goal.
    pub(crate) fn filtered_processor_for_node(
        &self,
        target: &ModuleRef,
        node: &NodeCursor,
    ) -> Result<Option<Processor>, BuildError> {
        let mut builder = Builder::with_cache(ModuleCacheSet::default(), |_| {});
        self.seed_persistent_advice(&mut builder);
        let Some(premises) = Self::cached_premises(&builder, target, node) else {
            return Ok(None);
        };
        self.make_filtered_processor(node, premises, node.goal_scope(), true)
    }

    #[cfg(test)]
    pub(super) fn make_guided_prover(
        &self,
        _env: &Environment,
        node: &NodeCursor,
        premises: &PremiseSet,
    ) -> Result<Option<Processor>, BuildError> {
        self.make_filtered_processor(node, premises, node.entry_scope(), false)
    }

    pub(super) fn make_filtered_processor(
        &self,
        node: &NodeCursor,
        premises: &PremiseSet,
        scope: &crate::proof_scope::ProofScope,
        include_children: bool,
    ) -> Result<Option<Processor>, BuildError> {
        let mut remaining = premises.clone();
        let mut prover = Processor::with_scope(self, false, scope.clone());
        let imported = self.dependencies_in_scope(scope);
        let selected = imported
            .iter()
            .filter_map(|id| self.get_env_by_id(*id))
            .flat_map(|dependency| {
                dependency
                    .nodes
                    .iter()
                    .filter(|node| node.importable())
                    .map(|n| (n, crate::proof_step::Truthiness::Factual, false))
            })
            .chain(
                node.local_nodes(include_children)
                    .into_iter()
                    .map(|(node, truthiness)| (node, truthiness, true)),
            );
        for (selected_node, truthiness, local) in selected {
            let selected = selected_node
                .source()
                .and_then(|source| source.qualified_name())
                .and_then(|(id, name)| {
                    let module = &self.modules.get(id.index())?.descriptor;
                    if premises
                        .get(module)
                        .is_some_and(|names| names.contains(&name))
                    {
                        if let Some(names) = remaining.get_mut(module) {
                            names.remove(&name);
                        }
                        Some(())
                    } else {
                        None
                    }
                })
                .is_some();
            if selected
                || truthiness == crate::proof_step::Truthiness::Hypothetical
                || selected_node.supplies_alias(scope)
                || (local && !selected_node.importable())
            {
                if let Some(fact) = selected_node.get_fact_with_truthiness(truthiness) {
                    prover.ingest_fact(fact)?;
                }
            }
        }
        fn recognize_body(project: &Project, node: &Node, remaining: &mut PremiseSet) {
            if let Some(block) = node.get_block() {
                for child in block.proof_nodes() {
                    if let Some((id, name)) =
                        child.source().and_then(|source| source.qualified_name())
                    {
                        if let Some(module) = project.modules.get(id.index()) {
                            if let Some(names) = remaining.get_mut(&module.descriptor) {
                                names.remove(&name);
                            }
                        }
                    }
                    recognize_body(project, child, remaining);
                }
            }
        }
        // Recognition is metadata only; future body facts are never ingested here.
        let root = node.root_node();
        recognize_body(self, root, &mut remaining);
        Ok(remaining
            .values()
            .all(|names| names.is_empty())
            .then_some(prover))
    }

    pub(super) fn retain_theorem_premises(
        &self,
        target: &ModuleRef,
        theorem: Option<&str>,
        builder: &mut Builder,
    ) {
        if let Some(theorem) = theorem {
            let premises = builder
                .previous_cache()
                .theorem_premises(target, theorem)
                .cloned();
            builder.record_theorem_premises(theorem, premises);
        }
    }

    pub(super) fn collect_theorem_premises(&self, prover: &Prover) -> Option<PremiseSet> {
        let mut premises = PremiseSet::new();
        for (module_id, name) in prover.get_useful_source_names()? {
            let module = self.modules.get(module_id.index())?.descriptor.clone();
            if module == ModuleRef::Anonymous {
                return None;
            }
            premises.entry(module).or_default().insert(name);
        }
        Some(premises)
    }
}
