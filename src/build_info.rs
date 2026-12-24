// Modified for Venticorn: publication state belongs to a specific build generation.
use std::collections::HashMap;
use tower_lsp::lsp_types::{Diagnostic, Url};

use crate::builder::BuildEvent;
use crate::interfaces::{DocumentProgress, ProgressResponse};

#[derive(Debug, PartialEq)]
pub struct DiagnosticUpdate {
    pub url: Url,
    pub diagnostics: Vec<Diagnostic>,
    pub version: Option<i32>,
}

#[derive(Default)]
struct DocumentBuildInfo {
    version: Option<i32>,
    publish: bool,
    verified: Vec<(u32, u32)>,
    diagnostics: Vec<Diagnostic>,
}

impl DocumentBuildInfo {
    fn overlaps(diagnostic: &Diagnostic, first: u32, last: u32) -> bool {
        diagnostic.severity != Some(tower_lsp::lsp_types::DiagnosticSeverity::INFORMATION)
            && diagnostic.severity != Some(tower_lsp::lsp_types::DiagnosticSeverity::HINT)
            && diagnostic.range.start.line <= last
            && diagnostic.range.end.line >= first
    }

    fn verify(&mut self, first: u32, last: u32) {
        if first > last
            || self
                .diagnostics
                .iter()
                .any(|diagnostic| Self::overlaps(diagnostic, first, last))
        {
            return;
        }
        if self
            .verified
            .iter()
            .any(|&(start, end)| start <= first && end >= last)
        {
            return;
        }
        self.verified
            .retain(|&(start, end)| !(first <= start && last >= end));
        self.verified.push((first, last));
        self.verified.sort_unstable();
    }

    fn add_diagnostic(&mut self, diagnostic: Diagnostic) {
        // Diagnostics can arrive before or after success events; either order must
        // invalidate any encompassing theorem as well as overlapping subgoals.
        self.verified
            .retain(|&(first, last)| !Self::overlaps(&diagnostic, first, last));
        self.diagnostics.push(diagnostic);
    }
}

#[derive(Default)]
pub struct BuildInfo {
    generation: u64,
    id: Option<u32>,
    done: i32,
    total: i32,
    finished: bool,
    building: bool,
    docs: HashMap<Url, DocumentBuildInfo>,
    live_versions: HashMap<Url, i32>,
}

impl BuildInfo {
    pub fn is_building(&self) -> bool {
        self.building
    }

    pub fn generation(&self) -> u64 {
        self.generation
    }

    // Call under the publication lock before a document transition can wait on
    // project locks. An older consumer can never claim this generation later.
    pub fn invalidate(&mut self, live_versions: HashMap<Url, i32>) -> Vec<DiagnosticUpdate> {
        self.generation = self
            .generation
            .checked_add(1)
            .expect("build generation exhausted");
        self.id = None;
        self.done = 0;
        self.total = 0;
        self.finished = false;
        self.building = false;
        let mut urls: Vec<_> = self
            .docs
            .keys()
            .chain(live_versions.keys())
            .cloned()
            .collect();
        urls.sort();
        urls.dedup();
        let updates = urls
            .into_iter()
            .map(|url| DiagnosticUpdate {
                version: live_versions.get(&url).copied(),
                url,
                diagnostics: Vec::new(),
            })
            .collect();
        self.docs.clear();
        self.live_versions = live_versions;
        updates
    }

    pub fn reset(
        &mut self,
        project_versions: impl IntoIterator<Item = (Url, i32)>,
        live_versions: HashMap<Url, i32>,
    ) -> Vec<DiagnosticUpdate> {
        let updates = self.invalidate(live_versions);
        self.building = true;
        for (url, version) in project_versions {
            let publish = self.live_versions.get(&url) == Some(&version);
            self.docs.insert(
                url,
                DocumentBuildInfo {
                    version: Some(version),
                    publish,
                    ..Default::default()
                },
            );
        }
        updates
    }

    pub fn accepts(&self, generation: u64, build_id: u32) -> bool {
        generation == self.generation
            && !self.finished
            && build_id != 0
            && (self.id.is_none() || self.id == Some(build_id))
    }

    // Only the consumer that drained this exact build can finish it. Goal counts
    // can reach their total before its final verification ranges are published.
    pub fn finish(&mut self, generation: u64, build_id: u32) -> bool {
        if generation != self.generation || self.id != Some(build_id) {
            return false;
        }
        self.building = false;
        self.finished = true;
        true
    }

    // A cancelled or empty producer may close without allocating a build ID.
    pub(crate) fn finish_empty(&mut self, generation: u64) {
        if self.generation == generation && self.id.is_none() {
            self.building = false;
        }
    }

    pub fn handle_event(
        &mut self,
        generation: u64,
        url: Option<Url>,
        event: &BuildEvent,
    ) -> Option<DiagnosticUpdate> {
        if !self.accepts(generation, event.build_id) {
            return None;
        }
        self.id = Some(event.build_id);
        if let Some((done, total)) = event.progress {
            self.done = done;
            self.total = total;
        }
        let url = url?;
        let live = self.live_versions.contains_key(&url);
        let doc = self
            .docs
            .entry(url.clone())
            .or_insert_with(|| DocumentBuildInfo {
                // Imported disk-only modules have no editor version. An open file
                // missing from the project snapshot must not be treated as disk-only.
                publish: !live,
                ..Default::default()
            });
        if !doc.publish {
            return None;
        }
        if let Some((first, last)) = event.verified {
            doc.verify(first, last);
        }
        if let Some(diagnostic) = &event.diagnostic {
            doc.add_diagnostic(diagnostic.clone());
            return Some(DiagnosticUpdate {
                url,
                version: doc.version,
                diagnostics: doc.diagnostics.clone(),
            });
        }
        None
    }

    pub fn progress(&self) -> ProgressResponse {
        ProgressResponse {
            build_id: self.id,
            done: self.done,
            total: self.total,
            finished: self.finished,
            docs: self
                .docs
                .iter()
                .filter(|(_, doc)| doc.publish)
                .filter_map(|(url, doc)| {
                    doc.version.map(|version| {
                        (
                            url.clone(),
                            DocumentProgress {
                                version,
                                verified: doc.verified.clone(),
                            },
                        )
                    })
                })
                .collect(),
        }
    }
}

#[cfg(test)]
mod tests {
    // Modified for Venticorn: adversarial build publication ordering.
    use super::{BuildInfo, DocumentBuildInfo};
    use crate::builder::BuildEvent;
    use crate::module::ModuleRef;
    use std::collections::HashMap;
    use tower_lsp::lsp_types::{Diagnostic, Position, Range, Url};

    fn url() -> Url {
        Url::parse("file:///proof.ac").unwrap()
    }
    fn versions(version: i32) -> HashMap<Url, i32> {
        HashMap::from([(url(), version)])
    }
    fn event(id: u32) -> BuildEvent {
        BuildEvent {
            build_id: id,
            module: ModuleRef::Anonymous,
            progress: Some((1, 1)),
            log_message: None,
            verified: Some((4, 4)),
            diagnostic: Some(Diagnostic {
                severity: Some(tower_lsp::lsp_types::DiagnosticSeverity::INFORMATION),
                ..Diagnostic::new_simple(Range::default(), "timing".to_string())
            }),
        }
    }

    #[test]
    fn empty_build_completion_is_distinct_from_initial_zero_counts() {
        let mut info = BuildInfo::default();
        assert!(!info.progress().finished);
        assert!(!info.finish(info.generation(), 1));
        let mut empty = event(1);
        empty.progress = Some((0, 0));
        empty.verified = None;
        empty.diagnostic = None;
        info.handle_event(info.generation(), None, &empty);
        assert_eq!((info.progress().done, info.progress().total), (0, 0));
        assert!(!info.progress().finished);
        assert!(info.finish(info.generation(), 1));
        assert!(info.progress().finished);
    }

    #[test]
    fn final_verification_ranges_precede_completion_and_late_events_are_rejected() {
        let mut info = BuildInfo::default();
        info.reset(versions(1), versions(1));
        let generation = info.generation();
        let mut counted = event(1);
        counted.verified = None;
        counted.diagnostic = None;
        info.handle_event(generation, Some(url()), &counted);
        assert_eq!(info.progress().done, info.progress().total);
        assert!(!info.progress().finished);
        assert!(info.progress().docs[&url()].verified.is_empty());
        info.handle_event(generation, Some(url()), &event(1));
        assert!(!info.progress().finished);
        assert_eq!(info.progress().docs[&url()].verified, vec![(4, 4)]);
        assert!(info.finish(generation, 1));
        let completed = info.progress();
        assert!(completed.finished);
        let mut late = event(1);
        late.verified = Some((9, 9));
        assert!(info.handle_event(generation, Some(url()), &late).is_none());
        assert_eq!(info.progress(), completed);
    }

    #[test]
    fn a_stale_consumer_cannot_finish_a_reopened_document_or_another_build() {
        let mut info = BuildInfo::default();
        info.reset(versions(7), versions(7));
        let old = info.generation();
        info.handle_event(old, Some(url()), &event(1));
        info.invalidate(HashMap::new());
        info.reset(versions(7), versions(7));
        let current = info.generation();
        assert!(!info.finish(old, 1));
        assert!(!info.progress().finished);
        info.handle_event(current, Some(url()), &event(2));
        assert!(!info.finish(old, 1));
        assert!(!info.finish(current, 1));
        assert!(!info.progress().finished);
        assert!(info.finish(current, 2));
        assert!(info.progress().finished);
        info.invalidate(versions(8));
        assert!(!info.progress().finished);
        assert!(!info.finish(current, 2));
    }

    #[test]
    fn building_spans_the_interval_before_the_first_event() {
        let mut info = BuildInfo::default();
        assert!(!info.is_building());
        info.reset([], HashMap::new());
        assert!(info.is_building());
        let old = info.generation();
        info.reset([], HashMap::new());
        info.finish_empty(old);
        assert!(info.is_building());
        info.finish_empty(info.generation());
        assert!(!info.is_building());
        info.reset([], HashMap::new());
        info.invalidate(HashMap::new());
        assert!(!info.is_building());
    }

    #[test]
    fn stale_generation_cannot_claim_a_new_build_or_publish_after_same_version_reopen() {
        let mut info = BuildInfo::default();
        info.reset(versions(7), versions(7));
        let old = info.generation();
        assert_eq!(
            info.handle_event(old, Some(url()), &event(1))
                .unwrap()
                .version,
            Some(7)
        );
        let closed = info.invalidate(HashMap::new());
        assert_eq!(closed.len(), 1);
        assert_eq!(closed[0].version, None);
        assert!(closed[0].diagnostics.is_empty());
        info.reset(versions(7), versions(7));
        let reopened = info.generation();
        assert_ne!(old, reopened);
        assert!(info.handle_event(old, Some(url()), &event(1)).is_none());
        assert_eq!(info.progress().build_id, None);
        assert!(info.progress().docs[&url()].verified.is_empty());
        info.handle_event(reopened, Some(url()), &event(2));
        assert!(info.handle_event(old, Some(url()), &event(1)).is_none());
        assert!(info
            .handle_event(reopened, Some(url()), &event(1))
            .is_none());
        assert_eq!(info.progress().build_id, Some(2));
        assert_eq!(info.progress().docs[&url()].verified, vec![(4, 4)]);
    }

    #[test]
    fn edited_documents_suppress_old_snapshot_results_and_clear_with_the_current_version() {
        let mut info = BuildInfo::default();
        info.reset(versions(3), versions(3));
        let before_edit = info.generation();
        info.handle_event(before_edit, Some(url()), &event(1));
        let cleared = info.invalidate(versions(4));
        assert_eq!(cleared[0].version, Some(4));
        assert!(cleared[0].diagnostics.is_empty());
        info.reset(versions(3), versions(4));
        assert!(info
            .handle_event(info.generation(), Some(url()), &event(2))
            .is_none());
        assert!(!info.progress().docs.contains_key(&url()));
        info.reset(versions(4), versions(4));
        let published = info
            .handle_event(info.generation(), Some(url()), &event(3))
            .unwrap();
        assert_eq!(published.version, Some(4));
    }

    #[test]
    fn disk_modules_have_unversioned_diagnostics_and_no_editor_verification_lines() {
        let mut info = BuildInfo::default();
        info.reset([], HashMap::new());
        let published = info
            .handle_event(info.generation(), Some(url()), &event(1))
            .unwrap();
        assert_eq!(published.version, None);
        assert!(info.progress().docs.is_empty());
    }

    #[test]
    fn a_zero_goal_build_clears_previous_progress_and_duplicate_ranges_are_collapsed() {
        let mut info = BuildInfo::default();
        info.reset(versions(1), versions(1));
        let generation = info.generation();
        info.handle_event(generation, Some(url()), &event(1));
        info.handle_event(generation, Some(url()), &event(1));
        assert_eq!(info.progress().docs[&url()].verified, vec![(4, 4)]);
        info.reset(versions(2), versions(2));
        let mut empty = event(2);
        empty.progress = Some((0, 0));
        empty.verified = None;
        empty.diagnostic = None;
        info.handle_event(info.generation(), None, &empty);
        assert_eq!(info.progress().build_id, Some(2));
        assert_eq!(info.progress().done, 0);
        assert_eq!(info.progress().total, 0);
        assert!(info.progress().docs[&url()].verified.is_empty());
    }
    #[test]
    fn theorem_ranges_subsume_children_without_duplicates_or_event_order_assumptions() {
        let mut doc = DocumentBuildInfo::default();
        doc.verify(4, 4);
        doc.verify(2, 2);
        doc.verify(0, 6);
        doc.verify(2, 2);
        doc.verify(0, 6);
        doc.verify(10, 12);
        assert_eq!(doc.verified, vec![(0, 6), (10, 12)]);
    }

    #[test]
    fn every_failure_blocks_overlapping_success_and_late_failure_removes_a_mark() {
        let warning = |line| {
            Diagnostic::new_simple(
                Range::new(Position::new(line, 0), Position::new(line, 1)),
                "unverified".to_string(),
            )
        };
        let mut doc = DocumentBuildInfo::default();
        doc.add_diagnostic(warning(2));
        doc.add_diagnostic(warning(20));
        doc.verify(0, 6);
        assert!(doc.verified.is_empty());
        doc.verify(10, 12);
        assert_eq!(doc.verified, vec![(10, 12)]);
        doc.add_diagnostic(warning(11));
        assert!(doc.verified.is_empty());
        let mut information = warning(31);
        information.severity = Some(tower_lsp::lsp_types::DiagnosticSeverity::INFORMATION);
        doc.add_diagnostic(information);
        doc.verify(30, 32);
        assert_eq!(doc.verified, vec![(30, 32)]);
    }
}
