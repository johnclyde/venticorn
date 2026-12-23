// Modified for Venticorn: shared cache publication is atomic and preserves prior valid entries.
use std::path::PathBuf;
use venticorn::builder::{BuildStatus, Builder};
use venticorn::module::ModuleRef;
use venticorn::project::Project;

fn named(name: &str) -> ModuleRef {
    ModuleRef::Name(name.into())
}

#[test]
fn repeated_builds_reuse_then_reverify_source_and_dependency_edits() {
    let mut project = Project::new_mock();
    let dependency = "type Item: axiom\nlet a: Item = axiom\nlet b: Item = axiom\nlet c: Item = axiom\naxiom ab { a = b }\naxiom bc { b = c }\ntheorem ac { a = c }";
    let main = "import dependency\ntheorem equality { dependency.a = dependency.c }";
    project.mock("/mock/dependency.ac", dependency);
    project.mock("/mock/main.ac", main);
    let first = project.sync_build_report();
    assert_eq!(first.status, BuildStatus::Good);
    assert_eq!((first.num_success, first.num_cached), (2, 0));
    let again = project.sync_build_report();
    assert_eq!(again.status, BuildStatus::Good);
    assert_eq!(
        (
            again.num_success,
            again.num_cached,
            again.goals_done,
            again.goals_total
        ),
        (0, 2, 2, 2)
    );
    project
        .update_file(PathBuf::from("/mock/main.ac"), &format!("{main}\n"), 1)
        .unwrap();
    let changed = project.sync_build_report();
    assert_eq!(changed.status, BuildStatus::Good);
    assert_eq!((changed.num_success, changed.num_cached), (1, 1));
    project
        .update_file(
            PathBuf::from("/mock/dependency.ac"),
            &format!("{dependency}\n"),
            1,
        )
        .unwrap();
    let changed = project.sync_build_report();
    assert_eq!(changed.status, BuildStatus::Good);
    assert_eq!((changed.num_success, changed.num_cached), (2, 0));
}

#[test]
fn callbacks_see_only_prior_completed_entries_and_cancel_does_not_publish_partial_work() {
    let mut project = Project::new_mock();
    project.mock("/mock/old.ac", "theorem old { true }");
    assert_eq!(project.sync_build_report().num_success, 1);
    project.mock("/mock/anew.ac", "theorem new { true }");
    project.mock("/mock/zlast.ac", "theorem last { true }");
    let mut builder = Builder::with_cache(project.cached_build(), |event| {
        // A callback may safely inspect the shared cache; no cache lock is held while emitting.
        assert_eq!(project.cached_build().num_modules(), 1);
        assert!(project.cached_build().get(&named("anew")).is_none());
        if event.verified.is_some() {
            project.stop_build();
        }
    });
    project.build(&mut builder);
    assert_eq!(builder.status, BuildStatus::Error);
    assert!(builder.cache().is_none());
    assert_eq!(project.cached_build().num_modules(), 1);
    assert!(project.cached_build().get(&named("old")).is_some());
    drop(builder);
    project.allow_build();
    let completed = project.sync_build_report();
    assert_eq!(completed.status, BuildStatus::Good);
    assert_eq!((completed.num_success, completed.num_cached), (2, 1));
    assert_eq!(project.cached_build().num_modules(), 3);
}

#[test]
fn failed_load_preserves_previous_cache_but_cannot_reuse_changed_false_goals() {
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", "theorem claim { true }");
    assert_eq!(project.sync_build_report().num_success, 1);
    let original = project
        .cached_build()
        .get(&named("main"))
        .unwrap()
        .fingerprint();
    project
        .update_file(PathBuf::from("/mock/main.ac"), "theorem claim {", 1)
        .unwrap();
    let failed = project.sync_build_report();
    assert_eq!(failed.status, BuildStatus::Error);
    assert!(failed.cache.is_none());
    assert_eq!(
        project
            .cached_build()
            .get(&named("main"))
            .unwrap()
            .fingerprint(),
        original
    );
    project
        .update_file(PathBuf::from("/mock/main.ac"), "theorem claim { false }", 2)
        .unwrap();
    for _ in 0..2 {
        let failed = project.sync_build_report();
        assert_eq!(failed.status, BuildStatus::Warning);
        assert_eq!((failed.num_success, failed.num_cached), (0, 0));
        assert!(!failed.events.iter().any(|event| event.verified.is_some()));
    }
    project
        .update_file(PathBuf::from("/mock/main.ac"), "theorem claim { true }", 3)
        .unwrap();
    let restored = project.sync_build_report();
    assert_eq!(restored.status, BuildStatus::Good);
    assert_eq!((restored.num_success, restored.num_cached), (0, 1));
}

#[test]
fn warnings_publish_only_independent_successful_modules() {
    let mut project = Project::new_mock();
    project.mock("/mock/good.ac", "theorem good { true }");
    project.mock("/mock/bad.ac", "theorem bad { false }");
    let first = project.sync_build_report();
    assert_eq!(first.status, BuildStatus::Warning);
    assert_eq!((first.num_success, first.num_cached), (1, 0));
    assert_eq!(project.cached_build().num_modules(), 1);
    let second = project.sync_build_report();
    assert_eq!(second.status, BuildStatus::Warning);
    assert_eq!((second.num_success, second.num_cached), (0, 1));
    assert!(second
        .events
        .iter()
        .any(|event| event.module == named("bad") && event.diagnostic.is_some()));
}

#[test]
fn concrete_replay_requires_fresh_search_even_for_an_unchanged_module() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/main.ac",
        "let p: Bool = axiom\naxiom fact { p }\ntheorem claim { p }",
    );
    assert!(project.sync_build_report().status.is_good());
    assert_eq!(project.sync_build_report().num_cached, 1);
    project.use_certs = true;
    for _ in 0..2 {
        let mut report = project.builder(|_| {});
        project.build(&mut report);
        assert!(report.status.is_good());
        assert_eq!(
            (report.num_cached, report.num_success, report.searches_total),
            (0, 1, 1)
        );
    }
    project.use_certs = false;
    assert_eq!(project.sync_build_report().num_cached, 1);
}

#[test]
fn strict_replay_rejects_hash_shortcuts_before_library_discovery() {
    let config = venticorn::project::ProjectConfig {
        check_hashes: true,
        use_certs: true,
        verify: true,
        cache_policy: venticorn::persistent_cache::CachePolicy::ReadOnly,
        ..venticorn::project::ProjectConfig::fresh()
    };
    let err = Project::local_with_config(std::path::Path::new("."), config)
        .err()
        .unwrap();
    assert!(err.to_string().contains("cannot skip goals by hash"));
}

#[test]
fn collecting_training_rows_cannot_silently_bypass_certificate_checks() {
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", "theorem t { true }");
    project.use_certs = true;
    let mut builder = project.builder(|_| {});
    builder.create_dataset();
    project.build(&mut builder);
    assert!(builder.status.is_error());
    assert_eq!(builder.searches_total, 0);
    assert!(builder.certificates().is_none());
}

#[test]
fn a_selected_goal_never_publishes_a_partial_cache() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/main.ac",
        "theorem first { true }\ntheorem later { false }",
    );
    let mut builder = project.builder(|_| {});
    assert!(builder.set_single_goal("main", 0, &project).is_err());
    assert!(builder.set_single_goal("missing", 1, &project).is_err());
    builder.set_single_goal("main", 1, &project).unwrap();
    project.build(&mut builder);
    assert!(builder.status.is_good());
    assert_eq!(
        (
            builder.goals_total,
            builder.goals_done,
            builder.searches_total
        ),
        (1, 1, 1)
    );
    assert!(builder.cache().is_none());
    assert!(builder.certificates().is_none());
}

#[test]
fn implicit_line_selection_rejects_ambiguous_projects() {
    let mut project = Project::new_mock();
    let mut builder = project.builder(|_| {});
    assert!(builder.select_target_line(1, &project).is_err());
    project.mock("/mock/a.ac", "theorem a1 { true }");
    project.mock("/mock/b.ac", "theorem b1 { true }");
    assert!(builder.select_target_line(1, &project).is_err());
}

#[test]
fn a_builder_can_reprove_cached_goals_without_disabling_reuse_for_the_project() {
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", "theorem identity { true }");
    assert_eq!(project.sync_build_report().num_success, 1);
    let mut builder = project.builder(|_| {});
    builder.check_hashes = false;
    builder.build(&project);
    assert_eq!((builder.num_success, builder.num_cached), (1, 0));
    assert_eq!(project.sync_build_report().num_cached, 1);
}

#[test]
fn restarting_builds_does_not_revive_cancelled_processors() {
    let mut project = Project::new_mock();
    let old = project.build_stopped.clone();
    project.stop_builds();
    project.allow_builds();
    assert!(old.is_cancelled());
    assert!(!project.build_stopped.is_cancelled());
    project.stop_builds();
    assert!(project.build_stopped.is_cancelled());
}

#[test]
fn cancellation_stops_before_replaying_the_next_goal() {
    let mut project = Project::new_mock();
    project.use_certs = true;
    project.mock(
        "/mock/main.ac",
        "theorem first { true }\ntheorem second { true }",
    );
    let mut report = project.builder(|event| {
        if event.verified.is_some() {
            project.stop_build();
        }
    });
    project.build(&mut report);
    assert_eq!(report.status, BuildStatus::Error);
    assert_eq!(
        (
            report.goals_done,
            report.searches_total,
            report.certs_created
        ),
        (1, 1, 1)
    );
    assert!(report.certificates().is_none());
    drop(report);
    project.allow_build();
    let mut next = project.builder(|_| {});
    project.build(&mut next);
    assert_eq!((next.goals_done, next.certs_created), (2, 2));
}

#[test]
fn default_configured_mocks_check_every_build_and_do_not_read_from_disk() {
    let mut project = Project::mock_with_config(Default::default());
    project.mock("/mock/base.ac", "theorem one { true }");
    project.mock("/mock/main.ac", "import base\ntheorem two { true }");
    for count in [2, 2, 3] {
        if count == 3 {
            project.mock(
                "/mock/main.ac",
                "import base\ntheorem two { true }\ntheorem three { true }",
            );
        }
        let mut build = project.builder(|_| {});
        project.build(&mut build);
        assert!(build.status.is_good());
        assert_eq!(
            (
                build.num_success,
                build.searches_total,
                build.certs_created,
                build.num_cached
            ),
            (count, count, count, 0)
        );
        assert!(build.certificates().is_some());
        assert!(build.cache().is_none());
    }
    assert_eq!(project.cached_build().num_modules(), 0);
}

#[test]
fn diagnostics_stay_short_while_logs_include_the_source_position() {
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", "\ntheorem impossible { false }");
    let mut found = false;
    let mut builder = project.builder(|event| {
        if let Some(diagnostic) = &event.diagnostic {
            let message = event.formatted_log(&project).unwrap();
            assert!(message.contains("main.ac, line 2:"), "{message}");
            assert!(message.ends_with(&diagnostic.message));
            assert!(!diagnostic.message.contains("main.ac, line"));
            found = true;
        }
    });
    project.build(&mut builder);
    drop(builder);
    assert!(found);
}

#[test]
fn search_start_is_verbose_and_never_marks_a_goal_as_verified() {
    let mut project = Project::new_mock();
    project.set_cache_policy(venticorn::persistent_cache::CachePolicy::Disabled);
    project.mock("/mock/main.ac", "theorem simple { true }");
    for verbose in [false, true] {
        let mut starts = 0;
        let mut builder = project.builder(|event| {
            if event
                .log_message
                .as_deref()
                .is_some_and(|m| m.contains("searching for a proof"))
            {
                assert!(event.verified.is_none() && event.diagnostic.is_none());
                starts += 1;
            }
        });
        builder.verbose = verbose;
        project.build(&mut builder);
        drop(builder);
        assert_eq!(starts, usize::from(verbose));
    }
}
