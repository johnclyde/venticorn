use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

static NEXT_DIRECTORY: AtomicUsize = AtomicUsize::new(0);

struct TestDirectory(PathBuf);

impl TestDirectory {
    fn new() -> Self {
        let id = NEXT_DIRECTORY.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("venticorn_discovery_{}_{}", std::process::id(), id));
        fs::create_dir(&path).expect("create test directory");
        Self(path)
    }

    fn library(&self, name: &str, theorem: &str) -> PathBuf {
        let path = self.0.join(name);
        fs::create_dir_all(&path).unwrap();
        fs::write(path.join("main.ac"), theorem).unwrap();
        path
    }

    fn verify(&self, working_dir: &Path) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_verify"));
        command
            .current_dir(working_dir)
            .env_remove("VENTICORN_LIBRARY")
            .args(["--module", "main"]);
        command
    }
}

impl Drop for TestDirectory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn assert_success(output: Output) {
    assert!(
        output.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(String::from_utf8_lossy(&output.stdout).contains("1/1 OK"));
}

#[test]
fn discovers_compatible_library_names_from_working_directory() {
    for name in ["venticorn-library", "acornlib", "acorn-library"] {
        let directory = TestDirectory::new();
        let library = directory.library(name, "theorem trivial { true }");
        let checkout = directory.0.join("checkout/src");
        fs::create_dir_all(&checkout).unwrap();
        assert_success(directory.verify(&checkout).output().unwrap());

        let nested = library.join("nested");
        fs::create_dir(&nested).unwrap();
        assert_success(directory.verify(&nested).output().unwrap());
    }
}

#[test]
fn discovery_prefers_venticorn_name_at_the_same_location() {
    let directory = TestDirectory::new();
    directory.library("acornlib", "theorem impossible { false }");
    directory.library("venticorn-library", "theorem trivial { true }");

    assert_success(directory.verify(&directory.0).output().unwrap());
}

#[test]
fn explicit_library_overrides_discovery() {
    let directory = TestDirectory::new();
    directory.library("venticorn-library", "theorem trivial { true }");
    let selected = directory.library("selected", "theorem impossible { false }");

    let output = directory
        .verify(&directory.0)
        .env("VENTICORN_LIBRARY", selected)
        .output()
        .unwrap();

    assert_eq!(output.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&output.stdout).contains("could not be verified"));
}

#[test]
fn relative_override_uses_the_working_directory() {
    let directory = TestDirectory::new();
    directory.library("selected", "theorem trivial { true }");
    let checkout = directory.0.join("checkout");
    fs::create_dir(&checkout).unwrap();

    assert_success(
        directory
            .verify(&checkout)
            .env("VENTICORN_LIBRARY", "../selected")
            .output()
            .unwrap(),
    );
}

#[test]
fn invalid_override_never_falls_back_to_a_discovered_library() {
    let directory = TestDirectory::new();
    directory.library("venticorn-library", "theorem trivial { true }");
    fs::write(directory.0.join("file"), "not a directory").unwrap();

    for value in ["missing", "file", ""] {
        let output = directory
            .verify(&directory.0)
            .env("VENTICORN_LIBRARY", value)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1));
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains("VENTICORN_LIBRARY"), "{stderr}");
        assert!(!stderr.contains("panicked"), "{stderr}");
    }
}

#[test]
fn imported_parse_error_has_failure_exit_status() {
    let directory = TestDirectory::new();
    let library = directory.library("selected", "import broken");
    fs::write(library.join("broken.ac"), "theorem unfinished {").unwrap();

    let output = directory
        .verify(&directory.0)
        .env("VENTICORN_LIBRARY", library)
        .output()
        .unwrap();

    assert_eq!(output.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&output.stdout).contains("Compilation failed."));
}

#[test]
fn verify_help_does_not_require_a_library() {
    let output = Command::new(env!("CARGO_BIN_EXE_verify"))
        .env("VENTICORN_LIBRARY", "")
        .arg("--help")
        .output()
        .unwrap();
    assert!(output.status.success());
    assert!(String::from_utf8_lossy(&output.stdout).contains("--module"));
}

#[test]
fn search_uses_the_explicit_library() {
    let directory = TestDirectory::new();
    let library = directory.library("selected", "theorem trivial { true }");
    let output = Command::new(env!("CARGO_BIN_EXE_search"))
        .current_dir(&directory.0)
        .env("VENTICORN_LIBRARY", library)
        .args(["main", "1"])
        .output()
        .unwrap();

    assert!(output.status.success());
    assert!(String::from_utf8_lossy(&output.stdout).contains("Success!"));
}

#[test]
fn search_and_profiling_report_invalid_library_without_panicking() {
    for (binary, args) in [
        (env!("CARGO_BIN_EXE_search"), vec!["main", "1"]),
        (env!("CARGO_BIN_EXE_profile_prover"), vec![]),
        (env!("CARGO_BIN_EXE_profile_verifier"), vec![]),
    ] {
        let output = Command::new(binary)
            .env("VENTICORN_LIBRARY", "")
            .args(args)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1));
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains("VENTICORN_LIBRARY"), "{stderr}");
        assert!(!stderr.contains("panicked"), "{stderr}");
    }
}

#[test]
fn discovered_library_paths_can_construct_an_external_project() {
    let directory = TestDirectory::new();
    let library = directory.library("acornlib", "theorem identity { true }");
    let path = venticorn::project::Project::find_local_library(&directory.0)
        .unwrap()
        .unwrap();
    assert_eq!(path, library.canonicalize().unwrap());
    let mut project = venticorn::project::Project::from_library_root(path).unwrap();
    assert!(project.add_target_by_name("main"));
}

#[test]
fn explicit_project_roots_and_discovery_starts_must_be_directories() {
    let directory = TestDirectory::new();
    let file = directory.0.join("acornlib");
    fs::write(&file, "not a library").unwrap();
    assert!(venticorn::project::Project::find_local_library(&file).is_err());
    assert!(venticorn::project::Project::from_library_root(file).is_err());
    assert!(venticorn::project::Project::from_library_root(directory.0.join("missing")).is_err());
}

#[test]
fn missing_library_search_directory_reports_the_path_and_io_error() {
    let directory = TestDirectory::new();
    let missing = directory.0.join("missing-start");
    let cause = missing.canonicalize().unwrap_err();
    let error = venticorn::project::Project::find_local_library(&missing).unwrap_err();
    assert!(
        error.to_string().contains(&missing.display().to_string()),
        "{error}"
    );
    assert!(error.to_string().contains(&cause.to_string()), "{error}");
}

#[test]
fn the_combined_command_reports_the_release_version_without_a_library() {
    let dir = TestDirectory::new();
    for flag in ["--version", "-v"] {
        let output = Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&dir.0)
            .env("VENTICORN_LIBRARY", dir.0.join("missing"))
            .arg(flag)
            .output()
            .unwrap();
        assert!(
            output.status.success() && output.stderr.is_empty(),
            "{output:?}"
        );
        assert_eq!(
            String::from_utf8(output.stdout).unwrap(),
            format!("{}\n", include_str!("../VERSION").trim())
        );
    }
}

#[test]
fn missing_library_reports_the_search_origin_and_how_to_override_it() {
    let dir = TestDirectory::new();
    for exe in [
        env!("CARGO_BIN_EXE_verify"),
        env!("CARGO_BIN_EXE_venticorn"),
    ] {
        let output = Command::new(exe)
            .current_dir(&dir.0)
            .env_remove("VENTICORN_LIBRARY")
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(
            error.contains(&dir.0.canonicalize().unwrap().display().to_string())
                && error.contains("VENTICORN_LIBRARY")
                && !error.contains("panicked"),
            "{error}"
        );
    }
}

#[test]
fn whole_library_verification_reports_a_broken_dependency_once() {
    let directory = TestDirectory::new();
    let library = directory.library("acornlib", "import broken");
    fs::write(library.join("broken.ac"), "theorem invalid { missing }").unwrap();
    fs::write(library.join("another.ac"), "import broken").unwrap();
    for args in [&[][..], &["main"]] {
        let output = Command::new(env!("CARGO_BIN_EXE_verify"))
            .env("VENTICORN_LIBRARY", &library)
            .args(args)
            .output()
            .unwrap();
        let text = String::from_utf8_lossy(&output.stdout);
        assert_eq!(output.status.code(), Some(1), "{text}");
        assert_eq!(
            text.matches("import error:").count(),
            usize::from(!args.is_empty()),
            "{text}"
        );
        assert_eq!(
            text.matches("compilation error:").count(),
            usize::from(args.is_empty()),
            "{text}"
        );
        assert!(!text.contains("\n\n\n"), "{text}");
    }
}

#[test]
fn explicit_start_resolves_relative_file_arguments_without_changing_directories() {
    use std::process::ExitCode;
    use venticorn::verifier::{Verifier, VerifierMode};
    let before = std::env::current_dir().unwrap();
    let directory = TestDirectory::new();
    let library = directory.library("acornlib", "theorem truth { true }");
    let run = || Verifier::new(VerifierMode::Full, Some("main.ac".into()), false);
    assert_eq!(run().run_from(&library), ExitCode::SUCCESS);
    assert_eq!(run().run_from(&directory.0), ExitCode::FAILURE);
    assert_eq!(std::env::current_dir().unwrap(), before);
}

#[test]
fn verifier_returns_errors_and_can_run_again_from_the_same_directory() {
    use venticorn::verifier::{Verifier, VerifierMode};
    let directory = TestDirectory::new();
    let library = directory.library("acornlib", "theorem identity { true }");
    let verify = |module: &str| {
        Verifier::for_module(VerifierMode::Full, module.into(), false).verify_from(&library)
    };
    let error = verify("missing").unwrap_err();
    assert!(
        error.contains("missing") && error.contains(".ac"),
        "{error}"
    );
    assert_one_search(verify("main").unwrap());
    fs::write(library.join("main.ac"), "theorem wrong { false }").unwrap();
    assert!(verify("main").is_err());
}

#[test]
fn manifest_selects_src_for_discovery_and_explicit_libraries() {
    use venticorn::project::Project;
    let directory = TestDirectory::new();
    let library = directory.library("acornlib", "theorem wrong { false }");
    let src = library.join("src");
    fs::create_dir(&src).unwrap();
    fs::write(src.join("main.ac"), "theorem truth { true }").unwrap();
    assert_eq!(
        Project::find_local_library(&src).unwrap().unwrap(),
        library.canonicalize().unwrap()
    );
    fs::write(library.join("acorn.toml"), "").unwrap();
    assert_eq!(
        Project::find_local_library(&src).unwrap().unwrap(),
        src.canonicalize().unwrap()
    );
    assert_success(directory.verify(&library).output().unwrap());
    assert_success(
        directory
            .verify(&directory.0)
            .env("VENTICORN_LIBRARY", &library)
            .output()
            .unwrap(),
    );
    use venticorn::verifier::{Verifier, VerifierMode};
    assert_one_search(
        Verifier::for_module(VerifierMode::Full, "main".into(), false)
            .verify_from(&library)
            .unwrap(),
    );
    let mut project = Project::from_library_root(library).unwrap();
    assert!(project.add_target_by_name("main"));
    assert_eq!(project.sync_build_report().num_success, 1);
}

fn assert_one_search(
    (status, metrics): (
        venticorn::builder::BuildStatus,
        venticorn::builder::BuildMetrics,
    ),
) {
    assert!(status.is_good());
    assert_eq!(
        (metrics.goals_total, metrics.goals_done, metrics.num_success),
        (1, 1, 1)
    );
    assert_eq!((metrics.searches_total, metrics.num_cached), (1, 0));
}

#[test]
fn manifest_cache_is_outside_the_source_tree() {
    use venticorn::verifier::{Verifier, VerifierMode};
    let directory = TestDirectory::new();
    let library = directory.library("alternative", "theorem wrong { false }");
    let src = library.join("src");
    fs::create_dir_all(src.join("src")).unwrap();
    fs::write(library.join("acorn.toml"), "").unwrap();
    fs::write(src.join("main.ac"), "theorem truth { true }").unwrap();
    assert_success(directory.verify(&src).arg("--no-cache").output().unwrap());
    assert!(!library.join(".venticorn-cache").exists());
    assert_success(directory.verify(&src).output().unwrap());
    assert!(library
        .join(".venticorn-cache/certificates/main.jsonl")
        .is_file());
    assert!(!src.join(".venticorn-cache").exists());
    fs::write(src.join("acorn.toml"), "").unwrap();
    let verifier = Verifier::for_module(VerifierMode::Standard, "main".into(), false);
    assert_one_search(verifier.verify_from(&library).unwrap());
    let (status, metrics) = verifier.verify_from(&library).unwrap();
    assert!(status.is_good());
    assert_eq!(
        (metrics.goals_total, metrics.goals_done, metrics.num_cached),
        (1, 1, 1)
    );
    assert_eq!(metrics.searches_total, 0);
    let cache = library.join(".venticorn-cache");
    assert!(fs::read_dir(cache).unwrap().next().is_some());
    assert!(!src.join(".venticorn-cache").exists());
}

fn filtered_inheritance(imported: bool) {
    use venticorn::verifier::{Verifier, VerifierMode};
    let directory = TestDirectory::new();
    let library = directory.0.join("hierarchy");
    let src = library.join("src");
    fs::create_dir_all(&src).unwrap();
    fs::write(library.join("acorn.toml"), "").unwrap();
    let declarations = r#"
        typeclass F: Foo {
            foo_property: Bool
        }
        typeclass B: Bar extends Foo {
            bar_property: Bool
        }
        axiom bar_has_foo_property<B: Bar> {
            B.foo_property
        }
        axiom derive_bar<B: Bar> {
            B.foo_property implies B.bar_property
        }
        typeclass Z: Baz extends Bar {
            baz_property: Bool
        }
    "#;
    let prefix = if imported {
        fs::write(src.join("foo.ac"), declarations).unwrap();
        "from foo import Baz"
    } else {
        declarations
    };
    fs::write(
        src.join("main.ac"),
        format!("{prefix}\ntheorem inherited<T: Baz> {{ T.foo_property }}\ntheorem derived<T: Baz> {{ T.bar_property }}"),
    )
    .unwrap();
    let verify = |mode| {
        Verifier::for_module(mode, "main".into(), false)
            .verify_from(&library)
            .unwrap()
    };
    let (status, cold) = verify(VerifierMode::Standard);
    assert!(status.is_good());
    assert_eq!((cold.num_success, cold.searches_total), (2, 2));
    // The inherited property is immediate. The derived property needs an activation.
    let (status, metrics) = verify(VerifierMode::Filtered);
    assert!(status.is_good());
    assert_eq!(
        (
            metrics.hinted_searches,
            metrics.hinted_successes,
            metrics.hint_fallbacks
        ),
        (1, 1, 0)
    );
    assert_eq!((metrics.searches_total, metrics.num_cached), (2, 0));
}

#[test]
fn filtered_proof_uses_imported_transitive_inheritance() {
    filtered_inheritance(true);
}

#[test]
fn filtered_proof_uses_local_transitive_inheritance() {
    filtered_inheritance(false);
}

#[test]
fn a_cyclic_import_cannot_pass_targeted_verification() {
    let directory = TestDirectory::new();
    let library = directory.library("acornlib", "import other");
    fs::write(library.join("other.ac"), "import main").unwrap();
    let result = directory.verify(&library).output().unwrap();
    assert_eq!(result.status.code(), Some(1));
    let output = format!(
        "{}{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
    assert!(output.contains("Compilation failed."), "{output}");
    assert!(!output.contains("Verification succeeded."));
    assert!(
        output.contains("other.ac, line 1: circular import of 'main'"),
        "{output}"
    );
    assert_eq!(output.lines().filter(|line| line.contains("^^")).count(), 1);
    use venticorn::verifier::{Verifier, VerifierMode};
    fs::write(library.join("other.ac"), "import third").unwrap();
    fs::write(
        library.join("third.ac"),
        "// the closing edge\nimport other",
    )
    .unwrap();
    let error = Verifier::for_module(VerifierMode::Standard, "main".into(), false)
        .verify_from(&library)
        .unwrap_err();
    assert!(
        error.contains("third.ac, line 2: circular import of 'other'"),
        "{error}"
    );
    assert_eq!(error.matches("circular import").count(), 1);
}

#[test]
fn verifier_captures_verified_source_ranges_without_replaying_search() {
    use venticorn::verifier::{Verifier, VerifierMode};
    let directory = TestDirectory::new();
    let library = directory.library("acornlib", "// header\ntheorem truth { true }");
    let output = Verifier::for_module(VerifierMode::Standard, "main".into(), false)
        .verify_with_events(&library)
        .unwrap();
    assert!(output.status.is_good());
    assert_eq!(output.num_verified(), 1);
    assert_eq!(output.metrics.searches_total, 1);
    assert_eq!(
        output
            .events
            .iter()
            .filter_map(|e| e.verified)
            .collect::<Vec<_>>(),
        vec![(1, 1)]
    );
}

#[test]
fn captured_declarations_are_separate_from_proof_counts() {
    use venticorn::verifier::{Verifier, VerifierMode};
    let directory = TestDirectory::new();
    let library = directory.library(
        "acornlib",
        "let p: Bool = axiom\naxiom given { p }\ntheorem claim { p }",
    );
    let verifier = Verifier::for_module(VerifierMode::Standard, "main".into(), false);
    let output = verifier.verify_with_events(&library).unwrap();
    assert_eq!(output.metrics.goals_total, 1);
    assert_eq!(output.metrics.num_success, 1);
    let ranges = output
        .events
        .iter()
        .filter_map(|e| e.verified)
        .collect::<Vec<_>>();
    let warm = verifier.verify_with_events(&library).unwrap();
    assert_eq!(warm.metrics.num_cached, 1);
    assert_eq!(warm.metrics.searches_total, 0);
    assert_eq!(warm.num_verified(), output.num_verified());
    assert_eq!(
        warm.events
            .iter()
            .filter_map(|e| e.verified)
            .collect::<Vec<_>>(),
        ranges
    );
    assert_eq!(ranges, [(1, 1), (2, 2)]);
}

#[test]
fn combined_help_explains_verification_and_search() {
    let output = Command::new(env!("CARGO_BIN_EXE_venticorn"))
        .arg("--help")
        .output()
        .unwrap();
    assert!(output.status.success());
    let help = String::from_utf8(output.stdout).unwrap();
    for term in [
        "entire library",
        "--line",
        "--filtered",
        "--no-cache",
        "--version",
    ] {
        assert!(help.contains(term), "{help}");
    }
    assert!(!help.contains("--extension-root"));
    assert!(!help.contains("--workspace-root"));
}

#[test]
fn project_diagnostics_keep_import_context_when_converted_to_text() {
    use venticorn::project::{ImportError, LoadError};
    let failure = ImportError::Unavailable(LoadError("missing source".into()));
    assert_eq!(String::from(failure), "missing source");
    let cycle = ImportError::Circular(venticorn::module::ModuleId(3));
    let expected = cycle.to_string();
    assert_eq!(String::from(cycle), expected);
}

#[test]
fn borrowed_verification_releases_the_project_and_observes_edits() {
    use venticorn::project::Project;
    use venticorn::verifier::Verifier;
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", "theorem truth { true }");
    let stopped = std::sync::Arc::downgrade(&project.build_stopped);
    let output = Verifier::verify_loaded(&project).unwrap();
    assert_eq!(output.num_verified(), 1);
    assert_eq!(output.metrics.searches_total, 1);
    project.mock("/mock/main.ac", "theorem wrong { false }");
    assert!(Verifier::verify_loaded(&project).is_err());
    project.mock("/mock/main.ac", "theorem repaired { true }");
    assert_eq!(Verifier::verify_loaded(&project).unwrap().num_verified(), 1);
    drop(project);
    assert!(stopped.upgrade().is_none());
    assert_eq!(output.num_verified(), 1);
}

#[test]
fn profiling_reports_verification_failures_through_its_exit_code() {
    let directory = TestDirectory::new();
    let library = directory.library("selected", "theorem impossible { false }");
    let output = Command::new(env!("CARGO_BIN_EXE_profile_verifier"))
        .env("VENTICORN_LIBRARY", library)
        .arg("main")
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1));
    assert!(!String::from_utf8_lossy(&output.stderr).contains("panicked"));
}

#[test]
fn profiling_replay_requires_certificates_and_performs_no_search() {
    let directory = TestDirectory::new();
    let library = directory.library("selected", "theorem trivial { true }");
    let replay = || {
        Command::new(env!("CARGO_BIN_EXE_profile_verifier"))
            .env("VENTICORN_LIBRARY", &library)
            .arg("--reverify")
            .output()
            .unwrap()
    };
    assert_eq!(replay().status.code(), Some(1));
    let populate = Command::new(env!("CARGO_BIN_EXE_profile_verifier"))
        .env("VENTICORN_LIBRARY", &library)
        .args(["--certs", "main"])
        .output()
        .unwrap();
    assert!(populate.status.success());
    let result = replay();
    assert!(result.status.success());
    assert!(String::from_utf8_lossy(&result.stdout).contains("0 searches performed"));
}

#[test]
fn build_directory_follows_the_selected_library_layout() {
    use venticorn::{persistent_cache::CachePolicy, project::Project};
    let root = std::env::temp_dir().join(format!("venticorn_layout_{}", std::process::id()));
    std::fs::create_dir_all(root.join("src")).unwrap();
    let root = root.canonicalize().unwrap();
    for configured in [false, true] {
        if configured {
            std::fs::write(root.join("acorn.toml"), "").unwrap();
        }
        let mut p = Project::from_library_root(root.clone()).unwrap();
        assert_eq!(
            p.src_dir(),
            if configured {
                root.join("src")
            } else {
                root.clone()
            }
        );
        assert_eq!(p.build_dir(), None);
        p.set_cache_policy(CachePolicy::ReadOnly);
        assert_eq!(p.build_dir(), Some(root.join(".venticorn-cache").as_path()));
        assert!(!p.build_dir().unwrap().exists());
    }
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn profile_verifier_defaults_to_certificate_replay() {
    let directory = TestDirectory::new();
    let library = directory.library("profile_default", "theorem trivial { true }");
    for (args, expected) in [
        (vec![], "1 searches performed"),
        (vec![], "1 cached certificates"),
        (vec!["--no-cache"], "1 searches performed"),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_profile_verifier"))
            .env("VENTICORN_LIBRARY", &library)
            .args(args)
            .output()
            .unwrap();
        let report = String::from_utf8_lossy(&output.stdout);
        assert!(
            output.status.success() && report.contains(expected),
            "{report}"
        );
    }
}

#[test]
fn compilation_log_locates_the_failing_source_line() {
    let directory = TestDirectory::new();
    let library = directory.library(
        "acornlib",
        "let present: Bool = true\ntheorem invalid { missing }",
    );
    let output = Command::new(env!("CARGO_BIN_EXE_verify"))
        .env("VENTICORN_LIBRARY", library)
        .output()
        .unwrap();
    let log = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(1), "{log}");
    assert_eq!(
        log.matches("main.ac, line 2: compilation error:").count(),
        1,
        "{log}"
    );
    assert!(log.contains("missing"), "{log}");
}
