// Modified for Venticorn: exercise file and module selection through the verifier.
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

struct Fixture(PathBuf);
impl Fixture {
    fn new(name: &str) -> Self {
        let root =
            std::env::temp_dir().join(format!("venticorn_target_{}_{name}", std::process::id()));
        fs::create_dir_all(root.join("library")).unwrap();
        fs::write(
            root.join("library/base.ac"),
            "type Item: axiom\nlet item: Item = axiom",
        )
        .unwrap();
        fs::write(
            root.join("library/main.ac"),
            "import base\ntheorem identity { base.item = base.item }",
        )
        .unwrap();
        fs::write(
            root.join("library/broken.ac"),
            "theorem impossible { false }",
        )
        .unwrap();
        fs::write(
            root.join("outside.ac"),
            "import base\ntheorem identity { base.item = base.item }",
        )
        .unwrap();
        Self(root)
    }
    fn run(&self, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_verify"))
            .current_dir(&self.0)
            .env("VENTICORN_LIBRARY", self.0.join("library"))
            .args(args)
            .output()
            .unwrap()
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn text(output: &Output) -> String {
    format!(
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}
#[test]
fn file_and_module_targets_verify_only_the_selected_module() {
    let fixture = Fixture::new("success");
    let absolute = fixture.0.join("library/main.ac");
    for args in [
        vec!["main"],
        vec!["--module", "main"],
        vec!["library/../library/main.ac"],
        vec![absolute.to_str().unwrap()],
        vec!["outside.ac"],
    ] {
        let output = fixture.run(&args);
        assert!(
            text(&output).contains("Verification succeeded."),
            "{}",
            text(&output)
        );
        assert!(output.status.success(), "{}", text(&output));
        assert!(text(&output).contains("1/1 OK"), "{}", text(&output));
    }
    let mut project =
        venticorn::project::Project::from_library_root(fixture.0.join("library")).unwrap();
    project
        .add_target_by_path(&fixture.0.join("library/../library/main.ac"))
        .unwrap();
    assert!(project
        .get_env_by_ref(&venticorn::module::ModuleRef::Name("main".to_string()))
        .is_some());
    assert!(project
        .get_env_by_ref(&venticorn::module::ModuleRef::File(absolute))
        .is_none());
}
#[test]
fn invalid_targets_and_failed_proofs_exit_unsuccessfully() {
    let fixture = Fixture::new("failure");
    fs::create_dir(fixture.0.join("directory.ac")).unwrap();
    fs::write(fixture.0.join("invalid.ac"), "theorem unfinished {").unwrap();
    for args in [
        vec!["missing.ac"],
        vec!["directory.ac"],
        vec!["missing"],
        vec!["../escape"],
        vec!["invalid.ac"],
        vec!["library/broken.ac"],
    ] {
        let output = fixture.run(&args);
        assert_eq!(output.status.code(), Some(1), "{}", text(&output));
        assert!(!text(&output).contains("panicked"), "{}", text(&output));
        assert!(
            text(&output).contains("error") || text(&output).contains("could not be verified"),
            "{}",
            text(&output)
        );
    }
    assert_eq!(
        fixture.run(&["main", "--module", "main"]).status.code(),
        Some(2)
    );
}
#[cfg(unix)]
#[test]
fn symlink_targets_keep_the_canonical_library_module_identity() {
    let fixture = Fixture::new("symlink");
    std::os::unix::fs::symlink(fixture.0.join("library/main.ac"), fixture.0.join("link.ac"))
        .unwrap();
    let mut project =
        venticorn::project::Project::from_library_root(fixture.0.join("library")).unwrap();
    project
        .add_target_by_path(&fixture.0.join("link.ac"))
        .unwrap();
    assert!(project
        .get_env_by_ref(&venticorn::module::ModuleRef::Name("main".to_string()))
        .is_some());
    assert!(fixture.run(&["link.ac"]).status.success());
}

#[test]
fn combined_command_separates_verification_and_editor_options() {
    let fixture = Fixture::new("combined");
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&fixture.0)
            .env("VENTICORN_LIBRARY", fixture.0.join("library"))
            .args(args)
            .output()
            .unwrap()
    };
    for args in [
        &["--full", "main"][..],
        &["--module", "main"],
        &["outside.ac"],
    ] {
        let output = run(args);
        assert!(
            output.status.success() && text(&output).contains("1/1 OK"),
            "{}",
            text(&output)
        );
    }
    assert_eq!(run(&["broken"]).status.code(), Some(1));
    assert_eq!(run(&["--workspace-root", "."]).status.code(), Some(2));
    for arg in ["main", "--dataset", "--cache", "--full", "--filtered"] {
        assert_eq!(
            run(&["--extension-root", ".", arg]).status.code(),
            Some(2),
            "{arg}"
        );
    }
}

#[test]
fn standalone_search_selects_a_line_and_reports_bad_targets() {
    let fixture = Fixture::new("search");
    let run = |target: &str, line: &str| {
        Command::new(env!("CARGO_BIN_EXE_search"))
            .current_dir(&fixture.0)
            .env("VENTICORN_LIBRARY", fixture.0.join("library"))
            .args([target, line])
            .output()
            .unwrap()
    };
    for target in ["main", "library/main.ac", "outside.ac"] {
        let result = run(target, "2");
        assert!(
            result.status.success()
                && text(&result).contains("Success!")
                && text(&result).contains("checked refutation:")
                && !text(&result).contains("activating:"),
            "{}",
            text(&result)
        );
    }
    for (target, line) in [
        ("main", "0"),
        ("main", "300"),
        ("missing", "1"),
        ("absent.ac", "2"),
        ("broken", "1"),
    ] {
        let result = run(target, line);
        assert!(
            !result.status.success() && !text(&result).contains("panicked"),
            "{}",
            text(&result)
        );
    }
}

#[test]
fn combined_search_requires_a_target_and_a_positive_line() {
    let fixture = Fixture::new("line");
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&fixture.0)
            .env("VENTICORN_LIBRARY", fixture.0.join("library"))
            .args(args)
            .output()
            .unwrap()
    };
    for args in [
        &["main", "--cache", "--line", "2"][..],
        &["main", "--line", "2"][..],
        &["--module", "main", "--line", "2"],
        &["outside.ac", "--line", "2"],
    ] {
        let result = run(args);
        assert!(
            result.status.success() && text(&result).contains("Success!"),
            "{}",
            text(&result)
        );
    }
    for args in [
        &["--line", "2"][..],
        &["main", "--line", "0"],
        &["main", "--line", "2", "--dataset"],
        &["--extension-root", ".", "--line", "1"],
    ] {
        let result = run(args);
        assert!(
            !result.status.success() && !text(&result).contains("panicked"),
            "{}",
            text(&result)
        );
    }
}

#[test]
fn filtered_line_search_requires_advice_and_reproves_the_goal() {
    let fixture = Fixture::new("filtered_line");
    let file = fixture.0.join("library/main.ac");
    let facts = "let p: Bool = axiom\naxiom premise { p }\n";
    fs::write(&file, format!("{facts}theorem goal {{ p }}")).unwrap();
    let run = || {
        Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&fixture.0)
            .env("VENTICORN_LIBRARY", fixture.0.join("library"))
            .args(["main", "--filtered", "--line", "3"])
            .output()
            .unwrap()
    };
    let cold = run();
    assert!(
        !cold.status.success() && text(&cold).contains("--cache"),
        "{}",
        text(&cold)
    );
    assert!(fixture.run(&["--cache", "main"]).status.success());
    let warm = run();
    assert!(
        warm.status.success() && text(&warm).contains("Success!"),
        "{}",
        text(&warm)
    );
    fs::write(&file, format!("{facts}theorem goal {{ not p }}")).unwrap();
    // A canonical file target must use the same enclosing theorem as its module.
    let file_run = Command::new(env!("CARGO_BIN_EXE_venticorn"))
        .current_dir(&fixture.0)
        .env("VENTICORN_LIBRARY", fixture.0.join("library"))
        .args(["library/main.ac", "--filtered", "--line", "3"])
        .output()
        .unwrap();
    assert!(
        !file_run.status.success()
            && text(&file_run).contains("proving")
            && !text(&file_run).contains("no usable"),
        "{}",
        text(&file_run)
    );
    let changed = run();
    assert!(
        !changed.status.success() && !text(&changed).contains("panicked"),
        "{}",
        text(&changed)
    );
}

#[test]
fn filtered_line_uses_the_enclosing_theorem_before_any_later_facts() {
    let fixture = Fixture::new("nested_line");
    let file = fixture.0.join("library/main.ac");
    let prefix =
        "let p: Bool = axiom\nlet q: Bool = axiom\naxiom premise { p }\ntheorem goal { p } by {\n";
    let write = |claim: &str| {
        fs::write(&file, format!("{prefix} {claim}\n}}\naxiom later {{ q }}")).unwrap()
    };
    let run = || {
        Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&fixture.0)
            .env("VENTICORN_LIBRARY", fixture.0.join("library"))
            .args(["main", "--filtered", "--line", "5"])
            .output()
            .unwrap()
    };
    write("p");
    assert!(fixture.run(&["--cache", "main"]).status.success());
    let warm = run();
    assert!(
        warm.status.success() && text(&warm).contains("Success!"),
        "{}",
        text(&warm)
    );
    write("q");
    let invalid = run();
    assert!(
        !invalid.status.success() && text(&invalid).contains("search exhausted"),
        "{}",
        text(&invalid)
    );
}

#[test]
fn filtered_line_search_retains_the_current_hypothesis() {
    let fixture = Fixture::new("hypothesis");
    let file = fixture.0.join("library/main.ac");
    fs::write(
        &file,
        "theorem goal(a: Bool) { a implies a } by {\n if a {\n  a\n }\n}",
    )
    .unwrap();
    let cached = fixture.run(&["--cache", "main"]);
    assert!(cached.status.success(), "{}", text(&cached));
    let result = Command::new(env!("CARGO_BIN_EXE_venticorn"))
        .current_dir(&fixture.0)
        .env("VENTICORN_LIBRARY", fixture.0.join("library"))
        .args(["main", "--filtered", "--line", "3"])
        .output()
        .unwrap();
    assert!(
        result.status.success() && text(&result).contains("Success!"),
        "{}",
        text(&result)
    );
}

#[test]
fn verifier_reports_both_sources_of_an_ambiguous_import() {
    let fixture = Fixture::new("ambiguous");
    let lib = fixture.0.join("library");
    fs::create_dir(lib.join("foo")).unwrap();
    fs::write(lib.join("main.ac"), "import foo").unwrap();
    fs::write(lib.join("foo/default.ac"), "type Item: axiom").unwrap();
    let single = fixture.run(&["--no-cache", "main"]);
    assert!(single.status.success(), "{}", text(&single));
    fs::write(lib.join("foo.ac"), "type Item: axiom").unwrap();
    let output = fixture.run(&["--no-cache", "main"]);
    let message = text(&output);
    assert!(!output.status.success());
    for part in ["ambiguous", "foo.ac", "foo/default.ac"] {
        assert!(message.contains(part), "{message}");
    }
}

#[test]
fn alternate_entry_point_spelling_cannot_bypass_import_resolution() {
    let fixture = Fixture::new("entry-point");
    let lib = fixture.0.join("library");
    fs::create_dir(lib.join("foo")).unwrap();
    fs::write(
        lib.join("foo/default.ac"),
        "type Item: axiom\nlet x: Item = axiom",
    )
    .unwrap();
    for main in [
        "import foo.default",
        "import foo\nimport foo.default\nlet y: foo.Item = default.x",
    ] {
        fs::write(lib.join("main.ac"), main).unwrap();
        let output = fixture.run(&["--no-cache", "main"]);
        assert!(!output.status.success());
        assert!(
            text(&output).contains("import 'foo' instead of 'foo.default'"),
            "{}",
            text(&output)
        );
    }
    fs::write(lib.join("main.ac"), "import foo\nlet y: foo.Item = foo.x").unwrap();
    let output = fixture.run(&["--no-cache", "main"]);
    assert!(output.status.success(), "{}", text(&output));
}

#[test]
fn both_commands_fail_when_a_cached_library_stops_verifying() {
    for (name, binary) in [
        ("verify", env!("CARGO_BIN_EXE_verify")),
        ("venticorn", env!("CARGO_BIN_EXE_venticorn")),
    ] {
        let fixture = Fixture::new(&format!("cached_{name}"));
        let library = fixture.0.join("library");
        let source = library.join("broken.ac");
        let verify = || {
            Command::new(binary)
                .current_dir(&fixture.0)
                .env("VENTICORN_LIBRARY", &library)
                .arg("--cache")
                .output()
                .unwrap()
        };
        fs::write(&source, "theorem claim { true }").unwrap();
        let good = verify();
        assert!(good.status.success(), "{}", text(&good));
        fs::write(&source, "theorem claim { false }").unwrap();
        let bad = verify();
        assert_eq!(bad.status.code(), Some(1), "{}", text(&bad));
        assert!(!text(&bad).contains("Verification succeeded."));
    }
}

#[test]
fn piped_source_uses_library_imports_and_never_reuses_previous_input() {
    let fixture = Fixture::new("pipe");
    let run = |source: &[u8]| {
        pipe(
            &fixture,
            env!("CARGO_BIN_EXE_verify"),
            &["--cache", "-"],
            source,
        )
    };
    let ok = run(b"import base\ntheorem { base.item = base.item }");
    assert!(
        ok.status.success() && text(&ok).contains("1/1 OK"),
        "{}",
        text(&ok)
    );
    let bad = run(b"theorem { false }");
    assert!(
        !bad.status.success() && text(&bad).contains("<stdin>"),
        "{}",
        text(&bad)
    );
    let invalid = run(&[0xff]);
    assert!(
        !invalid.status.success() && text(&invalid).contains("error reading standard input"),
        "{}",
        text(&invalid)
    );
    assert!(!fixture.0.join("<stdin>").exists());
}

fn pipe(fixture: &Fixture, binary: &str, args: &[&str], source: &[u8]) -> Output {
    use std::io::Write;
    use std::process::Stdio;
    let mut child = Command::new(binary)
        .current_dir(&fixture.0)
        .env("VENTICORN_LIBRARY", fixture.0.join("library"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(source).unwrap();
    child.wait_with_output().unwrap()
}

#[test]
fn append_checks_the_combined_source_without_writing_the_file() {
    let fixture = Fixture::new("append");
    let original = "import base\nlet x: base.Item = base.item\n// no final newline";
    let path = fixture.0.join("my proof.ac");
    fs::write(&path, original).unwrap();
    for binary in [
        env!("CARGO_BIN_EXE_verify"),
        env!("CARGO_BIN_EXE_venticorn"),
    ] {
        let run = |source: &[u8]| {
            pipe(
                &fixture,
                binary,
                &["--cache", "-", "--append-to", "my proof.ac"],
                source,
            )
        };
        let ok = run(b"theorem { x = base.item }");
        assert!(
            ok.status.success() && text(&ok).contains("1/1 OK"),
            "{}",
            text(&ok)
        );
        let bad = run(b"theorem { false }");
        assert!(
            !bad.status.success() && text(&bad).contains("<stdin>"),
            "{}",
            text(&bad)
        );
        assert_eq!(fs::read_to_string(&path).unwrap(), original);
    }
}

#[test]
fn append_reports_invalid_targets_and_unreadable_files() {
    let fixture = Fixture::new("append_errors");
    for args in [
        &["--append-to", "outside.ac"][..],
        &["main", "--append-to", "outside.ac"],
        &["--module", "main", "--append-to", "outside.ac"],
    ] {
        let out = fixture.run(args);
        assert!(
            !out.status.success() && text(&out).contains("--append-to"),
            "{}",
            text(&out)
        );
    }
    fs::write(fixture.0.join("invalid.ac"), [0xff]).unwrap();
    for name in ["missing.ac", "invalid.ac"] {
        let out = fixture.run(&["-", "--append-to", name]);
        assert!(
            !out.status.success()
                && text(&out).contains(name)
                && text(&out).contains("--append-to"),
            "{}",
            text(&out)
        );
    }
    let out = Command::new(env!("CARGO_BIN_EXE_venticorn"))
        .current_dir(&fixture.0)
        .args(["-", "--append-to", "outside.ac", "--line", "1"])
        .output()
        .unwrap();
    assert!(
        !out.status.success() && text(&out).contains("--line"),
        "{}",
        text(&out)
    );
}

#[test]
fn concrete_replay_checks_piped_claims_in_both_commands() {
    let fixture = Fixture::new("concrete");
    for binary in [
        env!("CARGO_BIN_EXE_verify"),
        env!("CARGO_BIN_EXE_venticorn"),
    ] {
        for flag in ["--certs", "--concrete"] {
            let args = [flag, "-"];
            let good = pipe(
                &fixture,
                binary,
                &args,
                b"import base\ntheorem identity { base.item = base.item }",
            );
            assert!(
                good.status.success() && text(&good).contains("1/1 OK"),
                "{}",
                text(&good)
            );
            let bad = pipe(&fixture, binary, &args, b"theorem impossible { false }");
            assert!(
                !bad.status.success() && text(&bad).contains("<stdin>"),
                "{}",
                text(&bad)
            );
            for option in ["--cache", "--filtered", "--nohash", "--dataset"] {
                let output = Command::new(binary)
                    .args([flag, option, "main"])
                    .output()
                    .unwrap();
                assert_eq!(output.status.code(), Some(2), "{}", text(&output));
            }
        }
    }
    let line = Command::new(env!("CARGO_BIN_EXE_venticorn"))
        .args(["--certs", "--line", "1", "main"])
        .output()
        .unwrap();
    assert_eq!(line.status.code(), Some(2));
}

#[test]
fn concrete_truth_closes_without_inventing_a_proof_line() {
    let fixture = Fixture::new("concrete_true");
    fs::write(fixture.0.join("library/truth.ac"), "theorem goal { true }").unwrap();
    let output = fixture.run(&["--concrete", "--module", "truth"]);
    assert!(
        output.status.success() && text(&output).contains("1/1 OK"),
        "{}",
        text(&output)
    );
}

#[test]
fn concrete_verification_bypasses_cached_module_results() {
    let fixture = Fixture::new("concrete_cached");
    fs::write(
        fixture.0.join("library/main.ac"),
        "theorem simple_truth { true }",
    )
    .unwrap();
    let run = |mode| {
        let output = fixture.run(&[mode, "main"]);
        let report = text(&output);
        assert!(
            output.status.success() && report.contains("1/1 OK"),
            "{report}"
        );
        report
    };
    run("--cache");
    assert!(run("--cache").contains("0 searches performed"));
    assert!(run("--certs").contains("1 searches performed"));
    let root = fixture.0.join("library/.venticorn-cache/certificates");
    let path = root.join("main.jsonl");
    let (module, proofs) =
        venticorn::certificate::CertificateSet::load_relative(&root, &path).unwrap();
    assert_eq!(module, venticorn::module::ModuleRef::Name("main".into()));
    assert_eq!(proofs.certs.len(), 1);
    assert_eq!(proofs.certs[0].goal, "simple_truth");
    assert!(proofs.certs[0].has_proof());
    assert!(run("--cache").contains("0 searches performed"));
}

#[test]
fn concrete_replay_resolves_nested_module_and_file_targets() {
    let fixture = Fixture::new("concrete_nested");
    let dir = fixture.0.join("library/foo");
    fs::create_dir(&dir).unwrap();
    fs::write(
        dir.join("bar.ac"),
        "import base\ntheorem goal { base.item = base.item }",
    )
    .unwrap();
    for target in ["foo.bar", "library/foo/bar.ac"] {
        let output = fixture.run(&["--concrete", target]);
        let report = text(&output);
        assert!(
            output.status.success() && report.contains("1/1 OK"),
            "{report}"
        );
    }
}

#[test]
fn nested_certificates_round_trip_by_import_name() {
    let fixture = Fixture::new("nested_jsonl");
    let lib = fixture.0.join("library");
    fs::create_dir(lib.join("foo")).unwrap();
    fs::write(lib.join("foo/bar.ac"), "theorem nested { true }").unwrap();
    let output = fixture.run(&["--certs", "foo.bar"]);
    assert!(output.status.success(), "{}", text(&output));
    let root = lib.join(".venticorn-cache/certificates");
    let inventory = venticorn::manifest::Manifest::load(&root).unwrap();
    assert!(inventory.matches_entry(
        "foo.bar",
        blake3::hash(&fs::read(lib.join("foo/bar.ac")).unwrap())
    ));
    assert!(!inventory.contains("bar"));
    let path = root.join("foo/bar.jsonl");
    use venticorn::certificate::CertificateSet;
    let (module, set) = CertificateSet::load_relative(&root, &path).unwrap();
    assert_eq!(module, venticorn::module::ModuleRef::Name("foo.bar".into()));
    assert_eq!(set.certs.len(), 1);
    assert!(CertificateSet::load_relative(&lib, &path).is_none());
    assert!(CertificateSet::load_relative(&root, &root.join("foo/../foo/bar.jsonl")).is_none());
}

const BASE_CLASSES: &str = "
typeclass F: Foo {
    foo_property: Bool
}
typeclass B: Bar extends Foo {
    bar_property: Bool
}
axiom bar_has_foo_property<B: Bar> {
    B.foo_property
}
typeclass Z: Baz extends Bar {
    baz_property: Bool
}";
const INHERITED_GOAL: &str = "theorem goal<B: Baz> { B.foo_property }";

#[test]
fn imported_inheritance_requires_verified_goals_before_filtering() {
    let fixture = Fixture::new("inherited");
    let lib = fixture.0.join("library");
    fs::write(lib.join("classes.ac"), BASE_CLASSES).unwrap();
    fs::write(
        lib.join("main.ac"),
        format!("from classes import Baz\n{INHERITED_GOAL}"),
    )
    .unwrap();
    for mode in ["--cache", "--filtered"] {
        let output = fixture.run(&[mode, "main"]);
        let report = text(&output);
        assert!(
            output.status.success() && report.contains("1/1 OK"),
            "{mode}: {report}"
        );
        if mode == "--filtered" {
            assert!(report.contains("0 filtered searches fell back"), "{report}");
        }
    }
}

#[test]
fn independent_replay_uses_local_and_imported_class_bounds() {
    let fixture = Fixture::new("concrete_inherited");
    let lib = fixture.0.join("library");
    fs::write(lib.join("classes.ac"), BASE_CLASSES).unwrap();
    for prefix in [BASE_CLASSES, "from classes import Baz"] {
        fs::write(lib.join("main.ac"), format!("{prefix}\n{INHERITED_GOAL}")).unwrap();
        let output = fixture.run(&["--concrete", "main"]);
        assert!(
            output.status.success() && text(&output).contains("1/1 OK"),
            "{}",
            text(&output)
        );
    }
}

#[test]
fn replay_rejects_circular_and_ambiguous_imports_before_search() {
    let fixture = Fixture::new("replay_imports");
    let lib = fixture.0.join("library");
    fs::write(lib.join("main.ac"), "import foo").unwrap();
    fs::write(lib.join("foo.ac"), "import main").unwrap();
    let cycle = fixture.run(&["--concrete", "main"]);
    assert!(
        !cycle.status.success() && text(&cycle).to_lowercase().contains("circular"),
        "{}",
        text(&cycle)
    );
    fs::create_dir(lib.join("foo")).unwrap();
    fs::write(lib.join("foo/default.ac"), "type Item: axiom").unwrap();
    let ambiguous = fixture.run(&["--concrete", "main"]);
    assert!(
        !ambiguous.status.success() && text(&ambiguous).contains("ambiguous"),
        "{}",
        text(&ambiguous)
    );
}

#[test]
fn concrete_replay_sees_local_arguments_in_recursive_definitions() {
    let fixture = Fixture::new("concrete_local");
    fs::write(
        fixture.0.join("library/main.ac"),
        r#"
        inductive Nat {
            0
            suc(Nat)
        }
        attributes Nat {
            define add(self, other: Nat) -> Nat {
                match other {
                    Nat.0 {
                        self
                    }
                    Nat.suc(pred) {
                        self.add(pred).suc
                    }
                }
            }
        }

        numerals Nat

        theorem goal(a: Nat) {
            a + 0 = a
        }
    "#,
    )
    .unwrap();
    let output = fixture.run(&["--concrete", "main"]);
    assert!(
        output.status.success() && text(&output).contains("1/1 OK"),
        "{}",
        text(&output)
    );
}

#[test]
fn nohash_reproves_even_after_a_result_hit() {
    let fixture = Fixture::new("nohash");
    fs::write(
        fixture.0.join("library/main.ac"),
        "theorem trivial { true }",
    )
    .unwrap();
    assert!(fixture.run(&["--cache", "main"]).status.success());
    assert!(text(&fixture.run(&["--cache", "main"])).contains("0 searches performed"));
    let output = fixture.run(&["--nohash", "main"]);
    assert!(
        output.status.success() && text(&output).contains("1 searches performed"),
        "{}",
        text(&output)
    );
}

#[test]
fn fresh_certificate_check_writes_no_cache() {
    let fixture = Fixture::new("cert_no_disk");
    fs::write(
        fixture.0.join("library/main.ac"),
        "theorem trivial { true }",
    )
    .unwrap();
    let output = fixture.run(&["--certs", "--no-cache", "main"]);
    assert!(output.status.success(), "{}", text(&output));
    assert!(!fixture.0.join("library/.venticorn-cache").exists());
}

#[test]
fn a_stale_certificate_cannot_verify_a_false_claim_or_replace_the_good_store() {
    let fixture = Fixture::new("stale_replay");
    let lib = fixture.0.join("library");
    let path = lib.join("main.ac");
    let verify = || fixture.run(&["--certs", "main"]);
    fs::write(&path, "theorem unchanged_name { true }").unwrap();
    let first = verify();
    assert!(first.status.success(), "{}", text(&first));
    let saved = lib.join(".venticorn-cache/certificates/main.jsonl");
    let inventory = saved.with_file_name("manifest.json");
    let original = fs::read(&inventory).unwrap();
    let before = fs::read(&saved).unwrap();
    fs::write(&path, "theorem unchanged_name { false }").unwrap();
    let failed = verify();
    let report = text(&failed);
    assert_eq!(failed.status.code(), Some(1), "{report}");
    assert!(
        report.contains("1 searches performed") && report.contains("0/1 OK"),
        "{report}"
    );
    assert_eq!(fs::read(saved).unwrap(), before);
    assert_eq!(fs::read(inventory).unwrap(), original);
}

#[test]
fn a_second_certificate_build_checks_the_proof_without_searching() {
    use venticorn::{persistent_cache::CachePolicy, project::Project};
    let fixture = Fixture::new("replay_stats");
    let lib = fixture.0.join("library");
    let mut project = Project::from_library_root(lib.clone()).unwrap();
    project.use_certs = true;
    project.set_cache_policy(CachePolicy::ReadWrite);
    assert!(project.add_target_by_name("main"));
    let file = lib.join(".venticorn-cache/certificates/main.jsonl");
    let mut first = None;
    for pass in 0..2 {
        let mut ranges = Vec::new();
        let metrics = {
            let mut builder = project.builder(|event| {
                if let Some(range) = event.verified {
                    ranges.push(range);
                }
            });
            project.build(&mut builder);
            assert!(builder.status.is_good());
            assert!(builder.certificates().is_some());
            builder.metrics
        };
        let content = fs::read_to_string(&file).unwrap();
        assert_eq!(content.lines().count(), 1);
        assert_eq!(first.get_or_insert_with(|| content.clone()), &content);
        assert_eq!(ranges.len(), 1);
        if pass == 1 {
            assert_eq!(metrics.search_time, 0.0);
        }
        assert_eq!((metrics.goals_done, metrics.goals_total), (1, 1));
        assert_eq!(metrics.unused_certs, 0);
        assert_eq!((metrics.cached_certs, metrics.num_cached), (pass, pass));
        assert_eq!(
            (metrics.searches_total, metrics.num_success),
            (1 - pass, 1 - pass)
        );
    }
}

#[test]
fn replay_skips_invalid_duplicates_and_drops_only_unused_records() {
    use venticorn::{
        certificate::{Certificate, CertificateStore},
        persistent_cache::CachePolicy,
        project::Project,
    };
    let fixture = Fixture::new("replay_duplicates");
    let lib = fixture.0.join("library");
    let file = lib.join(".venticorn-cache/certificates/main.jsonl");
    let mut project = Project::from_library_root(lib).unwrap();
    project.use_certs = true;
    project.set_cache_policy(CachePolicy::ReadWrite);
    assert!(project.add_target_by_name("main"));
    assert!(project.sync_build_report().status.is_good());
    let original = CertificateStore::load(&file).unwrap();
    let good = original.certs[0].clone();
    CertificateStore {
        certs: vec![
            Certificate::placeholder(good.goal.clone()),
            Certificate::new(good.goal.clone(), Some(vec!["???".into()])),
            good.clone(),
            good,
            Certificate::placeholder("gone".into()),
        ],
    }
    .save(&file)
    .unwrap();
    let mut builder = project.builder(|_| {});
    project.build(&mut builder);
    assert!(builder.status.is_good());
    assert_eq!(
        (
            builder.cached_certs,
            builder.unused_certs,
            builder.searches_total
        ),
        (1, 4, 0)
    );
    assert_eq!(CertificateStore::load(&file).unwrap(), original);
}

#[test]
fn verify_requires_saved_proofs_and_never_populates_a_cache() {
    let fixture = Fixture::new("verify_saved");
    let lib = fixture.0.join("library");
    assert!(fixture.run(&["--cache", "main"]).status.success());
    let run = || fixture.run(&["--verify", "main"]);
    let miss = run();
    assert_eq!(miss.status.code(), Some(1), "{}", text(&miss));
    assert!(text(&miss).contains("certificate"));
    let file = lib.join(".venticorn-cache/certificates/main.jsonl");
    assert!(!file.exists());
    let cold = fixture.run(&["--certs", "main"]);
    assert!(cold.status.success(), "{}", text(&cold));
    let before = fs::read(&file).unwrap();
    for args in [
        &["--reverify", "main"][..],
        &["--verify", "main"],
        &["--verify", "--certs", "main"],
    ] {
        let out = fixture.run(args);
        let report = text(&out);
        assert!(
            out.status.success()
                && report.contains("1 cached certificates")
                && report.contains("0 searches performed"),
            "{report}"
        );
    }
    fs::write(lib.join("main.ac"), "theorem identity { false }").unwrap();
    let stale = run();
    assert_eq!(stale.status.code(), Some(1), "{}", text(&stale));
    assert!(text(&stale).contains("certificate"));
    assert_eq!(fs::read(file).unwrap(), before);
}

#[test]
fn verify_reports_a_bad_occurrence_instead_of_substituting_a_later_proof() {
    let fixture = Fixture::new("strict_duplicate");
    let file = fixture
        .0
        .join("library/.venticorn-cache/certificates/main.jsonl");
    assert!(fixture.run(&["--certs", "main"]).status.success());
    let original = fs::read_to_string(&file).unwrap();
    let corrupted = format!("{}\n{original}", r#"{"goal":"identity","proof":null}"#);
    fs::write(&file, &corrupted).unwrap();
    let out = fixture.run(&["--verify", "main"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(
        text(&out).contains("certificate has no proof"),
        "{}",
        text(&out)
    );
    assert_eq!(fs::read_to_string(&file).unwrap(), corrupted);
    let repaired = fixture.run(&["--certs", "main"]);
    assert!(
        repaired.status.success() && text(&repaired).contains("0 searches performed"),
        "{}",
        text(&repaired)
    );
    assert_eq!(fs::read_to_string(&file).unwrap(), original);
}

#[test]
fn replay_reconstructs_imports_after_a_dependency_changes() {
    let fixture = Fixture::new("replay_import");
    let root = fixture.0.join("library");
    let base = root.join("base.ac");
    fs::write(&base, "let flag: Bool = axiom\naxiom enabled { flag }").unwrap();
    fs::write(
        root.join("main.ac"),
        "import base\ntheorem enabled { base.flag }",
    )
    .unwrap();
    let cold = fixture.run(&["--certs", "main"]);
    assert!(cold.status.success(), "{}", text(&cold));
    let path = root.join(".venticorn-cache/certificates/main.jsonl");
    let original = fs::read(&path).unwrap();
    fs::write(base, "let flag: Bool = axiom").unwrap();
    let stale = fixture.run(&["--verify", "main"]);
    assert_eq!(stale.status.code(), Some(1), "{}", text(&stale));
    let report = text(&stale);
    assert!(
        report.contains("saved certificate failed to verify")
            && report.contains("no contradiction"),
        "{report}"
    );
    assert_eq!(fs::read(path).unwrap(), original);
    use venticorn::project::{Project, ProjectConfig};
    fs::rename(&root, fixture.0.join("venticorn-library")).unwrap();
    let mut project = Project::local_with_config(
        &fixture.0,
        ProjectConfig {
            use_certs: true,
            verify: true,
            check_hashes: false,
            ..ProjectConfig::default()
        },
    )
    .unwrap();
    project.try_add_target_by_name("main").unwrap();
    let mut builder = project.builder(|_| {});
    project.build(&mut builder);
    assert!(builder.status.is_error());
    assert_eq!(builder.searches_total, 0);
}

#[test]
fn line_verification_counts_only_the_selected_goal() {
    use venticorn::verifier::{Verifier, VerifierMode};
    let fixture = Fixture::new("selected_goal");
    fs::write(
        fixture.0.join("library/main.ac"),
        "theorem first { true }\ntheorem later { false }",
    )
    .unwrap();
    fs::rename(
        fixture.0.join("library"),
        fixture.0.join("venticorn-library"),
    )
    .unwrap();
    let run = |target: Option<&str>, line| {
        Verifier::new(VerifierMode::Full, target.map(String::from), false)
            .with_line(line)
            .verify_with_events(&fixture.0)
    };
    let result = run(Some("main"), 1).unwrap();
    assert_eq!(
        (
            result.num_verified(),
            result.metrics.goals_total,
            result.metrics.searches_total
        ),
        (1, 1, 1)
    );
    for line in [0, 2, 99] {
        assert!(run(Some("main"), line).is_err());
    }
    assert!(run(None, 1).is_err());
    assert!(run(Some("-"), 1).is_err());
}

#[test]
fn selected_replay_checks_the_saved_proof_without_writing_or_searching() {
    let fixture = Fixture::new("line_read_only");
    let library = fixture.0.join("library");
    let run = || {
        Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&fixture.0)
            .env("VENTICORN_LIBRARY", &library)
            .args(["--verify", "main", "--line", "2"])
            .output()
            .unwrap()
    };
    assert_eq!(run().status.code(), Some(1));
    assert!(fixture.run(&["--certs", "main"]).status.success());
    let path = library.join(".venticorn-cache/certificates/main.jsonl");
    let saved = fs::read(&path).unwrap();
    fs::write(
        library.join("main.ac"),
        "import base\ntheorem identity { base.item = base.item }\ntheorem later { false }",
    )
    .unwrap();
    let out = run();
    let report = text(&out);
    assert!(
        out.status.success()
            && report.contains("0 searches performed")
            && report.contains("checked refutation:"),
        "{report}"
    );
    let named = Command::new(env!("CARGO_BIN_EXE_venticorn"))
        .current_dir(&fixture.0)
        .args(["reverify", "--lib", "library", "main", "--line", "2"])
        .output()
        .unwrap();
    assert!(
        named.status.success() && text(&named).contains("0 searches performed"),
        "{named:?}"
    );
    assert_eq!(fs::read(path).unwrap(), saved);
}

#[test]
fn reverify_on_a_writable_project_never_repairs_a_missing_certificate() {
    use venticorn::{persistent_cache::CachePolicy, project::Project};
    let fixture = Fixture::new("builder_reverify");
    let lib = fixture.0.join("library");
    let mut project = Project::from_library_root(lib.clone()).unwrap();
    project.use_certs = true;
    project.set_cache_policy(CachePolicy::ReadWrite);
    assert!(project.add_target_by_name("main"));
    let file = lib.join(".venticorn-cache/certificates/main.jsonl");
    let mut strict = project.builder(|_| {});
    strict.reverify = true;
    strict.build(&project);
    assert!(!strict.status.is_good());
    assert_eq!(strict.searches_total, 0);
    assert!(!file.exists());
    assert!(project.sync_build_report().status.is_good());
    let mut doubled = fs::read_to_string(&file).unwrap();
    doubled = doubled.repeat(2);
    fs::write(&file, &doubled).unwrap();
    let mut strict = project.builder(|_| {});
    strict.reverify = true;
    strict.build(&project);
    assert!(strict.status.is_good());
    assert_eq!((strict.cached_certs, strict.searches_total), (1, 0));
    assert_eq!(fs::read_to_string(file).unwrap(), doubled);
}

#[test]
fn strict_verifier_replays_after_generation_and_a_warm_read() {
    use venticorn::{persistent_cache::CachePolicy, project::ProjectConfig, verifier::Verifier};
    let fixture = Fixture::new("three_pass");
    let start = fixture.0.join("venticorn-library");
    fs::rename(fixture.0.join("library"), &start).unwrap();
    let run = |verify| {
        Verifier::with_config(
            ProjectConfig {
                use_certs: true,
                verify,
                check_hashes: false,
                cache_policy: if verify {
                    CachePolicy::ReadOnly
                } else {
                    CachePolicy::ReadWrite
                },
            },
            Some("main".into()),
            false,
        )
        .verify_with_events(&start)
        .unwrap()
    };
    let cold = run(false);
    assert_eq!(
        (cold.metrics.searches_total, cold.metrics.cached_certs),
        (1, 0)
    );
    let file = start.join(".venticorn-cache/certificates/main.jsonl");
    let before = fs::read(&file).unwrap();
    for output in [run(false), run(true)] {
        assert!(output.status.is_good());
        assert_eq!(
            (output.metrics.goals_total, output.metrics.goals_done),
            (1, 1)
        );
        assert_eq!(
            (output.metrics.searches_total, output.metrics.cached_certs),
            (0, 1)
        );
    }
    assert_eq!(fs::read(file).unwrap(), before);
}

#[test]
fn partial_builds_keep_other_manifest_entries_and_replay_never_repairs_metadata() {
    let fixture = Fixture::new("manifest_selection");
    let lib = fixture.0.join("library");
    fs::write(lib.join("other.ac"), "theorem fine { true }").unwrap();
    let root = lib.join(".venticorn-cache/certificates");
    for name in ["main", "other"] {
        let result = fixture.run(&["--certs", name]);
        assert!(result.status.success(), "{}", text(&result));
    }
    let manifest = venticorn::manifest::Manifest::load(&root).unwrap();
    for name in ["main", "other"] {
        assert!(manifest.matches_entry(
            name,
            blake3::hash(&fs::read(lib.join(format!("{name}.ac"))).unwrap())
        ));
    }
    let path = root.join("manifest.json");
    fs::write(&path, "not a manifest").unwrap();
    let strict = fixture.run(&["--reverify", "main"]);
    assert!(strict.status.success(), "{}", text(&strict));
    assert_eq!(fs::read(&path).unwrap(), b"not a manifest");
    assert!(fixture.run(&["--certs", "other"]).status.success());
    assert!(venticorn::manifest::Manifest::load(&root)
        .unwrap()
        .contains("other"));
}

#[test]
fn matching_source_digests_never_certify_a_missing_proof() {
    use venticorn::persistent_cache::CachePolicy;
    use venticorn::project::Project;
    let fixture = Fixture::new("exact_certificate");
    let lib = fixture.0.join("library");
    fs::write(
        lib.join("main.ac"),
        "theorem first { true }\ntheorem second { true }",
    )
    .unwrap();
    let run = || {
        let mut p = Project::from_library_root(lib.clone()).unwrap();
        p.use_certs = true;
        p.check_hashes = true;
        p.set_cache_policy(CachePolicy::ReadWrite);
        assert!(p.add_target_by_name("main"));
        let mut b = p.builder(|_| {});
        p.build(&mut b);
        assert!(b.status.is_good());
        assert_eq!(b.goals_done, 2);
        b.metrics
    };
    assert_eq!(run().searches_total, 2);
    let exact = run();
    assert_eq!(exact.cached_certs, 2);
    assert_eq!(exact.certs_created, 0);
    assert_eq!((exact.modules_cached, exact.modules_total), (1, 1));
    let path = lib.join(".venticorn-cache/certificates/main.jsonl");
    let mut store = venticorn::certificate::CertificateStore::load(&path).unwrap();
    store.certs[1].proof = None;
    store.save(&path).unwrap();
    let repaired = run();
    assert_eq!(repaired.modules_cached, 0);
    assert_eq!(repaired.certs_created, 1);
    assert_eq!((repaired.cached_certs, repaired.searches_total), (1, 1));
    assert_eq!(run().cached_certs, 2);
}

#[test]
fn adding_an_importer_reuses_only_the_matching_certificate_module() {
    use venticorn::{persistent_cache::CachePolicy, project::Project};
    let fixture = Fixture::new("reuse_dependency");
    let lib = fixture.0.join("library");
    fs::write(
        lib.join("base.ac"),
        "let item: Bool = axiom\ntheorem original { item = item }",
    )
    .unwrap();
    let run = |include_main| {
        let mut p = Project::from_library_root(lib.clone()).unwrap();
        p.use_certs = true;
        p.set_cache_policy(CachePolicy::ReadWrite);
        assert!(p.add_target_by_name("base"));
        if include_main {
            assert!(p.add_target_by_name("main"));
        }
        let mut b = p.builder(|_| {});
        p.build(&mut b);
        assert!(b.status.is_good());
        b.metrics
    };
    let initial = run(false);
    assert_eq!(
        (
            initial.modules_total,
            initial.modules_cached,
            initial.certs_created
        ),
        (1, 0, 1)
    );
    let path = lib.join(".venticorn-cache/certificates/base.jsonl");
    let original = fs::File::open(&path).unwrap();
    let both = run(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        assert_eq!(
            original.metadata().unwrap().ino(),
            fs::metadata(&path).unwrap().ino()
        );
    }
    assert_eq!(
        original.metadata().unwrap().modified().unwrap(),
        fs::metadata(&path).unwrap().modified().unwrap()
    );
    assert_eq!(
        (both.modules_total, both.modules_cached, both.certs_created),
        (2, 1, 1)
    );
    assert_eq!(run(true).modules_cached, 2);
    fs::write(
        lib.join("base.ac"),
        "let item: Bool = axiom\ntheorem renamed { item = item }",
    )
    .unwrap();
    let changed = run(true);
    assert_eq!(
        (
            changed.modules_cached,
            changed.cached_certs,
            changed.certs_created
        ),
        (0, 1, 1)
    );
}

#[test]
fn ordinary_runs_create_then_check_proofs_and_reject_changed_goals() {
    let fx = Fixture::new("default_proofs");
    let cold = fx.run(&["main"]);
    assert!(
        cold.status.success() && text(&cold).contains("1 searches performed"),
        "{}",
        text(&cold)
    );
    let saved =
        fx.0.join("library/.venticorn-cache/certificates/main.jsonl");
    let original = fs::read(&saved).unwrap();
    let warm = fx.run(&["main"]);
    assert!(
        warm.status.success()
            && text(&warm).contains("1 cached certificates")
            && text(&warm).contains("0 searches performed"),
        "{}",
        text(&warm)
    );
    fs::write(fx.0.join("library/main.ac"), "theorem identity { false }").unwrap();
    let failed = fx.run(&["main"]);
    assert!(
        !failed.status.success() && text(&failed).contains("0/1 OK"),
        "{}",
        text(&failed)
    );
    assert_eq!(fs::read(saved).unwrap(), original);
}

#[test]
fn certificate_runs_leave_the_result_cache_alone() {
    let fx = Fixture::new("only_proofs");
    let cache = fx.0.join("library/.venticorn-cache");
    for flags in [&["main"][..], &["--certs", "main"], &["--reverify", "main"]] {
        let output = fx.run(flags);
        assert!(output.status.success(), "{}", text(&output));
        let entries = fs::read_dir(&cache)
            .unwrap()
            .map(|e| e.unwrap().path())
            .collect::<Vec<_>>();
        assert_eq!(entries, [cache.join("certificates")]);
    }
}

#[test]
fn standalone_files_round_trip_without_overwriting_neighbors() {
    let fx = Fixture::new("standalone_proofs");
    let neighbor = fx.0.join("outside.jsonl");
    fs::write(&neighbor, "keep").unwrap();
    let other = fx.0.join("second");
    fs::create_dir(&other).unwrap();
    fs::copy(fx.0.join("outside.ac"), other.join("outside.ac")).unwrap();
    assert!(fx.run(&["outside.ac"]).status.success());
    let check = fx.run(&["--reverify", "outside.ac"]);
    assert!(
        check.status.success() && text(&check).contains("0 searches performed"),
        "{}",
        text(&check)
    );
    assert!(!fx
        .run(&["--reverify", "second/outside.ac"])
        .status
        .success());
    fs::write(fx.0.join("outside.ac"), "theorem identity { false }").unwrap();
    assert!(!fx.run(&["--reverify", "outside.ac"]).status.success());
    assert_eq!(fs::read_to_string(neighbor).unwrap(), "keep");
}

#[test]
fn verification_lists_at_most_five_targets() {
    let fx = Fixture::new("summary");
    let root = fx.0.join("library");
    fs::write(root.join("broken.ac"), "theorem fixed { true }").unwrap();
    for name in ["two", "one"] {
        fs::write(root.join(format!("{name}.ac")), "theorem fine { true }").unwrap();
    }
    let small = fx.run(&[]);
    assert!(
        small.status.success()
            && text(&small).contains("verifying modules: base, broken, main, one, two"),
        "{}",
        text(&small)
    );
    fs::write(root.join("six.ac"), "theorem fine { true }").unwrap();
    let big = fx.run(&[]);
    assert!(
        big.status.success()
            && text(&big).contains("verifying 6 modules...")
            && !text(&big).contains("verifying modules:"),
        "{}",
        text(&big)
    );
}

#[test]
fn partial_certificate_build_keeps_unrelated_sources_and_proofs() {
    let fx = Fixture::new("partial_inventory");
    let lib = fx.0.join("library");
    let cache = lib.join(".venticorn-cache/certificates");
    fs::write(lib.join("other.ac"), "theorem unrelated { true }").unwrap();
    assert!(fx.run(&["other"]).status.success());
    let proof = cache.join("other.jsonl");
    let original = fs::read(&proof).unwrap();
    let modified = fs::metadata(&proof).unwrap().modified().unwrap();
    assert!(fx.run(&["main"]).status.success());
    let manifest = venticorn::manifest::Manifest::load(&cache).unwrap();
    for name in ["main", "other"] {
        let bytes = fs::read(lib.join(format!("{name}.ac"))).unwrap();
        assert!(manifest.matches_entry(name, blake3::hash(&bytes)));
        assert!(fx.run(&["--reverify", name]).status.success());
    }
    assert_eq!(fs::read(&proof).unwrap(), original);
    assert_eq!(fs::metadata(proof).unwrap().modified().unwrap(), modified);
}

#[test]
fn a_warning_cannot_publish_a_new_digest_or_replace_a_proof() {
    let fx = Fixture::new("warning_inventory");
    let lib = fx.0.join("library");
    let cache = lib.join(".venticorn-cache/certificates");
    assert!(fx.run(&["main"]).status.success());
    let snapshot =
        || ["manifest.json", "main.jsonl"].map(|file| fs::read(cache.join(file)).unwrap());
    let saved = snapshot();
    fs::write(
        lib.join("main.ac"),
        "theorem first { true }\ntheorem broken { false }",
    )
    .unwrap();
    let output = fx.run(&["main"]);
    assert!(
        !output.status.success() && text(&output).contains("1/2 OK"),
        "{}",
        text(&output)
    );
    assert_eq!(snapshot(), saved);
    assert!(!fx.run(&["--reverify", "main"]).status.success());
    assert_eq!(snapshot(), saved);
}

#[test]
fn reverting_a_failed_edit_restores_every_saved_occurrence() {
    let fx = Fixture::new("certificate_undo");
    let lib = fx.0.join("library");
    let path = lib.join("main.ac");
    let cache = lib.join(".venticorn-cache/certificates");
    let original = "theorem first { true }\ntheorem second { true }\ntheorem third { true }";
    fs::write(&path, original).unwrap();
    assert!(fx.run(&["main"]).status.success());
    let file = cache.join("main.jsonl");
    let saved = fs::read(&file).unwrap();
    assert_eq!(String::from_utf8_lossy(&saved).lines().count(), 3);
    fs::write(
        &path,
        "theorem first { true }\ntheorem replacement { false }",
    )
    .unwrap();
    let failed = fx.run(&["main"]);
    assert!(
        !failed.status.success() && text(&failed).contains("1/2 OK"),
        "{}",
        text(&failed)
    );
    assert_eq!(fs::read(&file).unwrap(), saved);
    fs::write(&path, original).unwrap();
    let restored = fx.run(&["--reverify", "main"]);
    let log = text(&restored);
    assert!(
        restored.status.success()
            && log.contains("3 cached certificates")
            && log.lines().any(|s| s == "0 searches performed"),
        "{log}"
    );
    assert_eq!(fs::read(&file).unwrap(), saved);
}

#[test]
fn explicit_library_overrides_discovery_without_changing_relative_targets() {
    let fixture = Fixture::new("explicit_root");
    fs::create_dir(fixture.0.join("selected")).unwrap();
    fs::write(
        fixture.0.join("selected/example.ac"),
        "theorem valid { true }",
    )
    .unwrap();
    for target in ["example", "selected/example.ac"] {
        let result = fixture.run(&["--lib", "selected", "--no-cache", target]);
        assert!(result.status.success(), "{}", text(&result));
    }
    assert!(!fixture.run(&["--lib", "missing", "main"]).status.success());
    assert!(!fixture
        .run(&["--lib", "outside.ac", "main"])
        .status
        .success());
}

#[test]
fn training_sink_cannot_fall_back_to_search_or_ignore_output_errors() {
    use venticorn::{persistent_cache::CachePolicy, project::Project};
    let fixture = Fixture::new("training_sink");
    let mut project = Project::from_library_root(fixture.0.join("library")).unwrap();
    project.use_certs = true;
    project.set_cache_policy(CachePolicy::ReadWrite);
    assert!(project.add_target_by_name("main"));
    let mut out = Vec::new();
    {
        let mut builder = project.builder(|_| {});
        builder.set_training_output(&mut out);
        builder.build(&project);
        assert!(!builder.status.is_good());
        assert_eq!(builder.searches_total, 0);
    }
    assert!(out.is_empty());
    assert!(project.sync_build_report().status.is_good());
    let mut tiny = [0u8; 1];
    let mut builder = project.builder(|_| {});
    builder.set_training_output(&mut tiny[..]);
    builder.build(&project);
    assert!(!builder.status.is_good());
    assert_eq!(builder.searches_total, 0);
}

#[test]
fn training_export_checks_each_proof_without_replacing_user_files() {
    let fixture = Fixture::new("training_directory");
    let export = |dir: &str| fixture.run(&["--generate-training", dir, "main"]);
    let output = fixture.0.join("records");
    fs::create_dir(&output).unwrap();
    fs::write(output.join("notes.txt"), "keep").unwrap();
    let first = output.join("proof_00000.txt");
    assert!(!export("records").status.success());
    assert!(!first.exists());
    assert!(fixture.run(&["--certs", "main"]).status.success());
    let cache = fixture
        .0
        .join("library/.venticorn-cache/certificates/main.jsonl");
    let before = fs::read(&cache).unwrap();
    let result = export("records");
    assert!(result.status.success(), "{}", text(&result));
    assert!(text(&result).contains("0 searches performed"));
    let record = fs::read_to_string(&first).unwrap();
    assert!(record.starts_with("@G\ntheorem identity"));
    assert!(record.contains("\n@C\n") && record.contains("\n@P\n"));
    assert!(!export("records").status.success());
    assert_eq!(fs::read_to_string(&first).unwrap(), record);
    assert_eq!(
        fs::read_to_string(output.join("notes.txt")).unwrap(),
        "keep"
    );
    fs::write(
        fixture.0.join("library/main.ac"),
        "theorem identity { false }",
    )
    .unwrap();
    assert!(!export("stale").status.success());
    assert!(!fixture.0.join("stale/proof_00000.txt").exists());
    assert_eq!(fs::read(cache).unwrap(), before);
}

#[test]
fn named_commands_share_the_verifier_and_library_selection() {
    let fixture = Fixture::new("commands");
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&fixture.0)
            .env_remove("VENTICORN_LIBRARY")
            .args(args)
            .output()
            .unwrap()
    };
    for args in [
        &["--lib", "library", "verify", "main", "--no-cache"][..],
        &["verify", "--lib", "library", "--no-cache", "main"],
        &["verify", "--lib", "library", "main", "--line", "2"],
        &["serve", "--help"],
        &["docs", "--help"],
        &["training", "--help"],
        &["reverify", "--help"],
    ] {
        let output = run(args);
        assert!(output.status.success(), "{args:?} {output:?}");
    }
    assert!(!run(&["--lib", "library", "reverify"]).status.success());
    assert!(!run(&["reverify", "--no-cache"]).status.success());
    assert!(!run(&["training"]).status.success());
}

#[test]
fn empty_modules_complete_certificate_builds_and_replay() {
    let fixture = Fixture::new("empty_proofs");
    let library = fixture.0.join("library");
    fs::write(library.join("empty.ac"), "").unwrap();
    let run = fixture.run(&["--certs", "empty"]);
    assert!(run.status.success(), "{run:?}");
    let empty = library.join(".venticorn-cache/certificates/empty.jsonl");
    assert_eq!(fs::read(&empty).unwrap(), b"");
    let replay = fixture.run(&["--reverify", "empty"]);
    assert!(replay.status.success(), "{replay:?}");
    assert_eq!(fs::read(&empty).unwrap(), b"");
}

#[test]
fn unfinished_builds_cannot_replace_the_last_complete_library() {
    let fx = Fixture::new("unfinished_sources");
    fs::write(fx.0.join("library/broken.ac"), "theorem fixed { true }").unwrap();
    let lib = fx.0.join("library");
    let cache = lib.join(".venticorn-cache/certificates");
    fs::write(lib.join("main.ac"), "theorem old { true }").unwrap();
    fs::write(lib.join("other.ac"), "theorem fine { true }").unwrap();
    assert!(fx.run(&["--certs"]).status.success());
    let snapshot =
        || ["manifest.json", "main.jsonl", "other.jsonl"].map(|f| fs::read(cache.join(f)).unwrap());
    let good = snapshot();
    fs::write(lib.join("main.ac"), "theorem renamed { true }").unwrap();
    fs::write(
        lib.join("other.ac"),
        "theorem fine { true }\ntheorem broken { false }",
    )
    .unwrap();
    assert!(!fx.run(&["--certs"]).status.success());
    assert_eq!(good, snapshot());
    assert!(!fx.run(&["--reverify", "main"]).status.success());
    assert!(fs::read_to_string(cache.join(".partial/main.jsonl"))
        .unwrap()
        .contains("renamed"));
    fs::write(lib.join("other.ac"), "theorem fine { true }").unwrap();
    assert!(fx.run(&["--certs"]).status.success());
    assert!(fx.run(&["--reverify"]).status.success());
    assert!(!cache.join(".partial/main.jsonl").exists());
    assert_eq!(
        fs::read_to_string(cache.join("main.jsonl"))
            .unwrap()
            .lines()
            .count(),
        1
    );
}

#[test]
fn select_reads_checked_proofs_by_module_and_file_without_searching() {
    let fx = Fixture::new("select");
    let select = |target: &str, line: &str| {
        Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&fx.0)
            .env("VENTICORN_LIBRARY", fx.0.join("library"))
            .args(["select", target, line])
            .output()
            .unwrap()
    };
    let before = select("main", "2");
    assert!(before.status.success(), "{}", text(&before));
    assert!(text(&before).contains("No checked proof available."));
    assert!(!fx.0.join("library/.venticorn-cache").exists());
    assert!(fx.run(&["--certs", "main"]).status.success());
    for target in ["main", "library/main.ac"] {
        let output = select(target, "2");
        assert!(output.status.success(), "{}", text(&output));
        let report = text(&output);
        assert!(
            report.contains("identity")
                && !report.contains("No checked")
                && !report.contains("searches performed"),
            "{report}"
        );
    }
    for (target, line) in [("main", "0"), ("missing", "1"), ("main", "99")] {
        assert!(!select(target, line).status.success());
    }
}

#[test]
fn strict_verification_checks_sources_before_reusing_cached_proofs() {
    let fixture = Fixture::new("strict_policy");
    let lib = fixture.0.join("library");
    fs::write(lib.join("honest.ac"), "// axiom\ntheorem fine { true }").unwrap();
    fs::write(lib.join("assumed.ac"), "axiom assumed { true }").unwrap();
    fs::write(
        lib.join("consumer.ac"),
        "import assumed\ntheorem fine { true }",
    )
    .unwrap();
    assert!(fixture.run(&["--strict", "honest"]).status.success());
    assert!(fixture.run(&["--cache", "consumer"]).status.success());
    for module in ["assumed", "consumer"] {
        let result = fixture.run(&["--strict", "--cache", module]);
        assert!(!result.status.success(), "{}", text(&result));
        assert!(
            text(&result).contains("axiom keyword is not allowed"),
            "{}",
            text(&result)
        );
    }
}

#[test]
fn a_targeted_rebuild_preserves_the_rest_of_a_full_inventory() {
    let fixture = Fixture::new("full_then_selected");
    let lib = fixture.0.join("library");
    fs::write(lib.join("broken.ac"), "theorem fine { true }").unwrap();
    let root = lib.join(".venticorn-cache/certificates");
    let build = fixture.run(&["--certs"]);
    assert!(build.status.success(), "{}", text(&build));
    let original = fs::read(root.join("broken.jsonl")).unwrap();
    fs::write(lib.join("main.ac"), "theorem changed { true }").unwrap();
    let result = fixture.run(&["--certs", "main"]);
    assert!(result.status.success(), "{}", text(&result));
    let inventory = venticorn::manifest::Manifest::load(&root).unwrap();
    for name in ["broken", "main"] {
        assert!(inventory.matches_entry(
            name,
            blake3::hash(&fs::read(lib.join(format!("{name}.ac"))).unwrap())
        ));
    }
    assert_eq!(original, fs::read(root.join("broken.jsonl")).unwrap());
    assert!(fixture.run(&["--reverify", "broken"]).status.success());
}

#[test]
fn a_complete_build_retires_deleted_modules_from_the_inventory() {
    let fixture = Fixture::new("retire_deleted");
    let lib = fixture.0.join("library");
    fs::write(lib.join("broken.ac"), "theorem fine { true }").unwrap();
    let root = lib.join(".venticorn-cache/certificates");
    let inventory = || venticorn::manifest::Manifest::load(&root).unwrap();
    assert!(fixture.run(&["--certs"]).status.success());
    assert!(inventory().contains("broken"));
    fs::remove_file(lib.join("broken.ac")).unwrap();
    assert!(fixture.run(&["--certs", "main"]).status.success());
    assert!(inventory().contains("broken"));
    assert!(fixture.run(&["--certs"]).status.success());
    assert!(!inventory().contains("broken"));
    assert!(inventory().contains("main"));
}

#[test]
fn strict_verification_accepts_generated_inductive_rules() {
    let fixture = Fixture::new("strict_inductive");
    fs::write(
        fixture.0.join("library/natural.ac"),
        "inductive Nat {\n    zero\n    suc(Nat)\n}\ntheorem reflexive(x: Nat) { x = x }",
    )
    .unwrap();
    let result = fixture.run(&["--strict", "natural"]);
    assert!(result.status.success(), "{}", text(&result));
}

#[test]
fn strict_verification_covers_type_and_value_declarations() {
    let fixture = Fixture::new("strict_declarations");
    for declaration in [
        "type Item: axiom",
        "let enabled: Bool = axiom",
        "attributes Bool {\n    let extra: Bool = axiom\n}",
    ] {
        fs::write(fixture.0.join("library/decl.ac"), declaration).unwrap();
        let result = fixture.run(&["--strict", "decl"]);
        assert!(!result.status.success());
        assert!(
            text(&result).contains("axiom keyword is not allowed"),
            "{}",
            text(&result)
        );
    }
}

#[test]
fn cleaning_visits_every_saved_proof_and_rejects_strict_mode() {
    use venticorn::{persistent_cache::CachePolicy, project::Project};
    let fixture = Fixture::new("clean_certs");
    let lib = fixture.0.join("library");
    let file = lib.join(".venticorn-cache/certificates/main.jsonl");
    let build = |strict| {
        let mut project = Project::from_library_root(lib.clone()).unwrap();
        project.use_certs = true;
        project.set_cache_policy(CachePolicy::ReadWrite);
        assert!(project.add_target_by_name("main"));
        let mut builder = project.builder(|_| {});
        builder.clean_certs = true;
        builder.reverify = strict;
        project.build(&mut builder);
        (builder.status.is_good(), builder.metrics.cached_certs)
    };
    assert_eq!(build(false), (true, 0));
    let original = fs::read_to_string(&file).unwrap();
    let mut proof: serde_json::Value = serde_json::from_str(&original).unwrap();
    proof["proof"] = serde_json::json!(["true", "true"]);
    let redundant = format!("{proof}\n");
    fs::write(&file, &redundant).unwrap();
    assert!(!build(true).0);
    assert_eq!(fs::read_to_string(&file).unwrap(), redundant);
    assert_eq!(build(false), (true, 1));
    assert_eq!(fs::read_to_string(&file).unwrap(), original);
}

#[test]
fn reprove_checks_fresh_evidence_without_touching_saved_proofs() {
    let f = Fixture::new("reprove");
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&f.0)
            .env("VENTICORN_LIBRARY", f.0.join("library"))
            .arg("reprove")
            .args(args)
            .output()
            .unwrap()
    };
    let cache = f.0.join("library/.venticorn-cache");
    let out = run(&["main"]);
    assert!(out.status.success(), "{}", text(&out));
    assert!(text(&out).contains("1 searches performed"));
    assert!(!cache.exists());
    let saved = cache.join("certificates/main.jsonl");
    fs::create_dir_all(saved.parent().unwrap()).unwrap();
    fs::write(&saved, "invalid proof").unwrap();
    let one = run(&["main", "--line", "2"]);
    assert!(one.status.success(), "{}", text(&one));
    assert!(text(&one).contains("1/1 OK"));
    assert!(!run(&["broken"]).status.success());
    assert!(!run(&["--line", "2"]).status.success());
    assert_eq!(fs::read_to_string(saved).unwrap(), "invalid proof");
}

#[test]
fn select_and_replay_all_laws_at_the_same_declaration() {
    let fx = Fixture::new("many_laws");
    let lib = fx.0.join("library");
    fs::write(lib.join("main.ac"), "inductive Unit {\n only\n}\ntypeclass T: Marked {\n flag: Bool\n enabled { T.flag }\n reflexive(x:T) { x = x }\n}\ninstance Unit: Marked {\n let flag: Bool = true\n}").unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&fx.0)
            .env("VENTICORN_LIBRARY", &lib)
            .args(args)
            .output()
            .unwrap()
    };
    let select = || run(&["select", "main", "9"]);
    assert_eq!(text(&select()).matches("No checked proof").count(), 2);
    let saved = fx.run(&["--certs", "main"]);
    assert!(saved.status.success(), "{}", text(&saved));
    let report = text(&select());
    assert!(
        report.contains("Goal 1:")
            && report.contains("Goal 2:")
            && !report.contains("No checked proof"),
        "{report}"
    );
    let verify = || run(&["--verify", "main", "--line", "9"]);
    let ok = verify();
    assert!(
        ok.status.success() && text(&ok).contains("2/2 OK"),
        "{}",
        text(&ok)
    );
    let file = lib.join(".venticorn-cache/certificates/main.jsonl");
    let data = fs::read_to_string(&file).unwrap();
    assert_eq!(data.lines().count(), 2);
    fs::write(file, format!("{}\n", data.lines().next().unwrap())).unwrap();
    assert_eq!(verify().status.code(), Some(1));
}
