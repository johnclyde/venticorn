// Modified for Venticorn.
//! Remove redundant steps from a proof while keeping the enclosing claim.
use crate::statement::{Body, Statement, StatementInfo};
use crate::token::{Token, TokenIter};
use std::ops::Range;

/// Byte ranges of claims inside proof bodies. Never select a theorem, its
/// statement, a witness declaration, or an arbitrary line of source text.
pub fn proof_ranges(source: &str) -> Result<Vec<Range<usize>>, String> {
    let mut tokens = TokenIter::new(Token::scan(source));
    let lines = line_starts(source);
    let mut ranges = vec![];
    loop {
        let (statement, brace) = Statement::parse(&mut tokens, false).map_err(|e| e.to_string())?;
        if brace.is_some() {
            return Err("unexpected closing brace".into());
        }
        let Some(statement) = statement else { break };
        let proof = match &statement.statement {
            StatementInfo::Theorem(s) => s.body.as_ref(),
            StatementInfo::FunctionSatisfy(s) => s.body.as_ref(),
            StatementInfo::Structure(s) => s.body.as_ref(),
            StatementInfo::Instance(s) => s.proof.as_ref(),
            StatementInfo::Destructure(s) => s.body.as_ref(),
            _ => None,
        };
        if let Some(body) = proof {
            collect(body, &lines, &mut ranges);
        }
    }
    Ok(ranges)
}

// Token offsets count bytes. Editor ranges count UTF-16 code units and cannot
// be used to slice source containing multibyte operators.
fn line_starts(source: &str) -> Vec<usize> {
    std::iter::once(0)
        .chain(source.match_indices('\n').map(|(i, _)| i + 1))
        .collect()
}

fn collect(body: &Body, lines: &[usize], out: &mut Vec<Range<usize>>) {
    let start = |t: &Token| lines[t.line_number as usize] + t.start as usize;
    for statement in &body.statements {
        if matches!(
            &statement.statement,
            StatementInfo::ForAll(_) | StatementInfo::If(_) | StatementInfo::Match(_)
        ) {
            let end = &statement.last_token;
            out.push(start(&statement.first_token)..start(end) + end.len as usize);
        }
        match &statement.statement {
            StatementInfo::Claim(s) => {
                let end = s.claim.last_token();
                out.push(start(&statement.first_token)..start(end) + end.len as usize);
            }
            StatementInfo::ForAll(s) => collect(&s.body, lines, out),
            StatementInfo::If(s) => {
                collect(&s.body, lines, out);
                if let Some(other) = &s.else_body {
                    collect(other, lines, out);
                }
            }
            StatementInfo::Match(s) => {
                for (_, branch) in &s.cases {
                    collect(branch, lines, out);
                }
            }
            _ => {}
        }
    }
}

#[test]
fn ranges_keep_the_statement_and_closing_brace() {
    let text = "theorem goal { true } by {\r\n    true\r\n    true }";
    let spans = proof_ranges(text).unwrap();
    assert_eq!(spans.len(), 2);
    for span in spans {
        assert_eq!(&text[span], "true");
    }
    assert!(proof_ranges("theorem goal { true }").unwrap().is_empty());
    assert!(proof_ranges("theorem goal { true } by {").is_err());
}

use crate::project::{Project, ProjectConfig};
use std::path::{Path, PathBuf};

/// A private working copy. A failed trial never modifies a source file or cache.
pub struct ModuleCleaner {
    root: PathBuf,
    path: PathBuf,
    original: String,
    text: String,
}

impl ModuleCleaner {
    pub fn open(start: &Path, library: Option<&Path>, module: &str) -> Result<Self, String> {
        let project = Project::with_library(start, library, ProjectConfig::fresh())
            .map_err(|e| e.to_string())?;
        let path = project
            .path_from_module_name(module)
            .map_err(|e| e.to_string())?;
        let root = project.src_dir().to_owned();
        if !path.is_file()
            || path.canonicalize().map_err(|e| e.to_string())? != path
            || !path.starts_with(&root)
        {
            return Err("cleaning requires a regular source file inside the library".into());
        }
        let text = std::fs::read_to_string(&path).map_err(|e| e.to_string())?;
        let cleaner = Self {
            root,
            path,
            original: text.clone(),
            text,
        };
        if !cleaner.verifies(&cleaner.text)? {
            return Err("original module failed verification".into());
        }
        Ok(cleaner)
    }
    fn verifies(&self, text: &str) -> Result<bool, String> {
        let mut project = Project::with_source_directory(self.root.clone());
        project.configure(ProjectConfig::fresh());
        project
            .update_file(self.path.clone(), text, 1)
            .map_err(|e| e.to_string())?;
        let module = project
            .module_ref_from_path(&self.path)
            .map_err(|e| e.to_string())?;
        if project.get_env_by_ref(&module).is_none() {
            return Ok(false);
        }
        let mut builder = project.builder(|_| {});
        builder.exit_on_warning = true;
        project.build(&mut builder);
        if builder.status.is_error() {
            return Err("verification could not complete".into());
        }
        Ok(builder.status.is_good())
    }
    pub fn source(&self) -> &str {
        &self.text
    }

    pub fn try_delete(&mut self, span: Range<usize>) -> Result<bool, String> {
        if !proof_ranges(&self.text)?.contains(&span) {
            return Err("not a removable proof step".into());
        }
        self.try_span(span)
    }
    fn try_span(&mut self, span: Range<usize>) -> Result<bool, String> {
        let mut candidate = self.text.clone();
        let span = whole_line(&candidate, span);
        candidate.replace_range(span, "");
        if !self.verifies(&candidate)? {
            return Ok(false);
        }
        self.text = candidate;
        Ok(true)
    }
}

#[test]
fn trial_requires_a_proof_and_preserves_the_disk_copy() {
    let dir = std::env::temp_dir().join(format!("venticorn-clean-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let path = dir.join("demo.ac");
    let text = "theorem easy { true } by {\n    true\n}\n";
    std::fs::write(&path, text).unwrap();
    let mut cleaner = ModuleCleaner::open(&dir, Some(&dir), "demo").unwrap();
    assert!(cleaner.try_delete(0..text.len()).is_err());
    assert!(!cleaner.verifies("theorem easy { false }").unwrap());
    assert!(cleaner
        .try_delete(proof_ranges(text).unwrap().remove(0))
        .unwrap());
    assert_eq!(std::fs::read_to_string(&path).unwrap(), text);
    std::fs::remove_file(path).unwrap();
    std::fs::remove_dir(dir).unwrap();
}

#[derive(Debug, Default)]
pub struct CleanStats {
    pub removed: usize,
    pub kept: usize,
}

impl ModuleCleaner {
    /// Work from right to left so later edits never move earlier candidates.
    pub fn clean(&mut self) -> Result<CleanStats, String> {
        let mut stats = CleanStats::default();
        // Visit the containing block before its children. A failed parent
        // leaves all child offsets valid. An accepted one consumes its children.
        let mut spans = proof_ranges(&self.text)?;
        spans.sort_by_key(|span| (std::cmp::Reverse(span.end), span.start));
        let mut boundary = self.text.len();
        for span in spans {
            if span.end > boundary || self.text[span.clone()].contains("//") {
                continue;
            }
            let start = span.start;
            if self.try_span(span)? {
                boundary = start;
                stats.removed += 1;
            } else {
                stats.kept += 1;
            }
        }
        for span in empty_proofs(&self.text)?.into_iter().rev() {
            self.try_span(span)?;
        }
        self.finish()?;
        self.save().map_err(|e| e.to_string())?;
        self.certificates(false)?;
        self.certificates(true)?;
        Ok(stats)
    }

    // Use a fresh project for the second pass. Only certificates that
    // actually reached the store can satisfy strict replay.
    fn certificates(&self, strict: bool) -> Result<(), String> {
        use crate::persistent_cache::CachePolicy;
        if std::fs::read_to_string(&self.path).map_err(|e| e.to_string())? != self.text {
            return Err("source changed before certificate verification".into());
        }
        let mut project = Project::with_source_directory(self.root.clone());
        project.configure(ProjectConfig {
            use_certs: true,
            verify: strict,
            check_hashes: false,
            cache_policy: if strict {
                CachePolicy::ReadOnly
            } else {
                CachePolicy::ReadWrite
            },
        });
        project
            .add_target_by_path(&self.path)
            .map_err(|e| e.to_string())?;
        let mut builder = project.builder(|_| {});
        builder.clean_certs = !strict;
        project.build(&mut builder);
        if !builder.status.is_good() {
            return Err(if strict {
                "cleaned certificates failed replay"
            } else {
                "could not clean certificates"
            }
            .into());
        }
        Ok(())
    }

    fn finish(&self) -> Result<(), String> {
        if !self.verifies(&self.text)? {
            return Err("cleaned source failed final verification".into());
        }
        Ok(())
    }

    fn save(&mut self) -> std::io::Result<()> {
        use std::io::{Error, Write};
        if self.text == self.original {
            return Ok(());
        }
        let metadata = std::fs::symlink_metadata(&self.path)?;
        if !metadata.is_file() || metadata.permissions().readonly() {
            return Err(Error::other("source is not a writable file"));
        }
        crate::certificate::write_atomic(&self.path, |writer| {
            writer.get_ref().set_permissions(metadata.permissions())?;
            writer.write_all(self.text.as_bytes())?;
            writer.flush()?;
            if self.path.canonicalize()? != self.path
                || std::fs::read_to_string(&self.path)? != self.original
            {
                return Err(Error::other("source changed during cleaning"));
            }
            Ok(())
        })?;
        self.original.clone_from(&self.text);
        Ok(())
    }
}

#[test]
fn cleaning_rejects_overwriting_a_newer_edit() {
    let dir = std::env::temp_dir().join(format!("venticorn-clean-race-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let path = dir.join("demo.ac");
    std::fs::write(&path, "theorem easy { true } by {\n    true\n}\n").unwrap();
    let mut cleaner = ModuleCleaner::open(&dir, Some(&dir), "demo").unwrap();
    std::fs::write(&path, "// edit\n").unwrap();
    assert!(cleaner.clean().is_err());
    assert_eq!(std::fs::read_to_string(&path).unwrap(), "// edit\n");
    std::fs::remove_file(path).unwrap();
    std::fs::remove_dir(dir).unwrap();
}

#[test]
fn failed_candidate_stops_early_but_full_build_keeps_reporting() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        "theorem bad { false }\ntheorem more { true }",
    );
    assert!(p.add_target_by_name("main"));
    for (early, count) in [(true, 1), (false, 2)] {
        let mut b = p.builder(|_| {});
        b.exit_on_warning = early;
        p.build(&mut b);
        assert!(!b.status.is_good());
        assert_eq!(b.metrics.goals_done, count);
    }
}

#[test]
fn refuse_to_save_a_candidate_that_lost_a_dependency() {
    let dir = std::env::temp_dir().join(format!("venticorn-clean-dep-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let path = dir.join("demo.ac");
    let dep = dir.join("base.ac");
    let source = "import base\ntheorem easy { base.flag } by {\n    true\n}\n";
    std::fs::write(&dep, "let flag: Bool = true").unwrap();
    std::fs::write(&path, source).unwrap();
    let mut cleaner = ModuleCleaner::open(&dir, Some(&dir), "demo").unwrap();
    assert!(cleaner
        .try_delete(proof_ranges(source).unwrap().remove(0))
        .unwrap());
    std::fs::write(&dep, "let flag: Bool = false").unwrap();
    assert!(cleaner.clean().is_err());
    assert_eq!(std::fs::read_to_string(&path).unwrap(), source);
    std::fs::remove_file(path).unwrap();
    std::fs::remove_file(dep).unwrap();
    std::fs::remove_dir(dir).unwrap();
}

#[test]
fn remove_redundant_steps_and_keep_the_theorem() {
    let output = clean_text("theorem easy { true } by {\n    true\n    true\n}\n");
    assert!(output.starts_with("theorem easy { true }"));
    assert_eq!(output.matches("true").count(), 1);
}

#[test]
fn nested_proof_spans_are_contained_in_the_parent() {
    let s = "theorem easy { true } by {\n    forall(b: Bool) {\n        b = b\n    }\n}\n";
    let r = proof_ranges(s).unwrap();
    assert_eq!(r.len(), 2);
    assert!(r[0].start < r[1].start && r[1].end < r[0].end);
    assert_eq!(&s[r[1].clone()], "b = b");
}

#[cfg(test)]
fn clean_text(source: &str) -> String {
    use std::sync::atomic::{AtomicUsize, Ordering};
    static ID: AtomicUsize = AtomicUsize::new(0);
    let dir = std::env::temp_dir().join(format!(
        "venticorn-clean-case-{}-{}",
        std::process::id(),
        ID.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir(&dir).unwrap();
    let path = dir.join("demo.ac");
    std::fs::write(&path, source).unwrap();
    let mut cleaner = ModuleCleaner::open(&dir, Some(&dir), "demo").unwrap();
    cleaner.clean().unwrap();
    let output = std::fs::read_to_string(&path).unwrap();
    assert_eq!(output, cleaner.source());
    assert_eq!(cleaner.clean().unwrap().removed, 0);
    assert!(dir
        .join(".venticorn-cache/certificates/demo.jsonl")
        .is_file());
    std::fs::remove_dir_all(dir).unwrap();
    output
}

#[test]
fn a_redundant_nested_proof_preserves_the_declarations() {
    let text="let flag: Bool = true\ntheorem easy { flag } by {\n    forall(b: Bool) {\n        b = b\n    }\n    true\n}\n";
    let output = clean_text(text);
    assert!(output.starts_with("let flag: Bool = true\ntheorem easy { flag }"));
    assert!(!output.contains("forall"));
    assert_eq!(output.matches("true").count(), 1);
}

#[test]
fn keep_comments_inside_proof_blocks() {
    let text="theorem easy { true } by {\n    forall(b: Bool) {\n        // keep this explanation\n        b = b\n    }\n}\n";
    assert!(clean_text(text).contains("// keep this explanation"));
}

/// Remove indentation and the line ending only for a standalone proof line.
fn whole_line(text: &str, span: Range<usize>) -> Range<usize> {
    let start = text[..span.start].rfind('\n').map_or(0, |p| p + 1);
    let end = text[span.end..]
        .find('\n')
        .map_or(text.len(), |p| span.end + p + 1);
    if text[start..span.start].trim().is_empty() && text[span.end..end].trim().is_empty() {
        start..end
    } else {
        // Avoid leaving trailing spaces when the proof shares a line
        // with an opening brace. Leave inline comments and indentation alone.
        if text[span.end..end].trim().is_empty() {
            let left = text[..span.start].trim_end_matches([' ', '\t']).len();
            left..span.end
        } else {
            span
        }
    }
}

fn empty_proofs(text: &str) -> Result<Vec<Range<usize>>, String> {
    let lines = line_starts(text);
    let mut tokens = TokenIter::new(Token::scan(text));
    let mut result = vec![];
    while let (Some(s), None) = Statement::parse(&mut tokens, false).map_err(|e| e.to_string())? {
        let body = match &s.statement {
            StatementInfo::Theorem(s) => s.body.as_ref(),
            StatementInfo::FunctionSatisfy(s) => s.body.as_ref(),
            StatementInfo::Destructure(s) => s.body.as_ref(),
            _ => None,
        };
        let Some(b) = body else { continue };
        let left = lines[b.left_brace.line_number as usize] + b.left_brace.start as usize;
        let right = lines[b.right_brace.line_number as usize] + b.right_brace.start as usize;
        if !text[left + 1..right].trim().is_empty() {
            continue;
        }
        if let Some(prefix) = text[..left].trim_end().strip_suffix("by") {
            result.push(prefix.trim_end().len()..right + 1);
        }
    }
    Ok(result)
}

#[test]
fn preserve_crlf_and_inline_claim_delimiters() {
    let s = "theorem easy { true } by {\r\n    true }\r\n";
    assert_eq!(clean_text(s), "theorem easy { true }\r\n");
    let kept = "theorem easy { true } by {\n    // by { }\n    true\n}\n";
    assert_eq!(clean_text(kept), kept.replace("    true\n", ""));
}

#[test]
fn trim_only_the_space_before_a_removed_trailing_claim() {
    let s = "    } by {   true\r\n";
    let pos = s.find("true").unwrap();
    assert_eq!(
        s.replace(&s[whole_line(s, pos..pos + 4)], ""),
        "    } by {\r\n"
    );
    let s = "  true // reason";
    assert_eq!(whole_line(s, 2..6), 2..6);
}

#[test]
fn remove_only_verified_empty_quantified_blocks() {
    let s = "theorem easy { true } by {\n    forall(x: Bool) {\n    }\n}\n";
    assert_eq!(clean_text(s), "theorem easy { true }\n");
    let comment = "theorem easy { true } by {\n    // forall(x: Bool) { }\n}\n";
    assert_eq!(clean_text(comment), comment);
}

/// Clean one selected module, or visit all library modules in a stable order.
pub fn clean(
    start: &Path,
    library: Option<&Path>,
    module: Option<&str>,
) -> Result<CleanStats, String> {
    if let Some(name) = module {
        return ModuleCleaner::open(start, library, name)?.clean();
    }
    let mut project =
        Project::with_library(start, library, ProjectConfig::fresh()).map_err(|e| e.to_string())?;
    project.add_src_targets().map_err(|e| e.to_string())?;
    if !project.sync_build().0.is_good() {
        return Err("original library failed verification".into());
    }
    let mut names = project.target_names();
    names.sort();
    let root = project.src_dir().to_owned();
    drop(project);
    let mut total = CleanStats::default();
    for name in names {
        let stats = ModuleCleaner::open(&root, Some(&root), &name)?
            .clean()
            .map_err(|e| format!("{name}: {e}"))?;
        total.removed += stats.removed;
        total.kept += stats.kept;
    }
    Ok(total)
}

#[test]
fn clean_all_visits_imported_modules_once_and_skips_exercises() {
    let dir = std::env::temp_dir().join(format!("venticorn-clean-all-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    std::fs::create_dir(dir.join("problems")).unwrap();
    let sample = "theorem easy { true } by {\n    true\n}\n";
    std::fs::write(dir.join("a.ac"), sample).unwrap();
    std::fs::write(dir.join("b.ac"), format!("import a\n{sample}")).unwrap();
    std::fs::write(dir.join("problems/task.ac"), sample).unwrap();
    let stats = clean(&dir, Some(&dir), None).unwrap();
    assert_eq!(stats.removed, 2);
    assert_eq!(
        std::fs::read_to_string(dir.join("problems/task.ac")).unwrap(),
        sample
    );
    std::fs::remove_dir_all(dir).unwrap();
}
