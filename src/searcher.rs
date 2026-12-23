//! Interactive proof search for one source line.
use crate::block::NodeCursor;
use crate::module::ModuleRef;
use crate::project::Project;
use crate::prover::Outcome;
use crate::verifier::VerifierMode;
use std::path::PathBuf;

pub struct Searcher {
    start: PathBuf,
    target: String,
    line: u32,
    named_module: bool,
    filtered: bool,
}

impl Searcher {
    /// Select a module or file and a one-based source line.
    pub fn new(start: PathBuf, target: String, line: u32) -> Self {
        Self {
            start,
            target,
            line,
            named_module: false,
            filtered: false,
        }
    }

    /// Treat even a dotted name ending in .ac as a module.
    pub fn named_module(mut self) -> Self {
        self.named_module = true;
        self
    }

    /// Select the project's cache policy. Single-goal searches always run the prover.
    pub fn with_mode(self, mode: VerifierMode) -> Self {
        self.with_premise_hints(mode == VerifierMode::Filtered)
    }

    pub fn with_premise_hints(mut self, enabled: bool) -> Self {
        self.filtered = enabled;
        self
    }

    pub fn run(&self) -> Result<(), String> {
        let line = self.line.checked_sub(1).ok_or("line numbers start at 1")?;
        let mut config = crate::project::ProjectConfig::fresh();
        if self.filtered {
            config.cache_policy = crate::persistent_cache::CachePolicy::ReadOnly;
        }
        let mut project = Project::local_with_config(&self.start, config)
            .map_err(|error| format!("error loading library: {error}"))?;
        let target = &self.target;
        let module = if !self.named_module && target.ends_with(".ac") {
            let path = self
                .start
                .join(target)
                .canonicalize()
                .map_err(|error| format!("cannot open {target}: {error}"))?;
            project
                .add_target_by_path(&path)
                .map_err(|error| error.to_string())?;
            project
                .module_ref_from_path(&path)
                .map_err(|error| error.to_string())?
        } else {
            project.add_target_by_name(target);
            ModuleRef::Name(target.clone())
        };
        let env =
            project
                .get_env_by_ref(&module)
                .ok_or_else(|| match project.errors().first() {
                    Some((_, error)) => format!("error loading {target}: {error}"),
                    None => format!("cannot load {target}"),
                })?;
        let path = env.path_for_line(line).map_err(|error| {
            format!("no proposition for line {} in {target}: {error}", self.line)
        })?;
        let node = NodeCursor::from_path(env, &path);
        let goal = node.goal_context()?;
        println!("proving {} ...", goal.name);
        let mut prover = if self.filtered {
            project.filtered_prover_for_node(&module, &node).ok_or_else(|| format!(
                "no usable cached premises for {target} at line {}. Run verification with --cache first.", self.line
            ))?
        } else {
            project.prover_for_node(&node, false)
        };
        prover.set_goal(&goal);
        loop {
            match prover.partial_search() {
                Outcome::Success => {
                    let bindings = node.bindings_for_codegen();
                    let proof = prover
                        .print_proof_in_scope(&project, &bindings)
                        .ok_or("search succeeded but no proof could be extracted")?;
                    let code = proof
                        .to_code(&bindings)
                        .map_err(|error| format!("error generating code: {error}"))?;
                    println!("Success!\n\ngenerated code:\n");
                    for line in code {
                        println!("{line}");
                    }
                    match prover.check_concrete(&project, &node) {
                        Ok(lines) => {
                            println!("checked refutation:");
                            for line in lines {
                                println!("  {line}");
                            }
                        }
                        Err(error) => eprintln!("independent replay failed: {error}"),
                    }
                    return Ok(());
                }
                Outcome::Timeout => println!("activated {} steps", prover.num_activated()),
                Outcome::Inconsistent => {
                    prover.print_proof_in_scope(&project, &node.bindings_for_codegen());
                    return Err("found inconsistency".into());
                }
                Outcome::Exhausted => return Err("search exhausted".into()),
                Outcome::Interrupted => return Err("search interrupted".into()),
                Outcome::Constrained => return Err("search limit reached".into()),
                Outcome::Error(error) => return Err(error),
            }
        }
    }
}
