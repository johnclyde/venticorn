//! Markdown reference pages for a loaded library.

use std::collections::BTreeMap;
use std::fs;
use std::io::{self, Write};
use std::path::Path;

use crate::acorn_type::Datatype;
use crate::module::ModuleRef;
use crate::project::Project;

pub struct DocGenerator<'a> {
    project: &'a Project,
}

impl<'a> DocGenerator<'a> {
    pub fn new(project: &'a Project) -> Self {
        Self { project }
    }

    /// Generate one page per canonical datatype in the loaded top-level modules.
    pub fn generate(&self, root: impl AsRef<Path>) -> io::Result<usize> {
        let root = root.as_ref();
        if !fs::metadata(root)?.is_dir() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("{} is not a directory", root.display()),
            ));
        }
        let marker = root.join("_category_.json");
        if !fs::symlink_metadata(&marker).is_ok_and(|metadata| metadata.is_file()) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("expected a regular file at {}", marker.display()),
            ));
        }
        let pages = self.pages()?;
        for (name, (_, contents)) in &pages {
            fs::File::create_new(root.join(format!("{name}.md")))?.write_all(contents)?;
        }
        Ok(pages.len())
    }

    // Resolve collisions before the first write. Sort modules so both the output
    // and the order in which conflicting declarations are reported are stable.
    fn pages(&self) -> io::Result<BTreeMap<String, (String, Vec<u8>)>> {
        if let Some((id, error)) = self.project.errors().first() {
            let path = self.project.path_from_module_id(*id).unwrap_or_default();
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("{}: {error}", path.display()),
            ));
        }
        let mut pages = BTreeMap::new();
        let mut modules: Vec<_> = self
            .project
            .iter_modules()
            .filter(|(key, _)| key.is_top_level())
            .collect();
        modules.sort_unstable_by_key(|&(key, _)| key);
        for (module, id) in modules {
            let bindings = self.project.get_bindings(id).ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("incomplete module {module}"),
                )
            })?;
            for data in bindings.datatypes() {
                if id != data.module_id && !module.is_authoritative_name(&data.name) {
                    continue;
                }
                let mut contents = Vec::new();
                self.write_type(data, &mut contents)?;
                if let Some((other, _)) =
                    pages.insert(data.name.clone(), (module.to_string(), contents))
                {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!(
                            "conflicting pages for {} in {other} and {module}",
                            data.name
                        ),
                    ));
                }
            }
        }
        Ok(pages)
    }

    /// Write a single page without scanning the filesystem.
    pub fn document_type(&self, module: &str, name: &str, output: impl Write) -> io::Result<()> {
        let env = self
            .project
            .get_env_by_ref(&ModuleRef::Name(module.to_owned()))
            .ok_or_else(|| {
                io::Error::new(io::ErrorKind::NotFound, format!("unknown module {module}"))
            })?;
        let data = env
            .bindings
            .get_type_for_typename(name)
            .and_then(|ty| ty.base_datatype())
            .filter(|data| data.name == name)
            .ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::NotFound,
                    format!("unknown type {module}.{name}"),
                )
            })?;
        self.write_type(data, output)
    }

    fn write_type(&self, data: &Datatype, mut output: impl Write) -> io::Result<()> {
        let owner = self
            .project
            .get_bindings(data.module_id)
            .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, "missing type definition"))?;
        writeln!(output, "# {} Type Documentation", data.name)?;
        for member in owner.declared_members(&data.name) {
            writeln!(output, "\n## {member}")?;
        }
        Ok(())
    }
}
