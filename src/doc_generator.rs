//! Markdown reference pages for a loaded library.

use std::io::{self, Write};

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
