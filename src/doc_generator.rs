//! Markdown reference pages for a loaded library.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Write};
use std::path::Path;

use sha2::{Digest, Sha256};

use crate::acorn_type::Datatype;
use crate::binding_map::BindingMap;
use crate::module::ModuleRef;
use crate::names::LocalName;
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
        let mut stale = Vec::new();
        for entry in fs::read_dir(root)? {
            let entry = entry?;
            let path = entry.path();
            if path.extension().is_some_and(|ext| ext == "md")
                && entry.file_type()?.is_file()
                && !path
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .is_some_and(|s| pages.contains_key(s))
                && generated_page(&path)?
            {
                stale.push(path);
            }
        }
        for name in pages.keys() {
            let path = root.join(format!("{name}.md"));
            if path.try_exists()? || path.is_symlink() {
                if path.is_symlink() || !path.is_file() || !generated_page(&path)? {
                    return Err(io::Error::new(
                        io::ErrorKind::AlreadyExists,
                        format!("refusing to overwrite {}", path.display()),
                    ));
                }
            }
        }
        for (name, (_, contents)) in &pages {
            publish(root, name, contents)?;
        }
        for path in stale {
            fs::remove_file(path)?;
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
                self.write_type(bindings, data, &mut contents)?;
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
        self.write_type(&env.bindings, data, output)
    }

    fn write_type(
        &self,
        scope: &BindingMap,
        data: &Datatype,
        mut output: impl Write,
    ) -> io::Result<()> {
        let owner = self
            .project
            .get_bindings(data.module_id)
            .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, "missing type definition"))?;
        writeln!(output, "# {}", data.name)?;
        if let Some(text) = self.project.declaration_docs(
            scope,
            data.module_id,
            &LocalName::unqualified(&data.name),
        ) {
            writeln!(output, "\n{text}")?;
        }
        let members: BTreeSet<_> = owner
            .declared_members(&data.name)
            .chain(scope.extension_names(data))
            .filter(|name| !name.chars().all(char::is_numeric))
            .collect();
        for member in members {
            let module = scope
                .extension_owner(data, member)
                .unwrap_or(data.module_id);
            writeln!(output, "\n## {member}")?;
            if let Some(text) = self.project.declaration_docs(
                scope,
                module,
                &LocalName::attribute(&data.name, member),
            ) {
                writeln!(output, "\n{text}")?;
            }
        }
        Ok(())
    }
}

// The digest binds a generated page to both its filename and contents.
// Local edits and copies under another name immediately opt out of cleanup.
fn footer(name: &str, bytes: &[u8]) -> String {
    let digest = Sha256::new()
        .chain_update(name)
        .chain_update(b"\0")
        .chain_update(bytes)
        .finalize();
    format!("<!-- Generated by Venticorn {digest:x} -->\n")
}

fn generated_page(path: &Path) -> io::Result<bool> {
    let Some(name) = path.file_stem().and_then(|s| s.to_str()) else {
        return Ok(false);
    };
    let bytes = fs::read(path)?;
    let Some(start) = bytes.iter().rposition(|&b| b == b'<') else {
        return Ok(false);
    };
    Ok(footer(name, &bytes[..start]).as_bytes() == &bytes[start..])
}

fn publish(root: &Path, name: &str, contents: &[u8]) -> io::Result<()> {
    let tmp = root.join(format!(".{name}.{}.tmp", std::process::id()));
    let mut file = fs::File::create_new(&tmp)?;
    let result = (|| {
        file.write_all(contents)?;
        file.write_all(footer(name, contents).as_bytes())?;
        drop(file);
        fs::rename(&tmp, root.join(format!("{name}.md")))
    })();
    if result.is_err() {
        let _ = fs::remove_file(tmp);
    }
    result
}
