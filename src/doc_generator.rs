// Modified for Venticorn.
//! Markdown reference pages for a loaded library.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Write};
use std::path::Path;

use sha2::{Digest, Sha256};

use crate::acorn_type::{Datatype, Typeclass};
use crate::binding_map::BindingMap;
use crate::module::{ModuleId, ModuleRef};
use crate::names::{GlobalName, LocalName};
use crate::project::Project;

fn public_member(name: &str) -> bool {
    !crate::token::Token::is_reserved_name(name) && !name.chars().all(char::is_numeric)
}

struct Page {
    source: ModuleRef,
    owner: ModuleId,
    contents: Vec<u8>,
}

pub struct DocGenerator<'a> {
    project: &'a Project,
    source_base: Option<&'a str>,
    warn_missing: bool,
}

impl<'a> DocGenerator<'a> {
    pub fn new(project: &'a Project) -> Self {
        Self {
            project,
            source_base: project.bundled_source_base(),
            warn_missing: false,
        }
    }

    /// Report missing public descriptions when generating reference documentation.
    pub fn warn_missing_docs(mut self) -> Self {
        self.warn_missing = true;
        self
    }

    /// Supply the public URL of this library's source directory.
    pub fn with_source_base(mut self, base: &'a str) -> Self {
        self.source_base = Some(base.trim_end_matches('/'));
        self
    }

    /// Generate a page for each canonical datatype or typeclass in the public modules.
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
        for (name, page) in &pages {
            publish(root, name, &page.contents)?;
        }
        for path in stale {
            fs::remove_file(path)?;
        }
        Ok(pages.len())
    }

    // An authoritative facade can enrich its own implementation, but two
    // unrelated declarations must never silently overwrite the same file.
    fn should_document_entity(
        module: &ModuleRef,
        id: ModuleId,
        name: &str,
        owner: ModuleId,
        previous: Option<&Page>,
    ) -> io::Result<bool> {
        if id != owner && !module.is_authoritative_name(name) {
            return Ok(false);
        }
        if let Some(other) = previous {
            // A public entry point can add methods to the same declaration
            // exported by a top-level implementation module.
            let public = module.is_authoritative_name(name);
            if owner != other.owner || public == other.source.is_authoritative_name(name) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "conflicting pages for {name} in {} and {module}",
                        other.source
                    ),
                ));
            }
            if !public {
                return Ok(false);
            }
        }
        Ok(true)
    }

    // Resolve collisions before the first write. Sort modules so both the output
    // and the order in which conflicting declarations are reported are stable.
    fn pages(&self) -> io::Result<BTreeMap<String, Page>> {
        if let Some((id, error)) = self.project.errors().first() {
            let path = self.project.path_from_module_id(*id).unwrap_or_default();
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("{}: {error}", path.display()),
            ));
        }
        let mut pages = BTreeMap::<String, Page>::new();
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
            let mut insert = |name: &str,
                              owner: ModuleId,
                              render: &dyn Fn(&mut Vec<u8>) -> io::Result<()>|
             -> io::Result<()> {
                if !Self::should_document_entity(module, id, name, owner, pages.get(name))? {
                    return Ok(());
                }
                let mut contents = Vec::new();
                render(&mut contents)?;
                pages.insert(
                    name.to_owned(),
                    Page {
                        source: module.clone(),
                        owner,
                        contents,
                    },
                );
                Ok(())
            };
            for data in bindings.datatypes() {
                insert(&data.name, data.module_id, &|out| {
                    self.write_type(bindings, data, out)
                })?;
            }
            for class in bindings.typeclasses() {
                insert(&class.name, class.module_id, &|out| {
                    self.write_typeclass(bindings, class, out)
                })?;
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

    /// Render a named interface as seen from the given import path.
    pub fn document_typeclass(
        &self,
        module: &str,
        name: &str,
        output: impl Write,
    ) -> io::Result<()> {
        let env = self
            .project
            .get_env_by_ref(&ModuleRef::Name(module.to_owned()))
            .ok_or_else(|| {
                io::Error::new(io::ErrorKind::NotFound, format!("unknown module {module}"))
            })?;
        let class = env
            .bindings
            .get_typeclass_for_name(name)
            .filter(|class| class.name == name)
            .ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::NotFound,
                    format!("unknown typeclass {module}.{name}"),
                )
            })?;
        self.write_typeclass(&env.bindings, class, output)
    }

    fn section(
        &self,
        output: &mut impl Write,
        scope: &BindingMap,
        declaration: GlobalName,
    ) -> io::Result<()> {
        let GlobalName {
            module_id: module,
            local_name: name,
        } = declaration;
        match &name {
            LocalName::Attribute(_, member) | LocalName::Specialized(_, member) => {
                writeln!(output, "\n## {member}")?
            }
            LocalName::Unqualified(owner) => writeln!(output, "# {owner}")?,
            LocalName::Synthetic(_) | LocalName::Instance(..) => {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "this internal name has no standalone section",
                ))
            }
        }
        let bindings = scope
            .bindings_for_module(module, self.project)
            .ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "missing declaration module")
            })?;
        if let Some(source) = bindings.declaration_text(&name) {
            // A comment can contain a Markdown fence. Always close the block
            // with a delimiter longer than any backtick run in its contents.
            let width = source
                .split(|ch| ch != '`')
                .map(str::len)
                .max()
                .unwrap_or(0);
            let fence = "`".repeat((width + 1).max(3));
            writeln!(output, "\n{fence}acorn\n{source}\n{fence}")?;
        }
        if let Some(text) = bindings.documentation(&name) {
            writeln!(output, "\n{text}")?;
        } else if self.warn_missing {
            eprintln!("warning: no doc comments for '{name}'");
        }
        if matches!(name, LocalName::Unqualified(_)) {
            if let Some(base) = self.source_base {
                if let Some(path) = self.project.module_source_path(module) {
                    writeln!(output, "\n[Source]({base}/{path})\n\n---")?;
                }
            }
        }
        Ok(())
    }

    fn write_typeclass(
        &self,
        scope: &BindingMap,
        class: &Typeclass,
        mut output: impl Write,
    ) -> io::Result<()> {
        let info = self
            .project
            .get_bindings(class.module_id)
            .and_then(|owner| owner.get_typeclass_info(class))
            .ok_or_else(|| {
                io::Error::new(io::ErrorKind::NotFound, "missing typeclass definition")
            })?;
        let mut members = BTreeMap::new();
        // The transitive ancestor set visits a shared diamond base just once.
        for origin in std::iter::once(class).chain(info.ancestors()) {
            let owner = self.project.get_bindings(origin.module_id).ok_or_else(|| {
                io::Error::new(io::ErrorKind::NotFound, "missing base definition")
            })?;
            for member in owner
                .declared_members(&origin.name)
                .chain(scope.typeclass_extension_names(origin))
            {
                if !public_member(member) {
                    continue;
                }
                let name = scope.class_member_name(origin, member);
                if members.insert(member, (origin, name)).is_some() {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("ambiguous member {}.{member}", class.name),
                    ));
                }
            }
        }
        self.section(
            &mut output,
            scope,
            GlobalName::unqualified(class.module_id, class.name.clone()),
        )?;
        for (member, (origin, name)) in members {
            let module = name.module_id;
            self.section(&mut output, scope, name)?;
            if origin != class {
                if self.has_public_section(origin, member, module) {
                    writeln!(
                        output,
                        "\nInherited from [{}]({}.md#{}).",
                        origin.name,
                        origin.name,
                        member.to_lowercase()
                    )?;
                } else {
                    writeln!(output, "\nInherited from {}.{member}.", origin.name)?;
                }
            }
        }
        Ok(())
    }

    // Only link to an exported interface that includes this exact declaration.
    // A private base or an extension visible solely in the child has no such anchor.
    fn has_public_section(&self, class: &Typeclass, member: &str, module: ModuleId) -> bool {
        let mut found = false;
        for (key, id) in self
            .project
            .iter_modules()
            .filter(|(key, _)| key.is_top_level())
        {
            let facade = key.is_authoritative_name(&class.name);
            if !facade && id != class.module_id {
                continue;
            }
            let Some(scope) = self.project.get_bindings(id) else {
                continue;
            };
            if scope.get_typeclass_for_name(&class.name) != Some(class) {
                continue;
            }
            let visible = scope
                .typeclass_extension_owner(class, member)
                .unwrap_or(class.module_id)
                == module;
            if facade {
                return visible;
            }
            found = visible;
        }
        found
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
        self.section(
            &mut output,
            scope,
            GlobalName::unqualified(data.module_id, data.name.clone()),
        )?;
        let members: BTreeSet<_> = owner
            .declared_members(&data.name)
            .chain(scope.extension_names(data))
            .filter(|name| public_member(name))
            .collect();
        for member in members {
            self.section(&mut output, scope, scope.datatype_member_name(data, member))?;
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
