// Modified for Venticorn: staged match binding and constructor metadata.
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;

use tower_lsp::lsp_types::{CompletionItem, CompletionItemKind, Range};

use crate::acorn_type::{AcornType, Datatype, PotentialType, TypeParam, Typeclass, UnresolvedType};
use crate::acorn_value::{AcornValue, ConstantInstance};
use crate::code_gen_error::CodeGenError;
use crate::code_generator::CodeGenerator;
use crate::compilation::{self, ErrorSource};
use crate::evaluator::Evaluator;
use crate::expression::{Declaration, Expression, Terminator, TypeParamExpr};
use crate::module::{ModuleId, FIRST_NORMAL};
use crate::named_entity::NamedEntity;
use crate::names::{GlobalName, InstanceName, LocalName};
use crate::project::Project;
use crate::proof_scope::ProofScope;
use crate::proposition::Proposition;
use crate::termination_checker::TerminationChecker;
use crate::token::{self, Token, TokenIter, TokenType};
use crate::token_map::{TokenInfo, TokenMap};
use crate::type_unifier::TypeUnifier;

// Preserve the existing public path while the checked representation has its own module.
pub use crate::potential_value::PotentialValue;
pub use crate::unresolved_constant::UnresolvedConstant;

pub use crate::stack::Stack;

/// The receiver determines whether a class parameter must be specialized.
pub(crate) enum MemberResolution<'a> {
    Direct(&'a PotentialValue),
    Inherited(&'a PotentialValue),
}

/// The names, declarations and proof scope visible at one source position.
/// Expression checking borrows this state through the evaluator.
#[derive(Clone)]
pub struct BindingMap {
    /// The module all these names are in.
    module_id: ModuleId,
    /// Tiny declaration positions avoid storing a complete binding map on every node.
    position: usize,
    name_positions: HashMap<String, usize>,
    instance_member_positions: HashMap<(ModuleId, String), usize>,
    numerals_history: Vec<(usize, Datatype)>,
    hidden_codegen_names: HashSet<String>,

    /// Only extensions live here. Native methods and constructors stay in the
    /// defining module. Positions keep later imports out of generated proofs.
    extensions: BTreeMap<Datatype, BTreeMap<String, Extension>>,
    // Extensions may be declared outside the module that owns the interface.
    typeclass_extensions: BTreeMap<Typeclass, BTreeMap<String, Extension>>,
    /// Maps the name of a type to the type object.
    typename_to_type: BTreeMap<String, PotentialType>,

    /// Maps the type object to the name of a type.
    type_to_typename: HashMap<AcornType, String>,

    /// Family aliases are distinct from aliases for one complete specialized type.
    datatype_aliases: HashMap<Datatype, (usize, String)>,
    typeclass_aliases: HashMap<Typeclass, String>,

    /// Datatype names have their own kind, while sharing the declaration namespace.
    name_to_typeclass: BTreeMap<String, Typeclass>,
    /// Definitions owned by this module; imported aliases do not create new owners.
    typeclass_definitions: HashMap<Typeclass, TypeclassInfo>,

    /// Successfully admitted concrete implementations, keyed by canonical local data
    /// name and canonical class. This records declarations, not bound membership.
    instance_scopes: HashMap<(String, Typeclass), String>,
    /// Captured lexical membership authority and import frontier for proof construction.
    proof_scope: ProofScope,

    /// Formatting metadata only; evaluation always consults the canonical owner.
    imported_instance_members: HashMap<(ModuleId, String), Typeclass>,

    /// First argument count that determines an imported typeclass member's sole formal.
    /// This is code generation metadata only and cannot establish membership.
    imported_inference_prefixes: HashMap<GlobalName, usize>,

    // Full declaration ranges support proof provenance and visibility checks.
    pub(crate) definition_ranges: HashMap<LocalName, Range>,

    // Editor navigation can select an identifier inside a wider proof range.
    pub(crate) definition_targets: HashMap<LocalName, Range>,

    // Documentation follows the same structured names as definition ranges.
    // Cloning a scope shares the index until a documented binding is added.
    documentation: std::sync::Arc<HashMap<LocalName, std::sync::Arc<str>>>,

    // Checked source declarations are presentation metadata. They carry no proof authority.
    declaration_text: std::sync::Arc<HashMap<LocalName, std::sync::Arc<str>>>,

    /// Ordinary constant declarations and aliases in this scope. Instance member
    /// records are stored separately, with all lookups sharing stored_info.
    /// Doesn't handle variables defined on the stack, only ones that will be in scope for the
    /// entirety of this environment.
    /// Aliases retain their canonical values in the same records, without ownership.
    /// Includes `<datatype>.<constant>` for members.
    constant_definitions: HashMap<LocalName, ConstantDefinition>,
    /// Complete instance declarations, including definitions, pending formals, and
    /// checked alias provenance. No duplicate ordinary record is retained.
    instance_attribute_definitions: HashMap<InstanceName, ConstantDefinition>,
    /// Compatibility and presentation index: stores actual inserted identities.
    constant_spellings: HashMap<String, LocalName>,

    /// Ordered member spellings for completion, separate from canonical class requirements.
    member_names: HashMap<String, BTreeMap<String, ()>>,
    specialized_names: HashMap<Datatype, HashSet<String>>,
    /// Includes local aliases, but excludes qualified member spellings.
    unqualified_names: BTreeMap<String, ()>,

    /// Whenever a name from some other scope has a local alias in this one,
    /// if we're generating code, we prefer to use the local name.
    /// Only value declarations appear here. Types have independent reverse indexes.
    constant_to_alias: HashMap<GlobalName, String>,

    /// Names that refer to other modules.
    /// For example after "import foo", "foo" refers to a module.
    name_to_module: BTreeMap<String, ModuleId>,

    /// The local name for imported modules.
    module_to_name: HashMap<ModuleId, String>,
    /// Canonical source paths indexed by the direct import that makes them visible.
    module_paths: BTreeMap<ModuleId, Arc<HashMap<ModuleId, Arc<str>>>>,

    /// The default data type to use for numeric literals.
    numerals: Option<Datatype>,
}

#[derive(Clone)]
struct Extension {
    owner: ModuleId,
    position: usize,
    via: String,
}

/// A condition retains a generic, expanded proposition for instance obligations,
/// plus its generic lambda for a separately published callable theorem name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeclassCondition {
    pub claim: AcornValue,
    pub definition: AcornValue,
    pub range: Range,
}

/// A class definition separates required member signatures from logical conditions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeclassInfo {
    pub instance_param: TypeParam,
    pub attributes: BTreeMap<String, AcornType>,
    pub conditions: BTreeMap<String, TypeclassCondition>,
    /// Original declaring interface for every visible signature and law.
    origins: BTreeMap<String, Typeclass>,
    bases: Vec<Typeclass>,
    ancestors: std::collections::BTreeSet<Typeclass>,
}

impl TypeclassInfo {
    pub(crate) fn new(instance_param: TypeParam, attributes: BTreeMap<String, AcornType>) -> Self {
        Self {
            instance_param,
            attributes,
            conditions: BTreeMap::new(),
            origins: BTreeMap::new(),
            bases: Vec::new(),
            ancestors: Default::default(),
        }
    }

    /// Merge into a provisional interface that is discarded on any error.
    pub(crate) fn inherit(
        &mut self,
        base: Typeclass,
        inherited: &Self,
        source: &dyn ErrorSource,
    ) -> compilation::Result<()> {
        if self.bases.contains(&base) {
            return Err(source.error("duplicate base typeclass"));
        }
        for (name, origin) in &inherited.origins {
            let existing = self
                .origins
                .entry(name.clone())
                .or_insert_with(|| origin.clone());
            if existing != origin {
                return Err(source.error(&format!(
                    "conflicting inherited member '{}' from {} and {}",
                    name, existing.name, origin.name
                )));
            }
        }
        self.ancestors.extend(inherited.ancestors.iter().cloned());
        self.ancestors.insert(base.clone());
        self.bases.push(base);
        Ok(())
    }

    pub(crate) fn record_local_members(&mut self, class: &Typeclass) {
        for name in self.attributes.keys().chain(self.conditions.keys()) {
            self.origins.insert(name.clone(), class.clone());
        }
    }

    /// Strict transitive ancestry. This alone does not establish membership.
    pub fn extends(&self, base: &Typeclass) -> bool {
        self.ancestors.contains(base)
    }

    /// All distinct bases, including transitive ancestors in a diamond.
    pub fn ancestors(&self) -> impl Iterator<Item = &Typeclass> {
        self.ancestors.iter()
    }

    pub fn direct_bases(&self) -> &[Typeclass] {
        &self.bases
    }

    pub fn member_origin(&self, name: &str) -> Option<&Typeclass> {
        self.origins.get(name)
    }
}

#[derive(Clone, Debug, PartialEq)]
struct ConstantDefinition {
    /// The canonical constant value, retaining complete unresolved formal parameters.
    value: PotentialValue,

    /// Only declarations own definitions, constructor metadata, and instance members.
    canonical: bool,

    /// Only staged instance-member admission may authorize an alias as a member.
    checked_instance_alias: bool,

    /// Marked only after the theorem's proof scope has been constructed.
    theorem: bool,

    /// The definition of this constant, if it has one.
    definition: Option<AcornValue>,

    /// If this constant is a constructor, store:
    ///   the type it constructs
    ///   an index of which constructor it is
    ///   how many total constructors there are
    constructor: Option<(AcornType, usize, usize)>,
}

/// Compatibility entry point for exact type checking.
pub fn check_type(
    source: &dyn ErrorSource,
    expected_type: Option<&AcornType>,
    actual_type: &AcornType,
) -> compilation::Result<()> {
    actual_type.check_eq(expected_type, source)
}

fn keys_with_prefix<'a, T>(
    map: &'a BTreeMap<String, T>,
    prefix: &'a str,
) -> impl Iterator<Item = &'a String> {
    map.range(prefix.to_string()..)
        .take_while(move |(key, _)| key.starts_with(prefix))
        .map(|(key, _)| key)
}

/// Coverage data borrowed from a canonical declaration.
pub(crate) struct ConstructorInfo<'a> {
    pub(crate) family: &'a AcornType,
    pub(crate) index: usize,
    pub(crate) total: usize,
}

pub(crate) enum ModuleSpelling<'a> {
    Local(&'a str),
    Library(&'a str),
}

impl BindingMap {
    pub fn new(module: ModuleId) -> Self {
        assert!(module >= FIRST_NORMAL);
        let mut answer = BindingMap {
            module_id: module,
            position: 0,
            name_positions: HashMap::new(),
            instance_member_positions: HashMap::new(),
            numerals_history: vec![],
            hidden_codegen_names: HashSet::new(),
            typeclass_extensions: BTreeMap::new(),
            extensions: BTreeMap::new(),
            typename_to_type: BTreeMap::new(),
            type_to_typename: HashMap::new(),
            datatype_aliases: HashMap::new(),
            typeclass_aliases: HashMap::new(),
            name_to_typeclass: BTreeMap::new(),
            typeclass_definitions: HashMap::new(),
            instance_scopes: HashMap::new(),
            proof_scope: ProofScope::default(),
            imported_instance_members: HashMap::new(),
            imported_inference_prefixes: HashMap::new(),
            definition_ranges: HashMap::new(),
            definition_targets: HashMap::new(),
            documentation: Default::default(),
            declaration_text: Default::default(),
            constant_definitions: HashMap::new(),
            instance_attribute_definitions: HashMap::new(),
            constant_spellings: HashMap::new(),
            member_names: HashMap::new(),
            specialized_names: HashMap::new(),
            unqualified_names: BTreeMap::new(),
            constant_to_alias: HashMap::new(),
            name_to_module: BTreeMap::new(),
            module_to_name: HashMap::new(),
            module_paths: BTreeMap::new(),
            numerals: None,
        };
        answer.add_type_alias("Bool", AcornType::Bool);
        answer
    }

    ////////////////////////////////////////////////////////////////////////////////
    // Simple helper functions.
    ////////////////////////////////////////////////////////////////////////////////

    fn record_name(&mut self, name: &str) {
        self.position += 1;
        self.name_positions.insert(name.to_owned(), self.position);
    }

    pub(crate) fn codegen_position(&self) -> usize {
        self.position
    }

    fn record_constant_name(&mut self, name: &LocalName, spelling: &str) {
        assert!(
            !matches!(name, LocalName::Synthetic(_)),
            "witnesses cannot be declared"
        );
        assert!(!self.constant_spellings.contains_key(spelling));
        self.constant_spellings
            .insert(spelling.to_owned(), name.clone());
        self.record_name(spelling);
        if let LocalName::Attribute(owner, member) = name {
            if let Some(class) = self
                .get_type_for_typename(owner)
                .and_then(PotentialType::base_datatype)
                .filter(|class| class.module_id != self.module_id && class.name == *owner)
                .cloned()
            {
                self.extensions.entry(class).or_default().insert(
                    member.clone(),
                    Extension {
                        owner: self.module_id,
                        position: self.position,
                        via: spelling.to_owned(),
                    },
                );
            }
        }
        if let LocalName::Attribute(owner, member) = name {
            if let Some(class) = self
                .get_typeclass_for_name(owner)
                .filter(|class| class.module_id != self.module_id && class.name == *owner)
                .cloned()
            {
                self.typeclass_extensions.entry(class).or_default().insert(
                    member.clone(),
                    Extension {
                        owner: self.module_id,
                        position: self.position,
                        via: spelling.to_owned(),
                    },
                );
            }
        }
        if !spelling.contains('.') {
            self.unqualified_names.insert(spelling.to_owned(), ());
        }
        let member = match name {
            LocalName::Synthetic(_) => None,
            LocalName::Attribute(owner, member) => Some((owner.clone(), member.clone())),
            LocalName::Specialized(ty, member) => {
                if let AcornType::Data(owner, _) = ty.as_ref() {
                    self.specialized_names
                        .entry(owner.clone())
                        .or_default()
                        .insert(member.clone());
                }
                Some((ty.to_string(), member.clone()))
            }
            LocalName::Instance(class, member, target) => {
                Some((format!("{}.{}", target, class.name), member.clone()))
            }
            // Legacy raw spellings are indexed for presentation only.
            LocalName::Unqualified(raw) => raw
                .rsplit_once('.')
                .map(|(owner, member)| (owner.to_owned(), member.to_owned())),
        };
        if let Some((owner, member)) = member {
            self.member_names
                .entry(owner)
                .or_default()
                .insert(member, ());
        }
    }

    /// Build only when code is actually requested, retaining the selected lexical names.
    pub(crate) fn for_codegen_at(&self, position: usize, scope: &ProofScope) -> Self {
        let mut result = self.clone();
        result.proof_scope = scope.clone();
        result.hidden_codegen_names.extend(
            self.name_positions
                .iter()
                .filter(|(_, p)| **p > position)
                .map(|(name, _)| name.clone()),
        );
        result.name_positions.retain(|_, p| *p <= position);
        let visible = &result.name_positions;
        result
            .typename_to_type
            .retain(|name, _| visible.contains_key(name));
        result
            .name_to_typeclass
            .retain(|name, _| visible.contains_key(name));
        result
            .constant_spellings
            .retain(|name, _| visible.contains_key(name));
        result
            .constant_definitions
            .retain(|name, _| result.constant_spellings.get(&name.to_string()) == Some(name));
        result.instance_attribute_definitions.retain(|name, _| {
            let local = LocalName::instance(&name.typeclass, &name.attribute, &name.datatype.name);
            self.instance_target(&name.datatype.name) == name.datatype
                && result.constant_spellings.get(&local.to_string()) == Some(&local)
        });
        result
            .unqualified_names
            .retain(|name, _| visible.contains_key(name));
        result.member_names.retain(|owner, members| {
            members.retain(|member, _| visible.contains_key(&format!("{}.{}", owner, member)));
            !members.is_empty()
        });
        result
            .name_to_module
            .retain(|name, _| visible.contains_key(name));
        result.imported_instance_members.retain(|key, _| {
            self.instance_member_positions
                .get(key)
                .is_some_and(|p| *p <= position)
        });
        result.typeclass_extensions.retain(|_, members| {
            members.retain(|_, entry| entry.position <= position);
            !members.is_empty()
        });
        result.extensions.retain(|_, members| {
            members.retain(|_, entry| entry.position <= position);
            !members.is_empty()
        });
        result.type_to_typename.clear();
        result.datatype_aliases.clear();
        result.typeclass_aliases.clear();
        result.constant_to_alias.clear();
        result.module_to_name.clear();
        result
            .module_paths
            .retain(|provider, _| scope.imports().contains(provider));
        let mut names = result
            .name_positions
            .iter()
            .map(|(n, p)| (*p, n.clone()))
            .collect::<Vec<_>>();
        names.sort();
        for (_, name) in names {
            if let Some(ty) = result.typename_to_type.get(&name) {
                match ty {
                    PotentialType::Resolved(ty) => {
                        result
                            .type_to_typename
                            .entry(ty.clone())
                            .or_insert_with(|| name.clone());
                        if let AcornType::Data(class, args) = ty {
                            if args.is_empty() {
                                result
                                    .datatype_aliases
                                    .entry(class.clone())
                                    .or_insert_with(|| (0, name.clone()));
                            }
                        }
                    }
                    PotentialType::Unresolved(ty) => {
                        result
                            .datatype_aliases
                            .entry(ty.datatype.clone())
                            .or_insert_with(|| (ty.params.len(), name.clone()));
                    }
                }
            }
            if let Some(class) = result.name_to_typeclass.get(&name) {
                result
                    .typeclass_aliases
                    .entry(class.clone())
                    .or_insert_with(|| name.clone());
            }
            if let Some(info) = result
                .constant_info_by_spelling(&name)
                .filter(|info| !info.canonical)
            {
                let alias = &info.value;
                let canonical = match alias {
                    PotentialValue::Unresolved(c) => Some(c.global_name()),
                    PotentialValue::Resolved(v) => v.simple_constant_name(),
                };
                if let Some(canonical) = canonical {
                    if canonical.module_id != result.module_id {
                        result
                            .constant_to_alias
                            .entry(canonical.clone())
                            .or_insert_with(|| name.clone());
                    }
                }
            }
            // Module spelling intentionally prefers the last visible import alias.
            if let Some(module) = result.name_to_module.get(&name) {
                result.module_to_name.insert(*module, name);
            }
        }
        result
            .imported_inference_prefixes
            .retain(|name, _| scope.imports().contains(&name.module_id));
        result.numerals = self
            .numerals_history
            .iter()
            .rev()
            .find(|(p, _)| *p <= position)
            .map(|(_, class)| class.clone());
        result
    }

    /// Check declarations and imports in all namespaces visible at this position.
    pub fn name_in_use(&self, name: &str) -> bool {
        self.typename_to_type.contains_key(name)
            || self.name_to_typeclass.contains_key(name)
            || self.constant_spellings.contains_key(name)
            || self.name_to_module.contains_key(name)
    }

    /// Availability checks deliberately cover every namespace. Dotted spelling
    /// collisions must be rejected even when structured canonical identities differ.
    pub fn lowercase_name_in_use(&self, name: &str) -> bool {
        self.name_in_use(name)
    }

    pub fn check_local_name_available(
        &self,
        name: &LocalName,
        source: &dyn ErrorSource,
    ) -> compilation::Result<()> {
        if self.local_name_in_use(name) {
            return Err(source.error(&format!("constant name {} is already in use", name)));
        }
        Ok(())
    }

    /// Only the declaring interface can introduce a new member or law.
    pub(crate) fn available_typeclass_member(
        &self,
        owner: &Typeclass,
        token: &Token,
    ) -> compilation::Result<LocalName> {
        if owner.module_id != self.module_id
            || self.get_typeclass_for_name(&owner.name) != Some(owner)
        {
            return Err(token.error("typeclass member belongs to a different interface"));
        }
        let name = LocalName::attribute(&owner.name, token.text());
        self.check_constant_name_available(&name, token)?;
        Ok(name)
    }

    pub fn check_constant_name_available(
        &self,
        name: &LocalName,
        source: &dyn ErrorSource,
    ) -> compilation::Result<()> {
        self.check_local_name_available(name, source)
    }

    pub fn check_unqualified_name_available(
        &self,
        name: &str,
        source: &dyn ErrorSource,
    ) -> compilation::Result<()> {
        if self.name_in_use(name) {
            return Err(source.error(&format!("constant name {} is already in use", name)));
        }
        Ok(())
    }

    pub fn local_name_in_use(&self, name: &LocalName) -> bool {
        match name {
            LocalName::Synthetic(_) => false,
            LocalName::Unqualified(word) => self.name_in_use(word),
            _ => self.stored_info(name).is_some() || self.name_in_use(&name.to_string()),
        }
    }

    pub fn constant_name_in_use(&self, name: &LocalName) -> bool {
        self.local_name_in_use(name)
    }

    pub fn typename_in_use(&self, name: &str) -> bool {
        self.name_in_use(name)
    }

    /// Reject collisions before inserting a type or typeclass into this scope.
    pub fn check_typename_available(
        &self,
        name: &str,
        source: &dyn ErrorSource,
    ) -> compilation::Result<()> {
        if self.typename_in_use(name) {
            return Err(source.error(&format!("typename {} is already in use", name)));
        }
        Ok(())
    }

    /// Reject every collision before changing reverse names or lexical positions.
    fn insert_type_name(&mut self, name: String, potential: PotentialType) {
        assert!(
            !self.name_to_typeclass.contains_key(&name)
                && !self.constant_spellings.contains_key(&name)
                && !self.name_to_module.contains_key(&name),
            "type name {} already bound",
            name
        );
        match self.typename_to_type.entry(name.clone()) {
            std::collections::btree_map::Entry::Vacant(entry) => {
                entry.insert(potential.clone());
            }
            std::collections::btree_map::Entry::Occupied(entry) => {
                panic!("type name {} already bound", entry.key());
            }
        }
        self.record_name(&name);
        if let PotentialType::Resolved(acorn_type) = potential {
            self.type_to_typename.entry(acorn_type).or_insert(name);
        }
    }

    /// A generic declaration is not a usable type until all ordered actuals are supplied.
    pub fn add_potential_type(&mut self, name: &str, num_params: usize) -> PotentialType {
        self.add_type_family(
            name,
            (0..num_params)
                .map(|i| TypeParam::unconstrained(&format!("T{}", i)))
                .collect(),
        )
    }

    /// Retain complete ordered bounds separately from preferred family spelling.
    pub fn add_type_family(&mut self, name: &str, params: Vec<TypeParam>) -> PotentialType {
        if params.is_empty() {
            return PotentialType::Resolved(self.add_data_type(name));
        }
        let potential = PotentialType::Unresolved(UnresolvedType {
            datatype: Datatype::new(self.module_id, name.into()),
            params,
        });
        self.insert_type_name(name.to_string(), potential.clone());
        potential
    }

    /// The visible spelling of a resolved type, including imported aliases.
    pub(crate) fn typename_for_type(&self, ty: &AcornType) -> Option<&str> {
        self.type_to_typename.get(ty).map(String::as_str)
    }

    /// Look up a type name, including families that still require arguments.
    pub(crate) fn typeclasses(&self) -> impl Iterator<Item = &Typeclass> {
        self.name_to_typeclass
            .iter()
            .filter_map(|(name, class)| (&class.name == name).then_some(class))
    }

    pub(crate) fn typeclass_extension_names(
        &self,
        class: &Typeclass,
    ) -> impl Iterator<Item = &str> {
        self.typeclass_extensions
            .get(class)
            .into_iter()
            .flat_map(|members| members.keys().map(String::as_str))
    }

    /// Canonical datatype names visible in this environment, excluding aliases and built-ins.
    pub(crate) fn datatypes(&self) -> impl Iterator<Item = &Datatype> {
        self.typename_to_type
            .iter()
            .filter_map(|(name, ty)| ty.base_datatype().filter(|data| &data.name == name))
    }

    /// Direct declarations in this module, excluding typeclass instances.
    pub(crate) fn declared_members(&self, owner: &str) -> impl Iterator<Item = &str> {
        self.member_names
            .get(owner)
            .into_iter()
            .flat_map(|names| names.keys().map(String::as_str))
    }

    pub fn get_type_for_typename(&self, name: &str) -> Option<&PotentialType> {
        self.typename_to_type.get(name)
    }

    pub fn get_potential_type_for_name(&self, name: &str) -> Option<&PotentialType> {
        self.get_type_for_typename(name)
    }

    /// Adds a new data type to the binding map.
    /// Panics if the name is already bound.
    pub fn add_data_type(&mut self, name: &str) -> AcornType {
        let data_type = AcornType::Data(Datatype::new(self.module_id, name.to_string()), vec![]);
        self.insert_type_name(name.to_string(), PotentialType::Resolved(data_type.clone()));
        data_type
    }

    /// Introduce a fixed but otherwise unknown type within a proof scope.
    pub fn add_arbitrary_type(&mut self, name: &str) -> AcornType {
        self.add_arbitrary_type_param(TypeParam::unconstrained(name))
    }

    /// Preserve the defining class identity while introducing a scoped instance parameter.
    pub fn add_arbitrary_type_with_class(
        &mut self,
        name: &str,
        typeclass: Option<&Typeclass>,
    ) -> AcornType {
        self.add_arbitrary_type_param(TypeParam {
            name: name.to_string(),
            typeclass: typeclass.cloned(),
        })
    }

    /// Introduce a complete descriptor without reconstructing its canonical class bound.
    /// Panics if the name is already bound, like the compatibility constructors above.
    pub fn add_arbitrary_type_param(&mut self, param: TypeParam) -> AcornType {
        let name = param.name.clone();
        let arbitrary = AcornType::Arbitrary(param);
        self.insert_type_name(name, PotentialType::Resolved(arbitrary.clone()));
        arbitrary
    }

    /// Adds a new type name that's an alias for an existing type
    pub fn add_type_alias(&mut self, name: &str, acorn_type: AcornType) {
        let family = match &acorn_type {
            AcornType::Data(class, args) if args.is_empty() => Some(class.clone()),
            _ => None,
        };
        self.insert_type_name(name.to_owned(), PotentialType::Resolved(acorn_type));
        if let Some(class) = family {
            self.datatype_aliases
                .entry(class)
                .or_insert_with(|| (0, name.to_owned()));
        }
    }

    /// Add a name for a complete type or an unspecialized generic family.
    pub fn add_potential_type_alias(&mut self, name: &str, potential: PotentialType) {
        match potential {
            PotentialType::Resolved(t) => self.add_type_alias(name, t),
            PotentialType::Unresolved(t) => {
                assert!(!self.name_in_use(name), "type alias {} already bound", name);
                self.record_name(name);
                self.datatype_aliases
                    .entry(t.datatype.clone())
                    .or_insert_with(|| (t.params.len(), name.to_owned()));
                self.typename_to_type
                    .insert(name.to_string(), PotentialType::Unresolved(t));
            }
        }
    }

    fn add_type_variable(&mut self, name: &str, typeclass: Option<Typeclass>) {
        assert!(
            !self.name_in_use(name),
            "type variable {} already bound",
            name
        );
        self.insert_type_name(
            name.to_string(),
            PotentialType::Resolved(AcornType::Variable(crate::acorn_type::TypeParam {
                name: name.to_string(),
                typeclass: typeclass,
            })),
        );
    }

    pub fn add_typeclass(&mut self, name: &str, typeclass: Typeclass) {
        assert!(
            !self.typename_to_type.contains_key(name)
                && !self.constant_spellings.contains_key(name)
                && !self.name_to_module.contains_key(name),
            "name {} already bound",
            name
        );
        match self.name_to_typeclass.entry(name.to_string()) {
            std::collections::btree_map::Entry::Vacant(entry) => {
                entry.insert(typeclass.clone());
            }
            std::collections::btree_map::Entry::Occupied(entry) => {
                panic!("typeclass name {} already bound", entry.key());
            }
        }
        self.record_name(name);
        self.typeclass_aliases
            .entry(typeclass.clone())
            .or_insert_with(|| name.to_owned());
    }

    /// Reserve a new local interface separately from importing an existing name.
    pub(crate) fn declare_typeclass(&mut self, name: &Token) -> compilation::Result<Typeclass> {
        self.check_typename_available(name.text(), name)?;
        let class = Typeclass {
            module_id: self.module_id,
            name: name.text().to_owned(),
        };
        self.add_typeclass(name.text(), class.clone());
        Ok(class)
    }

    /// Give a staged declaration access to its parents while checking laws.
    pub(crate) fn stage_typeclass_bases(&mut self, class: &Typeclass, info: &TypeclassInfo) {
        self.proof_scope.record_bases(class, &info.ancestors);
        if !info.bases.is_empty() {
            assert!(self
                .typeclass_definitions
                .insert(class.clone(), info.clone())
                .is_none());
        }
    }

    pub(crate) fn add_typeclass_info(&mut self, class: Typeclass, info: TypeclassInfo) {
        assert_eq!(class.module_id, self.module_id);
        assert_eq!(info.instance_param.typeclass.as_ref(), Some(&class));
        let staged = self.typeclass_definitions.insert(class, info);
        debug_assert!(staged.is_none_or(|previous| !previous.bases.is_empty()));
    }

    /// Match the declaring interface in the exact scope used to render a proof.
    /// Imported bounds can have visible ancestry without a local definition.
    pub(crate) fn bound_member<'a>(
        &self,
        bound: &Typeclass,
        name: &'a GlobalName,
    ) -> Option<&'a str> {
        let (module, owner, member) = name.attribute_parts()?;
        let matches = |class: &Typeclass| {
            class.name == owner
                && self
                    .typeclass_extension_owner(class, member)
                    .unwrap_or(class.module_id)
                    == module
        };
        if matches(bound) {
            return Some(member);
        }
        let ancestors = self.proof_scope().ancestors.get(bound)?;
        if let Some(origin) = self.typeclass_attribute_owner(bound, member) {
            return (matches(origin) && ancestors.contains(origin)).then_some(member);
        }
        ancestors.iter().any(matches).then_some(member)
    }

    /// A qualified call can infer its type argument from an imported
    /// signature without turning the call into a receiver expression.
    pub(crate) fn can_infer_qualified_member(&self, data: &Datatype, name: &GlobalName) -> bool {
        let Some((_, _, member)) = name.attribute_parts() else {
            return false;
        };
        data.module_id == self.module_id
            && self.imported_inference_prefixes.contains_key(name)
            && self.extension_owner(data, member).is_none()
            && self
                .stored_info(&LocalName::attribute(&data.name, member))
                .is_none()
    }

    /// Shorten a specialized class member only when this scope can prove
    /// that concrete lookup selects exactly the same declaration.
    pub(crate) fn concrete_member<'a>(
        &self,
        receiver: &AcornType,
        name: &'a GlobalName,
    ) -> Option<&'a str> {
        let AcornType::Data(data, args) = receiver else {
            return None;
        };
        let (_, _, member) = name.attribute_parts()?;
        // Foreign native declarations are absent from the local inventory.
        if !args.is_empty()
            || data.module_id != self.module_id
            || self.extension_owner(data, member).is_some()
            || self
                .stored_info(&LocalName::attribute(&data.name, member))
                .is_some()
        {
            return None;
        }
        let scope = self.proof_scope();
        let mut matched = false;
        for key in scope.implementations.keys().filter(|key| &key.data == data) {
            if !scope.has_class_membership(data, &key.class) {
                continue;
            }
            let bases = scope.ancestors.get(&key.class).into_iter().flatten();
            for class in std::iter::once(&key.class).chain(bases) {
                let owner = self
                    .typeclass_extension_owner(class, member)
                    .unwrap_or(class.module_id);
                if owner != self.module_id {
                    return None;
                }
                let local = LocalName::attribute(&class.name, member);
                if self.stored_info(&local).is_some() {
                    if name.module_id != owner || name.local_name != local {
                        return None;
                    }
                    matched = true;
                }
            }
        }
        matched.then_some(member)
    }

    pub(crate) fn typeclass_attribute_owner(
        &self,
        class: &Typeclass,
        member: &str,
    ) -> Option<&Typeclass> {
        self.get_typeclass_info(class)?.member_origin(member)
    }

    pub fn get_typeclass_info(&self, class: &Typeclass) -> Option<&TypeclassInfo> {
        self.typeclass_definitions.get(class)
    }

    /// Resolve a local spelling to its defining typeclass, including imported aliases.
    pub fn get_typeclass_for_name(&self, name: &str) -> Option<&Typeclass> {
        self.name_to_typeclass.get(name)
    }

    pub fn get_name_for_typeclass(&self, typeclass: &Typeclass) -> Option<&str> {
        self.typeclass_aliases
            .get(typeclass)
            .map(String::as_str)
            .filter(|name| self.get_typeclass_for_name(name) == Some(typeclass))
    }

    /// Specialize the defining module's explicit class metadata for preparation.
    /// This does not grant public class-member application or bound membership.
    pub(crate) fn instance_member_types(
        &self,
        class: &Typeclass,
        target: &AcornType,
    ) -> Option<BTreeMap<String, AcornType>> {
        let info = self.get_typeclass_info(class)?;
        if class.module_id != self.module_id
            || self.get_typeclass_for_name(&class.name) != Some(class)
            || info.instance_param.typeclass.as_ref() != Some(class)
        {
            return None;
        }
        let substitution = [(info.instance_param.name.clone(), target.clone())];
        Some(
            info.attributes
                .iter()
                .map(|(name, member_type)| (name.clone(), member_type.instantiate(&substitution)))
                .collect(),
        )
    }

    /// Check both sides of an instance member relationship against the complete
    /// canonical class descriptor. This does not publish membership or a fact.
    pub(crate) fn check_instance_attribute(
        &self,
        owner: &BindingMap,
        class: &Typeclass,
        target: &AcornType,
        member: &str,
        source: &dyn ErrorSource,
    ) -> compilation::Result<(AcornValue, AcornValue)> {
        let info = owner
            .get_typeclass_info(class)
            .ok_or_else(|| source.error("invalid typeclass member metadata"))?;
        if owner.module_id != class.module_id
            || owner.get_typeclass_for_name(&class.name) != Some(class)
            || info.instance_param.typeclass.as_ref() != Some(class)
        {
            return Err(source.error("invalid canonical typeclass metadata"));
        }
        let generic_name = GlobalName::typeclass_attribute(class, member);
        let template_type = info
            .attributes
            .get(member)
            .ok_or_else(|| source.error("invalid canonical class member metadata"))?;
        let Some(PotentialValue::Unresolved(declaration)) = owner
            .canonical_info(&generic_name)
            .map(|entry| &entry.value)
        else {
            return Err(source.error("invalid canonical class member metadata"));
        };
        if declaration.params.as_slice() != std::slice::from_ref(&info.instance_param)
            || &declaration.generic_type != template_type
        {
            return Err(source.error("invalid canonical class member metadata"));
        }
        let AcornType::Data(target_datatype, actuals) = target else {
            return Err(source.error("instance target must be a concrete data type"));
        };
        if !actuals.is_empty() {
            return Err(source.error("instance target cannot have type arguments"));
        }
        let key = InstanceName {
            typeclass: class.clone(),
            attribute: member.to_owned(),
            datatype: target_datatype.clone(),
        };
        let expected =
            template_type.instantiate(&[(info.instance_param.name.clone(), target.clone())]);
        // Membership is still provisional. Only the checked implementation
        // record for this concrete target may supply the bridge.
        let implementation = self
            .instance_attribute_definitions
            .get(&key)
            .filter(|entry| entry.canonical || entry.checked_instance_alias)
            .and_then(|entry| match &entry.value {
                PotentialValue::Resolved(value) if value.get_type() == expected => Some(value),
                _ => None,
            })
            .ok_or_else(|| {
                source.error(&format!(
                    "instance member '{}' must have type {}",
                    member, expected
                ))
            })?;
        implementation
            .validate()
            .map_err(|error| source.error(&error))?;
        let generic = AcornValue::instance_constant_named(key, expected);
        generic.validate().map_err(|error| source.error(&error))?;
        Ok((generic, implementation.clone()))
    }

    pub(crate) fn instance_scope(&self, target: &str, class: &Typeclass) -> Option<&str> {
        self.instance_scopes
            .get(&(target.to_string(), class.clone()))
            .map(String::as_str)
    }

    pub(crate) fn instance_scope_in_use(&self, scope: &str) -> bool {
        self.instance_scopes.values().any(|value| value == scope)
    }

    pub fn proof_scope(&self) -> &ProofScope {
        &self.proof_scope
    }

    pub(crate) fn deny_instance(&mut self, module: ModuleId, name: &str, class: &Typeclass) {
        self.proof_scope.deny_instance(module, name, class);
    }

    fn instance_target(&self, target: &str) -> Datatype {
        match self.get_type_for_name(target) {
            Some(AcornType::Data(class, args)) if class.name == target && args.is_empty() => {
                class.clone()
            }
            // Low-level declaration records can precede the local type binding.
            _ => Datatype::new(self.module_id, target.to_owned()),
        }
    }

    pub(crate) fn add_instance_scope(&mut self, target: &str, class: Typeclass, scope: String) {
        let data = self.instance_target(target);
        self.proof_scope
            .record_implementation(data, &class, self.module_id);
        assert!(!self.instance_scope_in_use(&scope));
        assert!(self
            .instance_scopes
            .insert((target.to_string(), class), scope)
            .is_none());
    }

    /// Exact inserted key for compatibility and declaration-position bookkeeping only.
    pub(crate) fn stored_constant_name(&self, spelling: &str) -> Option<&LocalName> {
        self.constant_spellings.get(spelling)
    }

    fn instance_key(&self, name: &LocalName) -> Option<InstanceName> {
        let LocalName::Instance(class, member, target) = name else {
            return None;
        };
        Some(InstanceName {
            typeclass: class.clone(),
            attribute: member.clone(),
            datatype: self.instance_target(target),
        })
    }

    fn stored_info(&self, name: &LocalName) -> Option<&ConstantDefinition> {
        if matches!(name, LocalName::Synthetic(_)) {
            return None;
        }
        if let Some(key) = self.instance_key(name) {
            self.instance_attribute_definitions.get(&key)
        } else {
            self.constant_definitions.get(name)
        }
    }

    fn stored_value(&self, name: &LocalName) -> Option<&PotentialValue> {
        self.stored_info(name).map(|info| &info.value)
    }

    fn update_stored_info(
        &mut self,
        name: &LocalName,
        update: impl FnOnce(&mut ConstantDefinition),
    ) {
        let info = if let Some(key) = self.instance_key(name) {
            self.instance_attribute_definitions.get_mut(&key)
        } else {
            self.constant_definitions.get_mut(name)
        };
        update(info.expect("stored constant metadata"));
    }

    fn constant_info_by_spelling(&self, spelling: &str) -> Option<&ConstantDefinition> {
        self.stored_info(self.stored_constant_name(spelling)?)
    }

    /// Look up a constant without treating a pending generic declaration as a proof value.
    /// The result retains either a resolved value or the complete pending declaration.
    pub fn get_constant_value(&self, name: &str) -> Option<PotentialValue> {
        self.stored_value(self.stored_constant_name(name)?).cloned()
    }

    /// Resolve a declaration in its own module. A visible alias may still
    /// carry a value whose canonical definition belongs to another module.
    pub(crate) fn declared_value(&self, name: &GlobalName) -> Option<&PotentialValue> {
        if name.declaring_module() != self.module_id {
            return None;
        }
        self.value_ref(&name.local_name)
    }

    /// Structured instance names are looked up through their canonical owner.
    /// A coincidentally identical display string cannot establish an instance.
    pub fn get_constant_value_named(&self, name: &LocalName) -> Option<PotentialValue> {
        self.value_ref(name).cloned()
    }

    fn value_ref(&self, name: &LocalName) -> Option<&PotentialValue> {
        match name {
            LocalName::Synthetic(_) => return None,
            LocalName::Unqualified(name) if name.contains('.') => return None,
            LocalName::Attribute(owner, member) if owner.contains('.') || member.contains('.') => {
                return None
            }
            LocalName::Instance(class, _, target) => {
                self.instance_scope(target, class)?;
                let info = self.stored_info(name)?;
                let value = &info.value;
                let expected = GlobalName::new(self.module_id, name.clone());
                let declared = info.canonical && Self::value_name(value) == Some(&expected);
                let checked_alias = info.checked_instance_alias;
                return (declared || checked_alias).then_some(value);
            }
            _ => {}
        }
        let info = self.stored_info(name)?;
        if info.canonical
            && !matches!(Self::value_name(&info.value), Some(owner)
            if owner.declaring_module() == self.module_id && &owner.local_name == name)
        {
            return None;
        }
        Some(&info.value)
    }

    /// Return metadata only when the stored value owns the requested declaration.
    fn canonical_info(&self, name: &GlobalName) -> Option<&ConstantDefinition> {
        if name.declaring_module() != self.module_id {
            return None;
        }
        self.stored_info(&name.local_name)
            .filter(|info| info.canonical && Self::value_name(&info.value) == Some(name))
    }

    pub(crate) fn canonical_name_matches(&self, name: &GlobalName) -> bool {
        self.canonical_info(name).is_some()
    }

    fn value_name(value: &PotentialValue) -> Option<&GlobalName> {
        match value {
            PotentialValue::Unresolved(value) => Some(value.global_name()),
            PotentialValue::Resolved(value) => value.constant_name(),
        }
    }

    /// Bare tokens can only denote an unqualified declaration in this scope.
    pub(crate) fn checked_identifier(
        &self,
        spelling: &str,
        source: &dyn ErrorSource,
    ) -> compilation::Result<PotentialValue> {
        if let Some(name @ LocalName::Unqualified(_)) = self.stored_constant_name(spelling) {
            return self.checked_constant_value(name, source);
        }
        Err(source.error(&format!("unknown identifier '{}'", spelling)))
    }

    /// Admission callers report absence at the requesting source location, while
    /// genuine probes may continue to use the Option-returning lookups.
    pub fn checked_constant_value(
        &self,
        name: &LocalName,
        source: &dyn ErrorSource,
    ) -> compilation::Result<PotentialValue> {
        self.get_constant_value_named(name).ok_or_else(|| {
            let kind = if name.is_qualified() {
                "attribute"
            } else {
                "identifier"
            };
            source.error(&format!("unknown {} '{}'", kind, name))
        })
    }

    /// Gets the type for an identifier, not for a type name.
    /// E.g. if let x: Nat = 0, then get_type("x") will give you Nat.
    pub fn get_type_for_constant_name(&self, name: &str) -> Option<AcornType> {
        self.constant_info_by_spelling(name)
            .map(|info| info.value.get_type())
    }

    pub fn get_type_for_identifier(&self, identifier: &str) -> Option<AcornType> {
        self.get_type_for_constant_name(identifier)
    }

    pub fn unresolved_params(&self, identifier: &str) -> Vec<TypeParam> {
        match self.constant_info_by_spelling(identifier) {
            Some(info) if info.canonical => info.value.unresolved_params().to_vec(),
            _ => vec![],
        }
    }

    pub fn get_params(&self, identifier: &str) -> Vec<TypeParam> {
        self.unresolved_params(identifier)
    }

    /// Gets the type for a type name, not for an identifier.
    /// Return a usable type only when the name is already fully resolved.
    pub fn get_type_for_name(&self, type_name: &str) -> Option<&AcornType> {
        match self.get_type_for_typename(type_name) {
            Some(PotentialType::Resolved(t)) => Some(t),
            _ => None,
        }
    }

    pub fn has_typename(&self, type_name: &str) -> bool {
        self.typename_to_type.contains_key(type_name)
    }

    pub fn has_type_name(&self, type_name: &str) -> bool {
        self.has_typename(type_name)
    }

    pub fn has_constant_name(&self, name: &str) -> bool {
        self.constant_spellings.contains_key(name)
    }

    pub fn has_identifier(&self, identifier: &str) -> bool {
        self.has_constant_name(identifier)
    }

    pub(crate) fn record_declaration(&mut self, name: LocalName, text: String) {
        std::sync::Arc::make_mut(&mut self.declaration_text).insert(name, text.into());
    }

    /// The printed source of a checked declaration in this scope.
    pub fn declaration_text(&self, name: &LocalName) -> Option<&str> {
        self.declaration_text.get(name).map(AsRef::as_ref)
    }

    pub(crate) fn document(&mut self, name: LocalName, text: String) {
        if !text.is_empty() {
            std::sync::Arc::make_mut(&mut self.documentation).insert(name, text.into());
        }
    }

    pub fn get_definition_range(&self, name: &LocalName) -> Option<&Range> {
        self.definition_targets
            .get(name)
            .or_else(|| self.definition_ranges.get(name))
    }

    pub(crate) fn documentation(&self, name: &LocalName) -> Option<&str> {
        self.documentation.get(name).map(AsRef::as_ref)
    }

    /// Returns the defined value, if there is a defined value.
    /// If there isn't, returns None.
    pub fn get_definition(&self, name: &str) -> Option<&AcornValue> {
        self.get_definition_named(self.stored_constant_name(name)?)
    }

    /// Check local references by canonical identity. Imported names can have
    /// the same spelling as a local definition with different parameters.
    pub(crate) fn validate_references(&self, value: &AcornValue) -> Result<(), String> {
        self.validate_references_in(value, None)
    }

    // Before publication the recursive name is visible only in its own body.
    pub(crate) fn validate_references_in(
        &self,
        value: &AcornValue,
        pending: Option<(&LocalName, &[TypeParam], &AcornType)>,
    ) -> Result<(), String> {
        let mut result = Ok(());
        value.for_each_constant(&mut |reference| {
            if result.is_err() || reference.name.declaring_module() != self.module_id {
                return;
            }
            let (params, signature) = if let Some((_, formals, signature)) =
                pending.filter(|(name, _, _)| *name == &reference.name.local_name)
            {
                (formals, Some(signature))
            } else {
                let Some(info) = self.stored_info(&reference.name.local_name) else {
                    return;
                };
                if !info.canonical || Self::value_name(&info.value) != Some(&reference.name) {
                    return;
                }
                match &info.value {
                    PotentialValue::Unresolved(head) => {
                        (head.params.as_slice(), Some(&head.generic_type))
                    }
                    PotentialValue::Resolved(_) => (&[][..], None),
                }
            };
            if params.len() != reference.params.len() {
                result = Err(format!(
                    "{} expects {} type arguments, found {}",
                    reference.name,
                    params.len(),
                    reference.params.len()
                ));
                return;
            }
            if let Some(signature) = signature {
                let actuals: Vec<_> = params
                    .iter()
                    .zip(&reference.params)
                    .map(|(p, t)| (p.name.clone(), t.clone()))
                    .collect();
                let expected = signature.instantiate(&actuals);
                if reference.instance_type != expected {
                    result = Err(format!(
                        "{} has inconsistent type arguments, expected {}, found {}",
                        reference.name, expected, reference.instance_type
                    ));
                }
            }
        });
        result
    }

    /// A prepared definition needs its own value even before instance publication.
    pub(crate) fn definition_entry(
        &self,
        name: &LocalName,
    ) -> Option<(&PotentialValue, &AcornValue)> {
        let info = self.stored_info(name)?;
        let owner = Self::value_name(&info.value)?;
        if !info.canonical
            || owner.declaring_module() != self.module_id
            || &owner.local_name != name
        {
            return None;
        }
        Some((&info.value, info.definition.as_ref()?))
    }

    /// Read definition metadata only for this exact canonical declaration identity.
    /// Prepared instance definitions do not require published membership here.
    pub fn get_definition_named(&self, name: &LocalName) -> Option<&AcornValue> {
        self.definition_entry(name)
            .map(|(_, definition)| definition)
    }

    /// Returns the defined value and its parameters in declaration order.
    pub fn get_definition_and_params(&self, name: &str) -> Option<(&AcornValue, &[TypeParam])> {
        self.get_definition_and_params_named(self.stored_constant_name(name)?)
    }

    /// Read the complete declared formal order together with the canonical definition.
    pub fn get_definition_and_params_named(
        &self,
        name: &LocalName,
    ) -> Option<(&AcornValue, &[TypeParam])> {
        let (value, definition) = self.definition_entry(name)?;
        Some((definition, value.unresolved_params()))
    }

    /// All other modules that we directly depend on, besides this one.
    /// Record each provider once, including imports without a module alias.
    pub fn direct_dependencies(&self) -> Vec<ModuleId> {
        let mut deps = self.proof_scope.imports().to_vec();
        deps.sort_by_key(|id| {
            self.module_paths
                .get(id)
                .and_then(|paths| paths.get(id))
                .map(AsRef::<str>::as_ref)
                .or_else(|| self.module_name(*id))
        });
        deps
    }

    pub fn set_default(&mut self, module: ModuleId, type_name: String) {
        self.set_numerals(Datatype::new(module, type_name));
    }

    pub fn set_numerals(&mut self, datatype: Datatype) {
        self.position += 1;
        self.numerals_history
            .push((self.position, datatype.clone()));
        self.numerals = Some(datatype);
    }

    /// Adds a constant.
    /// This can also add members, by providing a name like "Foo.bar".
    pub fn add_constant(
        &mut self,
        name: &str,
        params: Vec<TypeParam>,
        constant_type: AcornType,
        definition: Option<AcornValue>,
        constructor: Option<(AcornType, usize, usize)>,
    ) {
        self.add_constant_named(
            LocalName::from_legacy(name),
            params,
            constant_type,
            definition,
            constructor,
        );
    }

    /// Block parameters have no standalone statement to use as a declaration.
    pub(crate) fn bind_parameter(&mut self, name: &str, ty: AcornType) -> &PotentialValue {
        let signature = format!("{name}: {ty}");
        self.add_unqualified_constant(name, vec![], ty, None, signature)
    }

    /// Bind a bare declaration without interpreting punctuation as a member path.
    pub(crate) fn add_unqualified_constant(
        &mut self,
        name: &str,
        params: Vec<TypeParam>,
        ty: AcornType,
        definition: Option<AcornValue>,
        source: String,
    ) -> &PotentialValue {
        self.record_declaration(LocalName::unqualified(name), source);
        self.insert_declaration(
            GlobalName::unqualified(self.module_id, name.to_owned()),
            params,
            ty,
            definition,
            None,
        )
    }

    /// Generated members belong to the data family declared in this module.
    pub(crate) fn add_datatype_attribute(
        &mut self,
        owner: &Datatype,
        member: &str,
        params: Vec<TypeParam>,
        ty: AcornType,
        definition: Option<AcornValue>,
        constructor: Option<(AcornType, usize, usize)>,
    ) -> &PotentialValue {
        assert_eq!(owner.module_id, self.module_id);
        let key = LocalName::attribute(&owner.name, member);
        let signature = format!("{key}: {ty}");
        self.record_declaration(key, signature);
        self.insert_declaration(
            GlobalName::datatype_attribute(self.module_id, owner, member),
            params,
            ty,
            definition,
            constructor,
        )
    }

    /// Typeclass members are declared with the interface's representative parameter.
    pub(crate) fn add_typeclass_attribute(
        &mut self,
        owner: &Typeclass,
        member: &str,
        param: &TypeParam,
        ty: AcornType,
        definition: Option<AcornValue>,
        source: String,
    ) {
        assert_eq!(owner.module_id, self.module_id);
        assert_eq!(param.typeclass.as_ref(), Some(owner));
        self.insert_declaration(
            GlobalName::typeclass_attribute(owner, member),
            vec![param.clone()],
            ty,
            definition,
            None,
        );
        self.record_declaration(LocalName::attribute(&owner.name, member), source);
    }

    /// Structured declaration names do not by themselves grant instance membership.
    pub fn add_constant_named(
        &mut self,
        name: impl Into<LocalName>,
        params: Vec<TypeParam>,
        constant_type: AcornType,
        definition: Option<AcornValue>,
        constructor: Option<(AcornType, usize, usize)>,
    ) {
        self.insert_declaration(
            GlobalName::new(self.module_id, name.into()),
            params,
            constant_type,
            definition,
            constructor,
        );
    }

    /// Return an independent value only when the caller needs the inserted declaration.
    pub fn add_constant_value(
        &mut self,
        name: impl Into<LocalName>,
        params: Vec<TypeParam>,
        constant_type: AcornType,
        definition: Option<AcornValue>,
        constructor: Option<(AcornType, usize, usize)>,
    ) -> PotentialValue {
        self.insert_declaration(
            GlobalName::new(self.module_id, name.into()),
            params,
            constant_type,
            definition,
            constructor,
        )
        .clone()
    }

    /// Install an owned declaration only in the module introducing it.
    pub(crate) fn insert_declaration(
        &mut self,
        global_name: GlobalName,
        params: Vec<TypeParam>,
        constant_type: AcornType,
        definition: Option<AcornValue>,
        constructor: Option<(AcornType, usize, usize)>,
    ) -> &PotentialValue {
        assert_eq!(global_name.declaring_module(), self.module_id);
        let local_name = global_name.local_name.clone();
        let string_name = local_name.to_string();
        let name = string_name.as_str();
        if self.name_in_use(name) {
            panic!("constant name {} already bound", name);
        }
        if let Some(value) = &definition {
            value.validate().unwrap_or_else(|error| {
                panic!("invalid definition for constant {}: {}", name, error)
            });
        }
        if params.is_empty() {
            assert!(
                !constant_type.has_generic(),
                "generic constant type needs declared parameters"
            );
            assert!(
                !definition.as_ref().is_some_and(AcornValue::has_generic),
                "generic definition needs declared parameters"
            );
        } else {
            assert!(
                !constant_type.has_arbitrary(),
                "generic constant type cannot capture arbitrary types in {name}"
            );
            assert!(
                !definition.as_ref().is_some_and(AcornValue::has_arbitrary),
                "generic definition cannot capture arbitrary types in {name}"
            );
        }
        self.record_constant_name(&local_name, name);
        let value = PotentialValue::constant_named(global_name, constant_type, params);

        let info = ConstantDefinition {
            value,
            canonical: true,
            checked_instance_alias: false,
            theorem: false,
            definition,
            constructor,
        };
        if let Some(key) = self.instance_key(&local_name) {
            &self
                .instance_attribute_definitions
                .entry(key)
                .or_insert(info)
                .value
        } else {
            &self
                .constant_definitions
                .entry(local_name)
                .or_insert(info)
                .value
        }
    }

    /// Adds a local alias for an already-existing constant.
    pub fn add_alias(
        &mut self,
        name: &str,
        canonical_module: ModuleId,
        canonical_name: String,
        value: PotentialValue,
    ) {
        self.add_alias_named(
            &LocalName::from_legacy(name),
            GlobalName::new(canonical_module, LocalName::from_legacy(&canonical_name)),
            value,
        );
    }

    /// Aliases carry canonical identity for naming, never declaration or instance authority.
    pub fn add_alias_named(
        &mut self,
        alias: &LocalName,
        canonical: GlobalName,
        value: PotentialValue,
    ) {
        let spelling = alias.to_string();
        if self.name_in_use(&spelling) {
            panic!("cannot alias name {} because it is already bound", spelling);
        }
        self.record_constant_name(alias, &spelling);
        if !canonical.is_internal() && canonical.declaring_module() != self.module_id {
            // Prefer this alias locally to using the qualified, canonical name
            self.constant_to_alias.entry(canonical).or_insert(spelling);
        }
        let info = ConstantDefinition {
            value,
            canonical: false,
            checked_instance_alias: false,
            theorem: false,
            definition: None,
            constructor: None,
        };
        if let Some(key) = self.instance_key(alias) {
            self.instance_attribute_definitions.insert(key, info);
        } else {
            self.constant_definitions.insert(alias.clone(), info);
        }
    }

    /// Called only after the staged instance member's declared type has been checked.
    /// General aliases, including typed aliases, cannot grant member ownership.
    pub(crate) fn add_checked_instance_alias(
        &mut self,
        local_name: &LocalName,
        canonical_name: GlobalName,
        value: PotentialValue,
    ) {
        assert!(matches!(local_name, LocalName::Instance(..)));
        assert_ne!(
            canonical_name,
            GlobalName::new(self.module_id, local_name.clone())
        );
        self.add_alias_named(local_name, canonical_name, value);
        self.update_stored_info(local_name, |info| info.checked_instance_alias = true);
    }

    pub fn is_constant(&self, name: &str) -> bool {
        self.constant_info_by_spelling(name)
            .is_some_and(|info| info.canonical)
    }

    pub fn mark_as_theorem(&mut self, name: &str) {
        let name = self
            .stored_constant_name(name)
            .expect("only a stored declaration can be marked as a theorem")
            .clone();
        self.mark_as_theorem_named(&name);
    }

    /// Mark the exact stored identity without resolving a display spelling.
    pub fn mark_as_theorem_named(&mut self, name: &LocalName) {
        self.update_stored_info(name, |info| info.theorem = true);
    }

    pub fn is_theorem(&self, name: &str) -> bool {
        self.constant_info_by_spelling(name)
            .is_some_and(|info| info.theorem)
    }

    pub fn is_theorem_named(&self, name: &LocalName) -> bool {
        self.canonical_name_matches(&GlobalName::new(self.module_id, name.clone()))
            && self.stored_info(name).is_some_and(|info| info.theorem)
    }

    /// Data types that come from type parameters get removed when they go out of scope.
    pub fn remove_data_type(&mut self, name: &str) {
        self.name_positions.remove(name);
        match self.typename_to_type.remove(name) {
            Some(PotentialType::Resolved(t)) => {
                self.type_to_typename.remove(&t);
            }
            Some(PotentialType::Unresolved(_)) => {}
            None => panic!("removing data type {} which is already not present", name),
        }
    }

    pub fn import_module(&mut self, name: &str, module: ModuleId) {
        if self.name_in_use(name) {
            panic!("module name {} already bound", name);
        }
        self.record_name(name);
        self.name_to_module.insert(name.to_string(), module);
        self.module_to_name.insert(module, name.to_string());
        self.proof_scope.import(module);
    }

    pub(crate) fn import_named_module(&mut self, local: &str, path: String, owner: &Self) {
        self.import_module(local, owner.module_id());
        self.import_dependency(path, owner);
    }

    /// Expose the source path for generated code independently of local spellings.
    pub(crate) fn import_dependency(&mut self, path: String, owner: &Self) {
        let id = owner.module_id();
        self.proof_scope.import(id);
        // A diamond exposes the same canonical path through each direct provider.
        // Keep providers separate so pruning a later import preserves earlier paths.
        let mut paths = HashMap::new();
        for inherited in owner.module_paths.values() {
            for (&module, path) in inherited.iter() {
                paths.entry(module).or_insert_with(|| Arc::clone(path));
            }
        }
        paths.insert(id, Arc::from(path));
        self.module_paths.insert(id, Arc::new(paths));
    }

    fn module_path(&self, id: ModuleId) -> Option<&str> {
        self.module_paths
            .values()
            .find_map(|paths| paths.get(&id).map(AsRef::as_ref))
    }

    /// Called inside transactional import admission. Seeing the same
    /// declaration through two import paths is harmless.
    pub(crate) fn import_extensions(
        &mut self,
        owner: &BindingMap,
        via: &str,
        source: &dyn ErrorSource,
    ) -> compilation::Result<()> {
        for (key, incoming) in owner.proof_scope.implementations.iter() {
            if self
                .proof_scope
                .implementations
                .get(key)
                .is_some_and(|current| current != incoming)
            {
                return Err(source.error(&format!(
                    "instance {}: {} is defined in two different modules",
                    key.data.name, key.class.name
                )));
            }
        }
        for (class, members) in &owner.typeclass_extensions {
            let local = self.typeclass_extensions.entry(class.clone()).or_default();
            for (name, imported) in members {
                if let Some(existing) = local.get(name) {
                    if existing.owner != imported.owner {
                        return Err(source.error(&format!(
                            "conflicting definitions of {}.{} in two modules",
                            class.name, name
                        )));
                    }
                } else {
                    local.insert(
                        name.clone(),
                        Extension {
                            owner: imported.owner,
                            position: self.position,
                            via: via.to_owned(),
                        },
                    );
                }
            }
        }
        for (class, members) in &owner.extensions {
            let local = self.extensions.entry(class.clone()).or_default();
            for (name, imported) in members {
                if let Some(existing) = local.get(name) {
                    if existing.owner != imported.owner {
                        return Err(source.error(&format!(
                            "conflicting definitions of {}.{} in two modules",
                            class.name, name
                        )));
                    }
                    continue;
                }
                local.insert(
                    name.clone(),
                    Extension {
                        owner: imported.owner,
                        position: self.position,
                        via: via.to_owned(),
                    },
                );
            }
        }
        Ok(())
    }

    pub(crate) fn import_typeclass_signatures(&mut self, owner: &BindingMap) {
        for (class, info) in &owner.typeclass_definitions {
            for (member, signature) in &info.attributes {
                let AcornType::Function(function) = signature else {
                    continue;
                };
                if let Some(index) = function
                    .arg_types
                    .iter()
                    .position(|ty| ty.has_type_variable(&info.instance_param.name))
                {
                    let name = GlobalName::typeclass_attribute(class, member);
                    self.imported_inference_prefixes.insert(name, index + 1);
                }
            }
        }
    }

    pub(crate) fn import_instance_members(&mut self, owner: &BindingMap) {
        self.proof_scope.include_memberships(&owner.proof_scope);
        // Preserve the original implementation module through re-exports.
        // This index controls spelling only. Proof authority comes from the scope.
        let mut inherited = owner.imported_instance_members.iter().collect::<Vec<_>>();
        inherited.sort_unstable_by_key(|(key, _)| *key);
        for (key, class) in inherited {
            self.remember_instance_member(key.clone(), class);
        }
        let mut scopes = owner.instance_scopes.iter().collect::<Vec<_>>();
        scopes.sort_unstable_by(|(left, _), (right, _)| left.cmp(right));
        for ((_, class), scope) in scopes {
            if owner.constant_spellings.contains_key(scope) {
                continue;
            }
            let Some(members) = owner.member_names.get(scope) else {
                continue;
            };
            for member in members.keys() {
                let name = format!("{}.{}", scope, member);
                if !owner.is_constant(&name) {
                    continue;
                }
                self.remember_instance_member((owner.module_id, name), class);
            }
        }
    }

    fn remember_instance_member(&mut self, key: (ModuleId, String), class: &Typeclass) {
        if !self.instance_member_positions.contains_key(&key) {
            self.position += 1;
            self.instance_member_positions
                .insert(key.clone(), self.position);
        }
        self.imported_instance_members.insert(key, class.clone());
    }

    pub fn is_module(&self, name: &str) -> bool {
        self.name_to_module.contains_key(name)
    }

    /// Whether this value is calling a theorem on some arguments.
    pub fn is_citation(&self, claim: &AcornValue, project: &Project) -> bool {
        let Some(name) = claim.named_function_name() else {
            return false;
        };
        self.bindings_for_module(name.module_id, project)
            .and_then(|bindings| bindings.canonical_info(name))
            .is_some_and(|info| info.theorem)
    }

    /// Only data receivers have extensions. Interface members belong to their typeclass.
    fn get_member_completions(
        &self,
        project: &Project,
        data_type: &AcornType,
        prefix: &str,
        instance: Option<&AcornValue>,
        visible: &dyn Fn(&str) -> bool,
    ) -> Option<Vec<CompletionItem>> {
        let AcornType::Data(class, _) = data_type else {
            let tc = data_type.as_typeclass_representative()?;
            return self.get_named_member_completions(
                project,
                tc.module_id,
                &tc.name,
                prefix,
                instance,
                visible,
            );
        };
        let mut items = self.get_named_member_completions(
            project,
            class.module_id,
            &class.name,
            prefix,
            instance,
            visible,
        )?;
        if let Some(extensions) = self.extensions.get(class) {
            for member in keys_with_prefix(extensions, prefix) {
                if visible(&extensions[member].via)
                    && self.accepts_receiver(project, member, instance)
                {
                    items.push(Self::field_completion(member));
                }
            }
            items.sort_by(|a, b| a.label.cmp(&b.label));
        }
        Some(items)
    }

    fn accepts_receiver(
        &self,
        project: &Project,
        name: &str,
        instance: Option<&AcornValue>,
    ) -> bool {
        instance.map_or(true, |value| {
            let token = TokenType::Identifier.new_token(name);
            Evaluator::new(self, project)
                .evaluate_instance_attribute(&token, value.clone(), name)
                .is_ok()
        })
    }

    fn field_completion(member: &str) -> CompletionItem {
        CompletionItem {
            label: member.to_owned(),
            kind: Some(CompletionItemKind::FIELD),
            ..Default::default()
        }
    }

    fn get_named_member_completions(
        &self,
        project: &Project,
        module: ModuleId,
        type_name: &str,
        prefix: &str,
        instance: Option<&AcornValue>,
        visible: &dyn Fn(&str) -> bool,
    ) -> Option<Vec<CompletionItem>> {
        let bindings = self.bindings_for_module(module, project)?;
        let mut items = vec![];
        if let Some(info) = bindings
            .get_typeclass_for_name(type_name)
            .and_then(|class| bindings.get_typeclass_info(class))
        {
            for member in keys_with_prefix(&info.origins, prefix) {
                if self.accepts_receiver(project, member, instance) {
                    items.push(Self::field_completion(member));
                }
            }
            return Some(items);
        }
        let Some(members) = bindings.member_names.get(type_name) else {
            return Some(items);
        };
        for member in keys_with_prefix(members, prefix) {
            if module == self.module_id && !visible(&format!("{}.{}", type_name, member)) {
                continue;
            }
            if self.accepts_receiver(project, member, instance) {
                items.push(Self::field_completion(member));
            }
        }
        Some(items)
    }

    /// Complete an identifier or name chain. Import completion exposes only canonical exports.
    pub fn get_completions(
        &self,
        prefix: &str,
        importing: bool,
        project: &Project,
    ) -> Option<Vec<CompletionItem>> {
        self.get_completions_visible(project, prefix, importing, &|_| true)
    }

    pub fn get_completions_visible(
        &self,
        project: &Project,
        prefix: &str,
        importing: bool,
        visible: &dyn Fn(&str) -> bool,
    ) -> Option<Vec<CompletionItem>> {
        if prefix.is_empty() && !importing {
            return None;
        }
        if let Some((namespace, partial)) = prefix.rsplit_once('.') {
            if importing || namespace.split('.').any(str::is_empty) {
                return None;
            }
            let mut entity = None;
            for name in namespace.split('.') {
                let local_name = match &entity {
                    None => Some(name.to_string()),
                    Some(NamedEntity::Type(AcornType::Data(
                        Datatype {
                            module_id: module,
                            name: type_name,
                        },
                        _,
                    ))) if *module == self.module_id => Some(format!("{}.{}", type_name, name)),
                    Some(NamedEntity::Value(value)) => match value.get_type() {
                        AcornType::Data(
                            Datatype {
                                module_id: module,
                                name: type_name,
                            },
                            _,
                        ) if module == self.module_id => Some(format!("{}.{}", type_name, name)),
                        _ => None,
                    },
                    _ => None,
                };
                if local_name.as_deref().is_some_and(|name| !visible(name)) {
                    return None;
                }
                let kind = if name.chars().all(|ch| ch.is_ascii_digit()) {
                    TokenType::Numeral
                } else {
                    TokenType::Identifier
                };
                let token = kind.new_token(name);
                entity = Some(
                    Evaluator::new(self, project)
                        .evaluate_name(&token, &Stack::new(), entity)
                        .ok()?,
                );
            }
            return match entity? {
                NamedEntity::Instance(module, scope) => self
                    .get_named_member_completions(project, module, &scope, partial, None, visible),
                NamedEntity::Typeclass(class) => self.get_named_member_completions(
                    project,
                    class.module_id,
                    &class.name,
                    partial,
                    None,
                    visible,
                ),
                NamedEntity::Unresolved(_) => Some(vec![]),
                NamedEntity::UnresolvedType(t) => self.get_member_completions(
                    project,
                    &AcornType::Data(Datatype::new(t.datatype.module_id, t.datatype.name), vec![]),
                    partial,
                    None,
                    visible,
                ),
                NamedEntity::Module(module) => project
                    .get_bindings(module)?
                    .get_completions(partial, true, project),
                NamedEntity::Type(data_type) => {
                    self.get_member_completions(project, &data_type, partial, None, visible)
                }
                NamedEntity::Value(value) => self.get_member_completions(
                    project,
                    &value.get_type(),
                    partial,
                    Some(&value),
                    visible,
                ),
            };
        }
        let mut items = vec![];
        if !importing {
            for keyword in token::keywords_with_prefix(prefix) {
                items.push(CompletionItem {
                    label: keyword.to_string(),
                    kind: Some(CompletionItemKind::KEYWORD),
                    ..Default::default()
                });
            }
        }
        for name in keys_with_prefix(&self.unqualified_names, prefix) {
            if !visible(name) {
                continue;
            }
            if importing && (!self.is_constant(name) || self.is_theorem(name)) {
                continue;
            }
            items.push(CompletionItem {
                label: name.clone(),
                kind: Some(CompletionItemKind::CONSTANT),
                ..Default::default()
            });
        }
        for name in keys_with_prefix(&self.typename_to_type, prefix) {
            if !visible(name) {
                continue;
            }
            if importing {
                let canonical = match self.typename_to_type.get(name) {
                    Some(PotentialType::Resolved(AcornType::Data(
                        Datatype {
                            module_id: module,
                            name: canonical,
                        },
                        _,
                    ))) => *module == self.module_id && canonical == name,
                    Some(PotentialType::Unresolved(t)) => {
                        t.datatype.module_id == self.module_id && &t.datatype.name == name
                    }
                    _ => false,
                };
                if !canonical {
                    continue;
                }
            }
            items.push(CompletionItem {
                label: name.clone(),
                kind: Some(CompletionItemKind::CLASS),
                ..Default::default()
            });
        }
        if !importing {
            for name in keys_with_prefix(&self.name_to_typeclass, prefix) {
                if visible(name) {
                    items.push(CompletionItem {
                        label: name.clone(),
                        kind: Some(CompletionItemKind::INTERFACE),
                        ..Default::default()
                    });
                }
            }
            for name in keys_with_prefix(&self.name_to_module, prefix) {
                if !visible(name) {
                    continue;
                }
                items.push(CompletionItem {
                    label: name.clone(),
                    kind: Some(CompletionItemKind::MODULE),
                    ..Default::default()
                });
            }
        }
        Some(items)
    }

    ////////////////////////////////////////////////////////////////////////////////
    // Lexical queries shared by evaluation and source generation.
    ////////////////////////////////////////////////////////////////////////////////

    /// Preferred visible spelling for a constant declaration.
    pub(crate) fn constant_alias(&self, name: &GlobalName) -> Option<&str> {
        self.constant_to_alias.get(name).map(String::as_str)
    }

    pub(crate) fn alias_matches(&self, alias: &str, name: &GlobalName) -> bool {
        self.constant_info_by_spelling(alias)
            .is_some_and(|info| Self::value_name(&info.value) == Some(name))
    }

    /// Prefer the shortest direct spelling, including aliases in this scope.
    pub(crate) fn module_spelling(&self, module: ModuleId) -> Option<ModuleSpelling<'_>> {
        if let Some(name) = self.module_name(module) {
            return Some(ModuleSpelling::Local(name));
        }
        self.module_path(module).map(ModuleSpelling::Library)
    }

    fn module_name(&self, module: ModuleId) -> Option<&str> {
        self.module_to_name.get(&module).map(String::as_str)
    }

    pub(crate) fn datatype_alias(&self, datatype: &Datatype) -> Option<(&str, usize)> {
        let (arity, alias) = self.datatype_aliases.get(datatype)?;
        Some((alias, *arity))
    }

    pub(crate) fn hidden_at_goal(&self, name: &str) -> bool {
        self.hidden_codegen_names.contains(name)
    }

    pub(crate) fn imported_instance_matches(
        &self,
        module: ModuleId,
        spelling: &str,
        class: &Typeclass,
    ) -> bool {
        self.imported_instance_members
            .get(&(module, spelling.to_owned()))
            == Some(class)
    }

    /// The lexical module, even while the project is still loading it.
    pub fn module_id(&self) -> ModuleId {
        self.module_id
    }

    /// Resolve canonical ownership without assuming that every loaded module has bindings.
    pub(crate) fn bindings_for_module<'a>(
        &'a self,
        module: ModuleId,
        project: &'a Project,
    ) -> Option<&'a BindingMap> {
        if module == self.module_id {
            Some(self)
        } else {
            project.get_bindings(module)
        }
    }

    /// Resolve methods through the same extension table as the evaluator.
    pub(crate) fn data_member<'a>(
        &self,
        datatype: &Datatype,
        name: &'a GlobalName,
    ) -> Option<&'a str> {
        let (module, family, member) = name.attribute_parts()?;
        if family != datatype.name {
            return None;
        }
        let owner = self
            .extension_owner(datatype, member)
            .unwrap_or(datatype.module_id);
        (module == owner).then_some(member)
    }

    pub(crate) fn attribute_value<'a>(
        &'a self,
        project: &'a Project,
        name: &GlobalName,
    ) -> Option<&'a PotentialValue> {
        self.bindings_for_module(name.module_id, project)?
            .declared_value(name)
    }

    /// Look up each original declaration once, including attributes added after
    /// the interface was declared. A shared ancestor contributes only one name.
    pub(crate) fn resolve_typeclass_attribute<'a>(
        &'a self,
        project: &'a Project,
        source: &dyn ErrorSource,
        class: &Typeclass,
        member: &str,
    ) -> compilation::Result<Option<(GlobalName, &'a PotentialValue)>> {
        let scope = self.proof_scope();
        let bases = scope.ancestors.get(class).into_iter().flatten();
        let mut result = None;
        for owner in std::iter::once(class).chain(bases) {
            let name = self.class_member_name(owner, member);
            let Some(value) = self.attribute_value(project, &name) else {
                continue;
            };
            if result.is_some() {
                return Err(source.error(&format!("ambiguous inherited attribute '{}'", member)));
            }
            result = Some((name, value));
        }
        Ok(result)
    }

    /// Concrete members take precedence. A fallback may only use an implementation
    /// already visible in the proof scope where the expression is checked.
    pub(crate) fn resolve_datatype_attribute<'a>(
        &'a self,
        project: &'a Project,
        source: &dyn ErrorSource,
        datatype: &Datatype,
        member: &str,
    ) -> compilation::Result<Option<MemberResolution<'a>>> {
        if let Some(value) = self.direct_datatype_attribute(project, datatype, member) {
            return Ok(Some(MemberResolution::Direct(value)));
        }
        let scope = self.proof_scope();
        let mut found = None;
        for key in scope.implementations.keys() {
            if &key.data != datatype || !scope.has_class_membership(datatype, &key.class) {
                continue;
            }
            let Some((origin, value)) =
                self.resolve_typeclass_attribute(project, source, &key.class, member)?
            else {
                continue;
            };
            if let Some((previous, _)) = &found {
                if previous != &origin {
                    return Err(
                        source.error(&format!("ambiguous typeclass attribute '{}'", member))
                    );
                }
            } else {
                found = Some((origin, value));
            }
        }
        Ok(found.map(|(_, value)| MemberResolution::Inherited(value)))
    }

    /// Resolve a native declaration or extension without consulting instances.
    pub(crate) fn direct_datatype_attribute<'a>(
        &'a self,
        project: &'a Project,
        data: &Datatype,
        member: &str,
    ) -> Option<&'a PotentialValue> {
        self.attribute_value(project, &self.datatype_member_name(data, member))
    }

    /// Preserve both the defining class and the module that supplied the method.
    /// A caller walking inherited members passes the original class here.
    pub(crate) fn class_member_name(&self, origin: &Typeclass, member: &str) -> GlobalName {
        let module = self
            .typeclass_extension_owner(origin, member)
            .unwrap_or(origin.module_id);
        GlobalName::new(module, LocalName::attribute(&origin.name, member))
    }

    pub(crate) fn datatype_member_name(&self, data: &Datatype, member: &str) -> GlobalName {
        let module = self.extension_owner(data, member).unwrap_or(data.module_id);
        GlobalName::datatype_attribute(module, data, member)
    }

    pub(crate) fn typeclass_extension_owner(
        &self,
        class: &Typeclass,
        member: &str,
    ) -> Option<ModuleId> {
        self.typeclass_extensions
            .get(class)?
            .get(member)
            .map(|ext| ext.owner)
    }

    /// Additional members visible along this import path.
    pub(crate) fn extension_names(&self, data: &Datatype) -> impl Iterator<Item = &str> {
        self.extensions
            .get(data)
            .into_iter()
            .flat_map(|members| members.keys().map(String::as_str))
    }

    pub(crate) fn extension_owner(&self, datatype: &Datatype, member: &str) -> Option<ModuleId> {
        self.extension(datatype, member).map(|ext| ext.owner)
    }

    pub(crate) fn is_alias(&self, name: &LocalName) -> bool {
        self.stored_info(name).is_some_and(|info| !info.canonical)
    }

    pub(crate) fn module_named(&self, name: &str) -> Option<&ModuleId> {
        self.name_to_module.get(name)
    }

    /// Older sources qualified members after a selective import. Resolve
    /// only unambiguous direct imports, without binding a new local alias.
    pub(crate) fn legacy_qualifier(&self, name: &str) -> Option<ModuleId> {
        let mut matches = self
            .module_paths
            .iter()
            .filter_map(|(&id, paths)| (paths.get(&id)?.rsplit('.').next()? == name).then_some(id));
        let id = matches.next()?;
        matches.next().is_none().then_some(id)
    }

    pub(crate) fn default_numerals(&self) -> Option<&Datatype> {
        self.numerals.as_ref()
    }

    pub(crate) fn instance_for_scope(&self, scope: &str) -> Option<(&str, &Typeclass)> {
        self.instance_scopes
            .iter()
            .find(|(_, registered)| *registered == scope)
            .map(|((target, class), _)| (target.as_str(), class))
    }

    // Compatibility entry points for expression evaluation.

    /// Evaluates an expression that represents a type.
    pub fn evaluate_type(
        &self,
        project: &Project,
        expression: &Expression,
    ) -> compilation::Result<AcornType> {
        Evaluator::new(self, project).evaluate_type(expression)
    }

    pub fn evaluate_potential_type(
        &self,
        project: &Project,
        expression: &Expression,
    ) -> compilation::Result<PotentialType> {
        Evaluator::new(self, project).evaluate_potential_type(expression)
    }

    /// Evaluates a list of types.
    pub fn evaluate_type_list(
        &self,
        project: &Project,
        expression: &Expression,
        output: &mut Vec<AcornType>,
    ) -> compilation::Result<()> {
        Evaluator::new(self, project).evaluate_type_list(expression, output)
    }

    /// Evaluates a variable declaration in this context.
    /// expect_self is whether we expect this to be a "self" declaration.
    pub fn evaluate_declaration(
        &self,
        project: &Project,
        declaration: &Declaration,
    ) -> compilation::Result<(String, AcornType)> {
        Evaluator::new(self, project).evaluate_declaration(declaration)
    }

    /// Parses a list of named argument declarations and adds them to the stack.
    /// receiver_type should be provided if these are the arguments of a new member function.
    pub fn bind_args<'a, I>(
        &self,
        stack: &mut Stack,
        project: &Project,
        declarations: I,
        receiver_type: Option<&AcornType>,
    ) -> compilation::Result<(Vec<String>, Vec<AcornType>)>
    where
        I: IntoIterator<Item = &'a Declaration>,
    {
        Evaluator::new(self, project).bind_args(stack, declarations, receiver_type)
    }

    pub(crate) fn constructor_info(
        &self,
        name: &GlobalName,
        source: &dyn ErrorSource,
    ) -> compilation::Result<ConstructorInfo<'_>> {
        let info = self
            .canonical_info(name)
            .ok_or_else(|| source.error("constructor metadata is unavailable"))?;
        let (family, index, total) = info
            .constructor
            .as_ref()
            .ok_or_else(|| source.error("expected a constructor"))?;
        Ok(ConstructorInfo {
            family,
            index: *index,
            total: *total,
        })
    }

    /// Evaluates a pattern match. Infers their types from the pattern.
    /// Returns an error if the pattern is not a constructor of the expected type.
    /// Returns:
    ///   the constructor value
    ///   a list of (name, type) pairs
    ///   the index of which constructor this is
    ///   the total number of constructors
    pub fn evaluate_pattern(
        &self,
        project: &Project,
        expected_type: &AcornType,
        pattern: &Expression,
    ) -> compilation::Result<(AcornValue, Vec<(String, AcornType)>, usize, usize)> {
        Evaluator::new(self, project).evaluate_pattern(expected_type, pattern)
    }

    fn extension(&self, datatype: &Datatype, member: &str) -> Option<&Extension> {
        self.extensions.get(datatype)?.get(member)
    }

    /// The same member can belong to different closed receivers, but a blanket
    /// declaration cannot overlap one of those receivers, in either order.
    pub(crate) fn check_receiver_member(
        &self,
        project: &Project,
        datatype: &Datatype,
        key: &LocalName,
        token: &Token,
    ) -> compilation::Result<()> {
        self.check_extension(datatype, token.text(), project, token)?;
        let source = self.bindings_for_module(datatype.module_id, project);
        let conflict = |bindings: &Self| {
            if let LocalName::Specialized(..) = key {
                let blanket = LocalName::attribute(&datatype.name, token.text());
                return bindings.stored_info(key).is_some()
                    || bindings.stored_info(&blanket).is_some();
            }
            bindings
                .specialized_names
                .get(datatype)
                .is_some_and(|names| names.contains(token.text()))
        };
        if conflict(self) || (self.module_id != datatype.module_id && source.is_some_and(conflict))
        {
            return Err(token.error("attribute conflicts with an existing declaration"));
        }
        Ok(())
    }

    pub(crate) fn exact_member<'a>(
        &'a self,
        project: &'a Project,
        ty: &AcornType,
        member: &str,
    ) -> Option<&'a PotentialValue> {
        let AcornType::Data(data, params) = ty else {
            return None;
        };
        if params.is_empty() {
            return None;
        }
        let key = LocalName::Specialized(Box::new(ty.clone()), member.to_owned());
        self.value_ref(&key).or_else(|| {
            self.bindings_for_module(data.module_id, project)?
                .value_ref(&key)
        })
    }

    pub(crate) fn check_extension(
        &self,
        datatype: &Datatype,
        name: &str,
        project: &Project,
        source: &dyn ErrorSource,
    ) -> compilation::Result<()> {
        if datatype.module_id != self.module_id
            && self
                .direct_datatype_attribute(project, datatype, name)
                .is_some()
        {
            return Err(source.error(&format!(
                "attribute {}.{} already defined",
                datatype.name, name
            )));
        }
        Ok(())
    }

    /// Evaluates an expression that is supposed to describe a value, with an empty stack.
    pub fn evaluate_value(
        &self,
        expression: &Expression,
        expected_type: Option<&AcornType>,
        project: &Project,
    ) -> compilation::Result<AcornValue> {
        Evaluator::new(self, project).evaluate_value(expression, expected_type)
    }

    pub(crate) fn import_prelude(
        &mut self,
        project: &Project,
        owner: &BindingMap,
    ) -> compilation::Result<()> {
        self.import_named_module("prelude", "prelude".into(), owner);
        self.import_extensions(owner, "prelude", &Token::empty())?;
        self.import_typeclass_signatures(owner);
        self.import_instance_members(owner);
        for name in owner
            .typename_to_type
            .keys()
            .filter(|n| n.as_str() != "Bool")
            .chain(owner.name_to_typeclass.keys())
            .chain(owner.unqualified_names.keys())
        {
            self.import_name(
                project,
                owner.module_id(),
                &TokenType::Identifier.new_token(name),
            )?;
        }
        Ok(())
    }

    /// Imports a name from another module.
    /// The name could either be a type or a value.
    pub fn import_name(
        &mut self,
        project: &Project,
        module: ModuleId,
        name_token: &Token,
    ) -> compilation::Result<()> {
        self.import_name_with_tokens(project, module, name_token, None)
    }

    pub(crate) fn import_name_with_tokens(
        &mut self,
        project: &Project,
        module: ModuleId,
        name_token: &Token,
        tokens: Option<&mut TokenMap<TokenInfo>>,
    ) -> compilation::Result<()> {
        self.check_unqualified_name_available(name_token.text(), name_token)?;
        let bindings = match project.get_bindings(module) {
            Some(b) => b,
            None => {
                return Err(
                    name_token.error(&format!("could not load bindings for imported module"))
                )
            }
        };
        let entity = Evaluator::for_scope(project, bindings, tokens).evaluate_name(
            name_token,
            &Stack::new(),
            None,
        )?;
        match entity {
            NamedEntity::Value(value) => {
                // Add a local alias that mirrors this constant's name in the imported module.
                if let Some(name) = value.simple_constant_name() {
                    self.add_alias_named(
                        &LocalName::unqualified(name_token.text()),
                        name.clone(),
                        PotentialValue::Resolved(value),
                    );
                } else {
                    return Err(name_token.error("cannot import non-constant values"));
                }
                Ok(())
            }
            NamedEntity::Type(acorn_type) => {
                if let AcornType::Data(
                    Datatype {
                        module_id: owner,
                        name: _,
                    },
                    _,
                ) = &acorn_type
                {
                    if let Some(bindings) = project.get_bindings(*owner) {
                        self.import_instance_members(bindings);
                    }
                }
                self.add_type_alias(name_token.text(), acorn_type);
                Ok(())
            }
            NamedEntity::Unresolved(unresolved) => {
                self.add_alias_named(
                    &LocalName::unqualified(name_token.text()),
                    unresolved.global_name().clone(),
                    PotentialValue::Unresolved(unresolved),
                );
                Ok(())
            }
            NamedEntity::UnresolvedType(t) => {
                self.add_potential_type_alias(name_token.text(), PotentialType::Unresolved(t));
                Ok(())
            }
            NamedEntity::Instance(..) => {
                Err(name_token.error("cannot import instance namespaces indirectly"))
            }
            NamedEntity::Module(_) => Err(name_token.error("cannot import modules indirectly")),
            NamedEntity::Typeclass(class) => {
                // Import only the name. The defining module still owns the class and its laws.
                self.add_typeclass(name_token.text(), class);
                Ok(())
            }
        }
    }

    /// Apply a resolved function or infer missing arguments from the call.
    pub fn apply_potential(
        &self,
        source: &dyn ErrorSource,
        potential: PotentialValue,
        args: Vec<AcornValue>,
        expected_type: Option<&AcornType>,
    ) -> compilation::Result<AcornValue> {
        match potential {
            PotentialValue::Resolved(function) => function.check_apply(args, expected_type, source),
            PotentialValue::Unresolved(unresolved) => TypeUnifier::new(&self.proof_scope)
                .resolve_with_inference(unresolved, args, &[], expected_type, source),
        }
    }

    /// Evaluate a completed value; unresolved declarations cannot enter nested proof expressions.
    pub fn evaluate_value_with_stack(
        &self,
        stack: &mut Stack,
        expression: &Expression,
        expected_type: Option<&AcornType>,
        project: &Project,
    ) -> compilation::Result<AcornValue> {
        Evaluator::new(self, project).evaluate_value_with_stack(stack, expression, expected_type)
    }

    /// Validate a complete parameter list before introducing any temporary bindings.
    /// Bounds retain the canonical typeclass identity and declaration order.
    pub fn evaluate_type_params(
        &self,
        expressions: &[TypeParamExpr],
        project: &Project,
    ) -> compilation::Result<Vec<TypeParam>> {
        Evaluator::new(self, project).evaluate_type_params(expressions)
    }

    /// Infer a nonrecursive generic constant without installing its type variables in the caller.
    pub(crate) fn infer_constant(
        &self,
        expressions: &[TypeParamExpr],
        value: &Expression,
        project: &Project,
        tokens: &mut TokenMap<TokenInfo>,
    ) -> compilation::Result<(Vec<TypeParam>, AcornValue)> {
        let params =
            Evaluator::with_token_map(self, project, tokens).evaluate_type_params(expressions)?;
        let mut scope = self.clone();
        for param in &params {
            scope.add_type_variable(&param.name, param.typeclass.clone());
        }
        let inferred =
            Evaluator::with_token_map(&scope, project, tokens).evaluate_value(value, None)?;
        if inferred.has_arbitrary() || inferred.get_type().has_arbitrary() {
            return Err(value.error("generic declarations cannot capture outer arbitrary types"));
        }
        Ok((params, inferred))
    }

    /// Evaluate an expression that creates a new scope for the value inside it.
    /// It has declarations, introducing new variables and types that exist just for this value,
    /// and it has the value itself, which can use those declarations.
    ///
    /// type_params is a list of tokens for the generic types introduced for this scope.
    /// args is a list of the new variables declared for this scope.
    /// value_type_expr is an optional expression for the type of the value.
    ///   (None means expect a boolean value.)
    /// value_expr is the expression for the value itself.
    ///
    /// Evaluates in an isolated temporary scope, leaving these bindings unchanged on every path.
    ///
    /// Returns a tuple with:
    ///   a list of type parameter names
    ///   a list of argument names
    ///   a list of argument types
    ///   an optional unbound value. (None means axiom.)
    ///   the value type
    ///
    /// Generic parameters in the argument and value types are represented by type variables.
    /// receiver_type should be provided if this is the definition of a member function.
    ///
    /// The return value is "unbound" in the sense that it has variable atoms that are not
    /// bound within any lambda, exists, or forall value.
    pub fn evaluate_scoped_value(
        &mut self,
        type_params: &[TypeParamExpr],
        args: &[Declaration],
        value_type_expr: Option<&Expression>,
        value_expr: &Expression,
        receiver_type: Option<&AcornType>,
        function_name: Option<&str>,
        project: &Project,
    ) -> compilation::Result<(
        Vec<TypeParam>,
        Vec<String>,
        Vec<AcornType>,
        Option<AcornValue>,
        AcornType,
    )> {
        let function_name = function_name.map(LocalName::from_legacy);
        self.evaluate_scoped_value_named(
            type_params,
            args,
            value_type_expr,
            value_expr,
            receiver_type,
            function_name.as_ref(),
            project,
        )
    }

    pub fn evaluate_scoped_value_named(
        &mut self,
        type_params: &[TypeParamExpr],
        args: &[Declaration],
        value_type_expr: Option<&Expression>,
        value_expr: &Expression,
        receiver_type: Option<&AcornType>,
        function_name: Option<&LocalName>,
        project: &Project,
    ) -> compilation::Result<(
        Vec<TypeParam>,
        Vec<String>,
        Vec<AcornType>,
        Option<AcornValue>,
        AcornType,
    )> {
        self.evaluate_scoped_with_tokens(
            &[],
            type_params,
            args,
            value_type_expr,
            value_expr,
            receiver_type,
            function_name,
            project,
            None,
        )
    }

    pub(crate) fn evaluate_scoped_with_tokens(
        &mut self,
        receiver_params: &[TypeParam],
        type_params: &[TypeParamExpr],
        args: &[Declaration],
        value_type_expr: Option<&Expression>,
        value_expr: &Expression,
        receiver_type: Option<&AcornType>,
        function_name: Option<&LocalName>,
        project: &Project,
        tokens: Option<&mut TokenMap<TokenInfo>>,
    ) -> compilation::Result<(
        Vec<TypeParam>,
        Vec<String>,
        Vec<AcornType>,
        Option<AcornValue>,
        AcornType,
    )> {
        let mut scope = self.clone();
        scope.evaluate_scoped_value_in_scope(
            receiver_params,
            type_params,
            args,
            value_type_expr,
            value_expr,
            receiver_type,
            function_name.map(|name| GlobalName::new(self.module_id, name.clone())),
            project,
            tokens,
        )
    }

    fn evaluate_scoped_value_in_scope(
        &mut self,
        receiver_params: &[TypeParam],
        type_params: &[TypeParamExpr],
        args: &[Declaration],
        value_type_expr: Option<&Expression>,
        value_expr: &Expression,
        receiver_type: Option<&AcornType>,
        function_name: Option<GlobalName>,
        project: &Project,
        mut tokens: Option<&mut TokenMap<TokenInfo>>,
    ) -> compilation::Result<(
        Vec<TypeParam>,
        Vec<String>,
        Vec<AcornType>,
        Option<AcornValue>,
        AcornType,
    )> {
        // Bind only after the entire list and its bounds have been validated.
        let type_param_names = Evaluator::for_scope(project, self, tokens.as_deref_mut())
            .evaluate_type_params(type_params)?;
        for param in &type_param_names {
            self.add_type_variable(&param.name, param.typeclass.clone());
        }
        let mut stack = Stack::new();
        let (arg_names, arg_types) = Evaluator::for_scope(project, self, tokens.as_deref_mut())
            .bind_args(&mut stack, args, receiver_type)?;

        if let Some(name) = &function_name {
            if self.constant_name_in_use(&name.local_name) {
                return Err(value_expr.error("function name conflicts with a type parameter"));
            }
        }

        // Evaluate the inner value using our modified bindings
        let value_type = match value_type_expr {
            Some(e) => {
                Evaluator::for_scope(project, self, tokens.as_deref_mut()).evaluate_type(e)?
            }
            None => AcornType::Bool,
        };
        let captures_outer =
            |ty: &AcornType| ty.has_arbitrary() && ty.genericize(receiver_params).has_arbitrary();
        if !type_param_names.is_empty()
            && (arg_types.iter().any(captures_outer) || captures_outer(&value_type))
        {
            return Err(
                value_expr.error("generic declarations cannot capture outer arbitrary types")
            );
        }
        if let Some(name) = &function_name {
            // A recursive call must see the same declaration as a later caller.
            // Do not infer the formal list from the result or drop phantom parameters.
            let function_type = AcornType::functional(arg_types.clone(), value_type.clone());
            let mut params = receiver_params.to_vec();
            params.extend_from_slice(&type_param_names);
            let function_type = if params.is_empty() {
                function_type
            } else {
                function_type.genericize(&params)
            };
            self.insert_declaration(name.clone(), params, function_type, None, None);
        }
        let value = if value_expr.is_axiom() {
            None
        } else {
            let value = Evaluator::for_scope(project, self, tokens).evaluate_value_with_stack(
                &mut stack,
                value_expr,
                Some(&value_type),
            )?;
            if let Some(name) = function_name {
                let mut checker = TerminationChecker::new_named(name, arg_types.len());
                if !checker.check(&value) {
                    return Err(value_expr
                        .error("the termination checker could not prove that this terminates"));
                }
            }
            value.check_type(Some(&value_type), value_expr)?;
            AcornValue::lambda(arg_types.clone(), value.clone())
                .validate()
                .map_err(|message| value_expr.error(&message))?;
            Some(value)
        };

        if !type_param_names.is_empty()
            && value
                .as_ref()
                .is_some_and(|v| v.has_arbitrary() && v.genericize(receiver_params).has_arbitrary())
        {
            return Err(
                value_expr.error("generic declarations cannot capture outer arbitrary types")
            );
        }
        Ok((type_param_names, arg_names, arg_types, value, value_type))
    }

    /// Finds the names of all constants that are in this module but unknown to this binding map.
    /// Scoped polymorphic definitions cannot be represented by one exported variable.
    pub fn find_unknown_local_constants(
        &self,
        value: &AcornValue,
        answer: &mut impl Extend<(String, AcornType)>,
    ) -> Result<(), String> {
        match value {
            AcornValue::Variable(_, _) | AcornValue::Bool(_) => {}
            AcornValue::Constant(c) => {
                if c.global_name().module_id == self.module_id
                    && !self.canonical_name_matches(c.global_name())
                {
                    if !c.params.is_empty() {
                        return Err(format!(
                            "cannot export scoped generic constant '{}' from this block",
                            c.global_name().local_name
                        ));
                    }
                    let LocalName::Unqualified(name) = &c.global_name().local_name else {
                        return Err(format!(
                            "cannot export unknown qualified constant '{}' from this block",
                            c.global_name().local_name
                        ));
                    };
                    answer.extend([(name.clone(), c.instance_type.clone())]);
                }
            }

            AcornValue::Application(app) => {
                self.find_unknown_local_constants(&app.function, answer)?;
                for arg in &app.args {
                    self.find_unknown_local_constants(arg, answer)?;
                }
            }
            AcornValue::Lambda(_, value)
            | AcornValue::ForAll(_, value)
            | AcornValue::Exists(_, value) => {
                self.find_unknown_local_constants(value, answer)?;
            }
            AcornValue::Binary(_, left, right) => {
                self.find_unknown_local_constants(left, answer)?;
                self.find_unknown_local_constants(right, answer)?;
            }
            AcornValue::IfThenElse(cond, then_value, else_value) => {
                self.find_unknown_local_constants(cond, answer)?;
                self.find_unknown_local_constants(then_value, answer)?;
                self.find_unknown_local_constants(else_value, answer)?;
            }
            AcornValue::Match(scrutinee, cases) => {
                self.find_unknown_local_constants(scrutinee, answer)?;
                for (_, pattern, result) in cases {
                    self.find_unknown_local_constants(pattern, answer)?;
                    self.find_unknown_local_constants(result, answer)?;
                }
            }
            AcornValue::Not(value) | AcornValue::Try(value, _) => {
                self.find_unknown_local_constants(value, answer)?;
            }
        }
        Ok(())
    }

    /// Expand theorem references while preserving source and contextual role.
    pub fn expand_theorems(&self, proposition: Proposition, project: &Project) -> Proposition {
        // Make sure we aren't adding an invalid claim.
        proposition.value.validate().unwrap_or_else(|error| {
            let source = &proposition.source;
            panic!(
                "invalid claim in {} (module {}, line {}): {}",
                source.description(),
                source.module,
                source.user_visible_line(),
                error
            )
        });

        let value = proposition.value.replace_constants(0, &|c, depth| {
            let bindings = if self.module_id == c.global_name().module_id {
                self
            } else {
                &project
                    .get_env_by_id(c.global_name().module_id)
                    .expect("missing module during add_proposition")
                    .bindings
            };
            let info = bindings
                .canonical_info(c.global_name())
                .filter(|info| info.theorem)?;
            let definition = info.definition.as_ref()?;
            let params = info.value.unresolved_params();
            let pairs: Vec<_> = params
                .iter()
                .map(|param| param.name.clone())
                .zip(c.type_arguments().cloned())
                .collect();
            Some(definition.instantiate(&pairs).insert_stack(0, depth))
        });
        proposition.with_value(value)
    }

    ////////////////////////////////////////////////////////////////////////////////
    // Tools for going the other way, to create expressions and code strings from values and types.
    ////////////////////////////////////////////////////////////////////////////////

    /// Omit explicit arguments only when this application supplies enough typed
    /// arguments to infer every formal parameter in a known declaration.
    pub(crate) fn can_infer_type_arguments(
        &self,
        constant: &ConstantInstance,
        supplied: usize,
    ) -> bool {
        if let Some(&prefix) = self.imported_inference_prefixes.get(constant.global_name()) {
            return constant.params.len() == 1 && supplied >= prefix;
        }
        let (params, signature) = if constant.global_name().module_id == self.module_id() {
            let Some(info) = self.canonical_info(constant.global_name()) else {
                return false;
            };
            let signature = match &info.value {
                PotentialValue::Unresolved(declaration) => &declaration.generic_type,
                PotentialValue::Resolved(AcornValue::Constant(value)) => &value.instance_type,
                _ => return false,
            };
            (info.value.unresolved_params(), signature)
        } else {
            let Some(alias) = self.constant_alias(constant.global_name()) else {
                return false;
            };
            let Some(info) = self
                .constant_info_by_spelling(alias)
                .filter(|info| !info.canonical)
            else {
                return false;
            };
            if BindingMap::value_name(&info.value) != Some(constant.global_name()) {
                return false;
            }
            let PotentialValue::Unresolved(declaration) = &info.value else {
                return false;
            };
            (declaration.params.as_slice(), &declaration.generic_type)
        };
        let AcornType::Function(function) = signature else {
            return false;
        };
        let Some(arguments) = function.arg_types.get(..supplied) else {
            return false;
        };
        // Inspect formal names in the declaration, even if two actual types
        // coincide. Only the supplied prefix participates in inference.
        params.len() == constant.params.len()
            && params
                .iter()
                .all(|param| arguments.iter().any(|ty| ty.has_type_variable(&param.name)))
    }

    /// Render one expression using the names visible in this scope.
    pub fn value_to_code(&self, value: &AcornValue) -> Result<String, CodeGenError> {
        CodeGenerator::new(self).value_to_code(value)
    }

    #[cfg(test)]
    fn name_to_expr(&self, name: &GlobalName) -> Result<Expression, CodeGenError> {
        CodeGenerator::new(self).name_to_expr(name)
    }

    ////////////////////////////////////////////////////////////////////////////////
    // Tools for testing.
    ////////////////////////////////////////////////////////////////////////////////

    fn str_to_type(&mut self, input: &str) -> AcornType {
        let tokens = Token::scan(input);
        let mut tokens = TokenIter::new(tokens);
        let (expression, _) =
            Expression::parse_type(&mut tokens, Terminator::Is(TokenType::NewLine)).unwrap();
        match self.evaluate_type(&Project::new_mock(), &expression) {
            Ok(t) => t,
            Err(error) => panic!("Error evaluating type expression: {}", error),
        }
    }

    pub fn assert_type_ok(&mut self, input_code: &str) {
        let acorn_type = self.str_to_type(input_code);
        let type_expr = CodeGenerator::new(self).type_to_expr(&acorn_type).unwrap();
        let reconstructed_code = type_expr.to_string();
        let reevaluated_type = self.str_to_type(&reconstructed_code);
        assert_eq!(acorn_type, reevaluated_type);
    }

    pub fn assert_type_bad(&mut self, input: &str) {
        let tokens = Token::scan(input);
        let mut tokens = TokenIter::new(tokens);
        let expression =
            match Expression::parse_type(&mut tokens, Terminator::Is(TokenType::NewLine)) {
                Ok((expression, _)) => expression,
                Err(_) => {
                    // We expect a bad type so this is fine
                    return;
                }
            };
        assert!(self
            .evaluate_type(&Project::new_mock(), &expression)
            .is_err());
    }

    /// Check that the given name actually does have this type in the environment.
    pub fn expect_type(&self, name: &str, type_string: &str) {
        let env_type = match self.get_type_for_constant_name(name) {
            Some(t) => t,
            None => panic!("{} not found", name),
        };
        assert_eq!(env_type.to_string(), type_string);
    }

    /// Check that this code, when converted to a value and back to code, is the same.
    pub fn expect_good_code(&self, input_code: &str) {
        let project = Project::new_mock();
        let expression = Expression::expect_value(input_code);
        let value = self
            .evaluate_value(&expression, None, &project)
            .expect("evaluate_value failed");
        let output_code = self.value_to_code(&value).expect("value_to_code failed");
        assert_eq!(input_code, output_code);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn specialized_references_must_match_the_instantiated_declaration() {
        let mut bindings = BindingMap::new(ModuleId(4));
        let t = TypeParam::unconstrained("T");
        bindings.add_constant(
            "choose",
            vec![t.clone()],
            AcornType::Variable(t),
            None,
            None,
        );
        let reference =
            |ty| AcornValue::constant(ModuleId(4), "choose".into(), vec![AcornType::Bool], ty);
        assert!(bindings
            .validate_references(&reference(AcornType::Bool))
            .is_ok());
        assert!(bindings
            .validate_references(&reference(AcornType::Empty))
            .is_err());
    }

    #[test]
    fn a_recursive_reference_is_checked_before_its_declaration_is_visible() {
        let bindings = BindingMap::new(ModuleId(4));
        let name = LocalName::from_legacy("List.map");
        let formals = [TypeParam::unconstrained("T"), TypeParam::unconstrained("U")];
        let bad = AcornValue::constant(
            ModuleId(4),
            "List.map".into(),
            vec![AcornType::Bool],
            AcornType::Bool,
        );
        assert!(bindings
            .validate_references_in(&bad, Some((&name, &formals, &AcornType::Bool)))
            .is_err());
        assert!(!bindings.name_in_use("List.map"));
    }

    #[test]
    fn check_phantom_argument_counts_without_matching_unrelated_modules() {
        let mut bindings = BindingMap::new(ModuleId(4));
        bindings.add_constant(
            "marker",
            vec![TypeParam::unconstrained("T")],
            AcornType::Bool,
            None,
            None,
        );
        let marker = |module, params| {
            AcornValue::constant(ModuleId(module), "marker".into(), params, AcornType::Bool)
        };
        assert!(bindings.validate_references(&marker(4, vec![])).is_err());
        assert!(bindings
            .validate_references(&marker(4, vec![AcornType::Bool]))
            .is_ok());
        assert!(bindings.validate_references(&marker(5, vec![])).is_ok());
    }

    #[test]
    fn indirect_imports_keep_paths_but_never_export_local_module_names() {
        let leaf = BindingMap::new(ModuleId(4));
        let other = BindingMap::new(ModuleId(5));
        let mut a = BindingMap::new(ModuleId(6));
        let mut b = BindingMap::new(ModuleId(7));
        let mut main = BindingMap::new(ModuleId(8));
        a.import_named_module("leaf", "nested.leaf".into(), &leaf);
        b.import_named_module("leaf", "nested.leaf".into(), &leaf);
        b.import_named_module("other", "nested.other".into(), &other);
        main.import_named_module("a", "a".into(), &a);
        let pos = main.codegen_position();
        let scope = main.proof_scope().clone();
        main.import_named_module("b", "b".into(), &b);
        main.import_named_module("leaf", "nested.leaf".into(), &leaf);
        let early = main.for_codegen_at(pos, &scope);
        assert!(matches!(
            early.module_spelling(leaf.module_id()),
            Some(ModuleSpelling::Library("nested.leaf"))
        ));
        assert!(matches!(
            main.module_spelling(leaf.module_id()),
            Some(ModuleSpelling::Local("leaf"))
        ));
        assert_eq!(early.module_name(leaf.module_id()), None);
        assert_eq!(early.module_path(leaf.module_id()), Some("nested.leaf"));
        let value =
            AcornValue::new_constant(leaf.module_id(), "value".into(), vec![], AcornType::Bool);
        assert_eq!(
            early.value_to_code(&value).unwrap(),
            "lib(nested.leaf).value"
        );
        assert_eq!(main.value_to_code(&value).unwrap(), "leaf.value");
        assert_eq!(early.module_path(other.module_id()), None);
        assert_eq!(main.module_name(leaf.module_id()), Some("leaf"));
        assert_eq!(main.module_path(other.module_id()), Some("nested.other"));
    }

    #[test]
    fn importing_a_dependency_leaves_the_module_name_available() {
        let mut main = BindingMap::new(ModuleId(4));
        let foo = BindingMap::new(ModuleId(5));
        let other = BindingMap::new(ModuleId(6));
        main.import_dependency("z.foo".into(), &foo);
        main.import_dependency("a.foo".into(), &other);
        main.import_dependency("z.foo".into(), &foo);
        assert!(!main.name_in_use("foo"));
        assert_eq!(
            main.direct_dependencies(),
            [other.module_id(), foo.module_id()]
        );
        assert!(matches!(
            main.module_spelling(foo.module_id()),
            Some(ModuleSpelling::Library("z.foo"))
        ));
    }

    #[test]
    fn direct_import_keeps_its_source_path_separate_from_the_local_name() {
        let source = BindingMap::new(ModuleId(5));
        let mut b = BindingMap::new(ModuleId(6));
        let pos = b.codegen_position();
        let scope = b.proof_scope().clone();
        b.import_named_module("inner", "outer.inner".into(), &source);
        assert_eq!(b.module_name(ModuleId(5)), Some("inner"));
        assert_eq!(b.module_path(ModuleId(5)), Some("outer.inner"));
        let before = b.for_codegen_at(pos, &scope);
        assert_eq!(before.module_path(ModuleId(5)), None);
    }

    #[test]
    fn codegen_positions_restore_prior_aliases_module_spelling_and_numeric_default() {
        let mut bindings = BindingMap::new(FIRST_NORMAL);
        bindings.import_module("early", ModuleId(FIRST_NORMAL.get() + 1));
        let item = AcornType::Data(
            Datatype::new(ModuleId(FIRST_NORMAL.get() + 1), "Item".into()),
            vec![],
        );
        let numeral = AcornValue::new_constant(
            ModuleId(FIRST_NORMAL.get() + 1),
            "Item.0".into(),
            vec![],
            item.clone(),
        );
        let value = AcornValue::new_constant(
            ModuleId(FIRST_NORMAL.get() + 1),
            "value".into(),
            vec![],
            item.clone(),
        );
        let first = bindings.codegen_position();
        bindings.add_alias(
            "first_alias",
            ModuleId(FIRST_NORMAL.get() + 1),
            "value".into(),
            PotentialValue::Resolved(value.clone()),
        );
        let with_alias = bindings.codegen_position();
        bindings.import_module("later", ModuleId(FIRST_NORMAL.get() + 1));
        bindings.add_type_alias("Alias", item.clone());
        bindings.add_alias(
            "second_alias",
            ModuleId(FIRST_NORMAL.get() + 1),
            "value".into(),
            PotentialValue::Resolved(value.clone()),
        );
        bindings.set_default(ModuleId(FIRST_NORMAL.get() + 1), "Item".into());
        bindings.add_constant("future", vec![], AcornType::Bool, None, None);
        let early = bindings.for_codegen_at(first, &ProofScope::default());
        assert_eq!(early.value_to_code(&value).unwrap(), "early.value");
        assert_eq!(early.value_to_code(&numeral).unwrap(), "early.Item.0");
        assert_eq!(
            bindings
                .for_codegen_at(with_alias, &ProofScope::default())
                .value_to_code(&value)
                .unwrap(),
            "first_alias"
        );
        assert_eq!(bindings.value_to_code(&numeral).unwrap(), "0");
        let future =
            AcornValue::new_constant(FIRST_NORMAL, "future".into(), vec![], AcornType::Bool);
        assert!(early.value_to_code(&future).is_err());
        assert!(!early.name_in_use("future"));
    }

    #[test]
    fn pattern_binding_is_transactional_and_cannot_shadow_stack_names() {
        let mut env = crate::environment::Environment::new_test();
        env.add("inductive Pair {\n pair(Bool, Bool)\n }\n");
        env.add("let pair: Pair = axiom");
        for args in [
            "first, first",
            "first, true",
            "first, outer",
            "first",
            "first, missing(value)",
        ] {
            let mut stack = Stack::new();
            stack.insert("outer".to_string(), AcornType::Bool);
            let expression =
                Expression::expect_value(&format!("match pair {{ Pair.pair({args}) {{ true }} }}"));
            assert!(
                env.bindings
                    .evaluate_value_with_stack(&mut stack, &expression, None, &Project::new_mock())
                    .is_err(),
                "{args}"
            );
            assert_eq!(stack.names(), vec!["outer"]);
        }
        let mut stack = Stack::new();
        stack.insert("outer".to_string(), AcornType::Bool);
        let expression = Expression::expect_value(
            "match pair { Pair.pair(first, second) { first and second } }",
        );
        let value = env
            .bindings
            .evaluate_value_with_stack(&mut stack, &expression, None, &Project::new_mock())
            .unwrap();
        assert_eq!(value.get_type(), AcornType::Bool);
        assert_eq!(stack.names(), vec!["outer"]);
    }

    #[test]
    fn match_case_body_failure_restores_outer_stack() {
        let mut env = crate::environment::Environment::new_test();
        env.add("inductive Foo {\n bar(Bool)\n }\n");
        let mut stack = Stack::new();
        stack.insert(
            "value".to_string(),
            AcornType::Data(Datatype::new(FIRST_NORMAL, "Foo".to_string()), vec![]),
        );
        let expression = Expression::expect_value("match value { Foo.bar(local) { unknown } }");
        let error = env
            .bindings
            .evaluate_value_with_stack(&mut stack, &expression, None, &Project::new_mock())
            .unwrap_err();
        assert!(error.to_string().contains("unknown"));
        assert_eq!(stack.names(), vec!["value"]);
    }

    #[test]
    fn repeated_constructor_cases_restore_outer_stack() {
        let mut env = crate::environment::Environment::new_test();
        env.add("inductive Foo {\n bar(Bool)\n }\n");
        let mut stack = Stack::new();
        stack.insert(
            "value".to_string(),
            AcornType::Data(Datatype::new(FIRST_NORMAL, "Foo".to_string()), vec![]),
        );
        let expression = Expression::expect_value(
            "match value { Foo.bar(first) { first } Foo.bar(second) { second } }",
        );
        let error = env
            .bindings
            .evaluate_value_with_stack(&mut stack, &expression, None, &Project::new_mock())
            .unwrap_err();
        assert!(error
            .to_string()
            .contains("multiple cases for the same constructor"));
        assert_eq!(stack.names(), vec!["value"]);
    }

    #[test]
    fn constructors_record_type_index_and_exhaustive_count() {
        let mut env = crate::environment::Environment::new_test();
        env.add("inductive Foo {\n bar(Bool)\n baz\n }\n");
        env.add("structure Pair {\n first: Bool\n second: Bool\n }\n");
        let foo = AcornType::Data(Datatype::new(FIRST_NORMAL, "Foo".to_string()), vec![]);
        assert_eq!(
            env.bindings
                .constant_info_by_spelling("Foo.bar")
                .unwrap()
                .constructor,
            Some((foo.clone(), 0, 2))
        );
        assert_eq!(
            env.bindings
                .constant_info_by_spelling("Foo.baz")
                .unwrap()
                .constructor,
            Some((foo, 1, 2))
        );
        assert_eq!(
            env.bindings
                .constant_info_by_spelling("Pair.new")
                .unwrap()
                .constructor,
            Some((
                AcornType::Data(Datatype::new(FIRST_NORMAL, "Pair".to_string()), vec![]),
                0,
                1
            ))
        );
        assert!(env
            .bindings
            .constant_info_by_spelling("Pair.first")
            .unwrap()
            .constructor
            .is_none());
    }

    #[test]
    fn pattern_arguments_infer_constructor_parameter_types() {
        let mut env = crate::environment::Environment::new_test();
        env.add("inductive Foo {\n end\n pair(Bool, Foo)\n }\n");
        let foo = AcornType::Data(Datatype::new(FIRST_NORMAL, "Foo".to_string()), vec![]);
        let expression = Expression::expect_value("Foo.pair(left, right)");
        let (constructor, args, index, total) = env
            .bindings
            .evaluate_pattern(&Project::new_mock(), &foo, &expression)
            .unwrap();
        assert_eq!(
            args,
            vec![
                ("left".to_string(), AcornType::Bool),
                ("right".to_string(), foo)
            ]
        );
        assert_eq!((index, total), (1, 2));
        assert_eq!(
            constructor,
            env.bindings
                .get_constant_value("Foo.pair")
                .and_then(|potential| potential.resolved())
                .unwrap()
        );
        assert!(!env.bindings.has_identifier("left"));
        assert!(!env.bindings.has_identifier("right"));
    }

    #[test]
    fn nullary_patterns_preserve_the_existing_stack() {
        let mut env = crate::environment::Environment::new_test();
        env.add("inductive Foo {\n end\n pair(Bool, Foo)\n }\n");
        let mut stack = Stack::new();
        stack.insert("outer".to_string(), AcornType::Bool);
        let expression = Expression::expect_value(
            "match Foo.end { Foo.end { outer } Foo.pair(left, right) { left } }",
        );
        env.bindings
            .evaluate_value_with_stack(&mut stack, &expression, None, &Project::new_mock())
            .unwrap();
        assert_eq!(stack.names(), vec!["outer"]);
    }

    #[test]
    fn test_env_types() {
        let mut b = BindingMap::new(FIRST_NORMAL);
        b.assert_type_ok("Bool");
        b.assert_type_ok("Bool -> Bool");
        b.assert_type_ok("Bool -> (Bool -> Bool)");
        b.assert_type_ok("(Bool -> Bool) -> (Bool -> Bool)");
        b.assert_type_ok("(Bool, Bool) -> Bool");
        b.assert_type_bad("Bool, Bool -> Bool");
        b.assert_type_bad("(Bool, Bool)");
    }
    #[test]
    fn pattern_evaluation_validates_arguments_without_binding_them() {
        let mut env = crate::environment::Environment::new_test();
        env.add("inductive Foo {\n end\n pair(Bool, Foo)\n }\n");
        env.add("let existing: Bool = true");
        let foo = AcornType::Data(Datatype::new(FIRST_NORMAL, "Foo".to_string()), vec![]);
        let project = Project::new_mock();
        let pattern = Expression::expect_value("Foo.pair(left, right)");
        let (constructor, args, index, total) = env
            .bindings
            .evaluate_pattern(&project, &foo, &pattern)
            .unwrap();
        assert_eq!(
            args,
            vec![
                ("left".to_string(), AcornType::Bool),
                ("right".to_string(), foo.clone())
            ]
        );
        assert_eq!((index, total), (1, 2));
        assert_eq!(
            constructor,
            env.bindings
                .get_constant_value("Foo.pair")
                .and_then(|potential| potential.resolved())
                .unwrap()
        );
        assert!(!env.bindings.has_identifier("left"));
        assert!(!env.bindings.has_identifier("right"));
        for invalid in [
            "Foo.pair",
            "Foo.pair(one)",
            "Foo.pair(same, same)",
            "Foo.pair(true, value)",
            "Foo.pair(existing, value)",
        ] {
            let pattern = Expression::expect_value(invalid);
            assert!(
                env.bindings
                    .evaluate_pattern(&project, &foo, &pattern)
                    .is_err(),
                "{invalid}"
            );
        }
    }
}

#[cfg(test)]
mod name_insertion_tests {
    use super::*;
    use std::panic::{catch_unwind, AssertUnwindSafe};

    #[test]
    fn only_the_first_visible_alias_can_shorten_a_typeclass_member() {
        let mut b = BindingMap::new(ModuleId(3));
        let class = Typeclass {
            module_id: ModuleId(4),
            name: "Label".into(),
        };
        let member = GlobalName::new(ModuleId(4), LocalName::attribute("Label", "flag"));
        b.import_module("source", ModuleId(4));
        let before = b.codegen_position();
        b.add_typeclass("Named", class.clone());
        b.add_typeclass("Alias", class.clone());
        let early = b.for_codegen_at(before, b.proof_scope());
        assert_eq!(
            early.name_to_expr(&member).unwrap().to_string(),
            "source.Label.flag"
        );
        assert_eq!(early.get_name_for_typeclass(&class), None);
        let full = b.for_codegen_at(b.codegen_position(), b.proof_scope());
        for view in [&b, &full] {
            assert_eq!(
                view.name_to_expr(&member).unwrap().to_string(),
                "Named.flag"
            );
            assert_eq!(view.get_name_for_typeclass(&class), Some("Named"));
            assert!(view
                .name_to_expr(&GlobalName::new(
                    ModuleId(5),
                    LocalName::attribute("Label", "flag")
                ))
                .is_err());
        }
    }

    fn reject_without_name_mutation(bindings: &mut BindingMap, add: impl FnOnce(&mut BindingMap)) {
        let types = bindings.typename_to_type.clone();
        let reverse = bindings.type_to_typename.clone();
        let datatype_aliases = bindings.datatype_aliases.clone();
        let typeclass_aliases = bindings.typeclass_aliases.clone();
        let aliases = bindings.constant_to_alias.clone();
        let spellings = bindings.constant_spellings.clone();
        let members = bindings.member_names.clone();
        let unqualified = bindings.unqualified_names.clone();
        let positions = bindings.name_positions.clone();
        let position = bindings.position;
        let class_names = bindings.name_to_typeclass.clone();
        let modules = bindings.name_to_module.clone();
        let module_reverse = bindings.module_to_name.clone();
        let scope = bindings.proof_scope.clone();
        let records = |b: &BindingMap| {
            let mut records = b
                .constant_definitions
                .iter()
                .map(|(name, info)| {
                    (
                        name.clone(),
                        info.value.clone(),
                        info.canonical,
                        info.checked_instance_alias,
                        info.theorem,
                        info.definition.clone(),
                        info.constructor.clone(),
                    )
                })
                .collect::<Vec<_>>();
            records.sort_by(|left, right| left.0.cmp(&right.0));
            records
        };
        let constant_definitions = records(bindings);
        let instance_attribute_definitions = bindings.instance_attribute_definitions.clone();
        assert!(catch_unwind(AssertUnwindSafe(|| add(bindings))).is_err());
        assert_eq!(bindings.typename_to_type, types);
        assert_eq!(bindings.type_to_typename, reverse);
        assert_eq!(bindings.datatype_aliases, datatype_aliases);
        assert_eq!(bindings.typeclass_aliases, typeclass_aliases);
        assert_eq!(bindings.constant_to_alias, aliases);
        assert_eq!(bindings.constant_spellings, spellings);
        assert_eq!(bindings.name_positions, positions);
        assert_eq!(bindings.member_names, members);
        assert_eq!(bindings.unqualified_names, unqualified);
        assert_eq!(bindings.position, position);
        assert_eq!(bindings.name_to_typeclass, class_names);
        assert_eq!(bindings.name_to_module, modules);
        assert_eq!(bindings.module_to_name, module_reverse);
        assert_eq!(bindings.proof_scope, scope);
        assert_eq!(records(bindings), constant_definitions);
        assert_eq!(
            bindings.instance_attribute_definitions,
            instance_attribute_definitions
        );
    }

    #[test]
    fn rejected_type_insertion_preserves_reverse_names_and_positions() {
        let mut bindings = BindingMap::new(FIRST_NORMAL);
        bindings.add_data_type("Data");
        bindings.add_constant("value", vec![], AcornType::Bool, None, None);
        bindings.add_typeclass(
            "Class",
            Typeclass {
                module_id: FIRST_NORMAL,
                name: "Class".into(),
            },
        );
        bindings.import_module("dependency", ModuleId(FIRST_NORMAL.get() + 1));
        for name in ["Data", "value", "Class", "dependency"] {
            reject_without_name_mutation(&mut bindings, |b| {
                b.add_data_type(name);
            });
            reject_without_name_mutation(&mut bindings, |b| {
                b.add_arbitrary_type(name);
            });
            reject_without_name_mutation(&mut bindings, |b| {
                b.add_potential_type(name, 1);
            });
        }
        assert_eq!(
            bindings
                .type_to_typename
                .get(&AcornType::Data(
                    Datatype::new(FIRST_NORMAL, "Data".into()),
                    vec![]
                ))
                .map(String::as_str),
            Some("Data")
        );
    }

    #[test]
    fn rejected_declaration_insertions_preserve_all_name_metadata() {
        let mut bindings = BindingMap::new(FIRST_NORMAL);
        bindings.add_data_type("Data");
        bindings.add_constant("value", vec![], AcornType::Bool, None, None);
        bindings.add_typeclass(
            "Class",
            Typeclass {
                module_id: FIRST_NORMAL,
                name: "Class".into(),
            },
        );
        bindings.import_module("dependency", ModuleId(FIRST_NORMAL.get() + 1));
        for name in ["Data", "value", "Class", "dependency"] {
            reject_without_name_mutation(&mut bindings, |b| {
                b.add_type_alias(
                    name,
                    AcornType::Data(
                        Datatype::new(ModuleId(FIRST_NORMAL.get() + 1), "Foreign".into()),
                        vec![],
                    ),
                )
            });
            reject_without_name_mutation(&mut bindings, |b| {
                b.add_typeclass(
                    name,
                    Typeclass {
                        module_id: ModuleId(FIRST_NORMAL.get() + 1),
                        name: "Foreign".into(),
                    },
                )
            });
            reject_without_name_mutation(&mut bindings, |b| {
                b.add_constant(name, vec![], AcornType::Bool, None, None)
            });
            reject_without_name_mutation(&mut bindings, |b| {
                b.add_alias(
                    name,
                    ModuleId(FIRST_NORMAL.get() + 1),
                    "external".into(),
                    PotentialValue::Resolved(AcornValue::new_constant(
                        ModuleId(FIRST_NORMAL.get() + 1),
                        "external".into(),
                        vec![],
                        AcornType::Bool,
                    )),
                )
            });
            reject_without_name_mutation(&mut bindings, |b| {
                b.import_module(name, ModuleId(FIRST_NORMAL.get() + 2))
            });
        }
    }
    #[test]
    fn generated_names_skip_modules_types_classes_and_values() {
        let mut bindings = BindingMap::new(FIRST_NORMAL);
        for prefix in ['x', 'k'] {
            bindings.import_module(&format!("{}0", prefix), ModuleId(FIRST_NORMAL.get() + 1));
            bindings.add_type_alias(&format!("{}1", prefix), AcornType::Bool);
            bindings.add_typeclass(
                &format!("{}2", prefix),
                Typeclass {
                    module_id: FIRST_NORMAL,
                    name: format!("{}Class", prefix),
                },
            );
            bindings.add_constant(&format!("{}3", prefix), vec![], AcornType::Bool, None, None);
            let types = vec![AcornType::Bool, AcornType::Bool];
            let body = Box::new(AcornValue::Variable(1, AcornType::Bool));
            let term = if prefix == 'x' {
                AcornValue::ForAll(types, body)
            } else {
                AcornValue::Exists(types, body)
            };
            let code = bindings.value_to_code(&term).unwrap();
            assert!(code.contains(&format!("{prefix}4:")), "{code}");
            assert!(code.contains(&format!("{prefix}5:")), "{code}");
            assert_eq!(code.matches(&format!("{prefix}5")).count(), 2, "{code}");
        }
    }
}

#[cfg(test)]
mod constant_metadata_tests {
    use super::*;
    use crate::constant_name::LocalConstantName;

    #[test]
    fn typed_declarations_preserve_phantom_bounds_without_granting_membership() {
        let mut bindings = BindingMap::new(FIRST_NORMAL);
        bindings.add_data_type("State");
        let class = Typeclass {
            module_id: ModuleId(FIRST_NORMAL.get() + 1),
            name: "Marked".into(),
        };
        let params = vec![
            TypeParam {
                name: "Z".into(),
                typeclass: Some(class.clone()),
            },
            TypeParam::unconstrained("A"),
        ];
        let name = LocalConstantName::instance(&class, "flag", "State");
        bindings.add_constant_named(&name, params.clone(), AcornType::Bool, None, None);
        let PotentialValue::Unresolved(value) =
            bindings.get_constant_value("State.Marked.flag").unwrap()
        else {
            panic!("phantom parameters must remain unresolved");
        };
        assert_eq!(value.params, params);
        assert_eq!(value.global_name().module_id, FIRST_NORMAL);
        assert_eq!(value.global_name().local_name, name);
        assert_eq!(
            value.global_name().local_name.to_string(),
            "State.Marked.flag"
        );
        assert_eq!(value.generic_type, AcornType::Bool);
        assert!(bindings.get_constant_value_named(&name).is_none());
    }

    #[test]
    fn declaration_formals_survive_caching_and_are_not_inferred_from_the_signature() {
        let mut bindings = BindingMap::new(FIRST_NORMAL);
        let class = Typeclass {
            module_id: ModuleId(FIRST_NORMAL.get() + 1),
            name: "Marked".into(),
        };
        let params = vec![
            TypeParam {
                name: "Z".into(),
                typeclass: Some(class),
            },
            TypeParam::unconstrained("A"),
        ];
        bindings.add_constant_named(
            &LocalConstantName::unqualified("flag"),
            params.clone(),
            AcornType::Bool,
            None,
            None,
        );
        let mut retrieved = bindings.get_constant_value("flag").unwrap();
        assert_eq!(retrieved.unresolved_params(), params);
        if let PotentialValue::Unresolved(value) = &mut retrieved {
            value.params.clear();
        }
        assert_eq!(
            bindings
                .get_constant_value("flag")
                .unwrap()
                .unresolved_params(),
            params
        );
        assert_eq!(bindings.get_params("flag"), params);
        bindings.add_constant(
            "plain",
            vec![],
            AcornType::Bool,
            Some(AcornValue::Bool(true)),
            None,
        );
        assert!(bindings
            .get_constant_value("plain")
            .unwrap()
            .unresolved_params()
            .is_empty());
        assert!(bindings
            .get_definition_and_params("plain")
            .unwrap()
            .1
            .is_empty());
    }
}

#[cfg(test)]
mod alias_metadata_tests {
    use super::*;
    use crate::constant_name::LocalConstantName;

    #[test]
    fn aliases_preserve_values_without_owning_declarations_or_instance_members() {
        let mut owner = BindingMap::new(FIRST_NORMAL);
        owner.add_data_type("State");
        let class = Typeclass {
            module_id: ModuleId(FIRST_NORMAL.get() + 1),
            name: "Marked".into(),
        };
        let params = vec![
            TypeParam {
                name: "Z".into(),
                typeclass: Some(class.clone()),
            },
            TypeParam::unconstrained("A"),
        ];
        let member = LocalConstantName::instance(&class, "flag", "State");
        owner.add_constant_named(&member, params.clone(), AcornType::Bool, None, None);
        owner.add_instance_scope("State", class.clone(), "State.Marked".into());
        let value = owner.get_constant_value("State.Marked.flag").unwrap();
        owner.add_alias(
            "State.Marked.alias",
            FIRST_NORMAL,
            "State.Marked.flag".into(),
            value.clone(),
        );
        assert_eq!(owner.get_constant_value("State.Marked.alias"), Some(value));
        assert!(owner.is_constant("State.Marked.flag"));
        assert!(!owner.is_constant("State.Marked.alias"));
        assert!(owner.unresolved_params("State.Marked.alias").is_empty());
        assert!(owner.get_definition("State.Marked.alias").is_none());
        assert!(owner
            .get_definition_and_params("State.Marked.alias")
            .is_none());
        assert_eq!(
            owner
                .get_constant_value("State.Marked.alias")
                .unwrap()
                .unresolved_params(),
            params
        );
        let mut importer = BindingMap::new(ModuleId(FIRST_NORMAL.get() + 2));
        importer.import_instance_members(&owner);
        assert_eq!(importer.imported_instance_members.len(), 1);
        assert!(importer
            .imported_instance_members
            .contains_key(&(FIRST_NORMAL, "State.Marked.flag".into())));
        assert!(!importer
            .imported_instance_members
            .contains_key(&(FIRST_NORMAL, "State.Marked.alias".into())));
        let mut unknown = HashMap::new();
        owner
            .find_unknown_local_constants(
                &AcornValue::constant(
                    FIRST_NORMAL,
                    "State.Marked.alias".into(),
                    vec![],
                    AcornType::Bool,
                ),
                &mut unknown,
            )
            .unwrap();
        assert_eq!(unknown.get("State.Marked.alias"), Some(&AcornType::Bool));
    }
}

#[cfg(test)]
mod insertion_value_tests {
    use super::*;
    use crate::constant_name::LocalConstantName;

    #[test]
    fn inserted_values_are_complete_independent_and_do_not_grant_membership() {
        let mut bindings = BindingMap::new(FIRST_NORMAL);
        let class = Typeclass {
            module_id: ModuleId(FIRST_NORMAL.get() + 1),
            name: "Marked".into(),
        };
        let formals = vec![TypeParam {
            name: "Unused".into(),
            typeclass: Some(class.clone()),
        }];
        let name = LocalConstantName::instance(&class, "flag", "Data");
        let mut returned =
            bindings.add_constant_value(&name, formals.clone(), AcornType::Bool, None, None);
        assert_eq!(
            returned,
            bindings.get_constant_value(&name.to_string()).unwrap()
        );
        assert_eq!(returned.unresolved_params(), formals);
        assert!(bindings.get_constant_value_named(&name).is_none());
        if let PotentialValue::Unresolved(value) = &mut returned {
            value.params.clear();
        } else {
            panic!("phantom parameters must remain pending");
        }
        assert_eq!(
            bindings
                .get_constant_value(&name.to_string())
                .unwrap()
                .unresolved_params(),
            formals
        );
        let value = bindings.add_constant_value(
            &LocalConstantName::unqualified("plain"),
            vec![],
            AcornType::Bool,
            None,
            None,
        );
        assert_eq!(value.resolved().unwrap().get_type(), AcornType::Bool);
    }
}

#[cfg(test)]
mod theorem_metadata_tests {
    use super::*;

    #[test]
    fn a_foreign_member_cannot_resolve_by_local_spelling() {
        let mut bindings = BindingMap::new(FIRST_NORMAL);
        let receiver = Datatype::new(ModuleId(FIRST_NORMAL.get() + 1), "State".into());
        let extension = GlobalName::datatype_attribute(FIRST_NORMAL, &receiver, "flag");
        let foreign = GlobalName::datatype_attribute(receiver.module_id, &receiver, "flag");
        bindings.add_constant_named(&extension.local_name, vec![], AcornType::Bool, None, None);
        assert!(bindings.declared_value(&extension).is_some());
        assert!(bindings.declared_value(&foreign).is_none());
    }

    #[test]
    fn theorem_flags_follow_declaration_visibility_and_not_alias_ownership() {
        let mut bindings = BindingMap::new(FIRST_NORMAL);
        bindings.add_constant("claim", vec![], AcornType::Bool, None, None);
        let before_mark = bindings.clone();
        assert!(!before_mark.is_theorem("claim"));
        bindings.mark_as_theorem("claim");
        assert!(bindings.is_theorem("claim"));
        let position = bindings.position;
        bindings.add_alias(
            "alias",
            FIRST_NORMAL,
            "claim".into(),
            bindings.get_constant_value("claim").unwrap(),
        );
        assert!(!bindings.is_theorem("alias"));
        assert!(!bindings.is_constant("alias"));
        assert!(!bindings.is_theorem("missing"));
        bindings.add_constant("later", vec![], AcornType::Bool, None, None);
        bindings.mark_as_theorem("later");
        let earlier = bindings.for_codegen_at(position, &ProofScope::default());
        assert!(earlier.is_theorem("claim"));
        assert!(!earlier.is_theorem("later"));
        assert!(!earlier.has_constant_name("alias"));
    }
}

#[cfg(test)]
mod member_index_tests {
    use super::*;
    use crate::constant_name::{GlobalConstantName, LocalConstantName};

    #[test]
    fn member_inventory_is_sorted_alias_aware_and_lexically_pruned() {
        let mut bindings = BindingMap::new(FIRST_NORMAL);
        bindings.add_constant_named(
            &LocalConstantName::attribute("State", "zeta"),
            vec![],
            AcornType::Bool,
            None,
            None,
        );
        bindings.add_constant("State.alpha", vec![], AcornType::Bool, None, None);
        let position = bindings.position;
        bindings.add_alias_named(
            &LocalConstantName::attribute("State", "middle"),
            GlobalConstantName::new(FIRST_NORMAL, LocalConstantName::attribute("State", "alpha")),
            bindings.get_constant_value("State.alpha").unwrap(),
        );
        assert_eq!(
            bindings.member_names["State"]
                .keys()
                .map(String::as_str)
                .collect::<Vec<_>>(),
            ["alpha", "middle", "zeta"]
        );
        assert!(!bindings.is_constant("State.middle"));
        let earlier = bindings.for_codegen_at(position, &ProofScope::default());
        assert_eq!(
            earlier.member_names["State"]
                .keys()
                .map(String::as_str)
                .collect::<Vec<_>>(),
            ["alpha", "zeta"]
        );
        assert!(!earlier.has_constant_name("State.middle"));
        let class = Typeclass {
            module_id: ModuleId(FIRST_NORMAL.get() + 1),
            name: "Marked".into(),
        };
        let member = LocalConstantName::instance(&class, "flag", "State");
        bindings.add_constant_named(&member, vec![], AcornType::Bool, None, None);
        assert!(bindings.member_names["State.Marked"].contains_key("flag"));
        assert!(bindings.get_constant_value_named(&member).is_none());
    }
}

#[cfg(test)]
mod unqualified_index_tests {
    use super::*;

    #[test]
    fn unqualified_inventory_keeps_aliases_and_excludes_future_members() {
        let mut bindings = BindingMap::new(FIRST_NORMAL);
        bindings.add_constant("zeta", vec![], AcornType::Bool, None, None);
        bindings.add_alias(
            "alpha",
            FIRST_NORMAL,
            "zeta".into(),
            bindings.get_constant_value("zeta").unwrap(),
        );
        let position = bindings.position;
        bindings.add_constant("State.member", vec![], AcornType::Bool, None, None);
        bindings.add_constant("later", vec![], AcornType::Bool, None, None);
        assert_eq!(
            bindings
                .unqualified_names
                .keys()
                .map(String::as_str)
                .collect::<Vec<_>>(),
            ["alpha", "later", "zeta"]
        );
        let earlier = bindings.for_codegen_at(position, &ProofScope::default());
        assert_eq!(
            earlier
                .unqualified_names
                .keys()
                .map(String::as_str)
                .collect::<Vec<_>>(),
            ["alpha", "zeta"]
        );
        assert!(!earlier.is_constant("alpha"));
        assert!(earlier.member_names.is_empty());
    }
}

#[cfg(test)]
mod constant_storage_tests {
    use super::*;
    use crate::constant_name::LocalConstantName;

    #[test]
    fn imported_member_positions_are_independent_of_hash_and_insertion_order() {
        let owner = |reverse: bool| {
            let mut bindings = BindingMap::new(FIRST_NORMAL);
            let class = Typeclass {
                module_id: ModuleId(FIRST_NORMAL.get() + 1),
                name: "Marked".into(),
            };
            let targets = if reverse {
                ["Zeta", "Alpha"]
            } else {
                ["Alpha", "Zeta"]
            };
            for target in targets {
                bindings.add_data_type(target);
                for member in ["zeta", "alpha"] {
                    bindings.add_constant_named(
                        &LocalConstantName::instance(&class, member, target),
                        vec![],
                        AcornType::Bool,
                        None,
                        None,
                    );
                }
                bindings.add_instance_scope(target, class.clone(), format!("{}.Marked", target));
                bindings.add_alias(
                    &format!("{}.Marked.alias", target),
                    FIRST_NORMAL,
                    format!("{}.Marked.alpha", target),
                    bindings
                        .get_constant_value(&format!("{}.Marked.alpha", target))
                        .unwrap(),
                );
            }
            bindings
        };
        let mut first = BindingMap::new(ModuleId(FIRST_NORMAL.get() + 2));
        first.import_instance_members(&owner(false));
        let mut second = BindingMap::new(ModuleId(FIRST_NORMAL.get() + 2));
        second.import_instance_members(&owner(true));
        assert_eq!(
            first.instance_member_positions,
            second.instance_member_positions
        );
        assert_eq!(
            first.imported_instance_members,
            second.imported_instance_members
        );
        let mut names = first
            .instance_member_positions
            .iter()
            .map(|((_, name), position)| (*position, name.as_str()))
            .collect::<Vec<_>>();
        names.sort();
        assert_eq!(
            names.iter().map(|(_, name)| *name).collect::<Vec<_>>(),
            [
                "Alpha.Marked.alpha",
                "Alpha.Marked.zeta",
                "Zeta.Marked.alpha",
                "Zeta.Marked.zeta"
            ]
        );
        let earlier = first.for_codegen_at(names[1].0, &first.proof_scope);
        assert_eq!(earlier.imported_instance_members.len(), 2);
        assert!(earlier
            .imported_instance_members
            .contains_key(&(FIRST_NORMAL, "Alpha.Marked.zeta".into())));
        assert!(!earlier
            .imported_instance_members
            .contains_key(&(FIRST_NORMAL, "Zeta.Marked.alpha".into())));
    }
}

#[cfg(test)]
mod structured_lookup_tests {
    use super::*;
    use crate::constant_name::{GlobalConstantName, LocalConstantName};

    #[test]
    fn checked_alias_provenance_requires_publication_and_survives_cloning() {
        let mut bindings = BindingMap::new(FIRST_NORMAL);
        bindings.add_data_type("State");
        let class = Typeclass {
            module_id: ModuleId(FIRST_NORMAL.get() + 1),
            name: "Marked".into(),
        };
        let member = LocalConstantName::instance(&class, "flag", "State");
        let target =
            GlobalConstantName::new(FIRST_NORMAL, LocalConstantName::unqualified("existing"));
        let value = PotentialValue::constant_named(target.clone(), AcornType::Bool, vec![]);
        bindings.add_checked_instance_alias(&member, target.clone(), value.clone());
        assert!(bindings.get_constant_value_named(&member).is_none());
        let unpublished = bindings.clone();
        bindings.add_instance_scope("State", class.clone(), "State.Marked".into());
        assert_eq!(
            bindings.clone().get_constant_value_named(&member),
            Some(value.clone())
        );
        assert!(unpublished.get_constant_value_named(&member).is_none());
        for raw in [false, true] {
            let mut arbitrary = BindingMap::new(FIRST_NORMAL);
            arbitrary.add_data_type("State");
            let local = if raw {
                LocalConstantName::unqualified("State.Marked.flag")
            } else {
                member.clone()
            };
            arbitrary.add_alias_named(&local, target.clone(), value.clone());
            arbitrary.add_instance_scope("State", class.clone(), "State.Marked".into());
            assert!(arbitrary.get_constant_value("State.Marked.flag").is_some());
            assert!(arbitrary.get_constant_value_named(&member).is_none());
        }
    }

    #[test]
    fn matching_alias_identity_cannot_own_an_instance_member() {
        let mut bindings = BindingMap::new(FIRST_NORMAL);
        bindings.add_data_type("State");
        let class = Typeclass {
            module_id: ModuleId(FIRST_NORMAL.get() + 1),
            name: "Marked".into(),
        };
        let local = LocalConstantName::instance(&class, "flag", "State");
        let global = GlobalConstantName::new(FIRST_NORMAL, local.clone());
        bindings.add_alias_named(
            &local,
            global.clone(),
            PotentialValue::constant_named(global, AcornType::Bool, vec![]),
        );
        bindings.add_instance_scope("State", class, "State.Marked".into());
        assert!(bindings.get_constant_value("State.Marked.flag").is_some());
        assert!(bindings.get_constant_value_named(&local).is_none());
    }
}

#[cfg(test)]
mod structured_expression_tests {
    use super::*;
    use crate::constant_name::{GlobalConstantName, LocalConstantName};

    #[test]
    fn local_member_names_have_real_member_expression_nodes() {
        let bindings = BindingMap::new(FIRST_NORMAL);
        let name =
            GlobalConstantName::new(FIRST_NORMAL, LocalConstantName::attribute("Count", "step"));
        let expression = bindings.name_to_expr(&name).unwrap();
        assert_eq!(expression.to_string(), "Count.step");
        let Expression::Binary(left, dot, right) = expression else {
            panic!("expected member node")
        };
        assert_eq!(dot.token_type, TokenType::Dot);
        assert_eq!(left.to_string(), "Count");
        assert_eq!(right.to_string(), "step");
        assert!(matches!(*left, Expression::Singleton(_)));
        assert!(matches!(*right, Expression::Singleton(_)));
    }

    #[test]
    fn numeric_members_keep_numeral_nodes_and_visible_default_rules() {
        let mut bindings = BindingMap::new(FIRST_NORMAL);
        let name =
            GlobalConstantName::new(FIRST_NORMAL, LocalConstantName::attribute("Count", "0"));
        let explicit = bindings.name_to_expr(&name).unwrap();
        assert_eq!(explicit.to_string(), "Count.0");
        let Expression::Binary(_, _, right) = explicit else {
            panic!("expected scoped numeral")
        };
        assert!(
            matches!(*right, Expression::Singleton(ref token) if token.token_type == TokenType::Numeral)
        );
        bindings.set_default(FIRST_NORMAL, "Count".into());
        let defaulted = bindings.name_to_expr(&name).unwrap();
        assert_eq!(defaulted.to_string(), "0");
        assert!(
            matches!(defaulted, Expression::Singleton(ref token) if token.token_type == TokenType::Numeral)
        );
    }
}

#[cfg(test)]
mod typed_storage_tests {
    use super::*;
    use crate::constant_name::{GlobalConstantName, LocalConstantName};
    use std::panic::{catch_unwind, AssertUnwindSafe};

    fn check_indexes(bindings: &BindingMap) {
        assert_eq!(
            bindings.constant_spellings.len(),
            bindings.constant_definitions.len() + bindings.instance_attribute_definitions.len()
        );
        for (spelling, name) in &bindings.constant_spellings {
            assert_eq!(&name.to_string(), spelling);
            assert!(bindings.stored_info(name).is_some());
        }
        for name in bindings.constant_definitions.keys() {
            assert!(!matches!(name, LocalName::Instance(..)));
            assert_eq!(
                bindings.constant_spellings.get(&name.to_string()),
                Some(name)
            );
        }
        for name in bindings.instance_attribute_definitions.keys() {
            assert_eq!(name.datatype.module_id, bindings.module_id);
            let local = LocalName::instance(&name.typeclass, &name.attribute, &name.datatype.name);
            assert_eq!(
                bindings.constant_spellings.get(&local.to_string()),
                Some(&local)
            );
            assert_eq!(bindings.instance_key(&local).as_ref(), Some(name));
        }
    }

    #[test]
    fn spelling_index_preserves_exact_keys_and_rejects_collisions_atomically() {
        let mut bindings = BindingMap::new(FIRST_NORMAL);
        bindings.add_data_type("State");
        let class = Typeclass {
            module_id: ModuleId(FIRST_NORMAL.get() + 1),
            name: "Marked".into(),
        };
        let name = LocalConstantName::instance(&class, "flag", "State");
        bindings.add_constant_named(&name, vec![], AcornType::Bool, None, None);
        check_indexes(&bindings);
        let original = bindings.get_constant_value("State.Marked.flag").unwrap();
        assert!(bindings.get_constant_value_named(&name).is_none());
        let position = bindings.codegen_position();
        let spellings = bindings.constant_spellings.clone();
        let foreign = LocalConstantName::instance(
            &Typeclass {
                module_id: ModuleId(FIRST_NORMAL.get() + 2),
                name: "Marked".into(),
            },
            "flag",
            "State",
        );
        assert!(
            catch_unwind(AssertUnwindSafe(|| bindings.add_constant_named(
                &foreign,
                vec![],
                AcornType::Bool,
                None,
                None
            )))
            .is_err()
        );
        assert_eq!(bindings.codegen_position(), position);
        assert_eq!(bindings.constant_spellings, spellings);
        assert_eq!(
            bindings.get_constant_value("State.Marked.flag"),
            Some(original.clone())
        );
        assert!(bindings.stored_info(&foreign).is_none());
        bindings.add_instance_scope("State", class, "State.Marked".into());
        assert_eq!(bindings.get_constant_value_named(&name), Some(original));
        assert!(bindings
            .get_constant_value_named(&LocalConstantName::attribute("State.Marked", "flag"))
            .is_none());
        check_indexes(&bindings);
    }

    #[test]
    fn lexical_clones_prune_both_indexes_and_checked_alias_provenance() {
        let mut bindings = BindingMap::new(FIRST_NORMAL);
        bindings.add_data_type("State");
        let before = bindings.codegen_position();
        let class = Typeclass {
            module_id: ModuleId(FIRST_NORMAL.get() + 1),
            name: "Marked".into(),
        };
        let member = LocalConstantName::instance(&class, "flag", "State");
        let target = GlobalConstantName::new(FIRST_NORMAL, LocalConstantName::unqualified("prior"));
        let value = PotentialValue::constant_named(target.clone(), AcornType::Bool, vec![]);
        bindings.add_checked_instance_alias(&member, target, value.clone());
        bindings.add_instance_scope("State", class, "State.Marked".into());
        let prior = bindings.for_codegen_at(before, bindings.proof_scope());
        check_indexes(&prior);
        assert!(prior.get_constant_value("State.Marked.flag").is_none());
        assert!(prior.get_constant_value_named(&member).is_none());
        let current = bindings.for_codegen_at(bindings.codegen_position(), bindings.proof_scope());
        check_indexes(&current);
        assert_eq!(current.get_constant_value_named(&member), Some(value));
    }
}

#[cfg(test)]
mod canonical_alias_inventory_tests {
    use super::*;
    use crate::constant_name::{GlobalConstantName, LocalConstantName};

    #[test]
    fn preferred_aliases_distinguish_datatype_owners_and_rebuild_at_the_selected_position() {
        let mut bindings = BindingMap::new(ModuleId(20));
        let name = |owner| {
            GlobalConstantName::new(
                ModuleId(10),
                LocalConstantName::instance(
                    &Typeclass {
                        module_id: owner,
                        name: "Marked".into(),
                    },
                    "flag",
                    "State",
                ),
            )
        };
        let left = name(ModuleId(11));
        let right = name(ModuleId(12));
        assert_eq!(left.local_name.to_string(), right.local_name.to_string());
        for (alias, canonical) in [("left", left.clone()), ("right", right.clone())] {
            bindings.add_alias_named(
                &LocalConstantName::unqualified(alias),
                canonical.clone(),
                PotentialValue::constant_named(canonical, AcornType::Bool, vec![]),
            );
        }
        assert_eq!(
            bindings.constant_to_alias.get(&left).map(String::as_str),
            Some("left")
        );
        assert_eq!(
            bindings.constant_to_alias.get(&right).map(String::as_str),
            Some("right")
        );
        let position = bindings.name_positions["left"];
        let earlier = bindings.for_codegen_at(position, &ProofScope::default());
        assert_eq!(
            earlier.constant_to_alias.get(&left).map(String::as_str),
            Some("left")
        );
        assert!(!earlier.constant_to_alias.contains_key(&right));
        let full = bindings.for_codegen_at(bindings.codegen_position(), &ProofScope::default());
        assert_eq!(full.constant_to_alias, bindings.constant_to_alias);
        let opaque = GlobalConstantName::new(
            ModuleId(10),
            LocalConstantName::unqualified("State.Marked.flag"),
        );
        assert!(!bindings.constant_to_alias.contains_key(&opaque));
        assert!(bindings
            .get_constant_value_named(&left.local_name)
            .is_none());
    }

    #[test]
    fn a_family_alias_never_consumes_a_specialized_type_name() {
        let mut bindings = BindingMap::new(ModuleId(20));
        let class = Datatype::new(ModuleId(10), "Shape".into());
        bindings.add_type_alias(
            "Concrete",
            AcornType::Data(class.clone(), vec![AcornType::Bool]),
        );
        assert_eq!(bindings.datatype_alias(&class), None);
        bindings.add_potential_type_alias(
            "Shapes",
            PotentialType::Unresolved(UnresolvedType {
                datatype: class.clone(),
                params: vec![TypeParam::unconstrained("T")],
            }),
        );
        let later = bindings.for_codegen_at(bindings.codegen_position(), bindings.proof_scope());
        for view in [&bindings, &later] {
            assert_eq!(view.datatype_alias(&class), Some(("Shapes", 1)));
            let member = GlobalName::datatype_attribute(ModuleId(10), &class, "new");
            assert_eq!(
                view.name_to_expr(&member).unwrap().to_string(),
                "Shapes.new"
            );
        }
    }

    #[test]
    fn datatype_aliases_retain_the_first_visible_name_without_occupying_a_constant_key() {
        let mut bindings = BindingMap::new(ModuleId(20));
        let ty = AcornType::Data(Datatype::new(ModuleId(10), "Shape".into()), vec![]);
        bindings.add_type_alias("First", ty.clone());
        let first = bindings.codegen_position();
        bindings.add_type_alias("Later", ty);
        let data = Datatype::new(ModuleId(10), "Shape".into());
        let key = GlobalName::unqualified(ModuleId(10), "Shape".into());
        let earlier = bindings.for_codegen_at(first, &ProofScope::default());
        for view in [&bindings, &earlier] {
            assert_eq!(view.datatype_alias(&data), Some(("First", 0)));
            assert_eq!(view.constant_alias(&key), None);
        }
        assert!(!earlier.has_typename("Later"));
    }
}

#[cfg(test)]
mod instance_storage_tests {
    use super::*;
    use std::panic::{catch_unwind, AssertUnwindSafe};

    #[test]
    fn separate_instance_values_preserve_pending_formals_and_lexical_visibility() {
        let mut bindings = BindingMap::new(FIRST_NORMAL);
        bindings.add_data_type("State");
        let class = Typeclass {
            module_id: ModuleId(FIRST_NORMAL.get() + 1),
            name: "Marked".into(),
        };
        let member = LocalName::instance(&class, "flag", "State");
        let params = vec![TypeParam {
            name: "Phantom".into(),
            typeclass: Some(class.clone()),
        }];
        let before = bindings.codegen_position();
        bindings.add_constant_named(&member, params.clone(), AcornType::Bool, None, None);
        let value = bindings.get_constant_value("State.Marked.flag").unwrap();
        assert_eq!(value.unresolved_params(), params);
        assert!(matches!(value, PotentialValue::Unresolved(_)));
        assert!(bindings.get_definition("State.Marked.flag").is_none());
        assert!(bindings.get_constant_value_named(&member).is_none());
        assert!(!bindings
            .proof_scope()
            .has_membership(FIRST_NORMAL, "State", &class));
        let values = bindings.instance_attribute_definitions.clone();
        let spellings = bindings.constant_spellings.clone();
        let positions = bindings.name_positions.clone();
        assert!(
            catch_unwind(AssertUnwindSafe(|| bindings.add_constant_named(
                &member,
                vec![],
                AcornType::Bool,
                None,
                None
            )))
            .is_err()
        );
        assert_eq!(bindings.instance_attribute_definitions, values);
        assert_eq!(bindings.constant_spellings, spellings);
        assert_eq!(bindings.name_positions, positions);
        assert_eq!(
            bindings.get_constant_value("State.Marked.flag"),
            Some(value.clone())
        );
        bindings.add_instance_scope("State", class, "State.Marked".into());
        assert_eq!(
            bindings.get_constant_value_named(&member),
            Some(value.clone())
        );
        let earlier = bindings.for_codegen_at(before, bindings.proof_scope());
        assert!(earlier.instance_attribute_definitions.is_empty());
        assert!(earlier.get_constant_value("State.Marked.flag").is_none());
        let current = bindings.for_codegen_at(bindings.codegen_position(), bindings.proof_scope());
        assert_eq!(current.get_constant_value_named(&member), Some(value));
    }

    #[test]
    fn instance_alias_values_keep_target_identity_and_private_ownership() {
        let class = Typeclass {
            module_id: ModuleId(FIRST_NORMAL.get() + 1),
            name: "Marked".into(),
        };
        let member = LocalName::instance(&class, "flag", "State");
        let target = GlobalName::new(
            ModuleId(FIRST_NORMAL.get() + 2),
            LocalName::unqualified("existing"),
        );
        let value = PotentialValue::constant_named(target.clone(), AcornType::Bool, vec![]);
        for checked in [false, true] {
            let mut bindings = BindingMap::new(FIRST_NORMAL);
            bindings.add_data_type("State");
            if checked {
                bindings.add_checked_instance_alias(&member, target.clone(), value.clone());
            } else {
                bindings.add_alias_named(&member, target.clone(), value.clone());
            }
            assert_eq!(
                bindings.get_constant_value("State.Marked.flag"),
                Some(value.clone())
            );
            assert!(bindings.get_constant_value_named(&member).is_none());
            bindings.add_instance_scope("State", class.clone(), "State.Marked".into());
            assert_eq!(
                bindings.get_constant_value_named(&member),
                checked.then(|| value.clone())
            );
            assert!(!bindings.is_constant("State.Marked.flag"));
        }
    }
}

#[cfg(test)]
mod instance_metadata_tests {
    use super::*;

    #[test]
    fn complete_instance_records_keep_definitions_flags_and_alias_metadata_coherent() {
        let mut bindings = BindingMap::new(FIRST_NORMAL);
        let target_type = bindings.add_data_type("State");
        let class = Typeclass {
            module_id: ModuleId(FIRST_NORMAL.get() + 1),
            name: "Marked".into(),
        };
        let member = LocalName::instance(&class, "flag", "State");
        let param = TypeParam {
            name: "T".into(),
            typeclass: Some(class.clone()),
        };
        let before = bindings.codegen_position();
        bindings.add_constant_named(
            &member,
            vec![param.clone()],
            AcornType::Bool,
            Some(AcornValue::Bool(true)),
            Some((target_type.clone(), 0, 1)),
        );
        bindings.mark_as_theorem(&member.to_string());
        let key = bindings.instance_key(&member).unwrap();
        let record = bindings.instance_attribute_definitions.get(&key).unwrap();
        assert!(!bindings.constant_definitions.contains_key(&member));
        assert_eq!(Some(record), bindings.stored_info(&member));
        assert_eq!(record.value.unresolved_params(), [param]);
        assert_eq!(record.definition, Some(AcornValue::Bool(true)));
        assert_eq!(record.constructor, Some((target_type, 0, 1)));
        assert!(record.canonical && record.theorem && !record.checked_instance_alias);
        assert!(bindings.get_constant_value_named(&member).is_none());
        let retained = bindings.for_codegen_at(bindings.codegen_position(), bindings.proof_scope());
        assert_eq!(
            retained.instance_attribute_definitions.get(&key),
            Some(record)
        );
        let earlier = bindings.for_codegen_at(before, bindings.proof_scope());
        assert!(earlier.instance_attribute_definitions.is_empty());
        assert!(!earlier.constant_definitions.contains_key(&member));

        let alias = LocalName::instance(&class, "other", "State");
        let canonical = GlobalName::new(
            ModuleId(FIRST_NORMAL.get() + 2),
            LocalName::unqualified("known"),
        );
        let value = PotentialValue::constant_named(canonical.clone(), AcornType::Bool, vec![]);
        bindings.add_checked_instance_alias(&alias, canonical, value.clone());
        bindings.mark_as_theorem(&alias.to_string());
        let record = bindings
            .instance_attribute_definitions
            .get(&bindings.instance_key(&alias).unwrap())
            .unwrap();
        assert!(!bindings.constant_definitions.contains_key(&alias));
        assert_eq!(Some(record), bindings.stored_info(&alias));
        assert_eq!(record.value, value);
        assert!(!record.canonical && record.theorem && record.checked_instance_alias);
        assert!(record.definition.is_none() && record.constructor.is_none());
        bindings.add_instance_scope("State", class, "State.Marked".into());
        assert_eq!(bindings.get_constant_value_named(&alias), Some(value));
    }
}

#[cfg(test)]
mod instance_definition_tests {
    use super::*;

    #[test]
    fn instance_definitions_remain_available_during_preparation_without_publishing_values() {
        let mut bindings = BindingMap::new(FIRST_NORMAL);
        bindings.add_data_type("State");
        let class = Typeclass {
            module_id: ModuleId(FIRST_NORMAL.get() + 1),
            name: "Marked".into(),
        };
        let local = LocalName::instance(&class, "flag", "State");
        let param = TypeParam {
            name: "T".into(),
            typeclass: Some(class.clone()),
        };
        bindings.add_constant_named(
            &local,
            vec![param],
            AcornType::Bool,
            Some(AcornValue::Bool(true)),
            None,
        );
        assert_eq!(
            bindings.get_definition(&local.to_string()),
            Some(&AcornValue::Bool(true))
        );
        assert_eq!(
            bindings.get_definition_named(&local),
            Some(&AcornValue::Bool(true))
        );
        assert!(bindings.get_constant_value_named(&local).is_none());
        let foreign = LocalName::instance(
            &Typeclass {
                module_id: ModuleId(FIRST_NORMAL.get() + 2),
                name: class.name.clone(),
            },
            "flag",
            "State",
        );
        assert!(bindings.get_definition_named(&foreign).is_none());
        let unknown = LocalName::instance(&class, "unknown", "State");
        bindings.add_constant_named(&unknown, vec![], AcornType::Bool, None, None);
        assert!(bindings.get_definition_named(&unknown).is_none());
        let alias = LocalName::instance(&class, "alias", "State");
        let target = GlobalName::new(
            ModuleId(FIRST_NORMAL.get() + 2),
            LocalName::unqualified("known"),
        );
        bindings.add_checked_instance_alias(
            &alias,
            target.clone(),
            PotentialValue::constant_named(target, AcornType::Bool, vec![]),
        );
        assert!(bindings.get_definition(&alias.to_string()).is_none());
        assert!(bindings.get_definition_named(&alias).is_none());
        assert!(!bindings
            .proof_scope()
            .has_membership(FIRST_NORMAL, "State", &class));
    }
}

#[cfg(test)]
mod instance_formal_tests {
    use super::*;

    #[test]
    fn definition_lookup_preserves_ordered_phantom_bounds_and_alias_nonownership() {
        let mut bindings = BindingMap::new(FIRST_NORMAL);
        bindings.add_data_type("State");
        let class = Typeclass {
            module_id: ModuleId(FIRST_NORMAL.get() + 1),
            name: "Marked".into(),
        };
        let local = LocalName::instance(&class, "flag", "State");
        let params = vec![
            TypeParam {
                name: "T".into(),
                typeclass: Some(class.clone()),
            },
            TypeParam::unconstrained("U"),
        ];
        bindings.add_constant_named(
            &local,
            params.clone(),
            AcornType::Bool,
            Some(AcornValue::Bool(true)),
            None,
        );
        let expected = Some((&AcornValue::Bool(true), params.as_slice()));
        assert_eq!(
            bindings.get_definition_and_params(&local.to_string()),
            expected
        );
        assert_eq!(bindings.get_definition_and_params_named(&local), expected);
        assert!(bindings.get_constant_value_named(&local).is_none());
        let foreign = LocalName::instance(
            &Typeclass {
                module_id: ModuleId(FIRST_NORMAL.get() + 2),
                name: class.name.clone(),
            },
            "flag",
            "State",
        );
        assert!(bindings.get_definition_and_params_named(&foreign).is_none());
        let missing = LocalName::instance(&class, "missing", "State");
        bindings.add_constant_named(&missing, params.clone(), AcornType::Bool, None, None);
        assert!(bindings.get_definition_and_params_named(&missing).is_none());
        let alias = LocalName::instance(&class, "alias", "State");
        let target = GlobalName::new(
            ModuleId(FIRST_NORMAL.get() + 2),
            LocalName::unqualified("known"),
        );
        bindings.add_checked_instance_alias(
            &alias,
            target.clone(),
            PotentialValue::constant_named(target, AcornType::Bool, params),
        );
        assert!(bindings
            .get_definition_and_params(&alias.to_string())
            .is_none());
        assert!(bindings.get_definition_and_params_named(&alias).is_none());
        assert!(bindings.unresolved_params(&alias.to_string()).is_empty());
    }
}

#[cfg(test)]
mod separated_instance_metadata_tests {
    use super::*;

    #[test]
    fn separated_records_support_metadata_and_import_consumers_without_new_authority() {
        let mut bindings = BindingMap::new(FIRST_NORMAL);
        bindings.add_data_type("State");
        let class = Typeclass {
            module_id: ModuleId(FIRST_NORMAL.get() + 1),
            name: "Marked".into(),
        };
        let local = LocalName::instance(&class, "flag", "State");
        let param = TypeParam {
            name: "T".into(),
            typeclass: Some(class.clone()),
        };
        let before = bindings.codegen_position();
        bindings.add_constant_named(
            &local,
            vec![param.clone()],
            AcornType::Bool,
            Some(AcornValue::Bool(true)),
            None,
        );
        bindings.mark_as_theorem(&local.to_string());
        assert!(bindings.constant_definitions.is_empty());
        assert_eq!(
            bindings.get_type_for_constant_name(&local.to_string()),
            Some(AcornType::Bool)
        );
        assert_eq!(bindings.unresolved_params(&local.to_string()), [param]);
        assert!(bindings.is_constant(&local.to_string()));
        assert!(bindings.is_theorem(&local.to_string()));
        assert!(bindings.is_theorem_named(&local));
        let global = GlobalName::new(FIRST_NORMAL, local.clone());
        assert!(bindings.canonical_name_matches(&global));
        let value = bindings
            .get_constant_value(&local.to_string())
            .unwrap()
            .to_generic_value();
        let mut unknown = HashMap::new();
        bindings
            .find_unknown_local_constants(&value, &mut unknown)
            .unwrap();
        assert!(unknown.is_empty());
        assert!(bindings.get_constant_value_named(&local).is_none());
        assert!(!bindings
            .proof_scope()
            .has_membership(FIRST_NORMAL, "State", &class));
        bindings.add_instance_scope("State", class.clone(), "State.Marked".into());
        let mut importer = BindingMap::new(ModuleId(FIRST_NORMAL.get() + 2));
        importer.import_instance_members(&bindings);
        assert_eq!(
            importer
                .imported_instance_members
                .get(&(FIRST_NORMAL, local.to_string())),
            Some(&class)
        );
        let earlier = bindings.for_codegen_at(before, bindings.proof_scope());
        assert!(earlier.get_constant_value(&local.to_string()).is_none());
        assert!(!earlier.is_constant(&local.to_string()));
        assert!(!earlier.is_theorem_named(&local));
        assert!(!earlier.canonical_name_matches(&global));
    }
}

#[cfg(test)]
mod typed_theorem_marking_tests {
    use super::*;
    use std::panic::{catch_unwind, AssertUnwindSafe};

    #[test]
    fn theorem_marking_uses_exact_canonical_identity_without_publishing_membership() {
        let mut bindings = BindingMap::new(FIRST_NORMAL);
        bindings.add_data_type("State");
        let class = Typeclass {
            module_id: ModuleId(FIRST_NORMAL.get() + 1),
            name: "Marked".into(),
        };
        let local = LocalName::instance(&class, "flag", "State");
        bindings.add_constant_named(&local, vec![], AcornType::Bool, None, None);
        let foreign = LocalName::instance(
            &Typeclass {
                module_id: ModuleId(FIRST_NORMAL.get() + 2),
                name: class.name.clone(),
            },
            "flag",
            "State",
        );
        let records = bindings.instance_attribute_definitions.clone();
        let position = bindings.codegen_position();
        assert!(
            catch_unwind(AssertUnwindSafe(|| bindings.mark_as_theorem_named(&foreign))).is_err()
        );
        assert_eq!(bindings.instance_attribute_definitions, records);
        assert_eq!(bindings.codegen_position(), position);
        assert!(!bindings.is_theorem_named(&local));
        bindings.mark_as_theorem_named(&local);
        assert!(bindings.is_theorem_named(&local));
        assert!(bindings.is_theorem(&local.to_string()));
        assert!(!bindings.is_theorem_named(&foreign));
        assert!(bindings.get_constant_value_named(&local).is_none());
        assert!(!bindings
            .proof_scope()
            .has_membership(FIRST_NORMAL, "State", &class));
    }
}
