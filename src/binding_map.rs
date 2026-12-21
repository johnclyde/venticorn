// Modified for Venticorn: staged match binding and constructor metadata.
use std::collections::{BTreeMap, HashMap, HashSet};

use tower_lsp::lsp_types::{CompletionItem, CompletionItemKind, Range};

use crate::acorn_type::{AcornType, Class, PotentialType, TypeParam, Typeclass, UnresolvedType};
use crate::acorn_value::{AcornValue, BinaryOp, ConstantInstance};
use crate::atom::AtomId;
use crate::code_gen_error::CodeGenError;
use crate::compilation::{self, ErrorSource};
use crate::expression::{Declaration, Expression, Terminator, TypeParamExpr};
use crate::module::{ModuleId, FIRST_NORMAL};
use crate::named_entity::NamedEntity;
use crate::names::{GlobalName, InstanceName, LocalName};
use crate::project::Project;
use crate::proof_scope::ProofScope;
use crate::proposition::Proposition;
use crate::termination_checker::TerminationChecker;
use crate::token::{self, Token, TokenIter, TokenType};
use crate::type_unifier::TypeUnifier;

// Preserve the existing public path while the checked representation has its own module.
pub use crate::potential_value::PotentialValue;
pub use crate::unresolved_constant::UnresolvedConstant;

/// A representation of the variables on the stack.
pub struct Stack {
    /// Maps the name of the variable to their depth and their type.
    vars: HashMap<String, (AtomId, AcornType)>,
}

impl Stack {
    pub fn new() -> Self {
        Stack {
            vars: HashMap::new(),
        }
    }

    pub fn names(&self) -> Vec<&str> {
        let mut answer: Vec<&str> = vec![""; self.vars.len()];
        for (name, (i, _)) in &self.vars {
            answer[*i as usize] = name;
        }
        answer
    }

    pub fn insert(&mut self, name: String, acorn_type: AcornType) -> AtomId {
        let i = self.vars.len() as AtomId;
        self.vars.insert(name, (i, acorn_type));
        i
    }

    fn remove(&mut self, name: &str) {
        self.vars.remove(name);
    }

    pub fn remove_all(&mut self, names: &[String]) {
        for name in names {
            self.remove(name);
        }
    }

    /// Returns the depth and type of the variable with this name.
    fn get(&self, name: &str) -> Option<&(AtomId, AcornType)> {
        self.vars.get(name)
    }
}

/// In order to convert an Expression to an AcornValue, we need to convert the string representation
/// of types, variable names, and constant names into numeric identifiers, detect name collisions,
/// and typecheck everything.
/// The BindingMap handles this. It does not handle Statements, just Expressions.
/// It does not have to be efficient enough to run in the inner loop of the prover.
#[derive(Clone)]
pub struct BindingMap {
    /// The module all these names are in.
    module_id: ModuleId,
    /// Tiny declaration positions avoid storing a complete binding map on every node.
    position: usize,
    name_positions: HashMap<String, usize>,
    instance_member_positions: HashMap<(ModuleId, String), usize>,
    numerals_history: Vec<(usize, Class)>,
    hidden_codegen_names: HashSet<String>,

    /// Only extensions live here. Native methods and constructors stay in the
    /// defining module. Positions keep later imports out of generated proofs.
    extensions: BTreeMap<Class, BTreeMap<String, Extension>>,
    /// Maps the name of a type to the type object.
    typename_to_type: BTreeMap<String, PotentialType>,

    /// Maps the type object to the name of a type.
    type_to_typename: HashMap<AcornType, String>,

    /// Family aliases are distinct from aliases for one complete specialized type.
    generic_type_aliases: HashMap<(ModuleId, String, usize), String>,

    /// Class names have their own kind, while sharing the declaration namespace.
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

    /// Ordinary constant declarations and aliases in this scope. Instance member
    /// records are stored separately, with all lookups sharing stored_info.
    /// Doesn't handle variables defined on the stack, only ones that will be in scope for the
    /// entirety of this environment.
    /// Aliases retain their canonical values in the same records, without ownership.
    /// Includes `<datatype>.<constant>` for members.
    constant_info: HashMap<LocalName, ConstantInfo>,
    /// Complete instance declarations, including definitions, pending formals, and
    /// checked alias provenance. No duplicate ordinary record is retained.
    instance_info: HashMap<InstanceName, ConstantInfo>,
    /// Compatibility and presentation index: stores actual inserted identities.
    constant_spellings: HashMap<String, LocalName>,

    /// Ordered member spellings for completion, separate from canonical class requirements.
    member_names: HashMap<String, BTreeMap<String, ()>>,
    /// Includes local aliases, but excludes qualified member spellings.
    unqualified_names: BTreeMap<String, ()>,

    /// Whenever a name from some other scope has a local alias in this one,
    /// if we're generating code, we prefer to use the local name.
    /// Type and typeclass names use unqualified keys. Constants retain their full identity.
    canonical_to_alias: HashMap<GlobalName, String>,

    /// Names that refer to other modules.
    /// For example after "import foo", "foo" refers to a module.
    name_to_module: BTreeMap<String, ModuleId>,

    /// The local name for imported modules.
    module_to_name: HashMap<ModuleId, String>,

    /// The default data type to use for numeric literals.
    numerals: Option<Class>,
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
    pub(crate) origins: BTreeMap<String, Typeclass>,
    pub(crate) bases: Vec<Typeclass>,
    pub(crate) ancestors: std::collections::BTreeSet<Typeclass>,
}

impl TypeclassInfo {
    /// Strict transitive ancestry. This alone does not establish membership.
    pub fn extends(&self, base: &Typeclass) -> bool {
        self.ancestors.contains(base)
    }

    pub fn direct_bases(&self) -> &[Typeclass] {
        &self.bases
    }

    pub fn member_origin(&self, name: &str) -> Option<&Typeclass> {
        self.origins.get(name)
    }
}

#[derive(Clone, Debug, PartialEq)]
struct ConstantInfo {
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
            extensions: BTreeMap::new(),
            typename_to_type: BTreeMap::new(),
            type_to_typename: HashMap::new(),
            generic_type_aliases: HashMap::new(),
            name_to_typeclass: BTreeMap::new(),
            typeclass_definitions: HashMap::new(),
            instance_scopes: HashMap::new(),
            proof_scope: ProofScope::default(),
            imported_instance_members: HashMap::new(),
            imported_inference_prefixes: HashMap::new(),
            constant_info: HashMap::new(),
            instance_info: HashMap::new(),
            constant_spellings: HashMap::new(),
            member_names: HashMap::new(),
            unqualified_names: BTreeMap::new(),
            canonical_to_alias: HashMap::new(),
            name_to_module: BTreeMap::new(),
            module_to_name: HashMap::new(),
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
        assert!(!self.constant_spellings.contains_key(spelling));
        self.constant_spellings
            .insert(spelling.to_owned(), name.clone());
        self.record_name(spelling);
        if let LocalName::Attribute(owner, member) = name {
            if let Some(class) = self
                .get_type_for_typename(owner)
                .and_then(PotentialType::base_class)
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
        if !spelling.contains('.') {
            self.unqualified_names.insert(spelling.to_owned(), ());
        }
        let member = match name {
            LocalName::Attribute(owner, member) => Some((owner.clone(), member.clone())),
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
            .constant_info
            .retain(|name, _| result.constant_spellings.get(&name.to_string()) == Some(name));
        result.instance_info.retain(|name, _| {
            let local = LocalName::instance(&name.typeclass, &name.attribute, &name.class.name);
            self.instance_target(&name.class.name) == name.class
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
        result.extensions.retain(|_, members| {
            members.retain(|_, entry| entry.position <= position);
            !members.is_empty()
        });
        result.type_to_typename.clear();
        result.generic_type_aliases.clear();
        result.canonical_to_alias.clear();
        result.module_to_name.clear();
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
                        if let AcornType::Data(
                            Class {
                                module_id: module,
                                name: family,
                            },
                            actuals,
                        ) = ty
                        {
                            if actuals.is_empty() {
                                result
                                    .canonical_to_alias
                                    .entry(GlobalName::new(*module, LocalName::unqualified(family)))
                                    .or_insert_with(|| name.clone());
                            }
                        }
                    }
                    PotentialType::Unresolved(ty) => {
                        result
                            .generic_type_aliases
                            .entry((ty.class.module_id, ty.class.name.clone(), ty.params.len()))
                            .or_insert_with(|| name.clone());
                        result
                            .canonical_to_alias
                            .entry(GlobalName::new(
                                ty.class.module_id,
                                LocalName::unqualified(&ty.class.name),
                            ))
                            .or_insert_with(|| name.clone());
                    }
                }
            }
            if let Some(class) = result.name_to_typeclass.get(&name) {
                result
                    .canonical_to_alias
                    .entry(Self::typeclass_key(class))
                    .or_insert_with(|| name.clone());
            }
            if let Some(info) = result
                .constant_info_by_spelling(&name)
                .filter(|info| !info.canonical)
            {
                let alias = &info.value;
                let canonical = match alias {
                    PotentialValue::Unresolved(c) => Some(&c.name),
                    PotentialValue::Resolved(v) => v.simple_constant_name(),
                };
                if let Some(canonical) = canonical {
                    if canonical.module_id != result.module_id {
                        result
                            .canonical_to_alias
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
            .retain(|name, _| result.module_to_name.contains_key(&name.module_id));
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
        self.constant_name_in_use(&LocalName::unqualified(name))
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
        self.check_local_name_available(&LocalName::unqualified(name), source)
    }

    pub fn local_name_in_use(&self, name: &LocalName) -> bool {
        self.name_in_use(&name.to_string())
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
            class: Class::new(self.module_id, name.into()),
            params,
        });
        self.insert_type_name(name.to_string(), potential.clone());
        potential
    }

    /// Look up a type name, including families that still require arguments.
    pub fn get_type_for_typename(&self, name: &str) -> Option<&PotentialType> {
        self.typename_to_type.get(name)
    }

    pub fn get_potential_type_for_name(&self, name: &str) -> Option<&PotentialType> {
        self.get_type_for_typename(name)
    }

    /// Adds a new data type to the binding map.
    /// Panics if the name is already bound.
    pub fn add_data_type(&mut self, name: &str) -> AcornType {
        let data_type = AcornType::Data(Class::new(self.module_id, name.to_string()), vec![]);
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
        let canonical = match &acorn_type {
            AcornType::Data(
                Class {
                    module_id: module,
                    name: type_name,
                },
                actuals,
            ) if actuals.is_empty() => {
                Some(GlobalName::new(*module, LocalName::unqualified(type_name)))
            }
            _ => None,
        };
        // Complete the checked forward insertion before updating preferred aliases.
        self.insert_type_name(name.to_string(), PotentialType::Resolved(acorn_type));
        if let Some(canonical) = canonical {
            self.canonical_to_alias
                .entry(canonical)
                .or_insert_with(|| name.to_string());
        }
    }

    /// Add a name for a complete type or an unspecialized generic family.
    pub fn add_potential_type_alias(&mut self, name: &str, potential: PotentialType) {
        match potential {
            PotentialType::Resolved(t) => self.add_type_alias(name, t),
            PotentialType::Unresolved(t) => {
                assert!(!self.name_in_use(name), "type alias {} already bound", name);
                self.record_name(name);
                self.generic_type_aliases
                    .entry((t.class.module_id, t.class.name.clone(), t.params.len()))
                    .or_insert_with(|| name.to_string());
                self.canonical_to_alias
                    .entry(GlobalName::new(
                        t.class.module_id,
                        LocalName::unqualified(&t.class.name),
                    ))
                    .or_insert_with(|| name.to_string());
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

    fn typeclass_key(class: &Typeclass) -> GlobalName {
        GlobalName::new(class.module_id, LocalName::unqualified(&class.name))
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
        self.canonical_to_alias
            .entry(Self::typeclass_key(&typeclass))
            .or_insert_with(|| name.to_string());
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

    pub fn get_typeclass_info(&self, class: &Typeclass) -> Option<&TypeclassInfo> {
        self.typeclass_definitions.get(class)
    }

    /// Resolve a local spelling to its defining typeclass, including imported aliases.
    pub fn get_typeclass_for_name(&self, name: &str) -> Option<&Typeclass> {
        self.name_to_typeclass.get(name)
    }

    pub fn get_name_for_typeclass(&self, typeclass: &Typeclass) -> Option<&str> {
        self.canonical_to_alias
            .get(&Self::typeclass_key(typeclass))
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
        scope: &str,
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
        let generic_name = format!("{}.{}", class.name, member);
        let template_type = info
            .attributes
            .get(member)
            .ok_or_else(|| source.error("invalid canonical class member metadata"))?;
        if owner.unresolved_params(&generic_name) != [info.instance_param.clone()]
            || owner.get_type_for_constant_name(&generic_name).as_ref() != Some(template_type)
            || !matches!(
                owner.get_constant_value(&generic_name),
                Some(PotentialValue::Unresolved(_))
            )
        {
            return Err(source.error("invalid canonical class member metadata"));
        }
        let expected =
            template_type.instantiate(&[(info.instance_param.name.clone(), target.clone())]);
        let implementation = self
            .get_constant_value(&format!("{}.{}", scope, member))
            .and_then(PotentialValue::resolved);
        if implementation.as_ref().map(AcornValue::get_type).as_ref() != Some(&expected) {
            return Err(source.error(&format!(
                "instance member '{}' must have type {}",
                member, expected
            )));
        }
        let implementation = implementation.unwrap();
        implementation
            .validate()
            .map_err(|error| source.error(&error))?;
        let AcornType::Data(target_class, actuals) = target else {
            return Err(source.error("instance target must be a concrete data type"));
        };
        if !actuals.is_empty() {
            return Err(source.error("instance target cannot have type arguments"));
        }
        let generic = AcornValue::instance_constant_named(
            InstanceName {
                typeclass: class.clone(),
                attribute: member.to_owned(),
                class: target_class.clone(),
            },
            expected,
        );
        generic.validate().map_err(|error| source.error(&error))?;
        Ok((generic, implementation))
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

    fn instance_target(&self, target: &str) -> Class {
        match self.get_type_for_name(target) {
            Some(AcornType::Data(class, args)) if class.name == target && args.is_empty() => {
                class.clone()
            }
            // Low-level declaration records can precede the local type binding.
            _ => Class::new(self.module_id, target.to_owned()),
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
            class: self.instance_target(target),
        })
    }

    fn stored_info(&self, name: &LocalName) -> Option<&ConstantInfo> {
        if let Some(key) = self.instance_key(name) {
            self.instance_info.get(&key)
        } else {
            self.constant_info.get(name)
        }
    }

    fn stored_value(&self, name: &LocalName) -> Option<&PotentialValue> {
        self.stored_info(name).map(|info| &info.value)
    }

    fn update_stored_info(&mut self, name: &LocalName, update: impl FnOnce(&mut ConstantInfo)) {
        let info = if let Some(key) = self.instance_key(name) {
            self.instance_info.get_mut(&key)
        } else {
            self.constant_info.get_mut(name)
        };
        update(info.expect("stored constant metadata"));
    }

    fn constant_info_by_spelling(&self, spelling: &str) -> Option<&ConstantInfo> {
        self.stored_info(self.stored_constant_name(spelling)?)
    }

    /// Look up a constant without treating a pending generic declaration as a proof value.
    /// The result retains either a resolved value or the complete pending declaration.
    pub fn get_constant_value(&self, name: &str) -> Option<PotentialValue> {
        self.stored_value(self.stored_constant_name(name)?).cloned()
    }

    /// Structured instance names are looked up through their canonical owner.
    /// A coincidentally identical display string cannot establish an instance.
    pub fn get_constant_value_named(&self, name: &LocalName) -> Option<PotentialValue> {
        match name {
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
                return (declared || checked_alias).then(|| value.clone());
            }
            _ => {}
        }
        let info = self.stored_info(name)?;
        if info.canonical
            && Self::value_name(&info.value) != Some(&GlobalName::new(self.module_id, name.clone()))
        {
            return None;
        }
        Some(info.value.clone())
    }

    /// Transitional raw indexes may only return metadata for the exact typed identity.
    pub(crate) fn canonical_name_matches(&self, name: &GlobalName) -> bool {
        name.module_id == self.module_id
            && self
                .stored_info(&name.local_name)
                .is_some_and(|info| info.canonical && Self::value_name(&info.value) == Some(name))
    }

    fn value_name(value: &PotentialValue) -> Option<&GlobalName> {
        match value {
            PotentialValue::Unresolved(value) => Some(&value.name),
            PotentialValue::Resolved(value) => value.constant_name(),
        }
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
        match self.typename_to_type.get(type_name) {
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

    /// Returns the defined value, if there is a defined value.
    /// If there isn't, returns None.
    pub fn get_definition(&self, name: &str) -> Option<&AcornValue> {
        self.stored_info(self.stored_constant_name(name)?)
            .filter(|info| info.canonical)?
            .definition
            .as_ref()
    }

    /// Read definition metadata only for this exact canonical declaration identity.
    /// Prepared instance definitions do not require published membership here.
    pub fn get_definition_named(&self, name: &LocalName) -> Option<&AcornValue> {
        if !self.canonical_name_matches(&GlobalName::new(self.module_id, name.clone())) {
            return None;
        }
        self.stored_info(name)?.definition.as_ref()
    }

    /// Returns the defined value and its parameters in declaration order.
    pub fn get_definition_and_params(&self, name: &str) -> Option<(&AcornValue, &[TypeParam])> {
        let info = self
            .stored_info(self.stored_constant_name(name)?)
            .filter(|info| info.canonical)?;
        Some((info.definition.as_ref()?, info.value.unresolved_params()))
    }

    /// Read the complete declared formal order together with the canonical definition.
    pub fn get_definition_and_params_named(
        &self,
        name: &LocalName,
    ) -> Option<(&AcornValue, &[TypeParam])> {
        if !self.canonical_name_matches(&GlobalName::new(self.module_id, name.clone())) {
            return None;
        }
        let info = self.stored_info(name)?;
        Some((info.definition.as_ref()?, info.value.unresolved_params()))
    }

    /// All other modules that we directly depend on, besides this one.
    /// Sorted by the name of the import, so that the order will be consistent.
    pub fn direct_dependencies(&self) -> Vec<ModuleId> {
        self.name_to_module.values().copied().collect()
    }

    pub fn set_default(&mut self, module: ModuleId, type_name: String) {
        self.set_numerals(Class::new(module, type_name));
    }

    pub fn set_numerals(&mut self, class: Class) {
        self.position += 1;
        self.numerals_history.push((self.position, class.clone()));
        self.numerals = Some(class);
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

    /// Structured declaration names do not by themselves grant instance membership.
    pub fn add_constant_named(
        &mut self,
        name: impl Into<LocalName>,
        params: Vec<TypeParam>,
        constant_type: AcornType,
        definition: Option<AcornValue>,
        constructor: Option<(AcornType, usize, usize)>,
    ) {
        self.insert_constant_named(name.into(), params, constant_type, definition, constructor);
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
        self.insert_constant_named(name.into(), params, constant_type, definition, constructor)
            .clone()
    }

    fn insert_constant_named(
        &mut self,
        name: LocalName,
        params: Vec<TypeParam>,
        constant_type: AcornType,
        definition: Option<AcornValue>,
        constructor: Option<(AcornType, usize, usize)>,
    ) -> &PotentialValue {
        let local_name = name;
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
        let global_name = GlobalName::new(self.module_id, local_name.clone());
        let value = if params.is_empty() {
            PotentialValue::Resolved(AcornValue::constant_named(
                global_name,
                vec![],
                constant_type,
            ))
        } else {
            PotentialValue::Unresolved(UnresolvedConstant {
                name: global_name,
                params,
                generic_type: constant_type,
            })
        };

        let info = ConstantInfo {
            value,
            canonical: true,
            checked_instance_alias: false,
            theorem: false,
            definition,
            constructor,
        };
        if let Some(key) = self.instance_key(&local_name) {
            &self.instance_info.entry(key).or_insert(info).value
        } else {
            &self.constant_info.entry(local_name).or_insert(info).value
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
        local_name: &LocalName,
        canonical_name: GlobalName,
        value: PotentialValue,
    ) {
        let name = local_name.to_string();
        if self.name_in_use(&name) {
            panic!("cannot alias name {} because it is already bound", name);
        }
        self.record_constant_name(local_name, &name);
        if canonical_name.module_id != self.module_id {
            // Prefer this alias locally to using the qualified, canonical name
            self.canonical_to_alias
                .entry(canonical_name.clone())
                .or_insert(name.to_string());
        }
        let info = ConstantInfo {
            value,
            canonical: false,
            checked_instance_alias: false,
            theorem: false,
            definition: None,
            constructor: None,
        };
        if let Some(key) = self.instance_key(local_name) {
            self.instance_info.insert(key, info);
        } else {
            self.constant_info.insert(local_name.clone(), info);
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
                    let name =
                        GlobalName::new(class.module_id, LocalName::attribute(&class.name, member));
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
            .is_some_and(|bindings| bindings.is_theorem_named(&name.local_name))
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
            self.evaluate_instance_attribute(&token, project, value.clone(), name)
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
                        Class {
                            module_id: module,
                            name: type_name,
                        },
                        _,
                    ))) if *module == self.module_id => Some(format!("{}.{}", type_name, name)),
                    Some(NamedEntity::Value(value)) => match value.get_type() {
                        AcornType::Data(
                            Class {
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
                    self.evaluate_name(&token, project, &Stack::new(), entity)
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
                    &AcornType::Data(Class::new(t.class.module_id, t.class.name), vec![]),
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
                        Class {
                            module_id: module,
                            name: canonical,
                        },
                        _,
                    ))) => *module == self.module_id && canonical == name,
                    Some(PotentialType::Unresolved(t)) => {
                        t.class.module_id == self.module_id && &t.class.name == name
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
    // Tools for parsing Expressions and similar structures
    ////////////////////////////////////////////////////////////////////////////////

    /// Evaluates an expression that represents a type.
    pub fn evaluate_type(
        &self,
        project: &Project,
        expression: &Expression,
    ) -> compilation::Result<AcornType> {
        match self.evaluate_potential_type(project, expression)? {
            PotentialType::Resolved(t) => Ok(t),
            PotentialType::Unresolved(t) => Err(expression.error(&format!(
                "type {} requires {} type parameters",
                t.class.name,
                t.params.len()
            ))),
        }
    }

    pub fn evaluate_potential_type(
        &self,
        project: &Project,
        expression: &Expression,
    ) -> compilation::Result<PotentialType> {
        match expression {
            Expression::Singleton(token) => {
                if token.token_type == TokenType::Axiom {
                    return Err(token.error("axiomatic types can only be created at the top level"));
                }
                if let Some(acorn_type) = self.typename_to_type.get(token.text()) {
                    Ok(acorn_type.clone())
                } else if self.name_to_typeclass.contains_key(token.text()) {
                    Err(token.error("name refers to a typeclass but we expected a type"))
                } else {
                    Err(token.error("expected type name"))
                }
            }
            Expression::Unary(token, _) => {
                Err(token.error("unexpected unary operator in type expression"))
            }
            Expression::Binary(left, token, right) => match token.token_type {
                TokenType::RightArrow => {
                    let arg_exprs = left.flatten_list(true)?;
                    let mut arg_types = vec![];
                    for arg_expr in arg_exprs {
                        arg_types.push(self.evaluate_type(project, arg_expr)?);
                    }
                    let return_type = self.evaluate_type(project, right)?;
                    Ok(PotentialType::Resolved(AcornType::functional(
                        arg_types,
                        return_type,
                    )))
                }
                TokenType::Dot => {
                    let entity = self.evaluate_entity(&mut Stack::new(), project, expression)?;
                    match entity {
                        NamedEntity::UnresolvedType(t) => Ok(PotentialType::Unresolved(t)),
                        other => Ok(PotentialType::Resolved(other.expect_type(token)?)),
                    }
                }
                _ => Err(token.error("unexpected binary operator in type expression")),
            },
            Expression::Apply(left, params) => {
                let Expression::Grouping(opening, inner, _) = params.as_ref() else {
                    return Err(params.error("expected type parameters in type application"));
                };
                if opening.token_type != TokenType::LessThan {
                    return Err(opening.error("expected '<' for type parameters"));
                }
                let actuals = inner
                    .flatten_comma_separated_list()
                    .into_iter()
                    .map(|arg| self.evaluate_type(project, arg))
                    .collect::<compilation::Result<Vec<_>>>()?;
                let potential = self.evaluate_potential_type(project, left)?;
                Ok(PotentialType::Resolved(potential.resolve_in_scope(
                    actuals,
                    expression,
                    &self.proof_scope,
                )?))
            }
            Expression::Grouping(_, e, _) => self.evaluate_potential_type(project, e),
            Expression::Binder(token, _, _, _) | Expression::IfThenElse(token, _, _, _, _) => {
                Err(token.error("unexpected token in type expression"))
            }
            Expression::Match(token, _, _, _) => {
                Err(token.error("unexpected match token in type expression"))
            }
        }
    }

    /// Evaluates a list of types.
    pub fn evaluate_type_list(
        &self,
        project: &Project,
        expression: &Expression,
        output: &mut Vec<AcornType>,
    ) -> compilation::Result<()> {
        match expression {
            Expression::Grouping(_, e, _) => self.evaluate_type_list(project, e, output),
            Expression::Binary(left, token, right) if token.token_type == TokenType::Comma => {
                self.evaluate_type_list(project, left, output)?;
                self.evaluate_type_list(project, right, output)
            }
            e => {
                output.push(self.evaluate_type(project, e)?);
                Ok(())
            }
        }
    }

    /// Evaluates a variable declaration in this context.
    /// expect_self is whether we expect this to be a "self" declaration.
    pub fn evaluate_declaration(
        &self,
        project: &Project,
        declaration: &Declaration,
    ) -> compilation::Result<(String, AcornType)> {
        match declaration {
            Declaration::Typed(name_token, type_expr) => {
                let acorn_type = self.evaluate_type(project, &type_expr)?;
                return Ok((name_token.to_string(), acorn_type));
            }
            Declaration::SelfToken(name_token) => {
                return Err(name_token.error("cannot use 'self' as an argument here"));
            }
        };
    }

    /// Parses a list of named argument declarations and adds them to the stack.
    /// class_type should be provided if these are the arguments of a new member function.
    pub fn bind_args<'a, I>(
        &self,
        stack: &mut Stack,
        project: &Project,
        declarations: I,
        class_type: Option<&AcornType>,
    ) -> compilation::Result<(Vec<String>, Vec<AcornType>)>
    where
        I: IntoIterator<Item = &'a Declaration>,
    {
        let mut names = Vec::new();
        let mut types = Vec::new();
        for (i, declaration) in declarations.into_iter().enumerate() {
            if class_type.is_some() && i == 0 {
                match declaration {
                    Declaration::SelfToken(_) => {
                        names.push("self".to_string());
                        types.push(class_type.unwrap().clone());
                        continue;
                    }
                    _ => {
                        return Err(declaration
                            .token()
                            .error("first argument of a member function must be 'self'"));
                    }
                }
            }
            let (name, acorn_type) = self.evaluate_declaration(project, declaration)?;
            self.check_unqualified_name_available(&name, declaration.token())?;
            if names.contains(&name) {
                return Err(declaration
                    .token()
                    .error("cannot declare a name twice in one argument list"));
            }
            names.push(name);
            types.push(acorn_type);
        }
        for (name, acorn_type) in names.iter().zip(types.iter()) {
            stack.insert(name.to_string(), acorn_type.clone());
        }
        Ok((names, types))
    }

    /// Errors if the value is not a constructor of the expected type.
    /// Returns the index of which constructor this is, and the total number of constructors.
    fn expect_constructor(
        &self,
        project: &Project,
        expected_type: &AcornType,
        value: &AcornValue,
        source: &dyn ErrorSource,
    ) -> compilation::Result<(usize, usize)> {
        let name = value
            .constant_name()
            .ok_or_else(|| source.error("invalid pattern"))?;
        let owner = self
            .bindings_for_module(name.module_id, project)
            .ok_or_else(|| source.error("constructor module is unavailable"))?;
        let info = owner
            .stored_info(&name.local_name)
            .filter(|info| info.canonical && owner.canonical_name_matches(name))
            .ok_or_else(|| source.error("constructor metadata is unavailable"))?;
        let (family, index, total) = info
            .constructor
            .as_ref()
            .ok_or_else(|| source.error("expected a constructor"))?;
        // The caller checks the full specialized result (including all actuals).
        // Coverage needs the canonical family and ordinal, not a second inference pass.
        match (family, expected_type) {
            (AcornType::Data(declared, _), AcornType::Data(expected, _))
                if declared == expected =>
            {
                Ok((*index, *total))
            }
            _ => Err(source.error(&format!(
                "expected type {}, but got {}",
                expected_type, family
            ))),
        }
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
        let (fn_exp, args) = match pattern {
            Expression::Apply(function, args) if !args.is_type_argument_list() => {
                (function.as_ref(), Some(args.as_ref()))
            }
            _ => (pattern, None),
        };
        let potential = self.evaluate_potential_value(&mut Stack::new(), fn_exp, None, project)?;
        let constructor = match (&potential, expected_type) {
            (PotentialValue::Unresolved(decl), AcornType::Data(class, actuals))
                if decl.name.is_attribute_of(class) =>
            {
                potential.resolve_constant(fn_exp, actuals.clone(), &self.proof_scope)?
            }
            _ => potential.value(fn_exp)?,
        };
        let (i, total) = self.expect_constructor(project, expected_type, &constructor, pattern)?;
        let Some(args) = args else {
            let ty = constructor.get_type();
            if ty.is_functional() {
                return Err(pattern.error("constructor requires arguments"));
            }
            ty.check_eq(Some(expected_type), pattern)?;
            return Ok((constructor, vec![], i, total));
        };
        let fn_type = constructor.get_type();
        let arg_types = match fn_type {
            AcornType::Function(f) => {
                if &*f.return_type != expected_type {
                    return Err(pattern.error(&format!(
                        "the pattern has type {} but we are matching type {}",
                        &*f.return_type, expected_type
                    )));
                }
                f.arg_types
            }
            _ => return Err(fn_exp.error("expected a function")),
        };
        let name_exps = args.flatten_list(false)?;
        if name_exps.len() != arg_types.len() {
            return Err(args.error(&format!(
                "expected {} arguments but got {}",
                arg_types.len(),
                name_exps.len()
            )));
        }
        let mut args = vec![];
        for (name_exp, arg_type) in name_exps.into_iter().zip(arg_types) {
            let name = match name_exp {
                Expression::Singleton(token) if token.token_type == TokenType::Identifier => {
                    token.text().to_string()
                }
                _ => return Err(name_exp.error("expected a simple name in pattern")),
            };
            self.check_unqualified_name_available(&name, name_exp)?;
            if args.iter().any(|(existing, _)| existing == &name) {
                return Err(name_exp.error("cannot use a name twice in one pattern"));
            }
            args.push((name, arg_type));
        }
        Ok((constructor, args, i, total))
    }

    /// This function evaluates numbers when we already know what type they are.
    /// token is the token to report errors with.
    /// s is the string to parse.
    fn evaluate_number_with_class(
        &self,
        token: &Token,
        project: &Project,
        class: &Class,
        s: &str,
    ) -> compilation::Result<AcornValue> {
        if let Some(potential) = self.evaluate_type_attribute(class, s, project) {
            return match potential {
                PotentialValue::Resolved(value) => Ok(value),
                PotentialValue::Unresolved(_) => {
                    Err(token.error(&format!("number {}.{} has unresolved type", class.name, s)))
                }
            };
        }

        if s.len() == 1 {
            return Err(token.error(&format!("digit {}.{} is not defined", class.name, s)));
        }

        let last_str = &s[s.len() - 1..];
        let last_num = self.evaluate_number_with_class(token, project, class, last_str)?;
        let initial_str = &s[..s.len() - 1];
        let initial_num = self.evaluate_number_with_class(token, project, class, initial_str)?;
        let read_fn = match self.evaluate_type_attribute(class, "read", project) {
            Some(PotentialValue::Resolved(value)) => value,
            Some(PotentialValue::Unresolved(_)) => {
                return Err(token.error(&format!(
                    "read function {}.read requires type arguments",
                    class.name
                )))
            }
            None => {
                return Err(token.error(&format!(
                    "{}.read must be defined to read numeric literals",
                    class.name
                )))
            }
        };
        let value = AcornValue::apply(read_fn, vec![initial_num, last_num]);
        Ok(value)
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

    /// Resolve the original declaration directly, even for a re-exported interface.
    fn evaluate_typeclass_attribute(
        &self,
        class: &Typeclass,
        member: &str,
        project: &Project,
    ) -> Option<PotentialValue> {
        let bindings = self.bindings_for_module(class.module_id, project)?;
        // While checking a declaration, its own earlier members are already
        // bound but its completed interface has not been published yet.
        let owner = bindings
            .get_typeclass_info(class)
            .and_then(|info| info.member_origin(member))
            .unwrap_or(class);
        self.bindings_for_module(owner.module_id, project)?
            .get_constant_value_named(&LocalName::attribute(&owner.name, member))
    }

    fn extension(&self, class: &Class, member: &str) -> Option<&Extension> {
        self.extensions.get(class)?.get(member)
    }

    pub(crate) fn check_extension(
        &self,
        class: &Class,
        name: &str,
        project: &Project,
        source: &dyn ErrorSource,
    ) -> compilation::Result<()> {
        if class.module_id != self.module_id
            && self.evaluate_type_attribute(class, name, project).is_some()
        {
            return Err(source.error(&format!(
                "attribute {}.{} already defined",
                class.name, name
            )));
        }
        Ok(())
    }

    fn evaluate_type_attribute(
        &self,
        class: &Class,
        member: &str,
        project: &Project,
    ) -> Option<PotentialValue> {
        let owner = self
            .extension(class, member)
            .map_or(class.module_id, |extension| extension.owner);
        self.bindings_for_module(owner, project)?
            .get_constant_value_named(&LocalName::attribute(&class.name, member))
    }

    /// Evaluates an expression that is supposed to describe a value, with an empty stack.
    pub fn evaluate_value(
        &self,
        expression: &Expression,
        expected_type: Option<&AcornType>,
        project: &Project,
    ) -> compilation::Result<AcornValue> {
        let value =
            self.evaluate_value_with_stack(&mut Stack::new(), expression, expected_type, project)?;
        value.check_type(expected_type, expression)?;
        value
            .validate()
            .map_err(|message| expression.error(&message))?;
        Ok(value)
    }

    /// Resolve an instance attribute using the canonical data or class identity.
    fn evaluate_instance_attribute(
        &self,
        source: &dyn ErrorSource,
        project: &Project,
        instance: AcornValue,
        name: &str,
    ) -> compilation::Result<AcornValue> {
        let base_type = instance.get_type();
        let (module, owner, function) = match &base_type {
            AcornType::Data(class, _) => (
                class.module_id,
                &class.name,
                self.evaluate_type_attribute(class, name, project),
            ),
            AcornType::Variable(param) | AcornType::Arbitrary(param) => {
                let class = param.typeclass.as_ref().ok_or_else(|| {
                    source.error(&format!(
                        "unqualified type {} has no attributes",
                        param.name
                    ))
                })?;
                (
                    class.module_id,
                    &class.name,
                    self.evaluate_typeclass_attribute(class, name, project),
                )
            }
            _ => {
                return Err(source.error(&format!(
                    "objects of type {:?} have no attributes",
                    base_type
                )))
            }
        };
        let function = function.ok_or_else(|| {
            if self.bindings_for_module(module, project).is_none() {
                source.error("could not load bindings for attribute module")
            } else {
                source.error(&format!("unknown attribute '{}.{}'", owner, name))
            }
        })?;
        self.apply_potential(source, function, vec![instance], None)
    }

    /// Evaluates a single name, which may be namespaced to another named entity.
    /// In this situation, we don't know what sort of thing we expect the name to represent.
    /// We have the entity described by a chain of names, and we're adding one more name to the chain.
    fn evaluate_name(
        &self,
        name_token: &Token,
        project: &Project,
        stack: &Stack,
        namespace: Option<NamedEntity>,
    ) -> compilation::Result<NamedEntity> {
        let name = name_token.text();
        match namespace {
            Some(NamedEntity::Unresolved(_)) => {
                Err(name_token.error("cannot access members of unresolved types"))
            }
            Some(NamedEntity::Value(instance)) => {
                let value =
                    self.evaluate_instance_attribute(name_token, project, instance, name)?;
                Ok(NamedEntity::Value(value))
            }
            Some(NamedEntity::Type(t)) => {
                if let AcornType::Variable(param) | AcornType::Arbitrary(param) = &t {
                    if let Some(class) = &param.typeclass {
                        let member = self
                            .evaluate_typeclass_attribute(class, name, project)
                            .ok_or_else(|| {
                                name_token.error(&format!(
                                    "{} has no attribute named '{}'",
                                    class.name, name
                                ))
                            })?;
                        return match member {
                            PotentialValue::Resolved(value) => Ok(NamedEntity::Value(value)),
                            PotentialValue::Unresolved(unresolved) => Ok(NamedEntity::Value(
                                unresolved.resolve(name_token, vec![t], &self.proof_scope)?,
                            )),
                        };
                    }
                }
                if let AcornType::Data(data_class, actuals) = t {
                    if name_token.token_type == TokenType::Numeral {
                        if !actuals.is_empty() {
                            return Err(
                                name_token.error("numeric literals cannot have type parameters")
                            );
                        }
                        let value = self.evaluate_number_with_class(
                            name_token,
                            project,
                            &data_class,
                            name_token.text(),
                        )?;
                        return Ok(NamedEntity::Value(value));
                    }
                    let attribute = self.evaluate_type_attribute(&data_class, name, project);
                    let mut scopes = self
                        .proof_scope
                        .implementations
                        .iter()
                        .filter(|(key, _)| key.data == data_class && key.class.name == name);
                    if let Some((key, owner)) = scopes.next() {
                        if scopes.next().is_some() {
                            return Err(name_token.error("ambiguous instance namespace"));
                        }
                        let scope = self
                            .bindings_for_module(*owner, project)
                            .and_then(|bindings| {
                                bindings.instance_scope(&data_class.name, &key.class)
                            })
                            .ok_or_else(|| {
                                name_token.error("instance implementation is unavailable")
                            })?;
                        if attribute.is_some() {
                            return Err(
                                name_token.error("ambiguous type attribute and instance namespace")
                            );
                        }
                        if !actuals.is_empty() {
                            return Err(name_token
                                .error("concrete instance namespace cannot have type parameters"));
                        }
                        return Ok(NamedEntity::Instance(*owner, scope.to_owned()));
                    }
                    match attribute {
                        Some(PotentialValue::Resolved(value)) => {
                            // The type arguments specialize the receiver family. A fixed
                            // alias still denotes the same closed constant for every receiver.
                            if !actuals.is_empty() {
                                let owner = self
                                    .extension(&data_class, name)
                                    .map_or(data_class.module_id, |ext| ext.owner);
                                let local = LocalName::attribute(&data_class.name, name);
                                let alias = self
                                    .bindings_for_module(owner, project)
                                    .and_then(|b| b.stored_info(&local))
                                    .is_some_and(|info| !info.canonical);
                                if !alias {
                                    return Err(
                                        name_token.error("member does not accept type parameters")
                                    );
                                }
                            }
                            Ok(NamedEntity::Value(value))
                        }
                        Some(PotentialValue::Unresolved(unresolved)) => {
                            if actuals.is_empty() {
                                Ok(NamedEntity::Unresolved(unresolved))
                            } else {
                                Ok(NamedEntity::Value(unresolved.resolve(
                                    name_token,
                                    actuals,
                                    &self.proof_scope,
                                )?))
                            }
                        }
                        None => Err(name_token.error(&format!(
                            "{} has no member named '{}'",
                            data_class.name, name
                        ))),
                    }
                } else {
                    Err(name_token.error("expected a data type"))
                }
            }
            Some(NamedEntity::UnresolvedType(t)) => self
                .evaluate_type_attribute(&t.class, name, project)
                .map(NamedEntity::new)
                .ok_or_else(|| {
                    name_token.error(&format!("{} has no member named '{}'", t.class.name, name))
                }),
            Some(NamedEntity::Typeclass(class)) => self
                .evaluate_typeclass_attribute(&class, name, project)
                .map(NamedEntity::new)
                .ok_or_else(|| {
                    name_token.error(&format!("{} has no attribute named '{}'", class.name, name))
                }),
            Some(NamedEntity::Instance(module, scope)) => self
                .bindings_for_module(module, project)
                .and_then(|bindings| {
                    let ((target, class), _) = bindings
                        .instance_scopes
                        .iter()
                        .find(|(_, registered)| *registered == &scope)?;
                    bindings.get_constant_value_named(&LocalName::instance(class, name, target))
                })
                .map(NamedEntity::new)
                .ok_or_else(|| {
                    name_token.error(&format!(
                        "instance {} has no member named '{}'",
                        scope, name
                    ))
                }),
            Some(NamedEntity::Module(module)) => {
                if let Some(bindings) = project.get_bindings(module) {
                    bindings.evaluate_name(name_token, project, &Stack::new(), None)
                } else {
                    Err(name_token.error("could not load bindings for module"))
                }
            }
            None => {
                match name_token.token_type {
                    TokenType::Identifier => {
                        if self.is_module(name) {
                            match self.name_to_module.get(name) {
                                Some(module) => Ok(NamedEntity::Module(*module)),
                                None => Err(name_token.error("unknown module")),
                            }
                        } else if self.has_type_name(name) {
                            match self.get_potential_type_for_name(name) {
                                Some(PotentialType::Resolved(t)) => {
                                    Ok(NamedEntity::Type(t.clone()))
                                }
                                Some(PotentialType::Unresolved(t)) => {
                                    Ok(NamedEntity::UnresolvedType(t.clone()))
                                }
                                None => Err(name_token.error("unknown type")),
                            }
                        } else if let Some(class) = self.get_typeclass_for_name(name) {
                            Ok(NamedEntity::Typeclass(class.clone()))
                        } else if let Some((i, t)) = stack.get(name) {
                            // This is a stack variable
                            Ok(NamedEntity::Value(AcornValue::Variable(*i, t.clone())))
                        } else {
                            Ok(NamedEntity::new(self.checked_constant_value(
                                &LocalName::unqualified(name),
                                name_token,
                            )?))
                        }
                    }
                    TokenType::Numeral => {
                        let class = match &self.numerals {
                            Some(class) => class,
                            None => {
                                return Err(name_token
                                    .error("you must set a default type for numeric literals"));
                            }
                        };
                        let value = self.evaluate_number_with_class(
                            name_token,
                            project,
                            class,
                            name_token.text(),
                        )?;
                        Ok(NamedEntity::Value(value))
                    }
                    TokenType::SelfToken => {
                        if let Some((i, t)) = stack.get(name) {
                            // This is a stack variable
                            Ok(NamedEntity::Value(AcornValue::Variable(*i, t.clone())))
                        } else {
                            Err(name_token.error("unexpected location for 'self'"))
                        }
                    }
                    t => Err(name_token.error(&format!("unexpected {:?} token", t))),
                }
            }
        }
    }

    /// Evaluates a single dot operator.
    fn evaluate_dot_expression(
        &self,
        stack: &mut Stack,
        project: &Project,
        left: &Expression,
        right: &Expression,
    ) -> compilation::Result<NamedEntity> {
        let right_token = match right {
            Expression::Singleton(token) => token,
            _ => return Err(right.error("expected an identifier after a dot")),
        };
        let left_entity = self.evaluate_entity(stack, project, left)?;

        self.evaluate_name(right_token, project, stack, Some(left_entity))
    }

    /// Evaluates an expression that could represent any sort of named entity.
    /// It could be a type, a value, or a module.
    fn evaluate_entity(
        &self,
        stack: &mut Stack,
        project: &Project,
        expression: &Expression,
    ) -> compilation::Result<NamedEntity> {
        // Handle a plain old name
        if let Expression::Singleton(token) = expression {
            return self.evaluate_name(token, project, stack, None);
        }

        if let Expression::Binary(left, token, right) = expression {
            if token.token_type == TokenType::Dot {
                return self.evaluate_dot_expression(stack, project, left, right);
            }
        }

        // Resolve the head by its binding, rather than guessing from capitalization.
        // A type application can be the namespace of a subsequent member lookup.
        if let Expression::Apply(head, arguments) = expression {
            if let Expression::Grouping(opening, inner, _) = arguments.as_ref() {
                if opening.token_type == TokenType::LessThan {
                    let potential = match self.evaluate_entity(stack, project, head)? {
                        NamedEntity::Type(t) => Some(PotentialType::Resolved(t)),
                        NamedEntity::UnresolvedType(t) => Some(PotentialType::Unresolved(t)),
                        _ => None,
                    };
                    if let Some(potential) = potential {
                        let actuals = inner
                            .flatten_comma_separated_list()
                            .into_iter()
                            .map(|arg| self.evaluate_type(project, arg))
                            .collect::<compilation::Result<Vec<_>>>()?;
                        return Ok(NamedEntity::Type(potential.resolve_in_scope(
                            actuals,
                            expression,
                            &self.proof_scope,
                        )?));
                    }
                }
            }
        }

        // All remaining expressions must be values.
        let value = self.evaluate_value_with_stack(stack, expression, None, project)?;
        Ok(NamedEntity::Value(value))
    }

    /// Evaluates an infix operator.
    /// name is the special alphanumeric name that corresponds to the operator, like "+" expands to "add".
    fn evaluate_infix(
        &self,
        stack: &mut Stack,
        project: &Project,
        expression: &Expression,
        left: &Expression,
        token: &Token,
        right: &Expression,
        name: &str,
        expected_type: Option<&AcornType>,
    ) -> compilation::Result<AcornValue> {
        let left_value = self.evaluate_value_with_stack(stack, left, None, project)?;
        let right_value = self.evaluate_value_with_stack(stack, right, None, project)?;

        // Get the partial application to the left
        let partial = self.evaluate_instance_attribute(expression, project, left_value, name)?;
        let mut fa = match partial {
            AcornValue::Application(fa) => fa,
            _ => {
                return Err(expression.error(&format!(
                    "the '{}' operator requires a method named '{}'",
                    token, name
                )))
            }
        };
        match fa.function.get_type() {
            AcornType::Function(f) => {
                if f.arg_types.len() != 2 {
                    return Err(expression
                        .error(&format!("expected a binary function for '{}' method", name)));
                }
                right_value.check_type(Some(&f.arg_types[1]), expression)?;
            }
            _ => return Err(expression.error(&format!("unexpected type for '{}' method", name))),
        };

        fa.args.push(right_value);
        let value = AcornValue::apply(*fa.function, fa.args);
        value.check_type(expected_type, expression)?;
        Ok(value)
    }

    /// Imports a name from another module.
    /// The name could either be a type or a value.
    pub fn import_name(
        &mut self,
        project: &Project,
        module: ModuleId,
        name_token: &Token,
    ) -> compilation::Result<()> {
        let local_name = LocalName::unqualified(name_token.text());
        self.check_local_name_available(&local_name, name_token)?;
        let bindings = match project.get_bindings(module) {
            Some(b) => b,
            None => {
                return Err(
                    name_token.error(&format!("could not load bindings for imported module"))
                )
            }
        };
        let entity = bindings.evaluate_name(name_token, project, &Stack::new(), None)?;
        match entity {
            NamedEntity::Value(value) => {
                // Add a local alias that mirrors this constant's name in the imported module.
                if let Some(name) = value.simple_constant_name() {
                    self.add_alias_named(
                        &local_name,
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
                    Class {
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
                self.add_type_alias(&name_token.text(), acorn_type);
                Ok(())
            }
            NamedEntity::Unresolved(unresolved) => {
                self.add_alias_named(
                    &local_name,
                    unresolved.name.clone(),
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

    pub fn apply_potential(
        &self,
        source: &dyn ErrorSource,
        potential: PotentialValue,
        args: Vec<AcornValue>,
        expected_type: Option<&AcornType>,
    ) -> compilation::Result<AcornValue> {
        match potential {
            PotentialValue::Resolved(function) => function.check_apply(args, expected_type, source),
            PotentialValue::Unresolved(unresolved) => {
                self.resolve_with_inference(unresolved, args, &[], expected_type, source)
            }
        }
    }

    /// Apply a pending declaration while keeping its ordered actuals and source argument ranges.
    fn resolve_with_inference(
        &self,
        unresolved: UnresolvedConstant,
        args: Vec<AcornValue>,
        arg_sources: &[&Expression],
        expected_type: Option<&AcornType>,
        source: &dyn ErrorSource,
    ) -> compilation::Result<AcornValue> {
        if unresolved.generic_type.has_arbitrary() {
            return Err(source.error("generic function cannot capture arbitrary types"));
        }
        let mut unifier = TypeUnifier::new(&self.proof_scope);
        if !args.is_empty() {
            let AcornType::Function(ft) = &unresolved.generic_type else {
                return Err(source.error("expected a function"));
            };
            if args.len() > ft.arg_types.len() {
                return Err(source.error(&format!(
                    "expected <= {} arguments, but got {}",
                    ft.arg_types.len(),
                    args.len()
                )));
            }
            for (i, (arg, expected)) in args.iter().zip(&ft.arg_types).enumerate() {
                let actual = arg.get_type();
                if let Err(reason) = unifier.match_instance(expected, &actual) {
                    let arg_source: &dyn ErrorSource =
                        arg_sources.get(i).map_or(source, |expr| *expr);
                    return Err(arg_source.error(&format!(
                        "argument {} expected type {}, but got {}{}",
                        i + 1,
                        expected.diagnostic_name(),
                        actual,
                        reason
                    )));
                }
            }
        }
        // Infer missing formals from the remaining signature of a partial call.
        // Fully inferred calls still receive the normal result type check below.
        if let Some(target) = expected_type.filter(|_| unifier.len() < unresolved.params.len()) {
            let applied;
            let remaining = match &unresolved.generic_type {
                AcornType::Function(ft) if !args.is_empty() => {
                    applied = ft.applied_type(args.len());
                    &applied
                }
                ty => ty,
            };
            if let Err(reason) = unifier.match_instance(remaining, target) {
                return Err(source.error(&format!(
                    "return value expected type {}, but got {}{}",
                    target,
                    remaining.diagnostic_name(),
                    reason
                )));
            }
        }
        let actuals = unresolved
            .params
            .iter()
            .map(|formal| {
                unifier.get(&formal.name).cloned().ok_or_else(|| {
                    source.error(&format!(
                        "parameter {} could not be inferred. Specify the type arguments explicitly",
                        formal.name
                    ))
                })
            })
            .collect::<compilation::Result<Vec<_>>>()?;
        let instance = unresolved.resolve(source, actuals, &self.proof_scope)?;
        instance.check_apply(args, expected_type, source)
    }

    fn infer_and_apply(
        &self,
        stack: &mut Stack,
        unresolved: UnresolvedConstant,
        arg_exprs: Vec<&Expression>,
        expected_type: Option<&AcornType>,
        project: &Project,
        source: &dyn ErrorSource,
    ) -> compilation::Result<AcornValue> {
        let AcornType::Function(ft) = &unresolved.generic_type else {
            return Err(source.error("expected a function"));
        };
        if arg_exprs.len() > ft.arg_types.len() {
            return Err(source.error(&format!(
                "expected <= {} arguments, but got {}",
                ft.arg_types.len(),
                arg_exprs.len()
            )));
        }
        let args = arg_exprs
            .iter()
            .map(|expr| self.evaluate_value_with_stack(stack, expr, None, project))
            .collect::<compilation::Result<Vec<_>>>()?;
        self.resolve_with_inference(unresolved, args, &arg_exprs, expected_type, source)
    }

    /// Evaluate a completed value; unresolved declarations cannot enter nested proof expressions.
    pub fn evaluate_value_with_stack(
        &self,
        stack: &mut Stack,
        expression: &Expression,
        expected_type: Option<&AcornType>,
        project: &Project,
    ) -> compilation::Result<AcornValue> {
        let potential = self.evaluate_potential_value(stack, expression, expected_type, project)?;
        let value = match (potential, expected_type) {
            // A standalone function has no supplied arguments. Match its entire signature.
            (PotentialValue::Unresolved(decl), Some(target)) => {
                return self.resolve_with_inference(decl, vec![], &[], Some(target), expression);
            }
            (other, _) => other.value(expression)?,
        };
        value.check_type(expected_type, expression)?;
        Ok(value)
    }

    /// Evaluates an expression that describes a value, with a stack given as context.
    /// Only function heads may carry pending generic arguments.
    fn evaluate_potential_value(
        &self,
        stack: &mut Stack,
        expression: &Expression,
        expected_type: Option<&AcornType>,
        project: &Project,
    ) -> compilation::Result<PotentialValue> {
        let value = match expression {
            Expression::Singleton(token) => match token.token_type {
                TokenType::Axiom => {
                    Err(token.error("axiom is only allowed as a complete declaration value"))
                }
                TokenType::ForAll | TokenType::Exists | TokenType::Function => {
                    return Err(token.error("binder keywords cannot be used as values"));
                }
                TokenType::True | TokenType::False => {
                    AcornType::Bool.check_eq(expected_type, token)?;
                    Ok(AcornValue::Bool(token.token_type == TokenType::True))
                }
                TokenType::Identifier | TokenType::Numeral | TokenType::SelfToken => {
                    let entity = self.evaluate_name(token, project, stack, None)?;
                    return entity.expect_potential_value(expected_type, expression);
                }
                token_type => Err(token.error(&format!(
                    "identifier expression has token type {:?}",
                    token_type
                ))),
            },
            Expression::Unary(token, expr) => match token.token_type {
                TokenType::Not => {
                    AcornType::Bool.check_eq(expected_type, expression)?;
                    let value = self.evaluate_value_with_stack(
                        stack,
                        expr,
                        Some(&AcornType::Bool),
                        project,
                    )?;
                    Ok(AcornValue::Not(Box::new(value)))
                }

                operator => {
                    let name = operator.to_prefix_magic_method_name().ok_or_else(|| {
                        token.error("unexpected unary operator in value expression")
                    })?;
                    let operand = self.evaluate_value_with_stack(stack, expr, None, project)?;
                    let value = self.evaluate_instance_attribute(token, project, operand, name)?;
                    value.check_type(expected_type, token)?;
                    Ok(value)
                }
            },
            Expression::Binary(left, token, right) => match token.token_type {
                // Older libraries use arrows in propositions. Accept both spellings
                // on input while reserving arrows for types in generated code.
                TokenType::RightArrow | TokenType::Implies => {
                    AcornType::Bool.check_eq(expected_type, expression)?;
                    let left_value = self.evaluate_value_with_stack(
                        stack,
                        left,
                        Some(&AcornType::Bool),
                        project,
                    )?;
                    let right_value = self.evaluate_value_with_stack(
                        stack,
                        right,
                        Some(&AcornType::Bool),
                        project,
                    )?;

                    Ok(AcornValue::Binary(
                        BinaryOp::Implies,
                        Box::new(left_value),
                        Box::new(right_value),
                    ))
                }
                TokenType::Equals => {
                    AcornType::Bool.check_eq(expected_type, expression)?;
                    let left_value = self.evaluate_value_with_stack(stack, left, None, project)?;
                    let right_value = self.evaluate_value_with_stack(
                        stack,
                        right,
                        Some(&left_value.get_type()),
                        project,
                    )?;
                    Ok(AcornValue::Binary(
                        BinaryOp::Equals,
                        Box::new(left_value),
                        Box::new(right_value),
                    ))
                }
                TokenType::NotEquals => {
                    AcornType::Bool.check_eq(expected_type, expression)?;
                    let left_value = self.evaluate_value_with_stack(stack, left, None, project)?;
                    let right_value = self.evaluate_value_with_stack(
                        stack,
                        right,
                        Some(&left_value.get_type()),
                        project,
                    )?;
                    Ok(AcornValue::Binary(
                        BinaryOp::NotEquals,
                        Box::new(left_value),
                        Box::new(right_value),
                    ))
                }
                TokenType::And => {
                    AcornType::Bool.check_eq(expected_type, expression)?;
                    let left_value = self.evaluate_value_with_stack(
                        stack,
                        left,
                        Some(&AcornType::Bool),
                        project,
                    )?;
                    let right_value = self.evaluate_value_with_stack(
                        stack,
                        right,
                        Some(&AcornType::Bool),
                        project,
                    )?;
                    Ok(AcornValue::Binary(
                        BinaryOp::And,
                        Box::new(left_value),
                        Box::new(right_value),
                    ))
                }
                TokenType::Or => {
                    AcornType::Bool.check_eq(expected_type, expression)?;
                    let left_value = self.evaluate_value_with_stack(
                        stack,
                        left,
                        Some(&AcornType::Bool),
                        project,
                    )?;
                    let right_value = self.evaluate_value_with_stack(
                        stack,
                        right,
                        Some(&AcornType::Bool),
                        project,
                    )?;
                    Ok(AcornValue::Binary(
                        BinaryOp::Or,
                        Box::new(left_value),
                        Box::new(right_value),
                    ))
                }
                TokenType::Dot => {
                    let entity = self.evaluate_dot_expression(stack, project, left, right)?;
                    return entity.expect_potential_value(expected_type, expression);
                }
                token_type => match token_type.to_infix_magic_method_name() {
                    Some(name) => self.evaluate_infix(
                        stack,
                        project,
                        expression,
                        left,
                        token,
                        right,
                        name,
                        expected_type,
                    ),
                    None => Err(expression.error(&format!(
                        "unexpected operator '{}' in value expression",
                        token
                    ))),
                },
            },
            Expression::Apply(function_expr, args_expr) => {
                let function =
                    self.evaluate_potential_value(stack, function_expr, None, project)?;
                let arg_exprs = match args_expr.as_ref() {
                    Expression::Grouping(_, arguments, _) => {
                        let arguments = arguments.flatten_comma_separated_list();
                        if args_expr.is_type_argument_list() {
                            let PotentialValue::Unresolved(unresolved) = function else {
                                return Err(args_expr.error("unexpected type argument list"));
                            };
                            if arguments.len() != unresolved.params.len() {
                                return Err(args_expr.error(&format!(
                                    "expected {} type arguments, but got {}",
                                    unresolved.params.len(),
                                    arguments.len()
                                )));
                            }
                            let actual_arguments = arguments
                                .into_iter()
                                .map(|argument| self.evaluate_type(project, argument))
                                .collect::<compilation::Result<Vec<_>>>()?;
                            let instance = unresolved.resolve(
                                args_expr.as_ref(),
                                actual_arguments,
                                &self.proof_scope,
                            )?;
                            instance.check_type(expected_type, expression)?;
                            return Ok(PotentialValue::Resolved(instance));
                        }
                        arguments
                    }
                    _ => return Err(args_expr.error("expected a grouped argument list")),
                };
                let function_type = match function.get_type() {
                    AcornType::Function(function) => function,
                    _ => return Err(function_expr.error("expected a function")),
                };

                if function_type.arg_types.len() < arg_exprs.len() {
                    return Err(args_expr.error(&format!(
                        "expected <= {} arguments, but got {}",
                        function_type.arg_types.len(),
                        arg_exprs.len()
                    )));
                }

                let function = match function {
                    PotentialValue::Unresolved(unresolved) => {
                        return self
                            .infer_and_apply(
                                stack,
                                unresolved,
                                arg_exprs,
                                expected_type,
                                project,
                                &**function_expr,
                            )
                            .map(PotentialValue::Resolved);
                    }
                    PotentialValue::Resolved(function) => function,
                };

                // Ordinary functions keep the types declared in their current scope.
                let mut args = vec![];
                for (i, arg_expr) in arg_exprs.iter().enumerate() {
                    let arg_type = &function_type.arg_types[i];
                    let arg =
                        self.evaluate_value_with_stack(stack, arg_expr, Some(arg_type), project)?;
                    // Some expression forms do not use the expectation while evaluating.
                    // Enforce the argument type at the application boundary as well.
                    arg.check_type(Some(arg_type), *arg_expr)?;
                    args.push(arg);
                }
                check_type(
                    &**function_expr,
                    expected_type,
                    &function_type.applied_type(args.len()),
                )?;
                Ok(AcornValue::apply(function, args))
            }
            Expression::Grouping(_, e, _) => {
                return self.evaluate_potential_value(stack, e, expected_type, project);
            }
            Expression::Binder(token, args, body, _) => {
                if args.len() < 1 {
                    return Err(token.error("binders must have at least one argument"));
                }
                let (arg_names, arg_types) = self.bind_args(stack, project, args, None)?;
                let body_type = match token.token_type {
                    TokenType::ForAll => Some(&AcornType::Bool),
                    TokenType::Exists => Some(&AcornType::Bool),
                    _ => None,
                };
                let ret_val = match self.evaluate_value_with_stack(stack, body, body_type, project)
                {
                    Ok(value) => match token.token_type {
                        TokenType::ForAll => Ok(AcornValue::ForAll(arg_types, Box::new(value))),
                        TokenType::Exists => Ok(AcornValue::Exists(arg_types, Box::new(value))),
                        TokenType::Function => Ok(AcornValue::Lambda(arg_types, Box::new(value))),
                        _ => Err(token.error("expected a binder identifier token")),
                    },
                    Err(e) => Err(e),
                };
                stack.remove_all(&arg_names);
                if ret_val.is_ok()
                    && token.token_type == TokenType::Function
                    && expected_type.is_some()
                {
                    // We could check this before creating the value rather than afterwards.
                    // It seems theoretically faster but I'm not sure if there's any reason to.
                    ret_val.as_ref().unwrap().check_type(expected_type, token)?;
                }
                ret_val
            }
            Expression::IfThenElse(_, cond_exp, if_exp, else_exp, _) => {
                let cond = self.evaluate_value_with_stack(
                    stack,
                    cond_exp,
                    Some(&AcornType::Bool),
                    project,
                )?;
                let if_value =
                    self.evaluate_value_with_stack(stack, if_exp, expected_type, project)?;
                let else_value = self.evaluate_value_with_stack(
                    stack,
                    else_exp,
                    Some(&if_value.get_type()),
                    project,
                )?;
                Ok(AcornValue::IfThenElse(
                    Box::new(cond),
                    Box::new(if_value),
                    Box::new(else_value),
                ))
            }
            Expression::Match(_, scrutinee_exp, case_exps, _) => {
                let scrutinee =
                    self.evaluate_value_with_stack(stack, scrutinee_exp, None, project)?;
                let scrutinee_type = scrutinee.get_type();
                let mut cases = vec![];
                let mut result_type = expected_type.cloned();
                let mut indices = vec![];
                let mut all_cases = false;
                for (pattern_exp, result_exp) in case_exps {
                    let (constructor, args, i, total) =
                        self.evaluate_pattern(project, &scrutinee_type, pattern_exp)?;
                    // Check every outer-scope conflict before binding any case locals.
                    for (name, _) in &args {
                        if stack.get(name).is_some() {
                            return Err(pattern_exp.error(&format!("name {} already bound", name)));
                        }
                    }
                    if indices.contains(&i) {
                        return Err(pattern_exp
                            .error("cannot have multiple cases for the same constructor"));
                    }
                    indices.push(i);
                    if total == indices.len() {
                        all_cases = true;
                    }
                    // Build the pattern from the checked constructor and freshly
                    // bound variables. Re-evaluating the syntax loses inferred types.
                    let mut variables = Vec::with_capacity(args.len());
                    for (name, arg_type) in &args {
                        let index = stack.insert(name.clone(), arg_type.clone());
                        variables.push(AcornValue::Variable(index, arg_type.clone()));
                    }
                    let pattern = AcornValue::apply(constructor, variables);
                    let result = self.evaluate_value_with_stack(
                        stack,
                        result_exp,
                        result_type.as_ref(),
                        project,
                    );
                    let mut arg_types = Vec::with_capacity(args.len());
                    for (name, arg_type) in args {
                        stack.remove(&name);
                        arg_types.push(arg_type);
                    }
                    let result = result?;
                    if result_type.is_none() {
                        result_type = Some(result.get_type());
                    }
                    cases.push((arg_types, pattern, result));
                }
                if !all_cases {
                    return Err(expression.error("not all constructors are covered in this match"));
                }
                Ok(AcornValue::Match(Box::new(scrutinee), cases))
            }
        }?;
        Ok(PotentialValue::Resolved(value))
    }

    pub(crate) fn evaluate_typeclass(
        &self,
        project: &Project,
        expression: &Expression,
    ) -> compilation::Result<Typeclass> {
        match self.evaluate_entity(&mut Stack::new(), project, expression)? {
            NamedEntity::Typeclass(class) => Ok(class),
            _ => Err(expression.error("expected a typeclass")),
        }
    }

    /// Validate a complete parameter list before introducing any temporary bindings.
    /// Bounds retain the canonical typeclass identity and declaration order.
    pub fn evaluate_type_params(
        &self,
        expressions: &[TypeParamExpr],
        project: &Project,
    ) -> compilation::Result<Vec<TypeParam>> {
        let mut seen = HashSet::with_capacity(expressions.len());
        let mut params = Vec::with_capacity(expressions.len());
        for expression in expressions {
            let name = expression.name.text();
            self.check_typename_available(name, &expression.name)?;
            if !seen.insert(name) {
                return Err(expression.name.error("duplicate type parameter"));
            }
            let typeclass = expression
                .typeclass
                .as_ref()
                .map(|bound| self.evaluate_typeclass(project, bound))
                .transpose()?;
            params.push(TypeParam {
                name: name.to_string(),
                typeclass,
            });
        }
        Ok(params)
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
    /// class_type should be provided if this is the definition of a member function.
    ///
    /// The return value is "unbound" in the sense that it has variable atoms that are not
    /// bound within any lambda, exists, or forall value.
    pub fn evaluate_scoped_value(
        &mut self,
        type_params: &[TypeParamExpr],
        args: &[Declaration],
        value_type_expr: Option<&Expression>,
        value_expr: &Expression,
        class_type: Option<&AcornType>,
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
            class_type,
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
        class_type: Option<&AcornType>,
        function_name: Option<&LocalName>,
        project: &Project,
    ) -> compilation::Result<(
        Vec<TypeParam>,
        Vec<String>,
        Vec<AcornType>,
        Option<AcornValue>,
        AcornType,
    )> {
        let mut scope = self.clone();
        scope.evaluate_scoped_value_in_scope(
            type_params,
            args,
            value_type_expr,
            value_expr,
            class_type,
            function_name,
            project,
        )
    }

    fn evaluate_scoped_value_in_scope(
        &mut self,
        type_params: &[TypeParamExpr],
        args: &[Declaration],
        value_type_expr: Option<&Expression>,
        value_expr: &Expression,
        class_type: Option<&AcornType>,
        function_name: Option<&LocalName>,
        project: &Project,
    ) -> compilation::Result<(
        Vec<TypeParam>,
        Vec<String>,
        Vec<AcornType>,
        Option<AcornValue>,
        AcornType,
    )> {
        // Bind only after the entire list and its bounds have been validated.
        let type_param_names = self.evaluate_type_params(type_params, project)?;
        for param in &type_param_names {
            self.add_type_variable(&param.name, param.typeclass.clone());
        }
        let mut stack = Stack::new();
        let (arg_names, arg_types) = self.bind_args(&mut stack, project, args, class_type)?;

        if let Some(name) = function_name {
            if self.constant_name_in_use(name) {
                return Err(value_expr.error("function name conflicts with a type parameter"));
            }
        }

        // Evaluate the inner value using our modified bindings
        let value_type = match value_type_expr {
            Some(e) => self.evaluate_type(project, e)?,
            None => AcornType::Bool,
        };
        if !type_param_names.is_empty()
            && (arg_types.iter().any(AcornType::has_arbitrary) || value_type.has_arbitrary())
        {
            return Err(
                value_expr.error("generic declarations cannot capture outer arbitrary types")
            );
        }
        if let Some(name) = function_name {
            let function_type = AcornType::functional(arg_types.clone(), value_type.clone());
            self.add_constant_named(name, type_param_names.clone(), function_type, None, None);
        }
        let value = if value_expr.is_axiom() {
            None
        } else {
            let value =
                self.evaluate_value_with_stack(&mut stack, value_expr, Some(&value_type), project)?;
            if let Some(name) = function_name {
                let mut checker = TerminationChecker::new_named(
                    GlobalName::new(self.module_id, name.clone()),
                    arg_types.len(),
                );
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

        if !type_param_names.is_empty() && value.as_ref().is_some_and(AcornValue::has_arbitrary) {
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
        answer: &mut HashMap<String, AcornType>,
    ) -> Result<(), String> {
        match value {
            AcornValue::Variable(_, _) | AcornValue::Bool(_) => {}
            AcornValue::Constant(c) => {
                if c.name.module_id == self.module_id && !self.canonical_name_matches(&c.name) {
                    if !c.params.is_empty() {
                        return Err(format!(
                            "cannot export scoped generic constant '{}' from this block",
                            c.name.local_name
                        ));
                    }
                    let LocalName::Unqualified(name) = &c.name.local_name else {
                        return Err(format!(
                            "cannot export unknown qualified constant '{}' from this block",
                            c.name.local_name
                        ));
                    };
                    answer.insert(name.clone(), c.instance_type.clone());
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
            AcornValue::Not(value) => {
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
            let bindings = if self.module_id == c.name.module_id {
                self
            } else {
                &project
                    .get_env_by_id(c.name.module_id)
                    .expect("missing module during add_proposition")
                    .bindings
            };
            if !bindings.is_theorem_named(&c.name.local_name) {
                return None;
            }
            let (definition, params) =
                bindings.get_definition_and_params_named(&c.name.local_name)?;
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

    /// Returns an error if this type can't be encoded. For example, it could be a type that
    /// is not obviously accessible from this scope.
    fn type_to_expr(&self, acorn_type: &AcornType) -> Result<Expression, CodeGenError> {
        if let AcornType::Function(ft) = acorn_type {
            let mut args = vec![];
            for arg_type in &ft.arg_types {
                args.push(self.type_to_expr(arg_type)?);
            }
            let lhs = if args.len() == 1 && !matches!(ft.arg_types[0], AcornType::Function(_)) {
                args.pop().unwrap()
            } else {
                Expression::generate_grouping(args)
            };
            let rhs = self.type_to_expr(&ft.return_type)?;
            return Ok(Expression::Binary(
                Box::new(lhs),
                TokenType::RightArrow.generate(),
                Box::new(rhs),
            ));
        }

        if let Some(name) = self.type_to_typename.get(acorn_type) {
            return Ok(Expression::generate_identifier(name));
        }
        // A generic signature may refer to the fixed version of its formal
        // inside the proof. Never substitute a same-named but different bound.
        if let AcornType::Variable(param) = acorn_type {
            if matches!(self.get_type_for_name(&param.name), Some(AcornType::Arbitrary(local)) if local == param)
            {
                return Ok(Expression::generate_identifier(&param.name));
            }
        }
        if let AcornType::Data(
            Class {
                module_id: module,
                name: type_name,
            },
            actuals,
        ) = acorn_type
        {
            let family = (*module, type_name.clone(), actuals.len());
            if let Some(alias) = self.generic_type_aliases.get(&family) {
                return self.parametrize_type_expr(Expression::generate_identifier(alias), actuals);
            }
            let head = if *module == self.module_id && self.has_type_name(type_name) {
                Some(Expression::generate_identifier(type_name))
            } else {
                self.module_to_name.get(module).map(|module_name| {
                    Expression::generate_identifier_chain(&[module_name, type_name])
                })
            };
            if let Some(head) = head {
                return self.parametrize_type_expr(head, actuals);
            }
        }
        Err(CodeGenError::unnamed_type(acorn_type))
    }

    fn parametrize_type_expr(
        &self,
        head: Expression,
        actuals: &[AcornType],
    ) -> Result<Expression, CodeGenError> {
        if actuals.is_empty() {
            return Ok(head);
        }
        let arguments = actuals
            .iter()
            .map(|t| self.type_to_expr(t))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Expression::Apply(
            Box::new(head),
            Box::new(Expression::generate_type_arguments(arguments)),
        ))
    }

    /// Find an unused generated variable or witness name across every namespace.
    fn next_indexed_var(&self, prefix: char, next_index: &mut u32) -> String {
        loop {
            let name = format!("{}{}", prefix, next_index);
            *next_index += 1;
            if !self.name_in_use(&name) {
                return name;
            }
        }
    }

    /// Render a single expression with fresh variable and witness names.
    /// Return an error when a required type or constant is unavailable in this scope.
    pub fn value_to_code(&self, value: &AcornValue) -> Result<String, CodeGenError> {
        let mut var_names = vec![];
        let mut next_x = 0;
        let mut next_k = 0;
        let expr = self.value_to_expr(value, &mut var_names, &mut next_x, &mut next_k)?;
        Ok(expr.to_string())
    }

    /// Render a canonical name without reconstructing its identity from display text.
    fn name_to_expr(&self, name: &GlobalName) -> Result<Expression, CodeGenError> {
        let module = name.module_id;
        let spelling = name.local_name.to_string();
        if module == crate::module::SKOLEM {
            return Err(CodeGenError::skolem(&spelling));
        }
        if module == self.module_id && self.hidden_codegen_names.contains(&spelling) {
            return Err(CodeGenError::UnhandledValue(
                "name is declared after the selected goal".into(),
            ));
        }
        if let LocalName::Attribute(receiver, member) = &name.local_name {
            if let Some(class) = self
                .get_type_for_typename(receiver)
                .and_then(PotentialType::base_class)
            {
                if class.name == *receiver
                    && self
                        .extension(class, member)
                        .is_some_and(|ext| ext.owner == module)
                {
                    return Ok(Expression::generate_identifier_chain(&[receiver, member]));
                }
            }
        }
        let parts: Vec<&str> = match &name.local_name {
            LocalName::Instance(class, member, target) => {
                let registered = if module == self.module_id {
                    self.instance_scope(target, class).is_some_and(|scope| {
                        self.get_constant_value(scope).is_none()
                            && spelling == format!("{}.{}", scope, member)
                            && self.get_constant_value_named(&name.local_name).is_some()
                    })
                } else {
                    self.imported_instance_members
                        .get(&(module, spelling.clone()))
                        == Some(class)
                };
                if !registered {
                    return Err(CodeGenError::UnhandledValue(
                        "unregistered canonical instance namespace".into(),
                    ));
                }
                vec![target, &class.name, member]
            }
            _ => name.local_name.name_chain().ok_or_else(|| {
                CodeGenError::UnhandledValue("invalid structured constant name".into())
            })?,
        };
        if let LocalName::Attribute(owner, member) = &name.local_name {
            if !member.is_empty() && member.chars().all(|ch| ch.is_ascii_digit()) {
                let numeral = TokenType::Numeral.new_token(member);
                if self
                    .numerals
                    .as_ref()
                    .is_some_and(|class| class.module_id == module && &class.name == owner)
                {
                    return Ok(Expression::Singleton(numeral));
                }
                let numeric_type =
                    self.name_to_expr(&GlobalName::new(module, LocalName::unqualified(owner)))?;
                return Ok(Expression::generate_dot(
                    numeric_type,
                    Expression::Singleton(numeral),
                ));
            }
        }
        if module == self.module_id {
            return Ok(Expression::generate_identifier_chain(&parts));
        }
        if let Some(alias) = self.canonical_to_alias.get(name) {
            if let Some(info) = self.constant_info_by_spelling(alias) {
                if Self::value_name(&info.value) != Some(name) {
                    return Err(CodeGenError::UnhandledValue(
                        "alias refers to a different canonical constant".into(),
                    ));
                }
            }
            return Ok(Expression::generate_identifier(alias));
        }
        match &name.local_name {
            LocalName::Instance(class, member, target) => {
                let data = self
                    .proof_scope
                    .implementations
                    .iter()
                    .find_map(|(key, owner)| {
                        (*owner == module && key.class == *class && key.data.name == *target)
                            .then(|| key.data.clone())
                    })
                    .unwrap_or_else(|| Class::new(module, target.clone()));
                let data_type = AcornType::Data(data, vec![]);
                if let Some(alias) = self.type_to_typename.get(&data_type) {
                    return Ok(Expression::generate_identifier_chain(&[
                        alias,
                        &class.name,
                        member,
                    ]));
                }
            }
            LocalName::Attribute(owner, member) => {
                if let Some(alias) = self
                    .canonical_to_alias
                    .get(&GlobalName::new(module, LocalName::unqualified(owner)))
                {
                    return Ok(Expression::generate_identifier_chain(&[alias, member]));
                }
                let data_type = AcornType::Data(Class::new(module, owner.clone()), vec![]);
                if let Some(alias) = self.type_to_typename.get(&data_type) {
                    return Ok(Expression::generate_identifier_chain(&[alias, member]));
                }
            }
            _ => {}
        }
        let module_name = self
            .module_to_name
            .get(&module)
            .ok_or_else(|| CodeGenError::UnimportedModule(module, spelling))?;
        let mut qualified = Vec::with_capacity(parts.len() + 1);
        qualified.push(module_name.as_str());
        qualified.extend(parts);
        Ok(Expression::generate_identifier_chain(&qualified))
    }

    /// If use_x is true we use x-variables; otherwise we use k-variables.
    fn generate_quantifier_expr(
        &self,
        token_type: TokenType,
        quants: &Vec<AcornType>,
        value: &AcornValue,
        var_names: &mut Vec<String>,
        use_x: bool,
        next_x: &mut u32,
        next_k: &mut u32,
    ) -> Result<Expression, CodeGenError> {
        let initial_var_names_len = var_names.len();
        let mut decls = vec![];
        for arg_type in quants {
            let var_name = if use_x {
                self.next_indexed_var('x', next_x)
            } else {
                self.next_indexed_var('k', next_k)
            };
            let name_token = TokenType::Identifier.new_token(&var_name);
            var_names.push(var_name);
            let type_expr = self.type_to_expr(arg_type)?;
            let var_name = Declaration::Typed(name_token, type_expr);
            let decl = var_name;
            decls.push(decl);
        }
        let subresult = self.value_to_expr(value, var_names, next_x, next_k)?;
        var_names.truncate(initial_var_names_len);
        Ok(Expression::Binder(
            token_type.generate(),
            decls,
            Box::new(subresult),
            TokenType::RightBrace.generate(),
        ))
    }

    /// Omit explicit arguments only when this application supplies enough typed
    /// arguments to infer every formal parameter in a known declaration.
    fn can_infer_type_arguments(&self, constant: &ConstantInstance, supplied: usize) -> bool {
        if let Some(&prefix) = self.imported_inference_prefixes.get(&constant.name) {
            return constant.params.len() == 1 && supplied >= prefix;
        }
        let (params, signature) = if constant.name.module_id == self.module_id {
            if !self.canonical_name_matches(&constant.name) {
                return false;
            }
            let Some(info) = self
                .stored_info(&constant.name.local_name)
                .filter(|info| info.canonical)
            else {
                return false;
            };
            let signature = match &info.value {
                PotentialValue::Unresolved(declaration) => &declaration.generic_type,
                PotentialValue::Resolved(AcornValue::Constant(value)) => &value.instance_type,
                _ => return false,
            };
            (info.value.unresolved_params(), signature)
        } else {
            let Some(alias) = self.canonical_to_alias.get(&constant.name) else {
                return false;
            };
            let Some(info) = self
                .constant_info_by_spelling(alias)
                .filter(|info| !info.canonical)
            else {
                return false;
            };
            if Self::value_name(&info.value) != Some(&constant.name) {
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
        params.len() == constant.params.len()
            && supplied <= function.arg_types.len()
            && params.iter().all(|name| {
                function
                    .arg_types
                    .iter()
                    .take(supplied)
                    .any(|t| t.has_type_variable(&name.name))
            })
    }

    /// Convert an AcornValue to an Expression.
    fn value_to_expr(
        &self,
        value: &AcornValue,
        var_names: &mut Vec<String>,
        next_x: &mut u32,
        next_k: &mut u32,
    ) -> Result<Expression, CodeGenError> {
        match value {
            AcornValue::Variable(i, _) => {
                Ok(Expression::generate_identifier(&var_names[*i as usize]))
            }
            AcornValue::Application(fa) => {
                let mut args = vec![];
                for arg in &fa.args {
                    args.push(self.value_to_expr(arg, var_names, next_x, next_k)?);
                }

                // A bound fixes the class argument. A generic data method may
                // still require explicit arguments beyond its receiver.
                let receiver = fa.args[0].get_type();
                let member = fa.function.as_attribute(&receiver).filter(|_| {
                    !matches!(&receiver, AcornType::Data(..))
                        || matches!(fa.function.as_ref(), AcornValue::Constant(c) if c.params.is_empty())
                });
                if let Some(name) = member {
                    // Keep partial or function-valued methods in member notation so
                    // subsequent application cannot change the prefix grouping.
                    if args.len() == 1 && !matches!(value.get_type(), AcornType::Function(_)) {
                        if let Some(op) = TokenType::from_magic_method_name(name)
                            .filter(|op| op.to_prefix_magic_method_name() == Some(name))
                        {
                            return Ok(Expression::generate_unary(op, args.pop().unwrap()));
                        }
                    }
                    if args.len() == 2 {
                        // Infix operators
                        if let Some(op) = TokenType::from_magic_method_name(name)
                            .filter(|op| op.to_infix_magic_method_name() == Some(name))
                        {
                            let right = args.pop().unwrap();
                            let left = args.pop().unwrap();
                            return Ok(Expression::generate_binary(left, op, right));
                        }

                        // Long numeric literals
                        if name == "read" && args[0].is_number() {
                            if let Some(digit) = args[1].to_digit() {
                                let left = args.remove(0);
                                return Ok(Expression::generate_number(left, digit));
                            }
                        }
                    }

                    // General member functions
                    let instance = args.remove(0);
                    let bound = Expression::generate_binary(
                        instance,
                        TokenType::Dot,
                        Expression::generate_identifier(name),
                    );
                    if args.len() == 0 {
                        // Like foo.bar
                        return Ok(bound);
                    } else {
                        // Like foo.bar(baz, qux)
                        let applied = Expression::Apply(
                            Box::new(bound),
                            Box::new(Expression::generate_grouping(args)),
                        );
                        return Ok(applied);
                    }
                }

                let f = match fa.function.as_ref() {
                    AcornValue::Constant(c)
                        if !c.params.is_empty()
                            && self.can_infer_type_arguments(c, fa.args.len()) =>
                    {
                        self.name_to_expr(&c.name)?
                    }
                    _ => self.value_to_expr(&fa.function, var_names, next_x, next_k)?,
                };
                let grouped_args = Expression::generate_grouping(args);
                Ok(Expression::Apply(Box::new(f), Box::new(grouped_args)))
            }
            AcornValue::Binary(op, left, right) => {
                let left = self.value_to_expr(left, var_names, next_x, next_k)?;
                let right = self.value_to_expr(right, var_names, next_x, next_k)?;
                Ok(Expression::generate_binary(left, op.token_type(), right))
            }
            AcornValue::Not(x) => {
                let x = self.value_to_expr(x, var_names, next_x, next_k)?;
                Ok(Expression::generate_unary(TokenType::Not, x))
            }
            AcornValue::ForAll(quants, value) => self.generate_quantifier_expr(
                TokenType::ForAll,
                quants,
                value,
                var_names,
                true,
                next_x,
                next_k,
            ),
            AcornValue::Exists(quants, value) => self.generate_quantifier_expr(
                TokenType::Exists,
                quants,
                value,
                var_names,
                false,
                next_x,
                next_k,
            ),
            AcornValue::Lambda(quants, value) => self.generate_quantifier_expr(
                TokenType::Function,
                quants,
                value,
                var_names,
                true,
                next_x,
                next_k,
            ),
            AcornValue::Bool(b) => {
                let token = if *b {
                    TokenType::True.generate()
                } else {
                    TokenType::False.generate()
                };
                Ok(Expression::Singleton(token))
            }
            AcornValue::Constant(c) => {
                if let [receiver] = c.params.as_slice() {
                    if let Some(class) = receiver.as_typeclass_representative() {
                        if let Some(member) = c.name.as_typeclass_attribute(class) {
                            return Ok(Expression::generate_binary(
                                self.type_to_expr(receiver)?,
                                TokenType::Dot,
                                Expression::generate_identifier(member),
                            ));
                        }
                    }
                }
                // Only an application with enough typed arguments can omit these.
                self.parametrize_type_expr(self.name_to_expr(&c.name)?, &c.params)
            }
            AcornValue::IfThenElse(condition, if_value, else_value) => {
                let condition = self.value_to_expr(condition, var_names, next_x, next_k)?;
                let if_value = self.value_to_expr(if_value, var_names, next_x, next_k)?;
                let else_value = self.value_to_expr(else_value, var_names, next_x, next_k)?;
                Ok(Expression::IfThenElse(
                    TokenType::If.generate(),
                    Box::new(condition),
                    Box::new(if_value),
                    Box::new(else_value),
                    TokenType::RightBrace.generate(),
                ))
            }
            AcornValue::Match(..) => Err(CodeGenError::UnhandledValue(
                "match expression code generation is not supported yet".to_string(),
            )),
        }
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
        let type_expr = self.type_to_expr(&acorn_type).unwrap();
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
    fn codegen_positions_restore_prior_aliases_module_spelling_and_numeric_default() {
        let mut bindings = BindingMap::new(FIRST_NORMAL);
        bindings.import_module("early", FIRST_NORMAL + 1);
        let item = AcornType::Data(Class::new(FIRST_NORMAL + 1, "Item".into()), vec![]);
        let numeral =
            AcornValue::new_constant(FIRST_NORMAL + 1, "Item.0".into(), vec![], item.clone());
        let value =
            AcornValue::new_constant(FIRST_NORMAL + 1, "value".into(), vec![], item.clone());
        let first = bindings.codegen_position();
        bindings.add_alias(
            "first_alias",
            FIRST_NORMAL + 1,
            "value".into(),
            PotentialValue::Resolved(value.clone()),
        );
        let with_alias = bindings.codegen_position();
        bindings.import_module("later", FIRST_NORMAL + 1);
        bindings.add_type_alias("Alias", item.clone());
        bindings.add_alias(
            "second_alias",
            FIRST_NORMAL + 1,
            "value".into(),
            PotentialValue::Resolved(value.clone()),
        );
        bindings.set_default(FIRST_NORMAL + 1, "Item".into());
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
            AcornType::Data(Class::new(FIRST_NORMAL, "Foo".to_string()), vec![]),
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
            AcornType::Data(Class::new(FIRST_NORMAL, "Foo".to_string()), vec![]),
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
        let foo = AcornType::Data(Class::new(FIRST_NORMAL, "Foo".to_string()), vec![]);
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
                AcornType::Data(Class::new(FIRST_NORMAL, "Pair".to_string()), vec![]),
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
        let foo = AcornType::Data(Class::new(FIRST_NORMAL, "Foo".to_string()), vec![]);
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
        let foo = AcornType::Data(Class::new(FIRST_NORMAL, "Foo".to_string()), vec![]);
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
        let mut b = BindingMap::new(3);
        let class = Typeclass {
            module_id: 4,
            name: "Label".into(),
        };
        let member = GlobalName::new(4, LocalName::attribute("Label", "flag"));
        b.import_module("source", 4);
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
                .name_to_expr(&GlobalName::new(5, LocalName::attribute("Label", "flag")))
                .is_err());
        }
    }

    fn reject_without_name_mutation(bindings: &mut BindingMap, add: impl FnOnce(&mut BindingMap)) {
        let types = bindings.typename_to_type.clone();
        let reverse = bindings.type_to_typename.clone();
        let aliases = bindings.canonical_to_alias.clone();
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
                .constant_info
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
        let constant_info = records(bindings);
        let instance_info = bindings.instance_info.clone();
        assert!(catch_unwind(AssertUnwindSafe(|| add(bindings))).is_err());
        assert_eq!(bindings.typename_to_type, types);
        assert_eq!(bindings.type_to_typename, reverse);
        assert_eq!(bindings.canonical_to_alias, aliases);
        assert_eq!(bindings.constant_spellings, spellings);
        assert_eq!(bindings.name_positions, positions);
        assert_eq!(bindings.member_names, members);
        assert_eq!(bindings.unqualified_names, unqualified);
        assert_eq!(bindings.position, position);
        assert_eq!(bindings.name_to_typeclass, class_names);
        assert_eq!(bindings.name_to_module, modules);
        assert_eq!(bindings.module_to_name, module_reverse);
        assert_eq!(bindings.proof_scope, scope);
        assert_eq!(records(bindings), constant_info);
        assert_eq!(bindings.instance_info, instance_info);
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
        bindings.import_module("dependency", FIRST_NORMAL + 1);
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
                    Class::new(FIRST_NORMAL, "Data".into()),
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
        bindings.import_module("dependency", FIRST_NORMAL + 1);
        for name in ["Data", "value", "Class", "dependency"] {
            reject_without_name_mutation(&mut bindings, |b| {
                b.add_type_alias(
                    name,
                    AcornType::Data(Class::new(FIRST_NORMAL + 1, "Foreign".into()), vec![]),
                )
            });
            reject_without_name_mutation(&mut bindings, |b| {
                b.add_typeclass(
                    name,
                    Typeclass {
                        module_id: FIRST_NORMAL + 1,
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
                    FIRST_NORMAL + 1,
                    "external".into(),
                    PotentialValue::Resolved(AcornValue::new_constant(
                        FIRST_NORMAL + 1,
                        "external".into(),
                        vec![],
                        AcornType::Bool,
                    )),
                )
            });
            reject_without_name_mutation(&mut bindings, |b| {
                b.import_module(name, FIRST_NORMAL + 2)
            });
        }
    }
    #[test]
    fn generated_names_skip_modules_types_classes_and_values() {
        let mut bindings = BindingMap::new(FIRST_NORMAL);
        for prefix in ['x', 'k'] {
            bindings.import_module(&format!("{}0", prefix), FIRST_NORMAL + 1);
            bindings.add_type_alias(&format!("{}1", prefix), AcornType::Bool);
            bindings.add_typeclass(
                &format!("{}2", prefix),
                Typeclass {
                    module_id: FIRST_NORMAL,
                    name: format!("{}Class", prefix),
                },
            );
            bindings.add_constant(&format!("{}3", prefix), vec![], AcornType::Bool, None, None);
            let mut next = 0;
            assert_eq!(
                bindings.next_indexed_var(prefix, &mut next),
                format!("{}4", prefix)
            );
            assert_eq!(next, 5);
            assert_eq!(
                bindings.next_indexed_var(prefix, &mut next),
                format!("{}5", prefix)
            );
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
            module_id: FIRST_NORMAL + 1,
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
        assert_eq!(value.name.module_id, FIRST_NORMAL);
        assert_eq!(value.name.local_name, name);
        assert_eq!(value.name.local_name.to_string(), "State.Marked.flag");
        assert_eq!(value.generic_type, AcornType::Bool);
        assert!(bindings.get_constant_value_named(&name).is_none());
    }

    #[test]
    fn declaration_formals_survive_caching_and_are_not_inferred_from_the_signature() {
        let mut bindings = BindingMap::new(FIRST_NORMAL);
        let class = Typeclass {
            module_id: FIRST_NORMAL + 1,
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
            module_id: FIRST_NORMAL + 1,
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
        let mut importer = BindingMap::new(FIRST_NORMAL + 2);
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
            module_id: FIRST_NORMAL + 1,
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
            module_id: FIRST_NORMAL + 1,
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
                module_id: FIRST_NORMAL + 1,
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
        let mut first = BindingMap::new(FIRST_NORMAL + 2);
        first.import_instance_members(&owner(false));
        let mut second = BindingMap::new(FIRST_NORMAL + 2);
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
            module_id: FIRST_NORMAL + 1,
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
            module_id: FIRST_NORMAL + 1,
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
            bindings.constant_info.len() + bindings.instance_info.len()
        );
        for (spelling, name) in &bindings.constant_spellings {
            assert_eq!(&name.to_string(), spelling);
            assert!(bindings.stored_info(name).is_some());
        }
        for name in bindings.constant_info.keys() {
            assert!(!matches!(name, LocalName::Instance(..)));
            assert_eq!(
                bindings.constant_spellings.get(&name.to_string()),
                Some(name)
            );
        }
        for name in bindings.instance_info.keys() {
            assert_eq!(name.class.module_id, bindings.module_id);
            let local = LocalName::instance(&name.typeclass, &name.attribute, &name.class.name);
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
            module_id: FIRST_NORMAL + 1,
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
                module_id: FIRST_NORMAL + 2,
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
            module_id: FIRST_NORMAL + 1,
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
    fn preferred_aliases_distinguish_class_owners_and_rebuild_at_the_selected_position() {
        let mut bindings = BindingMap::new(20);
        let name = |owner| {
            GlobalConstantName::new(
                10,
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
        let left = name(11);
        let right = name(12);
        assert_eq!(left.local_name.to_string(), right.local_name.to_string());
        for (alias, canonical) in [("left", left.clone()), ("right", right.clone())] {
            bindings.add_alias_named(
                &LocalConstantName::unqualified(alias),
                canonical.clone(),
                PotentialValue::constant_named(canonical, AcornType::Bool, vec![]),
            );
        }
        assert_eq!(
            bindings.canonical_to_alias.get(&left).map(String::as_str),
            Some("left")
        );
        assert_eq!(
            bindings.canonical_to_alias.get(&right).map(String::as_str),
            Some("right")
        );
        let position = bindings.name_positions["left"];
        let earlier = bindings.for_codegen_at(position, &ProofScope::default());
        assert_eq!(
            earlier.canonical_to_alias.get(&left).map(String::as_str),
            Some("left")
        );
        assert!(!earlier.canonical_to_alias.contains_key(&right));
        let full = bindings.for_codegen_at(bindings.codegen_position(), &ProofScope::default());
        assert_eq!(full.canonical_to_alias, bindings.canonical_to_alias);
        let opaque =
            GlobalConstantName::new(10, LocalConstantName::unqualified("State.Marked.flag"));
        assert!(!bindings.canonical_to_alias.contains_key(&opaque));
        assert!(bindings
            .get_constant_value_named(&left.local_name)
            .is_none());
    }

    #[test]
    fn type_alias_surrogates_retain_the_first_visible_name() {
        let mut bindings = BindingMap::new(20);
        let ty = AcornType::Data(Class::new(10, "Shape".into()), vec![]);
        bindings.add_type_alias("First", ty.clone());
        let first = bindings.codegen_position();
        bindings.add_type_alias("Later", ty);
        let key = GlobalConstantName::new(10, LocalConstantName::unqualified("Shape"));
        assert_eq!(
            bindings.canonical_to_alias.get(&key).map(String::as_str),
            Some("First")
        );
        let earlier = bindings.for_codegen_at(first, &ProofScope::default());
        assert_eq!(
            earlier.canonical_to_alias.get(&key).map(String::as_str),
            Some("First")
        );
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
            module_id: FIRST_NORMAL + 1,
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
        let values = bindings.instance_info.clone();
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
        assert_eq!(bindings.instance_info, values);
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
        assert!(earlier.instance_info.is_empty());
        assert!(earlier.get_constant_value("State.Marked.flag").is_none());
        let current = bindings.for_codegen_at(bindings.codegen_position(), bindings.proof_scope());
        assert_eq!(current.get_constant_value_named(&member), Some(value));
    }

    #[test]
    fn instance_alias_values_keep_target_identity_and_private_ownership() {
        let class = Typeclass {
            module_id: FIRST_NORMAL + 1,
            name: "Marked".into(),
        };
        let member = LocalName::instance(&class, "flag", "State");
        let target = GlobalName::new(FIRST_NORMAL + 2, LocalName::unqualified("existing"));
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
            module_id: FIRST_NORMAL + 1,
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
        let record = bindings.instance_info.get(&key).unwrap();
        assert!(!bindings.constant_info.contains_key(&member));
        assert_eq!(Some(record), bindings.stored_info(&member));
        assert_eq!(record.value.unresolved_params(), [param]);
        assert_eq!(record.definition, Some(AcornValue::Bool(true)));
        assert_eq!(record.constructor, Some((target_type, 0, 1)));
        assert!(record.canonical && record.theorem && !record.checked_instance_alias);
        assert!(bindings.get_constant_value_named(&member).is_none());
        let retained = bindings.for_codegen_at(bindings.codegen_position(), bindings.proof_scope());
        assert_eq!(retained.instance_info.get(&key), Some(record));
        let earlier = bindings.for_codegen_at(before, bindings.proof_scope());
        assert!(earlier.instance_info.is_empty());
        assert!(!earlier.constant_info.contains_key(&member));

        let alias = LocalName::instance(&class, "other", "State");
        let canonical = GlobalName::new(FIRST_NORMAL + 2, LocalName::unqualified("known"));
        let value = PotentialValue::constant_named(canonical.clone(), AcornType::Bool, vec![]);
        bindings.add_checked_instance_alias(&alias, canonical, value.clone());
        bindings.mark_as_theorem(&alias.to_string());
        let record = bindings
            .instance_info
            .get(&bindings.instance_key(&alias).unwrap())
            .unwrap();
        assert!(!bindings.constant_info.contains_key(&alias));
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
            module_id: FIRST_NORMAL + 1,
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
                module_id: FIRST_NORMAL + 2,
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
        let target = GlobalName::new(FIRST_NORMAL + 2, LocalName::unqualified("known"));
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
            module_id: FIRST_NORMAL + 1,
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
                module_id: FIRST_NORMAL + 2,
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
        let target = GlobalName::new(FIRST_NORMAL + 2, LocalName::unqualified("known"));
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
            module_id: FIRST_NORMAL + 1,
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
        assert!(bindings.constant_info.is_empty());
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
        let mut importer = BindingMap::new(FIRST_NORMAL + 2);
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
            module_id: FIRST_NORMAL + 1,
            name: "Marked".into(),
        };
        let local = LocalName::instance(&class, "flag", "State");
        bindings.add_constant_named(&local, vec![], AcornType::Bool, None, None);
        let foreign = LocalName::instance(
            &Typeclass {
                module_id: FIRST_NORMAL + 2,
                name: class.name.clone(),
            },
            "flag",
            "State",
        );
        let records = bindings.instance_info.clone();
        let position = bindings.codegen_position();
        assert!(
            catch_unwind(AssertUnwindSafe(|| bindings.mark_as_theorem_named(&foreign))).is_err()
        );
        assert_eq!(bindings.instance_info, records);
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
