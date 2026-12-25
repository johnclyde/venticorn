// Modified for Venticorn.
//! Reconstruct source expressions from checked types and values.
use crate::acorn_type::{AcornType, Datatype, PotentialType, Typeclass};
use crate::acorn_value::{AcornValue, ConstantInstance};
use crate::binding_map::{BindingMap, ModuleSpelling};

use crate::expression::{Declaration, Expression};
use crate::names::{GlobalName, LocalName};

use crate::token::TokenType;

/// Track claims across the direct proof and its counterexample branch.
/// Declarations are emitted separately as each new witness receives a name.
#[derive(Default)]
pub(crate) struct EmittedClaims(std::collections::HashSet<String>);
impl EmittedClaims {
    pub(crate) fn append(&mut self, lines: &mut Vec<String>, code: String) {
        if self.0.insert(code.clone()) {
            lines.push(code);
        }
    }
}

/// Render one sequence of ground steps with a shared witness namespace
/// and a shared record of claims already printed on the current proof path.
pub(crate) struct ProofRenderer<'a> {
    generator: CodeGenerator<'a>,
    normalizer: &'a crate::normalizer::Normalizer,
    emitted: EmittedClaims,
}
impl<'a> ProofRenderer<'a> {
    pub(crate) fn new(
        bindings: &'a BindingMap,
        normalizer: &'a crate::normalizer::Normalizer,
    ) -> Self {
        Self {
            generator: CodeGenerator::new(bindings),
            normalizer,
            emitted: EmittedClaims::default(),
        }
    }
    pub(crate) fn witnesses(
        &mut self,
        step: &crate::proof::GroundStep,
        lines: &mut Vec<String>,
    ) -> Result<(), Error> {
        self.generator
            .clause_witnesses(&step.clause, self.normalizer, lines)
    }
    pub(crate) fn append_step(
        &mut self,
        step: &crate::proof::GroundStep,
        positive: bool,
        lines: &mut Vec<String>,
    ) -> Result<(), Error> {
        self.witnesses(step, lines)?;
        let mut value = self.normalizer.denormalize(&step.clause);
        if step.clause.has_synthetic() {
            value = value.replace_constants(0, &|c, depth| {
                let lambda = self
                    .normalizer
                    .closed_lambda(c.global_name().synthetic_id()?)?;
                Some(lambda.clone().insert_stack(0, depth))
            });
        }
        let signed = if positive {
            value
        } else {
            value.pretty_negate()
        };
        signed.try_for_each_conjunct(|term| {
            self.emitted
                .append(lines, self.generator.render_value(&term)?);
            Ok(())
        })
    }
}

/// Render proof terms with the aliases and visibility of one source position.
pub struct CodeGenerator<'a> {
    bindings: &'a BindingMap,
    var_names: Vec<String>,
    next_x: u32,
    next_k: u32,
    next_s: u32,
    witnesses: std::collections::HashMap<crate::atom::AtomId, (String, AcornType)>,
}

impl<'a> CodeGenerator<'a> {
    pub fn new(bindings: &'a BindingMap) -> Self {
        Self {
            bindings,
            var_names: Vec::new(),
            next_x: 0,
            next_k: 0,
            next_s: 0,
            witnesses: std::collections::HashMap::new(),
        }
    }

    /// A declaration can outlive the temporary bindings for its formals. Only
    /// hover is allowed to display those names without a proof-scope lookup.
    pub(crate) fn hover_type(&self, ty: &AcornType) -> Result<String, Error> {
        Ok(self.type_expr(ty, true)?.to_string())
    }

    pub(crate) fn hover_value(&self, value: &AcornValue, spelling: &str) -> Result<String, Error> {
        let value = value.unapply();
        let label = match value {
            AcornValue::Variable(..) => spelling.to_owned(),
            AcornValue::Constant(c) => {
                let receiver = match c.params.as_slice() {
                    [ty] => self
                        .bindings
                        .concrete_member(ty, c.global_name())
                        .or_else(|| {
                            self.bindings
                                .bound_member(ty.as_typeclass_representative()?, c.global_name())
                        })
                        .map(|member| (ty, member)),
                    _ => None,
                };
                match receiver {
                    Some((ty, member)) => format!("{}.{}", self.hover_type(ty)?, member),
                    None => self.name_to_expr(c.global_name())?.to_string(),
                }
            }
            _ => Self::new(self.bindings).value_to_code(value)?,
        };
        Ok(format!("{label}: {}", self.hover_type(&value.get_type())?))
    }

    /// Returns an error if this type can't be encoded. For example, it could be a type that
    /// is not obviously accessible from this scope.
    pub(crate) fn type_to_expr(&self, acorn_type: &AcornType) -> Result<Expression, Error> {
        self.type_expr(acorn_type, false)
    }

    fn type_expr(
        &self,
        acorn_type: &AcornType,
        display_formals: bool,
    ) -> Result<Expression, Error> {
        if display_formals {
            if let AcornType::Variable(param) | AcornType::Arbitrary(param) = acorn_type {
                return Ok(Expression::generate_identifier(&param.name));
            }
        }
        if let Some(name) = self.bindings.typename_for_type(acorn_type) {
            return Ok(Expression::generate_identifier(name));
        }
        if let AcornType::Function(ft) = acorn_type {
            let mut args = vec![];
            for arg_type in &ft.arg_types {
                args.push(self.type_expr(arg_type, display_formals)?);
            }
            let lhs = if args.len() == 1 && !matches!(ft.arg_types[0], AcornType::Function(_)) {
                args.pop().unwrap()
            } else {
                Expression::generate_grouping(args)
            };
            let rhs = self.type_expr(&ft.return_type, display_formals)?;
            return Ok(Expression::Binary(
                Box::new(lhs),
                TokenType::RightArrow.generate(),
                Box::new(rhs),
            ));
        }

        // A generic signature may refer to the fixed version of its formal
        // inside the proof. Never substitute a same-named but different bound.
        if let AcornType::Variable(param) = acorn_type {
            if matches!(self.bindings.get_type_for_name(&param.name), Some(AcornType::Arbitrary(local)) if local == param)
            {
                return Ok(Expression::generate_identifier(&param.name));
            }
        }
        if let AcornType::Data(datatype, actuals) = acorn_type {
            let head = self
                .datatype_to_expr(datatype, actuals.len())
                .ok_or_else(|| Error::unnamed_type(acorn_type))?;
            return self.parametrize_type_expr(head, actuals, display_formals);
        }
        Err(Error::unnamed_type(acorn_type))
    }

    fn module_to_expr(&self, module: ModuleId) -> Option<Expression> {
        match self.bindings.module_spelling(module)? {
            ModuleSpelling::Local(name) => Some(Expression::generate_identifier(name)),
            ModuleSpelling::Library(path) => Some(Expression::library_module(path)),
        }
    }

    fn datatype_to_expr(&self, datatype: &Datatype, arity: usize) -> Option<Expression> {
        if let Some((alias, expected)) = self.bindings.datatype_alias(datatype) {
            if arity != expected {
                return None;
            }
            return Some(Expression::generate_identifier(alias));
        }
        if datatype.module_id == self.bindings.module_id()
            && self.bindings.has_type_name(&datatype.name)
        {
            return Some(Expression::generate_identifier(&datatype.name));
        }
        Some(
            self.module_to_expr(datatype.module_id)?
                .add_dot_str(&datatype.name),
        )
    }

    fn parametrize_type_expr(
        &self,
        head: Expression,
        actuals: &[AcornType],
        display_formals: bool,
    ) -> Result<Expression, Error> {
        if actuals.is_empty() {
            return Ok(head);
        }
        let arguments = actuals
            .iter()
            .map(|t| self.type_expr(t, display_formals))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Expression::Apply(
            Box::new(head),
            Box::new(Expression::generate_type_arguments(arguments)),
        ))
    }

    /// Find an unused generated variable or witness name across every namespace.
    fn next_indexed_var(&mut self, use_x: bool) -> String {
        let (prefix, index) = if use_x {
            ('x', &mut self.next_x)
        } else {
            ('k', &mut self.next_k)
        };
        loop {
            let name = format!("{prefix}{index}");
            *index += 1;
            if !self.bindings.name_in_use(&name) {
                return name;
            }
        }
    }

    /// Choose a fresh name in this proof. Sibling declarations are reserved
    /// together, before formatting the condition that refers to them.
    fn reserve_witness(
        &mut self,
        id: crate::atom::AtomId,
        ty: &AcornType,
    ) -> Result<String, Error> {
        if let Some((name, previous)) = self.witnesses.get(&id) {
            return if previous == ty {
                Ok(name.clone())
            } else {
                Err(Error::synthetic(name))
            };
        }
        loop {
            let name = format!("s{}", self.next_s);
            self.next_s += 1;
            if !self.bindings.name_in_use(&name) && !self.bindings.hidden_at_goal(&name) {
                self.witnesses.insert(id, (name.clone(), ty.clone()));
                return Ok(name);
            }
        }
    }

    fn define_witnesses(
        &mut self,
        ids: &[crate::atom::AtomId],
        normalizer: &crate::normalizer::Normalizer,
        output: &mut Vec<String>,
    ) -> Result<(), Error> {
        if !ids.is_empty() {
            let groups = normalizer
                .find_covering_synthetic_info(ids)
                .map_err(Error::Synthetic)?;
            for group in groups {
                let first = group.ids()[0];
                if group.ids().iter().all(|id| self.witnesses.contains_key(id)) {
                    continue;
                }
                // A definition can reference an earlier group whose
                // witnesses never appear in the requested clause itself.
                let mut dependencies = Vec::new();
                for clause in group.clauses() {
                    for id in clause.find_synthetics() {
                        if !group.ids().contains(&id) && normalizer.closed_lambda(id).is_none() {
                            if id >= first {
                                return Err(Error::Synthetic("forward witness dependency".into()));
                            }
                            dependencies.push(id);
                        }
                    }
                }
                self.define_witnesses(&dependencies, normalizer, output)?;
                let mut declarations = vec![];
                for &id in group.ids() {
                    let ty = normalizer
                        .get_synthetic_type(id)
                        .ok_or_else(|| Error::Synthetic(format!("s{id}")))?;
                    let name = self.reserve_witness(id, ty)?;
                    declarations.push(format!("{name}: {}", self.type_to_expr(ty)?));
                }
                let condition = normalizer
                    .denormalize_synthetics(first)
                    .map_err(Error::Synthetic)?;
                let condition = condition.replace_constants(0, &|c, depth| {
                    let id = c.global_name().synthetic_id()?;
                    // A function declared by this very group must keep its
                    // bound name in the defining clauses. Expanding it here
                    // would erase the evidence for that declaration.
                    if group.ids().contains(&id) {
                        return None;
                    }
                    let lambda = normalizer.closed_lambda(id)?;
                    Some(lambda.clone().insert_stack(0, depth))
                });
                let code = self.render_value(&condition)?;
                let names = match declarations.as_slice() {
                    [only] => only.clone(),
                    _ => format!("({})", declarations.join(", ")),
                };
                output.push(format!("let {names} satisfy {{ {code} }}"));
            }
        }
        Ok(())
    }

    /// An existing assumption can introduce witnesses without needing to
    /// denormalize or print its claim a second time.
    fn clause_witnesses(
        &mut self,
        clause: &crate::clause::Clause,
        normalizer: &crate::normalizer::Normalizer,
        lines: &mut Vec<String>,
    ) -> Result<(), Error> {
        let mut ids = clause.find_synthetics();
        ids.retain(|id| normalizer.closed_lambda(*id).is_none());
        self.define_witnesses(&ids, normalizer, lines)
    }

    /// Always leave a clean binder stack after success or failure. Bound
    /// names belong to one expression, even when a proof reuses the generator.
    fn render_value(&mut self, value: &AcornValue) -> Result<String, Error> {
        self.next_x = 0;
        self.next_k = 0;
        let result = self.value_to_expr(value).map(|expr| expr.to_string());
        self.var_names.clear();
        result
    }

    /// Consume the generator when rendering a single expression.
    pub fn value_to_code(mut self, value: &AcornValue) -> Result<String, Error> {
        self.render_value(value)
    }

    /// Render a canonical name without reconstructing its identity from display text.
    pub(crate) fn name_to_expr(&self, name: &GlobalName) -> Result<Expression, Error> {
        if name.is_internal() {
            return Err(Error::synthetic(&name.to_string()));
        }
        let module = name.declaring_module();
        let spelling = name.to_string();
        if module == self.bindings.module_id() && self.bindings.hidden_at_goal(&spelling) {
            return Err(Error::UnhandledValue(
                "name is declared after the selected goal".into(),
            ));
        }
        if let LocalName::Specialized(ty, member) = &name.local_name {
            return Ok(self.type_to_expr(ty)?.add_dot_str(member));
        }
        if let LocalName::Attribute(receiver, member) = &name.local_name {
            if let Some(class) = self.bindings.get_typeclass_for_name(receiver) {
                if self.bindings.typeclass_extension_owner(class, member) == Some(module) {
                    return Ok(Expression::generate_identifier(receiver).add_dot_str(member));
                }
            }
            if let Some(class) = self
                .bindings
                .get_type_for_typename(receiver)
                .and_then(PotentialType::base_datatype)
            {
                if class.name == *receiver
                    && self.bindings.extension_owner(class, member) == Some(module)
                {
                    return Ok(Expression::generate_identifier(receiver).add_dot_str(member));
                }
            }
        }
        let instance;
        let attribute;
        let bare;
        let parts: &[&str] = match &name.local_name {
            LocalName::Instance(class, member, target) => {
                let registered = if module == self.bindings.module_id() {
                    self.bindings
                        .instance_scope(target, class)
                        .is_some_and(|scope| {
                            self.bindings.get_constant_value(scope).is_none()
                                && spelling == format!("{}.{}", scope, member)
                                && self
                                    .bindings
                                    .get_constant_value_named(&name.local_name)
                                    .is_some()
                        })
                } else {
                    self.bindings
                        .imported_instance_matches(module, &spelling, class)
                };
                if !registered {
                    return Err(Error::UnhandledValue(
                        "unregistered canonical instance namespace".into(),
                    ));
                }
                instance = [target.as_str(), class.name.as_str(), member.as_str()];
                &instance
            }
            LocalName::Unqualified(word) if !word.contains('.') => {
                bare = [word.as_str()];
                &bare
            }
            LocalName::Attribute(owner, member)
                if !owner.contains('.') && !member.contains('.') =>
            {
                attribute = [owner.as_str(), member.as_str()];
                &attribute
            }
            _ => {
                return Err(Error::UnhandledValue(
                    "invalid structured constant name".into(),
                ))
            }
        };
        if let LocalName::Attribute(owner, member) = &name.local_name {
            if !member.is_empty() && member.chars().all(|ch| ch.is_ascii_digit()) {
                let numeral = TokenType::Numeral.new_token(member);
                if self
                    .bindings
                    .default_numerals()
                    .is_some_and(|class| class.module_id == module && &class.name == owner)
                {
                    return Ok(Expression::Singleton(numeral));
                }
                let datatype = Datatype::new(module, owner.clone());
                let numeric_type = if module == self.bindings.module_id() {
                    Expression::generate_identifier(owner)
                } else {
                    self.datatype_to_expr(&datatype, 0)
                        .ok_or_else(|| Error::UnimportedModule(module, spelling.clone()))?
                };
                return Ok(Expression::generate_dot(
                    numeric_type,
                    Expression::Singleton(numeral),
                ));
            }
        }
        if module == self.bindings.module_id() {
            return Ok(Expression::generate_identifier_chain(parts));
        }
        if let Some(alias) = self.bindings.constant_alias(name) {
            if !self.bindings.alias_matches(alias, name) {
                return Err(Error::UnhandledValue(
                    "alias refers to a different canonical constant".into(),
                ));
            }
            return Ok(Expression::generate_identifier(alias));
        }
        match &name.local_name {
            LocalName::Instance(class, member, target) => {
                let data = self
                    .bindings
                    .proof_scope()
                    .implementations
                    .iter()
                    .find_map(|(key, owner)| {
                        (*owner == module && key.class == *class && key.data.name == *target)
                            .then(|| key.data.clone())
                    })
                    .unwrap_or_else(|| Datatype::new(module, target.clone()));
                let data_type = AcornType::Data(data, vec![]);
                if let Some(alias) = self.bindings.typename_for_type(&data_type) {
                    return Ok(Expression::generate_identifier(alias)
                        .add_dot_str(&class.name)
                        .add_dot_str(member));
                }
            }
            LocalName::Attribute(owner, member) => {
                let datatype = Datatype::new(module, owner.clone());
                if let Some((alias, _)) = self.bindings.datatype_alias(&datatype) {
                    return Ok(Expression::generate_identifier(alias).add_dot_str(member));
                }
                let interface = Typeclass {
                    module_id: module,
                    name: owner.clone(),
                };
                if let Some(alias) = self.bindings.get_name_for_typeclass(&interface) {
                    return Ok(Expression::generate_identifier(alias).add_dot_str(member));
                }
                let data_type = AcornType::Data(datatype, vec![]);
                if let Some(alias) = self.bindings.typename_for_type(&data_type) {
                    return Ok(Expression::generate_identifier(alias).add_dot_str(member));
                }
            }
            _ => {}
        }
        let qualifier = self
            .module_to_expr(module)
            .ok_or_else(|| Error::UnimportedModule(module, spelling))?;
        Ok(parts
            .iter()
            .fold(qualifier, |left, part| left.add_dot_str(part)))
    }

    /// If use_x is true we use x-variables; otherwise we use k-variables.
    fn generate_quantifier_expr(
        &mut self,
        token_type: TokenType,
        quants: &[AcornType],
        value: &AcornValue,
        use_x: bool,
    ) -> Result<Expression, Error> {
        let initial_var_names_len = self.var_names.len();
        let mut decls = vec![];
        for arg_type in quants {
            let var_name = self.next_indexed_var(use_x);
            let name_token = TokenType::Identifier.new_token(&var_name);
            self.var_names.push(var_name);
            let type_expr = self.type_to_expr(arg_type)?;
            decls.push(Declaration::Typed(name_token, type_expr));
        }
        let subresult = self.value_to_expr(value)?;
        self.var_names.truncate(initial_var_names_len);
        Ok(Expression::Binder(
            token_type.generate(),
            decls,
            Box::new(subresult),
            TokenType::RightBrace.generate(),
        ))
    }

    /// Keep the supplied argument count with the decision to omit actual types.
    fn constant_to_expr(&self, c: &ConstantInstance, supplied: usize) -> Result<Expression, Error> {
        if let Some(id) = c.global_name().synthetic_id() {
            if let Some((name, ty)) = self.witnesses.get(&id) {
                if c.params.is_empty() && ty == &c.instance_type {
                    return Ok(Expression::generate_identifier(name));
                }
            }
            return Err(Error::synthetic(&format!("s{id}")));
        }
        // An imported signature may support inference even when we lack
        // the full member inventory required to switch to receiver syntax.
        let keep_actual = matches!(c.params.as_slice(), [receiver @ AcornType::Data(data, _) ]
            if c.global_name().attribute_parts().is_some_and(|(_,owner,_)|
                self.bindings.get_typeclass_for_name(owner).is_some_and(|class|
                    self.bindings.bound_member(class, c.global_name()).is_some()))
            && !self.bindings.can_infer_qualified_member(data, c.global_name())
            && self.bindings.concrete_member(receiver, c.global_name()).is_none());
        if supplied > 0
            && !keep_actual
            && !c.params.is_empty()
            && self.bindings.can_infer_type_arguments(c, supplied)
        {
            return self.name_to_expr(c.global_name());
        }
        if let [receiver] = c.params.as_slice() {
            if let Some(member) = self.bindings.concrete_member(receiver, c.global_name()) {
                return Ok(Expression::generate_binary(
                    self.type_to_expr(receiver)?,
                    TokenType::Dot,
                    Expression::generate_identifier(member),
                ));
            }
            if let Some(class) = receiver.as_typeclass_representative() {
                if let Some(member) = self.bindings.bound_member(class, c.global_name()) {
                    return Ok(Expression::generate_binary(
                        self.type_to_expr(receiver)?,
                        TokenType::Dot,
                        Expression::generate_identifier(member),
                    ));
                }
            }
        }
        // Only an application with enough typed arguments can omit these.
        self.parametrize_type_expr(self.name_to_expr(c.global_name())?, &c.params, false)
    }

    /// Convert an AcornValue to an Expression.
    fn value_to_expr(&mut self, value: &AcornValue) -> Result<Expression, Error> {
        match value {
            AcornValue::Variable(i, _) => {
                let name = self.var_names.get(*i as usize).ok_or_else(|| {
                    Error::internal(format!("unbound variable {i} in generated expression"))
                })?;
                Ok(Expression::generate_identifier(name))
            }
            AcornValue::Application(fa) => {
                // Field predicates and bound methods apply the receiver first.
                // Print membership with the element first, retaining argument grouping.
                if let AcornValue::Application(bound) = fa.function.as_ref() {
                    if let ([receiver], [element], AcornValue::Constant(c)) = (
                        bound.args.as_slice(),
                        fa.args.as_slice(),
                        bound.function.as_ref(),
                    ) {
                        if let AcornType::Data(data, actuals) = receiver.get_type() {
                            if c.params == actuals && value.is_bool_type() {
                                let op = match self.bindings.data_member(&data, c.global_name()) {
                                    Some("contains") => Some(TokenType::ElemOf),
                                    Some("not_contains") => Some(TokenType::NotElemOf),
                                    _ => None,
                                };
                                if let Some(op) = op {
                                    let set = self.value_to_expr(receiver)?;
                                    let item = self.value_to_expr(element)?;
                                    return Ok(Expression::generate_binary(item, op, set));
                                }
                            }
                        }
                    }
                }
                let mut args = vec![];
                for arg in &fa.args {
                    args.push(self.value_to_expr(arg)?);
                }

                let receiver = fa.args[0].get_type();
                let member = match fa.function.as_ref() {
                    AcornValue::Constant(c) if c.params.is_empty() => {
                        let data = match &receiver {
                            AcornType::Data(data, _) => Some(data),
                            _ => None,
                        };
                        data.and_then(|datatype| {
                            self.bindings.data_member(datatype, c.global_name())
                        })
                    }
                    AcornValue::Constant(c)
                        if c.params.as_slice() == std::slice::from_ref(&receiver) =>
                    {
                        receiver
                            .as_typeclass_representative()
                            .and_then(|bound| self.bindings.bound_member(bound, c.global_name()))
                            .or_else(|| self.bindings.concrete_member(&receiver, c.global_name()))
                    }
                    _ => None,
                };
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
                    AcornValue::Constant(c) => self.constant_to_expr(c, fa.args.len())?,
                    _ => self.value_to_expr(&fa.function)?,
                };
                let grouped_args = Expression::generate_grouping(args);
                Ok(Expression::Apply(Box::new(f), Box::new(grouped_args)))
            }
            AcornValue::Binary(op, left, right) => {
                let left = self.value_to_expr(left)?;
                let right = self.value_to_expr(right)?;
                Ok(Expression::generate_binary(left, op.token_type(), right))
            }
            AcornValue::Try(x, _) => Ok(Expression::generate_unary(
                TokenType::QuestionMark,
                self.value_to_expr(x)?,
            )),
            AcornValue::Not(x) => {
                let x = self.value_to_expr(x)?;
                Ok(Expression::generate_unary(TokenType::Not, x))
            }
            AcornValue::ForAll(quants, value) => {
                self.generate_quantifier_expr(TokenType::ForAll, quants, value, true)
            }
            AcornValue::Exists(quants, value) => {
                self.generate_quantifier_expr(TokenType::Exists, quants, value, false)
            }
            AcornValue::Lambda(quants, value) => {
                self.generate_quantifier_expr(TokenType::Function, quants, value, true)
            }
            AcornValue::Bool(b) => {
                let token = if *b {
                    TokenType::True.generate()
                } else {
                    TokenType::False.generate()
                };
                Ok(Expression::Singleton(token))
            }
            AcornValue::Constant(c) => self.constant_to_expr(c, 0),
            AcornValue::IfThenElse(condition, if_value, else_value) => {
                let condition = self.value_to_expr(condition)?;
                let if_value = self.value_to_expr(if_value)?;
                let else_value = self.value_to_expr(else_value)?;
                Ok(Expression::IfThenElse(
                    TokenType::If.generate(),
                    Box::new(condition),
                    Box::new(if_value),
                    Some(Box::new(else_value)),
                    TokenType::RightBrace.generate(),
                ))
            }
            AcornValue::Match(..) => Err(Error::UnhandledValue(
                "match expression code generation is not supported yet".to_string(),
            )),
        }
    }
}

use std::fmt;

use crate::module::ModuleId;

#[derive(Debug)]
pub enum Error {
    // Trouble expressing a skolem function created during normalization.
    Synthetic(String),

    // Trouble referencing a module that has not been directly imported.
    UnimportedModule(ModuleId, String),

    // Trouble using a type that we can't find the name for.
    UnnamedType(String),

    // Some sort of value we could handle, but we don't yet, because it's rare.
    UnhandledValue(String),

    // The code contains the explicit goal, which we can't generate code for.
    ExplicitGoal,

    // When you try to generate code but there is no proof
    NoProof,

    // Something went wrong, it's our fault, and we can't figure out what it is
    InternalError(String),
}

impl Error {
    pub fn internal(message: impl Into<String>) -> Self {
        Self::InternalError(message.into())
    }

    pub fn synthetic(s: &str) -> Error {
        Error::Synthetic(s.to_string())
    }

    pub fn unnamed_type(acorn_type: &AcornType) -> Error {
        Error::UnnamedType(format!("{:?}", acorn_type))
    }

    pub fn unhandled_value(s: &str) -> Error {
        Error::UnhandledValue(s.to_string())
    }

    pub fn error_type(&self) -> &'static str {
        match self {
            Error::Synthetic(_) => "Skolem",
            Error::UnimportedModule(..) => "UnimportedModule",
            Error::UnnamedType(_) => "UnnamedType",
            Error::UnhandledValue(_) => "UnhandledValue",
            Error::ExplicitGoal => "ExplicitGoal",
            Error::NoProof => "NoProof",
            Error::InternalError(_) => "InternalError",
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Error::Synthetic(s) => {
                write!(f, "could not find a name for the skolem constant: {}", s)
            }
            Error::UnimportedModule(_, name) => {
                write!(
                    f,
                    "could not generate code using '{}' because it is not imported",
                    name
                )
            }
            Error::UnnamedType(s) => {
                write!(f, "could not figure out a name for the type: {}", s)
            }
            Error::UnhandledValue(s) => {
                write!(f, "codegen for '{}' values is not yet implemented", s)
            }
            Error::ExplicitGoal => {
                write!(f, "could not isolate the goal at the end of the proof")
            }
            Error::NoProof => write!(f, "no proof"),
            Error::InternalError(s) => {
                write!(f, "internal error: {}", s)
            }
        }
    }
}

#[cfg(test)]
mod tests;

#[test]
fn shared_rendering_drops_binders_after_a_nested_error() {
    let bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
    let mut generator = CodeGenerator::new(&bindings);
    let x = AcornValue::Variable(0, AcornType::Bool);
    let invalid = AcornValue::forall(
        vec![AcornType::Bool],
        AcornValue::Variable(1, AcornType::Bool),
    );
    assert!(generator.render_value(&invalid).is_err());
    assert!(generator.render_value(&x).is_err());
    let valid = AcornValue::forall(vec![AcornType::Bool], x);
    let first = generator.render_value(&valid).unwrap();
    assert_eq!(generator.render_value(&valid).unwrap(), first);
}

#[test]
fn witness_names_skip_user_declarations_and_preserve_their_types() {
    let mut env = crate::environment::Environment::new_test();
    env.add("let s0: Bool = axiom");
    let mut generator = CodeGenerator::new(&env.bindings);
    assert_eq!(
        generator.reserve_witness(32, &AcornType::Bool).unwrap(),
        "s1"
    );
    assert_eq!(
        generator.reserve_witness(32, &AcornType::Bool).unwrap(),
        "s1"
    );
    assert_eq!(
        generator.reserve_witness(1, &AcornType::Bool).unwrap(),
        "s2"
    );
    let function = AcornType::functional(vec![AcornType::Bool], AcornType::Bool);
    assert!(generator.reserve_witness(1, &function).is_err());
    let witness = AcornValue::constant_named(GlobalName::synthetic(32), vec![], AcornType::Bool);
    assert_eq!(generator.render_value(&witness).unwrap(), "s1");
    assert!(CodeGenerator::new(&env.bindings)
        .value_to_code(&witness)
        .is_err());
    let forged = AcornValue::constant_named(GlobalName::synthetic(32), vec![], function);
    assert!(generator.render_value(&forged).is_err());
}

#[test]
fn a_witness_condition_preserves_functions_declared_in_its_group() {
    let project = crate::project::Project::new_mock();
    let mut env = crate::environment::Environment::new_test();
    env.add("type T: axiom\nlet f: T -> T = axiom\nlet a: T = axiom\nlet p: (T, T -> T) -> Bool = axiom");
    let mut n = crate::normalizer::Normalizer::new();
    let value = crate::checker::Checker::evaluate_source(
        "exists(x: T) { p(x, f) } and p(a, function(i: T) { f(i) })",
        &project,
        &env.bindings,
    )
    .unwrap();
    n.normalize_value(&value, true).unwrap();
    assert_eq!(n.get_synthetic_info(0).unwrap().ids(), &[0, 1]);
    assert!(n.closed_lambda(1).is_some());
    let mut generator = CodeGenerator::new(&env.bindings);
    let mut lines = Vec::new();
    generator.define_witnesses(&[0], &n, &mut lines).unwrap();
    assert_eq!(lines.len(), 1);
    let declaration = &lines[0];
    assert!(declaration.contains("s1(x0)"), "{declaration}");
    assert!(declaration.contains("p(a, s1)"), "{declaration}");
}
