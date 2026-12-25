// Modified for Venticorn.
//! Evaluate source expressions using one lexical environment and its project.
use crate::acorn_type::{AcornType, Datatype, PotentialType, TypeParam, Typeclass};
use crate::acorn_value::{AcornValue, BinaryOp};
use crate::binding_map::BindingMap;
use crate::binding_map::MemberResolution;
use crate::binding_map::{check_type, PotentialValue, Stack, UnresolvedConstant};
use crate::compilation;
use crate::compilation::ErrorSource;
use crate::expression::Expression;
use crate::expression::{Declaration, TypeParamExpr};
use crate::named_entity::NamedEntity;
use crate::names::LocalName;
use crate::project::Project;
use crate::token::{Token, TokenType};
use crate::token_map::{TokenInfo, TokenMap};
use crate::type_unifier::TypeUnifier;
use std::collections::HashSet;

pub struct Evaluator<'a> {
    bindings: &'a BindingMap,
    project: &'a Project,
    // Evaluators are short-lived. Only an explicitly attached index is mutable.
    token_map: Option<std::cell::RefCell<&'a mut TokenMap<TokenInfo>>>,
}

impl<'ctx> Evaluator<'ctx> {
    pub fn new(bindings: &'ctx BindingMap, project: &'ctx Project) -> Self {
        Self::for_scope(project, bindings, None)
    }

    /// Capture references for one source scope. Ordinary evaluation skips indexing.
    pub fn with_token_map(
        bindings: &'ctx BindingMap,
        project: &'ctx Project,
        token_map: &'ctx mut TokenMap<TokenInfo>,
    ) -> Self {
        Self::for_scope(project, bindings, Some(token_map))
    }

    pub(crate) fn for_scope(
        project: &'ctx Project,
        bindings: &'ctx BindingMap,
        tokens: Option<&'ctx mut TokenMap<TokenInfo>>,
    ) -> Self {
        Self {
            bindings,
            project,
            token_map: tokens.map(std::cell::RefCell::new),
        }
    }

    fn track_token(&self, token: &Token, entity: impl FnOnce() -> NamedEntity) {
        if let Some(map) = &self.token_map {
            map.borrow_mut()
                .record(token, TokenInfo::resolved(token, entity()));
        }
    }

    /// Evaluates an expression that represents a type.
    pub fn evaluate_type(&self, expression: &Expression) -> compilation::Result<AcornType> {
        match self.evaluate_potential_type(expression)? {
            PotentialType::Resolved(t) => Ok(t),
            PotentialType::Unresolved(t) => Err(expression.error(&format!(
                "type {} requires {} type parameters",
                t.datatype.name,
                t.params.len()
            ))),
        }
    }

    pub fn evaluate_potential_type(
        &self,
        expression: &Expression,
    ) -> compilation::Result<PotentialType> {
        match expression {
            Expression::Singleton(token) => {
                if token.token_type == TokenType::Axiom {
                    return Err(token.error("axiomatic types can only be created at the top level"));
                }
                if let Some(acorn_type) = self.bindings.get_type_for_typename(token.text()) {
                    // Annotations bypass value-name resolution. Record the type
                    // constructor before applying any explicit arguments.
                    self.track_token(token, || acorn_type.clone().into());
                    Ok(acorn_type.clone())
                } else if self.bindings.get_typeclass_for_name(token.text()).is_some() {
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
                        arg_types.push(self.evaluate_type(arg_expr)?);
                    }
                    let return_type = self.evaluate_type(right)?;
                    Ok(PotentialType::Resolved(AcornType::functional(
                        arg_types,
                        return_type,
                    )))
                }
                TokenType::Dot => {
                    let entity = self.evaluate_entity(&mut Stack::new(), expression)?;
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
                if opening.token_type.type_argument_end().is_none() {
                    return Err(opening.error("expected type arguments in brackets"));
                }
                let actuals = inner
                    .flatten_comma_separated_list()
                    .into_iter()
                    .map(|arg| self.evaluate_type(arg))
                    .collect::<compilation::Result<Vec<_>>>()?;
                let potential = self.evaluate_potential_type(left)?;
                Ok(PotentialType::Resolved(potential.resolve_in_scope(
                    actuals,
                    expression,
                    self.bindings.proof_scope(),
                )?))
            }
            Expression::Grouping(_, e, _) => self.evaluate_potential_type(e),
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
        expression: &Expression,
        output: &mut Vec<AcornType>,
    ) -> compilation::Result<()> {
        match expression {
            Expression::Grouping(_, e, _) => self.evaluate_type_list(e, output),
            Expression::Binary(left, token, right) if token.token_type == TokenType::Comma => {
                self.evaluate_type_list(left, output)?;
                self.evaluate_type_list(right, output)
            }
            e => {
                output.push(self.evaluate_type(e)?);
                Ok(())
            }
        }
    }

    /// Evaluates a variable declaration in this context.
    /// expect_self is whether we expect this to be a "self" declaration.
    pub fn evaluate_declaration(
        &self,
        declaration: &Declaration,
    ) -> compilation::Result<(String, AcornType)> {
        match declaration {
            Declaration::Typed(name_token, type_expr) => {
                let acorn_type = self.evaluate_type(&type_expr)?;
                return Ok((name_token.to_string(), acorn_type));
            }
            Declaration::SelfToken(name_token) => {
                return Err(name_token.error("cannot use 'self' as an argument here"));
            }
        };
    }

    /// Parses a list of named argument declarations and adds them to the stack.
    /// receiver_type should be provided if these are the arguments of a new member function.
    pub fn bind_args<'a, I>(
        &self,
        stack: &mut Stack,
        declarations: I,
        receiver_type: Option<&AcornType>,
    ) -> compilation::Result<(Vec<String>, Vec<AcornType>)>
    where
        I: IntoIterator<Item = &'a Declaration>,
    {
        let mut names = Vec::new();
        let mut types = Vec::new();
        for (i, declaration) in declarations.into_iter().enumerate() {
            if receiver_type.is_some() && i == 0 {
                match declaration {
                    Declaration::SelfToken(_) => {
                        names.push("self".to_string());
                        types.push(receiver_type.unwrap().clone());
                        continue;
                    }
                    _ => {
                        return Err(declaration
                            .token()
                            .error("first argument of a member function must be 'self'"));
                    }
                }
            }
            let (name, acorn_type) = self.evaluate_declaration(declaration)?;
            self.bindings
                .check_unqualified_name_available(&name, declaration.token())?;
            if stack.get(&name).is_some() {
                return Err(declaration
                    .token()
                    .error(&format!("name '{}' is already bound", name)));
            }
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
        expected_type: &AcornType,
        value: &AcornValue,
        source: &dyn ErrorSource,
    ) -> compilation::Result<(usize, usize)> {
        let Some(name) = value.constant_name() else {
            return Err(source.error("invalid pattern"));
        };
        let owner = self
            .bindings
            .bindings_for_module(name.module_id, self.project)
            .ok_or_else(|| source.error("constructor module is unavailable"))?;
        let info = owner.constructor_info(name, source)?;
        // The caller checks the full specialized result (including all actuals).
        // Coverage needs the canonical family and ordinal, not a second inference pass.
        match (info.family, expected_type) {
            (AcornType::Data(declared, _), AcornType::Data(expected, _))
                if declared == expected =>
            {
                Ok((info.index, info.total))
            }
            _ => Err(source.error(&format!(
                "expected type {}, but got {}",
                expected_type, info.family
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
        expected_type: &AcornType,
        pattern: &Expression,
    ) -> compilation::Result<(AcornValue, Vec<(String, AcornType)>, usize, usize)> {
        let (fn_exp, args) = match pattern {
            Expression::Apply(function, args) if !args.is_type_argument_list() => {
                (function.as_ref(), Some(args.as_ref()))
            }
            _ => (pattern, None),
        };
        // Resolve the constructor once. Specialization below works from this
        // result, so it cannot record the pattern a second time.
        let potential = self.evaluate_potential_value(&mut Stack::new(), fn_exp, None)?;
        let constructor = match (&potential, expected_type) {
            (PotentialValue::Unresolved(decl), AcornType::Data(class, actuals))
                if decl.global_name().is_attribute_of(class) =>
            {
                potential.resolve_constant(fn_exp, actuals.clone(), self.bindings.proof_scope())?
            }
            _ => potential.value(fn_exp)?,
        };
        let (i, total) = self.expect_constructor(expected_type, &constructor, pattern)?;
        let Some(args) = args else {
            let ty = constructor.get_type();
            if ty.is_functional() {
                return Err(pattern.error("constructor requires arguments"));
            }
            ty.check_eq(Some(expected_type), pattern)?;
            return Ok((constructor, vec![], i, total));
        };
        let AcornType::Function(signature) = constructor.get_type() else {
            return Err(fn_exp.error("expected a function"));
        };
        if signature.return_type.as_ref() != expected_type {
            return Err(pattern.error(&format!(
                "the pattern has type {} but we are matching type {}",
                signature.return_type, expected_type
            )));
        }
        let arg_types = signature.arg_types;
        let name_exps = args.flatten_list(false)?;
        if name_exps.len() != arg_types.len() {
            return Err(args.error(&format!(
                "expected {} arguments but got {}",
                arg_types.len(),
                name_exps.len()
            )));
        }
        let mut args = Vec::with_capacity(arg_types.len());
        for (name_exp, arg_type) in name_exps.into_iter().zip(arg_types) {
            let name = match name_exp {
                Expression::Singleton(token) if token.token_type == TokenType::Identifier => {
                    token.text().to_string()
                }
                _ => return Err(name_exp.error("expected a simple name in pattern")),
            };
            self.bindings
                .check_unqualified_name_available(&name, name_exp)?;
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
    fn evaluate_number_with_datatype(
        &self,
        token: &Token,
        datatype: &Datatype,
        s: &str,
    ) -> compilation::Result<AcornValue> {
        if let Some(potential) = self.direct_datatype_attribute(datatype, s) {
            return match potential {
                PotentialValue::Resolved(value) => Ok(value),
                PotentialValue::Unresolved(_) => Err(token.error(&format!(
                    "number {}.{} has unresolved type",
                    datatype.name, s
                ))),
            };
        }

        if s.len() == 1 {
            return Err(token.error(&format!("digit {}.{} is not defined", datatype.name, s)));
        }

        let last_str = &s[s.len() - 1..];
        let last_num = self.evaluate_number_with_datatype(token, datatype, last_str)?;
        let initial_str = &s[..s.len() - 1];
        let initial_num = self.evaluate_number_with_datatype(token, datatype, initial_str)?;
        let read_fn = match self.direct_datatype_attribute(datatype, "read") {
            Some(PotentialValue::Resolved(value)) => value,
            Some(PotentialValue::Unresolved(_)) => {
                return Err(token.error(&format!(
                    "read function {}.read requires type arguments",
                    datatype.name
                )))
            }
            None => {
                return Err(token.error(&format!(
                    "{}.read must be defined to read numeric literals",
                    datatype.name
                )))
            }
        };
        let value = AcornValue::apply(read_fn, vec![initial_num, last_num]);
        Ok(value)
    }

    fn evaluate_typeclass_attribute(
        &self,
        source: &dyn ErrorSource,
        class: &Typeclass,
        member: &str,
    ) -> compilation::Result<Option<PotentialValue>> {
        Ok(self
            .bindings
            .resolve_typeclass_attribute(self.project, source, class, member)?
            .map(|(_, value)| value.clone()))
    }

    /// Only native and extension declarations count for numeric syntax and
    /// for the evidence used to satisfy an instance requirement.
    fn direct_datatype_attribute(
        &self,
        datatype: &Datatype,
        member: &str,
    ) -> Option<PotentialValue> {
        self.bindings
            .direct_datatype_attribute(self.project, datatype, member)
            .cloned()
    }

    fn specialize_member(
        &self,
        source: &dyn ErrorSource,
        value: PotentialValue,
        receiver: AcornType,
    ) -> compilation::Result<AcornValue> {
        match value {
            PotentialValue::Resolved(value) => Ok(value),
            PotentialValue::Unresolved(decl) => {
                decl.resolve(source, vec![receiver], self.bindings.proof_scope())
            }
        }
    }

    fn evaluate_datatype_attribute(
        &self,
        source: &dyn ErrorSource,
        datatype: &Datatype,
        member: &str,
    ) -> compilation::Result<Option<PotentialValue>> {
        match self
            .bindings
            .resolve_datatype_attribute(self.project, source, datatype, member)?
        {
            Some(MemberResolution::Inherited(value)) => self
                .specialize_member(
                    source,
                    value.clone(),
                    AcornType::Data(datatype.clone(), vec![]),
                )
                .map(PotentialValue::Resolved)
                .map(Some),
            Some(MemberResolution::Direct(value)) => Ok(Some(value.clone())),
            None => Ok(None),
        }
    }

    /// Evaluates an expression that is supposed to describe a value, with an empty stack.
    pub fn evaluate_value(
        &self,
        expression: &Expression,
        expected_type: Option<&AcornType>,
    ) -> compilation::Result<AcornValue> {
        let value = self.evaluate_value_with_stack(&mut Stack::new(), expression, expected_type)?;
        value.check_type(expected_type, expression)?;
        value
            .validate()
            .map_err(|message| expression.error(&message))?;
        Ok(value)
    }

    /// Resolve an instance attribute using the canonical data or class identity.
    pub(crate) fn evaluate_instance_attribute(
        &self,
        source: &dyn ErrorSource,
        instance: AcornValue,
        name: &str,
    ) -> compilation::Result<AcornValue> {
        let function = self.instance_member(source, &instance, name)?;
        self.bindings
            .apply_potential(source, function, vec![instance], None)
    }

    fn instance_member(
        &self,
        source: &dyn ErrorSource,
        instance: &AcornValue,
        name: &str,
    ) -> compilation::Result<PotentialValue> {
        let base_type = instance.get_type();
        if let Some(exact) = self.bindings.exact_member(self.project, &base_type, name) {
            return Ok(exact.clone());
        }
        let (module, owner, function) = match &base_type {
            AcornType::Data(class, _) => (
                class.module_id,
                &class.name,
                self.evaluate_datatype_attribute(source, class, name)?,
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
                    self.evaluate_typeclass_attribute(source, class, name)?,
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
            if self
                .bindings
                .bindings_for_module(module, self.project)
                .is_none()
            {
                source.error("could not load bindings for attribute module")
            } else {
                source.error(&format!("unknown attribute '{}.{}'", owner, name))
            }
        })?;
        if let AcornType::Variable(param) | AcornType::Arbitrary(param) = &base_type {
            if !matches!(function.get_type(), AcornType::Function(_)) {
                return Err(source.error(&format!(
                    "'.{name}' is a type-level attribute. Use '{}.{name}' to access it",
                    param.name
                )));
            }
        }
        Ok(function)
    }

    fn bind_member(
        &self,
        source: &dyn ErrorSource,
        instance: AcornValue,
        name: &str,
    ) -> compilation::Result<PotentialValue> {
        match self.instance_member(source, &instance, name)? {
            PotentialValue::Unresolved(method) => TypeUnifier::new(self.bindings.proof_scope())
                .bind_receiver(method, instance, source),
            PotentialValue::Resolved(function) => function
                .check_apply(vec![instance], None, source)
                .map(PotentialValue::Resolved),
        }
    }

    /// Evaluates a single name, which may be namespaced to another named entity.
    /// In this situation, we don't know what sort of thing we expect the name to represent.
    /// We have the entity described by a chain of names, and we're adding one more name to the chain.
    pub(crate) fn evaluate_name(
        &self,
        name_token: &Token,
        stack: &Stack,
        namespace: Option<NamedEntity>,
    ) -> compilation::Result<NamedEntity> {
        let entity = self.resolve_name(name_token, stack, namespace)?;
        self.track_token(name_token, || entity.clone());
        Ok(entity)
    }

    fn resolve_name(
        &self,
        name_token: &Token,
        stack: &Stack,
        namespace: Option<NamedEntity>,
    ) -> compilation::Result<NamedEntity> {
        let name = name_token.text();
        match namespace {
            Some(NamedEntity::Unresolved(_)) => {
                Err(name_token.error("cannot access members of unresolved types"))
            }
            Some(NamedEntity::Value(instance)) => self
                .bind_member(name_token, instance, name)
                .map(NamedEntity::new),
            Some(NamedEntity::Type(t)) => {
                if let AcornType::Variable(param) | AcornType::Arbitrary(param) = &t {
                    if let Some(class) = &param.typeclass {
                        let member = self
                            .evaluate_typeclass_attribute(name_token, class, name)?
                            .ok_or_else(|| {
                                name_token.error(&format!(
                                    "{} has no attribute named '{}'",
                                    class.name, name
                                ))
                            })?;
                        return self
                            .specialize_member(name_token, member, t)
                            .map(NamedEntity::Value);
                    }
                }
                if let AcornType::Data(datatype, actuals) = t {
                    if name_token.token_type == TokenType::Numeral {
                        if !actuals.is_empty() {
                            return Err(
                                name_token.error("numeric literals cannot have type parameters")
                            );
                        }
                        let value = self.evaluate_number_with_datatype(
                            name_token,
                            &datatype,
                            name_token.text(),
                        )?;
                        return Ok(NamedEntity::Value(value));
                    }
                    if !actuals.is_empty() {
                        let ty = AcornType::Data(datatype.clone(), actuals.clone());
                        if let Some(value) = self.bindings.exact_member(self.project, &ty, name) {
                            return Ok(match value.clone() {
                                PotentialValue::Resolved(v) => NamedEntity::Value(v),
                                PotentialValue::Unresolved(u) => NamedEntity::Unresolved(u),
                            });
                        }
                    }
                    let attribute =
                        self.evaluate_datatype_attribute(name_token, &datatype, name)?;
                    let mut scopes = self
                        .bindings
                        .proof_scope()
                        .implementations
                        .iter()
                        .filter(|(key, _)| key.data == datatype && key.class.name == name);
                    if let Some((key, owner)) = scopes.next() {
                        if scopes.next().is_some() {
                            return Err(name_token.error("ambiguous instance namespace"));
                        }
                        let scope = self
                            .bindings
                            .bindings_for_module(*owner, self.project)
                            .and_then(|bindings| {
                                bindings.instance_scope(&datatype.name, &key.class)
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
                                let key = self.bindings.datatype_member_name(&datatype, name);
                                let alias = self
                                    .bindings
                                    .bindings_for_module(key.module_id, self.project)
                                    .is_some_and(|b| b.is_alias(&key.local_name));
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
                                    self.bindings.proof_scope(),
                                )?))
                            }
                        }
                        None => Err(name_token
                            .error(&format!("{} has no member named '{}'", datatype.name, name))),
                    }
                } else {
                    Err(name_token.error("expected a data type"))
                }
            }
            Some(NamedEntity::UnresolvedType(t)) => self
                .direct_datatype_attribute(&t.datatype, name)
                .map(NamedEntity::new)
                .ok_or_else(|| {
                    name_token.error(&format!(
                        "{} has no member named '{}'",
                        t.datatype.name, name
                    ))
                }),
            Some(NamedEntity::Typeclass(class)) => self
                .evaluate_typeclass_attribute(name_token, &class, name)?
                .map(NamedEntity::new)
                .ok_or_else(|| {
                    name_token.error(&format!("{} has no attribute named '{}'", class.name, name))
                }),
            Some(NamedEntity::Instance(module, scope)) => self
                .bindings
                .bindings_for_module(module, self.project)
                .and_then(|bindings| {
                    let (target, class) = bindings.instance_for_scope(&scope)?;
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
                if let Some(bindings) = self.project.get_bindings(module) {
                    // The spelling belongs to the importing file. Only its evaluator records it.
                    Evaluator::new(bindings, self.project).resolve_name(
                        name_token,
                        &Stack::new(),
                        None,
                    )
                } else {
                    Err(name_token.error("could not load bindings for module"))
                }
            }
            None => {
                match name_token.token_type {
                    TokenType::Lib => Err(name_token.error("use lib(module) followed by a member")),
                    TokenType::Identifier => {
                        if let Some(module) = self.bindings.module_named(name) {
                            Ok(NamedEntity::Module(*module))
                        } else if let Some(ty) = self.bindings.get_potential_type_for_name(name) {
                            Ok(ty.clone().into())
                        } else if let Some(class) = self.bindings.get_typeclass_for_name(name) {
                            Ok(NamedEntity::Typeclass(class.clone()))
                        } else if let Some((i, t)) = stack.get(name) {
                            // This is a stack variable
                            Ok(NamedEntity::Value(AcornValue::Variable(*i, t.clone())))
                        } else {
                            Ok(NamedEntity::new(
                                self.bindings.checked_identifier(name, name_token)?,
                            ))
                        }
                    }
                    TokenType::Numeral => {
                        let datatype = self.bindings.default_numerals().ok_or_else(|| {
                            name_token.error("you must set a default type for numeric literals")
                        })?;
                        let value = self.evaluate_number_with_datatype(
                            name_token,
                            datatype,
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
        left: &Expression,
        right: &Expression,
    ) -> compilation::Result<NamedEntity> {
        let right_token = match right {
            Expression::Singleton(token) => token,
            _ => return Err(right.error("expected an identifier after a dot")),
        };
        // A selective import does not reserve its basename. Allow old
        // qualified spellings only when ordinary name resolution cannot
        // bind the qualifier, and only on the left of a dot.
        if let Expression::Singleton(token) = left {
            let name = token.text();
            if token.token_type == TokenType::Identifier
                && stack.get(name).is_none()
                && !self.bindings.name_in_use(name)
            {
                if let Some(id) = self.bindings.legacy_qualifier(name) {
                    self.track_token(token, || NamedEntity::Module(id));
                    return self.evaluate_name(right_token, stack, Some(NamedEntity::Module(id)));
                }
            }
        }
        let left_entity = self.evaluate_entity(stack, left)?;
        self.evaluate_name(right_token, stack, Some(left_entity))
    }

    /// Evaluates an expression that could represent any sort of named entity.
    /// It could be a type, a value, or a module.
    fn evaluate_entity(
        &self,
        stack: &mut Stack,
        expression: &Expression,
    ) -> compilation::Result<NamedEntity> {
        // Handle a plain old name
        if let Expression::Singleton(token) = expression {
            return self.evaluate_name(token, stack, None);
        }

        if let Expression::Binary(left, token, right) = expression {
            if token.token_type == TokenType::Dot {
                return self.evaluate_dot_expression(stack, left, right);
            }
        }

        // Resolve the head by its binding, rather than guessing from capitalization.
        // A type application can be the namespace of a subsequent member lookup.
        if let Expression::Apply(head, arguments) = expression {
            if let Expression::Grouping(opening, inner, _) = arguments.as_ref() {
                if matches!(head.as_ref(), Expression::Singleton(token) if token.token_type==TokenType::Lib)
                {
                    if opening.token_type != TokenType::LeftParen {
                        return Err(arguments.error("expected lib(module)"));
                    }
                    let mut parts = Vec::new();
                    let mut path = inner.as_ref();
                    while let Expression::Binary(left, dot, right) = path {
                        if dot.token_type != TokenType::Dot {
                            return Err(path.error("expected a dotted module path"));
                        }
                        parts.push(right.as_ref());
                        path = left.as_ref();
                    }
                    parts.push(path);
                    let mut full = String::new();
                    for segment in parts.into_iter().rev() {
                        let Expression::Singleton(token) = segment else {
                            return Err(segment.error("expected a module name"));
                        };
                        if token.token_type != TokenType::Identifier {
                            return Err(token.error("expected a module name"));
                        }
                        if !full.is_empty() {
                            full.push('.');
                        }
                        full.push_str(token.text());
                    }
                    let name = inner.last_token();
                    let id = self
                        .project
                        .library_module(&full, self.bindings.proof_scope())
                        .ok_or_else(|| inner.error("module is outside the current import scope"))?;
                    self.track_token(name, || NamedEntity::Module(id));
                    return Ok(NamedEntity::Module(id));
                }
                if opening.token_type.type_argument_end().is_some() {
                    let potential = match self.evaluate_entity(stack, head)? {
                        NamedEntity::Type(t) => Some(PotentialType::Resolved(t)),
                        NamedEntity::UnresolvedType(t) => Some(PotentialType::Unresolved(t)),
                        _ => None,
                    };
                    if let Some(potential) = potential {
                        let actuals = inner
                            .flatten_comma_separated_list()
                            .into_iter()
                            .map(|arg| self.evaluate_type(arg))
                            .collect::<compilation::Result<Vec<_>>>()?;
                        return Ok(NamedEntity::Type(potential.resolve_in_scope(
                            actuals,
                            expression,
                            self.bindings.proof_scope(),
                        )?));
                    }
                }
            }
        }

        // All remaining expressions must be values.
        let value = self.evaluate_value_with_stack(stack, expression, None)?;
        Ok(NamedEntity::Value(value))
    }

    /// Evaluates an infix operator.
    /// name is the special alphanumeric name that corresponds to the operator, like "+" expands to "add".
    fn evaluate_infix(
        &self,
        stack: &mut Stack,
        expression: &Expression,
        left: &Expression,
        token: &Token,
        right: &Expression,
        name: &str,
        expected_type: Option<&AcornType>,
    ) -> compilation::Result<AcornValue> {
        let left_value = self.evaluate_value_with_stack(stack, left, None)?;
        let right_value = self.evaluate_value_with_stack(stack, right, None)?;

        // Membership places the receiver on the right. Evaluate each operand once.
        let (left_value, right_value, right) = match token.token_type {
            TokenType::ElemOf | TokenType::NotElemOf => (right_value, left_value, left),
            _ => (left_value, right_value, right),
        };
        // The right operand can determine a method parameter absent from the receiver.
        let partial = match self.bind_member(expression, left_value, name)? {
            PotentialValue::Resolved(value) => value,
            PotentialValue::Unresolved(method) => {
                if !matches!(&method.generic_type, AcornType::Function(f) if f.arg_types.len() == 2)
                {
                    return Err(expression
                        .error(&format!("expected a binary function for '{}' method", name)));
                }
                return TypeUnifier::new(self.bindings.proof_scope()).resolve_with_inference(
                    method,
                    vec![right_value],
                    &[right],
                    expected_type,
                    expression,
                );
            }
        };
        if token.token_type.set_method().is_some() {
            // A structure field may itself be a predicate, as in set.contains(x).
            return partial.check_apply(vec![right_value], expected_type, expression);
        }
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

    fn infer_and_apply(
        &self,
        stack: &mut Stack,
        unresolved: UnresolvedConstant,
        arg_exprs: Vec<&Expression>,
        expected_type: Option<&AcornType>,
        source: &dyn ErrorSource,
    ) -> compilation::Result<AcornValue> {
        let AcornType::Function(ft) = &unresolved.remaining_type() else {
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
            .map(|expr| self.evaluate_value_with_stack(stack, expr, None))
            .collect::<compilation::Result<Vec<_>>>()?;
        TypeUnifier::new(self.bindings.proof_scope()).resolve_with_inference(
            unresolved,
            args,
            &arg_exprs,
            expected_type,
            source,
        )
    }

    /// Evaluate a completed value; unresolved declarations cannot enter nested proof expressions.
    pub fn evaluate_value_with_stack(
        &self,
        stack: &mut Stack,
        expression: &Expression,
        expected_type: Option<&AcornType>,
    ) -> compilation::Result<AcornValue> {
        let potential = self.evaluate_potential_value(stack, expression, expected_type)?;
        let value = TypeUnifier::new(self.bindings.proof_scope())
            .maybe_resolve_value(potential, expected_type, expression)?
            .value(expression)?;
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
    ) -> compilation::Result<PotentialValue> {
        let value = match expression {
            Expression::Singleton(token) => match token.token_type {
                TokenType::Lib => Err(token.error("use lib(module) followed by a member")),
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
                    let entity = self.evaluate_name(token, stack, None)?;
                    return entity.expect_potential_value(expected_type, expression);
                }
                token_type => Err(token.error(&format!(
                    "identifier expression has token type {:?}",
                    token_type
                ))),
            },
            Expression::Unary(token, expr) => match token.token_type {
                TokenType::QuestionMark => {
                    let inner = self.evaluate_value_with_stack(stack, expr, None)?;
                    let ty = inner.get_type();
                    let AcornType::Data(data, params) = &ty else {
                        return Err(token
                            .error("postfix ? expects a datatype with a unary some constructor"));
                    };
                    let some = self
                        .direct_datatype_attribute(data, "some")
                        .ok_or_else(|| token.error("missing some constructor"))?
                        .resolve_constant(token, params.clone(), self.bindings.proof_scope())?;
                    self.expect_constructor(&ty, &some, token)?;
                    let AcornType::Function(signature) = some.get_type() else {
                        return Err(token.error("some must take one argument"));
                    };
                    if signature.arg_types.len() != 1 || *signature.return_type != ty {
                        return Err(
                            token.error("expected a unary some constructor for the operand type")
                        );
                    }
                    let payload = &signature.arg_types[0];
                    payload.check_eq(expected_type, token)?;
                    Ok(AcornValue::Try(Box::new(inner), payload.clone()))
                }
                TokenType::Not => {
                    AcornType::Bool.check_eq(expected_type, expression)?;
                    let value =
                        self.evaluate_value_with_stack(stack, expr, Some(&AcornType::Bool))?;
                    Ok(AcornValue::Not(Box::new(value)))
                }

                operator => {
                    let name = operator.to_prefix_magic_method_name().ok_or_else(|| {
                        token.error("unexpected unary operator in value expression")
                    })?;
                    let operand = self.evaluate_value_with_stack(stack, expr, None)?;
                    let value = self.evaluate_instance_attribute(token, operand, name)?;
                    value.check_type(expected_type, token)?;
                    Ok(value)
                }
            },
            Expression::Binary(left, token, right) => match token.token_type {
                // Older libraries use arrows in propositions. Accept both spellings
                // on input while reserving arrows for types in generated code.
                TokenType::RightArrow | TokenType::Implies => {
                    AcornType::Bool.check_eq(expected_type, expression)?;
                    let left_value =
                        self.evaluate_value_with_stack(stack, left, Some(&AcornType::Bool))?;
                    let right_value =
                        self.evaluate_value_with_stack(stack, right, Some(&AcornType::Bool))?;

                    Ok(AcornValue::Binary(
                        BinaryOp::Implies,
                        Box::new(left_value),
                        Box::new(right_value),
                    ))
                }
                TokenType::Iff | TokenType::LeftRightArrow => {
                    AcornType::Bool.check_eq(expected_type, expression)?;
                    let lhs =
                        self.evaluate_value_with_stack(stack, left, Some(&AcornType::Bool))?;
                    let rhs =
                        self.evaluate_value_with_stack(stack, right, Some(&AcornType::Bool))?;
                    Ok(AcornValue::Binary(
                        BinaryOp::Equals,
                        Box::new(lhs),
                        Box::new(rhs),
                    ))
                }
                TokenType::Equals => {
                    AcornType::Bool.check_eq(expected_type, expression)?;
                    let left_value = self.evaluate_value_with_stack(stack, left, None)?;
                    let right_value =
                        self.evaluate_value_with_stack(stack, right, Some(&left_value.get_type()))?;
                    Ok(AcornValue::Binary(
                        BinaryOp::Equals,
                        Box::new(left_value),
                        Box::new(right_value),
                    ))
                }
                TokenType::NotEquals => {
                    AcornType::Bool.check_eq(expected_type, expression)?;
                    let left_value = self.evaluate_value_with_stack(stack, left, None)?;
                    let right_value =
                        self.evaluate_value_with_stack(stack, right, Some(&left_value.get_type()))?;
                    Ok(AcornValue::Binary(
                        BinaryOp::NotEquals,
                        Box::new(left_value),
                        Box::new(right_value),
                    ))
                }
                TokenType::And => {
                    AcornType::Bool.check_eq(expected_type, expression)?;
                    let left_value =
                        self.evaluate_value_with_stack(stack, left, Some(&AcornType::Bool))?;
                    let right_value =
                        self.evaluate_value_with_stack(stack, right, Some(&AcornType::Bool))?;
                    Ok(AcornValue::Binary(
                        BinaryOp::And,
                        Box::new(left_value),
                        Box::new(right_value),
                    ))
                }
                TokenType::Or => {
                    AcornType::Bool.check_eq(expected_type, expression)?;
                    let left_value =
                        self.evaluate_value_with_stack(stack, left, Some(&AcornType::Bool))?;
                    let right_value =
                        self.evaluate_value_with_stack(stack, right, Some(&AcornType::Bool))?;
                    Ok(AcornValue::Binary(
                        BinaryOp::Or,
                        Box::new(left_value),
                        Box::new(right_value),
                    ))
                }
                TokenType::Dot => {
                    let entity = self.evaluate_dot_expression(stack, left, right)?;
                    return entity.expect_potential_value(expected_type, expression);
                }
                token_type => match token_type.to_infix_magic_method_name() {
                    Some(name) => self.evaluate_infix(
                        stack,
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
                let function = self.evaluate_potential_value(stack, function_expr, None)?;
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
                                .map(|argument| self.evaluate_type(argument))
                                .collect::<compilation::Result<Vec<_>>>()?;
                            let instance = unresolved.resolve(
                                args_expr.as_ref(),
                                actual_arguments,
                                self.bindings.proof_scope(),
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
                    let arg = self.evaluate_value_with_stack(stack, arg_expr, Some(arg_type))?;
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
                return self.evaluate_potential_value(stack, e, expected_type);
            }
            Expression::Binder(token, args, body, _) => {
                if args.len() < 1 {
                    return Err(token.error("binders must have at least one argument"));
                }
                let (arg_names, arg_types) = self.bind_args(stack, args, None)?;
                let body_type = match token.token_type {
                    TokenType::ForAll => Some(&AcornType::Bool),
                    TokenType::Exists => Some(&AcornType::Bool),
                    _ => None,
                };
                let ret_val = match self.evaluate_value_with_stack(stack, body, body_type) {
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
                let cond =
                    self.evaluate_value_with_stack(stack, cond_exp, Some(&AcornType::Bool))?;
                let Some(else_exp) = else_exp else {
                    AcornType::Bool.check_eq(expected_type, expression)?;
                    let consequence =
                        self.evaluate_value_with_stack(stack, if_exp, Some(&AcornType::Bool))?;
                    return Ok(PotentialValue::Resolved(AcornValue::implies(
                        cond,
                        consequence,
                    )));
                };
                let if_value = self.evaluate_value_with_stack(stack, if_exp, expected_type)?;
                let else_value =
                    self.evaluate_value_with_stack(stack, else_exp, Some(&if_value.get_type()))?;
                Ok(AcornValue::IfThenElse(
                    Box::new(cond),
                    Box::new(if_value),
                    Box::new(else_value),
                ))
            }
            Expression::Match(_, scrutinee_exp, case_exps, _) => {
                let scrutinee = self.evaluate_value_with_stack(stack, scrutinee_exp, None)?;
                let scrutinee_type = scrutinee.get_type();
                let mut cases = vec![];
                let mut result_type = expected_type.cloned();
                let mut indices = vec![];
                let mut all_cases = false;
                for (pattern_exp, result_exp) in case_exps {
                    let (constructor, args, i, total) =
                        self.evaluate_pattern(&scrutinee_type, pattern_exp)?;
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
                    let result =
                        self.evaluate_value_with_stack(stack, result_exp, result_type.as_ref());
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
        expression: &Expression,
    ) -> compilation::Result<Typeclass> {
        match self.evaluate_entity(&mut Stack::new(), expression)? {
            NamedEntity::Typeclass(class) => Ok(class),
            _ => Err(expression.error("expected a typeclass")),
        }
    }

    /// Validate a complete parameter list before introducing any temporary bindings.
    /// Bounds retain the canonical typeclass identity and declaration order.
    pub fn evaluate_type_params(
        &self,
        expressions: &[TypeParamExpr],
    ) -> compilation::Result<Vec<TypeParam>> {
        let mut seen = HashSet::with_capacity(expressions.len());
        let mut params = Vec::with_capacity(expressions.len());
        for expression in expressions {
            let name = expression.name.text();
            self.bindings
                .check_typename_available(name, &expression.name)?;
            if !seen.insert(name) {
                return Err(expression.name.error("duplicate type parameter"));
            }
            let typeclass = expression
                .typeclass
                .as_ref()
                .map(|bound| self.evaluate_typeclass(bound))
                .transpose()?;
            params.push(TypeParam {
                name: name.to_string(),
                typeclass,
            });
        }
        Ok(params)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tower_lsp::lsp_types::Position;

    #[test]
    fn track_successful_lookups_but_not_missing_names() {
        let bindings = BindingMap::new(crate::module::ModuleId(1));
        let project = Project::new_mock();
        let mut tokens = TokenMap::default();
        let mut stack = Stack::new();
        stack.insert("local".into(), AcornType::Bool);
        let evaluator = Evaluator::with_token_map(&bindings, &project, &mut tokens);
        let expr = Expression::expect_value("local and missing");
        assert!(evaluator
            .evaluate_value_with_stack(&mut stack, &expr, None)
            .is_err());
        assert_eq!(tokens.get(Position::new(0, 1)).unwrap().1.text, "local");
        assert!(tokens.get(Position::new(0, 10)).is_none());
    }
}
