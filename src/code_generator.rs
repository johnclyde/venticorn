//! Reconstruct source expressions from checked types and values.
use super::BindingMap;
use crate::acorn_type::{AcornType, Class, PotentialType};
use crate::acorn_value::{AcornValue, ConstantInstance};
use crate::code_gen_error::CodeGenError;
use crate::expression::{Declaration, Expression};
use crate::names::{GlobalName, LocalName};
use crate::potential_value::PotentialValue;
use crate::token::TokenType;

/// Render proof terms with the aliases and visibility of one source position.
pub struct CodeGenerator<'a> {
    bindings: &'a BindingMap,
}

impl<'a> CodeGenerator<'a> {
    pub fn new(bindings: &'a BindingMap) -> Self {
        Self { bindings }
    }

    /// Returns an error if this type can't be encoded. For example, it could be a type that
    /// is not obviously accessible from this scope.
    pub(super) fn type_to_expr(&self, acorn_type: &AcornType) -> Result<Expression, CodeGenError> {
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

        if let Some(name) = self.bindings.type_to_typename.get(acorn_type) {
            return Ok(Expression::generate_identifier(name));
        }
        // A generic signature may refer to the fixed version of its formal
        // inside the proof. Never substitute a same-named but different bound.
        if let AcornType::Variable(param) = acorn_type {
            if matches!(self.bindings.get_type_for_name(&param.name), Some(AcornType::Arbitrary(local)) if local == param)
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
            if let Some(alias) = self.bindings.generic_type_aliases.get(&family) {
                return self.parametrize_type_expr(Expression::generate_identifier(alias), actuals);
            }
            let head =
                if *module == self.bindings.module_id && self.bindings.has_type_name(type_name) {
                    Some(Expression::generate_identifier(type_name))
                } else {
                    self.bindings.module_to_name.get(module).map(|module_name| {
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
            if !self.bindings.name_in_use(&name) {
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
    pub(super) fn name_to_expr(&self, name: &GlobalName) -> Result<Expression, CodeGenError> {
        let module = name.module_id;
        let spelling = name.local_name.to_string();
        if module == crate::module::SKOLEM {
            return Err(CodeGenError::skolem(&spelling));
        }
        if module == self.bindings.module_id
            && self.bindings.hidden_codegen_names.contains(&spelling)
        {
            return Err(CodeGenError::UnhandledValue(
                "name is declared after the selected goal".into(),
            ));
        }
        if let LocalName::Attribute(receiver, member) = &name.local_name {
            if let Some(class) = self
                .bindings
                .get_type_for_typename(receiver)
                .and_then(PotentialType::base_class)
            {
                if class.name == *receiver
                    && self
                        .bindings
                        .extension(class, member)
                        .is_some_and(|ext| ext.owner == module)
                {
                    return Ok(Expression::generate_identifier_chain(&[receiver, member]));
                }
            }
        }
        let parts: Vec<&str> = match &name.local_name {
            LocalName::Instance(class, member, target) => {
                let registered = if module == self.bindings.module_id {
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
                        .imported_instance_members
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
                    .bindings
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
        if module == self.bindings.module_id {
            return Ok(Expression::generate_identifier_chain(&parts));
        }
        if let Some(alias) = self.bindings.canonical_to_alias.get(name) {
            if let Some(info) = self.bindings.constant_info_by_spelling(alias) {
                if BindingMap::value_name(&info.value) != Some(name) {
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
                    .bindings
                    .proof_scope
                    .implementations
                    .iter()
                    .find_map(|(key, owner)| {
                        (*owner == module && key.class == *class && key.data.name == *target)
                            .then(|| key.data.clone())
                    })
                    .unwrap_or_else(|| Class::new(module, target.clone()));
                let data_type = AcornType::Data(data, vec![]);
                if let Some(alias) = self.bindings.type_to_typename.get(&data_type) {
                    return Ok(Expression::generate_identifier_chain(&[
                        alias,
                        &class.name,
                        member,
                    ]));
                }
            }
            LocalName::Attribute(owner, member) => {
                if let Some(alias) = self
                    .bindings
                    .canonical_to_alias
                    .get(&GlobalName::new(module, LocalName::unqualified(owner)))
                {
                    return Ok(Expression::generate_identifier_chain(&[alias, member]));
                }
                let data_type = AcornType::Data(Class::new(module, owner.clone()), vec![]);
                if let Some(alias) = self.bindings.type_to_typename.get(&data_type) {
                    return Ok(Expression::generate_identifier_chain(&[alias, member]));
                }
            }
            _ => {}
        }
        let module_name = self
            .bindings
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
        if let Some(&prefix) = self
            .bindings
            .imported_inference_prefixes
            .get(&constant.name)
        {
            return constant.params.len() == 1 && supplied >= prefix;
        }
        let (params, signature) = if constant.name.module_id == self.bindings.module_id {
            if !self.bindings.canonical_name_matches(&constant.name) {
                return false;
            }
            let Some(info) = self
                .bindings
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
            let Some(alias) = self.bindings.canonical_to_alias.get(&constant.name) else {
                return false;
            };
            let Some(info) = self
                .bindings
                .constant_info_by_spelling(alias)
                .filter(|info| !info.canonical)
            else {
                return false;
            };
            if BindingMap::value_name(&info.value) != Some(&constant.name) {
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
}
