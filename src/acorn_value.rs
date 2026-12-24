use crate::acorn_type::Datatype;
// Modified for Venticorn: preserve Boolean-literal polarity during normalization.
use std::collections::HashMap;
use std::fmt;

use crate::acorn_type::{AcornType, TypeParam, Typeclass};
use crate::atom::AtomId;
use crate::compilation::{self, ErrorSource};
use crate::module::ModuleId;
use crate::names::{GlobalName, InstanceName, LocalName};
use crate::token::TokenType;

/// A function together with its ordered argument values.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct FunctionApplication {
    /// The function being applied.
    pub function: Box<AcornValue>,
    /// Argument values in application order.
    pub args: Vec<AcornValue>,
}

impl FunctionApplication {
    /// Return the result type after applying these arguments.
    pub fn get_type(&self) -> AcornType {
        match self.function.get_type() {
            AcornType::Function(ftype) => ftype.applied_type(self.args.len()),
            _ => panic!("FunctionApplication's function is not a function type"),
        }
    }

    /// Format the application using its current variable-stack depth.
    fn fmt_helper(&self, f: &mut fmt::Formatter, stack_size: usize) -> fmt::Result {
        write!(f, "{}(", Subvalue::new(&self.function, stack_size))?;
        fmt_values(&self.args, f, stack_size)?;
        write!(f, ")")
    }

    /// Validate function arity and the type of each supplied argument.
    fn typecheck(&self) -> Result<(), String> {
        let function_type = self.function.get_type();
        let AcornType::Function(function) = function_type else {
            return Err(format!(
                "function application has non-function type {}",
                function_type
            ));
        };
        if self.args.len() > function.arg_types.len() {
            return Err(format!(
                "function application has {} arguments, but expected at most {}",
                self.args.len(),
                function.arg_types.len()
            ));
        }
        for (i, (value, expected)) in self.args.iter().zip(&function.arg_types).enumerate() {
            let actual = value.get_type();
            if actual != *expected {
                return Err(format!(
                    "argument {} has type {}, but expected {}",
                    i, actual, expected
                ));
            }
        }
        Ok(())
    }
}

/// Boolean and equality operators represented directly in values.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum BinaryOp {
    /// Logical implication.
    Implies,
    /// Equality.
    Equals,
    /// Inequality.
    NotEquals,
    /// Logical conjunction.
    And,
    /// Logical disjunction.
    Or,
}

impl BinaryOp {
    /// Return the corresponding language token.
    pub fn token_type(&self) -> TokenType {
        match self {
            BinaryOp::Implies => TokenType::Implies,
            BinaryOp::Equals => TokenType::Equals,
            BinaryOp::NotEquals => TokenType::NotEquals,
            BinaryOp::And => TokenType::And,
            BinaryOp::Or => TokenType::Or,
        }
    }
}

impl fmt::Display for BinaryOp {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}", self.token_type().to_str())
    }
}

/// An instance of a constant. Could be generic or not.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub struct ConstantInstance {
    /// The complete canonical constant identity, including its defining module.
    pub name: GlobalName,

    /// Actual type arguments in declaration order. Empty for ordinary constants.
    pub params: Vec<AcornType>,

    /// The effective type after applying the ordered argument mapping.
    pub instance_type: AcornType,
}

impl fmt::Display for ConstantInstance {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}", self.name)?;
        if !self.params.is_empty() {
            let types: Vec<_> = self.type_arguments().map(ToString::to_string).collect();
            write!(f, "<{}>", types.join(", "))?;
        }
        Ok(())
    }
}

impl ConstantInstance {
    /// Return the member only when its declaring module and receiver agree.
    pub fn as_attribute(&self, receiver: &AcornType) -> Option<&str> {
        match receiver {
            AcornType::Data(class, _) if self.name.is_attribute_of(class) => self
                .name
                .local_name
                .as_attribute()
                .map(|(_, member)| member),
            _ if self.params.as_slice() == std::slice::from_ref(receiver) => self
                .name
                .as_typeclass_attribute(receiver.as_typeclass_representative()?),
            _ => None,
        }
    }

    /// Rewrite every type slot in order while retaining the declaration.
    fn map_types(&self, transform: impl Fn(&AcornType) -> AcornType) -> Self {
        Self {
            name: self.key(),
            params: self.params.iter().map(&transform).collect(),
            instance_type: transform(&self.instance_type),
        }
    }

    /// Substitute types from the surrounding scope. The declaration's formal names
    /// belong to a separate namespace from the actual arguments of a polymorphic instance.
    pub fn instantiate(&self, substitutions: &[(String, AcornType)]) -> Self {
        self.map_types(|t| t.instantiate(substitutions))
    }

    pub fn is_generic(&self) -> bool {
        self.instance_type.is_generic() || self.type_arguments().any(AcornType::is_generic)
    }

    pub fn has_arbitrary(&self) -> bool {
        self.instance_type.has_arbitrary() || self.type_arguments().any(AcornType::has_arbitrary)
    }

    pub fn has_generic(&self) -> bool {
        self.is_generic()
    }

    /// Selectively convert actual arguments and the effective type without changing identity.
    pub fn genericize(&self, params: &[TypeParam]) -> Self {
        self.genericize_selected(Some(params))
    }

    pub fn to_generic(&self) -> Self {
        self.genericize_selected(None)
    }

    fn genericize_selected(&self, params: Option<&[TypeParam]>) -> Self {
        self.map_types(|t| t.genericize_selected(params))
    }

    /// Borrow the defining identity without copying a name on each lookup.
    pub(crate) fn global_name(&self) -> &GlobalName {
        &self.name
    }

    /// Compatibility accessor for callers that need an owned canonical identity.
    pub fn key(&self) -> GlobalName {
        self.global_name().clone()
    }

    /// Actual arguments in declaration order.
    pub fn type_arguments(&self) -> impl ExactSizeIterator<Item = &AcornType> {
        self.params.iter()
    }
}

/// Two AcornValue compare to equal if they are structurally identical.
/// Comparison doesn't do any evaluations.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum AcornValue {
    /// A variable that is bound to a value on the stack.
    /// Represented by (stack index, type).
    Variable(AtomId, AcornType),

    Application(FunctionApplication),

    /// A function definition that introduces variables onto the stack.
    Lambda(Vec<AcornType>, Box<AcornValue>),

    /// The boolean binary operators are treated specially during inference
    Binary(BinaryOp, Box<AcornValue>, Box<AcornValue>),

    Not(Box<AcornValue>),

    /// Quantifiers that introduce variables onto the stack.
    ForAll(Vec<AcornType>, Box<AcornValue>),
    Exists(Vec<AcornType>, Box<AcornValue>),

    /// A resolved constant instance, with or without generic arguments.
    Constant(ConstantInstance),

    /// A plain old bool. True or false
    Bool(bool),

    /// If-then-else requires all parts: condition, if-value, else-value.
    IfThenElse(Box<AcornValue>, Box<AcornValue>, Box<AcornValue>),

    /// The first value is the one being matched. It needs to be evaluated in the outside context.
    /// Each triple represents a case. The types express which variables are getting bound,
    /// the first value is the pattern, and the final value is the result.
    Match(
        Box<AcornValue>,
        Vec<(Vec<AcornType>, AcornValue, AcornValue)>,
    ),
}

/// An AcornValue has an implicit stack size that determines what index new stack variables
/// will have.
/// The Subvalue includes this implicit stack size.
/// The stack size of a "root" AcornValue is always zero.
struct Subvalue<'a> {
    value: &'a AcornValue,
    stack_size: usize,
}

/// This is a formatting helper, doing a "best effort" that should always display *something*
/// but should not be used for generating usable code.
/// It may reuse temporary variable names, or use constants that have not been imported.
impl fmt::Display for Subvalue<'_> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self.value {
            AcornValue::Variable(i, _) => write!(f, "x{}", i),
            AcornValue::Application(a) => a.fmt_helper(f, self.stack_size),
            AcornValue::Lambda(args, body) => {
                fmt_binder(f, "function", args, body, self.stack_size)
            }
            AcornValue::Binary(op, left, right) => {
                write!(
                    f,
                    "({} {} {})",
                    Subvalue::new(left, self.stack_size),
                    op,
                    Subvalue::new(right, self.stack_size)
                )
            }
            AcornValue::Not(a) => {
                write!(f, "not {}", Subvalue::new(a, self.stack_size))
            }
            AcornValue::ForAll(args, body) => fmt_binder(f, "forall", args, body, self.stack_size),
            AcornValue::Exists(args, body) => fmt_binder(f, "exists", args, body, self.stack_size),
            AcornValue::Constant(c) => write!(f, "{}", c),
            AcornValue::Bool(b) => write!(f, "{}", b),
            AcornValue::IfThenElse(cond, if_value, else_value) => write!(
                f,
                "if {} {{ {} }} else {{ {} }}",
                Subvalue::new(cond, self.stack_size),
                Subvalue::new(if_value, self.stack_size),
                Subvalue::new(else_value, self.stack_size)
            ),
            AcornValue::Match(scrutinee, cases) => {
                write!(f, "match {} {{", Subvalue::new(scrutinee, self.stack_size))?;
                for (new_vars, pattern, result) in cases {
                    let new_stack_size = self.stack_size + new_vars.len();
                    write!(
                        f,
                        " {} {{ {} }}",
                        Subvalue::new(pattern, new_stack_size),
                        Subvalue::new(result, new_stack_size)
                    )?;
                }
                write!(f, " }}")
            }
        }
    }
}

impl Subvalue<'_> {
    fn new(value: &AcornValue, stack_size: usize) -> Subvalue {
        Subvalue {
            value: value,
            stack_size: stack_size,
        }
    }

    fn root(value: &AcornValue) -> Subvalue {
        Subvalue::new(value, 0)
    }
}

fn fmt_values(v: &Vec<AcornValue>, f: &mut fmt::Formatter, stack_size: usize) -> fmt::Result {
    for (i, item) in v.iter().enumerate() {
        if i > 0 {
            write!(f, ", ")?;
        }
        write!(f, "{}", Subvalue::new(item, stack_size))?;
    }
    Ok(())
}

fn fmt_binder(
    f: &mut fmt::Formatter,
    name: &str,
    decs: &Vec<AcornType>,
    body: &AcornValue,
    stack_size: usize,
) -> fmt::Result {
    write!(
        f,
        "{}({}) {{ {} }}",
        name,
        AcornType::decs_to_str(decs, stack_size),
        Subvalue::new(body, stack_size + decs.len())
    )
}

impl fmt::Display for AcornValue {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        Subvalue::root(self).fmt(f)
    }
}

impl AcornValue {
    /// Expand a function definition into equality for every argument.
    /// The caller must provide a validated definition of the same type as this value.
    pub fn inflate_function_definition(&self, definition: AcornValue) -> AcornValue {
        if let AcornValue::Lambda(acorn_types, return_value) = definition {
            let args = acorn_types
                .iter()
                .enumerate()
                .map(|(i, acorn_type)| AcornValue::Variable(i as AtomId, acorn_type.clone()))
                .collect();
            AcornValue::ForAll(
                acorn_types,
                Box::new(AcornValue::equals(
                    AcornValue::apply(self.clone(), args),
                    *return_value,
                )),
            )
        } else {
            AcornValue::equals(self.clone(), definition)
        }
    }

    pub fn check_type(
        &self,
        expected: Option<&AcornType>,
        source: &dyn ErrorSource,
    ) -> compilation::Result<()> {
        match expected {
            Some(expected) => self.get_type().check_eq(Some(expected), source),
            None => Ok(()),
        }
    }

    pub fn get_type(&self) -> AcornType {
        match self {
            AcornValue::Variable(_, t) => t.clone(),
            AcornValue::Application(t) => t.get_type(),
            AcornValue::Lambda(args, return_value) => {
                AcornType::functional(args.clone(), return_value.get_type())
            }
            AcornValue::Binary(_, _, _) => AcornType::Bool,
            AcornValue::Not(_) => AcornType::Bool,
            AcornValue::ForAll(_, _) => AcornType::Bool,
            AcornValue::Exists(_, _) => AcornType::Bool,
            AcornValue::Constant(c) => c.instance_type.clone(),
            AcornValue::Bool(_) => AcornType::Bool,
            AcornValue::IfThenElse(_, if_value, _) => if_value.get_type(),
            AcornValue::Match(_, cases) => {
                if let Some((_, _, result)) = cases.first() {
                    result.get_type()
                } else {
                    panic!("Match with no cases");
                }
            }
        }
    }

    /// Check supplied arguments and the result type, allowing partial application.
    pub fn check_apply(
        self,
        args: Vec<AcornValue>,
        expected_type: Option<&AcornType>,
        source: &dyn ErrorSource,
    ) -> compilation::Result<AcornValue> {
        if !args.is_empty() {
            let AcornType::Function(ft) = self.get_type() else {
                return Err(source.error("expected a function"));
            };
            if args.len() > ft.arg_types.len() {
                return Err(source.error(&format!(
                    "expected <= {} arguments, but got {}",
                    ft.arg_types.len(),
                    args.len()
                )));
            }
            for (arg, expected) in args.iter().zip(&ft.arg_types) {
                arg.check_type(Some(expected), source)?;
            }
        }
        let value = AcornValue::apply(self, args);
        value.check_type(expected_type, source)?;
        Ok(value)
    }

    /// Construct an application if we have arguments, but omit it otherwise.
    /// Use check_apply at an input boundary. This constructor assumes well-typed arguments.
    pub fn apply(function: AcornValue, args: Vec<AcornValue>) -> AcornValue {
        if args.is_empty() {
            function
        } else {
            AcornValue::Application(FunctionApplication {
                function: Box::new(function),
                args,
            })
        }
    }

    /// Compatibility entry point for callers using the original constructor name.
    pub fn new_apply(function: AcornValue, args: Vec<AcornValue>) -> AcornValue {
        Self::apply(function, args)
    }

    /// Construct a lambda if we have arguments, but omit it otherwise.
    pub fn lambda(args: Vec<AcornType>, value: AcornValue) -> AcornValue {
        if args.is_empty() {
            value
        } else {
            AcornValue::Lambda(args, Box::new(value))
        }
    }

    /// Compatibility entry point for callers using the original constructor name.
    pub fn new_lambda(args: Vec<AcornType>, value: AcornValue) -> AcornValue {
        Self::lambda(args, value)
    }

    /// Construct a forall if we have arguments, but omit it otherwise.
    pub fn forall(args: Vec<AcornType>, value: AcornValue) -> AcornValue {
        if args.is_empty() {
            value
        } else {
            AcornValue::ForAll(args, Box::new(value))
        }
    }

    /// Compatibility entry point for callers using the original constructor name.
    pub fn new_forall(args: Vec<AcornType>, value: AcornValue) -> AcornValue {
        Self::forall(args, value)
    }

    /// Construct an exists if we have arguments, but omit it otherwise.
    pub fn exists(args: Vec<AcornType>, value: AcornValue) -> AcornValue {
        if args.is_empty() {
            value
        } else {
            AcornValue::Exists(args, Box::new(value))
        }
    }

    /// Compatibility entry point for callers using the original constructor name.
    pub fn new_exists(args: Vec<AcornType>, value: AcornValue) -> AcornValue {
        Self::exists(args, value)
    }

    /// Construct logical implication.
    pub fn implies(left: AcornValue, right: AcornValue) -> AcornValue {
        AcornValue::Binary(BinaryOp::Implies, Box::new(left), Box::new(right))
    }

    /// Compatibility entry point for callers using the original constructor name.
    pub fn new_implies(left: AcornValue, right: AcornValue) -> AcornValue {
        Self::implies(left, right)
    }

    /// Construct equality.
    pub fn equals(left: AcornValue, right: AcornValue) -> AcornValue {
        AcornValue::Binary(BinaryOp::Equals, Box::new(left), Box::new(right))
    }

    /// Compatibility entry point for callers using the original constructor name.
    pub fn new_equals(left: AcornValue, right: AcornValue) -> AcornValue {
        Self::equals(left, right)
    }

    /// Construct inequality.
    pub fn not_equals(left: AcornValue, right: AcornValue) -> AcornValue {
        AcornValue::Binary(BinaryOp::NotEquals, Box::new(left), Box::new(right))
    }

    /// Compatibility entry point for callers using the original constructor name.
    pub fn new_not_equals(left: AcornValue, right: AcornValue) -> AcornValue {
        Self::not_equals(left, right)
    }

    /// Split only a top-level conjunction, preserving the order of its leaves.
    pub fn into_conjuncts(self, output: &mut Vec<Self>) {
        let result: Result<(), std::convert::Infallible> = self.try_for_each_conjunct(|value| {
            output.push(value);
            Ok(())
        });
        match result {
            Ok(()) => (),
            Err(e) => match e {},
        }
    }

    /// Visit leaves from left to right. Keep only deferred right branches
    /// and stop immediately when a visitor fails.
    pub(crate) fn try_for_each_conjunct<E>(
        self,
        mut visit: impl FnMut(Self) -> Result<(), E>,
    ) -> Result<(), E> {
        let mut pending = Vec::new();
        let mut value = self;
        loop {
            match value {
                Self::Binary(BinaryOp::And, left, right) => {
                    pending.push(right);
                    value = *left;
                }
                leaf => {
                    visit(leaf)?;
                    let Some(next) = pending.pop() else {
                        return Ok(());
                    };
                    value = *next;
                }
            }
        }
    }

    /// Construct logical conjunction.
    pub fn and(left: AcornValue, right: AcornValue) -> AcornValue {
        AcornValue::Binary(BinaryOp::And, Box::new(left), Box::new(right))
    }

    /// Compatibility entry point for callers using the original constructor name.
    pub fn new_and(left: AcornValue, right: AcornValue) -> AcornValue {
        Self::and(left, right)
    }

    /// Construct logical disjunction.
    pub fn or(left: AcornValue, right: AcornValue) -> AcornValue {
        AcornValue::Binary(BinaryOp::Or, Box::new(left), Box::new(right))
    }

    /// Compatibility entry point for callers using the original constructor name.
    pub fn new_or(left: AcornValue, right: AcornValue) -> AcornValue {
        Self::or(left, right)
    }

    /// Construct an instance whose ordered arguments and effective type are resolved.
    pub fn constant(
        module_id: ModuleId,
        name: String,
        params: Vec<AcornType>,
        instance_type: AcornType,
    ) -> AcornValue {
        Self::constant_named(
            GlobalName::new(module_id, LocalName::from_legacy(&name)),
            params,
            instance_type,
        )
    }

    /// Construct the generic class-member side of a checked instance relationship.
    /// This preserves explicit canonical identities and does not grant membership.
    pub fn instance_constant(
        class: Typeclass,
        member: String,
        target: Datatype,
        instance_type: AcornType,
    ) -> Self {
        Self::instance_constant_named(
            InstanceName {
                typeclass: class,
                attribute: member,
                datatype: target,
            },
            instance_type,
        )
    }

    /// Construct a generic member specialization from its complete relationship name.
    pub fn instance_constant_named(name: InstanceName, instance_type: AcornType) -> Self {
        Self::constant_named(
            GlobalName::owned_typeclass_attribute(name.typeclass, name.attribute),
            vec![AcornType::Data(name.datatype, vec![])],
            instance_type,
        )
    }

    pub fn constant_named(
        name: GlobalName,
        params: Vec<AcornType>,
        instance_type: AcornType,
    ) -> AcornValue {
        AcornValue::Constant(ConstantInstance {
            name,
            params,
            instance_type,
        })
    }

    /// Compatibility entry point for callers using the original constructor name.
    pub fn new_constant(
        module_id: ModuleId,
        name: String,
        params: Vec<AcornType>,
        instance_type: AcornType,
    ) -> AcornValue {
        Self::constant(module_id, name, params, instance_type)
    }

    /// Whether this value is a lambda expression.
    pub fn is_lambda(&self) -> bool {
        match self {
            AcornValue::Lambda(_, _) => true,
            _ => false,
        }
    }

    /// Whether this value can be converted to a term, rather than requiring a literal or clause.
    /// Terms can have no boolean operators, lambdas, etc.
    pub fn is_term(&self) -> bool {
        match self {
            AcornValue::Variable(_, _) => true,
            AcornValue::Application(app) => {
                app.args.iter().all(|x| x.is_term()) && app.function.is_term()
            }
            AcornValue::Lambda(_, _) => false,
            AcornValue::Binary(_, _, _) => false,
            AcornValue::Not(_) => false,
            AcornValue::ForAll(_, _) => false,
            AcornValue::Exists(_, _) => false,
            AcornValue::Constant(_) => true,

            // Bit of a weird case. "true" is a term but "false" is not.
            AcornValue::Bool(value) => *value,

            AcornValue::IfThenElse(_, _, _) => false,
            AcornValue::Match(..) => false,
        }
    }

    /// Negate the value, simplifying its outermost Boolean form.
    pub fn negate(self) -> AcornValue {
        self.maybe_negate(true)
    }

    /// Simplifies at the top level but does not recurse.
    /// Does not typecheck
    fn maybe_negate(self, negate: bool) -> AcornValue {
        if !negate {
            return self;
        }
        match self {
            AcornValue::Not(x) => *x,
            AcornValue::Binary(BinaryOp::Equals, x, y) => {
                AcornValue::Binary(BinaryOp::NotEquals, x, y)
            }
            AcornValue::Binary(BinaryOp::NotEquals, x, y) => {
                AcornValue::Binary(BinaryOp::Equals, x, y)
            }
            AcornValue::Bool(b) => AcornValue::Bool(!b),
            _ => AcornValue::Not(Box::new(self)),
        }
    }

    /// Negates, but pushes the negation inwards when possible.
    pub fn pretty_negate(self) -> AcornValue {
        match self {
            AcornValue::Not(x) => *x,
            AcornValue::Binary(BinaryOp::Equals, x, y) => {
                AcornValue::Binary(BinaryOp::NotEquals, x, y)
            }
            AcornValue::Binary(BinaryOp::NotEquals, x, y) => {
                AcornValue::Binary(BinaryOp::Equals, x, y)
            }
            AcornValue::Binary(BinaryOp::Or, x, y) => {
                AcornValue::and(x.pretty_negate(), y.pretty_negate())
            }
            AcornValue::Binary(BinaryOp::And, x, y) => {
                AcornValue::or(x.pretty_negate(), y.pretty_negate())
            }
            AcornValue::Binary(BinaryOp::Implies, x, y) => AcornValue::and(*x, y.pretty_negate()),
            AcornValue::Bool(b) => AcornValue::Bool(!b),
            AcornValue::ForAll(quants, value) => AcornValue::exists(quants, value.pretty_negate()),
            AcornValue::Exists(quants, value) => AcornValue::forall(quants, value.pretty_negate()),
            _ => AcornValue::Not(Box::new(self)),
        }
    }

    /// If this value can be represented as just a term, with perhaps a negation, return it.
    /// Removes negation if it's present.
    /// The boolean is whether the term was negated.
    fn as_simple_boolean_term(&self) -> Option<(bool, AcornValue)> {
        match self {
            AcornValue::Not(x) => Some((true, *x.clone())),
            AcornValue::Binary(..) | AcornValue::ForAll(..) | AcornValue::Exists(..) => None,
            AcornValue::Bool(b) => Some((!*b, AcornValue::Bool(true))),
            _ => Some((false, self.clone())),
        }
    }

    /// Moves negation inward for a boolean comparison.
    /// left and right should both be verified to be bools, when this is called.
    /// We want as close to CNF as possible.
    /// So the order outside-in goes: and, or, negates.
    fn boolean_comparison(
        left: AcornValue,
        right: AcornValue,
        allow_bool_eq: bool,
        negate: bool,
    ) -> AcornValue {
        if allow_bool_eq {
            if let Some((left_negated, left_term)) = left.as_simple_boolean_term() {
                if let Some((right_negated, right_term)) = right.as_simple_boolean_term() {
                    let final_negated = negate ^ left_negated ^ right_negated;
                    if !final_negated {
                        return AcornValue::Binary(
                            BinaryOp::Equals,
                            Box::new(left_term),
                            Box::new(right_term),
                        );
                    }
                }
            }
        }
        let negative_left = left.clone().move_negation_inwards(false, true);
        let negative_right = right.clone().move_negation_inwards(false, true);
        let positive_left = left.move_negation_inwards(false, false);
        let positive_right = right.move_negation_inwards(false, false);
        if negate {
            // left != right is equivalent to:
            //   (left | right) & (!left | !right)
            AcornValue::Binary(
                BinaryOp::And,
                Box::new(AcornValue::Binary(
                    BinaryOp::Or,
                    Box::new(negative_left),
                    Box::new(negative_right),
                )),
                Box::new(AcornValue::Binary(
                    BinaryOp::Or,
                    Box::new(positive_left),
                    Box::new(positive_right),
                )),
            )
        } else {
            // left = right is equivalent to:
            //   (!left | right) & (left | !right)
            AcornValue::Binary(
                BinaryOp::And,
                Box::new(AcornValue::Binary(
                    BinaryOp::Or,
                    Box::new(negative_left),
                    Box::new(positive_right),
                )),
                Box::new(AcornValue::Binary(
                    BinaryOp::Or,
                    Box::new(positive_left),
                    Box::new(negative_right),
                )),
            )
        }
    }

    /// Normalizes a boolean expression by moving all negations inwards.
    /// If 'allow_bool_eq' is set then it's okay to return something like
    ///   `<bool expr> = <bool expr>`
    /// This is useful because it allows rewrites.
    /// If 'negate' is set then we also negate this expression.
    /// See <https://www.csd.uwo.ca/~lkari/prenex.pdf>
    /// page 3, steps 1 and 2.
    pub fn move_negation_inwards(self, allow_bool_eq: bool, negate: bool) -> AcornValue {
        match self {
            AcornValue::Binary(BinaryOp::Implies, left, right) => {
                // (left -> right) is equivalent to (!left | right)
                let equivalent =
                    AcornValue::Binary(BinaryOp::Or, Box::new(AcornValue::Not(left)), right);
                equivalent.move_negation_inwards(false, negate)
            }
            AcornValue::Binary(BinaryOp::And, left, right) => {
                if negate {
                    // !(left & right) is equivalent to (!left | !right)
                    let equivalent = AcornValue::Binary(
                        BinaryOp::Or,
                        Box::new(AcornValue::Not(left)),
                        Box::new(AcornValue::Not(right)),
                    );
                    equivalent.move_negation_inwards(false, false)
                } else {
                    AcornValue::Binary(
                        BinaryOp::And,
                        Box::new(left.move_negation_inwards(false, false)),
                        Box::new(right.move_negation_inwards(false, false)),
                    )
                }
            }
            AcornValue::Binary(BinaryOp::Or, left, right) => {
                if negate {
                    // !(left | right) is equivalent to (!left & !right)
                    let equivalent = AcornValue::Binary(
                        BinaryOp::And,
                        Box::new(AcornValue::Not(left)),
                        Box::new(AcornValue::Not(right)),
                    );
                    equivalent.move_negation_inwards(false, false)
                } else {
                    AcornValue::Binary(
                        BinaryOp::Or,
                        Box::new(left.move_negation_inwards(false, false)),
                        Box::new(right.move_negation_inwards(false, false)),
                    )
                }
            }
            AcornValue::Not(x) => x.move_negation_inwards(allow_bool_eq, !negate),
            AcornValue::ForAll(quants, value) => {
                if negate {
                    // "not forall x, foo(x)" is equivalent to "exists x, not foo(x)"
                    AcornValue::Exists(
                        quants,
                        Box::new(value.move_negation_inwards(allow_bool_eq, true)),
                    )
                } else {
                    AcornValue::ForAll(
                        quants,
                        Box::new(value.move_negation_inwards(allow_bool_eq, false)),
                    )
                }
            }
            AcornValue::Exists(quants, value) => {
                if negate {
                    // "not exists x, foo(x)" is equivalent to "forall x, not foo(x)"
                    AcornValue::ForAll(
                        quants,
                        Box::new(value.move_negation_inwards(allow_bool_eq, true)),
                    )
                } else {
                    AcornValue::Exists(
                        quants,
                        Box::new(value.move_negation_inwards(allow_bool_eq, false)),
                    )
                }
            }
            AcornValue::Binary(BinaryOp::Equals, left, right) => {
                if left.get_type() == AcornType::Bool {
                    AcornValue::boolean_comparison(*left, *right, allow_bool_eq, negate)
                } else {
                    AcornValue::Binary(BinaryOp::Equals, left, right).maybe_negate(negate)
                }
            }
            AcornValue::Binary(BinaryOp::NotEquals, left, right) => {
                if left.get_type() == AcornType::Bool {
                    AcornValue::boolean_comparison(*left, *right, allow_bool_eq, !negate)
                } else {
                    AcornValue::Binary(BinaryOp::NotEquals, left, right).maybe_negate(negate)
                }
            }
            _ => self.maybe_negate(negate),
        }
    }

    /// Binds the provided values to stack variables.
    ///
    /// The first_binding_index is the first index that we should bind to.
    /// For example, if stack_index is 2, and the values
    /// are "foo", "bar", and "baz" we should set x2 = foo, x3 = bar, x4 = baz.
    /// Any subsequent variables, x5 x6 x7 etc, should be renumbered downwards.
    ///
    /// The stack_size is the size of the stack where this value occurs. This is relevant because any
    /// variables in the bound values will be moved into this environment, so we need to renumber
    /// their variables appropriately.
    pub fn bind_values(
        self,
        first_binding_index: AtomId,
        stack_size: AtomId,
        values: &[AcornValue],
    ) -> AcornValue {
        match self {
            AcornValue::Variable(i, var_type) => {
                if i < first_binding_index {
                    // This reference is unchanged
                    return AcornValue::Variable(i, var_type);
                }
                if i < first_binding_index + values.len() as AtomId {
                    // This reference is bound to a new value
                    let new_value = values[(i - first_binding_index) as usize].clone();

                    // We are moving this value between contexts with possibly different stack sizes
                    assert!(stack_size >= first_binding_index);
                    return new_value
                        .insert_stack(first_binding_index, stack_size - first_binding_index);
                }
                // This reference just needs to be shifted
                AcornValue::Variable(i - values.len() as AtomId, var_type)
            }
            AcornValue::Application(app) => AcornValue::Application(FunctionApplication {
                function: Box::new(app.function.bind_values(
                    first_binding_index,
                    stack_size,
                    values,
                )),
                args: app
                    .args
                    .into_iter()
                    .map(|x| x.bind_values(first_binding_index, stack_size, values))
                    .collect(),
            }),
            AcornValue::Lambda(args, return_value) => {
                let return_value_stack_size = stack_size + args.len() as AtomId;
                AcornValue::Lambda(
                    args,
                    Box::new(return_value.bind_values(
                        first_binding_index,
                        return_value_stack_size,
                        values,
                    )),
                )
            }
            AcornValue::Binary(op, left, right) => AcornValue::Binary(
                op,
                Box::new(left.bind_values(first_binding_index, stack_size, values)),
                Box::new(right.bind_values(first_binding_index, stack_size, values)),
            ),
            AcornValue::Not(x) => AcornValue::Not(Box::new(x.bind_values(
                first_binding_index,
                stack_size,
                values,
            ))),
            AcornValue::ForAll(quants, value) => {
                let value_stack_size = stack_size + quants.len() as AtomId;
                AcornValue::ForAll(
                    quants,
                    Box::new(value.bind_values(first_binding_index, value_stack_size, values)),
                )
            }
            AcornValue::Exists(quants, value) => {
                let value_stack_size = stack_size + quants.len() as AtomId;
                AcornValue::Exists(
                    quants,
                    Box::new(value.bind_values(first_binding_index, value_stack_size, values)),
                )
            }
            AcornValue::IfThenElse(cond, if_value, else_value) => AcornValue::IfThenElse(
                Box::new(cond.bind_values(first_binding_index, stack_size, values)),
                Box::new(if_value.bind_values(first_binding_index, stack_size, values)),
                Box::new(else_value.bind_values(first_binding_index, stack_size, values)),
            ),
            AcornValue::Match(scrutinee, cases) => {
                let new_scrutinee = scrutinee.bind_values(first_binding_index, stack_size, values);
                let new_cases = cases
                    .into_iter()
                    .map(|(new_vars, pattern, result)| {
                        let new_stack_size = stack_size + new_vars.len() as AtomId;
                        (
                            new_vars,
                            pattern.bind_values(first_binding_index, new_stack_size, values),
                            result.bind_values(first_binding_index, new_stack_size, values),
                        )
                    })
                    .collect();
                AcornValue::Match(Box::new(new_scrutinee), new_cases)
            }
            AcornValue::Constant(_) | AcornValue::Bool(_) => self,
        }
    }

    /// Inserts 'increment' stack entries, starting with the provided index, that this value
    /// doesn't use.
    /// This moves the value from a context that has 'index' stack entries, to one that
    /// has 'index + increment' entries.
    /// Every reference at index or higher should be incremented by increment.
    pub fn insert_stack(self, index: AtomId, increment: AtomId) -> AcornValue {
        if increment == 0 {
            return self;
        }
        match self {
            AcornValue::Variable(i, var_type) => {
                if i < index {
                    // This reference is unchanged
                    return AcornValue::Variable(i, var_type);
                }
                // This reference just needs to be shifted
                AcornValue::Variable(i + increment, var_type)
            }
            AcornValue::Application(app) => AcornValue::Application(FunctionApplication {
                function: Box::new(app.function.insert_stack(index, increment)),
                args: app
                    .args
                    .into_iter()
                    .map(|x| x.insert_stack(index, increment))
                    .collect(),
            }),
            AcornValue::Lambda(args, return_value) => {
                AcornValue::Lambda(args, Box::new(return_value.insert_stack(index, increment)))
            }
            AcornValue::Binary(op, left, right) => AcornValue::Binary(
                op,
                Box::new(left.insert_stack(index, increment)),
                Box::new(right.insert_stack(index, increment)),
            ),
            AcornValue::Not(x) => AcornValue::Not(Box::new(x.insert_stack(index, increment))),
            AcornValue::ForAll(quants, value) => {
                AcornValue::ForAll(quants, Box::new(value.insert_stack(index, increment)))
            }
            AcornValue::Exists(quants, value) => {
                AcornValue::Exists(quants, Box::new(value.insert_stack(index, increment)))
            }
            AcornValue::IfThenElse(cond, if_value, else_value) => AcornValue::IfThenElse(
                Box::new(cond.insert_stack(index, increment)),
                Box::new(if_value.insert_stack(index, increment)),
                Box::new(else_value.insert_stack(index, increment)),
            ),
            AcornValue::Match(scrutinee, cases) => {
                let new_scrutinee = scrutinee.insert_stack(index, increment);
                let new_cases = cases
                    .into_iter()
                    .map(|(new_vars, pattern, result)| {
                        (
                            new_vars,
                            pattern.insert_stack(index, increment),
                            result.insert_stack(index, increment),
                        )
                    })
                    .collect();
                AcornValue::Match(Box::new(new_scrutinee), new_cases)
            }
            AcornValue::Constant(_) | AcornValue::Bool(_) => self,
        }
    }

    /// Converts function types to a primitive type by applying them to new unbound variables.
    /// Inserts these unbound variables as new stack variables starting at stack_size.
    /// Returns the types of the newly created unbound variables, along with the converted value.
    fn apply_to_free_variables(self, stack_size: AtomId) -> (Vec<AcornType>, AcornValue) {
        let current_type = self.get_type();
        if let AcornType::Function(ftype) = current_type {
            let shifted = self.insert_stack(stack_size, ftype.arg_types.len() as AtomId);
            let new_value = AcornValue::Application(FunctionApplication {
                function: Box::new(shifted),
                args: ftype
                    .arg_types
                    .iter()
                    .enumerate()
                    .map(|(i, t)| AcornValue::Variable(stack_size + i as AtomId, t.clone()))
                    .collect(),
            });

            // We need to recurse in case we have functions that generate more functions.
            let (mut new_args, final_value) = new_value.apply_to_free_variables(stack_size);
            new_args.extend(ftype.arg_types);
            (new_args, final_value)
        } else {
            (vec![], self)
        }
    }

    /// Replaces functional comparisons with comparisons between primitive values.
    /// f = g is equivalent to forall(x) { f(x) = g(x) }
    /// f != g is equivalent to exists(x) { f(x) != g(x) }
    pub fn replace_function_equality(&self, stack_size: AtomId) -> AcornValue {
        match self {
            AcornValue::Application(app) => AcornValue::Application(FunctionApplication {
                function: Box::new(app.function.replace_function_equality(stack_size)),
                args: app
                    .args
                    .iter()
                    .map(|x| x.replace_function_equality(stack_size))
                    .collect(),
            }),
            AcornValue::Binary(BinaryOp::Equals, left, right) => {
                let (left_quants, left) = left
                    .replace_function_equality(stack_size)
                    .apply_to_free_variables(stack_size);
                let (right_quants, right) = right
                    .replace_function_equality(stack_size)
                    .apply_to_free_variables(stack_size);
                assert_eq!(left_quants, right_quants);
                let equality =
                    AcornValue::Binary(BinaryOp::Equals, Box::new(left), Box::new(right));
                let answer = if left_quants.is_empty() {
                    equality
                } else {
                    AcornValue::ForAll(left_quants, Box::new(equality))
                };
                answer
            }
            AcornValue::Binary(BinaryOp::NotEquals, left, right) => {
                let (left_quants, left) = left
                    .replace_function_equality(stack_size)
                    .apply_to_free_variables(stack_size);
                let (right_quants, right) = right
                    .replace_function_equality(stack_size)
                    .apply_to_free_variables(stack_size);
                assert_eq!(left_quants, right_quants);
                let inequality =
                    AcornValue::Binary(BinaryOp::NotEquals, Box::new(left), Box::new(right));
                if left_quants.is_empty() {
                    inequality
                } else {
                    AcornValue::Exists(left_quants, Box::new(inequality))
                }
            }
            AcornValue::Binary(op, left, right) => AcornValue::Binary(
                *op,
                Box::new(left.replace_function_equality(stack_size)),
                Box::new(right.replace_function_equality(stack_size)),
            ),
            AcornValue::Not(x) => {
                AcornValue::Not(Box::new(x.replace_function_equality(stack_size)))
            }
            AcornValue::ForAll(quants, value) => {
                let new_stack_size = stack_size + quants.len() as AtomId;
                AcornValue::ForAll(
                    quants.clone(),
                    Box::new(value.replace_function_equality(new_stack_size)),
                )
            }
            AcornValue::Exists(quants, value) => {
                let new_stack_size = stack_size + quants.len() as AtomId;
                AcornValue::Exists(
                    quants.clone(),
                    Box::new(value.replace_function_equality(new_stack_size)),
                )
            }
            AcornValue::Lambda(args, value) => {
                let new_stack_size = stack_size + args.len() as AtomId;
                AcornValue::Lambda(
                    args.clone(),
                    Box::new(value.replace_function_equality(new_stack_size)),
                )
            }
            AcornValue::IfThenElse(cond, if_value, else_value) => AcornValue::IfThenElse(
                Box::new(cond.replace_function_equality(stack_size)),
                Box::new(if_value.replace_function_equality(stack_size)),
                Box::new(else_value.replace_function_equality(stack_size)),
            ),
            AcornValue::Match(scrutinee, cases) => {
                let new_scrutinee = scrutinee.replace_function_equality(stack_size);
                let new_cases = cases
                    .iter()
                    .map(|(new_vars, pattern, result)| {
                        let new_stack_size = stack_size + new_vars.len() as AtomId;
                        (
                            new_vars.clone(),
                            pattern.replace_function_equality(new_stack_size),
                            result.replace_function_equality(new_stack_size),
                        )
                    })
                    .collect();
                AcornValue::Match(Box::new(new_scrutinee), new_cases)
            }
            AcornValue::Variable(_, _) | AcornValue::Constant(_) | AcornValue::Bool(_) => {
                self.clone()
            }
        }
    }

    /// Attempts to remove all lambdas from a value.
    ///
    /// Replaces lambda(...) { value } (args) by substituting the args into the value.
    ///
    /// stack_size is the number of variables that are already on the stack.
    pub fn expand_lambdas(self, stack_size: AtomId) -> AcornValue {
        match self {
            AcornValue::Application(app) => {
                let function = app.function.expand_lambdas(stack_size);
                if let AcornValue::Lambda(_, return_value) = function {
                    // Expand the lambda
                    let expanded = return_value.bind_values(stack_size, stack_size, &app.args);
                    expanded.expand_lambdas(stack_size)
                } else {
                    AcornValue::Application(FunctionApplication {
                        function: Box::new(function),
                        args: app
                            .args
                            .into_iter()
                            .map(|x| x.expand_lambdas(stack_size))
                            .collect(),
                    })
                }
            }
            AcornValue::Binary(op, left, right) => AcornValue::Binary(
                op,
                Box::new(left.expand_lambdas(stack_size)),
                Box::new(right.expand_lambdas(stack_size)),
            ),
            AcornValue::Not(x) => AcornValue::Not(Box::new(x.expand_lambdas(stack_size))),
            AcornValue::ForAll(quants, value) => {
                let new_stack_size = stack_size + quants.len() as AtomId;
                AcornValue::ForAll(
                    quants.clone(),
                    Box::new(value.expand_lambdas(new_stack_size)),
                )
            }
            AcornValue::Exists(quants, value) => {
                let new_stack_size = stack_size + quants.len() as AtomId;
                AcornValue::Exists(quants, Box::new(value.expand_lambdas(new_stack_size)))
            }
            AcornValue::Lambda(args, value) => {
                let new_stack_size = stack_size + args.len() as AtomId;
                AcornValue::Lambda(args, Box::new(value.expand_lambdas(new_stack_size)))
            }
            AcornValue::IfThenElse(cond, if_value, else_value) => AcornValue::IfThenElse(
                Box::new(cond.expand_lambdas(stack_size)),
                Box::new(if_value.expand_lambdas(stack_size)),
                Box::new(else_value.expand_lambdas(stack_size)),
            ),
            AcornValue::Match(scrutinee, cases) => {
                let new_scrutinee = scrutinee.expand_lambdas(stack_size);
                let new_cases = cases
                    .into_iter()
                    .map(|(new_vars, pattern, result)| {
                        let new_stack_size = stack_size + new_vars.len() as AtomId;
                        (
                            new_vars,
                            pattern.expand_lambdas(new_stack_size),
                            result.expand_lambdas(new_stack_size),
                        )
                    })
                    .collect();
                AcornValue::Match(Box::new(new_scrutinee), new_cases)
            }
            AcornValue::Variable(_, _) | AcornValue::Constant(_) | AcornValue::Bool(_) => self,
        }
    }

    /// The general idea is that these expressions are equivalent:
    ///
    ///   foo(if a then b else c)
    ///   if a then foo(b) else foo(c)
    ///
    /// extract_one_if tries to use this equivalence to extract one "if" statement, and return
    /// Some((condition, if_value, else_value))
    ///
    /// This function is very closely tied to replace_if and only has to work with the sorts of
    /// values it is called on, those at the boundary between boolean and non-boolean values.
    fn extract_one_if(&self) -> Option<(AcornValue, AcornValue, AcornValue)> {
        match self {
            AcornValue::Application(app) => {
                if let Some((a, b, c)) = app.function.extract_one_if() {
                    // We can extract the if from the function
                    Some((
                        a,
                        AcornValue::Application(FunctionApplication {
                            function: Box::new(b),
                            args: app.args.clone(),
                        }),
                        AcornValue::Application(FunctionApplication {
                            function: Box::new(c),
                            args: app.args.clone(),
                        }),
                    ))
                } else {
                    // We can't extract the if from the function, but we can extract it from the args
                    for (i, arg) in app.args.iter().enumerate() {
                        if let Some((a, b, c)) = arg.extract_one_if() {
                            // We can extract the if from this arg
                            let mut new_args = app.args.clone();
                            new_args[i] = b;
                            let b_args = new_args.clone();
                            new_args[i] = c;
                            let c_args = new_args;
                            return Some((
                                a,
                                AcornValue::Application(FunctionApplication {
                                    function: app.function.clone(),
                                    args: b_args,
                                }),
                                AcornValue::Application(FunctionApplication {
                                    function: app.function.clone(),
                                    args: c_args,
                                }),
                            ));
                        }
                    }
                    None
                }
            }

            AcornValue::IfThenElse(a, b, c) => Some((*a.clone(), *b.clone(), *c.clone())),

            AcornValue::Binary(op, left, right) => {
                if let Some((a, b, c)) = left.extract_one_if() {
                    Some((
                        a,
                        AcornValue::Binary(*op, Box::new(b), right.clone()),
                        AcornValue::Binary(*op, Box::new(c), right.clone()),
                    ))
                } else if let Some((a, b, c)) = right.extract_one_if() {
                    Some((
                        a,
                        AcornValue::Binary(*op, left.clone(), Box::new(b)),
                        AcornValue::Binary(*op, left.clone(), Box::new(c)),
                    ))
                } else {
                    None
                }
            }

            AcornValue::Not(_)
            | AcornValue::ForAll(_, _)
            | AcornValue::Exists(_, _)
            | AcornValue::Bool(_)
            | AcornValue::Lambda(_, _)
            | AcornValue::Variable(_, _)
            | AcornValue::Constant(_)
            | AcornValue::Match(..) => None,
        }
    }

    /// For an "if" among three boolean values, replace it with an equivalent value that
    /// doesn't use if-then-else nodes.
    fn if_replacement(a: AcornValue, b: AcornValue, c: AcornValue) -> AcornValue {
        let (a, b, c) = (a.replace_if(), b.replace_if(), c.replace_if());
        let not_a_imp_c = AcornValue::implies(a.clone().negate(), c);
        let a_imp_b = AcornValue::implies(a, b);
        AcornValue::and(a_imp_b, not_a_imp_c)
    }

    /// Replaces all "if" nodes by extracting them into boolean values and then replacing them.
    /// This should only be called on boolean values.
    pub fn replace_if(self) -> AcornValue {
        assert_eq!(self.get_type(), AcornType::Bool);

        match self {
            AcornValue::Binary(op, left, right) if (left.get_type() == AcornType::Bool) => {
                // The subvalues are still boolean, so we can recurse.
                let new_left = left.replace_if();
                let new_right = right.replace_if();
                return AcornValue::Binary(op, Box::new(new_left), Box::new(new_right));
            }

            AcornValue::Binary(_, _, _) | AcornValue::Application(_) => match self.extract_one_if()
            {
                Some((a, b, c)) => AcornValue::if_replacement(a, b, c),
                None => self,
            },

            AcornValue::IfThenElse(a, b, c) => AcornValue::if_replacement(*a, *b, *c),

            AcornValue::Not(value) => AcornValue::Not(Box::new(value.replace_if())),
            AcornValue::ForAll(quants, value) => {
                AcornValue::ForAll(quants, Box::new(value.replace_if()))
            }
            AcornValue::Exists(quants, value) => {
                AcornValue::Exists(quants, Box::new(value.replace_if()))
            }
            AcornValue::Lambda(args, value) => {
                AcornValue::Lambda(args, Box::new(value.replace_if()))
            }
            _ => self,
        }
    }

    /// Extract a match without crossing a binder. Each returned case result contains
    /// the surrounding expression, with its existing binders shifted past the case's
    /// newly introduced variables. Variables below stack_size remain in their scope.
    fn extract_one_match(
        &self,
        stack_size: AtomId,
    ) -> Option<(AcornValue, Vec<(Vec<AcornType>, AcornValue, AcornValue)>)> {
        fn in_context(
            extracted: (AcornValue, Vec<(Vec<AcornType>, AcornValue, AcornValue)>),
            context: impl Fn(AcornValue, AtomId) -> AcornValue,
        ) -> (AcornValue, Vec<(Vec<AcornType>, AcornValue, AcornValue)>) {
            let (scrutinee, cases) = extracted;
            let cases = cases
                .into_iter()
                .map(|(vars, pattern, result)| {
                    let count = vars.len() as AtomId;
                    (vars, pattern, context(result, count))
                })
                .collect();
            (scrutinee, cases)
        }

        match self {
            AcornValue::Match(scrutinee, cases) => Some((*scrutinee.clone(), cases.clone())),
            AcornValue::Application(app) => {
                if let Some(extracted) = app.function.extract_one_match(stack_size) {
                    return Some(in_context(extracted, |result, count| {
                        AcornValue::Application(FunctionApplication {
                            function: Box::new(result),
                            args: app
                                .args
                                .iter()
                                .map(|arg| arg.clone().insert_stack(stack_size, count))
                                .collect(),
                        })
                    }));
                }
                for (i, arg) in app.args.iter().enumerate() {
                    if let Some(extracted) = arg.extract_one_match(stack_size) {
                        return Some(in_context(extracted, |result, count| {
                            let mut args: Vec<_> = app
                                .args
                                .iter()
                                .map(|arg| arg.clone().insert_stack(stack_size, count))
                                .collect();
                            args[i] = result;
                            AcornValue::Application(FunctionApplication {
                                function: Box::new(
                                    app.function.clone().insert_stack(stack_size, count),
                                ),
                                args,
                            })
                        }));
                    }
                }
                None
            }
            AcornValue::Binary(op, left, right) => {
                if let Some(extracted) = left.extract_one_match(stack_size) {
                    Some(in_context(extracted, |result, count| {
                        AcornValue::Binary(
                            *op,
                            Box::new(result),
                            Box::new(right.clone().insert_stack(stack_size, count)),
                        )
                    }))
                } else {
                    right.extract_one_match(stack_size).map(|extracted| {
                        in_context(extracted, |result, count| {
                            AcornValue::Binary(
                                *op,
                                Box::new(left.clone().insert_stack(stack_size, count)),
                                Box::new(result),
                            )
                        })
                    })
                }
            }
            AcornValue::IfThenElse(cond, yes, no) => {
                let parts = [cond, yes, no];
                for (i, part) in parts.iter().enumerate() {
                    if let Some(extracted) = part.extract_one_match(stack_size) {
                        return Some(in_context(extracted, |result, count| {
                            let mut values: Vec<_> = parts
                                .iter()
                                .map(|part| {
                                    Box::new((*part).clone().insert_stack(stack_size, count))
                                })
                                .collect();
                            values[i] = Box::new(result);
                            let mut values = values.into_iter();
                            AcornValue::IfThenElse(
                                values.next().unwrap(),
                                values.next().unwrap(),
                                values.next().unwrap(),
                            )
                        }));
                    }
                }
                None
            }
            AcornValue::Not(value) => value.extract_one_match(stack_size).map(|extracted| {
                in_context(extracted, |result, _| AcornValue::Not(Box::new(result)))
            }),
            _ => None,
        }
    }

    /// For a Boolean context C, an exhaustive match is equivalent to the conjunction
    /// of forall(case variables) { scrutinee = pattern -> C(case result) }.
    /// Keep quantifiers in their original scope; only lift matches within that scope.
    pub fn replace_match(self, stack_size: AtomId) -> Result<AcornValue, String> {
        if !self.contains_match() {
            return Ok(self);
        }
        if self.get_type() != AcornType::Bool {
            return Err("match lowering requires a Boolean context".to_string());
        }
        match self {
            AcornValue::Binary(op, left, right) if left.get_type() == AcornType::Bool => {
                Ok(AcornValue::Binary(
                    op,
                    Box::new(left.replace_match(stack_size)?),
                    Box::new(right.replace_match(stack_size)?),
                ))
            }
            AcornValue::Not(value) => {
                Ok(AcornValue::Not(Box::new(value.replace_match(stack_size)?)))
            }
            AcornValue::ForAll(vars, value) => {
                let new_stack_size = stack_size + vars.len() as AtomId;
                Ok(AcornValue::ForAll(
                    vars,
                    Box::new(value.replace_match(new_stack_size)?),
                ))
            }
            AcornValue::Exists(vars, value) => {
                let new_stack_size = stack_size + vars.len() as AtomId;
                Ok(AcornValue::Exists(
                    vars,
                    Box::new(value.replace_match(new_stack_size)?),
                ))
            }
            AcornValue::IfThenElse(cond, yes, no) => Ok(AcornValue::IfThenElse(
                Box::new(cond.replace_match(stack_size)?),
                Box::new(yes.replace_match(stack_size)?),
                Box::new(no.replace_match(stack_size)?),
            )),
            value => {
                let (scrutinee, cases) = value.extract_one_match(stack_size).ok_or_else(|| {
                    "match inside a higher-order function cannot be normalized yet".to_string()
                })?;
                if cases.is_empty() {
                    return Err("match must contain at least one case".to_string());
                }
                let mut conjuncts = Vec::with_capacity(cases.len());
                for (vars, pattern, result) in cases {
                    let count = vars.len() as AtomId;
                    let condition = AcornValue::equals(
                        scrutinee.clone().insert_stack(stack_size, count),
                        pattern,
                    );
                    let implication = AcornValue::implies(condition, result)
                        .expand_lambdas(stack_size + count)
                        .replace_match(stack_size + count)?;
                    conjuncts.push(AcornValue::forall(vars, implication));
                }
                Ok(AcornValue::reduce(BinaryOp::And, conjuncts))
            }
        }
    }

    /// Removes all "forall" nodes, collecting the quantified types into quantifiers.
    pub fn remove_forall(self, quantifiers: &mut Vec<AcornType>) -> AcornValue {
        match self {
            AcornValue::Binary(BinaryOp::And, left, right) => {
                let original_num_quants = quantifiers.len() as AtomId;
                let new_left = left.remove_forall(quantifiers);
                let added_quants = quantifiers.len() as AtomId - original_num_quants;

                let shifted_right = right.insert_stack(original_num_quants, added_quants);
                let new_right = shifted_right.remove_forall(quantifiers);
                AcornValue::Binary(BinaryOp::And, Box::new(new_left), Box::new(new_right))
            }
            AcornValue::Binary(BinaryOp::Or, left, right) => {
                let original_num_quants = quantifiers.len() as AtomId;
                let new_left = left.remove_forall(quantifiers);
                let added_quants = quantifiers.len() as AtomId - original_num_quants;

                let shifted_right = right.insert_stack(original_num_quants, added_quants);
                let new_right = shifted_right.remove_forall(quantifiers);
                AcornValue::Binary(BinaryOp::Or, Box::new(new_left), Box::new(new_right))
            }
            AcornValue::ForAll(new_quants, value) => {
                quantifiers.extend(new_quants);
                value.remove_forall(quantifiers)
            }
            _ => self,
        }
    }

    /// Replaces some constants in this value with other values.
    /// 'replacer' tells us what value a constant should be replaced with, or None to not replace it.
    /// The callback receives the current binder depth and returns a value of the same type.
    /// It shifts closed definitions into that depth, but leaves variables already indexed in
    /// the enclosing context unchanged. Replacement values are traversed recursively too.
    pub fn replace_constants(
        &self,
        stack_size: AtomId,
        replacer: &impl Fn(&ConstantInstance, AtomId) -> Option<AcornValue>,
    ) -> AcornValue {
        match self {
            AcornValue::Variable(_, _) | AcornValue::Bool(_) => self.clone(),
            AcornValue::Application(fa) => {
                let new_function = fa.function.replace_constants(stack_size, replacer);
                let new_args = fa
                    .args
                    .iter()
                    .map(|x| x.replace_constants(stack_size, replacer))
                    .collect();
                AcornValue::Application(FunctionApplication {
                    function: Box::new(new_function),
                    args: new_args,
                })
            }
            AcornValue::Lambda(arg_types, value) => {
                let new_value =
                    value.replace_constants(stack_size + arg_types.len() as AtomId, replacer);
                AcornValue::Lambda(arg_types.clone(), Box::new(new_value))
            }
            AcornValue::Binary(op, left, right) => {
                let new_left = left.replace_constants(stack_size, replacer);
                let new_right = right.replace_constants(stack_size, replacer);
                AcornValue::Binary(*op, Box::new(new_left), Box::new(new_right))
            }
            AcornValue::Not(x) => {
                AcornValue::Not(Box::new(x.replace_constants(stack_size, replacer)))
            }
            AcornValue::ForAll(quants, value) => {
                let new_value =
                    value.replace_constants(stack_size + quants.len() as AtomId, replacer);
                AcornValue::ForAll(quants.clone(), Box::new(new_value))
            }
            AcornValue::Exists(quants, value) => {
                let new_value =
                    value.replace_constants(stack_size + quants.len() as AtomId, replacer);
                AcornValue::Exists(quants.clone(), Box::new(new_value))
            }
            AcornValue::Constant(c) => match replacer(c, stack_size) {
                Some(replacement) => replacement.replace_constants(stack_size, replacer),
                None => self.clone(),
            },
            AcornValue::IfThenElse(cond, if_value, else_value) => AcornValue::IfThenElse(
                Box::new(cond.replace_constants(stack_size, replacer)),
                Box::new(if_value.replace_constants(stack_size, replacer)),
                Box::new(else_value.replace_constants(stack_size, replacer)),
            ),
            AcornValue::Match(scrutinee, cases) => {
                let new_scrutinee = scrutinee.replace_constants(stack_size, replacer);
                let new_cases = cases
                    .into_iter()
                    .map(|(new_vars, pattern, result)| {
                        let new_stack_size = stack_size + new_vars.len() as AtomId;
                        (
                            new_vars.clone(),
                            pattern.replace_constants(new_stack_size, replacer),
                            result.replace_constants(new_stack_size, replacer),
                        )
                    })
                    .collect();
                AcornValue::Match(Box::new(new_scrutinee), new_cases)
            }
        }
    }

    /// Returns an error string if this is not a valid top-level value.
    /// The types of variables should match the type of the quantifier they correspond to.
    pub fn validate(&self) -> Result<(), String> {
        let mut stack: Vec<AcornType> = vec![];
        self.validate_against_stack(&mut stack)
    }

    fn validate_against_stack(&self, stack: &mut Vec<AcornType>) -> Result<(), String> {
        match self {
            AcornValue::Variable(i, var_type) => match stack.get(*i as usize) {
                Some(t) => {
                    if var_type == t {
                        Ok(())
                    } else {
                        Err(format!(
                            "variable {} has type {:?} but is used as type {:?}",
                            i, t, var_type
                        ))
                    }
                }
                None => Err(format!("variable {} is not in scope", i)),
            },
            AcornValue::Application(app) => {
                app.function.validate_against_stack(stack)?;
                for arg in &app.args {
                    arg.validate_against_stack(stack)?;
                }
                app.typecheck()
            }
            AcornValue::Lambda(args, value)
            | AcornValue::ForAll(args, value)
            | AcornValue::Exists(args, value) => {
                let original_len = stack.len();
                stack.extend(args.iter().cloned());
                let answer = value.validate_against_stack(stack);
                stack.truncate(original_len);
                answer
            }
            AcornValue::Binary(_, left, right) => {
                left.validate_against_stack(stack)?;
                right.validate_against_stack(stack)
            }
            AcornValue::IfThenElse(cond, if_value, else_value) => {
                cond.validate_against_stack(stack)?;
                if_value.validate_against_stack(stack)?;
                else_value.validate_against_stack(stack)
            }
            AcornValue::Match(scrutinee, cases) => {
                if cases.is_empty() {
                    return Err("match must contain at least one case".to_string());
                }
                scrutinee.validate_against_stack(stack)?;
                let scrutinee_type = scrutinee.get_type();
                let mut result_type = None;
                for (new_vars, pattern, result) in cases {
                    let original_len = stack.len();
                    stack.extend(new_vars.iter().cloned());
                    let checked = pattern
                        .validate_against_stack(stack)
                        .and_then(|_| result.validate_against_stack(stack));
                    stack.truncate(original_len);
                    checked?;
                    if pattern.get_type() != scrutinee_type {
                        return Err(
                            "match pattern has a different type from its scrutinee".to_string()
                        );
                    }
                    let current_type = result.get_type();
                    if let Some(expected) = &result_type {
                        if expected != &current_type {
                            return Err("match cases must have the same result type".to_string());
                        }
                    } else {
                        result_type = Some(current_type);
                    }
                }
                Ok(())
            }
            AcornValue::Not(x) => x.validate_against_stack(stack),
            AcornValue::Constant(_) | AcornValue::Bool(_) => Ok(()),
        }
    }

    /// Whether a match remains anywhere in the value, including function arguments.
    pub fn contains_match(&self) -> bool {
        match self {
            AcornValue::Match(..) => true,
            AcornValue::Application(application) => {
                application.function.contains_match()
                    || application.args.iter().any(AcornValue::contains_match)
            }
            AcornValue::Lambda(_, body)
            | AcornValue::ForAll(_, body)
            | AcornValue::Exists(_, body)
            | AcornValue::Not(body) => body.contains_match(),
            AcornValue::Binary(_, left, right) => left.contains_match() || right.contains_match(),
            AcornValue::IfThenElse(condition, if_value, else_value) => {
                condition.contains_match()
                    || if_value.contains_match()
                    || else_value.contains_match()
            }
            AcornValue::Variable(..) | AcornValue::Constant(..) | AcornValue::Bool(_) => false,
        }
    }

    /// Visit every type-bearing location, including phantom actuals and match binders.
    pub fn all_types(&self, predicate: &impl Fn(&AcornType) -> bool) -> bool {
        match self {
            Self::Variable(_, ty) => predicate(ty),
            Self::Constant(c) => predicate(&c.instance_type) && c.params.iter().all(predicate),
            Self::Application(app) => {
                app.function.all_types(predicate)
                    && app.args.iter().all(|arg| arg.all_types(predicate))
            }
            Self::Lambda(types, body) | Self::ForAll(types, body) | Self::Exists(types, body) => {
                types.iter().all(predicate) && body.all_types(predicate)
            }
            Self::Binary(_, left, right) => left.all_types(predicate) && right.all_types(predicate),
            Self::Not(body) => body.all_types(predicate),
            Self::IfThenElse(condition, yes, no) => {
                condition.all_types(predicate)
                    && yes.all_types(predicate)
                    && no.all_types(predicate)
            }
            Self::Match(scrutinee, cases) => {
                scrutinee.all_types(predicate)
                    && cases.iter().all(|(types, pattern, result)| {
                        types.iter().all(predicate)
                            && pattern.all_types(predicate)
                            && result.all_types(predicate)
                    })
            }
            Self::Bool(_) => true,
        }
    }

    /// Includes phantom constant arguments and the types bound by match arms.
    pub fn all_type_variables(&self, check: &impl Fn(&TypeParam) -> bool) -> bool {
        self.all_types(&|ty| ty.all_type_variables(check))
    }

    pub fn has_type_variable(&self, name: &str) -> bool {
        !self.all_type_variables(&|param| param.name != name)
    }

    pub fn accepts_substitution(&self, substitutions: &HashMap<String, AcornType>) -> bool {
        self.accepts_substitution_in_scope(
            substitutions,
            &crate::proof_scope::ProofScope::default(),
        )
    }

    pub fn accepts_substitution_in_scope(
        &self,
        substitutions: &HashMap<String, AcornType>,
        scope: &crate::proof_scope::ProofScope,
    ) -> bool {
        self.all_types(&|ty| ty.accepts_substitution_in_scope(substitutions, scope))
    }

    /// Replace some parametric types with other types.
    pub fn instantiate(&self, params: &[(String, AcornType)]) -> AcornValue {
        match self {
            AcornValue::Variable(i, var_type) => {
                AcornValue::Variable(*i, var_type.instantiate(params))
            }
            AcornValue::Application(app) => AcornValue::Application(FunctionApplication {
                function: Box::new(app.function.instantiate(params)),
                args: app.args.iter().map(|x| x.instantiate(params)).collect(),
            }),
            AcornValue::Lambda(args, value) => AcornValue::Lambda(
                args.iter()
                    .map(|x| x.instantiate(params))
                    .collect::<Vec<_>>(),
                Box::new(value.instantiate(params)),
            ),
            AcornValue::ForAll(args, value) => AcornValue::ForAll(
                args.iter()
                    .map(|x| x.instantiate(params))
                    .collect::<Vec<_>>(),
                Box::new(value.instantiate(params)),
            ),
            AcornValue::Exists(args, value) => AcornValue::Exists(
                args.iter()
                    .map(|x| x.instantiate(params))
                    .collect::<Vec<_>>(),
                Box::new(value.instantiate(params)),
            ),
            AcornValue::Binary(op, left, right) => AcornValue::Binary(
                *op,
                Box::new(left.instantiate(params)),
                Box::new(right.instantiate(params)),
            ),
            AcornValue::IfThenElse(cond, if_value, else_value) => AcornValue::IfThenElse(
                Box::new(cond.instantiate(params)),
                Box::new(if_value.instantiate(params)),
                Box::new(else_value.instantiate(params)),
            ),
            AcornValue::Match(scrutinee, cases) => {
                let new_scrutinee = scrutinee.instantiate(params);
                let new_cases = cases
                    .iter()
                    .map(|(new_vars, pattern, result)| {
                        (
                            new_vars.iter().map(|t| t.instantiate(params)).collect(),
                            pattern.instantiate(params),
                            result.instantiate(params),
                        )
                    })
                    .collect();
                AcornValue::Match(Box::new(new_scrutinee), new_cases)
            }
            AcornValue::Not(x) => AcornValue::Not(Box::new(x.instantiate(params))),
            AcornValue::Constant(c) => AcornValue::Constant(c.instantiate(params)),
            AcornValue::Bool(_) => self.clone(),
        }
    }

    /// parametrize should only be called on concrete types.
    /// It replaces every data type with the given module and name with a type parameter.
    pub fn parametrize(&self, module: ModuleId, type_names: &[String]) -> AcornValue {
        match self {
            AcornValue::Variable(i, var_type) => {
                AcornValue::Variable(*i, var_type.parametrize(module, type_names))
            }
            AcornValue::Application(app) => AcornValue::Application(FunctionApplication {
                function: Box::new(app.function.parametrize(module, type_names)),
                args: app
                    .args
                    .iter()
                    .map(|x| x.parametrize(module, type_names))
                    .collect(),
            }),
            AcornValue::Lambda(args, value) => AcornValue::Lambda(
                args.iter()
                    .map(|x| x.parametrize(module, type_names))
                    .collect(),
                Box::new(value.parametrize(module, type_names)),
            ),
            AcornValue::ForAll(args, value) => AcornValue::ForAll(
                args.iter()
                    .map(|x| x.parametrize(module, type_names))
                    .collect(),
                Box::new(value.parametrize(module, type_names)),
            ),
            AcornValue::Exists(args, value) => AcornValue::Exists(
                args.iter()
                    .map(|x| x.parametrize(module, type_names))
                    .collect(),
                Box::new(value.parametrize(module, type_names)),
            ),
            AcornValue::Binary(op, left, right) => AcornValue::Binary(
                *op,
                Box::new(left.parametrize(module, type_names)),
                Box::new(right.parametrize(module, type_names)),
            ),
            AcornValue::IfThenElse(cond, if_value, else_value) => AcornValue::IfThenElse(
                Box::new(cond.parametrize(module, type_names)),
                Box::new(if_value.parametrize(module, type_names)),
                Box::new(else_value.parametrize(module, type_names)),
            ),
            AcornValue::Match(scrutinee, cases) => {
                let new_scrutinee = scrutinee.parametrize(module, type_names);
                let new_cases = cases
                    .iter()
                    .map(|(new_vars, pattern, result)| {
                        (
                            new_vars
                                .iter()
                                .map(|t| t.parametrize(module, type_names))
                                .collect(),
                            pattern.parametrize(module, type_names),
                            result.parametrize(module, type_names),
                        )
                    })
                    .collect();
                AcornValue::Match(Box::new(new_scrutinee), new_cases)
            }
            AcornValue::Not(x) => AcornValue::Not(Box::new(x.parametrize(module, type_names))),
            AcornValue::Constant(c) => {
                AcornValue::Constant(c.map_types(|t| t.parametrize(module, type_names)))
            }
            AcornValue::Bool(_) => self.clone(),
        }
    }

    /// Whether this value contains type variables or pending generic metadata.
    pub fn is_generic(&self) -> bool {
        match self {
            AcornValue::Variable(_, t) => t.is_generic(),
            AcornValue::Application(app) => {
                app.function.is_generic() || app.args.iter().any(|x| x.is_generic())
            }
            AcornValue::Lambda(args, value)
            | AcornValue::ForAll(args, value)
            | AcornValue::Exists(args, value) => {
                args.iter().any(|x| x.is_generic()) || value.is_generic()
            }
            AcornValue::Binary(_, left, right) => left.is_generic() || right.is_generic(),
            AcornValue::IfThenElse(cond, if_value, else_value) => {
                cond.is_generic() || if_value.is_generic() || else_value.is_generic()
            }
            AcornValue::Not(x) => x.is_generic(),
            AcornValue::Constant(c) => c.is_generic(),
            AcornValue::Bool(_) => false,
            AcornValue::Match(scrutinee, cases) => {
                scrutinee.is_generic()
                    || cases.iter().any(|(new_vars, pattern, result)| {
                        new_vars.iter().any(AcornType::is_generic)
                            || pattern.is_generic()
                            || result.is_generic()
                    })
            }
        }
    }

    /// Whether any annotation or nested value contains an arbitrary type.
    pub fn has_arbitrary(&self) -> bool {
        match self {
            AcornValue::Variable(_, t) => t.has_arbitrary(),
            AcornValue::Application(app) => {
                app.function.has_arbitrary() || app.args.iter().any(|x| x.has_arbitrary())
            }
            AcornValue::Lambda(args, value)
            | AcornValue::ForAll(args, value)
            | AcornValue::Exists(args, value) => {
                args.iter().any(|x| x.has_arbitrary()) || value.has_arbitrary()
            }
            AcornValue::Binary(_, left, right) => left.has_arbitrary() || right.has_arbitrary(),
            AcornValue::IfThenElse(cond, if_value, else_value) => {
                cond.has_arbitrary() || if_value.has_arbitrary() || else_value.has_arbitrary()
            }
            AcornValue::Not(x) => x.has_arbitrary(),
            AcornValue::Constant(c) => c.has_arbitrary(),
            AcornValue::Bool(_) => false,
            AcornValue::Match(scrutinee, cases) => {
                scrutinee.has_arbitrary()
                    || cases.iter().any(|(new_vars, pattern, result)| {
                        new_vars.iter().any(AcornType::has_arbitrary)
                            || pattern.has_arbitrary()
                            || result.has_arbitrary()
                    })
            }
        }
    }

    pub fn has_generic(&self) -> bool {
        self.is_generic()
    }

    /// Visit the types of a resolved value, including phantom parameters.
    /// This includes types of variables, constants, and the result types of function applications.
    pub fn for_each_type(&self, f: &mut impl FnMut(&AcornType)) {
        match self {
            AcornValue::Variable(_, var_type) => f(var_type),
            AcornValue::Application(app) => {
                app.function.for_each_type(f);
                for arg in &app.args {
                    arg.for_each_type(f);
                }
                let app_type = app.get_type();
                f(&app_type);
            }
            AcornValue::Lambda(arg_types, value) => {
                for arg_type in arg_types {
                    f(arg_type);
                }
                value.for_each_type(f);
            }
            AcornValue::ForAll(quant_types, value) | AcornValue::Exists(quant_types, value) => {
                for quant_type in quant_types {
                    f(quant_type);
                }
                value.for_each_type(f);
            }
            AcornValue::Binary(_, left, right) => {
                left.for_each_type(f);
                right.for_each_type(f);
            }
            AcornValue::IfThenElse(cond, if_value, else_value) => {
                cond.for_each_type(f);
                if_value.for_each_type(f);
                else_value.for_each_type(f);
            }
            AcornValue::Match(scrutinee, cases) => {
                scrutinee.for_each_type(f);
                for (new_vars, pattern, result) in cases {
                    for var_type in new_vars {
                        f(var_type);
                    }
                    pattern.for_each_type(f);
                    result.for_each_type(f);
                }
            }
            AcornValue::Not(x) => x.for_each_type(f),
            AcornValue::Constant(c) => {
                f(&c.instance_type);
                for ty in &c.params {
                    f(ty);
                }
            }
            AcornValue::Bool(_) => {}
        }
    }

    /// Apply a function to each constant in this value.
    pub fn for_each_constant(&self, f: &mut impl FnMut(&ConstantInstance)) {
        match self {
            AcornValue::Variable(_, _) | AcornValue::Bool(_) => {}
            AcornValue::Application(app) => {
                app.function.for_each_constant(f);
                for arg in &app.args {
                    arg.for_each_constant(f);
                }
            }
            AcornValue::Lambda(_, value)
            | AcornValue::ForAll(_, value)
            | AcornValue::Exists(_, value) => value.for_each_constant(f),
            AcornValue::Binary(_, left, right) => {
                left.for_each_constant(f);
                right.for_each_constant(f);
            }
            AcornValue::IfThenElse(cond, if_value, else_value) => {
                cond.for_each_constant(f);
                if_value.for_each_constant(f);
                else_value.for_each_constant(f);
            }
            AcornValue::Match(scrutinee, cases) => {
                scrutinee.for_each_constant(f);
                for (_, pattern, result) in cases {
                    pattern.for_each_constant(f);
                    result.for_each_constant(f);
                }
            }
            AcornValue::Not(x) => x.for_each_constant(f),
            AcornValue::Constant(c) => f(c),
        }
    }

    /// Collect complete resolved instances selected by the caller.
    pub fn find_constants(
        &self,
        filter: &impl Fn(&ConstantInstance) -> bool,
        output: &mut Vec<ConstantInstance>,
    ) {
        self.for_each_constant(&mut |c| {
            if filter(c) {
                output.push(c.clone());
            }
        });
    }

    /// Converts type variables in this value to fixed arbitrary types.
    pub fn to_arbitrary(&self) -> AcornValue {
        match self {
            AcornValue::Variable(i, var_type) => AcornValue::Variable(*i, var_type.to_arbitrary()),
            AcornValue::Application(app) => AcornValue::Application(FunctionApplication {
                function: Box::new(app.function.to_arbitrary()),
                args: app.args.iter().map(|x| x.to_arbitrary()).collect(),
            }),
            AcornValue::Lambda(args, value) => AcornValue::Lambda(
                args.iter().map(|x| x.to_arbitrary()).collect(),
                Box::new(value.to_arbitrary()),
            ),
            AcornValue::ForAll(args, value) => AcornValue::ForAll(
                args.iter().map(|x| x.to_arbitrary()).collect(),
                Box::new(value.to_arbitrary()),
            ),
            AcornValue::Exists(args, value) => AcornValue::Exists(
                args.iter().map(|x| x.to_arbitrary()).collect(),
                Box::new(value.to_arbitrary()),
            ),
            AcornValue::Binary(op, left, right) => AcornValue::Binary(
                *op,
                Box::new(left.to_arbitrary()),
                Box::new(right.to_arbitrary()),
            ),
            AcornValue::IfThenElse(cond, if_value, else_value) => AcornValue::IfThenElse(
                Box::new(cond.to_arbitrary()),
                Box::new(if_value.to_arbitrary()),
                Box::new(else_value.to_arbitrary()),
            ),
            AcornValue::Match(scrutinee, cases) => {
                let new_scrutinee = scrutinee.to_arbitrary();
                let new_cases = cases
                    .iter()
                    .map(|(new_vars, pattern, result)| {
                        (
                            new_vars.iter().map(|t| t.to_arbitrary()).collect(),
                            pattern.to_arbitrary(),
                            result.to_arbitrary(),
                        )
                    })
                    .collect();
                AcornValue::Match(Box::new(new_scrutinee), new_cases)
            }
            AcornValue::Not(x) => AcornValue::Not(Box::new(x.to_arbitrary())),
            AcornValue::Constant(c) => AcornValue::Constant(c.map_types(AcornType::to_arbitrary)),
            AcornValue::Bool(_) => self.clone(),
        }
    }

    /// Convert selected complete descriptors in every annotation, including match binders.
    pub fn genericize(&self, params: &[TypeParam]) -> AcornValue {
        self.genericize_selected(Some(params))
    }

    /// Convert every arbitrary annotation, including constant actuals and match binders.
    pub fn to_generic(&self) -> AcornValue {
        self.genericize_selected(None)
    }

    fn genericize_selected(&self, params: Option<&[TypeParam]>) -> AcornValue {
        match self {
            AcornValue::Variable(i, var_type) => {
                AcornValue::Variable(*i, var_type.genericize_selected(params))
            }
            AcornValue::Application(app) => AcornValue::Application(FunctionApplication {
                function: Box::new(app.function.genericize_selected(params)),
                args: app
                    .args
                    .iter()
                    .map(|x| x.genericize_selected(params))
                    .collect(),
            }),
            AcornValue::Lambda(args, value) => AcornValue::Lambda(
                args.iter().map(|x| x.genericize_selected(params)).collect(),
                Box::new(value.genericize_selected(params)),
            ),
            AcornValue::ForAll(args, value) => AcornValue::ForAll(
                args.iter().map(|x| x.genericize_selected(params)).collect(),
                Box::new(value.genericize_selected(params)),
            ),
            AcornValue::Exists(args, value) => AcornValue::Exists(
                args.iter().map(|x| x.genericize_selected(params)).collect(),
                Box::new(value.genericize_selected(params)),
            ),
            AcornValue::Binary(op, left, right) => AcornValue::Binary(
                *op,
                Box::new(left.genericize_selected(params)),
                Box::new(right.genericize_selected(params)),
            ),
            AcornValue::IfThenElse(cond, if_value, else_value) => AcornValue::IfThenElse(
                Box::new(cond.genericize_selected(params)),
                Box::new(if_value.genericize_selected(params)),
                Box::new(else_value.genericize_selected(params)),
            ),
            AcornValue::Match(scrutinee, cases) => {
                let new_scrutinee = scrutinee.genericize_selected(params);
                let new_cases = cases
                    .iter()
                    .map(|(new_vars, pattern, result)| {
                        (
                            new_vars
                                .iter()
                                .map(|t| t.genericize_selected(params))
                                .collect(),
                            pattern.genericize_selected(params),
                            result.genericize_selected(params),
                        )
                    })
                    .collect();
                AcornValue::Match(Box::new(new_scrutinee), new_cases)
            }
            AcornValue::Not(x) => AcornValue::Not(Box::new(x.genericize_selected(params))),
            AcornValue::Constant(c) => AcornValue::Constant(c.genericize_selected(params)),
            AcornValue::Bool(_) => self.clone(),
        }
    }

    /// Negates a goal proposition and separates it into the types of its assumptions.
    /// (hypothetical, counterfactual)
    /// Hypotheticals are assumed to be true in a "by" block when proving something, in the
    /// sense that you can write more statements that depend on the hypotheticals.
    /// Counterfactuals are used by the prover to find a contradiction, but cannot be used
    /// in the direct reasoning of the code.
    pub fn negate_goal(self) -> (Option<AcornValue>, AcornValue) {
        match self {
            AcornValue::Binary(BinaryOp::Implies, left, right) => (Some(*left), right.negate()),
            _ => (None, self.negate()),
        }
    }

    /// Combine a bunch of values with the given binary operator.
    pub fn reduce(op: BinaryOp, args: Vec<AcornValue>) -> AcornValue {
        if args.is_empty() {
            panic!("cannot reduce with no arguments");
        }

        let mut answer = None;
        for arg in args {
            if let Some(a) = answer {
                answer = Some(AcornValue::Binary(op, Box::new(a), Box::new(arg)));
            } else {
                answer = Some(arg);
            }
        }
        answer.unwrap()
    }

    /// Borrow a constant's member name for receiver-style syntax.
    pub fn as_attribute(&self, receiver: &AcornType) -> Option<&str> {
        match self {
            Self::Constant(c) => c.as_attribute(receiver),
            _ => None,
        }
    }

    /// Compatibility lookup for members of concrete data types.
    pub fn is_member(&self, class: &AcornType) -> Option<String> {
        if !matches!(class, AcornType::Data(..)) {
            return None;
        }
        self.as_attribute(class).map(str::to_owned)
    }

    /// Borrow the complete canonical identity of a constant, including its class owner.
    pub fn constant_name(&self) -> Option<&GlobalName> {
        match self {
            Self::Constant(c) => Some(c.global_name()),
            _ => None,
        }
    }

    /// Peel applications without copying their arguments or changing the checked head.
    pub(crate) fn unapply(&self) -> &Self {
        let mut value = self;
        while let Self::Application(app) = value {
            value = &app.function;
        }
        value
    }

    /// Borrow the identity only when the constant has no type arguments.
    pub fn simple_constant_name(&self) -> Option<&GlobalName> {
        match self {
            Self::Constant(c) if c.params.is_empty() => Some(c.global_name()),
            _ => None,
        }
    }

    /// Borrow the canonical identity of a directly applied constant function.
    pub fn named_function_name(&self) -> Option<&GlobalName> {
        match self {
            Self::Application(app) => app.function.constant_name(),
            _ => None,
        }
    }

    /// Compatibility display accessor; use `constant_name` for semantic identity.
    pub fn as_name(&self) -> Option<(ModuleId, String)> {
        self.constant_name()
            .map(|name| (name.module_id, name.local_name.to_string()))
    }

    /// Compatibility display accessor; use `named_function_name` for identity.
    pub fn is_named_function_call(&self) -> Option<(ModuleId, String)> {
        self.named_function_name()
            .map(|name| (name.module_id, name.local_name.to_string()))
    }

    /// Compatibility display accessor; use `simple_constant_name` for identity.
    pub fn as_simple_constant(&self) -> Option<(ModuleId, String)> {
        self.simple_constant_name()
            .map(|name| (name.module_id, name.local_name.to_string()))
    }
}
