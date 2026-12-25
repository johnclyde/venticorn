// Modified for Venticorn: parse unsupported syntax without panicking.
use pretty::{Arena, DocAllocator, DocBuilder};
use std::{collections::VecDeque, fmt};

use tower_lsp::lsp_types::Range;

use crate::compilation::{CompilationError, ErrorSource, Result};
use crate::token::{Token, TokenIter, TokenType};

// There are two sorts of expressions.
// Value expressions, like:
//    1 + 2
// Type expressions, like:
//    (int, bool) -> bool
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
enum ExpressionType {
    Value,
    Type,
}

// An Expression represents the basic structuring of tokens into a syntax tree.
// The expression does not typecheck and enforce semantics; it's just parsing into a tree.
#[derive(Debug)]
pub enum Expression {
    // A singleton expression is one that consists of just a single token.
    // This includes true, false, numeric literals, and "axiom".
    Singleton(Token),

    // A unary operator applied to another expression.
    Unary(Token, Box<Expression>),

    // An infix binary operator, with the left and right expressions.
    Binary(Box<Expression>, Token, Box<Expression>),

    /// A head followed by either value arguments or explicit type arguments.
    /// The delimiter distinguishes a call from a specialization.
    Apply(Box<Expression>, Box<Expression>),

    /// Keep both delimiters so type arguments and value arguments remain distinct.
    Grouping(Token, Box<Expression>, Token),

    // A binder is an expression that binds variables, like a forall/exists/function.
    // The first token is the binder keyword, like "forall".
    // The declarations are the argument list, like "(x: Nat, y: Nat)".
    // The expression is the body block.
    // The last token is the closing brace.
    Binder(Token, Vec<Declaration>, Box<Expression>, Token),

    // Without an else block, a Boolean conditional denotes implication.
    // The first token is the "if" keyword.
    // The first expression is the condition.
    // The second expression is the "if" block.
    // The third expression is the optional "else" block.
    // The last token is the closing brace.
    IfThenElse(
        Token,
        Box<Expression>,
        Box<Expression>,
        Option<Box<Expression>>,
        Token,
    ),

    // The first token is the "match" keyword.
    // The first expression is the "scrutinee", which we are matching.
    // The pairs indicate exhaustive and mutually exclusive cases for matching the scrutinee, which
    // must have an inductive type.
    // For the pair (exp1, exp2) where exp1 matches the scrutinee, the value of our expression is exp2.
    // The last token is the closing brace.
    Match(Token, Box<Expression>, Vec<(Expression, Expression)>, Token),
}

pub(crate) type Layout<'a> = DocBuilder<'a, Arena<'a>>;

#[derive(Clone, Copy)]
enum ExpressionLayout {
    Flat,
    Statement,
    Adaptive,
}

impl Expression {
    // Keep block structure explicit when nested inside a statement.
    pub(crate) fn layout<'a>(&'a self, a: &'a Arena<'a>) -> Layout<'a> {
        self.layout_for(a, ExpressionLayout::Statement)
    }

    fn layout_for<'a>(&'a self, a: &'a Arena<'a>, mode: ExpressionLayout) -> Layout<'a> {
        let line = || match mode {
            ExpressionLayout::Flat => a.space(),
            ExpressionLayout::Statement => a.hardline(),
            ExpressionLayout::Adaptive => a.line(),
        };
        let block = |body: &'a Expression| {
            a.text(" {")
                .append(line().append(body.layout_for(a, mode)).nest(4))
                .append(line())
                .append("}")
        };
        let doc = match self {
            Self::Binder(token, args, body, _) => a
                .text(token.text())
                .append(Declaration::arguments(a, args))
                .append(block(body)),
            Self::IfThenElse(_, cond, yes, no, _) => {
                let head = a
                    .text("if ")
                    .append(cond.layout_for(a, mode))
                    .append(block(yes));
                if let Some(no) = no {
                    head.append(" else").append(block(no))
                } else {
                    head
                }
            }
            Self::Match(_, scrutinee, cases, _) => {
                let mut inner = a.nil();
                for (pattern, body) in cases {
                    inner = inner
                        .append(line())
                        .append(pattern.layout_for(a, mode))
                        .append(block(body));
                }
                a.text("match ")
                    .append(scrutinee.layout_for(a, mode))
                    .append(" {")
                    .append(inner.nest(4))
                    .append(line())
                    .append("}")
            }
            Self::Singleton(token) => a.text(token.text()),
            Self::Unary(token, sub) if token.token_type.is_postfix() => {
                sub.layout_for(a, mode).append(token.text())
            }
            Self::Unary(token, sub) => a
                .text(token.text())
                .append(if token.token_type == TokenType::Minus {
                    ""
                } else {
                    " "
                })
                .append(sub.layout_for(a, mode)),
            Self::Binary(left, token, right)
                if token.token_type == TokenType::Or && !matches!(mode, ExpressionLayout::Flat) =>
            {
                left.layout_for(a, mode)
                    .append(" or")
                    .append(a.line())
                    .append(right.layout_for(a, mode))
                    .group()
            }
            Self::Binary(left, token, right) => left
                .layout_for(a, mode)
                .append(if token.token_type.left_space() {
                    " "
                } else {
                    ""
                })
                .append(token.text())
                .append(if token.token_type.right_space() {
                    " "
                } else {
                    ""
                })
                .append(right.layout_for(a, mode)),
            Self::Apply(left, right) => left.layout_for(a, mode).append(right.layout_for(a, mode)),
            Self::Grouping(left, expr, right) => a
                .text(left.text())
                .append(expr.layout_for(a, mode))
                .append(right.text()),
        };
        if matches!(mode, ExpressionLayout::Adaptive) {
            doc.group()
        } else {
            doc
        }
    }

    /// Render at a preferred column width, allowing braced bodies to break.
    pub fn format_with_width(&self, width: usize) -> String {
        let a = Arena::new();
        let mut out = String::new();
        self.layout_for(&a, ExpressionLayout::Adaptive)
            .render_fmt(width, &mut out)
            .expect("writing to a String");
        out
    }
}

impl fmt::Display for Expression {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let a = Arena::new();
        self.layout_for(&a, ExpressionLayout::Flat)
            .render_fmt(usize::MAX, f)
    }
}

impl ErrorSource for Expression {
    fn error(&self, message: &str) -> CompilationError {
        CompilationError::new(self.first_token(), self.last_token(), message)
    }
}

// A single variable declaration, like "p: bool".
#[derive(Debug)]
pub enum Declaration {
    // (name token, type expression)
    Typed(Token, Expression),

    // Just the token 'self'.
    SelfToken(Token),
}

impl fmt::Display for Declaration {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Declaration::Typed(name_token, type_expr) => {
                write!(f, "{}: {}", name_token, type_expr)
            }
            Declaration::SelfToken(token) => write!(f, "{}", token),
        }
    }
}

impl Declaration {
    pub(crate) fn arguments<'a>(a: &'a Arena<'a>, args: &[Self]) -> Layout<'a> {
        if args.is_empty() {
            return a.nil();
        }
        a.text("(")
            .append(a.intersperse(args.iter().map(|arg| a.as_string(arg)), ", "))
            .append(")")
    }

    pub fn token(&self) -> &Token {
        match self {
            Declaration::Typed(token, _) => token,
            Declaration::SelfToken(token) => token,
        }
    }

    // Parses an expression that should contain a single declaration.
    // This rejects numerals.
    pub fn parse(tokens: &mut TokenIter, terminator: Terminator) -> Result<(Declaration, Token)> {
        let name_token = tokens.expect_variable_name(false)?;
        if name_token.text() == "self" {
            let token = tokens.expect_token()?;
            if token.token_type == TokenType::Colon {
                return Err(token.error("no type is needed after 'self'"));
            }
            if !terminator.matches(&token.token_type) {
                return Err(
                    token.error(&format!("expected {} but found \"{}\"", terminator, token))
                );
            }
            return Ok((Declaration::SelfToken(name_token.clone()), token));
        }
        tokens.expect_type(TokenType::Colon)?;
        let (type_expr, token) = Expression::parse_type(tokens, terminator)?;

        Ok((Declaration::Typed(name_token, type_expr), token))
    }

    // Parses a declaration list, after the opening left parenthesis has already been consumed.
    // Consumes a closing right paren.
    // Returns the declarations.
    pub fn parse_list(tokens: &mut TokenIter) -> Result<Vec<Declaration>> {
        let mut declarations = Vec::new();
        loop {
            let (declaration, last_token) = Declaration::parse(
                tokens,
                Terminator::Or(TokenType::Comma, TokenType::RightParen),
            )?;
            declarations.push(declaration);
            if last_token.token_type == TokenType::RightParen {
                return Ok(declarations);
            }
            tokens.skip_newlines();
        }
    }
}

// A declaration parameter retains its name and optional class expression separately.
#[derive(Debug)]
pub struct TypeParamExpr {
    pub name: Token,
    /// Only attribute headers admit a closed type application here.
    pub(crate) application: Option<Expression>,
    pub typeclass: Option<Expression>,
}

impl fmt::Display for TypeParamExpr {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        if let Some(expr) = &self.application {
            return write!(f, "{expr}");
        }
        write!(f, "{}", self.name)?;
        if let Some(class) = &self.typeclass {
            write!(f, ": {}", class)?;
        }
        Ok(())
    }
}

impl ErrorSource for TypeParamExpr {
    fn error(&self, message: &str) -> CompilationError {
        self.name.error(message)
    }
}

impl TypeParamExpr {
    pub fn parse_list(tokens: &mut TokenIter) -> Result<Vec<Self>> {
        Self::parse_args(tokens, false)
    }

    pub(crate) fn parse_args(tokens: &mut TokenIter, receiver: bool) -> Result<Vec<Self>> {
        let Some(close) = tokens.peek_type().and_then(TokenType::type_argument_end) else {
            return Ok(vec![]);
        };
        tokens.next();
        let mut params = vec![];
        loop {
            let name = tokens.expect_type(TokenType::Identifier)?;
            let application = if receiver && tokens.peek_type() == Some(TokenType::LeftBracket) {
                let left = tokens.next().unwrap();
                let (inner, right) =
                    Expression::parse_type(tokens, Terminator::Is(TokenType::RightBracket))?;
                let group = Expression::Grouping(left, Box::new(inner), right);
                Some(Expression::Apply(
                    Box::new(Expression::Singleton(name.clone())),
                    Box::new(group),
                ))
            } else {
                None
            };
            let terminator = tokens.expect_token()?;
            let (typeclass, terminator) = if terminator.token_type == TokenType::Colon {
                let (class, terminator) =
                    Expression::parse_type(tokens, Terminator::Or(TokenType::Comma, close))?;
                (Some(class), terminator)
            } else {
                (None, terminator)
            };
            params.push(Self {
                name,
                typeclass,
                application,
            });
            match terminator.token_type {
                end if end == close => return Ok(params),
                TokenType::Comma => {}
                _ => {
                    return Err(terminator
                        .error("expected a comma or matching delimiter in type parameters"))
                }
            }
        }
    }

    // Until the evaluator accepts class bounds, never silently discard a parsed bound.
    pub fn unconstrained_tokens(params: &[Self]) -> Result<Vec<Token>> {
        params
            .iter()
            .map(|param| {
                if let Some(class) = &param.typeclass {
                    Err(class.error("typeclass bounds are not supported yet"))
                } else {
                    Ok(param.name.clone())
                }
            })
            .collect()
    }
}

// We use terminators to tell the expression parser when it is allowed to stop.
// This exists to make error messages more readable.
pub enum Terminator {
    Is(TokenType),
    Or(TokenType, TokenType),
}

impl fmt::Display for Terminator {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Terminator::Is(t) => write!(f, "{}", t.describe()),
            Terminator::Or(t1, t2) => write!(f, "{} or {}", t1.describe(), t2.describe()),
        }
    }
}

impl Terminator {
    fn matches(&self, t: &TokenType) -> bool {
        match self {
            Terminator::Is(t1) => t == t1,
            Terminator::Or(t1, t2) => t == t1 || t == t2,
        }
    }
}

impl Expression {
    pub fn first_token(&self) -> &Token {
        match self {
            Expression::Singleton(token) => token,
            Expression::Unary(token, sub) if token.token_type.is_postfix() => sub.first_token(),
            Expression::Unary(token, _) => token,
            Expression::Binary(left, _, _) => left.first_token(),
            Expression::Apply(left, _) => left.first_token(),
            Expression::Grouping(left_paren, _, _) => left_paren,
            Expression::Binder(token, _, _, _) => token,
            Expression::IfThenElse(token, _, _, _, _) => token,
            Expression::Match(token, _, _, _) => token,
        }
    }

    pub fn last_token(&self) -> &Token {
        match self {
            Expression::Singleton(token) => token,
            Expression::Unary(token, _) if token.token_type.is_postfix() => token,
            Expression::Unary(_, subexpression) => subexpression.last_token(),
            Expression::Binary(_, _, right) => right.last_token(),
            Expression::Apply(_, right) => right.last_token(),
            Expression::Grouping(_, _, right_paren) => right_paren,
            Expression::Binder(_, _, _, right_brace) => right_brace,
            Expression::IfThenElse(_, _, _, _, right_brace) => right_brace,
            Expression::Match(_, _, _, right_brace) => right_brace,
        }
    }

    pub fn is_axiom(&self) -> bool {
        match self {
            Expression::Singleton(token) => token.token_type == TokenType::Axiom,
            _ => false,
        }
    }

    pub fn print_one_level(&self) {
        match self {
            Expression::Singleton(token) => {
                println!("Singleton:");
                println!("  token: {}", token);
            }
            Expression::Unary(token, subexpression) => {
                println!("Unary:");
                println!("  token: {}", token);
                println!("  subexpression: {}", subexpression);
            }
            Expression::Binary(left, token, right) => {
                println!("Binary:");
                println!("  token: {}", token);
                println!("  left: {}", left);
                println!("  right: {}", right);
            }
            Expression::Apply(left, right) => {
                println!("Apply:");
                println!("  left: {}", left);
                println!("  right: {}", right);
            }
            Expression::Grouping(_, e, _) => {
                println!("Grouping:");
                println!("  subexpression: {}", e);
            }
            Expression::Binder(token, args, sub, _) => {
                println!("Binder:");
                println!("  token: {}", token);
                println!("  args: {:?}", args);
                println!("  subexpression: {}", sub);
            }
            Expression::IfThenElse(token, cond, if_block, else_block, _) => {
                println!("IfThenElse:");
                println!("  token: {}", token);
                println!("  cond: {}", cond);
                println!("  if: {}", if_block);
                if let Some(other) = else_block {
                    println!("  else: {}", other);
                }
            }
            Expression::Match(token, scrutinee, cases, _) => {
                println!("Match:");
                println!("  token: {}", token);
                println!("  scrutinee: {}", scrutinee);
                for (pat, exp) in cases {
                    println!("  case: {} => {}", pat, exp);
                }
            }
        }
    }

    // For code generation. Will not point to a token in any larger document
    pub fn generate_identifier(s: &str) -> Expression {
        Expression::Singleton(TokenType::Identifier.new_token(s))
    }

    /// Qualify an identifier with an existing expression.
    pub(crate) fn add_dot_str(self, name: &str) -> Self {
        Self::generate_dot(self, Self::generate_identifier(name))
    }

    pub(crate) fn library_module(path: &str) -> Self {
        let mut parts = path.split('.');
        let first = parts.next().expect("a module path has a first segment");
        let module = parts.fold(Self::generate_identifier(first), Self::add_dot_str);
        Self::Apply(
            Box::new(Self::Singleton(TokenType::Lib.generate())),
            Box::new(Self::generate_grouping(vec![module])),
        )
    }

    pub fn generate_identifier_chain(parts: &[&str]) -> Expression {
        let mut answer = Expression::generate_identifier(parts[0]);
        for part in &parts[1..] {
            answer = answer.add_dot_str(part);
        }
        answer
    }

    fn generate_delimited(exprs: Vec<Expression>, left: TokenType, right: TokenType) -> Expression {
        let mut expressions = exprs.into_iter();
        let mut answer = expressions
            .next()
            .expect("a grouping requires an expression");
        for expression in expressions {
            answer = Expression::Binary(
                Box::new(answer),
                TokenType::Comma.generate(),
                Box::new(expression),
            );
        }
        Expression::Grouping(left.generate(), Box::new(answer), right.generate())
    }

    // Generates a comma-separated grouping in parentheses.
    pub fn generate_grouping(exprs: Vec<Expression>) -> Expression {
        Self::generate_delimited(exprs, TokenType::LeftParen, TokenType::RightParen)
    }

    /// Type arguments specialize a head without supplying value arguments.
    pub fn is_type_argument_list(&self) -> bool {
        matches!(self, Expression::Grouping(left, _, _) if left.token_type.type_argument_end().is_some())
    }

    // Generates a complete ordered type-argument list.
    pub fn generate_type_arguments(exprs: Vec<Expression>) -> Expression {
        Self::generate_delimited(exprs, TokenType::LeftBracket, TokenType::RightBracket)
    }

    // Generates unary notation without changing the operand's grouping.
    pub fn generate_unary(op: TokenType, mut operand: Expression) -> Expression {
        if operand.top_level_precedence() < op.unary_precedence() {
            operand = Expression::generate_grouping(vec![operand]);
        }
        Expression::Unary(op.generate(), Box::new(operand))
    }

    // Generates a binary expression, parenthesizing if necessary according to precedence.
    pub fn generate_binary(
        mut left: Expression,
        op: TokenType,
        mut right: Expression,
    ) -> Expression {
        if left.top_level_precedence() < op.binary_precedence() {
            left = Expression::Grouping(
                TokenType::LeftParen.generate(),
                Box::new(left),
                TokenType::RightParen.generate(),
            );
        }
        if right.top_level_precedence() <= op.binary_precedence() {
            right = Expression::Grouping(
                TokenType::LeftParen.generate(),
                Box::new(right),
                TokenType::RightParen.generate(),
            );
        }
        Expression::Binary(Box::new(left), op.generate(), Box::new(right))
    }

    pub fn generate_dot(left: Expression, right: Expression) -> Expression {
        Expression::Binary(Box::new(left), TokenType::Dot.generate(), Box::new(right))
    }

    // Converts this expression to a numeric digit, if possible.
    // Ignores the type.
    pub fn to_digit(&self) -> Option<char> {
        match self {
            Expression::Singleton(token) if token.token_type == TokenType::Numeral => {
                let text = token.text();
                if text.len() == 1 {
                    text.chars().next()
                } else {
                    None
                }
            }
            Expression::Binary(_, token, right) if token.token_type == TokenType::Dot => {
                right.to_digit()
            }
            _ => None,
        }
    }

    // Whether this is a number of any type.
    pub fn is_number(&self) -> bool {
        match self {
            Expression::Singleton(token) => token.token_type == TokenType::Numeral,
            Expression::Binary(_, token, right) if token.token_type == TokenType::Dot => {
                right.is_number()
            }
            _ => false,
        }
    }

    // Appends a digit.
    // 'initial' must be a number.
    pub fn generate_number(initial: Expression, digit: char) -> Expression {
        match initial {
            Expression::Singleton(token) => {
                let mut text = token.text().to_string();
                text.push(digit);
                Expression::Singleton(TokenType::Numeral.new_token(&text))
            }
            Expression::Binary(left, token, right) if token.token_type == TokenType::Dot => {
                let new_right = Expression::generate_number(*right, digit);
                Expression::Binary(left, token, Box::new(new_right))
            }
            _ => panic!("expected a number"),
        }
    }

    // The precedence this expression needs at the top level.
    // We assume this is a value rather than a type.
    pub fn top_level_precedence(&self) -> i8 {
        match self {
            Expression::Singleton(_)
            | Expression::Grouping(..)
            | Expression::Binder(..)
            | Expression::IfThenElse(..)
            | Expression::Match(..) => {
                // These expressions never need to be parenthesized.
                i8::MAX
            }
            Expression::Unary(token, _) => token.unary_precedence(),
            Expression::Binary(_, token, _) => token.binary_precedence(),
            Expression::Apply(..) => TokenType::Dot.binary_precedence(),
        }
    }

    // If this expression is of the form "premise -> conclusion", return the premise.
    pub fn premise(&self) -> Option<&Expression> {
        match self {
            Expression::Grouping(_, e, _) => e.premise(),
            Expression::Binary(left, token, _) => {
                if matches!(token.token_type, TokenType::RightArrow | TokenType::Implies) {
                    Some(left)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub fn range(&self) -> Range {
        Range {
            start: self.first_token().start_pos(),
            end: self.last_token().end_pos(),
        }
    }

    // Flattens an expression like "1, 2, 3"
    pub fn flatten_comma_separated_list(&self) -> Vec<&Expression> {
        match self {
            Expression::Binary(left, token, right) => {
                if token.token_type == TokenType::Comma {
                    let mut args = left.flatten_comma_separated_list();
                    args.append(&mut right.flatten_comma_separated_list());
                    args
                } else {
                    vec![&self]
                }
            }
            _ => vec![&self],
        }
    }

    // Flattens an expression like "(1, 2, 3)"
    // If allow_singleton is true, then something like "1" also counts as a list.
    // If allow_singleton is false, a list of length 1 must be parenthesized like "(1)".
    pub fn flatten_list(&self, allow_singleton: bool) -> Result<Vec<&Expression>> {
        match self {
            Expression::Grouping(_, e, _) => Ok(e.flatten_comma_separated_list()),
            e => {
                if !allow_singleton {
                    Err(self.error(&format!("expected a grouped list but found: {}", self)))
                } else {
                    Ok(vec![e])
                }
            }
        }
    }

    // Parses a single expression from the provided tokens.
    // termination determines what tokens are allowed to be the terminator.
    // Consumes the terminating token and returns it.
    fn parse(
        tokens: &mut TokenIter,
        expected_type: ExpressionType,
        termination: Terminator,
    ) -> Result<(Expression, Token)> {
        let (partials, terminator) = parse_partial_expressions(tokens, expected_type, termination)?;
        check_partial_expressions(&partials)?;
        let expression = combine_partial_expressions(partials, expected_type, &terminator)?;
        Ok((expression, terminator))
    }

    // Parse an expression that should represent a value.
    // Consumes the terminating token and returns it.
    pub fn parse_value(
        tokens: &mut TokenIter,
        terminator: Terminator,
    ) -> Result<(Expression, Token)> {
        Expression::parse(tokens, ExpressionType::Value, terminator)
    }

    // Parse an expression that should represent a type, or part of a type.
    // Consumes the terminating token and returns it.
    pub fn parse_type(
        tokens: &mut TokenIter,
        terminator: Terminator,
    ) -> Result<(Expression, Token)> {
        Expression::parse(tokens, ExpressionType::Type, terminator)
    }

    fn expect_parse(input: &str, expected_type: ExpressionType) -> Expression {
        let tokens = Token::scan(input);
        let mut tokens = TokenIter::new(tokens);
        match Expression::parse(
            &mut tokens,
            expected_type,
            Terminator::Is(TokenType::NewLine),
        ) {
            Ok((e, _)) => e,
            Err(e) => panic!("unexpected error parsing: {}", e),
        }
    }

    /// Parse one complete source expression. A proof line cannot hide a
    /// second statement after a newline.
    pub fn parse_value_string(input: &str) -> Result<Expression> {
        let mut tokens = TokenIter::new(Token::scan(input));
        let (value, _) = Self::parse_value(&mut tokens, Terminator::Is(TokenType::NewLine))?;
        while let Some(extra) = tokens.next() {
            if extra.token_type != TokenType::NewLine {
                return Err(extra.error("expected exactly one value expression"));
            }
        }
        Ok(value)
    }

    pub fn expect_value(input: &str) -> Expression {
        Expression::expect_parse(input, ExpressionType::Value)
    }
}

// When we have a sequence of precedence-based operators, we need to gather the whole
// sequence before combining them.
// The PartialExpressions are what we have before doing this combination.
// The precedence-based operators include unary operators, infix operators, and function application.
#[derive(Debug)]
enum PartialExpression {
    // Already a complete expression
    Expression(Expression),

    // Tokens that are only part of an expression
    Unary(Token),
    Postfix(Token),
    Binary(Token),

    // An implicit apply, like "f(x)". It's located between the f and the (x).
    ImplicitApply(Token),
}

impl fmt::Display for PartialExpression {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            PartialExpression::Expression(e) => write!(f, "{}", e),
            PartialExpression::Unary(token)
            | PartialExpression::Postfix(token)
            | PartialExpression::Binary(token) => {
                write!(f, "{}", token)
            }
            PartialExpression::ImplicitApply(_) => write!(f, "<apply>"),
        }
    }
}

impl ErrorSource for PartialExpression {
    fn error(&self, message: &str) -> CompilationError {
        match &self {
            PartialExpression::Expression(e) => e.error(message),
            PartialExpression::Unary(t)
            | PartialExpression::Postfix(t)
            | PartialExpression::Binary(t)
            | PartialExpression::ImplicitApply(t) => t.error(message),
        }
    }
}

// Recognize a complete type argument list without consuming a comparison's operands.
// Only the candidate list is copied for parsing; unsuccessful lookahead leaves the stream intact.
fn parse_type_arguments(less_than: &Token, tokens: &mut TokenIter) -> Result<Option<Expression>> {
    let mut parens = 0usize;
    let mut angles = 0usize;
    let mut brackets = 0usize;
    let mut length = 0usize;
    loop {
        let Some(token) = tokens.peek_nth(length) else {
            return Ok(None);
        };
        match token.token_type {
            TokenType::GreaterThan if parens == 0 && angles == 0 && brackets == 0 => break,
            TokenType::LeftBracket => brackets += 1,
            TokenType::RightBracket if brackets > 0 => brackets -= 1,
            TokenType::GreaterThan if angles > 0 => angles -= 1,
            TokenType::LessThan => angles += 1,
            TokenType::LeftParen => parens += 1,
            TokenType::RightParen if parens > 0 => parens -= 1,
            TokenType::Identifier
            | TokenType::Comma
            | TokenType::Dot
            | TokenType::RightArrow
            | TokenType::NewLine
            | TokenType::DocComment => {}
            _ => return Ok(None),
        }
        length += 1;
    }
    // A following value operand belongs to a comparison chain, as in a < b > c.
    if matches!(
        tokens.peek_nth(length + 1).map(|t| t.token_type),
        Some(
            TokenType::Identifier
                | TokenType::Numeral
                | TokenType::True
                | TokenType::False
                | TokenType::SelfToken
                | TokenType::ForAll
                | TokenType::Exists
                | TokenType::Function
                | TokenType::If
                | TokenType::Match
                | TokenType::Not
        )
    ) {
        return Ok(None);
    }
    let candidate = (0..=length)
        .map(|i| tokens.peek_nth(i).unwrap().clone())
        .collect();
    let mut trial = TokenIter::new(candidate);
    let (arguments, greater_than) =
        Expression::parse_type(&mut trial, Terminator::Is(TokenType::GreaterThan))?;
    for _ in 0..=length {
        tokens.next();
    }
    Ok(Some(Expression::Grouping(
        less_than.clone(),
        Box::new(arguments),
        greater_than,
    )))
}

// Create partial expressions from tokens.
// termination determines what tokens are allowed to be the terminator.
// Consumes the terminating token from the iterator and returns it.
fn parse_partial_expressions(
    tokens: &mut TokenIter,
    expected_type: ExpressionType,
    termination: Terminator,
) -> Result<(VecDeque<PartialExpression>, Token)> {
    let mut partials = VecDeque::<PartialExpression>::new();
    while let Some(token) = tokens.next() {
        if termination.matches(&token.token_type) {
            return Ok((partials, token));
        }
        if token.token_type == TokenType::LeftBracket {
            if !matches!(partials.back(), Some(PartialExpression::Expression(_))) {
                return Err(token.error("expected a name before type arguments"));
            }
            let (args, end) =
                Expression::parse_type(tokens, Terminator::Is(TokenType::RightBracket))?;
            partials.push_back(PartialExpression::ImplicitApply(token.clone()));
            partials.push_back(PartialExpression::Expression(Expression::Grouping(
                token,
                Box::new(args),
                end,
            )));
            continue;
        }
        // In values, adjacency distinguishes canonical generic application from
        // a comparison chain such as `a < b > (c)`.
        let adjacent_head = match partials.back() {
            Some(PartialExpression::Expression(head)) => {
                let previous = head.last_token();
                previous.line_number == token.line_number
                    && previous.start + previous.len == token.start
            }
            _ => false,
        };
        if token.token_type == TokenType::LessThan
            && matches!(partials.back(), Some(PartialExpression::Expression(_)))
            && (expected_type == ExpressionType::Type || adjacent_head)
        {
            if let Some(arguments) = parse_type_arguments(&token, tokens)? {
                partials.push_back(PartialExpression::ImplicitApply(token.clone()));
                partials.push_back(PartialExpression::Expression(arguments));
                continue;
            }
        }
        if token.token_type.is_postfix() {
            if expected_type != ExpressionType::Value
                || !matches!(
                    partials.back(),
                    Some(PartialExpression::Expression(_) | PartialExpression::Postfix(_))
                )
            {
                return Err(token.error("expected a value before the postfix operator"));
            }
            partials.push_back(PartialExpression::Postfix(token));
            continue;
        }
        if token.token_type.is_binary() {
            if expected_type == ExpressionType::Value
                && token.token_type.is_unary()
                && !matches!(
                    partials.back(),
                    Some(PartialExpression::Expression(_) | PartialExpression::Postfix(_))
                )
            {
                partials.push_back(PartialExpression::Unary(token));
                continue;
            }
            match (expected_type, token.token_type) {
                (ExpressionType::Value, TokenType::Colon) => {
                    return Err(token.error("unexpected colon in value"));
                }
                (ExpressionType::Value, _) => {
                    // Anything else can be in a value
                }
                (ExpressionType::Type, TokenType::Comma)
                | (ExpressionType::Type, TokenType::RightArrow)
                | (ExpressionType::Type, TokenType::Dot) => {
                    // These are okay in types
                }
                (ExpressionType::Type, _) => {
                    return Err(token.error("unexpected token in type"));
                }
            }
            if matches!(
                token.token_type,
                TokenType::Equals
                    | TokenType::NotEquals
                    | TokenType::Or
                    | TokenType::And
                    | TokenType::Plus
                    | TokenType::Minus
                    | TokenType::Asterisk
                    | TokenType::Slash
            ) {
                tokens.skip_newlines();
            }
            partials.push_back(PartialExpression::Binary(token));
            continue;
        }
        if token.token_type.is_unary() {
            partials.push_back(PartialExpression::Unary(token));
            continue;
        }
        match token.token_type {
            TokenType::LeftParen => {
                let (subexpression, last_token) = Expression::parse(
                    tokens,
                    expected_type,
                    Terminator::Is(TokenType::RightParen),
                )?;

                // A group that has no operator before it gets an implicit apply.
                if matches!(
                    partials.back(),
                    Some(PartialExpression::Expression(_) | PartialExpression::Postfix(_))
                ) {
                    partials.push_back(PartialExpression::ImplicitApply(token.clone()));
                }

                let group = Expression::Grouping(token, Box::new(subexpression), last_token);
                partials.push_back(PartialExpression::Expression(group));
            }

            TokenType::Identifier | TokenType::Axiom | TokenType::Lib => {
                partials.push_back(PartialExpression::Expression(Expression::Singleton(token)));
            }
            TokenType::Numeral | TokenType::True | TokenType::False | TokenType::SelfToken => {
                if expected_type == ExpressionType::Type {
                    return Err(token.error("expected a type but found a value"));
                }
                partials.push_back(PartialExpression::Expression(Expression::Singleton(token)));
            }

            TokenType::ForAll | TokenType::Exists | TokenType::Function => {
                if expected_type != ExpressionType::Value {
                    return Err(token.error("quantifiers cannot be used here"));
                }
                tokens.expect_type(TokenType::LeftParen)?;
                let args = Declaration::parse_list(tokens)?;
                tokens.expect_type(TokenType::LeftBrace)?;
                let (subexpression, right_brace) = Expression::parse(
                    tokens,
                    ExpressionType::Value,
                    Terminator::Is(TokenType::RightBrace),
                )?;
                let binder = Expression::Binder(token, args, Box::new(subexpression), right_brace);
                partials.push_back(PartialExpression::Expression(binder));
            }

            TokenType::If => {
                if expected_type != ExpressionType::Value {
                    return Err(token.error("'if' expressions cannot be used here"));
                }
                let (condition, _) =
                    Expression::parse_value(tokens, Terminator::Is(TokenType::LeftBrace))?;
                let (if_block, right) =
                    Expression::parse_value(tokens, Terminator::Is(TokenType::RightBrace))?;
                let (else_block, last_right_brace) = if tokens.peek_type() == Some(TokenType::Else)
                {
                    tokens.next();
                    tokens.expect_type(TokenType::LeftBrace)?;
                    let (other, end) =
                        Expression::parse_value(tokens, Terminator::Is(TokenType::RightBrace))?;
                    (Some(Box::new(other)), end)
                } else {
                    (None, right)
                };
                let exp = Expression::IfThenElse(
                    token,
                    Box::new(condition),
                    Box::new(if_block),
                    else_block,
                    last_right_brace,
                );
                partials.push_back(PartialExpression::Expression(exp));
            }

            TokenType::Match => {
                if expected_type != ExpressionType::Value {
                    return Err(token.error("'match' cannot be used here"));
                }
                let (scrutinee, _) =
                    Expression::parse_value(tokens, Terminator::Is(TokenType::LeftBrace))?;

                let mut cases = vec![];

                let right_brace = loop {
                    tokens.skip_newlines();
                    match tokens.peek() {
                        None => {
                            return Err(tokens.error("expected a case but got EOF"));
                        }
                        Some(t) => {
                            if t.token_type == TokenType::RightBrace {
                                break tokens.next().unwrap();
                            }
                        }
                    }

                    let (pattern, _) =
                        Expression::parse_value(tokens, Terminator::Is(TokenType::LeftBrace))?;
                    let (exp, _) =
                        Expression::parse_value(tokens, Terminator::Is(TokenType::RightBrace))?;
                    cases.push((pattern, exp));
                };
                if cases.is_empty() {
                    return Err(tokens.error("expected at least one case"));
                }
                let exp = Expression::Match(token, Box::new(scrutinee), cases, right_brace);
                partials.push_back(PartialExpression::Expression(exp));
            }

            TokenType::NewLine | TokenType::DocComment => {
                // Ignore newlines. The case where the newline is a terminator, we already caught.
            }

            _ => {
                return Err(token.error(&format!(
                    "expected an expression terminated by {}",
                    termination
                )));
            }
        }
    }
    Err(tokens.error("expected expression but got EOF"))
}

// Find the index of the operator that should operate last. (Ie, the root of the tree.)
// If there are no operators, return None.
fn find_last_operator(
    partials: &VecDeque<PartialExpression>,
    expected_type: ExpressionType,
) -> Result<Option<usize>> {
    let operators = partials.iter().enumerate().filter_map(|(i, partial)| {
        match partial {
            PartialExpression::Unary(token) => {
                // Only a unary operator at the beginning of the expression can operate last
                if i == 0 {
                    Some((-token.unary_precedence(), i))
                } else {
                    None
                }
            }
            PartialExpression::Postfix(token) if i + 1 == partials.len() => {
                Some((-token.unary_precedence(), i))
            }
            PartialExpression::Binary(token) => Some((-token.binary_precedence(), i)),
            PartialExpression::ImplicitApply(_) => {
                // Application has the same precedence as dot, so it goes left to right.
                // This is intuitive if you look at the cases:
                // foo.bar.baz is parsed as (foo.bar).baz
                // foo.bar(baz) is parsed as (foo.bar)(baz)
                // foo(bar).baz is parsed as (foo(bar)).baz
                // foo(bar)(baz) is parsed as (foo(bar))(baz)
                Some((-TokenType::Dot.binary_precedence(), i))
            }
            _ => None,
        }
    });

    // Only function types associate to the right. In propositions, both
    // spellings of implication group left, matching the pretty-printer.
    let root = operators.reduce(|left, right| {
        let type_arrow = expected_type == ExpressionType::Type
            && matches!(&partials[left.1], PartialExpression::Binary(t) if t.token_type == TokenType::RightArrow);
        if left.0 > right.0 || (left.0 == right.0 && type_arrow) {
            left
        } else {
            right
        }
    });
    match root {
        Some((neg_precedence, index)) => {
            if neg_precedence == 0 {
                return Err(partials[index].error(&format!(
                    "the parser did not expect a precedence-zero thing here"
                )));
            }
            Ok(Some(index))
        }
        None => Ok(None),
    }
}

// Report adjacent operators at their source location before precedence reduction.
fn check_partial_expressions(partials: &VecDeque<PartialExpression>) -> Result<()> {
    for (left, right) in partials.iter().zip(partials.iter().skip(1)) {
        match (left, right) {
            (PartialExpression::Binary(a), PartialExpression::Binary(b))
            | (PartialExpression::Unary(a), PartialExpression::Binary(b)) => {
                return Err(right.error(&format!(
                    "the '{}' operator cannot be followed by the '{}' operator",
                    a, b
                )));
            }
            _ => {}
        }
    }
    Ok(())
}

// Combines partial expressions into a single expression.
// Operators work in precedence order, and left-to-right within a single precedence.
// This algorithm is quadratic, so perhaps we should improve it at some point.
fn combine_partial_expressions(
    mut partials: VecDeque<PartialExpression>,
    expected_type: ExpressionType,
    source: &dyn ErrorSource,
) -> Result<Expression> {
    if partials.len() == 0 {
        return Err(source.error("expected an expression here"));
    }
    if partials.len() == 1 {
        let partial = partials.pop_back().unwrap();
        if let PartialExpression::Expression(e) = partial {
            return Ok(e);
        }
        return Err(partial.error("incomplete expression"));
    }

    // If there are operators, find the operator that should operate last,
    // and recurse on each of the two sides.
    if let Some(index) = find_last_operator(&partials, expected_type)? {
        if index == 0 {
            let partial = partials.pop_front().unwrap();
            if let PartialExpression::Unary(token) = partial {
                return Ok(Expression::Unary(
                    token,
                    Box::new(combine_partial_expressions(
                        partials,
                        expected_type,
                        source,
                    )?),
                ));
            }
            return Err(partial.error("expected unary operator"));
        }

        if matches!(partials[index], PartialExpression::Postfix(_)) {
            if let Some(PartialExpression::Postfix(token)) = partials.pop_back() {
                let operand = combine_partial_expressions(partials, expected_type, source)?;
                return Ok(Expression::Unary(token, Box::new(operand)));
            }
        }
        let mut right_partials = partials.split_off(index);
        let partial = right_partials.pop_front().unwrap();

        return match partial {
            PartialExpression::Binary(token) => {
                let left = combine_partial_expressions(partials, expected_type, source)?;
                let right = combine_partial_expressions(right_partials, expected_type, source)?;
                Ok(Expression::Binary(Box::new(left), token, Box::new(right)))
            }
            PartialExpression::ImplicitApply(_) => {
                let left = combine_partial_expressions(partials, expected_type, source)?;
                let right = combine_partial_expressions(right_partials, expected_type, source)?;
                Ok(Expression::Apply(Box::new(left), Box::new(right)))
            }
            _ => Err(partial.error("expected binary operator")),
        };
    }

    // When there are no operators, the nature of the first partial expression should
    // tell us how to handle the rest of them.
    match partials.pop_front().unwrap() {
        // When the first partial is a normal expression, that looks like a function application.
        PartialExpression::Expression(mut answer) => {
            for partial in partials.into_iter() {
                match partial {
                    PartialExpression::Expression(expr) => match expr {
                        Expression::Grouping(_, _, _) => {
                            answer = Expression::Apply(Box::new(answer), Box::new(expr))
                        }
                        _ => return Err(expr.error("expected a grouping")),
                    },
                    _ => return Err(partial.error("unexpected operator")),
                }
            }
            Ok(answer)
        }

        e => Err(e.error("expected an expression")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nested_expressions_round_trip_at_different_widths() {
        for source in [
            "not (true and false)",
            "f(-x, if x { true } else { false })",
            "p and forall(x: Nat) { f(x) implies g(x) }",
        ] {
            let expression = Expression::expect_value(source);
            assert_eq!(expression.format_with_width(usize::MAX), source);
            let narrow = expression.format_with_width(1);
            assert_eq!(Expression::expect_value(&narrow).to_string(), source);
            assert_eq!(narrow.contains('\n'), source.contains('{'));
        }
    }

    fn expect_optimal(input: &str, expected_type: ExpressionType) {
        let output = Expression::expect_parse(input, expected_type).to_string();
        assert_eq!(input, output);
    }

    fn check_value(input: &str) {
        expect_optimal(input, ExpressionType::Value);
    }

    fn check_type(input: &str) {
        expect_optimal(input, ExpressionType::Type);
    }

    // Expects a parse error, or not-an-expression, but not a lex error
    fn expect_error(input: &str, expected_type: ExpressionType) {
        let tokens = Token::scan(input);
        let mut tokens = TokenIter::new(tokens);
        let res = Expression::parse(
            &mut tokens,
            expected_type,
            Terminator::Is(TokenType::NewLine),
        );
        match res {
            Err(_) => {}
            Ok((e, _)) => panic!("unexpectedly parsed {} => {}", input, e),
        }
    }

    // Expects the input to be an application at the top level
    fn expect_application(input: &str) {
        let exp = Expression::expect_parse(input, ExpressionType::Value);
        if let Expression::Apply(_, _) = exp {
            // That's what we expect
            return;
        }
        exp.print_one_level();
        panic!("expected a top-level apply");
    }

    fn expect_dot(input: &str) {
        let exp = Expression::expect_parse(input, ExpressionType::Value);
        if let Expression::Binary(_, token, _) = &exp {
            if token.token_type == TokenType::Dot {
                // That's what we expect
                return;
            }
        }
        exp.print_one_level();
        panic!("expected a top-level dot");
    }

    fn check_not_value(input: &str) {
        expect_error(input, ExpressionType::Value);
    }

    fn check_not_type(input: &str) {
        expect_error(input, ExpressionType::Type);
    }

    #[test]
    fn continue_after_infix_operators() {
        for op in ["or", "and", "+", "-", "*", "/", "=", "!="] {
            let multiline = Expression::expect_value(&format!("a {op}\n b"));
            assert_eq!(multiline.to_string(), format!("a {op} b"));
        }
        check_not_value("a +");
    }

    #[test]
    fn test_value_parsing() {
        check_value("p implies (q implies p)");
        check_value("(p implies (q implies r)) implies ((p implies q) implies (p implies r))");
        check_value("(p iff q) = ((p implies q) and (q implies p))");
        check_value("p and q iff q and p");
        check_value("(p and q) and r iff p and (q and r)");
        check_value("p or q iff q or p");
        check_value("(p or q) or r iff p or (q or r)");
    }

    #[test]
    fn test_function_application() {
        check_value("f(x)");
        check_value("foo(x, y)");
        check_value("foo(x)(y)");
        check_value("foo(x, y + z, w)");
    }

    #[test]
    fn test_quantifiers() {
        check_value("forall(x: Nat) { (suc(x) = x + 1) }");
        check_value("exists(x: Nat) { (x = 0) }");
        check_value("exists(f: (Nat, Nat) -> Nat) { (f(0, 0) = 0) }");
    }

    #[test]
    fn square_type_arguments_keep_type_and_value_grouping_distinct() {
        check_type("List[List[T]]");
        check_type("Pair[Foo, (Foo, Bar) -> Baz[Qux]]");
        check_value("List[Pair[T1, T2]].new(nil)");
        check_value("List[Pair[T1, T2]].new(nil).map[Bool](f)");
        check_not_value("List[Pair[T1, T2>].new(nil)");
        check_value("map(add[Int], myList)");
        check_not_value("f[]");
        check_not_value("f[T>");
        check_not_type("List[T>");
    }
    #[test]
    fn mixed_generic_arguments_do_not_consume_comparison_chains() {
        check_type("Map<Key, List[Value]>");
        check_type("List[Map<Key, Value>]");
        check_value("f<List[Bool]>(x)");
        check_value("f[List<Bool>](x)");
        check_value("a < b and b > c");
        check_not_type("List[Box<T]>");
    }
    #[test]
    fn function_domains_stay_grouped() {
        let parsed = Expression::expect_parse("(A -> B) -> C", ExpressionType::Type);
        let Expression::Binary(domain, _, _) = parsed else {
            panic!("expected an arrow")
        };
        assert!(matches!(*domain, Expression::Grouping(..)));
        check_type("(A -> B) -> C");
    }

    #[test]
    fn type_arrows_group_to_the_right() {
        let parsed = Expression::expect_parse("A -> B -> C", ExpressionType::Type);
        let Expression::Binary(left, _, right) = parsed else {
            panic!("expected an arrow")
        };
        assert_eq!(left.to_string(), "A");
        assert_eq!(right.to_string(), "B -> C");
    }

    #[test]
    fn test_type_parsing() {
        check_type("Bool");
        check_type("Bool -> Bool");
        check_type("(Bool, Bool) -> Bool");
    }

    #[test]
    fn test_comparisons() {
        check_value("p = q");
        check_value("p != q");
        check_value("p < q");
        check_value("p <= q");
        check_value("p > q");
        check_value("p >= q");
    }

    #[test]
    fn test_blocks() {
        check_value("forall(x: Nat) { x = x }");
    }

    #[test]
    fn test_empty_blocks() {
        // Empty blocks in expressions should fail to parse, but not crash
        check_not_value("forall(x: Nat) { }");
        check_not_value("exists(x: Nat) { }");
    }

    #[test]
    fn test_block_inside_binary() {
        check_value("p implies forall(x: Nat) { x = x }");
        check_value("f(forall(x: Nat) { x = x }, forall(y: Nat) { y = y })");
    }

    #[test]
    fn test_bad_values() {
        check_not_value("+ + +");

        // Not expressions
        check_not_value("let a: int = x + 2");
        check_not_value("define (p & q) = !(p -> !q)");
        check_not_value("type Nat: axiom");

        // A math-function has to have arguments
        check_not_value("f()");

        check_not_value("axiom contraposition: (!p -> !q) -> (q -> p)");
        check_not_value("f x");

        check_not_value("forall");
        check_not_value("exists");
        check_not_value("function");
    }

    #[test]
    fn test_bad_types() {
        check_not_type("bool, bool -> bool ->");
        check_not_type("(!p -> !q) -> (q -> p)");
    }

    #[test]
    fn test_extra_newline() {
        Expression::expect_value(
            "(1 +
            2)",
        );
    }

    #[test]
    fn test_dot_expression_values() {
        check_value("NatPair.first(NatPair.new(a, b)) = a");
        check_value("foo(x).bar");
        check_value("foo(x).bar.baz");
        check_value("(foo).bar");
        check_value("(a + b).c");
        check_value("a.b.c = Foo.bar(baz).qux");
    }

    #[test]
    fn postfix_applies_in_member_and_call_order() {
        for text in [
            "a? + b?", "foo?.bar", "foo.bar?", "f(x)?", "foo?(x)", "foo??", "a? - b", "(a + b)?",
        ] {
            check_value(text);
        }
        let value = Expression::expect_value("f(x)?");
        assert_eq!(value.first_token().text(), "f");
        assert_eq!(value.last_token().text(), "?");
        assert!(
            matches!(value, Expression::Unary(_, operand) if matches!(*operand, Expression::Apply(..)))
        );
        for text in ["?", "?x", "x + ?"] {
            expect_error(text, ExpressionType::Value);
        }
        expect_error("Bool?", ExpressionType::Type);
    }

    #[test]
    fn test_dot_parsing_priority() {
        expect_application("foo.bar(baz)");
        expect_dot("foo(x).bar");
        expect_dot("foo(x).bar.baz");
        expect_dot("(foo).bar");
        expect_dot("(a + b).c");
        expect_dot("Foo.bar(baz).qux");
        expect_application("foo(bar).baz(qux)");
    }

    #[test]
    fn test_if_then_else_expressions() {
        check_value("if p { q } else { r }");
        check_value("if a = 0 { 0 } else { 1 }");
        check_value("if foo(a) { 0 } else { 1 }");
        check_value("if (a = 0) { 0 } else { 1 }");

        check_not_value("if");
        check_not_value("if p");
        check_value("if p { q }");
        check_value("if p { if q { r } }");
        check_not_value("if p { q } else");
        check_not_value("else");
        check_not_value("else { r }");
        check_not_value("if p { q } else { r } else { s }");
    }

    #[test]
    fn test_adjacent_operator_diagnostics() {
        for (input, operator, message) in [
            (
                "a + and b",
                "and",
                "the '+' operator cannot be followed by the 'and' operator",
            ),
            (
                "not = b",
                "=",
                "the 'not' operator cannot be followed by the '=' operator",
            ),
        ] {
            let mut tokens = TokenIter::new(Token::scan(input));
            let error = Expression::parse_value(&mut tokens, Terminator::Is(TokenType::NewLine))
                .unwrap_err();
            assert_eq!(error.message(), message);
            let range = error.range();
            assert_eq!(
                &input[range.start.character as usize..range.end.character as usize],
                operator
            );
        }
        check_value("a and not b");
        check_value("not not a");
    }

    #[test]
    fn test_bad_partials() {
        check_not_value("(1 +)");
        check_not_value("(!)");
        check_not_value("{ 1 }");
        check_not_value("forall(x: Nat)");
        check_not_value("forall(x: Nat) { x = x } { x }");
        check_not_value("1 + { 1 }");

        // A block should not be okay where we expect an expression
        check_not_value("{ x = x }");
    }

    #[test]
    fn test_match_expressions() {
        check_value("match a { Foo.bar(b) { b } Foo.qux(b) { b } }");
        check_value("match a { Foo.bar(b) { match b { Foo.qux { true } } } }");
        check_not_value("match a { }");
        check_not_value("match a { Foo.bar(b) { b }");
        check_not_value("match a { Foo.bar(b) }");
        check_not_type("match a { Foo.bar(b) { b } }");
    }
}

#[test]
fn proof_expression_requires_one_complete_value() {
    assert!(Expression::parse_value_string("true\n").is_ok());
    for input in [
        "",
        "true\nfalse",
        "true or\n",
        "true or\nfalse\ntrue",
        "x =",
        "let x: Bool = axiom",
        "true\naxiom { false }",
    ] {
        assert!(Expression::parse_value_string(input).is_err(), "{input}");
    }
}
