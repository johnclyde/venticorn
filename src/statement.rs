// Modified for Venticorn.

use tower_lsp::lsp_types::Range;

use crate::compilation::{CompilationError, ErrorSource, Result};
use crate::expression::{Declaration, Expression, Terminator, TypeParamExpr};
use crate::token::{Token, TokenIter, TokenType};

use crate::expression::Layout;
use pretty::{Arena, DocAllocator};
use std::fmt;

#[derive(Default)]
pub(crate) struct PendingDocs {
    pub(crate) last_line: Option<u32>,
    pub(crate) text: String,
}

impl PendingDocs {
    pub(crate) fn push(&mut self, line: u32, text: &str) {
        if self.last_line.and_then(|n| n.checked_add(1)) == Some(line) {
            self.text.push('\n');
        } else {
            self.text.clear();
        }
        self.text.push_str(text);
        self.last_line = Some(line);
    }

    pub(crate) fn take(&mut self, line: u32) -> Option<String> {
        let pending = std::mem::take(self);
        (pending.last_line.and_then(|n| n.checked_add(1)) == Some(line)
            && !pending.text.trim().is_empty())
        .then_some(pending.text)
    }
}

/// A braced sequence of statements, including both delimiters for diagnostics.
pub struct Body {
    pub left_brace: Token,
    pub statements: Vec<Statement>,
    pub right_brace: Token,
}

impl Body {
    pub(crate) fn is_empty(&self) -> bool {
        self.statements
            .iter()
            .all(|s| matches!(s.statement, StatementInfo::DocComment(_)))
    }

    /// Return the range from the opening brace through the closing brace.
    pub fn range(&self) -> Range {
        Range {
            start: self.left_brace.start_pos(),
            end: self.right_brace.end_pos(),
        }
    }
}

/// A named constant such as `let flag: Bool = true`. Attributes may also define numeric names.
pub struct LetStatement {
    pub name_token: Token,
    /// Parameters scoped over both the annotation and the value.
    pub type_params: Vec<TypeParamExpr>,
    /// A missing annotation is inferred from a concrete defining expression.
    pub type_expr: Option<Expression>,
    /// The defining expression or the axiom keyword.
    pub value: Expression,
}

/// A named function such as `define flip(p: Bool) -> Bool { not p }`.
pub struct DefineStatement {
    pub name_token: Token,

    /// Type parameters in declaration order.
    pub type_params: Vec<TypeParamExpr>,

    /// Named arguments with their type annotations.
    pub args: Vec<Declaration>,

    /// Declared return type.
    pub return_type: Expression,

    /// Expression inside the function body.
    pub return_value: Expression,
}

/// A proposition introduced by `theorem` or `axiom`. For example,
/// `theorem identity(p: Bool) { p = p }` creates a proof obligation.
pub struct TheoremStatement {
    pub axiomatic: bool,
    pub name_token: Option<Token>,
    pub type_params: Vec<TypeParamExpr>,
    pub args: Vec<Declaration>,
    pub claim: Expression,
    pub claim_right_brace: Token,
    pub body: Option<Body>,
}

impl TheoremStatement {
    pub fn name(&self) -> Option<&str> {
        self.name_token.as_ref().map(Token::text)
    }
}

/// A bare Boolean expression asserted as a claim in the current block.
pub struct ClaimStatement {
    pub claim: Expression,
}

/// Compatibility name for the Boolean-claim AST payload.
pub type PropStatement = ClaimStatement;

/// A type name and its defining expression.
pub struct TypeStatement {
    pub name_token: Token,
    pub type_expr: Expression,
}

/// A block whose declarations bind universally quantified variables.
pub struct ForAllStatement {
    pub quantifiers: Vec<Declaration>,
    pub body: Body,
}

/// A block under a hypothesis and an optional `else` block under its negation.
pub struct IfStatement {
    pub condition: Expression,
    pub body: Body,
    pub else_body: Option<Body>,

    /// Just for error reporting
    pub token: Token,
}

/// A witness declaration such as `let a: Nat satisfy { a > 0 }`.
pub struct VariableSatisfyStatement {
    pub declarations: Vec<Declaration>,
    pub condition: Expression,
}

/// A function specified by a condition on its inputs and output.
pub struct FunctionSatisfyStatement {
    /// Name of the new function.
    pub name_token: Token,

    /// The last declaration names the output. Earlier declarations are inputs.
    pub declarations: Vec<Declaration>,

    pub satisfy_token: Token,

    /// The condition relating the named output to the inputs.
    pub condition: Expression,

    /// Optional proof that each input admits an output satisfying the condition.
    pub body: Option<Body>,
}

/// A record type with named fields and an optional constraint.
pub struct StructureStatement {
    pub name_token: Token,
    pub type_params: Vec<TypeParamExpr>,

    /// Each field contains a field name-token and a type expression
    pub fields: Vec<(Token, Expression)>,
    pub member_docs: std::collections::BTreeMap<String, String>,

    /// The token that ends the first part of the structure statement
    pub first_right_brace: Token,

    /// The constraint on the structure, if there is one.
    pub constraint: Option<Expression>,

    /// The body is a proof that some value satisfies the constraint.
    /// We need to prove this because every type must be inhabited.
    /// If there's no constraint, there cannot be a body.
    pub body: Option<Body>,
}

/// Inductive statements define a new type by defining a set of constructors.
pub struct InductiveStatement {
    /// Ordered parameters and bounds shared by the constructors and their laws.
    pub type_params: Vec<TypeParamExpr>,
    pub name_token: Token,

    /// Each constructor has a name token and an expression for a list of types.
    /// If the expression is None, the constructor is a base value.
    /// The types can refer to the inductive type itself.
    pub constructors: Vec<(Token, Option<Expression>)>,
    pub member_docs: std::collections::BTreeMap<String, String>,
}

/// A module import or a list of names imported from that module.
pub struct ImportStatement {
    /// Path components in source order, retaining their original spans.
    pub components: Vec<Token>,

    /// What names to import from the module.
    /// If this is empty, we just import the module itself.
    pub names: Vec<Token>,
}

impl ImportStatement {
    pub fn module_path(&self) -> String {
        let bytes = self
            .components
            .iter()
            .map(|t| t.text().len())
            .sum::<usize>()
            + self.components.len().saturating_sub(1);
        let mut path = String::with_capacity(bytes);
        for (i, component) in self.components.iter().enumerate() {
            if i != 0 {
                path.push('.');
            }
            path.push_str(component.text());
        }
        path
    }
}

/// An attributes block adds members accessible through a type or its values.
pub struct AttributesStatement {
    /// The representative in an interface extension such as attributes G: Group.
    pub instance_name: Option<Token>,
    pub name_token: Token,
    pub type_params: Vec<TypeParamExpr>,

    /// The body containing the members
    pub body: Body,
}

/// Compatibility name for the original block syntax.
pub type ClassStatement = AttributesStatement;

/// A numerals statement determines what datatype is used for numeric literals.
pub struct NumeralsStatement {
    pub type_expr: Expression,
}

/// A case split on an expression, with a block for each pattern.
pub struct MatchStatement {
    /// The thing we are matching patterns against.
    pub scrutinee: Expression,

    /// (pattern, body) pairs.
    pub cases: Vec<(Expression, Body)>,
}

/// A condition that an instance must satisfy before belonging to a typeclass.
pub struct TypeclassCondition {
    pub name: Token,
    pub args: Vec<Declaration>,
    pub claim: Expression,
}

/// A typeclass names an instance type and the constants and claims it requires.
pub struct TypeclassStatement {
    /// Only braced declarations bind a representative in the source.
    pub instance_name: Option<Token>,
    pub typeclass_name: Token,
    /// Direct base interfaces in source order.
    pub extends: Vec<Expression>,
    pub constants: Vec<(Token, Expression)>,
    pub conditions: Vec<TypeclassCondition>,
    /// Adjacent documentation for required constants and laws.
    pub member_docs: std::collections::BTreeMap<String, String>,
}

/// A declaration supplies the members required by a type's typeclass instance.
pub struct InstanceStatement {
    pub type_name: Token,
    pub typeclass: Expression,
    /// An omitted block supplies no implementations. Required members are still checked.
    pub body: Option<Body>,
    /// Optional proof of the instance's laws, separate from its member definitions.
    pub proof: Option<Body>,
}

/// A parsed statement with its first and last source tokens.
pub struct Statement {
    pub first_token: Token,
    pub last_token: Token,
    pub statement: StatementInfo,
}

impl ErrorSource for Statement {
    fn error(&self, message: &str) -> CompilationError {
        CompilationError::new(&self.first_token, &self.last_token, message)
    }
}

/// A pattern applied to fresh witnesses, as in let f(a, b) = x.
pub struct DestructuringStatement {
    pub body: Option<Body>,
    pub function: Expression,
    pub args: Vec<Token>,
    pub value: Expression,
}

/// The payload of each statement form.
pub enum StatementInfo {
    /// Single documentation line, without the leading delimiter.
    DocComment(String),
    Let(LetStatement),
    Define(DefineStatement),
    Theorem(TheoremStatement),
    Claim(ClaimStatement),
    Type(TypeStatement),
    ForAll(ForAllStatement),
    If(IfStatement),
    Destructure(DestructuringStatement),
    VariableSatisfy(VariableSatisfyStatement),
    FunctionSatisfy(FunctionSatisfyStatement),
    Structure(StructureStatement),
    Inductive(InductiveStatement),
    Import(ImportStatement),
    Attributes(AttributesStatement),
    Numerals(NumeralsStatement),
    /// A collection of statements under the `problem` keyword.
    Problem(Body),
    Match(MatchStatement),
    Typeclass(TypeclassStatement),
    Instance(InstanceStatement),
}

impl TypeclassCondition {
    fn layout<'a>(&'a self, a: &'a Arena<'a>) -> Layout<'a> {
        a.text(self.name.text())
            .append(Declaration::arguments(a, &self.args))
            .append(braced(a, [self.claim.layout(a)]))
    }
}

const PRINT_WIDTH: usize = 60;

impl fmt::Display for TypeclassCondition {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let a = Arena::new();
        self.layout(&a).render_fmt(PRINT_WIDTH, f)
    }
}

impl fmt::Display for Statement {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let a = Arena::new();
        self.layout(&a).render_fmt(PRINT_WIDTH, f)
    }
}

/// Parses a block (a list of statements) where the left brace has already been consumed.
/// Returns the statements along with the token for the final right brace.
/// Consumes the right brace, but nothing after that.
fn parse_block(tokens: &mut TokenIter) -> Result<(Vec<Statement>, Token)> {
    let mut body = Vec::new();
    loop {
        match Statement::parse(tokens, true)? {
            (Some(s), maybe_right_brace) => {
                body.push(s);
                if let Some(brace) = maybe_right_brace {
                    return Ok((body, brace));
                }
            }
            (None, Some(brace)) => {
                return Ok((body, brace));
            }
            (None, None) => {
                return Err(tokens.error("expected statement but got EOF"));
            }
        }
    }
}

/// Parse an optional parenthesized argument list, then consume the terminator.
fn parse_args(tokens: &mut TokenIter, terminator: TokenType) -> Result<(Vec<Declaration>, Token)> {
    let token = tokens.expect_token()?;
    if token.token_type == terminator {
        return Ok((vec![], token));
    }
    if token.token_type != TokenType::LeftParen {
        return Err(token.error("expected an argument list"));
    }
    let declarations = Declaration::parse_list(tokens)?;
    let terminator = tokens.expect_type(terminator)?;
    Ok((declarations, terminator))
}

/// Skip standalone comment lines only if a continuation actually follows.
/// Otherwise the documentation belongs to the next declaration.
fn take_continuation(tokens: &mut TokenIter, expected: TokenType) -> bool {
    tokens.skip_newlines();
    let mut index = 0;
    while let Some(token) = tokens.peek_nth(index) {
        match token.token_type {
            TokenType::NewLine | TokenType::DocComment => index += 1,
            kind if kind == expected => {
                for _ in 0..=index {
                    tokens.next();
                }
                return true;
            }
            _ => break,
        }
    }
    false
}

/// Parses a by block if that's the next thing in the token stream.
/// Takes the right brace that ended the previous expression.
/// Returns the last token parsed.
/// Consumes newlines in any case.
fn parse_by_block(right_brace: Token, tokens: &mut TokenIter) -> Result<(Option<Body>, Token)> {
    if !take_continuation(tokens, TokenType::By) {
        return Ok((None, right_brace));
    }
    parse_proof_body(tokens)
}

fn parse_proof_body(tokens: &mut TokenIter) -> Result<(Option<Body>, Token)> {
    let left_brace = tokens.expect_type(TokenType::LeftBrace)?;
    let (statements, right_brace) = parse_block(tokens)?;
    Ok((
        Some(Body {
            left_brace,
            statements,
            right_brace: right_brace.clone(),
        }),
        right_brace,
    ))
}

/// Parses a theorem where the keyword identifier (axiom or theorem) has already been found.
/// "axiomatic" is whether this is an axiom.
fn parse_theorem_statement(
    keyword: Token,
    tokens: &mut TokenIter,
    axiomatic: bool,
) -> Result<Statement> {
    let name_token = match tokens.peek_type() {
        Some(TokenType::LeftParen)
        | Some(TokenType::LeftBrace)
        | Some(TokenType::LessThan | TokenType::LeftBracket) => None,
        _ => Some(tokens.expect_variable_name(false)?),
    };
    let type_params = TypeParamExpr::parse_list(tokens)?;
    let (args, _) = parse_args(tokens, TokenType::LeftBrace)?;
    let (claim, claim_right_brace) =
        Expression::parse_value(tokens, Terminator::Is(TokenType::RightBrace))?;

    let (body, last_token) = parse_by_block(claim_right_brace.clone(), tokens)?;

    let ts = TheoremStatement {
        axiomatic,
        name_token,
        type_params,
        args,
        claim,
        claim_right_brace,
        body,
    };
    let statement = Statement {
        first_token: keyword,
        last_token,
        statement: StatementInfo::Theorem(ts),
    };
    Ok(statement)
}

/// Finish the rest of a variable satisfy statement, after we've consumed the 'satisfy' keyword
fn complete_variable_satisfy(
    keyword: Token,
    tokens: &mut TokenIter,
    declarations: Vec<Declaration>,
) -> Result<Statement> {
    tokens.expect_type(TokenType::LeftBrace)?;
    let (condition, last_token) =
        Expression::parse_value(tokens, Terminator::Is(TokenType::RightBrace))?;
    let es = VariableSatisfyStatement {
        declarations,
        condition,
    };
    let statement = Statement {
        first_token: keyword,
        last_token,
        statement: StatementInfo::VariableSatisfy(es),
    };
    Ok(statement)
}

/// Parses a statement where the "let" keyword has already been found.
/// This might not be a LetStatement because multiple statement types can start with "let".
fn parse_destructuring(keyword: Token, tokens: &mut TokenIter) -> Result<Statement> {
    let mut function = Expression::Singleton(tokens.expect_type(TokenType::Identifier)?);
    while tokens.peek_type() == Some(TokenType::Dot) {
        let dot = tokens.next().unwrap();
        let member = Expression::Singleton(tokens.expect_type(TokenType::Identifier)?);
        function = Expression::Binary(Box::new(function), dot, Box::new(member));
    }
    tokens.expect_type(TokenType::LeftParen)?;
    let mut args = vec![];
    loop {
        let arg = tokens.expect_variable_name(false)?;
        if arg.token_type == TokenType::SelfToken {
            return Err(arg.error("expected a fresh witness name"));
        }
        args.push(arg);
        if tokens.peek_type() != Some(TokenType::Comma) {
            break;
        }
        tokens.next();
    }
    tokens.expect_type(TokenType::RightParen)?;
    tokens.expect_type(TokenType::Equals)?;
    tokens.skip_newlines();
    let (value, end) =
        Expression::parse_value(tokens, Terminator::Or(TokenType::NewLine, TokenType::By))?;
    let (body, last_token) = if end.token_type == TokenType::By {
        parse_proof_body(tokens)?
    } else {
        parse_by_block(end, tokens)?
    };
    Ok(Statement {
        first_token: keyword,
        last_token,
        statement: StatementInfo::Destructure(DestructuringStatement {
            body,
            function,
            args,
            value,
        }),
    })
}

fn parse_let_statement(keyword: Token, tokens: &mut TokenIter) -> Result<Statement> {
    // Unlike a function specification, pattern arguments have no annotations.
    let next = tokens.peek_nth(1).map(|t| t.token_type);
    if tokens.peek_type() == Some(TokenType::Identifier)
        && (next == Some(TokenType::Dot)
            || (next == Some(TokenType::LeftParen)
                && tokens.peek_nth(3).is_some_and(|t| {
                    matches!(t.token_type, TokenType::Comma | TokenType::RightParen)
                })))
    {
        return parse_destructuring(keyword, tokens);
    }
    match tokens.peek() {
        Some(token) => {
            if token.token_type == TokenType::LeftParen {
                // This is a parenthesized let..satisfy.
                let (declarations, _) = parse_args(tokens, TokenType::Satisfy)?;
                return complete_variable_satisfy(keyword, tokens, declarations);
            }
        }
        None => return Err(tokens.error("unexpected end of file")),
    }
    let name_token = tokens.expect_variable_name(true)?;
    if let Some(token) = tokens.peek() {
        if token.token_type == TokenType::LeftParen {
            // This is a function defined via let..satisfy.
            tokens.next();
            let mut declarations = Declaration::parse_list(tokens)?;
            tokens.expect_type(TokenType::RightArrow)?;
            let (return_value, satisfy_token) =
                Declaration::parse(tokens, Terminator::Is(TokenType::Satisfy))?;
            declarations.push(return_value);
            tokens.expect_type(TokenType::LeftBrace)?;
            let (condition, right_brace) =
                Expression::parse_value(tokens, Terminator::Is(TokenType::RightBrace))?;
            let (body, last_token) = parse_by_block(right_brace, tokens)?;
            let fss = FunctionSatisfyStatement {
                name_token,
                declarations,
                satisfy_token,
                condition,
                body,
            };
            return Ok(Statement {
                first_token: keyword,
                last_token,
                statement: StatementInfo::FunctionSatisfy(fss),
            });
        }
    }
    let type_params = TypeParamExpr::parse_list(tokens)?;
    let type_expr = if tokens.peek_type() == Some(TokenType::Equals) {
        tokens.next();
        None
    } else {
        tokens.expect_type(TokenType::Colon)?;
        let (type_expr, middle_token) = Expression::parse_type(
            tokens,
            Terminator::Or(TokenType::Equals, TokenType::Satisfy),
        )?;
        if middle_token.token_type == TokenType::Satisfy {
            if let Some(param) = type_params.first() {
                return Err(param.error("witness declarations cannot have type parameters"));
            }
            return complete_variable_satisfy(
                keyword,
                tokens,
                vec![Declaration::Typed(name_token, type_expr)],
            );
        }

        Some(type_expr)
    };
    // Both inferred and annotated bindings have consumed the equals sign.
    tokens.skip_newlines();
    let (value, last_token) = Expression::parse_value(tokens, Terminator::Is(TokenType::NewLine))?;
    let ls = LetStatement {
        name_token,
        type_params,
        type_expr,
        value,
    };
    Ok(Statement {
        first_token: keyword,
        last_token,
        statement: StatementInfo::Let(ls),
    })
}

/// Parses a define statement where the "define" keyword has already been found.
fn parse_define_statement(keyword: Token, tokens: &mut TokenIter) -> Result<Statement> {
    let name_token = tokens.expect_variable_name(false)?;
    let type_params = TypeParamExpr::parse_list(tokens)?;
    let (args, _) = parse_args(tokens, TokenType::RightArrow)?;
    if args.is_empty() {
        return Err(name_token
            .error("Functions must have at least one argument. Use 'let' to declare a value."));
    }
    let (return_type, _) = Expression::parse_type(tokens, Terminator::Is(TokenType::LeftBrace))?;
    let (return_value, last_token) =
        Expression::parse_value(tokens, Terminator::Is(TokenType::RightBrace))?;
    let ds = DefineStatement {
        name_token,
        type_params,
        args,
        return_type,
        return_value,
    };
    let statement = Statement {
        first_token: keyword,
        last_token,
        statement: StatementInfo::Define(ds),
    };
    Ok(statement)
}

/// Parses a type statement where the "type" keyword has already been found.
fn parse_type_statement(keyword: Token, tokens: &mut TokenIter) -> Result<Statement> {
    let name_token = tokens.expect_type_name()?;
    tokens.expect_type(TokenType::Colon)?;
    tokens.skip_newlines();
    let (type_expr, _) = Expression::parse_type(tokens, Terminator::Is(TokenType::NewLine))?;
    let last_token = type_expr.last_token().clone();
    let ts = TypeStatement {
        name_token,
        type_expr,
    };
    let statement = Statement {
        first_token: keyword,
        last_token,
        statement: StatementInfo::Type(ts),
    };
    Ok(statement)
}

/// Parses a forall statement where the "forall" keyword has already been found.
fn parse_forall_statement(keyword: Token, tokens: &mut TokenIter) -> Result<Statement> {
    let (quantifiers, left_brace) = parse_args(tokens, TokenType::LeftBrace)?;
    let (statements, right_brace) = parse_block(tokens)?;
    let body = Body {
        left_brace,
        statements,
        right_brace: right_brace.clone(),
    };
    let fas = ForAllStatement { quantifiers, body };
    let statement = Statement {
        first_token: keyword,
        last_token: right_brace,
        statement: StatementInfo::ForAll(fas),
    };
    Ok(statement)
}

/// If there is an "else { ...statements }" body, parse and consume it.
/// Leave any following declaration and its documentation intact.
fn parse_else_body(tokens: &mut TokenIter) -> Result<Option<Body>> {
    if !take_continuation(tokens, TokenType::Else) {
        return Ok(None);
    }
    let left_brace = tokens.expect_type(TokenType::LeftBrace)?;
    let (statements, right_brace) = parse_block(tokens)?;
    let body = Body {
        left_brace,
        statements,
        right_brace,
    };
    Ok(Some(body))
}

/// Parses an if statement where the "if" keyword has already been found.
fn parse_if_statement(keyword: Token, tokens: &mut TokenIter) -> Result<Statement> {
    let token = tokens.peek().unwrap().clone();
    let (condition, left_brace) =
        Expression::parse_value(tokens, Terminator::Is(TokenType::LeftBrace))?;
    let (statements, right_brace) = parse_block(tokens)?;
    let body = Body {
        left_brace,
        statements,
        right_brace: right_brace.clone(),
    };
    let else_body = parse_else_body(tokens)?;
    let is = IfStatement {
        condition,
        body,
        else_body,
        token,
    };
    let statement = Statement {
        first_token: keyword,
        last_token: right_brace,
        statement: StatementInfo::If(is),
    };
    Ok(statement)
}

/// Parses a structure statement where the "structure" keyword has already been found.
fn parse_structure_statement(keyword: Token, tokens: &mut TokenIter) -> Result<Statement> {
    let name_token = tokens.expect_type_name()?;
    let type_params = TypeParamExpr::parse_list(tokens)?;
    tokens.expect_type(TokenType::LeftBrace)?;
    let mut fields = Vec::new();
    let mut member_docs = std::collections::BTreeMap::new();
    let mut pending = PendingDocs::default();
    while let Some(token) = tokens.peek() {
        match token.token_type {
            TokenType::DocComment => {
                pending.push(token.line_number, token.doc_comment_content());
                tokens.next();
            }
            TokenType::NewLine => {
                tokens.next();
            }
            TokenType::RightBrace => {
                if fields.len() == 0 {
                    return Err(token.error("structs must have at least one field"));
                }
                let right_brace = tokens.next().unwrap();
                let first_right_brace = right_brace.clone();

                // Check for a constraint
                let (constraint, body, last_token) = match tokens.peek() {
                    Some(token) => match token.token_type {
                        TokenType::Constraint => {
                            tokens.next();
                            tokens.expect_type(TokenType::LeftBrace)?;
                            let (constraint, right_brace) = Expression::parse_value(
                                tokens,
                                Terminator::Is(TokenType::RightBrace),
                            )?;
                            let (body, last_token) = parse_by_block(right_brace, tokens)?;
                            (Some(constraint), body, last_token)
                        }
                        _ => (None, None, right_brace),
                    },
                    None => (None, None, right_brace),
                };

                return Ok(Statement {
                    first_token: keyword,
                    last_token,
                    statement: StatementInfo::Structure(StructureStatement {
                        name_token,
                        type_params,
                        fields,
                        member_docs,
                        first_right_brace,
                        constraint,
                        body,
                    }),
                });
            }
            _ => {
                let token = tokens.expect_variable_name(false)?;
                tokens.expect_type(TokenType::Colon)?;
                let (type_expr, t) = Expression::parse_type(
                    tokens,
                    Terminator::Or(TokenType::NewLine, TokenType::RightBrace),
                )?;
                if t.token_type == TokenType::RightBrace {
                    return Err(t.error("field declarations must end with a newline"));
                }
                if let Some(text) = pending.take(token.line_number) {
                    member_docs.insert(token.text().to_owned(), text);
                }
                fields.push((token, type_expr));
            }
        }
    }
    Err(keyword.error("unterminated structure statement"))
}

/// Parses an inductive statement where the "inductive" keyword has already been found.
fn parse_inductive_statement(keyword: Token, tokens: &mut TokenIter) -> Result<Statement> {
    let type_token = tokens.expect_type_name()?;
    let type_params = TypeParamExpr::parse_list(tokens)?;
    tokens.expect_type(TokenType::LeftBrace)?;
    let mut constructors = vec![];
    let mut member_docs = std::collections::BTreeMap::new();
    let mut pending = PendingDocs::default();
    loop {
        let next_type = match tokens.peek() {
            Some(token) => token.token_type,
            None => break,
        };
        match next_type {
            TokenType::DocComment => {
                let token = tokens.next().unwrap();
                pending.push(token.line_number, token.doc_comment_content());
                continue;
            }
            TokenType::NewLine => {
                tokens.next();
                continue;
            }
            TokenType::RightBrace => {
                if constructors.len() == 0 {
                    return Err(type_token.error("inductive types must have a constructor"));
                }
                return Ok(Statement {
                    first_token: keyword,
                    last_token: tokens.next().unwrap(),
                    statement: StatementInfo::Inductive(InductiveStatement {
                        type_params,
                        name_token: type_token,
                        constructors,
                        member_docs,
                    }),
                });
            }
            _ => {}
        }
        let name_token = tokens.expect_variable_name(true)?;
        if let Some(text) = pending.take(name_token.line_number) {
            member_docs.insert(name_token.text().to_owned(), text);
        }
        let next_type = match tokens.peek() {
            Some(token) => token.token_type,
            None => break,
        };
        if matches!(next_type, TokenType::NewLine | TokenType::DocComment) {
            // A no-argument constructor
            constructors.push((name_token, None));
            continue;
        }
        if next_type != TokenType::LeftParen {
            return Err(name_token.error("expected a constructor definition"));
        }
        let (type_list_expr, _) =
            Expression::parse_type(tokens, Terminator::Is(TokenType::NewLine))?;
        constructors.push((name_token, Some(type_list_expr)));
    }
    Err(keyword.error("unterminated inductive statement"))
}

/// Parses a module component list, like "foo.bar.baz".
/// Expects to consume a terminator token at the end.
/// Returns the strings, along with the token right before the terminator.
fn parse_module_components(
    tokens: &mut TokenIter,
    terminator: TokenType,
) -> Result<(Vec<Token>, Token)> {
    let mut components = Vec::new();
    let last_token = loop {
        let token = tokens.expect_type(TokenType::Identifier)?;
        components.push(token);
        let token = tokens.expect_token()?;
        if token.token_type == terminator {
            break token;
        }
        match token.token_type {
            TokenType::Dot => continue,
            _ => return Err(token.error("unexpected token in module path")),
        }
    };
    Ok((components, last_token))
}

/// Parses an import statement where the "import" keyword has already been found.
fn parse_import_statement(keyword: Token, tokens: &mut TokenIter) -> Result<Statement> {
    let (components, last_token) = parse_module_components(tokens, TokenType::NewLine)?;
    let is = ImportStatement {
        components,
        names: vec![],
    };
    let statement = Statement {
        first_token: keyword,
        last_token,
        statement: StatementInfo::Import(is),
    };
    Ok(statement)
}

/// Parses a "from" statement where the "from" keyword has already been found.
fn parse_from_statement(keyword: Token, tokens: &mut TokenIter) -> Result<Statement> {
    let (components, _) = parse_module_components(tokens, TokenType::Import)?;
    let mut names = vec![];
    let last_token = loop {
        let token = tokens.expect_type(TokenType::Identifier)?;
        let separator = tokens.expect_token()?;
        match separator.token_type {
            TokenType::NewLine | TokenType::DocComment => {
                names.push(token.clone());
                break token;
            }
            TokenType::Comma => {
                names.push(token);
                continue;
            }
            _ => {
                return Err(token.error("expected comma or newline"));
            }
        }
    };
    let is = ImportStatement { components, names };
    let statement = Statement {
        first_token: keyword,
        last_token,
        statement: StatementInfo::Import(is),
    };
    Ok(statement)
}

/// Parse the block after either supported keyword.
fn parse_attributes_statement(keyword: Token, tokens: &mut TokenIter) -> Result<Statement> {
    let first = tokens.expect_type_name()?;
    let (instance_name, name_token) = if tokens.peek_type() == Some(TokenType::Colon) {
        tokens.next();
        (Some(first), tokens.expect_type_name()?)
    } else {
        (None, first)
    };
    let type_params = TypeParamExpr::parse_args(tokens, true)?;
    let left_brace = tokens.expect_type(TokenType::LeftBrace)?;
    let (statements, right_brace) = parse_block(tokens)?;
    let body = Body {
        left_brace,
        statements,
        right_brace: right_brace.clone(),
    };
    let attributes = AttributesStatement {
        instance_name,
        name_token,
        type_params,
        body,
    };
    let statement = Statement {
        first_token: keyword,
        last_token: right_brace,
        statement: StatementInfo::Attributes(attributes),
    };
    Ok(statement)
}

fn parse_match_statement(keyword: Token, tokens: &mut TokenIter) -> Result<Statement> {
    let (scrutinee, _) = Expression::parse_value(tokens, Terminator::Is(TokenType::LeftBrace))?;
    let mut cases = vec![];
    let last_token = loop {
        let next_type = match tokens.peek() {
            Some(token) => token.token_type,
            None => return Err(keyword.error("unterminated match statement")),
        };
        if matches!(next_type, TokenType::NewLine | TokenType::DocComment) {
            tokens.next();
            continue;
        }
        if next_type == TokenType::RightBrace {
            break tokens.next().unwrap();
        }
        let (pattern, left_brace) =
            Expression::parse_value(tokens, Terminator::Is(TokenType::LeftBrace))?;
        let (statements, right_brace) = parse_block(tokens)?;
        let body = Body {
            left_brace,
            statements,
            right_brace,
        };
        cases.push((pattern, body));
    };
    if cases.is_empty() {
        return Err(keyword.error("match must have cases"));
    }
    let ms = MatchStatement { scrutinee, cases };
    Ok(Statement {
        first_token: keyword,
        last_token,
        statement: StatementInfo::Match(ms),
    })
}

fn parse_typeclass_statement(keyword: Token, tokens: &mut TokenIter) -> Result<Statement> {
    let first = tokens.expect_type_name()?;
    if tokens.peek_type() == Some(TokenType::Extends) {
        tokens.next();
        let mut extends = vec![];
        loop {
            let (base, end) = Expression::parse_type(
                tokens,
                Terminator::Or(TokenType::Comma, TokenType::NewLine),
            )?;
            let last_token = base.last_token().clone();
            extends.push(base);
            if end.token_type == TokenType::NewLine {
                return Ok(Statement {
                    first_token: keyword,
                    last_token,
                    statement: StatementInfo::Typeclass(TypeclassStatement {
                        instance_name: None,
                        typeclass_name: first,
                        extends,
                        constants: vec![],
                        conditions: vec![],
                        member_docs: Default::default(),
                    }),
                });
            }
        }
    }
    let instance_name = Some(first);
    tokens.expect_type(TokenType::Colon)?;
    let typeclass_name = tokens.expect_type_name()?;
    let mut extends = vec![];
    if tokens.peek_type() == Some(TokenType::Extends) {
        tokens.next();
        loop {
            let (base, end) = Expression::parse_type(
                tokens,
                Terminator::Or(TokenType::Comma, TokenType::LeftBrace),
            )?;
            extends.push(base);
            if end.token_type == TokenType::LeftBrace {
                break;
            }
        }
    } else {
        tokens.expect_type(TokenType::LeftBrace)?;
    }
    let mut constants = vec![];
    let mut conditions = vec![];
    let mut member_docs = std::collections::BTreeMap::new();
    let mut pending = PendingDocs::default();
    while let Some(token) = tokens.next() {
        match token.token_type {
            TokenType::NewLine => continue,
            TokenType::DocComment => {
                pending.push(token.line_number, token.doc_comment_content());
                continue;
            }
            TokenType::Identifier | TokenType::Numeral => {
                if let Some(text) = pending.take(token.line_number) {
                    member_docs.insert(token.text().to_owned(), text);
                }
            }
            _ => {}
        }
        match token.token_type {
            TokenType::RightBrace => {
                if constants.is_empty() && conditions.is_empty() && extends.len() < 2 {
                    return Err(token.error("typeclasses must have some constants or conditions unless they combine multiple bases"));
                }
                return Ok(Statement {
                    first_token: keyword,
                    last_token: token,
                    statement: StatementInfo::Typeclass(TypeclassStatement {
                        instance_name,
                        typeclass_name,
                        extends,
                        constants,
                        conditions,
                        member_docs,
                    }),
                });
            }
            TokenType::Identifier | TokenType::Numeral => match tokens.peek_type() {
                Some(TokenType::Colon) => {
                    tokens.next();
                    let (type_expr, terminator) = Expression::parse_type(
                        tokens,
                        Terminator::Or(TokenType::NewLine, TokenType::RightBrace),
                    )?;
                    if terminator.token_type == TokenType::RightBrace {
                        return Err(
                            terminator.error("typeclass declarations must end with a newline")
                        );
                    }
                    constants.push((token, type_expr));
                }
                _ if token.token_type == TokenType::Numeral => {
                    return Err(token.error("expected ':' after numeric member name"));
                }
                Some(TokenType::LeftParen | TokenType::LeftBrace) => {
                    let (args, _) = parse_args(tokens, TokenType::LeftBrace)?;
                    let (claim, _) =
                        Expression::parse_value(tokens, Terminator::Is(TokenType::RightBrace))?;
                    conditions.push(TypeclassCondition {
                        name: token,
                        args,
                        claim,
                    });
                }
                Some(TokenType::LessThan | TokenType::LeftBracket) => {
                    return Err(
                        token.error("typeclass condition type parameters are not supported")
                    );
                }
                _ => {
                    return Err(
                        token.error("expected ':', '(' or '{' after name in typeclass statement")
                    )
                }
            },
            _ => return Err(token.error("unexpected token in typeclass statement")),
        }
    }
    Err(keyword.error("unterminated typeclass statement"))
}

fn parse_instance_statement(keyword: Token, tokens: &mut TokenIter) -> Result<Statement> {
    let type_name = tokens.expect_type_name()?;
    tokens.expect_type(TokenType::Colon)?;
    let (typeclass, mut left_brace) = Expression::parse_type(
        tokens,
        Terminator::Or(TokenType::LeftBrace, TokenType::NewLine),
    )?;
    // Keep accepting a block whose opening brace is on its own line.
    if left_brace.token_type == TokenType::NewLine {
        tokens.skip_newlines();
        if tokens.peek_type() == Some(TokenType::LeftBrace) {
            left_brace = tokens.expect_type(TokenType::LeftBrace)?;
        }
    }
    let (body, proof, last_token) = if left_brace.token_type == TokenType::LeftBrace {
        let (statements, right_brace) = parse_block(tokens)?;
        let (proof, last_token) = parse_by_block(right_brace.clone(), tokens)?;
        (
            Some(Body {
                left_brace,
                statements,
                right_brace,
            }),
            proof,
            last_token,
        )
    } else {
        (None, None, typeclass.last_token().clone())
    };
    Ok(Statement {
        first_token: keyword,
        last_token,
        statement: StatementInfo::Instance(InstanceStatement {
            type_name,
            typeclass,
            body,
            proof,
        }),
    })
}

fn braced<'a>(a: &'a Arena<'a>, lines: impl IntoIterator<Item = Layout<'a>>) -> Layout<'a> {
    let mut inside = a.nil();
    for line in lines {
        inside = inside.append(a.hardline()).append(line);
    }
    a.text(" {")
        .append(inside.nest(4))
        .append(a.hardline())
        .append("}")
}

fn params<'a, T: fmt::Display>(
    a: &'a Arena<'a>,
    items: &[T],
    open: &'static str,
    close: &'static str,
) -> Layout<'a> {
    if items.is_empty() {
        return a.nil();
    }
    a.text(open)
        .append(a.intersperse(items.iter().map(|item| a.as_string(item)), ", "))
        .append(close)
}

fn comment<'a>(a: &'a Arena<'a>, text: &'a str) -> Layout<'a> {
    a.text(if text.is_empty() { "///" } else { "/// " })
        .append(text)
}

fn member<'a>(a: &'a Arena<'a>, docs: Option<&'a String>, signature: Layout<'a>) -> Layout<'a> {
    let mut out = a.nil();
    if let Some(text) = docs {
        for line in text.split('\n') {
            out = out.append(comment(a, line)).append(a.hardline());
        }
    }
    out.append(signature)
}

impl Statement {
    fn layout<'a>(&'a self, a: &'a Arena<'a>) -> Layout<'a> {
        use StatementInfo::*;
        let args = |items: &[Declaration]| Declaration::arguments(a, items);
        let types = |items: &[TypeParamExpr]| params(a, items, "[", "]");
        let value = |x: &'a Expression| braced(a, [x.layout(a)]);
        let body = |b: &'a Body| braced(a, b.statements.iter().map(|s| s.layout(a)));
        let proof = |b: &'a Option<Body>| match b {
            Some(b) => a.text(" by").append(body(b)),
            None => a.nil(),
        };
        match &self.statement {
            Let(s) => {
                let mut head = a
                    .text("let ")
                    .append(s.name_token.text())
                    .append(types(&s.type_params));
                if let Some(ty) = &s.type_expr {
                    head = head.append(": ").append(ty.layout(a));
                }
                head.append(" = ").append(s.value.layout(a))
            }
            Define(s) => a
                .text("define ")
                .append(s.name_token.text())
                .append(types(&s.type_params))
                .append(args(&s.args))
                .append(" -> ")
                .append(s.return_type.layout(a))
                .append(value(&s.return_value)),
            Theorem(s) => {
                let mut head = a.text(if s.axiomatic { "axiom" } else { "theorem" });
                if let Some(name) = s.name() {
                    head = head.append(" ").append(name);
                }
                head.append(types(&s.type_params))
                    .append(args(&s.args))
                    .append(value(&s.claim))
                    .append(proof(&s.body))
            }
            Claim(s) => s.claim.layout(a),
            Type(s) => a
                .text("type ")
                .append(s.name_token.text())
                .append(": ")
                .append(s.type_expr.layout(a)),
            ForAll(s) => a
                .text("forall")
                .append(args(&s.quantifiers))
                .append(body(&s.body)),
            If(s) => {
                let head = a
                    .text("if ")
                    .append(s.condition.layout(a))
                    .append(body(&s.body));
                if let Some(other) = &s.else_body {
                    head.append(" else").append(body(other))
                } else {
                    head
                }
            }
            Destructure(s) => a
                .text("let ")
                .append(s.function.layout(a))
                .append(params(a, &s.args, "(", ")"))
                .append(" = ")
                .append(s.value.layout(a))
                .append(proof(&s.body)),
            VariableSatisfy(s) => {
                let names = match s.declarations.as_slice() {
                    [one] => a.as_string(one),
                    many => args(many),
                };
                a.text("let ")
                    .append(names)
                    .append(" satisfy")
                    .append(value(&s.condition))
            }
            FunctionSatisfy(s) => {
                let (result, inputs) = s.declarations.split_last().expect("function has an output");
                a.text("let ")
                    .append(s.name_token.text())
                    .append(args(inputs))
                    .append(" -> ")
                    .append(a.as_string(result))
                    .append(" satisfy")
                    .append(value(&s.condition))
                    .append(proof(&s.body))
            }
            Structure(s) => {
                let fields = s.fields.iter().map(|(name, ty)| {
                    member(
                        a,
                        s.member_docs.get(name.text()),
                        a.text(name.text()).append(": ").append(ty.layout(a)),
                    )
                });
                let mut head = a
                    .text("structure ")
                    .append(s.name_token.text())
                    .append(types(&s.type_params))
                    .append(braced(a, fields));
                if let Some(constraint) = &s.constraint {
                    head = head.append(" constraint").append(value(constraint));
                }
                head.append(proof(&s.body))
            }
            Inductive(s) => {
                let constructors = s.constructors.iter().map(|(name, ty)| {
                    let label = a.text(name.text());
                    let signature = if let Some(ty) = ty {
                        label.append(ty.layout(a))
                    } else {
                        label
                    };
                    member(a, s.member_docs.get(name.text()), signature)
                });
                a.text("inductive ")
                    .append(s.name_token.text())
                    .append(types(&s.type_params))
                    .append(braced(a, constructors))
            }
            DocComment(text) => comment(a, text),
            Import(s) if s.names.is_empty() => a.text("import ").append(s.module_path()),
            Import(s) => a
                .text("from ")
                .append(s.module_path())
                .append(" import ")
                .append(a.intersperse(s.names.iter().map(|t| t.text()), ", ")),
            Attributes(s) => {
                let mut head = a.text(self.first_token.text()).append(" ");
                if let Some(name) = &s.instance_name {
                    head = head.append(name.text()).append(": ");
                }
                head.append(s.name_token.text())
                    .append(types(&s.type_params))
                    .append(body(&s.body))
            }
            Numerals(s) => a
                .text(self.first_token.text())
                .append(" ")
                .append(s.type_expr.layout(a)),
            Problem(b) => a.text("problem").append(body(b)),
            Typeclass(s) => {
                let mut head = a.text("typeclass ");
                if let Some(name) = &s.instance_name {
                    head = head.append(name.text()).append(": ");
                }
                head = head.append(s.typeclass_name.text());
                if !s.extends.is_empty() {
                    head = head
                        .append(" extends ")
                        .append(a.intersperse(s.extends.iter().map(|x| x.layout(a)), ", "));
                }
                if s.instance_name.is_none() {
                    return head;
                }
                let constants = s.constants.iter().map(|(name, ty)| {
                    member(
                        a,
                        s.member_docs.get(name.text()),
                        a.text(name.text()).append(": ").append(ty.layout(a)),
                    )
                });
                let conditions = s
                    .conditions
                    .iter()
                    .map(|c| member(a, s.member_docs.get(c.name.text()), c.layout(a)));
                head.append(braced(a, constants.chain(conditions)))
            }
            Instance(s) => {
                let mut head = a
                    .text("instance ")
                    .append(s.type_name.text())
                    .append(": ")
                    .append(s.typeclass.layout(a));
                if let Some(b) = &s.body {
                    head = head.append(body(b));
                }
                head.append(proof(&s.proof))
            }
            Match(s) => a
                .text("match ")
                .append(s.scrutinee.layout(a))
                .append(braced(
                    a,
                    s.cases
                        .iter()
                        .map(|(pattern, b)| pattern.layout(a).append(body(b))),
                )),
        }
    }

    /// Parse one statement. The second result contains a closing brace when a
    /// block ends. At end of input both results are empty. A statement normally
    /// consumes its trailing newline, while a block ends at its closing brace.
    pub fn parse(
        tokens: &mut TokenIter,
        in_block: bool,
    ) -> Result<(Option<Statement>, Option<Token>)> {
        loop {
            if let Some(token) = tokens.peek() {
                match token.token_type {
                    TokenType::DocComment => {
                        let token = tokens.next().unwrap();
                        let text = token.doc_comment_content().to_owned();
                        let statement = Statement {
                            first_token: token.clone(),
                            last_token: token,
                            statement: StatementInfo::DocComment(text),
                        };
                        return Ok((Some(statement), None));
                    }
                    TokenType::NewLine => {
                        tokens.next();
                        continue;
                    }
                    TokenType::Let => {
                        let keyword = tokens.next().unwrap();
                        let s = parse_let_statement(keyword, tokens)?;
                        return Ok((Some(s), None));
                    }
                    TokenType::Axiom => {
                        let keyword = tokens.next().unwrap();
                        let s = parse_theorem_statement(keyword, tokens, true)?;
                        return Ok((Some(s), None));
                    }
                    TokenType::Theorem => {
                        let keyword = tokens.next().unwrap();
                        let s = parse_theorem_statement(keyword, tokens, false)?;
                        return Ok((Some(s), None));
                    }
                    TokenType::Define => {
                        let keyword = tokens.next().unwrap();
                        let s = parse_define_statement(keyword, tokens)?;
                        return Ok((Some(s), None));
                    }
                    TokenType::Type => {
                        let keyword = tokens.next().unwrap();
                        let s = parse_type_statement(keyword, tokens)?;
                        return Ok((Some(s), None));
                    }
                    TokenType::RightBrace => {
                        if !in_block {
                            return Err(token.error("unmatched right brace at top level"));
                        }
                        let brace = tokens.next().unwrap();

                        return Ok((None, Some(brace)));
                    }
                    TokenType::ForAll => {
                        let keyword = tokens.next().unwrap();
                        let s = parse_forall_statement(keyword, tokens)?;
                        return Ok((Some(s), None));
                    }
                    TokenType::If => {
                        let keyword = tokens.next().unwrap();
                        let s = parse_if_statement(keyword, tokens)?;
                        return Ok((Some(s), None));
                    }
                    TokenType::Structure => {
                        let keyword = tokens.next().unwrap();
                        let s = parse_structure_statement(keyword, tokens)?;
                        return Ok((Some(s), None));
                    }
                    TokenType::Inductive => {
                        let keyword = tokens.next().unwrap();
                        let s = parse_inductive_statement(keyword, tokens)?;
                        return Ok((Some(s), None));
                    }
                    TokenType::Import => {
                        let keyword = tokens.next().unwrap();
                        let s = parse_import_statement(keyword, tokens)?;
                        return Ok((Some(s), None));
                    }
                    TokenType::Class | TokenType::Attributes => {
                        let keyword = tokens.next().unwrap();
                        let s = parse_attributes_statement(keyword, tokens)?;
                        return Ok((Some(s), None));
                    }
                    TokenType::Numerals => {
                        let keyword = tokens.next().unwrap();
                        let (type_expr, last_token) =
                            Expression::parse_type(tokens, Terminator::Is(TokenType::NewLine))?;
                        let ds = NumeralsStatement { type_expr };
                        let s = Statement {
                            first_token: keyword,
                            last_token,
                            statement: StatementInfo::Numerals(ds),
                        };
                        return Ok((Some(s), None));
                    }
                    TokenType::From => {
                        let keyword = tokens.next().unwrap();
                        let s = parse_from_statement(keyword, tokens)?;
                        return Ok((Some(s), None));
                    }
                    TokenType::Solve => {
                        let keyword = tokens.next().unwrap();
                        return Err(CompilationError::new(
                            &keyword,
                            &keyword,
                            "the 'solve' keyword is no longer supported",
                        ));
                    }
                    TokenType::Problem => {
                        let keyword = tokens.next().unwrap();
                        let left_brace = tokens.expect_type(TokenType::LeftBrace)?;
                        let (statements, right_brace) = parse_block(tokens)?;
                        let body = Body {
                            left_brace,
                            statements,
                            right_brace: right_brace.clone(),
                        };
                        let statement = StatementInfo::Problem(body);
                        let s = Statement {
                            first_token: keyword,
                            last_token: right_brace,
                            statement,
                        };
                        return Ok((Some(s), None));
                    }
                    TokenType::Typeclass => {
                        let keyword = tokens.next().unwrap();
                        let s = parse_typeclass_statement(keyword, tokens)?;
                        return Ok((Some(s), None));
                    }
                    TokenType::Instance => {
                        let keyword = tokens.next().unwrap();
                        let statement = parse_instance_statement(keyword, tokens)?;
                        return Ok((Some(statement), None));
                    }
                    TokenType::Match => {
                        let keyword = tokens.next().unwrap();
                        let s = parse_match_statement(keyword, tokens)?;
                        return Ok((Some(s), None));
                    }
                    _ => {
                        if !in_block {
                            return Err(token.error("unexpected token at the top level"));
                        }
                        let first_token = tokens.peek().unwrap().clone();
                        let (claim, token) = Expression::parse_value(
                            tokens,
                            Terminator::Or(TokenType::NewLine, TokenType::RightBrace),
                        )?;
                        let block_ended = token.token_type == TokenType::RightBrace;
                        let brace = if block_ended { Some(token) } else { None };
                        let last_token = claim.last_token().clone();
                        let se = StatementInfo::Claim(ClaimStatement { claim });
                        let s = Statement {
                            first_token,
                            last_token,
                            statement: se,
                        };
                        return Ok((Some(s), brace));
                    }
                }
            } else {
                return Ok((None, None));
            }
        }
    }

    /// Parse a statement from source text.
    pub fn parse_str(input: &str) -> Result<Statement> {
        Self::parse_str_with_options(input, false)
    }

    /// Parse one complete statement. Block syntax permits bare claims, but
    /// a proof line must not close the enclosing block or hide a second line.
    pub fn parse_str_with_options(input: &str, in_block: bool) -> Result<Statement> {
        let mut tokens = TokenIter::new(Token::scan(input));
        let (statement, brace) = Self::parse(&mut tokens, in_block)?;
        if let Some(end) = brace {
            return Err(end.error("unexpected closing brace"));
        }
        let statement = statement.ok_or_else(|| tokens.error("expected a statement"))?;
        tokens.skip_newlines();
        if tokens.peek().is_some() {
            return Err(tokens.error("expected exactly one statement"));
        }
        Ok(statement)
    }

    /// Return the source range including the last token.
    pub fn range(&self) -> Range {
        Range {
            start: self.first_token.start_pos(),
            end: self.last_token.end_pos(),
        }
    }

    /// Return the zero-based line of the first token.
    pub fn first_line(&self) -> u32 {
        self.first_token.start_pos().line
    }

    /// Return the zero-based line of the last token.
    pub fn last_line(&self) -> u32 {
        self.last_token.end_pos().line
    }
}

#[cfg(test)]
mod tests;
