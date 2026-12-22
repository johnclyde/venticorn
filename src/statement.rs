// Modified for Venticorn.

use tower_lsp::lsp_types::Range;

use crate::compilation::{Error, ErrorSource, Result};
use crate::expression::{Declaration, Expression, Terminator, TypeParamExpr};
use crate::token::{Token, TokenIter, TokenType};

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

fn comment_text(token: &Token) -> &str {
    // Keep Markdown indentation, tabs and trailing hard line breaks.
    let content = &token.text()[3..];
    content.strip_prefix(' ').unwrap_or(content)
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
        self.components
            .iter()
            .map(Token::text)
            .collect::<Vec<_>>()
            .join(".")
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

/// A `solve` block that seeks an equality for the given expression.
pub struct SolveStatement {
    /// The expression we are trying to find equalities for.
    pub target: Expression,

    /// Statements used to solve the problem.
    pub body: Body,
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
    fn error(&self, message: &str) -> Error {
        Error::new(&self.first_token, &self.last_token, message)
    }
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
    VariableSatisfy(VariableSatisfyStatement),
    FunctionSatisfy(FunctionSatisfyStatement),
    Structure(StructureStatement),
    Inductive(InductiveStatement),
    Import(ImportStatement),
    Attributes(AttributesStatement),
    Numerals(NumeralsStatement),
    Solve(SolveStatement),
    /// A collection of statements under the `problem` keyword.
    Problem(Body),
    /// Check the contents in an isolated scope without admitting any theorem.
    Todo(Body),
    Match(MatchStatement),
    Typeclass(TypeclassStatement),
    Instance(InstanceStatement),
}

const ONE_INDENT: &str = "    ";

fn add_indent(indentation: &str) -> String {
    format!("{}{}", indentation, ONE_INDENT)
}

/// Writes out a block, starting with the space before the open-brace, indenting the rest.
/// Does not write a trailing newline.
fn write_block(f: &mut fmt::Formatter, statements: &[Statement], indentation: &str) -> fmt::Result {
    write!(f, " {{\n")?;
    let new_indentation = add_indent(indentation);
    for s in statements {
        s.fmt_helper(f, &new_indentation)?;
        write!(f, "\n")?;
    }
    write!(f, "{}}}", indentation)
}

impl fmt::Display for Statement {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        self.fmt_helper(f, "")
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
        Some(TokenType::LeftParen) | Some(TokenType::LeftBrace) | Some(TokenType::LessThan) => None,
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
fn parse_let_statement(keyword: Token, tokens: &mut TokenIter) -> Result<Statement> {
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
    while let Some(token) = tokens.peek() {
        match token.token_type {
            TokenType::NewLine | TokenType::DocComment => {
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
    loop {
        let next_type = match tokens.peek() {
            Some(token) => token.token_type,
            None => break,
        };
        match next_type {
            TokenType::NewLine | TokenType::DocComment => {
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
                    }),
                });
            }
            _ => {}
        }
        let name_token = tokens.expect_variable_name(true)?;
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
    let type_params = TypeParamExpr::parse_list(tokens)?;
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

/// Parses a solve statement where the "solve" keyword has already been found.
fn parse_solve_statement(keyword: Token, tokens: &mut TokenIter) -> Result<Statement> {
    let (target, _) = Expression::parse_value(tokens, Terminator::Is(TokenType::By))?;
    let left_brace = tokens.expect_type(TokenType::LeftBrace)?;
    let (statements, right_brace) = parse_block(tokens)?;
    let body = Body {
        left_brace,
        statements,
        right_brace: right_brace.clone(),
    };
    let ss = SolveStatement { target, body };
    let s = Statement {
        first_token: keyword,
        last_token: right_brace,
        statement: StatementInfo::Solve(ss),
    };
    Ok(s)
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
                pending.push(token.line_number, comment_text(&token));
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
                Some(TokenType::LessThan) => {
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

fn write_type_params<T: fmt::Display>(f: &mut fmt::Formatter, type_params: &[T]) -> fmt::Result {
    if type_params.len() == 0 {
        return Ok(());
    }
    write!(f, "<")?;
    for (i, param) in type_params.iter().enumerate() {
        if i > 0 {
            write!(f, ", ")?;
        }
        write!(f, "{}", param)?;
    }
    write!(f, ">")?;
    Ok(())
}

fn write_args(f: &mut fmt::Formatter, args: &[Declaration]) -> fmt::Result {
    if args.len() == 0 {
        return Ok(());
    }
    write!(f, "(")?;
    for (i, arg) in args.iter().enumerate() {
        if i > 0 {
            write!(f, ", ")?;
        }
        write!(f, "{}", arg)?;
    }
    write!(f, ")")?;
    Ok(())
}

/// Writes the parameters, arguments and claim after a theorem's name.
fn write_theorem(
    f: &mut fmt::Formatter,
    indentation: &str,
    type_params: &[TypeParamExpr],
    args: &[Declaration],
    claim: &Expression,
) -> fmt::Result {
    write_type_params(f, type_params)?;
    write_args(f, args)?;
    write!(
        f,
        " {{\n{}{}\n{}}}",
        add_indent(indentation),
        claim,
        indentation
    )
}

impl Statement {
    fn fmt_helper(&self, f: &mut fmt::Formatter, indentation: &str) -> fmt::Result {
        write!(f, "{}", indentation)?;
        match &self.statement {
            StatementInfo::Let(ls) => {
                write!(f, "let {}", ls.name_token.text())?;
                write_type_params(f, &ls.type_params)?;
                if let Some(ty) = &ls.type_expr {
                    write!(f, ": {}", ty)?;
                }
                write!(f, " = ")?;
                ls.value.write_indented(f, indentation)
            }

            StatementInfo::Define(ds) => {
                let new_indentation = add_indent(indentation);
                write!(f, "define {}", ds.name_token.text())?;
                write_type_params(f, &ds.type_params)?;
                write_args(f, &ds.args)?;
                write!(f, " -> {} {{\n{}", ds.return_type, new_indentation)?;
                ds.return_value.write_indented(f, &new_indentation)?;
                write!(f, "\n{}}}", indentation)
            }

            StatementInfo::Theorem(ts) => {
                if ts.axiomatic {
                    write!(f, "axiom")?;
                } else {
                    write!(f, "theorem")?;
                }
                if let Some(name) = ts.name() {
                    write!(f, " {}", name)?;
                }
                write_theorem(f, indentation, &ts.type_params, &ts.args, &ts.claim)?;
                if let Some(body) = &ts.body {
                    write!(f, " by")?;
                    write_block(f, &body.statements, indentation)?;
                }
                Ok(())
            }

            StatementInfo::Claim(ps) => {
                write!(f, "{}", ps.claim)?;
                Ok(())
            }

            StatementInfo::Type(ts) => {
                write!(f, "type {}: {}", ts.name_token.text(), ts.type_expr)
            }

            StatementInfo::ForAll(fas) => {
                write!(f, "forall")?;
                write_args(f, &fas.quantifiers)?;
                write_block(f, &fas.body.statements, indentation)
            }

            StatementInfo::If(is) => {
                write!(f, "if {}", is.condition)?;
                write_block(f, &is.body.statements, indentation)?;
                if let Some(else_body) = &is.else_body {
                    write!(f, " else")?;
                    write_block(f, &else_body.statements, indentation)?;
                }
                Ok(())
            }

            StatementInfo::VariableSatisfy(vss) => {
                let new_indentation = add_indent(indentation);
                write!(f, "let ")?;
                if vss.declarations.len() == 1 {
                    write!(f, "{}", vss.declarations[0])?;
                } else {
                    write_args(f, &vss.declarations)?;
                }
                write!(
                    f,
                    " satisfy {{\n{}{}\n{}}}",
                    &new_indentation, vss.condition, indentation
                )
            }

            StatementInfo::FunctionSatisfy(fss) => {
                let new_indentation = add_indent(indentation);
                write!(f, "let {}", fss.name_token.text())?;
                let i = fss.declarations.len() - 1;
                write_args(f, &fss.declarations[..i])?;
                write!(f, " -> {} satisfy {{\n", fss.declarations[i],)?;
                write!(f, "{}{}\n", new_indentation, fss.condition)?;
                write!(f, "{}}}", indentation)?;
                if let Some(body) = &fss.body {
                    write!(f, " by")?;
                    write_block(f, &body.statements, indentation)?;
                }
                Ok(())
            }

            StatementInfo::Structure(ss) => {
                let new_indentation = add_indent(indentation);
                write!(f, "structure {}", ss.name_token.text())?;
                write_type_params(f, &ss.type_params)?;
                write!(f, " {{\n")?;
                for (name, type_expr) in &ss.fields {
                    write!(f, "{}{}: {}\n", new_indentation, name, type_expr)?;
                }
                write!(f, "{}}}", indentation)?;
                if let Some(constraint) = &ss.constraint {
                    write!(
                        f,
                        " constraint {{\n{}{}\n{}}}",
                        new_indentation, constraint, indentation
                    )?;
                }
                if let Some(body) = &ss.body {
                    write!(f, " by")?;
                    write_block(f, &body.statements, indentation)?;
                }
                Ok(())
            }

            StatementInfo::Inductive(is) => {
                let new_indentation = add_indent(indentation);
                write!(f, "inductive {}", is.name_token.text())?;
                write_type_params(f, &is.type_params)?;
                writeln!(f, " {{")?;
                for (name, type_expr) in &is.constructors {
                    match type_expr {
                        Some(te) => write!(f, "{}{}{}\n", new_indentation, name, te)?,
                        None => write!(f, "{}{}\n", new_indentation, name)?,
                    }
                }
                write!(f, "{}}}", indentation)
            }

            StatementInfo::DocComment(text) => {
                if text.is_empty() {
                    write!(f, "///")
                } else {
                    write!(f, "/// {text}")
                }
            }

            StatementInfo::Import(is) => {
                if is.names.is_empty() {
                    write!(f, "import {}", is.module_path())
                } else {
                    let names = is
                        .names
                        .iter()
                        .map(|t| t.text())
                        .collect::<Vec<_>>()
                        .join(", ");
                    write!(f, "from {} import {}", is.module_path(), names)
                }
            }

            StatementInfo::Attributes(attributes) => {
                write!(f, "{} ", self.first_token.text())?;
                if let Some(representative) = &attributes.instance_name {
                    write!(f, "{}: ", representative.text())?;
                }
                write!(f, "{}", attributes.name_token.text())?;
                write_type_params(f, &attributes.type_params)?;
                write_block(f, &attributes.body.statements, indentation)
            }

            StatementInfo::Numerals(ds) => {
                write!(f, "default {}", ds.type_expr)
            }

            StatementInfo::Solve(ss) => {
                write!(f, "solve {} by", ss.target)?;
                write_block(f, &ss.body.statements, indentation)
            }

            StatementInfo::Todo(body) => {
                write!(f, "todo")?;
                write_block(f, &body.statements, indentation)
            }
            StatementInfo::Problem(body) => {
                write!(f, "problem")?;
                write_block(f, &body.statements, indentation)
            }

            StatementInfo::Typeclass(ts) => {
                write!(f, "typeclass ")?;
                if let Some(name) = &ts.instance_name {
                    write!(f, "{}: ", name)?;
                }
                write!(f, "{}", ts.typeclass_name)?;
                for (i, base) in ts.extends.iter().enumerate() {
                    let separator = if i == 0 { " extends " } else { ", " };
                    write!(f, "{}{}", separator, base)?;
                }
                if ts.instance_name.is_none() {
                    return Ok(());
                }
                let member_indent = add_indent(indentation);
                writeln!(f, " {{")?;
                let write_docs = |f: &mut fmt::Formatter, name: &Token| -> fmt::Result {
                    if let Some(text) = ts.member_docs.get(name.text()) {
                        for line in text.split('\n') {
                            let gap = if line.is_empty() { "" } else { " " };
                            writeln!(f, "{member_indent}///{gap}{line}")?;
                        }
                    }
                    Ok(())
                };
                for (name, type_expr) in &ts.constants {
                    write_docs(f, name)?;
                    writeln!(f, "{}{}: {}", member_indent, name, type_expr)?;
                }
                for theorem in &ts.conditions {
                    write_docs(f, &theorem.name)?;
                    write!(f, "{}{}", member_indent, theorem.name)?;
                    write_theorem(f, &member_indent, &[], &theorem.args, &theorem.claim)?;
                    writeln!(f)?;
                }
                write!(f, "{}}}", indentation)
            }

            StatementInfo::Instance(instance) => {
                write!(f, "instance {}: {}", instance.type_name, instance.typeclass)?;
                if let Some(body) = &instance.body {
                    write_block(f, &body.statements, indentation)?;
                }
                if let Some(proof) = &instance.proof {
                    write!(f, " by")?;
                    write_block(f, &proof.statements, indentation)?;
                }
                Ok(())
            }

            StatementInfo::Match(ms) => {
                let case_indentation = add_indent(indentation);
                write!(f, "match {} {{", ms.scrutinee)?;
                for (pattern, body) in &ms.cases {
                    write!(f, "\n{}{}", case_indentation, pattern)?;
                    write_block(f, &body.statements, &case_indentation)?;
                }
                write!(f, "\n{}}}", indentation)
            }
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
                        let text = comment_text(&token).to_owned();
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
                        let s = parse_solve_statement(keyword, tokens)?;
                        return Ok((Some(s), None));
                    }
                    TokenType::Problem | TokenType::Todo => {
                        let keyword = tokens.next().unwrap();
                        let left_brace = tokens.expect_type(TokenType::LeftBrace)?;
                        let (statements, right_brace) = parse_block(tokens)?;
                        let body = Body {
                            left_brace,
                            statements,
                            right_brace: right_brace.clone(),
                        };
                        let statement = if keyword.token_type == TokenType::Todo {
                            StatementInfo::Todo(body)
                        } else {
                            StatementInfo::Problem(body)
                        };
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
        let tokens = Token::scan(input);
        let mut tokens = TokenIter::new(tokens);
        match Statement::parse(&mut tokens, false)? {
            (Some(statement), _) => Ok(statement),
            _ => panic!("expected statement, got EOF"),
        }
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
mod tests {
    use super::*;
    use indoc::indoc;

    fn should_parse(input: &str) -> Statement {
        match Statement::parse_str(input) {
            Ok(statement) => statement,
            Err(e) => panic!("failed to parse {}: {}", input, e),
        }
    }

    fn ok(input: &str) {
        let statement = should_parse(input);
        assert_eq!(input, statement.to_string());
    }

    // Expects an error parsing the input into a statement, but not a lex error
    fn fail(input: &str) {
        if Statement::parse_str(input).is_ok() {
            panic!("statement parsed okay but we expected error:\n{}\n", input);
        }
    }

    fn fail_with(input: &str, expected_error: &str) {
        match Statement::parse_str(input) {
            Ok(statement) => panic!("expected failure but got statement: {}", statement),
            Err(e) => {
                if !e.to_string().contains(expected_error) {
                    panic!("expected error '{}', got '{}'", expected_error, e);
                }
            }
        }
    }

    #[test]
    fn anonymous_theorem_syntax_round_trips() {
        for source in [
            "theorem { true }",
            "theorem(a: Bool, b: Bool) { a = b or a or b }",
            "theorem<T>(value: T) { value = value }",
            "axiom { true }",
        ] {
            let statement = Statement::parse_str(source).unwrap();
            let reparsed = Statement::parse_str(&statement.to_string()).unwrap();
            assert_eq!(statement.to_string(), reparsed.to_string());
        }
    }

    #[test]
    fn test_definition_statements() {
        ok("let a: int = x + 2");
        ok("let f: int -> bool = compose(g, h)");
        ok("let f: int -> int = function(x: int) {\n    x + 1\n}");
        ok("let g: (int, int, int) -> bool = swap(h)");
        ok(indoc! {"
        define orx(p: bool, q: bool) -> bool {
            (not p implies q)
        }"});
        ok(indoc! {"
        define andx(p: bool, q: bool) -> bool {
            not (p implies not q)
        }"});
        ok(indoc! {"
        define iff_func(p: bool, q: bool) -> bool {
            (p implies q) and (q implies p)
        }"});
    }

    #[test]
    fn test_theorem_statements() {
        ok(indoc! {"axiom simplification {
            p implies (q implies p)
        }"});
        ok(indoc! {"axiom distribution {
            (p implies (q implies r)) implies ((p implies q) implies (p implies r))
        }"});
        ok(indoc! {"axiom contraposition {
            (not p implies not q) implies (q implies p)
        }"});
        ok(indoc! {"theorem and_comm {
            p and q iff q and p
        }"});
        ok(indoc! {"theorem and_assoc {
            (p and q) and r iff p and (q and r)
        }"});
        ok(indoc! {"theorem or_comm {
            p or q iff q or p
        }"});
        ok(indoc! {"theorem or_assoc {
            (p or q) or r iff p or (q or r)
        }"});
        ok(indoc! {"theorem suc_gt_zero(x: nat) {
            suc(x) > 0
        }"});
    }

    #[test]
    fn test_prop_statements() {
        ok(indoc! {"
        theorem goal {
            true
        } by {
            p implies p
        }"});
    }

    #[test]
    fn test_forall_statements() {
        ok(indoc! {"
            forall(x: Nat) {
                f(x) implies f(suc(x))
            }"});
    }

    #[test]
    fn definitions_indent_both_branches_of_a_conditional() {
        ok("define flip(x: Bool) -> Bool {\n    if x {\n        false\n    } else {\n        true\n    }\n}");
    }

    #[test]
    fn test_forall_value_in_statement() {
        ok("let p: bool = forall(b: bool) {\n    b or not b\n}");
    }

    #[test]
    fn test_nat_ac_statements() {
        ok("type Nat: axiom");
        ok("let suc: Nat -> Nat = axiom");
        ok(indoc! {"
        axiom suc_injective(x: Nat, y: Nat) {
            suc(x) = suc(y) implies x = y
        }"});
        ok(indoc! {"
        axiom suc_neq_zero(x: Nat) {
            suc(x) != 0
        }"});
        ok(indoc! {"
            axiom induction(f: Nat -> bool, n: Nat) {
                f(0) and forall(k: Nat) { f(k) implies f(suc(k)) } implies f(n)
            }"});
        ok(indoc! {"
        define recursion(f: Nat -> Nat, a: Nat, n: Nat) -> Nat {
            axiom
        }"});
        ok(indoc! {"
        axiom recursion_base(f: Nat -> Nat, a: Nat) {
            recursion(f, a, 0) = a
        }"});
        ok(indoc! {"
            axiom recursion_step(f: Nat -> Nat, a: Nat, n: Nat) {
                recursion(f, a, suc(n)) = f(recursion(f, a, n))
            }"});
        ok(indoc! {"
        define add(x: Nat, y: Nat) -> Nat {
            recursion(suc, x, y)
        }"});
        ok(indoc! {"
        theorem add_zero_right(a: Nat) {
            add(a, 0) = a
        }"});
        ok(indoc! {"
        theorem add_zero_left(a: Nat) {
            add(0, a) = a
        }"});
        ok(indoc! {"
        theorem add_suc_right(a: Nat, b: Nat) {
            add(a, suc(b)) = suc(add(a, b))
        }"});
        ok(indoc! {"
        theorem add_suc_left(a: Nat, b: Nat) {
            add(suc(a), b) = suc(add(a, b))
        }"});
        ok(indoc! {"
        theorem add_comm(a: Nat, b: Nat) {
            add(a, b) = add(b, a)
        }"});
        ok(indoc! {"
            theorem add_assoc(a: Nat, b: Nat, c: Nat) {
                add(a, add(b, c)) = add(add(a, b), c)
            }"});
    }

    #[test]
    fn todo_requires_a_braced_statement_body() {
        ok("todo {\n    theorem later {\n        false\n    }\n}");
        fail("todo");
        fail("todo {");
    }

    #[test]
    fn test_block_parsing() {
        ok(indoc! {"
            theorem foo {
                bar
            } by {
                baz
            }"});
        fail(indoc! {"
            foo {
                bar
            }"});
    }

    #[test]
    fn test_by_on_next_line() {
        let statement = should_parse(indoc! {"
            theorem foo { bar }
            by {
                baz
            }"});
        let expected = indoc! {"
        theorem foo {
            bar
        } by {
            baz
        }"};
        assert_eq!(expected, statement.to_string());
    }

    #[test]
    fn test_statement_errors() {
        fail("+ + +");
        fail("let p: Bool =");
        fail("let p: Bool = (");
        fail("let p: Bool = (x + 2");
        fail("let p: Bool = x + 2)");
    }

    #[test]
    fn test_declared_variable_names_lowercased() {
        ok("let p: Bool = true");
        fail("let P: Bool = true");
    }

    #[test]
    fn test_defined_variable_names_lowercased() {
        ok(indoc! {"
        define foo(x: Bool) -> Bool {
            true
        }"});
        fail("define Foo(x: Bool) -> Bool: true");
    }

    #[test]
    fn test_theorem_names_lowercased() {
        ok(indoc! {"
        theorem foo {
            true
        }"});
        fail("theorem Foo: true");
    }

    #[test]
    fn test_structure_names_titlecased() {
        ok(indoc! {"
        structure Foo {
            bar: Nat
        }"});
        fail(indoc! {"
        structure foo {
            bar: Nat
        }"});
    }

    #[test]
    fn test_type_names_titlecased() {
        ok("type Foo: axiom");
        fail("type foo: axiom");
    }

    #[test]
    fn test_only_declarations_in_signatures() {
        fail("theorem foo(x: int, x > 0): x + 1 > 0");
    }

    #[test]
    fn test_single_line_forall() {
        should_parse("forall(x: Nat) { f(x) implies f(suc(x)) }");
    }

    #[test]
    fn test_variable_satisfy_statement() {
        ok(indoc! {"
        let x: Nat satisfy {
            x > 0
        }"});
    }

    #[test]
    fn test_variable_satisfy_multivar_statement() {
        ok(indoc! {"
        let (x: Nat, y: Nat) satisfy {
            x > y
        }"});
    }

    #[test]
    fn test_single_line_variable_satisfy_statement() {
        should_parse("let x: Nat satisfy { x > 0 }");
    }

    #[test]
    fn test_single_line_variable_satisfy_multivar_statement() {
        should_parse("let (x: Nat, y: Nat) satisfy { x > y }");
    }

    #[test]
    fn test_function_satisfy_statement() {
        ok(indoc! {"
        let foo(a: Nat, m: Nat) -> r: Nat satisfy {
            r = a + m
        }"});
    }

    #[test]
    fn test_function_satisfy_statement_with_by_block() {
        ok(indoc! {"
        let foo(a: Nat, m: Nat) -> r: Nat satisfy {
            r > a + m
        } by {
            a + m + 1 > a + m
        }"});
    }

    #[test]
    fn test_if_statement() {
        ok(indoc! {"
        if x > 1 {
            x > 0
        }"});
    }

    #[test]
    fn test_structure_statement() {
        ok(indoc! {"
        structure NatPair {
            first: Nat
            second: Nat
        }"});
    }

    #[test]
    fn test_no_empty_structures() {
        fail("structure Foo {}");
    }

    #[test]
    fn test_structure_fields_need_newlines() {
        fail("structure Foo { bar: Nat }");
    }

    #[test]
    fn test_structure_fields_capitalized_correctly() {
        fail(indoc! {"
        structure fooBar {
            foo: Bar
        }"});
        fail(indoc! {"
        structure FooBar {
            Foo: Bar
        }"});
    }

    #[test]
    fn test_inductive_statement() {
        ok(indoc! {"
        inductive Nat {
            zero
            suc(Nat)
        }"});
    }

    #[test]
    fn test_parsing_parametrized_inductive_statement() {
        ok(indoc! {"
        inductive List<T> {
            nil
            cons(T, List<T>)
        }"});
        ok(indoc! {"
        inductive Choice<T: Marked, U> {
            left(T)
            right(U)
        }"});
        fail("inductive List<T { nil }");
    }

    #[test]
    fn test_no_empty_inductive_statements() {
        fail("inductive Nat {}");
    }

    #[test]
    fn test_inductive_fields_need_newlines() {
        fail("inductive Nat { zero }");
    }

    #[test]
    fn test_parametric_theorem() {
        ok(indoc! {"
        axiom recursion_base<T>(f: T -> T, a: T) {
            recursion(f, a, 0) = a
        }"});
    }

    #[test]
    fn test_parametric_definition() {
        ok(indoc! {"
        define recursion<T>(f: T -> T, a: T, n: Nat) -> Nat {
            axiom
        }"});
    }

    #[test]
    fn test_import_statement() {
        ok("import foo.bar.baz");
    }

    #[test]
    fn test_if_else_statement() {
        ok(indoc! {"
        if foo(x) {
            bar(x)
        } else {
            qux(x)
        }"});
    }

    #[test]
    fn test_no_lone_else_statement() {
        fail("else { qux(x) }");
    }

    #[test]
    fn attributes_keep_their_keyword() {
        ok(indoc! {"
        attributes Foo {
            let value: Foo = axiom
        }"});
    }

    #[test]
    fn test_class_statement() {
        ok(indoc! {"
        class Foo {
            let blorp: Foo = axiom
            let 0: Foo = axiom
        }"});
    }

    #[test]
    fn test_from_statement() {
        ok("from foo import bar");
        ok("from foo.bar import baz");
        ok("from foo.bar.qux import baz, zip");
        fail("from foo");
    }

    #[test]
    fn test_solve_statement() {
        ok(indoc! {"
        solve x by {
            x = 2
        }"});
    }

    #[test]
    fn test_solve_infix_expression() {
        ok(indoc! {"
        solve 1 - 1 by {
            1 - 1 = 0
        }"});
    }

    #[test]
    fn test_failing_early_on_bad_define_syntax() {
        fail_with(
            indoc! {"
        define foo(x: Nat) -> Nat: bar
        baz(qux)
        zip(dash)
        fo(fum)
        "},
            "unexpected token",
        );
    }

    #[test]
    fn test_parsing_match_statement() {
        ok(indoc! {"
            match x {
                Foo.bar {
                    baz
                }
                Foo.qux {
                    zip
                }
            }"});
    }
    #[test]
    fn test_match_statement_ast_formatting() {
        let original = should_parse("if Foo.bar { baz }");
        let StatementInfo::If(branch) = original.statement else {
            panic!("expected an if statement fixture");
        };
        let statement = Statement {
            first_token: TokenType::Match.new_token("match"),
            last_token: original.last_token,
            statement: StatementInfo::Match(MatchStatement {
                scrutinee: Expression::Singleton(TokenType::Identifier.new_token("x")),
                cases: vec![(branch.condition, branch.body)],
            }),
        };
        assert_eq!(
            statement.to_string(),
            indoc! {"
            match x {
                Foo.bar {
                    baz
                }
            }"}
        );
    }
    #[test]
    fn test_match_statement_consumes_closing_brace() {
        let input = "match x { Foo.bar { true } }\ntheorem after { true }";
        let mut tokens = TokenIter::new(Token::scan(input));
        let (statement, brace) = Statement::parse(&mut tokens, false).unwrap();
        let statement = statement.unwrap();
        assert!(matches!(statement.statement, StatementInfo::Match(_)));
        assert!(brace.is_none());
        assert_eq!(statement.range().end.character, 28);
        let (after, brace) = Statement::parse(&mut tokens, false).unwrap();
        assert!(matches!(
            after.unwrap().statement,
            StatementInfo::Theorem(_)
        ));
        assert!(brace.is_none());
        let (end, brace) = Statement::parse(&mut tokens, false).unwrap();
        assert!(end.is_none() && brace.is_none());
    }

    #[test]
    fn test_match_statement_requires_cases_and_closing_brace() {
        fail_with("match x {}", "match must have cases");
        fail_with("match x { Foo.bar { true }", "unterminated match statement");
        fail("match x { Foo.bar { true");
    }
    #[test]
    fn test_nested_match_statement_formatting() {
        ok(indoc! {"
            forall(x: Foo) {
                match x {
                    Foo.bar(b) {
                        match b {
                            Bar.baz {
                                true
                            }
                        }
                        b = b
                    }
                    Foo.qux {
                        true
                    }
                }
                x = x
            }"});
    }

    #[test]
    fn test_parsing_structure_with_constraint() {
        ok(indoc! {"
        structure Foo {
            bar: Nat
            baz: Nat
        } constraint {
            bar > baz
        }"});
    }

    #[test]
    fn test_parsing_structure_with_constraint_and_by() {
        ok(indoc! {"
        structure Foo {
            bar: Nat
            baz: Nat
        } constraint {
            bar > baz
        } by {
            1 > 0
        }"});
    }

    #[test]
    fn test_parsing_parametrized_let_statements() {
        ok("let foo<T>: T = bar<T>");
        ok("let foo<T: Thing>: T = bar<T>");
        ok("let same<T: Thing, U>: Bool = true");
        fail_with(
            "let x<T>: T satisfy { true }",
            "witness declarations cannot have type parameters",
        );
    }
    #[test]
    fn doc_comments_remove_at_most_one_separator_space() {
        for (source, expected) in [
            ("///text", "text"),
            ("/// text", "text"),
            ("///  text  ", " text  "),
            ("///\ttext", "\ttext"),
            ("///   ", "  "),
        ] {
            let s = Statement::parse_str(source).unwrap();
            let printed = s.to_string();
            for parsed in [s, Statement::parse_str(&printed).unwrap()] {
                assert!(
                    matches!(parsed.statement, StatementInfo::DocComment(text) if text == expected)
                );
            }
        }
    }

    #[test]
    fn documentation_is_a_positioned_non_executable_statement() {
        let s = Statement::parse_str("  ///  Example text  ").unwrap();
        assert_eq!(s.to_string(), "///  Example text  ");
        assert_eq!(s.range().start.character, 2);
        assert!(
            matches!(s.statement, StatementInfo::DocComment(text) if text == " Example text  ")
        );
        ok("///");
    }
    #[test]
    fn comments_before_continuations_do_not_split_statements() {
        let theorem = should_parse("theorem yes { true }\n/// Proof note\nby {\n true\n}");
        assert!(matches!(theorem.statement, StatementInfo::Theorem(ts) if ts.body.is_some()));
        let branches = should_parse("if true {\n true\n}\n/// Branch note\nelse {\n true\n}");
        assert!(matches!(branches.statement, StatementInfo::If(s) if s.else_body.is_some()));
        let mut tokens =
            TokenIter::new(Token::scan("theorem yes { true }\n/// Next\nlet x = true"));
        Statement::parse(&mut tokens, false).unwrap();
        assert_eq!(tokens.peek_type(), Some(TokenType::DocComment));
    }
}
