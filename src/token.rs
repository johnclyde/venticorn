// Modified for Venticorn: match syntax and highlighting.
use std::collections::{BTreeMap, VecDeque};
use std::fmt;
use std::sync::{Arc, OnceLock};

use tower_lsp::lsp_types::{Position, Range, SemanticTokenType};

use crate::compilation::{CompilationError, ErrorSource, Result};

#[derive(Copy, Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum TokenType {
    Identifier,
    Invalid,
    LeftParen,
    RightParen,
    LeftBracket,
    RightBracket,
    LeftBrace,
    RightBrace,
    /// A standalone line beginning with three slashes.
    DocComment,
    Lib,
    NewLine,
    Comma,
    Colon,
    Dot,
    RightArrow,
    Not,
    Or,
    And,
    LeftRightArrow,
    Iff,
    Equals,
    NotEquals,
    GreaterThan,
    LessThan,
    GreaterThanOrEquals,
    LessThanOrEquals,
    Plus,
    Minus,
    Let,
    Axiom,
    Define,
    Theorem,
    Type,
    ForAll,
    Exists,
    If,
    By,
    Function,
    Structure,
    Import,
    True,
    False,
    Else,
    Class,
    Attributes,
    Asterisk,
    Percent,
    Slash,
    Union,
    Intersection,
    Backslash,
    ElemOf,
    NotElemOf,
    Contains,
    NotContains,
    SubsetEq,
    SupersetEq,
    Subset,
    Superset,
    QuestionMark,
    Numeral,
    Numerals,
    From,
    Solve,
    Problem,
    Satisfy,
    SelfToken,
    Inductive,
    Match,
    Constraint,
    Implies,
    Typeclass,
    Extends,
    Instance,
}

// Add a new token here if there's an alphabetical name for it.
pub fn keyword_map() -> &'static BTreeMap<&'static str, TokenType> {
    static KEYWORD_MAP: OnceLock<BTreeMap<&'static str, TokenType>> = OnceLock::new();
    KEYWORD_MAP.get_or_init(|| {
        BTreeMap::from([
            ("let", TokenType::Let),
            ("axiom", TokenType::Axiom),
            ("define", TokenType::Define),
            ("theorem", TokenType::Theorem),
            ("type", TokenType::Type),
            ("forall", TokenType::ForAll),
            ("exists", TokenType::Exists),
            ("if", TokenType::If),
            ("by", TokenType::By),
            ("function", TokenType::Function),
            ("structure", TokenType::Structure),
            ("import", TokenType::Import),
            ("true", TokenType::True),
            ("false", TokenType::False),
            ("else", TokenType::Else),
            ("class", TokenType::Class),
            ("attributes", TokenType::Attributes),
            ("numerals", TokenType::Numerals),
            ("from", TokenType::From),
            ("solve", TokenType::Solve),
            ("problem", TokenType::Problem),
            ("satisfy", TokenType::Satisfy),
            ("and", TokenType::And),
            ("or", TokenType::Or),
            ("not", TokenType::Not),
            ("self", TokenType::SelfToken),
            ("inductive", TokenType::Inductive),
            ("match", TokenType::Match),
            ("constraint", TokenType::Constraint),
            ("implies", TokenType::Implies),
            ("iff", TokenType::Iff),
            ("typeclass", TokenType::Typeclass),
            ("extends", TokenType::Extends),
            ("lib", TokenType::Lib),
            ("instance", TokenType::Instance),
        ])
    })
}

// Bool is a built-in type rather than a keyword.
pub fn keywords_with_prefix(prefix: &str) -> impl Iterator<Item = &str> {
    keyword_map()
        .range(prefix..)
        .take_while(move |(word, _)| word.starts_with(prefix))
        .map(|(word, _)| *word)
}

// The token types that we export via the language server protocol
pub const LSP_TOKEN_TYPES: &[SemanticTokenType] = &[
    SemanticTokenType::VARIABLE,
    SemanticTokenType::COMMENT,
    SemanticTokenType::KEYWORD,
    SemanticTokenType::OPERATOR,
    SemanticTokenType::NUMBER,
];

// Infix operators are represented by a "magic method name", where you implement a method
// with that name, and then the infix operator with this token can be used to invoke that method.
// The term "magic method name", along with this general idea, are from Python.
const INFIX_MAGIC_METHODS: &[(&str, TokenType)] = &[
    ("gt", TokenType::GreaterThan),
    ("lt", TokenType::LessThan),
    ("gte", TokenType::GreaterThanOrEquals),
    ("lte", TokenType::LessThanOrEquals),
    ("add", TokenType::Plus),
    ("sub", TokenType::Minus),
    ("mul", TokenType::Asterisk),
    ("mod", TokenType::Percent),
    ("div", TokenType::Slash),
];

const PREFIX_MAGIC_METHODS: &[(&str, TokenType)] = &[("neg", TokenType::Minus)];

impl TokenType {
    /// Keep the delimiter pair explicit so mixed lists cannot close each other.
    pub(crate) fn type_argument_end(self) -> Option<Self> {
        match self {
            Self::LeftBracket => Some(Self::RightBracket),
            Self::LessThan => Some(Self::GreaterThan),
            _ => None,
        }
    }
    pub fn is_postfix(&self) -> bool {
        matches!(self, Self::QuestionMark)
    }

    pub fn is_unary(&self) -> bool {
        match self {
            TokenType::Not | TokenType::Minus => true,
            _ => false,
        }
    }

    pub fn is_binary(&self) -> bool {
        match self {
            TokenType::Plus => true,
            TokenType::Minus => true,
            TokenType::RightArrow | TokenType::Implies => true,
            TokenType::Or => true,
            TokenType::And => true,
            TokenType::LeftRightArrow | TokenType::Iff => true,
            TokenType::Equals => true,
            TokenType::NotEquals => true,
            TokenType::GreaterThan => true,
            TokenType::LessThan => true,
            TokenType::GreaterThanOrEquals => true,
            TokenType::LessThanOrEquals => true,
            TokenType::Comma => true,
            TokenType::Colon => true,
            TokenType::Dot => true,
            TokenType::Asterisk => true,
            TokenType::Percent => true,
            TokenType::Slash => true,
            t if t.set_method().is_some() => true,
            _ => false,
        }
    }

    // Associative operators don't have to be parenthesized in a sequence because it doesn't matter.
    pub fn always_associative(&self) -> bool {
        match self {
            TokenType::Comma => true,
            _ => false,
        }
    }

    // Higher precedence operators are bound to arguments first.
    // It is an error to not specify the order when the precedence is the same.
    // Only unary and binary operators should have precedences.
    // Type expressions use the same relative order for dot, arrow, colon, and comma.
    // Operators that are not allowed in an expression have a precedence of 0.
    // "Value" expressions also include "declarations" which is why colons are allowed.
    // Function application implicitly has the same precedence as dot.
    pub fn binary_precedence(&self) -> i8 {
        match self {
            TokenType::Dot => 13,
            TokenType::Asterisk => 11,
            TokenType::Slash => 11,
            TokenType::Union => 10,
            TokenType::Intersection => 11,
            TokenType::Backslash => 10,
            TokenType::ElemOf => 8,
            TokenType::NotElemOf => 8,
            TokenType::Contains => 8,
            TokenType::NotContains => 8,
            TokenType::SubsetEq => 8,
            TokenType::SupersetEq => 8,
            TokenType::Subset => 8,
            TokenType::Superset => 8,
            TokenType::Plus => 10,
            TokenType::Minus => 10,
            TokenType::Percent => 9,
            TokenType::GreaterThan => 8,
            TokenType::LessThan => 8,
            TokenType::GreaterThanOrEquals => 8,
            TokenType::LessThanOrEquals => 8,
            TokenType::Equals => 7,
            TokenType::NotEquals => 7,
            TokenType::Or => 5,
            TokenType::And => 5,
            TokenType::LeftRightArrow | TokenType::Iff => 4,
            TokenType::RightArrow | TokenType::Implies => 3,
            TokenType::Colon => 2,
            TokenType::Comma => 1,
            _ => 0,
        }
    }

    // Prefix minus binds more tightly than arithmetic, but below member access.
    pub fn unary_precedence(&self) -> i8 {
        match self {
            TokenType::Not => 6,
            TokenType::Minus => 12,
            TokenType::QuestionMark => TokenType::Dot.binary_precedence(),
            _ => 0,
        }
    }

    // Whether we put a space to the left of this operator in the canonical style.
    pub fn left_space(&self) -> bool {
        match self {
            TokenType::Dot => false,
            TokenType::Comma => false,
            TokenType::Colon => false,
            _ => true,
        }
    }

    // Whether we put a space to the right of this operator in the canonical style.
    pub fn right_space(&self) -> bool {
        match self {
            TokenType::Dot => false,
            _ => true,
        }
    }

    pub fn is_binder(&self) -> bool {
        match self {
            TokenType::ForAll => true,
            TokenType::Exists => true,
            TokenType::Function => true,
            _ => false,
        }
    }

    // Set notation is an alias for ordinary members. Do not reserve these names
    // or rewrite field access when generating source from an existing proof.
    pub(crate) fn set_method(self) -> Option<&'static str> {
        match self {
            Self::Union => Some("union"),
            Self::Intersection => Some("intersection"),
            Self::Backslash => Some("difference"),
            Self::ElemOf => Some("contains"),
            Self::NotElemOf => Some("not_contains"),
            Self::Contains => Some("contains"),
            Self::NotContains => Some("not_contains"),
            Self::SubsetEq => Some("subset_eq"),
            Self::SupersetEq => Some("superset_eq"),
            Self::Subset => Some("subset"),
            Self::Superset => Some("superset"),
            _ => None,
        }
    }

    // Return the method selected by an infix operator.
    pub fn to_infix_magic_method_name(&self) -> Option<&str> {
        if let Some(name) = self.set_method() {
            return Some(name);
        }
        for (name, token_type) in INFIX_MAGIC_METHODS {
            if token_type == self {
                return Some(name);
            }
        }
        None
    }

    pub fn to_prefix_magic_method_name(&self) -> Option<&str> {
        PREFIX_MAGIC_METHODS
            .iter()
            .find(|(_, token)| token == self)
            .map(|(name, _)| *name)
    }

    // Convert a reserved operator method name to its token.
    pub fn from_magic_method_name(name: &str) -> Option<TokenType> {
        for (method_name, token_type) in INFIX_MAGIC_METHODS.iter().chain(PREFIX_MAGIC_METHODS) {
            if method_name == &name {
                return Some(*token_type);
            }
        }
        None
    }

    // A token created without a line.
    // This is used for code generation, when we have an expression and then we wish to create
    // code for it.
    pub fn new_token(self, text: &str) -> Token {
        let len = text.len() as u32;
        Token {
            token_type: self,
            line: Arc::new(text.to_string()),
            line_number: 0,
            start: 0,
            len,
        }
    }

    // Used for code generation.
    pub fn to_str(&self) -> &str {
        match self {
            TokenType::Identifier => "<identifier>",
            TokenType::Invalid => "<invalid>",
            TokenType::LeftParen => "(",
            TokenType::RightParen => ")",
            TokenType::LeftBracket => "[",
            TokenType::RightBracket => "]",
            TokenType::LeftBrace => "{",
            TokenType::RightBrace => "}",
            TokenType::DocComment => "///",
            TokenType::NewLine => "\n",
            TokenType::Comma => ",",
            TokenType::Colon => ":",
            TokenType::Dot => ".",
            TokenType::RightArrow => "->",
            TokenType::Not => "not",
            TokenType::Or => "or",
            TokenType::And => "and",
            TokenType::Iff => "iff",
            TokenType::LeftRightArrow => "<->",
            TokenType::Equals => "=",
            TokenType::NotEquals => "!=",
            TokenType::GreaterThan => ">",
            TokenType::LessThan => "<",
            TokenType::GreaterThanOrEquals => ">=",
            TokenType::LessThanOrEquals => "<=",
            TokenType::Plus => "+",
            TokenType::Minus => "-",
            TokenType::Let => "let",
            TokenType::Axiom => "axiom",
            TokenType::Define => "define",
            TokenType::Theorem => "theorem",
            TokenType::Type => "type",
            TokenType::ForAll => "forall",
            TokenType::Exists => "exists",
            TokenType::If => "if",
            TokenType::By => "by",
            TokenType::Function => "function",
            TokenType::Structure => "structure",
            TokenType::Import => "import",
            TokenType::True => "true",
            TokenType::False => "false",
            TokenType::Else => "else",
            TokenType::Class => "class",
            TokenType::Attributes => "attributes",
            TokenType::Asterisk => "*",
            TokenType::Percent => "%",
            TokenType::Slash => "/",
            TokenType::Union => "∪",
            TokenType::Intersection => "∩",
            TokenType::Backslash => "∖",
            TokenType::ElemOf => "∈",
            TokenType::NotElemOf => "∉",
            TokenType::Contains => "∋",
            TokenType::NotContains => "∌",
            TokenType::SubsetEq => "⊆",
            TokenType::SupersetEq => "⊇",
            TokenType::Subset => "⊂",
            TokenType::Superset => "⊃",
            TokenType::QuestionMark => "?",
            TokenType::Numeral => "<numeral>",
            TokenType::Numerals => "numerals",
            TokenType::From => "from",
            TokenType::Solve => "solve",
            TokenType::Problem => "problem",
            TokenType::Satisfy => "satisfy",
            TokenType::SelfToken => "self",
            TokenType::Inductive => "inductive",
            TokenType::Match => "match",
            TokenType::Constraint => "constraint",
            TokenType::Implies => "implies",
            TokenType::Typeclass => "typeclass",
            TokenType::Extends => "extends",
            TokenType::Lib => "lib",
            TokenType::Instance => "instance",
        }
    }

    // Used to create error messages.
    pub fn describe(&self) -> String {
        match self {
            TokenType::Identifier => "identifier".to_string(),
            TokenType::Invalid => "invalid".to_string(),
            TokenType::NewLine => "newline".to_string(),
            TokenType::Numeral => "number".to_string(),
            _ => format!("\"{}\"", self.to_str()),
        }
    }

    pub fn generate(self) -> Token {
        self.new_token(self.to_str())
    }
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Token {
    pub token_type: TokenType,

    // The entire line containing this token.
    pub line: Arc<String>,

    // The index of this line within the document.
    pub line_number: u32,

    // The index where this token starts, within the line.
    pub start: u32,

    // The length of this token.
    pub len: u32,
}

impl fmt::Display for Token {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}", self.text())
    }
}

impl ErrorSource for Token {
    fn error(&self, message: &str) -> CompilationError {
        CompilationError::new(self, self, message)
    }
}

#[cfg(test)]
impl Token {
    /// Select a real identifier on the requested line, retaining its actual byte span.
    pub(crate) fn test_identifier(line: u32, source: &str, name: &str) -> Self {
        let mut token = Self::scan(source)
            .into_iter()
            .find(|t| t.token_type == TokenType::Identifier && t.text() == name)
            .expect("identifier missing from fixture");
        token.line_number = line;
        token
    }
}

impl Token {
    // A token to represent an empty file.
    pub fn empty() -> Self {
        Token {
            token_type: TokenType::NewLine,
            line: Arc::new("".to_string()),
            line_number: 0,
            start: 0,
            len: 0,
        }
    }

    pub fn text(&self) -> &str {
        let start = self.start as usize;
        let end = (self.start + self.len) as usize;
        &self.line[start..end]
    }

    /// Preserve Markdown tabs, indentation and trailing hard breaks.
    /// Strip at most one separator space after the comment marker.
    pub(crate) fn doc_comment_content(&self) -> &str {
        debug_assert_eq!(self.token_type, TokenType::DocComment);
        let text = self.text().strip_prefix("///").unwrap_or_default();
        text.strip_prefix(' ').unwrap_or(text)
    }

    /// Names used by receivers and automatically generated declarations.
    pub fn is_reserved_name(name: &str) -> bool {
        matches!(name, "self" | "new" | "induction" | "constraint")
    }

    pub fn check_not_reserved(&self) -> Result<()> {
        if Self::is_reserved_name(self.text()) {
            return Err(self.error(&format!(
                "'{}' is a reserved word. use a different name",
                self.text()
            )));
        }
        Ok(())
    }

    pub fn start_pos(&self) -> Position {
        Position {
            line: self.line_number,
            character: self.line[..self.start as usize].encode_utf16().count() as u32,
        }
    }

    // One editor position after the last character in the token.
    pub fn end_pos(&self) -> Position {
        Position {
            line: self.line_number,
            character: self.line[..(self.start + self.len) as usize]
                .encode_utf16()
                .count() as u32,
        }
    }

    pub fn range(&self) -> Range {
        Range {
            start: self.start_pos(),
            end: self.end_pos(),
        }
    }

    pub fn binary_precedence(&self) -> i8 {
        self.token_type.binary_precedence()
    }

    pub fn unary_precedence(&self) -> i8 {
        self.token_type.unary_precedence()
    }

    pub fn identifierish(ch: char) -> bool {
        ch.is_alphanumeric() || ch == '_'
    }

    pub fn lsp_type(&self) -> Option<SemanticTokenType> {
        match self.token_type {
            TokenType::Identifier => Some(SemanticTokenType::VARIABLE),

            TokenType::RightArrow
            | TokenType::LeftRightArrow
            | TokenType::Equals
            | TokenType::NotEquals
            | TokenType::GreaterThan
            | TokenType::LessThan
            | TokenType::GreaterThanOrEquals
            | TokenType::LessThanOrEquals
            | TokenType::Plus
            | TokenType::Minus
            | TokenType::Asterisk
            | TokenType::Percent
            | TokenType::Slash => Some(SemanticTokenType::OPERATOR),
            TokenType::Union
            | TokenType::Intersection
            | TokenType::Backslash
            | TokenType::ElemOf
            | TokenType::NotElemOf
            | TokenType::Contains
            | TokenType::NotContains
            | TokenType::SubsetEq
            | TokenType::SupersetEq
            | TokenType::Subset
            | TokenType::Superset
            | TokenType::QuestionMark => Some(SemanticTokenType::OPERATOR),

            TokenType::Let
            | TokenType::Axiom
            | TokenType::Define
            | TokenType::Theorem
            | TokenType::Type
            | TokenType::ForAll
            | TokenType::Exists
            | TokenType::If
            | TokenType::By
            | TokenType::Function
            | TokenType::Structure
            | TokenType::Import
            | TokenType::True
            | TokenType::False
            | TokenType::Else
            | TokenType::Class
            | TokenType::Attributes
            | TokenType::Numerals
            | TokenType::From
            | TokenType::Solve
            | TokenType::Problem
            | TokenType::Satisfy
            | TokenType::Not
            | TokenType::Or
            | TokenType::And
            | TokenType::SelfToken
            | TokenType::Inductive
            | TokenType::Match
            | TokenType::Constraint
            | TokenType::Iff
            | TokenType::Implies
            | TokenType::Typeclass
            | TokenType::Extends
            | TokenType::Lib
            | TokenType::Instance => Some(SemanticTokenType::KEYWORD),

            TokenType::DocComment => Some(SemanticTokenType::COMMENT),
            TokenType::NewLine => {
                // Comments are encoded as newlines because syntactically they act like newlines.
                if self.len > 1 {
                    Some(SemanticTokenType::COMMENT)
                } else {
                    None
                }
            }

            TokenType::Numeral => Some(SemanticTokenType::NUMBER),

            TokenType::Comma
            | TokenType::Invalid
            | TokenType::LeftParen
            | TokenType::RightParen
            | TokenType::LeftBracket
            | TokenType::RightBracket
            | TokenType::LeftBrace
            | TokenType::RightBrace
            | TokenType::Colon
            | TokenType::Dot => None,
        }
    }

    // Convert the lsp type to a u32 for the language server protocol.
    pub fn lsp_type_u32(&self) -> Option<u32> {
        let lsp_type = self.lsp_type()?;
        LSP_TOKEN_TYPES
            .iter()
            .position(|t| t == &lsp_type)
            .map(|i| i as u32)
    }

    // If there is an error in scanning, there will be one or more InvalidToken in the result.
    // scanning always puts a NewLine token at the end of the input.
    pub fn scan(input: &str) -> Vec<Token> {
        Self::scan_with_start_line(input, 0)
    }

    /// Scan a source fragment at its absolute zero-based line in the file.
    pub fn scan_with_start_line(input: &str, start_line: u32) -> Vec<Token> {
        let mut tokens = Vec::new();
        for (line_number, line) in input.lines().enumerate() {
            let line_number = u32::try_from(line_number)
                .ok()
                .and_then(|offset| start_line.checked_add(offset))
                .expect("line number outside the editor position range");
            let rc_line = Arc::new(line.to_string());
            let mut char_indices = line.char_indices().peekable();
            while let Some((char_index, ch)) = char_indices.next() {
                let token_type = match ch {
                    ' ' => continue,
                    '\t' => continue,
                    '(' => TokenType::LeftParen,
                    ')' => TokenType::RightParen,
                    '[' => TokenType::LeftBracket,
                    ']' => TokenType::RightBracket,
                    '{' => TokenType::LeftBrace,
                    '}' => TokenType::RightBrace,
                    '\n' => TokenType::NewLine,
                    ',' => TokenType::Comma,
                    ':' => TokenType::Colon,
                    '.' => TokenType::Dot,
                    '!' => match char_indices.next_if_eq(&(char_index + 1, '=')) {
                        Some(_) => TokenType::NotEquals,
                        None => TokenType::Invalid,
                    },
                    '=' => TokenType::Equals,
                    '∪' => TokenType::Union,
                    '∩' => TokenType::Intersection,
                    '∖' => TokenType::Backslash,
                    '∈' => TokenType::ElemOf,
                    '∉' => TokenType::NotElemOf,
                    '∋' => TokenType::Contains,
                    '∌' => TokenType::NotContains,
                    '⊆' => TokenType::SubsetEq,
                    '⊇' => TokenType::SupersetEq,
                    '⊂' => TokenType::Subset,
                    '⊃' => TokenType::Superset,
                    '?' => TokenType::QuestionMark,
                    '+' => TokenType::Plus,
                    '*' => TokenType::Asterisk,
                    '%' => TokenType::Percent,
                    '-' => match char_indices.next_if_eq(&(char_index + 1, '>')) {
                        Some(_) => TokenType::RightArrow,
                        None => TokenType::Minus,
                    },
                    '<' => match char_indices.next_if_eq(&(char_index + 1, '-')) {
                        Some(_) => match char_indices.next_if_eq(&(char_index + 2, '>')) {
                            Some(_) => TokenType::LeftRightArrow,
                            None => TokenType::Invalid,
                        },
                        None => match char_indices.next_if_eq(&(char_index + 1, '=')) {
                            Some(_) => TokenType::LessThanOrEquals,
                            None => TokenType::LessThan,
                        },
                    },
                    '>' => match char_indices.next_if_eq(&(char_index + 1, '=')) {
                        Some(_) => TokenType::GreaterThanOrEquals,
                        None => TokenType::GreaterThan,
                    },
                    '/' => match char_indices.next_if_eq(&(char_index + 1, '/')) {
                        Some(_) => {
                            // Inline comments terminate the statement even with extra slashes.
                            let doc = line[char_index..].starts_with("///")
                                && line[..char_index].trim().is_empty();
                            char_indices.by_ref().for_each(drop);
                            if doc {
                                TokenType::DocComment
                            } else {
                                TokenType::NewLine
                            }
                        }
                        None => TokenType::Slash,
                    },
                    t if t.is_ascii_digit() => {
                        loop {
                            match char_indices.peek() {
                                Some((_, ch)) if ch.is_ascii_digit() => {
                                    char_indices.next();
                                }
                                _ => break,
                            }
                        }
                        TokenType::Numeral
                    }
                    t if Token::identifierish(t) => {
                        let end = loop {
                            match char_indices.peek() {
                                Some((_, ch)) if Token::identifierish(*ch) => {
                                    char_indices.next();
                                }
                                Some((end, _)) => break *end,
                                None => break line.len(),
                            }
                        };
                        let identifier = &line[char_index..end];
                        keyword_map()
                            .get(identifier)
                            .copied()
                            .unwrap_or(TokenType::Identifier)
                    }
                    _ => TokenType::Invalid,
                };
                let end = if let Some((pos, _)) = char_indices.peek() {
                    *pos
                } else {
                    line.len()
                };
                let token = Token {
                    token_type,
                    line: rc_line.clone(),
                    line_number,
                    start: char_index as u32,
                    len: (end - char_index) as u32,
                };
                tokens.push(token);
            }

            // Add a newline
            tokens.push(Token {
                token_type: TokenType::NewLine,
                line: rc_line,
                line_number,
                start: line.len() as u32,
                len: 0,
            });
        }

        tokens
    }

    pub fn has_invalid_token(tokens: &[Token]) -> bool {
        for token in tokens {
            if token.token_type == TokenType::Invalid {
                return true;
            }
        }
        false
    }

    pub fn validate_type_name(&self) -> Result<()> {
        for (i, char) in self.text().chars().enumerate() {
            if i == 0 {
                if !char.is_ascii_uppercase() {
                    return Err(self.error("type names must start with an uppercase letter"));
                }
            } else {
                if !char.is_alphanumeric() {
                    return Err(self.error("type names must be alphanumeric"));
                }
            }
        }
        Ok(())
    }
}

pub struct TokenIter {
    inner: VecDeque<Token>,

    last: Token,
}

impl TokenIter {
    pub fn new(tokens: Vec<Token>) -> TokenIter {
        let last = tokens.last().cloned().unwrap_or_else(Token::empty);
        TokenIter {
            inner: tokens.into(),
            last,
        }
    }

    pub fn peek(&mut self) -> Option<&Token> {
        self.inner.front()
    }

    // Borrow bounded lookahead without copying the remaining document.
    pub(crate) fn peek_nth(&self, index: usize) -> Option<&Token> {
        self.inner.get(index)
    }

    pub fn peek_type(&mut self) -> Option<TokenType> {
        self.peek().map(|t| t.token_type)
    }

    pub fn next(&mut self) -> Option<Token> {
        self.inner.pop_front()
    }

    pub fn error(&mut self, message: &str) -> CompilationError {
        match self.peek() {
            Some(token) => token.error(message),
            None => self.last.error(message),
        }
    }

    // Pops off one token, expecting it to be there.
    pub fn expect_token(&mut self) -> Result<Token> {
        self.next()
            .ok_or_else(|| self.error("unexpected end of file"))
    }

    // Pops off one token, expecting it to be of a known type.
    pub fn expect_type(&mut self, expected: TokenType) -> Result<Token> {
        let token = match self.next() {
            Some(t) => t,
            None => return Err(self.error("unexpected end of file")),
        };
        if token.token_type != expected {
            return Err(token.error(&format!("expected {:?}", expected)));
        }
        Ok(token)
    }

    // Pops off one token, expecting it to be a variable name.
    pub fn expect_variable_name(&mut self, numeral_ok: bool) -> Result<Token> {
        let name_token = self.expect_token()?;
        match name_token.token_type {
            TokenType::SelfToken => {}
            TokenType::Identifier => match name_token.text().chars().next() {
                Some(c) => {
                    if !c.is_ascii_lowercase() {
                        return Err(name_token.error("invalid variable name"));
                    }
                }
                None => return Err(name_token.error("empty token (probably a bug)")),
            },
            TokenType::Numeral => {
                if !numeral_ok {
                    return Err(name_token.error("did not expect a numeral here"));
                }
            }
            _ => return Err(name_token.error("expected a variable name")),
        }
        Ok(name_token)
    }

    // Pops off one token, expecting it to be a type name.
    pub fn expect_type_name(&mut self) -> Result<Token> {
        let name_token = self.expect_type(TokenType::Identifier)?;
        name_token.validate_type_name()?;
        Ok(name_token)
    }

    // Advance past any newlines.
    pub fn skip_newlines(&mut self) {
        while let Some(token) = self.peek() {
            if token.token_type == TokenType::NewLine {
                self.next();
            } else {
                break;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn set_symbols_preserve_byte_boundaries_and_leave_member_names_available() {
        for (symbol, kind, name) in [
            ("∪", TokenType::Union, "union"),
            ("∩", TokenType::Intersection, "intersection"),
            ("∖", TokenType::Backslash, "difference"),
            ("∈", TokenType::ElemOf, "contains"),
            ("∉", TokenType::NotElemOf, "not_contains"),
            ("∋", TokenType::Contains, "contains"),
            ("∌", TokenType::NotContains, "not_contains"),
            ("⊆", TokenType::SubsetEq, "subset_eq"),
            ("⊇", TokenType::SupersetEq, "superset_eq"),
            ("⊂", TokenType::Subset, "subset"),
            ("⊃", TokenType::Superset, "superset"),
        ] {
            let tokens = Token::scan(&format!("a{symbol}b"));
            assert_eq!(tokens[1].text(), symbol);
            assert_eq!(tokens[2].text(), "b");
            assert_eq!(tokens[1].token_type, kind);
            assert_eq!(kind.to_str(), symbol);
            assert!(kind.is_binary());
            assert_eq!(tokens[1].lsp_type(), Some(SemanticTokenType::OPERATOR));
            assert_eq!(kind.to_infix_magic_method_name(), Some(name));
            assert_eq!(Token::scan(name)[0].token_type, TokenType::Identifier);
            assert_eq!(TokenType::from_magic_method_name(name), None);
        }
    }

    use super::*;

    #[test]
    fn keyword_index_matches_scanning_and_preserves_boundaries() {
        for (&word, &kind) in keyword_map() {
            assert_eq!(Token::scan(word)[0].token_type, kind, "{word}");
            assert_eq!(
                Token::scan(&format!("{word}_value"))[0].token_type,
                TokenType::Identifier
            );
        }
        assert_eq!(keyword_map().len(), 35);
        assert_eq!(keyword_map().get("lib"), Some(&TokenType::Lib));
        assert_eq!(
            TokenType::Lib.generate().lsp_type(),
            Some(SemanticTokenType::KEYWORD)
        );
        assert_eq!(
            keyword_map().get("attributes"),
            Some(&TokenType::Attributes)
        );
    }

    #[test]
    fn keyword_prefix_ranges_are_ordered_and_bounded() {
        let words: Vec<_> = keyword_map()
            .range("fo"..)
            .take_while(|(word, _)| word.starts_with("fo"))
            .map(|(&word, _)| word)
            .collect();
        assert_eq!(words, vec!["forall"]);
        assert!(keyword_map().range("xyz"..).next().is_none());
        assert_eq!(keyword_map().keys().next(), Some(&"and"));
    }

    #[test]
    fn todo_is_an_identifier() {
        let tokens = Token::scan("todo todos todo_value");
        assert!(tokens[..3]
            .iter()
            .all(|t| t.token_type == TokenType::Identifier));
    }

    #[test]
    fn match_token_has_keyword_metadata() {
        let token = TokenType::Match.generate();
        assert_eq!(token.text(), "match");
        assert_eq!(token.lsp_type(), Some(SemanticTokenType::KEYWORD));
    }

    #[test]
    fn match_scanning_preserves_keyword_boundaries() {
        let tokens = Token::scan("match matcher match_value");
        assert_eq!(tokens[0].token_type, TokenType::Match);
        assert_eq!(tokens[1].token_type, TokenType::Identifier);
        assert_eq!(tokens[2].token_type, TokenType::Identifier);
    }

    #[test]
    fn question_mark_is_a_distinct_operator() {
        let tokens = Token::scan("foo?.bar");
        assert_eq!(tokens[1].token_type, TokenType::QuestionMark);
        assert_eq!(tokens[1].lsp_type(), Some(SemanticTokenType::OPERATOR));
        assert_eq!(tokens[1].text(), "?");
        assert_eq!(tokens[2].token_type, TokenType::Dot);
    }

    #[test]
    fn test_scanning_ok() {
        assert_eq!(Token::scan("theorem t:A->B").len(), 7);
        assert_eq!(Token::scan("theorem _t:A->B").len(), 7);
    }

    #[test]
    fn test_scanning_errors() {
        let tokens = Token::scan("#$@%(#@)(#");
        assert!(Token::has_invalid_token(&tokens));
    }

    #[test]
    fn test_token_types() {
        let tokens = Token::scan("type Nat: axiom\nlet 0: Nat = axiom");
        assert_eq!(tokens.len(), 12);
        assert_eq!(tokens[3].token_type, TokenType::Axiom);
        assert_eq!(tokens[4].token_type, TokenType::NewLine);
    }
    #[test]
    fn documentation_requires_a_standalone_comment() {
        let tokens = Token::scan("  /// café\n// ordinary\ntrue /// inline\n\t///");
        let docs = tokens
            .iter()
            .filter(|t| t.token_type == TokenType::DocComment)
            .collect::<Vec<_>>();
        assert_eq!(docs.len(), 2);
        assert_eq!(docs[0].text(), "/// café");
        assert_eq!(docs[0].lsp_type(), Some(SemanticTokenType::COMMENT));
        assert_eq!(docs[1].text(), "///");
        assert_eq!(
            tokens
                .iter()
                .find(|t| t.text() == "/// inline")
                .unwrap()
                .token_type,
            TokenType::NewLine
        );
    }
}
