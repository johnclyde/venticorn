// Modified for Venticorn.
//! Remove redundant steps from a proof while keeping the enclosing claim.
use crate::statement::{Body, Statement, StatementInfo};
use crate::token::{Token, TokenIter};
use std::ops::Range;

/// Byte ranges of claims inside proof bodies. Never select a theorem, its
/// statement, a witness declaration, or an arbitrary line of source text.
pub fn proof_ranges(source: &str) -> Result<Vec<Range<usize>>, String> {
    let mut tokens = TokenIter::new(Token::scan(source));
    let lines = line_starts(source);
    let mut ranges = vec![];
    loop {
        let (statement, brace) = Statement::parse(&mut tokens, false).map_err(|e| e.to_string())?;
        if brace.is_some() {
            return Err("unexpected closing brace".into());
        }
        let Some(statement) = statement else { break };
        let proof = match &statement.statement {
            StatementInfo::Theorem(s) => s.body.as_ref(),
            StatementInfo::FunctionSatisfy(s) => s.body.as_ref(),
            StatementInfo::Structure(s) => s.body.as_ref(),
            StatementInfo::Instance(s) => s.proof.as_ref(),
            StatementInfo::Destructure(s) => s.body.as_ref(),
            _ => None,
        };
        if let Some(body) = proof {
            collect(body, &lines, &mut ranges);
        }
    }
    Ok(ranges)
}

// Token offsets count bytes. Editor ranges count UTF-16 code units and cannot
// be used to slice source containing multibyte operators.
fn line_starts(source: &str) -> Vec<usize> {
    std::iter::once(0)
        .chain(source.match_indices('\n').map(|(i, _)| i + 1))
        .collect()
}

fn collect(body: &Body, lines: &[usize], out: &mut Vec<Range<usize>>) {
    let start = |t: &Token| lines[t.line_number as usize] + t.start as usize;
    for statement in &body.statements {
        match &statement.statement {
            StatementInfo::Claim(s) => {
                let end = s.claim.last_token();
                out.push(start(&statement.first_token)..start(end) + end.len as usize);
            }
            StatementInfo::ForAll(s) => collect(&s.body, lines, out),
            StatementInfo::If(s) => {
                collect(&s.body, lines, out);
                if let Some(other) = &s.else_body {
                    collect(other, lines, out);
                }
            }
            StatementInfo::Match(s) => {
                for (_, branch) in &s.cases {
                    collect(branch, lines, out);
                }
            }
            _ => {}
        }
    }
}

#[test]
fn ranges_keep_the_statement_and_closing_brace() {
    let text = "theorem goal { true } by {\r\n    true\r\n    true }";
    let spans = proof_ranges(text).unwrap();
    assert_eq!(spans.len(), 2);
    for span in spans {
        assert_eq!(&text[span], "true");
    }
    assert!(proof_ranges("theorem goal { true }").unwrap().is_empty());
    assert!(proof_ranges("theorem goal { true } by {").is_err());
}
