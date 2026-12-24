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
        "theorem[T](value: T) { value = value }",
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
                f(0) and forall(k: Nat) {
                    f(k) implies f(suc(k))
                } implies f(n)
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
fn reject_legacy_draft_blocks() {
    ok("let todo: Bool = true");
    fail("todo {\n    theorem later {\n        false\n    }\n}");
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
fn match_in_definition_keeps_sibling_arms_aligned() {
    ok(indoc! {"
            define count(x: Nat) -> Nat {
                match x {
                    Nat.zero {
                        0
                    }
                    Nat.suc(n) {
                        n + 1
                    }
                }
            }"});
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
        inductive List[T] {
            nil
            cons(T, List[T])
        }"});
    ok(indoc! {"
        inductive Choice[T: Marked, U] {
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
        axiom recursion_base[T](f: T -> T, a: T) {
            recursion(f, a, 0) = a
        }"});
}

#[test]
fn test_parametric_definition() {
    ok(indoc! {"
        define recursion[T](f: T -> T, a: T, n: Nat) -> Nat {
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
fn reject_retired_solve_syntax_at_the_keyword() {
    for input in [
        "solve x by {\n x = 2\n}",
        "solve 1 - 1 by {\n 1 - 1 = 0\n}",
        "solve",
        "problem {\n solve missing by {}\n}",
    ] {
        fail_with(input, "the 'solve' keyword is no longer supported");
    }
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
    ok("let foo[T]: T = bar[T]");
    ok("let foo[T: Thing]: T = bar[T]");
    ok("let same[T: Thing, U]: Bool = true");
    fail_with(
        "let x[T]: T satisfy { true }",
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
    assert!(matches!(s.statement, StatementInfo::DocComment(text) if text == " Example text  "));
    ok("///");
}
#[test]
fn comments_before_continuations_do_not_split_statements() {
    let theorem = should_parse("theorem yes { true }\n/// Proof note\nby {\n true\n}");
    assert!(matches!(theorem.statement, StatementInfo::Theorem(ts) if ts.body.is_some()));
    let branches = should_parse("if true {\n true\n}\n/// Branch note\nelse {\n true\n}");
    assert!(matches!(branches.statement, StatementInfo::If(s) if s.else_body.is_some()));
    let mut tokens = TokenIter::new(Token::scan("theorem yes { true }\n/// Next\nlet x = true"));
    Statement::parse(&mut tokens, false).unwrap();
    assert_eq!(tokens.peek_type(), Some(TokenType::DocComment));
}

#[test]
fn standalone_block_statements_have_a_strict_boundary() {
    assert!(Statement::parse_str("true").is_err());
    for s in ["true", "let x: Bool satisfy { x }", "true\n\n"] {
        assert!(Statement::parse_str_with_options(s, true).is_ok(), "{s}");
    }
    for s in [
        "",
        "}",
        "true }",
        "true\nfalse",
        "let x: Bool satisfy { x }\nfalse",
    ] {
        assert!(Statement::parse_str_with_options(s, true).is_err(), "{s}");
    }
}

#[test]
fn a_definition_requires_an_argument() {
    for text in [
        "define foo[T] -> Bool { true }",
        "define foo -> Bool { true }",
    ] {
        fail_with(text, "must have at least one argument");
    }
    ok("let foo: Bool = true");
}

#[test]
fn attributes_accept_method_parameters() {
    ok(indoc! {"
        attributes Pair[T, U] {
            define swap(self) -> Pair[U, T] {
                Pair.new(self.second, self.first)
            }
        }"});
    ok(indoc! {"
        attributes List[T] {
            define map[U](self, f: T -> U) -> List[U] {
                axiom
            }
        }"});
}

#[test]
fn statement_width_preserves_braces_and_compact_proof_expressions() {
    let expr = Expression::expect_value("forall(x: Bool) { x or not x }");
    assert_eq!(expr.to_string(), "forall(x: Bool) { x or not x }");
    ok("let valid: Bool = forall(x: Bool) {\n    x or not x\n}");
}

#[test]
fn disjunctions_break_after_the_operator_only_when_needed() {
    ok("theorem short_or {\n    a or b or c\n}");
    ok("theorem long_or_chain {\n    some_long_variable_name or another_long_variable_name or\n    yet_another_long_name or\n    final_variable\n}");
    ok("theorem long_names {\n    extremely_long_variable_name_that_is_very_verbose or\n    another_extremely_long_variable_name_that_exceeds_width\n}");
    let compact = "one_long_name or another_long_name or a_third_long_name or the_last_name";
    let expr = Expression::expect_value(compact);
    assert_eq!(expr.to_string(), compact);
    assert_eq!(
        Expression::expect_value(&expr.format_with_width(24)).to_string(),
        compact
    );
}

#[test]
fn parse_destructuring_separately_from_function_specifications() {
    ok("let f(a) = b");
    ok("let f(a, b) = pair");
    fail("let f(a, b: Nat) = pair");
    fail("let f(self) = pair");
}

#[test]
fn destructure_a_qualified_constructor() {
    ok("let pairs.Pair.new(first, second) = p");
    fail("let Pair.(a, b) = p");
}

#[test]
fn destructuring_proof_round_trip() {
    ok("let f(a) = b by {\n    true\n}");
}
