use venticorn::acorn_type::AcornType;
use venticorn::acorn_type::Datatype;
use venticorn::acorn_value::{AcornValue, FunctionApplication};
use venticorn::module::ModuleId;
use venticorn::normalizer::{Normalization, Normalizer};

#[test]
fn direct_normalization_rejects_malformed_applications_before_reading_their_type() {
    let malformed = AcornValue::Application(FunctionApplication {
        function: Box::new(AcornValue::Bool(true)),
        args: vec![AcornValue::Bool(false)],
    });
    let expected = format!(
        "validation error: {} while normalizing: {}",
        malformed.validate().unwrap_err(),
        malformed
    );
    match Normalizer::new().normalize(&malformed, false) {
        Normalization::Error(error) => assert_eq!(error, expected),
        result => panic!("malformed application was normalized: {result:?}"),
    }
}

#[test]
fn direct_normalization_reports_non_boolean_values_without_panicking() {
    let value = AcornValue::constant(
        ModuleId(2),
        "item".into(),
        vec![],
        AcornType::Data(Datatype::new(ModuleId(2), "Item".into()), vec![]),
    );
    value.validate().unwrap();
    match Normalizer::new().normalize(&value, false) {
        Normalization::Error(error) => {
            assert_eq!(error, "normalization requires a Boolean value, got Item")
        }
        result => panic!("non-Boolean value was normalized: {result:?}"),
    }
}

#[test]
fn term_normalization_returns_the_original_diagnostic_as_a_string() {
    let error: String = Normalizer::new()
        .term_from_value(&AcornValue::Bool(false), false)
        .unwrap_err();
    assert_eq!(error, "Cannot convert false to term");
}

#[test]
fn structured_skolem_names_keep_their_exact_rejection_diagnostic() {
    use venticorn::constant_name::{GlobalConstantName, LocalConstantName};
    use venticorn::module::SKOLEM;

    let value = AcornValue::constant_named(
        GlobalConstantName::new(SKOLEM, LocalConstantName::attribute("Type", "member")),
        vec![],
        AcornType::Bool,
    );
    let error: String = Normalizer::new()
        .term_from_value(&value, false)
        .unwrap_err();
    assert_eq!(error, "invalid structured skolem name");
}

#[test]
fn a_disjunction_of_conjunctions_preserves_both_alternatives() {
    use AcornValue as V;
    let atom = |s: &str| {
        V::new_constant(
            venticorn::module::FIRST_NORMAL,
            s.into(),
            vec![],
            AcornType::Bool,
        )
    };
    let [a, b, c, d] = ["a", "b", "c", "d"].map(atom);
    let claim = V::or(V::and(a.clone(), b.clone()), V::and(c.clone(), d.clone()));
    let mut normalizer = Normalizer::new();
    let mut clauses = |value: &V| normalizer.normalize_value(value, false).unwrap();
    let positive = clauses(&claim);
    let negative = clauses(&claim.negate());
    assert_eq!(positive.len(), 4);
    assert_eq!(negative.len(), 2);
    for (left, right) in [(&a, &c), (&b, &c), (&a, &d), (&b, &d)] {
        let expected = clauses(&V::or(left.clone(), right.clone()));
        assert_eq!(expected.len(), 1);
        assert!(positive.contains(&expected[0]));
    }
    for (left, right) in [(a, b), (c, d)] {
        let expected = clauses(&V::or(left.negate(), right.negate()));
        assert_eq!(expected.len(), 1);
        assert!(negative.contains(&expected[0]));
    }
}
