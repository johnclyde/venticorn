use crate::acorn_value::AcornValue;
use crate::binding_map::BindingMap;
use crate::expression::Expression;
use crate::project::Project;

impl Project {
    // Checks that the given expression can be parsed and turned back into code.
    fn check_code_into(&mut self, module_name: &str, input: &str, expected: &str) {
        let module_id = self.expect_ok(module_name);
        let expression = Expression::expect_value(input);
        let env = self.get_env_by_id(module_id).expect("no env");
        let value = env
            .bindings
            .evaluate_value(&expression, None, self)
            .unwrap_or_else(|error| panic!("could not evaluate {input}: {error}"));
        self.check_rendering(&env.bindings, input, &value, expected);
    }

    fn check_goal_code(&mut self, module: &str, theorem: &str, expected: &str) {
        let id = self.expect_ok(module);
        let node = self
            .get_env_by_id(id)
            .unwrap()
            .get_node_by_description(theorem);
        let context = node.goal_context().unwrap();
        self.check_rendering(
            &node.bindings_for_codegen(),
            theorem,
            context.value(),
            expected,
        );
    }

    fn check_rendering(
        &self,
        bindings: &BindingMap,
        input: &str,
        value: &AcornValue,
        expected: &str,
    ) {
        let output = bindings
            .value_to_code(value)
            .unwrap_or_else(|error| panic!("could not generate code for {input}: {error}"));
        let replay = bindings
            .evaluate_value(&Expression::expect_value(&output), None, self)
            .unwrap_or_else(|error| {
                panic!("generated {output} from {input}, but could not evaluate it: {error}")
            });
        assert_eq!(
            value, &replay,
            "generated code changed the value: {input} -> {output}"
        );
        assert_eq!(
            output, expected,
            "unexpected spelling for {input} ({value})"
        );
    }

    fn check_code(&mut self, module_name: &str, code: &str) {
        self.check_code_into(module_name, code, code);
    }
}

#[test]
fn test_code_generation() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        type MyType: axiom
        let t: MyType = axiom
    "#,
    );
    p.check_code("main", "t");
    p.check_code("main", "forall(x0: MyType) { x0 = t }");
}

#[test]
fn test_code_for_imported_things() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/stuff.ac",
        r#"
        let thing1: Bool = axiom
        let thing2: Bool = axiom
    "#,
    );
    p.mock(
        "/mock/main.ac",
        r#"
        import stuff
        let st1: Bool = stuff.thing1
    "#,
    );
    p.check_code_into("main", "stuff.thing1", "st1");
    p.check_code("main", "st1");
    p.check_code("main", "stuff.thing2");
}

#[test]
fn test_imported_member_functions() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/boolpair.ac",
        r#"
        structure BoolPair {
            first: Bool
            second: Bool
        }
    "#,
    );
    p.mock(
        "/mock/main.ac",
        r#"
        import boolpair
        type BoolPair: boolpair.BoolPair
        let first: BoolPair -> Bool = BoolPair.first
    "#,
    );
    p.expect_ok("main");
    p.check_code("main", "first");
    p.check_code_into("main", "BoolPair.first", "first");
    p.check_code_into("main", "boolpair.BoolPair.first", "first");

    p.check_code("main", "BoolPair.second");
    p.check_code_into("main", "boolpair.BoolPair.second", "BoolPair.second");
}

#[test]
fn test_structure_aliasing() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/stuff.ac",
        r#"
        structure Foo {
            member: Bool
        }
        type Bar: Foo
    "#,
    );
    p.expect_ok("stuff");
    p.check_code_into("stuff", "Bar.member", "Foo.member");
}

#[test]
fn test_importing_typeclasses_with_import() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/magma.ac",
        r#"
        typeclass M: Magma {
            mul: (M, M) -> M
        }
        "#,
    );
    p.mock(
        "/mock/main.ac",
        r#"
        import magma

        inductive Z1 {
            zero
        }

        instance Z1: magma.Magma {
            define mul(self, other: Z1) -> Z1 {
                Z1.zero
            }
        }
        "#,
    );
    p.check_code("main", "magma.Magma.mul(Z1.zero, Z1.zero) = Z1.zero");
}

#[test]
fn imported_members_keep_explicit_types_until_inference_is_possible() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/source.ac",
        "typeclass M: Choices {\n choose: (Bool, M) -> M\n flag: Bool -> Bool\n}",
    );
    p.mock("/mock/main.ac", "import source\ninductive Item {\n one\n}\ninstance Item: source.Choices {\n let choose: (Bool, Item) -> Item = axiom\n let flag: Bool -> Bool = axiom\n}");
    p.check_code("main", "source.Choices.choose[Item](true)");
    p.check_code("main", "source.Choices.flag[Item](true)");
    p.check_code("main", "source.Choices.choose(true, Item.one)");
}

#[test]
fn test_importing_typeclasses_with_from() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/magma.ac",
        r#"
        typeclass M: Magma {
            mul: (M, M) -> M
        }
        "#,
    );
    p.mock(
        "/mock/main.ac",
        r#"
        from magma import Magma

        inductive Z1 {
            zero
        }

        instance Z1: Magma {
            define mul(self, other: Z1) -> Z1 {
                Z1.zero
            }
        }
        "#,
    );
    p.check_code("main", "Magma.mul(Z1.zero, Z1.zero) = Z1.zero");
}

#[test]
fn test_names_imported_via_from() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/stuff.ac",
        r#"
        type Foo: axiom
        class Foo {
            let foo: Bool = true
            let foo2: Bool = false
        }
        type Bar: Foo
        let bar: Bar = axiom
    "#,
    );
    p.mock(
        "/mock/main.ac",
        r#"
        from stuff import Foo, Bar, bar
        let x: Bool = Bar.foo
        let y: Bar = bar
    "#,
    );
    p.expect_ok("stuff");
    p.expect_ok("main");
    p.check_code("main", "x");
    p.check_code_into("main", "y", "bar");
    p.check_code_into("main", "lib(stuff).Foo.foo2", "Foo.foo2");
}

#[test]
fn test_imported_numbers_codegen_basic() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/nat.ac",
        r#"
        inductive Nat {
            0
            suc(Nat)
        }

        numerals Nat

        class Nat {
            define add(self, other: Nat) -> Nat {
                0
            }
        }
    "#,
    );
    p.mock(
        "/mock/main.ac",
        r#"
        from nat import Nat
        "#,
    );
    p.check_code_into("main", "lib(nat).Nat.0", "Nat.0");
    p.check_code_into("main", "Nat.suc(Nat.0)", "Nat.0.suc");
    p.check_code_into("main", "Nat.add(Nat.0, Nat.0)", "Nat.0 + Nat.0");
}

#[test]
fn test_imported_numbers_codegen_with_numerals() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/nat.ac",
        r#"
        inductive Nat {
            0
            suc(Nat)
        }

        numerals Nat

        class Nat {
            define add(self, other: Nat) -> Nat {
                0
            }
        }
    "#,
    );
    p.mock(
        "/mock/main.ac",
        r#"
        from nat import Nat
        numerals Nat
        "#,
    );
    p.check_code_into("main", "lib(nat).Nat.0", "0");
    p.check_code_into("main", "Nat.suc(Nat.0)", "0.suc");
    p.check_code_into("main", "Nat.add(Nat.0, Nat.0)", "0 + 0");
}

#[test]
fn a_goal_uses_the_infix_operator_of_its_bound() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        typeclass M: Magma {
            mul: (M, M) -> M
        }
        theorem goal<M: Magma>(x: M) {
            x * x = x
        }
    "#,
    );
    p.check_goal_code("main", "goal", "x * x = x");
}

#[test]
fn inherited_infix_uses_the_original_operator_through_two_bounds() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        typeclass M: Magma {
            mul: (M, M) -> M
        }
        typeclass T: Thing extends Magma {
            property: Bool
        }
        typeclass C: Child extends Thing {
            other: Bool
        }
        theorem direct<T: Thing>(x: T) { x * x = x }
        theorem inherited<C: Child>(x: C) { x * x = x }
    "#,
    );
    for name in ["direct", "inherited"] {
        p.check_goal_code("main", name, "x * x = x");
    }
}

#[test]
fn imported_base_exposes_infix_prefix_and_constant_syntax() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/foo.ac",
        r#"
        typeclass F: Foo {
            zero: F
            add: (F, F) -> F
            neg: F -> F
        }
        "#,
    );
    p.mock(
        "/mock/main.ac",
        r#"
        from foo import Foo

        typeclass B: Bar extends Foo {
            bar_property: Bool
        }

        theorem goal<B: Bar>(x: B) {
            x + -x = B.zero + B.zero
        }
        "#,
    );
    p.check_goal_code("main", "goal", "x + -x = B.zero + B.zero");
}

#[test]
fn quantified_goals_preserve_concrete_and_bounded_type_arguments() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        typeclass F: Foo {
            item: F
        }

        inductive List<T> {
            nil
            cons(T, List<T>)
        }

        structure Bar {
            item: Bool
        }

        theorem goal1 {
            exists(a: Bar) {
                true
            }
        }

        theorem goal2 {
            exists(a: List<Bool>) {
                true
            }
        }

        theorem goal3<F: Foo> {
            exists(a: List<F>) {
                true
            }
        }

        theorem goal4 {
            exists(a: Bool) {
                a
            }
        }
        "#,
    );
    p.check_goal_code("main", "goal1", "exists(k0: Bar) { true }");
    p.check_goal_code("main", "goal2", "exists(k0: List[Bool]) { true }");
    p.check_goal_code("main", "goal3", "exists(k0: List[F]) { true }");
    p.check_goal_code("main", "goal4", "exists(k0: Bool) { k0 }");
}

#[test]
fn indirect_extensions_keep_each_operator_and_its_defining_module() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/foo_base.ac",
        r#"
        inductive Foo {
            foo
        }

        class Foo {
            define add(self, other: Foo) -> Foo {
                Foo.foo
            }
        }
    "#,
    );
    p.mock(
        "/mock/foo_middle.ac",
        r#"
        from foo_base import Foo
        class Foo {
            define mul(self, other: Foo) -> Foo {
                Foo.foo
            }
        }
        "#,
    );
    p.mock(
        "/mock/foo.ac",
        r#"
        from foo_middle import Foo
        class Foo {
            define sub(self, other: Foo) -> Foo {
                Foo.foo
            }
        }
        "#,
    );
    p.mock(
        "/mock/main.ac",
        r#"
        from foo import Foo
        "#,
    );
    p.check_code("main", "Foo.add");
    p.check_code("main", "Foo.foo.add");
    p.check_code("main", "Foo.foo + Foo.foo");
    p.check_code("main", "Foo.mul");
    p.check_code("main", "Foo.foo.mul");
    p.check_code("main", "Foo.foo * Foo.foo");
    p.check_code("main", "Foo.sub");
    p.check_code("main", "Foo.foo.sub");
    p.check_code("main", "Foo.foo - Foo.foo");
}

#[test]
fn numeric_qualification_uses_the_visible_datatype_alias() {
    let mut p = Project::new_mock();
    p.mock("/mock/nat.ac", "inductive Nat {\n 0\n suc(Nat)\n}");
    p.mock("/mock/main.ac", "import nat\ntype Count: nat.Nat");
    p.check_code_into("main", "nat.Nat.0", "Count.0");
    p.mock("/mock/other.ac", "import nat");
    p.check_code("other", "nat.Nat.0");
}

#[test]
fn selectively_imported_calls_infer_only_after_the_determining_argument() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/source.ac",
        "typeclass M: Choices {\n choose: (Bool, M) -> M\n flag: Bool -> Bool\n}",
    );
    p.mock("/mock/main.ac", "from source import Choices\ninductive Item {\n one\n}\ninstance Item: Choices {\n let choose: (Bool, Item) -> Item = axiom\n let flag: Bool -> Bool = axiom\n}");
    p.check_code("main", "Choices.choose[Item](true)");
    p.check_code("main", "Choices.flag[Item](true)");
    p.check_code_into(
        "main",
        "Choices.choose<Item>(true, Item.one)",
        "Choices.choose(true, Item.one)",
    );
    p.mock("/mock/overridden.ac", "from source import Choices\ninductive Item {\n one\n}\nattributes Item {\n let choose: (Bool, Item) -> Item = axiom\n let flag: Bool -> Bool = axiom\n}\ninstance Item: Choices");
    p.check_code("overridden", "Choices.choose[Item](true, Item.one)");
}
