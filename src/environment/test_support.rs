use super::*;
use crate::token::{Token, TokenIter};

/// Methods used for integration testing.
impl Environment {
    /// Create a test version of the environment.
    pub fn test() -> Self {
        use crate::module::FIRST_NORMAL;
        Environment::new(FIRST_NORMAL)
    }

    // Compatibility entry point for callers using the original constructor name.
    pub fn new_test() -> Self {
        Self::test()
    }

    /// Adds a possibly multi-line statement to the environment.
    /// Panics on failure.
    pub fn add(&mut self, input: &str) {
        let tokens = Token::scan_with_start_line(input, self.next_line());
        if let Err(e) = self.add_tokens(&mut Project::new_mock(), tokens) {
            panic!("error in add_tokens: {}", e);
        }
    }

    /// Makes sure the lines are self-consistent
    pub fn check_lines(&self) {
        // Check that each proposition's block covers the lines it claims to cover
        for (line, line_type) in self.line_types.iter().enumerate() {
            if let LineType::Node(prop_index) = line_type {
                let prop = &self.nodes[*prop_index];
                if let Some(block) = prop.get_block() {
                    assert!(block.env.covers_line(self.first_line + line as u32));
                }
            }
        }

        // Recurse
        for prop in &self.nodes {
            if let Some(block) = prop.get_block() {
                block.env.check_lines();
            }
        }
    }

    /// Require rejection and return the diagnostic for more precise assertions.
    pub fn bad(&mut self, input: &str) -> String {
        let mut tokens = TokenIter::new(Token::scan_with_start_line(input, self.next_line()));
        match Statement::parse(&mut tokens, false) {
            Ok((Some(statement), _)) => {
                match self.add_statement(&mut Project::new_mock(), &statement) {
                    Ok(()) => panic!("expected error in: {}", input),
                    Err(error) => error.to_string(),
                }
            }
            Ok((None, _)) => "expected a statement".to_owned(),
            Err(error) => error.to_string(),
        }
    }

    /// Check that the given name actually does have this type in the environment.
    pub fn expect_type(&mut self, name: &str, type_string: &str) {
        self.bindings.expect_type(name, type_string)
    }

    /// Check that the given name is defined to be this value
    pub fn expect_def(&mut self, name: &str, value_string: &str) {
        let env_value = match self.bindings.get_definition(name) {
            Some(t) => t,
            None => panic!("{} not found in environment", name),
        };
        assert_eq!(env_value.to_string(), value_string);
    }

    /// Assert that these two names are defined to equal the same thing
    pub fn assert_def_eq(&self, name1: &str, name2: &str) {
        let def1 = self.bindings.get_definition(name1).unwrap();
        let def2 = self.bindings.get_definition(name2).unwrap();
        assert_eq!(def1, def2);
    }

    /// Assert that these two names are defined to be different things
    pub fn assert_def_ne(&self, name1: &str, name2: &str) {
        let def1 = self.bindings.get_definition(name1).unwrap();
        let def2 = self.bindings.get_definition(name2).unwrap();
        assert_ne!(def1, def2);
    }
}
