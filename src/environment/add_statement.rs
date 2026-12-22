// Modified for Venticorn.

use super::*;

impl Environment {
    /// Adds a statement to the environment.
    /// If the statement has a body, this call creates a sub-environment and adds the body
    /// to that sub-environment.
    pub fn add_statement(
        &mut self,
        project: &mut Project,
        statement: &Statement,
    ) -> compilation::Result<()> {
        // The first separated block documents the module. A block directly
        // adjacent to the first declaration documents that declaration.
        if self.in_preamble
            && self
                .pending_docs
                .last_line
                .is_some_and(|last| last.checked_add(1) != Some(statement.first_line()))
        {
            self.module_docs = std::mem::take(&mut self.pending_docs).text;
            self.in_preamble = false;
        }
        if let StatementInfo::DocComment(text) = &statement.statement {
            self.pending_docs.push(statement.first_line(), text);
            self.add_other_lines(statement);
            return Ok(());
        }
        self.in_preamble = false;
        let docs = self.pending_docs.take(statement.first_line());
        // Failed statements must not leak partially resolved references. Move
        // the index aside so rollback never copies the module's earlier tokens.
        let previous = std::mem::take(&mut self.token_map);
        let line_count = self.line_types.len();
        let result = self.admit_statement(project, statement);
        let pending = std::mem::replace(&mut self.token_map, previous);
        if result.is_ok() {
            if let Some(text) = docs {
                self.document_declaration(statement, text);
            }
            self.token_map.commit(pending);
        } else {
            // Some declarations reserve their source lines before resolving the body.
            self.line_types.truncate(line_count);
        }
        result
    }

    fn document_declaration(&mut self, statement: &Statement, text: String) {
        let name = match &statement.statement {
            StatementInfo::Typeclass(ts) => {
                self.bindings
                    .document(LocalName::unqualified(ts.typeclass_name.text()), text);
                return;
            }
            StatementInfo::Type(ts) if ts.type_expr.is_axiom() => ts.name_token.text(),
            StatementInfo::Structure(ss) => ss.name_token.text(),
            StatementInfo::Inductive(is) => is.name_token.text(),
            StatementInfo::Let(ls) => ls.name_token.text(),
            StatementInfo::Define(ds) => ds.name_token.text(),
            StatementInfo::Theorem(ts) => match ts.name() {
                Some(name) => name,
                None => return,
            },
            StatementInfo::FunctionSatisfy(fs) => fs.name_token.text(),
            StatementInfo::VariableSatisfy(vs) => {
                for declaration in &vs.declarations {
                    self.bindings.document(
                        LocalName::unqualified(declaration.token().text()),
                        text.clone(),
                    );
                }
                return;
            }
            _ => return,
        };
        self.bindings.document(LocalName::unqualified(name), text);
    }

    fn admit_statement(
        &mut self,
        project: &mut Project,
        statement: &Statement,
    ) -> compilation::Result<()> {
        if !matches!(
            statement.statement,
            StatementInfo::Structure(_)
                | StatementInfo::Inductive(_)
                | StatementInfo::Attributes(_)
                | StatementInfo::Instance(_)
                | StatementInfo::Import(_)
        ) {
            return self.add_statement_inner(project, statement);
        }
        // Declaration admission is transactional; failures cannot leak temporary parameters,
        // generated members, proof facts, or source visibility into the parent environment.
        let bindings = self.bindings.clone();
        let node_count = self.nodes.len();
        let explicit_false = self.includes_explicit_false;
        let result = self.add_statement_inner(project, statement);
        if result.is_err() {
            self.bindings = bindings;
            self.nodes.truncate(node_count);
            self.includes_explicit_false = explicit_false;
        }
        result
    }

    fn add_statement_inner(
        &mut self,
        project: &mut Project,
        statement: &Statement,
    ) -> compilation::Result<()> {
        if self.includes_explicit_false {
            return Err(
                statement.error("an explicit 'false' may not be followed by other statements")
            );
        }
        match &statement.statement {
            StatementInfo::DocComment(_) => unreachable!("handled before proof statements"),
            StatementInfo::Type(ts) => self.add_type_statement(project, statement, ts),

            StatementInfo::Let(ls) => {
                self.add_other_lines(statement);
                self.add_let_statement(
                    project,
                    GlobalName::unqualified(self.module_id, ls.name_token.text().to_owned()).into(),
                    &[],
                    ls,
                    statement.range(),
                )
            }

            StatementInfo::Define(ds) => {
                self.add_other_lines(statement);
                self.add_define_statement(
                    project,
                    GlobalName::unqualified(self.module_id, ds.name_token.text().to_owned()).into(),
                    None,
                    &[],
                    ds,
                    statement.range(),
                )
            }

            StatementInfo::Theorem(ts) => self.add_theorem_statement(project, statement, ts),

            StatementInfo::Claim(ps) => self.add_claim_statement(project, statement, ps),

            StatementInfo::ForAll(fas) => self.add_forall_statement(project, statement, fas),

            StatementInfo::If(is) => self.add_if_statement(project, statement, is),

            StatementInfo::VariableSatisfy(vss) => {
                self.add_variable_satisfy_statement(project, statement, vss)
            }

            StatementInfo::FunctionSatisfy(fss) => {
                self.add_function_satisfy_statement(project, statement, fss)
            }

            StatementInfo::Structure(ss) => self.add_structure_statement(project, statement, ss),

            StatementInfo::Inductive(is) => self.add_inductive_statement(project, statement, is),

            StatementInfo::Import(is) => self.add_import_statement(project, statement, is),

            StatementInfo::Attributes(attributes) => {
                self.add_attributes_statement(project, statement, attributes)
            }

            StatementInfo::Numerals(ds) => self.add_numerals_statement(project, statement, ds),

            StatementInfo::Solve(ss) => self.add_solve_statement(project, statement, ss),

            StatementInfo::Problem(body) => self.add_problem_statement(project, statement, body),

            StatementInfo::Typeclass(ts) => self.add_typeclass_statement(project, statement, ts),

            StatementInfo::Instance(instance) => {
                self.add_instance_statement(project, statement, instance)
            }

            StatementInfo::Match(ms) => self.add_match_statement(project, statement, ms),
        }
    }
}
