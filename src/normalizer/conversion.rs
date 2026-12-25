// Modified for Venticorn.
use super::*;

use crate::cnf::Cnf;

/// Only the fact path can reserve existential identities.
enum Symbols<'a> {
    Facts(&'a mut Normalizer),
    Proof(&'a Normalizer),
}

impl Symbols<'_> {
    fn get(&self) -> &Normalizer {
        match self {
            Self::Facts(n) => n,
            Self::Proof(n) => n,
        }
    }
    fn declare(&mut self, ty: AcornType) -> Result<AtomId, String> {
        match self {
            Self::Facts(n) => n.declare_synthetic_atom(ty),
            Self::Proof(_) => Err("a proof claim cannot create a witness".into()),
        }
    }
}

/// One stack slot per source binder. Variable IDs remain fresh across sibling
/// branches because distribution may put both branches in the same clause.
pub(super) struct Conversion<'a> {
    symbols: Symbols<'a>,
    stack: Vec<Term>,
    // An argument can itself be a variable. Only universal binders supply
    // new parameters for a witness, never aliases passed to a lambda.
    universals: Vec<usize>,
    external_vars: Vec<Term>,
    next_variable: usize,
    // Definitions are unconditional. They must not be distributed into the
    // surrounding formula, even when it is negated or occurs in a disjunct.
    definitions: Vec<Clause>,
    // Only occurrences with the same lexical bindings can share a definition.
    lambdas: Vec<(AcornValue, Vec<Term>, Term)>,
}

impl<'a> Conversion<'a> {
    pub(super) fn new(symbols: &'a mut Normalizer) -> Self {
        Self {
            symbols: Symbols::Facts(symbols),
            stack: vec![],
            universals: vec![],
            external_vars: vec![],
            next_variable: 0,
            definitions: Vec::new(),
            lambdas: Vec::new(),
        }
    }

    pub(super) fn proof(symbols: &'a Normalizer) -> Self {
        Self {
            symbols: Symbols::Proof(symbols),
            stack: vec![],
            universals: vec![],
            external_vars: vec![],
            next_variable: 0,
            definitions: Vec::new(),
            lambdas: Vec::new(),
        }
    }

    /// Only facts expand function equality. Proof claims retain the
    /// original typed literal and cannot allocate new witnesses.
    pub(super) fn fact_clauses(&mut self, value: &AcornValue) -> Result<Vec<Clause>, String> {
        let mut clauses = self.clauses(value)?;
        if self.definitions.is_empty() {
            return Ok(clauses);
        }
        self.definitions.append(&mut clauses);
        Ok(std::mem::take(&mut self.definitions))
    }

    /// Lower a functional comparison in its current lexical scope instead of
    /// rewriting every ancestor. A negated equality needs a shared input
    /// witnessing disagreement. Proof claims cannot allocate such witnesses.
    fn compare_functions(
        &mut self,
        left: &AcornValue,
        right: &AcornValue,
        signature: &crate::acorn_type::FunctionType,
        different: bool,
    ) -> Result<Cnf, String> {
        if left.is_term() && right.is_term() {
            return self.pointwise(left, right, signature, different);
        }
        let depth = AtomId::try_from(self.stack.len()).map_err(|_| "too many function binders")?;
        let width = AtomId::try_from(signature.arg_types.len())
            .map_err(|_| "too many function arguments")?;
        let end = depth
            .checked_add(width)
            .ok_or("too many function binders")?;
        let apply = |f: &AcornValue| {
            let args = (depth..end)
                .zip(&signature.arg_types)
                .map(|(id, ty)| AcornValue::Variable(id, ty.clone()))
                .collect();
            AcornValue::apply(f.clone().insert_stack(depth, width), args)
        };
        let body = AcornValue::equals(apply(left), apply(right));
        self.quantified(&signature.arg_types, &body, !different, different)
    }

    fn pointwise(
        &mut self,
        left: &AcornValue,
        right: &AcornValue,
        signature: &crate::acorn_type::FunctionType,
        different: bool,
    ) -> Result<Cnf, String> {
        let a = self.comparison_operand(left)?;
        let b = self.comparison_operand(right)?;
        let ty = self.symbols.get().map.get_type_id(&signature.return_type)?;
        let start = self.stack.len();
        let bind = if different {
            self.push_witnesses(&signature.arg_types)
        } else {
            self.push_universals(&signature.arg_types)
        };
        let result = bind.map(|()| {
            let args = &self.stack[start..];
            a.apply(args, ty).compare(b.apply(args, ty), !different)
        });
        self.restore_scope(start);
        result
    }

    pub(super) fn clauses(&mut self, value: &AcornValue) -> Result<Vec<Clause>, String> {
        self.cnf(value).map(Cnf::into_clauses)
    }

    pub(super) fn cnf(&mut self, value: &AcornValue) -> Result<Cnf, String> {
        self.signed_cnf(value, false)
    }
    fn signed_cnf(&mut self, value: &AcornValue, negate: bool) -> Result<Cnf, String> {
        match value {
            AcornValue::Match(..) => {
                // Boolean matches are conjunctions of guarded cases. Keep
                // the entire conjunction under the requested polarity.
                let depth =
                    AtomId::try_from(self.stack.len()).map_err(|_| "too many match binders")?;
                let expanded = value.clone().replace_match(depth)?.expand_lambdas(depth);
                self.signed_cnf(&expanded, negate)
            }
            AcornValue::Application(app) if self.reduce_lambda_head(app) => {
                if let Some(cnf) = self.apply_lambda(app, |c, body| c.signed_cnf(body, negate))? {
                    return Ok(cnf);
                }
                // Partial and curried calls still need capture-free substitution.
                let reduced = self.reduce_application(value)?;
                self.signed_cnf(&reduced, negate)
            }

            AcornValue::Application(_) if value.contains_match() => self.match_cases(value, negate),
            // Compare each arm under its own guard. An exhaustive match
            // selects one result, even when that result is Boolean.
            AcornValue::Binary(BinaryOp::Equals | BinaryOp::NotEquals, left, right)
                if AcornValue::compare_match_arms(left, right)
                    || !left.is_bool_type() && value.contains_match() =>
            {
                self.match_cases(value, negate)
            }
            AcornValue::Binary(op @ (BinaryOp::Equals | BinaryOp::NotEquals), left, right) => {
                self.comparison(left, right, negate ^ matches!(op, BinaryOp::NotEquals))
            }
            AcornValue::Binary(op, left, right) => {
                let a = self.signed_cnf(left, negate ^ matches!(op, BinaryOp::Implies))?;
                let b = self.signed_cnf(right, negate)?;
                Ok(if matches!(op, BinaryOp::And) ^ negate {
                    a.and(b)
                } else {
                    a.or(b)
                })
            }
            AcornValue::IfThenElse(test, yes, no) => {
                let guard = self.guard(test)?;
                let a = self.signed_cnf(yes, negate)?;
                let b = self.signed_cnf(no, negate)?;
                Ok(guard.select(a, b))
            }
            AcornValue::Try(..) => Err("postfix ? is unsupported in proofs".into()),
            AcornValue::Not(body) => self.signed_cnf(body, !negate),
            AcornValue::ForAll(types, body) => self.quantified(types, body, !negate, negate),
            AcornValue::Exists(types, body) => self.quantified(types, body, negate, negate),
            _ => self.predicate(value, negate),
        }
    }

    fn predicate(&mut self, value: &AcornValue, negate: bool) -> Result<Cnf, String> {
        if let Some(signed) = self
            .symbols
            .get()
            .try_comparison_term(value, Some(&self.stack))?
        {
            return Ok(Cnf::from_literal(Literal::from_signed_term(
                signed.term,
                !(signed.negated ^ negate),
            )));
        }
        if let AcornValue::Application(app) = value {
            return Ok(self.apply_terms(app)?.predicate(negate));
        }
        Err(format!("Cannot convert {value} to literal"))
    }

    fn guard(&mut self, value: &AcornValue) -> Result<Guard, String> {
        if !value.is_bool_type() {
            return Err("expected a Boolean condition".into());
        }
        if let Some(literal) = self
            .symbols
            .get()
            .try_bound_literal(value, Some(&self.stack))?
        {
            return Ok(Guard::Literal(literal));
        }
        Ok(Guard::Formula {
            negative: self.signed_cnf(value, true)?,
            positive: self.signed_cnf(value, false)?,
        })
    }

    pub(super) fn term_with_bindings(
        &mut self,
        value: &AcornValue,
        stack: &[Term],
    ) -> Result<ExtendedTerm, String> {
        self.next_variable = 0;
        self.stack = stack.to_vec();
        self.external_vars.clear();
        // External bindings can contain applied variables or share a
        // variable. Recover each free head just once, in first-use order.
        self.universals.clear();
        let mut seen = HashMap::new();
        for t in stack {
            for (id, ty) in t.iter_vars() {
                match seen.insert(id, ty) {
                    Some(old) if old != ty => {
                        return Err(format!("inconsistent type for variable {id}"))
                    }
                    Some(_) => continue,
                    None => {
                        self.external_vars.push(Term::atom(ty, Atom::Variable(id)));
                        self.next_variable = self.next_variable.max(usize::from(id) + 1);
                    }
                }
            }
        }
        self.branching_term(value)
    }

    fn reduce_lambda_head(&self, app: &FunctionApplication) -> bool {
        let mut head = app.function.as_ref();
        while let AcornValue::Application(inner) = head {
            head = &inner.function;
        }
        // Generated proof lines must match the instantiated clause before
        // beta reduction. Use only a definition already present in this scope.
        head.is_lambda() && self.closed_function(head).is_none()
    }

    /// Bind a saturated lambda without copying its body. Arguments are
    /// read in the caller's scope, before any parameter becomes visible.
    fn apply_lambda<T>(
        &mut self,
        app: &FunctionApplication,
        lower: impl FnOnce(&mut Self, &AcornValue) -> Result<T, String>,
    ) -> Result<Option<T>, String> {
        let AcornValue::Lambda(params, body) = app.function.as_ref() else {
            return Ok(None);
        };
        if params.len() != app.args.len() || !app.args.iter().all(AcornValue::is_term) {
            return Ok(None);
        }
        let start = self.stack.len();
        let result = (|| {
            for (arg, param) in app.args.iter().zip(params) {
                let term = self
                    .symbols
                    .get()
                    .bound_term(arg, Some(&self.stack[..start]))?;
                if term.term_type != self.symbols.get().map.get_type_id(param)? {
                    return Err("wrong lambda argument type".into());
                }
                self.stack.push(term);
            }
            lower(self, body)
        })();
        self.restore_scope(start);
        result.map(Some)
    }

    fn reduce_application(&self, value: &AcornValue) -> Result<AcornValue, String> {
        let depth = AtomId::try_from(self.stack.len()).map_err(|_| "too many lambda binders")?;
        Ok(value.clone().expand_lambdas(depth))
    }

    /// The head has already been checked for a reducible lambda.
    fn apply_terms(&mut self, app: &FunctionApplication) -> Result<ExtendedTerm, String> {
        let AcornType::Function(signature) = app.function.get_type() else {
            return Err("expected a function in term application".into());
        };
        if app.args.is_empty() || app.args.len() > signature.arg_types.len() {
            return Err("wrong argument count in term application".into());
        }
        let result = signature.applied_type(app.args.len());
        check_normalized_type(&result)?;
        let ty = self.symbols.get().map.get_type_id(&result)?;
        if matches!(app.function.as_ref(), AcornValue::IfThenElse(..))
            && app.args.iter().all(AcornValue::is_term)
        {
            let heads = self.branching_term(&app.function)?;
            let args = app
                .args
                .iter()
                .map(|arg| self.symbols.get().bound_term(arg, Some(&self.stack)))
                .collect::<Result<Vec<_>, _>>()?;
            return Ok(heads.apply(&args, ty));
        }
        let head = self.branching_term(&app.function)?;
        let arguments = app.args.iter().map(|arg| self.branching_term(arg));
        head.apply_branches(arguments, ty)
    }

    fn closed_function(&self, value: &AcornValue) -> Option<Term> {
        if !self.stack.is_empty() || !self.external_vars.is_empty() {
            return None;
        }
        self.symbols
            .get()
            .closed_lambdas
            .iter()
            .find_map(|(v, term)| (v == value).then(|| term.clone()))
            .or_else(|| {
                self.symbols
                    .get()
                    .lifted_lambdas
                    .iter()
                    .find_map(|(v, term)| {
                        // The renderer prints the entire abstraction followed by
                        // its captures. Use the unapplied head before lowering them.
                        (v == value).then(|| Term::atom(term.head_type, term.head))
                    })
            })
    }

    // Match a closed use of a previously lifted function. Only ordinary
    // typed constants can instantiate its outer universal parameters.
    // Check the whole substituted expression, including nested binders,
    // before using the existing symbol in search or replay.
    fn instantiated_lambda(&self, value: &AcornValue) -> Option<Term> {
        if !self.external_vars.is_empty() {
            return None;
        }
        let depth = AtomId::try_from(self.stack.len()).ok()?;
        let n = self.symbols.get();
        for (key, term) in &n.lifted_lambdas {
            if term.num_args() == 0 {
                continue;
            }
            let AcornValue::Lambda(types, body) = key else {
                continue;
            };
            if body.get_type() != value.get_type() {
                continue;
            }
            let mut captures = vec![None; types.len()];
            infer_captures(body, value, &mut captures);
            let Some(arguments) = captures.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            // A rendered application may sit inside a witness condition.
            // Shift the closed instance's own binders past every outer
            // slot. A reference to any of those slots must fail this test.
            let mut instance = body.as_ref().clone().bind_values(0, 0, &arguments);
            let mut overflow = false;
            if depth != 0 {
                visit_variables(&mut instance, &mut |slot| {
                    if let Some(shifted) = slot.checked_add(depth) {
                        *slot = shifted;
                    } else {
                        overflow = true;
                    }
                });
            }
            if overflow || instance != *value {
                continue;
            }
            let terms = arguments
                .iter()
                .map(|v| n.bound_term(v, None))
                .collect::<Result<Vec<_>, _>>()
                .ok()?;
            return Some(term.replace_args(terms));
        }
        None
    }

    /// Name a function in argument position and constrain it at arbitrary
    /// inputs. The definition is independent of the polarity of its use.
    fn lambda_term(
        &mut self,
        value: &AcornValue,
        params: &[AcornType],
        body: &AcornValue,
    ) -> Result<ExtendedTerm, String> {
        // The same closed function must denote the same object across
        // facts, even if it is only ever passed to opaque predicates.
        let closed = self.stack.is_empty() && self.external_vars.is_empty();
        if let Some(term) = self.closed_function(value) {
            return Ok(Branching::Plain(term));
        }
        if let Some(term) = self.instantiated_lambda(value) {
            return Ok(Branching::Plain(term));
        }
        if let Some((_, _, term)) = self
            .lambdas
            .iter()
            .find(|(v, scope, _)| v == value && scope == &self.stack)
        {
            return Ok(Branching::Plain(term.clone()));
        }
        // An existing universal abstraction can be applied to any typed
        // arguments, including local aliases supplied by proof replay.
        // Only publish a fresh abstraction if all captures are universal.
        let mut lifted = None;
        let function = if !closed && self.external_vars.is_empty() {
            AtomId::try_from(self.stack.len()).map_err(|_| "too many lambda captures")?;
            let mut body = value.clone();
            let mut slots = vec![false; self.stack.len()];
            visit_variables(&mut body, &mut |i| {
                if let Some(used) = slots.get_mut(*i as usize) {
                    *used = true;
                }
            });
            let mut indices = vec![0; slots.len()];
            let mut args = Vec::new();
            for (i, used) in slots.iter().enumerate() {
                if *used {
                    indices[i] = args.len() as AtomId;
                    args.push(self.stack[i].clone());
                }
            }
            // Remove only unused outer slots. All inner binders move by
            // the same amount, preserving their relative indices.
            let unused = (slots.len() - args.len()) as AtomId;
            visit_variables(&mut body, &mut |i| {
                *i = indices
                    .get(*i as usize)
                    .copied()
                    .unwrap_or_else(|| *i - unused)
            });
            let types: Vec<_> = args
                .iter()
                .map(|t| self.symbols.get().map.get_type(t.term_type).clone())
                .collect();
            let key = AcornValue::lambda(types.clone(), body);
            if types.is_empty() {
                if let Some((_, term)) = self
                    .symbols
                    .get()
                    .closed_lambdas
                    .iter()
                    .find(|(v, _)| v == &key)
                {
                    return Ok(Branching::Plain(term.clone()));
                }
            }
            if let Some((_, term)) = self
                .symbols
                .get()
                .lifted_lambdas
                .iter()
                .find(|(v, _)| v == &key)
            {
                return Ok(Branching::Plain(term.replace_args(args)));
            }
            if self.universals.len() == self.stack.len() {
                lifted = Some(key);
                self.witness_term(&value.get_type(), &args, &types)?
            } else {
                self.make_witness(&value.get_type())?
            }
        } else {
            self.make_witness(&value.get_type())?
        };
        let start = self.stack.len();
        let definition = (|| -> Result<Cnf, String> {
            self.push_universals(params)?;
            let output = body.get_type();
            let result = self.symbols.get().map.get_type_id(&output)?;
            let applied = Branching::Plain(function.clone()).apply(&self.stack[start..], result);
            if output == AcornType::Bool {
                let positive = self.signed_cnf(body, false)?;
                let negative = self.signed_cnf(body, true)?;
                Ok(Cnf::define_predicate(
                    applied.into_plain()?,
                    positive,
                    negative,
                ))
            } else {
                Ok(applied.compare(self.branching_term(body)?, true))
            }
        })();
        self.restore_scope(start);
        self.definitions.extend(definition?.into_clauses());
        if closed {
            if let Symbols::Facts(n) = &mut self.symbols {
                n.closed_lambdas.push((value.clone(), function.clone()));
            }
        } else if let Some(key) = lifted {
            if let Symbols::Facts(n) = &mut self.symbols {
                if function.num_args() == 0 {
                    n.closed_lambdas.push((key, function.clone()));
                } else {
                    n.lifted_lambdas.push((key, function.clone()));
                }
            }
        } else {
            self.lambdas
                .push((value.clone(), self.stack.clone(), function.clone()));
        }
        Ok(Branching::Plain(function))
    }

    fn branching_term(&mut self, value: &AcornValue) -> Result<ExtendedTerm, String> {
        if matches!(value, AcornValue::Try(..)) {
            return Err("postfix ? is unsupported in proofs".into());
        }
        if let AcornValue::Lambda(params, body) = value {
            return self.lambda_term(value, params, body);
        }
        if let AcornValue::Application(app) = value {
            if self.reduce_lambda_head(app) {
                if let Some(term) = self.apply_lambda(app, Self::branching_term)? {
                    return Ok(term);
                }
                let reduced = self.reduce_application(value)?;
                return self.branching_term(&reduced);
            }
            return self.apply_terms(app);
        }
        // Only fact lowering can introduce a fresh predicate. Proof claims
        // must resolve every name from the caller's existing symbol table.
        if matches!(self.symbols, Symbols::Facts(_))
            && matches!(
                value,
                AcornValue::Binary(..)
                    | AcornValue::Not(..)
                    | AcornValue::Bool(false)
                    | AcornValue::ForAll(..)
                    | AcornValue::Exists(..)
            )
        {
            let term = self.make_witness(&AcornType::Bool)?;
            let positive = self.signed_cnf(value, false)?;
            let negative = self.signed_cnf(value, true)?;
            self.definitions
                .extend(Cnf::define_predicate(term.clone(), positive, negative).into_clauses());
            return Ok(Branching::Plain(term));
        }
        let AcornValue::IfThenElse(test, yes, no) = value else {
            return self
                .symbols
                .get()
                .bound_term(value, Some(&self.stack))
                .map(Branching::Plain);
        };
        if !yes.is_type(&no.get_type()) {
            return Err("conditional branches have different types".into());
        }
        Ok(Branching::If(Box::new((
            self.guard(test)?,
            self.branching_term(yes)?,
            self.branching_term(no)?,
        ))))
    }

    /// An exhaustive match contributes one guarded consequence per case.
    /// Keep the constructor guard fixed when negating the surrounding claim.
    fn match_cases(&mut self, value: &AcornValue, negate: bool) -> Result<Cnf, String> {
        let start = self.stack.len();
        let depth = AtomId::try_from(start).map_err(|_| "too many match binders")?;
        let (scrutinee, cases) = value
            .extract_one_match(depth)
            .ok_or("match inside a higher-order function cannot be normalized yet")?;
        if cases.is_empty() {
            return Err("match must contain at least one case".into());
        }
        let mut answer = Cnf::true_value();
        for (vars, pattern, result) in cases {
            let count = AtomId::try_from(vars.len()).map_err(|_| "too many pattern variables")?;
            let inner = depth.checked_add(count).ok_or("too many match binders")?;
            let test = AcornValue::equals(scrutinee.clone().insert_stack(depth, count), pattern)
                .expand_lambdas(inner);
            let result = result.expand_lambdas(inner);
            let row = self.push_universals(&vars).and_then(|()| {
                let guard = self.signed_cnf(&test, true)?;
                Ok::<_, String>(guard.or(self.signed_cnf(&result, negate)?))
            });
            self.restore_scope(start);
            answer = answer.and(row?);
        }
        Ok(answer)
    }

    fn restore_scope(&mut self, start: usize) {
        self.stack.truncate(start);
        while self.universals.last().is_some_and(|i| *i >= start) {
            self.universals.pop();
        }
    }

    fn quantified(
        &mut self,
        types: &[AcornType],
        body: &AcornValue,
        universal: bool,
        negate: bool,
    ) -> Result<Cnf, String> {
        let start = self.stack.len();
        let pushed = if universal {
            self.push_universals(types)
        } else {
            self.push_witnesses(types)
        };
        let result = pushed.and_then(|()| self.signed_cnf(body, negate));
        self.restore_scope(start);
        result
    }

    fn comparison_operand(&mut self, value: &AcornValue) -> Result<ExtendedTerm, String> {
        match self
            .symbols
            .get()
            .try_plain_term(value, Some(&self.stack))?
        {
            Some(term) => Ok(Branching::Plain(term)),
            None => self.branching_term(value),
        }
    }

    fn comparison(
        &mut self,
        left: &AcornValue,
        right: &AcornValue,
        different: bool,
    ) -> Result<Cnf, String> {
        let n = self.symbols.get();
        let boolean = left.is_bool_type();
        if boolean != right.is_bool_type() {
            return Err("expected terms of the same type in a comparison".into());
        }
        if !boolean {
            if matches!(self.symbols, Symbols::Facts(_)) {
                if let AcornType::Function(signature) = left.get_type() {
                    return self.compare_functions(left, right, &signature, different);
                }
            }
            let a = self.comparison_operand(left)?;
            let b = self.comparison_operand(right)?;
            return Ok(a.compare(b, !different));
        }
        if let Some(a) = n.try_comparison_term(left, Some(&self.stack))? {
            if let Some(b) = n.try_comparison_term(right, Some(&self.stack))? {
                return Ok(Cnf::from_literal(a.compare(b, different)));
            }
        }

        // Compare left with the complement of right for disequality.
        // Lower the two directions separately so quantified occurrences
        // never inherit the opposite polarity's witnesses.
        let next = self.next_variable;
        let witnesses = self.symbols.get().synthetic_types.len();
        let left_negative = self.signed_cnf(left, true)?;
        let right_match = self.signed_cnf(right, different)?;
        // An application can expose a single predicate in just one polarity.
        // Keep separate scopes for quantified occurrences in each direction.
        let left_positive = self.signed_cnf(left, false)?;
        let right_mismatch = self.signed_cnf(right, !different)?;
        if self.next_variable == next && self.symbols.get().synthetic_types.len() == witnesses {
            if let (Some((a, x)), Some((b, y))) = (
                left_negative.match_negated(&left_positive),
                right_match.match_negated(&right_mismatch),
            ) {
                return Ok(Cnf::from_literal(Literal::new(
                    x != y,
                    a.clone(),
                    b.clone(),
                )));
            }
        }
        let forward = left_negative.or(right_match);
        Ok(forward.and(left_positive.or(right_mismatch)))
    }

    fn push_universals(&mut self, types: &[AcornType]) -> Result<(), String> {
        for ty in types {
            let id =
                AtomId::try_from(self.next_variable).map_err(|_| "too many bound variables")?;
            self.next_variable += 1;
            self.universals.push(self.stack.len());
            self.stack.push(Term::atom(
                self.symbols.get().map.get_type_id(ty)?,
                Atom::Variable(id),
            ));
        }

        Ok(())
    }

    fn push_witnesses(&mut self, types: &[AcornType]) -> Result<(), String> {
        let terms = self.make_witnesses(types)?;
        self.stack.extend(terms);
        Ok(())
    }

    /// Allocate one witness with exactly the dependencies of the current scope.
    fn make_witness(&mut self, ty: &AcornType) -> Result<Term, String> {
        let (args, params) = self.witness_inputs();
        self.witness_term(ty, &args, &params)
    }

    /// Construct a whole group against the same outer scope.
    fn make_witnesses(&mut self, types: &[AcornType]) -> Result<Vec<Term>, String> {
        if let [ty] = types {
            return self.make_witness(ty).map(|term| vec![term]);
        }
        let (args, params) = self.witness_inputs();
        types
            .iter()
            .map(|ty| self.witness_term(ty, &args, &params))
            .collect()
    }
    fn witness_inputs(&self) -> (Vec<Term>, Vec<AcornType>) {
        let args: Vec<_> = self
            .external_vars
            .iter()
            .cloned()
            .chain(self.universals.iter().map(|&i| self.stack[i].clone()))
            .collect();
        let params: Vec<_> = args
            .iter()
            .map(|arg| self.symbols.get().map.get_type(arg.term_type).clone())
            .collect();
        (args, params)
    }
    fn witness_term(
        &mut self,
        ty: &AcornType,
        args: &[Term],
        params: &[AcornType],
    ) -> Result<Term, String> {
        let signature = AcornType::functional(params.to_vec(), ty.clone());
        let atom = self.symbols.declare(signature.clone())?;
        let head = self.symbols.get().map.get_type_id(&signature)?;
        let result = self.symbols.get().map.get_type_id(ty)?;
        Ok(Term::new(
            result,
            head,
            Atom::Synthetic(atom),
            args.to_vec(),
        ))
    }
}

#[cfg(test)]
#[test]
fn failed_quantifiers_restore_the_binding_stack() {
    let n = Normalizer::new();
    let mut cv = Conversion::proof(&n);
    let invalid = AcornValue::Variable(1, AcornType::Bool);
    assert!(cv
        .quantified(&[AcornType::Bool], &invalid, true, false)
        .is_err());
    assert!(cv.stack.is_empty());
    assert!(cv.universals.is_empty());
}

#[cfg(test)]
#[test]
fn independent_term_conditions_cover_all_pairs() {
    let branch = |test, x, y| {
        Branching::If(Box::new((
            Guard::Literal(Literal::parse(test)),
            Branching::Plain(Term::parse(x)),
            Branching::Plain(Term::parse(y)),
        )))
    };
    let rows: Vec<_> = branch("c1", "c2", "c3")
        .compare(branch("c4", "c5", "c6"), false)
        .into_iter()
        .collect();
    assert_eq!(rows.len(), 4);
    for (i, row) in rows.iter().enumerate() {
        assert_eq!(row.len(), 3);
        assert_eq!(row[0], Literal::from_signed_term(Term::parse("c1"), i >= 2));
        assert_eq!(
            row[1],
            Literal::from_signed_term(Term::parse("c4"), i % 2 == 1)
        );
        assert_eq!(
            row[2],
            Literal::new(
                false,
                Term::parse(if i >= 2 { "c3" } else { "c2" }),
                Term::parse(if i % 2 == 1 { "c6" } else { "c5" })
            )
        );
    }
}

#[cfg(test)]
#[test]
fn lambda_in_a_term_position_preserves_the_outer_binding() {
    let n = Normalizer::new();
    let b = AcornType::Bool;
    let v = |i| AcornValue::Variable(i, b.clone());
    let body = AcornValue::IfThenElse(
        Box::new(v(1)),
        Box::new(v(0)),
        Box::new(AcornValue::Bool(true)),
    );
    let apply = AcornValue::apply(AcornValue::lambda(vec![b.clone()], body), vec![v(0)]);

    let x = Term::atom(Term::new_true().term_type, Atom::Variable(0));
    let mut c = Conversion::proof(&n);
    let term = c
        .term_with_bindings(&apply, std::slice::from_ref(&x))
        .unwrap();
    let Branching::If(branch) = term else {
        panic!("lost conditional")
    };
    assert_eq!(
        *branch,
        (
            Guard::Literal(Literal::positive(x.clone())),
            Branching::Plain(x),
            Branching::Plain(Term::new_true())
        )
    );
}

#[cfg(test)]
#[test]
fn curried_application_reduces_before_term_assembly() {
    let n = Normalizer::new();
    let b = AcornType::Bool;
    let first = AcornValue::lambda(
        vec![b.clone(), b.clone()],
        AcornValue::Variable(0, b.clone()),
    );
    let pick = AcornValue::apply(first, vec![AcornValue::Variable(0, b)]);
    let app = AcornValue::apply(pick, vec![AcornValue::Bool(true)]);
    let x = Term::atom(Term::new_true().term_type, Atom::Variable(2));
    let term = Conversion::proof(&n)
        .term_with_bindings(&app, std::slice::from_ref(&x))
        .unwrap();
    assert_eq!(term, Branching::Plain(x));
}

#[cfg(test)]
#[test]
fn witness_dependencies_exclude_an_alias_of_a_universal() {
    let mut n = Normalizer::new();
    let mut c = Conversion::new(&mut n);
    c.push_universals(&[AcornType::Bool]).unwrap();
    c.stack.push(c.stack[0].clone());
    c.push_witnesses(&[AcornType::Bool]).unwrap();
    assert_eq!(c.stack[2].args, c.stack[..1]);
    c.restore_scope(1);
    assert_eq!(c.universals, [0]);
    c.restore_scope(0);
    assert!(c.universals.is_empty());
}

#[cfg(test)]
#[test]
fn witness_group_does_not_extend_its_own_scope() {
    let mut n = Normalizer::new();
    let mut c = Conversion::new(&mut n);
    c.push_universals(&[AcornType::Bool]).unwrap();
    let w = c
        .make_witnesses(&[AcornType::Bool, AcornType::Bool])
        .unwrap();
    assert_eq!(c.stack.len(), 1);
    assert_ne!(w[0].head, w[1].head);
    for t in w {
        assert_eq!(t.args, c.stack);
    }
}

#[cfg(test)]
#[test]
fn lambda_aliases_leave_scope_even_on_failure() {
    let n = Normalizer::new();
    let mut c = Conversion::proof(&n);
    let b = AcornType::Bool;
    let app = AcornValue::apply(
        AcornValue::lambda(vec![b.clone()], AcornValue::Variable(1, b)),
        vec![AcornValue::Bool(true)],
    );
    assert!(c.branching_term(&app).is_err());
    assert!(c.stack.is_empty() && c.universals.is_empty());
}

#[cfg(test)]
#[test]
fn a_signed_lambda_result_cannot_be_used_as_an_unsigned_argument() {
    let n = Normalizer::new();
    let b = AcornType::Bool;
    let lambda = |x| AcornValue::lambda(vec![b.clone()], x);
    let inner = AcornValue::apply(
        lambda(AcornValue::Not(Box::new(AcornValue::Variable(
            0,
            b.clone(),
        )))),
        vec![AcornValue::Bool(true)],
    );
    let mut c = Conversion::proof(&n);
    assert_eq!(c.cnf(&inner).unwrap(), Cnf::false_value());
    assert_eq!(c.signed_cnf(&inner, true).unwrap(), Cnf::true_value());
    assert!(c.branching_term(&inner).is_err());
    assert!(c.stack.is_empty());
}

#[cfg(test)]
#[test]
fn lambda_parameters_are_bound_simultaneously() {
    let n = Normalizer::new();
    let b = AcornType::Bool;
    let v = |i| AcornValue::Variable(i, b.clone());
    let body = AcornValue::IfThenElse(Box::new(v(2)), Box::new(v(3)), Box::new(v(2)));
    let app = AcornValue::apply(
        AcornValue::lambda(vec![b.clone(), b.clone()], body),
        vec![v(1), v(0)],
    );
    let x = |i| Term::atom(Term::new_true().term_type, Atom::Variable(i));
    let mut c = Conversion::proof(&n);
    let args = [x(4), x(3)];
    let tree = c.term_with_bindings(&app, &args).unwrap();
    assert_eq!(
        tree,
        Branching::If(Box::new((
            Guard::Literal(Literal::positive(x(3))),
            Branching::Plain(x(4)),
            Branching::Plain(x(3))
        )))
    );
    assert_eq!(c.stack, args);
    assert_eq!(c.external_vars, args);
    assert!(c.universals.is_empty());
}

#[cfg(test)]
#[test]
fn compare_only_reachable_pairs_for_a_shared_literal_guard() {
    let test = Literal::parse("c0");
    let pair = |x, y| {
        Branching::If(Box::new((
            Guard::Literal(test.clone()),
            Branching::Plain(Term::parse(x)),
            Branching::Plain(Term::parse(y)),
        )))
    };
    for sign in [false, true] {
        let result = pair("c1", "c2").compare(pair("c3", "c4"), sign);
        let lit = |x, y| Literal::new(sign, Term::parse(x), Term::parse(y));
        assert_eq!(
            result,
            Cnf::literal_if(test.clone(), lit("c1", "c3"), lit("c2", "c4"))
        );
    }
}

#[cfg(test)]
#[test]
fn predicate_comparison_matches_explicit_expansion() {
    let b = AcornType::Bool;
    for arity in 1..=3 {
        let signature = AcornType::functional(vec![b.clone(); arity], b.clone());
        let fun = |s: &str| AcornValue::constant(ModuleId(2), s.into(), vec![], signature.clone());
        for different in [false, true] {
            let value = if different {
                AcornValue::not_equals(fun("f"), fun("g"))
            } else {
                AcornValue::equals(fun("f"), fun("g"))
            };
            let expanded = value.replace_function_equality(0);
            let mut direct = Normalizer::new();
            let mut reference = Normalizer::new();
            let actual = direct.convert_then_normalize(&value, false.into()).unwrap();
            let expected = reference
                .convert_then_normalize(&expanded, false.into())
                .unwrap();
            assert_eq!(actual, expected);
            assert_eq!(direct.synthetic_types, reference.synthetic_types);
            assert_eq!(
                direct.synthetic_types.len(),
                if different { arity } else { 0 }
            );
        }
    }
}

#[cfg(test)]
#[test]
fn invalid_application_shapes_return_errors_before_lowering() {
    let n = Normalizer::new();
    let mut c = Conversion::proof(&n);
    let truth = AcornValue::Bool(true);
    let ty = AcornType::functional(vec![AcornType::Bool], AcornType::Bool);
    let head = AcornValue::Variable(0, ty);
    let app = |f, args| FunctionApplication {
        function: Box::new(f),
        args,
    };
    assert!(c
        .apply_terms(&app(truth.clone(), vec![truth.clone()]))
        .is_err());
    assert!(c.apply_terms(&app(head.clone(), vec![])).is_err());
    assert!(c
        .apply_terms(&app(head, vec![truth.clone(), truth]))
        .is_err());
}

#[cfg(test)]
#[test]
fn predicate_inequality_and_negated_equality_share_one_witness_tuple() {
    let b = AcornType::Bool;
    let ty = AcornType::functional(vec![b.clone(), b.clone()], b);
    let f = |name: &str| AcornValue::constant(ModuleId(2), name.into(), vec![], ty.clone());
    let neq = AcornValue::not_equals(f("f"), f("g"));
    let negated = AcornValue::Not(Box::new(AcornValue::equals(f("f"), f("g"))));
    let mut a = Normalizer::new();
    let mut b = Normalizer::new();
    let direct = a.normalize_value(&neq, false).unwrap();
    assert_eq!(direct, b.normalize_value(&negated, false).unwrap());
    assert_eq!(a.synthetic_types, b.synthetic_types);
    assert_eq!(a.synthetic_types.len(), 2);
    assert_eq!(direct.len(), 1);
    let lit = &direct[0].literals[0];
    assert!(!lit.positive);
    assert_eq!(lit.left.args, lit.right.args);
    assert_eq!(lit.left.args.len(), 2);
    assert_ne!(lit.left.args[0], lit.left.args[1]);
}

#[cfg(test)]
#[test]
fn external_arguments_contribute_distinct_typed_variable_heads() {
    let mut n = Normalizer::new();
    let b = AcornType::Bool;
    let ty = n
        .map
        .add_type(&AcornType::functional(vec![b.clone()], b.clone()));
    let id = Term::new_true().term_type;
    let x = Term::atom(id, Atom::Variable(1));
    let f = Term::atom(ty, Atom::Variable(3));
    let app = Term::new(id, ty, f.head, vec![x.clone()]);
    let mut c = Conversion::new(&mut n);
    c.term_with_bindings(&AcornValue::Bool(true), &[app, x.clone()])
        .unwrap();
    assert_eq!(c.next_variable, 4);
    let w = c.make_witnesses(&[b]).unwrap();
    assert_eq!(w[0].args, vec![f, x]);
}

#[cfg(test)]
#[test]
fn predicate_lambdas_compare_at_one_shared_input() {
    let b = AcornType::Bool;
    let ty = AcornType::functional(vec![b.clone()], b.clone());
    let pred = |s: &str| AcornValue::constant(ModuleId(2), s.into(), vec![], ty.clone());
    let body = AcornValue::apply(pred("f"), vec![AcornValue::Variable(0, b.clone())]);
    for negated in [false, true] {
        let result = if negated {
            AcornValue::Not(Box::new(body.clone()))
        } else {
            body.clone()
        };
        let lam = AcornValue::lambda(vec![b.clone()], result);
        for different in [false, true] {
            let value = if different {
                AcornValue::not_equals(lam.clone(), pred("g"))
            } else {
                AcornValue::equals(lam.clone(), pred("g"))
            };
            let mut n = Normalizer::new();
            let clauses = n.normalize_value(&value, false).unwrap();
            let [clause] = clauses.as_slice() else {
                panic!("{clauses:?}")
            };
            let [lit] = clause.literals.as_slice() else {
                panic!("{clause:?}")
            };
            assert_eq!(lit.positive, negated == different);
            assert_eq!(lit.left.args, lit.right.args);
            assert_eq!(lit.left.args.len(), 1);
            assert_eq!(lit.left.args[0].head.is_variable(), !different);
            assert_eq!(n.synthetic_types.len(), usize::from(different));
        }
    }
}

#[cfg(test)]
#[test]
fn scoped_witness_retains_nonconsecutive_outer_variables() {
    let mut n = Normalizer::new();
    let b = AcornType::Bool;
    let mut c = Conversion::new(&mut n);
    c.push_universals(std::slice::from_ref(&b)).unwrap();
    c.push_universals(std::slice::from_ref(&b)).unwrap();
    c.restore_scope(1);
    c.push_universals(std::slice::from_ref(&b)).unwrap();
    let term = c.make_witness(&b).unwrap();
    assert_eq!(term.args, c.stack);
    assert_eq!(term.args[1].head, Atom::Variable(2));
    assert_eq!(
        c.symbols.get().get_synthetic_type(0),
        Some(&AcornType::functional(vec![b.clone(), b.clone()], b))
    );
}

// Collect candidate substitutions only. Equality after substitution
// is the authority, so unsupported shapes simply miss this optimization.
fn infer_captures(pattern: &AcornValue, value: &AcornValue, slots: &mut [Option<AcornValue>]) {
    use AcornValue::*;
    match (pattern, value) {
        (Variable(i, ty), Constant(c))
            if c.instance_type == *ty && !c.global_name().is_internal() =>
        {
            if let Some(slot) = slots.get_mut(usize::from(*i)) {
                slot.get_or_insert_with(|| value.clone());
            }
        }
        (Lambda(_, x), Lambda(_, y)) => infer_captures(x, y, slots),
        (Application(x), Application(y)) => {
            infer_captures(&x.function, &y.function, slots);
            for (a, b) in x.args.iter().zip(&y.args) {
                infer_captures(a, b, slots);
            }
        }
        _ => {}
    }
}

fn visit_variables(value: &mut AcornValue, f: &mut impl FnMut(&mut AtomId)) {
    use AcornValue::*;
    match value {
        Variable(i, _) => f(i),
        Constant(_) | Bool(_) => {}
        Application(app) => {
            visit_variables(&mut app.function, f);
            for arg in &mut app.args {
                visit_variables(arg, f);
            }
        }
        Lambda(_, body) | ForAll(_, body) | Exists(_, body) | Not(body) | Try(body, _) => {
            visit_variables(body, f)
        }
        Binary(_, a, b) => {
            visit_variables(a, f);
            visit_variables(b, f);
        }
        IfThenElse(test, a, b) => {
            visit_variables(test, f);
            visit_variables(a, f);
            visit_variables(b, f);
        }
        Match(input, cases) => {
            visit_variables(input, f);
            for (_, pat, arm) in cases {
                visit_variables(pat, f);
                visit_variables(arm, f);
            }
        }
    }
}
