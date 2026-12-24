// Modified for Venticorn.
use crate::atom::{Atom, AtomId};
use crate::clause::Clause;
use crate::literal::Literal;
use crate::term::{Term, TypeId};

// A VariableMap finds substitutions that instantiate, to turn a more general term
// into a more specific one.
#[derive(Clone, Default, Debug, Eq, PartialEq, Hash)]
pub struct VariableMap {
    map: Vec<Option<Term>>,
}

impl VariableMap {
    pub fn new() -> VariableMap {
        VariableMap { map: Vec::new() }
    }

    pub fn max_output_variable(&self) -> Option<AtomId> {
        self.iter().filter_map(|(_, t)| t.max_variable()).max()
    }

    pub fn get_mapping(&self, i: AtomId) -> Option<&Term> {
        let i = i as usize;
        if i >= self.map.len() {
            None
        } else {
            self.map[i].as_ref()
        }
    }

    pub fn match_var(&mut self, var_id: AtomId, special_term: &Term) -> bool {
        let var_id = var_id as usize;
        if var_id >= self.map.len() {
            self.map.resize(var_id + 1, None);
        }
        match &self.map[var_id] {
            None => {
                self.map[var_id] = Some(special_term.clone());
                true
            }
            Some(general_term) => general_term == special_term,
        }
    }

    fn match_atoms(&mut self, atom_type: TypeId, general: &Atom, special: &Atom) -> bool {
        if let Atom::Variable(i) = general {
            self.match_var(*i, &Term::atom(atom_type, *special))
        } else {
            general == special
        }
    }

    pub fn match_terms(&mut self, general: &Term, special: &Term) -> bool {
        self.match_term(general, special, false)
    }

    // The proof checker matches only towards a known ground instance. Unlike
    // search, no variable in the submitted line can acquire a binding.
    pub(crate) fn match_ground_instance(&mut self, general: &Term, special: &Term) -> bool {
        debug_assert!(!special.has_any_variable());
        self.match_term(general, special, true)
    }

    fn match_term(&mut self, general: &Term, special: &Term, partial: bool) -> bool {
        if general.get_term_type() != special.get_term_type() {
            return false;
        }

        // Handle the case where a general variable is specializing to the whole term
        if let Some(i) = general.atomic_variable() {
            return self.match_var(i, special);
        }

        if partial && !general.args.is_empty() && special.args.len() > general.args.len() {
            if let Atom::Variable(i) = general.head {
                let (prefix, suffix) = special
                    .args
                    .split_at(special.args.len() - general.args.len());
                let bound = Term::new(
                    general.head_type,
                    special.head_type,
                    special.head,
                    prefix.to_vec(),
                );
                return self.match_var(i, &bound)
                    && general
                        .args
                        .iter()
                        .zip(suffix)
                        .all(|(a, b)| self.match_term(a, b, true));
            }
        }
        if general.head_type != special.head_type {
            return false;
        }
        if general.args.len() != special.args.len() {
            return false;
        }

        if !self.match_atoms(general.head_type, &general.head, &special.head) {
            return false;
        }

        for (g, s) in general.args.iter().zip(special.args.iter()) {
            if !self.match_term(g, s, partial) {
                return false;
            }
        }
        true
    }

    pub fn len(&self) -> usize {
        self.map.len()
    }

    pub fn get(&self, i: usize) -> Option<&Term> {
        self.map.get(i).and_then(|opt| opt.as_ref())
    }

    pub fn set(&mut self, i: AtomId, term: Term) {
        let i = i as usize;
        if i >= self.map.len() {
            self.map.resize(i + 1, None);
        }
        self.map[i] = Some(term);
    }

    pub fn has_mapping(&self, i: AtomId) -> bool {
        let i = i as usize;
        i < self.map.len() && self.map[i].is_some()
    }

    pub fn iter(&self) -> impl Iterator<Item = (usize, &Term)> {
        self.map
            .iter()
            .enumerate()
            .filter_map(|(i, opt)| opt.as_ref().map(|term| (i, term)))
    }

    pub fn apply_to_all<F>(&mut self, mut f: F)
    where
        F: FnMut(&Term) -> Term,
    {
        for opt in &mut self.map {
            if let Some(term) = opt {
                *term = f(term);
            }
        }
    }

    pub fn push_none(&mut self) {
        self.map.push(None);
    }

    /// Assigned terms must be ground. An unassigned slot is harmless until read.
    pub fn output_has_any_variable(&self) -> bool {
        self.map.iter().flatten().any(Term::has_any_variable)
    }

    pub fn is_empty(&self) -> bool {
        self.map.is_empty()
    }

    /// Preserve unbound slots explicitly in a partial specialization.
    /// Callers must still ground them before passing a clause to the checker.
    pub fn keep_unmapped(&mut self, clause: &Clause) -> Result<(), &'static str> {
        let mut missing = std::collections::BTreeMap::new();
        for (ty, atom) in clause.literals.iter().flat_map(Literal::typed_atoms) {
            let Atom::Variable(id) = atom else {
                continue;
            };
            if let Some(term) = self.get_mapping(id) {
                if term.get_term_type() != ty {
                    return Err("mistyped proof substitution");
                }
            } else if missing.insert(id, ty).is_some_and(|prior| prior != ty) {
                return Err("conflicting types for unmapped proof variable");
            }
        }
        for (id, ty) in missing {
            self.set(id, Term::atom(ty, Atom::Variable(id)));
        }
        Ok(())
    }

    /// Ground the output scope without confusing output numbers with the
    /// indices of the input substitution. Check every replacement first.
    pub fn fill_unresolved(
        &mut self,
        choices: &std::collections::BTreeMap<AtomId, Term>,
    ) -> Result<(), &'static str> {
        let mut slots = std::collections::BTreeMap::new();
        self.unresolved_types(&mut slots)?;
        for (&id, ty) in &slots {
            let replacement = choices.get(&id).ok_or("unresolved proof variable")?;
            if replacement.has_any_variable() || replacement.get_term_type() != *ty {
                return Err("invalid arbitrary value");
            }
        }
        for id in slots.keys() {
            self.apply_to_all(|term| term.replace_variable(*id, &choices[id]));
        }
        Ok(())
    }

    /// Collect outstanding variable slots in the output scope, including
    /// higher-order heads. A slot must have a single type throughout.
    pub fn unresolved_types(
        &self,
        slots: &mut std::collections::BTreeMap<AtomId, TypeId>,
    ) -> Result<(), &'static str> {
        for (_, term) in self.iter() {
            if !term.has_any_variable() {
                continue;
            }
            for (ty, atom) in term.typed_atoms() {
                if let Atom::Variable(id) = atom {
                    if slots.insert(id, ty).is_some_and(|prev| prev != ty) {
                        return Err("conflicting types for unresolved proof variable");
                    }
                }
            }
        }
        Ok(())
    }

    /// Specialize every literal with one consistent ground substitution.
    /// Incomplete and mistyped substitutions cannot produce concrete evidence.
    pub fn specialize_clause(&self, clause: &Clause) -> Option<Clause> {
        let mut result = self.specialize_for_replay(clause)?;
        result.normalize();
        Some(result)
    }

    /// Preserve the literal positions of a premise until it has been checked.
    /// Substitution can turn two different literals into the same one.
    pub(crate) fn specialize_for_replay(&self, clause: &Clause) -> Option<Clause> {
        let mut output = Vec::with_capacity(clause.len());
        for l in &clause.literals {
            output.push(Literal::new(
                l.positive,
                self.ground_term(&l.left)?,
                self.ground_term(&l.right)?,
            ));
        }
        Some(Clause { literals: output })
    }

    /// Check bindings without constructing a temporary term.
    pub(crate) fn grounds(&self, t: &Term) -> bool {
        if let Atom::Variable(i) = t.head {
            let Some(bound) = self.get_mapping(i) else {
                return false;
            };
            if bound.term_type != t.head_type || bound.has_any_variable() {
                return false;
            }
        }
        t.args.iter().all(|a| self.grounds(a))
    }

    /// Preserve side positions until trace replay has accounted for direction.
    pub(crate) fn ground_literal(&self, literal: &Literal) -> Option<Literal> {
        Some(Literal {
            positive: literal.positive,
            left: self.ground_term(&literal.left)?,
            right: self.ground_term(&literal.right)?,
        })
    }

    pub(crate) fn ground_term(&self, t: &Term) -> Option<Term> {
        let mut out = match t.head {
            Atom::Variable(i) => {
                let bound = self.get_mapping(i)?;
                if bound.term_type != t.head_type || bound.has_any_variable() {
                    return None;
                }
                let mut out = bound.clone();
                out.term_type = t.term_type;
                out
            }
            _ => Term::new(t.term_type, t.head_type, t.head, Vec::new()),
        };
        for arg in &t.args {
            out.push_arg(self.ground_term(arg)?);
        }
        Some(out)
    }

    /// Apply a possibly partial substitution once, without normalization.
    /// Unmapped input variables keep their identity. Variables in a replacement
    /// already belong to the output scope and must never be substituted again.
    /// Use ground_term when building evidence for replay.
    pub fn instantiate(&self, term: &Term) -> Term {
        let replacement = match term.head {
            Atom::Variable(i) => self.get_mapping(i),
            _ => None,
        };
        let mut answer = if let Some(prefix) = replacement {
            let mut args = Vec::with_capacity(prefix.args.len() + term.args.len());
            args.extend_from_slice(&prefix.args);
            Term::new(term.term_type, prefix.head_type, prefix.head, args)
        } else {
            Term::new(
                term.term_type,
                term.head_type,
                term.head,
                Vec::with_capacity(term.args.len()),
            )
        };

        // Recurse on the arguments
        for arg in &term.args {
            answer.push_arg(self.instantiate(arg));
        }

        answer
    }
}

impl From<Vec<Option<Term>>> for VariableMap {
    fn from(map: Vec<Option<Term>>) -> Self {
        Self { map }
    }
}

impl std::fmt::Display for VariableMap {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "(")?;
        let mut first = true;
        for (i, term) in self.iter() {
            if !first {
                write!(f, ", ")?;
            }
            write!(f, "x{} -> {}", i, term)?;
            first = false;
        }
        write!(f, ")")
    }
}

#[test]
fn unresolved_types_include_nested_arguments_and_heads() {
    let mut map = VariableMap::new();
    let term = Term::new(
        1,
        3,
        Atom::Variable(7),
        vec![Term::atom(2, Atom::Variable(4))],
    );
    map.set(1, term);
    let mut slots = std::collections::BTreeMap::new();
    map.unresolved_types(&mut slots).unwrap();
    assert_eq!(slots.into_iter().collect::<Vec<_>>(), vec![(4, 2), (7, 3)]);
    map.set(2, Term::atom(4, Atom::Variable(7)));
    assert!(map
        .unresolved_types(&mut std::collections::BTreeMap::new())
        .is_err());
}

#[test]
fn preserving_unmapped_slots_does_not_make_a_clause_ground() {
    let clause = Clause::parse("c0(x0, x1)");
    let mut map = VariableMap::new();
    map.set(0, Term::parse("c1"));
    map.keep_unmapped(&clause).unwrap();
    assert_eq!(map.get_mapping(0), Some(&Term::parse("c1")));
    assert_eq!(map.get_mapping(1), Some(&Term::parse("x1")));
    assert!(map.specialize_clause(&clause).is_none());
    assert!(map
        .fill_unresolved(&[(1, Term::parse("x2"))].into())
        .is_err());
    assert!(map
        .fill_unresolved(&[(1, Term::atom(9, Atom::Synthetic(0)))].into())
        .is_err());
    assert_eq!(map.get_mapping(1), Some(&Term::parse("x1")));
    map.fill_unresolved(&[(1, Term::parse("c2"))].into())
        .unwrap();
    assert_eq!(
        map.specialize_clause(&clause),
        Some(Clause::parse("c0(c1, c2)"))
    );
}

#[test]
fn proof_instances_keep_original_alternatives_until_checked() {
    let premise = Clause::parse("c1(x0) != c1(x1) or c2(x0) or c2(x1)");
    let mut values = VariableMap::new();
    values.set(0, Term::parse("c0"));
    assert!(values.specialize_for_replay(&premise).is_none());
    values.set(1, Term::parse("c0"));
    let mut instance = values.specialize_for_replay(&premise).unwrap();
    assert_eq!(instance.len(), 3);
    assert!(instance.literals.iter().any(Literal::is_impossible));
    instance.normalize();
    assert_eq!(instance, Clause::parse("c2(c0)"));
    assert_eq!(Some(instance), values.specialize_clause(&premise));
}

#[test]
fn partial_instantiation_preserves_missing_heads_and_output_slots() {
    let mut map = VariableMap::new();
    map.set(1, Term::parse("g0(x2)"));
    map.set(2, Term::parse("c5"));
    let input = Term::parse("x0(x1(x2), x3)");
    assert_eq!(map.instantiate(&input), Term::parse("x0(g0(x2, c5), x3)"));
    assert!(map.ground_term(&input).is_none());
    assert!(map.ground_term(&Term::parse("x1(c1)")).is_none());
    assert!(map
        .specialize_clause(&Clause::parse("x0(x1(x2), x3)"))
        .is_none());
}
