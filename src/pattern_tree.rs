// Modified for Venticorn.
use qp_trie::{Entry, SubTrie, Trie};

use crate::atom::{Atom, AtomId};
use crate::clause::Clause;
use crate::literal::Literal;
use crate::term::{Term, TypeId};

/// The TermComponent is designed so that a &[TermComponent] represents a preorder
/// traversal of the term, and each subterm is represented by a subslice.
#[derive(Debug, PartialEq, Eq, Clone)]
pub enum TermComponent {
    /// The u8 is the number of args in the term.
    /// The u16 is the number of term components in the term, including this one.
    /// Must be at least 3. Otherwise this would just be an atom.
    Composite(TypeId, u8, u16),

    Atom(TypeId, Atom),
}

impl TermComponent {
    /// The number of TermComponents in the component starting with this one
    pub fn size(&self) -> usize {
        match self {
            TermComponent::Composite(_, _, size) => *size as usize,
            TermComponent::Atom(_, _) => 1,
        }
    }

    pub fn alter_size(&self, delta: i32) -> TermComponent {
        match self {
            TermComponent::Composite(term_type, num_args, size) => {
                TermComponent::Composite(*term_type, *num_args, (*size as i32 + delta) as u16)
            }
            TermComponent::Atom(_, _) => panic!("cannot increase size of atom"),
        }
    }

    fn flatten_next(term: &Term, output: &mut Vec<TermComponent>) {
        if term.args.is_empty() {
            output.push(TermComponent::Atom(term.term_type, term.head));
            return;
        }

        let initial_size = output.len();

        // The zeros are a placeholder. We'll fill in the real info later.
        output.push(TermComponent::Composite(0, 0, 0));
        output.push(TermComponent::Atom(term.head_type, term.head));
        for arg in &term.args {
            TermComponent::flatten_next(arg, output);
        }

        // Now we can fill in the real size
        let real_size = output.len() - initial_size;
        output[initial_size] =
            TermComponent::Composite(term.term_type, term.args.len() as u8, real_size as u16);
    }

    pub fn flatten_term(term: &Term) -> Vec<TermComponent> {
        let mut output = Vec::new();
        TermComponent::flatten_next(term, &mut output);
        output
    }

    fn flatten_pair(term1: &Term, term2: &Term) -> Vec<TermComponent> {
        assert_eq!(term1.term_type, term2.term_type);
        let mut output = Vec::new();
        // The zero is a placeholder. We'll fill in the real info later.
        TermComponent::flatten_next(term1, &mut output);
        TermComponent::flatten_next(term2, &mut output);
        output
    }

    /// Constructs a term, starting at the supplied component index.
    /// Returns the next unused index and the term.
    fn unflatten_next(components: &[TermComponent], i: usize) -> (usize, Term) {
        match components[i] {
            TermComponent::Composite(term_type, num_args, size) => {
                let size = size as usize;
                let (head_type, head) = match components[i + 1] {
                    TermComponent::Atom(head_type, head) => (head_type, head),
                    _ => panic!("Composite term must have an atom as its head"),
                };

                let mut args = Vec::new();
                let mut j = i + 2;
                while j < i + size {
                    let (next_j, arg) = TermComponent::unflatten_next(components, j);
                    j = next_j;
                    args.push(arg);
                }
                if j != i + size {
                    panic!("Composite term has wrong size");
                }
                if args.len() != num_args as usize {
                    panic!("Composite term has wrong number of args");
                }
                (j, Term::new(term_type, head_type, head, args))
            }
            TermComponent::Atom(term_type, atom) => (i + 1, Term::atom(term_type, atom)),
        }
    }

    pub fn unflatten_term(components: &[TermComponent]) -> Term {
        let (size, term) = TermComponent::unflatten_next(components, 0);
        if size != components.len() {
            panic!("Term has wrong size");
        }
        term
    }

    pub fn unflatten_pair(components: &[TermComponent]) -> (Term, Term) {
        let (size1, term1) = TermComponent::unflatten_next(components, 0);
        let (size2, term2) = TermComponent::unflatten_next(components, size1);
        if size2 != components.len() {
            panic!("Pair has wrong size");
        }
        (term1, term2)
    }

    /// Validates the subterm starting at the given position.
    /// Returns the position the next subterm should start at.
    fn validate_one(components: &[TermComponent], position: usize) -> Result<usize, String> {
        if position > components.len() {
            return Err(format!("ran off the end, position {}", position));
        }
        match components[position] {
            TermComponent::Composite(_, num_args, size) => {
                if size < 3 {
                    return Err(format!("composite terms must have size at least 3"));
                }
                if position + 1 >= components.len() {
                    return Err(format!(
                        "composite terms must have a head, but we ran off the end"
                    ));
                }
                if let TermComponent::Composite(..) = components[position + 1] {
                    return Err(format!("composite terms must have an atom as their head"));
                }
                // The position we expect to end up in after parsing
                let final_pos = position + size as usize;
                let mut next_pos = position + 2;
                let mut args_seen = 0;
                while next_pos < final_pos {
                    next_pos = TermComponent::validate_one(components, next_pos)?;
                    args_seen += 1;
                }
                if next_pos != final_pos {
                    return Err(format!(
                        "expected composite term at {} to end by {} but it went until {}",
                        position, final_pos, next_pos
                    ));
                }
                if args_seen != num_args as usize {
                    return Err(format!(
                        "expected composite term at {} to have {} args but it had {}",
                        position, num_args, args_seen
                    ));
                }
                Ok(final_pos)
            }
            TermComponent::Atom(_, _) => return Ok(position + 1),
        }
    }

    pub fn validate_slice(components: &[TermComponent]) {
        match TermComponent::validate_one(components, 0) {
            Ok(final_pos) => {
                if final_pos != components.len() {
                    panic!(
                        "validation fail in {:?}. we have {} components but parsing used {}",
                        components,
                        components.len(),
                        final_pos
                    );
                }
            }
            Err(e) => panic!("validation fail in {:?}. error: {}", components, e),
        }
    }

    /// In components, replace the variable x_i with the corresponding replacement slice.
    /// If there is no replacement, shift it by shift.
    /// Appends the result to output.
    pub fn replace_or_shift(
        components: &[TermComponent],
        replacements: &[&[TermComponent]],
        shift: Option<AtomId>,
    ) -> Vec<TermComponent> {
        let mut output: Vec<TermComponent> = vec![];

        // path contains all the indices of composite parents, in *output*, of the current node
        let mut path: Vec<usize> = vec![];

        for component in components {
            // Pop any elements of the path that are no longer parents
            while path.len() > 0 {
                let j = path[path.len() - 1];
                if j + output[j].size() <= output.len() {
                    path.pop();
                } else {
                    break;
                }
            }

            match component {
                TermComponent::Composite(..) => {
                    path.push(output.len());
                    output.push(component.clone());
                }
                TermComponent::Atom(t, a) => {
                    if let Atom::Variable(i) = a {
                        if *i as usize >= replacements.len() {
                            if let Some(shift) = shift {
                                output.push(TermComponent::Atom(*t, Atom::Variable(*i + shift)));
                                continue;
                            }
                            panic!("no replacement for variable x{}", i);
                        }
                        let mut replacement = replacements[*i as usize];

                        // If the replacement is a composite, and this is the head of a term,
                        // we need to flatten the two terms together.
                        if replacement.len() > 1 && output.len() > 0 {
                            let last_index = output.len() - 1;
                            if let TermComponent::Composite(t, num_args, size) = output[last_index]
                            {
                                match replacement[0] {
                                    TermComponent::Composite(_, replacement_num_args, _) => {
                                        // This composite now has more args, both old and new ones.
                                        let new_num_args = num_args + replacement_num_args;
                                        output[last_index] =
                                            TermComponent::Composite(t, new_num_args, size);

                                        // We don't need the replacement head any more.
                                        replacement = &replacement[1..];
                                    }
                                    _ => panic!("replacement has length > 1 but is not composite"),
                                }
                            }
                        }

                        // Every parent of this node, its size is changing by delta
                        let delta = (replacement.len() - 1) as i32;
                        for j in &path {
                            output[*j] = output[*j].alter_size(delta);
                        }
                        output.extend_from_slice(replacement);
                    } else {
                        output.push(component.clone());
                    }
                }
            }
        }
        output
    }
}

// Used for converting Edges into byte sequences.
// Any byte below MAX_ARGS indicates a composite term with that number of arguments.
const MAX_ARGS: u8 = 100;
const TRUE: u8 = 101;
const GLOBAL_CONSTANT: u8 = 102;
const LOCAL_CONSTANT: u8 = 103;
const MONOMORPH: u8 = 104;
const VARIABLE: u8 = 105;
const SYNTHETIC: u8 = 106;
const TERM: u8 = 107;
const TERM_PAIR: u8 = 108;
const POSITIVE: u8 = 109;
const NEGATIVE: u8 = 110;
const END_CLAUSE: u8 = 111;

/// A discrimination tree compares category edges exactly, then matches the
/// preorder stream of heads and atoms with one substitution environment.
/// A composite stores its arity and head type before the head atom. Prefixes
/// distinguish a single term from an ordered pair of terms of the same type.
#[derive(Debug, PartialEq, Eq)]
enum Edge {
    Head(u8, TypeId),
    Atom(Atom),
    TermCategory(TypeId),
    PairCategory(TypeId),
    Positive(TypeId),
    Negative(TypeId),
    EndClause,
}

impl Edge {
    fn first_byte(&self) -> u8 {
        match self {
            Edge::Head(num_args, _) => *num_args,
            Edge::Atom(a) => match a {
                Atom::True => TRUE,
                Atom::GlobalConstant(_) => GLOBAL_CONSTANT,
                Atom::LocalConstant(_) => LOCAL_CONSTANT,
                Atom::Monomorph(_) => MONOMORPH,
                Atom::Variable(_) => VARIABLE,
                Atom::Synthetic(_) => SYNTHETIC,
            },
            Edge::TermCategory(..) => TERM,
            Edge::PairCategory(..) => TERM_PAIR,
            Edge::Positive(..) => POSITIVE,
            Edge::Negative(..) => NEGATIVE,
            Edge::EndClause => END_CLAUSE,
        }
    }

    fn append_to(&self, v: &mut Vec<u8>) {
        v.push(self.first_byte());
        let id: u16 = match self {
            Edge::Head(_, t) => *t,
            Edge::Atom(a) => match a {
                Atom::True => 0,
                Atom::GlobalConstant(c) => *c,
                Atom::LocalConstant(c) => *c,
                Atom::Monomorph(m) => *m,
                Atom::Variable(i) => *i,
                Atom::Synthetic(s) => *s,
            },
            Edge::TermCategory(t) => *t,
            Edge::PairCategory(t) | Edge::Positive(t) | Edge::Negative(t) => *t,
            Edge::EndClause => 0,
        };
        v.extend_from_slice(&id.to_ne_bytes());
    }

    fn from_bytes(byte1: u8, byte2: u8, byte3: u8) -> Edge {
        let id = u16::from_ne_bytes([byte2, byte3]);
        match byte1 {
            TRUE => Edge::Atom(Atom::True),
            GLOBAL_CONSTANT => Edge::Atom(Atom::GlobalConstant(id)),
            LOCAL_CONSTANT => Edge::Atom(Atom::LocalConstant(id)),
            MONOMORPH => Edge::Atom(Atom::Monomorph(id)),
            VARIABLE => Edge::Atom(Atom::Variable(id)),
            SYNTHETIC => Edge::Atom(Atom::Synthetic(id)),
            TERM => Edge::TermCategory(id),
            TERM_PAIR => Edge::PairCategory(id),
            POSITIVE => Edge::Positive(id),
            NEGATIVE => Edge::Negative(id),
            END_CLAUSE => Edge::EndClause,
            num_args => {
                if num_args > MAX_ARGS {
                    panic!("invalid discriminant byte");
                }
                Edge::Head(num_args, id)
            }
        }
    }

    fn debug_bytes(bytes: &[u8]) -> String {
        let mut i = 0;
        let mut parts: Vec<String> = vec![];
        while i < bytes.len() {
            if i + 3 <= bytes.len() {
                let edge = Edge::from_bytes(bytes[i], bytes[i + 1], bytes[i + 2]);
                parts.push(format!("{:?}", edge));
            } else {
                parts.push(format!("plus extra bytes {:?}", &bytes[i..]));
            }
            i += 3;
        }

        parts.join(", ")
    }
}

// Appends the key for this term, but does not add the top-level type
fn key_from_term_helper(term: &Term, key: &mut Vec<u8>) {
    if term.args.is_empty() {
        Edge::Atom(term.head).append_to(key);
    } else {
        Edge::Head(term.args.len() as u8, term.head_type).append_to(key);
        Edge::Atom(term.head).append_to(key);
        for arg in &term.args {
            key_from_term_helper(arg, key);
        }
    }
}

pub fn term_key_prefix(type_id: TypeId) -> Vec<u8> {
    let mut key = Vec::new();
    Edge::TermCategory(type_id).append_to(&mut key);
    key
}

// Appends the key for this term, prefixing with the top-level type
pub fn key_from_term(term: &Term) -> Vec<u8> {
    let mut key = term_key_prefix(term.term_type);
    key_from_term_helper(term, &mut key);
    key
}

fn pair_key_prefix(type_id: TypeId) -> Vec<u8> {
    let mut key = Vec::new();
    Edge::PairCategory(type_id).append_to(&mut key);
    key
}

fn key_from_pair(term1: &Term, term2: &Term) -> Vec<u8> {
    let mut key = pair_key_prefix(term1.term_type);
    key_from_term_helper(&term1, &mut key);
    key_from_term_helper(&term2, &mut key);
    key
}

// Match polarity and type exactly before any substitutions. Terminate the
// prefix explicitly so a shorter clause cannot match a longer one, and the
// empty clause has its own nonempty key.
fn clause_key_prefix(clause: &Clause) -> Vec<u8> {
    let mut key = Vec::with_capacity(3 * (clause.len() + 1));
    for literal in &clause.literals {
        let ty = literal.left.term_type;
        let tag = if literal.positive {
            Edge::Positive(ty)
        } else {
            Edge::Negative(ty)
        };
        tag.append_to(&mut key);
    }
    Edge::EndClause.append_to(&mut key);
    key
}

fn clause_terms(clause: &Clause) -> impl Iterator<Item = &Term> {
    clause.literals.iter().flat_map(|l| [&l.left, &l.right])
}

// Each recursive match consumes at least one flattened component. Bound the
// stack independently of proof depth, including repeated-variable paths.
const MAX_MATCH_DEPTH: usize = 100;

enum MatchResult {
    Complete,
    Selected,
    Limit,
}

// A recursive call consumes a suffix of the flattened terms and explores
// the corresponding subtrie. A callback that selects a leaf retains its
// substitutions. On a depth cutoff the caller restores the input buffers.
fn find_matches_while<'a, F>(
    subtrie: &SubTrie<Vec<u8>, usize>,
    remaining: usize,
    key: &mut Vec<u8>,
    components: &'a [TermComponent],
    replacements: &mut Vec<&'a [TermComponent]>,
    callback: &mut F,
) -> MatchResult
where
    F: FnMut(usize, &Vec<&[TermComponent]>) -> bool,
{
    if subtrie.is_empty() {
        return MatchResult::Complete;
    }

    if components.is_empty() {
        match subtrie.get(key as &[u8]) {
            Some(value_id) => {
                return if callback(*value_id, replacements) {
                    MatchResult::Complete
                } else {
                    MatchResult::Selected
                };
            }
            None => {
                // The entire term is matched, but we are not yet at the leaf.
                // The key format is supposed to ensure that two different valid
                // keys don't have a prefix relationship.
                // This indicates some sort of problem, like that some atom
                // is being used with an inconsistent number of args.
                let (sample, _) = subtrie.iter().next().unwrap();
                panic!(
                    "\nkey mismatch.\nquerying: {}\nexisting: {}\n",
                    Edge::debug_bytes(key),
                    Edge::debug_bytes(sample)
                );
            }
        }
    }
    if remaining == 0 {
        return MatchResult::Limit;
    }
    let initial_key_len = key.len();

    // Case 1: the first term in the components could match an existing replacement
    let size = components[0].size();
    let first = &components[..size];
    let rest = &components[size..];
    for i in 0..replacements.len() {
        if first == replacements[i] {
            // This term could match x_i as a backreference.
            Edge::Atom(Atom::Variable(i as u16)).append_to(key);
            let new_subtrie = subtrie.subtrie(key as &[u8]);
            match find_matches_while(
                &new_subtrie,
                remaining - 1,
                key,
                rest,
                replacements,
                callback,
            ) {
                MatchResult::Complete => (),
                stop => return stop,
            }
            key.truncate(initial_key_len);
        }
    }

    // Case 2: the first term could match an entirely new variable
    Edge::Atom(Atom::Variable(replacements.len() as u16)).append_to(key);
    let new_subtrie = subtrie.subtrie(key as &[u8]);
    if !new_subtrie.is_empty() {
        replacements.push(first);
        match find_matches_while(
            &new_subtrie,
            remaining - 1,
            key,
            rest,
            replacements,
            callback,
        ) {
            MatchResult::Complete => (),
            stop => return stop,
        }
        replacements.pop();
    }
    key.truncate(initial_key_len);

    // Case 3: we could exactly match just the first component
    let edge = match components[0] {
        TermComponent::Composite(_, num_args, _) => {
            if let TermComponent::Atom(head_type, _) = components[1] {
                Edge::Head(num_args, head_type)
            } else {
                panic!("Composite term must have an atom as its head");
            }
        }
        TermComponent::Atom(_, a) => {
            if a.is_variable() {
                // Variables in the term have to match a replacement, they can't exact-match.
                return MatchResult::Complete;
            }
            Edge::Atom(a)
        }
    };
    edge.append_to(key);
    let new_subtrie = subtrie.subtrie(key as &[u8]);
    match find_matches_while(
        &new_subtrie,
        remaining - 1,
        key,
        &components[1..],
        replacements,
        callback,
    ) {
        MatchResult::Complete => (),
        stop => return stop,
    }
    key.truncate(initial_key_len);
    MatchResult::Complete
}

#[derive(Clone, Debug)]
pub struct PatternTree<T> {
    // Maps to an index into values.
    // The values are stored separately because subtrie lifetimes get weird.
    trie: Trie<Vec<u8>, usize>,

    pub values: Vec<T>,
}

impl<T> PatternTree<T> {
    pub fn new() -> PatternTree<T> {
        PatternTree {
            trie: Trie::new(),
            values: vec![],
        }
    }

    pub fn insert_term(&mut self, term: &Term, value: T) {
        let path = key_from_term(term);
        let value_id = self.values.len();
        self.values.push(value);
        self.trie.insert(path, value_id);
    }

    /// The pair needs to have normalized variable numbering, with term1's variables preceding term2's.
    pub fn insert_pair(&mut self, term1: &Term, term2: &Term, value: T) {
        let key = key_from_pair(term1, term2);
        let value_id = self.values.len();
        self.values.push(value);
        self.trie.insert(key, value_id);
    }

    /// Return false on early stop. A selected match leaves its bindings in
    /// place, while a depth cutoff restores the input buffers.
    pub fn find_matches_while<'a, F>(
        &self,
        key: &mut Vec<u8>,
        components: &'a [TermComponent],
        replacements: &mut Vec<&'a [TermComponent]>,
        callback: &mut F,
    ) -> bool
    where
        F: FnMut(usize, &Vec<&[TermComponent]>) -> bool,
    {
        let subtrie = self.trie.subtrie(key);
        let start = (key.len(), replacements.len());
        match find_matches_while(
            &subtrie,
            MAX_MATCH_DEPTH,
            key,
            components,
            replacements,
            callback,
        ) {
            MatchResult::Complete => true,
            MatchResult::Selected => false,
            MatchResult::Limit => {
                key.truncate(start.0);
                replacements.truncate(start.1);
                false
            }
        }
    }

    /// Finds a single match, if possible.
    /// Returns the value id of the match, and the set of replacements used for the match.
    pub fn find_one_match<'a, 'b>(
        &'a self,
        key: &mut Vec<u8>,
        term: &'b [TermComponent],
    ) -> Option<(&'a T, Vec<&'b [TermComponent]>)> {
        let mut replacements = vec![];
        let mut found_id = None;
        self.find_matches_while(key, term, &mut replacements, &mut |value_id, _| {
            found_id = Some(value_id);
            false
        });
        match found_id {
            Some(value_id) => Some((&self.values[value_id], replacements)),
            None => None,
        }
    }

    /// Index one ordering of a well-typed clause. The caller chooses the
    /// order and direction of the literals before insertion.
    pub fn insert_clause(&mut self, mut clause: Clause, value: T) {
        clause.normalize_var_ids_no_flip();
        let mut key = clause_key_prefix(&clause);
        for term in clause_terms(&clause) {
            key_from_term_helper(term, &mut key);
        }
        let id = self.values.len();
        self.values.push(value);
        self.trie.insert(key, id);
    }

    /// Match one ordered clause using a single substitution shared by all literals.
    pub fn find_clause(&self, clause: &Clause) -> Option<&T> {
        let mut key = clause_key_prefix(clause);
        let mut flat = Vec::new();
        for term in clause_terms(clause) {
            TermComponent::flatten_next(term, &mut flat);
        }
        self.find_one_match(&mut key, &flat).map(|(value, _)| value)
    }

    fn find_pair<'a>(&'a self, left: &Term, right: &Term) -> Option<&'a T> {
        let flat = TermComponent::flatten_pair(left, right);
        let mut key = pair_key_prefix(left.term_type);
        match self.find_one_match(&mut key, &flat) {
            Some((value, _)) => Some(value),
            None => None,
        }
    }
}

impl PatternTree<()> {
    /// Appends to the existing value if possible. Otherwise, create a new vector.
    pub fn insert_or_append<U>(pt: &mut PatternTree<Vec<U>>, term: &Term, value: U) {
        let key = key_from_term(term);
        match pt.trie.entry(key) {
            Entry::Occupied(entry) => {
                let value_id = entry.get();
                pt.values[*value_id].push(value);
            }
            Entry::Vacant(entry) => {
                let value_id = pt.values.len();
                pt.values.push(vec![value]);
                entry.insert(value_id);
            }
        }
    }
}

/// The LiteralSet stores a bunch of literals in a way that makes it quick to check whether
/// the set contains a generalization for a new literal.
#[derive(Clone)]
pub struct LiteralSet {
    // Sign, step ID and direction relative to the original literal.
    tree: PatternTree<(bool, usize, bool)>,
}

impl LiteralSet {
    pub fn new() -> LiteralSet {
        LiteralSet {
            tree: PatternTree::new(),
        }
    }

    /// Store the supplied direction and any reverse direction that could match
    /// after substitution. Inserting the opposite sign replaces the old entry.
    pub fn insert(&mut self, literal: &Literal, id: usize) {
        self.tree
            .insert_pair(&literal.left, &literal.right, (literal.positive, id, false));
        if !literal.strict_kbo() {
            let (right, left) = literal.normalized_reversed();
            self.tree
                .insert_pair(&right, &left, (literal.positive, id, true));
        }
    }

    /// Match sign and source step without retaining the orientation.
    pub fn find_generalization(&self, literal: &Literal) -> Option<(bool, usize)> {
        self.find_with_direction(literal)
            .map(|(sign, id, _)| (sign, id))
    }

    pub fn find_with_direction(&self, literal: &Literal) -> Option<(bool, usize, bool)> {
        let &(sign, id, reversed) = self.tree.find_pair(&literal.left, &literal.right)?;
        Some((sign == literal.positive, id, reversed))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn depth_cutoff_cannot_return_partial_bindings_as_a_match() {
        for (levels, expected) in [(48, true), (49, false)] {
            let mut term = Term::parse("c1");
            for _ in 0..levels {
                term = Term::new(0, 0, Term::parse("c2").head, vec![term]);
            }
            let mut pattern = Term::parse("c0(x0, c1)");
            pattern.args[1] = term;
            let mut query = pattern.clone();
            query.args[0] = Term::parse("c3");
            let mut tree = PatternTree::new();
            tree.insert_term(&pattern, 7);
            let flat = TermComponent::flatten_term(&query);
            let mut key = term_key_prefix(query.term_type);
            let prefix = key.clone();
            let mut bindings = vec![];
            let mut visited = 0;
            let done = tree.find_matches_while(&mut key, &flat, &mut bindings, &mut |_, _| {
                visited += 1;
                true
            });
            assert_eq!(done, expected);
            assert_eq!(visited, usize::from(expected));
            assert_eq!(key, prefix);
            assert!(bindings.is_empty());
            let found = tree.find_one_match(&mut key, &flat);
            assert_eq!(found.is_some(), expected);
            if let Some((value, args)) = found {
                assert_eq!(*value, 7);
                assert_eq!(args.len(), 1);
            }
        }
    }

    #[test]
    fn category_bytes_round_trip_and_separate_terms_from_pairs() {
        for edge in [
            Edge::Head(2, 42),
            Edge::TermCategory(42),
            Edge::PairCategory(42),
        ] {
            let mut bytes = Vec::new();
            edge.append_to(&mut bytes);
            assert_eq!(Edge::from_bytes(bytes[0], bytes[1], bytes[2]), edge);
        }
        assert_ne!(term_key_prefix(42), pair_key_prefix(42));
    }

    #[test]
    fn ordered_clauses_share_substitutions_and_require_matching_categories() {
        fn example(x: &str, y: &str) -> Clause {
            // Preserve the chosen direction. Canonical literal ordering can
            // change when a variable is replaced with a heavier ground term.
            let make = |positive, head: &str, arg: &str, right: &str| Literal {
                positive,
                left: Term::parse(&format!("{head}({arg})")),
                right: Term::parse(right),
            };
            Clause {
                literals: vec![make(true, "c1", x, "c2"), make(false, "c3", y, "c4")],
            }
        }
        let mut tree = PatternTree::new();
        tree.insert_clause(example("x7", "x7"), 17);
        let mut query = example("c5", "c5");
        assert_eq!(tree.find_clause(&query), Some(&17));
        assert_eq!(tree.find_clause(&example("c5", "c6")), None);
        let mut reversed = query.clone();
        let first = &mut reversed.literals[0];
        std::mem::swap(&mut first.left, &mut first.right);
        assert_eq!(tree.find_clause(&reversed), None);
        query.literals[1].positive = true;
        assert_eq!(tree.find_clause(&query), None);
        query.literals[1].positive = false;
        query.literals[1].left.term_type = 2;
        query.literals[1].right.term_type = 2;
        assert_eq!(tree.find_clause(&query), None);
        query.literals.pop();
        assert_eq!(tree.find_clause(&query), None);
    }

    #[test]
    fn empty_clauses_pairs_and_unit_clauses_have_distinct_keys() {
        let mut tree = PatternTree::new();
        let unit = Clause::parse("c1 = c2");
        let l = &unit.literals[0];
        tree.insert_pair(&l.left, &l.right, 1);
        assert_eq!(tree.find_clause(&Clause::impossible()), None);
        tree.insert_clause(Clause::impossible(), 2);
        tree.insert_clause(unit.clone(), 3);
        assert_eq!(tree.find_pair(&l.left, &l.right), Some(&1));
        assert_eq!(tree.find_clause(&Clause::impossible()), Some(&2));
        assert_eq!(tree.find_clause(&unit), Some(&3));
    }

    fn check_term(s: &str) {
        let input_term = Term::parse(s);
        let flat = TermComponent::flatten_term(&input_term);
        TermComponent::validate_slice(&flat);
        let output_term = TermComponent::unflatten_term(&flat);
        assert_eq!(input_term, output_term);
    }

    #[test]
    fn test_flatten_and_unflatten_term() {
        check_term("x0");
        check_term("c0(x0)");
        check_term("c0(x0, x1)");
        check_term("c0(x0, c1(x1))");
    }

    fn check_pair(s1: &str, s2: &str) {
        let input_term1 = Term::parse(s1);
        let input_term2 = Term::parse(s2);
        let flat = TermComponent::flatten_pair(&input_term1, &input_term2);
        let (output_term1, output_term2) = TermComponent::unflatten_pair(&flat);
        assert_eq!(input_term1, output_term1);
        assert_eq!(input_term2, output_term2);
    }

    #[test]
    fn test_flatten_and_unflatten_pair() {
        check_pair("x0", "x1");
        check_pair("c0(x0)", "c1(x1)");
        check_pair("c0(x0, x1)", "c1(x2, x3)");
        check_pair("c0(x0, c1(x1))", "c2(x2, x3)");
    }

    #[test]
    fn test_literal_set() {
        let mut set = LiteralSet::new();
        set.insert(&Literal::parse("c0(x0, c1) = x0"), 7);

        let lit = Literal::parse("c0(x0, c1) = x0");
        assert!(set.find_generalization(&lit).unwrap().0);

        let lit = Literal::parse("c0(c2, c1) = c2");
        assert!(set.find_generalization(&lit).unwrap().0);

        let lit = Literal::parse("c0(x0, x1) = x0");
        assert!(set.find_generalization(&lit).is_none());

        let lit = Literal::parse("c0(x0, c1) != x0");
        assert!(!set.find_generalization(&lit).unwrap().0);

        set.insert(&Literal::parse("x0 = x0"), 8);

        let lit = Literal::parse("x0 = c0");
        assert!(set.find_generalization(&lit).is_none());

        let lit = Literal::parse("c0 = x0");
        assert!(set.find_generalization(&lit).is_none());

        let lit = Literal::parse("c0 = c0");
        assert!(set.find_generalization(&lit).unwrap().0);
    }

    #[test]
    fn matching_records_the_selected_direction() {
        let mut set = LiteralSet::new();
        // Distinct fixed arguments distinguish the two index entries.
        let pattern = Literal::parse("c0(x0, c1) = c0(c1, x0)");
        set.insert(&pattern, 42);
        let mut query = Literal::parse("c0(c4, c1) != c0(c1, c4)");
        let (sign, id, direction) = set.find_with_direction(&query).unwrap();
        assert!(!sign);
        assert_eq!(id, 42);
        query.flip();
        assert_eq!(
            set.find_with_direction(&query),
            Some((false, 42, !direction))
        );
    }
    #[test]
    fn test_literal_set_literal_reversing() {
        let mut set = LiteralSet::new();
        set.insert(&Literal::parse("c0(x0, x0, x1) = c0(x1, x0, x0)"), 7);
        let lit = Literal::parse("c0(c2, c1, c1) = c0(c1, c1, c2)");
        assert!(set.find_generalization(&lit).unwrap().0);
    }
}
