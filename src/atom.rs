// Modified for Venticorn.
use std::cmp::Ordering;
use std::fmt;

pub type AtomId = u16;

pub const INVALID_ATOM_ID: AtomId = 0xffff;

// An atomic value does not have any internal structure.
// The Atom is a lower-level representation.
// It is used in the prover, but not in the AcornValue / Environment.
#[derive(
    Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize,
)]
pub enum Atom {
    True,

    // Constant values that are accessible anywhere in the code.
    // This includes concepts like addition, zero, and the axioms.
    GlobalConstant(AtomId),

    // Constant values that are only accessible inside a particular block.
    LocalConstant(AtomId),

    // Monomorphizations of polymorphic functions.
    // A monomorphization is when every parametric type has been replaced with a concrete type.
    Monomorph(AtomId),

    // A Variable can be a reference to a variable on the stack, or its meaning can be implicit,
    // depending on the context.
    // We drop the variable name. Instead we track an id.
    // This does mean that you must be careful when moving values between different environments.
    Variable(AtomId),

    // A skolem function or skolem constant is created by the normalizer to eliminate existential
    // clauses. It can't be referred to directly in code.
    Skolem(AtomId),
}

impl fmt::Display for Atom {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Atom::True => write!(f, "true"),
            Atom::GlobalConstant(i) => write!(f, "g{}", i),
            Atom::LocalConstant(i) => write!(f, "c{}", i),
            Atom::Monomorph(i) => write!(f, "m{}", i),
            Atom::Variable(i) => write!(f, "x{}", i),
            Atom::Skolem(i) => write!(f, "s{}", i),
        }
    }
}

impl Atom {
    pub fn new(s: &str) -> Atom {
        Atom::parse(s).unwrap_or_else(|| panic!("failed to parse atom: {s:?}"))
    }

    pub fn parse(s: &str) -> Option<Atom> {
        let text = s.trim();
        if text == "true" {
            return Some(Atom::True);
        }
        let mut chars = text.chars();
        let kind = chars.next()?;
        let digits = chars.as_str();
        if !digits.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let id = digits.parse().ok()?;
        match kind {
            'g' => Some(Atom::GlobalConstant(id)),
            'c' => Some(Atom::LocalConstant(id)),
            'x' => Some(Atom::Variable(id)),
            's' => Some(Atom::Skolem(id)),
            'm' => Some(Atom::Monomorph(id)),
            _ => None,
        }
    }

    pub fn is_local_constant(&self) -> bool {
        match self {
            Atom::LocalConstant(_) => true,
            _ => false,
        }
    }

    pub fn is_variable(&self) -> bool {
        match self {
            Atom::Variable(_) => true,
            _ => false,
        }
    }

    pub fn shift_variables(self, shift: u16) -> Atom {
        match self {
            Atom::Variable(i) => Atom::Variable(i + shift),
            _ => self,
        }
    }

    // Orders two atoms, but considers all references the same, so that the ordering
    // is stable under variable renaming.
    pub fn stable_partial_order(&self, other: &Atom) -> Ordering {
        match (self, other) {
            (Atom::Variable(_), Atom::Variable(_)) => Ordering::Equal,
            (x, y) => x.cmp(y),
        }
    }

    // Replaces x_i with x_{var_map[i]}.
    pub fn remap_variables(&self, var_map: &Vec<AtomId>) -> Atom {
        match self {
            Atom::Variable(i) => Atom::Variable(var_map[*i as usize]),
            a => *a,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_atom_ordering() {
        assert!(Atom::True < Atom::GlobalConstant(0));
        assert!(Atom::GlobalConstant(0) < Atom::GlobalConstant(1));
    }

    #[test]
    fn test_atom_stable_partial_ordering() {
        assert_eq!(
            Atom::GlobalConstant(0).stable_partial_order(&Atom::GlobalConstant(1)),
            Ordering::Less
        );
        assert_eq!(
            Atom::Variable(0).stable_partial_order(&Atom::Variable(1)),
            Ordering::Equal
        );
    }
}

/// Reserve a variable prefix for selected symbols. Build the mapping once per
/// group of clauses so all occurrences share an identity across literal boundaries.
pub struct VariablePrefix {
    slots: std::collections::HashMap<Atom, AtomId>,
    width: AtomId,
}

impl VariablePrefix {
    pub fn new(symbols: &[Atom]) -> Result<Self, &'static str> {
        let width = AtomId::try_from(symbols.len()).map_err(|_| "too many variable slots")?;
        let mut slots = std::collections::HashMap::with_capacity(symbols.len());
        for (slot, &symbol) in (0..width).zip(symbols) {
            if matches!(symbol, Atom::Variable(_) | Atom::True)
                || slots.insert(symbol, slot).is_some()
            {
                return Err("expected distinct constant symbols");
            }
        }
        Ok(Self { slots, width })
    }

    pub fn convert(&self, atom: Atom) -> Result<Atom, &'static str> {
        match atom {
            Atom::Variable(id) => id
                .checked_add(self.width)
                .map(Atom::Variable)
                .ok_or("variable shift overflow"),
            other => Ok(self
                .slots
                .get(&other)
                .copied()
                .map(Atom::Variable)
                .unwrap_or(other)),
        }
    }
}

#[test]
fn variable_prefix_rejects_collisions_and_overflow() {
    let selected = Atom::Skolem(4);
    let prefix = VariablePrefix::new(&[selected, Atom::Skolem(2)]).unwrap();
    assert_eq!(prefix.convert(selected), Ok(Atom::Variable(0)));
    assert_eq!(prefix.convert(Atom::Variable(0)), Ok(Atom::Variable(2)));
    assert_eq!(
        prefix.convert(Atom::GlobalConstant(4)),
        Ok(Atom::GlobalConstant(4))
    );
    assert!(prefix.convert(Atom::Variable(AtomId::MAX)).is_err());
    for invalid in [selected, Atom::Variable(0), Atom::True] {
        assert!(VariablePrefix::new(&[selected, invalid]).is_err());
    }
}

#[test]
fn parse_displayed_atoms_without_panicking_on_bad_indices() {
    for atom in [
        Atom::True,
        Atom::GlobalConstant(1),
        Atom::LocalConstant(2),
        Atom::Variable(3),
        Atom::Monomorph(4),
        Atom::Skolem(AtomId::MAX),
    ] {
        assert_eq!(Atom::parse(&atom.to_string()), Some(atom));
    }
    for text in ["", "c", "x-1", "s+2", "gno", "m65536", "q3", "true1"] {
        assert_eq!(Atom::parse(text), None, "{text}");
    }
}
