//! Positional lookup for non-overlapping, single-line source tokens.
use crate::token::Token;
use std::collections::BTreeMap;
use tower_lsp::lsp_types::{Position, Range};

/// The spelling in the source and the semantic entity it resolved to.
#[derive(Debug, Clone, PartialEq)]
pub struct TokenInfo {
    pub text: String,
    pub(crate) entity: crate::named_entity::NamedEntity,
}

impl TokenInfo {
    pub(crate) fn resolved(token: &Token, entity: crate::named_entity::NamedEntity) -> Self {
        Self {
            text: token.text().to_owned(),
            entity,
        }
    }

    /// Borrow structured constant identities. Type declarations use their
    /// unqualified name in the defining module, independent of import aliases.
    pub(crate) fn documentation_key(
        &self,
    ) -> Option<(
        crate::module::ModuleId,
        std::borrow::Cow<'_, crate::names::LocalName>,
    )> {
        use crate::{acorn_type::AcornType, named_entity::NamedEntity, names::LocalName};
        use std::borrow::Cow;
        let name = match &self.entity {
            NamedEntity::Value(value) => value.unapply().constant_name()?,
            NamedEntity::Unresolved(declaration) => declaration.global_name(),
            NamedEntity::Typeclass(class) => {
                return Some((
                    class.module_id,
                    Cow::Owned(LocalName::unqualified(&class.name)),
                ))
            }
            NamedEntity::Type(AcornType::Data(class, _)) => {
                return Some((
                    class.module_id,
                    Cow::Owned(LocalName::unqualified(&class.name)),
                ))
            }
            NamedEntity::UnresolvedType(ty) => {
                return Some((
                    ty.datatype.module_id,
                    Cow::Owned(LocalName::unqualified(&ty.datatype.name)),
                ))
            }
            _ => return None,
        };
        if name.is_internal() {
            return None;
        }
        Some((name.module_id, Cow::Borrowed(&name.local_name)))
    }

    /// The resolved value, if this reference names a value.
    pub fn value(&self) -> Option<&crate::acorn_value::AcornValue> {
        match &self.entity {
            crate::named_entity::NamedEntity::Value(value) => Some(value),
            _ => None,
        }
    }
}

impl std::fmt::Display for TokenInfo {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        use crate::named_entity::NamedEntity;
        match &self.entity {
            NamedEntity::Module(_) => write!(f, "module {}", self.text),
            NamedEntity::Value(crate::acorn_value::AcornValue::Variable(_, ty)) => {
                write!(f, "{}: {ty}", self.text)
            }
            entity => entity.fmt(f),
        }
    }
}

/// Index token payloads by their half-open UTF-16 editor ranges.
#[derive(Debug)]
pub struct TokenMap<T> {
    entries: BTreeMap<Position, (Position, T)>,
}

impl<T> Default for TokenMap<T> {
    fn default() -> Self {
        Self {
            entries: BTreeMap::new(),
        }
    }
}

impl<T> TokenMap<T> {
    /// Reject empty and overlapping spans without changing existing entries.
    #[must_use]
    pub fn insert(&mut self, token: &Token, value: T) -> bool {
        let Range { start, end } = token.range();
        if start >= end
            || self
                .entries
                .range(..end)
                .next_back()
                .is_some_and(|(_, (previous_end, _))| *previous_end > start)
        {
            return false;
        }
        self.entries.insert(start, (end, value));
        true
    }

    pub(crate) fn record(&mut self, token: &Token, info: T) {
        let inserted = self.insert(token, info);
        #[cfg(test)]
        assert!(
            inserted,
            "duplicate reference {} at {:?}",
            token.text(),
            token.range()
        );
        #[cfg(not(test))]
        let _ = inserted;
    }

    // Only publish the references from a statement after admission succeeds.
    pub(crate) fn commit(&mut self, pending: Self) {
        self.entries.extend(pending.entries);
    }

    /// Return the covering range and payload, excluding the position after the token.
    pub fn get(&self, position: Position) -> Option<(Range, &T)> {
        let (&start, (end, value)) = self.entries.range(..=position).next_back()?;
        (position < *end).then_some((Range { start, end: *end }, value))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::token::TokenType;

    #[test]
    #[should_panic(expected = "duplicate reference Flag")]
    fn evaluation_cannot_publish_a_reference_twice() {
        let token = TokenType::Identifier.new_token("Flag");
        let info = TokenInfo::resolved(
            &token,
            crate::named_entity::NamedEntity::Type(crate::acorn_type::AcornType::Bool),
        );
        let mut map = TokenMap::default();
        map.record(&token, info.clone());
        map.record(&token, info);
    }

    #[test]
    fn typed_entries_preserve_the_original_spelling() {
        let token = TokenType::Identifier.new_token("Flag");
        let info = TokenInfo::resolved(
            &token,
            crate::named_entity::NamedEntity::Type(crate::acorn_type::AcornType::Bool),
        );
        let mut map = TokenMap::default();
        assert!(map.insert(&token, info.clone()));
        let (range, saved) = map.get(Position::new(0, 1)).unwrap();
        assert_eq!(range, token.range());
        assert_eq!(saved, &info);
        assert_eq!(saved.text, "Flag");
        assert_eq!(saved.to_string(), "type Bool");
        assert_eq!(saved.value(), None);
    }

    #[test]
    fn equal_columns_on_different_lines_are_independent() {
        let mut map = TokenMap::default();
        for line in [7, 2, 0] {
            let token = Token::test_identifier(line, "let word = true", "word");
            assert!(map.insert(&token, line));
        }
        for line in [0, 2, 7] {
            assert_eq!(map.get(Position::new(line, 7)).unwrap().1, &line);
            assert!(map.get(Position::new(line, 8)).is_none());
        }
        assert!(map.get(Position::new(1, 4)).is_none());
    }

    #[test]
    fn lookup_obeys_editor_boundaries() {
        let mut map = TokenMap::default();
        let mut token = TokenType::Identifier.new_token("𝔸.x z");
        token.line_number = 3;
        token.len = 4;
        assert!(map.insert(&token, "first"));
        assert!(!map.insert(&token, "duplicate"));
        token.len = 1;
        token.start = 4;
        assert!(map.insert(&token, "dot"));
        token.start = 7;
        assert!(map.insert(&token, "last"));
        token.start = 5;
        token.len = 3;
        assert!(!map.insert(&token, "overlap"));
        token.len = 0;
        assert!(!map.insert(&token, "empty"));
        let lookup = |line, col| map.get(Position::new(line, col)).map(|(_, v)| *v);
        assert_eq!(lookup(2, 0), None);
        assert_eq!(lookup(3, 0), Some("first"));
        assert_eq!(lookup(3, 1), Some("first"));
        assert_eq!(lookup(3, 2), Some("dot"));
        assert_eq!(lookup(3, 3), None);
        assert_eq!(lookup(3, 4), None);
        assert_eq!(lookup(3, 5), Some("last"));
        assert_eq!(lookup(3, 6), None);
        assert_eq!(lookup(4, 0), None);
    }
}
