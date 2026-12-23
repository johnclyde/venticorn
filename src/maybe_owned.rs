// Modified for Venticorn.
/// Read-only access to either a shared value or a value owned for this run.
/// Neither variant requires a Clone implementation on the underlying type.
pub enum MaybeOwned<'a, T: ?Sized> {
    Borrowed(&'a T),
    Owned(Box<T>),
}

impl<'a, T: ?Sized> AsRef<T> for MaybeOwned<'a, T> {
    fn as_ref(&self) -> &T {
        match self {
            MaybeOwned::Borrowed(t) => t,
            MaybeOwned::Owned(b) => b,
        }
    }
}

impl<T: ?Sized> std::ops::Deref for MaybeOwned<'_, T> {
    type Target = T;
    fn deref(&self) -> &T {
        self.as_ref()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn borrowed_and_boxed_slices_preserve_their_storage() {
        let data = [2, 3, 5];
        let borrowed: MaybeOwned<'_, [u8]> = MaybeOwned::Borrowed(&data);
        assert!(std::ptr::eq(borrowed.as_ref(), &data[..]));
        let owned: MaybeOwned<'_, [u8]> = MaybeOwned::Owned(Box::new(data));
        assert_eq!(owned.as_ref(), borrowed.as_ref());
        assert_eq!(owned.len(), borrowed.len());
        assert_eq!(owned[1], 3);
    }
}
