use vstd::bytes::*;
use vstd::prelude::*;
fn main() {}
verus! {

pub trait Marshalable: Sized {
    spec fn is_marshalable(&self) -> bool;

    #[verifier::external_body]
    spec fn ghost_serialize(&self) -> Seq<u8>
        recommends
            self.is_marshalable(),
    {
        unimplemented!()
    }

    spec fn view_equal(&self, other: &Self) -> bool;

    #[verifier::external_body]
    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self)
        requires
            !self.view_equal(other),
            !other.view_equal(self),
        ensures
            self.ghost_serialize().len() <= other.ghost_serialize().len() ==> self.ghost_serialize() != other.ghost_serialize().subrange(
                0,
                self.ghost_serialize().len() as int,
            ),
            other.ghost_serialize().len() <= self.ghost_serialize().len() ==> other.ghost_serialize() != self.ghost_serialize().subrange(0, other.ghost_serialize().len() as int),
    {
        unimplemented!()
    }
}

impl Marshalable for u64 {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    open spec fn is_marshalable(&self) -> bool {
        true
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        spec_u64_to_le_bytes(*self)
    }

    #[verifier::external_body]
    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        unimplemented!()
    }
}

impl Marshalable for usize {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    open spec fn is_marshalable(&self) -> bool {
        &&& *self as int <= u64::MAX
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        (*self as u64).ghost_serialize()
    }

    #[verifier::external_body]
    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        unimplemented!()
    }
}

impl<T: Marshalable, U: Marshalable> Marshalable for (T, U) {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self.0.view_equal(&other.0) && self.1.view_equal(&other.1)
    }

    open spec fn is_marshalable(&self) -> bool {
        &&& self.0.is_marshalable()
        &&& self.1.is_marshalable()
        &&& self.0.ghost_serialize().len() + self.1.ghost_serialize().len() <= usize::MAX
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        self.0.ghost_serialize() + self.1.ghost_serialize()
    }

    #[verifier::external_body]
    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        unimplemented!()
    }
}

impl<T: Marshalable> Marshalable for Option<T> {
    open spec fn view_equal(&self, other: &Self) -> bool {
        match (self, other) {
            (None, None) => true,
            (Some(s), Some(o)) => s.view_equal(o),
            _ => false,
        }
    }

    open spec fn is_marshalable(&self) -> bool {
        match self {
            None => true,
            Some(x) => x.is_marshalable() && 1 + x.ghost_serialize().len() <= usize::MAX,
        }
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        match self {
            None => seq![0],
            Some(x) => seq![1] + x.ghost_serialize(),
        }
    }

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        match (self, other) {
            (Some(s), Some(o)) => {
                s.lemma_serialization_is_not_a_prefix_of(o);
                let a = s.ghost_serialize();
                let b = o.ghost_serialize();
                let whole = self.ghost_serialize();
                let prefix = other.ghost_serialize().subrange(0, whole.len() as int);
                if whole.len() <= other.ghost_serialize().len() && whole == prefix {
                    assert forall|i: int| 0 <= i < a.len() implies a[i] == b.subrange(0, a.len() as int)[i] by {
                        assert(whole[i + 1] == a[i]);
                        assert(prefix[i + 1] == b[i]);
                    }
                    assert(a =~= b.subrange(0, a.len() as int));
                }
                let reverse_whole = other.ghost_serialize();
                let reverse_prefix = self.ghost_serialize().subrange(0, reverse_whole.len() as int);
                if reverse_whole.len() <= self.ghost_serialize().len() && reverse_whole == reverse_prefix {
                    assert forall|i: int| 0 <= i < b.len() implies b[i] == a.subrange(0, b.len() as int)[i] by {
                        assert(reverse_whole[i + 1] == b[i]);
                        assert(reverse_prefix[i + 1] == a[i]);
                    }
                    assert(b =~= a.subrange(0, b.len() as int));
                }
            },
            (None, Some(_)) | (Some(_), None) => {
                let whole = self.ghost_serialize();
                let prefix = other.ghost_serialize().subrange(0, whole.len() as int);
                if whole.len() <= other.ghost_serialize().len() {
                    assert(whole[0] != prefix[0]);
                }
                let reverse_whole = other.ghost_serialize();
                let reverse_prefix = self.ghost_serialize().subrange(0, reverse_whole.len() as int);
                if reverse_whole.len() <= self.ghost_serialize().len() {
                    assert(reverse_whole[0] != reverse_prefix[0]);
                }
            },
            (None, None) => {},
        }
    }
}

} // verus!
