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
            self.ghost_serialize().len() <= other.ghost_serialize().len(),
        ensures
            self.ghost_serialize() != other.ghost_serialize().subrange(
                0,
                self.ghost_serialize().len() as int,
            ),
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

// Option values now carry a two-byte header: a format marker followed by a tag.
pub fn option_header(is_some: bool) -> (header: Vec<u8>)
    ensures
        header@ == if is_some { seq![0u8, 1u8] } else { seq![0u8, 0u8] },
{
    let mut header = Vec::new();
    header.push(0);
    header.push(if is_some { 1 } else { 0 });
    header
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
            Some(x) => x.is_marshalable() && 2 + x.ghost_serialize().len() <= usize::MAX,
        }
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        match self {
            None => seq![0u8, 0u8],
            Some(x) => seq![0u8, 1u8] + x.ghost_serialize(),
        }
    }

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        match (self, other) {
            (None, None) => {},
            (None, Some(y)) => {
                assert(self.ghost_serialize()[1] == 0);
                assert(other.ghost_serialize()[1] == 1);
            },
            (Some(x), None) => {
                assert(self.ghost_serialize()[1] == 1);
                assert(other.ghost_serialize()[1] == 0);
            },
            (Some(x), Some(y)) => {
                let a = x.ghost_serialize();
                let b = y.ghost_serialize();
                assert(a.len() <= b.len());
                x.lemma_serialization_is_not_a_prefix_of(y);
                if self.ghost_serialize() == other.ghost_serialize().subrange(0, self.ghost_serialize().len() as int) {
                    assert forall |i: int| 0 <= i < a.len() implies a[i] == b.subrange(0, a.len() as int)[i] by {
                        assert(self.ghost_serialize()[i + 2] == a[i]);
                        assert(other.ghost_serialize()[i + 2] == b[i]);
                        assert(other.ghost_serialize().subrange(0, self.ghost_serialize().len() as int)[i + 2] == b[i]);
                    }
                    assert(a =~= b.subrange(0, a.len() as int));
                }
            },
        }
    }
}

} // verus!
