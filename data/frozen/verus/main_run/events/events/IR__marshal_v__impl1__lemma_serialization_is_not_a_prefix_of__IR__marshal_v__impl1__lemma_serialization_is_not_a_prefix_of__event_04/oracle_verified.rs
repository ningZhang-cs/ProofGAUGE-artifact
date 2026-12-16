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
        seq![0u8] + (*self as u64).ghost_serialize()
    }

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        let a = *self as u64;
        let b = *other as u64;
        let x = a.ghost_serialize();
        let y = b.ghost_serialize();
        assert(a != b);
        assert(x.len() <= y.len());
        a.lemma_serialization_is_not_a_prefix_of(&b);
        if self.ghost_serialize() == other.ghost_serialize().subrange(0, self.ghost_serialize().len() as int) {
            assert forall |i: int| 0 <= i < x.len() implies x[i] == y[i] by {
                assert(self.ghost_serialize()[i + 1] == x[i]);
                assert(other.ghost_serialize()[i + 1] == y[i]);
                assert(other.ghost_serialize().subrange(0, self.ghost_serialize().len() as int)[i + 1] == y[i]);
            }
            assert(x =~= y.subrange(0, x.len() as int));
        }
    }
}

} // verus!
