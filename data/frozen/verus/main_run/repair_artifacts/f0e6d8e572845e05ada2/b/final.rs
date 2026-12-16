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
        assert(a as int == *self as int);
        assert(b as int == *other as int);
        assert(!a.view_equal(&b));
        assert(a.ghost_serialize().len() <= b.ghost_serialize().len());
        a.lemma_serialization_is_not_a_prefix_of(&b);
        let x = a.ghost_serialize();
        let y = b.ghost_serialize();
        let tagged_x = self.ghost_serialize();
        let tagged_y = other.ghost_serialize();
        if tagged_x == tagged_y.subrange(0, tagged_x.len() as int) {
            assert(x =~= y.subrange(0, x.len() as int)) by {
                assert forall |i: int| 0 <= i < x.len() implies
                    x[i] == y.subrange(0, x.len() as int)[i] by {
                    assert(tagged_x[i + 1] == x[i]);
                    assert(tagged_y[i + 1] == y[i]);
                }
            }
        }
    }
}

} // verus!
