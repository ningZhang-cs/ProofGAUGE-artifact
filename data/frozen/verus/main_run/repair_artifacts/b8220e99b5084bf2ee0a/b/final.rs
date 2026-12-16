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

// Reverse the integer order before emitting the fixed-width wire representation.
pub open spec fn reverse_wire_value(value: usize) -> u64 {
    (u64::MAX - value as u64) as u64
}

pub fn reverse_wire_value_exec(value: usize) -> (result: u64)
    ensures result == reverse_wire_value(value),
{
    u64::MAX - value as u64
}

impl Marshalable for usize {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    open spec fn is_marshalable(&self) -> bool {
        &&& *self as int <= u64::MAX
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        reverse_wire_value(*self).ghost_serialize()
    }

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        assert((*self as u64) as int == *self as int);
        assert((*other as u64) as int == *other as int);
        let a = reverse_wire_value(*self);
        let b = reverse_wire_value(*other);
        assert(!a.view_equal(&b));
        assert(a.ghost_serialize().len() <= b.ghost_serialize().len());
        a.lemma_serialization_is_not_a_prefix_of(&b);
    }
}

} // verus!
