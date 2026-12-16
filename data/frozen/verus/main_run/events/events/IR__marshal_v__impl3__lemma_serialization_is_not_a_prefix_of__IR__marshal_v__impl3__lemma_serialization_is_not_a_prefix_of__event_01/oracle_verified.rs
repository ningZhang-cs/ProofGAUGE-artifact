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

proof fn option_direction<T: Marshalable>(self_: &Option<T>, other: &Option<T>)
    requires !self_.view_equal(other), !other.view_equal(self_), self_.ghost_serialize().len() <= other.ghost_serialize().len(),
    ensures self_.ghost_serialize() != other.ghost_serialize().subrange(0, self_.ghost_serialize().len() as int),
{
        let a = self_.ghost_serialize();
        let b = other.ghost_serialize();
        let n = a.len() as int;
        assert(a != b.subrange(0, n)) by {
            if a == b.subrange(0, n) {
                match (self_, other) {
                    (None, None) => {},
                    (None, Some(y)) => { assert(a[0] == 0 && b[0] == 1); },
                    (Some(x), None) => { assert(a[0] == 1 && b[0] == 0); },
                    (Some(x), Some(y)) => {
                        let xs = x.ghost_serialize();
                        let ys = y.ghost_serialize();
                        assert(xs.len() <= ys.len());
                        x.lemma_serialization_is_not_a_prefix_of(y);
                        assert forall|i: int| 0 <= i < xs.len() implies xs[i] == ys.subrange(0, xs.len() as int)[i] by {
                            assert(a[i + 1] == xs[i]);
                            assert(b[i + 1] == ys[i]);
                        }
                        assert(xs =~= ys.subrange(0, xs.len() as int));
                    },
                }
            }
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
        if self.ghost_serialize().len() <= other.ghost_serialize().len() {
            option_direction(self, other);
        }
        if other.ghost_serialize().len() <= self.ghost_serialize().len() {
            option_direction(other, self);
        }
    }
}

} // verus!
