use vstd::bytes::*;
use vstd::assert_seqs_equal;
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
    proof fn lemma_view_equal_symmetric(&self, other: &Self)
        ensures
            self.view_equal(other) == other.view_equal(self),
    {
        unimplemented!()
    }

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

    #[verifier::external_body]
    proof fn lemma_same_views_serialize_the_same(&self, other: &Self)
        requires
            self.view_equal(other),
        ensures
            self.is_marshalable() == other.is_marshalable(),
            self.ghost_serialize() == other.ghost_serialize(),
    {
        unimplemented!()
    }
}

impl Marshalable for u64 {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    #[verifier::external_body]
    proof fn lemma_view_equal_symmetric(&self, other: &Self) {
        unimplemented!()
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

    #[verifier::external_body]
    proof fn lemma_same_views_serialize_the_same(self: &Self, other: &Self) {
        unimplemented!()
    }
}

impl Marshalable for usize {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    #[verifier::external_body]
    proof fn lemma_view_equal_symmetric(&self, other: &Self) {
        unimplemented!()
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

    #[verifier::external_body]
    proof fn lemma_same_views_serialize_the_same(self: &Self, other: &Self) {
        unimplemented!()
    }
}


proof fn tuple_payload_not_prefix<T: Marshalable, U: Marshalable>(x: &T, y: &U, z: &T, w: &U)
    requires
        !x.view_equal(z) || !y.view_equal(w),
        (x.ghost_serialize() + y.ghost_serialize()).len() <= (z.ghost_serialize() + w.ghost_serialize()).len(),
    ensures
        x.ghost_serialize() + y.ghost_serialize() != (z.ghost_serialize() + w.ghost_serialize()).subrange(0, (x.ghost_serialize() + y.ghost_serialize()).len() as int),
{
        let a = x.ghost_serialize();
        let b = y.ghost_serialize();
        let c = z.ghost_serialize();
        let d = w.ghost_serialize();
        if !x.view_equal(z) {
            if a.len() <= c.len() {
                x.lemma_serialization_is_not_a_prefix_of(z);
                if a + b == (c + d).subrange(0, (a + b).len() as int) {
                    assert(a == c.subrange(0, a.len() as int)) by {
                        assert_seqs_equal!(a, c.subrange(0, a.len() as int), i => {
                            assert((a + b)[i] == (c + d)[i]);
                        });
                    }
                }
            } else {
                x.lemma_view_equal_symmetric(z);
                z.lemma_serialization_is_not_a_prefix_of(x);
                if a + b == (c + d).subrange(0, (a + b).len() as int) {
                    assert(c == a.subrange(0, c.len() as int)) by {
                        assert_seqs_equal!(c, a.subrange(0, c.len() as int), i => {
                            assert((a + b)[i] == (c + d)[i]);
                        });
                    }
                }
            }
        } else {
            x.lemma_same_views_serialize_the_same(z);
            assert(!y.view_equal(w));
            assert(b.len() <= d.len());
            y.lemma_serialization_is_not_a_prefix_of(w);
            if a + b == (c + d).subrange(0, (a + b).len() as int) {
                assert(b == d.subrange(0, b.len() as int)) by {
                    assert_seqs_equal!(b, d.subrange(0, b.len() as int), i => {
                        assert((a + b)[a.len() as int + i] == (c + d)[a.len() as int + i]);
                    });
                }
            }
        }
}

impl<T: Marshalable, U: Marshalable> Marshalable for (T, U) {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self.0.view_equal(&other.0) && self.1.view_equal(&other.1)
    }

    #[verifier::external_body]
    proof fn lemma_view_equal_symmetric(&self, other: &Self) {
        unimplemented!()
    }

    open spec fn is_marshalable(&self) -> bool {
        &&& self.0.is_marshalable()
        &&& self.1.is_marshalable()
        &&& self.0.ghost_serialize().len() + self.1.ghost_serialize().len() + (if self.0.ghost_serialize().len() == 0 { 1nat } else { 0nat }) <= usize::MAX
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        (if self.0.ghost_serialize().len() == 0 { seq![0u8] } else { Seq::<u8>::empty() }) + (self.0.ghost_serialize() + self.1.ghost_serialize())
    }

    #[verifier::external_body]
    proof fn lemma_same_views_serialize_the_same(self: &Self, other: &Self) {
        unimplemented!()
    }

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        let a = self.0.ghost_serialize();
        let c = other.0.ghost_serialize();
        if self.0.view_equal(&other.0) {
            self.0.lemma_same_views_serialize_the_same(&other.0);
        } else if a.len() == 0 {
            self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
            assert(a == c.subrange(0, 0)) by { assert_seqs_equal!(a, c.subrange(0, 0)); }
        } else if c.len() == 0 {
            self.0.lemma_view_equal_symmetric(&other.0);
            other.0.lemma_serialization_is_not_a_prefix_of(&self.0);
            assert(c == a.subrange(0, 0)) by { assert_seqs_equal!(c, a.subrange(0, 0)); }
        }
        assert((a.len() == 0) == (c.len() == 0));
        let p = a + self.1.ghost_serialize();
        let q = c + other.1.ghost_serialize();
        let tag = if a.len() == 0 { seq![0u8] } else { Seq::<u8>::empty() };
        assert(p.len() <= q.len());
        tuple_payload_not_prefix(&self.0, &self.1, &other.0, &other.1);
        if tag + p == (tag + q).subrange(0, (tag + p).len() as int) {
            assert_seqs_equal!(p, q.subrange(0, p.len() as int), i => {
                assert((tag + p)[i + tag.len() as int] == (tag + q)[i + tag.len() as int]);
            });
        }
    }
}

} // verus!
