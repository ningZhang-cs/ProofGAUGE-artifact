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


pub open spec fn tuple_tag_spec() -> u8 { 165u8 }
pub fn tuple_tag() -> (tag: u8)
    ensures tag == tuple_tag_spec(),
{ 165u8 }

// Emit the tuple discriminator followed by the first payload byte.
pub fn tuple_header(first: u8) -> (header: Vec<u8>)
    ensures header@ == seq![tuple_tag_spec(), first],
{
    let mut header = Vec::new();
    header.push(tuple_tag());
    header.push(first);
    header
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
        &&& self.0.ghost_serialize().len() + self.1.ghost_serialize().len() + 1 <= usize::MAX
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        seq![tuple_tag_spec()] + (self.0.ghost_serialize() + self.1.ghost_serialize())
    }

    #[verifier::external_body]
    proof fn lemma_same_views_serialize_the_same(self: &Self, other: &Self) {
        unimplemented!()
    }

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        let a = self.0.ghost_serialize();
        let b = self.1.ghost_serialize();
        let c = other.0.ghost_serialize();
        let d = other.1.ghost_serialize();
        let whole = a + b;
        let other_whole = c + d;
        if !self.0.view_equal(&other.0) {
            if a.len() <= c.len() {
                self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
                if whole == other_whole.subrange(0, whole.len() as int) {
                    assert forall|i: int| 0 <= i < a.len() implies a[i] == c.subrange(0, a.len() as int)[i] by {
                        assert(a[i] == whole[i]);
                        assert(whole[i] == other_whole[i]);
                        assert(other_whole[i] == c[i]);
                    }
                    assert(a =~= c.subrange(0, a.len() as int));
                }
            } else {
                self.0.lemma_view_equal_symmetric(&other.0);
                other.0.lemma_serialization_is_not_a_prefix_of(&self.0);
                if whole == other_whole.subrange(0, whole.len() as int) {
                    assert forall|i: int| 0 <= i < c.len() implies c[i] == a.subrange(0, c.len() as int)[i] by {
                        assert(c[i] == other_whole[i]);
                        assert(other_whole[i] == whole[i]);
                        assert(whole[i] == a[i]);
                    }
                    assert(c =~= a.subrange(0, c.len() as int));
                }
            }
        } else {
            self.0.lemma_same_views_serialize_the_same(&other.0);
            self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
            if whole == other_whole.subrange(0, whole.len() as int) {
                assert forall|i: int| 0 <= i < b.len() implies b[i] == d.subrange(0, b.len() as int)[i] by {
                    assert(b[i] == whole[(a.len() + i) as int]);
                    assert(whole[(a.len() + i) as int] == other_whole[(a.len() + i) as int]);
                    assert(other_whole[(a.len() + i) as int] == d[i]);
                }
                assert(b =~= d.subrange(0, b.len() as int));
            }
        }
        assert(whole != other_whole.subrange(0, whole.len() as int));
        let tagged = seq![tuple_tag_spec()] + whole;
        let other_tagged = seq![tuple_tag_spec()] + other_whole;
        if tagged == other_tagged.subrange(0, tagged.len() as int) {
            assert forall|i: int| 0 <= i < whole.len() implies
                whole[i] == other_whole.subrange(0, whole.len() as int)[i] by {
                assert(whole[i] == tagged[i + 1]);
                assert(tagged[i + 1] == other_tagged[i + 1]);
                assert(other_tagged[i + 1] == other_whole[i]);
            }
            assert(whole =~= other_whole.subrange(0, whole.len() as int));
        }
    }
}

} // verus!
