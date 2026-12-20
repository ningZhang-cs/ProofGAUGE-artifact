use vstd::prelude::*;

fn main() {}

verus!{


// File: src/properties.rs
/// Specification for parser and serializer [`Combinator`]s. All Vest combinators must implement this
/// trait.
pub trait SpecCombinator {
    /// The view of [`Combinator::Result`].
    type Type;

    /// The specification of [`Combinator::serialize`].
    spec fn spec_serialize(&self, v: Self::Type) -> Seq<u8>;

}

/// Theorems and lemmas that must be proven for a combinator to be considered correct and secure.
pub trait SecureSpecCombinator : SpecCombinator {}

// File: src/regular/repetition.rs
/// Combinator that repeats [C] combinator [self.1] times.
pub struct RepeatN<C>(pub C, pub usize);

impl<C: View> View for RepeatN<C> {
    type V = RepeatN<<C as View>::V>;

    open spec fn view(&self) -> Self::V {
        RepeatN(self.0@, self.1)
    }

}


impl<C: SecureSpecCombinator> SpecCombinator for RepeatN<C> {
    type Type = Seq<C::Type>;

    open spec fn spec_serialize(&self, vs: Self::Type) -> Seq<u8> {
        vs.fold_left(Seq::empty(), |acc: Seq<u8>, v| acc + self.0.spec_serialize(v))
    }

}

/// A combinator to repeatedly parse/serialize the inner combinator C
/// until the end of the buffer.
///
/// If the inner combinator fails before the end of the buffer, Repeat fails
pub struct Repeat<C>(pub C);

impl<C: View> View for Repeat<C> {
    type V = Repeat<<C as View>::V>;

    open spec fn view(&self) -> Self::V {
        Repeat(self.0@)
    }

}

impl<C: SecureSpecCombinator> SpecCombinator for Repeat<C> {
    type Type = Seq<C::Type>;

    open spec fn spec_serialize(&self, vs: Self::Type) -> Seq<u8> {
        RepeatN(self.0, vs.len() as usize).spec_serialize(vs)
    }

}


impl<C: SecureSpecCombinator> Repeat<C> {

    proof fn lemma_fold_prefix(&self, vs: Seq<C::Type>, prefix: Seq<u8>)
        ensures
            vs.fold_left(prefix, |acc: Seq<u8>, v| acc + self.0.spec_serialize(v))
              == prefix + vs.fold_left(Seq::empty(), |acc: Seq<u8>, v| acc + self.0.spec_serialize(v))
        decreases vs.len()
    {
        if vs.len() > 0 {
            self.lemma_fold_prefix(vs.drop_last(), prefix);
            assert((prefix + vs.drop_last().fold_left(Seq::empty(), |acc: Seq<u8>, v| acc + self.0.spec_serialize(v))) + self.0.spec_serialize(vs.last())
                == prefix + (vs.drop_last().fold_left(Seq::empty(), |acc: Seq<u8>, v| acc + self.0.spec_serialize(v)) + self.0.spec_serialize(vs.last())));
        }
    }

    #[verusfmt::skip]
    proof fn lemma_serialize_add(&self, v: C::Type, vs: Seq<C::Type>)
        ensures
            self.spec_serialize(seq![v] + vs) == self.0.spec_serialize(v) + self.spec_serialize(vs),
            self.spec_serialize(vs + seq![v]) == self.spec_serialize(vs) + self.0.spec_serialize(v),
            self.spec_serialize(seq![v] + vs).len() == self.0.spec_serialize(v).len() + self.spec_serialize(vs).len()
    {
        let f = |acc: Seq<u8>, x: C::Type| acc + self.0.spec_serialize(x);
        let s = seq![v] + vs;
        s.lemma_fold_left_split(Seq::empty(), f, 1);
        self.lemma_fold_prefix(vs, self.0.spec_serialize(v));
        assert(s.subrange(0, 1) =~= seq![v]);
        assert(s.subrange(1, s.len() as int) =~= vs);
        reveal_with_fuel(Seq::fold_left, 2);
        assert(seq![v].drop_last() =~= Seq::<C::Type>::empty());
        assert(seq![v].fold_left(Seq::empty(), f) == self.0.spec_serialize(v));
        assert(self.spec_serialize(s) == s.fold_left(Seq::empty(), f));
        assert(self.spec_serialize(vs) == vs.fold_left(Seq::empty(), f));
        assert((vs + seq![v]) =~= vs.push(v));
        assert((vs + seq![v]).drop_last() =~= vs);
        assert((vs + seq![v]).last() == v);
    }

}



}
