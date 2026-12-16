use vstd::prelude::*;

fn main() {}

verus!{

// File: src/properties.rs
/// Specification for parser and serializer [`Combinator`]s. All Vest combinators must implement this
/// trait.
pub trait SpecCombinator {
    /// The view of [`Combinator::Result`].
    type Type;

    /// Well-formedness of the format [`Self::type`] (e.g., refinements on the type).
    open spec fn wf(&self, v: Self::Type) -> bool {
        true
    }

    /// Pre-conditions for parsing and serialization.
    ///
    /// ## Examples
    ///
    /// - Sequencing combinators require that the first combinator is prefix-secure.
    /// - Repetition combinators require that the inner combinator is prefix-secure.
    /// - [`crate::regular::repetition::Repeat`] combinator requires that the
    ///   inner combinator is productive.
    /// - [`crate::regular::variant::Choice`] combinator requires that `Snd` is [`crate::regular::disjoint::DisjointFrom`] `Fst`.
    open spec fn requires(&self) -> bool {
        true
    }

    /// The specification of [`Combinator::serialize`].
    spec fn spec_serialize(&self, v: Self::Type) -> Seq<u8>;

}

/// Theorems and lemmas that must be proven for a combinator to be considered correct and secure.
pub trait SecureSpecCombinator: SpecCombinator {

    /// Like an associated constant, denotes whether the combinator is prefix-secure.
    spec fn is_prefix_secure() -> bool;

}

// File: src/regular/repetition.rs
/// Combinator that repeats [C] combinator [self.1] times.
pub struct RepeatN<C>(pub C, pub usize);

impl<C: View> View for RepeatN<C> {
    type V = RepeatN<<C as View>::V>;

    open spec fn view(&self) -> Self::V {
        RepeatN(self.0@, self.1)
    }

}


impl<C: SecureSpecCombinator> RepeatN<C> {

    /// Serialize the first k values in order.
    pub open spec fn serialize_prefix(&self, vs: Seq<C::Type>, k: nat) -> Seq<u8>
        recommends k <= vs.len()
        decreases k
    {
        if k == 0 { Seq::empty() }
        else { self.serialize_prefix(vs, (k - 1) as nat) + self.0.spec_serialize(vs[(k - 1) as int]) }
    }

    spec fn wf_helper(&self, vs: Seq<C::Type>, n: usize) -> bool {
        &&& vs.len() == n
        &&& forall|i: int| 0 <= i < vs.len() ==> #[trigger] self.0.wf(vs[i])
    }

}


impl<C: SecureSpecCombinator> SpecCombinator for RepeatN<C> {
    type Type = Seq<C::Type>;

    open spec fn requires(&self) -> bool {
        &&& self.0.requires()
        &&& C::is_prefix_secure()
    }

    open spec fn wf(&self, vs: Self::Type) -> bool {
        &&& vs.len() == self.1
        &&& forall|i: int| 0 <= i < vs.len() ==> #[trigger] self.0.wf(vs[i])
    }

    open spec fn spec_serialize(&self, vs: Self::Type) -> Seq<u8> {
        self.serialize_prefix(vs, vs.len())
    }

}


impl<C: SecureSpecCombinator> SecureSpecCombinator for RepeatN<C> {

    open spec fn is_prefix_secure() -> bool {
        C::is_prefix_secure()
    }

}


impl<C: SecureSpecCombinator> RepeatN<C> {

    proof fn lemma_prefix_agrees(&self, vs: Seq<C::Type>, ws: Seq<C::Type>, k: nat)
        requires
            k <= vs.len(),
            k <= ws.len(),
            vs.take(k as int) =~= ws.take(k as int),
        ensures
            self.serialize_prefix(vs, k) == self.serialize_prefix(ws, k),
        decreases k,
    {
        if k > 0 {
            let j = (k - 1) as nat;
            assert(vs.take(j as int) =~= ws.take(j as int));
            self.lemma_prefix_agrees(vs, ws, j);
            assert(vs.take(k as int)[j as int] == ws.take(k as int)[j as int]);
            assert(vs.take(k as int)[j as int] == vs[j as int]);
            assert(ws.take(k as int)[j as int] == ws[j as int]);
            assert(vs[j as int] == ws[j as int]);
        }
    }

    proof fn lemma_serialize_lengths(&self, vs: Seq<C::Type>)
        ensures
            forall|i: int| 0 <= i < vs.len() ==>
                #[trigger] self.0.spec_serialize(vs[i]).len() <= self.spec_serialize(vs).len(),
            forall|i: int| 0 <= i <= vs.len() ==>
                #[trigger] self.spec_serialize(vs.take(i)).len() <= self.spec_serialize(vs).len(),
        decreases vs.len(),
    {
        if vs.len() > 0 {
            let prev = vs.drop_last();
            self.lemma_serialize_lengths(prev);
            assert(vs.take(prev.len() as int) =~= prev.take(prev.len() as int));
            self.lemma_prefix_agrees(vs, prev, prev.len());
            assert(self.spec_serialize(vs) == self.spec_serialize(prev) + self.0.spec_serialize(vs.last()));
            assert forall|i: int| 0 <= i < vs.len() implies
                #[trigger] self.0.spec_serialize(vs[i]).len() <= self.spec_serialize(vs).len() by {
                if i < prev.len() {
                    assert(prev[i] == vs[i]);
                } else {
                    assert(vs[i] == vs.last());
                }
            }
            assert forall|i: int| 0 <= i <= vs.len() implies
                #[trigger] self.spec_serialize(vs.take(i)).len() <= self.spec_serialize(vs).len() by {
                if i < vs.len() {
                    assert(vs.take(i) =~= prev.take(i));
                } else {
                    assert(vs.take(i) =~= vs);
                }
            }
        } else {
            assert(vs.take(0) =~= vs);
        }
    }

    proof fn lemma_spec_serialize_max_length(&self, vs: Seq<C::Type>, n: usize)
        requires
            self.requires(),
            self.wf_helper(vs, n),
            self.spec_serialize(vs).len() <= usize::MAX,
        ensures
            forall|i: int|
                #![auto]
                0 <= i < vs.len() ==> self.0.spec_serialize(vs[i]).len() <= usize::MAX,
            forall|i: int|
                #![auto]
                0 <= i < vs.len() ==> self.spec_serialize(vs.take(i as int)).len() <= usize::MAX,
            forall|i: nat| #![auto]
                i <= vs.len() ==> self.serialize_prefix(vs, i).len() <= usize::MAX,
    {
        self.lemma_serialize_lengths(vs);
        assert forall|i: nat| i <= vs.len() implies
            self.serialize_prefix(vs, i).len() <= usize::MAX by {
            let prefix = vs.take(i as int);
            assert(vs.take(i as int) =~= prefix.take(i as int));
            self.lemma_prefix_agrees(vs, prefix, i);
            assert(self.serialize_prefix(vs, i) == self.spec_serialize(prefix));
        }
    }

}
}
