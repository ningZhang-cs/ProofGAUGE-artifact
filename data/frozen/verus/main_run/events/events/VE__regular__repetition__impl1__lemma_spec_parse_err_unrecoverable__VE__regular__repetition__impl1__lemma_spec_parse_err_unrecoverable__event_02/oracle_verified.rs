use vstd::prelude::*;

fn main() {}

verus!{

// File: src/properties.rs
/// Specification for parser and serializer [`Combinator`]s. All Vest combinators must implement this
/// trait.
pub trait SpecCombinator {
    /// The view of [`Combinator::Result`].
    type Type;

    /// The specification of [`Combinator::parse`].
    spec fn spec_parse(&self, s: Seq<u8>) -> Option<(int, Self::Type)>;

}

/// Theorems and lemmas that must be proven for a combinator to be considered correct and secure.
pub trait SecureSpecCombinator : SpecCombinator {}

// File: src/regular/repetition.rs
/// Combinator that repeats [C] combinator [self.1] times.
pub struct RepeatN<C>(pub C, pub usize, pub usize);

impl<C: View> View for RepeatN<C> {
    type V = RepeatN<<C as View>::V>;

    open spec fn view(&self) -> Self::V {
        RepeatN(self.0@, self.1, self.2)
    }

}

impl<C: SecureSpecCombinator> SpecCombinator for RepeatN<C> {
    type Type = Seq<C::Type>;

    open spec fn spec_parse(&self, s: Seq<u8>) -> Option<(int, Self::Type)> {
        self.spec_parse_helper(s, self.spec_effective_count())
    }

}



impl<C: SecureSpecCombinator> RepeatN<C> {
    /// Repeat no more than the configured safety limit.
    pub open spec fn spec_effective_count(&self) -> usize {
        if self.1 <= self.2 { self.1 } else { self.2 }
    }

    pub fn effective_count(&self) -> (count: usize)
        ensures count == self.spec_effective_count(),
    {
        if self.1 <= self.2 { self.1 } else { self.2 }
    }


    pub closed spec fn spec_parse_helper(&self, s: Seq<u8>, n: usize) -> Option<(int, Seq<C::Type>)>
        decreases n,
    {
        if n == 0 {
            Some((0, seq![]))
        } else {
            match self.spec_parse_helper(s, (n - 1) as usize) {
                Some((m, vs)) => match self.0.spec_parse(s.skip(m as int)) {
                    Some((k, v)) => Some((m + k, vs.push(v))),
                    None => None,
                },
                None => None,
            }
        }
    }

    proof fn lemma_spec_parse_err_unrecoverable(&self, s: Seq<u8>, n1: usize, n2: usize)
        ensures
            n1 <= n2 ==> self.spec_parse_helper(s, n1) is None ==> self.spec_parse_helper(
                s,
                n2,
            ) is None,
            n1 <= self.spec_effective_count() && self.spec_parse_helper(s, n1) is None
                ==> self.spec_parse(s) is None,
        decreases n2,
    {
        if n1 <= n2 && self.spec_parse_helper(s, n1) is None {
            if n1 < n2 {
                self.lemma_spec_parse_err_unrecoverable(s, n1, (n2 - 1) as usize);
            }
        }
        if n1 <= self.spec_effective_count() && self.spec_parse_helper(s, n1) is None {
            self.lemma_count_failure(s, n1, self.spec_effective_count());
        }
    }

    proof fn lemma_count_failure(&self, s: Seq<u8>, n1: usize, n2: usize)
        requires n1 <= n2, self.spec_parse_helper(s, n1) is None,
        ensures self.spec_parse_helper(s, n2) is None,
        decreases n2,
    {
        if n1 < n2 { self.lemma_count_failure(s, n1, (n2 - 1) as usize); }
    }

}


}
