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
pub struct RepeatN<C>(pub C, pub usize);

impl<C: View> View for RepeatN<C> {
    type V = RepeatN<<C as View>::V>;

    open spec fn view(&self) -> Self::V {
        RepeatN(self.0@, self.1)
    }

}

impl<C: SecureSpecCombinator> SpecCombinator for RepeatN<C> {
    type Type = Seq<C::Type>;

    open spec fn spec_parse(&self, s: Seq<u8>) -> Option<(int, Self::Type)> {
        match self.spec_parse_helper(s, self.1) {
            Ok(result) => Some(result),
            Err(()) => None,
        }
    }

}



impl<C: SecureSpecCombinator> RepeatN<C> {

    pub closed spec fn spec_parse_helper(&self, s: Seq<u8>, n: usize) -> Result<(int, Seq<C::Type>), ()>
        decreases n,
    {
        if n == 0 {
            Ok((0, seq![]))
        } else {
            match self.spec_parse_helper(s, (n - 1) as usize) {
                Ok((m, vs)) => match self.0.spec_parse(s.skip(m as int)) {
                    Some((k, v)) => Ok((m + k, vs.push(v))),
                    None => Err(()),
                },
                Err(()) => Err(()),
            }
        }
    }

    proof fn lemma_err_induction(&self, s: Seq<u8>, n1: usize, n2: usize)
        requires n1 <= n2, self.spec_parse_helper(s, n1) is None,
        ensures self.spec_parse_helper(s, n2) is None,
        decreases n2,
    {
        if n1 < n2 {
            self.lemma_err_induction(s, n1, (n2 - 1) as usize);
            reveal(RepeatN::spec_parse_helper);
        }
    }

    proof fn lemma_spec_parse_err_unrecoverable(&self, s: Seq<u8>, n1: usize, n2: usize)
        ensures
            n1 <= n2 ==> self.spec_parse_helper(s, n1) is Err ==> self.spec_parse_helper(
                s,
                n2,
            ) is Err,
    {
        if n1 <= n2 && self.spec_parse_helper(s, n1) is None {
            self.lemma_err_induction(s, n1, n2);
        }
    }

}


}
