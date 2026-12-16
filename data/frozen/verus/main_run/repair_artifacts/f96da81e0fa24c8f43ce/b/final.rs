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


// File: src/regular/leb128.rs

/// Unsigned LEB128
pub struct UnsignedLEB128;

/// Result of UnsignedLEB128
pub type UInt = u64;

impl View for UnsignedLEB128 {
    type V = Self;

    open spec fn view(&self) -> Self::V {
        Self
    }

}

/// Take the lowest 7 bits as an u8
#[allow(unused_macros)]
macro_rules! take_low_7_bits {
    ($v:expr) => { $v as u8 & 0x7f };
}

/// Set the highest bit to 1 as an u8
#[allow(unused_macros)]
macro_rules! set_high_8_bit {
    ($v:expr) => {
        ($v | 0x80) as u8
    };
}

impl SpecCombinator for UnsignedLEB128 {
    type Type = UInt;

    open spec fn spec_serialize(&self, v: Self::Type) -> Seq<u8> {
        Self::spec_serialize_helper(v, 10)
    }

}


impl UnsignedLEB128 {
    /// Encode with an explicit remaining byte budget. A u64 needs at most ten bytes.
    pub open spec fn spec_serialize_helper(v: UInt, remaining: nat) -> Seq<u8>
        decreases remaining,
    {
        if remaining == 0 {
            Seq::empty()
        } else {
            let lo = take_low_7_bits!(v);
            let hi = v >> 7;
            if hi == 0 {
                seq![lo]
            } else {
                seq![set_high_8_bit!(lo)]
                    + Self::spec_serialize_helper(hi, (remaining - 1) as nat)
            }
        }
    }

    proof fn lemma_spec_serialize_length(&self, v: UInt)
        ensures
            self.spec_serialize(v).len() <= 10,
    {
        Self::lemma_serialize_bounds(v, 10);
    }

    proof fn lemma_serialize_bounds(v: u64, remaining: nat)
        ensures
            Self::spec_serialize_helper(v, remaining).len() <= remaining,
        decreases remaining,
    {
        if remaining > 0 {
            let hi = v >> 7;
            if hi != 0 {
                Self::lemma_serialize_bounds(hi, (remaining - 1) as nat);
            }
        }
    }

}
}
