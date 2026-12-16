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
pub type UInt = u128;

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
        Self::spec_serialize_helper(v)
    }

}


impl UnsignedLEB128 {
    /// Helper function for spec_serialize
    pub open spec fn spec_serialize_helper(v: UInt) -> Seq<u8>
        decreases v,
        via Self::spec_serialize_decreases
    {
        let lo = take_low_7_bits!(v);
        let hi = v >> 7;

        if hi == 0 {
            seq![lo]
        } else {
            seq![set_high_8_bit!(lo)] + Self::spec_serialize_helper(hi)
        }
    }

    #[via_fn]
    proof fn spec_serialize_decreases(v: UInt) {
        assert(v >> 7 != 0 ==> v >> 7 < v) by (bit_vector);
    }

    proof fn lemma_spec_serialize_length(&self, v: UInt)
        ensures
            self.spec_serialize(v).len() <= 19,
    {
        Self::lemma_serialize_bounds(v);
    }

    proof fn lemma_serialize_bounds(v: UInt)
        ensures
            v < 0x80 ==> Self::spec_serialize_helper(v).len() <= 1,
            v < 0x4000 ==> Self::spec_serialize_helper(v).len() <= 2,
            v < 0x200000 ==> Self::spec_serialize_helper(v).len() <= 3,
            v < 0x10000000 ==> Self::spec_serialize_helper(v).len() <= 4,
            v < 0x800000000 ==> Self::spec_serialize_helper(v).len() <= 5,
            v < 0x40000000000 ==> Self::spec_serialize_helper(v).len() <= 6,
            v < 0x2000000000000 ==> Self::spec_serialize_helper(v).len() <= 7,
            v < 0x100000000000000 ==> Self::spec_serialize_helper(v).len() <= 8,
            v < 0x8000000000000000 ==> Self::spec_serialize_helper(v).len() <= 9,
            v < 0x400000000000000000 ==> Self::spec_serialize_helper(v).len() <= 10,
            v < 0x20000000000000000000 ==> Self::spec_serialize_helper(v).len() <= 11,
            v < 0x1000000000000000000000 ==> Self::spec_serialize_helper(v).len() <= 12,
            v < 0x80000000000000000000000 ==> Self::spec_serialize_helper(v).len() <= 13,
            v < 0x4000000000000000000000000 ==> Self::spec_serialize_helper(v).len() <= 14,
            v < 0x200000000000000000000000000 ==> Self::spec_serialize_helper(v).len() <= 15,
            v < 0x10000000000000000000000000000 ==> Self::spec_serialize_helper(v).len() <= 16,
            v < 0x800000000000000000000000000000 ==> Self::spec_serialize_helper(v).len() <= 17,
            v < 0x40000000000000000000000000000000 ==> Self::spec_serialize_helper(v).len() <= 18,
            Self::spec_serialize_helper(v).len() <= 19,
        decreases v,
    {
        let hi = v >> 7;
        if hi != 0 {
            assert(v >> 7 != 0 ==> v >> 7 < v) by (bit_vector);
            Self::lemma_serialize_bounds(hi);
            assert(
                (v < 0x4000 ==> v >> 7 < 0x80) &&
                (v < 0x200000 ==> v >> 7 < 0x4000) &&
                (v < 0x10000000 ==> v >> 7 < 0x200000) &&
                (v < 0x800000000 ==> v >> 7 < 0x10000000) &&
                (v < 0x40000000000 ==> v >> 7 < 0x800000000) &&
                (v < 0x2000000000000 ==> v >> 7 < 0x40000000000) &&
                (v < 0x100000000000000 ==> v >> 7 < 0x2000000000000) &&
                (v < 0x8000000000000000 ==> v >> 7 < 0x100000000000000) &&
                (v < 0x400000000000000000 ==> v >> 7 < 0x8000000000000000) &&
                (v < 0x20000000000000000000 ==> v >> 7 < 0x400000000000000000) &&
                (v < 0x1000000000000000000000 ==> v >> 7 < 0x20000000000000000000) &&
                (v < 0x80000000000000000000000 ==> v >> 7 < 0x1000000000000000000000) &&
                (v < 0x4000000000000000000000000 ==> v >> 7 < 0x80000000000000000000000) &&
                (v < 0x200000000000000000000000000 ==> v >> 7 < 0x4000000000000000000000000) &&
                (v < 0x10000000000000000000000000000 ==> v >> 7 < 0x200000000000000000000000000) &&
                (v < 0x800000000000000000000000000000 ==> v >> 7 < 0x10000000000000000000000000000) &&
                (v < 0x40000000000000000000000000000000 ==> v >> 7 < 0x800000000000000000000000000000) &&
                v >> 7 < 0x40000000000000000000000000000000
            ) by (bit_vector);
        }
        assert(v < 0x80 ==> v >> 7 == 0) by (bit_vector);
        reveal(UnsignedLEB128::spec_serialize_helper);
    }

}
}
