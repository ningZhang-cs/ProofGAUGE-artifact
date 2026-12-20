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
        let v0 = v;
        let v1 = v0 >> 7;
        assert((v0 >> 7) <= 2658455991569831745807614120560689151) by (bit_vector);
        let v2 = v1 >> 7;
        assert((v1 >> 7) <= 20769187434139310514121985316880383) by (bit_vector) requires v1 <= 2658455991569831745807614120560689151;
        let v3 = v2 >> 7;
        assert((v2 >> 7) <= 162259276829213363391578010288127) by (bit_vector) requires v2 <= 20769187434139310514121985316880383;
        let v4 = v3 >> 7;
        assert((v3 >> 7) <= 1267650600228229401496703205375) by (bit_vector) requires v3 <= 162259276829213363391578010288127;
        let v5 = v4 >> 7;
        assert((v4 >> 7) <= 9903520314283042199192993791) by (bit_vector) requires v4 <= 1267650600228229401496703205375;
        let v6 = v5 >> 7;
        assert((v5 >> 7) <= 77371252455336267181195263) by (bit_vector) requires v5 <= 9903520314283042199192993791;
        let v7 = v6 >> 7;
        assert((v6 >> 7) <= 604462909807314587353087) by (bit_vector) requires v6 <= 77371252455336267181195263;
        let v8 = v7 >> 7;
        assert((v7 >> 7) <= 4722366482869645213695) by (bit_vector) requires v7 <= 604462909807314587353087;
        let v9 = v8 >> 7;
        assert((v8 >> 7) <= 36893488147419103231) by (bit_vector) requires v8 <= 4722366482869645213695;
        let v10 = v9 >> 7;
        assert((v9 >> 7) <= 288230376151711743) by (bit_vector) requires v9 <= 36893488147419103231;
        let v11 = v10 >> 7;
        assert((v10 >> 7) <= 2251799813685247) by (bit_vector) requires v10 <= 288230376151711743;
        let v12 = v11 >> 7;
        assert((v11 >> 7) <= 17592186044415) by (bit_vector) requires v11 <= 2251799813685247;
        let v13 = v12 >> 7;
        assert((v12 >> 7) <= 137438953471) by (bit_vector) requires v12 <= 17592186044415;
        let v14 = v13 >> 7;
        assert((v13 >> 7) <= 1073741823) by (bit_vector) requires v13 <= 137438953471;
        let v15 = v14 >> 7;
        assert((v14 >> 7) <= 8388607) by (bit_vector) requires v14 <= 1073741823;
        let v16 = v15 >> 7;
        assert((v15 >> 7) <= 65535) by (bit_vector) requires v15 <= 8388607;
        let v17 = v16 >> 7;
        assert((v16 >> 7) <= 511) by (bit_vector) requires v16 <= 65535;
        let v18 = v17 >> 7;
        assert((v17 >> 7) <= 3) by (bit_vector) requires v17 <= 511;
        assert(v18 >> 7 == 0) by (bit_vector) requires v18 <= 3;
        reveal_with_fuel(UnsignedLEB128::spec_serialize_helper, 20);
    }

}
}
