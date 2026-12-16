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

pub trait SecureSpecCombinator: SpecCombinator {}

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

/// Byte size of UInt
#[allow(unused_macros)]
macro_rules! uint_size { () => { 8 } }

/// Check if the highest bit is set in an u8
#[allow(unused_macros)]
macro_rules! is_high_8_bit_set {
    ($v:expr) => { $v as u8 >= 0x80 };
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

/// Max value for an n-bit unsigned integer
#[allow(unused_macros)]
macro_rules! n_bit_max_unsigned {
    ($n:expr) => { if $n == 0 { 0 } else { UInt::MAX >> (((8 * uint_size!()) - $n) as usize) } }
}

// 0xff is reserved as an out-of-band marker in this encoding.
pub open spec fn is_reserved_marker_spec(byte: u8) -> bool { byte == 0xff }

pub fn is_reserved_marker(byte: u8) -> (reserved: bool)
    ensures reserved == is_reserved_marker_spec(byte),
{
    byte == 0xff
}

impl SpecCombinator for UnsignedLEB128 {
    type Type = UInt;

    open spec fn spec_parse(&self, s: Seq<u8>) -> Option<(int, Self::Type)>
        decreases s.len(),
    {
        let v = take_low_7_bits!(s.first());

        if s.len() != 0 && !is_reserved_marker_spec(s.first()) {
            if is_high_8_bit_set!(s.first()) {
                match self.spec_parse(s.drop_first()) {
                    Some(
                        (n, v2),
                    ) =>
                    // Check for overflow and canonicity (v2 should not be 0)
                    if n < usize::MAX && 0 < v2 <= n_bit_max_unsigned!(8 * uint_size!() - 7) {
                        Some((n + 1, v2 << 7 | v as Self::Type))
                    } else {
                        None
                    },
                    None => None,
                }
            } else {
                Some((1, v as Self::Type))
            }
        } else {
            None
        }
    }

}


// Decode a complete one-byte value, rejecting reserved and continuation bytes.
pub fn parse_terminal_byte(byte: u8) -> (result: Option<UInt>)
    ensures
        match result {
            Some(value) => UnsignedLEB128.spec_parse(seq![byte]) == Some((1int, value)),
            None => UnsignedLEB128.spec_parse(seq![byte]).is_none(),
        },
{
    proof {
        assert(seq![byte].drop_first() =~= Seq::<u8>::empty());
        assert(UnsignedLEB128.spec_parse(Seq::<u8>::empty()).is_none());
    }
    if is_reserved_marker(byte) || byte >= 0x80 {
        None
    } else {
        Some((byte & 0x7f) as UInt)
    }
}

impl UnsignedLEB128 {

    proof fn lemma_spec_parse_low_7_bits(&self, s: Seq<u8>)
        requires
            s.len() != 0,
        ensures
            self.spec_parse(s) matches Some((_, x)) ==> {
                let s0 = s[0];
                take_low_7_bits!(x) == take_low_7_bits!(s0)
            },
            self.spec_parse(s).is_some() ==> !is_reserved_marker_spec(s[0]),
    {
        let b = s[0];
        assert(s.first() == b);
        if let Some((_, x)) = self.spec_parse(s) {
            if is_high_8_bit_set!(b) {
                if let Some((_, v2)) = self.spec_parse(s.drop_first()) {
                    assert(x == (v2 << 7 | (b & 0x7f) as u64));
                    assert(((v2 << 7 | (b & 0x7f) as u64) as u8 & 0x7f) == (b & 0x7f)) by (bit_vector);
                }
            } else {
                assert(x == (b & 0x7f) as u64);
                assert(((b & 0x7f) as u64 as u8 & 0x7f) == (b & 0x7f)) by (bit_vector);
            }
        }
    }

}

}
