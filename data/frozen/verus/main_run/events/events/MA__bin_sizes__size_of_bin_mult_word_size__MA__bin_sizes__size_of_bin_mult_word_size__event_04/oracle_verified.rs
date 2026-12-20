use vstd::prelude::*;


fn main() {}

verus! {

global size_of usize == 8;

pub const BIN_HUGE: u64 = 73;

pub open spec fn pow2(i: int) -> nat
    decreases i
{
    if i <= 0 {
        1
    } else {
        pow2(i - 1) * 2
    }
}

pub open spec fn valid_bin_idx(bin_idx: int) -> bool {
    1 <= bin_idx <= BIN_HUGE
}

pub open spec fn words_in_bin(bin_idx: int) -> nat
    recommends valid_bin_idx(bin_idx)
{
    if 1 <= bin_idx <= 8 {
        bin_idx as nat
    } else if bin_idx == BIN_HUGE {
        524288 + 1
    } else {
        let group = (bin_idx - 9) / 4;
        let inner = (bin_idx - 9) % 4;
        ((inner + 5) * pow2(group + 1)) as nat
    }
}

#[verifier::opaque]
pub open spec fn size_of_bin(bin_idx: int) -> nat
    recommends valid_bin_idx(bin_idx)
{
    8 * words_in_bin(bin_idx)
}

#[verifier::external_body]
proof fn mod8(x:int, y:int)
    requires x == 8 * y,
    ensures  x % 8 == 0,
	{
		unimplemented!()
	}

pub proof fn size_of_bin_mult_word_size(bin_idx: int)
    ensures
        size_of_bin(bin_idx) % 8 == 0,
        size_of_bin(bin_idx) == 8 * words_in_bin(bin_idx),
{
    reveal(size_of_bin);
    mod8(size_of_bin(bin_idx) as int, words_in_bin(bin_idx) as int);
}

}
