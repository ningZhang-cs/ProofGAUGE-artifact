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

#[verifier::opaque]
pub open spec fn size_of_bin(bin_idx: int) -> nat
    recommends valid_bin_idx(bin_idx)
{
    if 1 <= bin_idx <= 8 {
       (usize::BITS / 8) as nat * (bin_idx as nat)
    } else if bin_idx == BIN_HUGE {
        // the "real" upper bound on this bucket is infinite
        // the lemmas on bin sizes assume each bin has a lower bound and upper bound
        // so we pretend this is the upper bound

        8 * 524288
        //8 * (MEDIUM_OBJ_WSIZE_MAX as nat + 1)
    } else {
        let group = (bin_idx - 9) / 4;
        let inner = (bin_idx - 9) % 4;

        ((usize::BITS / 8) * (inner + 5) * pow2(group + 1)) as nat
    }
}

#[verifier::external_body]
proof fn mod8(x:int, y:int)
    requires x == 8 * y,
    ensures  x % 8 == 0,
	{
		unimplemented!()
	}

pub proof fn size_of_bin_mult_word_size(bin_idx: int)
    ensures size_of_bin(bin_idx) % 8 == 0
{
    reveal(size_of_bin);
    if 1 <= bin_idx <= 8 {
        mod8(size_of_bin(bin_idx) as int, bin_idx);
    } else if bin_idx == BIN_HUGE {
        mod8(size_of_bin(bin_idx) as int, 524288);
    } else {
        let inner = (bin_idx - 9) % 4;
        let group = (bin_idx - 9) / 4;
        let factor = (inner + 5) * pow2(group + 1);
        assert(0 <= inner < 4);
        assert(0 <= factor) by (nonlinear_arith)
            requires 0 <= inner < 4, 0 <= pow2(group + 1),
                factor == (inner + 5) * pow2(group + 1);
        assert(size_of_bin(bin_idx) as int == 8 * factor) by (nonlinear_arith)
            requires size_of_bin(bin_idx) as int == (8 * (inner + 5) * pow2(group + 1)) as nat,
                0 <= factor, factor == (inner + 5) * pow2(group + 1);
        mod8(size_of_bin(bin_idx) as int, factor);
    }
}

// Return the finite upper bound used for the huge allocation bucket.
pub fn huge_bin_size_bytes() -> (size: usize)
    ensures size as nat == size_of_bin(BIN_HUGE as int),
{
    proof { reveal(size_of_bin); }
    8 * 524288
}

}
