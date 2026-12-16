use vstd::prelude::*;
use vstd::std_specs::bits::u64_leading_zeros;

fn main() {}

verus! {

/*
Definitions from vstd
-----
vstd::std_specs::bits
-----
#[verifier::opaque]
pub open spec fn u64_leading_zeros(i: u64) -> int
    decreases i,
{
    if i == 0 {
        64
    } else {
        u64_leading_zeros(i / 2) - 1
    }
}
-----
*/

pub const BIN_HUGE: u64 = 73;

global size_of usize == 8;

pub open spec fn valid_bin_idx(bin_idx: int) -> bool {
    1 <= bin_idx <= BIN_HUGE
}

pub open spec fn pow2(i: int) -> nat
    decreases i
{
    if i <= 0 {
        1
    } else {
        pow2(i - 1) * 2
    }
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

        8 * (524288 + 1)
        //8 * (MEDIUM_OBJ_WSIZE_MAX as nat + 1)
    } else {
        let group = (bin_idx - 9) / 4;
        let inner = (bin_idx - 9) % 4;

        ((usize::BITS / 8) * (inner + 5) * pow2( (group + 1))) as nat
    }
}


pub open spec fn smallest_bin_fitting_size(size: int) -> int {
    let bytes_per_word = (usize::BITS / 8) as int;
    let wsize = (size + bytes_per_word - 1) / bytes_per_word;
    if wsize <= 1 {
        1
    } else if wsize <= 8 {
        wsize
    } else if wsize > 524288 {
        BIN_HUGE as int
    } else {
        let w = (wsize - 1) as u64;
        //let lz = w.leading_zeros();
        let lz = u64_leading_zeros(w);
        let b = (usize::BITS - 1 - lz) as u8;
        let shifted = (w >> (b - 2) as u64) as u8;
        let bin_idx = ((b * 4) + (shifted & 0x03)) - 3;
        bin_idx
    }
}

spec fn property_bin(size:int) -> bool
{
    131072 >= size_of_bin(smallest_bin_fitting_size(size)) >= size
}

spec fn check_bin(size_start:int, size_end:int) -> bool
    decreases size_end - size_start + 8,
{
   if size_start >= size_end {
       true
   } else {
          property_bin(size_start)
       && check_bin(size_start + 8, size_end)
   }
}

spec fn id(i:int) -> bool { true }

#[verifier::external_body]
proof fn result_bin(size_start:int, size_end:int)
    requires size_start % 8 == 0,
    ensures
        check_bin(size_start, size_end) ==>
            (forall |size: int| size_start <= size < size_end && size % 8 == 0 ==>
                 #[trigger] id(size) && property_bin(size)),
    decreases size_end - size_start + 8,
	{
		unimplemented!()
	}

pub proof fn bin_size_result_mul8(size: usize)
    requires
        size % 8 == 0,
        size <= 131072, //  == MEDIUM_OBJ_SIZE_MAX
        valid_bin_idx(smallest_bin_fitting_size(size as int)),
    ensures
        131072 >= size_of_bin(smallest_bin_fitting_size(size as int) as int) >= size,
        size_of_bin(smallest_bin_fitting_size(size as int)) % 8 == 0,
{
    reveal_with_fuel(u64_leading_zeros, 64);
    reveal(size_of_bin);
    if 0 <= size && size < 8192 {
        assert(check_bin(0, 8192)) by (compute);
        result_bin(0, 8192);
        assert(id(size as int));
    }
    if 8192 <= size && size < 16384 {
        assert(check_bin(8192, 16384)) by (compute);
        result_bin(8192, 16384);
        assert(id(size as int));
    }
    if 16384 <= size && size < 24576 {
        assert(check_bin(16384, 24576)) by (compute);
        result_bin(16384, 24576);
        assert(id(size as int));
    }
    if 24576 <= size && size < 32768 {
        assert(check_bin(24576, 32768)) by (compute);
        result_bin(24576, 32768);
        assert(id(size as int));
    }
    if 32768 <= size && size < 40960 {
        assert(check_bin(32768, 40960)) by (compute);
        result_bin(32768, 40960);
        assert(id(size as int));
    }
    if 40960 <= size && size < 49152 {
        assert(check_bin(40960, 49152)) by (compute);
        result_bin(40960, 49152);
        assert(id(size as int));
    }
    if 49152 <= size && size < 57344 {
        assert(check_bin(49152, 57344)) by (compute);
        result_bin(49152, 57344);
        assert(id(size as int));
    }
    if 57344 <= size && size < 65536 {
        assert(check_bin(57344, 65536)) by (compute);
        result_bin(57344, 65536);
        assert(id(size as int));
    }
    if 65536 <= size && size < 73728 {
        assert(check_bin(65536, 73728)) by (compute);
        result_bin(65536, 73728);
        assert(id(size as int));
    }
    if 73728 <= size && size < 81920 {
        assert(check_bin(73728, 81920)) by (compute);
        result_bin(73728, 81920);
        assert(id(size as int));
    }
    if 81920 <= size && size < 90112 {
        assert(check_bin(81920, 90112)) by (compute);
        result_bin(81920, 90112);
        assert(id(size as int));
    }
    if 90112 <= size && size < 98304 {
        assert(check_bin(90112, 98304)) by (compute);
        result_bin(90112, 98304);
        assert(id(size as int));
    }
    if 98304 <= size && size < 106496 {
        assert(check_bin(98304, 106496)) by (compute);
        result_bin(98304, 106496);
        assert(id(size as int));
    }
    if 106496 <= size && size < 114688 {
        assert(check_bin(106496, 114688)) by (compute);
        result_bin(106496, 114688);
        assert(id(size as int));
    }
    if 114688 <= size && size < 122880 {
        assert(check_bin(114688, 122880)) by (compute);
        result_bin(114688, 122880);
        assert(id(size as int));
    }
    if 122880 <= size && size < 131072 {
        assert(check_bin(122880, 131072)) by (compute);
        result_bin(122880, 131072);
        assert(id(size as int));
    }
    if 131072 <= size && size < 131080 {
        assert(check_bin(131072, 131080)) by (compute);
        result_bin(131072, 131080);
        assert(id(size as int));
    }
    reveal(size_of_bin);
    let idx = smallest_bin_fitting_size(size as int);
    if 1 <= idx <= 8 {
        assert(size_of_bin(idx) == 8 * (idx as nat));
    } else if idx == BIN_HUGE {
        assert(size_of_bin(idx) == 8 * 524289);
    } else {
        let inner = (idx - 9) % 4;
        let group = (idx - 9) / 4;
        assert(0 <= inner + 5);
        assert(size_of_bin(idx) == 8 * ((inner + 5) as nat * pow2(group + 1))) by (nonlinear_arith)
            requires inner + 5 >= 0, size_of_bin(idx) == (8 * (inner + 5) * pow2(group + 1)) as nat;
    }
}
}
