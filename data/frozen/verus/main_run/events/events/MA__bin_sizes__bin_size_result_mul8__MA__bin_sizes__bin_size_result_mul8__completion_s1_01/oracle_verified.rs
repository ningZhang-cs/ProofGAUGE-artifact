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

// Store the checked interval in word indices rather than byte offsets.
spec fn check_bin(word_start:int, word_end:int) -> bool
    decreases word_end - word_start,
{
   if word_start >= word_end {
       true
   } else {
       property_bin(word_start * 8) && check_bin(word_start + 1, word_end)
   }
}

spec fn id(i:int) -> bool { true }

#[verifier::external_body]
proof fn result_bin(word_start:int, word_end:int)
    ensures
        check_bin(word_start, word_end) ==>
            (forall |word: int| word_start <= word < word_end ==>
                 #[trigger] id(word) && property_bin(word * 8)),
    decreases word_end - word_start,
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
{
    reveal_with_fuel(u64_leading_zeros, 65);
    reveal(size_of_bin);
    let word = (size as int) / 8;
    assert(size as int == word * 8);
    assert(id(word));
    if word < 256 {
        assert(check_bin(0, 256)) by (compute);
        result_bin(0, 256);
        assert(property_bin(word * 8));
    }
    else if word < 512 {
        assert(check_bin(256, 512)) by (compute);
        result_bin(256, 512);
        assert(property_bin(word * 8));
    }
    else if word < 768 {
        assert(check_bin(512, 768)) by (compute);
        result_bin(512, 768);
        assert(property_bin(word * 8));
    }
    else if word < 1024 {
        assert(check_bin(768, 1024)) by (compute);
        result_bin(768, 1024);
        assert(property_bin(word * 8));
    }
    else if word < 1280 {
        assert(check_bin(1024, 1280)) by (compute);
        result_bin(1024, 1280);
        assert(property_bin(word * 8));
    }
    else if word < 1536 {
        assert(check_bin(1280, 1536)) by (compute);
        result_bin(1280, 1536);
        assert(property_bin(word * 8));
    }
    else if word < 1792 {
        assert(check_bin(1536, 1792)) by (compute);
        result_bin(1536, 1792);
        assert(property_bin(word * 8));
    }
    else if word < 2048 {
        assert(check_bin(1792, 2048)) by (compute);
        result_bin(1792, 2048);
        assert(property_bin(word * 8));
    }
    else if word < 2304 {
        assert(check_bin(2048, 2304)) by (compute);
        result_bin(2048, 2304);
        assert(property_bin(word * 8));
    }
    else if word < 2560 {
        assert(check_bin(2304, 2560)) by (compute);
        result_bin(2304, 2560);
        assert(property_bin(word * 8));
    }
    else if word < 2816 {
        assert(check_bin(2560, 2816)) by (compute);
        result_bin(2560, 2816);
        assert(property_bin(word * 8));
    }
    else if word < 3072 {
        assert(check_bin(2816, 3072)) by (compute);
        result_bin(2816, 3072);
        assert(property_bin(word * 8));
    }
    else if word < 3328 {
        assert(check_bin(3072, 3328)) by (compute);
        result_bin(3072, 3328);
        assert(property_bin(word * 8));
    }
    else if word < 3584 {
        assert(check_bin(3328, 3584)) by (compute);
        result_bin(3328, 3584);
        assert(property_bin(word * 8));
    }
    else if word < 3840 {
        assert(check_bin(3584, 3840)) by (compute);
        result_bin(3584, 3840);
        assert(property_bin(word * 8));
    }
    else if word < 4096 {
        assert(check_bin(3840, 4096)) by (compute);
        result_bin(3840, 4096);
        assert(property_bin(word * 8));
    }
    else if word < 4352 {
        assert(check_bin(4096, 4352)) by (compute);
        result_bin(4096, 4352);
        assert(property_bin(word * 8));
    }
    else if word < 4608 {
        assert(check_bin(4352, 4608)) by (compute);
        result_bin(4352, 4608);
        assert(property_bin(word * 8));
    }
    else if word < 4864 {
        assert(check_bin(4608, 4864)) by (compute);
        result_bin(4608, 4864);
        assert(property_bin(word * 8));
    }
    else if word < 5120 {
        assert(check_bin(4864, 5120)) by (compute);
        result_bin(4864, 5120);
        assert(property_bin(word * 8));
    }
    else if word < 5376 {
        assert(check_bin(5120, 5376)) by (compute);
        result_bin(5120, 5376);
        assert(property_bin(word * 8));
    }
    else if word < 5632 {
        assert(check_bin(5376, 5632)) by (compute);
        result_bin(5376, 5632);
        assert(property_bin(word * 8));
    }
    else if word < 5888 {
        assert(check_bin(5632, 5888)) by (compute);
        result_bin(5632, 5888);
        assert(property_bin(word * 8));
    }
    else if word < 6144 {
        assert(check_bin(5888, 6144)) by (compute);
        result_bin(5888, 6144);
        assert(property_bin(word * 8));
    }
    else if word < 6400 {
        assert(check_bin(6144, 6400)) by (compute);
        result_bin(6144, 6400);
        assert(property_bin(word * 8));
    }
    else if word < 6656 {
        assert(check_bin(6400, 6656)) by (compute);
        result_bin(6400, 6656);
        assert(property_bin(word * 8));
    }
    else if word < 6912 {
        assert(check_bin(6656, 6912)) by (compute);
        result_bin(6656, 6912);
        assert(property_bin(word * 8));
    }
    else if word < 7168 {
        assert(check_bin(6912, 7168)) by (compute);
        result_bin(6912, 7168);
        assert(property_bin(word * 8));
    }
    else if word < 7424 {
        assert(check_bin(7168, 7424)) by (compute);
        result_bin(7168, 7424);
        assert(property_bin(word * 8));
    }
    else if word < 7680 {
        assert(check_bin(7424, 7680)) by (compute);
        result_bin(7424, 7680);
        assert(property_bin(word * 8));
    }
    else if word < 7936 {
        assert(check_bin(7680, 7936)) by (compute);
        result_bin(7680, 7936);
        assert(property_bin(word * 8));
    }
    else if word < 8192 {
        assert(check_bin(7936, 8192)) by (compute);
        result_bin(7936, 8192);
        assert(property_bin(word * 8));
    }
    else if word < 8448 {
        assert(check_bin(8192, 8448)) by (compute);
        result_bin(8192, 8448);
        assert(property_bin(word * 8));
    }
    else if word < 8704 {
        assert(check_bin(8448, 8704)) by (compute);
        result_bin(8448, 8704);
        assert(property_bin(word * 8));
    }
    else if word < 8960 {
        assert(check_bin(8704, 8960)) by (compute);
        result_bin(8704, 8960);
        assert(property_bin(word * 8));
    }
    else if word < 9216 {
        assert(check_bin(8960, 9216)) by (compute);
        result_bin(8960, 9216);
        assert(property_bin(word * 8));
    }
    else if word < 9472 {
        assert(check_bin(9216, 9472)) by (compute);
        result_bin(9216, 9472);
        assert(property_bin(word * 8));
    }
    else if word < 9728 {
        assert(check_bin(9472, 9728)) by (compute);
        result_bin(9472, 9728);
        assert(property_bin(word * 8));
    }
    else if word < 9984 {
        assert(check_bin(9728, 9984)) by (compute);
        result_bin(9728, 9984);
        assert(property_bin(word * 8));
    }
    else if word < 10240 {
        assert(check_bin(9984, 10240)) by (compute);
        result_bin(9984, 10240);
        assert(property_bin(word * 8));
    }
    else if word < 10496 {
        assert(check_bin(10240, 10496)) by (compute);
        result_bin(10240, 10496);
        assert(property_bin(word * 8));
    }
    else if word < 10752 {
        assert(check_bin(10496, 10752)) by (compute);
        result_bin(10496, 10752);
        assert(property_bin(word * 8));
    }
    else if word < 11008 {
        assert(check_bin(10752, 11008)) by (compute);
        result_bin(10752, 11008);
        assert(property_bin(word * 8));
    }
    else if word < 11264 {
        assert(check_bin(11008, 11264)) by (compute);
        result_bin(11008, 11264);
        assert(property_bin(word * 8));
    }
    else if word < 11520 {
        assert(check_bin(11264, 11520)) by (compute);
        result_bin(11264, 11520);
        assert(property_bin(word * 8));
    }
    else if word < 11776 {
        assert(check_bin(11520, 11776)) by (compute);
        result_bin(11520, 11776);
        assert(property_bin(word * 8));
    }
    else if word < 12032 {
        assert(check_bin(11776, 12032)) by (compute);
        result_bin(11776, 12032);
        assert(property_bin(word * 8));
    }
    else if word < 12288 {
        assert(check_bin(12032, 12288)) by (compute);
        result_bin(12032, 12288);
        assert(property_bin(word * 8));
    }
    else if word < 12544 {
        assert(check_bin(12288, 12544)) by (compute);
        result_bin(12288, 12544);
        assert(property_bin(word * 8));
    }
    else if word < 12800 {
        assert(check_bin(12544, 12800)) by (compute);
        result_bin(12544, 12800);
        assert(property_bin(word * 8));
    }
    else if word < 13056 {
        assert(check_bin(12800, 13056)) by (compute);
        result_bin(12800, 13056);
        assert(property_bin(word * 8));
    }
    else if word < 13312 {
        assert(check_bin(13056, 13312)) by (compute);
        result_bin(13056, 13312);
        assert(property_bin(word * 8));
    }
    else if word < 13568 {
        assert(check_bin(13312, 13568)) by (compute);
        result_bin(13312, 13568);
        assert(property_bin(word * 8));
    }
    else if word < 13824 {
        assert(check_bin(13568, 13824)) by (compute);
        result_bin(13568, 13824);
        assert(property_bin(word * 8));
    }
    else if word < 14080 {
        assert(check_bin(13824, 14080)) by (compute);
        result_bin(13824, 14080);
        assert(property_bin(word * 8));
    }
    else if word < 14336 {
        assert(check_bin(14080, 14336)) by (compute);
        result_bin(14080, 14336);
        assert(property_bin(word * 8));
    }
    else if word < 14592 {
        assert(check_bin(14336, 14592)) by (compute);
        result_bin(14336, 14592);
        assert(property_bin(word * 8));
    }
    else if word < 14848 {
        assert(check_bin(14592, 14848)) by (compute);
        result_bin(14592, 14848);
        assert(property_bin(word * 8));
    }
    else if word < 15104 {
        assert(check_bin(14848, 15104)) by (compute);
        result_bin(14848, 15104);
        assert(property_bin(word * 8));
    }
    else if word < 15360 {
        assert(check_bin(15104, 15360)) by (compute);
        result_bin(15104, 15360);
        assert(property_bin(word * 8));
    }
    else if word < 15616 {
        assert(check_bin(15360, 15616)) by (compute);
        result_bin(15360, 15616);
        assert(property_bin(word * 8));
    }
    else if word < 15872 {
        assert(check_bin(15616, 15872)) by (compute);
        result_bin(15616, 15872);
        assert(property_bin(word * 8));
    }
    else if word < 16128 {
        assert(check_bin(15872, 16128)) by (compute);
        result_bin(15872, 16128);
        assert(property_bin(word * 8));
    }
    else if word < 16384 {
        assert(check_bin(16128, 16384)) by (compute);
        result_bin(16128, 16384);
        assert(property_bin(word * 8));
    }
    else if word < 16385 {
        assert(check_bin(16384, 16385)) by (compute);
        result_bin(16384, 16385);
        assert(property_bin(word * 8));
    }
}
}
