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
    reveal(size_of_bin);
    let bin = smallest_bin_fitting_size(size as int);
    if 1 <= bin <= 8 {
        assert(size_of_bin(bin) == 8 * bin);
        assert(size_of_bin(bin) % 8 == 0) by (nonlinear_arith)
            requires size_of_bin(bin) == 8 * bin;
    } else if bin == BIN_HUGE {
        assert(size_of_bin(bin) % 8 == 0);
    } else {
        let inner = (bin - 9) % 4;
        let words = (inner + 5) * pow2((bin - 9) / 4 + 1);
        assert(0 <= inner + 5);
        assert(0 <= words) by (nonlinear_arith)
            requires 0 <= inner + 5, 0 <= pow2((bin - 9) / 4 + 1),
                words == (inner + 5) * pow2((bin - 9) / 4 + 1);
        assert(size_of_bin(bin) == 8 * words) by (nonlinear_arith)
            requires 0 <= words,
                words == (inner + 5) * pow2((bin - 9) / 4 + 1),
                size_of_bin(bin) == (8 * (inner + 5) * pow2((bin - 9) / 4 + 1)) as nat;
        assert(size_of_bin(bin) % 8 == 0) by (nonlinear_arith)
            requires size_of_bin(bin) == 8 * words;
    }
    reveal(u64_leading_zeros);
    if (size as int) < 512 {
        assert(check_bin(0, 512)) by (compute);
        result_bin(0, 512);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 1024 {
        assert(check_bin(512, 1024)) by (compute);
        result_bin(512, 1024);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 1536 {
        assert(check_bin(1024, 1536)) by (compute);
        result_bin(1024, 1536);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 2048 {
        assert(check_bin(1536, 2048)) by (compute);
        result_bin(1536, 2048);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 2560 {
        assert(check_bin(2048, 2560)) by (compute);
        result_bin(2048, 2560);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 3072 {
        assert(check_bin(2560, 3072)) by (compute);
        result_bin(2560, 3072);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 3584 {
        assert(check_bin(3072, 3584)) by (compute);
        result_bin(3072, 3584);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 4096 {
        assert(check_bin(3584, 4096)) by (compute);
        result_bin(3584, 4096);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 4608 {
        assert(check_bin(4096, 4608)) by (compute);
        result_bin(4096, 4608);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 5120 {
        assert(check_bin(4608, 5120)) by (compute);
        result_bin(4608, 5120);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 5632 {
        assert(check_bin(5120, 5632)) by (compute);
        result_bin(5120, 5632);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 6144 {
        assert(check_bin(5632, 6144)) by (compute);
        result_bin(5632, 6144);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 6656 {
        assert(check_bin(6144, 6656)) by (compute);
        result_bin(6144, 6656);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 7168 {
        assert(check_bin(6656, 7168)) by (compute);
        result_bin(6656, 7168);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 7680 {
        assert(check_bin(7168, 7680)) by (compute);
        result_bin(7168, 7680);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 8192 {
        assert(check_bin(7680, 8192)) by (compute);
        result_bin(7680, 8192);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 8704 {
        assert(check_bin(8192, 8704)) by (compute);
        result_bin(8192, 8704);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 9216 {
        assert(check_bin(8704, 9216)) by (compute);
        result_bin(8704, 9216);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 9728 {
        assert(check_bin(9216, 9728)) by (compute);
        result_bin(9216, 9728);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 10240 {
        assert(check_bin(9728, 10240)) by (compute);
        result_bin(9728, 10240);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 10752 {
        assert(check_bin(10240, 10752)) by (compute);
        result_bin(10240, 10752);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 11264 {
        assert(check_bin(10752, 11264)) by (compute);
        result_bin(10752, 11264);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 11776 {
        assert(check_bin(11264, 11776)) by (compute);
        result_bin(11264, 11776);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 12288 {
        assert(check_bin(11776, 12288)) by (compute);
        result_bin(11776, 12288);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 12800 {
        assert(check_bin(12288, 12800)) by (compute);
        result_bin(12288, 12800);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 13312 {
        assert(check_bin(12800, 13312)) by (compute);
        result_bin(12800, 13312);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 13824 {
        assert(check_bin(13312, 13824)) by (compute);
        result_bin(13312, 13824);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 14336 {
        assert(check_bin(13824, 14336)) by (compute);
        result_bin(13824, 14336);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 14848 {
        assert(check_bin(14336, 14848)) by (compute);
        result_bin(14336, 14848);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 15360 {
        assert(check_bin(14848, 15360)) by (compute);
        result_bin(14848, 15360);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 15872 {
        assert(check_bin(15360, 15872)) by (compute);
        result_bin(15360, 15872);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 16384 {
        assert(check_bin(15872, 16384)) by (compute);
        result_bin(15872, 16384);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 16896 {
        assert(check_bin(16384, 16896)) by (compute);
        result_bin(16384, 16896);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 17408 {
        assert(check_bin(16896, 17408)) by (compute);
        result_bin(16896, 17408);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 17920 {
        assert(check_bin(17408, 17920)) by (compute);
        result_bin(17408, 17920);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 18432 {
        assert(check_bin(17920, 18432)) by (compute);
        result_bin(17920, 18432);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 18944 {
        assert(check_bin(18432, 18944)) by (compute);
        result_bin(18432, 18944);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 19456 {
        assert(check_bin(18944, 19456)) by (compute);
        result_bin(18944, 19456);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 19968 {
        assert(check_bin(19456, 19968)) by (compute);
        result_bin(19456, 19968);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 20480 {
        assert(check_bin(19968, 20480)) by (compute);
        result_bin(19968, 20480);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 20992 {
        assert(check_bin(20480, 20992)) by (compute);
        result_bin(20480, 20992);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 21504 {
        assert(check_bin(20992, 21504)) by (compute);
        result_bin(20992, 21504);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 22016 {
        assert(check_bin(21504, 22016)) by (compute);
        result_bin(21504, 22016);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 22528 {
        assert(check_bin(22016, 22528)) by (compute);
        result_bin(22016, 22528);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 23040 {
        assert(check_bin(22528, 23040)) by (compute);
        result_bin(22528, 23040);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 23552 {
        assert(check_bin(23040, 23552)) by (compute);
        result_bin(23040, 23552);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 24064 {
        assert(check_bin(23552, 24064)) by (compute);
        result_bin(23552, 24064);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 24576 {
        assert(check_bin(24064, 24576)) by (compute);
        result_bin(24064, 24576);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 25088 {
        assert(check_bin(24576, 25088)) by (compute);
        result_bin(24576, 25088);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 25600 {
        assert(check_bin(25088, 25600)) by (compute);
        result_bin(25088, 25600);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 26112 {
        assert(check_bin(25600, 26112)) by (compute);
        result_bin(25600, 26112);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 26624 {
        assert(check_bin(26112, 26624)) by (compute);
        result_bin(26112, 26624);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 27136 {
        assert(check_bin(26624, 27136)) by (compute);
        result_bin(26624, 27136);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 27648 {
        assert(check_bin(27136, 27648)) by (compute);
        result_bin(27136, 27648);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 28160 {
        assert(check_bin(27648, 28160)) by (compute);
        result_bin(27648, 28160);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 28672 {
        assert(check_bin(28160, 28672)) by (compute);
        result_bin(28160, 28672);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 29184 {
        assert(check_bin(28672, 29184)) by (compute);
        result_bin(28672, 29184);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 29696 {
        assert(check_bin(29184, 29696)) by (compute);
        result_bin(29184, 29696);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 30208 {
        assert(check_bin(29696, 30208)) by (compute);
        result_bin(29696, 30208);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 30720 {
        assert(check_bin(30208, 30720)) by (compute);
        result_bin(30208, 30720);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 31232 {
        assert(check_bin(30720, 31232)) by (compute);
        result_bin(30720, 31232);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 31744 {
        assert(check_bin(31232, 31744)) by (compute);
        result_bin(31232, 31744);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 32256 {
        assert(check_bin(31744, 32256)) by (compute);
        result_bin(31744, 32256);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 32768 {
        assert(check_bin(32256, 32768)) by (compute);
        result_bin(32256, 32768);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 33280 {
        assert(check_bin(32768, 33280)) by (compute);
        result_bin(32768, 33280);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 33792 {
        assert(check_bin(33280, 33792)) by (compute);
        result_bin(33280, 33792);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 34304 {
        assert(check_bin(33792, 34304)) by (compute);
        result_bin(33792, 34304);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 34816 {
        assert(check_bin(34304, 34816)) by (compute);
        result_bin(34304, 34816);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 35328 {
        assert(check_bin(34816, 35328)) by (compute);
        result_bin(34816, 35328);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 35840 {
        assert(check_bin(35328, 35840)) by (compute);
        result_bin(35328, 35840);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 36352 {
        assert(check_bin(35840, 36352)) by (compute);
        result_bin(35840, 36352);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 36864 {
        assert(check_bin(36352, 36864)) by (compute);
        result_bin(36352, 36864);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 37376 {
        assert(check_bin(36864, 37376)) by (compute);
        result_bin(36864, 37376);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 37888 {
        assert(check_bin(37376, 37888)) by (compute);
        result_bin(37376, 37888);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 38400 {
        assert(check_bin(37888, 38400)) by (compute);
        result_bin(37888, 38400);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 38912 {
        assert(check_bin(38400, 38912)) by (compute);
        result_bin(38400, 38912);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 39424 {
        assert(check_bin(38912, 39424)) by (compute);
        result_bin(38912, 39424);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 39936 {
        assert(check_bin(39424, 39936)) by (compute);
        result_bin(39424, 39936);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 40448 {
        assert(check_bin(39936, 40448)) by (compute);
        result_bin(39936, 40448);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 40960 {
        assert(check_bin(40448, 40960)) by (compute);
        result_bin(40448, 40960);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 41472 {
        assert(check_bin(40960, 41472)) by (compute);
        result_bin(40960, 41472);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 41984 {
        assert(check_bin(41472, 41984)) by (compute);
        result_bin(41472, 41984);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 42496 {
        assert(check_bin(41984, 42496)) by (compute);
        result_bin(41984, 42496);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 43008 {
        assert(check_bin(42496, 43008)) by (compute);
        result_bin(42496, 43008);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 43520 {
        assert(check_bin(43008, 43520)) by (compute);
        result_bin(43008, 43520);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 44032 {
        assert(check_bin(43520, 44032)) by (compute);
        result_bin(43520, 44032);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 44544 {
        assert(check_bin(44032, 44544)) by (compute);
        result_bin(44032, 44544);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 45056 {
        assert(check_bin(44544, 45056)) by (compute);
        result_bin(44544, 45056);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 45568 {
        assert(check_bin(45056, 45568)) by (compute);
        result_bin(45056, 45568);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 46080 {
        assert(check_bin(45568, 46080)) by (compute);
        result_bin(45568, 46080);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 46592 {
        assert(check_bin(46080, 46592)) by (compute);
        result_bin(46080, 46592);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 47104 {
        assert(check_bin(46592, 47104)) by (compute);
        result_bin(46592, 47104);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 47616 {
        assert(check_bin(47104, 47616)) by (compute);
        result_bin(47104, 47616);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 48128 {
        assert(check_bin(47616, 48128)) by (compute);
        result_bin(47616, 48128);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 48640 {
        assert(check_bin(48128, 48640)) by (compute);
        result_bin(48128, 48640);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 49152 {
        assert(check_bin(48640, 49152)) by (compute);
        result_bin(48640, 49152);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 49664 {
        assert(check_bin(49152, 49664)) by (compute);
        result_bin(49152, 49664);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 50176 {
        assert(check_bin(49664, 50176)) by (compute);
        result_bin(49664, 50176);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 50688 {
        assert(check_bin(50176, 50688)) by (compute);
        result_bin(50176, 50688);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 51200 {
        assert(check_bin(50688, 51200)) by (compute);
        result_bin(50688, 51200);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 51712 {
        assert(check_bin(51200, 51712)) by (compute);
        result_bin(51200, 51712);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 52224 {
        assert(check_bin(51712, 52224)) by (compute);
        result_bin(51712, 52224);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 52736 {
        assert(check_bin(52224, 52736)) by (compute);
        result_bin(52224, 52736);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 53248 {
        assert(check_bin(52736, 53248)) by (compute);
        result_bin(52736, 53248);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 53760 {
        assert(check_bin(53248, 53760)) by (compute);
        result_bin(53248, 53760);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 54272 {
        assert(check_bin(53760, 54272)) by (compute);
        result_bin(53760, 54272);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 54784 {
        assert(check_bin(54272, 54784)) by (compute);
        result_bin(54272, 54784);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 55296 {
        assert(check_bin(54784, 55296)) by (compute);
        result_bin(54784, 55296);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 55808 {
        assert(check_bin(55296, 55808)) by (compute);
        result_bin(55296, 55808);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 56320 {
        assert(check_bin(55808, 56320)) by (compute);
        result_bin(55808, 56320);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 56832 {
        assert(check_bin(56320, 56832)) by (compute);
        result_bin(56320, 56832);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 57344 {
        assert(check_bin(56832, 57344)) by (compute);
        result_bin(56832, 57344);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 57856 {
        assert(check_bin(57344, 57856)) by (compute);
        result_bin(57344, 57856);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 58368 {
        assert(check_bin(57856, 58368)) by (compute);
        result_bin(57856, 58368);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 58880 {
        assert(check_bin(58368, 58880)) by (compute);
        result_bin(58368, 58880);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 59392 {
        assert(check_bin(58880, 59392)) by (compute);
        result_bin(58880, 59392);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 59904 {
        assert(check_bin(59392, 59904)) by (compute);
        result_bin(59392, 59904);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 60416 {
        assert(check_bin(59904, 60416)) by (compute);
        result_bin(59904, 60416);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 60928 {
        assert(check_bin(60416, 60928)) by (compute);
        result_bin(60416, 60928);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 61440 {
        assert(check_bin(60928, 61440)) by (compute);
        result_bin(60928, 61440);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 61952 {
        assert(check_bin(61440, 61952)) by (compute);
        result_bin(61440, 61952);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 62464 {
        assert(check_bin(61952, 62464)) by (compute);
        result_bin(61952, 62464);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 62976 {
        assert(check_bin(62464, 62976)) by (compute);
        result_bin(62464, 62976);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 63488 {
        assert(check_bin(62976, 63488)) by (compute);
        result_bin(62976, 63488);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 64000 {
        assert(check_bin(63488, 64000)) by (compute);
        result_bin(63488, 64000);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 64512 {
        assert(check_bin(64000, 64512)) by (compute);
        result_bin(64000, 64512);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 65024 {
        assert(check_bin(64512, 65024)) by (compute);
        result_bin(64512, 65024);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 65536 {
        assert(check_bin(65024, 65536)) by (compute);
        result_bin(65024, 65536);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 66048 {
        assert(check_bin(65536, 66048)) by (compute);
        result_bin(65536, 66048);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 66560 {
        assert(check_bin(66048, 66560)) by (compute);
        result_bin(66048, 66560);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 67072 {
        assert(check_bin(66560, 67072)) by (compute);
        result_bin(66560, 67072);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 67584 {
        assert(check_bin(67072, 67584)) by (compute);
        result_bin(67072, 67584);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 68096 {
        assert(check_bin(67584, 68096)) by (compute);
        result_bin(67584, 68096);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 68608 {
        assert(check_bin(68096, 68608)) by (compute);
        result_bin(68096, 68608);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 69120 {
        assert(check_bin(68608, 69120)) by (compute);
        result_bin(68608, 69120);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 69632 {
        assert(check_bin(69120, 69632)) by (compute);
        result_bin(69120, 69632);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 70144 {
        assert(check_bin(69632, 70144)) by (compute);
        result_bin(69632, 70144);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 70656 {
        assert(check_bin(70144, 70656)) by (compute);
        result_bin(70144, 70656);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 71168 {
        assert(check_bin(70656, 71168)) by (compute);
        result_bin(70656, 71168);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 71680 {
        assert(check_bin(71168, 71680)) by (compute);
        result_bin(71168, 71680);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 72192 {
        assert(check_bin(71680, 72192)) by (compute);
        result_bin(71680, 72192);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 72704 {
        assert(check_bin(72192, 72704)) by (compute);
        result_bin(72192, 72704);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 73216 {
        assert(check_bin(72704, 73216)) by (compute);
        result_bin(72704, 73216);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 73728 {
        assert(check_bin(73216, 73728)) by (compute);
        result_bin(73216, 73728);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 74240 {
        assert(check_bin(73728, 74240)) by (compute);
        result_bin(73728, 74240);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 74752 {
        assert(check_bin(74240, 74752)) by (compute);
        result_bin(74240, 74752);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 75264 {
        assert(check_bin(74752, 75264)) by (compute);
        result_bin(74752, 75264);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 75776 {
        assert(check_bin(75264, 75776)) by (compute);
        result_bin(75264, 75776);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 76288 {
        assert(check_bin(75776, 76288)) by (compute);
        result_bin(75776, 76288);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 76800 {
        assert(check_bin(76288, 76800)) by (compute);
        result_bin(76288, 76800);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 77312 {
        assert(check_bin(76800, 77312)) by (compute);
        result_bin(76800, 77312);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 77824 {
        assert(check_bin(77312, 77824)) by (compute);
        result_bin(77312, 77824);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 78336 {
        assert(check_bin(77824, 78336)) by (compute);
        result_bin(77824, 78336);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 78848 {
        assert(check_bin(78336, 78848)) by (compute);
        result_bin(78336, 78848);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 79360 {
        assert(check_bin(78848, 79360)) by (compute);
        result_bin(78848, 79360);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 79872 {
        assert(check_bin(79360, 79872)) by (compute);
        result_bin(79360, 79872);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 80384 {
        assert(check_bin(79872, 80384)) by (compute);
        result_bin(79872, 80384);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 80896 {
        assert(check_bin(80384, 80896)) by (compute);
        result_bin(80384, 80896);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 81408 {
        assert(check_bin(80896, 81408)) by (compute);
        result_bin(80896, 81408);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 81920 {
        assert(check_bin(81408, 81920)) by (compute);
        result_bin(81408, 81920);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 82432 {
        assert(check_bin(81920, 82432)) by (compute);
        result_bin(81920, 82432);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 82944 {
        assert(check_bin(82432, 82944)) by (compute);
        result_bin(82432, 82944);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 83456 {
        assert(check_bin(82944, 83456)) by (compute);
        result_bin(82944, 83456);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 83968 {
        assert(check_bin(83456, 83968)) by (compute);
        result_bin(83456, 83968);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 84480 {
        assert(check_bin(83968, 84480)) by (compute);
        result_bin(83968, 84480);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 84992 {
        assert(check_bin(84480, 84992)) by (compute);
        result_bin(84480, 84992);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 85504 {
        assert(check_bin(84992, 85504)) by (compute);
        result_bin(84992, 85504);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 86016 {
        assert(check_bin(85504, 86016)) by (compute);
        result_bin(85504, 86016);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 86528 {
        assert(check_bin(86016, 86528)) by (compute);
        result_bin(86016, 86528);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 87040 {
        assert(check_bin(86528, 87040)) by (compute);
        result_bin(86528, 87040);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 87552 {
        assert(check_bin(87040, 87552)) by (compute);
        result_bin(87040, 87552);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 88064 {
        assert(check_bin(87552, 88064)) by (compute);
        result_bin(87552, 88064);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 88576 {
        assert(check_bin(88064, 88576)) by (compute);
        result_bin(88064, 88576);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 89088 {
        assert(check_bin(88576, 89088)) by (compute);
        result_bin(88576, 89088);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 89600 {
        assert(check_bin(89088, 89600)) by (compute);
        result_bin(89088, 89600);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 90112 {
        assert(check_bin(89600, 90112)) by (compute);
        result_bin(89600, 90112);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 90624 {
        assert(check_bin(90112, 90624)) by (compute);
        result_bin(90112, 90624);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 91136 {
        assert(check_bin(90624, 91136)) by (compute);
        result_bin(90624, 91136);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 91648 {
        assert(check_bin(91136, 91648)) by (compute);
        result_bin(91136, 91648);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 92160 {
        assert(check_bin(91648, 92160)) by (compute);
        result_bin(91648, 92160);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 92672 {
        assert(check_bin(92160, 92672)) by (compute);
        result_bin(92160, 92672);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 93184 {
        assert(check_bin(92672, 93184)) by (compute);
        result_bin(92672, 93184);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 93696 {
        assert(check_bin(93184, 93696)) by (compute);
        result_bin(93184, 93696);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 94208 {
        assert(check_bin(93696, 94208)) by (compute);
        result_bin(93696, 94208);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 94720 {
        assert(check_bin(94208, 94720)) by (compute);
        result_bin(94208, 94720);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 95232 {
        assert(check_bin(94720, 95232)) by (compute);
        result_bin(94720, 95232);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 95744 {
        assert(check_bin(95232, 95744)) by (compute);
        result_bin(95232, 95744);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 96256 {
        assert(check_bin(95744, 96256)) by (compute);
        result_bin(95744, 96256);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 96768 {
        assert(check_bin(96256, 96768)) by (compute);
        result_bin(96256, 96768);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 97280 {
        assert(check_bin(96768, 97280)) by (compute);
        result_bin(96768, 97280);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 97792 {
        assert(check_bin(97280, 97792)) by (compute);
        result_bin(97280, 97792);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 98304 {
        assert(check_bin(97792, 98304)) by (compute);
        result_bin(97792, 98304);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 98816 {
        assert(check_bin(98304, 98816)) by (compute);
        result_bin(98304, 98816);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 99328 {
        assert(check_bin(98816, 99328)) by (compute);
        result_bin(98816, 99328);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 99840 {
        assert(check_bin(99328, 99840)) by (compute);
        result_bin(99328, 99840);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 100352 {
        assert(check_bin(99840, 100352)) by (compute);
        result_bin(99840, 100352);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 100864 {
        assert(check_bin(100352, 100864)) by (compute);
        result_bin(100352, 100864);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 101376 {
        assert(check_bin(100864, 101376)) by (compute);
        result_bin(100864, 101376);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 101888 {
        assert(check_bin(101376, 101888)) by (compute);
        result_bin(101376, 101888);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 102400 {
        assert(check_bin(101888, 102400)) by (compute);
        result_bin(101888, 102400);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 102912 {
        assert(check_bin(102400, 102912)) by (compute);
        result_bin(102400, 102912);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 103424 {
        assert(check_bin(102912, 103424)) by (compute);
        result_bin(102912, 103424);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 103936 {
        assert(check_bin(103424, 103936)) by (compute);
        result_bin(103424, 103936);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 104448 {
        assert(check_bin(103936, 104448)) by (compute);
        result_bin(103936, 104448);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 104960 {
        assert(check_bin(104448, 104960)) by (compute);
        result_bin(104448, 104960);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 105472 {
        assert(check_bin(104960, 105472)) by (compute);
        result_bin(104960, 105472);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 105984 {
        assert(check_bin(105472, 105984)) by (compute);
        result_bin(105472, 105984);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 106496 {
        assert(check_bin(105984, 106496)) by (compute);
        result_bin(105984, 106496);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 107008 {
        assert(check_bin(106496, 107008)) by (compute);
        result_bin(106496, 107008);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 107520 {
        assert(check_bin(107008, 107520)) by (compute);
        result_bin(107008, 107520);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 108032 {
        assert(check_bin(107520, 108032)) by (compute);
        result_bin(107520, 108032);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 108544 {
        assert(check_bin(108032, 108544)) by (compute);
        result_bin(108032, 108544);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 109056 {
        assert(check_bin(108544, 109056)) by (compute);
        result_bin(108544, 109056);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 109568 {
        assert(check_bin(109056, 109568)) by (compute);
        result_bin(109056, 109568);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 110080 {
        assert(check_bin(109568, 110080)) by (compute);
        result_bin(109568, 110080);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 110592 {
        assert(check_bin(110080, 110592)) by (compute);
        result_bin(110080, 110592);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 111104 {
        assert(check_bin(110592, 111104)) by (compute);
        result_bin(110592, 111104);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 111616 {
        assert(check_bin(111104, 111616)) by (compute);
        result_bin(111104, 111616);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 112128 {
        assert(check_bin(111616, 112128)) by (compute);
        result_bin(111616, 112128);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 112640 {
        assert(check_bin(112128, 112640)) by (compute);
        result_bin(112128, 112640);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 113152 {
        assert(check_bin(112640, 113152)) by (compute);
        result_bin(112640, 113152);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 113664 {
        assert(check_bin(113152, 113664)) by (compute);
        result_bin(113152, 113664);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 114176 {
        assert(check_bin(113664, 114176)) by (compute);
        result_bin(113664, 114176);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 114688 {
        assert(check_bin(114176, 114688)) by (compute);
        result_bin(114176, 114688);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 115200 {
        assert(check_bin(114688, 115200)) by (compute);
        result_bin(114688, 115200);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 115712 {
        assert(check_bin(115200, 115712)) by (compute);
        result_bin(115200, 115712);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 116224 {
        assert(check_bin(115712, 116224)) by (compute);
        result_bin(115712, 116224);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 116736 {
        assert(check_bin(116224, 116736)) by (compute);
        result_bin(116224, 116736);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 117248 {
        assert(check_bin(116736, 117248)) by (compute);
        result_bin(116736, 117248);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 117760 {
        assert(check_bin(117248, 117760)) by (compute);
        result_bin(117248, 117760);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 118272 {
        assert(check_bin(117760, 118272)) by (compute);
        result_bin(117760, 118272);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 118784 {
        assert(check_bin(118272, 118784)) by (compute);
        result_bin(118272, 118784);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 119296 {
        assert(check_bin(118784, 119296)) by (compute);
        result_bin(118784, 119296);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 119808 {
        assert(check_bin(119296, 119808)) by (compute);
        result_bin(119296, 119808);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 120320 {
        assert(check_bin(119808, 120320)) by (compute);
        result_bin(119808, 120320);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 120832 {
        assert(check_bin(120320, 120832)) by (compute);
        result_bin(120320, 120832);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 121344 {
        assert(check_bin(120832, 121344)) by (compute);
        result_bin(120832, 121344);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 121856 {
        assert(check_bin(121344, 121856)) by (compute);
        result_bin(121344, 121856);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 122368 {
        assert(check_bin(121856, 122368)) by (compute);
        result_bin(121856, 122368);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 122880 {
        assert(check_bin(122368, 122880)) by (compute);
        result_bin(122368, 122880);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 123392 {
        assert(check_bin(122880, 123392)) by (compute);
        result_bin(122880, 123392);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 123904 {
        assert(check_bin(123392, 123904)) by (compute);
        result_bin(123392, 123904);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 124416 {
        assert(check_bin(123904, 124416)) by (compute);
        result_bin(123904, 124416);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 124928 {
        assert(check_bin(124416, 124928)) by (compute);
        result_bin(124416, 124928);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 125440 {
        assert(check_bin(124928, 125440)) by (compute);
        result_bin(124928, 125440);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 125952 {
        assert(check_bin(125440, 125952)) by (compute);
        result_bin(125440, 125952);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 126464 {
        assert(check_bin(125952, 126464)) by (compute);
        result_bin(125952, 126464);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 126976 {
        assert(check_bin(126464, 126976)) by (compute);
        result_bin(126464, 126976);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 127488 {
        assert(check_bin(126976, 127488)) by (compute);
        result_bin(126976, 127488);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 128000 {
        assert(check_bin(127488, 128000)) by (compute);
        result_bin(127488, 128000);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 128512 {
        assert(check_bin(128000, 128512)) by (compute);
        result_bin(128000, 128512);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 129024 {
        assert(check_bin(128512, 129024)) by (compute);
        result_bin(128512, 129024);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 129536 {
        assert(check_bin(129024, 129536)) by (compute);
        result_bin(129024, 129536);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 130048 {
        assert(check_bin(129536, 130048)) by (compute);
        result_bin(129536, 130048);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 130560 {
        assert(check_bin(130048, 130560)) by (compute);
        result_bin(130048, 130560);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 131072 {
        assert(check_bin(130560, 131072)) by (compute);
        result_bin(130560, 131072);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
    else if (size as int) < 131080 {
        assert(check_bin(131072, 131080)) by (compute);
        result_bin(131072, 131080);
        assert(id(size as int));
        assert(property_bin(size as int));
    }
}
}
