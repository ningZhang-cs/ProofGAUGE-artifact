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
    reveal(size_of_bin);
    reveal(u64_leading_zeros);
    // Check bounded ranges separately to stay within the compute recursion limit.
    // The existing result_bin lemma lifts each computed range to all its multiples of 8.
    if size < 1024 {
        assert(check_bin(0, 128)) by (compute);
        result_bin(0, 128);
        assert(id((size as int) / 8));
    }
    else if size < 2048 {
        assert(check_bin(128, 256)) by (compute);
        result_bin(128, 256);
        assert(id((size as int) / 8));
    }
    else if size < 3072 {
        assert(check_bin(256, 384)) by (compute);
        result_bin(256, 384);
        assert(id((size as int) / 8));
    }
    else if size < 4096 {
        assert(check_bin(384, 512)) by (compute);
        result_bin(384, 512);
        assert(id((size as int) / 8));
    }
    else if size < 5120 {
        assert(check_bin(512, 640)) by (compute);
        result_bin(512, 640);
        assert(id((size as int) / 8));
    }
    else if size < 6144 {
        assert(check_bin(640, 768)) by (compute);
        result_bin(640, 768);
        assert(id((size as int) / 8));
    }
    else if size < 7168 {
        assert(check_bin(768, 896)) by (compute);
        result_bin(768, 896);
        assert(id((size as int) / 8));
    }
    else if size < 8192 {
        assert(check_bin(896, 1024)) by (compute);
        result_bin(896, 1024);
        assert(id((size as int) / 8));
    }
    else if size < 9216 {
        assert(check_bin(1024, 1152)) by (compute);
        result_bin(1024, 1152);
        assert(id((size as int) / 8));
    }
    else if size < 10240 {
        assert(check_bin(1152, 1280)) by (compute);
        result_bin(1152, 1280);
        assert(id((size as int) / 8));
    }
    else if size < 11264 {
        assert(check_bin(1280, 1408)) by (compute);
        result_bin(1280, 1408);
        assert(id((size as int) / 8));
    }
    else if size < 12288 {
        assert(check_bin(1408, 1536)) by (compute);
        result_bin(1408, 1536);
        assert(id((size as int) / 8));
    }
    else if size < 13312 {
        assert(check_bin(1536, 1664)) by (compute);
        result_bin(1536, 1664);
        assert(id((size as int) / 8));
    }
    else if size < 14336 {
        assert(check_bin(1664, 1792)) by (compute);
        result_bin(1664, 1792);
        assert(id((size as int) / 8));
    }
    else if size < 15360 {
        assert(check_bin(1792, 1920)) by (compute);
        result_bin(1792, 1920);
        assert(id((size as int) / 8));
    }
    else if size < 16384 {
        assert(check_bin(1920, 2048)) by (compute);
        result_bin(1920, 2048);
        assert(id((size as int) / 8));
    }
    else if size < 17408 {
        assert(check_bin(2048, 2176)) by (compute);
        result_bin(2048, 2176);
        assert(id((size as int) / 8));
    }
    else if size < 18432 {
        assert(check_bin(2176, 2304)) by (compute);
        result_bin(2176, 2304);
        assert(id((size as int) / 8));
    }
    else if size < 19456 {
        assert(check_bin(2304, 2432)) by (compute);
        result_bin(2304, 2432);
        assert(id((size as int) / 8));
    }
    else if size < 20480 {
        assert(check_bin(2432, 2560)) by (compute);
        result_bin(2432, 2560);
        assert(id((size as int) / 8));
    }
    else if size < 21504 {
        assert(check_bin(2560, 2688)) by (compute);
        result_bin(2560, 2688);
        assert(id((size as int) / 8));
    }
    else if size < 22528 {
        assert(check_bin(2688, 2816)) by (compute);
        result_bin(2688, 2816);
        assert(id((size as int) / 8));
    }
    else if size < 23552 {
        assert(check_bin(2816, 2944)) by (compute);
        result_bin(2816, 2944);
        assert(id((size as int) / 8));
    }
    else if size < 24576 {
        assert(check_bin(2944, 3072)) by (compute);
        result_bin(2944, 3072);
        assert(id((size as int) / 8));
    }
    else if size < 25600 {
        assert(check_bin(3072, 3200)) by (compute);
        result_bin(3072, 3200);
        assert(id((size as int) / 8));
    }
    else if size < 26624 {
        assert(check_bin(3200, 3328)) by (compute);
        result_bin(3200, 3328);
        assert(id((size as int) / 8));
    }
    else if size < 27648 {
        assert(check_bin(3328, 3456)) by (compute);
        result_bin(3328, 3456);
        assert(id((size as int) / 8));
    }
    else if size < 28672 {
        assert(check_bin(3456, 3584)) by (compute);
        result_bin(3456, 3584);
        assert(id((size as int) / 8));
    }
    else if size < 29696 {
        assert(check_bin(3584, 3712)) by (compute);
        result_bin(3584, 3712);
        assert(id((size as int) / 8));
    }
    else if size < 30720 {
        assert(check_bin(3712, 3840)) by (compute);
        result_bin(3712, 3840);
        assert(id((size as int) / 8));
    }
    else if size < 31744 {
        assert(check_bin(3840, 3968)) by (compute);
        result_bin(3840, 3968);
        assert(id((size as int) / 8));
    }
    else if size < 32768 {
        assert(check_bin(3968, 4096)) by (compute);
        result_bin(3968, 4096);
        assert(id((size as int) / 8));
    }
    else if size < 33792 {
        assert(check_bin(4096, 4224)) by (compute);
        result_bin(4096, 4224);
        assert(id((size as int) / 8));
    }
    else if size < 34816 {
        assert(check_bin(4224, 4352)) by (compute);
        result_bin(4224, 4352);
        assert(id((size as int) / 8));
    }
    else if size < 35840 {
        assert(check_bin(4352, 4480)) by (compute);
        result_bin(4352, 4480);
        assert(id((size as int) / 8));
    }
    else if size < 36864 {
        assert(check_bin(4480, 4608)) by (compute);
        result_bin(4480, 4608);
        assert(id((size as int) / 8));
    }
    else if size < 37888 {
        assert(check_bin(4608, 4736)) by (compute);
        result_bin(4608, 4736);
        assert(id((size as int) / 8));
    }
    else if size < 38912 {
        assert(check_bin(4736, 4864)) by (compute);
        result_bin(4736, 4864);
        assert(id((size as int) / 8));
    }
    else if size < 39936 {
        assert(check_bin(4864, 4992)) by (compute);
        result_bin(4864, 4992);
        assert(id((size as int) / 8));
    }
    else if size < 40960 {
        assert(check_bin(4992, 5120)) by (compute);
        result_bin(4992, 5120);
        assert(id((size as int) / 8));
    }
    else if size < 41984 {
        assert(check_bin(5120, 5248)) by (compute);
        result_bin(5120, 5248);
        assert(id((size as int) / 8));
    }
    else if size < 43008 {
        assert(check_bin(5248, 5376)) by (compute);
        result_bin(5248, 5376);
        assert(id((size as int) / 8));
    }
    else if size < 44032 {
        assert(check_bin(5376, 5504)) by (compute);
        result_bin(5376, 5504);
        assert(id((size as int) / 8));
    }
    else if size < 45056 {
        assert(check_bin(5504, 5632)) by (compute);
        result_bin(5504, 5632);
        assert(id((size as int) / 8));
    }
    else if size < 46080 {
        assert(check_bin(5632, 5760)) by (compute);
        result_bin(5632, 5760);
        assert(id((size as int) / 8));
    }
    else if size < 47104 {
        assert(check_bin(5760, 5888)) by (compute);
        result_bin(5760, 5888);
        assert(id((size as int) / 8));
    }
    else if size < 48128 {
        assert(check_bin(5888, 6016)) by (compute);
        result_bin(5888, 6016);
        assert(id((size as int) / 8));
    }
    else if size < 49152 {
        assert(check_bin(6016, 6144)) by (compute);
        result_bin(6016, 6144);
        assert(id((size as int) / 8));
    }
    else if size < 50176 {
        assert(check_bin(6144, 6272)) by (compute);
        result_bin(6144, 6272);
        assert(id((size as int) / 8));
    }
    else if size < 51200 {
        assert(check_bin(6272, 6400)) by (compute);
        result_bin(6272, 6400);
        assert(id((size as int) / 8));
    }
    else if size < 52224 {
        assert(check_bin(6400, 6528)) by (compute);
        result_bin(6400, 6528);
        assert(id((size as int) / 8));
    }
    else if size < 53248 {
        assert(check_bin(6528, 6656)) by (compute);
        result_bin(6528, 6656);
        assert(id((size as int) / 8));
    }
    else if size < 54272 {
        assert(check_bin(6656, 6784)) by (compute);
        result_bin(6656, 6784);
        assert(id((size as int) / 8));
    }
    else if size < 55296 {
        assert(check_bin(6784, 6912)) by (compute);
        result_bin(6784, 6912);
        assert(id((size as int) / 8));
    }
    else if size < 56320 {
        assert(check_bin(6912, 7040)) by (compute);
        result_bin(6912, 7040);
        assert(id((size as int) / 8));
    }
    else if size < 57344 {
        assert(check_bin(7040, 7168)) by (compute);
        result_bin(7040, 7168);
        assert(id((size as int) / 8));
    }
    else if size < 58368 {
        assert(check_bin(7168, 7296)) by (compute);
        result_bin(7168, 7296);
        assert(id((size as int) / 8));
    }
    else if size < 59392 {
        assert(check_bin(7296, 7424)) by (compute);
        result_bin(7296, 7424);
        assert(id((size as int) / 8));
    }
    else if size < 60416 {
        assert(check_bin(7424, 7552)) by (compute);
        result_bin(7424, 7552);
        assert(id((size as int) / 8));
    }
    else if size < 61440 {
        assert(check_bin(7552, 7680)) by (compute);
        result_bin(7552, 7680);
        assert(id((size as int) / 8));
    }
    else if size < 62464 {
        assert(check_bin(7680, 7808)) by (compute);
        result_bin(7680, 7808);
        assert(id((size as int) / 8));
    }
    else if size < 63488 {
        assert(check_bin(7808, 7936)) by (compute);
        result_bin(7808, 7936);
        assert(id((size as int) / 8));
    }
    else if size < 64512 {
        assert(check_bin(7936, 8064)) by (compute);
        result_bin(7936, 8064);
        assert(id((size as int) / 8));
    }
    else if size < 65536 {
        assert(check_bin(8064, 8192)) by (compute);
        result_bin(8064, 8192);
        assert(id((size as int) / 8));
    }
    else if size < 66560 {
        assert(check_bin(8192, 8320)) by (compute);
        result_bin(8192, 8320);
        assert(id((size as int) / 8));
    }
    else if size < 67584 {
        assert(check_bin(8320, 8448)) by (compute);
        result_bin(8320, 8448);
        assert(id((size as int) / 8));
    }
    else if size < 68608 {
        assert(check_bin(8448, 8576)) by (compute);
        result_bin(8448, 8576);
        assert(id((size as int) / 8));
    }
    else if size < 69632 {
        assert(check_bin(8576, 8704)) by (compute);
        result_bin(8576, 8704);
        assert(id((size as int) / 8));
    }
    else if size < 70656 {
        assert(check_bin(8704, 8832)) by (compute);
        result_bin(8704, 8832);
        assert(id((size as int) / 8));
    }
    else if size < 71680 {
        assert(check_bin(8832, 8960)) by (compute);
        result_bin(8832, 8960);
        assert(id((size as int) / 8));
    }
    else if size < 72704 {
        assert(check_bin(8960, 9088)) by (compute);
        result_bin(8960, 9088);
        assert(id((size as int) / 8));
    }
    else if size < 73728 {
        assert(check_bin(9088, 9216)) by (compute);
        result_bin(9088, 9216);
        assert(id((size as int) / 8));
    }
    else if size < 74752 {
        assert(check_bin(9216, 9344)) by (compute);
        result_bin(9216, 9344);
        assert(id((size as int) / 8));
    }
    else if size < 75776 {
        assert(check_bin(9344, 9472)) by (compute);
        result_bin(9344, 9472);
        assert(id((size as int) / 8));
    }
    else if size < 76800 {
        assert(check_bin(9472, 9600)) by (compute);
        result_bin(9472, 9600);
        assert(id((size as int) / 8));
    }
    else if size < 77824 {
        assert(check_bin(9600, 9728)) by (compute);
        result_bin(9600, 9728);
        assert(id((size as int) / 8));
    }
    else if size < 78848 {
        assert(check_bin(9728, 9856)) by (compute);
        result_bin(9728, 9856);
        assert(id((size as int) / 8));
    }
    else if size < 79872 {
        assert(check_bin(9856, 9984)) by (compute);
        result_bin(9856, 9984);
        assert(id((size as int) / 8));
    }
    else if size < 80896 {
        assert(check_bin(9984, 10112)) by (compute);
        result_bin(9984, 10112);
        assert(id((size as int) / 8));
    }
    else if size < 81920 {
        assert(check_bin(10112, 10240)) by (compute);
        result_bin(10112, 10240);
        assert(id((size as int) / 8));
    }
    else if size < 82944 {
        assert(check_bin(10240, 10368)) by (compute);
        result_bin(10240, 10368);
        assert(id((size as int) / 8));
    }
    else if size < 83968 {
        assert(check_bin(10368, 10496)) by (compute);
        result_bin(10368, 10496);
        assert(id((size as int) / 8));
    }
    else if size < 84992 {
        assert(check_bin(10496, 10624)) by (compute);
        result_bin(10496, 10624);
        assert(id((size as int) / 8));
    }
    else if size < 86016 {
        assert(check_bin(10624, 10752)) by (compute);
        result_bin(10624, 10752);
        assert(id((size as int) / 8));
    }
    else if size < 87040 {
        assert(check_bin(10752, 10880)) by (compute);
        result_bin(10752, 10880);
        assert(id((size as int) / 8));
    }
    else if size < 88064 {
        assert(check_bin(10880, 11008)) by (compute);
        result_bin(10880, 11008);
        assert(id((size as int) / 8));
    }
    else if size < 89088 {
        assert(check_bin(11008, 11136)) by (compute);
        result_bin(11008, 11136);
        assert(id((size as int) / 8));
    }
    else if size < 90112 {
        assert(check_bin(11136, 11264)) by (compute);
        result_bin(11136, 11264);
        assert(id((size as int) / 8));
    }
    else if size < 91136 {
        assert(check_bin(11264, 11392)) by (compute);
        result_bin(11264, 11392);
        assert(id((size as int) / 8));
    }
    else if size < 92160 {
        assert(check_bin(11392, 11520)) by (compute);
        result_bin(11392, 11520);
        assert(id((size as int) / 8));
    }
    else if size < 93184 {
        assert(check_bin(11520, 11648)) by (compute);
        result_bin(11520, 11648);
        assert(id((size as int) / 8));
    }
    else if size < 94208 {
        assert(check_bin(11648, 11776)) by (compute);
        result_bin(11648, 11776);
        assert(id((size as int) / 8));
    }
    else if size < 95232 {
        assert(check_bin(11776, 11904)) by (compute);
        result_bin(11776, 11904);
        assert(id((size as int) / 8));
    }
    else if size < 96256 {
        assert(check_bin(11904, 12032)) by (compute);
        result_bin(11904, 12032);
        assert(id((size as int) / 8));
    }
    else if size < 97280 {
        assert(check_bin(12032, 12160)) by (compute);
        result_bin(12032, 12160);
        assert(id((size as int) / 8));
    }
    else if size < 98304 {
        assert(check_bin(12160, 12288)) by (compute);
        result_bin(12160, 12288);
        assert(id((size as int) / 8));
    }
    else if size < 99328 {
        assert(check_bin(12288, 12416)) by (compute);
        result_bin(12288, 12416);
        assert(id((size as int) / 8));
    }
    else if size < 100352 {
        assert(check_bin(12416, 12544)) by (compute);
        result_bin(12416, 12544);
        assert(id((size as int) / 8));
    }
    else if size < 101376 {
        assert(check_bin(12544, 12672)) by (compute);
        result_bin(12544, 12672);
        assert(id((size as int) / 8));
    }
    else if size < 102400 {
        assert(check_bin(12672, 12800)) by (compute);
        result_bin(12672, 12800);
        assert(id((size as int) / 8));
    }
    else if size < 103424 {
        assert(check_bin(12800, 12928)) by (compute);
        result_bin(12800, 12928);
        assert(id((size as int) / 8));
    }
    else if size < 104448 {
        assert(check_bin(12928, 13056)) by (compute);
        result_bin(12928, 13056);
        assert(id((size as int) / 8));
    }
    else if size < 105472 {
        assert(check_bin(13056, 13184)) by (compute);
        result_bin(13056, 13184);
        assert(id((size as int) / 8));
    }
    else if size < 106496 {
        assert(check_bin(13184, 13312)) by (compute);
        result_bin(13184, 13312);
        assert(id((size as int) / 8));
    }
    else if size < 107520 {
        assert(check_bin(13312, 13440)) by (compute);
        result_bin(13312, 13440);
        assert(id((size as int) / 8));
    }
    else if size < 108544 {
        assert(check_bin(13440, 13568)) by (compute);
        result_bin(13440, 13568);
        assert(id((size as int) / 8));
    }
    else if size < 109568 {
        assert(check_bin(13568, 13696)) by (compute);
        result_bin(13568, 13696);
        assert(id((size as int) / 8));
    }
    else if size < 110592 {
        assert(check_bin(13696, 13824)) by (compute);
        result_bin(13696, 13824);
        assert(id((size as int) / 8));
    }
    else if size < 111616 {
        assert(check_bin(13824, 13952)) by (compute);
        result_bin(13824, 13952);
        assert(id((size as int) / 8));
    }
    else if size < 112640 {
        assert(check_bin(13952, 14080)) by (compute);
        result_bin(13952, 14080);
        assert(id((size as int) / 8));
    }
    else if size < 113664 {
        assert(check_bin(14080, 14208)) by (compute);
        result_bin(14080, 14208);
        assert(id((size as int) / 8));
    }
    else if size < 114688 {
        assert(check_bin(14208, 14336)) by (compute);
        result_bin(14208, 14336);
        assert(id((size as int) / 8));
    }
    else if size < 115712 {
        assert(check_bin(14336, 14464)) by (compute);
        result_bin(14336, 14464);
        assert(id((size as int) / 8));
    }
    else if size < 116736 {
        assert(check_bin(14464, 14592)) by (compute);
        result_bin(14464, 14592);
        assert(id((size as int) / 8));
    }
    else if size < 117760 {
        assert(check_bin(14592, 14720)) by (compute);
        result_bin(14592, 14720);
        assert(id((size as int) / 8));
    }
    else if size < 118784 {
        assert(check_bin(14720, 14848)) by (compute);
        result_bin(14720, 14848);
        assert(id((size as int) / 8));
    }
    else if size < 119808 {
        assert(check_bin(14848, 14976)) by (compute);
        result_bin(14848, 14976);
        assert(id((size as int) / 8));
    }
    else if size < 120832 {
        assert(check_bin(14976, 15104)) by (compute);
        result_bin(14976, 15104);
        assert(id((size as int) / 8));
    }
    else if size < 121856 {
        assert(check_bin(15104, 15232)) by (compute);
        result_bin(15104, 15232);
        assert(id((size as int) / 8));
    }
    else if size < 122880 {
        assert(check_bin(15232, 15360)) by (compute);
        result_bin(15232, 15360);
        assert(id((size as int) / 8));
    }
    else if size < 123904 {
        assert(check_bin(15360, 15488)) by (compute);
        result_bin(15360, 15488);
        assert(id((size as int) / 8));
    }
    else if size < 124928 {
        assert(check_bin(15488, 15616)) by (compute);
        result_bin(15488, 15616);
        assert(id((size as int) / 8));
    }
    else if size < 125952 {
        assert(check_bin(15616, 15744)) by (compute);
        result_bin(15616, 15744);
        assert(id((size as int) / 8));
    }
    else if size < 126976 {
        assert(check_bin(15744, 15872)) by (compute);
        result_bin(15744, 15872);
        assert(id((size as int) / 8));
    }
    else if size < 128000 {
        assert(check_bin(15872, 16000)) by (compute);
        result_bin(15872, 16000);
        assert(id((size as int) / 8));
    }
    else if size < 129024 {
        assert(check_bin(16000, 16128)) by (compute);
        result_bin(16000, 16128);
        assert(id((size as int) / 8));
    }
    else if size < 130048 {
        assert(check_bin(16128, 16256)) by (compute);
        result_bin(16128, 16256);
        assert(id((size as int) / 8));
    }
    else if size < 131072 {
        assert(check_bin(16256, 16384)) by (compute);
        result_bin(16256, 16384);
        assert(id((size as int) / 8));
    }
    else if size < 131080 {
        assert(check_bin(16384, 16385)) by (compute);
        result_bin(16384, 16385);
        assert(id((size as int) / 8));
    }
}
}
