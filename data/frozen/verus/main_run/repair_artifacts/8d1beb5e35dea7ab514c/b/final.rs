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
    if (size as int) < 512 {
        assert(check_bin(0, 64)) by (compute);
        result_bin(0, 64);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 1024 {
        assert(check_bin(64, 128)) by (compute);
        result_bin(64, 128);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 1536 {
        assert(check_bin(128, 192)) by (compute);
        result_bin(128, 192);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 2048 {
        assert(check_bin(192, 256)) by (compute);
        result_bin(192, 256);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 2560 {
        assert(check_bin(256, 320)) by (compute);
        result_bin(256, 320);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 3072 {
        assert(check_bin(320, 384)) by (compute);
        result_bin(320, 384);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 3584 {
        assert(check_bin(384, 448)) by (compute);
        result_bin(384, 448);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 4096 {
        assert(check_bin(448, 512)) by (compute);
        result_bin(448, 512);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 4608 {
        assert(check_bin(512, 576)) by (compute);
        result_bin(512, 576);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 5120 {
        assert(check_bin(576, 640)) by (compute);
        result_bin(576, 640);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 5632 {
        assert(check_bin(640, 704)) by (compute);
        result_bin(640, 704);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 6144 {
        assert(check_bin(704, 768)) by (compute);
        result_bin(704, 768);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 6656 {
        assert(check_bin(768, 832)) by (compute);
        result_bin(768, 832);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 7168 {
        assert(check_bin(832, 896)) by (compute);
        result_bin(832, 896);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 7680 {
        assert(check_bin(896, 960)) by (compute);
        result_bin(896, 960);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 8192 {
        assert(check_bin(960, 1024)) by (compute);
        result_bin(960, 1024);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 8704 {
        assert(check_bin(1024, 1088)) by (compute);
        result_bin(1024, 1088);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 9216 {
        assert(check_bin(1088, 1152)) by (compute);
        result_bin(1088, 1152);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 9728 {
        assert(check_bin(1152, 1216)) by (compute);
        result_bin(1152, 1216);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 10240 {
        assert(check_bin(1216, 1280)) by (compute);
        result_bin(1216, 1280);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 10752 {
        assert(check_bin(1280, 1344)) by (compute);
        result_bin(1280, 1344);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 11264 {
        assert(check_bin(1344, 1408)) by (compute);
        result_bin(1344, 1408);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 11776 {
        assert(check_bin(1408, 1472)) by (compute);
        result_bin(1408, 1472);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 12288 {
        assert(check_bin(1472, 1536)) by (compute);
        result_bin(1472, 1536);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 12800 {
        assert(check_bin(1536, 1600)) by (compute);
        result_bin(1536, 1600);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 13312 {
        assert(check_bin(1600, 1664)) by (compute);
        result_bin(1600, 1664);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 13824 {
        assert(check_bin(1664, 1728)) by (compute);
        result_bin(1664, 1728);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 14336 {
        assert(check_bin(1728, 1792)) by (compute);
        result_bin(1728, 1792);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 14848 {
        assert(check_bin(1792, 1856)) by (compute);
        result_bin(1792, 1856);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 15360 {
        assert(check_bin(1856, 1920)) by (compute);
        result_bin(1856, 1920);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 15872 {
        assert(check_bin(1920, 1984)) by (compute);
        result_bin(1920, 1984);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 16384 {
        assert(check_bin(1984, 2048)) by (compute);
        result_bin(1984, 2048);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 16896 {
        assert(check_bin(2048, 2112)) by (compute);
        result_bin(2048, 2112);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 17408 {
        assert(check_bin(2112, 2176)) by (compute);
        result_bin(2112, 2176);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 17920 {
        assert(check_bin(2176, 2240)) by (compute);
        result_bin(2176, 2240);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 18432 {
        assert(check_bin(2240, 2304)) by (compute);
        result_bin(2240, 2304);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 18944 {
        assert(check_bin(2304, 2368)) by (compute);
        result_bin(2304, 2368);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 19456 {
        assert(check_bin(2368, 2432)) by (compute);
        result_bin(2368, 2432);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 19968 {
        assert(check_bin(2432, 2496)) by (compute);
        result_bin(2432, 2496);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 20480 {
        assert(check_bin(2496, 2560)) by (compute);
        result_bin(2496, 2560);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 20992 {
        assert(check_bin(2560, 2624)) by (compute);
        result_bin(2560, 2624);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 21504 {
        assert(check_bin(2624, 2688)) by (compute);
        result_bin(2624, 2688);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 22016 {
        assert(check_bin(2688, 2752)) by (compute);
        result_bin(2688, 2752);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 22528 {
        assert(check_bin(2752, 2816)) by (compute);
        result_bin(2752, 2816);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 23040 {
        assert(check_bin(2816, 2880)) by (compute);
        result_bin(2816, 2880);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 23552 {
        assert(check_bin(2880, 2944)) by (compute);
        result_bin(2880, 2944);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 24064 {
        assert(check_bin(2944, 3008)) by (compute);
        result_bin(2944, 3008);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 24576 {
        assert(check_bin(3008, 3072)) by (compute);
        result_bin(3008, 3072);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 25088 {
        assert(check_bin(3072, 3136)) by (compute);
        result_bin(3072, 3136);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 25600 {
        assert(check_bin(3136, 3200)) by (compute);
        result_bin(3136, 3200);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 26112 {
        assert(check_bin(3200, 3264)) by (compute);
        result_bin(3200, 3264);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 26624 {
        assert(check_bin(3264, 3328)) by (compute);
        result_bin(3264, 3328);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 27136 {
        assert(check_bin(3328, 3392)) by (compute);
        result_bin(3328, 3392);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 27648 {
        assert(check_bin(3392, 3456)) by (compute);
        result_bin(3392, 3456);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 28160 {
        assert(check_bin(3456, 3520)) by (compute);
        result_bin(3456, 3520);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 28672 {
        assert(check_bin(3520, 3584)) by (compute);
        result_bin(3520, 3584);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 29184 {
        assert(check_bin(3584, 3648)) by (compute);
        result_bin(3584, 3648);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 29696 {
        assert(check_bin(3648, 3712)) by (compute);
        result_bin(3648, 3712);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 30208 {
        assert(check_bin(3712, 3776)) by (compute);
        result_bin(3712, 3776);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 30720 {
        assert(check_bin(3776, 3840)) by (compute);
        result_bin(3776, 3840);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 31232 {
        assert(check_bin(3840, 3904)) by (compute);
        result_bin(3840, 3904);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 31744 {
        assert(check_bin(3904, 3968)) by (compute);
        result_bin(3904, 3968);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 32256 {
        assert(check_bin(3968, 4032)) by (compute);
        result_bin(3968, 4032);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 32768 {
        assert(check_bin(4032, 4096)) by (compute);
        result_bin(4032, 4096);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 33280 {
        assert(check_bin(4096, 4160)) by (compute);
        result_bin(4096, 4160);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 33792 {
        assert(check_bin(4160, 4224)) by (compute);
        result_bin(4160, 4224);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 34304 {
        assert(check_bin(4224, 4288)) by (compute);
        result_bin(4224, 4288);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 34816 {
        assert(check_bin(4288, 4352)) by (compute);
        result_bin(4288, 4352);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 35328 {
        assert(check_bin(4352, 4416)) by (compute);
        result_bin(4352, 4416);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 35840 {
        assert(check_bin(4416, 4480)) by (compute);
        result_bin(4416, 4480);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 36352 {
        assert(check_bin(4480, 4544)) by (compute);
        result_bin(4480, 4544);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 36864 {
        assert(check_bin(4544, 4608)) by (compute);
        result_bin(4544, 4608);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 37376 {
        assert(check_bin(4608, 4672)) by (compute);
        result_bin(4608, 4672);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 37888 {
        assert(check_bin(4672, 4736)) by (compute);
        result_bin(4672, 4736);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 38400 {
        assert(check_bin(4736, 4800)) by (compute);
        result_bin(4736, 4800);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 38912 {
        assert(check_bin(4800, 4864)) by (compute);
        result_bin(4800, 4864);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 39424 {
        assert(check_bin(4864, 4928)) by (compute);
        result_bin(4864, 4928);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 39936 {
        assert(check_bin(4928, 4992)) by (compute);
        result_bin(4928, 4992);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 40448 {
        assert(check_bin(4992, 5056)) by (compute);
        result_bin(4992, 5056);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 40960 {
        assert(check_bin(5056, 5120)) by (compute);
        result_bin(5056, 5120);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 41472 {
        assert(check_bin(5120, 5184)) by (compute);
        result_bin(5120, 5184);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 41984 {
        assert(check_bin(5184, 5248)) by (compute);
        result_bin(5184, 5248);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 42496 {
        assert(check_bin(5248, 5312)) by (compute);
        result_bin(5248, 5312);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 43008 {
        assert(check_bin(5312, 5376)) by (compute);
        result_bin(5312, 5376);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 43520 {
        assert(check_bin(5376, 5440)) by (compute);
        result_bin(5376, 5440);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 44032 {
        assert(check_bin(5440, 5504)) by (compute);
        result_bin(5440, 5504);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 44544 {
        assert(check_bin(5504, 5568)) by (compute);
        result_bin(5504, 5568);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 45056 {
        assert(check_bin(5568, 5632)) by (compute);
        result_bin(5568, 5632);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 45568 {
        assert(check_bin(5632, 5696)) by (compute);
        result_bin(5632, 5696);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 46080 {
        assert(check_bin(5696, 5760)) by (compute);
        result_bin(5696, 5760);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 46592 {
        assert(check_bin(5760, 5824)) by (compute);
        result_bin(5760, 5824);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 47104 {
        assert(check_bin(5824, 5888)) by (compute);
        result_bin(5824, 5888);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 47616 {
        assert(check_bin(5888, 5952)) by (compute);
        result_bin(5888, 5952);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 48128 {
        assert(check_bin(5952, 6016)) by (compute);
        result_bin(5952, 6016);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 48640 {
        assert(check_bin(6016, 6080)) by (compute);
        result_bin(6016, 6080);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 49152 {
        assert(check_bin(6080, 6144)) by (compute);
        result_bin(6080, 6144);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 49664 {
        assert(check_bin(6144, 6208)) by (compute);
        result_bin(6144, 6208);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 50176 {
        assert(check_bin(6208, 6272)) by (compute);
        result_bin(6208, 6272);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 50688 {
        assert(check_bin(6272, 6336)) by (compute);
        result_bin(6272, 6336);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 51200 {
        assert(check_bin(6336, 6400)) by (compute);
        result_bin(6336, 6400);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 51712 {
        assert(check_bin(6400, 6464)) by (compute);
        result_bin(6400, 6464);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 52224 {
        assert(check_bin(6464, 6528)) by (compute);
        result_bin(6464, 6528);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 52736 {
        assert(check_bin(6528, 6592)) by (compute);
        result_bin(6528, 6592);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 53248 {
        assert(check_bin(6592, 6656)) by (compute);
        result_bin(6592, 6656);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 53760 {
        assert(check_bin(6656, 6720)) by (compute);
        result_bin(6656, 6720);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 54272 {
        assert(check_bin(6720, 6784)) by (compute);
        result_bin(6720, 6784);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 54784 {
        assert(check_bin(6784, 6848)) by (compute);
        result_bin(6784, 6848);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 55296 {
        assert(check_bin(6848, 6912)) by (compute);
        result_bin(6848, 6912);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 55808 {
        assert(check_bin(6912, 6976)) by (compute);
        result_bin(6912, 6976);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 56320 {
        assert(check_bin(6976, 7040)) by (compute);
        result_bin(6976, 7040);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 56832 {
        assert(check_bin(7040, 7104)) by (compute);
        result_bin(7040, 7104);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 57344 {
        assert(check_bin(7104, 7168)) by (compute);
        result_bin(7104, 7168);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 57856 {
        assert(check_bin(7168, 7232)) by (compute);
        result_bin(7168, 7232);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 58368 {
        assert(check_bin(7232, 7296)) by (compute);
        result_bin(7232, 7296);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 58880 {
        assert(check_bin(7296, 7360)) by (compute);
        result_bin(7296, 7360);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 59392 {
        assert(check_bin(7360, 7424)) by (compute);
        result_bin(7360, 7424);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 59904 {
        assert(check_bin(7424, 7488)) by (compute);
        result_bin(7424, 7488);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 60416 {
        assert(check_bin(7488, 7552)) by (compute);
        result_bin(7488, 7552);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 60928 {
        assert(check_bin(7552, 7616)) by (compute);
        result_bin(7552, 7616);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 61440 {
        assert(check_bin(7616, 7680)) by (compute);
        result_bin(7616, 7680);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 61952 {
        assert(check_bin(7680, 7744)) by (compute);
        result_bin(7680, 7744);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 62464 {
        assert(check_bin(7744, 7808)) by (compute);
        result_bin(7744, 7808);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 62976 {
        assert(check_bin(7808, 7872)) by (compute);
        result_bin(7808, 7872);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 63488 {
        assert(check_bin(7872, 7936)) by (compute);
        result_bin(7872, 7936);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 64000 {
        assert(check_bin(7936, 8000)) by (compute);
        result_bin(7936, 8000);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 64512 {
        assert(check_bin(8000, 8064)) by (compute);
        result_bin(8000, 8064);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 65024 {
        assert(check_bin(8064, 8128)) by (compute);
        result_bin(8064, 8128);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 65536 {
        assert(check_bin(8128, 8192)) by (compute);
        result_bin(8128, 8192);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 66048 {
        assert(check_bin(8192, 8256)) by (compute);
        result_bin(8192, 8256);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 66560 {
        assert(check_bin(8256, 8320)) by (compute);
        result_bin(8256, 8320);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 67072 {
        assert(check_bin(8320, 8384)) by (compute);
        result_bin(8320, 8384);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 67584 {
        assert(check_bin(8384, 8448)) by (compute);
        result_bin(8384, 8448);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 68096 {
        assert(check_bin(8448, 8512)) by (compute);
        result_bin(8448, 8512);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 68608 {
        assert(check_bin(8512, 8576)) by (compute);
        result_bin(8512, 8576);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 69120 {
        assert(check_bin(8576, 8640)) by (compute);
        result_bin(8576, 8640);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 69632 {
        assert(check_bin(8640, 8704)) by (compute);
        result_bin(8640, 8704);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 70144 {
        assert(check_bin(8704, 8768)) by (compute);
        result_bin(8704, 8768);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 70656 {
        assert(check_bin(8768, 8832)) by (compute);
        result_bin(8768, 8832);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 71168 {
        assert(check_bin(8832, 8896)) by (compute);
        result_bin(8832, 8896);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 71680 {
        assert(check_bin(8896, 8960)) by (compute);
        result_bin(8896, 8960);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 72192 {
        assert(check_bin(8960, 9024)) by (compute);
        result_bin(8960, 9024);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 72704 {
        assert(check_bin(9024, 9088)) by (compute);
        result_bin(9024, 9088);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 73216 {
        assert(check_bin(9088, 9152)) by (compute);
        result_bin(9088, 9152);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 73728 {
        assert(check_bin(9152, 9216)) by (compute);
        result_bin(9152, 9216);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 74240 {
        assert(check_bin(9216, 9280)) by (compute);
        result_bin(9216, 9280);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 74752 {
        assert(check_bin(9280, 9344)) by (compute);
        result_bin(9280, 9344);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 75264 {
        assert(check_bin(9344, 9408)) by (compute);
        result_bin(9344, 9408);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 75776 {
        assert(check_bin(9408, 9472)) by (compute);
        result_bin(9408, 9472);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 76288 {
        assert(check_bin(9472, 9536)) by (compute);
        result_bin(9472, 9536);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 76800 {
        assert(check_bin(9536, 9600)) by (compute);
        result_bin(9536, 9600);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 77312 {
        assert(check_bin(9600, 9664)) by (compute);
        result_bin(9600, 9664);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 77824 {
        assert(check_bin(9664, 9728)) by (compute);
        result_bin(9664, 9728);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 78336 {
        assert(check_bin(9728, 9792)) by (compute);
        result_bin(9728, 9792);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 78848 {
        assert(check_bin(9792, 9856)) by (compute);
        result_bin(9792, 9856);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 79360 {
        assert(check_bin(9856, 9920)) by (compute);
        result_bin(9856, 9920);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 79872 {
        assert(check_bin(9920, 9984)) by (compute);
        result_bin(9920, 9984);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 80384 {
        assert(check_bin(9984, 10048)) by (compute);
        result_bin(9984, 10048);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 80896 {
        assert(check_bin(10048, 10112)) by (compute);
        result_bin(10048, 10112);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 81408 {
        assert(check_bin(10112, 10176)) by (compute);
        result_bin(10112, 10176);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 81920 {
        assert(check_bin(10176, 10240)) by (compute);
        result_bin(10176, 10240);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 82432 {
        assert(check_bin(10240, 10304)) by (compute);
        result_bin(10240, 10304);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 82944 {
        assert(check_bin(10304, 10368)) by (compute);
        result_bin(10304, 10368);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 83456 {
        assert(check_bin(10368, 10432)) by (compute);
        result_bin(10368, 10432);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 83968 {
        assert(check_bin(10432, 10496)) by (compute);
        result_bin(10432, 10496);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 84480 {
        assert(check_bin(10496, 10560)) by (compute);
        result_bin(10496, 10560);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 84992 {
        assert(check_bin(10560, 10624)) by (compute);
        result_bin(10560, 10624);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 85504 {
        assert(check_bin(10624, 10688)) by (compute);
        result_bin(10624, 10688);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 86016 {
        assert(check_bin(10688, 10752)) by (compute);
        result_bin(10688, 10752);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 86528 {
        assert(check_bin(10752, 10816)) by (compute);
        result_bin(10752, 10816);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 87040 {
        assert(check_bin(10816, 10880)) by (compute);
        result_bin(10816, 10880);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 87552 {
        assert(check_bin(10880, 10944)) by (compute);
        result_bin(10880, 10944);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 88064 {
        assert(check_bin(10944, 11008)) by (compute);
        result_bin(10944, 11008);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 88576 {
        assert(check_bin(11008, 11072)) by (compute);
        result_bin(11008, 11072);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 89088 {
        assert(check_bin(11072, 11136)) by (compute);
        result_bin(11072, 11136);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 89600 {
        assert(check_bin(11136, 11200)) by (compute);
        result_bin(11136, 11200);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 90112 {
        assert(check_bin(11200, 11264)) by (compute);
        result_bin(11200, 11264);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 90624 {
        assert(check_bin(11264, 11328)) by (compute);
        result_bin(11264, 11328);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 91136 {
        assert(check_bin(11328, 11392)) by (compute);
        result_bin(11328, 11392);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 91648 {
        assert(check_bin(11392, 11456)) by (compute);
        result_bin(11392, 11456);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 92160 {
        assert(check_bin(11456, 11520)) by (compute);
        result_bin(11456, 11520);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 92672 {
        assert(check_bin(11520, 11584)) by (compute);
        result_bin(11520, 11584);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 93184 {
        assert(check_bin(11584, 11648)) by (compute);
        result_bin(11584, 11648);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 93696 {
        assert(check_bin(11648, 11712)) by (compute);
        result_bin(11648, 11712);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 94208 {
        assert(check_bin(11712, 11776)) by (compute);
        result_bin(11712, 11776);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 94720 {
        assert(check_bin(11776, 11840)) by (compute);
        result_bin(11776, 11840);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 95232 {
        assert(check_bin(11840, 11904)) by (compute);
        result_bin(11840, 11904);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 95744 {
        assert(check_bin(11904, 11968)) by (compute);
        result_bin(11904, 11968);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 96256 {
        assert(check_bin(11968, 12032)) by (compute);
        result_bin(11968, 12032);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 96768 {
        assert(check_bin(12032, 12096)) by (compute);
        result_bin(12032, 12096);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 97280 {
        assert(check_bin(12096, 12160)) by (compute);
        result_bin(12096, 12160);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 97792 {
        assert(check_bin(12160, 12224)) by (compute);
        result_bin(12160, 12224);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 98304 {
        assert(check_bin(12224, 12288)) by (compute);
        result_bin(12224, 12288);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 98816 {
        assert(check_bin(12288, 12352)) by (compute);
        result_bin(12288, 12352);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 99328 {
        assert(check_bin(12352, 12416)) by (compute);
        result_bin(12352, 12416);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 99840 {
        assert(check_bin(12416, 12480)) by (compute);
        result_bin(12416, 12480);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 100352 {
        assert(check_bin(12480, 12544)) by (compute);
        result_bin(12480, 12544);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 100864 {
        assert(check_bin(12544, 12608)) by (compute);
        result_bin(12544, 12608);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 101376 {
        assert(check_bin(12608, 12672)) by (compute);
        result_bin(12608, 12672);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 101888 {
        assert(check_bin(12672, 12736)) by (compute);
        result_bin(12672, 12736);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 102400 {
        assert(check_bin(12736, 12800)) by (compute);
        result_bin(12736, 12800);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 102912 {
        assert(check_bin(12800, 12864)) by (compute);
        result_bin(12800, 12864);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 103424 {
        assert(check_bin(12864, 12928)) by (compute);
        result_bin(12864, 12928);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 103936 {
        assert(check_bin(12928, 12992)) by (compute);
        result_bin(12928, 12992);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 104448 {
        assert(check_bin(12992, 13056)) by (compute);
        result_bin(12992, 13056);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 104960 {
        assert(check_bin(13056, 13120)) by (compute);
        result_bin(13056, 13120);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 105472 {
        assert(check_bin(13120, 13184)) by (compute);
        result_bin(13120, 13184);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 105984 {
        assert(check_bin(13184, 13248)) by (compute);
        result_bin(13184, 13248);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 106496 {
        assert(check_bin(13248, 13312)) by (compute);
        result_bin(13248, 13312);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 107008 {
        assert(check_bin(13312, 13376)) by (compute);
        result_bin(13312, 13376);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 107520 {
        assert(check_bin(13376, 13440)) by (compute);
        result_bin(13376, 13440);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 108032 {
        assert(check_bin(13440, 13504)) by (compute);
        result_bin(13440, 13504);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 108544 {
        assert(check_bin(13504, 13568)) by (compute);
        result_bin(13504, 13568);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 109056 {
        assert(check_bin(13568, 13632)) by (compute);
        result_bin(13568, 13632);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 109568 {
        assert(check_bin(13632, 13696)) by (compute);
        result_bin(13632, 13696);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 110080 {
        assert(check_bin(13696, 13760)) by (compute);
        result_bin(13696, 13760);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 110592 {
        assert(check_bin(13760, 13824)) by (compute);
        result_bin(13760, 13824);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 111104 {
        assert(check_bin(13824, 13888)) by (compute);
        result_bin(13824, 13888);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 111616 {
        assert(check_bin(13888, 13952)) by (compute);
        result_bin(13888, 13952);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 112128 {
        assert(check_bin(13952, 14016)) by (compute);
        result_bin(13952, 14016);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 112640 {
        assert(check_bin(14016, 14080)) by (compute);
        result_bin(14016, 14080);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 113152 {
        assert(check_bin(14080, 14144)) by (compute);
        result_bin(14080, 14144);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 113664 {
        assert(check_bin(14144, 14208)) by (compute);
        result_bin(14144, 14208);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 114176 {
        assert(check_bin(14208, 14272)) by (compute);
        result_bin(14208, 14272);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 114688 {
        assert(check_bin(14272, 14336)) by (compute);
        result_bin(14272, 14336);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 115200 {
        assert(check_bin(14336, 14400)) by (compute);
        result_bin(14336, 14400);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 115712 {
        assert(check_bin(14400, 14464)) by (compute);
        result_bin(14400, 14464);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 116224 {
        assert(check_bin(14464, 14528)) by (compute);
        result_bin(14464, 14528);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 116736 {
        assert(check_bin(14528, 14592)) by (compute);
        result_bin(14528, 14592);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 117248 {
        assert(check_bin(14592, 14656)) by (compute);
        result_bin(14592, 14656);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 117760 {
        assert(check_bin(14656, 14720)) by (compute);
        result_bin(14656, 14720);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 118272 {
        assert(check_bin(14720, 14784)) by (compute);
        result_bin(14720, 14784);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 118784 {
        assert(check_bin(14784, 14848)) by (compute);
        result_bin(14784, 14848);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 119296 {
        assert(check_bin(14848, 14912)) by (compute);
        result_bin(14848, 14912);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 119808 {
        assert(check_bin(14912, 14976)) by (compute);
        result_bin(14912, 14976);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 120320 {
        assert(check_bin(14976, 15040)) by (compute);
        result_bin(14976, 15040);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 120832 {
        assert(check_bin(15040, 15104)) by (compute);
        result_bin(15040, 15104);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 121344 {
        assert(check_bin(15104, 15168)) by (compute);
        result_bin(15104, 15168);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 121856 {
        assert(check_bin(15168, 15232)) by (compute);
        result_bin(15168, 15232);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 122368 {
        assert(check_bin(15232, 15296)) by (compute);
        result_bin(15232, 15296);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 122880 {
        assert(check_bin(15296, 15360)) by (compute);
        result_bin(15296, 15360);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 123392 {
        assert(check_bin(15360, 15424)) by (compute);
        result_bin(15360, 15424);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 123904 {
        assert(check_bin(15424, 15488)) by (compute);
        result_bin(15424, 15488);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 124416 {
        assert(check_bin(15488, 15552)) by (compute);
        result_bin(15488, 15552);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 124928 {
        assert(check_bin(15552, 15616)) by (compute);
        result_bin(15552, 15616);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 125440 {
        assert(check_bin(15616, 15680)) by (compute);
        result_bin(15616, 15680);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 125952 {
        assert(check_bin(15680, 15744)) by (compute);
        result_bin(15680, 15744);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 126464 {
        assert(check_bin(15744, 15808)) by (compute);
        result_bin(15744, 15808);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 126976 {
        assert(check_bin(15808, 15872)) by (compute);
        result_bin(15808, 15872);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 127488 {
        assert(check_bin(15872, 15936)) by (compute);
        result_bin(15872, 15936);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 128000 {
        assert(check_bin(15936, 16000)) by (compute);
        result_bin(15936, 16000);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 128512 {
        assert(check_bin(16000, 16064)) by (compute);
        result_bin(16000, 16064);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 129024 {
        assert(check_bin(16064, 16128)) by (compute);
        result_bin(16064, 16128);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 129536 {
        assert(check_bin(16128, 16192)) by (compute);
        result_bin(16128, 16192);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 130048 {
        assert(check_bin(16192, 16256)) by (compute);
        result_bin(16192, 16256);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 130560 {
        assert(check_bin(16256, 16320)) by (compute);
        result_bin(16256, 16320);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 131072 {
        assert(check_bin(16320, 16384)) by (compute);
        result_bin(16320, 16384);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
    else if (size as int) < 131080 {
        assert(check_bin(16384, 16385)) by (compute);
        result_bin(16384, 16385);
        assert(id((size as int) / 8));
        assert(property_bin(size as int));
    }
}
}
