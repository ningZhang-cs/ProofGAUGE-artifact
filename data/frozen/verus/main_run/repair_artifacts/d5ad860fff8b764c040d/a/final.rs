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

pub proof fn aligned_bin_size_bound(size: usize)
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
        assert(check_bin(0, 1024)) by (compute);
        result_bin(0, 1024);
        assert(id(size as int));
    }
    else if size < 2048 {
        assert(check_bin(1024, 2048)) by (compute);
        result_bin(1024, 2048);
        assert(id(size as int));
    }
    else if size < 3072 {
        assert(check_bin(2048, 3072)) by (compute);
        result_bin(2048, 3072);
        assert(id(size as int));
    }
    else if size < 4096 {
        assert(check_bin(3072, 4096)) by (compute);
        result_bin(3072, 4096);
        assert(id(size as int));
    }
    else if size < 5120 {
        assert(check_bin(4096, 5120)) by (compute);
        result_bin(4096, 5120);
        assert(id(size as int));
    }
    else if size < 6144 {
        assert(check_bin(5120, 6144)) by (compute);
        result_bin(5120, 6144);
        assert(id(size as int));
    }
    else if size < 7168 {
        assert(check_bin(6144, 7168)) by (compute);
        result_bin(6144, 7168);
        assert(id(size as int));
    }
    else if size < 8192 {
        assert(check_bin(7168, 8192)) by (compute);
        result_bin(7168, 8192);
        assert(id(size as int));
    }
    else if size < 9216 {
        assert(check_bin(8192, 9216)) by (compute);
        result_bin(8192, 9216);
        assert(id(size as int));
    }
    else if size < 10240 {
        assert(check_bin(9216, 10240)) by (compute);
        result_bin(9216, 10240);
        assert(id(size as int));
    }
    else if size < 11264 {
        assert(check_bin(10240, 11264)) by (compute);
        result_bin(10240, 11264);
        assert(id(size as int));
    }
    else if size < 12288 {
        assert(check_bin(11264, 12288)) by (compute);
        result_bin(11264, 12288);
        assert(id(size as int));
    }
    else if size < 13312 {
        assert(check_bin(12288, 13312)) by (compute);
        result_bin(12288, 13312);
        assert(id(size as int));
    }
    else if size < 14336 {
        assert(check_bin(13312, 14336)) by (compute);
        result_bin(13312, 14336);
        assert(id(size as int));
    }
    else if size < 15360 {
        assert(check_bin(14336, 15360)) by (compute);
        result_bin(14336, 15360);
        assert(id(size as int));
    }
    else if size < 16384 {
        assert(check_bin(15360, 16384)) by (compute);
        result_bin(15360, 16384);
        assert(id(size as int));
    }
    else if size < 17408 {
        assert(check_bin(16384, 17408)) by (compute);
        result_bin(16384, 17408);
        assert(id(size as int));
    }
    else if size < 18432 {
        assert(check_bin(17408, 18432)) by (compute);
        result_bin(17408, 18432);
        assert(id(size as int));
    }
    else if size < 19456 {
        assert(check_bin(18432, 19456)) by (compute);
        result_bin(18432, 19456);
        assert(id(size as int));
    }
    else if size < 20480 {
        assert(check_bin(19456, 20480)) by (compute);
        result_bin(19456, 20480);
        assert(id(size as int));
    }
    else if size < 21504 {
        assert(check_bin(20480, 21504)) by (compute);
        result_bin(20480, 21504);
        assert(id(size as int));
    }
    else if size < 22528 {
        assert(check_bin(21504, 22528)) by (compute);
        result_bin(21504, 22528);
        assert(id(size as int));
    }
    else if size < 23552 {
        assert(check_bin(22528, 23552)) by (compute);
        result_bin(22528, 23552);
        assert(id(size as int));
    }
    else if size < 24576 {
        assert(check_bin(23552, 24576)) by (compute);
        result_bin(23552, 24576);
        assert(id(size as int));
    }
    else if size < 25600 {
        assert(check_bin(24576, 25600)) by (compute);
        result_bin(24576, 25600);
        assert(id(size as int));
    }
    else if size < 26624 {
        assert(check_bin(25600, 26624)) by (compute);
        result_bin(25600, 26624);
        assert(id(size as int));
    }
    else if size < 27648 {
        assert(check_bin(26624, 27648)) by (compute);
        result_bin(26624, 27648);
        assert(id(size as int));
    }
    else if size < 28672 {
        assert(check_bin(27648, 28672)) by (compute);
        result_bin(27648, 28672);
        assert(id(size as int));
    }
    else if size < 29696 {
        assert(check_bin(28672, 29696)) by (compute);
        result_bin(28672, 29696);
        assert(id(size as int));
    }
    else if size < 30720 {
        assert(check_bin(29696, 30720)) by (compute);
        result_bin(29696, 30720);
        assert(id(size as int));
    }
    else if size < 31744 {
        assert(check_bin(30720, 31744)) by (compute);
        result_bin(30720, 31744);
        assert(id(size as int));
    }
    else if size < 32768 {
        assert(check_bin(31744, 32768)) by (compute);
        result_bin(31744, 32768);
        assert(id(size as int));
    }
    else if size < 33792 {
        assert(check_bin(32768, 33792)) by (compute);
        result_bin(32768, 33792);
        assert(id(size as int));
    }
    else if size < 34816 {
        assert(check_bin(33792, 34816)) by (compute);
        result_bin(33792, 34816);
        assert(id(size as int));
    }
    else if size < 35840 {
        assert(check_bin(34816, 35840)) by (compute);
        result_bin(34816, 35840);
        assert(id(size as int));
    }
    else if size < 36864 {
        assert(check_bin(35840, 36864)) by (compute);
        result_bin(35840, 36864);
        assert(id(size as int));
    }
    else if size < 37888 {
        assert(check_bin(36864, 37888)) by (compute);
        result_bin(36864, 37888);
        assert(id(size as int));
    }
    else if size < 38912 {
        assert(check_bin(37888, 38912)) by (compute);
        result_bin(37888, 38912);
        assert(id(size as int));
    }
    else if size < 39936 {
        assert(check_bin(38912, 39936)) by (compute);
        result_bin(38912, 39936);
        assert(id(size as int));
    }
    else if size < 40960 {
        assert(check_bin(39936, 40960)) by (compute);
        result_bin(39936, 40960);
        assert(id(size as int));
    }
    else if size < 41984 {
        assert(check_bin(40960, 41984)) by (compute);
        result_bin(40960, 41984);
        assert(id(size as int));
    }
    else if size < 43008 {
        assert(check_bin(41984, 43008)) by (compute);
        result_bin(41984, 43008);
        assert(id(size as int));
    }
    else if size < 44032 {
        assert(check_bin(43008, 44032)) by (compute);
        result_bin(43008, 44032);
        assert(id(size as int));
    }
    else if size < 45056 {
        assert(check_bin(44032, 45056)) by (compute);
        result_bin(44032, 45056);
        assert(id(size as int));
    }
    else if size < 46080 {
        assert(check_bin(45056, 46080)) by (compute);
        result_bin(45056, 46080);
        assert(id(size as int));
    }
    else if size < 47104 {
        assert(check_bin(46080, 47104)) by (compute);
        result_bin(46080, 47104);
        assert(id(size as int));
    }
    else if size < 48128 {
        assert(check_bin(47104, 48128)) by (compute);
        result_bin(47104, 48128);
        assert(id(size as int));
    }
    else if size < 49152 {
        assert(check_bin(48128, 49152)) by (compute);
        result_bin(48128, 49152);
        assert(id(size as int));
    }
    else if size < 50176 {
        assert(check_bin(49152, 50176)) by (compute);
        result_bin(49152, 50176);
        assert(id(size as int));
    }
    else if size < 51200 {
        assert(check_bin(50176, 51200)) by (compute);
        result_bin(50176, 51200);
        assert(id(size as int));
    }
    else if size < 52224 {
        assert(check_bin(51200, 52224)) by (compute);
        result_bin(51200, 52224);
        assert(id(size as int));
    }
    else if size < 53248 {
        assert(check_bin(52224, 53248)) by (compute);
        result_bin(52224, 53248);
        assert(id(size as int));
    }
    else if size < 54272 {
        assert(check_bin(53248, 54272)) by (compute);
        result_bin(53248, 54272);
        assert(id(size as int));
    }
    else if size < 55296 {
        assert(check_bin(54272, 55296)) by (compute);
        result_bin(54272, 55296);
        assert(id(size as int));
    }
    else if size < 56320 {
        assert(check_bin(55296, 56320)) by (compute);
        result_bin(55296, 56320);
        assert(id(size as int));
    }
    else if size < 57344 {
        assert(check_bin(56320, 57344)) by (compute);
        result_bin(56320, 57344);
        assert(id(size as int));
    }
    else if size < 58368 {
        assert(check_bin(57344, 58368)) by (compute);
        result_bin(57344, 58368);
        assert(id(size as int));
    }
    else if size < 59392 {
        assert(check_bin(58368, 59392)) by (compute);
        result_bin(58368, 59392);
        assert(id(size as int));
    }
    else if size < 60416 {
        assert(check_bin(59392, 60416)) by (compute);
        result_bin(59392, 60416);
        assert(id(size as int));
    }
    else if size < 61440 {
        assert(check_bin(60416, 61440)) by (compute);
        result_bin(60416, 61440);
        assert(id(size as int));
    }
    else if size < 62464 {
        assert(check_bin(61440, 62464)) by (compute);
        result_bin(61440, 62464);
        assert(id(size as int));
    }
    else if size < 63488 {
        assert(check_bin(62464, 63488)) by (compute);
        result_bin(62464, 63488);
        assert(id(size as int));
    }
    else if size < 64512 {
        assert(check_bin(63488, 64512)) by (compute);
        result_bin(63488, 64512);
        assert(id(size as int));
    }
    else if size < 65536 {
        assert(check_bin(64512, 65536)) by (compute);
        result_bin(64512, 65536);
        assert(id(size as int));
    }
    else if size < 66560 {
        assert(check_bin(65536, 66560)) by (compute);
        result_bin(65536, 66560);
        assert(id(size as int));
    }
    else if size < 67584 {
        assert(check_bin(66560, 67584)) by (compute);
        result_bin(66560, 67584);
        assert(id(size as int));
    }
    else if size < 68608 {
        assert(check_bin(67584, 68608)) by (compute);
        result_bin(67584, 68608);
        assert(id(size as int));
    }
    else if size < 69632 {
        assert(check_bin(68608, 69632)) by (compute);
        result_bin(68608, 69632);
        assert(id(size as int));
    }
    else if size < 70656 {
        assert(check_bin(69632, 70656)) by (compute);
        result_bin(69632, 70656);
        assert(id(size as int));
    }
    else if size < 71680 {
        assert(check_bin(70656, 71680)) by (compute);
        result_bin(70656, 71680);
        assert(id(size as int));
    }
    else if size < 72704 {
        assert(check_bin(71680, 72704)) by (compute);
        result_bin(71680, 72704);
        assert(id(size as int));
    }
    else if size < 73728 {
        assert(check_bin(72704, 73728)) by (compute);
        result_bin(72704, 73728);
        assert(id(size as int));
    }
    else if size < 74752 {
        assert(check_bin(73728, 74752)) by (compute);
        result_bin(73728, 74752);
        assert(id(size as int));
    }
    else if size < 75776 {
        assert(check_bin(74752, 75776)) by (compute);
        result_bin(74752, 75776);
        assert(id(size as int));
    }
    else if size < 76800 {
        assert(check_bin(75776, 76800)) by (compute);
        result_bin(75776, 76800);
        assert(id(size as int));
    }
    else if size < 77824 {
        assert(check_bin(76800, 77824)) by (compute);
        result_bin(76800, 77824);
        assert(id(size as int));
    }
    else if size < 78848 {
        assert(check_bin(77824, 78848)) by (compute);
        result_bin(77824, 78848);
        assert(id(size as int));
    }
    else if size < 79872 {
        assert(check_bin(78848, 79872)) by (compute);
        result_bin(78848, 79872);
        assert(id(size as int));
    }
    else if size < 80896 {
        assert(check_bin(79872, 80896)) by (compute);
        result_bin(79872, 80896);
        assert(id(size as int));
    }
    else if size < 81920 {
        assert(check_bin(80896, 81920)) by (compute);
        result_bin(80896, 81920);
        assert(id(size as int));
    }
    else if size < 82944 {
        assert(check_bin(81920, 82944)) by (compute);
        result_bin(81920, 82944);
        assert(id(size as int));
    }
    else if size < 83968 {
        assert(check_bin(82944, 83968)) by (compute);
        result_bin(82944, 83968);
        assert(id(size as int));
    }
    else if size < 84992 {
        assert(check_bin(83968, 84992)) by (compute);
        result_bin(83968, 84992);
        assert(id(size as int));
    }
    else if size < 86016 {
        assert(check_bin(84992, 86016)) by (compute);
        result_bin(84992, 86016);
        assert(id(size as int));
    }
    else if size < 87040 {
        assert(check_bin(86016, 87040)) by (compute);
        result_bin(86016, 87040);
        assert(id(size as int));
    }
    else if size < 88064 {
        assert(check_bin(87040, 88064)) by (compute);
        result_bin(87040, 88064);
        assert(id(size as int));
    }
    else if size < 89088 {
        assert(check_bin(88064, 89088)) by (compute);
        result_bin(88064, 89088);
        assert(id(size as int));
    }
    else if size < 90112 {
        assert(check_bin(89088, 90112)) by (compute);
        result_bin(89088, 90112);
        assert(id(size as int));
    }
    else if size < 91136 {
        assert(check_bin(90112, 91136)) by (compute);
        result_bin(90112, 91136);
        assert(id(size as int));
    }
    else if size < 92160 {
        assert(check_bin(91136, 92160)) by (compute);
        result_bin(91136, 92160);
        assert(id(size as int));
    }
    else if size < 93184 {
        assert(check_bin(92160, 93184)) by (compute);
        result_bin(92160, 93184);
        assert(id(size as int));
    }
    else if size < 94208 {
        assert(check_bin(93184, 94208)) by (compute);
        result_bin(93184, 94208);
        assert(id(size as int));
    }
    else if size < 95232 {
        assert(check_bin(94208, 95232)) by (compute);
        result_bin(94208, 95232);
        assert(id(size as int));
    }
    else if size < 96256 {
        assert(check_bin(95232, 96256)) by (compute);
        result_bin(95232, 96256);
        assert(id(size as int));
    }
    else if size < 97280 {
        assert(check_bin(96256, 97280)) by (compute);
        result_bin(96256, 97280);
        assert(id(size as int));
    }
    else if size < 98304 {
        assert(check_bin(97280, 98304)) by (compute);
        result_bin(97280, 98304);
        assert(id(size as int));
    }
    else if size < 99328 {
        assert(check_bin(98304, 99328)) by (compute);
        result_bin(98304, 99328);
        assert(id(size as int));
    }
    else if size < 100352 {
        assert(check_bin(99328, 100352)) by (compute);
        result_bin(99328, 100352);
        assert(id(size as int));
    }
    else if size < 101376 {
        assert(check_bin(100352, 101376)) by (compute);
        result_bin(100352, 101376);
        assert(id(size as int));
    }
    else if size < 102400 {
        assert(check_bin(101376, 102400)) by (compute);
        result_bin(101376, 102400);
        assert(id(size as int));
    }
    else if size < 103424 {
        assert(check_bin(102400, 103424)) by (compute);
        result_bin(102400, 103424);
        assert(id(size as int));
    }
    else if size < 104448 {
        assert(check_bin(103424, 104448)) by (compute);
        result_bin(103424, 104448);
        assert(id(size as int));
    }
    else if size < 105472 {
        assert(check_bin(104448, 105472)) by (compute);
        result_bin(104448, 105472);
        assert(id(size as int));
    }
    else if size < 106496 {
        assert(check_bin(105472, 106496)) by (compute);
        result_bin(105472, 106496);
        assert(id(size as int));
    }
    else if size < 107520 {
        assert(check_bin(106496, 107520)) by (compute);
        result_bin(106496, 107520);
        assert(id(size as int));
    }
    else if size < 108544 {
        assert(check_bin(107520, 108544)) by (compute);
        result_bin(107520, 108544);
        assert(id(size as int));
    }
    else if size < 109568 {
        assert(check_bin(108544, 109568)) by (compute);
        result_bin(108544, 109568);
        assert(id(size as int));
    }
    else if size < 110592 {
        assert(check_bin(109568, 110592)) by (compute);
        result_bin(109568, 110592);
        assert(id(size as int));
    }
    else if size < 111616 {
        assert(check_bin(110592, 111616)) by (compute);
        result_bin(110592, 111616);
        assert(id(size as int));
    }
    else if size < 112640 {
        assert(check_bin(111616, 112640)) by (compute);
        result_bin(111616, 112640);
        assert(id(size as int));
    }
    else if size < 113664 {
        assert(check_bin(112640, 113664)) by (compute);
        result_bin(112640, 113664);
        assert(id(size as int));
    }
    else if size < 114688 {
        assert(check_bin(113664, 114688)) by (compute);
        result_bin(113664, 114688);
        assert(id(size as int));
    }
    else if size < 115712 {
        assert(check_bin(114688, 115712)) by (compute);
        result_bin(114688, 115712);
        assert(id(size as int));
    }
    else if size < 116736 {
        assert(check_bin(115712, 116736)) by (compute);
        result_bin(115712, 116736);
        assert(id(size as int));
    }
    else if size < 117760 {
        assert(check_bin(116736, 117760)) by (compute);
        result_bin(116736, 117760);
        assert(id(size as int));
    }
    else if size < 118784 {
        assert(check_bin(117760, 118784)) by (compute);
        result_bin(117760, 118784);
        assert(id(size as int));
    }
    else if size < 119808 {
        assert(check_bin(118784, 119808)) by (compute);
        result_bin(118784, 119808);
        assert(id(size as int));
    }
    else if size < 120832 {
        assert(check_bin(119808, 120832)) by (compute);
        result_bin(119808, 120832);
        assert(id(size as int));
    }
    else if size < 121856 {
        assert(check_bin(120832, 121856)) by (compute);
        result_bin(120832, 121856);
        assert(id(size as int));
    }
    else if size < 122880 {
        assert(check_bin(121856, 122880)) by (compute);
        result_bin(121856, 122880);
        assert(id(size as int));
    }
    else if size < 123904 {
        assert(check_bin(122880, 123904)) by (compute);
        result_bin(122880, 123904);
        assert(id(size as int));
    }
    else if size < 124928 {
        assert(check_bin(123904, 124928)) by (compute);
        result_bin(123904, 124928);
        assert(id(size as int));
    }
    else if size < 125952 {
        assert(check_bin(124928, 125952)) by (compute);
        result_bin(124928, 125952);
        assert(id(size as int));
    }
    else if size < 126976 {
        assert(check_bin(125952, 126976)) by (compute);
        result_bin(125952, 126976);
        assert(id(size as int));
    }
    else if size < 128000 {
        assert(check_bin(126976, 128000)) by (compute);
        result_bin(126976, 128000);
        assert(id(size as int));
    }
    else if size < 129024 {
        assert(check_bin(128000, 129024)) by (compute);
        result_bin(128000, 129024);
        assert(id(size as int));
    }
    else if size < 130048 {
        assert(check_bin(129024, 130048)) by (compute);
        result_bin(129024, 130048);
        assert(id(size as int));
    }
    else if size < 131072 {
        assert(check_bin(130048, 131072)) by (compute);
        result_bin(130048, 131072);
        assert(id(size as int));
    }
    else if size < 131080 {
        assert(check_bin(131072, 131080)) by (compute);
        result_bin(131072, 131080);
        assert(id(size as int));
    }
}

pub proof fn bin_size_result_mul8(size: usize)
    requires
        size <= 131072, //  == MEDIUM_OBJ_SIZE_MAX
        valid_bin_idx(smallest_bin_fitting_size(size as int)),
    ensures
        131072 >= size_of_bin(smallest_bin_fitting_size(size as int) as int) >= size,
{
    let rounded = (((size as int + 7) / 8) * 8) as usize;
    assert(size as int <= rounded as int <= 131072);
    assert(rounded % 8 == 0);
    assert((rounded as int + 7) / 8 == (size as int + 7) / 8);
    assert(smallest_bin_fitting_size(rounded as int) == smallest_bin_fitting_size(size as int));
    aligned_bin_size_bound(rounded);
}
}
