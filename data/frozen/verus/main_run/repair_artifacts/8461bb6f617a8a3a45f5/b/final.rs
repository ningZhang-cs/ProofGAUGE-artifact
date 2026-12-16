use vstd::prelude::*;

fn main() {}

verus!{


pub fn seq_equal_preserved_by_add(s1: &Vec<u64>, s2: &Vec<u64>, suffix: u64) -> (result: (Vec<u64>, Vec<u64>))
    ensures
        result.0@ == s1@.push(suffix),
        result.1@ == s2@.push(suffix),
        s1@ == s2@ <==> result.0@ == result.1@,
{
    let mut left = Vec::new();
    let mut right = Vec::new();
    let mut i: usize = 0;
    while i < s1.len()
        invariant
            i <= s1.len(),
            left@ == s1@.subrange(0, i as int),
        decreases s1.len() - i
    {
        left.push(s1[i]);
        i += 1;
    }
    i = 0;
    while i < s2.len()
        invariant
            i <= s2.len(),
            left@ == s1@,
            right@ == s2@.subrange(0, i as int),
        decreases s2.len() - i
    {
        right.push(s2[i]);
        i += 1;
    }
    left.push(suffix);
    right.push(suffix);
    proof {
        assert(left@ == s1@.push(suffix));
        assert(right@ == s2@.push(suffix));
        if left@ == right@ {
            assert(s1@.push(suffix).len() == s1@.len() + 1);
            assert(s2@.push(suffix).len() == s2@.len() + 1);
            assert(s1@.len() == s2@.len());
            assert forall|j: int| 0 <= j < s1@.len() implies s1@[j] == s2@[j] by {
                assert(left@[j] == s1@[j]);
                assert(right@[j] == s2@[j]);
            }
            assert(s1@ =~= s2@);
        }
    }
    (left, right)
}

}
