use vstd::prelude::*;
use vstd::hash_set::HashSetWithView;
use vstd::seq_lib::*;

fn main() {}

verus! {

fn remove_duplicates(nums: Vec<i32>) -> (res: Vec<i32>)
    ensures
        res@.no_duplicates(),
        nums@.to_set() =~= res@.to_set(),
{
    let mut res: Vec<i32> = Vec::new();
    let mut seen = HashSetWithView::<i32>::new();
    let mut i: usize = 0;

    while i < nums.len()
        invariant
            0 <= i <= nums@.len(),
            seen@ == nums@.subrange(0, i as int).to_set(),
            res@.to_set() == seen@,
            res@.no_duplicates(),
        decreases nums@.len() - i,
    {
        let val = nums[i];
        if !seen.contains(&val) {
            res.push(val);
            seen.insert(val);
            proof {
                broadcast use Seq::<i32>::lemma_push_to_set_commute;
                assert(nums@.subrange(0, i as int).push(nums@[i as int])
                    =~= nums@.subrange(0, i as int + 1));
            }
        } else {
            proof {
                broadcast use Seq::<i32>::lemma_push_to_set_commute;
                assert(nums@.subrange(0, i as int).push(nums@[i as int])
                    =~= nums@.subrange(0, i as int + 1));
                assert(seen@.insert(nums@[i as int]) =~= seen@);
            }
        }
        i = i + 1;
    }

    proof {
        assert(nums@.subrange(0, nums@.len() as int) =~= nums@);
    }
    res
}

fn has_common_element(list1: &Vec<i32>, list2: &Vec<i32>) -> (result: bool)
    ensures
        result == (exists|i: int, j: int|
            0 <= i < list1@.len() && 0 <= j < list2@.len() && list1@[i] == list2@[j]),
{
    let mut seen = HashSetWithView::<i32>::new();
    let mut i: usize = 0;

    while i < list1.len()
        invariant
            0 <= i <= list1@.len(),
            seen@ == list1@.subrange(0, i as int).to_set(),
        decreases list1@.len() - i,
    {
        seen.insert(list1[i]);
        proof {
            broadcast use Seq::<i32>::lemma_push_to_set_commute;
            assert(list1@.subrange(0, i as int).push(list1@[i as int])
                =~= list1@.subrange(0, i as int + 1));
        }
        i = i + 1;
    }
    proof { assert(list1@.subrange(0, list1@.len() as int) =~= list1@); }

    let mut j: usize = 0;
    while j < list2.len()
        invariant
            0 <= j <= list2@.len(),
            seen@ == list1@.to_set(),
            forall|k: int| 0 <= k < j ==> !seen@.contains(#[trigger] list2@[k]),
        decreases list2@.len() - j,
    {
        if seen.contains(&list2[j]) {
            proof {
                let v = list2@[j as int];
                assert(list1@.to_set().contains(v));
                assert(exists|ii: int| 0 <= ii < list1@.len() && #[trigger] list1@[ii] == v);
            }
            return true;
        }
        j = j + 1;
    }

    proof {
        assert forall|ii: int, jj: int|
            0 <= ii < list1@.len() && 0 <= jj < list2@.len()
            implies list1@[ii] != list2@[jj] by {
            let v = list2@[jj];
            assert(!seen@.contains(v));
            assert(!list1@.to_set().contains(v));
            assert(forall|ii: int| 0 <= ii < list1@.len() ==> list1@[ii] != v) by {
                assert forall|ii: int| 0 <= ii < list1@.len() implies list1@[ii] != v by {
                    assert(list1@.to_set().contains(list1@[ii]));
                };
            };
        };
    }
    false
}

}
