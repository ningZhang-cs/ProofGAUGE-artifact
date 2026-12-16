use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_to_set_distributes_over_addition<A>(s: Seq<A>, t: Seq<A>, split: int)
    requires
        0 <= split <= (s + t).len(),
    ensures
        (s + t).to_set() == s.to_set() + t.to_set(),
        (s + t).to_set() == (s + t).subrange(0, split).to_set()
            + (s + t).subrange(split, (s + t).len() as int).to_set(),
{
    assert forall|x: A| (s + t).to_set().contains(x) <==> (s.to_set() + t.to_set()).contains(x) by {
        if (s + t).contains(x) {
            let i = choose|i: int| 0 <= i < (s + t).len() && (s + t)[i] == x;
            if i < s.len() {
                assert(s[i] == x);
                assert(s.contains(x));
            } else {
                let j = i - s.len();
                assert(0 <= j < t.len());
                assert(t[j] == x);
                assert(t.contains(x));
            }
        }
        if s.contains(x) {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
            assert((s + t)[i] == x);
            assert((s + t).contains(x));
        }
        if t.contains(x) {
            let i = choose|i: int| 0 <= i < t.len() && t[i] == x;
            let j = s.len() + i;
            assert(0 <= j < (s + t).len());
            assert((s + t)[j] == x);
            assert((s + t).contains(x));
        }
    }
    assert((s + t).to_set() =~= s.to_set() + t.to_set());
    let whole = s + t;
    let left = whole.subrange(0, split);
    let right = whole.subrange(split, whole.len() as int);
    assert forall|x: A| whole.to_set().contains(x) <==> (left.to_set() + right.to_set()).contains(x) by {
        if whole.contains(x) {
            let i = choose|i: int| 0 <= i < whole.len() && whole[i] == x;
            if i < split {
                assert(left[i] == x);
                assert(left.contains(x));
            } else {
                let j = i - split;
                assert(0 <= j < right.len());
                assert(right[j] == x);
                assert(right.contains(x));
            }
        }
        if left.contains(x) {
            let i = choose|i: int| 0 <= i < left.len() && left[i] == x;
            assert(whole[i] == x);
            assert(whole.contains(x));
        }
        if right.contains(x) {
            let i = choose|i: int| 0 <= i < right.len() && right[i] == x;
            let j = split + i;
            assert(0 <= j < whole.len());
            assert(whole[j] == x);
            assert(whole.contains(x));
        }
    }
    assert(whole.to_set() =~= left.to_set() + right.to_set());
}

} // verus!
