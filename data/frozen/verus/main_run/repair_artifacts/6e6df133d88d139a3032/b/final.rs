use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_to_set_distributes_over_addition<A>(s: Seq<A>, t: Seq<A>, x: A)
    ensures
        (s + t).to_set() == s.to_set() + t.to_set(),
        (s + t).push(x).to_set() == (s.to_set() + t.to_set()).insert(x),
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
    let u = s + t;
    assert forall|y: A| u.push(x).to_set().contains(y) <==> u.to_set().insert(x).contains(y) by {
        if u.push(x).contains(y) {
            let i = choose|i: int| 0 <= i < u.push(x).len() && u.push(x)[i] == y;
            if i < u.len() {
                assert(u[i] == y);
                assert(u.contains(y));
            } else {
                assert(i == u.len());
                assert(y == x);
            }
        }
        if u.contains(y) {
            let i = choose|i: int| 0 <= i < u.len() && u[i] == y;
            assert(u.push(x)[i] == y);
            assert(u.push(x).contains(y));
        }
        if y == x {
            assert(u.push(x)[u.len() as int] == y);
            assert(u.push(x).contains(y));
        }
    }
    assert(u.push(x).to_set() =~= u.to_set().insert(x));
}

pub fn append_value(v: &mut Vec<u64>, value: u64)
    ensures
        v@.to_set() == old(v)@.to_set().insert(value),
{
    let ghost before = v@;
    v.push(value);
    proof {
        lemma_to_set_distributes_over_addition(Seq::<u64>::empty(), before, value);
        assert(Seq::<u64>::empty() + before =~= before);
        assert(Seq::<u64>::empty().to_set() =~= Set::<u64>::empty());
    }
}

} // verus!
