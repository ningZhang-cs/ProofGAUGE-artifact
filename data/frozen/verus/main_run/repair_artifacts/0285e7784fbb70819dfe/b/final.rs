use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_to_set_distributes_over_addition<A>(s: Seq<A>, t: Seq<A>, u: Seq<A>)
    ensures
        (s + t).to_set() == s.to_set() + t.to_set(),
        (s + t + u).to_set() == (s.to_set() + t.to_set()) + u.to_set(),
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

    let v = s + t;
    assert forall|x: A| (v + u).to_set().contains(x) <==> (v.to_set() + u.to_set()).contains(x) by {
        if (v + u).contains(x) {
            let i = choose|i: int| 0 <= i < (v + u).len() && (v + u)[i] == x;
            if i < v.len() {
                assert(v[i] == x);
                assert(v.contains(x));
            } else {
                let j = i - v.len();
                assert(0 <= j < u.len());
                assert(u[j] == x);
                assert(u.contains(x));
            }
        }
        if v.contains(x) {
            let i = choose|i: int| 0 <= i < v.len() && v[i] == x;
            assert((v + u)[i] == x);
            assert((v + u).contains(x));
        }
        if u.contains(x) {
            let i = choose|i: int| 0 <= i < u.len() && u[i] == x;
            let j = v.len() + i;
            assert(0 <= j < (v + u).len());
            assert((v + u)[j] == x);
            assert((v + u).contains(x));
        }
    }
    assert((v + u).to_set() =~= v.to_set() + u.to_set());
}

} // verus!
