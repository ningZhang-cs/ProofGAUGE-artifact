use vstd::prelude::*;

fn main() {}

verus! {

pub open spec fn seq_support<A>(s: Seq<A>) -> Set<A> {
    Set::new(|x: A| exists|i: int| 0 <= i < s.len() && s[i] == x)
}

pub proof fn push_to_set_eq_to_set_insert<A>(s: Seq<A>, e: A)
    ensures
        seq_support(s.push(e)) == seq_support(s).insert(e),
        s.push(e)[s.len() as int] == e,
{
    assert forall|x: A| seq_support(s.push(e)).contains(x) <==> seq_support(s).insert(e).contains(x) by {
        if seq_support(s.push(e)).contains(x) {
            let i = choose|i: int| 0 <= i < s.push(e).len() && s.push(e)[i] == x;
            if i < s.len() {
                assert(s[i] == x);
                assert(seq_support(s).contains(x));
            } else {
                assert(i == s.len());
                assert(x == e);
            }
        }
        if seq_support(s).insert(e).contains(x) {
            if x == e {
                assert(s.push(e)[s.len() as int] == x);
            } else {
                assert(seq_support(s).contains(x));
                let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
                assert(s.push(e)[i] == x);
            }
            assert(seq_support(s.push(e)).contains(x));
        }
    }
    assert(seq_support(s.push(e)) =~= seq_support(s).insert(e));
}

}
