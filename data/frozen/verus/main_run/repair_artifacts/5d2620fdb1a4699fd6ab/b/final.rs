use vstd::prelude::*;
fn main() {}
verus! {

pub open spec fn sequence_elements<A>(s: Seq<A>, lo: int, hi: int) -> Set<A> {
    Set::new(|x: A| exists|i: int| 0 <= i < s.len() && lo <= i < hi && s[i] == x)
}

pub proof fn lemma_to_set_distributes_over_addition<A>(s: Seq<A>, t: Seq<A>, cut: int)
    requires
        0 <= cut <= (s + t).len(),
    ensures
        sequence_elements(s + t, 0, (s + t).len() as int)
            == sequence_elements(s, 0, s.len() as int) + sequence_elements(t, 0, t.len() as int),
        sequence_elements(s + t, 0, (s + t).len() as int)
            == sequence_elements(s + t, 0, cut) + sequence_elements(s + t, cut, (s + t).len() as int),
{
    assert forall|x: A| sequence_elements(s + t, 0, (s + t).len() as int).contains(x)
        <==> (sequence_elements(s, 0, s.len() as int) + sequence_elements(t, 0, t.len() as int)).contains(x) by {
        if sequence_elements(s + t, 0, (s + t).len() as int).contains(x) {
            let i = choose|i: int| 0 <= i < (s + t).len() && (s + t)[i] == x;
            if i < s.len() {
                assert(s[i] == x);
                assert(sequence_elements(s, 0, s.len() as int).contains(x));
            } else {
                let j = i - s.len();
                assert(0 <= j < t.len());
                assert(t[j] == x);
                assert(sequence_elements(t, 0, t.len() as int).contains(x));
            }
        }
        if sequence_elements(s, 0, s.len() as int).contains(x) {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
            assert((s + t)[i] == x);
            assert(sequence_elements(s + t, 0, (s + t).len() as int).contains(x));
        }
        if sequence_elements(t, 0, t.len() as int).contains(x) {
            let i = choose|i: int| 0 <= i < t.len() && t[i] == x;
            let j = s.len() + i;
            assert(0 <= j < (s + t).len());
            assert((s + t)[j] == x);
            assert(sequence_elements(s + t, 0, (s + t).len() as int).contains(x));
        }
    }
    assert(sequence_elements(s + t, 0, (s + t).len() as int) =~=
        sequence_elements(s, 0, s.len() as int) + sequence_elements(t, 0, t.len() as int));

    assert forall|x: A| sequence_elements(s + t, 0, (s + t).len() as int).contains(x)
        <==> (sequence_elements(s + t, 0, cut) + sequence_elements(s + t, cut, (s + t).len() as int)).contains(x) by {
        if sequence_elements(s + t, 0, (s + t).len() as int).contains(x) {
            let i = choose|i: int| 0 <= i < (s + t).len() && (s + t)[i] == x;
            if i < cut {
                assert(sequence_elements(s + t, 0, cut).contains(x));
            } else {
                assert(sequence_elements(s + t, cut, (s + t).len() as int).contains(x));
            }
        }
        if sequence_elements(s + t, 0, cut).contains(x) {
            let i = choose|i: int| 0 <= i < (s + t).len() && 0 <= i < cut && (s + t)[i] == x;
            assert(sequence_elements(s + t, 0, (s + t).len() as int).contains(x));
        }
        if sequence_elements(s + t, cut, (s + t).len() as int).contains(x) {
            let i = choose|i: int| 0 <= i < (s + t).len() && cut <= i < (s + t).len() && (s + t)[i] == x;
            assert(sequence_elements(s + t, 0, (s + t).len() as int).contains(x));
        }
    }
    assert(sequence_elements(s + t, 0, (s + t).len() as int) =~=
        sequence_elements(s + t, 0, cut) + sequence_elements(s + t, cut, (s + t).len() as int));
}

} // verus!
