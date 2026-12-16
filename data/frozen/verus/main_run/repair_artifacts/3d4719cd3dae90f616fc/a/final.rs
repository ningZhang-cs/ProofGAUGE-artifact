use vstd::prelude::*;

fn main() {}

verus!{

proof fn max_of_set(s: Seq<nat>) -> (r: nat)
    ensures
        forall|i: int| 0 <= i < s.len() ==> s[i] <= r,
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        let prefix = s.subrange(0, (s.len() - 1) as int);
        let m = max_of_set(prefix);
        let last = s[(s.len() - 1) as int];
        let result = if last >= m { last } else { m };
        assert forall|i: int| 0 <= i < s.len() implies s[i] <= result by {
            if i < s.len() - 1 {
                assert(s[i] == prefix[i]);
            } else {
                assert(i == s.len() - 1);
            }
        }
        result
    }
}

proof fn max_of_set_helper(s: Set<nat>) -> (r: nat)
    requires s.finite(),
    ensures forall|x: nat| #[trigger] s.contains(x) ==> x <= r,
    decreases s.len(),
{
    if s.len() == 0 {
        s.lemma_len0_is_empty();
        0
    } else {
        let a = s.choose();
        vstd::set::axiom_set_choose_len(s);
        vstd::set::axiom_set_remove_len(s, a);
        let m = max_of_set_helper(s.remove(a));
        if a >= m { a } else { m }
    }
}

}
