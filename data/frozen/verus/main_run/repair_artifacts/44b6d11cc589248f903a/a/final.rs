use vstd::prelude::*;

fn main() {}

verus!{

pub proof fn map_values_weakens_no_duplicates<A, B>(s: Seq<A>, map: spec_fn(A) -> B)
    requires s.map_values(map).no_duplicates()
    ensures s.no_duplicates()
{
    assert forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s.len() && i != j implies s[i] != s[j] by {
        assert(s.map_values(map).len() == s.len());
        assert(s.map_values(map)[i] == map(s[i]));
        assert(s.map_values(map)[j] == map(s[j]));
        assert(s.map_values(map)[i] != s.map_values(map)[j]);
    }
}

pub fn distinct_last_digits(values: &Vec<u64>) -> (result: bool)
    ensures
        result <==> values@.map_values(|x: u64| x % 10).no_duplicates(),
        result ==> values@.no_duplicates(),
{
    let mut i: usize = 0;
    while i < values.len()
        invariant
            i <= values.len(),
            forall|a: int, b: int| 0 <= a < i && a < b < values.len() ==>
                values@[a] % 10 != values@[b] % 10,
        decreases values.len() - i,
    {
        let mut j = i + 1;
        while j < values.len()
            invariant
                i < values.len(),
                i < j <= values.len(),
                forall|a: int, b: int| 0 <= a < i && a < b < values.len() ==>
                    values@[a] % 10 != values@[b] % 10,
                forall|b: int| i < b < j ==> values@[i as int] % 10 != values@[b] % 10,
            decreases values.len() - j,
        {
            if values[i] % 10 == values[j] % 10 {
                proof {
                    let mapped = values@.map_values(|x: u64| x % 10);
                    assert(mapped.len() == values@.len());
                    assert(mapped[i as int] == values@[i as int] % 10);
                    assert(mapped[j as int] == values@[j as int] % 10);
                    assert(!mapped.no_duplicates());
                }
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    proof {
        map_values_weakens_no_duplicates(values@, |x: u64| x % 10);
    }
    true
}

}
