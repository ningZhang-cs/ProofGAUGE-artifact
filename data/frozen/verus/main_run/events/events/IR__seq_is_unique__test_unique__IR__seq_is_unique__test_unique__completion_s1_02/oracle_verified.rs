use vstd::prelude::*;
fn main() {}
verus! {

pub struct AbstractEndPoint {
    pub id: Seq<u8>,
}

#[derive(PartialEq, Eq, Hash)]
pub struct EndPoint {
    pub id: Vec<u8>,
}

impl EndPoint {
    pub open spec fn view(self) -> AbstractEndPoint {
        AbstractEndPoint { id: self.id@ }
    }
}

pub open spec fn abstractify_end_points(end_points: Vec<EndPoint>) -> Seq<AbstractEndPoint> {
    end_points@.map(|i, end_point: EndPoint| end_point@)
}

#[verifier::opaque]
pub open spec fn seq_is_unique<T>(s: Seq<T>) -> bool {
    forall|j: int| 0 <= j < s.len() ==> !s.subrange(0, j).contains(#[trigger] s[j])
}

#[verifier::external_body]
pub fn do_end_points_match(e1: &EndPoint, e2: &EndPoint) -> (eq: bool)
    ensures
        eq == (e1@ == e2@),
{
    unimplemented!()
}

pub fn test_unique(endpoints: &Vec<EndPoint>) -> (unique: bool)
    ensures
        unique == seq_is_unique(abstractify_end_points(*endpoints)),
{
    let ghost s = abstractify_end_points(*endpoints);
    assert(s.len() == endpoints.len());
    assert forall|k: int| 0 <= k < endpoints.len() implies #[trigger] s[k] == endpoints@[k]@ by { };
    reveal(seq_is_unique);
    let mut i: usize = 0;
    while i < endpoints.len()
        invariant
            i <= endpoints.len(),
            s == abstractify_end_points(*endpoints),
            s.len() == endpoints.len(),
            forall|k: int| 0 <= k < endpoints.len() ==> #[trigger] s[k] == endpoints@[k]@,
            forall|a: int, b: int| #![trigger s[a], s[b]] 0 <= a < i && 0 <= b < s.len() && a != b ==> s[a] != s[b],
        decreases endpoints.len() - i
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                i < endpoints.len(), j <= endpoints.len(),
                s == abstractify_end_points(*endpoints), s.len() == endpoints.len(),
                forall|k: int| 0 <= k < endpoints.len() ==> #[trigger] s[k] == endpoints@[k]@,
                forall|a: int, b: int| #![trigger s[a], s[b]] 0 <= a < i && 0 <= b < s.len() && a != b ==> s[a] != s[b],
                forall|b: int| 0 <= b < j && b != i ==> s[i as int] != #[trigger] s[b],
            decreases endpoints.len() - j
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                reveal(seq_is_unique);
                assert(s[i as int] == s[j as int]);
                if i < j {
                    assert(s.subrange(0, j as int)[i as int] == s[j as int]);
                    assert(s.subrange(0, j as int).contains(s[j as int]));
                } else {
                    assert(s.subrange(0, i as int)[j as int] == s[i as int]);
                    assert(s.subrange(0, i as int).contains(s[i as int]));
                }
                assert(!seq_is_unique(s));
                return false;
            }
            j = j + 1;
        }
        i = i + 1;
    };
    return true;
}

} // verus!
