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
    forall|i: int, j: int|
        #![trigger s[i], s[j]]
        0 <= i && i < s.len() && 0 <= j && j < s.len() && s[i] == s[j] ==> i == j
}

#[verifier::external_body]
pub fn do_end_points_match(e1: &EndPoint, e2: &EndPoint) -> (eq: bool)
    ensures
        eq == (e1@ == e2@),
{
    unimplemented!()
}

pub fn test_unique(endpoints: &Vec<EndPoint>, count: usize) -> (unique: bool)
    requires count <= endpoints.len(),
    ensures
        unique == seq_is_unique(abstractify_end_points(*endpoints).subrange(0, count as int)),
{
    let ghost s = abstractify_end_points(*endpoints).subrange(0, count as int);
    reveal(seq_is_unique);
    let mut i: usize = 0;
    while i < count
        invariant
            i <= count,
            s == abstractify_end_points(*endpoints).subrange(0, count as int), s.len() == count, count <= endpoints.len(),
            forall|a: int, b: int| 0 <= a < i && 0 <= b < s.len() && a != b ==> #[trigger] s[a] != #[trigger] s[b],
        decreases count - i,
    {
        let mut j: usize = 0;
        while j < count
            invariant
                i < count, j <= count,
                s == abstractify_end_points(*endpoints).subrange(0, count as int), s.len() == count, count <= endpoints.len(),
                forall|a: int, b: int| 0 <= a < i && 0 <= b < s.len() && a != b ==> #[trigger] s[a] != #[trigger] s[b],
                forall|b: int| 0 <= b < j && i != b ==> #[trigger] s[i as int] != #[trigger] s[b],
            decreases count - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                assert(s[i as int] == endpoints[i as int]@);
                assert(s[j as int] == endpoints[j as int]@);
                assert(!seq_is_unique(s)) by {
                    reveal(seq_is_unique);
                    assert(s[i as int] == s[j as int]);
                    if seq_is_unique(s) {
                        assert(i == j);
                    }
                }
                return false;
            }
            assert(s[i as int] == endpoints[i as int]@);
            assert(s[j as int] == endpoints[j as int]@);
            j = j + 1;
        }
        i = i + 1;
    };
    return true;
}

} // verus!
