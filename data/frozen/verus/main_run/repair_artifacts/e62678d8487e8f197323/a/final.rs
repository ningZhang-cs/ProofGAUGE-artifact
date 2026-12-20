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
    proof { reveal(seq_is_unique); }
    let mut i: usize = 0;
    while i < count
        invariant
            count <= endpoints.len(),
            i <= count,
            forall|a: int, b: int| 0 <= a < i && 0 <= b < count
                && #[trigger] abstractify_end_points(*endpoints).subrange(0, count as int)[a] == #[trigger] abstractify_end_points(*endpoints).subrange(0, count as int)[b] ==> a == b,
        decreases count - i,
    {
        let mut j: usize = 0;
        while j < count
            invariant
                count <= endpoints.len(),
                i < count,
                j <= count,
                forall|a: int, b: int| 0 <= a < i && 0 <= b < count
                    && #[trigger] abstractify_end_points(*endpoints).subrange(0, count as int)[a] == #[trigger] abstractify_end_points(*endpoints).subrange(0, count as int)[b] ==> a == b,
                forall|b: int| 0 <= b < j && #[trigger] abstractify_end_points(*endpoints).subrange(0, count as int)[i as int] == #[trigger] abstractify_end_points(*endpoints).subrange(0, count as int)[b] ==> i as int == b,
            decreases count - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                proof {
                    reveal(seq_is_unique);
                    let s = abstractify_end_points(*endpoints).subrange(0, count as int);
                    assert(s[i as int] == s[j as int]);
                    assert(!seq_is_unique(s));
                }
                return false;
            }
            j = j + 1;
        }
        i = i + 1;
    };
    return true;
}

} // verus!
