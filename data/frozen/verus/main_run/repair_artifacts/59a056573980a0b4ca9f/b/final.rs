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
    proof { reveal(seq_is_unique); }
    let mut i: usize = 0;
    while i < endpoints.len()
        invariant
            i <= endpoints.len(),
            forall|a: int, b: int| 0 <= a < i && 0 <= b < endpoints.len()
                && a != b ==> abstractify_end_points(*endpoints)[a] != abstractify_end_points(*endpoints)[b],
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                i < endpoints.len(),
                j <= endpoints.len(),
                forall|a: int, b: int| 0 <= a < i && 0 <= b < endpoints.len()
                    && a != b ==> abstractify_end_points(*endpoints)[a] != abstractify_end_points(*endpoints)[b],
                forall|b: int| 0 <= b < j && i as int != b ==>
                    abstractify_end_points(*endpoints)[i as int] != abstractify_end_points(*endpoints)[b],
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                proof {
                    reveal(seq_is_unique);
                    let s = abstractify_end_points(*endpoints);
                    assert(s[i as int] == s[j as int]);
                    let (earlier, later) = if i < j {
                        (i as int, j as int)
                    } else {
                        (j as int, i as int)
                    };
                    assert(0 <= earlier < later < s.len());
                    assert(s.subrange(0, later)[earlier] == s[earlier]);
                    assert(s.subrange(0, later).contains(s[later]));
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
