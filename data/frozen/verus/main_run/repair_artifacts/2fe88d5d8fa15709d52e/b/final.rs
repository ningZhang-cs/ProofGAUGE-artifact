use vstd::prelude::*;

fn main() {}

verus! {

pub struct AbstractEndPoint {
    pub id: Seq<u8>,
}

type ID = EndPoint;

pub struct EndPoint {
    pub id: Vec<u8>,
}

impl EndPoint {
    pub open spec fn view(self) -> AbstractEndPoint {
        AbstractEndPoint { id: self.id@ }
    }
}

pub trait VerusClone: Sized {}

pub enum Ordering {
    Less,
    Equal,
    Greater,
}

impl Ordering {
    pub open spec fn lt(self) -> bool {
        matches!(self, Ordering::Less)
    }

    #[verifier::external_body]
    pub const fn is_lt(self) -> (b: bool)
        ensures
            b == self.lt(),
    {
        unimplemented!()
    }
}

pub trait KeyTrait: Sized {
    spec fn cmp_spec(self, other: Self) -> Ordering;
}

spec fn sorted<K: KeyTrait>(s: Seq<K>) -> bool {
    forall|i, j| #![auto] 0 <= i < j < s.len() ==> s[i].cmp_spec(s[j]).lt()
}

struct StrictlyOrderedVec<K: KeyTrait> {
    v: Vec<K>,
}

impl<K: KeyTrait + VerusClone> StrictlyOrderedVec<K> {
    pub closed spec fn view(self) -> Seq<K> {
        self.v@
    }

    pub closed spec fn valid(self) -> bool {
        sorted(self@) && self@.no_duplicates()
    }
}

#[verifier::reject_recursive_types(K)]
struct StrictlyOrderedMap<K: KeyTrait + VerusClone> {
    keys: StrictlyOrderedVec<K>,
    vals: Vec<ID>,
    m: Ghost<Map<K, ID>>,
}

impl<K: KeyTrait + VerusClone> StrictlyOrderedMap<K> {
    pub closed spec fn view(self) -> Map<K, ID> {
        self.m@
    }

    pub closed spec fn map_valid(self) -> bool {
        &&& self.m@.dom().finite()
        &&& self.m@.dom() == self.keys@.to_set()
        &&& forall|k: K| #[trigger] self.m@.dom().contains(k) ==> exists|i: int|
            0 <= i < self.keys@.len() && self.keys@[i] == k && self.m@[k] == self.vals@[i]
    }

    pub closed spec fn valid(self) -> bool {
        &&& self.keys.valid()
        &&& self.keys@.len() == self.vals.len()
        &&& self.map_valid()
    }

    #[verifier::external_body]
    fn values_agree(&self, lo: usize, hi: usize, v: &ID) -> (ret: (bool, bool))
        requires
            self.valid(),
            0 <= lo <= hi < self.keys@.len(),
        ensures
            ret.0 == forall|i| #![auto] lo <= i <= hi ==> self.vals@[i]@ == v@,
            !ret.0 ==> (ret.1 == (self.vals@[hi as int]@ != v@ && forall|i|
                #![auto]
                lo <= i < hi ==> self.vals@[i]@ == v@)),
    {
        unimplemented!()
    }

    fn keys_in_index_range_agree(&self, lo: usize, hi: usize, v: &ID) -> (ret: (bool, bool))
        requires
            self.valid(),
            0 <= lo <= hi < self.keys@.len(),
        ensures
            ret.0 == forall|i| #![auto] lo <= i <= hi ==> self@[self.keys@[i]]@ == v@,
            !ret.0 ==> (ret.1 == (self@[self.keys@[hi as int]]@ != v@ && (forall|i|
                #![auto]
                lo <= i < hi ==> self@[self.keys@[i]]@ == v@))),
    {
        let (agree, almost) = self.values_agree(lo, hi, v);
        proof {
            assert forall|i: int| 0 <= i < self.keys@.len() implies
                #[trigger] self@[self.keys@[i]] == self.vals@[i] by {
                let k = self.keys@[i];
                assert(self.keys@.contains(k));
                assert(self.m@.dom().contains(k));
                let j = choose|j: int| 0 <= j < self.keys@.len()
                    && self.keys@[j] == k && self.m@[k] == self.vals@[j];
                assert(self.keys@.no_duplicates());
                assert(i == j);
            }
            assert forall|i: int| lo <= i <= hi implies
                #[trigger] self@[self.keys@[i]]@ == self.vals@[i]@ by {
                assert(self@[self.keys@[i]] == self.vals@[i]);
            }
            assert((forall|i: int| #![auto] lo <= i <= hi ==> self.vals@[i]@ == v@)
                == (forall|i: int| #![auto] lo <= i <= hi ==> self@[self.keys@[i]]@ == v@)) by {
                assert forall|i: int| lo <= i <= hi implies
                    (#[trigger] self.vals@[i]@ == v@) == (self@[self.keys@[i]]@ == v@) by {
                    assert(self@[self.keys@[i]] == self.vals@[i]);
                }
            }
            assert((forall|i: int| #![auto] lo <= i < hi ==> self.vals@[i]@ == v@)
                == (forall|i: int| #![auto] lo <= i < hi ==> self@[self.keys@[i]]@ == v@)) by {
                assert forall|i: int| lo <= i < hi implies
                    (#[trigger] self.vals@[i]@ == v@) == (self@[self.keys@[i]]@ == v@) by {
                    assert(self@[self.keys@[i]] == self.vals@[i]);
                }
            }
            assert(self@[self.keys@[hi as int]] == self.vals@[hi as int]);
        }
        let ret = (agree, almost);
        ret
    }
}

} // verus!
