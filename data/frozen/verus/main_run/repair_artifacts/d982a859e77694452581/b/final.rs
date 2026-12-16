use vstd::prelude::*;

fn main() {}

verus! {

pub trait VerusClone: Sized {}

pub struct EndPoint {
    pub id: Vec<u8>,
}

type ID = EndPoint;

pub enum Ordering {
    Less,
    Equal,
    Greater,
}

impl Ordering {
    pub open spec fn lt(self) -> bool {
        matches!(self, Ordering::Less)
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

    #[verifier::external_body]
    fn new() -> (v: Self)
        ensures
            v@ == Seq::<K>::empty(),
            v.valid(),
    {
        unimplemented!()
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
        &&& forall|i|
            0 <= i < self.keys@.len() ==> #[trigger] (self.m@[self.keys@.index(i)])
                == self.vals@.index(i)
    }

    pub closed spec fn valid(self) -> bool {
        &&& self.keys.valid()
        &&& self.keys@.len() == self.vals.len()
        &&& self.map_valid()
    }

    fn new(key: K, val: ID) -> (s: Self)
        ensures
            s.valid(),
            s@ == Map::<K, ID>::empty().insert(key, val),
    {
        let ghost m_ghost: Map<K, ID> = Map::<K, ID>::empty().insert(key, val);
        let mut keys = StrictlyOrderedVec::new();
        assert(keys.v@ == Seq::<K>::empty());
        keys.v.push(key);
        assert(keys@ =~= seq![key]);
        let mut vals = Vec::new();
        vals.push(val);
        let m = Ghost(m_ghost);
        let ret = StrictlyOrderedMap { keys, vals, m };
        proof {
            assert forall|x: K| ret.keys@.to_set().contains(x) <==> x == key by {
                if ret.keys@.to_set().contains(x) {
                    let i = choose|i: int| 0 <= i < ret.keys@.len() && ret.keys@[i] == x;
                    assert(i == 0);
                } else if x == key {
                    assert(ret.keys@[0] == x);
                    assert(ret.keys@.contains(x));
                }
            }
            assert(ret.keys@.to_set() =~= Set::<K>::empty().insert(key));
            assert(ret.m@.dom() =~= ret.keys@.to_set());
        }
        ret
    }
}

} // verus!
