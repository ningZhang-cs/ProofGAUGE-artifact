use vstd::prelude::*;

fn main() {}

verus!{

// File: spec_t/mmu/pt_mem.rs
pub struct PTMem {
    pub mem: Map<usize, usize>,
    pub pml4: usize,
}

proof fn prefix_read(m: PTMem, writes: Seq<(usize, usize)>, i: int, k: int)
    requires
        0 <= k <= writes.len(),
        0 <= i < writes.len(),
        forall|j| #![auto] 0 <= j < writes.len() && writes[j].0 == writes[i].0 ==> i == j,
    ensures
        k > i ==> m.write_seq(writes.subrange(0, k)).mem[writes[i].0] == PTMem::encoded_value(writes[i].1),
    decreases k,
{
    if k > 0 {
        prefix_read(m, writes, i, k - 1);
        let prefix = writes.subrange(0, k);
        assert(prefix.drop_last() =~= writes.subrange(0, k - 1));
        assert(prefix.last() == writes[k - 1]);
        reveal(Seq::fold_left);
        assert(m.write_seq(prefix) == m.write_seq(writes.subrange(0, k - 1)).write(writes[k - 1].0, writes[k - 1].1));
    }
}

impl PTMem {

    // Page-table entries are stored in a 12-bit field.
    pub open spec fn encoded_value(value: usize) -> usize { value % 4096 }

    pub fn encode_value(value: usize) -> (encoded: usize)
        ensures encoded == Self::encoded_value(value)
    {
        value % 4096
    }

    pub open spec fn write(self, addr: usize, value: usize) -> PTMem {
        PTMem {
            mem: self.mem.insert(addr, Self::encoded_value(value)),
            pml4: self.pml4,
        }
    }

    pub open spec fn write_seq(self, writes: Seq<(usize, usize)>) -> Self {
        writes.fold_left(self, |acc: PTMem, wr: (_, _)| acc.write(wr.0, wr.1))
    }

    pub proof fn lemma_write_seq_read(self, writes: Seq<(usize, usize)>, i: int)
        requires
            0 <= i < writes.len(),
            forall|j| #![auto] 0 <= j < writes.len() && writes[j].0 == writes[i].0 ==> i == j,
        ensures
            self.write_seq(writes).mem[writes[i].0] == Self::encoded_value(writes[i].1)
    {
        prefix_read(self, writes, i, writes.len() as int);
        assert(writes.subrange(0, writes.len() as int) =~= writes);
    }

}



}
