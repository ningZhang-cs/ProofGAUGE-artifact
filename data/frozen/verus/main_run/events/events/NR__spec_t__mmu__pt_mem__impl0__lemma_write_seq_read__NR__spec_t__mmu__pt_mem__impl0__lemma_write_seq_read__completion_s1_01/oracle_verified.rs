use vstd::prelude::*;

fn main() {}

verus!{

// File: spec_t/mmu/pt_mem.rs
pub struct PTMem {
    pub mem: Map<usize, usize>,
    pub pml4: usize,
}

impl PTMem {

    pub open spec fn write(self, addr: usize, value: usize) -> PTMem {
        PTMem {
            mem: self.mem.insert(addr, value),
            pml4: self.pml4,
        }
    }

    pub open spec fn write_seq(self, writes: Seq<(usize, usize)>) -> Self
        decreases writes.len(),
    {
        if writes.len() == 0 {
            self
        } else {
            let prefix = writes.drop_last();
            let last = writes.last();
            self.write_seq(prefix).write(last.0, last.1)
        }
    }

    pub proof fn lemma_write_seq_read(self, writes: Seq<(usize, usize)>, i: int)
        requires
            0 <= i < writes.len(),
            forall|j| #![auto] 0 <= j < writes.len() && writes[j].0 == writes[i].0 ==> i == j,
        ensures
            self.write_seq(writes).mem[writes[i].0] == writes[i].1
        decreases writes.len(),
    {
        let prefix = writes.drop_last();
        let last_index = (writes.len() - 1) as int;
        if i == last_index {
            assert(writes.last() == writes[i]);
        } else {
            assert(0 <= i < prefix.len());
            assert forall|j: int| 0 <= j < prefix.len() && prefix[j].0 == prefix[i].0 implies i == j by {
                assert(prefix[j] == writes[j]);
                assert(prefix[i] == writes[i]);
            }
            self.lemma_write_seq_read(prefix, i);
            assert(prefix[i] == writes[i]);
            assert(writes.last() == writes[last_index]);
            assert(writes[last_index].0 != writes[i].0);
        }
    }

}



}
