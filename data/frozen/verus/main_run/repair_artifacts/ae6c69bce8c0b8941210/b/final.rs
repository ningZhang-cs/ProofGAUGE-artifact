use vstd::prelude::*;

fn main() {}

verus!{

// File: spec_t/mmu/pt_mem.rs
pub struct PTMem {
    pub mem: Map<usize, usize>,
    pub pml4: usize,
}

pub struct PTWrite {
    pub addr: usize,
    pub value: usize,
}

impl PTMem {

    pub open spec fn write(self, addr: usize, value: usize) -> PTMem {
        PTMem {
            mem: self.mem.insert(addr, value),
            pml4: self.pml4,
        }
    }

    pub open spec fn write_seq(self, writes: Seq<PTWrite>) -> Self {
        writes.fold_left(self, |acc: PTMem, wr: PTWrite| acc.write(wr.addr, wr.value))
    }

    pub proof fn lemma_write_seq(self, writes: Seq<PTWrite>)
        ensures #![trigger self.write_seq(writes)]
            self.write_seq(writes).pml4 == self.pml4,
            self.mem.dom().subset_of(self.write_seq(writes).mem.dom()),
    {
        self.lemma_write_seq_induct(writes);
    }

    proof fn lemma_write_seq_induct(self, writes: Seq<PTWrite>)
        ensures
            self.write_seq(writes).pml4 == self.pml4,
            self.mem.dom().subset_of(self.write_seq(writes).mem.dom()),
        decreases writes.len(),
    {
        if writes.len() > 0 {
            let prefix = writes.drop_last();
            self.lemma_write_seq_induct(prefix);
            let prior = self.write_seq(prefix);
            let last = writes.last();
            assert(self.write_seq(writes) == prior.write(last.addr, last.value));
            assert(prior.mem.dom().subset_of(prior.write(last.addr, last.value).mem.dom()));
        }
    }
}



}
