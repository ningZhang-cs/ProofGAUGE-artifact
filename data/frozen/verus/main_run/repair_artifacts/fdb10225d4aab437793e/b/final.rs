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

    pub open spec fn write_seq(self, writes: Option<Seq<(usize, usize)>>) -> Self {
        match writes {
            None => self,
            Some(batch) => batch.fold_left(self, |acc: PTMem, wr: (_, _)| acc.write(wr.0, wr.1)),
        }
    }

    pub proof fn lemma_write_seq(self, writes: Option<Seq<(usize, usize)>>)
        ensures #![trigger self.write_seq(writes)]
            self.write_seq(writes).pml4 == self.pml4,
            self.mem.dom().subset_of(self.write_seq(writes).mem.dom()),
            writes.is_none() ==> self.write_seq(writes) == self,
    {
        match writes {
            None => {},
            Some(batch) => self.lemma_write_seq_induct(batch),
        }
    }

    proof fn lemma_write_seq_induct(self, writes: Seq<(usize, usize)>)
        ensures
            self.write_seq(Some(writes)).pml4 == self.pml4,
            self.mem.dom().subset_of(self.write_seq(Some(writes)).mem.dom()),
        decreases writes.len(),
    {
        if writes.len() > 0 {
            let prefix = writes.drop_last();
            self.lemma_write_seq_induct(prefix);
            let prior = self.write_seq(Some(prefix));
            let last = writes.last();
            assert(self.write_seq(Some(writes)) == prior.write(last.0, last.1));
            assert(prior.mem.dom().subset_of(prior.write(last.0, last.1).mem.dom()));
        }
    }
}



}
