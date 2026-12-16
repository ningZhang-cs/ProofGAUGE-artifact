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
        decreases match writes { None => 0, Some(batch) => batch.len() },
    {
        if let Some(batch) = writes {
            if batch.len() > 0 {
                let prefix = batch.drop_last();
                self.lemma_write_seq(Some(prefix));
                assert(self.write_seq(writes) == self.write_seq(Some(prefix)).write(batch.last().0, batch.last().1));
                assert forall |a: usize| self.mem.dom().contains(a) implies self.write_seq(writes).mem.dom().contains(a) by {
                    assert(self.write_seq(Some(prefix)).mem.dom().contains(a));
                }
            }
        }
    }
}



}
