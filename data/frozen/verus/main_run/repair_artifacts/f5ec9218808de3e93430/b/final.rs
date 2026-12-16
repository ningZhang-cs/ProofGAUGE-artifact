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

    pub open spec fn write_seq(self, writes: Seq<(usize, usize)>) -> Self {
        writes.fold_left(self, |acc: PTMem, wr: (_, _)| acc.write(wr.0, wr.1))
    }

    pub proof fn lemma_write_seq(self, writes: Seq<(usize, usize)>)
        ensures #![trigger self.write_seq(writes)]
            self.write_seq(writes).pml4 == self.pml4,
            self.mem.dom().subset_of(self.write_seq(writes).mem.dom()),
            forall |addr: usize| self.mem.dom().contains(addr)
                && (forall |i: int| 0 <= i < writes.len() ==> writes[i].0 != addr)
                ==> self.write_seq(writes).mem[addr] == self.mem[addr],
    {
        self.lemma_write_seq_induct(writes);
    }

    proof fn lemma_write_seq_induct(self, writes: Seq<(usize, usize)>)
        ensures
            self.write_seq(writes).pml4 == self.pml4,
            self.mem.dom().subset_of(self.write_seq(writes).mem.dom()),
            forall |addr: usize| self.mem.dom().contains(addr)
                && (forall |i: int| 0 <= i < writes.len() ==> writes[i].0 != addr)
                ==> self.write_seq(writes).mem[addr] == self.mem[addr],
        decreases writes.len(),
    {
        if writes.len() > 0 {
            let prefix = writes.drop_last();
            self.lemma_write_seq_induct(prefix);
            let prior = self.write_seq(prefix);
            let last = writes.last();
            assert(self.write_seq(writes) == prior.write(last.0, last.1));
            assert(prior.mem.dom().subset_of(prior.write(last.0, last.1).mem.dom()));
            assert forall |addr: usize| self.mem.dom().contains(addr)
                && (forall |i: int| 0 <= i < writes.len() ==> writes[i].0 != addr)
                implies self.write_seq(writes).mem[addr] == self.mem[addr] by {
                assert forall |i: int| 0 <= i < prefix.len() implies prefix[i].0 != addr by {
                    assert(prefix[i] == writes[i]);
                }
                assert(last == writes[(writes.len() - 1) as int]);
                assert(last.0 != addr);
                assert(prior.mem[addr] == self.mem[addr]);
            }
        }
    }
}



}
