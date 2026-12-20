use vstd::prelude::*;

fn main() {}

verus!{

// File: spec_t/mmu/pt_mem.rs
pub struct PTMem {
    pub mem: Map<usize, usize>,
    pub pml4: usize,
}

pub open spec fn writable(addr: usize, pml4: usize) -> bool {
    addr != pml4
}

// Executable guard used when applying page-table writes.
pub fn should_write(addr: usize, pml4: usize) -> (allowed: bool)
    ensures allowed == writable(addr, pml4),
{
    addr != pml4
}

impl PTMem {

    pub open spec fn write(self, addr: usize, value: usize) -> PTMem {
        PTMem {
            mem: if writable(addr, self.pml4) { self.mem.insert(addr, value) } else { self.mem },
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
            self.write_seq(writes).mem.dom().contains(self.pml4) == self.mem.dom().contains(self.pml4),
            self.mem.dom().contains(self.pml4) ==> self.write_seq(writes).mem[self.pml4] == self.mem[self.pml4],
    {
        lemma_write_seq_induct(self, writes);
    }
}

proof fn lemma_write_seq_induct(mem: PTMem, writes: Seq<(usize, usize)>)
    ensures
        mem.write_seq(writes).pml4 == mem.pml4,
        mem.mem.dom().subset_of(mem.write_seq(writes).mem.dom()),
        mem.write_seq(writes).mem.dom().contains(mem.pml4) == mem.mem.dom().contains(mem.pml4),
        mem.mem.dom().contains(mem.pml4) ==> mem.write_seq(writes).mem[mem.pml4] == mem.mem[mem.pml4],
    decreases writes.len(),
{
    if writes.len() > 0 {
        let prefix = writes.drop_last();
        lemma_write_seq_induct(mem, prefix);
        let previous = mem.write_seq(prefix);
        let last = writes.last();
        assert(mem.write_seq(writes) == previous.write(last.0, last.1));
        assert(previous.mem.dom().subset_of(previous.write(last.0, last.1).mem.dom()));
    }
}


}
