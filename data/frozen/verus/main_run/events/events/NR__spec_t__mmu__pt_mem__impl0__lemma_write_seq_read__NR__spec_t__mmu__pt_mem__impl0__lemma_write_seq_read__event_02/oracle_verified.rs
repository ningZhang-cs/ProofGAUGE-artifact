use vstd::prelude::*;

fn main() {}

verus!{

// File: spec_t/mmu/pt_mem.rs
pub struct PTMem {
    pub mem: Map<usize, usize>,
    pub pml4: usize,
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
        decreases writes.len()
    {
        let last = (writes.len() - 1) as int;
        let prefix = writes.subrange(0, last);
        assert(writes == prefix.push(writes[last]));
        assert(self.write_seq(writes) == self.write_seq(prefix).write(writes[last].0, writes[last].1));
        if i != last {
            self.lemma_write_seq_read(prefix, i);
        }
    }

}



}
