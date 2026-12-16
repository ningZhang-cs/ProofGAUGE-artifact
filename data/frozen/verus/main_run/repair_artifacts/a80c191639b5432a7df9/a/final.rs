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
    {
        self.lemma_write_seq_read_ind(writes, i);
    }

    proof fn lemma_write_seq_read_ind(self, writes: Seq<(usize, usize)>, i: int)
        requires
            0 <= i < writes.len(),
            forall|j| #![auto] 0 <= j < writes.len() && writes[j].0 == writes[i].0 ==> i == j,
        ensures
            self.write_seq(writes).mem.dom().contains(writes[i].0),
            self.write_seq(writes).mem[writes[i].0] == Self::encoded_value(writes[i].1),
        decreases writes.len(),
    {
        let prefix = writes.drop_last();
        if i < prefix.len() {
            assert forall|j| #![auto] 0 <= j < prefix.len() && prefix[j].0 == prefix[i].0 implies i == j by {
                assert(prefix[j] == writes[j]);
                assert(prefix[i] == writes[i]);
            }
            self.lemma_write_seq_read_ind(prefix, i);
            assert(writes.last() == writes[writes.len() - 1]);
            assert(writes.last().0 != writes[i].0);
        } else {
            assert(i == writes.len() - 1);
            assert(writes.last() == writes[i]);
        }
        reveal(Seq::fold_left);
    }

}



}
