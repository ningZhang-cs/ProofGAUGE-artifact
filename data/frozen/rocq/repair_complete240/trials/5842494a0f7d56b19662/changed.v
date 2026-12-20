Require Export Arith.

Theorem mult_lt_compat_l n m p :
  p * n < p * m <-> n < m /\ 0 < p.
Proof.
  intros Hnm Hp.
  apply (proj1 (Nat.mul_lt_mono_pos_l p n m Hp)).
  exact Hnm.
Qed.
