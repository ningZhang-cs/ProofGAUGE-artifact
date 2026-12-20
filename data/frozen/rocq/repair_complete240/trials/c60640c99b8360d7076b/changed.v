Require Export Arith.

Theorem mult_lt_compat_l n m p :
  n < m -> p * n <= p * m /\ (0 < p -> p * n < p * m).
Proof.
  intros Hnm Hp.
  apply (proj1 (Nat.mul_lt_mono_pos_l p n m Hp)).
  exact Hnm.
Qed.
