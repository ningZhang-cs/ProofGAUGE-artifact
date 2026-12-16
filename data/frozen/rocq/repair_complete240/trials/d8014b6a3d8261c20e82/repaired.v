Require Export Arith.

Theorem mult_lt_compat_l n m p :
  n < m -> p * n <= p * m /\ (0 < p -> p * n < p * m).
Proof.
  intros Hnm.
  split.
  - apply Nat.mul_le_mono_l. apply Nat.lt_le_incl. exact Hnm.
  - intros Hp. apply Nat.mul_lt_mono_pos_l; assumption.
Qed.
