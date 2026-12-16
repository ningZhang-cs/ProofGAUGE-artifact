Require Export Arith.

Theorem mult_lt_compat_l n m p :
  n < m -> p * n <= p * m /\ (0 < p -> p * n < p * m).
Proof.
  intros Hnm.
  split.
  - apply Nat.mul_le_mono_l.
    now apply Nat.lt_le_incl.
  - intros Hp.
    apply (proj1 (Nat.mul_lt_mono_pos_l p n m Hp)).
    exact Hnm.
Qed.
