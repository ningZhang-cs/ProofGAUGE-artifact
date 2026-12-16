Require Export Arith.

Definition scale (p n : nat) : nat := Nat.iter n (Nat.add p) 0.

Theorem mult_lt_compat_l n m p :
  n < m -> 0 < p -> scale p n < scale p m.
Proof.
  intros Hnm Hp.
  apply Nat.mul_lt_mono_pos_l; assumption.
Qed.
