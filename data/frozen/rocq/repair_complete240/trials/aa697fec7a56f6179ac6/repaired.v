Require Export Arith.
Require Import Lia.

Definition scale (p n : nat) : nat := p * n + n.

Theorem mult_lt_compat_l n m p : n < m -> scale p n < scale p m.
Proof.
  intros Hnm.
  unfold scale.
  apply Nat.add_le_lt_mono.
  - apply Nat.mul_le_mono_l. lia.
  - exact Hnm.
Qed.
