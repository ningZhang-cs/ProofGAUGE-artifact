Require Export Arith.
Require Import Lia.

Definition scale (p n : nat) : nat := p * n + n.

Theorem mult_lt_compat_l n m p : n < m -> scale p n < scale p m.
Proof.
  unfold scale.
  intros Hnm.
  nia.
Qed.
