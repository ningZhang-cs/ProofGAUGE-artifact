Require Export Arith.
Require Import Lia.

Theorem mult_lt_compat_l n m p :
  p * n < p * m <-> n < m /\ 0 < p.
Proof.
  split; intros H; nia.
Qed.
