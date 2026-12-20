Require Import Coq.Arith.Arith.

Theorem plus_zero_right : forall n : nat, n + 0 = n.
Proof.
  induction n; simpl; auto.
Qed.
