Require Import Coq.Arith.Arith.

Theorem plus_zero_right : forall n : nat, n + 0 = n.
Proof.
  intro n.
  induction n as [| n IH].
  - reflexivity.
  - simpl.
    assert (n + 0 = n) as H by exact IH.
    rewrite H.
    reflexivity.
Qed.
