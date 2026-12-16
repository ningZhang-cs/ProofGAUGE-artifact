Require Import Reals.
Require Import PolTac.
Require Import Lra.

Open Scope R_scope.

Theorem pols_test1 x y :
  x <= y -> x + x <= y + x.
Proof.
  intros H.
  lra.
Qed.
