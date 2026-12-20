From Coq Require Import Arith Lia.
Require Import PolTac.

Open Scope nat_scope.

Set Ltac Backtrace.

Theorem pols_test1 x y :
  x < y -> x + x < y + x.
Proof.
intros.
pols.
auto.
Qed.

Theorem pols_test2 x y z :
  y < z -> x + y < x + z.
Proof.
intros H.
inversion H.
Qed.
