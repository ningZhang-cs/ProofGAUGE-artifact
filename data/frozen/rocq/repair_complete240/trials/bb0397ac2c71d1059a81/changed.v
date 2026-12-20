From Coq Require Import Arith Lia ZArith.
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

Theorem pols_test2 (x y : Z) :
  (y < 0)%Z -> (x + y < x)%Z.
Proof.
intros H.
inversion H.
Qed.
