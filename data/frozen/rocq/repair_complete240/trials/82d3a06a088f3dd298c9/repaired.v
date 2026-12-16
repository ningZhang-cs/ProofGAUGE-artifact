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

Theorem pols_test2 x y :
  y <= 0 -> x + y = x.
Proof.
intro H.
assert (y = 0) by lia.
subst y.
apply Nat.add_0_r.
Qed.
