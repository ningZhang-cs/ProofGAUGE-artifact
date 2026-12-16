Require Import ZArith.
Require Import Lia.
Require Import PolTac.

Open Scope Z_scope.

Theorem pols_test1 x y :
  x < y -> x + x < y + x.
Proof.
intros.
pols.
auto.
Qed.

Theorem pols_test2 x y :
  y < 0 -> x + y < x.
Proof.
intros.
pols.
auto.
Qed.

Theorem pols_test3 x y :
  0 < y * y ->
  (x + y) * (x - y) < x * x /\
  x * x - (x + y) * (x - y) = y * y.
Proof.
intros H.
pols.
apply Z.opp_neg_pos.
exact H.
Qed.
