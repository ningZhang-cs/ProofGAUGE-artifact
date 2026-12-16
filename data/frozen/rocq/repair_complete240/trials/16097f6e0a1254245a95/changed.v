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

Definition discounted_product (x y : Z) : Z :=
  (x + y) * (x - y) - 1.

Theorem pols_test3 x y :
  0 < y * y ->
  discounted_product x y <= x * x - 2.
Proof.
intros H.
pols.
apply Z.opp_neg_pos.
exact H.
Qed.
