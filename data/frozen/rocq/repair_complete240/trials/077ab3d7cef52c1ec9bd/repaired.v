Require Import ZArith.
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
  (x + y) * (x - y) < x * x.
Proof.
intros.
pols.
auto with zarith.
Qed.

Theorem pols_test4 x y :
  x * x < y * y ->
  (x + y) * (x + y) < 2 * (x * y + y * y).
Proof.
intros.
pols.
auto.
Qed.

Record balance_inputs := {
  balance_x : Z;
  balance_y : Z;
  balance_z : Z
}.

Theorem pols_test5 (b : balance_inputs) :
  balance_x b + balance_y b * (balance_y b + balance_z b) = 2 * balance_z b ->
  2 * balance_x b + balance_y b * (balance_y b + balance_z b) =
    (balance_x b + balance_z b) + balance_z b.
Proof.
  intros H.
  replace ((balance_x b + balance_z b) + balance_z b)
    with (balance_x b + 2 * balance_z b) by ring.
  rewrite <- H.
  ring.
Qed.
