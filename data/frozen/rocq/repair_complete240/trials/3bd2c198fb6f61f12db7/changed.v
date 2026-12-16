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

Definition balance_check (x y z : Z) : bool :=
  Z.eqb (2 * z - (x + y * (y + z))) 0.

Theorem pols_test5 x y z :
  balance_check x y z = true <->
  2 * x + y * (y + z) = (x + z) + z.
Proof.
  intros H.
  replace ((x + z) + z) with (x + 2 * z) by ring.
  rewrite <- H.
  ring.
Qed.
