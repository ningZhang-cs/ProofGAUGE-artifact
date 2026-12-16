Require Import Reals Lra.
Require Import PolTac.

Open Scope R_scope.

Theorem pols_test1 x y :
  x < y -> x + x < y + x.
Proof.
intros.
pols.
auto.
Qed.

Theorem pols_test2 x y :
  0 < y -> x < x + y.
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
auto with real.
Qed.

Theorem pols_test4 x y :
  x * x < y * y ->
  (x + y) * (x + y) < 2 * (x * y + y * y).
Proof.
intros.
pols.
auto.
Qed.

Theorem pols_test5 x y z :
  x * (z + 2) < y * (2 * x + 1) ->
  x * (z + y + 2) < y * (3 * x + 1).
Proof.
intros.
pols.
auto.
Qed.

Definition scale_clamped (x y : R) : R := x * Rmax 1 y.

Theorem polf_test1 x y :
  0 <= x -> x <= scale_clamped x y.
Proof.
  intros Hx.
  unfold scale_clamped.
  replace x with (x * 1) at 1 by apply Rmult_1_r.
  apply Rmult_le_compat_l; [exact Hx | apply Rmax_l].
Qed.
