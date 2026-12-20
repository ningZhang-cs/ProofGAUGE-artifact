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

Record scaling_inputs := {
  scale_amount : R;
  scale_factor : R
}.

Theorem polf_test1 (inputs : scaling_inputs) :
  0 <= scale_amount inputs -> 1 <= scale_factor inputs ->
  scale_amount inputs <= scale_amount inputs * scale_factor inputs.
Proof.
  intros Hx Hy.
  replace (scale_amount inputs) with (scale_amount inputs * 1) at 1 by apply Rmult_1_r.
  apply Rmult_le_compat_l; assumption.
Qed.
