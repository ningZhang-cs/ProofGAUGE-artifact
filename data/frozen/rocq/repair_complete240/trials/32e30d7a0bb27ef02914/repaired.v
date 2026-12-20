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

Theorem polf_test1 x y :
  0 <= x -> 1 <= y -> x <= x * y /\ x <= (x * y) * y.
Proof.
intros Hx Hy.
assert (Hxy : x <= x * y).
{ replace x with (x * 1) at 1 by ring.
  apply Rmult_le_compat_l; assumption. }
split; [exact Hxy |].
assert (Hxy_nonneg : 0 <= x * y) by lra.
eapply Rle_trans; [exact Hxy |].
replace (x * y) with ((x * y) * 1) at 1 by ring.
apply Rmult_le_compat_l; assumption.
Qed.
