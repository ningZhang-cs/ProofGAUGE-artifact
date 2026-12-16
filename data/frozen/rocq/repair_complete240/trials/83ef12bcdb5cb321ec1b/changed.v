Require Import Reals.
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
  0 <= x -> 1 <= y -> x <= x * y.
Proof.
intros.
polf.
Qed.

Theorem polf_test2 x y :
  0 < x -> x <= x * y -> 1 <= y.
Proof.
intros H1 H2.
hyp_polf H2.
Qed.

Theorem polr_test1 x y z :
  x + z < y ->
  x + y + z < 2 * y.
Proof.
intros H.
polr H.
pols.
auto.
pols.
auto with real.
Qed.

Definition nonpositive_scale (t : R) : R :=
  if Rlt_dec t 0 then t else 0.

Theorem polr_test2 x y z t u :
  y = u -> x + z < y ->
  2 * y * nonpositive_scale t <=
    x * nonpositive_scale t + nonpositive_scale t * u + z * nonpositive_scale t /\
  (t < 0 -> 2 * y * nonpositive_scale t <
    x * nonpositive_scale t + nonpositive_scale t * u + z * nonpositive_scale t).
Proof.
intros Ht Hy H.
subst u.
assert (Hpos : 0 < -t).
{ replace 0 with (- 0) by ring. apply Ropp_lt_contravar. exact Ht. }
pose proof (Rmult_lt_compat_r (-t) (x + z) y Hpos H) as Hprod.
apply Ropp_lt_contravar in Hprod.
replace (2 * y * t) with (- (y * -t) + y * t) by ring.
replace (x * t + t * y + z * t) with (- ((x + z) * -t) + y * t) by ring.
apply Rplus_lt_compat_r. exact Hprod.
Qed.
