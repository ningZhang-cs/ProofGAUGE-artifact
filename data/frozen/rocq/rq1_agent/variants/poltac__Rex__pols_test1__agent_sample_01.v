Require Import Reals.
Require Import PolTac.

Open Scope R_scope.

Theorem pols_test1 x y :
  x < y -> x + x < y + x.
Proof.
  intro H.
  apply Rplus_lt_compat_r.
  exact H.
Qed.
