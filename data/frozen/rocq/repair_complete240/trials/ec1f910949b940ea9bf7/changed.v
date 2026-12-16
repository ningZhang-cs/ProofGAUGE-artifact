Require Export Reals.

Open Scope R_scope.

Theorem Rplus_eq_compat_l a b c : b = c -> a + b = a + c.
Proof. congruence. Qed.

Record RPoint := mkRPoint { horizontal : R; vertical : R }.

Definition translate_point (a : R) (p : RPoint) : RPoint :=
  mkRPoint (a + horizontal p) (vertical p).

Theorem Rplus_neg_compat_l a p q :
  p <> q -> translate_point a p <> translate_point a q.
Proof.
  intros H E.
  apply H.
  apply (Rplus_eq_reg_l a).
  exact E.
Qed.
