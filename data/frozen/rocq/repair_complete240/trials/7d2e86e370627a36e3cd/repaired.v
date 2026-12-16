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
  destruct p as [px py], q as [qx qy].
  intros H E. apply H.
  unfold translate_point in E; simpl in E.
  injection E as Hx Hy.
  assert (px = qx) by (eapply Rplus_eq_reg_l; exact Hx).
  congruence.
Qed.
