Require Export Reals.

Open Scope R_scope.

Theorem Rplus_eq_compat_l a b c : b = c -> a + b = a + c.
Proof. congruence. Qed.

Definition signed_translate (forward : bool) (a x : R) : R :=
  if forward then a + x else (- a) + x.

Theorem Rplus_neg_compat_l forward a b c :
  b <> c -> signed_translate forward a b <> signed_translate forward a c.
Proof.
  intros H E.
  apply H.
  destruct forward; simpl in E.
  - apply (Rplus_eq_reg_l a). exact E.
  - apply (Rplus_eq_reg_l (- a)). exact E.
Qed.
