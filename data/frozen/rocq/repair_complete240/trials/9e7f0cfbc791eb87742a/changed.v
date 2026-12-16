Require Export Reals.

Open Scope R_scope.

Theorem Rplus_eq_compat_l a b c : b = c -> a + b = a + c.
Proof. congruence. Qed.

Theorem Rplus_neg_compat_l a b c :
  b <> c <-> a + b <> a + c.
Proof.
  intros H E.
  apply H.
  apply (Rplus_eq_reg_l a).
  exact E.
Qed.
