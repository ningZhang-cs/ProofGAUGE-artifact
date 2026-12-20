Require Export Reals.

Open Scope R_scope.

Theorem Rplus_eq_compat_l a b c : b = c -> a + b = a + c.
Proof. congruence. Qed.

Require Import List.

Definition offset_total (offsets : list R) : R :=
  fold_right Rplus 0 offsets.

Theorem Rplus_neg_compat_l offsets b c :
  b <> c -> offset_total offsets + b <> offset_total offsets + c.
Proof.
  intros H E.
  apply H.
  apply (Rplus_eq_reg_l (offset_total offsets)).
  exact E.
Qed.
