Require Export Arith.

Theorem mult_lt_compat_l n m p : n < m -> 0 < p -> p * n < p * m.
Proof.
intros H H1; repeat rewrite (Nat.mul_comm p); apply Nat.mul_lt_mono_pos_r; auto.
Qed.

Theorem mult_ge_compat_l n m p : n >= m -> p * n >= p * m.
Proof. intros H; auto with arith. Qed.

Theorem mult_gt_compat_l n m p : n > m -> p > 0 -> p * n > p * m.
Proof. intros H H1; red; apply mult_lt_compat_l; auto. Qed.

Theorem mult_lt_compat_rev_l1 n m p : p * n < p * m -> 0 < p.
Proof. case p; auto with arith. Qed.

Theorem mult_lt_compat_rev_l2 n m p : p * n < p * m -> n < m.
Proof.
intros H; case (Nat.le_gt_cases m n); auto with arith; intros H1.
absurd (p * n < p * m); auto with arith.
apply Nat.le_ngt; apply Nat.mul_le_mono_l; auto.
Qed.

Theorem mult_gt_compat_rev_l1 n m p : p * n > p * m -> p > 0.
Proof. case p; auto with arith. Qed.

Theorem mult_gt_compat_rev_l2 n m p : p * n > p * m -> n > m.
Proof.
intros H; case (Nat.le_gt_cases n m); auto with arith; intros H1.
absurd (p * n > p * m); auto with arith.
Qed.

Theorem mult_le_compat_rev_l n m p : p * n <= p * m -> 0 < p -> n <= m.
Proof.
intros H H1; case (Nat.le_gt_cases n m); auto with arith.
intros H2; absurd (p * n <= p * m); auto with arith.
apply Nat.lt_nge; apply mult_lt_compat_l; auto.
Qed.

Record positive_factor : Type := {
  factor_value : nat;
  factor_positive : 0 < factor_value
}.

Theorem mult_ge_compat_rev_l n m (p : positive_factor) :
  factor_value p * n >= factor_value p * m -> n >= m.
Proof.
intros H; apply (mult_le_compat_rev_l m n (factor_value p)).
- exact H.
- exact (factor_positive p).
Qed.
