Require Export Arith.
Require Import Lia.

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

Record scaled_nat : Type := {
  scale_factor : nat;
  scale_operand : nat
}.

Definition scaled_value (x : scaled_nat) : nat :=
  scale_factor x * scale_operand x.

Theorem mult_lt_compat_rev_l2 (x y : scaled_nat) :
  scale_factor x = scale_factor y ->
  scaled_value x < scaled_value y ->
  scale_operand x < scale_operand y.
Proof.
intros Hfactor Hvalue.
unfold scaled_value in Hvalue.
rewrite <- Hfactor in Hvalue.
apply (proj2 (Nat.mul_lt_mono_pos_l (scale_factor x)
  (scale_operand x) (scale_operand y)
  (mult_lt_compat_rev_l1 (scale_operand x) (scale_operand y)
    (scale_factor x) Hvalue))).
exact Hvalue.
Qed.
