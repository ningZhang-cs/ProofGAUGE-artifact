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

Definition scaled_lt (p n m : nat) : bool :=
  if p =? 0 then false else n <? m.

Theorem mult_lt_compat_rev_l2 n m p :
  scaled_lt p n m = true <-> p * n < p * m.
Proof.
  unfold scaled_lt.
  destruct p as [|p].
  - simpl. lia.
  - simpl (S p =? 0).
    rewrite Nat.ltb_lt.
    split.
    + intro H. apply mult_lt_compat_l; lia.
    + intro H. nia.
Qed.
