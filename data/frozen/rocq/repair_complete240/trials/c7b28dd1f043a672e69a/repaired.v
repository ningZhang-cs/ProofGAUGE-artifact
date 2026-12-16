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

Theorem mult_lt_compat_rev_l2 n m p :
  p * n < p * m <-> 0 < p /\ n < m.
Proof.
  split.
  - intro H. split.
    + exact (mult_lt_compat_rev_l1 n m p H).
    + apply Nat.lt_nge. intro Hle.
      apply (Nat.lt_irrefl (p * n)).
      eapply Nat.lt_le_trans; [exact H |].
      apply Nat.mul_le_mono_l. exact Hle.
  - intros [Hp Hnm]. apply mult_lt_compat_l; assumption.
Qed.
