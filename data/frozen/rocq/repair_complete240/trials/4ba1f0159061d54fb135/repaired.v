Require Export Arith.

Definition scale (p n : nat) : nat := Nat.iter n (Nat.add p) 0.

Theorem mult_lt_compat_l n m p :
  n < m -> 0 < p -> scale p n < scale p m.
Proof.
  intros Hnm Hp.
  assert (Hscale : forall k, scale p k = p * k).
  { intro k; induction k as [|k IH].
    - unfold scale; simpl. symmetry; apply Nat.mul_0_r.
    - unfold scale in *; simpl Nat.iter.
      rewrite IH, Nat.mul_succ_r. apply Nat.add_comm. }
  rewrite !Hscale.
  apply Nat.mul_lt_mono_pos_l; assumption.
Qed.
