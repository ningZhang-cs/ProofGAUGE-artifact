Require Export Arith.
Require Import Lia.

Definition scale (p n : nat) : nat := Nat.iter n (Nat.add p) 0.

Theorem mult_lt_compat_l n m p :
  n < m -> 0 < p -> scale p n < scale p m.
Proof.
  intros Hnm Hp.
  assert (Hscale : forall k, scale p k = p * k).
  { intro k. induction k as [|k IH].
    - unfold scale. simpl. lia.
    - unfold scale in *. simpl. rewrite IH. lia. }
  rewrite !Hscale.
  apply (proj1 (Nat.mul_lt_mono_pos_l p n m Hp)).
  exact Hnm.
Qed.
