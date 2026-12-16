Require Export NArith.
Require Import ZArith.
Require Import NatAux.

Open Scope N_scope.

Theorem Nle_le n m : (N.to_nat n <= N.to_nat m)%nat -> n <= m.
Proof.
case n; case m; unfold N.le; simpl; try (intros; discriminate).
intros p; elim p using Pind; simpl.
intros H1; inversion H1.
intros n1 _; rewrite nat_of_P_succ_morphism.
intros H1; inversion H1.
intros p1 p2 H1 H2; absurd (nat_of_P p2 > nat_of_P p1)%nat; auto with arith.
apply nat_of_P_gt_Gt_compare_morphism; auto.
Qed.

Theorem le_Nle n m : N.of_nat n <= N.of_nat m -> (n <= m)%nat.
Proof.
case n; case m; unfold N.le; simpl; auto with arith.
intros n1 H1; case H1; auto.
intros m1 n1 H1; case (Nat.le_gt_cases n1 m1); auto with arith.
intros H2; case H1.
apply nat_of_P_gt_Gt_compare_complement_morphism.
repeat rewrite nat_of_P_o_P_of_succ_nat_eq_succ; auto with arith.
Qed.

Definition N_within (value : N) (limit : option N) : Prop :=
  match limit with Some bound => value <= bound | None => True end.

Definition nat_within (value : nat) (limit : option nat) : Prop :=
  match limit with Some bound => (value <= bound)%nat | None => True end.

Theorem Nle_le_rev value limit :
  N_within value limit <->
  nat_within (N.to_nat value) (option_map N.to_nat limit).
Proof.
destruct limit as [bound |]; simpl.
- split.
  + intro H. apply le_Nle. now repeat rewrite N2Nat.id.
  + apply Nle_le.
- tauto.
Qed.
