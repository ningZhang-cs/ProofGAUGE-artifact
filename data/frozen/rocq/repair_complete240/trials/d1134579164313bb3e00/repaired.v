Require Export NArith.
Require Import ZArith.
Require Import NatAux.
Require Import PeanoNat.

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

Definition N_cap (value limit : N) : N :=
  if N.leb value limit then value else limit.

Theorem Nle_le_rev value limit :
  N.to_nat (N_cap value limit) = Nat.min (N.to_nat value) (N.to_nat limit) /\
  (N.to_nat (N_cap value limit) <= N.to_nat limit)%nat.
Proof.
assert (convert_le : forall a b : N, a <= b ->
  (N.to_nat a <= N.to_nat b)%nat).
{ intros a b H. apply le_Nle. now repeat rewrite N2Nat.id. }
unfold N_cap.
destruct (N.leb value limit) eqn:Hcap.
- apply N.leb_le in Hcap.
  pose proof (convert_le value limit Hcap) as Hnat.
  split; [symmetry; now apply Nat.min_l | exact Hnat].
- apply N.leb_gt in Hcap.
  pose proof (convert_le limit value (N.lt_le_incl _ _ Hcap)) as Hnat.
  split; [symmetry; now apply Nat.min_r | apply Nat.le_refl].
Qed.
