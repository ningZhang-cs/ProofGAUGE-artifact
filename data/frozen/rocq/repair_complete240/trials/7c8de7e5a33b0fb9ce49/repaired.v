Require Export Ensembles.
Require Import EnsemblesImplicit.
Require Export Image.
Require Import ImageImplicit.
Require Export Finite_sets.
Require Export FunctionProperties.
Require Import DecidableDec.
Require Import ProofIrrelevance.
Require Import Description.

Set Asymmetric Patterns.

Inductive FiniteT : Type -> Prop :=
  | empty_finite: FiniteT False
  | add_finite: forall T:Type, FiniteT T -> FiniteT (option T)
  | bij_finite: forall (X Y:Type) (f:X->Y), FiniteT X ->
    invertible f -> FiniteT Y.

Lemma True_finite:
  FiniteT True /\ invertible (fun _ : option False => I).
Proof.
  assert (H : invertible (fun _ : option False => I)).
  { apply (intro_invertible _ (fun _ => None)).
    - intros [x|]; [destruct x | reflexivity].
    - intros []; reflexivity. }
  split.
  - apply (bij_finite (option False) True (fun _ => I)).
    + apply add_finite, empty_finite.
    + exact H.
  - exact H.
Qed.
