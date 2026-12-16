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
  FiniteT True /\ forall T : Type, FiniteT T -> FiniteT (True + T).
Proof.
  split.
  - apply (bij_finite (option False) True (fun _ => I)).
    + apply add_finite, empty_finite.
    + apply (intro_invertible _ (fun _ => None)).
      * intros [x|]; [destruct x | reflexivity].
      * intros []; reflexivity.
  - intros T HT.
    apply (bij_finite (option T) (True + T)
      (fun x => match x with Some t => inr t | None => inl I end)).
    + apply add_finite, HT.
    + apply (intro_invertible _
        (fun x => match x with inl _ => None | inr t => Some t end)).
      * intros [t|]; reflexivity.
      * intros [[]|t]; reflexivity.
Qed.
