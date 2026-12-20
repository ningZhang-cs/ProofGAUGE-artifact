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
  - eapply bij_finite with (X := option False) (f := fun _ => I).
    + apply add_finite. apply empty_finite.
    + eapply intro_invertible with (g := fun _ : True => @None False).
      * intros [f |]; [destruct f | reflexivity].
      * intros []. reflexivity.
  - intros T HT.
    eapply bij_finite with (X := option T)
      (f := fun x => match x with Some t => inr t | None => inl I end).
    + apply add_finite. exact HT.
    + eapply intro_invertible with
        (g := fun x => match x with inl _ => None | inr t => Some t end).
      * intros [t |]; reflexivity.
      * intros [[] | t]; reflexivity.
Qed.
