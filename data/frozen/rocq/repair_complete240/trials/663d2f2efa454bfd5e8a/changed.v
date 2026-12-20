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

Require Import List.
Import ListNotations.

Definition FiniteT (T : Type) : Prop :=
  exists elements : list T, forall x : T, In x elements.

Lemma True_finite: FiniteT True.
Proof.
  apply (bij_finite (option False) True (fun _ => I)).
  - apply add_finite, empty_finite.
  - apply (intro_invertible _ (fun _ => None)).
    + intros [x|]; [destruct x | reflexivity].
    + intros []; reflexivity.
Qed.
