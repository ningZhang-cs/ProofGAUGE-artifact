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
  exists [I].
  intros [].
  simpl. auto.
Qed.
