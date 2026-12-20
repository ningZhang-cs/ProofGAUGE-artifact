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

Definition encode_true (_ : True) : bool := true.
Definition decode_true (b : bool) : option True :=
  if b then Some I else None.

Lemma True_finite:
  FiniteT True /\
  (forall t : True, decode_true (encode_true t) = Some t) /\
  decode_true false = None.
Proof.
  split.
  - apply (bij_finite (option False) True (fun _ => I)).
    + apply add_finite, empty_finite.
    + apply (intro_invertible _ (fun _ => None)).
      * intros [x|]; [destruct x | reflexivity].
      * intros []; reflexivity.
  - split.
    + intros []; reflexivity.
    + reflexivity.
Qed.
