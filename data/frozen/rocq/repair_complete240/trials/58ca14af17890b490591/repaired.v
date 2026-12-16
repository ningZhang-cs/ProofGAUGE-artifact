From Coq Require Import Setoid CMorphisms.
From Coq Require Relation_Definitions.
From mathcomp Require Import all_ssreflect.
From GraphTheory Require Import edone preliminaries.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** * Bijections between Types  *)

Set Primitive Projections.
Record bij (A B: Type): Type := Bij
  { bij_fwd:> A -> B;
    bij_bwd: B -> A;
    bijK: cancel bij_fwd bij_bwd;
    bijK': cancel bij_bwd bij_fwd }.
Notation "h '^-1'" := (bij_bwd h). 

(** Facts about Bijections *)

Lemma bij_bijective A B (f : bij A B) :
  bijective f /\ bijective f^-1.
Proof.
split.
- exists (bij_bwd f); [exact: bijK | exact: bijK'].
- exists (bij_fwd f); [exact: bijK' | exact: bijK].
Qed.
