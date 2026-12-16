From Coq Require Import Setoid CMorphisms.
From Coq Require Relation_Definitions.
From mathcomp Require Import all_ssreflect.
From GraphTheory Require Import edone preliminaries.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** * Bijections between Types *)
Set Primitive Projections.
Record bij (A B : Type) : Type := Bij
  { bij_fwd :> A -> B;
    bij_bwd : B -> A;
    bij_laws : cancel bij_fwd bij_bwd /\ cancel bij_bwd bij_fwd }.
Notation "h '^-1'" := (bij_bwd h).

(** Facts about Bijections *)
Lemma bij_bijective A B (f : bij A B) : bijective f.
Proof.
exists (bij_bwd f); [exact: (proj1 (bij_laws f)) | exact: (proj2 (bij_laws f))].
Qed.
