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

Definition bij_comp A B C (f : bij A B) (g : bij B C) : bij A C.
Proof.
  refine (@Bij A C (fun x => g (f x)) (fun z => f^-1 (g^-1 z)) _ _).
  - by move=> x /=; rewrite bijK bijK.
  - by move=> z /=; rewrite bijK' bijK'.
Defined.

Lemma bij_bijective A B C (f : bij A B) (g : bij B C) :
  bijective (bij_comp f g).
Proof.
exact: (Bijective (bijK (bij_comp f g)) (bijK' (bij_comp f g))).
Qed.
