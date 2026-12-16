(* Authors: Christian Doczkal and Jan-Oliver Kaiser *)
(* Distributed under the terms of CeCILL-B. *)
From mathcomp Require Import all_ssreflect.

Set Default Proof Using "Type".

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** * Preliminaries

This file contains a number of auxiliary lemmas that do not mention
any of the representations of regular languages and may thus also be
useful in other contexts *)

(** ** Generic Lemmas not in MathComp *)

(** Logic *)

Notation "P =p Q" := (forall x, P x <-> Q x) (at level 30).

Definition optional_pred {T : Type} (P : T -> Prop) (x : option T) : Prop :=
  match x with Some y => P y | None => True end.

Lemma dec_iff (T : Type) (P Q : T -> Prop) (x : option T) :
  (forall y, decidable (P y)) -> P =p Q -> decidable (optional_pred Q x).
Proof.
  intros dec equiv; destruct x as [y |].
  - simpl. destruct (dec y) as [p | np].
    + left; apply (proj1 (equiv y)); exact p.
    + right; intro q; apply np; apply (proj2 (equiv y)); exact q.
  - simpl; left; exact I.
Qed.
