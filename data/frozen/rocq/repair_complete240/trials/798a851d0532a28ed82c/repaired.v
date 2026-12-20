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
move=> decP equiv.
case: x => [y |] /=.
- case: (decP y) => [p | np].
  + left; exact: (proj1 (equiv y) p).
  + right=> q; apply: np; exact: (proj2 (equiv y) q).
- left; exact: I.
Qed.
