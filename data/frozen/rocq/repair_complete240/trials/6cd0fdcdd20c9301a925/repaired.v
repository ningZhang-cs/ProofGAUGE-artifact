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

Record bool_decision (P : Prop) := BoolDecision {
  decision_test : bool;
  decision_spec : reflect P decision_test
}.

Lemma dec_iff P Q (d : bool_decision P) :
  (Q <-> P) -> {e : bool_decision Q | decision_test e = decision_test d}.
Proof.
  intros [qp pq].
  destruct d as [b spec].
  destruct spec as [p | np].
  - assert (h : reflect Q true) by (constructor; exact (pq p)).
    exists {| decision_test := true; decision_spec := h |}.
    reflexivity.
  - assert (h : reflect Q false).
    { constructor; intro q; apply np; exact (qp q). }
    exists {| decision_test := false; decision_spec := h |}.
    reflexivity.
Qed.
