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

Lemma dec_iff P Q : decidable P -> Q <-> P -> decidable Q.
Proof. firstorder. Qed.

Lemma eqb_iff (b1 b2 : bool) : (b1 <-> b2) <-> (b1 = b2).
Proof. split => [[A B]|->//]. exact/idP/idP. Qed.

Lemma dec_eq (P : Prop) (decP : decidable P) : decP <-> P.
Proof. by case: decP. Qed.

(* equivalence of type inhabitation *)
Variant iffT T1 T2 := IffT of (T1 -> T2) & (T2 -> T1).
Notation "T1 <-T-> T2" := (iffT T1 T2) (at level 30).

Definition iffT_LR T1 T2 : iffT T1 T2 -> T1 -> T2. by case. Qed.
Definition iffT_RL T1 T2 : iffT T1 T2 -> T2 -> T1. by case. Qed.

Hint View for move/ iffT_LR|2 iffT_RL|2.
Hint View for apply/ iffT_LR|2 iffT_RL|2.

(** Arithmetic *)

Definition size_lt (a b : nat * nat) : bool :=
  (a.1 < b.1) || ((a.1 == b.1) && (a.2 < b.2)).

Lemma size_induction {X : Type} (measure : X -> nat * nat) (p : X -> Prop) :
  (forall x, (forall y, size_lt (measure y) (measure x) -> p y) -> p x) ->
  forall x, p x.
Proof.
move=> step.
have aux : forall n m x, (measure x).1 = n -> (measure x).2 = m -> p x.
  elim/ltn_ind=> n IHn.
  elim/ltn_ind=> m IHm x hx1 hx2.
  apply: step => y /orP[hy | /andP[/eqP hy1 hy2]].
    have h : (measure y).1 < n by rewrite -hx1.
    exact: (IHn (measure y).1 h (measure y).2 y erefl erefl).
  have h : (measure y).2 < m by rewrite -hx2.
  apply: (IHm (measure y).2 h y _ erefl).
  by rewrite -hx1.
move=> x; exact: (aux (measure x).1 (measure x).2 x erefl erefl).
Qed.
