(* Authors Christian Doczkal and Jan-Oliver Kaiser *)
(* Distributed under the terms of CeCILL-B. *)
From mathcomp Require Import all_ssreflect.
From Coq Require Import Lia.
From RegLang Require Import misc languages dfa regexp myhill_nerode.

Set Default Proof Using "Type".

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** * Two Way Automata *)

(** ** Preliminaries

We want to represent configurations of two-way automata as pairs of states and
positions on the input word extended with left and right markers. That is
positions will be of type ['I_n.+2] with [n] being the length of the input
word. We need some facts about finite ordinals of this form.

We define a three-way case analysis on ['I_n.+2]. If [i:'I_n.+2] is
neither [ord0] nor [ord_max], then we can cast it (with offset 1) to
['I_n]. This is used for looking up charaters of an input word *)

(* Executable lookup for an interior position; markers have no index. *)
Definition ord2_index n (m : 'I_n.+2) : option 'I_n :=
  if m == ord0 then None else insub (m.-1) : option 'I_n.

Variant ord2_spec n (m : 'I_n.+2) :=
| Ord20 of m == ord0 & ord2_index m = None
| Ord2M of m == ord_max & ord2_index m = None
| Ord2C (i : 'I_n) of i.+1 = m & ord2_index m = Some i.

Arguments Ord20 [n m] _ _.
Arguments Ord2M [n m] _ _.
Arguments Ord2C [n m i] _ _.

Lemma ord2P n (m : 'I_n.+2) : ord2_spec m.
Proof.
case E0: (m == ord0).
  apply: (@Ord20 n m); first exact: E0.
  by rewrite /ord2_index E0.
case EM: (m == ord_max).
  apply: (@Ord2M n m); first exact: EM.
  rewrite /ord2_index E0.
  move/eqP: EM=> ->; apply: insubF; by rewrite /= ltnn.
have Hlt : m < n.+1.
  rewrite ltn_neqAle; apply/andP; split.
  - apply/eqP=> H.
    have Hmax : m = ord_max by apply: val_inj.
    by rewrite Hmax eqxx in EM.
  - exact: ltnSE (valP m).
have Hpos : 0 < m.
  apply/negP=> H.
  have Hzero : m = ord0.
    apply: val_inj; apply/eqP; rewrite eqn0Ngt; exact/negP.
  by rewrite Hzero eqxx in E0.
have Hi : m.-1 < n by move: Hlt; case: (val m) Hpos.
apply: (@Ord2C n m (Ordinal Hi)).
  by rewrite /= prednK.
rewrite /ord2_index E0; exact: insubT.
Qed.
