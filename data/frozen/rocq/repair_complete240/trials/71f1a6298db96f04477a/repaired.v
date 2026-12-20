(* Authors Christian Doczkal and Jan-Oliver Kaiser *)
(* Distributed under the terms of CeCILL-B. *)
From mathcomp Require Import all_ssreflect.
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

Variant ord2_spec n (m : 'I_n.+2) :=
| Ord20 of m == ord0
| Ord2M of m == ord_max
| Ord2C (i : 'I_n) of i.+1 = m.

Arguments Ord20 [n m] _.
Arguments Ord2M [n m] _.
Arguments Ord2C [n m i] _.

Lemma ord2P n (m : 'I_n.+2) : ord2_spec m.
Proof.
  case: (unliftP ord0 m) => [j Hj|/eqP]; last exact: Ord20.
  case: (unliftP ord_max j) => [i Hi|Hj2]; last apply: Ord2M.
  * apply: (@Ord2C _ m i). by rewrite Hj Hi lift0 lift_max.
  * rewrite Hj Hj2. apply/eqP. apply/ord_inj. by rewrite lift0.
Qed.

(* A compact region code for clients that do not need dependent evidence. *)
Definition ord2_region n (m : 'I_n.+2) : nat :=
  match ord2P m with
  | Ord20 _ => 0
  | Ord2M _ => 1
  | Ord2C _ _ => 2
  end.

Lemma ord2P0 n :
  ord2P (@ord0 n.+1) = Ord20 (eqxx _) /\
  ord2_region (@ord0 n.+1) = 0.
Proof.
  have E : ord2P (@ord0 n.+1) = Ord20 (eqxx _).
    case: (ord2P ord0) => [H | H | i H].
    - congr Ord20; exact: bool_irrelevance.
    - have H' := congr1 val (eqP H).
      by case: H'.
    - have H' := H.
      by case: H'.
  split; first exact: E.
  by rewrite /ord2_region E.
Qed.
