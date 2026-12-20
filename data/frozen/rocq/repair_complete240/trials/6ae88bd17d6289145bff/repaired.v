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

(* Empty input has only its two markers; expose that case explicitly. *)
Variant ord2_spec n (m : 'I_n.+2) :=
| Ord2Empty of n = 0 & (m == ord0) || (m == ord_max)
| Ord20 of n != 0 & m == ord0
| Ord2M of n != 0 & m == ord_max
| Ord2C (i : 'I_n) of n != 0 & i.+1 = m.

Arguments Ord2Empty [n m] _ _.
Arguments Ord20 [n m] _ _.
Arguments Ord2M [n m] _ _.
Arguments Ord2C [n m i] _ _.

Lemma ord2P n (m : 'I_n.+2) : ord2_spec m.
Proof.
case: n m => [|n] m.
- apply: Ord2Empty => //.
  case: m => [[|[|k]] hk] /=.
  + by [].
  + by [].
  + by [].
- case: m => [[|k] hk].
  + apply: Ord20 => //; apply/eqP; apply: val_inj => //.
  + case: (boolP (k == n.+1)) => [/eqP hkn|hkn].
    * apply: Ord2M => //; apply/eqP; apply: val_inj => /=.
      by rewrite hkn.
    * have hle : k <= n.+1 by exact: hk.
      have hlt : k < n.+1 by move: hle; rewrite leq_eqVlt (negbTE hkn).
      exact: (@Ord2C n.+1 (Ordinal hk) (Ordinal hlt) erefl erefl).
Qed.
