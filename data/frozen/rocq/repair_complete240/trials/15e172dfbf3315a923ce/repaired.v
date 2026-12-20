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

(* Interior positions use the standard ordinal embedding. *)
Variant ord2_spec n (m : 'I_n.+2) :=
| Ord20 of m == ord0
| Ord2M of m == ord_max
| Ord2C (i : 'I_n) of lift ord0 (widen_ord (leqnSn n) i) = m.

Arguments Ord20 [n m] _.
Arguments Ord2M [n m] _.
Arguments Ord2C [n m i] _.

Lemma ord2P n (m : 'I_n.+2) : ord2_spec m.
Proof.
case: m => [[|k] hk].
- apply: Ord20; apply/eqP; apply: val_inj => //.
- case: (boolP (k == n)) => [/eqP hkn|hkn].
  + apply: Ord2M; apply/eqP; apply: val_inj => /=.
    by rewrite hkn.
  + have hle : k <= n by exact: hk.
    have hlt : k < n by move: hle; rewrite leq_eqVlt (negbTE hkn).
    apply: (@Ord2C n (Ordinal hk) (Ordinal hlt)).
    by apply: val_inj.
Qed.
