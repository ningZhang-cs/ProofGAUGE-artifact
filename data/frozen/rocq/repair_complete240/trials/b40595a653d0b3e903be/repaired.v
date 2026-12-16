From mathcomp Require Import all_ssreflect.
From GraphTheory Require Import edone preliminaries digraph sgraph set_tac.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** Preliminaries *)

From Coq Require Import Lia.

Definition remaining (state : nat * nat) := state.1 - state.2.

Lemma ltn_subn (state : nat * nat) m : state.1 < m -> remaining state < m.
Proof.
move=> hnm.
exact: leq_ltn_trans (leq_subr state.2 state.1) hnm.
Qed.
