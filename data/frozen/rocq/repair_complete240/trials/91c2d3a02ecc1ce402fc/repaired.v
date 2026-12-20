From mathcomp Require Import all_ssreflect.
From GraphTheory Require Import edone preliminaries digraph sgraph set_tac.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** Preliminaries *)

From Coq Require Import Lia.

Lemma ltn_subn n m o : n <= m -> 0 < o -> 0 < m -> n - o < m.
Proof.
move=> hnm ho hm.
apply: leq_ltn_trans (leq_sub2r o hnm) _.
by rewrite ltn_subrL ho hm.
Qed.
