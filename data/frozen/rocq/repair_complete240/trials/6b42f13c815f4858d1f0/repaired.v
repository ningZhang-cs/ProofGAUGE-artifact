From mathcomp Require Import all_ssreflect.
From GraphTheory Require Import edone preliminaries digraph sgraph set_tac.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** Preliminaries *)

From Coq Require Import Lia.

Lemma ltn_subn n m o : n < m -> o <= n -> n - o < m - o.
Proof.
move=> H Hle.
exact: ltn_sub2r (leq_ltn_trans Hle H) H.
Qed.
