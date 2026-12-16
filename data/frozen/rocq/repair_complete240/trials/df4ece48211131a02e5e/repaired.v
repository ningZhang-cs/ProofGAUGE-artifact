From mathcomp Require Import all_ssreflect.
From GraphTheory Require Import edone preliminaries digraph sgraph set_tac.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** Preliminaries *)

From Coq Require Import Lia.

Definition consume n o := n - o.+1.

Lemma ltn_subn n m o : n <= m -> 0 < m -> consume n o < m.
Proof.
case: n => [|n] H Hm.
  by rewrite /consume sub0n.
rewrite /consume subSS.
exact: leq_ltn_trans (leq_subr o n) H.
Qed.
