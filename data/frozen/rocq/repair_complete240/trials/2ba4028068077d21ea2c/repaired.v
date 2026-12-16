From mathcomp Require Import all_ssreflect.
From GraphTheory Require Import edone preliminaries digraph sgraph set_tac.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** Preliminaries *)

From Coq Require Import Lia.

Lemma ltn_subn n m o : n <= m -> 0 < o -> 0 < m -> n - o < m.
Proof.
move=> Hnm Ho Hm.
rewrite (ltn_psubLR _ _ Hm).
apply: (leq_ltn_trans Hnm).
by rewrite -[m]add0n ltn_add2r.
Qed.
