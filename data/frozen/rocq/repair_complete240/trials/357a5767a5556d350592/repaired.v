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
move=> /leP hnm /ltP hm.
apply/ltP.
rewrite /consume subnE /subn_rec.
lia.
Qed.
