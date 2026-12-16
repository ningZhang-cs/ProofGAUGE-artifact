From mathcomp Require Import all_ssreflect.
From GraphTheory Require Import edone preliminaries bij.
From fourcolor Require Import hypermap geometry cfmap jordan color coloring combinatorial4ct.
From fourcolor Require Import walkup.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** * Combinatorial Hypermaps (requires coq-fourcolor) *)

(** ** Preliminaries *)

(** These lemmas depend only on definitions within the fourcolor
development. Among other thins, we provide dedicated lemmas for the
derived Walkup operations, to simplify their application *)

Definition optional_walkupN (G : hypermap) (z : option G) : hypermap :=
  if z is Some dart then WalkupN dart else G.

Definition optional_walkupN_safe (G : hypermap) (z : option G) : bool :=
  if z is Some dart then ~~ cnode dart (face dart) else true.

Lemma genus_walkupN_eq (G : hypermap) (z : option G) :
  optional_walkupN_safe z -> genus (optional_walkupN z) = genus G.
Proof.
case: z => [dart|] //= H.
rewrite /WalkupN genus_permF genus_WalkupE_eq ?genus_permN //.
right; exact: H.
Qed.
