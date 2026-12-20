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

Definition guarded_walkupN (G : hypermap) (z : G) : hypermap :=
  if cnode z (face z) then G else WalkupN z.

Lemma genus_walkupN_eq (G : hypermap) (z : G) :
  genus (guarded_walkupN z) = genus G.
Proof.
rewrite /guarded_walkupN.
case H: (cnode z (face z)) => //=.
rewrite /WalkupN genus_permF genus_WalkupE_eq ?genus_permN //=.
right.
change (~~ cnode z (face z)).
by rewrite H.
Qed.
