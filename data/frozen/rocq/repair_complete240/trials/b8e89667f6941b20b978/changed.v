(* (c) Copyright 2006-2018 Microsoft Corporation and Inria.                  *)
(* Distributed under the terms of CeCILL-B.                                  *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice.
From mathcomp Require Import fintype path fingraph.
From fourcolor Require Import hypermap geometry color chromogram coloring cfmap.
From fourcolor Require Import cfcolor dyck ctree initctree gtree initgtree.
From fourcolor Require Import gtreerestrict ctreerestrict.

(******************************************************************************)
(*   Here we put all the reducibility steps together, to compute the Kempe    *)
(* closure tree of a configuration, which we can use to test directly for     *)
(* D-reducibility. A bit more work will be required for C-reducibility.       *)
(* Definitions:                                                               *)
(*  Kempe_tree cp == a ctree containing exactly the even ring trace colorings *)
(*                  in the Kempe co-closure of the ring traces induced by     *)
(*                  colorings of cfmap cp.                                    *)
(*  Kempe_tree_closure d ctu ctr gtu == computes the largest subset of the    *)
(*                  set of traces/chromograms represented by ctu/gtu, that is *)
(*                  disjoint from ctr : ctree; more precisely, returns a pair *)
(*                  of a ctree that is a subset of ctu : ctree, and a gtree   *)
(*                  pair that represents a partition of gtu : gtree. Here d   *)
(*                  is the heigth of the trees involved. Kempe_tree is        *)
(*                  computed by taking ctu/gtu to be the initial ctree/gtree, *)
(*                  and ctr to be cpcolor cp.                                 *)
(*  ktc_step ktc0 kr == inner loop closure functional for Kempe_tree_closure. *)
(*                  Improves an approximation kr of the result of             *)
(*                  Kempe_tree_closure by restricting the ctree part of kr by *)
(*                  the deleted chromograms in it gtree partition part, then  *)
(*                  calling an approximation ktc0 of Kempe_tree_closure with  *)
(*                  the resulting ctree, deleting the permutation closure of  *)
(*                  the colorings deleted by the ctree restriction.           *)
(* ktc_dostep2c ktc0 == improve an approximation ktc0 of Kempe_tree_closure   *)
(*                  by running ktc0, then running ktc_step ktc0 twice on its  *)
(*                  result. Kempe_tree_closure is obtained by running this d  *)
(*                  times on the simple approximation that justs restricts    *)
(*                  gtu by ctr: the improved approximation will do up to 3^d  *)
(*                  restriction cycles, which guarantees convergence.         *)
(* Kempe_valid h P ctu ctr gtu gtr <-> ctu, ctr : ctree and gtu, gtr : gtree  *)
(*                  is a valid intermediate Kempe_tree_closure state:         *)
(*                  the pairs are respectively partitions of subset of the    *)
(*                  initial (full) [cg]tree for ring size h+2, ctu contains   *)
(*                  exactly the even traces matching chromograms in the union *)
(*                  of gtu and gtr, with the correct multiplicities, and the  *)
(*                  removed colorings/chomograms in ctr/gtr are in the Kempe  *)
(*                  co-closure of the predicate P.                            *)
(*  ctree_size t == the number of different colorings stored in t : ctree.    *)
(* Kempe_complete P sz ctu ctr gtu gtr <-> ctu/ctr, gtu/gtr are a complete    *)
(*                  Kempe_tree_closure state, up to size sz: either ctu has   *)
(*                  size < sz, or both ctr and gtr are empty; any trace with  *)
(*                  a permutation not in ctu or whose completion satisfies P  *)
(*                  either has a Color2-3 permutation in ctr, or does not     *)
(*                  match any chromogram in gtu.                              *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Fixpoint ctree_size (t : ctree) : nat :=
  match t with
  | CtreeNode t1 t2 t3 => ctree_size t1 + (ctree_size t2 + ctree_size t3)
  | CtreeLeaf _ => 1
  | CtreeEmpty => 0
  end.

Lemma ctree_size_partition t t' t'' :
    ctree_partition t (CtreePair t' t'') ->
  ctree_size t = ctree_size t' + ctree_size t''.
Proof.
have Esz0 t0: (forall et, ctree_mem t0 et = false) -> ctree_size t0 = 0.
  elim: t0 => [t1 IHt1 t2 IHt2 t3 IHt3 /(_ (_ :: _))nomem | ? _ /(_ [::])|] //=.
  by rewrite (IHt1 (nomem Color1)) (IHt2 (nomem Color2)) (IHt3 (nomem Color3)).
rewrite /=; elim: t => [t1 IHt1 t2 IHt2 t3 IHt3|lf IHlf|] in t' t'' * => Pt.
- have:= Pt (_ :: _); case: t' {Pt}(Pt [::]) => // [t1' t2' t3'|].
    case: t'' => [t1'' t2'' t3''|lf|] //= _ Pte.
      rewrite /= (IHt1 _ _ (Pte Color1)) (IHt2 _ _ (Pte Color2)).
      by rewrite (IHt3 _ _ (Pte Color3)) -!addnA; do !nat_congr.
    rewrite /= (IHt1 _ CtreeEmpty (Pte Color1)).
    rewrite (IHt2 _ CtreeEmpty (Pte Color2)).
    by rewrite (IHt3 _ CtreeEmpty (Pte Color3)) /= !addn0.
  case: t'' => [t1'' t2'' t3''|lf|] // _ Pte.
    rewrite /= (IHt1 CtreeEmpty _ (Pte Color1)).
    rewrite (IHt2 CtreeEmpty _ (Pte Color2)).
    by rewrite (IHt3 CtreeEmpty _ (Pte Color3)).
  rewrite /= (IHt1 CtreeEmpty CtreeEmpty (Pte Color1)).
  rewrite (IHt2 CtreeEmpty CtreeEmpty (Pte Color2)).
  by rewrite (IHt3 CtreeEmpty CtreeEmpty (Pte Color3)).
- case Dt': t' Pt (Pt [::]) => [t1' t2' t3'|lf'|]; last by case: t''.
    case: t'' => // lf'' Pt _; rewrite -Dt' /= Dt' Esz0 // => et.
    by case: et (Pt et) => //= e et; rewrite orbF.
  by move=> Pt _; rewrite /= Esz0 // => et; case: et (Pt et).
by move: Pt => /(_ _)/norP/=/all_and2[]; do 2!move=> /(_ _)/negPf/=/Esz0->.
Qed.

Lemma ctree_size_proper h t :
  ctree_proper h t -> ctree_size t = 0 -> t = CtreeEmpty.
Proof.
elim: h t => [|h IHh] [] //= t1 t2 t3 [t_ne t1ok t2ok t3ok] szt_0.
by move/eqP: szt_0 t_ne; rewrite !addn_eq0 => /and3P[]; do 3?move/eqP/IHh->.
Qed.

(* Shape validity does not require empty nodes to be contracted. *)
Fixpoint ctree_shape_proper h t {struct t} : Prop :=
  match t, h with
  | CtreeEmpty, _ => True
  | CtreeNode t1 t2 t3, h'.+1 =>
      ctree_shape_proper h' t1 /\ ctree_shape_proper h' t2 /\
      ctree_shape_proper h' t3
  | CtreeLeaf lf, 0 => ctree_shape_proper 0 lf
  | _, _ => False
  end.

Lemma ctree_max_size_proper h t : ctree_shape_proper h t -> ctree_size t <= 3 ^ h.
Proof.
elim: h t => [|h IH] [t1 t2 t3|lf|] //=.
move=> [_ p1 p2 p3].
have b1 := IH t1 p1.
have b2 := IH t2 p2.
have b3 := IH t3 p3.
rewrite expnS mulSn mulSn mul1n.
exact: leq_add b1 (leq_add b2 b3).
Qed.
