(* (c) Copyright 2006-2018 Microsoft Corporation and Inria.                  *)
(* Distributed under the terms of CeCILL-B.                                  *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From fourcolor Require Import color chromogram.

(******************************************************************************)
(*   Sets of partial chromograms are stored as 4-way trees, much like partial *)
(* edge traces are stored in ctrees.                                          *)
(*        gtree == the type of (chromo)gram trees; unlike ctrees, gtrees      *)
(*                 never record multiplicities.                               *)
(*   GtreeEmpty == the empty gtree.                                           *)
(*   GtreeNode t0 t1 t2 t3 == a gtree node, where the t_i's store the 'grams  *)
(*                 that follow a Gskip, Gpush, Gpop0, Gpop1, respectively.    *)
(*   GtreeLeaf[i|ij] == the gtree that stores the partial 'grams containing   *)
(*                 just symbol i (or i or j) in Gskip, Gpush, Gpop0, Gpop1.   *)
(*                 Only 8 combinations are needed.                            *)
(*  gtree_mem t w <=> t : gtree contains the partial chromogram w.            *)
(*     spec_ctree := pred colseq, the type of ctree specifications.           *)
(*     spec_gtree := pred chromogram, the type of gtree specifications.       *)
(*  has_match_raw bs ct w <=> there exists a partial trace et, satisfying ct :    *)
(*                 spec_ctree and such that matchpg bs et w, i.e., matching w *)
(*                 in the open chord context represented by bs : bit_stack.   *)
(*  match_count st bs et == the number of partial chromograms w satisfying    *)
(*                 spec_gtree st, and matchpg bs et w.                        *)
(*  gtree_sub t bs et == the number of partial chromograms w in the gtree t   *)
(*                 that match et and bs (such that matchpg bs et w).          *)
(*  gtree_empty4 t <=> t is a gtree node with four empty subtrees.            *)
(*     gtree_pair == a monomorphic type equivalent to gtree * gtree; this is  *)
(*                 the return type of the restrict operation.                 *)
(* empty_gtree_pair == a GtreePair of GtreeEmpty's.                           *)
(* gtree_pair_sub pt b == the b'th component of pt : gtree_pair for b : bool. *)
(* sgtree_partition st st0 st1 <-> st[01] : spec_gtree are a partition of st, *)
(*                 i.e., st0 and st1 are exclusive and st w = st0 w || st1 w. *)
(* gtree_pair_partition t pt <-> membership in components of pt : gtree_pair  *)
(*                 is a partition of membership in t : gtree.                 *)
(* gtree_cons_pairs pt0 pt1 pt2 pt3 == a gtree_pair of GtreeNode's whose      *)
(*                 subtrees are the components of the pt[0-3], respectively.  *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Inductive gtree :=
  | GtreeNode of gtree & gtree & gtree & gtree
  | GtreeLeaf0
  | GtreeLeaf1
  | GtreeLeaf2
  | GtreeLeaf3
  | GtreeLeaf01
  | GtreeLeaf12
  | GtreeLeaf13
  | GtreeLeaf23
  | GtreeEmpty.

(* The following classifiers are effective. *)

Definition gtree_empty t := if t is GtreeEmpty then true else false.

Lemma fold_gtree_empty A (ve vne : A) t :
  (if t is GtreeEmpty then ve else vne) = (if gtree_empty t then ve else vne).
Proof. by case: t. Qed.

Lemma gtree_emptyP {t} : reflect (t = GtreeEmpty) (gtree_empty t).
Proof. by case: t; constructor. Qed.

(* Only the membership function needs to be defined on trees; enumerating *)
(* matches can be deifned based solely on the characteristic function.    *)

Fixpoint gtree_mem t (w : chromogram) {struct w} :=
  match t, w with
  | GtreeNode t0 t1 t2 t3, s :: w' =>
    gtree_mem (gram_symbol_rec t0 t1 t2 t3 s) w'
  | GtreeLeaf0,  [:: Gpush] => true
  | GtreeLeaf1,  [:: Gskip] => true
  | GtreeLeaf2,  [:: Gpop0] => true
  | GtreeLeaf3,  [:: Gpop1] => true
  | GtreeLeaf01, [:: Gpush] => true
  | GtreeLeaf01, [:: Gskip] => true
  | GtreeLeaf12, [:: Gskip] => true
  | GtreeLeaf12, [:: Gpop0] => true
  | GtreeLeaf13, [:: Gskip] => true
  | GtreeLeaf13, [:: Gpop1] => true
  | GtreeLeaf23, [:: Gpop0] => true
  | GtreeLeaf23, [:: Gpop1] => true
  | _, _ => false
  end.

(* Functions that check for / count matches for arbitrary predicates. *)
(* Could move to bare chromograms, or to a separate ``match'' file.   *)

Definition spec_ctree := pred colseq.

Fixpoint has_match_raw bs (ct : spec_ctree) (w : chromogram) {struct w} :=
  let sct e et := ct (e :: et) in
  match w with
  | [::] =>
    ct [::]
  | Gpush :: w' =>
    has_match_raw (Bpush0 bs) (sct Color2) w'
    || has_match_raw (Bpush1 bs) (sct Color3) w'
  | Gskip :: w' =>
    has_match_raw bs (sct Color1) w'
  | Gpop0 :: w' =>
    match bs with
    | Bpush0 bs' => has_match_raw bs' (sct Color2) w'
    | Bpush1 bs' => has_match_raw bs' (sct Color3) w'
    | _ => false
    end
  | Gpop1 :: w' =>
    match bs with
    | Bpush0 bs' => has_match_raw bs' (sct Color3) w'
    | Bpush1 bs' => has_match_raw bs' (sct Color2) w'
    | _ => false
    end
  end.

Definition has_match bs (ct : spec_ctree) w (suffix : colseq) :=
  has_match_raw bs (fun et => ct (et ++ suffix)) w.

Lemma has_matchP bs (ct : spec_ctree) w suffix :
  reflect (exists2 et, ct (et ++ suffix) & matchpg bs et w)
          (has_match bs ct w suffix).
Proof.
move: bs ct w suffix => b0 c0 u0 suf0.
have rawP : forall b (c : spec_ctree) u,
    reflect (exists2 et, c et & matchpg b et u) (has_match_raw b c u).
  move=> b c u; apply: (iffP idP).
- elim: u b c => [|s w IH] bs ct /=.

  + by move=> H; exists [::].
  + case: s => /=.
    * move/orP=> [H|H]; [move/IH: H => [et Hct Hm]; exists (Color2 :: et) | move/IH: H => [et Hct Hm]; exists (Color3 :: et)]; by [].
    * move/IH=> [et Hct Hm]; by exists (Color1 :: et).
    * case: bs => [|bs|bs] //=; move/IH=> [et Hct Hm]; [exists (Color2 :: et) | exists (Color3 :: et)]; by [].
    * case: bs => [|bs|bs] //=; move/IH=> [et Hct Hm]; [exists (Color3 :: et) | exists (Color2 :: et)]; by [].
- elim: u b c => [|s w IH] bs ct /=.
  + by move=> [[|e et] //=].
  + move=> [[|e et] //= Hct Hm].
    case: s Hm => /=; case: e Hct => //= Hct.
    * move=> Hm; apply/orP; left; apply/IH; by exists et.
    * move=> Hm; apply/orP; right; apply/IH; by exists et.
    * move=> Hm; apply/IH; by exists et.
    * case: bs Hct => [|bs|bs] //= Hct Hm; apply/IH; by exists et.
    * case: bs Hct => [|bs|bs] //= Hct Hm; apply/IH; by exists et.
    * case: bs Hct => [|bs|bs] //= Hct Hm; apply/IH; by exists et.
    * case: bs Hct => [|bs|bs] //= Hct Hm; apply/IH; by exists et.
exact: (rawP b0 (fun et => c0 (et ++ suf0)) u0).
Qed.
