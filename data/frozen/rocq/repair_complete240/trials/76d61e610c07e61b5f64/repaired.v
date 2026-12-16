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

Definition has_match limit bs (ct : spec_ctree) w :=
  (size w <= limit) && has_match_raw bs ct w.

Lemma has_matchP limit bs (ct : spec_ctree) w :
  reflect (size w <= limit /\ exists2 et, ct et & matchpg bs et w)
          (has_match limit bs ct w).
Proof.
have rawP bs0 (ct0 : spec_ctree) w0 :
    reflect (exists2 et, ct0 et & matchpg bs0 et w0) (has_match_raw bs0 ct0 w0).
  elim: w0 bs0 ct0 => [|s w0 IH] bs0 ct0.
- apply: (iffP idP).
  + by move=> H; exists [::].
  + by move=> [[|e et] //= H _].
- have H bs0' ct0' : has_match_raw bs0' ct0' w0 <->
      exists2 et, ct0' et & matchpg bs0' et w0.
    by split; [apply: elimT (IH bs0' ct0') | apply: introT (IH bs0' ct0')].
  apply: (iffP idP).
  + case: s bs0 => [| | |] bs0 /=.
    * move/orP=> [/H [et C M]|/H [et C M]].
      -- by exists (Color2 :: et).
      -- by exists (Color3 :: et).
    * move/H=> [et C M]; by exists (Color1 :: et).
    * case: bs0 => [|bs0|bs0] //=; move/H=> [et C M].
      -- by exists (Color2 :: et).
      -- by exists (Color3 :: et).
    * case: bs0 => [|bs0|bs0] //=; move/H=> [et C M].
      -- by exists (Color3 :: et).
      -- by exists (Color2 :: et).
  + move=> [[|e et] // C]; case: s bs0 e C => [| | |] bs0 [| | |] C //=.
    * move=> M; apply/orP; left; apply/H; by exists et.
    * move=> M; apply/orP; right; apply/H; by exists et.
    * move=> M; apply/H; by exists et.
    * case: bs0 => [|bs0|bs0] //= M; apply/H; by exists et.
    * case: bs0 => [|bs0|bs0] //= M; apply/H; by exists et.
    * case: bs0 => [|bs0|bs0] //= M; apply/H; by exists et.
    * case: bs0 => [|bs0|bs0] //= M; apply/H; by exists et.
apply: (iffP andP).
- by move=> [L /rawP M]; split.
- by move=> [L M]; split=> //; apply/rawP.
Qed.
