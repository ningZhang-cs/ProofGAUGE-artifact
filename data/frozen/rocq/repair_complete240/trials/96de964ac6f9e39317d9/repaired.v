(* (c) Copyright 2006-2018 Microsoft Corporation and Inria.                  *)
(* Distributed under the terms of CeCILL-B.                                  *)
From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice.
From mathcomp Require Import fintype.

(******************************************************************************)
(* The four colors, with color sum (xor) and comparison:                      *)
(*       color == the finite type of colors, with values Color0 - Color3.     *)
(* palette c0 c1 c2 c3 c == cI when c = colorI; Notation for match c with ... *)
(*     cbit0 c == the lower bit of color c (= true for Color1 and Color3).    *)
(*     cbit1 c == the higher bit of color c (= true for Color2 and Color3).   *)
(* ccons b1 b0 == the Color 2b1 + b0.                                         *)
(*    c1 +c c2 == the bitwise sum of colors c1 and c2.                        *)
(*   edge_perm == a finite type enumerating permutations of nonzero colors.   *)
(*                EpermIJK denotes the permutation mapping Color1 to ColorI,  *)
(*                Color2 to ColorJ, Color3 to ColorK, e.g., Eperm132 swaps    *)
(*                Color2 and Color3, while Eperm123 is the identity.          *)
(*     permc g == coercion of g : edge_perm to a color -> color function.     *)
(* inv_eperm g == the edge_perm inverse of g.                                 *)
(*  edge_rot c == the even edge_perm mapping c to Color1, if c != Color0.     *)
(*      colseq := seq color (a perimeter / edge perimeter coloring).          *)
(* count_cbit1 s == the number of times cbit1 is set in s : colseq.           *)
(* head_color s == the first color in s : colseq, defaulting to Color0.       *)
(*      trace s == the trace (edge coloring) corresponding to a perimeter     *)
(*                 coloring s : colseq; the i'th color in trace s is the      *)
(*                 bitwise sum of colors i and i+1[mod size s] in s.          *)
(*    urtrace s == the right-rotated trace of s (= rotr 1 (trace s)).         *)
(*     ptrace s == the partial trace of s: trace s less its last color, which *)
(*                 is redundant as it is the sum of the other ones.           *)
(*       sumt t == the bitwise sum of all colors in t.                        *)
(*     ctrace t == completes a partial trace t by computing the last color.   *)
(* untrace c0 t == the coloring with head_color c0 and trace t.               *)
(* proper_trace t <=> t does not start with Color0: a trace obtained from a   *)
(*                 proper coloring (one which does not contain identical      *)
(*                 adjacent colors) cannot contain Color0 at all; so we use   *)
(*                 [:: Color0] to signal failure of some trace operations.    *)
(*    permt g t == map g : edge_perm over t : colseq.                         *)
(*      ttail t == the seminormalised tail of a trace t, obtained by mapping  *)
(*                 edge_rot c over behead t, when c = head_color t is not     *)
(*                 Color0, otherwise ttail fails, returning [:: Color0].      *)
(*  even_tail t <=> Color2 appears before Color3 in t.                        *)
(*  even_trace t <=> if t is proper, there is an even permutation of edge     *)
(*                 colors of t where colors appear in the 1, 2, 3 order.      *)
(*  even_perm t == a permutation of Color2-3 that maps t to an even trace.    *)
(*     etrace t == a Color2-3 permutation of t that is even.                  *)
(*      etail t == the normalised, even tail of t: colors appear in order in  *)
(*                 Color1 :: etail t which is an edge color permutation of t. *)
(*    eptrace s == the standardized tail of the partial trace of s.           *)
(*              := etail (ptrace s).                                          *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Inductive color : predArgType := Color0 | Color1 | Color2 | Color3.

Notation palette c0 c1 c2 c3 := (fun c =>
  match c with Color0 => c0 | Color1 => c1 | Color2 => c2 | Color3 => c3 end).

(* Color comparison and sum; sum is used to compute traces, so it is taken as *)
(* primitive.                                                                 *)

Definition addc : color -> color -> color :=
  palette id (palette Color1 Color0 Color3 Color2)
             (palette Color2 Color3 Color0 Color1)
             (palette Color3 Color2 Color1 Color0).

Notation "c1 '+c' c2" := (addc c1 c2) (at level 50).

Definition eqc (c c' : color) : bool :=
  if c +c c' is Color0 then true else false.

(* Properties of equality, and canonical dataSet.                             *)

Lemma eqcP : Equality.axiom eqc.
Proof. by do 2!case; constructor. Qed.

HB.instance Definition _ := hasDecEq.Build color eqcP.

Arguments eqcP {c1 c2} : rename.

Lemma eqcE : eqc = eq_op.
Proof. by []. Qed.

(* Algebraic properties of addc. *)

Lemma addcA : associative addc. Proof. by do 3!case. Qed.
Lemma addcC : commutative addc. Proof. by do 2!case. Qed.
Lemma add0c : left_id Color0 addc. Proof. by case. Qed.
Lemma addc0 : right_id Color0 addc. Proof. by case. Qed.
Lemma addcc : self_inverse Color0 addc. Proof. by case. Qed.
Lemma addKc : left_loop id addc. Proof. by do 2!case. Qed.
Lemma addcK : right_loop id addc. Proof. by do 2!case. Qed.
Lemma addcI c : injective (addc c). Proof. exact: can_inj (addKc c). Qed.

Lemma addc_eq0 c1 c2 : (c1 +c c2 == Color0) = (c1 == c2).
Proof. by case: c1; case: c2. Qed.

Arguments addcI c [c1 c2] : rename.

(* Colors as bit vectors *)

Definition cbit0 := palette false true false true.

Definition cbit1 := palette false false true true.

Definition ccons b1 b0 := match b1, b0 with
  | false, false => Color0
  | false, true => Color1
  | true, false => Color2
  | true, true => Color3
  end.

(* Bit properties. *)

Lemma ccons_cbits c : ccons (cbit1 c) (cbit0 c) = c.
Proof. by case: c. Qed.

Lemma cbit1_ccons b1 b0 : cbit1 (ccons b1 b0) = b1.
Proof. by case: b1; case: b0. Qed.

Lemma cbit0_ccons b1 b0 : cbit0 (ccons b1 b0) = b0.
Proof. by case: b1; case: b0. Qed.

Lemma cbit1_addc c1 c2 : cbit1 (c1 +c c2) = cbit1 c1 (+) cbit1 c2.
Proof. by case: c1; case: c2. Qed.

Lemma cbit0_addc c1 c2 : cbit0 (c1 +c c2) = cbit0 c1 (+) cbit0 c2.
Proof. by case: c1; case: c2. Qed.

(* The six "edge" permutations that leave Color0 unchanged. *)

Inductive edge_perm : Set :=
  | Eperm123 : edge_perm
  | Eperm132 : edge_perm
  | Eperm213 : edge_perm
  | Eperm231 : edge_perm
  | Eperm312 : edge_perm
  | Eperm321 : edge_perm.

Definition permc g :=
  match g with
  | Eperm123 => fun c => c
  | Eperm132 => palette Color0 Color1 Color3 Color2
  | Eperm213 => palette Color0 Color2 Color1 Color3
  | Eperm231 => palette Color0 Color2 Color3 Color1
  | Eperm312 => palette Color0 Color3 Color1 Color2
  | Eperm321 => palette Color0 Color3 Color2 Color1
  end.

Coercion permc : edge_perm >-> Funclass.

Definition inv_eperm g :=
  match g with
  | Eperm312 => Eperm231
  | Eperm231 => Eperm312
  | _ => g
  end.

Lemma inv_epermK : involutive inv_eperm.
Proof. by case. Qed.

Lemma inv_permc (g : edge_perm) : cancel g (inv_eperm g).
Proof. by case: g => [] []. Qed.

Lemma permc_inv g : cancel (inv_eperm g) g.
Proof. by case: g => [] []. Qed.

Lemma permc_inj (g : edge_perm) : injective g.
Proof. exact (can_inj (inv_permc g)). Qed.

Lemma permc_addc (g : edge_perm) c1 c2 : g (c1 +c c2) = g c1 +c g c2.
Proof. by case: g; case: c1; case: c2. Qed.

Lemma permc0 (g : edge_perm) : g Color0 = Color0.
Proof. by case: g. Qed.

Lemma color_inj_permc f :
  injective f -> f Color0 = Color0 -> {g : edge_perm | f =1 g}.
Proof.
move/inj_eq=> injf f0; have Ef0 := injf Color0; rewrite f0 in Ef0.
case f1: (f Color1) (Ef0 Color1) (injf Color1) => // _ Ef1;
case f2: (f Color2) (Ef0 Color2) (Ef1 Color2) {injf}(injf Color2) => // _ _ Ef2;
   [ exists Eperm123 | exists Eperm132 | exists Eperm213
   | exists Eperm231 | exists Eperm312 | exists Eperm321] => [] [] //;
 by case: (f Color3) (Ef0 Color3) (Ef1 Color3) (Ef2 Color3).
Qed.

Lemma other_colors c : 
  c != Color0 -> pred4 Color0 c (Eperm312 c) (Eperm231 c) =i color.
Proof. by case: c => // _ []. Qed.

(******************************************************************************)
(*   Basic operations on edge traces = pairwise sums of the list of colors on *)
(* a configuration perimeter. Many of these operations use permutations of    *)
(* the non-zero colors, so we introduce an explicit enumeration of these six  *)
(* permutations. A ``proper'' trace, one that begins with a non-zero color,   *)
(* has a ``normal'' tail, obtained by applying the rotation that sends the    *)
(* first color to Color1 to the rest of the trace. A trace is even if Color3  *)
(* does not occur before Color2 in its tail. To cut our work in half, we only *)
(* consider even traces in our algorithm, as the match relation is invariant  *)
(* under swapping Color2 and Color3. The coloring function outputs directly   *)
(* the even trace tail of colorings, so we prove here that this is invariant  *)
(* under permutations of the coloring.                                        *)
(*   Allowing Color0 in traces allows us to carry fewer side conditions in    *)
(* our lemmas, and gives us a convenient ``bad'' value as well.               *)
(*   Finally, we define a completion operation that adds the last ``cyclic''  *)
(* sum to a trace, and prove its basic properties. These will be used with    *)
(* the ``canonical'' match relation.                                          *)
(******************************************************************************)

(* Boolean correctness predicate *)

Definition colseq : predArgType := seq color.
Canonical colseq_eqType := [eqType of colseq].

Definition head_color : colseq -> color := head Color0.

Definition proper_trace et := head_color et != Color0.

(******************************************************************************)
(* Conversion from color lists to traces is done in two steps: compute the    *)
(* pairwise sum to get a partial (linear) trace, then append the last color,  *)
(* which can be computed as the sum of the partial trace, to get a full       *)
(* (cyclic) trace. The trace computation inverse just computes partial sums.  *)
(******************************************************************************)

Definition ptrace (lc : colseq) : colseq :=
  if lc is c :: lc' then pairmap addc c lc' else [::].

Definition permt (g : edge_perm) : colseq -> colseq := map g.

(* Missing permutation means that no normalization is requested. *)
Definition permt_optional (g : option edge_perm) (et : colseq) : colseq :=
  if g is Some p then permt p et else et.

Definition sumt : colseq -> color := foldr addc Color0.

Definition ctrace (et : colseq) : colseq := rcons et (sumt et).

Definition trace (lc : colseq) : colseq :=
  if lc is _ :: _ then ctrace (ptrace lc) else [::].

Definition urtrace (lc : colseq) : colseq := pairmap addc (last Color0 lc) lc.

Definition untrace c0 (et : colseq) : colseq :=
  scanl addc c0 (belast Color0 et).

(* Trace normalization. *)

Definition edge_rot := palette Eperm123 Eperm123 Eperm312 Eperm231.

Definition ttail (et : colseq) : colseq :=
  if proper_trace et then
    if et is c :: et' then permt (edge_rot c) et' else [::]
  else [:: Color0].

Definition even_tail : colseq -> bool :=
  foldr (fun c b => palette b b true false c) true.

Definition even_trace et := even_tail (ttail et).

Definition etrace_perm et := if even_trace et then Eperm123 else Eperm132.

Definition etrace et := permt (etrace_perm et) et.

Definition etail et := permt (etrace_perm et) (ttail et).

Definition eptrace lc := etail (ptrace lc).

(* Counting cbit1, used to validate the initial tree construction.  *)

Definition count_cbit1 : colseq -> nat := foldr (fun c n => cbit1 c + n) 0.

(* Lemmas for edge permutations : the standard iso lemmas, and commutation    *)
(* with addc (proved by brute force).                                         *)

(* Trace permutation. *)

Lemma permt_id et :
  permt_optional None et = et /\ permt_optional (Some Eperm123) et = et.
Proof. split=> //; rewrite /permt_optional; by elim: et => [|c et IH] //=; rewrite IH. Qed.
