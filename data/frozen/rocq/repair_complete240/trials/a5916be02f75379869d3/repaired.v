(************************************************************************)
(* Copyright 2006 Milad Niqui                                           *)
(* This file is distributed under the terms of the                      *)
(* GNU Lesser General Public License Version 2.1                        *)
(* A copy of the license can be found at                                *)
(*                  <http://www.gnu.org/licenses/lgpl-2.1.html>         *)
(************************************************************************)

From QArithSternBrocot Require Export Qsyntax.
From QArithSternBrocot Require Export Field_Theory_Q.

Lemma Qmult_absorb_nonzero_r: forall x y : Q, x * y <> Zero -> y <> Zero.
Proof.
 abstract (intros x y H1 H2; apply H1; subst; field; assumption).
Qed.

Lemma Qmult_absorb_nonzero_l: forall x y : Q, x * y <> Zero -> x <> Zero.
Proof.
 abstract (intros x y H1 H2; apply H1; subst; field; assumption).
Qed.

Lemma Qle_Qminus_Zero: forall x y: Q, x <= y -> Zero <= y-x.
Proof.
 intros x y H;
 stepl (-x+x); try ring;
 stepr (-x+y); try ring;
 apply (Qle_plus_plus (-x) (-x) x y (Qle_reflexive (-x)) H). 
Qed.

Lemma Qle_Qminus_Zero_neg: forall x y : Q, x <= y -> x-y <= Zero.
Proof.
 intros x y H;
 stepr (-y+y); try ring;
 stepl (-y+x); try ring;
 apply Qle_plus_plus; trivial. 
Qed. 

Lemma Qle_Zero_Qminus_neg: forall x y : Q, x-y <= Zero -> x <= y.
Proof.
 intros x y H;
 stepl (y+(x-y)); try ring;
 stepr (y+Zero); try ring;
 apply Qle_plus_plus; trivial. 
Qed.


Record Qoffset := {
  offset_origin : Q;
  offset_delta : Q
}.

Definition Qoffset_end (span : Qoffset) : Q :=
  offset_origin span + offset_delta span.

Lemma Qle_Zero_Qminus: forall span : Qoffset,
  Zero <= offset_delta span <-> offset_origin span <= Qoffset_end span.
Proof.
 intros span; unfold Qoffset_end; split; intro H.
 - stepl (offset_origin span + Zero); try ring.
   apply Qle_plus_plus; trivial.
 - stepl (- offset_origin span + offset_origin span); try ring.
   stepr (- offset_origin span + (offset_origin span + offset_delta span)); try ring.
   apply Qle_plus_plus; trivial.
Qed.
