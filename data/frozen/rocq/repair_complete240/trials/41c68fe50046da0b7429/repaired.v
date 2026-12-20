(************************************************************************)
(* Copyright 2006 Milad Niqui                                           *)
(* This file is distributed under the terms of the                      *)
(* GNU Lesser General Public License Version 2.1                        *)
(* A copy of the license can be found at                                *)
(*                  <http://www.gnu.org/licenses/lgpl-2.1.html>         *)
(************************************************************************)

(* This file contains various properties of R that are not in the standard library. *)

From Coq Require Import Reals.
From Coq Require Import Lra.
From Coq Require Import Fourier.
From Coq Require Import Euclid. 
From Coq Require Import Lia.

Open Scope R_scope.

Lemma Rlt_stepl:forall x y z, Rlt x y -> x=z -> Rlt z y.
Proof.
 intros x y z H_lt H_eq; subst; assumption.
Defined.

Lemma Rlt_stepr:forall x y z, Rlt x y -> y=z -> Rlt x z.
Proof.
 intros x y z H_lt H_eq; subst; assumption.
Defined.

Declare Left Step Rlt_stepl.
Declare Right Step Rlt_stepr.


Lemma Rle_stepl:forall x y z, Rle x y -> x=z -> Rle z y.
Proof.
 intros x y z H_lt H_eq; subst; assumption.
Defined.

Lemma Rle_stepr:forall x y z, Rle x y -> y=z -> Rle x z.
Proof.
 intros x y z H_lt H_eq; subst; assumption.
Defined.

Declare Left Step Rle_stepl.
Declare Right Step Rle_stepr.


Lemma Rneq_stepl:forall x y z:R, x<>y -> x=z -> z<>y.
Proof.
 intros x y z H_lt H_eq; subst; assumption.
Defined.

Lemma Rneq_stepr:forall x y z:R, x<>y -> y=z -> x<>z.
Proof.
 intros x y z H_lt H_eq; subst; assumption.
Defined.

Declare Left Step Rneq_stepl.
Declare Right Step Rneq_stepr.


Lemma Rlt_zero_Rminus : forall r1 r2:R , 0 < r1-r2  -> r2 < r1.
Proof.
 intros r1 r2 H; apply Rminus_lt; apply Ropp_lt_cancel; rewrite Ropp_minus_distr; rewrite Ropp_0; assumption.
Qed.

Lemma Rle_zero_Rminus : forall r1 r2:R , 0 <= r1-r2  -> r2 <= r1.
Proof.
 intros r1 r2 H; apply RIneq.Rminus_le; apply RIneq.Ropp_le_cancel;rewrite RIneq.Ropp_minus_distr; rewrite RIneq.Ropp_0; assumption.
Qed.

Lemma Rle_Rminus_zero : forall r1 r2:R , r2 <= r1 -> 0 <= r1-r2.
Proof.
 intros r1 r2 H; lra.
Qed.

Lemma Rlt_Rminus_zero : forall r1 r2:R , r2 < r1 -> 0 < r1-r2.
Proof.
 intros r1 r2 H; lra.
Qed.

Lemma Rlt_not_eq': forall r1 r2 : R, r1 < r2 -> r2 <> r1.
Proof.
 intros r1 r2 H; apply sym_not_eq; apply Rlt_not_eq; assumption.
Qed.

Lemma Rmult_reg_nonzero_r: forall r1 r2 : R, r1 * r2 <> 0 -> r2 <> 0.
Proof.
 intros r1 r2 H_r12 H_false; apply H_r12; subst r2; ring.
Qed.
 
Lemma Rmult_reg_nonzero_l: forall r1 r2 : R, r1 * r2 <> 0 -> r1 <> 0.
Proof.
 intros r1 r2 H_r12 H_false; apply H_r12; subst r1; ring.
Qed.

Lemma Rlt_Ropp_pos: forall r : R, r < 0 -> 0 < - r.
Proof.
 intros r Hr; lra.
Qed.

Lemma Rlt_mult_neg_neg: forall r1 r2 : R, r1<0 -> r2<0 -> 0 < r1 * r2.
Proof.
 intros r1 r2 Hr1 Hr2; stepr ((-r1)*(-r2)); [|ring]; apply Rmult_lt_0_compat; lra. 
Qed.

Definition Rinv_pos:= Rinv_0_lt_compat.
Definition Rle_mult_nonneg_nonneg:=Rmult_le_pos.
Definition Rlt_mult_pos_pos:=Rmult_lt_0_compat.
Definition Rmult_resp_nonzero:=RIneq.prod_neq_R0.
Definition Rinv_resp_nonzero:=Rinv_neq_0_compat.
Definition Ropp_resp_nonzero:=RIneq.Ropp_neq_0_compat.

#[export] Hint Resolve Rlt_Ropp_pos Rinv_pos R1_neq_R0 Rle_mult_nonneg_nonneg
 Rlt_mult_pos_pos Rlt_mult_neg_neg Rlt_not_eq' Rlt_not_eq
 Rmult_resp_nonzero Rinv_resp_nonzero Ropp_resp_nonzero : core.

Lemma Rmult_mult_nonneg: forall r, 0<=r*r.
Proof.
 intros r; stepr (Rsqr r); trivial; apply Rle_0_sqr.
Qed.

Lemma Rmult_mult_Ropp_nonpos: forall r, -(r*r)<=0.
Proof.
 intros r; generalize (r*r) (Rmult_mult_nonneg r); clear r; intros; lra.
Qed.

Lemma Rlt_mult_pos_neg: forall r1 r2 : R, r1 < 0 -> 0<r2 -> r1 * r2<0.
Proof.
 intros r1 r2 Hr1 Hr2; apply Ropp_lt_cancel; stepl R0; [|ring]; stepr ((-r1)*r2); [|ring]; apply Rlt_mult_pos_pos; auto.
Qed.

Lemma Rlt_mult_neg_pos: forall r1 r2 : R, 0<r1 -> r2<0 -> r1 * r2<0.
Proof.
 intros r1 r2 Hr1 Hr2; apply Ropp_lt_cancel; stepl R0; [|ring]; stepr (r1*(-r2)); [|ring]; apply Rlt_mult_pos_pos; auto.
Qed.

Lemma Rdiv_Rmult_pos_neg_Rle: forall x y z t, R0 < z -> t < R0 -> x / z <= y / t -> y * z <= x * t.
Proof.
 intros x y z t Hz Ht Hxyzt; stepl ((z*t)*(y/t)); [|field; auto]; stepr ((z*t)*(x/z)); [|field; auto];
 apply Rmult_le_compat_neg_l; auto; apply Rlt_le; auto; apply Rlt_mult_neg_pos; assumption.
Qed.

Lemma Rdiv_Rmult_pos_neg_Rle': forall x y z t, R0 < z -> t < R0 -> x / z <= y / t -> z*y <= t*x.
Proof.
 intros x y z t Hz Ht Hxyzt; stepl ((z*t)*(y/t)); [|field; auto]; stepr ((z*t)*(x/z)); [|field; auto];
 apply Rmult_le_compat_neg_l; auto; apply Rlt_le; auto; apply Rlt_mult_neg_pos; assumption.
Qed.

Lemma Rdiv_Rmult_neg_pos_Rle: forall x y z t, z<0 -> 0<t -> x / z <= y / t -> y * z <= x * t.
Proof.
 intros x y z t Hz Ht Hxyzt; stepl ((z*t)*(y/t)); [|field; auto]; stepr ((z*t)*(x/z)); [|field; auto];
 apply Rmult_le_compat_neg_l; auto; apply Rlt_le; auto; apply Rlt_mult_pos_neg; assumption.
Qed.

Lemma Rdiv_Rmult_neg_pos_Rle': forall x y z t, z<0 -> 0<t -> x / z <= y / t -> z*y <= t*x.
Proof.
 intros x y z t Hz Ht Hxyzt; stepl ((z*t)*(y/t)); [|field; auto]; stepr ((z*t)*(x/z)); [|field; auto];
 apply Rmult_le_compat_neg_l; auto; apply Rlt_le; auto; apply Rlt_mult_pos_neg; assumption.
Qed.

Lemma Rdiv_Rmult_neg_neg_Rle: forall x y z t, z<0 -> t<0 -> x / z <= y / t -> x * t<=y * z.
Proof.
 intros x y z t Hz Ht Hxyzt; stepr ((z*t)*(y/t)); [|field; auto]; stepl ((z*t)*(x/z)); [|field; auto];
 apply Rmult_le_compat_l; auto; apply Rlt_le; auto; apply Rlt_mult_pos_neg; assumption.
Qed.

Lemma Rdiv_Rmult_neg_neg_Rle': forall x y z t, z<0 -> t<0 -> x / z <= y / t -> t*x<=z*y.
Proof.
 intros x y z t Hz Ht Hxyzt; stepr ((z*t)*(y/t)); [|field; auto]; stepl ((z*t)*(x/z)); [|field; auto];
 apply Rmult_le_compat_l; auto; apply Rlt_le; auto; apply Rlt_mult_pos_neg; assumption.
Qed.

Lemma Rdiv_Rmult_pos_pos_Rle: forall x y z t, 0<z -> 0<t -> x / z <= y / t -> x * t<=y * z.
Proof.
 intros x y z t Hz Ht Hxyzt; stepr ((z*t)*(y/t)); [|field; auto]; stepl ((z*t)*(x/z)); [|field; auto];
 apply Rmult_le_compat_l; auto; apply Rlt_le; auto; apply Rlt_mult_pos_neg; assumption.
Qed.

Lemma Rdiv_Rmult_pos_pos_Rle': forall x y z t, 0<z -> 0<t -> x / z <= y / t -> t*x<=z*y.
Proof.
 intros x y z t Hz Ht Hxyzt; stepr ((z*t)*(y/t)); [|field; auto]; stepl ((z*t)*(x/z)); [|field; auto];
 apply Rmult_le_compat_l; auto; apply Rlt_le; auto; apply Rlt_mult_pos_neg; assumption.
Qed.


Lemma Rdiv_Ropp_numerator: forall x y, y <> R0 -> (- x / y = - (x / y))%R.
Proof.
 intros x y Hy; field; trivial.
Qed.

Lemma Rdiv_Ropp_denomintor: forall x y, y <> R0 -> (x / - y = - (x / y))%R. 
 intros x y Hy; field; trivial.  
Qed.

Lemma Rdiv_Rmult_numerator: forall (x y z:R), y<>R0 -> (z*(x/y)=(z*x)/y)%R.
Proof.
 intros x y z Hy; field; auto.
Qed.

Lemma Rdiv_Rmult_numerator_r: forall (x y z:R), y<>R0 -> ((x/y)*z=(x*z)/y)%R.
Proof.
 intros x y z Hy; field; auto.
Qed.

Lemma Rdiv_Rplus_Rmult: forall (x y z:R), y<>R0 -> (x/y + z = (x+y*z)/y)%R.
Proof.
 intros x y z Hy; field; auto.
Qed.

Lemma Rdiv_Rminus_Rmult: forall x y z, y<>R0 -> (x/y - z = (x-y*z)/y)%R.
Proof.
 intros x y z Hy; field; auto.
Qed.

Lemma Rminus_Rdiv_Rmult: forall x y z, ~(y=R0)->(z-x/y=(y*z-x)/y)%R.
Proof.
Proof.
 intros x y z Hy; field; auto.
Qed.

Lemma Rplus_Rdiv_Rmult: forall x y z, ~(y=R0)->(z+x/y=(y*z+x)/y)%R.
Proof.
Proof.
 intros x y z Hy; field; auto.
Qed.

Lemma Rminus_Rdiv:forall x y z t, z<>R0 -> t<>R0 -> (x/z - y/t = (x*t-y*z)/(z*t))%R.
Proof.
 intros x y z t Hz Ht; field; split; trivial.
Defined.

Definition checked_Rplus_Rdiv (x y z t : R) : option R :=
  if Req_EM_T z 0 then None
  else if Req_EM_T t 0 then None
  else Some ((x * t + y * z) / (z * t)).

Lemma Rplus_Rdiv : forall x y z t,
  (z <> 0 -> t <> 0 -> checked_Rplus_Rdiv x y z t = Some (x / z + y / t)) /\
  (z = 0 \/ t = 0 -> checked_Rplus_Rdiv x y z t = None).
Proof.
 intros x y z t; split.
 - intros Hz Ht; unfold checked_Rplus_Rdiv.
   destruct (Req_EM_T z 0) as [H | H]; [contradiction |].
   destruct (Req_EM_T t 0) as [H' | H']; [contradiction |].
   f_equal; field; split; assumption.
 - intros [Hz | Ht]; unfold checked_Rplus_Rdiv.
   + destruct (Req_EM_T z 0); [reflexivity | contradiction].
   + destruct (Req_EM_T z 0); [reflexivity |].
     destruct (Req_EM_T t 0); [reflexivity | contradiction].
Qed.
