(* This program is free software; you can redistribute it and/or      *)
(* modify it under the terms of the GNU Lesser General Public License *)
(* as published by the Free Software Foundation; either version 2.1   *)
(* of the License, or (at your option) any later version.             *)
(*                                                                    *)
(* This program is distributed in the hope that it will be useful,    *)
(* but WITHOUT ANY WARRANTY; without even the implied warranty of     *)
(* MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the      *)
(* GNU General Public License for more details.                       *)
(*                                                                    *)
(* You should have received a copy of the GNU Lesser General Public   *)
(* License along with this program; if not, write to the Free         *)
(* Software Foundation, Inc., 51 Franklin St, Fifth Floor, Boston, MA *)
(* 02110-1301 USA                                                     *)


(***********************************************************************
    Proof of Bertrand's conjecture: Raux.v
                                         Laurent.Thery@inria.fr (2002)
  *********************************************************************)

From Coq Require Export Arith.
From Coq Require Import ZArith Classical_Prop Lra.
From Coq Require Import Rbase Rfunctions Ranalysis Rtrigo.
From Coq Require Import Lia.
From Coq Require Export Rpower.
From Bertrand Require Export Misc Div.

#[export] Hint Resolve exp_pos: real.
#[export] Hint Resolve exp_increasing: real.
#[export] Hint Resolve ln_increasing: real.
#[export] Hint Resolve sqrt_lt_R0: real.
#[export] Hint Resolve Rmult_lt_0_compat: real.
#[export] Hint Resolve Rplus_lt_compat_l: real.
#[export] Hint Resolve Rinv_0_lt_compat: real.
#[export] Hint Resolve Rlt_not_eq: real.

(** Axuillary properties of reals functions *)

Theorem Rlt_Rminus_ZERO : forall r1 r2 : R, (r2 < r1)%R -> (0 < r1 - r2)%R.
Proof.
intros r1 r2 H; replace 0%R with (r1 - r1)%R; unfold Rminus in |- *;
 auto with real.
Qed.
#[export] Hint Resolve Rlt_Rminus_ZERO: real.

Theorem P_Rmin : forall (P : R -> Prop) (x y : R), P x -> P y -> P (Rmin x y).
Proof.
intros P x y H1 H2; unfold Rmin in |- *; case (Rle_dec x y); auto.
Qed.

Theorem Rle_pow :
 forall (e : R) (n m : nat), (1 < e)%R -> n <= m -> (e ^ n <= e ^ m)%R.
Proof.
intros e n m H H0; case (proj1 (Nat.lt_eq_cases _ _) H0); auto with real.
intros H1; rewrite H1; auto with real.
Qed.

Theorem Rle_square :
 forall x y : R, (0 <= x)%R -> (0 <= y)%R -> (x * x <= y * y)%R -> (x <= y)%R.
Proof.
intros x y H H0 H1; case (Rle_or_lt x y); auto.
intros H2; Contradict H1; apply Rlt_not_le.
apply Rle_lt_trans with (x * y)%R; auto with real.
apply Rmult_lt_compat_l; auto with arith.
apply Rle_lt_trans with (1 := H0); auto.
Qed.

Definition ceil_sqr (n : nat) : nat :=
  if Nat.eqb (sqr n * sqr n) n then sqr n else S (sqr n).

Theorem sqr_Rsqrt : forall n : nat,
  (sqrt (INR n) <= INR (ceil_sqr n) < sqrt (INR n) + 1)%R.
Proof.
intros n.
pose proof (sqr_le n) as Hle.
pose proof (sqr_lt n) as Hlt.
pose proof (sqrt_pos (INR n)) as Hpos.
pose proof (sqrt_def (INR n) (pos_INR n)) as Hsqrt.
assert (Hreal_le : (INR (sqr n) * INR (sqr n) <= INR n)%R).
{ rewrite <- mult_INR; apply le_INR; exact Hle. }
assert (Hreal_lt : (INR n < INR (S (sqr n)) * INR (S (sqr n)))%R).
{ rewrite <- mult_INR; apply lt_INR; exact Hlt. }
unfold ceil_sqr.
destruct (Nat.eqb (sqr n * sqr n) n) eqn:Heq.
- apply Nat.eqb_eq in Heq.
  assert (HeqR : (INR (sqr n) * INR (sqr n) = INR n)%R).
  { rewrite <- mult_INR, Heq; reflexivity. }
  pose proof (pos_INR (sqr n)); nra.
- apply Nat.eqb_neq in Heq.
  assert (Hstrict : (INR (sqr n) * INR (sqr n) < INR n)%R).
  { rewrite <- mult_INR; apply lt_INR; lia. }
  rewrite S_INR in Hreal_lt |- *.
  pose proof (pos_INR (sqr n)); nra.
Qed.
