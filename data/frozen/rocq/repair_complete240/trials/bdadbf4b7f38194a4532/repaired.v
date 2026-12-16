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
    Proof of Bertrand's conjecture: Divides.v
                                         Laurent.Thery@inria.fr (2002)
  *********************************************************************)

From Coq Require Import Arith ArithRing Peano_dec Wf_nat Lia.
From Coq Require Export Euclid.
From Bertrand Require Export Misc Power.

(** Division as a predicate *)

Definition is_div (a b q r : nat) : Prop := r < b /\ a = q * b + r.

Definition ex_div (a b : nat) : Prop :=
  exists q : nat, (exists r : nat, is_div a b q r).

Lemma div_x_nO : forall x y q r : nat, is_div x y q r -> y <> 0.
Proof.
intros x y q r; case y; auto.
intros (H1, H2); Contradict H1; auto with arith.
Qed.
 
Lemma div_x_O_r : forall x q r : nat, is_div 0 x q r -> r = 0.
Proof.
intros x q r (H1, H2).
apply plus_eqO with (y := q * x); rewrite H2; auto with arith.
Qed.

Lemma div_x_O_q : forall x q r : nat, is_div 0 x q r -> q = 0.
Proof.
intros x q r H'.
rewrite (div_x_O_r x q r) in H'; auto; case H'; intros H1 H2.
case (mult_eqO q x); auto.
rewrite H2; auto with arith.
intros H'1; Contradict H1; auto; rewrite H'1; auto with arith.
Qed.
 
Lemma div_pred :
 forall x y q : nat,
 0 < x -> is_div x y q 0 -> is_div (pred x) y (pred q) (pred y).
Proof.
intros x y q H' (H'1, H'2); split; auto.
generalize H'1; case y; simpl in |- *; auto with arith.
rewrite H'2; auto.
rewrite <- plus_n_O; auto.
generalize H'2; case q; simpl in |- *; auto.
intros H'3; Contradict H'; auto with arith.
rewrite H'3; auto with arith.
intros n H'3; generalize H'1; case y; simpl in |- *; auto with arith.
intros H'4; Contradict H'4; auto with arith.
Qed.

Lemma div_SxS :
 forall x y q r : nat,
 0 < r -> is_div x y q r -> is_div (pred x) y q (pred r).
Proof.
intros x y q r H' (H'1, H'2); split; auto.
apply Nat.le_lt_trans with (2 := H'1); auto with arith.
rewrite H'2; generalize H'; case r; simpl in |- *; auto.
intros H'3; Contradict H'3; auto with arith.
intros r'; rewrite <- plus_n_Sm; auto.
Qed.

Lemma div_unic_q :
 forall a b q1 q2 r1 r2 : nat,
 is_div a b q1 r1 -> is_div a b q2 r2 -> q1 = q2.
Proof.
intros a b q1 q2 r1 r2 (H0, H1) (H2, H3).
case (Nat.le_gt_cases q1 q2); intros H4.
case (proj1 (Nat.lt_eq_cases _ _) H4); auto; clear H4; intros H4.
Contradict H0; auto; apply Nat.le_ngt.
apply (fun p n m : nat => Nat.add_le_mono_l n m p) with (q1 * b).
rewrite <- H1; rewrite H3; auto with arith.
apply Nat.le_trans with (q2 * b + 0); auto with arith.
replace (q1 * b + b) with (S q1 * b);
 [ repeat rewrite (fun x => Nat.mul_comm x b) | simpl in |- * ]; 
 auto with arith.
Contradict H2; auto; apply Nat.le_ngt.
apply (fun p n m : nat => Nat.add_le_mono_l n m p) with (q2 * b).
rewrite <- H3; rewrite H1; auto with arith.
apply Nat.le_trans with (q1 * b + 0); auto with arith.
replace (q2 * b + b) with (S q2 * b);
 [ repeat rewrite (fun x => Nat.mul_comm x b) | simpl in |- * ]; 
 auto with arith.
Qed.

Lemma div_unic_r :
 forall a b q1 q2 r1 r2 : nat,
 is_div a b q1 r1 -> is_div a b q2 r2 -> r1 = r2.
Proof.
intros a b q1 q2 r1 r2 (H0, H1) (H2, H3).
apply Nat.add_cancel_l with (q1 * b).
rewrite <- H1; rewrite H3; rewrite (div_unic_q a b q1 q2 r1 r2); try split;
 auto with arith.
Qed.

Lemma quot_eq :
 forall a b c q1 r1 q2 r2 : nat,
 a = b -> is_div a c q1 r1 -> is_div b c q2 r2 -> q1 = q2.
Proof.
intros a b c q1 r1 q2 r2 H H0 H1; apply div_unic_q with (1 := H0) (r2 := r2).
rewrite H; auto.
Qed.

Lemma mult_div_r : forall x y q r : nat, is_div (x * y) y q r -> r = 0.
Proof.
intros x y q r (H1, H2).
apply div_unic_r with (a := x * y) (b := y) (q1 := q) (q2 := x); split;
 auto with arith.
apply Nat.le_lt_trans with (m := r); auto with arith.
Qed.

Lemma mult_div_q : forall x y q r : nat, is_div (x * y) y q r -> q = x.
Proof.
intros x y q r (H1, H2).
apply div_unic_q with (a := x * y) (b := y) (r1 := r) (r2 := 0); split; auto.
apply Nat.le_lt_trans with (m := r); auto with arith.
Qed.

Lemma diveucl_divex :
 forall a b : nat,
 diveucl a b -> exists q : _, (exists r : _, is_div a b q r).
Proof.
intros a b H; case H.
intros q r H' H'0; exists q; exists r; split; auto.
Qed.

Lemma div_ex :
 forall a b : nat, b <> 0 -> exists q : _, (exists r : _, is_div a b q r).
Proof.
intros a b H; apply diveucl_divex.
apply eucl_dev.
generalize H; case b; auto with arith.
Qed.
(*****************************************************************************
  * Divides 
  * * b divides a -> [(divides a b)] *)
 
Definition divides (a b : nat) : Prop := exists q : nat, b = q * a.
 
Lemma div_ref : forall a : nat, divides a a.
Proof.
intros a; exists 1; auto with arith.
Qed.

Lemma div_divides :
 forall x y : nat, (exists q : _, is_div x y q 0) -> divides y x.
Proof.
intros x y (q, (H1, H2)); exists q; rewrite H2; auto with arith.
Qed.

Lemma divides_div :
 forall x y : nat, 0 < y -> divides y x -> exists q : _, is_div x y q 0.
Proof.
intros x y H'1 (q, H'2); exists q; split; try rewrite H'2; auto with arith.
Qed.

Lemma divides_dec' :
 forall x y : nat,
 {(exists q : _, is_div x y q 0)} + {~ (exists q : _, is_div x y q 0)}.
Proof.
intros x y; case y; auto.
right; red in |- *; intros (q, (H1, H2)); Contradict H1; auto with arith.
intros y'; case (eucl_dev (S y') (Nat.lt_0_succ y') x).
intros q r; case r; auto.
intros H' H'0; left; exists q; split; try rewrite H'0; auto with arith.
intros n H' H'0; right; red in |- *; intros (q1, (H1, H2)); absurd (0 = S n);
 auto with arith.
apply div_unic_r with (a := x) (b := S y') (q1 := q1) (q2 := q); split;
 auto with arith.
Qed.

Lemma divides_dec : forall x y : nat, {divides x y} + {~ divides x y}.
Proof.
intros x y; case x; case y; auto.
left; exists 0; auto.
intros n; right; red in |- *; intros (q, H').
rewrite (Nat.mul_comm q 0) in H'; discriminate.
intros n; left; exists 0; auto.
intros x' y'; case (divides_dec' (S x') (S y')); auto.
intros H'; left; apply div_divides; auto.
intros H'; right; red in |- *; intros (q1, H1); case H'; auto.
exists q1; split; try rewrite H1; auto with arith.
Qed.

Lemma all_divides_O : forall n : nat, divides n 0.
Proof.
intros n; exists 0; auto.
Qed.

Lemma SO_divides_all : forall n : nat, divides 1 n.
Proof.
intros n; exists n; auto with arith.
Qed.

Lemma divides_plus1 :
 forall a b c : nat, divides a b -> divides a c -> divides a (b + c).
Proof.
intros a b c (q1, H1) (q2, H2); exists (q1 + q2); rewrite H1; rewrite H2;
 auto with arith.
Qed.

Record division_witness (a n : nat) : Type := {
  quotient : nat;
  quotient_exact : n = quotient * a
}.

Lemma divides_plus2 :
 forall a b c : nat,
 forall wb : division_witness a b,
 forall ws : division_witness a (b + c),
 exists wc : division_witness a c,
   quotient _ _ wc = quotient _ _ ws - quotient _ _ wb.
Proof.
intros a b c (q1, H1) (q2, H2).
assert (Hc : c = (q2 - q1) * a).
{ rewrite Nat.mul_sub_distr_r, <- H2, <- H1.
  lia. }
exists {| quotient := q2 - q1; quotient_exact := Hc |}.
reflexivity.
Qed.
