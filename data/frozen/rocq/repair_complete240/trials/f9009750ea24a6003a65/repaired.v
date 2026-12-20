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
    Proof of Bertrand's conjecture: PowerDiv.v
                                         Laurent.Thery@inria.fr (2002)
  *********************************************************************)
From Coq Require Import ArithRing Lia.
From Bertrand Require Export Div Gcd Factorial_bis DivDirac Summation.

(** Auxillary function that tries to find the maximal exponent of q that
   divides p*)

Fixpoint power_div_aux (p q n : nat) {struct n} : nat :=
  match pdiv p q with
  | (p1, O) => match n with
               | O => 0
               | S n1 => S (power_div_aux p1 q n1)
               end
  | (p1, _) => 0
  end.

Theorem power_div_aux_def :
 forall p q n : nat,
 0 < p ->
 1 < q ->
 p < power q n ->
 divides (power q (power_div_aux p q n)) p /\
 ~ divides (power q (1 + power_div_aux p q n)) p.
Proof.
intros p q n; generalize p q; clear p q; elim n.
intros p q H H0 H1; Contradict H1; auto with arith.
intros n1 Rec p q H1 H2 H3.
unfold power_div_aux in |- *.
generalize (pdiv_def p q); case (pdiv p q); fold power_div_aux in |- *.
intros q1 r1; case r1.
intros H4; case H4.
apply Nat.lt_trans with (2 := H2); auto with arith.
rewrite <- plus_n_O; intros H5 H6; rewrite H5.
case (Rec q1 q); auto with arith.
apply lt_mult_right_anti with q; auto with arith.
repeat rewrite (Nat.mul_comm q); simpl in |- *; rewrite <- H5; auto.
apply lt_mult_right_anti with q; auto with arith.
replace (q * q1) with p; auto with arith.
repeat rewrite (Nat.mul_comm q); auto.
simpl in |- *; repeat rewrite (Nat.mul_comm q1).
intros H7 H8; split.
apply divides_mult1; auto.
red in |- *; intros H9; case H8; apply divides_mult2 with (2 := H9); auto.
intros r2 H4; case H4; simpl in |- *.
apply Nat.lt_trans with (2 := H2); auto with arith.
intros H5 H6; split.
apply SO_divides_all.
red in |- *; intros (q2, H7); absurd (S r2 = 0); auto with arith.
apply (div_unic_r p q q1 q2); split; auto.
apply Nat.lt_trans with (2 := H2); auto with arith.
rewrite H7; ring.
Qed.

(** Power_div: 
 (power_div p q): find the maximal power of q that divides p *)

Definition power_div (p q : nat) := power_div_aux p q p.

Theorem power_div_id : forall n : nat, 0 < n -> power_div n n = 1.
Proof.
intros n; case n; unfold power_div in |- *; simpl in |- *; auto with arith.
intros n1; unfold pdiv in |- *; simpl in |- *.
rewrite ominus_id; case n1; simpl in |- *; auto with arith.
Qed.

Theorem power_div_divides :
 forall p q : nat, 0 < p -> 1 < q -> divides (power q (power_div p q)) p.
Proof.
intros p q H1 H2; case (power_div_aux_def p q p); auto with arith.
apply power_id_lt; auto.
Qed.

Theorem power_div_not_divides :
 forall p q : nat,
 0 < p -> 1 < q -> ~ divides (power q (1 + power_div p q)) p.
Proof.
intros p q H1 H2; case (power_div_aux_def p q p); auto with arith.
apply power_id_lt; auto.
Qed.

Definition power_div_checked (p q r : nat) : option nat :=
  if divides1_dec (power q (1 + r)) p then None else Some (power_div p q).

Theorem power_div_inv :
 forall p q r : nat, 0 < p -> 1 < q ->
 (power_div_checked p q r = Some r <->
  divides (power q r) p /\ ~ divides (power q (1 + r)) p).
Proof.
intros p q r Hp Hq.
unfold power_div_checked.
destruct (divides1_dec (power q (1 + r)) p) as [Hnext | Hnext].
- split.
  + discriminate.
  + intros [_ Hnot]; contradiction.
- split.
  + intros H; injection H as Heq; subst r.
    split; [apply power_div_divides | apply power_div_not_divides]; assumption.
  + intros [Hdiv Hnot].
    assert (Heq : r = power_div p q).
    { destruct (Nat.lt_trichotomy r (power_div p q)) as [Hlt | [Heq | Hgt]].
      - exfalso; apply Hnot.
        eapply divides_trans with (b := power q (power_div p q)).
        + apply divides_power; auto with arith.
        + apply power_div_divides; assumption.
      - exact Heq.
      - exfalso; apply (power_div_not_divides p q Hp Hq).
        eapply divides_trans with (b := power q r).
        + apply divides_power; auto with arith.
        + exact Hdiv. }
    now rewrite Heq.
Qed.
