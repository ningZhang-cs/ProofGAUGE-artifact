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
From Coq Require Import ArithRing.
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

Theorem power_div_inv :
 forall p q r : nat,
 0 < p ->
 1 < q ->
 divides (power q r) p -> ~ divides (power q (1 + r)) p -> r = power_div p q.
Proof.
intros p q r H H0 H1 H2.
case (Nat.le_gt_cases r (power_div p q)); intros H3.
case (proj1 (Nat.lt_eq_cases _ _) H3); intros H4; auto.
case H2.
apply divides_trans with (power q (power_div p q)).
exists (power q (power_div p q - (1 + r))).
rewrite power_mult.
rewrite Nat.sub_add; auto with arith.
apply power_div_divides; auto.
absurd (divides (power q (1 + power_div p q)) p).
apply power_div_not_divides; auto.
apply divides_trans with (2 := H1).
exists (power q (r - (1 + power_div p q))).
rewrite power_mult.
rewrite Nat.sub_add; auto with arith.
Qed.

Theorem power_div_mult_prime :
 forall p q r : nat,
 0 < q ->
 0 < r -> prime p -> power_div (q * r) p = power_div q p + power_div r p.
Proof.
intros p q r Hq Hr H; cut (1 < p); [ intros Hp | apply lt_prime; auto ].
apply sym_equal; apply power_div_inv; auto with arith.
rewrite <- power_mult; apply divides_mult.
apply power_div_divides; auto with arith.
apply power_div_divides; auto with arith.
red in |- *; intros (q1, H0);
 case
  (L_Euclides2 p (div q (power p (power_div q p)))
     (div r (power p (power_div r p)))); auto.
exists q1.
apply eq_mult with (power p (power_div q p + power_div r p)).
apply Nat.neq_0_lt_0.
rewrite <- power_mult; apply lt_O_mult; auto with arith.
apply power_lt_O; apply Nat.lt_trans with 1; auto with arith.
apply power_lt_O; apply Nat.lt_trans with 1; auto with arith.
replace (power p (power_div q p + power_div r p) * (q1 * p)) with (q * r).
rewrite <- power_mult; auto with arith.
apply sym_equal; pattern q at 1 in |- *;
 rewrite (divides_div (power p (power_div q p)) q); 
 auto with arith.
pattern r at 1 in |- *; rewrite (divides_div (power p (power_div r p)) r).
ring.
apply power_lt_O; apply Nat.lt_trans with 1; auto with arith.
apply power_div_divides; auto with arith.
apply power_lt_O; apply Nat.lt_trans with 1; auto with arith.
apply power_div_divides; auto with arith.
rewrite H0; simpl in |- *; ring.
intros (q2, H2); case (power_div_not_divides q p); auto with arith.
exists q2.
pattern q at 1 in |- *; rewrite (divides_div (power p (power_div q p)) q);
 auto with arith.
rewrite H2; simpl in |- *; ring.
apply power_lt_O; apply Nat.lt_trans with 1; auto with arith.
apply power_div_divides; auto with arith.
intros (q2, H2); case (power_div_not_divides r p); auto with arith.
exists q2.
pattern r at 1 in |- *; rewrite (divides_div (power p (power_div r p)) r);
 auto with arith.
rewrite H2; simpl in |- *; ring.
apply power_lt_O; apply Nat.lt_trans with 1; auto with arith.
apply power_div_divides; auto with arith.
Qed.

Theorem power_div_fact_prime :
 forall p n : nat,
 0 < n ->
 prime p ->
 power_div (factorial n) p = sum_nm 1 (pred n) (fun x => power_div x p).
Proof.
intros p n; elim n.
intros H1; inversion H1.
intros n1; case n1.
simpl in |- *; auto.
intros n2 Rec Hn2 H.
replace (factorial (S (S n2))) with (S (S n2) * factorial (S n2));
 auto with arith.
rewrite power_div_mult_prime; auto with arith.
rewrite Rec; auto with arith.
replace (pred (S (S n2))) with (S (pred (S n2))); auto with arith.
rewrite sum_nm_f; simpl in |- *; ring.
Qed.

From Coq Require Import List.
Definition dirac_power_prefix (p q count : nat) : list nat :=
  map (fun x => div_dirac p (power q x)) (seq 1 count).

Theorem div_dirac_power_div : forall p q r,
  0 < p -> 1 < q -> ~ divides (power q (2 + r)) p ->
  power_div p q = fold_right Nat.add 0 (dirac_power_prefix p q (S r)).
Proof.
intros p q r Hp Hq Hbound.
set (v := power_div p q).
assert (Hdown : forall a b, a <= b -> divides (power q b) p -> divides (power q a) p).
{ intros a b Hab Hb. eapply divides_trans; [|exact Hb].
  exists (power q (b-a)). rewrite power_mult, Nat.sub_add; auto. }
assert (Hvalue : forall x, x <= v -> div_dirac p (power q x) = 1).
{ intros x Hx. apply div_dirac_prop1.
  - apply power_lt_O; auto with arith.
  - eapply Hdown; [exact Hx | apply power_div_divides; assumption]. }
assert (Hzero : forall x, v < x -> div_dirac p (power q x) = 0).
{ intros x Hx. apply div_dirac_prop2.
  - apply power_lt_O; auto with arith.
  - intro Hdiv. apply (power_div_not_divides p q Hp Hq).
    eapply Hdown; [|exact Hdiv]. auto with arith. }
assert (Hsum : forall n, sum_nm 1 n (fun x => div_dirac p (power q x)) = Nat.min (S n) v).
{ intro n; induction n as [|n IH].
  - change (div_dirac p (power q 1) = Nat.min 1 v). destruct v as [|v].
    + rewrite Hzero by auto with arith. reflexivity.
    + rewrite Hvalue by auto with arith. reflexivity.
  - rewrite sum_nm_f, IH.
    destruct (Nat.le_gt_cases (S (S n)) v) as [Hle|Hgt].
    + rewrite Hvalue by auto with arith.
      rewrite !Nat.min_l by auto with arith. auto with arith.
    + rewrite Hzero by auto with arith.
      rewrite !Nat.min_r by auto with arith. auto with arith. }
assert (Hfold_add : forall l a,
  fold_right Nat.add a l = fold_right Nat.add 0 l + a).
{ intros l a; induction l as [|x l IH]; simpl; auto.
  rewrite IH, Nat.add_assoc; reflexivity. }
assert (Hfold : forall n,
  fold_right Nat.add 0 (dirac_power_prefix p q (S n)) =
  sum_nm 1 n (fun x => div_dirac p (power q x))).
{ intro n; induction n as [|n IH].
  - unfold dirac_power_prefix; simpl; now rewrite Nat.add_0_r.
  - unfold dirac_power_prefix in *.
    rewrite seq_S, map_app, fold_right_app.
    rewrite Hfold_add, IH, sum_nm_f. simpl. auto with arith. }
rewrite Hfold, Hsum. symmetry. apply Nat.min_r.
apply Nat.nlt_ge. intro Hgt. apply Hbound.
eapply Hdown; [|apply power_div_divides; assumption]. auto with arith.
Qed.
