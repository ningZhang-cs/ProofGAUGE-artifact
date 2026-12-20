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
    Proof of Bertrand's conjecture: PrimeDirac.v
                                         Laurent.Thery@inria.fr (2002)
  *********************************************************************)
From Coq Require Import ArithRing Wf_nat Lia.
From Bertrand Require Export PowerDiv Binomial Product.

Theorem prime_div_factorial_le :
 forall n p : nat, prime p -> divides p (factorial n) -> p <= n.
Proof.
intros n p H; elim n; auto.
intros (x, H1); Contradict H; auto.
replace p with 1; auto with arith.
generalize H1; case x; case p; simpl in |- *; auto;
 try (intros; discriminate).
intros n1 H2; rewrite H2; auto.
intros n1 n2; case n2; simpl in |- *;
 repeat (rewrite <- plus_n_Sm || rewrite <- plus_n_O; simpl in |- *);
 auto with arith.
intros n3; repeat rewrite <- plus_n_Sm; intros; discriminate.
intros n0 H0 H1; case (L_Euclides2 p (S n0) (factorial n0)); auto with arith.
intros H2; apply divides_le; auto.
Qed.

(** (prime_dirac n) is n if n is prime 1 otherwise *)

Definition prime_dirac (n : nat) :=
  match primeb n with
  | true => n
  | false => 1
  end.
 
Theorem prod_prime_dirac_div :
 forall n m p : nat,
 (forall x : nat, n <= x -> x <= n + m -> divides (prime_dirac x) p) ->
 divides (prod_nm n m (fun x => prime_dirac x)) p.
Proof.
intros n m; elim m; auto.
simpl in |- *; auto with arith.
intros m1 H p H0.
rewrite prod_nm_f.
cut (divides (prime_dirac (n + S m1)) p); auto with arith.
unfold prime_dirac in |- *; generalize (primeb_correct (n + S m1));
 case (primeb (n + S m1)); fold prime_dirac in |- *; 
 intros H1 (x, H2); rewrite H2.
apply divides_mult; auto with arith.
apply H; auto with arith.
intros x1 H3 H4.
cut (divides (prime_dirac x1) p); auto with arith.
unfold prime_dirac in |- *; generalize (primeb_correct x1); case (primeb x1);
 fold prime_dirac in |- *; intros H5 H6.
apply L_Euclides1 with (a := n + S m1); auto with arith.
rewrite Nat.mul_comm; rewrite <- H2; auto.
red in |- *; intros H7; absurd (x1 = n + S m1).
red in |- *; intros H8; Contradict H4; auto.
rewrite H8; auto with arith.
case H1; intros H8 H9; apply sym_equal; apply H9; auto with arith.
red in |- *; intros H10; Contradict H5; auto; rewrite H10; auto with arith.
apply SO_divides_all.
apply H0; auto with arith.
apply Nat.le_trans with (1 := H4); auto with arith.
repeat rewrite Nat.mul_1_r.
apply H; auto with arith.
intros x1 H3 H4.
rewrite Nat.mul_1_r in H2; rewrite <- H2; auto with arith.
apply H0; auto with arith.
apply Nat.le_trans with (1 := H4); auto with arith.
Qed.

Theorem prime_dirac_divides_binomial :
 forall n m p : nat,
 n < p -> m < p -> p <= n + m -> divides (prime_dirac p) (binomial (n + m) n).
Proof.
intros n m p H H0 H1.
unfold prime_dirac in |- *; generalize (primeb_correct p); case (primeb p);
 auto.
intros H2.
apply L_Euclides1 with (a := factorial m); auto with arith.
apply L_Euclides1 with (a := factorial n); auto with arith.
rewrite Nat.mul_assoc.
rewrite (fun x y z => Nat.mul_comm (x * y) z).
rewrite binomial_fact.
generalize H1; elim m; simpl in |- *; auto with arith.
rewrite <- plus_n_O; intros H3; Contradict H; auto with arith.
intros m1; repeat rewrite <- plus_n_Sm.
intros H3 H4; inversion H4; auto.
exists (factorial (n + m1)); rewrite Nat.mul_comm; simpl in |- *; auto.
apply divides_trans with (1 := H3 H6).
exists (S (n + m1)); auto.
red in |- *; intros H3; contradict H; auto with arith.
apply Nat.le_ngt; apply prime_div_factorial_le; auto.
red in |- *; intros H3; contradict H0; auto with arith.
apply Nat.le_ngt; apply prime_div_factorial_le; auto.
Qed.
 
Theorem prime_prime_dirac : forall p : nat, prime p -> prime_dirac p = p.
Proof.
intros p; unfold prime_dirac in |- *; generalize (primeb_correct p);
 case (primeb p); auto with arith.
intros H H0; case H; auto.
Qed.

Theorem not_prime_prime_dirac :
 forall p : nat, ~ prime p -> prime_dirac p = 1.
Proof.
intros p; unfold prime_dirac in |- *; generalize (primeb_correct p);
 case (primeb p); auto with arith.
intros H H0; case H0; auto.
Qed.

Theorem prod_power_div_aux :
 forall n p q : nat,
 0 < n ->
 p <= q ->
 (forall x : nat, p < x -> prime x -> ~ divides x n) ->
 prod_nm 0 p (fun x : nat => power (prime_dirac x) (power_div n x)) =
 prod_nm 0 q (fun x : nat => power (prime_dirac x) (power_div n x)).
Proof.
intros n p q Hn H H0; case (proj1 (Nat.lt_eq_cases _ _) H); intros H1;
 [ idtac | rewrite H1 ]; auto.
rewrite prod_nm_split with (r := p) (q := q); auto.
replace
 (prod_nm (1 + (0 + p)) (q - (1 + p))
    (fun x : nat => power (prime_dirac x) (power_div n x))) with 1;
 auto with arith.
pattern 1 at 1 in |- *; rewrite <- (SO_power (S (q - (1 + p))));
 apply sym_equal.
rewrite <- prod_nm_c with (p := 1 + (0 + p)) (c := 1).
apply prod_nm_ext.
intros x H2.
unfold prime_dirac in |- *; generalize (primeb_correct (1 + (0 + p) + x));
 case (primeb (1 + (0 + p) + x)).
intros H3; generalize (power_div_divides n (1 + (0 + p) + x)).
case (power_div n (1 + (0 + p) + x)); auto.
intros n0 H4; case (H0 (1 + (0 + p) + x)); auto with arith.
rewrite <- (power_SO (1 + (0 + p) + x)); auto with arith.
apply divides_trans with (power (1 + (0 + p) + x) (S n0)); auto with arith.
apply H4; auto with arith.
case (prime_2_or_more _ H3); auto with arith.
intros H5; rewrite H5; auto with arith.
intros H3; apply SO_power; auto with arith.
Qed.

Theorem prod_power_div :
 forall n p q : nat,
 0 < n ->
 (forall x : nat, p < x -> prime x -> ~ divides x n) ->
 (forall x : nat, q < x -> prime x -> ~ divides x n) ->
 prod_nm 0 p (fun x : nat => power (prime_dirac x) (power_div n x)) =
 prod_nm 0 q (fun x : nat => power (prime_dirac x) (power_div n x)).
Proof.
intros n p q H H0 H1; case (Nat.le_gt_cases p q); intros H2.
apply prod_power_div_aux; auto.
apply sym_equal; apply prod_power_div_aux; auto with arith.
Qed.

Theorem prod_power_div_mult :
 forall n m p q r : nat,
 0 < n ->
 0 < m ->
 (forall x : nat, p < x -> prime x -> ~ divides x n) ->
 (forall x : nat, q < x -> prime x -> ~ divides x m) ->
 (forall x : nat, r < x -> prime x -> ~ divides x (n * m)) ->
 prod_nm 0 r (fun x : nat => power (prime_dirac x) (power_div (n * m) x)) =
 prod_nm 0 p (fun x : nat => power (prime_dirac x) (power_div n x)) *
 prod_nm 0 q (fun x : nat => power (prime_dirac x) (power_div m x)).
Proof.
intros n m p q r H H0 H1 H2 H3.
rewrite prod_power_div with (p := p) (q := r); auto with arith.
rewrite prod_power_div with (p := q) (q := r); auto with arith.
rewrite prod_nm_mult; auto with arith.
apply prod_nm_ext; auto with arith.
intros x H4; simpl in |- *.
unfold prime_dirac in |- *; generalize (primeb_correct x); case (primeb x).
intros H5; rewrite power_div_mult_prime; auto with arith.
apply sym_equal; apply power_mult.
repeat rewrite SO_power; auto.
intros x H4 H'4; red in |- *; intros H5; case (H3 x); auto with arith.
apply divides_trans with (1 := H5); auto with arith.
exists n; auto with arith.
intros x H4 H'4; red in |- *; intros H5; case (H3 x); auto with arith.
apply divides_trans with (1 := H5); auto with arith.
exists m; auto with arith.
Qed.

Theorem prime_dirac_le_1 : forall n : nat, 1 <= prime_dirac n.
Proof.
intros n; generalize (prime_2_or_more n); unfold prime_dirac in |- *;
 generalize (primeb_correct n); case (primeb n); auto with arith.
intros H1 H2; case (H2 H1); auto with arith; intros H3;
 rewrite H3 || apply Nat.lt_le_incl; auto with arith.
Qed.

Theorem prod_prime_dirac_le_1 :
 forall n : nat, 1 <= prod_nm 0 n (fun x => prime_dirac x).
Proof.
intros n; elim n; auto.
intros n0 H; rewrite prod_nm_f.
apply Nat.le_trans with (prod_nm 0 n0 (fun x : nat => prime_dirac x) * 1);
 auto with arith.
apply (fun m n p : nat => Nat.mul_le_mono_l p n m).
apply prime_dirac_le_1.
Qed.

Theorem prime_not_prime_S : forall n : nat, 2 < n -> prime n -> ~ prime (S n).
Proof.
intros n H (H1, H3); case (odd_or_even n); intros (n1, H2).
absurd (n = 2).
Contradict H; rewrite H; auto with arith.
apply H3; auto with arith; exists n1; rewrite Nat.mul_comm; auto.
red in |- *; intros (H4, H5); absurd (S n = 2).
Contradict H; rewrite <- H; auto with arith.
apply H5; auto with arith; exists (S n1); rewrite H2.
lia.
Qed.

Theorem div_plus : forall n m : nat, 0 < n -> div (n + m) n = 1 + div m n.
Proof.
intros n m H; apply sym_equal; apply div_unique; auto.
replace (n * (1 + div m n)) with (n + n * div m n);
 [ apply Nat.add_le_mono_l; apply div_le | ring ]; auto with arith.
replace (n * (1 + (1 + div m n))) with (n + n * (1 + div m n));
 [ apply Nat.add_lt_mono_l; apply div_lt | ring ]; auto with arith.
Qed.

Theorem prod_prime_le_aux :
 forall (c n : nat) (f : nat -> nat),
 0 < c ->
 (forall x : nat, x <= n + power 2 4 -> prime x -> f x <= c) ->
 (forall x : nat, x <= n + power 2 4 -> ~ prime x -> f x = 1) ->
 prod_nm 0 (n + power 2 4) (fun x => f x) <=
 power c (div (n + power 2 4) 2 - 1).
Proof.
intros c n.
generalize (primeb_correct 0); intros P1; simpl in P1.
generalize (primeb_correct 1); intros P2; simpl in P2.
generalize (primeb_correct 2); intros P3; simpl in P3.
generalize (primeb_correct 3); intros P4; simpl in P4.
generalize (primeb_correct 4); intros P5; simpl in P5.
generalize (primeb_correct 5); intros P6; simpl in P6.
generalize (primeb_correct 6); intros P7; simpl in P7.
generalize (primeb_correct 7); intros P8; simpl in P8.
generalize (primeb_correct 8); intros P9; simpl in P9.
generalize (primeb_correct 9); intros P10; simpl in P10.
generalize (primeb_correct 10); intros P11; simpl in P11.
generalize (primeb_correct 11); intros P12; simpl in P12.
generalize (primeb_correct 12); intros P13; simpl in P13.
generalize (primeb_correct 13); intros P14; simpl in P14.
generalize (primeb_correct 14); intros P15; simpl in P15.
generalize (primeb_correct 15); intros P16; simpl in P16.
generalize (primeb_correct 16); intros P17; simpl in P17.
generalize (primeb_correct 17); intros P18; simpl in P18.
pattern n in |- *; apply lt_wf_ind; clear n.
intros n; case n.
simpl in |- *.
intros Rec f H H0 H1.
rewrite (H1 0); try rewrite Nat.mul_1_l; repeat apply le_n_S; auto with arith.
rewrite (H1 1); try rewrite Nat.mul_1_l; repeat apply le_n_S; auto with arith.
rewrite (H1 4); try rewrite Nat.mul_1_l; repeat apply le_n_S; auto with arith.
rewrite (H1 6); try rewrite Nat.mul_1_l; repeat apply le_n_S; auto with arith.
rewrite (H1 8); try rewrite Nat.mul_1_l; repeat apply le_n_S; auto with arith.
rewrite (H1 9); try rewrite Nat.mul_1_l; repeat apply le_n_S; auto with arith.
rewrite (H1 10); try rewrite Nat.mul_1_l; repeat apply le_n_S; auto with arith.
rewrite (H1 12); try rewrite Nat.mul_1_l; repeat apply le_n_S; auto with arith.
rewrite (H1 14); try rewrite Nat.mul_1_l; repeat apply le_n_S; auto with arith.
rewrite (H1 15); try rewrite Nat.mul_1_l; repeat apply le_n_S; auto with arith.
rewrite (H1 16); try rewrite Nat.mul_1_l; repeat apply le_n_S; auto with arith.
apply Nat.le_trans with (power c 6).
simpl in |- *; repeat rewrite Nat.mul_1_r; repeat apply le_mult; auto; apply H0;
 repeat apply le_n_S; auto with arith.
change (power c 6 <= power c 7) in |- *; apply power_le_mono; auto.
clear n; intros n; case n.
simpl in |- *.
intros Rec f H H0 H1; try assumption.
rewrite (H1 0); try rewrite Nat.mul_1_l; repeat apply le_n_S; auto with arith.
rewrite (H1 1); try rewrite Nat.mul_1_l; repeat apply le_n_S; auto with arith.
rewrite (H1 4); try rewrite Nat.mul_1_l; repeat apply le_n_S; auto with arith.
rewrite (H1 6); try rewrite Nat.mul_1_l; repeat apply le_n_S; auto with arith.
rewrite (H1 8); try rewrite Nat.mul_1_l; repeat apply le_n_S; auto with arith.
rewrite (H1 9); try rewrite Nat.mul_1_l; repeat apply le_n_S; auto with arith.
rewrite (H1 10); try rewrite Nat.mul_1_l; repeat apply le_n_S; auto with arith.
rewrite (H1 12); try rewrite Nat.mul_1_l; repeat apply le_n_S; auto with arith.
rewrite (H1 14); try rewrite Nat.mul_1_l; repeat apply le_n_S; auto with arith.
rewrite (H1 15); try rewrite Nat.mul_1_l; repeat apply le_n_S; auto with arith.
rewrite (H1 16); try rewrite Nat.mul_1_l; repeat apply le_n_S; auto with arith.
simpl in |- *; repeat rewrite Nat.mul_1_r; repeat apply le_mult; auto; apply H0;
 repeat apply le_n_S; auto with arith.
intros n0 Rec f H H0 H1.
cut (1 <= div (n0 + power 2 4) 2); [ intros Hle | idtac ].
repeat (rewrite Nat.add_succ_comm; rewrite <- plus_n_Sm); repeat rewrite prod_nm_f.
case (prime_dec (0 + S (n0 + power 2 4))); intros H4.
rewrite (H1 (0 + S (S (n0 + power 2 4)))); auto with arith.
rewrite Nat.mul_1_r.
replace (div (S (S (n0 + power 2 4))) 2) with (div (2 + (n0 + power 2 4)) 2);
 [ rewrite div_plus | simpl in |- * ]; auto with arith.
replace (power c (1 + div (n0 + power 2 4) 2 - 1)) with
 (power c (div (n0 + power 2 4) 2 - 1) * c).
apply le_mult; auto with arith.
apply Rec; auto with arith.
intros x H5 H6; apply H0; auto with arith.
apply Nat.le_trans with (1 := H5); auto with arith.
intros x H5 H6; apply H1; auto with arith.
apply Nat.le_trans with (1 := H5); auto with arith.
pattern c at 2 in |- *; rewrite <- (power_SO c); rewrite power_mult.
rewrite plus_minus_assoc; auto with arith.
rewrite <- plus_n_Sm; auto with arith.
apply prime_not_prime_S; auto with arith.
simpl in |- *; rewrite <- plus_n_Sm; rewrite <- plus_n_Sm; auto with arith.
rewrite H1; try rewrite Nat.mul_1_r; auto with arith.
replace (div (S (S (n0 + power 2 4))) 2) with (div (2 + (n0 + power 2 4)) 2);
 [ rewrite div_plus | simpl in |- * ]; auto with arith.
replace (power c (1 + div (n0 + power 2 4) 2 - 1)) with
 (power c (div (n0 + power 2 4) 2 - 1) * c).
apply le_mult; auto with arith.
apply Rec; auto with arith.
intros x H5 H6; apply H0; auto with arith.
apply Nat.le_trans with (1 := H5); auto with arith.
intros x H5 H6; apply H1; auto with arith.
apply Nat.le_trans with (1 := H5); auto with arith.
case (prime_dec (0 + S (S (n0 + power 2 4)))); intros Hp'.
simpl in |- *; auto with arith.
rewrite H1; auto with arith.
pattern c at 2 in |- *; rewrite <- (power_SO c); rewrite power_mult.
rewrite plus_minus_assoc; auto with arith.
simpl in |- *; replace (n0 + 16) with (2 + (n0 + 14)) by ring;
 rewrite div_plus; auto with arith.
Qed.

Theorem prod_prime_le :
 forall (c n : nat) (f : nat -> nat),
 power 2 4 <= n ->
 0 < c ->
 (forall x : nat, x <= n -> prime x -> f x <= c) ->
 (forall x : nat, x <= n -> ~ prime x -> f x = 1) ->
 prod_nm 0 n (fun x => f x) <= power c (div n 2 - 1).
Proof.
intros c n f H H0 H1 H2.
rewrite <- (Nat.sub_add (power 2 4) n); auto;
 apply prod_prime_le_aux; auto with arith.
intros x; rewrite (Nat.sub_add (power 2 4) n);
 auto with arith.
intros x; rewrite (Nat.sub_add (power 2 4) n);
 auto with arith.
Qed.

(** Majoration of the product of primes *)

From Coq Require Import List.

Definition prime_product_list (n : nat) : nat :=
  List.fold_right Nat.mul 1 (List.map prime_dirac (List.seq 0 (S n))).

Theorem prod_prime_lt :
 forall n : nat, 1 < n -> prime_product_list n < power 4 n.
Proof.
assert (Hlist : forall start count,
  List.fold_right Nat.mul 1 (List.map prime_dirac (List.seq start (S count))) =
  prod_nm start count (fun x => prime_dirac x)).
{ intros start count; revert start; induction count as [|count IH]; intro start.
  - simpl; lia.
  - change (prime_dirac start *
      List.fold_right Nat.mul 1 (List.map prime_dirac (List.seq (S start) (S count))) =
      prime_dirac start * prod_nm (S start) count (fun x => prime_dirac x)).
    rewrite IH; reflexivity. }
intro n; unfold prime_product_list; rewrite Hlist; revert n.
assert (Hsum : forall (f : nat -> nat) q i,
  i <= q -> f i <= sum_nm 0 q f).
{ intros f q; induction q as [|q IH]; intros i Hi.
  - assert (i = 0) by lia; subst; simpl; lia.
  - rewrite sum_nm_f; destruct (Nat.eq_dec i (S q)) as [->|Hne];
      [simpl; lia| specialize (IH i ltac:(lia)); lia]. }
assert (Hpair : forall (f : nat -> nat) q i j,
  i < j -> j <= q -> f i + f j <= sum_nm 0 q f).
{ intros f q; induction q as [|q IH]; intros i j Hij Hj; [lia|].
  rewrite sum_nm_f; destruct (Nat.eq_dec j (S q)) as [->|Hne].
  - simpl; pose proof (Hsum f q i ltac:(lia)); lia.
  - specialize (IH i j ltac:(lia) ltac:(lia)); lia. }
assert (Heven : forall k, binomial (2*k) k <= power 4 k).
{ intros k; change (binomial (2*k) k <= power (power 2 2) k).
  rewrite power_power, binomial2; apply Hsum; lia. }
assert (Hodd : forall k, binomial (2*k+1) k <= power 4 k).
{ intros k.
  pose proof (Hpair (fun x => binomial (2*k+1) x) (2*k+1) k (k+1) ltac:(lia) ltac:(lia)) as H.
  replace (2*k+1) with (k+(k+1)) in H by lia.
  rewrite <- (binomial_comp k (k+1)) in H.
  replace (k+(k+1)) with (S (2*k)) in H by lia.
  rewrite <- binomial2 in H; simpl power in H.
  change (binomial (2*k+1) k <= power (power 2 2) k).
  rewrite power_power. replace (2*k+1) with (S (2*k)) by lia.
  replace (k+(k+0)) with (2*k) in H by lia. lia. }
assert (Hupper : forall n m, m < n -> m + m >= n ->
  prod_nm (1+m) (n-(1+m)) (fun x => prime_dirac x) <= binomial n m).
{ intros n m Hmn Hhalf.
  apply divides_le.
  - assert (0 < binomial (m+(n-m)) m) by (apply binomial_lt; lia).
    replace (m+(n-m)) with n in H by lia; lia.
  - apply prod_prime_dirac_div; intros x Hx Hxn.
    replace n with (m+(n-m)) by lia.
    apply prime_dirac_divides_binomial; lia. }
intro n; induction n using lt_wf_ind; intro Hn.
destruct (le_lt_dec n 3) as [Hsmall|Hlarge].
- destruct n as [|[|[|[|n]]]]; try lia; vm_compute; lia.
- destruct (odd_or_even n) as [[k Hk]|[k Hk]].
  + subst n; assert (Hk2 : 1 < k) by lia.
    specialize (H k ltac:(lia) Hk2).
    pose proof (Hupper (2*k) k ltac:(lia) ltac:(lia)) as Hu.
    rewrite (prod_nm_split (fun x => prime_dirac x) 0 (2*k) k) by lia.
    simpl (1 + (0 + k));
    pose proof (Heven k) as Hb.
    replace (2*k) with (k+k) at 2 by lia; rewrite <- power_mult.
    replace (1+k) with (S k) in Hu by lia.
    replace (1+k) with (S k) by lia.
    pose proof (power_lt_O 4 k ltac:(lia)); nia.
  + subst n; assert (Hk2 : 1 < k+1) by lia.
    specialize (H (k+1) ltac:(lia) Hk2).
    pose proof (Hupper (2*k+1) (k+1) ltac:(lia) ltac:(lia)) as Hu.
    rewrite (prod_nm_split (fun x => prime_dirac x) 0 (2*k+1) (k+1)) by lia.
    simpl (1 + (0 + (k+1))).
    assert (Hb : binomial (2*k+1) (k+1) <= power 4 k).
    { replace (2*k+1) with (k+(k+1)) by lia.
      rewrite <- binomial_comp; replace (k+(k+1)) with (2*k+1) by lia; apply Hodd. }
    replace (2*k+1) with ((k+1)+k) at 2 by lia; rewrite <- power_mult; replace (1 + (k+1)) with (S (k+1)) in Hu |- * by lia; pose proof (power_lt_O 4 k ltac:(lia)); nia.
Qed.
