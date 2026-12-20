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
    Proof of Bertrand's conjecture: PowerBinomial.v
                                         Laurent.Thery@inria.fr (2002)
  *********************************************************************)
From Coq Require Import Wf_nat ArithRing.
From Bertrand Require Export PrimeDirac.
From Coq Require Import Lia.

(** Exact expression for the maximal exponent of binomial 2n n.  *)

Theorem power_div_binomial :
 forall n p r : nat,
 prime p ->
 0 < n ->
 2 * n < power p (2 + r) ->
 power_div (binomial (2 * n) n) p =
 sum_nm 1 r (fun x => div (2 * n) (power p x) - 2 * div n (power p x)).
Proof.
intros n p r H H0 H1.
cut (0 < p); [ intros Hp | apply Nat.lt_trans with (2 := lt_prime _ H) ];
 auto with arith.
rewrite <-
 sum_nm_minus
              with
              (f := fun x => div (2 * n) (power p x))
             (g := fun x => 2 * div n (power p x)).
apply eq_sym.
apply Nat.add_sub_eq_l.
rewrite <- sum_nm_times with (f := fun x : nat => div n (power p x)).
repeat rewrite <- power_div_fact_prime_div; auto with arith.
replace (2 * power_div (factorial n) p) with
 (power_div (factorial n) p + power_div (factorial n) p);
 [ idtac | simpl in |- *; ring ].
repeat rewrite <- power_div_mult_prime; auto with arith.
apply f_equal2 with (f := power_div); auto with arith.
apply sym_equal; replace (2 * n) with (n + n);
 [ rewrite <- binomial_fact | simpl in |- * ]; ring.
replace (2 * n) with (n + n); try apply binomial_lt; auto with arith; ring.
apply Nat.le_lt_trans with (2 := H1).
simpl in |- *; auto with arith.
intros x H2 H3.
apply div_mult_le; auto with arith.
apply power_lt_O; auto with arith.
Qed.

Definition binomial_prime_power_data (n p : nat) : nat * nat :=
  let exponent := power_div (binomial (2 * n) n) p in
  (exponent, power p exponent).

Theorem power_div_binomial1 :
 forall n p : nat, prime p -> 0 < n ->
 fst (binomial_prime_power_data n p) = power_div (binomial (2 * n) n) p /\
 snd (binomial_prime_power_data n p) = power p (fst (binomial_prime_power_data n p)) /\
 snd (binomial_prime_power_data n p) <= 2 * n.
Proof.
intros n p Hp Hn.
split; [reflexivity |].
split; [reflexivity |].
change (power p (power_div (binomial (2 * n) n) p) <= 2 * n).
assert (Hp1 : 1 < p) by (apply lt_prime; exact Hp).
assert (Hp0 : 0 < p) by lia.
set (k := power_div (binomial (2 * n) n) p).
assert (Hterm : forall x, div (2 * n) (power p x) - 2 * div n (power p x) <= 1).
{ intro x. pose proof (div_mult_lt2 n (power p x) 0 (power_lt_O p x Hp0)). lia. }
assert (Hsum : forall r, sum_nm 1 r
  (fun x => div (2 * n) (power p x) - 2 * div n (power p x)) <= S r).
{ intro r. eapply Nat.le_trans.
  - apply sum_nm_le with (g := fun _ => 1). intros. apply Hterm.
  - rewrite sum_nm_c. lia. }
destruct k as [|j] eqn:Hk.
- simpl. lia.
- destruct (le_gt_dec (power p (S j)) (2 * n)) as [H|H]; auto.
  assert (Hbig : 2 * n < power p (2 + j)).
  { eapply Nat.lt_trans; [exact H|]. apply power_lt_mono; lia. }
  assert (Hzero : div (2 * n) (power p (S j)) - 2 * div n (power p (S j)) = 0).
  { rewrite lt_div_O by exact H. reflexivity. }
  assert (Hval := power_div_binomial n p j Hp Hn Hbig).
  unfold k in Hk. rewrite Hk in Hval.
  destruct j as [|j].
  + simpl in Hval. simpl in Hzero. lia.
  + rewrite sum_nm_f in Hval. replace (1 + S j) with (S (S j)) in Hval by lia.
    rewrite Hzero in Hval. specialize (Hsum j). lia.
Qed.
