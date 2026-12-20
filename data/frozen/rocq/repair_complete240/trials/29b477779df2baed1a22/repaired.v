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
change (power_div (binomial (2 * n) n) p = power_div (binomial (2 * n) n) p /\
 power p (power_div (binomial (2 * n) n) p) = power p (power_div (binomial (2 * n) n) p) /\
 power p (power_div (binomial (2 * n) n) p) <= 2 * n).
split; [reflexivity |].
split; [reflexivity |].
assert (Hprime : 1 < p) by (apply lt_prime; assumption).
remember (power_div (binomial (2 * n) n) p) as e eqn:Heq.
apply Nat.nlt_ge; intro Hbig.
assert (He : 0 < e).
{ destruct e; simpl in Hbig; lia. }
destruct e as [|[|r]]; [lia| |].
- assert (Hpow : 2 * n < power p (2 + 0)).
  { apply Nat.lt_trans with (power p 1); auto.
    apply power_lt_mono; auto with arith. }
  pose proof (power_div_binomial n p 0 Hp Hn Hpow) as H.
  rewrite <- Heq in H; change (1 = div (2 * n) (power p 1) - 2 * div n (power p 1)) in H.
  assert (Hz : div (2 * n) p = 0).
  { destruct (div (2 * n) p) eqn:Hd; auto.
    pose proof (div_le (2 * n) p ltac:(auto with arith)).
    rewrite Hd in H0. rewrite power_SO in Hbig.
    nia. }
  rewrite power_SO in H; rewrite Hz in H; simpl in H; discriminate.
- assert (Hsum := power_div_binomial n p r Hp Hn Hbig).
  rewrite <- Heq in Hsum.
  assert (Hbound : sum_nm 1 r (fun x => div (2 * n) (power p x) - 2 * div n (power p x)) <= S r).
  { eapply Nat.le_trans with (m := sum_nm 1 r (fun _ => 1)).
    - apply sum_nm_le; intros x Hx Hx'.
      pose proof (div_mult_lt2 n (power p x) 0 ltac:(apply power_lt_O; auto with arith)).
      lia.
    - rewrite sum_nm_c; lia. }
  lia.
Qed.
