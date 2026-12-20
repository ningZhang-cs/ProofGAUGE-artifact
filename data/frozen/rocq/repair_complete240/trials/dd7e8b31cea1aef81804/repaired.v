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

(** Exact expression for the maximal exponent of binomial 2n n.  *)

Definition central_valuation_budget (n p k : nat) : nat :=
 sum_nm 0 k (fun x => div (2 * n) (power p x) - 2 * div n (power p x)).

Theorem power_div_binomial :
 forall n p k : nat,
 prime p -> 0 < n -> 0 < k -> 2 * n < power p (S k) ->
 power_div (binomial (2 * n) n) p = central_valuation_budget n p k.
Proof.
Require Import Coq.micromega.Lia.
intros n p k Hp Hn Hk Hbound.
destruct k as [|r]; [lia|].
assert (Hpn : 0 < p) by (pose proof (lt_prime p Hp); lia).
assert (Hboundn : n < power p (2 + r)) by (simpl in Hbound |- *; lia).
assert (Hb : 0 < binomial (2 * n) n).
{ replace (2 * n) with (n + n) by lia. apply binomial_lt; exact Hn. }
assert (Hfact := binomial_fact n n).
replace (n + n) with (2 * n) in Hfact by lia.
apply (f_equal (fun z => power_div z p)) in Hfact.
rewrite power_div_mult_prime in Hfact by auto with arith.
rewrite power_div_mult_prime in Hfact by auto with arith.
rewrite (power_div_fact_prime_div p (2 * n) r) in Hfact by (auto; lia).
rewrite (power_div_fact_prime_div p n r) in Hfact by auto.
unfold central_valuation_budget.
change (power_div (binomial (2 * n) n) p =
 (div (2 * n) 1 - 2 * div n 1) +
 sum_nm 1 r (fun x => div (2 * n) (power p x) - 2 * div n (power p x))).
assert (Hdiv1 : forall a, div a 1 = a).
{ intro a. pose proof (div_le a 1 ltac:(lia)).
  pose proof (div_lt a 1 ltac:(lia)). lia. }
rewrite !Hdiv1.
replace (2 * n - 2 * n) with 0 by lia.
rewrite Nat.add_0_l.
rewrite <- sum_nm_minus.
- rewrite <- sum_nm_times. lia.
- intros x _ _. apply div_mult_le. apply power_lt_O; exact Hpn.
Qed.
