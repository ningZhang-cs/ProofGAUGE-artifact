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

From Coq Require Import List.
Require Import Coq.micromega.Lia.
Import ListNotations.
Definition central_valuation_terms (n p r : nat) : list nat :=
 map (fun x => div (2 * n) (power p x) - 2 * div n (power p x)) (seq 1 (S r)).

Theorem power_div_binomial :
 forall n p r : nat,
 prime p -> 0 < n -> 2 * n < power p (2 + r) ->
 power_div (binomial (2 * n) n) p =
 fold_right Nat.add 0 (central_valuation_terms n p r).
Proof.
intros n p r Hp Hn Hr.
assert (Hfold : forall (f : nat -> nat) k m,
  fold_right Nat.add 0 (map f (seq k (S m))) = sum_nm k m f).
{ intros f k m; revert k; induction m as [|m IH]; intros k.
  - simpl; lia.
  - change (f k + fold_right Nat.add 0 (map f (seq (S k) (S m))) =
            f k + sum_nm (S k) m f).
    rewrite IH; reflexivity. }
unfold central_valuation_terms; rewrite Hfold.
assert (Hpn : 0 < p) by (pose proof (lt_prime p Hp); lia).
assert (Hbound : n < power p (2 + r)) by lia.
assert (Hb : 0 < binomial (2 * n) n).
{ replace (2 * n) with (n + n) by lia. apply binomial_lt; exact Hn. }
assert (Hfact := binomial_fact n n).
replace (n + n) with (2 * n) in Hfact by lia.
apply (f_equal (fun z => power_div z p)) in Hfact.
rewrite power_div_mult_prime in Hfact by auto with arith.
rewrite power_div_mult_prime in Hfact by auto with arith.
rewrite (power_div_fact_prime_div p (2 * n) r) in Hfact by (auto; lia).
rewrite (power_div_fact_prime_div p n r) in Hfact by auto.
rewrite <- sum_nm_minus.
- rewrite <- sum_nm_times. lia.
- intros x _ _. apply div_mult_le. apply power_lt_O; exact Hpn.
Qed.
