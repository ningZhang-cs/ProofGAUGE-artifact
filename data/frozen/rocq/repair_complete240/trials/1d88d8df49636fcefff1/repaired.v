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
assert (Hnr : n < power p (2 + r)) by (eapply Nat.le_lt_trans; [replace (2 * n) with (n + n) by ring; apply Nat.le_add_r | exact Hr]).
assert (Hbin : 0 < binomial (2 * n) n).
{ replace (2 * n) with (n + n) by ring. apply binomial_lt; exact Hn. }
assert (Hfact : binomial (2 * n) n * (factorial n * factorial n) = factorial (2 * n)).
{ replace (2 * n) with (n + n) by ring. apply binomial_fact. }
assert (Hfold : forall m k (f : nat -> nat),
  fold_right Nat.add 0 (map f (seq k (S m))) = sum_nm k m f).
{ induction m as [|m IH]; intros k f.
  - simpl. now rewrite Nat.add_0_r.
  - change (f k + fold_right Nat.add 0 (map f (seq (S k) (S m))) =
            f k + sum_nm (S k) m f).
    now rewrite IH. }
unfold central_valuation_terms.
rewrite Hfold.
assert (Hsum :
  sum_nm 1 r (fun x => div (2 * n) (power p x) - 2 * div n (power p x)) +
  2 * sum_nm 1 r (fun x => div n (power p x)) =
  sum_nm 1 r (fun x => div (2 * n) (power p x))).
{ rewrite sum_nm_times, sum_nm_add.
  apply sum_nm_ext. intros x Hx.
  assert (Hpow : 0 < power p (1 + x)) by
    (apply power_lt_O; apply Nat.lt_trans with 1; [auto with arith | apply lt_prime; exact Hp]).
  apply Nat.sub_add. apply div_mult_le. exact Hpow. }
apply (Nat.add_cancel_r _ _ (2 * sum_nm 1 r (fun x => div n (power p x)))).
rewrite Hsum.
rewrite <- (power_div_fact_prime_div p (2 * n) r) by auto with arith.
rewrite <- (power_div_fact_prime_div p n r) by auto.
replace (2 * power_div (factorial n) p) with
  (power_div (factorial n) p + power_div (factorial n) p) by ring.
rewrite <- (power_div_mult_prime p (factorial n) (factorial n)) by auto with arith.
rewrite <- (power_div_mult_prime p (binomial (2 * n) n) (factorial n * factorial n)) by auto with arith.
now rewrite Hfact.
Qed.
