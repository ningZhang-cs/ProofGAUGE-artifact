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
Require Import Lia.

(** Exact expression for the maximal exponent of binomial 2n n.  *)

Theorem power_div_binomial :
 forall n p r : nat,
 prime p -> 2 * n < power p (2 + r) ->
 power_div (binomial (2 * n) n) p =
 sum_nm 1 r (fun x => div (2 * n) (power p x) - 2 * div n (power p x)).
Proof.
intros n p r Hp Hr.
destruct n as [|n].
- assert (Hp2 : 1 < p) by (apply lt_prime; exact Hp).
  assert (Hz : forall x, div 0 (power p x) = 0).
  { intro x. apply lt_div_O. apply power_lt_O. auto with arith. }
  simpl binomial. simpl (2 * 0).
  rewrite sum_nm_ext with (g := fun _ => 0).
  + rewrite sum_nm_c, Nat.mul_0_r. destruct p as [|[|p]]; try lia; reflexivity.
  + intros x Hx. rewrite Hz. reflexivity.
-
  set (m := S n) in *.
  assert (Hn : 0 < m) by (unfold m; auto with arith).
assert (Hnr : m < power p (2 + r)) by (eapply Nat.le_lt_trans; [replace (2 * m) with (m + m) by ring; apply Nat.le_add_r | exact Hr]).
assert (Hbin : 0 < binomial (2 * m) m).
{ replace (2 * m) with (m + m) by ring. apply binomial_lt; exact Hn. }
assert (Hfact : binomial (2 * m) m * (factorial m * factorial m) = factorial (2 * m)).
{ replace (2 * m) with (m + m) by ring. apply binomial_fact. }
assert (Hsum :
  sum_nm 1 r (fun x => div (2 * m) (power p x) - 2 * div m (power p x)) +
  2 * sum_nm 1 r (fun x => div m (power p x)) =
  sum_nm 1 r (fun x => div (2 * m) (power p x))).
{ rewrite sum_nm_times, sum_nm_add.
  apply sum_nm_ext. intros x Hx.
  assert (Hpow : 0 < power p (1 + x)) by
    (apply power_lt_O; apply Nat.lt_trans with 1; [auto with arith | apply lt_prime; exact Hp]).
  apply Nat.sub_add. apply div_mult_le. exact Hpow. }
apply (Nat.add_cancel_r _ _ (2 * sum_nm 1 r (fun x => div m (power p x)))).
rewrite Hsum.
rewrite <- (power_div_fact_prime_div p (2 * m) r) by auto with arith.
rewrite <- (power_div_fact_prime_div p m r) by auto.
replace (2 * power_div (factorial m) p) with
  (power_div (factorial m) p + power_div (factorial m) p) by ring.
rewrite <- (power_div_mult_prime p (factorial m) (factorial m)) by auto with arith.
rewrite <- (power_div_mult_prime p (binomial (2 * m) m) (factorial m * factorial m)) by auto with arith.
now rewrite Hfact.
Qed.
