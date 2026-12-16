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
Admitted.
