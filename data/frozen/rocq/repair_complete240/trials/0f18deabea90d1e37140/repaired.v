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
    Proof of Bertrand's conjecture: Factorial.v
                                         Laurent.Thery@inria.fr (2002)
  *********************************************************************)

From Coq Require Import Arith ZArith Lia.

Fixpoint factorial (n : nat) : nat :=
  match n with
  | O => 1
  | S n' => n * factorial n'
  end.

(* Signed indices denote the factorial of their magnitude. *)
Definition factorial_signed (z : Z) : nat :=
  factorial (Z.to_nat (Z.abs z)).

Theorem lt_factorial_O : forall z : Z, (0 < factorial_signed z)%nat.
Proof.
  intro z.
  unfold factorial_signed.
  generalize (Z.to_nat (Z.abs z)).
  intro n.
  induction n as [|n IH].
  - simpl; auto with arith.
  - change (0 < S n * factorial n).
    apply Nat.mul_pos_pos; auto with arith.
Qed.
