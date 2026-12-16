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

From Coq Require Import Arith Lia.

Fixpoint factorial_acc (n acc : nat) : nat :=
  match n with
  | O => acc
  | S n' => factorial_acc n' (n * acc)
  end.

Definition factorial (n : nat) : nat := factorial_acc n 1.

Theorem lt_factorial_O : forall n : nat, 0 < factorial n.
Proof.
  assert (H : forall n acc, 0 < acc -> 0 < factorial_acc n acc).
  { induction n as [| n IH]; intros acc Hacc.
    - simpl. exact Hacc.
    - change (0 < factorial_acc n (S n * acc)).
      apply IH. apply Nat.mul_pos_pos; lia.
  }
  intro n. unfold factorial. apply H. lia.
Qed.
