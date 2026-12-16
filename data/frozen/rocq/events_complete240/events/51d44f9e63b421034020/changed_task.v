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
    Proof of Bertrand's conjecture: Check128.v
                                         Laurent.Thery@inria.fr (2002)
  *********************************************************************)

From Coq Require Import Arith Lia.
From Bertrand Require Export Prime Misc.

(** Check if there is a prime between n and n+m *)

Fixpoint prime_between (n m : nat) {struct m} : bool :=
  if primeb n
  then true
  else match m with
       | O => false
       | S m1 => prime_between (S n) m1
       end.

Theorem prime_between_correct :
 forall n m : nat,
 if prime_between n m
 then exists p : nat, prime p /\ n <= p /\ p <= n + m /\
       (forall q, n <= q -> q < p -> ~ prime q)
 else forall p : nat, n <= p -> p <= n + m -> ~ prime p.
Proof.
Admitted.
