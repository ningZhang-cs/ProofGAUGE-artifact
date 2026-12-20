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

(** Return a prime in the interval, if one exists. *)
Fixpoint prime_between (n m : nat) {struct m} : option nat :=
  if primeb n then Some n else
  match m with O => None | S m1 => prime_between (S n) m1 end.

Theorem prime_between_correct :
 forall n m : nat,
 match prime_between n m with
 | Some p => prime p /\ n <= p /\ p <= n + m
 | None => forall p : nat, n <= p -> p <= n + m -> ~ prime p
 end.
Proof.
  intros n m; revert n; induction m as [|m IH]; intros n.
  - simpl prime_between. destruct (primeb n) eqn:Hn.
    + split.
      * pose proof (primeb_correct n) as H. rewrite Hn in H. exact H.
      * lia.
    + intros p Hlo Hhi Hp.
      assert (p = n) by lia. subst p.
      pose proof (primeb_correct n) as H. rewrite Hn in H. contradiction.
  - simpl prime_between. destruct (primeb n) eqn:Hn.
    + split.
      * pose proof (primeb_correct n) as H. rewrite Hn in H. exact H.
      * lia.
    + specialize (IH (S n)). destruct (prime_between (S n) m) as [p|] eqn:E.
      * destruct IH as [Hp [Hlo Hhi]]. split; [exact Hp|]. split; lia.
      * intros p Hlo Hhi Hp.
        destruct (Nat.eq_dec p n) as [->|Hne].
        -- pose proof (primeb_correct n) as H. rewrite Hn in H. contradiction.
        -- apply (IH p); try lia; exact Hp.
Qed.
