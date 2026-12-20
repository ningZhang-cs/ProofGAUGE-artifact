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
    Proof of Bertrand's conjecture: Partition.v
                                         Laurent.Thery@inria.fr (2002)
  *********************************************************************)

From Coq Require Import Wf_nat Arith ArithRing List.
From Bertrand Require Import Bertrand.
Require Import Lia.

(*** All these theorems are in coq 8.16 *)
Lemma even_double n : Nat.Even n -> n = Nat.double (Nat.div2 n).
Proof.
intros [x ->]; rewrite Nat.div2_double; unfold Nat.double; ring.
Qed.

Lemma even_mul_l n m : Nat.Even n -> Nat.Even (n * m).
Proof.
intros [x ->]; exists (x * m); ring.
Qed.

Lemma odd_add_even_inv_r  n m : Nat.Odd (n + m) -> Nat.Odd n -> Nat.Even m.
Proof.
intros [x Hmn] [y Hn]; exists (x - y).
rewrite Nat.mul_sub_distr_l, <- Nat.sub_succ.
rewrite <- Nat.add_1_r, <- Hmn, <- Nat.add_1_r, <- Hn.
rewrite Nat.add_comm, Nat.add_sub; auto.
Qed.

Lemma odd_add_odd_inv_r n m :  Nat.Odd (n + m) -> Nat.Even n -> Nat.Odd m.
Proof.
destruct m as [|m].
rewrite Nat.add_0_r; intros; case (Nat.Even_Odd_False n); auto.
intros [x Hmn] [y Hn]; exists (x - y).
rewrite Nat.mul_sub_distr_l, <- Nat.sub_succ.
rewrite <- (Nat.add_1_r (2 * x)), <- Hmn, <- Hn.
rewrite <- (Nat.add_succ_comm n), (Nat.add_comm (S n)).
rewrite Nat.add_sub, Nat.add_1_r; auto.
Qed.

(***  *)

Theorem prime_2 : forall p : nat, prime p ->
  (p = 2 /\ Nat.Even p) \/ (2 < p /\ Nat.Odd p).
Proof.
intros p Hprime.
pose proof (lt_prime p Hprime) as Hbound.
destruct Hprime as [_ Hp].
destruct (Nat.Even_or_Odd p) as [Heven | Hodd].
- left; split; [|exact Heven].
  apply Hp.
  + destruct Heven as [k Hk]; exists k; rewrite Hk; ring.
  + discriminate.
- right; split; [|exact Hodd].
  assert (p <> 2) as Hne.
  { intro Heq; subst p.
    apply (Nat.Even_Odd_False 2); [exists 1; reflexivity | exact Hodd]. }
  lia.
Qed.
