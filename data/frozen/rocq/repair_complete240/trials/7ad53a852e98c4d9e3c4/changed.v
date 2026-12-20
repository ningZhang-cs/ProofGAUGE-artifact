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

(** Search an inclusive interval given by its endpoints. *)
Fixpoint prime_between_length (n m : nat) {struct m} : bool :=
  if primeb n then true else
  match m with O => false | S m1 => prime_between_length (S n) m1 end.

Definition prime_between (n upper : nat) : bool :=
  if n <=? upper then prime_between_length n (upper - n) else false.

Theorem prime_between_correct :
 forall n upper : nat,
 if prime_between n upper
 then exists p : nat, prime p /\ n <= p /\ p <= upper
 else forall p : nat, n <= p -> p <= upper -> ~ prime p.
Proof.
  intros n m; revert n; induction m as [|m IH]; intros n.
  - simpl. destruct (primeb n) eqn:Hn.
    + exists n. split.
      * pose proof (primeb_correct n) as H. rewrite Hn in H. exact H.
      * split; [apply Nat.le_refl | rewrite Nat.add_0_r; apply Nat.le_refl].
    + intros p Hnp Hpn Hp.
      pose proof (primeb_correct n) as H. rewrite Hn in H.
      rewrite Nat.add_0_r in Hpn.
      assert (p = n) by (apply Nat.le_antisymm; assumption). subst p. contradiction.
  - simpl. destruct (primeb n) eqn:Hn.
    + exists n. split.
      * pose proof (primeb_correct n) as H. rewrite Hn in H. exact H.
      * split; [apply Nat.le_refl | apply Nat.le_add_r].
    + specialize (IH (S n)).
      destruct (prime_between (S n) m) eqn:Hb.
      * destruct IH as [p [Hp [Hlo Hhi]]].
        exists p. split; [exact Hp|]. split.
        -- eapply Nat.le_trans; [apply Nat.le_succ_diag_r | exact Hlo].
        -- rewrite Nat.add_succ_r. exact Hhi.
      * intros p Hlo Hhi Hp.
        destruct (Nat.eq_dec p n) as [->|Hne].
        -- pose proof (primeb_correct n) as H. rewrite Hn in H. contradiction.
        -- apply (IH p).
           ++ apply Nat.le_succ_l, Nat.le_neq. split; [exact Hlo | congruence].
           ++ rewrite Nat.add_succ_r in Hhi. exact Hhi.
           ++ exact Hp.
Qed.
