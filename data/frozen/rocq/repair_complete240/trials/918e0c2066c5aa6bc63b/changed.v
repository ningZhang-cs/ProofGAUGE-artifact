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

From Coq Require Import Wf_nat Arith ArithRing List Lia.
From Bertrand Require Import Bertrand.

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

Theorem prime_2 : forall p : nat, prime p -> p = 2 \/ Nat.Odd p.
Proof.
intros p H.
case (Nat.Even_or_Odd p); auto; intros H1; left.
case H; intros H2 H3; apply H3; auto with arith.
exists (Nat.div2 p); auto with arith.
apply trans_equal with (Nat.double (Nat.div2 p)); auto with arith.
rewrite <- even_double; auto.
unfold Nat.double in |- *; ring.
Qed.

Theorem lt_mult_inv : forall a b c : nat, a * b < a * c -> b < c.
Proof.
intros a; case a.
intros b c H1; inversion H1.
intros a1 b c H; case (Nat.le_gt_cases c b); auto; intros H1.
absurd (S a1 * c <= S a1 * b); auto with arith.
Qed.

Fixpoint bertrand_fun_aux (n m : nat) {struct m} : nat :=
  match primeb n with
  | true => n
  | false => match m with
             | O => 0
             | S m1 => bertrand_fun_aux (S n) m1
             end
  end.

Theorem bertrand_fun_aux_correct :
 forall n m : nat,
 match bertrand_fun_aux n m with
 | O => forall p : nat, n <= p /\ p <= n + m -> ~ prime p
 | S p => n <= S p /\ S p <= n + m /\ prime (S p) /\
          (forall q, n <= q -> q < S p -> ~ prime q)
 end.
Proof.
intros n m; revert n; induction m as [|m IH]; intros n.
- cbn [bertrand_fun_aux].
  destruct (primeb n) eqn:Hb.
  + pose proof (primeb_correct n) as Hp; rewrite Hb in Hp.
    destruct n as [|n].
    * discriminate Hb.
    * split; [auto with arith | split; [auto with arith | exact Hp]].
  + intros p [Hnp Hpn].
    rewrite Nat.add_0_r in Hpn.
    assert (p = n) by (apply Nat.le_antisymm; auto with arith).
    subst p. pose proof (primeb_correct n) as Hp; rewrite Hb in Hp; exact Hp.
- cbn [bertrand_fun_aux].
  destruct (primeb n) eqn:Hb.
  + pose proof (primeb_correct n) as Hp; rewrite Hb in Hp.
    destruct n as [|n].
    * discriminate Hb.
    * split; [auto with arith | split; [auto with arith | exact Hp]].
  + pose proof (primeb_correct n) as Hn; rewrite Hb in Hn.
    specialize (IH (S n)).
    destruct (bertrand_fun_aux (S n) m) as [|p] eqn:Hr.
    * intros p [Hnp Hpn].
      destruct (Nat.eq_dec p n) as [->|Hne]; auto.
      apply IH. split.
      -- apply Nat.le_succ_l, Nat.le_neq. split; auto.
      -- simpl. rewrite <- Nat.add_succ_r. exact Hpn.
    * destruct IH as [Hlo [Hhi Hp]].
      split; [auto with arith | split; [| exact Hp]].
      rewrite Nat.add_succ_r. exact Hhi.
Qed.
