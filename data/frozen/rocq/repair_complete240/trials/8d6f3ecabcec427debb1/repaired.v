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
    Proof of Bertrand's conjecture: Gcd.v
                                         Laurent.Thery@inria.fr (2002)
  *********************************************************************)

From Coq Require Import Arith ArithRing Peano_dec Wf_nat Lia.
From Bertrand Require Export Prime Power.

(*********************************************************************
  * Gcd as a predicate *)

(** (is_gcd a b c) means c is the gcd of a and b *) 
Definition is_gcd (a b c : nat) : Prop :=
  divides c a /\
  divides c b /\ (forall d : nat, divides d a -> divides d b -> divides d c).
#[export] Hint Resolve div_ref all_divides_O : core.

Lemma is_gcd_unic :
 forall a b c d : nat, is_gcd a b c -> is_gcd a b d -> c = d.
Proof.
intros a b c d (H1, (H2, H3)) (H5, (H6, H7)).
apply divides_antisym; auto.
Qed.
 
Lemma is_gcd_ref : forall x : nat, is_gcd x x x.
Proof.
intros x; repeat split; auto with arith.
Qed.

Lemma is_gcd_sym : forall a b c : nat, is_gcd a b c -> is_gcd b a c.
Proof.
intros a b c (H1, (H2, H3)); split; auto.
Qed.

Lemma is_gcd_O' : forall a r : nat, is_gcd a 0 r -> a = r.
Proof.
intros a r (H1, (H2, H3)); apply divides_antisym; auto.
Qed.

Lemma is_gcd_Ol : forall a : nat, is_gcd a 0 a.
Proof.
intros a; split; auto.
Qed.

Lemma is_gcd_Or : forall a : nat, is_gcd 0 a a.
Proof.
intros a; split; auto.
Qed.

Lemma prime_gcd : forall p n : nat, prime p -> ~ divides p n -> is_gcd n p 1.
Proof.
intros p n H' H'0; split; auto; split; auto.
intros d H'1 H'2.
case H'; intros H'3 H'4.
case (eq_nat_dec d 1); intros H'5; auto.
rewrite H'5; auto.
case (eq_nat_dec p d); intros H'6; auto.
case H'0; try rewrite H'6; auto.
case H'6; auto.
Qed.

Lemma gcd_rec :
 forall P : nat -> nat -> Set,
 (forall x : nat, P 0 x) ->
 (forall x : nat, P x 0) ->
 (forall a b : nat, P a b -> P a (b + a)) ->
 (forall a b : nat, P a b -> P (a + b) b) -> forall a b : nat, P a b.
Proof.
intros P H H0 H1 H2 a; pattern a in |- *; apply lt_wf_rec.
intros a' H' b; pattern b in |- *; apply lt_wf_rec.
intros b' H'0.
case (zerop a'); intros lta'; [ rewrite lta'; auto | idtac ].
case (zerop b'); intros ltb'; [ rewrite ltb'; auto | idtac ].
case (lt_eq_lt_dec a' b'); intros Ca'b';
 [ case Ca'b'; clear Ca'b'; intros Ca'b' | idtac ].
replace b' with (b' - a' + a'); auto with arith; rewrite Nat.add_comm;
 auto with arith.
replace b' with (0 + b'); [ rewrite Ca'b' | idtac ]; auto with arith.
replace a' with (a' - b' + b'); auto with arith; rewrite Nat.add_comm;
 auto with arith.
Qed.

Lemma gcd_ind :
 forall P : nat -> nat -> Prop,
 (forall x : nat, P 0 x) ->
 (forall x : nat, P x 0) ->
 (forall a b : nat, P a b -> P a (b + a)) ->
 (forall a b : nat, P a b -> P (a + b) b) -> forall a b : nat, P a b.
Proof.
intros P H H0 H1 H2 a; pattern a in |- *; apply lt_wf_ind.
intros a' H' b; pattern b in |- *; apply lt_wf_ind.
intros b' H'0.
case (zerop a'); intros lta'; [ rewrite lta'; auto | idtac ].
case (zerop b'); intros ltb'; [ rewrite ltb'; auto | idtac ].
case (lt_eq_lt_dec a' b'); intros Ca'b';
 [ case Ca'b'; clear Ca'b'; intros Ca'b' | idtac ].
replace b' with (b' - a' + a'); auto with arith; rewrite Nat.add_comm;
 auto with arith.
replace b' with (0 + b'); [ rewrite Ca'b' | idtac ]; auto with arith.
replace a' with (a' - b' + b'); auto with arith; rewrite Nat.add_comm;
 auto with arith.
Qed.

Inductive gcd_spec : nat -> nat -> nat -> Prop :=
  | gcd_spec_ex0 : forall a : nat, gcd_spec a 0 a
  | gcd_spec_ex1 : forall b : nat, gcd_spec 0 b b
  | gcd_spec_ex2 :
      forall a b c : nat, a < b -> gcd_spec a (b - a) c -> gcd_spec a b c
  | gcd_spec_ex3 :
      forall a b c : nat, b <= a -> gcd_spec (a - b) b c -> gcd_spec a b c.
#[export] Hint Resolve gcd_spec_ex0 gcd_spec_ex1 : core.

Theorem gcd_inv_Or_aux : forall a b c : nat, gcd_spec a b c -> b = 0 -> a = c.
Proof.
intros a b c H'; elim H'; auto.
intros a0 b0 c0 H'0 H'1 H'2 H'3.
apply H'2; auto.
rewrite H'3; auto.
intros a0 b0 c0 H'0 H'1 H'2 H'3.
replace a0 with (a0 - b0); auto.
rewrite H'3; auto with arith.
Qed.

Theorem gcd_inv_Or : forall a b : nat, gcd_spec a 0 b -> a = b.
Proof.
intros a b H'.
apply gcd_inv_Or_aux with (b := 0); auto.
Qed.

Theorem gcd_inv_Ol_aux : forall a b c : nat, gcd_spec a b c -> a = 0 -> b = c.
Proof.
intros a b c H'; elim H'; auto.
intros a0 b0 c0 H'0 H'1 H'2 H'3.
replace b0 with (b0 - a0); auto.
rewrite H'3; auto with arith.
intros a0 b0 c0 H'0 H'1 H'2 H'3.
apply H'2; auto.
rewrite H'3; auto.
Qed.

Theorem gcd_inv_Ol : forall a b : nat, gcd_spec 0 a b -> a = b.
Proof.
intros a b H'.
apply gcd_inv_Ol_aux with (a := 0); auto.
Qed.

Definition gcd' :=
  gcd_rec (fun _ _ : nat => nat) (fun x : nat => x) 
    (fun x : nat => x) (fun x y r : nat => r) (fun x y r : nat => r).

Lemma gcd_ex : forall a b : nat, {r : nat | gcd_spec a b r}.
Proof.
intros a b; pattern b, a in |- *; apply gcd_rec; clear a b.
intros a; exists a; auto.
intros b; exists b; auto.
intros a b Rr; case Rr; intros r Hr; exists r.
apply gcd_spec_ex3; auto with arith.
rewrite Nat.add_sub; auto; rewrite Nat.sub_diag; auto.
intros a b Rr; case Rr; intros r Hr; exists r.
case (zerop a); intros lta.
rewrite lta; simpl in |- *.
rewrite <- (gcd_inv_Or b r); auto.
apply gcd_spec_ex3; auto with arith.
rewrite Nat.sub_diag; auto.
rewrite <- lta; auto.
apply gcd_spec_ex2; auto with arith.
pattern b at 1 in |- *; replace b with (0 + b); auto with arith.
rewrite Nat.add_sub; auto; rewrite Nat.sub_diag; auto.
Qed.

(** gcd as a function *)
Definition gcd (a b : nat) := proj1_sig (gcd_ex a b).

Lemma gcd_correct : forall a b : nat,
  gcd_spec a b (gcd a b) /\ is_gcd a b (gcd a b).
Proof.
intros a b.
assert (Hspec : gcd_spec a b (gcd a b)).
{ unfold gcd; apply proj2_sig. }
split; [exact Hspec |].
induction Hspec as [a | b | a b c Hab Hspec IH | a b c Hba Hspec IH].
- apply is_gcd_Ol.
- apply is_gcd_Or.
- destruct IH as [Hca [Hcd Hgreat]].
  split; [exact Hca |].
  split.
  + replace b with (a + (b - a)) by lia.
    apply divides_plus1; assumption.
  + intros d Hda Hdb.
    apply Hgreat; [exact Hda |].
    apply divides_plus2 with (b := a); [exact Hda |].
    replace (a + (b - a)) with b by lia; exact Hdb.
- destruct IH as [Hcd [Hcb Hgreat]].
  split.
  + replace a with (b + (a - b)) by lia.
    apply divides_plus1; assumption.
  + split; [exact Hcb |].
    intros d Hda Hdb.
    apply Hgreat; [| exact Hdb].
    apply divides_plus2 with (b := b); [exact Hdb |].
    replace (b + (a - b)) with a by lia; exact Hda.
Qed.
