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

(** * state

Pierre Letouzey & Laurent Thery

Definition of states as the list of equations, i.e., pairs of rZ
*)

From Coq Require Import List.
From Stalmarck Require Export triplet.

Definition State := list (rZ * rZ).

Inductive eqStateRz : State -> rZ -> rZ -> Prop :=
  | eqStateRzRef : forall (a : rZ) (S : State), eqStateRz S a a
  | eqStateRzIn :
      forall (a b : rZ) (S : State), In (a, b) S -> eqStateRz S a b
  | eqStateRzInv :
      forall (a b : rZ) (S : State),
      eqStateRz S a b -> eqStateRz S (rZComp a) (rZComp b)
  | eqStateRzSym :
      forall (a b : rZ) (S : State), eqStateRz S a b -> eqStateRz S b a
  | eqStateRzTrans :
      forall (a b c : rZ) (S : State),
      eqStateRz S a b -> eqStateRz S b c -> eqStateRz S a c
  | eqStateRzContr :
      forall (a b c : rZ) (S : State),
      eqStateRz S a (rZComp a) -> eqStateRz S b c.

#[export] Hint Resolve eqStateRzRef eqStateRzIn eqStateRzInv : stalmarck.

(** equality is compatible with the complement *)
Theorem eqStateInvInv :
 forall (S : State) (p q : rZ),
 eqStateRz S (rZComp p) (rZComp q) -> eqStateRz S p q.
Proof.
intros S p0 q0 H'; rewrite <- (rZCompInv p0); rewrite <- (rZCompInv q0); auto with stalmarck.
Qed.

(** An alternative of eqStateRzContr *)
Lemma eqStateContr :
 forall (S : State) (p q r s : rZ),
 eqStateRz S p q -> eqStateRz S p (rZComp q) -> eqStateRz S r s.
Proof.
intros S p q r s H' H'0.
apply eqStateRzContr with (a := q); auto with stalmarck.
apply eqStateRzTrans with (b := p); auto with stalmarck.
apply eqStateRzSym; auto with stalmarck.
Qed.

(** Push complement to the right *)
Lemma eqStateContrSimpl1 :
 forall (S : State) (p q : rZ),
 eqStateRz S p (rZComp q) -> eqStateRz S (rZComp p) q.
Proof.
intros S p q H'.
apply eqStateInvInv; rewrite rZCompInv; auto with stalmarck.
Qed.

#[export] Hint Resolve eqStateContrSimpl1 : stalmarck.
#[export] Hint Immediate eqStateRzSym eqStateInvInv : stalmarck.

(** Adding an equation to a state *)
Definition addEq (p : rZ * rZ) (S : State) : State := p :: S.

#[export] Hint Unfold addEq : stalmarck.

(** The added equation is valid *)
Lemma eqStateaddEq1 :
 forall (S : State) (p q : rZ), eqStateRz (addEq (p, q) S) p q.
Proof.
intros S p q.
apply eqStateRzIn; simpl in |- *; auto with stalmarck.
Qed.

(** All the previous equations are valid *)
Lemma eqStateaddEq2 :
 forall (S : State) (a b p q : rZ),
 eqStateRz S p q -> eqStateRz (addEq (a, b) S) p q.
Proof.
intros S a b p q H'; generalize a b; Elimc H'; clear a b p q S; auto with stalmarck.
intros a b S H' a0 b0; apply eqStateRzIn; simpl in |- *; auto with stalmarck.
intros a b c S H' H'0 H'1 H'2 a0 b0.
apply eqStateRzTrans with (b := b); auto with stalmarck.
intros a b c S H' H'0 a0 b0.
apply eqStateRzContr with (a := a); auto with stalmarck.
Qed.

#[export] Hint Resolve eqStateaddEq1 eqStateaddEq2 : stalmarck.

(** We define the fact of being included *)
Definition inclState (S1 S2 : State) : Prop :=
  forall i j : rZ, eqStateRz S1 i j -> eqStateRz S2 i j.

Theorem inclStateRef : forall S : State, inclState S S.
Proof.
red in |- *; auto with stalmarck.
Qed.

#[export] Hint Resolve inclStateRef : stalmarck.

(** Simpler version *)
Theorem inclStateIn :
 forall S1 S2 : State,
 (forall a b : rZ, In (a, b) S1 -> eqStateRz S2 a b) -> inclState S1 S2.
Proof.
intros S1 S2 H'; red in |- *.
intros i j H'0; generalize H'; elim H'0; auto with stalmarck.
intros a b L0 H'1 H'2 H'3; apply eqStateRzSym; auto with stalmarck.
intros a b c0 L0 H'1 H'2 H'3 H'4 H'5; apply eqStateRzTrans with (b := b);
 auto with stalmarck.
intros a b c0 L0 H'1 H'2 H'3; apply eqStateRzContr with (a := a); auto with stalmarck.
Qed.

(** We define the fact of being equal *)
Definition eqState (S1 S2 : State) : Prop :=
  inclState S1 S2 /\ inclState S2 S1.

Theorem eqStateRef : forall S : State, eqState S S.
Proof.
intros; red in |- *; split; auto with stalmarck.
Qed.

#[export] Hint Resolve eqStateRef : stalmarck.

Theorem eqStateSym : forall S1 S2 : State, eqState S1 S2 -> eqState S2 S1.
Proof.
intros S1 S2 H'; elim H'; red in |- *; auto with stalmarck.
Qed.

#[export] Hint Immediate eqStateSym : stalmarck.

Theorem eqStateInv :
 forall (S1 S2 : State) (a b : rZ),
 eqState S1 S2 -> (eqStateRz S1 a b <-> eqStateRz S2 a b).
Proof.
intros S1 S2 a b H'; inversion H'; red in |- *; auto with stalmarck.
Qed.

Theorem addEqInclState :
 forall (S : State) (a b : rZ), inclState S (addEq (a, b) S).
Proof.
intros S a b; red in |- *; auto with stalmarck.
Qed.

#[export] Hint Resolve addEqInclState : stalmarck.

Theorem inclStateTrans :
 forall S1 S2 S3 : State,
 inclState S1 S2 -> inclState S2 S3 -> inclState S1 S3.
Proof.
intros S1 S2 S3 H' H'0; red in |- *; auto with stalmarck.
Qed.

Theorem eqStateIncl :
 forall (S1 S2 : State) (p q : rZ),
 inclState S1 S2 -> eqStateRz S1 p q -> eqStateRz S2 p q.
Proof.
intros S1 S2 p q H' H'0; auto with stalmarck.
Qed.

Theorem eqStateEq :
 forall (S1 S2 : State) (p q : rZ),
 eqState S1 S2 -> eqStateRz S1 p q -> eqStateRz S2 p q.
Proof.
intros S1 S2 p q H' H'0.
apply eqStateIncl with (S1 := S1); auto with stalmarck.
inversion H'; auto with stalmarck.
Qed.

Theorem addEqInclState2 :
 forall (S : State) (a b c d : rZ),
 inclState S (addEq (a, b) (addEq (c, d) S)).
Proof.
intros S a b c d.
apply inclStateTrans with (S2 := addEq (c, d) S); auto with stalmarck.
Qed.

#[export] Hint Resolve addEqInclState2 : stalmarck.

Theorem inclStateAddEqInv :
 forall (p q : rZ) (S1 S2 : State),
 inclState S1 S2 -> eqStateRz S2 p q -> inclState (addEq (p, q) S1) S2.
Proof.
intros p0 q0 S1 S2 H' H'0; red in |- *; auto with stalmarck.
intros i j H'1; generalize H'0 H'; auto with stalmarck.
cut (exists S3 : State, S3 = addEq (p0, q0) S1); auto with stalmarck.
intros H'2; Elimc H'2; intros S3 E; rewrite <- E in H'1; auto with stalmarck.
generalize E; elim H'1; auto with stalmarck.
intros a b L H'2 H'3; rewrite H'3 in H'2; simpl in H'2; case H'2; auto with stalmarck.
intros H'4; inversion H'4; auto with stalmarck.
intros a b S H'2 H'3 H'4 H'5 H'6; auto with stalmarck.
apply eqStateRzSym; auto with stalmarck.
intros a b c S H'2 H'3 H'4 H'5 H'6 H'7 H'8.
apply eqStateRzTrans with (b := b); auto with stalmarck.
intros a b c S H'2 H'3 H'4 H'5 H'6.
apply eqStateRzContr with (a := a); auto with stalmarck.
exists (addEq (p0, q0) S1); auto with stalmarck.
Qed.

#[export] Hint Resolve inclStateAddEqInv : stalmarck.

Theorem inclStateAddEq :
 forall (S1 S2 : State) (a b : rZ),
 inclState S1 S2 -> inclState (addEq (a, b) S1) (addEq (a, b) S2).
Proof.
intros S1 S2 a b H'.
apply inclStateAddEqInv; simpl in |- *.
apply inclStateTrans with (S2 := S2); auto with stalmarck.
apply eqStateRzIn; auto with stalmarck.
simpl in |- *.
auto with stalmarck.
Qed.

#[export] Hint Resolve inclStateAddEq : stalmarck.

Theorem eqStateAddEq :
 forall (S1 S2 : State) (a b : rZ),
 eqState S1 S2 -> eqState (addEq (a, b) S1) (addEq (a, b) S2).
Proof.
intros S1 S2 a b H'; inversion H'; red in |- *; auto with stalmarck.
Qed.

#[export] Hint Resolve eqStateAddEq : stalmarck.

Theorem inclStateEqStateComp :
 forall S1 S2 S3 S4 : State,
 eqState S1 S2 -> eqState S3 S4 -> inclState S1 S3 -> inclState S2 S4.
Proof.
intros S1 S2 S3 S4 H' H'0 H'1; inversion H'; inversion H'0.
apply inclStateTrans with (S2 := S3); auto with stalmarck.
apply inclStateTrans with (S2 := S1); auto with stalmarck.
Qed.

Theorem eqStateTrans :
 forall S1 S2 S3 : State, eqState S1 S2 -> eqState S2 S3 -> eqState S1 S3.
Proof.
intros S1 S2 S3 H' H'0; inversion H'; inversion H'0.
red in |- *; split; apply inclStateTrans with (S2 := S2); auto with stalmarck.
Qed.

Theorem addEqComp :
 forall (a b a' b' : rZ) (S : State),
 eqStateRz S a a' ->
 eqStateRz S b b' -> eqState (addEq (a, b) S) (addEq (a', b') S).
Proof.
intros a b a' b' S H' H'0.
red in |- *; split; apply inclStateIn; simpl in |- *;
 (intros a0 b0 H'1; Elimc H'1; intros H'1; [ inversion H'1 | idtac ]); 
 auto with stalmarck; rewrite <- H1; rewrite <- H0.
apply eqStateRzTrans with (b := a'); auto with stalmarck.
apply eqStateRzTrans with (b := b'); auto with stalmarck.
apply eqStateRzTrans with (b := a); auto with stalmarck.
apply eqStateRzTrans with (b := b); auto with stalmarck.
Qed.

#[export] Hint Resolve addEqComp : stalmarck.

(** A valuation function realizes a state if all its basic equations are true *)
Definition realizeState (f : rNat -> bool) (S : State) : Prop :=
  forall i j : rZ, In (i, j) S -> rZEval f i = rZEval f j.

Fixpoint checkState (fuel : nat) (f : rNat -> bool) (S : State) : bool :=
  match S with
  | nil => true
  | (i, j) :: rest =>
      match fuel with
      | O => false
      | Datatypes.S remaining =>
          andb (Bool.eqb (rZEval f i) (rZEval f j))
               (checkState remaining f rest)
      end
  end.

Theorem realizeStateNil : forall (f : rNat -> bool) (fuel : nat),
  realizeState f nil /\ checkState fuel f nil = true.
Proof.
  intros f fuel; split.
  - unfold realizeState; intros i j H; inversion H.
  - destruct fuel; reflexivity.
Qed.
