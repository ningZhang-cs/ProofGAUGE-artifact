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

(** * stateDec

Pierre Letouzey & Laurent Thery

Given a state, equality is decidable
*)

From Coq Require Import List.
From Stalmarck Require Export state.

(** To show that the equality is decidable we need a more `constructive' predicate
    than eqStateRz to define equality. We introduce eqConstrState and prove that
    it  has the same meaning than eqStateRz *)
Inductive eqConstrState : State -> rZ -> rZ -> Prop :=
  | eqConstrStateNil : forall a : rZ, eqConstrState nil a a
  | eqConstrStateTail :
      forall (a b : rZ) (p : rZ * rZ) (S : State),
      eqConstrState S a b -> eqConstrState (p :: S) a b
  | eqConstrStateComp1 :
      forall (a b c d : rZ) (S : State),
      eqConstrState S a b ->
      eqConstrState S c d -> eqConstrState ((b, c) :: S) a d
  | eqConstrStateComp2 :
      forall (a b c d : rZ) (S : State),
      eqConstrState S a c ->
      eqConstrState S b d -> eqConstrState ((b, c) :: S) a d
  | eqConstrStateComp3 :
      forall (a b c d : rZ) (S : State),
      eqConstrState S a (rZComp b) ->
      eqConstrState S (rZComp c) d -> eqConstrState ((b, c) :: S) a d
  | eqConstrStateComp4 :
      forall (a b c d : rZ) (S : State),
      eqConstrState S a (rZComp c) ->
      eqConstrState S (rZComp b) d -> eqConstrState ((b, c) :: S) a d
  | eqConstrStateContr :
      forall (a b c d : rZ) (S : State),
      eqConstrState S a (rZComp b) -> eqConstrState ((a, b) :: S) c d.

#[export] Hint Resolve eqConstrStateNil eqConstrStateTail eqConstrStateComp1
  eqConstrStateComp2 eqConstrStateComp3 eqConstrStateComp4 eqConstrStateContr : stalmarck.

Theorem eqConstrStateRef : forall (a : rZ) (S : State), eqConstrState S a a.
Proof.
intros a L; elim L; auto with stalmarck.
Qed.

#[export] Hint Resolve eqConstrStateRef : stalmarck.

Theorem eqConstrStateIn :
 forall (a b : rZ) (S : State), In (a, b) S -> eqConstrState S a b.
Proof.
intros a b L; elim L; simpl in |- *; auto with stalmarck.
intros H'; elim H'; auto with stalmarck.
intros a0 l H' H'0; Elimc H'0; intros H'0; [ rewrite H'0 | idtac ]; auto with stalmarck.
Qed.

#[export] Hint Resolve eqConstrStateIn : stalmarck.

Theorem eqConstrStateInv :
 forall (a b : rZ) (S : State),
 eqConstrState S a b -> eqConstrState S (rZComp a) (rZComp b).
Proof.
intros a b S H'; elim H'; auto with stalmarck.
intros a0 b0 S0; repeat rewrite rZCompInv; auto with stalmarck.
intros a0 b0 S0; repeat rewrite rZCompInv; auto with stalmarck.
Qed.

#[export] Hint Resolve eqConstrStateInv : stalmarck.

Theorem eqConstrStateSym :
 forall (a b : rZ) (S : State), eqConstrState S a b -> eqConstrState S b a.
Proof.
intros a b S H'; elim H'; auto with stalmarck.
Qed.

#[export] Hint Immediate eqConstrStateSym : stalmarck.

Theorem eqConstrStateSimpl :
 forall (a b : rZ) (S : State),
 eqConstrState S (rZComp a) b -> eqConstrState S a (rZComp b).
Proof.
intros a b S H'; auto with stalmarck.
rewrite <- (rZCompInv a); auto with stalmarck.
Qed.

#[export] Hint Resolve eqConstrStateSimpl : stalmarck.

Theorem eqConstrStateTransConstr :
 forall S : State,
 (forall a b c : rZ, eqConstrState S a (rZComp a) -> eqConstrState S b c) /\
 (forall a b c : rZ,
  eqConstrState S a b -> eqConstrState S b c -> eqConstrState S a c).
Proof.
intros L; elim L; auto with stalmarck.
split; intros a b c H'; inversion H'; auto with stalmarck.
generalize H1; case a; intros; discriminate.
intros p; case p.
intros e f l H'; Elimc H'; intros H'0 H'1.
split;
 [ intros a b c H'; inversion H'; generalize (H'0 a);
    generalize (fun b c : rZ => H'1 b a c);
    generalize (fun b c : rZ => H'1 b (rZComp a) c); 
    intros Hc0 Hc1 Hc2; auto 4 with stalmarck
 | idtac ].
apply eqConstrStateContr; auto with stalmarck.
apply Hc1; auto with stalmarck.
rewrite <- (rZCompInv e); rewrite <- (rZCompInv a); apply eqConstrStateInv;
 auto with stalmarck.
intros a b c H'; inversion H'; intros H'2; inversion H'2; generalize (H'0 f);
 generalize (fun a c : rZ => H'1 a b c); intros Hc0 Hc1; 
 auto 4 with stalmarck.
apply eqConstrStateTail.
apply H'1 with (b := e); auto with stalmarck.
apply eqConstrStateTail.
apply H'1 with (b := f); auto with stalmarck.
apply eqConstrStateTail; auto with stalmarck.
apply H'0 with (a := e); auto with stalmarck.
apply eqConstrStateTail; auto with stalmarck.
apply H'1 with (b := rZComp e); auto with stalmarck.
apply eqConstrStateTail; auto with stalmarck.
apply H'0 with (a := e); auto with stalmarck.
apply eqConstrStateTail; auto with stalmarck.
apply H'1 with (b := rZComp f); auto with stalmarck.
Qed.

Lemma eqConstrStateAppendLeft :
 forall (S T : State) (a b : rZ), eqConstrState S a b -> eqConstrState (S ++ T) a b.
Proof.
intros S T a b H; induction H; simpl; eauto with stalmarck.
Qed.

Lemma eqConstrStateAppendRight :
 forall (S T : State) (a b : rZ), eqConstrState T a b -> eqConstrState (S ++ T) a b.
Proof.
induction S as [|p S IH]; simpl; intros; eauto with stalmarck.
Qed.

Theorem eqConstrStateTrans :
 forall (S T : State) (a b c : rZ),
 eqConstrState S a b -> eqConstrState T b c -> eqConstrState (S ++ T) a c.
Proof.
intros S T a b c Hab Hbc.
apply (proj2 (eqConstrStateTransConstr (S ++ T)) a b c).
- apply eqConstrStateAppendLeft; exact Hab.
- apply eqConstrStateAppendRight; exact Hbc.
Qed.
