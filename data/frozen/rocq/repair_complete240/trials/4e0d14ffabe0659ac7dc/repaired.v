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

(** * restrictState

Pierre Letouzey & Laurent Thery

Definition of state restriction and we show that only the variables
of the triplets matter
*)

From Stalmarck Require Import stalmarck.
From Stalmarck Require Import ltState.

(** Inversion theorem for contradictory state *)
Theorem contradictoryAddEq :
 forall (S : State) (a b : rZ),
 contradictory (addEq (a, b) S) -> eqStateRz S a (rZComp b).
Proof.
intros S a b H'; cut (eqConstrState (addEq (a, b) S) a (rZComp a)).
unfold addEq in |- *; intros H'1; inversion H'1; auto with stalmarck;
 try (apply eqStateRzContr with (a := a); auto with stalmarck; fail).
red in H'.
Elimc H'; intros a0 E.
apply eqStateRzPImpeqConstrState.
apply eqStateRzContr with (a := a0); auto with stalmarck.
Qed.

#[export] Hint Resolve contradictoryAddEq : stalmarck.

Theorem prodRzInL :
 forall (a b : rZ) (L1 L2 : list rZ), In (a, b) (prodRz L1 L2) -> In a L1.
Proof.
intros a b L1; elim L1; simpl in |- *; auto with stalmarck.
intros a0 l H' L2 H'0.
case (in_app_or _ _ _ H'0); auto with stalmarck.
elim L2; simpl in |- *; auto with stalmarck.
intros H'1; elim H'1; auto with stalmarck.
intros a1 l0 H'1 H'2; Elimc H'2; intros H'2; [ inversion H'2 | idtac ]; auto with stalmarck.
intros H'1; right; auto with stalmarck.
apply H' with (L2 := L2); auto with stalmarck.
Qed.

Theorem prodRzInR :
 forall (a b : rZ) (L1 L2 : list rZ), In (a, b) (prodRz L1 L2) -> In b L2.
Proof.
intros a b L1; elim L1; simpl in |- *; auto with stalmarck.
intros L2 H'; elim H'; auto with stalmarck.
intros a0 l H' L2 H'0.
case (in_app_or _ _ _ H'0); auto with stalmarck.
elim L2; simpl in |- *; auto with stalmarck.
intros a1 l0 H'1 H'2; Elimc H'2; intros H'2; [ inversion H'2 | idtac ]; auto with stalmarck.
Qed.

(** We remove in the second list the element that are not in the first *)
Fixpoint stripInRz (L : list rNat) (L1 : list rZ) {struct L1} : 
 list rZ :=
  match L1 with
  | nil => nil
  | a :: L1' =>
      match In_dec rNatDec (valRz a) L with
      | left _ => a :: stripInRz L L1'
      | right _ => stripInRz L L1'
      end
  end.

Theorem stripInRzIn1 :
 forall (L : list rNat) (L1 : list rZ) (a : rZ),
 In a (stripInRz L L1) -> In (valRz a) L.
Proof.
intros L L1; elim L1; simpl in |- *; auto with stalmarck.
intros a H'; elim H'; auto with stalmarck.
intros a l H' a0.
case (In_dec rNatDec (valRz a) L); simpl in |- *; auto with stalmarck.
intros H'0 H'1; Elimc H'1; intros H'1; [ rewrite <- H'1 | idtac ]; auto with stalmarck.
Qed.

Theorem stripInRzIn :
 forall (L : list rNat) (L1 : list rZ) (a : rZ),
 In a L1 -> In (valRz a) L -> In a (stripInRz L L1).
Proof.
intros L L1; elim L1; simpl in |- *; auto with stalmarck.
intros a l H' a0 H'0; Elimc H'0; intros H'0; [ rewrite <- H'0 | idtac ];
 case (In_dec rNatDec (valRz a) L); simpl in |- *; 
 auto with stalmarck.
intros H'1 H'2; case H'1; auto with stalmarck.
Qed.

(** The restriction of the state is all the non-trival equation of the state
     whose elements are in the list *)
Definition restrictState (S : State) (L : list rNat) : State :=
  match eqStateRzContrDec S with
  | left _ => (rZTrue, rZFalse) :: nil
  | right _ =>
      stripRzDec S
        (prodRz (stripInRz L (stripRz S)) (stripInRz L (stripRz S)))
  end.

(** It seems that this speeds up Coq *)
Opaque eqStateRzContrDec.

Theorem restrictStateIncl :
 forall (S : State) (L : list rNat), inclState (restrictState S L) S.
Proof.
intros S L; unfold restrictState in |- *.
case (eqStateRzContrDec S); auto with stalmarck.
intros H'; red in |- *; auto with stalmarck.
intros H'; apply inclStateIn; auto with stalmarck.
intros a b H'0; apply eqConstrStateImpeqStateRz.
apply
 stripRzDecProp2
  with (S2 := prodRz (stripInRz L (stripRz S)) (stripInRz L (stripRz S)));
 auto with stalmarck.
Qed.

Lemma andSym : forall A B : Prop, A /\ B -> B /\ A.
Proof.
intuition.
Qed.

Theorem InState :
 forall (S : State) (L : list rNat),
 (forall a b : rZ, In (a, b) S -> In (valRz a) L /\ In (valRz b) L) ->
 forall a b : rZ,
 eqStateRz S a b ->
 a <> b -> ~ contradictory S -> In (valRz a) L /\ In (valRz b) L.
Proof.
intros S L H' a b H'0; generalize H'; Elimc H'0; clear H' S a b; auto with stalmarck.
intros a S H' H'0; case H'0; auto with stalmarck.
intros a b S H' H'0 H'1 H'2 H'3.
repeat rewrite valRzComp; auto with stalmarck.
apply H'0; auto with stalmarck.
red in |- *; intros H'4; case H'2; auto with stalmarck.
rewrite H'4; auto with stalmarck.
intros a b S H' H'0 H'1 H'2 H'3.
apply andSym; auto with stalmarck.
intros a b c S H' H'0 H'1 H'2 H'3 H'4 H'5; split.
case (rZDec a b); intros Eqab.
rewrite Eqab; auto with stalmarck.
Elimc H'2; [ intros H'2 H'6; apply H'2 | idtac | idtac | idtac ]; auto with stalmarck.
rewrite <- Eqab; auto with stalmarck.
Elimc H'0; [ intros H'0 H'6; apply H'0 | idtac | idtac | idtac ]; auto with stalmarck.
case (rZDec b c); intros Eqbc.
rewrite <- Eqbc; auto with stalmarck.
Elimc H'0; [ intros H'0 H'6; apply H'6 | idtac | idtac | idtac ]; auto with stalmarck.
rewrite Eqbc; auto with stalmarck.
Elimc H'2; [ intros H'2 H'6; apply H'6 | idtac | idtac | idtac ]; auto with stalmarck.
intros a b c S H' H'0 H'1 H'2 H'3; case H'3; auto with stalmarck.
red in |- *.
exists a; auto with stalmarck.
Qed.

Theorem restrictContradiction :
 forall (S : State) (L : list rNat),
 contradictory S <-> contradictory (restrictState S L).
Proof.
intros S L; red in |- *; split; auto with stalmarck.
unfold restrictState in |- *; case (eqStateRzContrDec S); auto with stalmarck.
intros H' H'0; red in |- *; exists rZTrue; auto with stalmarck; auto with stalmarck.
intros H' H'0; case H'; red in H'0.
Elimc H'0; intros a E.
intros a0 b; apply eqStateRzContr with (a := a); auto with stalmarck.
intros H'; red in H'.
Elimc H'; intros a E.
red in |- *; exists a; auto with stalmarck.
apply eqStateIncl with (S1 := restrictState S L); auto with stalmarck.
apply restrictStateIncl; auto with stalmarck.
Qed.

Theorem InRestrictState :
 forall (S : State) (L : list rNat) (a b : rZ),
 eqStateRz (restrictState S L) a b ->
 a <> b -> ~ contradictory S -> In (valRz a) L /\ In (valRz b) L.
Proof.
intros S L a b H' H'0 H'1.
apply InState with (S := restrictState S L); auto with stalmarck.
2: assert (H'3:=restrictContradiction S L); red in H'3; auto with stalmarck.
2: red in |- *; intros H'2; apply H'1; auto with stalmarck.
2: Elimc H'3; intros H'3 H'4; lapply H'4; clear H'4;
    [ intros H'4; apply H'4 | idtac ]; auto with stalmarck.
intros a0 b0; unfold restrictState in |- *.
case (eqStateRzContrDec S); auto with stalmarck.
intros H'2; case H'1; auto with stalmarck.
red in |- *; exists rZTrue; auto with stalmarck.
intros H'2 H'3; split.
apply stripInRzIn1 with (L1 := stripRz S); auto with stalmarck.
apply prodRzInL with (b := b0) (L2 := stripInRz L (stripRz S)); auto with stalmarck.
apply stripRzDecProp1 with (S1 := S); auto with stalmarck.
apply stripInRzIn1 with (L1 := stripRz S); auto with stalmarck.
apply prodRzInR with (a := a0) (L1 := stripInRz L (stripRz S)); auto with stalmarck.
apply stripRzDecProp1 with (S1 := S); auto with stalmarck.
Qed.

Theorem vallStateLtNEq :
 forall (L : list rNat) (S1 S2 : State),
 inclState S1 S2 ->
 eqState (restrictState S2 L) S2 ->
 ~ contradictory S2 -> ~ eqState S1 S2 -> valState L S2 < valState L S1.
Proof.
intros L S1 S2 H' H'0 Contr0 H'1.
elim (inclStateDecBis S2 S1); intros H'2; auto with stalmarck.
case H'1; red in |- *; auto with stalmarck.
Elimc H'2; intros a E; Elimc E; intros b E; Elimc E; intros H'2 H'3.
elim (InRestrictState S2 L a b); [ intros H'10 H'11 | idtac | idtac | idtac ];
 auto with stalmarck.
generalize H'2 H'3 H'10; clear H'2 H'3 H'10; Casec a; intros a H'2 H'3 H'4.
apply vallStateLt with (a := rZPlus a) (b := b); auto with stalmarck.
apply vallStateLt with (a := rZMinus a) (b := b); auto with stalmarck.
apply eqStateRzSym; auto with stalmarck.
apply eqStateEq with (S1 := S2); auto with stalmarck.
Contradict H'3; rewrite H'3; auto with stalmarck.
Qed.

Theorem restrictStateComp :
 forall (S : State) (L : list rNat) (a b : rZ),
 In (valRz a) L ->
 In (valRz b) L -> eqStateRz S a b -> eqStateRz (restrictState S L) a b.
Proof.
intros S L a b H' H'0 H'1.
unfold restrictState in |- *.
case (eqStateRzContrDec S).
intros H'2.
apply eqStateRzContr with (a := rZTrue); auto with stalmarck.
intros H'2.
case (rZDec a b).
intros H'3; rewrite H'3; auto with stalmarck.
intros H'3.
apply eqStateRzIn; auto with stalmarck.
apply stripRzDecProp3; auto with stalmarck.
apply prodRzProp; auto with stalmarck.
apply stripInRzIn; auto with stalmarck.
apply eqConstrStateInL with (b := b); auto with stalmarck.
apply stripInRzIn; auto with stalmarck.
apply eqConstrStateInR with (a := a); auto with stalmarck.
Qed.

(** Gives the variable in a triplet *)
Definition ResTriplet (t : triplet) : list rNat :=
  match t with
  | Triplet _ v1 v2 v3 => valRz v1 :: valRz v2 :: valRz v3 :: zero :: nil
  end.

Theorem RestrictAddEq1 :
 forall (S : State) (L : list rNat) (a b : rZ),
 In (valRz a) L ->
 In (valRz b) L ->
 In zero L ->
 inclState (addEq (a, b) (restrictState S L))
   (restrictState (addEq (a, b) S) L).
Proof.
intros S L a b H' H'0 H'1.
apply inclStateIn; auto with stalmarck.
simpl in |- *; auto with stalmarck.
intros a0 b0 H'2; Elimc H'2; intros H'2; auto with stalmarck.
inversion H'2; auto with stalmarck.
rewrite <- H0; auto with stalmarck.
rewrite <- H1; auto with stalmarck.
apply restrictStateComp; auto with stalmarck.
apply restrictStateComp; auto with stalmarck.
generalize H'2; unfold restrictState in |- *.
case (eqStateRzContrDec S); simpl in |- *; auto with stalmarck.
intros H'3 H'4; Elimc H'4; intros H'4; auto with stalmarck; inversion H'4; auto with stalmarck.
intros H'3 H'4.
apply stripInRzIn1 with (L1 := stripRz S); auto with stalmarck.
apply prodRzInL with (b := b0) (L2 := stripInRz L (stripRz S)); auto with stalmarck.
apply stripRzDecProp1 with (S1 := S); auto with stalmarck.
generalize H'2; unfold restrictState in |- *.
case (eqStateRzContrDec S); simpl in |- *; auto with stalmarck.
intros H'3 H'4; Elimc H'4; intros H'4; auto with stalmarck; inversion H'4; auto with stalmarck.
intros H'3 H'4.
apply stripInRzIn1 with (L1 := stripRz S); auto with stalmarck.
apply prodRzInR with (a := a0) (L1 := stripInRz L (stripRz S)); auto with stalmarck.
apply stripRzDecProp1 with (S1 := S); auto with stalmarck.
apply eqStateIncl with (S1 := S); auto with stalmarck.
apply eqStateIncl with (S1 := restrictState S L); auto with stalmarck.
apply restrictStateIncl.
Qed.

(** Named fields are the public representation of restricted equations. *)
Record restrictedEquation : Type := {
  restrictedLeft : rZ;
  restrictedRight : rZ
}.

Definition restrictionEntries (S : State) (L : list rNat) : list restrictedEquation :=
  map (fun p => {| restrictedLeft := fst p; restrictedRight := snd p |})
      (restrictState S L).

Theorem restrictStateInZeroL :
 forall (S : State) (L : list rNat) (e : restrictedEquation),
 In zero L -> In e (restrictionEntries S L) ->
 In (valRz (restrictedLeft e)) L /\ In (valRz (restrictedRight e)) L.
Proof.
intros S L e Hzero Hin.
unfold restrictionEntries in Hin.
apply in_map_iff in Hin.
destruct Hin as [[a b] [Heq Hin]].
simpl in Heq. subst e. simpl.
unfold restrictState in Hin.
destruct (eqStateRzContrDec S) as [Hcontr | Hcontr].
- simpl in Hin. destruct Hin as [Hin | Hin].
  + inversion Hin; subst; simpl; split; exact Hzero.
  + contradiction.
- apply stripRzDecProp1 in Hin.
  split; apply stripInRzIn1 with (L1 := stripRz S).
  + eapply prodRzInL; exact Hin.
  + eapply prodRzInR; exact Hin.
Qed.
