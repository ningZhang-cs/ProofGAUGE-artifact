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

(** Add an equation only when both endpoints are in the tracked domain. *)
Definition addSupportedEq (S : State) (L : list rNat) (u v : rZ) : State :=
  if In_dec rNatDec (valRz u) L then
    if In_dec rNatDec (valRz v) L then addEq (u, v) S else S
  else S.

Theorem InState :
 forall (S : State) (L : list rNat) (u v : rZ),
 (forall a b : rZ, In (a, b) S -> In (valRz a) L /\ In (valRz b) L) ->
 forall a b : rZ, eqStateRz (addSupportedEq S L u v) a b ->
 a <> b -> ~ contradictory (addSupportedEq S L u v) ->
 In (valRz a) L /\ In (valRz b) L.
Proof.
assert (support : forall (T : State) (L : list rNat),
  (forall x y, In (x, y) T -> In (valRz x) L /\ In (valRz y) L) ->
  forall x y, eqStateRz T x y -> x <> y -> ~ contradictory T ->
  In (valRz x) L /\ In (valRz y) L).
{ intros T L Hmembers a b E.
  induction E as [a T | a b T Hin | a b T E IH | a b T E IH |
                  a b c T E1 IH1 E2 IH2 | a b c T E IH];
    intros Hneq Hcons.
  - contradiction.
  - apply Hmembers; exact Hin.
  - rewrite !valRzComp. apply IH; [exact Hmembers| |exact Hcons].
    intro Heq. apply Hneq. now rewrite Heq.
  - apply andSym. apply IH; [exact Hmembers|congruence|exact Hcons].
  - destruct (rZDec a b) as [Hab|Hab].
    + subst b. apply IH2; assumption.
    + destruct (rZDec b c) as [Hbc|Hbc].
      * subst c. apply IH1; assumption.
      * destruct (IH1 Hmembers Hab Hcons) as [Ha Hb].
        destruct (IH2 Hmembers Hbc Hcons) as [_ Hc].
        split; assumption.
  - exfalso. apply Hcons. exists a. exact E.
}
intros S L u v Hmembers a b E Hneq Hcons.
apply (support (addSupportedEq S L u v) L); try assumption.
unfold addSupportedEq.
destruct (In_dec rNatDec (valRz u) L) as [Hu|Hu];
  [destruct (In_dec rNatDec (valRz v) L) as [Hv|Hv]|];
  try exact Hmembers.
intros x y Hin. unfold addEq in Hin. simpl in Hin.
destruct Hin as [Heq|Hin].
- inversion Heq; subst. split; assumption.
- apply Hmembers; assumption.
Qed.
