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

(** * stalmarck

Pierre Letouzey & Laurent Thery

Definition of stalmarck as the transitive closure of the dilemma rule
*)

From Stalmarck Require Export doTriplets.
From Stalmarck Require Export interState.
From Stalmarck Require Export makeTriplet.

(** stalmarck is simply the reflexive transitive closure of dilemma *)
Inductive stalmarckP : State -> list triplet -> State -> Prop :=
  | stalmarckPref :
      forall (S1 S2 : State) (L : list triplet),
      doTripletsP S1 L S2 -> stalmarckP S1 L S2
  | stalmarckPSplit :
      forall (a b : rZ) (S1 S2 S3 S4 : State) (L : list triplet),
      stalmarckP (addEq (a, b) S1) L S2 ->
      stalmarckP (addEq (a, rZComp b) S1) L S3 ->
      eqState (interState S2 S3) S4 -> stalmarckP S1 L S4
  | stalmarckTrans :
      forall (S1 S2 S3 : State) (L : list triplet),
      stalmarckP S1 L S2 -> stalmarckP S2 L S3 -> stalmarckP S1 L S3.

#[export] Hint Resolve stalmarckPref : stalmarck.

Definition boolDec : forall a b : bool, {a = b} + {a <> b}.
intros a b; case a; case b; auto with stalmarck; right; red in |- *; intros; discriminate.
Defined.

(** It is compatible with equality *)
Theorem stalmarckComp :
 forall (S1 S2 S3 S4 : State) (L : list triplet),
 stalmarckP S1 L S2 -> eqState S3 S1 -> eqState S4 S2 -> stalmarckP S3 L S4.
Proof.
intros S1 S2 S3 S4 L H'; generalize S3 S4; Elimc H'; clear L S1 S2 S3 S4.
intros S1 S2 L H' S3 S4 H'0 H'1.
apply stalmarckPref; auto with stalmarck.
apply doTripletsComp with (1 := H'); auto with stalmarck.
intros a b S1 S2 S3 S4 L H' H'0 H'1 H'2 H'3 S5 S6 H'4 H'5.
apply stalmarckPSplit with (a := a) (b := b) (S2 := S2) (S3 := S3); auto with stalmarck.
apply eqStateTrans with (S2 := S4); auto with stalmarck.
intros S1 S2 S3 L H' H'0 H'1 H'2 S4 S5 H'3 H'4.
apply stalmarckTrans with (S2 := S2); auto with stalmarck.
Qed.

(** It only adds equations *)
Theorem stalmarckUnionEx :
 forall (S1 S2 : State) (L : list triplet),
 stalmarckP S1 L S2 -> exists S3 : State, eqState S2 (unionState S3 S1).
Proof.
intros S1 S2 L H'; Elimc H'; clear L S1 S2; auto with stalmarck.
exact doTripletsUnionEx.
intros a b S1 S2 S3 S4 L H' H'0 H'1 H'2 H'3; exists S4; auto with stalmarck.
red in |- *; split; auto with stalmarck.
apply unionStateMin; auto with stalmarck.
apply inclStateEqStateComp with (S1 := S1) (S3 := interState S2 S3); auto with stalmarck.
apply interMemMin; auto with stalmarck.
Elimc H'0; intros S5 E.
apply
 inclStateEqStateComp
  with (S1 := S1) (S3 := unionState (unionState S5 (addEq (a, b) nil)) S1);
 auto with stalmarck.
apply
 eqStateTrans with (S2 := unionState S5 (unionState (addEq (a, b) nil) S1));
 auto with stalmarck.
apply eqStateSym; auto with stalmarck.
apply unionStateAssoc; auto with stalmarck.
Elimc H'2; intros S5 E.
apply
 inclStateEqStateComp
  with
    (S1 := S1)
    (S3 := unionState (unionState S5 (addEq (a, rZComp b) nil)) S1); 
 auto with stalmarck.
apply
 eqStateTrans
  with (S2 := unionState S5 (unionState (addEq (a, rZComp b) nil) S1)); 
 auto with stalmarck.
apply eqStateSym; auto with stalmarck.
apply unionStateAssoc; auto with stalmarck.
intros S1 S2 S3 L H' H'0 H'1 H'2.
elim H'0; intros S4 E; clear H'0.
elim H'2; intros S5 E0; clear H'2.
exists (unionState S5 S4); auto with stalmarck.
apply eqStateTrans with (S2 := unionState S5 (unionState S4 S1)); auto with stalmarck.
apply eqStateTrans with (S2 := unionState S5 S2); auto with stalmarck.
apply unionStateAssoc; auto with stalmarck.
Qed.

(** The state only grows *)
Theorem stalmarckIncl :
 forall (S1 S2 : State) (L : list triplet),
 stalmarckP S1 L S2 -> inclState S1 S2.
Proof.
intros S1 S2 L H'.
elim (stalmarckUnionEx S1 S2 L); [ intros S3 E | idtac ]; auto with stalmarck.
apply inclStateEqStateComp with (S1 := S1) (S3 := unionState S3 S1); auto with stalmarck.
Qed.

(** It is monotone *)
(** A missing result represents a run that has not been started. *)
Definition stalmarckOptionalP (input : State) (L : list triplet) (result : option State) : Prop :=
 match result with Some output => stalmarckP input L output | None => True end.

Definition stalmarckOptionalBound (input : State) (result : option State) (output : State) : Prop :=
 match result with Some prior => inclState prior output | None => inclState input output end.

Theorem stalmarckMonotoneEx :
 forall (S1 S2 : State) (L : list triplet) (prior : option State),
 stalmarckOptionalP S1 L prior -> inclState S1 S2 ->
 exists S4 : State, stalmarckP S2 L S4 /\ stalmarckOptionalBound S1 prior S4.
Proof.
assert (Hmon : forall (S1 S2 S3 : State) (L : list triplet),
  stalmarckP S1 L S3 -> inclState S1 S2 ->
  exists S4, stalmarckP S2 L S4 /\ inclState S3 S4).
{ intros S1 S2 S3 L H; revert S2.
induction H as [S1 S3 L Hdo | a b S1 S3 S4 S5 L Hleft IHleft Hright IHright Heq | S1 S3 S4 L Hfirst IHfirst Hsecond IHsecond]; intros S2 Hincl.
- destruct (doTripletsMonotoneEx S1 S2 S3 L Hdo Hincl) as [S4 [H4 Hinc]].
  exists S4; split; [apply stalmarckPref; exact H4 | exact Hinc].
- destruct (IHleft (addEq (a,b) S2) (inclStateAddEq S1 S2 a b Hincl)) as [T1 [HT1 HI1]].
  destruct (IHright (addEq (a,rZComp b) S2) (inclStateAddEq S1 S2 a (rZComp b) Hincl)) as [T2 [HT2 HI2]].
  exists (interState T1 T2); split.
  + eapply stalmarckPSplit; [exact HT1 | exact HT2 | apply eqStateRef].
  + eapply inclStateTrans; [exact (proj2 Heq) |].
    apply interMemMin.
    * eapply inclStateTrans; [apply interMemInL | exact HI1].
    * eapply inclStateTrans; [apply interMemInR | exact HI2].
- destruct (IHfirst S2 Hincl) as [T1 [HT1 HI1]].
  destruct (IHsecond T1 HI1) as [T2 [HT2 HI2]].
  exists T2; split; [eapply stalmarckTrans; eassumption | exact HI2].
}
intros S1 S2 L [prior|] Hprior Hincl; simpl in *.
- eapply Hmon; eassumption.
- exists S2; split; [apply stalmarckPref; apply doTripletsRef; apply eqStateRef | exact Hincl].
Qed.
