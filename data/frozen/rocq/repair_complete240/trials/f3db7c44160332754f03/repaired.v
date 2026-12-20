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

(** * doTriplets

Pierre Letouzey & Laurent Thery

Propagation as transitive closure of the one step propagation
*)

From Stalmarck Require Export doTriplet.
From Stalmarck Require Import PolyListAux.

(** Reflexive transitive closure of doTriplet *)
Inductive doTripletsP : State -> list triplet -> State -> Prop :=
  | doTripletsRef :
      forall (S1 S2 : State) (L : list triplet),
      eqState S1 S2 -> doTripletsP S1 L S2
  | doTripletsTrans :
      forall (S1 S2 S3 : State) (L : list triplet) (t : triplet),
      In t L ->
      doTripletP S1 t S2 -> doTripletsP S2 L S3 -> doTripletsP S1 L S3.

#[export] Hint Resolve doTripletsRef : stalmarck.

(** It is compatible *)
Theorem doTripletsComp :
 forall (S1 S2 S3 S4 : State) (L : list triplet),
 doTripletsP S1 L S2 -> eqState S3 S1 -> eqState S4 S2 -> doTripletsP S3 L S4.
Proof.
intros S1 S2 S3 S4 L H'; generalize S3 S4; elim H'; clear H' L S1 S2 S3 S4;
 auto with stalmarck.
intros S1 S2 L H' S3 S4 H'0 H'1.
apply doTripletsRef; auto with stalmarck.
apply eqStateTrans with (S2 := S1); auto with stalmarck.
apply eqStateTrans with (S2 := S2); auto with stalmarck.
intros S1 S2 S3 L t H' H'0 H'1 H'2 S0 S4 H'3 H'4.
elim (doTripletEqCompEx S1 S2 S0 t);
 [ intros S6 E; Elimc E; intros H'11 H'12 | idtac | idtac ]; 
 auto with stalmarck.
apply doTripletsTrans with (S2 := S6) (t := t); auto with stalmarck.
Qed.

(** Transitive *)
Theorem doTripletsRTrans :
 forall (S1 S2 S3 : State) (L : list triplet),
 doTripletsP S1 L S2 -> doTripletsP S2 L S3 -> doTripletsP S1 L S3.
Proof.
intros S1 S2 S3 L H'; elim H'; auto with stalmarck.
intros S4 S5 L0 H'0 H'1.
apply doTripletsComp with (S1 := S5) (S2 := S3); auto with stalmarck.
intros S4 S5 S0 L0 t H'0 H'1 H'2 H'3 H'4.
apply doTripletsTrans with (S2 := S5) (t := t); auto with stalmarck.
Qed.

(** We only add equation *)
Theorem doTripletsUnionEx :
 forall (S1 S2 : State) (L : list triplet),
 doTripletsP S1 L S2 -> exists S3 : State, eqState S2 (unionState S3 S1).
Proof.
intros S1 S2 L H'; elim H'; auto with stalmarck.
intros S3 S4 H'0 H'1; exists S3; auto with stalmarck.
apply eqStateTrans with (S2 := S3); auto with stalmarck.
red in |- *; split; auto with stalmarck.
intros S3 S4 S5 L0 t H'0 H'1 H'2 H'3.
elim (doTripletUnionEx S3 S4 t); [ intros S6 E | idtac ]; auto with stalmarck.
elim H'3; intros S7 E0.
exists (unionState S7 S6).
apply eqStateTrans with (S2 := unionState S7 S4); auto with stalmarck.
rewrite E; auto with stalmarck.
apply unionStateAssoc; auto with stalmarck.
Qed.

(** The state always grows *)
Theorem doTripletsIncl :
 forall (S1 S2 : State) (L : list triplet),
 doTripletsP S1 L S2 -> inclState S1 S2.
Proof.
intros S1 S2 L H'.
elim (doTripletsUnionEx S1 S2 L); [ intros S3 E | idtac ]; auto with stalmarck.
apply inclStateEqStateComp with (S1 := S1) (S3 := unionState S3 S1); auto with stalmarck.
Qed.

(** It is a congruence *)
Theorem doTripletCongruent :
 forall (S1 S2 S3 : State) (L : list triplet),
 doTripletsP S1 L S2 -> doTripletsP (unionState S3 S1) L (unionState S3 S2).
Proof.
intros S1 S2 S3 L H'; Elimc H'; clear S1 S2 L; auto with stalmarck.
intros S1 S2 S0 L t H' H'0 H'1 H'2.
apply doTripletsRTrans with (S2 := unionState S3 S2); auto with stalmarck.
elim (doTripletCongruentEx S1 S2 S3 t);
 [ intros S4 E; Elimc E; intros H'8 H'9 | idtac ]; 
 auto with stalmarck.
apply doTripletsRTrans with (S2 := S4); auto with stalmarck.
apply doTripletsTrans with (S2 := S4) (t := t); auto with stalmarck.
Qed.

(** A FIFO work queue stores the rear in reverse order. *)
Record tripletQueue : Type := TripletQueue {
  queueFront : list triplet;
  queueRear : list triplet
}.

Definition queueContents (q : tripletQueue) : list triplet :=
  (queueFront q ++ rev (queueRear q))%list.

Definition doTripletsQueue (S : State) (q : tripletQueue) (T : State) : Prop :=
  doTripletsP S (queueContents q) T.

Theorem doTripletsMonotoneEx :
 forall (S1 S2 S3 : State) (q : tripletQueue),
 doTripletsQueue S1 q S3 -> inclState S1 S2 ->
 exists S4 : State, doTripletsQueue S2 q S4 /\ inclState S3 S4.
Proof.
assert (Hmon : forall (A B C : State) (L : list triplet),
  doTripletsP A L C -> inclState A B ->
  exists D, doTripletsP B L D /\ inclState C D).
{ intros A B C L H; revert B.
  induction H as [A C L Heq | A C E L t Hin Hstep Hrest IH];
    intros B Hinc.
  - exists B; split.
    + apply doTripletsRef; auto with stalmarck.
    + apply inclStateEqStateComp with (S1 := A) (S3 := B);
        auto with stalmarck.
  - destruct (doTripletMonotoneEx A B C t Hstep Hinc)
      as [D [Hstep' Hinc']].
    destruct (IH D Hinc') as [F [Hrest' Hfinal]].
    exists F; split; auto.
    eapply doTripletsTrans; eauto.
}
intros S1 S2 S3 q H Hinc.
unfold doTripletsQueue in *.
eapply Hmon; eauto.
Qed.
