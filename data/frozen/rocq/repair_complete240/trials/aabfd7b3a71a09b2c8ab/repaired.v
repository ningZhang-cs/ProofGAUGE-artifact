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

(** * doTriplet

Pierre Letouzey & Laurent Thery

One step propagation
*)

From Stalmarck Require Export unionState.
From Stalmarck Require Export stateExtra.

(** We define the Stalmarck One Step Saturation as a relation *)
Inductive doTripletP (S : State) : triplet -> State -> Prop :=
  | doTripletAndPpmq :
      forall p q r : rZ,
      eqStateRz S p (rZComp q) ->
      doTripletP S (Triplet rAnd p q r)
        (addEq (q, rZTrue) (addEq (r, rZFalse) S))
  | doTripletAndPpmr :
      forall p q r : rZ,
      eqStateRz S p (rZComp r) ->
      doTripletP S (Triplet rAnd p q r)
        (addEq (q, rZFalse) (addEq (r, rZTrue) S))
  | doTripletAndPqr :
      forall p q r : rZ,
      eqStateRz S q r -> doTripletP S (Triplet rAnd p q r) (addEq (p, r) S)
  | doTripletAndPqmr :
      forall p q r : rZ,
      eqStateRz S q (rZComp r) ->
      doTripletP S (Triplet rAnd p q r) (addEq (p, rZFalse) S)
  | doTripletAndPpT :
      forall p q r : rZ,
      eqStateRz S p rZTrue ->
      doTripletP S (Triplet rAnd p q r)
        (addEq (q, rZTrue) (addEq (r, rZTrue) S))
  | doTripletAndPqT :
      forall p q r : rZ,
      eqStateRz S q rZTrue ->
      doTripletP S (Triplet rAnd p q r) (addEq (p, r) S)
  | doTripletAndPqF :
      forall p q r : rZ,
      eqStateRz S q rZFalse ->
      doTripletP S (Triplet rAnd p q r) (addEq (p, rZFalse) S)
  | doTripletAndPrT :
      forall p q r : rZ,
      eqStateRz S r rZTrue ->
      doTripletP S (Triplet rAnd p q r) (addEq (p, q) S)
  | doTripletAndPrF :
      forall p q r : rZ,
      eqStateRz S r rZFalse ->
      doTripletP S (Triplet rAnd p q r) (addEq (p, rZFalse) S)
  | doTripletEqPpq :
      forall p q r : rZ,
      eqStateRz S p q ->
      doTripletP S (Triplet rEq p q r) (addEq (r, rZTrue) S)
  | doTripletEqPpmq :
      forall p q r : rZ,
      eqStateRz S p (rZComp q) ->
      doTripletP S (Triplet rEq p q r) (addEq (r, rZFalse) S)
  | doTripletEqPpr :
      forall p q r : rZ,
      eqStateRz S p r ->
      doTripletP S (Triplet rEq p q r) (addEq (q, rZTrue) S)
  | doTripletEqPpmr :
      forall p q r : rZ,
      eqStateRz S p (rZComp r) ->
      doTripletP S (Triplet rEq p q r) (addEq (q, rZFalse) S)
  | doTripletEqPqr :
      forall p q r : rZ,
      eqStateRz S q r ->
      doTripletP S (Triplet rEq p q r) (addEq (p, rZTrue) S)
  | doTripletEqPqmr :
      forall p q r : rZ,
      eqStateRz S q (rZComp r) ->
      doTripletP S (Triplet rEq p q r) (addEq (p, rZFalse) S)
  | doTripletEqPpT :
      forall p q r : rZ,
      eqStateRz S p rZTrue ->
      doTripletP S (Triplet rEq p q r) (addEq (q, r) S)
  | doTripletEqPpF :
      forall p q r : rZ,
      eqStateRz S p rZFalse ->
      doTripletP S (Triplet rEq p q r) (addEq (q, rZComp r) S)
  | doTripletEqPqT :
      forall p q r : rZ,
      eqStateRz S q rZTrue ->
      doTripletP S (Triplet rEq p q r) (addEq (p, r) S)
  | doTripletEqPqF :
      forall p q r : rZ,
      eqStateRz S q rZFalse ->
      doTripletP S (Triplet rEq p q r) (addEq (p, rZComp r) S)
  | doTripletEqPrT :
      forall p q r : rZ,
      eqStateRz S r rZTrue ->
      doTripletP S (Triplet rEq p q r) (addEq (p, q) S)
  | doTripletEqPrF :
      forall p q r : rZ,
      eqStateRz S r rZFalse ->
      doTripletP S (Triplet rEq p q r) (addEq (p, rZComp q) S).

#[export] Hint Resolve doTripletAndPpmq doTripletAndPpmr doTripletAndPqr
  doTripletAndPqmr doTripletAndPpT doTripletAndPqT doTripletAndPqF
  doTripletAndPrT doTripletAndPrF doTripletEqPpq doTripletEqPpmq
  doTripletEqPpr doTripletEqPpmr doTripletEqPqr doTripletEqPqmr
  doTripletEqPpT doTripletEqPpF doTripletEqPqT doTripletEqPqF doTripletEqPrT
  doTripletEqPrF : stalmarck.

Theorem doTripletEqAux1 :
 forall (p q : rZ) (S1 S3 : State) (t : triplet),
 doTripletP S1 t (addEq (p, q) S1) ->
 eqState S1 S3 ->
 doTripletP S3 t (addEq (p, q) S3) ->
 exists S4 : State, doTripletP S3 t S4 /\ eqState S4 (addEq (p, q) S1).
Proof.
intros p q S1 S3 t H' H'0 H'1; exists (addEq (p, q) S3); split; auto with stalmarck.
Qed.

Theorem doTripletEqAux2 :
 forall (p q r s : rZ) (S1 S3 : State) (t : triplet),
 doTripletP S1 t (addEq (p, q) (addEq (r, s) S1)) ->
 eqState S1 S3 ->
 doTripletP S3 t (addEq (p, q) (addEq (r, s) S3)) ->
 ex
   (fun S4 : State =>
    doTripletP S3 t S4 /\ eqState S4 (addEq (p, q) (addEq (r, s) S1))).
Proof.
intros p q r s S1 S3 t H' H'0; exists (addEq (p, q) (addEq (r, s) S3)); split;
 auto with stalmarck.
Qed.

(** proagation is compatible with equality *)
Theorem doTripletEqCompEx :
 forall (S1 S2 S3 : State) (t : triplet),
 doTripletP S1 t S2 ->
 eqState S1 S3 -> exists S4 : State, doTripletP S3 t S4 /\ eqState S4 S2.
Proof.
intros S1 S2 S3 t H' H'1; inversion H';
 apply doTripletEqAux2 || apply doTripletEqAux1; auto with stalmarck;
 generalize (eqStateEq _ _ _ _ H'1 H); auto with stalmarck.
Qed.

Theorem doTripletUnionEx1 :
 forall (p q : rZ) (S1 : State) (t : triplet),
 doTripletP S1 t (addEq (p, q) S1) ->
 exists S3 : State, addEq (p, q) S1 = unionState S3 S1.
Proof.
intros p q S1 t H'; exists ((p, q) :: nil); auto with stalmarck.
Qed.

Theorem doTripletUnionEx2 :
 forall (p q r s : rZ) (S1 : State) (t : triplet),
 doTripletP S1 t (addEq (p, q) (addEq (r, s) S1)) ->
 exists S3 : State, addEq (p, q) (addEq (r, s) S1) = unionState S3 S1.
Proof.
intros p q r s S1 t H'; exists ((p, q) :: (r, s) :: nil); auto with stalmarck.
Qed.

(** Doing  propagation we just add equations *)
Theorem doTripletUnionEx :
 forall (S1 S2 : State) (t : triplet),
 doTripletP S1 t S2 -> exists S3 : State, S2 = unionState S3 S1.
intros S1 S2 t H'; inversion H';
 apply doTripletUnionEx2 with (t := t) ||
   apply doTripletUnionEx1 with (t := t); auto with stalmarck; rewrite H1; 
 auto with stalmarck.
Qed.

(** The result is always bigger *)
Theorem doTripletIncl :
 forall (S1 S2 : State) (t : triplet), doTripletP S1 t S2 -> inclState S1 S2.
Proof.
intros S1 S2 t H'.
case (doTripletUnionEx S1 S2 t); auto with stalmarck.
intros x H'0; rewrite H'0; auto with stalmarck.
Qed.

Theorem doTripletUnionAux1 :
 forall (p q : rZ) (S1 S3 : State) (t : triplet),
 doTripletP (unionState S3 S1) t (addEq (p, q) (unionState S3 S1)) ->
 exists S4 : State,
   doTripletP (unionState S3 S1) t S4 /\
   eqState S4 (unionState S3 (addEq (p, q) S1)).
Proof.
intros p q S1 S3 t H'; exists (addEq (p, q) (unionState S3 S1)); split; auto with stalmarck.
apply eqStateTrans with (unionState (unionState ((p, q) :: nil) S3) S1); auto with stalmarck.
apply eqStateTrans with (unionState (unionState S3 ((p, q) :: nil)) S1); auto with stalmarck.
apply eqStateSym; auto with stalmarck.
replace (addEq (p, q) S1) with (unionState ((p, q) :: nil) S1); auto with stalmarck.
apply unionStateAssoc; auto with stalmarck.
Qed.

Theorem doTripletUnionAux2 :
 forall (p q r s : rZ) (S1 S3 : State) (t : triplet),
 doTripletP (unionState S3 S1) t
   (addEq (p, q) (addEq (r, s) (unionState S3 S1))) ->
 exists S4 : State,
   doTripletP (unionState S3 S1) t S4 /\
   eqState S4 (unionState S3 (addEq (p, q) (addEq (r, s) S1))).
Proof.
intros p q r s S1 S3 t H';
 exists (addEq (p, q) (addEq (r, s) (unionState S3 S1))); 
 split; auto with stalmarck.
apply
 eqStateTrans with (unionState (unionState ((p, q) :: (r, s) :: nil) S3) S1);
 auto with stalmarck.
apply
 eqStateTrans with (unionState (unionState S3 ((p, q) :: (r, s) :: nil)) S1);
 auto with stalmarck.
apply
 eqStateTrans with (unionState S3 (unionState ((p, q) :: (r, s) :: nil) S1));
 auto with stalmarck.
apply eqStateSym; auto with stalmarck.
apply unionStateAssoc.
Qed.

(** Propagation is a congruence *)
Theorem doTripletCongruentEx :
 forall (S1 S2 S3 : State) (t : triplet),
 doTripletP S1 t S2 ->
 exists S4 : State,
   doTripletP (unionState S3 S1) t S4 /\ eqState S4 (unionState S3 S2).
Proof.
intros S1 S2 S3 t H'; inversion H';
 apply doTripletUnionAux2 || apply doTripletUnionAux1; 
 auto with stalmarck; generalize (eqStateIncl _ _ _ _ (unionStateInclR S3 S1) H); 
 auto with stalmarck.
Qed.

(** A propagation step followed by recording an externally supplied fact. *)
Inductive doTripletWithFactP (fact : rZ * rZ) (S : State) (t : triplet) : State -> Prop :=
| doTripletWithFact : forall result,
    doTripletP S t result -> doTripletWithFactP fact S t (addEq fact result).

Theorem doTripletMonotoneEx :
 forall (fact : rZ * rZ) (S1 S2 S3 : State) (t : triplet),
 doTripletWithFactP fact S1 t S3 -> inclState S1 S2 ->
 exists S4 : State, doTripletWithFactP fact S2 t S4 /\ inclState S3 S4.
Proof.
intros fact S1 S2 S3 t Hstep Hinc.
inversion Hstep as [result Hresult]; subst S3.
assert (Heq : eqState (unionState S2 S1) S2).
{ split. apply unionStateMin; [apply inclStateRef | exact Hinc].
  apply unionStateInclL. }
destruct (doTripletCongruentEx S1 result S2 t Hresult)
  as [result' [Hstep' Hout]].
destruct (doTripletEqCompEx (unionState S2 S1) result' S2 t Hstep' Heq)
  as [result'' [Hstep'' Hout']].
exists (addEq fact result''); split.
- constructor; exact Hstep''.
- destruct fact as [a b]. apply inclStateAddEq.
  eapply inclStateTrans.
  + apply unionStateInclR.
  + eapply inclStateTrans.
    * destruct Hout as [_ Hback]; exact Hback.
    * destruct Hout' as [_ Hback]; exact Hback.
Qed.
