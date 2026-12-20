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

(** * unionState

Pierre Letouzey & Laurent Thery

Definition of the union of two states
*)

From Coq Require Import List.
From Stalmarck Require Export state.

(** The property of being an union *)
Inductive unionStateP : State -> State -> State -> Prop :=
    unionStatePDef :
      forall S1 S2 S3 : State,
      inclState S1 S3 ->
      inclState S2 S3 ->
      (forall S4 : State,
       inclState S1 S4 -> inclState S2 S4 -> inclState S3 S4) ->
      unionStateP S1 S2 S3.

#[export] Hint Resolve unionStatePDef : stalmarck.

Theorem unionStatePRef : forall S1 : State, unionStateP S1 S1 S1.
Proof.
auto with stalmarck.
Qed.

Theorem unionStatePSym :
 forall S1 S2 S3 : State, unionStateP S1 S2 S3 -> unionStateP S2 S1 S3.
Proof.
intros S1 S2 S3 H'; inversion H'; auto with stalmarck.
Qed.

Theorem unionStatePIncl :
 forall S1 S2 S3 S4 : State,
 unionStateP S1 S2 S3 ->
 inclState S1 S4 -> inclState S2 S4 -> inclState S3 S4.
Proof.
intros S1 S2 S3 S4 H' H'0 H'1; inversion H'; auto with stalmarck.
Qed.

Theorem unionStatePInclSelf :
 forall S1 S2 : State, inclState S2 S1 -> unionStateP S1 S2 S1.
Proof.
auto with stalmarck.
Qed.

Theorem unionStatePEq :
 forall S1 S2 T1 T2 U V : State,
 unionStateP S1 S2 U -> unionStateP T1 T2 V ->
 (inclState S1 T1 -> inclState S2 T2 -> inclState U V) /\
 (eqState S1 T1 -> eqState S2 T2 -> eqState U V).
Proof.
intros S1 S2 T1 T2 U V Hunion Hunion'.
destruct Hunion as [S1 S2 U H13 H23 Hleast].
destruct Hunion' as [T1 T2 V H13' H23' Hleast'].
split.
- intros H11 H22; apply Hleast.
  + eapply inclStateTrans; eauto.
  + eapply inclStateTrans; eauto.
- intros [H11 H11'] [H22 H22']; split.
  + apply Hleast.
    * eapply inclStateTrans; eauto.
    * eapply inclStateTrans; eauto.
  + apply Hleast'.
    * eapply inclStateTrans; eauto.
    * eapply inclStateTrans; eauto.
Qed.
