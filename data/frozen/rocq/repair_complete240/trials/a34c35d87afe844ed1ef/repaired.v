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
    than eqStateRz to define equality. We introduce eqConstrStateCore and prove that
    it  has the same meaning than eqStateRz *)
Inductive eqConstrStateCore : State -> rZ -> rZ -> Prop :=
  | eqConstrStateCoreNil : forall a : rZ, eqConstrStateCore nil a a
  | eqConstrStateCoreTail :
      forall (a b : rZ) (p : rZ * rZ) (S : State),
      eqConstrStateCore S a b -> eqConstrStateCore (p :: S) a b
  | eqConstrStateCoreComp1 :
      forall (a b c d : rZ) (S : State),
      eqConstrStateCore S a b ->
      eqConstrStateCore S c d -> eqConstrStateCore ((b, c) :: S) a d
  | eqConstrStateCoreComp2 :
      forall (a b c d : rZ) (S : State),
      eqConstrStateCore S a c ->
      eqConstrStateCore S b d -> eqConstrStateCore ((b, c) :: S) a d
  | eqConstrStateCoreComp3 :
      forall (a b c d : rZ) (S : State),
      eqConstrStateCore S a (rZComp b) ->
      eqConstrStateCore S (rZComp c) d -> eqConstrStateCore ((b, c) :: S) a d
  | eqConstrStateCoreComp4 :
      forall (a b c d : rZ) (S : State),
      eqConstrStateCore S a (rZComp c) ->
      eqConstrStateCore S (rZComp b) d -> eqConstrStateCore ((b, c) :: S) a d
  | eqConstrStateCoreContr :
      forall (a b c d : rZ) (S : State),
      eqConstrStateCore S a (rZComp b) -> eqConstrStateCore ((a, b) :: S) c d.

#[export] Hint Resolve eqConstrStateCoreNil eqConstrStateCoreTail eqConstrStateCoreComp1
  eqConstrStateCoreComp2 eqConstrStateCoreComp3 eqConstrStateCoreComp4 eqConstrStateCoreContr : stalmarck.

(** The core consumes the reverse of the public, newest-first state. *)
Definition eqConstrState (S : State) (a b : rZ) : Prop :=
  eqConstrStateCore (rev S) a b.

Theorem eqConstrStateRef : forall (a : rZ) (S : State), eqConstrState S a a.
Proof.
  intros a S. unfold eqConstrState.
  induction (rev S) as [|p T IH].
  - apply eqConstrStateCoreNil.
  - apply eqConstrStateCoreTail. exact IH.
Qed.
