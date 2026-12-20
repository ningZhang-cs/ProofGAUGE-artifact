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

(** Do not allocate an entry for an equation already true by reflexivity. *)
Definition addNontrivialEq (p : rZ * rZ) (S : State) : State :=
  if rZDec (fst p) (snd p) then S else p :: S.

Theorem eqConstrStateRef : forall (a : rZ) (p : rZ * rZ) (S : State),
  eqConstrState (addNontrivialEq p S) a a /\
  (fst p = snd p -> addNontrivialEq p S = S).
Proof.
  intros a p S.
  assert (Href : forall T : State, eqConstrState T a a).
  { intro T. induction T as [|q T IH].
    - apply eqConstrStateNil.
    - apply eqConstrStateTail. exact IH. }
  unfold addNontrivialEq.
  destruct (rZDec (fst p) (snd p)) as [Heq | Hneq].
  - split; [apply Href | intros; reflexivity].
  - split; [apply Href | intro Heq; contradiction].
Qed.
