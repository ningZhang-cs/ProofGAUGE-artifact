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

Definition addEqChecked (a b : rZ) (S : State) : State :=
 if eqStateRzDec S a (rZComp b) then S else addEq (a,b) S.

Theorem contradictoryAddEq :
 forall (S : State) (a b : rZ),
 contradictory (addEqChecked a b S) <-> contradictory S.
Proof.
intros S a b.
unfold addEqChecked.
destruct (eqStateRzDec S a (rZComp b)) as [H | H].
- tauto.
- split.
  + intro Hcontr.
    destruct (RealizableCstr S a (rZComp b) H) as [f [Hf Heq]].
    exfalso.
    apply (contradictoryNotRealize _ Hcontr f).
    apply realizeStateAddEq; auto.
    rewrite rZEvalCompInv in Heq.
    destruct (rZEval f a), (rZEval f b); simpl in Heq; congruence.
  + intros [x Hx].
    exists x.
    apply (addEqInclState S a b); exact Hx.
Qed.
