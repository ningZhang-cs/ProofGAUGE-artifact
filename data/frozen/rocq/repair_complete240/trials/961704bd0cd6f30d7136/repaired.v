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

Definition addOptionalEq (p : option (rZ * rZ)) (S : State) : State :=
 match p with
 | Some e => addEq e S
 | None => S
 end.

Theorem contradictoryAddEq :
 forall (S : State) (p : option (rZ * rZ)),
 contradictory (addOptionalEq p S) ->
 match p with
 | Some (a,b) => eqStateRz S a (rZComp b)
 | None => contradictory S
 end.
Proof.
intros S [[a b]|] H; simpl in *.
2: exact H.
destruct H as [x H].
apply eqStateRzPImpeqConstrState in H.
change (eqConstrState ((a,b)::S) x (rZComp x)) in H.
inversion H; subst.
- apply eqStateRzContr with (a := x).
  apply eqConstrStateImpeqStateRz. exact H4.
- apply eqConstrStateImpeqStateRz.
  eapply eqConstrStateTrans; [apply eqConstrStateSym; exact H5 |].
  rewrite <- (rZCompInv x). apply eqConstrStateInv. apply eqConstrStateSym. exact H6.
- apply eqConstrStateImpeqStateRz.
  eapply eqConstrStateTrans; [exact H6 |].
  apply eqConstrStateInv. exact H5.
- apply eqConstrStateImpeqStateRz.
  eapply eqConstrStateTrans with (b := rZComp x).
  + apply eqConstrStateSym. rewrite <- (rZCompInv a). apply eqConstrStateInv. exact H5.
  + apply eqConstrStateSym. exact H6.
- apply eqConstrStateImpeqStateRz.
  eapply eqConstrStateTrans with (b := x).
  + rewrite <- (rZCompInv a), <- (rZCompInv x). apply eqConstrStateInv. exact H6.
  + exact H5.
- apply eqConstrStateImpeqStateRz. exact H5.
Qed.
