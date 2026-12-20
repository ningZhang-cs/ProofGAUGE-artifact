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

(** * sTactic

Laurent Thery

Some simple tactics
*)

#[export] Set Asymmetric Patterns.

Theorem Contradict1 : forall a b : Prop, b -> (a -> ~ b) -> ~ a.
intuition.
Qed.

Require Import Coq.Lists.List.

Definition batch_contradiction_goal (a : Prop) (facts : list Prop) : Prop :=
  match facts with
  | nil => True
  | _ :: _ => a
  end.

Theorem Contradict2 : forall (a : Prop) (facts : list Prop),
  Forall (fun b => b) facts -> Forall (fun b => ~ b) facts ->
  batch_contradiction_goal a facts.
Proof.
  intros a facts Hfacts Hneg.
  destruct facts as [|b facts].
  - exact I.
  - simpl. inversion Hfacts as [|? ? Hb _].
    inversion Hneg as [|? ? Hnb _].
    exact (False_rect a (Hnb Hb)).
Qed.
