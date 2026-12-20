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

Definition conflict_check (positive negative : bool) : bool :=
  andb positive negative.

Theorem Contradict2 : forall (a b : Prop) (positive negative : bool),
  (positive = true -> b) -> (negative = true -> ~ b) ->
  conflict_check positive negative = true -> a.
Proof.
  intros a b positive negative Hpositive Hnegative Hcheck.
  destruct positive, negative; simpl in Hcheck; try discriminate.
  exfalso.
  exact (Hnegative eq_refl (Hpositive eq_refl)).
Qed.
