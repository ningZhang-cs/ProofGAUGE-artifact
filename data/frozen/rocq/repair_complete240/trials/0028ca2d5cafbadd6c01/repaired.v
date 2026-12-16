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


(***********************************************************************
    Proof of Bertrand's conjecture: sTactic.v
                                         Laurent.Thery@inria.fr (2002)
  *********************************************************************)

Definition conflict_check (a b : bool) : bool :=
  if a then b else false.

Theorem Contradict1 : forall a b : bool,
  b = true -> (a = true -> b = false) ->
  conflict_check a b = false.
Proof.
  intros a b Hb Hab.
  destruct a; simpl.
  - apply Hab. reflexivity.
  - reflexivity.
Qed.
