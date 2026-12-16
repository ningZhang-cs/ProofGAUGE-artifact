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


(* Contribution to the Coq Library   V6.3 (July 1999)                    *)
Require Export Plump.




Definition optional_EQ (x y : option Ens) : Prop :=
  match x, y with
  | None, None => True
  | Some E, Some E' => EQ E E'
  | _, _ => False
  end.

Definition Vee_optional (x : option Ens) : Ens :=
  match x with None => Vide | Some E => Vee E end.

Lemma Vee_sound : forall x y : option Ens, optional_EQ x y ->
  EQ (Vee_optional x) (Vee_optional y).
Proof.
  assert (Hvee : forall E1 E2 : Ens, EQ E1 E2 -> EQ (Vee E1) (Vee E2)).
  { induction E1 as [A f IH].
  intros [B g] [Hfg Hgf].
  change (EQ (Union (sup A (fun a => Power (Vee (f a)))))
             (Union (sup B (fun b => Power (Vee (g b)))))).
  apply Union_sound.
  change ((forall a : A, EXType B (fun b => EQ (Power (Vee (f a))) (Power (Vee (g b))))) /\
          (forall b : B, EXType A (fun a => EQ (Power (Vee (f a))) (Power (Vee (g b)))))).
  split.
  - intro a. destruct (Hfg a) as [b Hab].
    exists b. apply Power_sound. apply IH. exact Hab.
  - intro b. destruct (Hgf b) as [a Hab].
    exists a. apply Power_sound. apply IH. exact Hab.
  }
  intros [E1|] [E2|] H; simpl in *.
  - apply Hvee. exact H.
  - contradiction.
  - contradiction.
  - change (EQ Vide Vide). apply EQ_refl.
Qed.
