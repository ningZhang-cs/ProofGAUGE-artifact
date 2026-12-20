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




Definition Vee_layers (E : Ens) : Ens :=
  match E with
  | sup A f => sup A (fun a => Power (Vee (f a)))
  end.

Lemma Vee_sound : forall E1 E2 : Ens, EQ E1 E2 ->
  EQ (Vee_layers E1) (Vee_layers E2) /\
  EQ (Union (Vee_layers E1)) (Union (Vee_layers E2)).
Proof.
  assert (HV : forall E, Vee E = Union (Vee_layers E)).
  { intros [A f]. reflexivity. }
  induction E1 as [A f IH].
  intros [B g] [Hfg Hgf].
  assert (Hlayers : EQ (Vee_layers (sup A f)) (Vee_layers (sup B g))).
  { change ((forall a : A, EXType B (fun b => EQ (Power (Vee (f a))) (Power (Vee (g b))))) /\
            (forall b : B, EXType A (fun a => EQ (Power (Vee (f a))) (Power (Vee (g b)))))).
    split.
    - intro a. destruct (Hfg a) as [b Hab].
      exists b. apply Power_sound. rewrite !HV. exact (proj2 (IH a (g b) Hab)).
    - intro b. destruct (Hgf b) as [a Hab].
      exists a. apply Power_sound. rewrite !HV. exact (proj2 (IH a (g b) Hab)).
  }
  split; [exact Hlayers | apply Union_sound; exact Hlayers].
Qed.
