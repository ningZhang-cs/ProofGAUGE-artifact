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




Lemma Vee_sound : forall E1 E2 : Ens, EQ E1 E2 ->
  EQ (Vee E1) (Vee E2) /\
  (forall X : Ens, IN X (Vee E1) <-> IN X (Vee E2)).
Proof.
  induction E1 as [A f IH].
  intros [B g] [Hfg Hgf].
  assert (H : EQ (Vee (sup A f)) (Vee (sup B g))).
  {
    change (EQ (Union (sup A (fun a => Power (Vee (f a)))))
               (Union (sup B (fun b => Power (Vee (g b)))))).
    apply Union_sound.
    change ((forall a : A, EXType B (fun b => EQ (Power (Vee (f a))) (Power (Vee (g b))))) /\
            (forall b : B, EXType A (fun a => EQ (Power (Vee (f a))) (Power (Vee (g b)))))).
    split.
    - intro a. destruct (Hfg a) as [b Hab].
      exists b. apply Power_sound. exact (proj1 (IH a (g b) Hab)).
    - intro b. destruct (Hgf b) as [a Hab].
      exists a. apply Power_sound. exact (proj1 (IH a (g b) Hab)).
  }
  split; [exact H |].
  intro X. split; intro HX.
  - apply (IN_sound_right X (Vee (sup A f)) (Vee (sup B g))); assumption.
  - apply (IN_sound_right X (Vee (sup B g)) (Vee (sup A f))).
    + apply EQ_sym. exact H.
    + exact HX.
Qed.
