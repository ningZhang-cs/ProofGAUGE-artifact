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
  assert (Hvee : forall E1 E2 : Ens, EQ E1 E2 -> EQ (Vee E1) (Vee E2)).
  { induction E1 as [A f IH].
    intros [B g] H.
    simpl in H.
    change (EQ (Union (sup A (fun a => Power (Vee (f a)))))
               (Union (sup B (fun b => Power (Vee (g b)))))).
    apply Union_sound.
    simpl.
    destruct H as [H1 H2].
    split.
    - intro a. destruct (H1 a) as [b Hab].
      exists b. apply Power_sound. apply IH. exact Hab.
    - intro b. destruct (H2 b) as [a Hab].
      exists a. apply Power_sound. apply IH. exact Hab.
  }
  intros E1 E2 H.
  pose proof (Hvee E1 E2 H) as HV.
  split; [exact HV |].
  intro X; split; intro HX.
  - eapply IN_sound_right; eauto.
  - eapply IN_sound_right; [apply EQ_sym; exact HV | exact HX].
Qed.
