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

(* The cartesian product and its properties *)

Require Import Sets.
Require Import Axioms.


(* This definition of the ordered pair is slightly different from *)
(* the usual one, since we want it to work in an intuisionistic   *)
(* setting. Works the same, neitherless. The soundness proofs are *)
(* unpleasant.                                                    *)


Definition Couple (E E' : Ens) := Paire (Sing E) (Paire Vide (Sing E')).

Theorem Couple_inj_left :
 forall A B C : Ens, EQ (Couple A C) (Couple B C) <-> EQ A B.
Proof.
 intros A B C; split.
 { intro H.
 assert (H1 : IN (Sing A) (Couple B C)).
 { eapply IN_sound_right; [exact H | apply IN_Paire_left]. }
 assert (H2 : IN (Sing B) (Couple A C)).
 { eapply IN_sound_right; [apply EQ_sym; exact H | apply IN_Paire_left]. }
 unfold Couple in H1, H2.
 destruct (Paire_IN _ _ _ H1) as [HAB | HA].
 - apply EQ_Sing_EQ; exact HAB.
 - destruct (Paire_IN _ _ _ H2) as [HBA | HB].
   + apply EQ_sym, EQ_Sing_EQ; exact HBA.
   + assert (HAv : EQ Vide A).
     { apply IN_Sing_EQ. eapply IN_sound_right.
       - apply EQ_sym; exact HA.
       - apply IN_Paire_left. }
     assert (HBv : EQ Vide B).
     { apply IN_Sing_EQ. eapply IN_sound_right.
       - apply EQ_sym; exact HB.
       - apply IN_Paire_left. }
     eapply EQ_tran; [apply EQ_sym; exact HAv | exact HBv]. }
 { intro H. unfold Couple. apply Paire_sound_left, Sing_sound; exact H. }
Qed.
