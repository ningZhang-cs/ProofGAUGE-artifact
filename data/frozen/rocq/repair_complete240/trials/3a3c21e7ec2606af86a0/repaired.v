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


(* Store the payload before the sentinel in the inner pair. *)
Definition Couple (E E' : Ens) := Paire (Sing E) (Paire (Sing E') Vide).

Theorem Couple_inj_left :
 forall A A' B B' : Ens, EQ (Couple A A') (Couple B B') -> EQ A B.
Proof.
intros A A' B B' H.
assert (Hleft : IN (Sing A) (Couple B B')).
{ apply (IN_sound_right _ (Couple A A')); [exact H |].
  unfold Couple; apply IN_Paire_left. }
unfold Couple in Hleft.
destruct (Paire_IN _ _ _ Hleft) as [Hab | Hcross].
- now apply EQ_Sing_EQ in Hab.
- assert (Ha : EQ Vide A).
  { apply IN_Sing_EQ.
    apply (IN_sound_right _ (Paire (Sing B') Vide)).
    - apply EQ_sym; exact Hcross.
    - apply IN_Paire_right. }
  assert (Hright : IN (Sing B) (Couple A A')).
  { apply (IN_sound_right _ (Couple B B')).
    - apply EQ_sym; exact H.
    - unfold Couple; apply IN_Paire_left. }
  unfold Couple in Hright.
  destruct (Paire_IN _ _ _ Hright) as [Hba | Hcross']. 
  + apply EQ_sym. now apply EQ_Sing_EQ in Hba.
  + assert (Hb : EQ Vide B).
    { apply IN_Sing_EQ.
      apply (IN_sound_right _ (Paire (Sing A') Vide)).
      - apply EQ_sym; exact Hcross'.
      - apply IN_Paire_right. }
    eapply EQ_tran; [apply EQ_sym; exact Ha | exact Hb].
Qed.
