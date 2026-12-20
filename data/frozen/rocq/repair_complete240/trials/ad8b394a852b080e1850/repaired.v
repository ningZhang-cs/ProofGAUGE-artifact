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
 forall A A' B B' : Ens, EQ (Couple A A') (Couple B B') -> EQ A B.
unfold Couple in |- *; simpl in |- *.
simple induction 1.
intros HA HB; elim (HA true).
intros x; elim x; simpl in |- *; simple induction 1; intros H3 H4;
 elim (H3 true); simpl in |- *; intros xx; elim xx; 
 simpl in |- *; auto with zfc.
elim (H4 false); simpl in |- *.
simple induction x0; simpl in |- *.
intros.
cut (EQ (Sing B') Vide).
simpl in |- *.
simple induction 1.
intros yy; elim (yy true).
simple induction x1.

apply EQ_tran with A; auto with zfc.

intros; cut (EQ (Sing B') Vide).
simpl in |- *.
simple induction 1.
intros yy; elim (yy true).
simple induction x1.

apply EQ_tran with A; auto with zfc.

intros yy.
elim (HB true); simpl in |- *.
simple induction x0.
change (EQ (Sing A) (Sing B) -> EQ A B) in |- *; intros EE.
apply IN_Sing_EQ.
apply IN_sound_right with (Sing A); auto with zfc.
change (EQ (Paire Vide (Sing A')) (Sing B) -> EQ A B) in |- *.
intros zz.
elimtype F.
apply (not_EQ_Sing_Vide A').
apply EQ_tran with B.
apply IN_Sing_EQ.
apply IN_sound_right with (Paire Vide (Sing A')); auto with zfc.
apply EQ_sym; apply IN_Sing_EQ;
 apply IN_sound_right with (Paire Vide (Sing A')); 
 auto with zfc.

Qed.



Definition right_or_empty (value : option Ens) : Ens :=
  match value with Some v => v | None => Vide end.

Definition Couple_optional (left : Ens) (right : option Ens) : Ens :=
  Couple left (right_or_empty right).

Theorem Couple_inj_right :
 forall A B : Ens, forall r s : option Ens,
 EQ (Couple_optional A r) (Couple_optional B s) ->
 EQ (right_or_empty r) (right_or_empty s).
Proof.
  intros A B r s H.
  unfold Couple_optional in H.
  set (A' := right_or_empty r) in *.
  set (B' := right_or_empty s) in *.
  assert (Hinner : EQ (Paire Vide (Sing A')) (Paire Vide (Sing B'))).
  { assert (Hin : IN (Paire Vide (Sing A')) (Couple B B')).
    { apply IN_sound_right with (Couple A A'); [exact H |].
      unfold Couple; apply IN_Paire_right. }
    unfold Couple in Hin.
    destruct (Paire_IN _ _ _ Hin) as [Hsing | Hpair].
    - assert (Hv : EQ Vide B).
      { apply IN_Sing_EQ.
        apply IN_sound_right with (Paire Vide (Sing A')); [exact Hsing |].
        apply IN_Paire_left. }
      assert (Hs : EQ (Sing A') B).
      { apply IN_Sing_EQ.
        apply IN_sound_right with (Paire Vide (Sing A')); [exact Hsing |].
        apply IN_Paire_right. }
      elimtype F.
      apply (not_EQ_Sing_Vide A').
      eapply EQ_tran; [exact Hs | apply EQ_sym; exact Hv].
    - exact Hpair. }
  assert (Hin : IN (Sing A') (Paire Vide (Sing B'))).
  { apply IN_sound_right with (Paire Vide (Sing A')); [exact Hinner |].
    apply IN_Paire_right. }
  destruct (Paire_IN _ _ _ Hin) as [Hempty | Hsing].
  - elimtype F; exact (not_EQ_Sing_Vide A' Hempty).
  - apply EQ_Sing_EQ; exact Hsing.
Qed.
