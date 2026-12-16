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

From QArithSternBrocot Require Export Qpositive_le.
From QArithSternBrocot Require Export Qpositive_plus_mult.

(* These tactics were originally in a different file, but moved here *)

Ltac make_fraction w p q Heq := elim (interp_non_zero w); intros p (q, Heq).

Ltac expand a b c d p q Heq Heq1 Heq2 :=
  elim (construct_correct2' c a b);
   [ intros d; elim (interp_non_zero (Qpositive_c a b c)); intros p (q, Heq);
      rewrite Heq; unfold fst, snd in |- *; intros (Heq1, Heq2)
   | try (simpl in |- *; auto with arith; fail)
   | try (simpl in |- *; auto with arith; fail)
   | auto ].

Theorem Qpositive_le_add :
 forall w w' w'' : Qpositive,
 Qpositive_le w w' ->
 Qpositive_le (Qpositive_plus w w'') (Qpositive_plus w' w'').
intros w w' w''; make_fraction w ipattern:(p) ipattern:(q) ipattern:(Heq);
 make_fraction w' ipattern:(p') ipattern:(q') ipattern:(Heq');
 make_fraction w'' ipattern:(p'') ipattern:(q'') ipattern:(Heq'').
intros H; apply Qpositive_le'_to_Qpositive_le;
 generalize (Qpositive_le_to_Qpositive_le' _ _ H); 
 clear H.
unfold Qpositive_le' in |- *; simpl in |- *.
unfold Qpositive_le', Qpositive_plus in |- *; simpl in |- *; rewrite Heq;
 rewrite Heq'; rewrite Heq''.
expand (S p * S q'' + S p'' * S q) (S q * S q'')
 (S p * S q'' + S p'' * S q + S q * S q'') ipattern:(d) ipattern:(p3) ipattern:(q3)
 ipattern:(Heq3) ipattern:(Heq1) ipattern:(Heq2).
expand (S p' * S q'' + S p'' * S q') (S q' * S q'')
 (S p' * S q'' + S p'' * S q' + S q' * S q'') ipattern:(d') ipattern:(p4)
 ipattern:(q4) ipattern:(Heq4) ipattern:(Heq5) ipattern:(Heq6).
intros Hle; apply Nat.mul_le_mono_pos_l with (S d); auto with arith; rewrite (Nat.mul_comm (S p3));
 repeat rewrite (Nat.mul_comm (S d)); repeat rewrite <- Nat.mul_assoc.
rewrite <- Heq1; rewrite <- Heq2.
apply Nat.mul_le_mono_pos_l with (S d'); auto with arith; repeat rewrite Nat.mul_assoc;
 repeat rewrite (Nat.mul_comm (S d')).
rewrite <- Heq5; rewrite <- Heq6.
rewrite Nat.mul_add_distr_l; repeat rewrite Nat.mul_add_distr_r.
match goal with
|  |- (_ + ?X1 <= _ + ?X2) =>
    replace X1 with X2; [ try apply Nat.add_le_mono_r | ring ]
end.
repeat rewrite <- (Nat.mul_comm (S q'')); repeat rewrite <- Nat.mul_assoc.
apply (fun m n p : nat => Nat.mul_le_mono_l p n m).
rewrite Nat.mul_assoc; rewrite <- (Nat.mul_comm (S q'')); rewrite <- Nat.mul_assoc;
 apply (fun m n p : nat => Nat.mul_le_mono_l p n m).
rewrite (Nat.mul_comm (S q')); exact Hle.
Qed.
 
Require Import Lia.

Definition nonnegative := option Qpositive.
Definition nonnegative_le (a b : nonnegative) : Prop :=
  match a, b with
  | None, _ => True
  | Some _, None => False
  | Some x, Some y => Qpositive_le x y
  end.
Definition nonnegative_mult (a b : nonnegative) : nonnegative :=
  match a, b with
  | Some x, Some y => Some (Qpositive_mult x y)
  | _, _ => None
  end.

Theorem Qpositive_le_mult :
 forall a b factor : nonnegative,
 nonnegative_le a b ->
 nonnegative_le (nonnegative_mult a factor) (nonnegative_mult b factor).
Proof.
intros w w' w'' H.
destruct w as [w|], w' as [w'|], w'' as [w''|];
  simpl in *; try contradiction; try exact I.
make_fraction w ipattern:(p) ipattern:(q) ipattern:(Heq).
make_fraction w' ipattern:(p') ipattern:(q') ipattern:(Heq').
make_fraction w'' ipattern:(p'') ipattern:(q'') ipattern:(Heq'').
apply Qpositive_le'_to_Qpositive_le.
generalize (Qpositive_le_to_Qpositive_le' _ _ H).
unfold Qpositive_le' in |- *; simpl in |- *.
unfold Qpositive_le', Qpositive_mult in |- *; simpl in |- *; rewrite Heq, Heq', Heq''.
expand (S p * S p'') (S q * S q'')
 (S p * S p'' + S q * S q'') ipattern:(d) ipattern:(p3) ipattern:(q3)
 ipattern:(Heq3) ipattern:(Heq1) ipattern:(Heq2).
expand (S p' * S p'') (S q' * S q'')
 (S p' * S p'' + S q' * S q'') ipattern:(d') ipattern:(p4) ipattern:(q4)
 ipattern:(Heq4) ipattern:(Heq5) ipattern:(Heq6).
intros Hle.
apply Nat.mul_le_mono_pos_l with (S d); auto with arith.
rewrite (Nat.mul_comm (S p3)); repeat rewrite (Nat.mul_comm (S d)); repeat rewrite <- Nat.mul_assoc.
rewrite <- Heq1, <- Heq2.
apply Nat.mul_le_mono_pos_l with (S d'); auto with arith.
repeat rewrite Nat.mul_assoc; repeat rewrite (Nat.mul_comm (S d')).
rewrite <- Heq5, <- Heq6.
replace (S q' * S q'' * S p * S p'') with ((S p'' * S q'') * (S p * S q')) by ring.
replace (S p' * S p'' * S q * S q'') with ((S p'' * S q'') * (S p' * S q)) by ring.
apply Nat.mul_le_mono_l; exact Hle.
Qed.
