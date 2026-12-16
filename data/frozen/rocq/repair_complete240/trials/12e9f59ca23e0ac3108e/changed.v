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

From QArithSternBrocot Require Export Qpositive.
 
Definition Qpositive_plus (w w' : Qpositive) : Qpositive :=
  let (p, q) := Qpositive_i w in
  let (p', q') := Qpositive_i w' in
  Qpositive_c (p * q' + p' * q) (q * q') (p * q' + p' * q + q * q').

Theorem Qpositive_plus_1 : forall w : Qpositive, Qpositive_plus One w = nR w.
intros w; elim (interp_non_zero w); intros p Hex; elim Hex; intros q Heq.
unfold Qpositive_plus in |- *.
replace (Qpositive_i One) with (1, 1).
rewrite Heq.
rewrite Nat.mul_1_r; rewrite Nat.mul_1_l.
rewrite (Nat.add_comm (S q)).
replace (S p + S q + S q) with (S (p + S q + S q)).
rewrite (Qpositive_c_unfold1 p q).
rewrite (construct_correct w); auto with *.
auto.
auto.
auto.
Qed.
 
Theorem Qpositive_plus_sym :
 forall w w' : Qpositive, Qpositive_plus w w' = Qpositive_plus w' w.
intros w w'; elim (interp_non_zero w); intros p Hex; elim Hex; intros q Heq;
 clear Hex.
elim (interp_non_zero w'); intros p' Hex; elim Hex; intros q' Heq'; clear Hex.
unfold Qpositive_plus in |- *.
rewrite Heq; rewrite Heq'.
repeat rewrite (Nat.mul_comm (S q')).
repeat rewrite (Nat.mul_comm (S p')).
repeat rewrite (Nat.add_comm (S p * S q')).
auto.
Qed.
 
Theorem Qpositive_plus_assoc :
 forall w w' w'' : Qpositive,
 Qpositive_plus (Qpositive_plus w w') w'' =
 Qpositive_plus w (Qpositive_plus w' w'').
intros w w' w''; elim (interp_non_zero w); intros p Hex; elim Hex;
 intros q Heq; clear Hex.
elim (interp_non_zero w'); intros p' Hex; elim Hex; intros q' Heq'; clear Hex.
elim (interp_non_zero w''); intros p'' Hex; elim Hex; intros q'' Heq'';
 clear Hex.
unfold Qpositive_plus in |- *.
rewrite Heq; rewrite Heq'; rewrite Heq''.
elim
 (construct_correct2' (S p * S q' + S p' * S q + S q * S q')
    (S p * S q' + S p' * S q) (S q * S q')).
intros d;
 elim
  (interp_non_zero
     (Qpositive_c (S p * S q' + S p' * S q) (S q * S q')
        (S p * S q' + S p' * S q + S q * S q'))); intros p3 Hex; 
 elim Hex; intros q3 Heq3; rewrite Heq3; clear Hex.
intros (Heq1, Heq2).
elim
 (construct_correct2' (S p' * S q'' + S p'' * S q' + S q' * S q'')
    (S p' * S q'' + S p'' * S q') (S q' * S q'')).
intros d';
 elim
  (interp_non_zero
     (Qpositive_c (S p' * S q'' + S p'' * S q') (S q' * S q'')
        (S p' * S q'' + S p'' * S q' + S q' * S q''))); 
 intros p4 Hex; elim Hex; intros q4 Heq6; rewrite Heq6; 
 clear Hex.
intros (Heq4, Heq5).
apply construct_correct4'.
simpl in |- *; auto with arith.
simpl in |- *; auto with arith.
simpl in |- *; auto with arith.
simpl in |- *; auto with arith.
auto.
auto.
unfold snd, fst in Heq5, Heq1, Heq2, Heq4, Heq5.
apply mult_reg_l with d'.
rewrite Nat.mul_add_distr_r.
rewrite (Nat.mul_comm (S d')).
rewrite Nat.mul_add_distr_r.
repeat rewrite <- Nat.mul_assoc.
rewrite <- Heq5.
rewrite Nat.mul_add_distr_r.
rewrite (Nat.mul_comm (S d')).
rewrite Nat.mul_add_distr_r.
rewrite (Nat.mul_comm (S p * S q4)).
rewrite (Nat.mul_comm (S p4 * S q)).
rewrite (Nat.mul_comm (S p4)).
repeat rewrite <- Nat.mul_assoc.
rewrite <- Heq5.
rewrite <- Heq4.
rewrite (Nat.mul_assoc (S p'')).
rewrite <- (Nat.mul_comm (S q3)).
rewrite <- Nat.mul_assoc.
apply mult_reg_l with d.
repeat rewrite (Nat.mul_comm (S d)); repeat rewrite Nat.mul_add_distr_r;
 repeat rewrite <- (Nat.mul_comm (S d)); repeat rewrite (Nat.mul_assoc (S d));
 repeat rewrite (Nat.mul_comm (S d)); rewrite <- Heq1; 
 rewrite <- Heq2.
ring.
simpl in |- *; auto with arith.
simpl in |- *; auto with arith.
auto.
simpl in |- *; auto with arith.
simpl in |- *; auto with arith.
auto.
Qed.
 
Definition Qpositive_mult (w w' : Qpositive) :=
  match Qpositive_i w with
  | (p, q) =>
      match Qpositive_i w' with
      | (p', q') => Qpositive_c (p * p') (q * q') (p * p' + q * q')
      end
  end.
 
Theorem Qpositive_mult_One : forall w : Qpositive, Qpositive_mult One w = w.
intros w; elim (interp_non_zero w); intros p Hex; elim Hex; intros q Heq.
unfold Qpositive_mult in |- *.
replace (Qpositive_i One) with (1, 1).
rewrite Heq.
repeat rewrite Nat.mul_1_l.
apply construct_correct; auto with *.
simpl in |- *; auto.
Qed.
 
Theorem Qpositive_mult_sym :
 forall w w' : Qpositive, Qpositive_mult w w' = Qpositive_mult w' w.
intros w w'.
elim (interp_non_zero w); intros p Hex; elim Hex; intros q Heq; clear Hex.
elim (interp_non_zero w'); intros p' Hex; elim Hex; intros q' Heq'; clear Hex.
unfold Qpositive_mult in |- *; rewrite Heq; rewrite Heq';
 repeat rewrite <- (Nat.mul_comm (S p)); repeat rewrite <- (Nat.mul_comm (S q));
 auto.
Qed.
 
From Coq Require Import List.
Import ListNotations.

Record Qpositive_factors := {
  factors_head : Qpositive;
  factors_tail : list Qpositive
}.

Definition Qpositive_factors_mult (a b : Qpositive_factors) : Qpositive_factors :=
  {| factors_head := factors_head a;
     factors_tail := factors_tail a ++ factors_head b :: factors_tail b |}.

Definition Qpositive_factors_value (a : Qpositive_factors) : Qpositive :=
  fold_left Qpositive_mult (factors_tail a) (factors_head a).

Theorem Qpositive_mult_assoc :
 forall a b c : Qpositive_factors,
 Qpositive_factors_mult (Qpositive_factors_mult a b) c =
 Qpositive_factors_mult a (Qpositive_factors_mult b c).
Proof.
intros w w' w''.
destruct (interp_non_zero w) as [p [q H]].
destruct (interp_non_zero w') as [p' [q' H']].
destruct (interp_non_zero w'') as [p'' [q'' H'']].
unfold Qpositive_mult; rewrite H, H', H''.
destruct (interp_non_zero (Qpositive_c (S p * S p') (S q * S q')
  (S p * S p' + S q * S q'))) as [a [b Hab]].
destruct (interp_non_zero (Qpositive_c (S p' * S p'') (S q' * S q'')
  (S p' * S p'' + S q' * S q''))) as [c [d Hcd]].
pose proof (construct_correct2' (S p * S p' + S q * S q')
  (S p * S p') (S q * S q')) as E.
pose proof (construct_correct2' (S p' * S p'' + S q' * S q'')
  (S p' * S p'') (S q' * S q'')) as F.
assert (Hp : 1 <= S p * S p') by (simpl; auto with arith).
assert (Hq : 1 <= S q * S q') by (simpl; auto with arith).
assert (Hp' : 1 <= S p' * S p'') by (simpl; auto with arith).
assert (Hq' : 1 <= S q' * S q'') by (simpl; auto with arith).
specialize (E Hp Hq (Nat.le_refl _)).
specialize (F Hp' Hq' (Nat.le_refl _)).
rewrite Hab in E; rewrite Hcd in F; simpl in E, F.
destruct E as [k [E1 E2]].
destruct F as [l [F1 F2]].
change (S p * S p' = S a * S k) in E1.
change (S q * S q' = S b * S k) in E2.
change (S p' * S p'' = S c * S l) in F1.
change (S q' * S q'' = S d * S l) in F2.
rewrite Hab, Hcd.
apply construct_correct4'; try (simpl; auto with arith).
apply mult_reg_l with k.
apply mult_reg_l with l.
change (S l * (S k * (S a * S p'' * (S q * S d))) =
        S l * (S k * (S p * S c * (S b * S q'')))).
replace (S l * (S k * (S a * S p'' * (S q * S d))))
  with ((S a * S k) * (S d * S l) * (S p'' * S q)) by ring.
replace (S l * (S k * (S p * S c * (S b * S q''))))
  with ((S b * S k) * (S c * S l) * (S p * S q'')) by ring.
rewrite <- E1, <- E2, <- F1, <- F2.
ring.
Qed.
