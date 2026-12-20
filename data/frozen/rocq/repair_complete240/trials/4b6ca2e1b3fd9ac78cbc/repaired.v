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

From Coq Require Import ZArithRing Lia.
From QArithSternBrocot Require Export Qhomographic_sign.
From QArithSternBrocot Require Export Qquadratic_sign.
From QArithSternBrocot Require Export Qhomographic_sign_properties.

Definition same_ratio (a b c d e f g h : Z) :=
  (a * f)%Z = (b * e)%Z /\
  (b * g)%Z = (c * f)%Z /\
  (c * h)%Z = (d * g)%Z /\
  (a * g)%Z = (c * e)%Z /\ (a * h)%Z = (d * e)%Z /\ (b * h)%Z = (d * f)%Z.

Lemma same_ratio_dec_inf :
 forall a b c d e f g h : Z,
 {same_ratio a b c d e f g h} + {~ same_ratio a b c d e f g h}.
Proof. 
 intros.
 case (Z.eq_dec (a * f) (b * e));
  [ case (Z.eq_dec (b * g) (c * f));
     [ case (Z.eq_dec (c * h) (d * g));
        [ case (Z.eq_dec (a * g) (c * e));
           [ case (Z.eq_dec (a * h) (d * e));
              [ case (Z.eq_dec (b * h) (d * f));
                 [ left; repeat split; assumption | idtac ]
              | idtac ]
           | idtac ]
        | idtac ]
     | idtac ]
  | idtac ]; intro H'; try intros; right;
  intros (Hafbe, (Hbgcf, (Hchgd, (Hagce, (Hahde, Hbhdf))))); 
  apply H'; assumption.
Qed.

Lemma Qquadratic_sign_tuple_equal :
 forall (l1 a1 b1 c1 d1 e1 f1 g1 h1 : Z) (x1 y1 : Qpositive)
   (l2 a2 b2 c2 d2 e2 f2 g2 h2 : Z) (x2 y2 : Qpositive),
 (l1, (a1, (b1, (c1, d1)), (e1, (f1, (g1, h1))), (x1, y1))) =
 (l2, (a2, (b2, (c2, d2)), (e2, (f2, (g2, h2))), (x2, y2))) ->
 l1 = l2 /\
 (a1 = a2 /\
  b1 = b2 /\ c1 = c2 /\ d1 = d2 /\ e1 = e2 /\ f1 = f2 /\ g1 = g2 /\ h1 = h2) /\
 x1 = x2 /\ y1 = y2.
Proof.
 intros.
 inversion H; (repeat split; reflexivity).
Qed.

(* Proof by case analysis: 81 cases in 6 line :-) *)

Lemma outside_square_1 :
 forall a b c d : Z, (2 < outside_square a b c d)%Z -> (0 < a + b + c + d)%Z.
Proof.
intros [| pa| pa] [| pb| pb] [| pc| pc] [| pd| pd];
            repeat rewrite Zplus_0_r; repeat rewrite Zplus_0_l; 
            intro H; first [ discriminate H | repeat constructor ].
Qed.

Lemma outside_square_2 :
 forall a b c d : Z, (outside_square a b c d < -2)%Z -> (a + b + c + d < 0)%Z.
Proof.
intros [| pa| pa] [| pb| pb] [| pc| pc] [| pd| pd];
            repeat rewrite Zplus_0_r; repeat rewrite Zplus_0_l; 
            intro H; first [ discriminate H | repeat constructor ].
Qed.

Lemma outside_square_3 :
 forall a b c d : Z, (2 < outside_square a b c d)%Z -> (0 <= a)%Z.
Proof.
intros [| pa| pa] [| pb| pb] [| pc| pc] [| pd| pd];
            repeat rewrite Zplus_0_r; repeat rewrite Zplus_0_l; 
            intro H; first
            [ intro H_discriminate_me; discriminate H_discriminate_me
            | discriminate H
            | repeat constructor
            | apply Zero_le_Qpos ].
Qed.

Lemma outside_square_4 :
 forall a b c d : Z, (2 < outside_square a b c d)%Z -> (0 <= b)%Z.
Proof.
intros [| pa| pa] [| pb| pb] [| pc| pc] [| pd| pd];
            repeat rewrite Zplus_0_r; repeat rewrite Zplus_0_l; 
            intro H; first
            [ intro H_discriminate_me; discriminate H_discriminate_me
            | discriminate H
            | repeat constructor
            | apply Zero_le_Qpos ].
Qed.

Lemma outside_square_5 :
 forall a b c d : Z, (2 < outside_square a b c d)%Z -> (0 <= c)%Z.
Proof.
intros [| pa| pa] [| pb| pb] [| pc| pc] [| pd| pd];
            repeat rewrite Zplus_0_r; repeat rewrite Zplus_0_l; 
            intro H; first
            [ intro H_discriminate_me; discriminate H_discriminate_me
            | discriminate H
            | repeat constructor
            | apply Zero_le_Qpos ].
Qed.

Lemma outside_square_6 :
 forall a b c d : Z, (2 < outside_square a b c d)%Z -> (0 <= d)%Z.
Proof.
intros [| pa| pa] [| pb| pb] [| pc| pc] [| pd| pd];
            repeat rewrite Zplus_0_r; repeat rewrite Zplus_0_l; 
            intro H; first
            [ intro H_discriminate_me; discriminate H_discriminate_me
            | discriminate H
            | repeat constructor
            | apply Zero_le_Qpos ].
Qed.

Lemma outside_square_7 :
 forall a b c d : Z, (outside_square a b c d < -2)%Z -> (a <= 0)%Z.
Proof.
intros [| pa| pa] [| pb| pb] [| pc| pc] [| pd| pd];
            repeat rewrite Zplus_0_r; repeat rewrite Zplus_0_l; 
            intro H; first
            [ intro H_discriminate_me; discriminate H_discriminate_me
            | discriminate H
            | repeat constructor
            | apply Zero_le_Qpos ].
Qed.

Lemma outside_square_8 :
 forall a b c d : Z, (outside_square a b c d < -2)%Z -> (b <= 0)%Z.
Proof.
intros [| pa| pa] [| pb| pb] [| pc| pc] [| pd| pd];
            repeat rewrite Zplus_0_r; repeat rewrite Zplus_0_l; 
            intro H; first
            [ intro H_discriminate_me; discriminate H_discriminate_me
            | discriminate H
            | repeat constructor
            | apply Zero_le_Qpos ].
Qed.

Lemma outside_square_9 :
 forall a b c d : Z, (outside_square a b c d < -2)%Z -> (c <= 0)%Z.
Proof.
intros [| pa| pa] [| pb| pb] [| pc| pc] [| pd| pd];
            repeat rewrite Zplus_0_r; repeat rewrite Zplus_0_l; 
            intro H; first
            [ intro H_discriminate_me; discriminate H_discriminate_me
            | discriminate H
            | repeat constructor
            | apply Zero_le_Qpos ].
Qed.

Lemma outside_square_10 :
 forall a b c d : Z, (outside_square a b c d < -2)%Z -> (d <= 0)%Z.
Proof.
intros [| pa| pa] [| pb| pb] [| pc| pc] [| pd| pd];
            repeat rewrite Zplus_0_r; repeat rewrite Zplus_0_l; 
            intro H; first
            [ intro H_discriminate_me; discriminate H_discriminate_me
            | discriminate H
            | repeat constructor
            | apply Zero_le_Qpos ].
Qed.

Definition inside_square_1_classify (o1 o2 : Z) : option bool :=
 if (Z.ltb 2 o1 && Z.ltb 2 o2)%bool then Some true
 else if (Z.ltb o1 (-2) && Z.ltb o2 (-2))%bool then Some false
 else None.

Lemma inside_square_1_inf :
 forall o1 o2 : Z,
 (inside_square_1_classify o1 o2 = Some true <-> (2 < o1 /\ 2 < o2)%Z) /\
 (inside_square_1_classify o1 o2 = Some false <-> (o1 < -2 /\ o2 < -2)%Z) /\
 (inside_square_1_classify o1 o2 = None <-> ~ inside_square_1 o1 o2).
Proof.
 intros o1 o2.
 unfold inside_square_1_classify, inside_square_1.
 destruct (Z.ltb 2 o1) eqn:H1;
 destruct (Z.ltb 2 o2) eqn:H2;
 destruct (Z.ltb o1 (-2)) eqn:H3;
 destruct (Z.ltb o2 (-2)) eqn:H4;
 repeat match goal with
 | H : Z.ltb _ _ = true |- _ => apply Z.ltb_lt in H
 | H : Z.ltb _ _ = false |- _ => apply Z.ltb_ge in H
 end;
 simpl; intuition (try discriminate; lia).
Qed.
