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

From Coq Require Import FunInd.
From QArithSternBrocot Require Export Qhomographic.

Functional Scheme fraction_encoding_ind := 
  Induction for fraction_encoding Sort Prop.

Lemma fraction_encoding_equal :
 forall (m n : Z) (Hn1 Hn2 : n <> 0%Z),
 fraction_encoding m n Hn1 = fraction_encoding m n Hn2.
Proof.
 intros m n Hn1.
 unfold fraction_encoding at 2; fold fraction_encoding. 
 functional induction (fraction_encoding m n Hn1); intros Hn2.
 - rewrite e; f_equal; apply positive_fraction_encoding_equal.
 - rewrite e; f_equal; apply positive_fraction_encoding_equal.
 - rewrite e0; trivial.
Defined.


Ltac Rewrite_eq_ :=
  repeat
   match goal with
   | id1:(_ = left _ _) |- _ => rewrite id1; clear id1
   | id1:(_ = right _ _) |- _ => rewrite id1; clear id1
   | id1:(_ = inleft _ _) |- _ =>
       rewrite id1; clear id1
   | id1:(_ = inright _ _) |- _ => rewrite id1; clear id1
   end.



Ltac Clear_eq_ :=
  repeat
   match goal with
   | id1:(_ = left _ _) |- _ => clear id1
   | id1:(_ = right _ _) |- _ => clear id1
   | id1:(_ = inleft _ _) |- _ => clear id1
   | id1:(_ = inright _ _) |- _ => clear id1
   end.

               
Ltac Sign_mismatch :=
  Clear_eq_;
   match goal with
   | id1:(?X1 = 1%Z),id2:(?X1 = 0%Z) |- _ =>
       rewrite id2 in id1; discriminate id1
   | id1:(?X1 = 0%Z),id2:(?X1 = 1%Z) |- _ =>
       rewrite id2 in id1; discriminate id1
   | id1:(?X1 = (-1)%Z),id2:(?X1 = 0%Z) |- _ =>
       rewrite id2 in id1; discriminate id1
   | id1:(?X1 = 0%Z),id2:(?X1 = (-1)%Z) |- _ =>
       rewrite id2 in id1; discriminate id1
   | id1:(?X1 = 1%Z),id2:(?X1 = (-1)%Z) |- _ =>
       rewrite id2 in id1; discriminate id1
   | id1:(?X1 = (-1)%Z),id2:(?X1 = 1%Z) |- _ =>
       rewrite id2 in id1; discriminate id1
   end.


Functional Scheme Qhomographic_Qpositive_to_Q_ind := 
  Induction for Qhomographic_Qpositive_to_Q Sort Prop.

Lemma Qhomographic_Qpositive_to_Q_0 :
 forall (a b c d : Z) (p : Qpositive)
   (H_Qhomographic_sg_denom_nonzero : Qhomographic_sg_denom_nonzero c d p)
   (Hc : c <> 0%Z),
 (a * d)%Z = (b * c)%Z ->
 d = 0%Z ->
 Qhomographic_Qpositive_to_Q a b c d p H_Qhomographic_sg_denom_nonzero =
 fraction_encoding a c Hc. 
Proof.
 intros a b c d p H_Qhomographic_sg_denom_nonzero.
 functional induction ( Qhomographic_Qpositive_to_Q a b c d p H_Qhomographic_sg_denom_nonzero);
   intros;
     try solve [ Falsum ]; unfold Qhomographic_Qpositive_to_Q in |- *.
 apply fraction_encoding_equal.
 apply fraction_encoding_equal.
Defined.



Lemma Qhomographic_Qpositive_to_Q_1 :
 forall (a b c d : Z) (p : Qpositive)
   (H_Qhomographic_sg_denom_nonzero : Qhomographic_sg_denom_nonzero c d p)
   (Hd : d <> 0%Z),
 (a * d)%Z = (b * c)%Z ->
 Qhomographic_Qpositive_to_Q a b c d p H_Qhomographic_sg_denom_nonzero =
 fraction_encoding b d Hd. 
Proof.
  intros a b c d p H_Qhomographic_sg_denom_nonzero.
  functional induction (Qhomographic_Qpositive_to_Q a b c d p H_Qhomographic_sg_denom_nonzero);intros;
    try solve [ Falsum ]; unfold Qhomographic_Qpositive_to_Q in |- *.
      apply fraction_encoding_equal.
Defined.


Lemma Qhomographic_Qpositive_to_Q_2 :
 forall (a b c d : Z) (p : Qpositive)
   (H_Qhomographic_sg_denom_nonzero : Qhomographic_sg_denom_nonzero c d p),
 (a * d)%Z <> (b * c)%Z ->
 h_sign a b c d p H_Qhomographic_sg_denom_nonzero = 0%Z ->
 Qhomographic_Qpositive_to_Q a b c d p H_Qhomographic_sg_denom_nonzero = Zero.
Proof.
 intros a b c d p H_Qhomographic_sg_denom_nonzero.
 functional induction (Qhomographic_Qpositive_to_Q a b c d p H_Qhomographic_sg_denom_nonzero);intros;
   try solve [Falsum|Sign_mismatch];
   reflexivity.
Qed.


(** This tactic solves the goal by contradiction, if in the hypothesis there are two terms `a<c` and `c<=a` *)
Ltac Order_mismatch :=
  Clear_eq_;
   match goal with
   | id1:(?X1 < ?X2)%Z,id2:(?X2 <= ?X1)%Z |- _ =>
       match goal with
       | id1:(?X1 < ?X2)%Z,id2:(?X2 <= ?X1)%Z |- _ =>
           first [ apply False_ind | apply False_rec ]; apply (Z.lt_irrefl X1);
            apply Z.lt_le_trans with X2; assumption
       end
   | id2:(?X1 <= ?X2)%Z,id1:(?X2 < ?X1)%Z |- _ =>
       match goal with
       | id1:(?X1 < ?X2)%Z,id2:(?X2 <= ?X1)%Z |- _ =>
           first [ apply False_ind | apply False_rec ]; apply (Z.lt_irrefl X1);
            apply Z.lt_le_trans with X2; assumption
       end
   end. 

Lemma Qhomographic_Qpositive_to_Q_3 :
 forall (a b c d : Z) (p : Qpositive)
   (H_Qhomographic_sg_denom_nonzero : Qhomographic_sg_denom_nonzero c d p),
 (a * d)%Z <> (b * c)%Z ->
 h_sign a b c d p H_Qhomographic_sg_denom_nonzero = 1%Z ->
 forall
   hyp_homographicAcc : homographicAcc
                          (new_a a b c d p H_Qhomographic_sg_denom_nonzero)
                          (new_b a b c d p H_Qhomographic_sg_denom_nonzero)
                          (new_c a b c d p H_Qhomographic_sg_denom_nonzero)
                          (new_d a b c d p H_Qhomographic_sg_denom_nonzero)
                          (new_p a b c d p H_Qhomographic_sg_denom_nonzero),
 (0 <
  Z.sgn
    (new_a a b c d p H_Qhomographic_sg_denom_nonzero +
     new_b a b c d p H_Qhomographic_sg_denom_nonzero))%Z ->
 Qhomographic_Qpositive_to_Q a b c d p H_Qhomographic_sg_denom_nonzero =
 Qpos
   (Qhomographic_Qpositive_to_Qpositive
      (new_a a b c d p H_Qhomographic_sg_denom_nonzero)
      (new_b a b c d p H_Qhomographic_sg_denom_nonzero)
      (new_c a b c d p H_Qhomographic_sg_denom_nonzero)
      (new_d a b c d p H_Qhomographic_sg_denom_nonzero)
      (new_p a b c d p H_Qhomographic_sg_denom_nonzero) hyp_homographicAcc).
Proof.
 intros a b c d p H_Qhomographic_sg_denom_nonzero.
 functional induction (Qhomographic_Qpositive_to_Q a b c d p H_Qhomographic_sg_denom_nonzero);intros; 
             try solve [ Falsum | Sign_mismatch | Order_mismatch ];
             unfold Qhomographic_Qpositive_to_Q in |- *; 
             apply f_equal with Qpositive;
             apply Qhomographic_Qpositive_to_Qpositive_equal.
Qed.


Lemma Qhomographic_Qpositive_to_Q_4 :
 forall (a b c d : Z) (p : Qpositive)
   (H_Qhomographic_sg_denom_nonzero : Qhomographic_sg_denom_nonzero c d p),
 (a * d)%Z <> (b * c)%Z ->
 h_sign a b c d p H_Qhomographic_sg_denom_nonzero = 1%Z ->
 forall
   hyp_homographicAcc : homographicAcc
                          (- new_a a b c d p H_Qhomographic_sg_denom_nonzero)
                          (- new_b a b c d p H_Qhomographic_sg_denom_nonzero)
                          (- new_c a b c d p H_Qhomographic_sg_denom_nonzero)
                          (- new_d a b c d p H_Qhomographic_sg_denom_nonzero)
                          (new_p a b c d p H_Qhomographic_sg_denom_nonzero),
 (Z.sgn
    (new_a a b c d p H_Qhomographic_sg_denom_nonzero +
     new_b a b c d p H_Qhomographic_sg_denom_nonzero) <= 0)%Z ->
 Qhomographic_Qpositive_to_Q a b c d p H_Qhomographic_sg_denom_nonzero =
 Qpos
   (Qhomographic_Qpositive_to_Qpositive
      (- new_a a b c d p H_Qhomographic_sg_denom_nonzero)
      (- new_b a b c d p H_Qhomographic_sg_denom_nonzero)
      (- new_c a b c d p H_Qhomographic_sg_denom_nonzero)
      (- new_d a b c d p H_Qhomographic_sg_denom_nonzero)
      (new_p a b c d p H_Qhomographic_sg_denom_nonzero) hyp_homographicAcc).
Proof.
 intros a b c d p H_Qhomographic_sg_denom_nonzero.
 functional induction 
   (Qhomographic_Qpositive_to_Q a b c d p H_Qhomographic_sg_denom_nonzero);intros;
   try solve [ Falsum | Sign_mismatch | Order_mismatch ];
     unfold Qhomographic_Qpositive_to_Q in |- *; 
       apply f_equal with Qpositive;
         apply Qhomographic_Qpositive_to_Qpositive_equal.
Qed.


Lemma Qhomographic_Qpositive_to_Q_5 :
 forall (a b c d : Z) (p : Qpositive)
   (H_Qhomographic_sg_denom_nonzero : Qhomographic_sg_denom_nonzero c d p),
 (a * d)%Z <> (b * c)%Z ->
 h_sign a b c d p H_Qhomographic_sg_denom_nonzero = (-1)%Z ->
 forall
   hyp_homographicAcc : homographicAcc
                          (- new_a a b c d p H_Qhomographic_sg_denom_nonzero)
                          (- new_b a b c d p H_Qhomographic_sg_denom_nonzero)
                          (new_c a b c d p H_Qhomographic_sg_denom_nonzero)
                          (new_d a b c d p H_Qhomographic_sg_denom_nonzero)
                          (new_p a b c d p H_Qhomographic_sg_denom_nonzero),
 (Z.sgn
    (new_a a b c d p H_Qhomographic_sg_denom_nonzero +
     new_b a b c d p H_Qhomographic_sg_denom_nonzero) < 0)%Z ->
 Qhomographic_Qpositive_to_Q a b c d p H_Qhomographic_sg_denom_nonzero =
 Qneg
   (Qhomographic_Qpositive_to_Qpositive
      (- new_a a b c d p H_Qhomographic_sg_denom_nonzero)
      (- new_b a b c d p H_Qhomographic_sg_denom_nonzero)
      (new_c a b c d p H_Qhomographic_sg_denom_nonzero)
      (new_d a b c d p H_Qhomographic_sg_denom_nonzero)
      (new_p a b c d p H_Qhomographic_sg_denom_nonzero) hyp_homographicAcc).
Proof.
 intros a b c d p H_Qhomographic_sg_denom_nonzero.
 functional induction 
   (Qhomographic_Qpositive_to_Q a b c d p H_Qhomographic_sg_denom_nonzero); 
   intros;
     try solve [ Falsum | Sign_mismatch | Order_mismatch ];
        (unfold Qhomographic_Qpositive_to_Q in |- *; 
         apply f_equal with Qpositive;
           apply Qhomographic_Qpositive_to_Qpositive_equal).
Qed.

Lemma Qhomographic_Qpositive_to_Q_6 :
 forall (a b c d : Z) (p : Qpositive)
   (H_Qhomographic_sg_denom_nonzero : Qhomographic_sg_denom_nonzero c d p),
 (a * d)%Z <> (b * c)%Z ->
 h_sign a b c d p H_Qhomographic_sg_denom_nonzero = (-1)%Z ->
 forall
   hyp_homographicAcc : homographicAcc
                          (new_a a b c d p H_Qhomographic_sg_denom_nonzero)
                          (new_b a b c d p H_Qhomographic_sg_denom_nonzero)
                          (- new_c a b c d p H_Qhomographic_sg_denom_nonzero)
                          (- new_d a b c d p H_Qhomographic_sg_denom_nonzero)
                          (new_p a b c d p H_Qhomographic_sg_denom_nonzero),
 (0 <=
  Z.sgn
    (new_a a b c d p H_Qhomographic_sg_denom_nonzero +
     new_b a b c d p H_Qhomographic_sg_denom_nonzero))%Z ->
 Qhomographic_Qpositive_to_Q a b c d p H_Qhomographic_sg_denom_nonzero =
 Qneg
   (Qhomographic_Qpositive_to_Qpositive
      (new_a a b c d p H_Qhomographic_sg_denom_nonzero)
      (new_b a b c d p H_Qhomographic_sg_denom_nonzero)
      (- new_c a b c d p H_Qhomographic_sg_denom_nonzero)
      (- new_d a b c d p H_Qhomographic_sg_denom_nonzero)
      (new_p a b c d p H_Qhomographic_sg_denom_nonzero) hyp_homographicAcc).
Proof.
 intros a b c d p H_Qhomographic_sg_denom_nonzero.
 functional induction 
   (Qhomographic_Qpositive_to_Q a b c d p H_Qhomographic_sg_denom_nonzero);intros;
             try solve [ Falsum | Sign_mismatch | Order_mismatch ];
             unfold Qhomographic_Qpositive_to_Q in |- *; 
             apply f_equal with Qpositive;
             apply Qhomographic_Qpositive_to_Qpositive_equal.
Qed.


Inductive sign_class : Type :=
| SignZero | SignPositive | SignNegative.

Definition sign_class_of_Z (z : Z) : sign_class :=
  if Z.eq_dec z 0 then SignZero
  else if Z.eq_dec z 1 then SignPositive else SignNegative.

Definition sign_class_to_Z (s : sign_class) : Z :=
  match s with
  | SignZero => 0%Z
  | SignPositive => 1%Z
  | SignNegative => (-1)%Z
  end.

Definition h_sign_class (a b c d : Z) (p : Qpositive)
  (H : Qhomographic_sg_denom_nonzero c d p) : sign_class :=
  sign_class_of_Z (h_sign a b c d p H).

Lemma h_sign_equal :
 forall (a b c d : Z) (p : Qpositive)
   (H1 H2 : Qhomographic_sg_denom_nonzero c d p),
 h_sign_class a b c d p H1 = h_sign_class a b c d p H2 /\
 sign_class_to_Z (h_sign_class a b c d p H1) = h_sign a b c d p H1.
Proof.
 intros a b c d p H1 H2.
 split.
 - unfold h_sign_class, h_sign.
   rewrite (Qhomographic_sign_equal a b c d p H1 H2).
   reflexivity.
 - unfold h_sign_class.
   destruct (sg_sign_dec a b c d p H1) as [[H | H] | H];
     rewrite H; reflexivity.
Qed.
