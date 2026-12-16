(************************************************************************)
(* Copyright 2006 Milad Niqui                                           *)
(* This file is distributed under the terms of the                      *)
(* GNU Lesser General Public License Version 2.1                        *)
(* A copy of the license can be found at                                *)
(*                  <http://www.gnu.org/licenses/lgpl-2.1.html>         *)
(************************************************************************)

From QArithSternBrocot Require Export Qsyntax.
From QArithSternBrocot Require Export Field_Theory_Q.
From QArithSternBrocot Require Export Q_ordered_field_properties.

Definition Qmax p q := if Q_le_lt_dec p q then q else p.

Definition Qmin p q := if Q_le_lt_dec p q then p else q.

Lemma Qle_max_l: forall p q, p <= Qmax p q.
Proof.
 intros p q; unfold Qmax; destruct (Q_le_lt_dec p q); simpl; trivial.
Qed.

Definition Qmax_optional (p : option Q) (q : Q) : Q :=
  match p with
  | Some value => Qmax value q
  | None => q
  end.

Lemma Qle_max_r: forall p q, q <= Qmax_optional p q.
Proof.
 intros [p|] q; simpl.
 - unfold Qmax; destruct (Q_le_lt_dec p q).
   + apply Qle_reflexive.
   + apply Qlt_le_weak; assumption.
 - apply Qle_reflexive.
Qed.
