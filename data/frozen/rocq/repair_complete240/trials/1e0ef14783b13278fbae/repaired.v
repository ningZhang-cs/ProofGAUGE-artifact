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

Definition Qmax_raw p q := if Q_le_lt_dec p q then q else p.

Definition Qmax p q :=
  let m := Qmax_raw p q in if Q_le_lt_dec Zero m then m else Zero.

Definition Qmin p q := if Q_le_lt_dec p q then p else q.

Lemma Qle_max_l: forall p q, p <= Qmax p q.
Proof.
 intros p q; unfold Qmax, Qmax_raw.
 destruct (Q_le_lt_dec p q) as [Hpq | Hqp];
 destruct (Q_le_lt_dec Zero _) as [Hz | Hz].
 - exact Hpq.
 - eapply Qle_trans; [exact Hpq | apply Qlt_le_weak; exact Hz].
 - apply Qle_reflexive.
 - apply Qlt_le_weak; exact Hz.
Qed.

Lemma Qle_max_r: forall p q, q <= Qmax p q.
Proof.
 intros p q; unfold Qmax, Qmax_raw.
 destruct (Q_le_lt_dec p q) as [Hpq | Hqp];
 destruct (Q_le_lt_dec Zero _) as [Hz | Hz].
 - apply Qle_reflexive.
 - apply Qlt_le_weak; exact Hz.
 - apply Qlt_le_weak; exact Hqp.
 - eapply Qle_trans; [apply Qlt_le_weak; exact Hqp | apply Qlt_le_weak; exact Hz].
Qed.
