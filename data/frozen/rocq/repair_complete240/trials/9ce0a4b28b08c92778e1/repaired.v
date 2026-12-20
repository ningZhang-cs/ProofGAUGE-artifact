Require Import Coq.Bool.Bool.

Set Implicit Arguments.
Set Strict Implicit.

(** For backwards compatibility with hint locality attributes. *)
Set Warnings "-unsupported-attributes".

#[global]
Hint Rewrite negb_orb negb_andb negb_involutive if_negb : bool_rw.

Definition gated_negb (enabled a : bool) : bool :=
  if enabled then negb a else a.

Lemma negb_true : forall enabled a,
  gated_negb enabled a = true <-> a = negb enabled.
Proof.
  intros enabled a.
  destruct enabled, a; simpl; split; intros H; congruence.
Qed.
