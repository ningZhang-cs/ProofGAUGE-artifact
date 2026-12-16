Require Import Coq.Bool.Bool.

Set Implicit Arguments.
Set Strict Implicit.

(** For backwards compatibility with hint locality attributes. *)
Set Warnings "-unsupported-attributes".

#[global]
Hint Rewrite negb_orb negb_andb negb_involutive if_negb : bool_rw.

Inductive signal : Type := Low | High.

Definition signal_negb (a : signal) : signal :=
  match a with
  | Low => High
  | High => Low
  end.

Lemma negb_true : forall a, signal_negb a = High -> a = Low.
Proof.
  destruct a; simpl; intros H; [reflexivity | discriminate].
Qed.
