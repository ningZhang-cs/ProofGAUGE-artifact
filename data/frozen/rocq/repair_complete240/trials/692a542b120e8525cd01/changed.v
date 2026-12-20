Require Import Coq.Bool.Bool.

Set Implicit Arguments.
Set Strict Implicit.

(** For backwards compatibility with hint locality attributes. *)
Set Warnings "-unsupported-attributes".

#[global]
Hint Rewrite negb_orb negb_andb negb_involutive if_negb : bool_rw.

Definition optional_negb (a : option bool) : bool :=
  match a with
  | None => true
  | Some b => negb b
  end.

Lemma negb_true : forall a,
  optional_negb a = true <-> a = None \/ a = Some false.
Proof.
  destruct a; simpl; intros H; [discriminate | reflexivity].
Qed.
