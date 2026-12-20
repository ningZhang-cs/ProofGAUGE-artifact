From Coq Require Import Setoid.

(** And/Conjunction **)
Lemma and_True_iff : forall P Q : Prop, (P -> Q) -> (P /\ Q <-> P).
Proof.
  intros P Q HPQ. split.
  - intros [HP _]. exact HP.
  - intros HP. split; [exact HP | apply HPQ; exact HP].
Qed.
