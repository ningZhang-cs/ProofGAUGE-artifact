From Coq Require Import Setoid.

(** And/Conjunction **)
Lemma and_True_iff : forall (P : Prop) (guard : bool),
  (P /\ guard = true) <-> (if guard then P else False).
Proof.
  intros P guard; destruct guard; simpl.
  - split.
    + intros [HP _]; exact HP.
    + intros HP; split; [exact HP | reflexivity].
  - split.
    + intros [_ H]; discriminate H.
    + intros H; contradiction.
Qed.
