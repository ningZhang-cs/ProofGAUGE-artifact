From Coq Require Import Setoid.

(** And/Conjunction **)
Lemma and_True_iff : forall (P : Prop) (guard : bool),
  (P /\ guard = true) <-> (if guard then P else False).
Proof.
  intros P; split.
  - intros [HP _]; exact HP.
  - intros HP; split; [exact HP | exact I].
Qed.
