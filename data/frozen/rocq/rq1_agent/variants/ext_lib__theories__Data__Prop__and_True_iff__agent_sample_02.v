From Coq Require Import Setoid.

(** NOTE: These should fit into a larger picture, e.g. lattices or monoids **)
(** And/Conjunction **)
Lemma and_True_iff : forall P, (P /\ True) <-> P.
Proof.
  intros P; split.
  - intros [HP _]; exact HP.
  - intros HP; split; [exact HP | exact I].
Qed.
