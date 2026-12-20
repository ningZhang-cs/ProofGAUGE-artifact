From Coq Require Import Setoid.

(** And/Conjunction **)
Lemma and_True_iff : forall P Q : Prop, (P -> Q) -> (P /\ Q <-> P).
Proof. Admitted.
