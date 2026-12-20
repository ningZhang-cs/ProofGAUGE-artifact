From Coq Require Import Setoid.
From Coq Require Import List.

(** And/Conjunction **)
Fixpoint all_conditions (conditions : list Prop) : Prop :=
  match conditions with
  | nil => True
  | condition :: rest => condition /\ all_conditions rest
  end.

Lemma and_True_iff : forall (P : Prop) (conditions : list Prop),
  (forall Q, In Q conditions -> P -> Q) ->
  (P /\ all_conditions conditions <-> P).
Proof.
  intros P. split.
  - intros [HP _]. exact HP.
  - intros HP. split; [exact HP | exact I].
Qed.
