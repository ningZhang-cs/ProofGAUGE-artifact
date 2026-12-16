From Coq Require Import Setoid.

(** And/Conjunction **)
Record guarded_prop : Type := {
  payload : Prop;
  side_condition : Prop
}.

Definition guard_holds (g : guarded_prop) : Prop :=
  payload g /\ side_condition g.

Lemma and_True_iff : forall g : guarded_prop,
  side_condition g = True -> (guard_holds g <-> payload g).
Proof.
  intros g H. unfold guard_holds. rewrite H. split.
  - intros [HP _]. exact HP.
  - intros HP. split; [exact HP | exact I].
Qed.
