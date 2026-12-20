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
  intros P conditions H; split.
  - intros [HP _]; exact HP.
  - intros HP; split; [exact HP |].
    revert H.
    induction conditions as [| Q rest IH]; intros H; simpl.
    + exact I.
    + split.
      * apply H; [left; reflexivity | exact HP].
      * apply IH. intros R HR. apply H. right; exact HR.
Qed.
