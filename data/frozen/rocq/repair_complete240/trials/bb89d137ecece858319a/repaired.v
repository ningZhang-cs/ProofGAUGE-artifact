(** We prove the equivalence of the two definitions of adjunction. *)
Require Import
  MathClasses.interfaces.abstract_algebra MathClasses.theory.setoids MathClasses.interfaces.functors MathClasses.theory.categories
  MathClasses.misc.workaround_tactics MathClasses.theory.jections.
Require MathClasses.categories.dual.

Local Hint Unfold id compose: typeclass_instances. (* todo: move *)
Local Existing Instance injective_mor.
Local Existing Instance surjective_mor.

Require Import Coq.Lists.List.

Fixpoint first_satisfying {T : Type} (P : T → Prop)
  (decide : forall x, {P x} + {~ P x}) (xs : list T) : option T :=
  match xs with
  | nil => None
  | cons x rest => if decide x then Some x else first_satisfying P decide rest
  end.

Lemma first_satisfying_sound {T : Type} (P : T → Prop)
  (decide : forall x, {P x} + {~ P x}) xs y:
  @eq (option T) (first_satisfying P decide xs) (Some y) → P y.
Proof.
  induction xs as [|a xs IH]; simpl; [discriminate|].
  destruct (decide a) as [Ha|Ha].
  - intros H; inversion H; subst; exact Ha.
  - apply IH.
Qed.

Lemma equal_because_sole `{Setoid T} (P: T → Prop) x
  (decide : forall a, {P a} + {~ P a}) xs:
  is_sole P x → forall y z,
  @eq (option T) (first_satisfying P decide xs) (Some y) → P z → y = z.
Proof.
  intros [_ unique] y z Hy Hz.
  transitivity x.
  - apply unique; eapply first_satisfying_sound; exact Hy.
  - symmetry; apply unique; exact Hz.
Qed.
