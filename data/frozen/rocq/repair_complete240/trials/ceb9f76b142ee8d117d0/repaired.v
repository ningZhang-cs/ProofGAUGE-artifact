(** We prove the equivalence of the two definitions of adjunction. *)
Require Import
  MathClasses.interfaces.abstract_algebra MathClasses.theory.setoids MathClasses.interfaces.functors MathClasses.theory.categories
  MathClasses.misc.workaround_tactics MathClasses.theory.jections.
Require MathClasses.categories.dual.

Local Hint Unfold id compose: typeclass_instances. (* todo: move *)
Local Existing Instance injective_mor.
Local Existing Instance surjective_mor.

Lemma equal_because_sole `{Setoid T} (P: T → Prop) x:
  is_sole P x → P x ∧ forall y z, P y → P z → y = z.
Proof.
  intros [Hx unique].
  split; [exact Hx|].
  intros y z Hy Hz.
  transitivity x.
  - apply unique; exact Hy.
  - symmetry; apply unique; exact Hz.
Qed.
