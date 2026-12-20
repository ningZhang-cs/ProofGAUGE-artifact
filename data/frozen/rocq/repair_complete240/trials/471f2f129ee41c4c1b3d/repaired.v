(** We prove the equivalence of the two definitions of adjunction. *)
Require Import
  MathClasses.interfaces.abstract_algebra MathClasses.theory.setoids MathClasses.interfaces.functors MathClasses.theory.categories
  MathClasses.misc.workaround_tactics MathClasses.theory.jections.
Require MathClasses.categories.dual.

Local Hint Unfold id compose: typeclass_instances. (* todo: move *)
Local Existing Instance injective_mor.
Local Existing Instance surjective_mor.

Record sole_witness `{Equiv T} (P : T → Prop) := {
  sole_value : T;
  sole_holds : P sole_value;
  sole_unique : forall y, P y → y = sole_value
}.

Lemma equal_because_sole `{Setoid T} (P: T → Prop)
  (witness : sole_witness P): forall y z, P y → P z → y = z.
Proof.
  destruct witness as [x holds unique].
  intros y z Hy Hz.
  transitivity x.
  - apply unique; exact Hy.
  - symmetry; apply unique; exact Hz.
Qed.
