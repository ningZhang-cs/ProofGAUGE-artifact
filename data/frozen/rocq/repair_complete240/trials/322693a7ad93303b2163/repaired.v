(** We prove the equivalence of the two definitions of adjunction. *)
Require Import
  MathClasses.interfaces.abstract_algebra MathClasses.theory.setoids MathClasses.interfaces.functors MathClasses.theory.categories
  MathClasses.misc.workaround_tactics MathClasses.theory.jections.
Require MathClasses.categories.dual.

Local Hint Unfold id compose: typeclass_instances. (* todo: move *)
Local Existing Instance injective_mor.
Local Existing Instance surjective_mor.

Lemma equal_because_sole `{Setoid T} (P: T → Prop) (witness : option T):
  (match witness with
   | None => forall y, ~ P y
   | Some x => is_sole P x
   end) → forall y z, P y → P z → y = z.
Proof.
  destruct witness as [x|].
  - intros [_ unique] y z Hy Hz.
    transitivity x.
    + apply unique; exact Hy.
    + symmetry; apply unique; exact Hz.
  - intros empty y z Hy Hz.
    exfalso; exact (empty y Hy).
Qed.
