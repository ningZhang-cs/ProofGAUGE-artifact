Require Import
  MathClasses.theory.setoids MathClasses.interfaces.abstract_algebra.

Local Existing Instance injective_mor.
Local Existing Instance surjective_mor.

Lemma injective_compose_cancel `{Equiv A} `{Equiv B} `{Equiv C} (f : B → C)
    `{!Injective f} `{!Setoid_Morphism (g : A → B)} `{!Setoid_Morphism (h : A → B)} :
  f ∘ g = f ∘ h → g = h.
Proof.
  pose proof (setoidmor_a g).
  intros E. apply setoids.ext_equiv_applied_iff. intros x.
  apply (injective f). now apply E.
Qed.

Lemma surjective_applied `{Equiv A} `{Equiv B} (f : A → B) `{!Inverse f} `{!Surjective f} x : f (f⁻¹ x) = x.
Proof. firstorder. Qed.

#[global]
Instance inverse_mor `{Bijective A B f} : Setoid_Morphism (f⁻¹).
Proof.
  pose proof (setoidmor_a f). pose proof (setoidmor_b f).
  split; try apply _.
  intros x y E. apply (injective f). now rewrite !(surjective_applied f).
Qed.

Lemma bijective_cancel_left `{Equiv A} `{Equiv B} (f : A → B) `{!Inverse f} `{!Bijective f} x y :
  f x = y → x = f⁻¹ y.
Proof.
  pose proof (setoidmor_b f).
  intros E. apply (injective f). now rewrite (surjective_applied f).
Qed.

Lemma bijective_cancel_inverse_left `{Equiv A} `{Equiv B} (f : A → B) `{!Inverse f} `{!Bijective f} x y :
  f⁻¹ x = y → x = f y.
Proof.
  pose proof (setoidmor_a f). pose proof (setoidmor_b f).
  intros E. now rewrite <-E, (surjective_applied f).
Qed.

Record inverse_pair (A B : Type) := {
  pair_forward : A → B;
  pair_backward : B → A;
  pair_injective : ∀ x y, @eq B (pair_forward x) (pair_forward y) → @eq A x y;
  pair_section : ∀ y, @eq B (pair_forward (pair_backward y)) y
}.

Lemma bijective_applied {A B : Type} (p : inverse_pair A B) (x : A) :
  @eq A (pair_backward _ _ p (pair_forward _ _ p x)) x.
Proof.
  pose proof (setoidmor_a f). pose proof (setoidmor_b f).
  symmetry. apply (bijective_cancel_left f x (f x)). reflexivity.
Qed.
