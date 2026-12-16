Require Import
  MathClasses.interfaces.abstract_algebra MathClasses.theory.jections.

Section contents.
Context `{StrongSetoid A}.

Global Instance: Setoid A.
Proof.
  split.
    intros x. rewrite <-tight_apart. now apply (irreflexivity (≶)).
   intros x y. rewrite <-?tight_apart. now apply not_symmetry.
  intros x y z. rewrite <-?tight_apart. intros E1 E2 E3.
  destruct (cotransitive E3 y); contradiction.
Qed.

Global Instance apart_proper: Proper ((=) ==> (=) ==> iff) (≶).
Proof.
  assert (∀ x₁ y x₂, x₁ ≶ y → x₁ = x₂ → x₂ ≶ y) as P1.
   intros ? ? ? E Ex.
   destruct (cotransitive E x₂); trivial.
   apply tight_apart in Ex. destruct Ex.
   now symmetry.
  assert (∀ x₁ y₁ x₂ y₂, x₁ ≶ y₁ → x₁ = x₂ → y₁ = y₂ → x₂ ≶ y₂) as P2.
   intros ? ? ? ? E Ex Ey.
   apply P1 with x₁; trivial.
   symmetry. apply P1 with y₁; trivial. now symmetry.
  intros ? ? E1 ? ? E2.
  split; intro; eapply P2; eauto; now symmetry.
Qed.

Instance apart_ne x y : PropHolds (x ≶ y) → PropHolds (x ≠ y).
Proof. firstorder. Qed.

Global Instance: ∀ x y, Stable (x = y).
Proof.
  intros x y. unfold Stable, DN.
  rewrite <-tight_apart. tauto.
Qed.
End contents.

(* Due to bug #2528 *)
#[global]
Hint Extern 3 (PropHolds (_ ≠ _)) => eapply @apart_ne : typeclass_instances.

Lemma projected_strong_setoid `{StrongSetoid B} `{StrongSetoid C} `{Equiv A} `{Apart A} (f: A → B) (g: A → C)
  (eq_correct : ∀ x y, x = y ↔ f x = f y ∧ g x = g y)
  (apart_correct : ∀ x y, x ≶ y ↔ f x ≶ f y ∨ g x ≶ g y) : StrongSetoid A.
Proof.
  constructor.
  - intros x Hx. apply apart_correct in Hx.
    destruct Hx as [Hf | Hg].
    + exact (irreflexivity (≶) (f x) Hf).
    + exact (irreflexivity (≶) (g x) Hg).
  - intros x y Hxy. apply apart_correct in Hxy. apply apart_correct.
    destruct Hxy as [Hf | Hg]; [left | right]; now symmetry.
  - intros x y Hxy z. apply apart_correct in Hxy.
    destruct Hxy as [Hf | Hg].
    + destruct (cotransitive Hf (f z)) as [Hleft | Hright].
      * left. apply apart_correct. now left.
      * right. apply apart_correct. now left.
    + destruct (cotransitive Hg (g z)) as [Hleft | Hright].
      * left. apply apart_correct. now right.
      * right. apply apart_correct. now right.
  - intros x y. rewrite apart_correct, eq_correct, <- !tight_apart.
    tauto.
Qed.
