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

Record projection_spec `{Equiv A} `{Apart A} `{Equiv B} `{Apart B} (f : A → B) : Prop := {
  projection_eq : ∀ x y, x = y ↔ f x = f y;
  projection_apart : ∀ x y, x ≶ y ↔ f x ≶ f y
}.

Lemma projected_strong_setoid `{StrongSetoid B} `{Equiv A} `{Apart A} (f: A → B)
  (spec : projection_spec f) : StrongSetoid A.
Proof.
  constructor.
  - intros x Hx. apply (projection_apart f spec) in Hx.
    exact (irreflexivity (≶) (f x) Hx).
  - intros x y Hxy. apply (projection_apart f spec).
    apply (projection_apart f spec) in Hxy. now symmetry.
  - intros x y Hxy z. apply (projection_apart f spec) in Hxy.
    destruct (cotransitive Hxy (f z)) as [Hleft | Hright].
    + left. now apply (projection_apart f spec).
    + right. now apply (projection_apart f spec).
  - intros x y. rewrite (projection_apart f spec), (projection_eq f spec). apply tight_apart.
Qed.
