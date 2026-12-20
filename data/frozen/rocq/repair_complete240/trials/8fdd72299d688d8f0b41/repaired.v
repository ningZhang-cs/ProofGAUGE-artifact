Require Import
  MathClasses.interfaces.abstract_algebra MathClasses.theory.products.

Lemma ext_equiv_refl `{Setoid_Morphism A B f} : f = f.
Proof. intros ?? E. pose proof (setoidmor_b f). now rewrite E. Qed.

#[global]
Instance ext_equiv_trans `{Equiv A} `{Equiv B} `{Reflexive (A:=A) (=)} `{Transitive (A:=B) (=)} : Transitive (_ : Equiv (A → B)).
Proof. intros ? y ???? w ?. transitivity (y w); firstorder. Qed.

#[global]
Instance ext_equiv_sym `{Equiv A} `{Equiv B} `{Symmetric (A:=A) (=)} `{Symmetric (A:=B) (=)}: Symmetric (A:=A→B) (=).
Proof. firstorder. Qed.

Lemma ext_equiv_applied `{Setoid A} `{Equiv B} {f g : A → B} :
  f = g → ∀ x, f x = g x.
Proof. intros E x. now apply E. Qed.

Lemma ext_equiv_applied_iff `{Equiv A} `{Equiv B} `{!Setoid_Morphism (f : A → B)}
  `{!Setoid_Morphism (g : A → B)} : f = g ↔ ∀ x, f x = g x.
Proof.
  pose proof (setoidmor_a f). pose proof (setoidmor_b f).
  split; intros E1.
   now apply ext_equiv_applied.
  intros x y E2. now rewrite E2.
Qed.

Lemma morphism_ne `{Equiv A} `{Equiv B} (f : A → B) `{!Setoid_Morphism f} x y :
  f x ≠ f y → x ≠ y.
Proof. intros E1 E2. apply E1. now apply sm_proper. Qed.

#[global]
Instance: Equiv Prop := iff.
#[global]
Instance: Setoid Prop := {}.

Lemma projected_setoid `{Setoid B} `{Equiv A} (f : A → B)
  (eq_correct : ∀ x y, x = y ↔ f x = f y) : Setoid A.
Proof.
 constructor; repeat intro; apply eq_correct.
   reflexivity.
  symmetry; now apply eq_correct.
 transitivity (f y); now apply eq_correct.
Qed.

#[global]
Instance sig_setoid `{Setoid A} (P : A → Prop) : Setoid (sig P).
Proof. now apply (projected_setoid (@proj1_sig _ P)). Qed.

#[global]
Instance sigT_setoid `{Setoid A} (P : A → Type) : Setoid (sigT P).
Proof. now apply (projected_setoid (@projT1 _ P)). Qed.

Global Instance id_morphism `{Setoid A} : Setoid_Morphism (@id A).
Proof. firstorder. Qed.

Record bundled_morphism (A B : Type) `{Equiv A} `{Equiv B} := {
  bundled_map : A → B;
  bundled_map_morphism : Setoid_Morphism bundled_map
}.

Arguments bundled_map {A B _ _} _ _.
Arguments bundled_map_morphism {A B _ _} _.

Lemma compose_setoid_morphism `{Equiv A} `{Equiv B} `{Equiv C}
  (f : bundled_morphism A B) (g : bundled_morphism B C) :
  { h : bundled_morphism A C | bundled_map h = (bundled_map g ∘ bundled_map f) }.
Proof.
  pose proof (bundled_map_morphism f) as Hf.
  pose proof (bundled_map_morphism g) as Hg.
  assert (Hcomp : Setoid_Morphism (bundled_map g ∘ bundled_map f)).
  { constructor.
    - exact (setoidmor_a (bundled_map f)).
    - exact (setoidmor_b (bundled_map g)).
    - intros x y Hxy. change (bundled_map g (bundled_map f x) = bundled_map g (bundled_map f y)).
      exact (sm_proper (bundled_map f x) (bundled_map f y) (sm_proper x y Hxy)). }
  exists {| bundled_map := bundled_map g ∘ bundled_map f;
            bundled_map_morphism := Hcomp |}.
  apply ext_equiv_refl.
Qed.
