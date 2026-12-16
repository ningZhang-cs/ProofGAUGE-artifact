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

#[global]
Instance option_equiv `{Equiv A} : Equiv (option A) :=
  λ x y, match x, y with
         | None, None => True
         | Some a, Some b => a = b
         | _, _ => False
         end.

#[global]
Instance option_setoid `{Setoid A} : Setoid (option A).
Proof.
  constructor.
  - intros [x|]; cbn [equiv option_equiv]; reflexivity || exact I.
  - intros [x|] [y|]; cbn [equiv option_equiv]; try contradiction; auto.
  - intros [x|] [y|] [z|]; cbn [equiv option_equiv]; try contradiction; auto.
Qed.

Lemma compose_setoid_morphism `{Equiv A} `{Equiv B} `{Equiv C} (f : A → B) (g : B → C) :
  Setoid_Morphism f → Setoid_Morphism g →
  Setoid_Morphism (option_map (g ∘ f)).
Proof.
  intros Hf Hg.
  pose proof (setoidmor_a f).
  pose proof (setoidmor_b g).
  constructor.
  - exact (option_setoid (A:=A)).
  - exact (option_setoid (A:=C)).
  - intros [x|] [y|] Hxy; cbn [equiv option_equiv] in *; try contradiction.
    + change (g (f x) = g (f y)).
      exact (sm_proper (f x) (f y) (sm_proper x y Hxy)).
    + exact I.
Qed.
