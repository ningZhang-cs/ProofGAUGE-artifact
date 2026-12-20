Require Export Ensembles.
Require Import EnsemblesImplicit.
Require Export Image.
Require Import ImageImplicit.
Require Export Finite_sets.
Require Export FunctionProperties.
Require Import DecidableDec.
Require Import ProofIrrelevance.
Require Import Description.

Set Asymmetric Patterns.

Inductive FiniteT : Type -> Prop :=
  | empty_finite: FiniteT False
  | add_finite: forall T:Type, FiniteT T -> FiniteT (option T)
  | bij_finite: forall (X Y:Type) (f:X->Y), FiniteT X ->
    invertible f -> FiniteT Y.

Lemma True_finite: FiniteT True.
Proof.
apply bij_finite with (option False)
  (fun _ => I).
constructor; constructor.
exists (True_rect None).
destruct x as [[]|].
remember (True_rect (@None False) I) as LHS.
destruct LHS as [[]|].
reflexivity.

exact (fun y:True => match y with
  | I => refl_equal I
  end).
Qed.

Lemma finite_dec_exists: forall (X:Type) (P:X->Prop),
  FiniteT X -> (forall x:X, {P x} + {~ P x}) ->
  { exists x:X, P x } + { forall x:X, ~ P x }.
Proof.
intros.
apply exclusive_dec.
red; intro.
destruct H0.
destruct H0.
contradiction (H1 x).

revert P X0.
induction H.
right.
destruct x.
intros.
case (IHFiniteT (fun x:T => P (Some x))
  (fun x:T => X0 (Some x))).
left.
destruct H0.
exists (Some x).
assumption.
intro.
case (X0 None).
left.
exists None.
assumption.
right.
destruct x.
apply H0.
assumption.
destruct H0.
intros.
case (IHFiniteT (fun x:X => P (f x))
  (fun x:X => X0 (f x))).
left.
destruct H2.
exists (f x).
assumption.
right.
intro.
rewrite <- H1 with x.
apply H2.
Qed.

Lemma finite_dec_forall: forall (X:Type) (P:X->Prop),
  FiniteT X -> (forall x:X, { P x } + { ~ P x }) ->
  { forall x:X, P x } + { exists x:X, ~ P x }.
Proof.
intros.
apply exclusive_dec.
intuition.
destruct H2.
contradiction (H1 x).

revert P X0.
induction H.
left.
destruct x.
intros.
case (IHFiniteT (fun x:T => P (Some x))
  (fun x:T => X0 (Some x))).
intro.
case (X0 None).
left.
destruct x.
apply H0.
assumption.
right.
exists None.
assumption.
right.
destruct H0.
exists (Some x).
assumption.

intros.
destruct H0.
case (IHFiniteT (fun x:X => P (f x))
  (fun x:X => X0 (f x))).
left.
intro y.
rewrite <- H1.
apply H2.
right.
destruct H2.
exists (f x).
assumption.
Qed.

Lemma finite_eq_dec: forall X:Type, FiniteT X ->
  forall x y:X, {x=y} + {x<>y}.
Proof.
intros.
apply decidable_dec.
induction H.
destruct x.
decide equality.

destruct H0.
case (IHFiniteT (g x) (g y)).
left.
rewrite <- H1.
rewrite <- H1 with x.
rewrite H2.
reflexivity.
right.
contradict H2.
rewrite H2.
reflexivity.
Qed.

Lemma finite_dep_choice: forall (A:Type) (B:forall x:A, Type)
  (R:forall x:A, B x->Prop),
  FiniteT A -> (forall x:A, exists y:B x, R x y) ->
  exists f:(forall x:A, B x), forall x:A, R x (f x).
Proof.
intros.
revert B R H0.
induction H.
intros.
exists (fun x:False => False_rect (B x) x).
destruct x.
intros.
pose proof (IHFiniteT (fun x:T => B (Some x))
  (fun x:T => R (Some x))
  (fun x:T => H0 (Some x))).
destruct H1.
pose proof (H0 None).
destruct H2.
exists (fun y:option T =>
  match y return (B y) with
  | Some y0 => x y0
  | None => x0
  end).
destruct x1.
apply H1.
assumption.

intros.
destruct H0.
pose proof (IHFiniteT (fun x:X => B (f x))
  (fun x:X => R (f x))
  (fun x:X => H1 (f x))).
destruct H3.
pose (f0 := fun y:Y => x (g y)).
pose (conv := fun (y:Y) (a:B (f (g y))) =>
  eq_rect (f (g y)) B a y (H2 y)).

exists (fun y:Y => conv y (x (g y))).
intro.
unfold conv; simpl.
generalize (H2 x0).
pattern x0 at 2 3 6.
rewrite <- H2.
intro.
rewrite <- eq_rect_eq.
apply H3.
Qed.

Lemma finite_choice : forall (A B:Type) (R:A->B->Prop),
  FiniteT A -> (forall x:A, exists y:B, R x y) ->
  exists f:A->B, forall x:A, R x (f x).
Proof.
intros.
apply finite_dep_choice.
assumption.
assumption.
Qed.

Definition optional_members {X:Type} (S:Ensemble X) (o:option X) : Prop :=
  match o with None => True | Some x => In S x end.

Lemma Finite_ens_type: forall {X:Type} (S:Ensemble X),
  Finite _ S -> FiniteT {o:option X | optional_members S o}.
Proof.
intros X S Hfinite.
assert (H : FiniteT {x : X | In S x}).
{ induction Hfinite as [| A HA IH a Hnot].
- apply bij_finite with (X := False) (f := fun x : False => match x with end).
  + constructor.
  + assert (Hempty : {x : X | In (@Empty_set X) x} -> False).
    { intros [x h]. inversion h. }
    exists Hempty.
    * intros [].
    * intro y. destruct (Hempty y).
- set (f := fun o : option {x : X | In A x} =>
    match o with
    | Some (exist x hx) => exist _ x (Union_introl _ _ _ _ hx)
    | None => exist _ a (Union_intror _ _ _ _ (In_singleton _ _))
    end).
  assert (Hinj : forall u v, f u = f v -> u = v).
  { intros [[x hx]|] [[y hy]|] H; unfold f in H; simpl in H.
    - assert (x = y) by (now inversion H). subst y.
      f_equal. f_equal. apply proof_irrelevance.
    - assert (x = a) by (now inversion H). subst x. contradiction.
    - assert (a = y) by (now inversion H). subst y. contradiction.
    - reflexivity. }
  assert (Hsurj : forall y, exists u, f u = y).
  { intros [x hx]. destruct hx as [x hx | x hx].
    - exists (Some (exist _ x hx)). unfold f. f_equal.
    - destruct hx. exists None. unfold f. f_equal. }
  assert (Hunique : forall y, exists! u, f u = y).
  { intro y. destruct (Hsurj y) as [u Hu]. exists u. split; auto.
    intros v Hv. apply Hinj. now rewrite Hv, Hu. }
  pose (g := fun y => proj1_sig (constructive_definite_description _ (Hunique y))).
  apply bij_finite with (X := option {x : X | In A x}) (f := f).
  + now constructor.
  + exists g.
    * intro u. apply Hinj. unfold g.
      exact (proj2_sig (constructive_definite_description _ (Hunique (f u)))).
    * intro y. unfold g.
      exact (proj2_sig (constructive_definite_description _ (Hunique y))).
}
set (f := fun o : option {x : X | In S x} =>
  match o with
  | Some (exist x hx) => exist (optional_members S) (Some x) hx
  | None => exist (optional_members S) None I
  end).
set (g := fun y : {o : option X | optional_members S o} =>
  match y with
  | exist (Some x) hx => Some (exist _ x hx)
  | exist None _ => None
  end).
apply bij_finite with (X := option {x : X | In S x}) (f := f).
- now constructor.
- exists g.
  + intros [[x hx]|]; reflexivity.
  + intros [[x|] hx]; unfold f, g; simpl; f_equal; apply proof_irrelevance.
Qed.
