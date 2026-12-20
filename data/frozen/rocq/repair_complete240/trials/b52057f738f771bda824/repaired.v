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
assert (H : FiniteT {y : X | In S y}).
{ induction Hfinite as [|A Hfinite IH x Hnot].
- apply bij_finite with (X := False) (f := fun p => False_rect _ p).
  + constructor.
  + exists (fun p : {y : X | In (@Empty_set X) y} => match p with exist _ h => match h with end end).
    * intros [].
    * intros [y h]. inversion h.
- pose (f := (ltac:(intros [[y Hy]|]; [exists y; left; exact Hy | exists x; right; constructor]) :
    option { y : X | In A y } -> { y : X | In (Add A x) y })).
  pose (g := (ltac:(intros [y Hy]; destruct (classic_dec (y = x)) as [E|E];
    [exact None | refine (Some (exist _ y _)); destruct Hy as [y Hy | y Hy];
      [exact Hy | inversion Hy; subst; exfalso; apply E; reflexivity]]) :
    { y : X | In (Add A x) y } -> option { y : X | In A y })).
  apply bij_finite with (f := f).
  + constructor. exact IH.
  + exists g.
    * intros [[y Hy]|]; unfold f, g; simpl.
      -- destruct (classic_dec (y = x)) as [E|E].
         ++ subst y. contradiction.
         ++ f_equal; apply proof_irrelevance.
      -- destruct (classic_dec (x = x)); congruence.
    * intros [y Hy]. unfold f, g; simpl.
      destruct (classic_dec (y = x)) as [E|E]; simpl.
      -- subst y. f_equal; apply proof_irrelevance.
      -- f_equal; apply proof_irrelevance.
}
pose (f := (ltac:(intros [[y Hy]|]; [exists (Some y); exact Hy | exists None; exact I]) :
  option {y : X | In S y} -> {o : option X | optional_members S o})).
pose (g := (ltac:(intros [[y|] Hy]; [exact (Some (exist _ y Hy)) | exact None]) :
  {o : option X | optional_members S o} -> option {y : X | In S y})).
apply bij_finite with (f := f).
- constructor. exact H.
- exists g.
  + intros [[y Hy]|]; reflexivity.
  + intros [[y|] Hy]; unfold f, g; simpl; f_equal; apply proof_irrelevance.
Qed.
