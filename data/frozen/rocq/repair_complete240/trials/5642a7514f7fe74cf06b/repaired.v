(* This code is copyrighted by its authors; it is distributed under  *)
(* the terms of the LGPL license (see LICENSE and description files) *)

From Coq Require Import List.

Set Default Proof Using "Type".

Definition Pred (A : Type) := A -> Prop.

Definition Rel (A : Type) := A -> A -> Prop.

Inductive ExistsL (A : Type) (P : Pred A) : list A -> Type :=
  | FoundE : forall (a : A) (l : list A), P a -> ExistsL A P (a :: l)
  | SearchE :
      forall (a : A) (l : list A), ExistsL A P l -> ExistsL A P (a :: l).

#[export] Hint Resolve FoundE SearchE : core.

Lemma monExistsL1 :
 forall (A : Type) (P : Pred A) (xs bs : list A),
 ExistsL A P bs -> ExistsL A P (xs ++ bs).
Proof.
intros A P xs; elim xs; simpl in |- *; auto.
Qed.

#[export] Hint Resolve monExistsL1 : core.

Lemma monExistsL :
 forall (A : Type) (P : Pred A) (xs bs cs : list A),
 ExistsL A P (xs ++ bs) -> ExistsL A P (xs ++ cs ++ bs).
Proof.
intros A P xs; elim xs; simpl in |- *; auto.
intros a l H' bs cs H'0; inversion H'0; auto.
Qed.

#[export] Hint Resolve monExistsL : core.

Inductive GoodR (A : Type) (R : Rel A) : list A -> Type :=
  | FoundG :
      forall (a : A) (l : list A),
      ExistsL A (fun x : A => R x a) l -> GoodR A R (a :: l)
  | SearchG : forall (a : A) (l : list A), GoodR A R l -> GoodR A R (a :: l).

#[export] Hint Resolve FoundG SearchG : core.

Lemma monGoodR1 :
 forall (A : Type) (R : Rel A) (xs bs : list A),
 GoodR A R bs -> GoodR A R (xs ++ bs).
Proof.
intros A R xs; elim xs; simpl in |- *; auto.
Qed.

#[export] Hint Resolve monGoodR1 : core.

Lemma monGoodR :
 forall (A : Type) (R : Rel A) (xs bs cs : list A),
  GoodR A R (xs ++ bs) -> GoodR A R (xs ++ cs ++ bs).
Proof.
intros A R xs bs cs; elim xs; simpl in |- *; auto.
intros a l H' H'0; inversion H'0; simpl in |- *; auto.
Qed.

#[export] Hint Resolve monGoodR : core.

Lemma subPredExistsL :
 forall (A B : Type) (P : Pred A) (S : Pred B) (f : A -> B),
 (forall a : A, P a -> S (f a)) ->
 forall l : list A, ExistsL A P l -> ExistsL B S (map f l).
Proof.
intros A B P S f H' l H'0; elim H'0; simpl in |- *; auto.
Qed.

Lemma subRelGoodR :
 forall (A B : Type) (R : Rel A) (S : Rel B) (f : A -> B),
 (forall a b : A, R a b -> S (f a) (f b)) ->
 forall l : list A, GoodR A R l -> GoodR B S (map f l).
Proof.
intros A B R S f H' l H'0; elim H'0; simpl in |- *; auto.
intros a l0 H'1; apply FoundG; auto.
apply subPredExistsL with (P := fun x : A => R x a); auto.
Qed.

Inductive Bar (A : Type) (P : list A -> Type) : list A -> Type :=
  | Base : forall l : list A, P l -> Bar A P l
  | Ind : forall l : list A, (forall a : A, Bar A P (a :: l)) -> Bar A P l.

#[export] Hint Resolve Base Ind : core.

Definition GRBar (A : Type) (R : Rel A) := Bar A (GoodR A R).

Definition WR (A : Type) (R : Rel A) := GRBar A R nil.

#[export] Hint Unfold GRBar WR : core.

Lemma subRelGRBar :
 forall (A B : Type) (R : Rel A) (S : Rel B) (f : A -> B),
 (forall a b : A, R a b -> S (f a) (f b)) ->
 (forall b : B, {a : A | b = f a}) ->
 forall l : list A, GRBar A R l -> GRBar B S (map f l).
Proof.
intros A B R S f H' H'0 l H'1; elim H'1; simpl in |- *; auto.
intros l0 H'2.
red in |- *; apply Base; auto.
unfold GRBar in |- *.
apply subRelGoodR with (R := R); auto.
intros l0 H'2 H'3; red in |- *; apply Ind; auto.
intros a; case (H'0 a); auto.
intros x H'4; rewrite H'4; auto.
unfold GRBar in H'3; apply H'3; auto.
Qed.

Lemma consGRBar :
 forall (A : Type) (R : Rel A) (l : list A),
 GRBar A R l -> forall a : A, GRBar A R (a :: l).
Proof.
intros A R l H'; elim H'; auto.
Qed.

#[export] Hint Resolve consGRBar : core.

Lemma nilGRBar :
 forall (A : Type) (R : Rel A),
 GRBar A R nil -> forall l : list A, GRBar A R l.
Proof.
intros A R H' l; elim l; auto.
Qed.

Fixpoint insertAt {A : Type} (n : nat) (bs l : list A) : list A :=
 match n, l with
 | O, _ => bs ++ l
 | S _, nil => bs
 | S k, a :: tl => a :: insertAt k bs tl
 end.

Lemma insertAt_spec : forall (A : Type) n (bs l : list A),
 insertAt n bs l = firstn n l ++ bs ++ skipn n l.
Proof.
 intros A n; induction n as [|n IH]; intros bs [|a l]; simpl;
 try rewrite app_nil_r; auto.
 now rewrite IH.
Qed.

Lemma monGRBarAux :
 forall (A : Type) (R : Rel A) (l : list A),
 GRBar A R l -> forall n bs, GRBar A R (insertAt n bs l).
Proof.
intros A R l H.
assert (Hinsert : forall l, GRBar A R l -> forall xs bs cs,
  l = xs ++ cs -> GRBar A R (xs ++ bs ++ cs)).
{ intros l0 H0; induction H0 as [l0 Hgood | l0 Hbar IH].
- intros xs bs cs ->. apply Base. now apply monGoodR.
- intros xs bs cs Heq. destruct xs as [|x xs].
  + simpl in Heq. subst cs. simpl.
    induction bs as [|b bs IHbs]; simpl.
    * apply Ind. exact Hbar.
    * apply consGRBar. exact IHbs.
  + simpl in Heq. subst l0. simpl. apply Ind. intro a.
    apply (IH a (a :: x :: xs) bs cs). reflexivity.
}
intros n bs. rewrite insertAt_spec.
apply (Hinsert l H (firstn n l) bs (skipn n l)).
symmetry. apply firstn_skipn.
Qed.
