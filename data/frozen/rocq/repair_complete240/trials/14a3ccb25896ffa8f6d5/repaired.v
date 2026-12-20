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

Definition seededMap (A B : Type) (f : A -> B) (seed : B)
  (history : list A) : list B := seed :: map f history.

Lemma subRelGRBar :
 forall (A B : Type) (R : Rel A) (S : Rel B) (f : A -> B),
 (forall a b : A, R a b -> S (f a) (f b)) ->
 (forall b : B, {a : A | b = f a}) ->
 forall (l : list A) (seed : B), GRBar A R l ->
 GRBar B S (seededMap A B f seed l).
Proof.
intros A B R S f Hrel Hsurj l seed Hbar.
assert (Hmapped : GRBar B S (map f l)).
{ induction Hbar as [l Hgood | l Hnext IH].
  - apply Base. now apply subRelGoodR with (R := R).
  - apply Ind. intro b. destruct (Hsurj b) as [a Ha].
    subst b. exact (IH a).
}
assert (Hinsert : forall (history : list B), GRBar B S history ->
  forall prefix suffix, history = prefix ++ suffix ->
  GRBar B S (prefix ++ seed :: suffix)).
{ intros history H. induction H as [history Hgood | history Hnext IH];
    intros prefix suffix Heq; subst history.
  - apply Base. exact (monGoodR B S prefix suffix (seed :: nil) Hgood).
  - apply Ind. intro b.
    exact (IH b (b :: prefix) suffix eq_refl).
}
exact (Hinsert (map f l) Hmapped nil (map f l) eq_refl).
Qed.
