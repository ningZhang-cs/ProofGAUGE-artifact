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
 forall (A : Type) (R S : Rel A) (xs bs cs : list A),
 (forall x y, R x y -> S x y) ->
 GoodR A R (xs ++ bs) -> GoodR A S (xs ++ cs ++ bs).
Proof.
intros A R S xs bs cs HRS Hgood.
assert (Hexists : forall a l,
  ExistsL A (fun x => R x a) l -> ExistsL A (fun x => S x a) l).
{ intros a l H; induction H.
  - apply FoundE. apply HRS. exact p.
  - apply SearchE. exact IHExistsL. }
assert (Hwiden : forall l, GoodR A R l -> GoodR A S l).
{ intros l H; induction H.
  - apply FoundG. apply Hexists. exact e.
  - apply SearchG. exact IHGoodR. }
apply Hwiden in Hgood.
induction xs as [|a xs IH]; simpl in *.
- apply monGoodR1. exact Hgood.
- inversion Hgood as [a' l Hex | a' l Htail]; subst.
  + apply FoundG. eapply monExistsL. exact Hex.
  + apply SearchG. apply IH. exact Htail.
Qed.
