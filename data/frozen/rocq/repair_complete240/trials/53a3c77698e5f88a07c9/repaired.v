(* This code is copyrighted by its authors; it is distributed under  *)
(* the terms of the LGPL license (see LICENSE and description files) *)

From Coq Require Import List.

Set Default Proof Using "Type".

Definition Pred (A : Type) := A -> Prop.

Definition Rel (A : Type) := A -> A -> Prop.

Definition ExistsL (A : Type) (P : Pred A) (l : list A) : Type :=
  { a : A & (In a l /\ P a)%type }.

Lemma monExistsL1 :
 forall (A : Type) (P : Pred A) (xs bs : list A),
 ExistsL A P bs -> ExistsL A P (xs ++ bs).
Proof.
  intros A P xs bs [a [Hin HP]].
  exists a. split.
  - apply in_or_app. right. exact Hin.
  - exact HP.
Qed.
