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
 forall (A : Type) (P Q : Pred A) (xs bs cs : list A),
 (forall a, P a -> Q a) ->
 ExistsL A P (xs ++ bs) -> ExistsL A Q (xs ++ cs ++ bs).
Proof.
intros A P Q xs bs cs HPQ H.
assert (mapExists : forall l, ExistsL A P l -> ExistsL A Q l).
{ intros l E. induction E.
  - apply FoundE. apply HPQ. assumption.
  - apply SearchE. assumption. }
induction xs as [|x xs IH].
- simpl in *. apply monExistsL1. apply mapExists. exact H.
- simpl in *. inversion H; subst.
  + apply FoundE. apply HPQ. assumption.
  + apply SearchE. apply IH. assumption.
Qed.
