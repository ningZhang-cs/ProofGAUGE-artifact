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

Definition selectedPrefix {A : Type} (keep : A -> bool)
    (xs bs : list A) : list A :=
  filter keep xs ++ bs.

Lemma monExistsL1 :
 forall (A : Type) (P : Pred A) (keep : A -> bool) (xs bs : list A),
 ExistsL A P bs -> ExistsL A P (selectedPrefix keep xs bs).
Proof.
  intros A P keep xs bs H.
  unfold selectedPrefix.
  induction xs as [|x xs IH]; simpl.
  - exact H.
  - destruct (keep x); simpl.
    + apply SearchE. exact IH.
    + exact IH.
Qed.
