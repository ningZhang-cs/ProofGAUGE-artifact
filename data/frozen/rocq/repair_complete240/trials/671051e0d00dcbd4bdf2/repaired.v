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
 (ExistsL A P xs + ExistsL A P bs)%type -> ExistsL A P (xs ++ bs).
Proof.
  intros A P xs bs H.
  destruct H as [H | H].
  - induction H as [a l Ha | a l H IH]; simpl.
    + apply FoundE. exact Ha.
    + apply SearchE. exact IH.
  - induction xs as [|x xs IH]; simpl.
    + exact H.
    + apply SearchE. exact IH.
Qed.
