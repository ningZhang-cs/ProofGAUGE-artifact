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
 forall (A : Type) (P Q : Pred A) (xs bs : list A),
 (forall a, P a -> Q a) ->
 ExistsL A P bs -> ExistsL A Q (xs ++ bs).
Proof.
  intros A P Q xs bs Himp Hex.
  assert (HQ : ExistsL A Q bs).
  { induction Hex as [a l HP | a l Hex IH].
    - apply FoundE. apply Himp. exact HP.
    - apply SearchE. exact IH.
  }
  induction xs as [|a xs IH].
  - exact HQ.
  - simpl. apply SearchE. exact IH.
Qed.
