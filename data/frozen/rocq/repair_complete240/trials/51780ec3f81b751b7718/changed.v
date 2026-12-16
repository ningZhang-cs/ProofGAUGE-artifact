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

Definition MemberWitness (A : Type) (P : Pred A) (xs : list A) : Type :=
  { a : A | In a xs /\ P a }.

Lemma monExistsL :
 forall (A : Type) (P : Pred A) (xs bs cs : list A),
 MemberWitness A P (xs ++ bs) -> MemberWitness A P (xs ++ cs ++ bs).
Proof.
intros A P xs; induction xs as [|a xs IH]; intros bs cs H; simpl in *.
- apply monExistsL1; exact H.
- inversion H as [a' l HP | a' l HE]; subst.
  + apply FoundE; exact HP.
  + apply SearchE. apply IH; exact HE.
Qed.
