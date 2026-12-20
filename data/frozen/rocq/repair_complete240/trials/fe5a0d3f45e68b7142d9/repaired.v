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

Fixpoint insert_at (A : Type) (n : nat) (cs xs : list A) : list A :=
  match n, xs with
  | O, _ => cs ++ xs
  | S n', nil => cs
  | S n', x :: xs' => x :: insert_at A n' cs xs'
  end.

Lemma monExistsL :
 forall (A : Type) (P : Pred A) (n : nat) (xs cs : list A),
 ExistsL A P xs -> ExistsL A P (insert_at A n cs xs).
Proof.
intros A P n; induction n as [|n IH]; intros xs cs H.
- simpl. apply monExistsL1; exact H.
- destruct xs as [|a xs].
  + inversion H.
  + simpl. inversion H as [a' l HP | a' l HE]; subst.
    * apply FoundE; exact HP.
    * apply SearchE. apply IH; exact HE.
Qed.
