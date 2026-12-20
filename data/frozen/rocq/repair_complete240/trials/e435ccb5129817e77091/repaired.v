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
 Forall (fun a => ~ P a) cs ->
 ((ExistsL A P (xs ++ bs) -> ExistsL A P (xs ++ cs ++ bs)) *
  (ExistsL A P (xs ++ cs ++ bs) -> ExistsL A P (xs ++ bs)))%type.
Proof.
intros A P xs bs cs Hcs.
split.
- induction xs as [|a xs IH]; simpl.
  + apply monExistsL1.
  + intro H. inversion H as [a' l HP | a' l HE]; subst.
    * apply FoundE; exact HP.
    * apply SearchE; apply IH; exact HE.
- induction xs as [|a xs IH]; simpl.
  + induction cs as [|c cs IHcs]; simpl.
    * auto.
    * intro H. inversion H as [c' l HP | c' l HE]; subst.
      -- exfalso. inversion Hcs; subst. contradiction.
      -- apply IHcs; [inversion Hcs; assumption | exact HE].
  + intro H. inversion H as [a' l HP | a' l HE]; subst.
    * apply FoundE; exact HP.
    * apply SearchE; apply IH; exact HE.
Qed.
