(* This code is copyrighted by its authors; it is distributed under  *)
(* the terms of the LGPL license (see LICENSE and description files) *)

From Coq Require Import List Bool.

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

Fixpoint goodb {A : Type} (r : A -> A -> bool) (xs : list A) : bool :=
  match xs with
  | nil => false
  | a :: tail => existsb (fun x => r x a) tail || goodb r tail
  end.

Lemma monGoodR :
 forall (A : Type) (r : A -> A -> bool) (xs bs cs : list A),
 goodb r (xs ++ bs) = true -> goodb r (xs ++ cs ++ bs) = true.
Proof.
intros A r xs; induction xs as [|a xs IH]; intros bs cs H.
- simpl in *. induction cs as [|c cs IHcs]; simpl; auto.
  apply orb_true_iff. right. apply IHcs.
- simpl in *. apply orb_true_iff in H as [Hex | Hgood].
  + apply orb_true_iff. left.
    apply existsb_exists in Hex as [x [Hin Hr]].
    apply existsb_exists. exists x. split; [|exact Hr].
    apply in_app_iff in Hin as [Hin | Hin]; apply in_app_iff.
    * left; exact Hin.
    * right; apply in_app_iff; right; exact Hin.
  + apply orb_true_iff. right. apply IH. exact Hgood.
Qed.
