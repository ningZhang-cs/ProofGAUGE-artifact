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

Definition GoodRDecomp (A : Type) (R : Rel A) (xs : list A) : Type :=
 { pre : list A & { a : A & { tail : list A &
   ((xs = pre ++ a :: tail) * ExistsL A (fun x => R x a) tail)%type } } }.

Lemma good_to_decomp : forall A R xs, GoodR A R xs -> GoodRDecomp A R xs.
Proof.
 intros A R xs H; induction H as [a l E | a l G IH].
 - exists nil, a, l. split; [reflexivity | exact E].
 - destruct IH as [pre [b [tail [Eq E]]]].
   exists (a :: pre), b, tail. split; [simpl; now rewrite Eq | exact E].
Qed.

Lemma decomp_to_good : forall A R xs, GoodRDecomp A R xs -> GoodR A R xs.
Proof.
 intros A R xs [pre [a [tail [Eq E]]]]. subst xs.
 apply monGoodR1. apply FoundG. exact E.
Qed.

Lemma monGoodR :
 forall (A : Type) (R : Rel A) (xs bs cs : list A),
 GoodRDecomp A R (xs ++ bs) -> GoodRDecomp A R (xs ++ cs ++ bs).
Proof.
intros A R xs bs cs H.
apply good_to_decomp.
apply decomp_to_good in H.
revert bs cs H.
induction xs as [|a xs IH]; intros bs cs H.
- simpl in *. apply monGoodR1. exact H.
- simpl in *. inversion H as [a' l Hex | a' l Hgood]; subst.
  + apply FoundG. eapply monExistsL. exact Hex.
  + apply SearchG. apply IH. exact Hgood.
Qed.
