(* This code is copyrighted by its authors; it is distributed under  *)
(* the terms of the LGPL license (see LICENSE and description files) *)

From Coq Require Import List.

Lemma map_in :
 forall (A B : Type) (f : A -> B) (b : B) (xs : list A),
 In b (map f xs) -> ex (fun a : A => b = f a /\ In a xs).
intros A B f b xs; elim xs; simpl in |- *; auto.
intros H'; elim H'; auto.
intros a l H' H'0; elim H'0;
 [ intros H'1; clear H'0 | intros H'1; clear H'0 ]; 
 auto.
exists a; split; auto.
elim H'; [ intros a0 E; elim E; intros H'2 H'3; clear E H' | clear H' ]; auto.
exists a0; split; auto.
Qed.

Lemma map_app :
 forall (A B : Type) (f : A -> B) (l1 l2 : list A),
 map f (l1 ++ l2) = map f l1 ++ map f l2.
intros A B f l1; elim l1; simpl in |- *; auto with datatypes.
intros a l H' l2; rewrite H'; auto.
Qed.

Inductive snoc_list (A : Type) : Type :=
| SnocNil : snoc_list A
| Snoc : snoc_list A -> A -> snoc_list A.

Arguments SnocNil {A}.
Arguments Snoc {A} _ _.

Fixpoint snoc_to_list {A : Type} (l : snoc_list A) : list A :=
  match l with
  | SnocNil => nil
  | Snoc xs x => snoc_to_list xs ++ (x :: nil)
  end.

Fixpoint snoc_map {A B : Type} (f : A -> B) (l : snoc_list A)
  : snoc_list B :=
  match l with
  | SnocNil => SnocNil
  | Snoc xs x => Snoc (snoc_map f xs) (f x)
  end.

Lemma map_rev :
 forall (A B : Type) (f : A -> B) (l : snoc_list A),
 map f (rev (snoc_to_list l)) = rev (snoc_to_list (snoc_map f l)).
Proof.
  intros A B f l.
  induction l as [|l IH a]; simpl.
  - reflexivity.
  - rewrite !rev_app_distr. simpl. rewrite IH. reflexivity.
Qed.
