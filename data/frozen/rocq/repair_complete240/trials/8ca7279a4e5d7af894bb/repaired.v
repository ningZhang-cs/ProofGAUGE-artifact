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

Fixpoint map_rev_acc {A B : Type} (f : A -> B) (l : list A)
  (acc : list B) : list B :=
  match l with
  | nil => acc
  | x :: xs => map_rev_acc f xs (f x :: acc)
  end.

Lemma map_rev :
 forall (A B : Type) (f : A -> B) (l : list A) (acc : list B),
 map_rev_acc f l acc = rev (map f l) ++ acc.
Proof.
  intros A B f l.
  induction l as [|a l IH]; intros acc; simpl.
  - reflexivity.
  - rewrite IH, <- app_assoc. reflexivity.
Qed.
