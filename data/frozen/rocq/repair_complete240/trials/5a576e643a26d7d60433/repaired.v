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

Fixpoint rev_map_acc {A B : Type} (f : A -> B)
    (xs : list A) (acc : list B) : list B :=
 match xs with
 | nil => acc
 | x :: rest => rev_map_acc f rest (f x :: acc)
 end.

Lemma map_app :
 forall (A B : Type) (f : A -> B) (l1 l2 : list A) (acc : list B),
 rev_map_acc f (l1 ++ l2) acc =
 rev_map_acc f l2 (rev_map_acc f l1 acc).
Proof.
  intros A B f l1 l2.
  induction l1 as [| a l1 IH]; intro acc; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.
