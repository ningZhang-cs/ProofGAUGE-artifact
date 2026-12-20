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

From Coq Require Import PeanoNat.

Fixpoint map_indexed_from {A B : Type} (f : nat -> A -> B)
    (start : nat) (xs : list A) : list B :=
 match xs with
 | nil => nil
 | x :: rest => f start x :: map_indexed_from f (S start) rest
 end.

Lemma map_app :
 forall (A B : Type) (f : nat -> A -> B) (start : nat) (l1 l2 : list A),
 map_indexed_from f start (l1 ++ l2) =
 map_indexed_from f start l1 ++ map_indexed_from f (start + length l1) l2.
Proof.
  intros A B f start l1.
  revert start.
  induction l1 as [| a l1 IH]; intros start l2; simpl.
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite IH, Nat.add_succ_r. reflexivity.
Qed.
