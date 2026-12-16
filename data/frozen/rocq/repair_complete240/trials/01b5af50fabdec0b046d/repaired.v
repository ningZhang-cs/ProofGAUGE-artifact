(* This code is copyrighted by its authors; it is distributed under  *)
(* the terms of the LGPL license (see LICENSE and description files) *)

From Coq Require Import List.

Lemma map_in :
 forall (A B : Type) (f : A -> B) (b : B) (xs : list A),
 In b (map f xs) <-> ex (fun a : A => b = f a /\ In a xs).
Proof.
  intros A B f b xs.
  rewrite in_map_iff.
  split; intros [a [Heq Hin]]; exists a; split; auto; symmetry; exact Heq.
Qed.
