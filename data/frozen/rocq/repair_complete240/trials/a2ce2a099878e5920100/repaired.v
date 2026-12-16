(* This code is copyrighted by its authors; it is distributed under  *)
(* the terms of the LGPL license (see LICENSE and description files) *)

From Coq Require Import List.

Lemma map_in :
 forall (A B : Type) (f : A -> B) (b : B) (xs : list A),
 In b (map f xs) <-> ex (fun a : A => b = f a /\ In a xs).
Proof.
  intros A B f b xs.
  induction xs as [|x xs IH]; simpl.
  - split.
    + intros H. contradiction.
    + intros [a [_ H]]. contradiction.
  - split.
    + intros [H | H].
      * exists x. split; [symmetry; exact H | left; reflexivity].
      * destruct (proj1 IH H) as [a [Ha Hin]].
        exists a. split; [exact Ha | right; exact Hin].
    + intros [a [Ha [H | H]]].
      * subst a. left. symmetry. exact Ha.
      * right. apply (proj2 IH). exists a. split; assumption.
Qed.
