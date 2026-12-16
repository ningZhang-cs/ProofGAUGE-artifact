(* This code is copyrighted by its authors; it is distributed under  *)
(* the terms of the LGPL license (see LICENSE and description files) *)

From Coq Require Import List.

Lemma map_in :
 forall (A B : Type) (f : A -> B) (b : B) (xs : list A),
 In b (map f xs) ->
 ex (fun n : nat => ex (fun a : A => nth_error xs n = Some a /\ b = f a)).
Proof.
  intros A B f b xs.
  induction xs as [|x xs IH]; simpl.
  - intros H. contradiction.
  - intros [H | H].
    + exists x. split; [symmetry; exact H | left; reflexivity].
    + destruct (IH H) as [a [Ha Hin]].
      exists a. split; [exact Ha | right; exact Hin].
Qed.
