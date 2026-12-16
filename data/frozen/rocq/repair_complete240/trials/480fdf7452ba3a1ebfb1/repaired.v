(* This code is copyrighted by its authors; it is distributed under  *)
(* the terms of the LGPL license (see LICENSE and description files) *)

From Coq Require Import List.

Definition map_with_fallback {A B : Type} (f : A -> B) (fallback : A)
    (xs : list A) : list B :=
 match xs with
 | nil => f fallback :: nil
 | _ => map f xs
 end.

Lemma map_in :
 forall (A B : Type) (f : A -> B) (fallback : A) (b : B) (xs : list A),
 In b (map_with_fallback f fallback xs) ->
 ex (fun a : A => b = f a /\ (In a xs \/ (xs = nil /\ a = fallback))).
Proof.
  intros A B f fallback b xs H.
  destruct xs as [|x xs].
  - simpl in H. destruct H as [H | H]; [| contradiction].
    exists fallback. split; [symmetry; exact H |].
    right. split; reflexivity.
  - change (In b (map f (x :: xs))) in H.
    apply in_map_iff in H.
    destruct H as [a [H Hin]].
    exists a. split; [symmetry; exact H | left; exact Hin].
Qed.
