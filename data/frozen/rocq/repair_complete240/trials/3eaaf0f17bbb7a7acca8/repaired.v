(* This code is copyrighted by its authors; it is distributed under  *)
(* the terms of the LGPL license (see LICENSE and description files) *)

From Coq Require Import List.

Fixpoint filter_map {A B : Type} (f : A -> option B) (xs : list A) : list B :=
 match xs with
 | nil => nil
 | x :: rest => match f x with
                 | Some y => y :: filter_map f rest
                 | None => filter_map f rest
                 end
 end.

Lemma map_in :
 forall (A B : Type) (f : A -> option B) (b : B) (xs : list A),
 In b (filter_map f xs) -> ex (fun a : A => f a = Some b /\ In a xs).
Proof.
  intros A B f b xs.
  induction xs as [|x xs IH]; simpl.
  - intros H. contradiction.
  - destruct (f x) as [y |] eqn:Hfx; simpl.
    + intros [H | H].
      * subst y. exists x. split; [exact Hfx | left; reflexivity].
      * destruct (IH H) as [a [Ha Hin]].
        exists a. split; [exact Ha | right; exact Hin].
    + intros H. destruct (IH H) as [a [Ha Hin]].
      exists a. split; [exact Ha | right; exact Hin].
Qed.
