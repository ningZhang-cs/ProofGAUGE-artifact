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
Proof. Admitted.
