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

Definition batch_contents {A : Type} (batch : option (list A)) : list A :=
 match batch with
 | Some xs => xs
 | None => nil
 end.

Lemma map_app :
 forall (A B : Type) (f : A -> B) (batch1 batch2 : option (list A)),
 map f (batch_contents batch1 ++ batch_contents batch2) =
 map f (batch_contents batch1) ++ map f (batch_contents batch2).
Proof.
  intros A B f batch1 batch2.
  destruct batch1 as [xs |]; simpl.
  - induction xs as [| a xs IH]; simpl.
    + reflexivity.
    + rewrite IH. reflexivity.
  - reflexivity.
Qed.
