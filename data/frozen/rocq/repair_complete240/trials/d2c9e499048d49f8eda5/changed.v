(* Collect lemmas that are missing from the Coq stdlib and describe the
   Ensemble-operations as boolean algebra.
   Associativity, idempotence, commutativity, complements, distributivity, …
*)

From Coq.Sets Require Export Powerset_facts.
Require Export EnsemblesImplicit EnsemblesTactics.

Definition intersection_predicate {X : Type} (A B : Ensemble X) : Ensemble X :=
  fun x => A x /\ B x.

Lemma Intersection_Full_set
  {X : Type} {U : Ensemble X} :
  intersection_predicate Full_set U = U.
Proof.
  apply Extensionality_Ensembles.
  split; intros x H.
  - destruct H as [x Hfull HU]. exact HU.
  - constructor; [constructor | exact H].
Qed.
