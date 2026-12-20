(* Collect lemmas that are missing from the Coq stdlib and describe the
   Ensemble-operations as boolean algebra.
   Associativity, idempotence, commutativity, complements, distributivity, …
*)

From Coq.Sets Require Export Powerset_facts.
Require Export EnsemblesImplicit EnsemblesTactics.

Lemma Intersection_Full_set
  {X : Type} {U : Ensemble X} :
  Intersection Full_set U = U /\
  Intersection Empty_set U = Empty_set.
Proof.
  split; apply Extensionality_Ensembles; split; intros x H.
  - destruct H as [x Hfull HU]. exact HU.
  - constructor; [constructor | exact H].
  - destruct H as [x Hempty HU]. inversion Hempty.
  - inversion H.
Qed.
