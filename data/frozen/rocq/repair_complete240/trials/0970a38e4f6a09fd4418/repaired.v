(* Collect lemmas that are missing from the Coq stdlib and describe the
   Ensemble-operations as boolean algebra.
   Associativity, idempotence, commutativity, complements, distributivity, …
*)

From Coq.Sets Require Export Powerset_facts.
Require Export EnsemblesImplicit EnsemblesTactics.

Lemma Intersection_Full_set
  {X : Type} {U V : Ensemble X} :
  Included U V -> Intersection V U = U.
Proof.
  intro HUV.
  apply Extensionality_Ensembles; split; intros x H.
  - destruct H as [x _ H]; exact H.
  - split; [apply HUV |]; exact H.
Qed.
