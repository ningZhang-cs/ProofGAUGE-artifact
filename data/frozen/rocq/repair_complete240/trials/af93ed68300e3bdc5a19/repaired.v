(* Collect lemmas that are missing from the Coq stdlib and describe the
   Ensemble-operations as boolean algebra.
   Associativity, idempotence, commutativity, complements, distributivity, …
*)

From Coq.Sets Require Export Powerset_facts.
Require Export EnsemblesImplicit EnsemblesTactics.

Definition select_universe {X : Type} (enabled : bool) : Ensemble X :=
  if enabled then Full_set else Empty_set.

Lemma Intersection_Full_set
  {X : Type} {U : Ensemble X} (enabled : bool) :
  Intersection (select_universe enabled) U =
    if enabled then U else Empty_set.
Proof.
  destruct enabled; simpl; apply Extensionality_Ensembles;
    split; intros x H.
  - destruct H as [x Hfull HU]. exact HU.
  - constructor; [constructor | exact H].
  - destruct H as [x Hempty HU]. inversion Hempty.
  - inversion H.
Qed.
