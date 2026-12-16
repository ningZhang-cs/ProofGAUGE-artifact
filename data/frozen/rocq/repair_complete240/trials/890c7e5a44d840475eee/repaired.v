Require Import Classical.

Declare Scope ordinal_scope.

Inductive Ordinal : Type :=
  | ordS : Ordinal -> Ordinal
  | ord_sup: forall {I:Type}, (I->Ordinal) -> Ordinal.

(*
Fixpoint ord_le (alpha beta:Ordinal) : Prop :=
  match alpha with
  | ordS alpha =>
                  (fix gt_alpha (beta:Ordinal) : Prop :=
                  match beta with
                  | ordS beta => ord_le alpha beta
                  | ord_sup J beta => exists j:J,
                    gt_alpha (beta j)
                  end) beta
  | ord_sup I0 alpha => forall i:I0, ord_le (alpha i) beta
  end.
*)

Inductive ord_le : Ordinal -> Ordinal -> Prop :=
  | ord_le_respects_succ: forall alpha beta:Ordinal,
    ord_le alpha beta -> ord_le (ordS alpha) (ordS beta)
  | ord_le_S_sup: forall (alpha:Ordinal) (J:Type)
    (beta:J->Ordinal) (j:J), ord_le (ordS alpha) (beta j) ->
    ord_le (ordS alpha) (ord_sup beta)
  | ord_sup_minimal: forall (I:Type) (alpha:I->Ordinal)
    (beta:Ordinal), (forall i:I, ord_le (alpha i) beta) ->
                    ord_le (ord_sup alpha) beta.

Definition ord_lt (alpha beta:Ordinal) :=
  ord_le (ordS alpha) beta.
Definition ord_eq (alpha beta:Ordinal) :=
  ord_le alpha beta /\ ord_le beta alpha.
Definition ord_ge (alpha beta:Ordinal) :=
  ord_le beta alpha.
Definition ord_gt (alpha beta:Ordinal) :=
  ord_lt beta alpha.

Open Scope ordinal_scope.
Notation "alpha < beta" := (ord_lt alpha beta) : ordinal_scope.
Notation "alpha <= beta" := (ord_le alpha beta) : ordinal_scope.
Notation "alpha == beta" := (ord_eq alpha beta)
  (at level 70) : ordinal_scope.
Notation "alpha > beta" := (ord_gt alpha beta) : ordinal_scope.
Notation "alpha >= beta" := (ord_ge alpha beta) : ordinal_scope.

Lemma ord_le_respects_succ_converse: forall alpha beta:Ordinal,
  ordS alpha <= ordS beta -> alpha <= beta.
Proof.
intros.
inversion_clear H.
assumption.
Qed.

Lemma ord_le_S_sup_converse: forall (alpha:Ordinal)
  (J:Type) (beta:J->Ordinal), ordS alpha <= ord_sup beta ->
  exists j:J, ordS alpha <= beta j.
Proof.
intros.
inversion H.
exists j.
assumption.
Qed.

Lemma ord_sup_minimal_converse: forall (I:Type)
  (alpha:I->Ordinal) (beta:Ordinal),
  ord_sup alpha <= beta -> forall i:I, alpha i <= beta.
Proof.
intros.
inversion H.
Require Import Eqdep.
apply inj_pair2 in H2.
destruct H2.
apply H3.
Qed.

Definition ord_zero : Ordinal := ord_sup (fun e : Empty_set => match e with end).

Lemma ord_le_zero_elim: forall alpha gamma, alpha <= ord_zero -> alpha <= gamma.
Proof.
  intro alpha; induction alpha as [alpha IH | I f IH]; intros gamma H.
  - apply ord_le_S_sup_converse in H. destruct H as [e _]. destruct e.
  - apply ord_sup_minimal. intro i. apply IH.
    eapply ord_sup_minimal_converse; eauto.
Qed.

Lemma ord_le_trans: forall alpha beta gamma:Ordinal,
  alpha <= beta -> (beta <= gamma \/ beta = ord_zero) -> alpha <= gamma.
Proof.
  intros alpha beta gamma H [Hle | Hz].
  2: { subst beta. eapply ord_le_zero_elim; eauto. }
  revert gamma Hle.
  induction H as [alpha beta H IH | alpha J beta j H IH | I alpha beta H IH].
  - intros gamma Hle.
    induction gamma as [gamma IHgamma | J delta IHdelta].
    + apply ord_le_respects_succ. apply IH.
      apply ord_le_respects_succ_converse in Hle. exact Hle.
    + apply ord_le_S_sup_converse in Hle as [j Hj].
      apply (ord_le_S_sup alpha J delta j). apply IHdelta. exact Hj.
  - intros gamma Hle. apply IH.
    apply (ord_sup_minimal_converse J beta gamma Hle j).
  - intros gamma Hle. apply ord_sup_minimal. intro i.
    apply IH. exact Hle.
Qed.
