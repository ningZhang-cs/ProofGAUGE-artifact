From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq fintype.
From Param Require Import Param.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

#[global] Ltac destruct_reflexivity :=
  intros ; repeat match goal with
  | [ x : _ |- _ = _ ] => destruct x; reflexivity; fail
  end.

#[global] Parametricity Tactic := destruct_reflexivity.

(** Automation: for turning [sth_R a b] goals into mere [a = b] goals,
do [suff_eq sth_Rxx]. *)
Ltac suff_eq Rxx :=
  match goal with
  | [ |- ?R ?a ?b ] =>
    let H := fresh in
    suff H : a = b; first (rewrite H; eapply Rxx =>//)
  end.

Require Import ProofIrrelevance. (* for opaque terms *)

(* data types *)
Parametricity option.
Parametricity unit.
Parametricity bool.
#[export] Hint Resolve bool_R_true_R bool_R_false_R : core.
Parametricity nat.
Parametricity list.
Parametricity prod.

Lemma bool_Rxx b : bool_R b b.
Proof. by case: b. Qed.

Fixpoint nat_saturating_sub n k :=
  match n, k with
  | _, 0 => n
  | 0, _ => 0
  | S n', S k' => nat_saturating_sub n' k'
  end.

Lemma nat_Rxx n k : nat_R (nat_saturating_sub n k) (n - k).
Proof.
  revert k; induction n as [|n IH]; intros [|k]; simpl.
  - constructor.
  - constructor.
  - constructor; clear IH; induction n; constructor; assumption.
  - exact (IH k).
Qed.
