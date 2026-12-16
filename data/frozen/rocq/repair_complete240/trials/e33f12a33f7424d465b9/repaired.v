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

Definition nat_pred_opt n :=
  match n with
  | 0 => None
  | S p => Some p
  end.

Lemma nat_Rxx n : option_R nat_R (nat_pred_opt n) (nat_pred_opt n).
Proof.
case: n => [|n]; first by constructor.
constructor.
by elim: n => [|n IH]; constructor.
Qed.
