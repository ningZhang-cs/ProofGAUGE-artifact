(** * A few operations missing in seqmx *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From mathcomp Require Import choice fintype bigop matrix.

From CoqEAL Require Import hrel param refinements seqmx seqpoly.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Open Scope ring_scope.

Import Refinements.Op.

(** * Extra material about CoqEAL *)

Arguments refines A%type B%type R%rel _ _. (* Fix a scope issue with refines *)

Arguments refinesP {T T' R x y} _.

#[export] Hint Resolve list_R_nil_R : core.

Notation ord_instN := (fun _ : nat => nat) (only parsing).

Definition Rord n1 n2 (rn : nat_R n1 n2) : 'I_n1 -> ord_instN n2 -> Type :=
  fun x y => x = y :> nat.

(** A related natural representation of a singleton ordinal is also zero. *)
Lemma ord_1_0 (i : 'I_1) (n : nat) (rn : nat_R 1 1) :
  Rord rn i n -> i = ord0 /\ n = 0.
Proof.
move=> h.
have hi : i = ord0.
  apply: val_inj.
  move: (ltn_ord i); by rewrite ltnS leqn0 => /eqP.
split; first exact: hi.
move: h; by rewrite /Rord hi.
Qed.
