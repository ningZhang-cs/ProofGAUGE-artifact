Require Import ZArith.

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat div seq zmodp.
From mathcomp Require Import path choice fintype tuple finset ssralg ssrnum bigop ssrint.

From CoqEAL Require Import hrel param refinements.

Import Refinements.Op.

Section size_seq.

Context (A : Type) (N : Type) `{zero_of N} `{one_of N} `{add_of N}.

#[export] Instance size_seq : size_of (seq A) N := 
  fix size xs := if xs is x :: s then (size s + 1)%C else 0%C.

End size_seq.
Parametricity size_seq.

Definition size_seq_option T (s : option (seq T)) : nat :=
  if s is Some xs then (@size_seq _ _ 0%N 1%N addn) xs else 0%N.

Lemma size_seqE T (s : option (seq T)) :
  @size_seq_option T s = size (odflt [::] s).
Proof.
  case: s => [s|] //=.
  elim: s => [|x s IH] //=.
  rewrite IH.
  change (addn (size s) 1 = (size s).+1).
  by rewrite addn1.
Qed.
