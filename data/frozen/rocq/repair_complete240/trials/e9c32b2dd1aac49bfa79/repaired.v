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

Lemma size_seqE T (s t : seq T) :
  (@size_seq _ _ 0%N 1%N addn) s = size s /\
  (@size_seq _ _ 0%N 1%N addn) (s ++ t) = size s + size t.
Proof.
  have E (u : seq T) : (@size_seq _ _ 0%N 1%N addn) u = size u.
    elim: u => [|x u IH] //=.
    rewrite IH.
    change (addn (size u) 1 = (size u).+1).
    by rewrite addn1.
  by split; rewrite E ?size_cat.
Qed.
