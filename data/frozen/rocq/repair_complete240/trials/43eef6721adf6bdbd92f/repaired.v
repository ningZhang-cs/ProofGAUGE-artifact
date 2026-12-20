Require Import ZArith.

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat div seq zmodp.
From mathcomp Require Import path choice fintype tuple finset ssralg ssrnum bigop ssrint.

From CoqEAL Require Import hrel param refinements.

Import Refinements.Op.

Section size_seq.

Context (A : Type) (N : Type) `{zero_of N} `{one_of N} `{add_of N}.

Fixpoint size_seq_acc (xs : seq A) (acc : N) : N :=
  if xs is _ :: s then size_seq_acc s (acc + 1)%C else acc.

#[export] Instance size_seq : size_of (seq A) N :=
  fun xs => size_seq_acc xs 0%C.

End size_seq.
Parametricity size_seq.

Lemma size_seqE T (s : seq T) : (@size_seq _ _ 0%N 1%N addn) s = size s.
Proof.
  have H : forall (xs : seq T) acc,
      @size_seq_acc T nat 1%N addn xs acc = acc + size xs.
    elim=> [|x xs IH] acc /=.
      by rewrite addn0.
    rewrite IH.
    change (addn (addn acc 1) (size xs) = addn acc (size xs).+1).
    by rewrite addn1 addSn addnS.
  exact: (H s 0%N).
Qed.
