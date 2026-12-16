(** Numbers up to @n@ **)
Require Coq.Lists.List.
Require Import ExtLib.Core.RelDec.
Require Import ExtLib.Tactics.EqDep.
Require Import ExtLib.Tactics.Injection.

Set Implicit Arguments.
Set Strict Implicit.
Set Asymmetric Patterns.

(** `fin n` corresponds to "naturals less than `n`",
    i.e. a finite set of size n
 **)
Inductive fin : nat -> Type :=
| F0 : forall {n}, fin (S n)
| FS : forall {n}, fin n -> fin (S n).

Fixpoint fin_all (n : nat) : list (fin n) :=
  match n as n return list (fin n) with
    | 0 => nil
    | S n => @F0 n :: List.map (@FS _) (fin_all n)
  end%list.

Theorem fin_all_In : forall {n} (f : fin n),
  List.In f (fin_all n).
Proof.
  induction n; intros.
  inversion f.
  remember (S n). destruct f.
  simpl; firstorder.
  inversion Heqn0. subst.
  simpl. right. apply List.in_map. auto.
Qed.

Require Import Coq.Program.Equality.

Definition fin_pred {n} (f : fin (S n)) : option (fin n) :=
  match f in fin k return
    match k with 0 => unit | S m => option (fin m) end
  with
  | @F0 _ => None
  | @FS _ p => Some p
  end.

Theorem fin_case : forall n (f : fin (S n)),
  match fin_pred f with
  | None => f = F0
  | Some p => f = FS p
  end.
Proof.
  intros n f.
  pose proof (fin_all_In f) as H.
  simpl in H.
  destruct H as [H | H].
  - left. symmetry. exact H.
  - apply List.in_map_iff in H.
    destruct H as [f' [H _]].
    right. exists f'. symmetry. exact H.
Qed.
