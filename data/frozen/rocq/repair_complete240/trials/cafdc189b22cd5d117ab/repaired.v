Require Import Coq.Lists.List.
Require Coq.Classes.EquivDec.
Require Import ExtLib.Core.RelDec.
Require Import ExtLib.Structures.Monoid.
Require Import ExtLib.Structures.Reducible.
Require ExtLib.Data.Nat.
Require Import ExtLib.Tactics.Consider.
Require Import ExtLib.Tactics.Injection.

Set Implicit Arguments.
Set Strict Implicit.
Set Universe Polymorphism.

Section EqDec.
  Universe u.
  Variable T : Type@{u}.
  Variable EqDec_T : EquivDec.EqDec _ (@eq T).

  Global Instance EqDec_list@{} : EquivDec.EqDec _ (@eq (list T)).
  Proof.
    red. unfold Equivalence.equiv, RelationClasses.complement.
    intros.
    change (x = y -> False) with (x <> y).
    decide equality. eapply EqDec_T.
  Qed.
End EqDec.

(* Specialized induction rules *)
Lemma list_ind_singleton@{u}
: forall {T : Type@{u}} (P : list T -> Prop)
         (Hnil : P nil)
         (Hsingle : forall t, P (t :: nil))
         (Hcons : forall t u us, P (u :: us) -> P (t :: u :: us)),
    forall ls, P ls.
Proof.
  induction ls; eauto.
  destruct ls. eauto. eauto.
Qed.

Lemma list_rev_ind@{u}
  : forall (T : Type@{u}) (P : list T -> Prop),
    P nil ->
    (forall l ls, P ls -> P (ls ++ l :: nil)) ->
    forall ls, P ls.
Proof.
  clear. intros. rewrite <- rev_involutive.
  induction (rev ls).
  apply H.
  simpl. auto.
Qed.

Section AllB.
  Universe u.
  Variable T : Type@{u}.
  Variable p : T -> bool.

  Fixpoint allb@{} (ls : list T) : bool :=
    match ls with
      | nil => true
      | l :: ls =>
        if p l then allb ls else false
    end.

  Fixpoint anyb@{} (ls : list T) : bool :=
    match ls with
      | nil => false
      | l :: ls =>
        if p l then true else anyb ls
    end.
End AllB.

Definition map_or_default@{uT uU} {T : Type@{uT}} {U : Type@{uU}}
           (default : U) (f : T -> U) (ls : list T) : list U :=
  match ls with nil => default :: nil | _ => List.map f ls end.

Lemma Forall_map
: forall (T : Type) (U : Type) (default : U)
         (f : T -> U) (P : U -> Prop) ls,
    Forall P (map_or_default default f ls) <->
    match ls with
    | nil => P default
    | _ => Forall (fun x => P (f x)) ls
    end.
Proof.
  intros T U default f P ls.
  assert (Hmap : forall l, Forall P (List.map f l) <->
                           Forall (fun x => P (f x)) l).
  { induction l as [|x xs IH]; simpl.
    - split; intro H; constructor.
    - split; intro H; inversion H; subst; constructor.
      + assumption.
      + apply IH; assumption.
      + assumption.
      + apply IH; assumption. }
  destruct ls as [|x xs]; simpl.
  - split; intro H.
    + inversion H; assumption.
    + constructor; [assumption | constructor].
  - specialize (Hmap (x :: xs)). simpl in Hmap. exact Hmap.
Qed.
