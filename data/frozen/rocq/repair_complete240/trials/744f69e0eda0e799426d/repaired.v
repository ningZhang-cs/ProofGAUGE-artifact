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

Fixpoint map_present@{uT uU} {T : Type@{uT}} {U : Type@{uU}}
         (f : T -> option U) (ls : list T) : list U :=
  match ls with
  | nil => nil
  | x :: xs => match f x with
               | Some y => y :: map_present f xs
               | None => map_present f xs
               end
  end.

Lemma Forall_map
: forall (T : Type) (U : Type) (f : T -> option U)
         (P : U -> Prop) ls,
    Forall P (map_present f ls) <->
    Forall (fun x => match f x with Some y => P y | None => True end) ls.
Proof.
  intros T U f P ls.
  induction ls as [|x xs IH]; simpl.
  - split; constructor.
  - destruct (f x) as [y|] eqn:Hx; simpl.
    + split; intro H; inversion H; subst.
      * constructor; [simpl; rewrite Hx; assumption | apply IH; assumption].
      * constructor; [simpl in H2; rewrite Hx in H2; exact H2 | apply IH; assumption].
    + split; intro H.
      * constructor; [simpl; rewrite Hx; exact I | apply IH; exact H].
      * inversion H; subst. apply IH; assumption.
Qed.
