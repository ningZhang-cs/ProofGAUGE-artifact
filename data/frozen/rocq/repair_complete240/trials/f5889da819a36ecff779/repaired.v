(* This code is copyrighted by its authors; it is distributed under  *)
(* the terms of the LGPL license (see LICENSE and description files) *)

From Coq Require Import List Lt Wf_nat Inverse_Image.
From Buchberger Require Import Bar OpenIndGoodRel Monomials.

Set Default Proof Using "Type".

Definition DecRel (A : Type) (R : Rel A) :=
  forall x y : A, {R x y} + {~ R x y}.

(* A computational double induction rule *)
Theorem nat_double_ind_set :
 forall R : nat -> nat -> Type,
 (forall n : nat, R 0 n) ->
 (forall n : nat, R (S n) 0) ->
 (forall n m : nat, R n m -> R (S n) (S m)) -> forall n m : nat, R n m.
Proof.
simple induction n; simple induction m; auto.
Qed.

Lemma dec_lt : DecRel nat lt.
Proof.
red in |- *; intros; pattern x, y in |- *.
apply nat_double_ind_set; auto with arith.
intros n; case n; auto with arith.
intros n m H'; case H'; auto with arith.
Qed.

Definition NegRel (A : Type) (R : Rel A) (x y : A) := ~ R x y.

Definition ProdRel (A B : Type) (R : Rel A) (S : Rel B)
  (x y : A * B) := R (fst x) (fst y) /\ S (snd x) (snd y).

Section Dickson.
Context (A B : Type).
Context (lt : Rel A).
Context (R : Rel B).
Context (wfgt : well_founded lt).
Context (declt : DecRel A lt).
Context (wR : WR B R).

Definition leq (a b : A) := ~ lt b a.

Definition GBarlR := GRBar (A * B) (ProdRel A B leq R).

Definition sndL := map (fun p : A * B => snd p).

Definition MinD :=
  Min (A * B) (fun p q : A * B => lt (fst p) (fst q)) (ProdRel A B leq R).

Definition prod_lt (a b : A * B) := lt (fst a) (fst b).

Lemma WFlem1 : well_founded prod_lt.
Proof using wfgt.
unfold prod_lt in |- *; apply wf_inverse_image with (B := A); auto.
Qed.

Lemma lem0 :
 forall (l : list (A * B)) (a : A * B),
 ExistsL B (fun x : B => R x (snd a)) (sndL l) -> MinD l -> GBarlR (a :: l).
Proof using declt.
intros l; elim l; simpl in |- *; auto.
intros a H' H'0; inversion H'.
intros a l0 H' a0 H'0 H'1; inversion H'0.
simpl in H0; simpl in H1; simpl in H.
case (declt (fst a0) (fst a)); intros LtE.
change (GBarlR ((a0 :: nil) ++ (a :: nil) ++ l0)) in |- *; auto.
red in |- *; apply monGRBar; simpl in |- *; auto.
inversion H'1; auto.
red in |- *; red in |- *; apply Base.
apply FoundG.
apply FoundE.
unfold ProdRel in |- *; split; auto.
change (GBarlR ((a0 :: nil) ++ (a :: nil) ++ l0)) in |- *; auto.
red in |- *; apply monGRBar; simpl in |- *; auto.
inversion H'1; simpl in |- *; auto.
apply H'; auto.
Qed.

Lemma lem1aux :
 forall l : list B,
 GoodR B R l -> forall us : list (A * B), l = sndL us -> MinD us -> GBarlR us.
Proof using declt.
intros l; elim l; auto.
intros H'; inversion H'.
intros a l0 H' H'0; inversion H'0; auto.
intros us; elim us; simpl in |- *; auto.
intros; discriminate.
intros a1 l2 H'1 H'2 H'3; inversion H'2.
apply lem0; auto.
rewrite <- H2; rewrite <- H3; auto.
inversion H'3; auto.
intros us; elim us; unfold sndL in |- *; simpl in |- *; auto.
intros; discriminate.
intros a1 l2 H'1 H'2 H'3; inversion H'2.
change (GBarlR (nil ++ (a1 :: nil) ++ l2)) in |- *.
red in |- *; apply monGRBar; simpl in |- *; auto.
apply H'; auto.
inversion H'3; auto.
Qed.

Lemma lem1 :
 forall us : list (A * B), GoodR B R (sndL us) -> MinD us -> GBarlR us.
Proof using declt.
intros us H' H'0.
apply lem1aux with (l := sndL us); auto.
Qed.

Lemma keylem :
 forall bs : list B,
 GRBar B R bs ->
 forall us : list (A * B), bs = sndL us -> MinD us -> GBarlR us.
Proof using wfgt declt.
intros bs H'; elim H'; auto.
intros l H'0 us H'1 H'2.
apply lem1; auto.
rewrite <- H'1; auto.
intros l H'0 H'1 us H'2 H'3; red in |- *.
apply OpenInd with (lt := prod_lt); auto.
exact WFlem1.
intros a H'4.
apply H'1 with (a := snd a); auto.
rewrite H'2; auto.
Qed.

Lemma keylem_cor : WR (A * B) (ProdRel A B leq R).
Proof using wfgt wR declt.
red in |- *; apply keylem with (bs := nil (A:=B)); auto.
red in |- *; auto.
apply nmin; auto.
Qed.

End Dickson.

(* Now we transfer this result to another representation: *)

Lemma leq2le : forall a b : nat, leq nat lt a b -> a <= b.
Proof.
intros.
destruct (Nat.le_gt_cases a b) as [Hlt|Hlt].
auto.
unfold leq in H.
unfold not in H.
case (H Hlt).
Qed.

Definition jj : forall d : nat, mon d :=
  (fix jj (d : nat) : mon d :=
     match d as n return (mon n) with
     | O => n_0
     | S n => c_n n 0 (jj n)
     end).

Theorem jjProp1 : forall (d : nat) (m : mon d), d = 0 -> m = jj d.
Proof.
intros d m; elim m.
simpl in |- *; auto.
intros d0 n m0 H' H'0; inversion H'0.
Qed.

Theorem jjProp2 : jj 0 = n_0.
Proof.
simpl in |- *; auto.
Qed.

Theorem monO_n0 : forall m : mon 0, m = n_0.
Proof.
intros m; rewrite <- jjProp2.
apply jjProp1; auto.
Qed.

Lemma zRV_WR : forall d : nat, d <= 1 -> WR (mon d) (mdiv d).
Proof.
intros [|[|d]] Hbound.
- unfold WR, GRBar.
  apply Ind; intro a.
  apply Ind; intro b.
  apply Base, FoundG, FoundE.
  rewrite (monO_n0 a), (monO_n0 b).
  apply mdiv_nil.
- assert (H0 : WR (mon 0) (mdiv 0)).
  { unfold WR, GRBar.
    apply Ind; intro a. apply Ind; intro b.
    apply Base, FoundG, FoundE.
    rewrite (monO_n0 a), (monO_n0 b). apply mdiv_nil. }
  pose proof (keylem_cor nat (mon 0) lt (mdiv 0) lt_wf dec_lt H0) as H.
  unfold WR in *.
  change (GRBar (mon 1) (mdiv 1) (map (fun p : nat * mon 0 => c_n 0 (fst p) (snd p)) nil)).
  apply subRelGRBar with (R := ProdRel nat (mon 0) (leq nat lt) (mdiv 0)).
  + intros [a x] [b y] [Hab Hxy]. simpl in *. apply mdiv_cons; auto using leq2le.
  + intro m. exists (pmon1 1 m, pmon2 1 m). simpl. symmetry. apply proj_ok.
  + exact H.
- exfalso. apply (Nat.nle_succ_0 d). apply le_S_n. exact Hbound.
Qed.
