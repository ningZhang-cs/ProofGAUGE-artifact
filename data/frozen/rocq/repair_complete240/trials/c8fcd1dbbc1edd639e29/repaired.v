Require
  MathClasses.theory.shiftl MathClasses.theory.int_pow.
Require Import
  Coq.QArith.QArith Bignums.BigQ.BigQ
  MathClasses.interfaces.abstract_algebra
  MathClasses.interfaces.integers MathClasses.interfaces.rationals MathClasses.interfaces.additional_operations
  MathClasses.implementations.fast_naturals MathClasses.implementations.fast_integers MathClasses.implementations.field_of_fractions MathClasses.implementations.stdlib_rationals.
Require Export
  MathClasses.implementations.QType_rationals.

Module Import BigQ_Rationals := QType_Rationals BigQ.

(* Embedding of [bigZ] into [bigQ] *)
#[global]
Instance inject_bigZ_bigQ: Cast bigZ bigQ := BigQ.Qz.
#[global]
Instance inject_bigN_bigQ: Cast bigN bigQ := cast bigZ bigQ ∘ cast bigN bigZ.
#[global]
Instance inject_Z_bigQ: Cast Z bigQ := cast bigZ bigQ ∘ cast Z bigZ.

#[global]
Instance: Proper ((=) ==> (=)) inject_bigZ_bigQ.
Proof. intros x y E. unfold_equiv. unfold Qeq. simpl. now rewrite E. Qed.
#[global]
Instance: SemiRing_Morphism inject_bigZ_bigQ.
Proof. repeat (split; try apply _). Qed.

#[global]
Instance: SemiRing_Morphism inject_bigN_bigQ.
Proof. unfold inject_bigN_bigQ. apply _. Qed.
#[global]
Instance: SemiRing_Morphism inject_Z_bigQ.
Proof. unfold inject_Z_bigQ. apply _. Qed.

#[global]
Instance: Proper ((=) ==> (=) ==> (=)) BigQ.Qq.
Proof.
  intros x1 y1 E1 x2 y2 E2.
  do 4 red. simpl.
  case_eq (BigN.eqb x2 BigN.zero); intros Ex2; case_eq (BigN.eqb y2 BigN.zero); intros Ey2.
     reflexivity.
    rewrite E2 in Ex2. edestruct eq_true_false_abs; eassumption.
   rewrite E2 in Ex2. edestruct eq_true_false_abs; eassumption.
  simpl. do 3 red in E1. do 3 red in E2. now rewrite E1, E2.
Qed.

Lemma bigQ_div_bigQq (n : bigZ) (d : bigN) :
  BigQ.Qq n d = 'n / 'd /\
  (BigN.eqb d 0%bigN ≡ false →
   BigQ.to_Q (BigQ.Qq n d) ≡ (BigZ.to_Z n # Z.to_pos (BigN.to_Z d))%Q).
Proof.
  split.
  - unfold_equiv.
  change (BigQ.to_Q (BigQ.Qq n d) == BigQ.to_Q (BigQ.mul (BigQ.Qz n) (BigQ.inv (BigQ.Qz (BigZ.Pos d))))).
  rewrite BigQ.spec_mul, BigQ.spec_inv.
  cbn [BigQ.to_Q].
  change ((if BigN.eqb d BigN.zero then 0 else (BigZ.to_Z n # Z.to_pos (BigN.to_Z d))) == (BigZ.to_Z n # 1) * / (BigN.to_Z d # 1)).
  rewrite BigN.spec_eqb, BigN.spec_0.
  pose proof (BigN.spec_pos d) as H.
  destruct (BigN.to_Z d) eqn:E; simpl in *.
  + unfold Qeq; simpl; ring.
  + unfold Qeq; simpl; ring.
  + change (Gt <> Gt) in H. exfalso. apply H. reflexivity.
  - intros H.
    change (BigN.eqb d BigN.zero ≡ false) in H.
    change ((if BigN.eqb d BigN.zero then 0 else (BigZ.to_Z n # Z.to_pos (BigN.to_Z d))) ≡
      (BigZ.to_Z n # Z.to_pos (BigN.to_Z d)))%Q.
    now rewrite H.
Qed.
