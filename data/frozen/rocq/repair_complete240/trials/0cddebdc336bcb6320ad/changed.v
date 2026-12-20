Require Import ZArith.
Require Import Lia.
Require Import PolTac.

Open Scope Z_scope.

Theorem pols_test1 x y :
  x < y -> x + x < y + x.
Proof.
intros.
pols.
auto.
Qed.

Theorem pols_test2 x y :
  y < 0 -> x + y < x.
Proof.
intros.
pols.
auto.
Qed.

Definition paired_product (operands : Z * Z) : Z :=
  (fst operands + snd operands) * (fst operands - snd operands).

Theorem pols_test3 (operands : Z * Z) :
  0 < snd operands * snd operands ->
  paired_product operands < fst operands * fst operands.
Proof.
intros H.
pols.
apply Z.opp_neg_pos.
exact H.
Qed.
