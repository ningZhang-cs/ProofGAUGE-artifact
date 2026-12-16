Require Import Lia.
Require Import NArith.
Require Import PolTac.

Open Scope N_scope.

Theorem pols_test1 x y :
  x < y -> x + x < y + x.
Proof.
intros.
pols.
auto.
Qed.

Definition capped_add (cap x y : N) : N := N.min cap (x + y).

Theorem pols_test2 cap x y :
  x < capped_add cap x y <-> x < cap /\ 0 < y.
Proof.
  unfold capped_add.
  destruct (N.le_ge_cases cap (x + y)) as [H | H].
  - rewrite N.min_l by exact H. lia.
  - rewrite N.min_r by exact H. lia.
Qed.
