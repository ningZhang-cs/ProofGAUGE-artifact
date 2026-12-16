Require Import Lia.
Require Import ZArith.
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

Theorem pols_test2 (x y : Z) :
  (y < 0)%Z -> (x + y < x)%Z.
Proof.
  intros H.
  exfalso.
  exact (N.nlt_0_r y H).
Qed.
