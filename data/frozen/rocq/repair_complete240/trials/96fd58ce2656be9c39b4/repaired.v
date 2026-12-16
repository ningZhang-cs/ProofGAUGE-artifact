Require Import Reals.
Require Import PolTac.
Require Import Lra.

Open Scope R_scope.

Definition ordering_margin (x y : R) : R := Rmax 0 (y - x).

Theorem pols_test1 x y :
  0 < ordering_margin x y <-> x < y.
Proof.
  unfold ordering_margin, Rmax.
  destruct (Rle_dec 0 (y - x)); lra.
Qed.
