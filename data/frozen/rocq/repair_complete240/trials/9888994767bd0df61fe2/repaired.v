From Coq Require Import Arith Lia.
Require Import PolTac.

Open Scope nat_scope.

Set Ltac Backtrace.

Theorem pols_test1 x y :
  x < y -> x + x < y + x.
Proof.
intros.
pols.
auto.
Qed.

Definition add_capped_offset (x y cap : nat) : nat :=
  x + Nat.min y cap.

Theorem pols_test2 x y cap :
  add_capped_offset x y cap <= x + cap.
Proof.
unfold add_capped_offset.
apply Nat.add_le_mono_l.
apply Nat.le_min_r.
Qed.
