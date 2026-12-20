Require Export Arith.

Definition scale (p n : nat) : nat := p * n + n.

Theorem mult_lt_compat_l n m p : n < m -> scale p n < scale p m.
Proof.
Admitted.
