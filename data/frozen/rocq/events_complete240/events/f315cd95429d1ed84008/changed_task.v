Require Export Arith.

Theorem mult_lt_compat_l n m p :
  p * n < p * m <-> n < m /\ 0 < p.
Proof.
Admitted.
