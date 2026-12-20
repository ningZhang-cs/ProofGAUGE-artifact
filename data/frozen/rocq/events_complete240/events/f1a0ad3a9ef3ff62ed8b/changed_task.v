Require Export Arith.

Theorem mult_lt_compat_l n m p :
  n < m -> p * n <= p * m /\ (0 < p -> p * n < p * m).
Proof.
Admitted.
