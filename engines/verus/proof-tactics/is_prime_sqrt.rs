use vstd::prelude::*;
use vstd::arithmetic::div_mod::*;

fn main() {}

verus! {

spec fn divides(factor: nat, candidate: nat) -> bool {
    candidate % factor == 0
}

spec fn is_prime(candidate: nat) -> bool {
    &&& 1 < candidate
    &&& forall|factor: nat| 1 < factor && factor < candidate ==> !divides(factor, candidate)
}

proof fn lemma_div_exact(n: nat, k: nat)
    requires k > 0, n % k == 0,
    ensures  n == k * (n / k),
{
    lemma_fundamental_div_mod(n as int, k as int);
}

proof fn lemma_mul_mod_zero(k: nat, m: nat)
    requires m > 0,
    ensures  (k * m) % m == 0,
{
    lemma_mod_multiples_basic(k as int, m as int);
    assert((k * m) as int == k as int * m as int) by (nonlinear_arith)
        requires k >= 0, m >= 0;
}

proof fn lemma_factor_bound(candidate: nat, factor: nat)
    requires
        1 < candidate,
        2 <= factor,
        factor * factor > candidate,
        forall|s: nat| 2 <= s < factor ==> !divides(s, candidate),
    ensures
        forall|k: nat| 1 < k < candidate ==> !divides(k, candidate),
{
    assert forall|k: nat| 1 < k < candidate implies !divides(k, candidate) by {
        if k < factor {
        } else {
            if divides(k, candidate) {
                let m: nat = candidate / k;

                lemma_div_exact(candidate, k);
                assert(candidate == k * m);

                assert(m >= 1) by (nonlinear_arith)
                    requires k * m == candidate, candidate > 1, k >= 2;

                assert(m < factor) by (nonlinear_arith)
                    requires k * m == candidate, k >= factor,
                             factor * factor > candidate, k >= 1, m >= 1;

                assert(m >= 2) by (nonlinear_arith)
                    requires k * m == candidate, k >= 2, k < candidate, m >= 1;

                lemma_mul_mod_zero(k, m);
                assert(candidate % m == 0);
                assert(divides(m, candidate));

                assert(2 <= m && m < factor);
                assert(!divides(m, candidate));
            }
        }
    }
}

fn test_prime(candidate: u64) -> (result: bool)
    requires
        1 < candidate,
        candidate < 0x1_0000_0000u64,
    ensures
        result == is_prime(candidate as nat),
{
    let mut factor: u64 = 2;
    let mut found_factor = false;


    while factor < candidate
        invariant
            2 <= factor,
            factor < 0x1_0000_0000u64,
            candidate < 0x1_0000_0000u64,
            1 < candidate,
            !found_factor,
            forall|s: nat| 2 <= s < (factor as nat) ==> !divides(s, candidate as nat),
        decreases candidate - factor,
    {
        assert(factor * factor <= 0xFFFF_FFFE_0000_0001u64) by (nonlinear_arith)
            requires factor < 0x1_0000_0000u64, factor >= 1;

        if factor * factor > candidate {
            proof {
                let cf: nat = factor as nat;
                let cc: nat = candidate as nat;
                let sq: nat = (factor * factor) as nat;
                assert(sq == cf * cf) by (nonlinear_arith)
                    requires sq == (factor * factor) as nat, cf == factor as nat;
                assert(sq > cc);
                assert(cf * cf > cc);
                lemma_factor_bound(cc, cf);
            }
            return true;
        }

        if candidate % factor == 0 {
            proof {
                let cf: nat = factor as nat;
                let cc: nat = candidate as nat;
                let sq: nat = (factor * factor) as nat;
                assert(divides(cf, cc));
                assert(sq == cf * cf) by (nonlinear_arith)
                    requires sq == (factor * factor) as nat, cf == factor as nat;
                assert(sq <= cc);
                assert(cf < cc) by (nonlinear_arith)
                    requires sq <= cc, cf >= 2, cc > 1, sq == cf * cf;
                assert(1 < cf);
            };
            return false;
        }

        proof {
            let sq: nat = (factor * factor) as nat;
            let cc: nat = candidate as nat;
            assert(sq <= cc);
            assert(factor + 1 < 0x1_0000_0000u64) by (nonlinear_arith)
                requires sq <= cc, cc < 0x1_0000_0000u64,
                         sq == (factor * factor) as nat, factor >= 1;
        }
        factor = factor + 1;
    }

    proof {
        let cc = candidate as nat;
        assert(forall|s: nat| 2 <= s < cc ==> !divides(s, cc));
    }
    true
}

}
