use vstd::prelude::*;
use vstd::arithmetic::div_mod::*;



fn main() {}

verus! {

// A total quotient for callers that use zero to represent an unavailable divisor.
spec fn safe_quotient(x: int, y: int) -> int {
    if y == 0 { 0 } else { x / y }
}

proof fn two_mul_with_bit0(x1: int, y1: int)
    ensures if y1 == 0 { safe_quotient(2 * x1, 2 * y1) == 0 }
            else { safe_quotient(2 * x1, 2 * y1) == safe_quotient(x1, y1) }
{
 if y1 != 0 {
if y1 > 0 {
   lemma_fundamental_div_mod(x1,y1);
   lemma_div_multiples_vanish_fancy(x1/y1, 2*(x1%y1), 2*y1);
   assert(2*x1 == (2*y1)*(x1/y1)+2*(x1%y1)) by (nonlinear_arith) requires x1 == y1*(x1/y1)+(x1%y1);
 } else {
   lemma_fundamental_div_mod(x1,-y1);
   lemma_div_multiples_vanish_fancy(x1/(-y1), 2*(x1%(-y1)), -2*y1);
   assert(2*x1 == (-2*y1)*(x1/(-y1))+2*(x1%(-y1))) by (nonlinear_arith) requires x1 == (-y1)*(x1/(-y1))+(x1%(-y1));
   assert(x1/y1 == -(x1/(-y1))) by (nonlinear_arith) requires y1 < 0;
   assert((2*x1)/(2*y1) == -((2*x1)/(-2*y1))) by (nonlinear_arith) requires y1 < 0;
 }
 }
}

}
