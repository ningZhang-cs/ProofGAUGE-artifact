use vstd::prelude::*;
use vstd::arithmetic::div_mod::*;



fn main() {}

verus! {

// Keep numerator and denominator together when scaling a ratio.
spec fn double_ratio(r: (int, int)) -> (int, int) {
    (2 * r.0, 2 * r.1)
}

proof fn two_mul_with_bit0(r: (int, int))
    requires r.1 != 0,
    ensures double_ratio(r).0 / double_ratio(r).1 == r.0 / r.1
{
 let x1 = r.0;
 let y1 = r.1;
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
