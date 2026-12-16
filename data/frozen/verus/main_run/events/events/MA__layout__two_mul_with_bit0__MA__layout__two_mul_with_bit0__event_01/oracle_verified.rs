use vstd::prelude::*;
use vstd::arithmetic::div_mod::*;



fn main() {}

verus! {

proof fn two_mul_with_bit0(x1: int, y1: int)
    requires y1 != 0,
    ensures (2 * x1) / (2 * y1) == x1 / y1,
            (2 * x1) % (2 * y1) == 2 * (x1 % y1)
{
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
 lemma_fundamental_div_mod(x1, y1);
 lemma_fundamental_div_mod(2*x1, 2*y1);
 assert((2*x1) % (2*y1) == 2 * (x1 % y1)) by (nonlinear_arith)
 requires x1 == y1*(x1/y1)+(x1%y1),
  2*x1 == (2*y1)*((2*x1)/(2*y1))+(2*x1)%(2*y1),
  (2*x1)/(2*y1) == x1/y1;
}

}
