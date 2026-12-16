---
name: verus-proof-guide
description: Verus formal verification proof patterns and common pitfalls
globs: "**/*.rs"
---

# Verus Proof Guide

## 1. CRITICAL RULES

### Rule 1: Specialized solver modes do NOT propagate context
`by(nonlinear_arith)`, `by(bit_vector)`, and `by(integer_ring)` blocks are verified in isolation.
- All variable facts must be explicitly listed in the `requires` clause of the assert-by block.
- Facts from the outer function's `requires`, preceding assertions, or local bindings are NOT available.
```rust
// WRONG — solver cannot see that x > 0
fn foo(x: u64) requires x > 0 {
    assert(x * 2 > 0) by(nonlinear_arith);  // FAILS
}
// CORRECT
fn foo(x: u64) requires x > 0 {
    assert(x * 2 > 0) by(nonlinear_arith)
        requires x > 0;  // explicitly pass the fact
}
```

### Rule 2: by(bit_vector) extra restrictions
- Cannot use spec functions inside the block — must inline their definitions.
- Cannot use `const` variables — use intermediate `let ghost` variables.
- Must use `add`, `sub`, `mul` instead of `+`, `-`, `*` for arithmetic.
- Only works with fixed-width types (`u8`, `u16`, `u32`, `u64`, `i8`, `i16`, `i32`, `i64`).
```rust
let ghost g = MY_CONST;
assert(g & 0xFF == g % 256) by(bit_vector)
    requires g == MY_CONST;
```

### Rule 3: by(compute_only) requires all values concrete at compile time
- Cannot have runtime variables that aren't known at compile time.
- For exhaustive range-checking over a type:
```rust
assert forall |x: u8| 0 <= x < 256 implies P(x) by(compute_only);
```

### Rule 4: Loops are verified in isolation
- Loops do NOT inherit the surrounding proof context.
- All needed facts must appear as loop `invariant` clauses.
- Pre-loop assertions are not available inside the loop body.
- Loop invariants must be strong enough to prove the postcondition after the loop exits.

### Rule 5: Quantifier triggers
- Z3 needs trigger patterns to instantiate universally quantified formulas.
- If no ground term matches a trigger pattern, the quantifier is never instantiated.
- Fix: add `assert` statements that create ground terms matching trigger patterns.
- Do NOT use trigger patterns from the failing assertion itself — use ones from axioms, preconditions, or spec function bodies.
```rust
// Create a ground term to trigger instantiation of a forall about seq indexing
let _ = seq[i];  // triggers forall |j| 0 <= j < seq.len() implies P(seq[j])
```

### Rule 6: assert-forall uses `implies` keyword, NOT `==>`
```rust
// CORRECT
assert forall |x: int| condition(x) implies property(x) by {
    // proof body — here x is bound and condition(x) is assumed
};
// WRONG — will not compile
assert forall |x: int| condition(x) ==> property(x) by { ... };
```

### Rule 7: Opaque functions require explicit reveal
- Functions marked `#[verifier::opaque]` have hidden bodies — the solver sees only the signature.
- Must call `reveal(function_name)` before any assertion that depends on the body.
```rust
reveal(my_opaque_fn);
assert(my_opaque_fn(x) == expected);
```

### Rule 8: Recursive functions have fuel limit (default = 1)
- Use `reveal_with_fuel(func_name, n)` to unfold `n` times.
- Or use `by(compute_only)` for full recursive unfolding on concrete constants.
- `decreases` clause must come AFTER `ensures` in the function signature.

### Rule 9: integer_ring handles only int equalities
- Only handles `int` type — no `nat`, `u32`, etc.
- Only handles equalities modulo divisors — no inequalities (`>`, `<`, `>=`, `<=`).
- Cannot handle division.
- Function body MUST be empty when using `by(integer_ring)` or `#[verifier::integer_ring]`.
```rust
proof fn lemma_mul_comm(a: int, b: int)
    ensures a * b == b * a
    by(integer_ring)
{}  // body must be empty
```

### Rule 10: `decreases` clause positioning
- Must appear strictly AFTER `requires` and `ensures` in function/method signatures.
- Must be non-negative and strictly decrease on all recursive/loop paths.
```rust
fn factorial(n: nat) -> (result: nat)
    requires n >= 0
    ensures result >= 1
    decreases n  // AFTER requires and ensures
{ ... }
```

---

## 2. ERROR → STRATEGY Quick Reference

| Error | Strategy | Key Reference |
|---|---|---|
| **AssertFail** (with `*`, `/`, `%`) | `by(nonlinear_arith)` with explicit `requires` | Rule 1 |
| **AssertFail** (with `&`, `\|`, `^`, `<<`, `>>`) | `by(bit_vector)` with inlined spec fns | Rule 2 |
| **AssertFail** (with `forall`) | Transform to `assert forall \|x\| ... implies ... by { }` | Rule 6 |
| **AssertFail** (with `=~=` or collection `==`) | Extensional equality: prove len/dom first, then pointwise | Pattern E |
| **AssertFail** (general) | Check: case analysis? induction? trigger? reveal? | Patterns B–D |
| **PreCondFail** | Assert each precondition separately before the call site | — |
| **PostCondFail** | Assert each postcondition separately at function end | — |
| **InvFailFront** | Check initial values satisfy invariant; remember loop isolation | Rule 4 |
| **InvFailEnd** | Loop body doesn't maintain invariant; add intermediate assertions | Rule 4 |
| **ArithmeticFlow** | Add bounds proof before the overflowing operation; use `as` cast with range proof | — |
| **MismatchedType** | Use explicit casts: `as int`, `as nat`, `as u32`, etc. | — |
| **BitVAssertFail** | `by(bit_vector)` with explicit `requires`; no spec fns inside | Rule 2 |
| **TerminationFail** | Add or fix `decreases` clause | Rule 10 |
| **LoopNoDec** | Add `decreases` clause to loop after invariant | Rule 10 |

---

## 3. PROOF PATTERNS

### Pattern A: Nonlinear Arithmetic
Split complex expressions into binary sub-expressions and prove each step:
```rust
// To prove: a * b * c >= 0 given a >= 0, b >= 0, c >= 0
assert(a * b >= 0) by(nonlinear_arith)
    requires a >= 0, b >= 0;
assert(a * b * c >= 0) by(nonlinear_arith)
    requires a * b >= 0, c >= 0;
```
Always include ALL needed variable bounds in `requires`.

### Pattern B: Proof by Induction
```rust
proof fn lemma_sum(n: nat)
    ensures sum(n) == n * (n + 1) / 2
    decreases n  // after ensures
{
    if n == 0 {
        // base case — trivial
    } else {
        lemma_sum((n - 1) as nat);  // inductive hypothesis
        // now the solver knows sum(n-1) == (n-1)*n/2
    }
}
```
- Identify the recursive structure and decreasing measure.
- Base case: directly assert the property.
- Inductive case: make the recursive call to establish the inductive hypothesis, then assert.

### Pattern C: Trigger Instantiation
When a universally quantified fact exists but the solver doesn't use it:
1. Find the trigger pattern (from function preconditions, axiom ensures, or spec fn bodies).
2. Create a ground term matching the trigger:
```rust
// If trigger is seq[i], create the ground term:
let _ = seq[i];
// If trigger is f(x), create:
assert(f(x) == f(x));  // identity assertion creates the ground term
```
3. Chain triggers: one instantiation may produce terms that trigger another quantifier.

### Pattern D: Case Analysis
Use `if-else` or `match` to split into cases. In each branch, the condition is assumed:
```rust
proof fn lemma(x: int)
    ensures abs(x) >= 0
{
    if x >= 0 {
        // solver knows x >= 0 here
    } else {
        // solver knows x < 0 here
    }
}
```
Check for opaque functions that may need `reveal()` inside branches.

### Pattern E: Extensional Equality (Seq / Set / Map)
Use `=~=` for extensional equality. Prove element-wise:
```rust
// Sequences: prove length then pointwise
assert(s1.len() == s2.len());
assert forall |i: int| 0 <= i < s1.len() implies s1[i] == s2[i] by {
    // per-element proof
};
assert(s1 =~= s2);

// Maps: prove domain then pointwise
assert(m1.dom() =~= m2.dom());
assert forall |k: Key| m1.dom().contains(k) implies m1[k] == m2[k] by {
    // per-key proof
};
assert(m1 =~= m2);

// Sets: prove bidirectional containment
assert forall |x: T| s1.contains(x) implies s2.contains(x) by { ... };
assert forall |x: T| s2.contains(x) implies s1.contains(x) by { ... };
assert(s1 =~= s2);
```

### Pattern F: Bit Vector Proofs
```rust
// Inline spec fn definitions — cannot call spec fns inside by(bit_vector)
// Pass constants via ghost variables
let ghost g_mask: u32 = MASK_CONST;
assert(x & g_mask == x % (g_mask + 1)) by(bit_vector)
    requires
        g_mask == MASK_CONST,
        x <= MAX_VAL;
```
Use `add(a, b)`, `sub(a, b)`, `mul(a, b)` for arithmetic inside bit_vector blocks.

### Pattern G: Compute (Exhaustive Evaluation)
Replace all variables with concrete constants, or quantify over bounded ranges:
```rust
// Direct concrete evaluation
assert(factorial(10) == 3628800) by(compute_only);

// Exhaustive range check
assert forall |x: u8| 0 <= x < 256 implies lookup_table(x) < 100 by(compute_only);
```

---

## 4. COMMON GOTCHAS

1. **`ensures` on closures**: Closures in Verus need `ensures` on the closure itself, not the enclosing function.
2. **`nat` vs `int` vs `usize`**: Spec code uses `nat`/`int`; exec code uses `u32`/`u64`/`usize`. Cast with `as`.
3. **Sequence indexing**: `seq[i]` requires `0 <= i < seq.len()` — always prove bounds first.
4. **View (`@`)**: Use `.view()` or `@` to get the abstract spec view of exec-mode collections (e.g., `vec.view()` or `vec@`).
5. **`proof fn` vs `spec fn`**: `proof fn` can have `requires`/`ensures` and contain assertions; `spec fn` is pure and total (no side effects, no requires).
6. **Ghost vs Tracked**: `Ghost<T>` for specification-only values (freely duplicable); `Tracked<T>` for linear/resource values that must be consumed exactly once.
7. **broadcast use**: To bring broadcast lemma groups into scope: `broadcast use group_name;` — needed when auto-triggered lemmas aren't firing.
8. **Multiset extensional equality**: Use `=~=` but may need to prove `m1.count(x) == m2.count(x)` for all x.
9. **Overflow in exec code**: All arithmetic in exec code is checked for overflow. Prove bounds before operations, or use `add`/`sub`/`mul` with explicit overflow proofs.
10. **String/char handling**: Verus has limited string support. Prefer sequences of bytes or chars for verification.
