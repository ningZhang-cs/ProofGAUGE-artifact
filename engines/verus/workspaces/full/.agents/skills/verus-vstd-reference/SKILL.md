---
name: verus-vstd-reference
description: Verus vstd standard library axioms and lemmas for Seq, Set, Map
globs: "**/*.rs"
---

# USAGE RULES

1. **broadcast axiom** (marked `broadcast proof` in vstd): automatically available when trigger expression appears. DO NOT call these — they fire automatically.
2. **broadcast proof**: needs trigger expression to appear in scope. Just ensure the trigger term exists.
3. **lemma function** (marked `proof fn` in vstd): must be explicitly called. Can only be called in proof blocks or ghost code.

# Seq Quick Reference

## Creation & Basic Ops (open specs)

- `Seq::empty() -> Seq<A>` — empty sequence, `.len() == 0`
- `Seq::new(len: nat, f: impl Fn(int) -> A) -> Seq<A>` — create from function
- `s.len() -> nat` — length
- `s[i]` or `s.index(i: int) -> A` — element access, requires `0 <= i < s.len()`
- `s.push(a: A) -> Seq<A>` — append element
- `s.update(i: int, a: A) -> Seq<A>` — functional update at index
- `s + t` or `s.add(t: Seq<A>) -> Seq<A>` — concatenation

## Key Axioms (auto-available, do NOT call)

- `axiom_seq_empty_len`: `Seq::<A>::empty().len() == 0`
- `axiom_seq_push_len`: `#[trigger] s.push(a).len() == s.len() + 1`
- `axiom_seq_push_index_same`: when `i == s.len()`, `#[trigger] s.push(a)[i] == a`
- `axiom_seq_push_index_diff`: when `0 <= i < s.len()`, `s.push(a)[i] == s[i]`
- `axiom_seq_update_len`: `#[trigger] s.update(i,a).len() == s.len()`
- `axiom_seq_update_same`: when `i == j`, `#[trigger] s.update(i,a)[j] == a`
- `axiom_seq_update_diff`: when `i != j`, `s.update(i,a)[j] == s[j]`
- `axiom_seq_add_len`: `#[trigger] (s1+s2).len() == s1.len() + s2.len()`
- `axiom_seq_add_index`: `(s1+s2)[i]` == `s1[i]` if `i < s1.len()`, else `s2[i - s1.len()]`
- `axiom_seq_ext_equal`: if same len and all elements equal → `s1 =~= s2`
- `axiom_seq_new_len`: `#[trigger] Seq::new(n,f).len() == n`
- `axiom_seq_new_index`: `#[trigger] Seq::new(n,f)[i] == f(i)` when `0 <= i < n`

## Subsequence Ops

- `s.subrange(from: int, to: int) -> Seq<A>` — slice `[from..to)`, len == `to - from`
- `s.take(n: int) -> Seq<A>` — first n elements, same as `s.subrange(0, n)`
- `s.skip(n: int) -> Seq<A>` — drop first n, same as `s.subrange(n, s.len())`
- `s.last() -> A` — last element, requires `s.len() > 0`

## Key Axioms for Subrange

- `axiom_seq_subrange_len`: `#[trigger] s.subrange(from,to).len() == to - from`
- `axiom_seq_subrange_index`: `#[trigger] s.subrange(from,to)[i] == s[from + i]`

## Commonly Used Lemmas (must call explicitly)

- `lemma_seq_push_index_last(s, a)`: `s.push(a)[s.len() as int] == a`
- `lemma_seq_subrange_is_subsequence(s, from, to)`: subrange properties
- `lemma_seq_filter_len(s, f)`: filtered seq length `<= s.len()`
- `lemma_seq_contains_is_member(s, x)`: membership equivalence
- `lemma_seq_add_counts(s1, s2, val)`: count after concatenation

# Set Quick Reference

## Basic Ops

- `Set::empty() -> Set<A>` — empty set
- `s.contains(a: A) -> bool` — membership
- `s.insert(a: A) -> Set<A>` — add element
- `s.remove(a: A) -> Set<A>` — remove element
- `s.len() -> nat` — cardinality (requires `s.finite()`)

## Set Operations

- `s1.union(s2) -> Set<A>` — union
- `s1.intersect(s2) -> Set<A>` — intersection
- `s1.difference(s2) -> Set<A>` — set difference
- `s1.subset_of(s2) -> bool` — subset check
- `s.finite() -> bool` — finiteness predicate

## Key Axioms (auto-available)

- `axiom_set_empty`: `!Set::<A>::empty().contains(a)`
- `axiom_set_insert_same`: `#[trigger] s.insert(a).contains(a) == true`
- `axiom_set_insert_different`: when `a != b`, `s.insert(a).contains(b) == s.contains(b)`
- `axiom_set_remove_same`: `#[trigger] s.remove(a).contains(a) == false`
- `axiom_set_remove_different`: when `a != b`, `s.remove(a).contains(b) == s.contains(b)`
- `axiom_set_union`: `s1.union(s2).contains(a) == (s1.contains(a) || s2.contains(a))`
- `axiom_set_intersect`: `s1.intersect(s2).contains(a) == (s1.contains(a) && s2.contains(a))`
- `axiom_set_difference`: `s1.difference(s2).contains(a) == (s1.contains(a) && !s2.contains(a))`
- `axiom_set_ext_equal`: if `forall a: s1.contains(a) == s2.contains(a)` → `s1 =~= s2`

## Key Set Lemmas (must call)

- `lemma_set_insert_finite(s, a)`: insert preserves finite
- `lemma_set_remove_finite(s, a)`: remove preserves finite
- `lemma_set_insert_len(s, a)`: `s.insert(a).len() == s.len() + if s.contains(a) { 0 } else { 1 }`
- `lemma_set_remove_len(s, a)`: similar for remove

# Map Quick Reference

## Basic Ops

- `Map::empty() -> Map<K,V>` — empty map
- `m.dom() -> Set<K>` — domain (set of keys)
- `m.contains_key(k: K) -> bool` — same as `m.dom().contains(k)`
- `m[k]` or `m.index(k: K) -> V` — lookup, requires `m.contains_key(k)`
- `m.insert(k: K, v: V) -> Map<K,V>` — insert/update
- `m.remove(k: K) -> Map<K,V>` — remove key

## Key Axioms (auto-available)

- `axiom_map_empty`: `!Map::<K,V>::empty().dom().contains(k)`
- `axiom_map_insert_domain`: `#[trigger] m.insert(k,v).dom().contains(k2)` — k2==k → true, k2!=k → same as m
- `axiom_map_insert_same`: `m.insert(k,v)[k] == v`
- `axiom_map_insert_different`: when `k1 != k2`, `m.insert(k1,v)[k2] == m[k2]`
- `axiom_map_remove_domain`: `m.remove(k).dom().contains(k2)` — k2==k → false, else same
- `axiom_map_ext_equal`: if same domain and all values equal → `m1 =~= m2`
