Require Import
  Coq.Classes.Morphisms MathClasses.interfaces.abstract_algebra.

Class Pow A B := pow : A → B → A.
Infix "^" := pow : mc_scope.
Notation "(^)" := pow (only parsing) : mc_scope.
Notation "( x ^)" := (pow x) (only parsing) : mc_scope.
Notation "(^ n )" := (λ x, x ^ n) (only parsing) : mc_scope.
#[global]
Instance: Params (@pow) 3 := {}.

(* If we make [nat_pow_proper] a subclass, Coq is unable to find it.
However, if we make a global instance in theory.nat_pow, it works? *)
Class NatPowSpec A B (pw : Pow A B) `{Equiv A} `{Equiv B} `{One A} `{Mult A} `{Zero B} `{One B} `{Plus B} := {
  nat_pow_proper : Proper ((=) ==> (=) ==> (=)) (^) ;
  nat_pow_0 : ∀ x, x ^ 0 = 1 ;
  nat_pow_S : ∀ x n, x ^ (1 + n) = x * x ^ n
}.

Class IntPowSpec A B (pow : Pow A B) `{Equiv A} `{Equiv B} `{Zero A} `{One A} `{Mult A} `{Zero B} `{One B} `{Plus B} := {
  int_pow_proper : Proper ((=) ==> (=) ==> (=)) (^) ;
  int_pow_0 : ∀ x, x ^ 0 = 1 ;
  int_pow_base_0 : ∀ (n : B), n ≠ 0 → 0 ^ n = 0 ;
  int_pow_S : ∀ x n, x ≠ 0 → x ^ (1 + n) = x * x ^ n
}.

Class ShiftL A B := shiftl: A → B → A.
Infix "≪" := shiftl (at level 33, left associativity) : mc_scope.
Notation "(≪)" := shiftl (only parsing) : mc_scope.
Notation "( x ≪)" := (shiftl x) (only parsing) : mc_scope.
Notation "(≪ n )" := (λ x, x ≪ n) (only parsing) : mc_scope.
#[global]
Instance: Params (@shiftl) 3 := {}.

Class ShiftLSpec A B (sl : ShiftL A B) `{Equiv A} `{Equiv B} `{One A} `{Plus A} `{Mult A} `{Zero B} `{One B} `{Plus B} := {
  shiftl_proper : Proper ((=) ==> (=) ==> (=)) (≪) ;
  shiftl_0 :> RightIdentity (≪) 0 ;
  shiftl_S : ∀ x n, x ≪ (1 + n) = 2 * x ≪ n
}.

Lemma shiftl_spec_from_nat_pow `{SemiRing A} `{SemiRing B} `{!NatPowSpec A B pw} (sl : ShiftL A B) :
  (∀ x n, x ≪ n = x * 2 ^ n) → ShiftLSpec A B sl.
Proof.
  pose proof nat_pow_proper.
  intros spec. split.
    intros ? ? E1 ? ? E2.
    rewrite 2!spec.
    now rewrite E1, E2.
   intro x. rewrite spec, nat_pow_0. now apply right_identity.
  intros x n. rewrite 2!spec. rewrite nat_pow_S.
  now rewrite ?associativity, (commutativity x 2).
Qed.

Class ShiftFactorSpec `{SemiRing A} `{SemiRing B} (factor : B → A) := {
  shift_factor_proper : Proper ((=) ==> (=)) factor;
  shift_factor_0 : factor 0 = 1;
  shift_factor_S : ∀ n, factor (1 + n) = 2 * factor n
}.

Definition int_pow_shift_factor `{One A} `{Plus A} `{Pow A B} : B → A :=
  λ n, 2 ^ n.

Lemma int_pow_shift_factor_spec `{SemiRing A} `{!PropHolds ((2:A) ≠ 0)}
  `{SemiRing B} `{!IntPowSpec A B ip} :
  ShiftFactorSpec (@int_pow_shift_factor A _ _ B ip).
Proof.
  split.
  - intros x y E. unfold int_pow_shift_factor. pose proof int_pow_proper.
    now rewrite E.
  - apply int_pow_0.
  - intro n. apply int_pow_S, prop_holds.
Qed.

Lemma shiftl_spec_from_int_pow `{SemiRing A} `{SemiRing B}
  (factor : B → A) `{!ShiftFactorSpec factor} (sl : ShiftL A B) :
  (∀ x n, x ≪ n = x * factor n) → ShiftLSpec A B sl.
Proof.
  pose proof int_pow_proper.
  intros spec. split.
  - intros ? ? E1 ? ? E2.
    rewrite 2!spec.
    now rewrite E1, E2.
  - intro x. rewrite spec, int_pow_0. now apply right_identity.
  - intros x n. rewrite 2!spec. rewrite int_pow_S by solve_propholds.
    now rewrite ?associativity, (commutativity x 2).
Qed.
