(* JMeq without the [eq] hard-wiring. Meant for use with [Require] only, not [Import]. *)
Require Import Relation_Definitions Setoid.
Require Export Unicode.Utf8 Utf8_core.

(* Identity is supported even when the underlying relation is not reflexive. *)
Inductive R {A: Type} (r: relation A) (x: A): forall B: Type, relation B → B → Prop :=
  | relate y: r x y → R r x A r y
  | relate_identity: R r x A r x.

Lemma reflexive A (x:A) (Ra: relation A) `{!Reflexive Ra}: R Ra x _ Ra x.
Proof. apply relate_identity. Qed.

Lemma symmetric A B (x:A) (Ra: relation A) (Rb: relation B) (y:B) `{!Symmetric Ra}: R Ra x _ Rb y → R Rb y _ Ra x.
Proof. destruct 1. apply relate. symmetry. assumption. apply relate_identity. Qed.

Lemma transitive A B C (Ra: relation A) (Rb: relation B) (Rc: relation C) (a:A) (b:B) (c:C) `{!Transitive Ra}:
  R Ra a _ Rb b → R Rb b _ Rc c → R Ra a _ Rc c.
Proof.
  destruct 1; destruct 1.
  - apply relate. etransitivity; eassumption.
  - apply relate. assumption.
  - apply relate. assumption.
  - apply relate_identity.
Qed.
