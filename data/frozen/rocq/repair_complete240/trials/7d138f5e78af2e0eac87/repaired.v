(* JMeq without the [eq] hard-wiring. Meant for use with [Require] only, not [Import]. *)
Require Import Relation_Definitions Setoid.
Require Export Unicode.Utf8 Utf8_core.

(* Edge evidence is packaged so that its representation can evolve independently. *)
Record Edge {A:Type} (r:relation A) (x y:A) : Prop := mkEdge { edge_holds : r x y }.

Inductive R {A: Type} (r: relation A) (x: A): forall B: Type, relation B → B → Prop :=
  relate y: Edge r x y → R r x A r y.

Lemma reflexive A (x:A) (Ra: relation A) `{!Reflexive Ra}: R Ra x _ Ra x.
Proof. apply relate. constructor. reflexivity. Qed.

Lemma symmetric A B (x:A) (Ra: relation A) (Rb: relation B) (y:B) `{!Symmetric Ra}: R Ra x _ Rb y → R Rb y _ Ra x.
Proof. destruct 1 as [y [Hxy]]. apply relate. constructor. symmetry. assumption. Qed.

Lemma transitive A B C (Ra: relation A) (Rb: relation B) (Rc: relation C) (a:A) (b:B) (c:C) `{!Transitive Ra}:
  R Ra a _ Rb b → R Rb b _ Rc c → R Ra a _ Rc c.
Proof.
  intros Hab Hbc.
  destruct Hab as [y [Hab]].
  destruct Hbc as [z [Hbc]].
  apply relate.
  constructor.
  etransitivity; eassumption.
Qed.
