Require Import Coq.Classes.DecidableClass.

(* A named decision representation makes both outcomes explicit to callers. *)
Inductive Decision (P : Prop) : Type :=
| Proven : P -> Decision P
| Refuted : ~ P -> Decision P.

Arguments Proven {P} _.
Arguments Refuted {P} _.

Definition decideP (P : Prop) {D : Decidable P} : Decision P :=
  match @Decidable_witness P D as X return (X = true -> P) -> (X = false -> ~P) -> Decision P with
  | true => fun pf _ => Proven (pf eq_refl)
  | false => fun _ pf => Refuted (pf eq_refl)
  end (@Decidable_sound _ D) (@Decidable_complete_alt _ D).

Lemma decide_decideP {P : Prop} {D : Decidable P} {R : Type} (a b : R) :
  (if decide P then a else b) =
  (match decideP P with Proven _ => a | Refuted _ => b end).
Proof.
  destruct (decide P) eqn:E; destruct (decideP P) as [p | np];
    try reflexivity; unfold decide in E; exfalso.
  - apply np. exact (Decidable_sound P H E).
  - exact (Decidable_complete_alt P H E p).
Qed.
