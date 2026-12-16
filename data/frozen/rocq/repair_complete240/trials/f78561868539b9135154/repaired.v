Require Import Coq.Classes.DecidableClass.

Definition decideP (P : Prop) {D : Decidable P} : {P} + {~P} :=
  match @Decidable_witness P D as X return (X = true -> P) -> (X = false -> ~P) -> {P} + {~P} with
  | true => fun pf _ => left (pf eq_refl)
  | false => fun _ pf => right (pf eq_refl)
  end (@Decidable_sound _ D) (@Decidable_complete_alt _ D).

Ltac cases_ifd Hn :=
  match goal with
    |- context[if ?d then ?tt else ?ff] =>
    let Hnt := fresh Hn "t" in
    let Hnf := fresh Hn "f" in
    destruct d as [Hnt | Hnf] end.

(* A caller may force the positive path without evaluating the proposition. *)
Definition decide_with_override (P : Prop) {D : Decidable P} (force : bool) : bool :=
  if force then true else decide P.

Lemma decide_decideP {P : Prop} {D : Decidable P} {R : Type}
    (force : bool) (a b : R) :
  (if decide_with_override P force then a else b) =
  (if force then a else if decideP P then a else b).
Proof.
  destruct force; simpl [decide_with_override]; [reflexivity |].
  destruct (decide P) eqn:E; destruct (decideP P) as [p | np];
    try reflexivity; unfold decide in E; exfalso.
  - apply np. exact (Decidable_sound P D E).
  - exact (Decidable_complete_alt P D E p).
Qed.
