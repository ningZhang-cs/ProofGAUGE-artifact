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

(* Callers without a decision procedure can use an explicit fallback. *)
Definition decide_optional (P : Prop) (d : option (Decidable P)) : option bool :=
  match d with
  | Some inst => Some (@decide P inst)
  | None => None
  end.

Lemma decide_decideP {P : Prop} (d : option (Decidable P)) {R : Type}
    (a b fallback : R) :
  (match decide_optional P d with
   | Some true => a | Some false => b | None => fallback end) =
  (match d with
   | Some inst => if @decideP P inst then a else b
   | None => fallback end).
Proof.
  destruct d as [inst |]; [| reflexivity].
  simpl. destruct (@decide P inst) eqn:E; destruct (@decideP P inst) as [p | np];
    try reflexivity; unfold decide in E; exfalso.
  - apply np. exact (Decidable_sound P inst E).
  - exact (Decidable_complete_alt P inst E p).
Qed.
