(* This program is free software; you can redistribute it and/or      *)
(* modify it under the terms of the GNU Lesser General Public License *)
(* as published by the Free Software Foundation; either version 2.1   *)
(* of the License, or (at your option) any later version.             *)
(*                                                                    *)
(* This program is distributed in the hope that it will be useful,    *)
(* but WITHOUT ANY WARRANTY; without even the implied warranty of     *)
(* MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the      *)
(* GNU General Public License for more details.                       *)
(*                                                                    *)
(* You should have received a copy of the GNU Lesser General Public   *)
(* License along with this program; if not, write to the Free         *)
(* Software Foundation, Inc., 51 Franklin St, Fifth Floor, Boston, MA *)
(* 02110-1301 USA                                                     *)


(* Contribution to the Coq Library   V6.3 (July 1999)                    *)

(* The set of natural numbers  *)

Require Import Sets.
Require Import Axioms.

Definition Class_succ (E : Ens) : Ens :=
  match E with
  | sup A f => sup (option A) (fun i => match i with
                         | Some a => f a | None => E end)
  end.

(*
Inductive Ord : Ens -> Prop :=
  Oo : (Ord Vide)
| So : (E:Ens)(Ord E)->(Ord (Class_succ E))
| Lo : (E:Ens)((e:Ens)(IN e E)->(Ord e))->(Ord (Union E))
| Eo : (E,E':Ens)(Ord E)->(EQ E E')->(Ord E').

Hints Resolve Oo So Lo : zfc.
*)


Definition Nat : nat -> Ens.
simple induction 1; intros.
exact Vide.
exact (Class_succ X).
Defined.

(*
Theorem Nat_Ord : (n:nat)(Ord (Nat n)).
Induction n; Simpl; Auto with zfc.
Save.
*)

Definition Omega : Ens := sup nat Nat.

Theorem IN_Class_succ : forall E : Ens, IN E (Class_succ E).
Proof.
  intros [A f]. simpl. exists None. change (EQ (sup A f) (sup A f)). apply EQ_refl.
Qed.

Theorem INC_Class_succ : forall E : Ens, INC E (Class_succ E).
Proof.
  intros [A f] X H. simpl in *. destruct H as [a H].
  exists (Some a). exact H.
Qed.

Hint Resolve IN_Class_succ INC_Class_succ: zfc.


Theorem IN_Class_succ_or :
 forall E E' : Ens, IN E' (Class_succ E) -> EQ E E' \/ IN E' E.
Proof.
intros E E' H.
unfold Class_succ in H.
destruct (Union_IN _ _ H) as [A [HA HE]].
destruct (Paire_IN E (Sing E) A HA) as [HAE | HAS].
- right. exact (IN_sound_right E' A E HAE HE).
- left. apply EQ_sym. apply IN_Sing_EQ.
  exact (IN_sound_right E' A (Sing E) HAS HE).
Qed.
