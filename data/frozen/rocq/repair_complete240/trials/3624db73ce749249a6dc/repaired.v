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


(***********************************************************************
    Proof of Bertrand's conjecture: Bertrand.v
                                         Laurent.Thery@inria.fr (2002)
  *********************************************************************)
From Coq Require Export RIneq.
From Coq Require Import Wf_nat Ranalysis Rtrigo ArithRing Lra Lia.
From Bertrand Require Export Raux PowerBinomial Check128 PrimeDirac.

(** Upper Bound for (binonial 2n n) *)

Definition upper_bound_value (n : nat) : nat :=
  power (2 * n) (div (sqr (2 * n)) 2 - 1) *
  power 4 (div (2 * n) 3) + n.

Theorem upper_bound :
 forall n : nat,
 power 2 7 <= n ->
 (forall p : nat, n < p -> p < 2 * n -> ~ prime p) ->
 binomial (2 * n) n < upper_bound_value n.
Proof.
intros n Hn Hnone.
assert (Hn128 : 128 <= n) by (change (128 <= n) in Hn; exact Hn).
assert (Hpos : 0 < n) by lia.
assert (Hb : 0 < binomial (2*n) n).
{ replace (2*n) with (n+n) by lia. apply binomial_lt; lia. }
assert (Hs16 : 16 <= sqr (2*n)).
{ change (sqr 256 <= sqr (2*n)). apply sqr_mono; lia. }
assert (Hd : 3 * div (2*n) 3 <= 2*n) by (apply div_le; lia).
assert (Hd' : 2*n < 3 * (1 + div (2*n) 3)) by (apply div_lt; lia).
assert (Hs : sqr (2*n) < div (2*n) 3).
{ pose proof (sqr_le (2*n)); nia. }
assert (Hbig : forall p, 2*n < p -> prime p -> ~ divides p (binomial (2*n) n)).
{ intros p Hp Hprime Hdiv. assert (Hfac : divides p (factorial (2*n))).
  { replace (2*n) with (n+n) by lia. rewrite <- binomial_fact.
    apply divides_trans with (binomial (n+n) n).
    - replace (n+n) with (2*n) by lia. exact Hdiv.
    - exists (factorial n * factorial n); lia. }
  pose proof (prime_div_factorial_le (2*n) p Hprime Hfac); lia. }
assert (Hzero : forall p, div (2*n) 3 < p -> prime p -> power_div (binomial (2*n) n) p = 0).
{ intros p Hp Hprime.
  destruct (le_dec p n) as [Hpn|Hpn].
  - apply power_div_binomial3; try assumption; lia.
  - assert (Hnp : n < p) by lia.
    assert (Hnot : ~ divides p (binomial (2*n) n)).
    { destruct (le_dec p (2*n)) as [Hlim|Hlim].
      - assert (p < 2*n).
        { assert (p <> 2*n).
          { intro Heq. destruct Hprime as [Hp1 Hp2].
          assert (Hdiv2 : divides 2 p).
          { exists n. lia. }
          assert (p = 2) by (apply Hp2; [exact Hdiv2|lia]). lia. } lia. }
        exfalso; exact (Hnone p Hnp H Hprime).
      - apply Hbig; auto; lia. }
    pose proof (power_div_divides (binomial (2*n) n) p Hb (lt_prime p Hprime)) as Hdiv.
    destruct (power_div (binomial (2*n) n) p) as [|k] eqn:E; auto.
    exfalso; apply Hnot. apply divides_trans with (power p (S k)); auto.
    simpl. exists (power p k); lia. }
assert (Hnodiv : forall p, div (2*n) 3 < p -> prime p -> ~ divides p (binomial (2*n) n)).
{ intros p Hp Hprime Hdiv.
  pose proof (power_div_not_divides (binomial (2*n) n) p Hb (lt_prime p Hprime)) as Hnot.
  rewrite (Hzero p Hp Hprime) in Hnot. simpl in Hnot. rewrite Nat.mul_1_r in Hnot. contradiction. }
set (f := fun p => power (prime_dirac p) (power_div (binomial (2*n) n) p)).
rewrite (factorization (binomial (2*n) n) (div (2*n) 3) Hb Hnodiv).
fold f.
rewrite (prod_nm_split f 0 (div (2*n) 3) (sqr (2*n)) Hs).
assert (Hsmall : prod_nm 0 (sqr (2*n)) f <= power (2*n) (div (sqr (2*n)) 2 - 1)).
{ apply prod_prime_le; try lia.
  - exact Hs16.
  - unfold f. intros p _ Hp. rewrite prime_prime_dirac by assumption. apply power_div_binomial1; assumption.
  - unfold f. intros p _ Hp. rewrite not_prime_prime_dirac by assumption. apply SO_power. }
assert (Hmid : prod_nm (1 + (0 + sqr (2*n))) (div (2*n) 3 - (1 + sqr (2*n))) f <= prod_nm (1 + (0 + sqr (2*n))) (div (2*n) 3 - (1 + sqr (2*n))) prime_dirac).
{ apply prod_nm_le. intros p Hp Hp'. unfold f.
  destruct (prime_dec p) as [Hprime|Hprime].
  - rewrite prime_prime_dirac by assumption.
    assert (Hpow : 2*n < power p 2).
    { pose proof (sqr_lt (2*n)); simpl in *; nia. }
    pose proof (power_div_binomial2 n p Hprime Hpos Hpow) as He.
    destruct (power_div (binomial (2*n) n) p) as [|[|k]]; simpl in *; try lia.
  - rewrite not_prime_prime_dirac by assumption. rewrite SO_power. lia. }
assert (Hmid' : prod_nm (1 + (0 + sqr (2*n))) (div (2*n) 3 - (1 + sqr (2*n))) prime_dirac <= prod_nm 0 (div (2*n) 3) prime_dirac).
{ rewrite (prod_nm_split prime_dirac 0 (div (2*n) 3) (sqr (2*n)) Hs).
  pattern (prod_nm (1 + (0 + sqr (2*n))) (div (2*n) 3 - (1 + sqr (2*n))) prime_dirac) at 1.
  rewrite <- Nat.mul_1_l. apply Nat.mul_le_mono_r. apply prod_prime_dirac_le_1. }
assert (Hbound :
  prod_nm 0 (sqr (2*n)) f *
    prod_nm (1 + (0 + sqr (2*n))) (div (2*n) 3 - (1 + sqr (2*n))) f <
  power (2*n) (div (sqr (2*n)) 2 - 1) * power 4 (div (2*n) 3)).
{ apply Nat.le_lt_trans with (power (2*n) (div (sqr (2*n)) 2 - 1) * prod_nm 0 (div (2*n) 3) prime_dirac).
  - apply Nat.mul_le_mono; lia.
  - apply Nat.mul_lt_mono_pos_l.
    + apply power_lt_O; lia.
    + apply prod_prime_lt; lia. }
unfold upper_bound_value. lia.
Qed.
