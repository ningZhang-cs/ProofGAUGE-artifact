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

Definition prime_free_open (bounds : nat * nat) : Prop :=
  forall p : nat, fst bounds < p /\ p < snd bounds -> ~ prime p.

Theorem upper_bound :
 forall n : nat,
 power 2 7 <= n ->
 prime_free_open (n, 2 * n) ->
 binomial (2 * n) n <
 power (2 * n) (div (sqr (2 * n)) 2 - 1) * power 4 (div (2 * n) 3).
Proof.
From Coq Require Import Lia.
intros n Hn Hprime.
assert (Hn0 : 0 < n) by (simpl in Hn; lia).
assert (Hbig : 2 < n) by (simpl in Hn; lia).
assert (Hb : 0 < binomial (2*n) n).
{ replace (2*n) with (n+n) by lia. apply binomial_lt; lia. }
set (k := div (2*n) 3).
set (s := sqr (2*n)).
assert (Hdivlo : 3*k <= 2*n) by (unfold k; apply div_le; lia).
assert (Hdivhi : 2*n < 3*(1+k)) by (unfold k; apply div_lt; lia).
assert (Hsk : s < k).
{ unfold s. pose proof (sqr_le (2*n)). pose proof (sqr_lt (2*n)).
  simpl in Hn. nia. }
assert (Hk : 1 < k) by (simpl in Hn; nia).
assert (Hs : power 2 4 <= s).
{ unfold s. assert (16*16 <= 2*n) by (simpl in Hn; lia).
  pose proof (sqr_lt (2*n)). change (16 <= sqr (2*n)). nia. }
assert (Hfactor : binomial (2*n) n =
  prod_nm 0 k (fun x => power (prime_dirac x) (power_div (binomial (2*n) n) x))).
{ apply factorization; [exact Hb|]. intros p Hp Hpp Hd.
  assert (Hp2 : p <= 2*n).
  { apply prime_div_factorial_le; [exact Hpp|].
    replace (2*n) with (n+n) by lia. rewrite <- binomial_fact.
    destruct Hd as [q Hq]. replace (2*n) with (n+n) in Hq by lia. exists (q * (factorial n * factorial n)). rewrite Hq. ring. }
  destruct (le_dec p n) as [Hpn|Hpn].
  - assert (Hz : power_div (binomial (2*n) n) p = 0).
    { apply power_div_binomial3; try assumption; lia. }
    pose proof (power_div_not_divides _ _ Hb (lt_prime _ Hpp)) as Hnd.
    rewrite Hz in Hnd. simpl in Hnd. rewrite Nat.mul_1_r in Hnd. contradiction.
  - assert (p < 2*n).
    { destruct (Nat.eq_dec p (2*n)); [subst p|lia].
      exfalso. apply (prime_div_prime 2 (2*n)); try lia.
      - exact (primeb_correct 2).
      - exists n; lia.
      - exact Hpp. }
    exact (Hprime p ltac:(lia) H Hpp). }
rewrite Hfactor.
rewrite (prod_nm_split _ 0 k s Hsk).
assert (Hsmall : prod_nm 0 s (fun x => power (prime_dirac x) (power_div (binomial (2*n) n) x)) <= power (2*n) (div s 2 - 1)).
{ apply prod_prime_le; try assumption; try lia.
  - intros x Hx Hpx. rewrite prime_prime_dirac by exact Hpx.
    apply power_div_binomial1; assumption.
  - intros x Hx Hpx. rewrite not_prime_prime_dirac by exact Hpx.
    rewrite SO_power; auto. }
assert (Hlarge : prod_nm (1 + (0+s)) (k-(1+s)) (fun x => power (prime_dirac x) (power_div (binomial (2*n) n) x)) <= prod_nm 0 k prime_dirac).
{ assert (Hpart : prod_nm (1 + (0+s)) (k-(1+s)) (fun x => power (prime_dirac x) (power_div (binomial (2*n) n) x)) <= prod_nm (1 + (0+s)) (k-(1+s)) prime_dirac).
  { apply prod_nm_le. intros x Hx Hxk.
    destruct (prime_dec x) as [Hpx|Hpx].
    - rewrite prime_prime_dirac by assumption.
      assert (He : power_div (binomial (2*n) n) x <= 1).
      { apply power_div_binomial2; try assumption.
        pose proof (sqr_lt (2*n)). fold s in H. simpl. nia. }
      pose proof (lt_prime x Hpx).
      destruct (power_div (binomial (2*n) n) x) as [|[|e]]; simpl in *; lia.
    - rewrite not_prime_prime_dirac by assumption.
      rewrite SO_power; auto. }
  rewrite (prod_nm_split prime_dirac 0 k s Hsk).
  pose proof (prod_prime_dirac_le_1 s) as Hp0. change (1 <= prod_nm 0 s prime_dirac) in Hp0. nia. }
pose proof (prod_prime_lt k Hk) as Hp. change (prod_nm 0 k prime_dirac < power 4 k) in Hp.
assert (0 < power (2*n) (div s 2 - 1)) by (apply power_lt_O; lia). nia.
Qed.
