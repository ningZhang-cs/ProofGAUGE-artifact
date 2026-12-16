From mathcomp Require Import all_ssreflect.
From GraphTheory Require Import preliminaries bij digraph sgraph.
From GraphTheory Require Import dom partition coloring.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** * Perfection *)

Definition perfect_mem (G : sgraph) (U : mem_pred G) := 
  [forall (A : {set G} | A \subset U), ω(A) == χ(A)].

Notation perfect U := (perfect_mem (mem U)).

(** relativize as well *)
Definition mimimally_imperfect (G : sgraph) := 
  (ω(G) != χ(G)) && [forall (A : {set G} | A \proper [set: G]), ω(A) == χ(A)].

Section PerfectBasics.
Variables (G : sgraph).
Implicit Types (A B H : {set G}) (P : {set {set G}}).

Lemma sub_perfect A B : A \subset B -> perfect B -> perfect A.
Proof. 
move=> subAB /forall_inP perfB; apply/forall_inP => C subCA. 
apply: perfB. exact: subset_trans _ subAB.
Qed.

Lemma perfect0 : perfect (set0 : {set G}).
Proof. by apply/forall_inP => A; rewrite subset0 => /eqP->; rewrite omega0 chi0. Qed.

Lemma perfectT (F : sgraph) : perfect([set: F]) = perfect(F). 
Proof. by apply: eq_forallb => A; rewrite subsetT subset_predT. Qed.

Lemma perfect_imset (F : sgraph) (i : F ⇀ G) (A : {set F}) : perfect A = perfect(i @: A).
Proof.
apply/idP/idP.
- move/forall_inP => perfIA; apply/forall_inP => B subBA.
  have subBi : B \subset codom i by apply: subset_trans subBA (imset_codom _ _).
  rewrite -[B](can_preimset i) //  -omega_isubgraph -chi_isubgraph; apply perfIA.
  rewrite -(@inj_imsetS _ _ i) // ?can_preimset //. exact: isubgraph_inj.
- move/forall_inP => perfA; apply/forall_inP => B ?.
  by rewrite (omega_isubgraph i) (chi_isubgraph i); apply/perfA/imsetS.
Qed.

Lemma perfect_induced H : perfect (induced H) = perfect H.
Proof. 
pose i := induced_isubgraph H.
by rewrite -perfectT (perfect_imset i) /= imset_valT setE. 
Qed.

Section Iso.
Variables (F : sgraph) (i : F ≃ G).

Let i_mono : {mono i : x y / x -- y}.
Proof. by move => x y; rewrite edge_diso. Qed.

Let i_inj : injective i.
Proof. by apply: (can_inj (g := i^-1)) => x; rewrite bijK. Qed.

Let i' : F ⇀ G := ISubgraph i_inj i_mono.

Lemma diso_perfect  (A : {set F}) : 
  perfect A = perfect (i @: A).
Proof. by rewrite (perfect_imset i'). Qed.

Lemma diso_perfectT : perfect F = perfect G.
Proof. by rewrite -!perfectT diso_perfect imset_bijT. Qed.

End Iso.

(** Here we prove the "strong elimination" and the "weak introduction"
lemmas for perfect graphs. Both are used in the proof of the Lovasz
replication lemma, and the strong introduction is used again in the
proof of the WPGT. *)

Lemma perfectEstrong (U H : {set G}) (v : G) :
  perfect U -> H \subset U -> v \in H -> 
  exists S, [/\ stable S, S \subset H, v \in S & [forall K in maxcliques H, S :&: K != set0]].
Proof.
move=> perfG subHU vH. have/eqP := forall_inP perfG _ subHU. 
case: chiP => P /andP[partP stabP] optP E. pose S := pblock P v. 
have vP : v \in cover P by rewrite (cover_partition partP) vH.
have SP : S \in P by rewrite pblock_mem // vP.
have SH : S \subset H by rewrite -(cover_partition partP); apply: bigcup_sup SP.
exists S; rewrite SH mem_pblock vP (forall_inP stabP) //; split => //.
apply: contra_eqT (E) => /forall_inPn/= [K maxK]; rewrite negbK setI_eq0 => disjK.
have colP' : coloring (P :\ S) (H :\: S) by apply: coloringD1 => //; apply/andP;split.
rewrite eqn_leq negb_and -!ltnNge; apply/orP;right.
have ωH : ω(H) <= ω(H :\: S). 
{ rewrite -(card_maxclique maxK) clique_bound //. 
  move: maxK; rewrite !inE -andbA => /and3P[K1 -> _]. 
  by rewrite subsetD K1 disjoint_sym disjK. }
apply: leq_ltn_trans ωH _. apply: leq_ltn_trans (omega_leq_chi _) _.
by apply: leq_ltn_trans (color_bound colP') _; rewrite [#|P|](cardsD1 S) SP.
Qed.

Lemma perfectIweak (U : {set G}) : 
  (forall H : {set G}, H \subset U -> H != set0 -> 
   exists S : {set G}, [/\ stable S, S \subset H & [forall K in maxcliques H, S :&: K != set0]]) 
  -> perfect U.
Proof.
move=> ex_stable; apply/forall_inP => /= H.
elim/card_ind : H => H IH subHU.
have [->|HD0] := eqVneq H set0; first by rewrite omega0 chi0.
have [S [stabS subSH /forall_inP cutS]] := ex_stable H subHU HD0.
rewrite eqn_leq omega_leq_chi /=. 
case: {-}_ /(omegaP H) => /= K maxK.
have cardHS : #|H :\: S| < #|H|. 
{ rewrite cardsDS // ltn_subrL; move/set0Pn : (cutS K maxK) => [x /setIP[xS _]].
  by apply/andP; split; apply/card_gt0P; exists x => //; apply: (subsetP subSH). }
apply: leq_trans (chiD1 _ stabS) _.
rewrite -(eqP (IH _ _ _)) //; first exact: omega_cut. 
by rewrite subDset subsetU // subHU orbT.
Qed.

End PerfectBasics.

(** needs generalized version of diso_perfect *)
Lemma diso_perfect_induced (G : sgraph) (U V : {set G}) :
  induced U ≃ induced V -> perfect U -> perfect V.
Proof.
move => i; rewrite -perfect_induced -perfectT (diso_perfect i).
have -> : i @: [set: induced U] = [set: induced V].
{ by apply/setP => x; rewrite !inE -[x](bijK' i) imset_f. }
by rewrite perfectT perfect_induced.
Qed.

(** ** Lovasz Replication Lemma *)

(** *** Single-vertex replication  *)

Definition replicate (G : sgraph) (v : G) := add_node G N[v].

Lemma diso_replicate (G : sgraph) (v : G) : G ≃ @induced (replicate v) [set~ None].
Proof. exact: diso_add_nodeK. Qed.

Arguments Sub : simpl never.

(* [v != v'] would suffice *)
Lemma replication_aux (G : sgraph) (v v' : G) : 
  v -- v' -> N[v] = N[v'] -> perfect [set~ v'] -> perfect G.
Proof.
move => vv' Nvv' perfNv'; rewrite -perfectT; apply: perfectIweak => H _ /set0Pn [z zH].
have [vv'_H|] := boolP ([set v;v'] \subset H); last first.
- have perfNv : perfect [set~ v]. 
  { apply: diso_perfect_induced perfNv'. exact: eq_cln_iso. }
  rewrite subUset !sub1set negb_and => vNH. 
  wlog vNH : v v' vv' {Nvv'} {perfNv'} perfNv {vNH} / v \notin H. 
    by case/orP: vNH => [vNH /(_ v v') |v'NH /(_ v' v)]; apply; rewrite // sgP.
  have [|S [S1 S2 _ S3]] := @perfectEstrong _ [set~ v] H z perfNv _ zH.
    by rewrite subsetC sub1set inE.
  by exists S. 
- have Hvv' : H :\ v' \subset [set~ v'] by rewrite subDset setUCr subsetT.
  have vHv' : v \in H :\ v' by rewrite !inE (sg_edgeNeq vv') (subsetP vv'_H) // !inE eqxx.
  have perfHv : perfect (H :\ v') by apply: sub_perfect perfNv'. 
  have := @perfectEstrong _ [set~ v'] (H :\ v')  v perfNv' Hvv' vHv'.
  move => [S] [stabS subSH vS cutS]; exists S; split => //. 
    exact: subset_trans subSH (subsetDl _ _).
  apply/forall_inP => K maxK. 
  have [v'K|v'NK] := boolP (v' \in K).
  - (* a maximal clique contains every vertex total to it *)
    suff vK : v \in K by apply/set0Pn; exists v; rewrite inE vS vK.
    apply: wlog_neg => v'NK.
    apply: maxclique_opn (maxK) _ ; first by case/setD1P : vHv'.
    apply/subsetP => x xK; case: (eqVneq x v) => [xv|xDv]; first by rewrite -xv xK in v'NK.
    rewrite opn_cln Nvv' !inE xDv -implyNb sgP; apply/implyP => xDv'.
    by rewrite (maxclique_clique maxK).
  - suff: K \in maxcliques (H :\ v') by move/(forall_inP cutS).
    by apply: maxclique_disjoint => //; rewrite disjoint_sym disjoints1.
Qed.

Lemma replication (G : sgraph) (v : G) : perfect G -> perfect (replicate v).
Proof.
move => perfG; apply: (@replication_aux (replicate v) (Some v) None).
- by rewrite /edge_rel/= v_in_clneigh. (* fixme: name! *)
- by apply/setP => -[x|] ; rewrite !inE /edge_rel//= ?v_in_clneigh ?Some_eqE ?in_cln 1?eq_sym.
- by rewrite -perfect_induced -(diso_perfectT (diso_replicate v)).
Qed.

(** *** Multiple simultaneous replicatsions - the Lovasz Graph *)

Section LovaszGraph.
Variables (G : sgraph) (m : G -> nat).

Definition LovaszRel (u v : Σ x : G, 'I_(m x)) := 
  if tag u == tag v then u != v else tag u -- tag v.

Lemma LovaszRel_sym : symmetric LovaszRel.
Proof.
by move=> u v; rewrite /LovaszRel [tag u == _]eq_sym [u == v]eq_sym sgP.
Qed.

Lemma LovaszRel_irrefl : irreflexive LovaszRel.
Proof. by move => [x i]; rewrite /LovaszRel/= !eqxx. Qed.

Definition Lovasz := SGraph LovaszRel_sym LovaszRel_irrefl.

Lemma Lovasz_tag_clique (K : {set Lovasz}) : 
  clique K -> clique (tag @: K).
Proof.
move => clK ? ? /imsetP[[x n] xnK ->] /imsetP[[y o] yoK ->] /= xDy.
have := clK _ _ xnK yoK; rewrite -tag_eqE/tag_eq/= (negbTE xDy) => /(_ isT).
by rewrite /edge_rel/=/LovaszRel/= (negbTE xDy).
Qed.

Lemma Lovasz_tag_stable (S : {set Lovasz}) : 
  stable S -> stable (tag @: S).
Proof.
move/stableP => stabS. 
apply/stableP => ? ? /imsetP[[/= u x] S1 ->] /imsetP[[/= v y] S2 ->].
have [<-|uDv] := eqVneq u v; first by rewrite sgP.
by have := stabS _ _ S1 S2; rewrite {1}/edge_rel/=/LovaszRel/= (negbTE uDv).
Qed.

Lemma Lovasz_tag_inj (S : {set Lovasz}) : 
  stable S -> {in S &, injective tag}.
Proof. 
move=> /stableP stabS [/= u x] [/= v y] uS vS uv; subst v; apply:eq_sigT => /=.
apply: contraNeq (stabS _ _ uS vS) => xDy.
by rewrite /edge_rel/=/LovaszRel/= eqxx -tag_eqE/tag_eq/= tagged_asE eqxx /=.
Qed.

Lemma Lovasz_stable_card (S : {set Lovasz}) :
  stable S -> #|tag @: S| = #|S|.
Proof. move=> stabS. rewrite card_in_imset //. exact: Lovasz_tag_inj. Qed.

Lemma alpha_Lovasz : α([set: Lovasz]) <= α([set: G]).
Proof.
case: alphaP => S /maxstabset_stable => stabS.
rewrite -(Lovasz_stable_card stabS); apply: stabset_bound.
by rewrite inE subsetT Lovasz_tag_stable.
Qed.

End LovaszGraph.

From mathcomp Require Import ssrint.
Local Notation "⟨ x , m ⟩" := (existT _ x m).

Definition ord_eq n := (inj_eq (@ord_inj n)).

Definition lovasz_map (G : sgraph) (m' m : G -> nat)
    (f : forall x, 'I_(m' x) -> 'I_(m x)) (u : Lovasz m') : Lovasz m :=
  match u with existT x i => existT _ x (f x i) end.

Lemma lovasz_map_inj (G : sgraph) (m' m : G -> nat)
    (f : forall x, 'I_(m' x) -> 'I_(m x)) :
    (forall x, injective (f x)) -> injective (lovasz_map f).
Proof.
move=> inj_f [x i] [y j] /= E.
have xy : x = y := congr1 (@tag _ _) E; subst y.
apply: eq_sigT => /=; apply: (inj_f x).
move/eqP: E; rewrite -tag_eqE /tag_eq /= eqxx tagged_asE /=.
by move/eqP.
Qed.

Lemma lovasz_map_embedding (G : sgraph) (m' m : G -> nat)
    (f : forall x, 'I_(m' x) -> 'I_(m x)) :
    (forall x, injective (f x)) -> Lovasz m' ⇀ Lovasz m.
Proof.
move=> inj_f; apply: (@ISubgraph (Lovasz m') (Lovasz m) (lovasz_map f)).
- exact: lovasz_map_inj.
- move=> u v; change (LovaszRel (lovasz_map f u) (lovasz_map f v) = LovaszRel u v).
  rewrite /LovaszRel (inj_eq (@lovasz_map_inj G m' m f inj_f)).
  by case: u => x i; case: v => y j.
Defined.

Lemma isubgraph_Lovasz (G : sgraph) (m k : G -> nat) :
  exists i : Lovasz m ⇀ Lovasz (fun x => k x + m x),
    forall x (j : 'I_(m x)), i (existT _ x j) = existT _ x (rshift (k x) j).
Proof.
move=> le_m.
pose f (u : Lovasz m') : Lovasz m :=
  match u with
  | existT x i => existT _ x (Ordinal (leq_trans (ltn_ord i) (le_m x)))
  end.
have injf : injective f.
  move=> [x i] [y j] e.
  have xy : x = y := congr1 (@tag _ _) e.
  subst y; apply: eq_sigT => /=.
  apply/val_inj.
  have e' := congr1 (fun u : Lovasz m => val (tagged u)) e.
  exact: e'.
apply: (ISubgraph injf) => u v.
have tagf w : tag (f w) = tag w by case: w.
rewrite /edge_rel /= /LovaszRel.
by rewrite !tagf (inj_eq injf).
Qed.
