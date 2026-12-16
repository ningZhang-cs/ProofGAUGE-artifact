From mathcomp Require Import all_ssreflect.
From mathcomp Require Export finmap.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Bullet Behavior "Strict Subproofs". 

Open Scope fset_scope.



Lemma fsval_eqF (T:choiceType) (E : {fset T}) (e : E) x : x \notin E -> val e == x = false.
Proof. apply: contraNF => /eqP <-. exact: fsvalP. Qed.

Lemma fsetDDD (T : choiceType) (A B C : {fset T}) : A `\` B `\` (C `\` B) = A `\` (B `|` C).
Proof. apply/fsetP => z. rewrite !inE. by case (z \in B). Qed.

Lemma in_imfsetT (aT : finType) (rT : choiceType) (f : aT -> rT) (x : aT) : 
  f x \in [fset f x | x in aT].
Proof. by rewrite in_imfset. Qed.

Lemma fsetDEl (T : choiceType) (A B : {fset T}) (x : A `\` B) : val x \in A.
Proof. by case/fsetDP : (valP x). Qed.

Lemma fset1UE (T : choiceType) (x a : T) (A : {fset T}) : 
 x \in a |` A ->  (x = a) + (x != a) * (x \in A).
Proof. rewrite !inE. case: (altP (x =P a)) => /=; [by left|by right;split]. Qed.

Lemma fsvalK (T : choiceType) (A : {fset T}) (x : A) (p : fsval x \in A) : Sub (fsval x) p = x.
Proof. exact: val_inj. Qed.

Lemma fsetUDU (T : choiceType) (A B C : {fset T}) : 
  [disjoint A & B] -> (A `|` B) `\` (A `|` C) = B `\` C.
Proof. 
  move => disAC. apply/fsetP => x. rewrite !inE. case Hx : (x \in A) => //=. 
  by rewrite -[x \in B]negbK (fdisjointP disAC) //= andbF. 
Qed.

Lemma cardsDsub (T : choiceType) (A B : {fset T}) : 
  #|` A `\` B | == 0 -> A `<=` B.
Proof. by rewrite -fsetD_eq0 cardfs_eq0. Qed.

Lemma cardsIsub (T : choiceType) (A B : {fset T}) :
  #|`A `&` B| = #|`B| -> B `<=` A.
Proof. move => H. by rewrite cardsDsub // cardfsD fsetIC H subnn. Qed.

Lemma fset1U0 (T : choiceType) (x : T) (A : {fset T}) : x |` A != fset0.
Proof. apply: contraFneq (in_fset0 x) => <-. by rewrite !inE eqxx. Qed.

Lemma fset01 (T : choiceType) (x : T) : [fset x] != fset0.
Proof. by rewrite -[[fset x]]fsetU0 fset1U0. Qed.

Lemma fset1D (T : choiceType) (x:T) (A : {fset T}) : 
  [fset x] `\` A = if x \in A then fset0 else [fset x].
Proof. 
  case: (boolP (x \in A)) => xA. 
  - apply/eqP. by rewrite fsetD_eq0 fsub1set.
  - apply/fsetDidPl. by rewrite fdisjoint1X.
Qed.

Lemma imfset0 (aT rT : choiceType) (f : aT -> rT) : [fset f x | x in fset0] = fset0.
Proof. apply/fsetP => z. rewrite inE. apply: contraTF isT. by case/imfsetP. Qed.

Lemma in_fsep (T : choiceType) (A : {fset T}) (P : pred T) (y : T) : 
  y \in [fset x | x in A & P x] = (y \in A) && (P y).
Proof. 
  apply/imfsetP/andP => /= [[x]|[H1 H2]]; first by rewrite inE => /andP[H1 H2] ->.
  exists y => //. by rewrite inE H1.
Qed.

Lemma imfset_sep (T1 T2 : choiceType) (f : T1 -> T2) (A : {fset T1}) (P : pred T1) : 
  [fset f x | x in [fset x | x in A & P x]] = [fset f x | x in A & P x].
Proof. 
  apply/fsetP => x. apply/imfsetP/imfsetP => /=.
  - case => x0. rewrite in_fsep => /andP [H1 H2] ->. exists x0 => //. by rewrite inE H1.
  - case => x0. rewrite inE => /andP [H1 H2] ->. exists x0 => //. by rewrite in_fset /= inE H1.
Qed.       

(* not used *)
Lemma imfset_comp (T1 T2 T3 : choiceType) (f : T1 -> T2) (g : T2 -> T3) (A : {fset T1}) : 
  [fset (g \o f) x | x in A] = [fset g x | x in [fset f x | x in A]].
Abort.


Lemma imfset1 (aT rT : choiceType) (f : aT -> rT) (z : aT) : 
  [fset f x | x in [fset z]] =  [fset f z].
Proof.
  apply/fsetP => x. rewrite inE. apply/imfsetP/eqP.
  - case => x0 /=. by rewrite inE => /eqP->.
  - move => ->. exists z => //. by rewrite inE.
Qed.

Lemma imfsetU (aT rT : choiceType) (f : aT -> rT) (A B : {fset aT}) : 
  [fset f x | x in A `|` B] =  [fset f x | x in A] `|` [fset f x | x in B].
Proof.
  apply/fsetP => z. rewrite inE. apply/imfsetP/idP.
  - case => x0. rewrite !inE. case/orP => H ->; first by rewrite in_imfset.
    by rewrite [X in _ || X]in_imfset // orbT.
  - case/orP. all:case/imfsetP => z0 /= H ->; exists z0 => //. all: by rewrite !inE H ?orbT.
Qed.
  
Lemma imfset1U (aT rT : choiceType) (f : aT -> rT) (z : aT) (A : {fset aT}) : 
  [fset f x | x in z |` A] =  f z |` [fset f x | x in A].
Proof. by rewrite imfsetU imfset1. Qed.


Arguments fset1Ur [K x a B].
Arguments fset1U1 {K x B}.
Arguments fset1U1 {K x B}.

(** Things that also depend on preliminaries.v *)
From Coq Require Import Relations.Relation_Definitions.
From GraphTheory Require Import edone preliminaries.

Lemma fset2_inv (T : choiceType) (x y x' y' : T) : x != y ->
  [fset x;y] = [fset x';y'] -> (x = x' /\ y = y') + (x = y' /\ y = x').
Proof.
  move => /negbTE D /fsetP H. move: (H x). rewrite !inE eqxx /= => /esym. 
  case/orb_sum => /eqP ?;[left|right]; subst; move: (H y).
  - rewrite !inE eqxx orbT eq_sym D. by move/esym/eqP.
  - rewrite !inE eqxx orbT [y == y']eq_sym D orbF. by move/esym/eqP.
Qed.

(** uses Sigma *)
Lemma fset2_cases (T : choiceType) (x y x' y' : T) : x != y -> x' != y' ->
  let A := [fset x;y] in 
  let B := [fset x';y'] in 
  (A = B) + [disjoint A & B] + (Σ z : T, A `&` B = [fset z]).
Proof.
  move => D D' A B.
  have [CA CB] : #|` A| = 2 /\ #|` B| = 2. 
  { by  rewrite !cardfs2 ?(negbTE D) ?(negbTE D'). }
  move C : (#|` A `&` B|) => n. case: n C => [|[|[|]]] => C.
  - left;right. by rewrite -fsetI_eq0 (cardfs0_eq C).
  - right.
    have E : exists z : T, A `&` B == [fset z].
    { setoid_rewrite <- (rwP eqP). apply/cardfs1P. exact/eqP. }
    exists (xchoose E). apply/eqP. exact: (xchooseP E). 
  - left;left. apply/eqP. 
    by rewrite eqEfsubset !cardsIsub // ?CA ?CB ?[_ `&` A]fsetIC.
  - move/eqP. rewrite eqn_leq [C.+3 <= _]negbTE ?andbF // -leqNgt -addn2.
    apply: leq_trans (leq_addl _ _). rewrite -CA. 
    apply: fsubset_leq_card. exact: fsubsetIl.
Qed.

Lemma imfset_inv (aT : finType) (rT : choiceType) (f : aT -> rT) (y : [fset f x | x in aT]) : 
  Σ x : aT, f x = val y.
Proof. 
  suff E : exists x, f x == val y by exists (xchoose E); rewrite (eqP (xchooseP E)).
  case/imfsetP : (valP y) => /= x _ ->. by exists x.
Qed.

Lemma mem_maxn n m (A : {fset nat}) : n \notin A -> m \notin A -> maxn n m \notin A.
Proof. by case: leqP. Qed.

Lemma maxn_fset2 n m : maxn n m \in [fset n; m].
Proof. case: leqP; by rewrite !in_fset2 eqxx. Qed.
  
Lemma maxn_fsetD n m (A : {fset nat}) : maxn n m \notin A `\` [fset n; m]. 
Proof. by rewrite inE negb_and negbK maxn_fset2. Qed.

Lemma fset2_maxn_neq n m x : x \notin [fset n; m] -> x != maxn n m.
Proof. apply: contraNneq => ->. exact: maxn_fset2. Qed.


(** depends on update *)
Lemma in_eqv_update (aT : choiceType) (rT : Type) (f g : aT -> rT) (E : relation rT) 
  (z : aT) (u v : rT) (A : {fset aT}) : 
  {in A, forall x : aT, E (f x) (g x)} -> E u v -> 
  {in z |` A, forall x : aT, E (f[upd z := u] x) (g[upd z := v] x)}.
Proof.
  move => H Euv k. rewrite !inE. 
  case: (altP (k =P z)) => [-> _|? /= inA]; rewrite !updateE //. exact: H.
Qed.

Lemma eqv_update (aT : eqType) (rT : Type) (f g : aT -> rT) (E : relation rT) z u v : 
  (forall x, E (f x) (g x)) -> E u v -> forall x, E (f[upd z := u] x) (g[upd z := v] x).
Proof. move => H Euv k. case: (altP (k =P z)) => [->|?]; by rewrite !updateE. Qed.


(** Bijections between finite sets *)
From GraphTheory Require Import bij.

(** TOTHINK: how to have simpl keep the [h/h^-1] notation unless the functions actually reduce? *)
Section Bij.
Variable (G : finType) (T : choiceType) (g : G -> T).
Hypothesis g_inj : injective g.
Let vset := [fset g x | x in G].
Definition imfset_bij_fwd (x : G) : vset := Sub (g x) (in_imfsetT g x).
Definition imfset_bij_bwd (x : vset) : G := tag (imfset_inv x).

Lemma can_vset : cancel imfset_bij_fwd imfset_bij_bwd.
Proof. 
  move => x. rewrite /imfset_bij_fwd /imfset_bij_bwd /=. set S := Sub _ _. 
  apply: g_inj. by rewrite (tagged (imfset_inv S)).
Qed.

Lemma can_vset' : cancel imfset_bij_bwd imfset_bij_fwd.
Proof.
  move => [x Hx]. rewrite /imfset_bij_fwd /imfset_bij_bwd. apply: val_inj => /=.
  by rewrite (tagged (imfset_inv [` Hx])).
Qed.

Definition imfset_bij := Bij can_vset can_vset'.

Lemma imfset_bij_bwdE x p : imfset_bij_bwd (Sub (g x) p) = x.
Proof. 
  rewrite /imfset_bij_bwd. set t := imfset_inv _. 
  by move/g_inj : (tagged t).
Qed.

End Bij.

Lemma fresh_bij (T : finType) (E : {fset nat}) (f : bij T E) e :
  bij (if e \in E then T else option T) (e |` E).
Proof.
  case He : (e \in E) => /=.
  - have insE : e |` E = E.
    { apply/fsetP=> x; rewrite !inE.
      case: (x =P e) => [->|_] //=; by rewrite He. }
    by rewrite insE.
  - pose g (x : option T) := if x is Some y then val (f y) else e.
  have ginj : injective g.
  { move=> [x|] [y|] /=; rewrite /g /=.
    - move=> H; have Hxy : f x = f y := val_inj H. by rewrite (@bij_injective _ _ f _ _ Hxy).
    - move=> H; have Hx : val (f x) \in E := valP (f x).
      change (is_true (fsval (f x) \in E)) in Hx; by rewrite H He in Hx.
    - move=> H; have Hy : val (f y) \in E := valP (f y).
      change (is_true (fsval (f y) \in E)) in Hy; by rewrite -H He in Hy.
    - by []. }
  have imageE : [fset g x | x in [finType of option T]] = e |` E.
  { apply/fsetP=> z; rewrite inE; apply/imfsetP/orP.
    - case=> [[x|]] _ /= ->; rewrite /g /=.
      + right; exact: (valP (f x)).
      + left; by rewrite inE eqxx.
    - case=> [/= /fset1P ->|zE].
      + exists None; first by rewrite inE. by rewrite /g.
      + exists (Some (f^-1 (Sub z zE))); first by rewrite inE.
        by rewrite /g /= bijK'. }
  rewrite -imageE. exact: (imfset_bij ginj).
Qed.
