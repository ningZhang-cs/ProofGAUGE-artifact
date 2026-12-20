From Coq Require Import RelationClasses.

From mathcomp Require Import all_ssreflect.
From GraphTheory Require Import edone preliminaries digraph.
From GraphTheory Require Import sgraph treewidth set_tac.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope quotient_scope.
Set Bullet Behavior "Strict Subproofs". 

(** * Minors *)

Definition minor_map (G H : sgraph) (phi : G -> option H) := 
  [/\ (forall y : H, exists x : G, phi x = Some y),
     (forall y : H, connected (phi @^-1 Some y)) &
     (forall x y : H, x -- y -> exists x0 y0 : G,
      [/\ x0 \in phi @^-1 Some x, y0 \in phi @^-1 Some y & x0 -- y0])].

Definition minor_rmap (G H : sgraph) (phi : H -> {set G}) :=
  [/\ (forall x : H, phi x != set0),
     (forall x : H, connected (phi x)),
     (forall x y : H, x != y -> [disjoint phi x & phi y]) &
     (forall x y : H, x -- y -> neighbor (phi x) (phi y))].

(** introduction lemma for minor maps, that uses an injection [m : H -> nat] 
to order the vertices and reduce the number of cases when constructing minor
maps from constant graphs (e.g., 'K_5 or 'K_3,3). *)

Lemma ordered_rmap (G H : sgraph) (phi : H -> {set G}) (m : H -> nat) :
  injective m ->
  [/\ forall x : H, phi x != set0, 
     forall x : H, sgraph.connected (phi x),
     forall x y : H, m x < m y -> x != y -> [disjoint phi x & phi y]
   & forall x y : H, m x < m y -> x -- y -> neighbor (phi x) (phi y)]
  -> minor_rmap phi.
Proof.
move => inj_m [P1 P2 P3 P4]; split => //.
- move => i j iNj. 
  wlog iltj: i j iNj / m i < m j; last exact: P3.
  move => W. case: (ltngtP (m i) (m j)) => [||E].
  +  exact: W.
  + by rewrite disjoint_sym; apply: W; rewrite eq_sym.
  + apply: contra_neqT iNj => _. exact: inj_m E. 
- move => i j iNj.
  wlog iltj: i j iNj / m i < m j; last exact: P4.
  move => W. case: (ltngtP (m i) (m j)) => [||E].
  + exact: W.
  + by rewrite neighborC; apply: W; rewrite sgP.
  + apply: contraTT iNj => _. by rewrite (inj_m _ _ E) sgP. 
Qed.
Arguments ordered_rmap [G H phi] m.  

Lemma minor_map_rmap (G H : sgraph) (phi : H -> {set G}) : 
  minor_rmap phi -> minor_map (fun x : G => [pick x0 : H | x \in phi x0]).
Proof.
  set phi' := (fun x => _).
  case => P1 P2 P3 P4. 
  have phiP x x0 : x0 \in phi x = (phi' x0 == Some x).
  { rewrite /phi'. case: pickP => [x' Hx'|]; last by move->. 
    rewrite Some_eqE. apply/idP/eqP => [|<-//]. 
    apply: contraTeq => /P3 D. by rewrite (disjointFr D Hx'). }
  split.
  - move => y. case/set0Pn : (P1 y) => y0. rewrite phiP => /eqP <-. by exists y0.
  - move => y x0 y0. rewrite !inE -!phiP => H1 H2. move: (P2 y _ _ H1 H2). 
    apply: connect_mono => u v. by rewrite /= -!mem_preim !phiP.
  - move => x y /P4/neighborP [x0] [y0] [*]. exists x0;exists y0. by rewrite -!mem_preim -!phiP.
Qed.

Lemma minor_rmap_map (G H : sgraph) (phi : G -> option H) : 
  minor_map phi -> minor_rmap (fun x => [set y | phi y == Some x]).
Proof.
  set phi' := fun _ => _.
  case => P1 P2 P3.
  split.
  - move => x. apply/set0Pn. case: (P1 x) => x0 H0. exists x0. by rewrite !inE H0.
  - move => x u v Hu Hv. move: (P2 x _ _ Hu Hv). 
    apply: connect_mono => a b. by rewrite /= !inE.
  - move => x y. apply: contraNT => /pred0Pn [x0 /= /andP[]].
    by rewrite -Some_eqE !inE => /eqP<-/eqP<-.
  - move => x y /P3 [x0] [y0] [*]. apply/neighborP. exists x0;exists y0. by rewrite !inE !mem_preim. 
Qed.

Lemma rmap_add_edge_sym (G H : sgraph) (s1 s2 : G) (phi : H -> {set G}) :
  @minor_rmap (add_edge s1 s2) H phi -> @minor_rmap (add_edge s2 s1) H phi.
Proof.
  case => [P1 P2 P3 P4]; split => //.
  - move => x. exact/add_edge_connected_sym. 
  - move => x y /P4/neighborP => [[x'] [y'] [A B C]]. 
    apply/neighborP; exists x'; exists y'. by rewrite add_edgeC.
Qed.

Lemma rmap_disjE (G H : sgraph) (phi : H -> {set G}) x i j :
  minor_rmap phi -> x \in phi i -> x \in phi j -> i=j.
Proof.
  move => [_ _ map _] xi. apply contraTeq => iNj. 
  by erewrite (disjointFr (map _ _ iNj)).
Qed.

(** H is a minor of G -- The order allows us to write [minor G] for the
collection of [G]s minors *)
Definition minor (G H : sgraph) : Prop := exists phi : G -> option H, minor_map phi.

Fact minor_of_map (G H : sgraph) (phi : G -> option H): 
  minor_map phi -> minor G H.
Proof. case => *. by exists phi. Qed.

Fact minor_of_rmap (G H : sgraph) (phi : H -> {set G}): 
  minor_rmap phi -> minor G H.
Proof. move/minor_map_rmap. exact: minor_of_map. Qed.

Lemma minorRE G H : minor G H -> exists phi : H -> {set G}, minor_rmap phi.
Proof. case => phi /minor_rmap_map D. eexists. exact: D. Qed.

Lemma minor_rmap_comp (G H K : sgraph) (f : H -> {set G}) (g : K -> {set H}) :
  minor_rmap f -> minor_rmap g -> minor_rmap (fun x => \bigcup_(y in g x) f y).
Proof.
  move => [f1 f2 f3 f4] [g1 g2 g3 g4]. split => [x|x|x1 x2|x1 x2].
  - case/set0Pn: (g1 x) => y Gy; case/set0Pn: (f1 y) => z Fz. 
    by apply/set0Pn; exists z; apply/bigcupP; exists y.
  - move => z1 z2 /bigcupP [y1 y1_g z1_f] /bigcupP [y2 y2_g z2_f].
    have/connectP [p] := (g2 _ _ _ y1_g y2_g). 
    elim: p z1 y1 y1_g z1_f => /= [|y1' p IHp] z1 y1 y1_g z1_f. 
    + move => _ ?; subst. 
      apply: connect_restrict_mono; [exact: bigcup_sup y1_g|exact: f2].
    + rewrite -andbA => /and3P [/andP [H1 H2] H3 H4 H5].
      case/neighborP: (f4 _ _ H3) => a [b] [a_fy1 b_fy1' ab].
      apply: connect_trans (IHp _ _ H2 b_fy1' H4 H5).
      apply: (@connect_trans _ _ a).
      * apply: connect_restrict_mono. apply: bigcup_sup y1_g. exact: f2.
      * apply: connect1 => /=. 
        by rewrite ab andbT (mem_bigcup y1) ?(mem_bigcup y1'). 
  - move/g3 => Dx. apply/disjointP => z. 
    case/bigcupP => y1 y1_g z_fy1; case/bigcupP => y2 y2_g z_fy2.
    suff: y1 != y2 by move/f3/disjointP/(_ z); apply.
    apply: contraTneq y2_g => <-. by rewrite (disjointFr Dx).
  - move/g4/neighborP => [y1] [y2] [Y1 Y2 /f4 /neighborP [z1] [z2] [? ? e]].
    by apply/neighborP; exists z1; exists z2; rewrite (mem_bigcup y1) ?(mem_bigcup y2).
Qed.

Definition compose_minor_maps (G H K : sgraph) (f : G -> option H)
    (g : H -> option K) (fallback : option H) (x : G) : option K :=
  match f x with Some y => g y | None => obind g fallback end.

Lemma minor_map_comp (G H K : sgraph) (f : G -> option H) (g : H -> option K) (fallback : option H) :
  obind g fallback = None -> minor_map f -> minor_map g ->
  minor_map (compose_minor_maps f g fallback).
Proof.
  move => D F Gm.
  have R := minor_rmap_comp (minor_rmap_map F) (minor_rmap_map Gm).
  have E (k : K) :
    (\bigcup_(y in [set h | g h == Some k]) [set x | f x == Some y]) =
    (compose_minor_maps f g fallback) @^-1 Some k.
  { apply/setP => x. apply/bigcupP/idP.
    - move => [y]. rewrite !inE => /eqP Gy /eqP Fx.
      change (compose_minor_maps f g fallback x == Some k).
      by rewrite /compose_minor_maps Fx Gy.
    - move => Hx. rewrite !inE /compose_minor_maps in Hx.
      case Fx: (f x) Hx => [y|] /=; last by rewrite D.
      move => Gy. exists y; rewrite !inE; [exact: Gy | by rewrite Fx]. }
  case: R => R1 R2 R3 R4. split.
  - move => k. have /set0Pn [x] := R1 k. rewrite E !inE => /eqP Hx.
    by exists x.
  - move => k. by move: (R2 k); rewrite E.
  - move => a b /R4 /neighborP [x] [y] [Hx Hy Hxy].
    exists x, y. by move: Hx Hy; rewrite !E.
Qed.
