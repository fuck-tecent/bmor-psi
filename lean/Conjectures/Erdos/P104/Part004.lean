import Mathlib
import Conjectures.Erdos.P104.Part003

/-
Part of the port of ThVerg/open-math-agents pull request 269990 (commit c19bd9660dc4312f930cf59a0560577b1fa053fa,
Apache License, Version 2.0), modified: comments removed and split into parts. See Conjectures.Erdos.P104.
-/


noncomputable section

section
open MvPolynomial
open scoped Classical
section
namespace RC.FR
namespace Forms
open Filter in
lemma cubicRoot(f:RP) (hd:f.natDegree=3):
  ∃t,f.eval t=0:=by
 let g:=f*f.comp (-Polynomial.X)
 have hd':(f.comp (-Polynomial.X)).natDegree=3:=by
  simp[Polynomial.natDegree_comp,hd]
 have hg:0<g.degree:=by
  apply Polynomial.natDegree_pos_iff_degree_pos.mp
  have nf:f≠0:=by intro h;simp[h] at hd
  have nf':f.comp (-Polynomial.X)≠0:=by intro h;simp[h] at hd'
  unfold g
  rw[Polynomial.natDegree_mul nf nf',hd,hd']
  decide
 have hn:g.leadingCoeff<=0:=by
  unfold g
  rw[Polynomial.leadingCoeff_mul,Polynomial.comp_neg_X_leadingCoeff_eq,hd]
  nlinarith[sqNN f.leadingCoeff]
 have hl:=g.tendsto_atBot_of_leadingCoeff_nonpos hg hn
 obtain⟨u,hu,hu'⟩:=((evGe 0).and
  (hl.eventually (eventually_le_atBot 0))).exists
 have hp:0<=g.eval 0:=by
  simp[g,Polynomial.eval_comp,mul_self_nonneg]
 obtain⟨t,_,ht⟩:=intermediate_value_Icc' hu g.continuous.continuousOn
  (show(0:ℝ)∈Set.Icc (g.eval u) (g.eval 0) from⟨hu',hp⟩)
 simp only[g,Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_neg,
  Polynomial.eval_X,mul_eq_zero] at ht
 exact ht.elim (fun h=>⟨t,h⟩) (fun h=>⟨-t,h⟩)
lemma sqCubeNe(f:RP){a b c d:ℝ}
  (hd:0<d)(hac:b^2<4*a*c):
  Polynomial.C d*f^2 ≠
   (Polynomial.C c*Polynomial.X^2+Polynomial.C b*Polynomial.X+Polynomial.C a)^3:=by
 intro he
 have hc:c≠0:=by
  intro hz
  rw[hz,mul_zero] at hac
  exact(sqNN _).not_gt hac
 have hdeg:=congrArg Polynomial.natDegree he
 rw[Polynomial.natDegree_C_mul hd.ne',Polynomial.natDegree_pow,Polynomial.natDegree_pow,
  Polynomial.natDegree_quadratic hc] at hdeg
 obtain⟨t,ht⟩:=cubicRoot f (by omega)
 have he':=congrArg (Polynomial.eval t) he
 simp[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,
  Polynomial.eval_X,ht,zero_pow (by decide:2≠0),mul_zero] at he'
 have h₀:(b+2*c*t)^2<0:=by
  nlinarith[hac,congrArg (fun x=>4*c*x) (by
   by_contra hh
   exact(pow_ne_zero 3 hh) he'.symm)]
 exact(sqNN _).not_gt h₀
end Forms
open Forms
end RC.FR
end
end

section
open Filter Topology Finset
open scoped Classical
namespace RC.FR
variable{L a δ:ℝ}{S:Pchs L a δ}
lemma noWins(curv:Curvature S) (win:Wins S):False:=by
 obtain ⟨M,C,ε,hε,hw⟩:=win
 obtain ⟨R,hR,Sit,Lbl,hs,hl,rAt,X,m,h,⟨B⟩,hi,hr,he,hu,W,I,hI,hmem,hm,hw⟩:=hw 1
 have hp:=lt_of_lt_of_le (by positivity) hw
 obtain ⟨e,_⟩:=card_pos.mp (Nat.cast_pos.mp hp)
 let _:Nonempty Sit:=⟨e⟩
 obtain ⟨f,g,φ,hq,hc⟩:=curv B hi hr hu
 exact he f g φ hq hc
end RC.FR
end

namespace RC
lemma addSparse:AddSparse:=by
 obtain⟨k,hk⟩:=noPhysTable
 exact (fun ε hε=>by
  obtain⟨δ,hδ,N,hm⟩:=manyTables k ε hε
  refine⟨max 1 N,fun n hn M hA hB hC=>?_⟩
  by_contra! h
  obtain⟨F,_,s,ht',hF⟩:=hm n (le_of_max_le_right hn) _ _ _ _ hA hB hC M.sites h
  have hn':0<n:=le_of_max_le_left hn
  have hpos:(0:ℝ)<F.card:=lt_of_lt_of_le (by positivity) hF
  obtain⟨p,hp⟩:=Finset.card_pos.mp (by exact_mod_cast hpos:0<F.card)
  exact hk.false (M.toTable ht' p hp))
end RC

section
open Finset EuclideanGeometry
open scoped Classical
namespace RC
namespace Angular
variable{F:Fam}{b u v:E2->E2}
structure OnRow(F:Fam)(b:E2->E2)(i j t:E2):Prop where
 hi:i∈F.ctrs
 hj:j∈F.ctrs
 ht:t∈F.ctrs
 bi:b i=b t
 bj:b j=b t
 ij:i≠j
 it:i≠t
 jt:j≠t
variable{i j t:E2}
lemma OnRow.flip(h:OnRow F b i j t):OnRow F b j i t:=⟨h.hj,h.hi,h.ht,h.bj,h.bi,h.ij.symm,h.jt,h.it⟩
lemma OnRow.roll(h:OnRow F b i j t):OnRow F b j t i:=⟨h.hj,h.ht,h.hi,h.bj.trans h.bi.symm,h.bi.symm,h.jt,h.ij.symm,h.it.symm⟩
abbrev Triple:=E2×E2×E2
def triplesAt(S:Fset E2):Fset Triple:=(S ×ˢ S ×ˢ S).filter fun z=>z.1≠z.2.1∧z.1≠z.2.2∧z.2.1≠z.2.2
lemma triplesAtLo(S:Fset E2):(S.card-2)^3<=(triplesAt S).card:=by
 let T:=S.sigma (fun i=>(S.erase i).offDiag)
 have hc:T.card<=(triplesAt S).card:=by
  apply card_le_card_of_surjOn (fun z=>⟨z.1,z.2⟩)
  rintro⟨x,y,z⟩ h
  have⟨hx,h⟩:=mem_sigma.mp h
  have⟨hy,hz,hyz⟩:=mem_offDiag.mp h
  have⟨hyx,hy⟩:=mem_erase.mp hy
  have⟨hzx,hz⟩:=mem_erase.mp hz
  exact⟨(x,y,z),memFilt.mpr ⟨mem_product.mpr ⟨hx,mem_product.mpr ⟨hy,hz⟩⟩,
   hyx.symm,hzx.symm,hyz⟩,rfl⟩
 apply le_trans _ hc
 unfold T
 rw[card_sigma]
 calc
  _<=S.card*((S.card-2)*(S.card-2)):=by
   rw[pow_succ',sq]
   gcongr;omega
  _=∑ _∈S,(S.card-2)*(S.card-2):=by simp
  _<=_:=by
   apply sumLe
   intro x hx
   rw[offDiag_card,card_erase_of_mem hx]
   have h:=Nat.mul_le_mul_right (S.card-2)
    (show S.card-2<=S.card-1 by omega)
   apply h.trans
   rw[show S.card-2=S.card-1-1 by omega,Nat.mul_sub,mul_one]
def triples(F:Fam)(b:E2->E2):Fset Triple:=F.pts.biUnion fun p=>triplesAt (row F b p)
lemma triplesLo(h:Pair F b u) {δ:ℝ} (hδ:0<δ) {n:ℕ}
  (hn:4<=δ*n) (hp:F.pts.card<=n) (hd:δ*(n:ℝ)^2<=F.ctrs.card):
  (δ/4)^3*(n:ℝ)^4<=(triples F b).card:=by
 let d:=fun p=>((row F b p).card-2:ℕ)
 have hsum:F.ctrs.card<=∑ p∈F.pts,d p+2*n:=by
  rw[←rowSum h]
  calc
   _<=∑ p∈F.pts,(d p+2):=sumLe fun p _=>by unfold d;omega
   _<=_:=by
    rw[sum_add_distrib,sum_const,smEqMul,mul_comm _ 2]
    gcongr
 have hs:2*(δ/4*n)*n<=∑ p∈F.pts,(d p:ℝ):=by
  have h':(F.ctrs.card:ℝ)<=(∑ p∈F.pts,(d p:ℝ))+2*n:=by
   exact_mod_cast hsum
  linarith only[h',hd,mulLeR hn (Nat.cast_nonneg n:(0:ℝ)<=n)]
 have hl:=loMom F.pts (fun p=>(d p:ℝ)) (δ/4*n) n 2
  (fun p=>Nat.cast_nonneg _) (by positivity) (Nat.cast_le.mpr hp) hs
 rw[mul_pow,mul_assoc,←pow_succ] at hl
 apply hl.trans
 unfold d
 exact_mod_cast (by
  unfold triples
  rw[card_biUnion]
  ·exact sumLe fun p _=>triplesAtLo _
  ·intro p _ q _ hne
   apply disjoint_left.mpr
   intro z hz hz'
   exact hne (((memRow.mp (mem_product.mp (memFilt.mp hz).1).1).2).symm.trans ((memRow.mp (mem_product.mp (memFilt.mp hz').1).1).2)))
def CanOrder(F:Fam)(b:E2->E2)(P:E2->E2->E2->Prop):Prop:=∀i j t,OnRow F b i j t ->
  P i j t∨P j i t∨P j t i∨P t j i∨P t i j∨P i t j
variable{P:E2->E2->E2->Prop}
def orders(p:Triple):Fset Triple:=let i:=p.1
 let j:=p.2.1
 let t:=p.2.2
 {(i,j,t),(j,i,t),(j,t,i),(t,j,i),(t,i,j),(i,t,j)}
lemma ordersCard(p:Triple):(orders p).card<=6:=by
 unfold orders
 dsimp only
 iterate 5
  apply(card_insert_le _ _).trans
  apply Nat.add_le_add_right
 exact le_of_eq (card_singleton _)
def good(F:Fam)(b:E2->E2)(P:E2->E2->E2->Prop):Fset Triple:=(F.ctrs ×ˢ F.ctrs ×ˢ F.ctrs).filter fun z =>
  OnRow F b z.1 z.2.1 z.2.2∧P z.1 z.2.1 z.2.2
lemma memGood(h:OnRow F b i j t)(hp:P i j t):(i,j,t)∈good F b P:=memFilt.mpr ⟨mem_product.mpr ⟨h.hi,mem_product.mpr ⟨h.hj,h.ht⟩⟩,h,hp⟩
lemma triplesUp(ho:CanOrder F b P):
  (triples F b).card<=6*(good F b P).card:=by
 have hs:triples F b⊆(good F b P).biUnion orders:=by
  rintro⟨i,j,t⟩ hz
  have h:OnRow F b i j t:=by
   obtain⟨p,_,hz⟩:=mem_biUnion.mp hz
   obtain⟨hz,hij,hit,hjt⟩:=memFilt.mp hz
   obtain⟨hi,hjt'⟩:=mem_product.mp hz
   obtain⟨hj,ht⟩:=mem_product.mp hjt'
   obtain⟨hi,hi'⟩:=memRow.mp hi
   obtain⟨hj,hj'⟩:=memRow.mp hj
   obtain⟨ht,ht'⟩:=memRow.mp ht
   exact⟨hi,hj,ht,hi'.trans ht'.symm,hj'.trans ht'.symm,hij,hit,hjt⟩
  apply mem_biUnion.mpr
  rcases ho _ _ _ h with hp | hp | hp | hp | hp | hp
  ·exact⟨_,memGood h hp,by simp[orders]⟩
  ·exact⟨_,memGood h.flip hp,by simp[orders]⟩
  ·exact⟨_,memGood h.roll hp,by simp[orders]⟩
  ·exact⟨_,memGood h.roll.flip hp,by simp[orders]⟩
  ·exact⟨_,memGood h.roll.roll hp,by simp[orders]⟩
  ·exact⟨_,memGood h.roll.roll.flip hp,by simp[orders]⟩
 apply(cardLe hs).trans
 apply card_biUnion_le.trans
 rw[mul_comm,←smEqMul,←sum_const]
 exact sumLe fun p _=>ordersCard p
def targets(F:Fam)(b u v:E2->E2)(P:E2->E2->E2->Prop)
  (q:E2×E2):Fset E2:=F.ctrs.filter fun t=>∃i j,OnRow F b i j t∧u i=q.1∧v j=q.2∧P i j t
lemma goodUp(hu:Pair F b u) (hv:Pair F b v):
  (good F b P).card<=4*∑ q∈F.pts ×ˢ F.pts,(targets F b u v P q).card:=by
 rw[←card_sigma (σ:=fun _=>E2)]
 let tag:Triple->(Σ _:E2 × E2,E2):=fun z=>⟨(u z.1,v z.2.1),z.2.2⟩
 apply card_le_mul_card_image_of_maps_to (f:=tag)
 ·intro z hz
  obtain⟨h,hp⟩:=(memFilt.mp hz).2
  exact mem_sigma.mpr ⟨mem_product.mpr ⟨(hu _ h.hi).2.1,(hv _ h.hj).2.1⟩,
   memFilt.mpr ⟨h.ht,z.1,z.2.1,h,rfl,rfl,hp⟩⟩
 rintro⟨⟨a,c⟩,t⟩ _
 have hcard:(((row F b (b t)).filter fun i=>u i=a) ×ˢ ((row F b (b t)).filter fun j=>v j=c)).card<=4:=by
  rw[card_product]
  exact Nat.mul_le_mul (hu.rowCap _ _) (hv.rowCap _ _)
 apply le_trans _ hcard
 apply card_le_card_of_injOn (fun z=>(z.1,z.2.1))
 ·rintro⟨i,j,w⟩ hz
  obtain⟨hz',he⟩:=memFilt.mp hz
  obtain⟨h,_⟩:=(memFilt.mp hz').2
  obtain⟨hp,ht⟩:=Sigma.mk.inj he
  obtain⟨ha,hc⟩:=Prod.mk.inj hp
  have hw:w=t:=eq_of_heq ht
  subst w
  exact mem_product.mpr ⟨memFilt.mpr ⟨memRow.mpr ⟨h.hi,h.bi⟩,ha⟩,
   memFilt.mpr ⟨memRow.mpr ⟨h.hj,h.bj⟩,hc⟩⟩
 ·intro x hx y hy he
  obtain⟨hi,hj⟩:=Prod.mk.inj he
  exact Prod.ext hi (Prod.ext hj (eq_of_heq (Sigma.mk.inj ((memFilt.mp hx).2.trans (memFilt.mp hy).2.symm)).2))
lemma rowSel(hu:Pair F b u) (hv:Pair F b v) (ho:CanOrder F b P)
  {δ:ℝ} (hδ:0<δ) {n:ℕ} (hn:4<=δ*n) (hp:F.pts.card<=n)
  (hd:δ*(n:ℝ)^2<=F.ctrs.card):
  ∃q∈F.pts ×ˢ F.pts,(δ/4)^3/48*(n:ℝ)^2<=(targets F b u v P q).card:=by
 let Q:=F.pts ×ˢ F.pts
 let η:=(δ/4)^3/48
 have hη:0<η:=by unfold η;positivity
 have hpos:0<(n:ℝ):=
  pos_of_mul_pos_right (show(0:ℝ)<δ*n by linarith) hδ.le
 have hc:(Q.card:ℝ)<=(n:ℝ)^2:=by
  unfold Q
  rw[card_product,sq]
  exact_mod_cast Nat.mul_le_mul hp hp
 have h:(triples F b).card<=24*∑ q∈Q,(targets F b u v P q).card:=
  (triplesUp ho).trans ((Nat.mul_le_mul_left 6 (goodUp hu hv)).trans (by
   rw[←mul_assoc];exact le_rfl))
 have hl:=(triplesLo hu hδ hn hp hd).trans
  (show((triples F b).card:ℝ)<=24*∑ q∈Q,((targets F b u v P q).card:ℝ)
   by exact_mod_cast h)
 by_contra! hsmall
 have hs:∑ q∈Q,((targets F b u v P q).card:ℝ)<=(n:ℝ)^2*(η*(n:ℝ)^2):=by
  apply le_trans (b:=∑ _∈Q,η*(n:ℝ)^2) (sumLe fun q hq=>(hsmall q hq).le)
  rw[sum_const,nsmul_eq_mul]
  exact mulLeR hc (by positivity)
 have he:=hl.trans (mulLeL hs (by norm_num))
 unfold η at he
 have h₀:0<δ^3*(n:ℝ)^4:=by positivity
 linarith
lemma orderLargest(F:Fam) (b:E2->E2) (h:E2->ℝ):
  CanOrder F b (fun i j t=>h i<=h t∧h j<=h t):=by
 intro i j t _
 rcases le_total (h i) (h j) with hij | hij
 ·rcases le_total (h j) (h t) with hjt | hjt
  ·exact Or.inl ⟨hij.trans hjt,hjt⟩
  ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hjt,hij⟩))))
 ·rcases le_total (h i) (h t) with hit | hit
  ·exact Or.inl ⟨hit,hij.trans hit⟩
  ·exact Or.inr (Or.inr (Or.inl ⟨hij,hit⟩))
end Angular
end RC
section
section
namespace RC
def Fam.roll(F:Fam):Fam where
 pts:=F.pts
 ctrs:=F.ctrs
 a:=F.b
 b:=F.c
 c:=F.a
 valid w hw:=by
  obtain⟨ha,hb,hc,hab,hac,hbc,hd,he,hf⟩:=F.valid w hw
  exact⟨hb,hc,ha,hbc,hab.symm,hac.symm,he,hf,hd⟩
def Fam.flip(F:Fam):Fam where
 pts:=F.pts
 ctrs:=F.ctrs
 a:=F.b
 b:=F.a
 c:=F.c
 valid w hw:=by
  obtain⟨ha,hb,hc,hab,hac,hbc,hd,he,hf⟩:=F.valid w hw
  exact⟨hb,ha,hc,hab.symm,hbc,hac,he,hd,hf⟩
lemma Fam.sepd.roll{F:Fam}(h:F.sepd):F.roll.sepd:=fun w hw z hz=>⟨(h w hw z hz).2.2,(h z hz w hw).1.symm,(h z hz w hw).2.1.symm⟩
lemma Fam.sepd.flip{F:Fam}(h:F.sepd):F.flip.sepd:=fun w hw z hz=>⟨(h z hz w hw).1.symm,(h w hw z hz).2.2,(h w hw z hz).2.1⟩
lemma SubFam.roll{G F:Fam}(h:SubFam G F):SubFam G.roll F.roll:=⟨h.pts,h.ctrs,h.b,h.c,h.a⟩
lemma SubFam.flip{G F:Fam}(h:SubFam G F):SubFam G.flip F.flip:=⟨h.pts,h.ctrs,h.b,h.a,h.c⟩
namespace Angular
def Dns(F:Fam)(δ:ℝ):Prop:=δ*(F.pts.card:ℝ)^2<=F.ctrs.card
structure Sel(F G:Fam)(η:ℝ)(K:ℕ):Prop extends SubFam G F where
 size:K<G.pts.card
 dns:Dns G η
variable{F G H:Fam}{η δ:ℝ}{K:ℕ}
lemma Sel.weaken(h:Sel F G η K)(hδ:δ<=η):Sel F G δ K:=⟨h.toSubFam,h.size,(mulLeR hδ (sqNN _)).trans h.dns⟩
lemma Sel.compose(h:Sel G H η K)(hs:SubFam G F):Sel F H η K:=⟨h.toSubFam.trans hs,h.size,h.dns⟩
lemma Sel.roll(h:Sel F G η K):Sel F.roll G.roll η K:=⟨h.toSubFam.roll,h.size,h.dns⟩
lemma Sel.flip(h:Sel F G η K):Sel F.flip G.flip η K:=⟨h.toSubFam.flip,h.size,h.dns⟩
def Comp(C x y:ℝ):Prop:=x<=C*y∧y<=C*x
lemma Comp.trans{C D x y z:ℝ}(h₁:Comp C x y)(h₂:Comp D y z)
  (hc:0<=C)(hd:0<=D):Comp (C*D) x z:=by
 constructor
 ·rw[mul_assoc];exact h₁.1.trans (mulLeL h₂.1 hc)
 ·rw[mul_comm C D,mul_assoc];exact h₂.2.trans (mulLeL h₁.2 hd)
def Bin(r x:ℝ):Prop:=r<=x∧x<2*r
lemma selMiddle(sparse:AddSparse) (δ:ℝ) (hδ:0<δ)
  (C:ℝ) (hC:1<=C):
  ∃η:ℝ,0<η∧∀K:ℕ,∃N:ℕ,∀(F:Fam) (X d Z:E2->ℝ),
   N<=F.pts.card->F.sepd->Dns F δ ->
   (∀w∈F.ctrs,0<X (F.a w)∧0<d (F.b w)∧0<Z (F.c w) ∧
    Comp C (X (F.a w)) (d (F.b w)*Z (F.c w))) ->
   ∃(G:Fam) (r:ℝ),Sel F G η K∧0<r ∧
    ∀w∈G.ctrs,Bin r (d (F.b w)):=by
 obtain⟨η,hη,h⟩:∃η:ℝ,0<η∧∀K:ℕ,∃N:ℕ,∀n:ℕ,N<=n -> ∀(F:Fam) (X Y Z:E2->ℝ),F.pts.card<=n->F.sepd -> δ*(n:ℝ)^2<=F.ctrs.card -> (∀w∈F.ctrs,0<X (F.a w)∧0<Y (F.b w)∧0<Z (F.c w) ∧ Z (F.c w)<=C*(X (F.a w)*Y (F.b w))∧X (F.a w)*Y (F.b w)<=C*Z (F.c w)) -> ∃(G:Fam) (x y z:ℝ),K<G.pts.card∧G.pts⊆F.pts ∧ G.ctrs⊆F.ctrs∧G.a=F.a∧G.b=F.b∧G.c=F.c∧G.sepd ∧ η*(G.pts.card:ℝ)^2<=G.ctrs.card∧0<x∧0<y∧0<z ∧ ∀w∈G.ctrs,x<=X (G.a w)∧X (G.a w)<2*x ∧ y<=Y (G.b w)∧Y (G.b w)<2*y∧z<=Z (G.c w)∧Z (G.c w)<2*z:=by
  let L:ℤ:=⌈Real.logb 2 C+2⌉
  let D:=Icc (-L) L
  have hL:0<=L:=Int.ceil_nonneg
   (add_nonneg (Real.logb_nonneg (by norm_num:(1:ℝ)<2) hC) (by norm_num))
  have hD:D.Nonempty:=⟨0,mem_Icc.mpr ⟨neg_nonpos.mpr hL,hL⟩⟩
  have hc:0<(D.card:ℝ):=by exact_mod_cast hD.card_pos
  obtain⟨ε,hε,hb⟩:=dnsBox sparse (δ/D.card) (div_pos hδ hc)
  refine⟨ε/9,by positivity,fun K=>?_⟩
  obtain⟨N,hN⟩:=hb K
  refine⟨N,fun n hn F X Y Z hp hsep hd hxyz=>?_⟩
  let d:=fun w=>logIdx (X (F.a w))+logIdx (Y (F.b w))-logIdx (Z (F.c w))
  have hmap (w:E2) (hw:w∈F.ctrs):d w∈D:=by
   obtain⟨hx,hy,hz,hl,hu⟩:=hxyz w hw
   exact logDefect hC hx hy hz hl hu
  have hcount:D.card•(δ/D.card*(n:ℝ)^2)<=(F.ctrs.card:ℝ):=by
   rw[nsmul_eq_mul,←mul_assoc,mul_div_cancel₀ _ hc.ne']
   exact hd
  obtain⟨k,_,hk⟩:=exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmap hD hcount
  let H:=F.keep fun w=>d w=k
  have hsub:H.ctrs⊆F.ctrs:=filter_subset _ _
  have hs:H.sepd:=fun w hw v hv=>hsep w (hsub hw) v (hsub hv)
  obtain⟨ℓ,hℓ⟩:=mergeRoles hs (fun p=>logIdx (X p)) (fun p=>logIdx (Y p))
   (fun p=>logIdx (Z p)+k)
  have hadd (w:E2) (hw:w∈H.ctrs):
    ℓ (H.a w)+ℓ (H.b w)=ℓ (H.c w):=by
   obtain⟨hx,hy,hz⟩:=hℓ w hw
   rw[hx,hy,hz,add_comm _ k]
   exact sub_eq_iff_eq_add.mp (show d w=k from(memFilt.mp hw).2)
  obtain⟨i,j,hK,hsize⟩:=hN n hn H ℓ hp hs hadd hk
  obtain⟨G,hm,hM,hP,hG,ha,hb',hc',hsep'⟩:=extractBox hs hadd i j
  have hGH:G.ctrs⊆H.ctrs:=by rw[hG];exact filter_subset _ _
  refine⟨G,2^i,2^j,2^(i+j-k),hK.trans_le hm,hP,hGH.trans hsub,
   ha,hb',hc',hsep',?_,by positivity,by positivity,by positivity,?_⟩
  ·rw[hG]
   apply le_trans _ hsize
   have hu:(G.pts.card:ℝ)<=3*(H.boxSize ℓ i j:ℝ):=by exact_mod_cast hM
   calc
    _<=ε/9*(3*(H.boxSize ℓ i j:ℝ))^2:=by gcongr
    _=_:=by ring
  ·intro w hw
   obtain⟨h₁,h₂,h₃⟩:=hℓ w (hGH hw)
   obtain⟨hx,hy,hz,_⟩:=hxyz w (hsub (hGH hw))
   rw[hG] at hw
   obtain⟨hi,hj⟩:=Prod.mk.inj (memFilt.mp hw).2
   have ht:=hadd w (memFilt.mp hw).1
   rw[hi,hj,h₃] at ht
   have he:logIdx (Z (H.c w))=i+j-k:=eq_sub_of_add_eq ht.symm
   rw[ha,hb',hc']
   exact⟨(dyadicRange hx (h₁.symm.trans hi)).1,(dyadicRange hx (h₁.symm.trans hi)).2,
    (dyadicRange hy (h₂.symm.trans hj)).1,(dyadicRange hy (h₂.symm.trans hj)).2,
    dyadicRange hz he⟩
 refine⟨η,hη,fun K=>?_⟩
 obtain⟨N,hN⟩:=h K
 refine⟨N,fun F X d Z hn hs hd hall=>?_⟩
 obtain⟨G,r,s,t,hk,hp,hc,ha,hb,hc',_,hD,hr,_,_,hbin⟩:=
  hN _ hn F.roll d Z X le_rfl hs.roll hd (fun w hw=>by
   obtain⟨hx,hd',hz,hu⟩:=hall w hw
   exact⟨hd',hz,hx,hu⟩)
 have he:Sel F.roll G η K:=⟨⟨hp,hc,ha,hb,hc'⟩,hk,hD⟩
 refine⟨G.roll.roll,r,he.roll.roll,hr,fun w hw=>?_⟩
 change Bin r (d (F.roll.a w))
 rw[←ha]
 exact⟨(hbin w hw).1,(hbin w hw).2.1⟩
lemma selPair(sparse:AddSparse) (δ:ℝ) (hδ:0<δ)
  (C:ℝ) (hC:1<=C):
  ∃η:ℝ,0<η∧∀K:ℕ,∃N:ℕ,∀(F:Fam) (X Y:E2->ℝ),
   N<=F.pts.card->F.sepd->Dns F δ ->
   (∀w∈F.ctrs,0<X (F.a w)∧0<Y (F.b w)∧Comp C (X (F.a w)) (Y (F.b w))) ->
   ∃(G:Fam) (r:ℝ),Sel F G η K∧0<r ∧
    ∀w∈G.ctrs,Bin r (Y (F.b w)):=by
 let⟨η,hη,h⟩:=selMiddle sparse δ hδ C hC
 refine⟨η,hη,fun K=>?_⟩
 let⟨N,hN⟩:=h K
 refine⟨N,fun F X Y hn hs hd hall=>hN F X Y (fun _=>1) hn hs hd ?_⟩
 intro w hw
 let⟨hx,hy,hxy⟩:=hall w hw
 exact⟨hx,hy,one_pos,by simpa using hxy⟩
lemma selBdd(sparse:AddSparse) (δ:ℝ) (hδ:0<δ)
  (L:ℝ) (hL:0<=L):
  ∃η:ℝ,0<η∧∀K:ℕ,∃N:ℕ,∀(F:Fam) (x:E2->ℝ),
   N<=F.pts.card->F.sepd->Dns F δ ->
   (∀w∈F.ctrs,∀z∈F.ctrs,F.a w=F.a z∨F.b w=F.b z->|x w-x z|<=L) ->
   ∃(G:Fam) (o:ℝ),Sel F G η K∧∀w∈G.ctrs,|x w-o|<=L+1:=by
 have he:1<=Real.exp (2*L):=Real.one_le_exp_iff.mpr (by positivity)
 have⟨η,hη,h⟩:=selPair sparse δ hδ _ he
 refine⟨η,hη,fun K=>?_⟩
 have⟨N,hN⟩:=h K
 refine⟨N,fun F x hn hs hd hall=>?_⟩
 let a:=Function.invFunOn F.a (↑F.ctrs:Set E2)
 let b:=Function.invFunOn F.b (↑F.ctrs:Set E2)
 let X:=fun p=>Real.exp (x (a p))
 let Y:=fun p=>Real.exp (x (b p))
 have ha (w:E2) (hw:w∈F.ctrs):|x w-x (a (F.a w))|<=L:=
  hall w hw _ (Function.invFunOn_apply_mem hw) (Or.inl (Function.invFunOn_apply_eq hw).symm)
 have hb (w:E2) (hw:w∈F.ctrs):|x w-x (b (F.b w))|<=L:=
  hall w hw _ (Function.invFunOn_apply_mem hw) (Or.inr (Function.invFunOn_apply_eq hw).symm)
 have hxy (w:E2) (hw:w∈F.ctrs):Comp (Real.exp (2*L)) (X (F.a w)) (Y (F.b w)):=by
  have⟨ha₁,ha₂⟩:=abs_le.mp (ha w hw)
  have⟨hb₁,hb₂⟩:=abs_le.mp (hb w hw)
  unfold X Y Comp
  rw[←Real.exp_add,←Real.exp_add,Real.exp_le_exp,Real.exp_le_exp]
  constructor <;> linarith
 have⟨G,r,hG,hr,hbin⟩:=hN F X Y hn hs hd
  (fun w hw=>⟨Real.exp_pos _,Real.exp_pos _,hxy w hw⟩)
 refine⟨G,Real.log r,hG,fun w hw=>?_⟩
 have ht:=hb w (hG.ctrs hw)
 have h₀:Real.exp (Real.log r)<=Real.exp (x (b (F.b w))):=by
  rw[Real.exp_log hr];exact(hbin w hw).1
 have h₁:Real.exp (x (b (F.b w)))<=Real.exp (1+Real.log r):=by
  rw[Real.exp_add,Real.exp_log hr]
  exact(hbin w hw).2.le.trans (mulLeR
   (by linarith only[Real.add_one_le_exp 1]) hr.le)
 rw[Real.exp_le_exp] at h₀ h₁
 rw[abs_le] at ht ⊢
 constructor <;> linarith
end Angular
end RC
end
end
namespace RC
namespace Angular
section
def sag(x:ℝ):=1-Real.sqrt (1-x^2)
def slp(x:ℝ):=x/Real.sqrt (1-x^2)
def bend(x:ℝ):=1/Real.sqrt (1-x^2)^3
def Ins(x:ℝ):=|x|<=199/200
def grL:ℝ:=10000
lemma grLOne:1<=grL:=by norm_num[grL]
lemma grLPos:0<grL:=zero_lt_one.trans_le grLOne
variable{x y z a b:ℝ}
@[simp] lemma sagNeg(x:ℝ):sag (-x)=sag x:=by simp[sag]
@[simp] lemma slNeg(x:ℝ):slp (-x)=-slp x:=by simp[slp,neg_div]
lemma Ins.neg(hx:Ins x):Ins (-x):=by simpa[Ins] using hx
lemma Ins.between(hx:Ins x)(hy:Ins y)(hz:z∈Set.uIcc x y):Ins z:=by
 let⟨hl,hu⟩:=abs_le.mp hx
 let⟨hl',hu'⟩:=abs_le.mp hy
 rcases Set.mem_uIcc.mp hz with h | h
 ·exact abs_le.mpr ⟨hl.trans h.1,h.2.trans hu'⟩
 ·exact abs_le.mpr ⟨hl'.trans h.1,h.2.trans hu⟩
lemma Ins.arg(hx:Ins (x-a))(hy:Ins (y-a))(hz:z∈Set.uIcc x y):
  Ins (z-a):=by
 apply hx.between hy
 rw[Set.mem_uIcc] at hz ⊢
 rcases hz with h | h
 ·exact Or.inl ⟨sub_le_sub_right h.1 a,sub_le_sub_right h.2 a⟩
 ·exact Or.inr ⟨sub_le_sub_right h.1 a,sub_le_sub_right h.2 a⟩
section
variable(hx:Ins x)
include hx
lemma Ins.square:x^2<=(199/200:ℝ)^2:=by
 rw[←sq_abs x]
 exact pow_le_pow_left₀ (absNN _) hx _
lemma Ins.rad:0<1-x^2:=by linarith[hx.square]
lemma Ins.vertical:1/20<=Real.sqrt (1-x^2):=Real.le_sqrt_of_sq_le (by linarith[hx.square])
lemma Ins.sqrt_pos:0<Real.sqrt (1-x^2):=Real.sqrt_pos.mpr hx.rad
lemma Ins.bendBds:1<=bend x∧bend x<=grL:=by
 have hp:=hx.sqrt_pos
 have hl:=pow_le_pow_left₀ (by norm_num:(0:ℝ)<=1/20) hx.vertical 3
 have hu':=pow_le_pow_left₀ hp.le (Real.sqrt_le_one.mpr (sub_le_self _ (sqNN _))) 3
 unfold bend grL
 rw[le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
 constructor <;> linarith
lemma sagDeriv:HasDerivAt sag (slp x) x:=by
 unfold sag slp
 convert! (((((hasDerivAt_id' x).fun_pow 2).const_sub 1).sqrt hx.rad.ne').const_sub 1) using 1
 norm_num
 ring
lemma slDeriv:HasDerivAt slp (bend x) x:=by
 have hp:=hx.sqrt_pos
 unfold slp bend
 convert! ((hasDerivAt_id' x).fun_div
  ((((hasDerivAt_id' x).fun_pow 2).const_sub 1).sqrt hx.rad.ne') hx.sqrt_pos.ne') using 1
 norm_num
 field_simp
 nlinarith[Real.sq_sqrt hx.rad.le]
end
lemma mvt(f g:ℝ->ℝ)(x y:ℝ)
  (h:∀z∈Set.uIcc x y,HasDerivAt f (g z) z):
  ∃z∈Set.uIcc x y,f y-f x=g z*(y-x):=by
 rcases lt_trichotomy x y with hxy | rfl | hyx
 ·rw[Set.uIcc_of_le hxy.le] at h ⊢
  let⟨z,hz,he⟩:=exists_hasDerivAt_eq_slope f g hxy
   (fun z hz=>(h z hz).continuousAt.continuousWithinAt)
   (fun z hz=>h z (Set.Ioo_subset_Icc_self hz))
  exact⟨z,Set.Ioo_subset_Icc_self hz,((eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp he).symm⟩
 ·exact⟨x,Set.left_mem_uIcc,by simp⟩
 ·rw[Set.uIcc_of_ge hyx.le] at h ⊢
  let⟨z,hz,he⟩:=exists_hasDerivAt_eq_slope f g hyx
   (fun z hz=>(h z hz).continuousAt.continuousWithinAt)
   (fun z hz=>h z (Set.Ioo_subset_Icc_self hz))
  exact⟨z,Set.Ioo_subset_Icc_self hz,by linarith only[((eq_div_iff (sub_ne_zero.mpr hyx.ne')).mp he)]⟩
def Scaled(actual model:ℝ):Prop:=∃θ:ℝ,1<=θ∧θ<=grL∧actual=θ*model
section
variable(h:Scaled x y)
include h
lemma Scaled.mul (z:ℝ):Scaled (x*z) (y*z):=by
 obtain⟨θ,hl,hu,rfl⟩:=h
 exact⟨θ,hl,hu,mul_assoc _ _ _⟩
lemma Scaled.neg:Scaled (-x) (-y):=by
 obtain⟨θ,hl,hu,rfl⟩:=h
 exact⟨θ,hl,hu,(mul_neg _ _).symm⟩
lemma Scaled.absBds:|y|<=|x|∧|x|<=grL*|y|:=by
 obtain⟨θ,hl,hu,rfl⟩:=h
 rw[abs_mul,absOfNN (zero_le_one.trans hl)]
 exact⟨le_mul_of_one_le_left (absNN _) hl,
  mulLeR hu (absNN _)⟩
lemma Scaled.ge(hy:0<=y):y<=x:=by
 obtain⟨θ,hl,_,rfl⟩:=h
 exact le_mul_of_one_le_left hy hl
lemma Scaled.le(hy:y<=0):x<=y:=by exact neg_le_neg_iff.mp (h.neg.ge (neg_nonneg.mpr hy))
end
lemma Scaled.squeeze(h:Scaled x (y * z)):
  |y| * |z| <= |x| ∧ |x| <= grL * |y| * |z|:=by
 simpa[abs_mul,mul_assoc] using h.absBds
lemma slGap(hx:Ins x) (hy:Ins y):
  Scaled (slp x-slp y) (x-y):=by
 let⟨z,hz,he⟩:=mvt slp bend y x (fun _ hz=>slDeriv (hy.between hx hz))
 let⟨hl,hu⟩:=(hy.between hx hz).bendBds
 exact⟨_,hl,hu,he⟩
lemma slSame(ha:Ins (x-a)) (hb:Ins (x-b)):
  Scaled (slp (x-a)-slp (x-b)) (b-a):=by
 simpa using slGap ha hb
section
variable(hxa:Ins (x-a))(hxb:Ins (x-b))(hya:Ins (y-a))(hyb:Ins (y-b))
include hxa hxb hya hyb
lemma secSame:
  Scaled ((sag (y-a)-sag (y-b))-(sag (x-a)-sag (x-b)))
   ((b-a)*(y-x)):=by
 obtain⟨z,hz,he⟩:=mvt (fun z=>sag (z-a)-sag (z-b))
  (fun z=>slp (z-a)-slp (z-b)) x y fun z hz =>
   ((sagDeriv (hxa.arg hya hz)).comp_sub_const z a).sub
    ((sagDeriv (hxb.arg hyb hz)).comp_sub_const z b)
 rw[he]
 exact(slSame (hxa.arg hya hz) (hxb.arg hyb hz)).mul _
lemma secOpp:
  Scaled ((sag (y-a)+sag (y-b))-(sag (x-a)+sag (x-b)))
   ((x+y-a-b)*(y-x)):=by
 let c:=x+y-b
 have hx:x-c=-(y-b):=by unfold c;ring
 have hy:y-c=-(x-b):=by unfold c;ring
 have hs:=secSame hxa (show Ins (x-c) by rw[hx];exact hyb.neg)
  hya (show Ins (y-c) by rw[hy];exact hxb.neg)
 rw[hx,hy,sagNeg,sagNeg] at hs
 convert hs using 1
 ·ring
 ·unfold c;ring
end
structure Arc where
 a:ℝ
 h:ℝ
 upper:Bool
namespace Arc
def eval(g:Arc)(x:ℝ):ℝ:=g.h+if g.upper then sag (x-g.a) else -sag (x-g.a)
def ax(g:Arc)(x:ℝ):ℝ:=if g.upper then x-g.a else g.a-x
def Safe(g:Arc)(x:ℝ):Prop:=Ins (x-g.a)
def gap(g h:Arc)(x:ℝ):ℝ:=g.ax x-h.ax x
def ref(p:ℝ):Arc:=⟨p,0,true⟩
@[simp] lemma evalRef(p x:ℝ):(ref p).eval x=sag (x-p):=by simp[ref,eval]
@[simp] lemma axRef(p x:ℝ):(ref p).ax x=x-p:=rfl
variable{g h:Arc}
lemma safeAx(hg:g.Safe x):Ins (g.ax x):=by
 unfold ax
 split
 ·exact hg
 ·rw[←neg_sub x g.a];exact Ins.neg hg
lemma evalDeriv(hg:g.Safe x):HasDerivAt g.eval (slp (g.ax x)) x:=by
 have he:=(sagDeriv hg).comp_sub_const x g.a
 unfold eval
 by_cases hu:g.upper=true
 ·simpa[ax,hu,if_true] using he.const_add g.h
 ·rw[show g.ax x=-(x-g.a) by simp[ax,hu],slNeg]
  simpa[hu,Bool.false_eq_true,if_false,Pi.neg_apply] using he.neg.const_add g.h
lemma gapSl(hg:g.Safe x) (hh:h.Safe x):
  Scaled (slp (g.ax x)-slp (h.ax x)) (g.gap h x):=
 slGap (safeAx hg) (safeAx hh)
lemma gapAbsSame(he:g.upper=h.upper)(x:ℝ):|g.gap h x|=|g.a-h.a|:=by
 unfold gap ax
 rw[he]
 split
 ·rw[show x-g.a-(x-h.a)=-(g.a-h.a) by ring,abs_neg]
 ·rw[show g.a-x-(h.a-x)=g.a-h.a by ring]
lemma gapAbsOpp(he:g.upper≠h.upper)(x:ℝ):
  |g.gap h x|=|2*x-g.a-h.a|:=by
 cases hg:g.upper <;> cases hh:h.upper <;> simp[hg,hh] at he
 ·simp only[gap,ax,hg,hh,Bool.false_eq_true,if_false,if_true]
  rw[show g.a-x-(x-h.a)=-(2*x-g.a-h.a) by ring,abs_neg]
 ·simp only[gap,ax,hg,hh,Bool.false_eq_true,if_false,if_true]
  rw[show x-g.a-(h.a-x)=2*x-g.a-h.a by ring]
lemma sec(hgx:g.Safe x)(hhx:h.Safe x)(hgy:g.Safe y)(hhy:h.Safe y):
  Scaled ((g.eval y-h.eval y)-(g.eval x-h.eval x))
   ((g.gap h x+g.gap h y)/2*(y-x)):=by
 cases hg:g.upper <;> cases hh:h.upper <;>
  simp only[eval,gap,ax,hg,hh,Bool.false_eq_true,if_false,if_true]
 ·convert (secSame hgx hhx hgy hhy).neg using 1 <;> ring
 ·convert (secOpp hgx hhx hgy hhy).neg using 1 <;> ring
 ·convert secOpp hgx hhx hgy hhy using 1 <;> ring
 ·convert secSame hgx hhx hgy hhy using 1 <;> ring
lemma secSameSide(he:g.upper = h.upper)
  (hgx:g.Safe x)(hhx:h.Safe x)(hgy:g.Safe y)(hhy:h.Safe y):
  |g.a - h.a| * |y - x| <= |(g.eval y - h.eval y)-(g.eval x - h.eval x)| ∧
  |(g.eval y - h.eval y)-(g.eval x - h.eval x)| <= grL * |g.a - h.a| * |y - x|:=by
 have ht:=(sec hgx hhx hgy hhy).squeeze
 rw[(show g.gap h y=g.gap h x from by
  unfold gap ax
  rw[he]
  split <;> ring),add_self_div_two,gapAbsSame he] at ht
 exact ht
end Arc
namespace Arc
def side(g h:Arc)(x:ℝ):Fin 2:=if g.gap h x<0 then 0 else 1
variable{g h:Arc}
lemma gapSameBranch(he:g.side h x=g.side h y):
  |(g.gap h x+g.gap h y)/2|=(|g.gap h x|+|g.gap h y|)/2:=by
 unfold side at he
 split_ifs at he with hx hy hy
 ·rw[abs_of_neg hx,abs_of_neg hy,abs_of_neg (div_neg_of_neg_of_pos (add_neg hx hy)
   (by norm_num:(0:ℝ)<2))]
  ring
 ·norm_num at he
 ·norm_num at he
 ·have hx':=le_of_not_gt hx
  have hy':=le_of_not_gt hy
  rw[absOfNN hx',absOfNN hy',absOfNN (by positivity)]
def sideSet(g h:Arc)(X:Fset ℝ)(k:Fin 2):=X.filter fun x=>g.side h x=k
def proxy(g h:Arc)(X:Fset ℝ)(k:Fin 2):ℝ:=if hs:(g.sideSet h X k).Nonempty then
  ((g.sideSet h X k).exists_min_image (fun z=>|g.eval z-h.eval z|) hs).choose
 else 0
lemma proxySpec{X:Fset ℝ} (hx:x ∈ X)
  (hs:∀t ∈ X,g.Safe t ∧ h.Safe t):
  ∃k:Fin 2,g.proxy h X k ∈ X ∧
   |g.gap h x| * |g.proxy h X k - x|<=4 * |g.eval x - h.eval x|:=by
 let k:=g.side h x
 let S:=g.sideSet h X k
 let y:=g.proxy h X k
 have hx':x ∈ S:=memFilt.mpr ⟨hx,rfl⟩
 have hmin:y ∈ S ∧ ∀z ∈ S,|g.eval y - h.eval y| <= |g.eval z - h.eval z|:=by
  have hne:S.Nonempty:=⟨_,hx'⟩
  unfold y proxy
  rw[dif_pos hne]
  exact(S.exists_min_image _ hne).choose_spec
 let⟨hy,hside⟩:=memFilt.mp hmin.1
 have he:=(sec (hs x hx).1 (hs x hx).2 (hs y hy).1 (hs y hy).2).squeeze.1
 rw[gapSameBranch hside.symm] at he
 refine⟨k,hy,?_⟩
 change |g.gap h x| * |y - x| <= _
 linarith only[(he.trans (abs_sub _ _)),hmin.2 x hx',mulNN (absNN (g.gap h y)) (absNN (y - x))]
end Arc
end
section
structure Frm where
 c:ℝ
 s:ℝ
 ox:ℝ
 oy:ℝ
 unit:c^2+s^2=1
namespace Frm
def x(T:Frm)(p:E2):ℝ:=T.c*p 0+T.s*p 1-T.ox
def y(T:Frm)(p:E2):ℝ:=T.c*p 1-T.s*p 0-T.oy
def invert(T:Frm):Frm:=⟨-T.c,-T.s,-T.ox,-T.oy,by simpa using T.unit⟩
@[simp] lemma xInvert(T:Frm)(p:E2):T.invert.x p=-T.x p:=by simp[x,invert];ring
@[simp] lemma yInvert(T:Frm)(p:E2):T.invert.y p=-T.y p:=by simp[y,invert];ring
def shift(T:Frm)(a b:ℝ):Frm:={T with ox:=T.ox+a,oy:=T.oy+b}
@[simp] lemma xShift(T:Frm)(a b:ℝ)(p:E2):(T.shift a b).x p=T.x p-a:=by simp[x,shift];ring
@[simp] lemma yShift(T:Frm)(a b:ℝ)(p:E2):(T.shift a b).y p=T.y p-b:=by simp[y,shift];ring
lemma distSq(T:Frm)(p q:E2):
  (T.x p-T.x q)^2+(T.y p-T.y q)^2=dist p q^2:=by
 rw[EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,Real.dist_eq,sq_abs,sq_abs]
 unfold x y
 linear_combination ((p 0-q 0)^2+(p 1-q 1)^2)*T.unit
lemma injective(T:Frm){p q:E2}(hx:T.x p=T.x q)(hy:T.y p=T.y q):
  p=q:=by
 have he:=T.distSq p q
 rw[hx,hy,sub_self,sub_self] at he
 exact dist_eq_zero.mp (by nlinarith)
lemma unitRad(T:Frm){p w:E2}(h:dist p w=1):(T.x p-T.x w)^2+(T.y p-T.y w)^2=1:=by rw[distSq,h,one_pow]
lemma xLe(T:Frm){p w:E2}(h:dist p w=1):|T.x p-T.x w|<=1:=le_of_sq_le_sq (by rw[sq_abs];nlinarith[T.unitRad h,sqNN (T.y p-T.y w)])
  zero_le_one
def ax:Fin 4->Frm:=![⟨1,0,0,0,by norm_num⟩,⟨0,1,0,0,by norm_num⟩,
  ⟨3/5,4/5,0,0,by norm_num⟩,⟨4/5,-3/5,0,0,by norm_num⟩]
lemma axIdentity(T U:Frm){p w:E2}(h:dist p w=1):
  (T.x p-T.x w)*(U.y p-U.y w)-(T.y p-T.y w)*(U.x p-U.x w) =
   -(T.c*U.s-T.s*U.c):=by
 have hr:=EuclideanSpace.dist_sq_eq p w
 rw[h,one_pow,Fin.sum_univ_two,Real.dist_eq,Real.dist_eq,sq_abs,sq_abs] at hr
 unfold x y
 linear_combination (T.c*U.s-T.s*U.c)*hr
def bad(p w:E2):=univ.filter fun i:Fin 4=>|(ax i).y p-(ax i).y w|<1/5
lemma badCard{p w:E2} (h:dist p w=1):(bad p w).card<=1:=by
 apply card_le_one.mpr
 intro i hi j hj
 by_contra he
 have hl:3/5<=|(ax i).c*(ax j).s-(ax i).s*(ax j).c|:=by fin_cases i <;> fin_cases j <;> norm_num[ax] at *
 rw[←abs_neg,←axIdentity (ax i) (ax j) h] at hl
 have hu:=hl.trans (abs_sub _ _)
 rw[abs_mul,abs_mul] at hu
 have h₁:=mul_le_mul ((ax i).xLe h) (memFilt.mp hj).2.le (absNN _) zero_le_one
 have h₂:=mul_le_mul (memFilt.mp hi).2.le ((ax j).xLe h) (absNN _)
  (by norm_num:(0:ℝ)<=1/5)
 linarith only[hu,h₁,h₂]
lemma pickAx{w a b c:E2} (ha:dist a w=1) (hb:dist b w=1) (hc:dist c w=1):
  ∃i:Fin 4,1/5<=|(ax i).y a-(ax i).y w| ∧
   1/5<=|(ax i).y b-(ax i).y w|∧1/5<=|(ax i).y c-(ax i).y w|:=by
 by_contra! h
 have hs:univ⊆bad a w∪(bad b w∪bad c w):=by
  intro i _
  by_cases h₁:1/5<=|(ax i).y a-(ax i).y w|
  ·by_cases h₂:1/5<=|(ax i).y b-(ax i).y w|
   ·exact memUnR _ (memUnR _ (memFilt.mpr ⟨mem_univ _,h i h₁ h₂⟩))
   ·exact memUnR _ (memUnL _ (memFilt.mpr ⟨mem_univ _,lt_of_not_ge h₂⟩))
  ·exact memUnL _ (memFilt.mpr ⟨mem_univ _,lt_of_not_ge h₁⟩)
 have he:=(cardLe hs).trans ((card_union_le _ _).trans
  (Nat.add_le_add (badCard ha) ((card_union_le _ _).trans (Nat.add_le_add (badCard hb)
   (badCard hc)))))
 simp at he
end Frm
namespace Frm
def carrier(T:Frm)(p:E2):Arc:=⟨T.x p,if 0<=T.y p then T.y p-1 else T.y p+1,decide (0<=T.y p)⟩
@[simp] lemma carA(T:Frm)(p:E2):(T.carrier p).a=T.x p:=rfl
def pt(T:Frm)(X Y:ℝ):E2:=!₂[T.c*(X+T.ox)-T.s*(Y+T.oy),T.s*(X+T.ox)+T.c*(Y+T.oy)]
@[simp] lemma xPt(T:Frm)(X Y:ℝ):T.x (T.pt X Y)=X:=by
 simp[x,pt]
 linear_combination (X+T.ox)*T.unit
@[simp] lemma yPt(T:Frm)(X Y:ℝ):T.y (T.pt X Y)=Y:=by
 simp[y,pt]
 linear_combination (Y+T.oy)*T.unit
lemma carUnit(T:Frm) (p:E2) {t:ℝ} (ht:(T.carrier p).Safe t):
  dist (T.pt t ((T.carrier p).eval t)) p=1:=by
 have he:=T.distSq (T.pt t ((T.carrier p).eval t)) p
 rw[xPt,yPt,(show (t-T.x p)^2+((T.carrier p).eval t-T.y p)^2=1 from by
  have he:=Real.sq_sqrt (Ins.rad ht).le
  change Real.sqrt (1-(t-T.x p)^2)^2=1-(t-T.x p)^2 at he
  by_cases hp:0<=T.y p <;> simp[carrier,Arc.eval,hp,sag] <;> linarith only[he])] at he
 nlinarith only[he,dist_nonneg (x:=T.pt t ((T.carrier p).eval t)) (y:=p)]
end Frm
def Win(T:Frm)(w:E2):Prop:=|T.x w|<=1/1000∧|T.y w|<=1/1000
structure Hit(T:Frm)(p w:E2):Prop where
 unit:dist p w=1
 window:Win T w
 vertical:1/5<=|T.y p-T.y w|
variable{T:Frm}{p q w z:E2}
lemma Hit.horiz(h:Hit T p w):|T.x p|<=99/100:=by
 have hx:|T.x p-T.x w|<=989/1000:=by
  apply le_of_sq_le_sq _ (by norm_num)
  have hu:=pow_le_pow_left₀ (by norm_num:(0:ℝ)<=1/5) h.vertical 2
  rw[sq_abs] at hu ⊢
  linarith[hu,(T.unitRad h.unit)]
 exact(abs_le.mpr (by
  obtain⟨ha,hb⟩:=abs_le.mp h.window.1
  rw[abs_le] at hx
  constructor <;> linarith))
lemma safeOfWin(hx:|T.x p|<=99/100){s:ℝ}(hs:|s|<=1/200):(T.carrier p).Safe s:=(abs_sub s (T.x p)).trans (by linarith[hx,hs])
section
variable(h:Hit T p w)
include h
lemma Hit.safe(hz:Win T z):(T.carrier p).Safe (T.x z):=safeOfWin h.horiz (hz.1.trans (by norm_num))
lemma Hit.up(hu:(T.carrier p).upper=true):
  1/5<=T.y p-T.y w:=by
 simp[Frm.carrier,decide_eq_true_eq] at hu
 obtain⟨_,hy⟩:=abs_le.mp h.window.2
 rcases le_abs.mp h.vertical with hp | hp
 ·exact hp
 ·linarith
lemma Hit.down(hu:(T.carrier p).upper=false):
  1/5<=T.y w-T.y p:=by
 simp[Frm.carrier,decide_eq_false_iff_not,not_le] at hu
 obtain⟨hy,_⟩:=abs_le.mp h.window.2
 rcases le_abs.mp h.vertical with hp | hp <;> linarith
lemma Hit.eval:(T.carrier p).eval (T.x w)=T.y w:=by
 have hrad:Real.sqrt (1-(T.x w-T.x p)^2)=|T.y p-T.y w|:=by
  rw[show 1-(T.x w-T.x p)^2=(T.y p-T.y w)^2 by linarith[(T.unitRad h.unit)],
   Real.sqrt_sq_eq_abs]
 by_cases hp:0<=T.y p
 ·have hh:=h.up (by simp[Frm.carrier,hp])
  rw[absOfNN (by linarith:0<=T.y p-T.y w)] at hrad
  simp[Frm.carrier,Arc.eval,hp,sag,hrad]
 ·have hh:=h.down (by simp[Frm.carrier,hp])
  rw[abs_of_nonpos (by linarith:T.y p-T.y w<=0)] at hrad
  simp[Frm.carrier,Arc.eval,hp,sag,hrad]
lemma Hit.uniqueX(h':Hit T p z)(hne:w≠z):T.x w≠T.x z:=fun he=>hne (T.injective he (h.eval.symm.trans ((congrArg (T.carrier p).eval he).trans h'.eval)))
lemma Hit.uniqueCt(h':Hit T q w)(hne:p≠q)
  (hs:(T.carrier p).upper=(T.carrier q).upper):T.x p≠T.x q:=by
 intro he
 have hp:=T.unitRad h.unit
 have hq:=T.unitRad h'.unit
 rw[he] at hp
 apply hne
 apply T.injective he
 have hab:(T.y p-T.y w)^2=(T.y q-T.y w)^2:=by linarith[hp,hq]
 rcases sq_eq_sq_iff_eq_or_eq_neg.mp hab with h₀ | h₀
 ·linarith
 cases hu:(T.carrier q).upper
 ·linarith[h.down (hs.trans hu),h'.down hu,h₀]
 ·linarith[h.up (hs.trans hu),h'.up hu,h₀]
lemma Hit.slIdentity:
  slp ((T.carrier p).ax (T.x w))*(T.y p-T.y w)=-(T.x p-T.x w):=by
 have hv:=abs_pos.mp ((by norm_num:(0:ℝ)<1/5).trans_le h.vertical)
 have hrad:Real.sqrt (1-(T.x w-T.x p)^2)=|T.y p-T.y w|:=by
  rw[show 1-(T.x w-T.x p)^2=(T.y p-T.y w)^2 by linarith only[(T.unitRad h.unit)],
   Real.sqrt_sq_eq_abs]
 by_cases hp:0<=T.y p
 ·have hh:=h.up (by simp[Frm.carrier,hp])
  rw[absOfNN (by linarith:0<=T.y p-T.y w)] at hrad
  simp only[Frm.carrier,Arc.ax,hp,decide_true,if_true,slp,hrad]
  rw[div_mul_cancel₀ _ hv,neg_sub]
 ·have hh:=h.down (by simp[Frm.carrier,hp])
  rw[abs_of_nonpos (by linarith:T.y p-T.y w<=0)] at hrad
  have hu:(T.carrier p).ax (T.x w)=-(T.x w-T.x p):=by
   simp[Frm.carrier,Arc.ax,hp]
  rw[hu,slNeg,slp,hrad,div_neg,neg_neg,div_mul_cancel₀ _ hv,neg_sub]
lemma Hit.oppDeficit (h':Hit T q w)
  (hs:(T.carrier p).upper≠(T.carrier q).upper):
  (2*T.x w-T.x p-T.x q)^2<=4-dist p q^2 ∧
  4-dist p q^2<=26*(2*T.x w-T.x p-T.x q)^2:=by
 have hp:=T.unitRad h.unit
 have hq:=T.unitRad h'.unit
 have hd:=T.distSq p q
 let X:=2*T.x w-T.x p-T.x q
 let Y:=T.y p+T.y q-2*T.y w
 have hsum:4-dist p q^2=X^2+Y^2:=by
  unfold X Y
  linarith[hp,hq,hd]
 have hv:2/5<=|T.y p-T.y q|:=by
  cases ha:(T.carrier p).upper <;> cases hb:(T.carrier q).upper <;>
   simp[ha,hb,ne_eq,not_true_eq_false,Bool.false_eq_true] at hs
  ·apply le_abs.mpr;right;linarith[h.down ha,h'.up hb]
  ·apply le_abs.mpr;left;linarith[h.up ha,h'.down hb]
 have hx:|T.x p-T.x q|<=2:=by
  have ht:=abs_sub_le (T.x p) (T.x w) (T.x q)
  rw[absSubC (T.x w) (T.x q)] at ht
  linarith[ht,T.xLe h.unit,T.xLe h'.unit]
 have he:Y*(T.y p-T.y q)=X*(T.x p-T.x q):=by
  unfold X Y
  linarith[hp,hq]
 have hy:|Y|<=5*|X|:=by
  have he':=congrArg (fun t:ℝ=>|t|) he
  simp[abs_mul] at he'
  linarith[he',mulLeL hv (absNN Y),
   mulLeL hx (absNN X)]
 have hsquare:=pow_le_pow_left₀ (absNN _) hy 2
 rw[mul_pow,sq_abs,sq_abs] at hsquare
 rw[hsum]
 change X^2<=X^2+Y^2∧X^2+Y^2<=26*X^2
 constructor <;> linarith[sqNN Y,hsquare]
lemma Hit.gapPos (h':Hit T q w) (hne:p ≠ q) (hopp:dist p q≠2):
  0 < |(T.carrier p).gap (T.carrier q) (T.x w)|:=by
 by_cases hs:(T.carrier p).upper=(T.carrier q).upper
 ·rw[Arc.gapAbsSame hs,Frm.carA,Frm.carA]
  exact abs_pos.mpr (sub_ne_zero.mpr (h.uniqueCt h' hne hs))
 rw[Arc.gapAbsOpp hs,Frm.carA,Frm.carA]
 apply abs_pos.mpr
 intro he
 obtain⟨hl,hu⟩:=h.oppDeficit h' hs
 rw[he] at hl hu
 apply hopp
 nlinarith[hl,hu,dist_nonneg (x:=p) (y:=q)]
end
structure Pch(F:Fam)(T:Frm):Prop where
 a:∀w∈F.ctrs,Hit T (F.a w) w
 b:∀w∈F.ctrs,Hit T (F.b w) w
 c:∀w∈F.ctrs,Hit T (F.c w) w
variable{F G:Fam}
lemma Pch.window(h:Pch F T){z:E2}(hz:z∈F.ctrs):Win T z:=(h.a z hz).window
lemma Pch.sub(h:Pch F T)(hg:SubFam G F):Pch G T:=by
 constructor
 ·rw[hg.a];exact fun w hw=>h.a w (hg.ctrs hw)
 ·rw[hg.b];exact fun w hw=>h.b w (hg.ctrs hw)
 ·rw[hg.c];exact fun w hw=>h.c w (hg.ctrs hw)
lemma Pch.roll(h:Pch F T):Pch F.roll T:=⟨h.b,h.c,h.a⟩
lemma Pch.flip(h:Pch F T):Pch F.flip T:=⟨h.b,h.a,h.c⟩
lemma Hit.invert(h:Hit T p w):Hit T.invert p w:=by
 refine⟨h.unit,?_,?_⟩
 ·simpa[Win,Frm.xInvert,Frm.yInvert,abs_neg] using h.window
 ·rw[Frm.yInvert,Frm.yInvert,neg_sub_neg,absSubC]
  exact h.vertical
lemma Pch.invert(h:Pch F T):Pch F T.invert:=⟨fun z hz=>(h.a z hz).invert,fun z hz=>(h.b z hz).invert,fun z hz=>(h.c z hz).invert⟩
lemma Hit.upInvert(h:Hit T p w):(T.invert.carrier p).upper=!(T.carrier p).upper:=by
 have hn:T.y p≠0:=by
  intro he
  have hh:=h.vertical
  rw[he,zero_sub,abs_neg] at hh
  linarith[hh,h.window.2]
 rcases lt_or_gt_of_ne hn with hl | hu
 ·simp[Frm.carrier,not_le.mpr hl,hl.le]
 ·simp[Frm.carrier,hu.le,not_le.mpr hu]
lemma Pair.gapPos{u v:E2->E2} (h:Pair F u v) (hc:F.clean)
  (hu:Hit T (u w) w) (hv:Hit T (v w) w) (hw:w ∈ F.ctrs):
  0 < |(T.carrier (u w)).gap (T.carrier (v w)) (T.x w)|:=
 hu.gapPos hv (h w hw).2.2.1 ((fun hd=>hc w hw ⟨u w,(h w hw).1,v w,(h w hw).2.1,hd,(h w hw).2.2.2⟩))
end
section
variable{F G:Fam}{T:Frm}
abbrev Tile:=Fin 4×ℤ×ℤ
def bins:Fset ℤ:=Icc (-3000) 3000
def tiles:Fset Tile:=univ ×ˢ bins ×ˢ bins
lemma tilesNe:tiles.Nonempty:=⟨(0,0,0),by simp[tiles,bins]⟩
def ch(p:E2) (q:Tile):Frm:=
 let U:=Frm.ax q.1
 U.shift (U.x p+q.2.1/1000) (U.y p+q.2.2/1000)
lemma grd{x y:ℝ}(h:|x-y|<=3):
  ∃i∈bins,|x-(y+i/1000)|<=1/1000:=by
 let t:=(x-y)*1000
 have ht:=Int.floor_le t
 refine⟨⌊t⌋,mem_Icc.mpr ⟨Int.le_floor.mpr ?_,?_⟩,?_⟩
 ·push_cast
  unfold t
  linarith[(abs_le.mp h).1]
 ·apply(Int.cast_le (R:=ℝ)).mp
  push_cast
  unfold t at ht
  linarith[ht,(abs_le.mp h).2]
 ·have he:x-(y+⌊t⌋/1000)=(t-⌊t⌋)/1000:=by
   unfold t
   ring
  rw[he,abs_le]
  constructor <;> linarith[ht,(Int.lt_floor_add_one t)]
lemma coverSite(F:Fam) (w:E2) (hw:w∈F.ctrs)
  (p:E2) (hp:dist w p<=3):
  ∃q∈tiles,Hit (ch p q) (F.a w) w∧Hit (ch p q) (F.b w) w ∧
   Hit (ch p q) (F.c w) w:=by
 let⟨_,_,_,_,_,_,ha,hb,hc⟩:=F.valid w hw
 let⟨i,h₁,h₂,h₃⟩:=Frm.pickAx ha hb hc
 let U:=Frm.ax i
 have ht:=U.distSq w p
 have hd:=pow_le_pow_left₀ dist_nonneg hp 2
 have hx:|U.x w-U.x p|<=3:=
  le_of_sq_le_sq (by rw[sq_abs];linarith[ht,hd,sqNN (U.y w-U.y p)])
   (by norm_num)
 have hy:|U.y w-U.y p|<=3:=
  le_of_sq_le_sq (by rw[sq_abs];linarith[ht,hd,sqNN (U.x w-U.x p)])
   (by norm_num)
 let⟨j,hj,hj'⟩:=grd hx
 let⟨k,hk,hk'⟩:=grd hy
 let q:=(i,j,k)
 have aux (a:E2) (hu:dist a w=1) (hm:1/5<=|U.y a-U.y w|):
   Hit (ch p q) a w:=by
  refine⟨hu,(by
   simpa[Win,ch,q,Frm.xShift,Frm.yShift] using And.intro hj' hk'),?_⟩
  simpa[ch,q,Frm.yShift,subSubR] using hm
 refine⟨q,?_,aux _ ha h₁,aux _ hb h₂,aux _ hc h₃⟩
 unfold tiles
 rw[mem_product,mem_product]
 exact⟨mem_univ _,hj,hk⟩
lemma selWin(δ:ℝ) (hδ:0<δ):
  ∃η:ℝ,0<η∧∀F:Fam,4<=δ*F.pts.card->Dns F δ ->
   ∃(G:Fam) (T:Frm),SubFam G F∧G.pts=F.pts∧Dns G η∧Pch G T:=by
 let η:=(δ/4)^3/48/tiles.card
 have hpos:0<(tiles.card:ℝ):=by exact_mod_cast tilesNe.card_pos
 refine⟨η,by unfold η;positivity,fun F hn hd=>?_⟩
 let P:=fun _ _ _:E2=>(0:ℝ)<=0∧(0:ℝ)<=0
 obtain⟨q,_,hq⟩:=rowSel (pairAB F).flip (pairBC F)
  (orderLargest F F.b (fun _=>0)) hδ hn le_rfl hd
 let S:=targets F F.b F.a F.c P q
 have hdist (w:E2) (hw:w∈S):dist w q.1<=3:=by
  obtain⟨_,i,_,hr,ha,_⟩:=memFilt.mp hw
  have h₀:=(pairAB F i hr.hi).2.2.2.1
  have h₁:=(pairAB F i hr.hi).2.2.2.2
  rw[ha] at h₀
  rw[hr.bi] at h₁
  linarith only[h₀,h₁,((pairAB F w hr.ht).2.2.2.2),dist_triangle q.1 i (F.b w),dist_triangle q.1 (F.b w) w,
   dist_comm w q.1,dist_comm i (F.b w)]
 let Good:=fun t w=>Hit (ch q.1 t) (F.a w) w∧Hit (ch q.1 t) (F.b w) w ∧
  Hit (ch q.1 t) (F.c w) w
 have hm (w:E2) (hw:w∈S):∃t∈tiles,Good t w:=
  coverSite F w (memFilt.mp hw).1 q.1 (hdist w hw)
 have hh:tiles.card*(η*(F.pts.card:ℝ)^2)<=(S.card:ℝ):=by
  unfold η
  rw[←mul_assoc,mul_div_cancel₀ _ hpos.ne']
  exact hq
 obtain⟨t,_,ht⟩:=pigeon S tiles Good hm tilesNe hh
 let _:DecidablePred (Good t):=fun _=>Classical.propDecidable _
 let U:=S.filter (Good t)
 have hu:U⊆F.ctrs:=(filter_subset _ S).trans (filter_subset _ _)
 exact⟨F.pick U hu,ch q.1 t,F.pickSub U hu,rfl,ht,
  fun _ hw=>(memFilt.mp hw).2.1,fun _ hw=>(memFilt.mp hw).2.2.1,
  fun _ hw=>(memFilt.mp hw).2.2.2⟩
structure Mks(G F:Fam):Prop where
 pts:G.pts⊆F.pts
 ctrs:G.ctrs⊆F.ctrs
 labels:∀w∈G.ctrs,
  ({G.a w,G.b w,G.c w}:Fset E2)={F.a w,F.b w,F.c w}
lemma Mks.of_sub(h:SubFam G F):Mks G F:=⟨h.pts,h.ctrs,fun _ _=>by rw[h.a,h.b,h.c]⟩
lemma Mks.trans{H:Fam}(h:Mks G F)(h':Mks F H):Mks G H:=⟨h.pts.trans h'.pts,h.ctrs.trans h'.ctrs,fun w hw =>
  (h.labels w hw).trans (h'.labels w (h.ctrs hw))⟩
lemma Mks.clean(h:Mks G F)(hc:F.clean):G.clean:=by
 intro w hw
 rintro⟨p,hp,q,hq,hd⟩
 exact hc w (h.ctrs hw) ⟨p,h.pts hp,q,h.pts hq,hd⟩
lemma rollMks(F:Fam):Mks F.roll F:=by
 refine⟨Subset.refl _,Subset.refl _,fun w _=>?_⟩
 change({F.b w,F.c w,F.a w}:Fset E2)=_
 ext
 simp
 tauto
lemma flipMks(F:Fam):Mks F.flip F:=by
 refine⟨Subset.refl _,Subset.refl _,fun w _=>?_⟩
 exact insert_comm _ _ _
lemma colors{α:Type} [FinT α] [Nonempty α] [DecidableEq α]
  (F:Fam) (f:E2->α) {δ:ℝ} (hd:Dns F δ):
  ∃(G:Fam) (c:α),SubFam G F∧G.pts=F.pts ∧
   Dns G (δ/Fintype.card α)∧∀w∈G.ctrs,f w=c:=by
 have hp:(0:ℝ)<Fintype.card α:=by exact_mod_cast Fintype.card_pos
 have hc:(univ:Fset α).card•(δ/Fintype.card α*(F.pts.card:ℝ)^2) <=
   (F.ctrs.card:ℝ):=by
  rw[card_univ,nsmul_eq_mul,←mul_assoc,mul_div_cancel₀ _ hp.ne']
  exact hd
 obtain⟨c,_,h⟩:=exists_le_card_fiber_of_nsmul_le_card_of_maps_to
  (f:=f) (s:=F.ctrs) (fun _ _=>mem_univ _) univ_nonempty hc
 exact⟨F.keep (fun w=>f w=c),c,F.keepSub _,rfl,h,fun _ hw=>(memFilt.mp hw).2⟩
structure Sgns(F:Fam)(T:Frm)(a b c:Bool):Prop where
 first:∀w∈F.ctrs,(T.carrier (F.a w)).upper=a
 second:∀w∈F.ctrs,(T.carrier (F.b w)).upper=b
 third:∀w∈F.ctrs,(T.carrier (F.c w)).upper=c
variable{a b c:Bool}
section
variable(h:Sgns F T a b c)
include h
lemma Sgns.roll:Sgns F.roll T b c a:=⟨h.second,h.third,h.first⟩
lemma Sgns.flip:Sgns F.flip T b a c:=⟨h.second,h.first,h.third⟩
lemma Sgns.sub(hg:SubFam G F):Sgns G T a b c:=by
 constructor
 ·rw[hg.a];exact fun w hw=>h.first w (hg.ctrs hw)
 ·rw[hg.b];exact fun w hw=>h.second w (hg.ctrs hw)
 ·rw[hg.c];exact fun w hw=>h.third w (hg.ctrs hw)
lemma Sgns.invert (hp:Pch F T):
  Sgns F T.invert (!a) (!b) (!c):=by
 constructor
 ·intro w hw;rw[(hp.a _ hw).upInvert,h.first w hw]
 ·intro w hw;rw[(hp.b _ hw).upInvert,h.second w hw]
 ·intro w hw;rw[(hp.c _ hw).upInvert,h.third w hw]
end
lemma orient{δ:ℝ}(hp:Pch F T)(h:Sgns F T a b c)(hs:F.sepd)
  (hd:Dns F δ):
  ∃(G:Fam)(U:Frm)(s:Bool),Mks G F∧G.pts=F.pts ∧
   G.sepd∧Dns G δ∧Pch G U∧Sgns G U true true s:=by
 have roll₂:=(rollMks F.roll).trans (rollMks F)
 have he:=Mks.of_sub (SubFam.refl F)
 cases a <;> cases b <;> cases c
 ·exact⟨F,_,_,he,rfl,hs,hd,hp.invert,h.invert hp⟩
 ·exact⟨F,_,_,he,rfl,hs,hd,hp.invert,h.invert hp⟩
 ·exact⟨F.roll.roll,_,_,roll₂,rfl,hs.roll.roll,hd,hp.invert.roll.roll,(h.invert hp).roll.roll⟩
 ·exact⟨F.roll,_,_,rollMks F,rfl,hs.roll,hd,hp.roll,h.roll⟩
 ·exact⟨F.roll,_,_,rollMks F,rfl,hs.roll,hd,hp.invert.roll,(h.invert hp).roll⟩
 ·exact⟨F.roll.roll,_,_,roll₂,rfl,hs.roll.roll,hd,hp.roll.roll,h.roll.roll⟩
 ·exact⟨F,_,_,he,rfl,hs,hd,hp,h⟩
 ·exact⟨F,_,_,he,rfl,hs,hd,hp,h⟩
lemma selCh(δ:ℝ) (hδ:0<δ):
  ∃η:ℝ,0<η∧∀F:Fam,4<=δ*F.pts.card->F.sepd->Dns F δ ->
   ∃(G:Fam) (U:Frm) (s:Bool),Mks G F∧G.pts=F.pts ∧
    G.sepd∧Dns G η∧Pch G U∧Sgns G U true true s:=by
 let⟨γ,hγ,hw⟩:=selWin δ hδ
 refine⟨γ/Fintype.card (Bool × Bool × Bool),by positivity,fun F hn hs hd=>?_⟩
 let⟨G,T,hg,hp,hD,hpatch⟩:=hw F hn hd
 let⟨H,⟨a,b,c⟩,hh,hp',hD',hf⟩:=colors G (fun w=>((T.carrier (G.a w)).upper,(T.carrier (G.b w)).upper,
  (T.carrier (G.c w)).upper)) hD
 let⟨L,U,s,hm,he,hsep,hdata⟩:=
  orient (hpatch.sub hh) (by
   constructor
   ·rw[hh.a];exact fun w hw=>congrArg Prod.fst (hf w hw)
   ·rw[hh.b];exact fun w hw=>congrArg (fun p=>p.2.1) (hf w hw)
   ·rw[hh.c];exact fun w hw=>congrArg (fun p=>p.2.2) (hf w hw)) ((hh.trans hg).sepd hs) hD'
 exact⟨L,U,s,hm.trans (Mks.of_sub (hh.trans hg)),he.trans (hp'.trans hp),hsep,hdata⟩
end
section
variable{F G:Fam}{u v:E2->E2}{t:ℝ}{a b:E2}
def rankBin(P:Fset E2)(f:E2->ℝ)(t:ℝ)(a:E2):ℕ:=⌊((P.filter fun p=>f p<f a).card:ℝ)/t⌋₊
def loBin(P:Fset E2)(f:E2->ℝ)(t:ℝ)(b:E2):Fset E2:=P.filter fun a=>f a<f b∧rankBin P f t a=rankBin P f t b
lemma rank_le(P:Fset E2)(f:E2->ℝ)(ht:0<t)
  (h:f a<=f b):rankBin P f t a<=rankBin P f t b:=by
 apply Nat.floor_mono
 apply divLeR _ ht.le
 apply Nat.cast_le.mpr
 apply cardLe
 intro p hp
 obtain⟨hp,hl⟩:=memFilt.mp hp
 exact memFilt.mpr ⟨hp,hl.trans_le h⟩
lemma loCard(P:Fset E2)(f:E2->ℝ)(ht:0<t)(b:E2):
  ((loBin P f t b).card:ℝ)<=t:=by
 let S:=loBin P f t b
 rcases S.eq_empty_or_nonempty with h | h
 ·change(S.card:ℝ)<=t
  rw[h,card_empty,Nat.cast_zero];exact ht.le
 let⟨a,ha,hmin⟩:=S.exists_min_image f h
 let A:=P.filter fun p=>f p<f a
 let B:=P.filter fun p=>f p<f b
 let⟨_,hab,he⟩:=memFilt.mp ha
 have hs:A∪S⊆B:=by
  intro x hx
  rcases mem_union.mp hx with hx | hx
  ·let⟨hx,hx'⟩:=memFilt.mp hx
   exact memFilt.mpr ⟨hx,hx'.trans hab⟩
  ·let⟨hx,hx',_⟩:=memFilt.mp hx
   exact memFilt.mpr ⟨hx,hx'⟩
 have hc:=cardLe hs
 rw[card_union_of_disjoint (by
  apply disjoint_left.mpr
  intro x hx hx'
  exact(hmin x hx').not_gt (memFilt.mp hx).2)] at hc
 have h₁:(rankBin P f t a:ℝ)*t<=A.card:=
  (le_div_iff₀ ht).mp (Nat.floor_le (by positivity:0<=(A.card:ℝ)/t))
 have h₂:(B.card:ℝ)<((rankBin P f t b:ℝ)+1)*t:=
  (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
 rw[he] at h₁
 have h₃:(A.card:ℝ)+S.card<=B.card:=by exact_mod_cast hc
 change(S.card:ℝ)<=t
 linarith
def clash(F:Fam)(f:E2->ℝ)(t:ℝ)(u v:E2->E2):=F.ctrs.filter fun w=>u w∈loBin F.pts f t (v w)
lemma clashBd(h:Pair F u v) (f:E2->ℝ) (ht:0<t):
  ((clash F f t u v).card:ℝ)<=2*t*F.pts.card:=by
 let S:=clash F f t u v
 have hm:Set.MapsTo v S F.pts:=fun z hz=>(h z (memFilt.mp hz).1).2.1
 let W:=fun b=>S.filter fun z=>v z=b
 have hc (b:E2):((W b).card:ℝ)<=2*t:=by
  let A:=loBin F.pts f t b
  have ha:∀z∈W b,u z∈A∧v z∈({b}:Fset E2):=by
   intro z hz
   obtain⟨hs',rfl⟩:=memFilt.mp hz
   exact⟨(memFilt.mp hs').2,mem_singleton_self _⟩
  have hh:=h.cardCap _ _ _ ((filter_subset _ S).trans (filter_subset _ _)) ha
  rw[card_singleton,mul_one] at hh
  exact(show((W b).card:ℝ)<=2*A.card by exact_mod_cast hh).trans
   (mulLeL (loCard _ _ ht _) (by norm_num))
 calc
  _=∑ b∈F.pts,((W b).card:ℝ):=by unfold W;exact_mod_cast (card_eq_sum_card_fiberwise hm)
  _<=∑ _∈F.pts,2*t:=sumLe fun b _=>hc b
  _=_:=by rw[sum_const,nsmul_eq_mul,mul_comm]
def clashBoth(F:Fam)(f:E2->ℝ)(t:ℝ)(u v:E2->E2):=clash F f t u v∪clash F f t v u
lemma bothBd(h:Pair F u v)(f:E2->ℝ)(ht:0<t):
  ((clashBoth F f t u v).card:ℝ)<=4*t*F.pts.card:=by
 have hc:((clashBoth F f t u v).card:ℝ) <=
   (clash F f t u v).card+((clash F f t v u).card:ℝ):=by
  unfold clashBoth;exact_mod_cast card_union_le _ _
 linarith[hc,clashBd h f ht,clashBd h.flip f ht]
def Below(F:Fam)(f:E2->ℝ)(u v:E2->E2):Prop:=∀w∈F.ctrs,∀z∈F.ctrs,f (u w)<f (v z)
def OrdPair(F:Fam)(f:E2->ℝ)(u v:E2->E2):Prop:=(∀w∈F.ctrs,f (u w)=f (v w))∨Below F f u v∨Below F f v u
structure Ord(F:Fam)(f:E2->ℝ):Prop where
 ab:OrdPair F f F.a F.b
 ac:OrdPair F f F.a F.c
 bc:OrdPair F f F.b F.c
lemma OrdPair.flip{f:E2->ℝ}(h:OrdPair F f u v):OrdPair F f v u:=by
 rcases h with h | h | h
 ·exact Or.inl (fun w hw=>(h w hw).symm)
 ·exact Or.inr (Or.inr h)
 ·exact Or.inr (Or.inl h)
lemma Ord.roll{f:E2->ℝ}(h:Ord F f):Ord F.roll f:=⟨h.bc,h.ab.flip,h.ac.flip⟩
lemma Ord.flip{f:E2->ℝ}(h:Ord F f):Ord F.flip f:=⟨h.ab.flip,h.bc,h.ac⟩
lemma OrdPair.apart{f:E2->ℝ}(h:OrdPair F f u v)
  (hne:∃w∈F.ctrs,f (u w)≠f (v w)):Below F f u v∨Below F f v u:=by
 obtain⟨w,hw,hw'⟩:=hne
 exact h.resolve_left fun he=>hw' (he w hw)
lemma ordOfBins(h:Pair F u v) (f:E2->ℝ) (ht:0<t)
  (hs:G.ctrs⊆F.ctrs) (hc:∀w∈G.ctrs,w ∉ clashBoth F f t u v)
  (i j:ℕ) (hu:∀w∈G.ctrs,rankBin F.pts f t (u w)=i)
  (hv:∀w∈G.ctrs,rankBin F.pts f t (v w)=j):
  OrdPair G f u v:=by
 rcases lt_trichotomy i j with hij | hij | hij
 ·right;left
  intro w hw z hz
  apply lt_of_not_ge
  intro he
  have hh:=rank_le F.pts f ht he
  rw[hu w hw,hv z hz] at hh
  exact hij.not_ge hh
 ·left
  intro w hw
  exact (by
   rcases lt_trichotomy (f (u w)) (f (v w)) with hl | h' | hl
   ·exact False.elim ((hc w hw) (memUnL _
     (memFilt.mpr ⟨(hs hw),memFilt.mpr ⟨(h w (hs hw)).1,hl,((hu w hw).trans (hij.trans (hv w hw).symm))⟩⟩)))
   ·exact h'
   ·exact False.elim ((hc w hw) (memUnR _
     (memFilt.mpr ⟨(hs hw),memFilt.mpr ⟨(h w (hs hw)).2.1,hl,((hu w hw).trans (hij.trans (hv w hw).symm)).symm⟩⟩))))
 ·right;right
  intro w hw z hz
  apply lt_of_not_ge
  intro he
  have hh:=rank_le F.pts f ht he
  rw[hv w hw,hu z hz] at hh
  exact hij.not_ge hh
def collisions(F:Fam)(f:E2->ℝ)(t:ℝ):=clashBoth F f t F.a F.b∪(clashBoth F f t F.a F.c∪clashBoth F f t F.b F.c)
lemma cntCollisions(F:Fam)(f:E2->ℝ)(ht:0<t):
  ((collisions F f t).card:ℝ)<=12*t*F.pts.card:=by
 have hc:((collisions F f t).card:ℝ)<=(clashBoth F f t F.a F.b).card +
   (((clashBoth F f t F.a F.c).card:ℝ)+(clashBoth F f t F.b F.c).card):=by
  unfold collisions
  norm_cast
  exact(card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
 linarith[hc,bothBd (pairAB F) f ht,bothBd (pairAC F) f ht,
  bothBd (pairBC F) f ht]
lemma selOrder(δ:ℝ) (hδ:0<δ):
  ∃η:ℝ,0<η∧∀(F:Fam) (f:E2->ℝ),0<F.pts.card->Dns F δ ->
   ∃G:Fam,SubFam G F∧G.pts=F.pts∧Dns G η∧Ord G f:=by
 let R:=range (⌊24/δ⌋₊+1)
 let Q:=R ×ˢ R ×ˢ R
 let η:=δ/2/Q.card
 have hn:R.Nonempty:=⟨0,mem_range.mpr (Nat.succ_pos _)⟩
 have hq:Q.Nonempty:=hn.product (hn.product hn)
 have hc:0<(Q.card:ℝ):=by exact_mod_cast hq.card_pos
 refine⟨η,by unfold η;positivity,fun F f hp hd=>?_⟩
 let t:=δ/24*F.pts.card
 have ht:0<t:=by unfold t;positivity
 let S:=F.ctrs \ collisions F f t
 have hs:δ/2*(F.pts.card:ℝ)^2<=S.card:=by
  have hu:(F.ctrs.card:ℝ)<=S.card+((collisions F f t).card:ℝ):=by
   unfold S
   exact_mod_cast card_le_card_sdiff_add_card
  have he:=cntCollisions F f ht
  change((collisions F f t).card:ℝ)<=12*(δ/24*F.pts.card)*F.pts.card at he
  unfold Dns at hd
  linarith only[hu,he,hd]
 let r:=rankBin F.pts f t
 let c:=fun z=>(r (F.a z),r (F.b z),r (F.c z))
 have hm (w:E2) (_:w∈S):c w∈Q:=by
  have hl (p:E2):r p∈R:=(show rankBin F.pts f (δ/24*F.pts.card) p∈range (⌊24/δ⌋₊+1) from by
   rw[mem_range,Nat.lt_succ_iff]
   apply Nat.floor_mono
   apply(div_le_iff₀ (by positivity)).mpr
   calc
    _<=(F.pts.card:ℝ):=Nat.cast_le.mpr (card_filter_le _ _)
    _=_:=by field_simp)
  exact mem_product.mpr ⟨hl _,mem_product.mpr ⟨hl _,hl _⟩⟩
 have he:Q.card•(η*(F.pts.card:ℝ)^2)<=(S.card:ℝ):=by
  unfold η
  rw[nsmul_eq_mul,←mul_assoc,mul_div_cancel₀ _ hc.ne']
  exact hs
 obtain⟨⟨i,j,k⟩,_,hm'⟩:=exists_le_card_fiber_of_nsmul_le_card_of_maps_to hm hq he
 let T:=S.filter fun w=>c w=(i,j,k)
 have hT:T⊆F.ctrs:=(filter_subset _ S).trans sdiff_subset
 let G:=F.pick T hT
 have hfree (w:E2) (hw:w∈G.ctrs):w ∉ collisions F f t:=
  (mem_sdiff.mp (memFilt.mp hw).1).2
 have hr (w:E2) (hw:w∈G.ctrs):c w=(i,j,k):=(memFilt.mp hw).2
 have ha (w:E2) (hw:w∈G.ctrs):r (F.a w)=i:=congrArg Prod.fst (hr w hw)
 have hb (w:E2) (hw:w∈G.ctrs):r (F.b w)=j:=congrArg (fun p=>p.2.1) (hr w hw)
 have hz (w:E2) (hw:w∈G.ctrs):r (F.c w)=k:=congrArg (fun p=>p.2.2) (hr w hw)
 refine⟨G,F.pickSub T hT,rfl,hm',?_,?_,?_⟩
 ·exact ordOfBins (G:=G) (pairAB F) f ht hT
   (fun w hw h=>hfree w hw (memUnL _ h)) i j ha hb
 ·exact ordOfBins (G:=G) (pairAC F) f ht hT
   (fun w hw h=>hfree w hw (memUnR _ (memUnL _ h))) i k ha hz
 ·exact ordOfBins (G:=G) (pairBC F) f ht hT
   (fun w hw h=>hfree w hw (memUnR _ (memUnR _ h))) j k hb hz
lemma ordApart{f:E2->ℝ}(h:Pair F u v)
  (hi:Set.InjOn f F.pts)(ho:OrdPair F f u v)(w z:E2)
  (hw:w∈F.ctrs)(hz:z∈F.ctrs):u w≠v z:=by
 have he:=h w hw
 rcases ho.apart ⟨w,hw,(fun e=>he.2.2.1 (hi he.1 he.2.1 e))⟩ with hl | hl
 ·exact fun e=>(hl w hw z hz).ne (congrArg f e)
 ·exact fun e=>(hl z hz w hw).ne (congrArg f e.symm)
lemma selSep(δ:ℝ)(hδ:0<δ):
  ∃η:ℝ,0<η∧∀F:Fam,0<F.pts.card->Dns F δ ->
   ∃G:Fam,SubFam G F∧G.pts=F.pts∧Dns G η∧G.sepd:=by
 obtain⟨η,hη,h⟩:=selOrder δ hδ
 refine⟨η,hη,fun F hp hd=>?_⟩
 obtain⟨f,hi⟩:∃f:E2->ℝ,Set.InjOn f F.pts:=by
  let f:=fun p:E2=>if hp:p∈F.pts then ((F.pts.equivFin ⟨p,hp⟩).val:ℝ) else 0
  refine⟨f,fun x hx y hy he=>?_⟩
  change x∈F.pts at hx
  change y∈F.pts at hy
  unfold f at he
  rw[dif_pos hx,dif_pos hy] at he
  exact congrArg Subtype.val (F.pts.equivFin.injective (Fin.ext (Nat.cast_injective he)))
 obtain⟨G,hg,he,hD,ho⟩:=h F f hp hd
 rw[←he] at hi
 refine⟨G,hg,he,hD,fun w hw z hz=>?_⟩
 exact⟨ordApart (pairAB G) hi ho.ab w z hw hz,
  ordApart (pairAC G) hi ho.ac w z hw hz,
  ordApart (pairBC G) hi ho.bc w z hw hz⟩
end
section
def Closest(x:E2->ℝ)(i j t:E2):Prop:=|x i-x j|<=|x t-x i|∧|x i-x j|<=|x t-x j|
lemma orderClosest(F:Fam) (b:E2->E2) (x:E2->ℝ):
  CanOrder F b (Closest x):=by
 intro i j t _
 rcases le_total |x i-x j| |x t-x i| with h | h
 ·rcases le_total |x i-x j| |x t-x j| with h' | h'
  ·exact Or.inl ⟨h,h'⟩
  ·right;right;left
   unfold Closest
   rw[absSubC (x j),absSubC (x i) (x t)]
   exact⟨h',h'.trans h⟩
 ·rcases le_total |x t-x i| |x t-x j| with h' | h'
  ·right;right;right;right;left
   unfold Closest
   rw[absSubC (x j) (x t),absSubC (x j) (x i)]
   exact⟨h',h⟩
  ·right;right;left
   unfold Closest
   rw[absSubC (x j),absSubC (x i) (x t)]
   exact⟨h'.trans h,h'⟩
lemma nearby{x y z u v ε:ℝ}(hε:0<=ε)(hε':ε<=1/8)
  (hy:|x-y|<=|z-x|)(hz:|x-y|<=|z-y|)
  (hu:|u-y|<=ε*|x-y|)(hv:|v-z|<=ε*|z-x|):
  |z-u|<=3*|z-x|∧|z-x|/4<=|v-u|∧|v-u|<=4*|z-x|:=by
 have ha:=abs_sub_le z x y
 have hb:=abs_sub_le z y x
 rw[absSubC y x] at hb
 have hc:=abs_sub_le z u y
 have hd:=abs_sub_le z y u
 rw[absSubC y u] at hd
 have he:=abs_sub_le z v u
 rw[absSubC z v] at he
 have hf:=abs_sub_le v z u
 have hu':=hu.trans ((mulLeL hy hε).trans
  (mulLeR hε' (absNN _)))
 have hv':=hv.trans (mulLeR hε' (absNN _))
 constructor
 ·linarith
 constructor
 ·linarith
 ·linarith
def rowConst(l L:ℝ):=max (8/l) (4*(L+1))
lemma compareShift{D d l L ε X Y U W:ℝ} (hd:0 < d) (hD:0 < D)
  (hl:0 < l) (hL:0 <= L) (hε:0 <= ε) (hε':ε<=1/8) (hεl:6 * ε <= l)
  (hlo:l * d * D <= |X|) (hhi:|X| <= L * d * D)
  (hshift:|Y - X| <= ε * d * W) (hw:W<=3 * D)
  (hu:D/4 <= U) (hu':U<=4 * D):
  0 < |Y|∧0 < U ∧ Comp (rowConst l L) |Y| (d * U):=by
 have hdD:=mul_pos hd hD
 have hw':=hshift.trans (mulLeL hw (mulNN hε hd.le))
 have he:=abs_sub_abs_le_abs_sub Y X
 have he':=abs_sub_abs_le_abs_sub X Y
 rw[absSubC X Y] at he'
 have low:(l/2)*(d * D) <= |Y|:=by
  linarith[hlo,he',hw',mulLeR hεl hdD.le]
 have high:|Y|<=(L+1)*(d * D):=by
  linarith[hhi,he,hw',mulLeR hε' hdD.le,hdD]
 have hy:=lt_of_lt_of_le (by positivity) low
 have hu₀:=lt_of_lt_of_le (by positivity) hu
 refine⟨hy,hu₀,?_,?_⟩
 ·have hmul:=mulLeL (mulLeL hu hd.le)
   (by positivity:0<=4*(L+1))
  apply le_trans _ (mulLeR (leMaxR _ _) (mul_pos hd hu₀).le)
  linarith[high,hmul]
 ·apply le_trans _ (mulLeR (leMaxL _ _) hy.le)
  rw[div_mul_eq_mul_div,le_div_iff₀ hl]
  linarith[low,mulLeR (mulLeL hu' hd.le) hl.le]
structure RowControl(F:Fam) (x d:E2->ℝ) (A:E2->ℝ->ℝ)
  (V:E2->E2->Fin 2->ℝ) (l L ε:ℝ):Prop where
 positive:∀t∈F.ctrs,0<d (F.b t)
 unique:∀i∈F.ctrs,∀t∈F.ctrs,F.b i=F.b t->i≠t->x i≠x t
 gap:∀i∈F.ctrs,∀t∈F.ctrs,F.b i=F.b t ->
  l*d (F.b t)*|x t-x i|<=|A (F.a t) (x t)-A (F.a i) (x t)| ∧
  |A (F.a t) (x t)-A (F.a i) (x t)|<=L*d (F.b t)*|x t-x i|
 shift:∀i∈F.ctrs,∀t∈F.ctrs,F.b i=F.b t->∀w∈F.ctrs,
  |(A (F.a t) (x w)-A (F.a i) (x w))-(A (F.a t) (x t)-A (F.a i) (x t))| <=
   ε*d (F.b t)*|x t-x w|
 approx:∀i∈F.ctrs,∀t∈F.ctrs,F.b i=F.b t->i≠t ->
  ∃k:Fin 2,V (F.a i) (F.c t) k∈F.ctrs.image x ∧
   |V (F.a i) (F.c t) k-x t|<=ε*|x t-x i|
variable{F:Fam}{x d:E2->ℝ}{A:E2->ℝ->ℝ}
 {V:E2->E2->Fin 2->ℝ}{l L ε:ℝ}
def rowX(A:E2->ℝ->ℝ)(V:E2->E2->Fin 2->ℝ)
  (q:E2×E2)(m:Fin 2×Fin 2)(a:E2):=|A a (V q.1 q.2 m.1)-A q.1 (V q.1 q.2 m.1)|
def rowZ(V:E2->E2->Fin 2->ℝ)
  (q:E2×E2)(m:Fin 2×Fin 2)(c:E2):=|V q.1 c m.2-V q.1 q.2 m.1|
def RowProd(F:Fam) (d:E2->ℝ) (A:E2->ℝ->ℝ)
  (V:E2->E2->Fin 2->ℝ) (l L:ℝ) (q:E2 × E2) (m:Fin 2 × Fin 2) (t:E2):Prop:=
 0<rowX A V q m (F.a t)∧0<d (F.b t)∧0<rowZ V q m (F.c t) ∧
 Comp (rowConst l L) (rowX A V q m (F.a t)) (d (F.b t)*rowZ V q m (F.c t))
lemma selRows(sparse:AddSparse) (δ:ℝ) (hδ:0<δ)
  (l L:ℝ) (hl:0<l) (hL:0<=L):
  ∃η:ℝ,0<η∧∀K:ℕ,∃N:ℕ,∀(F:Fam) (x d:E2->ℝ)
   (A:E2->ℝ->ℝ) (V:E2->E2->Fin 2->ℝ) (ε:ℝ),
   N<=F.pts.card->F.sepd->Dns F δ ->
   0<=ε->ε<=1/8->6*ε<=l->RowControl F x d A V l L ε ->
   ∃(G:Fam) (r:ℝ),Sel F G η K∧0<r ∧
    ∀w∈G.ctrs,Bin r (d (F.b w)):=by
 let γ:=(δ/4)^3/192
 have hγ:0<γ:=by unfold γ;positivity
 have hC:1<=rowConst l L:=le_trans (by linarith:1<=4*(L+1)) (leMaxR _ _)
 obtain⟨η,hη,hs⟩:=selMiddle sparse γ hγ _ hC
 refine⟨η,hη,fun K=>?_⟩
 obtain⟨N,hN⟩:=hs K
 obtain⟨M,hM⟩:=exists_nat_gt (4/δ)
 refine⟨max M N,fun F x d A V ε hn hsep hD hε hε' hεl h=>?_⟩
 have hh:4<=δ*F.pts.card:=by
  rw[mul_comm,←div_le_iff₀ hδ]
  exact hM.le.trans (Nat.cast_le.mpr (le_of_max_le_left hn))
 obtain⟨q,_,hq⟩:=rowSel (pairAB F).flip (pairBC F) (orderClosest F F.b x)
  hδ hh le_rfl hD
 let S:=targets F F.b F.a F.c (Closest x) q
 let U:=(univ:Fset (Fin 2 × Fin 2))
 have hu:U.card=4:=by simp[U]
 have hc:U.card*(γ*(F.pts.card:ℝ)^2)<=(S.card:ℝ):=by
  rw[hu]
  unfold γ
  apply le_trans _ hq
  push_cast
  ring_nf
  exact le_rfl
 obtain⟨m,_,hm⟩:=pigeon S U (RowProd F d A V l L q)
  ((fun t ht=>by
   obtain⟨_,i,j,hr,ha,hc,hclose⟩:=memFilt.mp ht
   obtain⟨k,hk,hk'⟩:=h.approx i hr.hi j hr.hj (hr.bi.trans hr.bj.symm) hr.ij
   obtain⟨m,_,hm⟩:=h.approx i hr.hi t hr.ht hr.bi hr.it
   rw[absSubC (x j)] at hk'
   obtain⟨hw,hu,hu'⟩:=nearby hε hε' hclose.1 hclose.2 hk' hm
   obtain⟨w,hw',he⟩:=inImg.mp hk
   have hshift:=h.shift i hr.hi t hr.ht hr.bi w hw'
   rw[he] at hshift
   obtain⟨hlo,hhi⟩:=h.gap i hr.hi t hr.ht hr.bi
   have hd:=h.positive t hr.ht
   have hD:0 < |x t - x i|:=
    abs_pos.mpr (sub_ne_zero.mpr (h.unique i hr.hi t hr.ht hr.bi hr.it).symm)
   obtain⟨hx,hz,hcomp⟩:=compareShift hd hD hl hL hε hε' hεl hlo hhi hshift hw hu hu'
   refine⟨(k,m),mem_univ _,?_⟩
   unfold RowProd rowX rowZ
   rw[←ha,←hc]
   exact⟨hx,hd,hz,hcomp⟩)) univ_nonempty hc
 let T:=S.filter (RowProd F d A V l L q m)
 have ht:T⊆F.ctrs:=(filter_subset _ S).trans (filter_subset _ _)
 let H:=F.pick T ht
 have hall (w:E2) (hw:w∈H.ctrs):RowProd F d A V l L q m w:=(memFilt.mp hw).2
 obtain⟨G,r,hG,hr,hbin⟩:=
  hN H (rowX A V q m) d (rowZ V q m) (le_of_max_le_right hn)
   ((F.pickSub T ht).sepd hsep) hm hall
 exact⟨G,r,hG.compose (F.pickSub T ht),hr,hbin⟩
end
section
def Frm.gap(T:Frm) (p q w:E2):ℝ:=
 (T.carrier p).gap (T.carrier q) (T.x w)
def Frm.atGr(T:Frm)(p:E2):=(T.carrier p).eval
variable{F G:Fam}{T:Frm}{p q z w i t:E2}
lemma gapSame(T:Frm)(p q w:E2)
  (hs:(T.carrier p).upper=(T.carrier q).upper):|T.gap p q w|=|T.x p-T.x q|:=Arc.gapAbsSame hs _
lemma gapOpp(T:Frm)(p q w:E2)
  (hs:(T.carrier p).upper≠(T.carrier q).upper):|T.gap p q w|=|2*T.x w-T.x p-T.x q|:=Arc.gapAbsOpp hs _
lemma gapSwap(T:Frm)(p q w:E2):T.gap p q w=-T.gap q p w:=by
 unfold Frm.gap Arc.gap
 ring
lemma gapTriangle(T:Frm)(p q z w:E2):
  T.gap p z w=T.gap p q w+T.gap q z w:=by
 unfold Frm.gap Arc.gap
 ring
lemma gapChange(T:Frm)(p q z w:E2)
  (hs:(T.carrier p).upper=(T.carrier q).upper):|T.gap p z w-T.gap q z w|=|T.x p-T.x q|:=by rw[gapTriangle T p q z w,add_sub_cancel_right,gapSame T p q w hs]
def rowTol(l:ℝ):=min (1/8) (l/12)
def rowWd(l:ℝ):=rowTol l/grL
def rowFar(l L:ℝ):=1+4*(grL*(L+1))/rowTol l
variable{l L:ℝ}
lemma rowTolPos(hl:0<l):0<rowTol l:=by unfold rowTol;positivity
lemma rowWdPos(hl:0<l):0<rowWd l:=div_pos (rowTolPos hl) grLPos
lemma rowWdSmall(hl:0<l):
  rowWd l<=1∧rowWd l<=l/2∧grL*rowWd l=rowTol l:=by
 have he:grL*rowWd l=rowTol l:=mul_div_cancel₀ _ grLPos.ne'
 have hu:rowWd l<=rowTol l:=
  he ▸ le_mul_of_one_le_left (rowWdPos hl).le grLOne
 have h₁:rowTol l<=1/8:=min_le_left _ _
 have h₂:rowTol l<=l/12:=min_le_right _ _
 exact⟨by linarith,by linarith,he⟩
lemma rowFarOne(hl:0<l)(hL:0<=L):1<=rowFar l L:=by
 have:=rowTolPos hl
 have:=grLPos
 exact leAddNNR (by positivity)
structure RowGeom(F:Fam) (T:Frm) (d:E2->ℝ) (l L:ℝ):Prop where
 patch:Pch F T
 pos:∀t∈F.ctrs,0<d (F.b t)
 same:∀i∈F.ctrs,∀t∈F.ctrs,
  (T.carrier (F.a i)).upper=(T.carrier (F.a t)).upper
 near:∀t∈F.ctrs,l*d (F.b t)<=|T.gap (F.a t) (F.b t) t| ∧
  |T.gap (F.a t) (F.b t) t|<=L*d (F.b t)
 far:∀t∈F.ctrs,rowFar l L*d (F.b t)<=|T.gap (F.a t) (F.c t) t|
 narrow:∀i∈F.ctrs,∀t∈F.ctrs,F.b i=F.b t ->
  |T.x (F.a i)-T.x (F.a t)|<=rowWd l*d (F.b t)
lemma meanGap{a b c d:ℝ} (hl:0<l) (hd:0<d)
  (ha:l*d<=|a|) (hb:l*d<=|b|) (ha':|a|<=L*d) (hb':|b|<=L*d)
  (hs:a<0↔b<0) (hc:|c-b|<=rowWd l*d):
  l/2*d<=|(a+c)/2|∧|(a+c)/2|<=(L+1)*d:=by
 have h₁:=hc.trans (mulLeR (rowWdSmall hl).1 hd.le)
 have h₂:=hc.trans (mulLeR (rowWdSmall hl).2.1 hd.le)
 have hh:|a+b|=|a|+|b|:=by
  by_cases h:a<0
  ·rw[abs_of_neg h,abs_of_neg (hs.mp h),abs_of_neg (add_neg h (hs.mp h))]
   ring
  ·have h':=le_of_not_gt (mt hs.mpr h)
   have h'':=le_of_not_gt h
   rw[absOfNN h',absOfNN h'',absOfNN (add_nonneg h'' h')]
 have he:|(a+c)-(a+b)|=|c-b|:=by rw[add_sub_add_left_eq_sub]
 have hu:=abs_sub_abs_le_abs_sub (a+c) (a+b)
 have hm:=abs_sub_abs_le_abs_sub (a+b) (a+c)
 rw[absSubC (a+b) (a+c)] at hm
 rw[abs_div,absOfPos (by norm_num:(0:ℝ)<2)]
 constructor <;> linarith
variable{d:E2->ℝ}
def candidate(F:Fam) (T:Frm) (p q:E2):Fin 2->ℝ:=
 (T.carrier p).proxy (T.carrier q) (F.ctrs.image T.x)
lemma candidateBd(F:Fam)(T:Frm)(p q:E2)
  (hu:∀s ∈ F.ctrs,(T.carrier p).Safe (T.x s))
  (hv:∀s ∈ F.ctrs,(T.carrier q).Safe (T.x s))(hw:w ∈ F.ctrs):
  ∃k:Fin 2,candidate F T p q k ∈ F.ctrs.image T.x ∧
   |T.gap p q w| * |candidate F T p q k - T.x w| <=
    4 * |T.atGr p (T.x w) - T.atGr q (T.x w)|:=by
 apply Arc.proxySpec (inImgOf T.x hw)
 intro x hx
 obtain⟨s,hs,rfl⟩:=inImg.mp hx
 exact⟨hu s hs,hv s hs⟩
namespace RowGeom
lemma sub(h:RowGeom F T d l L)(hg:SubFam G F):RowGeom G T d l L:=by
 constructor
 ·exact h.patch.sub hg
 ·rw[hg.b];exact fun t ht=>h.pos t (hg.ctrs ht)
 ·rw[hg.a];exact fun i hi t ht=>h.same i (hg.ctrs hi) t (hg.ctrs ht)
 ·rw[hg.a,hg.b];exact fun t ht=>h.near t (hg.ctrs ht)
 ·rw[hg.a,hg.b,hg.c];exact fun t ht=>h.far t (hg.ctrs ht)
 ·rw[hg.a,hg.b];exact fun i hi t ht=>h.narrow i (hg.ctrs hi) t (hg.ctrs ht)
lemma gap(h:RowGeom F T d l L) (hl:0<l)
  (hs:∀i∈F.ctrs,∀t∈F.ctrs,
   T.gap (F.a i) (F.b i) i<0↔T.gap (F.a t) (F.b t) t<0)
  (hi:i∈F.ctrs) (ht:t∈F.ctrs) (hb:F.b i=F.b t):
  l/2*d (F.b t)*|T.x t-T.x i| <=
   |T.atGr (F.a t) (T.x t)-T.atGr (F.a i) (T.x t)| ∧
  |T.atGr (F.a t) (T.x t)-T.atGr (F.a i) (T.x t)| <=
   grL*(L+1)*d (F.b t)*|T.x t-T.x i|:=by
 have ha:=h.near i hi
 have he:=hs i hi t ht
 rw[hb] at ha he
 have hc:=h.narrow i hi t ht hb
 rw[←gapChange T _ _ (F.b t) t (h.same _ hi _ ht)] at hc
 obtain⟨hl',hu'⟩:=meanGap hl (h.pos _ ht) ha.1 (h.near _ ht).1 ha.2 (h.near _ ht).2 he hc
 have hia:=h.patch.a _ hi
 have htb:=h.patch.b _ ht
 have hbi:=(h.patch.b _ hi).eval
 rw[hb] at hbi
 have he':=(Arc.sec (hia.safe hia.window) (htb.safe hia.window)
  (hia.safe htb.window) (htb.safe htb.window)).squeeze
 rw[hia.eval,hbi,htb.eval,sub_self,sub_zero,absSubC _ (T.y t)] at he'
 unfold Frm.atGr
 rw[(h.patch.a _ ht).eval]
 refine⟨(mulLeR hl' (absNN _)).trans he'.1,he'.2.trans ?_⟩
 rw[mul_assoc grL (L+1)]
 exact mulLeR (mulLeL hu' grLPos.le) (absNN _)
lemma control(h:RowGeom F T d l L) (hl:0<l) (hL:0<=L)
  (hs:∀i∈F.ctrs,∀t∈F.ctrs,
   T.gap (F.a i) (F.b i) i<0↔T.gap (F.a t) (F.b t) t<0):
  RowControl F T.x d T.atGr (candidate F T) (l/2) (grL*(L+1)) (rowTol l):=by
 refine⟨h.pos,?_,fun _ hi _ ht hb=>h.gap hl hs hi ht hb,?_,?_⟩
 ·intro i hi t ht hb hit
  have hh:=h.patch.b i hi
  rw[hb] at hh
  exact hh.uniqueX (h.patch.b t ht) hit
 ·intro i hi t ht hb w hw
  have ha:=h.patch.a t ht
  have ha':=h.patch.a i hi
  have he:=(Arc.secSameSide (h.same _ ht _ hi)
   (ha.safe ha.window) (ha'.safe ha.window) (ha.safe (h.patch.window hw))
   (ha'.safe (h.patch.window hw))).2
  apply he.trans
  have hm:=mulLeL (h.narrow i hi t ht hb) grLPos.le
  rw[←mul_assoc,(rowWdSmall hl).2.2,absSubC] at hm
  rw[absSubC (T.x t) (T.x w)]
  exact mulLeR hm (absNN _)
 ·intro i hi t ht hb _
  have hc:=h.patch.c t ht
  obtain⟨k,hk,hxy⟩:=candidateBd F T (F.a i) (F.c t)
   (fun z hz=>(h.patch.a i hi).safe (h.patch.window hz)) (fun z hz=>hc.safe (h.patch.window hz)) ht
  refine⟨k,hk,?_⟩
  have hsec:=(h.gap hl hs hi ht hb).2
  unfold Frm.atGr at hsec hxy
  rw[(h.patch.a _ ht).eval] at hsec
  rw[hc.eval,absSubC _ (T.y t)] at hxy
  have hga:=h.far t ht
  have hnear:=(h.narrow i hi t ht hb).trans
   (mulLeR (rowWdSmall hl).1 (h.pos _ ht).le)
  have htri:=abs_sub_abs_le_abs_sub (T.gap (F.a t) (F.c t) t) (T.gap (F.a i) (F.c t) t)
  rw[absSubC (T.gap (F.a t) _ _),gapChange T _ _ _ _ (h.same _ hi _ ht)] at htri
  let B:=4*(grL*(L+1))/rowTol l
  have hr:=rowTolPos hl
  have hB:0<B:=by have:=grLPos;unfold B;positivity
  have hbf:B*d (F.b t)<=|T.gap (F.a i) (F.c t) t|:=by
   change(1+B)*d (F.b t)<=_ at hga
   linarith only[hga,hnear,htri]
  apply(mul_le_mul_iff_right₀ (mul_pos hB (h.pos _ ht))).mp
  apply(mulLeR hbf (absNN _)).trans
  apply hxy.trans
  apply(mulLeL hsec (by norm_num:(0:ℝ)<=4)).trans
  unfold B
  field_simp
  exact le_rfl
end RowGeom
lemma selGapScl(sparse:AddSparse) (δ:ℝ) (hδ:0<δ)
  (l L:ℝ) (hl:0<l) (hL:0<=L):
  ∃η:ℝ,0<η∧∀K:ℕ,∃N:ℕ,∀(F:Fam) (T:Frm) (d:E2->ℝ),
   N<=F.pts.card->F.sepd->Dns F δ->RowGeom F T d l L ->
   ∃(G:Fam) (r:ℝ),Sel F G η K∧0<r ∧
    ∀w∈G.ctrs,Bin r (d (F.b w)):=by
 have hc:0<δ/Fintype.card Bool:=by positivity
 obtain⟨η,hη,h⟩:=selRows sparse _ hc (l/2) (grL*(L+1)) (half_pos hl)
  (mulNN grLPos.le (by positivity))
 refine⟨η,hη,fun K=>?_⟩
 obtain⟨N,hN⟩:=h K
 refine⟨N,fun F T d hn hs hd hg=>?_⟩
 obtain⟨H,b,hh,hp,hD,hsign⟩:=colors F
  (fun z=>decide (T.gap (F.a z) (F.b z) z<0)) hd
 have hsame (i:E2) (hi:i∈H.ctrs) (t:E2) (ht:t∈H.ctrs):
   T.gap (H.a i) (H.b i) i<0↔T.gap (H.a t) (H.b t) t<0:=by
  rw[hh.a,hh.b]
  simpa using ((hsign i hi).trans (hsign t ht).symm)
 have hr:6*rowTol l<=l/2:=by
  have hu:rowTol l<=l/12:=min_le_right _ _
  linarith
 obtain⟨G,r,hG,hr',hbin⟩:=hN H T.x d T.atGr (candidate H T) (rowTol l)
  (hp ▸ hn) (hh.sepd hs) hD (rowTolPos hl).le (min_le_left _ _) hr
  ((hg.sub hh).control hl hL hsame)
 rw[hh.b] at hbin
 exact⟨G,r,hG.compose hh,hr',hbin⟩
end
section
variable{F:Fam}{u v:E2->E2}
def Edge(F:Fam)(u v:E2->E2)(a b:E2):=∃w∈F.ctrs,u w=a∧v w=b
structure Reference(F:Fam)(u v:E2->E2)(r:E2->E2->ℝ)
  (a₀ b₀ a b:E2):Prop where
 target:Edge F u v a b
 opposite:Edge F u v a₀ b₀
 first:Edge F u v a b₀
 second:Edge F u v a₀ b
 ho:r a₀ b₀<=r a b
 hf:r a b₀<=r a b
 hs:r a₀ b<=r a b
abbrev Quad:=(E2×E2)×(E2×E2)
def rect(F:Fam)(u v:E2->E2):Fset Quad:=let P:=F.pts
 ((P ×ˢ P) ×ˢ P ×ˢ P).filter fun z =>
  Edge F u v z.1.1 z.2.1∧Edge F u v z.1.2 z.2.1 ∧
  Edge F u v z.1.1 z.2.2∧Edge F u v z.1.2 z.2.2
def nbrs(F:Fam)(u v:E2->E2)(b:E2):=F.pts.filter fun a=>Edge F u v a b
def rectCom(F:Fam)(u v:E2->E2)(p:E2×E2):=F.pts.filter fun b=>Edge F u v p.1 b∧Edge F u v p.2 b
lemma totalDeg(h:Pair F u v):
  F.ctrs.card<=2*∑ b∈F.pts,(nbrs F u v b).card:=by
 rw[←rowSum h.flip,mul_sum]
 apply sumLe
 intro b _
 apply card_le_mul_card_image_of_maps_to (f:=u) _ 2 (fun a _=>h.flip.rowCap b a)
 intro w hw
 obtain⟨hw,hv⟩:=memRow.mp hw
 exact memFilt.mpr ⟨(h w hw).1,w,hw,rfl,hv⟩
lemma rectCard(F:Fam)(u v:E2->E2):
  (rect F u v).card=∑ p∈F.pts ×ˢ F.pts,(rectCom F u v p).card^2:=by
 unfold rect
 rw[card_filter,sum_product]
 apply sumExt rfl
 intro p _
 rw[←card_filter,sq,←card_product]
 congr 1
 ext z
 simp only[rectCom,mem_product,memFilt]
 tauto
lemma rectLo(h:Pair F u v) {δ:ℝ} (hδ:0<δ) (hd:Dns F δ):
  (δ/4)^4/4*(F.pts.card:ℝ)^4<=(rect F u v).card:=by
 let n:=(F.pts.card:ℝ)
 let d:=δ/4
 have hn:0<=n:=Nat.cast_nonneg _
 have h₀:(F.ctrs.card:ℝ)<=2*∑ b∈F.pts,((nbrs F u v b).card:ℝ):=by
  exact_mod_cast totalDeg h
 have h₁:2*(d*n)*n<=∑ b∈F.pts,((nbrs F u v b).card:ℝ):=by
  unfold d n
  unfold Dns at hd
  linarith only[hd,h₀]
 have h₂:=loMom F.pts (fun b=>((nbrs F u v b).card:ℝ)) (d*n) n 1
  (fun _=>Nat.cast_nonneg _) (by unfold d;positivity) le_rfl h₁
 have he:∑ p∈F.pts ×ˢ F.pts,((rectCom F u v p).card:ℝ) =
   ∑ b∈F.pts,((nbrs F u v b).card:ℝ)^2:=by
  exact_mod_cast (by
   unfold rectCom
   simp only[card_filter]
   rw[sum_comm]
   apply sumExt rfl
   intro b _
   rw[←card_filter,sq,←card_product]
   congr 1
   ext p
   simp only[nbrs,mem_product,memFilt]
   tauto)
 have h₃:2*(d^2/2*n)*n^2 <=
   ∑ p∈F.pts ×ˢ F.pts,((rectCom F u v p).card:ℝ):=by
  rw[he]
  exact le_trans (by ring_nf;exact le_rfl) h₂
 have hp:((F.pts ×ˢ F.pts).card:ℝ)<=n^2:=by
  unfold n
  rw[card_product,sq,Nat.cast_mul]
 have h₄:=loMom (F.pts ×ˢ F.pts) (fun p=>((rectCom F u v p).card:ℝ))
  (d^2/2*n) (n^2) 1 (fun _=>Nat.cast_nonneg _) (by positivity) hp h₃
 rw[rectCard]
 push_cast
 apply le_trans _ h₄
 unfold d n
 ring_nf
 exact le_rfl
def orientations(p q:E2×E2):Fset Quad:={((p.1,q.1),(p.2,q.2)),((p.1,q.1),(q.2,p.2)),
  ((q.1,p.1),(p.2,q.2)),((q.1,p.1),(q.2,p.2))}
lemma orientationsCard(p q:E2×E2):(orientations p q).card<=4:=by
 unfold orientations
 iterate 3
  apply(card_insert_le _ _).trans
  apply Nat.add_le_add_right
 exact le_of_eq (card_singleton _)
def rectSupported(F:Fam) (u v:E2->E2) (r:E2->E2->ℝ) (p:E2 × E2):=
 F.ctrs.filter fun w=>Reference F u v r p.1 p.2 (u w) (v w)
lemma fourMax(a b c d:ℝ):(b<=a∧c<=a∧d<=a)∨(a<=b∧c<=b∧d<=b) ∨
  (a<=c∧b<=c∧d<=c)∨(a<=d∧b<=d∧c<=d):=by grind
lemma rectUp(F:Fam) (u v:E2->E2) (r:E2->E2->ℝ):
  (rect F u v).card<=4*∑ p∈F.pts ×ˢ F.pts,(rectSupported F u v r p).card:=by
 let O:=fun p w=>orientations p (u w,v w)
 apply(cardLe (by
  rintro⟨⟨a,a'⟩,b,b'⟩ hz
  let⟨hp,h₁,h₂,h₃,h₄⟩:=memFilt.mp hz
  let⟨h₅,h₆⟩:=mem_product.mp hp
  let⟨ha,ha'⟩:=mem_product.mp h₅
  let⟨hb,hb'⟩:=mem_product.mp h₆
  have aux (p q:E2 × E2) (hp:p∈F.pts ×ˢ F.pts)
    (h:Reference F u v r p.1 p.2 q.1 q.2)
    (ho:((a,a'),(b,b'))∈orientations p q):
    ((a,a'),(b,b'))∈(F.pts ×ˢ F.pts).biUnion fun p=>((rectSupported F u v r) p).biUnion (O p):=by
   let⟨w,hw,hu,hv⟩:=h.target
   refine mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr ⟨w,memFilt.mpr ⟨hw,?_⟩,?_⟩⟩
   ·rw[hu,hv];exact h
   ·unfold O
    rw[hu,hv]
    exact ho
  rcases fourMax (r a b) (r a' b) (r a b') (r a' b') with h | h | h | h
  ·exact aux (a',b') (a,b) (mem_product.mpr ⟨ha',hb'⟩)
    ⟨h₁,h₄,h₃,h₂,h.2.2,h.2.1,h.1⟩ (by simp[orientations])
  ·exact aux (a,b') (a',b) (mem_product.mpr ⟨ha,hb'⟩)
    ⟨h₂,h₃,h₄,h₁,h.2.1,h.2.2,h.1⟩ (by simp[orientations])
  ·exact aux (a',b) (a,b') (mem_product.mpr ⟨ha',hb⟩)
    ⟨h₃,h₂,h₁,h₄,h.2.1,h.1,h.2.2⟩ (by simp[orientations])
  ·exact aux (a,b) (a',b') (mem_product.mpr ⟨ha,hb⟩)
    ⟨h₄,h₁,h₂,h₃,h.1,h.2.1,h.2.2⟩ (by simp[orientations]))).trans
 apply card_biUnion_le.trans
 rw[mul_sum]
 apply sumLe
 intro p _
 apply card_biUnion_le.trans
 rw[mul_comm,←smEqMul,←sum_const]
 exact sumLe fun w _=>orientationsCard _ _
lemma selRect(h:Pair F u v) (r:E2->E2->ℝ)
  {δ:ℝ} (hδ:0<δ) (hp:0<F.pts.card) (hd:Dns F δ):
  ∃(a₀ b₀:E2) (T:Fset E2),T⊆F.ctrs ∧
   (δ/4)^4/32*(F.pts.card:ℝ)^2<=T.card ∧
   ∀w∈T,Reference F u v r a₀ b₀ (u w) (v w):=by
 let n:=(F.pts.card:ℝ)
 let d:=(δ/4)^4/32
 let S:=F.pts ×ˢ F.pts
 let T:=rectSupported F u v r
 have hn:0<n:=by unfold n;exact_mod_cast hp
 have hu:((rect F u v).card:ℝ)<=4*∑ p∈S,((T p).card:ℝ):=by
  unfold S T
  exact_mod_cast rectUp F u v r
 have hex:∃p∈S,d*n^2<=(T p).card:=by
  by_contra! hsmall
  have hs:∑ p∈S,((T p).card:ℝ)<=n^2*(d*n^2):=by
   apply le_trans (b:=∑ _∈S,d*n^2) (sumLe fun p hp=>(hsmall p hp).le)
   rw[sum_const,nsmul_eq_mul]
   have hcard:(S.card:ℝ)=n^2:=by simp[S,n,sq]
   rw[hcard]
  have he:=(rectLo h hδ hd).trans
   (hu.trans (mulLeL hs (by norm_num)))
  have hpos:0<δ^4*n^4:=by positivity
  unfold d n at he
  unfold n at hpos
  linarith
 obtain⟨p,_,hs⟩:=hex
 exact⟨p.1,p.2,T p,filter_subset _ _,hs,fun _ hw=>(memFilt.mp hw).2⟩
end
end Angular
end RC
section
section
namespace RC
namespace Angular
namespace Frm
def tilt(T:Frm) (p:ℝ) (a w:E2):ℝ:=
 (T.carrier a).gap (Arc.ref p) (T.x w)
def level(T:Frm)(p:ℝ)(w:E2):ℝ:=T.y w-sag (T.x w-p)
def shiftSize(T:Frm)(p:ℝ)(a:E2):ℝ:=|p-T.x a|
lemma gapTilt(T:Frm)(p:ℝ)(a b w:E2):
  T.gap a b w=T.tilt p a w-T.tilt p b w:=by
 unfold tilt gap Arc.gap
 ring
lemma upTilt(T:Frm)(p:ℝ)(a w:E2)(ha:(T.carrier a).upper=true):
  T.tilt p a w=p-T.x a:=by
 simp only[tilt,Arc.gap,Arc.ref,Arc.ax,ha,if_true,carA]
 ring
lemma loTilt(T:Frm)(p:ℝ)(a w:E2)(ha:(T.carrier a).upper=false):
  T.tilt p a w=T.x a+p-2*T.x w:=by
 simp only[tilt,Arc.gap,Arc.ref,Arc.ax,ha,Bool.false_eq_true,if_false,if_true,carA]
 ring
end Frm
variable{F G:Fam}{T:Frm}{p R S M M':ℝ}{a b w z:E2}
lemma refSafe(hp:|p|<=99/100)(hw:Win T w):(Arc.ref p).Safe (T.x w):=(abs_sub (T.x w) p).trans (by linarith[hp,hw.1])
section
variable(hp:|p|<=99/100)(hw:Hit T a w)(hz:Hit T a z)
include hp hw hz
lemma lvlSec:
  Scaled (T.level p z-T.level p w)
   ((T.tilt p a w+T.tilt p a z)/2*(T.x z-T.x w)):=by
 have he:=Arc.sec (hw.safe hw.window) (refSafe hp hw.window)
  (hz.safe hz.window) (refSafe hp hz.window)
 rw[hw.eval,hz.eval,Arc.evalRef,Arc.evalRef] at he
 exact he
lemma lvlUp
  (h₁:|T.tilt p a w|<=M*R) (h₂:|T.tilt p a z|<=M*R):
  |T.level p z-T.level p w|<=grL*(M*R)*|T.x z-T.x w|:=by
 apply(lvlSec hp hw hz).squeeze.2.trans
 exact mulLeR (mulLeL (by
  rw[abs_div,absOfPos (by norm_num:(0:ℝ)<2)]
  linarith[h₁,h₂,abs_add_le (T.tilt p a w) (T.tilt p a z)]) grLPos.le) (absNN _)
lemma lvlLo
  (hs:T.tilt p a w<0 ↔ T.tilt p a z<0):
  |T.tilt p a w| * |T.x z - T.x w|<=2 * |T.level p z - T.level p w|:=by
 have he:=(lvlSec hp hw hz).squeeze.1
 have hm:|(T.tilt p a w + T.tilt p a z)/2| =
   (|T.tilt p a w| + |T.tilt p a z|)/2:=by
  apply Arc.gapSameBranch
  unfold Arc.side
  unfold Frm.tilt at hs
  simp[hs]
 rw[hm] at he
 linarith[he,mulNN (absNN (T.tilt p a z)) (absNN (T.x z - T.x w))]
end
structure Ang(F:Fam) (T:Frm) (p R M:ℝ):Prop where
 patch:Pch F T
 param:|p|<=99/100
 pos:0<R
 one:1<=M
 first:∀w∈F.ctrs,|T.tilt p (F.a w) w|<=M*R
 second:∀w∈F.ctrs,|T.tilt p (F.b w) w|<=M*R
 ab:∀w∈F.ctrs,R<=M*|T.gap (F.a w) (F.b w) w|
 ac:∀w∈F.ctrs,R<=M*|T.gap (F.a w) (F.c w) w|
 bc:∀w∈F.ctrs,R<=M*|T.gap (F.b w) (F.c w) w|
 roles:∃a b c,Sgns F T a b c∧(a=true∨b=true)
lemma Ang.sub(h:Ang F T p R M)(hg:SubFam G F):Ang G T p R M:=by
 refine⟨h.patch.sub hg,h.param,h.pos,h.one,?_,?_,?_,?_,?_,?_⟩
 ·rw[hg.a];exact fun w hw=>h.first w (hg.ctrs hw)
 ·rw[hg.b];exact fun w hw=>h.second w (hg.ctrs hw)
 ·rw[hg.a,hg.b];exact fun w hw=>h.ab w (hg.ctrs hw)
 ·rw[hg.a,hg.c];exact fun w hw=>h.ac w (hg.ctrs hw)
 ·rw[hg.b,hg.c];exact fun w hw=>h.bc w (hg.ctrs hw)
 ·obtain⟨a,b,c,hs,ho⟩:=h.roles
  exact⟨a,b,c,hs.sub hg,ho⟩
lemma Ang.enlarge(h:Ang F T p R M)(hm:M<=M'):Ang F T p R M':=by
 refine⟨h.patch,h.param,h.pos,h.one.trans hm,?_,?_,?_,?_,?_,h.roles⟩
 ·exact fun w hw=>(h.first w hw).trans (mulLeR hm h.pos.le)
 ·exact fun w hw=>(h.second w hw).trans (mulLeR hm h.pos.le)
 ·exact fun w hw=>(h.ab w hw).trans (mulLeR hm (absNN _))
 ·exact fun w hw=>(h.ac w hw).trans (mulLeR hm (absNN _))
 ·exact fun w hw=>(h.bc w hw).trans (mulLeR hm (absNN _))
def Flat(T:Frm)(p R S M:ℝ)(a w:E2):Prop:=(T.carrier a).upper=false->R*S<=M*(max R |T.tilt p a w|)^2
structure Normal(F:Fam)(T:Frm)(p R S M:ℝ):Prop extends Ang F T p R M where
 scale:0<S
 small:S<=1
 flat:∀w∈F.ctrs,Flat T p R S M (F.a w) w ∧
  Flat T p R S M (F.b w) w∧Flat T p R S M (F.c w) w
 diam:∀w∈F.ctrs,∀z∈F.ctrs,
  |T.x z-T.x w|<=M*S∧|T.level p z-T.level p w|<=M*R*S
lemma Normal.sub(h:Normal F T p R S M)(hg:SubFam G F):Normal G T p R S M:=by
 refine⟨h.toAng.sub hg,h.scale,h.small,?_,?_⟩
 ·rw[hg.a,hg.b,hg.c];exact fun w hw=>h.flat w (hg.ctrs hw)
 ·exact fun w hw z hz=>h.diam _ (hg.ctrs hw) _ (hg.ctrs hz)
lemma Normal.enlarge(h:Normal F T p R S M)(hm:M<=M'):Normal F T p R S M':=by
 have aux {a w:E2}(ha:Flat T p R S M a w):Flat T p R S M' a w:=
  fun hu=>(ha hu).trans (mulLeR hm (sqNN _))
 refine⟨h.toAng.enlarge hm,h.scale,h.small,?_,?_⟩
 ·intro w hw
  let⟨ha,hb,hc⟩:=h.flat w hw
  exact⟨aux ha,aux hb,aux hc⟩
 ·intro w hw z hz
  let⟨hx,hy⟩:=h.diam w hw z hz
  exact⟨hx.trans (mulLeR hm h.scale.le),hy.trans
   (mulLeR (mulLeR hm h.pos.le) h.scale.le)⟩
lemma Dns.nonempty{δ:ℝ}(hd:Dns F δ)(hδ:0<δ)
  (hp:0<F.pts.card):F.ctrs.Nonempty:=by
 apply card_pos.mp
 apply(Nat.cast_pos (α:=ℝ)).mp
 exact lt_of_lt_of_le (by positivity) hd
lemma Hit.gapLeTwo(ha:Hit T a w)(hb:Hit T b w):|T.gap a b w|<=2:=by
 have hx:=Arc.safeAx (ha.safe ha.window)
 have hy:=Arc.safeAx (hb.safe hb.window)
 unfold Ins at hx hy
 exact(abs_sub _ _).trans (by linarith)
lemma Ang.radBd(h:Ang F T p R M) (hne:F.ctrs.Nonempty):R<=M*2:=by
 obtain⟨w,hw⟩:=hne
 exact(h.ab w hw).trans (mulLeL
  ((h.patch.a w hw).gapLeTwo (h.patch.b w hw)) (zero_le_one.trans h.one))
lemma normAtRad(h:Ang F T p R M) (hne:F.ctrs.Nonempty)
  (hd:∀w∈F.ctrs,∀z∈F.ctrs,
   |T.x z-T.x w|<=M*R∧|T.level p z-T.level p w|<=M*R*R):
  Normal F T p R (min R 1) (2*M^2):=by
 have hm:=h.one
 have hm':M<=2*M^2:=by nlinarith
 have hr:=h.pos
 have hf {a w:E2}:Flat T p R (min R 1) (2*M^2) a w:=by
   intro _
   calc
    _<=R*R:=mulLeL (min_le_left _ _) hr.le
    _<=(max R |T.tilt p a w|)^2:=by rw[←sq];gcongr;exact leMaxL _ _
    _<=_:=le_mul_of_one_le_left (sqNN _) (hm.trans hm')
 refine⟨h.enlarge hm',lt_min hr one_pos,min_le_right _ _,fun _ _=>⟨hf,hf,hf⟩,?_⟩
 intro w hw z hz
 obtain⟨hx,hy⟩:=hd w hw z hz
 have hu:M*R<=2*M^2*min R 1:=by
  rcases le_total R 1 with hl | hl
  ·rw[min_eq_left hl];exact mulLeR hm' hr.le
  rw[min_eq_right hl]
  linarith only[mulLeL (h.radBd hne) (zero_le_one.trans hm)]
 exact⟨hx.trans hu,hy.trans (by linarith only[mulLeR hu hr.le])⟩
def Localized(F:Fam)(η:ℝ)(K:ℕ)(M:ℝ):Prop:=∃(G:Fam)(T:Frm)(p R S:ℝ),Mks G F∧G.sepd ∧
  K<G.pts.card∧Dns G η∧Normal G T p R S M
lemma Localized.sub{η:ℝ}{K:ℕ}(h:Localized G η K M)(hs:Mks G F):
  Localized F η K M:=by
 obtain⟨H,U,q,r,s,hm,he⟩:=h
 exact⟨H,U,q,r,s,hm.trans hs,he⟩
lemma Localized.weaken{η δ:ℝ}{K:ℕ}(h:Localized F η K M)
  (hd:δ<=η)(hm:M<=M'):Localized F δ K M':=by
 obtain⟨H,U,q,r,s,hsub,hsep,hk,hD,hn⟩:=h
 exact⟨H,U,q,r,s,hsub,hsep,hk,
  (mulLeR hd (sqNN _)).trans hD,hn.enlarge hm⟩
end Angular
end RC
end
end
namespace RC
namespace Angular
section
section
variable{F G:Fam}{T:Frm}{p R S M:ℝ}{a b w z:E2}
def ChClose(T:Frm)(p R r:ℝ)(w z:E2):Prop:=|T.x z-T.x w|<=r∧|T.level p z-T.level p w|<=R*r
lemma ChClose.symm{r:ℝ}(h:ChClose T p R r w z):
  ChClose T p R r z w:=by
 unfold ChClose
 rw[absSubC,absSubC (T.level p w)]
 exact h
lemma ChClose.mono{r s:ℝ}(h:ChClose T p R r w z)
  (hr:0<R)(hrs:r<=s):ChClose T p R s w z:=⟨h.1.trans hrs,h.2.trans (mulLeL hrs hr.le)⟩
lemma ChClose.add{r s:ℝ}{t:E2}(h:ChClose T p R r w z)
  (h':ChClose T p R s z t):ChClose T p R (r+s) w t:=by
 refine⟨(abs_sub_le _ (T.x z) _).trans ?_,(abs_sub_le _ (T.level p z) _).trans ?_⟩
 ·linarith[h.1,h'.1]
 ·linarith[h.2,h'.2]
lemma xWin(hw:Win T w)(hz:Win T z):|T.x z-T.x w|<=1:=(abs_sub _ _).trans (by linarith[hw.1,hz.1])
def regionSize(M:ℝ):=2*(grL*M+1)
lemma selRegion(sparse:AddSparse) (δ:ℝ) (hδ:0<δ)
  (M:ℝ) (hm:1<=M):
  ∃η:ℝ,0<η∧∀K:ℕ,∃N:ℕ,∀(F:Fam) (T:Frm) (p R:ℝ),
   N<=F.pts.card->F.sepd->Dns F δ->Ang F T p R M ->
   ∃G:Fam,Sel F G η K ∧
    ∀w∈G.ctrs,∀z∈G.ctrs,ChClose T p R (regionSize M) w z:=by
 have hL:=mul_pos grLPos (zero_lt_one.trans_le hm)
 obtain⟨η,hη,h⟩:=selBdd sparse δ hδ _ hL.le
 refine⟨η,hη,fun K=>?_⟩
 obtain⟨N,hN⟩:=h K
 refine⟨N,fun F T p R hn hs hd ha=>?_⟩
 let y:=fun w=>T.level p w/R
 have hr:=ha.pos
 have hy (w:E2) (hw:w∈F.ctrs) (z:E2) (hz:z∈F.ctrs)
   (he:F.a w=F.a z∨F.b w=F.b z):|y w-y z|<=grL*M:=by
  have hu:|T.level p w-T.level p z|<=grL*(M*R)*|T.x w-T.x z|:=by
   rcases he with he | he
   ·have hh:=ha.patch.a w hw
    have h₁:=ha.first w hw
    rw[he] at hh h₁
    exact lvlUp ha.param (ha.patch.a z hz) hh (ha.first z hz) h₁
   ·have hh:=ha.patch.b w hw
    have h₁:=ha.second w hw
    rw[he] at hh h₁
    exact lvlUp ha.param (ha.patch.b z hz) hh (ha.second z hz) h₁
  unfold y
  rw[←sub_div,abs_div,absOfPos hr,div_le_iff₀ hr,mul_assoc]
  exact hu.trans (mul_le_of_le_one_right (mulNN grLPos.le
   (mulNN (zero_le_one.trans hm) hr.le)) (xWin (ha.patch.window hz) (ha.patch.window hw)))
 obtain⟨G,o,hG,ho⟩:=hN F y hn hs hd hy
 refine⟨G,hG,fun w hw z hz=>?_⟩
 refine⟨(xWin (ha.patch.window (hG.ctrs hw)) (ha.patch.window (hG.ctrs hz))).trans
  ((by
   unfold regionSize
   linarith only[mulNN grLPos.le (zero_le_one.trans hm)])),?_⟩
 have ht:=abs_sub_le (y z) o (y w)
 rw[absSubC o] at ht
 have hl:|y z-y w|<=regionSize M:=by
  unfold regionSize;linarith only[ht,ho _ hw,ho _ hz]
 unfold y at hl
 rw[←sub_div,abs_div,absOfPos hr,div_le_iff₀ hr,mul_comm] at hl
 exact hl
lemma localizeUp(sparse:AddSparse)(δ:ℝ)(hδ:0<δ)
  (M:ℝ)(hm:1<=M):
  ∃η:ℝ,0<η∧∀K:ℕ,∃N:ℕ,∀(F:Fam)(T:Frm)(p R:ℝ),
   N<=F.pts.card->F.sepd->Dns F δ->Ang F T p R M ->
   Sgns F T true true true->Localized F η K (max M (regionSize M)):=by
 let⟨η,hη,h⟩:=selRegion sparse δ hδ M hm
 refine⟨η,hη,fun K=>?_⟩
 let⟨N,hN⟩:=h K
 refine⟨N,fun F T p R hn hs hd ha hsign=>?_⟩
 let⟨G,hG,hregion⟩:=hN F T p R hn hs hd ha
 have hsign':=hsign.sub hG.toSubFam
 refine⟨G,T,p,R,1,Mks.of_sub hG.toSubFam,hG.toSubFam.sepd hs,hG.size,
  hG.dns,(ha.sub hG.toSubFam).enlarge (leMaxL _ _),one_pos,le_rfl,?_,?_⟩
 ·intro w hw
  simp[Flat,hsign'.first w hw,hsign'.second w hw,hsign'.third w hw]
 ·intro w hw z hz
  rw[mul_one,mul_one,mul_comm _ R]
  exact ((hregion w hw z hz).mono ha.pos (leMaxR M _))
structure Crossed(F:Fam)(T:Frm)(p R M:ℝ):Prop extends Ang F T p R M where
 sgns:Sgns F T true true false
 across:∀w∈F.ctrs,∀z∈F.ctrs,R<=|T.x (F.a w)-T.x (F.b z)|
lemma Crossed.sub(h:Crossed F T p R M)(hg:SubFam G F):
  Crossed G T p R M:=by
 refine⟨h.toAng.sub hg,h.sgns.sub hg,?_⟩
 rw[hg.a,hg.b]
 exact fun _ hw _ hz=>h.across _ (hg.ctrs hw) _ (hg.ctrs hz)
namespace Frm
def adjusted(T:Frm)(p:ℝ)(a w:E2):ℝ:=T.atGr a (T.x w)-sag (T.x w-p)
end Frm
lemma adjustedHit(h:Hit T a w)(p:ℝ):
  T.adjusted p a w=T.level p w:=by
 unfold Frm.adjusted Frm.atGr Frm.level
 rw[h.eval]
structure Slow(T:Frm)(p R M:ℝ)(a:E2):Prop where
 horiz:|T.x a|<=99/100
 upper:(T.carrier a).upper=true
 slp:|p-T.x a|<=M*R
lemma Crossed.slowA(h:Crossed F T p R M)(hw:w∈F.ctrs):
  Slow T p R M (F.a w):=by
 have hh:=h.first _ hw
 rw[T.upTilt _ _ _ (h.sgns.first _ hw)] at hh
 exact⟨(h.patch.a _ hw).horiz,h.sgns.first _ hw,hh⟩
lemma Crossed.slowB(h:Crossed F T p R M)(hw:w∈F.ctrs):
  Slow T p R M (F.b w):=by
 have hh:=h.second _ hw
 rw[T.upTilt _ _ _ (h.sgns.second _ hw)] at hh
 exact⟨(h.patch.b _ hw).horiz,h.sgns.second _ hw,hh⟩
lemma Slow.safe(h:Slow T p R M a)(hw:Win T w):(T.carrier a).Safe (T.x w):=safeOfWin h.horiz (hw.1.trans (by norm_num))
lemma Slow.lip(h:Slow T p R M a) (hp:|p|<=99/100) (hw:Win T w)
  (hz:Win T z):
  |T.adjusted p a z-T.adjusted p a w|<=grL*M*R*|T.x z-T.x w|:=by
 have he:=(Arc.secSameSide (show(T.carrier a).upper=(Arc.ref p).upper from h.upper)
  (h.safe hw) (refSafe hp hw) (h.safe hz) (refSafe hp hz)).2
 rw[Arc.evalRef,Arc.evalRef,Frm.carA,absSubC (T.x a)] at he
 apply he.trans
 rw[mul_assoc grL M R]
 exact mulLeR (mulLeL h.slp grLPos.le) (absNN _)
lemma Slow.approx(h:Slow T p R M a)(hp:|p|<=99/100)
  (hr:0<R)(hm:1<=M)(hw:Win T w)(hz:Hit T a z){r:ℝ}
  (hd:ChClose T p R r w z):
  |T.adjusted p a w-T.level p w|<=(grL*M+1)*R*r:=by
 have he:=h.lip hp hz.window hw
 rw[adjustedHit hz,absSubC (T.x w)] at he
 exact(abs_sub_le _ (T.level p z) _).trans (by linarith[(he.trans (mulLeL hd.1
  (mulNN (mulNN grLPos.le (zero_le_one.trans hm)) hr.le))),hd.2])
section
variable(ha:Slow T p R M a)(hb:Slow T p R M b)(hab:R<=|T.x a-T.x b|)
include ha hb hab
lemma Slow.split (hw:Win T w) (hz:Win T z):
  R*|T.x z-T.x w| <=
   |T.adjusted p a z-T.adjusted p b z|+|T.adjusted p a w-T.adjusted p b w|:=by
 unfold Frm.adjusted Frm.atGr
 rw[subSubR,subSubR]
 exact(mulLeR hab (absNN _)).trans (((Arc.secSameSide (ha.upper.trans hb.upper.symm)
  (ha.safe hw) (hb.safe hw) (ha.safe hz) (hb.safe hz)).1).trans (abs_sub _ _))
lemma Slow.proximity (hp:|p|<=99/100) (hr:0<R) (hm:1<=M)
  (hw:Win T w) (hz:Win T z) {r s:ℝ}
  (h₁:|T.adjusted p a w-T.level p w|<=R*r)
  (h₂:|T.adjusted p b w-T.level p w|<=R*r)
  (h₃:|T.adjusted p a z-T.level p z|<=R*s)
  (h₄:|T.adjusted p b z-T.level p z|<=R*s):
  ChClose T p R ((2*grL*M+2)*(r+s)) w z:=by
 have hu:=abs_sub_le (T.adjusted p a w) (T.level p w) (T.adjusted p b w)
 have hv:=abs_sub_le (T.adjusted p a z) (T.level p z) (T.adjusted p b z)
 rw[absSubC (T.level p w) (T.adjusted p b w)] at hu
 rw[absSubC (T.level p z) (T.adjusted p b z)] at hv
 have hx:|T.x z-T.x w|<=2*(r+s):=by
  apply(mul_le_mul_iff_right₀ hr).mp
  linarith[ha.split hb hab hw hz,hu,hv,h₁,h₂,h₃,h₄]
 have hpos:0<=r+s:=by linarith[hx,absNN (T.x z-T.x w)]
 have hL:=mulNN grLPos.le (zero_le_one.trans hm)
 refine⟨hx.trans ?_,?_⟩
 ·linarith[mulNN hL hpos]
 have ht:=abs_sub_le (T.level p z) (T.adjusted p a z) (T.level p w)
 rw[absSubC (T.level p z) (T.adjusted p a z)] at ht
 linarith[(abs_sub_le (T.adjusted p a z) (T.adjusted p a w) (T.level p w)),ht,h₁,h₃,((ha.lip hp hw hz).trans (mulLeL hx (mulNN hL hr.le))),mulNN hr.le hpos]
end
end
section
variable{F G:Fam}{T:Frm}{p R M:ℝ}{a b w z i:E2}
def wd(F:Fam)(T:Frm)(p R:ℝ)(w:E2):ℝ:=max R |T.tilt p (F.c w) w|
def height(F:Fam)(T:Frm)(p R:ℝ)(w:E2):ℝ:=wd F T p R w^2/R
lemma wdPos(hr:0<R):0<wd F T p R w:=hr.trans_le (leMaxL _ _)
lemma wdHt(F:Fam) (T:Frm) (p:ℝ) (hr:0<R) (w:E2):
  wd F T p R w<=height F T p R w:=by
 unfold height
 rw[le_div_iff₀ hr,sq]
 exact mulLeL (leMaxL _ _) (wdPos hr).le
lemma htLo(F:Fam)(T:Frm)(p:ℝ)(hr:0<R)(w:E2):R<=height F T p R w:=(leMaxL _ _).trans (wdHt F T p hr w)
lemma loRowClose(h:Crossed F T p R M)
  (hi:i∈F.ctrs) (hw:w∈F.ctrs) (hc:F.c i=F.c w)
  (hmax:wd F T p R i<=wd F T p R w):
  ChClose T p R (grL*height F T p R w) w i:=by
 let d:=wd F T p R w
 have hr:=h.pos
 have h₁:|T.tilt p (F.c w) w|<=d:=leMaxR _ _
 have h₂:|T.tilt p (F.c w) i|<=d:=by
  rw[←hc]
  exact(leMaxR _ _).trans hmax
 have hx:|T.x i-T.x w|<=d:=by
  rw[T.loTilt _ _ _ (h.sgns.third w hw),abs_le] at h₁ h₂
  rw[abs_le]
  constructor <;> linarith only[h₁,h₂]
 have hu:=wdHt F T p hr w
 have hp:=wdPos (F:=F) (T:=T) (p:=p) (w:=w) hr
 refine⟨hx.trans (hu.trans (le_mul_of_one_le_left (hp.le.trans hu) grLOne)),?_⟩
 have hh:=h.patch.c i hi
 rw[hc] at hh
 apply ((lvlSec h.param (h.patch.c w hw) hh).squeeze.2).trans
 calc
  _<=grL*d*d:=mul_le_mul
   (mulLeL (by
    rw[abs_div,absOfPos (by norm_num:(0:ℝ)<2)]
    linarith only[h₁,h₂,abs_add_le (T.tilt p (F.c w) w) (T.tilt p (F.c w) i)]) grLPos.le) hx (absNN _) (mulNN grLPos.le hp.le)
  _=_:=by unfold height d;field_simp
def tall(F:Fam)(T:Frm)(p R:ℝ)(i j t:E2):Prop:=wd F T p R i<=wd F T p R t∧wd F T p R j<=wd F T p R t
def focusSupported(F:Fam)(T:Frm)(p R:ℝ):=targets F F.c F.a F.b (tall F T p R)
def loss(M:ℝ):ℝ:=(grL*M+1)*grL
lemma lossPos(hm:1<=M):0<loss M:=by
 have h:=grLPos
 have hM:=zero_lt_one.trans_le hm
 unfold loss
 positivity
lemma referenceHits(h:Crossed F T p R M) {q:E2 × E2}
  (hw:w∈focusSupported F T p R q):
  w∈F.ctrs∧Slow T p R M q.1∧Slow T p R M q.2∧R<=|T.x q.1-T.x q.2| ∧
  |T.adjusted p q.1 w-T.level p w|<=R*(loss M*height F T p R w) ∧
  |T.adjusted p q.2 w-T.level p w|<=R*(loss M*height F T p R w):=by
 let⟨hw,i,j,hr,ha,hb,hi,hj⟩:=memFilt.mp hw
 rw[←ha,←hb]
 have h₁:=h.slowA hr.hi
 have h₂:=h.slowB hr.hj
 refine⟨hw,h₁,h₂,h.across _ hr.hi _ hr.hj,?_,?_⟩
 ·apply(h₁.approx h.param h.pos h.one (h.patch.window hw) (h.patch.a _ hr.hi) (loRowClose h hr.hi hw hr.bi hi)).trans
  unfold loss;ring_nf;exact le_rfl
 ·apply(h₂.approx h.param h.pos h.one (h.patch.window hw) (h.patch.b _ hr.hj) (loRowClose h hr.hj hw hr.bj hj)).trans
  unfold loss;ring_nf;exact le_rfl
def focusLoss(M:ℝ):=(2*grL*M+2)*(2*loss M)
lemma focusLossPos(hm:1<=M):0<focusLoss M:=by
 have h:=grLPos
 have hl:=lossPos hm
 have hM:=zero_lt_one.trans_le hm
 unfold focusLoss
 positivity
lemma selOrg(h:Crossed F T p R M) {δ:ℝ} (hδ:0<δ)
  (hn:4<=δ*F.pts.card) (hd:Dns F δ):
  ∃(G:Fam) (o:E2),SubFam G F∧G.pts=F.pts ∧
   Dns G ((δ/4)^3/48)∧o∈G.ctrs ∧
   ∀w∈G.ctrs,ChClose T p R (focusLoss M*height G T p R w) o w:=by
 let⟨q,_,hq⟩:=rowSel (pairAC F).flip (pairBC F).flip
  (orderLargest F F.c (wd F T p R)) hδ hn le_rfl hd
 let S:=focusSupported F T p R q
 have hs:S⊆F.ctrs:=filter_subset _ _
 have hpos:0<(F.pts.card:ℝ):=
  pos_of_mul_pos_right (by linarith only[hn]:0<δ*F.pts.card) hδ.le
 let⟨o,ho,hm⟩:=S.exists_min_image (height F T p R) (card_pos.mp ((Nat.cast_pos (α:=ℝ)).mp
  (lt_of_lt_of_le (by positivity) hq)))
 refine⟨F.pick S hs,o,F.pickSub S hs,rfl,hq,ho,?_⟩
 intro w hw
 let⟨ho',h₁,h₂,hab,h₃,h₄⟩:=referenceHits h ho
 let⟨hw',_,_,_,h₅,h₆⟩:=referenceHits h (q:=q) hw
 apply (h₁.proximity h₂ hab h.param h.pos h.one (h.patch.window ho')
  (h.patch.window hw') h₃ h₄ h₅ h₆).mono h.pos
 change _<=focusLoss M*height F T p R w
 unfold focusLoss
 rw[mul_assoc (2*grL*M+2)]
 have hpos':=grLPos
 have hM:=zero_lt_one.trans_le h.one
 apply mulLeL _ (by positivity)
 linarith only[mulLeL (hm w hw) (lossPos h.one).le]
end
section
variable{F G:Fam}{T:Frm}{p R M r s:ℝ}{a b w z o t i:E2}
def radius(T:Frm)(p R:ℝ)(o w:E2):ℝ:=max R (max |T.x w-T.x o| (|T.level p w-T.level p o|/R))
lemma radLe(hr:0<R):radius T p R o w<=s↔R<=s∧ChClose T p R s o w:=by
 unfold radius ChClose
 rw[max_le_iff,max_le_iff,div_le_iff₀ hr,mul_comm s R]
def nearest(F:Fam)(u:E2->E2)(ρ:E2->ℝ)(a:E2):ℝ:=if h:(row F u a).Nonempty then
  ρ (((row F u a).exists_min_image ρ h).choose)
 else 0
lemma nearSpec(u:E2->E2)(ρ:E2->ℝ)(hw:w∈F.ctrs):
  nearest F u ρ (u w)<=ρ w ∧
  ∃z∈F.ctrs,u z=u w∧nearest F u ρ (u w)=ρ z:=by
 have hh:w∈row F u (u w):=memRow.mpr ⟨hw,rfl⟩
 have hn:(row F u (u w)).Nonempty:=⟨_,hh⟩
 rw[nearest,dif_pos hn]
 obtain⟨hz,hm⟩:=((row F u (u w)).exists_min_image ρ hn).choose_spec
 exact⟨hm _ hh,_,(memRow.mp hz).1,(memRow.mp hz).2,rfl⟩
def radialLoss(M:ℝ):=
 let A:=grL*M+1
 max 1 (max ((2*grL*M+2)*A) (max (4*A) (focusLoss M*(4*A)^2)))
lemma radialLossOne(M:ℝ):1<=radialLoss M:=leMaxL _ _
lemma upRad(h:Crossed F T p R M)(ho:o∈F.ctrs)(hw:w∈F.ctrs)
  (hi:Hit T (F.a w) i)(hz:Hit T (F.b w) z)(hi':radius T p R o i<=r)
  (hz':radius T p R o z<=r):radius T p R o w<=radialLoss M*r:=by
 have hr:=h.pos
 have hm:=h.one
 have hl:=h.slowA hw
 have hu:=h.slowB hw
 have ha:=hl.approx h.param hr hm (h.patch.window ho) hi ((radLe hr).mp hi').2
 have hb:=hu.approx h.param hr hm (h.patch.window ho) hz ((radLe hr).mp hz').2
 let A:=grL*M+1
 have he:(grL*M+1)*R*r=R*(A*r):=by unfold A;ring
 rw[he] at ha hb
 have ht:=hl.proximity hu (h.across w hw w hw) h.param hr hm (h.patch.window ho)
  (h.patch.window hw) ha hb (by
   rw[adjustedHit (h.patch.a w hw),sub_self,abs_zero,mul_zero]) (by
   rw[adjustedHit (h.patch.b w hw),sub_self,abs_zero,mul_zero])
 have hrs:=((radLe hr).mp hi').1
 rw[add_zero,←mul_assoc] at ht
 exact(radLe hr).mpr ⟨hrs.trans (le_mul_of_one_le_left (hr.le.trans hrs)
  (radialLossOne M)),ht.mono hr (mulLeR ((leMaxL _ _).trans (leMaxR _ _)) (hr.le.trans hrs))⟩
structure Focused(F:Fam)(T:Frm)(p R M:ℝ)(o:E2):Prop
  extends Crossed F T p R M where
 origin:o∈F.ctrs
 region:∀w∈F.ctrs,ChClose T p R (regionSize M) o w
 focus:∀w∈F.ctrs,ChClose T p R (focusLoss M*height F T p R w) o w
 side:∀w∈F.ctrs,∀z∈F.ctrs,
  T.tilt p (F.c w) w<0↔T.tilt p (F.c z) z<0
lemma loRad(h:Focused F T p R M o)(hw:w∈F.ctrs)
  (hu:Slow T p R M a)(ha:Hit T a w)(hi:Hit T a i)(hz:z∈F.ctrs)
  (hc:F.c z=F.c w)(hi':radius T p R o i<=r)(hz':radius T p R o z<=r):
  radius T p R o w<=radialLoss M*r:=by
 let A:=grL*M+1
 have hr:=h.pos
 have hm:=zero_lt_one.trans_le h.one
 have hL:=grLPos
 have hrs:=((radLe hr).mp hi').1
 have hr':=hr.le.trans hrs
 apply(radLe hr).mpr
 refine⟨hrs.trans (le_mul_of_one_le_left hr' (radialLossOne M)),?_⟩
 rcases le_total (4*A*R) |T.tilt p (F.c w) w| with hlo | hhi
 ·have hh:=h.patch.c z hz
  have hs:=h.side w hw z hz
  rw[hc] at hh hs
  have hl:ChClose T p R (4*(grL*M+1)*r) o w:=by
   have hr:=h.toCrossed.pos
   have hm:=h.toCrossed.one
   have hL:=mul_pos grLPos (zero_lt_one.trans_le hm)
   have hrs:=((radLe hr).mp hi').1
   have hro:=hr.trans_le hrs
   have hio:=((radLe hr).mp hi').2
   have hzo:=((radLe hr).mp hz').2
   have hcl:=hio.symm.add hzo
   have hl:=(mulLeR hlo (absNN _)).trans
    (lvlLo h.toCrossed.param (h.toCrossed.patch.c w hw) hh hs)
   have hx:=abs_sub_le (T.x i) (T.x z) (T.x w)
   rw[absSubC (T.x i) (T.x z)] at hx
   have hy:=abs_sub_le (T.level p z) (T.level p i) (T.level p w)
   have hab:=hu.lip h.toCrossed.param ha.window hi.window
   rw[adjustedHit ha,adjustedHit hi] at hab
   have h₁:|T.x i-T.x w|<=|T.x z-T.x w|+2*r:=by
    linarith only[hx,hcl.1]
   have h₂:=hab.trans (mulLeL h₁ (mul_pos hL hr).le)
   have h₃:|T.x z-T.x w|<=2*r:=by
    apply(mul_le_mul_iff_right₀ (mul_pos (add_pos hL one_pos) hr)).mp
    linarith only[hl,h₂,hy,hcl.2,mulNN hr.le (absNN (T.x z-T.x w))]
   have h₄:|T.x i-T.x w|<=4*r:=by linarith only[h₁,h₃]
   have h₅:=hab.trans (mulLeL h₄ (mul_pos hL hr).le)
   constructor
   ·rw[absSubC]
    apply(abs_sub_le _ (T.x z) _).trans
    rw[absSubC (T.x o) (T.x z)]
    linarith only[hzo.1,h₃,hro,mul_pos hL hro]
   ·rw[absSubC]
    apply(abs_sub_le _ (T.level p i) _).trans
    rw[absSubC (T.level p o) (T.level p i)]
    linarith only[h₅,hio.2,mul_pos hr hro]
  have h₀:4*A<=radialLoss M:=
   ((leMaxL _ _).trans (leMaxR _ _)).trans (leMaxR _ _)
  exact hl.mono hr (mulLeR h₀ hr')
 ·have hu':wd F T p R w<=4*A*R:=by
   apply max_le _ hhi
   apply le_mul_of_one_le_left hr.le
   unfold A;linarith only[mul_pos hL hm]
  have hh:height F T p R w<=(4*A)^2*r:=by
   unfold height
   rw[div_le_iff₀ hr]
   calc
    _<=(4*A*R)^2:=pow_le_pow_left₀ (wdPos hr).le hu' _
    _=(4*A)^2*R*R:=by ring
    _<=_:=by gcongr
  have h₀:focusLoss M*(4*A)^2<=radialLoss M:=
   ((leMaxR _ _).trans (leMaxR _ _)).trans (leMaxR _ _)
  apply(h.focus w hw).mono hr
  apply(mulLeL hh (focusLossPos h.one).le).trans
  rw[←mul_assoc]
  exact mulLeR h₀ hr'
structure Visible(F:Fam) (C:ℝ) (ρ:E2->ℝ):Prop where
 pos:∀w∈F.ctrs,0<ρ w
 ab:∀w∈F.ctrs,
  ρ w<=C*max (nearest F F.a ρ (F.a w)) (nearest F F.b ρ (F.b w))
 bc:∀w∈F.ctrs,
  ρ w<=C*max (nearest F F.b ρ (F.b w)) (nearest F F.c ρ (F.c w))
 ca:∀w∈F.ctrs,
  ρ w<=C*max (nearest F F.c ρ (F.c w)) (nearest F F.a ρ (F.a w))
lemma Focused.visible(h:Focused F T p R M o):
  Visible F (radialLoss M) (radius T p R o):=by
 let ρ:=radius T p R o
 constructor
 ·exact fun w _=>h.pos.trans_le ((leMaxL _ _))
 ·intro w hw
  obtain⟨i,hi,ha,he⟩:=(nearSpec F.a ρ hw).2
  obtain⟨z,hz,hb,he'⟩:=(nearSpec F.b ρ hw).2
  have h₁:=h.patch.a i hi
  have h₂:=h.patch.b z hz
  rw[ha] at h₁
  rw[hb] at h₂
  exact upRad h.toCrossed h.origin hw h₁ h₂ (he.symm.le.trans (leMaxL _ _))
   (he'.symm.le.trans (leMaxR _ _))
 ·intro w hw
  obtain⟨i,hi,hb,he⟩:=(nearSpec F.b ρ hw).2
  obtain⟨z,hz,hc,he'⟩:=(nearSpec F.c ρ hw).2
  have h₁:=h.patch.b i hi
  rw[hb] at h₁
  exact loRad h hw (h.slowB hw) (h.patch.b w hw) h₁ hz hc
   (he.symm.le.trans (leMaxL _ _)) (he'.symm.le.trans (leMaxR _ _))
 ·intro w hw
  obtain⟨i,hi,ha,he⟩:=(nearSpec F.a ρ hw).2
  obtain⟨z,hz,hc,he'⟩:=(nearSpec F.c ρ hw).2
  have h₁:=h.patch.a i hi
  rw[ha] at h₁
  exact loRad h hw (h.slowA hw) (h.patch.a w hw) h₁ hz hc
   (he.symm.le.trans (leMaxR _ _)) (he'.symm.le.trans (leMaxL _ _))
end
section
variable{F G:Fam}{T:Frm}{p R M C:ℝ}{w o:E2}{ρ:E2->ℝ}
def sees(F:Fam)(C:ℝ)(ρ:E2->ℝ)(w:E2)(u:E2->E2):Prop:=ρ w<=C*nearest F u ρ (u w)
def both(F:Fam)(C:ℝ)(ρ:E2->ℝ)(k:F3)(w:E2):=![sees F C ρ w F.a∧sees F C ρ w F.b,sees F C ρ w F.b∧sees F C ρ w F.c,
  sees F C ρ w F.c∧sees F C ρ w F.a] k
lemma Visible.somePair(h:Visible F C ρ) (hw:w∈F.ctrs):
  ∃k∈(univ:Fset (F3)),both F C ρ k w:=by
 have aux (u v:E2->E2)
   (he:ρ w<=C*max (nearest F u ρ (u w)) (nearest F v ρ (v w))):
   sees F C ρ w u∨sees F C ρ w v:=by
  rcases max_choice (nearest F u ρ (u w)) (nearest F v ρ (v w)) with h | h
  ·rw[h] at he;exact Or.inl he
  ·rw[h] at he;exact Or.inr he
 have ha:=aux _ _ (h.ab w hw)
 have hb:=aux _ _ (h.bc w hw)
 have hc:=aux _ _ (h.ca w hw)
 have hex:(sees F C ρ w F.a∧sees F C ρ w F.b)∨(sees F C ρ w F.b∧sees F C ρ w F.c) ∨
   (sees F C ρ w F.c∧sees F C ρ w F.a):=by tauto
 rcases hex with hh | hh | hh
 ·exact⟨0,mem_univ _,hh⟩
 ·exact⟨1,mem_univ _,hh⟩
 ·exact⟨2,mem_univ _,hh⟩
lemma Visible.pickPair(h:Visible F C ρ) {δ:ℝ} (hd:Dns F δ):
  ∃G:Fam,SubFam G F∧G.pts=F.pts∧Dns G (δ/3) ∧
   ((∀w∈G.ctrs,sees F C ρ w F.a∧sees F C ρ w F.b) ∨
    (∀w∈G.ctrs,sees F C ρ w F.b∧sees F C ρ w F.c) ∨
    (∀w∈G.ctrs,sees F C ρ w F.c∧sees F C ρ w F.a)):=by
 have hc:(univ:Fset (F3)).card*(δ/3*(F.pts.card:ℝ)^2) <=
   (F.ctrs.card:ℝ):=by
  simp
  exact le_trans (by ring_nf;exact le_rfl) hd
 obtain⟨k,_,hk⟩:=pigeon F.ctrs univ (both F C ρ) (fun _ hw=>h.somePair hw)
  univ_nonempty hc
 let G:=F.keep (both F C ρ k)
 refine⟨G,F.keepSub _,rfl,hk,?_⟩
 have ht (w:E2) (hw:w∈G.ctrs):both F C ρ k w:=(memFilt.mp hw).2
 fin_cases k
 ·exact Or.inl ht
 ·exact Or.inr (Or.inl ht)
 ·exact Or.inr (Or.inr ht)
lemma Visible.pairData(h:Visible F C ρ) (hc:1<=C) (hw:w∈F.ctrs)
  (u v:E2->E2) (hpair:sees F C ρ w u∧sees F C ρ w v):
  0<nearest F u ρ (u w)∧0<nearest F v ρ (v w) ∧
   Comp C (nearest F u ρ (u w)) (nearest F v ρ (v w)):=by
 exact⟨pos_of_mul_pos_right ((h.pos w hw).trans_le hpair.1) (zero_le_one.trans hc),
  pos_of_mul_pos_right ((h.pos w hw).trans_le hpair.2) (zero_le_one.trans hc),
  ((nearSpec u ρ hw).1).trans hpair.2,((nearSpec v ρ hw).1).trans hpair.1⟩
lemma radialBin(hc:1<=C){s:ℝ}(hw:w∈F.ctrs)(v:E2->E2)
  (hv:sees F C ρ w v)(hb:Bin s (nearest F v ρ (v w))):s<=ρ w∧ρ w<=2*C*s:=⟨hb.1.trans (nearSpec v ρ hw).1,hv.trans
  ((mulLeL hb.2.le (zero_le_one.trans hc)).trans (by ring_nf;exact le_rfl))⟩
lemma selVisible(sparse:AddSparse) (δ:ℝ) (hδ:0<δ)
  (C:ℝ) (hc:1<=C):
  ∃η:ℝ,0<η∧∀K:ℕ,∃N:ℕ,∀(F:Fam) (ρ:E2->ℝ),
   N<=F.pts.card->F.sepd->Dns F δ->Visible F C ρ ->
   ∃(G:Fam) (s:ℝ),Sel F G η K∧0<s ∧
    ∀w∈G.ctrs,s<=ρ w∧ρ w<=2*C*s:=by
 let⟨η,hη,h⟩:=selPair sparse (δ/3) (by positivity) C hc
 refine⟨η,hη,fun K=>?_⟩
 let⟨N,hN⟩:=h K
 refine⟨N,fun F ρ hn hs hd hv=>?_⟩
 let⟨G,hg,he,hD,hcase⟩:=hv.pickPair hd
 rw[←he] at hn
 have hsep:=hg.sepd hs
 rcases hcase with h₁ | h₂ | h₃
 ·let⟨H,r,hH,hr,hbin⟩:=hN G (nearest F F.a ρ) (nearest F F.b ρ) hn hsep hD
   (fun w hw=>by rw[hg.a,hg.b];exact hv.pairData hc (hg.ctrs hw) _ _ (h₁ w hw))
  rw[hg.b] at hbin
  exact⟨H,r,hH.compose hg,hr,fun w hw=>radialBin hc (hg.ctrs (hH.ctrs hw))
   F.b (h₁ w (hH.ctrs hw)).2 (hbin w hw)⟩
 ·let⟨H,r,hH,hr,hbin⟩:=hN G.roll (nearest F F.b ρ) (nearest F F.c ρ)
   hn hsep.roll hD (fun w hw=>by
    simpa[Fam.roll,hg.b,hg.c] using hv.pairData hc (hg.ctrs hw) _ _ (h₂ w hw))
  have hG:=hH.roll.roll
  simp[Fam.roll,hg.c] at hbin
  exact⟨H.roll.roll,r,hG.compose hg,hr,fun w hw=>radialBin hc
   (hg.ctrs (hG.ctrs hw)) F.c (h₂ w (hG.ctrs hw)).2 (hbin w hw)⟩
 ·let⟨H,r,hH,hr,hbin⟩:=hN G.roll.roll (nearest F F.c ρ) (nearest F F.a ρ)
   hn hsep.roll.roll hD (fun w hw=>by
    simpa[Fam.roll,hg.c,hg.a] using hv.pairData hc (hg.ctrs hw) _ _ (h₃ w hw))
  have hG:=hH.roll
  simp[Fam.roll,hg.a] at hbin
  exact⟨H.roll,r,hG.compose hg,hr,fun w hw=>radialBin hc
   (hg.ctrs (hG.ctrs hw)) F.a (h₃ w (hG.ctrs hw)).2 (hbin w hw)⟩
def spatialLoss(M:ℝ):=
 max M (max (max 1 (focusLoss M)) (max (4*radialLoss M) (2*regionSize M)))
lemma Focused.normal(h:Focused F T p R M o)
  (hg:SubFam G F) {s:ℝ} (hs:0 < s)
  (hbin:∀w ∈ G.ctrs,s <= radius T p R o w ∧ radius T p R o w<=2 * radialLoss M * s):
  Normal G T p R (min s 1) (spatialLoss M):=by
 have hm:M <= spatialLoss M:=leMaxL _ _
 have hd:max (4 * radialLoss M) (2 * regionSize M) <= spatialLoss M:=
  (leMaxR _ _).trans (leMaxR _ _)
 have hr:=h.pos
 refine⟨(h.toAng.sub hg).enlarge hm,lt_min hs one_pos,min_le_right _ _,?_,?_⟩
 ·intro w hw
  have hw':=hg.ctrs hw
  rw[hg.a,hg.b,hg.c]
  refine⟨?_,?_,?_⟩
  ·simp[Flat,h.sgns.first w hw']
  ·simp[Flat,h.sgns.second w hw']
  intro _
  have hu:=htLo F T p hr w
  have he:=((min_le_left s 1).trans (hbin w hw).1).trans (by
   apply(radLe hr).mpr
   exact⟨hu.trans (le_mul_of_one_le_left (hr.le.trans hu) (h.one.trans hm)),
    (h.focus w hw').mono hr (mulLeR ((leMaxR _ _).trans ((leMaxL _ _).trans (leMaxR _ _)))
     (hr.le.trans hu))⟩)
  unfold height wd at he
  rw[←mul_div_assoc,le_div_iff₀ hr,mul_comm _ R] at he
  exact he
 ·intro w hw z hz
  have he:ChClose T p R (spatialLoss M * min s 1) w z:=by
   rcases le_total s 1 with h₁ | h₁
   ·rw[min_eq_left h₁]
    apply((((radLe hr).mp (hbin w hw).2).2).symm.add (((radLe hr).mp (hbin z hz).2).2)).mono hr
    linarith only[mulLeR ((leMaxL _ _).trans hd) hs.le]
   ·rw[min_eq_right h₁,mul_one]
    apply((h.region _ (hg.ctrs hw)).symm.add (h.region _ (hg.ctrs hz))).mono hr
    linarith only[(leMaxR _ _).trans hd]
  exact⟨he.1,he.2.trans (by ring_nf;exact le_rfl)⟩
lemma selFocus(sparse:AddSparse)(δ:ℝ)(hδ:0<δ)
  (M:ℝ)(hm:1<=M):
  ∃η:ℝ,0<η∧∀K:ℕ,∃N:ℕ,∀(F:Fam)(T:Frm)(p R:ℝ),
   N<=F.pts.card->F.sepd->Dns F δ->Crossed F T p R M ->
   ∃(G:Fam)(o:E2),Sel F G η K∧Focused G T p R M o:=by
 let⟨γ,hγ,h⟩:=selRegion sparse δ hδ M hm
 let d:=γ/Fintype.card Bool
 have hd:0<d:=by unfold d;positivity
 refine⟨(d/4)^3/48,by positivity,fun K=>?_⟩
 let⟨L,hL⟩:=exists_nat_gt (4/d)
 let⟨N,hN⟩:=h (max K L)
 refine⟨N,fun F T p R hn hs hD hC=>?_⟩
 let⟨G,hG,hb⟩:=hN F T p R hn hs hD hC.toAng
 let⟨H,b,hh,hp,hd',hsign⟩:=colors G
  (fun w=>decide (T.tilt p (G.c w) w<0)) hG.dns
 have hh':=hh.trans hG.toSubFam
 let⟨U,o,hu,he,hD',ho,hclose⟩:=selOrg (hC.sub hh') hd (by
  rw[hp,mul_comm,←div_le_iff₀ hd]
  exact hL.le.trans (Nat.cast_le.mpr ((leMaxR K L).trans hG.size.le))) hd'
 have hu':=hu.trans hh
 have hsize:K<U.pts.card:=by rw[he,hp];exact(leMaxL _ _).trans_lt hG.size
 refine⟨U,o,⟨hu.trans hh',hsize,hD'⟩,hC.sub (hu.trans hh'),ho,
  fun _ hw=>hb o (hu'.ctrs ho) _ (hu'.ctrs hw),hclose,?_⟩
 intro w hw z hz
 rw[hu'.c]
 simpa using(hsign w (hu.ctrs hw)).trans (hsign z (hu.ctrs hz)).symm
end
section
variable{F G:Fam}{T:Frm}{δ p:ℝ}{w:E2}
lemma pickSide(F:Fam)(P:E2->Prop)(hd:Dns F δ):
  ∃G:Fam,SubFam G F∧G.pts=F.pts∧Dns G (δ/2) ∧
   ((∀w∈G.ctrs,P w)∨∀w∈G.ctrs,¬P w):=by
 obtain⟨G,c,hg,he,hd',hc⟩:=colors F (fun w=>decide (P w)) hd
 refine⟨G,hg,he,by simpa using hd',?_⟩
 cases c
 ·exact Or.inr fun w hw=>of_decide_eq_false (hc w hw)
 ·exact Or.inl fun w hw=>of_decide_eq_true (hc w hw)
def Via(F:Fam)(f:E2->ℝ)(u v:E2->E2):Prop:=∀w∈F.ctrs,f (u w)<=f (v w)
def Agreed(F:Fam)(f:E2->ℝ)(u v:E2->E2):Prop:=Via F f u v∨Via F f v u
lemma agreedOfOrder{f:E2->ℝ}{u v:E2->E2}
  (h:OrdPair F f u v):Agreed F f u v:=by
 rcases h with h | h | h
 ·exact Or.inl (fun w hw=>(h w hw).le)
 ·exact Or.inl (fun w hw=>(h w hw w hw).le)
 ·exact Or.inr (fun w hw=>(h w hw w hw).le)
structure Sorted(F:Fam)(f:E2->ℝ):Prop where
 ab:∀w∈F.ctrs,f (F.a w)<=f (F.b w)
 bc:∀w∈F.ctrs,f (F.b w)<=f (F.c w)
lemma arrange(P:Fam->Prop)(f:E2->ℝ)
  (roll:∀G,P G->P G.roll)(flip:∀G,P G->P G.flip)
  (h:P F)(hab:Agreed F f F.a F.b)(hac:Agreed F f F.a F.c)
  (hbc:Agreed F f F.b F.c):∃G,P G∧Sorted G f:=by
 rcases hab with hab | hba
 ·rcases hbc with hbc | hcb
  ·exact⟨F,h,hab,hbc⟩
  rcases hac with hac | hca
  ·exact⟨F.roll.roll.flip,flip _ (roll _ (roll _ h)),hac,hcb⟩
  ·exact⟨F.roll.roll,roll _ (roll _ h),hca,hab⟩
 ·rcases hac with hac | hca
  ·exact⟨F.flip,flip _ h,hba,hac⟩
  rcases hbc with hbc | hcb
  ·exact⟨F.roll,roll _ h,hbc,hca⟩
  ·exact⟨F.roll.flip,flip _ (roll _ h),hcb,hba⟩
structure Fix(F G:Fam)(T:Frm)(δ:ℝ):Prop where
 mks:Mks G F
 pts:G.pts=F.pts
 dns:Dns G δ
 sep:G.sepd
 patch:Pch G T
 sgns:Sgns G T true true true
lemma Fix.roll(h:Fix F G T δ):Fix F G.roll T δ:=⟨(rollMks _).trans h.mks,h.pts,h.dns,h.sep.roll,h.patch.roll,h.sgns.roll⟩
lemma Fix.flip(h:Fix F G T δ):Fix F G.flip T δ:=⟨(flipMks _).trans h.mks,h.pts,h.dns,h.sep.flip,h.patch.flip,h.sgns.flip⟩
def CenteredPair(T:Frm)(p:ℝ)(a b:E2):Prop:=T.shiftSize p a<=2*|T.x a-T.x b|∧T.shiftSize p b<=2*|T.x a-T.x b|
structure Centered(F:Fam) (T:Frm) (p:ℝ):Prop where
 ab:∀w∈F.ctrs,CenteredPair T p (F.a w) (F.b w)
 ac:∀w∈F.ctrs,CenteredPair T p (F.a w) (F.c w)
 bc:∀w∈F.ctrs,CenteredPair T p (F.b w) (F.c w)
lemma CenteredPair.flip{a b:E2}(h:CenteredPair T p a b):
  CenteredPair T p b a:=by
 unfold CenteredPair
 rw[absSubC]
 exact⟨h.2,h.1⟩
lemma Centered.roll(h:Centered F T p):Centered F.roll T p:=⟨h.bc,fun w hw=>(h.ab w hw).flip,fun w hw=>(h.ac w hw).flip⟩
lemma Centered.flip(h:Centered F T p):Centered F.flip T p:=⟨fun w hw=>(h.ab w hw).flip,h.bc,h.ac⟩
lemma Centered.sub(h:Centered F T p)(hg:SubFam G F):Centered G T p:=by
 constructor
 ·rw[hg.a,hg.b];exact fun w hw=>h.ab w (hg.ctrs hw)
 ·rw[hg.a,hg.c];exact fun w hw=>h.ac w (hg.ctrs hw)
 ·rw[hg.b,hg.c];exact fun w hw=>h.bc w (hg.ctrs hw)
lemma midpoint{a b c:E2}{m M:ℝ}
  (h₁:T.x a<=m)(h₂:m<=T.x b)(h₃:T.x b<=M)(h₄:M<=T.x c)
  (hp:(p=m∧2*T.x b<=m+M)∨(p=M∧m+M<=2*T.x b)):
  CenteredPair T p a b∧CenteredPair T p a c∧CenteredPair T p b c:=by
 unfold CenteredPair Frm.shiftSize
 rw[abs_of_nonpos (sub_nonpos.mpr (h₁.trans h₂)),
   abs_of_nonpos (sub_nonpos.mpr (h₁.trans (h₂.trans (h₃.trans h₄)))),
   abs_of_nonpos (sub_nonpos.mpr (h₃.trans h₄))]
 rcases hp with⟨rfl,h⟩ | ⟨rfl,h⟩ <;> simp[abs_le] <;> exact
  ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,
   ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,
   ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩⟩
lemma ctrUp(hp:Pch F T) (hs:Sgns F T true true true)
  (ho:Ord F T.x) (hd:Dns F δ) (he:F.sepd) (hδ:0 < δ) (hnp:0 < F.pts.card):
  ∃G p,Fix F G T (δ/2) ∧ |p|<=99/100 ∧ Centered G T p:=by
 obtain⟨G,hg,hab,hbc⟩:∃G,Fix F G T δ∧Below G T.x G.a G.b∧Below G T.x G.b G.c:=by
  let P:=fun G=>Fix F G T δ∧Ord G T.x∧G.ctrs=F.ctrs
  obtain⟨G,⟨hg,hO,heq⟩,hsort⟩:=arrange P T.x
   (fun _ h=>⟨h.1.roll,h.2.1.roll,h.2.2⟩) (fun _ h=>⟨h.1.flip,h.2.1.flip,h.2.2⟩)
   (F:=F) ⟨⟨Mks.of_sub (.refl F),rfl,hd,he,hp,hs⟩,ho,rfl⟩
   (agreedOfOrder ho.ab) (agreedOfOrder ho.ac) (agreedOfOrder ho.bc)
  obtain⟨w,hw⟩:=(hd.nonempty hδ hnp)
  rw[←heq] at hw
  have hab:=(hg.patch.a w hw).uniqueCt (hg.patch.b w hw)
   (pairAB G w hw).2.2.1 ((hg.sgns.first w hw).trans (hg.sgns.second w hw).symm)
  have hbc:=(hg.patch.b w hw).uniqueCt (hg.patch.c w hw)
   (pairBC G w hw).2.2.1 ((hg.sgns.second w hw).trans (hg.sgns.third w hw).symm)
  refine⟨G,hg,?_,?_⟩
  ·exact(hO.ab.apart ⟨w,hw,hab⟩).resolve_right (fun h=>(h w hw w hw).not_ge (hsort.ab w hw))
  ·exact(hO.bc.apart ⟨w,hw,hbc⟩).resolve_right (fun h=>(h w hw w hw).not_ge (hsort.bc w hw))
 have hn:=hg.dns.nonempty hδ (by rw[hg.pts];exact hnp)
 obtain⟨i,hi,hmin⟩:=G.ctrs.exists_min_image (fun w => T.x (G.b w)) hn
 obtain⟨j,hj,hmax⟩:=G.ctrs.exists_max_image (fun w => T.x (G.b w)) hn
 let m:=T.x (G.b i)
 let M:=T.x (G.b j)
 obtain⟨H,hh,he',hd',hc⟩:=pickSide G (fun w=>2 * T.x (G.b w) <= m + M) hg.dns
 have hH:Fix F H T (δ/2):=⟨(Mks.of_sub hh).trans hg.mks,he'.trans hg.pts,hd',
  hh.sepd hg.sep,hg.patch.sub hh,hg.sgns.sub hh⟩
 have hx:∃p,|p|<=99/100 ∧ ∀w ∈ H.ctrs,
   (p = m∧2 * T.x (G.b w) <= m + M)∨(p = M ∧ m + M<=2 * T.x (G.b w)):=by
  rcases hc with hc | hc
  ·exact⟨m,(hg.patch.b i hi).horiz,fun w hw => Or.inl ⟨rfl,hc w hw⟩⟩
  ·exact⟨M,(hg.patch.b j hj).horiz,fun w hw => Or.inr ⟨rfl,le_of_not_ge (hc w hw)⟩⟩
 obtain⟨p,hp',hx⟩:=hx
 have hm (w) (hw:w ∈ H.ctrs):=midpoint (hab w (hh.ctrs hw) i hi).le
  (hmin w (hh.ctrs hw)) (hmax w (hh.ctrs hw)) (hbc j hj w (hh.ctrs hw)).le (hx w hw)
 refine⟨H,p,hH,hp',?_,?_,?_⟩
 ·rw[hh.a,hh.b];exact fun w hw=>(hm w hw).1
 ·rw[hh.a,hh.c];exact fun w hw=>(hm w hw).2.1
 ·rw[hh.b,hh.c];exact fun w hw=>(hm w hw).2.2
lemma sortCom{u v:E2->E2}{f:E2->ℝ}{k:Bool}
  (h:∀w∈F.ctrs,decide (f (u w)<=f (v w))=k):Agreed F f u v:=by
 cases k
 ·exact Or.inr fun w hw=>le_of_not_ge (of_decide_eq_false (h w hw))
 ·exact Or.inl fun w hw=>of_decide_eq_true (h w hw)
structure SmallPair(F:Fam) (T:Frm) (p:ℝ):Prop where
 patch:Pch F T
 param:|p|<=99/100
 first:∀w∈F.ctrs,(T.carrier (F.a w)).upper=true
 second:∀w∈F.ctrs,(T.carrier (F.b w)).upper=true
 order:∀w∈F.ctrs,T.shiftSize p (F.a w)<=T.shiftSize p (F.b w)
 apart:∀w∈F.ctrs,T.shiftSize p (F.b w)<=2*|T.gap (F.a w) (F.b w) w|
lemma SmallPair.sub(h:SmallPair F T p)(hg:SubFam G F):SmallPair G T p:=by
 refine⟨h.patch.sub hg,h.param,?_,?_,?_,?_⟩
 ·rw[hg.a];exact fun w hw=>h.first w (hg.ctrs hw)
 ·rw[hg.b];exact fun w hw=>h.second w (hg.ctrs hw)
 ·rw[hg.a,hg.b];exact fun w hw=>h.order w (hg.ctrs hw)
 ·rw[hg.a,hg.b];exact fun w hw=>h.apart w (hg.ctrs hw)
lemma SmallPair.pos(h:SmallPair F T p)(hw:w ∈ F.ctrs):
  0 < T.shiftSize p (F.b w):=by
 have ho:=h.order w hw
 unfold Frm.shiftSize at ho ⊢
 linarith[ho,(abs_pos.mpr (sub_ne_zero.mpr ((h.patch.a w hw).uniqueCt (h.patch.b w hw)
  (pairAB F w hw).2.2.1 ((h.first w hw).trans (h.second w hw).symm)))),abs_sub_le (T.x (F.a w)) p (T.x (F.b w)),absSubC p (T.x (F.a w))]
lemma SmallPair.near(h:SmallPair F T p) (hw:w∈F.ctrs):
  (1/2)*T.shiftSize p (F.b w)<=|T.gap (F.a w) (F.b w) w| ∧
  |T.gap (F.a w) (F.b w) w|<=2*T.shiftSize p (F.b w):=by
 refine⟨by linarith[h.apart w hw],?_⟩
 rw[gapSame T _ _ w ((h.first w hw).trans (h.second w hw).symm)]
 have ho:=h.order w hw
 unfold Frm.shiftSize at ho ⊢
 linarith[ho,abs_sub_le (T.x (F.a w)) p (T.x (F.b w)),absSubC p (T.x (F.a w))]
structure Up(F:Fam) (T:Frm) (p:ℝ):Prop extends SmallPair F T p where
 third:∀w∈F.ctrs,(T.carrier (F.c w)).upper=true
 outer:∀w∈F.ctrs,T.shiftSize p (F.b w)<=T.shiftSize p (F.c w)
 ac:∀w∈F.ctrs,T.shiftSize p (F.b w)<=2*|T.gap (F.a w) (F.c w) w|
 bc:∀w∈F.ctrs,T.shiftSize p (F.b w)<=2*|T.gap (F.b w) (F.c w) w|
lemma Up.sub(h:Up F T p)(hg:SubFam G F):Up G T p:=by
 refine⟨h.toSmallPair.sub hg,?_,?_,?_,?_⟩
 ·rw[hg.c];exact fun w hw=>h.third w (hg.ctrs hw)
 ·rw[hg.b,hg.c];exact fun w hw=>h.outer w (hg.ctrs hw)
 ·rw[hg.a,hg.b,hg.c];exact fun w hw=>h.ac w (hg.ctrs hw)
 ·rw[hg.b,hg.c];exact fun w hw=>h.bc w (hg.ctrs hw)
lemma upOfSort(hp:Pch F T)(hs:Sgns F T true true true)
  (hb:|p|<=99/100)(hc:Centered F T p)(ho:Sorted F (T.shiftSize p)):
  Up F T p:=by
 refine⟨⟨hp,hb,hs.first,hs.second,ho.ab,?_⟩,hs.third,ho.bc,?_,?_⟩
 ·intro w hw
  rw[gapSame _ _ _ _ ((hs.first w hw).trans (hs.second w hw).symm)]
  exact(hc.ab w hw).2
 ·intro w hw
  rw[gapSame _ _ _ _ ((hs.first w hw).trans (hs.third w hw).symm)]
  exact(ho.bc w hw).trans (hc.ac w hw).2
 ·intro w hw
  rw[gapSame _ _ _ _ ((hs.second w hw).trans (hs.third w hw).symm)]
  exact(hc.bc w hw).1
lemma selUp(hp:Pch F T) (hs:Sgns F T true true true)
  (ho:Ord F T.x) (hd:Dns F δ) (he:F.sepd) (hδ:0<δ)
  (hnp:0<F.pts.card):
  ∃G p,Mks G F∧G.pts=F.pts∧Dns G (δ/2/8)∧G.sepd∧Up G T p:=by
 let⟨H,p,hh,hb,hc⟩:=ctrUp hp hs ho hd he hδ hnp
 let f:=T.shiftSize p
 let⟨U,⟨i,j,k⟩,hu,he',hd',hq⟩:=colors H (fun w=>(decide (f (H.a w)<=f (H.b w)),decide (f (H.a w)<=f (H.c w)),
  decide (f (H.b w)<=f (H.c w)))) hh.dns
 let⟨G,⟨hg,hc'⟩,hsort⟩:=arrange (fun G=>Fix F G T (δ/2/8)∧Centered G T p) f (fun _ h=>⟨h.1.roll,h.2.roll⟩)
  (fun _ h=>⟨h.1.flip,h.2.flip⟩) (F:=U) ⟨(⟨(Mks.of_sub hu).trans hh.mks,he'.trans hh.pts,
   by norm_num at hd';exact hd',hu.sepd hh.sep,hh.patch.sub hu,hh.sgns.sub hu⟩),hc.sub hu⟩
  (by rw[hu.a,hu.b];exact sortCom (k:=i) fun w hw=>congrArg Prod.fst (hq w hw))
  (by rw[hu.a,hu.c];exact sortCom (k:=j) fun w hw=>congrArg (fun z=>z.2.1) (hq w hw))
  (by rw[hu.b,hu.c];exact sortCom (k:=k) fun w hw=>congrArg (fun z=>z.2.2) (hq w hw))
 exact⟨G,p,hg.mks,hg.pts,hg.dns,hg.sep,upOfSort hg.patch hg.sgns hb hc' hsort⟩
structure Across(F:Fam)(T:Frm)(p:ℝ):Prop extends SmallPair F T p where
 third:∀w∈F.ctrs,(T.carrier (F.c w)).upper=false
 across:∀w∈F.ctrs,∀z∈F.ctrs,
  T.shiftSize p (F.b z)<=|T.x (F.a w)-T.x (F.b z)|
lemma Across.sub(h:Across F T p)(hg:SubFam G F):Across G T p:=by
 refine⟨h.toSmallPair.sub hg,?_,?_⟩
 ·rw[hg.c];exact fun w hw=>h.third w (hg.ctrs hw)
 ·rw[hg.a,hg.b];exact fun w hw z hz=>h.across w (hg.ctrs hw) z (hg.ctrs hz)
def Between(F:Fam)(T:Frm)(p:ℝ):Prop:=∀w∈F.ctrs,∀z∈F.ctrs,
  T.shiftSize p (F.a w)+T.shiftSize p (F.b z)=|T.x (F.a w)-T.x (F.b z)|
lemma Between.flip(h:Between F T p):Between F.flip T p:=by
 intro w hw z hz
 rw[add_comm,absSubC]
 exact h z hz w hw
lemma Between.sub(h:Between F T p)(hg:SubFam G F):Between G T p:=by
 unfold Between
 rw[hg.a,hg.b]
 exact fun w hw z hz=>h w (hg.ctrs hw) z (hg.ctrs hz)
section
variable(hp:Pch F T)(hs:Sgns F T true true false)
include hp hs
lemma acrossOfSort
  (hb:|p|<=99/100) (hc:Between F T p)
  (ho:∀w∈F.ctrs,T.shiftSize p (F.a w)<=T.shiftSize p (F.b w)):
  Across F T p:=by
 have hh (w) (hw:w∈F.ctrs) (z) (hz:z∈F.ctrs):
   T.shiftSize p (F.b z)<=|T.x (F.a w)-T.x (F.b z)|:=by
  rw[←hc w hw z hz]
  exact leAddNNL (absNN _)
 refine⟨⟨hp,hb,hs.first,hs.second,ho,?_⟩,hs.third,hh⟩
 intro w hw
 rw[gapSame _ _ _ _ ((hs.first w hw).trans (hs.second w hw).symm)]
 exact(hh w hw w hw).trans (le_mul_of_one_le_left (absNN _) (by norm_num))
lemma selAcross
  (ho:Ord F T.x) (hd:Dns F δ) (he:F.sepd) (hδ:0<δ)
  (hnp:0<F.pts.card):
  ∃G p,Mks G F∧G.pts=F.pts∧Dns G (δ/2)∧G.sepd∧Across G T p:=by
 obtain⟨p,hb,hx⟩:∃p,|p|<=99/100∧Between F T p:=by
  obtain⟨w,hw⟩:=(hd.nonempty hδ hnp)
  have hab:=(hp.a w hw).uniqueCt (hp.b w hw)
   (pairAB F w hw).2.2.1 ((hs.first w hw).trans (hs.second w hw).symm)
  rcases ho.ab.apart ⟨w,hw,hab⟩ with h | h
  ·obtain⟨i,hi,hmax⟩:=F.ctrs.exists_max_image (fun w=>T.x (F.a w)) ⟨w,hw⟩
   refine⟨T.x (F.a i),(hp.a i hi).horiz,fun w hw z hz=>?_⟩
   unfold Frm.shiftSize
   rw[absOfNN (sub_nonneg.mpr (hmax w hw)),abs_of_nonpos (sub_nonpos.mpr (h i hi z hz).le),
    abs_of_nonpos (sub_nonpos.mpr (h w hw z hz).le)]
   ring
  ·obtain⟨i,hi,hmin⟩:=F.ctrs.exists_min_image (fun w=>T.x (F.a w)) ⟨w,hw⟩
   refine⟨T.x (F.a i),(hp.a i hi).horiz,fun w hw z hz=>?_⟩
   unfold Frm.shiftSize
   rw[abs_of_nonpos (sub_nonpos.mpr (hmin w hw)),absOfNN (sub_nonneg.mpr (h z hz i hi).le),
    absOfNN (sub_nonneg.mpr (h z hz w hw).le)]
   ring
 let f:=T.shiftSize p
 obtain⟨G,hg,he',hd',hc⟩:=pickSide F (fun w=>f (F.a w)<=f (F.b w)) hd
 rcases hc with hc | hc
 ·refine⟨G,p,Mks.of_sub hg,he',hd',hg.sepd he,
   acrossOfSort (hp.sub hg) (hs.sub hg) hb (hx.sub hg) ?_⟩
  rw[hg.a,hg.b]
  exact hc
 ·refine⟨G.flip,p,(flipMks _).trans (Mks.of_sub hg),he',hd',(hg.sepd he).flip,
   acrossOfSort (hp.sub hg).flip (hs.sub hg).flip hb (hx.sub hg).flip ?_⟩
  rw[hg.flip.a,hg.flip.b]
  exact fun w hw=>le_of_not_ge (hc w hw)
end
end
section
variable{F G:Fam}{T:Frm}{δ p R M:ℝ}{w:E2}
def steepFar:ℝ:=rowFar (1/2) 2
lemma steepFarOne:1 <= steepFar:=rowFarOne (by norm_num) (by norm_num)
def ratio:ℝ:=2/rowWd (1/2)
lemma ratio_one:1<=ratio:=by
 apply(le_div_iff₀ (rowWdPos (by norm_num:(0:ℝ)<1/2))).mpr
 linarith[(rowWdSmall (by norm_num:(0:ℝ)<1/2)).1]
lemma ratioPos:0<ratio:=zero_lt_one.trans_le ratio_one
lemma narrowOfRatio{a b d:ℝ}(ha:ratio*|p-a|<=d)
  (hb:ratio*|p-b|<=d):
  |a-b|<=rowWd (1/2)*d:=by
 apply le_of_mul_le_mul_left _ ratioPos
 have he:ratio*rowWd (1/2)=2:=div_mul_cancel₀ _ (rowWdPos (by norm_num)).ne'
 rw[←mul_assoc,he]
 have hl:=abs_sub_le a p b
 rw[absSubC a p] at hl
 linarith[mulLeL hl ratioPos.le,ha,hb]
lemma selSteep(sparse:AddSparse) (δ:ℝ) (hδ:0<δ):
  ∃η:ℝ,0<η∧∀K:ℕ,∃N:ℕ,∀(F:Fam) (T:Frm) (p:ℝ),
   N<=F.pts.card->F.sepd->Dns F δ->SmallPair F T p ->
   (∀w∈F.ctrs,steepFar*T.shiftSize p (F.b w)<=|T.gap (F.a w) (F.c w) w|) ->
   ∃(G:Fam) (r:ℝ),Sel F G η K∧0<r ∧
    ∀w∈G.ctrs,Bin r (T.shiftSize p (F.b w)):=by
 let⟨η,hη,h⟩:=selPair sparse (δ/2) (by positivity) _ ratio_one
 let⟨γ,hγ,g⟩:=selGapScl sparse (δ/2) (by positivity) (1/2) 2
  (by norm_num) (by norm_num)
 refine⟨min η γ,lt_min hη hγ,fun K=>?_⟩
 let⟨N,hN⟩:=h K
 let⟨L,hL⟩:=g K
 refine⟨max N L,fun F T p hn hs hd hp hfar=>?_⟩
 let f:=T.shiftSize p
 let⟨G,hg,he,hd',hc⟩:=pickSide F (fun w=>f (F.b w)<=ratio*f (F.a w)) hd
 rw[←he] at hn
 rcases hc with hc | hc
 ·have hb (w) (hw:w∈G.ctrs):
    0<f (G.a w)∧0<f (G.b w)∧Comp ratio (f (G.a w)) (f (G.b w)):=by
   rw[hg.a,hg.b]
   have hpos:=hp.pos (hg.ctrs hw)
   exact⟨(by
    apply pos_of_mul_pos_right (hpos.trans_le (hc w hw)) ratioPos.le),hpos,(hp.order w (hg.ctrs hw)).trans
    (le_mul_of_one_le_left hpos.le ratio_one),hc w hw⟩
  let⟨H,r,hh,hr,hbin⟩:=hN G f f ((leMaxL _ _).trans hn) (hg.sepd hs) hd' hb
  rw[hg.b] at hbin
  exact⟨H,r,(hh.compose hg).weaken (min_le_left _ _),hr,hbin⟩
 ·have hx:=hp.sub hg
  let⟨H,r,hh,hr,hbin⟩:=hL G T f ((leMaxR _ _).trans hn)
   (hg.sepd hs) hd' (by
    refine⟨hx.patch,fun _ hw=>hx.pos hw,fun i hi t ht =>
     (hx.first i hi).trans (hx.first t ht).symm,fun _ hw=>hx.near hw,?_,?_⟩
    ·rw[hg.a,hg.b,hg.c]
     exact fun w hw=>hfar w (hg.ctrs hw)
    ·rw[hg.a,hg.b]
     intro i hi t ht heq
     have h₁:=le_of_not_ge (hc i hi)
     rw[heq] at h₁
     exact narrowOfRatio h₁ (le_of_not_ge (hc t ht)))
  rw[hg.b] at hbin
  exact⟨H,r,(hh.compose hg).weaken (min_le_right _ _),hr,hbin⟩
lemma SmallPair.ang(h:SmallPair F T p) (hr:0<R) (hm:2<=M)
  (hbin:∀w∈F.ctrs,Bin R (T.shiftSize p (F.b w)))
  (hac:∀w∈F.ctrs,T.shiftSize p (F.b w)<=M*|T.gap (F.a w) (F.c w) w|)
  (hbc:∀w∈F.ctrs,T.shiftSize p (F.b w)<=M*|T.gap (F.b w) (F.c w) w|)
  {s:Bool} (hc:∀w∈F.ctrs,(T.carrier (F.c w)).upper=s):
  Ang F T p R M:=by
 refine⟨h.patch,h.param,hr,by linarith,?_,?_,?_,?_,?_,
  ⟨true,true,s,⟨h.first,h.second,hc⟩,Or.inl rfl⟩⟩
 ·intro w hw
  rw[T.upTilt _ _ _ (h.first w hw)]
  exact(h.order w hw).trans ((hbin w hw).2.le.trans (mulLeR hm hr.le))
 ·intro w hw
  rw[T.upTilt _ _ _ (h.second w hw)]
  exact(hbin w hw).2.le.trans (mulLeR hm hr.le)
 ·intro w hw
  exact(hbin w hw).1.trans ((h.apart w hw).trans (mulLeR hm (absNN _)))
 ·exact fun w hw=>(hbin w hw).1.trans (hac w hw)
 ·exact fun w hw=>(hbin w hw).1.trans (hbc w hw)
lemma upNear(h:Up F T p) (hw:w ∈ F.ctrs)
  (hc:|T.gap (F.a w) (F.c w) w| <= steepFar * T.shiftSize p (F.b w)):
  0 < T.shiftSize p (F.c w)∧0 < T.shiftSize p (F.b w) ∧
  Comp (steepFar+1) (T.shiftSize p (F.c w)) (T.shiftSize p (F.b w)):=by
 have hp:=h.pos hw
 have ho:=h.outer w hw
 refine⟨hp.trans_le ho,hp,?_,ho.trans (le_mul_of_one_le_left (hp.trans_le ho).le
  (by linarith[steepFarOne]))⟩
 rw[gapSame _ _ _ _ ((h.first w hw).trans (h.third w hw).symm)] at hc
 have hh:=h.order w hw
 unfold Frm.shiftSize at hc hh ⊢
 linarith[abs_sub_le p (T.x (F.a w)) (T.x (F.c w)),hc,hh]
end
end
end Angular
end RC
end

end
