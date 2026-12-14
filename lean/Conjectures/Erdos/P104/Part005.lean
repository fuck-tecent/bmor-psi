import Mathlib
import Conjectures.Erdos.P104.Part004

/-
Part of the port of ThVerg/open-math-agents pull request 269990 (commit c19bd9660dc4312f930cf59a0560577b1fa053fa,
Apache License, Version 2.0), modified: comments removed and split into parts. See Conjectures.Erdos.P104.
-/


noncomputable section

section
open Finset EuclideanGeometry
open scoped Classical
namespace RC
namespace Angular
section
section
variable{F G:Fam}{T:Frm}{δ p R M:ℝ}{w:E2}
lemma selUpScl(sparse:AddSparse) (δ:ℝ) (hδ:0 < δ):
  ∃η:ℝ,0 < η ∧ ∀K:ℕ,∃N:ℕ,∀(F:Fam) (T:Frm) (p:ℝ),
   N <= F.pts.card ->F.sepd ->Dns F δ ->Up F T p ->
   ∃(G:Fam) (r:ℝ),Sel F G η K ∧ Ang G T p r 2 ∧
    Sgns G T true true true:=by
 let⟨η,hη,h⟩:=selPair sparse (δ/2) (by positivity) (steepFar+1)
  (by linarith only[steepFarOne])
 let⟨γ,hγ,g⟩:=selSteep sparse (δ/2) (by positivity)
 refine⟨min η γ,lt_min hη hγ,fun K => ?_⟩
 let⟨N,hN⟩:=h K
 let⟨L,hL⟩:=g K
 refine⟨max N L,fun F T p hn hs hd hp => ?_⟩
 let f:=T.shiftSize p
 let⟨G,hg,he,hd',hc⟩:=pickSide F (fun w => |T.gap (F.a w) (F.c w) w| <= steepFar * f (F.b w)) hd
 rw[←he] at hn
 have hex:∃H r,Sel G H (min η γ) K∧0 < r ∧
   ∀w ∈ H.ctrs,Bin r (f (G.b w)):=by
  rcases hc with hc | hc
  ·have hcomp (w) (hw:w ∈ G.ctrs):
     0 < f (G.c w)∧0 < f (G.b w) ∧ Comp (steepFar+1) (f (G.c w)) (f (G.b w)):=by
    rw[hg.c,hg.b]
    exact upNear hp (hg.ctrs hw) (hc w hw)
   let⟨H,r,hh,hr,hbin⟩:=hN G.roll.flip f f ((leMaxL _ _).trans hn)
    (hg.sepd hs).roll.flip hd' hcomp
   exact⟨H.flip.roll.roll,r,hh.flip.roll.roll.weaken (min_le_left _ _),hr,hbin⟩
  ·have hfar (w) (hw:w ∈ G.ctrs):
     steepFar * f (G.b w) <= |T.gap (G.a w) (G.c w) w|:=by
    rw[hg.a,hg.b,hg.c]
    exact le_of_not_ge (hc w hw)
   let⟨H,r,hh,hr,hbin⟩:=hL G T p ((leMaxR _ _).trans hn)
    (hg.sepd hs) hd' (hp.sub hg).toSmallPair hfar
   exact⟨H,r,hh.weaken (min_le_right _ _),hr,hbin⟩
 let⟨H,r,hh,hr,hbin⟩:=hex
 have hx:=hp.sub (hh.compose hg).toSubFam
 rw[←hh.b] at hbin
 exact⟨H,r,hh.compose hg,hx.ang hr le_rfl hbin hx.ac hx.bc hx.third,hx.first,hx.second,hx.third⟩
lemma localizeThree(sparse:AddSparse) (δ:ℝ) (hδ:0<δ):
  ∃η:ℝ,0<η∧∀K:ℕ,∃N:ℕ,∀(F:Fam) (T:Frm),
   N<=F.pts.card->F.sepd->Dns F δ->Pch F T->Sgns F T true true true ->
   Ord F T.x->Localized F η K (max 2 (regionSize 2)):=by
 let⟨γ,hγ,g⟩:=selUpScl sparse (δ/2/8) (by positivity)
 let⟨η,hη,h⟩:=localizeUp sparse γ hγ 2 (by norm_num)
 refine⟨η,hη,fun K=>?_⟩
 let⟨N,hN⟩:=h K
 let⟨L,hL⟩:=g N
 refine⟨max 1 L,fun F T hn hs hd hp hsign ho=>?_⟩
 let⟨G,p,hg,he,hd',hs',hG⟩:=selUp hp hsign ho hd hs hδ
  ((leMaxL _ _).trans hn)
 rw[←he] at hn
 let⟨H,r,hh,ha,hb⟩:=hL G T p ((leMaxR _ _).trans hn) hs' hd' hG
 exact(hN H T p r hh.size.le (hh.toSubFam.sepd hs') hh.dns ha hb).sub
  ((Mks.of_sub hh.toSubFam).trans hg)
end
section
variable{F G:Fam}{T:Frm}{B p:ℝ}{w:E2}
def ProdControl(X Y:E2->ℝ)(a b:E2)(r:ℝ):Prop:=0<X a∧0<Y b∧Comp 6 (X a*Y b) r
lemma rootControl{x y d r:ℝ}(hx:0<x)(hy:0<y)
  (hr:0<=r)(hd:r^2<=d)(hd':d<=26*r^2)
  (hl:x*y<=|d|)(hu:|d|<=((4:ℕ)+(1:ℝ))*(x*y)):
  Comp 6 (Real.sqrt x*Real.sqrt y) r:=by
 rw[absOfNN ((sqNN _).trans hd)] at hl hu
 norm_num at hu
 constructor
 ·apply le_of_sq_le_sq _ (by positivity)
  rw[mul_pow,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]
  linarith
 ·apply le_of_sq_le_sq _ (by positivity)
  rw[mul_pow,mul_pow,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]
  linarith
lemma deficit{a b:E2}(ha:Hit T a w)(hb:Hit T b w)
  (hop:(T.carrier a).upper≠(T.carrier b).upper):
  |T.gap a b w|^2<=4-dist a b^2∧4-dist a b^2<=26*|T.gap a b w|^2:=by
 rw[gapOpp _ _ _ _ hop,sq_abs]
 exact ha.oppDeficit hb hop
lemma facGap(δ:ℝ) (hδ:0<δ):
  ∃η:ℝ,0<η∧∀(F:Fam) (T:Frm) (u v:E2->E2),
   0<F.pts.card->Dns F δ->F.clean->Pair F u v ->
   (∀w∈F.ctrs,Hit T (u w) w∧Hit T (v w) w ∧
    (T.carrier (u w)).upper≠(T.carrier (v w)).upper) ->
   ∃(G:Fam) (X Y:E2->ℝ),SubFam G F∧G.pts=F.pts∧Dns G η ∧
    ∀w∈G.ctrs,ProdControl X Y (u w) (v w) |T.gap (u w) (v w) w|:=by
 let⟨η,hη,h⟩:=pairFac 4 δ hδ
 refine⟨η,hη,fun F T u v hp hd hc hpair hall=>?_⟩
 have hn (w) (hw:w∈F.ctrs):0<4-dist (u w) (v w)^2:=by
  let⟨ha,hb,hop⟩:=hall w hw
  exact(sq_pos_of_pos (hpair.gapPos hc ha hb hw)).trans_le (deficit ha hb hop).1
 let⟨X,Y,S,hs,hd',hx⟩:=h _ hp F u v _ le_rfl hd rankDistGap (fun w hw=>by
  let⟨ha,hb,hne,h₁,h₂⟩:=hpair w hw
  exact⟨ha,hb,hne,h₁,h₂,(hn w hw).ne'⟩)
 refine⟨F.pick S hs,fun a=>Real.sqrt (X a),fun b=>Real.sqrt (Y b),F.pickSub S hs,rfl,
  hd',fun w hw=>?_⟩
 let⟨ha,hb,hop⟩:=hall w (hs hw)
 let⟨h₁,h₂,h₃,h₄⟩:=hx w hw
 let⟨h₅,h₆⟩:=deficit ha hb hop
 exact⟨Real.sqrt_pos.mpr h₁,Real.sqrt_pos.mpr h₂,
  rootControl h₁ h₂ (absNN _) h₅ h₆ h₃ h₄⟩
lemma compDiv{x y z C:ℝ}(h:Comp C (x*y) z)(hy:0<y):
  Comp C x (z*y⁻¹):=by
 rw[←div_eq_mul_inv]
 constructor
 ·rw[←mul_div_assoc,le_div_iff₀ hy]
  exact h.1
 ·rw[div_le_iff₀ hy,mul_assoc]
  exact h.2
structure Away(F:Fam) (T:Frm) (p B:ℝ):Prop extends Across F T p where
 ac:∀w∈F.ctrs,T.shiftSize p (F.b w)<=B*|T.gap (F.a w) (F.c w) w|
 bc:∀w∈F.ctrs,T.shiftSize p (F.b w)<=B*|T.gap (F.b w) (F.c w) w|
lemma Away.sub(h:Away F T p B)(hg:SubFam G F):Away G T p B:=by
 refine⟨h.toAcross.sub hg,?_,?_⟩
 ·rw[hg.a,hg.b,hg.c];exact fun w hw=>h.ac w (hg.ctrs hw)
 ·rw[hg.b,hg.c];exact fun w hw=>h.bc w (hg.ctrs hw)
section
variable(sparse:AddSparse)(δ:ℝ)
include sparse δ
lemma selComparable (hδ:0 < δ)
  (B:ℝ) (hB:2 <= B):
  ∃η:ℝ,0 < η ∧ ∀K:ℕ,∃N:ℕ,∀(F:Fam) (T:Frm) (p:ℝ),
   N <= F.pts.card ->F.sepd ->Dns F δ ->F.clean ->Away F T p B ->
   (∀w ∈ F.ctrs,|T.gap (F.a w) (F.c w) w| <= steepFar * T.shiftSize p (F.b w)) ->
   ∃(G:Fam) (r:ℝ),Sel F G η K∧0 < r ∧
    ∀w ∈ G.ctrs,Bin r (T.shiftSize p (F.b w)):=by
 let C:=max B steepFar
 have hc:2 <= C:=hB.trans (leMaxL _ _)
 let⟨γ,hγ,g⟩:=facGap δ hδ
 let⟨η,hη,h⟩:=selMiddle sparse γ hγ (6*C) (by linarith only[hc])
 refine⟨η,hη,fun K => ?_⟩
 let⟨N,hN⟩:=h K
 refine⟨max 1 N,fun F T p hn hs hd hcl hp hnear => ?_⟩
 let⟨G,X,Y,hg,he,hd',hprod⟩:=g F T F.a F.c ((leMaxL _ _).trans hn) hd hcl
  (pairAC F) (fun w hw=>⟨hp.patch.a w hw,hp.patch.c w hw,by
   rw[hp.first w hw,hp.third w hw];decide⟩)
 let d:=T.shiftSize p
 let Z:=fun c=>(Y c)⁻¹
 have hh (w) (hw:w ∈ G.ctrs):
   0 < X (G.a w)∧0 < d (G.b w)∧0 < Z (G.c w) ∧
    Comp (6*C) (X (G.a w)) (d (G.b w) * Z (G.c w)):=by
  rw[hg.a,hg.b,hg.c]
  have hw':=hg.ctrs hw
  have hu:=hp.pos hw'
  let⟨hx,hy,hxy⟩:=hprod w hw
  exact⟨hx,hu,inv_pos.mpr hy,
   compDiv (hxy.trans (⟨(hnear w hw').trans (mulLeR (leMaxR _ _) hu.le),
     (hp.ac w hw').trans (mulLeR (leMaxL _ _) (absNN _))⟩) (by norm_num) (by linarith only[hc])) hy⟩
 rw[←he] at hn
 let⟨H,r,hH,hr,hbin⟩:=hN G X d Z ((leMaxR _ _).trans hn)
  (hg.sepd hs) hd' hh
 rw[hg.b] at hbin
 exact⟨H,r,hH.compose hg,hr,hbin⟩
lemma selAwayScl (hδ:0 < δ)
  (B:ℝ) (hB:2 <= B):
  ∃η:ℝ,0 < η ∧ ∀K:ℕ,∃N:ℕ,∀(F:Fam) (T:Frm) (p:ℝ),
   N <= F.pts.card ->F.sepd ->Dns F δ ->F.clean ->Away F T p B ->
   ∃(G:Fam) (r:ℝ),Sel F G η K ∧ Crossed G T p r B:=by
 let⟨η,hη,h⟩:=selComparable sparse (δ/2) (by positivity) B hB
 let⟨γ,hγ,g⟩:=selSteep sparse (δ/2) (by positivity)
 refine⟨min η γ,lt_min hη hγ,fun K => ?_⟩
 let⟨N,hN⟩:=h K
 let⟨L,hL⟩:=g K
 refine⟨max N L,fun F T p hn hs hd hcl hp => ?_⟩
 let f:=T.shiftSize p
 let⟨G,hg,he,hd',hc⟩:=pickSide F (fun w => |T.gap (F.a w) (F.c w) w| <= steepFar * f (F.b w)) hd
 rw[←he] at hn
 have hex:∃H r,Sel G H (min η γ) K∧0 < r ∧
   ∀w ∈ H.ctrs,Bin r (f (G.b w)):=by
  rcases hc with hc | hc
  ·have hnear (w) (hw:w ∈ G.ctrs):
     |T.gap (G.a w) (G.c w) w| <= steepFar * f (G.b w):=by
    rw[hg.a,hg.b,hg.c]
    exact hc w hw
   let⟨H,r,hh,hr,hbin⟩:=hN G T p ((leMaxL _ _).trans hn)
    (hg.sepd hs) hd' (hg.clean hcl) (hp.sub hg) hnear
   exact⟨H,r,hh.weaken (min_le_left _ _),hr,hbin⟩
  ·have hfar (w) (hw:w ∈ G.ctrs):
     steepFar * f (G.b w) <= |T.gap (G.a w) (G.c w) w|:=by
    rw[hg.a,hg.b,hg.c]
    exact le_of_not_ge (hc w hw)
   let⟨H,r,hh,hr,hbin⟩:=hL G T p ((leMaxR _ _).trans hn)
    (hg.sepd hs) hd' (hp.sub hg).toSmallPair hfar
   exact⟨H,r,hh.weaken (min_le_right _ _),hr,hbin⟩
 let⟨H,r,hh,hr,hbin⟩:=hex
 have hx:=hp.sub (hh.compose hg).toSubFam
 rw[←hh.b] at hbin
 refine⟨H,r,hh.compose hg,hx.ang hr hB hbin hx.ac hx.bc hx.third,
  ⟨hx.first,hx.second,hx.third⟩,?_⟩
 exact fun w hw z hz=>(hbin z hz).1.trans (hx.across w hw z hz)
lemma localizeAway(hδ:0<δ)
  (B:ℝ)(hB:2<=B):
  ∃η:ℝ,0<η∧∀K:ℕ,∃N:ℕ,∀(F:Fam)(T:Frm)(p:ℝ),
   N<=F.pts.card->F.sepd->Dns F δ->F.clean->Away F T p B ->
   Localized F η K (spatialLoss B):=by
 obtain⟨γ,hγ,g⟩:=selAwayScl sparse δ hδ B hB
 obtain⟨η,hη,h⟩:∃η:ℝ,0<η∧∀K:ℕ,∃N:ℕ,∀(F:Fam)(T:Frm)(p R:ℝ), N<=F.pts.card->F.sepd->Dns F γ->Crossed F T p R B -> Localized F η K (spatialLoss B):=by
  obtain⟨γ,hγ,h⟩:=selFocus sparse γ hγ B (by linarith only[hB])
  obtain⟨η,hη,hh⟩:=selVisible sparse γ hγ _ (radialLossOne B)
  refine⟨η,hη,fun K=>?_⟩
  obtain⟨N,hN⟩:=hh K
  obtain⟨L,hL⟩:=h N
  refine⟨L,fun F T p R hn hs hd hc=>?_⟩
  obtain⟨G,o,hG,hf⟩:=hL F T p R hn hs hd hc
  obtain⟨H,s,hH,hs',hbin⟩:=hN G (radius T p R o) hG.size.le
   (hG.toSubFam.sepd hs) hG.dns hf.visible
  have hsub:=hH.toSubFam.trans hG.toSubFam
  exact⟨H,T,p,R,min s 1,Mks.of_sub hsub,hsub.sepd hs,hH.size,
   hH.dns,hf.normal hH.toSubFam hs' hbin⟩
 refine⟨η,hη,fun K=>?_⟩
 obtain⟨N,hN⟩:=h K
 obtain⟨L,hL⟩:=g N
 refine⟨L,fun F T p hn hs hd hc hp=>?_⟩
 obtain⟨G,r,hg,ha⟩:=hL F T p hn hs hd hc hp
 exact(hN G T p r hg.size.le (hg.toSubFam.sepd hs) hg.dns ha).sub
  (Mks.of_sub hg.toSubFam)
end
end
section
variable{F G:Fam}{T:Frm}{a b a₀ b₀ w:E2}{r D x:ℝ}
structure Witness(T:Frm)(a b:E2)(r:ℝ):Prop where
 opp:(T.carrier a).upper≠(T.carrier b).upper
 meet:∃w,Hit T a w∧Hit T b w∧|T.gap a b w|<=6*r
section
variable(h:Witness T a b r)
include h
lemma Witness.flip:Witness T b a r:=by
 obtain⟨w,ha,hb,hh⟩:=h.meet
 exact⟨Ne.symm h.opp,w,hb,ha,by rw[gapSwap,abs_neg];exact hh⟩
lemma Witness.first:|T.x a|<=99/100:=by
 obtain⟨_,ha,_⟩:=h.meet
 exact ha.horiz
lemma Witness.safe(hw:Win T w):(T.carrier a).Safe (T.x w):=by
 obtain⟨_,ha,_⟩:=h.meet
 exact ha.safe hw
lemma Witness.close (ha:(T.carrier a).Safe x)
  (hb:(T.carrier b).Safe x) (hx:|(T.carrier a).gap (T.carrier b) x|<=D*r):
  |T.atGr a x-T.atGr b x|<=grL*((6+D)*r)^2:=by
 let⟨w,hu,hv,hw⟩:=h.meet
 have he:=(Arc.sec (hu.safe hu.window) (hv.safe hv.window) ha hb).squeeze.2
 rw[hu.eval,hv.eval,sub_self,sub_zero] at he
 have hsum:|((T.carrier a).gap (T.carrier b) (T.x w) +
   (T.carrier a).gap (T.carrier b) x)/2|<=(6+D)*r:=by
  change |(T.gap a b w+(T.carrier a).gap (T.carrier b) x)/2|<=_
  rw[abs_div,absOfPos (by norm_num:(0:ℝ)<2)]
  linarith[hw,hx,abs_add_le (T.gap a b w) ((T.carrier a).gap (T.carrier b) x),
   absNN (T.gap a b w),absNN ((T.carrier a).gap (T.carrier b) x)]
 apply he.trans
 rw[sq,←mul_assoc]
 exact mul_le_mul (mulLeL hsum grLPos.le) (by
  rw[gapOpp _ _ _ _ h.opp] at hw
  rw[Arc.gapAbsOpp h.opp,Frm.carA,Frm.carA] at hx
  apply abs_le.mpr
  let⟨hl,hh⟩:=abs_le.mp hw
  let⟨hl',hh'⟩:=abs_le.mp hx
  constructor <;> linarith[hl,hh,hl',hh'])
  (absNN _) (mulNN grLPos.le ((absNN _).trans hsum))
end
lemma halfIns(ha:|T.x a|<=99/100)(hb:|T.x b|<=99/100):
  Ins (T.x a/2-T.x b/2):=by
 let⟨ha',ha⟩:=abs_le.mp ha
 let⟨hb',hb⟩:=abs_le.mp hb
 exact abs_le.mpr ⟨by linarith,by linarith⟩
def res(T:Frm)(a b:E2):=(T.carrier a).h-(T.carrier b).h+2*sag (T.x a/2-T.x b/2)
lemma touch(h:Witness T a b r)(ha:(T.carrier a).upper=true)
  (hb:(T.carrier b).upper=false):
  |res T a b|<=grL*(6*r)^2:=by
 let m:=(T.x a+T.x b)/2
 have hx:m-T.x a=-(T.x a/2-T.x b/2):=by unfold m;ring
 have hy:m-T.x b=T.x a/2-T.x b/2:=by unfold m;ring
 have hu:=halfIns h.first h.flip.first
 have hu':(T.carrier a).Safe m:=by
  unfold Arc.Safe
  rw[Frm.carA,hx]
  exact hu.neg
 have hv:(T.carrier b).Safe m:=by
  unfold Arc.Safe
  rw[Frm.carA,hy]
  exact hu
 have hh:=h.close hu' hv (by
  rw[Arc.gapAbsOpp h.opp,Frm.carA,Frm.carA,zero_mul,
   show 2*m-T.x a-T.x b=0 by unfold m;ring,abs_zero])
 rw[add_zero] at hh
 have hid:res T a b=T.atGr a m-T.atGr b m:=by
  simp only[res,Frm.atGr,Arc.eval,ha,hb,Bool.false_eq_true,if_false,if_true,
   Frm.carA,hx,hy,sagNeg]
  ring
 rw[hid]
 exact hh
lemma rectProd(h:Witness T a b r) (ha:Witness T a b₀ r)
  (hb:Witness T a₀ b r) (h₀:Witness T a₀ b₀ r)
  (hu:(T.carrier a).upper = true) (hv:(T.carrier b).upper = false)
  (hu₀:(T.carrier a₀).upper = true) (hv₀:(T.carrier b₀).upper = false):
  |T.x a - T.x a₀| * |T.x b - T.x b₀|<=10^7 * r^2:=by
 have hh:=(secSame (halfIns hb.first hb.flip.first)
  (halfIns h₀.first h₀.flip.first) (halfIns h.first h.flip.first)
  (halfIns ha.first ha.flip.first)).squeeze.1
 rw[←sub_div,←sub_div,abs_div,abs_div,absSubC (T.x b₀),absOfPos
  (by norm_num:(0:ℝ)<2)] at hh
 have hsum:|(sag (T.x a/2 - T.x b/2) - sag (T.x a/2 - T.x b₀/2)) -
   (sag (T.x a₀/2 - T.x b/2) - sag (T.x a₀/2 - T.x b₀/2))| <=
   2 * grL*(6 * r)^2:=by
  let⟨hl,hh⟩:=abs_le.mp (touch h hu hv)
  let⟨hla,hha⟩:=abs_le.mp (touch ha hu hv₀)
  let⟨hlb,hhb⟩:=abs_le.mp (touch hb hu₀ hv)
  let⟨hl₀,hh₀⟩:=abs_le.mp (touch h₀ hu₀ hv₀)
  unfold res at *
  exact abs_le.mpr ⟨by linarith[hl,hha,hhb,hl₀],by linarith[hh,hla,hlb,hh₀]⟩
 have hx:=hh.trans hsum
 unfold grL at hx
 linarith[hx,sqNN r]
def farFac:ℝ:=10^55
def nearFac:ℝ:=10^16
def tinyFac:ℝ:=1/10^9
lemma farFacTwo:2<=farFac:=by norm_num[farFac]
lemma tinyFacPos:0<tinyFac:=by norm_num[tinyFac]
def gapSize(F:Fam) (T:Frm) (w:E2):=|T.gap (F.a w) (F.b w) w|
structure Opp(F:Fam) (T:Frm):Prop where
 patch:Pch F T
 sgns:∃s:Bool,Sgns F T s (!s) true
 pos:∀w∈F.ctrs,0<gapSize F T w
 ac:∀w∈F.ctrs,farFac*gapSize F T w<=|T.gap (F.a w) (F.c w) w|
 bc:∀w∈F.ctrs,farFac*gapSize F T w<=|T.gap (F.b w) (F.c w) w|
lemma gapSizeSub(hg:SubFam G F)(T:Frm):gapSize G T=gapSize F T:=by
 unfold gapSize
 rw[hg.a,hg.b]
lemma gapSizeFlip(F:Fam) (T:Frm):gapSize F.flip T=gapSize F T:=by
 funext w
 change |T.gap (F.b w) (F.a w) w|=_
 rw[gapSwap,abs_neg]
 rfl
lemma Opp.sub(h:Opp F T)(hg:SubFam G F):Opp G T:=by
 obtain⟨s,hs⟩:=h.sgns
 refine⟨h.patch.sub hg,⟨s,hs.sub hg⟩,?_,?_,?_⟩
 ·rw[gapSizeSub hg];exact fun w hw=>h.pos w (hg.ctrs hw)
 ·rw[gapSizeSub hg,hg.a,hg.c];exact fun w hw=>h.ac w (hg.ctrs hw)
 ·rw[gapSizeSub hg,hg.b,hg.c];exact fun w hw=>h.bc w (hg.ctrs hw)
lemma Opp.flip(h:Opp F T):Opp F.flip T:=by
 obtain⟨s,hs⟩:=h.sgns
 refine⟨h.patch.flip,⟨!s,by rw[Bool.not_not];exact hs.flip⟩,?_,?_,?_⟩
 ·rw[gapSizeFlip];exact h.pos
 ·rw[gapSizeFlip];exact h.bc
 ·rw[gapSizeFlip];exact h.ac
lemma Opp.opp(h:Opp F T)(hw:w∈F.ctrs):
  (T.carrier (F.a w)).upper≠(T.carrier (F.b w)).upper:=by
 obtain⟨s,hs⟩:=h.sgns
 rw[hs.first w hw,hs.second w hw]
 cases s <;> decide
structure Anchored(F:Fam) (T:Frm) (a₀:E2):Prop extends Opp F T where
 same:∀w∈F.ctrs,(T.carrier a₀).upper=(T.carrier (F.a w)).upper
 touch:∀w∈F.ctrs,Witness T a₀ (F.b w) (gapSize F T w)
lemma Anchored.sub(h:Anchored F T a₀)(hg:SubFam G F):Anchored G T a₀:=by
 refine⟨h.toOpp.sub hg,?_,?_⟩
 ·rw[hg.a];exact fun w hw=>h.same w (hg.ctrs hw)
 ·rw[gapSizeSub hg,hg.b];exact fun w hw=>h.touch w (hg.ctrs hw)
def disp(T:Frm)(a₀ a:E2):ℝ:=|T.x a-T.x a₀|
structure References(F:Fam)(T:Frm)(a₀ b₀:E2):Prop where
 first:Anchored F T a₀
 second:Anchored F.flip T b₀
 product:∀w∈F.ctrs,disp T a₀ (F.a w)*disp T b₀ (F.b w) <=
  10^7*gapSize F T w^2
lemma References.sub(h:References F T a₀ b₀)(hg:SubFam G F):
  References G T a₀ b₀:=by
 refine⟨h.first.sub hg,h.second.sub hg.flip,?_⟩
 rw[gapSizeSub hg,hg.a,hg.b]
 exact fun w hw=>h.product w (hg.ctrs hw)
lemma References.flip(h:References F T a₀ b₀):References F.flip T b₀ a₀:=by
 refine⟨h.second,h.first,?_⟩
 rw[gapSizeFlip]
 intro w hw
 rw[mul_comm]
 exact h.product w hw
lemma ofEdge(h:Opp F T) (hs:Sgns F T true false true)
  (hw:w∈F.ctrs) (he:Edge F F.a F.b a b)
  (hd:4-dist a b^2<=4-dist (F.a w) (F.b w)^2):
  Witness T a b (gapSize F T w)∧(T.carrier a).upper=true ∧
   (T.carrier b).upper=false:=by
 obtain⟨i,hi,rfl,rfl⟩:=he
 refine⟨⟨h.opp hi,i,h.patch.a i hi,h.patch.b i hi,?_⟩,hs.first i hi,hs.second i hi⟩
 apply le_of_sq_le_sq _ (mulNN (by norm_num) (h.pos w hw).le)
 unfold gapSize
 linarith[((deficit (h.patch.a i hi) (h.patch.b i hi) (h.opp hi)).1),hd,((deficit (h.patch.a w hw) (h.patch.b w hw) (h.opp hw)).2),sqNN |T.gap (F.a w) (F.b w) w|]
lemma selReferences{δ:ℝ} (h:Opp F T) (hs:Sgns F T true false true)
  (hδ:0<δ) (hp:0<F.pts.card) (hd:Dns F δ):
  ∃G a₀ b₀,SubFam G F∧G.pts=F.pts∧Dns G ((δ/4)^4/32) ∧
   References G T a₀ b₀:=by
 obtain⟨a₀,b₀,S,hS,hd',hrec⟩:=selRect (pairAB F) (fun a b=>4-dist a b^2)
  hδ hp hd
 let G:=F.pick S hS
 have hg:=F.pickSub S hS
 have hx (w) (hw:w∈G.ctrs):=
  ofEdge h hs (hS hw) (hrec w hw).second (hrec w hw).hs
 have hy (w) (hw:w∈G.ctrs):=
  ofEdge h hs (hS hw) (hrec w hw).first (hrec w hw).hf
 refine⟨G,a₀,b₀,hg,rfl,hd',⟨h.sub hg,?_,?_⟩,⟨(h.sub hg).flip,?_,?_⟩,?_⟩
 ·exact fun w hw=>(hx w hw).2.1.trans (hs.first w (hS hw)).symm
 ·exact fun w hw=>(hx w hw).1
 ·exact fun w hw=>(hy w hw).2.2.trans (hs.second w (hS hw)).symm
 ·rw[gapSizeFlip]
  exact fun w hw=>(hy w hw).1.flip
 ·intro w hw
  have hu:=ofEdge h hs (hS hw) (hrec w hw).target le_rfl
  have hv:=ofEdge h hs (hS hw) (hrec w hw).opposite (hrec w hw).ho
  exact rectProd hu.1 (hy w hw).1 (hx w hw).1 hv.1 hu.2.1 hu.2.2 hv.2.1 hv.2.2
end
section
variable{F G:Fam}{T:Frm}{a₀ w:E2}{δ:ℝ}{ξ:E2->ℝ}
structure Close(F:Fam)(T:Frm)(a₀:E2):Prop extends Anchored F T a₀ where
 near:∀w∈F.ctrs,disp T a₀ (F.a w)<=nearFac*gapSize F T w
lemma Close.sub(h:Close F T a₀)(hg:SubFam G F):Close G T a₀:=by
 refine⟨h.toAnchored.sub hg,?_⟩
 rw[gapSizeSub hg,hg.a];exact fun w hw=>h.near w (hg.ctrs hw)
lemma Close.err(h:Close F T a₀) (hw:w∈F.ctrs):
  |T.atGr a₀ (T.x w)-T.y w|<=10^37*gapSize F T w^2:=by
 have ht:=h.touch w hw
 have hn:=h.near w hw
 unfold disp at hn
 rw[absSubC,←gapChange T _ _ (F.b w) w (h.same w hw)] at hn
 have hg:|T.gap a₀ (F.b w) w|<=(1+nearFac)*gapSize F T w:=by
  have hh:=abs_sub_le (T.gap a₀ (F.b w) w) (T.gap (F.a w) (F.b w) w) 0
  simp at hh
  unfold gapSize at *
  linarith
 have he:=ht.close (ht.safe (h.patch.window hw)) (ht.flip.safe (h.patch.window hw)) hg
 rw[show T.atGr (F.b w) (T.x w)=T.y w from(h.patch.b w hw).eval] at he
 apply he.trans
 rw[mul_pow,←mul_assoc]
 exact mulLeR (by norm_num[grL,nearFac]) (sqNN _)
def Proxy(F:Fam)(T:Frm)(ξ:E2->ℝ):Prop:=∀w∈F.ctrs,|ξ (F.c w)-T.x w|<=gapSize F T w/10
lemma Proxy.sub(h:Proxy F T ξ)(hg:SubFam G F):Proxy G T ξ:=by
 unfold Proxy
 rw[gapSizeSub hg,hg.c]
 exact fun w hw=>h w (hg.ctrs hw)
lemma selProxy(h:Close F T a₀)(hd:Dns F δ):
  ∃G ξ,SubFam G F∧G.pts=F.pts∧Dns G (δ/2)∧Proxy G T ξ:=by
 choose! k hk using fun (w:E2)(hw:w∈F.ctrs)=>(show ∃k:Fin 2,|candidate F T a₀ (F.c w) k-T.x w|<=gapSize F T w/10 from by
  obtain⟨k,_,hk⟩:=candidateBd F T a₀ (F.c w)
   (fun _ hz=>(h.touch w hw).safe (h.patch.window hz))
   (fun _ hz=>(h.patch.c w hw).safe (h.patch.window hz)) hw
  rw[show T.atGr (F.c w) (T.x w)=T.y w from(h.patch.c w hw).eval] at hk
  have hn:=h.near w hw
  unfold disp at hn
  rw[←gapChange T _ _ (F.c w) w (h.same w hw).symm] at hn
  have hl:10^50*gapSize F T w<=|T.gap a₀ (F.c w) w|:=by
   have hh:=abs_sub_le (T.gap (F.a w) (F.c w) w) (T.gap a₀ (F.c w) w) 0
   simp only[sub_zero] at hh
   have hf:=h.ac w hw
   unfold nearFac at hn
   unfold farFac at hf
   linarith only[hh,hn,hf,h.pos w hw]
  refine⟨k,?_⟩
  apply le_of_mul_le_mul_left _ (h.pos w hw)
  have he:=(mulLeR hl (absNN _)).trans hk
  linarith only[he,h.err hw,sqNN (gapSize F T w)])
 obtain⟨G,j,hg,he,hd',hc⟩:=colors F k hd
 refine⟨G,fun c=>candidate F T a₀ c j,hg,he,by simpa using hd',?_⟩
 unfold Proxy
 rw[gapSizeSub hg,hg.c]
 intro w hw
 rw[←hc w hw]
 exact hk w (hg.ctrs hw)
def proxyParam(T:Frm)(a₀:E2)(ξ:E2->ℝ)(c:E2):=2*ξ c-T.x a₀
structure Thin(F:Fam)(T:Frm)(a₀:E2):Prop extends Anchored F T a₀ where
 tiny:∀w∈F.ctrs,disp T a₀ (F.a w)<=tinyFac*gapSize F T w
lemma Thin.sub(h:Thin F T a₀)(hg:SubFam G F):Thin G T a₀:=by
 refine⟨h.toAnchored.sub hg,?_⟩
 rw[gapSizeSub hg,hg.a];exact fun w hw=>h.tiny w (hg.ctrs hw)
lemma Thin.close(h:Thin F T a₀):Close F T a₀:=
 ⟨h.toAnchored,fun w hw=>(h.tiny w hw).trans (mulLeR
  (by norm_num[tinyFac,nearFac]) (h.pos w hw).le)⟩
lemma Thin.compare(h:Thin F T a₀)(hξ:Proxy F T ξ)(hw:w∈F.ctrs):
  Comp 2 |T.x (F.b w)-proxyParam T a₀ ξ (F.c w)| (gapSize F T w):=by
 have hn:=h.tiny w hw
 unfold tinyFac at hn
 obtain⟨hl,hu⟩:=abs_le.mp ((show |(|T.x (F.b w)-proxyParam T a₀ ξ (F.c w)|)-gapSize F T w| <= gapSize F T w/5+disp T a₀ (F.a w) from by
  let t:=T.x (F.b w)
  let d:=proxyParam T a₀ ξ (F.c w)
  let q:=2*T.x w-T.x (F.a w)-T.x (F.b w)
  have he:gapSize F T w=|q|:=gapOpp _ _ _ _ (h.toOpp.opp hw)
  change |(|t-d|)-gapSize F T w|<=_
  rw[absSubC t d,he]
  apply(abs_abs_sub_abs_le_abs_sub _ _).trans
  have hh:d-t-q=2*(ξ (F.c w)-T.x w)+(T.x (F.a w)-T.x a₀):=by
   unfold d t q proxyParam
   ring
  rw[hh]
  apply(abs_add_le _ _).trans
  rw[abs_mul,absOfPos (by norm_num:(0:ℝ)<2),←he]
  unfold disp
  linarith only[hξ w hw]))
 constructor <;> linarith only[hl,hu,hn,h.pos w hw]
lemma facProxy(δ:ℝ) (hδ:0<δ):
  ∃η:ℝ,0<η∧∀(F:Fam) (T:Frm) (a₀:E2) (ξ:E2->ℝ),
   0<F.pts.card->Dns F δ->Thin F T a₀->Proxy F T ξ ->
   ∃(G:Fam) (S U:E2->ℝ),SubFam G F∧G.pts=F.pts∧Dns G η ∧
    ∀w∈G.ctrs,ProdControl S U (F.b w) (F.c w) (gapSize F T w):=by
 obtain⟨η,hη,h⟩:=pairFac 2 δ hδ
 refine⟨η,hη,fun F T a₀ ξ hp hd ht hξ=>?_⟩
 let q:=proxyParam T a₀ ξ
 have hn (w) (hw:w∈F.ctrs):T.x (F.b w)-q (F.c w)≠0:=by
  apply abs_pos.mp
  linarith only[(ht.compare hξ hw).2,ht.pos w hw]
 obtain⟨S,U,R,hs,hd',hx⟩:=h _ hp F F.b F.c _ le_rfl hd ((show RankAtMost 2 (fun a b=>T.x a-q b) from by
  refine⟨fun a=>![T.x a,1],fun b=>![1,-q b],fun a b=>?_⟩
  simp[Fin.sum_univ_two,sub_eq_add_neg]))
  (fun w hw=>by
   obtain⟨ha,hb,hne,h₁,h₂⟩:=pairBC F w hw
   exact⟨ha,hb,hne,h₁,h₂,hn w hw⟩)
 refine⟨F.pick R hs,S,U,F.pickSub R hs,rfl,hd',fun w hw=>?_⟩
 obtain⟨h₁,h₂,h₃,h₄⟩:=hx w hw
 norm_num at h₄
 have hcomp:=ht.compare hξ (hs hw)
 unfold q at h₃ h₄
 refine⟨h₁,h₂,?_,?_⟩
 ·exact(h₃.trans hcomp.1).trans
   (mulLeR (by norm_num) (ht.pos w (hs hw)).le)
 ·linarith only[hcomp.2,h₄]
end
section
variable{F G:Fam}{T:Frm}{a₀ w:E2}{δ:ℝ}
lemma prodRatio{X Y S U:E2->ℝ} {a b c:E2} {r:ℝ}
  (h₁:ProdControl X Y a b r) (h₂:ProdControl S U b c r):
  0<U c∧0<X a∧0<Y b/S b∧Comp 36 (U c) (X a*(Y b/S b)):=by
 obtain⟨hx,hy,hxy⟩:=h₁
 obtain⟨hs,hu,hsu⟩:=h₂
 have hc:Comp 36 (U c*S b) (X a*Y b):=by
  rw[mul_comm (U c),show(36:ℝ)=6*6 by norm_num]
  exact hsu.trans (⟨hxy.2,hxy.1⟩) (by norm_num) (by norm_num)
 refine⟨hu,hx,div_pos hy hs,?_⟩
 rw[div_eq_mul_inv,←mul_assoc]
 exact compDiv hc hs
def RowScl(F:Fam)(T:Frm)(d:E2->ℝ):Prop:=∀w∈F.ctrs,(1/6)*d (F.b w)<=gapSize F T w∧gapSize F T w<=12*d (F.b w)
lemma sclOfBin{X Y:E2->ℝ}{a b:E2}{x r:ℝ}
  (h:ProdControl X Y a b r)(hb:Bin x (X a)):
  (1/6)*(x*Y b)<=r∧r<=12*(x*Y b):=by
 obtain⟨_,hy,hl,hu⟩:=h
 constructor
 ·linarith[mulLeR hb.1 hy.le,hl]
 ·linarith[mulLeR hb.2.le hy.le,hu]
lemma Thin.rowGeom{d:E2->ℝ} (h:Thin F T a₀) (hs:RowScl F T d):
  RowGeom F T d (1/6) 12:=by
 have hp (w) (hw:w∈F.ctrs):0<d (F.b w):=by
  linarith[h.pos w hw,(hs w hw).2]
 refine⟨h.patch,hp,fun i hi t ht=>(h.same i hi).symm.trans (h.same t ht),hs,?_,?_⟩
 ·intro w hw
  apply le_trans _ (h.ac w hw)
  apply le_trans _ (mulLeL (hs w hw).1 (by norm_num[farFac]))
  rw[←mul_assoc]
  exact mulLeR
   (by norm_num[rowFar,rowTol,grL,farFac,min_def]) (hp w hw).le
 ·intro i hi t ht hb
  have hu:=(h.tiny i hi).trans (mulLeL (hs i hi).2 tinyFacPos.le)
  rw[hb] at hu
  apply(abs_sub_le _ (T.x a₀) _).trans
  rw[absSubC (T.x a₀)]
  apply(add_le_add hu ((h.tiny t ht).trans (mulLeL (hs t ht).2 tinyFacPos.le))).trans
  rw[←mul_assoc,←add_mul]
  exact mulLeR
   (by norm_num[rowWd,rowTol,grL,tinyFac,min_def]) (hp t ht).le
structure ComGap(F:Fam)(T:Frm)(R:ℝ):Prop where
 pos:0<R
 low:∀w∈F.ctrs,R<=gapSize F T w
 high:∀w∈F.ctrs,gapSize F T w<=10^26*R
lemma ComGap.sub{R:ℝ}(h:ComGap F T R)(hg:SubFam G F):
  ComGap G T R:=by
 refine⟨h.pos,?_,?_⟩
 ·rw[gapSizeSub hg];exact fun w hw=>h.low w (hg.ctrs hw)
 ·rw[gapSizeSub hg];exact fun w hw=>h.high w (hg.ctrs hw)
lemma selThinScl(sparse:AddSparse) (δ:ℝ) (hδ:0<δ):
  ∃η:ℝ,0<η∧∀K:ℕ,∃N:ℕ,∀(F:Fam) (T:Frm) (a₀:E2),
   N<=F.pts.card->F.sepd->Dns F δ->F.clean->Thin F T a₀ ->
   ∃(G:Fam) (R:ℝ),Sel F G η K∧Close G T a₀∧ComGap G T R:=by
 obtain⟨γ,hγ,g⟩:∃η:ℝ,0<η∧∀K:ℕ,∃N:ℕ,∀(F:Fam) (T:Frm) (a₀:E2), N<=F.pts.card->F.sepd->Dns F δ->F.clean->Thin F T a₀ -> ∃(G:Fam) (d:E2->ℝ),Sel F G η K∧RowScl G T d:=by
  obtain⟨γ,hγ,g⟩:=facGap (δ/2) (by positivity)
  obtain⟨τ,hτ,t⟩:=facProxy γ hγ
  obtain⟨η,hη,h⟩:=selMiddle sparse τ hτ 36 (by norm_num)
  refine⟨η,hη,fun K=>?_⟩
  obtain⟨N,hN⟩:=h K
  refine⟨max 1 N,fun F T a₀ hn hs hd hc ht=>?_⟩
  obtain⟨H,ξ,hh,he,hd',hξ⟩:=selProxy ht.close hd
  rw[←he] at hn
  have hH:=ht.sub hh
  obtain⟨G,X,Y,hg,he',hd'',hxy⟩:=g H T H.a H.b ((leMaxL _ _).trans hn) hd'
   (hh.clean hc) (pairAB H)
   (fun w hw=>⟨hH.patch.a w hw,hH.patch.b w hw,hH.opp hw⟩)
  rw[←he'] at hn
  obtain⟨P,S,U,hp,he'',hd''',hsu⟩:=t G T a₀ ξ ((leMaxL _ _).trans hn)
   hd'' (hH.sub hg) (hξ.sub hg)
  rw[←he''] at hn
  let Z:=fun b=>Y b/S b
  have hall (w) (hw:w∈P.ctrs):
    0<U (P.c w)∧0<X (P.a w)∧0<Z (P.b w) ∧
     Comp 36 (U (P.c w)) (X (P.a w)*Z (P.b w)):=by
   have hu:=hsu w hw
   rw[gapSizeSub hg,hg.b,hg.c] at hu
   rw[hp.c,hp.a,hp.b,hg.a,hg.b,hg.c]
   exact prodRatio (hxy w (hp.ctrs hw)) hu
  have hsub:=hp.trans (hg.trans hh)
  obtain⟨Q,x,hq,_,hbin⟩:=hN P.roll.roll U X Z ((leMaxR _ _).trans hn)
   (hsub.sepd hs).roll.roll hd''' hall
  have hx:Sel P Q.roll η K:=hq.roll
  refine⟨Q.roll,fun b=>x*Y b,hx.compose hsub,?_⟩
  have hsub':=hx.toSubFam.trans (hp.trans hg)
  unfold RowScl
  rw[gapSizeSub hsub',hsub'.b]
  intro w hw
  have hb:Bin x (X (P.a w)):=hbin w hw
  rw[hp.a,hg.a] at hb
  exact sclOfBin (hxy w (hp.ctrs (hx.ctrs hw))) hb
 obtain⟨η,hη,h⟩:=selGapScl sparse γ hγ (1/6) 12 (by norm_num) (by norm_num)
 refine⟨η,hη,fun K=>?_⟩
 obtain⟨N,hN⟩:=h K
 obtain⟨L,hL⟩:=g N
 refine⟨L,fun F T a₀ hn hs hd hc ht=>?_⟩
 obtain⟨G,d,hg,hx⟩:=hL F T a₀ hn hs hd hc ht
 have hG:=ht.sub hg.toSubFam
 obtain⟨H,r,hh,hr,hbin⟩:=hN G T d hg.size.le (hg.toSubFam.sepd hs)
  hg.dns (hG.rowGeom hx)
 refine⟨H,r/6,hh.compose hg.toSubFam,(hG.sub hh.toSubFam).close,by positivity,?_,?_⟩
 ·rw[gapSizeSub hh.toSubFam]
  intro w hw
  linarith only[(hbin w hw).1,(hx w (hh.ctrs hw)).1]
 ·rw[gapSizeSub hh.toSubFam]
  intro w hw
  linarith only[(hbin w hw).2,(hx w (hh.ctrs hw)).2,hr]
end
section
variable{F G:Fam}{T:Frm}{a₀ b₀ w:E2}{δ:ℝ}
structure Thick(F:Fam)(T:Frm)(a₀ b₀:E2):Prop extends References F T a₀ b₀ where
 lowerA:∀w∈F.ctrs,tinyFac*gapSize F T w<=disp T a₀ (F.a w)
 lowerB:∀w∈F.ctrs,tinyFac*gapSize F T w<=disp T b₀ (F.b w)
section
variable(h:Thick F T a₀ b₀)
include h
lemma Thick.flip:Thick F.flip T b₀ a₀:=by
 refine⟨h.toReferences.flip,?_,?_⟩
 ·rw[gapSizeFlip];exact h.lowerB
 ·rw[gapSizeFlip];exact h.lowerA
lemma Thick.close:Close F T a₀:=by
 refine⟨h.first,fun w hw=>?_⟩
 apply le_of_mul_le_mul_right _ (mul_pos tinyFacPos (h.first.pos w hw))
 apply ((mulLeL (h.lowerB w hw)
  (show 0<=disp T a₀ (F.a w) from absNN _)).trans (h.product w hw)).trans
 unfold tinyFac nearFac
 exact le_of_eq (by ring)
lemma Thick.compare (hw:w∈F.ctrs):
  0<disp T a₀ (F.a w)∧0<disp T b₀ (F.b w) ∧
  Comp (10^25) (disp T a₀ (F.a w)) (disp T b₀ (F.b w)):=by
 have hp:=mul_pos tinyFacPos (h.first.pos w hw)
 have hl:=h.lowerA w hw
 have hl':=h.lowerB w hw
 have hu':=h.flip.close.near w hw
 rw[gapSizeFlip] at hu'
 change disp T b₀ (F.b w)<=_ at hu'
 refine⟨hp.trans_le hl,hp.trans_le hl',?_,?_⟩
 ·exact (h.close.near w hw).trans ((show nearFac*gapSize F T w =
    10^25*(tinyFac*gapSize F T w) by unfold nearFac tinyFac;ring).le.trans
    (mulLeL hl' (by norm_num)))
 ·exact hu'.trans ((show nearFac*gapSize F T w =
    10^25*(tinyFac*gapSize F T w) by unfold nearFac tinyFac;ring).le.trans
    (mulLeL hl (by norm_num)))
end
lemma selThickScl(sparse:AddSparse) (δ:ℝ) (hδ:0<δ):
  ∃η:ℝ,0<η∧∀K:ℕ,∃N:ℕ,∀(F:Fam) (T:Frm) (a₀ b₀:E2),
   N<=F.pts.card->F.sepd->Dns F δ->Thick F T a₀ b₀ ->
   ∃(G:Fam) (R:ℝ),Sel F G η K∧Close G T a₀∧ComGap G T R:=by
 let⟨η,hη,h⟩:=selPair sparse δ hδ (10^25) (by norm_num)
 refine⟨η,hη,fun K=>?_⟩
 let⟨N,hN⟩:=h K
 refine⟨N,fun F T a₀ b₀ hn hs hd ht=>?_⟩
 let⟨G,r,hg,hr,hbin⟩:=hN F (disp T a₀) (disp T b₀)
  hn hs hd (fun _ hw=>ht.compare hw)
 refine⟨G,r/10^16,hg,ht.close.sub hg.toSubFam,by positivity,?_,?_⟩
 ·rw[gapSizeSub hg.toSubFam]
  intro w hw
  have hu:=ht.flip.close.near w (hg.ctrs hw)
  rw[gapSizeFlip] at hu
  change disp T b₀ (F.b w)<=_ at hu
  unfold nearFac at hu
  linarith[hu,(hbin w hw).1]
 ·rw[gapSizeSub hg.toSubFam]
  intro w hw
  have hl:=ht.lowerB w (hg.ctrs hw)
  unfold tinyFac at hl
  linarith[hl,(hbin w hw).2,hr]
lemma classify(h:References F T a₀ b₀)(hs:F.sepd)(hd:Dns F δ):
  ∃(G:Fam)(a:E2),Mks G F∧G.pts=F.pts∧G.sepd ∧
   Dns G (δ/4)∧(Thin G T a∨∃b,Thick G T a b):=by
 let A:=fun w=>disp T a₀ (F.a w)<=tinyFac*gapSize F T w
 let B:=fun w=>disp T b₀ (F.b w)<=tinyFac*gapSize F T w
 obtain⟨G,⟨i,j⟩,hg,he,hd',hc⟩:=colors F (fun w=>(decide (A w),decide (B w))) hd
 have hdG:Dns G (δ/4):=by norm_num at hd';exact hd'
 have ha (w)(hw:w∈G.ctrs):decide (A w)=i:=congrArg Prod.fst (hc w hw)
 have hb (w)(hw:w∈G.ctrs):decide (B w)=j:=congrArg Prod.snd (hc w hw)
 by_cases hi:i=true
 ·refine⟨G,a₀,Mks.of_sub hg,he,hg.sepd hs,hdG,Or.inl ⟨(h.sub hg).first,?_⟩⟩
  rw[gapSizeSub hg,hg.a]
  exact fun w hw=>of_decide_eq_true ((ha w hw).trans hi)
 by_cases hj:j=true
 ·refine⟨G.flip,b₀,(flipMks _).trans (Mks.of_sub hg),he,(hg.sepd hs).flip,
   hdG,Or.inl ⟨(h.sub hg).second,?_⟩⟩
  rw[gapSizeFlip,gapSizeSub hg,hg.flip.a]
  exact fun w hw=>of_decide_eq_true ((hb w hw).trans hj)
 refine⟨G,a₀,Mks.of_sub hg,he,hg.sepd hs,hdG,Or.inr ⟨b₀,h.sub hg,?_,?_⟩⟩
 ·rw[gapSizeSub hg,hg.a]
  exact fun w hw=>le_of_not_ge (fun hh=>hi ((ha w hw).symm.trans (decide_eq_true hh)))
 ·rw[gapSizeSub hg,hg.b]
  exact fun w hw=>le_of_not_ge (fun hh=>hj ((hb w hw).symm.trans (decide_eq_true hh)))
lemma selOppScl(sparse:AddSparse)(δ:ℝ)(hδ:0<δ):
  ∃η:ℝ,0<η∧∀K:ℕ,∃N:ℕ,∀(F:Fam)(T:Frm),
   N<=F.pts.card->F.sepd->Dns F δ->F.clean->Opp F T ->
   Sgns F T true false true ->
   ∃(G:Fam)(a₀:E2)(R:ℝ),Mks G F∧G.sepd∧K<G.pts.card ∧
    Dns G η∧Close G T a₀∧ComGap G T R:=by
 let d:=(δ/4)^4/32/4
 have hd:0<d:=by unfold d;positivity
 have⟨η,hη,h⟩:=selThinScl sparse d hd
 have⟨γ,hγ,g⟩:=selThickScl sparse d hd
 refine⟨min η γ,lt_min hη hγ,fun K=>?_⟩
 have⟨N,hN⟩:=h K
 have⟨L,hL⟩:=g K
 refine⟨max 1 (max N L),fun F T hn hs hD hcl ho hsign=>?_⟩
 have⟨G,a₀,b₀,hg,he,hd',hG⟩:=selReferences ho hsign hδ
  ((leMaxL _ _).trans hn) hD
 have⟨H,a,hh,he',hs',hd'',hc⟩:=classify hG (hg.sepd hs) hd'
 have hm:=hh.trans (Mks.of_sub hg)
 rw[←he,←he'] at hn
 have hn':=(leMaxR _ _).trans hn
 have hex:∃U R,Sel H U (min η γ) K∧Close U T a∧ComGap U T R:=by
  rcases hc with ht | ⟨b,ht⟩
  ·have⟨U,R,hu,h₁,h₂⟩:=hN H T a ((leMaxL _ _).trans hn') hs' hd''
    (hm.clean hcl) ht
   exact⟨U,R,hu.weaken (min_le_left _ _),h₁,h₂⟩
  ·have⟨U,R,hu,h₁,h₂⟩:=hL H T a b ((leMaxR _ _).trans hn') hs' hd'' ht
   exact⟨U,R,hu.weaken (min_le_right _ _),h₁,h₂⟩
 have⟨U,R,hu,h₁,h₂⟩:=hex
 exact⟨U,a,R,(Mks.of_sub hu.toSubFam).trans hm,hu.toSubFam.sepd hs',
  hu.size,hu.dns,h₁,h₂⟩
end
section
variable{F G:Fam}{T:Frm}{a₀ w z:E2}{δ R p:ℝ}{ξ:E2->ℝ}
lemma Close.refGap(h:Close F T a₀) (hw:w∈F.ctrs):
  |T.gap a₀ (F.b w) w|<=(1+nearFac)*gapSize F T w:=by
 have hn:=h.near w hw
 unfold disp at hn
 rw[absSubC,←gapChange T _ _ (F.b w) w (h.same w hw)] at hn
 have hh:=abs_sub_le (T.gap a₀ (F.b w) w) (T.gap (F.a w) (F.b w) w) 0
 simp at hh
 unfold gapSize at *
 linarith
lemma siteOscillation(h:Close F T a₀)(hr:ComGap F T R)
  (hξ:Proxy F T ξ)(hw:w∈F.ctrs)(hz:z∈F.ctrs)
  (he:F.b w=F.b z∨F.c w=F.c z):
  |T.x w/R-T.x z/R|<=10^43:=by
 rw[←sub_div,abs_div,absOfPos hr.pos,div_le_iff₀ hr.pos]
 rcases he with he | he
 ·have hb (w)(hw:w∈F.ctrs):
    |2*T.x w-T.x a₀-T.x (F.b w)|<=10^43*R:=by
   have hh:=(h.refGap hw).trans (mulLeL (hr.high w hw)
    (by norm_num[nearFac]))
   rw[gapOpp _ _ _ _ (h.touch w hw).opp,←mul_assoc] at hh
   exact hh.trans (mulLeR (by norm_num[nearFac]) hr.pos.le)
  have hu:=hb w hw
  rw[he] at hu
  let⟨hl,hh⟩:=abs_le.mp hu
  let⟨hl',hh'⟩:=abs_le.mp (hb z hz)
  exact abs_le.mpr ⟨by linarith[hl,hh'],by linarith[hl',hh]⟩
 ·have hu:=hξ w hw
  rw[he,absSubC] at hu
  apply(abs_sub_le _ (ξ (F.c z)) _).trans
  linarith[hu,hξ z hz,hr.high w hw,hr.high z hz,hr.pos]
def Span(F:Fam)(T:Frm)(R:ℝ):Prop:=∀w∈F.ctrs,∀z∈F.ctrs,|T.x z-T.x w|<=10^44*R
section
variable(h:Close F T a₀)(hr:ComGap F T R)
include h hr
lemma pickParam
  (hx:Span F T R)(hne:F.ctrs.Nonempty):
  ∃p,|p|<=99/100∧∀w∈F.ctrs,|T.tilt p a₀ w|<=10^45*R:=by
 let⟨i,hi⟩:=hne
 cases hu:(T.carrier a₀).upper
 ·refine⟨T.x (F.b i),(h.patch.b i hi).horiz,fun w hw=>?_⟩
  rw[T.loTilt _ _ _ hu]
  have hh:=h.refGap hi
  rw[gapOpp _ _ _ _ (h.touch i hi).opp] at hh
  unfold nearFac at hh
  let⟨hl,hh⟩:=abs_le.mp hh
  let⟨hl',hh'⟩:=abs_le.mp (hx i hi w hw)
  apply abs_le.mpr
  constructor <;> linarith only[hl,hh,hl',hh',hr.high i hi,hr.pos]
 ·refine⟨T.x a₀,(h.touch i hi).first,fun w _=>?_⟩
  rw[T.upTilt _ _ _ hu,sub_self,abs_zero]
  exact mulNN (by norm_num) hr.pos.le
lemma fstTilt
  (hw:w∈F.ctrs) (ht:|T.tilt p a₀ w|<=10^45*R):
  |T.tilt p (F.a w) w|<=10^46*R:=by
 have hn:=h.near w hw
 unfold disp nearFac at hn
 rw[←gapSame T _ _ w (h.same w hw).symm,T.gapTilt p] at hn
 have hh:=abs_sub_le (T.tilt p (F.a w) w) (T.tilt p a₀ w) 0
 simp[sub_zero] at hh
 linarith[hh,ht,hn,hr.high w hw,hr.pos]
lemma oppAng
  (hp:|p|<=99/100) (ht:∀w∈F.ctrs,|T.tilt p a₀ w|<=10^45*R):
  Ang F T p R (10^100):=by
 obtain⟨s,hs⟩:=h.sgns
 refine⟨h.patch,hp,hr.pos,by norm_num,?_,?_,?_,?_,?_,
  ⟨s,!s,true,hs,by cases s <;> simp⟩⟩
 ·intro w hw
  exact(fstTilt h hr hw (ht w hw)).trans (mulLeR (by norm_num) hr.pos.le)
 ·intro w hw
  have hu:=hr.high w hw
  unfold gapSize at hu
  rw[T.gapTilt p,absSubC] at hu
  have hh:=abs_sub_le (T.tilt p (F.b w) w) (T.tilt p (F.a w) w) 0
  simp[sub_zero] at hh
  linarith[hh,hu,fstTilt h hr hw (ht w hw),hr.pos]
 ·intro w hw
  exact(hr.low w hw).trans (le_mul_of_one_le_left (absNN _) (by norm_num))
 ·intro w hw
  have hf:=h.ac w hw
  unfold farFac at hf
  linarith[hr.low w hw,hf,hr.pos]
 ·intro w hw
  have hf:=h.bc w hw
  unfold farFac at hf
  linarith[hr.low w hw,hf,hr.pos]
lemma Close.normal
  (hx:Span F T R) (hne:F.ctrs.Nonempty):
  ∃p,Normal F T p R (min R 1) (2*(10^100)^2):=by
 obtain⟨p,hp,ht⟩:=pickParam h hr hx hne
 refine⟨p,normAtRad (oppAng h hr hp ht) hne ?_⟩
 intro w hw z hz
 exact⟨(hx w hw z hz).trans (mulLeR (by norm_num) hr.pos.le),
  (by
   have he:=(Arc.sec ((h.touch w hw).safe (h.patch.window hw))
    (refSafe hp (h.patch.window hw)) ((h.touch z hz).safe (h.patch.window hz))
    (refSafe hp (h.patch.window hz))).squeeze.2
   rw[Arc.evalRef,Arc.evalRef] at he
   let L:=fun w=>T.atGr a₀ (T.x w)-sag (T.x w-p)
   have hl:|L z-L w|<=grL*(10^45*R)*(10^44*R):=by
    have hm:|(T.tilt p a₀ w+T.tilt p a₀ z)/2|<=10^45*R:=by
     rw[abs_div,absOfPos (by norm_num:(0:ℝ)<2)]
     linarith only[ht w hw,ht z hz,abs_add_le (T.tilt p a₀ w) (T.tilt p a₀ z)]
    apply he.trans
    exact mul_le_mul (mulLeL hm grLPos.le) (hx w hw z hz)
     (absNN _) (mulNN grLPos.le (mulNN (by norm_num) hr.pos.le))
   have hh (w) (hw:w∈F.ctrs):|L w-T.level p w|<=10^37*(10^26*R)^2:=by
    unfold L Frm.level
    rw[subSubR]
    exact(h.err hw).trans (mulLeL
     (pow_le_pow_left₀ (h.pos w hw).le (hr.high w hw) 2) (by norm_num))
   apply(abs_sub_le _ (L z) _).trans
   apply(add_le_add (le_of_eq (absSubC _ _)) (abs_sub_le _ (L w) _)).trans
   unfold grL at hl
   linarith only[hl,hh w hw,hh z hz,sqNN R])⟩
end
lemma localizeOpp(sparse:AddSparse)(δ:ℝ)(hδ:0<δ):
  ∃η:ℝ,0<η∧∀K:ℕ,∃N:ℕ,∀(F:Fam)(T:Frm),
   N<=F.pts.card->F.sepd->Dns F δ->F.clean->Opp F T ->
   Sgns F T true false true->Localized F η K (2*(10^100)^2):=by
 obtain⟨γ,hγ,g⟩:=selOppScl sparse δ hδ
 obtain⟨η,hη,h⟩:∃η:ℝ,0 < η ∧ ∀K:ℕ,∃N:ℕ,∀(F:Fam) (T:Frm) (a₀:E2) (R:ℝ), N <= F.pts.card ->F.sepd ->Dns F γ ->Close F T a₀ ->ComGap F T R -> ∃(G:Fam),Sel F G η K ∧ Span G T R:=by
  obtain⟨η,hη,h⟩:=selBdd sparse (γ/2) (by positivity) (10^43) (by norm_num)
  refine⟨η,hη,fun K => ?_⟩
  obtain⟨N,hN⟩:=h K
  refine⟨N,fun F T a₀ R hn hs hd hc hr => ?_⟩
  obtain⟨G,ξ,hg,he,hd',hξ⟩:=selProxy hc hd
  rw[←he] at hn
  obtain⟨H,o,hh,hbin⟩:=hN G.roll (fun w => T.x w / R) hn (hg.sepd hs).roll hd'
   (fun _ hw _ hz he' => siteOscillation (hc.sub hg) (hr.sub hg) hξ hw hz he')
  refine⟨H.roll.roll,hh.roll.roll.compose hg,fun w hw z hz => ?_⟩
  have hu:|T.x z / R - T.x w / R|<=10^44:=by
   apply(abs_sub_le _ o _).trans
   rw[absSubC o]
   linarith only[hbin z hz,hbin w hw]
  rw[←sub_div,abs_div,absOfPos hr.pos,div_le_iff₀ hr.pos] at hu
  exact hu
 refine⟨η,hη,fun K=>?_⟩
 obtain⟨N,hN⟩:=h K
 obtain⟨L,hL⟩:=g N
 refine⟨L,fun F T hn hs hd hc ho hsign=>?_⟩
 obtain⟨G,a₀,R,hg,hs',hsize,hd',hG,hr⟩:=hL F T hn hs hd hc ho hsign
 obtain⟨H,hh,hx⟩:=hN G T a₀ R hsize.le hs' hd' hG hr
 have hn':=hh.dns.nonempty hη ((Nat.zero_le K).trans_lt hh.size)
 obtain⟨p,hp⟩:=(hG.sub hh.toSubFam).normal (hr.sub hh.toSubFam) hx hn'
 exact⟨H,T,p,R,min R 1,(Mks.of_sub hh.toSubFam).trans hg,
  hh.toSubFam.sepd hs',hh.size,hh.dns,hp⟩
end
section
variable{F G:Fam}{T:Frm}{δ p:ℝ}{w:E2}
def splitFac:=farFac+1
lemma splitFacTwo:2<=splitFac:=by
 unfold splitFac
 linarith[farFacTwo]
lemma oppOfSmall(hp:Pch F T) (hs:Sgns F T true false true)
  (hc:F.clean) (hh:∀w ∈ F.ctrs,
   splitFac * gapSize F T w <= |T.gap (F.a w) (F.c w) w|):Opp F T:=by
 refine⟨hp,⟨true,hs⟩,?_,?_,?_⟩
 ·exact fun w hw=>(pairAB F).gapPos hc (hp.a w hw) (hp.b w hw) hw
 ·intro w hw
  exact(mulLeR (by unfold splitFac;linarith:
   farFac <= splitFac) (absNN _)).trans (hh w hw)
 ·intro w hw
  have hu:=hh w hw
  rw[gapTriangle _ _ (F.b w) _ _] at hu
  have he:=hu.trans (abs_add_le _ _)
  unfold splitFac gapSize at he
  unfold gapSize
  linarith
lemma splitLo(h:Across F T p) (hc:F.clean) (hs:F.sepd)
  (hd:Dns F δ):
  ∃G,Mks G F ∧ G.pts = F.pts ∧ G.sepd ∧ Dns G (δ/4) ∧
   (Away G T p splitFac∨(Opp G T ∧ Sgns G T true false true)):=by
 let d:=T.shiftSize p
 let A:=fun w => d (F.b w) <= splitFac * |T.gap (F.a w) (F.c w) w|
 let B:=fun w => d (F.b w) <= splitFac * |T.gap (F.b w) (F.c w) w|
 obtain⟨G,⟨i,j⟩,hg,he,hd',hq⟩:=colors F (fun w=>(decide (A w),decide (B w))) hd
 have hdG:Dns G (δ/4):=by norm_num at hd';exact hd'
 have ha (w) (hw:w ∈ G.ctrs):decide (A w) = i:=congrArg Prod.fst (hq w hw)
 have hb (w) (hw:w ∈ G.ctrs):decide (B w) = j:=congrArg Prod.snd (hq w hw)
 have hG:=h.sub hg
 have hsign:Sgns G T true true false:=⟨hG.first,hG.second,hG.third⟩
 have hx (w) (hw:w ∈ G.ctrs):
   d (F.b w) <= |T.gap (F.a w) (F.b w) w|:=by
  have hw':=hg.ctrs hw
  rw[gapSame _ _ _ _ ((h.first w hw').trans (h.second w hw').symm)]
  exact h.across w hw' w hw'
 by_cases hi:i = true
 ·by_cases hj:j = true
  ·refine⟨G,Mks.of_sub hg,he,hg.sepd hs,hdG,Or.inl ⟨hG,?_,?_⟩⟩
   ·rw[hg.a,hg.b,hg.c]
    exact fun w hw => of_decide_eq_true ((ha w hw).trans hi)
   ·rw[hg.b,hg.c]
    exact fun w hw => of_decide_eq_true ((hb w hw).trans hj)
  ·have hm:=(rollMks G).trans (Mks.of_sub hg)
   refine⟨G.roll,hm,he,(hg.sepd hs).roll,hdG,Or.inr ⟨?_,hsign.roll⟩⟩
   apply oppOfSmall hG.patch.roll hsign.roll (hm.clean hc)
   intro w hw
   change splitFac * |T.gap (G.b w) (G.c w) w| <= |T.gap (G.b w) (G.a w) w|
   rw[hg.a,hg.b,hg.c,gapSwap _ (F.b w) (F.a w),abs_neg]
   exact(le_of_not_ge (fun hu => hj ((hb w hw).symm.trans (decide_eq_true hu)))).trans
    (hx w hw)
 ·have hm:=(flipMks G.roll.roll).trans ((rollMks G.roll).trans
   ((rollMks G).trans (Mks.of_sub hg)))
  refine⟨G.roll.roll.flip,hm,he,(hg.sepd hs).roll.roll.flip,hdG,
   Or.inr ⟨?_,hsign.roll.roll.flip⟩⟩
  apply oppOfSmall hG.patch.roll.roll.flip hsign.roll.roll.flip (hm.clean hc)
  intro w hw
  change splitFac * |T.gap (G.a w) (G.c w) w| <= |T.gap (G.a w) (G.b w) w|
  rw[hg.a,hg.b,hg.c]
  exact(le_of_not_ge (fun hu => hi ((ha w hw).symm.trans (decide_eq_true hu)))).trans
   (hx w hw)
def loLoss:ℝ:=max (spatialLoss splitFac) (2*(10^100)^2)
lemma localizeTwo(sparse:AddSparse) (δ:ℝ) (hδ:0<δ):
  ∃η:ℝ,0<η∧∀K:ℕ,∃N:ℕ,∀(F:Fam) (T:Frm),
   N<=F.pts.card->F.sepd->Dns F δ->F.clean->Pch F T ->
   Sgns F T true true false->Ord F T.x->Localized F η K loLoss:=by
 let⟨η,hη,h⟩:=localizeAway sparse (δ/2/4) (by positivity) _ splitFacTwo
 let⟨γ,hγ,g⟩:=localizeOpp sparse (δ/2/4) (by positivity)
 refine⟨min η γ,lt_min hη hγ,fun K=>?_⟩
 let⟨N,hN⟩:=h K
 let⟨L,hL⟩:=g K
 refine⟨max 1 (max N L),fun F T hn hs hd hc hp hsign ho=>?_⟩
 let⟨G,p,hg,he,hd',hs',ha⟩:=selAcross hp hsign ho hd hs hδ
  ((leMaxL _ _).trans hn)
 let⟨H,hh,he',hs'',hd'',hsplit⟩:=splitLo ha (hg.clean hc) hs' hd'
 rw[←he,←he'] at hn
 have hn':=(leMaxR _ _).trans hn
 have hm:=hh.trans hg
 rcases hsplit with hu | ⟨hu,hv⟩
 ·have hx:=hN H T p ((leMaxL _ _).trans hn') hs'' hd'' (hm.clean hc) hu
  exact(hx.weaken (min_le_left _ _) (leMaxL _ _)).sub hm
 ·have hx:=hL H T ((leMaxR _ _).trans hn') hs'' hd'' (hm.clean hc) hu hv
  exact(hx.weaken (min_le_right _ _) (leMaxR _ _)).sub hm
def normLoss:ℝ:=max (max 2 (regionSize 2)) loLoss
lemma normLossOne:1<=normLoss:=(show(1:ℝ)<=2 by norm_num).trans ((leMaxL _ _).trans (leMaxL _ _))
lemma normalization(sparse:AddSparse) (δ:ℝ) (hδ:0<δ):
  ∃η:ℝ,0<η∧∀K:ℕ,∃N:ℕ,∀F:Fam,
   N<=F.pts.card->Dns F δ->F.clean->Localized F η K normLoss:=by
 let⟨β,hβ,hb⟩:=selSep δ hδ
 let⟨σ,hσ,hs⟩:=selCh β hβ
 let⟨τ,hτ,ht⟩:=selOrder σ hσ
 let⟨η,hη,h⟩:=localizeThree sparse τ hτ
 let⟨γ,hγ,g⟩:=localizeTwo sparse τ hτ
 let⟨m,hm⟩:=exists_nat_gt (4/β)
 refine⟨min η γ,lt_min hη hγ,fun K=>?_⟩
 let⟨N,hN⟩:=h K
 let⟨L,hL⟩:=g K
 refine⟨max (max 1 m) (max N L),fun F hn hd hc=>?_⟩
 have hn':=(leMaxL _ _).trans hn
 have hp:=(leMaxL _ _).trans hn'
 have hu:4<=β*F.pts.card:=by
  rw[mul_comm,←div_le_iff₀ hβ]
  exact hm.le.trans (Nat.cast_le.mpr ((leMaxR _ _).trans hn'))
 let⟨G,hg,he,hd',hsep⟩:=hb F hp hd
 rw[←he] at hu
 let⟨H,T,s,hh,he',hs',hd'',hpatch,hsign⟩:=hs G hu hsep hd'
 rw[←he,←he'] at hp
 let⟨U,hu,he'',hD,ho⟩:=ht H T.x hp hd''
 rw[←he,←he',←he''] at hn
 have hsize:=(leMaxR _ _).trans hn
 have hm':=(Mks.of_sub hu).trans (hh.trans (Mks.of_sub hg))
 cases s
 ·have hx:=hL U T ((leMaxR _ _).trans hsize) (hu.sepd hs') hD (hm'.clean hc)
   (hpatch.sub hu) (hsign.sub hu) ho
  exact(hx.weaken (min_le_right _ _) (leMaxR _ _)).sub hm'
 ·have hx:=hN U T ((leMaxL _ _).trans hsize) (hu.sepd hs') hD
   (hpatch.sub hu) (hsign.sub hu) ho
  exact(hx.weaken (min_le_left _ _) (leMaxL _ _)).sub hm'
end
section
def reach(L:ℝ):ℝ:=1/(8*L)
def shrink(L:ℝ):ℝ:=reach L/8
def grBd(L:ℝ):ℝ:=100*L^2
def ratioSl(b s:ℝ):ℝ:=s/(b+s)
variable{L b s t x y u v:ℝ}
lemma reachPos(hl:1<=L):0<reach L:=by
 have hp:=zero_lt_one.trans_le hl
 unfold reach
 positivity
lemma reachLe(hl:1<=L):reach L<=1:=by
 have hp:=zero_lt_one.trans_le hl
 rw[reach,div_le_iff₀ (by positivity)]
 linarith
lemma shrinkPos(hl:1<=L):0<shrink L:=div_pos (reachPos hl) (by norm_num)
lemma shrinkLe(hl:1<=L):shrink L<=1:=by
 unfold shrink
 linarith[reachLe hl]
lemma grBdOne(hl:1<=L):1<=grBd L:=by
 unfold grBd
 nlinarith
lemma ratioSlSub(hs:0<b+s)(ht:0<b+t):
  ratioSl b t-ratioSl b s=b*(t-s)/((b+s)*(b+t)):=by
 unfold ratioSl
 field_simp
 ring
lemma ratioSlScl{D:ℝ} (hd:0<D):
  ratioSl (b/D) (s/D)=ratioSl b s:=by
 unfold ratioSl
 rw[←add_div,div_div_div_cancel_right₀ hd.ne']
structure Curve(L:ℝ) where
 b:ℝ
 Y:ℝ->ℝ
 d:ℝ->ℝ
 origin:ℝ
 one:1<=L
 coeff:0<=b∧b<=L
 smallX:|origin|<=shrink L
 smallY:|Y 0|<=shrink L
 lo:1<=b+d 0
 upper:|d 0|<=L
 deriv:∀u,|u|<=reach L ->HasDerivAt Y (d u) u
 lip:∀u v,|u|<=reach L->|v|<=reach L->|d v-d u|<=L*|v-u|
namespace Curve
variable(C:Curve L)
def X(u:ℝ):=C.origin+C.b*u+(C.Y u-C.Y 0)
def gradient(u:ℝ):=ratioSl C.b (C.d u)
lemma X_zero:C.X 0=C.origin:=by simp[X]
lemma XSub(u v:ℝ):C.X v-C.X u=C.b*(v-u)+(C.Y v-C.Y u):=by
 unfold X
 ring
lemma XDeriv(hu:|u|<=reach L):HasDerivAt C.X (C.b+C.d u) u:=by
 unfold X
 simpa[mul_one,Pi.add_def] using (((hasDerivAt_id' u).const_mul C.b).const_add C.origin).add ((C.deriv u hu).sub_const (C.Y 0))
include C in
lemma zero:|(0:ℝ)|<=reach L:=by rw[abs_zero];exact(reachPos C.one).le
section
variable(hu:|u|<=reach L)
include hu
lemma perturb:|C.d u-C.d 0|<=1/8:=by
 have hp:=zero_lt_one.trans_le C.one
 have he:=C.lip 0 u C.zero hu
 rw[sub_zero] at he
 apply he.trans
 apply(mulLeL hu hp.le).trans
 unfold reach
 field_simp
 exact le_rfl
lemma spd:1/2<=C.b+C.d u:=by linarith[C.lo,(abs_le.mp (C.perturb hu)).1]
lemma spdPos:0<C.b+C.d u:=
 lt_of_lt_of_le (by norm_num) (C.spd hu)
lemma dBd:|C.d u|<=2*L:=by
 have he:=abs_sub_le (C.d u) (C.d 0) 0
 simp[sub_zero] at he
 linarith[he,C.perturb hu,C.upper,C.one]
lemma gradientBd:|C.gradient u|<=4*L:=by
 unfold gradient ratioSl
 rw[abs_div,absOfPos (C.spdPos hu),div_le_iff₀ (C.spdPos hu)]
 linarith[C.dBd hu,mulLeL (C.spd hu) (zero_le_one.trans C.one)]
lemma gradientLip (hv:|v|<=reach L):
  |C.gradient v-C.gradient u|<=4*L^2*|v-u|:=by
 unfold gradient
 rw[ratioSlSub (C.spdPos hu) (C.spdPos hv),abs_div,
  absOfPos (mul_pos (C.spdPos hu) (C.spdPos hv)),abs_mul,absOfNN C.coeff.1,
  div_le_iff₀ (mul_pos (C.spdPos hu) (C.spdPos hv))]
 apply(mul_le_mul C.coeff.2 (C.lip u v hu hv) (absNN _) (zero_le_one.trans C.one)).trans
 linarith[mulLeL (mul_le_mul (C.spd hu) (C.spd hv) (by norm_num) (C.spdPos hu).le) (show 0<=4*L^2*|v-u| by positivity)]
end
lemma inRange{u v w h:ℝ}(hu:|u|<=h)(hv:|v|<=h)(hw:w∈Set.uIcc u v):
  |w|<=h∧|w-u|<=|v-u|:=by
 let⟨hl,hh⟩:=abs_le.mp hu
 let⟨hl',hh'⟩:=abs_le.mp hv
 rcases Set.mem_uIcc.mp hw with⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
 ·rw[absOfNN (sub_nonneg.mpr h₁),absOfNN (sub_nonneg.mpr (h₁.trans h₂))]
  exact⟨abs_le.mpr ⟨hl.trans h₁,h₂.trans hh'⟩,by linarith⟩
 ·rw[abs_of_nonpos (sub_nonpos.mpr h₂),abs_of_nonpos (sub_nonpos.mpr (h₁.trans h₂))]
  exact⟨abs_le.mpr ⟨hl'.trans h₁,h₂.trans hh⟩,by linarith⟩
section
variable(hu:|u|<=reach L)(hv:|v|<=reach L)
include hu hv
lemma sec:
  ∃t,|t|<=reach L∧|t-u|<=|v-u| ∧
   C.Y v-C.Y u=C.d t*(v-u)∧C.X v-C.X u=(C.b+C.d t)*(v-u):=by
 let⟨t,ht,he⟩:=mvt C.Y C.d u v (fun z hz=>C.deriv z (inRange hu hv hz).1)
 let⟨ht',hh⟩:=inRange hu hv ht
 exact⟨t,ht',hh,he,by rw[XSub,he,add_mul]⟩
lemma expand:
  |v-u|<=2*|C.X v-C.X u|:=by
 obtain⟨t,ht,_,_,he⟩:=C.sec hu hv
 rw[he,abs_mul,absOfPos (C.spdPos ht)]
 linarith[mulLeR (C.spd ht) (absNN (v-u))]
lemma monotone (hle:u<=v):
  (v-u)/2<=C.X v-C.X u:=by
 obtain⟨t,ht,_,_,he⟩:=C.sec hu hv
 rw[he]
 linarith[mulLeR (C.spd ht) (sub_nonneg.mpr hle)]
end
lemma exPreimage(hx:|x|<=1):
  ∃u,|u| <= reach L ∧ C.X u = shrink L * x:=by
 have hp:=(reachPos C.one).le
 have hu:|-reach L| <= reach L:=by rw[abs_neg,absOfNN hp]
 have hv:|reach L| <= reach L:=by rw[absOfNN hp]
 have hc:ContinuousOn C.X (Set.Icc (-(reach L)) (reach L)):=
  fun u hu=>(C.XDeriv (abs_le.mpr hu)).continuousAt.continuousWithinAt
 have hm:=C.monotone hu C.zero (neg_nonpos.mpr hp)
 have hn:=C.monotone C.zero hv hp
 rw[X_zero] at hm hn
 have hsmall:|shrink L * x| <= shrink L:=by
  rw[abs_mul,absOfPos (shrinkPos C.one)]
  exact mul_le_of_le_one_right (shrinkPos C.one).le hx
 obtain⟨hl,hh⟩:=abs_le.mp hsmall
 obtain⟨hl',hh'⟩:=abs_le.mp C.smallX
 have hx':shrink L * x ∈ Set.Icc (C.X (-reach L)) (C.X (reach L)):=by
  unfold shrink at *
  exact⟨by linarith,by linarith⟩
 obtain⟨u,hu',he⟩:=intermediate_value_Icc (neg_le_self hp) hc hx'
 exact⟨u,abs_le.mpr hu',he⟩
def param(x:ℝ):ℝ:=if hx:|x|<=1 then (C.exPreimage hx).choose else 0
def graph(x:ℝ):ℝ:=C.Y (C.param x)/shrink L
def tan(x:ℝ):ℝ:=C.gradient (C.param x)
section
variable(hx:|x|<=1)
include hx
lemma paramSpec:
  |C.param x|<=reach L∧C.X (C.param x)=shrink L*x:=by
 rw[param,dif_pos hx]
 exact(C.exPreimage hx).choose_spec
lemma paramEq(hu:|u|<=reach L)
  (he:C.X u=shrink L*x):C.param x=u:=by
 obtain⟨hb,hq⟩:=C.paramSpec hx
 have hh:=C.expand hu hb
 rw[he,hq,sub_self,abs_zero,mul_zero] at hh
 exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)
lemma grHt:|C.graph x|<=grBd L:=by
 have ht:=(C.paramSpec hx).1
 obtain⟨u,hu,_,he,_⟩:=C.sec C.zero ht
 have hh:=abs_sub_le (C.Y (C.param x)) (C.Y 0) 0
 rw[he,sub_zero,sub_zero,sub_zero,abs_mul] at hh
 have hp:=zero_le_one.trans C.one
 have hl:16*L+1<=grBd L:=by
  unfold grBd
  nlinarith[C.one]
 rw[graph,abs_div,absOfPos (shrinkPos C.one),div_le_iff₀ (shrinkPos C.one)]
 apply le_trans _ (mulLeR hl (shrinkPos C.one).le)
 have ho:=C.smallY
 unfold shrink at *
 linarith[hh,(mul_le_mul (C.dBd hu) ht (absNN _) (by positivity)),ho]
lemma tanBd:|C.tan x|<=grBd L:=by
 apply(C.gradientBd (C.paramSpec hx).1).trans
 unfold grBd
 nlinarith[C.one]
lemma gradientLipAux (hy:|y|<=1)
  (hu:|u|<=reach L) (hh:|u-C.param x|<=|C.param y-C.param x|):
  |C.gradient u-C.tan x|<=grBd L*|y-x|:=by
 apply(C.gradientLip (C.paramSpec hx).1 hu).trans
 apply(mulLeL (hh.trans ((show |C.param y-C.param x|<=2*|y-x| from by
  obtain⟨hx',he⟩:=C.paramSpec hx
  obtain⟨hy',he'⟩:=C.paramSpec hy
  have hh:=C.expand hx' hy'
  rw[he,he',←mul_sub,abs_mul,absOfPos (shrinkPos C.one)] at hh
  exact hh.trans (mulLeL
   (mul_le_of_le_one_left (absNN _) (shrinkLe C.one)) (by norm_num))))) (by positivity)).trans
 unfold grBd
 linarith only[mulNN (sqNN L) (absNN (y-x))]
lemma tanLip(hy:|y|<=1):|C.tan y-C.tan x|<=grBd L*|y-x|:=C.gradientLipAux hx hy (C.paramSpec hy).1 le_rfl
lemma taylor (hy:|y|<=1):
  |C.graph y-C.graph x-C.tan x*(y-x)|<=grBd L*(y-x)^2:=by
 have⟨hx',he⟩:=C.paramSpec hx
 have⟨hy',he'⟩:=C.paramSpec hy
 have⟨u,hu,hh,hv,hw⟩:=C.sec hx' hy'
 rw[he,he',←mul_sub] at hw
 have heq:C.graph y-C.graph x=C.gradient u*(y-x):=by
  unfold graph gradient ratioSl
  rw[←sub_div,div_eq_iff (shrinkPos C.one).ne',hv]
  have hp:=C.spdPos hu
  field_simp
  linear_combination -(C.d u)*hw
 rw[heq,←sub_mul,abs_mul,←sq_abs (y-x),sq,←mul_assoc]
 exact mulLeR (C.gradientLipAux hx hy hu hh) (absNN _)
end
end Curve
end
section
variable{x y z p R S M D:ℝ}{a w:E2}{T:Frm}
def bendDeriv(x:ℝ):ℝ:=3*x/Real.sqrt (1-x^2)^5
lemma bend_deriv(hx:Ins x):HasDerivAt bend (bendDeriv x) x:=by
 have hp:=hx.sqrt_pos
 unfold bend bendDeriv
 simp[one_div]
 convert! ((((((hasDerivAt_id' x).fun_pow 2).const_sub 1).sqrt hx.rad.ne').fun_pow 3).inv (by positivity)) using 1
 norm_num
 field_simp
lemma bendDerivBd(hx:Ins x):|bendDeriv x|<=10^8:=by
 have hl:=pow_le_pow_left₀ (by norm_num:(0:ℝ)<=1/20) hx.vertical 5
 have hp:=hx.sqrt_pos
 unfold bendDeriv
 rw[abs_div,absOfPos (by positivity:0<Real.sqrt (1-x^2)^5),div_le_iff₀ (by positivity),
  abs_mul,absOfPos (by norm_num:(0:ℝ)<3)]
 unfold Ins at hx
 linarith
lemma bendLipschitz(hx:Ins x) (hy:Ins y):
  |bend y-bend x|<=10^8*|y-x|:=by
 obtain⟨z,hz,he⟩:=mvt bend bendDeriv x y
  (fun z hz=>bend_deriv (hx.between hy hz))
 rw[he,abs_mul]
 exact mulLeR (bendDerivBd (hx.between hy hz)) (absNN _)
namespace Arc
def slDiff(g:Arc)(p x:ℝ):=slp (g.ax x)-slp (x-p)
variable{g:Arc}
lemma upSlDiff(hg:g.upper = true) (h₁:g.Safe x) (h₂:g.Safe y)
  (h₃:(ref p).Safe x) (h₄:(ref p).Safe y):
  |g.slDiff p y - g.slDiff p x|<=10^8 * |p - g.a| * |y-x|:=by
 let f:=fun t => slp (t - g.a) - slp (t - p)
 let d:=fun t => bend (t - g.a) - bend (t - p)
 have he (z) (hz:z ∈ Set.uIcc x y):HasDerivAt f (d z) z:=
  ((slDeriv (Ins.arg h₁ h₂ hz)).comp_sub_const z g.a).sub
   ((slDeriv (Ins.arg h₃ h₄ hz)).comp_sub_const z p)
 obtain⟨z,hz,hh⟩:=mvt f d x y he
 have hb:=bendLipschitz (Ins.arg h₃ h₄ hz) (Ins.arg h₁ h₂ hz)
 change |d z|<=10^8 * |z - g.a-(z - p)| at hb
 rw[show z - g.a-(z - p) = p - g.a by ring] at hb
 simp only[slDiff,ax,hg,if_true]
 change |f y - f x| <= _
 rw[hh,abs_mul]
 exact mulLeR hb (absNN _)
lemma axChange(g:Arc)(x y:ℝ):|g.ax y-g.ax x|=|y-x|:=by
 unfold ax
 split
 ·rw[subSubR]
 ·rw[show g.a-y-(g.a-x)=x-y by ring,absSubC]
lemma allSlDiff(h₁:g.Safe x) (h₂:g.Safe y)
  (h₃:(ref p).Safe x) (h₄:(ref p).Safe y):
  |g.slDiff p y-g.slDiff p x|<=2*grL*|y-x|:=by
 have ha:=(slGap (safeAx h₂) (safeAx h₁)).absBds.2
 have hb:=(slGap (safeAx h₄) (safeAx h₃)).absBds.2
 rw[axChange] at ha hb
 rw[axRef,axRef] at hb
 unfold slDiff
 rw[show slp (g.ax y)-slp (y-p)-(slp (g.ax x)-slp (x-p)) =
   (slp (g.ax y)-slp (g.ax x))-(slp (y-p)-slp (x-p)) by ring]
 apply(abs_sub _ _).trans
 linarith
end Arc
def spdLim(M:ℝ):=10^8*M
def shear(M:ℝ):=4*grL*M
section
variable(hm:1<=M)
include hm
lemma spdLimLarge:1000<=spdLim M:=by
 unfold spdLim
 linarith
lemma spdLimOne:1<=spdLim M:=by linarith[spdLimLarge hm]
lemma shearFour:4<=shear M:=by
 unfold shear grL
 linarith
lemma shearPos:0<shear M:=by linarith[shearFour hm]
lemma shearLe:shear M<=spdLim M:=by
 unfold shear spdLim grL
 linarith
end
def stretch(T:Frm)(p R:ℝ)(a w:E2):ℝ:=max R |T.tilt p a w|/R
lemma stretchOne(T:Frm)(p:ℝ)(hr:0<R)(a w:E2):
  1<=stretch T p R a w:=by
 rw[stretch,le_div_iff₀ hr,one_mul]
 exact leMaxL _ _
lemma stretchPos(T:Frm)(p:ℝ)(hr:0<R)(a w:E2):0<stretch T p R a w:=zero_lt_one.trans_le (stretchOne T p hr a w)
lemma stretchEq(T:Frm)(p:ℝ)(hr:0<R)(a w:E2):R*stretch T p R a w=max R |T.tilt p a w|:=mul_div_cancel₀ _ hr.ne'
lemma paramSafe(hp:|p|<=99/100)(hx:|x|<=1/200):(Arc.ref p).Safe x:=(abs_sub x p).trans (by linarith[hp,hx])
lemma sclSlLip(ha:Hit T a w)(hp:|p|<=99/100)
  (hr:0 < R)(hs:0 < S)(hs':S<=1)(hm:1 <= M)
  (hf:Flat T p R S M a w)(hx:|x|<=1/200)(hy:|y|<=1/200):
  |(T.carrier a).slDiff p y-(T.carrier a).slDiff p x| * S <=
   spdLim M * R * stretch T p R a w^2 * |y-x|:=by
 let D:=stretch T p R a w
 have hd:1 <= D:=stretchOne T p hr a w
 have he:R * D = max R |T.tilt p a w|:=stretchEq T p hr a w
 have h₁:=safeOfWin ha.horiz hx
 have h₂:=safeOfWin ha.horiz hy
 have h₃:=paramSafe hp hx
 have h₄:=paramSafe hp hy
 cases hu:(T.carrier a).upper
 ·have hh:=hf hu
  rw[←he] at hh
  have hu':S <= M * R * D^2:=by
   apply le_of_mul_le_mul_left _ hr
   linarith only[hh]
  have hm':=zero_le_one.trans hm
  apply(mul_le_mul (Arc.allSlDiff h₁ h₂ h₃ h₄) hu' hs.le (by have:=grLPos;positivity)).trans
  change _ <= spdLim M * R * D^2 * |y-x|
  unfold spdLim grL
  linarith only[show 0 <= M * R * D^2 * |y-x| by positivity]
 ·have hh:|p - T.x a| <= R * D:=by
   rw[he,T.upTilt _ _ _ hu]
   exact leMaxR _ _
  have hl:=Arc.upSlDiff hu h₁ h₂ h₃ h₄
  rw[Frm.carA] at hl
  have hh':R * D <= M * R * D^2:=by
   linarith only[(mulLeR hm (show 0 <= R * D^2 by positivity)),mulLeL (mulLeR hd (zero_lt_one.trans_le hd).le) hr.le]
  apply(mul_le_of_le_one_right (absNN _) hs').trans
  apply hl.trans
  apply mulLeR _ (absNN _)
  change _ <= spdLim M * R * D^2
  unfold spdLim
  linarith only[hh,hh']
end
end
section
open FR
variable{F G:Fam}{L M B s t:ℝ}{a b w z:E2}
def aperture(M:ℝ):ℝ:=1/(8*shear M*M)
lemma apPos(hm:1<=M):0<aperture M:=by
 have hb:=shearPos hm
 have hp:=zero_lt_one.trans_le hm
 unfold aperture
 positivity
lemma apLe(hm:1<=M):aperture M<=1/6:=by
 have hb:=shearPos hm
 have hp:=zero_lt_one.trans_le hm
 have hh:=mul_le_mul (shearFour hm) hm zero_le_one hb.le
 rw[aperture,div_le_iff₀ (by positivity)]
 linarith
lemma ratioSlBd(hb:0<B)(hs:|s|<=B/4):
  |ratioSl B s|<=1/3:=by
 have hp:0<B+s:=by linarith[hb,(abs_le.mp hs).1]
 rw[ratioSl,abs_div,absOfPos hp,div_le_iff₀ hp]
 linarith[hs,(abs_le.mp hs).1]
def Admissible(B s:ℝ):Prop:=|s|<=B/4∨0<=s
lemma Admissible.lo(h:Admissible B s)(hb:0<B):
  0<B+s:=by
 rcases h with h | h
 ·linarith[hb,(abs_le.mp h).1]
 ·linarith[hb,h]
lemma Admissible.bd(h:Admissible B s)(hb:0<B):
  |ratioSl B s|<=1:=by
 rcases h with h | h
 ·exact(ratioSlBd hb h).trans (by norm_num)
 ·rw[ratioSl,abs_div,absOfNN h,absOfPos (add_pos_of_pos_of_nonneg hb h),
   div_le_iff₀ (add_pos_of_pos_of_nonneg hb h)]
  linarith
lemma ratioSlSep(hm:1 <= M) (hs:|s| <= shear M/4)
  (ht:Admissible (shear M) t) (hgap:1 <= M * |s-t|):
  aperture M <= |ratioSl (shear M) s - ratioSl (shear M) t|:=by
 let B:=shear M
 have hb:=shearPos hm
 have hp:=zero_lt_one.trans_le hm
 have h₁:=Admissible.lo (Or.inl hs) hb
 have h₂:=ht.lo hb
 rcases le_total t B with hu | hu
 ·have hs':B+s<=2*B:=by
   change |s| <= B/4 at hs
   linarith[hb,(abs_le.mp hs).2]
  have ht':B+t<=2*B:=by linarith[hu]
  have hh:=mul_le_mul ht' hs' h₁.le (by positivity)
  change 1/(8 * B * M) <= |ratioSl B s - ratioSl B t|
  rw[ratioSlSub h₂ h₁,abs_div,absOfPos (mul_pos h₂ h₁),abs_mul,absOfPos hb,
   div_le_div_iff₀ (by positivity) (mul_pos h₂ h₁)]
  linarith[hh,mulLeL hgap (sqNN B),sqNN B]
 ·have hl:1/2 <= ratioSl B t:=by
   rw[ratioSl,le_div_iff₀ h₂]
   linarith[hu]
  have hr:=(abs_le.mp (ratioSlBd hb hs)).2
  apply(apLe hm).trans
  apply le_trans _ (neg_le_abs _)
  change _ <= -(ratioSl B s - ratioSl B t)
  linarith[hl,hr]
structure Ch(M:ℝ) where
 T:Frm
 p:ℝ
 R:ℝ
 S:ℝ
 σ:ℝ
 o:E2
 one:1<=M
 param:|p|<=99/100
 pos:0<R
 scale:0<S
 small:S<=1
 sign:|σ|=1
namespace Ch
variable(C:Ch M)
def P(w:E2):ℝ:=(C.T.x w-C.T.x C.o)/C.S
def Q(w:E2):ℝ:=C.σ*(C.T.level C.p w-C.T.level C.p C.o)/(C.R*C.S)
def U(w:E2):ℝ:=shear M*C.P w+C.Q w
def loc(w:E2):R2:=(C.U w/shrink (spdLim M),C.Q w/shrink (spdLim M))
def raw(a w:E2):ℝ:=C.σ*(C.T.carrier a).slDiff C.p (C.T.x w)/C.R
def tan(a w:E2):ℝ:=ratioSl (shear M) (C.raw a w)
lemma σSq:C.σ^2=1:=by rw[←sq_abs,C.sign,one_pow]
lemma σNe:C.σ≠0:=abs_ne_zero.mp (by rw[C.sign];exact one_ne_zero)
lemma injective:Inj C.loc:=by
 intro w z he
 have hk:=shrinkPos (spdLimOne C.one)
 have hv:=(div_left_inj' hk.ne').mp (congrArg Prod.snd he)
 have hu:=(div_left_inj' hk.ne').mp (congrArg Prod.fst he)
 unfold U at hu
 rw[hv,add_left_inj,mul_right_inj' (shearPos C.one).ne'] at hu
 unfold P at hu
 rw[div_left_inj' C.scale.ne',sub_left_inj] at hu
 unfold Q at hv
 rw[div_left_inj' (mul_pos C.pos C.scale).ne',mul_right_inj' C.σNe,sub_left_inj] at hv
 unfold Frm.level at hv
 rw[hu,sub_left_inj] at hv
 exact C.T.injective hu hv
lemma rawBds(h:Hit C.T a w):
  |C.T.tilt C.p a w| <= |C.raw a w| * C.R ∧
  |C.raw a w| * C.R <= grL * |C.T.tilt C.p a w|:=by
 rw[raw,abs_div,absOfPos C.pos,div_mul_cancel₀ _ C.pos.ne',abs_mul,C.sign,one_mul]
 exact ((Arc.gapSl (h.safe h.window) (refSafe C.param h.window)).absBds)
lemma rawSmall(h:Hit C.T a w)(ht:|C.T.tilt C.p a w|<=M*C.R):
  |C.raw a w|<=shear M/4:=by
 apply le_of_mul_le_mul_right _ C.pos
 unfold shear
 linarith[((C.rawBds h).2.trans (mulLeL ht grLPos.le))]
lemma rawGap(ha:Hit C.T a w) (hb:Hit C.T b w)
  (hg:C.R<=M*|C.T.gap a b w|):1<=M*|C.raw a w-C.raw b w|:=by
 rw[raw,raw,←sub_div,←mul_sub,abs_div,absOfPos C.pos,abs_mul,C.sign,one_mul,
  Arc.slDiff,Arc.slDiff,subSubR]
 rw[←mul_div_assoc,le_div_iff₀ C.pos,one_mul]
 exact hg.trans (mulLeL ((Arc.gapSl (ha.safe ha.window) (hb.safe hb.window)).absBds.1) (zero_le_one.trans C.one))
structure Accepted(a w:E2):Prop where
 hit:Hit C.T a w
 flat:Flat C.T C.p C.R C.S M a w
 allowed:Admissible (shear M) (C.raw a w)
end Ch
end
section
variable{M u v:ℝ}{a w z:E2}
namespace Ch
variable(C:Ch M)
def D(a w:E2):ℝ:=stretch C.T C.p C.R a w
def absX(a w:E2)(u:ℝ):ℝ:=C.T.x w+C.S/C.D a w*u
def ordinate(a:E2)(x:ℝ):ℝ:=C.σ*((C.T.carrier a).eval x-sag (x-C.p)-C.T.level C.p C.o)/(C.R*C.S)
def paramY(a w:E2)(u:ℝ):ℝ:=C.ordinate a (C.absX a w u)
def paramD(a w:E2)(u:ℝ):ℝ:=C.σ*(C.T.carrier a).slDiff C.p (C.absX a w u)/(C.R*C.D a w)
lemma DOne(a w:E2):1<=C.D a w:=stretchOne _ _ C.pos _ _
lemma DPos(a w:E2):0<C.D a w:=stretchPos _ _ C.pos _ _
lemma DSpec(a w:E2):C.R*C.D a w=max C.R |C.T.tilt C.p a w|:=stretchEq _ _ C.pos _ _
lemma DBd(h:Hit C.T a w):C.D a w<=max 1 |C.raw a w|:=by
 apply le_of_mul_le_mul_left _ C.pos
 rw[C.DSpec,mul_max_of_nonneg _ _ C.pos.le,mul_one,mul_comm C.R]
 exact max_le_max le_rfl (C.rawBds h).1
lemma rawBd(h:Hit C.T a w):
  |C.raw a w|<=grL*C.D a w:=by
 apply le_of_mul_le_mul_right _ C.pos
 apply(C.rawBds h).2.trans
 rw[mul_assoc,mul_comm _ C.R,C.DSpec]
 exact mulLeL (leMaxR _ _) grLPos.le
lemma absXSmall(h:Hit C.T a w)(hu:|u|<=reach (spdLim M)):
  |C.absX a w u|<=1/200:=by
 have hp:=C.DPos a w
 have hs:C.S/C.D a w<=1:=by rw[div_le_iff₀ hp,one_mul];exact C.small.trans (C.DOne a w)
 have ht:|C.S/C.D a w*u|<=reach (spdLim M):=by
  rw[abs_mul,absOfPos (div_pos C.scale hp)]
  exact(mul_le_of_le_one_left (absNN _) hs).trans hu
 have he:reach (spdLim M)<=1/1000:=by
  have hh:=spdLimLarge C.one
  have hp:0<spdLim M:=by linarith[hh]
  rw[reach,div_le_iff₀ (by positivity)]
  linarith[hh]
 apply(abs_add_le _ _).trans
 linarith[h.window.1,ht,he]
lemma absXZero(a w:E2):C.absX a w 0=C.T.x w:=by simp[absX]
lemma paramYHit(h:Hit C.T a z)(hu:C.absX a w u=C.T.x z):
  C.paramY a w u=C.Q z:=by
 rw[paramY,hu,ordinate,h.eval]
 rfl
lemma paramDHit(hu:C.absX a w u=C.T.x z):C.paramD a w u=C.raw a z/C.D a w:=by rw[paramD,hu,raw,div_div]
lemma paramYDeriv(h:Hit C.T a w) (hu:|u|<=reach (spdLim M)):
  HasDerivAt (C.paramY a w) (C.paramD a w u) u:=by
 have hx:=C.absXSmall h hu
 unfold paramY ordinate paramD Arc.slDiff
 have hr:=C.pos
 have hs:=C.scale
 have hd:=C.DPos a w
 convert! (((((((Arc.evalDeriv (safeOfWin h.horiz hx)).sub
  (Arc.evalDeriv (paramSafe C.param hx))).sub_const (C.T.level C.p C.o)).const_mul C.σ).div_const (C.R*C.S))).comp u (((hasDerivAt_id' u).const_mul (C.S/C.D a w)).const_add (C.T.x w))) using 1
 all_goals simp only[Arc.evalRef,Function.comp_def,Pi.sub_def,Arc.axRef,absX,mul_one]
 all_goals field_simp
lemma paramDLip(h:Hit C.T a w)(hf:Flat C.T C.p C.R C.S M a w)
  (hu:|u|<=reach (spdLim M))(hv:|v|<=reach (spdLim M)):
  |C.paramD a w v-C.paramD a w u|<=spdLim M*|v-u|:=by
 have hr:=C.pos
 have hs:=C.scale
 have hd:=C.DPos a w
 have he:=sclSlLip h C.param hr hs C.small C.one hf (C.absXSmall h hu) (C.absXSmall h hv)
 rw[show C.absX a w v-C.absX a w u=C.S/C.D a w*(v-u) by
  unfold absX;ring,abs_mul (C.S/C.D a w),absOfPos (div_pos hs hd)] at he
 rw[paramD,paramD,←sub_div,←mul_sub,abs_div,absOfPos (mul_pos hr hd),abs_mul,
  C.sign,one_mul,div_le_iff₀ (mul_pos hr hd)]
 apply le_of_mul_le_mul_right _ hs
 apply he.trans
 change spdLim M*C.R*C.D a w^2*(C.S/C.D a w*|v-u|)<=_
 field_simp
 exact le_rfl
structure SmallSite(w:E2):Prop where
 horiz:|C.U w|<=shrink (spdLim M)
 vert:|C.Q w|<=shrink (spdLim M)
lemma horizLoc(h:C.SmallSite w):|(C.loc w).1|<=1:=by
 have hp:=shrinkPos (spdLimOne C.one)
 change |C.U w/shrink (spdLim M)|<=1
 rw[abs_div,absOfPos hp,div_le_iff₀ hp,one_mul]
 exact h.horiz
lemma loSpd(h:C.Accepted a w):
  1 <= shear M / C.D a w + C.paramD a w 0:=by
 rw[C.paramDHit (C.absXZero a w),←add_div,le_div_iff₀ (C.DPos a w),one_mul]
 apply(C.DBd h.hit).trans
 have hb:=shearFour C.one
 rcases h.allowed with hu | hu
 ·obtain⟨hl,hh⟩:=abs_le.mp hu
  exact max_le (by linarith) (by linarith)
 ·rw[absOfNN hu]
  exact max_le (by linarith) (by linarith)
lemma upSpd(h:Hit C.T a w):
  |C.paramD a w 0| <= spdLim M:=by
 rw[C.paramDHit (C.absXZero a w),abs_div,absOfPos (C.DPos a w),
  div_le_iff₀ (C.DPos a w)]
 exact(C.rawBd h).trans (mulLeR ((by
  unfold grL spdLim
  linarith only[C.one])) (C.DPos _ _).le)
def curve(a w:E2) (h:C.Accepted a w) (hs:C.SmallSite w):Curve (spdLim M) where
 b:=shear M/C.D a w
 Y:=C.paramY a w
 d:=C.paramD a w
 origin:=C.U w
 one:=spdLimOne C.one
 coeff:=⟨(div_pos (shearPos C.one) (C.DPos a w)).le,
  (div_le_self (shearPos C.one).le (C.DOne a w)).trans (shearLe C.one)⟩
 smallX:=hs.horiz
 smallY:=by rw[C.paramYHit h.hit (C.absXZero a w)];exact hs.vert
 lo:=C.loSpd h
 upper:=C.upSpd h.hit
 deriv:=fun _ hu=>C.paramYDeriv h.hit hu
 lip:=fun _ _ hu hv=>C.paramDLip h.hit h.flat hu hv
section
variable(h:C.Accepted a w)(hs:C.SmallSite w)
include h hs
lemma curve_X(u:ℝ):
  (C.curve a w h hs).X u=shear M*((C.absX a w u-C.T.x C.o)/C.S) +
   C.paramY a w u:=by
 change C.U w+shear M/C.D a w*u+(C.paramY a w u-C.paramY a w 0)=_
 rw[C.paramYHit h.hit (C.absXZero a w),U,P,absX]
 have hp:=C.scale
 have hd:=C.DPos a w
 field_simp
 ring
lemma curveAt
  (hz:Hit C.T a z) (ht:C.SmallSite z) (hu:|u|<=reach (spdLim M))
  (he:C.absX a w u=C.T.x z):
  (C.curve a w h hs).graph (C.loc z).1=(C.loc z).2 ∧
  (C.curve a w h hs).tan (C.loc z).1=C.tan a z:=by
 rw[Curve.graph,Curve.tan,((C.curve a w h hs).paramEq (C.horizLoc ht) hu (by
  rw[C.curve_X h hs u,he,C.paramYHit hz he]
  change C.U z=shrink (spdLim M)*(C.U z/shrink (spdLim M))
  exact(mul_div_cancel₀ _ (shrinkPos (spdLimOne C.one)).ne').symm))]
 constructor
 ·change C.paramY a w u/_=_
  rw[C.paramYHit hz he]
  rfl
 ·change ratioSl (shear M/C.D a w) (C.paramD a w u)=_
  rw[C.paramDHit he,ratioSlScl (C.DPos a w)]
  rfl
lemma curveThru
  (hz:Hit C.T a z) (ht:C.SmallSite z)
  (hside:C.T.tilt C.p a w<0 ↔ C.T.tilt C.p a z<0):
  (C.curve a w h hs).graph (C.loc z).1=(C.loc z).2 ∧
  (C.curve a w h hs).tan (C.loc z).1 = C.tan a z:=by
 let k:=shrink (spdLim M)
 have hk:=shrinkPos (spdLimOne C.one)
 have hr:=C.pos
 have hv:=C.scale
 have hq:|C.Q z - C.Q w|<=2*k:=by
  exact(abs_sub _ _).trans (by unfold k;linarith[ht.vert,hs.vert])
 have hm:|C.U z - C.U w|<=2*k:=by
  exact(abs_sub _ _).trans (by unfold k;linarith[ht.horiz,hs.horiz])
 have hp:|C.P z - C.P w|<=4*k:=by
  have hu:=abs_sub (C.U z - C.U w) (C.Q z - C.Q w)
  rw[show(C.U z - C.U w)-(C.Q z - C.Q w) = shear M*(C.P z - C.P w) by unfold U;ring,
   abs_mul,absOfPos (shearPos C.one)] at hu
  apply(le_mul_of_one_le_left (absNN _) (show 1 <= shear M by
   linarith[shearFour C.one])).trans
  linarith[hu,hm,hq]
 rw[P,P,←sub_div,subSubR,abs_div,absOfPos hv,div_le_iff₀ hv] at hp
 rw[Q,Q,←sub_div,←mul_sub,subSubR,abs_div,absOfPos (mul_pos hr hv),
  abs_mul,C.sign,one_mul,div_le_iff₀ (mul_pos hr hv)] at hq
 let u:=C.D a w*(C.T.x z - C.T.x w) / C.S
 have hd:=C.DPos a w
 have hu:|u| <= reach (spdLim M):=by
  rw[show reach (spdLim M)=8*k by unfold k shrink;ring]
  unfold u
  rw[abs_div,absOfPos hv,div_le_iff₀ hv,abs_mul,absOfPos hd]
  apply le_of_mul_le_mul_left _ hr
  rw[←mul_assoc,C.DSpec,max_mul_of_nonneg _ _ (absNN _)]
  have he:=lvlLo C.param h.hit hz hside
  have hh:=mul_pos hk (mul_pos hr hv)
  exact max_le (by linarith[mulLeL hp hr.le,hh])
   (by linarith[he,hq,hh])
 apply C.curveAt h hs hz ht hu
 unfold absX u
 field_simp
 ring
lemma curvePhys
  {x:ℝ}(hx:|x|<=1):
  ∃z:E2,C.loc z=(x,(C.curve a w h hs).graph x)∧dist z a=1 ∧
   |C.T.x z|<=1/200:=by
 let g:=C.curve a w h hs
 let u:=g.param x
 let t:=C.absX a w u
 let z:=C.T.pt t ((C.T.carrier a).eval t)
 have he:|u|<=reach (spdLim M)∧g.X u=shrink (spdLim M)*x:=g.paramSpec hx
 have ht:=C.absXSmall h.hit he.1
 have hu:C.T.x z=t:=Frm.xPt _ _ _
 have hq:C.Q z=C.paramY a w u:=by
  unfold Q Frm.level
  rw[hu,(Frm.yPt _ _ _)]
  rfl
 have hX:C.U z=g.X u:=by
  rw[U,P,hq,hu]
  exact(C.curve_X h hs u).symm
 refine⟨z,?_,C.T.carUnit a (safeOfWin h.hit.horiz ht),by rw[hu];exact ht⟩
 rw[loc,hX,he.2,mul_div_cancel_left₀ _ (shrinkPos (spdLimOne C.one)).ne',hq]
 rfl
end
end Ch
end
open FR
section
variable{F G:Fam}{T:Frm}{M p R S δ:ℝ}{a w z:E2}
lemma portSub(hg:SubFam G F)(r:F3):port G r=port F r:=by
 unfold port
 rw[hg.a,hg.b,hg.c]
lemma portSame(hs:F.sepd)(hw:w∈F.ctrs)(hz:z∈F.ctrs)
  {r s:F3}(he:port F r w=port F s z):r=s:=by
 let⟨ha,hb,hc⟩:=hs w hw z hz
 let⟨ha',hb',hc'⟩:=hs z hz w hw
 fin_cases r <;> fin_cases s
 ·rfl
 ·exact(ha he).elim
 ·exact(hb he).elim
 ·exact(ha' he.symm).elim
 ·rfl
 ·exact(hc he).elim
 ·exact(hb' he.symm).elim
 ·exact(hc' he.symm).elim
 ·rfl
lemma Pch.portHit(h:Pch F T)(hw:w∈F.ctrs)(r:F3):
  Hit T (port F r w) w:=by
 fin_cases r
 ·exact h.a w hw
 ·exact h.b w hw
 ·exact h.c w hw
structure Oriented(F:Fam)(C:Ch M):Prop where
 normal:Normal F C.T C.p C.R C.S M
 nonneg:∀w∈F.ctrs,0<=C.raw (F.c w) w
 side:∀w∈F.ctrs,∀z∈F.ctrs,∀r:F3,
  C.T.tilt C.p (port F r w) w<0↔C.T.tilt C.p (port F r z) z<0
namespace Oriented
variable{C:Ch M}
section
variable(h:Oriented F C)
include h
lemma sub(hg:SubFam G F):Oriented G C:=by
 refine⟨h.normal.sub hg,?_,?_⟩
 ·rw[hg.c]
  exact fun w hw=>h.nonneg w (hg.ctrs hw)
 ·intro w hw z hz r
  rw[portSub hg]
  exact h.side w (hg.ctrs hw) z (hg.ctrs hz) r
lemma first (hw:w ∈ F.ctrs):
  |C.raw (F.a w) w| <= shear M/4:=
 C.rawSmall (h.normal.patch.a w hw) (h.normal.first w hw)
lemma second (hw:w ∈ F.ctrs):
  |C.raw (F.b w) w| <= shear M/4:=
 C.rawSmall (h.normal.patch.b w hw) (h.normal.second w hw)
lemma accepted(hw:w∈F.ctrs)(r:F3):
  C.Accepted (port F r w) w:=by
 refine⟨h.normal.patch.portHit hw r,(by
  fin_cases r
  ·exact(h.normal.flat w hw).1
  ·exact(h.normal.flat w hw).2.1
  ·exact(h.normal.flat w hw).2.2),?_⟩
 fin_cases r
 ·exact Or.inl (h.first hw)
 ·exact Or.inl (h.second hw)
 ·exact Or.inr (h.nonneg w hw)
lemma bd(hw:w∈F.ctrs)(r:F3):|C.tan (port F r w) w|<=1:=(h.accepted hw r).allowed.bd (shearPos C.one)
lemma sameSite (hw:w∈F.ctrs) (r s:F3) (hne:r≠s):
  aperture M<=|C.tan (port F r w) w-C.tan (port F s w) w|:=by
 have ha:=h.normal.patch.a w hw
 have hb:=h.normal.patch.b w hw
 have hc:=h.normal.patch.c w hw
 have hab:=ratioSlSep C.one (h.first hw) (Or.inl (h.second hw))
  (C.rawGap ha hb (h.normal.ab w hw))
 have hac:=ratioSlSep C.one (h.first hw) (Or.inr (h.nonneg w hw))
  (C.rawGap ha hc (h.normal.ac w hw))
 have hbc:=ratioSlSep C.one (h.second hw) (Or.inr (h.nonneg w hw))
  (C.rawGap hb hc (h.normal.bc w hw))
 fin_cases r <;> fin_cases s
 ·exact(hne rfl).elim
 ·exact hab
 ·exact hac
 ·rw[absSubC];exact hab
 ·exact(hne rfl).elim
 ·exact hbc
 ·rw[absSubC];exact hac
 ·rw[absSubC];exact hbc
 ·exact(hne rfl).elim
end
end Oriented
def orientation(b:Bool):ℝ:=if b then -1 else 1
lemma absOrientation(b:Bool):|orientation b|=1:=by cases b <;> norm_num[orientation]
lemma rawNn(C:Ch M) (h:Hit C.T a w)
  (he:C.σ=orientation (decide (C.T.tilt C.p a w<0))):0<=C.raw a w:=by
 have ht:Scaled ((C.T.carrier a).slDiff C.p (C.T.x w)) (C.T.tilt C.p a w):=by
  have h0:=Arc.gapSl (h.safe h.window) (refSafe C.param h.window)
  have e1:(Arc.ref C.p).ax (C.T.x w)=C.T.x w-C.p:=rfl
  rw[e1] at h0
  exact h0
 rw[Ch.raw,he,orientation]
 apply div_nonneg _ C.pos.le
 split
 ·rename_i hneg
  linarith only[(ht.le (of_decide_eq_true hneg).le),of_decide_eq_true hneg]
 ·rename_i hpos
  have hh:=le_of_not_gt (mt decide_eq_true hpos)
  rw[one_mul]
  exact hh.trans (ht.ge hh)
lemma selOrientation(h:Normal F T p R S M) (hd:Dns F δ)
  (hδ:0<δ) (hp:0<F.pts.card):
  ∃(G:Fam) (C:Ch M),SubFam G F∧G.pts=F.pts∧Dns G (δ/8) ∧
   Oriented G C∧C.o∈G.ctrs:=by
 let⟨G,c,hg,he,hd',hc⟩:=colors F (fun w (r:F3)=>decide (T.tilt p (port F r w) w<0)) hd
 have hD:Dns G (δ/8):=by norm_num[Fintype.card_fun] at hd';exact hd'
 let⟨o,ho⟩:=hD.nonempty (by positivity) (by rw[he];exact hp)
 let C:Ch M:=⟨T,p,R,S,orientation (c 2),o,h.one,h.param,h.pos,h.scale,
  h.small,absOrientation _⟩
 refine⟨G,C,hg,he,hD,⟨h.sub hg,?_,?_⟩,ho⟩
 ·intro w hw
  apply rawNn C ((h.sub hg).patch.c w hw)
  change orientation (c 2)=orientation (decide (T.tilt p (G.c w) w<0))
  rw[hg.c]
  exact congrArg orientation (congrFun (hc w hw) 2).symm
 ·intro w hw z hz r
  rw[portSub hg]
  have hq:=congrFun ((hc w hw).trans (hc z hz).symm) r
  exact⟨fun h=>of_decide_eq_true (hq.symm.trans (decide_eq_true h)),
   fun h=>of_decide_eq_true (hq.trans (decide_eq_true h))⟩
end
section
variable{F G:Fam}{M δ x y:ℝ}{w z:E2}{C:Ch M}
def cellWd(M:ℝ):=
 min (aperture M/2) (shrink (spdLim M)/(2*shear M))
lemma cellWdPos(hm:1<=M):0<cellWd M:=
 lt_min (div_pos (apPos hm) (by norm_num))
  (div_pos (shrinkPos (spdLimOne hm)) (mul_pos (by norm_num) (shearPos hm)))
def cellCnt(M:ℝ):=⌊(2*M)/cellWd M⌋₊+1
def cell(M x:ℝ):Fin (cellCnt M):=⟨min ⌊(x+M)/cellWd M⌋₊ ⌊(2*M)/cellWd M⌋₊,Nat.lt_succ_of_le (min_le_right _ _)⟩
lemma cellSpec(hm:1<=M)(hx:|x|<=M):
  ((cell M x).val:ℝ)*cellWd M<=x+M ∧
  x+M<(((cell M x).val:ℝ)+1)*cellWd M:=by
 have hp:=cellWdPos hm
 let⟨hl,hh⟩:=abs_le.mp hx
 have he:(cell M x).val=⌊(x+M)/cellWd M⌋₊:=min_eq_left (Nat.floor_mono (divLeR (by linarith) hp.le))
 rw[he,←le_div_iff₀ hp,←div_lt_iff₀ hp]
 exact⟨Nat.floor_le (div_nonneg (by linarith) hp.le),Nat.lt_floor_add_one _⟩
lemma cellDiff(hm:1<=M)(hx:|x|<=M)(hy:|y|<=M)
  (he:cell M x=cell M y):|x-y|<=cellWd M:=by
 let⟨hl,hh⟩:=cellSpec hm hx
 rw[he] at hl hh
 let⟨hl',hh'⟩:=cellSpec hm hy
 exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma Oriented.PBd(h:Oriented F C)(ho:C.o∈F.ctrs)(hw:w∈F.ctrs):
  |C.P w|<=M:=by
 rw[Ch.P,abs_div,absOfPos C.scale,div_le_iff₀ C.scale]
 exact(h.normal.diam _ ho _ hw).1
lemma Oriented.QBd(h:Oriented F C)(ho:C.o∈F.ctrs)(hw:w∈F.ctrs):
  |C.Q w|<=M:=by
 rw[Ch.Q,abs_div,absOfPos (mul_pos C.pos C.scale),div_le_iff₀ (mul_pos C.pos C.scale),
  abs_mul,C.sign,one_mul,←mul_assoc]
 exact(h.normal.diam _ ho _ hw).2
def Ch.recenter(C:Ch M)(w:E2):Ch M:={C with o:=w}
lemma Ch.PRecenter(C:Ch M)(w z:E2):(C.recenter z).P w=C.P w-C.P z:=by
 unfold P recenter
 dsimp only
 ring
lemma Ch.QRecenter(C:Ch M)(w z:E2):(C.recenter z).Q w=C.Q w-C.Q z:=by
 unfold Q recenter
 dsimp only
 ring
lemma smallOfCell(hp:|C.P w-C.P z|<=cellWd M)
  (hq:|C.Q w-C.Q z|<=cellWd M):(C.recenter z).SmallSite w:=by
 have hb':=shearPos C.one
 have hh:shear M*cellWd M<=shrink (spdLim M)/2:=by
  linarith[((le_div_iff₀ (mul_pos (by norm_num) hb')).mp
   (show cellWd M<=shrink (spdLim M)/(2*shear M) from min_le_right _ _))]
 have hv:cellWd M<=shrink (spdLim M)/2:=
  (le_mul_of_one_le_left (cellWdPos C.one).le (by linarith[(shearFour C.one)]:1<=shear M)).trans hh
 constructor
 ·rw[Ch.U,Ch.PRecenter,Ch.QRecenter]
  apply(abs_add_le _ _).trans
  rw[abs_mul,absOfPos hb']
  linarith[mulLeL hp hb'.le,hh,hv,hq]
 ·rw[Ch.QRecenter]
  linarith[hv,hq,(shrinkPos (spdLimOne C.one))]
structure Prep(F:Fam)(C:Ch M):Prop extends Oriented F C where
 origin:C.o∈F.ctrs
 small:∀w∈F.ctrs,C.SmallSite w
 transverse:∀w∈F.ctrs,∀z∈F.ctrs,∀r s:F3,r≠s ->
  aperture M/2<=|C.tan (port F r w) w-C.tan (port F s z) z|
abbrev Cls(M:ℝ):=Fin (cellCnt M)×Fin (cellCnt M)×(F3->Fin (cellCnt M))
instance (M:ℝ):Nonempty (Fin (cellCnt M)):=⟨⟨0,Nat.succ_pos _⟩⟩
def index(F:Fam)(C:Ch M)(w:E2):Cls M:=(cell M (C.P w),cell M (C.Q w),fun r=>cell M (C.tan (port F r w) w))
lemma selCell(δ:ℝ)(hδ:0<δ)(M:ℝ):
  ∃η:ℝ,0<η∧∀(F:Fam)(C:Ch M),0<F.pts.card ->
   Dns F δ->Oriented F C->C.o∈F.ctrs ->
   ∃(G:Fam)(D:Ch M),SubFam G F∧G.pts=F.pts∧Dns G η ∧
    Prep G D∧D.raw=C.raw:=by
 let η:=δ/Fintype.card (Cls M)
 have hc:0<(Fintype.card (Cls M):ℝ):=by exact_mod_cast Fintype.card_pos
 have hη:0<η:=div_pos hδ hc
 refine⟨η,hη,fun F C hp hd h ho=>?_⟩
 obtain⟨G,_,hg,he,hd',hh⟩:=colors F (index F C) hd
 obtain⟨z,hz⟩:=hd'.nonempty hη (by rw[he];exact hp)
 exact⟨G,C.recenter z,hg,he,hd',
  (by
   have hG:=h.sub hg
   refine⟨⟨hG.normal,hG.nonneg,hG.side⟩,hz,?_,?_⟩
   ·intro w hw
    have hh:=(fun w hw u hu=>(hh w hw).trans (hh u hu).symm) w hw z hz
    exact smallOfCell (cellDiff C.one (h.PBd ho (hg.ctrs hw)) (h.PBd ho (hg.ctrs hz))
     (congrArg Prod.fst hh)) (cellDiff C.one (h.QBd ho (hg.ctrs hw))
     (h.QBd ho (hg.ctrs hz)) (congrArg (fun q=>q.2.1) hh))
   ·intro w hw u hu r s hrs
    rw[portSub hg,portSub hg]
    change aperture M/2<=|C.tan (port F r w) w-C.tan (port F s u) u|
    have hw':=hg.ctrs hw
    have hu':=hg.ctrs hu
    have hc:=cellDiff C.one ((h.bd hu' s).trans C.one) ((h.bd hw' s).trans C.one)
     (congrArg (fun q=>q.2.2 s) ((fun w hw u hu=>(hh w hw).trans (hh u hu).symm) u hu w hw))
    have hh:=abs_sub_le (C.tan (port F r w) w) (C.tan (port F s u) u)
     (C.tan (port F s w) w)
    have hl:cellWd M<=aperture M/2:=min_le_left _ _
    linarith only[hh,hc,hl,h.sameSite hw' r s hrs]),rfl⟩
end
section
variable{F G:Fam}{M L α:ℝ}{a b w z:E2}{C:Ch M}
def used(F:Fam):=F.pts.filter fun a=>∃w∈F.ctrs,∃r:F3,port F r w=a
lemma portUsed(F:Fam)(hw:w∈F.ctrs)(r:F3):port F r w∈used F:=memFilt.mpr ⟨(by
 obtain⟨ha,hb,hc,_⟩:=F.valid w hw
 fin_cases r
 ·exact ha
 ·exact hb
 ·exact hc),w,hw,r,rfl⟩
def Phys(C:Ch M)(a:E2)(g:ℝ->ℝ):Prop:=∀x:ℝ,|x|<=1->∃z,C.loc z=(x,g x)∧dist z a=1∧|C.T.x z|<=1/200
structure Represents(F:Fam)(C:Ch M)(a:E2)(g:Curve (spdLim M)):Prop where
 thru:∀w∈F.ctrs,∀r:F3,port F r w=a ->
  g.graph (C.loc w).1=(C.loc w).2∧g.tan (C.loc w).1=C.tan a w
 phys:Phys C a g.graph
lemma Prep.represent(h:Prep F C)(hs:F.sepd)(ha:a∈used F):
  ∃g:Curve (spdLim M),Represents F C a g:=by
 obtain⟨_,w,hw,r,rfl⟩:=memFilt.mp ha
 have hc:=h.accepted hw r
 have ht:=h.small w hw
 refine⟨C.curve _ _ hc ht,?_,?_⟩
 ·intro z hz s he
  have hrs:=portSame hs hz hw he
  subst s
  have hu:=h.normal.patch.portHit hz r
  have hv:=h.side w hw z hz r
  rw[he] at hu hv
  exact C.curveThru hc ht hu (h.small z hz) hv
 ·exact fun _ hx=>C.curvePhys hc ht hx
lemma Phys.pair{g f:ℝ->ℝ}(h:Phys C a g)(h':Phys C b f)
  (hne:a≠b)(S:Fset ℝ)(hh:∀x∈S,|x|<=1∧g x=f x):S.card<=2:=by
 choose! q hq using fun x hx=>h x (hh x hx).1
 have hb (x)(hx:x∈S):dist (q x) b=1:=by
  obtain⟨z,he,hu,_⟩:=h' x (hh x hx).1
  rw[←(hh x hx).2] at he
  exact (C.injective ((hq x hx).1.trans he.symm)) ▸ hu
 have ht:=comBd hne 1 (S.image q)
 rw[filter_true_of_mem (by
  intro z hz
  obtain⟨x,hx,rfl⟩:=inImg.mp hz
  exact⟨(hq x hx).2.1,hb _ hx⟩),card_image_of_injOn (by
   intro x hx y hy he
   have h₁:=(hq x hx).1
   rw[he,(hq y hy).1] at h₁
   exact(congrArg Prod.fst h₁).symm)] at ht
 exact ht
structure PlacedBy(C:Ch M) (P:GPatch F L α):Prop where
 prepared:Prep F C
 sepd:F.sepd
 loc:P.loc=C.loc
 tan:∀w∈F.ctrs,∀r:F3,
  P.slp (port F r w) (P.loc w).1=C.tan (port F r w) w
 phys:∀a∈P.labels,Phys C a (P.graph a)
lemma Prep.grPch(h:Prep F C) (hs:F.sepd):
  ∃P:GPatch F (grBd (spdLim M)) (aperture M/2),PlacedBy C P:=by
 let:Nonempty (Curve (spdLim M)):=
  ⟨C.curve _ _ (h.accepted h.origin 0) (h.small _ h.origin)⟩
 choose! g hg using fun a ha=>h.represent (a:=a) hs ha
 have he (w) (hw:w∈F.ctrs) (r:F3):=
  (hg _ (portUsed F hw r)).thru w hw r rfl
 exact⟨({
  one_le:=grBdOne (spdLimOne C.one)
  pos:=div_pos (apPos C.one) (by norm_num)
  small:=by linarith[apLe C.one]
  labels:=used F
  subset:=filter_subset _ _
  loc:=C.loc
  inj:=C.injective.injOn
  horiz:=fun _ hw=>C.horizLoc (h.small _ hw)
  graph:=fun a=>(g a).graph
  slp:=fun a=>(g a).tan
  height_bound:=fun a _ _ hx=>(g a).grHt hx
  slBd:=fun a _ _ hx=>(g a).tanBd hx
  slope_lip:=fun a _ _ _ hx hy=>(g a).tanLip hx hy
  taylor:=fun a _ _ _ hx hy=>(g a).taylor hx hy
  thru:=fun w hw r=>⟨portUsed F hw r,(he w hw r).1⟩
  transverse:=by
   intro w hw z hz r s hrs
   rw[(he w hw r).2,(he z hz s).2]
   exact h.transverse w hw z hz r s hrs
  pair:=fun a ha b hb=>(hg a ha).phys.pair (hg b hb).phys}),h,hs,rfl,fun w hw r=>(he w hw r).2,fun a ha=>(hg a ha).phys⟩
def pchL:ℝ:=grBd (spdLim normLoss)
def pchA:ℝ:=aperture normLoss/2
end
end Angular
end RC
end

section
open Finset EuclideanGeometry Filter Topology
open scoped Classical
namespace RC
namespace Angular
open FR FR.Arrays
section
abbrev Scl:=Germ U ℝ
def seqVal(f:ℕ->ℝ):Scl:=f
def realVal:ℝ →+* Scl where
 toFun r:=seqVal (fun _=>r)
 map_zero':=rfl
 map_one':=rfl
 map_add' _ _:=rfl
 map_mul' _ _:=rfl
variable{x y z:Scl}{r s:ℝ}{f g:ℕ->ℝ}
lemma seqValEq:seqVal f=seqVal g↔∀ᶠ n in U,f n=g n:=Germ.coe_eq
lemma seqValLe:seqVal f<=seqVal g↔∀ᶠ n in U,f n<=g n:=Germ.coe_le
lemma seqValLt:seqVal f<seqVal g↔∀ᶠ n in U,f n<g n:=Germ.coe_lt
lemma seqValSurj(x:Scl):∃f,seqVal f=x:=Germ.inductionOn x (fun f=>⟨f,rfl⟩)
lemma seqValAbs(f:ℕ->ℝ):|seqVal f|=seqVal (fun n=>|f n|):=by aesop
def St(x:Scl)(r:ℝ):=x.Tendsto (𝓝 r)
def Ltd(x:Scl):=∃r:ℝ,St x r
def Tiny(x:Scl):=St x 0
def standard(x:Scl):ℝ:=if h:Ltd x then h.choose else 0
lemma stSeqVal:St (seqVal f) r↔LimF f U (𝓝 r):=Iff.rfl
lemma St.unique(h:St x r) (h':St x s):r=s:=by
 obtain⟨_,rfl⟩:=seqValSurj x
 exact tendsto_nhds_unique (stSeqVal.mp h) (stSeqVal.mp h')
lemma St.real(r:ℝ):St (realVal r) r:=stSeqVal.mpr constLim
lemma St.zero:St 0 0:=St.real 0
lemma St.one:St 1 1:=St.real 1
lemma St.nat(n:ℕ):St n n:=by simpa using St.real n
lemma St.ofNat(n:ℕ) [n.AtLeastTwo]:St (ofNat(n)) (ofNat(n)):=St.nat n
lemma St.ltd(h:St x r):Ltd x:=⟨r,h⟩
lemma Ltd.st(h:Ltd x):St x (standard x):=by
 rw[standard,dif_pos h]
 exact h.choose_spec
lemma St.standard(h:St x r):standard x=r:=h.ltd.st.unique h
section
variable(hx:St x r)
include hx
lemma St.add (hy:St y s):St (x+y) (r+s):=by
 obtain⟨f,rfl⟩:=seqValSurj x
 obtain⟨g,rfl⟩:=seqValSurj y
 exact stSeqVal.mpr ((stSeqVal.mp hx).add (stSeqVal.mp hy))
lemma St.sub (hy:St y s):St (x-y) (r-s):=by
 obtain⟨f,rfl⟩:=seqValSurj x
 obtain⟨g,rfl⟩:=seqValSurj y
 exact stSeqVal.mpr ((stSeqVal.mp hx).sub (stSeqVal.mp hy))
lemma St.neg:St (-x) (-r):=by
 obtain⟨f,rfl⟩:=seqValSurj x
 exact stSeqVal.mpr (stSeqVal.mp hx).neg
lemma St.mul (hy:St y s):St (x*y) (r*s):=by
 obtain⟨f,rfl⟩:=seqValSurj x
 obtain⟨g,rfl⟩:=seqValSurj y
 exact stSeqVal.mpr ((stSeqVal.mp hx).mul (stSeqVal.mp hy))
lemma St.div (hy:St y s) (hs:s≠0):St (x/y) (r/s):=by
 obtain⟨f,rfl⟩:=seqValSurj x
 obtain⟨g,rfl⟩:=seqValSurj y
 exact stSeqVal.mpr ((stSeqVal.mp hx).div (stSeqVal.mp hy) hs)
lemma St.pow (n:ℕ):St (x^n) (r^n):=by
 obtain⟨f,rfl⟩:=seqValSurj x
 exact stSeqVal.mpr ((stSeqVal.mp hx).pow n)
lemma St.abs:St |x| |r|:=by
 obtain⟨f,rfl⟩:=seqValSurj x
 rw[seqValAbs]
 exact stSeqVal.mpr (stSeqVal.mp hx).abs
lemma St.le (hy:St y s) (h:x <= y):r <= s:=by
 obtain⟨f,rfl⟩:=seqValSurj x
 obtain⟨g,rfl⟩:=seqValSurj y
 exact le_of_tendsto_of_tendsto (stSeqVal.mp hx) (stSeqVal.mp hy) (seqValLe.mp h)
lemma St.lt(hy:St y s)(h:r<s):x<y:=lt_of_not_ge (fun hh=>h.not_ge (hy.le hx hh))
lemma St.pos(hr:0<r):0<x:=St.zero.lt hx hr
lemma St.ne(hr:r≠0):x≠0:=by
 rintro rfl
 exact hr (hx.unique St.zero)
end
lemma Ltd.ofRealBd(h:|x|<=realVal r):Ltd x:=by
 obtain⟨f,rfl⟩:=seqValSurj x
 rw[seqValAbs] at h
 exact⟨_,stSeqVal.mpr (limBdd (seqValLe.mp h))⟩
lemma Ltd.of_le(h:|x|<=y) (hy:Ltd y):Ltd x:=by
 obtain⟨s,hs⟩:=hy
 exact ofRealBd (h.trans (hs.lt (St.real (s+1)) (by linarith)).le)
lemma Ltd.ofNnLe(hx:0<=x)(h:x<=y)(hy:Ltd y):Ltd x:=of_le (by rw[absOfNN hx];exact h) hy
lemma Ltd.real(r:ℝ):Ltd (realVal r):=(St.real r).ltd
lemma Ltd.one:Ltd 1:=St.one.ltd
section
variable(hx:Ltd x)
include hx
lemma Ltd.add(hy:Ltd y):Ltd (x+y):=(hx.st.add hy.st).ltd
lemma Ltd.sub(hy:Ltd y):Ltd (x-y):=(hx.st.sub hy.st).ltd
lemma Ltd.neg:Ltd (-x):=hx.st.neg.ltd
lemma Ltd.mul(hy:Ltd y):Ltd (x*y):=(hx.st.mul hy.st).ltd
lemma Ltd.div(hy:St y s)(hs:s≠0):Ltd (x/y):=(hx.st.div hy hs).ltd
lemma Ltd.pow(n:ℕ):Ltd (x^n):=(hx.st.pow n).ltd
end
lemma Tiny.st(hx:Tiny x):St x 0:=hx
lemma Tiny.ltd(hx:Tiny x):Ltd x:=hx.st.ltd
lemma Tiny.ofNnLe(hx:0<=x)(h:x<=y)(hy:Tiny y):Tiny x:=by
 have he:=(Ltd.of_le (by rw[absOfNN hx];exact h) hy.ltd).st
 have hh:=he.abs.le hy.st (by rw[absOfNN hx];exact h)
 rw[abs_nonpos_iff.mp hh] at he
 exact he
section
variable(hx:Tiny x)
include hx
lemma Tiny.add(hy:Tiny y):Tiny (x+y):=by simpa[Tiny,zero_add] using hx.st.add hy.st
lemma Tiny.sub(hy:Tiny y):Tiny (x-y):=by simpa[Tiny,sub_zero] using hx.st.sub hy.st
lemma Tiny.abs:Tiny |x|:=by simpa[Tiny,abs_zero] using hx.st.abs
lemma Tiny.mul(hy:Ltd y):Tiny (x*y):=by simpa[Tiny,zero_mul] using hx.st.mul hy.st
end
lemma Tiny.mul_left(hy:Tiny y)(hx:Ltd x):Tiny (x*y):=by rw[mul_comm];exact hy.mul hx
lemma Tiny.div(hx:Tiny x)(hy:St y s)(hs:s≠0):Tiny (x/y):=by simpa[Tiny,zero_div] using hx.st.div hy hs
lemma Tiny.pow(hx:Tiny x){n:ℕ}(hn:n≠0):Tiny (x^n):=by simpa[Tiny,zero_pow hn] using hx.st.pow n
lemma St.addTiny(hx:St x r)(hy:Tiny y):St (x+y) r:=by simpa using hx.add hy.st
lemma St.subTiny(hx:St x r)(hy:Tiny y):St (x-y) r:=by simpa using hx.sub hy.st
lemma Tiny.stOfSub(h:Tiny (x-y))(hy:St y r):St x r:=by simpa using hy.addTiny h
lemma St.tinySub(hx:St x r)(hy:St y r):Tiny (x-y):=by simpa[Tiny,sub_self] using hx.sub hy
def root(x:Scl):=x.map Real.sqrt
lemma St.root(hx:St x r):St (root x) (Real.sqrt r):=by
 obtain⟨f,rfl⟩:=seqValSurj x
 exact stSeqVal.mpr (stSeqVal.mp hx).sqrt
lemma rootSq(hx:0<=x):root x^2=x:=by
 obtain⟨f,rfl⟩:=seqValSurj x
 exact seqValEq.mpr ((seqValLe.mp (show seqVal (fun _=>0)<=seqVal f from hx)).mono
  fun _ h=>Real.sq_sqrt h)
def cosRad(x:Scl):=root (1-x^2)
lemma St.cosRad(hx:St x r):St (cosRad x) (Real.sqrt (1-r^2)):=
 (St.one.sub (hx.pow 2)).root
lemma Tiny.cosRad(hx:Tiny x):St (cosRad x) 1:=by simpa using hx.st.cosRad
lemma cosRadSq(hx:0<=1-x^2):cosRad x^2=1-x^2:=rootSq hx
lemma Tiny.cosRadSq(hx:Tiny x):Angular.cosRad x^2=1-x^2:=by
 apply rootSq
 exact((St.one.subTiny (hx.pow (by decide))).pos one_pos).le
end
section
variable{F G:Fam}{δ:ℝ}{M:ℝ}
def PhysSeries(S:Pchs pchL pchA δ):Prop:=
 ∃C:ℕ->Ch normLoss,(∀n,PlacedBy (C n) (S.patch n)) ∧
  ((∃k:ℕ,∀n:ℕ,∀w∈(S.fam n).ctrs,
   (C n).raw ((S.fam n).c w) w<=k) ∨
  (∀n:ℕ,∀w∈(S.fam n).ctrs,(n:ℝ)<=(C n).raw ((S.fam n).c w) w))
lemma selRefined(δ:ℝ) (hδ:0<δ) (M:ℝ):
  ∃η:ℝ,0<η∧∀(F:Fam) (C:Ch M) (P:ℝ->Prop),
   0<F.pts.card->F.sepd->Dns F δ->Oriented F C ->
   (∀w∈F.ctrs,P (C.raw (F.c w) w)) ->
   ∃(G:Fam) (D:Ch M) (Q:GPatch G (grBd (spdLim M)) (aperture M/2)),
    G.pts=F.pts∧Dns G η∧PlacedBy D Q ∧
    ∀w∈G.ctrs,P (D.raw (G.c w) w):=by
 let⟨η,hη,hcell⟩:=selCell δ hδ M
 refine⟨η,hη,fun F C P hp hs hd h hall=>?_⟩
 let⟨o,ho⟩:=hd.nonempty hδ hp
 let⟨G,D,hg,he,hd',hG,hr⟩:=hcell F (C.recenter o) hp hd (⟨h.normal,h.nonneg,h.side⟩) ho
 let⟨Q,hQ⟩:=hG.grPch (hg.sepd hs)
 refine⟨G,D,Q,he,hd',hQ,?_⟩
 rw[hr,hg.c]
 exact fun w hw=>hall w (hg.ctrs hw)
def Available(δ:ℝ)(P:ℝ->Prop)(K:ℕ):Prop:=∃(F:Fam)(C:Ch normLoss),K<F.pts.card∧F.sepd ∧
  Dns F δ∧Oriented F C∧∀w∈F.ctrs,P (C.raw (F.c w) w)
lemma dichotomy
  (h:∀K,Available δ (fun _=>True) K):
  (∃k:ℕ,∀K,Available (δ/2) (fun x=>x<=k) K) ∨
  (∀k:ℕ,Available (δ/2) (fun x=>(k:ℝ)<=x) k):=by
 by_cases hx:∃k:ℕ,∀K,Available (δ/2) (fun x=>x<=k) K
 ·exact Or.inl hx
 right
 push Not at hx
 intro k
 let⟨K,hK⟩:=hx k
 let⟨F,C,hn,hs,hd,hc,_⟩:=h (max k K)
 let⟨G,hg,he,hd',hh⟩:=pickSide F (fun w=>C.raw (F.c w) w<=k) hd
 rw[←he] at hn
 rcases hh with hh | hh
 ·exact False.elim (hK ⟨G,C,(leMaxR _ _).trans_lt hn,hg.sepd hs,hd',
   hc.sub hg,by rw[hg.c];exact hh⟩)
 ·refine⟨G,C,(leMaxL _ _).trans_lt hn,hg.sepd hs,hd',hc.sub hg,?_⟩
  rw[hg.c]
  exact fun w hw=>le_of_not_ge (hh w hw)
lemma pchsWithTest(hδ:0<δ) (P:ℕ->ℝ->Prop)
  (h:∀n:ℕ,∃(F:Fam) (C:Ch normLoss) (Q:GPatch F pchL pchA),
   n<F.pts.card∧Dns F δ∧PlacedBy C Q ∧
    ∀w∈F.ctrs,P n (C.raw (F.c w) w)):
  ∃(S:Pchs pchL pchA δ) (C:ℕ->Ch normLoss),
   (∀n,PlacedBy (C n) (S.patch n))∧∀n,∀w∈(S.fam n).ctrs,
    P n ((C n).raw ((S.fam n).c w) w):=by
 choose F C Q hn hd hp ht using h
 have hD (n):δ*(Q n).n^2<=(F n).ctrs.card:=by
  apply le_trans _ (hd n)
  unfold GPatch.n
  gcongr
  exact(Q n).subset
 have hne (n):=(hd n).nonempty hδ ((Nat.zero_le n).trans_lt (hn n))
 exact⟨⟨F,Q,hD,hne,hδ,(by
  refine tendsto_atTop.mpr fun m=>?_
  let b:=(2*(GPatch.outer pchL pchA*m)+1)^2
  filter_upwards[(((tendsto_pow_atTop (by decide:2≠0)).comp (natLim.comp (tendsto_atTop_mono (fun n=>(hn n).le) tendsto_id))).const_mul_atTop hδ).eventually (evGt (b:ℝ))] with n hh
  by_contra! hlt
  have hu:(F n).ctrs.card<=b:=(Q n).ctrBd.trans (by unfold b;gcongr)
  exact(hh.trans_le (hd n)).not_ge (by exact_mod_cast hu))⟩,C,hp,ht⟩
lemma physPchs(sparse:AddSparse) (hδ:0<δ)
  (harb:∀K:ℕ,∃F:Fam,K<F.pts.card∧Dns F δ∧F.clean):
  ∃η:ℝ,0<η∧∃S:Pchs pchL pchA η,PhysSeries S:=by
 let⟨γ,hγ,g⟩:=normalization sparse δ hδ
 have ha K:Available (γ/8) (fun _=>True) K:=by
  let⟨N,hN⟩:=g K
  let⟨F,hn,hd,hc⟩:=harb N
  let⟨G,T,p,R,S,_,hs,hk,hD,hG⟩:=hN F hn.le hd hc
  let⟨H,C,hh,he,hd',hH,_⟩:=selOrientation hG hD hγ
   ((Nat.zero_le K).trans_lt hk)
  exact⟨H,C,he.symm ▸ hk,hh.sepd hs,hd',hH,fun _ _=>trivial⟩
 let⟨η,hη,h⟩:=selRefined (γ/8/2) (by positivity) normLoss
 have hh (P:ℕ->ℝ->Prop) (hP:∀n,Available (γ/8/2) (P n) n):
   ∃(S:Pchs pchL pchA η) (C:ℕ->Ch normLoss),
   (∀n,PlacedBy (C n) (S.patch n))∧∀n,∀w∈(S.fam n).ctrs,
    P n ((C n).raw ((S.fam n).c w) w):=by
  apply pchsWithTest hη
  intro n
  let⟨F,C,hn,hs,hd,hc,hp⟩:=hP n
  let⟨G,D,Q,he,hd',hq,ht⟩:=h F C (P n) ((Nat.zero_le n).trans_lt hn)
   hs hd hc hp
  exact⟨G,D,Q,he.symm ▸ hn,hd',hq,ht⟩
 refine⟨η,hη,?_⟩
 rcases dichotomy ha with⟨k,hk⟩ | hk
 ·let⟨S,C,hc,hh'⟩:=hh (fun _ t=>t<=k) hk
  exact⟨S,C,hc,Or.inl ⟨k,hh'⟩⟩
 ·let⟨S,C,hc,hh'⟩:=hh (fun n t=>n<=t) hk
  exact⟨S,C,hc,Or.inr hh'⟩
end
end Angular
end RC
end

section
open Finset EuclideanGeometry Filter Topology
open scoped Classical
namespace RC
namespace Angular
open FR FR.Arrays
namespace Geom
section
variable{M:ℝ}{a w z:E2}
def coordX(B:ℝ)(x:R2):=(x.1-x.2)/B
def coordY(σ:ℝ)(x:R2):=σ*x.2
def normX(a u:Scl):=a-u
def normY(b u R t Y:Scl):=b+cosRad u-R*t*Y
def along(u x y:Scl):=cosRad u*x+u*y
def across(u x y:Scl):=-u*x+cosRad u*y
structure Pin(B σ m:ℝ) (upper:Bool) (R t μ u Y a b q:Scl):Prop where
 unit:normX a u^2+normY b u R t Y^2=1
 up:upper=true->1/5<=normY b u R t Y
 down:upper=false->normY b u R t Y<=-(1/5)
 slp:along u (normX a u) (normY b u R t Y) =
  -(realVal σ)*q*R*cosRad u*normY b u R t Y
 den:0<realVal B+q
 flat:upper=false->t<=μ*R*(1+q^2)
 lim:St (q/(realVal B+q)) m
variable{Sit Lbl:Type*}
structure Readout(rAt:Sit ->F3 ->Lbl)
  (X:Sit->R2) (m:Lbl->ℝ) where
 B:ℝ
 σ:ℝ
 Bpos:0 < B
 sign:σ^2=1
 R:Scl
 t:Scl
 μ:Scl
 base:Scl
 P:Sit ->Scl
 Y:Sit ->Scl
 u:Sit ->Scl
 a:Lbl ->Scl
 b:Lbl ->Scl
 q:Sit ->F3 ->Scl
 upper:F3 ->Bool
 Rpos:0 < R
 Rlim:Ltd R
 tpos:0 < t
 tlim:Tiny t
 μlim:Tiny μ
 ins:∀e,|u e|<=199/200
 offset:∀e,u e = base + t * P e
 Pval:∀e,St (P e) (coordX B (X e))
 Yval:∀e,St (Y e) (coordY σ (X e))
 pin:∀e r,let i:=rAt e r
  Pin B σ (m i) (upper r) R t μ (u e) (Y e) (a i) (b i) (q e r)
 fixed:∀e f r s,rAt e r = rAt f s ->r = s
 chord:∀e f r,rAt e r = rAt f r ->Ltd (q e r*(P e - P f))
 first:∀e,m (rAt e 0)≠1
 second:∀e,m (rAt e 1)≠1
 third:(∀e,m (rAt e 2)≠1) ∨ ∀e,m (rAt e 2)=1
 top:upper 0 = true ∨ upper 1 = true
namespace Finite
variable(C:Ch M)(o:R2)(v:ℝ)
def k(M:ℝ):=shrink (spdLim M)
def t:=C.S*k M*v
def μ(M v:ℝ):=M*k M*v
def base:=C.T.x C.o-C.p+C.S*k M*coordX (shear M) o
def shift:=C.T.level C.p C.o+C.R*C.S*k M*coordY C.σ o
def P(w:E2):=coordX (shear M) (magnify o v (C.loc w))
def Y(w:E2):=coordY C.σ (magnify o v (C.loc w))
def u(w:E2):=C.T.x w-C.p
def aX(a:E2):=C.T.x a-C.p
def aY(a:E2):=C.T.y a-shift C o-1
lemma kPos(hm:1<=M):0<k M:=shrinkPos (spdLimOne hm)
lemma offset (hv:0<v)(w:E2):u C w=base C o+t C v*P C o v w:=by
 have hb:=shearPos C.one
 have hk:=kPos C.one
 have hs:=C.scale
 change _=_+_*((((C.U w/k M)-o.1)/v -
  ((C.Q w/k M)-o.2)/v)/shear M)
 unfold u base t coordX Ch.U Ch.P
 field_simp
 ring
lemma ny(hv:0<v)(a w:E2):
  aY C o a+Real.sqrt (1-(u C w)^2)-C.R*t C v*Y C o v w =
   C.T.y a-C.T.y w:=by
 have hr:=C.pos
 have hk:=kPos C.one
 have hs:=C.scale
 change _+_-C.R*_*(C.σ*(((C.Q w/k M)-o.2)/v))=_
 unfold aY shift u t coordY Ch.Q Frm.level sag
 field_simp
 linear_combination -(C.T.y w-(1-Real.sqrt (1-(C.T.x w-C.p)^2)) -
  (C.T.y C.o-(1-Real.sqrt (1-(C.T.x C.o-C.p)^2))))*C.σSq
lemma tan(h:Hit C.T a w):
  Real.sqrt (1-(u C w)^2)*(C.T.x a-C.T.x w) +
   u C w*(C.T.y a-C.T.y w) =
  -C.σ*C.raw a w*C.R*Real.sqrt (1-(u C w)^2)*(C.T.y a-C.T.y w):=by
 have hv:Ins (u C w):=refSafe C.param h.window
 have hr:=C.pos
 have hh:=hv.sqrt_pos
 rw[Ch.raw,Arc.slDiff]
 change _=-C.σ*(C.σ *
  (slp ((C.T.carrier a).ax (C.T.x w))-u C w/Real.sqrt (1-(u C w)^2))/C.R) *
  C.R*_*_
 field_simp
 linear_combination Real.sqrt (1-(u C w)^2)*h.slIdentity +
  (slp ((C.T.carrier a).ax (C.T.x w))*Real.sqrt (1-(u C w)^2)-u C w) *
   (C.T.y a-C.T.y w)*C.σSq
lemma tPos(hv:0<v):0<t C v:=mul_pos (mul_pos C.scale (kPos C.one)) hv
lemma flat(hv:0<v) (h:C.Accepted a w) (hu:(C.T.carrier a).upper=false):
  t C v<=μ M v*C.R*(1+C.raw a w^2):=by
 have hm:=zero_le_one.trans C.one
 have hs:C.S<=M*C.R*(1+C.raw a w^2):=by
  apply le_of_mul_le_mul_left _ C.pos
  apply(h.flat hu).trans
  rcases le_total |C.T.tilt C.p a w| C.R with hl | hl
  ·rw[max_eq_left hl]
   linarith only[mulNN hm (mulNN (sqNN C.R) (sqNN (C.raw a w)))]
  ·rw[max_eq_right hl]
   have ht:=pow_le_pow_left₀ (absNN _) ((C.rawBds h.hit).1) 2
   rw[mul_pow,sq_abs (C.raw a w)] at ht
   linarith only[mulLeL ht hm,mulNN hm (sqNN C.R)]
 unfold t μ
 linarith only[mulLeR hs (mul_pos (kPos C.one) hv).le]
lemma level(hv:0<v)(w:E2):
  C.T.level C.p w=shift C o+C.R*t C v*Y C o v w:=by
 have hh:=ny C o v hv w w
 unfold aY u at hh
 unfold Frm.level sag
 linarith
lemma chord(hv:0<v)(hw:Hit C.T a w)(hz:Hit C.T a z)
  (hs:C.T.tilt C.p a w<0↔C.T.tilt C.p a z<0):
  |C.raw a w*(P C o v w-P C o v z)|<=2*grL*|Y C o v w-Y C o v z|:=by
 have hr:=C.pos
 have ht:=tPos C v hv
 have hh:=lvlLo C.param hw hz hs
 have he:C.T.x z-C.T.x w=t C v*(P C o v z-P C o v w):=by
  have hu:=offset C o v hv z
  have hu':=offset C o v hv w
  unfold u at hu hu'
  linarith
 rw[level C o v hv w,level C o v hv z,add_sub_add_left_eq_sub,←mul_sub,he,
  abs_mul,abs_mul,absOfPos ht,absOfPos (mul_pos hr ht),absSubC (P C o v z),
  absSubC (Y C o v z)] at hh
 have hk:=mulLeL hh grLPos.le
 have hu:=mulLeR (C.rawBds hw).2
  (mulNN ht.le (absNN (P C o v w-P C o v z)))
 rw[abs_mul]
 apply le_of_mul_le_mul_right _ (mul_pos hr ht)
 linarith
end Finite
end
section
variable{Sit Lbl:Type*}{δ:ℝ}{S:Pchs pchL pchA δ}
  {rAt:Sit->F3->Lbl}{X:Sit->R2}{m:Lbl->ℝ}
structure Source(S:Pchs pchL pchA δ) where
 C:ℕ->Ch normLoss
 placed:∀n,PlacedBy (C n) (S.patch n)
 third:(∃k:ℕ,∀n:ℕ,∀w∈(S.fam n).ctrs,
   (C n).raw ((S.fam n).c w) w<=k) ∨
  (∀n:ℕ,∀w∈(S.fam n).ctrs,(n:ℝ)<=(C n).raw ((S.fam n).c w) w)
 σ:ℝ
 sign:σ^2=1
 same:∀ᶠ n in U,(C n).σ=σ
 upper:F3->Bool
 top:upper 0=true∨upper 1=true
 roles:∀ᶠ n in U,∀w∈(S.fam n).ctrs,∀r:F3,
  ((C n).T.carrier (port (S.fam n) r w)).upper=upper r
lemma fixBool(f:ℕ->Bool):∃b,∀ᶠ n in U,f n=b:=by
 have he:∀ᶠ n in U,f n=true∨f n=false:=
  .of_forall fun n=>by cases f n <;> simp
 rcases Ultrafilter.eventually_or.mp he with h | h
 ·exact⟨true,h⟩
 ·exact⟨false,h⟩
lemma sourceEx(hs:PhysSeries S):Nonempty (Source S):=by
 have⟨C,hp,ht⟩:=hs
 have hu:∀ᶠ n in U,(C n).σ=1∨(C n).σ=-1:=.of_forall fun n=>by
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw[(C n).σSq,one_pow])
 have hσ:∃σ:ℝ,σ^2=1∧∀ᶠ n in U,(C n).σ=σ:=by
  rcases Ultrafilter.eventually_or.mp hu with h | h
  ·exact⟨1,by norm_num,h⟩
  ·exact⟨-1,by norm_num,h⟩
 have⟨σ,hσ,he⟩:=hσ
 choose a b c hr hab using fun n=>(hp n).prepared.normal.roles
 have⟨i,hi⟩:=fixBool a
 have⟨j,hj⟩:=fixBool b
 have⟨k,hk⟩:=fixBool c
 have⟨n,hi',hj'⟩:=(hi.and hj).exists
 refine⟨C,hp,ht,σ,hσ,he,![i,j,k],?_,?_⟩
 ·change i=true∨j=true
  rw[←hi',←hj']
  exact hab n
 ·filter_upwards[hi,hj,hk] with n hn hm hl
  intro w hw r
  fin_cases r
  ·exact((hr n).first w hw).trans hn
  ·exact((hr n).second w hw).trans hm
  ·exact((hr n).third w hw).trans hl
namespace Source
variable(A:Source S)(B:Blowup S rAt X m)
def q(e:Sit) (r:F3):Scl:=
 seqVal fun n=>(A.C n).raw (B.i (rAt e r) n) (B.z e n)
lemma den(e:Sit)(r:F3):0<realVal (shear normLoss)+A.q B e r:=by
 apply seqValLt.mpr
 filter_upwards[B.site e,B.thru e r] with n hn he
 rw[←he]
 exact((A.placed n).prepared.accepted hn r).allowed.lo (shearPos normLossOne)
include A B
lemma slow(e:Sit) {r:F3} (hr:r=0∨r=1):m (rAt e r)≠1:=by
 have hb:∀ᶠ n in U,|(S.patch n).slp (B.i (rAt e r) n) ((S.patch n).loc (B.z e n)).1| <=
   1/3:=by
  filter_upwards[B.site e,B.thru e r] with n hn he
  rw[←he,(A.placed n).tan _ hn r]
  apply ratioSlBd (shearPos normLossOne)
  rcases hr with rfl | rfl
  ·exact(A.placed n).prepared.first hn
  ·exact(A.placed n).prepared.second hn
 have ht:=le_of_tendsto (B.slp e r).abs hb
 intro he
 rw[he,abs_one] at ht
 norm_num at ht
lemma vertical:
  (∀e,m (rAt e 2)≠1) ∨ ∀e,m (rAt e 2)=1:=by
 let b:=shear normLoss
 have hb:0 < b:=shearPos normLossOne
 rcases A.third with⟨k,hk⟩ | hk
 ·left
  intro e
  have hu:∀ᶠ n in U,(S.patch n).slp (B.i (rAt e 2) n)
    ((S.patch n).loc (B.z e n)).1 <= k/(b+k):=by
   filter_upwards[B.site e,B.thru e 2] with n hn he
   rw[←he,(A.placed n).tan _ hn 2]
   let s:=(A.C n).raw ((S.fam n).c (B.z e n)) (B.z e n)
   have hs:0 <= s:=(A.placed n).prepared.nonneg _ hn
   change s/(b+s) <= _
   rw[div_le_div_iff₀ (by positivity) (by positivity)]
   linarith only[mulLeL (hk _ _ hn) hb.le]
  exact((le_of_tendsto (B.slp e 2) hu).trans_lt ((div_lt_one (by positivity)).mpr (by linarith only[hb]))).ne
 ·right
  intro e
  have he:LimF (fun n=>(A.C n).raw (B.i (rAt e 2) n) (B.z e n)) U atTop:=by
   apply tendsto_atTop_mono' U _ (natLim.mono_left ULe)
   filter_upwards[B.site e,B.thru e 2] with n hn he
   rw[←he]
   exact hk n _ hn
  have h₁:=constLim (x:=1) |>.sub (((tendsto_atTop_mono (fun _ => leAddNNL hb.le) he).inv_tendsto_atTop).const_mul b)
  rw[mul_zero,sub_zero] at h₁
  apply tendsto_nhds_unique (B.slp e 2)
  apply h₁.congr'
  filter_upwards[B.site e,B.thru e 2] with n hn hi
  rw[Pi.inv_apply,←hi,(A.placed n).tan _ hn 2]
  let s:=(A.C n).raw ((S.fam n).c (B.z e n)) (B.z e n)
  have hs:0 <= s:=(A.placed n).prepared.nonneg _ hn
  change 1 - b*(b+s)⁻¹ = s/(b+s)
  field_simp
  ring
end Source
end
section
variable{Sit Lbl:Type*}{δ:ℝ}{S:Pchs pchL pchA δ}
  {rAt:Sit->F3->Lbl}{X:Sit->R2}{m:Lbl->ℝ}
namespace Source
variable(A:Source S)(B:Blowup S rAt X m)
def R:Scl:=seqVal fun n=>(A.C n).R
def t:Scl:=seqVal fun n=>Finite.t (A.C n) (B.scale n)
def μ:Scl:=seqVal fun n=>Finite.μ normLoss (B.scale n)
def base:Scl:=seqVal fun n=>Finite.base (A.C n) (B.origin n)
def P(e:Sit):Scl:=
 seqVal fun n=>Finite.P (A.C n) (B.origin n) (B.scale n) (B.z e n)
def Y(e:Sit):Scl:=
 seqVal fun n=>Finite.Y (A.C n) (B.origin n) (B.scale n) (B.z e n)
def u(e:Sit):Scl:=seqVal fun n=>Finite.u (A.C n) (B.z e n)
def a(i:Lbl):Scl:=seqVal fun n=>Finite.aX (A.C n) (B.i i n)
def b(i:Lbl):Scl:=seqVal fun n=>Finite.aY (A.C n) (B.origin n) (B.i i n)
lemma Rpos:0<A.R:=seqValLt.mpr (.of_forall fun n=>(A.C n).pos)
lemma Rlim:Ltd A.R:=by
 refine⟨_,stSeqVal.mpr (limNn (M:=normLoss*2) (fun n=>(A.C n).pos.le) ?_)⟩
 exact fun n=>(A.placed n).prepared.normal.radBd (S.nonempty n)
lemma tpos:0<A.t B:=seqValLt.mpr (.of_forall fun n=>Finite.tPos _ _ (B.positive n))
lemma tlim:Tiny (A.t B):=by
 have ht:A.t B<=seqVal B.scale:=by
  apply seqValLe.mpr
  apply Eventually.of_forall
  intro n
  exact mul_le_of_le_one_left (B.positive n).le (mul_le_one₀ (A.C n).small
   (Finite.kPos normLossOne).le ((shrinkLe (spdLimOne normLossOne))))
 exact Tiny.ofNnLe (A.tpos B).le ht (stSeqVal.mpr B.shrink)
lemma μlim:Tiny (μ B):=by
 apply stSeqVal.mpr
 simpa[Finite.μ,mul_zero] using B.shrink.const_mul (normLoss*Finite.k normLoss)
lemma offset (e:Sit):A.u B e=A.base B+A.t B*A.P B e:=
 seqValEq.mpr (.of_forall fun n=>Finite.offset _ _ _ (B.positive n) _)
lemma ins(e:Sit):|A.u B e|<=199/200:=by
 rw[u,seqValAbs]
 apply seqValLe.mpr
 filter_upwards[B.site e] with n he
 exact refSafe (A.C n).param ((A.placed n).prepared.normal.patch.window he)
lemma Pval(e:Sit):St (A.P B e) (coordX (shear normLoss) (X e)):=by
 apply stSeqVal.mpr
 apply(((B.locX e).sub (B.locY e)).div_const (shear normLoss)).congr'
 filter_upwards with n
 rw[(A.placed n).loc]
 rfl
lemma Yval(e:Sit):St (A.Y B e) (coordY A.σ (X e)):=by
 apply stSeqVal.mpr
 apply((B.locY e).const_mul A.σ).congr'
 filter_upwards[A.same] with n he
 rw[(A.placed n).loc,←he]
 rfl
lemma pin(e:Sit) (r:F3):let i:=rAt e r
  Pin (shear normLoss) A.σ (m i) (A.upper r) A.R (A.t B) (μ B) (A.u B e) (A.Y B e)
   (A.a B i) (A.b B i) (A.q B e r):=by
 let i:=rAt e r
 let α:=fun n=>(A.C n).T.x (B.i i n)-(A.C n).T.x (B.z e n)
 let β:=fun n=>(A.C n).T.y (B.i i n)-(A.C n).T.y (B.z e n)
 have nx:normX (A.a B i) (A.u B e)=seqVal α:=
  seqValEq.mpr (.of_forall fun _=>subSubR _ _ _)
 have ny:normY (A.b B i) (A.u B e) A.R (A.t B) (A.Y B e)=seqVal β:=
  seqValEq.mpr (.of_forall fun n=>Finite.ny _ _ _ (B.positive n) _ _)
 have hall:∀ᶠ n in U,let a:=B.i i n
   (A.C n).Accepted a (B.z e n)∧((A.C n).T.carrier a).upper=A.upper r:=by
  filter_upwards[B.site e,B.thru e r,A.roles] with n hn hi hr
  dsimp only[i]
  rw[←hi]
  exact⟨(A.placed n).prepared.accepted hn r,hr _ hn r⟩
 refine⟨?_,?_,?_,?_,A.den B e r,?_,(by
  apply stSeqVal.mpr
  apply(B.slp e r).congr'
  filter_upwards[B.site e,B.thru e r] with n hn he
  rw[←he,(A.placed n).tan _ hn r]
  rfl)⟩
 ·rw[nx,ny]
  apply seqValEq.mpr
  filter_upwards[hall] with n hn
  exact(A.C n).T.unitRad hn.1.hit.unit
 ·intro hs
  rw[ny]
  apply seqValLe.mpr
  filter_upwards[hall] with n hn
  exact hn.1.hit.up (hn.2.trans hs)
 ·intro hs
  rw[ny]
  apply seqValLe.mpr
  filter_upwards[hall] with n hn
  have hh:=hn.1.hit.down (hn.2.trans hs)
  change β n<=-((1:ℝ)/5)
  unfold β
  linarith only[hh]
 ·rw[nx,ny]
  apply seqValEq.mpr
  filter_upwards[hall,A.same] with n hn hs
  rw[←hs]
  exact Finite.tan _ hn.1.hit
 ·intro hs
  apply seqValLe.mpr
  filter_upwards[hall] with n hn
  exact Finite.flat _ _ (B.positive n) hn.1 (hn.2.trans hs)
include A B in
lemma fixed(e f:Sit)(r s:F3)(he:rAt e r=rAt f s):r=s:=by
 obtain⟨n,hn,hn',hi,hi'⟩:=
  ((B.site e).and ((B.site f).and ((B.thru e r).and (B.thru f s)))).exists
 rw[he] at hi
 exact portSame (A.placed n).sepd hn hn' (hi.trans hi'.symm)
lemma chord(e f:Sit) (r:F3) (he:rAt e r=rAt f r):
  Ltd (A.q B e r*(A.P B e-A.P B f)):=by
 have hh:Ltd (realVal (2*grL)*|A.Y B e-A.Y B f|):=
  (Ltd.real _).mul ((A.Yval B e).sub (A.Yval B f)).abs.ltd
 apply Ltd.of_le _ hh
 have hu:∀ᶠ n in U,
   |(A.C n).raw (B.i (rAt e r) n) (B.z e n) *
    (Finite.P (A.C n) (B.origin n) (B.scale n) (B.z e n) -
     Finite.P (A.C n) (B.origin n) (B.scale n) (B.z f n))| <=
   2*grL *
    |Finite.Y (A.C n) (B.origin n) (B.scale n) (B.z e n) -
     Finite.Y (A.C n) (B.origin n) (B.scale n) (B.z f n)|:=by
  filter_upwards[B.site e,B.site f,B.thru e r,B.thru f r] with n hn hn' hi hi'
  rw[←he] at hi'
  have hq:=(A.placed n).prepared
  have hu:=hq.normal.patch.portHit hn r
  have hv:=hq.normal.patch.portHit hn' r
  have hs:=hq.side _ hn _ hn' r
  rw[hi] at hu hs
  rw[hi'] at hv hs
  exact Finite.chord _ _ _ (B.positive n) hu hv hs
 have h:=seqValLe.mpr hu
 rw[←seqValAbs] at h
 have hY:|A.Y B e-A.Y B f|=seqVal (fun n =>
    |Finite.Y (A.C n) (B.origin n) (B.scale n) (B.z e n) -
     Finite.Y (A.C n) (B.origin n) (B.scale n) (B.z f n)|):=seqValAbs _
 rw[hY]
 exact h
def readout:Readout rAt X m where
 B:=shear normLoss
 σ:=A.σ
 Bpos:=shearPos normLossOne
 sign:=A.sign
 R:=A.R
 t:=A.t B
 μ:=μ B
 base:=A.base B
 P:=A.P B
 Y:=A.Y B
 u:=A.u B
 a:=A.a B
 b:=A.b B
 q:=A.q B
 upper:=A.upper
 Rpos:=A.Rpos
 Rlim:=A.Rlim
 tpos:=A.tpos B
 tlim:=A.tlim B
 μlim:=μlim B
 ins:=A.ins B
 offset:=A.offset B
 Pval:=A.Pval B
 Yval:=A.Yval B
 pin:=A.pin B
 fixed:=A.fixed B
 chord:=A.chord B
 first:=fun e=>A.slow B e (Or.inl rfl)
 second:=fun e=>A.slow B e (Or.inr rfl)
 third:=A.vertical B
 top:=A.top
end Source
end
end Geom
end Angular
end RC
end

section
open Filter Topology
open scoped Classical
namespace RC.Correction
variable{E F G:Type*}
 [NormedAddCommGroup E][NormedSpace ℝ E]
 [NormedAddCommGroup F][NormedSpace ℝ F]
 [NormedAddCommGroup G][NormedSpace ℝ G]
lemma pseudoinverse(D:E →ₗ[ℝ] F):
  ∃R:F →ₗ[ℝ] E,∀e,D (R (D e))=D e:=by
 have⟨A,hA⟩:=D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
 have⟨B,hB⟩:=D.range.subtype.exists_leftInverse_of_injective D.range.ker_subtype
 refine⟨A.comp B,fun e=>?_⟩
 have hh:B (D e)=D.rangeRestrict e:=LinearMap.congr_fun hB (D.rangeRestrict e)
 rw[LinearMap.comp_apply,hh]
 exact congrArg Subtype.val (LinearMap.congr_fun hA (D.rangeRestrict e))
lemma splitKer(D:E →ₗ[ℝ] G)(J:F →ₗ[ℝ] E)(h:D.ker<=J.range):
  ∃(R:G →ₗ[ℝ] E)(Q:E →ₗ[ℝ] F),
   (∀e,D (R (D e))=D e)∧∀e,R (D e)+J (Q e)=e:=by
 have⟨R,hR⟩:=pseudoinverse D
 have⟨K,hK⟩:=pseudoinverse J
 refine⟨R,K.comp (LinearMap.id-R.comp D),hR,fun e=>?_⟩
 have hm:e-R (D e)∈D.ker:=LinearMap.mem_ker.mpr (by rw[map_sub,hR,sub_self])
 have⟨u,hu⟩:=h hm
 change R (D e)+J (K (e-R (D e)))=e
 rw[←hu,hK,hu,add_sub_cancel]
variable[FiniteDimensional ℝ E]{ι:Type*}{l:Filter ι}
section
variable(A:ι→E →ₗ[ℝ] E)(h:∀e,LimF (fun n=>A n e) l (𝓝 e))
include A h
lemma opLim:
  LimF (fun n=>(A n).toContinuousLinearMap) l (𝓝 (1:E →L[ℝ] E)):=by
 let b:=Module.finBasis ℝ E
 let Φ:(Fin (Module.finrank ℝ E)→E) →ₗ[ℝ](E →L[ℝ] E):=
  LinearMap.toContinuousLinearMap.toLinearMap.comp (b.constr ℝ).toLinearMap
 have he (f:E →ₗ[ℝ] E):Φ (fun i=>f (b i))=f.toContinuousLinearMap:=by
  change LinearMap.toContinuousLinearMap (b.constr ℝ _)=_
  rw[b.constr_self]
 have hid:Φ b=1:=he LinearMap.id
 have ht:=(Φ.continuous_of_finiteDimensional.tendsto b).comp (tendsto_pi_nhds.mpr fun i=>h (b i))
 simpa only[Function.comp_def,he,hid] using ht
lemma solveNearId
  (v:ι→E) (u:E) (hv:LimF v l (𝓝 u)):
  ∃w:ι→E,LimF w l (𝓝 u)∧∀ᶠ n in l,A n (w n)=v n:=by
 let:CompleteSpace E:=FiniteDimensional.complete ℝ E
 let B (n):=(A n).toContinuousLinearMap
 have hb:=opLim A h
 have hu:=hb.eventually (Units.isOpen.eventually_mem isUnit_one)
 have hi:LimF (fun n=>Ring.inverse (B n)) l (𝓝 1):=by
  have hc:ContinuousAt Ring.inverse (1:E →L[ℝ] E):=
   NormedRing.inverse_continuousAt (1:(E →L[ℝ] E)ˣ)
  simpa only[Function.comp_def,Ring.inverse_one] using hc.tendsto.comp hb
 refine⟨fun n=>Ring.inverse (B n) (v n),((continuous_fst.clm_apply continuous_snd).tendsto _).comp (hi.prodMk_nhds hv),?_⟩
 filter_upwards[hu] with n hn
 change(B n*Ring.inverse (B n)) (v n)=v n
 rw[Ring.mul_inverse_cancel _ hn,one_apply_eq_self]
end
variable[FiniteDimensional ℝ G][l.NeBot]
lemma limMemRange(D:E →ₗ[ℝ] G)(J:F →ₗ[ℝ] E)(h:D.ker≤J.range)
  (A:ι→E →ₗ[ℝ] G)(B:ι→F →ₗ[ℝ] E)
  (ha:∀x,LimF (fun n=>A n x) l (𝓝 (D x)))
  (hb:∀x,LimF (fun n=>B n x) l (𝓝 (J x)))
  (c:ι→ℝ)
  (hc:∀z:ι→F,LimF z l (𝓝 0) →
   LimF (fun n=>c n•A n (B n (z n))) l (𝓝 0))
  (x:ι→E)(hx:LimF x l (𝓝 0))(g:G)
  (hg:LimF (fun n=>c n•A n (x n)) l (𝓝 g)):g∈D.range:=by
 let⟨R,Q,hR,hQ⟩:=splitKer D J h
 let W (n):=R.comp D+(B n).comp Q
 have hw (e):LimF (fun n=>W n e) l (𝓝 e):=by
  have ht:=(constLim (x:=R (D e))).add (hb (Q e))
  rw[hQ] at ht
  exact ht
 let⟨y,hy,hy'⟩:=solveNearId W hw x 0 hx
 let Z (n):=LinearMap.id+(A n-D).comp R
 have hz (v:G):LimF (fun n=>Z n v) l (𝓝 v):=by
  have ht:=(constLim (x:=v)).add ((ha (R v)).sub (constLim (x:=D (R v))))
  rw[sub_self,add_zero] at ht
  exact ht
 have hn:=hg.sub (hc _ (by
  simpa only[map_zero,Function.comp_def] using
   (Q.continuous_of_finiteDimensional.tendsto _).comp hy))
 rw[sub_zero] at hn
 let⟨w,hw',hw''⟩:=solveNearId Z hz _ _ hn
 have hi:∀ᶠ n in l,Inj (Z n):=by
  let:CompleteSpace G:=FiniteDimensional.complete ℝ G
  filter_upwards[((opLim Z hz).eventually (Units.isOpen.eventually_mem isUnit_one))] with n hn
  intro a b he
  let C:=(Z n).toContinuousLinearMap
  have hi:=congrArg (fun g:G=>Ring.inverse C g) he
  change(Ring.inverse C*C) a =
   (Ring.inverse C*C) b at hi
  rwa[Ring.inverse_mul_cancel C hn,one_apply_eq_self,one_apply_eq_self] at hi
 apply D.range.closed_of_finiteDimensional.mem_of_tendsto hw'
 filter_upwards[hi,hy',hw''] with n hin he hwv
 refine⟨c n•y n,hin ?_⟩
 rw[hwv,←he,map_smul,map_smul]
 simp only[W,Z,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.id_apply,
  LinearMap.sub_apply,hR,map_add,smul_add]
 module
end RC.Correction
namespace RC.FR
variable{Sit Lbl:Type*}
namespace LineMotion
variable(a:Sit->F3->Lbl)(m:Lbl->ℝ)
abbrev Three:=↥(redrawings a m)×↥(redrawings a m)×↥(redrawings a m)
def test(Y:Sit->R2):((Lbl->ℝ) × (Lbl->ℝ)) →ₗ[ℝ] (Sit->ℝ) where
 toFun w e:=detTest (m∘a e) (fun r=>w.1 (a e r)+w.2 (a e r)*(Y e).1)
 map_add' u v:=by
  ext e
  simp only[detTestEq,Prod.fst_add,Prod.snd_add,Pi.add_apply]
  ring
 map_smul' c w:=by
  ext e
  simp only[detTestEq,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smEqMul,RingHom.id_apply]
  ring
def vary(u v:Lbl->ℝ):Three a m →ₗ[ℝ]((Lbl->ℝ)×(Lbl->ℝ)) where
 toFun q:=(q.1.val+v*q.2.2.val,q.2.1.val+u*q.2.2.val)
 map_add' q r:=by apply Prod.ext <;> simp only[Prod.fst_add,Prod.snd_add,Submodule.coe_add] <;> ring
 map_smul' c q:=by apply Prod.ext <;> simp[smul_add]
lemma testKer{X:Sit->R2}{h:Lbl->ℝ}(hg:GeneratedOne a X m h):
  (test a m X).ker<=(vary a m m h).range:=by
 intro w hw
 let⟨u,hu,v,hv,z,hz,h0,h1⟩:=hg _ _ (fun e=>congrFun (LinearMap.mem_ker.mp hw) e)
 exact⟨(⟨u,hu⟩,⟨v,hv⟩,⟨z,hz⟩),Prod.ext h0.symm h1.symm⟩
def err(Y:Sit->R2)(u v:Lbl->ℝ)(e:Sit)(r:F3):ℝ:=(Y e).2-u (a e r)*(Y e).1-v (a e r)
lemma composition(Y:Sit->R2) (u v:Lbl->ℝ) (q:Three a m) (e:Sit):
  test a m Y (vary a m u v q) e =
  -detTest (m∘a e) (fun r=>err a Y u v e r*q.2.2.val (a e r)):=by
 have h0:=redrawIff.mp q.1.property e
 have h1:=redrawIff.mp q.2.1.property e
 have h2:=redrawIff.mp q.2.2.property e
 change detTest _ (fun r=>(q.1.val+v*q.2.2.val) (a e r) +
  (q.2.1.val+u*q.2.2.val) (a e r)*(Y e).1)=_
 simp[detTestEq,err,Function.comp_apply,Pi.add_apply,Pi.mul_apply] at *
 linear_combination h0+(Y e).1*h1+(Y e).2*h2
lemma res{X:Sit->R2} {h:Lbl->ℝ}
  (hi:Inc a X m h) (Y:Sit->R2) (u v:Lbl->ℝ) (e:Sit):
  test a m Y (h-v,m-u) e=detTest (m∘a e) (err a Y u v e):=by
 have h0:=redrawIff.mp (redrawOff a X m h hi) e
 have h1:=redrawIff.mp (redrawSl a m) e
 change detTest _ (fun r=>(h-v) (a e r)+(m-u) (a e r)*(Y e).1)=_
 simp[err,detTestEq,Pi.sub_apply,Function.comp_apply] at *
 linear_combination h0+(Y e).1*h1
end LineMotion
variable{ι:Type*}{l:Filter ι}[l.NeBot][FinT Sit][FinT Lbl]
  {rAt:Sit->F3->Lbl}{X:Sit->R2}{m h:Lbl->ℝ}
open LineMotion in
set_option maxHeartbeats 800000 in
lemma liftRes(hi:Inc rAt X m h) (hgen:GeneratedOne rAt X m h)
  (Y:ι->Sit->R2) (u v:ι->Lbl->ℝ) (t:ι->ℝ)
  (hX:∀e,LimF (fun n=>Y n e) l (𝓝 (X e)))
  (hm:∀i,LimF (fun n=>u n i) l (𝓝 (m i)))
  (hh:∀i,LimF (fun n=>v n i) l (𝓝 (h i)))
  (W:Sit->F3->ℝ)
  (hr:∀e r,LimF (fun n=>err rAt (Y n) (u n) (v n) e r/t n) l (𝓝 (W e r))):
  ∃f g:Lbl->ℝ,∀e,detTest (m∘rAt e)
   (fun r=>f (rAt e r)+g (rAt e r)*(X e).1)=detTest (m∘rAt e) (W e):=by
 let A (n):=test rAt m (Y n)
 let B (n):=vary rAt m (u n) (v n)
 let x (n):=(h-v n,m-u n)
 let H (e):=detTest (m∘rAt e)
 let z (n e):=(t n)⁻¹•err rAt (Y n) (u n) (v n) e
 have hz (e):LimF (fun n=>z n e) l (𝓝 (W e)):=by
  apply tendsto_pi_nhds.mpr
  intro r
  simpa only[z,Pi.smul_apply,smEqMul,div_eq_mul_inv,mul_comm] using hr e r
 have ha (w):LimF (fun n=>A n w) l (𝓝 (test rAt m X w)):=by
  apply tendsto_pi_nhds.mpr
  intro e
  let f (z:R2) (r):=w.1 (rAt e r)+w.2 (rAt e r)*z.1
  have ht:LimF (fun n=>f (Y n e)) l (𝓝 (f (X e))):=
   tendsto_pi_nhds.mpr fun _ =>
    constLim.add (constLim.mul (hX e).fst_nhds)
  have key:∀ Z:Sit->R2,test rAt m Z w e=detTest (m∘rAt e) (fun r=>w.1 (rAt e r)+w.2 (rAt e r)*(Z e).1):=fun Z=>rfl
  simp only[A,key]
  exact((detTest (m∘rAt e)).continuous_of_finiteDimensional.tendsto _).comp ht
 have hb (q):LimF (fun n=>B n q) l (𝓝 (vary rAt m m h q)):=by
  exact(constLim.add ((tendsto_pi_nhds.mpr hh).mul constLim)).prodMk_nhds
   (constLim.add ((tendsto_pi_nhds.mpr hm).mul constLim))
 have hc (q:ι->Three rAt m) (hq:LimF q l (𝓝 0)):
   LimF (fun n=>(t n)⁻¹•A n (B n (q n))) l (𝓝 0):=by
  apply tendsto_pi_nhds.mpr
  intro e
  have hc':Cts (fun w:Three rAt m=>w.2.2.val∘rAt e):=by
   exact continuous_pi fun r=>(continuous_apply _).comp
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have ht:=(hz e).mul ((hc'.tendsto 0).comp hq)
  change LimF _ _ (𝓝 (W e*0)) at ht
  rw[mul_zero] at ht
  have hu:=((H e).continuous_of_finiteDimensional.tendsto _).comp ht
  rw[map_zero] at hu
  have hw:=hu.neg
  rw[neg_zero] at hw
  refine hw.congr' (Eventually.of_forall fun n=>?_)
  change -(H e) (z n e*((q n).2.2.val∘rAt e)) =
   (t n)⁻¹•test rAt m (Y n) (vary rAt m (u n) (v n) (q n)) e
  unfold z H
  rw[smul_mul_assoc,map_smul,composition,smul_neg]
  rfl
 have hx:LimF x l (𝓝 0):=by
  have h0:=(constLim (x:=h)).sub (tendsto_pi_nhds.mpr hh)
  have h1:=(constLim (x:=m)).sub (tendsto_pi_nhds.mpr hm)
  rw[sub_self] at h0 h1
  exact h0.prodMk_nhds h1
 have hg:LimF (fun n=>(t n)⁻¹•A n (x n)) l (𝓝 (fun e=>H e (W e))):=by
  apply tendsto_pi_nhds.mpr
  intro e
  refine(((H e).continuous_of_finiteDimensional.tendsto _).comp (hz e)).congr'
   (Eventually.of_forall fun n=>?_)
  change H e (z n e)=(t n)⁻¹•test rAt m (Y n) (h-v n,m-u n) e
  unfold H z
  rw[map_smul,res rAt m hi]
 obtain⟨w,hw⟩:=Correction.limMemRange _ _ (testKer rAt m hgen)
  A B ha hb (fun n=>(t n)⁻¹) hc x hx _ hg
 exact⟨w.1,w.2,fun e=>congrFun hw e⟩
lemma ofResLim(hi:Inc rAt X m h) (hgen:GeneratedOne rAt X m h)
  (Y:ι->Sit->R2) (u v:ι->Lbl->ℝ) (t:ι->ℝ)
  (hX:∀e,LimF (fun n=>Y n e) l (𝓝 (X e)))
  (hm:∀i,LimF (fun n=>u n i) l (𝓝 (m i)))
  (hh:∀i,LimF (fun n=>v n i) l (𝓝 (h i)))
  (f g φ:Lbl->ℝ) (a b:Sit->ℝ)
  (hr:∀e r,let i:=rAt e r
   LimF (fun n=>((Y n e).2-u n i*(Y n e).1-v n i)/t n) l
    (𝓝 (f i+g i*(X e).1+φ i*(X e).1^2+(a e+b e*m i)))):
  ∃f' g',QuadSection rAt X m f' g' φ:=by
 let W (e:Sit) (r:F3):=let i:=rAt e r
  f i+g i*(X e).1+φ i*(X e).1^2+(a e+b e*m i)
 obtain⟨j,k,hk⟩:=liftRes hi hgen Y u v t hX hm hh W hr
 refine⟨f-j,g-k,fun e=>?_⟩
 have he:(fun r=>(f-j) (rAt e r)+(g-k) (rAt e r)*(X e).1 +
   φ (rAt e r)*(X e).1^2)=W e-(fun r=>j (rAt e r)+k (rAt e r)*(X e).1) -
   (fun r=>a e+b e*(m∘rAt e) r):=by
  funext r
  simp
  ring
 dsimp only
 rw[he,map_sub,map_sub,hk,detTestAffine,sub_self,sub_zero]
end RC.FR
end

end
