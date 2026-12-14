import Mathlib
import Conjectures.Erdos.P104.Part005

/-
Part of the port of ThVerg/open-math-agents pull request 269990 (commit c19bd9660dc4312f930cf59a0560577b1fa053fa,
Apache License, Version 2.0), modified: comments removed and split into parts. See Conjectures.Erdos.P104.
-/


noncomputable section

section
open Finset EuclideanGeometry Filter Topology
open scoped Classical
namespace RC
namespace Angular
open FR FR.Arrays
namespace Geom
section
section
variable{Sit Lbl:Type*}{rAt:Sit->F3->Lbl}
  {X:Sit->R2}{m h:Lbl->ℝ}
structure Trial(X:Sit->R2) where
 x:Sit->Scl
 y:Sit->Scl
 xval:∀e,St (x e) (X e).1
 yval:∀e,St (y e) (X e).2
def Used(rAt:Sit->F3->Lbl):Prop:=∀i,∃e r,rAt e r=i
def Fits(rAt:Sit->F3->Lbl)(m:Lbl->ℝ)(Y:Trial X)
  (d:Scl)(a b:Sit->ℝ)(i:Lbl)(φ:ℝ):Prop:=∃(M H:Scl)(f g:ℝ),St M (m i) ∧
  ∀e r,rAt e r=i ->
   St ((Y.y e-M*Y.x e-H)/d)
    (f+g*(X e).1+φ*(X e).1^2+(a e+b e*m i))
lemma offVal{x y M H d:Scl}{p q l k z:ℝ}
  (hx:St x p)(hy:St y q)(hl:St M l)(he:q=l*p+k)
  (hd:Tiny d)(hd':d≠0)(hr:St ((y-M*x-H)/d) z):
  St H k:=by
 have hh:=hd.mul_left hr.ltd
 rw[div_mul_cancel₀ _ hd'] at hh
 have ht:=(hy.sub (hl.mul hx)).subTiny hh
 rw[sub_sub_cancel,he,add_sub_cancel_left] at ht
 exact ht
lemma Fits.correct[FinT Sit] [FinT Lbl] (hi:Inc rAt X m h)
  (hg:GeneratedOne rAt X m h) (used:Used rAt)
  {Y:Trial X} {d:Scl} {a b:Sit->ℝ} {φ:Lbl->ℝ}
  (hd:Tiny d) (hd':d≠0) (hf:∀i,Fits rAt m Y d a b i (φ i)):
  ∃f g,QuadSection rAt X m f g φ:=by
 unfold Fits at hf
 choose M H f g hm hr using hf
 have hh (i:Lbl):St (H i) (h i):=by
  obtain⟨e,r,rfl⟩:=used i
  exact offVal (Y.xval e) (Y.yval e) (hm _) (hi e r) hd hd' (hr _ e r rfl)
 choose x hx using fun e=>seqValSurj (Y.x e)
 choose y hy using fun e=>seqValSurj (Y.y e)
 choose u hu using fun i=>seqValSurj (M i)
 choose v hv using fun i=>seqValSurj (H i)
 obtain⟨t,rfl⟩:=seqValSurj d
 refine ofResLim (l:=U) hi hg (fun n e=>(x e n,y e n)) (fun n i=>u i n)
  (fun n i=>v i n) t ?_ ?_ ?_ f g φ a b ?_
 ·intro e
  have hu:=Y.xval e
  have hv:=Y.yval e
  rw[←hx] at hu
  rw[←hy] at hv
  exact(stSeqVal.mp hu).prodMk_nhds (stSeqVal.mp hv)
 ·intro i
  exact stSeqVal.mp (hu i ▸ hm i)
 ·intro i
  exact stSeqVal.mp (hv i ▸ hh i)
 ·intro e r
  have ht:=hr _ e r rfl
  rw[←hu,←hv,←hx,←hy] at ht
  exact stSeqVal.mp ht
def HasRes(rAt:Sit->F3->Lbl)(X:Sit->R2)
  (m h:Lbl->ℝ):Prop:=∃f g φ,QuadSection rAt X m f g φ∧ResCase rAt m h φ
end
section
variable{x y z R t μ u Y a b q:Scl}{M σ l:ℝ}{s:Bool}
lemma stTwo:St 2 2:=St.ofNat 2
lemma stThree:St 3 3:=St.ofNat 3
lemma stFour:St 4 4:=St.ofNat 4
lemma stFive:St 5 5:=St.ofNat 5
lemma stFifth:St (1/5) (1/5):=St.one.div stFive (by norm_num)
lemma stMargin:St (199/200) (199/200):=
 (St.ofNat 199).div (St.ofNat 200) (by norm_num)
lemma ltdUnit(hu:x^2+y^2=1):Ltd x∧Ltd y:=by
 constructor
 ·apply Ltd.of_le _ Ltd.one
  exact le_of_sq_le_sq (by rw[sq_abs];linarith[hu,sqNN y]) zero_le_one
 ·apply Ltd.of_le _ Ltd.one
  exact le_of_sq_le_sq (by rw[sq_abs];linarith[hu,sqNN x]) zero_le_one
lemma sclSign(h:σ^2=1):(realVal σ)^2=1:=by rw[←map_pow,h,map_one]
lemma scalar_pos(h:0<M):0<realVal M:=(St.real M).pos h
namespace Pin
variable(h:Pin M σ l s R t μ u Y a b q)
include h
lemma nx:Ltd (normX a u):=(ltdUnit h.unit).1
lemma ny:Ltd (normY b u R t Y):=(ltdUnit h.unit).2
lemma nyNe:standard (normY b u R t Y)≠0:=by
 cases hs:s
 ·have hh:=h.ny.st.le stFifth.neg (h.down hs)
  linarith
 ·have hh:=stFifth.le h.ny.st (h.up hs)
  linarith
lemma finite(hl:l≠1):St q (M*l/(1-l)):=by
 have he:realVal M*(q/(realVal M+q))/(1-q/(realVal M+q))=q:=by
  have hv:=h.den.ne'
  rw[div_eq_iff ((St.one.sub h.lim).ne (sub_ne_zero.mpr hl.symm))]
  field_simp
  ring
 exact he ▸ (((St.real M).mul h.lim).div (St.one.sub h.lim) (sub_ne_zero.mpr hl.symm))
lemma vertical(hm:0<M) (hl:l=1):q≠0∧Tiny (1/q):=by
 subst l
 have he:=(St.one.sub h.lim).div ((St.real M).mul h.lim) (by positivity)
 have hu:(1-q/(realVal M+q))/(realVal M*(q/(realVal M+q)))=1/q:=by
  have hp:=scalar_pos hm
  have hd:=h.den.ne'
  field_simp
  ring
 rw[hu,sub_self,zero_div] at he
 exact⟨(by
  have hp:=h.lim.pos one_pos
  exact fun he=>by rw[he,zero_div] at hp;exact hp.false),he⟩
end Pin
variable{Sit Lbl:Type*}{rAt:Sit->F3->Lbl}
  {X:Sit->R2}{m:Lbl->ℝ}
namespace Readout
variable(D:Readout rAt X m)
def u₀:=standard D.base
def d₀:=Real.sqrt (1-D.u₀^2)
def sl₀:=D.u₀/D.d₀
lemma uval(e:Sit):St (D.u e) D.u₀:=by
 have ht:=D.tlim.mul (D.Pval e).ltd
 have hb:Ltd D.base:=by
  have he:=((Ltd.of_le (D.ins e) stMargin.ltd)).sub ht.ltd
  rw[D.offset e,add_sub_cancel_right] at he
  exact he
 rw[D.offset]
 exact hb.st.addTiny ht
lemma dval(e:Sit):St (cosRad (D.u e)) D.d₀:=(D.uval e).cosRad
variable[Nonempty Sit]
include D in
lemma baseval:St D.base D.u₀:=by
 let e:=Classical.arbitrary Sit
 have hh:=(D.uval e).subTiny (D.tlim.mul (D.Pval e).ltd)
 rw[D.offset e,add_sub_cancel_right] at hh
 exact hh
lemma basecos:St (cosRad D.base) D.d₀:=D.baseval.cosRad
lemma margin:|D.u₀|<=199/200:=by
 let e:=Classical.arbitrary Sit
 exact(D.uval e).abs.le stMargin (D.ins e)
lemma dsq:D.d₀^2=1-D.u₀^2:=Real.sq_sqrt (Ins.rad D.margin).le
lemma dpos:0<D.d₀:=Ins.sqrt_pos D.margin
lemma basSq:cosRad D.base^2=1-D.base^2:=cosRadSq ((St.one.sub (D.baseval.pow 2)).pos (Ins.rad D.margin)).le
lemma uSq(e:Sit):cosRad (D.u e)^2=1-D.u e^2:=cosRadSq ((St.one.sub ((D.uval e).pow 2)).pos (Ins.rad D.margin)).le
end Readout
end
section
variable{x y u Y a b q R t μ:Scl}{p v c d r B σ l:ℝ}{s:Bool}
lemma Pin.relation(h:Pin B σ l s R t μ u Y a b q) (hu:St u p)
  (hd:St (cosRad u) d) (hr:St R r) (hx:St (normX a u) c)
  (hy:St (normY b u R t Y) v):
  (d*c+p*v)*(1-l)=-σ*B*l*r*d*v:=by
 let L:=q/(realVal B+q)
 have he:along u (normX a u) (normY b u R t Y)*(1-L) =
   -(realVal σ)*(realVal B)*L*R*cosRad u*normY b u R t Y:=by
  rw[h.slp]
  have hh:=h.den.ne'
  unfold L
  field_simp
  ring
 have hh:St (along u (normX a u) (normY b u R t Y)*(1-L))
   ((d*c+p*v)*(1-l)):=((hd.mul hx).add (hu.mul hy)).mul (St.one.sub h.lim)
 rw[he] at hh
 exact hh.unique ((((((St.real σ).neg.mul (St.real B)).mul h.lim).mul hr).mul hd).mul hy)
variable{Sit Lbl:Type*}{rAt:Sit->F3->Lbl}
  {X:Sit->R2}{m:Lbl->ℝ}
namespace Readout
variable(D:Readout rAt X m)
def r₀:=standard D.R
def physY(e:Sit):=((D.u e+D.base)/(cosRad (D.u e)+cosRad D.base))*D.P e+D.R*D.Y e
def ctrX(i:Lbl):=D.a i-D.base
def ctrY(i:Lbl):=D.b i+cosRad D.base
lemma Rval:St D.R D.r₀:=D.Rlim.st
lemma Rnonneg:0<=D.r₀:=St.zero.le D.Rval D.Rpos.le
lemma ctr_X(e:Sit) (i:Lbl):
  D.ctrX i=normX (D.a i) (D.u e)+D.t*D.P e:=by
 rw[normX,D.offset e,ctrX]
 ring
lemma Xval(e:Sit) (j:F3):let i:=rAt e j
  St (D.ctrX i) (standard (normX (D.a i) (D.u e))):=by
 dsimp only
 rw[ctr_X D e]
 exact(D.pin e j).nx.st.addTiny (D.tlim.mul (D.Pval e).ltd)
variable[Nonempty Sit]
lemma phys_Y(e:Sit):
  D.t*D.physY e=cosRad D.base-cosRad (D.u e)+D.R*D.t*D.Y e:=by
 have hh:=add_pos ((D.dval e).pos D.dpos) (D.basecos.pos D.dpos)
 have hs:D.t*D.P e=D.u e-D.base:=by rw[(D.offset e)];ring
 unfold physY
 field_simp
 linear_combination (D.u e+D.base)*hs+D.uSq e-D.basSq
lemma physYval(e:Sit):
  St (D.physY e) (D.sl₀*coordX D.B (X e)+D.r₀*coordY D.σ (X e)):=by
 have hu:=((D.uval e).add D.baseval).div ((D.dval e).add D.basecos)
  (add_pos D.dpos D.dpos).ne'
 have he:(D.u₀+D.u₀)/(D.d₀+D.d₀)=D.sl₀:=by
  unfold sl₀
  rw[←two_mul,←two_mul]
  exact mul_div_mul_left _ _ (by norm_num)
 rw[he] at hu
 exact(hu.mul (D.Pval e)).add (D.Rval.mul (D.Yval e))
lemma ctr_Y(e:Sit) (i:Lbl):
  D.ctrY i=normY (D.b i) (D.u e) D.R D.t (D.Y e)+D.t*D.physY e:=by simp[normY,D.phys_Y,ctrY]
lemma Ycontact(e:Sit) (j:F3):let i:=rAt e j
  St (D.ctrY i) (standard (normY (D.b i) (D.u e) D.R D.t (D.Y e))):=by
 dsimp only
 rw[ctr_Y D e]
 exact(D.pin e j).ny.st.addTiny (D.tlim.mul (D.physYval e).ltd)
def linScl:=D.σ*D.r₀*D.B
def ζ(i:Lbl):=D.ctrX i+realVal D.sl₀*D.ctrY i
def weight(i:Lbl):=realVal D.linScl*D.ctrY i-D.ζ i
def normPoly(i:Lbl):=(1-m i)^2+(D.sl₀+(D.linScl-D.sl₀)*m i)^2
omit [Nonempty Sit] in
lemma linSclNe(hr:0<D.r₀):D.linScl≠0:=by
 have hs:D.σ≠0:=fun h=>by have he:=D.sign;rw[h] at he;norm_num at he
 exact mul_ne_zero (mul_ne_zero hs hr.ne') D.Bpos.ne'
lemma dirSq{p q l f m z L:ℝ}(h:p^2+q^2=1)
  (hz:z=p+l*q)(hL:L=f*q-z)(he:z+m*L=0):
  L^2*((1-m)^2+(l+(f-l)*m)^2)=f^2:=by grind
lemma projection(hr:0<D.r₀) (e:Sit) (j:F3):let i:=rAt e j
  St (D.weight i) (standard (D.weight i))∧standard (D.weight i)≠0 ∧
  St (-D.ζ i/D.weight i) (m i) ∧
  standard (D.weight i)^2*D.normPoly i=D.linScl^2:=by
 let i:=rAt e j
 let p:=standard (normX (D.a i) (D.u e))
 let q:=standard (normY (D.b i) (D.u e) D.R D.t (D.Y e))
 let z:=p+D.sl₀*q
 let L:=D.linScl*q-z
 have hy:St (D.ctrY i) q:=D.Ycontact e j
 have hz:St (D.ζ i) z:=(D.Xval e j).add ((St.real _).mul hy)
 have hL:St (D.weight i) L:=((St.real _).mul hy).sub hz
 have hu:=D.pin e j
 dsimp only at hu
 have hpq:p^2+q^2=1:=by
  have hh:=(hu.nx.st.pow 2).add (hu.ny.st.pow 2)
  rw[hu.unit] at hh
  exact hh.unique St.one
 have he:z+m i*L=0:=by
  have he:=hu.relation (D.uval e) (D.dval e) D.Rval hu.nx.st hu.ny.st
  change(D.d₀*p+D.u₀*q)*(1-m i)=-D.σ*D.B*m i*D.r₀*D.d₀*q at he
  have hd:=D.dpos
  unfold L z sl₀ linScl
  field_simp
  linarith only[he]
 have hq:L^2*D.normPoly i=D.linScl^2:=
  dirSq hpq (z:=z) (L:=L) rfl rfl he
 have hl:L≠0:=by
  intro h₀
  rw[h₀,zero_pow (by decide:2≠(0:ℕ)),zero_mul] at hq
  exact(pow_ne_zero 2 (D.linSclNe hr)) hq.symm
 have hm:-z/L=m i:=(div_eq_iff hl).mpr (by linarith only[he])
 dsimp only
 change St (D.weight i) (standard (D.weight i))∧_
 rw[hL.standard]
 exact⟨hL,hl,hm ▸ (hz.neg.div hL hl),hq⟩
end Readout
end
section
variable{Sit Lbl:Type*}{rAt:Sit->F3->Lbl}
  {X:Sit->R2}{m h:Lbl->ℝ}
namespace Readout
variable(D:Readout rAt X m)
def linY(e:Sit):=realVal D.B*(D.physY e-realVal D.sl₀*D.P e)/realVal D.linScl
def linH(i:Lbl):=realVal D.B*(D.ctrX i^2+D.ctrY i^2-1)/(2*D.t*D.weight i)
def ordinaryCoeff(i:Lbl):=D.normPoly i/(2*D.B*standard (D.weight i))
variable[Nonempty Sit]
lemma linYval(hr:0<D.r₀) (e:Sit):St (D.linY e) (X e).2:=by
 have hh:=((St.real D.B).mul ((D.physYval e).sub
  ((St.real D.sl₀).mul (D.Pval e)))).div (St.real _) (D.linSclNe hr)
 have he:D.B*(D.sl₀*coordX D.B (X e)+D.r₀*coordY D.σ (X e) -
   D.sl₀*coordX D.B (X e))/D.linScl=(X e).2:=by
  rw[div_eq_iff (D.linSclNe hr)]
  unfold coordY linScl
  ring
 rw[he] at hh
 exact hh
def ordinaryTrial(hr:0<D.r₀):Trial X where
 x e:=realVal D.B*D.P e+D.linY e
 y e:=D.linY e
 xval e:=by
  have hh:=((St.real D.B).mul (D.Pval e)).add (D.linYval hr e)
  rw[coordX,mul_div_cancel₀ _ D.Bpos.ne',sub_add_cancel] at hh
  exact hh
 yval:=D.linYval hr
lemma ordinaryErr(hr:0<D.r₀)(e:Sit)(j:F3):let i:=rAt e j
  ((D.ordinaryTrial hr).y e-(-D.ζ i/D.weight i)*(D.ordinaryTrial hr).x e-D.linH i) /
   D.t=realVal D.B*(D.P e^2+D.physY e^2)/(2*D.weight i):=by
 let i:=rAt e j
 have ht:=D.tpos
 have hw:D.weight i≠0:=(D.projection hr e j).1.ne (D.projection hr e j).2.1
 have hl:=(St.real D.linScl).ne (D.linSclNe hr)
 have hc:realVal D.linScl*D.linY e =
   realVal D.B*(D.physY e-realVal D.sl₀*D.P e):=mul_div_cancel₀ _ hl
 have he:D.weight i*D.linY e+D.ζ i*(realVal D.B*D.P e+D.linY e) =
   realVal D.B*(D.ctrX i*D.P e+D.ctrY i*D.physY e):=by
  unfold weight ζ
  linear_combination D.ctrY i*hc
 have hh:let i:=rAt e j
   D.ctrX i*D.P e+D.ctrY i*D.physY e -
    (D.ctrX i^2+D.ctrY i^2-1)/(2*D.t) =
   D.t*(D.P e^2+D.physY e^2)/2:=by
  dsimp only
  rw[ctr_X D e,ctr_Y D e]
  have ht:=D.tpos
  field_simp
  linear_combination -(D.pin e j).unit
 dsimp only at hh
 change(D.linY e-(-D.ζ i/D.weight i)*(realVal D.B*D.P e+D.linY e) -
  D.linH i)/D.t=realVal D.B*(D.P e^2+D.physY e^2)/(2*D.weight i)
 unfold linH
 field_simp
 field_simp at hh
 linear_combination 2*D.t*he+realVal D.B*hh
lemma ordinaryFit(hr:0<D.r₀) (hi:Inc rAt X m h) (used:Used rAt)
  (i:Lbl):
  Fits rAt m (D.ordinaryTrial hr) D.t (fun _=>0) (fun _=>0) i (D.ordinaryCoeff i):=by
 let⟨e,j,he⟩:=used i
 have hw:=D.projection hr e j
 dsimp only at hw
 rw[he] at hw
 let k:=D.linScl-D.sl₀
 let f:=(h i)^2*(1+k^2)/(2*D.B*standard (D.weight i))
 let g:=2*h i*(-(1-m i)+k*(D.sl₀+k*m i)) /
  (2*D.B*standard (D.weight i))
 refine⟨-D.ζ i/D.weight i,D.linH i,f,g,hw.2.2.1,?_⟩
 intro z r hz
 have hh:=D.ordinaryErr hr z r
 dsimp only at hh
 rw[hz] at hh
 rw[hh]
 have hline:=hi z r
 rw[hz] at hline
 convert (((St.real D.B).mul (((D.Pval z).pow 2).add ((D.physYval z).pow 2))).div
  (stTwo.mul hw.1) (mul_ne_zero (by norm_num) hw.2.1)) using 1
 unfold ordinaryCoeff f g k normPoly coordX coordY linScl
 rw[hline]
 have hp:=D.Bpos
 have hn:=hw.2.1
 field_simp
 ring
lemma ordinary[FinT Sit] [FinT Lbl] (hr:0<D.r₀) (hi:Inc rAt X m h)
  (hg:GeneratedOne rAt X m h) (used:Used rAt):HasRes rAt X m h:=by
 let⟨f,g,hs⟩:=Fits.correct hi hg used D.tlim D.tpos.ne' (D.ordinaryFit hr hi used)
 let k:=D.linScl-D.sl₀
 refine⟨f,g,D.ordinaryCoeff,hs,.ordinary (1+D.sl₀^2) (2*(D.sl₀*k-1))
  (1+k^2) (4*D.B^2*D.linScl^2) ?_ ?_ ?_⟩
 ·have hb:=D.Bpos
  have hl:=D.linSclNe hr
  positivity
 ·have hl:=sq_pos_of_ne_zero (D.linSclNe hr)
  unfold k
  linarith
 ·intro i
  let⟨e,j,he⟩:=used i
  have hw:=D.projection hr e j
  dsimp only at hw
  rw[he] at hw
  have heq:1+D.sl₀^2+2*(D.sl₀*k-1)*m i+(1+k^2)*(m i)^2 =
    D.normPoly i:=by unfold k normPoly;ring
  rw[heq,←hw.2.2.2,ordinaryCoeff]
  have hn:=hw.2.1
  have hp:=D.Bpos
  field_simp
  ring
end Readout
end
section
variable{x y u d:Scl}{p q:ℝ}
lemma cosRadCompare(hx:cosRad x^2=1-x^2)(hy:d^2=1-y^2)
  (hp:0<cosRad x+d):
  d-cosRad x=(x-y)*(x+y)/(cosRad x+d):=by grind
lemma stUnitCos(hx:Tiny x)(hd:St d 1)(he:d^2=1-x^2):
  cosRad x=d:=by
 rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.cosRadSq.trans he.symm) with h | h
 ·exact h
 ·linarith[hx.cosRad.pos one_pos,hd.pos one_pos,h]
variable{Sit Lbl:Type*}{rAt:Sit->F3->Lbl}
  {X:Sit->R2}{m:Lbl->ℝ}
namespace Readout
variable(D:Readout rAt X m)
def c:=cosRad D.base
def r:=D.c^2*D.R
def scale:=D.t/D.c
def θ:=D.r*D.scale
def arcX(e:Sit):=D.c*D.u e-D.base*cosRad (D.u e)
def arcD(e:Sit):=D.c*cosRad (D.u e)+D.base*D.u e
def siteX(e:Sit):=D.arcX e+D.base*D.R*D.t*D.Y e
def siteY(e:Sit):=1-D.arcD e+D.c*D.R*D.t*D.Y e
def horiz(e:Sit):=D.siteX e/D.scale
def vert(e:Sit):=(D.siteY e-1+cosRad (D.siteX e))/D.θ
def A(i:Lbl):=D.c*D.a i+D.base*D.b i
def H(i:Lbl):=1-D.base*D.a i+D.c*D.b i
def Xdir(e:Sit)(i:Lbl):=D.A i-D.siteX e
def Ydir(e:Sit)(i:Lbl):=D.H i-D.siteY e
def tang(e:Sit) (i:Lbl):=
 along (D.siteX e) (D.Xdir e i) (D.Ydir e i)
def norm(e:Sit) (i:Lbl):=
 across (D.siteX e) (D.Xdir e i) (D.Ydir e i)
variable[Nonempty Sit]
lemma cval:St D.c D.d₀:=D.basecos
lemma cpos:0<D.c:=D.cval.pos D.dpos
lemma csq:D.c^2+D.base^2=1:=by rw[c,D.basSq];ring
lemma rPos:0<D.r:=mul_pos (sq_pos_of_pos D.cpos) D.Rpos
lemma sclPos:0<D.scale:=div_pos D.tpos D.cpos
lemma θPos:0<D.θ:=mul_pos D.rPos D.sclPos
lemma rTiny(hr:D.r₀=0):Tiny D.r:=
 Tiny.mul_left (show Tiny D.R by have h:=D.Rval;rw[hr] at h;exact h) (D.cval.pow 2).ltd
lemma sclTiny:Tiny D.scale:=D.tlim.div D.cval D.dpos.ne'
lemma θEq:D.θ=D.c*D.R*D.t:=by
 have hc:=D.cpos
 unfold θ r scale
 field_simp
lemma θTiny:Tiny D.θ:=by
 rw[D.θEq]
 exact D.tlim.mul_left (D.cval.ltd.mul D.Rlim)
lemma arcXTiny(e:Sit):Tiny (D.arcX e):=by
 have hh:=(D.cval.mul (D.uval e)).sub (D.baseval.mul (D.dval e))
 rw[mul_comm D.d₀,sub_self] at hh
 exact hh
lemma arcSq(e:Sit):D.arcD e^2=1-D.arcX e^2:=by
 unfold arcD arcX
 linear_combination (cosRad (D.u e)^2+D.u e^2)*D.csq+D.uSq e
lemma xTiny(e:Sit):Tiny (D.siteX e):=(D.arcXTiny e).add ((D.tlim.mul_left (D.baseval.ltd.mul D.Rlim)).mul (D.Yval e).ltd)
lemma X_eq(e:Sit):D.siteX e=D.scale*D.horiz e:=(mul_div_cancel₀ _ D.sclPos.ne').symm
lemma YEq(e:Sit):
  D.siteY e=1-cosRad (D.siteX e)+D.θ*D.vert e:=by
 rw[vert,mul_div_cancel₀ _ D.θPos.ne']
 ring
lemma horizEq(e:Sit):
  D.horiz e=D.c*(D.c*D.P e+D.base*D.physY e):=by
 have hc:=D.cpos
 have ht:=D.tpos
 have he:D.siteX e=D.t*(D.c*D.P e+D.base*D.physY e):=by
  unfold siteX arcX
  unfold c
  linear_combination cosRad D.base*D.offset e-D.base*(D.phys_Y e)
 rw[horiz,he,scale]
 field_simp
lemma horizVal(hr:D.r₀=0) (e:Sit):St (D.horiz e) (coordX D.B (X e)):=by
 rw[D.horizEq]
 have hh:=D.cval.mul ((D.cval.mul (D.Pval e)).add (D.baseval.mul (D.physYval e)))
 rw[hr,zero_mul,add_zero,sl₀] at hh
 convert hh using 1
 have hp:=D.dpos
 field_simp
 linear_combination -(coordX D.B (X e))*D.dsq
lemma xStep(e:Sit):
  D.siteX e-D.arcX e=D.θ*(D.base/D.c*D.Y e):=by
 have hc:=D.cpos
 rw[siteX,D.θEq]
 field_simp
 ring
lemma xShift(e:Sit):Ltd ((D.siteX e-D.arcX e)/D.θ):=by
 rw[D.xStep,mul_div_cancel_left₀ _ D.θPos.ne']
 exact((D.baseval.div D.cval D.dpos.ne').mul (D.Yval e)).ltd
lemma dShift(e:Sit):
  Tiny ((D.arcD e-cosRad (D.siteX e))/D.θ):=by
 have hd:=(D.xTiny e).cosRad
 have hu:=by
  have hh:=(D.cval.mul (D.dval e)).add (D.baseval.mul (D.uval e))
  rw[←sq,←sq,D.dsq,sub_add_cancel] at hh
  exact hh
 have hp:=add_pos (hd.pos one_pos) (hu.pos one_pos)
 rw[cosRadCompare (D.xTiny e).cosRadSq (D.arcSq e) hp]
 have hx:=((D.xTiny e).add (D.arcXTiny e)).mul_left (D.xShift e)
 rw[div_right_comm,mul_div_right_comm]
 exact hx.div (hd.add hu) (by norm_num)
lemma vertVal(e:Sit):St (D.vert e) (coordY D.σ (X e)):=by
 have he:D.vert e=D.Y e-(D.arcD e-cosRad (D.siteX e))/D.θ:=by
  have ht:=D.θPos
  rw[vert,siteY,←D.θEq]
  field_simp
  ring
 rw[he]
 exact(D.Yval e).subTiny (D.dShift e)
omit [Nonempty Sit] in
lemma rotated_X(e:Sit) (i:Lbl):
  D.Xdir e i=D.c*normX (D.a i) (D.u e) +
   D.base*normY (D.b i) (D.u e) D.R D.t (D.Y e):=by
 unfold Xdir A siteX arcX normX normY
 ring
omit [Nonempty Sit] in
lemma rotated_Y(e:Sit) (i:Lbl):
  D.Ydir e i=-D.base*normX (D.a i) (D.u e) +
   D.c*normY (D.b i) (D.u e) D.R D.t (D.Y e):=by
 unfold Ydir H siteY arcD normX normY
 ring
lemma normUnit(e:Sit)(j:F3):let i:=rAt e j
  D.Xdir e i^2+D.Ydir e i^2=1:=by
 dsimp only
 rw[rotated_X,rotated_Y]
 have hu:=(D.pin e j).unit
 linear_combination (D.c^2+D.base^2)*hu+D.csq
lemma tangUnit(e:Sit)(j:F3):let i:=rAt e j
  D.tang e i^2+D.norm e i^2=1:=by
 dsimp only
 unfold tang norm along across
 have hu:=D.normUnit e j
 dsimp only at hu
 linear_combination (D.Xdir e (rAt e j)^2+D.Ydir e (rAt e j)^2) *
  (D.xTiny e).cosRadSq+hu
lemma xdir(e:Sit)(i:Lbl):
  D.Xdir e i=cosRad (D.siteX e)*D.tang e i-D.siteX e*D.norm e i:=by
 unfold tang norm along across
 linear_combination -D.Xdir e i*(D.xTiny e).cosRadSq
lemma ydir(e:Sit)(i:Lbl):
  D.Ydir e i=D.siteX e*D.tang e i+cosRad (D.siteX e)*D.norm e i:=by
 unfold tang norm along across
 linear_combination -D.Ydir e i*(D.xTiny e).cosRadSq
lemma normLtd(e:Sit)(j:F3):let i:=rAt e j
  Ltd (D.Xdir e i)∧Ltd (D.Ydir e i):=ltdUnit (D.normUnit e j)
lemma dirLtd(e:Sit)(j:F3):let i:=rAt e j
  Ltd (D.tang e i)∧Ltd (D.norm e i):=ltdUnit (D.tangUnit e j)
lemma refTan(e:Sit) (i:Lbl):
  D.arcD e*D.Xdir e i+D.arcX e*D.Ydir e i =
   along (D.u e) (normX (D.a i) (D.u e)) (normY (D.b i) (D.u e) D.R D.t (D.Y e)):=by
 rw[rotated_X,rotated_Y]
 unfold arcD arcX along
 linear_combination (cosRad (D.u e)*normX (D.a i) (D.u e) +
  D.u e*normY (D.b i) (D.u e) D.R D.t (D.Y e))*D.csq
def fac(e:Sit) (i:Lbl):=
 -(realVal D.σ)*cosRad (D.u e)*normY (D.b i) (D.u e) D.R D.t (D.Y e)/D.c^2
lemma tangErr(e:Sit)(j:F3):let i:=rAt e j
  Tiny (D.tang e i/D.r-D.q e j*D.fac e i):=by
 let i:=rAt e j
 have h₂:=(D.xShift e).mul (D.normLtd e j).2
 have ht:=D.sclTiny.mul (h₂.sub ((D.dShift e).ltd.mul (D.normLtd e j).1))
 have he:D.r*(D.q e j*D.fac e i)=D.arcD e*D.Xdir e i+D.arcX e*D.Ydir e i:=by
  rw[D.refTan,(D.pin e j).slp]
  have hc:=D.cpos
  unfold r fac
  field_simp
  ring
 dsimp only
 convert ht using 1
 have hr:=D.rPos
 have hs:=D.sclPos
 unfold θ tang along
 field_simp
 linear_combination -he
lemma nyRotate(e:Sit) (i:Lbl):
  normY (D.b i) (D.u e) D.R D.t (D.Y e) =
   D.base*D.Xdir e i+D.c*D.Ydir e i:=by
 rw[rotated_X,rotated_Y]
 linear_combination -normY (D.b i) (D.u e) D.R D.t (D.Y e)*D.csq
end Readout
end
section
variable{Sit Lbl:Type*}{rAt:Sit->F3->Lbl}
  {X:Sit->R2}{m:Lbl->ℝ}
def branch(s:Bool):ℝ:=if s then 1 else -1
def normSl(B σ m:ℝ):=-σ*B*m/(1-m)
def intercept(σ m h:ℝ):=σ*h/(1-m)
namespace Readout
variable[Nonempty Sit](D:Readout rAt X m)
lemma facVal(e:Sit) (j:F3):let i:=rAt e j
  St (D.fac e i) (-D.σ*D.d₀ *
   standard (normY (D.b i) (D.u e) D.R D.t (D.Y e))/D.d₀^2):=
 ((((St.real D.σ).neg.mul (D.dval e)).mul (D.pin e j).ny.st).div
  (D.cval.pow 2) (pow_ne_zero _ D.dpos.ne'))
lemma facNonzero(e:Sit) (j:F3):let i:=rAt e j
  standard (D.fac e i)≠0:=by
 dsimp only
 rw[(D.facVal e j).standard]
 exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by
  intro he
  have hu:=D.sign
  rw[he] at hu
  norm_num at hu)) D.dpos.ne')
  (D.pin e j).nyNe) (pow_ne_zero _ D.dpos.ne')
lemma turnYVal(e:Sit) (j:F3):let i:=rAt e j
  St (D.Ydir e i) (standard (D.norm e i)):=by
 let i:=rAt e j
 have hh:=D.dirLtd e j
 dsimp only at hh ⊢
 rw[ydir]
 have hr:=((D.xTiny e).st.mul hh.1.st).add ((D.xTiny e).cosRad.mul hh.2.st)
 rw[zero_mul,zero_add,one_mul] at hr
 exact hr
lemma turnXTiny(e:Sit)(i:Lbl)(hv:Ltd (D.norm e i))
  (ht:Tiny (D.tang e i)):Tiny (D.Xdir e i):=by
 rw[xdir]
 exact(ht.mul_left (D.xTiny e).cosRad.ltd).sub ((D.xTiny e).mul hv)
section
variable(e:Sit)(j:F3)(ht:Tiny (D.tang e (rAt e j)))
include e j ht
lemma nyOfSmall:
  let i:=rAt e j
  St (normY (D.b i) (D.u e) D.R D.t (D.Y e)) (D.d₀*standard (D.norm e i)):=by
 dsimp only
 rw[D.nyRotate,add_comm]
 exact(D.cval.mul (D.turnYVal e j)).addTiny
  ((D.turnXTiny e _ (D.dirLtd e j).2 ht).mul_left D.baseval.ltd)
lemma normSign:
  St (D.norm e (rAt e j)) (branch (D.upper j)):=by
 have hv:=(D.dirLtd e j).2.st
 have hh:=(ht.st.pow 2).add (hv.pow 2)
 rw[D.tangUnit e j,zero_pow (by decide:2≠0),zero_add] at hh
 have he:=hh.unique St.one
 have hn:=D.nyOfSmall e j ht
 have hp:=D.dpos
 rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans (one_pow 2).symm) with hu | hu
 ·have hs:D.upper j=true:=by
   by_contra! h
   have hk:=hn.le stFifth.neg ((D.pin e j).down (Bool.eq_false_iff.mpr h))
   rw[hu] at hk
   linarith
  rw[branch,if_pos hs,←hu]
  exact hv
 ·have hs:D.upper j=false:=by
   by_contra! h
   have hk:=stFifth.le hn ((D.pin e j).up (Bool.eq_true_of_not_eq_false h))
   rw[hu] at hk
   linarith
  rw[branch,hs,if_neg (by decide),←hu]
  exact hv
end
lemma loScl(e:Sit) (j:F3) (hm:m (rAt e j)≠1)
  (hu:D.upper j=false):Tiny (D.scale/D.r):=by
 convert ((Tiny.ofNnLe (div_pos D.tpos D.Rpos).le
  (show D.t/D.R<=D.μ*(1+D.q e j^2) from
   (div_le_iff₀ D.Rpos).mpr (by linarith[((D.pin e j).flat hu)]))
  (D.μlim.mul (Ltd.one.add (((D.pin e j).finite hm).pow 2).ltd))).div (D.cval.pow 3) (pow_ne_zero _ D.dpos.ne')) using 1
 unfold scale r
 ring
section
variable(hr:D.r₀=0)(e:Sit)(j:F3)(hm:m (rAt e j)≠1)
include hr e j hm
lemma finTang:
  St (D.tang e (rAt e j)/D.r)
   (branch (D.upper j)*normSl D.B D.σ (m (rAt e j))):=by
 have hh:=(D.tangErr e j).stOfSub (((D.pin e j).finite hm).mul (D.facVal e j))
 have ht:Tiny (D.tang e (rAt e j)):=by
  have ht:=(D.rTiny hr).mul_left hh.ltd
  rw[div_mul_cancel₀ _ D.rPos.ne'] at ht
  exact ht
 have hn:=(D.nyOfSmall e j ht).standard
 rw[(D.normSign e j ht).standard] at hn
 rw[hn] at hh
 convert hh using 1
 unfold normSl
 have hp:=D.dpos
 field_simp
lemma finTiny:Tiny (D.tang e (rAt e j)):=by
 have hh:=(D.rTiny hr).mul_left (D.finTang hr e j hm).ltd
 rwa[div_mul_cancel₀ _ D.rPos.ne'] at hh
lemma fin_A:
  St (D.A (rAt e j)/D.r) (branch (D.upper j)*normSl D.B D.σ (m (rAt e j))):=by
 let i:=rAt e j
 have hs:=D.finTang hr e j hm
 have ht:=D.finTiny hr e j hm
 have hv:=D.normSign e j ht
 have hh:Tiny (D.siteX e*(1-D.norm e i)/D.r):=by
  cases hu:D.upper j
  ·have h₁:=(D.loScl e j hm hu).mul (D.horizVal hr e).ltd
   convert (h₁.mul (Ltd.one.sub hv.ltd)) using 1
   rw[D.X_eq e]
   ring
  ·rw[hu,branch,if_pos rfl] at hv
   have hp:=(St.one.add hv).pos (by norm_num)
   have h₁:=hs.mul ht.st
   rw[mul_zero] at h₁
   convert ((D.xTiny e).mul (h₁.div (St.one.add hv) (by norm_num)).ltd) using 1
   have hunit:=D.tangUnit e j
   dsimp only at hunit
   have hR:=D.rPos
   unfold i
   field_simp
   linear_combination -D.siteX e*hunit
 have he:D.A i/D.r=cosRad (D.siteX e)*(D.tang e i/D.r) +
   D.siteX e*(1-D.norm e i)/D.r:=by
  have hu:=D.xdir e i
  unfold Xdir at hu
  rw[←div_left_inj' D.rPos.ne'] at hu
  linear_combination hu
 have h₃:=((D.xTiny e).cosRad.mul hs).addTiny hh
 rw[one_mul] at h₃
 rw[he]
 exact h₃
lemma ATiny:
  Tiny (D.A (rAt e j)):=by
 have hh:=(D.rTiny hr).mul_left (D.fin_A hr e j hm).ltd
 rwa[div_mul_cancel₀ _ D.rPos.ne'] at hh
lemma fin_Ydir:
  D.Ydir e (rAt e j) =
   realVal (branch (D.upper j))*cosRad (D.siteX e-D.A (rAt e j)):=by
 have hv:=D.turnYVal e j
 dsimp only at hv
 rw[(D.normSign e j (D.finTiny hr e j hm)).standard] at hv
 have hx:=(D.xTiny e).sub (D.ATiny hr e j hm)
 have he:D.Ydir e (rAt e j)^2=1-(D.siteX e-D.A (rAt e j))^2:=by
  have hh:=D.normUnit e j
  dsimp only[Xdir] at hh
  linarith[hh]
 cases hu:D.upper j
 ·rw[hu] at hv
  simp[branch,(stUnitCos hx (by simpa[branch] using hv.neg) (by rw[neg_sq,he]))]
 ·rw[hu] at hv
  simp[branch,stUnitCos hx hv he]
end
end Readout
end
section
variable{Sit Lbl:Type*}{rAt:Sit->F3->Lbl}
  {X:Sit->R2}{m:Lbl->ℝ}
namespace Readout
variable[Nonempty Sit](D:Readout rAt X m)
section
variable(e:Sit)(j:F3)(hm:m (rAt e j)=1)
include e j hm
lemma vertFac:
  St (D.tang e (rAt e j)/(D.r*D.q e j)) (standard (D.fac e (rAt e j))):=by
 let⟨hq,hi⟩:=(D.pin e j).vertical D.Bpos hm
 have hh:=D.tangErr e j
 dsimp only at hh
 apply Tiny.stOfSub _ (D.facVal e j).ltd.st
 convert (hi.mul_left hh.ltd) using 1
 have hr:=D.rPos
 field_simp
lemma vertNonzero:D.tang e (rAt e j)≠0:=(div_ne_zero_iff.mp ((D.vertFac e j hm).ne (D.facNonzero e j))).1
lemma vertRecip:
  Tiny (D.r/D.tang e (rAt e j)):=by
 let⟨hq,hi⟩:=(D.pin e j).vertical D.Bpos hm
 convert (hi.div (D.vertFac e j hm) (D.facNonzero e j)) using 1
 have hr:=D.rPos
 have hs:=D.vertNonzero e j hm
 field_simp
lemma vertOpen
  (hn:standard (D.norm e (rAt e j))≠1):
  Tiny (D.θ/D.tang e (rAt e j)^2):=by
 by_cases ht:standard (D.tang e (rAt e j))=0
 ·have hh:=(D.dirLtd e j).1.st
  rw[ht] at hh
  have hu:=(D.normSign e j hh).standard
  have he:D.upper j=false:=by
   by_contra he
   rw[Bool.eq_true_of_not_eq_false he] at hu
   exact hn hu
  exact (by
   obtain⟨hq,hi⟩:=(D.pin e j).vertical D.Bpos hm
   have hr:=D.Rpos
   have hp:=sq_pos_of_ne_zero hq
   have hh:Tiny (D.t/(D.R*D.q e j^2)):=by
    apply Tiny.ofNnLe (div_pos D.tpos (mul_pos hr hp)).le _
     (D.μlim.mul (Ltd.one.add (hi.ltd.pow 2)))
    rw[div_le_iff₀ (mul_pos hr hp)]
    apply((D.pin e j).flat he).trans
    apply le_of_eq
    field_simp
    ring
   have h₁:=hh.div ((D.vertFac e j hm).pow 2) (pow_ne_zero _ (D.facNonzero e j))
   have h₂:=h₁.div (D.cval.pow 3) (pow_ne_zero _ D.dpos.ne')
   convert h₂ using 1
   have hc:=D.cpos
   have hs:=D.vertNonzero e j hm
   rw[D.θEq]
   unfold r
   field_simp)
 ·exact D.θTiny.div ((D.dirLtd e j).1.st.pow 2) (pow_ne_zero 2 ht)
end
lemma vertChord(e f:Sit) (j:F3) (h:rAt e j=rAt f j)
  (hm:m (rAt e j)=1):
  Ltd ((D.siteX f-D.siteX e)*D.tang e (rAt e j)/D.θ):=by
 let s:=D.tang e (rAt e j)
 have hs:Ltd s:=(D.dirLtd e j).1
 have ht:=D.rPos
 have hc:=D.cpos
 have hv:=D.tpos
 have h₁:Ltd (s/D.R*(D.P f-D.P e)):=by
  have hn:=(D.pin e j).vertical D.Bpos hm
  have hu:=((D.vertFac e j hm).ltd.mul (D.chord e f j h)).mul (D.cval.pow 2).ltd
  convert hu.neg using 1
  have hr:=D.Rpos
  have hq:=hn.1
  unfold r s
  field_simp
  ring
 let q:=(D.u f+D.u e)/(cosRad (D.u f)+cosRad (D.u e))
 have hq:Ltd q:=(((D.uval f).add (D.uval e)).div
  ((D.dval f).add (D.dval e)) (add_pos D.dpos D.dpos).ne').ltd
 have hd:cosRad (D.u e)-cosRad (D.u f)=D.t*(D.P f-D.P e)*q:=by
  rw[cosRadCompare (D.uSq f) (D.uSq e)
   (add_pos ((D.dval f).pos D.dpos) ((D.dval e).pos D.dpos))]
  unfold q
  rw[show D.u f-D.u e=D.t*(D.P f-D.P e) by rw[D.offset f,D.offset e];ring]
  ring
 have hu:Ltd (s/D.R*(D.physY f-D.physY e)):=by
  have he:D.physY f-D.physY e =
    (D.P f-D.P e)*q+D.R*(D.Y f-D.Y e):=by
   apply mul_left_cancel₀ hv.ne'
   rw[mul_sub,D.phys_Y,D.phys_Y]
   linear_combination hd
  rw[he]
  convert (h₁.mul hq).add (hs.mul ((D.Yval f).sub (D.Yval e)).ltd) using 1
  have hr:=D.Rpos
  field_simp
 rw[D.X_eq f,D.X_eq e,D.horizEq f,D.horizEq e]
 convert (h₁.mul D.cval.ltd).add (hu.mul D.baseval.ltd) |>.div D.cval D.dpos.ne' using 1
 have hr:=D.Rpos
 unfold θ r scale s
 field_simp
 ring
end Readout
end
section
variable{ρ x y a b r t ω:Scl}{p q l k:ℝ}
structure Jet(ρ x a:Scl)(p l:ℝ):Prop where
 actual:St x p
 model:St a p
 slp:St ((x-a)/ρ) l
namespace Jet
lemma mk'(hρ:Tiny ρ)(hn:ρ≠0)(ha:St a p)(hx:St ((x-a)/ρ) l):Jet ρ x a p l:=⟨(by
 have hh:=hρ.mul_left hx.ltd
 rw[div_mul_cancel₀ _ hn] at hh
 exact hh.stOfSub ha),ha,hx⟩
lemma fixed(ρ:Scl)(h:St a p):Jet ρ a a p 0:=⟨h,h,by rw[sub_self,zero_div];exact St.zero⟩
lemma one(ρ:Scl):Jet ρ 1 1 1 0:=fixed ρ St.one
lemma zero(hx:Tiny x)(h:St (x/ρ) l):Jet ρ x 0 0 l:=⟨hx,St.zero,by rwa[sub_zero]⟩
section
variable(h:Jet ρ x a p l)
include h
lemma add (h':Jet ρ y b q k):
  Jet ρ (x+y) (a+b) (p+q) (l+k):=by
 refine⟨h.actual.add h'.actual,h.model.add h'.model,?_⟩
 rw[show x+y-(a+b)=x-a+(y-b) by ring,add_div]
 exact h.slp.add h'.slp
lemma sub (h':Jet ρ y b q k):
  Jet ρ (x-y) (a-b) (p-q) (l-k):=by
 refine⟨h.actual.sub h'.actual,h.model.sub h'.model,?_⟩
 rw[show x-y-(a-b)=x-a-(y-b) by ring,sub_div]
 exact h.slp.sub h'.slp
lemma mul (h':Jet ρ y b q k):
  Jet ρ (x*y) (a*b) (p*q) (l*q+p*k):=by
 refine⟨h.actual.mul h'.actual,h.model.mul h'.model,?_⟩
 convert (h.slp.mul h'.actual).add (h.model.mul h'.slp) using 1
 ring
lemma div (h':Jet ρ y b q k) (hq:q≠0):
  Jet ρ (x/y) (a/b) (p/q) ((l*q-p*k)/q^2):=by
 refine⟨h.actual.div h'.actual hq,h.model.div h'.model hq,?_⟩
 rw[sq q]
 convert ((h.slp.mul h'.model).sub (h.model.mul h'.slp)).div
  (h'.actual.mul h'.model) (mul_ne_zero hq hq) using 1
 rw[div_sub_div _ _ (h'.actual.ne hq) (h'.model.ne hq)]
 ring
lemma sq:Jet ρ (x^2) (a^2) (p^2) (2*p*l):=by
 rw[pow_two,pow_two,pow_two]
 exact(show 2*p*l=l*p+p*l by ring) ▸ h.mul h
end
lemma cos(hx:Tiny x) (h:St (x^2/ρ) l):
  Jet ρ (cosRad x) 1 1 (-(l/2)):=by
 refine⟨hx.cosRad,St.one,?_⟩
 have hp:=hx.cosRad.pos one_pos
 have hh:=(h.div (hx.cosRad.add St.one) (by norm_num)).neg
 rw[show(1:ℝ)+1=2 by norm_num] at hh
 have he:cosRad x-1=-(x^2/(cosRad x+1)):=by
  field_simp
  linarith[hx.cosRadSq]
 rw[he,neg_div,div_right_comm]
 exact hh
end Jet
structure Resolution(r t ω:Scl):Prop where
 rp:0<r
 tp:0<t
 wp:0<ω
 rt:Tiny r
 tt:Tiny t
 wt:Tiny ω
 major:r*t*(r^2+t^2)<=ω
namespace Resolution
variable(h:Resolution r t ω)
include h
lemma phase:Tiny (r*t):=h.rt.mul h.tt.ltd
lemma pn:0<r*t:=mul_pos h.rp h.tp
lemma left:Ltd (r*t*r^2/ω):=by
 apply Ltd.ofNnLe (div_nonneg (mulNN h.pn.le (sqNN _)) h.wp.le) _ Ltd.one
 rw[div_le_iff₀ h.wp,one_mul]
 exact(mulLeL (leAddNNR (sqNN _)) h.pn.le).trans h.major
lemma right:Ltd (r*t*t^2/ω):=by
 apply Ltd.ofNnLe (div_nonneg (mulNN h.pn.le (sqNN _)) h.wp.le) _ Ltd.one
 rw[div_le_iff₀ h.wp,one_mul]
 exact(mulLeL (leAddNNL (sqNN _)) h.pn.le).trans h.major
lemma square:Ltd ((r*t)^2/ω):=by
 apply Ltd.ofNnLe (div_nonneg (sqNN _) h.wp.le) _ Ltd.one
 rw[div_le_iff₀ h.wp,one_mul]
 apply le_trans _ h.major
 rw[sq]
 exact mulLeL (by nlinarith)
  h.pn.le
lemma cube:Tiny ((r*t)^3/ω):=by
 rw[pow_succ,mul_div_right_comm]
 exact h.phase.mul_left h.square
lemma total:Ltd (r*t*(r^2+t^2)/ω):=by
 rw[mul_add,add_div]
 exact h.left.add h.right
end Resolution
end
section
variable{r t ω x a θ:Scl}{p q:ℝ}
def scan(x t:Scl):=x/(cosRad x*t)
def interaction(a x θ:Scl):=(1-cosRad a-cosRad x+cosRad (x-a))/θ
def corr(a x:Scl):=cosRad a*cosRad x/((1+cosRad a)*(1+cosRad x))
def recip(a x:Scl):=1/(2*(cosRad a*cosRad x))
def mixedTerm(a x θ p G:Scl):=corr a x*p^2*(1-θ*G)+recip a x*G^2
lemma scanVal(hx:Tiny x)(h:St (x/t) p):St (scan x t) p:=by
 have he:=h.div hx.cosRad one_ne_zero
 rw[div_one,div_div,mul_comm t] at he
 exact he
lemma scanBack(hx:Tiny x)(h:St (scan x t) p):St (x/t) p:=by
 have he:=h.mul hx.cosRad
 rw[scan,mul_one,mul_comm (cosRad x),←div_div,div_mul_cancel₀ _ (hx.cosRad.ne one_ne_zero)] at he
 exact he
section
variable(ha:Tiny a)(hx:Tiny x)
include ha hx
lemma mixedProd{u:Scl}
  (hu:u*cosRad a*cosRad x=a*x):
  (1-cosRad a)*(1-cosRad x)=corr a x*cosRad a*cosRad x*u^2:=by
 have hp:=ha.cosRad.pos one_pos
 have hq:=hx.cosRad.pos one_pos
 have h₁:(1-cosRad a)*(1+cosRad a)=a^2:=by linarith[ha.cosRadSq]
 have h₂:(1-cosRad x)*(1+cosRad x)=x^2:=by linarith[hx.cosRadSq]
 unfold corr
 field_simp
 linear_combination (1-cosRad x)*(1+cosRad x)*h₁+a^2*h₂ -
  (u*cosRad a*cosRad x+a*x)*hu
lemma interEq(hr:0<r)(ht:0<t):
  let p:=scan a r*scan x t
  let G:=interaction a x (r*t)
  G=p-r*t*mixedTerm a x (r*t) p G:=by
 let p:=scan a r*scan x t
 let G:=interaction a x (r*t)
 have he:=ha.cosRad.pos one_pos
 have hd:=hx.cosRad.pos one_pos
 have hp:(r*t*p)*cosRad a*cosRad x=a*x:=by
  unfold p scan
  field_simp
 have hg:r*t*G=1-cosRad a-cosRad x+cosRad (x-a):=
  mul_div_cancel₀ _ (mul_pos hr ht).ne'
 have hu:let g:=1-cosRad a-cosRad x+cosRad (x-a)
   2*cosRad a*cosRad x*g+g^2 +
    2*(1-cosRad a)*(1-cosRad x)*(1-g)=2*a*x:=by
  dsimp only
  linear_combination (hx.sub ha).cosRadSq-ha.cosRadSq-hx.cosRadSq
 dsimp only at hu
 rw[←hg,show 2*a*x=2*(a*x) by ring,←hp,show
  2*(1-cosRad a)*(1-cosRad x)=2*((1-cosRad a)*(1-cosRad x)) by ring,
  mixedProd ha hx hp] at hu
 change G=p-r*t*mixedTerm a x (r*t) p G
 unfold mixedTerm recip
 field_simp
 apply mul_left_cancel₀ (mul_pos hr ht).ne'
 linear_combination hu
lemma interPhase(h:θ≠0):
  Tiny (θ*interaction a x θ):=by
 have ht:=((St.one.sub ha.cosRad).sub hx.cosRad).add (hx.sub ha).cosRad
 norm_num at ht
 rw[interaction,mul_div_cancel₀ _ h]
 exact ht
lemma corrVal:St (corr a x) (1/4):=by
 have hh:=(ha.cosRad.mul hx.cosRad).div
  ((St.one.add ha.cosRad).mul (St.one.add hx.cosRad)) (by norm_num)
 norm_num at hh
 exact hh
lemma recipVal:St (recip a x) (1/2):=by
 have hh:=St.one.div (stTwo.mul (ha.cosRad.mul hx.cosRad)) (by norm_num)
 rw[one_mul,mul_one] at hh
 exact hh
end
section
variable(ha:Tiny a)(hx:Tiny x)(hr:0<r)(ht:0<t)(hθ:Tiny (r*t))(hp:St (scan a r) p)(hq:St (scan x t) q)
include ha hx hr ht hθ hp hq
lemma interVal:
  St (interaction a x (r*t)) (p*q):=by
 let G:=interaction a x (r*t)
 let P:=scan a r*scan x t
 have hG:=interPhase ha hx (mul_pos hr ht).ne'
 have hd:=St.one.addTiny (hG.mul_left (recipVal ha hx).ltd)
 have he:=((hp.mul hq).subTiny (hθ.mul (((corrVal ha hx).mul ((hp.mul hq).pow 2)).mul (St.one.subTiny hG)).ltd)).div hd one_ne_zero
 rw[div_one] at he
 have hh:G=(P-r*t*(corr a x*P^2*(1-r*t*G))) /
   (1+recip a x*(r*t*G)):=by
  rw[eq_div_iff (hd.ne one_ne_zero)]
  have hi:=interEq ha hx hr ht
  unfold mixedTerm at hi
  linarith[hi]
 change St G (p*q)
 rw[hh]
 exact he
lemma mixedVal:
  St (mixedTerm a x (r*t) (scan a r*scan x t) (interaction a x (r*t))) (3/4*(p*q)^2):=by
 convert (((corrVal ha hx).mul ((hp.mul hq).pow 2)).mul (St.one.subTiny (interPhase ha hx (mul_pos hr ht).ne'))).add
  ((recipVal ha hx).mul ((interVal ha hx hr ht hθ hp hq).pow 2)) using 1
 ·rfl
 ·ring
end
def leftCoeff(r t ω:Scl):=3/16*standard (r*t*r^2/ω)
def rightCoeff(r t ω:Scl):=3/16*standard (r*t*t^2/ω)
lemma corrJet(ha:Tiny a) (hx:Tiny x) {ρ:Scl}
  (hu:St (a^2/ρ) p) (hv:St (x^2/ρ) q):
  Jet ρ (corr a x+recip a x) (3/4) (3/4) (3/16*(p+q)):=by
 have he:=Jet.cos ha hu
 have hd:=Jet.cos hx hv
 unfold corr recip
 convert ((he.mul hd).div (((Jet.one ρ).add he).mul ((Jet.one ρ).add hd)) (by norm_num)).add ((Jet.one ρ).div ((Jet.fixed ρ stTwo).mul (he.mul hd)) (by norm_num)) using 1 <;> norm_num
 ring
section
variable(ha:Tiny a)(hx:Tiny x)(hr:Resolution r t ω)(hp:St (scan a r) p)(hq:St (scan x t) q)
include ha hx hr hp hq
lemma interExpansion:
  let P:=scan a r*scan x t
  let G:=interaction a x (r*t)
  St ((G-P+3/4*(r*t)*P^2-(r*t)^2*P^3)/ω)
   (-(leftCoeff r t ω*p^4*q^2+rightCoeff r t ω*p^2*q^4)):=by
 let G:=interaction a x (r*t)
 let P:=scan a r*scan x t
 let K:=mixedTerm a x (r*t) P G
 let H:=corr a x*P^2*G+recip a x*K*(G+P)
 have hP:St P (p*q):=hp.mul hq
 have hG:St G (p*q):=interVal ha hx hr.rp hr.tp hr.phase hp hq
 have hK:St K (3/4*(p*q)^2):=mixedVal ha hx hr.rp hr.tp hr.phase hp hq
 have hH:St H ((p*q)^3):=by
  convert (((corrVal ha hx).mul (hP.pow 2)).mul hG).add
   (((recipVal ha hx).mul hK).mul (hG.add hP)) using 1
  ring
 have hu:St ((corr a x+recip a x-3/4)*(r*t)/ω) (leftCoeff r t ω*p^2+rightCoeff r t ω*q^2):=by
  have hu:=hr.left.st.mul ((scanBack ha hp).pow 2)
  have hv:=hr.right.st.mul ((scanBack hx hq).pow 2)
  have hA:r*t*r^2/ω*(a/r)^2=a^2/(ω/(r*t)):=by
   have hh:=hr.rp
   field_simp
  have hX:r*t*t^2/ω*(x/t)^2=x^2/(ω/(r*t)):=by
   have hh:=hr.tp
   field_simp
  rw[hA] at hu
  rw[hX] at hv
  have hjet:=(corrJet ha hx hu hv).slp
  rw[div_div_eq_mul_div] at hjet
  convert hjet using 1
  unfold leftCoeff rightCoeff
  ring
 have he:=(hu.mul (hP.pow 2)).neg.addTiny ((hH.tinySub (hP.pow 3)).mul_left hr.square)
 have hi:G=P-r*t*K:=interEq ha hx hr.rp hr.tp
 have hk:K-3/4*P^2 =
   (corr a x+recip a x-3/4)*P^2-(r*t)*H:=by
  unfold H
  have hk:K=corr a x*P^2*(1-(r*t)*G)+recip a x*G^2:=rfl
  linear_combination hk+recip a x*(G+P)*hi
 change St ((G-P+3/4*(r*t)*P^2-(r*t)^2*P^3)/ω) _
 convert he using 1
 ·have hh:G-P+3/4*(r*t)*P^2-(r*t)^2*P^3 =
    -(corr a x+recip a x-3/4)*(r*t)*P^2+(r*t)^2*(H-P^3):=by
   linear_combination hi-(r*t)*hk
  rw[hh]
  ring
 ·ring
end
end
section
variable{r t ω θ x a Y H P K:Scl}{p q y:ℝ}
def plus(θ Y:Scl):=1+3/4*θ*Y+3/4*θ^2*Y^2
def minus(θ Y:Scl):=1-3/4*θ*Y+3/4*θ^2*Y^2
def ordinate(θ Y:Scl):=Y+5/16*θ^2*Y^3
def absX(x t θ Y:Scl):=scan x t*plus θ Y
lemma stThreeFour:St (3/4) (3/4):=stThree.div stFour (by norm_num)
lemma stFiveSixteen:St (5/16) (5/16):=stFive.div (St.ofNat 16) (by norm_num)
lemma plusVal(hθ:Tiny θ)(hy:Ltd Y):St (plus θ Y) 1:=(St.one.addTiny ((hθ.mul_left stThreeFour.ltd).mul hy)).addTiny
  (((hθ.pow (by decide)).mul_left stThreeFour.ltd).mul (hy.pow 2))
lemma minusVal(hθ:Tiny θ)(hy:Ltd Y):St (minus θ Y) 1:=(St.one.subTiny ((hθ.mul_left stThreeFour.ltd).mul hy)).addTiny
  (((hθ.pow (by decide)).mul_left stThreeFour.ltd).mul (hy.pow 2))
lemma absXVal(hθ:Tiny θ)(hy:Ltd Y)(hx:St (scan x t) p):St (absX x t θ Y) p:=by simpa[absX,mul_one] using hx.mul (plusVal hθ hy)
def secondary(Y H P K:Scl):=3/4*P*K+P*(3/4*H^2+3/4*Y^2-(3/4)^2*H*Y) +
  5/16*(Y^3-H^3)-P^3
def tertiary(θ Y H P:Scl):=(3/4)^2*P*(H^2*Y-H*Y^2+θ*H^2*Y^2)
lemma tertiaryBd(hθ:Tiny θ)(hy:Ltd Y)(hh:Ltd H)
  (hp:Ltd P):Ltd (tertiary θ Y H P):=((stThreeFour.ltd.pow 2).mul hp).mul ((((hh.pow 2).mul hy).sub
  (hh.mul (hy.pow 2))).add ((hθ.ltd.mul (hh.pow 2)).mul (hy.pow 2)))
lemma cancellation(he:H-Y=P-θ*K):
  P*minus θ H*plus θ Y+ordinate θ Y-ordinate θ H +
   (H-Y-P+3/4*θ*P^2-θ^2*P^3) =
   θ^2*secondary Y H P K+θ^3*tertiary θ Y H P:=by
 unfold minus plus ordinate secondary tertiary
 linear_combination -(3/4)*θ*P*he
lemma upRes(ha:Tiny a)(hx:Tiny x)(hr:Resolution r t ω)
  (hp:St (scan a r) p)(hq:St (scan x t) q)(hy:St Y y)
  (he:H-Y=interaction a x (r*t)):
  St (((scan a r*minus (r*t) H)*absX x t (r*t) Y+ordinate (r*t) Y -
   ordinate (r*t) H)/ω)
   (leftCoeff r t ω*p^4*q^2+rightCoeff r t ω*p^2*q^4):=by
 let P:=scan a r*scan x t
 let K:=mixedTerm a x (r*t) P (H-Y)
 have hP:St P (p*q):=hp.mul hq
 have hK:St K (3/4*(p*q)^2):=by
  unfold K
  rw[he]
  exact mixedVal ha hx hr.rp hr.tp hr.phase hp hq
 have hG:=interVal ha hx hr.rp hr.tp hr.phase hp hq
 rw[←he] at hG
 have hH:=hy.add hG
 rw[add_sub_cancel] at hH
 have h₁:=((show Tiny (secondary Y H P K) from by
  have hc:=stThreeFour
  have hw:=((hc.mul (hH.pow 2)).add (hc.mul (hy.pow 2))).sub (((hc.pow 2).mul hH).mul hy)
  have he:=((((hc.mul hP).mul hK).add (hP.mul hw)).add
   (stFiveSixteen.mul ((hy.pow 3).sub (hH.pow 3)))).sub (hP.pow 3)
  unfold Tiny secondary
  convert he using 1
  ring)).mul_left hr.square
 have h₂:=hr.cube.mul (tertiaryBd hr.phase hy.ltd hH.ltd hP.ltd)
 have hi:H-Y=P-r*t*K:=by
  unfold K
  rw[he]
  exact interEq ha hx hr.rp hr.tp
 have hu:=interExpansion ha hx hr hp hq
 dsimp only at hu
 rw[←he] at hu
 have hv:=hu.neg.addTiny (h₁.add h₂)
 rw[neg_neg] at hv
 convert hv using 1
 have hc:=cancellation hi
 unfold absX
 unfold P at hc ⊢
 linear_combination ω⁻¹*hc
lemma phaseRatio(hr:Tiny r)(ht:0<t):Tiny (r*t/(t/r)):=by
 rw[div_div_eq_mul_div,mul_right_comm,mul_div_cancel_right₀ _ ht.ne',←sq]
 exact hr.pow (by decide)
lemma leftCoeffZero(hr:Tiny r)(ht:0<t):leftCoeff r t (t/r)=0:=by
 have hh:=(phaseRatio hr ht).mul (hr.ltd.pow 2)
 rw[div_mul_eq_mul_div] at hh
 rw[leftCoeff,hh.st.standard,mul_zero]
lemma rightCoeffZero(hr:Tiny r)(ht:Tiny t)(hq:0<t):
  rightCoeff r t (t/r)=0:=by
 have hh:=(phaseRatio hr hq).mul (ht.ltd.pow 2)
 rw[div_mul_eq_mul_div] at hh
 rw[rightCoeff,hh.st.standard,mul_zero]
lemma loHt(hx:Tiny x) (h:St (scan x t) q) (hr:0<r):
  St ((2*(1-cosRad x)/(r*t))/(t/r)) (q^2):=by
 have he:1-cosRad x=x^2/(1+cosRad x):=by
  have hc:=hx.cosRad.pos one_pos
  field_simp
  linarith[hx.cosRadSq]
 rw[he]
 convert ((stTwo.mul ((scanBack hx h).pow 2)).div (St.one.add hx.cosRad) (by norm_num)) using 1
 ·rw[div_div_eq_mul_div,div_mul_eq_mul_div,mul_comm r t,mul_div_mul_right _ _ hr.ne']
  ring
 ·ring
lemma loRes(ha:Tiny a) (hx:Tiny x) (hr:Resolution r t (t/r))
  (hp:St (scan a r) p) (hq:St (scan x t) q) (hy:St Y y)
  (he:Y-H=interaction a x (r*t)-2*(1-cosRad x)/(r*t)):
  St ((-scan a r*absX x t (r*t) Y+ordinate (r*t) Y-H)/(t/r)) (-(q^2)):=by
 let P:=scan a r*scan x t
 let K:=mixedTerm a x (r*t) P (interaction a x (r*t))
 have hP:St P (p*q):=hp.mul hq
 have h₁:=((stThreeFour.ltd.mul hy.ltd).add
  ((stThreeFour.ltd.mul hr.phase.ltd).mul (hy.ltd.pow 2)))
 have h₂:=(stFiveSixteen.ltd.mul hr.phase.ltd).mul (hy.ltd.pow 3)
 have h₃:=(phaseRatio hr.rt hr.tp).mul ((h₂.sub (mixedVal ha hx hr.rp hr.tp hr.phase hp hq).ltd).sub (hP.ltd.mul h₁))
 have hh:=(loHt hx hq hr.rp).neg.addTiny h₃
 have hi:interaction a x (r*t)=P-r*t*K:=interEq ha hx hr.rp hr.tp
 rw[hi] at he
 convert hh using 1
 unfold absX ordinate plus P
 unfold P at he
 linear_combination (t/r)⁻¹*he
end
section
structure Passage where
 r:Scl
 t:Scl
 b:Scl
 x:Scl
 Z:Scl
 Y:Scl
 s:Scl
 v:Scl
 rp:0<r
 tp:0<t
 rt:Tiny r
 tt:Tiny t
 bt:Tiny b
 xt:Tiny x
 zl:Ltd Z
 yl:Ltd Y
 bl:Ltd (b/t)
 chord:Ltd ((x-b)*s/(r*t))
 sn:s≠0
 ratio:Tiny (r/s)
 gate:standard v≠1->Tiny ((r*t)/s^2)
 unit:s^2+v^2=1
 next_unit:(cosRad b*s-b*v-(x-b))^2 +
  (b*s+cosRad b*v-(cosRad b-cosRad x+r*t*(Y-Z)))^2=1
namespace Passage
variable(P:Passage)
def θ:=P.r*P.t
def d₀:=cosRad P.b
def d:=cosRad P.x
def δ:=P.Y-P.Z
def α:=P.d₀*P.x-P.b*P.d
def β:=1-P.d₀*P.d-P.b*P.x
def n:=P.b*P.s+P.d₀*P.v
def a:=P.α*P.s/P.θ
def H:=P.δ+P.a/P.d
def L:=-P.n/P.d₀^2
def J:=((1-P.v)*P.a^2/(2-P.β)+P.s^2/2*P.δ^2 +
 (P.b*P.s*P.a+P.θ*P.d₀*P.a^2/(2-P.β))*P.H)/P.d₀^2
lemma θp:0<P.θ:=mul_pos P.rp P.tp
lemma θt:Tiny P.θ:=P.rt.mul P.tt.ltd
lemma d₀v:St P.d₀ 1:=P.bt.cosRad
lemma dv:St P.d 1:=P.xt.cosRad
lemma d₀p:0<P.d₀:=P.d₀v.pos one_pos
lemma dp:0<P.d:=P.dv.pos one_pos
lemma d₀sq:P.d₀^2=1-P.b^2:=P.bt.cosRadSq
lemma dsq:P.d^2=1-P.x^2:=P.xt.cosRadSq
lemma sl:Ltd P.s:=(ltdUnit P.unit).1
lemma vl:Ltd P.v:=(ltdUnit P.unit).2
lemma δl:Ltd P.δ:=P.yl.sub P.zl
lemma nv:St P.n (standard P.v):=by
 rw[n,add_comm]
 have hh:=P.d₀v.mul P.vl.st
 rw[one_mul] at hh
 exact hh.addTiny (P.bt.mul P.sl)
lemma βt:Tiny P.β:=by
 have hh:=P.d₀v.mul P.dv
 rw[one_mul] at hh
 exact(St.one.tinySub hh).sub (P.bt.mul P.xt.ltd)
lemma den:St (2-P.β) 2:=stTwo.subTiny P.βt
lemma denp:0<2-P.β:=P.den.pos (by norm_num)
lemma al:Ltd P.a:=by
 have he:P.d₀-P.d=(P.x-P.b)*(P.x+P.b)/(P.d+P.d₀):=
  cosRadCompare P.dsq P.d₀sq (add_pos P.dp P.d₀p)
 have hu:P.α=(P.x-P.b)*(P.d₀+P.b*((P.x+P.b)/(P.d+P.d₀))):=by
  unfold α
  linear_combination P.b*he
 convert P.chord.mul (P.d₀v.ltd.add (P.bt.ltd.mul ((P.xt.ltd.add P.bt.ltd).div (P.dv.add P.d₀v) (by norm_num)))) using 1
 rw[a,hu,θ]
 ring
lemma Hlim:Ltd P.H:=P.δl.add (P.al.div P.dv one_ne_zero)
lemma βEq:P.β=P.α^2/(2-P.β):=by
 rw[eq_div_iff P.denp.ne']
 unfold α β
 linear_combination -(P.d₀^2+P.b^2)*P.dsq-P.d₀sq
lemma cosDiff:P.d₀-P.d=P.d₀*P.β+P.b*P.α:=by
 unfold α β
 linear_combination P.d*P.d₀sq
lemma circle:P.α*P.s+P.n*P.θ*P.δ =
  (1-P.v)*P.β+(P.d₀-P.d)*P.θ*P.δ+P.θ^2/2*P.δ^2:=by
 have hh:(P.d₀*P.s-P.b*P.v-(P.x-P.b))^2 +
  (P.n-(P.d₀-P.d+P.θ*P.δ))^2=1:=P.next_unit
 unfold n at hh
 unfold n α β
 linear_combination -(1/2)*hh+(1/2)*P.unit +
  (P.s^2+P.v^2-2*P.v+1)/2*P.d₀sq+(1/2)*P.dsq
lemma αEq:P.α=(P.θ/P.s)*P.a:=by
 have ht:=P.θp
 have hs:=P.sn
 unfold a
 field_simp
lemma breadth:P.β=(P.θ/P.s)^2*P.a^2/(2-P.β):=by conv=>lhs;rw[P.βEq,P.αEq,mul_pow]
lemma cosStep:(P.d₀-P.d)*P.s^2/P.θ =
  P.b*P.s*P.a+P.θ*P.d₀*P.a^2/(2-P.β):=by
 conv=>lhs;rw[P.cosDiff,P.breadth,P.αEq]
 have ht:=P.θp
 have hs:=P.sn
 field_simp
 ring
lemma advance:P.a+P.n*P.δ =
  P.θ/P.s^2*((1-P.v)*P.a^2/(2-P.β)+P.s^2/2*P.δ^2)+(P.d₀-P.d)*P.δ:=by
 have hh:=P.circle
 rw[P.breadth] at hh
 have ht:=P.θp
 have hs:=P.sn
 have he:P.α*P.s=P.θ*P.a:=(mul_div_cancel₀ _ ht.ne').symm
 rw[he] at hh
 apply mul_left_cancel₀ ht.ne'
 convert hh using 1
 ·ring
 ·field_simp
  ring
lemma height:P.d*P.H =
  (P.d₀*(1-P.v)-P.b*P.s)*P.δ +
   P.θ*((1-P.v)/P.s^2*P.a^2/(2-P.β)+1/2*P.δ^2):=by
 have hh:=P.advance
 unfold n at hh
 rw[H,mul_add,mul_div_cancel₀ _ P.dp.ne']
 have hs:=P.sn
 have hu:P.θ/P.s^2*((1-P.v)*P.a^2/(2-P.β)+P.s^2/2*P.δ^2) =
   P.θ*((1-P.v)/P.s^2*P.a^2/(2-P.β)+1/2*P.δ^2):=by
  field_simp
 rw[hu] at hh
 linarith
lemma scanStep:scan P.x P.t-scan P.b P.t =
  P.r/P.s*(P.a/(P.d*P.d₀)):=by
 have ht:=P.tp
 have hr:=P.rp
 have hd:=P.dp
 have he:=P.d₀p
 rw[show scan P.x P.t=P.x/(P.d*P.t) by rfl,show scan P.b P.t=P.b/(P.d₀*P.t) by rfl]
 have hh:P.d₀*P.x-P.b*P.d=(P.θ/P.s)*P.a:=P.αEq
 rw[θ] at hh
 have hs:=P.sn
 field_simp at hh ⊢
 linear_combination hh
lemma acceleration:P.d₀/P.d*P.a+P.n*P.δ =
  P.θ/P.s^2*(P.J*P.d₀^2):=by
 have hd:=P.dp
 have ht:=P.θp
 have hs:=P.sn
 rw[J,div_mul_cancel₀ _ (sq_pos_of_pos P.d₀p).ne',←P.cosStep]
 rw[mul_add (P.θ/P.s^2)]
 rw[show P.θ/P.s^2*(((P.d₀-P.d)*P.s^2/P.θ)*P.H) =
   (P.d₀-P.d)*P.H by field_simp]
 have hw:P.d₀/P.d*P.a=P.a+(P.d₀-P.d)*(P.a/P.d):=by field_simp;ring
 rw[hw,H]
 linarith[P.advance]
lemma scanSnd:scan P.x P.t-scan P.b P.t-P.r/P.s*P.L*P.δ =
  P.t*P.r^2/P.s^3*P.J:=by
 rw[P.scanStep]
 have hh:=P.acceleration
 have hd:=P.dp
 have he:=P.d₀p
 have hs:=P.sn
 unfold θ at hh
 unfold L
 field_simp at hh ⊢
 linear_combination P.r*hh
end Passage
end
end
namespace Passage
section
variable(P:Passage){ω:Scl}{q:ℝ}
def rate:=3/4*P.θ+2*(3/4)*P.θ^2*P.Z
def tilt:=P.r/P.s*P.L*plus P.θ P.Z+scan P.b P.t*P.rate
def tailTerm:=5/16*(P.Y^3-P.Z^3)
def effective:=P.J*plus P.θ P.Z +
 3/4*P.s^2*(P.a/(P.d*P.d₀))*P.δ*(1+P.θ*(P.Y+P.Z)) +
 3/4*(P.b/P.d₀)*P.s^3*P.δ^2
def res:=absX P.x P.t P.θ P.Y-absX P.b P.t P.θ P.Z -
 P.tilt*(ordinate P.θ P.Y-ordinate P.θ P.Z)
lemma rtTiny:Tiny P.rate:=(P.θt.mul_left stThreeFour.ltd).add
  (((P.θt.pow (by decide)).mul_left (stTwo.ltd.mul stThreeFour.ltd)).mul P.zl)
lemma tiltTiny:Tiny P.tilt:=
 ((P.ratio.mul (P.nv.ltd.neg.div (P.d₀v.pow 2) (by norm_num))).mul
  (plusVal P.θt P.zl).ltd).add (P.rtTiny.mul_left (scanVal P.bt P.bl.st).ltd)
lemma tailLim:Ltd P.tailTerm:=stFiveSixteen.ltd.mul ((P.yl.pow 3).sub (P.zl.pow 3))
lemma plusStep:plus P.θ P.Y-plus P.θ P.Z =
  3/4*P.θ*P.δ*(1+P.θ*(P.Y+P.Z)):=by
 unfold plus δ
 ring
lemma rtStep:plus P.θ P.Y-plus P.θ P.Z-P.rate*P.δ =
  3/4*P.θ^2*P.δ^2:=by
 unfold plus δ rate
 ring
lemma sndScl:
  (scan P.x P.t-scan P.b P.t)*(plus P.θ P.Y-plus P.θ P.Z) =
  P.t*P.r^2/P.s^3 *
   (3/4*P.s^2*(P.a/(P.d*P.d₀))*P.δ*(1+P.θ*(P.Y+P.Z))):=by
 rw[P.scanStep,P.plusStep,θ]
 have hs:=P.sn
 field_simp
lemma basScl:scan P.b P.t*(plus P.θ P.Y-plus P.θ P.Z-P.rate*P.δ) =
  P.t*P.r^2/P.s^3*(3/4*(P.b/P.d₀)*P.s^3*P.δ^2):=by
 rw[P.rtStep,θ]
 have hs:=P.sn
 have ht:=P.tp
 change P.b/(P.d₀*P.t)*_=_
 field_simp
lemma resEq:P.res=P.t*P.r^2/P.s^3*P.effective -
  P.θ^2*(P.tilt*P.tailTerm):=by
 have he:ordinate P.θ P.Y-ordinate P.θ P.Z =
   P.δ+P.θ^2*P.tailTerm:=by unfold ordinate δ tailTerm;ring
 rw[res,he,effective,absX,absX]
 unfold tilt
 linear_combination plus P.θ P.Z*P.scanSnd+P.sndScl+P.basScl
lemma leadingLim(hr:Resolution P.r P.t ω)
  (hh:St (P.t*P.r^2/P.s^3/ω*P.effective) q):
  St (P.res/ω) q:=by
 rw[P.resEq,sub_div,mul_div_right_comm _ P.effective,
  mul_div_right_comm _ (P.tilt*P.tailTerm)]
 exact hh.subTiny (((P.tiltTiny.mul P.tailLim).mul_left hr.square))
lemma unit_val:standard P.s^2+standard P.v^2=1:=by
 have hh:=(P.sl.st.pow 2).add (P.vl.st.pow 2)
 rw[P.unit] at hh
 exact hh.unique St.one
def curvature(v:ℝ):=(1-v)^2*(1+v/2)/2
lemma curvaturePos(hv:standard P.v≠1):0<curvature (standard P.v):=by
 have hp:0<1+standard P.v/2:=by
  nlinarith[P.unit_val,sqNN (standard P.s),sqNN (1+standard P.v)]
 have hn:=sub_ne_zero.mpr hv.symm
 unfold curvature
 positivity
section
variable(hv:standard P.v≠1)(hδ:St P.δ q)
include hv hδ
lemma openAdvance:
  St P.a (-(standard P.v*q)):=by
 exact(show Tiny (P.a - -(P.n*P.δ)) by rw[sub_neg_eq_add,P.advance];exact (((P.gate hv).mul ((((Ltd.one.sub P.vl).mul (P.al.pow 2)).div P.den (by norm_num)).add (((P.sl.pow 2).div stTwo (by norm_num)).mul (P.δl.pow 2)))).add ((P.d₀v.tinySub P.dv).mul P.δl))).stOfSub
  (P.nv.mul hδ).neg
lemma JOpen:
  St P.J ((1-standard P.v^3)/2*q^2):=by
 unfold J
 convert ((((((St.one.sub P.vl.st).mul ((P.openAdvance hv hδ).pow 2)).div P.den (by norm_num)).add (((P.sl.st.pow 2).div stTwo (by norm_num)).mul (hδ.pow 2))).addTiny ((((P.bt.mul P.sl).mul P.al).add (((P.θt.mul P.d₀v.ltd).mul
  (P.al.pow 2)).div P.den (by norm_num))).mul P.Hlim)).div (P.d₀v.pow 2) (by norm_num)) using 1
 linear_combination -(q^2/2)*P.unit_val
lemma effectiveOpen:
  St P.effective (curvature (standard P.v)*q^2):=by
 unfold effective
 convert (((P.JOpen hv hδ).mul (plusVal P.θt P.zl)).add (((((stThreeFour.mul (P.sl.st.pow 2)).mul ((P.openAdvance hv hδ).div (P.dv.mul P.d₀v) (by norm_num))).mul hδ).mul
  (St.one.addTiny (P.θt.mul (P.yl.add P.zl)))))).addTiny (((((P.bt.div P.d₀v one_ne_zero).mul_left stThreeFour.ltd).mul
  (P.sl.pow 3)).mul (P.δl.pow 2))) using 1
 unfold curvature
 linear_combination (3/4*standard P.v*q^2)*P.unit_val
end
end
section
variable(P:Passage)
def W:=P.s^2+(P.r^2+P.t^2)
def A:=standard (P.s^2/P.W)
def T:=standard (P.b^2/P.W)
def B:=standard (P.b*P.s/P.W)
def j:=(1-P.v)/P.s^2
lemma Wp:0<P.W:=
 (add_pos_of_pos_of_nonneg) (sq_pos_of_ne_zero P.sn) (add_nonneg (sqNN _) (sqNN _))
lemma Wt(hv:standard P.v=1):Tiny P.W:=by
 have he:=P.unit_val
 rw[hv,one_pow,add_eq_right] at he
 have ht:=P.sl.st.pow 2
 rw[he] at ht
 exact Tiny.add ht ((P.rt.pow (by decide)).add (P.tt.pow (by decide)))
lemma Aval:St (P.s^2/P.W) P.A:=by
 apply Ltd.st
 exact Ltd.ofNnLe (div_nonneg (sqNN _) P.Wp.le)
  ((div_le_one P.Wp).mpr (leAddNNR
   (add_nonneg (sqNN _) (sqNN _)))) Ltd.one
lemma span:Ltd (P.t^2/P.W):=by
 apply Ltd.ofNnLe (div_nonneg (sqNN _) P.Wp.le) _ Ltd.one
 rw[div_le_one P.Wp,W]
 linarith[sqNN P.s,sqNN P.r]
lemma cross:Ltd (P.s*P.t/P.W):=by
 apply Ltd.of_le _ Ltd.one
 rw[abs_div,absOfPos P.Wp,div_le_one P.Wp,abs_le,W]
 constructor <;> nlinarith[sqNN P.s,sqNN P.t,sqNN P.r,
  sqNN (P.s-P.t),sqNN (P.s+P.t)]
lemma Tval:St (P.b^2/P.W) P.T:=by
 apply Ltd.st
 convert (P.bl.pow 2).mul P.span using 1
 have ht:=P.tp
 field_simp
lemma Bval:St (P.b*P.s/P.W) P.B:=by
 apply Ltd.st
 convert P.bl.mul P.cross using 1
 have ht:=P.tp
 field_simp
lemma phaseSmall:Tiny (P.θ/P.W):=by
 convert P.ratio.mul P.cross using 1
 have hs:=P.sn
 unfold θ
 field_simp
lemma sqSmall:Tiny ((P.θ/P.s)^2/P.W):=by
 convert (P.ratio.pow (n:=2) (by decide)).mul P.span using 1
 unfold θ
 ring
lemma mixedSmall:Tiny ((P.b/P.s)*P.θ/P.W):=by
 convert (P.ratio.mul P.bl).mul P.span using 1
 have ht:=P.tp
 unfold θ
 field_simp
lemma βSmall:Tiny (P.β/P.W):=by
 convert (P.sqSmall.mul (P.al.pow 2)).div P.den (by norm_num) using 1
 conv=>lhs;rw[P.breadth]
 ring
lemma diffSmall:Tiny ((P.d₀-P.d)/P.W):=by
 convert (P.βSmall.mul_left P.d₀v.ltd).add (P.mixedSmall.mul P.al) using 1
 rw[P.cosDiff,P.αEq]
 ring
lemma cosBas:Jet P.W P.d₀ 1 1 (-(P.T/2)):=Jet.cos P.bt P.Tval
lemma cosNext:Jet P.W P.d 1 1 (-(P.T/2)):=by
 have hh:=P.cosBas.sub (Jet.zero (P.d₀v.tinySub P.dv) P.diffSmall)
 rw[sub_sub_cancel,sub_zero,sub_zero,sub_zero] at hh
 exact hh
lemma jEq(hv:standard P.v=1):P.j=1/(1+P.v):=by
 have hh:=P.vl.st
 rw[hv] at hh
 have hp:=hh.pos one_pos
 have hs:=P.sn
 unfold j
 field_simp
 linarith[P.unit]
lemma jVal(hv:standard P.v=1):St P.j (1/2):=by
 have hh:=P.vl.st
 rw[hv] at hh
 rw[P.jEq hv]
 convert St.one.div (St.one.add hh) (by norm_num) using 1
 norm_num
lemma jJet(hv:standard P.v=1):Jet P.W P.j (1/2) (1/2) (P.A/8):=by
 have hh:=P.vl.st
 rw[hv] at hh
 have hs:P.v-1=-(P.s^2*P.j):=by
  rw[j,mul_div_cancel₀ _ (pow_ne_zero _ P.sn)]
  ring
 have hu:Jet P.W P.v 1 1 (-(P.A/2)):=by
  refine⟨hh,St.one,?_⟩
  rw[hs]
  convert (P.Aval.mul (P.jVal hv)).neg using 1 <;> ring
 rw[P.jEq hv]
 convert (Jet.one P.W).div ((Jet.one P.W).add hu) (by norm_num) using 1 <;> norm_num
 ring
variable{q:ℝ}
def buffer:=P.j*P.a^2/(2-P.β)+1/2*P.δ^2
lemma bufferLim(hv:standard P.v=1):Ltd P.buffer:=(((P.jVal hv).ltd.mul (P.al.pow 2)).div P.den (by norm_num)).add
  ((St.one.div stTwo (by norm_num)).ltd.mul (P.δl.pow 2))
lemma H_eq:P.H =
  ((P.d₀*P.j*P.s^2-P.b*P.s)*P.δ+P.θ*P.buffer)/P.d:=by rw[eq_div_iff P.dp.ne',mul_comm,P.height,buffer,j,
  mul_assoc P.d₀,div_mul_cancel₀ _ (pow_ne_zero _ P.sn)]
section
variable(hv:standard P.v=1)
include hv
lemma HMixed (hδ:St P.δ q):
  St ((P.b/P.s)*P.H/P.W) ((P.B/2-P.T)*q):=by
 rw[P.H_eq]
 convert (((((P.d₀v.mul (P.jVal hv)).mul P.Bval).sub P.Tval).mul hδ).addTiny
  (P.mixedSmall.mul (P.bufferLim hv))).div P.dv one_ne_zero using 1
 ·have hs:=P.sn
  field_simp
 ·ring
lemma HSmall:Tiny ((P.θ/P.s^2)*P.H/P.W):=by
 rw[P.H_eq]
 convert ((((P.phaseSmall.mul_left (P.d₀v.ltd.mul (P.jVal hv).ltd)).sub P.mixedSmall).mul P.δl).add (P.sqSmall.mul (P.bufferLim hv))).div P.dv one_ne_zero using 1
 have hs:=P.sn
 field_simp
lemma advanceJet (hδ:St P.δ q):
  Jet P.W P.a (-P.δ) (-q) ((P.A/2-P.B+P.T/2)*q):=by
 apply Jet.mk' (P.Wt hv) P.Wp.ne' hδ.neg
 have hh:=(P.dv.mul ((show St (P.H/P.W) ((P.A/2-P.B)*q) from by
  have hh:=((((P.d₀v.mul (P.jVal hv)).mul P.Aval).sub P.Bval).mul hδ).addTiny
   (P.phaseSmall.mul (P.bufferLim hv))
  rw[P.H_eq]
  convert hh.div P.dv one_ne_zero using 1 <;> ring))).sub (P.cosNext.slp.mul hδ)
 convert hh using 1
 ·have hd:=P.dp
  unfold H
  field_simp
  ring
 ·ring
end
end
section
variable(P:Passage){q:ℝ}
def coupling:=(P.b/P.s)*P.H*P.a +
 (P.θ/P.s^2)*P.H*(P.d₀*P.a^2/(2-P.β))
lemma bufferJet(hv:standard P.v=1) (hδ:St P.δ q):
  Jet P.W P.buffer (3/4*P.δ^2) (3/4*q^2) ((-3*P.A/16+P.B/2-P.T/4)*q^2):=by
 have h₁:=((P.jJet hv).mul (P.advanceJet hv hδ).sq).div (by
  have hh:=(Jet.fixed P.W stTwo).sub (Jet.zero P.βt P.βSmall)
  rw[sub_zero,sub_zero,sub_zero] at hh
  exact hh) (by norm_num)
 have h₂:=Jet.fixed P.W ((St.one.div stTwo (by norm_num)).mul (hδ.pow 2))
 unfold buffer
 convert h₁.add h₂ using 1 <;> ring
lemma JReduced:P.J/P.s^2=(P.buffer+P.coupling)/P.d₀^2:=by
 have hs:=P.sn
 unfold J buffer j coupling
 field_simp
lemma JJet(hv:standard P.v=1) (hδ:St P.δ q):
  Jet P.W (P.J/P.s^2) (3/4*P.δ^2) (3/4*q^2) ((-3*P.A/16+3*P.T/2)*q^2):=by
 rw[P.JReduced]
 convert ((P.bufferJet hv hδ).add ((show Jet P.W P.coupling 0 0 ((P.T-P.B/2)*q^2) from by
  apply Jet.mk' (P.Wt hv) P.Wp.ne' St.zero
  have hh:=((P.HMixed hv hδ).mul (P.advanceJet hv hδ).actual).addTiny
   ((P.HSmall hv).mul ((P.d₀v.ltd.mul (P.al.pow 2)).div P.den (by norm_num)))
  unfold coupling
  convert hh using 1 <;> ring))).div
  P.cosBas.sq (by norm_num) using 1 <;> ring
lemma flatPlus:Jet P.W (plus P.θ P.Z) 1 1 0:=by
 refine⟨plusVal P.θt P.zl,St.one,?_⟩
 unfold plus
 convert (P.phaseSmall.mul ((stThreeFour.ltd.mul P.zl).add
  ((stThreeFour.ltd.mul P.θt.ltd).mul (P.zl.pow 2)))).st using 1
 ring
lemma flatCross:Jet P.W (1+P.θ*(P.Y+P.Z)) 1 1 0:=by
 refine⟨St.one.addTiny (P.θt.mul (P.yl.add P.zl)),St.one,?_⟩
 rw[add_sub_cancel_left,mul_div_right_comm]
 exact P.phaseSmall.mul (P.yl.add P.zl)
lemma shiftJet(hv:standard P.v=1):
  Jet P.W (P.b*P.s/P.d₀) 0 0 P.B:=by
 apply Jet.mk' (P.Wt hv) P.Wp.ne' St.zero
 rw[sub_zero,div_right_comm]
 simpa using P.Bval.div P.d₀v one_ne_zero
lemma reducedEffective:
  P.effective/P.s^2 =
  P.J/P.s^2*plus P.θ P.Z +
  3/4*(P.a/(P.d*P.d₀))*P.δ*(1+P.θ*(P.Y+P.Z)) +
  3/4*(P.b*P.s/P.d₀)*P.δ^2:=by
 have hs:=P.sn
 unfold effective
 field_simp
lemma effectiveCoincident(hv:standard P.v=1) (hδ:St P.δ q):
  St (P.effective/P.s^2/P.W) ((3/16*P.A+9/8*P.T)*q^2):=by
 have hc:=Jet.fixed P.W stThreeFour
 rw[P.reducedEffective]
 convert (((((P.JJet hv hδ).mul P.flatPlus).add (((hc.mul ((P.advanceJet hv hδ).div (P.cosNext.mul P.cosBas) (by norm_num))).mul (Jet.fixed P.W hδ)).mul P.flatCross)).add ((hc.mul (P.shiftJet hv)).mul (Jet.fixed P.W (hδ.pow 2)))).slp) using 1 <;> ring
end
section
variable(P:Passage){ω:Scl}{q:ℝ}
def mass(r t s v:Scl):=if standard v=1 then t*r^2*s else t*r^2/s^3
def response(v:Scl):ℝ:=if standard v=1 then 3/16 else curvature (standard v)
lemma responsePos:0<response P.v:=by
 unfold response
 split
 ·norm_num
 ·exact P.curvaturePos ‹_›
lemma massTiny:Tiny (mass P.r P.t P.s P.v):=by
 by_cases hv:standard P.v=1
 ·rw[mass,if_pos hv]
  exact(P.tt.mul (P.rt.ltd.pow 2)).mul P.sl
 ·rw[mass,if_neg hv]
  convert (P.gate hv).mul P.ratio.ltd using 1
  ring
lemma massMixed:Tiny (mass P.r P.t P.s P.v/(P.t/P.r)):=by
 have ht:=P.tp
 by_cases hv:standard P.v=1
 ·rw[mass,if_pos hv]
  convert (P.rt.pow (n:=3) (by decide)).mul P.sl using 1
  field_simp
 ·rw[mass,if_neg hv]
  convert P.ratio.pow (n:=3) (by decide) using 1
  field_simp
def scl(P:Passage)(ω:Scl):=P.t*P.r^2/P.s*P.W/ω
section
variable(hr:Resolution P.r P.t ω)(hu:Ltd (mass P.r P.t P.s P.v/ω))
include hr hu
lemma sclVal (hv:standard P.v=1):
  St (P.scl ω) (standard (mass P.r P.t P.s P.v/ω)):=by
 convert hu.st.addTiny (P.ratio.mul hr.total) using 1
 have hs:=P.sn
 rw[mass,if_pos hv,scl,W]
 field_simp
lemma scl_A(hv:standard P.v=1):
  standard (mass P.r P.t P.s P.v/ω)*P.A=standard (mass P.r P.t P.s P.v/ω):=by
 apply((P.sclVal hr hu hv).mul P.Aval).unique
 convert hu.st using 1
 have hs:=P.sn
 have hw:=P.Wp
 rw[mass,if_pos hv,scl]
 field_simp
lemma scl_T(hv:standard P.v=1):
  standard (mass P.r P.t P.s P.v/ω)*P.T=0:=by
 apply((P.sclVal hr hu hv).mul P.Tval).unique
 convert ((P.ratio.mul hr.right).mul (P.bl.pow 2)).st using 1
 have ht:=P.tp
 have hw:=P.Wp
 unfold scl
 field_simp
lemma resVal (hδ:St P.δ q):
  St (P.res/ω) (response P.v*standard (mass P.r P.t P.s P.v/ω)*q^2):=by
 apply P.leadingLim hr
 by_cases hv:standard P.v=1
 ·rw[response,if_pos hv]
  convert ((P.sclVal hr hu hv).mul (P.effectiveCoincident hv hδ)) using 1
  ·have hw:=P.Wp
   unfold scl
   field_simp
  ·linear_combination -(3/16*q^2)*P.scl_A hr hu hv -
    (9/8*q^2)*P.scl_T hr hu hv
 ·rw[response,if_neg hv]
  have hh:=hu.st.mul (P.effectiveOpen hv hδ)
  rw[mass,if_neg hv] at hh ⊢
  convert hh using 1
  ring
end
end
end Passage
section
variable{B σ α β κ l h k:ℝ}{w z:R2}
def siteA(B σ β:ℝ)(w:R2):=-σ*β*coordX B w^2*coordY σ w^2
def siteB(B σ β:ℝ)(w:R2):=β*(2*B*coordX B w^3*coordY σ w+σ*coordX B w^2*coordY σ w^2)
def grDivisor(B σ l:ℝ):=σ-normSl B σ l/B
def rawPoly(α β κ M q:ℝ):=α*M^4*q^2+β*M^2*q^4+κ*q^2
def finWt(B σ α β κ l h:ℝ):=σ*(1-l)*(α*normSl B σ l^4+β*intercept σ l h^2+κ)
def finCoef(B σ α β κ l h:ℝ):=finWt B σ α β κ l h*(1-l)^2/B^2
section
variable(hb:0<B)(hσ:σ^2=1)(hl:l≠1)
include hb hσ hl
lemma divisorInv:
  σ*(1-l)*grDivisor B σ l=1:=by
 have hn:=sub_ne_zero.mpr hl.symm
 unfold grDivisor normSl
 field_simp
 linear_combination hσ
lemma divisorNe:
  grDivisor B σ l≠0:=by
 intro he
 have hh:=divisorInv hb hσ hl
 rw[he,mul_zero] at hh
 exact zero_ne_one hh
lemma divisorSl:
  (-normSl B σ l/B)/grDivisor B σ l=l:=by
 rw[div_eq_iff (divisorNe hb hσ hl)]
 have hn:=sub_ne_zero.mpr hl.symm
 unfold grDivisor normSl
 field_simp
 ring
end
lemma finPoly(hb:0<B) (hσ:σ^2=1) (hl:l≠1)
  (hw:w.2=l*w.1+h) (α β κ:ℝ):
  let F:=finWt B σ α β κ l h
  rawPoly α β κ (normSl B σ l) (coordX B w)/grDivisor B σ l =
   F*h^2/B^2+(-2*F*(1-l)*h/B^2)*w.1+finCoef B σ α β κ l h*w.1^2 +
   (siteA B σ β w+siteB B σ β w*l):=by
 let M:=normSl B σ l
 let I₀:=intercept σ l h
 let p:=coordX B w
 let y:=coordY σ w
 let F:=finWt B σ α β κ l h
 have hI:I₀=M*p+y:=((show normSl B σ l*coordX B w+coordY σ w=intercept σ l h from by
  have hn:=sub_ne_zero.mpr hl.symm
  unfold normSl coordX coordY intercept
  rw[hw]
  field_simp
  ring)).symm
 have hm:σ*(1-l)*M=-B*l:=by
  have hn:=sub_ne_zero.mpr hl.symm
  unfold M normSl
  field_simp
  linear_combination -l*hσ
 have hs:σ*(1-l)*rawPoly α β κ M p =
   F*p^2+(siteA B σ β w+siteB B σ β w*l):=by
  have hf:F=σ*(1-l)*(α*M^4+β*I₀^2+κ):=rfl
  rw[hf,hI,rawPoly]
  change _=_+(-σ*β*p^2*y^2+β*(2*B*p^3*y+σ*p^2*y^2)*l)
  linear_combination -(2*β*p^3*y)*hm
 have hp:p=((1-l)*w.1-h)/B:=by unfold p coordX;rw[hw];ring
 dsimp only
 rw[div_eq_iff (divisorNe hb hσ hl)]
 calc
  _=σ*(1-l)*rawPoly α β κ M p*grDivisor B σ l:=by
   rw[mul_right_comm,divisorInv hb hσ hl,one_mul]
  _=_:=by
   rw[hs,hp,finCoef]
   unfold F
   ring
lemma finShape(hσ:σ^2=1)(hl:l≠1)(hb:0<B)(α β h:ℝ):
  (1-l)*finCoef B σ α β 0 l h =
   σ*B^2*α*l^4+σ*β/B^2*(1-l)^2*h^2:=by
 have hn:=sub_ne_zero.mpr hl.symm
 unfold finCoef finWt normSl intercept
 field_simp
 ring_nf
 simp[show σ^5=σ by rw[show(5:ℕ)=2*2+1 by decide,pow_succ,pow_mul,
  hσ,one_pow,one_mul],show σ^3=σ by rw[pow_succ,hσ,one_mul]]
 ring
lemma finMixed(B σ κ l h:ℝ):
  finCoef B σ 0 0 κ l h=(σ*κ/B^2)*(1-l)^3:=by
 unfold finCoef finWt
 ring
def vertRedraw(B σ β h:ℝ):=2*β*B*(-h/B)^3*σ
lemma vertPoly(hb:0<B)(hσ:σ^2=1)
  (hw:w.2=1*w.1+h)(hz:z.2=1*z.1+h)(β k:ℝ):
  let C:=vertRedraw B σ β h
  let φ:=-B*k
  k*(coordY σ w-coordY σ z)^2/(-1/B) =
   (φ*z.1^2-C*h)+(-2*φ*z.1-C)*w.1+φ*w.1^2 +
   (siteA B σ β w+siteB B σ β w*1):=by
 have hp:coordX B w=-h/B:=by unfold coordX;rw[hw];ring
 dsimp only[siteA,siteB,vertRedraw]
 rw[hp,coordY,coordY,hw,hz]
 field_simp
 linear_combination -(B^3*k*(w.1-z.1)^2)*hσ
end
section
variable{Sit Lbl:Type*}{rAt:Sit->F3->Lbl}
  {X:Sit->R2}{m h:Lbl->ℝ}
namespace Readout
variable(D:Readout rAt X m)
def Usite(e:Sit):=absX (D.siteX e) D.scale D.θ (D.vert e)
def Vsite(e:Sit):=ordinate D.θ (D.vert e)
def redrawA(β:ℝ)(e:Sit):=siteA D.B D.σ β (X e)
def redrawB(β:ℝ)(e:Sit):=siteB D.B D.σ β (X e)
variable[Nonempty Sit]
lemma scanSite(hr:D.r₀=0) (e:Sit):
  St (scan (D.siteX e) D.scale) (coordX D.B (X e)):=
 scanVal (D.xTiny e) (D.horizVal hr e)
lemma Uval(hr:D.r₀=0) (e:Sit):St (D.Usite e) (coordX D.B (X e)):=
 absXVal D.θTiny (D.vertVal e).ltd (D.scanSite hr e)
lemma Vval(e:Sit):St (D.Vsite e) (coordY D.σ (X e)):=(D.vertVal e).addTiny (((D.θTiny.pow (by decide)).mul_left stFiveSixteen.ltd).mul ((D.vertVal e).ltd.pow 3))
lemma sgnVval(e:Sit):St (realVal D.σ*D.Vsite e) (X e).2:=by
 have hh:=(St.real D.σ).mul (D.Vval e)
 rw[coordY,←mul_assoc D.σ,←sq,D.sign,one_mul] at hh
 exact hh
def trial(hr:D.r₀=0):Trial X where
 x e:=realVal D.B*D.Usite e+realVal D.σ*D.Vsite e
 y e:=realVal D.σ*D.Vsite e
 xval e:=by
  have hh:=((St.real D.B).mul (D.Uval hr e)).add (D.sgnVval e)
  rw[coordX,mul_div_cancel₀ _ D.Bpos.ne',sub_add_cancel] at hh
  exact hh
 yval:=D.sgnVval
lemma finFit(hr:D.r₀=0) (hi:Inc rAt X m h) {ω M H:Scl}
  {α β κ:ℝ} {i:Lbl} (hl:m i≠1)
  (hM:St M (normSl D.B D.σ (m i)))
  (hw:∀e j,rAt e j=i ->
   St ((M*D.Usite e+D.Vsite e-H)/ω)
    (rawPoly α β κ (normSl D.B D.σ (m i)) (coordX D.B (X e)))):
  Fits rAt m (D.trial hr) ω (D.redrawA β) (D.redrawB β) i
   (finCoef D.B D.σ α β κ (m i) (h i)):=by
 let F:=finWt D.B D.σ α β κ (m i) (h i)
 let d:=realVal D.σ-M/realVal D.B
 have hd:St d (grDivisor D.B D.σ (m i)):=
  (St.real D.σ).sub (hM.div (St.real D.B) D.Bpos.ne')
 have hn:=divisorNe D.Bpos D.sign hl
 refine⟨(-M/realVal D.B)/d,H/d,F*(h i)^2/D.B^2,-2*F*(1-m i)*(h i)/D.B^2,?_,?_⟩
 ·have hh:=(hM.neg.div (St.real D.B) D.Bpos.ne').div hd hn
  rw[divisorSl D.Bpos D.sign hl] at hh
  exact hh
 ·intro e j he
  have hx:=hi e j
  rw[he] at hx
  have hh:=(hw e j he).div hd hn
  rw[finPoly D.Bpos D.sign hl hx] at hh
  convert hh using 1
  have hp:=scalar_pos D.Bpos
  have hdn:=hd.ne hn
  dsimp only[trial]
  rw[div_right_comm _ ω d]
  apply congrArg (·/ω)
  have hu:d=realVal D.σ-M/realVal D.B:=rfl
  field_simp
  field_simp at hu
  linear_combination realVal D.σ*D.Vsite e*hu +
   realVal D.B*D.Vsite e*sclSign D.sign
  rfl
lemma vertFit(hr:D.r₀=0) (hi:Inc rAt X m h) {ω N:Scl}
  {k:ℝ} {i:Lbl} (hl:m i=1) (z:Sit) (r:F3) (hz:rAt z r=i)
  (hN:Tiny N) (β:ℝ)
  (hw:∀e j,rAt e j=i ->
   St ((D.Usite e-D.Usite z-N*(D.Vsite e-D.Vsite z))/ω)
    (k*(coordY D.σ (X e)-coordY D.σ (X z))^2)):
  Fits rAt m (D.trial hr) ω (D.redrawA β) (D.redrawB β) i (-D.B*k):=by
 let C:=vertRedraw D.B D.σ β (h i)
 let φ:=-D.B*k
 let d:=-1/realVal D.B-realVal D.σ*N
 have hd:St d (-1/D.B):=(St.one.neg.div (St.real D.B) D.Bpos.ne').subTiny
  (hN.mul_left (Ltd.real D.σ))
 have hn:(-1:ℝ)/D.B≠0:=div_ne_zero (by norm_num) D.Bpos.ne'
 refine⟨(-1/realVal D.B)/d,(D.Usite z-N*D.Vsite z)/d,
  φ*(X z).1^2-C*h i,-2*φ*(X z).1-C,?_,?_⟩
 ·have hh:=(St.one.neg.div (St.real D.B) D.Bpos.ne').div hd hn
  rw[div_self hn,←hl] at hh
  exact hh
 ·intro e j he
  have hx:=hi e j
  have hy:=hi z r
  rw[he,hl] at hx
  rw[hz,hl] at hy
  have hh:=(hw e j he).div hd hn
  rw[vertPoly D.Bpos D.sign hx hy β k] at hh
  rw[hl]
  convert hh using 1
  have hp:=scalar_pos D.Bpos
  have hdn:=hd.ne hn
  dsimp only[trial]
  rw[div_right_comm _ ω d]
  apply congrArg (·/ω)
  have hu:d=-1/realVal D.B-realVal D.σ*N:=rfl
  field_simp
  field_simp at hu
  linear_combination realVal D.σ*D.Vsite e*hu -
   realVal D.B*N*D.Vsite e*(sclSign D.sign)
  rfl
end Readout
end
section
variable{Sit Lbl:Type*}{rAt:Sit->F3->Lbl}
  {X:Sit->R2}{m h:Lbl->ℝ}
namespace Readout
variable(D:Readout rAt X m)
def topHt(i:Lbl):=(D.H i-cosRad (D.A i))/D.θ
def lowHt(i:Lbl):=(D.H i+cosRad (D.A i))/D.θ
variable[Nonempty Sit]
section
variable(hr:D.r₀=0)(e:Sit)(j:F3)(hl:m (rAt e j)≠1)
include hr e j hl
lemma topEq (hu:D.upper j=true):
  D.topHt (rAt e j)-D.vert e =
   interaction (D.A (rAt e j)) (D.siteX e) D.θ:=by
 have hh:=D.fin_Ydir hr e j hl
 rw[Ydir,D.YEq,hu,branch,if_pos rfl,map_one,one_mul] at hh
 rw[topHt,interaction]
 have hp:=D.θPos
 field_simp
 linear_combination hh
lemma lowEq (hu:D.upper j=false):
  D.vert e-D.lowHt (rAt e j) =
   interaction (D.A (rAt e j)) (D.siteX e) D.θ -
    2*(1-cosRad (D.siteX e))/D.θ:=by
 have hh:=D.fin_Ydir hr e j hl
 rw[Ydir,D.YEq,hu,branch,if_neg (by decide),map_neg,map_one,neg_one_mul] at hh
 rw[lowHt,interaction]
 have hp:=D.θPos
 field_simp
 linear_combination -hh
lemma scanLab:
  St (scan (D.A (rAt e j)) D.r)
   (branch (D.upper j)*normSl D.B D.σ (m (rAt e j))):=
 scanVal (D.ATiny hr e j hl) (D.fin_A hr e j hl)
end
lemma topFit(hr:D.r₀=0) (hi:Inc rAt X m h) {ω:Scl}
  (hw:Resolution D.r D.scale ω) (z:Sit) (j:F3)
  (hl:m (rAt z j)≠1) (hu:D.upper j=true):
  let i:=rAt z j
  let α:=leftCoeff D.r D.scale ω
  let β:=rightCoeff D.r D.scale ω
  Fits rAt m (D.trial hr) ω (D.redrawA β) (D.redrawB β) i
   (finCoef D.B D.σ α β 0 (m i) (h i)):=by
 let i:=rAt z j
 have hp:=D.scanLab hr z j hl
 rw[hu,branch,if_pos rfl,one_mul] at hp
 have hM:=hp.mul (minusVal D.θTiny ((by
  have hh:=interVal (D.ATiny hr z j hl) (D.xTiny z) D.rPos D.sclPos D.θTiny
   (D.scanLab hr z j hl) (D.scanSite hr z)
  rw[←θ,←D.topEq hr z j hl hu] at hh
  simpa only[sub_add_cancel] using hh.ltd.add (D.vertVal z).ltd)))
 rw[mul_one] at hM
 dsimp only
 apply D.finFit hr hi (H:=ordinate D.θ (D.topHt i)) hl hM
 intro e r he
 have hj:=D.fixed e z r j he
 subst r
 have h₁:=D.topEq hr e j (by rwa[he]) hu
 rw[he] at h₁
 have hh:=upRes (D.ATiny hr z j hl) (D.xTiny e) hw hp
  (D.scanSite hr e) (D.vertVal e) h₁
 rw[rawPoly,zero_mul,add_zero]
 exact hh
section
variable(hr:D.r₀=0)(hi:Inc rAt X m h)(hw:Resolution D.r D.scale (D.scale/D.r))(z:Sit)(j:F3)(hl:m (rAt z j)≠1)
include hr hi hw z j hl
lemma lowFit (hu:D.upper j=false):
  let i:=rAt z j
  Fits rAt m (D.trial hr) (D.scale/D.r) (D.redrawA 0) (D.redrawB 0) i
   ((-D.σ/D.B^2)*(1-m i)^3):=by
 let i:=rAt z j
 have hp:=D.scanLab hr z j hl
 rw[hu,branch,if_neg (by decide),neg_one_mul] at hp
 have hM:=hp.neg
 rw[neg_neg] at hM
 have heq:(-D.σ/D.B^2)*(1-m i)^3 =
   finCoef D.B D.σ 0 0 (-1) (m i) (h i):=by
  rw[finMixed,mul_neg_one]
 change Fits _ _ _ _ _ _ i ((-D.σ/D.B^2)*(1-m i)^3)
 rw[heq]
 apply D.finFit hr hi (H:=D.lowHt i) hl hM
 intro e r he
 have hj:=D.fixed e z r j he
 subst r
 have h₁:=D.lowEq hr e j (by rwa[he]) hu
 rw[he] at h₁
 have hh:=loRes (D.ATiny hr z j hl) (D.xTiny e) hw hp
  (D.scanSite hr e) (D.vertVal e) h₁
 rw[rawPoly,zero_mul,zero_mul,zero_mul,zero_mul,zero_add,zero_add,neg_one_mul]
 exact hh
lemma topFitZero (hu:D.upper j=true):
  Fits rAt m (D.trial hr) (D.scale/D.r) (D.redrawA 0) (D.redrawB 0) (rAt z j) 0:=by
 have hh:=D.topFit hr hi hw z j hl hu
 dsimp only at hh
 rw[leftCoeffZero (D.rTiny hr) D.sclPos,
  rightCoeffZero (D.rTiny hr) D.sclTiny D.sclPos,finMixed,
  mul_zero,zero_div,zero_mul] at hh
 exact hh
end
end Readout
end
section
variable{Sit Lbl:Type*}{rAt:Sit->F3->Lbl}
  {X:Sit->R2}{m h:Lbl->ℝ}
namespace Readout
variable(D:Readout rAt X m)
def vertSize(z:Sit) (i:Lbl):=
 Passage.mass D.r D.scale (D.tang z i) (D.norm z i)
def vertCoef(ω:Scl)(z:Sit)(i:Lbl):=-D.B*(Passage.response (D.norm z i)*standard (D.vertSize z i/ω))
variable[Nonempty Sit]
def passage(hr:D.r₀=0)(z e:Sit)(j:F3)
  (he:rAt z j=rAt e j)(hl:m (rAt z j)=1):Passage where
 r:=D.r
 t:=D.scale
 b:=D.siteX z
 x:=D.siteX e
 Z:=D.vert z
 Y:=D.vert e
 s:=D.tang z (rAt z j)
 v:=D.norm z (rAt z j)
 rp:=D.rPos
 tp:=D.sclPos
 rt:=D.rTiny hr
 tt:=D.sclTiny
 bt:=D.xTiny z
 xt:=D.xTiny e
 zl:=(D.vertVal z).ltd
 yl:=(D.vertVal e).ltd
 bl:=(D.horizVal hr z).ltd
 chord:=D.vertChord z e j he hl
 sn:=D.vertNonzero z j hl
 ratio:=D.vertRecip z j hl
 gate:=D.vertOpen z j hl
 unit:=D.tangUnit z j
 next_unit:=by
  let i:=rAt z j
  have hx:D.Xdir z i-(D.siteX e-D.siteX z)=D.Xdir e i:=by
   unfold Xdir
   ring
  have hy:D.Ydir z i-(cosRad (D.siteX z)-cosRad (D.siteX e) +
    D.r*D.scale*(D.vert e-D.vert z))=D.Ydir e i:=by
   rw[Ydir,Ydir,D.YEq,D.YEq,θ]
   ring
  rw[←D.xdir,←D.ydir,hx,hy]
  unfold i
  rw[he]
  exact D.normUnit e j
section
variable(hr:D.r₀=0)
include hr
lemma vertSizeMixed(z:Sit)(j:F3)
  (hl:m (rAt z j)=1):Tiny (D.vertSize z (rAt z j)/(D.scale/D.r)):=(D.passage hr z z j rfl hl).massMixed
lemma vertCoefNe{ω:Scl}(z:Sit)(j:F3)
  (hl:m (rAt z j)=1)(hn:standard (D.vertSize z (rAt z j)/ω)≠0):D.vertCoef ω z (rAt z j)≠0:=mul_ne_zero (neg_ne_zero.mpr D.Bpos.ne')
  (mul_ne_zero (D.passage hr z z j rfl hl).responsePos.ne' hn)
lemma anchoredFit (hi:Inc rAt X m h) {ω:Scl}
  (hw:Resolution D.r D.scale ω) (z:Sit) (j:F3)
  (hl:m (rAt z j)=1) (hu:Ltd (D.vertSize z (rAt z j)/ω))
  (β:ℝ):
  let i:=rAt z j
  Fits rAt m (D.trial hr) ω (D.redrawA β) (D.redrawB β) i
   (D.vertCoef ω z i):=by
 let P:=D.passage hr z z j rfl hl
 dsimp only[vertCoef]
 apply D.vertFit hr hi hl z j rfl P.tiltTiny β
 intro e r he
 have hj:=D.fixed e z r j he
 subst r
 let Q:=D.passage hr z e j he.symm hl
 exact Q.resVal hw hu ((D.vertVal e).sub (D.vertVal z))
end
end Readout
end
section
variable{Sit Lbl:Type*}{rAt:Sit->F3->Lbl}
  {X:Sit->R2}{m h:Lbl->ℝ}
namespace Readout
variable(D:Readout rAt X m)
def HasLo:Prop:=∃z j,m (rAt z j)≠1∧D.upper j=false
def loLab(i:Lbl):Prop:=∃z j,rAt z j=i∧D.upper j=false
def strength:=-D.σ/D.B^2
def mixedCoeff(i:Lbl):=if D.loLab i then D.strength*(1-m i)^3 else 0
lemma strengthNe:D.strength≠0:=by
 exact div_ne_zero (neg_ne_zero.mpr (by
  intro he
  have hh:=D.sign
  rw[he] at hh
  norm_num at hh)) (pow_ne_zero _ D.Bpos.ne')
lemma upZero(z:Sit)(j:F3)(hu:D.upper j=true):
  D.mixedCoeff (rAt z j)=0:=by
 apply if_neg
 rintro⟨e,r,he,hr⟩
 rw[D.fixed e z r j he,hu] at hr
 contradiction
include D in
lemma sharedFin(z e:Sit)(j:F3)(hl:m (rAt z j)≠1):
  m (rAt e j)≠1:=by
 fin_cases j
 ·exact D.first e
 ·exact D.second e
 ·rcases D.third with h | h
  ·exact h e
  ·exact(hl (h z)).elim
lemma mixedCase(hL:D.HasLo)(h:Lbl->ℝ):
  ResCase rAt m h D.mixedCoeff:=by
 refine .mixed D.strength D.strengthNe ?_ ((fun e=>by
  obtain⟨z,j,hl,hu⟩:=hL
  constructor
  ·refine⟨j,?_⟩
   rw[mixedCoeff,if_pos (show D.loLab (rAt e j) from⟨e,j,rfl,hu⟩)]
   exact mul_ne_zero D.strengthNe (pow_ne_zero _ (sub_ne_zero.mpr (D.sharedFin z e j hl).symm))
  ·rcases D.top with h | h
   ·exact⟨0,D.upZero e 0 h,D.first e⟩
   ·exact⟨1,D.upZero e 1 h,D.second e⟩))
 intro i
 unfold mixedCoeff
 split
 ·exact Or.inr rfl
 ·exact Or.inl rfl
variable[Nonempty Sit]
lemma mixedScl(hr:D.r₀=0)(hL:D.HasLo):Resolution D.r D.scale (D.scale/D.r):=by
 obtain⟨z,j,hl,hu⟩:=hL
 exact (by
  refine⟨D.rPos,D.sclPos,div_pos D.sclPos D.rPos,(D.rTiny hr),D.sclTiny,(D.loScl z j hl hu),?_⟩
  have hh:=(phaseRatio (D.rTiny hr) D.sclPos).mul
   ((((D.rTiny hr).pow (n:=2) (by decide)).add (D.sclTiny.pow (n:=2) (by decide))).ltd)
  rw[div_mul_eq_mul_div] at hh
  exact((div_lt_iff₀ (div_pos D.sclPos D.rPos)).mp (hh.st.lt St.one one_pos)).le.trans
   (by rw[one_mul]))
lemma mixedFit(hr:D.r₀=0) (hi:Inc rAt X m h) (used:Used rAt)
  (hL:D.HasLo) (i:Lbl):
  Fits rAt m (D.trial hr) (D.scale/D.r) (D.redrawA 0) (D.redrawB 0) i (D.mixedCoeff i):=by
 obtain⟨z,j,rfl⟩:=used i
 have hw:=D.mixedScl hr hL
 by_cases hl:m (rAt z j)=1
 ·have hh:D.mixedCoeff (rAt z j)=0:=by simp[mixedCoeff,hl]
  rw[hh]
  exact (by
   have hu:=D.vertSizeMixed hr z j hl
   have hh:=D.anchoredFit hr hi hw z j hl hu.ltd 0
   dsimp only at hh
   rw[vertCoef,hu.st.standard,mul_zero,mul_zero] at hh
   exact hh)
 cases hu:D.upper j
 ·rw[mixedCoeff,if_pos (show D.loLab (rAt z j) from⟨z,j,rfl,hu⟩)]
  exact D.lowFit hr hi hw z j hl hu
 ·rw[D.upZero z j hu]
  exact D.topFitZero hr hi hw z j hl hu
end Readout
end
section
variable{r t ω u:Scl}
lemma ltdAtScl(hw:0<ω)(hu:|u|<=ω):Ltd (u/ω):=by
 apply Ltd.of_le _ Ltd.one
 rw[abs_div,absOfPos hw,div_le_one hw]
 exact hu
lemma stdAtScl(hw:0<ω)(hu:|u|=ω):standard (u/ω)≠0:=by
 have hh:=(ltdAtScl hw hu.le).st.abs
 rw[abs_div,absOfPos hw,hu,div_self hw.ne'] at hh
 intro he
 have hs:=hh.unique St.one
 rw[he,abs_zero] at hs
 exact zero_ne_one hs
lemma actBasic(hw:Resolution r t ω)(he:ω=r*t*(r^2+t^2)):
  leftCoeff r t ω≠0∨rightCoeff r t ω≠0:=by
 have hh:=hw.left.st.add hw.right.st
 rw[←add_div,←mul_add,←he,div_self hw.wp.ne'] at hh
 have hs:=hh.unique St.one
 by_contra! h
 unfold leftCoeff rightCoeff at h
 linarith
lemma maxResolution{Lbl:Type*}[FinT Lbl](G:Lbl->Scl)
  (hr:Tiny r)(ht:Tiny t)(hp:0<r)(hq:0<t)(hg:∀i,Tiny (G i)):
  ∃ω,Resolution r t ω∧(∀i,Ltd (G i/ω)) ∧
   (leftCoeff r t ω≠0∨rightCoeff r t ω≠0∨∃i,standard (G i/ω)≠0):=by
 let d:=r*t*(r^2+t^2)
 have hd:0<d:=by unfold d;positivity
 obtain⟨ω,hω,hh⟩:=(insert d (Finset.univ.image (fun i=>|G i|))).exists_max_image id (insert_nonempty _ _)
 have h₀:=hh d (mem_insert_self _ _)
 have hw:=hd.trans_le h₀
 have hs:Resolution r t ω:=⟨hp,hq,hw,hr,ht,(by
  rcases mem_insert.mp hω with h | h
  ·exact h.symm ▸ ((hr.mul ht.ltd).mul ((hr.ltd.pow 2).add (ht.ltd.pow 2)))
  ·obtain⟨i,_,rfl⟩:=inImg.mp h
   exact(hg i).abs),h₀⟩
 refine⟨ω,hs,fun i=>ltdAtScl hw ((fun i =>
  hh _ (mem_insert_of_mem (inImgOf _ (mem_univ i)))) i),?_⟩
 rcases mem_insert.mp hω with h | h
 ·exact(actBasic hs h).imp_right Or.inl
 ·obtain⟨i,_,he⟩:=inImg.mp h
  exact .inr (.inr ⟨i,stdAtScl hw he⟩)
end
section
variable{Sit Lbl:Type*}{rAt:Sit->F3->Lbl}
  {X:Sit->R2}{m h:Lbl->ℝ}
def Used.origin(u:Used rAt)(i:Lbl):=(u i).choose
def Used.slot(u:Used rAt)(i:Lbl):=(u i).choose_spec.choose
lemma Used.thru(u:Used rAt) (i:Lbl):
  rAt (u.origin i) (u.slot i)=i:=(u i).choose_spec.choose_spec
namespace Readout
variable(D:Readout rAt X m)
def sizeAt(u:Used rAt)(i:Lbl):=if m i=1 then D.vertSize (u.origin i) i else 0
def upCoeff(u:Used rAt) (h:Lbl->ℝ) (ω:Scl) (i:Lbl):=
 if m i=1 then D.vertCoef ω (u.origin i) i else
  finCoef D.B D.σ (leftCoeff D.r D.scale ω) (rightCoeff D.r D.scale ω)
   0 (m i) (h i)
variable[Nonempty Sit]{ω:Scl}
lemma sizeAtTiny(hr:D.r₀=0) (u:Used rAt) (i:Lbl):Tiny (D.sizeAt u i):=by
 by_cases hl:m i=1
 ·rw[sizeAt,if_pos hl]
  have hh:Tiny (D.vertSize (u.origin i) (rAt (u.origin i) (u.slot i))):=(D.passage hr (u.origin i) (u.origin i) (u.slot i) rfl (by rwa[u.thru])).massTiny
  rwa[u.thru] at hh
 ·rw[sizeAt,if_neg hl]
  exact St.zero
lemma upFit(hr:D.r₀=0) (hi:Inc rAt X m h) (u:Used rAt)
  (hL:¬D.HasLo) (hw:Resolution D.r D.scale ω)
  (hs:∀i,Ltd (D.sizeAt u i/ω)) (i:Lbl):
  let β:=rightCoeff D.r D.scale ω
  Fits rAt m (D.trial hr) ω (D.redrawA β) (D.redrawB β) i (D.upCoeff u h ω i):=by
 by_cases hl:m i=1
 ·have hm:=hs i
  rw[sizeAt,if_pos hl] at hm
  have hh:=D.anchoredFit hr hi hw (u.origin i) (u.slot i) (by rwa[u.thru])
   (by rwa[u.thru]) (rightCoeff D.r D.scale ω)
  dsimp only at hh ⊢
  rw[u.thru] at hh
  rw[upCoeff,if_pos hl]
  exact hh
 ·have hu:D.upper (u.slot i)=true:=by
   by_contra! h'
   exact hL ⟨u.origin i,u.slot i,by rwa[u.thru],Bool.eq_false_iff.mpr h'⟩
  have hh:=D.topFit hr hi hw (u.origin i) (u.slot i) (by rwa[u.thru]) hu
  dsimp only at hh ⊢
  rw[u.thru] at hh
  rw[upCoeff,if_neg hl]
  exact hh
lemma upCase[FinT Sit][FinT Lbl](hr:D.r₀=0)(hi:Inc rAt X m h)
  (hg:GeneratedOne rAt X m h)(u:Used rAt)(hL:¬D.HasLo):
  HasRes rAt X m h:=by
 obtain⟨ω,hw,hs,hu⟩:=maxResolution (D.sizeAt u)
  (D.rTiny hr) D.sclTiny D.rPos D.sclPos (D.sizeAtTiny hr u)
 obtain⟨f,g,hf⟩:=Fits.correct hi hg u hw.wt hw.wp.ne' (D.upFit hr hi u hL hw hs)
 refine⟨f,g,D.upCoeff u h ω,hf,.upper _ _ ((by
  have hσ:D.σ≠0:=by
   intro he
   have hh:=D.sign
   rw[he] at hh
   norm_num at hh
  have hb:=pow_ne_zero 2 D.Bpos.ne'
  rcases hu with hl | hr' | ⟨i,hi⟩
  ·exact .inl (mul_ne_zero (mul_ne_zero hσ hb) hl)
  ·exact .inr (.inl (div_ne_zero (mul_ne_zero hσ hr') hb))
  right
  right
  intro he
  have hz:D.upCoeff u h ω i=0:=congrFun he i
  by_cases hl:m i=1
  ·rw[upCoeff,if_pos hl] at hz
   rw[sizeAt,if_pos hl] at hi
   have hh:=D.vertCoefNe hr (ω:=ω) (u.origin i) (u.slot i)
    (by rwa[u.thru]) (by rwa[u.thru])
   rw[u.thru] at hh
   exact hh hz
  ·rw[sizeAt,if_neg hl,zero_div,St.zero.standard] at hi
   exact hi rfl)) ?_⟩
 intro i hl
 rw[upCoeff,if_neg hl]
 exact finShape D.sign hl D.Bpos _ _ _
include D in
lemma res[FinT Sit][FinT Lbl](hi:Inc rAt X m h)
  (hg:GeneratedOne rAt X m h)(u:Used rAt):
  HasRes rAt X m h:=by
 rcases D.Rnonneg.eq_or_lt with hr | hr
 ·by_cases hL:D.HasLo
  ·have hw:=D.mixedScl hr.symm hL
   obtain⟨f,g,hs⟩:=Fits.correct hi hg u hw.wt hw.wp.ne' (D.mixedFit hr.symm hi u hL)
   exact⟨f,g,D.mixedCoeff,hs,D.mixedCase hL h⟩
  ·exact D.upCase hr.symm hi hg u hL
 ·exact D.ordinary hr hi hg u
end Readout
end
end Geom
lemma resCase{Sit Lbl:Type*}[FinT Sit][FinT Lbl][Nonempty Sit]
  {η:ℝ}{rAt:Sit->F3->Lbl}{X:Sit->R2}{m h:Lbl->ℝ}
  (S:Pchs pchL pchA η)(hs:PhysSeries S)(B:Blowup S rAt X m)
  (hi:Inc rAt X m h)(hgen:GeneratedOne rAt X m h)
  (used:∀i,∃e r,rAt e r=i):
  ∃f g φ,QuadSection rAt X m f g φ∧ResCase rAt m h φ:=by
 obtain⟨A⟩:=Geom.sourceEx hs
 exact(A.readout B).res hi hgen used
end Angular
end RC
end

namespace RC.FR
lemma physCurvature{η:ℝ}(S:Pchs Angular.pchL Angular.pchA η)
  (hs:Angular.PhysSeries S):Curvature S:=by
 intro Sit Lbl i j k rAt X m h
 exact Angular.resCase S hs
lemma ofRankWins
  (win:∀ {η}(S:Pchs Angular.pchL Angular.pchA η),Wins S):((fun n : ℕ => (Erdos104.maxUnitCircleCount n : ℝ)) =o[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2)):=by
   apply ofCleanSparse
   intro ε hε
   by_contra! h
   have harb:∀K:ℕ,∃F:Fam,
     K<F.pts.card∧Angular.Dns F ε∧F.clean:=by
    intro K
    obtain⟨F,hF,hc,hd⟩:=h (K+1)
    exact⟨F,hF,hd.le,hc⟩
   obtain⟨η,_,S,hS⟩:=Angular.physPchs addSparse hε harb
   exact noWins (physCurvature S hS) ((fun S _=>win S) S hS)
end RC.FR

end
