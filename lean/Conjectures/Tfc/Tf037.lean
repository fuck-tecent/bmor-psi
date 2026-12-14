import Mathlib
import Conjectures.Tfc.Tf153
import Conjectures.Tfc.Tf017
-- Extends our TF011 radial selection and TF012 continuation to a nonmonotone weight.
-- We use kamyururi's TF015 and TF079, quietsmile's TF023 and the verified TF017 endpoint data.
-- The grid and path argument is dimension-independent up to the nodal step.
-- Compare the sector argument in the upstream TFC notes and the two-moment
-- criterion of seancorliss39-maker. The continuation overlaps our submitted TF020.
-- Here we prove the strict nodal estimate in every dimension using the first angular mode.
noncomputable section
open MeasureTheory Filter Set Topology TfcTf000
open scoped BoundedContinuousFunction RealInnerProductSpace
open MeasureTheory renaming volume → dv, Integrable → Ig
open Filter renaming Tendsto → Td
open TfcTf000 renaming rieszKernel → rK

namespace Reuse37
alias rKe:=rieszKernel_eq_norm_rpow
alias rCp:=rieszConstant_pos
alias iMA:=integral_mono_ae
alias mconst:=measurable_const
alias sqle:=Real.sqrt_le_sqrt
alias mfst:=measurable_fst
alias msnd:=measurable_snd
alias sqrtNN:=Real.sqrt_nonneg
alias ip2:=L2.inner_def
alias mEq:=mul_eq_zero
alias powL:=pow_le_pow_left₀
alias iComm:=real_inner_comm
alias sMul:=sub_mul
alias iProd:=integral_prod
alias iNN:=integral_nonneg_of_ae
alias iEq:=integral_eq_zero_iff_of_nonneg_ae
alias sNe:=sub_ne_zero
alias mulLE:=mul_le_mul
end Reuse37
open Reuse37
open N11 (mL mR tL tR mP mN mG mD mA mLC mC mZ zm mO om aZ aP aPN aR sZ lelt lene lng lngt sP sN absN absP abs0 nN minR maxER maxEL maxL divLT dP mdA dm md im smm ms psm psb isr rP rn rle rA sqt n0 nabs ia caa ic imul aa imem mbll lpm lps tof ofn cct csnd tc tU dZ gnh lnh sp snp snn0 ip lmi mbz)
open N11 (Op Acts)
open N11 renaming H → HH, Neg → Idx, One → OneN
section
open N12 N12.D

namespace R37

structure Track (N:ℕ) extends D N where
 cap:O
 high:0≤cap

namespace Track
variable {N:ℕ} (d:Track N)
def m (_t:T):=d.u
def n (t:T):=1+(1-t.val)*d.cap
def L (t:T) (x:O):=x^(d.m t)+x^(d.n t)
def A (t:T) (z:O):=if 0<z then sInf {x:O | 0<x∧z≤d.L t x} else 0
def B (t:T) (z:O):=let x:=d.A t z
 x/(d.m t*x^(d.m t)+d.n t*x^(d.n t))
def ρ (t:T) (z:E) (x:X N):=d.A t (d.V z x)
def W (t:T) (z:E) (x:X N):=d.B t (d.V z x)
def Sol (t:T) (z:E):=ev z∧d.R (d.ρ t z)=d.V z∧down (d.V z)∧∀x,0<d.V z x
def wr (t:T) (z:E) (r:O):=d.B t (d.P z r)
def Good (t:T) (z:E):=d.Sol t z∧∃U:Op N,Acts d.a (d.wr t z) U∧Idx U
def Lin (t:T) (z h:E):=ev h∧d.R (fun x=>d.W t z x*d.V h x)=d.V h
def K (t:T) (z:E):=d.box (d.R (d.ρ t z))
lemma n1 (t:T):1≤d.n t:=aR (mN (snn0 t.property.2) d.high)
lemma npos (t:T):0<d.n t:=zt.trans_le (d.n1 t)
end Track

structure Cover {N:ℕ} (a:O) (w:O→O):Prop where
 pos:∀r∈Ici (0:O),0<w r
 cont:ContinuousOn w (Ici (0:O))
 major:∃(c:O→O) (L:O),N11.Wt N a c∧0<L∧∀x:X N,w ‖x‖≤L*c ‖x‖
def Few {N:ℕ} (f:HH N):Prop:=
 ∃S:Set (X N),(∀ᵐ x∂volume,x∈S)∧
  ∀x∈S,∀y∈S,∀z∈S,‖x‖<‖y‖→‖y‖<‖z‖→0<f.val x→ f.val y<0→0<f.val z→False
def Mesh (N:ℕ):Prop:=
 ∀{a:O} {w:O→O} {U:Op N},Cover (N:=N) a w→Acts a w U→Idx U→
 (∃f,U f=f∧f≠0)→∃f,U f=f∧f≠0∧Few f
def Change (N:ℕ):Prop:=
 ∀{d:Track N} {t:T} {z:E} {U:Op N} {f:HH N},d.Sol t z→
 Cover (N:=N) d.a (d.wr t z)→Acts d.a (d.wr t z) U→Idx U→
 U f=f→ f≠0→Few f→OneN f∨OneN (-f)
def Bound (N:ℕ):Prop:=∀d:Track N,∃M:O,∀t z,d.Sol t z→‖z‖≤M
def Entry (N:ℕ):Prop:=∀{d:Track N} {p q:O} {z:E} {r:X N→O},N17.Setup d.toD p→
 d.n 0=q/p-1→N17.State d.toD p q z r→d.Good 0 z
def Path20 (N:ℕ):Prop:=Mesh N→Change N→Bound N→∀{d:Track N} {z y:E},d.v=1→d.Good 0 z→d.Good 0 y→z=y
lemma finish {N:ℕ} (entry:Entry N) (lift:Path20 N) (mesh:Mesh N) (change:Change N) (bound:Bound N)
 {a p q:O} (h:a< min 2 (N:O)) (hu:p<2)
 {f g:X N→O} (U:IsGroundState ⟨N,a,p,q⟩ f) (V:IsGroundState ⟨N,a,p,q⟩ g):
 TranslationEquivalent f g:=by
 have pp:=U.isAdmissible.p_pos
 have ha:=U.isAdmissible.2.1
 have hn:=U.isAdmissible.N_pos_real
 rcases le_total q (2*p) with l|l
 ·exact N12.main U.isAdmissible h hu l U V
 have A:Parameters.IsAdmissible ⟨N,a,p,2*p⟩:=by
  refine ⟨U.isAdmissible.1,ha,U.isAdmissible.2.2.1,U.isAdmissible.2.2.2.1,?_⟩
  change 2*(N:O)*p/((N:O)+a)<2*p
  rw[divLT (by positivity)]
  nlinarith only[mP ha pp]
 obtain ⟨d,rfl,h₁,h₂⟩:=D.ctx A h hu le_rfl
 have H:N17.Setup d p:=⟨A,hu,h₁,by rw[h₂,mul_div_cancel_right₀ _ pp.ne'];norm_num⟩
 let e:Track N:=⟨d,q/p-1-1,snn0 (H.one l)⟩
 have n:e.n 0=q/p-1:=by simp[Track.n,e]
 obtain ⟨z,r,Z,b,B⟩:=N17.enter H l U
 obtain ⟨y,s,Y,c,C⟩:=N17.enter H l V
 obtain rfl:=lift mesh change bound H.unit (entry H n Z) (entry H n Y)
 obtain rfl:=N17.sameDensity H Z Y
 refine ⟨b-c,?_⟩
 filter_upwards[B,(measurePreserving_add_right volume (-(b-c))).quasiMeasurePreserving.ae C]with x h1 h2
 change g (x+ -(b-c))=N17.back p r (x+ -(b-c)-c) at h2
 rw[show x+ -(b-c)-c=x-b by abel]at h2
 exact h1.trans h2.symm
end R37
end
section
open N11

namespace R37.Cover
variable {N:ℕ}
variable {a:R} {w:R→R}
lemma measurable (h:Cover (N:=N) a w):Measurable (fun x:X N=>w ‖x‖):=
 (h.cont.comp_continuous continuous_norm fun x=>nN x).measurable
lemma bounded (h:Cover (N:=N) a w):∃B:R,∀x:X N,w ‖x‖≤B:=by
 obtain ⟨c,L,hc,hL,b⟩:=h.major
 exact ⟨L*c 0,fun x=>(b x).trans (mL (hc.anti.antitoneOn (mem_Ici.mpr le_rfl)
   (nN x) (nN x)) hL.le)⟩
-- Transfer the compact radial action along multiplication by the
-- bounded square root of the ratio to a decreasing majorant.
lemma factor (h:Cover (N:=N) a w):
 ∃c:R→R,Wt N a c∧∃S M:Op N,Acts a c S∧M.toLinearMap.IsSymmetric∧
 (∀f:H N,∀ᵐ x∂dv,√(c ‖x‖)*(M f).val x=√(w ‖x‖)*f.val x)∧
 Acts a w (M.comp (S.comp M)):=by
 obtain ⟨c,L,hc,hL,b⟩:=h.major
 obtain ⟨S,s⟩:=N11.compact hc
 let u:=fun r=>√(w r)/√(c r)
 have m:Measurable (fun x:X N=>u ‖x‖):=h.measurable.sqrt.div (C11.measurable hc).sqrt
 have p (x:X N):0<√(c ‖x‖):=rtP (hc.pos _ (nN x))
 have B (x:X N):‖u ‖x‖‖≤√L:=by
   unfold u
   rw[n0 (by positivity),div_le_iff₀ (p x),←Real.sqrt_mul hL.le]
   exact sqle (b x)
 obtain ⟨M,A,F⟩:=Spectral079.mul_radial (μ:=dv) m.aestronglyMeasurable
   (aa _ B) ⟨u,aa _ fun _=>rfl⟩
 have G (f:H N):∀ᵐ x∂dv,√(c ‖x‖)*(M f).val x=√(w ‖x‖)*f.val x:=by
   filter_upwards[F f]with x hx
   rw[hx]
   unfold u
   rw[←mA,md _ (p x).ne']
 refine ⟨c,hc,S,M,s,A,G,?_,(s.cp.comp_clm M).clm_comp M,?_⟩
 · intro x y
   change inner R (M (S (M x))) y=inner R x (M (S (M y)))
   exact (A _ _).trans ((s.sym _ _).trans (A _ _))
 intro f
 filter_upwards[F (S (M f)),s.act (M f)]with x hx hy
 change (M (S (M f))).val x=_
 rw[hx,hy]
 unfold u
 rw[←mA,dm _ (p x).ne']
 congr 1
 apply ic
 filter_upwards[G f]with y hy
 rw[mA,hy,mA]
lemma acts (h:Cover (N:=N) a w):∃U:Op N,Acts a w U:=by
 obtain ⟨_,_,_,_,_,_,_,h⟩:=h.factor
 exact ⟨_,h⟩
end R37.Cover
open Spectral079 renaming coreMeasure → cM
open TF079Planar renaming Vals → Vs,Sites → Ix,dualForm → DF
open TF079Planar (RowNoThree IndexOne Null)
open Spectral079.Gal hiding H
open scoped Matrix
open N11.M11 N11.M11.Cells Metric ContinuousLinearMap

namespace R37.QGrid
variable {N:ℕ}
variable {a W:R} {w:R→R} (C:Cells N W)
-- The projection from TF011 uses the genuine weight on each shell.
lemma massP (hw:Cover (N:=N) a w) (i):0<C.mass w i:=by
 obtain ⟨B,H⟩:=hw.bounded
 have j:Ig (fun x:X N=>w ‖x‖) (cM N W):=by
   refine Integrable.of_bound hw.measurable.aestronglyMeasurable B ?_
   filter_upwards with x
   rw[n0 (hw.pos _ (nN x)).le]
   exact H x
 simpa only[integral_zero,mass]using C.strict i (integrable_const 0) j
   (fun x _=>hw.pos _ (nN x))
lemma lenP (hw:Cover (N:=N) a w) (i):0<C.len w i:=rtP (massP C hw i)
variable (hw:Cover (N:=N) a w) {E:H N→L[R] F N W}
 (hE:∀f:H N,∀ᵐ x∂cM N W,(E f).val x=√(w ‖x‖)*f.val x)
include hw hE in
lemma injV (v):∀ᵐ x∂dv,(C.inject w E v).val x=
  (ball 0 W).indicator (fun z=>√(w ‖z‖)*((C.len w (C.idx z))⁻¹*v (C.idx z))) x:=by
 obtain ⟨B,Hb⟩:=hw.bounded
 let g (x:X N):=√(w ‖x‖)*((C.len w (C.idx x))⁻¹*v (C.idx x))
 let u:=C.put (diag (fun i=>(C.len w i)⁻¹) v)
 have he:(fun x=>√(w ‖x‖)*u.val x)=ᵐ[cM N W] g:=by
  filter_upwards[C.putVal (diag (fun i=>(C.len w i)⁻¹) v)]with x hx
  unfold u;rw[hx];rfl
 have M:MemLp ((ball 0 W).indicator g) 2 dv:=by
  rw[memLp_indicator_iff_restrict mbll.nullMeasurableSet]
  refine (memLp_congr_ae he).mp ?_
  apply (lpm u.val).of_le_mul (c:=√B)
   (hw.measurable.sqrt.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
  filter_upwards with x
  rw[Pi.mul_apply,norm_mul,n0 (sqrtNN _)]
  exact mR (sqle
   (Hb x)) (nN _)
 have hr:M.toLp _∈H N:=by
  refine ⟨fun r=> if r<W then √(w r)*((C.len w (C.atR r))⁻¹*v (C.atR r)) else 0,?_⟩
  filter_upwards[M.coeFn_toLp]with x hx
  rw[hx]
  simp only[indicator,mem_ball_zero_iff,idx,g]
 suffices C.inject w E v=⟨_,hr⟩ by rw[this];exact M.coeFn_toLp
 apply ext_inner_left R
 intro f
 change inner R f (adjoint E u)=inner R f.val (M.toLp _)
 rw[adjoint_inner_right]
 change inner R (E f).val u.val=_
 simp only[iL2,ia]
 have h:(fun x=>f.val x*(M.toLp _) x)=ᵐ[dv]
   (ball 0 W).indicator (fun x=>f.val x*g x):=by
  filter_upwards[M.coeFn_toLp]with x hx
  rw[hx,←indicator_mul_right]
 rw[ic h,integral_indicator mbll]
 apply ic
 filter_upwards[hE f,he]with x hx Y
 rw[hx,←Y];ring
include hE in
def proj:Projection (IdH N) C.m where
 P:=LinearMap.pi fun i=>(C.len w i)⁻¹•((C.S.shellsLinear i).comp E.toLinearMap)
 J:=C.inject w E
 retract v:=by
  ext i
  let d:=(C.len w i)⁻¹*v i
  have hi:C.S.slice i (E (C.inject w E v))=C.len w i^2*d:=by
   rw[Shells.slice,len,sqt (massP C hw i).le,mass,←integral_mul_const]
   apply ic
   filter_upwards[ram (C.S.measurable i),rae (hE (C.inject w E v)),
    rae (rae (injV C hw hE v))]with x X he F
   rw[he,F,imem (C.sub _ X),C.index X,←mA,←sq,
    sqt (hw.pos _ (nN _)).le]
  change (C.len w i)⁻¹*C.S.shellsLinear i (E (C.inject w E v))=v i
  rw[Shells.shellsLinear_apply,hi]
  have:=lenP C hw i
  unfold d;field_simp
 adj f v:=by
  let z:=diag (fun i=>(C.len w i)⁻¹) v
  change inner R f (adjoint E (C.put z))=_
  rw[adjoint_inner_right,C.dual,dotProduct]
  apply sc rfl
  intro i _
  change ((C.len w i)⁻¹*v i)*C.S.slice i (E f)=
   ((C.len w i)⁻¹*C.S.shellsLinear i (E f))*v i
  rw[Shells.shellsLinear_apply];ring
include hE in
lemma project (f:H N) (i):C.len w i*(proj C hw hE).P f i=C.S.slice i (E f):=by
 change C.len w i*((C.len w i)⁻¹*C.S.shellsLinear i (E f))=_
 rw[mul_inv_cancel_left₀ (lenP C hw i).ne',Shells.shellsLinear_apply]
include hw hE in
lemma signs (v) (V:RowNoThree v):Few (C.inject w E v):=by
 let g (z:X N):=√(w ‖z‖)*((C.len w (C.idx z))⁻¹*v (C.idx z))
 let Z:={x | (C.inject w E v).val x=(ball 0 W).indicator g x}
 refine ⟨Z,injV C hw hE v,?_⟩
 intro x hx y hy z hz hxy hyz fx fy fz
 have h {x} (hx:x∈Z) (hn:(C.inject w E v).val x≠0):
   x∈C.S.cell (C.idx x)∧∃c:R,0<c∧(C.inject w E v).val x=c*v (C.idx x):=by
  change (C.inject w E v).val x=_ at hx
  rw[hx]at hn
  have h0:=mem_of_indicator_ne_zero hn
  rw[imem h0]at hx
  exact ⟨C.inside (mbz h0),_,mP
   (rtP (hw.pos _ (nN _))) (ip (lenP C hw _)),hx.trans (mA _ _ _).symm⟩
 obtain ⟨i,b,B,e⟩:=h hx fx.ne'
 obtain ⟨j,c,D,f⟩:=h hy fy.ne
 obtain ⟨k,d,G,g⟩:=h hz fz.ne'
 rw[e]at fx
 rw[f]at fy
 rw[g]at fz
 have vi:=(mPL B).mp fx
 have vj:v (C.idx y)<0:=tML (by rwa[mZ]) D.le
 have vk:=(mPL G).mp fz
 refine V _ _ _ ?_ ?_ vi vj vk
 · exact lng fun r=>(lt_or_eq_of_le r).elim
    (fun l=>hxy.not_ge (C.S.ordered _ _ l _ j _ i).le)
    (fun e=>vj.not_ge (by rw[e];exact vi.le))
 exact lng fun r=>(lt_or_eq_of_le r).elim
   (fun l=>hyz.not_ge (C.S.ordered _ _ l _ k _ j).le)
   (fun e=>vj.not_ge (e ▸ vk.le))
def Rule20 {m:ℕ} (K:Vs m→ₗ[R] Vs m):Prop:=
 ∀t:R,0<t→IndexOne (DF K t)→(∃v,Null (DF K t) v∧v≠0)→
   ∃v,K v=t•v∧v≠0∧RowNoThree v
include hw hE in
lemma matrix (A:0<a) (B:a< min 2 (N:R)) {M:ℕ} {c:R} (hc:0<c):
  ∃ (D:Projection (IdH N) C.m) (K:Vs C.m→ₗ[R] Vs C.m),
   (∀x y,K x⬝ᵥy=K y⬝ᵥx)∧Rule20 K∧
   (∀x y,K (D.P y)⬝ᵥD.P x=C.form (fun r s=>c*Sh N a M r s) (E x) (E y))∧
   ∀v,RowNoThree v→Few (D.J v):=by
 let b (i):=√c*C.len w i
 let D:=proj C hw hE
 refine ⟨D,gridK N a M C.B C.d b,?_,?_,?_,signs C hw hE⟩
 · intro x y
   simp only[gridK,mat,mVL,Matrix.mulVec,dotProduct,mo,summ]
   rw[sC]
   refine sc rfl fun i _=> sc rfl fun j _=>?_
   have hh (r s):Sh N a M r s=Sh N a M s r:=by
    simp only[Sh,Ch,min_comm r s,max_comm r s]
   rw[hh]
   ring
 · intro t ht hi hh
   obtain ⟨v,hv,hv',h3,_⟩:=selectRows (N:=N) A B M C.B C.d C.hb C.hd
     b (fun i=> mP (rtP hc) (lenP C hw i)) t ht hi hh
   exact ⟨v,hv,hv',h3⟩
 intro x y
 simp only[gridK,mat,mVL,Matrix.mulVec,dotProduct,mo,summ,form,key]
 refine sc rfl fun i _=> sc rfl fun j _=>?_
 rw[←project C hw hE y j,←project C hw hE x i]
 unfold b
 have h:=sqt hc.le
 dsimp only[D]
 linear_combination (Sh N a M (pt C.B C.d i) (pt C.B C.d j)*
  C.len w i*C.len w j*(proj C hw hE).P y j*(proj C hw hE).P x i)*h
end R37.QGrid

namespace R37.QGrid
variable {N:ℕ}
def Grid20 (T:Op N):Prop:=
 ∀δ:R,0<δ→∃ (m:ℕ) (D:Projection (IdH N) m) (K:Vs m→ₗ[R] Vs m),
  (∀x y,K x⬝ᵥy=K y⬝ᵥx)∧Rule20 K∧Close (IdH N-T) D K δ∧
   ∀v,RowNoThree v→Few (D.J v)
lemma grid {a:R} {w:R→R} {T:Op N} (hw:Cover (N:=N) a w) (ht:Acts a w T):Grid20 T:=by
 obtain ⟨c,u,S,M,hs,hM,v,r⟩:=hw.factor
 have HW (x y:H N):inner R x (T y)=inner R (M x) (S (M y)):=by
   have e:T y=M (S (M y)):=by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards[ht.act y,r.act y]with z A B using A.trans B.symm
   rw[e]
   exact (hM _ _).symm
 intro δ hd
 let J:=‖M‖+1
 have hj:0<J:=by unfold J;positivity
 have bj (x):‖M x‖≤J*‖x‖:=(M.le_opNorm x).trans (mR (aR zero_le_one) (nN _))
 have dj:=dP (half_pos hd) (sP hj)
 obtain ⟨W,F,hR,hF,h⟩:=meshC11 u hs dj
 let E:=F.comp M
 have hE (x:H N):∀ᵐ z∂cM N W,(E x).val z=√(w ‖z‖)*x.val z:=by
  filter_upwards[hF (M x),rae (v x)]with z A B using A.trans B
 let L:=‖E‖+1
 have hp:0<L:=by unfold L;positivity
 have hl (x):‖E x‖≤L*‖x‖:=(E.le_opNorm x).trans (mR (aR zero_le_one) (nN _))
 have he:=dP (half_pos hd) (sP hp)
 have hr:=sample u.dim u.ap u.alt (shift u.dim u.ap u.alt)
 obtain ⟨n,C,_,hn⟩:=pairGrid u hr hR he
 obtain ⟨D,K,A,hk,eq,V⟩:=matrix C hw hE u.ap u.alt (M:=n) (rp u)
 simp_rw[←top_eq]at eq
 refine ⟨C.m,D,K,A,hk,?_,V⟩
 intro x y
 have G: |pairing a (E x) (E y)-C.form (M11.topK N a n) (E x) (E y)| ≤
   δ/2*‖x‖*‖y‖:=by
  apply (hn (E x) (E y)).trans
  apply le_trans (mulLE (mL (hl x) he.le) (hl y) (nN _) (by positivity))
  exact le_of_eq (by field_simp)
 have P: |inner R x (T y)-pairing a (E x) (E y)|≤δ/2*‖x‖*‖y‖:=by
  rw[HW]
  apply (h (M x) (M y)).trans
  apply le_trans (mulLE (mL (bj x) dj.le) (bj y) (nN _) (by positivity))
  exact le_of_eq (by field_simp)
 rw[sub_apply,isr,eq,sub_sub_sub_cancel_left,abs_sub_comm]
 exact (abs_sub_le _ _ _).trans ((add_le_add P G).trans_eq (by ring))
-- The closed three-point sign condition survives normalisation and
-- an almost everywhere convergent subsequence of the grid modes.
lemma closed {v:ℕ→H N} {f:H N}
  (V:∀i,Few (v i)) (T:Td v atTop (𝓝 f)):Few f:=by
 choose S hs O using V
 have U:Td (fun n=>(v n).val) atTop (𝓝 f.val):=
  continuous_subtype_val.continuousAt.tendsto.comp T
 obtain ⟨φ,-,hφ⟩:=(tendstoInMeasure_of_tendsto_Lp U).exists_seq_tendsto_ae
 refine ⟨{x | (∀i,x∈S i)∧Td (fun n=>(v (φ n)).val x) atTop (𝓝 (f.val x))},
  (ae_all_iff.mpr hs).and hφ,?_⟩
 intro x X y Y z Z hxy hyz fx fy fz
 obtain ⟨i,I,J,K⟩:=((X.2.eventually (lnh fx)).and
  ((Y.2.eventually (gnh fy)).and (Z.2.eventually (lnh fz)))).exists
 exact O (φ i) x (X.1 _) y (Y.1 _) z (Z.1 _) hxy hyz I J K
lemma scale {v:H N} {b:R} (B:0<b) (h:Few v):Few (b•v):=by
 obtain ⟨S,hs,O⟩:=h
 have E:∀ᵐ x∂dv,(b•v).val x=b*v.val x:=lps _ _
 refine ⟨{x | x∈S∧(b•v).val x=b*v.val x},hs.and E,?_⟩
 intro x X y Y z Z hxy hyz F G I
 rw[X.2]at F
 rw[Y.2]at G
 rw[Z.2]at I
 exact O x X.1 y Y.1 z Z.1 hxy hyz ((mPL B).mp F)
  (tML (by rwa[mZ]) B.le) ((mPL B).mp I)
lemma normed {A:Op N} {v:H N} {ε:R} (h:v≠0) (f:Few v) (b:‖A v‖≤ε*‖v‖):
  ∃x:H N,‖x‖=1∧‖A x‖≤ε∧Few x:=by
 have Z:=norm_pos_iff.mpr h
 refine ⟨‖v‖⁻¹•v,?_,?_,scale (ip Z) f⟩
 · rw[norm_smul,nabs,absP (ip Z),im Z.ne']
 rw[ms,norm_smul,nabs,absP (ip Z),inv_mul_eq_div]
 exact (div_le_iff₀ Z).mpr b
lemma smallMode20 {T:Op N} (S:T.toLinearMap.IsSymmetric)
  (hn:Idx T) (hk:∃k,T k=k∧k≠0) (hM:Grid20 T) {ε:R} (E:0<ε):
  ∃f:H N,‖f‖=1∧‖(IdH N-T) f‖≤ε∧Few f:=by
 have hp:Positive (IdH N) 1:=
  ⟨fun _ _=>rfl,one_pos,fun x=>by simp[quad,IdH]⟩
 have hL:(IdH N-T).toLinearMap.IsSymmetric:=hp.1.sub S
 obtain ⟨g,G,htan⟩:=hn
 obtain ⟨k,hk,hk'⟩:=hk
 have hk0:(IdH N-T) k=0:=sub_eq_zero.mpr hk.symm
 obtain ⟨s,δ,S,hs',hδ,hδ',ht,hneg⟩:=choose_tol hp G E
 obtain ⟨m,D,K,M,hk,hd,hlift⟩:=hM δ hδ
 obtain ⟨t,ht',hi,hh⟩:=threshold hp hL G htan hk0 hk' S hs' hδ' hneg M hd
 obtain ⟨v,V,hv',O⟩:=hk t ((sp hs').trans_le ht'.1) hi hh
 exact normed (proj_ne D v hv') (hlift v O) ((mode_estimate V ht' hd hδ).trans (mR ht (nN _)))
lemma gridMode20 {T:Op N} (hs:T.toLinearMap.IsSymmetric) (C:IsCompactOperator T)
  (hn:Idx T) (E:∃f:H N,T f=f∧f≠0) (h:Grid20 T):
  ∃f:H N,T f=f∧f≠0∧Few f:=by
 choose v V he' O using fun n:ℕ=>
  smallMode20 hs hn E h (show 0<(1:R)/((n:R)+1) by positivity)
 have Z:Td (fun i=>v i-T (v i)) atTop (𝓝 0):=
  squeeze_zero_norm he' tInv
 obtain ⟨S,hS,hsub⟩:=IsCompactOperator.image_closedBall_subset_compact
  (f:=T.toLinearMap) C 1
 obtain ⟨y,-,φ,hφ,hlim⟩:=hS.tendsto_subseq (x:=fun i=>T (v i))
  (fun i=>hsub ⟨v i,by simp[V],rfl⟩)
 have ht:Td (fun i=>v (φ i)) atTop (𝓝 y):=by
  simpa only[Function.comp_def,sub_add_cancel,zero_add] using
   (Z.comp hφ.tendsto_atTop).add hlim
 have h1:‖y‖=1:=tU ht.norm (by simpa only[V] using
  (tc (x:=(1:R)) (f:=atTop (α:=ℕ))))
 refine ⟨y,tU (T.continuous.continuousAt.tendsto.comp ht) hlim,?_,
  closed (fun i=>O (φ i)) ht⟩
 exact nnz (by rw[h1];norm_num)
end R37.QGrid

theorem R37.mesh20 {N:ℕ}:R37.Mesh N:=by
 intro a w U h u g e
 exact R37.QGrid.gridMode20 u.sym u.cp g e (R37.QGrid.grid h u)
end
open N12 N12.D

namespace R37

namespace Track
variable {N:ℕ} (d:Track N)
section
lemma np12 (t:T):0<d.n t:=d.npos t
lemma mn12 (t:T):0≤d.m t:=d.hu.le
lemma mu12 (t:T):d.m t≤d.u:=le_rfl
lemma vn12 (t:T):d.v≤d.n t:=d.hv.trans (d.n1 t)
lemma mn (t:T):d.m t<d.n t:=d.u1.trans_le (d.n1 t)
lemma Lmono (t:T):StrictMonoOn (d.L t) (Ici 0):=
 fun _ hx _ _ h=>add_lt_add_of_le_of_lt
   (rle hx h.le (d.mn12 t)) (Real.rpow_lt_rpow hx h (d.np12 t))
lemma Lzero (t:T):d.L t 0=0:=by simp[L,m,rZ d.hu.ne',rZ (d.np12 t).ne']
lemma rev (t:T) (z:O):0≤d.A t z∧
    (d.A t z=0∧z≤d.L t 0∨0<d.A t z∧d.L t (d.A t z)=z):=by
 have he:0<z↔d.L t 0<z:=by rw[d.Lzero]
 rw[A,if_congr he rfl rfl]
 split
 · rename_i h
   have Z:0<z:=he.mpr h
   have C:Continuous (d.L t):=(rcp (d.mn12 t)).add
     (rcp (d.np12 t).le)
   have D:=rP Z (d.n t)⁻¹
   have hl:z≤d.L t (z^(d.n t)⁻¹):=by
     rw[L,Real.rpow_inv_rpow Z.le (d.np12 t).ne']
     exact aL (by positivity)
   obtain ⟨y,Y,e⟩:=intermediate_value_Icc D.le C.continuousOn ⟨h.le,hl⟩
   have hp:0<y:=(d.Lmono t).lt_iff_lt (mem_Ici.mpr le_rfl) Y.1 |>.mp (e.symm ▸ h)
   have I:IsLeast {x:O | 0<x∧z≤d.L t x} y:=
     ⟨⟨hp,e.ge⟩,fun x hx=>((d.Lmono t).le_iff_le hp.le hx.1.le).mp (e.trans_le hx.2)⟩
   rw[I.csInf_eq]
   exact ⟨hp.le,Or.inr ⟨hp,e⟩⟩
 · exact ⟨le_rfl,Or.inl ⟨rfl,lngt (by assumption)⟩⟩
lemma An (t:T) (z:O):0≤d.A t z:=(d.rev t z).1
lemma Aord {x:O} (t:T) (z:O) (hx:0<x):
    (d.A t z<x↔z<d.L t x)∧(x<d.A t z↔d.L t x<z):=by
 rcases (d.rev t z).2 with⟨h,g⟩|⟨h,g⟩
 · have l:=g.trans_lt (d.Lmono t (mem_Ici.mpr le_rfl) hx.le hx)
   simp[h,hx,hx.not_gt,l,l.not_gt]
 exact ⟨by simpa only[g]using ((d.Lmono t).lt_iff_lt h.le hx.le).symm,
        by simpa only[g]using ((d.Lmono t).lt_iff_lt hx.le h.le).symm⟩
lemma Ain {t:T} {z:O} (Z:0<z):0<d.A t z∧d.L t (d.A t z)=z:=
 (d.rev t z).2.resolve_left fun h=>Z.not_ge ((d.Lzero t) ▸ h.2)
lemma Aout {t:T} {x:O} (hx:0<x):d.A t (d.L t x)=x:=by
 have h:=d.Ain (t:=t) (show 0<d.L t x by unfold L;positivity)
 exact (d.Lmono t).injOn h.1.le hx.le h.2
lemma Aan (t:T):Monotone (d.A t):=by
 intro x y h
 by_contra! he
 have hx:=(d.An t y).trans_lt he
 exact ((d.Aord t y hx).1.mp he).not_ge
   (h.trans' (lngt fun ht=>(lt_irrefl _) ((d.Aord t x hx).1.mpr ht)))
lemma Bnn (t:T) (x:O):0≤d.B t x:=by
 have:=d.mn12 t;have:=d.np12 t;have:=d.An t x
 unfold B;positivity
lemma Cm:Continuous d.m:=by unfold m;fun_prop
lemma Cn:Continuous d.n:=by unfold n;fun_prop
lemma Ac:Continuous fun p:T×O=>d.A p.1 p.2:=by
 have Lc (y:O) (Y:0<y):Continuous fun p:T×O=>d.L p.1 y:=
   (cct.rpow (d.Cm.comp continuous_fst) fun _=>Or.inl Y.ne').add
   (cct.rpow (d.Cn.comp continuous_fst) fun _=>Or.inl Y.ne')
 refine continuous_iff_continuousAt.mpr fun p=>tendsto_order.mpr ⟨?_,?_⟩
 · intro x hx
   rcases lt_or_ge x 0 with h|h
   · exact evf fun _=>h.trans_le (d.An _ _)
   obtain ⟨y,Y,g⟩:=exists_between hx
   have hp:=h.trans_lt Y
   filter_upwards[(isOpen_lt (Lc y hp) csnd).mem_nhds
     ((d.Aord p.1 p.2 hp).2.mp g)]with q he using Y.trans ((d.Aord _ _ hp).2.mpr he)
 intro x hx
 have hp:=(d.An _ _).trans_lt hx
 filter_upwards[(isOpen_lt csnd (Lc x hp)).mem_nhds
   ((d.Aord p.1 p.2 hp).1.mp hx)]with q he using (d.Aord _ _ hp).1.mpr he
lemma Grow (t:T) (z:O):d.A t z≤ |z|^(1/d.u):=by
 rcases (d.rev t z).2 with⟨e,_⟩|⟨hx,Z⟩
 · rw[e];positivity
 have h:d.A t z^d.u≤z:=(aR (by positivity:0≤d.A t z^d.n t)).trans Z.le
 have H:=rle (by positivity) (h.trans (las z)) (ip d.hu).le
 rwa[Real.rpow_rpow_inv hx.le d.hu.ne',←one_div]at H
lemma rc (t:T) (z:E):Continuous (d.ρ t z):=d.Ac.comp (cct.prodMk (d.Vc z))
lemma radb (t:T) (z:E) (x:X N): |d.ρ t z x| ≤‖z‖^(1/d.u)*d.dec x:=by
 have U:=d.hu
 rw[ρ,abs0 (d.An _ _)]
 apply (d.Grow t _).trans
 simpa[dec,b,dmi]using d.rpowV z x (1/d.u) (by positivity)
lemma rbd (t:T) (z:E):∃C:O,∀x, |d.ρ t z x| ≤C:=by
 have U:=d.hu
 refine ⟨‖z‖^(1/d.u),fun x=>?_⟩
 rw[ρ,abs0 (d.An _ _)]
 exact (d.Grow t _).trans (rle (absN _) (d.Vsmall z x) (by positivity))
lemma elaw {t:T} {z:E} (h:d.Sol t z) (x:X N):
 0<d.ρ t z x∧d.L t (d.ρ t z x)=d.V z x:=d.Ain (t:=t) (h.2.2.2 x)
lemma ri (t:T) (z:E):Ig (d.ρ t z) dv:=by
 refine ((TfcTf023.integrable_one_add_norm_neg d.base.2.2.2).const_mul
  (‖z‖^(1/d.u))).mono' (d.rc t z).aestronglyMeasurable ?_
 exact evf fun x=>by rw[nabs];exact d.radb t z x
lemma rr (t:T) (z:E):d.Row (d.ρ t z):=by
 exact TfcTf023.integrable_riesz_mul_signed d.hn d.ha d.small d.base.2.2.2
  (show 0≤‖z‖^(1/d.u) by positivity) _ (d.rc t z).aestronglyMeasurable (d.radb t z)
lemma rd (M:O):∃C:O,0≤C∧∀t z,‖z‖≤M→Dom d.b C (d.ρ t z):=by
 have u:=d.hu
 refine ⟨|M|^(1/d.u),by positivity,fun t z Z=>⟨(d.rc t z).aestronglyMeasurable,
   fun x=>(d.radb t z x).trans ?_⟩⟩
 exact mR (rle (nN _)
  (Z.trans (las M)) (by positivity)) (by unfold dec;positivity)
lemma VK (t:T) (z:E):d.V (d.K t z)=d.R (d.ρ t z):=by
 obtain ⟨_,c,h⟩:=d.rd ‖z‖
 exact d.boxR c (h t z le_rfl) fun x y e=>by simp only[ρ,V,e]
lemma fixed {t:T} {z:E} (h:d.Sol t z):d.K t z=z:=
 d.det (d.evb _) h.1 ((d.VK t z).trans h.2.1)
lemma Klim {t:T} {z:E} {s:ℕ→T} {y:ℕ→E} (a:Td s atTop (𝓝 t)) (b:Td y atTop (𝓝 z)):
 Td (fun i=>d.K (s i) (y i)) atTop (𝓝 (d.K t z)):=by
 obtain ⟨M,h⟩:=(Metric.isBounded_range_of_tendsto y b).exists_norm_le
 obtain ⟨C,c,g⟩:=d.rd (max M ‖z‖)
 exact d.boxcv c (fun i=>g _ _ ((h _ (mem_range_self i)).trans (maxL ..))) (g _ _ (lmr ..))
  (evf fun x=>(d.Ac.tendsto (t,d.V z x)).comp (a.prodMk_nhds (d.Vlim b x)))
lemma anti {t:T} {z:E} (h:d.Sol t z):down (d.ρ t z):=by
 intro x y hxy
 have s:=h.2.2.1 _ _ hxy
 refine (d.Aan t s.le).lt_of_ne ?_
 intro e
 exact s.ne ((d.elaw h y).2.symm.trans ((congrArg (d.L t) e).trans (d.elaw h x).2))
lemma strict (t:T):StrictMonoOn (d.A t) (Ioi 0):=by
 intro x hx y hy h
 exact ((d.Aord t y (d.Ain (t:=t) hx).1).2.mpr (by rw[(d.Ain (t:=t) hx).2];exact h))
end
section
lemma Bpow (t:T) (z:O):d.B t z≤d.u⁻¹*(max z 0)^(1/d.u-1):=by
 have m:=d.hu
 rcases (d.An t z).eq_or_lt with h|h
 · simp only[B,←h,zero_div];positivity
 have y:0<z:=by by_contra! h0;simp[A,h0.not_gt]at h
 rw[maxEL y.le]
 have x:=N17.slopeBound d.hu d.u1 (d.npos t) h (d.Grow t z)
 rw[←rM (absN _),absP y,show 1/d.u*(1-d.u)=1/d.u-1 by field_simp]at x
 exact (las _).trans x
lemma Bc:Continuous fun p:T×O=>d.B p.1 p.2:=by
 apply continuous_iff_continuousAt.mpr
 rintro ⟨t,z⟩
 rcases (d.rev t z).2 with⟨e,g⟩|⟨hx,_⟩
 · rw[ContinuousAt,show d.B t z=0 by simp[B,e]]
   rw[d.Lzero]at g
   have hnn:=evf (f:=𝓝 (t,z)) (fun p=>d.Bnn p.1 p.2)
   apply squeeze_zero' hnn (evf fun p=>d.Bpow p.1 p.2)
   have C:Continuous fun p:T×O=>d.u⁻¹*(max p.2 0)^(1/d.u-1):=
     cct.mul ((rcp d.up.le).comp (csnd.max cct))
   simpa only[maxER g,rZ d.up.ne',mZ]using C.tendsto (t,z)
 have A:=d.Ac.continuousAt (x:=(t,z))
 have M:=(d.Cm.comp (continuous_fst (Y:=O))).continuousAt (x:=(t,z))
 have hn:=(d.Cn.comp (continuous_fst (Y:=O))).continuousAt (x:=(t,z))
 exact A.div ((M.mul (A.rpow M (Or.inl hx.ne'))).add (hn.mul (A.rpow hn (Or.inl hx.ne'))))
   (show d.m t*d.A t z^d.m t+d.n t*d.A t z^d.n t≠0 by
     have:=d.mn12 t;have:=d.np12 t;positivity)
lemma Bd (t:T) (x:O):HasDerivAt (d.A t) (d.B t x) x:=by
 by_cases hx:0<x
 · have ha:=(d.Ain (t:=t) hx).1
   have G:Continuous (d.A t):=d.Ac.comp (cct.prodMk continuous_id)
   have F:HasDerivAt (d.L t)
       ((d.m t*d.A t x^d.m t+d.n t*d.A t x^d.n t)/d.A t x) (d.A t x):=by
     apply ((dpow (p:=d.m t) (Or.inl ha.ne')).add
       (dpow (p:=d.n t) (Or.inl ha.ne'))).congr_deriv
     rw[rS ha,rS ha,ro];ring
   have:=show 0<d.m t from d.hu;have:=d.np12 t
   rw[B,←inv_div]
   refine HasDerivAt.of_local_left_inverse G.continuousAt F (by positivity) ?_
   filter_upwards[lnh hx]with y Y using (d.Ain (t:=t) Y).2
 have e:d.A t x=0:=by simp[A,hx]
 rw[hasDerivAt_iff_tendsto_slope_zero]
 simp only[B,e,zero_div,sZ,smm]
 apply squeeze_zero_norm' (a:=fun y:O=> |y|^(1/d.u-1))
 · filter_upwards[self_mem_nhdsWithin]with y Y
   have hp:=abs_pos.mpr (show y≠0 from Y)
   rw[nabs,abm,abs_inv,abs0 (d.An _ _),rS hp,ro]
   have he:=d.Aan t (show x+y≤y from add_le_of_nonpos_left (lngt hx))
   exact (mL (he.trans (d.Grow t y)) (by positivity)).trans_eq (by ring)
 apply tendsto_nhdsWithin_of_tendsto_nhds
 have C:Continuous fun y:O=> |y|^(1/d.u-1):=
   (rcp d.up.le).comp continuous_abs
 simpa only[abs_zero,rZ d.up.ne',mZ]using C.tendsto 0
lemma grad12 (K:O):∃C:O,0<C∧∀t z,‖z‖≤K→∀x c,
 |c|≤|d.V z x| → |d.B t c| ≤C*(1+‖x‖)^(-(d.b-d.s)):=by
 let e:=1/d.u-1
 have i:0≤e:=d.up.le
 have:=d.hu
 refine ⟨d.u⁻¹*(1+|K|)^e,by positivity,fun t z Z x c hc=>?_⟩
 rw[abs0 (d.Bnn ..)]
 apply (d.Bpow t c).trans
 rw[mA,show -(d.b-d.s)= -d.s*e by unfold b e;ring]
 apply mL _ (by positivity)
 exact ((rle (lmr _ _) (max_le ((las _).trans hc) (absN _)) i).trans (d.rpowV z x e i)).trans
   (mR (rle (nN z)
     (Z.trans ((las K).trans (aL zl))) i) (by positivity))
lemma Wbound (K:O):∃C:O,0<C∧∀t z,‖z‖≤K→∀x,
 |d.W t z x| ≤C*(1+‖x‖)^(-(d.b-d.s)):=by
 obtain ⟨C,hC,h⟩:=d.grad12 K
 exact ⟨C,hC,fun t z Z x=>h t z Z x _ le_rfl⟩
lemma bridge (s:T) (x y:O):
 ∃c∈uIcc y x,d.A s x-d.A s y=d.B s c*(x-y):=by
 simpa[segment_eq_uIcc,mC]using domain_mvt
   (fun r _=>(d.Bd s r).hasFDerivAt.hasFDerivWithinAt)
   convex_univ (mem_univ y) (mem_univ x)
lemma Wc (t:T) (z:E):Continuous (d.W t z):=by
 have h:Continuous fun x:X N=>(t,d.V z x):=cct.prodMk (d.Vc z)
 unfold W
 simpa only[Function.comp_def]using d.Bc.comp h
lemma Wm (t:T) (z:E):Measurable (d.W t z):=(d.Wc t z).measurable
lemma Wi (t:T) (z g:E):
 Ig (fun x=>d.W t z x*d.V g x) dv:=by
 obtain ⟨C,hC,h⟩:=d.Wbound ‖z‖
 refine ((TfcTf023.integrable_one_add_norm_neg d.base.2.2.2).const_mul
  (C*‖g‖)).mono' ((d.Wc t z).mul (d.Vc g)).aestronglyMeasurable ?_
 exact evf fun x=>by rw[nabs];exact d.prod g x (h t z le_rfl x)
end
end Track

namespace Track
variable {N:ℕ} (d:Track N) {t:T} {z:E}
lemma ord20 (h:d.Sol t z) (x y:X N) (l:‖y‖≤‖x‖):d.V z x≤d.V z y:=by
 rcases l.eq_or_lt with e|e
 · simp[V,e]
 exact (h.2.2.1 y x e).le
lemma curve {t:T} {z:E} (h:d.Sol t z):
 ∃ (y:ℕ→E) (u c:ℕ→O),Td y atTop (𝓝 z)∧
  (∀n,0<u n)∧(∀n,d.K t (y n)=(1+u n)•y n)∧
  (∀n x,d.V z x≤d.V (y n) x)∧(∀i,1<c i)∧Td c atTop (𝓝 1)∧
  (∀i x,d.V (y i) x=d.V z ((c i)⁻¹•x))∧∀i,d.V (y i) 0=d.V z 0:=by
 obtain ⟨c,m,p,l⟩:=exists_seq_strictAnti_tendsto (1:O)
 obtain ⟨B,bp,g⟩:=d.rd ‖z‖
 let F:=fun (n:ℕ) x=>d.ρ t z ((c n)⁻¹•x)
 have pc (n):0<c n:=zt.trans (p n)
 have pb:=d.zeroP.trans d.base.2.2.2
 have bound (r:O) (pr:0<r) (q:r≤c 0) (x:X N):
   |d.ρ t z (r⁻¹•x)| ≤B*(c 0)^d.b*coat N d.b x:=by
  refine ((g t z le_rfl).2 _).trans ?_
  rw[mA B]
  apply mL _ bp
  rw[coat,coat,rNeg (by positivity),rNeg (by positivity),
    ←dmi,ld (by positivity),
    inv_mul_eq_div,divLE (by positivity),
    ←rMu (pc 0).le (by positivity)]
  apply rle (by positivity) _ pb.le
  rw[nsm,n0 (by positivity),mul_add,mO,←mA]
  have e:1≤c 0*r⁻¹:=by rw[←dmi];exact (one_le_div pr).mpr q
  linarith[le_mul_of_one_le_left (nN x) e,p 0]
 have H (n):Dom d.b (B*(c 0)^d.b) (F n):=
  ⟨((d.rc t z).comp (continuous_const_smul (c n)⁻¹)).aestronglyMeasurable,
    bound _ (pc n) (m.antitone (Nat.zero_le n))⟩
 have G:Dom d.b (B*(c 0)^d.b) (d.ρ t z):=
  ⟨(d.rc t z).aestronglyMeasurable,by simpa using bound 1 zt (p 0).le⟩
 let b:=fun n=>d.box (d.R (F n))
 let a:=fun n=>c n^d.a
 let y:=fun n=>(a n)⁻¹•b n
 have ap n:1<a n:=Real.one_lt_rpow (p n) d.ha
 have ap' n:0<a n:=zt.trans (ap n)
 have bb:0≤B*(c 0)^d.b:=by have:=pc 0;positivity
 have eq (n) (x:X N):d.V (y n) x=d.V z ((c n)⁻¹•x):=by
  have fr:rad (F n):=fun u v e=>by simp[F,ρ,V,nsm,e]
  have r:=congrFun (d.boxR bb (H n) fr) x
  rw[show d.V (y n) x=(a n)⁻¹*d.V (b n) x by simp[y,V,P,mA],
    show d.V (b n) x=d.R (F n) x from r]
  unfold F
  rw[d.scale _ (pc n),h.2.1,inv_mul_cancel_left₀ (ap' n).ne']
 refine ⟨y,fun n=>a n-1,c,?_,fun n=> sp (ap n),?_,?_,p,l,eq,fun i=>by rw[eq,smul_zero]⟩
 · have h0:Td b atTop (𝓝 z):=by
     nth_rw 1 [←d.fixed h]
     apply d.boxcv bb H G
     exact evf fun x=>(d.rc t z).continuousAt.tendsto.comp (by
       simpa using (l.inv₀ one_ne_zero).smul_const x)
   have h1:Td a atTop (𝓝 1):=by simpa using l.rpow_const (p:=d.a) (.inl one_ne_zero)
   simpa using (h1.inv₀ one_ne_zero).smul h0
 · intro n
   have e:d.ρ t (y n)=F n:=funext fun x=>congrArg (d.A t) (eq n x)
   rw[K,e,add_sub_cancel]
   exact (smul_inv_smul₀ (ap' n).ne' (b n)).symm
 · intro n x
   rw[eq]
   exact d.ord20 h _ _ (Pay.sh (p n) _)
open Metric
open Slide015 (quarter quarter_at quarter_pos)
lemma under20 {f:X N→O} (I:Ig f) (P:∀x,0≤f x) (x:X N) (hx:0<‖x‖)
 (v:O) (H:∀y:X N,‖y‖<‖x‖→v≤f y):
 ‖x‖^(N:O)*quarter N*v≤∫y,f y:=by
 rw[←quarter_at _ hx,←smm,←setIntegral_const]
 exact (setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
   I.integrableOn mbll (fun y Y=>H y (mbz Y))).trans (sli I (evf P))
lemma smallCost20:∃r:O,0<r∧d.R (cut (fun _=>1) r) 0≤1/2:=by
 let f:X N→O:=fun _=>1
 have L:Td (fun r:O=>r^d.a*d.R (cut f 1) 0) (𝓝[>] 0) (𝓝 0):=by
  simpa[rZ d.ha.ne']using (((rcp d.ha.le).continuousWithinAt
   (x:=0) (s:=Ioi 0)).tendsto.mul_const (d.R (cut f 1) 0))
 obtain ⟨r,hr,A⟩:=(eventually_mem_nhdsWithin.and (L.eventually
   (ge_mem_nhds (by norm_num:(0:O)<1/2)))).exists
 have E:=d.scale (cut f 1) (show 0<r from hr) 0
 have J:(fun x:X N=>cut f 1 (r⁻¹•x))=cut f r:=by
  funext x
  simp only[D.End.chop,D.End.scale (show 0<r from hr),mO,f]
 rw[J,smul_zero]at E
 exact ⟨r,hr,E.le.trans A⟩
lemma peakCost20 {r:O} (hr:0<r):
 ∃M:O,0<M∧∀{f:X N→O} {z:E},d.Row f→d.R f=d.V z→
 (∀x,0≤f x∧f x≤d.V z 0)→d.V z (r•d.e)≤2→d.V z 0≤M:=by
 obtain ⟨s,S,h⟩:=d.smallCost20
 let u:=r•d.e
 have U:‖u‖=r:=by simp[u,nsm,d.he,absP hr]
 let l:=1+r/s
 have L:0<l:=by unfold l;positivity
 let C:=l^((N:O)-d.a)
 have c:0<C:=by unfold C;positivity
 refine ⟨4*C,by positivity,?_⟩
 intro f z I E p v
 let Y:=d.V z 0
 have Z:0≤Y:=(p 0).1.trans (p 0).2
 have B:Y≤Y*d.R (cut (fun _=>1) s) 0+C*d.V z u:=by
  have j:=D.End.Test.row d.toD (D.End.ct s (cct (y:=(1:O)))) 0
  rw[show Y=d.R f 0 from (congrFun E _).symm,←E,R,R,R,←imul,←imul,←iadd (j.const_mul _) ((I u).const_mul C)]
  apply iMA (I 0) ((j.const_mul _).add ((I u).const_mul C))
  let:Nonempty (Fin N):=⟨⟨0,d.hn⟩⟩
  filter_upwards[volume.ae_ne u]with y hy
  simp only[pad,D.End.chop]
  split
  · rw[mO,mC _ (rieszKernel N d.a (0-y))]
    apply le_add_of_le_of_nonneg (mL ((p y).2.trans_eq (congrFun E _).symm) (rkn d.ha d.small _))
    exact mN c.le (mN (rkn d.ha d.small _) (p y).1)
  rename_i H
  rw[mZ,mZ,zero_add,←mA]
  apply mR _ (p y).1
  have Q:s≤‖y‖:=lngt H
  have T:0<‖u-y‖:=npi.mpr (sNe.mpr (Ne.symm hy))
  rw[rKe d.small]
  dsimp
  rw[zero_sub,norm_neg,mLC]
  apply mL _ (rCp d.ha d.small).le
  have P:0<‖y‖:=S.trans_le Q
  have W:‖u-y‖≤l*‖y‖:=by
   refine (nsl _ _).trans ?_
   rw[U,show l=1+r/s from rfl,am,om]
   linarith[(mL Q (show 0≤r/s by positivity)),dm r S.ne']
  have H':=rleN T W (snp d.small.le)
  rw[rMu L.le P.le]at H'
  unfold C
  rw[←neg_sub d.a (N:O),rNeg L.le,←div_eq_inv_mul,ld (by positivity),mC]
  exact H'
 change d.V z u≤2 at v
 change d.V z 0≤4*C
 unfold Y at*
 linarith only[B,mL h Z,mL v c.le]
lemma floor20 (h:d.Sol t z) (x:X N):
 d.ρ t z x^d.u≤d.V z x∧d.ρ t z x≤d.V z x:=by
 obtain ⟨P,E⟩:=d.elaw h x
 rw[←E,L,m]
 refine ⟨aR (rn P.le _),?_⟩
 rcases le_total (d.ρ t z x) 1 with a|a
 · exact le_add_of_le_of_nonneg ((ro _).symm.le.trans (rGE P a d.u1.le)) (by positivity)
 exact le_add_of_nonneg_of_le (by positivity) ((ro _).symm.le.trans (rLE a (d.n1 t)))
lemma radius20 {δ:O} (p:0<δ) (e:δ≤1):
 ∃r M:O,0<r∧0<M∧∀t z,d.Sol t z→(∀x,r≤‖x‖→d.ρ t z x≤δ)∧∀x,d.V z x≤M:=by
 let c:=rieszConstant N d.a
 have pc:0<c:=rCp d.ha d.small
 let a:=d.a-(N:O)
 let A:=c*2^a*quarter N*δ
 have pa:0<A:=mP (mP (mP pc (by positivity)) (quarter_pos N)) p
 obtain ⟨r,hr,B⟩:=((eventually_gt_atTop 0).and
   (((tendsto_rpow_atTop d.ha).const_mul_atTop pa).eventually (eventually_gt_atTop 2))).exists
 obtain ⟨M,m,H⟩:=d.peakCost20 hr
 refine ⟨r,M,hr,m,?_⟩
 intro t z h
 have small (y:X N) (Y:d.ρ t z y≤δ):d.V z y≤2:=by
  obtain ⟨P,E⟩:=d.elaw h y
  rw[←E,L]
  exact (add_le_add (Real.rpow_le_one P.le (Y.trans e) d.hu.le)
    (Real.rpow_le_one P.le (Y.trans e) (d.npos t).le)).trans (by norm_num)
 have tail (x:X N) (X:r≤‖x‖):d.ρ t z x≤δ:=by
  by_contra! g
  let:Nonempty (Fin N):=⟨⟨0,d.hn⟩⟩
  obtain ⟨w,W⟩:=((d.Vzero z).eventually (ge_mem_nhds p)).exists
  obtain ⟨y,Y⟩:=intermediate_value_univ w x (d.rc t z)
   (show δ∈Icc _ _ from ⟨(d.floor20 h w).2.trans W,g.le⟩)
  have l:r≤‖y‖:=X.trans (lngt fun j=>g.not_ge (Y ▸ (d.anti h y x j).le))
  have u:=hr.trans_le l
  have P (x):=mN (rkn d.ha d.small (y-x)) (d.elaw h x).1.le
  have T:=under20 (d.rr t z y) P y u (c*(2*‖y‖)^a*δ) (by
    intro v V
    have U:0<‖y-v‖:=npi.mpr (sNe.mpr (fun f=>V.ne (congrArg norm f.symm)))
    rw[rKe d.small]
    exact mulLE (mL (rleN U ((nsl _ _).trans (by linarith))
      (snp d.small.le)) pc.le) (Y ▸ (d.anti h v y V).le) p.le
       (mN pc.le (rn (nN _) _)))
  have I:=T.trans ((congrFun h.2.1 y).le.trans (small y Y.le))
  apply B.not_ge
  refine (mL (rle hr.le l d.ha.le) pa.le).trans ?_
  refine ltr (le_of_eq ?_) I
  unfold A a
  rw[rMu (by norm_num) u.le,rS u]
  field_simp
 refine ⟨tail,fun x=>(d.ord20 h x 0 (by simp)).trans ?_⟩
 apply H (d.rr t z) h.2.1 (fun y=>⟨(d.elaw h y).1.le,(d.floor20 h y).2.trans
    (d.ord20 h y 0 (by simp))⟩)
 exact small _ (tail _ (by simp[nsm,d.he,absP hr]))
def pay20 (t:T) (x:O):=x*x^d.u/(d.u+1)+x*x^(d.n t)/(d.n t+1)
lemma vir20 (h:d.Sol t z):
 let f:=d.ρ t z
 let g:=fun x=>d.pay20 t (f x)
 Ig (fun x=>f x*d.V z x)∧Ig g∧
 (∫x,g x)≤Pay.T0 d.toD*(∫x,f x*d.V z x):=by
 intro f g
 have F:=d.ri t z
 have v (x):‖d.V z x‖≤‖z‖:=by simpa using d.Vsmall z x
 have j {k:O} (p:0<k):Ig (fun x=>f x*f x^k):=by
  obtain ⟨C,hC⟩:=d.rbd t z
  exact F.mul_bdd ((d.rc t z).measurable.pow_const _).aestronglyMeasurable
   (c:=C^k) (evf fun x=>by
    rw[nabs]
    exact (Real.abs_rpow_le_abs_rpow _ _).trans (rle (absN _) (hC x) p.le))
 have G:Ig g:=((j d.hu).div_const _).add ((j (d.npos t)).div_const _)
 refine ⟨F.mul_bdd (d.Vc z).aestronglyMeasurable (evf v),G,?_⟩
 obtain ⟨y,_,r,u,_,_,_,p,l,eq,_⟩:=d.curve h
 have K (r:O) (a:0<r):(∫x,f (r⁻¹•x)*d.V z x)=r^d.a*∫x,f x*d.V z (r⁻¹•x):=by
  rw[←h.2.1]
  exact d.stretch F F (d.rc t z).measurable (d.rc t z).measurable (d.rbd t z) (d.rbd t z) a
 suffices H:2*(N:O)*((∫x,g x)-0*(∫x,f x))≤((N:O)+d.a)*(∫x,f x*d.V z x) by
  have:=d.zeroP
  unfold Pay.T0
  rw[dmq,ld (by positivity)]
  linarith only[H]
 refine (Pay.vir (d.Vc z).measurable v p l (tendsto_iff_norm_sub_tendsto_zero.mp u) F G ?_ K).2
 intro i x b w hw
 have E:=d.ord20 h x b (Pay.sh (p i) x)
 have X:=d.elaw h x
 have Y:=d.elaw h b
 have D:d.V z b-d.V z x≤‖y i-z‖:=by
  unfold b
  rw[←eq,show d.V (y i) x-d.V z x=d.V (y i-z) x by simp[V,P,sMul]]
  exact (las _).trans (d.Vsmall _ _)
 have J:w≤d.L t (f x)+‖y i-z‖∧d.L t (f b)-‖y i-z‖≤w:=by
  unfold f
  rw[X.2,Y.2]
  rcases hw with rfl|rfl<;>constructor<;>linarith only[E,D,nN (y i-z)]
 have e:0≤f b-f x:=snn0 (d.Aan t E)
 have A:=mL J.1 e
 have B:=mL J.2 e
 unfold g pay20
 unfold L f m at A B
 unfold f
 constructor<;>linarith only[A,B,Pay.power X.1.le Y.1.le d.hu,Pay.power X.1.le Y.1.le (d.npos t),
  Pay.power Y.1.le X.1.le d.hu,Pay.power Y.1.le X.1.le (d.npos t)]
lemma local20 (t:T) {b δ x:O} (Z:0<b) (l:δ≤1) (H:b*(1+δ^(1-d.u))≤1/(d.u+1))
 (w:0<x) (F:x≤δ):b*(x*d.L t x)≤d.pay20 t x:=by
 have v:=d.npos t
 have q:x^(d.n t)≤x^d.u*δ^(1-d.u):=by
  rw[show x^d.n t=x^d.u*x^(d.n t-d.u) by rw[←rA w];congr 1;ring]
  exact mL ((rGE w (F.trans l) (show 1-d.u≤d.n t-d.u by linarith[d.n1 t])).trans
   (rle w.le F (sp d.u1).le)) (by positivity)
 unfold pay20 L m
 apply le_add_of_le_of_nonneg _ (by positivity)
 have W:=mR H (show 0≤x*x^d.u by positivity)
 have Z':=mL q (mP Z w).le
 rw[div_mul_eq_mul_div,om]at W
 linarith only[W,Z']
lemma energy20:∃M:O,0<M∧∀t z,d.Sol t z→
 (∀x,d.V z x≤M)∧(∫x,d.ρ t z x*d.V z x)≤M:=by
 let Y:=Pay.T0 d.toD
 have n:=d.zeroP
 have u:=d.hu
 have i:=d.ha
 have p:0<Y:=by unfold Y Pay.T0;positivity
 obtain ⟨b,B,E⟩:=exists_between (show Y<1/(d.u+1) from
   (div_lt_div_iff₀ (by positivity:0<2*(N:O)) (by positivity)).mpr (by linarith[d.h1]))
 have Z:=p.trans B
 have L:Td (fun x:O=>b*(1+x^(1-d.u))) (𝓝[>] 0) (𝓝 b):=by
  simpa[rZ (sp d.u1).ne']using (((rcp (sp d.u1).le).continuousWithinAt
   (x:=0) (s:=Ioi 0)).tendsto.const_add 1).const_mul b
 obtain ⟨δ,P,l,H⟩:=(eventually_mem_nhdsWithin.and
  (((eventually_le_nhds zt).filter_mono nhdsWithin_le_nhds).and
   (L.eventually (ge_mem_nhds E)))).exists
 obtain ⟨r,M,hr,m,h⟩:=d.radius20 P l
 let S:=ball (0:X N) r
 let C:=∫_x in S,M*M
 refine ⟨max M (b*C/(b-Y)),m.trans_le (maxL ..),?_⟩
 intro t z h0
 obtain ⟨a,j⟩:=h t z h0
 refine ⟨fun x=>(j x).trans (maxL ..),le_max_of_le_right ?_⟩
 let f:=d.ρ t z
 let D:=fun x=>f x*d.V z x
 let g:=fun x=>d.pay20 t (f x)
 obtain ⟨I,J,A⟩:=d.vir20 h0
 have U (x):0<f x:=(d.elaw h0 x).1
 have R:(∫x in S,D x)≤C:=by
  exact setIntegral_mono_on I.integrableOn (integrableOn_const measure_ball_lt_top.ne) mbll
    fun x _=> mulLE ((d.floor20 h0 x).2.trans (j x)) (j x) (h0.2.2.2 x).le m.le
 have Q:(∫x in Sᶜ,b*D x)≤∫x,g x:=by
  refine ltr ?_ (sli (s:=Sᶜ) J (evf fun x=>by
   have:=U x;have:=d.npos t;change 0≤d.pay20 t (f x);unfold pay20;positivity))
  apply setIntegral_mono_on (I.const_mul b).integrableOn J.integrableOn mbll.compl
  intro x hx
  change b*(f x*d.V z x)≤d.pay20 t (f x)
  rw[←(d.elaw h0 x).2]
  exact d.local20 t Z l H (U x) (a x (by simpa[S]using hx))
 rw[imul]at Q
 rw[ld (sp B)]
 change (∫x,D x)*(b-Y)≤b*C
 have eq:(∫x in S,D x)+(∫x in Sᶜ,D x)=∫x,D x:=integral_add_compl mbll I
 change (∫x,g x)≤Y*(∫x,D x) at A
 linarith only[A,Q,mL R Z.le,congrArg (b*·) eq]
lemma mass20 (h:d.Sol t z) (x:X N) (X:0<‖x‖):
 ‖x‖^(N:O)*quarter N*d.ρ t z x^(d.u+1)≤∫y,d.ρ t z y*d.V z y:=by
 have U:=d.hu
 have i:=(d.vir20 h).1
 have P y:=mN (d.elaw h y).1.le (h.2.2.2 y).le
 refine under20 i P x X _ fun y l=>?_
 refine (rle (d.elaw h x).1.le (d.anti h y x l).le (by positivity:0≤d.u+1)).trans ?_
 rw[Real.rpow_add_one (d.elaw h y).1.ne',mC]
 exact mL (d.floor20 h y).1 (d.elaw h y).1.le
open N17 (theta beta thetaPos betaBig)
lemma weak20 (h:d.Sol t z) {M:O} (m:0<M)
 (H:(∫x,d.ρ t z x*d.V z x)≤M):
 Dom (beta d.toD) (max (2^beta d.toD) ((2^(N:O)*(M/quarter N))^theta d.toD)*‖z‖)
  (d.ρ t z):=by
 let e:=theta d.toD
 let b:=beta d.toD
 let F:=2^(N:O)*(M/quarter N)
 have o:=d.zeroP
 have v:0<b:=o.trans (betaBig _)
 have p:=quarter_pos N
 have j:0<e:=thetaPos _
 refine ⟨(d.rc t z).aestronglyMeasurable,fun x=>?_⟩
 let y:=1+‖x‖
 have Y:0<y:=by unfold y;positivity
 let X:=d.ρ t z x
 have R:0<X:=(d.elaw h x).1
 rw[absP R,coat,rNeg Y.le,←dmi,ld (by positivity:0<y^b)]
 rcases le_total y 2 with l|l
 · rw[mC]
   have O:X≤‖z‖:=(d.floor20 h x).2.trans ((las _).trans (d.Vsmall _ _))
   exact mulLE ((rle Y.le l v.le).trans (maxL ..)) O R.le (by positivity)
 have hx:0<‖x‖:=by unfold y at l;linarith
 have E:y^(N:O)*X^(d.u+1)≤F:=by
   have h2:y≤2*‖x‖:=by unfold y at*;linarith
   apply (mR (rle Y.le h2 o.le) (rn R.le (d.u+1))).trans
   rw[rMu (by norm_num) hx.le,mA]
   apply mL _ (by positivity)
   rw[ld p,mul_right_comm]
   exact (d.mass20 h x hx).trans H
 have L:X^d.u≤‖z‖*y^(-d.s):=(d.floor20 h x).1.trans ((las _).trans (d.Vbound _ _))
 calc
  _=(y^(N:O)*X^(d.u+1))^e*X^d.u*y^d.s:=by
   rw[rMu (by positivity) (by positivity),←rM Y.le,←rM R.le,mA _ _ (X^d.u),
    ←rA R,show (d.u+1)*e+d.u=1 by unfold e theta;have:=d.hu;field_simp;ring,
    ro,mC _ X,mA,←rA Y]
   rfl
  _≤F^e*(‖z‖*y^(-d.s))*y^d.s:=mR (mulLE (rle (by positivity) E j.le)
    L (by positivity) (by positivity)) (by positivity)
  _=F^e*‖z‖:=by rw[mA,mA,←rA Y,neg_add_cancel,Real.rpow_zero,mO]
  _≤_:=mR (lmr _ _) (nN _)
lemma bound:∃M:O,∀t z,d.Sol t z→‖z‖≤M:=by
 obtain ⟨M,m,U⟩:=d.energy20
 let L:=max (2^beta d.toD) ((2^(N:O)*(M/quarter N))^theta d.toD)
 have P:0<L:=by unfold L;exact lt_of_lt_of_le (by positivity) (maxL _ _)
 have B:=betaBig d.toD
 have T0:Td (fun x=>L*(d.w' x*d.R (coat N (beta d.toD)) x)) (cocompact (X N)) (𝓝 0):=by
  simpa only[mZ]using (show Td _ _ _ from d.coatF B).const_mul L
 obtain ⟨R,hR⟩:=closedBall_compl_subset_of_mem_cocompact
  (T0.eventually (ge_mem_nhds (show (0:O)<1/2 by norm_num))) (0:X N)
 let C:=(1+|R|)^d.s*M
 have c:0<C:=by unfold C;positivity
 refine ⟨C,?_⟩
 intro t z h
 obtain ⟨A,E⟩:=U t z h
 suffices ‖z‖≤ max C (‖z‖/2) by
  exact (le_max_iff.mp this).resolve_right
   (show ¬‖z‖≤‖z‖/2 from by linarith[(h.2.2.2 0).trans_le ((las _).trans (d.Vsmall z 0))])
 apply d.test z h.1 (c.le.trans (maxL _ _))
 intro x
 by_cases w:x∈closedBall (0:X N) R
 · apply le_max_of_le_left
   rw[absP (h.2.2.2 x)]
   have hr:‖x‖≤R:=by simpa[mcB]using w
   exact mulLE (rle (by positivity) (by linarith[las R]) d.base.2.2.1.le)
    (A x) (h.2.2.2 x).le (by positivity)
 apply le_max_of_le_right
 rw[←h.2.1]
 have D:=d.major B (mN P.le (nN z)) (d.weak20 h m E) x
 refine (mL D (d.wpos x).le).trans ?_
 have W:L*(d.w' x*d.R (coat N (beta d.toD)) x)≤1/2:=hR w
 linarith only[mL W (nN z)]
end Track

theorem bound20 {N:ℕ}:Bound N:=fun d=>d.bound

namespace Track
variable {N:ℕ} (d:Track N)
section
section
open HalfspacePolarization PolarizationOrbit PolarizationAlgebra P2Mass
variable {t:T} {z:E}
lemma sharp12 (he:d.R (d.ρ t z)=d.V z) (M:0<∫y,d.ρ t z y)
 {s:O} (S:0< s) (h:d.order12 z s) (x:X N) (hx:x∈side d.e s):
 d.V z x<d.V z (reflection d.e s x):=by
 rw[←he]
 refine riesz_potential_reflection_strict d.pars12 (d.ri t z) M d.he S hx ?_
   (aa _ fun y Y=>d.Aan t (h y Y)) (d.rr t z x) (d.rr t z _)
 exact aa _ fun y=>by simp[ρ,V,reflection]
lemma Vnn12 (he:d.R (d.ρ t z)=d.V z) (x:X N):0≤d.V z x:=by
 rw[←he]
 exact iN fun y=> mN (rkn d.ha d.small _) (d.An _ _)
lemma slope12 (he:d.R (d.ρ t z)=d.V z):
 ∃C:O,0<C∧∀x y,d.V z y<d.V z x→
 d.ρ t z x-d.ρ t z y≤C*d.dec x*(d.w' x*(d.V z x-d.V z y)):=by
 obtain ⟨C,hC,g⟩:=d.grad12 ‖z‖
 refine ⟨C,hC,fun x y hxy=>?_⟩
 obtain ⟨c,hc,e⟩:=d.bridge t (d.V z x) (d.V z y)
 rw[uIcc_of_le hxy.le]at hc
 have h1:=d.Vnn12 he y
 have h2:=g t z le_rfl x c (by
   rw[abs0 (h1.trans hc.1)];exact hc.2.trans (las _))
 unfold ρ
 rw[e,←mA]
 apply mR _ (snn0 hxy.le)
 exact ((las _).trans h2).trans_eq (by
   rw[dec,w',mA,←rA (by positivity),show -(d.b-d.s)= -d.b+d.s by ring])
lemma orderOf12 {s C c:O} (he:d.R (d.ρ t z)=d.V z) (hC:0<C)
 (h:∀x y,d.V z y<d.V z x→d.ρ t z x-d.ρ t z y≤C*d.dec x*(d.w' x*(d.V z x-d.V z y)))
 (hc:C*c<1) (hR:∀x:X N,
  Ig (fun y=>rK N d.a (x-y)*d.mask12 z s y) dv∧
  d.w' x*d.R (d.mask12 z s) x≤c):d.order12 z s:=by
 let r:=reflection d.e s
 let g:=fun y=>d.w' y*(d.V z y-d.V z (r y))
 let S:=g '' side d.e s
 let M:=sSup S
 have hB:BddAbove S:=by
   refine ⟨‖z‖,?_⟩
   rintro _ ⟨y,_,rfl⟩
   exact (mL (sub_le_self (d.V z y) (d.Vnn12 he (r y))) (d.wpos y).le).trans
     ((d.mulV z y).trans_le ((las _).trans (z.norm_coe_le_norm _)))
 have hm (y) (Y:y∈side d.e s):g y≤M:=le_csSup hB ⟨y,Y,rfl⟩
 intro a A
 by_contra! he'
 have hp:0<M:=(mP (d.wpos a) (sp he')).trans_le (hm a A)
 apply (mul_lt_of_lt_one_right hp hc).not_ge
 apply csSup_le (show S.Nonempty from ⟨g a,⟨a,A,rfl⟩⟩)
 rintro _ ⟨x,hx,rfl⟩
 let K:=fun y:X N=>rK N d.a (x-y)
 have hk (y):0≤K y:=rkn d.ha d.small _
 let F:=fun y=>M*C*(K y*d.mask12 z s y)
 have I:Ig F dv:=(hR x).1.const_mul _
 have h0 (y):0≤F y:=mN (mP hp hC).le
   (mN (hk y) (indicator_nonneg (s:=d.bad12 z s)
     (fun y _=> show 0≤d.dec y by unfold dec;positivity) y))
 change d.w' x*(d.V z x-d.V z (r x))≤_
 rw[←he]
 refine (mL (d.gain12 hx (d.rr t z) I h0 ?_) (d.wpos x).le).trans ?_
 swap
 · unfold F K
   rw[imul,mLC (d.w' x),mA]
   exact mL (mL (hR x).2 hC.le) hp.le
 intro y Y hne
 have hc':=riesz_cross_lt_same d.pars12 d.he hx Y hne.symm
 rw[kernel_reflection_left]
 rcases le_or_gt (d.V z y) (d.V z (r y)) with L|L
 · exact (mD (snn0 hc'.le)
     (snp (d.Aan t L))).trans (h0 y)
 have hm':d.ρ t z y-d.ρ t z (r y)≤C*d.dec y*M:=(h y (r y) L).trans
    (mL (hm y Y) (show 0≤C*d.dec y by unfold dec;positivity))
 apply (mulLE (sub_le_self _ (hk (r y))) hm' (snn0 (d.Aan t L.le)) (hk y)).trans_eq
 unfold F mask12
 rw[imem (show y∈d.bad12 z s from ⟨Y,L⟩)]
 ring
lemma eventual12 (he:d.R (d.ρ t z)=d.V z)
 {l:Filter O} [l.IsCountablyGenerated]
 (h:∀ᵐ x∂dv,∀ᶠ s in l,x∉d.bad12 z s):∀ᶠ s in l,d.order12 z s:=by
 have F (s):Dom d.b 1 (d.mask12 z s):=by
   have M:Measurable d.dec:=by unfold dec;fun_prop
   refine ⟨(M.indicator ((side_measurable _ _).inter
      (isOpen_lt ((d.Vc z).comp (reflection_continuous d.e s)) (d.Vc z)).measurableSet)).aestronglyMeasurable,?_⟩
   intro x
   have hp:0≤d.dec x:=by unfold dec;positivity
   by_cases hx:x∈d.bad12 z s
   · rw[mask12,imem hx,abs0 hp,om];exact le_rfl
   rw[mask12,inot hx,abs_zero,om];exact hp
 obtain ⟨C,hC,J⟩:=d.slope12 he
 apply eventually_iff_seq_eventually.mpr
 intro a A
 have L:∀ᵐ x∂dv,Td (fun i=>d.mask12 z (a i) x) atTop (𝓝 0):=by
   filter_upwards[h]with x hx
   exact tc.congr' ((A.eventually hx).mono fun i I=>(inot I d.dec).symm)
 have G:Dom d.b 1 (fun _:X N=>0):=by
   refine ⟨aestronglyMeasurable_const,fun x=>?_⟩
   rw[abs_zero,om];unfold coat;positivity
 have HC:=d.Fcv zl (fun i=>F (a i)) G L
 filter_upwards[HC.eventually (mnh _ (show 0<(1/2)/C by positivity))]with i I
 apply d.orderOf12 (c:=(1/2)/C) he hC J (by rw[md _ hC.ne'];norm_num)
 intro x
 refine ⟨TfcTf023.integrable_riesz_mul_signed d.hn d.ha d.small d.base.2.2.2 zl _
      (F (a i)).1 (F (a i)).2 x,?_⟩
 have D:=(BoundedContinuousFunction.dist_coe_le_dist (↑x:OnePoint (X N))).trans_lt
   (mmB.mp I)
 rw[d.Fpoint zl (F (a i)),d.Fpoint zl G,
   show d.R (fun _=>0) x=0 by simp[R],mZ,rde,sZ]at D
 exact (las _).trans D.le
lemma all12 (he:d.R (d.ρ t z)=d.V z) (M:0<∫x,d.ρ t z x)
 (r:O) (hr:0<r):d.order12 z r:=by
 have start:∀ᶠ s in atTop,d.order12 z s:=by
   apply d.eventual12 he
   exact aa _ fun x=>(eventually_ge_atTop ⟪d.e,x⟫).mono fun s S h=>S.not_gt h.1
 obtain ⟨a,A,ga⟩:=((eventually_gt_atTop 0).and start).exists
 have H (x:X N):Continuous fun s=>d.V z (reflection d.e s x):=by
   apply (d.Vc z).comp
   unfold reflection;fun_prop
 have ho (s:O) (S:0< s):∀ᶠ u in 𝓝 s,d.order12 z s↔d.order12 z u:=by
   by_cases h:d.order12 z s
   · have h':∀ᶠ u in 𝓝 s,d.order12 z u:=by
       apply d.eventual12 he
       filter_upwards[ReflectionMass.ae_height_ne d.he s]with x hx
       rcases lt_or_gt_of_ne hx with k|k
       · filter_upwards[lnh k]with u U using fun h0=>(le_of_lt U).not_gt h0.1
       have K:=d.sharp12 he M S h x k
       filter_upwards[(H x).continuousAt.preimage_mem_nhds (lnh K)]
          with u U using fun h0=>(show d.V z x<d.V z (reflection d.e u x) from U).not_gt h0.2
     exact h'.mono fun u U=> iff_of_true h U
   apply Eventually.mono _ fun u U=> iff_of_false h U
   unfold order12 at h
   push Not at h
   obtain ⟨x,hx,K⟩:=h
   filter_upwards[gnh (show s<⟪d.e,x⟫ from hx),
      (H x).continuousAt.preimage_mem_nhds (gnh K)]
      with u U hv using fun h0=>(h0 x U).not_gt hv
 exact ((isPreconnected_Ioi (a:=(0:O))).induction₂' (fun x y=>d.order12 z x↔d.order12 z y)
   (fun s S=>((ho s S).mono fun _ h=>⟨h,h.symm⟩).filter_mono nhdsWithin_le_nhds)
   (fun _ _ _ _ _ _ h k=>h.trans k) A hr).mp ga
lemma slide {t:T} {z:E} (he:d.R (d.ρ t z)=d.V z) (Z:∃x,0<d.V z x):
 down (d.V z)∧∀x,0<d.V z x:=by
 have M:0<∫y,d.ρ t z y:=by
   have hp:∀y,0≤d.ρ t z y:=fun _=>d.An t _
   apply (iN hp).lt_of_ne'
   intro h
   have A:=(integral_eq_zero_iff_of_nonneg hp (d.ri t z)).mp h
   obtain ⟨x,hx⟩:=Z
   apply hx.ne'
   rw[←he,R]
   apply integral_eq_zero_of_ae
   filter_upwards[A]with y Y
   rw[show d.ρ t z y=0 from Y,mZ];rfl
 have D:down (d.V z):=by
   intro x y h
   let s:=(‖x‖+‖y‖)/2
   have S:0< s:=by unfold s;linarith[nN x]
   have Y:‖y‖•d.e∈side d.e s:=by
     change s<⟪d.e,‖y‖•d.e⟫
     rw[imr,risq,d.he]
     unfold s;linarith
   have v:d.order12 z s:=by
     exact d.all12 he M s S
   have g:=d.sharp12 he M S v _ Y
   have hxy:reflection d.e s (‖y‖•d.e)=‖x‖•d.e:=by
     rw[reflection_apply d.he,imr,risq,d.he]
     unfold s;module
   rw[hxy]at g
   simpa[V,nsm,d.he]using g
 refine ⟨D,fun x=>(d.Vnn12 he ((‖x‖+1)•d.e)).trans_lt (D _ _ ?_)⟩
 simp[nsm,d.he,absP (show 0<‖x‖+1 by positivity)]
end
end
section
def rem (t:T) (z:E) (s:T) (u v:E) (x:X N):=(d.ρ s u x-d.ρ s v x-d.W t z x*d.V (u-v) x)/‖u-v‖
lemma sec {t:T} {z:E} (_h:d.Sol t z) {s:ℕ→T} {u v:ℕ→E}
 (S:Td s atTop (𝓝 t)) (U:Td u atTop (𝓝 z)) (hv:Td v atTop (𝓝 z)):
 ∃C:O,0≤C∧(∀i,Dom d.b C (d.rem t z (s i) (u i) (v i)))∧
 ∀ᵐ x∂dv,Td (fun i=>d.rem t z (s i) (u i) (v i) x) atTop (𝓝 0):=by
 choose c hc e using fun i x=>d.bridge (s i) (d.V (u i) x) (d.V (v i) x)
 have H (i x):|d.rem t z (s i) (u i) (v i) x|≤|d.B (s i) (c i x)-d.W t z x| *d.w x:=by
   rw[rem,ρ,ρ,e,show d.V (u i) x-d.V (v i) x=d.V (u i-v i) x by simp[V,P,sMul],
     ←sMul,abs_div,abm,abs0 (nN _)]
   rcases (nN (u i-v i)).eq_or_lt with h0|h0
   · rw[←h0,div_zero];unfold w;positivity
   apply (divLE h0).mpr
   rw[mA,mC (d.w x)]
   exact mL (d.Vbound _ _) (absN _)
 obtain ⟨M,hM⟩:=(U.norm.max hv.norm).bddAbove_range
 obtain ⟨C,hC,B⟩:=d.grad12 (max M ‖z‖)
 refine ⟨C+C,add_nonneg hC.le hC.le,fun i=>⟨?_,?_⟩,?_⟩
 · exact ((((d.rc (s i) (u i)).measurable.sub (d.rc _ (v i)).measurable).sub
     ((d.Wm t z).mul (d.Vc (u i-v i)).measurable)).div_const _).aestronglyMeasurable
 · intro x
   have hm:max ‖u i‖ ‖v i‖≤ max M ‖z‖:=(hM ⟨i,rfl⟩).trans (maxL _ _)
   have I: |d.B (s i) (c i x)|≤C*(1+‖x‖)^(-(d.b-d.s)):=by
     have H': |c i x|≤ max |d.V (u i) x| |d.V (v i) x|:=by
       rcases mem_uIcc.mp (hc i x) with h'|h'
       · rw[max_comm];exact abs_le_max_abs_abs h'.1 h'.2
       exact abs_le_max_abs_abs h'.1 h'.2
     exact (le_max_iff.mp H').elim (B _ _ (max_le_iff.mp hm).1 x _) (B _ _ (max_le_iff.mp hm).2 x _)
   have h1:=(abs_sub _ _).trans (add_le_add I (B t z (lmr _ _) x _ le_rfl))
   rw[←am]at h1
   exact ((H i x).trans (mR h1 (show 0≤d.w x by unfold w;positivity))).trans_eq
     (by rw[w,coat,mA,←rA (by positivity),show -(d.b-d.s)+ -d.s= -d.b by ring])
 filter_upwards with x
 have L:Td (fun i=>c i x) atTop (𝓝 (d.V z x)):=
   ((d.Vlim hv x).uIcc (d.Vlim U x)).of_smallSets (evf fun i=>hc i x)
 have ht:=(d.Bc.tendsto (t,d.V z x)).comp (S.prodMk_nhds L)
 have hm:=(ht.sub_const (d.W t z x)).abs.mul_const (d.w x)
 change Td _ _ (𝓝 (|d.W t z x-d.W t z x| *d.w x)) at hm
 rw[sub_self,abs_zero,zm]at hm
 exact squeeze_zero_norm (fun i=>by rw[nabs];exact H i x) hm
-- Uniform secant control also gives local injectivity at the endpoint.
lemma tang {t:T} {z:E} (h:d.Sol t z):
 ∃L:E→L[O] E,IsCompactOperator L∧
 (∀g,ev (L g)∧d.V (L g)=d.R (fun x=>d.W t z x*d.V g x))∧
 ∀ε:O,0<ε→∃δ:O,0<δ∧∀ᶠ s in 𝓝 t,
   ∀x∈Metric.ball z δ,∀y∈Metric.ball z δ,‖d.K s x-d.K s y-L (x-y)‖≤ε*‖x-y‖:=by
 let P:=fun g:E=>fun x=>d.W t z x*d.V g x
 obtain ⟨C,c,s⟩:=d.Wbound ‖z‖
 have b (g:E):Dom d.b (C*‖g‖) (P g):=⟨((d.Wm t z).mul (d.Vc g).measurable).aestronglyMeasurable,
   fun x=>d.prod g x (s t z le_rfl x)⟩
 have j (g:E):d.Row (P g):=d.row d.base.2.2.2 (by positivity) (b g)
 let J:=fun g:E=>d.box (d.R (P g))
 have a (g:E):d.V (J g)=d.R (P g):=d.boxR (by positivity) (b g)
   fun x y e=>by simp only[P,W,V,e]
 let L:E→ₗ[O] E:={
  toFun:=J
  map_add':=by
   intro u v
   refine d.det (d.evb _) (fun r=>by simp only[add_apply,
     show J u |r|=J u r from d.evb _ r,show J v |r|=J v r from d.evb _ r]) ?_
   funext x
   rw[a,show d.V (J u+J v) x=d.V (J u) x+d.V (J v) x by simp[V,D.P,am],a,a,R,R,R,
     ←iadd (j u x) (j v x)]
   simp[P,V,D.P,am,mul_add]
  map_smul':=by
   intro k u
   refine d.det (d.evb _) (fun r=>by simp only[smul_apply,
     show J u |r|=J u r from d.evb _ r]) ?_
   funext x
   rw[a,show d.V ((RingHom.id O) k•J u) x=k*d.V (J u) x by simp[V,D.P,mA],a,R,R,
     ←imul]
   simp[P,V,D.P,mA,mLC,mC]}
 have lc:IsCompactOperator L:=by
  obtain ⟨S,k,m⟩:=d.compBox c.le
  refine (isCompactOperator_iff_image_closedBall_subset_compact L one_pos).2 ⟨S,k,?_⟩
  rintro _ ⟨g,G,rfl⟩
  rw[mcB,dZ]at G
  exact m _ ⟨(b g).1,fun x=>((b g).2 x).trans (mR
   (mLR c.le G) (by unfold coat;positivity))⟩
 refine ⟨⟨L,lc.continuous⟩,lc,fun g=>⟨d.evb _,a g⟩,?_⟩
 intro ε e
 have H:∀ᶠ p:T×E×E in 𝓝 (t,z,z),
   ‖d.K p.1 p.2.1-d.K p.1 p.2.2-J (p.2.1-p.2.2)‖≤ε*‖p.2.1-p.2.2‖:=by
  by_contra k
  obtain ⟨p,hp,m⟩:=exists_seq_forall_of_frequently (not_eventually.mp k)
  push Not at m
  rw[nhds_prod_eq,nhds_prod_eq]at hp
  obtain ⟨M,n,u,w⟩:=d.sec h hp.fst hp.snd.fst hp.snd.snd
  have r:Dom d.b M (fun _:X N=>0):=⟨aestronglyMeasurable_const,fun x=>by rw[abs_zero];unfold coat;positivity⟩
  obtain ⟨i,I⟩:=((d.Fcv n u r w).eventually (mnh _ e)).exists
  let s:=(p i).1
  let x:=(p i).2.1
  let y:=(p i).2.2
  apply (m i).not_ge
  change ‖d.K s x-d.K s y-J (x-y)‖≤ε*‖x-y‖
  by_cases xy:x=y
  · rw[xy,sub_self,sub_self,show J 0=0 from map_zero L];simp
  refine d.test _ (fun r=>by simp only[sub_apply,show d.K s x |r|=d.K s x r from d.evb _ r,
    show d.K s y |r|=d.K s y r from d.evb _ r,show J (x-y) |r|=J (x-y) r from d.evb _ r]) (by positivity) ?_
  intro v
  let f:=d.F (d.R (d.rem t z s x y))-d.F (d.R (fun _=>0))
  have o:‖f‖<ε:=by rw[←den];exact I
  have q:=(f.norm_coe_le_norm ↑v).trans o.le
  unfold f at q
  rw[sub_apply,d.Fpoint n (u i),d.Fpoint n r,show d.R (fun _=>0) v=0 by simp[R],mZ,
    sZ,nabs,abm,absP (d.wpos _)]at q
  have g:d.R (d.rem t z s x y) v=(d.R (d.ρ s x) v-d.R (d.ρ s y) v-d.R (P (x-y)) v)/‖x-y‖:=by
   unfold R
   rw[←isub (d.rr s x v) (d.rr s y v),←isub ((d.rr s x v).sub' (d.rr s y v)) (j _ v),←integral_div]
   simp only[rem,P,←mdA,mul_sub]
  change d.w' v* |d.R (d.rem t z s x y) v| ≤ε at q
  rw[g,abs_div,absP (norm_sub_pos_iff.mpr xy),←mdA,divLE (norm_sub_pos_iff.mpr xy)]at q
  rw[show d.V (d.K s x-d.K s y-J (x-y)) v=d.V (d.K s x) v-d.V (d.K s y) v-d.V (J (x-y)) v
    by simp[V,D.P,sMul],d.VK,d.VK,a]
  exact q
 obtain ⟨r,p,o⟩:=Metric.eventually_nhds_iff.mp H
 refine ⟨r,p,?_⟩
 filter_upwards[mnh t p]with s hs x hx y Y
 exact o (y:=(s,x,y)) (by rw[Prod.dist_eq,Prod.dist_eq];exact max_lt hs (max_lt hx Y))
end
section
open BoundedContinuousFunction in
lemma dil {t:T} {z:E} (h:d.Sol t z):
 ∃ (g:E) (k:O),(∀r:O,g |r|=g r)∧(∀x,0≤d.V g x)∧d.V g 0=0∧0≤k∧0<k+‖g‖∧
  ∀x,d.R (fun y=>d.W t z y*d.V g y) x=d.V g x+k*d.V z x:=by
 obtain ⟨L,c,Q,a⟩:=d.tang h
 obtain ⟨y,u,_,b,p,e,l,_,_,_,l0⟩:=d.curve h
 let r:=fun n=>u n+‖y n-z‖
 let j:=fun n=>(r n)⁻¹*u n
 let w:=fun n=>(r n)⁻¹•(y n-z)
 have R n:0<r n:=aPN (p n) (nN _)
 have J n:0≤j n:=mN (ip (R n)).le (p n).le
 have H n:j n+‖w n‖=1:=by
   unfold j w
   rw[nsm,n0 (ip (R n)).le,←mul_add]
   exact im (R n).ne'
 have Z:Td (fun n=>w n+j n•y n-L (w n)) atTop (𝓝 0):=by
   apply Metric.tendsto_nhds.2
   intro ε hε
   obtain ⟨δ,hδ,A⟩:=a (ε/2) (by positivity)
   filter_upwards[b.eventually (mnh _ hδ)]with n hn
   have f:=A.self_of_nhds (y n) hn z (Metric.mem_ball_self hδ)
   have g:=mL f (ip (R n)).le
   rw[dZ]
   have id:w n+j n•y n-L (w n)=(r n)⁻¹•(d.K t (y n)-d.K t z-L (y n-z)):=by
     rw[e,d.fixed h,add_smul,one_smul]
     unfold w j
     rw[ms,mul_smul,←smul_add,←smul_sub]
     congr 1
     abel
   rw[id,nsm,n0 (ip (R n)).le]
   apply lelt g
   rw[mLC]
   have T:(r n)⁻¹*‖y n-z‖≤1:=by
     rw[inv_mul_eq_div,divLE (R n),om]
     exact aL (p n).le
   nlinarith
 obtain ⟨s,cs,q⟩:=c.image_closedBall_subset_compact 1
 obtain ⟨⟨k,v⟩,m,φ,hφ,hv⟩:=
   ((isCompact_Icc (a:=(0:O)) (b:=1)).prod cs).tendsto_subseq
    (x:=fun n=>(j n,L (w n))) (fun n=>
     ⟨⟨J n,by change j n≤1;linarith[H n,nN (w n)]⟩,
      q ⟨w n,by rw[mcB,dZ];linarith[H n,J n],rfl⟩⟩)
 rw[nhds_prod_eq]at hv
 have tφ:=hφ.tendsto_atTop
 have K:Td (j∘φ) atTop (𝓝 k):=hv.fst
 let g:=v-k•z
 have T:Td (w∘φ) atTop (𝓝 g):=by
   have A:=(Z.comp tφ).add hv.snd
   have B:=A.sub (K.smul (b.comp tφ))
   simpa only[fcd,zero_add,sac,add_sub_cancel_right]using B
 have Et:L g=v:=tU (L.continuous.continuousAt.tendsto.comp T) hv.snd
 have U:k+‖g‖=1:=tU (K.add T.norm)
    (tendsto_nhds_of_eventually_eq (evf fun n=>H _))
 refine ⟨g,k,?_,?_,?_,m.1.1,by linarith,?_⟩
 · intro r
   have a:ev v:=Et ▸ (Q g).1
   simp[g,a r,h.1 r]
 · intro x
   exact ge_of_tendsto (d.Vlim T x) (evf fun n=>by
     change 0≤d.V (w (φ n)) x
     rw[show d.V (w (φ n)) x=(r (φ n))⁻¹*(d.V (y (φ n)) x-d.V z x) by
       simp[V,P,w,mA,sMul]]
     exact mN (ip (R _)).le (snn0 (l _ _)))
 · apply tU (d.Vlim T 0)
   refine tendsto_nhds_of_eventually_eq (evf fun i=>?_ )
   change d.V (w (φ i)) 0=0
   rw[show d.V (w (φ i)) 0=(r (φ i))⁻¹*(d.V (y (φ i)) 0-d.V z 0) by simp[V,P,w],l0,sub_self,mZ]
 · intro x
   rw[←(Q g).2,Et]
   simp[V,P,g,sMul,mA]
end
section
lemma weight {t:T} {z:E} (h:d.Sol t z):Cover (N:=N) d.a (d.wr t z):=by
 have m:0<d.m t:=d.hu
 have n:=d.npos t
 have E (r:O) (hr:0≤r):‖r•d.e‖=r:=by simp[nsm,d.he,abs0 hr]
 have er (r:O) (hr:r∈Ici (0:O)):d.wr t z r=d.W t z (r•d.e):=by
  simp only[wr,W,V,E r hr]
 have p (x):0<d.W t z x:=by
  change 0<d.ρ t z x/(d.m t*d.ρ t z x^d.m t+d.n t*d.ρ t z x^d.n t)
  have:=(d.elaw h x).1
  positivity
 have c:=d.Wc t z
 refine ⟨fun r hr=>er r hr ▸ p _,?_,?_⟩
 · exact (c.comp (continuous_id.smul cct)).continuousOn.congr er
 obtain ⟨C,hC,L⟩:=d.Wbound ‖z‖
 exact ⟨_,C,d.envelope,hC,fun x=>(las _).trans (L _ z le_rfl x)⟩

namespace E20
variable {d} {t:T} {z:E}
lemma ratio {m n x:O} (M:0< m) (mn:m<n) (hx:0<x):
 let q:=(m+n*x^(n-m))/(1+x^(n-m))
 0<q∧q<n∧x/(m*x^m+n*x^n)*(q*(x^m+x^n))=x:=by
 have b:=M.trans mn
 have p:=rP hx (n-m)
 dsimp
 refine ⟨by positivity,(divLT (by positivity)).mpr ?_,?_⟩
 · nlinarith only[mn]
 · have e:x^n=x^m*x^(n-m):=by rw[←rA hx];congr 1;ring
   rw[e]
   field_simp
variable {U:Op N}
lemma act (a:Acts d.a (d.wr t z) U) {f:HH N} {b:X N→O}
 (h:∀ᵐ x∂dv, √(d.W t z x)*f.val x=b x):
 ∀ᵐ x∂dv,(U f).val x=√(d.W t z x)*d.R b x:=by
 filter_upwards[a.act f]with x hx
 rw[hx]
 refine congrArg (√(d.W t z x)*·) (ic ?_)
 filter_upwards[h]with y Y
 rw[mA,←Y]
 rfl
lemma lift (a:Acts d.a (d.wr t z) U) (g:E):
 ∃f:HH N,(∀ᵐ x∂dv,f.val x=√(d.W t z x)*d.V g x)∧
  ∀ᵐ x∂dv,(U f).val x=√(d.W t z x)*d.R (fun y=>d.W t z y*d.V g y) x:=by
 let F (x):=√(d.W t z x)*d.V g x
 have M:MemLp F 2 dv:=by
  apply (memLp_two_iff_integrable_sq (((d.Wc t z).sqrt.mul (d.Vc g)).aestronglyMeasurable)).mpr
  refine ((d.Wi t z g).mul_bdd (d.Vc g).aestronglyMeasurable
   (.of_forall fun x=>d.Vsmall g x)).congr (.of_forall fun x=>?_ )
  dsimp only
  rw[Pi.mul_apply,mul_pow,sqt (show 0≤d.W t z x from d.Bnn t _),mA,sq]
 let f:HH N:=⟨M.toLp F,fun r=>√(d.wr t z r)*d.P g r,M.coeFn_toLp⟩
 have h:∀ᵐ x∂dv,f.val x=F x:=M.coeFn_toLp
 refine ⟨f,h,act a ?_⟩
 filter_upwards[h]with x hx
 rw[hx]
 exact (show √(d.W t z x)*(√(d.W t z x)*d.V g x)=_ by
  rw[←mA,Real.mul_self_sqrt (show 0≤d.W t z x from d.Bnn t _)])
lemma kill {g:E} {f:HH N} (W:Cover (N:=N) d.a (d.wr t z)) (he:∀r:O,g |r|=g r)
 (h:∀ᵐ x∂dv,f.val x=√(d.W t z x)*d.V g x) (F:f=0):g=0:=by
 subst f
 have Z:d.V g=0:=by
  rw[←(d.Vc g).ae_eq_iff_eq dv continuous_zero]
  filter_upwards[h,Lp.coeFn_zero O 2 (dv:Measure (X N))]with x hx E
  exact (mEq.mp (hx.symm.trans E)).resolve_left (Real.sqrt_pos.mpr (W.pos _ (nN _))).ne'
 exact d.det he (fun _=>rfl) (by rw[Z];ext x;simp[V,P])
lemma test (h:d.Sol t z) (a:Acts d.a (d.wr t z) U) {j:HH N}
 (J:∀ᵐ x∂dv,j.val x=√(d.W t z x)*d.V z x):
 ∃Q:X N→O,down Q∧rad Q∧(∀x,0<Q x∧Q x<d.n t)∧
  ∃r:HH N,U r=j∧(∀ᵐ x∂dv,r.val x=Q x*j.val x)∧∀ᵐ x∂dv,√(d.W t z x)*r.val x=d.ρ t z x:=by
 let b (x):=(d.A t (d.P z x))^(d.n t-d.m t)
 let Q (x):=(d.m t+d.n t*b x)/(1+b x)
 have R (x):=ratio d.hu (d.mn t) (d.elaw h x).1
 have p (x:X N):0<b ‖x‖:=rP (d.elaw h x).1 _
 refine ⟨fun x=>Q ‖x‖,?_,fun x y e=>congrArg Q e,fun x=>⟨(R x).1,(R x).2.1⟩,?_⟩
 · intro x y l
   have B:b ‖y‖<b ‖x‖:=Real.rpow_lt_rpow (d.elaw h y).1.le
    (d.anti h x y l) (sp (d.mn t))
   apply (div_lt_div_iff₀ (aP one_pos (p y)) (aP one_pos (p x))).mpr
   nlinarith only[mP (sp (d.mn t)) (sp B)]
 have m:Measurable (fun x:X N=>Q ‖x‖):=by
  have H:Measurable (fun x:X N=>b ‖x‖):=(d.rc t z).measurable.pow_const _
  exact (mconst.add (mconst.mul H)).div (mconst.add H)
 obtain ⟨r,er⟩:=Eig.mul (b:=Q) m (C:=d.n t) (fun x=>by rw[absP (show 0<Q ‖x‖ from (R x).1)];exact (R x).2.1.le) j
 have u:∀ᵐ x∂dv,√(d.W t z x)*r.val x=d.ρ t z x:=by
  filter_upwards[er,J]with x e E
  rw[e,E,mLC,←mA (√_),Real.mul_self_sqrt (show 0≤d.W t z x from d.Bnn t _),
   mLC,←(d.elaw h x).2]
  exact (R x).2.2
 refine ⟨r,?_,er,u⟩
 refine Subtype.ext (Lp.ext ?_)
 filter_upwards[act a u,J]with x X Y
 rw[X,Y,h.2.1]
end E20
end
section
variable {t:T} {z:E} {U:Op N}
lemma force (h:d.Sol t z) (a:Acts d.a (d.wr t z) U) {j:HH N}
 (J:∀ᵐ x∂dv,j.val x=√(d.W t z x)*d.V z x):
 (∀ᵐ x∂dv,0<j.val x)∧∃(b:HH N) (k:O),0<k∧0< inner O b j∧U b=b+k•j:=by
 have nz:NeZero N:=⟨Nat.ne_of_gt d.hn⟩
 have W:=d.weight h
 have p (x:X N):0<d.W t z x:=W.pos _ (nN _)
 have pj:∀ᵐ x∂dv,0<j.val x:=by
  filter_upwards[J]with x X
  rw[X]
  exact mP (Real.sqrt_pos.mpr (p x)) (h.2.2.2 x)
 obtain ⟨g,k,E,G,O',kk,K,L⟩:=d.dil h
 obtain ⟨b,H,A⟩:=E20.lift a g
 have ub:U b=b+k•j:=by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards[A,H,J,Lp.coeFn_add b.val (k•j.val),lps k j.val]with x X Y Z M T
  change (U b).val x=(b.val+k•j.val) x
  rw[X,L,M,pad,T,psm,smm,Y,Z]
  ring
 have pk:0<k:=by
  refine kk.lt_of_ne ?_
  rintro rfl
  obtain ⟨C,c,s⟩:=d.Wbound ‖z‖
  have i:=d.row d.base.2.2.2 (by positivity:0≤C*‖g‖)
    (f:=fun x=>d.W t z x*d.V g x)
    ⟨((d.Wm t z).mul (d.Vc g).measurable).aestronglyMeasurable,
     fun x=>d.prod g x (s t z le_rfl x)⟩ 0
  have n:=integral_eq_zero_iff_of_nonneg
   (fun x=> mN (rkn d.ha d.small (0-x)) (mN (p x).le (G x))) i
  have Z:=n.mp (by rw[show (∫x,rK N d.a (0-x)*(d.W t z x*d.V g x))=_ from L 0,O',zm,aZ])
  have y:b=0:=by
   apply Eig.zero
   filter_upwards[Z,H,(dv:Measure (X N)).ae_ne 0]with x hx X hx'
   have P:=rieszKernel_pos_of_ne_zero d.ha d.small (show (0:N12.X N)-x≠0 from sNe.mpr hx'.symm)
   have gg:=(mEq.mp ((mEq.mp hx).resolve_left P.ne')).resolve_left (p x).ne'
   rw[X,gg,mZ]
  simp[E20.kill W E H y]at K
 refine ⟨pj,b,k,pk,?_,ub⟩
 have nb:∀ᵐ x∂dv,0≤b.val x:=H.mono fun x X=>X.symm ▸ mN (sqrtNN _) (G _)
 have nn:0≤ inner O b j:=by
  change 0≤ inner O b.val j.val
  simp only[ip2,ia]
  exact iNN ((nb.and pj).mono fun x X=> mN X.1 X.2.le)
 apply nn.lt_of_ne'
 intro e
 have z0:b=0:=by
  refine Eig.pos (j:=j) (r:=0) ?_ nb (by rw[iComm,e,inner_zero_left])
  filter_upwards[pj,Lp.coeFn_zero O 2 (dv:Measure (X N))]with x hX hY
  exact hY.symm ▸ hX
 rw[z0,map_zero,zero_add,eq_comm,smul_eq_zero]at ub
 have e:=ub.resolve_left pk.ne'
 subst j
 obtain ⟨x,hx,X⟩:=(pj.and (Lp.coeFn_zero O 2 (dv:Measure (X N)))).exists
 exact hx.ne' X
open Spectral079.Gal (quad) in
lemma neg (h:d.Sol t z) (a:Acts d.a (d.wr t z) U):∃r,quad (1-U) r<0:=by
 obtain ⟨j,J,-⟩:=E20.lift a z
 obtain ⟨_,b,k,K,P,G⟩:=d.force h a J
 refine ⟨b,?_⟩
 change inner O b (b-U b)<0
 rw[G,sub_add_cancel_left,inner_neg_right]
 erw[imr b j k]
 exact neg_neg_of_pos (mP K P)
end
section

namespace Sp20
open N11 (H Op Acts)
open Spectral079.Gal (Negative quad symmetric)
variable {d} {t:T} {z:E} {p:T×E}
def c (d:Track N) (r:O):=(1+r)^(-(d.b-d.s))
def b (d:Track N) (p:T×E) (r:O):=√(d.wr p.1 p.2 r)/√(c d r)
def Mul (d:Track N) (p:T×E) (M:H N→H N):=
 ∀f,∀ᵐ x∂dv,(M f).val x=b d p ‖x‖*f.val x
lemma cp (d:Track N) (x:X N):0<√(c d ‖x‖):=Real.sqrt_pos.mpr (d.envelope.pos _ (nN _))
lemma mk (d:Track N) (K:O):∃C:O,0<C∧∀p:T×E,‖p.2‖≤K→
 (∀x:X N,|b d p ‖x‖|≤C)∧∃M:H N→H N,Mul d p M∧∀f,‖M f‖≤C*‖f‖:=by
 obtain ⟨L,hL,H⟩:=d.Wbound K
 refine ⟨√L,by positivity,fun p S=>?_⟩
 have B (x:X N):|b d p ‖x‖|≤√L:=by
  unfold b
  rw[abs0 (by positivity),divLE (cp d x),←Real.sqrt_mul hL.le]
  exact sqle ((las _).trans (H _ _ S x))
 have m:Measurable (fun x:X N=>b d p ‖x‖):=
  (d.Wm p.1 p.2).sqrt.div
   ((N11.C11.measurable d.envelope).sqrt)
 choose M hM using Eig.mul (b:=b d p) m B
 refine ⟨B,M,hM,fun f=>Lp.norm_le_mul_norm_of_ae_le_mul (f:=(M f).val) (g:=f.val) ?_⟩
 filter_upwards[hM f]with x X
 rw[X,norm_mul,nabs]
 exact mR (B x) (nN _)
lemma dual {M:H N→H N} (hm:Mul d p M) (x y):
 inner O (M x) y=inner O x (M y):=by
 change inner O (M x).val y.val=inner O x.val (M y).val
 simp only[ip2,ia]
 apply ic
 filter_upwards[hm x,hm y]with z X Y
 rw[X,Y];ring
lemma form {U S:Op N} (hu:Acts d.a (d.wr p.1 p.2) U) (hs:Acts d.a (c d) S)
 {M:H N→H N} (hm:Mul d p M) (x):quad U x=quad S (M x):=by
 have E:U x=M (S (M x)):=by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards[hu.act x,hm (S (M x)),hs.act (M x)]with y Y Z W
  rw[Y,Z,W,b,←mA,dm _ (cp d y).ne']
  congr 1
  apply ic
  filter_upwards[hm x]with z X
  rw[X,b]
  have:=cp d z
  field_simp
 rw[quad,E,←dual hm]
 rfl
lemma strong {s:ℕ→T×E} {A:ℕ→H N→H N} {M:H N→H N} {C:O}
 (S:Td s atTop (𝓝 p))
 (hA:∀i,Mul d (s i) (A i)) (hm:Mul d p M)
 (h:∀i,∀x:X N,|b d (s i) ‖x‖|≤C) (k:∀x:X N,|b d p ‖x‖|≤C) (f:H N):
 Td (fun i=>‖A i f-M f‖) atTop (𝓝 0):=by
 let v i:=(A i f).val-(M f).val
 have E (i):∀ᵐ x∂dv,v i x=(b d (s i) ‖x‖-b d p ‖x‖)*f.val x:=by
  filter_upwards[Lp.coeFn_sub (A i f).val (M f).val,hA i f,hm f]with x X Y Z
  unfold v
  rw[X,psb,Y,Z,sMul]
 have T:Td (fun i=>∫x,v i x^2) atTop (𝓝 (∫_:X N,(0:O))):=by
  refine tendsto_integral_of_dominated_convergence _ (fun i=>(lpm (v i)).integrable_sq.aestronglyMeasurable)
   ((lpm f.val).integrable_sq.const_mul ((C+C)^2)) ?_ ?_
  · intro i
    filter_upwards[E i]with x X
    rw[X,nabs,abs0 (sN _),mul_pow,←sq_abs (b .. - _)]
    exact mR (powL (absN _)
     ((abs_sub _ _).trans (add_le_add (h i x) (k x))) _) (sN _)
  · filter_upwards[ae_all_iff.mpr E]with x X
    have L:Td (fun i=>b d (s i) ‖x‖) atTop (𝓝 (b d p ‖x‖)):=
     ((d.Bc.tendsto (p.1,d.V p.2 x)).comp
      (S.fst_nhds.prodMk_nhds (d.Vlim S.snd_nhds x))).sqrt.div_const _
    simp_rw[X]
    simpa using (((L.sub_const (b d p ‖x‖)).mul_const (f.val x)).pow 2)
 change Td (fun i=>‖v i‖) atTop (𝓝 0)
 simpa only[←Spectral079.norm_sq_integral,integral_zero,Real.sqrt_sq (nN _),Real.sqrt_zero]using T.sqrt
lemma near {U:Op N} (hu:Acts d.a (d.wr p.1 p.2) U) {ε:O} (he:0<ε):
 ∀ᶠ q:T×E in 𝓝 p,∀V:Op N,Acts d.a (d.wr q.1 q.2) V→
 ∀x, |quad V x-quad U x|≤ε*‖x‖^2:=by
 suffices ∀ᶠ q:T×E in 𝓝 p,∀V:Op N,Acts d.a (d.wr q.1 q.2) V→
     ∀x,‖x‖=1→ |quad V x-quad U x|≤ε by
  exact this.mono fun q H V h=>Sp.unit (H V h)
 by_contra! H'
 obtain ⟨s,hs,F⟩:=frequently_iff_seq_forall.mp H'
 choose V A x X Y using F
 obtain ⟨K,hK⟩:=hs.snd_nhds.norm.bddAbove_range
 obtain ⟨C,hC,W⟩:=mk d (max K ‖p.2‖)
 obtain ⟨k,m,hm,bm⟩:=W p (lmr ..)
 choose h M hM B using fun i=>W (s i) (le_max_of_le_left (hK (mem_range_self i)))
 obtain ⟨S,hs'⟩:=N11.compact d.envelope
 let y i:=M i (x i)+m (x i)
 let z i:=M i (x i)-m (x i)
 have bd i:‖M i (x i)‖+‖m (x i)‖≤C+C:=
  by simpa only[X,mO]using add_le_add (B i (x i)) (bm (x i))
 have e i:ε< |inner O (z i) (S (y i))|:=by
  have t:=Y i
  rw[form (p:=s i) (A i) hs' (hM i),form hu hs' hm]at t
  unfold z y
  rw[map_add,isl,iar,iar,symmetric hs'.sym (m (x i))]
  unfold quad at t
  rw[add_comm (inner O (M i (x i)) (S (m (x i)))),add_sub_add_right_eq_sub]
  exact t
 obtain ⟨D,hD,b⟩:=IsCompactOperator.image_closedBall_subset_compact (f:=S.toLinearMap) hs'.cp (C+C)
 obtain ⟨w,-,φ,I,L⟩:=hD.tendsto_subseq (x:=fun i=>S (y i)) fun i=>
  b ⟨y i,by rw[mcB,dZ];exact (norm_add_le _ _).trans (bd i),rfl⟩
 have J:Td (fun i=>(C+C)*‖S (y (φ i))-w‖+‖M (φ i) w-m w‖) atTop (𝓝 0):=by
  simpa only[fcd,mZ,aZ] using
   ((tendsto_iff_norm_sub_tendsto_zero.mp L).const_mul (C+C)).add
    ((strong hs hM hm h k w).comp I.tendsto_atTop)
 apply he.not_ge
 apply ge_of_tendsto' J
 intro n
 let i:=φ n
 refine (e i).le.trans ?_
 have B':‖z i‖≤C+C:=(nsl _ _).trans (bd i)
 have E:inner O (z i) w=inner O (x i) (M i w-m w):=by
  rw[isr,←dual (hM i),←dual hm,←isl]
 calc
  _≤ |inner O (z i) (S (y i)-w)|+|inner O (z i) w|:=by
   rw[isr]
   simpa only[sac]using abs_add_le (inner O (z i) (S (y i))-inner O (z i) w) (inner O (z i) w)
  _≤_:=by
   rw[E,←nabs,←nabs]
   exact add_le_add ((norm_inner_le_norm _ _).trans
     (mR B' (nN _)))
    (by simpa only[X,om]using norm_inner_le_norm (𝕜:=O) (x i) (M i w-m w))
end Sp20
end
section
lemma eigen (sel:Mesh N) (ch:Change N) {t:T} {z:E} (h:d.Sol t z) {U:Op N} (ha:Acts d.a (d.wr t z) U)
 (hn:Idx U):(∀f,U f=f→ f=0)∧(∀g,d.Lin t z g→ g=0):=by
 have W:=d.weight h
 obtain ⟨j,J,-⟩:=E20.lift ha z
 obtain ⟨Q,D,R,B,r,ur,hr,-⟩:=E20.test h ha J
 obtain ⟨pj,b,k,K,-,ub⟩:=d.force h ha J
 have sym {f} (e:U f=f) (x):inner O (U x) f=inner O x f:=by
  calc
   _=inner O x (U f):=ha.sym x f
   _=_:=by rw[e]
 have M:∀f,U f=f→ f=0:=by
  intro f F
  by_contra E
  have S:∃v,U v=v∧v≠0∧OneN v:=by
   obtain ⟨g,G,X,Z⟩:=sel W ha hn ⟨f,F,E⟩
   rcases ch h W ha hn G X Z with l|l
   · exact ⟨g,G,X,l⟩
   exact ⟨-g,by rw[map_neg,G],neg_ne_zero.mpr X,l⟩
  obtain ⟨v,V,Y,OO⟩:=S
  have x:=sym V b
  rw[ub,inner_add_left]at x
  erw[rsl j v k,add_eq_left]at x
  have y:=(mEq.mp x).resolve_left K.ne'
  have n:=d.npos t
  have p:∀ᵐ x∂dv,0<(d.n t•j).val x:=by
   filter_upwards[pj,lps (d.n t) j.val]with x h1 h2
   change 0<(d.n t•j.val) x
   rw[h2,psm,smm]
   exact mP n h1
  apply Y
  refine Eig.cross d.hn p (Q:=fun x=>Q x/d.n t)
   (fun _ _ l=>div_lt_div_of_pos_right (D _ _ l) n)
   (fun _ _ e=>congrArg (·/d.n t) (R _ _ e))
   (fun x=>⟨dP (B x).1 n,(div_lt_one n).mpr (B x).2⟩)
   (r:=r) ?_ OO ?_ (by rw[←sym V r,ur,y])
  · filter_upwards[hr,lps (d.n t) j.val]with x h1 h2
    change r.val x=Q x/d.n t*(d.n t•j.val) x
    rw[h1,h2,psm,smm,←mA,dm _ n.ne']
  · erw[rsl j v (d.n t),y,mZ]
 refine ⟨M,?_⟩
 rintro v ⟨e,l⟩
 obtain ⟨f,a,c⟩:=E20.lift ha v
 refine E20.kill W e a (M f (Subtype.ext (Lp.ext ?_)))
 filter_upwards[a,c]with x X Y
 rw[X,Y,l]
end
section
open Spectral079.Gal (quad Negative)
lemma stable (sel:Mesh N) (ch:Change N) {t:T} {z:E} (h:d.Good t z):
 ∀ᶠ p:T×E in 𝓝 (t,z),d.Sol p.1 p.2→d.Good p.1 p.2:=by
 obtain ⟨U,A,B⟩:=h.2
 obtain ⟨δ,D,g,G⟩:=Sp.gap A.sym A.cp B (d.eigen sel ch h.1 A B).1
 filter_upwards[Sp20.near (p:=(t,z)) A D]with p hp sol
 refine ⟨sol,?_⟩
 obtain ⟨V,H⟩:=(d.weight sol).acts
 refine ⟨V,H,?_⟩
 change Negative (1-V)
 apply Spectral079.Gal.of_index (LinearMap.IsSymmetric.id.sub H.sym) (d.neg sol H)
 apply Spectral079.negative_rank_one (quad (1-V)) g
 intro x hx
 have g0:=G x hx
 have e:=(abs_le.mp (hp V H x)).2
 simp only[quad,sub_apply,one_apply_eq_self,isr]at g0 e ⊢
 linarith only[g0,e]
lemma stay {t:T} {z:E} (h:d.Sol t z) (s:ℕ→T) (y:ℕ→E)
 (S:Td s atTop (𝓝 t)) (Y:Td y atTop (𝓝 z)) (a:∀i,d.Good (s i) (y i)):
 d.Good t z:=by
 obtain ⟨U,hu⟩:=(d.weight h).acts
 obtain ⟨g,G⟩:=d.neg h hu
 refine ⟨h,U,hu,?_⟩
 choose V hV using fun i=>(a i).2
 refine Sp.closed hu.sym G V (evf fun i=>⟨(hV i).1.sym,(hV i).2⟩) ?_
 intro x
 rw[Metric.tendsto_nhds]
 intro ε he
 let b:=‖x‖^2+1
 have b0:0<b:=by unfold b;positivity
 filter_upwards[(S.prodMk_nhds Y).eventually (Sp20.near (p:=(t,z)) hu (dP he b0))]with i H
 have R:=H _ (hV i).1 x
 rw[rde]
 simp only[quad,sub_apply,one_apply_eq_self,isr,sub_sub_sub_cancel_left]
 rw[abs_sub_comm]
 refine R.trans_lt ?_
 exact (tL (lt_add_one _) (dP he b0)).trans_eq (dm _ b0.ne')
lemma near (sel:Mesh N) (ch:Change N) {t:T} {z:E} (h:d.Good t z):
 (t.val<1→∀U∈𝓝 z,∀ᶠ s in 𝓝 t,∃b∈U,d.Good s b)∧
 ∃U∈𝓝 z,∀ᶠ s in 𝓝 t,s.val<1→∀x∈U,∀y∈U,d.K s x=x→d.K s y=y→x=y:=by
 obtain ⟨L,c,v,r⟩:=d.tang h.1
 have i (g:E) (e:L g=g):g=0:=(d.eigen sel ch h.1 h.2.choose_spec.1 h.2.choose_spec.2).2 g ⟨by rw[←e];exact (v g).1,(v g).2.symm.trans (congrArg d.V e)⟩
 have l:ContinuousAt (fun s=>d.K s z) t:=tendsto_nhds_iff_seq_tendsto.mpr fun _ a=>d.Klim a tc
 obtain ⟨m,k⟩:=gate d.K L c i (d.fixed h.1) l (fun ε h=>by
   obtain ⟨δ,r0,r1⟩:=r ε h
   exact ⟨δ,r0,r1.mono fun _ e _=>e⟩)
 refine ⟨fun ht U u=>?_,k⟩
 have a:=d.stable sel ch h
 rw[nhds_prod_eq]at a
 obtain ⟨A,x,B,y,o⟩:=mem_prod_iff.mp a
 have g:{b:E|0<d.V b 0}∈𝓝 z:=((tendsto_nhds_iff_seq_tendsto (f:=fun b=>d.V b 0) (a:=z) (b:=d.V z 0)).mpr fun _ j=>d.Vlim j 0) (lnh (h.1.2.2.2 _))
 filter_upwards[x,(continuous_subtype_val.tendsto t).eventually (gnh ht),
   m _ (inter_mem (inter_mem u y) g)]with s S l v
 obtain ⟨b,⟨⟨hb,q⟩,p⟩,e⟩:=v l
 have f:d.R (d.ρ s b)=d.V b:=(d.VK s b).symm.trans (congrArg d.V e)
 exact ⟨b,hb,o (show (s,b)∈A×ˢB from ⟨S,q⟩)
   ⟨by rw[←e];exact d.evb _,f,d.slide f ⟨0,p⟩⟩⟩
lemma rowcost (β:O) (hβ:(N:O)<β):
 ∃K:O,0<K∧∀t z C,d.Sol t z→0≤C→(∀x,d.ρ t z x≤C*(1+‖x‖)^(-β))→‖z‖≤K*C:=by
 obtain ⟨K,hk,a⟩:=d.majorK hβ
 refine ⟨K,hk,fun t z C h c b=>d.test z h.1 (by positivity) fun x=>?_⟩
 have g:Dom β C (d.ρ t z):=⟨(d.rc t z).aestronglyMeasurable,
  fun y=>by rw[abs0 (show 0≤d.ρ t z y from d.An _ _)];exact b y⟩
 rw[←h.2.1]
 exact (mL (d.major hβ c g x) (d.wpos x).le).trans (by
  rw[mLC,mC K];exact mL (a x) c)
lemma carry {s:ℕ→T} {y:ℕ→E} {t:T} {z:E}
 (a:Td s atTop (𝓝 t)) (b:Td y atTop (𝓝 z)) (h:∀i,d.Good (s i) (y i)):d.Good t z:=by
 have k:d.K t z=z:=tU (d.Klim a b)
  (b.congr (fun i=>(d.fixed (h i).1).symm))
 have e:ev z:=by rw[←k];exact d.evb _
 have f:d.R (d.ρ t z)=d.V z:=(d.VK t z).symm.trans (congrArg d.V k)
 have v:∃x,0<d.V z x:=by
   by_contra! p
   have n:z=0:=d.det e (fun _=>rfl) (by
     funext x
     have g:=le_antisymm (p x) (d.Vnn12 f x)
     rw[g];simp[V,P])
   obtain ⟨K,_,r⟩:=d.rowcost d.b d.base.2.2.2
   have w:1≤K*‖z‖^(1/d.u-1):=by
    apply ge_of_tendsto (((rcp d.up.le).tendsto ‖z‖).comp b.norm |>.const_mul K)
    refine evf fun i=>?_
    have q:=(h i).1
    have m:0<‖y i‖:=(lt_of_lt_of_le (q.2.2.2 0) ((las _).trans (d.Vsmall _ _)))
    change 1≤K*‖y i‖^(1/d.u-1)
    rw[Real.rpow_sub_one m.ne',←mdA,ld m,om]
    exact r _ _ _ q (by positivity) (fun x=>(las _).trans (d.radb _ _ x))
   rw[n,norm_zero,rZ d.up.ne',mZ]at w;exact one_pos.not_ge w
 have r:d.Sol t z:=⟨e,f,d.slide f v⟩
 exact d.stay r s y a b h
end
section
lemma anchor (hv:d.v=1) {z:E} (g:d.Good 1 z):d.toD.Good 0 z:=by
 have a (x:O):d.toD.A 0 x=d.A 1 x:=by
  simp[D.A,A,D.L,L,D.m,D.n,m,n,hv]
 have r:d.toD.ρ 0 z=d.ρ 1 z:=funext fun x=>a _
 have w:d.toD.wr 0 z=d.wr 1 z:=by
  funext x;simp[D.wr,wr,D.B,B,D.m,D.n,m,n,hv,a]
 exact ⟨⟨g.1.1,r.symm ▸ g.1.2.1,g.1.2.2⟩,fun _=>w.symm ▸ g.2⟩
lemma uniq (sel:Mesh N) (ch:Change N) (bound:Bound N) (hv:d.v=1) (t:T) {z y:E} (Z:d.Good t z) (hy:d.Good t y):z=y:=by
 have u {t:T} {x y:E} (hx:d.Good t x) (hy:d.Good t y) (n:x≠y):t.val<1:=by
   by_contra! l
   obtain rfl:t=1:=Subtype.ext (le_antisymm t.property.2 l)
   exact n (d.toD.uniq 0 (d.anchor hv hx) (d.anchor hv hy))
 by_contra n
 let A:Set T:={t | ∃x y,d.Good t x∧d.Good t y∧x≠y}
 obtain ⟨r,g,j⟩:=isClosed_closure.isCompact.exists_isGreatest
   (show (closure A).Nonempty from ⟨t,subset_closure ⟨z,y,Z,hy,n⟩⟩)
 obtain ⟨s,hs,ls⟩:=mem_closure_iff_seq_limit.mp g
 choose x v b c w using (show ∀i,∃x v,d.Good (s i) x∧d.Good (s i) v∧x≠v from hs)
 have m (i):=(u (b i) (c i) (w i))
 obtain ⟨M,q⟩:=bound d
 obtain ⟨C,l,k⟩:=d.rd M
 obtain ⟨S,o,h⟩:=d.compBox l
 have p (i) (z:E) (a:d.Good (s i) z):z∈S:=
   (d.fixed a.1) ▸ (show d.K (s i) z∈S from h _ (k _ _ (q _ _ a.1)))
 obtain ⟨⟨X,Y⟩,_,φ,mon,a⟩:=(o.prod o).tendsto_subseq
   (x:=fun i=>(x i,v i)) fun i=>⟨p i _ (b i),p i _ (c i)⟩
 rw[nhds_prod_eq]at a
 have L:=ls.comp mon.tendsto_atTop
 have B:=d.carry L a.fst (fun i=>b (φ i))
 have D:=d.carry L a.snd (fun i=>c (φ i))
 have hxy:X≠Y:=by
   rintro rfl
   obtain ⟨U,dU,e⟩:=(d.near sel ch B).2
   obtain ⟨i,I,hx,hv⟩:=((L.eventually e).and ((a.fst.eventually dU).and (a.snd.eventually dU))).exists
   exact w _ (I (m _) _ hx _ hv (d.fixed (b _).1) (d.fixed (c _).1))
 have hr:=u B D hxy
 obtain ⟨U,V,hu,hv,dis⟩:=t2_separation_nhds hxy
 have F:∀ᶠ r in 𝓝 r,r∈A:=by
   filter_upwards[(d.near sel ch B).1 hr U hu,(d.near sel ch D).1 hr V hv]with i x y
   obtain ⟨_,l,g⟩:=x
   obtain ⟨_,k,h⟩:=y
   exact ⟨_,_,g,h,fun e=>Set.disjoint_left.mp dis l (e.symm ▸ k)⟩
 have R:r∈closure (Ioi r):=by rw[closure_Ioi' ⟨1,hr⟩];exact self_mem_Ici
 obtain ⟨i,a,b⟩:=mem_closure_iff_nhds.mp R A F
 exact (show r< i from b).not_ge (j (subset_closure a))
end
end Track

theorem path20 {N:ℕ}:Path20 N:=fun sel ch bd _ _ _ h a b=>Track.uniq _ sel ch bd h 0 a b
section
open N17 Spectral079 Spectral079.Gal N11.Morse

namespace Track
variable {N:ℕ} {d:Track N} {p q:O} {z:E} {r:X N→O}
lemma initial (H:Setup d.toD p) (hv:d.n 0=q/p-1) (F:State d.toD p q z r)
 (x:X N):
 |back p r x|^p=r x∧
 absPow 2 (back p r) x=r x*r x^(d.m 0)∧absPow q (back p r) x=r x*r x^(d.n 0):=by
 have hp:=H.pp
 have R:=F.pos x
 change |(r x)^p⁻¹|^p=r x∧|(r x)^p⁻¹|^(2:O)=_∧|(r x)^p⁻¹|^q=_
 rw[absP (rP R _),Real.rpow_inv_rpow R.le hp.ne',←rM R.le,←rM R.le,
    hv,show d.m 0=2/p-1 from H.expo]
 have B (y:O):(r x)^(p⁻¹*y)=r x*(r x)^(y/p-1):=by
   rw[show p⁻¹*y=1+(y/p-1) by ring,rA R,ro]
 exact ⟨rfl,B _,B _⟩
lemma sq20 {x y m n w:O} (h:0<x) (M:0< m) (A:0<n) (e:√w*y=x)
 (E:w=x/(m*x^m+n*x^n)):y^2=m*(x*x^m)+n*(x*x^n):=by
 subst w
 have i:=congrArg (·^(2:ℕ)) e
 rw[mul_pow,sqt (by positivity),div_mul_eq_mul_div,div_eq_iff (by positivity)]at i
 apply mul_left_cancel₀ h.ne'
 linarith only[i]
lemma law20 (H:Setup d.toD p) (hv:d.n 0=q/p-1) (F:State d.toD p q z r)
 (D:d.ρ 0 z=r) (h:d.Sol 0 z) {U:Op N} (A:Acts d.a (d.wr 0 z) U):
 ∃v,Law ⟨N,d.a,p,q⟩ (back p r) (d.wr 0 z) U v∧∀ᵐ x∂dv,0<v.val x:=by
 have W:=d.weight h
 obtain ⟨j,J,-⟩:=E20.lift A z
 obtain ⟨Q,-,-,-,v,uv,_,e⟩:=E20.test h A J
 have V (x:X N):0<√(d.W 0 z x):=Real.sqrt_pos.mpr (W.pos _ (nN _))
 rw[D]at e
 have pos:∀ᵐ x∂dv,0<v.val x:=by
  filter_upwards[e]with x hx
  exact (mul_pos_iff_of_pos_left (V x)).mp (show 0<√(d.W 0 z x)*v.val x by rw[hx];exact F.pos x)
 have L:Law ⟨N,d.a,p,q⟩ (back p r) (d.wr 0 z) U v:=by
  refine ⟨F.ground,A,?_,?_,?_⟩
  · filter_upwards[e]with x hx using (initial H hv F x).1.trans hx.symm
  · filter_upwards[e,J]with x hx Y
    rw[uv,Y,(initial H hv F x).2.1,(initial H hv F x).2.2,
      ←mA,mC (v.val x),hx,←mul_add,←F.eqn x,←hv]
    rfl
  · filter_upwards[e]with x hx
    change v.val x^2=(2/p-1)*absPow 2 (back p r) x+(q/p-1)*absPow q (back p r) x
    rw[(initial H hv F x).2.1,(initial H hv F x).2.2,←hv,←H.expo]
    have j:0<d.m 0:=d.hu
    have l:=d.npos 0
    have a:=F.pos x
    have eq:d.W 0 z x=r x/(d.m 0*r x^d.m 0+d.n 0*r x^d.n 0):=by
      change d.ρ 0 z x/(d.m 0*d.ρ 0 z x^d.m 0+d.n 0*d.ρ 0 z x^d.n 0)=_
      rw[D]
    exact sq20 a j l hx eq
 exact ⟨v,L,pos⟩
lemma index20 {P:Parameters} {V:Profile P.N} {w:O→O} {U:Op P.N} {v:HH P.N}
 (L:Law P V w U v) (pos:∀ᵐ x∂dv,0<v.val x) (g:∃r,quad (1-U) r<0):Idx U:=by
 let T:=(ContinuousLinearMap.id O (HH P.N)-U)
 have a:T.toLinearMap.IsSymmetric:=LinearMap.IsSymmetric.id.sub L.ht.sym
 let B:HH P.N→ₗ[O] O:=(innerSL O (U v)).toLinearMap
 have k (x:HH P.N) (hx:B x=0):0≤ inner O x (T x):=by
  apply all_tangent L pos
  rw[iComm]
  exact hx
 exact Gal.of_index a g (negative_rank_one (quad T) B k)
lemma seed20 (hv:d.n 0=q/p-1) (F:State d.toD p q z r):d.ρ 0 z=r∧d.Sol 0 z:=by
 have D:d.ρ 0 z=r:=by
  funext x
  change d.A 0 (d.V z x)=_
  rw[←F.eqn x,←hv]
  change d.A 0 (d.L 0 (r x))=r x
  exact d.Aout (t:=0) (F.pos x)
 have h:d.Sol 0 z:=by
  refine ⟨F.even,by rw[D,F.conv],F.decreasing,fun x=>?_⟩
  rw[←F.eqn x]
  have:=F.pos x
  positivity
 exact ⟨D,h⟩
end Track
open Track in

theorem entry20 {N:ℕ}:Entry N:=by
 intro d p q z r H hv F
 obtain ⟨D,h⟩:=seed20 (d:=d) hv F
 have W:=d.weight h
 obtain ⟨U,A⟩:=W.acts
 refine ⟨h,U,A,?_⟩
 obtain ⟨v,L,pos⟩:=law20 H hv F D h A
 exact index20 (P:=⟨N,d.a,p,q⟩) (U:=U) L pos (d.neg h A)
end
end R37
open R37

namespace N37Spec
abbrev Vec:=N12.X
open Spectral079.Gal (symmetric quad)
variable {n:ℕ}
variable {a l r b:O} {w:O→O} {U:Op n} {A B C f:HH n}
def src (w:O→O) (f:HH n) (x:Vec n):= √(w ‖x‖)*f.val x
def M (w:O→O) (f:HH n):=∫x,src w f x
def Y (a:O) (w:O→O) (f:HH n):=∫x,rK n a x*src w f x
def Ringed (l r:O) (f:HH n):=f≠0∧
 ∀ᵐ x∂dv,0≤f.val x∧(f.val x≠0→l<‖x‖∧‖x‖<r)
def Outside (r:O) (f:HH n):=f≠0∧
 ∀ᵐ x∂dv,0≤f.val x∧(f.val x≠0→ r<‖x‖)
def Odd (a:O) (w:O→O) (U:Op n):=
 ∀{l r:O} {f:HH n},0<l→l<r→Ringed l r f→
 inner O f (U f)-inner O f f<M w f*Y a w f
lemma k1 (h:Cover (N:=n) a w):a<(n:ℕ):=by
 obtain ⟨c,L,hc,_⟩:=h.major
 exact hc.alt.trans_le (minR ..)
lemma ap (h:Cover (N:=n) a w):0<a:=by
 obtain ⟨c,L,hc,_⟩:=h.major
 exact hc.ap
lemma root (h:Cover (N:=n) a w) (x:Vec n):0<√(w ‖x‖):=Real.sqrt_pos.mpr (h.pos _ (nN x))
lemma wm (h:Cover (N:=n) a w):Measurable (fun x:Vec n=>√(w ‖x‖)):=
 (h.cont.comp_continuous cnm (fun x=>nN x)).measurable.sqrt
lemma sm (h:Cover (N:=n) a w) (f:HH n):Measurable (src w f):=
 (wm h).mul (Lp.stronglyMeasurable f.val).measurable
lemma si (h:Cover (N:=n) a w) (F:Ringed l r f):Ig (src w f) dv:=by
 obtain ⟨c,L,hc,p,q⟩:=h.major
 let S:=Metric.ball (0:Vec n) r
 have B:MemLp (S.indicator fun x:Vec n=>√(w ‖x‖)) 2 dv:=by
  rw[memLp_indicator_iff_restrict mbll.nullMeasurableSet]
  let:IsFiniteMeasure (dv.restrict (Metric.ball (0:Vec n) r)):=isFiniteMeasure_restrict.mpr measure_ball_ne_top
  apply MemLp.of_bound (wm h).aestronglyMeasurable (√(L*c 0))
  filter_upwards with x
  rw[n0 (root h _).le]
  exact sqle ((q x).trans (mL (hc.anti.antitoneOn
   (mem_Ici.mpr le_rfl) (nN _) (nN _)) p.le))
 apply (B.integrable_mul (lpm f.val)).congr
 filter_upwards[F.2]with x X
 rw[Pi.mul_apply,src]
 by_cases e:f.val x=0
 · rw[e,mZ,mZ]
 rw[imem (show x∈S from mem_ball_zero_iff.mpr (X.2 e).2)]
lemma sposit (h:Cover (N:=n) a w) (F:Ringed l r f):0<M w f:=by
 have n:∀ᵐ x∂dv,0≤ src w f x:=F.2.mono fun x t=> mN (root h x).le t.1
 refine (iNN n).lt_of_ne fun e=>F.1 (Eig.zero ?_)
 filter_upwards[(iEq n (si h F)).mp e.symm]with x X
 exact (mEq.mp X).resolve_left (root h x).ne'
lemma yi (h:Cover (N:=n) a w) (P:0<l) (F:Ringed l r f):
 Ig (fun x=>rK n a x*src w f x) dv:=by
 refine ((si h F).const_mul (rieszConstant n a*l^(a-(n:ℕ)))).mono'
  ((rieszKernel_measurable _ _).mul (sm h f)).aestronglyMeasurable ?_
 filter_upwards[F.2]with x X
 by_cases e:f.val x=0
 · simp[src,e]
 have n:0≤ src w f x:=mN (root h x).le X.1
 rw[n0 (mN (rkn (ap h) (k1 h) _) n),rKe (k1 h)]
 exact mR (mL (rleN P (X.2 e).1.le (snp (k1 h).le))
  (rCp (ap h) (k1 h)).le) n
lemma yp (h:Cover (N:=n) a w) (P:0<l) (F:Ringed l r f):0<Y a w f:=by
 have n:∀ᵐ x∂dv,0≤rK n a x*src w f x:=
  F.2.mono fun x t=> mN (rkn (ap h) (k1 h) x) (mN (root h x).le t.1)
 refine (iNN n).lt_of_ne fun e=>F.1 (Eig.zero ?_)
 filter_upwards[(iEq n (yi h P F)).mp e.symm,F.2]with x X Z
 by_contra g
 rw[rKe (k1 h)]at X
 exact (mP (mP (rCp (ap h) (k1 h)) (rP (P.trans (Z.2 g).1) _))
  (mP (root h x) (lene Z.1 (Ne.symm g)))).ne' X
lemma hn (h:Cover (N:=n) a w):1≤n:=by
 have k:=lt_trans (ap h) (k1 h)
 exact Nat.one_le_iff_ne_zero.mpr (by rintro rfl;norm_num at k)
lemma alt (h:Cover (N:=n) a w):a< min 2 (n:O):=by
 obtain ⟨c,L,hc,_⟩:=h.major
 exact hc.alt
def cs (x y:Vec n):=inner O x y/(‖x‖*‖y‖)
def J (a:O) (w:O→O) (f:HH n) (p:Vec n×Vec n):=
 rK n a (p.1-p.2)*src w f p.1*src w f p.2

structure Angular (n:ℕ) where
 chord:O→O→O→O
 inc:∀ {a:O} {w:O→O},Cover (N:=n) a w→∀r,MonotoneOn (chord a r) (Ico 0 r)
 zero:∀ {a:O} {w:O→O},Cover (N:=n) a w→∀x:Vec n,0<‖x‖→chord a ‖x‖ 0=rK n a x
 mean:∀ {a:O} {w:O→O},Cover (N:=n) a w→∀x y:Vec n,‖y‖<‖x‖→
   Spectral079.Gal.average (fun z=>rK n a (x-z)) y=chord a ‖x‖ ‖y‖
 gap:∀ {a:O} {w:O→O},Cover (N:=n) a w→∀x y:Vec n,0<‖x‖→0<‖y‖→‖x‖≠‖y‖→
   Spectral079.Gal.average (fun z=>rK n a (x-z)*(1-cs x z)) y<rK n a y
def OddBound (n:ℕ):Prop:=
 ∀ {d:Track n} {t:T} {z:E} {U:Op n},d.Sol t z→ Cover (N:=n) d.a (d.wr t z)→
 Acts d.a (d.wr t z) U→∀{l r:O} {f:HH n},0<l→l<r→Ringed l r f→
 let j:=J d.a (d.wr t z) f
 Ig j (dv.prod dv)∧(∫p,j p∂(dv.prod dv))=inner O f (U f)∧
 Ig (fun p=>j p*cs p.1 p.2) (dv.prod dv)∧
 (∫p,j p*cs p.1 p.2∂(dv.prod dv))≤ inner O f f
def Three (n:ℕ):Prop:=
 ∀ {a:O} {w:O→O} {U:Op n} {f:HH n},Cover (N:=n) a w→Acts a w U→
 Idx U→Odd a w U→Few f→U f=f→OneN f∨OneN (-f)
def Gap (n:ℕ):Prop:=
 ∀ {d:Track n} {t:T} {z:E} {U:Op n},d.Sol t z→ Cover (N:=n) d.a (d.wr t z)→
 Acts d.a (d.wr t z) U→Odd d.a (d.wr t z) U

theorem join (A:Angular n) (B:OddBound n) (t:Angular n→Three n) (g:Angular n→OddBound n→Gap n):
 Change n:=by
 intro d s z U f S h u N e _ F
 exact t A h u N (g A B S h u) F e
section
open TF079Angular hiding X
open Spectral079.Gal (angle_norm average)

namespace Ang
variable {n:ℕ} {a r t s:O} {w:O→O}
abbrev mass (n:ℕ):=(σ n).real univ
def powK (n:ℕ) (a:O):=((n:O)-a)/2
lemma pars (h:Cover (N:=n) a w):
  0<(n:O)∧0<powK n a∧0<powK n a+1-(n:O)/2∧0< mass n:=by
 have A:0<a:=ap h
 have B:=k1 h
 refine ⟨A.trans B,half_pos (sp B),?_,sphere_mass (hn h)⟩
 unfold powK
 linarith[(lmi (alt h)).1]
lemma small (ht:t∈Ico (0:O) 1): |t|<1:=by
 rw[abs0 ht.1]
 exact ht.2
lemma square (ht:t∈Ico (0:O) 1): |t^2|<1:=by
 rw[abs_pow]
 nlinarith[absN t,small ht]
-- Identify both spherical means in the angular system of TF079.
lemma means (h:Cover (N:=n) a w) {e:X n} (he:‖e‖=1) (ht:t∈Ico (0:O) 1):
 TF079Angular.F e (powK n a) t=model n (powK n a) (mass n) t∧
 G e (powK n a) t=companion n (powK n a) (mass n) t:=by
 obtain ⟨N,B,D,U⟩:=pars h
 let b:=powK n a
 let m:=mass n
 have H:1≤(n:O):=by exact_mod_cast hn h
 have A (s:O) (hs:s∈Ico (0:O) 1):AngularLaw n b (TF079Angular.F e b) (G e b) s:=
   actual_system he (small hs) b
 have L (s:O) (hs:s∈Ico (0:O) 1):AngularLaw n b (model n b m) (companion n b m) s:=
   model_system N B D U s (small hs)
 have P (s:O) (hs:s∈Ico (0:O) 1):0< model n b m s:=
   model_pos N B D U (small hs)
 have Z:companion n b m 0=0:=by simp[companion]
 have E:=system_unique H A L (G_zero e b) Z
   ((F_zero e b).trans (model_zero _ _ m).symm) P ht.1 ht.2
 have Q:=zero_det H A L (G_zero e b) Z ht.1 ht.2
 rw[TF079Angular.det,E]at Q
 refine ⟨E,mul_left_cancel₀ (P _ ht).ne' ?_⟩
 linarith only[Q]
-- The next ordinary coefficient is at most the current cosine coefficient.
lemma step (h:Cover (N:=n) a w) (j:ℕ):
 c n (powK n a) (mass n) (j+1)≤d n (powK n a) (mass n) j:=by
 obtain ⟨N,B,D,U⟩:=pars h
 let b:=powK n a
 let m:=mass n
 have q:=((d_good N B D U).1 j).le
 have e:c n b m (j+1)*((j:O)+1)=((j:O)+(b+1-(n:O)/2))*d n b m j:=by
   rw[c,d]
   field_simp
 apply le_of_mul_le_mul_right _ (show 0<(j:O)+1 by positivity)
 rw[e,mC (d ..)]
 exact mR (by unfold b powK;linarith[ap h]) q
lemma deficit (h:Cover (N:=n) a w) {e:X n} (he:‖e‖=1) (ht:0<t) (hu:t<1):
 TF079Angular.F e (powK n a) t-G e (powK n a) t< mass n:=by
 obtain ⟨N,B,D,U⟩:=pars h
 obtain ⟨i,j⟩:=means h he ⟨ht.le,hu⟩
 rw[i,j,companion]
 let b:=powK n a
 let m:=mass n
 have R:=square (t:=t) ⟨ht.le,hu⟩
 have C:=series_summable (c_good N B D U) R
 have gd:=d_good N B D U
 have T:=series_summable gd R
 have v:0< series (d n b m) (t^2):=
   T.tsum_pos (fun k=> mN (gd.1 k).le (by positivity))
     0 (by rw[pow_zero,mO];exact gd.1 0)
 have L:HasSum (fun k:ℕ=>c n b m (k+1)*(t^2)^(k+1)) (model n b m t-m):=by
   have S:=(hasSum_nat_add_iff' 1).mpr C.hasSum
   rw[Finset.sum_range_one,pow_zero,mO]at S
   exact S
 have H:model n b m t-m≤t^2*series (d n b m) (t^2):=by
   refine hasSum_le ?_ L (T.hasSum.mul_left _)
   intro k
   exact (mR (step h k) (pow_nonneg (sN t) (k+1))).trans_eq
     (by rw[pow_succ];ring)
 have Y:t^2<t:=by nlinarith
 change model n b m t-t*series (d n b m) (t^2)< m
 linarith only[H,tR Y v]
lemma weighted (h:Cover (N:=n) a w) {e:X n} (he:‖e‖=1) (ht:0<t) (hu:t<1):
 (∫θ:S n,TF079Angular.den t (cosine e θ)^(-powK n a)*(1-cosine e θ)∂σ n)< mass n:=by
 have P:=power_cont he (small (t:=t) ⟨ht.le,hu⟩) (-powK n a)
 have Q:Continuous (fun θ:S n=>cosine e θ*TF079Angular.den t (cosine e θ)^(-powK n a)):=(cosine_cont e).mul P
 have q:=deficit h he ht hu
 rw[TF079Angular.F,G,←isub (integrable_sphere P)
  (integrable_sphere Q)]at q
 refine lt_of_eq_of_lt (ic ?_) q
 filter_upwards with θ
 ring
def amp (n:ℕ) (a r:O):=rieszConstant n a*r^(a-(n:O))
def chord (n:ℕ) (a r s:O):=(mass n)⁻¹*
 (amp n a r*model n (powK n a) (mass n) (s/r))
lemma ampPos (h:Cover (N:=n) a w) (hr:0<r):0<amp n a r:=
 mP (rCp (ap h) (k1 h)) (rP hr _)
lemma inc (h:Cover (N:=n) a w) (r:O):MonotoneOn (chord n a r) (Ico 0 r):=by
 intro s hs t ht hst
 obtain ⟨N,B,D,U⟩:=pars h
 have P:=hs.1.trans_lt hs.2
 have g:=c_good N B D U
 have v {x:O} (hx:x∈Ico 0 r): |(x/r)^2|<1:=
   square ⟨div_nonneg hx.1 P.le,(div_lt_one P).mpr hx.2⟩
 refine mL (mL ?_ (ampPos h P).le)
   (ip U).le
 refine hasSum_le ?_ (series_summable g (v hs)).hasSum (series_summable g (v ht)).hasSum
 intro i
 have b:=div_nonneg hs.1 P.le
 exact mL (powL (sN _)
   (powL b (div_le_div_of_nonneg_right hst P.le) 2) i) (g.1 i).le
lemma zero (h:Cover (N:=n) a w) (x:X n) (_:0<‖x‖):
 chord n a ‖x‖ 0=rK n a x:=by
 rw[chord,zero_div,model_zero,mC _ (mass n),
  inv_mul_cancel_left₀ (sphere_mass (hn h)).ne',rKe (k1 h)]
 rfl
def dir (x:X n):=‖x‖⁻¹•x
lemma dn {x:X n} (hx:0<‖x‖):‖dir x‖=1:=by
 rw[dir,norm_smul,nabs,absP (ip hx),im hx.ne']
lemma shell (h:Cover (N:=n) a w) {x:X n} (hx:0<‖x‖) (hs:0≤ s) (θ:S n):
 rK n a (x-s•(θ:X n))=amp n a (max ‖x‖ s)*
  TF079Angular.den (min ‖x‖ s/max ‖x‖ s) (cosine (dir x) θ)^(-powK n a):=by
 have L:‖x-s•(θ:X n)‖=max ‖x‖ s*‖dir x-(min ‖x‖ s/max ‖x‖ s)•(θ:X n)‖:=by
   rcases hs.eq_or_lt with h|h
   · subst s
     simp[dn hx]
   have H:=angle_norm hx h (dn hx) (TF079Angular.unit θ)
   rwa[show ‖x‖•dir x=x from smul_inv_smul₀ hx.ne' x]at H
 have R:=hx.trans_le (maxL ‖x‖ s)
 rw[rKe (k1 h)]
 dsimp only
 rw[L,Real.mul_rpow R.le (nN _),amp,←mA]
 congr 1
 rw[den_norm (dn hx),←Real.rpow_two,←rM (nN _)]
 congr 1
 unfold powK
 ring
lemma mean (h:Cover (N:=n) a w) (x y:X n) (hxy:‖y‖<‖x‖):
 average (fun z=>rK n a (x-z)) y=chord n a ‖x‖ ‖y‖:=by
 have H:=(nN y).trans_lt hxy
 have i:=div_nonneg (nN y) H.le
 have j:=(div_lt_one H).mpr hxy
 have P:=(means h (dn H) ⟨i,j⟩).1
 unfold Spectral079.Gal.average
 simp_rw[shell h H (nN y),maxEL hxy.le,min_eq_right hxy.le]
 rw[imul,chord,←P]
 rfl
lemma cos_dir {x:X n} (hx:0<‖x‖) (hs:0< s) (θ:S n):
 cs x (s•(θ:X n))=cosine (dir x) θ:=by
 rw[cs,cosine,dir,real_inner_smul_left,imr,Spectral079.Gal.scaled_theta hs.le]
 field_simp
lemma gap (h:Cover (N:=n) a w) (x y:X n) (hx:0<‖x‖) (hy:0<‖y‖) (ne:‖x‖≠‖y‖):
 average (fun z=>rK n a (x-z)*(1-cs x z)) y<rK n a y:=by
 let r:=max ‖x‖ ‖y‖
 let t:=min ‖x‖ ‖y‖/r
 have R:=hx.trans_le (maxL ‖x‖ ‖y‖)
 have i:0<t:=dP (lt_min hx hy) R
 have j:t<1:=(div_lt_one R).mpr (min_lt_max.mpr ne)
 have H:=weighted h (dn hx) i j
 have P:=sphere_mass (hn h)
 unfold Spectral079.Gal.average
 simp_rw[shell h hx hy.le,cos_dir hx hy,mA]
 rw[imul]
 refine lt_of_lt_of_le (tL
   (tL H (ampPos h R)) (ip P)) ?_
 change (mass n)⁻¹*(amp n a r*mass n)≤rK n a y
 rw[mC _ (mass n),inv_mul_cancel_left₀ P.ne',rKe (k1 h)]
 exact mL (rleN hy (lmr _ _)
  (snp (k1 h).le)) (rCp (ap h) (k1 h)).le
end Ang
def angular {n:ℕ}:Angular n:=
 ⟨Ang.chord n,fun h=>Ang.inc h,fun h=>Ang.zero h,fun h=>Ang.mean h,fun h=>Ang.gap h⟩
end
open Spectral079.Gal (average average_integral scaled_theta)
lemma averaged (N:1≤n) (g:Vec n→O) (w:O→O) (f:HH n)
 (hi:Ig (fun y=>g y*src w f y) dv):
 Ig (fun y=>average g y*src w f y) dv∧
 (∫y,average g y*src w f y)=∫y,g y*src w f y:=by
 obtain ⟨v,V⟩:=f.property
 let p:=fun r:O=>√(w r)*v r
 have ep:∀ᵐ y∂dv,src w f y=p ‖y‖:=by
  filter_upwards[V]with y hy
  unfold src p
  rw[hy]
 let G:=fun y:Vec n=>g y*p ‖y‖
 have e:(fun y=>g y*src w f y)=ᵐ[dv] G:=by
  filter_upwards[ep]with y hy
  rw[hy]
 obtain ⟨ai,ae⟩:=average_integral N (hi.congr e)
 have ea:average G=ᵐ[dv] fun y=>average g y*src w f y:=by
  filter_upwards[ep]with y hy
  rw[hy,Spectral079.Gal.average,Spectral079.Gal.average,mA,←imc]
  congr 1
  apply ic
  filter_upwards with θ
  unfold G
  rw[scaled_theta (nN _)]
 exact ⟨ai.congr ea,(ic ea.symm).trans (ae.trans (ic e.symm))⟩
lemma row (D:Angular n) (h:Cover (N:=n) a w) (u:Acts a w U) (F:Ringed l r f) (L:0≤l) (R:l<r):
 ∀ᵐ x∂dv,r<‖x‖→
   √(w ‖x‖)*(D.chord a ‖x‖ l*M w f)≤(U f).val x∧
   (U f).val x≤ √(w ‖x‖)*(D.chord a ‖x‖ r*M w f):=by
 filter_upwards[u.act f]with x hx H
 let g:=fun y:Vec n=>rK n a (x-y)*src w f y
 have gi:Ig g dv:=by
  refine ((si h F).const_mul (rieszConstant n a*(‖x‖-r)^(a-(n:ℕ)))).mono'
   (((rieszKernel_measurable _ _).comp (mconst.sub measurable_id)).mul
    (sm h f)).aestronglyMeasurable ?_
  filter_upwards[F.2]with y Y
  by_cases e:f.val y=0
  · simp[g,src,e]
  have n:0≤ src w f y:=mN (root h y).le Y.1
  unfold g
  rw[n0 (mN (rkn (ap h) (k1 h) _) n),rKe (k1 h)]
  exact mR (mL (rleN (sp H) ((sub_le_sub_left (Y.2 e).2.le _).trans (norm_sub_norm_le x y))
   (snp (k1 h).le)) (rCp (ap h) (k1 h)).le) n
 let k:=fun y:Vec n=>rK n a (x-y)
 obtain ⟨hi,eq⟩:=averaged (N37Spec.hn h) k w f gi
 have ae:∀ᵐ y∂dv,D.chord a ‖x‖ l*src w f y≤average k y*src w f y∧
    average k y*src w f y≤D.chord a ‖x‖ r*src w f y:=by
  filter_upwards[F.2]with y Y
  by_cases e:f.val y=0
  · simp[src,e]
  obtain ⟨Y1,Y2⟩:=Y.2 e
  rw[show average k y=D.chord a ‖x‖ ‖y‖ from D.mean h x y (Y2.trans H)]
  have n:0≤ src w f y:=mN (root h y).le Y.1
  exact ⟨mR (D.inc h _ ⟨L,R.trans H⟩ ⟨nN _,Y2.trans H⟩ Y1.le) n,
   mR (D.inc h _ ⟨nN _,Y2.trans H⟩ ⟨L.trans R.le,H⟩ Y2.le) n⟩
 have hl:=iMA ((si h F).const_mul (D.chord a ‖x‖ l)) hi (ae.mono fun _ h=>h.1)
 have hr:=iMA hi ((si h F).const_mul (D.chord a ‖x‖ r)) (ae.mono fun _ h=>h.2)
 rw[imul,eq]at hl
 rw[imul,eq]at hr
 simp only[mA]at hx
 rw[hx]
 exact ⟨mL hl (root h x).le,mL hr (root h x).le⟩
lemma lower (d:Angular n) (h:Cover (N:=n) a w) (u:Acts a w U) (P:0<l)
 (H:Ringed 0 l A) (F:Ringed l r B):
 M w A*Y a w B≤ inner O A (U B):=by
 rw[symmetric u.sym A B]
 change _≤ inner O B.val (U A).val
 rw[ip2,Y,←imul]
 simp only[ia]
 apply iMA ((yi h P F).const_mul _) ((lpm B.val).integrable_mul (lpm (U A).val))
 filter_upwards[F.2,row d h u H le_rfl P]with x X Z
 rw[Pi.mul_apply]
 by_cases e:B.val x=0
 · simp[src,e]
 have t:=mL (Z (X.2 e).1).1 X.1
 rw[src]
 rw[d.zero h x (P.trans (X.2 e).1)]at t
 linarith only[t]
lemma out (d:Angular n) (h:Cover (N:=n) a w) (u:Acts a w U) (P:0<l) (R:l<r)
 (I:Ringed 0 l A) (F:Ringed l r B) (G:Outside r C):
 0< inner O B (U C)∧M w B*inner O A (U C)≤M w A*inner O B (U C):=by
 rw[symmetric u.sym B C,symmetric u.sym A C]
 change 0< inner O C.val (U B).val∧
  _*inner O C.val (U A).val≤_*inner O C.val (U B).val
 simp only[ip2,ia]
 have n:=sposit h I
 have m:=sposit h F
 have t:∀ᵐ x∂dv,C.val x≠0→0<(U B).val x:=by
  filter_upwards[G.2,row d h u F P.le R]with x X Z e
  have y:=X.2 e
  have px:=P.trans (R.trans y)
  have H:0<d.chord a ‖x‖ l:=by
   apply lt_of_lt_of_le _ (d.inc h ‖x‖ ⟨le_rfl,px⟩ ⟨P.le,R.trans y⟩ P.le)
   rw[d.zero h x px,rKe (k1 h)]
   exact mP (rCp (ap h) (k1 h)) (rP px _)
  exact (mP (root h x) (mP H m)).trans_le (Z y).1
 have Y:=(lpm C.val).integrable_mul (lpm (U B).val)
 constructor
 · have N:∀ᵐ x∂dv,0≤C.val x*(U B).val x:=by
    filter_upwards[G.2,t]with x X Z
    by_cases e:C.val x=0
    · rw[e,zm]
    exact mN X.1 (Z e).le
   refine (iNN N).lt_of_ne fun e=>G.1 (Eig.zero ?_)
   filter_upwards[(iEq N Y).mp e.symm,t]with x X Z
   exact by_contradiction fun he=>(Z he).ne' ((mEq.mp X).resolve_left he)
 rw[←imul,←imul]
 apply iMA (((lpm C.val).integrable_mul (lpm (U A).val)).const_mul _) (Y.const_mul _)
 filter_upwards[G.2,row d h u I le_rfl P,row d h u F P.le R]with x X Y Z
 simp only[Pi.mul_apply]
 by_cases e:C.val x=0
 · rw[e,zm,zm,mZ,mZ]
 have Y':=mL (mL (Y (R.trans (X.2 e))).2 X.1) m.le
 have Z':=mL (mL (Z (X.2 e)).1 X.1) n.le
 exact Y'.trans ((le_of_eq (by ring)).trans Z')
lemma ordered {u v t p q y:O} (P:0<p) (Q:0<q) (Y:0<y) (V:0<v)
 (X:p*y≤u) (Z:q*t≤p*v) (O:u+v<q*y):
 t<u∧(t-u)*(t-v)>(-t)^2:=by
 have U:=(mP P Y).trans_le X
 have E:t*(u+v)<u*v:=by
  apply lt_of_mul_lt_mul_left _ Q.le
  rw[←mA]
  exact (mR Z (aP U V).le).trans_lt ((tL O (mP P V)).trans_le
   (by linarith only[mL (mR X V.le) Q.le]))
 exact ⟨lng fun e=>E.not_ge ((mL (aL U.le) U.le).trans (mR e (aP U V).le)),
  by linarith only[E]⟩
lemma diag (x y z:HH n) (h:inner O x y=0) (k:inner O x z=0)
 (e:U (y-x-z)=y-x-z):quad (1-U) x=inner O x (U z)-inner O x (U y):=by
 have E:=congrArg (fun b=> inner O x b) e
 rw[map_sub,map_sub,isr,isr,isr,isr,h,k]at E
 simp only[quad,sub_apply,one_apply_eq_self,isr]
 linarith only[E]
lemma nope (u:Acts a w U) (N:Idx U)
 (D:inner O A B=0) (D':inner O A C=0) (D'':inner O B C=0)
 (e:U (B-A-C)=B-A-C)
 (X:inner O A (U C)< inner O A (U B))
 (Y:(inner O A (U C)-inner O A (U B))*(inner O A (U C)-inner O B (U C))>
   (-inner O A (U C))^2):False:=by
 let L:Op n:=1-U
 have S:L.toLinearMap.IsSymmetric:=LinearMap.IsSymmetric.id.sub u.sym
 have t:inner O A (L C)= -inner O A (U C):=by simp[L,isr,D']
 have qA:=diag A B C D D' e
 have qC:=diag (U:=U) C B A ((iComm B C).trans D'') ((iComm A C).trans D')
  (by rw[sub_right_comm B C A,e])
 rw[symmetric u.sym C A,symmetric u.sym C B]at qC
 have w:=Sp.disc (L:=L) S N (qA.trans_lt (sub_neg.mpr X)) C
 change quad (1-U) A*quad (1-U) C≤ inner O A (L C)^2 at w
 rw[qA,qC,t]at w
 exact Y.not_ge w
lemma reject (D0:Angular n) (h:Cover (N:=n) a w) (u:Acts a w U) (N:Idx U) (odd:Odd a w U)
 (P:0<l) (R:l<r) (I:Ringed 0 l A) (F:Ringed l r B) (G:Outside r C)
 (D:inner O A B=0) (D':inner O A C=0) (D'':inner O B C=0)
 (e:U (B-A-C)=B-A-C):False:=by
 have E:0=inner O B (U (B-A-C))-inner O B (B-A-C):=by rw[e,sub_self]
 rw[map_sub,map_sub,isr,isr,isr,isr,symmetric u.sym B A,iComm A B,D,D'']at E
 obtain ⟨V,Z⟩:=out D0 h u P R I F G
 obtain ⟨X,Y⟩:=ordered (sposit h I) (sposit h F) (yp h P F) V (lower D0 h u P I F) Z
   (by linarith only[E,odd P R F])
 exact nope u N D D' D'' e X Y
lemma mix {s:Set (Vec n)} (P:¬OneN f) (m:∀ᵐ x∂dv,x∈s):
 ∃x∈s,∃y∈s,‖x‖<‖y‖∧f.val x<0∧0<f.val y:=by
 by_contra e
 exact P ⟨s,m,fun x X y Y b c g=>e ⟨x,X,y,Y,b,c,g⟩⟩
lemma cut [NeZero n] (F:Few f) (D:¬OneN f) (N:¬OneN (-f)):
 ∃l r:O,0<l∧l<r∧∀ᵐ x∂dv,0<‖x‖∧‖x‖≠l∧‖x‖≠r∧
   (0<f.val x→l<‖x‖∧‖x‖<r)∧(l<‖x‖→‖x‖<r→0≤f.val x):=by
 obtain ⟨S,s,G⟩:=F
 let Z:={x:Vec n|x∈S∧0<‖x‖∧(-f).val x= -f.val x}
 have h:∀ᵐ x∂dv,x∈Z:=by
  filter_upwards[s,dv.ae_ne (0:Vec n),Lp.coeFn_neg f.val]with x X Y W
  exact ⟨X,npi.mpr Y,W⟩
 obtain ⟨x,X,y,Y,b,g,j⟩:=mix D h
 obtain ⟨u,U,v,W,d,e,i⟩:=mix N h
 rw[U.2.2,neg_lt_zero]at e
 rw[W.2.2,neg_pos]at i
 let P:=(fun x:Vec n=>‖x‖) '' {x|x∈S∧0<f.val x}
 have p:P.Nonempty:=⟨_,y,⟨Y.1,j⟩,rfl⟩
 have bot:‖x‖≤ sInf P:=by
  apply le_csInf p
  rintro _ ⟨a,⟨m,n⟩,rfl⟩
  exact lngt fun L=>G a m x X.1 y Y.1 L b n g j
 have upper:BddAbove P:=by
  refine ⟨‖v‖,?_⟩
  rintro _ ⟨a,⟨m,n⟩,rfl⟩
  exact lngt fun L=>G u U.1 v W.1 a m d L e i n
 have low:BddBelow P:=by
  refine ⟨0,?_⟩
  rintro _ ⟨a,_,rfl⟩
  exact nN _
 have ne (b:O):∀ᵐ x:Vec n∂dv,‖x‖≠b:=ae_iff.mpr
   (by simpa only[not_not,Metric.mem_sphere,dZ,Metric.sphere]using Measure.addHaar_sphere dv (0:Vec n) b)
 let Z':={x:Vec n|x∈Z∧‖x‖≠sInf P∧‖x‖≠sSup P}
 have z:∀ᵐ x∂dv,x∈Z':=h.and ((ne _).and (ne _))
 have spd (x:Vec n) (X:x∈Z') (f':0<f.val x):sInf P<‖x‖∧‖x‖< sSup P:=by
  have L:‖x‖∈P:=⟨x,⟨X.1.1,f'⟩,rfl⟩
  exact ⟨lene (csInf_le low L) X.2.1.symm,lene (le_csSup upper L) X.2.2⟩
 obtain ⟨_,_,a,A,_,_,B⟩:=mix D z
 have J:=spd a A B
 refine ⟨_,_,X.2.1.trans_le bot,J.1.trans J.2,?_⟩
 filter_upwards[z]with q Q
 refine ⟨Q.1.2.1,Q.2.1,Q.2.2,spd q Q,fun a b=>lngt fun k=>?_⟩
 obtain ⟨_,⟨m,⟨M,H⟩,rfl⟩,L⟩:=exists_lt_of_csInf_lt p a
 obtain ⟨_,⟨n,⟨N,Y⟩,rfl⟩,R⟩:=exists_lt_of_lt_csSup p b
 exact G m M q Q.1.1 n N L R H k Y
open scoped Classical in
lemma piece (f:HH n) {s:Set O} (h:MeasurableSet s):
 ∃g:HH n,∀ᵐ x∂dv,g.val x=if ‖x‖∈s then f.val x else 0:=by
 obtain ⟨g,G⟩:=Eig.mul (b:=s.indicator (fun _=>1))
  ((mconst.indicator h).comp measurable_norm) (C:=1)
  (by intro x;by_cases E:‖x‖∈s<;> simp[E]) f
 refine ⟨g,?_⟩
 filter_upwards[G]with x X
 by_cases E:‖x‖∈s<;> simp[X,E]
lemma orth (i:∀ᵐ x∂dv,A.val x*B.val x=0):inner O A B=0:=by
 change inner O A.val B.val=0
 simp only[ip2,ia]
 exact (ic i).trans (integral_zero ..)
lemma onull (F:A=0):∀ᵐ x∂dv,A.val x=0:=by subst A;exact Lp.coeFn_zero ..
lemma mixP {g:Vec n→Prop} (p:¬OneN f) (m:∀ᵐ x∂dv,g x):
 ∃x,g x∧∃y,g y∧‖x‖<‖y‖∧f.val x<0∧0<f.val y:=
 mix (s:=Set.ofPred g) p m
lemma tri [NeZero n] (F:Few f) (D:¬OneN f) (N:¬OneN (-f)):
 ∃l r:O,∃A B C:HH n,0<l∧l<r∧Ringed 0 l A∧Ringed l r B∧Outside r C∧
  inner O A B=0∧inner O A C=0∧inner O B C=0∧B-A-C=f:=by
 obtain ⟨l,r,P,R,J⟩:=cut F D N
 obtain ⟨A,U⟩:=piece (-f) (measurableSet_Iio (a:=l))
 obtain ⟨B,V'⟩:=piece f (measurableSet_Ioo (a:=l) (b:=r))
 obtain ⟨C,W⟩:=piece (-f) (measurableSet_Ioi (a:=r))
 let S:={x:Vec n|0<‖x‖∧‖x‖≠l∧‖x‖≠r∧
   (0<f.val x→l<‖x‖∧‖x‖<r)∧(l<‖x‖→‖x‖<r→0≤f.val x)}
 have h:∀ᵐ x∂dv,x∈S:=J
 have T:∀ᵐ x∂dv,(-f).val x= -f.val x:=Lp.coeFn_neg f.val
 simp only[mem_Iio,mem_Ioi,mem_Ioo]at U W V'
 have X:A≠0∧B≠0:=by
  constructor
  swap
  · intro a
    obtain ⟨x,_,y,⟨m,n,o⟩,_,_,q⟩:=mixP D (h.and (V'.and (onull a)))
    rw[n,ite_eq_left (m.2.2.2.1 q)]at o
    exact q.ne' o
  intro a
  obtain ⟨x,⟨X,n,g,k⟩,y,⟨Y,_⟩,b,e,q⟩:=mixP D (h.and (U.and (T.and (onull a))))
  have xl:‖x‖<l:=lng fun j=>e.not_ge (X.2.2.2.2 (lene j X.2.1.symm) (b.trans (Y.2.2.2.1 q).2))
  rw[n,ite_eq_left xl,g,neg_eq_zero]at k
  exact e.ne k
 have Z:C≠0:=by
  intro a
  obtain ⟨x,⟨X,_,g,_⟩,y,⟨Y,n,p,k⟩,b,e,q⟩:=mixP N (h.and (W.and (T.and (onull a))))
  rw[g,neg_lt_zero]at e
  have ry:r<‖y‖:=lng fun j=>q.not_ge (p.trans_le (neg_nonpos.mpr
    (Y.2.2.2.2 ((X.2.2.2.1 e).1.trans b) (lene j Y.2.2.1))))
  rw[n,ite_eq_left ry]at k
  exact q.ne' k
 refine ⟨l,r,A,B,C,P,R,⟨X.1,?_⟩,⟨X.2,?_⟩,⟨Z,?_⟩,orth ?_,orth ?_,orth ?_,Subtype.ext (Lp.ext ?_)⟩
 · filter_upwards[J,U,T]with x X Y E
   rw[Y,E];split
   · rename_i l';exact ⟨neg_nonneg.mpr (lngt fun q=>l'.not_ge (X.2.2.2.1 q).1.le),fun _=>⟨X.1,l'⟩⟩
   simp
 · filter_upwards[J,V']with x X Y
   rw[Y];split
   · rename_i b;exact ⟨X.2.2.2.2 b.1 b.2,fun _=>b⟩
   simp
 · filter_upwards[J,W,T]with x X Y E
   rw[Y,E];split
   · rename_i l';exact ⟨neg_nonneg.mpr (lngt fun q=>l'.not_ge (X.2.2.2.1 q).2.le),fun _=>l'⟩
   simp
 · filter_upwards[U,V']with x X Y
   rw[X,Y];split_ifs<;>first | simp only[mZ,zm] | linarith
 · filter_upwards[U,W]with x X Y
   rw[X,Y];split_ifs<;>first | simp only[mZ,zm] | linarith
 · filter_upwards[V',W]with x X Y
   rw[X,Y];split_ifs<;>first | simp only[mZ,zm] | linarith
 filter_upwards[U,V',W,T,J,Lp.coeFn_sub (B-A).val C.val,Lp.coeFn_sub B.val A.val]
  with x X Y Z E K G H
 change ((B-A).val-C.val) x=_
 rw[G,psb]
 change (B.val-A.val) x-C.val x=_
 rw[H,psb,X,Y,Z,E]
 rcases lt_or_gt_of_ne K.2.1 with L|L
 · simp[L,L.not_gt,(L.trans R).not_gt]
 rcases lt_or_gt_of_ne K.2.2.1 with M|M
 · simp[L.not_gt,L,M,M.not_gt]
 simp[L.not_gt,M,M.not_gt]

theorem few_one [NeZero n] (D0:Angular n) (h:Cover (N:=n) a w) (u:Acts a w U) (N:Idx U)
 (odd:Odd a w U) (F:Few f) (e:U f=f):OneN f∨OneN (-f):=by
 by_contra! E
 obtain ⟨_,_,A,B,C,P,R,I,J,G,X,Y,Z,D⟩:=tri F E.1 E.2
 exact reject D0 h u N odd P R I J G X Y Z (by rw[D,e])

theorem three {n:ℕ} (A:Angular n):Three n:=by
 intro a w U f h u N o F e
 have nz:NeZero n:=⟨Nat.ne_of_gt (N37Spec.hn h)⟩
 exact few_one A h u N o F e
lemma strictInt {i j:Vec n→O} (I:Ig i dv) (J:Ig j dv)
 (nz:f≠0) (h:∀ᵐ x∂dv,i x≤j x∧(f.val x≠0→i x<j x)):
 (∫x,i x)<∫x,j x:=by
 refine (iMA I J (h.mono fun _ u=>u.1)).lt_of_ne fun e=>nz (Eig.zero ?_)
 have nj:∀ᵐ x∂dv,0≤j x-i x:=h.mono fun _ u=> snn0 u.1
 have z:(∫x,j x-i x)=0:=by rw[isub J I,e,sub_self]
 filter_upwards[h,(iEq nj (J.sub I)).mp z]with x u v
 exact by_contradiction fun H=>(u.2 H).ne (sub_eq_zero.mp v).symm
lemma strictRow (A:Angular n) (h:Cover (N:=n) a w) (P:0<l)
 (F:Ringed l r f) (x:Vec n) (X:0<‖x‖) (p:0< src w f x)
 (hi:Ig (fun y=>J a w f (x,y)*(1-cs x y)) dv):
 (∫y,J a w f (x,y)*(1-cs x y))< src w f x*Y a w f:=by
 have nz:NeZero n:=⟨Nat.ne_of_gt (N37Spec.hn h)⟩
 let k:=fun y:Vec n=>rK n a (x-y)*(1-cs x y)
 have e:(fun y=>J a w f (x,y)*(1-cs x y))=(fun y=> src w f x*(k y*src w f y)):=by
  funext y
  simp only[J,k]
  ring
 rw[e]at hi ⊢
 rw[imul]
 apply tL _ p
 have ik:Ig (fun y=>k y*src w f y) dv:=by
  simpa only[←mA,im p.ne',om]using hi.const_mul (src w f x)⁻¹
 obtain ⟨ai,ae⟩:=averaged (N37Spec.hn h) k w f ik
 rw[←ae]
 refine strictInt ai (yi h P F) F.1 ?_
 have ne:∀ᵐ y:Vec n∂dv,‖y‖≠‖x‖:=ae_iff.mpr
   (by simpa only[not_not,Metric.mem_sphere,dZ,Metric.sphere]using Measure.addHaar_sphere dv (0:Vec n) ‖x‖)
 filter_upwards[F.2,ne]with y u v
 by_cases b:f.val y=0
 · simp[src,b]
 have t:=A.gap h x y X (P.trans (u.2 b).1) v.symm
 have d:=tR t (mP (root h y) (lene u.1 (Ne.symm b)))
 exact ⟨d.le,fun _=>d⟩

theorem gap (A:Angular n) (B:OddBound n):Gap n:=by
 intro d t z U S h u l r f P R F
 obtain ⟨ji,je,ci,ce⟩:=B S h u P R F
 let w:=d.wr t z
 let j:=J d.a w f
 let L:=fun p:Vec n×Vec n=>j p*(1-cs p.1 p.2)
 have hi:Ig L (dv.prod dv):=by
  simp only[L,mul_sub,mO]
  exact ji.sub ci
 have hl:(∫p,L p∂(dv.prod dv))=inner O f (U f)-(∫p,j p*cs p.1 p.2∂(dv.prod dv)):=by
  simp only[L,mul_sub,mO,j,w]
  rw[isub ji ci,je]
 apply lelt (sub_le_sub_left ce _)
 rw[←hl,iProd _ hi,M,←imc]
 refine strictInt hi.integral_prod_left ((si h F).mul_const _) F.1 ?_
 filter_upwards[hi.prod_right_ae,F.2]with x I X
 by_cases b:f.val x=0
 · simp[L,j,J,src,b]
 have p:=mP (root h x) (lene X.1 (Ne.symm b))
 have q:=strictRow A h P F x (P.trans (X.2 b).1) p I
 exact ⟨q.le,fun _=>q⟩

namespace FirstMode
open HalfspacePolarization PolarizationOrbit
variable {d:Track n} {t:T} {z:E} {e x y:Vec n}
lemma weighted_product {u v a b L:O} (p:0<L) (U:u≤L*a) (V:v≤L*b) (k x y:O):
 |k*(√u*x)*(√v*y)|≤L*|√a*k*√b*x*y|:=by
 have H:=mulLE (sqle U) (sqle V)
   (sqrtNN _) (sqrtNN _)
 rw[Real.sqrt_mul p.le,Real.sqrt_mul p.le,mul_mul_mul_comm,Real.mul_self_sqrt p.le]at H
 rw[show k*(√u*x)*(√v*y)=√u*√v*(k*x*y) by ring,
    show √a*k*√b*x*y=√a*√b*(k*x*y) by ring,abm,abm (√a*√b),
    abs0 (by positivity:0≤√u*√v),abs0 (by positivity:0≤√a*√b),←mA L]
 exact mR H (absN _)
lemma jm (h:Cover (N:=n) a w) (f:HH n):Measurable (J a w f):=by
 have K:Measurable (fun p:X n×X n=>rK n a (p.1-p.2)):=
   (rieszKernel_measurable n a).comp (mfst.sub msnd)
 exact (K.mul ((sm h f).comp mfst)).mul ((sm h f).comp msnd)
lemma ji (h:Cover (N:=n) a w) (f:HH n):Ig (J a w f) (dv.prod dv):=by
 obtain ⟨c,L,hc,p,q⟩:=h.major
 obtain ⟨S,E,_⟩:=N11.C11.make hc
 refine ((S.bilinear f.val f.val).norm.const_mul L).mono' (jm h f).aestronglyMeasurable ?_
 filter_upwards with v
 rcases v with⟨x,y⟩
 change ‖rK n a (x-y)*src w f x*src w f y‖≤L*‖S.A x y*f.val x*f.val y‖
 rw[E,nabs,nabs]
 exact weighted_product p (q x) (q y) (rK n a (x-y)) (f.val x) (f.val y)
lemma total (h:Cover (N:=n) a w) (u:Acts a w U) (f:HH n):
 (∫p,J a w f p∂dv.prod dv)=inner O f (U f):=by
 change _=inner O f.val (U f).val
 rw[iProd _ (ji h f),ip2]
 apply ic
 filter_upwards[u.act f]with x X
 rw[ia,X]
 simp only[mA]
 rw[mLC,←imul,←imul]
 apply ic
 filter_upwards with y
 simp only[J,src]
 ring
def proj (e x:X n):=inner O e x/‖x‖
lemma pm (e:X n):Measurable (proj e):=
 (cct.inner continuous_id).measurable.div measurable_norm
lemma pb (he:‖e‖=1) (x:X n):|proj e x|≤1:=by
 by_cases X:x=0
 · simp[proj,X]
 rw[proj,abs_div,abs0 (nN _),divLE (npi.mpr X),om]
 simpa only[nabs,he,om]using norm_inner_le_norm (𝕜:=O) e x
def mode (a:O) (w:O→O) (f:HH n) (e:X n) (p:X n×X n):=
 J a w f p*(proj e p.1*proj e p.2)
def testSq (f:HH n) (e x:X n):=proj e x^2*f.val x^2
lemma modeInt (h:Cover (N:=n) a w) (f:HH n) (he:‖e‖=1):
 Ig (mode a w f e) (dv.prod dv):=by
 refine (ji h f).mul_bdd (((pm e).comp mfst).mul
   ((pm e).comp msnd)).aestronglyMeasurable (c:=1) ?_
 filter_upwards with p
 rw[nabs,abm]
 exact (mul_le_of_le_one_right (absN _) (pb he _)).trans (pb he _)
lemma testInt (f:HH n) (he:‖e‖=1):Ig (testSq f e) dv:=by
 refine (lpm f.val).integrable_sq.mono'
   (((pm e).pow_const (2:ℕ)).aestronglyMeasurable.mul (lpm f.val).integrable_sq.aestronglyMeasurable) ?_
 filter_upwards with x
 rw[testSq,n0 (by positivity)]
 apply mul_le_of_le_one_left (sN _)
 simpa only[sq_abs,one_pow]using powL (absN _) (pb he x) 2
def flip (e:X n):=reflection e 0
lemma fnorm (e x:X n):‖flip e x‖=‖x‖:=by simp[flip,reflection]
def raw (a:O) (e x y:X n):=rK n a (x-y)-rK n a (flip e x-y)
def ker (a:O) (e x y:X n):=|raw a e x y|/2
def dif (g:X n→O) (e v x:X n):=g (x-v)-g (flip e x-v)
lemma kerM (a:O) (e:X n):Measurable (fun p:X n×X n=>ker a e p.1 p.2):=by
 have k:=rieszKernel_measurable n a
 exact ((k.comp (mfst.sub msnd)).sub
  (k.comp (((reflection_continuous e 0).measurable.comp mfst).sub
   msnd))).abs.div_const _
lemma kerN (a:O) (e x y:X n):0≤ker a e x y:=div_nonneg (absN _) two_pos.le
lemma kerS (a:O) (e x y:X n):ker a e x y=ker a e y x:=by
 rw[ker,ker,raw,raw,flip,kernel_reflection_left,←neg_sub y x,rieszKernel_neg,
   ←neg_sub (reflection e 0 y) x,rieszKernel_neg]
lemma raw_flip (a:O) (e x y:X n):raw a e x (flip e y)= -raw a e x y:=by
 unfold raw flip
 rw[kernel_reflection_both,kernel_reflection_left,neg_sub]
lemma gap (he:‖e‖=1) (x y:X n):
 ‖flip e x-y‖^2-‖x-y‖^2=4*(inner O e x*inner O e y):=by
 rw[norm_sub_rev,norm_sub_rev x y,flip,cross_distance_sq_gap he]
 ring
lemma forward (he:‖e‖=1) (p:0< inner O e x*inner O e y):‖x-y‖<‖flip e x-y‖:=by
 rw[←sq_lt_sq₀ (nN _) (nN _),←sub_pos,gap he]
 exact mP (by norm_num) p
lemma backward (he:‖e‖=1) (p:inner O e x*inner O e y<0):‖flip e x-y‖<‖x-y‖:=by
 rw[←sq_lt_sq₀ (nN _) (nN _),←sub_neg,gap he]
 exact mG (by norm_num) p
lemma height (he:‖e‖=1) {g:X n→O} (D:down g) (X:inner O e x≠0)
 (Y:0< inner O e y):0< inner O e x*dif g e y x:=by
 rcases X.lt_or_gt with p|p
 · exact mul_pos_of_neg_of_neg p (sub_neg.mpr (D _ _ (backward he (mul_neg_of_neg_of_pos p Y))))
 exact mP p (sp (D _ _ (forward he (mP p Y))))
lemma key (h:Cover (N:=n) a w) (he:‖e‖=1) (X:inner O e x≠0) (Y:inner O e y≠0)
 (P:x-y≠0) (Q:flip e x-y≠0):0< inner O e x*inner O e y*raw a e x y:=by
 have D {x y:Vec n} (u:x≠0) (v:‖x‖<‖y‖):rK n a y<rK n a x:=by
  rw[rKe (k1 h)]
  exact tL (Real.rpow_lt_rpow_of_neg (npi.mpr u) v (sub_neg.mpr (k1 h)))
   (rCp (ap h) (k1 h))
 rcases (mul_ne_zero X Y).lt_or_gt with p|p
 · exact mul_pos_of_neg_of_neg p (sub_neg.mpr (D Q (backward he p)))
 exact mP p (sp (D P (forward he p)))
lemma row (S:d.Sol t z) (e x v:X n):
 Ig (fun y=>raw d.a e x y*dif (d.ρ t z) e v y) dv∧
 (∫y,raw d.a e x y*dif (d.ρ t z) e v y)=2*dif (d.V z) e v x:=by
 have H (u:X n):Ig (fun y=>rK n d.a (u-y)*d.ρ t z (y-v)) dv∧
    (∫y,rK n d.a (u-y)*d.ρ t z (y-v))=d.V z (u-v):=by
  let g:=fun y=>rK n d.a (u-v-y)*d.ρ t z y
  have E:(fun y=>rK n d.a (u-y)*d.ρ t z (y-v))=fun y=>g (y-v):=by
   funext y;unfold g;rw[sub_sub_sub_cancel_right]
  rw[E,integral_sub_right_eq_self]
  exact ⟨(d.rr t z _).comp_sub_right _,congrFun S.2.1 _⟩
 let G (y:X n):=raw d.a e x y*d.ρ t z (y-v)
 have A:Ig G dv∧(∫y,G y)=dif (d.V z) e v x:=by
  simp only[G,raw,dif,sMul]
  exact ⟨(H x).1.sub (H _).1,by rw[isub (H x).1 (H _).1,(H x).2,(H _).2]⟩
 have E:(fun y=>raw d.a e x y*dif (d.ρ t z) e v y)=G+G∘flip e:=by
  funext y
  simp only[pad,fcd,G,dif,raw_flip]
  ring
 have m:=reflection_measurePreserving e 0
 have i:Ig (G∘flip e) dv:=m.integrable_comp_of_integrable A.1
 have c:(∫y,(G∘flip e) y)=∫y,G y:=m.integral_comp (reflection_measurableEmbedding e 0) G
 rw[E]
 exact ⟨A.1.add i,by rw[integral_add' A.1 i,c,A.2,two_mul]⟩
lemma absRow (S:d.Sol t z) (h:Cover (N:=n) d.a (d.wr t z))
 (he:‖e‖=1) {v:X n} (Y:0< inner O e v) (P:inner O e x≠0):
 Ig (fun y=>ker d.a e x y*|dif (d.ρ t z) e v y|) dv∧
 (∫y,ker d.a e x y*|dif (d.ρ t z) e v y|)≤|dif (d.V z) e v x|:=by
 let:Nonempty (Fin n):=⟨⟨0,d.hn⟩⟩
 let G y:=raw d.a e x y*dif (d.ρ t z) e v y
 obtain ⟨i,A⟩:=row S e x v
 have j:∀ᵐ y∂dv,|inner O e x| *|G y|=inner O e x*G y:=by
  filter_upwards[ReflectionMass.ae_height_ne he 0,dv.ae_ne x,dv.ae_ne (flip e x)]with y L M N
  rw[←abm]
  apply abs0
  apply nonneg_of_mul_nonneg_left _ (sq_pos_of_ne_zero L)
  exact (mN (key h he P L (sNe.mpr M.symm) (sNe.mpr N.symm)).le
    (height he (d.anti S) L Y).le).trans_eq (by unfold G;ring)
 have b:=ic j
 rw[imul,imul]at b
 have u:(∫y,|G y|)≤|2*dif (d.V z) e v x|:=by
  apply le_of_mul_le_mul_left _ (abs_pos.mpr P)
  rw[b,←abm,←A]
  exact las _
 have E:(fun y=>ker d.a e x y*|dif (d.ρ t z) e v y|)=fun y=>|G y|/2:=by
  funext y
  rw[ker,div_mul_eq_mul_div,←abm]
 rw[E]
 refine ⟨i.abs.div_const _,?_⟩
 rw[integral_div,divLE two_pos]
 rw[abm,absP two_pos,mC]at u
 exact u
lemma secant (h:Cover (N:=n) d.a (d.wr t z)) (he:‖e‖=1) {ε:O} (P:0<ε) (R:O):
 ∃v:X n,0< inner O e v∧∀x:X n,‖x‖≤R→
  d.W t z x*|dif (d.V z) e v x|≤(1+ε)*|dif (d.ρ t z) e v x|:=by
 let u (i:ℕ):X n:=(1/((i:O)+1))•e
 have Z:Td u atTop (𝓝 0):=by
  simpa[u]using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=O)).smul_const e
 have p (i:ℕ):0< inner O e (u i):=by unfold u;rw[imr,risq,he];positivity
 suffices ∃i:ℕ,∀x:X n,‖x‖≤R→∀c∈uIcc (d.V z (flip e x-u i)) (d.V z (x-u i)),
   d.W t z x≤(1+ε)*d.B t c by
  obtain ⟨i,H⟩:=this
  refine ⟨u i,p i,fun x X=>?_⟩
  obtain ⟨c,C,E⟩:=d.bridge t (d.V z (x-u i)) (d.V z (flip e x-u i))
  unfold dif Track.ρ
  rw[E,abm,abs0 (d.Bnn ..),←mA]
  exact mR (H x X c C) (absN _)
 by_contra! K
 choose x X c C E using K
 obtain ⟨y,_,τ,Q,Y⟩:=(isCompact_closedBall (0:Vec n) R).tendsto_subseq
  (x:=x) fun i=>by rw[Metric.mem_closedBall,dZ];exact X i
 have u0:=Z.comp Q.tendsto_atTop
 have Y':Td (fun i=>flip e (x (τ i))) atTop (𝓝 (flip e y)):=
  ((reflection_continuous e 0).tendsto _).comp Y
 have A:=((d.Vc z).tendsto _).comp (Y'.sub u0)
 have B:=((d.Vc z).tendsto _).comp (Y.sub u0)
 rw[sZ,show d.V z (flip e y)=d.V z y by rw[D.V,fnorm];rfl]at A
 rw[sZ]at B
 have q:Td (c∘τ) atTop (𝓝 (d.V z y)):=
  (A.uIcc B).of_smallSets (evf fun i=>C (τ i))
 have L:=tot ((d.Bc.tendsto (t,d.V z y)).comp
   (tc.prodMk_nhds q) |>.const_mul (1+ε))
    (((d.Wc t z).tendsto y).comp Y)
    (evf fun i=>(E (τ i)).le)
 change (1+ε)*d.W t z y≤d.W t z y at L
 exact (tR (lt_add_of_pos_right 1 P)
   (show 0<d.W t z y from h.pos _ (nN y))).not_ge (by rwa[om])

structure Trial (a:O) (w:O→O) (e:X n) (r ε:O) (g:X n→O):Prop where
 meas:Measurable g
 nn:∀x,0≤g x
 rows:∀ᵐ x∂dv,0<g x∧Ig (fun y=>ker a e x y*g y) dv∧
   (‖x‖≤r→w ‖x‖*(∫y,ker a e x y*g y)≤(1+ε)*g x)
lemma trial (S:d.Sol t z) (h:Cover (N:=n) d.a (d.wr t z))
 (he:‖e‖=1) {ε:O} (P:0<ε) (R:O):
 ∃g,Trial d.a (d.wr t z) e R ε g:=by
 obtain ⟨v,V',J⟩:=secant h he P R
 let g:=fun x=>|dif (d.ρ t z) e v x|
 have m:Measurable g:=((d.rc t z).measurable.comp (measurable_id.sub mconst) |>.sub
  ((d.rc t z).measurable.comp ((reflection_continuous e 0).measurable.sub mconst))).abs
 refine ⟨g,m,fun x=>absN _,?_⟩
 filter_upwards[ReflectionMass.ae_height_ne he 0]with x X
 obtain ⟨a,b⟩:=absRow S h he V' X
 refine ⟨abs_pos.mpr ((mul_ne_zero_iff.mp (height he (d.anti S) X V').ne').2),a,?_⟩
 exact fun Y=>(mL b (h.pos _ (nN x)).le).trans (J x Y)
variable {ε:O} {g:X n→O}
def srcMode (w:O→O) (f:HH n) (e x:X n):=src w f x*proj e x
def G (a:O) (w:O→O) (f:HH n) (e:X n) (g:X n→O) (p:X n×X n):=
 (srcMode w f e p.1)^2/g p.1*(ker a e p.1 p.2*g p.2)
lemma gn (j:Trial a w e r ε g) (f:HH n) (p:X n×X n):0≤G a w f e g p:=
 mN (div_nonneg (sN _) (j.nn _)) (mN (kerN ..) (j.nn _))
lemma schur (h:Cover (N:=n) a w) (he:‖e‖=1) (F:Ringed l r f) (j:Trial a w e r ε g):
 Ig (G a w f e g) (dv.prod dv)∧
 (∫p,G a w f e g p∂dv.prod dv)≤(1+ε)*∫x,testSq f e x:=by
 have m:Measurable (G a w f e g):=(((((sm h f).mul (pm e)).pow_const 2).div j.meas).comp
  mfst).mul ((kerM a e).mul (j.meas.comp msnd))
 have H:∀ᵐ x∂dv,(∫y,G a w f e g (x,y))≤(1+ε)*testSq f e x:=by
  filter_upwards[F.2,j.rows]with x X Z
  simp only[G,imul,srcMode,src,mul_pow,sqt (h.pos _ (nN x)).le,testSq]
  by_cases a:f.val x=0
  · simp[a]
  have K:=mR (Z.2.2 (X.2 a).2.le) (mN (sN (f.val x)) (sN (proj e x)))
  have p:=Z.1
  field_simp
  linarith only[K]
 have B:=(testInt f he).const_mul (1+ε)
 have i:Ig (G a w f e g) (dv.prod dv):=by
  apply (integrable_prod_iff m.aestronglyMeasurable).mpr
  refine ⟨j.rows.mono fun x J=>J.2.1.const_mul ((srcMode w f e x)^2/g x),?_⟩
  simp only[n0 (gn j f _)]
  apply B.mono' ((StronglyMeasurable.integral_prod_right (f:=fun x y=>G a w f e g (x,y))
   m.stronglyMeasurable).aestronglyMeasurable)
  filter_upwards[H]with x X
  rwa[n0 (iN fun y=>gn j f (x,y))]
 refine ⟨i,?_⟩
 rw[iProd _ i,←imul]
 exact iMA i.integral_prod_left B H
lemma reflectMode (w:O→O) (f:HH n) (he:‖e‖=1):
 ∀ᵐ y∂dv,srcMode w f e (flip e y)= -srcMode w f e y:=by
 obtain ⟨u,hu⟩:=f.property
 filter_upwards[hu,(reflection_measurePreserving e 0).quasiMeasurePreserving.ae hu]with y Y Z
 change f.val (flip e y)=u ‖flip e y‖ at Z
 simp only[srcMode,src,proj,Z,Y,fnorm]
 rw[flip,reflection_height he]
 ring
lemma twins {u v X Y k:O} (p:0<u) (q:0<v):
 k*X*Y≤X^2/u*(|k|/2*v)+Y^2/v*(|k|/2*u):=by
 apply ltr (las _)
 rw[abm,abm]
 have H:=mN (absN k) (sN (|X| *v-|Y| *u))
 rw[sub_sq,mul_pow,mul_pow,sq_abs,sq_abs]at H
 field_simp
 linarith only[H]
lemma modeEq (a:O) (w:O→O) (f:HH n) (e x y:X n):
 mode a w f e (x,y)=rK n a (x-y)*srcMode w f e x*srcMode w f e y:=by
 simp only[mode,J,srcMode]
 ring
lemma major (j:Trial a w e r ε g) (he:‖e‖=1) (f:HH n):
 ∀ᵐ x∂dv,∀ᵐ y∂dv,
 mode a w f e (x,y)+mode a w f e (x,flip e y)≤G a w f e g (x,y)+G a w f e g (y,x):=by
 filter_upwards[j.rows]with x X
 filter_upwards[j.rows,reflectMode w f he]with y Y E
 have m:rK n a (x-flip e y)=rK n a (flip e x-y):=(kernel_reflection_left _ _ _ _ _).symm
 rw[modeEq,modeEq,E,m,mul_neg,←sub_eq_add_neg,←sMul,←sMul]
 simp only[G,kerS a e y x]
 exact twins (X:=srcMode w f e x) (Y:=srcMode w f e y) (k:=raw a e x y) X.1 Y.1
lemma fixed (h:Cover (N:=n) a w) (he:‖e‖=1) (F:Ringed l r f) {ε:O} {g:X n→O}
 (j:Trial a w e r ε g):
 (∫p,mode a w f e p∂dv.prod dv)≤(1+ε)*∫x,testSq f e x:=by
 obtain ⟨i,H⟩:=schur h he F j
 let u:=mode a w f e
 let v:=G a w f e g
 let R:=Prod.map (id:X n→X n) (flip e)
 have mp:MeasurePreserving R (dv.prod dv) (dv.prod dv):=
   (MeasurePreserving.id dv).prod (reflection_measurePreserving e 0)
 have emb:MeasurableEmbedding R:=
   MeasurableEmbedding.id.prodMap (reflection_measurableEmbedding e 0)
 have U:Ig u (dv.prod dv):=modeInt h f he
 have B:Ig (u∘R) (dv.prod dv):=mp.integrable_comp_of_integrable U
 have P:Ig (u+u∘R) (dv.prod dv):=U.add B
 have Q:Ig (v+v∘Prod.swap) (dv.prod dv):=i.add i.swap
 have Z:(∫p,(u+u∘R) p∂dv.prod dv)≤∫p,(v+v∘Prod.swap) p∂dv.prod dv:=by
  rw[iProd _ P,iProd _ Q]
  apply iMA P.integral_prod_left Q.integral_prod_left
  filter_upwards[P.prod_right_ae,Q.prod_right_ae,major j he f]with x A D E
  exact iMA A D E
 have sw:(∫p,(v∘Prod.swap) p∂dv.prod dv)=∫p,v p∂dv.prod dv:=
   (iProd _ i.swap).trans (integral_prod_symm _ i).symm
 have m:(∫p,(u∘R) p∂dv.prod dv)=∫p,u p∂dv.prod dv:=mp.integral_comp emb u
 rw[integral_add' U B,m,integral_add' i i.swap,sw]at Z
 apply ltr _ H
 change (∫p,u p∂dv.prod dv)≤∫p,v p∂dv.prod dv
 linarith only[Z]
lemma along (S:d.Sol t z) (h:Cover (N:=n) d.a (d.wr t z)) (he:‖e‖=1) (F:Ringed l r f):
 (∫p,mode d.a (d.wr t z) f e p∂dv.prod dv)≤∫x,testSq f e x:=by
 have L:Td (fun ε:O=>(1+ε)*∫x,testSq f e x) (𝓝[>] 0) (𝓝 (∫x,testSq f e x)):=by
  simpa only[aZ,om]using ((tendsto_nhdsWithin_of_tendsto_nhds
    (s:=Ioi 0) (show Td (fun x:O=>x) (𝓝 0) (𝓝 0) from tendsto_id)).const_add 1).mul_const (∫x,testSq f e x)
 apply ge_of_tendsto L
 filter_upwards[self_mem_nhdsWithin]with ε P
 obtain ⟨_,j⟩:=trial S h he (show 0<ε from P) r
 exact fixed h he F j
open ReflectionCenter (axis axis_norm inner_axis)
lemma sumProj (x y:X n):(∑i,proj (axis i) x*proj (axis i) y)=cs x y:=by
 simp only[proj,inner_axis,div_mul_div_comm,←Finset.sum_div]
 simp[cs,PiLp.inner_apply,mC]
lemma sumTest (hn:1≤n) (f:HH n):
 (∑i,∫x,testSq f (axis i) x)=inner O f f:=by
 let:Nonempty (Fin n):=⟨⟨0,hn⟩⟩
 change _=inner O f.val f.val
 rw[←integral_finsetSum _ (fun i _=>testInt f (axis_norm i)),ip2]
 apply ic
 filter_upwards[dv.ae_ne (0:X n)]with x hx
 rw[ia]
 simp only[testSq,sq,←Finset.sum_mul,sumProj,cs,risq]
 rw[div_self (mul_ne_zero (npi.mpr hx).ne' (npi.mpr hx).ne'),om]
lemma sumMode (a:O) (w:O→O) (f:HH n):
 (fun p=>J a w f p*cs p.1 p.2)=fun p=>∑i,mode a w f (axis i) p:=by
 funext p
 simp only[mode,←Finset.mul_sum,sumProj]
end FirstMode
open FirstMode
open ReflectionCenter (axis axis_norm)

theorem oddBound {n:ℕ}:OddBound n:=by
 intro d t z U S h u l r f _ _ F j
 refine ⟨ji h f,total h u f,?_⟩
 unfold j
 rw[sumMode]
 have I (i:Fin n):=modeInt h f (axis_norm i)
 refine ⟨integrable_finsetSum _ (fun i _=>I i),?_⟩
 rw[integral_finsetSum _ (fun i _=>I i),←sumTest d.hn f]
 exact Finset.sum_le_sum fun i _=>along S h (axis_norm i) F

-- Use the existence theorem of TF153 and the competitor conversion of TF049.Defs.

theorem existsRaw {N:ℕ} {a p q:O} (h:Parameters.IsAdmissible ⟨N,a,p,q⟩):
    ∃u,Slide015.rawGround ⟨N,a,p,q⟩ u:=by
  let b:TF153Prior.TfcTf000.Parameters:=⟨N,a,p,q⟩
  have hadm:b.IsAdmissible:=⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
  obtain ⟨u,hu⟩:=TF153Prior.Tf031Proof.Direct057.ground_exists hadm
  have hc' (v:Space N→O):
      Slide015.rawFeasible ⟨N,a,p,q⟩ v↔TF153Prior.TfcTf000.IsPohozaevCompetitor b v:=by
    unfold TF153Prior.TfcTf000.IsPohozaevCompetitor
    rw[TF153Prior.TfcTf000.pohozaev_eq_localEnergy]
    exact ⟨fun h=>⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h=>⟨h.1.1,h.1.2,h.2⟩⟩
  refine ⟨u,(hc' u).mpr hu.isPohozaevCompetitor,hu.isSolution.2.1,hu.isSolution.2.2.2,?_⟩
  intro v hv
  exact hu.minimizes v ((hc' v).mp hv)

theorem sector {N:ℕ} {a p q:O} (h:Parameters.IsAdmissible ⟨N,a,p,q⟩)
    (ha:a< min 2 (N:O)) (hp:p<2):
    (∃u,Slide015.rawGround ⟨N,a,p,q⟩ u)∧
    (∀u v,Slide015.rawGround ⟨N,a,p,q⟩ u→Slide015.rawGround ⟨N,a,p,q⟩ v→
      TranslationEquivalent u v):=by
  refine ⟨existsRaw h,?_⟩
  intro u v U V
  exact R37.finish R37.entry20 R37.path20 R37.mesh20 (N37Spec.join angular oddBound three gap)
    R37.bound20 ha hp (Slide015.raw_to_ground h U) (Slide015.raw_to_ground h V)

theorem interval {N:ℕ} {a:O} (hN:1≤N) (h:0<a) (ha:a< min 2 (N:O)):
    ∃d:O,0<d∧d<1-a/(N:O)∧∀p q:O,2-d<p→p<2→
      2*(N:O)*p/((N:O)+a)<q→
       (∃u,Slide015.rawGround ⟨N,a,p,q⟩ u)∧
       (∀u v,Slide015.rawGround ⟨N,a,p,q⟩ u→Slide015.rawGround ⟨N,a,p,q⟩ v→
         TranslationEquivalent u v):=by
  have n:0<(N:O):=by exact_mod_cast hN
  have h1:0<1-a/(N:O):=sp ((div_lt_one n).mpr (lmi ha).2)
  refine ⟨(1-a/(N:O))/2,half_pos h1,half_lt_self h1,?_⟩
  intro p q p0 p1 q0
  have hv:1+a/(N:O)<p:=by linarith only[h1,p0]
  have hu:((N:O)+a)/(N:O)<p:=by rwa[add_div,div_self n.ne']
  exact sector ⟨hN,h,(lmi ha).2,hu,q0⟩ ha p1
end N37Spec
end
open TfcTf000
theorem Conjectures.Tfc.Tf037 : (by
    classical
    exact
    let target := fun (N : ℕ) (α p q : ℝ) =>
      let X := EuclideanSpace ℝ (Fin N);
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      (∃ u : X → ℝ, ground u) ∧ (∀ u v : X → ℝ, ground u → ground v → ∃ a : X, ∀ᵐ x ∂MeasureTheory.volume, u x = v (x-a));
    ∀ (N : ℕ) (α : ℝ), 2 ≤ N → 1 < α → α < min 2 (N : ℝ) → ∃ d : ℝ, 0 < d ∧ d < 1 - α/(N : ℝ) ∧ ∀ p q : ℝ, 2 - d < p → p < 2 → (2 * (N : ℝ) * p / ((N : ℝ) + α)) < q → target N α p q) := by
  intro target N α hN hα ha
  exact N37Spec.interval (by omega) (zero_lt_one.trans hα) ha
