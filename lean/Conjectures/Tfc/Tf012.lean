import Mathlib
import Conjectures.Tfc.Tf011SmoothTests
import Conjectures.Tfc.Tf023
-- Uses quietsmile's TF023 potential bounds, kamyururi's TF015 profiles and our TF011 radial spectral estimates.
-- The proof continues two radial solutions to the truncated linear endpoint, keeping the Morse index fixed.
noncomputable section
open MeasureTheory Filter Set Topology TfcTf000
open scoped BoundedContinuousFunction RealInnerProductSpace
namespace N12
open N11 (mL mR tL tR mP mN mG mD mA mLC mC mZ zm mO om aZ aP aPN aR sZ lelt lene lng lngt sP sN absN absP abs0 nN minR maxER maxEL maxL divLT dP mdA dm md im smm ms psm psb isr rP rn rle rA sqt n0 nabs ia caa ic imul aa imem mbll lpm lps tof ofn cct csnd tc tU dZ gnh lnh sp snp snn0 ip lmi mbz)
open MeasureTheory renaming volume → dv
open TfcTf000 renaming rieszKernel → rK
alias aL:=le_add_of_nonneg_left
alias divLE:=div_le_iff₀
alias pad:=Pi.add_apply
alias imr:=real_inner_smul_right
alias rleN:=Real.rpow_le_rpow_of_nonpos
alias rNeg:=Real.rpow_neg
alias rM:=Real.rpow_mul
alias rS:=Real.rpow_sub
alias dpow:=Real.hasDerivAt_rpow_const
alias iN:=integral_nonneg
alias inot:=indicator_of_notMem
alias cnm:=continuous_norm
alias evf:=Eventually.of_forall
alias las:=le_abs_self
alias rGE:=Real.rpow_le_rpow_of_exponent_ge
alias rLE:=Real.rpow_le_rpow_of_exponent_le
alias rMu:=Real.mul_rpow
alias ro:=Real.rpow_one
alias rZ:=Real.zero_rpow
alias rcp:=Real.continuous_rpow_const
alias roln:=Real.rpow_le_one_of_one_le_of_nonpos
alias nsm:=norm_smul
alias nsl:=norm_sub_le
alias zl:=zero_le_one
alias zt:=zero_lt_one
alias isub:=integral_sub
alias imc:=integral_mul_const
alias iadd:=integral_add
alias imn:=integral_mono
alias sli:=setIntegral_le_integral
alias mLR:=mul_le_of_le_one_right
alias ld:=le_div_iff₀
alias dmq:=div_mul_eq_mul_div
alias dmi:=div_eq_mul_inv
alias abm:=abs_mul
alias am:=add_mul
alias ltr:=le_trans
alias npi:=norm_pos_iff
alias risq:=real_inner_self_eq_norm_sq
alias rsl:=real_inner_smul_left
alias isl:=inner_sub_left
alias iar:=inner_add_right
alias lmr:=le_max_right
alias tot:=le_of_tendsto_of_tendsto
alias mmB:=Metric.mem_ball
alias mnh:=Metric.ball_mem_nhds
alias mcB:=Metric.mem_closedBall
alias fcd:=Function.comp_def
alias den:=dist_eq_norm
alias rde:=Real.dist_eq
alias sac:=sub_add_cancel
alias rkn:=rieszKernel_nonneg
abbrev O:=ℝ
abbrev X:=TfcTf000.Space
abbrev E:=O→ᵇ O
abbrev T:=Set.Icc (0:O) 1
structure D (N:ℕ) where
 a:O
 u:O
 v:O
 s:O
 e:X N
 hn:1≤N
 ha:0<a
 hN:a< min 2 (N:O)
 hu:0<u
 hv:v≤1
 h1:u*(N+a)<(N:O)-a
 h2:(N:O)-a<v*(N+a)
 hs:2*(N:O)*u< s*(1+u)
 hd:s+a<N
 he:‖e‖=1
namespace D
variable {N:ℕ} (d:D N)
def m (t:T):=(1-t.val)*d.u
def n (t:T):=1-(1-t.val)*(1-d.v)
def R (f:X N→O) (x:X N):=∫y:X N,rK N d.a (x-y)*f y
def P (z:E) (r:O):=z |r| *(1+|r|)^(-d.s)
def V (z:E) (x:X N):=d.P z ‖x‖
def w (x:X N):=(1+‖x‖)^(-d.s)
def b:=d.s/d.u
def dec (x:X N):=(1+‖x‖)^(-d.b)
def rad (f:X N→O):=∀x y,‖x‖=‖y‖→ f x=f y
def down (f:X N→O):=∀x y,‖x‖<‖y‖→ f y<f x
def Row (f:X N→O):=∀x:X N,Integrable (fun y=>rK N d.a (x-y)*f y) dv
def L (t:T) (x:O):=x^(d.m t)+x^(d.n t)
def A (t:T) (z:O):=if 0<z∧(t.val<1∨1<z) then
 sInf {x:O | 0<x∧z≤d.L t x} else 0
def B (t:T) (z:O):=let x:=d.A t z
 x/(d.m t*x^(d.m t)+d.n t*x^(d.n t))
def ρ (t:T) (z:E) (x:X N):=d.A t (d.V z x)
def W (t:T) (z:E) (x:X N):=d.B t (d.V z x)
def Sol (t:T) (z:E):=(∀r:O,z |r| =z r)∧d.R (d.ρ t z)=d.V z∧down (d.V z)∧∀x,0<d.V z x
def wr (t:T) (z:E) (r:O):=d.B t (d.P z r)
def Good (t:T) (z:E):=d.Sol t z∧(t.val<1→
  ∃U:N11.Op N,N11.Acts d.a (d.wr t z) U∧N11.Neg U)
def Lin (t:T) (z h:E):=(∀r:O,h |r| =h r)∧
  d.R (fun x=>d.W t z x*d.V h x)=d.V h
def cut (f:X N→O) (r:O):=(Metric.ball (0:X N) r).indicator f
def End (f:X N→O) (r:O):=0<r∧Continuous f∧rad f∧down f∧
  (∀x,‖x‖=r→ f x=1)∧d.R (fun x=> max (f x-1) 0)=f
lemma small:d.a<(N:O):=d.hN.trans_le (minR ..)
include d in
lemma zeroP:0<(N:O):=d.ha.trans d.small
lemma base:0<d.v∧d.u<d.v∧0<d.s∧(N:O)<d.b:=by
 have h:=d.zeroP
 have k:=d.hu
 have g:=d.ha
 have j:d.u<d.v:=lt_of_mul_lt_mul_right (d.h1.trans d.h2) (by positivity)
 have l:0<d.s:=pos_of_mul_pos_left (lt_trans (by positivity) d.hs) (by positivity)
 refine ⟨k.trans j,j,l,(lt_div_iff₀ k).mpr ?_⟩
 nlinarith only[d.hs,tL (j.trans_le d.hv) l]
lemma ctx {n:ℕ} {a p q:O} (h:Parameters.IsAdmissible ⟨n,a,p,q⟩) (A:a< min 2 (n:O))
 (hp:p<2) (Q:q≤2*p):
 ∃c:D n,c.a=a∧c.u=2/p-1∧c.v=q/p-1:=by
 have h0:0<(n:O):=h.N_pos_real
 have hn:0<(n:O)+a:=h.N_add_alpha_pos
 have hp':0<p:=h.p_pos
 have u:0<2/p-1:=sp ((lt_div_iff₀ hp').mpr (by linarith))
 have v:q/p-1≤1:=by rw[sub_le_iff_le_add,divLE hp'];linarith
 have j:(2/p-1)*(n+a)<(n:O)-a:=by
  have i:((n:O)+a)/n<p:=h.2.2.2.1
  field_simp
  linarith[(divLT h0).mp i]
 have k:(n:O)-a<(q/p-1)*(n+a):=by
  have i:2*(n:O)*p/(n+a)<q:=h.2.2.2.2
  field_simp
  linarith[(divLT hn).mp i]
 have b:0<1+(2/p-1):=by positivity
 obtain ⟨s,S,hs'⟩:=exists_between (show 2*(n:O)*(2/p-1)/(1+(2/p-1))<n-a from
   (divLT b).mpr (by linarith))
 let i:Fin n:=⟨0,h.1⟩
 exact ⟨⟨a,_,_,s,EuclideanSpace.single i 1,h.1,h.2.1,A,u,v,j,k,(divLT b).mp S,
  lt_sub_iff_add_lt.mp hs',by simp⟩,rfl,rfl,rfl⟩
section
variable {t:T} {x z:O}
lemma mp12 (h:t.val<1):0<d.m t:=mP (sp h) d.hu
lemma mn12 (t:T):0≤d.m t:=mN (snn0 t.property.2) d.hu.le
lemma mu12 (t:T):d.m t≤d.u:=
 mul_le_of_le_one_left d.hu.le (sub_le_self _ t.property.1)
lemma vn12 (t:T):d.v≤d.n t:=by
 unfold n
 nlinarith[mN t.property.1 (snn0 d.hv)]
lemma np12 (t:T):0<d.n t:=d.base.1.trans_le (d.vn12 t)
lemma n1 (t:T):d.n t≤1:=
 sub_le_self _ (mN (snn0 t.property.2) (snn0 d.hv))
lemma u1:d.u<1:=d.base.2.1.trans_le d.hv
lemma Lmono (t:T):StrictMonoOn (d.L t) (Ici 0):=
 fun _ hx _ _ h=>add_lt_add_of_le_of_lt
   (rle hx h.le (d.mn12 t)) (Real.rpow_lt_rpow hx h (d.np12 t))
lemma Lzero (ht:t.val<1):d.L t 0=0:=by
 simp[L,rZ (d.mp12 ht).ne',rZ (d.np12 t).ne']
lemma Led (x:O):d.L 1 x=1+x:=by simp[L,m,n]
lemma rev (t:T) (z:O):0≤d.A t z∧
    (d.A t z=0∧z≤d.L t 0∨0<d.A t z∧d.L t (d.A t z)=z):=by
 have he:0<z∧(t.val<1∨1<z)↔d.L t 0<z:=by
   rcases t.property.2.lt_or_eq with h|h
   · simp[d.Lzero h,h]
   have:t=1:=Subtype.ext h
   rw[this,d.Led];change (0<z∧((1:O)<1∨1<z))↔_
   simp;exact fun h'=>zt.trans h'
 rw[A,if_congr he rfl rfl]
 split
 · rename_i h
   have Z:0<z:=(he.mpr h).1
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
lemma Aord (t:T) (z:O) (hx:0<x):
    (d.A t z<x↔z<d.L t x)∧(x<d.A t z↔d.L t x<z):=by
 rcases (d.rev t z).2 with⟨h,g⟩|⟨h,g⟩
 · have l:=g.trans_lt (d.Lmono t (mem_Ici.mpr le_rfl) hx.le hx)
   simp[h,hx,hx.not_gt,l,l.not_gt]
 exact ⟨by simpa only[g]using ((d.Lmono t).lt_iff_lt h.le hx.le).symm,
        by simpa only[g]using ((d.Lmono t).lt_iff_lt hx.le h.le).symm⟩
lemma Ain {t:T} (ht:t.val<1) {z:O} (Z:0<z):0<d.A t z∧d.L t (d.A t z)=z:=
 (d.rev t z).2.resolve_left fun h=>Z.not_ge ((d.Lzero ht) ▸ h.2)
lemma Aout {t:T} (ht:t.val<1) {x:O} (hx:0<x):d.A t (d.L t x)=x:=by
 have h:=d.Ain ht (show 0<d.L t x by unfold L;positivity)
 exact (d.Lmono t).injOn h.1.le hx.le h.2
lemma Ae (z:O):d.A 1 z=max (z-1) 0:=by
 rcases (d.rev 1 z).2 with⟨h,g⟩|⟨h,g⟩<;>rw[d.Led]at g
 · rw[h,maxER (by linarith)]
 rw[maxEL (by linarith)];linarith
lemma Be (z:O):d.B 1 z=if 1<z then 1 else 0:=by
 by_cases h:1<z
 · simp[B,m,n,d.Ae,maxEL (sp h).le,h,(sp h).ne']
 simp[B,d.Ae,maxER (snp (lngt h)),h]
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
lemma Ac:Continuous fun p:T × O=>d.A p.1 p.2:=by
 have Lc (y:O) (Y:0<y):Continuous fun p:T × O=>d.L p.1 y:=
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
lemma up:0<1/d.u-1:=sp ((one_lt_div d.hu).mpr (by simpa using d.u1))
lemma Grow (t:T) (z:O):d.A t z≤ |z|^(1/d.u):=by
 rcases (d.rev t z).2 with⟨e,_⟩|⟨hx,Z⟩
 · rw[e];positivity
 have h:d.A t z^d.u≤z:=by
   apply ltr _ Z.le
   unfold L
   rcases le_total (d.A t z) 1 with hl|hl
   · exact (rGE hx hl (d.mu12 t)).trans
       (aR (by positivity))
   exact (rLE hl (d.base.2.1.le.trans (d.vn12 t))).trans
     (aL (by positivity))
 have H:=rle (by positivity) (h.trans (las z)) (ip d.hu).le
 rwa[Real.rpow_rpow_inv hx.le d.hu.ne',←one_div]at H
lemma Bsec (t:T) {z y:O} (h:z<y):d.B t z*(y-z)≤d.A t y:=by
 rcases (d.rev t z).2 with⟨e,_⟩|⟨hx,Z⟩
 · simp only[B,e,zero_div,zm];exact d.An _ _
 have Y:=hx.trans ((d.Aord t y hx).2.mpr (Z.trans_lt h))
 have e:=((d.rev t y).2.resolve_left fun q=>Y.ne' q.1).2
 have M:=d.mn12 t;have hn:=d.np12 t
 have tan {p:O} (hp:0≤p) (hl:p≤1):
     d.A t z*(d.A t y^p-d.A t z^p)≤p*d.A t z^p*d.A t y:=by
   have H:=mL (Real.geom_mean_le_arith_mean2_weighted
     (snn0 hl) hp hx.le Y.le (sac _ _)) (rn hx.le p)
   rw[←mA,←rA hx,add_sub_cancel,ro]at H
   linear_combination H+(d.A t z)^(p)*d.A t z*hp
 unfold L at Z e
 unfold B;dsimp only
 rw[dmq]
 apply (divLE (by positivity)).mpr
 linear_combination tan M ((d.mu12 t).trans d.u1.le)+tan hn.le (d.n1 t)
   - d.A t z*e+d.A t z*Z
lemma Bpow (t:T) (z:O):d.B t z≤2^(1/d.u)*(max z 0)^(1/d.u-1):=by
 by_cases h:0<z
 · have h1:=(d.Bsec t (show z<2*z by linarith)).trans (d.Grow t _)
   rw[show 2*z-z=z by ring,absP (by positivity:0<2*z),rMu (by norm_num) h.le]at h1
   rw[maxEL h.le,rS h,ro,←mdA]
   exact (ld h).mpr h1
 simp only[B,show d.A t z=0 by simp[A,h],zero_div]
 positivity
lemma Bc {t:T} {z:O} (h:t.val<1∨z≠1):
    ContinuousAt (fun p:T × O=>d.B p.1 p.2) (t,z):=by
 rcases (d.rev t z).2 with⟨e,g⟩|⟨hx,_⟩
 · rw[ContinuousAt,show d.B t z=0 by simp[B,e]]
   have hnn:=evf (f:=𝓝 (t,z)) (fun p=>d.Bnn p.1 p.2)
   by_cases h0:z≤0
   · apply squeeze_zero' hnn (evf fun p=>d.Bpow p.1 p.2)
     have C:Continuous fun p:T×O=>(2:O)^(1/d.u)*(max p.2 0)^(1/d.u-1):=
       cct.mul ((rcp d.up.le).comp (csnd.max cct))
     simpa only[maxER h0,rZ d.up.ne',mZ]using C.tendsto (t,z)
   have ht:t=1:=Subtype.ext (t.property.2.eq_or_lt.resolve_right fun hr=>h0 ((d.Lzero hr) ▸ g))
   subst t
   rw[d.Led,aZ]at g
   have Z:=g.lt_of_ne (h.resolve_left (lt_irrefl _))
   apply squeeze_zero' hnn (g:=fun p:T×O=>d.A p.1 1/(1-p.2))
   · filter_upwards[(isOpen_lt csnd cct).mem_nhds Z]with p hp using
       (ld (sp hp)).mpr (d.Bsec p.1 hp)
   have C:ContinuousAt (fun p:T×O=>d.A p.1 1/(1-p.2)) (1,z):=
     (d.Ac.comp (continuous_fst.prodMk cct)).continuousAt.div
       (cct.sub csnd).continuousAt (sp Z).ne'
   simpa[d.Ae]using C.tendsto
 have A:=d.Ac.continuousAt (x:=(t,z))
 have M:=(d.Cm.comp (continuous_fst (Y:=O))).continuousAt (x:=(t,z))
 have hn:=(d.Cn.comp (continuous_fst (Y:=O))).continuousAt (x:=(t,z))
 exact A.div ((M.mul (A.rpow M (Or.inl hx.ne'))).add (hn.mul (A.rpow hn (Or.inl hx.ne'))))
   (show d.m t*d.A t z^d.m t+d.n t*d.A t z^d.n t≠0 by
     have:=d.mn12 t;have:=d.np12 t;positivity)
lemma Bd {t:T} (ht:t.val<1) (x:O):HasDerivAt (d.A t) (d.B t x) x:=by
 by_cases hx:0<x
 · have ha:=(d.Ain ht hx).1
   have G:Continuous (d.A t):=d.Ac.comp (cct.prodMk continuous_id)
   have F:HasDerivAt (d.L t)
       ((d.m t*d.A t x^d.m t+d.n t*d.A t x^d.n t)/d.A t x) (d.A t x):=by
     apply ((dpow (p:=d.m t) (Or.inl ha.ne')).add
       (dpow (p:=d.n t) (Or.inl ha.ne'))).congr_deriv
     rw[rS ha,rS ha,ro];ring
   have:=d.mp12 ht;have:=d.np12 t
   rw[B,←inv_div]
   refine HasDerivAt.of_local_left_inverse G.continuousAt F (by positivity) ?_
   filter_upwards[lnh hx]with y Y using (d.Ain ht Y).2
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
end
lemma mc {t:T} (ht:t.val<1):0<d.m t∧d.m t≤d.u∧d.v≤d.n t∧d.n t≤1:=
 ⟨d.mp12 ht,d.mu12 t,d.vn12 t,d.n1 t⟩
lemma Vc (z:E):Continuous (d.V z):=
 (z.continuous.comp cnm.abs).mul
  ((cct.add cnm.abs).rpow_const fun _=>Or.inl (by simp;positivity))
lemma Vw (z:E) (x:X N):d.V z x=z ‖x‖*d.w x:=by simp[V,P,w]
lemma Vbound (z:E) (x:X N): |d.V z x| ≤‖z‖*d.w x:=by
 rw[d.Vw,abm,absP (show 0<d.w x by unfold w;positivity),←nabs]
 exact mR (z.norm_coe_le_norm _) (by unfold w;positivity)
lemma Vsmall (z:E) (x:X N): |d.V z x| ≤‖z‖:=by
 exact (d.Vbound z x).trans (mLR (nN _)
  (roln (by simp) (neg_nonpos.mpr d.base.2.2.1.le)))
lemma Vzero (z:E):Tendsto (d.V z) (cocompact (X N)) (𝓝 0):=by
 have h:Tendsto d.w (cocompact (X N)) (𝓝 0):=
   (tendsto_rpow_neg_atTop d.base.2.2.1).comp (tendsto_atTop_mono (f:=fun x:X N=>‖x‖)
    (fun x=>aL zl) tendsto_norm_cocompact_atTop)
 refine squeeze_zero_norm (a:=fun x=>‖z‖*d.w x) (fun x=>by rw[nabs];exact d.Vbound z x) ?_
 simpa using h.const_mul ‖z‖
lemma rc (t:T) (z:E):Continuous (d.ρ t z):=d.Ac.comp (cct.prodMk (d.Vc z))
lemma rpowV (z:E) (x:X N) (r:O) (hr:0≤r):
 |d.V z x|^r≤‖z‖^r*(1+‖x‖)^(-d.s*r):=by
 convert rle (absN _) (d.Vbound z x) hr using 1
 rw[w,rMu (nN _) (by positivity), ←rM (by positivity)]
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
lemma elaw {t:T} {z:E} (ht:t.val<1) (h:d.Sol t z) (x:X N):
 0<d.ρ t z x∧d.L t (d.ρ t z x)=d.V z x:=d.Ain ht (h.2.2.2 x)
lemma ri (t:T) (z:E):Integrable (d.ρ t z) dv:=by
 refine ((TfcTf023.integrable_one_add_norm_neg d.base.2.2.2).const_mul
  (‖z‖^(1/d.u))).mono' (d.rc t z).aestronglyMeasurable ?_
 exact evf fun x=>by rw[nabs];exact d.radb t z x
lemma rr (t:T) (z:E):d.Row (d.ρ t z):=by
 exact TfcTf023.integrable_riesz_mul_signed d.hn d.ha d.small d.base.2.2.2
  (show 0≤‖z‖^(1/d.u) by positivity) _ (d.rc t z).aestronglyMeasurable (d.radb t z)
lemma es:d.a<d.b-d.s:=by
 have U:=d.hu
 have h:=d.hs
 have i:=tR d.hd U
 unfold b
 rw[lt_sub_iff_add_lt,lt_div_iff₀ U]
 linarith[mP d.ha U]
lemma envelope:N11.Wt N d.a (fun r=>(1+r)^(-(d.b-d.s))):=by
 have i:=d.ha
 have h:=d.es
 have n:=d.zeroP
 have m:=d.small
 have j:=i.trans h
 obtain ⟨p,hp,hp'⟩:=exists_between (show max 1 ((N:O)/(d.b-d.s))<(N:O)/d.a by
   rw[max_lt_iff];exact ⟨(one_lt_div i).mpr m,div_lt_div_of_pos_left n i h⟩)
 obtain ⟨a,b⟩:=max_lt_iff.mp hp
 refine ⟨d.hn,i,d.hN,fun x hx=>rP (by have:0≤x:=hx;positivity) _,
   fun x hx y Y he=>Real.rpow_lt_rpow_of_neg (by have:0≤x:=hx;positivity)
    (by simpa using he) (neg_neg_of_pos j),?_,p,a,hp',?_⟩
 · exact (cct.add continuous_id).continuousOn.rpow_const
    fun x hx=>Or.inl (by have:0≤x:=hx;change 1+x≠0;positivity)
 have he:0<p:=zt.trans a
 refine (integrable_norm_rpow_iff
    (((cct.add cnm).rpow_const (fun x:X N=>Or.inl
     (show 1+‖x‖≠0 by positivity))).aestronglyMeasurable)
    (ENNReal.ofReal_ne_zero_iff.mpr he) ofn).mp ?_
 rw[tof he.le]
 refine (TfcTf023.integrable_one_add_norm_neg ((divLT j).mp b)).congr
    (evf fun x=>?_ )
 change (1+‖x‖)^(-(p*(d.b-d.s)))=‖(1+‖x‖)^(-(d.b-d.s))‖^p
 rw[n0 (by positivity),←rM (by positivity)]
 congr 1;ring
lemma grad12 (K:O):∃C:O,0<C∧∀t z,‖z‖≤K→∀x c,
 |c|≤|d.V z x| → |d.B t c| ≤C*(1+‖x‖)^(-(d.b-d.s)):=by
 let e:=1/d.u-1
 have i:0≤e:=d.up.le
 refine ⟨2^(1/d.u)*(1+|K|)^e,by positivity,fun t z Z x c hc=>?_⟩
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
lemma bridge {s:T} (a:s.val<1) (x y:O):
 ∃c∈uIcc y x,d.A s x-d.A s y=d.B s c*(x-y):=by
 simpa[segment_eq_uIcc,mC]using domain_mvt
   (fun r _=>(d.Bd a r).hasFDerivAt.hasFDerivWithinAt)
   convex_univ (mem_univ y) (mem_univ x)
lemma Wc {t:T} (ht:t.val<1) (z:E):Continuous (d.W t z):=by
 have h:Continuous fun x:X N=>(t,d.V z x):=cct.prodMk (d.Vc z)
 exact continuous_iff_continuousAt.2 fun x=>(d.Bc (z:=d.V z x) (Or.inl ht)).comp (f:=fun y=>(t,d.V z y)) (h.continuousAt)
lemma prod (g:E) (x:X N) {C b:O} (h:|b|≤C*(1+‖x‖)^(-(d.b-d.s))):
 |b*d.V g x| ≤C*‖g‖*d.dec x:=by
 have n:0≤C:=nonneg_of_mul_nonneg_left ((absN _).trans h) (by positivity)
 rw[abm]
 refine (mul_le_mul h (d.Vbound g x) (absN _) (by positivity)).trans_eq ?_
 rw[w,dec,mul_mul_mul_comm,←rA (by positivity),show -(d.b-d.s)+ -d.s= -d.b by ring]
lemma Wi {t:T} (ht:t.val<1) (z g:E):
 Integrable (fun x=>d.W t z x*d.V g x) dv:=by
 obtain ⟨C,hC,h⟩:=d.Wbound ‖z‖
 refine ((TfcTf023.integrable_one_add_norm_neg d.base.2.2.2).const_mul
  (C*‖g‖)).mono' ((d.Wc ht z).mul (d.Vc g)).aestronglyMeasurable ?_
 exact evf fun x=>by rw[nabs];exact d.prod g x (h t z le_rfl x)
abbrev Y (n:ℕ):=OnePoint (X n)→ᵇ O
def w' (x:X N):=(1+‖x‖)^d.s
def put (f:X N→O) (u:OnePoint (X N)):=u.elim 0 (fun x=>d.w' x*f x)
def F (f:X N→O):Y N:=by
 classical
 exact if h:Continuous (d.put f) then BoundedContinuousFunction.mkOfCompact ⟨_,h⟩ else 0
def ray:C(O,OnePoint (X N)):=⟨fun r=> ↑(|r| • d.e),OnePoint.continuous_coe.comp
 (continuous_abs.smul cct)⟩
def box (f:X N→O):E:=(d.F f).compContinuous d.ray
def ev (z:E):=∀r:O,z |r|=z r
lemma evb (f:X N→O):ev (d.box f):=by
 intro r
 change d.F f ↑(|(|r|)| • d.e)=d.F f ↑(|r| • d.e)
 rw[abs_abs]
lemma wpos (x:X N):0<d.w' x:=by unfold w';positivity
lemma wc:Continuous d.w':=(cct.add cnm).rpow_const
  fun _=>Or.inl (by simp;positivity)
lemma mulV (z:E) (x:X N):d.w' x*d.V z x=z ‖x‖:=by
 rw[d.Vw,mLC,w',w,←rA (by positivity),add_neg_cancel,Real.rpow_zero,mO]
lemma rs (r:O):‖|r| • d.e‖=|r|:=by simp[nsm,d.he]
lemma det {z y:E} (Z:ev z) (Y:ev y) (h:d.V z=d.V y):z=y:=by
 ext r
 rw[←Z,←Y,←d.rs r,←d.mulV,h,d.mulV]
lemma test (z:E) (he:ev z) {C:O} (hc:0≤C) (h:∀x,d.w' x*|d.V z x|≤C):‖z‖≤C:=by
 refine (BoundedContinuousFunction.norm_le hc).2 fun r=>?_
 rw[nabs,←he,←d.rs r,←d.mulV,abm,absP (d.wpos _)]
 exact h _
def Far (f:X N→O):=Tendsto (fun x=>d.w' x*f x) (cocompact (X N)) (𝓝 0)
lemma putc {f:X N→O} (C:Continuous f) (ht:d.Far f): ⇑(d.F f)=d.put f:=by
 have c:Continuous (d.put f):=(OnePoint.continuous_iff _).2
    ⟨by rw[coclosedCompact_eq_cocompact];exact ht,d.wc.mul C⟩
 unfold F;split
 · rfl
 · contradiction
lemma packed {f:X N→O} (C:Continuous f) (hr:rad f) (ht:d.Far f):d.V (d.box f)=f:=by
 funext x
 apply mul_left_cancel₀ (d.wpos x).ne'
 rw[d.mulV]
 change d.F f ↑(|‖x‖| • d.e)=_
 rw[d.putc C ht]
 change d.w' (|‖x‖| • d.e)*f (|‖x‖| • d.e)=_
 have h:‖|‖x‖| • d.e‖=‖x‖:=(d.rs _).trans (abs0 (nN _))
 rw[hr _ x h,w',w',h]
lemma pack {f:X N→O} (C:Continuous f) (hr:rad f)
 (ht:Tendsto (fun x=>(1+‖x‖)^d.s*f x) (cocompact (X N)) (𝓝 0)):
 ∃z:E,(∀r:O,z |r|=z r)∧d.V z=f:=⟨_,d.evb _,d.packed C hr ht⟩
def coat (n:ℕ) (b:O) (x:X n):=(1+‖x‖)^(-b)
def Dom (β C:O) (f:X N→O):=AEStronglyMeasurable f dv∧∀x,|f x|≤C*coat N β x
open TfcTf023 (integrable_riesz_mul_signed riesz_conv_continuous riesz_conv_far_weighted_uniform
 riesz_conv_equicontinuous riesz_conv_radial)
lemma coatD (β:O):Dom β 1 (coat N β):=
 ⟨((cct.add cnm).rpow_const
    fun _=>Or.inl (by simp;positivity)).aestronglyMeasurable,
  fun x=>by rw[om,abs0 (by unfold coat;positivity)]⟩
section
variable {β C:O} {f:X N→O}
lemma row (h:(N:O)<β) (c:0≤C) (a:Dom β C f):d.Row f:=
 integrable_riesz_mul_signed d.hn d.ha d.small h c _ a.1 a.2
lemma con (h:(N:O)<β) (c:0≤C) (a:Dom β C f):Continuous (d.R f):=
 riesz_conv_continuous d.hn d.ha d.small h c _ a.1 a.2
lemma rayrad (a:rad f):rad (d.R f):=by
 obtain ⟨g,r⟩:=riesz_conv_radial (α:=d.a) d.hn f
  ⟨fun t=>f (|t| • d.e),fun x=>a _ _ (by rw[d.rs,abs0 (nN _)])⟩
 exact fun x y h=>(r x).trans ((congrArg g h).trans (r y).symm)
lemma fast (M:O) (a:∀ᶠ x in cocompact (X N), |f x| ≤M*‖x‖^(d.a-N)):d.Far f:=by
 have i:=d.base.2.2.1
 have j:d.s+(d.a-N)<0:=by linarith[d.hd]
 refine squeeze_zero_norm' (a:=fun x=>((2:O)^d.s*M)*‖x‖^(d.s+(d.a-N))) ?_ ?_
 · filter_upwards[a,tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop 1)]with x h hx
   have l:=zt.trans_le hx
   rw[nabs,abm,absP (d.wpos _),rA l,mul_mul_mul_comm,
       ←rMu (by norm_num) l.le]
   exact mul_le_mul (rle (by positivity) (by linarith) i.le) h (absN _) (by positivity)
 · have b:=(tendsto_rpow_neg_atTop (neg_pos.mpr j)).comp
     (tendsto_norm_cocompact_atTop (E:=X N))
   simpa[fcd]using b.const_mul ((2:O)^d.s*M)
lemma coatF (h:(N:O)<β):d.Far (d.R (coat N β)):=by
 let f:=coat N β
 let m:=rieszConstant N d.a*∫x,f x
 obtain ⟨r,g,u⟩:=riesz_conv_far_weighted_uniform d.hn d.ha d.small h zl 1 one_pos
 refine d.fast (1+|m|) ?_
 filter_upwards[tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop r)]with x hx
 have l:=g.trans_le hx
 have a:=u f (coatD β).1 (coatD β).2 x hx
 let w:=(1+‖x‖^2)^(((N:O)-d.a)/2)
 have b:|w*d.R f x|≤1+|m|:=by
  have h0:=abs_add_le (w*d.R f x-m) m
  rw[sac]at h0
  exact h0.trans (add_le_add_left a.le _)
 rw[abm,absP (show 0<w by unfold w;positivity)]at b
 have i:0<(N:O)-d.a:=sp d.small
 have j:‖x‖^((N:O)-d.a)≤w:=by
  rw[show (N:O)-d.a=2*(((N:O)-d.a)/2) by ring,rM l.le,Real.rpow_two]
  exact rle (by positivity) (aL zl) (by positivity)
 rw[←neg_sub,rNeg l.le,←dmi,ld (by positivity),mC]
 exact (mR j (absN _)).trans b
lemma major (h:(N:O)<β) (c:0≤C) (a:Dom β C f) (x:X N):
 |d.R f x| ≤C*d.R (coat N β) x:=by
 have k:=d.row h zl (coatD β) x
 unfold R;rw[←imul]
 refine (abs_integral_le_integral_abs).trans (imn (d.row h c a x).abs (k.const_mul C) fun y=>?_ )
 have i:=rkn d.ha d.small (x-y)
 rw[abm,abs0 i,mLC C]
 exact mL (a.2 y) i
lemma far (h:(N:O)<β) (c:0≤C) (a:Dom β C f):d.Far (d.R f):=by
 refine squeeze_zero_norm (a:=fun x=>C*(d.w' x*d.R (coat N β) x)) (fun x=>?_ ) ?_
 · rw[nabs,abm,absP (d.wpos _),mLC C]
   exact mL (d.major h c a x) (d.wpos x).le
 · simpa using (show Tendsto _ _ _ from d.coatF h).const_mul C
lemma majorK (h:(N:O)<β):∃K:O,0<K∧∀x,d.w' x*d.R (coat N β) x≤K:=by
 let f:=d.F (d.R (coat N β))
 refine ⟨‖f‖+1,by positivity,fun x=>?_⟩
 have a:=f.norm_coe_le_norm (↑x)
 unfold f at a
 rw[d.putc (d.con h zl (coatD β)) (d.coatF h),nabs]at a
 exact (las _).trans (a.trans (aR zl))
end
lemma rowcost (β:O) (hβ:(N:O)<β):
 ∃K:O,0<K∧∀t z C,d.Sol t z→0≤C→(∀x,d.ρ t z x≤C*(1+‖x‖)^(-β))→‖z‖≤K*C:=by
 obtain ⟨K,hk,a⟩:=d.majorK hβ
 refine ⟨K,hk,fun t z C h c b=>d.test z h.1 (by positivity) fun x=>?_⟩
 have g:Dom β C (d.ρ t z):=⟨(d.rc t z).aestronglyMeasurable,
  fun y=>by rw[abs0 (show 0≤d.ρ t z y from d.An _ _)];exact b y⟩
 rw[←h.2.1]
 exact (mL (d.major hβ c g x) (d.wpos x).le).trans (by
  rw[mLC,mC K];exact mL (a x) c)
lemma Fpoint {f:X N→O} {C:O} (hc:0≤C) (h:Dom d.b C f) (x:X N):
 d.F (d.R f) ↑x=d.w' x*d.R f x:=by
 rw[d.putc (d.con d.base.2.2.2 hc h) (d.far d.base.2.2.2 hc h)];rfl
-- Weighted potentials on the one-point compactification.
lemma compF (C:O) (c:0≤C):
 ∃S:Set (Y N),IsCompact S∧∀f:X N→O,Dom d.b C f→d.F (d.R f)∈S:=by
 have l:=d.base.2.2.2
 obtain ⟨K,k,h⟩:=d.majorK l
 let A:Set (Y N):=(fun f=>d.F (d.R f)) '' {f|Dom d.b C f}
 have r (f:X N→O) (a:Dom d.b C f):⇑(d.F (d.R f))=d.put (d.R f):=
   d.putc (d.con l c a) (d.far l c a)
 have m (f:X N→O) (a:Dom d.b C f) (x:X N):
    |d.w' x*d.R f x|≤C*(d.w' x*d.R (coat N d.b) x):=by
  rw[abm,absP (d.wpos _),mLC C]
  exact mL (d.major l c a x) (d.wpos x).le
 have n (f:X N→O) (a:Dom d.b C f) (x:X N):=
   (m f a x).trans (mL (h x) c)
 refine ⟨closure A,BoundedContinuousFunction.arzela_ascoli (Icc (-(C*K)) (C*K)) isCompact_Icc A ?_ ?_,
   fun f a=> subset_closure ⟨f,a,rfl⟩⟩
 · rintro _ x ⟨f,a,rfl⟩
   apply abs_le.mp
   rw[r f a]
   induction x using OnePoint.rec with
   | infty=>exact (abs_zero ..).le.trans (mN c k.le)
   | coe x=>exact n f a x
 intro x
 rw[Metric.equicontinuousAt_iff_right]
 intro ε e
 induction x using OnePoint.rec with
 | infty=>
   rw[OnePoint.nhds_infty_eq,eventually_sup,eventually_pure,eventually_map,coclosedCompact_eq_cocompact]
   refine ⟨?_,fun _=>by simpa using e⟩
   filter_upwards[((show Tendsto _ _ _ from d.coatF l).const_mul C).eventually
    (gnh (show C*0<ε by simpa))]with x hx
   rintro ⟨_,f,a,rfl⟩
   change dist (d.F (d.R f) _) (d.F (d.R f) _)<ε
   rw[r f a,rde]
   change |0-d.w' x*d.R f x|<ε
   rw[zero_sub,abs_neg]
   exact (m f a x).trans_lt hx
 | coe x=>
   rw[OnePoint.nhds_coe_eq,eventually_map]
   have p:=d.wpos x
   let δ:=ε/(d.w' x+C*K)
   have q:0<δ:=by unfold δ;positivity
   obtain ⟨u,U,g⟩:=riesz_conv_equicontinuous d.hn d.ha d.small l c δ q
   filter_upwards[mnh x U,(d.wc.tendsto x).eventually (mnh _ q)]with y hy hy'
   rintro ⟨_,f,a,rfl⟩
   change Dom d.b C f at a
   change dist (d.F (d.R f) _) (d.F (d.R f) _)<ε
   have v:|d.R f y| ≤C*K:=by
    have i:=n f a y
    rw[abm,absP (d.wpos _)]at i
    exact (le_mul_of_one_le_left (absN _) (Real.one_le_rpow (by simp) d.base.2.2.1.le)).trans i
   rw[dist_comm,rde]at hy'
   rw[mmB,dist_comm,den]at hy
   rw[d.Fpoint c a,d.Fpoint c a,rde,show d.w' x*d.R f x-d.w' y*d.R f y=
     d.w' x*(d.R f x-d.R f y)+(d.w' x-d.w' y)*d.R f y by ring]
   refine (abs_add_le ..).trans_lt ?_
   rw[abm,abm,absP p]
   exact (add_lt_add_of_lt_of_le (tL (g f a.1 a.2 x y hy) p)
     (mul_le_mul hy'.le v (absN _) q.le)).trans_eq (by
     rw[mC δ,←am];exact md _ (by positivity))
lemma Fcv {f:ℕ→X N→O} {g:X N→O} {C:O} (hc:0≤C) (h:∀j,Dom d.b C (f j))
 (a:Dom d.b C g) (b:∀ᵐ x∂dv,Tendsto (fun j=>f j x) atTop (𝓝 (g x))):
 Tendsto (fun j=>d.F (d.R (f j))) atTop (𝓝 (d.F (d.R g))):=by
 have l:=d.base.2.2.2
 have u (x:OnePoint (X N)):Tendsto (fun j=>d.F (d.R (f j)) x) atTop (𝓝 (d.F (d.R g) x)):=by
  induction x using OnePoint.rec with
  | infty=>
    simp_rw[fun j=>d.putc (d.con l hc (h j)) (d.far l hc (h j)),d.putc (d.con l hc a) (d.far l hc a)]
    exact tc
  | coe x=>
    simp_rw[fun j=>d.Fpoint hc (h j) x,d.Fpoint hc a x]
    apply Tendsto.const_mul
    refine tendsto_integral_of_dominated_convergence _
     (fun j=>(d.row l hc (h j) x).aestronglyMeasurable)
     ((d.row l zl (coatD _) x).const_mul C) ?_ ?_
    · intro j
      refine evf fun y=>?_
      have i:=rkn d.ha d.small (x-y)
      rw[nabs,abm,abs0 i,mLC C]
      exact mL ((h j).2 y) i
    · filter_upwards[b]with y Y
      exact Y.const_mul _
 obtain ⟨S,k,v⟩:=d.compF C hc
 refine tendsto_of_subseq_tendsto fun p hp=>?_
 obtain ⟨y,_,q,Q,w⟩:=k.tendsto_subseq (fun i=>v _ (h (p i)))
 have e:y=d.F (d.R g):=by
  ext x
  exact tU ((BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp w).tendsto_at x)
    ((u x).comp (hp.comp Q.tendsto_atTop))
 exact ⟨q,e ▸ w⟩
lemma boxR {f:X N→O} {C:O} (hc:0≤C) (h:Dom d.b C f) (a:rad f):
 d.V (d.box (d.R f))=d.R f:=
 d.packed (d.con d.base.2.2.2 hc h) (d.rayrad a) (d.far d.base.2.2.2 hc h)
lemma boxcv {f:ℕ→X N→O} {g:X N→O} {C:O} (hc:0≤C) (h:∀j,Dom d.b C (f j))
 (a:Dom d.b C g) (b:∀ᵐ x∂dv,Tendsto (fun j=>f j x) atTop (𝓝 (g x))):
 Tendsto (fun j=>d.box (d.R (f j))) atTop (𝓝 (d.box (d.R g))):=
 ((BoundedContinuousFunction.continuous_compContinuous d.ray).tendsto _).comp (d.Fcv hc h a b)
lemma compBox {C:O} (c:0≤C):∃S:Set E,IsCompact S∧∀f:X N→O,Dom d.b C f→d.box (d.R f)∈S:=by
 obtain ⟨S,k,v⟩:=d.compF C c
 exact ⟨_,k.image (BoundedContinuousFunction.continuous_compContinuous d.ray),fun f a=>⟨_,v f a,rfl⟩⟩
lemma Vlim {z:E} {u:ℕ→E} (h:Tendsto u atTop (𝓝 z)) (x:X N):
 Tendsto (fun i=>d.V (u i) x) atTop (𝓝 (d.V z x)):=
 ((BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp h).tendsto_at _).mul_const _
lemma Wm (t:T) (z:E):Measurable (d.W t z):=by
 by_cases h:t.val<1
 · exact (d.Wc h z).measurable
 obtain rfl:t=1:=Subtype.ext (le_antisymm t.property.2 (lngt h))
 simp_rw[show d.W 1 z=fun x=> if 1<d.V z x then 1 else 0 by funext;apply Be]
 exact Measurable.ite (measurableSet_lt measurable_const (d.Vc z).measurable) measurable_const measurable_const
def K (t:T) (z:E):=d.box (d.R (d.ρ t z))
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
lemma Klim {t:T} {z:E} {s:ℕ→T} {y:ℕ→E} (a:Tendsto s atTop (𝓝 t)) (b:Tendsto y atTop (𝓝 z)):
 Tendsto (fun i=>d.K (s i) (y i)) atTop (𝓝 (d.K t z)):=by
 obtain ⟨M,h⟩:=(Metric.isBounded_range_of_tendsto y b).exists_norm_le
 obtain ⟨C,c,g⟩:=d.rd (max M ‖z‖)
 exact d.boxcv c (fun i=>g _ _ ((h _ (mem_range_self i)).trans (maxL ..))) (g _ _ (lmr ..))
  (evf fun x=>(d.Ac.tendsto (t,d.V z x)).comp (a.prodMk_nhds (d.Vlim b x)))
section
open HalfspacePolarization PolarizationOrbit PolarizationAlgebra P2Mass
variable {t:T} {z:E}
lemma pars12:Parameters.IsAdmissible ⟨N,d.a,2,4⟩:=by
 refine ⟨d.hn,d.ha,d.small,(divLT d.zeroP).mpr ?_,
   (divLT (aP d.zeroP d.ha)).mpr ?_⟩
 · linarith[d.small]
 linarith[d.ha]
lemma gain12 {s:O} {x:X N} (_hx:x∈side d.e s) {F g:X N→O} (hr:d.Row F)
 (I:Integrable g dv) (h0:∀y,0≤g y)
 (h:∀y∈side d.e s,y≠x→
  (rK N d.a (x-y)-rK N d.a (reflection d.e s x-y))*
    (F y-F (reflection d.e s y))≤g y):
 d.R F x-d.R F (reflection d.e s x)≤∫y,g y:=by
 let:Nonempty (Fin N):=⟨⟨0,d.hn⟩⟩
 let r:=reflection d.e s
 let G:=reflectionGain ⟨N,d.a,2,4⟩ F d.e s x
 obtain ⟨hg,he⟩:=reflectionGain_integrable_and_integral (params:=⟨N,d.a,2,4⟩)
   (n:=d.e) (t:=s) (hr x) (hr (r x))
 have M:=reflection_measurePreserving d.e s
 have hi':=M.integrable_comp_of_integrable I
 have hp:∀ᵐ y∂lebesgue N,y∈side d.e s→ -G y≤g y:=by
   filter_upwards[(dv:Measure (X N)).ae_ne x]with y Y S
   exact (by unfold G reflectionGain;rw[←mul_neg,neg_sub];exact h y S Y)
 have hle:∀ᵐ y∂lebesgue N,-G y≤g y+g (r y):=by
   filter_upwards[hp,M.quasiMeasurePreserving.ae hp,ReflectionMass.ae_height_ne d.he s]
      with y Y Z he
   rcases (lt_or_gt_of_ne he) with l|l
   · have hh:r y∈side d.e s:=by
       change s< ⟪d.e,reflection d.e s y⟫
       rw[reflection_height d.he];linarith
     have heq:G (r y)=G y:=by
       unfold G r
       rw[reflectionGain_eq_pairDifference,reflectionGain_eq_pairDifference,
         reflection_involutive,add_comm]
     rw[←heq]
     exact (Z hh).trans (aL (h0 _))
   exact (Y l).trans (aR (h0 _))
 have H:=integral_mono_ae hg.neg (I.add hi') hle
 simp only[Pi.neg_apply,pad]at H
 rw[integral_neg,he,iadd (μ:=lebesgue N) I hi',fcd,M.integral_comp (reflection_measurableEmbedding d.e s) g]at H
 change -(2*(d.R F (reflection d.e s x)-d.R F x))≤(∫y,g y)+(∫y,g y) at H
 linarith
def order12 (z:E) (s:O):=∀x∈side d.e s,d.V z x≤d.V z (reflection d.e s x)
lemma sharp12 (he:d.R (d.ρ t z)=d.V z) (M:0<∫y,d.ρ t z y)
 {s:O} (S:0< s) (h:d.order12 z s) (x:X N) (hx:x∈side d.e s):
 d.V z x<d.V z (reflection d.e s x):=by
 rw[←he]
 refine riesz_potential_reflection_strict d.pars12 (d.ri t z) M d.he S hx ?_
   (aa _ fun y Y=>d.Aan t (h y Y)) (d.rr t z x) (d.rr t z _)
 exact aa _ fun y=>by simp[ρ,V,reflection]
def bad12 (z:E) (s:O):=
 side d.e s∩{x | d.V z (reflection d.e s x)<d.V z x}
def mask12 (z:E) (s:O):=(d.bad12 z s).indicator d.dec
lemma Vnn12 (he:d.R (d.ρ t z)=d.V z) (x:X N):0≤d.V z x:=by
 rw[←he]
 exact iN fun y=> mN (rkn d.ha d.small _) (d.An _ _)
lemma slope12 (ht:t.val<1) (he:d.R (d.ρ t z)=d.V z):
 ∃C:O,0<C∧∀x y,d.V z y<d.V z x→
 d.ρ t z x-d.ρ t z y≤C*d.dec x*(d.w' x*(d.V z x-d.V z y)):=by
 obtain ⟨C,hC,g⟩:=d.grad12 ‖z‖
 refine ⟨C,hC,fun x y hxy=>?_⟩
 obtain ⟨c,hc,e⟩:=d.bridge ht (d.V z x) (d.V z y)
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
  Integrable (fun y=>rK N d.a (x-y)*d.mask12 z s y) dv∧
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
 have I:Integrable F dv:=(hR x).1.const_mul _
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
 apply (mul_le_mul (sub_le_self _ (hk (r y))) hm' (snn0 (d.Aan t L.le)) (hk y)).trans_eq
 unfold F mask12
 rw[imem (show y∈d.bad12 z s from ⟨Y,L⟩)]
 ring
lemma eventual12 (ht:t.val<1) (he:d.R (d.ρ t z)=d.V z)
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
 obtain ⟨C,hC,J⟩:=d.slope12 ht he
 apply eventually_iff_seq_eventually.mpr
 intro a A
 have L:∀ᵐ x∂dv,Tendsto (fun i=>d.mask12 z (a i) x) atTop (𝓝 0):=by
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
lemma all12 (ht:t.val<1) (he:d.R (d.ρ t z)=d.V z) (M:0<∫x,d.ρ t z x)
 (r:O) (hr:0<r):d.order12 z r:=by
 have start:∀ᶠ s in atTop,d.order12 z s:=by
   apply d.eventual12 ht he
   exact aa _ fun x=>(eventually_ge_atTop ⟪d.e,x⟫).mono fun s S h=>S.not_gt h.1
 obtain ⟨a,A,ga⟩:=((eventually_gt_atTop 0).and start).exists
 have H (x:X N):Continuous fun s=>d.V z (reflection d.e s x):=by
   apply (d.Vc z).comp
   unfold reflection;fun_prop
 have ho (s:O) (S:0< s):∀ᶠ u in 𝓝 s,d.order12 z s↔d.order12 z u:=by
   by_cases h:d.order12 z s
   · have h':∀ᶠ u in 𝓝 s,d.order12 z u:=by
       apply d.eventual12 ht he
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
lemma slide {t:T} {z:E} (ht:t.val<1∨∀x y:X N,‖x‖<‖y‖→d.V z y≤d.V z x) (he:d.R (d.ρ t z)=d.V z) (Z:∃x,0<d.V z x):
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
     rcases ht with ht|ht
     · exact d.all12 ht he M s S
     intro u U
     apply ht
     apply (sq_lt_sq₀ (nN _) (nN _)).mp
     apply sub_neg.mp
     have g:=cross_distance_sq_gap d.he s 0 u
     simp only[zero_sub,norm_neg,inner_zero_right]at g
     rw[g]
     exact mul_neg_of_neg_of_pos (mG (by norm_num) (neg_neg_of_pos S)) (sp U)
   have g:=d.sharp12 he M S v _ Y
   have hxy:reflection d.e s (‖y‖•d.e)=‖x‖•d.e:=by
     rw[reflection_apply d.he,imr,risq,d.he]
     unfold s;module
   rw[hxy]at g
   simpa[V,nsm,d.he]using g
 refine ⟨D,fun x=>(d.Vnn12 he ((‖x‖+1)•d.e)).trans_lt (D _ _ ?_)⟩
 simp[nsm,d.he,absP (show 0<‖x‖+1 by positivity)]
end
namespace End
variable {f g:X N→O}
structure Test (f:X N→O):Prop where
 cp:HasCompactSupport f
 m:Measurable f
 b:∃C,∀x,|f x|≤C
lemma Test.i (h:Test f):Integrable f dv:=by
 obtain ⟨C,hC⟩:=h.b
 exact (IntegrableOn.of_bound h.cp.measure_lt_top h.m.aestronglyMeasurable C
  (.of_forall hC)).integrable_of_forall_notMem_eq_zero fun _=> image_eq_zero_of_notMem_tsupport
lemma Test.row (h:Test f):d.Row f:=by
 obtain ⟨_,B⟩:=h.b
 exact rieszKernel_convolution_integrable_of_bounded_compact_density d.hn d.ha d.small
  h.m.aestronglyMeasurable h.cp (.of_forall B)
lemma dual (h:Integrable f dv) (k:Integrable g dv)
 (a:Measurable f) (b:∃C,∀x,|f x|≤C):
 Integrable (fun x=>f x*d.R g x) dv∧(∫x,f x*d.R g x)=∫x,g x*d.R f x:=by
 have i:Integrable (rieszNearKernel N d.a) dv:=
  (integrable_indicator_iff mbll).2
   (rieszKernel_integrableOn_ball d.hn d.ha d.small 1)
 obtain ⟨_,B⟩:=b
 have j:Integrable (Function.uncurry fun x y=>f x*(rK N d.a (x-y)*g y))
   (dv.prod dv):=by
  have u:=(k.convolution_integrand (ContinuousLinearMap.mul O O) i).bdd_mul
   (a.comp measurable_fst).aestronglyMeasurable (.of_forall fun p=>B p.1)
  have v:=(h.mul_prod k).mul_bdd
   ((rieszFarKernel_measurable N d.a).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
   (c:=rieszConstant N d.a) (by
    apply evf
    rintro ⟨x,y⟩
    change ‖rieszFarKernel N d.a (x-y)‖≤_
    unfold rieszFarKernel
    rw[indicator]
    split
    · rename_i h
      simp only[mem_compl_iff,mmB,dZ,not_lt]at h
      rw[norm_rieszKernel d.ha d.small]
      exact mLR (rieszConstant_pos d.ha d.small).le
       (roln h (sub_nonpos.2 d.small.le))
    simpa using (rieszConstant_pos d.ha d.small).le)
  refine (u.add v).congr (.of_forall ?_)
  rintro ⟨x,y⟩
  change f x*(g y*rieszNearKernel N d.a (x-y))+f x*g y*rieszFarKernel N d.a (x-y)=
   f x*(rK N d.a (x-y)*g y)
  rw[rieszKernel_eq_near_add_far]
  ring
 refine ⟨by simpa only[Function.uncurry,imul,R]using j.integral_prod_left,?_⟩
 unfold R
 simp_rw[←imul]
 rw[integral_integral_swap j]
 refine ic (.of_forall fun y=> ic (.of_forall fun x=>?_))
 dsimp only
 rw[←rieszKernel_neg _ _ (x-y),neg_sub]
 ring
end End
lemma flip {f g:X N→O} (F:End.Test f) (k:End.Test g) (a:X N):
 Integrable (fun x=>g x*(d.R f (a-x)-f (a-x))) dv∧
 (∫x,f x*(d.R g (a-x)-g (a-x)))=∫x,g x*(d.R f (a-x)-f (a-x)):=by
 let u:=fun x=>f (a-x)
 obtain ⟨C,hC⟩:=F.b
 have h:End.Test u:=⟨F.cp.comp_homeomorph (Homeomorph.subLeft a),
   F.m.comp (measurable_const.sub measurable_id),C,fun x=>hC _⟩
 have e (x):d.R u x=d.R f (a-x):=by
  unfold R
  rw[←integral_sub_left_eq_self (fun y=>rK N d.a (a-x-y)*f y) dv a]
  simp only[u,show ∀y:X N,a-x-(a-y)=-(x-y) by intro;abel,rieszKernel_neg]
 have j:=End.dual d h.i k.i h.m h.b
 have l:=End.dual d k.i h.i k.m k.b
 rw[←integral_sub_left_eq_self (fun x=>f x*(d.R g (a-x)-g (a-x))) dv a]
 simp only[sub_sub_cancel,←e,mul_sub]
 have s:=k.i.mul_bdd h.m.aestronglyMeasurable (.of_forall fun x=>hC (a-x))
 refine ⟨l.1.sub s,?_⟩
 change (∫x,u x*d.R g x-u x*g x)=∫x,g x*d.R u x-g x*u x
 simp_rw[mC (u _) (g _)]
 rw[isub j.1 s,isub l.1 s,j.2]
lemma scale (f:X N→O) {t:O} (ht:0<t) (x:X N):
 d.R (fun y=>f (t⁻¹•y)) x=t^d.a*d.R f (t⁻¹•x):=by
 have e (y:X N):x-y=t•(t⁻¹•x-t⁻¹•y):=by simp[smul_sub,ht.ne']
 unfold R
 simp_rw[e,rieszKernel_smul _ ht,mA,imul]
 have s:=Measure.integral_comp_inv_smul_of_nonneg dv
   (fun z=>rK N d.a (t⁻¹•x-z)*f z) ht.le
 simp only[smm,X,Space,finrank_euclideanSpace_fin]at s
 rw[s]
 rw[←Real.rpow_natCast,rS ht]
 field_simp
lemma stretch {f g:X N→O} (F:Integrable f dv) (G:Integrable g dv)
 (af:Measurable f) (_ag:Measurable g) (bf:∃C,∀x, |f x| ≤C) (_bg:∃C,∀x, |g x| ≤C)
 {t:O} (ht:0<t):
 (∫x,f (t⁻¹•x)*d.R g x)=t^d.a*∫x,g x*d.R f (t⁻¹•x):=by
 obtain ⟨C,hC⟩:=bf
 refine (End.dual d (F.comp_smul (inv_ne_zero ht.ne')) G
  (af.comp (continuous_const_smul t⁻¹).measurable) ⟨C,fun x=>hC _⟩).2.trans ?_
 rw[←imul]
 refine ic (.of_forall fun x=>?_ )
 dsimp only
 rw[d.scale f ht x,mLC]
namespace End
open Metric
variable {d} {f g:X N→O} {r s:O}
def src (f:X N→O) (x:X N):=max (f x-1) 0
def rem (f:X N→O) (x:X N):=f x-src f x
lemma inside (h:d.End f r) (x:X N):1<f x↔‖x‖<r:=by
 have e:‖r•d.e‖=r:=by rw[nsm,d.he,nabs,absP h.1,mO]
 rw[←h.2.2.2.2.1 _ e]
 constructor
 · intro a
   by_contra! b
   obtain l|l:=lt_or_eq_of_le (e.trans_le b)
   · exact (h.2.2.2.1 _ _ l).not_ge a.le
   exact a.ne (h.2.2.1 _ _ l)
 exact fun l=>h.2.2.2.1 _ _ (l.trans_eq e.symm)
lemma cont (h:d.End f r):Continuous (src f):=
 (h.2.1.sub cct).max cct
lemma rc (h:d.End f r):Continuous (rem f):=h.2.1.sub h.cont
lemma off (h:d.End f r) {x} (a:r≤‖x‖):src f x=0:=
 maxER (sub_nonpos.2 (not_lt.mp (mt (h.inside x).mp a.not_gt)))
lemma on (h:d.End f r) {x} (a:‖x‖<r):rem f x=1:=by
 rw[rem,src,maxEL (sub_nonneg.2 ((h.inside x).mpr a).le)]
 ring
lemma test (h:d.End f r):Test (src f):=by
 have a:HasCompactSupport (src f):=HasCompactSupport.intro (isCompact_closedBall 0 r)
  fun _ b=>h.off (by simp only[mem_closedBall,dZ,not_le]at b;exact b.le)
 exact ⟨a,h.cont.measurable,a.exists_bound_of_continuous h.cont⟩
lemma prod (h:Test f) (c:Continuous g):Integrable (fun x=>f x*g x) dv:=by
 apply (h.i.integrableOn.mul_continuousOn c.continuousOn h.cp).integrable_of_forall_notMem_eq_zero
 intro x hx
 simp[image_eq_zero_of_notMem_tsupport hx]
lemma ord (h:d.End f r) {x y} (a:‖x‖≤‖y‖):
 src f y≤ src f x∧rem f y≤rem f x:=by
 have b:f y≤f x:=a.eq_or_lt.elim (fun e=>(h.2.2.1 _ _ e).ge) (fun e=>(h.2.2.2.1 _ _ e).le)
 refine ⟨max_le_max (sub_le_sub_right b 1) le_rfl,?_⟩
 unfold rem src
 simp only[max_def];split_ifs<;>linarith
-- One comparison treats both the free boundary and its linearization.
lemma reflect (h:d.End f r) {G:X N→O} (u:Test g) (U:d.R g=G) {δ C:O}
 (D:0<δ) (I:∀x,‖x‖<r→G x-g x=C) (J:∀x,‖x‖<r+δ→C≤G x-g x)
 (OO:∀x y,‖x‖≤‖y‖→ r≤‖y‖→‖y‖<‖x‖+δ→ g y≤g x∧(‖x‖<r→ g y<g x)):
 False:=by
 let t:=min r δ/2
 have ht:0<t:=half_pos (lt_min h.1 D)
 have v:t<r:=(half_lt_self (lt_min h.1 D)).trans_le (min_le_left _ _)
 let b:=(-t)•d.e
 have B:‖b‖<δ:=by
  simpa[b,nsm,d.he,absP ht]using (half_lt_self (lt_min h.1 D)).trans_le (minR _ _)
 let p:=fun x=>g x*(rem f x-rem f (b-x))
 have A:Continuous (fun x=>rem f (b-x)):=h.rc.comp (cct.sub continuous_id)
 have pi:Integrable p dv:=prod u (h.rc.sub A)
 have E (a:X N):Integrable (fun x=> src f x*(G (a-x)-g (a-x))) dv∧
   (∫x,g x*rem f (a-x))=∫x,src f x*(G (a-x)-g (a-x)):=by
  have e:=d.flip u h.test a
  rw[U,show d.R (src f)=f from h.2.2.2.2.2]at e
  exact e
 have Z:(∫x,p x)≤0:=by
  have e:=E 0
  have ne (x):rem f (-x)=rem f x:=by simp[rem,src,h.2.2.1 (-x) x (norm_neg x)]
  simp only[zero_sub,ne]at e
  simp only[p,mul_sub]
  rw[isub (prod u h.rc) (prod u A),sub_nonpos,e.2,(E b).2]
  apply imn e.1 (E b).1
  intro x
  dsimp only
  by_cases l:‖x‖<r
  · rw[I _ (by simpa using l)]
    exact mL (J _ ((nsl _ _).trans_lt (by linarith))) (lmr _ _)
  simp[h.off (lngt l)]
 have Q (x) (k:‖x‖≤‖b-x‖):0≤p x+p (b-x)∧(‖x‖<r→ r<‖b-x‖→0<p x+p (b-x)):=by
  have e:p x+p (b-x)=(g x-g (b-x))*(rem f x-rem f (b-x)):=by simp only[p,sub_sub_cancel];ring
  rw[e]
  by_cases a:r≤‖b-x‖
  · obtain ⟨l,w⟩:=OO _ _ k a ((nsl _ _).trans_lt (by linarith))
    refine ⟨mN (sub_nonneg.2 l) (sub_nonneg.2 (h.ord k).2),fun j y=> mP (sub_pos.2 (w j)) ?_⟩
    rw[h.on j,rem,h.off a,sZ,sub_pos]
    have n:‖r•d.e‖=r:=by simp[nsm,d.he,h.1.le]
    rw[←h.2.2.2.2.1 _ n]
    exact h.2.2.2.1 _ _ (n.trans_lt y)
  have w:=lng a
  simp[h.on (k.trans_lt w),h.on w,w.not_gt]
 have nn:0≤fun x=>p x+p (b-x):=by
  intro x
  rcases le_total ‖x‖ ‖b-x‖ with k|k
  · exact (Q x k).1
  simpa[add_comm]using (Q (b-x) (by simpa using k)).1
 have L:0<(∫x,p x+p (b-x)):=by
  apply (integral_pos_iff_support_of_nonneg nn (pi.add (pi.comp_sub_left b))).2
  let S:=ball (0:X N) r∩{x|r<‖b-x‖}
  have op:IsOpen S:=isOpen_ball.inter (isOpen_lt cct (by fun_prop))
  apply lt_of_lt_of_le (op.measure_pos dv ?_) (measure_mono ?_)
  · refine ⟨(r-t/2)•d.e,?_⟩
    simp only[S,mem_inter_iff,mem_ball,dZ,mem_ofPred,b,←sub_smul,
     nsm,d.he,mO,nabs,abs_lt]
    rw[abs_of_neg (by linarith: -t-(r-t/2)<0)]
    constructor
    · constructor<;>linarith
    linarith
  rintro x ⟨l,k⟩
  have z:‖x‖<r:=by simpa using l
  exact ((Q x (z.trans k).le).2 z k).ne'
 rw[iadd pi (pi.comp_sub_left b),integral_sub_left_eq_self]at L
 linarith
lemma radius (h:d.End f r) (k:d.End g s) (l:r< s):False:=by
 refine h.reflect k.test k.2.2.2.2.2 (sp l) (C:=1) (fun x H=>k.on (H.trans l))
  (fun x H=>(k.on (x:=x) (by linarith)).ge) ?_
 intro x y a b q
 refine ⟨(k.ord a).1,fun w=>?_⟩
 have u:=k.on (x:=x) (w.trans l)
 have v:=k.on (x:=y) (by linarith)
 unfold rem at u v
 linarith[k.2.2.2.1 _ _ (w.trans_le b)]
lemma chop (r:O) (g:X N→O) (x:X N):cut g r x=if ‖x‖<r then g x else 0:=by
 simp[cut,indicator]
lemma ct (r:O) (c:Continuous g):Test (cut g r):=by
 have S:=isCompact_closedBall (0:X N) r
 obtain ⟨B,h⟩:=S.exists_bound_of_continuousOn c.continuousOn
 refine ⟨HasCompactSupport.intro S ?_,c.measurable.indicator mbll,|B|,fun x=>?_⟩
 · intro x hx
   exact inot (fun h=>hx (ball_subset_closedBall h)) _
 rw[chop]
 split
 · rename_i hx
   exact (h x (by simpa using hx.le)).trans (las _)
 simp
include d in
lemma edge {C:O} (c:Continuous g) (m:rad g)
 (v:g (r•d.e)<C):
 ∃δ:O,0<δ∧∀x,|‖x‖-r|<δ→ g x<C:=by
 have h:Continuous (fun t:O=>g (t•d.e)):=by fun_prop
 obtain ⟨δ,b,j⟩:=Metric.mem_nhds_iff.1 (h.continuousAt.preimage_mem_nhds (gnh v))
 refine ⟨δ,b,fun x hx=>?_⟩
 rw[m x (‖x‖•d.e) (by simp[nsm,d.he])]
 exact j (a:=‖x‖) (by simpa[mmB,rde]using hx)
lemma scale {t:O} (ht:0<t) (x:X N):‖t⁻¹•x‖<r↔‖x‖<t*r:=by
 rw[nsm,nabs,absP (ip ht),inv_mul_lt_iff₀ ht]
lemma shell (c:Continuous g) (m:rad g) (hr:0<r)
 (e:d.R (cut g r)=g) (Z:g (r•d.e)=0):g=0:=by
 let f:=cut g r
 let u:=cut (fun _:X N=>(1:O)) r
 have i:Test f:=ct r c
 have j:Test u:=ct r cct
 obtain ⟨B,h⟩:=i.b
 have fc:Continuous f:=c.indicator (by
  intro x hx
  rw[m x (r•d.e) (by simpa[nsm,d.he,absP hr]using frontier_ball_subset_sphere hx),Z])
 let A:=∫x,f x*f x
 have corr:Tendsto (fun t:O=>∫x,f x*g (t⁻¹•x)) (𝓝[>] 1) (𝓝 A):=by
  have L:Continuous (fun t:O=>∫x,f x*g (t•x)):=continuousOn_univ.mp
   (continuousOn_integral_of_compact_support (f:=fun t:O=>fun x=>f x*g (t•x)) i.cp
    (by unfold Function.uncurry;fun_prop)
    (fun _ x _ X=>by simp[image_eq_zero_of_notMem_tsupport X]))
  have H:=L.continuousAt.comp (tendsto_inv₀ (one_ne_zero:(1:O)≠0))
  have B:A=∫x,f x*g x:=by
   refine ic (.of_forall fun x=>?_ )
   simp only[f,chop]
   split<;> simp
  rw[B]
  simpa[fcd]using H.mono_left (nhdsWithin_le_nhds (s:=Ioi 1))
 have k (ε:O) (he:0<ε):d.a*A≤(N:O)*(B*ε*(∫x,u x)):=by
  obtain ⟨δ,hδ,b⟩:=edge (d:=d) (r:=r) c.abs (show rad (fun x=>|g x|) from fun x y h=>congrArg _ (m x y h))
   (show |g (r•d.e)|<ε by simpa[Z])
  have H:∀ᶠ t in 𝓝[>] (1:O),t*r<r+δ:=
   ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const r).eventually
    (gnh (by simpa))
  have P:=(dpow (p:=d.a) (x:=1) (Or.inl one_ne_zero)).tendsto_slope
  have Q:=(hasDerivAt_pow N (1:O)).tendsto_slope
  simp only[Real.one_rpow,one_pow,mO]at P Q
  apply tot
   ((P.mono_left (nhdsGT_le_nhdsNE _)).mul corr)
   ((Q.mono_left (nhdsGT_le_nhdsNE _)).mul_const _)
  filter_upwards[H,self_mem_nhdsWithin]with t ht h1
  have o:1<t:=h1
  have p:0<t:=zt.trans o
  have l:Integrable (fun x=>f (t⁻¹•x)*g x) dv:=
   prod ⟨i.cp.comp_smul (inv_ne_zero p.ne'),i.m.comp (continuous_const_smul t⁻¹).measurable,
    B,fun _=>h _⟩ c
  have w:Integrable (fun x=>f x*g (t⁻¹•x)) dv:=
   prod i (c.comp (continuous_const_smul t⁻¹))
  have J:=j.i.comp_smul (inv_ne_zero p.ne')
  have E:=imn (l.sub w) ((J.sub j.i).const_mul (B*ε)) (by
   intro x
   simp only[psb,u,f,chop,scale p]
   by_cases a:‖x‖<r
   · simp[a,show ‖x‖<t*r by nlinarith,mC (g x)]
   by_cases z:‖x‖<t*r
   · simp only[ite_eq_left z,ite_eq_right a,zm,sZ,mO]
     have l:=h (t⁻¹•x)
     rw[show f=cut g r from rfl,chop,ite_eq_left ((scale p x).2 z)]at l
     refine (las _).trans ?_
     rw[abm]
     exact mul_le_mul l (b x (by rw[abs_lt];constructor<;>linarith)).le
       (absN _) ((absN _).trans l)
   simp[a,z])
  have V:=Measure.integral_comp_inv_smul_of_nonneg dv u p.le
  simp only[X,Space,finrank_euclideanSpace_fin,smm]at V
  have W:=d.stretch i.i i.i i.m i.m i.b i.b p
  have ef:d.R f=g:=e
  rw[ef]at W
  simp only[psb]at E
  rw[isub l w,imul,isub J j.i,W,V]at E
  simp only[slope_def_field,Real.one_rpow,one_pow]
  rw[dmq,dmq]
  apply (div_le_div_iff_of_pos_right (sp o)).2
  change (_-1)*(∫x,f x*g (t⁻¹•x))≤_
  linarith only[E]
 have h0:d.a*A≤0:=by
  have L:=((tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Ioi 0) (a:=(0:O)))).const_mul B).mul_const (∫x,u x)
  simpa using ge_of_tendsto (L.const_mul (N:O))
   (show ∀ᶠ ε in 𝓝[>] (0:O),d.a*A≤_ from Eventually.mono self_mem_nhdsWithin k)
 have t:=i.i.mul_bdd i.m.aestronglyMeasurable (.of_forall h)
 have nn:0≤fun x=>f x*f x:=fun _=> mul_self_nonneg _
 have a:A=0:=le_antisymm (nonpos_of_mul_nonpos_right h0 d.ha)
  (iN nn)
 have z:=(integral_eq_zero_iff_of_nonneg nn t).mp a
 rw[←show d.R f=g from e]
 funext x
 apply integral_eq_zero_of_ae
 filter_upwards[z]with y Y
 simp[mul_self_eq_zero.mp Y]
lemma trace (h:d.End f r) (c:Continuous g) (m:rad g) (e:d.R (cut g r)=g):
 g (r•d.e)≤0:=by
 by_contra! a
 obtain ⟨δ,hδ,p⟩:=edge (d:=d) (r:=r) c.neg (show rad (-g) from fun x y l=>congrArg Neg.neg (m _ _ l))
  (show (-g) (r•d.e)<0 from neg_neg_of_pos a)
 refine h.reflect (ct r c) e hδ (C:=0) (fun x l=>by simp[chop,l]) ?_ ?_
 · intro x l
   rw[chop]
   split
   · simp
   rw[sZ]
   exact (neg_lt_zero.mp (p _ (by rw[abs_lt];constructor<;>linarith))).le
 intro x y o b l
 rw[chop,chop,ite_eq_right b.not_gt]
 by_cases a:‖x‖<r
 · have w:0<g x:=neg_lt_zero.mp (p _ (by rw[abs_lt];constructor<;>linarith))
   simp[a,w,w.le]
 simp[a]
end End
lemma End.ker {f g:X N→O} {r:O} (F:d.End f r) (C:Continuous g) (hr:rad g)
 (he:d.R (cut g r)=g):g=0:=by
 apply End.shell C hr F.1 he
 have n:d.R (cut (-g) r)= -g:=by
  funext x
  rw[Pi.neg_apply,←congrFun he x]
  unfold R
  rw[←integral_neg]
  refine ic (.of_forall fun y=>?_)
  by_cases a:‖y‖<r<;> simp[End.chop,a]
 exact le_antisymm (F.trace C hr he) (neg_nonpos.mp
  (F.trace C.neg (fun _ _ a=>congrArg Neg.neg (hr _ _ a)) n))
lemma End.eq {f g:X N→O} {r s:O} (F:d.End f r) (G:d.End g s):f=g:=by
 obtain l|rfl|l:=lt_trichotomy r s
 · exact (F.radius G l).elim
 · apply sub_eq_zero.mp
   apply End.ker d F (F.2.1.sub G.2.1) (fun x y h=>congrArg₂ (·-·) (F.2.2.1 x y h) (G.2.2.1 x y h))
   have a:cut (f-g) r=End.src f-End.src g:=by
    funext x
    rw[End.chop,psb]
    split
    · rename_i h
      have u:=F.on h
      have v:=G.on h
      dsimp[End.rem]at u v
      rw[psb];linarith
    rename_i h
    simp[F.off (lngt h),G.off (lngt h)]
   rw[a]
   funext x
   rw[psb,←congrFun (show d.R (End.src f)=f from F.2.2.2.2.2) x,
    ←congrFun (show d.R (End.src g)=g from G.2.2.2.2.2) x]
   simp only[R,psb,mul_sub,isub (F.test.row d x) (G.test.row d x)]
 exact (G.radius F l).elim
lemma young {r θ a b:O} (hr:θ<r) (h:0<θ) (A:0≤a) (B:0<b):
 a*b^θ≤a^(r/(r-θ))+b^r:=by
 have l:0<r-θ:=sp hr
 have p:=h.trans hr
 have g:Real.HolderConjugate (r/(r-θ)) (r/θ):=
  ⟨by field_simp;ring,by positivity,by positivity⟩
 have j:=Real.young_inequality_of_nonneg A (rn B.le θ) g
 rw[←rM B.le,md _ h.ne']at j
 exact j.trans (add_le_add (div_le_self (by positivity) g.lt.le) (div_le_self (by positivity) g.symm.lt.le))
lemma kp {p:O} (h:((N:O)-d.a)*p<N) (r:O):
 IntegrableOn (fun x:X N=>rK N d.a (0-x)^p) (Metric.ball 0 r) dv:=by
 refine integrableOn_ball_of_norm_le_rpow (C:=rieszConstant N d.a^p)
  (by simpa[X,Space]using d.hn) (α:=((N:O)-d.a)*p) (by simpa[X,Space]using h) ?_
  (((rieszKernel_measurable _ _).comp (measurable_const.sub measurable_id)).pow_const p).aestronglyMeasurable
 filter_upwards with x
 have A:=rkn d.ha d.small (0-x)
 rw[n0 (rn A _),←n0 A,
     norm_rieszKernel d.ha d.small,rMu (rieszConstant_pos d.ha d.small).le (by positivity),
     ←rM (by positivity),zero_sub,norm_neg,←neg_mul,neg_sub]
-- Uniform bounds via local estimates and a truncated Pohozaev identity.
lemma peak {r v R C:O} (hr:1≤r) (hv:0<v) (U:v≤1) (L:(1-v)*(N:O)<d.a*r) (_hR:0<R):
 ∃M:O,∀t z,d.Sol t z→t.val<1→v≤d.n t→
 (∫x in Metric.ball (0:X N) R,d.ρ t z x^r)≤C→
 (∫x in (Metric.ball (0:X N) R)ᶜ,rK N d.a (0-x)*d.ρ t z x)≤C→
 d.ρ t z 0≤M:=by
 obtain ⟨θ,hθ,u⟩:=exists_between (show 1-v< min 1 (d.a*r/N) from
   lt_min (by linarith) ((lt_div_iff₀ d.zeroP).mpr L))
 have a:0<θ:=by linarith
 obtain ⟨j,l⟩:=lmi u
 have b:θ<r:=j.trans_le hr
 have e:=(lt_div_iff₀ d.zeroP).mp l
 let p:=r/(r-θ)
 have k:=d.kp (p:=p) (by unfold p;rw[←mdA,divLT (sp b)];linarith) R
 let B:=Metric.ball (0:X N) R
 let K (x:X N):=rK N d.a (0-x)
 let F:=∫x in B,K x^p
 obtain ⟨M,hM⟩:=eventually_atTop.1 ((tendsto_rpow_atTop
  (show 0<v-(1-θ) by linarith)).eventually (eventually_gt_atTop (F+C+|C|)))
 refine ⟨max M 1,?_⟩
 intro t z Z ht hh hi ho
 let f:=d.ρ t z
 have fp (x):0<f x:=(d.elaw ht Z x).1
 have fm (x):f x≤f 0:=by
  by_cases H:x=0
  · exact H ▸ le_rfl
  exact d.Aan t (Z.2.2.1 _ _ (by simpa using npi.mpr H)).le
 by_contra! H
 have m:1<f 0:=(lmr _ _).trans_lt H
 have A:=hM (f 0) ((maxL _ _).trans H.le)
 rw[rS (fp _),lt_div_iff₀ (rP (fp _) _)]at A
 have I:IntegrableOn (fun x=>f x^r) B dv:=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall (0:X N) R)
   ((d.rc t z).rpow_const (fun x=>Or.inl (fp x).ne')).continuousOn).mono_set Metric.ball_subset_closedBall
 let P:=f 0^(1-θ)
 have T':1≤P:=Real.one_le_rpow m.le (by linarith)
 have S:(∫x in B,K x*f x)≤(F+C)*P:=by
  refine (imn (d.rr t z 0).integrableOn ((k.add I).mul_const P) ?_).trans ?_
  · intro x
    change K x*f x≤(K x^p+f x^r)*P
    have h1:=fp x
    have h0:0≤K x:=rkn d.ha d.small _
    calc
     _=K x*f x^θ*f x^(1-θ):=by rw[mA,←rA (fp x),add_sub_cancel,ro]
     _≤_:=mul_le_mul (young b a h0 (fp x)) (rle (fp x).le (fm x)
          (by linarith)) (by positivity) (by positivity)
  · rw[imc,integral_add' k I]
    exact mR (add_le_add_right hi _) (by linarith)
 have G:f 0^v≤∫x,K x*f x:=
  (rLE m.le hh).trans
   ((aL (rn (fp _).le _)).trans_eq
    ((d.elaw ht Z 0).2.trans (congrFun Z.2.1 0).symm))
 rw[←integral_add_compl (s:=B) mbll (d.rr t z 0)]at G
 exact A.not_ge (G.trans ((add_le_add S (ho.trans ((las _).trans
   (le_mul_of_one_le_right (absN _) T')))).trans_eq (am _ _ _).symm))
open Slide015 (quarter quarter_pos quarter_at)
lemma low {t:T} {z:E} (ht:t.val<1) (h:d.Sol t z) (x:X N) (_hx:0<‖x‖):
 rieszConstant N d.a*(2*‖x‖)^(d.a-N)*(∫y in Metric.ball (0:X N) ‖x‖,d.ρ t z y)≤d.V z x:=by
 have H y:=(d.elaw ht h y).1.le
 rw[←imul,←h.2.1]
 refine (setIntegral_mono_on ((d.ri t z).const_mul _).integrableOn (d.rr t z x).integrableOn
  mbll ?_).trans (sli (d.rr t z x) (evf
    fun y=> mN (rkn d.ha d.small _) (H y)))
 intro y Y
 have e:‖y‖<‖x‖:=mbz Y
 have u:=sub_ne_zero.mpr (show x≠y from fun E=>e.ne (congrArg norm E.symm))
 rw[rieszKernel_eq_of_ne_zero _ _ u]
 exact mR (mL
   (rleN (npi.mpr u)
    ((nsl _ _).trans (by linarith)) (snp d.small.le))
   (rieszConstant_pos d.ha d.small).le) (H _)
lemma inside {t:T} {z:E} (h:d.Sol t z) (x:X N) (hx:0<‖x‖) (r:O) (hr:0≤r)
 (hrp:∀x,0<d.ρ t z x):
 ‖x‖^(N:O)*quarter N*d.ρ t z x^r≤∫y in Metric.ball (0:X N) ‖x‖,d.ρ t z y^r:=by
 have i:IntegrableOn (fun y=>d.ρ t z y^r) (Metric.ball (0:X N) ‖x‖) dv:=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
   ((d.rc t z).rpow_const (fun y=>Or.inl (hrp y).ne')).continuousOn).mono_set Metric.ball_subset_closedBall
 rw[←quarter_at _ hx,←smm,←setIntegral_const]
 exact setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) i mbll
  fun y Y=>rle (hrp x).le
   (d.Aan t (h.2.2.1 _ _ (mbz Y)).le) hr
lemma tiny (δ:O) (hδ:0<δ):∃R:O,0<R∧∀t z,d.Sol t z→t.val<1→
 ∀x,R≤‖x‖→d.ρ t z x≤δ:=by
 let A:=rieszConstant N d.a*(2:O)^(d.a-N)*quarter N
 have ha:0<A:=mP (mP (rieszConstant_pos d.ha d.small) (by positivity)) (quarter_pos _)
 obtain ⟨R,hR⟩:=eventually_atTop.1 (((tendsto_rpow_atTop d.ha).const_mul_atTop ha).eventually
   (eventually_gt_atTop (2*(1/δ+1))))
 refine ⟨max R 1,by positivity,?_⟩
 intro t z h ht x hx
 have X:=zt.trans_le ((lmr _ _).trans hx)
 have u (y):=(d.elaw ht h y).1
 have i:=d.inside h x X 1 zl u
 simp only[ro]at i
 have c:=rieszConstant_pos d.ha d.small
 have b:A*‖x‖^d.a*d.ρ t z x≤d.V z x:=by
  refine ltr (le_of_eq ?_) ((mL i
   (show 0≤rieszConstant N d.a*(2*‖x‖)^(d.a-N) by positivity)).trans (d.low ht h x X))
  unfold A
  rw[rMu (by norm_num) X.le,rS X]
  field_simp
 by_contra! e
 have f:=u x
 have g (s:O) (p:0< s) (q:s≤1):d.ρ t z x^s≤(1/δ+1)*d.ρ t z x:=by
  rcases le_total 1 (d.ρ t z x) with M|M
  · exact (rLE M q).trans (by rw[ro];nlinarith[dP one_pos hδ])
  · refine (Real.rpow_le_one f.le M p.le).trans ?_
    rw[am,dmq,om];linarith[(one_lt_div hδ).mpr e]
 obtain ⟨p,q,v,w⟩:=d.mc ht
 have L0:=g _ p ((q.trans d.base.2.1.le).trans d.hv)
 have J:=g _ (d.base.1.trans_le v) w
 have F:=tR (hR ‖x‖ ((maxL _ _).trans hx)) f
 rw[←(d.elaw ht h x).2,L]at b
 linarith
namespace Pay
lemma order {d:D N} {t:T} {z:E} (h:d.Sol t z) (x y:X N) (l:‖y‖≤‖x‖):d.V z x≤d.V z y:=by
 rcases l.eq_or_lt with e|e
 · simp[V,e]
 exact (h.2.2.1 y x e).le
lemma sh {c:O} (p:1<c) (x:X N):‖c⁻¹•x‖≤‖x‖:=by
 rw[nsm,n0 (ip (zt.trans p)).le]
 exact mul_le_of_le_one_left (nN x) (inv_lt_one_of_one_lt₀ p).le
lemma curve {t:T} {z:E} (h:d.Sol t z):
 ∃ (y:ℕ→E) (u c:ℕ→O),Tendsto y atTop (𝓝 z)∧
  (∀n,0<u n)∧(∀n,d.K t (y n)=(1+u n)•y n)∧
  (∀n x,d.V z x≤d.V (y n) x)∧(∀i,1<c i)∧Tendsto c atTop (𝓝 1)∧
  ∀i x,d.V (y i) x=d.V z ((c i)⁻¹•x):=by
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
 refine ⟨y,fun n=>a n-1,c,?_,fun n=> sp (ap n),?_,?_,p,l,eq⟩
 · have h0:Tendsto b atTop (𝓝 z):=by
     nth_rw 1 [←d.fixed h]
     apply d.boxcv bb H G
     exact evf fun x=>(d.rc t z).continuousAt.tendsto.comp (by
       simpa using (l.inv₀ one_ne_zero).smul_const x)
   have h1:Tendsto a atTop (𝓝 1):=by simpa using l.rpow_const (p:=d.a) (.inl one_ne_zero)
   simpa using (h1.inv₀ one_ne_zero).smul h0
 · intro n
   have e:d.ρ t (y n)=F n:=funext fun x=>congrArg (d.A t) (eq n x)
   rw[K,e,add_sub_cancel]
   exact (smul_inv_smul₀ (ap' n).ne' (b n)).symm
 · intro n x
   rw[eq]
   exact order h _ _ (sh (p n) _)
variable {f V g:X N→O}
lemma power {x y k:O} (hx:0≤x) (Y:0≤y) (K:0<k):
 (y-x)*x^k≤y*y^k/(k+1)-x*x^k/(k+1):=by
 have g:Real.HolderConjugate (k+1) ((k+1)/k):=
   ⟨by field_simp;ring,by positivity,by positivity⟩
 have h:=Real.young_inequality_of_nonneg Y (rn hx k) g
 rw[←rM hx,md _ K.ne',
    Real.rpow_add_of_nonneg hx K.le zl,
    Real.rpow_add_of_nonneg Y K.le zl,ro,ro]at h
 field_simp at h ⊢
 linarith
lemma ratio {a D G M n C:O} {r δ:ℕ→O} (p:∀i,1<r i)
 (l:Tendsto r atTop (𝓝 1)) (g:Tendsto δ atTop (𝓝 C))
 (h:∀i,let t:=r i
  (1+t^a)*((t^n-1)*(G-δ i*M))≤(t^(n+a)-1)*D∧
  (t^(n+a)-1)*D≤(1+t^a)*((t^n-1)*(G+δ i*M))):
 (n+a)*D≤2*n*(G+C*M)∧2*n*(G-C*M)≤(n+a)*D:=by
 have S (u:O):Tendsto (fun i=>(r i^u-1)/(r i-1)) atTop (𝓝 u):=by
   have w:Tendsto r atTop (𝓝[≠] 1):=tendsto_nhdsWithin_iff.mpr
     ⟨l,.of_forall fun i=>(p i).ne'⟩
   simpa[fcd,slope_def_field] using
    (dpow (x:=1) (p:=u) (.inl one_ne_zero)).tendsto_slope.comp w
 have z:Tendsto (fun i=>1+r i^a) atTop (𝓝 2):=by
   simpa[one_add_one_eq_two]using (l.rpow_const (p:=a) (.inl one_ne_zero)).const_add 1
 have e:=g.mul_const M
 have X:=(S (n+a)).mul_const D
 have Y:=z.mul (S n)
 constructor
 · exact tot X (Y.mul (e.const_add G))
    (evf fun i=>by
      convert div_le_div_of_nonneg_right (h i).2 (sp (p i)).le using 1<;>ring)
 · exact tot (Y.mul (e.const_sub G)) X
    (evf fun i=>by
      convert div_le_div_of_nonneg_right (h i).1 (sp (p i)).le using 1<;>ring)
lemma vir {a M C:O} (c:Measurable V) (Vb:∀x,‖V x‖≤M)
 {r δ:ℕ→O} (p:∀i,1<r i) (l:Tendsto r atTop (𝓝 1)) (g0:Tendsto δ atTop (𝓝 C))
 (F:Integrable f) (G:Integrable g)
 (h:∀i x,let y:=(r i)⁻¹•x
   ∀w,w=V x∨w=V y→
   (g y-g x)-(f y-f x)*δ i≤(f y-f x)*w∧
   (f y-f x)*w≤(g y-g x)+(f y-f x)*δ i)
 (k:∀r:O,0<r→(∫x,f (r⁻¹•x)*V x)=r^a*∫x,f x*V (r⁻¹•x)):
 ((N:O)+a)*(∫x,f x*V x)≤2*N*((∫x,g x)+C*(∫x,f x))∧
 2*N*((∫x,g x)-C*(∫x,f x))≤((N:O)+a)*(∫x,f x*V x):=by
 refine ratio (M:=∫x,f x) p l g0 fun i=>?_
 have hr:=p i
 let ε:=δ i
 let r:=r i
 have R:0<r:=zt.trans hr
 have r0:=inv_ne_zero R.ne'
 let S:=fun x:X N=>r⁻¹•x
 have eq (l:X N→O):(∫x,l (S x))=r^(N:O)*(∫x,l x):=by
  simpa[S,X,Space,finrank_euclideanSpace] using
    Measure.integral_comp_inv_smul_of_nonneg dv l R.le
 have M {l:X N→O} (L:Integrable l):=
  Integrable.mul_bdd L c.aestronglyMeasurable (evf Vb)
 have J {l:X N→O} (L:Integrable l):Integrable (fun x=>l x*V (S x)):=Integrable.mul_bdd L
   ((c.comp (show Measurable S by unfold S;fun_prop)).aestronglyMeasurable)
   (evf fun x=>Vb (S x))
 have da:Integrable (fun x=>f (S x)-f x):=(F.comp_smul r0).sub F
 have dg:Integrable (fun x=>g (S x)-g x):=(G.comp_smul r0).sub G
 let A:=∫x,(f (S x)-f x)*V x
 let B:=∫x,(f (S x)-f x)*V (S x)
 have bound (w:X N→O) (wi:Integrable (fun x=>(f (S x)-f x)*w x))
     (W:∀x,w x=V x∨w x=V (S x)):
   (r^(N:O)-1)*((∫x,g x)-ε*(∫x,f x))≤(∫x,(f (S x)-f x)*w x)∧
   (∫x,(f (S x)-f x)*w x)≤(r^(N:O)-1)*((∫x,g x)+ε*(∫x,f x)):=by
   have e:=da.mul_const ε
   have a:=imn (dg.sub e) wi (fun x=>(h i x _ (W x)).1)
   have b:=imn wi (dg.add e) (fun x=>(h i x _ (W x)).2)
   simp only[psb,pad]at a b
   rw[isub dg e]at a
   rw[iadd dg e]at b
   rw[isub (G.comp_smul r0) G,imc,
     isub (F.comp_smul r0) F,eq,eq]at a b
   constructor<;>linarith only[a,b]
 have id:A+r^a*B=(r^((N:O)+a)-1)*(∫x,f x*V x):=by
  unfold A B
  simp_rw[sub_mul]
  rw[isub (M (F.comp_smul r0)) (M F),isub (J (F.comp_smul r0)) (J F),
    eq (fun x=>f x*V x),k r R,rA R]
  ring
 dsimp only
 rw[←id]
 have e:=rP R a
 have a:=bound V (M da) (fun _=>Or.inl rfl)
 have b:=bound _ (J da) (fun _=>Or.inr rfl)
 unfold A B
 constructor<;>linarith only[a.1,a.2,mL b.1 e.le,mL b.2 e.le]
variable {d} {t:T} {z:E}
def J (f:X N→O) (k:O) (x:X N):=f x*f x^k
lemma ij (d:D N) (t:T) (z:E) {k:O} (K:0<k):Integrable (J (d.ρ t z) k):=by
 obtain ⟨C,hC⟩:=d.rbd t z
 exact (d.ri t z).mul_bdd ((d.rc t z).measurable.pow_const _).aestronglyMeasurable
   (c:=C^k) (evf fun x=>by
     rw[nabs]
     exact (Real.abs_rpow_le_abs_rpow _ _).trans (rle (absN _) (hC x) K.le))
def T0 (d:D N):=((N:O)+d.a)/(2*N)
def P0 (d:D N) (t:T) (x:O):=x*x^(d.m t)/(d.m t+1)+x*x^(d.n t)/(d.n t+1)
lemma PI (d:D N) (t:T) (z:E) (ht:t.val<1):Integrable (fun x=>P0 d t (d.ρ t z x)):=
 ((ij d t z (d.mc ht).1).div_const _).add
  ((ij d t z (d.base.1.trans_le (d.mc ht).2.2.1)).div_const _)
lemma VI (d:D N) (t:T) (z:E):Integrable (fun x=>d.ρ t z x*d.V z x):=
 (d.ri t z).mul_bdd (d.Vc z).aestronglyMeasurable
   (c:=‖z‖) (evf fun x=>by simpa using d.Vsmall z x)
lemma lock (h:d.Sol t z) (ht:t.val<1) {S:Set (X N)} (s:MeasurableSet S) {C:O}
 (q:∀x y,‖y‖≤‖x‖→x∈S→y∈S)
 (w:∀x,d.V z x-d.R (S.indicator (d.ρ t z)) x≤C)
 (a:∀x,d.V z x-S.indicator (d.V z) x≤C):
 let A:=∫x in S,d.ρ t z x*d.V z x
 let B:=∫x in S,P0 d t (d.ρ t z x)
 let M:=∫x in S,d.ρ t z x
 T0 d*A≤B+2*C*M∧B≤T0 d*A+C*M:=by
 let f:=S.indicator (d.ρ t z)
 let g:=fun x=>P0 d t (f x)
 have pm:=(d.mc ht).1
 have pn:=d.base.1.trans_le (d.mc ht).2.2.1
 have F:Integrable f:=(d.ri t z).indicator s
 have mf:Measurable f:=(d.rc t z).measurable.indicator s
 have p0 (x):0≤d.ρ t z x:=(d.elaw ht h x).1.le
 have pf:∀x,0≤f x:=indicator_nonneg fun x _=>p0 x
 have ef:f≤d.ρ t z:=indicator_le_self' fun x _=>p0 x
 have b:∃C,∀x, |f x| ≤C:=by
   obtain ⟨M,L⟩:=d.rbd t z
   exact ⟨M,fun x=>by rw[abs0 (pf x)];exact (ef x).trans ((las _).trans (L x))⟩
 have eg:g=S.indicator (fun x=>P0 d t (d.ρ t z x)):=by
   ext x
   by_cases a:x∈S<;> simp[g,P0,f,a]
 have GI:Integrable g:=eg.symm ▸ (PI d t z ht).indicator s
 have bv (x):0≤d.R f x∧d.R f x≤d.V z x:=by
   have P (x y:X N):=rkn d.ha d.small (x-y)
   rw[←h.2.1]
   have Q y:=mN (P x y) (pf y)
   exact ⟨iN Q,integral_mono_of_nonneg (evf Q) (d.rr t z x)
     (evf fun y=> mL (ef y) (P x y))⟩
 have mv:Measurable (d.R f):=by
   apply StronglyMeasurable.measurable
   apply StronglyMeasurable.integral_prod_right
   exact (((rieszKernel_measurable _ _).comp (measurable_fst.sub measurable_snd)).mul
     (mf.comp measurable_snd)).stronglyMeasurable
 obtain ⟨y,_,r,u,_,_,_,p,l,eq⟩:=curve d h
 have g0:Tendsto (fun i=>‖y i-z‖+C) atTop (𝓝 C):=by
   simpa using (tendsto_iff_norm_sub_tendsto_zero.mp u).add_const C
 have vb (x):‖d.R f x‖≤‖z‖:=by
   rw[nabs,abs0 (bv x).1]
   exact (bv x).2.trans ((las _).trans (d.Vsmall _ _))
 suffices H:((N:O)+d.a)*(∫x,f x*d.R f x)≤2*N*((∫x,g x)+C*(∫x,f x))∧
   2*N*((∫x,g x)-C*(∫x,f x))≤((N:O)+d.a)*(∫x,f x*d.R f x) by
  have u:=F.mul_bdd mv.aestronglyMeasurable (evf vb)
  have v:Integrable (fun x=>f x*d.V z x):=by
    exact F.mul_bdd (d.Vc z).aestronglyMeasurable (c:=‖z‖) (.of_forall fun x=>by simpa using d.Vsmall z x)
  have a:=imn u v fun x=> mL (bv x).2 (pf x)
  have b:=imn (v.sub u) (F.mul_const C) fun x=>by
    simpa[←mul_sub]using mL (w x) (pf x)
  simp only[psb]at b
  rw[isub v u,imc]at b
  dsimp only
  rw[←integral_indicator s,←integral_indicator s,←integral_indicator s,←eg]
  simp only[indicator_mul_left]
  have n:=d.zeroP
  have p:=d.ha
  unfold T0
  constructor
  · rw[dmq,divLE (by positivity)]
    linarith only[H.1,mL b (show 0≤(N:O)+d.a by positivity),
      mR (le_of_lt d.small) (show 0≤(∫x,f x)*C by linarith only[a,b])]
  · rw[←sub_le_iff_le_add,dmq,ld (by positivity)]
    linarith only[H.2,mL a (show 0≤(N:O)+d.a by positivity)]
 refine vir mv vb p l g0 F GI ?_ (fun _ hr=>d.stretch F F mf mf b b hr)
 intro i x v W hw
 have e:=sh (p i) x
 have yy:=order h x v e
 have ff:f x≤f v:=by
   by_cases X:x∈S
   · unfold f
     rw[imem X,imem (q x v e X)]
     exact d.Aan t yy
   rw[show f x=0 from inot X _]
   exact pf v
 have H (x):d.L t (f x)=S.indicator (d.V z) x:=by
   by_cases X:x∈S
   · simpa[f,X]using (d.elaw ht h x).2
   simp[f,X,L,rZ pm.ne',rZ pn.ne']
 have D:d.V z v-d.V z x≤‖y i-z‖:=by
   unfold v
   rw[←eq,show d.V (y i) x-d.V z x=d.V (y i-z) x by simp[V,D.P,sub_mul]]
   exact (las _).trans (d.Vsmall _ _)
 have U:W≤d.L t (f x)+(‖y i-z‖+C)∧d.L t (f v)-(‖y i-z‖+C)≤W:=by
   rw[H,H]
   have P:S.indicator (d.V z) v≤d.V z v:=indicator_le_self' (fun u _=>(h.2.2.2 u).le) v
   rcases hw with rfl|rfl<;>constructor<;>
     linarith only[P,a x,w x,w v,(bv v).2,(bv x).2,D,yy]
 have h1:=mL U.1 (snn0 ff)
 have h2:=mL U.2 (snn0 ff)
 unfold L at h1 h2
 unfold g P0
 have X:=pf x
 have Y:=pf v
 constructor<;>linarith only[h1,h2,power X Y pm,power X Y pn,power Y X pm,power Y X pn]
open Metric
lemma shell (d:D N) {r:O} (hr:0<r):
 ∃C:O,0<C∧∀t z,d.Sol t z→t.val<1→(∀x,r≤‖x‖→d.ρ t z x≤1)→
 let f:=d.ρ t z
 let S:=ball (0:X N) (2*r)
 (∫x in S,f x)≤C∧
 (∀x,(∫y in Sᶜ,rK N d.a (x-y)*f y)≤C)∧
 (∀x,d.V z x-d.R (S.indicator f) x≤C)∧
 (∀x,d.V z x-S.indicator (d.V z) x≤C):=by
 let a:=d.a-(N:O)
 let c:=rieszConstant N d.a
 have hc:0<c:=rieszConstant_pos d.ha d.small
 have A:a≤0:=snp d.small.le
 let b:=c*(2*(2*r))^a
 have B:0<b:=by unfold b;positivity
 let l:=(1/3:O)^a
 have hl:0<l:=by unfold l;positivity
 let C:=2/b+2*l+2
 have cb:0<2/b:=by positivity
 have C2:2≤C:=by unfold C;linarith
 refine ⟨C,by unfold C;positivity,?_⟩
 intro t z h ht hs f S
 let u:=r•d.e
 let v:=(2*r)•d.e
 have U:‖u‖=r:=by simpa[absP hr]using d.rs r
 have hv:‖v‖=2*r:=by simpa[absP (show 0<2*r by positivity)]using d.rs (2*r)
 let K:=rK N d.a
 have ep (x):0<f x:=(d.elaw ht h x).1
 have sm (x:X N) (q:r≤‖x‖):d.V z x≤2:=by
   rw[←(d.elaw ht h x).2,L]
   have X (k:O) (hk:0<k):f x^k≤1:=Real.rpow_le_one (ep x).le (hs x q) hk.le
   exact (add_le_add (X _ (d.mc ht).1) (X _ (d.base.1.trans_le (d.mc ht).2.2.1))).trans (by norm_num)
 have bound (x:X N) (q:r≤‖x‖) (s:Set (X N)):
    (∫y in s,K (x-y)*f y)≤2:=by
  refine (sli (d.rr t z x) (evf fun y=>
    mN (rkn d.ha d.small _) (ep y).le)).trans ?_
  exact (congrFun h.2.1 x).le.trans (sm x q)
 have e (x:X N):(∫y in Sᶜ,K (x-y)*f y)≤C:=by
   by_cases q:r≤‖x‖
   · exact (bound x q _).trans C2
   have g:=mL (bound u U.ge Sᶜ) hl.le
   rw[←imul]at g
   refine ltr ?_ (g.trans (show l*2≤C by unfold C;linarith))
   apply setIntegral_mono_on (d.rr t z x).integrableOn ((d.rr t z u).const_mul l).integrableOn
     mbll.compl
   intro y Y
   simp only[mem_compl_iff,mem_ball,dZ,not_lt]at Y
   have uy:0<‖u-y‖:=by linarith[norm_sub_norm_le y u,norm_sub_rev y u]
   rw[←mA]
   apply mR _ (ep y).le
   rw[rieszKernel_eq_norm_rpow d.small]
   dsimp
   change c*‖x-y‖^a≤l*(c*‖u-y‖^a)
   rw[mLC,show l*‖u-y‖^a=(1/3*‖u-y‖)^a by
     exact (rMu (by norm_num) uy.le).symm]
   exact mL (rleN (by positivity)
     (by linarith[nsl u y,norm_sub_norm_le y x,norm_sub_rev y x]) A) hc.le
 refine ⟨?_,e,?_,?_⟩
 · apply ltr _ (show 2/b≤C by unfold C;linarith)
   rw[ld B,mC]
   have low:=d.low ht h v (by rw[hv];positivity)
   rw[hv]at low
   exact low.trans (sm v (by linarith))
 · intro x
   have a:=integral_add_compl (s:=S) mbll (d.rr t z x)
   rw[show d.V z x=∫y,K (x-y)*f y from (congrFun h.2.1 x).symm,←a]
   rw[R,show (fun y=>rK N d.a (x-y)*S.indicator f y)=S.indicator (fun y=>K (x-y)*f y)
      from funext fun _=>(indicator_mul_right S (fun y=>K (x-y)) f).symm,integral_indicator mbll]
   linarith only[e x]
 · intro x
   by_cases g:x∈S
   · rw[imem g];linarith
   rw[inot g,sZ]
   exact (sm x (by simp[S]at g;linarith)).trans C2
lemma powbd {x k l:O} (e:0<x) (q:x≤l) (pk:0<k) (u:k≤1):x^k≤l+1:=by
 rcases le_total x 1 with a|a
 · linarith[Real.rpow_le_one e.le a pk.le]
 have g:=rLE a u
 rw[ro]at g
 linarith
lemma rates (d:D N):
 ∃k δ M:O,0<k∧0<δ∧δ≤1∧0<M∧∀ {t:T},t.val<1→∀x:O,0<x→
  P0 d t x≤(T0 d-k)*(x*d.L t x)+M*x∧
  (x≤δ→(T0 d+k)*(x*d.L t x)≤P0 d t x):=by
 have hn:=d.zeroP
 have u:=d.hu
 have v:=d.base.1
 let T:=T0 d
 let K (x:O):=1/(x+1)
 have p:0<K d.u-T:=sp (by unfold T T0 K;field_simp;linarith[d.h1])
 have q:0<T-K d.v:=sp (by unfold T T0 K;field_simp;linarith[d.h2])
 let k:=min (K d.u-T) (T-K d.v)/2
 have pk:0<k:=by unfold k;positivity
 have g:=sp d.base.2.1
 let δ:=min 1 (k^((d.v-d.u)⁻¹))
 have pδ:0<δ:=by unfold δ;positivity
 have eδ:δ≤1:=min_le_left ..
 have l:δ^(d.v-d.u)≤k:=(rle pδ.le (minR ..) g.le).trans_eq
   (Real.rpow_inv_rpow pk.le g.ne')
 refine ⟨k,δ,δ⁻¹+1,pk,pδ,eδ,by positivity,?_⟩
 intro t ht x e
 let m:=d.m t
 let n:=d.n t
 obtain ⟨pm,um,vn,un⟩:=d.mc ht
 have pn:=v.trans_le vn
 have H (x y:O) (a:0<x) (b:x≤y):K y≤K x:=
   div_le_div_of_nonneg_left zl (by positivity) (by linarith)
 have U (r:O) (h:0<r):K r≤1:=(divLE (by positivity)).mpr (by linarith)
 have g (x:O) (px:0<x) (ux:x≤δ):x^n≤x^m*k:=by
   have h:=rle px.le ux (sp d.base.2.1).le
   have z:=rGE px (ux.trans eδ) (show d.v-d.u≤n-m by
     unfold m n;linarith)
   rw[show x^n=x^m*x^(n-m) by rw[←rA px,add_sub_cancel]]
   exact mL (z.trans (h.trans l)) (by positivity)
 have low:x^m≤x^n*k+(δ⁻¹+1):=by
   rcases le_total x δ⁻¹ with r|r
   · exact le_add_of_nonneg_of_le (by positivity) (powbd e r pm (um.trans (d.base.2.1.trans_le d.hv).le))
   have a:=g x⁻¹ (ip e) ((inv_le_comm₀ e pδ).mpr r)
   rw[Real.inv_rpow e.le,Real.inv_rpow e.le]at a
   field_simp at a
   exact le_add_of_le_of_nonneg (by linarith) (by positivity)
 rw[show P0 d t x=x*(K m*x^m+K n*x^n) by unfold P0 K m n;ring]
 change x*_≤(T-k)*(x*(x^m+x^n))+_∧(_→(T+k)*(x*(x^m+x^n))≤_)
 rw[mLC (T-k),mC _ x,←mul_add,mLC (T+k)]
 have a:0<K d.v:=by unfold K;positivity
 have b:0<K n:=by unfold K n;positivity
 have c:0<x^m:=by positivity
 have y:0<x^n:=by positivity
 constructor
 · apply mL _ e.le
   have r:2*k≤T-K d.v:=by unfold k;linarith[minR (K d.u-T) (T-K d.v)]
   have j:K n≤K d.v:=H _ _ v vn
   have w:K m≤1:=U _ pm
   nlinarith
 intro X
 apply mL _ e.le
 have r:2*k≤K d.u-T:=by unfold k;linarith[min_le_left (K d.u-T) (T-K d.v)]
 have j:K d.u≤K m:=H _ _ pm um
 nlinarith[U _ u,g _ e X]
end Pay
open Metric Pay in
lemma energy:∃C:O,∀t z,d.Good t z→t.val<1→
 (∫x,d.ρ t z x*d.V z x)≤C:=by
 obtain ⟨k,δ,M,pk,pδ,eδ,pm,g⟩:=rates d
 obtain ⟨r,hr,sm⟩:=d.tiny δ pδ
 obtain ⟨C,c,f⟩:=shell d hr
 let S:=ball (0:X N) (2*r)
 let Y:=T0 d
 have py:0<Y:=by have:=d.zeroP;have:=d.ha;unfold Y T0;positivity
 refine ⟨(Y+k)*((M+2*C)*C/k)/k,?_⟩
 intro t z H ht
 have h:=H.1
 have u:=sm t z h ht
 obtain ⟨a,_,w,v⟩:=f t z h ht (fun x e=>(u x e).trans eδ)
 have s:MeasurableSet S:=mbll
 have l:=(lock h ht s (fun x y l e=>by simp[S]at e ⊢;linarith) w v).1
 have e:=(lock h ht MeasurableSet.univ (C:=0) (fun x y _ _=> mem_univ _)
    (by simp[h.2.1]) (by simp)).2
 simp only[setIntegral_univ,zm,aZ]at e
 let F:=d.ρ t z
 let D:=fun x=>F x*d.V z x
 let B:=fun x=>P0 d t (F x)
 have i:Integrable D:=VI d t z
 have j:Integrable B:=PI d t z ht
 have P (x):0<F x:=(d.elaw ht h x).1
 have A:(∫x in S,B x)≤∫x in S,(Y-k)*D x+M*F x:=by
   apply imn j.integrableOn (((i.const_mul _).add ((d.ri t z).const_mul _)).integrableOn)
   intro x
   simp only[pad,D]
   rw[←(d.elaw ht h x).2]
   exact (g ht _ (P x)).1
 rw[iadd (i.const_mul _).integrableOn ((d.ri t z).const_mul _).integrableOn,
   imul,imul]at A
 have m:(∫x in S,D x)≤(M+2*C)*C/k:=by
   rw[ld pk]
   linarith only[A,l,mL a (show 0≤M+2*C by positivity)]
 have b:(∫x in Sᶜ,(Y+k)*D x)≤∫x,B x:=by
  refine ltr ?_ (sli (s:=Sᶜ) j (evf fun x=>by
    have:=P x;obtain ⟨m,_,v,_⟩:=d.mc ht;have:=d.base.1.trans_le v;unfold B P0;positivity))
  apply setIntegral_mono_on (i.const_mul _).integrableOn j.integrableOn s.compl
  intro x e
  unfold D
  rw[←(d.elaw ht h x).2]
  exact (g ht _ (P x)).2 (u x (by simp[S]at e;linarith))
 rw[imul]at b
 rw[ld pk]
 linarith only[e,b,mL m (show 0≤Y+k by positivity),
    congrArg (fun a=>(Y+k)*a) (integral_add_compl s i)]
namespace Pay
open Metric
lemma below {t:T} {z:E} (h:d.Sol t z) (ht:t.val<1) {k:O} (q:d.u≤k) (e:k≤d.v) (x:X N):
 d.ρ t z x^k≤d.V z x:=by
 obtain ⟨p,a⟩:=d.elaw ht h x
 obtain ⟨_,m,n,_⟩:=d.mc ht
 rw[←a,L]
 rcases le_total (d.ρ t z x) 1 with b|b
 · exact le_add_of_le_of_nonneg (rGE p b (m.trans q)) (by positivity)
 exact le_add_of_nonneg_of_le (by positivity) (rLE b (e.trans n))
lemma band {t:T} {z:E} (h:d.Sol t z) (ht:t.val<1) {k:O} (q:d.u≤k) (e:k≤d.v) (r:O):
 (∫y in ball (0:X N) r,d.ρ t z y^(k+1))≤(∫y,d.ρ t z y*d.V z y):=by
 have p (x):=(d.elaw ht h x).1
 have j:=VI d t z
 refine ltr ?_ (sli (s:=ball 0 r) j
   (evf fun x=>(mP (p x) (h.2.2.2 x)).le))
 apply integral_mono_of_nonneg (evf fun x=>(rP (p x) _).le) j.integrableOn
 exact evf fun x=>by
  dsimp
  rw[Real.rpow_add_one (p x).ne',mC]
  exact mL (below d h ht q e x) (p x).le
end Pay
open Pay in
lemma amount:∃C:O,∀t z,d.Good t z→t.val<1→‖z‖≤C:=by
 have hu:=d.hu
 have uv:=d.base.2.1.le
 have u:=sp (d.u1)
 have p:=quarter_pos N
 obtain ⟨r,hr,g⟩:=d.tiny 1 zt
 obtain ⟨C,c,f⟩:=shell d hr
 obtain ⟨B,b⟩:=d.energy
 let A:=max C B
 have a:0<A:=c.trans_le (maxL ..)
 have v:=d.base.1
 obtain ⟨M,m⟩:=d.peak (r:=d.v+1) (C:=A) (by linarith) v d.hv
   (by linarith[d.h2]) (show 0<2*r by positivity)
 let e:=(1-d.u)/(d.u+1)
 have pe:0<e:=by unfold e;positivity
 obtain ⟨β,hβ,h⟩:=exists_between (show (N:O)<(N:O)*e+d.s by
   unfold e
   field_simp
   linarith[d.hs])
 have pβ:=d.zeroP.trans hβ
 obtain ⟨K,k,cost⟩:=d.rowcost β hβ
 let F:=(2:O)^(N:O)*(A/quarter N)
 have fp:0<F:=by unfold F;positivity
 let w:=(N:O)*e+d.s-β
 have L:=tendsto_rpow_neg_atTop (show 0<w from sp h)
 obtain ⟨R,H⟩:=eventually_atTop.1 ((L.eventually (ge_mem_nhds
   (show (0:O)<(2*K*F^e)⁻¹ by positivity))).and (eventually_ge_atTop 2))
 refine ⟨2*K*(M*R^β),?_⟩
 intro t z Z ht
 have s:=Z.1
 have D:(∫x,d.ρ t z x*d.V z x)≤A:=(b t z Z ht).trans (lmr ..)
 have q:=m t z s ht (d.mc ht).2.2.1 ((band d s ht uv le_rfl _).trans D)
   (((f t z s ht (g t z s ht)).2.1 0).trans (maxL ..))
 have P (x):=(d.elaw ht s x).1
 have mp:0<M:=(P _).trans_le q
 have aff:=cost t z (M*R^β+‖z‖/(2*K)) s (by have:=(H R le_rfl).2;positivity)
 suffices ‖z‖≤K*(M*R^β+‖z‖/(2*K)) by
   field_simp at this
   linarith
 apply aff
 intro x
 let y:=1+‖x‖
 have py:0<y:=by unfold y;positivity
 rw[rNeg py.le,←dmi,ld (by positivity:0<y^β)]
 rcases le_total y R with l|l
 · apply le_add_of_le_of_nonneg _ (by positivity)
   exact mul_le_mul ((d.Aan t (order s x 0 (by simp))).trans q)
     (rle py.le l pβ.le) (by positivity) mp.le
 apply le_add_of_nonneg_of_le (by have:=(H R le_rfl).2;positivity)
 have hx:0<‖x‖:=by have:=(H y l).2;unfold y at this;linarith
 let X:=d.ρ t z x
 have xp:0<X:=P x
 have U:y^(N:O)*X^(d.u+1)≤F:=by
   have U:=(d.inside s x hx (d.u+1) (by positivity) P).trans
     ((band d s ht le_rfl uv _).trans D)
   have yy:y≤2*‖x‖:=by have:=(H y l).2;unfold y at*;linarith
   apply ltr (mR
     (rle py.le yy (d.zeroP.le)) (by positivity))
   rw[rMu (by norm_num) hx.le,mA]
   apply mL _ (by positivity)
   rw[ld p,mul_right_comm]
   exact U
 have V:X^d.u≤‖z‖*y^(-d.s):=(below d s ht le_rfl uv x).trans
   ((las _).trans (d.Vbound z x))
 calc
   X*y^β=(y^(N:O)*X^(d.u+1))^e*X^d.u*y^(β-N*e):=by
     rw[rMu (by positivity) (by positivity),
       ←rM py.le,←rM xp.le,mA _ _ (X^d.u),←rA xp,
       show (d.u+1)*e+d.u=1 by unfold e;field_simp;ring,ro,
       mC (y^((N:O)*e)),mA,←rA py,add_sub_cancel]
   _≤F^e*(‖z‖*y^(-d.s))*y^(β-N*e):=
    mR (mul_le_mul (rle (by positivity) U pe.le)
      V (by positivity) (by positivity)) (by positivity)
   _=‖z‖*F^e*y^(-w):=by
    rw[←mA,mA (F^e*‖z‖),←rA py,mC (F^e)]
    congr 2
    unfold w
    ring
   _≤‖z‖*F^e*(2*K*F^e)⁻¹:=mL (H _ l).1 (by positivity)
   _=‖z‖/(2*K):=by field_simp
lemma away12 {t:T} {z:E} (h:d.Sol t z):∀ᵐ x∂dv,d.V z x≠1:=by
 let:Nonempty (Fin N):=⟨⟨0,d.hn⟩⟩
 by_cases h1:∃y,d.V z y=1
 · obtain ⟨y,Y⟩:=h1
   apply ae_iff.mpr
   apply measure_mono_null _ (Measure.addHaar_sphere dv (0:X N) ‖y‖)
   intro x hx
   have he:d.V z x=d.V z y:=(not_not.mp hx).trans Y.symm
   rw[Metric.mem_sphere,dZ]
   exact le_antisymm (lngt fun l=>he.not_lt (h.2.2.1 y x l))
     (lngt fun l=>he.not_gt (h.2.2.1 x y l))
 exact aa _ fun x hx=>h1 ⟨x,hx⟩
def rem (t:T) (z:E) (s:T) (u v:E) (x:X N):=(d.ρ s u x-d.ρ s v x-d.W t z x*d.V (u-v) x)/‖u-v‖
lemma sec {t:T} {z:E} (h:d.Sol t z) {s:ℕ→T} {u v:ℕ→E}
 (S:Tendsto s atTop (𝓝 t)) (U:Tendsto u atTop (𝓝 z)) (hv:Tendsto v atTop (𝓝 z)) (a:∀i,(s i).val<1):
 ∃C:O,0≤C∧(∀i,Dom d.b C (d.rem t z (s i) (u i) (v i)))∧
 ∀ᵐ x∂dv,Tendsto (fun i=>d.rem t z (s i) (u i) (v i) x) atTop (𝓝 0):=by
 choose c hc e using fun i x=>d.bridge (a i) (d.V (u i) x) (d.V (v i) x)
 have H (i x):|d.rem t z (s i) (u i) (v i) x|≤|d.B (s i) (c i x)-d.W t z x| *d.w x:=by
   rw[rem,ρ,ρ,e,show d.V (u i) x-d.V (v i) x=d.V (u i-v i) x by simp[V,P,sub_mul],
     ←sub_mul,abs_div,abm,abs0 (nN _)]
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
 filter_upwards[d.away12 h]with x hx
 have L:Tendsto (fun i=>c i x) atTop (𝓝 (d.V z x)):=
   ((d.Vlim hv x).uIcc (d.Vlim U x)).of_smallSets (evf fun i=>hc i x)
 have ht:=(d.Bc (t:=t) (z:=d.V z x) (Or.inr hx)).tendsto.comp (S.prodMk_nhds L)
 have hm:=(ht.sub_const (d.W t z x)).abs.mul_const (d.w x)
 change Tendsto _ _ (𝓝 (|d.W t z x-d.W t z x| *d.w x)) at hm
 rw[sub_self,abs_zero,zm]at hm
 exact squeeze_zero_norm (fun i=>by rw[nabs];exact H i x) hm
-- Uniform secant control also gives local injectivity at the endpoint.
lemma tang {t:T} {z:E} (h:d.Sol t z):
 ∃L:E→L[O] E,IsCompactOperator L∧
 (∀g,ev (L g)∧d.V (L g)=d.R (fun x=>d.W t z x*d.V g x))∧
 ∀ε:O,0<ε→∃δ:O,0<δ∧∀ᶠ s in 𝓝 t,s.val<1→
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
 have H:∀ᶠ p:T×E×E in 𝓝 (t,z,z),p.1.val<1→
   ‖d.K p.1 p.2.1-d.K p.1 p.2.2-J (p.2.1-p.2.2)‖≤ε*‖p.2.1-p.2.2‖:=by
  by_contra k
  obtain ⟨p,hp,m⟩:=exists_seq_forall_of_frequently (not_eventually.mp k)
  push Not at m
  rw[nhds_prod_eq,nhds_prod_eq]at hp
  obtain ⟨M,n,u,w⟩:=d.sec h hp.fst hp.snd.fst hp.snd.snd (fun i=>(m i).1)
  have r:Dom d.b M (fun _:X N=>0):=⟨aestronglyMeasurable_const,fun x=>by rw[abs_zero];unfold coat;positivity⟩
  obtain ⟨i,I⟩:=((d.Fcv n u r w).eventually (mnh _ e)).exists
  let s:=(p i).1
  let x:=(p i).2.1
  let y:=(p i).2.2
  apply (m i).2.not_ge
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
    by simp[V,D.P,sub_mul],d.VK,d.VK,a]
  exact q
 obtain ⟨r,p,o⟩:=Metric.eventually_nhds_iff.mp H
 refine ⟨r,p,?_⟩
 filter_upwards[mnh t p]with s hs h0 x hx y Y
 exact o (y:=(s,x,y)) (by rw[Prod.dist_eq,Prod.dist_eq];exact max_lt hs (max_lt hx Y)) h0
open Metric in
lemma gate {t:T} {z:E} (K:T→E→E) (L:E→L[O] E) (lc:IsCompactOperator L)
 (h:∀g,L g=g→ g=0) (he:K t z=z) (C:ContinuousAt (fun s=>K s z) t)
 (hs:∀ε:O,0<ε→∃δ:O,0<δ∧∀ᶠ s in 𝓝 t,s.val<1→
   ∀x∈ball z δ,∀y∈ball z δ,‖K s x-K s y-L (x-y)‖≤ε*‖x-y‖):
 (∀U∈𝓝 z,∀ᶠ s in 𝓝 t,s.val<1→∃b∈U,K s b=b)∧
 ∃U∈𝓝 z,∀ᶠ s in 𝓝 t,s.val<1→∀x∈U,∀y∈U,K s x=x→K s y=y→x=y:=by
 rcases lc.hasEigenvalue_or_mem_resolventSet (one_ne_zero:(1:O)≠0) with H|H
 · obtain ⟨x,hx⟩:=H.exists_hasEigenvector
   exact (hx.2 (h x ((show L x=(1:O)•x from hx.apply_eq_smul).trans (one_smul _ _)))).elim
 rw[spectrum.mem_resolventSet_iff,map_one,ContinuousLinearMap.isUnit_iff_bijective]at H
 let D:=ContinuousLinearEquiv.ofBijective (1-L)
   (LinearMap.ker_eq_bot.mpr H.1) (LinearMap.range_eq_top.mpr H.2)
 let J:=D.symm.toContinuousLinearMap
 let F:=fun s x=>J (K s x-L x)
 have hj (x:E):J (x-L x)=x:=D.symm_apply_apply x
 have fixed (s x):F s x=x↔K s x=x:=by
   unfold F
   exact (iff_of_eq (congrArg (J (K s x-L x)=·) (hj x).symm)).trans
     (D.symm.injective.eq_iff.trans sub_left_inj)
 let M:=‖J‖+1
 have hp:0<M:=by unfold M;positivity
 obtain ⟨δ,hδ,hu⟩:=hs ((1/2)/M) (by positivity)
 have Hc:∀ᶠ s in 𝓝 t,s.val<1→∀x∈ball z δ,∀y∈ball z δ,
     dist (F s x) (F s y)≤1/2*dist x y:=by
   filter_upwards[hu]with s hs ht x hx y Y
   unfold F
   rw[den,den,←map_sub,
     show K s x-L x-(K s y-L y)=K s x-K s y-L (x-y) by rw[map_sub];abel]
   apply (J.le_opNorm _).trans
   apply (mul_le_mul (show ‖J‖≤M from aR zl)
      (hs ht x hx y Y) (nN _) hp.le).trans_eq
   rw[←mA,md _ hp.ne']
 constructor
 · intro U hU
   obtain ⟨r,hr,B⟩:=nhds_basis_closedBall.mem_iff.mp (inter_mem hU (ball_mem_nhds z hδ))
   have ht:ContinuousAt (fun s=>F s z) t:=
     J.continuous.continuousAt.comp (C.sub continuousAt_const)
   have Z:=ht.preimage_mem_nhds (ball_mem_nhds _ (half_pos hr))
   rw[(fixed t z).mpr he]at Z
   filter_upwards[Hc,Z]with s hs h0 h1
   let S:=closedBall z r
   have hm (x:E) (hx:x∈S) (y:E) (Y:y∈S):=hs h1 x (B hx).2 y (B Y).2
   have A:z∈S:=mem_closedBall_self hr.le
   have G:MapsTo (F s) S S:=by
     intro x hx
     change dist (F s x) z≤r
     change dist x z≤r at hx
     change dist (F s z) z<r/2 at h0
     linarith only[hx,h0,hm x hx z A,dist_triangle (F s x) (F s z) z]
   have hg':ContractingWith (⟨1/2,by norm_num⟩:NNReal) (G.restrict (F s) S S):=
     ⟨by exact_mod_cast (one_half_lt_one (α:=O)),LipschitzWith.of_dist_le_mul
        fun x y=>hm _ x.property _ y.property⟩
   obtain ⟨x,hx,hf,_⟩:=hg'.exists_fixedPoint' isClosed_closedBall.isComplete G A (edist_ne_top _ _)
   exact ⟨x,(B hx).1,(fixed s x).mp hf⟩
 refine ⟨_,ball_mem_nhds z hδ,?_⟩
 filter_upwards[Hc]with s hs ht x hx y Y ex ey
 have H:=hs ht x hx y Y
 rw[(fixed s x).mpr ex,(fixed s y).mpr ey]at H
 exact dist_le_zero.mp (by linarith)
open BoundedContinuousFunction in
lemma dil {t:T} {z:E} (ht:t.val<1) (h:d.Sol t z):
 ∃ (g:E) (k:O),(∀r:O,g |r|=g r)∧(∀x,0≤d.V g x)∧0≤k∧0<k+‖g‖∧
  ∀x,d.R (fun y=>d.W t z y*d.V g y) x=d.V g x+k*d.V z x:=by
 obtain ⟨L,c,Q,a⟩:=d.tang h
 obtain ⟨y,u,_,b,p,e,l,_⟩:=Pay.curve d h
 let r:=fun n=>u n+‖y n-z‖
 let j:=fun n=>(r n)⁻¹*u n
 let w:=fun n=>(r n)⁻¹•(y n-z)
 have R n:0<r n:=aPN (p n) (nN _)
 have J n:0≤j n:=mN (ip (R n)).le (p n).le
 have H n:j n+‖w n‖=1:=by
   unfold j w
   rw[nsm,n0 (ip (R n)).le,←mul_add]
   exact im (R n).ne'
 have Z:Tendsto (fun n=>w n+j n•y n-L (w n)) atTop (𝓝 0):=by
   apply Metric.tendsto_nhds.2
   intro ε hε
   obtain ⟨δ,hδ,A⟩:=a (ε/2) (by positivity)
   filter_upwards[b.eventually (mnh _ hδ)]with n hn
   have f:=A.self_of_nhds ht (y n) hn z (Metric.mem_ball_self hδ)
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
 have K:Tendsto (j∘φ) atTop (𝓝 k):=hv.fst
 let g:=v-k•z
 have T:Tendsto (w∘φ) atTop (𝓝 g):=by
   have A:=(Z.comp tφ).add hv.snd
   have B:=A.sub (K.smul (b.comp tφ))
   simpa only[fcd,zero_add,sac,add_sub_cancel_right]using B
 have Et:L g=v:=tU (L.continuous.continuousAt.tendsto.comp T) hv.snd
 have U:k+‖g‖=1:=tU (K.add T.norm)
    (tendsto_nhds_of_eventually_eq (evf fun n=>H _))
 refine ⟨g,k,?_,?_,m.1.1,by linarith,?_⟩
 · intro r
   have a:ev v:=Et ▸ (Q g).1
   simp[g,a r,h.1 r]
 · intro x
   exact ge_of_tendsto (d.Vlim T x) (evf fun n=>by
     change 0≤d.V (w (φ n)) x
     rw[show d.V (w (φ n)) x=(r (φ n))⁻¹*(d.V (y (φ n)) x-d.V z x) by
       simp[V,P,w,mA,sub_mul]]
     exact mN (ip (R _)).le (snn0 (l _ _)))
 · intro x
   rw[←(Q g).2,Et]
   simp[V,P,g,sub_mul,mA]
namespace Eig
variable {d} {t:T} {z:E}
lemma anti (ht:t.val<1) (h:d.Sol t z):down (d.ρ t z):=by
 intro x y hxy
 have s:=h.2.2.1 _ _ hxy
 refine (d.Aan t s.le).lt_of_ne ?_
 intro e
 exact s.ne ((d.elaw ht h y).2.symm.trans ((congrArg (d.L t) e).trans (d.elaw ht h x).2))
lemma mn (d:D N) (ht:t.val<1):d.m t<d.n t:=
 (d.mc ht).2.1.trans_lt (d.base.2.1.trans_le (d.mc ht).2.2.1)
end Eig
lemma weight {t:T} {z:E} (ht:t.val<1) (h:d.Sol t z):N11.Wt N d.a (d.wr t z):=by
 have m:=(d.mc ht).1
 have mn:=Eig.mn d ht
 have n:=m.trans mn
 have E (r:O) (hr:0≤r):‖r•d.e‖=r:=by simp[nsm,d.he,abs0 hr]
 have er (r:O) (hr:r∈Ici (0:O)):d.wr t z r=d.W t z (r•d.e):=by
  simp only[wr,W,V,E r hr]
 have p (x):0<d.W t z x:=by
  change 0<d.ρ t z x/(d.m t*d.ρ t z x^d.m t+d.n t*d.ρ t z x^d.n t)
  have:=(d.elaw ht h x).1
  positivity
 have c:=d.Wc ht z
 refine ⟨d.hn,d.ha,d.hN,fun r hr=>er r hr ▸ p _,?_,?_,?_⟩
 · have u (x):(d.W t z x)⁻¹=
    d.m t*d.ρ t z x^(d.m t-1)+d.n t*d.ρ t z x^(d.n t-1):=by
    have hx:=(d.elaw ht h x).1
    rw[rS hx,rS hx,ro,←mdA,←mdA,←add_div]
    exact inv_div _ _
   intro x hx y Y l
   rw[er x hx,er y Y,←inv_lt_inv₀ (p _) (p _),u,u]
   have a:=Eig.anti ht h (x•d.e) (y•d.e) (by rwa[E x hx,E y Y])
   have b:=(d.elaw ht h (y•d.e)).1
   have r:=(d.mc ht).2.2.2
   exact add_lt_add_of_lt_of_le
    (tL (Real.rpow_lt_rpow_of_neg b a (sub_neg.mpr (mn.trans_le r))) m)
    (mL (rleN b a.le (snp r)) n.le)
 · exact (c.comp (continuous_id.smul cct)).continuousOn.congr er
 · obtain ⟨r,A,B,M⟩:=d.envelope.lp
   obtain ⟨C,hC,L⟩:=d.Wbound ‖z‖
   refine ⟨r,A,B,M.of_le_mul (c:=C) c.aestronglyMeasurable (.of_forall fun x=>?_ )⟩
   simp only[nabs,abs0 (rn (show 0≤1+‖x‖ by positivity) _)]
   exact L _ z le_rfl x
namespace Eig
variable {d} {t:T} {z:E}
lemma ratio {m n x:O} (M:0< m) (mn:m<n) (hn:n≤1) (hx:0<x):
 let q:=(m+n*x^(n-m))/(1+x^(n-m))
 0<q∧q<1∧x/(m*x^m+n*x^n)*(q*(x^m+x^n))=x:=by
 have b:=M.trans mn
 have p:=rP hx (n-m)
 dsimp
 refine ⟨by positivity,(div_lt_one (by positivity)).mpr ?_,?_⟩
 · nlinarith
 · have e:x^n=x^m*x^(n-m):=by rw[←rA hx];congr 1;ring
   rw[e]
   field_simp
variable {U:N11.Op N}
lemma act (a:N11.Acts d.a (d.wr t z) U) {f:N11.H N} {b:X N→O}
 (h:∀ᵐ x∂dv, √(d.W t z x)*f.val x=b x):
 ∀ᵐ x∂dv,(U f).val x=√(d.W t z x)*d.R b x:=by
 filter_upwards[a.act f]with x hx
 rw[hx]
 refine congrArg (√(d.W t z x)*·) (ic ?_)
 filter_upwards[h]with y Y
 rw[mA,←Y]
 rfl
lemma lift (ht:t.val<1) (a:N11.Acts d.a (d.wr t z) U) (g:E):
 ∃f:N11.H N,(∀ᵐ x∂dv,f.val x=√(d.W t z x)*d.V g x)∧
  ∀ᵐ x∂dv,(U f).val x=√(d.W t z x)*d.R (fun y=>d.W t z y*d.V g y) x:=by
 let F (x):=√(d.W t z x)*d.V g x
 have M:MemLp F 2 dv:=by
  apply (memLp_two_iff_integrable_sq (((d.Wc ht z).sqrt.mul (d.Vc g)).aestronglyMeasurable)).mpr
  refine ((d.Wi ht z g).mul_bdd (d.Vc g).aestronglyMeasurable
   (.of_forall fun x=>d.Vsmall g x)).congr (.of_forall fun x=>?_ )
  dsimp only
  rw[Pi.mul_apply,mul_pow,sqt (show 0≤d.W t z x from d.Bnn t _),mA,sq]
 let f:N11.H N:=⟨M.toLp F,fun r=>√(d.wr t z r)*d.P g r,M.coeFn_toLp⟩
 have h:∀ᵐ x∂dv,f.val x=F x:=M.coeFn_toLp
 refine ⟨f,h,act a ?_⟩
 filter_upwards[h]with x hx
 rw[hx]
 exact (show √(d.W t z x)*(√(d.W t z x)*d.V g x)=_ by
  rw[←mA,Real.mul_self_sqrt (show 0≤d.W t z x from d.Bnn t _)])
lemma kill {g:E} {f:N11.H N} (W:N11.Wt N d.a (d.wr t z)) (he:∀r:O,g |r|=g r)
 (h:∀ᵐ x∂dv,f.val x=√(d.W t z x)*d.V g x) (F:f=0):g=0:=by
 subst f
 have Z:d.V g=0:=by
  rw[←(d.Vc g).ae_eq_iff_eq dv continuous_zero]
  filter_upwards[h,Lp.coeFn_zero O 2 (dv:Measure (X N))]with x hx E
  exact (mul_eq_zero.mp (hx.symm.trans E)).resolve_left (Real.sqrt_pos.mpr (W.pos _ (nN _))).ne'
 exact d.det he (fun _=>rfl) (by rw[Z];ext x;simp[V,P])
lemma mul {b:O→O} {C:O} (m:Measurable (fun x:X N=>b ‖x‖))
 (B:∀x:X N,|b ‖x‖|≤C) (f:N11.H N):∃g:N11.H N,∀ᵐ x∂dv,g.val x=b ‖x‖*f.val x:=by
  let F (x):=b ‖x‖*f.val x
  have h:MemLp F 2 dv:=by
   refine (lpm f.val).of_le_mul (c:=C)
    (m.mul (Lp.stronglyMeasurable f.val).measurable).aestronglyMeasurable (.of_forall fun x=>?_ )
   rw[norm_mul,nabs]
   exact mR (B x) (nN _)
  obtain ⟨a,A⟩:=f.property
  refine ⟨⟨h.toLp F,fun r=>b r*a r,?_⟩,h.coeFn_toLp⟩
  filter_upwards[h.coeFn_toLp,A]with x X Y
  rw[X,←Y]
lemma test (ht:t.val<1) (h:d.Sol t z) (a:N11.Acts d.a (d.wr t z) U) {j:N11.H N}
 (J:∀ᵐ x∂dv,j.val x=√(d.W t z x)*d.V z x):
 ∃Q:X N→O,down Q∧rad Q∧(∀x,0<Q x∧Q x<1)∧
  ∃r:N11.H N,U r=j∧∀ᵐ x∂dv,r.val x=Q x*j.val x:=by
 let b (x):=(d.A t (d.P z x))^(d.n t-d.m t)
 let Q (x):=(d.m t+d.n t*b x)/(1+b x)
 have R (x):=ratio (d.mc ht).1 (mn d ht) (d.mc ht).2.2.2 (d.elaw ht h x).1
 have p (x:X N):0<b ‖x‖:=rP (d.elaw ht h x).1 _
 refine ⟨fun x=>Q ‖x‖,?_,fun x y e=>congrArg Q e,fun x=>⟨(R x).1,(R x).2.1⟩,?_⟩
 · intro x y l
   have B:b ‖y‖<b ‖x‖:=Real.rpow_lt_rpow (d.elaw ht h y).1.le
    (anti ht h x y l) (sp (mn d ht))
   apply (div_lt_div_iff₀ (aP one_pos (p y)) (aP one_pos (p x))).mpr
   nlinarith only[mP (sp (mn d ht)) (sp B)]
 have m:Measurable (fun x:X N=>Q ‖x‖):=by
  have H:Measurable (fun x:X N=>b ‖x‖):=(d.rc t z).measurable.pow_const _
  exact (measurable_const.add (measurable_const.mul H)).div (measurable_const.add H)
 obtain ⟨r,er⟩:=mul (b:=Q) m (C:=1) (fun x=>by rw[absP (show 0<Q ‖x‖ from (R x).1)];exact (R x).2.1.le) j
 refine ⟨r,?_,er⟩
 have u:∀ᵐ x∂dv,√(d.W t z x)*r.val x=d.ρ t z x:=by
  filter_upwards[er,J]with x e E
  rw[e,E,mLC,←mA (√_),Real.mul_self_sqrt (show 0≤d.W t z x from d.Bnn t _),
   mLC,←(d.elaw ht h x).2]
  exact (R x).2.2
 refine Subtype.ext (Lp.ext ?_)
 filter_upwards[act a u,J]with x X Y
 rw[X,Y,h.2.1]
lemma zero {f:N11.H N} (e:∀ᵐ x∂dv,f.val x=0):f=0:=
 Subtype.ext (Lp.ext (EventuallyEq.trans e (Lp.coeFn_zero _ _ _).symm))
lemma moment {j f:N11.H N} (h:inner O j f=0):
 Integrable (fun x=>j.val x*f.val x) dv∧(∫x,j.val x*f.val x)=0:=by
 change inner O j.val f.val=0 at h
 exact ⟨(lpm j.val).integrable_mul (lpm f.val),
  by simpa only[L2.inner_def,ia]using h⟩
lemma pos {j r f:N11.H N} (p:∀ᵐ x∂dv,r.val x<j.val x)
 (n:∀ᵐ x∂dv,0≤f.val x) (h:inner O j f=inner O r f):f=0:=by
 obtain ⟨i,e⟩:=moment (j:=j-r) (f:=f) (by rw[isl,h,sub_self])
 have P:∀ᵐ x∂dv,0<(j-r).val x:=by
  filter_upwards[p,Lp.coeFn_sub j.val r.val]with x X Y
  exact Y.symm ▸ sp X
 have T:0≤ᵐ[dv] fun x=>(j-r).val x*f.val x:=P.and n |>.mono fun x H=> mN H.1.le H.2
 apply zero
 filter_upwards[P,(integral_eq_zero_iff_of_nonneg_ae T i).mp e]with x hx H
 exact (mul_eq_zero.mp H).resolve_left hx.ne'
lemma cross (hn:1≤N) {j r f:N11.H N} (p:∀ᵐ x∂dv,0<j.val x) {Q:X N→O}
 (D:down Q) (R:rad Q) (B:∀x,0<Q x∧Q x<1)
 (hr:∀ᵐ x∂dv,r.val x=Q x*j.val x)
 (OO:N11.One f) (h:inner O j f=0) (k:inner O r f=0):f=0:=by
 have:NeZero N:=⟨Nat.ne_of_gt hn⟩
 obtain ⟨S,hS,H⟩:=OO
 let s:=insert 0 (Q '' {x|x∈S∧f.val x<0})
 let c:=sSup s
 have I:BddAbove s:=by
  refine ⟨1,?_⟩
  rintro _ (rfl | ⟨x,_,rfl⟩)
  · exact zl
  · exact (B x).2.le
 have M:∀ᵐ x∂dv,Q x≠c:=by
  by_cases E:∃y,Q y=c
  · obtain ⟨y,Y⟩:=E
    have A:∀ᵐ x∂dv,x∉Metric.sphere (0:X N) ‖y‖:=
     ae_iff.mpr (by simpa only[not_not,ofPred_mem_eq]using Measure.addHaar_sphere dv (0:X N) ‖y‖)
    filter_upwards[A]with x hx e
    rw[←Y]at e
    simp only[Metric.mem_sphere,dZ]at hx
    exact hx (le_antisymm (lngt fun l=>(D _ _ l).ne e)
     (lngt fun l=>(D _ _ l).ne e.symm))
  · exact .of_forall fun x e=>E ⟨x,e⟩
 obtain ⟨i,a⟩:=moment h
 obtain ⟨l,b⟩:=moment k
 have E:(fun x=>r.val x*f.val x)=ᵐ[dv] fun x=>Q x*(j.val x*f.val x):=by
  filter_upwards[hr]with x X
  rw[X,mA]
 have Z:=Conjectures.Tfc.SharedTwoMomentCrossing dv (fun x=>j.val x*f.val x) Q c
  i (l.congr E) (by
   filter_upwards[hS,M,p]with x hx X hp
   refine ⟨fun u=> mD hp.le ?_,fun u=> mN hp.le ?_,
    fun e=>(X e).elim⟩
   · by_contra! L
     apply u.not_ge
     refine csSup_le (s:=s) ⟨0,Or.inl rfl⟩ ?_
     rintro _ (rfl | ⟨y,⟨Y,Y'⟩,rfl⟩)
     · exact (B x).1.le
     · exact (lngt (fun l=>H y Y x hx l Y' L)).lt_or_eq.elim
        (fun l=>(D x y l).le) (fun e=>(R x y e).ge)
   · by_contra! L
     exact u.not_ge (le_csSup I (Or.inr ⟨x,⟨hx,L⟩,rfl⟩))) a ((ic E).symm.trans b)
 apply zero
 filter_upwards[p,Z]with x hx X
 exact (mul_eq_zero.mp X).resolve_left hx.ne'
end Eig
lemma eigen {t:T} {z:E} (ht:t.val<1) (h:d.Sol t z) {U:N11.Op N} (ha:N11.Acts d.a (d.wr t z) U)
 (hn:N11.Neg U):(∀f,U f=f→ f=0)∧(∀g,d.Lin t z g→ g=0):=by
 have W:=d.weight ht h
 obtain ⟨j,J,-⟩:=Eig.lift ht ha z
 obtain ⟨Q,D,R,B,r,ur,hr⟩:=Eig.test ht h ha J
 have pj:∀ᵐ x∂dv,0<j.val x:=by
  filter_upwards[J]with x X
  rw[X]
  exact mP (Real.sqrt_pos.mpr (W.pos _ (nN _))) (h.2.2.2 x)
 have sym {f} (e:U f=f) (x):inner O (U x) f=inner O x f:=by
  calc
   _=inner O x (U f):=ha.sym x f
   _=_:=by rw[e]
 obtain ⟨g,k,E,G,-,K,L⟩:=d.dil ht h
 obtain ⟨b,H,A⟩:=Eig.lift ht ha g
 have ub:U b=b+k•j:=by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards[A,H,J,Lp.coeFn_add b.val (k•j.val),lps k j.val]with x X Y Z M T
  change (U b).val x=(b.val+k•j.val) x
  rw[X,L,M,pad,T,psm,smm,Y,Z]
  ring
 have kn:k≠0:=by
  rintro rfl
  rw[zero_smul,aZ]at ub
  have hb:=sym ub r
  rw[ur]at hb
  have Z:b=0:=by
   refine Eig.pos ?_ ?_ hb
   · filter_upwards[pj,hr]with x X Y
     rw[Y]
     exact mul_lt_of_lt_one_left X (B x).2
   · filter_upwards[H]with x X
     rw[X]
     exact mN (Real.sqrt_nonneg _) (G _)
  simp[Eig.kill W E H Z]at K
 have M:∀f,U f=f→ f=0:=by
  intro f F
  by_contra E
  obtain ⟨v,V,Y,OO⟩:=N11.sign W ha hn (N11.shift d.hn d.ha d.hN) ⟨f,F,E⟩
  have x:=sym V b
  rw[ub,inner_add_left]at x
  erw[rsl j v k,add_eq_left]at x
  have y:=(mul_eq_zero.mp x).resolve_left kn
  exact Y (Eig.cross d.hn pj D R B hr OO y (by rw[←sym V r,ur,y]))
 refine ⟨M,?_⟩
 rintro v ⟨e,l⟩
 obtain ⟨f,a,c⟩:=Eig.lift ht ha v
 refine Eig.kill W e a (M f (Subtype.ext (Lp.ext ?_)))
 filter_upwards[a,c]with x X Y
 rw[X,Y,l]
namespace Sp
open N11 (H Op Acts)
open Spectral079.Gal (Negative quad symmetric)
variable {d} {t:T} {z:E} {p:T × E}
def c (d:D N) (r:O):=(1+r)^(-(d.b-d.s))
def b (d:D N) (p:T × E) (r:O):=√(d.wr p.1 p.2 r)/√(c d r)
def Mul (d:D N) (p:T × E) (M:H N→H N):=
 ∀f,∀ᵐ x∂dv,(M f).val x=b d p ‖x‖*f.val x
lemma cp (d:D N) (x:X N):0<√(c d ‖x‖):=Real.sqrt_pos.mpr (d.envelope.pos _ (nN _))
lemma mk (d:D N) (K:O):∃C:O,0<C∧∀p:T × E,‖p.2‖≤K→
 (∀x:X N,|b d p ‖x‖|≤C)∧∃M:H N→H N,Mul d p M∧∀f,‖M f‖≤C*‖f‖:=by
 obtain ⟨L,hL,H⟩:=d.Wbound K
 refine ⟨√L,by positivity,fun p S=>?_⟩
 have B (x:X N):|b d p ‖x‖|≤√L:=by
  unfold b
  rw[abs0 (by positivity),divLE (cp d x),←Real.sqrt_mul hL.le]
  exact Real.sqrt_le_sqrt ((las _).trans (H _ _ S x))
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
 simp only[L2.inner_def,ia]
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
 (ht:p.1.val<1) (S:Tendsto s atTop (𝓝 p))
 (hA:∀i,Mul d (s i) (A i)) (hm:Mul d p M)
 (h:∀i,∀x:X N,|b d (s i) ‖x‖|≤C) (k:∀x:X N,|b d p ‖x‖|≤C) (f:H N):
 Tendsto (fun i=>‖A i f-M f‖) atTop (𝓝 0):=by
 let v i:=(A i f).val-(M f).val
 have E (i):∀ᵐ x∂dv,v i x=(b d (s i) ‖x‖-b d p ‖x‖)*f.val x:=by
  filter_upwards[Lp.coeFn_sub (A i f).val (M f).val,hA i f,hm f]with x X Y Z
  unfold v
  rw[X,psb,Y,Z,sub_mul]
 have T:Tendsto (fun i=>∫x,v i x^2) atTop (𝓝 (∫_:X N,(0:O))):=by
  refine tendsto_integral_of_dominated_convergence _ (fun i=>(lpm (v i)).integrable_sq.aestronglyMeasurable)
   ((lpm f.val).integrable_sq.const_mul ((C+C)^2)) ?_ ?_
  · intro i
    filter_upwards[E i]with x X
    rw[X,nabs,abs0 (sN _),mul_pow,←sq_abs (b .. - _)]
    exact mR (pow_le_pow_left₀ (absN _)
     ((abs_sub _ _).trans (add_le_add (h i x) (k x))) _) (sN _)
  · filter_upwards[ae_all_iff.mpr E]with x X
    have L:Tendsto (fun i=>b d (s i) ‖x‖) atTop (𝓝 (b d p ‖x‖)):=
     ((d.Bc (z:=d.V p.2 x) (.inl ht)).tendsto.comp
      (S.fst_nhds.prodMk_nhds (d.Vlim S.snd_nhds x))).sqrt.div_const _
    simp_rw[X]
    simpa using (((L.sub_const (b d p ‖x‖)).mul_const (f.val x)).pow 2)
 change Tendsto (fun i=>‖v i‖) atTop (𝓝 0)
 simpa only[←Spectral079.norm_sq_integral,integral_zero,Real.sqrt_sq (nN _),Real.sqrt_zero]using T.sqrt
lemma unit {H:Type} [NormedAddCommGroup H] [InnerProductSpace O H] {V U:H→L[O] H} {ε:O}
 (h:∀x,‖x‖=1→ |quad V x-quad U x|≤ε) (x:H):
 |quad V x-quad U x|≤ε*‖x‖^2:=by
 by_cases a:x=0
 · simp[a,quad]
 have p:=npi.mpr a
 specialize h (‖x‖⁻¹•x) (by rw[nsm,nabs,absP (by positivity),im p.ne'])
 simp only[quad,ms,rsl,imr]at h
 rw[←mul_sub,←mul_sub,←mA,←sq,inv_pow,abm,abs_inv,abs_sq,inv_mul_eq_div]at h
 exact (divLE (by positivity)).mp h
lemma near (ht:p.1.val<1) {U:Op N} (hu:Acts d.a (d.wr p.1 p.2) U) {ε:O} (he:0<ε):
 ∀ᶠ q:T×E in 𝓝 p,∀V:Op N,Acts d.a (d.wr q.1 q.2) V→
 ∀x, |quad V x-quad U x|≤ε*‖x‖^2:=by
 suffices ∀ᶠ q:T×E in 𝓝 p,∀V:Op N,Acts d.a (d.wr q.1 q.2) V→
     ∀x,‖x‖=1→ |quad V x-quad U x|≤ε by
  exact this.mono fun q H V h=>unit (H V h)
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
 have J:Tendsto (fun i=>(C+C)*‖S (y (φ i))-w‖+‖M (φ i) w-m w‖) atTop (𝓝 0):=by
  simpa only[fcd,mZ,aZ] using
   ((tendsto_iff_norm_sub_tendsto_zero.mp L).const_mul (C+C)).add
    ((strong ht hs hM hm h k w).comp I.tendsto_atTop)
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
section
variable {F:Type} [NormedAddCommGroup F] [InnerProductSpace O F] {L:F→L[O] F}
lemma disc (s:L.toLinearMap.IsSymmetric) (h:Negative L) {g:F} (G:quad L g<0) (x:F):
 quad L g*quad L x≤ inner O g (L x)^2:=by
 obtain ⟨u,-,p⟩:=h
 have b:inner O u (L g)≠0:=fun l=>G.not_ge (p g l)
 let a:=inner O u (L x)/inner O u (L g)
 have H:=p (x-a•g) (by
  rw[map_sub,ms,isr,imr]
  exact sub_eq_zero.mpr (dm _ b).symm)
 unfold quad at*
 rw[map_sub,ms,isl,isr,isr,rsl,
  imr,rsl,imr,symmetric s x g]at H
 linarith only[mul_nonpos_of_nonpos_of_nonneg G.le H,sN (a*inner O g (L g)-inner O g (L x))]
lemma gap [CompleteSpace F] {U:F→L[O] F} (s:U.toLinearMap.IsSymmetric) (c:IsCompactOperator U)
 (h:Negative (1-U)) (e:∀f,U f=f→ f=0):
 ∃δ:O,0<δ∧∃T:F→ₗ[O] O,∀x,T x=0→δ*‖x‖^2≤quad (1-U) x:=by
 rcases c.hasEigenvalue_or_mem_resolventSet (one_ne_zero:(1:O)≠0) with H|H
 · obtain ⟨x,hx⟩:=H.exists_hasEigenvector
   exact (hx.2 (e x (by simpa using hx.apply_eq_smul))).elim
 rw[spectrum.mem_resolventSet_iff,map_one]at H
 let L:=1-U
 obtain ⟨J,hJ⟩:=H.exists_right_inv
 have j (x:F):L (J x)=x:=by
  change ((1-U)*J) x=x
  rw[hJ,one_apply_eq_self]
 obtain ⟨g,-,ph⟩:=h
 let C:=‖J‖+1
 have a:0<C:=by unfold C;positivity
 let P:F→L[O] F:=C•1-J
 refine ⟨(C^2)⁻¹,by positivity,((innerSL O g).comp (L.comp P)).toLinearMap,fun x hx=>?_⟩
 have s':L.toLinearMap.IsSymmetric:=LinearMap.IsSymmetric.id.sub s
 have k:0≤quad L (C•x-J x):=ph (P x) hx
 have H':inner O (J x) (L x)=‖x‖^2:=by rw[symmetric s',j,risq]
 unfold quad at k
 rw[map_sub,ms,j,isl,isr,isr,real_inner_comm x (J x)]at k
 simp only[rsl,imr,H',risq]at k
 change (C^2)⁻¹*‖x‖^2≤quad L x
 rw[inv_mul_eq_div,divLE (sP a)]
 unfold quad C
 unfold C at k
 have B:=Spectral079.Gal.upper J x
 unfold quad at B
 linarith only[k,B,sN ‖x‖,mN (nN J) (sN ‖x‖)]
end
lemma neg (ht:t.val<1) (h:d.Sol t z) {U:Op N} (ha:Acts d.a (d.wr t z) U):
 ∃r,quad (1-U) r<0:=by
 obtain ⟨j,J,-⟩:=Eig.lift ht ha z
 obtain ⟨Q,-,-,B,r,ur,hr⟩:=Eig.test ht h ha J
 refine ⟨r,?_⟩
 change inner O r (r-U r)<0
 rw[ur,←neg_pos,←inner_neg_right,neg_sub]
 have P:∀ᵐ x∂dv,0<r.val x*(j-r).val x:=by
  filter_upwards[J,hr,Lp.coeFn_sub j.val r.val]with x X Y Z
  have A:0<j.val x:=X.symm ▸ mP (Real.sqrt_pos.mpr ((d.weight ht h).pos _ (nN _))) (h.2.2.2 x)
  change r.val x*(j.val-r.val) x>0
  rw[Z,psb,Y]
  exact mP (mP (B x).1 A) (sp (mul_lt_of_lt_one_left A (B x).2))
 change 0< inner O r.val (j-r).val
 simp only[L2.inner_def,ia]
 refine lene (integral_nonneg_of_ae (P.mono fun x h=>h.le)) ?_
 intro e
 obtain ⟨_,a,b⟩:=(P.and ((integral_eq_zero_iff_of_nonneg_ae (P.mono fun x h=>h.le)
  ((lpm r.val).integrable_mul (lpm (j-r).val))).mp e.symm)).exists
 exact a.ne' b
variable {F:Type} [NormedAddCommGroup F] [InnerProductSpace O F] {U:F→L[O] F}
lemma pol (s:U.toLinearMap.IsSymmetric) (g x):
 quad U (g+x)-quad U g-quad U x=2*inner O g (U x):=by
 unfold quad
 rw[map_add,inner_add_left,iar,iar,symmetric s x g]
 ring
lemma closed (hu:U.toLinearMap.IsSymmetric) {g:F} (G:quad (1-U) g<0)
 (V:ℕ→F→L[O] F) (e:∀ᶠ i in atTop,(V i).toLinearMap.IsSymmetric∧Negative (1-V i))
 (cv:∀x,Tendsto (fun i=>quad (1-V i) x) atTop (𝓝 (quad (1-U) x))):
 Negative (1-U):=by
 refine ⟨g,G,fun x hx=>?_⟩
 have T:=((cv (g+x)).sub (cv g)).sub (cv x)
 change inner O g ((1-U) x)=0 at hx
 rw[pol (U:=1-U) (LinearMap.IsSymmetric.id.sub hu),hx,mZ]at T
 have K:=tot (((cv g).mul (cv x)).const_mul 4) (T.pow 2) (by
  filter_upwards[e,(cv g).eventually (gnh G)]with i I hg'
  have S:(1-V i).toLinearMap.IsSymmetric:=LinearMap.IsSymmetric.id.sub I.1
  rw[pol S]
  linarith only[disc S I.2 hg' x])
 by_contra! q
 have P:=mul_pos_of_neg_of_neg G q
 linarith only[K,P]
end Sp
open Spectral079.Gal (quad Negative)
lemma stable {t:T} {z:E} (ht:t.val<1) (h:d.Good t z):
 ∀ᶠ p:T × E in 𝓝 (t,z),d.Sol p.1 p.2→d.Good p.1 p.2:=by
 obtain ⟨U,A,B⟩:=h.2 ht
 obtain ⟨δ,D,g,G⟩:=Sp.gap A.sym A.cp B (d.eigen ht h.1 A B).1
 filter_upwards[Sp.near (p:=(t,z)) ht A D]with p hp sol
 refine ⟨sol,fun t'=>?_⟩
 obtain ⟨V,H⟩:=N11.compact (d.weight t' sol)
 refine ⟨V,H,?_⟩
 change Negative (1-V)
 apply Spectral079.Gal.of_index (LinearMap.IsSymmetric.id.sub H.sym) (Sp.neg t' sol H)
 apply Spectral079.negative_rank_one (quad (1-V)) g
 intro x hx
 have g0:=G x hx
 have e:=(abs_le.mp (hp V H x)).2
 simp only[quad,sub_apply,one_apply_eq_self,isr]at g0 e ⊢
 linarith only[g0,e]
lemma stay {t:T} {z:E} (ht:t.val<1) (h:d.Sol t z) (s:ℕ→T) (y:ℕ→E)
 (S:Tendsto s atTop (𝓝 t)) (Y:Tendsto y atTop (𝓝 z)) (a:∀i,d.Good (s i) (y i)):
 d.Good t z:=by
 obtain ⟨U,hu⟩:=N11.compact (d.weight ht h)
 obtain ⟨g,G⟩:=Sp.neg ht h hu
 refine ⟨h,fun _=>⟨U,hu,?_⟩⟩
 choose! V hV using fun (i:ℕ) (b:(s i).val<1)=>(a i).2 b
 have e:∀ᶠ i in atTop,(s i).val<1:=(continuous_subtype_val.tendsto _ |>.comp S).eventually (gnh ht)
 refine Sp.closed hu.sym G V (e.mono fun i I=>⟨(hV i I).1.sym,(hV i I).2⟩) ?_
 intro x
 rw[Metric.tendsto_nhds]
 intro ε he
 let b:=‖x‖^2+1
 have b0:0<b:=by unfold b;positivity
 filter_upwards[e,(S.prodMk_nhds Y).eventually (Sp.near (p:=(t,z)) ht hu (dP he b0))]with i I H
 have R:=H _ (hV i I).1 x
 rw[rde]
 simp only[quad,sub_apply,one_apply_eq_self,isr,sub_sub_sub_cancel_left]
 rw[abs_sub_comm]
 refine R.trans_lt ?_
 exact (tL (lt_add_one _) (dP he b0)).trans_eq (dm _ b0.ne')
lemma vr (z:E):rad (d.V z):=fun x y h=>by rw[V,V,h]
lemma endpoint {z:E} (h:d.Sol 1 z):∃r,d.End (d.V z) r:=by
 let:Nonempty (Fin N):=⟨⟨0,d.hn⟩⟩
 have u:1<d.V z 0:=by
  by_contra! m
  have f:d.ρ 1 z=0:=by
   funext x
   rw[ρ,d.Ae,Pi.zero_apply,maxER]
   obtain rfl|g:=eq_or_ne x 0
   · exact snp m
   exact snp ((h.2.2.1 0 x (by simpa using npi.mpr g)).le.trans m)
  have e:=h.2.2.2 0
  simp[←h.2.1,f,R]at e
 obtain ⟨x,a⟩:=((d.Vzero z).eventually (gnh zt)).exists
 obtain ⟨y,b⟩:=intermediate_value_univ x 0 (d.Vc z) ⟨a.le,u.le⟩
 refine ⟨‖y‖,npi.mpr (fun e=>by subst y;exact u.ne' b),d.Vc z,d.vr z,h.2.2.1,
   fun x e=>(d.vr z x y e).trans b,?_⟩
 rw[←show d.ρ 1 z=fun x=> max (d.V z x-1) 0 by funext;apply Ae];exact h.2.1
lemma nozero {t:T} {z:E} (h:d.Good t z):∀g,d.Lin t z g→ g=0:=by
 obtain l|l:=lt_or_eq_of_le t.property.2
 · obtain ⟨_,u,v⟩:=h.2 l
   exact (d.eigen l h.1 u v).2
 obtain rfl:t=1:=Subtype.ext l
 obtain ⟨r,k⟩:=d.endpoint h.1
 intro g a
 refine d.det a.1 (fun _=>rfl) ?_
 have e:d.R (cut (d.V g) r)=d.V g:=by
  rw[show cut (d.V g) r=fun x=>d.W 1 z x*d.V g x by
   funext x
   simp only[End.chop,W,d.Be,k.inside]
   split<;> simp]
  exact a.2
 rw[End.ker d k (d.Vc g) (d.vr g) e]
 funext x;simp[V,P]
lemma near {t:T} {z:E} (h:d.Good t z):
 (t.val<1→∀U∈𝓝 z,∀ᶠ s in 𝓝 t,∃b∈U,d.Good s b)∧
 ∃U∈𝓝 z,∀ᶠ s in 𝓝 t,s.val<1→∀x∈U,∀y∈U,d.K s x=x→d.K s y=y→x=y:=by
 obtain ⟨L,c,v,r⟩:=d.tang h.1
 have i (g:E) (e:L g=g):g=0:=d.nozero h g ⟨by rw[←e];exact (v g).1,(v g).2.symm.trans (congrArg d.V e)⟩
 have l:ContinuousAt (fun s=>d.K s z) t:=tendsto_nhds_iff_seq_tendsto.mpr fun _ a=>d.Klim a tc
 obtain ⟨m,k⟩:=gate d.K L c i (d.fixed h.1) l r
 refine ⟨fun ht U u=>?_,k⟩
 have a:=d.stable ht h
 rw[nhds_prod_eq]at a
 obtain ⟨A,x,B,y,o⟩:=mem_prod_iff.mp a
 have g:{b:E|0<d.V b 0}∈𝓝 z:=((tendsto_nhds_iff_seq_tendsto (f:=fun b=>d.V b 0) (a:=z) (b:=d.V z 0)).mpr fun _ j=>d.Vlim j 0) (lnh (h.1.2.2.2 _))
 filter_upwards[x,(continuous_subtype_val.tendsto t).eventually (gnh ht),
   m _ (inter_mem (inter_mem u y) g)]with s S l v
 obtain ⟨b,⟨⟨hb,q⟩,p⟩,e⟩:=v l
 have f:d.R (d.ρ s b)=d.V b:=(d.VK s b).symm.trans (congrArg d.V e)
 exact ⟨b,hb,o (show (s,b)∈A×ˢB from ⟨S,q⟩)
   ⟨by rw[←e];exact d.evb _,f,d.slide (Or.inl l) f ⟨0,p⟩⟩⟩
lemma carry {s:ℕ→T} {y:ℕ→E} {t:T} {z:E}
 (a:Tendsto s atTop (𝓝 t)) (b:Tendsto y atTop (𝓝 z)) (h:∀i,d.Good (s i) (y i)):d.Good t z:=by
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
 have r:d.Sol t z:=⟨e,f,d.slide (Or.inr (fun x y' l=>tot
   (d.Vlim b y') (d.Vlim b x) (evf fun i=>((h i).1.2.2.1 x y' l).le))) f v⟩
 exact ⟨r,fun l=>(d.stay l r s y a b h).2 l⟩
-- Rule out a last parameter with two distinct solutions.
lemma uniq (t:T) {z y:E} (Z:d.Good t z) (hy:d.Good t y):z=y:=by
 have u {t:T} {x y:E} (hx:d.Good t x) (hy:d.Good t y) (n:x≠y):t.val<1:=by
   by_contra! l
   obtain rfl:t=1:=Subtype.ext (le_antisymm t.property.2 l)
   obtain ⟨_,a⟩:=d.endpoint hx.1
   obtain ⟨_,b⟩:=d.endpoint hy.1
   exact n (d.det hx.1.1 hy.1.1 (End.eq d a b))
 by_contra n
 let A:Set T:={t | ∃x y,d.Good t x∧d.Good t y∧x≠y}
 obtain ⟨r,g,j⟩:=isClosed_closure.isCompact.exists_isGreatest
   (show (closure A).Nonempty from ⟨t,subset_closure ⟨z,y,Z,hy,n⟩⟩)
 obtain ⟨s,hs,ls⟩:=mem_closure_iff_seq_limit.mp g
 choose x v b c w using (show ∀i,∃x v,d.Good (s i) x∧d.Good (s i) v∧x≠v from hs)
 have m (i):=(u (b i) (c i) (w i))
 obtain ⟨M,q⟩:=d.amount
 obtain ⟨C,l,k⟩:=d.rd M
 obtain ⟨S,o,h⟩:=d.compBox l
 have p (i) (z:E) (a:d.Good (s i) z):z∈S:=
   (d.fixed a.1) ▸ (show d.K (s i) z∈S from h _ (k _ _ (q _ _ a (m i))))
 obtain ⟨⟨X,Y⟩,_,φ,mon,a⟩:=(o.prod o).tendsto_subseq
   (x:=fun i=>(x i,v i)) fun i=>⟨p i _ (b i),p i _ (c i)⟩
 rw[nhds_prod_eq]at a
 have L:=ls.comp mon.tendsto_atTop
 have B:=d.carry L a.fst (fun i=>b (φ i))
 have D:=d.carry L a.snd (fun i=>c (φ i))
 have hxy:X≠Y:=by
   rintro rfl
   obtain ⟨U,dU,e⟩:=(d.near B).2
   obtain ⟨i,I,hx,hv⟩:=((L.eventually e).and ((a.fst.eventually dU).and (a.snd.eventually dU))).exists
   exact w _ (I (m _) _ hx _ hv (d.fixed (b _).1) (d.fixed (c _).1))
 have hr:=u B D hxy
 obtain ⟨U,V,hu,hv,dis⟩:=t2_separation_nhds hxy
 have F:∀ᶠ r in 𝓝 r,r∈A:=by
   filter_upwards[(d.near B).1 hr U hu,(d.near D).1 hr V hv]with i x y
   obtain ⟨_,l,g⟩:=x
   obtain ⟨_,k,h⟩:=y
   exact ⟨_,_,g,h,fun e=>Set.disjoint_left.mp dis l (e.symm ▸ k)⟩
 have R:r∈closure (Ioi r):=by rw[closure_Ioi' ⟨1,hr⟩];exact self_mem_Ici
 obtain ⟨i,a,b⟩:=mem_closure_iff_nhds.mp R A F
 exact (show r< i from b).not_ge (j (subset_closure a))
open Slide015 in
lemma pack12 {p q:O} {u v:O→O}
 (A:Parameters.IsAdmissible ⟨N,d.a,p,q⟩) (h:Full ⟨N,d.a,p,q⟩ u v):
 ∃z:E,(∀r:O,z |r|=z r)∧d.V z=fun x=>v ‖x‖:=by
 refine d.pack (h.cts.comp_continuous cnm fun x=>nN x)
   (fun _ _ e=>congrArg v e) ?_
 let r:=fun x:X N=>1/2*‖x‖
 let C:=amplitude ⟨N,d.a,p,q⟩ u
 have ht:Tendsto r (cocompact (X N)) atTop:=
   Tendsto.const_mul_atTop (by norm_num) tendsto_norm_cocompact_atTop
 apply squeeze_zero' (evf fun x=> mN
   (by positivity) (h.vpos _ (nN x)).le)
   (g:=fun x=>3^d.s*C*(r x)^(-(N-(d.s+d.a))))
 · filter_upwards[ht.eventually (eventually_gt_atTop 1)]with x hx
   have hp:=zt.trans hx
   have he:‖x‖=2*r x:=by unfold r;ring
   apply (mul_le_mul (rle (by positivity) (show 1+‖x‖≤3*r x by linarith)
     d.base.2.2.1.le) (potential_bound A h hp he) (h.vpos _ (nN x)).le
     (by positivity)).trans_eq
   change (3*r x)^d.s*(C*r x^(d.a-N))=_
   rw[rMu (by norm_num) hp.le,show -((N:O)-(d.s+d.a))=d.s+(d.a-N) by ring,
     rA hp];ring
 simpa only[caa,mZ] using
   ((tendsto_rpow_neg_atTop (sp d.hd)).comp ht).const_mul (3^d.s*C)
lemma profile12 {p q x y:O} (hp:0<p) (U:d.u=2/p-1) (hv:d.v=q/p-1)
 (hx:0<x) (h:y=x^(2-p)+x^(q-p)):
 d.A 0 y=x^p∧d.B 0 y=p*x^(2*p-2)/(2-p+(q-p)*x^(q-2)):=by
 have M:(x^p)^d.m 0=x^(2-p):=by
   rw[←rM hx.le]
   congr 1;simp[m,U];field_simp
 have hn:(x^p)^d.n 0=x^(q-p):=by
   rw[←rM hx.le]
   congr 1;simp[n,hv];field_simp
 have he:d.A 0 y=x^p:=by
   rw[show y=d.L 0 (x^p) by rw[L,M,hn,h]]
   exact d.Aout (t:=0) zt (by positivity)
 refine ⟨he,?_⟩
 simp only[B,he,M,hn]
 have h1:d.m 0*x^(2-p)+d.n 0*x^(q-p)=
     x^(2-p)/p*(2-p+(q-p)*x^(q-2)):=by
   have e:x^(q-p)=x^(2-p)*x^(q-2):=by rw[←rA hx];congr 1;ring
   rw[e];simp[m,n,U,hv];field_simp
 have h2:x^p=x^(2-p)/p*(p*x^(2*p-2)):=by
   rw[←mA,dm _ hp.ne',←rA hx];congr 1;ring
 rw[h1,h2,mul_div_mul_left _ _ (by positivity)]
lemma first (p q:O) (U:d.u=2/p-1) (hv:d.v=q/p-1) (hp:p<2)
 (f:X N→O) (F:IsGroundState ⟨N,d.a,p,q⟩ f):
 ∃z:E,d.Good 0 z∧∃b:X N,∀ᵐ x∂dv,f x=d.ρ 0 z (x-b)^(p⁻¹):=by
 obtain ⟨g,G,⟨b,B⟩,⟨w⟩⟩:=OriginalSymmetry.original_ground_has_translated_weakRadialWitness F
 obtain ⟨u,v,h,hg'⟩:=Slide015.positive_rep G hp w
 have A:=F.isAdmissible
 have h0:0<p:=A.p_pos
 have Q:q≤2*p:=((divLE h0).mp (by linarith[d.hv]:q/p≤2))
 obtain ⟨z,Z,he⟩:=d.pack12 A h
 have W (x:X N):d.ρ 0 z x=u ‖x‖^p∧d.wr 0 z ‖x‖=N11.wt p q u ‖x‖:=by
   change d.A 0 (d.V z x)=_∧d.B 0 (d.V z x)=_
   rw[he]
   exact d.profile12 h0 U hv (h.pos _ (nN x)) (h.law _ (nN x))
 refine ⟨z,⟨⟨Z,?_,?_,?_⟩,?_⟩,b,?_⟩
 · rw[he]
   funext x
   rw[h.potential]
   exact ic (aa _ fun y=>congrArg (_* ·) (W y).1)
 · rw[he]
   exact fun x y l=>h.vanti (nN x) (nN y) l
 · rw[he]
   exact fun x=>h.vpos _ (nN x)
 · intro _
   have H:=N11.weight A hp Q d.hN h
   obtain ⟨T,ht⟩:=N11.compact H
   refine ⟨T,⟨ht.sym,ht.cp,?_⟩,(N11.morse hp Q h
     ((isGroundState_congr_ae hg').mp G) H ht).1⟩
   intro a
   filter_upwards[ht.act a]with x hx
   simpa only[fun y=>(W y).2]using hx
 have h':∀ᵐ x∂dv,f x=g (x-b):=B
 filter_upwards[h',(measurePreserving_sub_right dv b).quasiMeasurePreserving.ae hg']
   with x hx Y
 rw[hx,Y,(W _).1,Real.rpow_rpow_inv (h.pos _ (nN _)).le h0.ne']
end D
lemma main {N:ℕ} {a p q:O} (h:Parameters.IsAdmissible ⟨N,a,p,q⟩) (A:a< min 2 (N:O))
 (hp:p<2) (Q:q≤2*p) {u v:X N→O} (U:IsGroundState ⟨N,a,p,q⟩ u)
 (hv:IsGroundState ⟨N,a,p,q⟩ v):TranslationEquivalent u v:=by
 obtain ⟨d,rfl,h₁,h₂⟩:=D.ctx h A hp Q
 obtain ⟨z,Z,b,B⟩:=d.first p q h₁ h₂ hp u U
 obtain ⟨y,Y,c,C⟩:=d.first p q h₁ h₂ hp v hv
 obtain rfl:=d.uniq 0 Z Y
 refine ⟨b-c,?_⟩
 filter_upwards[B,(measurePreserving_add_right dv (-(b-c))).quasiMeasurePreserving.ae C]with x h1 h2
 change v (x+ -(b-c))=d.ρ 0 z (x+ -(b-c)-c)^(p⁻¹) at h2
 rw[show x+ -(b-c)-c=x-b by abel]at h2
 exact h1.trans h2.symm
end N12
end
open TfcTf000
theorem Conjectures.Tfc.Tf012 : (by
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
      ∀ u v : X → ℝ, ground u → ground v → ∃ a : X, ∀ᵐ x ∂MeasureTheory.volume, u x = v (x-a);
    ∀ (N : ℕ) (α p q : ℝ), 1 ≤ N → 0 < α → α < min 2 (N : ℝ) → 1 + α/(N : ℝ) < p → p < 2 → (2 * (N : ℝ) * p / ((N : ℝ) + α)) < q → q < p + 1 → target N α p q) := by
  intro target N a p q hN ha hb hp hp' hq hq' u v hu hv
  have hn:0<(N:ℝ):=by positivity
  have h:Parameters.IsAdmissible ⟨N,a,p,q⟩:=by
    refine ⟨hN,ha,hb.trans_le (min_le_right ..),?_,hq⟩
    change ((N:ℝ)+a)/N<p
    rw[add_div,div_self hn.ne']
    exact hp
  have h1:1<p:=h.p_gt_one
  exact N12.main h hb hp' (by linarith) (Slide015.raw_to_ground h hu) (Slide015.raw_to_ground h hv)
