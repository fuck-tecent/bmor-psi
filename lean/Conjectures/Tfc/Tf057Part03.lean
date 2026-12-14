import Mathlib
import Conjectures.Tfc.Tf005
import Conjectures.Tfc.Tf004

/- TF-057.03. The comparison of height layers and the ground state bridge
   are adapted from @irosphis's Tf021 and Tf021.HeightLayers,
   f60908d2965ac09e266b7fd899fd8937deb94e05 (Apache-2.0), and the TFC
   reference library, 243c7a8980cd5688cb28803d8a461ec88d290945 (Apache-2.0).
   The numerical hypothesis implies q/p > 2-α/N. -/

namespace Window57
abbrev E := ℝ
open Metric renaming ball → mB, mem_ball → mM
open Real renaming rpow_rpow_inv → rrI, norm_eq_abs → nA, volume_Ioo → rvI, zero_rpow → zr, volume_real_Ioo_of_le → vrI, hasDerivAt_rpow_const → drC
open Filter.Eventually renaming of_forall → eF
open intervalIntegral renaming integral_of_le → irL
section
open TfcTf000.P2Mass renaming curvePrimitive → pr, layerCurve → lc, densityInteraction → dI, ballLayer → bl, ballRadius → br, heightSlope → hsL, heightMass → hsM, DensityDomain → Do, height → hF1, unitSlope → us
open TfcTf000 renaming lebesgue → vol, Profile → Pf, Parameters → Pr, coulombPairIntegrand → clI, Space → Sp
open MeasureTheory renaming IntegrableOn → IOm, integral_const_mul → intCM, Integrable → Ib, setIntegral_congr_fun → intEq, integral_congr_ae → intAe, integrableOn_const → intC, integral_add → intAdd, integral_sub → intSub, integral_mul_const → intMC
open Set renaming indicator_of_mem → iY, indicator_of_notMem → iN
open Real renaming rpow_pos_of_pos → rP, rpow_le_rpow → rpLe, rpow_add → rpAdd, rpow_mul → rpMul, rpow_nonneg → rN
section
namespace HL
open TfcTf000 TfcTf000.P2Mass MeasureTheory Set
structure Slope (k:E→E):Prop where
 meas:Measurable k
 int:IOm k (Ioo (0:E) 1)
 mono:MonotoneOn k (Ioo (0:E) 1)
 cont:ContinuousOn k (Ioo (0:E) 1)
 lower:∃ L:E,0<L∧∀ s∈Ioo (0:E) 1,L≤k s
structure Den (P:Pr) (Q:Pf P.N):Prop where
 dom:Do P Q
 meas:Measurable Q
 cont:ContinuousAt Q 0
 levels:NullPositiveLevels Q
 nn:∀ x,0≤Q x
 top:∀ x,Q x≤Q 0
 radial:∀ x y,‖x‖≤‖y‖→Q y≤Q x
 support:∃ R:E,0<R∧(∀ x,R≤‖x‖→Q x=0)∧ContinuousOn Q (mB 0 R)
end HL
end
section
namespace HL
open TfcTf000
lemma za {P:Pr} (hN:0<(P.N:E))
  {t:E} (ht:0< t):
  (t^P.N)^(1+P.alpha/(P.N:E))= t^((P.N:E)+P.alpha):=by
 rw[←Real.rpow_natCast,←rpMul ht.le]
 congr 1
 field_simp
lemma zb {P:Pr} {u w:Pf P.N}
  (hu:IsGroundState P u) (hw:AdmissibleFunction P w) (hw0:NonzeroAE w):
  interaction P w≤ interaction P u *
   (localEnergy P w/localEnergy P u)^(1+P.alpha/(P.N:E)):=by
 have hCu:=hu.localEnergy_pos
 have hCw:=hw.localEnergy_pos hu.isAdmissible hw0
 have hN:=hu.isAdmissible.N_pos_real
 let t:=(localEnergy P w/localEnergy P u)^((P.N:E)⁻¹)
 have ht:0< t:=rP (div_pos hCw hCu) _
 have tN: t^P.N=localEnergy P w/localEnergy P u:=by
  rw[←Real.rpow_natCast]
  exact Real.rpow_inv_rpow (div_pos hCw hCu).le hN.ne'
 have equal_cost:localEnergy P (dilate t⁻¹ w)=localEnergy P u:=by
  rw[localEnergy_dilate P w (inv_pos.mpr ht),inv_pow,tN,inv_div]
  exact div_mul_cancel₀ _ hCw.ne'
 have h:=hu.interaction_le_of_localEnergy_eq (hw.dilate (inv_pos.mpr ht))
  (hw0.dilate (inv_pos.mpr ht)) equal_cost
 rw[interaction_dilate P w (inv_pos.mpr ht),Real.inv_rpow ht.le,←div_eq_inv_mul] at h
 rw[←tN,za hN ht]
 exact (div_le_iff₀ (rP ht _)).mp h
lemma scaleEq {P:Pr} {u:Pf P.N}
  (hu:IsGroundState P u) {t:E} (ht:0< t):
  interaction P (dilate t u)=interaction P u *
   (localEnergy P (dilate t u)/localEnergy P u)^(1+P.alpha/(P.N:E)):=by
 rw[localEnergy_dilate P u ht,mul_div_cancel_right₀ _ hu.localEnergy_pos.ne',
  za hu.isAdmissible.N_pos_real ht,interaction_dilate P u ht,mul_comm]
end HL
end
section
namespace HL
open TfcTf000 TfcTf000.P2Mass MeasureTheory Set
lemma zd {C D u v w r:E} (hc:0<C) (hd:0<D)
  (hu:0<u) (hv:0<v) (hw:0<w) (hr:1<r)
  (hlt:w<(u+v)/2)
  (hineq:(D*(u/C)^r+D*(v/C)^r)/2≤D*(w/C)^r):False:=by
 have hcv:=convexOn_rpow (show 1≤r from hr.le)
 have hx:=hcv.2 (show u/C∈Ici (0:E) from (div_pos hu hc).le)
  (show v/C∈Ici (0:E) from (div_pos hv hc).le)
  (by norm_num:(0:E)≤1/2) (by norm_num:(0:E)≤1/2) (by norm_num)
 simp only [smul_eq_mul] at hx
 have hs:=Real.rpow_lt_rpow (div_pos hw hc).le
  (show w/C<1/2*(u/C)+1/2*(v/C) by
   rw[show 1/2*(u/C)+1/2*(v/C)=((u+v)/2)/C by ring]
   exact div_lt_div_of_pos_right hlt hc) (zero_lt_one.trans hr)
 have ht:=mul_lt_mul_of_pos_left (hs.trans_le hx) hd
 linarith only [ht,hineq]
lemma ze {P:Pr} {u v w:Pf P.N} (hu:IsGroundState P u)
  (hv:IsGroundState P v) {s t:E} (hs:0< s) (ht:0< t)
  (hw:AdmissibleFunction P w) (hw0:NonzeroAE w)
  (hc:localEnergy P w<(localEnergy P (dilate s u)+localEnergy P (dilate t v))/2)
  (hd:(interaction P (dilate s u)+interaction P (dilate t v))/2≤ interaction P w):False:=by
 have hh:=hd.trans (zb hu hw hw0)
 rw[scaleEq hu hs,scaleEq hv ht,
  ←hu.common_localEnergy hv,←hu.common_interaction hv] at hh
 exact zd hu.localEnergy_pos
  (hu.isPohozaevCompetitor.interaction_pos hu.isAdmissible)
  ((hu.isPohozaevCompetitor.1.dilate hs).localEnergy_pos hu.isAdmissible
   (hu.isPohozaevCompetitor.2.1.dilate hs))
  ((hv.isPohozaevCompetitor.1.dilate ht).localEnergy_pos hv.isAdmissible
   (hv.isPohozaevCompetitor.2.1.dilate ht))
  (hw.localEnergy_pos hu.isAdmissible hw0)
  (lt_add_of_pos_right _ (div_pos hu.isAdmissible.2.1 hu.isAdmissible.N_pos_real))
  hc hh
end HL
end
section
namespace HL
open TfcTf000 MeasureTheory MeasureTheory.Measure
lemma zf {P:Pr} {u v:Pf P.N}
  (hu:IsGroundState P u) (hv:IsGroundState P v) {s t:E} (hs:0< s) (ht:0< t)
  (he:∀ᵐ x ∂vol P.N,|dilate s u x|^P.p=|dilate t v x|^P.p):
  u=ᵐ[vol P.N] v:=by
 have nonneg {w:Pf P.N} (hw:IsGroundState P w) {r:E} (hr:0<r):
   ∀ᵐ x ∂vol P.N,0≤dilate r w x:=by
  have H:∀ᵐ x ∂(volume:Measure (Sp P.N)),0≤w x:=hw.isSolution.2.1
  change ∀ᵐ x ∂(volume:Measure (Sp P.N)),0≤w (r⁻¹ • x)
  exact (quasiMeasurePreserving_smul (volume:Measure (Sp P.N)) (inv_ne_zero hr.ne')).ae
   (p:=fun y=>0≤w y) H
 have eq:dilate s u=ᵐ[vol P.N] dilate t v:=by
  filter_upwards [he,nonneg hu hs,nonneg hv ht] with x h up vp
  rw[abs_of_nonneg up,abs_of_nonneg vp] at h
  exact (Real.rpow_left_inj up vp hu.isAdmissible.p_pos.ne').mp h
 have mass:=massL2_congr_ae eq
 have pos:=hu.isPohozaevCompetitor.1.massL2_pos hu.isPohozaevCompetitor.2.1
 rw[massL2_dilate u hs,massL2_dilate v ht,←hu.common_massL2 hv] at mass
 have eqpow:=mul_right_cancel₀ pos.ne' mass
 have st: s= t:=(Real.rpow_left_inj hs.le ht.le hu.isAdmissible.N_pos_real.ne').mp
  (by simpa only [Real.rpow_natCast] using eqpow)
 subst t
 have eqv:∀ᵐ x ∂(volume:Measure (Sp P.N)),dilate s u x=dilate s v x:=eq
 have undo:=(quasiMeasurePreserving_smul (volume:Measure (Sp P.N)) hs.ne').ae
  (p:=fun y=>dilate s u y=dilate s v y) eqv
 filter_upwards [undo] with x hx
 simpa only [dilate,smul_smul,inv_mul_cancel₀ hs.ne',one_smul] using hx
end HL
end
section
noncomputable section
open MeasureTheory Set Filter TfcTf000 TfcTf000.P2Mass
open scoped Topology
namespace HL.JP
local instance (N:ℕ):(vol N).IsAddHaarMeasure:=by
 unfold vol
 infer_instance
lemma zg {N:ℕ} {Q:Pf N}
  (hQ:Ib Q (vol N)) (hc0:ContinuousAt Q 0):
  StrictMonoOn (hsM Q) (Icc 0 (Q 0)):=by
 let:(vol N).IsOpenPosMeasure:=by unfold vol; infer_instance
 intro a ha b hb hab
 have hint:=(clippedDensity_integrable hQ hb.1).sub (clippedDensity_integrable hQ ha.1)
 have hdiffcont:ContinuousAt (fun x=>min (Q x) b - min (Q x) a) 0:=
  (hc0.min continuousAt_const).sub (hc0.min continuousAt_const)
 have hdiffnn:0≤(fun x=>min (Q x) b - min (Q x) a):=by
  intro x
  exact sub_nonneg.mpr (min_le_min_left (Q x) hab.le)
 have hdiff0:min (Q 0) b - min (Q 0) a≠0:=by
  rw[min_eq_right hb.2,min_eq_right ha.2]
  exact (sub_pos.mpr hab).ne'
 have hpos:=(integral_pos_iff_support_of_nonneg hdiffnn hint).2
  ((vol N).measure_pos_of_mem_nhds (x:=(0:Sp N)) (s:=Function.support _)
   (hdiffcont (isOpen_ne.mem_nhds hdiff0)))
 change 0<∫ x,clippedDensity Q b x - clippedDensity Q a x ∂vol N at hpos
 rw[intSub (clippedDensity_integrable hQ hb.1)
  (clippedDensity_integrable hQ ha.1)] at hpos
 exact sub_pos.mp hpos
lemma zh {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (_hcont:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0):
  SurjOn (hsM Q) (Icc 0 (Q 0)) (Icc 0 1):=by
 have hc:ContinuousOn (hsM Q) (Icc 0 (Q 0)):=
  (heightMass_continuousOn hQ.2.1).mono (fun _ hx=>hx.1)
 have hiv:=intermediate_value_Icc hz0 hc
 rw[heightMass_zero hQ,heightMass_at_upper_bound hQ
  (eF hmx)] at hiv
 exact hiv
lemma height_mem {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0) {s:E} (hs: s∈Icc 0 1):
  hF1 Q s∈Icc 0 (Q 0):=
 Function.invFunOn_mem (JP.zh hQ hc0 hz0 hmx hs)
lemma massHt {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0) {s:E} (hs: s∈Icc 0 1):
  hsM Q (hF1 Q s)= s:=
 Function.invFunOn_eq (JP.zh hQ hc0 hz0 hmx hs)
lemma htMass {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  {h:E} (hh:h∈Icc 0 (Q 0)):hF1 Q (hsM Q h)=h:=
 (JP.zg hQ.2.1 hc0).injOn.leftInvOn_invFunOn hh
lemma zl {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0):
  StrictMonoOn (hF1 Q) (Icc 0 1):=by
 intro s hs t ht hst
 by_contra! hrev
 have h:=(JP.zg hQ.2.1 hc0).monotoneOn
  (JP.height_mem hQ hc0 hz0 hmx ht) (JP.height_mem hQ hc0 hz0 hmx hs) hrev
 rw[JP.massHt hQ hc0 hz0 hmx ht,
  JP.massHt hQ hc0 hz0 hmx hs] at h
 exact (not_le_of_gt hst) h
lemma heightMass_hasDerivAt {N:ℕ} {Q:Pf N}
  (hQ:Ib Q (vol N)) (hme:Measurable Q)
  {h:E} (hh:0<h) (hlevel:vol N {x | Q x=h}=0):
  HasDerivAt (hsM Q) ((vol N).real {x | h<Q x}) h:=by
 let S:Set (Sp N):={x | h/2<Q x}
 let B:Pf N:=S.indicator (fun _=>(1:E))
 let F:E→Sp N→E:=fun t x=>min (Q x) t
 let F':Pf N:={x | h<Q x}.indicator (fun _=>(1:E))
 have hS:MeasurableSet S:=(measurableSet_lt measurable_const hme)
 have hS':MeasurableSet {x | h<Q x}:=(measurableSet_lt measurable_const hme)
 have hSfinite:vol N S<⊤:=hQ.measure_gt_lt_top (by linarith:0<h/2)
 have hBI:Ib B (vol N):=
  (integrable_indicator_iff hS).mpr (intC hSfinite.ne)
 have hFmeas:∀ᶠ t in 𝓝 h,AEStronglyMeasurable (F t) (vol N):=
  eF (fun t=>clippedDensity_measurable hQ.1 t)
 have hFI:Ib (F h) (vol N):=clippedDensity_integrable hQ hh.le
 have hF'meas:AEStronglyMeasurable F' (vol N):=
  aestronglyMeasurable_const.indicator hS'
 have hLip:∀ᵐ x ∂vol N,
   LipschitzOnWith (Real.nnabs (B x)) (fun t=>F t x) (Ioi (h/2)):=by
  apply eF
  intro x
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro t ht u hu
  by_cases hx:x∈S
  · have hmin:dist (min (Q x) t) (min (Q x) u)≤dist t u:=by
     simpa using ((LipschitzWith.const (Q x)).min LipschitzWith.id).dist_le_mul t u
    simpa only [F,B,iY hx,Real.coe_nnabs,abs_one,one_mul] using hmin
  · have hxle:Q x≤h/2:=le_of_not_gt hx
    have htmin:min (Q x) t=Q x:=min_eq_left (hxle.trans ht.le)
    have humin:min (Q x) u=Q x:=min_eq_left (hxle.trans hu.le)
    simp only [F,B,iN hx,htmin,humin,dist_self,
     Real.coe_nnabs,abs_zero,zero_mul,le_refl]
 have hne:∀ᵐ x ∂vol N,Q x≠h:=by
  rw[ae_iff]
  simpa only [not_not] using hlevel
 have hdiff:∀ᵐ x ∂vol N,HasDerivAt (fun t=>F t x) (F' x) h:=by
  filter_upwards [hne] with x hx
  rcases lt_or_gt_of_ne hx with hxh | hhx
  · have hout:x ∉ {x | h<Q x}:=not_lt_of_ge hxh.le
    rw[show F' x=0 by exact iN hout _]
    apply (hasDerivAt_const h (Q x)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hxh] with t ht
    exact min_eq_left (mem_Ioi.mp ht).le
  · have hin:x∈{x | h<Q x}:=hhx
    rw[show F' x=1 by exact iY hin _]
    apply (hasDerivAt_id h).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hhx] with t ht
    exact min_eq_right (mem_Iio.mp ht).le
 have hd:=(hasDerivAt_integral_of_dominated_loc_of_lip
  (μ:=vol N) (F:=F) (F':=F') (bound:=B)
  (Ioi_mem_nhds (by linarith:h/2<h)) hFmeas hFI hF'meas hLip hBI hdiff).2
 have hvalue:(∫ x,F' x ∂vol N)=(vol N).real {x | h<Q x}:=
  integral_indicator_one hS'
 rw[hvalue] at hd
 exact hd
lemma atZero {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  (hz0:0≤Q 0):hF1 Q 0=0:=by
 have h:=JP.htMass hQ hc0 (show (0:E)∈Icc 0 (Q 0) from ⟨le_rfl,hz0⟩)
 rw[heightMass_zero hQ] at h
 exact h
lemma atOne {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0):hF1 Q 1=Q 0:=by
 have h:=JP.htMass hQ hc0 (show Q 0∈Icc 0 (Q 0) from ⟨hz0,le_rfl⟩)
 rw[heightMass_at_upper_bound hQ (eF hmx)] at h
 exact h
lemma htOpen {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0) {s:E} (hs: s∈Ioo 0 1):
  hF1 Q s∈Ioo 0 (Q 0):=by
 have hmono:=JP.zl hQ hc0 hz0 hmx
 have hlow:=hmono (show (0:E)∈Icc 0 1 by norm_num) ⟨hs.1.le,hs.2.le⟩ hs.1
 have hupp:=hmono ⟨hs.1.le,hs.2.le⟩ (show (1:E)∈Icc 0 1 by norm_num) hs.2
 rw[JP.atZero hQ hc0 hz0] at hlow
 rw[JP.atOne hQ hc0 hz0 hmx] at hupp
 exact ⟨hlow,hupp⟩
lemma zq {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0):
  hF1 Q '' Icc 0 1=Icc 0 (Q 0):=by
 apply Set.Subset.antisymm
 · rintro _ ⟨s,hs,rfl⟩
   exact JP.height_mem hQ hc0 hz0 hmx hs
 · intro h hh
   refine ⟨hsM Q h,?_,JP.htMass hQ hc0 hh⟩
   exact ⟨heightMass_nonnegative hQ hh.1,heightMass_le_one hQ hh.1⟩
lemma height_continuousAt {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0) {s:E} (hs: s∈Ioo 0 1):
  ContinuousAt (hF1 Q) s:=by
 apply (JP.zl hQ hc0 hz0 hmx).continuousAt_of_image_mem_nhds
  (Icc_mem_nhds hs.1 hs.2)
 rw[JP.zq hQ hc0 hz0 hmx]
 have hH:=JP.htOpen hQ hc0 hz0 hmx hs
 exact Icc_mem_nhds hH.1 hH.2
lemma volPos {N:ℕ} {Q:Pf N}
  (hQ:Ib Q (vol N)) (hc0:ContinuousAt Q 0)
  {h:E} (hh:0<h) (htop:h<Q 0):
  0<(vol N).real {x | h<Q x}:=by
 let:(vol N).IsOpenPosMeasure:=by unfold vol; infer_instance
 have hpos:0<vol N {x | h<Q x}:=
  (vol N).measure_pos_of_mem_nhds (x:=(0:Sp N)) (hc0 (Ioi_mem_nhds htop))
 exact ENNReal.toReal_pos hpos.ne' (hQ.measure_gt_lt_top hh).ne
lemma height_hasDerivAt {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0) (hme:Measurable Q)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0) {s:E} (hs: s∈Ioo 0 1)
  (hlevel:vol J.N {x | Q x=hF1 Q s}=0):
  HasDerivAt (hF1 Q)
   ((vol J.N).real {x | hF1 Q s<Q x})⁻¹ s:=by
 have hH:=JP.htOpen hQ hc0 hz0 hmx hs
 apply HasDerivAt.of_local_left_inverse (JP.height_continuousAt hQ hc0 hz0 hmx hs)
  (JP.heightMass_hasDerivAt hQ.2.1 hme hH.1 hlevel)
  (JP.volPos hQ.2.1 hc0 hH.1 hH.2).ne'
 filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
 exact JP.massHt hQ hc0 hz0 hmx ht
lemma height_continuousOn {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0):
  ContinuousOn (hF1 Q) (Icc 0 1):=by
 let:CompactSpace (Icc (0:E) (Q 0)):=isCompact_iff_compactSpace.mp isCompact_Icc
 let e:Icc (0:E) (Q 0) ≃ Icc (0:E) 1:=
  { toFun:=fun h=>⟨hsM Q h,
     ⟨heightMass_nonnegative hQ h.2.1,heightMass_le_one hQ h.2.1⟩⟩
    invFun:=fun s=>⟨hF1 Q s,JP.height_mem hQ hc0 hz0 hmx s.2⟩
    left_inv:=fun h=>by
     apply Subtype.ext
     exact JP.htMass hQ hc0 h.2
    right_inv:=fun s=>by
     apply Subtype.ext
     exact JP.massHt hQ hc0 hz0 hmx s.2 }
 have hc:Continuous e:=by
  have hcI:ContinuousOn (hsM Q) (Icc 0 (Q 0)):=
   (heightMass_continuousOn hQ.2.1).mono (fun _ hx=>hx.1)
  have hcraw:=hcI.domRestrict
  exact hcraw.subtype_mk _
 have hi:Continuous e.symm:=hc.continuous_symm_of_equiv_compact_to_t2
 apply continuousOn_iff_continuous_domRestrict.mpr
 exact continuous_subtype_val.comp hi
lemma heightD {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0) (hme:Measurable Q)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0)
  (hlv:NullPositiveLevels Q) {s:E} (hs: s∈Ioo 0 1):
  HasDerivAt (hF1 Q) (hsL Q s) s:=
 JP.height_hasDerivAt hQ hc0 hme hz0 hmx hs
  (hlv _ (JP.htOpen hQ hc0 hz0 hmx hs))
lemma slInt {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0) (hme:Measurable Q)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0)
  (hlv:NullPositiveLevels Q):
  IntervalIntegrable (hsL Q) volume 0 1:=by
 apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
 · simpa only [uIcc_of_le (by norm_num:(0:E)≤1)] using
    JP.height_continuousOn hQ hc0 hz0 hmx
 · intro s hs
   simp only [min_eq_left (by norm_num:(0:E)≤1),
    max_eq_right (by norm_num:(0:E)≤1)] at hs
   exact JP.heightD hQ hc0 hme hz0 hmx hlv hs
 · intro s _
   exact heightSlope_nonnegative Q s
lemma zx {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0) (hme:Measurable Q)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0)
  (hlv:NullPositiveLevels Q) {t:E} (ht: t∈Icc 0 1):
  (∫ s in (0:E)..t,hsL Q s)=hF1 Q t:=by
 have hsub:Icc (0:E) t ⊆ Icc (0:E) 1:=fun _ hx=>⟨hx.1,hx.2.trans ht.2⟩
 have hint:IntervalIntegrable (hsL Q) volume 0 t:=
  (JP.slInt hQ hc0 hme hz0 hmx hlv).mono_set (by
   simpa only [uIcc_of_le ht.1,uIcc_of_le (by norm_num:(0:E)≤1)] using hsub)
 rw[intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
  ((JP.height_continuousOn hQ hc0 hz0 hmx).mono hsub)
  (fun s hs=>JP.heightD hQ hc0 hme hz0 hmx hlv
   ⟨hs.1,hs.2.trans_le ht.2⟩) hint,
  JP.atZero hQ hc0 hz0,sub_zero]
lemma slMono {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0):
  MonotoneOn (hsL Q) (Ioo (0:E) 1):=by
 intro a ha b hb hab
 have hha:=JP.htOpen hQ hc0 hz0 hmx ha
 have hhb:=JP.htOpen hQ hc0 hz0 hmx hb
 have hh:=(JP.zl hQ hc0 hz0 hmx).monotoneOn
  ⟨ha.1.le,ha.2.le⟩ ⟨hb.1.le,hb.2.le⟩ hab
 have hsubset:{x | hF1 Q b<Q x} ⊆ {x | hF1 Q a<Q x}:=
  fun x hx=>hh.trans_lt hx
 have hmeasure:=measureReal_mono hsubset (hQ.2.1.measure_gt_lt_top hha.1).ne
 unfold hsL
 exact (inv_le_inv₀ (JP.volPos hQ.2.1 hc0 hha.1 hha.2)
  (JP.volPos hQ.2.1 hc0 hhb.1 hhb.2)).mpr hmeasure
lemma zz {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0):
  Measurable (us Q):=by
 have hmono:Monotone ((Ioo (0:E) 1).domRestrict (hsL Q)):=by
  intro a b hab
  exact JP.slMono hQ hc0 hz0 hmx a.2 b.2 hab
 apply measurable_of_restrict_of_restrict_compl measurableSet_Ioo
 · have hEq:((Ioo (0:E) 1).domRestrict (us Q))=
     ((Ioo (0:E) 1).domRestrict (hsL Q)):=by
    funext s
    simp only [Set.domRestrict,us,iY s.2]
   rw[hEq]
   exact hmono.measurable
 · have heq:((Ioo (0:E) 1)ᶜ).domRestrict (us Q)=
     (fun _:↥((Ioo (0:E) 1)ᶜ)=>(0:E)):=by
    funext s
    exact iN s.2 _
   rw[heq]
   exact measurable_const
lemma unitInt {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0) (hme:Measurable Q)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0)
  (hlv:NullPositiveLevels Q):
  IOm (us Q) (Ioo (0:E) 1):=by
 have hi:=(intervalIntegrable_iff_integrableOn_Ioo_of_le
  (by norm_num:(0:E)≤1)).mp
   (JP.slInt hQ hc0 hme hz0 hmx hlv)
 apply hi.congr
 filter_upwards [self_mem_ae_restrict (μ:=(volume:Measure E)) measurableSet_Ioo] with s hs
 exact (iY hs (hsL Q)).symm
lemma zB {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0)
  {R:E} (hR:0<R)
  (hsupport:∀ x,x ∉ mB (0:Sp J.N) R→Q x=0):
  0<((vol J.N).real (mB (0:Sp J.N) R))⁻¹ ∧
   ∀ s∈Ioo (0:E) 1,
    ((vol J.N).real (mB (0:Sp J.N) R))⁻¹≤us Q s:=by
 have hVR:0<(vol J.N).real (mB (0:Sp J.N) R):=
  ENNReal.toReal_pos (Metric.measure_ball_pos (vol J.N) 0 hR).ne'
   measure_ball_lt_top.ne
 refine ⟨inv_pos.mpr hVR,?_⟩
 intro s hs
 have hh:=JP.htOpen hQ hc0 hz0 hmx hs
 have hVS:=JP.volPos hQ.2.1 hc0 hh.1 hh.2
 have hsubset:{x | hF1 Q s<Q x} ⊆ mB (0:Sp J.N) R:=by
  intro x hx
  by_contra hnot
  change hF1 Q s<Q x at hx
  rw[hsupport x hnot] at hx
  exact (not_lt_of_ge hh.1.le) hx
 have hvolume:=measureReal_mono (μ:=vol J.N) hsubset measure_ball_lt_top.ne
 rw[us,iY hs]
 unfold hsL
 exact (inv_le_inv₀ hVR hVS).mpr hvolume
lemma zC {N:ℕ} {Q:Pf N}
  (hQ:Ib Q (vol N)) (hme:Measurable Q)
  {h:E} (hh:0<h) (hlevel:vol N {x | Q x=h}=0):
  ContinuousAt (fun t:E=>(vol N).real {x | t<Q x}) h:=by
 classical
 let S:Set (Sp N):={x | h/2<Q x}
 let B:Pf N:=S.indicator (fun _=>(1:E))
 let F:E→Sp N→E:=fun t=>{x | t<Q x}.indicator (fun _=>(1:E))
 have hSm:MeasurableSet S:=(measurableSet_lt measurable_const hme)
 have hBI:Ib B (vol N):=
  (integrable_indicator_iff hSm).mpr
   (intC (hQ.measure_gt_lt_top (by linarith:0<h/2)).ne)
 have hFm:∀ᶠ t in 𝓝 h,AEStronglyMeasurable (F t) (vol N):=
  eF fun t=>
   aestronglyMeasurable_const.indicator (measurableSet_lt measurable_const hme)
 have hbound:∀ᶠ t in 𝓝 h,∀ᵐ x ∂vol N,‖F t x‖≤B x:=by
  filter_upwards [eventually_gt_nhds (by linarith:h/2<h)] with t ht
  exact eF fun x=>by
   by_cases hx: t<Q x
   · have hSx:x∈S:=ht.trans hx
     have hxmem:x∈{x:Sp N | t<Q x}:=hx
     simp only [F,B,iY hxmem,iY hSx,norm_one,le_refl]
   · have hxout:x ∉ {x:Sp N | t<Q x}:=hx
     rw[show F t x=0 from iN hxout _]
     simpa only [norm_zero] using
      (show 0≤B x from indicator_nonneg (fun _ _=>zero_le_one) x)
 have hne:∀ᵐ x ∂vol N,Q x≠h:=by
  rw[ae_iff]
  simpa only [not_not] using hlevel
 have hc:∀ᵐ x ∂vol N,ContinuousAt (fun t=>F t x) h:=by
  filter_upwards [hne] with x hx
  apply (continuousAt_const:ContinuousAt (fun _:E=>F h x) h).congr_of_eventuallyEq
  rcases lt_or_gt_of_ne hx with hxh | hhx
  · filter_upwards [eventually_gt_nhds hxh] with t ht
    have htout:x ∉ {x | t<Q x}:=not_lt.mpr ht.le
    have hhout:x ∉ {x | h<Q x}:=not_lt.mpr hxh.le
    simp only [F,iN htout,iN hhout]
  · filter_upwards [eventually_lt_nhds hhx] with t ht
    have htmem:x∈{x:Sp N | t<Q x}:=ht
    have hhmem:x∈{x:Sp N | h<Q x}:=hhx
    simp only [F,iY htmem,iY hhmem]
 have hdct:=continuousAt_of_dominated hFm hbound hBI hc
 have heq:(fun t=>∫ x,F t x ∂vol N)=
   (fun t=>(vol N).real {x | t<Q x}):=by
  funext t
  exact integral_indicator_one (measurableSet_lt measurable_const hme)
 rwa [heq] at hdct
lemma heightSlope_continuousAt {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0) (hme:Measurable Q)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0)
  (hlv:NullPositiveLevels Q) {s:E} (hs: s∈Ioo 0 1):
  ContinuousAt (hsL Q) s:=by
 have hh:=JP.htOpen hQ hc0 hz0 hmx hs
 have hV:=JP.zC hQ.2.1 hme hh.1 (hlv _ hh)
 exact (hV.comp (JP.height_continuousAt hQ hc0 hz0 hmx hs)).inv₀
  (JP.volPos hQ.2.1 hc0 hh.1 hh.2).ne'
lemma zE {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0) (hme:Measurable Q)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0)
  (hlv:NullPositiveLevels Q):
  ContinuousOn (us Q) (Ioo (0:E) 1):=by
 intro s hs
 apply ContinuousAt.continuousWithinAt
 apply (JP.heightSlope_continuousAt hQ hc0 hme hz0 hmx hlv hs).congr_of_eventuallyEq
 filter_upwards [Ioo_mem_nhds hs.1 hs.2] with a ha
 exact iY ha _
lemma zF {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0)
  {s:E} (hs: s∈Ioo 0 1) {x:Sp J.N} (hx:0≤Q x):
  hF1 Q s<Q x ↔ s<hsM Q (Q x):=by
 have hxH:Q x∈Icc 0 (Q 0):=⟨hx,hmx x⟩
 have hxS:hsM Q (Q x)∈Icc 0 1:=
  ⟨heightMass_nonnegative hQ hx,heightMass_le_one hQ hx⟩
 constructor
 · intro hlt
   have h:=(JP.zg hQ.2.1 hc0)
    (JP.height_mem hQ hc0 hz0 hmx ⟨hs.1.le,hs.2.le⟩) hxH hlt
   rwa [JP.massHt hQ hc0 hz0 hmx ⟨hs.1.le,hs.2.le⟩] at h
 · intro hlt
   have h:=(JP.zl hQ hc0 hz0 hmx) ⟨hs.1.le,hs.2.le⟩ hxS hlt
   rwa [JP.htMass hQ hc0 hxH] at h
lemma layerEq {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0) (hme:Measurable Q)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0)
  (hlv:NullPositiveLevels Q) (x:Sp J.N) (hx:0≤Q x):
  heightLayerDensity Q x=Q x:=by
 let t:=hsM Q (Q x)
 have ht: t∈Icc 0 1:=⟨heightMass_nonnegative hQ hx,heightMass_le_one hQ hx⟩
 unfold heightLayerDensity
 calc
  _=∫ s in Ioo (0:E) 1,(Iio t).indicator (hsL Q) s:=by
   apply intEq measurableSet_Ioo
   intro s hs
   have heq:=JP.zF hQ hc0 hz0 hmx hs hx
   simp only [Set.indicator,mem_Iio,heq, t]
  _=∫ s in Ioo (0:E) t,hsL Q s:=by
   rw[setIntegral_indicator measurableSet_Iio]
   have hsets:Ioo (0:E) 1 ∩ Iio t=Ioo (0:E) t:=by
    ext s
    simp only [mem_inter_iff,mem_Ioo,mem_Iio]
    constructor
    · rintro ⟨⟨hs0,_⟩,hst⟩
      exact ⟨hs0,hst⟩
    · intro hs
      exact ⟨⟨hs.1,hs.2.trans_le ht.2⟩,hs.2⟩
   rw[hsets]
  _=∫ s in (0:E)..t,hsL Q s:=by
   rw[←integral_Ioc_eq_integral_Ioo,irL ht.1]
  _=hF1 Q t:=JP.zx hQ hc0 hme hz0 hmx hlv ht
  _=Q x:=JP.htMass hQ hc0 ⟨hx,hmx x⟩
lemma goodSlope_unitSlope {J:Pr} {Q:Pf J.N}
  (hdom:Do J Q) (hc0:ContinuousAt Q 0)
  (hme:Measurable Q) (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0)
  (hlv:NullPositiveLevels Q) {R:E} (hR:0<R)
  (hsupp:∀ x,R≤‖x‖→Q x=0):Slope (us Q):=by
 have hlower:=JP.zB hdom hc0 hz0 hmx hR
  (fun x hx=>hsupp x (by simpa only [mM,dist_zero_right,not_lt] using hx))
 refine ⟨JP.zz hdom hc0 hz0 hmx,
  JP.unitInt hdom hc0 hme hz0 hmx hlv,?_,
  JP.zE hdom hc0 hme hz0 hmx hlv,_,hlower.1,hlower.2⟩
 intro a ha b hb hab
 rw[us,iY ha,iY hb]
 exact JP.slMono hdom hc0 hz0 hmx ha hb hab
end HL.JP
namespace HL
lemma good_unitSlope {P:Pr} {Q:Pf P.N} (hs:Den P Q):
  Slope (us Q):=by
 obtain ⟨R,hR,hsupp,_⟩:=hs.support
 exact JP.goodSlope_unitSlope hs.dom hs.cont hs.meas (hs.nn 0) hs.top hs.levels hR hsupp
end HL
end
end
section
noncomputable section
open MeasureTheory Set Filter TfcTf000 TfcTf000.P2Mass
open scoped Topology
namespace HL
lemma zJ {N:ℕ} {Q:Pf N} {R h:E}
  (hN:1≤N) (hinside:ContinuousOn Q (mB (0:Sp N) R))
  (hout:∀ x,R≤‖x‖→Q x=0)
  (hanti:∀ x y,‖x‖≤‖y‖→Q y≤Q x)
  (hh0:0<h) (hh:h<Q 0):
  ∃ r:E,0<r∧{x | h<Q x}=mB (0:Sp N) r:=by
 let e:=ReflectionCenter.axis (⟨0,hN⟩:Fin N)
 have he:‖e‖=1:=ReflectionCenter.axis_norm _
 have her (t:E) (ht:0≤ t):‖t • e‖= t:=by
  rw[norm_smul,he,mul_one,nA,abs_of_nonneg ht]
 let U:={x:Sp N | h<Q x}
 have hin {x} (hx:x∈U):‖x‖<R:=by
  by_contra! hle
  change h<Q x at hx
  rw[hout x hle] at hx
  exact hh0.asymm hx
 have hopen:IsOpen U:=by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hx':x∈mB (0:Sp N) R:=by
   simpa only [mM,dist_zero_right] using hin hx
  exact (hinside.continuousAt (Metric.isOpen_ball.mem_nhds hx'))
   (isOpen_Ioi.mem_nhds hx)
 let S:=(fun t:E=> t • e) ⁻¹' U
 have hS:IsOpen S:=hopen.preimage (continuous_id.smul continuous_const)
 have hz0:(0:E)∈S:=by
  change h<Q (0 • e)
  simpa using hh
 have hb:BddAbove S:=by
  refine ⟨R,fun t ht=>?_⟩
  have hlt:=hin ht
  change ‖t • e‖<R at hlt
  rw[norm_smul,he,mul_one,nA] at hlt
  exact (le_abs_self t).trans hlt.le
 have hslt {t:E} (ht: t∈S): t< sSup S:=by
  obtain ⟨ε,hε,hsub⟩:=Metric.mem_nhds_iff.mp (hS.mem_nhds ht)
  have hmem: t+ε/2∈mB t ε:=by
   simp only [mM,Real.dist_eq,add_sub_cancel_left,
    abs_of_nonneg (show 0≤ε/2 by linarith)]
   linarith
  exact (lt_csSup_iff hb ⟨0,hz0⟩).mpr ⟨_,hsub hmem,by linarith⟩
 refine ⟨sSup S,hslt hz0,?_⟩
 ext x
 simp only [mem_ofPred_eq,mM,dist_zero_right]
 constructor
 · intro hx
   apply hslt
   change h<Q (‖x‖ • e)
   apply hx.trans_le
   exact hanti _ _ (her ‖x‖ (norm_nonneg x)).le
 · intro hx
   obtain ⟨t,ht,hxt⟩:=(lt_csSup_iff hb ⟨0,hz0⟩).mp hx
   change h<Q (t • e) at ht
   apply ht.trans_le
   apply hanti
   rw[her t ((norm_nonneg x).trans hxt.le)]
   exact hxt.le
lemma layer_rep {P:Pr} (hN:1≤P.N) {Q:Pf P.N}
  (hs:Den P Q):
  Slope (us Q)∧lc P.N (us Q)=ᵐ[vol P.N] Q:=by
 refine ⟨good_unitSlope hs,eF (fun x=>?_)⟩
 obtain ⟨R,_,hout,hinside⟩:=hs.support
 calc
  lc P.N (us Q) x=heightLayerDensity Q x:=by
   apply intEq measurableSet_Ioo
   intro s hmem
   have hh:=JP.htOpen hs.dom hs.cont (hs.nn 0) hs.top hmem
   obtain ⟨r,hr,hset⟩:=zJ hN hinside hout hs.radial hh.1 hh.2
   have hm:(vol P.N).real (mB 0 r)=(hsL Q s)⁻¹:=by
    rw[←hset]
    simp only [hsL,inv_inv]
   have hpos:0<hsL Q s:=by
    rw[hsL,hset,ball_real_mass hr]
    exact inv_pos.mpr (mul_pos (pow_pos hr _) (unitBallMass_pos _))
   have hradius:=ballRadius_eq_of_ball_mass hN hpos hr hm
   have hx:hF1 Q s<Q x ↔ ‖x‖<br P.N (hsL Q s):=by
    rw[hradius]
    exact (Set.ext_iff.mp hset x).trans (by simp only [mM,dist_zero_right])
   simp only [bl,us,iY hmem,←hx]
  _=Q x:=JP.layerEq hs.dom hs.cont hs.meas (hs.nn 0) hs.top hs.levels
   x (hs.nn x)
end HL
end
end
section
namespace HL
open TfcTf000 TfcTf000.P2Mass MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
lemma zL {P:Pr} (hp:P.p≠0)
  {Q w:Pf P.N} (hQ:∀ᵐ x ∂vol P.N,Q x=|w x|^P.p):
  localEnergy P w=(∫ x,(Q x)^(2/P.p) ∂vol P.N)/2 +
   (∫ x,(Q x)^(P.q/P.p) ∂vol P.N)/P.q ∧
  interaction P w=dI P Q:=by
 have hpow (r:E):∀ᵐ x ∂vol P.N,|w x|^r=(Q x)^(r/P.p):=by
  filter_upwards [hQ] with x hx
  rw[hx,←rpMul (abs_nonneg _),show P.p*(r/P.p)=r by field_simp]
 have h2:massL2 w=(∫ x,(Q x)^(2/P.p) ∂vol P.N):=by
  apply intAe
  filter_upwards [hpow 2] with x hx
  simpa only [Real.rpow_two] using hx
 have hq:localLq P.q w=(∫ x,(Q x)^(P.q/P.p) ∂vol P.N):=
  intAe (hpow P.q)
 refine ⟨by rw [localEnergy,h2,hq],?_⟩
 have hpot (x:Sp P.N):potential P w x=densityPotential P Q x:=by
  apply intAe
  filter_upwards [hQ] with y hy
  rw[absPow,hy]
 apply intAe
 filter_upwards [hQ] with x hx
 rw[hpot,absPow,hx,mul_comm]
end
end HL
end
section
noncomputable section
namespace HG
open HL
open TfcTf000 TfcTf000.P2Mass TfcTf000.RadialBoundary
open TfcTf000.OriginalPositiveInverse MeasureTheory Set
open scoped ENNReal Topology
lemma zM {P:Pr} {Q:Pf P.N} (hQ:Den P Q)
  {s:E} (hs: s∈Icc 0 1):pr (us Q) s=hF1 Q s:=by
 calc
  _=∫ a in Ioo (0:E) s,hsL Q a:=by
   apply intEq measurableSet_Ioo
   intro a ha
   exact iY (show a∈Ioo (0:E) 1 from ⟨ha.1,ha.2.trans_le hs.2⟩) _
  _=∫ a in (0:E)..s,hsL Q a:=by
   rw[irL hs.1,integral_Ioc_eq_integral_Ioo]
  _=hF1 Q s:=HL.JP.zx hQ.dom hQ.cont hQ.meas
   (hQ.nn 0) hQ.top hQ.levels hs
lemma primLt {P:Pr} {Q:Pf P.N} (hQ:Den P Q)
  {s:E} (hs: s∈Ioo 0 1):pr (us Q) s<Q 0:=by
 rw[zM hQ ⟨hs.1.le,hs.2.le⟩]
 exact (HL.JP.htOpen hQ.dom hQ.cont (hQ.nn 0) hQ.top hs).2
lemma normPot {P:Pr} {u:Pf P.N}
  (hu:IsGroundState P u) (w:WeakRadialWitness u) {x y:Sp P.N}
  (h:‖x‖<‖y‖):potential P u y< potential P u x:=by
 let i:Fin P.N:=⟨0,hu.isAdmissible.N_pos⟩
 let θ:=ReflectionCenter.axis i
 have hθ:‖θ‖=1:=ReflectionCenter.axis_norm i
 have hn (z:Sp P.N):‖‖z‖ • θ‖=‖z‖:=by
  rw[norm_smul,nA,abs_of_nonneg (norm_nonneg z),hθ,mul_one]
 rw[original_potential_same_norm hu.isSolution hu.isAdmissible w (hn y).symm,
  original_potential_same_norm hu.isSolution hu.isAdmissible w (hn x).symm]
 exact ground_potential_strictAntiOn_general hu w hθ (norm_nonneg _) (norm_nonneg _) h
lemma zP {N:ℕ} {Q:Pf N} {R:E}
  (hout:∀ x,R≤‖x‖→Q x=0)
  (horder:∀ x y,‖x‖<‖y‖→‖y‖<R→Q y<Q x):
  NullPositiveLevels Q:=by
 let:(vol N).IsAddHaarMeasure:=by unfold vol; infer_instance
 intro h hh
 by_cases hn:{x | Q x=h}.Nonempty
 · obtain ⟨x,hx⟩:=hn
   change Q x=h at hx
   have hin {z} (hz:Q z=h):‖z‖<R:=by
    by_contra! houtside
    exact hh.1.ne' (hz.symm.trans (hout z houtside))
   have hxne:‖x‖≠0:=by
    intro hz0
    exact hh.2.ne (hx.symm.trans (congrArg Q (norm_eq_zero.mp hz0)))
   apply measure_mono_null (t:=Metric.sphere 0 ‖x‖) _
    (Measure.addHaar_sphere_of_ne_zero (vol N) 0 hxne)
   intro z hz
   change Q z=h at hz
   simp only [Metric.mem_sphere,dist_zero_right]
   rcases lt_trichotomy ‖z‖ ‖x‖ with hl|he|hl
   · have bad:=horder z x hl (hin hx)
     exact (lt_irrefl h (by simpa only [hx,hz] using bad)).elim
   · exact he
   · have bad:=horder x z hl (hin hz)
     exact (lt_irrefl h (by simpa only [hx,hz] using bad)).elim
 · rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty]
lemma ballLp {N:ℕ} {Q:Pf N} {R:E}
  (hme:Measurable Q) (hnn:∀ x,0≤Q x) (hpeak:∀ x,Q x≤Q 0)
  (hout:∀ x,R≤‖x‖→Q x=0) (j:ℝ≥0∞):MemLp Q j (vol N):=by
 have hfinite:vol N (mB (0:Sp N) R)≠∞:=by
  unfold vol
  exact measure_ball_lt_top.ne
 apply (memLp_indicator_const j measurableSet_ball.nullMeasurableSet (Q 0) (.inr hfinite)).mono'
  hme.aestronglyMeasurable
 apply eF
 intro x
 rw[nA,abs_of_nonneg (hnn x)]
 by_cases hx:x∈mB (0:Sp N) R
 · simpa only [iY hx] using hpeak x
 · rw [iN hx,hout x (by simpa only [mM,dist_zero_right,not_lt] using hx)]
lemma massPos {P:Pr} {u:Pf P.N}
  (hu:IsGroundState P u) (hp:2<P.p):0<localLq P.p u:=by
 refine lt_of_le_of_ne (localLq_nonneg _ _) ?_
 intro hz
 have hnn:(0:Pf P.N)≤ᵐ[vol P.N] absPow P.p u:=
  eF (fun x=>rN (abs_nonneg (u x)) _)
 have hae:=(integral_eq_zero_iff_of_nonneg_ae hnn
  (density_integrable hu.isAdmissible hu.isSolution.1 hp)).mp hz.symm
 apply hu.isSolution.2.2.1
 filter_upwards [hae] with x hx
 exact abs_eq_zero.mp ((Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg (u x))).mp hx).1
lemma zS {P:Pr} {u:Pf P.N} (hu:IsGroundState P u)
  (hp:2<P.p) (w:WeakRadialWitness u):
  ∃ t:E,0< t∧∃ Q:Pf P.N,Den P Q ∧
   (∀ᵐ x ∂vol P.N,Q x=|dilate t u x|^P.p) ∧
   (∀ s∈Ioo (0:E) 1,pr (us Q) s≤Q 0) ∧
   Q 0=(LargeQ.innerProfile (params:=P) w 0*w.innerTrace w.supportRadius)^P.p:=by
 classical
 let M:=localLq P.p u
 have hM:0<M:=massPos hu hp
 let t:=M⁻¹^((P.N:E)⁻¹)
 have ht:0< t:=rP (inv_pos.mpr hM) _
 have htp: t^P.N=M⁻¹:=Real.rpow_inv_natCast_pow (inv_nonneg.mpr hM.le)
  hu.isAdmissible.N_pos.ne'
 let C:Sp P.N→Sp P.N:=fun x=> t⁻¹ • x
 let v:=jumpGroundRepresentative (params:=P) w
 let Q:Pf P.N:=fun x=>v (C x)^P.p
 let R:= t*w.supportRadius
 have hR:0<R:=mul_pos ht (w.supportRadius_pos hu.isAdmissible hu.isSolution hp)
 have hn (x):‖C x‖=‖x‖/t:=by
  rw[show C x= t⁻¹ • x by rfl,norm_smul,nA,abs_of_pos (inv_pos.mpr ht),
   div_eq_mul_inv,mul_comm]
 have scaled (x):‖C x‖<w.supportRadius ↔ ‖x‖<R:=by
  rw[hn,div_lt_iff₀ ht,mul_comm w.supportRadius t]
 have hcanonical:=ground_canonical_p_gt_two w hu hp
 have hmin (x) (hx:‖x‖<w.supportRadius):BoundaryScalar.jumpValue P.p P.q≤v x:=
  hcanonical.2.2.1 x hx
 have heq (x) (hx:‖x‖<w.supportRadius):BoundaryScalar.boundaryNonlinearity P.p P.q (v x)=
   potential P u x:=hcanonical.2.2.2 x hx
 have hvout (x) (hx:w.supportRadius≤‖x‖):v x=0:=by
  unfold v jumpGroundRepresentative
  exact iN (by simpa only [mM,dist_zero_right,not_lt] using hx) _
 have hvnn (x):0≤v x:=by
  by_cases hin:‖x‖<w.supportRadius
  · exact (Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p).le.trans (hmin x hin)
  · rw [hvout x (le_of_not_gt hin)]
 have hnn (x):0≤Q x:=rN (hvnn _) _
 have hout (x) (hx:R≤‖x‖):Q x=0:=by
  change (v (C x))^P.p=0
  rw[hvout _ (le_of_not_gt (fun h=>hx.not_gt ((scaled x).mp h))),
   zr hu.isAdmissible.p_pos.ne']
 have hm:=Endpoint.boundary_strictMonoOn_jump_branch hp hu.isAdmissible.q_gt_p
 have hstrict (x y) (hxy:‖x‖<‖y‖) (hy:‖y‖<R):Q y<Q x:=by
  have xinside:=(scaled x).mpr (hxy.trans hy)
  have yinside:=(scaled y).mpr hy
  have ls:‖C x‖<‖C y‖:=by rw [hn,hn]; exact div_lt_div_of_pos_right hxy ht
  apply Real.rpow_lt_rpow (hvnn _) _ hu.isAdmissible.p_pos
  apply (hm.lt_iff_lt (hmin _ yinside) (hmin _ xinside)).mp
  rw[heq _ yinside,heq _ xinside]
  exact normPot hu w ls
 have hanti (x y) (hxy:‖x‖≤‖y‖):Q y≤Q x:=by
  by_cases hy:‖y‖<R
  · rcases lt_or_eq_of_le hxy with hlt|hs
    · exact (hstrict x y hlt hy).le
    · have xinside:=(scaled x).mpr (hs.trans_lt hy)
      have yinside:=(scaled y).mpr hy
      have qeq:‖C y‖=‖C x‖:=by rw [hn,hn,hs]
      have hv:v (C y)=v (C x):=by
       apply hm.injOn (hmin _ yinside) (hmin _ xinside)
       rw[heq _ yinside,heq _ xinside]
       exact original_potential_same_norm hu.isSolution hu.isAdmissible w qeq
      change v (C y)^P.p≤v (C x)^P.p
      rw[hv]
  · rw [hout y (le_of_not_gt hy)]
    exact hnn x
 have hpeak (x):Q x≤Q 0:=hanti 0 x (by simp)
 have hcontC:Continuous C:=by dsimp only [C]; fun_prop
 have hmap:MapsTo C (mB 0 R) (mB 0 w.supportRadius):=by
  intro x hx
  simpa only [mM,dist_zero_right] using (scaled x).mpr
   (by simpa only [mM,dist_zero_right] using hx)
 have hc0:ContinuousOn Q (mB 0 R):=
  (Real.continuous_rpow_const hu.isAdmissible.p_pos.le).comp_continuousOn
   (hcanonical.2.1.comp hcontC.continuousOn hmap)
 have hme:Measurable Q:=by
  let B:=mB (0:Sp P.N) R
  have hpw:Measurable (B.piecewise Q (fun _=>0)):=
   hc0.measurable_piecewise continuousOn_const measurableSet_ball
  have hpweq:B.piecewise Q (fun _=>0)=Q:=by
   funext x
   by_cases hx:x∈B
   · simp [piecewise,hx]
   · have hr:R≤‖x‖:=by simpa only [B,mM,dist_zero_right,not_lt] using hx
     simp [piecewise,hx,hout x hr]
  rwa [hpweq] at hpw
 have hae:∀ᵐ x ∂vol P.N,Q x=|dilate t u x|^P.p:=by
  have hh:=(Measure.quasiMeasurePreserving_smul (volume:Measure (Sp P.N))
   (inv_ne_zero ht.ne')).ae hcanonical.1
  filter_upwards [hh] with x hx
  change u (C x)=v (C x) at hx
  change v (C x)^P.p=|u (C x)|^P.p
  rw[hx,abs_of_nonneg (hvnn _)]
 have hsM:∫ x,Q x ∂vol P.N=1:=by
  calc
   _=localLq P.p (dilate t u):=intAe hae
   _= t^P.N*M:=localLq_dilate P.p u ht
   _=1:=by rw [htp,inv_mul_cancel₀ hM.ne']
 have hlp:=ballLp hme hnn hpeak hout
 have hgood:Den P Q:=⟨⟨eF hnn,memLp_one_iff_integrable.mp (hlp 1),
   hsM,hlp _⟩,hme,hc0.continuousAt (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self hR)),zP hout hstrict,hnn,hpeak,hanti,
   R,hR,hout,hc0⟩
 refine ⟨t,ht,Q,hgood,hae,fun s hs=>(primLt hgood hs).le,?_⟩
 apply congrArg (fun a:E=>a^P.p)
 have hz:(0:Sp P.N)∈mB 0 w.supportRadius:=
  Metric.mem_ball_self (w.supportRadius_pos hu.isAdmissible hu.isSolution hp)
 rw[(w.jump_law_of_groundState hu hp).2.1]
 simp only [C,smul_zero,v,jumpGroundRepresentative,iY hz,LargeQ.innerProfile,smul_zero]
 exact (div_mul_cancel₀ _ (Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p).ne').symm
end HG
end
end
section
noncomputable section
open MeasureTheory Set TfcTf000 TfcTf000.P2Mass
namespace HW
def pm (b x y:E):=((x^b+y^b)/2:E)^(b⁻¹)
def mix (b:E) (k l:E→E):=fun s=>pm b (k s) (l s)
def V (N:ℕ) (K:E) (x:Sp N):E:=
 ∫ y in mB (0:Sp N) 1,rieszKernel N K (x-y) ∂vol N
def ballD (N:ℕ) (K a b:E):E:=
 ∫ x,bl N (fun _=>a) 0 x *
  (∫ y,rieszKernel N K (x-y)*bl N (fun _=>b) 0 y ∂vol N) ∂vol N
def cut (t c:E) (k:E→E):E→E:=fun s=>if s< t then c else k s
def pres (p q T x:E):=((max T x)^(2/p-1)+(max T x)^(q/p-1))/p
def cost (p q:E) (x:E):=x^(2/p)/2+x^(q/p)/q
end HW
end
end
section
open MeasureTheory Set TfcTf000 TfcTf000.P2Mass HL
namespace HW
variable {O x y a b:E}
lemma pm_pos (O:E) (hx:0<x) (hy:0<y):0< pm O x y:=
 rP (by positivity) _
lemma pm_mono (hb:0<O) (hx:0<x) (hy:0<y) (hxa:x≤a) (hyb:y≤b):
  pm O x y≤ pm O a b:=by
 exact rpLe (by positivity) (div_le_div_of_nonneg_right
  (add_le_add (rpLe hx.le hxa hb.le) (rpLe hy.le hyb hb.le))
   two_pos.le) (inv_pos.mpr hb).le
lemma pm_same (hb:0<O) (hx:0<x):pm O x x=x:=by
 rw[pm,add_self_div_two,rrI hx.le hb.ne']
lemma pm_le (hb:0<O) (hb':O≤1) (hx:0<x) (hy:0<y):
  pm O x y≤(x+y)/2:=by
 have h:=(convexOn_rpow ((one_le_inv₀ hb).mpr hb')).2
  (show x^O∈Ici (0:E) by exact (rP hx _).le)
  (show y^O∈Ici (0:E) by exact (rP hy _).le)
  (show (0:E)≤1/2 by norm_num) (show (0:E)≤1/2 by norm_num) (by norm_num)
 simp only [smul_eq_mul,rrI hx.le hb.ne',rrI hy.le hb.ne'] at h
 convert h using 1
 · unfold pm; congr 1; ring
 · ring
lemma pm_bound (hb:0<O) (hb':O≤1) (ha:0<a) (hd:0<b)
  (hx:0<x) (hy:0<y):
  pm O x y≤(pm O a b*(a^O/(a^O+b^O))/a)*x +
        (pm O a b*(b^O/(a^O+b^O))/b)*y:=by
 have hD:0<a^O+b^O:=by positivity
 have hA:=rP ha O
 have hB:=rP hd O
 have h:=(convexOn_rpow ((one_le_inv₀ hb).mpr hb')).2
  (show (x/a)^O∈Ici (0:E) from (rP (by positivity) _).le)
  (show (y/b)^O∈Ici (0:E) from (rP (by positivity) _).le)
  (div_pos hA hD).le (div_pos hB hD).le (by rw [←add_div,div_self hD.ne'])
 simp only [smul_eq_mul,rrI (div_pos hx ha).le hb.ne',
  rrI (div_pos hy hd).le hb.ne'] at h
 rw[Real.div_rpow hx.le ha.le,Real.div_rpow hy.le hd.le] at h
 have ht:=mul_le_mul_of_nonneg_left h (pm_pos O ha hd).le
 convert ht using 1
 · conv_rhs=>unfold pm; rw [←Real.mul_rpow (by positivity) (by positivity)]
   unfold pm
   congr 1
   field_simp
 · ring
variable {k l:E→E}
lemma slPos (hk:Slope k) {s:E} (hs: s∈Ioo (0:E) 1):0<k s:=by
 obtain ⟨_,hp,h⟩:=hk.lower
 exact hp.trans_le (h s hs)
lemma mix_good (hb:0<O) (hb':O≤1) (hk:Slope k) (hl:Slope l):
  Slope (mix O k l):=by
 obtain ⟨x,hx,hkx⟩:=hk.lower
 obtain ⟨y,hy,hly⟩:=hl.lower
 have hme:Measurable (mix O k l):=
  (((hk.meas.pow_const O).add (hl.meas.pow_const O)).div_const _).pow_const _
 refine ⟨hme,?_,fun _ hu _ hv h=>pm_mono hb (slPos hk hu) (slPos hl hu)
  (hk.mono hu hv h) (hl.mono hu hv h),?_,_,pm_pos O hx hy,
  fun s hs=>pm_mono hb hx hy (hkx s hs) (hly s hs)⟩
 · apply ((hk.int.add hl.int).div_const 2).mono' hme.aestronglyMeasurable
   filter_upwards [self_mem_ae_restrict (μ:=(volume:Measure E)) measurableSet_Ioo] with s hs
   have h:=slPos hk hs
   have h':=slPos hl hs
   rw[nA,mix,abs_of_pos (pm_pos O h h')]
   exact pm_le hb hb' h h'
 · exact (((hk.cont.rpow_const (fun _ _=>Or.inr hb.le)).add
    (hl.cont.rpow_const (fun _ _=>Or.inr hb.le))).div_const 2).rpow_const
     (fun _ _=>Or.inr (inv_pos.mpr hb).le)
lemma prim_mix (hb:0<O) (hb':O≤1) (hk:Slope k) (hl:Slope l)
  {s:E} (hs: s∈Ioc (0:E) 1)
  (ha:0< pr k s) (hd:0< pr l s):
  pr (mix O k l) s≤ pm O (pr k s) (pr l s):=by
 have hsub:Ioo 0 s ⊆ Ioo (0:E) 1:=fun _ h=>⟨h.1,h.2.trans_le hs.2⟩
 let a:=pr k s
 let b:=pr l s
 let A:=pm O a b*(a^O/(a^O+b^O))/a
 let B:=pm O a b*(b^O/(a^O+b^O))/b
 have ik:=(hk.int.mono_set hsub).const_mul A
 have il:=(hl.int.mono_set hsub).const_mul B
 refine (setIntegral_mono_on ((mix_good hb hb' hk hl).int.mono_set hsub)
  (ik.add il) measurableSet_Ioo (fun z hz=>pm_bound hb hb' ha hd
   (slPos hk (hsub hz)) (slPos hl (hsub hz)))).trans_eq ?_
 simp only [Pi.add_apply,intAdd ik il,intCM]
 change A*a+B*b=pm O a b
 have hD:0<a^O+b^O:=add_pos (rP ha _) (rP hd _)
 change 0<a at ha
 change 0<b at hd
 dsimp [A,B]
 field_simp
end HW
end
section
noncomputable section
namespace HW
open HL TfcTf000.P2Mass MeasureTheory Set Filter
open scoped Topology
lemma prim_deriv {k:E→E} (hk:Slope k) {s:E} (hs: s∈Ioo (0:E) 1):
  HasDerivAt (pr k) (k s) s:=
 curvePrimitive_hasDerivAt hk.meas hk.int hs ((hk.cont s hs).continuousAt (Ioo_mem_nhds hs.1 hs.2))
lemma z2 {k:E→E} (hk:Slope k):
  StrictMonoOn (pr k) (Icc (0:E) 1):=by
 apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (curvePrimitive_continuousOn hk.int)
 intro s hs
 rw[interior_Icc] at hs
 rw[(prim_deriv hk hs).deriv]
 exact slPos hk hs
lemma z3 {k l:E→E} (hk:Slope k) (hl:Slope l)
  {T t r:E} (_hT:0<T) (ht: t∈Ioo (0:E) 1) (hr:r∈Ioo (0:E) 1)
  (ekt:pr k t=T) (elr:pr l r=T)
  (hk0:∀ s∈Ioo (0:E) t,k s=T/t) (hl0:∀ s∈Ioo (0:E) r,l s=T/r)
  (hne:¬ EqOn k l (Ioo (0:E) 1)):
  ∃ s∈Ioo (0:E) 1,pr k s≠pr l s ∧
   T< max (pr k s) (pr l s):=by
 by_contra hmiss
 have heq {s:E} (hs: s∈Ioo (0:E) 1)
   (hm:T< max (pr k s) (pr l s)):
   pr k s=pr l s:=by
  by_contra hne'
  exact hmiss ⟨s,hs,hne',hm⟩
 have hkc {s:E} (hs: s∈Ioo (0:E) 1) (hh: t< s):T< pr k s:=by
  rw[←ekt]
  exact z2 hk (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs) hh
 have htc: t=r:=by
  rcases lt_trichotomy t r with hh | hh | hh
  · have hi:=hkc hr hh
    exact (hi.ne' ((heq hr (hi.trans_le (le_max_left _ _))).trans elr)).elim
  · exact hh
  · have hi:T< pr l t:=elr ▸
     z2 hl (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self ht) hh
    exact (hi.ne (ekt.symm.trans (heq ht (hi.trans_le (le_max_right _ _))))).elim
 subst r
 have hpr {s:E} (hs: s∈Ioo (0:E) 1):pr k s=pr l s:=by
  rcases le_or_gt s t with hb | hb
  · apply intEq measurableSet_Ioo
    intro a ha
    have hua:a∈Ioo (0:E) t:=⟨ha.1,ha.2.trans_le hb⟩
    exact (hk0 a hua).trans (hl0 a hua).symm
  · exact heq hs ((hkc hs hb).trans_le (le_max_left _ _))
 apply hne
 intro s hs
 have hh:pr l=ᶠ[𝓝 s] pr k:=by
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
  exact (hpr hy).symm
 exact ((prim_deriv hk hs).congr_of_eventuallyEq hh).unique (prim_deriv hl hs)
end HW
end
end
section
open TfcTf000 TfcTf000.BoundaryScalar Set
namespace HW
variable {p q T x y O:E}
lemma jump_data (hp:2< p) (hq: p<q):
  let T:=(jumpValue p q)^p
  0<T∧cost p q T=T*pres p q T T ∧
  p-2≤(q-p)*T^((q-2)/p):=by
 have hj:=Endpoint.jumpValue_pos hp hq
 have h:=Endpoint.jumpValue_power hp hq
 have hu:0< p:=by linarith
 have hv:0<q:=by linarith
 have hd:0<q-p:=sub_pos.mpr hq
 intro T
 have ht:0<T:=rP hj _
 have he:T^((q-2)/p)=q*(p-2)/(2*(q-p)):=by
  dsimp [T]
  rw[←rpMul hj.le,mul_div_cancel₀ _ hu.ne']
  exact h
 refine ⟨ht,?_,?_⟩
 · rw [cost,pres,max_self,Real.rpow_sub_one ht.ne',Real.rpow_sub_one ht.ne',
    show q/p=2/p+(q-2)/p by ring,rpAdd ht,he]
   field_simp
   ring
 · rw [he]
   have h':=mul_le_mul_of_nonneg_right (show 2≤q by linarith) (sub_nonneg.mpr hp.le)
   field_simp
   linarith
lemma z5 (hp:2< p) (hq: p<q) (ht:0<T)
  (hj: p-2≤(q-p)*T^((q-2)/p)):Monotone (pres p q T):=by
 have hu:0< p:=by linarith
 let F:=fun x:E=>x^(2/p-1)+x^(q/p-1)
 have hF:MonotoneOn F (Ici T):=by
  have hc:ContinuousOn F (Ici T):=
   (continuousOn_id.rpow_const (fun _ hx=>Or.inl (ht.trans_le hx).ne')).add
    (continuousOn_id.rpow_const (fun _ hx=>Or.inl (ht.trans_le hx).ne'))
  have hd (z:E) (hz:z∈interior (Ici T)):
    HasDerivAt F ((2/p-1)*z^(2/p-1-1)+(q/p-1)*z^(q/p-1-1)) z:=by
   have hv:0<z:=ht.trans_le (interior_subset hz)
   exact (drC (Or.inl hv.ne')).add
    (drC (Or.inl hv.ne'))
  refine monotoneOn_of_deriv_nonneg (convex_Ici T) hc (fun z hz=>(hd z hz).differentiableAt.differentiableWithinAt) ?_
  intro z hz
  have hv:T≤z:=interior_subset hz
  have hz0:=ht.trans_le hv
  rw[(hd z hz).deriv,show q/p-1-1=2/p-1-1+(q-2)/p by ring,rpAdd hz0]
  have h:=hj.trans (mul_le_mul_of_nonneg_left
   (rpLe ht.le hv (div_nonneg (by linarith) hu.le)) (sub_nonneg.mpr hq.le))
  have h':0≤(2/p-1)+(q/p-1)*z^((q-2)/p):=by field_simp; linarith
  convert mul_nonneg h' (rP hz0 (2/p-1-1)).le using 1
  ring
 exact fun _ _ he=>div_le_div_of_nonneg_right (hF (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr (le_max_left _ _))
  (max_le_max_left _ he)) hu.le
lemma neg_strict {r:E} (hr:r<0):
  StrictConvexOn E (Ioi 0) (fun x:E=>x^r):=by
 apply strictConvexOn_of_deriv2_pos' (convex_Ioi 0)
 · exact continuousOn_id.rpow_const (fun _ hx=>Or.inl (ne_of_gt hx))
 intro x hx
 change 0<deriv (deriv (fun x:E=>x^r)) x
 rw[Real.deriv_rpow_const',deriv_const_mul_field,Real.deriv_rpow_const]
 exact mul_pos_of_neg_of_neg hr (mul_neg_of_neg_of_pos (by linarith) (rP hx _))
lemma press_pair (hp:2< p) (hq: p<q) (hb:0<O) (hm:1+O≤q/p)
  (ht:0<T) (hj: p-2≤(q-p)*T^((q-2)/p))
  (hx:0<x) (hy:0<y) {z:E} (hz:z≤ pm O x y):
  pres p q T z≤(pres p q T x+pres p q T y)/2 ∧
  (x≠y→T< max x y→pres p q T z<(pres p q T x+pres p q T y)/2):=by
 have hu:0< p:=by linarith
 let X:=max T x
 let Y:=max T y
 have hX:0<X:=ht.trans_le (le_max_left _ _)
 have hY:0<Y:=ht.trans_le (le_max_left _ _)
 have hv:=z5 hp hq ht hj
  (hz.trans (pm_mono hb hx hy (le_max_right T x) (le_max_right T y)))
 have ht':T≤ pm O X Y:=(pm_same hb ht).symm.le.trans
  (pm_mono hb ht ht (le_max_left _ _) (le_max_left _ _))
 by_cases he:X=Y
 · change pres p q T z≤ pres p q T (pm O X Y) at hv
   rw[he,pm_same hb hY] at hv
   constructor
   · unfold pres at *
     rw[max_eq_right (show T≤Y from le_max_left _ _)] at hv
     change _≤((X^_+X^_)/p+(Y^_+Y^_)/p)/2
     rwa [he,add_self_div_two]
   · intro hne hmx
     unfold X Y at he
     rcases lt_max_iff.mp hmx with h|h<;>grind
 have ha:O⁻¹*(2/p-1)<0:=mul_neg_of_pos_of_neg (inv_pos.mpr hb)
  (sub_neg.mpr ((div_lt_one hu).mpr hp))
 have hd:1≤O⁻¹*(q/p-1):=(le_inv_mul_iff₀ hb).mpr (by linarith)
 have h1:=(neg_strict ha).2 (show X^O∈Ioi (0:E) from rP hX _)
  (show Y^O∈Ioi (0:E) from rP hY _)
  (fun h=>he (by rw [←rrI hX.le hb.ne',h,rrI hY.le hb.ne'])) (show (0:E)<1/2 by norm_num)
  (show (0:E)<1/2 by norm_num) (by norm_num)
 have h2:=(convexOn_rpow hd).2 (show X^O∈Ici (0:E) from (rP hX _).le)
  (show Y^O∈Ici (0:E) from (rP hY _).le)
  (show (0:E)≤1/2 by norm_num) (show (0:E)≤1/2 by norm_num) (by norm_num)
 have heq:1/2*X^O+1/2*Y^O=(X^O+Y^O)/2:=by ring
 have hnn:0≤(X^O+Y^O)/2:=by positivity
 simp only [smul_eq_mul,heq,rpMul hnn,rpMul (rP hX O).le,
  rpMul (rP hY O).le,rrI hX.le hb.ne',
  rrI hY.le hb.ne'] at h1 h2
 suffices hlt:pres p q T z<(pres p q T x+pres p q T y)/2 from
  ⟨hlt.le,fun _ _=>hlt⟩
 refine lt_of_le_of_lt hv ?_
 unfold pres
 rw[max_eq_right ht',←add_div,div_right_comm]
 apply div_lt_div_of_pos_right _ hu
 change (pm O X Y)^(2/p-1)+(pm O X Y)^(q/p-1)<
  ((X^(2/p-1)+X^(q/p-1))+(Y^(2/p-1)+Y^(q/p-1)))/2
 unfold pm
 linarith only [h1,h2]
end HW
end
section
open Set MeasureTheory TfcTf000 TfcTf000.P2Mass HL
namespace HW
lemma cost_lt {p q O:E} (hp:2< p) (hq: p<q) (hb:0<O)
  (hb':O≤1) (hm:1+O≤q/p)
  {k l:E→E} (hk:Slope k) (hl:Slope l)
  {T t r:E} (hT:0<T) (hj: p-2≤(q-p)*T^((q-2)/p))
  (ht: t∈Ioo (0:E) 1) (hr:r∈Ioo (0:E) 1)
  (ekt:pr k t=T) (elr:pr l r=T)
  (hk0:∀ s∈Ioo (0:E) t,k s=T/t) (hl0:∀ s∈Ioo (0:E) r,l s=T/r)
  (hne:¬ EqOn k l (Ioo (0:E) 1)):
  (∫ s in Ioo (0:E) 1,pres p q T (pr (mix O k l) s))<
   ((∫ s in Ioo (0:E) 1,pres p q T (pr k s))+
    (∫ s in Ioo (0:E) 1,pres p q T (pr l s)))/2:=by
 let j:=mix O k l
 have h:=mix_good hb hb' hk hl
 let F (u:E→E) (s:E):=pres p q T (pr u s)
 let G (s:E):=(F k s+F l s)/2
 have fc {u:E→E} (hu:Slope u):ContinuousOn (F u) (Icc (0:E) 1):=by
  have hc:=(continuousOn_const (c:=T)).sup (curvePrimitive_continuousOn hu.int)
  have hv (s:E):max T (pr u s)≠0:=(hT.trans_le (le_max_left _ _)).ne'
  exact ((hc.rpow_const (fun s _=>Or.inl (hv s))).add
   (hc.rpow_const (fun s _=>Or.inl (hv s)))).div_const p
 have fi {u:E→E} (hu:Slope u):IOm (F u) (Ioo (0:E) 1):=
  (fc hu).integrableOn_Icc.mono_set Ioo_subset_Icc_self
 have gi:IOm G (Ioo (0:E) 1):=((fi hk).add (fi hl)).div_const 2
 have pos {u:E→E} (hu:Slope u) {s:E} (hs: s∈Ioo (0:E) 1):
   0< pr u s:=by
  simpa only [curvePrimitive_zero] using z2 hu (left_mem_Icc.mpr zero_le_one)
   (Ioo_subset_Icc_self hs) hs.1
 have pair (s:E) (hs: s∈Ioo (0:E) 1):=
  press_pair hp hq hb hm hT hj (pos hk hs) (pos hl hs)
   (prim_mix hb hb' hk hl ⟨hs.1,hs.2.le⟩ (pos hk hs) (pos hl hs))
 have he:F j≤ᵐ[volume.restrict (Ioo (0:E) 1)] G:=by
  filter_upwards [self_mem_ae_restrict (μ:=(volume:Measure E)) measurableSet_Ioo] with s hs
  exact (pair s hs).1
 have hlt:(∫ s in Ioo (0:E) 1,F j s)<∫ s in Ioo (0:E) 1,G s:=by
  refine (integral_mono_ae (fi h) gi he).lt_of_ne ?_
  intro heq
  have eqfg:=Measure.eqOn_open_of_ae_eq (μ:=volume)
   ((integral_eq_iff_of_ae_le (fi h) gi he).1 heq) isOpen_Ioo
   ((fc h).mono Ioo_subset_Icc_self)
   ((((fc hk).add (fc hl)).div_const 2).mono Ioo_subset_Icc_self)
  obtain ⟨s,hs,hn,hh⟩:=z3 hk hl hT ht hr ekt elr hk0 hl0 hne
  exact ((pair s hs).2 hn hh).ne (eqfg hs)
 unfold G at hlt
 rw[integral_div,intAdd (fi hk) (fi hl)] at hlt
 exact hlt
lemma mix_cross {O T t r:E} (hb:0<O) (hb':O≤1)
  {k l:E→E} (hk:Slope k) (hl:Slope l) (hT:0<T)
  (ht: t∈Ioo (0:E) 1) (hr:r∈Ioo (0:E) 1)
  (hk0:∀ s∈Ioo (0:E) t,k s=T/t) (hl0:∀ s∈Ioo (0:E) r,l s=T/r):
  ∃ u∈Ioo (0:E) 1,pr (mix O k l) u=T:=by
 have low {f:E→E} (hf:Slope f) {a:E} (ha:a∈Ioo (0:E) 1)
   (hf0:∀ s∈Ioo (0:E) a,f s=T/a) {s:E} (hs: s∈Ioo (0:E) 1):
   T/a≤f s:=by
  obtain ⟨v,hv,hvs⟩:=exists_between (lt_min hs.1 ha.1)
  rw[←hf0 v ⟨hv,(lt_min_iff.mp hvs).2⟩]
  exact hf.mono ⟨hv,hvs.trans_le ((min_le_left _ _).trans hs.2.le)⟩ hs (lt_min_iff.mp hvs).1.le
 let D:=min (T/t) (T/r)
 have hD:T<D:=lt_min ((lt_div_iff₀ ht.1).mpr (mul_lt_of_lt_one_right hT ht.2))
  ((lt_div_iff₀ hr.1).mpr (mul_lt_of_lt_one_right hT hr.2))
 have h:=mix_good hb hb' hk hl
 have H:T< pr (mix O k l) 1:=by
  apply hD.trans_le
  have H:=setIntegral_mono_on (intC (C:=D) (by simp [rvI]))
   h.int measurableSet_Ioo (fun s hs=>(pm_same hb (hT.trans hD)).symm.le.trans
    (pm_mono hb (hT.trans hD) (hT.trans hD) ((min_le_left _ _).trans (low hk ht hk0 hs))
     ((min_le_right _ _).trans (low hl hr hl0 hs))))
  simpa [setIntegral_const,vrI,pr] using H
 exact intermediate_value_Ioo zero_le_one (curvePrimitive_continuousOn h.int)
  (show T∈Ioo _ _ from ⟨by rw [curvePrimitive_zero]; exact hT,H⟩)
end HW
end
section
noncomputable section
namespace HW
open HL TfcTf000 TfcTf000.P2Mass TfcTf000.RadialBoundary
open TfcTf000.BoundaryScalar TfcTf000.LargeQ TfcTf000.OriginalPositiveInverse
open MeasureTheory Set Filter
lemma jumpLt {P:Pr} {u:Pf P.N} (hu:IsGroundState P u)
  (hp:2<P.p) (w:WeakRadialWitness u):jumpValue P.p P.q<
   innerProfile (params:=P) w 0*w.innerTrace w.supportRadius:=by
 let e:=ReflectionCenter.axis (⟨0,hu.isAdmissible.N_pos⟩:Fin P.N)
 have he:‖e‖=1:=ReflectionCenter.axis_norm _
 have hR:=w.supportRadius_pos hu.isAdmissible hu.isSolution hp
 have hj:=(w.jump_law_of_groundState hu hp).2.1
 have hjp:=Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p
 have h0:(0:Sp P.N)∈closedUnitBall P.N:=by simp [closedUnitBall]
 have he':e∈closedUnitBall P.N:=by simp [closedUnitBall,he]
 obtain ⟨hfloor,hc⟩:=innerProfile_floor_and_equation w hu hp h0
 have hb:=(innerProfile_floor_and_equation w hu hp he').2
 rw[innerProfile_eq_one_on_sphere w hu hp he,mul_one] at hb
 rw[smul_zero] at hc
 have hv:=ground_potential_strictAntiOn_general hu w he (show (0:E)≤0 from le_rfl)
  hR.le hR
 dsimp only at hv
 rw[zero_smul,←hc,←hb] at hv
 have hscale:jumpValue P.p P.q≤jumpValue P.p P.q*innerProfile (params:=P) w 0:=by
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hfloor hjp.le
 rw[hj,mul_comm]
 apply (Endpoint.boundary_strictMonoOn_jump_branch hp hu.isAdmissible.q_gt_p).lt_iff_lt
  (Set.mem_Ici.mpr (le_refl (jumpValue P.p P.q))) (Set.mem_Ici.mpr hscale) |>.mp
 exact hv
lemma value_gap {P:Pr} {u:Pf P.N} (hu:IsGroundState P u)
  (hp:2<P.p) (w:WeakRadialWitness u) {l:E} (hl:0<l)
  {Q:Pf P.N} (hQ:∀ᵐ x ∂vol P.N,Q x=|dilate l u x|^P.p):
  ∀ᵐ x ∂vol P.N,Q x=0∨(jumpValue P.p P.q)^P.p≤Q x:=by
 have hc:=ground_canonical_p_gt_two w hu hp
 have hcanon:=(Measure.quasiMeasurePreserving_smul (volume:Measure (Sp P.N))
  (inv_ne_zero hl.ne')).ae hc.1
 have hj:=Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p
 filter_upwards [hQ,hcanon] with x hx hy
 let y:=l⁻¹ • x
 change u y=jumpGroundRepresentative (params:=P) w y at hy
 change Q x=|u y|^P.p at hx
 by_cases hin:‖y‖<w.supportRadius
 · right
   have hmin:=hc.2.2.1 y hin
   rw[hx,hy,abs_of_nonneg (hj.le.trans hmin)]
   exact rpLe hj.le hmin hu.isAdmissible.p_pos.le
 · left
   have hout:y ∉ mB 0 w.supportRadius:=by simpa using hin
   rw[hx,hy,jumpGroundRepresentative,iN hout,abs_zero,
    zr hu.isAdmissible.p_pos.ne']
lemma jc {P:Pr} {Q:Pf P.N} (hQ:Den P Q)
  {T:E} (hT:0<T) (hpeak:T<Q 0)
  (hgap:∀ᵐ x ∂vol P.N,Q x=0∨T≤Q x):
  ∃ t∈Ioo (0:E) 1,pr (us Q) t=T ∧
   ∀ s∈Ioo (0:E) t,us Q s=T/t:=by
 let t:=hsM Q T
 have hmono:=HL.JP.zg hQ.dom.2.1 hQ.cont
 have hTmem:T∈Icc 0 (Q 0):=⟨hT.le,hpeak.le⟩
 have ht0:0< t:=by
  have hh:=hmono (show (0:E)∈Icc 0 (Q 0) from ⟨le_rfl,hQ.nn 0⟩) hTmem hT
  rwa [heightMass_zero hQ.dom] at hh
 have ht1: t<1:=by
  have hh:=hmono hTmem (show Q 0∈Icc 0 (Q 0) from ⟨hQ.nn 0,le_rfl⟩) hpeak
  rwa [heightMass_at_upper_bound hQ.dom (eF hQ.top)] at hh
 have he:hF1 Q t=T:=HL.JP.htMass hQ.dom hQ.cont hTmem
 have hpr:pr (us Q) t=T:=
  (HG.zM hQ ⟨ht0.le,ht1.le⟩).trans he
 let c:=((vol P.N).real {x | 0<Q x})⁻¹
 have hf (s:E) (hs: s∈Ioo (0:E) t):us Q s=c:=by
  have hs': s∈Ioo (0:E) 1:=⟨hs.1,hs.2.trans ht1⟩
  have hy:=(HL.JP.htOpen hQ.dom hQ.cont (hQ.nn 0) hQ.top hs').1
  have hx:=HL.JP.zl hQ.dom hQ.cont (hQ.nn 0) hQ.top
   ⟨hs.1.le,hs'.2.le⟩ ⟨ht0.le,ht1.le⟩ hs.2
  rw[he] at hx
  have hsets:{x | hF1 Q s<Q x}=ᵐ[vol P.N] {x | 0<Q x}:=by
   filter_upwards [hgap] with x hgapx
   constructor
   · exact hy.trans
   · intro hz
     rcases hgapx with hz0 | hgood
     · exact (hz.ne' hz0).elim
     · exact hx.trans_le hgood
  unfold us
  rw[iY hs']
  unfold hsL c
  simp only [measureReal_def,measure_congr hsets]
 have hprod: t*c=T:=by
  calc
   t*c=∫ _ in Ioo (0:E) t,c:=by
    rw[setIntegral_const,vrI ht0.le,sub_zero,smul_eq_mul]
   _=pr (us Q) t:=
    intEq measurableSet_Ioo (fun a ha=>(hf a ha).symm)
   _=T:=hpr
 refine ⟨t,⟨ht0,ht1⟩,hpr,fun s hs=>(hf s hs).trans ?_⟩
 exact (eq_div_iff ht0.ne').mpr ((mul_comm c t).trans hprod)
lemma jd {P:Pr} {u:Pf P.N} (hu:IsGroundState P u)
  (hp:2<P.p) (w:WeakRadialWitness u):
  ∃ l:E,0<l∧∃ k:E→E,Slope k ∧
   (∀ᵐ x ∂vol P.N,lc P.N k x=|dilate l u x|^P.p) ∧
   (∀ s∈Ioo (0:E) 1,pr k s≤
    (innerProfile (params:=P) w 0*w.innerTrace w.supportRadius)^P.p) ∧
   ∃ t∈Ioo (0:E) 1,pr k t=(jumpValue P.p P.q)^P.p ∧
    ∀ s∈Ioo (0:E) t,k s=(jumpValue P.p P.q)^P.p/t:=by
 obtain ⟨l,hl,Q,hQ,hσu,hmx,hpeak⟩:=HG.zS hu hp w
 obtain ⟨hk,he⟩:=HL.layer_rep hu.isAdmissible.1 hQ
 have hj:=Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p
 refine ⟨l,hl,us Q,hk,he.trans hσu,
  fun s hs=>(hmx s hs).trans_eq hpeak,jc hQ (rP hj _) ?_
  (value_gap hu hp w hl hσu)⟩
 rw[hpeak]
 exact Real.rpow_lt_rpow hj.le (jumpLt hu hp w) hu.isAdmissible.p_pos
end HW
end
end
section
noncomputable section
namespace HW
open TfcTf000 TfcTf000.P2Mass MeasureTheory Set Filter
open scoped ENNReal
lemma lift_any {P:Pr} (hP:P.IsAdmissible) (hp:2<P.p)
  {k:E→E} (hk:Measurable k) (hi:IOm k (Ioo (0:E) 1))
  {L:E} (hL:0<L) (hlower:∀ s∈Ioo (0:E) 1,L≤k s):∃ w:Pf P.N,
   AdmissibleFunction P w∧NonzeroAE w ∧
    (∀ᵐ x ∂vol P.N,lc P.N k x=|w x|^P.p):=by
 classical
 let _:IsFiniteMeasureOnCompacts (vol P.N):=by unfold vol; infer_instance
 let Q:=lc P.N k
 let H:=∫ s in Ioo (0:E) 1,k s
 let w:Pf P.N:=fun x=>Q x^P.p⁻¹
 let B:=mB (0:Sp P.N) (br P.N L)
 have hpp:0<P.p:=by linarith
 have hb:=layerCurve_bounds_and_support (N:=P.N) hk hi hL hlower
 have dom:=layerCurve_densityDomain (params:=P) hP.1 hk hi hL hlower
 have hw_nn (x:Sp P.N):0≤w x:=rN (hb x).1 _
 have hw_meas:AEStronglyMeasurable w (vol P.N):=
  (dom.2.1.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable
 have hw_mem (p:ℝ≥0∞):MemLp w p (vol P.N):=by
  have hc:=memLp_indicator_const (μ:=vol P.N) p (s:=B)
   measurableSet_ball.nullMeasurableSet (H^P.p⁻¹) (Or.inr measure_ball_lt_top.ne)
  apply hc.mono' hw_meas
  apply eF
  intro x
  change ‖w x‖≤B.indicator (fun _=>H^P.p⁻¹) x
  rw[nA,abs_of_nonneg (hw_nn x)]
  by_cases hx:x∈B
  · rw [iY hx]
    exact rpLe (hb x).1 (hb x).2.1 (inv_nonneg.mpr hpp.le)
  · rw [iN hx]
    change (lc P.N k x)^P.p⁻¹≤0
    rw[(hb x).2.2 hx,zr (inv_ne_zero hpp.ne')]
 have hpow (x:Sp P.N):Q x=|w x|^P.p:=by
  rw[abs_of_nonneg (hw_nn x)]
  change Q x=(Q x^P.p⁻¹)^P.p
  rw[←rpMul (hb x).1,inv_mul_cancel₀ hpp.ne',Real.rpow_one]
 refine ⟨w,⟨hw_mem _,hw_mem _⟩,?_,eF hpow⟩
 intro he
 have hz0:∀ᵐ x ∂vol P.N,Q x=0:=by
  filter_upwards [he] with x hx
  change w x=0 at hx
  rw[hpow,hx,abs_zero,zr hpp.ne']
 have hz:=integral_eq_zero_of_ae hz0
 have hsM:(∫ x,Q x ∂vol P.N)=1:=dom.2.2.1
 linarith
lemma jf (N:ℕ) {k:E→E} (hk:Measurable k)
  (hi:IOm k (Ioo (0:E) 1)) {L:E} (hL:0<L)
  (hl:∀ s∈Ioo (0:E) 1,L≤k s) {m:E} (hm:0< m):
  Ib (fun x=>lc N k x^m) (vol N):=by
 let:SFinite (vol N):=by unfold vol; infer_instance
 let:IsFiniteMeasureOnCompacts (vol N):=by unfold vol; infer_instance
 let S:=mB (0:Sp N) (br N L)
 let H:=∫ s in Ioo (0:E) 1,k s
 have hc:Ib (S.indicator (fun _=>H^m)) (vol N):=
  (intC measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
 have hs:Ib (lc N k) (vol N):=
  (ballLayer_integrable_prod (N:=N) hk hi hL hl).integral_prod_right
 apply hc.mono' ((hs.aemeasurable.pow_const m).aestronglyMeasurable)
 apply eF
 intro x
 have hx:=layerCurve_bounds_and_support (N:=N) hk hi hL hl x
 rw[nA,abs_of_nonneg (rN hx.1 m)]
 by_cases hS:x∈S
 · rw [iY hS]
   exact rpLe hx.1 hx.2.1 hm.le
 · rw [iN hS,hx.2.2 hS,zr hm.ne']
lemma denCost {P:Pr} (hP:P.IsAdmissible) (hp:2<P.p)
  {k:E→E} (hk:Measurable k) (hi:IOm k (Ioo (0:E) 1)) {L:E}
  (hL:0<L) (hlo:∀ s∈Ioo (0:E) 1,L≤k s) {u:Pf P.N}
  (hρ:∀ᵐ x ∂vol P.N,lc P.N k x=|u x|^P.p):
  localEnergy P u=(∫ x,cost P.p P.q (lc P.N k x) ∂vol P.N) ∧
  interaction P u=dI P (lc P.N k):=by
 have hp':0<P.p:=by linarith
 obtain ⟨he,hD⟩:=HL.zL hp'.ne' hρ
 refine ⟨?_,hD⟩
 have hc {m:E} (hm:0< m):=jf P.N hk hi hL hlo hm
 rw[he]
 unfold cost
 rw[intAdd ((hc (div_pos two_pos hp')).div_const 2)
  ((hc (div_pos hP.q_pos hp')).div_const P.q),integral_div,integral_div]
end HW
end
end
section
noncomputable section
namespace HW
open MeasureTheory Set TfcTf000 TfcTf000.P2Mass
lemma jh {N:ℕ} {k:E→E}
  (hk:Measurable k) (hi:IOm k (Ioo (0:E) 1))
  (hpos:∀ a∈Ioo (0:E) 1,0<k a) (x:Sp N):
  IOm (fun a=>bl N k a x) (Ioo (0:E) 1):=by
 have hm:AEStronglyMeasurable (fun a=>bl N k a x)
   (volume.restrict (Ioo (0:E) 1)):=
  ((ballLayer_measurable hk).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
 apply hi.mono' hm
 filter_upwards [self_mem_ae_restrict (μ:=(volume:Measure E)) measurableSet_Ioo] with a ha
 unfold bl
 split_ifs
 · rw [nA,abs_of_pos (hpos a ha)]
 · simpa only [norm_zero] using (hpos a ha).le
lemma split_row {N:ℕ} {k:E→E}
  (hk:Measurable k) (hi:IOm k (Ioo (0:E) 1))
  (hpos:∀ a∈Ioo (0:E) 1,0<k a) {s:E} (hs: s∈Ioo 0 1)
  (x:Sp N):
  lc N k x=(∫ a in Ioo (0:E) s,bl N k a x) +
   ∫ a in Ioo s 1,bl N k a x:=by
 have hrow:=jh hk hi hpos x
 have hint:=(intervalIntegrable_iff_integrableOn_Ioo_of_le
  (by norm_num:(0:E)≤1)).mpr hrow
 have hleft:=hint.mono_set (by
  rw[uIcc_of_le hs.1.le,uIcc_of_le (by norm_num:(0:E)≤1)]
  exact fun a ha=>⟨ha.1,ha.2.trans hs.2.le⟩)
 have hright:=hint.mono_set (by
  rw[uIcc_of_le hs.2.le,uIcc_of_le (by norm_num:(0:E)≤1)]
  exact fun a ha=>⟨hs.1.le.trans ha.1,ha.2⟩)
 have hsplit:=intervalIntegral.integral_add_adjacent_intervals hleft hright
 simpa only [irL hs.1.le,
  irL hs.2.le,
  irL (by norm_num:(0:E)≤1),
  integral_Ioc_eq_integral_Ioo,lc] using hsplit.symm
lemma tailEq {N:ℕ} {k:E→E}
  (hk:Measurable k) (hi:IOm k (Ioo (0:E) 1))
  (hpos:∀ a∈Ioo (0:E) 1,0<k a) (hm:MonotoneOn k (Ioo (0:E) 1))
  {s:E} (hs: s∈Ioo 0 1) (x:Sp N):
  lc N k x - min (lc N k x) (pr k s)=
   ∫ a in Ioo s 1,bl N k a x:=by
 rw[layerCurve_min_curvePrimitive hk hi hpos hm hs x]
 linarith only [split_row hk hi hpos hs x]
lemma jk {N:ℕ} {k j:E→E}
  (hk:Measurable k) (hj:Measurable j)
  (hi:IOm k (Ioo (0:E) 1)) (hji:IOm j (Ioo (0:E) 1))
  (hp:∀ a∈Ioo (0:E) 1,0<k a) (hjp:∀ a∈Ioo (0:E) 1,0<j a)
  (hm:MonotoneOn k (Ioo (0:E) 1)) (hjm:MonotoneOn j (Ioo (0:E) 1))
  {s T:E} (hs: s∈Ioo 0 1) (hks:pr k s=T) (hjs:pr j s=T)
  (he:EqOn k j (Ioo s 1)) (x:Sp N):
  lc N k x - min (lc N k x) T=lc N j x - min (lc N j x) T:=by
 calc
  _=∫ a in Ioo s 1,bl N k a x:=by rw [←hks,tailEq hk hi hp hm hs]
  _=∫ a in Ioo s 1,bl N j a x:=by
   apply intEq measurableSet_Ioo
   intro a ha
   simp only [bl,he ha]
  _=_:=by rw [←hjs,tailEq hj hji hjp hjm hs]
lemma jl {N:ℕ} {j:E→E} (hj:Measurable j)
  (hi:IOm j (Ioo (0:E) 1)) (hp:∀ a∈Ioo (0:E) 1,0<j a)
  (hm:MonotoneOn j (Ioo (0:E) 1)) {s T c:E} (hs: s∈Ioo (0:E) 1)
  (hjs:pr j s=T) (hconst:∀ a∈Ioo 0 s,j a=c) (x:Sp N):
  min (lc N j x) T=0∨min (lc N j x) T=T:=by
 rw[←hjs,layerCurve_min_curvePrimitive hj hi hp hm hs]
 by_cases hx:‖x‖<br N c
 · right
   apply intEq measurableSet_Ioo
   intro a ha
   simp [bl,hconst a ha,hx]
 · left
   apply setIntegral_eq_zero_of_forall_eq_zero
   intro a ha
   simp [bl,hconst a ha,hx]
open Filter
open scoped Topology
lemma jm {N:ℕ} (hN:1≤N) {k F d:E→E}
  (hk:HL.Slope k) (hF:∀ z,HasDerivAt F (d z) z)
  (hz0:F 0=0) (hd:∀ z,0<d z):
  Ib (fun x=>F (lc N k x)) (vol N) ∧
   (∫ x,F (lc N k x) ∂vol N)=∫ s in Ioo (0:E) 1,d (pr k s):=by
 let:IsFiniteMeasureOnCompacts (vol N):=by unfold vol; infer_instance
 obtain ⟨L,hL,hl⟩:=hk.lower
 have hpos (s) (hs: s∈Ioo (0:E) 1):0<k s:=hL.trans_le (hl s hs)
 have hmono:=strictMono_of_hasDerivAt_pos hF hd
 have hcon:Continuous F:=continuous_iff_continuousAt.mpr fun z=>(hF z).continuousAt
 have hbase:=layerCurve_bounds_and_support (N:=N) hk.meas hk.int hL hl
 have hnn (x:Sp N):0≤F (lc N k x):=hz0 ▸ hmono.monotone (hbase x).1
 have hb (x:Sp N):F (lc N k x)≤F (pr k 1):=hmono.monotone (hbase x).2.1
 let S:=mB (0:Sp N) (br N L)
 have hiρ:Ib (lc N k) (vol N):=
  (layerCurve_densityDomain (params:=⟨N,1,2,4⟩) hN hk.meas hk.int hL hl).2.1
 have hint:Ib (fun x=>F (lc N k x)) (vol N):=by
  have hmajor:Ib (S.indicator (fun _=>F (pr k 1))) (vol N):=
   (intC measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  apply hmajor.mono' (hcon.comp_aestronglyMeasurable hiρ.aestronglyMeasurable)
  apply eF
  intro x
  rw[nA,abs_of_nonneg (hnn x)]
  by_cases hx:x∈S
  · simpa only [iY hx] using hb x
  · rw [iN hx,(hbase x).2.2 hx,hz0]
 refine ⟨hint,?_⟩
 have dH (s) (hs: s∈Ioo (0:E) 1):HasDerivAt (fun a=>F (pr k a))
   (d (pr k s)*k s) s:=
  (hF _).comp s (curvePrimitive_hasDerivAt hk.meas hk.int hs
   ((hk.cont s hs).continuousAt (Ioo_mem_nhds hs.1 hs.2)))
 have Hc:=hcon.comp_continuousOn (curvePrimitive_continuousOn hk.int)
 have change:=integral_Icc_deriv_smul_of_deriv_nonneg
  (g:=fun z:E=>(vol N).real {x | z<F (lc N k x)}) Hc dH
  (fun s hs=>mul_nonneg (hd _).le (hpos s hs).le) (by norm_num:(0:E)≤1)
 simp only [Function.comp_apply] at change
 rw[curvePrimitive_zero,hz0,integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioo] at change
 rw[bounded_strict_layercake hint (eF hnn) (eF hb),←change]
 apply intEq measurableSet_Ioo
 intro s hs
 have he:{x | F (pr k s)<F (lc N k x)}=
   {x | pr k s<lc N k x}:=by ext x; exact hmono.lt_iff_lt
 dsimp only
 rw[he,layerCurve_superlevel_volume hN hk.meas hk.int hpos hk.mono hs
  ((hk.cont s hs).continuousAt (Ioo_mem_nhds hs.1 hs.2)),smul_eq_mul,mul_assoc,
  mul_inv_cancel₀ (hpos s hs).ne',mul_one]
def jn (p q T z:E):=∫ a in (0:E)..z,pres p q T a
lemma jo (p q:E) {T:E} (hT:0<T):Continuous (pres p q T):=by
 have hc:Continuous (fun x:E=>max T x):=continuous_const.max continuous_id
 exact ((hc.rpow_const (fun x=>Or.inl (hT.trans_le (le_max_left T x)).ne')).add
  (hc.rpow_const (fun x=>Or.inl (hT.trans_le (le_max_left T x)).ne'))).div_const p
lemma jp (p q:E) {T:E} (hT:0<T) (z:E):
  HasDerivAt (jn p q T) (pres p q T z) z:=by
 have hc:=jo p q hT
 exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
  hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
lemma lowCost (p q:E) {T z:E} (hz:0≤z) (hzt:z≤T):
  jn p q T z=pres p q T T*z:=by
 change (∫ a in (0:E)..z,pres p q T a)=_
 calc
  _=∫ _ in (0:E)..z,pres p q T T:=by
   apply intervalIntegral.integral_congr_Ioo_of_le hz
   intro a ha
   simp [pres,max_eq_left (ha.2.le.trans hzt)]
  _=_:=by simp [mul_comm]
lemma jr {p q T z:E} (hp:2< p) (hpq: p<q) (hT:0<T)
  (hTz:T≤z) (jump:cost p q T=T*pres p q T T):
  jn p q T z=cost p q z:=by
 have p0:0< p:=by linarith
 have q0:0<q:=p0.trans hpq
 have hc:=jo p q hT
 have dcost (a) (ha:T≤a):HasDerivAt (cost p q) (pres p q T a) a:=by
  have hap:=hT.trans_le ha
  convert ((drC (p:=2/p) (Or.inl hap.ne')).div_const 2).add
   ((drC (p:=q/p) (Or.inl hap.ne')).div_const q) using 1
  · rfl
  unfold pres
  rw[max_eq_right ha]
  field_simp
 have hi:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hTz
  (by intro a ha; exact (dcost a ha.1).continuousAt.continuousWithinAt)
  (fun a ha=>dcost a ha.1.le) (hc.intervalIntegrable T z)
 have hadj:=intervalIntegral.integral_add_adjacent_intervals (μ:=(volume:Measure E)) (hc.intervalIntegrable 0 T)
  (hc.intervalIntegrable T z)
 calc
  jn p q T z=jn p q T T+(∫ a in T..z,pres p q T a):=hadj.symm
  _=cost p q z:=by rw [lowCost _ _ hT.le le_rfl,hi]; linarith only [jump]
lemma presPos {p q T:E} (hp:0< p) (hT:0<T) (x:E):
  0< pres p q T x:=by
 have hm:0< max T x:=hT.trans_le (le_max_left _ _)
 exact div_pos (add_pos (rP hm _) (rP hm _)) hp
lemma cut_scalar {p q T r y:E} (hp:2< p) (hpq: p<q) (hT:0<T)
  (jump:cost p q T=T*pres p q T T) (hr:0≤r)
  (he:r-min r T=y-min y T) (hc:min y T=0∨min y T=T):
  cost p q y=jn p q T r+pres p q T T*(y-r):=by
 have pp:0< p:=by linarith
 have qq:0<q:=pp.trans hpq
 have hz:cost p q 0=0:=by
  simp [cost,zr (div_pos (by norm_num:(0:E)<2) pp).ne',
   zr (div_pos qq pp).ne']
 rcases lt_or_ge T r with h|h
 · have yy:T≤y:=by
    by_contra! hy
    rw[min_eq_right h.le,min_eq_left hy.le] at he
    linarith
   rw[min_eq_right h.le,min_eq_right yy] at he
   have ry:y=r:=by linarith
   rw[ry,sub_self,mul_zero,add_zero,jr hp hpq hT h.le jump]
 · have yy:y≤T:=by
    by_contra! hy
    rw[min_eq_left h,min_eq_right hy.le] at he
    linarith
   rw[min_eq_left yy] at hc
   rw[lowCost _ _ hr h]
   rcases hc with hY|hY
   · rw [hY,hz]; ring
   · rw [hY,jump]; ring
lemma cutCost {p q T:E} {N:ℕ} (hN:1≤N) {k j:E→E}
  (hk:HL.Slope k) (hj:Measurable j) (hji:IOm j (Ioo (0:E) 1))
  {L:E} (hL:0<L) (hjl:∀ a∈Ioo (0:E) 1,L≤j a)
  (hp:2< p) (hpq: p<q) (hT:0<T) (jump:cost p q T=T*pres p q T T)
  (he:∀ x,let r:=lc N k x; let y:=lc N j x;
   r-min r T=y-min y T∧(min y T=0∨min y T=T)):
  (∫ x,cost p q (lc N j x) ∂vol N)=∫ s in Ioo (0:E) 1,
   pres p q T (pr k s):=by
 obtain ⟨L0,hL0,hkl⟩:=hk.lower
 let r:=lc N k
 let y:=lc N j
 let F:=jn p q T
 have pp:0< p:=by linarith
 have hf0:F 0=0:=by simp [F,jn]
 have hd:=jp p q hT
 have hpositive:=presPos (q:=q) pp hT
 have htransform:=jm hN hk hd hf0 hpositive
 have hn (x):=(layerCurve_bounds_and_support (N:=N) hk.meas hk.int hL0 hkl x).1
 have hur:Do (⟨N,1,2,4⟩:Pr) r:=layerCurve_densityDomain hN hk.meas hk.int hL0 hkl
 have huy:Do (⟨N,1,2,4⟩:Pr) y:=layerCurve_densityDomain hN hj hji hL hjl
 have hpoint (x):cost p q (y x)=F (r x)+pres p q T T*(y x-r x):=
  cut_scalar hp hpq hT jump (hn x) (he x).1 (he x).2
 have hdif:Ib (fun x=>y x-r x) (vol N):=huy.2.1.sub hur.2.1
 have hint:Ib (fun x=>F (r x)) (vol N):=htransform.1
 calc
  _=∫ x,F (r x)+pres p q T T*(y x-r x) ∂vol N:=intAe (eF hpoint)
  _=∫ x,F (r x) ∂vol N:=by
   rw[intAdd hint (hdif.const_mul (pres p q T T)),intCM,
    intSub huy.2.1 hur.2.1,hur.2.2.1,huy.2.2.1,sub_self,mul_zero,add_zero]
  _=_:=htransform.2
lemma flat_cost {p q T t:E} {N:ℕ} (hN:1≤N) {k:E→E} (hk:HL.Slope k)
  (ht: t∈Ioo 0 1) (hT:pr k t=T) (hp:2< p) (hpq: p<q)
  (jump:cost p q T=T*pres p q T T):
  (∫ x,cost p q (lc N (cut t (T/t) k) x) ∂vol N)=
   ∫ s in Ioo (0:E) 1,pres p q T (pr k s):=by
 classical
 let j:=cut t (T/t) k
 obtain ⟨L,hL,hkl⟩:=hk.lower
 have hsub:Ioo (0:E) t ⊆ Ioo 0 1:=fun _ ha=>⟨ha.1,ha.2.trans ht.2⟩
 have intconst (b:E):(∫ _ in Ioo (0:E) t,b)=b*t:=by
  rw[setIntegral_const,vrI ht.1.le,sub_zero,smul_eq_mul,mul_comm]
 have hcl:L≤T/t:=by
  apply (le_div_iff₀ ht.1).mpr
  rw[←hT,←intconst L]
  exact setIntegral_mono_on (intC (by simp [rvI]))
   (hk.int.mono_set hsub) measurableSet_Ioo (fun a ha=>hkl a (hsub ha))
 have hcu:T/t≤k t:=by
  apply (div_le_iff₀ ht.1).mpr
  rw[←hT,←intconst (k t)]
  exact setIntegral_mono_on (hk.int.mono_set hsub) (intC (by simp [rvI]))
   measurableSet_Ioo (fun a ha=>hk.mono (hsub ha) ht ha.2.le)
 have hjm:Measurable j:=measurable_const.piecewise measurableSet_Iio hk.meas
 have hjc:IOm (fun _:E=>T/t) (Ioo (0:E) 1):=
  intC (by simp [rvI])
 have hji:IOm j (Ioo (0:E) 1):=
  Ib.piecewise measurableSet_Iio.nullMeasurableSet hjc.integrableOn hk.int.integrableOn
 have hjl (s) (hs: s∈Ioo (0:E) 1):L≤j s:=by
  by_cases hst: s< t
  · simpa [j,cut,hst] using hcl
  · simpa [j,cut,hst] using hkl s hs
 have hjMono:MonotoneOn j (Ioo (0:E) 1):=by
  intro a ha b hb hab
  by_cases hbt:b< t
  · simp [j,cut,hbt,hab.trans_lt hbt]
  · by_cases hat:a< t
    · simpa [j,cut,hat,hbt] using hcu.trans (hk.mono ht hb (le_of_not_gt hbt))
    · simpa [j,cut,hat,hbt] using hk.mono ha hb hab
 have hconst (a) (ha:a∈Ioo (0:E) t):j a=T/t:=by simp [j,cut,ha.2]
 have hjs:pr j t=T:=by
  calc
   _=∫ _ in Ioo (0:E) t,T/t:=intEq measurableSet_Ioo hconst
   _=_:=by rw [intconst,div_mul_cancel₀ _ ht.1.ne']
 have hTpos:0<T:=by simpa only [zero_mul] using (lt_div_iff₀ ht.1).mp (hL.trans_le hcl)
 have hpj (s) (hs: s∈Ioo (0:E) 1):0<j s:=hL.trans_le (hjl s hs)
 apply cutCost hN hk hjm hji hL hjl hp hpq hTpos jump
 intro x
 refine ⟨jk hk.meas hjm hk.int hji (fun a ha=>hL.trans_le (hkl a ha)) hpj hk.mono
   hjMono ht hT hjs ?_ x,jl hjm hji hpj hjMono ht hjs hconst x⟩
 intro a ha
 simp [j,cut,not_lt_of_gt ha.1]
lemma jw {p q T t:E} {N:ℕ} (hN:1≤N) {k:E→E} (hk:HL.Slope k)
  (ht: t∈Ioo 0 1) (hT:pr k t=T) (hp:2< p) (hpq: p<q)
  (jump:cost p q T=T*pres p q T T) (hflat:∀ a∈Ioo 0 t,k a=T/t):
  (∫ x,cost p q (lc N k x) ∂vol N)=
   ∫ s in Ioo (0:E) 1,pres p q T (pr k s):=by
 have he (x:Sp N):lc N k x=lc N (cut t (T/t) k) x:=by
  apply intEq measurableSet_Ioo
  intro a ha
  have same:k a=cut t (T/t) k a:=by
   by_cases ht':a< t
   · simpa [cut,ht'] using hflat a ⟨ha.1,ht'⟩
   · simp [cut,ht']
  simp only [bl,←same]
 calc
  _=∫ x,cost p q (lc N (cut t (T/t) k) x) ∂vol N:=
   intAe (eF fun x=>congrArg (cost p q) (he x))
  _=_:=flat_cost hN hk ht hT hp hpq jump
end HW
end
end
section
namespace HW.MS
def distSq (r c:E):E:=1+r^2-2*r*c
lemma dist_pos {r c:E} (hr:0≤r) (hr1:r<1) (hc:c≤1):
  0<distSq r c:=by
 unfold distSq
 nlinarith [mul_le_mul_of_nonneg_left hc hr,sq_pos_of_pos (sub_pos.mpr hr1)]
noncomputable def coeff (ν r d:E):E:=
 (1+ν)*d^(-ν)+ν*(1-r^2)*d^(-ν-1)
lemma coeff_id {ν r c:E} (hd:0<distSq r c):
  (1+2*ν)*(distSq r c)^(-ν)
   +r*((-ν)*(distSq r c)^(-ν-1)*(2*r-2*c))=coeff ν r (distSq r c):=by
 have h:(distSq r c)^(-ν)=(distSq r c)^(-ν-1)*distSq r c:=by
  simpa only [sub_add_cancel] using Real.rpow_add_one hd.ne' (-ν-1)
 unfold coeff
 rw[h]
 unfold distSq
 ring
lemma jB {ν r c:E} (hν:0<ν) (hr:0≤r) (hr1:r<1)
  (hc:0≤c) (hc1:c≤1):
  (1+2*ν)*((distSq r (-c))^(-ν)-(distSq r c)^(-ν)) +
   r*((-ν)*(distSq r (-c))^(-ν-1)*(2*r+2*c) -
     (-ν)*(distSq r c)^(-ν-1)*(2*r-2*c))≤0:=by
 have h₁:=dist_pos hr hr1 hc1
 have h₂:=dist_pos (c:=-c) hr hr1 (by linarith)
 have ord:distSq r c≤distSq r (-c):=by
  unfold distSq
  nlinarith only [mul_nonneg hr hc]
 have mono:coeff ν r (distSq r (-c))≤coeff ν r (distSq r c):=by
  unfold coeff
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos h₁ ord (by linarith)
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg hν.le (by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr1.le)]))
    exact Real.rpow_le_rpow_of_nonpos h₁ ord (by linarith)
 linarith only [mono,coeff_id (ν:=ν) h₁,coeff_id (ν:=ν) h₂]
end HW.MS
namespace HW.MS
open Set MeasureTheory
noncomputable def jC (L u x:E):E:=(x^2+u^2)^(-L/2)
noncomputable def jD (L c u r:E):E:=
 ∫ s in (-c-r)..(c-r),jC L u s
noncomputable def slope (L c r:E):E:=
 (distSq r (-c))^(-(L/2)) - (distSq r c)^(-(L/2))
noncomputable def jF (L c r:E):E:=
 (-(L/2))*(distSq r (-c))^(-(L/2)-1)*(2*r+2*c) -
 (-(L/2))*(distSq r c)^(-(L/2)-1)*(2*r-2*c)
lemma jG {L c u:E} (hc:0≤c) (hcu:c^2+u^2=1)
  (hint:IntervalIntegrable (jC L u) volume (-2) 2)
  {r:E} (hr:0≤r) (hr1:r<1):
  HasDerivAt (jD L c u) (slope L c r) r:=by
 have hc1:c≤1:=by nlinarith [sq_nonneg u]
 have d₁:0<distSq r c:=dist_pos hr hr1 hc1
 have d₂:0<distSq r (-c):=dist_pos hr hr1 (by linarith)
 have e₁:(c-r)^2+u^2=distSq r c:=by unfold distSq; nlinarith only [hcu]
 have e₂:(-c-r)^2+u^2=distSq r (-c):=by unfold distSq; nlinarith only [hcu]
 have bound:IntervalIntegrable (jC L u) volume (-c-r) (c-r):=by
  apply hint.mono_set
  rw[uIcc_of_le (show -c-r≤c-r by linarith),uIcc_of_le (by norm_num:(-2:E)≤2)]
  exact Icc_subset_Icc (by linarith) (by linarith)
 have meas:Measurable (jC L u):=by unfold jC; fun_prop
 have cont {x:E} (hx:0<x^2+u^2):ContinuousAt (jC L u) x:=
  ((continuousAt_id.pow 2).add continuousAt_const).rpow_const (Or.inl hx.ne')
 have H:=intervalIntegral.integral_hasFDerivAt bound
  meas.stronglyMeasurable.stronglyMeasurableAtFilter meas.stronglyMeasurable.stronglyMeasurableAtFilter
  (cont (e₂ ▸ d₂)) (cont (e₁ ▸ d₁))
 have ends:HasDerivAt (fun y:E=>(-c-y,c-y)) (-1,-1) r:=
  ((hasDerivAt_id r).const_sub (-c)).prodMk ((hasDerivAt_id r).const_sub c)
 have H':=H.comp_hasDerivAt r ends
 convert H' using 1
 · rfl
 · simp [slope,jC,e₁,e₂,neg_div]
   ring
lemma jH {L c:E} (hc:0≤c) (hc1:c≤1)
  {r:E} (hr:0≤r) (hr1:r<1):
  HasDerivAt (slope L c) (jF L c r) r:=by
 have D (c:E):HasDerivAt (fun r=>distSq r c) (2*r-2*c) r:=by
  convert (((hasDerivAt_pow 2 r).const_add 1).sub
   (((hasDerivAt_id r).const_mul 2).mul_const c)) using 1
  · rfl
  · simp
 have DS (c:E) (h:c≤1):=(D c).rpow_const (p:=-(L/2))
  (Or.inl (dist_pos hr hr1 h).ne')
 have H:=(DS (-c) (by linarith)).sub (DS c hc1)
 convert H using 1
 · rfl
 · unfold jF
   ring
end HW.MS
namespace HW.MS
open Set
lemma jI {L z:E} (hL:0<L) (hz:0≤z) (hz1:z<1) (W B G:E→E)
  (hW:∀ r,0≤r→ r<1→HasDerivAt W (B r) r)
  (hB:∀ r,0≤r→ r<1→HasDerivAt B (G r) r)
  (neg:∀ r,0≤r→ r<1→(1+L)*B r+r*G r≤0):
  ConcaveOn E (Ioc 0 1) (fun t:E=> t*W (z*t^(L⁻¹))):=by
 let R:=fun t:E=>z*t^(L⁻¹)
 let D:=fun t:E=>z*(L⁻¹*t^(L⁻¹-1))
 have dR {t:E} (ht:0< t):HasDerivAt R (D t) t:=
  (drC (Or.inl ht.ne')).const_mul z
 have hRD {t:E} (ht:0< t): t*D t=R t/L:=by
  have pow: t^(L⁻¹)=t^(L⁻¹-1)*t:=by
   simpa only [sub_add_cancel] using Real.rpow_add_one ht.ne' (L⁻¹-1)
  dsimp [R,D]
  rw[pow]
  ring
 have good {t:E} (ht: t∈Ioc (0:E) 1):0≤R t∧R t<1:=by
  have hpow:=rpLe ht.1.le ht.2 (inv_nonneg.mpr hL.le)
  rw[Real.one_rpow] at hpow
  exact ⟨mul_nonneg hz (rN ht.1.le _),
   lt_of_le_of_lt (show z*t^(L⁻¹)≤z by nlinarith only [mul_le_mul_of_nonneg_left hpow hz]) hz1⟩
 let F':=fun t=>W (R t)+(R t/L)*B (R t)
 let F'':=fun t=>(D t/L)*((1+L)*B (R t)+R t*G (R t))
 have deriv₁ {t:E} (ht: t∈Ioc (0:E) 1):
   HasDerivAt (fun s=> s*W (R s)) (F' t) t:=by
  have H:=(hasDerivAt_id t).mul ((hW _ (good ht).1 (good ht).2).comp t (dR ht.1))
  convert H using 1
  · rfl
  · unfold F'
    dsimp
    rw[←hRD ht.1]
    ring
 have deriv₂ {t:E} (ht: t∈Ioc (0:E) 1):HasDerivAt F' (F'' t) t:=by
  have H:=((hW _ (good ht).1 (good ht).2).comp t (dR ht.1)).add
   (((dR ht.1).div_const L).mul ((hB _ (good ht).1 (good ht).2).comp t (dR ht.1)))
  convert H using 1
  · rfl
  · unfold F''
    dsimp
    field_simp
    ring
 apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioc (0:E) 1)
  (fun t ht=>(deriv₁ ht).continuousAt.continuousWithinAt)
  (fun t ht=>(deriv₁ (interior_subset ht)).hasDerivWithinAt)
  (fun t ht=>(deriv₂ (interior_subset ht)).hasDerivWithinAt)
 intro t ht
 have hm:=good (interior_subset ht)
 have pos:0≤D t:=mul_nonneg hz (mul_nonneg (inv_nonneg.mpr hL.le)
  (rN (interior_subset ht).1.le _))
 exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg pos hL.le) (neg _ hm.1 hm.2)
end HW.MS
namespace HW
open Set MeasureTheory MS
lemma jJ {L c u:E} (hl:0<L) (hc:0≤c) (hcu:c^2+u^2=1) (hu:0≤u)
  (hint:IntervalIntegrable (fun s:E=>(s^2+u^2)^(-L/2)) volume (-2) 2)
  (z:E) (hz:0≤z) (hz':z<1):ConcaveOn E (Ioc 0 1)
   (fun t:E=> t*∫ s in (-c-z*t^(L⁻¹))..(c-z*t^(L⁻¹)),(s^2+u^2)^(-L/2)):=by
 have hsquare:0≤u^2:=by simpa only [pow_two] using mul_nonneg hu hu
 have hc1:c≤1:=by
  by_contra! bad
  linarith only [one_lt_pow₀ bad (by decide:(2:ℕ)≠0),hsquare,hcu]
 apply jI hl hz hz' (jD L c u) (slope L c) (jF L c)
  (fun _ hr hlt=>jG hc hcu hint hr hlt)
  (fun _ hr hlt=>jH hc hc1 hr hlt)
 intro r hr hlt
 have H:=jB (show 0<L/2 by positivity) hr hlt hc hc1
 simpa only [MS.slope,MS.jF,
  show (2:E)*(L/2)=L by ring] using H
end HW
end
section
noncomputable section
open MeasureTheory Set Filter TfcTf000 TfcTf000.P2Mass TfcTf000.HalfspacePolarization
open scoped InnerProductSpace
namespace HW
local instance (N:ℕ):SFinite (vol N):=by unfold vol; infer_instance
local instance (N:ℕ):(vol N).IsNegInvariant:=by unfold vol; infer_instance
local instance (N:ℕ):(vol N).IsAddLeftInvariant:=by unfold vol; infer_instance
def cutRow {N:ℕ} (K R:E) (x:Sp N):Pf N:=
 (mB (0:Sp N) R).indicator (fun y=>rieszKernel N K (x-y))
lemma cutRow_int {N:ℕ} (hN:1≤N) {K:E} (ha:0<K) (hα:K<N)
  (R:E) (x:Sp N):Ib (cutRow K R x) (vol N):=by
 let S:=mB (0:Sp N) (‖x‖+R)
 have hS:=((rieszKernel_integrableOn_ball hN ha hα (‖x‖+R)).integrable_indicator
  measurableSet_ball).comp_sub_left x
 apply (hS.indicator (s:=mB 0 R) measurableSet_ball).congr
 filter_upwards with y
 by_cases hy:y∈mB (0:Sp N) R
 · have hn:‖y‖<R:=by simpa using hy
   have hs:x-y∈mB (0:Sp N) (‖x‖+R):=by
    simpa using (norm_sub_le x y).trans_lt (add_lt_add_right hn ‖x‖)
   simp [cutRow,hy,hs]
 · simp [cutRow,hy]
lemma V_rad {N:ℕ} (K:E) {x y:Sp N} (hn:‖x‖=‖y‖):
  V N K x=V N K y:=by
 classical
 by_cases h:x=y
 · rw [h]
 obtain ⟨n,hn',hs⟩:=BallRadial.exists_reflection_of_same_center_norm (a:=(0:Sp N)) h
  (by simpa using hn)
 simp only [inner_zero_right] at hs
 have hz0:reflection n 0 (0:Sp N)=0:=by simp [reflection_apply hn']
 have hnorm (z:Sp N):‖reflection n 0 z‖=‖z‖:=by
  simpa [hz0] using reflection_sub_norm n 0 z (0:Sp N)
 unfold V
 rw[←integral_indicator measurableSet_ball,←integral_indicator measurableSet_ball]
 change (∫ z,cutRow K 1 x z ∂_)=∫ z,cutRow K 1 y z ∂_
 rw[←(reflection_measurePreserving n 0).integral_comp (reflection_measurableEmbedding n 0)
  (cutRow K 1 x)]
 apply intAe
 filter_upwards with z
 have he:reflection n 0 z∈mB (0:Sp N) 1 ↔ z∈mB 0 1:=by
  simp [hnorm]
 by_cases hz:z∈mB (0:Sp N) 1
 · simp only [cutRow,iY hz,iY (he.mpr hz)]
   rw[←PolarizationOrbit.kernel_reflection_left,hs]
 · simp only [cutRow,iN hz,iN (mt he.mp hz)]
def flat {N:ℕ} (K d R:E) (w:E × Sp N):=
 cutRow K R (coordinateInsert N d 0) ((coordinateSplit N).symm w)
lemma flat_int {N:ℕ} {K:E} (ha:0<K) (hα:K<N+1)
  (d R:E):Ib (flat (N:=N) K d R) (volume.prod (vol N)):=by
 apply ((coordinateSplit_measurePreserving N).symm.integrable_comp_emb
  (coordinateSplit N).symm.measurableEmbedding).mpr
 exact cutRow_int (by omega) ha (by simpa using hα) R _
def lineRow {N:ℕ} (K d:E) (y:Sp N):=
 ∫ s:E,flat K d 1 (s,y)
lemma lineInt {N:ℕ} {K:E} (ha:0<K) (hα:K<N+1) (d:E):
  Ib (lineRow (N:=N) K d) (vol N):=
 (flat_int ha hα d 1).integral_prod_right
lemma lineEq {N:ℕ} {K:E} (ha:0<K) (hα:K<N+1) (d:E):
  V (N+1) K (coordinateInsert N d 0)=∫ y,lineRow K d y ∂vol N:=by
 unfold V
 rw[←integral_indicator measurableSet_ball]
 calc
  _=∫ w:E × Sp N,flat K d 1 w ∂volume.prod (vol N):=
   ((coordinateSplit_measurePreserving N).symm.integral_comp' _).symm
  _=_:=integral_prod_symm _ (flat_int ha hα _ _)
def shape {N:ℕ} (K:E) (u s:E):=
 (s^2+u^2)^(-(((N:E)+1)-K)/2)
lemma jT {N:ℕ} {K:E} (hα:K<N+1) (d s:E) (y:Sp N):
  rieszKernel (N+1) K (coordinateInsert N d 0 - coordinateInsert N s y)=
   rieszConstant (N+1) K*shape (N:=N) K ‖y‖ (s-d):=by
 rw[rieszKernel_eq_norm_rpow (by exact_mod_cast hα:K<((N+1:ℕ):E))]
 dsimp only
 rw[norm_sub_rev,coordinateInsert_sub_axis]
 congr 1
 unfold shape
 rw[←coordinateInsert_norm_sq,←Real.rpow_natCast_mul (norm_nonneg _) 2]
 push_cast
 ring_nf
def width {N:ℕ} (y:Sp N):=Real.sqrt (1-‖y‖^2)
lemma axis_ball {N:ℕ} (s:E) (y:Sp N):
  coordinateInsert N s y∈mB 0 1 ↔ s∈Ioo (-width y) (width y):=by
 have h:‖coordinateInsert N s y‖<1 ↔ s^2<1-‖y‖^2:=by
  rw[←sq_lt_sq₀ (norm_nonneg _) (zero_le_one),coordinateInsert_norm_sq]
  constructor<;>intro h<;>linarith
 simp only [mM,dist_zero_right,h,mem_Ioo,width,←abs_lt]
 rw[Real.lt_sqrt (abs_nonneg _),sq_abs]
lemma jW {N:ℕ} {K:E} (hα:K<N+1) (d:E) (y:Sp N):
  lineRow K d y=rieszConstant (N+1) K *
   ∫ s in (-width y-d)..(width y-d),shape (N:=N) K ‖y‖ s:=by
 classical
 have hfun:(fun s:E=>flat K d 1 (s,y))=
   (Ioo (-width y) (width y)).indicator
    (fun s=>rieszConstant (N+1) K*shape (N:=N) K ‖y‖ (s-d)):=by
  funext s
  simp only [flat,cutRow,coordinateSplit_symm_apply]
  by_cases hs: s∈Ioo (-width y) (width y)
  · simp only [iY hs,iY ((axis_ball s y).mpr hs),jT hα]
  · simp only [iN hs,iN (mt (axis_ball s y).mp hs)]
 unfold lineRow
 rw[hfun,integral_indicator measurableSet_Ioo,intCM,←integral_Ioc_eq_integral_Ioo,
  ←irL (neg_le_self (show 0≤width y from Real.sqrt_nonneg _)),
  intervalIntegral.integral_comp_sub_right]
lemma sliceAE {N:ℕ} {K:E} (ha:0<K) (hα:K<N+1):
  ∀ᵐ y ∂vol N,‖y‖<1→
   IntervalIntegrable (shape (N:=N) K ‖y‖) volume (-2) 2:=by
 have hC:=rieszConstant_pos ha (by exact_mod_cast hα:K<((N+1:ℕ):E))
 filter_upwards [(flat_int ha hα 0 4).prod_left_ae] with y hy hy1
 apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num:(-2:E)≤2)).mpr
 apply (hy.integrableOn.const_mul (rieszConstant (N+1) K)⁻¹).congr
 apply ae_restrict_of_forall_mem measurableSet_Ioc
 intro s hs
 have hmem:coordinateInsert N s y∈mB 0 4:=by
  rw[mM,dist_zero_right,←sq_lt_sq₀ (norm_nonneg _) (by norm_num:0≤(4:E)),
   coordinateInsert_norm_sq]
  nlinarith [hs.1,hs.2,mul_nonneg (by linarith [hs.1]:0≤ s+2)
   (by linarith [hs.2]:0≤2-s),norm_nonneg y,sq_nonneg (1-‖y‖),
   mul_nonneg (norm_nonneg y) (sub_nonneg.mpr hy1.le)]
 simp only [flat,coordinateSplit_symm_apply,cutRow,iY hmem,
  jT hα,sub_zero]
 field_simp [hC.ne']
lemma jY {N:ℕ} {K z:E} (ha:0<K) (hα:K<N+1)
  (hz:0≤z) (hz':z<1):∀ᵐ y ∂vol N,ConcaveOn E (Ioc 0 1)
   (fun t:E=> t*lineRow K (z*t^(((N:E)+1-K)⁻¹)) y):=by
 filter_upwards [sliceAE ha hα] with y hy
 by_cases hu:‖y‖<1
 · have hc:0≤width y:=Real.sqrt_nonneg _
   have hw:width y^2+‖y‖^2=1:=by
    rw[width,Real.sq_sqrt (by nlinarith [sq_le_sq₀ (norm_nonneg y) zero_le_one |>.mpr hu.le])]
    ring
   have hs:=jJ (sub_pos.mpr hα) hc hw (norm_nonneg y) (hy hu) z hz hz'
   have hc':=rieszConstant_pos ha (by exact_mod_cast hα:K<((N+1:ℕ):E))
   apply (hs.smul hc'.le).congr
   intro t ht
   simp only [smul_eq_mul,jW hα,shape]
   ring
 · have hw:width y=0:=by
    apply Real.sqrt_eq_zero_of_nonpos
    have hy':=le_of_not_gt hu
    nlinarith [sq_le_sq₀ zero_le_one (norm_nonneg y) |>.mpr hy']
   apply (concaveOn_const (c:=(0:E)) (convex_Ioc (0:E) 1)).congr
   intro t ht
   simp [jW hα,hw]
lemma jZ {N:ℕ} {K z:E} (ha:0<K) (hα:K<N+1)
  (hz:0≤z) (hz':z<1):
  ConcaveOn E (Ioc 0 1) (fun t:E=>
   t*V (N+1) K (coordinateInsert N (z*t^(((N:E)+1-K)⁻¹)) 0)):=by
 let D:=fun t:E=>z*t^(((N:E)+1-K)⁻¹)
 let F:=fun t (y:Sp N)=> t*lineRow K (D t) y
 have hF (t:E):Ib (F t) (vol N):=(lineInt ha hα (D t)).const_mul _
 have he (t:E): t*V (N+1) K (coordinateInsert N (D t) 0)=
   ∫ y,F t y ∂vol N:=by rw [lineEq ha hα,←intCM]
 refine ⟨convex_Ioc _ _,?_⟩
 intro x hx y hy a b ha' hb hab
 change a*(x*V (N+1) K (coordinateInsert N (D x) 0)) +
   b*(y*V (N+1) K (coordinateInsert N (D y) 0))≤
   (a*x+b*y)*V (N+1) K (coordinateInsert N (D (a*x+b*y)) 0)
 rw[he,he,he,←intCM,←intCM,
  ←intAdd ((hF x).const_mul _) ((hF y).const_mul _)]
 apply integral_mono_ae (((hF x).const_mul _).add ((hF y).const_mul _)) (hF _)
 filter_upwards [jY ha hα hz hz'] with v hv
 exact hv.2 hx hy ha' hb hab
lemma V_concave {N:ℕ} (hN:1≤N) {K:E} (ha:0<K) (haN:K<N)
  {x:Sp N} (hx:‖x‖<1):
  ConcaveOn E (Ioc 0 1) (fun t:E=> t*V N K (t^(((N:E)-K)⁻¹) • x)):=by
 cases N with
 | zero=>omega
 | succ N=>
   push_cast at haN ⊢
   apply (jZ ha haN (norm_nonneg x) hx).congr
   intro t ht
   apply congrArg (t*·)
   apply V_rad
   rw[norm_smul,nA,abs_of_nonneg (rN ht.1.le _)]
   have h:=coordinateInsert_norm_sq N (‖x‖*t^(((N:E)+1-K)⁻¹)) 0
   simp only [norm_zero,zero_pow (by decide:(2:ℕ)≠0),add_zero] at h
   apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (rN ht.1.le _) (norm_nonneg x))).mp
   rw[h,mul_comm ‖x‖]
end HW
end
end
section
noncomputable section
open TfcTf000 TfcTf000.P2Mass MeasureTheory Set
open scoped Pointwise
namespace HW
lemma VCont {N:ℕ} {K:E} (hN:1≤N) (ha:0<K) (haN:K<N):
  Continuous (V N K):=by
 let v:Pf N:=fun _=>1
 have h:=(LargeQ.profileKernel_row_and_continuous hN ha haN (p:=1) zero_le_one
  (v:=v) continuousOn_const).2
 convert h using 1
 funext x
 unfold V LargeQ.profileKernel SmallSetInteraction.densityPotential
 rw[←integral_indicator measurableSet_ball]
 congr 1
 funext y
 by_cases hy:y∈mB (0:Sp N) 1
 · simp [LargeQ.profileDensity,Endpoint.unitBall,absPow,v,hy]
 · simp [LargeQ.profileDensity,Endpoint.unitBall,hy]
lemma VInt {N:ℕ} {K:E} (hN:1≤N) (ha:0<K)
  (haN:K<N) (t:E):
  IOm (fun x=>V N K (t • x)) (mB (0:Sp N) 1) (vol N):=by
 let _:IsFiniteMeasureOnCompacts (vol N):=by unfold vol; infer_instance
 exact (((VCont hN ha haN).comp (continuous_const_smul t)).continuousOn.integrableOn_compact
  (μ:=vol N) (isCompact_closedBall (0:Sp N) 1)).mono_set Metric.ball_subset_closedBall
lemma scale_ball {N:ℕ} {r:E} (hr:0<r) (f:Sp N→E):
  (∫ x in mB 0 r,f x ∂vol N)=
  r^N*(∫ x in mB 0 1,f (r • x) ∂vol N):=by
 have h:=Measure.setIntegral_comp_smul_of_pos (volume:Measure (Sp N)) f
  (mB 0 1) hr
 rw[smul_ball hr.ne',smul_zero,nA,abs_of_pos hr,mul_one,
  finrank_euclideanSpace_fin,smul_eq_mul] at h
 unfold vol
 rw[h,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),one_mul]
lemma j4 {N:ℕ} (a:E) (f:Sp N→E):
  (∫ x,bl N (fun _=>a) 0 x*f x ∂vol N)=
  a*∫ x in mB 0 (br N a),f x ∂vol N:=by
 rw[←intCM,←integral_indicator measurableSet_ball]
 apply intAe
 filter_upwards [] with x
 by_cases hx:‖x‖<br N a
 · simp [bl,indicator,mM,dist_zero_right,hx]
 · simp [bl,indicator,mM,dist_zero_right,hx]
lemma j5 {N:ℕ} (hN:1≤N) {a:E} (ha:0<a):
  a*(br N a)^N=(unitBallMass N)⁻¹:=by
 have hn:(N:E)≠0:=by exact_mod_cast (show N≠0 by omega)
 rw[br,←Real.rpow_natCast,←rpMul (mul_pos (unitBallMass_pos _) ha).le,
  show -(N:E)⁻¹*N=-1 by field_simp,Real.rpow_neg_one]
 field_simp [ha.ne',(unitBallMass_pos N).ne']
lemma j6 {N:ℕ} {K a b:E} (hN:1≤N) (ha:0<K)
  (haN:K<N) (ha':0<a) (hb':0<b):
  let O:=1-K/(N:E)
  let L:=(N:E)-K
  ballD N K a b=(unitBallMass N)^O/(unitBallMass N)^2*b^O*
   (∫ x in mB (0:Sp N) 1,V N K ((b^O/a^O)^(L⁻¹) • x) ∂vol N):=by
 dsimp only
 let O:=1-K/(N:E)
 let L:=(N:E)-K
 let r:=br N a
 let s:=br N b
 have hr:0<r:=ballRadius_pos ha'
 have hs:0< s:=ballRadius_pos hb'
 have hU:=unitBallMass_pos N
 have hn:(N:E)≠0:=(ha.trans haN).ne'
 have hL:0<L:=sub_pos.mpr haN
 have hβ:-(N:E)⁻¹*(K-N)=O:=by dsimp only [O]; field_simp; ring
 have he:O*L⁻¹=(N:E)⁻¹:=by
  change (1-K/N)*((N:E)-K)⁻¹=_
  field_simp [sub_ne_zero.mpr haN.ne']
 have hratio:(b^O/a^O)^(L⁻¹)=r/s:=by
  rw[←Real.div_rpow hb'.le ha'.le,←rpMul (div_pos hb' ha').le,he,
   Real.div_rpow hb'.le ha'.le]
  dsimp only [r,s,br]
  rw[Real.mul_rpow hU.le ha'.le,Real.mul_rpow hU.le hb'.le,
   Real.rpow_neg hU.le,Real.rpow_neg ha'.le,Real.rpow_neg hb'.le]
  field_simp [(rP hU (N:E)⁻¹).ne',
   (rP ha' (N:E)⁻¹).ne',(rP hb' (N:E)⁻¹).ne']
 have hsK: s^(K-(N:E))=(unitBallMass N)^O*b^O:=by
  dsimp only [s,br]
  rw[←rpMul (mul_pos hU hb').le,hβ,Real.mul_rpow hU.le hb'.le]
 have row (x:Sp N):
   (∫ y,rieszKernel N K (r • x-y)*bl N (fun _=>b) 0 y ∂vol N)=
   (b*s^N*s^(K-(N:E)))*V N K ((r/s) • x):=by
  simp_rw [mul_comm (rieszKernel N K _)]
  rw[j4,scale_ball hs]
  have hk (y:Sp N):rieszKernel N K (r • x - s • y)=
    s^(K-(N:E))*rieszKernel N K ((r/s) • x-y):=by
   rw[←rieszKernel_smul K hs,smul_sub,smul_smul,show s*(r/s)=r by field_simp]
  simp_rw [hk]
  rw[intCM,V]
  ring
 unfold ballD
 rw[j4,scale_ball hr]
 simp_rw [row]
 rw[intCM]
 change a*(r^N*((b*s^N*s^(K-(N:E)))*_))=(unitBallMass N)^O/(unitBallMass N)^2*b^O*_
 rw[hratio]
 have hrc:a*r^N=(unitBallMass N)⁻¹:=j5 hN ha'
 have hsc:b*s^N=(unitBallMass N)⁻¹:=j5 hN hb'
 rw[←mul_assoc a,hrc,hsc,hsK]
 ring
end HW
end
end
section
noncomputable section
open TfcTf000 TfcTf000.P2Mass MeasureTheory Set
namespace HW
def massG (N:ℕ) (K x y:E):=
 ballD N K (x^((1-K/N)⁻¹)) (y^((1-K/N)⁻¹))
lemma j7 {f:E→E} (hf:ConcaveOn E (Ioc 0 1) f):
  ConcaveOn E {z:E × E | 0<z.2∧z.2≤z.1} (fun z=>z.1*f (z.2/z.1)):=by
 have conv:Convex E {z:E × E | 0<z.2∧z.2≤z.1}:=by
  intro x hx y hy a b ha hb hab
  change 0<a*x.2+b*y.2∧a*x.2+b*y.2≤a*x.1+b*y.1
  refine ⟨?_,add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)⟩
  rcases eq_or_lt_of_le ha with e|p
  · subst a
    simp only [zero_add] at hab
    simpa only [hab,zero_mul,one_mul,zero_add] using hy.1
  · exact add_pos_of_pos_of_nonneg (mul_pos p hx.1) (mul_nonneg hb hy.1.le)
 refine ⟨conv,?_⟩
 intro x hx y hy a b ha hb hab
 have h1x:=hx.1.trans_le hx.2
 have h1y:=hy.1.trans_le hy.2
 have hmix:=conv hx hy ha hb hab
 let Z:=a*x.1+b*y.1
 have hZ:0<Z:=hmix.1.trans_le hmix.2
 have h:=hf.2 (show x.2/x.1∈Ioc 0 1 from ⟨div_pos hx.1 h1x,(div_le_one h1x).mpr hx.2⟩)
  (show y.2/y.1∈Ioc 0 1 from ⟨div_pos hy.1 h1y,(div_le_one h1y).mpr hy.2⟩)
  (div_nonneg (mul_nonneg ha h1x.le) hZ.le) (div_nonneg (mul_nonneg hb h1y.le) hZ.le)
  (show a*x.1/Z+b*y.1/Z=1 by rw [←add_div,div_self hZ.ne'])
 simp only [smul_eq_mul] at h
 rw[show a*x.1/Z*(x.2/x.1)+b*y.1/Z*(y.2/y.1)=(a*x.2+b*y.2)/Z by
  field_simp [h1x.ne',h1y.ne',hZ.ne']] at h
 change a*(x.1*f (x.2/x.1))+b*(y.1*f (y.2/y.1))≤Z*f ((a*x.2+b*y.2)/Z)
 have h':=mul_le_mul_of_nonneg_left h hZ.le
 convert h' using 1
 field_simp [hZ.ne']
def avgWis (N:ℕ) (K t:E):=
 ∫ x in mB (0:Sp N) 1, t*V N K (t^(((N:E)-K)⁻¹) • x) ∂vol N
lemma massEq {N:ℕ} {K x y:E} (hN:1≤N) (ha:0<K)
  (haN:K<N) (hx:0<x) (hy:0<y):
  massG N K x y=((unitBallMass N)^(1-K/N)/(unitBallMass N)^2) *
   (x*avgWis N K (y/x)):=by
 let O:=1-K/(N:E)
 have hn:=ha.trans haN
 have hβ:0<O:=sub_pos.mpr ((div_lt_one hn).mpr haN)
 have h:=j6 hN ha haN (rP hx O⁻¹) (rP hy O⁻¹)
 change massG N K x y=(unitBallMass N)^O/(unitBallMass N)^2*
  (y^O⁻¹)^O*(∫ x' in mB (0:Sp N) 1,
   V N K ((((y^O⁻¹)^O/(x^O⁻¹)^O)^(((N:E)-K)⁻¹)) • x') ∂vol N) at h
 simp only [Real.rpow_inv_rpow hx.le hβ.ne',Real.rpow_inv_rpow hy.le hβ.ne'] at h
 rw[h,avgWis,intCM]
 dsimp only [O]
 field_simp [hx.ne']
lemma Ya {N:ℕ} {K:E} (hN:1≤N) (ha:0<K) (haN:K<N)
  (hv:∀ x∈mB (0:Sp N) 1,ConcaveOn E (Ioc 0 1)
   (fun t:E=> t*V N K (t^(((N:E)-K)⁻¹) • x))):
  ConcaveOn E {z:E × E | 0<z.2∧z.2≤z.1} (fun z=>massG N K z.1 z.2):=by
 have hint (t:E):IOm (fun x=> t*V N K (t^(((N:E)-K)⁻¹) • x))
   (mB 0 1) (vol N):=(VInt hN ha haN _).const_mul t
 have hav:ConcaveOn E (Ioc 0 1) (avgWis N K):=by
  refine ⟨convex_Ioc ..,?_⟩
  intro t ht u hu a b ha hb hab
  simp only [smul_eq_mul,avgWis]
  rw[←intCM,←intCM,←intAdd ((hint t).const_mul a) ((hint u).const_mul b)]
  apply setIntegral_mono_on (((hint t).const_mul a).add ((hint u).const_mul b))
   (hint (a*t+b*u)) measurableSet_ball
  intro x hx
  exact (hv x hx).2 ht hu ha hb hab
 let C:=(unitBallMass N)^(1-K/N)/(unitBallMass N)^2
 have hc:0≤C:=div_nonneg (rN (unitBallMass_pos N).le _) (sq_nonneg _)
 have h:=(j7 hav).smul hc
 apply h.congr
 intro z hz
 exact (massEq hN ha haN (hz.1.trans_le hz.2) hz.1).symm
lemma Yb {N:ℕ} {K:E} (hN:1≤N) (ha:0<K) (haN:K<N):
  ConcaveOn E {z:E × E | 0<z.2∧z.2≤z.1} (fun z=>massG N K z.1 z.2):=
 Ya hN ha haN fun _ hx=>
  V_concave hN ha haN (by simpa only [mM,dist_zero_right] using hx)
end HW
end
end
section
noncomputable section
open MeasureTheory Set Filter TfcTf000 TfcTf000.P2Mass
namespace HW.Ordinary
abbrev ρ (N:ℕ) (a:E):=bl N (fun _=>a) 0
abbrev μ (N:ℕ):=(vol N).prod (vol N)
abbrev τ:Measure E:=volume.restrict (Ioi 0)
local instance (N:ℕ):SFinite (vol N):=by unfold vol; infer_instance
lemma spatial {P:Pr} (hP:P.IsAdmissible) (a b:E):
  Ib (clI P (ρ P.N a) (ρ P.N b)) (μ P.N):=by
 let R:=br P.N a
 let S:=br P.N b
 have hw:AdmissibleFunction P (ballIndicator P.N S):=
  ⟨ballIndicator_memLp _ _ _,ballIndicator_memLp _ _ _⟩
 have eq:absPow P.p (ballIndicator P.N S)=ballIndicator P.N S:=by
  funext x
  by_cases hx:x∈mB (0:Sp P.N) S<;>
   simp [absPow,ballIndicator,hx,zr hP.p_pos.ne']
 have h:=hw.ball_riesz_product_integrable hP R
 rw[eq] at h
 apply (h.const_mul (a*b)).congr
 exact eF fun z=>by
  simp only [clI,ρ,bl,ballIndicator,indicator,mM,
   dist_zero_right,R,S]
  split_ifs<;>ring
def krow (P:Pr) (a b:E) (p:(Sp P.N × Sp P.N) × E):E:=
 (ρ P.N a p.1.1*ρ P.N b p.1.2)*rieszDistanceRow P.N P.alpha ‖p.1.1-p.1.2‖ p.2
lemma rowInt {P:Pr} (hP:P.IsAdmissible)
  {a b:E} (ha:0<a) (hb:0<b):
  Ib (krow P a b) ((μ P.N).prod τ):=by
 have hρ (v:E):Measurable (ρ P.N v):=by
  change Measurable (fun x:Sp P.N=>if ‖x‖<br P.N v then v else 0)
  exact Measurable.ite (isOpen_lt continuous_norm continuous_const).measurableSet
   measurable_const measurable_const
 have meas:Measurable (krow P a b):=
  (((hρ a).comp measurable_fst.fst).mul ((hρ b).comp measurable_fst.snd)).mul
   (rieszDistanceRows_measurable P.N P.alpha)
 have nz:∀ᵐ z:Sp P.N × Sp P.N ∂μ P.N,z.1-z.2≠0:=by
  let:Nonempty (Fin P.N):=⟨⟨0,by have H:=hP.1; omega⟩⟩
  apply (Measure.ae_prod_iff_ae_ae
   (isClosed_eq (continuous_fst.sub continuous_snd) continuous_const).measurableSet.compl).mpr
  exact eF fun x=>by
   have h:∀ᵐ y ∂vol P.N,y≠x:=by
    simpa only [vol] using (volume:Measure (Sp P.N)).ae_ne x
   exact h.mono fun y hy e=>hy (sub_eq_zero.mp e).symm
 have nonneg (v:E) (hv:0<v) (x:Sp P.N):0≤ρ P.N v x:=by
  unfold ρ bl
  split<;>positivity
 apply (integrable_prod_iff meas.aestronglyMeasurable).mpr
 refine ⟨?_,?_⟩
 · filter_upwards [nz] with z hz
   exact (rieszDistanceRow_integrable hP.alpha_lt_N (norm_pos_iff.mpr hz)).const_mul (ρ P.N a z.1*ρ P.N b z.2)
 · apply (spatial hP a b).congr
   filter_upwards [rieszKernel_eq_distance_row_integral_ae hP.1 hP.alpha_lt_N] with z eq
   calc
    _=(ρ P.N a z.1*ρ P.N b z.2) *
      ∫ s,rieszDistanceRow P.N P.alpha ‖z.1-z.2‖ s ∂τ:=by
       rw[←eq]; unfold clI; ring
    _=_:=by
     rw[←intCM]
     apply intAe
     filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:E)) measurableSet_Ioi] with s hs
     apply (Real.norm_of_nonneg _).symm
     apply mul_nonneg (mul_nonneg (nonneg a ha _) (nonneg b hb _))
     unfold rieszDistanceRow
     split
     · exact (rieszDistanceWeight_pos hP.alpha_pos hP.alpha_lt_N hs).le
     · exact le_rfl
def density (P:Pr) (a b d:E):E:=
 rieszDistanceWeight P.N P.alpha d *
  (1-ballPairInteraction P.N (br P.N a/d) (br P.N b/d))
lemma row_value {P:Pr} (hP:P.IsAdmissible) {a b:E}
  (ha:0<a) (hb:0<b) {d:E} (hd:0<d):
  (∫ z,krow P a b (z,d) ∂μ P.N)=density P a b d:=by
 unfold density
 rw[←ballLayer_pair_near_eq_one_sub_scaled_interaction hP.1 (fun _:E=>a)
  (fun _:E=>b) (s:=0) (t:=0) ha hb hd,←intCM]
 apply intAe
 exact eF fun z=>by
  simp only [krow,ρ,rieszDistanceRow]
  split_ifs<;>ring
lemma Yh {P:Pr} (hP:P.IsAdmissible) {a b:E}
  (ha:0<a) (hb:0<b):
  Ib (density P a b) τ∧ballD P.N P.alpha a b=∫ d,density P a b d ∂τ:=by
 have H:=rowInt hP ha hb
 have eq:(fun d=>∫ z,krow P a b (z,d) ∂μ P.N)=ᵐ[τ] density P a b:=
  (ae_restrict_mem (μ:=volume) (s:=Ioi (0:E)) measurableSet_Ioi).mono
   fun _ hd=>row_value hP ha hb hd
 refine ⟨H.integral_prod_right.congr eq,?_⟩
 rw[←intAe eq,←integral_prod_symm _ H,integral_prod _ H]
 calc
  _=∫ z,clI P (ρ P.N a) (ρ P.N b) z ∂μ P.N:=by
   rw[integral_prod _ (spatial hP a b)]
   unfold ballD
   exact intAe (eF fun x=>(intCM _ _).symm)
  _=_:=by
   apply intAe
   filter_upwards [rieszKernel_eq_distance_row_integral_ae hP.1 hP.alpha_lt_N] with z hz
   unfold clI krow
   dsimp only
   rw[hz,intCM]; ring
end HW.Ordinary
namespace HW
open Ordinary
lemma Yi {P:Pr} (hP:P.IsAdmissible) {a:E} (ha:0<a):
  ConcaveOn E (Ioi 0) (ballD P.N P.alpha a):=by
 refine ⟨convex_Ioi _,?_⟩
 intro x hx y hy s t hs ht sum
 change 0<x at hx
 change 0<y at hy
 have eqs:1-t=s:=by linarith
 have te: t∈Icc (0:E) 1:=⟨ht,by linarith⟩
 have mid:0< s*x+t*y:=by simpa only [eqs] using positive_affine_input hx hy te
 obtain ⟨hX,eX⟩:=Yh hP ha hx
 obtain ⟨hY,eY⟩:=Yh hP ha hy
 obtain ⟨hM,eM⟩:=Yh hP ha mid
 change s*ballD P.N P.alpha a x+t*ballD P.N P.alpha a y≤ballD P.N P.alpha a (s*x+t*y)
 rw[eX,eY,eM,←intCM,←intCM,←intAdd (hX.const_mul s) (hY.const_mul t)]
 apply integral_mono_ae ((hX.const_mul s).add (hY.const_mul t)) hM
 filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:E)) measurableSet_Ioi] with d hd
 have cv:=scaled_ball_pair_time_convex hP.1 ha ha hx hy te hd
 rw[eqs,show s*a+t*a=a by rw [←add_mul,sum,one_mul]] at cv
 have ws:=(rieszDistanceWeight_pos hP.alpha_pos hP.alpha_lt_N hd).le
 change s*density P a x d+t*density P a y d≤density P a (s*x+t*y) d
 unfold density
 nlinarith only [mul_le_mul_of_nonneg_left cv ws,
  congrArg (fun c=>c*rieszDistanceWeight P.N P.alpha d) sum]
end HW
end
end
section
noncomputable section
open MeasureTheory Set Filter TfcTf000 TfcTf000.P2Mass
namespace HW
abbrev τ:Measure E:=volume.restrict (Ioo (0:E) 1)
abbrev spacePair (N:ℕ):=(vol N).prod (vol N)
abbrev ρ (N:ℕ) (a:E):=bl N (fun _=>a) 0
local instance (N:ℕ):SFinite (vol N):=by unfold vol; infer_instance
lemma Yj {P:Pr} (hP:P.IsAdmissible) (R S:E):
  Ib (clI P (ballIndicator P.N R) (ballIndicator P.N S))
   (spacePair P.N):=by
 have hw:AdmissibleFunction P (ballIndicator P.N S):=
  ⟨ballIndicator_memLp _ _ _,ballIndicator_memLp _ _ _⟩
 have he:absPow P.p (ballIndicator P.N S)=ballIndicator P.N S:=by
  funext x
  by_cases hx:x∈mB (0:Sp P.N) S<;>
   simp [absPow,ballIndicator,hx,zr hP.p_pos.ne']
 unfold clI
 simpa only [he] using hw.ball_riesz_product_integrable hP R
lemma rho_eq (N:ℕ) (a:E) (x:Sp N):
  ρ N a x=a*ballIndicator N (br N a) x:=by
 simp only [ρ,bl,ballIndicator,Set.indicator,mM,dist_zero_right]
 split_ifs<;>simp
lemma rhoInt {P:Pr} (hP:P.IsAdmissible) (a b:E):
  Ib (clI P (ρ P.N a) (ρ P.N b)) (spacePair P.N):=by
 apply ((Yj hP (br P.N a) (br P.N b)).const_mul (a*b)).congr
 exact eF fun z=>by simp only [clI,rho_eq]; ring
lemma Ym {P:Pr} (hP:P.IsAdmissible) (a b:E):
  ballD P.N P.alpha a b=coulombPair P (ρ P.N a) (ρ P.N b):=by
 rw[coulombPair,integral_prod _ (rhoInt hP a b)]
 unfold ballD
 apply intAe
 exact eF fun x=>(intCM _ _).symm
lemma ballD_symm {P:Pr} (hP:P.IsAdmissible) {a b:E} (_ha:0<a) (_hb:0<b):
  ballD P.N P.alpha a b=ballD P.N P.alpha b a:=by
 exact (Ym hP a b).trans ((coulombPair_symm _ _ _).trans (Ym hP b a).symm)
def quad (P:Pr) (k l:E→E)
  (w:(E × E) × (Sp P.N × Sp P.N)):=
 bl P.N k w.1.1 w.2.1*(rieszKernel P.N P.alpha (w.2.1-w.2.2) *
  bl P.N l w.1.2 w.2.2)
lemma Yp {X:Type} [MeasurableSpace X]
  (f g:E × X→E) (h:X × X→E) (hf:Measurable f) (hg:Measurable g)
  (hh:Measurable h):
  Measurable (fun az:(E × E) × (X × X)=>
   f (az.1.1,az.2.1)*(h az.2*g (az.1.2,az.2.2))):=by
 have hp:Measurable (fun az:(E × E) × (X × X)=>(az.1.1,az.2.1)):=
  measurable_fst.fst.prodMk measurable_snd.fst
 have hq:Measurable (fun az:(E × E) × (X × X)=>(az.1.2,az.2.2)):=
  measurable_fst.snd.prodMk measurable_snd.snd
 have hr:Measurable (fun az:(E × E) × (X × X)=>az.2):=measurable_snd
 exact (hf.comp hp).mul ((hh.comp hr).mul (hg.comp hq))
set_option maxHeartbeats 400000 in
lemma quad_meas {P:Pr} {k l:E→E}
  (hk:Measurable k) (hl:Measurable l):Measurable (quad P k l):=by
 have hm:Measurable (fun z:Sp P.N × Sp P.N=>rieszKernel P.N P.alpha (z.1-z.2)):=
  (rieszKernel_measurable P.N P.alpha).comp (measurable_fst.sub measurable_snd)
 have hf:Measurable (fun x:E × Sp P.N=>bl P.N k x.1 x.2):=ballLayer_measurable hk
 have hg:Measurable (fun x:E × Sp P.N=>bl P.N l x.1 x.2):=ballLayer_measurable hl
 unfold quad
 exact Yp (X:=Sp P.N) (fun x=>bl P.N k x.1 x.2)
  (fun x=>bl P.N l x.1 x.2) (fun z=>rieszKernel P.N P.alpha (z.1-z.2)) hf hg hm
lemma rho_bound {N:ℕ} {L a:E} (hp:0<L) (ha:L≤a) (x:Sp N):
  0≤ρ N a x∧ρ N a x≤a*ballIndicator N (br N L) x:=by
 have hpa:=hp.trans_le ha
 change 0≤(if ‖x‖<br N a then a else 0)∧_
 by_cases hx:‖x‖<br N a
 · have h:=hx.trans_le (ballRadius_antitone hp ha)
   simp [ρ,bl,hx,ballIndicator,mM,dist_zero_right,h,hpa.le]
 · simp only [ρ,bl,hx,ite_false,le_refl,true_and]
   exact mul_nonneg hpa.le (indicator_nonneg (fun _ _=>zero_le_one) x)
lemma quadInt {P:Pr} (hP:P.IsAdmissible)
  {k l:E→E} (hk:Measurable k) (hl:Measurable l)
  (ik:IOm k (Ioo 0 1)) (il:IOm l (Ioo 0 1))
  {L M:E} (hL:0<L) (lo:∀ s∈Ioo (0:E) 1,L≤k s)
  (hM:0<M) (mo:∀ s∈Ioo (0:E) 1,M≤l s):
  Ib (quad P k l) ((τ.prod τ).prod (spacePair P.N)):=by
 have hmajor:=(ik.mul_prod il).mul_prod (Yj hP (br P.N L) (br P.N M))
 apply hmajor.mono' (quad_meas hk hl).aestronglyMeasurable
 have hm:∀ᵐ s ∂τ, s∈Ioo (0:E) 1:=ae_restrict_mem measurableSet_Ioo
 have hf:=(Measure.quasiMeasurePreserving_fst (μ:=τ) (ν:=τ)).ae hm
 have hs:=(Measure.quasiMeasurePreserving_snd (μ:=τ) (ν:=τ)).ae hm
 have hz:=(Measure.quasiMeasurePreserving_fst (μ:=τ.prod τ) (ν:=spacePair P.N)).ae (hf.and hs)
 filter_upwards [hz] with w hw
 have hx:=rho_bound hL (lo _ hw.1) w.2.1
 have hy:=rho_bound hM (mo _ hw.2) w.2.2
 have hK:=rieszKernel_nonneg hP.alpha_pos hP.alpha_lt_N (w.2.1-w.2.2)
 have hh:=mul_le_mul hx.2 (mul_le_mul_of_nonneg_left hy.2 hK)
  (mul_nonneg hK hy.1) (hx.1.trans hx.2)
 change ‖ρ P.N (k w.1.1) w.2.1*(_*ρ P.N (l w.1.2) w.2.2)‖≤_
 rw[Real.norm_of_nonneg (mul_nonneg hx.1 (mul_nonneg hK hy.1))]
 unfold clI
 linarith only [hh]
lemma quad_fiber {P:Pr} (hP:P.IsAdmissible)
  (k l:E→E) (a:E × E):
  (∫ z,quad P k l (a,z) ∂(spacePair P.N))=ballD P.N P.alpha (k a.1) (l a.2):=by
 rw[Ym hP]
 unfold quad coulombPair clI ρ bl
 rfl
lemma Yu {P:Pr} (hP:P.IsAdmissible)
  {k l:E→E} (hk:Measurable k) (hl:Measurable l)
  (ik:IOm k (Ioo 0 1)) (il:IOm l (Ioo 0 1))
  {L M:E} (hL:0<L) (lo:∀ s∈Ioo (0:E) 1,L≤k s)
  (hM:0<M) (mo:∀ s∈Ioo (0:E) 1,M≤l s):
  Ib (fun z:E × E=>ballD P.N P.alpha (k z.1) (l z.2)) (τ.prod τ):=by
 have hq:=quadInt hP hk hl ik il hL lo hM mo
 have hj:=Ib.integral_prod_left (μ:=τ.prod τ) (ν:=spacePair P.N) (f:=quad P k l) hq
 exact hj.congr (eF (quad_fiber hP k l))
lemma Yv {P:Pr} (hP:P.IsAdmissible) {a:E} (ha:0<a)
  {k:E→E} (hk:Measurable k) (hi:IOm k (Ioo 0 1))
  {L:E} (hL:0<L) (lo:∀ s∈Ioo (0:E) 1,L≤k s):
  IOm (fun s=>ballD P.N P.alpha a (k s)) (Ioo (0:E) 1):=by
 have hc:IOm (fun _:E=>a) (Ioo (0:E) 1):=intC (by simp)
 have hh:=Yu hP measurable_const hk hc hi ha (fun _ _=>le_rfl) hL lo
 have h:=(integrable_prod_iff hh.aestronglyMeasurable).mp hh
 have hne:τ≠0:=by simp [τ,Measure.restrict_eq_zero]
 let:NeZero τ:=⟨hne⟩
 exact h.1.exists.choose_spec
lemma quad_row (P:Pr) (k:E→E) (z:Sp P.N × Sp P.N):
  (∫ a:E × E,quad P k k (a,z) ∂(τ.prod τ))=
   clI P (lc P.N k) (lc P.N k) z:=by
 unfold quad clI
 calc
  _=∫ a:E × E,rieszKernel P.N P.alpha (z.1-z.2) *
    (bl P.N k a.1 z.1*bl P.N k a.2 z.2) ∂(τ.prod τ):=by
   apply intAe
   exact eF fun a=>by
    change bl P.N k a.1 z.1*(_*bl P.N k a.2 z.2)=_
    ring
  _=_:=by
   rw[intCM,integral_prod_mul (fun a=>bl P.N k a z.1)
    (fun a=>bl P.N k a z.2)]
   unfold lc
   ring
lemma Yx {P:Pr} (hP:P.IsAdmissible)
  {k:E→E} (hk:Measurable k) (hi:IOm k (Ioo 0 1))
  {L:E} (hL:0<L) (lo:∀ s∈Ioo (0:E) 1,L≤k s):
  dI P (lc P.N k)=∫ s in Ioo (0:E) 1,
   ∫ t in Ioo (0:E) 1,ballD P.N P.alpha (k s) (k t):=by
 have hq:=quadInt hP hk hk hi hi hL lo hL lo
 have hc:Ib (clI P (lc P.N k) (lc P.N k))
   (spacePair P.N):=
  hq.integral_prod_right.congr (eF (quad_row P k))
 have hh:=Yu hP hk hk hi hi hL lo hL lo
 calc
  _=∫ z,clI P (lc P.N k) (lc P.N k) z ∂(spacePair P.N):=by
   rw[integral_prod _ hc]
   apply intAe
   exact eF fun x=>(intCM _ _).symm
  _=∫ z,∫ a,quad P k k (a,z) ∂(τ.prod τ) ∂(spacePair P.N):=
   intAe (eF fun z=>(quad_row P k z).symm)
  _=∫ a,∫ z,quad P k k (a,z) ∂(spacePair P.N) ∂(τ.prod τ):=
   (integral_prod_symm _ hq).symm.trans (integral_prod _ hq)
  _=∫ a:E × E,ballD P.N P.alpha (k a.1) (k a.2) ∂(τ.prod τ):=
   intAe (eF (quad_fiber hP k k))
  _=_:=integral_prod _ hh
end HW
end
end
section
noncomputable section
open MeasureTheory Set Filter TfcTf000 TfcTf000.P2Mass
namespace HW
lemma cutMeas (t c:E) {k:E→E} (hm:Measurable k):
  Measurable (cut t c k):=measurable_const.piecewise measurableSet_Iio hm
lemma cutInt (t c:E) {k:E→E} (hi:IOm k (Ioo (0:E) 1)):
  IOm (cut t c k) (Ioo (0:E) 1):=by
 have hh:IOm (fun _:E=>c) (Ioo (0:E) 1):=intC (by simp)
 exact Ib.piecewise measurableSet_Iio.nullMeasurableSet hh.integrableOn hi.integrableOn
lemma cut_lower {k:E→E} {t L:E} (ht: t∈Ioo (0:E) 1)
  (hi:IOm k (Ioo (0:E) 1)) (lo:∀ s∈Ioo (0:E) 1,L≤k s):
  ∀ s∈Ioo (0:E) 1,L≤cut t (pr k t/t) k s:=by
 have hsub:Ioo (0:E) t ⊆ Ioo 0 1:=fun _ hs=>⟨hs.1,hs.2.trans ht.2⟩
 have hconst:(∫ _ in Ioo (0:E) t,L)=L*t:=by
  rw[setIntegral_const,vrI ht.1.le,sub_zero,smul_eq_mul,mul_comm]
 have hav:L≤ pr k t/t:=by
  apply (le_div_iff₀ ht.1).mpr
  rw[←hconst]
  exact setIntegral_mono_on (intC (by simp [rvI]))
   (hi.mono_set hsub) measurableSet_Ioo (fun x hx=>lo x (hsub hx))
 intro s hs
 unfold cut
 split_ifs
 · exact hav
 · exact lo s hs
lemma cut_row {k g:E→E} {t L:E} (ht: t∈Ioo (0:E) 1)
  (hL:0<L) (lo:∀ s∈Ioo (0:E) 1,L≤k s)
  (hi:IOm k (Ioo (0:E) 1)) (hc:ConcaveOn E (Ioi 0) g)
  (ig:IOm (fun s=>g (k s)) (Ioo (0:E) 1))
  (ij:IOm (fun s=>g (cut t (pr k t/t) k s)) (Ioo (0:E) 1)):
  (∫ s in Ioo (0:E) 1,g (k s))≤∫ s in Ioo (0:E) 1,g (cut t (pr k t/t) k s):=by
 let c:=pr k t/t
 have hsub:Ioo (0:E) t ⊆ Ioo 0 1:=fun _ hs=>⟨hs.1,hs.2.trans ht.2⟩
 have hLI:Ici L ⊆ Ioi 0:=fun _ hy=>hL.trans_le hy
 have haj:∀ᵐ s ∂volume.restrict (Ioo (0:E) t),k s∈Ici L:=by
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:E)) (b:=t))] with s hs
  exact lo s (hsub hs)
 have hj:=(hc.subset hLI (convex_Ici L)).le_map_set_average
  ((hc.continuousOn isOpen_Ioi).mono hLI) isClosed_Ici
  (by simp [rvI,ht.1]) (by simp [rvI]) haj
  (hi.mono_set hsub) (ig.mono_set hsub)
 rw[setAverage_eq,setAverage_eq,vrI ht.1.le,sub_zero,
  smul_eq_mul,smul_eq_mul] at hj
 have hav:(∫ s in Ioo (0:E) t,g (k s))≤g c*t:=by
  apply (div_le_iff₀ ht.1).mp
  simpa only [c,pr,div_eq_inv_mul] using hj
 have hin:(∫ s in Ioo (0:E) t,g (cut t c k s))=g c*t:=by
  calc
     _=∫ _ in Ioo (0:E) t,g c:=by
      apply intEq measurableSet_Ioo
      intro s hs
      simp [cut,hs.2]
     _=_:=by
       rw[setIntegral_const,vrI ht.1.le,sub_zero,smul_eq_mul,mul_comm]
 have hout:(∫ s in Ioo (0:E) 1 \ Ioo 0 t,g (k s))=
   (∫ s in Ioo (0:E) 1 \ Ioo 0 t,g (cut t c k s)):=by
  apply intEq (measurableSet_Ioo.diff measurableSet_Ioo)
  intro s hs
  have hn:¬ s< t:=fun hh=>hs.2 ⟨hs.1.1,hh⟩
  simp [cut,hn]
 rw[setIntegral_sdiff measurableSet_Ioo ig hsub,
   setIntegral_sdiff measurableSet_Ioo ij hsub] at hout
 linarith only [hav,hin,hout]
lemma cutGain {P:Pr} (hP:P.IsAdmissible)
  {k:E→E} (hk:HL.Slope k) {t:E} (ht: t∈Ioo (0:E) 1)
  (hc:∀ a:E,0<a→ ConcaveOn E (Ioi 0) (ballD P.N P.alpha a)):
  dI P (lc P.N k)≤
   dI P (lc P.N (cut t (pr k t/t) k)):=by
 let c:=pr k t/t
 let j:=cut t c k
 let τ:=volume.restrict (Ioo (0:E) 1)
 let F:=ballD P.N P.alpha
 obtain ⟨L,hL,lo⟩:=hk.lower
 have hmj:Measurable j:=cutMeas t c hk.meas
 have hij:IOm j (Ioo (0:E) 1):=cutInt t c hk.int
 have loj:∀ a∈Ioo (0:E) 1,L≤j a:=cut_lower ht hk.int lo
 have row (a:E) (ha:0<a):(∫ b,F a (k b) ∂τ)≤∫ b,F a (j b) ∂τ:=
  cut_row ht hL lo hk.int (hc a ha) (Yv hP ha hk.meas hk.int hL lo)
   (Yv hP ha hmj hij hL loj)
 have lift (g:E→E) (hm:Measurable g) (hi:IOm g (Ioo (0:E) 1))
   (hg:∀ s∈Ioo (0:E) 1,L≤g s):
   (∫ a,∫ b,F (g a) (k b) ∂τ ∂τ)≤∫ a,∫ b,F (g a) (j b) ∂τ ∂τ:=by
  apply integral_mono_ae
   ((Yu hP hm hk.meas hi hk.int hL hg hL lo).integral_prod_left)
   ((Yu hP hm hmj hi hij hL hg hL loj).integral_prod_left)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:E)) (b:=1))] with a ha
  exact row _ (hL.trans_le (hg a ha))
 have hkj:=Yu hP hk.meas hmj hk.int hij hL lo hL loj
 rw[Yx hP hk.meas hk.int hL lo,
   Yx hP hmj hij hL loj]
 calc
  _≤∫ a,∫ b,F (k a) (j b) ∂τ ∂τ:=lift k hk.meas hk.int lo
  _=∫ b,∫ a,F (k a) (j b) ∂τ ∂τ:=
   (integral_prod _ hkj).symm.trans (integral_prod_symm _ hkj)
  _=∫ b,∫ a,F (j b) (k a) ∂τ ∂τ:=by
   apply intEq measurableSet_Ioo
   intro b hb
   apply intEq measurableSet_Ioo
   intro a ha
   exact ballD_symm hP (hL.trans_le (lo a ha)) (hL.trans_le (loj b hb))
  _≤_:=lift j hmj hij loj
end HW
end
end
section
noncomputable section
open TfcTf000 TfcTf000.P2Mass HL MeasureTheory Set Filter
namespace HW
lemma YD {P:Pr} (hP:P.IsAdmissible) {a b c d:E}
  (hb:0<b) (hd:0<d) (hab:b≤a) (hcd:d≤c):
  (ballD P.N P.alpha a b+ballD P.N P.alpha c d)/2≤
   ballD P.N P.alpha (pm (1-P.alpha/P.N) a c) (pm (1-P.alpha/P.N) b d):=by
 let O:=1-P.alpha/(P.N:E)
 have hβ:0<O:=sub_pos.mpr ((div_lt_one hP.N_pos_real).mpr hP.alpha_lt_N)
 have h:=Yb hP.1 hP.alpha_pos hP.alpha_lt_N
 let W:={z:E × E | 0<z.2∧z.2≤z.1}
 have h1:(a^O,b^O)∈W:=⟨rP hb _,rpLe hb.le hab hβ.le⟩
 have h2:(c^O,d^O)∈W:=⟨rP hd _,rpLe hd.le hcd hβ.le⟩
 have hv:=h.2 h1 h2 (show 0≤(1/2:E) by norm_num)
  (show 0≤(1/2:E) by norm_num) (by norm_num)
 change 1/2*ballD P.N P.alpha ((a^O)^O⁻¹) ((b^O)^O⁻¹) +
  1/2*ballD P.N P.alpha ((c^O)^O⁻¹) ((d^O)^O⁻¹)≤
  ballD P.N P.alpha ((1/2*a^O+1/2*c^O)^O⁻¹) ((1/2*b^O+1/2*d^O)^O⁻¹) at hv
 simp only [rrI (hb.le.trans hab) hβ.ne',rrI hb.le hβ.ne',
  rrI (hd.le.trans hcd) hβ.ne',rrI hd.le hβ.ne'] at hv
 change _≤ballD P.N P.alpha (((a^O+c^O)/2)^O⁻¹) (((b^O+d^O)/2)^O⁻¹)
 convert hv using 1<;>ring_nf
lemma mixGain {P:Pr} (hP:P.IsAdmissible) {k l:E→E}
  (hk:Slope k) (hl:Slope l):
  (dI P (lc P.N k)+dI P (lc P.N l))/2≤
   dI P (lc P.N (mix (1-P.alpha/(P.N:E)) k l)):=by
 let O:=1-P.alpha/(P.N:E)
 let m:=mix O k l
 have hb:0<O:=sub_pos.mpr ((div_lt_one hP.N_pos_real).mpr hP.alpha_lt_N)
 have hm:Slope m:=mix_good hb (sub_le_self _ (div_nonneg hP.alpha_pos.le hP.N_pos_real.le)) hk hl
 let μ:=(volume:Measure E).restrict (Ioo 0 1)
 let pair:=fun (v:E→E) (q:E × E)=>ballD P.N P.alpha (v q.1) (v q.2)
 have rep (v:E→E) (hv:Slope v):
   Ib (pair v) (μ.prod μ) ∧
   dI P (lc P.N v)=∫ q,pair v q ∂μ.prod μ:=by
  obtain ⟨L,hL,hlo⟩:=hv.lower
  have hi:=Yu hP hv.meas hv.meas hv.int hv.int hL hlo hL hlo
  exact ⟨hi,(Yx hP hv.meas hv.int hL hlo).trans (integral_prod _ hi).symm⟩
 obtain ⟨ik,hk'⟩:=rep k hk
 obtain ⟨il,hl'⟩:=rep l hl
 obtain ⟨im,hm'⟩:=rep m hm
 change _≤dI P (lc P.N m)
 rw[hk',hl',hm',←intAdd ik il,←integral_div]
 apply integral_mono_ae ((ik.add il).div_const 2) im
 have hs:∀ᵐ s ∂μ, s∈Ioo (0:E) 1:=ae_restrict_mem measurableSet_Ioo
 filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae hs,
  (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae hs] with q hs ht
 change (ballD P.N P.alpha (k q.1) (k q.2)+ballD P.N P.alpha (l q.1) (l q.2))/2≤
  ballD P.N P.alpha (m q.1) (m q.2)
 rcases le_total q.2 q.1 with h | h
 · exact YD hP (slPos hk ht) (slPos hl ht) (hk.mono ht hs h) (hl.mono ht hs h)
 · rw [ballD_symm hP (slPos hk hs) (slPos hk ht),
    ballD_symm hP (slPos hl hs) (slPos hl ht),
    ballD_symm hP (slPos hm hs) (slPos hm ht)]
   exact YD hP (slPos hk hs) (slPos hl hs) (hk.mono hs ht h) (hl.mono hs ht h)
end HW
end
end
section
namespace HW
open HL TfcTf000 TfcTf000.RadialBoundary TfcTf000.OriginalSymmetry
open TfcTf000.P2Mass TfcTf000.BoundaryScalar MeasureTheory Set
set_option maxHeartbeats 1400000 in
lemma unique {P:Pr} {u v:Pf P.N} (hu:IsGroundState P u)
  (hv:IsGroundState P v) (hp:2<P.p)
  (hm:P.p*(2-P.alpha/(P.N:E))≤P.q):TranslationEquivalent u v:=by
 obtain ⟨u',hu',eu,⟨wu⟩⟩:=original_ground_has_translated_weakRadialWitness hu
 obtain ⟨v',hv',ev,⟨wv⟩⟩:=original_ground_has_translated_weakRadialWitness hv
 obtain ⟨a,ha,k,hk,hku,_,t,ht,ekt,hk0⟩:=HW.jd hu' hp wu
 obtain ⟨b,hb,l,hl,hlv,_,r,hr,elr,hl0⟩:=HW.jd hv' hp wv
 by_cases hkl:EqOn k l (Ioo (0:E) 1)
 · refine eu.trans (TranslationEquivalent.trans ?_ ev.symm)
   refine ⟨0,?_⟩
   rw[translate_zero]
   apply zf hu' hv' ha hb
   filter_upwards [hku,hlv] with x hx hy
   refine hx.symm.trans (Eq.trans ?_ hy)
   apply intEq measurableSet_Ioo
   intro z hz
   simp only [bl,hkl hz]
 exfalso
 have hP:=hu.isAdmissible
 have hq:=hP.q_gt_p
 have hpos:0<P.p:=by linarith
 let O:=1-P.alpha/(P.N:E)
 have hβ:0<O:=sub_pos.mpr ((div_lt_one hP.N_pos_real).mpr hP.alpha_lt_N)
 have hβ':O≤1:=sub_le_self _ (div_pos hP.alpha_pos hP.N_pos_real).le
 have hmq:1+O≤P.q/P.p:=by
  apply (le_div_iff₀ hpos).mpr
  convert hm using 1
  dsimp [O]
  ring
 let T:=(jumpValue P.p P.q)^P.p
 obtain ⟨hT,hj,hjt⟩:=jump_data hp hq
 obtain ⟨s,hs,es⟩:=mix_cross hβ hβ' hk hl hT ht hr hk0 hl0
 have hmix:=mix_good hβ hβ' hk hl
 have hc:=cutMeas s (T/s) hmix.meas
 have hi:=cutInt s (T/s) hmix.int
 obtain ⟨L,hL,hlo⟩:=hmix.lower
 have hcl:=cut_lower hs hmix.int hlo
 rw[es] at hcl
 obtain ⟨w,hw,hw0,hmw⟩:=lift_any hP hp hc hi hL hcl
 obtain ⟨_,hK,hKo⟩:=hk.lower
 obtain ⟨_,hR,hRo⟩:=hl.lower
 obtain ⟨hCu,hDu⟩:=denCost hP hp hk.meas hk.int hK hKo hku
 obtain ⟨hCv,hDv⟩:=denCost hP hp hl.meas hl.int hR hRo hlv
 obtain ⟨hCw,hDw⟩:=denCost hP hp hc hi hL hcl hmw
 refine ze hu' hv' ha hb hw hw0 ?_ ?_
 · rw [hCu,hCv,hCw,jw hP.1 hk ht ekt hp hq hj hk0,
    jw hP.1 hl hr elr hp hq hj hl0,flat_cost hP.1 hmix hs es hp hq hj]
   exact cost_lt hp hq hβ hβ' hmq hk hl hT hjt ht hr ekt elr hk0 hl0 hkl
 · rw [hDu,hDv,hDw]
   have hc':=cutGain hP hmix hs (fun _ h=>Yi hP h)
   rw[es] at hc'
   exact (mixGain hP hk hl).trans hc'
end HW
end
end
end Window57
lemma tf57_sector {N α p q M:ℝ} (hN:0<N) (ha:0<α)
   (haN:α<N) (hp:2< p) (hM:1≤M)
   (he:(1-2/p)*(q/p-1)>1-α/N*(2:ℝ)^(α-N)/M):
   p*(2-α/N)≤q:=by
 have hp0:0< p:=by linarith
 have hx:0<α/N:=div_pos ha hN
 have hM0:0<M:=by linarith
 have ht:(2:ℝ)^(α-N)≤1:=
   Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (sub_nonpos.mpr haN.le)
 have hk:α/N*(2:ℝ)^(α-N)/M≤α/N:=(div_le_iff₀ hM0).mpr
   (mul_le_mul_of_nonneg_left (ht.trans hM) hx.le)
 have h1:1-α/N<(1-2/p)*(q/p-1):=(sub_le_sub_left hk 1).trans_lt he
 have h2:0<1-α/N:=sub_pos.mpr ((div_lt_one hN).mpr haN)
 have h3:0<1-2/p:=sub_pos.mpr ((div_lt_one hp0).mpr hp)
 have h4:0<q/p-1:=pos_of_mul_pos_right (h2.trans h1) h3.le
 have h5:=mul_le_of_le_one_left h4.le (sub_le_self (1:ℝ) (div_pos (by norm_num:(0:ℝ)<2) hp0).le)
 rw [mul_comm]
 exact (le_div_iff₀ hp0).mp (by linarith)
lemma tf57_vol:
   let w:=(MeasureTheory.volume (Metric.ball (0:EuclideanSpace ℝ (Fin 3)) 1)).toReal
   3≤w∧w≤6:=by
 dsimp only
 rw [EuclideanSpace.volume_ball_fin_three,ENNReal.ofReal_one,one_pow,one_mul,
   ENNReal.toReal_ofReal (by positivity)]
 constructor<;>linarith [Real.pi_gt_three,Real.pi_lt_four]
lemma tf57_c:
   0<Real.Gamma (((3:ℕ) - (3:ℝ)/2)/2) /
     (Real.pi^(((3:ℕ):ℝ)/2)*(2:ℝ)^((3:ℝ)/2)*Real.Gamma ((3/2)/2)):=by
 have hn:0<Real.Gamma (((3:ℕ) - (3:ℝ)/2)/2):=Real.Gamma_pos_of_pos (by norm_num)
 have hd:0<Real.Gamma ((3/2)/2):=Real.Gamma_pos_of_pos (by norm_num)
 positivity
namespace TF57
-- Use integer powers to compare all real powers to rational upper bounds.
lemma rpow_cap (a b:ℕ) (hb:0<b) {x B r T:ℝ}
   (hx:0≤x) (hxB:x≤B) (hB:1≤B) (hr:0≤r) (hab:r*b≤a)
   (hT:0≤T) (hnum:B^a≤T^b):x^r≤T:=by
 have hb':0<(b:ℝ):=by exact_mod_cast hb
 apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg hx r) hT hb').mp
 rw [←Real.rpow_mul hx,Real.rpow_natCast]
 refine (Real.rpow_le_rpow hx hxB (mul_nonneg hr hb'.le)).trans
   ((Real.rpow_le_rpow_of_exponent_le hB hab).trans ?_)
 rwa [Real.rpow_natCast]
lemma cap_U {m n ω:ℝ} (hm:0< m) (hm': m≤1/50000)
   (hn:199/100≤n) (hn':n≤2) (hw:0<ω):
   let κ:=(2-m*(3/2))*(n-1)/((1-m)*(n*(3/2)-2))
   let U:=ω*κ^(n/(n-m))
   0<U∧U≤4*ω:=by
 intro κ U
 have h₁:0<n-m:=by linarith
 have h₂:0<1-m:=by linarith
 have h₃:0<n*(3/2)-2:=by linarith
 have hk:0<κ:=div_pos (mul_pos (by linarith) (by linarith)) (mul_pos h₂ h₃)
 have hku:κ≤9/4:=by
   apply (div_le_iff₀ (mul_pos h₂ h₃)).mpr
   have ha:(2-m*(3/2))*(n-1)≤2*1:=
     mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
   have hb:(99/100)*(98/100)≤(1-m)*(n*(3/2)-2):=
     mul_le_mul (by linarith) (by linarith) (by norm_num) h₂.le
   linarith only [ha,hb]
 have hne:0≤n/(n-m):=div_nonneg (by linarith) h₁.le
 have he:n/(n-m)*(↑(2:ℕ):ℝ)≤↑(3:ℕ):=by
   rw [div_mul_eq_mul_div]
   apply (div_le_iff₀ h₁).mpr
   norm_num
   linarith
 refine ⟨mul_pos hw (Real.rpow_pos_of_pos hk _),?_⟩
 rw [mul_comm 4]
 exact mul_le_mul_of_nonneg_left
   (rpow_cap 3 2 (by decide) hk.le hku (by norm_num) hne he (by norm_num) (by norm_num)) hw.le
lemma cap_W {U s n ω:ℝ} (hu:0<U) (hu':U≤4*ω)
   (hs:0< s) (hs': s≤n) (hw:0<ω) (hw':ω≤6):
   let W:=ω^(1-s/n)*U^(s/n)
   0<W∧W^(1/2:ℝ)≤5:=by
 intro W
 have hn:=hs.trans_le hs'
 have ht:=div_nonneg hs.le hn.le
 have ht':=sub_nonneg.mpr ((div_le_one hn).mpr hs')
 have hpos:0<W:=mul_pos (Real.rpow_pos_of_pos hw _) (Real.rpow_pos_of_pos hu _)
 refine ⟨hpos,rpow_cap 1 2 (B:=24) (by decide) hpos.le ?_
   (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
 calc
   W≤(24:ℝ)^(1-s/n)*24^(s/n):=mul_le_mul
     (Real.rpow_le_rpow hw.le (by linarith) ht')
     (Real.rpow_le_rpow hu.le (by linarith) ht)
     (by positivity) (by positivity)
   _=24:=by rw [←Real.rpow_add (by norm_num:(0:ℝ)<24),sub_add_cancel,Real.rpow_one]
lemma cap_C {c ω s:ℝ} (hc:0<c) (hw:3≤ω) (hw':ω≤6)
   (hs:5/2≤ s):
   let C:=c*(3*ω/(3/2)+(3*ω/((3-3/2)*s-3))^(1/s))
   0<C∧C≤c*(4*ω):=by
 intro C
 have h₁:0<(3-3/2)*s-3:=by linarith
 have h₂:0<ω:=by linarith
 have h₃:0< s:=by linarith
 have hr:0<3*ω/((3-3/2)*s-3):=by positivity
 have he:(3*ω/((3-3/2)*s-3))^(1/s)≤5:=by
   refine rpow_cap 1 2 (B:=24) (by decide) hr.le ?_ (by norm_num)
     (by positivity) ?_ (by norm_num) (by norm_num)
   · rw [div_le_iff₀ h₁]
     linarith
   · rw [div_mul_eq_mul_div,div_le_iff₀ h₃]
     norm_num
     linarith
 exact ⟨mul_pos hc (add_pos (by positivity) (Real.rpow_pos_of_pos hr _)),
   mul_le_mul_of_nonneg_left (by linarith only [he,hw]) hc.le⟩
lemma cap_M {a c k C U W ω R:ℝ} (ha:a≤1/4)
   (hc:0<c) (hk:c/4≤k) (hw:0<ω) (hR:4/5≤R)
   (hC:0<C) (hC':C≤c*(4*ω))
   (hu:0<U) (hu':U≤4*ω) (hv:0<W) (hv':W≤5):
   max 1 ((C*U*W/((1-a)*k*ω^2))^(1/R))≤2500:=by
 have h₁:0<1-a:=by linarith
 have h₂:0<k:=by linarith
 have h₃:0<R:=by linarith
 have hd:0<(1-a)*k*ω^2:=by positivity
 refine max_le (by norm_num) (rpow_cap 5 4 (B:=500) (by decide) (by positivity)
   ?_ (by norm_num) (by positivity) ?_ (by norm_num) (by norm_num))
 · rw [div_le_iff₀ hd]
   calc
     C*U*W≤c*(4*ω)*(4*ω)*5:=
       mul_le_mul (mul_le_mul hC' hu' hu.le (by positivity)) hv' hv.le (by positivity)
     _≤500*((3/4)*(c/4)*ω^2):=by
       linarith only [show 0<c*ω^2 from by positivity]
     _≤500*((1-a)*k*ω^2):=by
       have:3/4≤1-a:=by linarith
       gcongr
 · rw [div_mul_eq_mul_div,div_le_iff₀ h₃]
   norm_num
   linarith
lemma cap_k:(1/4:ℝ)≤(2:ℝ)^((3:ℝ)/2-3):=by
 calc
   _=(2:ℝ)^(-(2:ℝ)):=by rw [Real.rpow_neg (by norm_num:(0:ℝ)≤2),Real.rpow_two]; norm_num
   _≤_:=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
end TF57
lemma TF57.aux_bounds {m n ζ:ℝ} (hm:0< m) (hm': m≤1/50000)
   (he:n=2-m) (hζ:ζ=1/2):
   let s:=(2/(1+ζ)+min n (1/ζ))/2
   199/100≤n∧n≤2∧m*(n-1)/(n-m)≤1/4 ∧
   0< s∧s≤n∧5/2≤ s/(s-1)∧4/5≤n-2+s*ζ:=by
 intro s
 let sp:= s/(s-1)
 let a:= m*(n-1)/(n-m)
 have hn:199/100≤n:=by linarith only [he,hm']
 have hn':n≤2:=by linarith only [he,hm]
 have ha:a≤1/4:=by
   apply (div_le_iff₀ (show 0<n-m by linarith only [hn,hm'])).mpr
   have:=mul_le_of_le_one_right hm.le (show n - 1≤1 by linarith only [hn'])
   linarith only [this,hm',hn]
 have hs: s=(4/3+n)/2:=by
   unfold s
   rw [hζ,show (1:ℝ)/(1/2)=2 by norm_num,min_eq_left hn']
   ring
 have hs1:33/20≤ s:=by linarith only [hs,hn]
 have hs2: s≤5/3:=by linarith only [hs,hn']
 have hsp:5/2≤ sp:=by
   apply (le_div_iff₀ (show 0< s-1 by linarith only [hs1])).mpr
   linarith only [hs2]
 exact ⟨hn,hn',ha,by linarith only [hs1],by linarith only [hs2,hn],hsp,
   by rw [hζ];linarith only [hs1,hn]⟩
lemma TF57.numeric (p ω c:ℝ) (hp:100000≤ p) (hw:3≤ω) (hw':ω≤6)
   (hc:0<c):
   let N:ℕ:=3
   let α:ℝ:=3/2
   let q:=2*p-2
   let ζ:=α/(N:ℝ)
   let β:=1+ζ
   let m:=2/p
   let n:=q/p
   let S:=(N:ℝ)*ω
   let a:= m*(n-1)/(n-m)
   let κ:=(2-m*β)*(n-1)/((1-m)*(n*β-2))
   let U:=ω*κ^(n/(n-m))
   let s:=(2/(1+ζ)+min n (1/ζ))/2
   let sp:= s/(s-1)
   let W:=ω^(1-s/n)*U^(s/n)
   let C:=c*(S/α+(S/(((N:ℝ)-α)*sp-(N:ℝ)))^(1/sp))
   let k:=c*(2:ℝ)^(α-(N:ℝ))
   let M:=max 1 ((C*U*W^ζ/((1-a)*k*ω^2))^(1/(n-2+s*ζ)))
   let η:=ζ*(2:ℝ)^(α-(N:ℝ))/M
   (1-m)*(n-1)>1-η:=by
 intro N α q ζ β m n S a κ U s sp W C k M η
 have hp0:0< p:=by linarith only [hp]
 have hω:0<ω:=by linarith only [hw]
 have hζ:ζ=1/2:=by norm_num [ζ,α,N]
 have hβ:β=3/2:=by norm_num [β,hζ]
 have hm:0< m:=div_pos (by norm_num) hp0
 have hm': m≤1/50000:=(div_le_iff₀ hp0).mpr (by linarith only [hp])
 have he:n=2-m:=by unfold n q m; field_simp
 obtain ⟨hn,hn',ha,hs0,hsn,hsp,hr⟩:=TF57.aux_bounds hm hm' he hζ
 have hU:0<U∧U≤4*ω:=by
   unfold U κ
   rw [hβ]
   exact TF57.cap_U hm hm' hn hn' hω
 have hW:0<W∧W^ζ≤5:=by
   rw [hζ]
   exact TF57.cap_W (s:=s) (n:=n) hU.1 hU.2 hs0 hsn hω hw'
 have hC:0<C∧C≤c*(4*ω):=by
   unfold C S α N
   simp only [Nat.cast_ofNat]
   exact TF57.cap_C (s:=sp) hc hw hw' hsp
 have hk:c/4≤k:=by
   unfold k α N
   rw [div_eq_mul_one_div c]
   simp only [Nat.cast_ofNat]
   exact mul_le_mul_of_nonneg_left TF57.cap_k hc.le
 have hM:M≤2500:=by
   exact TF57.cap_M ha hc hk hω hr hC.1 hC.2 hU.1 hU.2
     (Real.rpow_pos_of_pos hW.1 _) hW.2
 have hM0:0<M:=zero_lt_one.trans_le (le_max_left _ _)
 have hη:1/20000≤η:=by
   apply (le_div_iff₀ hM0).mpr
   rw [hζ]
   simp only [α,N,Nat.cast_ofNat]
   linarith only [hM,TF57.cap_k]
 rw [he]
 nlinarith only [hη,hm',sq_nonneg m]
theorem Conjectures.Tfc.Tf057Part03 : (by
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
    let test := fun (N : ℕ) (α p q : ℝ) =>
      let ζ := α/(N : ℝ);
      let β := 1+ζ;
      let m := 2/p;
      let n := q/p;
      let X := EuclideanSpace ℝ (Fin N);
      let ω := (MeasureTheory.volume (Metric.ball (0 : X) 1)).toReal;
      let S := (N : ℝ)*ω;
      let c := Real.Gamma (((N : ℝ)-α)/2) / (Real.pi^((N : ℝ)/2) * (2 : ℝ)^α * Real.Gamma (α/2));
      let a := m*(n-1)/(n-m);
      let κ := (2-m*β)*(n-1)/((1-m)*(n*β-2));
      let U := ω*κ^(n/(n-m));
      let s := (2/(1+ζ) + min n (1/ζ))/2;
      let sp := s/(s-1);
      let W := ω^(1-s/n)*U^(s/n);
      let C := c*(S/α + (S/(((N : ℝ)-α)*sp-(N : ℝ)))^(1/sp));
      let k := c*(2 : ℝ)^(α-(N : ℝ));
      let M := max 1 ((C*U*W^ζ/((1-a)*k*ω^2))^(1/(n-2+s*ζ)));
      let η := ζ*(2 : ℝ)^(α-(N : ℝ))/M;
      (1-m)*(n-1) > 1-η;
    (∀ (N : ℕ) (α p q : ℝ), 1 ≤ N → 0 < α → α < (N : ℝ) → 2 < p → (2 * (N : ℝ) * p / ((N : ℝ) + α)) < q → test N α p q → target N α p q) ∧ (∀ p : ℝ, 100000 ≤ p → test 3 (3/2) p (2*p-2))) := by

  classical
  intro target test
  constructor
  · intro N α p q hN hα ha hp hq htest
    have hn' : 0 < (N : ℝ) := by exact_mod_cast hN
    have hm : p*(2-α/(N:ℝ)) ≤ q := by
      unfold test at htest
      exact tf57_sector hn' hα ha hp (le_max_left 1 _) htest
    unfold target
    intro X K potential D C E P admissible ground u v hu hv
    let par : TfcTf000.Parameters := ⟨N, α, p, q⟩
    have hpar : par.IsAdmissible := by
      refine ⟨hN,hα,ha,?_,hq⟩
      change ((N : ℝ)+α)/(N : ℝ) < p
      exact lt_trans ((div_lt_iff₀ hn').mpr (show (N : ℝ)+α < 2*N by linarith)) hp
    have hP (j : X → ℝ) : TfcTf000.pohozaev par j = P j := by
      rw [TfcTf000.pohozaev_eq_localEnergy]
      rfl
    have hcomp (j : X → ℝ) : TfcTf000.IsPohozaevCompetitor par j ↔ admissible j := by
      unfold TfcTf000.IsPohozaevCompetitor
      rw [hP]
      exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨a,b,c,d⟩, fun ⟨a,b,c,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩
    have hgs (j : X → ℝ) (hj : ground j) : TfcTf000.IsGroundState par j := by
      have hj' := (hcomp j).mpr hj.1
      exact ⟨hpar, ⟨hj'.1, hj.2.1, hj'.2.1, hj.2.2.1⟩, hj',
        fun w hw => hj.2.2.2 w ((hcomp w).mp hw)⟩
    exact Window57.HW.unique (hgs u hu) (hgs v hv) hp hm
  · intro p hp
    unfold test
    exact TF57.numeric p _ _ hp tf57_vol.1 tf57_vol.2 tf57_c
