import Mathlib
import Conjectures.Tfc.Tf005
import Conjectures.Tfc.Tf004

/- The height-layer argument, power mean comparison and ground state
   bridge are adapted from @irosphis's Tf021 and Tf021.HeightLayers,
   f60908d2965ac09e266b7fd899fd8937deb94e05 (Apache-2.0).
   We bound the heights uniformly and extend strict pressure convexity
   to a left neighborhood of the threshold. -/



noncomputable section
open Filter.Eventually renaming of_forall → allE
open Metric renaming ball → mb,mem_ball → mB
open Real renaming rpow_rpow_inv → rri,norm_eq_abs → na,volume_real_Ioo_of_le → vio,zero_rpow → zr,hasDerivAt_rpow_const → dr,volume_Ioo → vI,rpow_inv_rpow → rir,rpow_natCast → rn,mul_rpow → rmu,div_rpow → rd,rpow_lt_rpow → rlt,rpow_neg → rneg
open intervalIntegral renaming integral_of_le → iol
open MeasureTheory renaming AEStronglyMeasurable → AM,IsFiniteMeasureOnCompacts → FM,volume → vl,Measure → Me,measure_ball_lt_top → mbt,setIntegral_mono_on → imo,integral_indicator → iind,integral_Ioc_eq_integral_Ioo → iio,ae_restrict_mem → aem,integral_prod → ipr,integral_mono_ae → ima
open TfcTf000 renaming IsGroundState → GS,localEnergy → eL,rieszKernel → RK,interaction → itn,dilate → dil,absPow → aw,localLq → Lq
open TfcTf000.P2Mass renaming unitBallMass → ubm,layerCurve_bounds_and_support → lbs,curvePrimitive_continuousOn → cpc
open TfcTf000.OriginalPositiveInverse renaming jumpGroundRepresentative → jgr
open TfcTf000.Endpoint renaming jumpValue_pos → jvp
open Set renaming Ioo_subset_Icc_self → isii,Ioo → io,Icc → cc,Ioc → oc
namespace TFPower43
abbrev E := ℝ
section
namespace TF43
open Set Filter Real
lemma Za {A B R:E} (ha:A<0) (hb:0<B)
    (hc:0<A*(A - 1)+B*(B - 1)*R^(B - A)):
    StrictConvexOn E (oc 0 R) (fun x:E=>x^A+x^B):=by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioc 0 R)
  · intro x hx
    have h:0<x:=hx.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch:=positivity)
  intro x hx
  have h:0<x:=hx.1
  have hg:0<A*(A - 1)+B*(B - 1)*x^(B - A):=by
    rcases le_total B 1 with hb' | hb'
    · exact hc.trans_le (add_le_add_right (mul_le_mul_of_nonpos_left
        (rpow_le_rpow h.le hx.2 (by linarith))
        (mul_nonpos_of_nonneg_of_nonpos hb.le (by linarith))) _)
    · exact add_pos_of_pos_of_nonneg (mul_pos_of_neg_of_neg ha (by linarith))
        (mul_nonneg (mul_nonneg hb.le (by linarith)) (rpow_nonneg h.le _))
  have hd:deriv (fun z:E=>z^A+z^B)=ᶠ[nhds x]
      fun z=>A*z^(A - 1)+B*z^(B - 1):=by
    filter_upwards [lt_mem_nhds h] with z hz
    exact ((hasDerivAt_rpow_const (p:=A) (Or.inl hz.ne')).add
      (hasDerivAt_rpow_const (p:=B) (Or.inl hz.ne'))).deriv
  change 0<deriv (deriv (fun z:E=>z^A+z^B)) x
  erw [hd.deriv_eq,(((hasDerivAt_rpow_const (p:=A-1) (Or.inl h.ne')).const_mul A).add
    ((hasDerivAt_rpow_const (p:=B-1) (Or.inl h.ne')).const_mul B)).deriv]
  have he:x^(B-1-1)=x^(B-A)*x^(A-1-1):=by
    rw[←rpow_add h]
    congr 1
    ring
  rw[he]
  convert mul_pos hg (rpow_pos_of_pos h (A-1-1)) using 1
  ring
def Curved (p q O M:E):Prop:=
  StrictConvexOn E (oc 0 (M^O)) (fun x:E=>x^(O⁻¹*(2/p-1))+x^(O⁻¹*(q/p-1)))
lemma curved_near {p O M:E} (hp:2< p) (hb:0<O) (hM:1≤M):
    ∀ᶠ q in nhds (p*(1+O)),Curved p q O M:=by
  let t:= p*(1+O)
  let A:=O⁻¹*(2/p-1)
  let B:=fun q:E=>O⁻¹*(q/p-1)
  have hp':0< p:=by linarith
  have hm:0<M^O:=rpow_pos_of_pos (zero_lt_one.trans_le hM) O
  have ha:A<0:=mul_neg_of_pos_of_neg (inv_pos.mpr hb)
    (sub_neg.mpr ((div_lt_one hp').mpr hp))
  have he:B t=1:=by
    dsimp [B,t]
    field_simp
    ring
  let F:=fun q:E=>A*(A-1)+B q*(B q-1)*(M^O)^(B q-A)
  have hB:Continuous B:=by unfold B; fun_prop
  have hf:Continuous F:=by unfold F; fun_prop (disch:=positivity)
  have hF:0<F t:=by
    simp only [F,he,sub_self,mul_zero,zero_mul,add_zero]
    exact mul_pos_of_neg_of_neg ha (by linarith)
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hF),
    hB.continuousAt.eventually (lt_mem_nhds (show 0<B t by rw [he]; exact zero_lt_one))]
      with q hq hq'
  exact Za ha hq' hq
end TF43
end
section
open TfcTf000.P2Mass renaming curvePrimitive→pr,layerCurve→lc,densityInteraction→dI,ballLayer→bl,ballRadius→br,heightSlope→hsL,heightMass→hsM,DensityDomain→Do,height→hF1,unitSlope→us
open TfcTf000 renaming lebesgue→vol,Profile→Pf,Parameters→Pr,coulombPairIntegrand→clI,Space→Sp
open MeasureTheory renaming IntegrableOn→Is,integral_const_mul→intCM,Integrable→Ib,setIntegral_congr_fun→intEq,integral_congr_ae→intAe,integrableOn_const→intC,integral_add→intAdd,integral_sub→intSub,integral_mul_const→intMC
open Set renaming indicator_of_mem→iY,indicator_of_notMem→iN
open Real renaming rpow_pos_of_pos→ rP,rpow_le_rpow→ rpLe,rpow_add→ rpAdd,rpow_mul→ rpMul,rpow_nonneg→ rN
/- Height calculus for densities with a jump,adapted from the TFC reference library
   243c7a8980cd5688cb28803d8a461ec88d290945 (Apache-2.0) via Tf005 and Tf021. -/
section
namespace HL
open TfcTf000 TfcTf000.P2Mass MeasureTheory Set
structure Slope (k:E→E):Prop where
 meas:Measurable k
 int:Is k (io (0:E) 1)
 mono:MonotoneOn k (io (0:E) 1)
 cont:ContinuousOn k (io (0:E) 1)
 lower:∃ L:E,0<L∧∀ s∈io (0:E) 1,L≤k s
structure Den (P:Pr) (Q:Pf P.N):Prop where
 dom:Do P Q
 meas:Measurable Q
 cont:ContinuousAt Q 0
 levels:NullPositiveLevels Q
 nn:∀ x,0≤Q x
 top:∀ x,Q x≤Q 0
 radial:∀ x y,‖x‖≤‖y‖→Q y≤Q x
 support:∃ R:E,0<R∧(∀ x,R≤‖x‖→Q x=0)∧ContinuousOn Q (mb 0 R)
end HL
end
section
namespace HL
open TfcTf000
lemma Zb {P:Pr} (hN:0<(P.N:E))
  {t:E} (ht:0< t):
  (t^P.N)^(1+P.alpha/(P.N:E))= t^((P.N:E)+P.alpha):=by
 rw[←rn,←rpMul ht.le]
 congr 1
 field_simp
lemma Zc {P:Pr} {u w:Pf P.N}
  (hu:GS P u) (hw:AdmissibleFunction P w) (hw0:NonzeroAE w):
  itn P w≤ itn P u *
   (eL P w/eL P u)^(1+P.alpha/(P.N:E)):=by
 have hCu:=hu.localEnergy_pos
 have hCw:=hw.localEnergy_pos hu.isAdmissible hw0
 have hN:=hu.isAdmissible.N_pos_real
 let t:=(eL P w/eL P u)^((P.N:E)⁻¹)
 have ht:0< t:=rP (div_pos hCw hCu) _
 have tN: t^P.N=eL P w/eL P u:=by
  rw[←rn]
  exact rir (div_pos hCw hCu).le hN.ne'
 have equal_cost:eL P (dil t⁻¹ w)=eL P u:=by
  rw[localEnergy_dilate P w (inv_pos.mpr ht),inv_pow,tN,inv_div]
  exact div_mul_cancel₀ _ hCw.ne'
 have h:=hu.interaction_le_of_localEnergy_eq (hw.dilate (inv_pos.mpr ht))
  (hw0.dilate (inv_pos.mpr ht)) equal_cost
 rw[interaction_dilate P w (inv_pos.mpr ht),Real.inv_rpow ht.le,←div_eq_inv_mul] at h
 rw[←tN,Zb hN ht]
 exact (div_le_iff₀ (rP ht _)).mp h
lemma Zd {P:Pr} {u:Pf P.N}
  (hu:GS P u) {t:E} (ht:0< t):
  itn P (dil t u)=itn P u *
   (eL P (dil t u)/eL P u)^(1+P.alpha/(P.N:E)):=by
 rw[localEnergy_dilate P u ht,mul_div_cancel_right₀ _ hu.localEnergy_pos.ne',
  Zb hu.isAdmissible.N_pos_real ht,interaction_dilate P u ht,mul_comm]
end HL
end
section
namespace HL
open TfcTf000 TfcTf000.P2Mass MeasureTheory Set
lemma Ze {C D u v w r:E} (hc:0<C) (hd:0<D)
  (hu:0<u) (hv:0<v) (hw:0<w) (hr:1<r)
  (hlt:w<(u+v)/2)
  (hineq:(D*(u/C)^r+D*(v/C)^r)/2≤D*(w/C)^r):False:=by
 have hcv:=convexOn_rpow (show 1≤r from hr.le)
 have hx:=hcv.2 (show u/C∈Ici (0:E) from (div_pos hu hc).le)
  (show v/C∈Ici (0:E) from (div_pos hv hc).le)
  (by norm_num:(0:E)≤1/2) (by norm_num:(0:E)≤1/2) (by norm_num)
 simp only [smul_eq_mul] at hx
 have hs:=rlt (div_pos hw hc).le
  (show w/C<1/2*(u/C)+1/2*(v/C) by
   rw[show 1/2*(u/C)+1/2*(v/C)=((u+v)/2)/C by ring]
   exact div_lt_div_of_pos_right hlt hc) (zero_lt_one.trans hr)
 have ht:=mul_lt_mul_of_pos_left (hs.trans_le hx) hd
 linarith only [ht,hineq]
lemma Zf {P:Pr} {u v w:Pf P.N} (hu:GS P u)
  (hv:GS P v) {s t:E} (hs:0< s) (ht:0< t)
  (hw:AdmissibleFunction P w) (hw0:NonzeroAE w)
  (hc:eL P w<(eL P (dil s u)+eL P (dil t v))/2)
  (hd:(itn P (dil s u)+itn P (dil t v))/2≤ itn P w):False:=by
 have hh:=hd.trans (Zc hu hw hw0)
 rw[Zd hu hs,Zd hv ht,
  ←hu.common_localEnergy hv,←hu.common_interaction hv] at hh
 exact Ze hu.localEnergy_pos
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
open TfcTf000 MeasureTheory Measure
lemma Zg {P:Pr} {u v:Pf P.N}
  (hu:GS P u) (hv:GS P v) {s t:E} (hs:0< s) (ht:0< t)
  (he:∀ᵐ x ∂vol P.N,|dil s u x|^P.p=|dil t v x|^P.p):
  u=ᵐ[vol P.N] v:=by
 have nonneg {w:Pf P.N} (hw:GS P w) {r:E} (hr:0<r):
   ∀ᵐ x ∂vol P.N,0≤dil r w x:=by
  have H:∀ᵐ x ∂(vl:Me (Sp P.N)),0≤w x:=hw.isSolution.2.1
  change ∀ᵐ x ∂(vl:Me (Sp P.N)),0≤w (r⁻¹ • x)
  exact (quasiMeasurePreserving_smul (vl:Me (Sp P.N)) (inv_ne_zero hr.ne')).ae
   (p:=fun y=>0≤w y) H
 have eq:dil s u=ᵐ[vol P.N] dil t v:=by
  filter_upwards [he,nonneg hu hs,nonneg hv ht] with x h up vp
  rw[abs_of_nonneg up,abs_of_nonneg vp] at h
  exact (Real.rpow_left_inj up vp hu.isAdmissible.p_pos.ne').mp h
 have mass:=massL2_congr_ae eq
 have pos:=hu.isPohozaevCompetitor.1.massL2_pos hu.isPohozaevCompetitor.2.1
 rw[massL2_dilate u hs,massL2_dilate v ht,←hu.common_massL2 hv] at mass
 have eqpow:=mul_right_cancel₀ pos.ne' mass
 have st: s= t:=(Real.rpow_left_inj hs.le ht.le hu.isAdmissible.N_pos_real.ne').mp
  (by simpa only [rn] using eqpow)
 subst t
 have eqv:∀ᵐ x ∂(vl:Me (Sp P.N)),dil s u x=dil s v x:=eq
 have undo:=(quasiMeasurePreserving_smul (vl:Me (Sp P.N)) hs.ne').ae
  (p:=fun y=>dil s u y=dil s v y) eqv
 filter_upwards [undo] with x hx
 simpa only [dil,smul_smul,inv_mul_cancel₀ hs.ne',one_smul] using hx
end HL
end
section
section
open MeasureTheory Set Filter TfcTf000 TfcTf000.P2Mass
open scoped Topology
namespace HL.JP
local instance (N:ℕ):(vol N).IsAddHaarMeasure:=by
 unfold vol
 infer_instance
lemma Zh {N:ℕ} {Q:Pf N}
  (hQ:Ib Q (vol N)) (hc0:ContinuousAt Q 0):
  StrictMonoOn (hsM Q) (cc 0 (Q 0)):=by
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
lemma Zi {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (_hcont:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0):
  SurjOn (hsM Q) (cc 0 (Q 0)) (cc 0 1):=by
 have hc:ContinuousOn (hsM Q) (cc 0 (Q 0)):=
  (heightMass_continuousOn hQ.2.1).mono (fun _ hx=>hx.1)
 have hiv:=intermediate_value_Icc hz0 hc
 rw[heightMass_zero hQ,heightMass_at_upper_bound hQ
  (allE hmx)] at hiv
 exact hiv
lemma height_mem {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0) {s:E} (hs: s∈cc 0 1):
  hF1 Q s∈cc 0 (Q 0):=
 Function.invFunOn_mem (JP.Zi hQ hc0 hz0 hmx hs)
lemma Zj {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0) {s:E} (hs: s∈cc 0 1):
  hsM Q (hF1 Q s)= s:=
 Function.invFunOn_eq (JP.Zi hQ hc0 hz0 hmx hs)
lemma Zk {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  {h:E} (hh:h∈cc 0 (Q 0)):hF1 Q (hsM Q h)=h:=
 (JP.Zh hQ.2.1 hc0).injOn.leftInvOn_invFunOn hh
lemma Zl {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0):
  StrictMonoOn (hF1 Q) (cc 0 1):=by
 intro s hs t ht hst
 by_contra! hrev
 have h:=(JP.Zh hQ.2.1 hc0).monotoneOn
  (JP.height_mem hQ hc0 hz0 hmx ht) (JP.height_mem hQ hc0 hz0 hmx hs) hrev
 rw[JP.Zj hQ hc0 hz0 hmx ht,
  JP.Zj hQ hc0 hz0 hmx hs] at h
 exact (not_le_of_gt hst) h
lemma Zm {N:ℕ} {Q:Pf N}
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
 have hFmeas:∀ᶠ t in 𝓝 h,AM (F t) (vol N):=
  allE (fun t=>clippedDensity_measurable hQ.1 t)
 have hFI:Ib (F h) (vol N):=clippedDensity_integrable hQ hh.le
 have hF'meas:AM F' (vol N):=
  aestronglyMeasurable_const.indicator hS'
 have hLip:∀ᵐ x ∂vol N,
   LipschitzOnWith (Real.nnabs (B x)) (fun t=>F t x) (Ioi (h/2)):=by
  apply allE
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
 have h:=JP.Zk hQ hc0 (show (0:E)∈cc 0 (Q 0) from ⟨le_rfl,hz0⟩)
 rw[heightMass_zero hQ] at h
 exact h
lemma Zn {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0):hF1 Q 1=Q 0:=by
 have h:=JP.Zk hQ hc0 (show Q 0∈cc 0 (Q 0) from ⟨hz0,le_rfl⟩)
 rw[heightMass_at_upper_bound hQ (allE hmx)] at h
 exact h
lemma Zo {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0) {s:E} (hs: s∈io 0 1):
  hF1 Q s∈io 0 (Q 0):=by
 have hmono:=JP.Zl hQ hc0 hz0 hmx
 have hlow:=hmono (show (0:E)∈cc 0 1 by norm_num) ⟨hs.1.le,hs.2.le⟩ hs.1
 have hupp:=hmono ⟨hs.1.le,hs.2.le⟩ (show (1:E)∈cc 0 1 by norm_num) hs.2
 rw[JP.atZero hQ hc0 hz0] at hlow
 rw[JP.Zn hQ hc0 hz0 hmx] at hupp
 exact ⟨hlow,hupp⟩
lemma Zp {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0):
  hF1 Q '' cc 0 1=cc 0 (Q 0):=by
 apply Set.Subset.antisymm
 · rintro _ ⟨s,hs,rfl⟩
   exact JP.height_mem hQ hc0 hz0 hmx hs
 · intro h hh
   refine ⟨hsM Q h,?_,JP.Zk hQ hc0 hh⟩
   exact ⟨heightMass_nonnegative hQ hh.1,heightMass_le_one hQ hh.1⟩
lemma Zq {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0) {s:E} (hs: s∈io 0 1):
  ContinuousAt (hF1 Q) s:=by
 apply (JP.Zl hQ hc0 hz0 hmx).continuousAt_of_image_mem_nhds
  (Icc_mem_nhds hs.1 hs.2)
 rw[JP.Zp hQ hc0 hz0 hmx]
 have hH:=JP.Zo hQ hc0 hz0 hmx hs
 exact Icc_mem_nhds hH.1 hH.2
lemma Zr {N:ℕ} {Q:Pf N}
  (hQ:Ib Q (vol N)) (hc0:ContinuousAt Q 0)
  {h:E} (hh:0<h) (htop:h<Q 0):
  0<(vol N).real {x | h<Q x}:=by
 let:(vol N).IsOpenPosMeasure:=by unfold vol; infer_instance
 have hpos:0<vol N {x | h<Q x}:=
  (vol N).measure_pos_of_mem_nhds (x:=(0:Sp N)) (hc0 (Ioi_mem_nhds htop))
 exact ENNReal.toReal_pos hpos.ne' (hQ.measure_gt_lt_top hh).ne
lemma Zs {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0) (hme:Measurable Q)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0) {s:E} (hs: s∈io 0 1)
  (hlevel:vol J.N {x | Q x=hF1 Q s}=0):
  HasDerivAt (hF1 Q)
   ((vol J.N).real {x | hF1 Q s<Q x})⁻¹ s:=by
 have hH:=JP.Zo hQ hc0 hz0 hmx hs
 apply HasDerivAt.of_local_left_inverse (JP.Zq hQ hc0 hz0 hmx hs)
  (JP.Zm hQ.2.1 hme hH.1 hlevel)
  (JP.Zr hQ.2.1 hc0 hH.1 hH.2).ne'
 filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
 exact JP.Zj hQ hc0 hz0 hmx ht
lemma Zt {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0):
  ContinuousOn (hF1 Q) (cc 0 1):=by
 let:CompactSpace (cc (0:E) (Q 0)):=isCompact_iff_compactSpace.mp isCompact_Icc
 let e:cc (0:E) (Q 0) ≃ cc (0:E) 1:=
  { toFun:=fun h=>⟨hsM Q h,
     ⟨heightMass_nonnegative hQ h.2.1,heightMass_le_one hQ h.2.1⟩⟩
    invFun:=fun s=>⟨hF1 Q s,JP.height_mem hQ hc0 hz0 hmx s.2⟩
    left_inv:=fun h=>by
     apply Subtype.ext
     exact JP.Zk hQ hc0 h.2
    right_inv:=fun s=>by
     apply Subtype.ext
     exact JP.Zj hQ hc0 hz0 hmx s.2 }
 have hc:Continuous e:=by
  have hcI:ContinuousOn (hsM Q) (cc 0 (Q 0)):=
   (heightMass_continuousOn hQ.2.1).mono (fun _ hx=>hx.1)
  have hcraw:=hcI.domRestrict
  exact hcraw.subtype_mk _
 have hi:Continuous e.symm:=hc.continuous_symm_of_equiv_compact_to_t2
 apply continuousOn_iff_continuous_domRestrict.mpr
 exact continuous_subtype_val.comp hi
lemma Zu {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0) (hme:Measurable Q)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0)
  (hlv:NullPositiveLevels Q) {s:E} (hs: s∈io 0 1):
  HasDerivAt (hF1 Q) (hsL Q s) s:=
 JP.Zs hQ hc0 hme hz0 hmx hs
  (hlv _ (JP.Zo hQ hc0 hz0 hmx hs))
lemma Zv {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0) (hme:Measurable Q)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0)
  (hlv:NullPositiveLevels Q):
  IntervalIntegrable (hsL Q) vl 0 1:=by
 apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
 · simpa only [uIcc_of_le (by norm_num:(0:E)≤1)] using
    JP.Zt hQ hc0 hz0 hmx
 · intro s hs
   simp only [min_eq_left (by norm_num:(0:E)≤1),
    max_eq_right (by norm_num:(0:E)≤1)] at hs
   exact JP.Zu hQ hc0 hme hz0 hmx hlv hs
 · intro s _
   exact heightSlope_nonnegative Q s
lemma Zw {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0) (hme:Measurable Q)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0)
  (hlv:NullPositiveLevels Q) {t:E} (ht: t∈cc 0 1):
  (∫ s in (0:E)..t,hsL Q s)=hF1 Q t:=by
 have hsub:cc (0:E) t ⊆ cc (0:E) 1:=fun _ hx=>⟨hx.1,hx.2.trans ht.2⟩
 have hint:IntervalIntegrable (hsL Q) vl 0 t:=
  (JP.Zv hQ hc0 hme hz0 hmx hlv).mono_set (by
   simpa only [uIcc_of_le ht.1,uIcc_of_le (by norm_num:(0:E)≤1)] using hsub)
 rw[intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
  ((JP.Zt hQ hc0 hz0 hmx).mono hsub)
  (fun s hs=>JP.Zu hQ hc0 hme hz0 hmx hlv
   ⟨hs.1,hs.2.trans_le ht.2⟩) hint,
  JP.atZero hQ hc0 hz0,sub_zero]
lemma Zx {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0):
  MonotoneOn (hsL Q) (io (0:E) 1):=by
 intro a ha b hb hab
 have hha:=JP.Zo hQ hc0 hz0 hmx ha
 have hhb:=JP.Zo hQ hc0 hz0 hmx hb
 have hh:=(JP.Zl hQ hc0 hz0 hmx).monotoneOn
  ⟨ha.1.le,ha.2.le⟩ ⟨hb.1.le,hb.2.le⟩ hab
 have hsubset:{x | hF1 Q b<Q x} ⊆ {x | hF1 Q a<Q x}:=
  fun x hx=>hh.trans_lt hx
 have hmeasure:=measureReal_mono hsubset (hQ.2.1.measure_gt_lt_top hha.1).ne
 unfold hsL
 exact (inv_le_inv₀ (JP.Zr hQ.2.1 hc0 hha.1 hha.2)
  (JP.Zr hQ.2.1 hc0 hhb.1 hhb.2)).mpr hmeasure
lemma Zy {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0):
  Measurable (us Q):=by
 have hmono:Monotone ((io (0:E) 1).domRestrict (hsL Q)):=by
  intro a b hab
  exact JP.Zx hQ hc0 hz0 hmx a.2 b.2 hab
 apply measurable_of_restrict_of_restrict_compl measurableSet_Ioo
 · have hEq:((io (0:E) 1).domRestrict (us Q))=
     ((io (0:E) 1).domRestrict (hsL Q)):=by
    funext s
    simp only [Set.domRestrict,us,iY s.2]
   rw[hEq]
   exact hmono.measurable
 · have heq:((io (0:E) 1)ᶜ).domRestrict (us Q)=
     (fun _:↥((io (0:E) 1)ᶜ)=>(0:E)):=by
    funext s
    exact iN s.2 _
   rw[heq]
   exact measurable_const
lemma Zz {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0) (hme:Measurable Q)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0)
  (hlv:NullPositiveLevels Q):
  Is (us Q) (io (0:E) 1):=by
 have hi:=(intervalIntegrable_iff_integrableOn_Ioo_of_le
  (by norm_num:(0:E)≤1)).mp
   (JP.Zv hQ hc0 hme hz0 hmx hlv)
 apply hi.congr
 filter_upwards [self_mem_ae_restrict (μ:=(vl:Me E)) measurableSet_Ioo] with s hs
 exact (iY hs (hsL Q)).symm
lemma ZA {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0)
  {R:E} (hR:0<R)
  (hsupport:∀ x,x ∉ mb (0:Sp J.N) R→Q x=0):
  0<((vol J.N).real (mb (0:Sp J.N) R))⁻¹∧
   ∀ s∈io (0:E) 1,
    ((vol J.N).real (mb (0:Sp J.N) R))⁻¹≤us Q s:=by
 have hVR:0<(vol J.N).real (mb (0:Sp J.N) R):=
  ENNReal.toReal_pos (Metric.measure_ball_pos (vol J.N) 0 hR).ne'
   mbt.ne
 refine ⟨inv_pos.mpr hVR,?_⟩
 intro s hs
 have hh:=JP.Zo hQ hc0 hz0 hmx hs
 have hVS:=JP.Zr hQ.2.1 hc0 hh.1 hh.2
 have hsubset:{x | hF1 Q s<Q x} ⊆ mb (0:Sp J.N) R:=by
  intro x hx
  by_contra hnot
  change hF1 Q s<Q x at hx
  rw[hsupport x hnot] at hx
  exact (not_lt_of_ge hh.1.le) hx
 have hvolume:=measureReal_mono (μ:=vol J.N) hsubset mbt.ne
 rw[us,iY hs]
 unfold hsL
 exact (inv_le_inv₀ hVR hVS).mpr hvolume
lemma ZB {N:ℕ} {Q:Pf N}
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
 have hFm:∀ᶠ t in 𝓝 h,AM (F t) (vol N):=
  allE fun t=>
   aestronglyMeasurable_const.indicator (measurableSet_lt measurable_const hme)
 have hbound:∀ᶠ t in 𝓝 h,∀ᵐ x ∂vol N,‖F t x‖≤B x:=by
  filter_upwards [eventually_gt_nhds (by linarith:h/2<h)] with t ht
  exact allE fun x=>by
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
lemma ZC {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0) (hme:Measurable Q)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0)
  (hlv:NullPositiveLevels Q) {s:E} (hs: s∈io 0 1):
  ContinuousAt (hsL Q) s:=by
 have hh:=JP.Zo hQ hc0 hz0 hmx hs
 have hV:=JP.ZB hQ.2.1 hme hh.1 (hlv _ hh)
 exact (hV.comp (JP.Zq hQ hc0 hz0 hmx hs)).inv₀
  (JP.Zr hQ.2.1 hc0 hh.1 hh.2).ne'
lemma ZD {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0) (hme:Measurable Q)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0)
  (hlv:NullPositiveLevels Q):
  ContinuousOn (us Q) (io (0:E) 1):=by
 intro s hs
 apply ContinuousAt.continuousWithinAt
 apply (JP.ZC hQ hc0 hme hz0 hmx hlv hs).congr_of_eventuallyEq
 filter_upwards [Ioo_mem_nhds hs.1 hs.2] with a ha
 exact iY ha _
lemma ZE {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0)
  {s:E} (hs: s∈io 0 1) {x:Sp J.N} (hx:0≤Q x):
  hF1 Q s<Q x ↔ s<hsM Q (Q x):=by
 have hxH:Q x∈cc 0 (Q 0):=⟨hx,hmx x⟩
 have hxS:hsM Q (Q x)∈cc 0 1:=
  ⟨heightMass_nonnegative hQ hx,heightMass_le_one hQ hx⟩
 constructor
 · intro hlt
   have h:=(JP.Zh hQ.2.1 hc0)
    (JP.height_mem hQ hc0 hz0 hmx ⟨hs.1.le,hs.2.le⟩) hxH hlt
   rwa [JP.Zj hQ hc0 hz0 hmx ⟨hs.1.le,hs.2.le⟩] at h
 · intro hlt
   have h:=(JP.Zl hQ hc0 hz0 hmx) ⟨hs.1.le,hs.2.le⟩ hxS hlt
   rwa [JP.Zk hQ hc0 hxH] at h
lemma ZF {J:Pr} {Q:Pf J.N}
  (hQ:Do J Q) (hc0:ContinuousAt Q 0) (hme:Measurable Q)
  (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0)
  (hlv:NullPositiveLevels Q) (x:Sp J.N) (hx:0≤Q x):
  heightLayerDensity Q x=Q x:=by
 let t:=hsM Q (Q x)
 have ht: t∈cc 0 1:=⟨heightMass_nonnegative hQ hx,heightMass_le_one hQ hx⟩
 unfold heightLayerDensity
 calc
  _=∫ s in io (0:E) 1,(Iio t).indicator (hsL Q) s:=by
   apply intEq measurableSet_Ioo
   intro s hs
   have heq:=JP.ZE hQ hc0 hz0 hmx hs hx
   simp only [Set.indicator,mem_Iio,heq, t]
  _=∫ s in io (0:E) t,hsL Q s:=by
   rw[setIntegral_indicator measurableSet_Iio]
   have hsets:io (0:E) 1 ∩ Iio t=io (0:E) t:=by
    ext s
    simp only [mem_inter_iff,mem_Ioo,mem_Iio]
    constructor
    · rintro ⟨⟨hs0,_⟩,hst⟩
      exact ⟨hs0,hst⟩
    · intro hs
      exact ⟨⟨hs.1,hs.2.trans_le ht.2⟩,hs.2⟩
   rw[hsets]
  _=∫ s in (0:E)..t,hsL Q s:=by
   rw[←iio,iol ht.1]
  _=hF1 Q t:=JP.Zw hQ hc0 hme hz0 hmx hlv ht
  _=Q x:=JP.Zk hQ hc0 ⟨hx,hmx x⟩
lemma ZG {J:Pr} {Q:Pf J.N}
  (hdom:Do J Q) (hc0:ContinuousAt Q 0)
  (hme:Measurable Q) (hz0:0≤Q 0) (hmx:∀ x,Q x≤Q 0)
  (hlv:NullPositiveLevels Q) {R:E} (hR:0<R)
  (hsupp:∀ x,R≤‖x‖→Q x=0):Slope (us Q):=by
 have hlower:=JP.ZA hdom hc0 hz0 hmx hR
  (fun x hx=>hsupp x (by simpa only [mB,dist_zero_right,not_lt] using hx))
 refine ⟨JP.Zy hdom hc0 hz0 hmx,
  JP.Zz hdom hc0 hme hz0 hmx hlv,?_,
  JP.ZD hdom hc0 hme hz0 hmx hlv,_,hlower.1,hlower.2⟩
 intro a ha b hb hab
 rw[us,iY ha,iY hb]
 exact JP.Zx hdom hc0 hz0 hmx ha hb hab
end HL.JP
namespace HL
lemma ZH {P:Pr} {Q:Pf P.N} (hs:Den P Q):
  Slope (us Q):=by
 obtain ⟨R,hR,hsupp,_⟩:=hs.support
 exact JP.ZG hs.dom hs.cont hs.meas (hs.nn 0) hs.top hs.levels hR hsupp
end HL
end
end
section
section
open MeasureTheory Set Filter TfcTf000 TfcTf000.P2Mass
open scoped Topology
namespace HL
lemma ZI {N:ℕ} {Q:Pf N} {R h:E}
  (hN:1≤N) (hinside:ContinuousOn Q (mb (0:Sp N) R))
  (hout:∀ x,R≤‖x‖→Q x=0)
  (hanti:∀ x y,‖x‖≤‖y‖→Q y≤Q x)
  (hh0:0<h) (hh:h<Q 0):
  ∃ r:E,0<r∧{x | h<Q x}=mb (0:Sp N) r:=by
 let e:=ReflectionCenter.axis (⟨0,hN⟩:Fin N)
 have he:‖e‖=1:=ReflectionCenter.axis_norm _
 have her (t:E) (ht:0≤ t):‖t • e‖= t:=by
  rw[norm_smul,he,mul_one,na,abs_of_nonneg ht]
 let U:={x:Sp N | h<Q x}
 have hin {x} (hx:x∈U):‖x‖<R:=by
  by_contra! hle
  change h<Q x at hx
  rw[hout x hle] at hx
  exact hh0.asymm hx
 have hopen:IsOpen U:=by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hx':x∈mb (0:Sp N) R:=by
   simpa only [mB,dist_zero_right] using hin hx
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
  rw[norm_smul,he,mul_one,na] at hlt
  exact (le_abs_self t).trans hlt.le
 have hslt {t:E} (ht: t∈S): t< sSup S:=by
  obtain ⟨ε,hε,hsub⟩:=Metric.mem_nhds_iff.mp (hS.mem_nhds ht)
  have hmem: t+ε/2∈mb t ε:=by
   simp only [mB,Real.dist_eq,add_sub_cancel_left,
    abs_of_nonneg (show 0≤ε/2 by linarith)]
   linarith
  exact (lt_csSup_iff hb ⟨0,hz0⟩).mpr ⟨_,hsub hmem,by linarith⟩
 refine ⟨sSup S,hslt hz0,?_⟩
 ext x
 simp only [mem_ofPred_eq,mB,dist_zero_right]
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
lemma ZJ {P:Pr} (hN:1≤P.N) {Q:Pf P.N}
  (hs:Den P Q):
  Slope (us Q)∧lc P.N (us Q)=ᵐ[vol P.N] Q:=by
 refine ⟨ZH hs,allE (fun x=>?_)⟩
 obtain ⟨R,_,hout,hinside⟩:=hs.support
 calc
  lc P.N (us Q) x=heightLayerDensity Q x:=by
   apply intEq measurableSet_Ioo
   intro s hmem
   have hh:=JP.Zo hs.dom hs.cont (hs.nn 0) hs.top hmem
   obtain ⟨r,hr,hset⟩:=ZI hN hinside hout hs.radial hh.1 hh.2
   have hm:(vol P.N).real (mb 0 r)=(hsL Q s)⁻¹:=by
    rw[←hset]
    simp only [hsL,inv_inv]
   have hpos:0<hsL Q s:=by
    rw[hsL,hset,ball_real_mass hr]
    exact inv_pos.mpr (mul_pos (pow_pos hr _) (unitBallMass_pos _))
   have hradius:=ballRadius_eq_of_ball_mass hN hpos hr hm
   have hx:hF1 Q s<Q x ↔ ‖x‖<br P.N (hsL Q s):=by
    rw[hradius]
    exact (Set.ext_iff.mp hset x).trans (by simp only [mB,dist_zero_right])
   simp only [bl,us,iY hmem,←hx]
  _=Q x:=JP.ZF hs.dom hs.cont hs.meas (hs.nn 0) hs.top hs.levels
   x (hs.nn x)
end HL
end
end
section
namespace HL
open TfcTf000 TfcTf000.P2Mass MeasureTheory Set Filter
open scoped ENNReal
section
lemma ZK {P:Pr} (hp:P.p≠0)
  {Q w:Pf P.N} (hQ:∀ᵐ x ∂vol P.N,Q x=|w x|^P.p):
  eL P w=(∫ x,(Q x)^(2/P.p) ∂vol P.N)/2 +
   (∫ x,(Q x)^(P.q/P.p) ∂vol P.N)/P.q∧
  itn P w=dI P Q:=by
 have hpow (r:E):∀ᵐ x ∂vol P.N,|w x|^r=(Q x)^(r/P.p):=by
  filter_upwards [hQ] with x hx
  rw[hx,←rpMul (abs_nonneg _),show P.p*(r/P.p)=r by field_simp]
 have h2:massL2 w=(∫ x,(Q x)^(2/P.p) ∂vol P.N):=by
  apply intAe
  filter_upwards [hpow 2] with x hx
  simpa only [Real.rpow_two] using hx
 have hq:Lq P.q w=(∫ x,(Q x)^(P.q/P.p) ∂vol P.N):=
  intAe (hpow P.q)
 refine ⟨by rw [eL,h2,hq],?_⟩
 have hpot (x:Sp P.N):potential P w x=densityPotential P Q x:=by
  apply intAe
  filter_upwards [hQ] with y hy
  rw[aw,hy]
 apply intAe
 filter_upwards [hQ] with x hx
 rw[hpot,aw,hx,mul_comm]
end
end HL
end
/- Compare radial densities using a power mean of height slopes. -/
section
section
namespace HG
open HL
open TfcTf000 TfcTf000.P2Mass TfcTf000.RadialBoundary
open TfcTf000.OriginalPositiveInverse MeasureTheory Set
open scoped ENNReal Topology
lemma ZL {P:Pr} {Q:Pf P.N} (hQ:Den P Q)
  {s:E} (hs: s∈cc 0 1):pr (us Q) s=hF1 Q s:=by
 calc
  _=∫ a in io (0:E) s,hsL Q a:=by
   apply intEq measurableSet_Ioo
   intro a ha
   exact iY (show a∈io (0:E) 1 from ⟨ha.1,ha.2.trans_le hs.2⟩) _
  _=∫ a in (0:E)..s,hsL Q a:=by
   rw[iol hs.1,iio]
  _=hF1 Q s:=HL.JP.Zw hQ.dom hQ.cont hQ.meas
   (hQ.nn 0) hQ.top hQ.levels hs
lemma ZM {P:Pr} {Q:Pf P.N} (hQ:Den P Q)
  {s:E} (hs: s∈io 0 1):pr (us Q) s<Q 0:=by
 rw[ZL hQ ⟨hs.1.le,hs.2.le⟩]
 exact (HL.JP.Zo hQ.dom hQ.cont (hQ.nn 0) hQ.top hs).2
lemma ZN {P:Pr} {u:Pf P.N}
  (hu:GS P u) (w:WeakRadialWitness u) {x y:Sp P.N}
  (h:‖x‖<‖y‖):potential P u y< potential P u x:=by
 let i:Fin P.N:=⟨0,hu.isAdmissible.N_pos⟩
 let θ:=ReflectionCenter.axis i
 have hθ:‖θ‖=1:=ReflectionCenter.axis_norm i
 have hn (z:Sp P.N):‖‖z‖ • θ‖=‖z‖:=by
  rw[norm_smul,na,abs_of_nonneg (norm_nonneg z),hθ,mul_one]
 rw[original_potential_same_norm hu.isSolution hu.isAdmissible w (hn y).symm,
  original_potential_same_norm hu.isSolution hu.isAdmissible w (hn x).symm]
 exact ground_potential_strictAntiOn_general hu w hθ (norm_nonneg _) (norm_nonneg _) h
lemma ZO {N:ℕ} {Q:Pf N} {R:E}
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
    (Me.addHaar_sphere_of_ne_zero (vol N) 0 hxne)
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
lemma ZP {N:ℕ} {Q:Pf N} {R:E}
  (hme:Measurable Q) (hnn:∀ x,0≤Q x) (hpeak:∀ x,Q x≤Q 0)
  (hout:∀ x,R≤‖x‖→Q x=0) (j:ℝ≥0∞):MemLp Q j (vol N):=by
 have hfinite:vol N (mb (0:Sp N) R)≠∞:=by
  unfold vol
  exact mbt.ne
 apply (memLp_indicator_const j measurableSet_ball.nullMeasurableSet (Q 0) (.inr hfinite)).mono'
  hme.aestronglyMeasurable
 apply allE
 intro x
 rw[na,abs_of_nonneg (hnn x)]
 by_cases hx:x∈mb (0:Sp N) R
 · simpa only [iY hx] using hpeak x
 · rw [iN hx,hout x (by simpa only [mB,dist_zero_right,not_lt] using hx)]
lemma ZQ {P:Pr} {u:Pf P.N}
  (hu:GS P u) (hp:2<P.p):0<Lq P.p u:=by
 refine lt_of_le_of_ne (localLq_nonneg _ _) ?_
 intro hz
 have hnn:(0:Pf P.N)≤ᵐ[vol P.N] aw P.p u:=
  allE (fun x=>rN (abs_nonneg (u x)) _)
 have hae:=(integral_eq_zero_iff_of_nonneg_ae hnn
  (density_integrable hu.isAdmissible hu.isSolution.1 hp)).mp hz.symm
 apply hu.isSolution.2.2.1
 filter_upwards [hae] with x hx
 exact abs_eq_zero.mp ((Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg (u x))).mp hx).1
lemma ZR {P:Pr} {u:Pf P.N} (hu:GS P u)
  (hp:2<P.p) (w:WeakRadialWitness u):
  ∃ t:E,0< t∧∃ Q:Pf P.N,Den P Q∧
   (∀ᵐ x ∂vol P.N,Q x=|dil t u x|^P.p)∧
   (∀ s∈io (0:E) 1,pr (us Q) s≤Q 0)∧
   Q 0=(LargeQ.innerProfile (params:=P) w 0*w.innerTrace w.supportRadius)^P.p:=by
 classical
 let M:=Lq P.p u
 have hM:0<M:=ZQ hu hp
 let t:=M⁻¹^((P.N:E)⁻¹)
 have ht:0< t:=rP (inv_pos.mpr hM) _
 have htp: t^P.N=M⁻¹:=Real.rpow_inv_natCast_pow (inv_nonneg.mpr hM.le)
  hu.isAdmissible.N_pos.ne'
 let C:Sp P.N→Sp P.N:=fun x=> t⁻¹ • x
 let v:=jgr (params:=P) w
 let Q:Pf P.N:=fun x=>v (C x)^P.p
 let R:= t*w.supportRadius
 have hR:0<R:=mul_pos ht (w.supportRadius_pos hu.isAdmissible hu.isSolution hp)
 have hn (x):‖C x‖=‖x‖/t:=by
  rw[show C x= t⁻¹ • x by rfl,norm_smul,na,abs_of_pos (inv_pos.mpr ht),
   div_eq_mul_inv,mul_comm]
 have scaled (x):‖C x‖<w.supportRadius ↔ ‖x‖<R:=by
  rw[hn,div_lt_iff₀ ht,mul_comm w.supportRadius t]
 have hcanonical:=ground_canonical_p_gt_two w hu hp
 have hmin (x) (hx:‖x‖<w.supportRadius):BoundaryScalar.jumpValue P.p P.q≤v x:=
  hcanonical.2.2.1 x hx
 have heq (x) (hx:‖x‖<w.supportRadius):BoundaryScalar.boundaryNonlinearity P.p P.q (v x)=
   potential P u x:=hcanonical.2.2.2 x hx
 have hvout (x) (hx:w.supportRadius≤‖x‖):v x=0:=by
  unfold v jgr
  exact iN (by simpa only [mB,dist_zero_right,not_lt] using hx) _
 have hvnn (x):0≤v x:=by
  by_cases hin:‖x‖<w.supportRadius
  · exact (jvp hp hu.isAdmissible.q_gt_p).le.trans (hmin x hin)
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
  apply rlt (hvnn _) _ hu.isAdmissible.p_pos
  apply (hm.lt_iff_lt (hmin _ yinside) (hmin _ xinside)).mp
  rw[heq _ yinside,heq _ xinside]
  exact ZN hu w ls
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
 have hmap:MapsTo C (mb 0 R) (mb 0 w.supportRadius):=by
  intro x hx
  simpa only [mB,dist_zero_right] using (scaled x).mpr
   (by simpa only [mB,dist_zero_right] using hx)
 have hc0:ContinuousOn Q (mb 0 R):=
  (Real.continuous_rpow_const hu.isAdmissible.p_pos.le).comp_continuousOn
   (hcanonical.2.1.comp hcontC.continuousOn hmap)
 have hme:Measurable Q:=by
  let B:=mb (0:Sp P.N) R
  have hpw:Measurable (B.piecewise Q (fun _=>0)):=
   hc0.measurable_piecewise continuousOn_const measurableSet_ball
  have hpweq:B.piecewise Q (fun _=>0)=Q:=by
   funext x
   by_cases hx:x∈B
   · simp [piecewise,hx]
   · have hr:R≤‖x‖:=by simpa only [B,mB,dist_zero_right,not_lt] using hx
     simp [piecewise,hx,hout x hr]
  rwa [hpweq] at hpw
 have hae:∀ᵐ x ∂vol P.N,Q x=|dil t u x|^P.p:=by
  have hh:=(Me.quasiMeasurePreserving_smul (vl:Me (Sp P.N))
   (inv_ne_zero ht.ne')).ae hcanonical.1
  filter_upwards [hh] with x hx
  change u (C x)=v (C x) at hx
  change v (C x)^P.p=|u (C x)|^P.p
  rw[hx,abs_of_nonneg (hvnn _)]
 have hsM:∫ x,Q x ∂vol P.N=1:=by
  calc
   _=Lq P.p (dil t u):=intAe hae
   _= t^P.N*M:=localLq_dilate P.p u ht
   _=1:=by rw [htp,inv_mul_cancel₀ hM.ne']
 have hlp:=ZP hme hnn hpeak hout
 have hgood:Den P Q:=⟨⟨allE hnn,memLp_one_iff_integrable.mp (hlp 1),
   hsM,hlp _⟩,hme,hc0.continuousAt (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self hR)),ZO hout hstrict,hnn,hpeak,hanti,
   R,hR,hout,hc0⟩
 refine ⟨t,ht,Q,hgood,hae,fun s hs=>(ZM hgood hs).le,?_⟩
 apply congrArg (fun a:E=>a^P.p)
 have hz:(0:Sp P.N)∈mb 0 w.supportRadius:=
  Metric.mem_ball_self (w.supportRadius_pos hu.isAdmissible hu.isSolution hp)
 rw[(w.jump_law_of_groundState hu hp).2.1]
 simp only [C,smul_zero,v,jgr,iY hz,LargeQ.innerProfile,smul_zero]
 exact (div_mul_cancel₀ _ (jvp hp hu.isAdmissible.q_gt_p).ne').symm
end HG
end
end
section
section
open MeasureTheory Set TfcTf000 TfcTf000.P2Mass
namespace HW
def pm (b x y:E):=((x^b+y^b)/2:E)^(b⁻¹)
def mix (b:E) (k l:E→E):=fun s=>pm b (k s) (l s)
def V (N:ℕ) (α:E) (x:Sp N):E:=
 ∫ y in mb (0:Sp N) 1,RK N α (x-y) ∂vol N
def ballD (N:ℕ) (α a b:E):E:=
 ∫ x,bl N (fun _=>a) 0 x *
  (∫ y,RK N α (x-y)*bl N (fun _=>b) 0 y ∂vol N) ∂vol N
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
lemma ZS (O:E) (hx:0<x) (hy:0<y):0< pm O x y:=
 rP (by positivity) _
lemma ZT (hb:0<O) (hx:0<x) (hy:0<y) (hxa:x≤a) (hyb:y≤b):
  pm O x y≤ pm O a b:=by
 exact rpLe (by positivity) (div_le_div_of_nonneg_right
  (add_le_add (rpLe hx.le hxa hb.le) (rpLe hy.le hyb hb.le))
   two_pos.le) (inv_pos.mpr hb).le
lemma ZU (hb:0<O) (hx:0<x):pm O x x=x:=by
 rw[pm,add_self_div_two,rri hx.le hb.ne']
lemma ZV (hb:0<O) (hb':O≤1) (hx:0<x) (hy:0<y):
  pm O x y≤(x+y)/2:=by
 have h:=(convexOn_rpow ((one_le_inv₀ hb).mpr hb')).2
  (show x^O∈Ici (0:E) by exact (rP hx _).le)
  (show y^O∈Ici (0:E) by exact (rP hy _).le)
  (show (0:E)≤1/2 by norm_num) (show (0:E)≤1/2 by norm_num) (by norm_num)
 simp only [smul_eq_mul,rri hx.le hb.ne',rri hy.le hb.ne'] at h
 convert h using 1
 · unfold pm; congr 1; ring
 · ring
lemma ZW (hb:0<O) (hb':O≤1) (ha:0<a) (hd:0<b)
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
 simp only [smul_eq_mul,rri (div_pos hx ha).le hb.ne',
  rri (div_pos hy hd).le hb.ne'] at h
 rw[rd hx.le ha.le,rd hy.le hd.le] at h
 have ht:=mul_le_mul_of_nonneg_left h (ZS O ha hd).le
 convert ht using 1
 · conv_rhs=>unfold pm; rw [←rmu (by positivity) (by positivity)]
   unfold pm
   congr 1
   field_simp
 · ring
variable {k l:E→E}
lemma ZX (hk:Slope k) {s:E} (hs: s∈io (0:E) 1):0<k s:=by
 obtain ⟨_,hp,h⟩:=hk.lower
 exact hp.trans_le (h s hs)
lemma mix_good (hb:0<O) (hb':O≤1) (hk:Slope k) (hl:Slope l):
  Slope (mix O k l):=by
 obtain ⟨x,hx,hkx⟩:=hk.lower
 obtain ⟨y,hy,hly⟩:=hl.lower
 have hme:Measurable (mix O k l):=
  (((hk.meas.pow_const O).add (hl.meas.pow_const O)).div_const _).pow_const _
 refine ⟨hme,?_,fun _ hu _ hv h=>ZT hb (ZX hk hu) (ZX hl hu)
  (hk.mono hu hv h) (hl.mono hu hv h),?_,_,ZS O hx hy,
  fun s hs=>ZT hb hx hy (hkx s hs) (hly s hs)⟩
 · apply ((hk.int.add hl.int).div_const 2).mono' hme.aestronglyMeasurable
   filter_upwards [self_mem_ae_restrict (μ:=(vl:Me E)) measurableSet_Ioo] with s hs
   have h:=ZX hk hs
   have h':=ZX hl hs
   rw[na,mix,abs_of_pos (ZS O h h')]
   exact ZV hb hb' h h'
 · exact (((hk.cont.rpow_const (fun _ _=>Or.inr hb.le)).add
    (hl.cont.rpow_const (fun _ _=>Or.inr hb.le))).div_const 2).rpow_const
     (fun _ _=>Or.inr (inv_pos.mpr hb).le)
lemma ZY (hb:0<O) (hb':O≤1) (hk:Slope k) (hl:Slope l)
  {s:E} (hs: s∈oc (0:E) 1)
  (ha:0< pr k s) (hd:0< pr l s):
  pr (mix O k l) s≤ pm O (pr k s) (pr l s):=by
 have hsub:io 0 s ⊆ io (0:E) 1:=fun _ h=>⟨h.1,h.2.trans_le hs.2⟩
 let a:=pr k s
 let b:=pr l s
 let A:=pm O a b*(a^O/(a^O+b^O))/a
 let B:=pm O a b*(b^O/(a^O+b^O))/b
 have ik:=(hk.int.mono_set hsub).const_mul A
 have il:=(hl.int.mono_set hsub).const_mul B
 refine (imo ((mix_good hb hb' hk hl).int.mono_set hsub)
  (ik.add il) measurableSet_Ioo (fun z hz=>ZW hb hb' ha hd
   (ZX hk (hsub hz)) (ZX hl (hsub hz)))).trans_eq ?_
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
section
namespace HW
open HL TfcTf000.P2Mass MeasureTheory Set Filter
open scoped Topology
lemma ZZ {k:E→E} (hk:Slope k) {s:E} (hs: s∈io (0:E) 1):
  HasDerivAt (pr k) (k s) s:=
 curvePrimitive_hasDerivAt hk.meas hk.int hs ((hk.cont s hs).continuousAt (Ioo_mem_nhds hs.1 hs.2))
lemma Xa {k:E→E} (hk:Slope k):
  StrictMonoOn (pr k) (cc (0:E) 1):=by
 apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (cpc hk.int)
 intro s hs
 rw[interior_Icc] at hs
 rw[(ZZ hk hs).deriv]
 exact ZX hk hs
lemma Xb {k l:E→E} (hk:Slope k) (hl:Slope l)
  {T t r:E} (_hT:0<T) (ht: t∈io (0:E) 1) (hr:r∈io (0:E) 1)
  (ekt:pr k t=T) (elr:pr l r=T)
  (hk0:∀ s∈io (0:E) t,k s=T/t) (hl0:∀ s∈io (0:E) r,l s=T/r)
  (hne:¬ EqOn k l (io (0:E) 1)):
  ∃ s∈io (0:E) 1,pr k s≠pr l s∧
   T< max (pr k s) (pr l s):=by
 by_contra hmiss
 have heq {s:E} (hs: s∈io (0:E) 1)
   (hm:T< max (pr k s) (pr l s)):
   pr k s=pr l s:=by
  by_contra hne'
  exact hmiss ⟨s,hs,hne',hm⟩
 have hkc {s:E} (hs: s∈io (0:E) 1) (hh: t< s):T< pr k s:=by
  rw[←ekt]
  exact Xa hk (isii ht) (isii hs) hh
 have htc: t=r:=by
  rcases lt_trichotomy t r with hh | hh | hh
  · have hi:=hkc hr hh
    exact (hi.ne' ((heq hr (hi.trans_le (le_max_left _ _))).trans elr)).elim
  · exact hh
  · have hi:T< pr l t:=elr ▸
     Xa hl (isii hr) (isii ht) hh
    exact (hi.ne (ekt.symm.trans (heq ht (hi.trans_le (le_max_right _ _))))).elim
 subst r
 have hpr {s:E} (hs: s∈io (0:E) 1):pr k s=pr l s:=by
  rcases le_or_gt s t with hb | hb
  · apply intEq measurableSet_Ioo
    intro a ha
    have hua:a∈io (0:E) t:=⟨ha.1,ha.2.trans_le hb⟩
    exact (hk0 a hua).trans (hl0 a hua).symm
  · exact heq hs ((hkc hs hb).trans_le (le_max_left _ _))
 apply hne
 intro s hs
 have hh:pr l=ᶠ[𝓝 s] pr k:=by
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
  exact (hpr hy).symm
 exact ((ZZ hk hs).congr_of_eventuallyEq hh).unique (ZZ hl hs)
end HW
end
end
section
open TfcTf000 TfcTf000.BoundaryScalar Set
namespace HW
variable {p q T x y O:E}
lemma Xc (hp:2< p) (hq: p<q):
  let T:=(jumpValue p q)^p
  0<T∧cost p q T=T*pres p q T T∧
  p-2≤(q-p)*T^((q-2)/p):=by
 have hj:=jvp hp hq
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
lemma Xd (hp:2< p) (hq: p<q) (ht:0<T)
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
   exact (dr (Or.inl hv.ne')).add
    (dr (Or.inl hv.ne'))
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
lemma press_pair (hp:2< p) (hq: p<q) (hb:0<O) {M:E} (hm:TF43.Curved p q O M)
  (hTM:T≤M) (hxm:x≤M) (hym:y≤M)
  (ht:0<T) (hj: p-2≤(q-p)*T^((q-2)/p))
  (hx:0<x) (hy:0<y) {z:E} (hz:z≤ pm O x y):
  pres p q T z≤(pres p q T x+pres p q T y)/2∧
  (x≠y→T< max x y→pres p q T z<(pres p q T x+pres p q T y)/2):=by
 have hu:0< p:=by linarith
 let X:=max T x
 let Y:=max T y
 have hX:0<X:=ht.trans_le (le_max_left _ _)
 have hY:0<Y:=ht.trans_le (le_max_left _ _)
 have hv:=Xd hp hq ht hj
  (hz.trans (ZT hb hx hy (le_max_right T x) (le_max_right T y)))
 have ht':T≤ pm O X Y:=(ZU hb ht).symm.le.trans
  (ZT hb ht ht (le_max_left _ _) (le_max_left _ _))
 by_cases he:X=Y
 · change pres p q T z≤ pres p q T (pm O X Y) at hv
   rw[he,ZU hb hY] at hv
   constructor
   · unfold pres at *
     rw[max_eq_right (show T≤Y from le_max_left _ _)] at hv
     change _≤((X^_+X^_)/p+(Y^_+Y^_)/p)/2
     rwa [he,add_self_div_two]
   · intro hne hmx
     unfold X Y at he
     rcases lt_max_iff.mp hmx with h|h<;>grind
 have h1:=hm.2
  (show X^O∈oc (0:E) (M^O) from ⟨rP hX _,rpLe hX.le (max_le hTM hxm) hb.le⟩)
  (show Y^O∈oc (0:E) (M^O) from ⟨rP hY _,rpLe hY.le (max_le hTM hym) hb.le⟩)
  (fun h=>he (by rw [←rri hX.le hb.ne',h,rri hY.le hb.ne']))
  (show (0:E)<1/2 by norm_num) (show (0:E)<1/2 by norm_num) (by norm_num)
 have heq:1/2*X^O+1/2*Y^O=(X^O+Y^O)/2:=by ring
 have hnn:0≤(X^O+Y^O)/2:=by positivity
 simp only [smul_eq_mul,heq,rpMul hnn,rpMul (rP hX O).le,
  rpMul (rP hY O).le,rri hX.le hb.ne',
  rri hY.le hb.ne'] at h1
 suffices hlt:pres p q T z<(pres p q T x+pres p q T y)/2 from
  ⟨hlt.le,fun _ _=>hlt⟩
 refine lt_of_le_of_lt hv ?_
 unfold pres
 rw[max_eq_right ht',←add_div,div_right_comm]
 apply div_lt_div_of_pos_right _ hu
 change (pm O X Y)^(2/p-1)+(pm O X Y)^(q/p-1)<
  ((X^(2/p-1)+X^(q/p-1))+(Y^(2/p-1)+Y^(q/p-1)))/2
 unfold pm
 linarith only [h1]
end HW
end
section
open Set MeasureTheory TfcTf000 TfcTf000.P2Mass HL
namespace HW
lemma Xe {p q O:E} (hp:2< p) (hq: p<q) (hb:0<O)
  (hb':O≤1) {M:E} (hm:TF43.Curved p q O M)
  {k l:E→E} (hk:Slope k) (hl:Slope l)
  (hkM:∀ s∈io (0:E) 1,pr k s≤M) (hlM:∀ s∈io (0:E) 1,pr l s≤M)
  {T t r:E} (hT:0<T) (hj: p-2≤(q-p)*T^((q-2)/p))
  (ht: t∈io (0:E) 1) (hr:r∈io (0:E) 1)
  (ekt:pr k t=T) (elr:pr l r=T)
  (hk0:∀ s∈io (0:E) t,k s=T/t) (hl0:∀ s∈io (0:E) r,l s=T/r)
  (hne:¬ EqOn k l (io (0:E) 1)):
  (∫ s in io (0:E) 1,pres p q T (pr (mix O k l) s))<
   ((∫ s in io (0:E) 1,pres p q T (pr k s))+
    (∫ s in io (0:E) 1,pres p q T (pr l s)))/2:=by
 let j:=mix O k l
 have h:=mix_good hb hb' hk hl
 let F (u:E→E) (s:E):=pres p q T (pr u s)
 let G (s:E):=(F k s+F l s)/2
 have fc {u:E→E} (hu:Slope u):ContinuousOn (F u) (cc (0:E) 1):=by
  have hc:=(continuousOn_const (c:=T)).sup (cpc hu.int)
  have hv (s:E):max T (pr u s)≠0:=(hT.trans_le (le_max_left _ _)).ne'
  exact ((hc.rpow_const (fun s _=>Or.inl (hv s))).add
   (hc.rpow_const (fun s _=>Or.inl (hv s)))).div_const p
 have fi {u:E→E} (hu:Slope u):Is (F u) (io (0:E) 1):=
  (fc hu).integrableOn_Icc.mono_set isii
 have gi:Is G (io (0:E) 1):=((fi hk).add (fi hl)).div_const 2
 have pos {u:E→E} (hu:Slope u) {s:E} (hs: s∈io (0:E) 1):
   0< pr u s:=by
  simpa only [curvePrimitive_zero] using Xa hu (left_mem_Icc.mpr zero_le_one)
   (isii hs) hs.1
 have pair (s:E) (hs: s∈io (0:E) 1):=
  press_pair hp hq hb hm (ekt ▸ hkM t ht) (hkM s hs) (hlM s hs) hT hj (pos hk hs) (pos hl hs)
   (ZY hb hb' hk hl ⟨hs.1,hs.2.le⟩ (pos hk hs) (pos hl hs))
 have he:F j≤ᵐ[vl.restrict (io (0:E) 1)] G:=by
  filter_upwards [self_mem_ae_restrict (μ:=(vl:Me E)) measurableSet_Ioo] with s hs
  exact (pair s hs).1
 have hlt:(∫ s in io (0:E) 1,F j s)<∫ s in io (0:E) 1,G s:=by
  refine (ima (fi h) gi he).lt_of_ne ?_
  intro heq
  have eqfg:=Me.eqOn_open_of_ae_eq (μ:=vl)
   ((integral_eq_iff_of_ae_le (fi h) gi he).1 heq) isOpen_Ioo
   ((fc h).mono isii)
   ((((fc hk).add (fc hl)).div_const 2).mono isii)
  obtain ⟨s,hs,hn,hh⟩:=Xb hk hl hT ht hr ekt elr hk0 hl0 hne
  exact ((pair s hs).2 hn hh).ne (eqfg hs)
 unfold G at hlt
 rw[integral_div,intAdd (fi hk) (fi hl)] at hlt
 exact hlt
lemma Xf {O T t r:E} (hb:0<O) (hb':O≤1)
  {k l:E→E} (hk:Slope k) (hl:Slope l) (hT:0<T)
  (ht: t∈io (0:E) 1) (hr:r∈io (0:E) 1)
  (hk0:∀ s∈io (0:E) t,k s=T/t) (hl0:∀ s∈io (0:E) r,l s=T/r):
  ∃ u∈io (0:E) 1,pr (mix O k l) u=T:=by
 have low {f:E→E} (hf:Slope f) {a:E} (ha:a∈io (0:E) 1)
   (hf0:∀ s∈io (0:E) a,f s=T/a) {s:E} (hs: s∈io (0:E) 1):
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
  have H:=imo (intC (C:=D) (by simp [vI]))
   h.int measurableSet_Ioo (fun s hs=>(ZU hb (hT.trans hD)).symm.le.trans
    (ZT hb (hT.trans hD) (hT.trans hD) ((min_le_left _ _).trans (low hk ht hk0 hs))
     ((min_le_right _ _).trans (low hl hr hl0 hs))))
  simpa [setIntegral_const,vio,pr] using H
 exact intermediate_value_Ioo zero_le_one (cpc h.int)
  (show T∈io _ _ from ⟨by rw [curvePrimitive_zero]; exact hT,H⟩)
end HW
end
section
section
namespace HW
open HL TfcTf000 TfcTf000.P2Mass TfcTf000.RadialBoundary
open TfcTf000.BoundaryScalar TfcTf000.LargeQ TfcTf000.OriginalPositiveInverse
open MeasureTheory Set Filter
lemma Xg {P:Pr} {u:Pf P.N} (hu:GS P u)
  (hp:2<P.p) (w:WeakRadialWitness u):jumpValue P.p P.q<
   innerProfile (params:=P) w 0*w.innerTrace w.supportRadius:=by
 let e:=ReflectionCenter.axis (⟨0,hu.isAdmissible.N_pos⟩:Fin P.N)
 have he:‖e‖=1:=ReflectionCenter.axis_norm _
 have hR:=w.supportRadius_pos hu.isAdmissible hu.isSolution hp
 have hj:=(w.jump_law_of_groundState hu hp).2.1
 have hjp:=jvp hp hu.isAdmissible.q_gt_p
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
lemma Xh {P:Pr} {u:Pf P.N} (hu:GS P u)
  (hp:2<P.p) (w:WeakRadialWitness u) {l:E} (hl:0<l)
  {Q:Pf P.N} (hQ:∀ᵐ x ∂vol P.N,Q x=|dil l u x|^P.p):
  ∀ᵐ x ∂vol P.N,Q x=0∨(jumpValue P.p P.q)^P.p≤Q x:=by
 have hc:=ground_canonical_p_gt_two w hu hp
 have hcanon:=(Me.quasiMeasurePreserving_smul (vl:Me (Sp P.N))
  (inv_ne_zero hl.ne')).ae hc.1
 have hj:=jvp hp hu.isAdmissible.q_gt_p
 filter_upwards [hQ,hcanon] with x hx hy
 let y:=l⁻¹ • x
 change u y=jgr (params:=P) w y at hy
 change Q x=|u y|^P.p at hx
 by_cases hin:‖y‖<w.supportRadius
 · right
   have hmin:=hc.2.2.1 y hin
   rw[hx,hy,abs_of_nonneg (hj.le.trans hmin)]
   exact rpLe hj.le hmin hu.isAdmissible.p_pos.le
 · left
   have hout:y ∉ mb 0 w.supportRadius:=by simpa using hin
   rw[hx,hy,jgr,iN hout,abs_zero,
    zr hu.isAdmissible.p_pos.ne']
lemma Xi {P:Pr} {Q:Pf P.N} (hQ:Den P Q)
  {T:E} (hT:0<T) (hpeak:T<Q 0)
  (hgap:∀ᵐ x ∂vol P.N,Q x=0∨T≤Q x):
  ∃ t∈io (0:E) 1,pr (us Q) t=T∧
   ∀ s∈io (0:E) t,us Q s=T/t:=by
 let t:=hsM Q T
 have hmono:=HL.JP.Zh hQ.dom.2.1 hQ.cont
 have hTmem:T∈cc 0 (Q 0):=⟨hT.le,hpeak.le⟩
 have ht0:0< t:=by
  have hh:=hmono (show (0:E)∈cc 0 (Q 0) from ⟨le_rfl,hQ.nn 0⟩) hTmem hT
  rwa [heightMass_zero hQ.dom] at hh
 have ht1: t<1:=by
  have hh:=hmono hTmem (show Q 0∈cc 0 (Q 0) from ⟨hQ.nn 0,le_rfl⟩) hpeak
  rwa [heightMass_at_upper_bound hQ.dom (allE hQ.top)] at hh
 have he:hF1 Q t=T:=HL.JP.Zk hQ.dom hQ.cont hTmem
 have hpr:pr (us Q) t=T:=
  (HG.ZL hQ ⟨ht0.le,ht1.le⟩).trans he
 let c:=((vol P.N).real {x | 0<Q x})⁻¹
 have hf (s:E) (hs: s∈io (0:E) t):us Q s=c:=by
  have hs': s∈io (0:E) 1:=⟨hs.1,hs.2.trans ht1⟩
  have hy:=(HL.JP.Zo hQ.dom hQ.cont (hQ.nn 0) hQ.top hs').1
  have hx:=HL.JP.Zl hQ.dom hQ.cont (hQ.nn 0) hQ.top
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
   t*c=∫ _ in io (0:E) t,c:=by
    rw[setIntegral_const,vio ht0.le,sub_zero,smul_eq_mul]
   _=pr (us Q) t:=
    intEq measurableSet_Ioo (fun a ha=>(hf a ha).symm)
   _=T:=hpr
 refine ⟨t,⟨ht0,ht1⟩,hpr,fun s hs=>(hf s hs).trans ?_⟩
 exact (eq_div_iff ht0.ne').mpr ((mul_comm c t).trans hprod)
lemma Xj {P:Pr} {u:Pf P.N} (hu:GS P u)
  (hp:2<P.p) (w:WeakRadialWitness u):
  ∃ l:E,0<l∧∃ k:E→E,Slope k∧
   (∀ᵐ x ∂vol P.N,lc P.N k x=|dil l u x|^P.p)∧
   (∀ s∈io (0:E) 1,pr k s≤
    (innerProfile (params:=P) w 0*w.innerTrace w.supportRadius)^P.p)∧
   ∃ t∈io (0:E) 1,pr k t=(jumpValue P.p P.q)^P.p∧
    ∀ s∈io (0:E) t,k s=(jumpValue P.p P.q)^P.p/t:=by
 obtain ⟨l,hl,Q,hQ,hσu,hmx,hpeak⟩:=HG.ZR hu hp w
 obtain ⟨hk,he⟩:=HL.ZJ hu.isAdmissible.1 hQ
 have hj:=jvp hp hu.isAdmissible.q_gt_p
 refine ⟨l,hl,us Q,hk,he.trans hσu,
  fun s hs=>(hmx s hs).trans_eq hpeak,Xi hQ (rP hj _) ?_
  (Xh hu hp w hl hσu)⟩
 rw[hpeak]
 exact rlt hj.le (Xg hu hp w) hu.isAdmissible.p_pos
end HW
end
end
section
section
namespace HW
open TfcTf000 TfcTf000.P2Mass MeasureTheory Set Filter
open scoped ENNReal
lemma Xk {P:Pr} (hP:P.IsAdmissible) (hp:2<P.p)
  {k:E→E} (hk:Measurable k) (hi:Is k (io (0:E) 1))
  {L:E} (hL:0<L) (hlower:∀ s∈io (0:E) 1,L≤k s):∃ w:Pf P.N,
   AdmissibleFunction P w∧NonzeroAE w∧
    (∀ᵐ x ∂vol P.N,lc P.N k x=|w x|^P.p):=by
 classical
 let _:FM (vol P.N):=by unfold vol; infer_instance
 let Q:=lc P.N k
 let H:=∫ s in io (0:E) 1,k s
 let w:Pf P.N:=fun x=>Q x^P.p⁻¹
 let B:=mb (0:Sp P.N) (br P.N L)
 have hpp:0<P.p:=by linarith
 have hb:=lbs (N:=P.N) hk hi hL hlower
 have dom:=layerCurve_densityDomain (params:=P) hP.1 hk hi hL hlower
 have hw_nn (x:Sp P.N):0≤w x:=rN (hb x).1 _
 have hw_meas:AM w (vol P.N):=
  (dom.2.1.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable
 have hw_mem (p:ℝ≥0∞):MemLp w p (vol P.N):=by
  have hc:=memLp_indicator_const (μ:=vol P.N) p (s:=B)
   measurableSet_ball.nullMeasurableSet (H^P.p⁻¹) (Or.inr mbt.ne)
  apply hc.mono' hw_meas
  apply allE
  intro x
  change ‖w x‖≤B.indicator (fun _=>H^P.p⁻¹) x
  rw[na,abs_of_nonneg (hw_nn x)]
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
 refine ⟨w,⟨hw_mem _,hw_mem _⟩,?_,allE hpow⟩
 intro he
 have hz0:∀ᵐ x ∂vol P.N,Q x=0:=by
  filter_upwards [he] with x hx
  change w x=0 at hx
  rw[hpow,hx,abs_zero,zr hpp.ne']
 have hz:=integral_eq_zero_of_ae hz0
 have hsM:(∫ x,Q x ∂vol P.N)=1:=dom.2.2.1
 linarith
lemma Xl (N:ℕ) {k:E→E} (hk:Measurable k)
  (hi:Is k (io (0:E) 1)) {L:E} (hL:0<L)
  (hl:∀ s∈io (0:E) 1,L≤k s) {m:E} (hm:0< m):
  Ib (fun x=>lc N k x^m) (vol N):=by
 let:SFinite (vol N):=by unfold vol; infer_instance
 let:FM (vol N):=by unfold vol; infer_instance
 let S:=mb (0:Sp N) (br N L)
 let H:=∫ s in io (0:E) 1,k s
 have hc:Ib (S.indicator (fun _=>H^m)) (vol N):=
  (intC mbt.ne).integrable_indicator measurableSet_ball
 have hs:Ib (lc N k) (vol N):=
  (ballLayer_integrable_prod (N:=N) hk hi hL hl).integral_prod_right
 apply hc.mono' ((hs.aemeasurable.pow_const m).aestronglyMeasurable)
 apply allE
 intro x
 have hx:=lbs (N:=N) hk hi hL hl x
 rw[na,abs_of_nonneg (rN hx.1 m)]
 by_cases hS:x∈S
 · rw [iY hS]
   exact rpLe hx.1 hx.2.1 hm.le
 · rw [iN hS,hx.2.2 hS,zr hm.ne']
lemma Xm {P:Pr} (hP:P.IsAdmissible) (hp:2<P.p)
  {k:E→E} (hk:Measurable k) (hi:Is k (io (0:E) 1)) {L:E}
  (hL:0<L) (hlo:∀ s∈io (0:E) 1,L≤k s) {u:Pf P.N}
  (hρ:∀ᵐ x ∂vol P.N,lc P.N k x=|u x|^P.p):
  eL P u=(∫ x,cost P.p P.q (lc P.N k x) ∂vol P.N)∧
  itn P u=dI P (lc P.N k):=by
 have hp':0<P.p:=by linarith
 obtain ⟨he,hD⟩:=HL.ZK hp'.ne' hρ
 refine ⟨?_,hD⟩
 have hc {m:E} (hm:0< m):=Xl P.N hk hi hL hlo hm
 rw[he]
 unfold cost
 rw[intAdd ((hc (div_pos two_pos hp')).div_const 2)
  ((hc (div_pos hP.q_pos hp')).div_const P.q),integral_div,integral_div]
end HW
end
end
section
section
namespace HW
open MeasureTheory Set TfcTf000 TfcTf000.P2Mass
lemma Xn {N:ℕ} {k:E→E}
  (hk:Measurable k) (hi:Is k (io (0:E) 1))
  (hpos:∀ a∈io (0:E) 1,0<k a) (x:Sp N):
  Is (fun a=>bl N k a x) (io (0:E) 1):=by
 have hm:AM (fun a=>bl N k a x)
   (vl.restrict (io (0:E) 1)):=
  ((ballLayer_measurable hk).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
 apply hi.mono' hm
 filter_upwards [self_mem_ae_restrict (μ:=(vl:Me E)) measurableSet_Ioo] with a ha
 unfold bl
 split_ifs
 · rw [na,abs_of_pos (hpos a ha)]
 · simpa only [norm_zero] using (hpos a ha).le
lemma Xo {N:ℕ} {k:E→E}
  (hk:Measurable k) (hi:Is k (io (0:E) 1))
  (hpos:∀ a∈io (0:E) 1,0<k a) {s:E} (hs: s∈io 0 1)
  (x:Sp N):
  lc N k x=(∫ a in io (0:E) s,bl N k a x) +
   ∫ a in io s 1,bl N k a x:=by
 have hrow:=Xn hk hi hpos x
 have hint:=(intervalIntegrable_iff_integrableOn_Ioo_of_le
  (by norm_num:(0:E)≤1)).mpr hrow
 have hleft:=hint.mono_set (by
  rw[uIcc_of_le hs.1.le,uIcc_of_le (by norm_num:(0:E)≤1)]
  exact fun a ha=>⟨ha.1,ha.2.trans hs.2.le⟩)
 have hright:=hint.mono_set (by
  rw[uIcc_of_le hs.2.le,uIcc_of_le (by norm_num:(0:E)≤1)]
  exact fun a ha=>⟨hs.1.le.trans ha.1,ha.2⟩)
 have hsplit:=intervalIntegral.integral_add_adjacent_intervals hleft hright
 simpa only [iol hs.1.le,
  iol hs.2.le,
  iol (by norm_num:(0:E)≤1),
  iio,lc] using hsplit.symm
lemma Xp {N:ℕ} {k:E→E}
  (hk:Measurable k) (hi:Is k (io (0:E) 1))
  (hpos:∀ a∈io (0:E) 1,0<k a) (hm:MonotoneOn k (io (0:E) 1))
  {s:E} (hs: s∈io 0 1) (x:Sp N):
  lc N k x - min (lc N k x) (pr k s)=
   ∫ a in io s 1,bl N k a x:=by
 rw[layerCurve_min_curvePrimitive hk hi hpos hm hs x]
 linarith only [Xo hk hi hpos hs x]
lemma Xq {N:ℕ} {k j:E→E}
  (hk:Measurable k) (hj:Measurable j)
  (hi:Is k (io (0:E) 1)) (hji:Is j (io (0:E) 1))
  (hp:∀ a∈io (0:E) 1,0<k a) (hjp:∀ a∈io (0:E) 1,0<j a)
  (hm:MonotoneOn k (io (0:E) 1)) (hjm:MonotoneOn j (io (0:E) 1))
  {s T:E} (hs: s∈io 0 1) (hks:pr k s=T) (hjs:pr j s=T)
  (he:EqOn k j (io s 1)) (x:Sp N):
  lc N k x - min (lc N k x) T=lc N j x - min (lc N j x) T:=by
 calc
  _=∫ a in io s 1,bl N k a x:=by rw [←hks,Xp hk hi hp hm hs]
  _=∫ a in io s 1,bl N j a x:=by
   apply intEq measurableSet_Ioo
   intro a ha
   simp only [bl,he ha]
  _=_:=by rw [←hjs,Xp hj hji hjp hjm hs]
lemma Xr {N:ℕ} {j:E→E} (hj:Measurable j)
  (hi:Is j (io (0:E) 1)) (hp:∀ a∈io (0:E) 1,0<j a)
  (hm:MonotoneOn j (io (0:E) 1)) {s T c:E} (hs: s∈io (0:E) 1)
  (hjs:pr j s=T) (hconst:∀ a∈io 0 s,j a=c) (x:Sp N):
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
lemma Xs {N:ℕ} (hN:1≤N) {k F d:E→E}
  (hk:HL.Slope k) (hF:∀ z,HasDerivAt F (d z) z)
  (hz0:F 0=0) (hd:∀ z,0<d z):
  Ib (fun x=>F (lc N k x)) (vol N)∧
   (∫ x,F (lc N k x) ∂vol N)=∫ s in io (0:E) 1,d (pr k s):=by
 let:FM (vol N):=by unfold vol; infer_instance
 obtain ⟨L,hL,hl⟩:=hk.lower
 have hpos (s) (hs: s∈io (0:E) 1):0<k s:=hL.trans_le (hl s hs)
 have hmono:=strictMono_of_hasDerivAt_pos hF hd
 have hcon:Continuous F:=continuous_iff_continuousAt.mpr fun z=>(hF z).continuousAt
 have hbase:=lbs (N:=N) hk.meas hk.int hL hl
 have hnn (x:Sp N):0≤F (lc N k x):=hz0 ▸ hmono.monotone (hbase x).1
 have hb (x:Sp N):F (lc N k x)≤F (pr k 1):=hmono.monotone (hbase x).2.1
 let S:=mb (0:Sp N) (br N L)
 have hiρ:Ib (lc N k) (vol N):=
  (layerCurve_densityDomain (params:=⟨N,1,2,4⟩) hN hk.meas hk.int hL hl).2.1
 have hint:Ib (fun x=>F (lc N k x)) (vol N):=by
  have hmajor:Ib (S.indicator (fun _=>F (pr k 1))) (vol N):=
   (intC mbt.ne).integrable_indicator measurableSet_ball
  apply hmajor.mono' (hcon.comp_aestronglyMeasurable hiρ.aestronglyMeasurable)
  apply allE
  intro x
  rw[na,abs_of_nonneg (hnn x)]
  by_cases hx:x∈S
  · simpa only [iY hx] using hb x
  · rw [iN hx,(hbase x).2.2 hx,hz0]
 refine ⟨hint,?_⟩
 have dH (s) (hs: s∈io (0:E) 1):HasDerivAt (fun a=>F (pr k a))
   (d (pr k s)*k s) s:=
  (hF _).comp s (curvePrimitive_hasDerivAt hk.meas hk.int hs
   ((hk.cont s hs).continuousAt (Ioo_mem_nhds hs.1 hs.2)))
 have Hc:=hcon.comp_continuousOn (cpc hk.int)
 have change:=integral_Icc_deriv_smul_of_deriv_nonneg
  (g:=fun z:E=>(vol N).real {x | z<F (lc N k x)}) Hc dH
  (fun s hs=>mul_nonneg (hd _).le (hpos s hs).le) (by norm_num:(0:E)≤1)
 simp only [Function.comp_apply] at change
 rw[curvePrimitive_zero,hz0,integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioo] at change
 rw[bounded_strict_layercake hint (allE hnn) (allE hb),←change]
 apply intEq measurableSet_Ioo
 intro s hs
 have he:{x | F (pr k s)<F (lc N k x)}=
   {x | pr k s<lc N k x}:=by ext x; exact hmono.lt_iff_lt
 dsimp only
 rw[he,layerCurve_superlevel_volume hN hk.meas hk.int hpos hk.mono hs
  ((hk.cont s hs).continuousAt (Ioo_mem_nhds hs.1 hs.2)),smul_eq_mul,mul_assoc,
  mul_inv_cancel₀ (hpos s hs).ne',mul_one]
def Xt (p q T z:E):=∫ a in (0:E)..z,pres p q T a
lemma Xu (p q:E) {T:E} (hT:0<T):Continuous (pres p q T):=by
 have hc:Continuous (fun x:E=>max T x):=continuous_const.max continuous_id
 exact ((hc.rpow_const (fun x=>Or.inl (hT.trans_le (le_max_left T x)).ne')).add
  (hc.rpow_const (fun x=>Or.inl (hT.trans_le (le_max_left T x)).ne'))).div_const p
lemma Xv (p q:E) {T:E} (hT:0<T) (z:E):
  HasDerivAt (Xt p q T) (pres p q T z) z:=by
 have hc:=Xu p q hT
 exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
  hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
lemma Xw (p q:E) {T z:E} (hz:0≤z) (hzt:z≤T):
  Xt p q T z=pres p q T T*z:=by
 change (∫ a in (0:E)..z,pres p q T a)=_
 calc
  _=∫ _ in (0:E)..z,pres p q T T:=by
   apply intervalIntegral.integral_congr_Ioo_of_le hz
   intro a ha
   simp [pres,max_eq_left (ha.2.le.trans hzt)]
  _=_:=by simp [mul_comm]
lemma Xx {p q T z:E} (hp:2< p) (hpq: p<q) (hT:0<T)
  (hTz:T≤z) (jump:cost p q T=T*pres p q T T):
  Xt p q T z=cost p q z:=by
 have p0:0< p:=by linarith
 have q0:0<q:=p0.trans hpq
 have hc:=Xu p q hT
 have dcost (a) (ha:T≤a):HasDerivAt (cost p q) (pres p q T a) a:=by
  have hap:=hT.trans_le ha
  convert ((dr (p:=2/p) (Or.inl hap.ne')).div_const 2).add
   ((dr (p:=q/p) (Or.inl hap.ne')).div_const q) using 1
  · rfl
  unfold pres
  rw[max_eq_right ha]
  field_simp
 have hi:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hTz
  (by intro a ha; exact (dcost a ha.1).continuousAt.continuousWithinAt)
  (fun a ha=>dcost a ha.1.le) (hc.intervalIntegrable T z)
 have hadj:=intervalIntegral.integral_add_adjacent_intervals (μ:=(vl:Me E)) (hc.intervalIntegrable 0 T)
  (hc.intervalIntegrable T z)
 calc
  Xt p q T z=Xt p q T T+(∫ a in T..z,pres p q T a):=hadj.symm
  _=cost p q z:=by rw [Xw _ _ hT.le le_rfl,hi]; linarith only [jump]
lemma Xy {p q T:E} (hp:0< p) (hT:0<T) (x:E):
  0< pres p q T x:=by
 have hm:0< max T x:=hT.trans_le (le_max_left _ _)
 exact div_pos (add_pos (rP hm _) (rP hm _)) hp
lemma Xz {p q T r y:E} (hp:2< p) (hpq: p<q) (hT:0<T)
  (jump:cost p q T=T*pres p q T T) (hr:0≤r)
  (he:r-min r T=y-min y T) (hc:min y T=0∨min y T=T):
  cost p q y=Xt p q T r+pres p q T T*(y-r):=by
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
   rw[ry,sub_self,mul_zero,add_zero,Xx hp hpq hT h.le jump]
 · have yy:y≤T:=by
    by_contra! hy
    rw[min_eq_left h,min_eq_right hy.le] at he
    linarith
   rw[min_eq_left yy] at hc
   rw[Xw _ _ hr h]
   rcases hc with hY|hY
   · rw [hY,hz]; ring
   · rw [hY,jump]; ring
lemma XA {p q T:E} {N:ℕ} (hN:1≤N) {k j:E→E}
  (hk:HL.Slope k) (hj:Measurable j) (hji:Is j (io (0:E) 1))
  {L:E} (hL:0<L) (hjl:∀ a∈io (0:E) 1,L≤j a)
  (hp:2< p) (hpq: p<q) (hT:0<T) (jump:cost p q T=T*pres p q T T)
  (he:∀ x,let r:=lc N k x; let y:=lc N j x;
   r-min r T=y-min y T∧(min y T=0∨min y T=T)):
  (∫ x,cost p q (lc N j x) ∂vol N)=∫ s in io (0:E) 1,
   pres p q T (pr k s):=by
 obtain ⟨L0,hL0,hkl⟩:=hk.lower
 let r:=lc N k
 let y:=lc N j
 let F:=Xt p q T
 have pp:0< p:=by linarith
 have hf0:F 0=0:=by simp [F,Xt]
 have hd:=Xv p q hT
 have hpositive:=Xy (q:=q) pp hT
 have htransform:=Xs hN hk hd hf0 hpositive
 have hn (x):=(lbs (N:=N) hk.meas hk.int hL0 hkl x).1
 have hur:Do (⟨N,1,2,4⟩:Pr) r:=layerCurve_densityDomain hN hk.meas hk.int hL0 hkl
 have huy:Do (⟨N,1,2,4⟩:Pr) y:=layerCurve_densityDomain hN hj hji hL hjl
 have hpoint (x):cost p q (y x)=F (r x)+pres p q T T*(y x-r x):=
  Xz hp hpq hT jump (hn x) (he x).1 (he x).2
 have hdif:Ib (fun x=>y x-r x) (vol N):=huy.2.1.sub hur.2.1
 have hint:Ib (fun x=>F (r x)) (vol N):=htransform.1
 calc
  _=∫ x,F (r x)+pres p q T T*(y x-r x) ∂vol N:=intAe (allE hpoint)
  _=∫ x,F (r x) ∂vol N:=by
   rw[intAdd hint (hdif.const_mul (pres p q T T)),intCM,
    intSub huy.2.1 hur.2.1,hur.2.2.1,huy.2.2.1,sub_self,mul_zero,add_zero]
  _=_:=htransform.2
lemma XB {p q T t:E} {N:ℕ} (hN:1≤N) {k:E→E} (hk:HL.Slope k)
  (ht: t∈io 0 1) (hT:pr k t=T) (hp:2< p) (hpq: p<q)
  (jump:cost p q T=T*pres p q T T):
  (∫ x,cost p q (lc N (cut t (T/t) k) x) ∂vol N)=
   ∫ s in io (0:E) 1,pres p q T (pr k s):=by
 classical
 let j:=cut t (T/t) k
 obtain ⟨L,hL,hkl⟩:=hk.lower
 have hsub:io (0:E) t ⊆ io 0 1:=fun _ ha=>⟨ha.1,ha.2.trans ht.2⟩
 have intconst (b:E):(∫ _ in io (0:E) t,b)=b*t:=by
  rw[setIntegral_const,vio ht.1.le,sub_zero,smul_eq_mul,mul_comm]
 have hcl:L≤T/t:=by
  apply (le_div_iff₀ ht.1).mpr
  rw[←hT,←intconst L]
  exact imo (intC (by simp [vI]))
   (hk.int.mono_set hsub) measurableSet_Ioo (fun a ha=>hkl a (hsub ha))
 have hcu:T/t≤k t:=by
  apply (div_le_iff₀ ht.1).mpr
  rw[←hT,←intconst (k t)]
  exact imo (hk.int.mono_set hsub) (intC (by simp [vI]))
   measurableSet_Ioo (fun a ha=>hk.mono (hsub ha) ht ha.2.le)
 have hjm:Measurable j:=measurable_const.piecewise measurableSet_Iio hk.meas
 have hjc:Is (fun _:E=>T/t) (io (0:E) 1):=
  intC (by simp [vI])
 have hji:Is j (io (0:E) 1):=
  Ib.piecewise measurableSet_Iio.nullMeasurableSet hjc.integrableOn hk.int.integrableOn
 have hjl (s) (hs: s∈io (0:E) 1):L≤j s:=by
  by_cases hst: s< t
  · simpa [j,cut,hst] using hcl
  · simpa [j,cut,hst] using hkl s hs
 have hjMono:MonotoneOn j (io (0:E) 1):=by
  intro a ha b hb hab
  by_cases hbt:b< t
  · simp [j,cut,hbt,hab.trans_lt hbt]
  · by_cases hat:a< t
    · simpa [j,cut,hat,hbt] using hcu.trans (hk.mono ht hb (le_of_not_gt hbt))
    · simpa [j,cut,hat,hbt] using hk.mono ha hb hab
 have hconst (a) (ha:a∈io (0:E) t):j a=T/t:=by simp [j,cut,ha.2]
 have hjs:pr j t=T:=by
  calc
   _=∫ _ in io (0:E) t,T/t:=intEq measurableSet_Ioo hconst
   _=_:=by rw [intconst,div_mul_cancel₀ _ ht.1.ne']
 have hTpos:0<T:=by simpa only [zero_mul] using (lt_div_iff₀ ht.1).mp (hL.trans_le hcl)
 have hpj (s) (hs: s∈io (0:E) 1):0<j s:=hL.trans_le (hjl s hs)
 apply XA hN hk hjm hji hL hjl hp hpq hTpos jump
 intro x
 refine ⟨Xq hk.meas hjm hk.int hji (fun a ha=>hL.trans_le (hkl a ha)) hpj hk.mono
   hjMono ht hT hjs ?_ x,Xr hjm hji hpj hjMono ht hjs hconst x⟩
 intro a ha
 simp [j,cut,not_lt_of_gt ha.1]
lemma XC {p q T t:E} {N:ℕ} (hN:1≤N) {k:E→E} (hk:HL.Slope k)
  (ht: t∈io 0 1) (hT:pr k t=T) (hp:2< p) (hpq: p<q)
  (jump:cost p q T=T*pres p q T T) (hflat:∀ a∈io 0 t,k a=T/t):
  (∫ x,cost p q (lc N k x) ∂vol N)=
   ∫ s in io (0:E) 1,pres p q T (pr k s):=by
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
   intAe (allE fun x=>congrArg (cost p q) (he x))
  _=_:=XB hN hk ht hT hp hpq jump
end HW
end
end
section
namespace HW.MS
def XD (r c:E):E:=1+r^2-2*r*c
lemma XE {r c:E} (hr:0≤r) (hr1:r<1) (hc:c≤1):
  0<XD r c:=by
 unfold XD
 nlinarith [mul_le_mul_of_nonneg_left hc hr,sq_pos_of_pos (sub_pos.mpr hr1)]
def XF (ν r d:E):E:=
 (1+ν)*d^(-ν)+ν*(1-r^2)*d^(-ν-1)
lemma XG {ν r c:E} (hd:0<XD r c):
  (1+2*ν)*(XD r c)^(-ν)
   +r*((-ν)*(XD r c)^(-ν-1)*(2*r-2*c))=XF ν r (XD r c):=by
 have h:(XD r c)^(-ν)=(XD r c)^(-ν-1)*XD r c:=by
  simpa only [sub_add_cancel] using Real.rpow_add_one hd.ne' (-ν-1)
 unfold XF
 rw[h]
 unfold XD
 ring
lemma XH {ν r c:E} (hν:0<ν) (hr:0≤r) (hr1:r<1)
  (hc:0≤c) (hc1:c≤1):
  (1+2*ν)*((XD r (-c))^(-ν)-(XD r c)^(-ν)) +
   r*((-ν)*(XD r (-c))^(-ν-1)*(2*r+2*c) -
     (-ν)*(XD r c)^(-ν-1)*(2*r-2*c))≤0:=by
 have h₁:=XE hr hr1 hc1
 have h₂:=XE (c:=-c) hr hr1 (by linarith)
 have ord:XD r c≤XD r (-c):=by
  unfold XD
  nlinarith only [mul_nonneg hr hc]
 have mono:XF ν r (XD r (-c))≤XF ν r (XD r c):=by
  unfold XF
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos h₁ ord (by linarith)
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg hν.le (by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr1.le)]))
    exact Real.rpow_le_rpow_of_nonpos h₁ ord (by linarith)
 linarith only [mono,XG (ν:=ν) h₁,XG (ν:=ν) h₂]
end HW.MS
namespace HW.MS
open Set MeasureTheory
def XI (L u x:E):E:=(x^2+u^2)^(-L/2)
def XJ (L c u r:E):E:=
 ∫ s in (-c-r)..(c-r),XI L u s
def XK (L c r:E):E:=
 (XD r (-c))^(-(L/2)) - (XD r c)^(-(L/2))
def XL (L c r:E):E:=
 (-(L/2))*(XD r (-c))^(-(L/2)-1)*(2*r+2*c) -
 (-(L/2))*(XD r c)^(-(L/2)-1)*(2*r-2*c)
lemma XM {L c u:E} (hc:0≤c) (hcu:c^2+u^2=1)
  (hint:IntervalIntegrable (XI L u) vl (-2) 2)
  {r:E} (hr:0≤r) (hr1:r<1):
  HasDerivAt (XJ L c u) (XK L c r) r:=by
 have hc1:c≤1:=by nlinarith [sq_nonneg u]
 have d₁:0<XD r c:=XE hr hr1 hc1
 have d₂:0<XD r (-c):=XE hr hr1 (by linarith)
 have e₁:(c-r)^2+u^2=XD r c:=by unfold XD; nlinarith only [hcu]
 have e₂:(-c-r)^2+u^2=XD r (-c):=by unfold XD; nlinarith only [hcu]
 have bound:IntervalIntegrable (XI L u) vl (-c-r) (c-r):=by
  apply hint.mono_set
  rw[uIcc_of_le (show -c-r≤c-r by linarith),uIcc_of_le (by norm_num:(-2:E)≤2)]
  exact Icc_subset_Icc (by linarith) (by linarith)
 have meas:Measurable (XI L u):=by unfold XI; fun_prop
 have cont {x:E} (hx:0<x^2+u^2):ContinuousAt (XI L u) x:=
  ((continuousAt_id.pow 2).add continuousAt_const).rpow_const (Or.inl hx.ne')
 have H:=intervalIntegral.integral_hasFDerivAt bound
  meas.stronglyMeasurable.stronglyMeasurableAtFilter meas.stronglyMeasurable.stronglyMeasurableAtFilter
  (cont (e₂ ▸ d₂)) (cont (e₁ ▸ d₁))
 have ends:HasDerivAt (fun y:E=>(-c-y,c-y)) (-1,-1) r:=
  ((hasDerivAt_id r).const_sub (-c)).prodMk ((hasDerivAt_id r).const_sub c)
 have H':=H.comp_hasDerivAt r ends
 convert H' using 1
 · rfl
 · simp [XK,XI,e₁,e₂,neg_div]
   ring
lemma XN {L c:E} (hc:0≤c) (hc1:c≤1)
  {r:E} (hr:0≤r) (hr1:r<1):
  HasDerivAt (XK L c) (XL L c r) r:=by
 have D (c:E):HasDerivAt (fun r=>XD r c) (2*r-2*c) r:=by
  convert (((hasDerivAt_pow 2 r).const_add 1).sub
   (((hasDerivAt_id r).const_mul 2).mul_const c)) using 1
  · rfl
  · simp
 have DS (c:E) (h:c≤1):=(D c).rpow_const (p:=-(L/2))
  (Or.inl (XE hr hr1 h).ne')
 have H:=(DS (-c) (by linarith)).sub (DS c hc1)
 convert H using 1
 · rfl
 · unfold XL
   ring
end HW.MS
namespace HW.MS
open Set
lemma XO {L z:E} (hL:0<L) (hz:0≤z) (hz1:z<1) (W B G:E→E)
  (hW:∀ r,0≤r→ r<1→HasDerivAt W (B r) r)
  (hB:∀ r,0≤r→ r<1→HasDerivAt B (G r) r)
  (neg:∀ r,0≤r→ r<1→(1+L)*B r+r*G r≤0):
  ConcaveOn E (oc 0 1) (fun t:E=> t*W (z*t^(L⁻¹))):=by
 let R:=fun t:E=>z*t^(L⁻¹)
 let D:=fun t:E=>z*(L⁻¹*t^(L⁻¹-1))
 have dR {t:E} (ht:0< t):HasDerivAt R (D t) t:=
  (dr (Or.inl ht.ne')).const_mul z
 have hRD {t:E} (ht:0< t): t*D t=R t/L:=by
  have pow: t^(L⁻¹)=t^(L⁻¹-1)*t:=by
   simpa only [sub_add_cancel] using Real.rpow_add_one ht.ne' (L⁻¹-1)
  dsimp [R,D]
  rw[pow]
  ring
 have good {t:E} (ht: t∈oc (0:E) 1):0≤R t∧R t<1:=by
  have hpow:=rpLe ht.1.le ht.2 (inv_nonneg.mpr hL.le)
  rw[Real.one_rpow] at hpow
  exact ⟨mul_nonneg hz (rN ht.1.le _),
   lt_of_le_of_lt (show z*t^(L⁻¹)≤z by nlinarith only [mul_le_mul_of_nonneg_left hpow hz]) hz1⟩
 let F':=fun t=>W (R t)+(R t/L)*B (R t)
 let F'':=fun t=>(D t/L)*((1+L)*B (R t)+R t*G (R t))
 have deriv₁ {t:E} (ht: t∈oc (0:E) 1):
   HasDerivAt (fun s=> s*W (R s)) (F' t) t:=by
  have H:=(hasDerivAt_id t).mul ((hW _ (good ht).1 (good ht).2).comp t (dR ht.1))
  convert H using 1
  · rfl
  · unfold F'
    dsimp
    rw[←hRD ht.1]
    ring
 have deriv₂ {t:E} (ht: t∈oc (0:E) 1):HasDerivAt F' (F'' t) t:=by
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
lemma XP {L c u:E} (hl:0<L) (hc:0≤c) (hcu:c^2+u^2=1) (hu:0≤u)
  (hint:IntervalIntegrable (fun s:E=>(s^2+u^2)^(-L/2)) vl (-2) 2)
  (z:E) (hz:0≤z) (hz':z<1):ConcaveOn E (oc 0 1)
   (fun t:E=> t*∫ s in (-c-z*t^(L⁻¹))..(c-z*t^(L⁻¹)),(s^2+u^2)^(-L/2)):=by
 have hsquare:0≤u^2:=by simpa only [pow_two] using mul_nonneg hu hu
 have hc1:c≤1:=by
  by_contra! bad
  linarith only [one_lt_pow₀ bad (by decide:(2:ℕ)≠0),hsquare,hcu]
 apply XO hl hz hz' (XJ L c u) (XK L c) (XL L c)
  (fun _ hr hlt=>XM hc hcu hint hr hlt)
  (fun _ hr hlt=>XN hc hc1 hr hlt)
 intro r hr hlt
 have H:=XH (show 0<L/2 by positivity) hr hlt hc hc1
 simpa only [MS.XK,MS.XL,
  show (2:E)*(L/2)=L by ring] using H
end HW
end
section
section
open MeasureTheory Set Filter TfcTf000 TfcTf000.P2Mass TfcTf000.HalfspacePolarization
open scoped InnerProductSpace
namespace HW
local instance (N:ℕ):SFinite (vol N):=by unfold vol; infer_instance
local instance (N:ℕ):(vol N).IsNegInvariant:=by unfold vol; infer_instance
local instance (N:ℕ):(vol N).IsAddLeftInvariant:=by unfold vol; infer_instance
def XQ {N:ℕ} (α R:E) (x:Sp N):Pf N:=
 (mb (0:Sp N) R).indicator (fun y=>RK N α (x-y))
lemma XR {N:ℕ} (hN:1≤N) {α:E} (ha:0<α) (hα:α<N)
  (R:E) (x:Sp N):Ib (XQ α R x) (vol N):=by
 let S:=mb (0:Sp N) (‖x‖+R)
 have hS:=((rieszKernel_integrableOn_ball hN ha hα (‖x‖+R)).integrable_indicator
  measurableSet_ball).comp_sub_left x
 apply (hS.indicator (s:=mb 0 R) measurableSet_ball).congr
 filter_upwards with y
 by_cases hy:y∈mb (0:Sp N) R
 · have hn:‖y‖<R:=by simpa using hy
   have hs:x-y∈mb (0:Sp N) (‖x‖+R):=by
    simpa using (norm_sub_le x y).trans_lt (add_lt_add_right hn ‖x‖)
   simp [XQ,hy,hs]
 · simp [XQ,hy]
lemma XS {N:ℕ} (α:E) {x y:Sp N} (hn:‖x‖=‖y‖):
  V N α x=V N α y:=by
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
 rw[←iind measurableSet_ball,←iind measurableSet_ball]
 change (∫ z,XQ α 1 x z ∂_)=∫ z,XQ α 1 y z ∂_
 rw[←(reflection_measurePreserving n 0).integral_comp (reflection_measurableEmbedding n 0)
  (XQ α 1 x)]
 apply intAe
 filter_upwards with z
 have he:reflection n 0 z∈mb (0:Sp N) 1 ↔ z∈mb 0 1:=by
  simp [hnorm]
 by_cases hz:z∈mb (0:Sp N) 1
 · simp only [XQ,iY hz,iY (he.mpr hz)]
   rw[←PolarizationOrbit.kernel_reflection_left,hs]
 · simp only [XQ,iN hz,iN (mt he.mp hz)]
def flat {N:ℕ} (α d R:E) (w:E × Sp N):=
 XQ α R (coordinateInsert N d 0) ((coordinateSplit N).symm w)
lemma XT {N:ℕ} {α:E} (ha:0<α) (hα:α<N+1)
  (d R:E):Ib (flat (N:=N) α d R) (vl.prod (vol N)):=by
 apply ((coordinateSplit_measurePreserving N).symm.integrable_comp_emb
  (coordinateSplit N).symm.measurableEmbedding).mpr
 exact XR (by omega) ha (by simpa using hα) R _
def XU {N:ℕ} (α d:E) (y:Sp N):=
 ∫ s:E,flat α d 1 (s,y)
lemma XV {N:ℕ} {α:E} (ha:0<α) (hα:α<N+1) (d:E):
  Ib (XU (N:=N) α d) (vol N):=
 (XT ha hα d 1).integral_prod_right
lemma XW {N:ℕ} {α:E} (ha:0<α) (hα:α<N+1) (d:E):
  V (N+1) α (coordinateInsert N d 0)=∫ y,XU α d y ∂vol N:=by
 unfold V
 rw[←iind measurableSet_ball]
 calc
  _=∫ w:E × Sp N,flat α d 1 w ∂vl.prod (vol N):=
   ((coordinateSplit_measurePreserving N).symm.integral_comp' _).symm
  _=_:=integral_prod_symm _ (XT ha hα _ _)
def XX {N:ℕ} (α:E) (u s:E):=
 (s^2+u^2)^(-(((N:E)+1)-α)/2)
lemma XY {N:ℕ} {α:E} (hα:α<N+1) (d s:E) (y:Sp N):
  RK (N+1) α (coordinateInsert N d 0 - coordinateInsert N s y)=
   rieszConstant (N+1) α*XX (N:=N) α ‖y‖ (s-d):=by
 rw[rieszKernel_eq_norm_rpow (by exact_mod_cast hα:α<((N+1:ℕ):E))]
 dsimp only
 rw[norm_sub_rev,coordinateInsert_sub_axis]
 congr 1
 unfold XX
 rw[←coordinateInsert_norm_sq,←Real.rpow_natCast_mul (norm_nonneg _) 2]
 push_cast
 ring_nf
def XZ {N:ℕ} (y:Sp N):=Real.sqrt (1-‖y‖^2)
lemma Ya {N:ℕ} (s:E) (y:Sp N):
  coordinateInsert N s y∈mb 0 1 ↔ s∈io (-XZ y) (XZ y):=by
 have h:‖coordinateInsert N s y‖<1 ↔ s^2<1-‖y‖^2:=by
  rw[←sq_lt_sq₀ (norm_nonneg _) (zero_le_one),coordinateInsert_norm_sq]
  constructor<;>intro h<;>linarith
 simp only [mB,dist_zero_right,h,mem_Ioo,XZ,←abs_lt]
 rw[Real.lt_sqrt (abs_nonneg _),sq_abs]
lemma Yb {N:ℕ} {α:E} (hα:α<N+1) (d:E) (y:Sp N):
  XU α d y=rieszConstant (N+1) α *
   ∫ s in (-XZ y-d)..(XZ y-d),XX (N:=N) α ‖y‖ s:=by
 classical
 have hfun:(fun s:E=>flat α d 1 (s,y))=
   (io (-XZ y) (XZ y)).indicator
    (fun s=>rieszConstant (N+1) α*XX (N:=N) α ‖y‖ (s-d)):=by
  funext s
  simp only [flat,XQ,coordinateSplit_symm_apply]
  by_cases hs: s∈io (-XZ y) (XZ y)
  · simp only [iY hs,iY ((Ya s y).mpr hs),XY hα]
  · simp only [iN hs,iN (mt (Ya s y).mp hs)]
 unfold XU
 rw[hfun,iind measurableSet_Ioo,intCM,←iio,
  ←iol (neg_le_self (show 0≤XZ y from Real.sqrt_nonneg _)),
  intervalIntegral.integral_comp_sub_right]
lemma Yc {N:ℕ} {α:E} (ha:0<α) (hα:α<N+1):
  ∀ᵐ y ∂vol N,‖y‖<1→
   IntervalIntegrable (XX (N:=N) α ‖y‖) vl (-2) 2:=by
 have hC:=rieszConstant_pos ha (by exact_mod_cast hα:α<((N+1:ℕ):E))
 filter_upwards [(XT ha hα 0 4).prod_left_ae] with y hy hy1
 apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num:(-2:E)≤2)).mpr
 apply (hy.integrableOn.const_mul (rieszConstant (N+1) α)⁻¹).congr
 apply ae_restrict_of_forall_mem measurableSet_Ioc
 intro s hs
 have hmem:coordinateInsert N s y∈mb 0 4:=by
  rw[mB,dist_zero_right,←sq_lt_sq₀ (norm_nonneg _) (by norm_num:0≤(4:E)),
   coordinateInsert_norm_sq]
  nlinarith [hs.1,hs.2,mul_nonneg (by linarith [hs.1]:0≤ s+2)
   (by linarith [hs.2]:0≤2-s),norm_nonneg y,sq_nonneg (1-‖y‖),
   mul_nonneg (norm_nonneg y) (sub_nonneg.mpr hy1.le)]
 simp only [flat,coordinateSplit_symm_apply,XQ,iY hmem,
  XY hα,sub_zero]
 field_simp [hC.ne']
lemma Yd {N:ℕ} {α z:E} (ha:0<α) (hα:α<N+1)
  (hz:0≤z) (hz':z<1):∀ᵐ y ∂vol N,ConcaveOn E (oc 0 1)
   (fun t:E=> t*XU α (z*t^(((N:E)+1-α)⁻¹)) y):=by
 filter_upwards [Yc ha hα] with y hy
 by_cases hu:‖y‖<1
 · have hc:0≤XZ y:=Real.sqrt_nonneg _
   have hw:XZ y^2+‖y‖^2=1:=by
    rw[XZ,Real.sq_sqrt (by nlinarith [sq_le_sq₀ (norm_nonneg y) zero_le_one |>.mpr hu.le])]
    ring
   have hs:=XP (sub_pos.mpr hα) hc hw (norm_nonneg y) (hy hu) z hz hz'
   have hc':=rieszConstant_pos ha (by exact_mod_cast hα:α<((N+1:ℕ):E))
   apply (hs.smul hc'.le).congr
   intro t ht
   simp only [smul_eq_mul,Yb hα,XX]
   ring
 · have hw:XZ y=0:=by
    apply Real.sqrt_eq_zero_of_nonpos
    have hy':=le_of_not_gt hu
    nlinarith [sq_le_sq₀ zero_le_one (norm_nonneg y) |>.mpr hy']
   apply (concaveOn_const (c:=(0:E)) (convex_Ioc (0:E) 1)).congr
   intro t ht
   simp [Yb hα,hw]
lemma Ye {N:ℕ} {α z:E} (ha:0<α) (hα:α<N+1)
  (hz:0≤z) (hz':z<1):
  ConcaveOn E (oc 0 1) (fun t:E=>
   t*V (N+1) α (coordinateInsert N (z*t^(((N:E)+1-α)⁻¹)) 0)):=by
 let D:=fun t:E=>z*t^(((N:E)+1-α)⁻¹)
 let F:=fun t (y:Sp N)=> t*XU α (D t) y
 have hF (t:E):Ib (F t) (vol N):=(XV ha hα (D t)).const_mul _
 have he (t:E): t*V (N+1) α (coordinateInsert N (D t) 0)=
   ∫ y,F t y ∂vol N:=by rw [XW ha hα,←intCM]
 refine ⟨convex_Ioc _ _,?_⟩
 intro x hx y hy a b ha' hb hab
 change a*(x*V (N+1) α (coordinateInsert N (D x) 0)) +
   b*(y*V (N+1) α (coordinateInsert N (D y) 0))≤
   (a*x+b*y)*V (N+1) α (coordinateInsert N (D (a*x+b*y)) 0)
 rw[he,he,he,←intCM,←intCM,
  ←intAdd ((hF x).const_mul _) ((hF y).const_mul _)]
 apply ima (((hF x).const_mul _).add ((hF y).const_mul _)) (hF _)
 filter_upwards [Yd ha hα hz hz'] with v hv
 exact hv.2 hx hy ha' hb hab
lemma Yf {N:ℕ} (hN:1≤N) {α:E} (ha:0<α) (haN:α<N)
  {x:Sp N} (hx:‖x‖<1):
  ConcaveOn E (oc 0 1) (fun t:E=> t*V N α (t^(((N:E)-α)⁻¹) • x)):=by
 cases N with
 | zero=>omega
 | succ N=>
   push_cast at haN ⊢
   apply (Ye ha haN (norm_nonneg x) hx).congr
   intro t ht
   apply congrArg (t*·)
   apply XS
   rw[norm_smul,na,abs_of_nonneg (rN ht.1.le _)]
   have h:=coordinateInsert_norm_sq N (‖x‖*t^(((N:E)+1-α)⁻¹)) 0
   simp only [norm_zero,zero_pow (by decide:(2:ℕ)≠0),add_zero] at h
   apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (rN ht.1.le _) (norm_nonneg x))).mp
   rw[h,mul_comm ‖x‖]
end HW
end
end
section
section
open TfcTf000 TfcTf000.P2Mass MeasureTheory Set
open scoped Pointwise
namespace HW
lemma Yg {N:ℕ} {α:E} (hN:1≤N) (ha:0<α) (haN:α<N):
  Continuous (V N α):=by
 let v:Pf N:=fun _=>1
 have h:=(LargeQ.profileKernel_row_and_continuous hN ha haN (p:=1) zero_le_one
  (v:=v) continuousOn_const).2
 convert h using 1
 funext x
 unfold V LargeQ.profileKernel SmallSetInteraction.densityPotential
 rw[←iind measurableSet_ball]
 congr 1
 funext y
 by_cases hy:y∈mb (0:Sp N) 1
 · simp [LargeQ.profileDensity,Endpoint.unitBall,aw,v,hy]
 · simp [LargeQ.profileDensity,Endpoint.unitBall,hy]
lemma VInt {N:ℕ} {α:E} (hN:1≤N) (ha:0<α)
  (haN:α<N) (t:E):
  Is (fun x=>V N α (t • x)) (mb (0:Sp N) 1) (vol N):=by
 let _:FM (vol N):=by unfold vol; infer_instance
 exact (((Yg hN ha haN).comp (continuous_const_smul t)).continuousOn.integrableOn_compact
  (μ:=vol N) (isCompact_closedBall (0:Sp N) 1)).mono_set Metric.ball_subset_closedBall
lemma Yh {N:ℕ} {r:E} (hr:0<r) (f:Sp N→E):
  (∫ x in mb 0 r,f x ∂vol N)=
  r^N*(∫ x in mb 0 1,f (r • x) ∂vol N):=by
 have h:=Me.setIntegral_comp_smul_of_pos (vl:Me (Sp N)) f
  (mb 0 1) hr
 rw[smul_ball hr.ne',smul_zero,na,abs_of_pos hr,mul_one,
  finrank_euclideanSpace_fin,smul_eq_mul] at h
 unfold vol
 rw[h,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),one_mul]
lemma Yi {N:ℕ} (a:E) (f:Sp N→E):
  (∫ x,bl N (fun _=>a) 0 x*f x ∂vol N)=
  a*∫ x in mb 0 (br N a),f x ∂vol N:=by
 rw[←intCM,←iind measurableSet_ball]
 apply intAe
 filter_upwards [] with x
 by_cases hx:‖x‖<br N a
 · simp [bl,indicator,mB,dist_zero_right,hx]
 · simp [bl,indicator,mB,dist_zero_right,hx]
lemma Yj {N:ℕ} (hN:1≤N) {a:E} (ha:0<a):
  a*(br N a)^N=(ubm N)⁻¹:=by
 have hn:(N:E)≠0:=by exact_mod_cast (show N≠0 by omega)
 rw[br,←rn,←rpMul (mul_pos (unitBallMass_pos _) ha).le,
  show -(N:E)⁻¹*N=-1 by field_simp,Real.rpow_neg_one]
 field_simp [ha.ne',(unitBallMass_pos N).ne']
lemma Yk {N:ℕ} {α a b:E} (hN:1≤N) (ha:0<α)
  (haN:α<N) (ha':0<a) (hb':0<b):
  let O:=1-α/(N:E)
  let L:=(N:E)-α
  ballD N α a b=(ubm N)^O/(ubm N)^2*b^O*
   (∫ x in mb (0:Sp N) 1,V N α ((b^O/a^O)^(L⁻¹) • x) ∂vol N):=by
 dsimp only
 let O:=1-α/(N:E)
 let L:=(N:E)-α
 let r:=br N a
 let s:=br N b
 have hr:0<r:=ballRadius_pos ha'
 have hs:0< s:=ballRadius_pos hb'
 have hU:=unitBallMass_pos N
 have hn:(N:E)≠0:=(ha.trans haN).ne'
 have hL:0<L:=sub_pos.mpr haN
 have hβ:-(N:E)⁻¹*(α-N)=O:=by dsimp only [O]; field_simp; ring
 have he:O*L⁻¹=(N:E)⁻¹:=by
  change (1-α/N)*((N:E)-α)⁻¹=_
  field_simp [sub_ne_zero.mpr haN.ne']
 have hratio:(b^O/a^O)^(L⁻¹)=r/s:=by
  rw[←rd hb'.le ha'.le,←rpMul (div_pos hb' ha').le,he,
   rd hb'.le ha'.le]
  dsimp only [r,s,br]
  rw[rmu hU.le ha'.le,rmu hU.le hb'.le,
   rneg hU.le,rneg ha'.le,rneg hb'.le]
  field_simp [(rP hU (N:E)⁻¹).ne',
   (rP ha' (N:E)⁻¹).ne',(rP hb' (N:E)⁻¹).ne']
 have hsK: s^(α-(N:E))=(ubm N)^O*b^O:=by
  dsimp only [s,br]
  rw[←rpMul (mul_pos hU hb').le,hβ,rmu hU.le hb'.le]
 have row (x:Sp N):
   (∫ y,RK N α (r • x-y)*bl N (fun _=>b) 0 y ∂vol N)=
   (b*s^N*s^(α-(N:E)))*V N α ((r/s) • x):=by
  simp_rw [mul_comm (RK N α _)]
  rw[Yi,Yh hs]
  have hk (y:Sp N):RK N α (r • x - s • y)=
    s^(α-(N:E))*RK N α ((r/s) • x-y):=by
   rw[←rieszKernel_smul α hs,smul_sub,smul_smul,show s*(r/s)=r by field_simp]
  simp_rw [hk]
  rw[intCM,V]
  ring
 unfold ballD
 rw[Yi,Yh hr]
 simp_rw [row]
 rw[intCM]
 change a*(r^N*((b*s^N*s^(α-(N:E)))*_))=(ubm N)^O/(ubm N)^2*b^O*_
 rw[hratio]
 have hrc:a*r^N=(ubm N)⁻¹:=Yj hN ha'
 have hsc:b*s^N=(ubm N)⁻¹:=Yj hN hb'
 rw[←mul_assoc a,hrc,hsc,hsK]
 ring
end HW
end
end
section
section
open TfcTf000 TfcTf000.P2Mass MeasureTheory Set
namespace HW
def massG (N:ℕ) (α x y:E):=
 ballD N α (x^((1-α/N)⁻¹)) (y^((1-α/N)⁻¹))
lemma Yl {f:E→E} (hf:ConcaveOn E (oc 0 1) f):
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
 have h:=hf.2 (show x.2/x.1∈oc 0 1 from ⟨div_pos hx.1 h1x,(div_le_one h1x).mpr hx.2⟩)
  (show y.2/y.1∈oc 0 1 from ⟨div_pos hy.1 h1y,(div_le_one h1y).mpr hy.2⟩)
  (div_nonneg (mul_nonneg ha h1x.le) hZ.le) (div_nonneg (mul_nonneg hb h1y.le) hZ.le)
  (show a*x.1/Z+b*y.1/Z=1 by rw [←add_div,div_self hZ.ne'])
 simp only [smul_eq_mul] at h
 rw[show a*x.1/Z*(x.2/x.1)+b*y.1/Z*(y.2/y.1)=(a*x.2+b*y.2)/Z by
  field_simp [h1x.ne',h1y.ne',hZ.ne']] at h
 change a*(x.1*f (x.2/x.1))+b*(y.1*f (y.2/y.1))≤Z*f ((a*x.2+b*y.2)/Z)
 have h':=mul_le_mul_of_nonneg_left h hZ.le
 convert h' using 1
 field_simp [hZ.ne']
def Ym (N:ℕ) (α t:E):=
 ∫ x in mb (0:Sp N) 1, t*V N α (t^(((N:E)-α)⁻¹) • x) ∂vol N
lemma Yn {N:ℕ} {α x y:E} (hN:1≤N) (ha:0<α)
  (haN:α<N) (hx:0<x) (hy:0<y):
  massG N α x y=((ubm N)^(1-α/N)/(ubm N)^2) *
   (x*Ym N α (y/x)):=by
 let O:=1-α/(N:E)
 have hn:=ha.trans haN
 have hβ:0<O:=sub_pos.mpr ((div_lt_one hn).mpr haN)
 have h:=Yk hN ha haN (rP hx O⁻¹) (rP hy O⁻¹)
 change massG N α x y=(ubm N)^O/(ubm N)^2*
  (y^O⁻¹)^O*(∫ x' in mb (0:Sp N) 1,
   V N α ((((y^O⁻¹)^O/(x^O⁻¹)^O)^(((N:E)-α)⁻¹)) • x') ∂vol N) at h
 simp only [rir hx.le hβ.ne',rir hy.le hβ.ne'] at h
 rw[h,Ym,intCM]
 dsimp only [O]
 field_simp [hx.ne']
lemma Yo {N:ℕ} {α:E} (hN:1≤N) (ha:0<α) (haN:α<N)
  (hv:∀ x∈mb (0:Sp N) 1,ConcaveOn E (oc 0 1)
   (fun t:E=> t*V N α (t^(((N:E)-α)⁻¹) • x))):
  ConcaveOn E {z:E × E | 0<z.2∧z.2≤z.1} (fun z=>massG N α z.1 z.2):=by
 have hint (t:E):Is (fun x=> t*V N α (t^(((N:E)-α)⁻¹) • x))
   (mb 0 1) (vol N):=(VInt hN ha haN _).const_mul t
 have hav:ConcaveOn E (oc 0 1) (Ym N α):=by
  refine ⟨convex_Ioc ..,?_⟩
  intro t ht u hu a b ha hb hab
  simp only [smul_eq_mul,Ym]
  rw[←intCM,←intCM,←intAdd ((hint t).const_mul a) ((hint u).const_mul b)]
  apply imo (((hint t).const_mul a).add ((hint u).const_mul b))
   (hint (a*t+b*u)) measurableSet_ball
  intro x hx
  exact (hv x hx).2 ht hu ha hb hab
 let C:=(ubm N)^(1-α/N)/(ubm N)^2
 have hc:0≤C:=div_nonneg (rN (unitBallMass_pos N).le _) (sq_nonneg _)
 have h:=(Yl hav).smul hc
 apply h.congr
 intro z hz
 exact (Yn hN ha haN (hz.1.trans_le hz.2) hz.1).symm
lemma Yp {N:ℕ} {α:E} (hN:1≤N) (ha:0<α) (haN:α<N):
  ConcaveOn E {z:E × E | 0<z.2∧z.2≤z.1} (fun z=>massG N α z.1 z.2):=
 Yo hN ha haN fun _ hx=>
  Yf hN ha haN (by simpa only [mB,dist_zero_right] using hx)
end HW
end
end
section
section
open MeasureTheory Set Filter TfcTf000 TfcTf000.P2Mass
namespace HW.Ordinary
private abbrev ρ (N:ℕ) (a:E):=bl N (fun _=>a) 0
private abbrev μ (N:ℕ):=(vol N).prod (vol N)
private abbrev τ:Me E:=vl.restrict (Ioi 0)
local instance (N:ℕ):SFinite (vol N):=by unfold vol; infer_instance
lemma Yq {P:Pr} (hP:P.IsAdmissible) (a b:E):
  Ib (clI P (ρ P.N a) (ρ P.N b)) (μ P.N):=by
 let R:=br P.N a
 let S:=br P.N b
 have hw:AdmissibleFunction P (ballIndicator P.N S):=
  ⟨ballIndicator_memLp _ _ _,ballIndicator_memLp _ _ _⟩
 have eq:aw P.p (ballIndicator P.N S)=ballIndicator P.N S:=by
  funext x
  by_cases hx:x∈mb (0:Sp P.N) S<;>
   simp [aw,ballIndicator,hx,zr hP.p_pos.ne']
 have h:=hw.ball_riesz_product_integrable hP R
 rw[eq] at h
 apply (h.const_mul (a*b)).congr
 exact allE fun z=>by
  simp only [clI,ρ,bl,ballIndicator,indicator,mB,
   dist_zero_right,R,S]
  split_ifs<;>ring
def krow (P:Pr) (a b:E) (p:(Sp P.N × Sp P.N) × E):E:=
 (ρ P.N a p.1.1*ρ P.N b p.1.2)*rieszDistanceRow P.N P.alpha ‖p.1.1-p.1.2‖ p.2
lemma Yr {P:Pr} (hP:P.IsAdmissible)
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
  apply (Me.ae_prod_iff_ae_ae
   (isClosed_eq (continuous_fst.sub continuous_snd) continuous_const).measurableSet.compl).mpr
  exact allE fun x=>by
   have h:∀ᵐ y ∂vol P.N,y≠x:=by
    simpa only [vol] using (vl:Me (Sp P.N)).ae_ne x
   exact h.mono fun y hy e=>hy (sub_eq_zero.mp e).symm
 have nonneg (v:E) (hv:0<v) (x:Sp P.N):0≤ρ P.N v x:=by
  unfold ρ bl
  split<;>positivity
 apply (integrable_prod_iff meas.aestronglyMeasurable).mpr
 refine ⟨?_,?_⟩
 · filter_upwards [nz] with z hz
   exact (rieszDistanceRow_integrable hP.alpha_lt_N (norm_pos_iff.mpr hz)).const_mul (ρ P.N a z.1*ρ P.N b z.2)
 · apply (Yq hP a b).congr
   filter_upwards [rieszKernel_eq_distance_row_integral_ae hP.1 hP.alpha_lt_N] with z eq
   calc
    _=(ρ P.N a z.1*ρ P.N b z.2) *
      ∫ s,rieszDistanceRow P.N P.alpha ‖z.1-z.2‖ s ∂τ:=by
       rw[←eq]; unfold clI; ring
    _=_:=by
     rw[←intCM]
     apply intAe
     filter_upwards [aem (μ:=vl) (s:=Ioi (0:E)) measurableSet_Ioi] with s hs
     apply (Real.norm_of_nonneg _).symm
     apply mul_nonneg (mul_nonneg (nonneg a ha _) (nonneg b hb _))
     unfold rieszDistanceRow
     split
     · exact (rieszDistanceWeight_pos hP.alpha_pos hP.alpha_lt_N hs).le
     · exact le_rfl
def density (P:Pr) (a b d:E):E:=
 rieszDistanceWeight P.N P.alpha d *
  (1-ballPairInteraction P.N (br P.N a/d) (br P.N b/d))
lemma Ys {P:Pr} (hP:P.IsAdmissible) {a b:E}
  (ha:0<a) (hb:0<b) {d:E} (hd:0<d):
  (∫ z,krow P a b (z,d) ∂μ P.N)=density P a b d:=by
 unfold density
 rw[←ballLayer_pair_near_eq_one_sub_scaled_interaction hP.1 (fun _:E=>a)
  (fun _:E=>b) (s:=0) (t:=0) ha hb hd,←intCM]
 apply intAe
 exact allE fun z=>by
  simp only [krow,ρ,rieszDistanceRow]
  split_ifs<;>ring
lemma Yt {P:Pr} (hP:P.IsAdmissible) {a b:E}
  (ha:0<a) (hb:0<b):
  Ib (density P a b) τ∧ballD P.N P.alpha a b=∫ d,density P a b d ∂τ:=by
 have H:=Yr hP ha hb
 have eq:(fun d=>∫ z,krow P a b (z,d) ∂μ P.N)=ᵐ[τ] density P a b:=
  (aem (μ:=vl) (s:=Ioi (0:E)) measurableSet_Ioi).mono
   fun _ hd=>Ys hP ha hb hd
 refine ⟨H.integral_prod_right.congr eq,?_⟩
 rw[←intAe eq,←integral_prod_symm _ H,ipr _ H]
 calc
  _=∫ z,clI P (ρ P.N a) (ρ P.N b) z ∂μ P.N:=by
   rw[ipr _ (Yq hP a b)]
   unfold ballD
   exact intAe (allE fun x=>(intCM _ _).symm)
  _=_:=by
   apply intAe
   filter_upwards [rieszKernel_eq_distance_row_integral_ae hP.1 hP.alpha_lt_N] with z hz
   unfold clI krow
   dsimp only
   rw[hz,intCM]; ring
end HW.Ordinary
namespace HW
open Ordinary
lemma Yu {P:Pr} (hP:P.IsAdmissible) {a:E} (ha:0<a):
  ConcaveOn E (Ioi 0) (ballD P.N P.alpha a):=by
 refine ⟨convex_Ioi _,?_⟩
 intro x hx y hy s t hs ht sum
 change 0<x at hx
 change 0<y at hy
 have eqs:1-t=s:=by linarith
 have te: t∈cc (0:E) 1:=⟨ht,by linarith⟩
 have mid:0< s*x+t*y:=by simpa only [eqs] using positive_affine_input hx hy te
 obtain ⟨hX,eX⟩:=Yt hP ha hx
 obtain ⟨hY,eY⟩:=Yt hP ha hy
 obtain ⟨hM,eM⟩:=Yt hP ha mid
 change s*ballD P.N P.alpha a x+t*ballD P.N P.alpha a y≤ballD P.N P.alpha a (s*x+t*y)
 rw[eX,eY,eM,←intCM,←intCM,←intAdd (hX.const_mul s) (hY.const_mul t)]
 apply ima ((hX.const_mul s).add (hY.const_mul t)) hM
 filter_upwards [aem (μ:=vl) (s:=Ioi (0:E)) measurableSet_Ioi] with d hd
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
section
open MeasureTheory Set Filter TfcTf000 TfcTf000.P2Mass
namespace HW
private abbrev τ:Me E:=vl.restrict (io (0:E) 1)
private abbrev Yv (N:ℕ):=(vol N).prod (vol N)
private abbrev ρ (N:ℕ) (a:E):=bl N (fun _=>a) 0
local instance (N:ℕ):SFinite (vol N):=by unfold vol; infer_instance
lemma Yw {P:Pr} (hP:P.IsAdmissible) (R S:E):
  Ib (clI P (ballIndicator P.N R) (ballIndicator P.N S))
   (Yv P.N):=by
 have hw:AdmissibleFunction P (ballIndicator P.N S):=
  ⟨ballIndicator_memLp _ _ _,ballIndicator_memLp _ _ _⟩
 have he:aw P.p (ballIndicator P.N S)=ballIndicator P.N S:=by
  funext x
  by_cases hx:x∈mb (0:Sp P.N) S<;>
   simp [aw,ballIndicator,hx,zr hP.p_pos.ne']
 unfold clI
 simpa only [he] using hw.ball_riesz_product_integrable hP R
lemma Yx (N:ℕ) (a:E) (x:Sp N):
  ρ N a x=a*ballIndicator N (br N a) x:=by
 simp only [ρ,bl,ballIndicator,Set.indicator,mB,dist_zero_right]
 split_ifs<;>simp
lemma Yy {P:Pr} (hP:P.IsAdmissible) (a b:E):
  Ib (clI P (ρ P.N a) (ρ P.N b)) (Yv P.N):=by
 apply ((Yw hP (br P.N a) (br P.N b)).const_mul (a*b)).congr
 exact allE fun z=>by simp only [clI,Yx]; ring
lemma Yz {P:Pr} (hP:P.IsAdmissible) (a b:E):
  ballD P.N P.alpha a b=coulombPair P (ρ P.N a) (ρ P.N b):=by
 rw[coulombPair,ipr _ (Yy hP a b)]
 unfold ballD
 apply intAe
 exact allE fun x=>(intCM _ _).symm
lemma YA {P:Pr} (hP:P.IsAdmissible) {a b:E} (_ha:0<a) (_hb:0<b):
  ballD P.N P.alpha a b=ballD P.N P.alpha b a:=by
 exact (Yz hP a b).trans ((coulombPair_symm _ _ _).trans (Yz hP b a).symm)
def quad (P:Pr) (k l:E→E)
  (w:(E × E) × (Sp P.N × Sp P.N)):=
 bl P.N k w.1.1 w.2.1*(RK P.N P.alpha (w.2.1-w.2.2) *
  bl P.N l w.1.2 w.2.2)
lemma YB {X:Type} [MeasurableSpace X]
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
lemma YC {P:Pr} {k l:E→E}
  (hk:Measurable k) (hl:Measurable l):Measurable (quad P k l):=by
 have hm:Measurable (fun z:Sp P.N × Sp P.N=>RK P.N P.alpha (z.1-z.2)):=
  (rieszKernel_measurable P.N P.alpha).comp (measurable_fst.sub measurable_snd)
 have hf:Measurable (fun x:E × Sp P.N=>bl P.N k x.1 x.2):=ballLayer_measurable hk
 have hg:Measurable (fun x:E × Sp P.N=>bl P.N l x.1 x.2):=ballLayer_measurable hl
 unfold quad
 exact YB (X:=Sp P.N) (fun x=>bl P.N k x.1 x.2)
  (fun x=>bl P.N l x.1 x.2) (fun z=>RK P.N P.alpha (z.1-z.2)) hf hg hm
lemma YD {N:ℕ} {L a:E} (hp:0<L) (ha:L≤a) (x:Sp N):
  0≤ρ N a x∧ρ N a x≤a*ballIndicator N (br N L) x:=by
 have hpa:=hp.trans_le ha
 change 0≤(if ‖x‖<br N a then a else 0)∧_
 by_cases hx:‖x‖<br N a
 · have h:=hx.trans_le (ballRadius_antitone hp ha)
   simp [ρ,bl,hx,ballIndicator,mB,dist_zero_right,h,hpa.le]
 · simp only [ρ,bl,hx,ite_false,le_refl,true_and]
   exact mul_nonneg hpa.le (indicator_nonneg (fun _ _=>zero_le_one) x)
lemma YE {P:Pr} (hP:P.IsAdmissible)
  {k l:E→E} (hk:Measurable k) (hl:Measurable l)
  (ik:Is k (io 0 1)) (il:Is l (io 0 1))
  {L M:E} (hL:0<L) (lo:∀ s∈io (0:E) 1,L≤k s)
  (hM:0<M) (mo:∀ s∈io (0:E) 1,M≤l s):
  Ib (quad P k l) ((τ.prod τ).prod (Yv P.N)):=by
 have hmajor:=(ik.mul_prod il).mul_prod (Yw hP (br P.N L) (br P.N M))
 apply hmajor.mono' (YC hk hl).aestronglyMeasurable
 have hm:∀ᵐ s ∂τ, s∈io (0:E) 1:=aem measurableSet_Ioo
 have hf:=(Me.quasiMeasurePreserving_fst (μ:=τ) (ν:=τ)).ae hm
 have hs:=(Me.quasiMeasurePreserving_snd (μ:=τ) (ν:=τ)).ae hm
 have hz:=(Me.quasiMeasurePreserving_fst (μ:=τ.prod τ) (ν:=Yv P.N)).ae (hf.and hs)
 filter_upwards [hz] with w hw
 have hx:=YD hL (lo _ hw.1) w.2.1
 have hy:=YD hM (mo _ hw.2) w.2.2
 have hK:=rieszKernel_nonneg hP.alpha_pos hP.alpha_lt_N (w.2.1-w.2.2)
 have hh:=mul_le_mul hx.2 (mul_le_mul_of_nonneg_left hy.2 hK)
  (mul_nonneg hK hy.1) (hx.1.trans hx.2)
 change ‖ρ P.N (k w.1.1) w.2.1*(_*ρ P.N (l w.1.2) w.2.2)‖≤_
 rw[Real.norm_of_nonneg (mul_nonneg hx.1 (mul_nonneg hK hy.1))]
 unfold clI
 linarith only [hh]
lemma YF {P:Pr} (hP:P.IsAdmissible)
  (k l:E→E) (a:E × E):
  (∫ z,quad P k l (a,z) ∂(Yv P.N))=ballD P.N P.alpha (k a.1) (l a.2):=by
 rw[Yz hP]
 unfold quad coulombPair clI ρ bl
 rfl
lemma YG {P:Pr} (hP:P.IsAdmissible)
  {k l:E→E} (hk:Measurable k) (hl:Measurable l)
  (ik:Is k (io 0 1)) (il:Is l (io 0 1))
  {L M:E} (hL:0<L) (lo:∀ s∈io (0:E) 1,L≤k s)
  (hM:0<M) (mo:∀ s∈io (0:E) 1,M≤l s):
  Ib (fun z:E × E=>ballD P.N P.alpha (k z.1) (l z.2)) (τ.prod τ):=by
 have hq:=YE hP hk hl ik il hL lo hM mo
 have hj:=Ib.integral_prod_left (μ:=τ.prod τ) (ν:=Yv P.N) (f:=quad P k l) hq
 exact hj.congr (allE (YF hP k l))
lemma YH {P:Pr} (hP:P.IsAdmissible) {a:E} (ha:0<a)
  {k:E→E} (hk:Measurable k) (hi:Is k (io 0 1))
  {L:E} (hL:0<L) (lo:∀ s∈io (0:E) 1,L≤k s):
  Is (fun s=>ballD P.N P.alpha a (k s)) (io (0:E) 1):=by
 have hc:Is (fun _:E=>a) (io (0:E) 1):=intC (by simp)
 have hh:=YG hP measurable_const hk hc hi ha (fun _ _=>le_rfl) hL lo
 have h:=(integrable_prod_iff hh.aestronglyMeasurable).mp hh
 have hne:τ≠0:=by simp [τ,Me.restrict_eq_zero]
 let:NeZero τ:=⟨hne⟩
 exact h.1.exists.choose_spec
lemma YI (P:Pr) (k:E→E) (z:Sp P.N × Sp P.N):
  (∫ a:E × E,quad P k k (a,z) ∂(τ.prod τ))=
   clI P (lc P.N k) (lc P.N k) z:=by
 unfold quad clI
 calc
  _=∫ a:E × E,RK P.N P.alpha (z.1-z.2) *
    (bl P.N k a.1 z.1*bl P.N k a.2 z.2) ∂(τ.prod τ):=by
   apply intAe
   exact allE fun a=>by
    change bl P.N k a.1 z.1*(_*bl P.N k a.2 z.2)=_
    ring
  _=_:=by
   rw[intCM,integral_prod_mul (fun a=>bl P.N k a z.1)
    (fun a=>bl P.N k a z.2)]
   unfold lc
   ring
lemma YJ {P:Pr} (hP:P.IsAdmissible)
  {k:E→E} (hk:Measurable k) (hi:Is k (io 0 1))
  {L:E} (hL:0<L) (lo:∀ s∈io (0:E) 1,L≤k s):
  dI P (lc P.N k)=∫ s in io (0:E) 1,
   ∫ t in io (0:E) 1,ballD P.N P.alpha (k s) (k t):=by
 have hq:=YE hP hk hk hi hi hL lo hL lo
 have hc:Ib (clI P (lc P.N k) (lc P.N k))
   (Yv P.N):=
  hq.integral_prod_right.congr (allE (YI P k))
 have hh:=YG hP hk hk hi hi hL lo hL lo
 calc
  _=∫ z,clI P (lc P.N k) (lc P.N k) z ∂(Yv P.N):=by
   rw[ipr _ hc]
   apply intAe
   exact allE fun x=>(intCM _ _).symm
  _=∫ z,∫ a,quad P k k (a,z) ∂(τ.prod τ) ∂(Yv P.N):=
   intAe (allE fun z=>(YI P k z).symm)
  _=∫ a,∫ z,quad P k k (a,z) ∂(Yv P.N) ∂(τ.prod τ):=
   (integral_prod_symm _ hq).symm.trans (ipr _ hq)
  _=∫ a:E × E,ballD P.N P.alpha (k a.1) (k a.2) ∂(τ.prod τ):=
   intAe (allE (YF hP k k))
  _=_:=ipr _ hh
end HW
end
end
section
section
open MeasureTheory Set Filter TfcTf000 TfcTf000.P2Mass
namespace HW
lemma YK (t c:E) {k:E→E} (hm:Measurable k):
  Measurable (cut t c k):=measurable_const.piecewise measurableSet_Iio hm
lemma YL (t c:E) {k:E→E} (hi:Is k (io (0:E) 1)):
  Is (cut t c k) (io (0:E) 1):=by
 have hh:Is (fun _:E=>c) (io (0:E) 1):=intC (by simp)
 exact Ib.piecewise measurableSet_Iio.nullMeasurableSet hh.integrableOn hi.integrableOn
lemma YM {k:E→E} {t L:E} (ht: t∈io (0:E) 1)
  (hi:Is k (io (0:E) 1)) (lo:∀ s∈io (0:E) 1,L≤k s):
  ∀ s∈io (0:E) 1,L≤cut t (pr k t/t) k s:=by
 have hsub:io (0:E) t ⊆ io 0 1:=fun _ hs=>⟨hs.1,hs.2.trans ht.2⟩
 have hconst:(∫ _ in io (0:E) t,L)=L*t:=by
  rw[setIntegral_const,vio ht.1.le,sub_zero,smul_eq_mul,mul_comm]
 have hav:L≤ pr k t/t:=by
  apply (le_div_iff₀ ht.1).mpr
  rw[←hconst]
  exact imo (intC (by simp [vI]))
   (hi.mono_set hsub) measurableSet_Ioo (fun x hx=>lo x (hsub hx))
 intro s hs
 unfold cut
 split_ifs
 · exact hav
 · exact lo s hs
lemma YN {k g:E→E} {t L:E} (ht: t∈io (0:E) 1)
  (hL:0<L) (lo:∀ s∈io (0:E) 1,L≤k s)
  (hi:Is k (io (0:E) 1)) (hc:ConcaveOn E (Ioi 0) g)
  (ig:Is (fun s=>g (k s)) (io (0:E) 1))
  (ij:Is (fun s=>g (cut t (pr k t/t) k s)) (io (0:E) 1)):
  (∫ s in io (0:E) 1,g (k s))≤∫ s in io (0:E) 1,g (cut t (pr k t/t) k s):=by
 let c:=pr k t/t
 have hsub:io (0:E) t ⊆ io 0 1:=fun _ hs=>⟨hs.1,hs.2.trans ht.2⟩
 have hLI:Ici L ⊆ Ioi 0:=fun _ hy=>hL.trans_le hy
 have haj:∀ᵐ s ∂vl.restrict (io (0:E) t),k s∈Ici L:=by
  filter_upwards [aem (μ:=vl) (measurableSet_Ioo (a:=(0:E)) (b:=t))] with s hs
  exact lo s (hsub hs)
 have hj:=(hc.subset hLI (convex_Ici L)).le_map_set_average
  ((hc.continuousOn isOpen_Ioi).mono hLI) isClosed_Ici
  (by simp [vI,ht.1]) (by simp [vI]) haj
  (hi.mono_set hsub) (ig.mono_set hsub)
 rw[setAverage_eq,setAverage_eq,vio ht.1.le,sub_zero,
  smul_eq_mul,smul_eq_mul] at hj
 have hav:(∫ s in io (0:E) t,g (k s))≤g c*t:=by
  apply (div_le_iff₀ ht.1).mp
  simpa only [c,pr,div_eq_inv_mul] using hj
 have hin:(∫ s in io (0:E) t,g (cut t c k s))=g c*t:=by
  calc
     _=∫ _ in io (0:E) t,g c:=by
      apply intEq measurableSet_Ioo
      intro s hs
      simp [cut,hs.2]
     _=_:=by
       rw[setIntegral_const,vio ht.1.le,sub_zero,smul_eq_mul,mul_comm]
 have hout:(∫ s in io (0:E) 1 \ io 0 t,g (k s))=
   (∫ s in io (0:E) 1 \ io 0 t,g (cut t c k s)):=by
  apply intEq (measurableSet_Ioo.diff measurableSet_Ioo)
  intro s hs
  have hn:¬ s< t:=fun hh=>hs.2 ⟨hs.1.1,hh⟩
  simp [cut,hn]
 rw[setIntegral_sdiff measurableSet_Ioo ig hsub,
   setIntegral_sdiff measurableSet_Ioo ij hsub] at hout
 linarith only [hav,hin,hout]
lemma YO {P:Pr} (hP:P.IsAdmissible)
  {k:E→E} (hk:HL.Slope k) {t:E} (ht: t∈io (0:E) 1)
  (hc:∀ a:E,0<a→ ConcaveOn E (Ioi 0) (ballD P.N P.alpha a)):
  dI P (lc P.N k)≤
   dI P (lc P.N (cut t (pr k t/t) k)):=by
 let c:=pr k t/t
 let j:=cut t c k
 let τ:=vl.restrict (io (0:E) 1)
 let F:=ballD P.N P.alpha
 obtain ⟨L,hL,lo⟩:=hk.lower
 have hmj:Measurable j:=YK t c hk.meas
 have hij:Is j (io (0:E) 1):=YL t c hk.int
 have loj:∀ a∈io (0:E) 1,L≤j a:=YM ht hk.int lo
 have row (a:E) (ha:0<a):(∫ b,F a (k b) ∂τ)≤∫ b,F a (j b) ∂τ:=
  YN ht hL lo hk.int (hc a ha) (YH hP ha hk.meas hk.int hL lo)
   (YH hP ha hmj hij hL loj)
 have lift (g:E→E) (hm:Measurable g) (hi:Is g (io (0:E) 1))
   (hg:∀ s∈io (0:E) 1,L≤g s):
   (∫ a,∫ b,F (g a) (k b) ∂τ ∂τ)≤∫ a,∫ b,F (g a) (j b) ∂τ ∂τ:=by
  apply ima
   ((YG hP hm hk.meas hi hk.int hL hg hL lo).integral_prod_left)
   ((YG hP hm hmj hi hij hL hg hL loj).integral_prod_left)
  filter_upwards [aem (μ:=vl) (measurableSet_Ioo (a:=(0:E)) (b:=1))] with a ha
  exact row _ (hL.trans_le (hg a ha))
 have hkj:=YG hP hk.meas hmj hk.int hij hL lo hL loj
 rw[YJ hP hk.meas hk.int hL lo,
   YJ hP hmj hij hL loj]
 calc
  _≤∫ a,∫ b,F (k a) (j b) ∂τ ∂τ:=lift k hk.meas hk.int lo
  _=∫ b,∫ a,F (k a) (j b) ∂τ ∂τ:=
   (ipr _ hkj).symm.trans (integral_prod_symm _ hkj)
  _=∫ b,∫ a,F (j b) (k a) ∂τ ∂τ:=by
   apply intEq measurableSet_Ioo
   intro b hb
   apply intEq measurableSet_Ioo
   intro a ha
   exact YA hP (hL.trans_le (lo a ha)) (hL.trans_le (loj b hb))
  _≤_:=lift j hmj hij loj
end HW
end
end
section
section
open TfcTf000 TfcTf000.P2Mass HL MeasureTheory Set Filter
namespace HW
lemma YP {P:Pr} (hP:P.IsAdmissible) {a b c d:E}
  (hb:0<b) (hd:0<d) (hab:b≤a) (hcd:d≤c):
  (ballD P.N P.alpha a b+ballD P.N P.alpha c d)/2≤
   ballD P.N P.alpha (pm (1-P.alpha/P.N) a c) (pm (1-P.alpha/P.N) b d):=by
 let O:=1-P.alpha/(P.N:E)
 have hβ:0<O:=sub_pos.mpr ((div_lt_one hP.N_pos_real).mpr hP.alpha_lt_N)
 have h:=Yp hP.1 hP.alpha_pos hP.alpha_lt_N
 let W:={z:E × E | 0<z.2∧z.2≤z.1}
 have h1:(a^O,b^O)∈W:=⟨rP hb _,rpLe hb.le hab hβ.le⟩
 have h2:(c^O,d^O)∈W:=⟨rP hd _,rpLe hd.le hcd hβ.le⟩
 have hv:=h.2 h1 h2 (show 0≤(1/2:E) by norm_num)
  (show 0≤(1/2:E) by norm_num) (by norm_num)
 change 1/2*ballD P.N P.alpha ((a^O)^O⁻¹) ((b^O)^O⁻¹) +
  1/2*ballD P.N P.alpha ((c^O)^O⁻¹) ((d^O)^O⁻¹)≤
  ballD P.N P.alpha ((1/2*a^O+1/2*c^O)^O⁻¹) ((1/2*b^O+1/2*d^O)^O⁻¹) at hv
 simp only [rri (hb.le.trans hab) hβ.ne',rri hb.le hβ.ne',
  rri (hd.le.trans hcd) hβ.ne',rri hd.le hβ.ne'] at hv
 change _≤ballD P.N P.alpha (((a^O+c^O)/2)^O⁻¹) (((b^O+d^O)/2)^O⁻¹)
 convert hv using 1<;>ring_nf
lemma YQ {P:Pr} (hP:P.IsAdmissible) {k l:E→E}
  (hk:Slope k) (hl:Slope l):
  (dI P (lc P.N k)+dI P (lc P.N l))/2≤
   dI P (lc P.N (mix (1-P.alpha/(P.N:E)) k l)):=by
 let O:=1-P.alpha/(P.N:E)
 let m:=mix O k l
 have hb:0<O:=sub_pos.mpr ((div_lt_one hP.N_pos_real).mpr hP.alpha_lt_N)
 have hm:Slope m:=mix_good hb (sub_le_self _ (div_nonneg hP.alpha_pos.le hP.N_pos_real.le)) hk hl
 let μ:=(vl:Me E).restrict (io 0 1)
 let pair:=fun (v:E→E) (q:E × E)=>ballD P.N P.alpha (v q.1) (v q.2)
 have rep (v:E→E) (hv:Slope v):
   Ib (pair v) (μ.prod μ)∧
   dI P (lc P.N v)=∫ q,pair v q ∂μ.prod μ:=by
  obtain ⟨L,hL,hlo⟩:=hv.lower
  have hi:=YG hP hv.meas hv.meas hv.int hv.int hL hlo hL hlo
  exact ⟨hi,(YJ hP hv.meas hv.int hL hlo).trans (ipr _ hi).symm⟩
 obtain ⟨ik,hk'⟩:=rep k hk
 obtain ⟨il,hl'⟩:=rep l hl
 obtain ⟨im,hm'⟩:=rep m hm
 change _≤dI P (lc P.N m)
 rw[hk',hl',hm',←intAdd ik il,←integral_div]
 apply ima ((ik.add il).div_const 2) im
 have hs:∀ᵐ s ∂μ, s∈io (0:E) 1:=aem measurableSet_Ioo
 filter_upwards [(Me.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae hs,
  (Me.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae hs] with q hs ht
 change (ballD P.N P.alpha (k q.1) (k q.2)+ballD P.N P.alpha (l q.1) (l q.2))/2≤
  ballD P.N P.alpha (m q.1) (m q.2)
 rcases le_total q.2 q.1 with h | h
 · exact YP hP (ZX hk ht) (ZX hl ht) (hk.mono ht hs h) (hl.mono ht hs h)
 · rw [YA hP (ZX hk hs) (ZX hk ht),
    YA hP (ZX hl hs) (ZX hl ht),
    YA hP (ZX hm hs) (ZX hm ht)]
   exact YP hP (ZX hk hs) (ZX hl hs) (hk.mono hs ht h) (hl.mono hs ht h)
end HW
end
end
section
namespace HW
open HL TfcTf000 TfcTf000.RadialBoundary TfcTf000.OriginalSymmetry
open TfcTf000.P2Mass TfcTf000.BoundaryScalar MeasureTheory Set
set_option maxHeartbeats 1400000 in
lemma unique {P:Pr} {u v:Pf P.N} (hu:GS P u)
  (hv:GS P v) (hp:2<P.p)
  {M:E} (hm:TF43.Curved P.p P.q (1-P.alpha/(P.N:E)) M)
  (hpM:∀ {z:Pf P.N},GS P z→∀ w:WeakRadialWitness z,
    (LargeQ.innerProfile (params:=P) w 0*w.innerTrace w.supportRadius)^P.p≤M):TranslationEquivalent u v:=by
 obtain ⟨u',hu',eu,⟨wu⟩⟩:=original_ground_has_translated_weakRadialWitness hu
 obtain ⟨v',hv',ev,⟨wv⟩⟩:=original_ground_has_translated_weakRadialWitness hv
 obtain ⟨a,ha,k,hk,hku,hkM,t,ht,ekt,hk0⟩:=HW.Xj hu' hp wu
 obtain ⟨b,hb,l,hl,hlv,hlM,r,hr,elr,hl0⟩:=HW.Xj hv' hp wv
 by_cases hkl:EqOn k l (io (0:E) 1)
 · refine eu.trans (TranslationEquivalent.trans ?_ ev.symm)
   refine ⟨0,?_⟩
   rw[translate_zero]
   apply Zg hu' hv' ha hb
   filter_upwards [hku,hlv] with x hx hy
   refine hx.symm.trans (Eq.trans ?_ hy)
   apply intEq measurableSet_Ioo
   intro z hz
   simp only [bl,hkl hz]
 exfalso
 have hP:=hu.isAdmissible
 have hq:=hP.q_gt_p
 let O:=1-P.alpha/(P.N:E)
 have hβ:0<O:=sub_pos.mpr ((div_lt_one hP.N_pos_real).mpr hP.alpha_lt_N)
 have hβ':O≤1:=sub_le_self _ (div_pos hP.alpha_pos hP.N_pos_real).le
 let T:=(jumpValue P.p P.q)^P.p
 obtain ⟨hT,hj,hjt⟩:=Xc hp hq
 obtain ⟨s,hs,es⟩:=Xf hβ hβ' hk hl hT ht hr hk0 hl0
 have hmix:=mix_good hβ hβ' hk hl
 have hc:=YK s (T/s) hmix.meas
 have hi:=YL s (T/s) hmix.int
 obtain ⟨L,hL,hlo⟩:=hmix.lower
 have hcl:=YM hs hmix.int hlo
 rw[es] at hcl
 obtain ⟨w,hw,hw0,hmw⟩:=Xk hP hp hc hi hL hcl
 obtain ⟨_,hK,hKo⟩:=hk.lower
 obtain ⟨_,hR,hRo⟩:=hl.lower
 obtain ⟨hCu,hDu⟩:=Xm hP hp hk.meas hk.int hK hKo hku
 obtain ⟨hCv,hDv⟩:=Xm hP hp hl.meas hl.int hR hRo hlv
 obtain ⟨hCw,hDw⟩:=Xm hP hp hc hi hL hcl hmw
 refine Zf hu' hv' ha hb hw hw0 ?_ ?_
 · rw [hCu,hCv,hCw,XC hP.1 hk ht ekt hp hq hj hk0,
    XC hP.1 hl hr elr hp hq hj hl0,XB hP.1 hmix hs es hp hq hj]
   exact Xe hp hq hβ hβ' hm hk hl
    (fun s hs=>(hkM s hs).trans (hpM hu' wu)) (fun s hs=>(hlM s hs).trans (hpM hv' wv))
    hT hjt ht hr ekt elr hk0 hl0 hkl
 · rw [hDu,hDv,hDw]
   have hc':=YO hP hmix hs (fun _ h=>Yu hP h)
   rw[es] at hc'
   exact (YQ hP hk hl).trans hc'
end HW
end
end
section
namespace TF43
open TfcTf000 TfcTf000.LargeQ TfcTf000.RadialBoundary TfcTf000.BoundaryScalar
open TfcTf000.P2Mass TfcTf000.OriginalPositiveInverse MeasureTheory Filter Set
open scoped Topology
open Real TfcTf000.Endpoint TfcTf000.Restoration
lemma YR {P:Parameters} {u:Profile P.N} (hu:GS P u)
    (hp:2<P.p) (w:WeakRadialWitness u):
    let M:=innerProfile (params:=P) w 0*w.innerTrace w.supportRadius
    0<M∧(∀ᵐ x ∂lebesgue P.N,|u x|≤M)∧M^(P.q-P.p)≤ potential P u 0:=by
  have h0:(0:Space P.N)∈closedUnitBall P.N:=by simp [closedUnitBall]
  obtain ⟨hfloor,he⟩:=innerProfile_floor_and_equation w hu hp h0
  rw[smul_zero] at he
  have hj:=jvp hp hu.isAdmissible.q_gt_p
  dsimp only
  rw[(w.jump_law_of_groundState hu hp).2.1,mul_comm (innerProfile (params:=P) w 0)]
  have hl:=le_mul_of_one_le_right hj.le hfloor
  have hM:=hj.trans_le hl
  refine ⟨hM,?_,?_⟩
  · obtain ⟨hrep,_,hmin,hbranch⟩:=ground_canonical_p_gt_two w hu hp
    filter_upwards [hrep] with x hx
    rw[hx]
    by_cases hi:‖x‖<w.supportRadius
    · rw [abs_of_nonneg (hj.le.trans (hmin x hi))]
      apply (Endpoint.boundary_strictMonoOn_jump_branch hp hu.isAdmissible.q_gt_p).le_iff_le
        (hmin x hi) hl |>.mp
      rw[hbranch x hi,he]
      by_cases hz:x=0
      · rw [hz]
      exact (HG.ZN hu w (by rw [norm_zero]; exact norm_pos_iff.mpr hz)).le
    · have ho:x ∉ mb 0 w.supportRadius:=by simpa using hi
      rw[jgr,indicator_of_notMem ho,abs_zero]
      exact hM.le
  · rw [←he]
    exact le_add_of_nonneg_left (rpow_nonneg hM.le _)
lemma YS {n α p:E} (hn:0<n) (ha:0<α)
    (han:α<n) (hp:2< p):
    ∃ s δ:E,1< s∧n/α< s∧0<δ∧
      ∀ᶠ q:E in 𝓝 (p*(2-α/n)),q< p*s∧δ≤(q-p)-(p-q/s):=by
  let r:=α/n
  have hr:0<r:=div_pos ha hn
  have hr1:r<1:=(div_lt_one hn).mpr han
  have hp0:0< p:=by linarith
  have h:max (2-r) (n/α)<(2-r)/r:=by
    refine max_lt ((lt_div_iff₀ hr).mpr ?_) ?_
    · nlinarith
    rw[show n/α=1/r by dsimp [r]; field_simp]
    exact div_lt_div_of_pos_right (by linarith) hr
  obtain ⟨s,hs,hu⟩:=exists_between h
  obtain ⟨hs1,hs2⟩:=max_lt_iff.mp hs
  have h1:1< s:=by linarith
  have hs0:0< s:=zero_lt_one.trans h1
  let t:= p*(2-r)
  have he: p*r< t/s:=by
    rw[lt_div_iff₀ hs0,mul_assoc,mul_comm r]
    exact mul_lt_mul_of_pos_left ((lt_div_iff₀ hr).mp hu) hp0
  have he':0<(t-p)-(p-t/s):=by
    rw[show (t-p)-(p-t/s)= t/s-p*r by dsimp [t];ring]
    exact sub_pos.mpr he
  obtain ⟨δ,hd,hδ⟩:=exists_between he'
  have hc:Continuous (fun q:E=>(q-p)-(p-q/s)):=by fun_prop
  refine ⟨s,δ,h1,hs2,hd,?_⟩
  filter_upwards [gt_mem_nhds (show t< p*s from mul_lt_mul_of_pos_left hs1 hp0),
    hc.continuousAt.eventually (lt_mem_nhds hδ)] with q hq hq'
  exact ⟨hq,le_of_lt hq'⟩
lemma YT (N:ℕ) {r:E} (hr:0<r):
    Lq r (ballIndicator N)=ballVolume N:=by
  rw[Lq,←ballIndicator_integral]
  apply integral_congr_ae
  refine allE fun x=>?_
  by_cases h:x∈unitBall N<;>simp [aw,Endpoint.ballIndicator,h,zero_rpow hr.ne']
lemma YU {P:Parameters} (h:P.IsAdmissible):
    eL P (ballIndicator P.N)≤ballVolume P.N:=by
  have he:massL2 (ballIndicator P.N)=ballVolume P.N:=by
    simpa only [massL2,Lq,aw,rpow_two] using
      (YT P.N (show 0<(2:E) by norm_num))
  rw[eL,he,YT _ h.q_pos]
  linarith only [div_le_div_of_nonneg_left (ballVolume_pos P.N).le
    (show (0:E)<2 by norm_num) h.q_gt_two.le]
lemma YV {P:Parameters} {u:Profile P.N} (hu:GS P u):
    energy P u≤restoredEnergy P.N P.alpha P.p (ballVolume P.N)
      (itn P (ballIndicator P.N)):=by
  have hw:AdmissibleFunction P (ballIndicator P.N):=
    ⟨ballIndicator_memLp _ _,ballIndicator_memLp _ _⟩
  have hnz:NonzeroAE (ballIndicator P.N):=by
    intro he
    exact (ballVolume_pos P.N).ne' ((ballIndicator_integral P.N).symm.trans
      (integral_eq_zero_of_ae he))
  have h:=hu.isAdmissible
  have hN:=h.N_pos_real
  have ha:=h.alpha_pos
  have hp:=h.p_pos
  have hC:=hw.localEnergy_pos h hnz
  have hD:=hw.interaction_pos h hnz
  refine (hu.le_restored_energy hw hnz).trans ?_
  unfold restoredEnergy restoringRatio
  have hc:=YU h
  have hv:=ballVolume_pos P.N
  gcongr
lemma YW {P:Parameters} {u:Profile P.N} (hu:GS P u):
    massL2 u+Lq P.q u=2*P.p*P.N/P.alpha*energy P u:=by
  have h:=hu.isPohozaevCompetitor.cost_balance
  have ha:=hu.isAdmissible.alpha_pos
  have hp:=hu.isAdmissible.p_pos
  rw[←hu.isSolution.nehari hu.isAdmissible,energy_eq_localEnergy]
  field_simp
  field_simp at h
  linear_combination -h
lemma YX {a b M p q s:E}
    (ha:0≤a) (hb:0≤b) (hbM:b≤M) (hp:0< p)
    (hs:1< s) (hsq:q< p*s):
    a*b^p≤M^(p-q/s)*(a^(conjExponent s)+b^q):=by
  have h:=HolderConjugate.conjExponent hs
  have he:0≤ p - q/s:=sub_nonneg.mpr ((div_lt_iff₀ h.pos).mpr hsq).le
  have h₁:=rpow_le_rpow hb hbM he
  have h₂:=young_inequality_of_nonneg ha (rpow_nonneg hb (q/s)) h.symm
  rw[←rpow_mul hb,div_mul_cancel₀ _ h.ne_zero] at h₂
  have h₃:=h₂.trans (add_le_add
    (div_le_self (rpow_nonneg ha _) h.symm.lt.le)
    (div_le_self (rpow_nonneg hb _) hs.le))
  have heq:b^(p-q/s)*b^(q/s)=b^p:=by
    rw[←rpow_add' hb (by rw [sub_add_cancel]; exact hp.ne'),sub_add_cancel]
  rw[←heq,mul_left_comm]
  exact mul_le_mul h₁ h₃ (mul_nonneg ha (rpow_nonneg hb _))
    (rpow_nonneg (hb.trans hbM) _)
lemma YY {N:ℕ} {α b M p q s:E}
    (ha:0<α) (hn:α<(N:E)) (hb:0≤b) (hm:b≤M) (hp:2< p)
    (hs:1< s) (h:p<q) (hq:q< p*s) (y:Space N):
    RK N α (0-y)*b^p≤
      M^(p-q/s)*(‖rieszNearKernel N α y‖^(conjExponent s)+b^q)+
        rieszConstant N α*(b^2+b^q):=by
  have hk:=rieszConstant_pos ha hn
  have hx:b^p≤b^2+b^q:=by
    rcases le_total b 1 with hb1|hb1
    · have J:=rpow_le_rpow_of_exponent_ge' hb hb1 (by norm_num) hp.le
      rw[rpow_two] at J
      exact J.trans (le_add_of_nonneg_right (by positivity))
    exact (rpow_le_rpow_of_exponent_le hb1 h.le).trans (le_add_of_nonneg_left (sq_nonneg _))
  rw[show RK N α (0-y)=RK N α y by simp [rieszKernel_eq_norm_rpow hn]]
  have hM:=hb.trans hm
  by_cases hy:y∈mb (0:Space N) 1
  · rw [rieszNearKernel,indicator_of_mem hy,norm_eq_abs,abs_of_nonneg (rieszKernel_nonneg ha hn y)]
    exact (YX (rieszKernel_nonneg ha hn y) hb hm (zero_lt_two.trans hp) hs hq).trans
      (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul ?_ hx (by positivity) hk.le)
  rw[rieszKernel_eq_norm_rpow hn]
  exact mul_le_of_le_one_right hk.le (rpow_le_one_of_one_le_of_nonpos
    (by simpa [mB] using hy) (sub_nonpos.mpr hn.le))
lemma peak (N:ℕ) (hN:1≤N) (α p:E) (ha:0<α)
    (haN:α<(N:E)) (hp:2< p):
    ∃ L:E,1≤L∧∀ᶠ q:E in nhds (p*(2-α/(N:E))),
      let P:Parameters:=⟨N,α, p,q⟩
      ∀ {u:Profile N},GS P u→∀ w:WeakRadialWitness u,
        (innerProfile (params:=P) w 0*w.innerTrace w.supportRadius)^p≤L:=by
  have hn:0<(N:E):=by exact_mod_cast hN
  have hp0:=zero_lt_two.trans hp
  obtain ⟨s,δ,hs,hs',hd,he⟩:=YS hn ha haN hp
  let t:=conjExponent s
  have ht:0< t:=(HolderConjugate.conjExponent hs).symm.pos
  have hsing:((N:E)-α)*t<(N:E):=by
    rw[show t=s/(s-1) from rfl,←mul_div_assoc,div_lt_iff₀ (sub_pos.mpr hs)]
    linarith [(div_lt_iff₀ ha).mp hs']
  let A:Space N→E:=fun y=>‖rieszNearKernel N α y‖^t
  have hi:Integrable A (lebesgue N):=by
    simpa only [ENNReal.toReal_ofReal ht.le] using
      (rieszNearKernel_memLp hN ha haN ht hsing).integrable_norm_rpow
        (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top
  let I:=∫ y,A y ∂lebesgue N
  let K:=rieszConstant N α
  let R:=restoredEnergy N α p (ballVolume N) (itn ⟨N,α,p,0⟩ (ballIndicator N))
  let B:=|2*p*N/α*R|
  have hK:0<K:=rieszConstant_pos ha haN
  refine ⟨max 1 ((I+B+K*B)^δ⁻¹)^p,one_le_rpow (le_max_left _ _) hp0.le,?_⟩
  filter_upwards [he] with q hq
  intro P u hu w
  let M:=innerProfile (params:=P) w 0*w.innerTrace w.supportRadius
  obtain ⟨hM,hm,hpot⟩:=YR hu hp w
  change 0<M at hM
  apply rpow_le_rpow hM.le _ hp0.le
  rcases le_total M 1 with h|h
  · exact h.trans (le_max_left _ _)
  have hB:massL2 u+Lq q u≤B:=
    (YW hu).le.trans ((mul_le_mul_of_nonneg_left (YV hu)
      (show 0≤2*p*N/α by positivity)).trans (le_abs_self _))
  let T:=M^(p-q/s)
  have hT:1≤T:=one_le_rpow h (sub_nonneg.mpr ((div_lt_iff₀ (zero_lt_one.trans hs)).mpr hq.1).le)
  have h₁:=hu.isSolution.1.massL2_integrable
  have h₂:=hu.isSolution.1.localLq_integrable hu.isAdmissible.q_pos
  have H:M^(q-p)≤T*(I+B+K*B):=by
    refine hpot.trans ?_
    calc
      _≤∫ y,T*(A y+aw q u y)+K*(|u y|^2+aw q u y) ∂lebesgue N:=by
        refine integral_mono_of_nonneg ?_ (((hi.add h₂).const_mul T).add ((h₁.add h₂).const_mul K)) ?_
        · exact allE fun y=>mul_nonneg (rieszKernel_nonneg ha haN _) (by unfold aw; positivity)
        filter_upwards [hm] with y hy
        exact YY ha haN (abs_nonneg _) hy hp hs hu.isAdmissible.q_gt_p hq.1 y
      _=T*(I+Lq q u)+K*(massL2 u+Lq q u):=by
        erw [integral_add ((hi.add h₂).const_mul T) ((h₁.add h₂).const_mul K),
          integral_const_mul,integral_const_mul,integral_add hi h₂,integral_add h₁ h₂]
        rfl
      _≤_:=by
        have J:Lq q u≤B:=(le_add_of_nonneg_left (massL2_nonneg _)).trans hB
        have hb:0≤B:=abs_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left hB hK.le,mul_le_mul_of_nonneg_left hT (mul_nonneg hK.le hb),mul_le_mul_of_nonneg_left J (zero_le_one.trans hT)]
  have hδ:M^δ≤I+B+K*B:=by
    refine (rpow_le_rpow_of_exponent_le h hq.2).trans ?_
    rw[rpow_sub hM,div_le_iff₀ (rpow_pos_of_pos hM _),mul_comm]
    exact H
  refine le_max_of_le_right ?_
  have hr:=rpow_le_rpow (rpow_nonneg hM.le _) hδ (inv_pos.mpr hd).le
  rwa [rpow_rpow_inv hM.le hd.ne'] at hr
end TF43
end
end TFPower43

theorem Conjectures.Tfc.Tf043 : (by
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
    ∀ (N : ℕ) (α p : ℝ), (N=1 ∨ N=2) → 0 < α → α < (N : ℝ) → 2 < p → let t := p*(2-α/(N : ℝ)); ∃ d : ℝ, 0 < d ∧ d < t-(2 * (N : ℝ) * p / ((N : ℝ) + α)) ∧ ∀ q : ℝ, t-d < q → q ≤ t → target N α p q) := by
  classical
  intro target N α p hn hα ha hp t
  have hN : 1 ≤ N := by omega
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hth : 2 * (N : ℝ) * p / ((N : ℝ) + α) < t := by
    apply (div_lt_iff₀ (add_pos hn' hα)).mpr
    have h := mul_pos hα (sub_pos.mpr ha)
    dsimp [t]
    field_simp
    linarith only [h]
  obtain ⟨M, hM, hpeak⟩ := TFPower43.TF43.peak N hN α p hα ha hp
  let β := 1 - α / (N : ℝ)
  have hβ : 0 < β := sub_pos.mpr ((div_lt_one hn').mpr ha)
  have hc := TFPower43.TF43.curved_near hp hβ hM
  rw [show p * (1 + β) = t by dsimp [β,t]; ring] at hc
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp (hpeak.and hc)
  let d := min ε ((t - 2 * (N : ℝ) * p / ((N : ℝ) + α)) / 2)
  have hd : d < t - 2 * (N : ℝ) * p / ((N : ℝ) + α) :=
    min_lt_of_right_lt (half_lt_self (sub_pos.mpr hth))
  refine ⟨d, lt_min hε (half_pos (sub_pos.mpr hth)), hd, ?_⟩
  intro q hq hqt
  have hqd : dist q t < ε := by
    rw [Real.dist_eq, abs_lt]
    have hde : d ≤ ε := min_le_left _ _
    constructor <;> linarith
  obtain ⟨hM', hc'⟩ := he hqd
  unfold target
  intro X K potential D C E P admissible ground u v hu hv
  let par : TfcTf000.Parameters := ⟨N, α, p, q⟩
  have hpar : par.IsAdmissible := by
    refine ⟨hN,hα,ha,?_,?_⟩
    · change ((N : ℝ)+α)/(N : ℝ) < p
      exact lt_trans ((div_lt_iff₀ hn').mpr (show (N : ℝ)+α < 2*N by linarith)) hp
    · change 2*(N : ℝ)*p/((N : ℝ)+α) < q
      linarith only [hd,hq]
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
  exact TFPower43.HW.unique (hgs u hu) (hgs v hv) hp hc' hM'

end
