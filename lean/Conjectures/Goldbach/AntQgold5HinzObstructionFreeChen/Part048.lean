import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part017
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part020
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part047
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.NumberTheory.LSeries.Positivity
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

section
namespace GoldbachDot.HinzRegularZetaGrowth
open HinzPrincipalPole HinzAbelContinuation HinzMitsuiAngularContinuation
open Set Filter MeasureTheory Complex Asymptotics
open scoped Topology BigOperators

noncomputable def floorError (t : ℝ) : ℂ :=
  if 1≤t then (⌊t⌋₊:ℂ)-(t:ℂ) else 0

theorem floorError_norm_le (t : ℝ) : ‖floorError t‖≤1 := by
  by_cases h : 1≤t
  · rw [floorError,if_pos h,←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (zero_le_one.trans h)))]
    linarith [Nat.lt_floor_add_one t]
  · simp [floorError,h]

theorem floorError_locallyIntegrable : LocallyIntegrableOn floorError (Ioi (0:ℝ)) := by
  refine (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr ?_
  intro K _ hK
  have hm : Measurable floorError := by
    unfold floorError
    apply Measurable.ite measurableSet_Ici
    · exact ((measurable_of_countable (fun n : ℕ=>(n:ℂ))).comp Nat.measurable_floor).sub
        continuous_ofReal.measurable
    · exact measurable_const
  refine (integrableOn_const hK.measure_lt_top.ne (C:=(1:ℝ))).mono' hm.aestronglyMeasurable ?_
  exact ae_of_all _ (fun t=>floorError_norm_le t)

theorem floorError_mellin_analytic :
    DifferentiableOn ℂ (fun s => mellin floorError (-s)) {s : ℂ | 0<s.re} := by
  have htop : floorError =O[atTop] (· ^ (-(0:ℝ))) := by
    apply IsBigO.of_bound 1
    exact Eventually.of_forall (fun t => by simpa using floorError_norm_le t)
  have hb : floorError =ᶠ[𝓝[>] (0:ℝ)] (fun _ => 0) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with x hx
    simp [floorError,not_le_of_gt (show x<1 from hx)]
  intro s hs
  change 0<s.re at hs
  have hbot : floorError =O[𝓝[>] (0:ℝ)] (· ^ (-((-s).re-1))) :=
    (isBigO_zero _ _).congr' hb.symm (EventuallyEq.rfl)
  have hdiff := mellin_differentiableAt_of_isBigO_rpow floorError_locallyIntegrable htop
    (by simpa using neg_lt_neg hs) hbot (by linarith : (-s).re-1 < (-s).re)
  exact (hdiff.comp s differentiableAt_id.neg).differentiableWithinAt

theorem floorError_as_integral (s : ℂ) :
    mellin floorError (-s) = ∫ t in Ioi (1:ℝ),floorError t*(t:ℂ)^(-(s+1)) := by
  rw [mellin]
  have hsub : Ici (1:ℝ) ⊆ Ioi 0 := fun t ht => mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp ht))
  calc
    _ = ∫ t in Ici (1:ℝ), (t:ℂ)^(-s-1) • floorError t := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub
      intro t ht
      simp [floorError,show ¬1≤t from ht.2]
    _ = _ := by
      rw [integral_Ici_eq_integral_Ioi]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      simp only [smul_eq_mul,neg_add_rev]
      rw [show -1+(-s) = -s-1 by ring,mul_comm]

theorem floorError_mellin_bound {s : ℂ} (hs : 0<s.re) :
    ‖mellin floorError (-s)‖≤(s.re)⁻¹ := by
  rw [floorError_as_integral]
  let g (x : ℝ) := x^(-s.re-1)
  have hg : IntegrableOn g (Ioi (1:ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hh : (∫ t in Ioi (1:ℝ),g t)=(s.re)⁻¹ := by
    unfold g
    rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,Real.one_rpow,
      show -s.re-1+1= -s.re by ring,div_neg]
    ring
  rw [←hh]
  refine norm_integral_le_of_norm_le hg (ae_restrict_of_forall_mem measurableSet_Ioi ?_)
  intro t ht
  have ht0 := zero_lt_one.trans (show 1<t from ht)
  rw [norm_mul,norm_cpow_eq_rpow_re_of_pos ht0]
  have he : (-(s+1)).re = -s.re-1 := by simp [neg_re,add_re,one_re]; ring
  rw [he]
  simpa [g] using mul_le_mul_of_nonneg_right (floorError_norm_le t) (Real.rpow_nonneg ht0.le _)

noncomputable def polynomialZeta (s : ℂ) : ℂ := s+(s-1)*s*mellin floorError (-s)

theorem polynomialZeta_holomorphic :
    DifferentiableOn ℂ polynomialZeta {z : ℂ | 0<z.re} := by
  unfold polynomialZeta
  exact differentiableOn_id.add (((differentiableOn_id.sub_const 1).mul differentiableOn_id).mul
    floorError_mellin_analytic)

private theorem floor_integrand_integrable {s : ℂ} (hs : 0<s.re) :
    IntegrableOn (fun t : ℝ => floorError t*(t:ℂ)^(-(s+1))) (Ioi (1:ℝ)) := by
  have hM : AEStronglyMeasurable (fun t : ℝ => floorError t*(t:ℂ)^(-(s+1))) (volume.restrict (Ioi 1)) := by
    have hW : Measurable floorError := by
      unfold floorError
      apply Measurable.ite measurableSet_Ici
      · exact ((measurable_of_countable (fun n : ℕ=>(n:ℂ))).comp Nat.measurable_floor).sub
          continuous_ofReal.measurable
      · exact measurable_const
    refine hW.aestronglyMeasurable.mul ((continuous_ofReal.continuousOn.cpow continuousOn_const ?_).aestronglyMeasurable measurableSet_Ioi)
    intro t ht
    rw [Complex.mem_slitPlane_iff]
    left
    exact zero_lt_one.trans (show 1<t from ht)
  have hin : IntegrableOn (fun t : ℝ => t^(-s.re-1)) (Ioi (1:ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine hin.mono' hM ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
  rw [norm_mul,norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans (show 1<t from ht))]
  have he : (-(s+1)).re = -s.re-1 := by simp [neg_re,add_re,one_re]; ring
  rw [he]
  simpa using mul_le_mul_of_nonneg_right (floorError_norm_le t) (Real.rpow_nonneg
    (zero_lt_one.trans (show 1<t from ht)).le _)

theorem polynomialZeta_agrees {s : ℂ} (hs : 1<s.re) :
    polynomialZeta s=regularZeta s := by
  have hs₀ : s≠0 := by intro h; subst s; norm_num at hs
  have hs₁ : s≠1 := by intro h; subst s; norm_num at hs
  let a : ℕ→ℂ := fun _=>1
  have ha (t : ℝ) : summatory a t=(⌊t⌋₊:ℂ) := by
    simp [summatory,a,Finset.sum_const]
  have hO : (fun n : ℕ=>∑ k∈Finset.Icc 1 n,a k)=O[atTop] fun n=>(n:ℝ)^(1:ℝ) := by
    refine IsBigO.of_bound 1 ?_
    exact Eventually.of_forall (fun n => by simp [a,Finset.sum_const])
  have hL := continued_agrees a (show (0:ℝ)≤1 by norm_num) hs
    (LSeriesSummable_one_iff.mpr hs) hO
  change continued a s=LSeries (1:ℕ→ℂ) s at hL
  rw [LSeries_one_eq_riemannZeta hs,continued_as_integral] at hL
  have hi : IntegrableOn (fun t : ℝ=>(t:ℂ)^(-s)) (Ioi (1:ℝ)) :=
    integrableOn_Ioi_cpow_of_lt (by rw [neg_re]; linarith) zero_lt_one
  have hInt : (∫ t in Ioi (1:ℝ),summatory a t*(t:ℂ)^(-(s+1))) =
      mellin floorError (-s)+(∫ t in Ioi (1:ℝ),(t:ℂ)^(-s)) := by
    rw [floorError_as_integral,←integral_add (floor_integrand_integrable (by linarith)) hi]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have htl : 1<t := ht
    have h0 : (t:ℂ)≠0 := ofReal_ne_zero.mpr (zero_lt_one.trans htl).ne'
    change summatory a t*(t:ℂ)^(-(s+1))=floorError t*(t:ℂ)^(-(s+1))+(t:ℂ)^(-s)
    rw [ha,floorError,if_pos htl.le,sub_mul]
    have he : (t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s) := by
      calc
        _ = (t:ℂ)^(1:ℂ)*(t:ℂ)^(-(s+1)) := by simp
        _ = _ := by
          rw [←cpow_add _ _ h0]
          congr 1
          ring
    rw [he]
    ring
  have hJ : (∫ t in Ioi (1:ℝ),(t:ℂ)^(-s)) = (s-1)⁻¹ := by
    rw [integral_Ioi_cpow_of_lt (by rw [neg_re]; linarith : (-s).re < -1) zero_lt_one,
      ofReal_one,one_cpow,show -s+1= -(s-1) by ring,neg_div_neg_eq,one_div]
  rw [regularZeta_eq hs₀ hs₁,←hL,hInt,hJ]
  unfold polynomialZeta
  field_simp [sub_ne_zero.mpr hs₁]
  ring

theorem polynomialZeta_eq_regularZeta {s : ℂ} (hs : 0<s.re) :
    polynomialZeta s=regularZeta s := by
  let U := {z : ℂ | 0<z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ U := convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear _
  have hZ : DifferentiableOn ℂ regularZeta U := by
    intro z hz
    exact (regularZeta_deriv (fun h=>by subst z; simpa [U] using hz)).differentiableWithinAt
  have hV : IsOpen {z : ℂ|1<z.re} := isOpen_lt continuous_const Complex.continuous_re
  have he : ∀ᶠ z : ℂ in 𝓝 (2:ℂ), z∈{z : ℂ|1<z.re} := hV.mem_nhds (by norm_num)
  exact ((polynomialZeta_holomorphic.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (hZ.analyticOnNhd ho) hc.isPreconnected (z₀:=(2:ℂ)) (by norm_num [U])
    (he.mono fun z hz => polynomialZeta_agrees hz)) hs

theorem regularZeta_norm_bound {s : ℂ} (hs : 0<s.re) :
    ‖regularZeta s‖ ≤ ‖s‖+‖s-1‖*‖s‖*(s.re)⁻¹ := by
  rw [←polynomialZeta_eq_regularZeta hs,polynomialZeta]
  exact (norm_add_le _ _).trans (by
    simp only [norm_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (floorError_mellin_bound hs) (by positivity)))

end GoldbachDot.HinzRegularZetaGrowth

end

section
namespace GoldbachDot.HinzPrincipalComplexSlope
open Complex Metric Set Filter
open HinzRegularZetaGrowth HinzPrincipalPole HinzPrincipalTauberianBoundary
open HinzMitsuiUnweightedSector HinzMitsuiAngularContinuation HinzMitsuiNormGrouping
open HinzGoldenEulerBoundary HinzGoldenSlope HinzAngularDiskData HinzHorizontalZeroBound HinzAbelContinuation
open scoped Topology BigOperators Classical

noncomputable def principalDiskBound (r s y : ℝ) : ℝ :=
  (340+25*|idealDensity r s|)*(4+|y|)^2

noncomputable def principalError (r s y : ℝ) : ℝ :=
  diskConstant*(Real.log (principalDiskBound r s y)+(∑' p : PS,(N p)^(-2:ℝ))+1)

theorem principalDiskBound_ge_one (r s y : ℝ) : 1≤principalDiskBound r s y := by
  have hh : (4:ℝ)≤4+|y| := le_add_of_nonneg_right (abs_nonneg _)
  have hsq : (16:ℝ)≤(4+|y|)^2 := by nlinarith [abs_nonneg y]
  have hc : (340:ℝ)≤340+25*|idealDensity r s| := by linarith [abs_nonneg (idealDensity r s)]
  unfold principalDiskBound
  have h := mul_le_mul hc hsq (by norm_num) (by positivity)
  linarith

theorem regularPrincipal_disk_analytic {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (y : ℝ) :
    AnalyticOnNhd ℂ (fun w : ℂ=>regularPrincipal ht hn hr (w+(2+I*(y:ℂ)))) (closedBall 0 (7/5)) := by
  have hdf : DifferentiableOn ℂ (fun w : ℂ=>regularPrincipal ht hn hr (w+(2+I*(y:ℂ))))
      (ball 0 (3/2)) := by
    apply (regularPrincipal_holomorphic ht hn hr).comp (differentiable_id.add_const _).differentiableOn
    intro w hw
    have hle := (neg_le_abs w.re).trans (abs_re_le_norm w)
    have hh := mem_ball_zero_iff.mp hw
    simp [Complex.mul_re]
    linarith
  exact (hdf.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball (by norm_num))

theorem regularPrincipal_disk_bound {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (y : ℝ)
    {w : ℂ} (hw : w ∈ closedBall 0 (7/5)) :
    ‖regularPrincipal ht hn hr (w+(2+I*(y:ℂ)))‖≤principalDiskBound r s y := by
  let z := w+(2+I*(y:ℂ))
  let H := 4+|y|
  let K := |idealDensity r s|
  have hH : 1≤H := by dsimp [H]; linarith [abs_nonneg y]
  have hK : 0≤K := abs_nonneg _
  have hwN := mem_closedBall_zero_iff.mp hw
  have hre : (1:ℝ)/10≤z.re-1/2 := by
    have hle := (neg_le_abs w.re).trans (abs_re_le_norm w)
    dsimp [z]; simp [Complex.mul_re]; linarith
  have hz : ‖z‖≤H := by
    have h : ‖2+I*(y:ℂ)‖≤2+|y| := by
      simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs] using norm_add_le (2:ℂ) (I*(y:ℂ))
    have h' := (norm_add_le w (2+I*(y:ℂ))).trans (add_le_add hwN h)
    dsimp [z,H]; linarith
  have hz1 : ‖z-1‖≤2*H := by
    have h := (norm_sub_le z 1).trans (add_le_add_left hz _)
    norm_num at h
    linarith
  have hA : ‖continued (centeredCoeff ht hn hr 0) z‖≤10*(17+K)*H := by
    have h := angular_centered_bound ht hn hr 0 (z:=z) (by linarith)
    have hk : growthConstant r s 0 = 17 + |idealDensity r s| := by simp [growthConstant,modeDensity]
    
    rw [hk] at h
    have hD : (17+K)/(z.re-1/2)≤10*(17+K) := by
      apply (div_le_iff₀ (by linarith : 0<z.re-1/2)).mpr
      nlinarith [mul_nonneg (show 0≤17+K by linarith) (show 0≤10*(z.re-1/2)-1 by linarith)]
    have hh := mul_le_mul hz hD (by positivity : 0≤(17+K)/(z.re-1/2)) (by linarith : 0≤H)
    exact (h.trans hh).trans_eq (by ring)
  have hZ : ‖regularZeta z‖≤5*H^2 := by
    have h := regularZeta_norm_bound (s:=z) (by linarith)
    have h1 : (z.re)⁻¹≤2 := by apply inv_le_comm₀ (by linarith) (by norm_num) |>.mpr; norm_num; linarith
    have h2 := mul_le_mul (mul_le_mul hz1 hz (norm_nonneg _) (by linarith : 0≤2*H)) h1
      (inv_nonneg.mpr (by linarith)) (by positivity : 0≤2*H*H)
    nlinarith [h, h2,mul_nonneg (show 0≤H by linarith) (show 0≤H-1 by linarith)]
  change ‖regularPrincipal ht hn hr z‖≤_
  unfold regularPrincipal principalDiskBound
  have hh := norm_add_le ((z-1)*continued (centeredCoeff ht hn hr 0) z)
    ((idealDensity r s:ℂ)*regularZeta z)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs] at hh
  refine hh.trans ?_
  have he1 := mul_le_mul hz1 hA (norm_nonneg _) (by linarith : 0≤2*H)
  have he2 := mul_le_mul_of_nonneg_left hZ hK
  change _ ≤ (340+25*K)*H^2
  nlinarith only [he1,he2]

theorem regularPrincipal_center_lower {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (hr : 1<r) (y : ℝ) :
    Real.exp (-(∑' p : PS,(N p)^(-2:ℝ)))≤
      ‖regularPrincipal ht hn hr (2+I*(y:ℂ))‖ := by
  let z : ℂ := 2+I*(y:ℂ)
  have hz : 1<z.re := by simp [z,mul_re]
  have hh := angular_euler_center_lower ht hn hr 0 hz
  have hzRe : z.re=2 := by simp [z,mul_re]
  rw [hzRe] at hh
  have hm : (1:ℝ)≤‖z-1‖ := by
    have h := abs_re_le_norm (z-1)
    simpa only [hzRe,sub_re,one_re,show (2:ℝ)-1=1 by norm_num,abs_one] using h
  change _ ≤ ‖regularPrincipal ht hn hr z‖
  rw [regularPrincipal_agrees ht hn hr hz,norm_mul]
  exact hh.trans (le_mul_of_one_le_left (norm_nonneg _) hm)

 

theorem principal_complex_logderiv_upper {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (y : ℝ) {x : ℝ} (hx : 1<x) (hx2 : x≤2) :
    -(logDeriv (angularL ht hn hr 0) ((x:ℂ)+I*(y:ℂ))).re ≤
      ((1:ℂ)/((x:ℂ)+I*(y:ℂ)-1)).re + principalError r s y := by
  let z := (x:ℂ)+I*(y:ℂ)
  let G := regularPrincipal ht hn hr
  let f (w : ℂ) := G (w+(2+I*(y:ℂ)))
  let X := x-2
  have hno (w : ℂ) (hw : -1<w.re) : f w≠0 := by
    apply regularPrincipal_nonzero_closed ht hn hr
    simp [mul_re]
    linarith
  have h0 : f 0≠0 := hno 0 (by norm_num)
  obtain ⟨S,hS,d,hd,_,he⟩ := horizontal_logderiv_data
    (principalDiskBound_ge_one r s y) (regularPrincipal_disk_analytic ht hn hr y)
    (fun _ hw => regularPrincipal_disk_bound ht hn hr y hw) h0 (fun w _ hw => hno w hw)
  have hX1 : |X|≤1 := by rw [abs_le]; dsimp [X]; constructor <;> linarith
  have hXr : -1<X := by dsimp [X]; linarith
  have hU := he X hX1 hXr
  have hnorm : Real.exp (-(∑' p : PS,(N p)^(-2:ℝ)))≤‖f 0‖ := by
    simpa [f,G] using regularPrincipal_center_lower ht hn hr y
  have hlog : Real.log (principalDiskBound r s y / ‖f 0‖) ≤
      Real.log (principalDiskBound r s y)+(∑' p : PS,(N p)^(-2:ℝ)) := by
    rw [Real.log_div (by linarith [principalDiskBound_ge_one r s y]) (norm_ne_zero_iff.mpr h0)]
    have hle := Real.log_le_log (Real.exp_pos _) hnorm
    rw [Real.log_exp] at hle
    linarith
  have hnon (a : ℂ) (ha : a∈S) : 0 ≤ (d a:ℝ)*(((X:ℂ)-a)⁻¹).re := by
    apply mul_nonneg (by exact_mod_cast (le_trans (by norm_num : (0:ℤ)≤1) (hd a ha)))
    rw [Complex.inv_re,sub_re,ofReal_re]
    exact div_nonneg (by linarith [(hS a ha).1]) (normSq_nonneg _)
  have hh : -(logDeriv f (X:ℂ)).re ≤ principalError r s y := by
    unfold principalError
    have hh' := mul_le_mul_of_nonneg_left (add_le_add_left hlog 1) diskConstant_pos.le
    have hsum := Finset.sum_nonneg hnon
    nlinarith only [hU,hh',hsum]
  have hz : 1<z.re := by simpa [z,mul_re] using hx
  have heq : (X:ℂ)+(2+I*(y:ℂ))=z := by dsimp [X,z]; push_cast; ring
  have hloc : z ∈ {u : ℂ | (1:ℝ)/2 < u.re} := by change (1:ℝ)/2<z.re; linarith
  have hdf := (regularPrincipal_holomorphic ht hn hr).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hloc)
  have hshift : logDeriv f (X:ℂ)=logDeriv G z := by
    let α := fun w : ℂ => w+(2+I*(y:ℂ))
    have cal : α (X:ℂ)=z := heq
    have hA : HasDerivAt α 1 (X:ℂ) := (hasDerivAt_id _).add_const _
    change logDeriv (G ∘ α) (X:ℂ) = _
    rw [logDeriv_comp (by simpa only [cal] using hdf) hA.differentiableAt,cal,hA.deriv,mul_one]
  rw [hshift] at hh
  have hR := congrArg Complex.re (regularPrincipal_logderiv_agrees ht hn hr hz)
  simp only [neg_re,sub_re] at hR
  change -(logDeriv (angularL ht hn hr 0) z).re ≤ ((1:ℂ)/(z-1)).re+principalError r s y
  linarith only [hR,hh]

end GoldbachDot.HinzPrincipalComplexSlope

end

section
namespace GoldbachDot.HinzMitsuiRealQuadraticStrip
open Complex Set
open HinzVaughan HinzMitsuiAngle HinzMitsuiShifted HinzMitsuiFiniteContinuation
  HinzMitsuiFiniteEuler HinzMitsuiRealLocalPositivity HinzAbelContinuation
  HinzFiniteZeroFreeStrip HinzFiniteHolomorphicGrowth HinzWeightedDiskData
  HinzPrincipalPole HinzGoldenEulerBoundary HinzWeightedHorizontal HinzPrincipalComplexSlope
open scoped Classical

theorem principal_error_nonneg (r s y : ℝ) : 0≤principalError r s y := by
  unfold principalError
  refine mul_nonneg HinzHorizontalZeroBound.diskConstant_pos.le ?_
  have hlog := Real.log_nonneg (principalDiskBound_ge_one r s y)
  have hsum : 0≤∑' p : HinzGoldenSlope.PS,(HinzGoldenSlope.N p)^(-2:ℝ) :=
    tsum_nonneg (fun p => Real.rpow_nonneg (by linarith [HinzGoldenSlope.N_ge_two p]) _)
  linarith

noncomputable def realModeError (r s C m y : ℝ) : ℝ :=
  1+C+error (growth m 0) 0+3*principalError r s 0+
    4*error (growth m 0) y+principalError r s (2*y)

theorem realModeError_ge_one {r s C m y : ℝ} (hC : 0≤C) (hm : 1≤m) :
    1≤realModeError r s C m y := by
  have hD : 1≤growth m 0 := growth_ge_one hm
  unfold realModeError
  linarith [error_nonneg (y:=0) hD,error_nonneg (y:=y) hD,
    principal_error_nonneg r s 0,principal_error_nonneg r s (2*y)]

 

theorem quadratic_complex_strip {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧
      ∀ (Q : Ideal GI) [Finite (GI⧸Q)] (ψ : MulChar (GI⧸Q) ℂ), ψ≠1 → ψ^2=1 →
        ψ (Ideal.Quotient.mk Q (periodUnit:GI))=1 →
        ∀ β y : ℝ, y≠0 →
          1-δ/realModeError r s C (Nat.card (GI⧸Q)) y≤β →
          continued (twistedCoeff ht hn hr ψ 0) ((β:ℂ)+I*(y:ℂ))≠0 := by
  obtain ⟨C,d,hC,hd,hds,hnear⟩ := quadratic_near_real_strip ht hn hr
  let d₀ := min d (1/32)
  have hd₀ : 0<d₀ := lt_min hd (by norm_num)
  have hd₀s : d₀≤1/32 := min_le_right _ _
  refine ⟨C,d₀/8,hC,by positivity,?_⟩
  intro Q _ ψ hψ0 hψ₂ hψ β y hy hβ hzero
  let m : ℝ := Nat.card (GI⧸Q)
  have hm : 1≤m := by
    change (1:ℝ)≤(Nat.card (GI⧸Q):ℝ)
    exact_mod_cast (show 1≤Nat.card (GI⧸Q) from Nat.card_pos)
  let D := growth m 0
  have hD : 1≤D := growth_ge_one hm
  let M := realModeError r s C m y
  have hM : 1≤M := realModeError_ge_one hC.le hm
  have hMp : 0<M := zero_lt_one.trans_le hM
  let η := d₀/M
  have hη : 0<η := div_pos hd₀ hMp
  have hη₀ : η≤d₀ := div_le_self hd₀.le hM
  have hηd : η≤d := hη₀.trans (min_le_left _ _)
  have hηs : η≤1/16 := hηd.trans hds
  have hηM : η*M=d₀ := div_mul_cancel₀ _ hMp.ne'
  have hβη : 1-η/8≤β := by
    change 1-(d₀/8)/M≤β at hβ
    rwa [show (d₀/8)/M=η/8 by unfold η; ring] at hβ
  by_cases hβ' : β≤1
  · by_cases hsmall : |y|≤η/2
    · have hE : η*(C+error D 0)≤1/8 := by
        have hA : C+error D 0≤M := by
          unfold M realModeError D
          linarith [error_nonneg (y:=y) hD,principal_error_nonneg r s 0,
            principal_error_nonneg r s (2*y)]
        have hh := mul_le_mul_of_nonneg_left hA hη.le
        rw [hηM] at hh
        linarith
      exact (hnear Q ψ hψ0 hψ₂ hψ η hη hηd hE β y hβη hβ' hy hsmall) hzero
    · let x := 1+η
      have hx : 1<x := by dsimp [x]; linarith
      have hx2 : x≤2 := by dsimp [x]; linarith
      have hb0 := principal_complex_logderiv_upper ht hn hr 0 hx hx2
      have hp0 : -(logDeriv (angularL ht hn hr 0) (x:ℂ)).re≤η⁻¹+principalError r s 0 := by
        simp only [ofReal_zero,mul_zero,add_zero] at hb0
        rw [show (x:ℂ)-1=(η:ℂ) by unfold x; push_cast; ring,one_div,
          ←Complex.ofReal_inv,Complex.ofReal_re] at hb0
        exact hb0
      have hb2 := principal_complex_logderiv_upper ht hn hr (2*y) hx hx2
      have hp2 : -(logDeriv (angularL ht hn hr 0) ((x:ℂ)+2*I*(y:ℂ))).re≤
          (((η:ℂ)+2*I*(y:ℂ))⁻¹).re+principalError r s (2*y) := by
        rw [show ((x:ℂ)+I*((2*y:ℝ):ℂ))=(x:ℂ)+2*I*(y:ℂ) by push_cast; ring,
          show (x:ℂ)+2*I*(y:ℂ)-1=(η:ℂ)+2*I*(y:ℂ) by unfold x; push_cast; ring,
          one_div] at hb2
        exact hb2
      have hE : η*(3*principalError r s 0+4*error D y+principalError r s (2*y))≤1/32 := by
        have hA : 3*principalError r s 0+4*error D y+principalError r s (2*y)≤M := by
          unfold M realModeError D
          linarith [error_nonneg (y:=0) hD]
        have hh := mul_le_mul_of_nonneg_left hA hη.le
        rw [hηM] at hh
        exact hh.trans hd₀s
      exact (quadratic_far_strip_of_principal ht hn hr ψ hψ0 hψ₂ hψ hη hηs hβη hβ'
        (lt_of_not_ge hsmall).le hp0 hp2 hE) hzero
  · have hβr : 1<β := lt_of_not_ge hβ'
    let w := twistedIdeal ht hn hr ψ 0
    have hc : ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave 0 1=1 := by simp [hψ,wave]
    let E := finiteData ht hn hr Q ψ hψ0 hc
    have hz : 1<((β:ℂ)+I*(y:ℂ)).re := by simpa [Complex.mul_re] using hβr
    have hl := HinzFiniteSlope.weight_euler_lower ht hn hr w (twistedIdeal_mul ht hn hr ψ hc)
      (twistedIdeal_one ht hn hr ψ hc) (by simp [w,twistedIdeal])
      (twistedIdeal_norm_le ht hn hr ψ) hz
    exact (norm_pos_iff.mp ((Real.exp_pos _).trans_le hl))
      ((E.agrees _ hz).symm.trans hzero)

end GoldbachDot.HinzMitsuiRealQuadraticStrip

end

section
namespace GoldbachDot.HinzMitsuiSiegelTaylor

open scoped BigOperators

 



theorem residue_lower_of_taylor_tail {a g : ℕ→ℝ} {R z : ℝ}
    (hz : 1<z) (ha0 : 1≤a 0) (ha : ∀ n,0≤a n)
    (hg : ∀ n,g n=a n-R) {K : ℕ} (hK : 0<K)
    (hs : Summable fun n ↦ g n*z^n)
    (htail : -(1/2:ℝ) ≤ ∑' n, g (n+K)*z^(n+K))
    (hupper : (∑' n,g n*z^n)≤R/(z-1)) :
    (z-1)/(2*z^K)≤R := by
  have hz' : 0<z := zero_lt_one.trans hz
  have hp : 1≤∑ n∈Finset.range K, a n*z^n := by
    have h := Finset.single_le_sum (f:=fun n : ℕ ↦ a n*z^n)
       (fun n _ ↦ mul_nonneg (ha n) (pow_nonneg hz'.le _)) (Finset.mem_range.mpr hK)
    exact ha0.trans (by simpa only [pow_zero,mul_one] using h)
  have heq :
      (∑ n∈Finset.range K,g n*z^n) =
        (∑ n∈Finset.range K,a n*z^n)-R*(∑ n∈Finset.range K,z^n) := by
    simp only [hg,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]
  have hsum := hs.sum_add_tsum_nat_add K
  rw [heq] at hsum
  have hlo : (1/2:ℝ) ≤ R/(z-1)+R*(∑ n∈Finset.range K,z^n) := by
    linarith
  have hz1 : 0<z-1 := sub_pos.mpr hz
  have hh := mul_le_mul_of_nonneg_right hlo hz1.le
  apply (div_le_iff₀ (mul_pos (by norm_num) (pow_pos hz' K))).mpr
  have hi : (R/(z-1)+R*(∑ n∈Finset.range K,z^n))*(z-1) = R*z^K := by
    rw [add_mul, div_mul_cancel₀ _ hz1.ne',mul_assoc,geom_sum_mul]
    ring
  rw [hi] at hh
  linarith

 

theorem residue_lower_of_cauchy_coefficients {a g : ℕ→ℝ} {R z r M : ℝ}
    (hz : 1<z) (hzr : z<r) (hM : 0≤M) (ha0 : 1≤a 0)
    (ha : ∀ n,0≤a n) (hg : ∀ n,g n=a n-R)
    (hc : ∀ n,‖g n‖≤M/r^n)
    {K : ℕ} (hK : 0<K)
    (htail : M*(z/r)^K/(1-z/r)≤(1/2:ℝ))
    (hupper : (∑' n,g n*z^n)≤R/(z-1)) :
    (z-1)/(2*z^K)≤R := by
  have hz' : 0<z := zero_lt_one.trans hz
  have hr : 0<r := hz'.trans hzr
  have hq : 0≤z/r := div_nonneg hz'.le hr.le
  have hq' : z/r<1 := (div_lt_one hr).mpr hzr
  have hmajor (n : ℕ) : ‖g n*z^n‖ ≤ M*(z/r)^n := by
    rw [norm_mul,Real.norm_of_nonneg (pow_nonneg hz'.le _)]
    calc
      _ ≤ (M/r^n)*z^n := mul_le_mul_of_nonneg_right (hc n) (pow_nonneg hz'.le _)
      _ = _ := by rw [div_pow]; ring
  have hs : Summable (fun n ↦ g n*z^n) :=
    (summable_geometric_of_lt_one hq hq').mul_left M |>.of_norm_bounded hmajor
  have hshift : HasSum (fun n : ℕ ↦ (M*(z/r)^K)*(z/r)^n) (M*(z/r)^K/(1-z/r)) := by
    simpa only [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hq hq').mul_left (M*(z/r)^K)
  have ht : ‖∑' n : ℕ, g (n+K)*z^(n+K)‖ ≤ M*(z/r)^K/(1-z/r) := by
    apply tsum_of_norm_bounded hshift
    intro n
    exact (hmajor (n+K)).trans_eq (by rw [pow_add]; ring)
  have ht' : -(1/2:ℝ)≤∑' n : ℕ, g (n+K)*z^(n+K) :=
    (abs_le.mp (by simpa only [Real.norm_eq_abs] using ht.trans htail)).1
  exact residue_lower_of_taylor_tail hz ha0 ha hg hK hs ht' hupper

end GoldbachDot.HinzMitsuiSiegelTaylor

end

section
namespace GoldbachDot.HinzMitsuiSiegelTaylor
open Complex Set Filter
open scoped ComplexOrder Topology

 
set_option maxHeartbeats 1400000 in
noncomputable def tCoeff (f : ℂ→ℂ) (n : ℕ) : ℝ :=
  (((n.factorial:ℂ)⁻¹)*iteratedDeriv n f 0).re

set_option maxHeartbeats 1400000 in
theorem positive_dirichlet_tCoeff {a : ℕ→ℂ} (ha : ∀ n, 0≤a n)
    (hs : ∀ s : ℂ,1<s.re → LSeriesSummable a s) (n : ℕ) :
    0≤tCoeff (fun z=>LSeries a (2-z)) n := by
  have hab : LSeries.abscissaOfAbsConv a ≤ (1:ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s h=>hs s h)
  have hc : LSeries.abscissaOfAbsConv a < (2:ℝ) := hab.trans_lt (by exact_mod_cast (by norm_num : (1:ℝ)<2))
  have h := (Complex.nonneg_iff.mp (LSeries.iteratedDeriv_alternating ha hc n)).1
  simp only [tCoeff, iteratedDeriv_comp_const_sub, sub_zero, smul_eq_mul]
  rw [←Complex.ofReal_natCast, ←Complex.ofReal_inv, Complex.re_ofReal_mul]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n.factorial)) (by
    simpa using h)

set_option maxHeartbeats 1400000 in
theorem positive_dirichlet_tCoeff_zero {a : ℕ→ℂ} (ha : ∀ n, 0≤a n)
    (h1 : a 1=1) (hs : LSeriesSummable a 2) :
    1≤tCoeff (fun z=>LSeries a (2-z)) 0 := by
  have h := Complex.hasSum_re hs.hasSum
  have hb (n : ℕ) : 0≤(LSeries.term a 2 n).re :=
    (Complex.nonneg_iff.mp (LSeries.term_nonneg (ha n) 2)).1
  have hle := h.summable.le_tsum 1 (fun n _=>hb n)
  rw [h.tsum_eq, LSeries.term_of_ne_zero (by decide : 1≠0), h1] at hle
  simpa [tCoeff,LSeries] using hle

set_option maxHeartbeats 1400000 in
theorem simple_pole_tCoeff (R : ℂ) (n : ℕ) :
    tCoeff (fun z=>R/(1-z)) n = R.re := by
  simp only [tCoeff, div_eq_mul_inv, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_sub (f:=Inv.inv), sub_zero, smul_eq_mul,
    iteratedDeriv_eq_iterate, iter_deriv_inv, one_zpow, mul_one]
  have hm : (-1:ℂ)^n*((-1:ℂ)^n*(n.factorial:ℂ))=n.factorial := by
    rw [←mul_assoc, ←mul_pow]
    norm_num
  rw [hm]
  have hnn : (n.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  congr 1
  field_simp

set_option maxHeartbeats 1400000 in
theorem tCoeff_sub {f g : ℂ→ℂ} {n : ℕ} (hf : ContDiffAt ℂ n f 0)
    (hg : ContDiffAt ℂ n g 0) :
    tCoeff (fun z=>f z-g z) n = tCoeff f n-tCoeff g n := by
  change tCoeff (f-g) n = _
  rw [tCoeff,tCoeff,tCoeff,iteratedDeriv_sub hf hg,mul_sub,Complex.sub_re]

set_option maxHeartbeats 1400000 in
theorem tCoeff_cauchy {f : ℂ→ℂ} {r M : ℝ}
    (hr : 0<r) (hf : DiffContOnCl ℂ f (Metric.ball 0 r))
    (hb : ∀ z∈Metric.sphere (0:ℂ) r, ‖f z‖≤M) (n : ℕ) :
    ‖tCoeff f n‖ ≤ M/r^n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
  have hn : (0:ℝ)<n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  unfold tCoeff
  calc
    _ ≤ ‖(n.factorial:ℂ)⁻¹ * iteratedDeriv n f 0‖ := Complex.abs_re_le_norm _
    _ ≤ (↑n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n) := by
      rw [norm_mul, norm_inv, ←Complex.ofReal_natCast, norm_real, Real.norm_of_nonneg hn.le]
      exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hn.le)
    _ = _ := by field_simp

 

set_option maxHeartbeats 1400000 in
theorem residue_lower_positive_dirichlet
    {a : ℕ→ℂ} {H : ℂ→ℂ} {M z : ℝ} {K : ℕ}
    (ha : ∀ n,0≤a n) (ha1 : a 1=1)
    (hs : ∀ s : ℂ,1<s.re → LSeriesSummable a s)
    (hH : DifferentiableOn ℂ H {s : ℂ | (1/2:ℝ)<s.re})
    (hEq : ∀ s : ℂ,1<s.re → H s=(s-1)*LSeries a s)
    (hz : 1<z) (hz' : z≤9/8) (hM : 0≤M)
    (hB : ∀ w∈Metric.sphere (0:ℂ) (5/4), ‖H (2-w)-H 1‖≤M/4)
    (hneg : (H (2-(z:ℂ))/(1-(z:ℂ))).re≤0) (hK : 0<K)
    (htail : M*(z/(5/4))^K/(1-z/(5/4))≤(1/2:ℝ)) :
    (z-1)/(2*z^K)≤(H 1).re := by
  let F : ℂ→ℂ := fun w=>H (2-w)
  let G : ℂ→ℂ := -dslope F 1
  let A : ℂ→ℂ := fun w=>LSeries a (2-w)
  let P : ℂ→ℂ := fun w=>H 1/(1-w)
  have hGform (w : ℂ) (hw : w≠1) : G w=(H (2-w)-H 1)/(1-w) := by
    simp [G, F, dslope_of_ne _ hw, slope_def_field, Pi.neg_apply]
    rw [show (2:ℂ)-1=1 by norm_num, ←div_neg]; congr 1; ring
  have hMap : MapsTo (fun w : ℂ=>2-w) (Metric.ball 0 (4/3)) {s : ℂ | (1/2:ℝ)<s.re} := by
    intro w hw
    rw [Metric.mem_ball,dist_zero_right] at hw
    have hwR := (Complex.re_le_norm w).trans_lt hw
    change (1/2:ℝ) < (2-w).re
    simp only [sub_re,re_ofNat]
    linarith
  have hF : DifferentiableOn ℂ F (Metric.ball 0 (4/3)) :=
    hH.comp (by fun_prop) hMap
  have hmem : (1:ℂ)∈Metric.ball 0 (4/3) := by norm_num [Metric.mem_ball]
  have hG : DifferentiableOn ℂ G (Metric.ball 0 (4/3)) :=
    ((Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds hmem)).mpr hF).neg
  have hG0 : ∀ n, ContDiffAt ℂ n G 0 :=
    fun n=>((Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hG 0
      (Metric.mem_ball_self (by norm_num))).contDiffAt
  have hP0 : ∀ n, ContDiffAt ℂ n P 0 := by
    intro n
    unfold P
    exact (contDiffAt_const.div (by fun_prop) (by norm_num))
  have hAeq : A =ᶠ[𝓝 (0:ℂ)] fun w=>G w+P w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (show (0:ℝ)<1 by norm_num))] with w hw
    rw [Metric.mem_ball,dist_zero_right] at hw
    have hn : w≠1 := by intro e; subst w; norm_num at hw
    have hre : 1<(2-w).re := by
      have h := (Complex.re_le_norm w).trans_lt hw
      simp only [sub_re,re_ofNat]; linarith
    have hbot : (1-w : ℂ)≠0 := sub_ne_zero.mpr hn.symm
    rw [hGform w hn,hEq _ hre]
    unfold A P
    field_simp
    ring
  have hA0 (n : ℕ) : ContDiffAt ℂ n A 0 := ((hG0 n).add (hP0 n)).congr_of_eventuallyEq hAeq
  have hCoeff (n : ℕ) : tCoeff G n = tCoeff A n-(H 1).re := by
    have he : G =ᶠ[𝓝 (0:ℂ)] (fun w=>A w-P w) := by
      filter_upwards [hAeq] with w hw
      rw [hw]; ring
    unfold tCoeff at ⊢
    rw [he.iteratedDeriv_eq]
    change tCoeff (fun w=>A w-P w) n=_
    rw [tCoeff_sub (hA0 n) (hP0 n), simple_pole_tCoeff]
    rfl
  have hGC : DiffContOnCl ℂ G (Metric.ball 0 (5/4)) := by
    apply (hG.mono ?_).diffContOnCl
    intro w hw
    have hh := Metric.closure_ball_subset_closedBall hw
    rw [Metric.mem_closedBall,dist_zero_right] at hh
    rw [Metric.mem_ball,dist_zero_right]
    linarith
  have hGB (w : ℂ) (hw : w∈Metric.sphere 0 (5/4)) : ‖G w‖≤M := by
    have hw' : ‖w‖=5/4 := by simpa [Metric.mem_sphere] using hw
    have hl : (1/4:ℝ)≤‖(1:ℂ)-w‖ := by
      have h := norm_sub_norm_le w 1
      rw [hw',norm_one,norm_sub_rev] at h
      linarith
    have hn : w≠1 := by
      intro e
      subst w
      norm_num at hw'
    rw [hGform w hn,norm_div]
    apply (div_le_iff₀ (by linarith)).mpr
    exact (hB w hw).trans (by nlinarith)
  have hzpos : 0<z := by linarith
  have hzmem : (z:ℂ)∈Metric.ball 0 (4/3) := by
    rw [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg hzpos.le]
    linarith
  have hSum := Complex.hasSum_re (Complex.hasSum_taylorSeries_on_ball hG hzmem)
  have hterm (n : ℕ) :
      (((n.factorial:ℂ)⁻¹ • ((z:ℂ)-0)^n • iteratedDeriv n G 0):ℂ).re=tCoeff G n*z^n := by
    simp only [sub_zero, smul_eq_mul, ←Complex.ofReal_pow, tCoeff]
    rw [mul_left_comm, Complex.re_ofReal_mul,mul_comm]
  simp_rw [hterm] at hSum
  have hupper : (∑' n,tCoeff G n*z^n) ≤ (H 1).re/(z-1) := by
    rw [hSum.tsum_eq, hGform _ (by exact_mod_cast hz.ne'),sub_div,Complex.sub_re]
    have hP : (H 1/(1-(z:ℂ))).re = -(H 1).re/(z-1) := by
      rw [show 1-(z:ℂ)=((1-z:ℝ):ℂ) by push_cast; ring, div_eq_inv_mul,
        ←Complex.ofReal_inv,Complex.re_ofReal_mul]
      rw [show 1-z=-(z-1) by ring, inv_neg]
      ring
    rw [hP,neg_div,sub_neg_eq_add]
    exact add_le_of_nonpos_left hneg
  exact residue_lower_of_cauchy_coefficients hz (by linarith) hM
    (positive_dirichlet_tCoeff_zero ha ha1 (hs 2 (by norm_num)))
    (positive_dirichlet_tCoeff ha hs) hCoeff (tCoeff_cauchy (by norm_num) hGC hGB)
    hK htail hupper

end GoldbachDot.HinzMitsuiSiegelTaylor

end
