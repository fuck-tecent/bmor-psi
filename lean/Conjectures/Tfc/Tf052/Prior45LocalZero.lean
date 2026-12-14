import Conjectures.Tfc.Tf052.Prior45LocalFirst
noncomputable section
open MeasureTheory Filter Set TfcTf000 TfcTf000.CriticalProfile
open scoped Topology ENNReal
namespace TF45

variable {N:ℕ} {p alpha:ℝ} {rho:Profile N} {S:Set (Space N)}

/- Zero-density test. The scalar jet at the origin follows the slope argument
   in Tf042.Variation (Goldbach Proofs, Apache 2.0). -/
lemma zeroJet {m:ℝ} (hm:1 < m) (hrho:MemLp rho (ENNReal.ofReal m) (lebesgue N))
    (hS:MeasurableSet S) (hSf:lebesgue N S ≠ ∞) (hZ:∀ x∈S,rho x=0) :
    HasDerivAt (fun t=>localLq m (indicatorPerturbation rho S t)) 0 0 := by
  have h0 := sub_pos.mpr hm
  have hm' := zero_lt_one.trans hm
  have h : HasDerivAt (fun t:ℝ=>|t|^m) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add,abs_zero,Real.zero_rpow hm'.ne',sub_zero,smul_eq_mul]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun y : ℝ => |y|^(m-1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [abs_zero,Real.zero_rpow h0.ne'] using
        ((show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).abs.rpow_const
          (Or.inr (show 0 ≤ m-1 from h0.le))).mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ 0 := hy
    rw [Real.norm_eq_abs,abs_mul,abs_inv,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      Real.rpow_sub_one (abs_ne_zero.mpr hy'),div_eq_inv_mul]
  let c := ∫x,densityIndicator S x ∂lebesgue N
  have h' := (h.mul_const c).const_add (localLq m rho)
  rw [zero_mul] at h'
  apply h'.congr_of_eventuallyEq
  filter_upwards with t
  have hi : Integrable (densityIndicator S) (lebesgue N) :=
    (integrableOn_const hSf).integrable_indicator hS
  unfold localLq c
  rw [←integral_const_mul,←integral_add (finite_power_integrable hm' hrho) (hi.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx:x∈S
  · simp [absPow,indicatorPerturbation,densityIndicator,hx,hZ x hx,Real.zero_rpow hm'.ne']
  simp [absPow,indicatorPerturbation,densityIndicator,hx]

lemma zeroResidual (hN:1≤N) (hp:1<p) (hp':p<2) (ha:0<alpha) (haN:alpha<N)
    (hac:alpha<N*(p-1)) (hrho:DensityClass N (2/p) rho) (hmax:LocalQ p alpha rho)
    (hS:MeasurableSet S) (hSf:lebesgue N S ≠ ∞) (hZ:∀x∈S,rho x=0) :
    (∫ x in S, SmallSetInteraction.densityPotential N alpha rho x ∂lebesgue N) ≤ 0 := by
  have hp0 := zero_lt_one.trans hp
  have hparams := criticalParameters_isAdmissible hN hp ha haN hac
  let A := fun t=>localLq (2/p) (indicatorPerturbation rho S t)
  let B := fun t=>massL2 (indicatorPerturbation rho S t)
  let a := p * alpha / ((N:ℝ)*(p-1))
  let b := 1-alpha/((N:ℝ)*(p-1))
  have hA : HasDerivAt A 0 0 := zeroJet ((one_lt_div hp0).mpr hp') hrho.memLp_m hS hSf hZ
  have hB : HasDerivAt B 0 0 := by
    have hh : MemLp rho (ENNReal.ofReal (2:ℝ)) (lebesgue N) := by simpa using hrho.memLp_two
    simpa only [B,localLq,absPow,Real.rpow_two,massL2] using zeroJet (by norm_num : (1:ℝ)<2) hh hS hSf hZ
  have hA0 : A 0 = 1 := by simpa only [A,indicatorPerturbation_zero] using hrho.moment_m
  have hB0 : B 0 = 1 := by simpa only [B,indicatorPerturbation_zero] using hrho.moment_two
  have hd := (hA.rpow_const (p:=a) (Or.inl (by rw [hA0];norm_num))).mul
    (hB.rpow_const (p:=b) (Or.inl (by rw [hB0];norm_num)))
  have hnum := rieszDensityEnergy_indicator_hasDerivAt_zero hparams
    hrho.nonnegative hrho.memLp_m hrho.memLp_two hS hSf
  let F := fun t=>densityRestoringQuotient p (indicatorPerturbation rho S t) alpha
  let J := ∫ x in S, SmallSetInteraction.densityPotential N alpha rho x ∂lebesgue N
  have hdF : HasDerivAt F (2*J) 0 := by
    have hq := hnum.fun_div hd (by simp [hA0,hB0])
    simp only [Pi.mul_apply,zero_mul,mul_zero,add_zero,sub_zero,hA0,hB0,Real.one_rpow,mul_one,one_pow,div_one] at hq
    exact hq
  have H : ∀ᶠ t in 𝓝[>] (0:ℝ), F t ≤ F 0 := by
    filter_upwards [(localIndicator hrho hmax hS hSf hA.continuousAt).filter_mono
      nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht'
    unfold F
    rw [indicatorPerturbation_zero]
    apply ht
    filter_upwards [hrho.nonnegative] with x hx
    exact add_nonneg hx (mul_nonneg (le_of_lt (show 0<t from ht')) (densityIndicator_nonnegative S x))
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hdF).mono_left (nhdsGT_le_nhdsNE 0)
  have hle : 2*J ≤ 0 := by
    apply le_of_tendsto ht
    filter_upwards [H,self_mem_nhdsWithin] with t ht ht'
    simpa only [zero_add,smul_eq_mul] using
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt (show 0<t from ht'))) (sub_nonpos.mpr ht)
  exact nonpos_of_mul_nonpos_right hle two_pos
end TF45
