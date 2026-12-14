import Conjectures.Tfc.Tf000
import Conjectures.Tfc.Tf001.SmallSetInteraction
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.

/-!
# Local continuity and decay of the literal Gamma-Riesz potential

Claim TfcTf000-F020, the potential-regularity input of the original shell proof S0.
The density is integrable on the whole original Euclidean space. Continuity
requires an a.e. bound only in a neighborhood of the point in question. Decay
requires essential bounds outside large balls tending to zero. Neither theorem
requires boundedness at the origin, a globally bounded density, or compact support.
The original zero-origin kernel is retained; the comparison with a clipped
kernel is made off a null singleton, rather than pointwise at its origin.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.PotentialRegularity

open TfcTf000.SmallSetInteraction

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : (lebesgue N).IsAddLeftInvariant := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : (lebesgue N).IsNegInvariant := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

/-- A bounded continuous approximation; no change is made to the source kernel. -/
def clippedKernel (N : ℕ) (alpha δ : ℝ) : Profile N :=
  fun z => rieszConstant N alpha * (max δ ‖z‖) ^ (alpha - (N : ℝ))

def clippedPotential (N : ℕ) (alpha δ : ℝ) (rho : Profile N) : Profile N :=
  fun x => ∫ y, clippedKernel N alpha δ (x - y) * rho y ∂lebesgue N

theorem clippedKernel_continuous {N : ℕ} {alpha δ : ℝ} (hδ : 0 < δ) :
    Continuous (clippedKernel N alpha δ) := by
  apply Continuous.const_mul
  exact (continuous_const.max continuous_norm).rpow_const
    (fun z => Or.inl (ne_of_gt (hδ.trans_le (le_max_left δ ‖z‖))))

theorem clippedKernel_nonneg {N : ℕ} {alpha δ : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) (hδ : 0 < δ) (z : Space N) :
    0 ≤ clippedKernel N alpha δ z :=
  mul_nonneg (rieszConstant_pos ha haN).le
    (Real.rpow_nonneg (hδ.le.trans (le_max_left δ ‖z‖)) _)

theorem clippedKernel_norm_le {N : ℕ} {alpha δ : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) (hδ : 0 < δ) (z : Space N) :
    ‖clippedKernel N alpha δ z‖ ≤ rieszConstant N alpha * δ ^ (alpha - (N : ℝ)) := by
  rw [Real.norm_of_nonneg (clippedKernel_nonneg ha haN hδ z)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hδ (le_max_left δ ‖z‖) (sub_nonpos.mpr haN.le))
    (rieszConstant_pos ha haN).le

private theorem clipped_row_measurable {N : ℕ} {alpha δ : ℝ} (hδ : 0 < δ)
    (x : Space N) : Measurable (fun y : Space N => clippedKernel N alpha δ (x - y)) :=
  (clippedKernel_continuous hδ).measurable.comp
    ((measurable_const : Measurable (fun _ : Space N => x)).sub measurable_id)

private theorem clipped_row_norm_le {N : ℕ} {alpha δ : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) (hδ : 0 < δ) (rho : Profile N) (x y : Space N) :
    ‖clippedKernel N alpha δ (x - y) * rho y‖ ≤
      (rieszConstant N alpha * δ ^ (alpha - (N : ℝ))) * ‖rho y‖ := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (clippedKernel_norm_le ha haN hδ (x - y))
    (norm_nonneg _)

theorem clippedPotential_row_integrable {N : ℕ} {alpha δ : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) (hδ : 0 < δ) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) :
    Integrable (fun y => clippedKernel N alpha δ (x - y) * rho y) (lebesgue N) :=
  (hrho.norm.const_mul (rieszConstant N alpha * δ ^ (alpha - (N : ℝ)))).mono'
    ((clipped_row_measurable hδ x).aestronglyMeasurable.mul hrho.aestronglyMeasurable)
    (Eventually.of_forall (clipped_row_norm_le ha haN hδ rho x))

theorem clippedPotential_continuous {N : ℕ} {alpha δ : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) (hδ : 0 < δ) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) :
    Continuous (clippedPotential N alpha δ rho) := by
  apply continuous_of_dominated
    (fun x => (clipped_row_measurable hδ x).aestronglyMeasurable.mul
      hrho.aestronglyMeasurable)
    (fun x => Eventually.of_forall (clipped_row_norm_le ha haN hδ rho x))
    (hrho.norm.const_mul (rieszConstant N alpha * δ ^ (alpha - (N : ℝ))))
  exact Eventually.of_forall (fun y =>
    ((clippedKernel_continuous hδ).comp (continuous_id.sub continuous_const)).mul_const
      (rho y))

/-- The clipped-kernel error is supported on the radius-delta ball. The origin
is excluded here because the actual source kernel has value zero there. -/
theorem kernel_clipped_difference_le {N : ℕ} {alpha δ : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) (hδ : 0 < δ) {z : Space N} (hz : z ≠ 0) :
    ‖rieszKernel N alpha z - clippedKernel N alpha δ z‖ ≤ kernelCutoff N alpha δ z := by
  by_cases hn : ‖z‖ < δ
  · have hzball : z ∈ Metric.ball (0 : Space N) δ := by
      simpa only [Metric.mem_ball, dist_zero_right] using hn
    have hpow : δ ^ (alpha - (N : ℝ)) ≤ ‖z‖ ^ (alpha - (N : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz) hn.le (sub_nonpos.mpr haN.le)
    have hc : rieszConstant N alpha * δ ^ (alpha - (N : ℝ)) ≤
        rieszConstant N alpha * ‖z‖ ^ (alpha - (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow (rieszConstant_pos ha haN).le
    simp only [kernelCutoff, indicator_of_mem hzball,
      rieszKernel_eq_of_ne_zero N alpha hz, clippedKernel, max_eq_left hn.le]
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hc)]
    exact sub_le_self _ (mul_nonneg (rieszConstant_pos ha haN).le
      (Real.rpow_nonneg hδ.le _))
  · have hδn : δ ≤ ‖z‖ := le_of_not_gt hn
    have hzball : z ∉ Metric.ball (0 : Space N) δ := by
      simpa only [Metric.mem_ball, dist_zero_right] using hn
    simp only [kernelCutoff, indicator_of_notMem hzball,
      rieszKernel_eq_of_ne_zero N alpha hz, clippedKernel, max_eq_right hδn,
      sub_self, norm_zero, le_refl]

private theorem ae_sub_ne_zero {N : ℕ} (hN : 1 ≤ N) (x : Space N) :
    ∀ᵐ y ∂lebesgue N, x - y ≠ 0 := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hy : ∀ᵐ y ∂lebesgue N, y ≠ x := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne x
  exact hy.mono (fun y hxy => sub_ne_zero.mpr hxy.symm)

/-- A local a.e. density bound gives genuine row integrability and a uniform
approximation error K * delta^alpha * A on the smaller neighborhood. -/
theorem densityPotential_clipped_error {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) {x0 : Space N} {R K δ : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K)
    (hlocal : ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x0 R → ‖rho y‖ ≤ K)
    (hδ : 0 < δ) (hδR : δ ≤ R / 2) {x : Space N} (hx : dist x x0 < R / 2) :
    Integrable (fun y => rieszKernel N alpha (x - y) * rho y) (lebesgue N) ∧
      ‖densityPotential N alpha rho x - clippedPotential N alpha δ rho x‖ ≤
        K * δ ^ alpha * kernelMassOne N alpha := by
  let g : Profile N := fun y => K * kernelCutoff N alpha δ (x - y)
  have hg : Integrable g (lebesgue N) :=
    ((kernelCutoff_integrable hN ha haN δ).comp_sub_left x).const_mul K
  have hmajor : ∀ᵐ y ∂lebesgue N,
      ‖(rieszKernel N alpha (x - y) - clippedKernel N alpha δ (x - y)) * rho y‖ ≤ g y := by
    filter_upwards [hlocal, ae_sub_ne_zero hN x] with y hy hxy
    have hdiff := kernel_clipped_difference_le ha haN hδ hxy
    have hb : ‖(rieszKernel N alpha (x - y) - clippedKernel N alpha δ (x - y)) * rho y‖ ≤
        kernelCutoff N alpha δ (x - y) * ‖rho y‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
    by_cases hn : x - y ∈ Metric.ball (0 : Space N) δ
    · have hn' : ‖x - y‖ < δ := by
        simpa only [Metric.mem_ball, dist_zero_right] using hn
      have hyball : y ∈ Metric.ball x0 R := by
        apply Metric.mem_ball.2
        calc
          dist y x0 ≤ dist y x + dist x x0 := dist_triangle _ _ _
          _ = ‖x - y‖ + dist x x0 := by rw [dist_comm y x, dist_eq_norm]
          _ < δ + R / 2 := add_lt_add hn' hx
          _ ≤ R := by linarith
      calc
        _ ≤ kernelCutoff N alpha δ (x - y) * ‖rho y‖ := hb
        _ ≤ kernelCutoff N alpha δ (x - y) * K :=
          mul_le_mul_of_nonneg_left (hy hyball) (kernelCutoff_nonneg ha haN (x - y))
        _ = g y := mul_comm _ _
    · simpa only [g, kernelCutoff, indicator_of_notMem hn, mul_zero, zero_mul] using hb
  have hkrow : Measurable (fun y : Space N => rieszKernel N alpha (x - y)) :=
    (rieszKernel_measurable N alpha).comp
      ((measurable_const : Measurable (fun _ : Space N => x)).sub measurable_id)
  have hd : Integrable
      (fun y => (rieszKernel N alpha (x - y) - clippedKernel N alpha δ (x - y)) * rho y)
      (lebesgue N) := hg.mono'
    ((hkrow.sub (clipped_row_measurable hδ x)).aestronglyMeasurable.mul
      hrho.aestronglyMeasurable) hmajor
  have hc := clippedPotential_row_integrable ha haN hδ hrho x
  have hraw : Integrable (fun y => rieszKernel N alpha (x - y) * rho y) (lebesgue N) :=
    (hd.add hc).congr (Eventually.of_forall (fun y => by
      change (rieszKernel N alpha (x - y) - clippedKernel N alpha δ (x - y)) * rho y +
        clippedKernel N alpha δ (x - y) * rho y = rieszKernel N alpha (x - y) * rho y
      ring))
  refine ⟨hraw, ?_⟩
  have hid : densityPotential N alpha rho x =
      (∫ y, (rieszKernel N alpha (x - y) - clippedKernel N alpha δ (x - y)) * rho y
        ∂lebesgue N) + clippedPotential N alpha δ rho x := by
    calc
      _ = ∫ y, (rieszKernel N alpha (x - y) - clippedKernel N alpha δ (x - y)) * rho y +
          clippedKernel N alpha δ (x - y) * rho y ∂lebesgue N :=
        integral_congr_ae (Eventually.of_forall (fun y => by ring))
      _ = _ := integral_add hd hc
  rw [hid, add_sub_cancel_right]
  calc
    _ ≤ ∫ y, g y ∂lebesgue N := norm_integral_le_of_norm_le hg hmajor
    _ = K * δ ^ alpha * kernelMassOne N alpha := by
      rw [integral_const_mul,
        integral_sub_left_eq_self (kernelCutoff N alpha δ) (lebesgue N) x]
      rw [kernelCutoff, integral_indicator measurableSet_ball, kernel_ball_integral_scale hδ]
      ring

/-- Finiteness at an individual point uses only a local a.e. density bound. -/
theorem densityPotential_row_integrable {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) {x0 : Space N}
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x0 R → ‖rho y‖ ≤ K) :
    Integrable (fun y => rieszKernel N alpha (x0 - y) * rho y) (lebesgue N) := by
  obtain ⟨R, hR, K, hK, hb⟩ := hlocal
  exact (densityPotential_clipped_error hN ha haN hrho hR hK hb
    (δ := R / 2) (by linarith) le_rfl (by simpa using (half_pos hR))).1

/-- Genuine continuity of the literal potential; the density may be unbounded
elsewhere, including at the origin. -/
theorem densityPotential_continuousAt {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) {x0 : Space N}
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x0 R → ‖rho y‖ ≤ K) :
    ContinuousAt (densityPotential N alpha rho) x0 := by
  obtain ⟨R, hR, K, hK, hb⟩ := hlocal
  apply Metric.continuousAt_iff.2
  intro ε hε
  have hecont : ContinuousAt (fun δ : ℝ => K * δ ^ alpha * kernelMassOne N alpha) 0 :=
    (((Real.continuous_rpow_const ha.le).const_mul K).mul_const
      (kernelMassOne N alpha)).continuousAt
  obtain ⟨d, hd, hed⟩ := Metric.continuousAt_iff.1 hecont (ε / 3) (by linarith)
  let δ : ℝ := min (R / 4) (d / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδR : δ ≤ R / 2 := (min_le_left _ _).trans (by linarith)
  have hδd : δ < d := (min_le_right _ _).trans_lt (by linarith)
  have he_nonneg : 0 ≤ K * δ ^ alpha * kernelMassOne N alpha :=
    mul_nonneg (mul_nonneg hK (Real.rpow_nonneg hδ.le _)) (kernelMassOne_nonneg ha haN)
  have he : K * δ ^ alpha * kernelMassOne N alpha < ε / 3 := by
    have hdist : dist δ (0 : ℝ) < d := by
      rw [dist_zero_right, Real.norm_of_nonneg hδ.le]
      exact hδd
    simpa only [Real.zero_rpow ha.ne', mul_zero, zero_mul, dist_zero_right,
      Real.norm_of_nonneg he_nonneg] using hed hdist
  obtain ⟨b, hbp, hbc⟩ := Metric.continuousAt_iff.1
    (clippedPotential_continuous ha haN hδ hrho).continuousAt (ε / 3) (by linarith)
  refine ⟨min (R / 2) b, lt_min (half_pos hR) hbp, ?_⟩
  intro x hx
  have hxR : dist x x0 < R / 2 := hx.trans_le (min_le_left _ _)
  have hxb : dist x x0 < b := hx.trans_le (min_le_right _ _)
  have hxerror := (densityPotential_clipped_error hN ha haN hrho hR hK hb hδ hδR hxR).2
  have h0error := (densityPotential_clipped_error hN ha haN hrho hR hK hb hδ hδR
    (x := x0) (by simpa using half_pos hR)).2
  have hxerror' : dist (densityPotential N alpha rho x) (clippedPotential N alpha δ rho x) ≤
      K * δ ^ alpha * kernelMassOne N alpha := by simpa only [dist_eq_norm] using hxerror
  have h0error' : dist (clippedPotential N alpha δ rho x0) (densityPotential N alpha rho x0) ≤
      K * δ ^ alpha * kernelMassOne N alpha := by
    rw [dist_comm]
    simpa only [dist_eq_norm] using h0error
  have hmiddle := hbc hxb
  calc
    _ ≤ dist (densityPotential N alpha rho x) (clippedPotential N alpha δ rho x) +
        dist (clippedPotential N alpha δ rho x) (densityPotential N alpha rho x0) :=
      dist_triangle _ _ _
    _ ≤ dist (densityPotential N alpha rho x) (clippedPotential N alpha δ rho x) +
        (dist (clippedPotential N alpha δ rho x) (clippedPotential N alpha δ rho x0) +
          dist (clippedPotential N alpha δ rho x0) (densityPotential N alpha rho x0)) := by
      exact add_le_add le_rfl (dist_triangle _ _ _)
    _ ≤ K * δ ^ alpha * kernelMassOne N alpha +
        (dist (clippedPotential N alpha δ rho x) (clippedPotential N alpha δ rho x0) +
          K * δ ^ alpha * kernelMassOne N alpha) := by
      exact add_le_add hxerror' (add_le_add le_rfl h0error')
    _ < ε := by linarith

private theorem clippedKernel_row_tendsto_zero {N : ℕ} {alpha δ : ℝ}
    (haN : alpha < (N : ℝ)) (y : Space N) :
    Tendsto (fun x : Space N => clippedKernel N alpha δ (x - y))
      (cocompact (Space N)) (𝓝 0) := by
  have hnorm : Tendsto (fun x : Space N => ‖x - y‖) (cocompact (Space N)) atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_norm_cocompact_atTop (E := Space N)).eventually_ge_atTop
      (b + ‖y‖)] with x hx
    have hn := norm_sub_norm_le x y
    linarith
  have hmax : Tendsto (fun x : Space N => max δ ‖x - y‖) (cocompact (Space N)) atTop :=
    tendsto_atTop_mono (fun x => le_max_right δ ‖x - y‖) hnorm
  have hpow := (tendsto_rpow_neg_atTop (sub_pos.mpr haN)).comp hmax
  have hexp : -((N : ℝ) - alpha) = alpha - (N : ℝ) := by ring
  simpa only [Function.comp_def, hexp, zero_mul, mul_zero, clippedKernel] using
    hpow.const_mul (rieszConstant N alpha)

/-- The clipped potential decays for every L1 density. -/
theorem clippedPotential_tendsto_zero {N : ℕ} {alpha δ : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) (hδ : 0 < δ) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) :
    Tendsto (clippedPotential N alpha δ rho) (cocompact (Space N)) (𝓝 0) := by
  letI : (cocompact (Space N)).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    infer_instance
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := lebesgue N) (l := cocompact (Space N))
    (F := fun x y => clippedKernel N alpha δ (x - y) * rho y)
    (f := fun _ => (0 : ℝ))
    (fun y => (rieszConstant N alpha * δ ^ (alpha - (N : ℝ))) * ‖rho y‖)
    (Eventually.of_forall (fun x => (clipped_row_measurable hδ x).aestronglyMeasurable.mul
      hrho.aestronglyMeasurable))
    (Eventually.of_forall (fun x => Eventually.of_forall (clipped_row_norm_le ha haN hδ rho x)))
    (hrho.norm.const_mul (rieszConstant N alpha * δ ^ (alpha - (N : ℝ))))
    (Eventually.of_forall (fun y => by
      simpa only [zero_mul] using (clippedKernel_row_tendsto_zero haN y).mul_const (rho y)))
  change Tendsto (fun x => ∫ y, clippedKernel N alpha δ (x - y) * rho y ∂lebesgue N)
    (cocompact (Space N)) (𝓝 0)
  simpa only [integral_zero] using hlim

/-- The original source decay criterion, with no bound required near the
origin: essential tail bounds tending to zero plus whole-space L1. -/
theorem densityPotential_tendsto_zero {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N))
    (htail : ∀ ε > 0, ∃ R > 0, ∀ᵐ y ∂lebesgue N, R ≤ ‖y‖ → ‖rho y‖ ≤ ε) :
    Tendsto (densityPotential N alpha rho) (cocompact (Space N)) (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let A : ℝ := kernelMassOne N alpha
  have hA : 0 ≤ A := kernelMassOne_nonneg ha haN
  let η : ℝ := ε / (2 * (A + 1))
  have hden : 0 < 2 * (A + 1) := by linarith
  have hη : 0 < η := div_pos hε hden
  have hηeq : η * (A + 1) = ε / 2 := by
    dsimp [η]
    field_simp [ne_of_gt (by linarith : 0 < A + 1)] <;> ring
  have hηA : η * A < ε / 2 := by nlinarith
  obtain ⟨R, hR, hb⟩ := htail η hη
  have hclip : ∀ᶠ x in cocompact (Space N), ‖clippedPotential N alpha 1 rho x‖ < ε / 2 := by
    simpa only [dist_zero_right] using Metric.tendsto_nhds.1
      (clippedPotential_tendsto_zero ha haN (by norm_num : (0 : ℝ) < 1) hrho)
      (ε / 2) (half_pos hε)
  filter_upwards [hclip, (tendsto_norm_cocompact_atTop (E := Space N)).eventually_ge_atTop
    (R + 2)] with x hcx hx
  have hlocal : ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x 2 → ‖rho y‖ ≤ η := by
    filter_upwards [hb] with y hy
    intro hxy
    apply hy
    have hdist : ‖x - y‖ < 2 := by
      simpa only [Metric.mem_ball, dist_comm y x, dist_eq_norm] using hxy
    have hn := norm_sub_norm_le x y
    linarith
  have he := (densityPotential_clipped_error hN ha haN hrho
    (x0 := x) (R := 2) (K := η) (δ := 1) (by norm_num) hη.le hlocal
    (by norm_num) (by norm_num) (x := x) (by simp)).2
  have he' : ‖densityPotential N alpha rho x - clippedPotential N alpha 1 rho x‖ ≤ η * A := by
    simpa only [Real.one_rpow, mul_one, A] using he
  rw [dist_zero_right]
  calc
    ‖densityPotential N alpha rho x‖ =
        ‖(densityPotential N alpha rho x - clippedPotential N alpha 1 rho x) +
          clippedPotential N alpha 1 rho x‖ := by rw [sub_add_cancel]
    _ ≤ ‖densityPotential N alpha rho x - clippedPotential N alpha 1 rho x‖ +
        ‖clippedPotential N alpha 1 rho x‖ := norm_add_le _ _
    _ < ε := by linarith

end TfcTf000.PotentialRegularity
