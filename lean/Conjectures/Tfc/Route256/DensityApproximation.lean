import Conjectures.Tfc.Tf039.CriticalProfileTruncations
import Conjectures.Tfc.Route256.ExistenceBounds
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace TfcTf000.CriticalProfile
theorem truncate_energy_general {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    {rho : Profile N} (hm : AEStronglyMeasurable rho (lebesgue N)) (hnn : NonnegativeAE rho)
    (hI : Integrable (AlphaZero.pairIntegrand (rieszKernel N alpha) rho rho) ((lebesgue N).prod (lebesgue N))) :
    Tendsto (fun j => rieszDensityEnergy N alpha (densityTruncation rho j)) atTop (𝓝 (rieszDensityEnergy N alpha rho)) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hjI (j : ℕ) : Integrable (AlphaZero.pairIntegrand (rieszKernel N alpha)
      (densityTruncation rho j) (densityTruncation rho j)) ((lebesgue N).prod (lebesgue N)) :=
    riesz_pair_integrable_of_memLp_one_two hN ha haN
      (Eventually.of_forall fun x => (densityTruncation_bounds rho j x).1)
      (bounded_compact_memLp (densityTruncation_measurable hm j)
        (densityTruncation_bounds rho j) (densityTruncation_zero_exterior rho j) 1)
      (bounded_compact_memLp (densityTruncation_measurable hm j)
        (densityTruncation_bounds rho j) (densityTruncation_zero_exterior rho j) 2)
  have hfst := (MeasureTheory.Measure.quasiMeasurePreserving_fst
    (μ := lebesgue N) (ν := lebesgue N)).ae hnn
  have hsnd := (MeasureTheory.Measure.quasiMeasurePreserving_snd
    (μ := lebesgue N) (ν := lebesgue N)).ae hnn
  have hbound (j : ℕ) : ∀ᵐ z ∂((lebesgue N).prod (lebesgue N)),
      ‖AlphaZero.pairIntegrand (rieszKernel N alpha)
        (densityTruncation rho j) (densityTruncation rho j) z‖ ≤
      AlphaZero.pairIntegrand (rieszKernel N alpha) rho rho z := by
    filter_upwards [hfst, hsnd] with z hz1 hz2
    have hk : 0 ≤ rieszKernel N alpha (z.1 - z.2) := rieszKernel_nonneg ha haN _
    have htrN1 := (densityTruncation_bounds rho j z.1).1
    have htrN2 := (densityTruncation_bounds rho j z.2).1
    have hpair : 0 ≤ AlphaZero.pairIntegrand (rieszKernel N alpha)
        (densityTruncation rho j) (densityTruncation rho j) z :=
      mul_nonneg (mul_nonneg htrN1 hk) htrN2
    rw [Real.norm_eq_abs, abs_of_nonneg hpair]
    change densityTruncation rho j z.1 * rieszKernel N alpha (z.1 - z.2) *
      densityTruncation rho j z.2 ≤ rho z.1 * rieszKernel N alpha (z.1 - z.2) * rho z.2
    exact mul_le_mul (mul_le_mul_of_nonneg_right (densityTruncation_le hz1 j) hk)
      (densityTruncation_le hz2 j) htrN2 (mul_nonneg hz1 hk)
  have hpoint : ∀ᵐ z ∂((lebesgue N).prod (lebesgue N)), Tendsto
      (fun j => AlphaZero.pairIntegrand (rieszKernel N alpha)
        (densityTruncation rho j) (densityTruncation rho j) z) atTop
      (𝓝 (AlphaZero.pairIntegrand (rieszKernel N alpha) rho rho z)) := by
    filter_upwards [hfst, hsnd] with z hz1 hz2
    exact ((densityTruncation_point_tendsto hz1).mul_const
      (rieszKernel N alpha (z.1 - z.2))).mul (densityTruncation_point_tendsto hz2)
  exact tendsto_integral_of_dominated_convergence
    (AlphaZero.pairIntegrand (rieszKernel N alpha) rho rho)
    (fun j => (hjI j).aestronglyMeasurable) hI hbound hpoint

theorem approximate_three {N : ℕ} (hN : 1 ≤ N) {alpha a b : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (h1 : 0 < a) (h2 : 0 < b) {rho : Profile N} (hnn : NonnegativeAE rho)
    (ma : MemLp rho (ENNReal.ofReal a) (lebesgue N)) (mb : MemLp rho (ENNReal.ofReal b) (lebesgue N))
    (hi : Integrable (AlphaZero.pairIntegrand (rieszKernel N alpha) rho rho) ((lebesgue N).prod (lebesgue N)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : Profile N) (K : NNReal) (B R : ℝ), 0 ≤ R ∧ LipschitzWith K f ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ B) ∧ (∀ x, R < ‖x‖ → f x = 0) ∧
      dist (localLq a f) (localLq a rho) < ε ∧ dist (localLq b f) (localLq b rho) < ε ∧
      dist (rieszDensityEnergy N alpha f) (rieszDensityEnergy N alpha rho) < ε := by
  have near {s : ℕ → ℝ} {x : ℝ} (h : Tendsto s atTop (𝓝 x)) :
      ∀ᶠ j in atTop, dist (s j) x < ε/2 := h.eventually (Metric.ball_mem_nhds x (half_pos hε))
  have e1 := near (densityTruncation_power_tendsto h1 hnn ma)
  have e2 := near (densityTruncation_power_tendsto h2 hnn mb)
  have e3 := near (truncate_energy_general hN ha haN ma.aestronglyMeasurable hnn hi)
  obtain ⟨j,hj1,hj2,hj3⟩ := (e1.and (e2.and e3)).exists
  obtain ⟨g,hk,hB,hR,hpow,_,hD⟩ := exists_bounded_compact_tests_moments_energy hN ha haN
    (by positivity : 0 ≤ (j:ℝ)+1) (by positivity : 0 ≤ (j:ℝ)+1)
    (densityTruncation_measurable ma.aestronglyMeasurable j) (densityTruncation_bounds rho j) (densityTruncation_zero_exterior rho j)
  obtain ⟨k,hk1,hk2,hk3⟩ := ((near (hpow a h1)).and
    ((near (hpow b h2)).and (near hD))).exists
  obtain ⟨K,hK⟩ := hk k
  refine ⟨g k,K,(j:ℝ)+1,(j:ℝ)+1+2,by positivity,hK,hB k,hR k,?_,?_,?_⟩
  · exact (dist_triangle _ _ _).trans_lt ((add_lt_add hk1 hj1).trans_le (by linarith))
  · exact (dist_triangle _ _ _).trans_lt ((add_lt_add hk2 hj2).trans_le (by linarith))
  · exact (dist_triangle _ _ _).trans_lt ((add_lt_add hk3 hj3).trans_le (by linarith))
end TfcTf000.CriticalProfile
