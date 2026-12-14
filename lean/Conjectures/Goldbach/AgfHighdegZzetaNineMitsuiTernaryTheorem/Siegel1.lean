import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.SiegelLandau
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.HeckeAnalytic
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.CycloZeta

/- Adapted from zc635, QGold5Siegel1, Apache-2.0.
A putative zero at one would cancel the zeta pole, allowing the Landau
argument on the entire right half-plane. -/

open NumberField Filter Topology
noncomputable section
namespace CMGoldNine

private lemma tendsto_real_right_one :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
  simpa using (Complex.continuous_ofReal.continuousWithinAt
    (x := (1 : ℝ)) (s := Set.Ioi 1)).tendsto

private lemma unbounded_zeta_product {A : ℂ → ℂ} (hA : ContinuousAt A 1) (hA1 : A 1 ≠ 0)
    {M : ℝ} (hb : ∀ s : ℂ, 1 < s.re → ‖riemannZeta s * A s‖ ≤ M) : False := by
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_real_right_one, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun h => (show 1 < x from hx).ne' (Complex.ofReal_eq_one.mp h)
  have h₁ := ((riemannZeta_residue_one.comp ht).mul (hA.tendsto.comp tendsto_real_right_one)).norm
  have h₂ := (tendsto_real_right_one.sub_const (1 : ℂ)).norm.mul_const M
  have h : ‖(1 : ℂ) * A 1‖ ≤ ‖(1 : ℂ) - 1‖ * M := by
    refine le_of_tendsto_of_tendsto h₁ h₂ ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    change ‖((x : ℂ) - 1) * riemannZeta x * A x‖ ≤ ‖(x : ℂ) - 1‖ * M
    rw [mul_assoc, norm_mul]
    exact mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg _)
  rw [one_mul,sub_self,norm_zero,zero_mul] at h
  exact (norm_pos_iff.mpr hA1).not_ge h

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  [IsPrincipalIdealRing (𝓞 K)]

/-- Nonvanishing criterion in terms of an entire zeta factor nonzero at one. -/
lemma ideal_LSeries_ne_zero_of_quadratic {d : 𝓞 K} (hd : d ≠ 0)
    {χ : QChar d} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1)
    {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : ∀ I, ‖ξ I‖ ≤ 1)
    (hχξ : ∀ z : 𝓞 K, z ≠ 0 → ξ (spanI z) = qCharEval χ z)
    {F : ℂ → ℂ} (hF1 : ContinuousAt F 1)
    (hF : ∀ s : ℂ, 1 < s.re → F s = LSeries (qDirCoeff ξ) s)
    {A : ℂ → ℂ} (hA : Differentiable ℂ A) (hA1 : A 1 ≠ 0)
    (hzeta : ∀ s : ℂ, 1 < s.re →
      LSeries (qDirCoeff (idealOne K)) s = riemannZeta s * A s) : F 1 ≠ 0 := by
  intro hzero
  obtain ⟨Lext,hdiff,he⟩ := analytic_ideal_character hd hχ hχξ
  have hc : ContinuousAt Lext 1 :=
    (hdiff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num))).continuousAt
  have hL1 : Lext 1 = 0 := by
    refine Eq.trans ?_ hzero
    refine tendsto_nhds_unique_of_eventuallyEq (hc.tendsto.comp tendsto_real_right_one)
      (hF1.tendsto.comp tendsto_real_right_one) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (he x hx).trans (hF x hx).symm
  let P : ℂ → ℂ := fun s => A s * Lext s
  have hP : DifferentiableOn ℂ P {s : ℂ | 0 < s.re} := hA.differentiableOn.mul hdiff
  have hP1 : P 1 = 0 := by rw [show P 1 = A 1 * Lext 1 from rfl, hL1, mul_zero]
  have hreg := OAI.LargePrimeGaps.regularizedZetaProduct_differentiableOn hP
  have hprod : ∀ s : ℂ, 1 < s.re → OAI.LargePrimeGaps.regularizedZetaProduct P s =
      LSeries (qDirCoeff (idealOne K)) s * LSeries (qDirCoeff ξ) s := by
    intro s hs
    have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
    rw [OAI.LargePrimeGaps.regularizedZetaProduct_eq (zero_lt_one.trans hs) hs1,
      hP1, zero_div, sub_zero, hzeta s hs, ← he s hs, mul_assoc]
  obtain ⟨M,hM⟩ := landau_ideal_bound hξ (ideal_quadratic_values hχ2 hχξ) hreg hprod
  refine unbounded_zeta_product hA.continuous.continuousAt hA1 (M := M) ?_
  intro s hs
  rw [← hzeta s hs]
  exact hM s hs

/-- A nonprincipal quadratic character descending to ideals gives a
nonvanishing Hecke function at one. -/
theorem qLFunction_ne_zero_at_one_of_quadratic
    (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] [IsPrincipalIdealRing (𝓞 K)]
    (p : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p ^ 2} ℚ K]
    {d : 𝓞 K} (hd : d ≠ 0) {χ : QChar d} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1)
    {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : ∀ I, ‖ξ I‖ ≤ 1)
    (hχξ : ∀ z : 𝓞 K, z ≠ 0 → ξ (spanI z) = qCharEval χ z)
    (hF1 : ContinuousAt (qLFunction ξ) 1) : qLFunction ξ 1 ≠ 0 := by
  refine ideal_LSeries_ne_zero_of_quadratic hd hχ hχ2 hξ hχξ hF1
    (fun _ hs => qLFunction_eq_LSeries hξ hs) (cycloFactor_differentiable p)
    (cycloFactor_ne_zero_of_one_le_re p (by norm_num)) ?_
  intro s hs
  rw [qDirCoeff_idealOne, LSeries_qRepCount_eq_qZeta K p hs]
  rfl

end CMGoldNine
end
