import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomSelfShift
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomDot
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomChart

/-! Same-cusp energy and its approximation by the residue kernel. -/
noncomputable section
open MeasureTheory Finset ComplexConjugate
namespace Dwork.Tau.Mean.Geom

theorem self_error {r : ℕ} (_hr : 0 < r) {M T₁ T₂ T z : ℝ}
    (hM : 32 ≤ M) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hT : T = Real.sqrt T₁ * Real.sqrt T₂)
    (hz : 1 ≤ z) (hz₁ : T/T₁ ≤ z) (hz₂ : T/T₂ ≤ z) {β₁ β₂ : Beta}
    (h₁ : GoodBeta β₁) (h₂ : GoodBeta β₂) :
    ‖((M/T:ℝ):ℂ) * dot r (seed T₁ (fc M) β₁) (seed T₂ (fc M) β₂) - off M T r β₁ β₂‖ ≤
      10^20 * (1 + ∑ c ∈ mods T r, M*z/|(c:ℝ)|) := by
  have h0 : 0 < T := by rw [hT]; positivity
  have hM0 : 0 < M := by linarith
  have hF := chartTest_seed hT₁ h₁ (plain_fc_measurable M) ⟨2,plain_fc_bound hM⟩
  have hG := chartTest_seed hT₂ h₂ (plain_fc_measurable M) ⟨2,plain_fc_bound hM⟩
  rw [dot_eq_tsum r hF hG,
    plain_tsum r hT₁ hT₂ hT h₁ h₂ (plain_fc_measurable M) (plain_fc_measurable M)
      ⟨2,fun x => ⟨plain_fc_bound hM x,plain_fc_bound hM x⟩⟩
      (plain_fc_periodic M) (plain_fc_periodic M)
      (summable_of_hasFiniteSupport (dot_integral_finite r hF hG))]
  unfold off
  rw [mul_add, add_sub_assoc, Finset.mul_sum, ← sum_sub_distrib, mul_add (10^20:ℝ),
    mul_one, Finset.mul_sum]
  refine (norm_add_le _ _).trans (add_le_add (plain_diag hM hT₁ hT₂ hT h₁ h₂)
    ((norm_sum_le _ _).trans (sum_le_sum (fun c hc => ?_))))
  have hc0 : c ≠ 0 := (mem_filter.mp hc).2.1
  have hs : M/T * (T / |(c:ℝ)|) = M/|(c:ℝ)| := by field_simp
  rw [← mul_assoc, ← Complex.ofReal_mul, hs, Complex.ofReal_mul,
    mul_assoc, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (plain_block_error hM hT₁ hT₂ hT hz hz₁ hz₂ h₁ h₂ hc0)
    (by positivity)).trans ?_
  exact le_of_eq (by ring)

end Dwork.Tau.Mean.Geom
