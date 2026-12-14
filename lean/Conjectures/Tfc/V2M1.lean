import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Tfc.V2M1 : (by
    classical
    exact
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (T : H →L[ℝ] H) (W : Submodule ℝ H) [FiniteDimensional ℝ W],
        (∀ x ∈ W, x ≠ 0 → inner ℝ (T x) x < 0) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ B : H →L[ℝ] H, ‖B - T‖ < δ →
          ∀ x ∈ W, inner ℝ (B x) x ≤ -(δ - ‖B - T‖) * ‖x‖ ^ 2) := by
  classical
  intro H _ _ T W _ hneg
  let S := Metric.sphere (0 : W) 1
  let q : W → ℝ := fun z => inner ℝ (T (z : H)) (z : H)
  have hq : Continuous q :=
    (T.continuous.comp continuous_subtype_val).inner continuous_subtype_val
  have unit (x : H) (hx : x ∈ W) (hx0 : x ≠ 0) :
      ∃ z ∈ S, x = ‖x‖ • (z : H) := by
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let z : W := ‖x‖⁻¹ • (⟨x, hx⟩ : W)
    have hz : (z : H) = ‖x‖⁻¹ • x := rfl
    refine ⟨z, ?_, ?_⟩
    · change dist z (0 : W) = 1
      rw [dist_zero_right]
      change ‖(z : H)‖ = 1
      rw [hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    · rw [hz, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have uniform : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ W, inner ℝ (T x) x ≤ -δ * ‖x‖ ^ 2 := by
    by_cases hS : S.Nonempty
    · obtain ⟨z, hz, hmax⟩ :=
        (isCompact_sphere (0 : W) 1).exists_isMaxOn hS hq.continuousOn
      have hz_norm : ‖(z : H)‖ = 1 := by
        change ‖z‖ = 1
        simpa [S, Metric.mem_sphere, dist_zero_right] using hz
      have hz_ne : (z : H) ≠ 0 := by
        intro he
        simp [he] at hz_norm
      have hz_neg : q z < 0 := hneg z z.property hz_ne
      refine ⟨-q z, neg_pos.mpr hz_neg, ?_⟩
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0]
      obtain ⟨w, hw, hxw⟩ := unit x hx hx0
      have hscale : inner ℝ (T x) x = ‖x‖ ^ 2 * q w := by
        conv_lhs => rw [hxw]
        simp only [map_smul, real_inner_smul_left, real_inner_smul_right, q]
        ring
      calc
        inner ℝ (T x) x = ‖x‖ ^ 2 * q w := hscale
        _ ≤ ‖x‖ ^ 2 * q z := mul_le_mul_of_nonneg_left (hmax hw) (sq_nonneg _)
        _ = -(-q z) * ‖x‖ ^ 2 := by ring
    · refine ⟨1, zero_lt_one, ?_⟩
      intro x hx
      have hx0 : x = 0 := by
        by_contra hx0
        obtain ⟨w, hw, _⟩ := unit x hx hx0
        exact hS ⟨w, hw⟩
      simp [hx0]
  obtain ⟨δ, hδ, hT⟩ := uniform
  refine ⟨δ, hδ, ?_⟩
  intro B _ x hx
  have herr : inner ℝ ((B - T) x) x ≤ ‖B - T‖ * ‖x‖ ^ 2 := by
    calc
      _ ≤ ‖(B - T) x‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ (‖B - T‖ * ‖x‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖B - T‖ * ‖x‖ ^ 2 := by ring
  simp only [sub_apply, inner_sub_left] at herr
  linarith [hT x hx, herr]
