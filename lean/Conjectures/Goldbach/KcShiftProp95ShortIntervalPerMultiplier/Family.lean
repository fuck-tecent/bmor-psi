import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Height
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs
namespace KcShift95
open Filter

lemma eventually_log_half : ∀ᶠ x : ℝ in atTop,
    1 ≤ Real.log x ∧ Real.log x / 2 ≤ Real.log (auxHeight x:ℝ) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (2*Real.log 4))] with x hx hl
  obtain ⟨hlo,_⟩ := auxHeight_log_bounds hx
  have h1 := (le_max_left _ _).trans hl
  have h2 := (le_max_right _ _).trans hl
  exact ⟨h1,by linarith⟩

lemma eventually_loglog_le_height_power {C θ : ℝ} (hC : 0 < C) (hθ : 0 < θ) :
    ∀ᶠ x : ℝ in atTop, C*Real.log (Real.log x) ≤ Real.log (auxHeight x:ℝ)^θ := by
  have hε : 0 < (1/2:ℝ)^θ/C := div_pos (Real.rpow_pos_of_pos (by norm_num) _) hC
  filter_upwards [eventually_log_half,
    Real.tendsto_log_atTop.eventually ((isLittleO_log_rpow_atTop hθ).bound hε)] with x hx hb
  have hl : 0 < Real.log x := by linarith [hx.1]
  have hll : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hx.1
  have hb' : Real.log (Real.log x) ≤ ((1/2:ℝ)^θ/C)*(Real.log x)^θ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hll,
      abs_of_nonneg (Real.rpow_nonneg hl.le _)] using hb
  calc C*Real.log (Real.log x) ≤ C*(((1/2:ℝ)^θ/C)*(Real.log x)^θ) :=
        mul_le_mul_of_nonneg_left hb' hC.le
    _ = (Real.log x/2)^θ := by
        rw [show Real.log x/2 = (1/2:ℝ)*Real.log x by ring, Real.mul_rpow (by norm_num) hl.le]
        field_simp
    _ ≤ Real.log (auxHeight x:ℝ)^θ := Real.rpow_le_rpow (by positivity) hx.2 hθ.le

noncomputable def stdLam (x B : ℝ) (i : ℕ) : ℝ :=
  (7:ℝ)^(i-1)*B*Real.log (Real.log x)

/-- Standard fixed-shift marks form an admissible family at the comparable dyadic carrier. -/
lemma eventually_family {B θ : ℝ} (hB : 0 < B) (hθ : 0 < θ) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, KcThm26.Family (auxHeight x) k (stdLam x B) B θ := by
  have hC : 0 < (7:ℝ)^(k-1)*B := by positivity
  filter_upwards [eventually_ge_atTop (4:ℝ), eventually_loglog_le_height_power hC hθ] with x hx hu
  refine ⟨?_,?_,?_⟩
  · simpa [stdLam] using lower_mark_transfer hx hB.le (le_refl (B*Real.log (Real.log x)))
  · simpa [stdLam,mul_assoc] using hu
  · intro i hi hik
    dsimp [stdLam]
    have he : i = (i-1)+1 := by omega
    have hp : (7:ℝ)^i = 7^(i-1)*7 := by
      conv_lhs => rw [he]
      rw [pow_succ]
    rw [hp]
    ring_nf
    exact le_rfl
end KcShift95
