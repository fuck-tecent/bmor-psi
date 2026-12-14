import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.Sparse
import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.LowerScore

noncomputable section
namespace PreGcd
open Finset Real Filter

private theorem absorb {W : ℕ} (hw : Suitable W) {A b : ℝ} (ha : 0 < A) (hb : 0 < b) :
    ∀ᶠ X : ℕ in atTop, A * ((X:ℝ)^2 * Real.sqrt X) ≤
      b / 4 * (X:ℝ)^3 / W / Real.log X ^ 3 := by
  have hw' : (0:ℝ)<W := by exact_mod_cast hw.1
  have e := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (show (0:ℝ) < 1/2 by norm_num)).def
    (show 0 < b / (4*A*W) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually e, eventually_ge_atTop 2] with X hx hX
  have hx1 : (1:ℝ) < X := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans hx1
  have hl := Real.log_pos hx1
  have hy : Real.log X ^ 3 ≤ b / (4*A*W) * Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    simpa [Real.norm_eq_abs, abs_of_pos hl, abs_of_nonneg (Real.rpow_nonneg hx0.le _)] using hx
  have he := mul_le_mul_of_nonneg_left hy (show 0 ≤ A * ((X:ℝ)^2 * Real.sqrt X) by positivity)
  apply (le_div_iff₀ (pow_pos hl 3)).mpr
  refine he.trans (le_of_eq ?_)
  rw [show A * ((X:ℝ)^2 * Real.sqrt X) * (b / (4*A*W) * Real.sqrt X) =
      A * (X:ℝ)^2 * (b / (4*A*W)) * (Real.sqrt X)^2 by ring, Real.sq_sqrt hx0.le]
  field_simp

theorem obstruction {A K : ℝ} (ha : 0 < A) (hk : 0 < K)
    (hup : ∀ W : ℕ, Suitable W → ∀ᶠ X : ℕ in atTop,
      (∑ t ∈ times W X, score (target W t)) ≤ A * ((X:ℝ)^2 * Real.sqrt X) +
        K * Real.sqrt (density W) * (X:ℝ)^3 / W / Real.log X ^ 3) :
    ¬ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ((S N).card:ℝ)^2 * Real.log N ≤ 100*score N := by
  rintro ⟨N₀,h⟩
  obtain ⟨b,hb,hlow⟩ := score_lower h
  obtain ⟨W,hW,hw⟩ := density_small (show 0 < (b/(4*K))^2 by positivity)
  have hs : K * Real.sqrt (density W) ≤ b/4 := by
    have h₀ : Real.sqrt (density W) ≤ b/(4*K) :=
      (Real.sqrt_le_iff.mpr ⟨by positivity, hw⟩)
    calc
      _ ≤ K * (b/(4*K)) := mul_le_mul_of_nonneg_left h₀ hk.le
      _ = _ := by field_simp
  obtain ⟨X,h₁,h₂,h₃,h₄⟩ := ((hlow W hW).and ((hup W hW).and
    ((absorb hW ha hb).and (eventually_ge_atTop 2)))).exists
  have hwp : (0:ℝ)<W := by exact_mod_cast hW.1
  have hxp : (1:ℝ)<X := by exact_mod_cast h₄
  have hl := Real.log_pos hxp
  have hi : K * Real.sqrt (density W) * (X:ℝ)^3 / W / Real.log X ^ 3 ≤
      b / 4 * (X:ℝ)^3 / W / Real.log X ^ 3 := by gcongr
  have hpos : 0 < b * (X:ℝ)^3 / W / Real.log X ^ 3 := by positivity
  rw [show b/4 * (X:ℝ)^3 / W / Real.log X ^ 3 =
    (b * (X:ℝ)^3 / W / Real.log X ^ 3) / 4 by ring] at h₃ hi
  linarith only [h₁,h₂,h₃,hi,hpos]

end PreGcd
