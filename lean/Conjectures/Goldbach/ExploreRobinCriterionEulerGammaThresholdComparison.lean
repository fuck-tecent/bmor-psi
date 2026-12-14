import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.ExploreRobinCriterionEulerGammaThresholdComparison :
    (letI := Classical.propDecidable;
    ∀ (n E_γ c_R ε : ℝ), Real.exp (Real.exp 1) < n → 0 < E_γ → 0 < c_R → 0 < ε →
      let LL := Real.log (Real.log n);
      (E_γ * n * LL + c_R * n / LL - E_γ * n * LL) / (E_γ * n * LL) =
        c_R / (E_γ * LL ^ 2) ∧
      (Real.sqrt (c_R / (E_γ * ε)) ≤ LL → c_R / (E_γ * LL ^ 2) ≤ ε)) := by
  intro n E_γ c_R ε hn hE hc hε
  dsimp only
  set L := Real.log (Real.log n)
  have hn_pos : 0 < n := (Real.exp_pos _).trans hn
  have hlog : Real.exp 1 < Real.log n := (Real.lt_log_iff_exp_lt hn_pos).mpr hn
  have hL : 0 < L := Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans hlog)
  constructor
  · field_simp [ne_of_gt hn_pos, ne_of_gt hE, ne_of_gt hL] <;> ring
  · intro hcut
    have hsquared := (sq_le_sq₀ (Real.sqrt_nonneg _) hL.le).2 hcut
    rw [Real.sq_sqrt (by positivity)] at hsquared
    have hscaled := (div_le_iff₀ (mul_pos hE hε)).mp hsquared
    apply (div_le_iff₀ (mul_pos hE (sq_pos_of_pos hL))).mpr
    calc
      c_R ≤ L ^ 2 * (E_γ * ε) := hscaled
      _ = ε * (E_γ * L ^ 2) := by ring
