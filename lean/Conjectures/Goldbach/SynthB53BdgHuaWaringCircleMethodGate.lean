import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.SynthB53BdgHuaWaringCircleMethodGate : (letI := Classical.propDecidable;
∀ (k s : ℕ) (P M E_maj E_min : ℝ),
  5 ≤ k → k * (k + 1) + 1 ≤ s → (2 : ℝ) ^ (2 * k * (k + 1)) ≤ P → 0 < M →
  let delta : ℝ := 1 / (2 * (k : ℝ) * ((k : ℝ) + 1))
  |E_maj| ≤ (1 / 4 : ℝ) * M → |E_min| ≤ (1 / 2 : ℝ) * P ^ (-delta) * M →
  ((k : ℝ) * (Real.log (k : ℝ) + 2) < (k : ℝ) * ((k : ℝ) + 1) ∧ (k : ℝ) * ((k : ℝ) + 1) < (2 : ℝ) ^ k) ∧
  (P ^ (-delta) ≤ 1 / 2) ∧
  ((1 / 2 : ℝ) * M ≤ M + E_maj + E_min ∧ 0 < M + E_maj + E_min)) := by
  intro k s P M E_maj E_min hk _hs hP hM
  dsimp only
  intro hmaj hmin
  have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : 0 < (k : ℝ) := by linarith
  have hlog := Real.log_lt_sub_one_of_pos hkpos (by linarith)
  have hdegrees : ∀ n : ℕ, 5 ≤ n → n * (n + 1) < 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      calc
        (n + 1) * (n + 1 + 1) ≤ (n + 1) * (n * 2) :=
          Nat.mul_le_mul_left _ (by omega)
        _ = n * (n + 1) * 2 := by ring
        _ < 2 ^ n * 2 := Nat.mul_lt_mul_of_pos_right ih (by decide)
        _ = 2 ^ (n + 1) := (pow_succ _ _).symm
  let d : ℝ := 2 * (k : ℝ) * ((k : ℝ) + 1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hcast : ((2 * k * (k + 1) : ℕ) : ℝ) = d := by push_cast; rfl
  have hhalf : P ^ (-(1 / d)) ≤ 1 / 2 := by
    calc
      P ^ (-(1 / d)) ≤ ((2 : ℝ) ^ (2 * k * (k + 1))) ^ (-(1 / d)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hP (by
          exact neg_nonpos.mpr (one_div_nonneg.mpr hd.le))
      _ = (2 : ℝ) ^ (-1 : ℝ) := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), hcast]
        congr 1
        field_simp [hd.ne']
      _ = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
  have hminor : |E_min| ≤ 1 / 4 * M := calc
    |E_min| ≤ 1 / 2 * P ^ (-(1 / d)) * M := hmin
    _ ≤ 1 / 2 * (1 / 2) * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf (by norm_num)) hM.le
    _ = 1 / 4 * M := by ring
  -- Absolute-error lower bound adapted from ZanyDReam and OpenAI Codex,
  -- goldbach-grh-circle-toolkit, SeparatedMomentFloorKit.
  have hfloor : 1 / 2 * M ≤ M + E_maj + E_min := by
    linarith only [(abs_le.mp hmaj).1, (abs_le.mp hminor).1]
  refine ⟨⟨mul_lt_mul_of_pos_left (by linarith only [hlog]) hkpos, ?_⟩,
    hhalf, hfloor, lt_of_lt_of_le (by positivity) hfloor⟩
  exact_mod_cast hdegrees k hk
