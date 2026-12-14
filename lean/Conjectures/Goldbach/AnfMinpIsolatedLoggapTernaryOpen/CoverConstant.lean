import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Filter
open scoped Topology

namespace Goldbach.IsolatedLoggap


noncomputable def gabdullinCoverLimit (δ M K ξ : ℝ) : ℝ :=
  K * (1 - 1 / ξ) / (2 * M * (K + 2) * Real.log ξ) * Real.log (1 / (2 * δ))



theorem gabdullinCoverLimit_bounds {δ M K ξ : ℝ}
    (hδ : 0 < δ) (hδ₂ : δ < 1 / 2) (hM : 6 < M) (hK : 0 < K) (hξ : 1 < ξ) :
    K / (K + 2) * (1 / ξ) * (Real.log (1 / (2 * δ)) / (2 * M)) ≤
      gabdullinCoverLimit δ M K ξ ∧
    gabdullinCoverLimit δ M K ξ < Real.log (1 / (2 * δ)) / 12 := by
  have hMpos : 0 < M := by linarith
  have hξpos : 0 < ξ := by linarith
  have hlog := Real.log_pos hξ
  have hL : 0 < Real.log (1 / (2 * δ)) :=
    Real.log_pos ((lt_div_iff₀ (by positivity)).2 (by linarith))
  have hspacingLow : 1 / ξ ≤ (1 - 1 / ξ) / Real.log ξ := by
    apply (le_div_iff₀ hlog).2
    have h := (div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos hξpos) hξpos.le)
    rw [sub_div, div_self hξpos.ne'] at h
    rwa [one_div_mul_eq_div]
  have hspacingHigh : (1 - 1 / ξ) / Real.log ξ ≤ 1 := by
    apply (div_le_iff₀ hlog).2
    simpa [one_div] using Real.one_sub_inv_le_log_of_pos hξpos
  have hKratio : 0 ≤ K / (K + 2) := by positivity
  rw [show gabdullinCoverLimit δ M K ξ =
    K / (K + 2) * ((1 - 1 / ξ) / Real.log ξ) * (Real.log (1 / (2 * δ)) / (2 * M)) by
    unfold gabdullinCoverLimit
    field_simp]
  constructor
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hspacingLow hKratio) (by positivity)
  · calc
      _ ≤ (K / (K + 2) * 1) * (Real.log (1 / (2 * δ)) / (2 * M)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hspacingHigh hKratio)
          (by positivity)
      _ ≤ 1 * (Real.log (1 / (2 * δ)) / (2 * M)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [mul_one]
        exact (div_le_one (by positivity)).2 (by linarith)
      _ < _ := by
        rw [one_mul]
        apply div_lt_div_of_pos_left hL (by norm_num)
        linarith




theorem exists_gabdullinCoverLimit_bounds {δ r : ℝ} (K₀ : ℕ)
    (hδ : 0 < δ) (hδ₂ : δ < 1 / 2) (hr : 0 < r)
    (hl : (10 : ℝ) ^ (2 * δ) < Real.log (1 / (2 * δ)) / 12)
    (hu : Real.log (1 / (2 * δ)) / 12 ≤ 100) :
    ∃ (K : ℕ) (M ξ : ℝ), K₀ ≤ K ∧ 0 < K ∧ 6 < M ∧ M ≤ 7 ∧ M - 6 < r ∧
      1 < ξ ∧ ξ - 1 < r ∧ (10 : ℝ) ^ (2 * δ) < gabdullinCoverLimit δ M K ξ ∧
      gabdullinCoverLimit δ M K ξ < 100 := by
  let L := Real.log (1 / (2 * δ))
  let F (t : ℝ) := (1 / (1 + 2 * t)) * (1 / (1 + t)) * (L / (2 * (6 + t)))
  have hcont : ContinuousAt F 0 := by
    dsimp only [F]
    fun_prop (disch := norm_num)
  have hF₀ : F 0 = L / 12 := by norm_num [F]
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hF : Tendsto (fun n : ℕ => F (n : ℝ)⁻¹) atTop (𝓝 (L / 12)) :=
    hF₀ ▸ (hcont.tendsto.comp hinv)
  have hevent : ∀ᶠ n : ℕ in atTop, K₀ ≤ n ∧ 1 ≤ n ∧ (n : ℝ)⁻¹ < r ∧
      (10 : ℝ) ^ (2 * δ) < F (n : ℝ)⁻¹ := by
    filter_upwards [eventually_ge_atTop K₀, eventually_ge_atTop (1 : ℕ),
      hinv.eventually_lt_const hr, hF.eventually_const_lt hl] with n hn₀ hn₁ hnr hnL
    exact ⟨hn₀, hn₁, hnr, hnL⟩
  obtain ⟨n, hn₀, hn₁, hnr, hnL⟩ := hevent.exists
  have hnNat : 0 < n := Nat.pos_of_ne_zero (by omega)
  have hn : 0 < (n : ℝ) := by exact_mod_cast hnNat
  have ht : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn
  have ht₁ : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn₁)
  obtain ⟨hl', hu'⟩ := gabdullinCoverLimit_bounds
    (M := 6 + (n : ℝ)⁻¹) (K := n) (ξ := 1 + (n : ℝ)⁻¹) hδ hδ₂ (by linarith) hn (by linarith)
  refine ⟨n, 6 + (n : ℝ)⁻¹, 1 + (n : ℝ)⁻¹, hn₀, hnNat, by linarith, by linarith,
    by linarith, by linarith, by linarith, ?_, hu'.trans_le hu⟩
  apply hnL.trans_le
  rw [show F (n : ℝ)⁻¹ = (n : ℝ) / (n + 2) * (1 / (1 + (n : ℝ)⁻¹)) *
    (L / (2 * (6 + (n : ℝ)⁻¹))) by
    unfold F
    field_simp [hn.ne']]
  exact hl'



theorem eventually_coverConstant_bounds {α : Type*} {f : Filter α} {C : α → ℝ}
    {δ L : ℝ} (hC : Tendsto C f (𝓝 L)) (hl : (10 : ℝ) ^ (2 * δ) < L) (hu : L < 100) :
    ∀ᶠ x in f, (10 : ℝ) ^ (2 * δ) ≤ C x ∧ C x ≤ 100 := by
  filter_upwards [hC.eventually_const_lt hl, hC.eventually_lt_const hu] with x hx₁ hx₂
  exact ⟨hx₁.le, hx₂.le⟩

private theorem log_ten_lt : Real.log 10 < 2.303 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 10),
    show (2.303 : ℝ) = (2 : ℕ) * 1 + 0.303 by norm_num,
    Real.exp_add, Real.exp_nat_mul]
  have hseries := Real.sum_le_exp_of_nonneg (x := 0.303) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at hseries
  calc
    (10 : ℝ) < 2.7182818283 ^ 2 * (1 + 0.303 + 0.303 ^ 2 / 2 + 0.303 ^ 3 / 6) := by
      norm_num
    _ ≤ Real.exp 1 ^ 2 * Real.exp 0.303 := by
      apply mul_le_mul (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _) _
        (by positivity) (by positivity)
      linarith only [hseries]

private theorem gapExponent_power_lt : (10 : ℝ) ^ (2 * (1 / 325565 : ℝ)) < 1.000014148 := by
  have h := mul_lt_mul_of_pos_left log_ten_lt (show 0 < (2 : ℝ) * (1 / 325565) by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10), mul_comm (Real.log _)]
  calc
    _ < Real.exp (2 * (1 / 325565) * 2.303) := Real.exp_lt_exp.mpr h
    _ ≤ 1 / (1 - 2 * (1 / 325565) * 2.303) :=
      Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    _ < _ := by norm_num

private theorem gapExponent_log_bounds :
    (12.0001702 : ℝ) < Real.log (1 / (2 * (1 / 325565 : ℝ))) ∧
      Real.log (1 / (2 * (1 / 325565 : ℝ))) < 13 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 1 / (2 * (1 / 325565 : ℝ))),
      show (12.0001702 : ℝ) = (12 : ℕ) * 1 + 0.0001702 by norm_num,
      Real.exp_add, Real.exp_nat_mul]
    calc
      _ ≤ 2.7182818286 ^ 12 * (1 / (1 - 0.0001702)) :=
        mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _)
          (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
          (Real.exp_pos _).le (by positivity)
      _ < _ := by norm_num
  · rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 1 / (2 * (1 / 325565 : ℝ))),
      show (13 : ℝ) = (13 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (show 1 / (2 * (1 / 325565 : ℝ)) < 2.7182818283 ^ 13 by norm_num).trans_le
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _)



theorem gabdullinCoverLimit_at_gapExponent :
    (10 : ℝ) ^ (2 * (1 / 325565 : ℝ)) <
      gabdullinCoverLimit (1 / 325565) 6.000000001 1000000000 1.000000001 ∧
    gabdullinCoverLimit (1 / 325565) 6.000000001 1000000000 1.000000001 < 100 := by
  obtain ⟨hl, hu⟩ := gabdullinCoverLimit_bounds
    (δ := 1 / 325565) (M := 6.000000001) (K := 1000000000) (ξ := 1.000000001)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · apply gapExponent_power_lt.trans
    apply lt_of_lt_of_le _ hl
    calc
      (1.000014148 : ℝ) <
          1000000000 / (1000000000 + 2) * (1 / 1.000000001) * (12.0001702 / (2 * 6.000000001)) := by
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right gapExponent_log_bounds.1.le (by positivity)) (by positivity)
  · exact hu.trans ((div_lt_div_of_pos_right gapExponent_log_bounds.2 (by norm_num)).trans
      (by norm_num))

end Goldbach.IsolatedLoggap
