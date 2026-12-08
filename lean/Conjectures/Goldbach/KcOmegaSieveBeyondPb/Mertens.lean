import Mathlib
import Conjectures.Erdos.P12

/-! Region M: the key inequality of the Hardy-Ramanujan induction, from Mertens bounds. -/

namespace KcSieve

theorem inv_sq_shift (D t : ℝ) (hD : 0 < D) (ht0 : 0 ≤ t) (ht : 2 * t ≤ D) :
    1 / (D - t)^2 ≤ (1 + 6 * t / D) / D^2 := by
  have hDt : 0 < D - t := by linarith
  rw [div_le_div_iff₀ (pow_pos hDt 2) (pow_pos hD 2)]
  have h6 : (1 + 6 * t / D) = (D + 6 * t) / D := by field_simp
  rw [h6, div_mul_eq_mul_div, le_div_iff₀ hD]
  nlinarith [mul_nonneg (mul_nonneg ht0 (by linarith : (0:ℝ) ≤ D - 2 * t))
    (by linarith : (0:ℝ) ≤ 4 * D - 3 * t)]

theorem log_sixteen_gt : (2:ℝ) < Real.log 16 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos 1]

theorem key_ineq : ∃ c : ℝ, 1 ≤ c ∧ ∀ Y : ℕ,
    ∑ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ 2 < l ∧ l * l ≤ Y),
      (1 + 1/((l:ℝ) - 2)) / (l:ℝ) / (Real.log (((Y / l : ℕ) : ℝ) + 16))^2
    ≤ (Real.log (Real.log ((Y:ℝ) + 16)) + c) / (Real.log ((Y:ℝ) + 16))^2 := by
  obtain ⟨C1, hC1, h1⟩ := Erdos12Proof.prime_reciprocal_error_bound
  obtain ⟨C2, hC2, h2⟩ := Erdos12Proof.prime_log_reciprocal_bound
  refine ⟨C1 + 6 + 12 * C2 + 1, by linarith, ?_⟩
  intro Y
  have hYn : (0:ℝ) ≤ (Y:ℝ) := Nat.cast_nonneg Y
  have hD2 : 2 < Real.log ((Y:ℝ) + 16) := by
    have h16 := log_sixteen_gt
    have : Real.log 16 ≤ Real.log ((Y:ℝ) + 16) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hD0 : 0 < Real.log ((Y:ℝ) + 16) := by linarith
  have hlogD : 0 ≤ Real.log (Real.log ((Y:ℝ) + 16)) := Real.log_nonneg (by linarith)
  have hterm : ∀ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ 2 < l ∧ l * l ≤ Y),
      (1 + 1/((l:ℝ) - 2)) / (l:ℝ) / (Real.log (((Y / l : ℕ) : ℝ) + 16))^2
      ≤ (1/(l:ℝ) + 3 * (((l:ℝ)^2)⁻¹) + 12 / Real.log ((Y:ℝ) + 16) * (Real.log l / l)) /
          (Real.log ((Y:ℝ) + 16))^2 := by
    intro l hl
    obtain ⟨hlI, hlP, hl2, hlY⟩ := Finset.mem_filter.mp hl
    have hl3 : (3:ℝ) ≤ (l:ℝ) := by exact_mod_cast hl2
    have hlpos : (0:ℝ) < (l:ℝ) := by linarith
    have hlog_l0 : 0 ≤ Real.log (l:ℝ) := Real.log_nonneg (by linarith)
    have hlogl : 2 * Real.log (l:ℝ) ≤ Real.log ((Y:ℝ) + 16) := by
      have h3 : ((l:ℝ))^2 ≤ (Y:ℝ) + 16 := by
        have h4 : ((l * l : ℕ) : ℝ) ≤ (Y:ℝ) := by exact_mod_cast hlY
        push_cast at h4
        nlinarith
      calc 2 * Real.log (l:ℝ) = Real.log ((l:ℝ)^2) := by
            rw [Real.log_pow]
            norm_num
        _ ≤ Real.log ((Y:ℝ) + 16) := Real.log_le_log (by positivity) h3
    have hfl : ((Y:ℝ) + 16) / (l:ℝ) ≤ ((Y / l : ℕ) : ℝ) + 16 := by
      rw [div_le_iff₀ hlpos]
      have h3 : Y < (Y / l + 1) * l := by
        have h4 := Nat.div_add_mod Y l
        have h5 := Nat.mod_lt Y hlP.pos
        nlinarith
      have h3r : (Y:ℝ) < (((Y / l : ℕ):ℝ) + 1) * (l:ℝ) := by exact_mod_cast h3
      nlinarith
    have hlogfl : Real.log ((Y:ℝ) + 16) - Real.log (l:ℝ) ≤
        Real.log (((Y / l : ℕ) : ℝ) + 16) := by
      calc Real.log ((Y:ℝ) + 16) - Real.log (l:ℝ) = Real.log (((Y:ℝ) + 16) / (l:ℝ)) := by
            rw [Real.log_div (by linarith) hlpos.ne']
        _ ≤ _ := Real.log_le_log (by positivity) hfl
    have hDt : 0 < Real.log ((Y:ℝ) + 16) - Real.log (l:ℝ) := by linarith
    have h3 : 1 / (Real.log (((Y / l : ℕ) : ℝ) + 16))^2 ≤
        1 / (Real.log ((Y:ℝ) + 16) - Real.log (l:ℝ))^2 :=
      one_div_le_one_div_of_le (pow_pos hDt 2) (pow_le_pow_left₀ hDt.le hlogfl 2)
    have h4 := inv_sq_shift (Real.log ((Y:ℝ) + 16)) (Real.log l) hD0 hlog_l0 hlogl
    have hu3 : 1/(l:ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) hl3
    have hu0 : 0 < 1/(l:ℝ) := by positivity
    have h5 : (1 + 1/((l:ℝ) - 2)) / (l:ℝ) ≤ 1/(l:ℝ) + 3 * (1/(l:ℝ))^2 := by
      have h6 : 1/((l:ℝ) - 2) ≤ 3 / (l:ℝ) := by
        rw [div_le_div_iff₀ (by linarith) hlpos]
        linarith
      have e : (1 + 1/((l:ℝ) - 2)) / (l:ℝ) = 1/(l:ℝ) + (1/((l:ℝ) - 2)) / (l:ℝ) := by ring
      rw [e]
      have h7 : (1/((l:ℝ) - 2)) / (l:ℝ) ≤ (3 / (l:ℝ)) / (l:ℝ) :=
        div_le_div_of_nonneg_right h6 hlpos.le
      have e2 : (3 / (l:ℝ)) / (l:ℝ) = 3 * (1/(l:ℝ))^2 := by
        field_simp
      linarith
    have hX0 : 0 ≤ (1 + 1/((l:ℝ) - 2)) / (l:ℝ) := by
      apply div_nonneg _ hlpos.le
      have : (0:ℝ) ≤ 1/((l:ℝ) - 2) := div_nonneg zero_le_one (by linarith)
      linarith
    have hDsq : 0 < (Real.log ((Y:ℝ) + 16))^2 := pow_pos hD0 2
    have ht6 : 0 ≤ 6 * Real.log (l:ℝ) / Real.log ((Y:ℝ) + 16) := by positivity
    calc (1 + 1/((l:ℝ) - 2)) / (l:ℝ) / (Real.log (((Y / l : ℕ) : ℝ) + 16))^2
        = (1 + 1/((l:ℝ) - 2)) / (l:ℝ) * (1 / (Real.log (((Y / l : ℕ) : ℝ) + 16))^2) := by ring
      _ ≤ (1 + 1/((l:ℝ) - 2)) / (l:ℝ) *
            ((1 + 6 * Real.log (l:ℝ) / Real.log ((Y:ℝ) + 16)) / (Real.log ((Y:ℝ) + 16))^2) :=
          mul_le_mul_of_nonneg_left (h3.trans h4) hX0
      _ ≤ (1/(l:ℝ) + 3 * (1/(l:ℝ))^2) *
            ((1 + 6 * Real.log (l:ℝ) / Real.log ((Y:ℝ) + 16)) / (Real.log ((Y:ℝ) + 16))^2) := by
          apply mul_le_mul_of_nonneg_right h5
          apply div_nonneg _ hDsq.le
          linarith
      _ = ((1/(l:ℝ) + 3 * (1/(l:ℝ))^2) *
            (1 + 6 * Real.log (l:ℝ) / Real.log ((Y:ℝ) + 16))) / (Real.log ((Y:ℝ) + 16))^2 := by
          ring
      _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ hDsq.le
          have e3 : 12 / Real.log ((Y:ℝ) + 16) * (Real.log l / l) =
              12 * (1/(l:ℝ)) * (Real.log (l:ℝ) / Real.log ((Y:ℝ) + 16)) := by
            field_simp
          have e4 : ((l:ℝ)^2)⁻¹ = (1/(l:ℝ))^2 := by
            field_simp
          have e5 : 6 * Real.log (l:ℝ) / Real.log ((Y:ℝ) + 16) =
              6 * (Real.log (l:ℝ) / Real.log ((Y:ℝ) + 16)) := by ring
          rw [e3, e4, e5]
          have hw0 : 0 ≤ Real.log (l:ℝ) / Real.log ((Y:ℝ) + 16) := by positivity
          nlinarith [mul_nonneg hw0 hu0.le, mul_nonneg (mul_nonneg hw0 hu0.le)
            (by linarith : (0:ℝ) ≤ 1/3 - 1/(l:ℝ))]
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_div] at hsum
  refine hsum.trans ?_
  apply div_le_div_of_nonneg_right _ (pow_pos hD0 2).le
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  by_cases hY2 : 2 ≤ Y
  · have hY2r : (2:ℝ) ≤ (Y:ℝ) := by exact_mod_cast hY2
    have hlogY : 0 < Real.log (Y:ℝ) := Real.log_pos (by linarith)
    have hlogYD : Real.log (Y:ℝ) ≤ Real.log ((Y:ℝ) + 16) :=
      Real.log_le_log (by linarith) (by linarith)
    have hA : ∑ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ 2 < l ∧ l * l ≤ Y),
        1/(l:ℝ) ≤ Real.log (Real.log ((Y:ℝ) + 16)) + C1 := by
      have hle : ∑ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ 2 < l ∧ l * l ≤ Y),
          1/(l:ℝ) ≤ Erdos12Proof.primeReciprocalSum (Y:ℝ) := by
        unfold Erdos12Proof.primeReciprocalSum
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro l hl
          obtain ⟨hlI, hlP, -, -⟩ := Finset.mem_filter.mp hl
          rw [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast]
          exact ⟨⟨hlP.pos, (Finset.mem_Icc.mp hlI).2⟩, hlP⟩
        · intro l _ _
          positivity
      have h3 := (abs_le.mp (h1 (Y:ℝ) hY2r)).2
      have h4 : Real.log (Real.log (Y:ℝ)) ≤ Real.log (Real.log ((Y:ℝ) + 16)) :=
        Real.log_le_log hlogY hlogYD
      linarith
    have hB : ∑ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ 2 < l ∧ l * l ≤ Y),
        Real.log (l:ℝ) / (l:ℝ) ≤ C2 * Real.log ((Y:ℝ) + 16) := by
      have hle : ∑ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ 2 < l ∧ l * l ≤ Y),
          Real.log (l:ℝ) / (l:ℝ) ≤ Erdos12Proof.primeLogReciprocalSum (Y:ℝ) := by
        unfold Erdos12Proof.primeLogReciprocalSum
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro l hl
          obtain ⟨hlI, hlP, -, -⟩ := Finset.mem_filter.mp hl
          rw [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast]
          exact ⟨⟨hlP.pos, (Finset.mem_Icc.mp hlI).2⟩, hlP⟩
        · intro l hl _
          have hlP := (Finset.mem_filter.mp hl).2
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast hlP.one_le)) (Nat.cast_nonneg l)
      have h3 := h2 (Y:ℝ) hY2r
      have h4 : C2 * Real.log (Y:ℝ) ≤ C2 * Real.log ((Y:ℝ) + 16) :=
        mul_le_mul_of_nonneg_left hlogYD hC2.le
      linarith
    have hS : ∑ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ 2 < l ∧ l * l ≤ Y),
        (((l:ℝ)^2)⁻¹) ≤ 2 := by
      have h3 := sum_Ioo_inv_sq_le (α := ℝ) 0 (Y+1)
      have h4 : ∑ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ 2 < l ∧ l * l ≤ Y),
          (((l:ℝ)^2)⁻¹) ≤ ∑ i ∈ Finset.Ioo 0 (Y+1), (((i:ℝ)^2)⁻¹) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro l hl
          have hlI := Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1
          rw [Finset.mem_Ioo]
          omega
        · intro l _ _
          positivity
      norm_num at h3
      linarith
    have hB2 : 12 / Real.log ((Y:ℝ) + 16) *
        ∑ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ 2 < l ∧ l * l ≤ Y),
          Real.log (l:ℝ) / (l:ℝ) ≤ 12 * C2 := by
      calc _ ≤ 12 / Real.log ((Y:ℝ) + 16) * (C2 * Real.log ((Y:ℝ) + 16)) :=
            mul_le_mul_of_nonneg_left hB (by positivity)
        _ = 12 * C2 := by field_simp
    linarith
  · have hempty : (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ 2 < l ∧ l * l ≤ Y) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro l hl
      have := (Finset.mem_Icc.mp hl).2
      rintro ⟨-, h3, -⟩
      omega
    rw [hempty]
    simp only [Finset.sum_empty, mul_zero, add_zero]
    linarith

end KcSieve
