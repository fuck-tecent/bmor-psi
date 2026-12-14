import Mathlib

theorem Conjectures.Goldbach.SynthB51Solymosi4Part3SumProductExponentCrossover : (letI := Classical.propDecidable;
∀ (A S P K L : ℝ),
  0 < A → 0 < S → 0 < P → 0 < K → 1 ≤ L →
  A ^ (4 : ℕ) / (4 * L) ≤ S ^ (2 : ℕ) * P →
  (A ^ ((4 : ℝ) / 3) / (4 * L) ^ ((1 : ℝ) / 3) ≤ max S P) ∧
  (S ≤ K * A → A ^ (2 : ℕ) / (4 * K ^ (2 : ℕ) * L) ≤ P) ∧
  (S ≤ K * A → (4 * K ^ (2 : ℕ) * L) ^ (2 : ℕ) < A → A ^ ((3 : ℝ) / 2) < P)) := by
  intro A S P K L hA hS hP hK hL h
  have hL0 : 0 < 4 * L := by linarith
  have h0 : A ^ (4 : ℕ) ≤ S ^ (2 : ℕ) * P * (4 * L) := (div_le_iff₀ hL0).mp h
  have part2 : S ≤ K * A → A ^ (2 : ℕ) / (4 * K ^ (2 : ℕ) * L) ≤ P := by
    intro hSK
    have hS2 : S ^ (2 : ℕ) ≤ (K * A) ^ (2 : ℕ) := pow_le_pow_left₀ hS.le hSK 2
    have h1 : A ^ (4 : ℕ) ≤ (K * A) ^ (2 : ℕ) * P * (4 * L) :=
      le_trans h0 (by gcongr)
    have h3 : A ^ (2 : ℕ) * A ^ (2 : ℕ) ≤ A ^ (2 : ℕ) * (P * (4 * K ^ (2 : ℕ) * L)) := by
      calc A ^ (2 : ℕ) * A ^ (2 : ℕ) = A ^ (4 : ℕ) := by ring
        _ ≤ (K * A) ^ (2 : ℕ) * P * (4 * L) := h1
        _ = A ^ (2 : ℕ) * (P * (4 * K ^ (2 : ℕ) * L)) := by ring
    rw [div_le_iff₀ (by positivity)]
    exact le_of_mul_le_mul_left h3 (by positivity)
  refine ⟨?_, part2, fun hSK hc => ?_⟩
  · have hM0 : 0 < max S P := lt_max_of_lt_left hS
    have hSP : S ^ (2 : ℕ) * P ≤ (max S P) ^ (3 : ℕ) := by
      calc S ^ (2 : ℕ) * P ≤ (max S P) ^ (2 : ℕ) * max S P :=
            mul_le_mul (pow_le_pow_left₀ hS.le (le_max_left S P) 2) (le_max_right S P)
              hP.le (by positivity)
        _ = (max S P) ^ (3 : ℕ) := by ring
    have e1 : (A ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) = A ^ (4 : ℕ) := by
      rw [← Real.rpow_mul_natCast hA.le, show (4 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have e2 : ((4 * L) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 4 * L := by
      rw [← Real.rpow_mul_natCast hL0.le, show (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 by norm_num,
        Real.rpow_one]
    have hx3 : (A ^ ((4 : ℝ) / 3) / (4 * L) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = A ^ (4 : ℕ) / (4 * L) := by
      rw [div_pow, e1, e2]
    by_contra hlt
    push_neg at hlt
    have := pow_lt_pow_left₀ hlt hM0.le (n := 3) (by norm_num)
    rw [hx3] at this
    linarith
  · have hP2 := part2 hSK
    have hc0 : 0 < 4 * K ^ (2 : ℕ) * L := by positivity
    have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
    have hcs : 4 * K ^ (2 : ℕ) * L < Real.sqrt A := (Real.lt_sqrt hc0.le).mpr hc
    have hA32 : A ^ ((3 : ℝ) / 2) = A * Real.sqrt A := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hA, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hlt : A ^ ((3 : ℝ) / 2) < A ^ (2 : ℕ) / (4 * K ^ (2 : ℕ) * L) := by
      rw [hA32, lt_div_iff₀ hc0]
      calc A * Real.sqrt A * (4 * K ^ (2 : ℕ) * L) < A * Real.sqrt A * Real.sqrt A :=
            mul_lt_mul_of_pos_left hcs (mul_pos hA hsA)
        _ = A ^ (2 : ℕ) := by rw [mul_assoc, Real.mul_self_sqrt hA.le]; ring
    exact lt_of_lt_of_le hlt hP2
