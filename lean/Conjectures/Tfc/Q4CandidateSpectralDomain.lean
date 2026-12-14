import Mathlib

theorem Conjectures.Tfc.Q4CandidateSpectralDomain : (by
  classical
  exact
    ∀ (x : ℕ → ℝ) (S T a : ℝ),
      S = 45*a/7 → 0 < x 0 → a ≤ 41827/1000000 →
      204489/1000000 ≤ S →
      (x 0)^4 ≤ 625*a^3/2 →
      (x 0)^2+2*(x 1)^2+3*(x 2)^2 ≤ S →
      T ≤ (63/20)*S →
      4*S-T ≤ 3*(x 0)^2+4*(x 1)^2+3*(x 2)^2 →
      |x 1| ≤ x 0 → |x 2| ≤ x 0 →
      117/1000 ≤ x 0 ∧ x 0 ≤ 41/100 ∧ |x 1| ≤ 38/100 ∧ |x 2| ≤ 31/100 ∧
      (4-63/20)*S ≤ 3*(x 0)^2+4*(x 1)^2+3*(x 2)^2) := by
  intro x S T a hS hx0 ha hSge hx4 hlow hT hmom habs1 habs2
  have ha0 : 0 ≤ a := by linarith
  have hSle : S ≤ 45*(41827/1000000)/7 := by linarith
  have hx0sq0 : 0 ≤ (x 0)^2 := sq_nonneg (x 0)
  have hx1sq0 : 0 ≤ (x 1)^2 := sq_nonneg (x 1)
  have hx2sq0 : 0 ≤ (x 2)^2 := sq_nonneg (x 2)
  have h1sq : (x 1)^2 ≤ (x 0)^2 := sq_le_sq.mpr (by rw [abs_of_pos hx0]; exact habs1)
  have h2sq : (x 2)^2 ≤ (x 0)^2 := sq_le_sq.mpr (by rw [abs_of_pos hx0]; exact habs2)
  have hmom' : (4-63/20)*S ≤ 3*(x 0)^2+4*(x 1)^2+3*(x 2)^2 := by linarith
  have hnum1 : (17/20)*(204489/1000000) ≤ 10*(117/1000)^2 := by norm_num
  have hlo : (117/1000)^2 ≤ (x 0)^2 := by linarith [hmom', hSge, h1sq, h2sq, hnum1]
  have hx0lo : 117/1000 ≤ x 0 := le_of_sq_le_sq hlo (le_of_lt hx0)
  have ha3 : a^3 ≤ (41827/1000000 : ℝ)^3 := pow_le_pow_left₀ ha0 ha 3
  have hC : 625*a^3/2 ≤ 625*(41827/1000000)^3/2 := by linarith
  have hnum2 : 625*(41827/1000000 : ℝ)^3/2 ≤ (41/100)^4 := by norm_num
  have hx4' : (x 0)^4 ≤ (41/100)^4 := by linarith [hx4, hC, hnum2]
  have heq1 : (x 0)^4 = ((x 0)^2)^2 := by ring
  have heq2 : (41/100 : ℝ)^4 = ((41/100)^2)^2 := by ring
  have hx4'' : ((x 0)^2)^2 ≤ ((41/100)^2)^2 := by linarith [hx4', heq1, heq2]
  have hsq : (x 0)^2 ≤ (41/100)^2 := le_of_sq_le_sq hx4'' (by norm_num)
  have hx0hi : x 0 ≤ 41/100 := le_of_sq_le_sq hsq (by norm_num)
  have hnum3 : (45*(41827/1000000)/7)/2 ≤ (38/100 : ℝ)^2 := by norm_num
  have h1' : (x 1)^2 ≤ (38/100)^2 := by linarith [hlow, hSle, hx0sq0, hx2sq0, hnum3]
  have h1abs : |x 1| ≤ 38/100 := abs_le_of_sq_le_sq h1' (by norm_num)
  have hnum4 : (45*(41827/1000000)/7)/3 ≤ (31/100 : ℝ)^2 := by norm_num
  have h2' : (x 2)^2 ≤ (31/100)^2 := by linarith [hlow, hSle, hx0sq0, hx1sq0, hnum4]
  have h2abs : |x 2| ≤ 31/100 := abs_le_of_sq_le_sq h2' (by norm_num)
  exact ⟨hx0lo, hx0hi, h1abs, h2abs, hmom'⟩
