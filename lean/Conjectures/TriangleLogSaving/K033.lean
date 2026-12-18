import Mathlib

open scoped BigOperators

theorem Conjectures.TriangleLogSaving.K033 :
    ∀ (B : ℕ) (L C1 C2 : ℝ) (m : Fin B → ℕ) (Vblock Tblock : Fin B → ℝ)
      (errInterp errScale : Fin B → ℝ),
      0 < L → 0 ≤ C1 → 0 ≤ C2 → (B : ℝ) ≤ L →
      (∀ b : Fin B, 1 ≤ m b) →
      let M : ℕ := ∑ b : Fin B, m b
      1 ≤ M → Real.log (2 * (M : ℝ)) ≤ C2 * L →
      (∀ b : Fin B, |Vblock b - Tblock b| ≤ errInterp b + errScale b) →
      (∀ b : Fin B, errInterp b ≤ C1 * Real.log (2 * (m b : ℝ))) →
      (∀ b : Fin B, errScale b ≤ 4 * ((m b : ℝ) * (Real.log 2 / L) + 1)) →
      |(∑ b : Fin B, Vblock b) - (∑ b : Fin B, Tblock b)|
        ≤ (4 * Real.log 2) * ((M : ℝ) / L) + (4 + C1 * C2) * L ^ 2 := by
  intro B L C1 C2 m Vblock Tblock errInterp errScale hL hC1 hC2 hBL hm
  dsimp only
  set M : ℕ := ∑ b : Fin B, m b with hM
  intro hMpos hlog hV hI hS
  have hBpos : 1 ≤ B := by
    by_contra h
    have hB0 : B = 0 := by omega
    subst B
    have hM0 : M = 0 := by rw [hM]; simp
    omega
  have hLge1 : 1 ≤ L := by
    have hBposR : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBpos
    exact le_trans hBposR hBL
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hLge1
  have hmmem : ∀ b : Fin B, m b ≤ M := by
    intro b
    have : m b ≤ ∑ b : Fin B, m b :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (m i)) (Finset.mem_univ b)
    simpa [hM] using this
  have hMpos' : 0 < M := lt_of_lt_of_le zero_lt_one hMpos
  have hMreal : 0 < (M : ℝ) := by exact_mod_cast hMpos'
  have hlog_b (b : Fin B) : Real.log (2 * (m b : ℝ)) ≤ C2 * L := by
    have hpos : 0 < 2 * (m b : ℝ) := by
      have := hm b
      positivity
    have hle : 2 * (m b : ℝ) ≤ 2 * (M : ℝ) := by
      have : (m b : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmmem b
      nlinarith
    exact le_trans (Real.log_le_log hpos hle) hlog
  have hInterp : (∑ b : Fin B, errInterp b) ≤ C1 * C2 * L ^ 2 := by
    calc
      (∑ b : Fin B, errInterp b)
          ≤ ∑ b : Fin B, C1 * Real.log (2 * (m b : ℝ)) := by
            exact Finset.sum_le_sum (fun b _ => hI b)
      _ = C1 * (∑ b : Fin B, Real.log (2 * (m b : ℝ))) := by
            rw [Finset.mul_sum]
      _ ≤ C1 * (∑ b : Fin B, C2 * L) := by
            gcongr with b
            exact hlog_b b
      _ = C1 * ((B : ℝ) * (C2 * L)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ C1 * (L * (C2 * L)) := by
            gcongr
      _ = C1 * C2 * L ^ 2 := by ring
  have hScale : (∑ b : Fin B, errScale b) ≤ 4 * ((M : ℝ) * (Real.log 2 / L) + (B : ℝ)) := by
    calc
      (∑ b : Fin B, errScale b)
          ≤ ∑ b : Fin B, 4 * ((m b : ℝ) * (Real.log 2 / L) + 1) := by
            exact Finset.sum_le_sum (fun b _ => hS b)
      _ = 4 * ((∑ b : Fin B, (m b : ℝ)) * (Real.log 2 / L) + (B : ℝ)) := by
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_add_distrib, Finset.sum_mul]
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = 4 * ((M : ℝ) * (Real.log 2 / L) + (B : ℝ)) := by
            congr 2
            rw [hM]
            push_cast
            rfl
  have hdiff : |(∑ b : Fin B, Vblock b) - (∑ b : Fin B, Tblock b)|
      ≤ ∑ b : Fin B, (errInterp b + errScale b) := by
    calc
      |(∑ b : Fin B, Vblock b) - (∑ b : Fin B, Tblock b)|
          = |∑ b : Fin B, (Vblock b - Tblock b)| := by
              rw [Finset.sum_sub_distrib]
      _ ≤ ∑ b : Fin B, |Vblock b - Tblock b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b : Fin B, (errInterp b + errScale b) := by
              exact Finset.sum_le_sum (fun b _ => hV b)
  have hsum : (∑ b : Fin B, (errInterp b + errScale b))
      = (∑ b : Fin B, errInterp b) + (∑ b : Fin B, errScale b) := Finset.sum_add_distrib
  have hLinL : 4 * (B : ℝ) ≤ 4 * L ^ 2 := by
    have hLmage : L ≤ L ^ 2 := by
      nlinarith [hLge1]
    nlinarith
  calc
    |(∑ b : Fin B, Vblock b) - (∑ b : Fin B, Tblock b)|
        ≤ (∑ b : Fin B, errInterp b) + (∑ b : Fin B, errScale b) := by
          rw [← hsum]
          exact hdiff
    _ ≤ C1 * C2 * L ^ 2 + 4 * ((M : ℝ) * (Real.log 2 / L) + (B : ℝ)) := by
          gcongr
    _ = (4 * Real.log 2) * ((M : ℝ) / L) + (4 + C1 * C2) * L ^ 2
          + (4 * (B : ℝ) - 4 * L ^ 2) := by
          field_simp [ne_of_gt hLpos]
          ring
    _ ≤ (4 * Real.log 2) * ((M : ℝ) / L) + (4 + C1 * C2) * L ^ 2 := by
          nlinarith
