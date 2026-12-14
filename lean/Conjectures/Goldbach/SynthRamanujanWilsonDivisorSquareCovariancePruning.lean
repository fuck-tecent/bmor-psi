import Mathlib

theorem Conjectures.Goldbach.SynthRamanujanWilsonDivisorSquareCovariancePruning : (letI := Classical.propDecidable;
∀ (X : ℕ) (C_W C_S D : ℝ) (f : ℕ → ℝ), 3 ≤ X → 0 < C_W → 0 < C_S → 0 < D → Finset.sum (Finset.Icc 1 X) (fun n => ((Nat.divisors n).card : ℝ) ^ 2) ≤ C_W * (X : ℝ) * (Real.log (X : ℝ)) ^ 3 → Finset.sum (Finset.Icc 1 X) (fun n => (f n) ^ 2) ≤ C_S * (X : ℝ) → |Finset.sum (Finset.Icc 1 X) (fun n => ((Nat.divisors n).card : ℝ) * f n)| ≤ Real.sqrt (C_W * C_S) * (X : ℝ) * (Real.log (X : ℝ)) ^ ((3 : ℝ) / 2) ∧ (((Finset.Icc 1 X).filter (fun n => D ≤ ((Nat.divisors n).card : ℝ))).card : ℝ) ≤ C_W * (X : ℝ) * (Real.log (X : ℝ)) ^ 3 / D ^ 2) := by
  intro X C_W C_S D f hX hCW hCS hD hW hS
  have hX1 : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hXpos : (0:ℝ) < (X:ℝ) := by linarith
  have hlog : (0:ℝ) ≤ Real.log (X:ℝ) := Real.log_nonneg hX1
  have hlog3 : (0:ℝ) ≤ (Real.log (X:ℝ))^3 := by positivity
  constructor
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 X)
      (fun n => ((Nat.divisors n).card : ℝ)) f
    have hsq : (Finset.sum (Finset.Icc 1 X) (fun n => ((Nat.divisors n).card : ℝ) * f n))^2
        ≤ (C_W * (X:ℝ) * (Real.log (X:ℝ))^3) * (C_S * (X:ℝ)) := by
      calc (Finset.sum (Finset.Icc 1 X) (fun n => ((Nat.divisors n).card : ℝ) * f n))^2
          ≤ (Finset.sum (Finset.Icc 1 X) (fun n => ((Nat.divisors n).card : ℝ)^2)) *
            (Finset.sum (Finset.Icc 1 X) (fun n => (f n)^2)) := hcs
        _ ≤ (C_W * (X:ℝ) * (Real.log (X:ℝ))^3) * (C_S * (X:ℝ)) := by
            apply mul_le_mul hW hS (by positivity) (by positivity)
    have hsq2 : (Finset.sum (Finset.Icc 1 X) (fun n => ((Nat.divisors n).card : ℝ) * f n))^2
        ≤ (Real.sqrt (C_W * C_S) * (X:ℝ) * (Real.log (X:ℝ))^((3:ℝ)/2))^2 := by
      have hlogr : ((Real.log (X:ℝ))^((3:ℝ)/2))^2 = (Real.log (X:ℝ))^3 := by
        rw [← Real.rpow_natCast ((Real.log (X:ℝ))^((3:ℝ)/2)) 2]
        rw [← Real.rpow_mul hlog]
        norm_num
      have heq : (Real.sqrt (C_W * C_S) * (X:ℝ) * (Real.log (X:ℝ))^((3:ℝ)/2))^2
          = (C_W * C_S) * (X:ℝ)^2 * (Real.log (X:ℝ))^3 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hlogr]
      rw [heq]
      have hL : (C_W * (X:ℝ) * (Real.log (X:ℝ))^3) * (C_S * (X:ℝ))
          = (C_W * C_S) * (X:ℝ)^2 * (Real.log (X:ℝ))^3 := by ring
      linarith [hsq, hL.le, hL.ge]
    exact abs_le_of_sq_le_sq hsq2 (by positivity)
  · set E := (Finset.Icc 1 X).filter (fun n => D ≤ ((Nat.divisors n).card : ℝ)) with hE
    have h1 : (E.card : ℝ) * D^2 ≤ Finset.sum E (fun n => ((Nat.divisors n).card : ℝ)^2) := by
      have hconst : Finset.sum E (fun _ => D^2) = (E.card : ℝ) * D^2 := by
        rw [Finset.sum_const]; simp
      rw [← hconst]
      apply Finset.sum_le_sum
      intro n hn
      rw [hE] at hn
      simp only [Finset.mem_filter] at hn
      have hd : D ≤ ((Nat.divisors n).card : ℝ) := hn.2
      nlinarith [sq_nonneg (((Nat.divisors n).card : ℝ) - D), hD.le]
    have h2 : Finset.sum E (fun n => ((Nat.divisors n).card : ℝ)^2)
        ≤ Finset.sum (Finset.Icc 1 X) (fun n => ((Nat.divisors n).card : ℝ)^2) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · rw [hE]; exact Finset.filter_subset _ _
      · intro n _ _; positivity
    have h3 : (E.card : ℝ) * D^2 ≤ C_W * (X:ℝ) * (Real.log (X:ℝ))^3 := by linarith
    rw [le_div_iff₀ (by positivity : (0:ℝ) < D^2)]
    linarith
