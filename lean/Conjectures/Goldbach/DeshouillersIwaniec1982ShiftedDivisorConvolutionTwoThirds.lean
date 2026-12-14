import Mathlib
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3

theorem Conjectures.Goldbach.DeshouillersIwaniec1982ShiftedDivisorConvolutionTwoThirds : (letI := Classical.propDecidable;
∀ (h : ℕ) (ε : ℝ), 1 ≤ h → 0 < ε →
  ∃ (c₂ c₁ c₀ K : ℝ), 0 < c₂ ∧ 0 < K ∧
    ∀ (X : ℕ), 2 ≤ X →
      |(∑ n ∈ Finset.Icc 1 X,
          (((n.divisors.card * (n + h).divisors.card : ℕ) : ℝ))) -
       (X : ℝ) * (c₂ * ((Real.log (X : ℝ)) ^ 2) + c₁ * Real.log (X : ℝ) + c₀)| ≤
        K * ((X : ℝ) ^ (((2 : ℝ) / 3) + ε))) := by
  intro h ε hh hε
  obtain ⟨a₂, a₁, a₀, C, ha₂, hC, H⟩ := Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3 h ε hh hε
  refine ⟨a₂, a₁, a₀, C, ?_, hC, ?_⟩
  · rw [ha₂]
    apply mul_pos (by positivity)
    refine Finset.sum_pos' (fun i _ => by positivity) ?_
    exact ⟨1, Nat.mem_divisors.mpr ⟨one_dvd h, by omega⟩, by norm_num⟩
  · intro X hX
    simpa only [Nat.cast_mul] using H X hX
