import Mathlib

/- Weighted count comparison from KcDeviationWindowWeightToPairCount, blitzcolo. -/

theorem KcSqrtLogReduction.window_weight_to_count : (by
  classical
  exact
    let count := fun (M n : ℕ) (W : ℝ) =>
      ((Finset.range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime ∧
        |(p : ℝ) - (M : ℝ)/2| ≤ W ∧ |((n-p : ℕ) : ℝ) - (M : ℝ)/2| ≤ W)).card

    ∀ (M n : ℕ) (W : ℝ) (f : ℝ → ℝ), 4 ≤ M → n ≤ 3*M →
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      (∀ x, W < |x-(M : ℝ)/2| → f x = 0) →
      (∑ p ∈ (Finset.range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime),
        Real.log (p : ℝ)*Real.log ((n-p : ℕ) : ℝ)*f (p : ℝ)*f ((n-p : ℕ) : ℝ)) ≤
        (count M n W : ℝ)*(Real.log (3*(M : ℝ)))^2) := by
  intro count M n W f hM hn hf hsupp
  have hcount : (count M n W : ℝ) = ∑ p ∈ (Finset.range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime),
      (if (|(p : ℝ) - (M : ℝ)/2| ≤ W ∧ |((n-p : ℕ) : ℝ) - (M : ℝ)/2| ≤ W) then (1:ℝ) else 0) := by
    rw [Finset.sum_boole]
    norm_cast
    simp only [count]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    tauto
  have hterm : ∀ p ∈ (Finset.range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime),
      Real.log (p : ℝ)*Real.log ((n-p : ℕ) : ℝ)*f (p : ℝ)*f ((n-p : ℕ) : ℝ) ≤ (if (|(p : ℝ) - (M : ℝ)/2| ≤ W ∧ |((n-p : ℕ) : ℝ) - (M : ℝ)/2| ≤ W) then (1:ℝ) else 0) * (Real.log (3*(M : ℝ)))^2 := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hpn, hpp, hqp⟩ := hp
    have h2p : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hpp.two_le
    have h2q : (2:ℝ) ≤ ((n-p : ℕ) : ℝ) := by exact_mod_cast hqp.two_le
    have hp3 : (p:ℝ) ≤ 3*(M:ℝ) := by exact_mod_cast (show p ≤ 3*M by omega)
    have hq3 : ((n-p : ℕ) : ℝ) ≤ 3*(M:ℝ) := by exact_mod_cast (show n - p ≤ 3*M by omega)
    have la0 : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by linarith)
    have lb0 : 0 ≤ Real.log ((n-p : ℕ) : ℝ) := Real.log_nonneg (by linarith)
    have la : Real.log (p:ℝ) ≤ Real.log (3*(M:ℝ)) := Real.log_le_log (by linarith) hp3
    have lb : Real.log ((n-p : ℕ) : ℝ) ≤ Real.log (3*(M:ℝ)) := Real.log_le_log (by linarith) hq3
    obtain ⟨fa0, fa1⟩ := hf (p:ℝ)
    obtain ⟨fb0, fb1⟩ := hf ((n-p : ℕ) : ℝ)
    split_ifs with hw
    · have hab : Real.log (p:ℝ) * Real.log ((n-p : ℕ) : ℝ) ≤ Real.log (3*(M:ℝ)) * Real.log (3*(M:ℝ)) :=
        mul_le_mul la lb lb0 (le_trans la0 la)
      have hff0 := mul_le_mul fa1 fb1 fb0 zero_le_one
      have hff : f (p:ℝ) * f ((n-p : ℕ) : ℝ) ≤ 1 := by linarith
      have hprod0 : 0 ≤ Real.log (p:ℝ) * Real.log ((n-p : ℕ) : ℝ) := mul_nonneg la0 lb0
      calc Real.log (p : ℝ)*Real.log ((n-p : ℕ) : ℝ)*f (p : ℝ)*f ((n-p : ℕ) : ℝ)
          = (Real.log (p : ℝ)*Real.log ((n-p : ℕ) : ℝ))*(f (p : ℝ)*f ((n-p : ℕ) : ℝ)) := by ring
        _ ≤ (Real.log (p : ℝ)*Real.log ((n-p : ℕ) : ℝ))*1 := mul_le_mul_of_nonneg_left hff hprod0
        _ ≤ 1 * (Real.log (3*(M : ℝ)))^2 := by rw [mul_one, one_mul, sq]; exact hab
    · rw [not_and_or, not_le, not_le] at hw
      rcases hw with hw | hw
      · rw [hsupp _ hw]; simp
      · rw [hsupp _ hw]; simp
  calc (∑ p ∈ (Finset.range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime), Real.log (p : ℝ)*Real.log ((n-p : ℕ) : ℝ)*f (p : ℝ)*f ((n-p : ℕ) : ℝ))
      ≤ ∑ p ∈ (Finset.range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime), (if (|(p : ℝ) - (M : ℝ)/2| ≤ W ∧ |((n-p : ℕ) : ℝ) - (M : ℝ)/2| ≤ W) then (1:ℝ) else 0) * (Real.log (3*(M : ℝ)))^2 := Finset.sum_le_sum hterm
    _ = (count M n W : ℝ)*(Real.log (3*(M : ℝ)))^2 := by rw [hcount, Finset.sum_mul]
