import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Assembly

theorem Conjectures.Goldbach.ChenProgressionsNThirtieth : (by
  classical
  exact
    let good : ℕ → ℕ → ℕ → ℕ := fun N d a =>
      ((Finset.Icc 2 (N - 2)).filter (fun p : ℕ =>
        p.Prime ∧ p % d = a ∧
          ((N - p).Prime ∨ ∃ q r : ℕ,
            q.Prime ∧ r.Prime ∧ q < r ∧ N - p = q * r))).card
    let bad : ℕ → ℝ → Finset ℕ := fun N c =>
      (Finset.Icc 1 N).filter (fun d : ℕ => d ^ (30 : ℕ) ≤ N ∧
        ∃ a : ℕ, a < d ∧ Nat.Coprime a d ∧ Nat.Coprime (N - a) d ∧
          (good N d a : ℝ) <
            c * (N : ℝ) / ((d.totient : ℝ) * (Real.log (N : ℝ)) ^ 2))
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → Even N →
        ((bad N c).card : ℝ) ≤ C * Real.rpow (N : ℝ) (1 / 30) / (Real.log (N : ℝ)) ^ 5) := by
  classical
  obtain ⟨c, C, hc, hC, N₀, hN₀, hbound⟩ := ChenAssembly.chen_progressions_n_thirtieth
  refine ⟨c, C, hc, hC, N₀, hN₀, fun N hN hEven => ?_⟩
  refine (le_of_eq ?_).trans (hbound N hN hEven)
  congr 2
