import Mathlib
import Main
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Assembly

theorem Conjectures.Goldbach.WeakChenLi2026S1SieveLower : (by
  classical
  exact
    let base : ℝ := ∏' l : Nat.Primes, if 2 < l.1 then
      1-1/((l.1 : ℝ)-1)^2 else 1
    let theta : ℕ → ℝ := fun N =>
      base * ((N.primeFactors.filter (fun l => 2 < l)).prod
        (fun l => ((l : ℝ)-1)/((l : ℝ)-2))) * (N : ℝ) / (Real.log (N : ℝ))^2
    let sifted : ℕ → ℝ → Finset ℕ := fun N z =>
      (((Finset.range (N+1)).filter Nat.Prime).image (fun p => N - p)).filter
        (fun a => ∀ q ∈ (Finset.range ⌈z⌉₊).filter
          (fun q => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N), ¬ q ∣ a)
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      ((12902021/1000000 : ℝ) - ε) * theta N ≤
        ((sifted N ((N : ℝ) ^ (100/1149 : ℝ))).card : ℝ)) := by
  exact WeakChenS1.sifted_bound LFunction_eq_zero_re
