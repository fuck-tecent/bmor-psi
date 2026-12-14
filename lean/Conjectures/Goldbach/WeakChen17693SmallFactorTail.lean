import Mathlib
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.BandAssembly

theorem Conjectures.Goldbach.WeakChen17693SmallFactorTail :
by
  classical
  exact
    let base : ℝ := ∏' l : Nat.Primes, if 2 < l.1 then
      1-1/((l.1 : ℝ)-1)^2 else 1
    let theta : ℕ → ℝ := fun N =>
      base * ((N.primeFactors.filter (fun l => 2 < l)).prod
        (fun l => ((l : ℝ)-1)/((l : ℝ)-2))) * (N : ℝ) / (Real.log (N : ℝ))^2
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      let bad := (Finset.range (N+1)).filter (fun p => p.Prime ∧
        ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N = p+r*q ∧ q^7693 < r^10000)
      (bad.card : ℝ) ≤ ((197221/100000 : ℝ)+ε) * theta N :=
  WeakChen17693.weak_chen_17693_small_factor_tail_proved
