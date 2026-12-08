import Mathlib
import Conjectures.Goldbach.KcRadicalLargeConductorPrimes

theorem Conjectures.Goldbach.KcTargetLem116CharactersLargeConductor : (∀ (As A₀ C₀ : ℝ), 1 ≤ As → 0 < A₀ → 0 < C₀ →
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 3 ≤ N →
    let L := Real.log (N : ℝ);
    (∏ p ∈ N.primeFactors, (p : ℝ)) ≤ L ^ As →
    ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ L ^ A₀ →
      ∀ [NeZero (N ^ κ)] (χ : DirichletCharacter ℂ (N ^ κ)), 8 * L ^ (As + A₀) < (χ.conductor : ℝ) →
        ∀ P : ℝ, Real.exp (L ^ ((4 : ℝ) / 5)) ≤ P → P ≤ (N : ℝ) →
          ∀ u : ℝ, |u| ≤ (N : ℝ) ^ C₀ → ∀ u₁ v₁ : ℕ, u₁ ≤ v₁ → P < (u₁ : ℝ) → (v₁ : ℝ) ≤ 2 * P →
            ‖∑ p ∈ (Finset.Icc u₁ v₁).filter (fun p : ℕ => Nat.Prime p),
              (χ (p : ZMod (N ^ κ))) * Complex.exp ((Real.log (p : ℝ) : ℂ) * (u : ℂ) * Complex.I)‖ ≤
              P * Real.exp (-(L ^ ((1 : ℝ) / 30)))) := by
  intro As A₀ C₀ hAs hA₀ hC₀
  obtain ⟨N₀, _hN₀3, hN₀⟩ :=
    Conjectures.Goldbach.KcRadicalLargeConductorPrimes As hAs A₀ C₀ hA₀ hC₀
  refine ⟨N₀, fun N hN _hN3 hrad κ hκ1 hκL inst χ hcond P hP1 hP2 u hu u₁ v₁ huv hu₁ hv₁ => ?_⟩
  have hrad' : ((N.primeFactors.prod id : ℕ) : ℝ) ≤ (Real.log (N : ℝ)) ^ As := by
    simpa [Nat.cast_prod] using hrad
  have hmain := hN₀ N hN hrad' κ hκ1 hκL χ hcond P hP1 hP2 u hu u₁ v₁ hu₁ huv hv₁
  refine le_trans (le_of_eq (congrArg norm ?_)) hmain
  refine Finset.sum_congr (by ext p; simp) fun p hp => ?_
  have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
  have hcp : (p : ℂ) ^ ((u : ℂ) * Complex.I) =
      Complex.exp ((Real.log (p : ℝ) : ℂ) * (u : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp_prime.ne_zero)]
    have hlog : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
      rw [show (p : ℂ) = ((p : ℝ) : ℂ) by simp, Complex.ofReal_log (Nat.cast_nonneg p)]
    rw [hlog, mul_assoc]
  rw [hcp]
