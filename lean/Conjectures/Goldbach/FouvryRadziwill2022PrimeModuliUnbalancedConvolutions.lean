import Mathlib
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.BoxRemoval
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.FinalUnres
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DispersionSetup
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.Branch1BettinChandee
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.Branch2Weil

theorem Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions : (letI := Classical.propDecidable;
∀ (k : ℕ) (ε A : ℝ), 1 ≤ k → 0 < ε → ε < (1 : ℝ) / 10 → 0 < A →
  ∃ C_pm : ℝ, 0 < C_pm ∧
    ∀ (M N x Q : ℝ) (a : ℤ) (α β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      N ≤ Q → 1 ≤ Int.natAbs a → (Int.natAbs a : ℝ) ≤ x / 12 →
      ((Real.exp ((Real.log x) ^ ε) ≤ N ∧
          N ≤ (Q ^ (-((11 : ℝ) / 12))) * (x ^ (((17 : ℝ) / 36) - ε))) ∨
       (Real.exp ((Real.log x) ^ ε) ≤ N ∧
          N ≤ (x ^ (((7 : ℝ) / 90) - ε)) ∧
          Q ≤ (x ^ (((53 : ℝ) / 105) - ε)))) →
      (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k)) →
      (∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ ((n.divisors.card : ℝ) ^ k)) →
      ∑ p ∈ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter
          (fun p : ℕ => p.Prime ∧ Nat.Coprime p (Int.natAbs a)),
        ‖(∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
            ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
              (fun n : ℕ =>
                x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                ((p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))),
              α m * β n) -
         (((1 / (Nat.totient p : ℝ)) : ℝ) : ℂ) *
           (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
             ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
               (fun n : ℕ =>
                 x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                 Nat.Coprime (m * n) p),
               α m * β n)‖ ≤
        C_pm * x / ((Real.log x) ^ A)) := by
  intro k ε A hk hε hε10 hA
  have hUnres : FouvryRadziwill.UnresBoundProp :=
    FouvryRadziwill.unres_bound_of_parts
      FouvryRadziwill.deltaPrime_sq_le_dispersion
      FouvryRadziwill.deltaPrime_sq_le_dispersion_noErr1
      FouvryRadziwill.wErr1Core_bettin_chandee_bound
      FouvryRadziwill.wErr1Core_weil_bound
  obtain ⟨C_pm, hC_pm, hbound⟩ :=
    FouvryRadziwill.deltaPrimeHyp_of_unres hUnres k ε A hk hε hε10 hA
  refine ⟨C_pm, hC_pm, fun M N x Q a α β h2N hNM hxlo hxhi hNQ ha1 hax hbranch hα hβ => ?_⟩
  refine le_trans (le_of_eq ?_) (hbound M N x Q a α β h2N hNM hxlo hxhi hNQ ha1 hax hbranch hα hβ)
  unfold FouvryRadziwill.deltaPrimeHyp FouvryRadziwill.primeSet FouvryRadziwill.errHyp
  refine Finset.sum_congr (by ext p; simp only [Finset.mem_filter]) fun p _ => ?_
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    exact Finset.sum_congr (by ext n; simp only [Finset.mem_filter]) fun _ _ => rfl
  · congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    exact Finset.sum_congr (by ext n; simp only [Finset.mem_filter]) fun _ _ => rfl
