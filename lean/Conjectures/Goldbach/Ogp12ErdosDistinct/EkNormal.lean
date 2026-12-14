import Conjectures.Goldbach.Ogp12ErdosDistinct.EkAssembly

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_aux

lemma distinct_le_total (m : ℕ) : m.primeFactors.card ≤ m.primeFactorsList.length :=
  m.primeFactorsList.dedup_sublist.length_le

theorem erdos_distinct_of_fi_primes (h_fi : FiPrimesBound) : (by
  classical
  exact
    ∀ h : ℤ, h ≠ 0 → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let S := (Finset.Icc 2 X).filter (fun p : ℕ => Nat.Prime p ∧ 0 < (p : ℤ)+h ∧ ∃ a b : ℕ, Nat.Prime a ∧ p=a^2+b^2)
    let y := Real.log (Real.log X)
    ∀ t : ℝ,
    let T := S.filter (fun p : ℕ => (((p : ℤ)+h).toNat.primeFactors.card : ℝ) ≤ y+t*Real.sqrt y)
    |(T.card : ℝ)/S.card - (∫ u in Set.Iic t, Real.exp (-u^2/2)/Real.sqrt (2*Real.pi))| ≤ C*(1+Real.log y)/Real.sqrt y) := by
  classical
  intro h hh
  obtain ⟨C,hC,hlim⟩ := normal_sample (f := fun m => m.primeFactors.card) h_fi
    (fun m => ⟨le_rfl,distinct_le_total m⟩) h hh
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hlim
  refine ⟨C,hC,N,fun X hX t => ?_⟩
  have ht := hN X hX t
  rw [cdf_eq] at ht
  exact ht

theorem erdos_total_of_fi_primes (h_fi : FiPrimesBound) : (by
  classical
  exact
    ∀ h : ℤ, h ≠ 0 → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let S := (Finset.Icc 2 X).filter (fun p : ℕ => Nat.Prime p ∧ 0 < (p : ℤ)+h ∧ ∃ a b : ℕ, Nat.Prime a ∧ p=a^2+b^2)
    let y := Real.log (Real.log X)
    ∀ t : ℝ,
    let T := S.filter (fun p : ℕ => (((p : ℤ)+h).toNat.primeFactorsList.length : ℝ) ≤ y+t*Real.sqrt y)
    |(T.card : ℝ)/S.card - (∫ u in Set.Iic t, Real.exp (-u^2/2)/Real.sqrt (2*Real.pi))| ≤ C*(1+Real.log y)/Real.sqrt y) := by
  classical
  intro h hh
  obtain ⟨C,hC,hlim⟩ := normal_sample (f := fun m => m.primeFactorsList.length) h_fi
    (fun m => ⟨distinct_le_total m,le_rfl⟩) h hh
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hlim
  refine ⟨C,hC,N,fun X hX t => ?_⟩
  have ht := hN X hX t
  rw [cdf_eq] at ht
  exact ht

end Conjectures.Goldbach.Ogp12ErdosDistinct_aux
