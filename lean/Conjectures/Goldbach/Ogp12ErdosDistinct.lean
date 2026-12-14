import Mathlib
import Conjectures.Goldbach.Ogp12ErdosDistinct.FiPrimesTheorem
import Conjectures.Goldbach.Ogp12ErdosDistinct.EkNormal

/- Based on Theorem A and Corollary 5 of OurGoldbachProofs/fouvry-iwaniec-bv-and-artin,
   commit c2efbcab55bc9a58e7d257318d7dfa0e8a12113e, licensed under Apache-2.0. -/

theorem Conjectures.Goldbach.Ogp12ErdosDistinct : (by
  classical
  exact
    ∀ h : ℤ, h ≠ 0 → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let S := (Finset.Icc 2 X).filter (fun p : ℕ => Nat.Prime p ∧ 0 < (p : ℤ)+h ∧ ∃ a b : ℕ, Nat.Prime a ∧ p=a^2+b^2)
    let y := Real.log (Real.log X)
    ∀ t : ℝ,
    let T := S.filter (fun p : ℕ => (((p : ℤ)+h).toNat.primeFactors.card : ℝ) ≤ y+t*Real.sqrt y)
    |(T.card : ℝ)/S.card - (∫ u in Set.Iic t, Real.exp (-u^2/2)/Real.sqrt (2*Real.pi))| ≤ C*(1+Real.log y)/Real.sqrt y) := by
  exact Conjectures.Goldbach.Ogp12ErdosDistinct_aux.erdos_distinct_of_fi_primes
    Conjectures.Goldbach.Ogp12ErdosDistinct_aux.fi_primes_bound
