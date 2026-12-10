import Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.PolyaVinogradov
import Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.Burgess
import Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.GranvilleSoundararajanMinor

/-!
# PostGRH Polya–Vinogradov / Burgess / Granville–Soundararajan Short Character Sums

Combines three unconditional character-sum pillars:

* `polya_vinogradov` (Pólya–Vinogradov inequality, all moduli `q ≥ 1`),
* `burgess_r_step` (Burgess r-step amplification on prime moduli),
* `granville_soundararajan_cubic` (Granville–Soundararajan pretentious decay for
  cubic characters of prime modulus).
-/

theorem Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars :
    ((∃ C_PV : ℝ, 0 < C_PV ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ (M N : ℕ), ‖Finset.sum (Finset.Icc (M + 1) (M + N)) (fun n => χ (n : ZMod q))‖ ≤ C_PV * Real.sqrt (q : ℝ) * Real.log (2 * (q : ℝ))) ∧ (∀ (r : ℕ) (ε : ℝ), 1 ≤ r → 0 < ε → ∃ C_B : ℝ, 0 < C_B ∧ ∀ (q : ℕ) [NeZero q], Nat.Prime q → ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ (M N : ℕ), 1 ≤ N → ‖Finset.sum (Finset.Icc (M + 1) (M + N)) (fun n => χ (n : ZMod q))‖ ≤ C_B * (N : ℝ) ^ (1 - 1 / (r : ℝ)) * (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε)) ∧ (∃ C_GS : ℝ, 0 < C_GS ∧ ∀ (q : ℕ) [NeZero q], Nat.Prime q → ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ ^ 3 = 1 → ∀ (M N : ℕ), ‖Finset.sum (Finset.Icc (M + 1) (M + N)) (fun n => χ (n : ZMod q))‖ ≤ C_GS * Real.sqrt (q : ℝ) * (Real.log (2 * (q : ℝ))) ^ (1 - (1 : ℝ) / 100))) := by
  exact ⟨Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.polya_vinogradov,
    Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.burgess_r_step,
    Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.granville_soundararajan_cubic⟩
