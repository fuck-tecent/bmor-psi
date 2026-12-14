import Mathlib
import Conjectures.EmberEdisonNumberTheory.AxiommathDedekindZetaSevenEighths
import Conjectures.EmberEdisonNumberTheory.AxiommathIdealFiniteEulerCorrection
import Conjectures.EmberEdisonNumberTheory.OaiHeckeIdealSeriesEulerProduct

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of AxiomMath and OpenAI.
https://github.com/AxiomMath/DedekindZetaZeroFree/blob/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4/DedekindZetaZeroFree/Nonvanishing/Hecke/PrincipalCharacter.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.AxiommathPrincipalRayHeckeSevenEighths : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K],
    let O := NumberField.RingOfIntegers K
    ∀ m : Ideal O, m ≠ ⊥ → ∃ L : ℂ → ℂ,
      DifferentiableOn ℂ L ({1}ᶜ : Set ℂ) ∧
      (∀ s : ℂ, 1 < s.re → HasSum (fun I : Ideal O =>
        if I ≠ ⊥ ∧ I ⊔ m = ⊤ then (I.absNorm : ℂ) ^ (-s) else 0) (L s)) ∧
      ∀ s : ℂ, 7 / 8 < s.re → s ≠ 1 → L s ≠ 0) := by
  classical
  intro K _ _ O m hm
  let primes := IsDedekindDomain.HeightOneSpectrum O
  let support : Set primes := {P | P.asIdeal ∣ m}
  have hmNorm : 0 < m.absNorm := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hm)
  have hf : support.Finite :=
    (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := O) m.absNorm).subset
      (fun _ h => Nat.le_of_dvd hmNorm (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp h)))
  let S := hf.toFinset
  have hS (P : primes) : P ∈ S ↔ P.asIdeal ∣ m := by simp [S, support]
  have hcoprime (I : Ideal O) : (∀ P ∈ S, ¬ P.asIdeal ∣ I) ↔ I ⊔ m = ⊤ := by
    constructor
    · intro h
      by_contra hne
      obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal (I ⊔ m) hne
      have hmP : m ≤ P := le_sup_right.trans hle
      let v : primes := ⟨P, hP.isPrime, ne_bot_of_le_ne_bot hm hmP⟩
      exact h v ((hS v).mpr (Ideal.dvd_iff_le.mpr hmP))
        (Ideal.dvd_iff_le.mpr (le_sup_left.trans hle))
    · intro h P hP hd
      have hle : I ⊔ m ≤ P.asIdeal := sup_le (Ideal.dvd_iff_le.mp hd)
        (Ideal.dvd_iff_le.mp ((hS P).mp hP))
      rw [h] at hle
      exact P.isPrime.ne_top (top_le_iff.mp hle)
  obtain ⟨Z, hZdiff, hZseries, hZzero⟩ := Conjectures.EmberEdisonNumberTheory.AxiommathDedekindZetaSevenEighths K
  let E := fun s : ℂ => ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))
  have hE : Differentiable ℂ E ∧ ∀ s : ℂ, 0 < s.re → E s ≠ 0 := by
    simpa only [E, one_mul] using Conjectures.EmberEdisonNumberTheory.AxiommathIdealFiniteEulerCorrection K (fun _ => 1) (by simp) S
  refine ⟨fun s => E s * Z s, hE.1.differentiableOn.mul hZdiff, ?_, ?_⟩
  · intro s hs
    have hsne : s ≠ 0 := by
      rintro rfl
      norm_num at hs
    have hs0 : -s ≠ 0 := neg_ne_zero.mpr hsne
    have ht : (fun I : Ideal O =>
        if I ≠ ⊥ ∧ I ⊔ m = ⊤ then (I.absNorm : ℂ) ^ (-s) else 0) =
        OAI.NumberTheory.Transcendence.Artin.Dedekind.omitWeight S s := by
      funext I
      by_cases hI : I = ⊥
      · subst I
        simp [OAI.NumberTheory.Transcendence.Artin.Dedekind.omitWeight, OAI.NumberTheory.Transcendence.Artin.Dedekind.weight, Complex.zero_cpow hs0]
      · by_cases hIm : I ⊔ m = ⊤
        · have hkeep := (hcoprime I).mpr hIm
          rw [if_pos (And.intro hI hIm), OAI.NumberTheory.Transcendence.Artin.Dedekind.omitWeight, if_pos hkeep] <;> rfl
        · have hdrop := fun h => hIm ((hcoprime I).mp h)
          rw [if_neg (fun h : I ≠ ⊥ ∧ I ⊔ m = ⊤ => hIm h.2),
            OAI.NumberTheory.Transcendence.Artin.Dedekind.omitWeight, if_neg hdrop]
    change HasSum _ (E s * Z s)
    rw [ht, hZseries s hs]
    apply ((OAI.NumberTheory.Transcendence.Artin.Dedekind.weight_sum K hs).summable.norm.of_norm_bounded
      (OAI.NumberTheory.Transcendence.Artin.Dedekind.omitWeight_le S)).hasSum_iff.mpr
    exact OAI.NumberTheory.Transcendence.Artin.Dedekind.excise S hs
  · intro s hs hne
    exact mul_ne_zero (hE.2 s (by linarith)) (hZzero s hs hne)
