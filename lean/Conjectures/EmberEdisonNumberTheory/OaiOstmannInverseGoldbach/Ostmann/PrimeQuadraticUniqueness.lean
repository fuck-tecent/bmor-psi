import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticGcdMainGrowth
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterLogDerivativeSeparated
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SignedSquarefreeRange

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/MaximalQuadraticBias.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap FourierTransform ComplexConjugate Classical

noncomputable def maximizingQuadraticTranslate (S : Finset ℕ) (p : ℕ) : ℕ :=
  Classical.choose (Finset.exists_max_image (Finset.range (p + 1))
    (fun t : ℕ => |residueTestMean S (quadraticResidueTest p t)|)
    (Finset.nonempty_range_iff.mpr (by omega)))

noncomputable def maximalQuadraticBias (S : Finset ℕ) (p : ℕ) : ℝ :=
  |residueTestMean S (quadraticResidueTest p (maximizingQuadraticTranslate S p))|

noncomputable def quadraticBandMass (A : Set ℕ) (N : ℕ) (T : ℝ) : ℝ :=
  ∑ p ∈ logPrimeBand T, (Real.log (p : ℝ) / p) * maximalQuadraticBias (tailSupport A N p) p

theorem quadraticResidueTest_translate_congr (p : ℕ) [NeZero p] (t u : ℤ)
    (htu : (t : ZMod p) = (u : ZMod p)) :
    quadraticResidueTest p t = quadraticResidueTest p u := by
  funext r
  rw [quadraticResidueTest_eq_character, quadraticResidueTest_eq_character, htu]

theorem translated_quadratic_bias_le_maximal (S : Finset ℕ) (p : ℕ) [NeZero p] (t : ℤ) :
    |residueTestMean S (quadraticResidueTest p t)| ≤ maximalQuadraticBias S p := by
  have hm := (Classical.choose_spec (Finset.exists_max_image (Finset.range (p + 1))
    (fun t : ℕ => |residueTestMean S (quadraticResidueTest p t)|)
    (Finset.nonempty_range_iff.mpr (by omega)))).2
  have he : (t : ZMod p) = (((t : ZMod p).val : ℕ) : ℤ) := by simp
  rw [quadraticResidueTest_translate_congr p t _ he]
  exact hm _ (Finset.mem_range.mpr (by have := ZMod.val_lt (t : ZMod p); omega))

theorem maximalQuadraticBias_nonneg (S : Finset ℕ) (p : ℕ) : 0 ≤ maximalQuadraticBias S p :=
  abs_nonneg _

theorem maximalQuadraticBias_le_one (S : Finset ℕ) (p : ℕ) : maximalQuadraticBias S p ≤ 1 :=
  residueTestMean_abs_le_one S _ (fun r _ => quadraticResidueTest_abs_le p _ r)

theorem quadraticBandMass_nonneg (A : Set ℕ) (N : ℕ) (T : ℝ) : 0 ≤ quadraticBandMass A N T := by
  apply Finset.sum_nonneg
  intro p hp
  have hprime := (logPrimeBand_mem hp).1
  exact mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_le)) (Nat.cast_nonneg _))
    (maximalQuadraticBias_nonneg _ _)

theorem quadraticBandMass_isLittleO
    (hBonami : PublishedBonamiBound) (P₀ : PublishedProgressionInput)
    (H : PublishedRealZeroInput P₀) (hSiegel : PublishedSiegelBound)
    (sieve : PublishedQuadraticLargeSieve) (hsize : PublishedSummandSizeBound)
    {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite) (h : EventuallyPrimeSumset A B)
    (N : ℕ) (hN : ∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p))
    (C₀ : ℝ) (hM : MertensEstimate C₀)
    (cψ Bψ : ℝ) (hcψ : 0 < cψ) (hBψ : 3 ≤ Bψ) (ψ : 𝓢(ℝ, ℂ))
    (hreal : ∀ x, conj (ψ x) = ψ x) (hψ0 : ∀ x, 0 ≤ (ψ x).re)
    (hψ1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, cψ ≤ (ψ x).re)
    (hsupp : ∀ x : ℝ, Bψ ^ 2 < |x| → 𝓕 ψ x = 0) :
    (fun T => quadraticBandMass A N T) =o[atTop] (fun T : ℝ => T) := by
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  have hδ : 0 < min c 1 := lt_min hc (by norm_num)
  have hh := eventual_translated_quadratic_bias_lt hBonami P₀ H hSiegel sieve hsize
    hA hB h N hN C₀ hM cψ Bψ hcψ hBψ ψ hreal hψ0 hψ1 hsupp (min c 1) hδ (min_le_right _ _)
  filter_upwards [hh, eventually_ge_atTop (0 : ℝ)] with T hh hT
  rw [Real.norm_eq_abs, abs_of_nonneg (quadraticBandMass_nonneg A N T), Real.norm_eq_abs, abs_of_nonneg hT]
  exact (hh (fun p => maximizingQuadraticTranslate (tailSupport A N p) p)).le.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hT)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/PrimeQuadraticUniqueness.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

noncomputable def complexJacobiCharacter (p : ℕ) [NeZero p] : DirichletCharacter ℂ p :=
  (jacobiCharacterInt p).ringHomComp (Int.castRingHom ℂ)

theorem prime_character_eq_of_square_eq_one {p : ℕ} [Fact p.Prime]
    (χ ψ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (hχ2 : χ ^ 2 = 1) (hψ2 : ψ ^ 2 = 1) : χ = ψ := by
  obtain ⟨g, hg⟩ := exists_zpow_surjective (ZMod p)ˣ
  have hext (φ θ : DirichletCharacter ℂ p) (heq : φ g = θ g) : φ = θ := by
    apply MulChar.equivToUnitHom.injective
    apply MonoidHom.ext
    intro u
    obtain ⟨z, rfl⟩ := hg u
    change φ.toUnitHom (g ^ z) = θ.toUnitHom (g ^ z)
    rw [map_zpow, map_zpow]
    congr 1
    exact Units.ext heq
  have hneg (φ : DirichletCharacter ℂ p) (hφ : φ ≠ 1) (hφ2 : φ ^ 2 = 1) : φ g = -1 := by
    have hs : φ g ^ 2 = 1 := by
      have hh := congrArg (fun θ : DirichletCharacter ℂ p => θ g) hφ2
      simpa only [MulChar.pow_apply_coe, MulChar.one_apply g.isUnit] using hh
    rcases sq_eq_one_iff.mp hs with hh | hh
    · exact (hφ (hext φ 1 (by simpa only [MulChar.one_apply g.isUnit] using hh))).elim
    · exact hh
  exact hext χ ψ ((hneg χ hχ hχ2).trans (hneg ψ hψ hψ2).symm)

theorem complexJacobiCharacter_square {p : ℕ} [Fact p.Prime] :
    complexJacobiCharacter p ^ 2 = 1 := by
  apply MulChar.IsQuadratic.sq_eq_one
  change ((jacobiCharacterInt p).ringHomComp (Int.castRingHom ℂ)).IsQuadratic
  rw [jacobiCharacterInt_prime]
  exact (quadraticChar_isQuadratic (ZMod p)).comp _

theorem complexJacobiCharacter_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    complexJacobiCharacter p ≠ 1 := by
  have hc : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp2
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hc
  intro he
  have hev := congrArg (fun χ : DirichletCharacter ℂ p => χ a) he
  have hneg : complexJacobiCharacter p a = -1 := by
    simp only [complexJacobiCharacter, MulChar.ringHomComp_apply, jacobiCharacterInt_prime]
    rw [ha]
    norm_num
  rw [hneg, MulChar.one_apply a.isUnit] at hev
  norm_num at hev

theorem prime_quadratic_character_unique {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) :
    χ = complexJacobiCharacter p :=
  prime_character_eq_of_square_eq_one χ _ hχ (complexJacobiCharacter_ne_one hp2)
    hχ2 complexJacobiCharacter_square

end Ostmann

end OAI

end
