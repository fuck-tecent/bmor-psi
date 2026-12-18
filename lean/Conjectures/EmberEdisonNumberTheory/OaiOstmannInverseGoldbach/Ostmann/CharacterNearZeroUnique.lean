import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterAmbientPrimeBounds
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedFinalPairDecay
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityCompletedStrip
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ComplexLowZeroBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticCharacterReal
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SplitPrimeAfterExclusion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterContourZeroSet
import Mathlib.Analysis.Complex.ExponentialBounds

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterZeroDiagonal.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem constituentMatchingFamily_empty {I D : Type*} [Fintype I] [Fintype D]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n) (M : ℕ) :
    constituentMatchingFamily role size χ κ pivot n P hP Q childBound pivotBound ranges
      leaf hist ∅ M = 0 := by
  simp only [constituentMatchingFamily, Finset.sum_empty, mul_zero, Finset.sum_const_zero]

theorem character_literal_diagonal_zero {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ)
    (Q : Fin (m + 1) → Finset ℕ) (U : Finset ℕ)
    (R : (v : CharacterCell k) → Fin (characterCellSize r f v) → Finset ℕ)
    (hQ : ∀ i : Fin m, Q i.succ = U) (htop : Disjoint U (Q 0))
    (hR : ∀ v i, Disjoint U (R v i))
    (χ : (Σ v, Fin (characterSize m r f v)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ v, Fin (characterSize m r f v)) → ℕ → ℂ)
    (pivot : ℕ → (Σ v, Fin (characterSize m r f v)))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (J : ℕ) (hJ : 0 < J) (cellLo cellHi : CharacterCell k → ℕ)
    (V cap : ℕ → ℕ) (leaf : ScheduleAtomState (characterRole k) → ℤ → ℂ)
    (center : ∀ p : ℕ, ZMod p) (p : CharacterRole k)
    (hlarge : ∀ q ∈ P, V 0 < q) :
    let lo := initialWordAtomLower J cellLo
    let hi := initialWordAtomUpper J cellHi
    let Q₀ := characterFullPrimeCells m r f Q R
    let ρ := fun i : Σ v, Fin (characterSize m r f v) => characterRole k i.1
    let A := selectedAnchorMatchingSet ρ 0 m (characterBulk m r f) (characterBulk_role m r f)
    scheduledConstituentDiagonal (characterRole k) (characterSize m r f) χ κ pivot P hP Q₀
      lo hi V cap leaf center p 0 =
      ∑ M ∈ Finset.Icc (lo p) (hi p),
        (constituentMatchingFamily (characterRole k) (characterSize m r f) χ κ pivot 0 P hP Q₀
          V cap (atomIntervalRanges (characterRole k) lo hi) leaf
          (scheduledFrequencyHistory V 0) A M).re := by
  have h := character_literal_diagonal_split m r f 0 Q U R hQ htop hR χ κ pivot P hP
    J hJ cellLo cellHi V cap leaf center p hlarge
  dsimp only at h ⊢
  have he : cellPreservingMatchings (selectedBulkLabel
      (fun i : Σ v, Fin (characterSize m r f v) => characterRole k i.1) 0 m
      (characterBulk m r f) (characterBulk_role m r f)) \
      selectedAnchorMatchingSet
        (fun i : Σ v, Fin (characterSize m r f v) => characterRole k i.1) 0 m
        (characterBulk m r f) (characterBulk_role m r f) = ∅ := by
    rw [selectedAnchorMatchingSet_zero, Finset.sdiff_self]
  rw [he] at h
  simpa only [constituentMatchingFamily_empty, Complex.zero_re, Finset.sum_const_zero,
    (add_zero)] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityPrimeBlock.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem exists_density_prime_block {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite)
    (N lo hi : ℕ) (U C E : ℝ) (hU : 1 ≤ U)
    (hUC : 4 * (Real.log 2 + 2 * C) ≤ U) (hM : MertensEstimate C)
    (hdis : ∀ p ∈ logPrimeBand U, Disjoint (tailResidues A N p) (negTailResidues B N p))
    (hbudget : (∑ p ∈ logPrimeBand U, Real.log (p : ℝ) * tailCollisionDefect A N p
      (summandTail A lo hi) (summandTail B lo hi)
      (fun _ => 1 / ((summandTail A lo hi).card : ℝ))
      (fun _ => 1 / ((summandTail B lo hi).card : ℝ))) ≤ E)
    (hE : 64 * E ≤ U / 4) :
    ∃ (z : ℕ) (P : Finset ℕ), 2 ≤ z ∧ P.Nonempty ∧ P ⊆ logPrimeBand U ∧
      (∀ p ∈ P, z ≤ p ∧ p < 2 * z) ∧
      (z : ℝ) ≤ (8 + 8 / Real.log 2) * Real.log z * P.card ∧
      (∀ p ∈ P, (p : ℝ) / 3 ≤ (tailSupport A N p).card ∧
        ((tailSupport A N p).card : ℝ) ≤ 2 * p / 3) := by
  let S := tailSupport A N
  let T := fun p => Finset.range p \ S p
  let μ := fun p => residueMass (summandTail A lo hi) (fun _ => 1 / ((summandTail A lo hi).card : ℝ)) p
  let ν := fun p => fiberMass (summandTail B lo hi) (fun _ => 1 / ((summandTail B lo hi).card : ℝ)) (negativeResidue p)
  have hprime (p : ℕ) (hp : p ∈ logPrimeBand U) : p.Prime := (logPrimeBand_mem hp).1
  have hS : ∀ p ∈ logPrimeBand U, (S p).Nonempty := fun p hp => tailSupport_nonempty hA N p (hprime p hp).pos
  have hT : ∀ p ∈ logPrimeBand U, (T p).Nonempty := fun p hp =>
    tailSupport_complement_nonempty hB (hprime p hp).pos (hdis p hp)
  have hc : ∀ p ∈ logPrimeBand U, (S p).card + (T p).card = p := fun p _ =>
    tailSupport_card_add_complement A N p
  let R := stableTailPrimes A B N lo hi (logPrimeBand U) 1
  have hRsub : R ⊆ logPrimeBand U := Finset.filter_subset _ _
  have hw := stableBiasPrimes_weight (logPrimeBand U) S T μ ν 1 E (by norm_num) hprime hS hT
    (fun p hp => (hc p hp).le) hbudget
  change (∑ p ∈ logPrimeBand U, Real.log (p : ℝ) / p) - 64 * E / 1 ^ 2 ≤
    ∑ p ∈ R, Real.log (p : ℝ) / p at hw
  norm_num only [one_pow, div_one] at hw
  have hmass : (1 / 2 : ℝ) * U ≤ ∑ p ∈ R, Real.log (p : ℝ) / p := by
    linarith [(logPrimeBand_weight_bounds U C hU hM).1]
  obtain ⟨z, P, hz, hP, hPne, hrange, hpop⟩ := exists_populated_prime_block R
    ⌊Real.exp (2 * U)⌋₊ U (1 / 2) hU (by norm_num)
    (fun p hp => hprime p (hRsub hp))
    (fun p hp => Nat.le_of_mem_primesLE (Finset.mem_sdiff.mp (hRsub hp)).1)
    (Nat.floor_le (Real.exp_nonneg _)) hmass
  refine ⟨z, P, hz, hPne, hP.trans hRsub, hrange, ?_, ?_⟩
  · convert hpop using 1
    ring
  · intro p hp
    have hh := stableBiasPrimes_pointwise (logPrimeBand U) S T μ ν
      (fun _ _ => 0) (fun _ _ => 0) 1 (by norm_num) (by norm_num) hS hT hc
      (fun _ _ _ _ => by norm_num) (fun _ _ _ _ => by norm_num) p (hP hp)
    exact ⟨hh.1, hh.2.1⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/EventualDensityPrimeBlock.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators Classical

theorem exists_eventual_density_prime_block (hsize : PublishedSummandSizeBound)
    {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite) (h : EventuallyPrimeSumset A B)
    (C : ℝ) (hM : MertensEstimate C) :
    ∃ N : ℕ, ∃ L₀ : ℝ, ∀ᶠ T : ℝ in atTop, ∀ L : ℝ,
      L₀ ≤ L → T ^ (3 / 2 : ℝ) ≤ L → L ≤ 2 * T ^ 2 →
      ∀ hi : ℕ, (hi : ℝ) = Real.exp L →
      N + tailCollisionCutoff L ≤ summandTailCutoff L ∧
      ∃ (z : ℕ) (P : Finset ℕ), 2 ≤ z ∧ P.Nonempty ∧
        P ⊆ logPrimeBand (T ^ (1 / 10000000 : ℝ)) ∧
        (∀ p ∈ P, z ≤ p ∧ p < 2 * z) ∧
        (z : ℝ) ≤ (8 + 8 / Real.log 2) * Real.log z * P.card ∧
        (∀ p ∈ P, (p : ℝ) / 3 ≤ (tailSupport A N p).card ∧
          ((tailSupport A N p).card : ℝ) ≤ 2 * p / 3) := by
  obtain ⟨N, hN⟩ := h.disjoint_tail_residues
  obtain ⟨a, ha, hlarge⟩ := exists_large_summand_tails hsize hA hB h
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp hlarge
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.mp (eventual_tailCollisionCutoff N)
  refine ⟨N, max L₁ L₂, ?_⟩
  have hγ : (0 : ℝ) < 1 / 10000000 := by norm_num
  filter_upwards [eventual_tailDefectBudget_negligible a C 1 (1 / 4) (1 / 10000000)
      (by norm_num) (by norm_num) hγ,
    (tendsto_rpow_atTop hγ).eventually_ge_atTop (max 1 (4 * (Real.log 2 + 2 * C))),
    eventually_ge_atTop (4096 : ℝ)] with T hloss hU hT
  intro L hL hTL hLU hi hhi
  have hcut := hL₂ L ((le_max_right _ _).trans hL)
  refine ⟨hcut.2.2, ?_⟩
  let U := T ^ (1 / 10000000 : ℝ)
  have hU1 : 1 ≤ U := (le_max_left _ _).trans hU
  have hUC : 4 * (Real.log 2 + 2 * C) ≤ U := (le_max_right _ _).trans hU
  have hUT : U ≤ T := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ T)
      (show (1 / 10000000 : ℝ) ≤ 1 by norm_num)
    simpa only [Real.rpow_one] using hh
  have hband := logPrimeBand_subset_tailCollisionCutoff T L U hT hTL hLU hUT
  obtain ⟨hsa, hsb, _, _, _⟩ := hL₁ L ((le_max_left _ _).trans hL) hi hhi
  have hsa' : a * Real.exp (L / 2) / L ^ 3 ≤ (summandTail A (summandTailCutoff L) hi).card := by
    simpa only [positiveSummandTail_card] using hsa
  have hsb' : a * Real.exp (L / 2) / L ^ 3 ≤ (summandTail B (summandTailCutoff L) hi).card := by
    simpa only [negativeSummandTail_card] using hsb
  have hfull := uniform_tail_collision_bound hA hB N (summandTailCutoff L) hi a L C
    ha hcut.1 hcut.2.1 hhi hcut.2.2
    (fun p hp => hN p (Nat.prime_of_mem_primesLE hp)) hsa' hsb' hM.lower
  apply exists_density_prime_block hA hB N (summandTailCutoff L) hi U C (tailDefectBudget a C L)
    hU1 hUC hM (fun p hp => hN p (logPrimeBand_mem hp).1)
  · apply le_trans _ hfull
    apply Finset.sum_le_sum_of_subset_of_nonneg hband
    intro p hp _
    apply mul_nonneg (Real.log_natCast_nonneg p)
    apply collisionDefect_nonneg
    · exact tailSupport_nonempty hA N p (Nat.prime_of_mem_primesLE hp).pos
    · exact tailSupport_complement_nonempty hB (Nat.prime_of_mem_primesLE hp).pos
        (hN p (Nat.prime_of_mem_primesLE hp))
    · exact (tailSupport_card_add_complement A N p).le
  · have hh := hloss L hcut.1 hLU
    simpa only [one_pow, div_one, one_div_mul_eq_div] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/NonquadraticZeroRegion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem exists_nonquadratic_zero_free_region : ∃ c : ℝ, 0 < c ∧
    ∀ (χ : PrimitiveComplexCharacter), χ.character ^ 2 ≠ 1 → ∀ i : ℕ,
      c / (Real.log χ.modulus + Real.log (|((actualCharacterZeros χ).zeros i).im| + 2) + 1) ≤
        1 - ((actualCharacterZeros χ).zeros i).re := by
  obtain ⟨C, hC, hb⟩ := exists_nonquadratic_zero_sum_bound
  refine ⟨1 / (2000 * (C + 1)), by positivity, ?_⟩
  intro χ hχ i
  let ρ := (actualCharacterZeros χ).zeros i
  let H := Real.log χ.modulus + Real.log (|ρ.im| + 2) + 1
  let δ := 1 / (100 * (C + 1) * H)
  have hq : 0 ≤ Real.log χ.modulus := Real.log_nonneg (by exact_mod_cast χ.positive)
  have ht : 0 ≤ Real.log (|ρ.im| + 2) := Real.log_nonneg (by linarith [abs_nonneg ρ.im])
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hHp : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hbudget : δ * (C * H) ≤ 1 / 100 := by
    dsimp [δ]
    have he : (1 / (100 * (C + 1) * H)) * (C * H) = C / (100 * (C + 1)) := by
      field_simp
    rw [he]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hcut : (1 / (2000 * (C + 1))) / H = δ / 20 := by
    dsimp [δ]
    field_simp
    ring
  rw [hcut]
  by_contra hnot
  have hnear : 1 - δ / 20 ≤ ρ.re := by dsimp [ρ]; linarith [lt_of_not_ge hnot]
  let a := 1 + δ - ρ.re
  let s : ℂ := ((1 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * I
  have ha : δ ≤ a := by dsimp [a]; linarith [((actualCharacterZeros χ).in_strip i).2]
  have ha' : a ≤ (21 / 20) * δ := by dsimp [a]; linarith
  have hterm := character_real_zero_term_le χ s (by dsimp [s]; simp; linarith)
    (by dsimp [s]; simp; linarith) i
  have hdiff : s - (actualCharacterZeros χ).zeros i = (a : ℂ) := by
    apply Complex.ext <;> simp [s, a, ρ]
  rw [hdiff, ← Complex.ofReal_inv, Complex.ofReal_re] at hterm
  have hupper := hb χ hχ (1 + δ) ρ.im (by linarith) (by linarith)
  have hup : 4 * characterRealZeroSum χ s ≤ 3 / δ + C * H := by
    simpa only [add_sub_cancel_left] using hupper
  have hp := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hterm (by norm_num : (0 : ℝ) ≤ 4)).trans hup) hδ.le
  have he : δ * (3 / δ + C * H) = 3 + δ * (C * H) := by field_simp
  rw [he] at hp
  have hm := real_zero_shifted_mass δ a hδ ha ha'
  simp only [div_eq_mul_inv] at hm
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/FullHeightRegionComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem conductor_height_log_ge_one (Q : ℕ) (hQ : 1 ≤ Q) (T : ℝ) (hT : 2 ≤ T) :
    1 ≤ Real.log (2 * (Q : ℝ) * T) := by
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  apply (Real.le_log_iff_exp_le (by positivity : 0 < 2 * (Q : ℝ) * T)).mpr
  have hh := mul_le_mul_of_nonneg_right hQr (by linarith : 0 ≤ T)
  exact Real.exp_one_lt_three.le.trans (by nlinarith)

theorem local_height_log_le (q Q : ℕ) (hq : 0 < q) (hqQ : q ≤ Q)
    (T : ℝ) (hT : 2 ≤ T) :
    Real.log q + Real.log (T + 2) + 1 ≤ 2 * Real.log (2 * (Q : ℝ) * T) := by
  have hQr : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hqp : (0 : ℝ) < q := by exact_mod_cast hq
  have hQ1 : 1 ≤ Q := (Nat.succ_le_iff.mpr hq).trans hqQ
  have hH := conductor_height_log_ge_one Q hQ1 T hT
  have hp : (q : ℝ) * (T + 2) ≤ 2 * (Q : ℝ) * T := by
    have hQpos : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    have hh := mul_le_mul_of_nonneg_right hQr (by linarith : 0 ≤ T + 2)
    nlinarith
  have hl := Real.log_le_log (mul_pos hqp (by linarith : 0 < T + 2)) hp
  rw [Real.log_mul hqp.ne' (by linarith : T + 2 ≠ 0)] at hl
  linarith

theorem small_cutoff_fraction (a b U V : ℝ) (ha : 0 ≤ a) (hU : 0 < U) (hV : 0 < V)
    (hab : a ≤ b / 4) (hUV : U ≤ 2 * V) : a / V ≤ b / (2 * U) := by
  apply (div_le_div_iff₀ hV (by positivity)).mpr
  have hh := mul_le_mul_of_nonneg_left hUV (by positivity : 0 ≤ 2 * a)
  have hh' := mul_le_mul_of_nonneg_right hab hV.le
  nlinarith

noncomputable def PrimitiveRealZero.asRealCharacter (e : PrimitiveRealZero) : PrimitiveRealCharacter where
  modulus := e.modulus
  positive := e.positive
  character := e.character
  primitive := e.primitive
  nontrivial := e.nontrivial

@[simp] theorem actualRealZero_asCharacter (χ : PrimitiveRealCharacter) (i : ℕ)
    (hi : ((realCharacterActualZeros χ).zeros i).im = 0) :
    ((actualRealCharacterZeroExpansion χ).realZero i hi).asRealCharacter = χ := rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ActualRealZeroIndices.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem PrimitiveRealZero.has_actual_index (e : PrimitiveRealZero) :
    ∃ i, (realCharacterActualZeros e.asRealCharacter).zeros i = (e.beta : ℂ) := by
  apply actualCharacterZeros_complete e.asRealCharacter.asComplex
  exact ⟨e.beta_pos, e.beta_lt_one, e.zero⟩

theorem PrimitiveRealZero.kernel_le_zero_sum (e : PrimitiveRealZero) (σ : ℝ)
    (hσ : 1 < σ) (hσ2 : σ ≤ 2) :
    1 / (σ - e.beta) ≤ shiftedRealCharacterZeroSum e.asRealCharacter (σ : ℂ) := by
  obtain ⟨i, hi⟩ := e.has_actual_index
  have hh := shifted_real_zero_term_le e.asRealCharacter (σ : ℂ) hσ hσ2 i
  rw [hi, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re] at hh
  simpa only [one_div] using hh

theorem PrimitiveRealZero.eq_of_character_beta {e f : PrimitiveRealZero}
    (hχ : e.asRealCharacter = f.asRealCharacter) (hβ : e.beta = f.beta) : e = f := by
  cases e
  cases f
  cases hχ
  cases hβ
  rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PagePairCapacity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

theorem eventual_page_pair_capacity (a C : ℝ) (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop,
      C * (Real.exp L / L ^ 40) < (a * Real.exp (L / 2) / L ^ 6) ^ 2 := by
  have hp : ∀ᶠ L : ℝ in atTop, C / a ^ 2 < L ^ 28 :=
    (tendsto_pow_atTop (by norm_num : (28 : ℕ) ≠ 0)).eventually_gt_atTop (C / a ^ 2)
  filter_upwards [hp, eventually_gt_atTop (0 : ℝ)] with L hpower hL
  have hmain : C < a ^ 2 * L ^ 28 := by
    have hh := (div_lt_iff₀ (pow_pos ha 2)).mp hpower
    simpa only [mul_comm] using hh
  have he : Real.exp L = (Real.exp (L / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
  have hfactor : 0 < Real.exp L / L ^ 40 := div_pos (Real.exp_pos L) (pow_pos hL 40)
  have hmul := mul_lt_mul_of_pos_right hmain hfactor
  have hid : a ^ 2 * L ^ 28 * (Real.exp L / L ^ 40) =
      (a * Real.exp (L / 2) / L ^ 6) ^ 2 := by
    rw [he]
    field_simp
  rwa [hid] at hmul

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RealCharacterPairZeroBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem exists_distinct_real_zero_sum_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ ψ : PrimitiveRealCharacter), χ ≠ ψ → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      shiftedRealCharacterZeroSum χ (σ : ℂ) + shiftedRealCharacterZeroSum ψ (σ : ℂ) ≤
        1 / (σ - 1) + 4 * (Real.log χ.modulus + Real.log ψ.modulus) + C := by
  obtain ⟨B, hB, hb⟩ := exists_nonprincipal_logDeriv_real_lower
  obtain ⟨G, hG, hg⟩ := exists_low_height_zero_sum_error
  obtain ⟨R, hR, hr⟩ := exists_vonMangoldt_series_bound
  refine ⟨R + B * Real.log 2 + 2 * G, by positivity, ?_⟩
  intro χ ψ hne σ hσ hσ2
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  let : NeZero ψ.modulus := ⟨ψ.positive.ne'⟩
  let N := χ.modulus * ψ.modulus
  let : NeZero N := ⟨Nat.mul_ne_zero χ.positive.ne' ψ.positive.ne'⟩
  have hχN : χ.modulus ∣ N := Nat.dvd_mul_right _ _
  have hψN : ψ.modulus ∣ N := Nat.dvd_mul_left _ _
  let a := DirichletCharacter.changeLevel hχN χ.complexCharacter
  let b := DirichletCharacter.changeLevel hψN ψ.complexCharacter
  have hab : a * b ≠ 1 := distinct_real_lifts_product_nonprincipal χ ψ hne hχN hψN
  have hp := real_character_pair_logDeriv_le a b (χ.lift_inverse_eq hχN)
    (ψ.lift_inverse_eq hψN) σ hσ
  have hprod := hb N (a * b) hab (σ : ℂ) hσ hσ2
  simp only [Complex.ofReal_im, abs_zero, zero_add] at hprod
  have hvr := (Complex.re_le_norm _).trans (hr σ hσ hσ2)
  have hχdiff := logDeriv_changeLevel_bound χ.complexCharacter hχN (σ : ℂ) hσ
  have hψdiff := logDeriv_changeLevel_bound ψ.complexCharacter hψN (σ : ℂ) hσ
  have hχre := Complex.re_le_norm (-(logDeriv (DirichletCharacter.LFunction a) (σ : ℂ) - logDeriv χ.L (σ : ℂ)))
  have hψre := Complex.re_le_norm (-(logDeriv (DirichletCharacter.LFunction b) (σ : ℂ) - logDeriv ψ.L (σ : ℂ)))
  simp only [Complex.neg_re, Complex.sub_re, norm_neg] at hχre hψre
  have hx := hg χ (σ : ℂ) hσ hσ2 (by simp)
  have hy := hg ψ (σ : ℂ) hσ hσ2 (by simp)
  have hlog : Real.log N = Real.log χ.modulus + Real.log ψ.modulus := by
    rw [show (N : ℝ) = (χ.modulus : ℝ) * ψ.modulus by simp [N], Real.log_mul]
    · exact_mod_cast χ.positive.ne'
    · exact_mod_cast ψ.positive.ne'
  change ‖logDeriv (DirichletCharacter.LFunction a) (σ : ℂ) - logDeriv χ.L (σ : ℂ)‖ ≤ _ at hχdiff
  change ‖logDeriv (DirichletCharacter.LFunction b) (σ : ℂ) - logDeriv ψ.L (σ : ℂ)‖ ≤ _ at hψdiff
  rw [hlog] at hχdiff hψdiff hprod
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RealZeroPairExclusion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem near_real_zero_inverse_mass (δ β : ℝ) (hδ : 0 < δ) (hβ : β < 1)
    (hnear : 1 - δ / 20 ≤ β) : 9 / 10 < δ * (1 / (1 + δ - β)) := by
  have hh := real_zero_shifted_mass δ (1 + δ - β) hδ (by linarith) (by linarith)
  simp only [div_eq_mul_inv] at hh ⊢
  nlinarith

theorem real_zero_pair_exclusion (e f : PrimitiveRealZero) (δ R S : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : δ * R ≤ 1 / 10) (hS : δ * S ≤ 1 / 10)
    (he : 1 - δ / 20 ≤ e.beta) (hf : 1 - δ / 20 ≤ f.beta)
    (hsingle : shiftedRealCharacterZeroSum e.asRealCharacter ((1 + δ : ℝ) : ℂ) ≤ 1 / δ + R)
    (hpair : e.asRealCharacter ≠ f.asRealCharacter →
      shiftedRealCharacterZeroSum e.asRealCharacter ((1 + δ : ℝ) : ℂ) +
        shiftedRealCharacterZeroSum f.asRealCharacter ((1 + δ : ℝ) : ℂ) ≤ 1 / δ + S) : e = f := by
  have hme := near_real_zero_inverse_mass δ e.beta hδ e.beta_lt_one he
  have hmf := near_real_zero_inverse_mass δ f.beta hδ f.beta_lt_one hf
  have heterm := e.kernel_le_zero_sum (1 + δ) (by linarith) (by linarith)
  have hfterm := f.kernel_le_zero_sum (1 + δ) (by linarith) (by linarith)
  have hcancel (C : ℝ) : δ * (1 / δ + C) = 1 + δ * C := by field_simp
  by_cases hχ : e.asRealCharacter = f.asRealCharacter
  · apply PrimitiveRealZero.eq_of_character_beta hχ
    by_contra hβ
    obtain ⟨i, hi⟩ := e.has_actual_index
    obtain ⟨j, hj⟩ := f.has_actual_index
    rw [← hχ] at hj
    have hij : i ≠ j := by
      intro hij
      apply hβ
      apply Complex.ofReal_injective
      rw [← hi, ← hj, hij]
    have hh := shifted_real_zero_pair_le e.asRealCharacter ((1 + δ : ℝ) : ℂ)
      (by simp; linarith) (by simp; linarith) i j hij
    rw [hi, hj, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      ← Complex.ofReal_inv, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_re] at hh
    have hp := mul_le_mul_of_nonneg_left (hh.trans hsingle) hδ.le
    rw [hcancel] at hp
    simp only [one_div] at hme hmf
    nlinarith
  · have hh := (add_le_add heterm hfterm).trans (hpair hχ)
    have hp := mul_le_mul_of_nonneg_left hh hδ.le
    rw [hcancel] at hp
    nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ActualPageUniqueness.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem exists_actual_page_uniqueness : ∃ κ : ℝ, 0 < κ ∧
    ∀ Q : ℕ, 2 ≤ Q → ∀ e f : PrimitiveRealZero,
      e.modulus ≤ Q → f.modulus ≤ Q →
      1 - κ / Real.log (4 * (Q : ℝ)) ≤ e.beta →
      1 - κ / Real.log (4 * (Q : ℝ)) ≤ f.beta → e = f := by
  obtain ⟨R, hR, hsingle⟩ := exists_real_zero_sum_upper
  obtain ⟨S, hS, hpair⟩ := exists_distinct_real_zero_sum_bound
  let D : ℝ := R + S + 10
  have hD : 0 < D := by dsimp [D]; positivity
  let κ : ℝ := 1 / (2000 * D)
  refine ⟨κ, by dsimp [κ]; positivity, ?_⟩
  intro Q hQ e f he hf hbe hbf
  let H : ℝ := Real.log (4 * (Q : ℝ))
  have hQr : 2 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hH : 1 ≤ H := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < 4 * (Q : ℝ))).mpr
    exact Real.exp_one_lt_three.le.trans (by linarith)
  have hHpos : 0 < H := by linarith
  have heLog : Real.log e.modulus ≤ H := by
    apply Real.log_le_log (by exact_mod_cast e.positive)
    have hh : (e.modulus : ℝ) ≤ Q := by exact_mod_cast he
    linarith
  have hfLog : Real.log f.modulus ≤ H := by
    apply Real.log_le_log (by exact_mod_cast f.positive)
    have hh : (f.modulus : ℝ) ≤ Q := by exact_mod_cast hf
    linarith
  let δ : ℝ := 1 / (100 * D * H)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    apply (div_le_one (by positivity : 0 < 100 * D * H)).mpr
    have hh := mul_le_mul_of_nonneg_left hH hD.le
    dsimp [D] at *
    nlinarith
  have hRerr : δ * ((1 / 2) * Real.log e.modulus + R) ≤ 1 / 10 := by
    rw [show δ * ((1 / 2) * Real.log e.modulus + R) =
      ((1 / 2) * Real.log e.modulus + R) / (100 * D * H) by dsimp [δ]; ring]
    apply (div_le_iff₀ (by positivity : 0 < 100 * D * H)).mpr
    have hrh := mul_le_mul_of_nonneg_left hH hR.le
    have hsh := mul_nonneg hS.le hHpos.le
    dsimp [D]
    nlinarith
  have hSerr : δ * (4 * (Real.log e.modulus + Real.log f.modulus) + S) ≤ 1 / 10 := by
    rw [show δ * (4 * (Real.log e.modulus + Real.log f.modulus) + S) =
      (4 * (Real.log e.modulus + Real.log f.modulus) + S) / (100 * D * H) by
        dsimp [δ]; ring]
    apply (div_le_iff₀ (by positivity : 0 < 100 * D * H)).mpr
    have hsh := mul_le_mul_of_nonneg_left hH hS.le
    have hrh := mul_nonneg hR.le hHpos.le
    dsimp [D]
    nlinarith
  have hgap : κ / H = δ / 20 := by
    dsimp [κ, δ]
    field_simp
    ring
  apply real_zero_pair_exclusion e f δ
    ((1 / 2) * Real.log e.modulus + R)
    (4 * (Real.log e.modulus + Real.log f.modulus) + S)
    hδ hδ1 hRerr hSerr
  · change 1 - κ / H ≤ e.beta at hbe
    rwa [hgap] at hbe
  · change 1 - κ / H ≤ f.beta at hbf
    rwa [hgap] at hbf
  · simpa only [add_sub_cancel_left, add_assoc, PrimitiveRealZero.asRealCharacter] using
      hsingle e.asRealCharacter (1 + δ) (by linarith) (by linarith)
  · intro hne
    simpa only [add_sub_cancel_left, add_assoc, PrimitiveRealZero.asRealCharacter] using
      hpair e.asRealCharacter f.asRealCharacter hne (1 + δ) (by linarith) (by linarith)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ActualLocalZeros.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def actualPageConstant : ℝ := Classical.choose exists_actual_page_uniqueness

theorem actualPageConstant_pos : 0 < actualPageConstant :=
  (Classical.choose_spec exists_actual_page_uniqueness).1

theorem actualPage_unique (Q : ℕ) (hQ : 2 ≤ Q) (e f : PrimitiveRealZero)
    (he : e.modulus ≤ Q) (hf : f.modulus ≤ Q)
    (hbe : 1 - actualPageConstant / Real.log (4 * (Q : ℝ)) ≤ e.beta)
    (hbf : 1 - actualPageConstant / Real.log (4 * (Q : ℝ)) ≤ f.beta) : e = f :=
  (Classical.choose_spec exists_actual_page_uniqueness).2 Q hQ e f he hf hbe hbf

noncomputable def actualLocalZero (q : ℕ) : Option PrimitiveRealZero := by
  classical
  exact if h : ∃ e : PrimitiveRealZero, e.modulus ∣ q ∧
      1 - actualPageConstant / Real.log (4 * (q : ℝ)) ≤ e.beta then
    some (Classical.choose h) else none

theorem actualLocalZero_spec (q : ℕ) (e : PrimitiveRealZero)
    (he : actualLocalZero q = some e) :
    e.modulus ∣ q ∧ 1 - actualPageConstant / Real.log (4 * (q : ℝ)) ≤ e.beta := by
  classical
  unfold actualLocalZero at he
  split at he
  next h =>
    have hh := Classical.choose_spec h
    have heq : Classical.choose h = e := Option.some.inj he
    rwa [heq] at hh
  next => simp at he

theorem actualLocalZero_complete (q : ℕ) (hq : 1 ≤ q) (e : PrimitiveRealZero)
    (he : e.modulus ∣ q)
    (hbe : 1 - actualPageConstant / Real.log (4 * (q : ℝ)) ≤ e.beta) :
    actualLocalZero q = some e := by
  classical
  have hq2 : 2 ≤ q := by
    by_contra hn
    have hq1 : q = 1 := by omega
    have he1 : e.modulus = 1 := Nat.eq_one_of_dvd_one (hq1 ▸ he)
    exact e.modulus_ne_one he1
  unfold actualLocalZero
  rw [dite_eq_left ⟨e, he, hbe⟩]
  apply congrArg some
  have hh := Classical.choose_spec (show ∃ f : PrimitiveRealZero, f.modulus ∣ q ∧
      1 - actualPageConstant / Real.log (4 * (q : ℝ)) ≤ f.beta from ⟨e, he, hbe⟩)
  exact actualPage_unique q hq2 _ e (Nat.le_of_dvd (by omega) hh.1)
    (Nat.le_of_dvd (by omega) he) hh.2 hbe

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ActualProgressionInput.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def ActualProgressionTheta : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ q : ℕ, 1 ≤ q → ∀ a : ℕ, a.Coprime q → ∀ x : ℝ, 2 ≤ x →
      |primeProgressionTheta q a x -
        thetaMainTerm (Nat.totient q) (pageCoefficient (actualLocalZero q) a)
          (pageBeta (actualLocalZero q)) x| ≤
        C * x * Real.exp (-c * Real.sqrt (Real.log x))

noncomputable def progressionInput_of_actual_theta (h : ActualProgressionTheta) :
    PublishedProgressionInput := {
  kappa := actualPageConstant
  decay := Classical.choose h
  errorConstant := Classical.choose (Classical.choose_spec h)
  kappa_pos := actualPageConstant_pos
  decay_pos := (Classical.choose_spec (Classical.choose_spec h)).1
  errorConstant_nonneg := (Classical.choose_spec (Classical.choose_spec h)).2.1
  localZero := actualLocalZero
  divides := fun q e he => (actualLocalZero_spec q e he).1
  complete := actualLocalZero_complete
  unique := actualPage_unique
  theta := (Classical.choose_spec (Classical.choose_spec h)).2.2 }

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ComplexRegionFromPage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem complexZeroRegion_of_page (κ : ℝ) (hκ : 0 < κ)
    (hunique : ∀ Q : ℕ, 2 ≤ Q → ∀ e f : PrimitiveRealZero,
      e.modulus ≤ Q → f.modulus ≤ Q →
      1 - κ / Real.log (4 * (Q : ℝ)) ≤ e.beta →
      1 - κ / Real.log (4 * (Q : ℝ)) ≤ f.beta → e = f) :
    PublishedComplexZeroRegion actualCharacterZeros := by
  classical
  obtain ⟨cn, hcn, hn⟩ := exists_nonquadratic_zero_free_region
  obtain ⟨cr, hcr, hr⟩ := exists_full_height_real_region
  let c := min (cn / 4) (min (cr / 4) κ)
  have hc : 0 < c := lt_min (by positivity) (lt_min (by positivity) hκ)
  have hcnc : c ≤ cn / 4 := min_le_left _ _
  have hcrc : c ≤ cr / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hcP : c ≤ κ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc, ?_⟩
  intro Q hQ T hT
  let H := Real.log (2 * (Q : ℝ) * T)
  have hQ1 : 1 ≤ Q := by omega
  have hHp : 0 < H := lt_of_lt_of_le zero_lt_one (conductor_height_log_ge_one Q hQ1 T hT)
  have hconvert : ∀ (χ : PrimitiveComplexCharacter), χ.modulus ≤ Q → ∀ i : ℕ,
      |((actualCharacterZeros χ).zeros i).im| ≤ T →
      1 - c / H ≤ ((actualCharacterZeros χ).zeros i).re →
      ∃ e : PrimitiveRealZero, e.modulus = χ.modulus ∧
        e.beta = ((actualCharacterZeros χ).zeros i).re ∧ e.asRealCharacter.asComplex = χ := by
    intro χ hχ i hi hnear
    let U := Real.log χ.modulus + Real.log (T + 2) + 1
    have hq : 0 ≤ Real.log χ.modulus := Real.log_nonneg (by exact_mod_cast χ.positive)
    have ht : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
    have hUp : 0 < U := by dsimp [U]; linarith
    have hUH : U ≤ 2 * H := local_height_log_le χ.modulus Q χ.positive hχ T hT
    have hsq : χ.character ^ 2 = 1 := by
      by_contra hsq
      let V := Real.log χ.modulus + Real.log (|((actualCharacterZeros χ).zeros i).im| + 2) + 1
      have hVp : 0 < V := by
        have hl : 0 ≤ Real.log (|((actualCharacterZeros χ).zeros i).im| + 2) :=
          Real.log_nonneg (by linarith [abs_nonneg ((actualCharacterZeros χ).zeros i).im])
        dsimp [V]
        linarith
      have hVU : V ≤ U := by
        have hl := Real.log_le_log (by positivity : 0 < |((actualCharacterZeros χ).zeros i).im| + 2)
          (show |((actualCharacterZeros χ).zeros i).im| + 2 ≤ T + 2 by linarith)
        dsimp [V, U]
        linarith
      have hcut := small_cutoff_fraction c cn U H hc.le hUp hHp hcnc hUH
      have hhalf : cn / (2 * U) < cn / U := by
        apply (div_lt_div_iff₀ (by positivity) hUp).mpr
        nlinarith
      have hmono : cn / U ≤ cn / V := by
        apply (div_le_div_iff₀ hUp hVp).mpr
        exact mul_le_mul_of_nonneg_left hVU hcn.le
      have hzero := hn χ hsq i
      change cn / V ≤ _ at hzero
      linarith
    have hcut := small_cutoff_fraction c cr U H hc.le hUp hHp hcrc hUH
    have hhalf : cr / (2 * U) ≤ cr / U := by
      apply (div_le_div_iff₀ (by positivity) hUp).mpr
      nlinarith
    have hnearR : 1 - cr / U ≤ ((actualCharacterZeros χ).zeros i).re := by linarith
    have him : ((realCharacterActualZeros (χ.asReal hsq)).zeros i).im = 0 :=
      (hr (χ.asReal hsq) T hT).1 i
        (by rw [realCharacterActualZeros, χ.asReal_asComplex hsq]; exact hi)
        (by
          change 1 - cr / U ≤ ((actualCharacterZeros (χ.asReal hsq).asComplex).zeros i).re
          rw [χ.asReal_asComplex hsq]
          exact hnearR)
    let e := (actualRealCharacterZeroExpansion (χ.asReal hsq)).realZero i him
    refine ⟨e, rfl, ?_, ?_⟩
    · change ((realCharacterActualZeros (χ.asReal hsq)).zeros i).re = _
      rw [realCharacterActualZeros, χ.asReal_asComplex hsq]
    · change ((actualRealCharacterZeroExpansion (χ.asReal hsq)).realZero i him).asRealCharacter.asComplex = χ
      rw [actualRealZero_asCharacter, PrimitiveComplexCharacter.asReal_asComplex]
  have hlog4 : 0 < Real.log (4 * (Q : ℝ)) := Real.log_pos (by exact_mod_cast (by omega : 1 < 4 * Q))
  have hlogH : Real.log (4 * (Q : ℝ)) ≤ H := by
    apply Real.log_le_log (by positivity)
    have hQr : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
    nlinarith
  have hPage : c / H ≤ κ / Real.log (4 * (Q : ℝ)) := by
    apply (div_le_div_iff₀ hHp hlog4).mpr
    exact (mul_le_mul_of_nonneg_left hlogH hc.le).trans
      (mul_le_mul_of_nonneg_right hcP hHp.le)
  have huniq (χ ψ : PrimitiveComplexCharacter) (hχ : χ.modulus ≤ Q) (hψ : ψ.modulus ≤ Q)
      (i j : ℕ) (hi : |((actualCharacterZeros χ).zeros i).im| ≤ T)
      (hj : |((actualCharacterZeros ψ).zeros j).im| ≤ T)
      (hni : 1 - c / H ≤ ((actualCharacterZeros χ).zeros i).re)
      (hnj : 1 - c / H ≤ ((actualCharacterZeros ψ).zeros j).re) : χ = ψ := by
    obtain ⟨e, heq, heb, heχ⟩ := hconvert χ hχ i hi hni
    obtain ⟨f, hfq, hfb, hfψ⟩ := hconvert ψ hψ j hj hnj
    have hef := hunique Q (by omega) e f (by simpa [heq] using hχ)
      (by simpa [hfq] using hψ) (by rw [heb]; linarith) (by rw [hfb]; linarith)
    exact heχ.symm.trans ((congrArg (fun e : PrimitiveRealZero => e.asRealCharacter.asComplex) hef).trans hfψ)
  by_cases hex : ∃ χ : PrimitiveComplexCharacter, χ.modulus ≤ Q ∧ ∃ i : ℕ,
      |((actualCharacterZeros χ).zeros i).im| ≤ T ∧ 1 - c / H ≤ ((actualCharacterZeros χ).zeros i).re
  · obtain ⟨χ₀, hχ₀, i₀, hi₀, hn₀⟩ := hex
    refine ⟨some χ₀, ?_⟩
    intro χ hχ hne i hi
    by_contra hbad
    have hn : 1 - c / H ≤ ((actualCharacterZeros χ).zeros i).re := by linarith [lt_of_not_ge hbad]
    exact hne (congrArg some (huniq χ χ₀ hχ hχ₀ i i₀ hi hi₀ hn hn₀))
  · refine ⟨none, ?_⟩
    intro χ hχ _ i hi
    by_contra hbad
    exact hex ⟨χ, hχ, i, hi, by linarith [lt_of_not_ge hbad]⟩

theorem PublishedProgressionInput.complexZeroRegion (P : PublishedProgressionInput) :
    PublishedComplexZeroRegion actualCharacterZeros :=
  complexZeroRegion_of_page P.kappa P.kappa_pos P.unique

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ActualComplexZeroRegion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem actualComplexZeroRegion : PublishedComplexZeroRegion actualCharacterZeros := by
  obtain ⟨κ, hκ, hpage⟩ := exists_actual_page_uniqueness
  exact complexZeroRegion_of_page κ hκ hpage

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/GammaHalfStripBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem gammaReal_logarithmic_half_strip : ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ,
    1 / 2 ≤ s.re → s.re ≤ 3 →
      ‖logDeriv Complex.Gammaℝ s‖ ≤ B * Real.log (|s.im| + 2) := by
  obtain ⟨C, hC, hb⟩ := Complex.exists_norm_digamma_div_two_le_log
    (a := 1 / 2) (b := 3) (by norm_num)
  let D := |Real.log Real.pi| / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨C + D + 1, by positivity, ?_⟩
  intro s hs hs'
  have hregular : ∀ n : ℕ, s / 2 ≠ -(n : ℂ) := by
    intro n hn
    have hh := congrArg Complex.re hn
    simp only [div_ofNat_re, neg_re, natCast_re] at hh
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog : Real.log 2 ≤ Real.log (|s.im| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  have hlogpos : 0 < Real.log (|s.im| + 2) := hlog2.trans_le hlog
  have hDlog : |Real.log Real.pi| ≤ D * Real.log (|s.im| + 2) := by
    have hm := mul_le_mul_of_nonneg_left hlog hD
    dsimp [D] at hm
    rwa [div_mul_cancel₀ _ hlog2.ne'] at hm
  have hpi : ‖Complex.log (Real.pi : ℂ)‖ = |Real.log Real.pi| := by
    rw [← Complex.ofReal_log Real.pi_pos.le, Complex.norm_real, Real.norm_eq_abs]
  rw [gammaReal_logDeriv s hregular, norm_div, norm_ofNat]
  have hh := (norm_sub_le (Complex.digamma (s / 2)) (Complex.log (Real.pi : ℂ))).trans
    (add_le_add (hb s hs hs') (le_refl _))
  rw [hpi] at hh
  change ‖Complex.digamma (s / 2) - Complex.log (Real.pi : ℂ)‖ / 2 ≤ _
  nlinarith

theorem characterGamma_logarithmic_half_strip : ∃ B : ℝ, 0 < B ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ), 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖logDeriv (DirichletCharacter.gammaFactor χ.character) s‖ ≤
        B * Real.log (|s.im| + 2) := by
  obtain ⟨B, hB, hb⟩ := gammaReal_logarithmic_half_strip
  refine ⟨B, hB, ?_⟩
  intro χ s hs hs'
  by_cases he : χ.character.Even
  · rw [show DirichletCharacter.gammaFactor χ.character = Complex.Gammaℝ from
      funext (fun u => by simp [DirichletCharacter.gammaFactor, he])]
    exact hb s hs (by linarith)
  · rw [show DirichletCharacter.gammaFactor χ.character =
        Complex.Gammaℝ ∘ (fun u : ℂ => u + 1) from
      funext (fun u => by simp [DirichletCharacter.gammaFactor, he])]
    rw [logDeriv_comp (g := fun u : ℂ => u + 1) (x := s)
      (gammaReal_analyticAt_pos (s + 1) (by simp; linarith)).differentiableAt
      (differentiableAt_id.add_const (1 : ℂ))]
    simpa using hb (s + 1) (by simp; linarith) (by simp; linarith)

theorem characterGammaInverse_logarithmic_half_strip : ∃ B : ℝ, 0 < B ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ), 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖logDeriv χ.gammaInverse s‖ ≤ B * Real.log (|s.im| + 2) := by
  obtain ⟨B, hB, hb⟩ := characterGamma_logarithmic_half_strip
  refine ⟨B, hB, ?_⟩
  intro χ s hs hs2
  have he := logDeriv_fun_zpow (χ.gammaFactor_differentiableAt_pos s (by linarith)) (-1 : ℤ)
  have hi : logDeriv χ.gammaInverse s = -logDeriv (DirichletCharacter.gammaFactor χ.character) s := by
    rw [show χ.gammaInverse = (fun x => (DirichletCharacter.gammaFactor χ.character x)⁻¹) from rfl]
    simpa only [zpow_neg_one, Int.cast_neg, Int.cast_one, neg_one_mul] using he
  rw [hi, norm_neg]
  exact hb χ s hs hs2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterNearZeroUnique.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem character_near_zero_unique : ∃ c : ℝ, 0 < c ∧
    ∀ (χ : PrimitiveComplexCharacter) (T : ℝ), 2 ≤ T →
      let H := Real.log χ.modulus + Real.log (T + 2) + 1
      (∀ i : ℕ, |((actualCharacterZeros χ).zeros i).im| ≤ T →
        1 - c / H ≤ ((actualCharacterZeros χ).zeros i).re →
          χ.character ^ 2 = 1 ∧ ((actualCharacterZeros χ).zeros i).im = 0) ∧
      (∀ i j : ℕ, |((actualCharacterZeros χ).zeros i).im| ≤ T →
        |((actualCharacterZeros χ).zeros j).im| ≤ T →
        1 - c / H ≤ ((actualCharacterZeros χ).zeros i).re →
        1 - c / H ≤ ((actualCharacterZeros χ).zeros j).re → i = j) := by
  obtain ⟨cn, hcn, hn⟩ := exists_nonquadratic_zero_free_region
  obtain ⟨cr, hcr, hr⟩ := exists_full_height_real_region
  let c := min (cn / 2) (cr / 2)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hcnc : c < cn := by
    have hh := min_le_left (cn / 2) (cr / 2)
    dsimp [c]
    linarith
  have hcrc : c ≤ cr := by
    have hh := min_le_right (cn / 2) (cr / 2)
    dsimp [c]
    linarith
  refine ⟨c, hc, ?_⟩
  intro χ T hT
  dsimp only
  let H := Real.log χ.modulus + Real.log (T + 2) + 1
  have hq : 0 ≤ Real.log χ.modulus := Real.log_nonneg (by exact_mod_cast χ.positive)
  have hHp : 0 < H := by
    have ht : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
    dsimp [H]
    linarith
  by_cases hsq : χ.character ^ 2 = 1
  · have hreal := hr (χ.asReal hsq) T hT
    dsimp only at hreal
    simp only [realCharacterActualZeros] at hreal
    rw [χ.asReal_asComplex hsq] at hreal
    have hcut : c / H ≤ cr / H := div_le_div_of_nonneg_right hcrc hHp.le
    constructor
    · intro i hi hnear
      refine ⟨hsq, ?_⟩
      apply hreal.1 i
      · exact hi
      · change 1 - cr / H ≤ _
        linarith
    · intro i j hi hj hni hnj
      apply hreal.2 i j
      · exact hi
      · exact hj
      · change 1 - cr / H ≤ _
        linarith
      · change 1 - cr / H ≤ _
        linarith
  · have hnone (i : ℕ) (hi : |((actualCharacterZeros χ).zeros i).im| ≤ T)
        (hnear : 1 - c / H ≤ ((actualCharacterZeros χ).zeros i).re) : False := by
      let V := Real.log χ.modulus + Real.log (|((actualCharacterZeros χ).zeros i).im| + 2) + 1
      have hVp : 0 < V := by
        have ht : 0 ≤ Real.log (|((actualCharacterZeros χ).zeros i).im| + 2) :=
          Real.log_nonneg (by linarith [abs_nonneg ((actualCharacterZeros χ).zeros i).im])
        dsimp [V]
        linarith
      have hVH : V ≤ H := by
        have hh := Real.log_le_log (by positivity : 0 < |((actualCharacterZeros χ).zeros i).im| + 2)
          (show |((actualCharacterZeros χ).zeros i).im| + 2 ≤ T + 2 by linarith)
        dsimp [V, H]
        linarith
      have hm : cn / H ≤ cn / V := div_le_div_of_nonneg_left hcn.le hVp hVH
      have hs : c / H < cn / H := (div_lt_div_iff_of_pos_right hHp).mpr hcnc
      have hz := hn χ hsq i
      change cn / V ≤ _ at hz
      linarith
    exact ⟨fun i hi hnear => (hnone i hi hnear).elim,
      fun i _ hi _ hnear _ => (hnone i hi hnear).elim⟩

end Ostmann

end OAI

end
