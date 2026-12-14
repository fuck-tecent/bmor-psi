import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart002
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart008
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart009
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart010
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart013
import Mathlib.NumberTheory.Bertrand

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.Probability.BlockComparison -/
section HarperUnit93
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℂ} {μ : Measure Ω}

theorem integral_localLog_sq_tiltedMeasure_le (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : ℂ} (hw : ‖w‖ ≤ 1 / 5)
    (ha : ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 5) :
    (∫ ω, localLog w (X (p : ℕ) ω) ^ 2
        ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ))
      ≤ (11 / 5 : ℝ) ^ 2 * ‖w‖ ^ 2 := by
  have hkey := abs_sub_le_iff.1 (abs_integral_localLog_sq_tiltedMeasure_sub_le hX y hs hp hw)
  have hw0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg _
  have ha0 : (0 : ℝ) ≤ ‖((p : ℕ) : ℂ) ^ (-s)‖ := norm_nonneg _
  have h1 : ‖w‖ ^ 3 ≤ 1 / 5 * ‖w‖ ^ 2 := by nlinarith [sq_nonneg ‖w‖]
  have h2 : ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2 ≤ 1 / 25 := by nlinarith
  have h3 : ‖w‖ ^ 2 * ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2 ≤ ‖w‖ ^ 2 * (1 / 25) :=
    mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  linarith [hkey.1, h1, h3]

lemma memLp_two_localLog_tiltedMeasure (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : ℂ} (hw : ‖w‖ ≤ 1 / 5) :
    MemLp (fun ω => localLog w (X (p : ℕ) ω)) 2
      (tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ) := by
  have hint := integrable_localLog_mul_self_tiltedMeasure hX y hs hp hw
  have hmeas : Measurable (fun ω => localLog w (X (p : ℕ) ω)) :=
    (measurable_localLog w).comp (hX.measurable (p : ℕ) p.2)
  refine (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2 ?_
  simpa only [pow_two] using hint

lemma sq_integral_localLog_le_integral_mul_self (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : ℂ} (hw : ‖w‖ ≤ 1 / 5) :
    (∫ ω, localLog w (X (p : ℕ) ω)
        ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ)) ^ 2
      ≤ ∫ ω, localLog w (X (p : ℕ) ω) * localLog w (X (p : ℕ) ω)
        ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ) := by
  have := hX.isProbabilityMeasure_tiltedMeasure y hs
  exact sq_integral_le_integral_mul_self (memLp_two_localLog_tiltedMeasure hX y hs hp hw)

noncomputable def blockThirdConst : ℝ :=
  (11 / 5 : ℝ) ^ 3 * (1 + 4 * absMomentConst 3) + 4 * (49 / 240 : ℝ) ^ 3

noncomputable def blockThirdConst₂ : ℝ :=
  2 * ((11 / 5 : ℝ) ^ 3 + 4 * (absMomentConst 3 * (11 / 5 : ℝ) ^ 3 + (57 / 5 : ℝ) ^ 3))

theorem integral_abs_cube_matching_localLog_le {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {Y : Ω' → ℝ} (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re)
    {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : ℂ} (hw : ‖w‖ ≤ 1 / 5)
    (ha : ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 5) (hYm : Measurable Y)
    (hlaw : Q.map Y = gaussianReal
      (∫ ω, localLog w (X (p : ℕ) ω)
        ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ))
      (matchingVar
        (∫ ω, localLog w (X (p : ℕ) ω)
          ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ))
        (∫ ω, localLog w (X (p : ℕ) ω) * localLog w (X (p : ℕ) ω)
          ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ)))) :
    ∫ ω, |Y ω| ^ 3 ∂Q
      ≤ 4 * (absMomentConst 3 * (11 / 5 : ℝ) ^ 3 + (49 / 240 : ℝ) ^ 3) * ‖w‖ ^ 3 := by
  set Pt := tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ with hPt
  set m₁ : ℝ := ∫ ω, localLog w (X (p : ℕ) ω) ∂Pt with hm₁
  set m₂ : ℝ := ∫ ω, localLog w (X (p : ℕ) ω) * localLog w (X (p : ℕ) ω) ∂Pt with hm₂
  have hw0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg _
  have hcs : m₁ ^ 2 ≤ m₂ := sq_integral_localLog_le_integral_mul_self hX y hs hp hw
  
  have hmean : |m₁| ≤ 49 / 240 * ‖w‖ := by
    have hb := abs_integral_localLog_tiltedMeasure_le hX y hs hp hw ha
    nlinarith [abs_nonneg m₁, norm_nonneg (((p : ℕ) : ℂ) ^ (-s))]
  have hmean₃ : |m₁| ^ 3 ≤ (49 / 240 : ℝ) ^ 3 * ‖w‖ ^ 3 := by
    have := pow_le_pow_left₀ (abs_nonneg m₁) hmean 3
    calc |m₁| ^ 3 ≤ (49 / 240 * ‖w‖) ^ 3 := this
      _ = (49 / 240 : ℝ) ^ 3 * ‖w‖ ^ 3 := by ring
  
  have hsq : m₂ ≤ (11 / 5 * ‖w‖) ^ 2 := by
    have h := integral_localLog_sq_tiltedMeasure_le hX y hs hp hw ha
    have hpow : (∫ ω, localLog w (X (p : ℕ) ω) ^ 2 ∂Pt) = m₂ := by
      rw [hm₂]; simp only [pow_two]
    rw [hpow] at h
    calc m₂ ≤ (11 / 5 : ℝ) ^ 2 * ‖w‖ ^ 2 := h
      _ = (11 / 5 * ‖w‖) ^ 2 := by ring
  have hroot : √m₂ ≤ 11 / 5 * ‖w‖ := by
    refine le_trans (Real.sqrt_le_sqrt hsq) ?_
    rw [Real.sqrt_sq (by positivity)]
  have hroot₃ : √m₂ ^ 3 ≤ (11 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by
    calc √m₂ ^ 3 ≤ (11 / 5 * ‖w‖) ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 3
      _ = (11 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by ring
  refine le_trans (integral_abs_cube_of_hasLaw_matching hYm hcs hlaw) ?_
  have hc := absMomentConst_nonneg 3
  nlinarith [hroot₃, hmean₃]

theorem third_moment_add_matching_le {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {Y : Ω' → ℝ} (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re)
    {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : ℂ} (hw : ‖w‖ ≤ 1 / 5)
    (ha : ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 5) (hYm : Measurable Y)
    (hlaw : Q.map Y = gaussianReal
      (∫ ω, localLog w (X (p : ℕ) ω)
        ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ))
      (matchingVar
        (∫ ω, localLog w (X (p : ℕ) ω)
          ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ))
        (∫ ω, localLog w (X (p : ℕ) ω) * localLog w (X (p : ℕ) ω)
          ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ)))) :
    (∫ ω, |localLog w (X (p : ℕ) ω)| ^ 3
        ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ))
      + ∫ ω, |Y ω| ^ 3 ∂Q ≤ blockThirdConst * ‖w‖ ^ 3 := by
  have hξ := integral_abs_localLog_cube_tiltedMeasure_le hX y hs hp hw
  have hG := integral_abs_cube_matching_localLog_le hX y hs hp hw ha hYm hlaw
  have hc := absMomentConst_nonneg 3
  unfold blockThirdConst
  nlinarith [hξ, hG, pow_nonneg (norm_nonneg w) 3]

theorem sum_third_moment_block_le {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {G : Nat.Primes → Ω' → ℝ} (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re)
    {B : Finset Nat.Primes} (hB : B ⊆ primesBelowSub y) {w : Nat.Primes → ℂ}
    (hw : ∀ p ∈ B, ‖w p‖ ≤ 1 / 5) (ha : ∀ p ∈ B, ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 5)
    (hGm : ∀ p, Measurable (G p))
    (hGlaw : ∀ p ∈ B, Q.map (G p) = gaussianReal
      (∫ ω, localLog (w p) (X (p : ℕ) ω)
        ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ))
      (matchingVar
        (∫ ω, localLog (w p) (X (p : ℕ) ω)
          ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ))
        (∫ ω, localLog (w p) (X (p : ℕ) ω) * localLog (w p) (X (p : ℕ) ω)
          ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ)))) :
    (∑ p ∈ B, ((∫ ω, |localLog (w p) (X (p : ℕ) ω)| ^ 3
          ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ))
        + ∫ ω, |G p ω| ^ 3 ∂Q))
      ≤ blockThirdConst * ∑ p ∈ B, ‖w p‖ ^ 3 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p hp =>
    third_moment_add_matching_le hX y hs (hB hp) (hw p hp) (ha p hp) (hGm p) (hGlaw p hp)

noncomputable def blockMean (X : ℕ → Ω → ℂ) (μ : Measure Ω) (y : ℕ) (s : ℂ)
    (w : Nat.Primes → ℂ) (B : Finset Nat.Primes) : ℝ :=
  ∑ p ∈ B, ∫ ω, localLog (w p) (X (p : ℕ) ω)
    ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ)

noncomputable def blockMatchedVar (X : ℕ → Ω → ℂ) (μ : Measure Ω) (y : ℕ) (s : ℂ)
    (w : Nat.Primes → ℂ) (B : Finset Nat.Primes) : ℝ≥0 :=
  ∑ p ∈ B, matchingVar
    (∫ ω, localLog (w p) (X (p : ℕ) ω)
      ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ))
    (∫ ω, localLog (w p) (X (p : ℕ) ω) * localLog (w p) (X (p : ℕ) ω)
      ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ))

theorem coe_blockMatchedVar (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re)
    {B : Finset Nat.Primes} (hB : B ⊆ primesBelowSub y) {w : Nat.Primes → ℂ}
    (hw : ∀ p ∈ B, ‖w p‖ ≤ 1 / 5) :
    ((blockMatchedVar X μ y s w B : ℝ≥0) : ℝ)
      = ∑ p ∈ B, ((∫ ω, localLog (w p) (X (p : ℕ) ω) ^ 2
            ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ))
          - (∫ ω, localLog (w p) (X (p : ℕ) ω)
            ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ)) ^ 2) := by
  have hprob := hX.isProbabilityMeasure_tiltedMeasure y hs
  rw [blockMatchedVar, NNReal.coe_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [coe_matchingVar (sq_integral_localLog_le_integral_mul_self hX y hs (hB hq) (hw q hq))]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (pow_two _).symm)

theorem blockMatchedVar_pos (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re)
    {B : Finset Nat.Primes} (hB : B ⊆ primesBelowSub y) {w : Nat.Primes → ℂ}
    (hw : ∀ p ∈ B, ‖w p‖ ≤ 1 / 100) (ha : ∀ p ∈ B, ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 5)
    (hne : ∃ p ∈ B, w p ≠ 0) :
    0 < blockMatchedVar X μ y s w B := by
  have hprob := hX.isProbabilityMeasure_tiltedMeasure y hs
  have hw5 : ∀ p ∈ B, ‖w p‖ ≤ 1 / 5 := fun p hp => le_trans (hw p hp) (by norm_num)
  have hcoe := coe_blockMatchedVar hX y hs hB hw5
  set Pt := tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ with hPt
  
  have hbv := abs_sub_le_iff.1 (abs_blockVar_sub_le hX y hs hB hw5 ha)
  have herr : ∑ p ∈ B, (20 * ‖w p‖ ^ 3
        + 5 / 2 * (‖w p‖ ^ 2 * ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2))
      ≤ ∑ p ∈ B, 3 / 10 * ‖w p‖ ^ 2 := by
    refine Finset.sum_le_sum fun q hq => ?_
    have h1 : ‖w q‖ ^ 3 ≤ 1 / 100 * ‖w q‖ ^ 2 := by
      nlinarith [norm_nonneg (w q), sq_nonneg ‖w q‖, hw q hq]
    have h2 : ‖((q : ℕ) : ℂ) ^ (-s)‖ ^ 2 ≤ 1 / 25 := by
      nlinarith [norm_nonneg (((q : ℕ) : ℂ) ^ (-s)), ha q hq]
    have h3 : ‖w q‖ ^ 2 * ‖((q : ℕ) : ℂ) ^ (-s)‖ ^ 2 ≤ ‖w q‖ ^ 2 * (1 / 25) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    linarith
  
  have hpos : 0 < ∑ p ∈ B, ‖w p‖ ^ 2 := by
    obtain ⟨q, hqB, hq0⟩ := hne
    refine Finset.sum_pos' (fun r _ => sq_nonneg _) ⟨q, hqB, ?_⟩
    have : ‖w q‖ ≠ 0 := norm_ne_zero_iff.2 hq0
    positivity
  have hhalf : ∑ p ∈ B, ‖w p‖ ^ 2 / 2 = (1 / 2) * ∑ p ∈ B, ‖w p‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  have h310 : ∑ p ∈ B, 3 / 10 * ‖w p‖ ^ 2 = (3 / 10) * ∑ p ∈ B, ‖w p‖ ^ 2 :=
    (Finset.mul_sum _ _ _).symm
  rw [← NNReal.coe_pos, hcoe]
  rw [hhalf] at hbv
  rw [h310] at herr
  linarith [hbv.2, herr, hpos]

noncomputable def primesIcoSub (y₀ y₁ : ℕ) : Finset Nat.Primes :=
  (primesIco y₀ y₁).subtype Nat.Prime

@[simp]
lemma mem_primesIcoSub {y₀ y₁ : ℕ} {p : Nat.Primes} :
    p ∈ primesIcoSub y₀ y₁ ↔ y₀ ≤ (p : ℕ) ∧ (p : ℕ) < y₁ := by
  constructor
  · intro h
    have h' := mem_primesIco.1 (Finset.mem_subtype.1 h)
    exact ⟨h'.2.1, h'.2.2⟩
  · intro h
    exact Finset.mem_subtype.2 (mem_primesIco.2 ⟨p.2, h.1, h.2⟩)

lemma sum_primesIcoSub {M : Type*} [AddCommMonoid M] (y₀ y₁ : ℕ) (F : ℕ → M) :
    ∑ p ∈ primesIcoSub y₀ y₁, F (p : ℕ) = ∑ p ∈ primesIco y₀ y₁, F p :=
  Finset.sum_subtype_of_mem F fun _ hp => prime_of_mem_primesIco hp

lemma primesIcoSub_subset_primesBelowSub {y₀ y₁ y : ℕ} (h : y₁ ≤ y) :
    primesIcoSub y₀ y₁ ⊆ primesBelowSub y := by
  intro p hp
  rw [mem_primesIcoSub] at hp
  rw [mem_primesBelowSub, Nat.mem_primesBelow]
  exact ⟨lt_of_lt_of_le hp.2 h, p.2⟩

noncomputable def harperBlock (X : ℝ) : Finset Nat.Primes :=
  primesIcoSub (⌊X ^ (Real.exp 1)⁻¹⌋₊ + 1) (⌊X⌋₊ + 1)

lemma harperBlock_subset (X : ℝ) : harperBlock X ⊆ primesBelowSub (⌊X⌋₊ + 1) :=
  primesIcoSub_subset_primesBelowSub le_rfl

lemma lt_of_mem_harperBlock {X : ℝ} {p : Nat.Primes} (hp : p ∈ harperBlock X) :
    X ^ (Real.exp 1)⁻¹ < (p : ℝ) := by
  rw [harperBlock, mem_primesIcoSub] at hp
  refine lt_of_lt_of_le (Nat.lt_floor_add_one _) ?_
  exact_mod_cast hp.1

lemma le_of_mem_harperBlock {X : ℝ} (hX : 0 ≤ X) {p : Nat.Primes} (hp : p ∈ harperBlock X) :
    (p : ℝ) ≤ X := by
  rw [harperBlock, mem_primesIcoSub] at hp
  have : (p : ℕ) ≤ ⌊X⌋₊ := by omega
  exact le_trans (by exact_mod_cast this) (Nat.floor_le hX)

lemma mem_harperBlock {X : ℝ} (hX : 0 ≤ X) {p : Nat.Primes} :
    p ∈ harperBlock X ↔ X ^ (Real.exp 1)⁻¹ < (p : ℝ) ∧ (p : ℝ) ≤ X := by
  rw [harperBlock, mem_primesIcoSub]
  have h0 : (0 : ℝ) ≤ X ^ (Real.exp 1)⁻¹ := Real.rpow_nonneg hX _
  constructor
  · rintro ⟨h1, h2⟩
    have ha : ⌊X ^ (Real.exp 1)⁻¹⌋₊ < (p : ℕ) := by omega
    have hb : (p : ℕ) ≤ ⌊X⌋₊ := by omega
    exact ⟨(Nat.floor_lt h0).1 ha, (Nat.le_floor_iff hX).1 hb⟩
  · rintro ⟨h1, h2⟩
    have ha : ⌊X ^ (Real.exp 1)⁻¹⌋₊ < (p : ℕ) := (Nat.floor_lt h0).2 h1
    have hb : (p : ℕ) ≤ ⌊X⌋₊ := (Nat.le_floor_iff hX).2 h2
    exact ⟨by omega, by omega⟩

noncomputable def blockScale (θ : ℝ) (j : ℕ) : ℝ := Real.exp (Real.exp ((j : ℝ) + θ))

lemma blockScale_pos (θ : ℝ) (j : ℕ) : 0 < blockScale θ j := Real.exp_pos _

lemma blockScale_mono (θ : ℝ) : Monotone (blockScale θ) := fun i j h => by
  refine Real.exp_le_exp.2 (Real.exp_le_exp.2 ?_)
  have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast h
  linarith

@[simp]
lemma log_blockScale (θ : ℝ) (j : ℕ) : Real.log (blockScale θ j) = Real.exp ((j : ℝ) + θ) :=
  Real.log_exp _

lemma blockScale_rpow_inv_exp_one (θ : ℝ) (j : ℕ) :
    blockScale θ (j + 1) ^ (Real.exp 1)⁻¹ = blockScale θ j := by
  rw [blockScale, blockScale, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    ← Real.exp_neg, ← Real.exp_add]
  congr 2
  push_cast
  ring

lemma blockScale_rpow_exp_one (θ : ℝ) (j : ℕ) :
    blockScale θ j ^ Real.exp 1 = blockScale θ (j + 1) := by
  rw [blockScale, blockScale, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 2
  push_cast
  rw [← Real.exp_add]
  congr 1
  ring

noncomputable def primeBlockSub (θ : ℝ) (j : ℕ) : Finset Nat.Primes :=
  harperBlock (blockScale θ (j + 1))

@[simp]
lemma mem_primeBlockSub {θ : ℝ} {j : ℕ} {p : Nat.Primes} :
    p ∈ primeBlockSub θ j ↔ blockScale θ j < (p : ℝ) ∧ (p : ℝ) ≤ blockScale θ (j + 1) := by
  rw [primeBlockSub, mem_harperBlock (blockScale_pos θ (j + 1)).le,
    blockScale_rpow_inv_exp_one]

lemma disjoint_primeBlockSub {θ : ℝ} {i j : ℕ} (h : i < j) :
    Disjoint (primeBlockSub θ i) (primeBlockSub θ j) := by
  refine Finset.disjoint_left.2 fun p hp hp' => ?_
  rw [mem_primeBlockSub] at hp hp'
  have hle : blockScale θ (i + 1) ≤ blockScale θ j := (blockScale_mono θ) (by omega)
  linarith [hp.2, hp'.1]

lemma pos_and_le_rpow_inv_exp_one {c x : ℝ} (hc : 0 < c) (h : c ^ Real.exp 1 ≤ x) :
    0 < x ∧ c ≤ x ^ (Real.exp 1)⁻¹ := by
  have hcpos : (0 : ℝ) < c ^ Real.exp 1 := Real.rpow_pos_of_pos hc _
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le hcpos h
  refine ⟨hx0, ?_⟩
  have hmono := Real.rpow_le_rpow hcpos.le h (le_of_lt (by positivity : (0:ℝ) < (Real.exp 1)⁻¹))
  rwa [← Real.rpow_mul hc.le, mul_inv_cancel₀ (Real.exp_pos 1).ne', Real.rpow_one] at hmono

lemma norm_le_of_mem_harperBlock {X σ K : ℝ} (hK : 0 < K)
    (hσ : |σ| * Real.log X ≤ 1) (hX : (Real.exp 2 / K ^ 2) ^ Real.exp 1 ≤ X)
    {p : Nat.Primes} (hp : p ∈ harperBlock X) {u : ℂ}
    (hu : ‖u‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) :
    ‖u‖ ≤ K := by
  obtain ⟨hX0, hthr⟩ := pos_and_le_rpow_inv_exp_one (by positivity) hX
  have hplow : X ^ (Real.exp 1)⁻¹ < ((p : ℕ) : ℝ) := lt_of_mem_harperBlock hp
  have hpthr : Real.exp 2 / K ^ 2 < ((p : ℕ) : ℝ) := lt_of_le_of_lt hthr hplow
  have hp1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by
    have h2 : 1 ≤ (p : ℕ) := p.2.one_lt.le
    exact_mod_cast h2
  have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
  have hbnd := (rpow_neg_one_sub_two_mul_bounds hp1 (le_of_mem_harperBlock hX0.le hp) hσ).2
  have hsq : ‖u‖ ^ 2 ≤ Real.exp 2 * (1 / ((p : ℕ) : ℝ)) := by rw [hu]; exact hbnd
  have hdiv : Real.exp 2 * (1 / ((p : ℕ) : ℝ)) ≤ K ^ 2 := by
    rw [mul_one_div, div_le_iff₀ hp0]
    rw [div_lt_iff₀ (by positivity)] at hpthr
    nlinarith [hpthr]
  nlinarith [norm_nonneg u, hsq, hdiv, hK]

lemma norm_le_of_mem_harperBlock_of_le {X σ K η : ℝ} (hK : 0 < K)
    (hσ : |σ| * Real.log X ≤ η) (hX : (Real.exp (2 * η) / K ^ 2) ^ Real.exp 1 ≤ X)
    {p : Nat.Primes} (hp : p ∈ harperBlock X) {u : ℂ}
    (hu : ‖u‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) :
    ‖u‖ ≤ K := by
  obtain ⟨hX0, hthr⟩ := pos_and_le_rpow_inv_exp_one (by positivity) hX
  have hplow : X ^ (Real.exp 1)⁻¹ < ((p : ℕ) : ℝ) := lt_of_mem_harperBlock hp
  have hpthr : Real.exp (2 * η) / K ^ 2 < ((p : ℕ) : ℝ) := lt_of_le_of_lt hthr hplow
  have hp1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by
    have h2 : 1 ≤ (p : ℕ) := p.2.one_lt.le
    exact_mod_cast h2
  have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
  have hbnd := (rpow_neg_one_sub_two_mul_bounds_of_le hp1
    (le_of_mem_harperBlock hX0.le hp) hσ).2
  have hsq : ‖u‖ ^ 2 ≤ Real.exp (2 * η) * (1 / ((p : ℕ) : ℝ)) := by rw [hu]; exact hbnd
  have hdiv : Real.exp (2 * η) * (1 / ((p : ℕ) : ℝ)) ≤ K ^ 2 := by
    rw [mul_one_div, div_le_iff₀ hp0]
    rw [div_lt_iff₀ (by positivity)] at hpthr
    nlinarith [hpthr]
  nlinarith [norm_nonneg u, hsq, hdiv, hK]

theorem sum_norm_sq_harperBlock_bounds (X σ : ℝ) (w : Nat.Primes → ℂ)
    (hX : Real.exp (Real.exp 1) ≤ X) (hσ : |σ| * Real.log X ≤ 1)
    (hnorm : ∀ p ∈ harperBlock X, ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) :
      Real.exp (-2) * (1 - 60 / Real.log X) ≤ ∑ p ∈ harperBlock X, ‖w p‖ ^ 2
      ∧ ∑ p ∈ harperBlock X, ‖w p‖ ^ 2 ≤ Real.exp 2 * (1 + 60 / Real.log X) := by
  have hrw : ∑ p ∈ harperBlock X, ‖w p‖ ^ 2
      = ∑ p ∈ {p ∈ Finset.Ioc ⌊X ^ (Real.exp 1)⁻¹⌋₊ ⌊X⌋₊ | Nat.Prime p},
          (p : ℝ) ^ (-1 - 2 * σ) := by
    rw [Finset.sum_congr rfl hnorm, harperBlock,
      sum_primesIcoSub _ _ fun q => (q : ℝ) ^ (-1 - 2 * σ),
      filter_prime_Ioc_eq_primesIco]
  rw [hrw]
  exact sum_prime_block_rpow_bounds X σ hX hσ

theorem sum_norm_sq_harperBlock_bounds_of_le (X σ η : ℝ) (w : Nat.Primes → ℂ)
    (hX : Real.exp (Real.exp 1) ≤ X) (hσ0 : 0 ≤ σ) (hσ : |σ| * Real.log X ≤ η)
    (hnorm : ∀ p ∈ harperBlock X, ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) :
      Real.exp (-(2 * η)) * (1 - 60 / Real.log X) ≤ ∑ p ∈ harperBlock X, ‖w p‖ ^ 2
      ∧ ∑ p ∈ harperBlock X, ‖w p‖ ^ 2 ≤ 1 + 60 / Real.log X := by
  have hrw : ∑ p ∈ harperBlock X, ‖w p‖ ^ 2
      = ∑ p ∈ {p ∈ Finset.Ioc ⌊X ^ (Real.exp 1)⁻¹⌋₊ ⌊X⌋₊ | Nat.Prime p},
          (p : ℝ) ^ (-1 - 2 * σ) := by
    rw [Finset.sum_congr rfl hnorm, harperBlock,
      sum_primesIcoSub _ _ fun q => (q : ℝ) ^ (-1 - 2 * σ),
      filter_prime_Ioc_eq_primesIco]
  rw [hrw]
  exact ⟨(sum_prime_block_rpow_bounds_of_le X σ η hX hσ).1,
    sum_prime_block_rpow_le_of_nonneg X σ hX hσ0⟩

theorem harperBlock_nonempty {x : ℝ} (hx : (2 : ℝ) ^ Real.exp 1 ≤ x) :
    (harperBlock x).Nonempty := by
  obtain ⟨hx0, h2⟩ := pos_and_le_rpow_inv_exp_one (by norm_num) hx
  set t := x ^ (Real.exp 1)⁻¹ with ht
  have ht0 : (0 : ℝ) < t := by linarith
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  
  have hpow : t ^ (Real.exp 1) = x := by
    rw [ht, ← Real.rpow_mul hx0.le, inv_mul_cancel₀ (Real.exp_pos 1).ne', Real.rpow_one]
  have hsq : t ^ (2 : ℝ) = t * t := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have hxt : 2 * t ≤ x :=
    calc 2 * t ≤ t * t := by nlinarith
      _ = t ^ (2 : ℝ) := hsq.symm
      _ ≤ t ^ (Real.exp 1) := Real.rpow_le_rpow_of_exponent_le ht1 he
      _ = x := hpow
  
  have hfl : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht1)
  obtain ⟨q, hq, hq1, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊t⌋₊ (by omega)
  refine ⟨⟨q, hq⟩, ?_⟩
  apply (mem_primesIcoSub (p := ⟨q, hq⟩)).2
  have hup : 2 * ⌊t⌋₊ ≤ ⌊x⌋₊ := by
    refine Nat.le_floor ?_
    have hle := Nat.floor_le ht0.le
    push_cast
    linarith
  refine ⟨?_, ?_⟩
  · change ⌊t⌋₊ + 1 ≤ q
    omega
  · change q < ⌊x⌋₊ + 1
    omega

lemma norm_sq_prime_cpow_neg (p : Nat.Primes) {s : ℂ} {σ : ℝ} (hres : s.re = 1 / 2 + σ) :
    ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) := by
  have hp0 : (0 : ℝ) ≤ ((p : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [Complex.norm_natCast_cpow_of_pos p.2.pos, Complex.neg_re, hres,
    ← Real.rpow_natCast (((p : ℕ) : ℝ) ^ (-(1 / 2 + σ))) 2, ← Real.rpow_mul hp0]
  congr 1
  push_cast
  ring

lemma norm_le_of_mem_primeBlockSub {θ σ : ℝ} {j : ℕ}
    (hσ : |σ| * Real.log (blockScale θ (j + 1)) ≤ 1)
    {p : Nat.Primes} (hp : p ∈ primeBlockSub θ j) {u : ℂ}
    (hu : ‖u‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) :
    ‖u‖ ≤ Real.exp 1 / √(blockScale θ j) := by
  have hb : (0 : ℝ) < blockScale θ j := blockScale_pos θ j
  have hs : (0 : ℝ) < √(blockScale θ j) := Real.sqrt_pos.2 hb
  refine norm_le_of_mem_harperBlock (by positivity) hσ ?_ hp hu
  have hsq : (Real.exp 1 / √(blockScale θ j)) ^ 2 = Real.exp 2 / blockScale θ j := by
    rw [div_pow, Real.sq_sqrt hb.le, ← Real.exp_nat_mul]
    norm_num
  rw [hsq, div_div_eq_mul_div, mul_comm, mul_div_assoc, div_self (Real.exp_pos 2).ne', mul_one,
    blockScale_rpow_exp_one]

lemma norm_le_of_mem_primeBlockSub_of_le {θ σ η : ℝ} {j : ℕ}
    (hσ : |σ| * Real.log (blockScale θ (j + 1)) ≤ η)
    {p : Nat.Primes} (hp : p ∈ primeBlockSub θ j) {u : ℂ}
    (hu : ‖u‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) :
    ‖u‖ ≤ Real.exp η / √(blockScale θ j) := by
  have hb : (0 : ℝ) < blockScale θ j := blockScale_pos θ j
  have hs : (0 : ℝ) < √(blockScale θ j) := Real.sqrt_pos.2 hb
  refine norm_le_of_mem_harperBlock_of_le (by positivity) hσ ?_ hp hu
  have hsq : (Real.exp η / √(blockScale θ j)) ^ 2 = Real.exp (2 * η) / blockScale θ j := by
    rw [div_pow, Real.sq_sqrt hb.le, ← Real.exp_nat_mul]
    norm_num
  rw [hsq, div_div_eq_mul_div, mul_comm, mul_div_assoc,
    div_self (Real.exp_pos (2 * η)).ne', mul_one, blockScale_rpow_exp_one]

theorem blockMatchedVar_two_sided (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re)
    {B : Finset Nat.Primes} (hB : B ⊆ primesBelowSub y) {w : Nat.Primes → ℂ} {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 5)
    (hw : ∀ p ∈ B, ‖w p‖ ≤ κ) (ha : ∀ p ∈ B, ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ κ) :
    (1 - (40 * κ + 5 * κ ^ 2)) * (∑ p ∈ B, ‖w p‖ ^ 2)
        ≤ 2 * ((blockMatchedVar X μ y s w B : ℝ≥0) : ℝ)
      ∧ 2 * ((blockMatchedVar X μ y s w B : ℝ≥0) : ℝ)
        ≤ (1 + (40 * κ + 5 * κ ^ 2)) * (∑ p ∈ B, ‖w p‖ ^ 2) := by
  have hw5 : ∀ p ∈ B, ‖w p‖ ≤ 1 / 5 := fun p hp => le_trans (hw p hp) hκ
  have ha5 : ∀ p ∈ B, ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 5 := fun p hp => le_trans (ha p hp) hκ
  have hcoe := coe_blockMatchedVar hX y hs hB hw5
  have hbv := abs_sub_le_iff.1 (abs_blockVar_sub_le hX y hs hB hw5 ha5)
  
  have herr : ∑ p ∈ B, (20 * ‖w p‖ ^ 3
        + 5 / 2 * (‖w p‖ ^ 2 * ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2))
      ≤ (20 * κ + 5 / 2 * κ ^ 2) * ∑ p ∈ B, ‖w p‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have h1 : ‖w q‖ ^ 3 ≤ κ * ‖w q‖ ^ 2 := by
      nlinarith [norm_nonneg (w q), sq_nonneg ‖w q‖, hw q hq]
    have h2 : ‖((q : ℕ) : ℂ) ^ (-s)‖ ^ 2 ≤ κ ^ 2 := by
      nlinarith [norm_nonneg (((q : ℕ) : ℂ) ^ (-s)), ha q hq]
    have h3 : ‖w q‖ ^ 2 * ‖((q : ℕ) : ℂ) ^ (-s)‖ ^ 2 ≤ ‖w q‖ ^ 2 * κ ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    nlinarith [h1, h3, sq_nonneg ‖w q‖]
  have hhalf : ∑ p ∈ B, ‖w p‖ ^ 2 / 2 = (1 / 2) * ∑ p ∈ B, ‖w p‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [hhalf] at hbv
  rw [hcoe]
  constructor <;> linarith [hbv.1, hbv.2, herr]

noncomputable def blockWeightSize (θ : ℝ) (j : ℕ) : ℝ := Real.exp 1 / √(blockScale θ j)

lemma blockWeightSize_pos (θ : ℝ) (j : ℕ) : 0 < blockWeightSize θ j := by
  have := Real.sqrt_pos.2 (blockScale_pos θ j)
  unfold blockWeightSize
  positivity

lemma blockWeightSize_le {θ : ℝ} {j : ℕ} (hjθ : (3 : ℝ) ≤ (j : ℝ) + θ) :
    blockWeightSize θ j ≤ 1 / 1000 := by
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hb : (0 : ℝ) < blockScale θ j := blockScale_pos θ j
  have hpow : ∀ n : ℕ, Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    intro n; rw [← Real.exp_nat_mul]; ring_nf
  
  have he3 : (19 : ℝ) ≤ Real.exp 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, hpow 3]
    calc (19 : ℝ) ≤ (2.7 : ℝ) ^ (3 : ℕ) := by norm_num
      _ ≤ Real.exp 1 ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) he.le 3
  have he16 : (1000000 : ℝ) ≤ Real.exp 14 := by
    rw [show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num, hpow 14]
    calc (1000000 : ℝ) ≤ (2.7 : ℝ) ^ (14 : ℕ) := by norm_num
      _ ≤ Real.exp 1 ^ (14 : ℕ) := pow_le_pow_left₀ (by norm_num) he.le 14
  have hlog : Real.log (1000000 * Real.exp 2) ≤ Real.exp 3 := by
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero 2), Real.log_exp]
    have h1 : Real.log 1000000 ≤ 14 := (Real.log_le_iff_le_exp (by norm_num)).2 he16
    linarith
  have hkey : 1000000 * Real.exp 2 ≤ blockScale θ j := by
    rw [blockScale]
    refine le_trans ((Real.log_le_iff_le_exp (by positivity)).1 hlog) ?_
    exact Real.exp_le_exp.2 (Real.exp_le_exp.2 hjθ)
  
  have hsq : (1000 * Real.exp 1) ^ 2 ≤ blockScale θ j := by
    have hv : (1000 * Real.exp 1) ^ 2 = 1000000 * Real.exp 2 := by
      rw [mul_pow, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, hpow 2]; norm_num
    rw [hv]; exact hkey
  have hs : 1000 * Real.exp 1 ≤ √(blockScale θ j) := by
    calc 1000 * Real.exp 1 = √((1000 * Real.exp 1) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ √(blockScale θ j) := Real.sqrt_le_sqrt hsq
  unfold blockWeightSize
  rw [div_le_iff₀ (Real.sqrt_pos.2 hb)]
  linarith

lemma blockWeightSize_le_millionth {θ : ℝ} {j : ℕ} (hjθ : (4 : ℝ) ≤ (j : ℝ) + θ) :
    blockWeightSize θ j ≤ 1 / 1000000 := by
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hb : (0 : ℝ) < blockScale θ j := blockScale_pos θ j
  have hpow : ∀ n : ℕ, Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    intro n; rw [← Real.exp_nat_mul]; ring_nf
  have he14 : (1000000 : ℝ) ≤ Real.exp 14 := by
    rw [show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num, hpow 14]
    calc (1000000 : ℝ) ≤ (2.7 : ℝ) ^ (14 : ℕ) := by norm_num
      _ ≤ Real.exp 1 ^ (14 : ℕ) := pow_le_pow_left₀ (by norm_num) he.le 14
  have he4 : (30 : ℝ) ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, hpow 4]
    calc (30 : ℝ) ≤ (2.7 : ℝ) ^ (4 : ℕ) := by norm_num
      _ ≤ Real.exp 1 ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) he.le 4
  
  have hlog : Real.log (1000000000000 * Real.exp 2) ≤ Real.exp ((j : ℝ) + θ) := by
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero 2), Real.log_exp]
    have h28 : Real.log 1000000000000 ≤ 28 := by
      refine (Real.log_le_iff_le_exp (by norm_num)).2 ?_
      have hsplit : Real.exp 14 * Real.exp 14 = Real.exp 28 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [he14, hsplit, Real.exp_pos (14 : ℝ)]
    have hmono : Real.exp 4 ≤ Real.exp ((j : ℝ) + θ) := Real.exp_le_exp.2 hjθ
    linarith
  have hkey : 1000000000000 * Real.exp 2 ≤ blockScale θ j := by
    rw [blockScale]
    exact (Real.log_le_iff_le_exp (by positivity)).1 hlog
  have hsq : (1000000 * Real.exp 1) ^ 2 ≤ blockScale θ j := by
    have hv : (1000000 * Real.exp 1) ^ 2 = 1000000000000 * Real.exp 2 := by
      rw [mul_pow, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, hpow 2]; norm_num
    rw [hv]; exact hkey
  have hs : 1000000 * Real.exp 1 ≤ √(blockScale θ j) := by
    calc 1000000 * Real.exp 1 = √((1000000 * Real.exp 1) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ √(blockScale θ j) := Real.sqrt_le_sqrt hsq
  unfold blockWeightSize
  rw [div_le_iff₀ (Real.sqrt_pos.2 hb)]
  linarith

lemma four_le_log_blockScale {θ : ℝ} {j : ℕ} (hjθ : (3 : ℝ) ≤ (j : ℝ) + θ) :
    (4 : ℝ) ≤ Real.log (blockScale θ (j + 1)) := by
  rw [log_blockScale]
  have hle : (4 : ℝ) ≤ (j : ℝ) + 1 + θ := by linarith
  calc (4 : ℝ) ≤ (j : ℝ) + 1 + θ := hle
    _ ≤ Real.exp ((j : ℝ) + 1 + θ) := by linarith [Real.add_one_le_exp ((j : ℝ) + 1 + θ)]
    _ = Real.exp (((j + 1 : ℕ) : ℝ) + θ) := by push_cast; ring_nf

lemma re_pos_of_block {θ σ : ℝ} {j : ℕ} {s : ℂ} (hjθ : (3 : ℝ) ≤ (j : ℝ) + θ)
    (hres : s.re = 1 / 2 + σ) (hσ : |σ| * Real.log (blockScale θ (j + 1)) ≤ 1) :
    0 < s.re := by
  have habs : |σ| ≤ 1 / 4 := by
    nlinarith [abs_nonneg σ, hσ, four_le_log_blockScale hjθ]
  rw [hres]; linarith [neg_abs_le σ]

lemma re_pos_of_block_of_le {θ σ η : ℝ} {j : ℕ} {s : ℂ}
    (hres : s.re = 1 / 2 + σ) (hsc : 14 + 2 * η ≤ Real.exp ((j : ℝ) + θ))
    (hσ : |σ| * Real.log (blockScale θ (j + 1)) ≤ η) :
    0 < s.re := by
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hE0 : (0 : ℝ) < Real.exp ((j : ℝ) + θ) := Real.exp_pos _
  have hL : Real.log (blockScale θ (j + 1)) = Real.exp 1 * Real.exp ((j : ℝ) + θ) := by
    rw [log_blockScale, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hLge : (37.8 : ℝ) + 5.4 * η ≤ Real.log (blockScale θ (j + 1)) := by
    rw [hL]
    calc (37.8 : ℝ) + 5.4 * η = 2.7 * (14 + 2 * η) := by ring
      _ ≤ 2.7 * Real.exp ((j : ℝ) + θ) := by linarith
      _ ≤ Real.exp 1 * Real.exp ((j : ℝ) + θ) := mul_le_mul_of_nonneg_right he.le hE0.le
  have hL0 : (0 : ℝ) < Real.log (blockScale θ (j + 1)) := by rw [hL]; positivity
  have hη0 : (0 : ℝ) ≤ η := le_trans (mul_nonneg (abs_nonneg σ) hL0.le) hσ
  have hkey : |σ| * (37.8 + 5.4 * η) ≤ η :=
    le_trans (mul_le_mul_of_nonneg_left hLge (abs_nonneg σ)) hσ
  have habs : |σ| ≤ 2 / 5 := by nlinarith [abs_nonneg σ, hη0, hkey]
  rw [hres]; linarith [neg_abs_le σ]

lemma blockWeightSize_le_of_le {θ η : ℝ} {j : ℕ}
    (hsc : 14 + 2 * η ≤ Real.exp ((j : ℝ) + θ)) :
    Real.exp η / √(blockScale θ j) ≤ 1 / 1000 := by
  have hb0 : (0 : ℝ) < blockScale θ j := blockScale_pos θ j
  have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h14 : (1000000 : ℝ) ≤ Real.exp 14 := by
    simpa using le_exp_natCast_of_le_pow (c := 2.718) (k := 14)
      (by norm_num) he1.le (by norm_num)
  have hprod : (1000 * Real.exp η) ^ 2 ≤ blockScale θ j := by
    have hsq : (1000 * Real.exp η) ^ 2 = 1000000 * Real.exp (2 * η) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      norm_num
    rw [hsq, blockScale]
    calc (1000000 : ℝ) * Real.exp (2 * η)
        ≤ Real.exp 14 * Real.exp (2 * η) := mul_le_mul_of_nonneg_right h14 (Real.exp_pos _).le
      _ = Real.exp (14 + 2 * η) := by rw [← Real.exp_add]
      _ ≤ Real.exp (Real.exp ((j : ℝ) + θ)) := Real.exp_le_exp.2 hsc
  have hle : 1000 * Real.exp η ≤ √(blockScale θ j) :=
    (Real.le_sqrt (by positivity) hb0.le).2 hprod
  rw [div_le_div_iff₀ (Real.sqrt_pos.2 hb0) (by norm_num)]
  linarith

lemma scale_cond_of_le {θ η E : ℝ} {j : ℕ} (hηE : η ≤ E) (hθ : 14 + 2 * E ≤ Real.exp θ) :
    14 + 2 * η ≤ Real.exp ((j : ℝ) + θ) := by
  have hjθ : Real.exp θ ≤ Real.exp ((j : ℝ) + θ) :=
    Real.exp_le_exp.2 (by linarith [Nat.cast_nonneg (α := ℝ) j])
  linarith

theorem blockMatchedVar_bounds (hX : IsSteinhausPrimeValues X μ)
      (θ σ : ℝ) (j : ℕ) (s : ℂ) (w : Nat.Primes → ℂ)
      (hjθ : (3 : ℝ) ≤ (j : ℝ) + θ) (hres : s.re = 1 / 2 + σ)
      (hσ : |σ| * Real.log (blockScale θ (j + 1)) ≤ 1)
      (hwn : ∀ p ∈ primeBlockSub θ j, ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) :
      (1 - (40 * blockWeightSize θ j + 5 * blockWeightSize θ j ^ 2))
            * (Real.exp (-2) * (1 - 60 / Real.log (blockScale θ (j + 1))))
          ≤ 2 * ((blockMatchedVar X μ (⌊blockScale θ (j + 1)⌋₊ + 1) s w
              (primeBlockSub θ j) : ℝ≥0) : ℝ)
        ∧ 2 * ((blockMatchedVar X μ (⌊blockScale θ (j + 1)⌋₊ + 1) s w
              (primeBlockSub θ j) : ℝ≥0) : ℝ)
          ≤ (1 + (40 * blockWeightSize θ j + 5 * blockWeightSize θ j ^ 2))
            * (Real.exp 2 * (1 + 60 / Real.log (blockScale θ (j + 1)))) := by
  set κ := blockWeightSize θ j with hκdef
  have hκ0 : (0 : ℝ) < κ := blockWeightSize_pos θ j
  have hκ4 : κ ≤ 1 / 1000 := blockWeightSize_le hjθ
  have hκ5 : κ ≤ 1 / 5 := by linarith
  
  have hw : ∀ p ∈ primeBlockSub θ j, ‖w p‖ ≤ κ := fun p hp =>
    norm_le_of_mem_primeBlockSub hσ hp (hwn p hp)
  have ha : ∀ p ∈ primeBlockSub θ j, ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ κ := fun p hp =>
    norm_le_of_mem_primeBlockSub hσ hp (norm_sq_prime_cpow_neg p hres)
  
  have hsre : 0 < s.re := re_pos_of_block hjθ hres hσ
  
  obtain ⟨hlo, hhi⟩ := blockMatchedVar_two_sided hX (⌊blockScale θ (j + 1)⌋₊ + 1) hsre
    (harperBlock_subset _) hκ0.le hκ5 hw ha
  
  have hbig : Real.exp (Real.exp 1) ≤ blockScale θ (j + 1) := by
    rw [blockScale]
    refine Real.exp_le_exp.2 (Real.exp_le_exp.2 ?_)
    push_cast
    linarith [Real.exp_one_lt_d9]
  obtain ⟨hSlo, hShi⟩ := sum_norm_sq_harperBlock_bounds (blockScale θ (j + 1)) σ w hbig hσ hwn
  have hfac0 : (0 : ℝ) ≤ 1 - (40 * κ + 5 * κ ^ 2) := by nlinarith
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left hSlo hfac0) hlo
  · refine le_trans hhi (mul_le_mul_of_nonneg_left hShi (by nlinarith))

lemma var_bracket_of_bounds {κ Lx V η : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 1000)
    (hL : (7000 : ℝ) ≤ Lx)
    (hlo : (1 - (40 * κ + 5 * κ ^ 2)) * (Real.exp (-(2 * η)) * (1 - 60 / Lx)) ≤ 2 * V)
    (hhi : 2 * V ≤ (1 + (40 * κ + 5 * κ ^ 2)) * (1 + 60 / Lx)) :
    Real.exp (-(2 * η)) / 2 ≤ 2 * V ∧ 2 * V ≤ 9 := by
  have hL0 : (0 : ℝ) < Lx := by linarith
  have hd0 : (0 : ℝ) ≤ 60 / Lx := by positivity
  have hd : (60 : ℝ) / Lx ≤ 0.0086 := by rw [div_le_iff₀ hL0]; linarith
  have hfac1 : (0.959 : ℝ) ≤ 1 - (40 * κ + 5 * κ ^ 2) := by nlinarith
  have hfac1u : 1 + (40 * κ + 5 * κ ^ 2) ≤ 1.041 := by nlinarith
  have hem0 : (0 : ℝ) < Real.exp (-(2 * η)) := Real.exp_pos _
  refine ⟨?_, ?_⟩
  · have h1 : (0.9914 : ℝ) ≤ 1 - 60 / Lx := by linarith
    have hinner : (0.9914 : ℝ) * Real.exp (-(2 * η))
        ≤ Real.exp (-(2 * η)) * (1 - 60 / Lx) := by nlinarith [hem0, h1]
    have hlow2 : (0.959 : ℝ) * (0.9914 * Real.exp (-(2 * η)))
        ≤ (1 - (40 * κ + 5 * κ ^ 2)) * (Real.exp (-(2 * η)) * (1 - 60 / Lx)) :=
      mul_le_mul hfac1 hinner (by positivity) (by linarith)
    linarith
  · have h1u : (1 : ℝ) + 60 / Lx ≤ 1.0086 := by linarith
    have hmul : (1 + (40 * κ + 5 * κ ^ 2)) * (1 + 60 / Lx) ≤ 1.041 * 1.0086 :=
      mul_le_mul hfac1u h1u (by linarith) (by norm_num)
    linarith

theorem blockMatchedVar_bounds_of_le (hX : IsSteinhausPrimeValues X μ)
    {θ σ η κ : ℝ} {j : ℕ} {s : ℂ} {w : Nat.Primes → ℂ}
    (hjθ : (3 : ℝ) ≤ (j : ℝ) + θ) (hres : s.re = 1 / 2 + σ)
    (hσ0 : 0 ≤ σ) (hsc : 14 + 2 * η ≤ Real.exp ((j : ℝ) + θ))
    (hσ : |σ| * Real.log (blockScale θ (j + 1)) ≤ η)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 1000)
    (hw : ∀ p ∈ primeBlockSub θ j, ‖w p‖ ≤ κ)
    (ha : ∀ p ∈ primeBlockSub θ j, ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ κ)
    (hwn : ∀ p ∈ primeBlockSub θ j, ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) :
    (1 - (40 * κ + 5 * κ ^ 2))
          * (Real.exp (-(2 * η)) * (1 - 60 / Real.log (blockScale θ (j + 1))))
        ≤ 2 * ((blockMatchedVar X μ (⌊blockScale θ (j + 1)⌋₊ + 1) s w
            (primeBlockSub θ j) : ℝ≥0) : ℝ)
      ∧ 2 * ((blockMatchedVar X μ (⌊blockScale θ (j + 1)⌋₊ + 1) s w
            (primeBlockSub θ j) : ℝ≥0) : ℝ)
        ≤ (1 + (40 * κ + 5 * κ ^ 2)) * (1 + 60 / Real.log (blockScale θ (j + 1))) := by
  have hsre : 0 < s.re := re_pos_of_block_of_le hres hsc hσ
  obtain ⟨hlo, hhi⟩ := blockMatchedVar_two_sided hX (⌊blockScale θ (j + 1)⌋₊ + 1) hsre
    (harperBlock_subset _) hκ0 (by linarith) hw ha
  have hbig : Real.exp (Real.exp 1) ≤ blockScale θ (j + 1) := by
    rw [blockScale]
    refine Real.exp_le_exp.2 (Real.exp_le_exp.2 ?_)
    push_cast
    linarith [Real.exp_one_lt_d9]
  obtain ⟨hSlo, hShi⟩ :=
    sum_norm_sq_harperBlock_bounds_of_le (blockScale θ (j + 1)) σ η w hbig hσ0 hσ hwn
  have hfac0 : (0 : ℝ) ≤ 1 - (40 * κ + 5 * κ ^ 2) := by nlinarith
  exact ⟨le_trans (mul_le_mul_of_nonneg_left hSlo hfac0) hlo,
    le_trans hhi (mul_le_mul_of_nonneg_left hShi (by nlinarith))⟩

theorem blockMatchedVar_concrete_of_le (hX : IsSteinhausPrimeValues X μ)
    (θ σ η : ℝ) (j : ℕ) (s : ℂ) (w : Nat.Primes → ℂ)
    (hjθ : (8 : ℝ) ≤ (j : ℝ) + θ) (hres : s.re = 1 / 2 + σ)
    (hσ0 : 0 ≤ σ) (hsc : 14 + 2 * η ≤ Real.exp ((j : ℝ) + θ))
    (hσ : |σ| * Real.log (blockScale θ (j + 1)) ≤ η)
    (hwn : ∀ p ∈ primeBlockSub θ j, ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) :
    Real.exp (-(2 * η)) / 2 ≤ 2 * ((blockMatchedVar X μ (⌊blockScale θ (j + 1)⌋₊ + 1) s w
        (primeBlockSub θ j) : ℝ≥0) : ℝ)
      ∧ 2 * ((blockMatchedVar X μ (⌊blockScale θ (j + 1)⌋₊ + 1) s w
        (primeBlockSub θ j) : ℝ≥0) : ℝ) ≤ 9 := by
  have hj3 : (3 : ℝ) ≤ (j : ℝ) + θ := by linarith
  have hb0 : (0 : ℝ) < blockScale θ j := blockScale_pos θ j
  have hκ0 : (0 : ℝ) ≤ Real.exp η / √(blockScale θ j) := by
    have := Real.sqrt_pos.2 hb0
    positivity
  have hκ : Real.exp η / √(blockScale θ j) ≤ 1 / 1000 := blockWeightSize_le_of_le hsc
  have hw : ∀ p ∈ primeBlockSub θ j, ‖w p‖ ≤ Real.exp η / √(blockScale θ j) := fun p hp =>
    norm_le_of_mem_primeBlockSub_of_le hσ hp (hwn p hp)
  have ha : ∀ p ∈ primeBlockSub θ j,
      ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ Real.exp η / √(blockScale θ j) := fun p hp =>
    norm_le_of_mem_primeBlockSub_of_le hσ hp (norm_sq_prime_cpow_neg p hres)
  obtain ⟨hlo, hhi⟩ := blockMatchedVar_bounds_of_le hX hj3 hres hσ0 hsc hσ hκ0 hκ hw ha hwn
  
  have hL : (7000 : ℝ) ≤ Real.log (blockScale θ (j + 1)) := by
    rw [log_blockScale]
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (7000 : ℝ) ≤ (2.7 : ℝ) ^ (9 : ℕ) := by norm_num
      _ ≤ Real.exp 1 ^ (9 : ℕ) := pow_le_pow_left₀ (by norm_num) he.le 9
      _ = Real.exp ((9 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (((j + 1 : ℕ) : ℝ) + θ) := Real.exp_le_exp.2 (by push_cast; linarith)
  exact var_bracket_of_bounds hκ0 hκ hL hlo hhi

theorem le_toReal_measure_Ioc_blockGaussian_of_thr (hX : IsSteinhausPrimeValues X μ)
    {θ σ η : ℝ} {j : ℕ} {s : ℂ} {w : Nat.Primes → ℂ} {A Bb h M τ : ℝ}
    (hjθ : (5 : ℝ) ≤ (j : ℝ) + θ) (hres : s.re = 1 / 2 + σ)
    (hsc : 14 + 2 * η ≤ Real.exp ((j : ℝ) + θ))
    (hσ : |σ| * Real.log (blockScale θ (j + 1)) ≤ η)
    (hwn : ∀ p ∈ primeBlockSub θ j, ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))
    (hh : 0 ≤ h) (hA : 0 < A) (hB : 0 < Bb)
    (hV₁ : 1 / A ≤ 2 * ((blockMatchedVar X μ (⌊blockScale θ (j + 1)⌋₊ + 1) s w
      (primeBlockSub θ j) : ℝ≥0) : ℝ))
    (hV₂ : 2 * ((blockMatchedVar X μ (⌊blockScale θ (j + 1)⌋₊ + 1) s w
      (primeBlockSub θ j) : ℝ≥0) : ℝ) ≤ Bb)
    (hthr : A * (M + |blockMean X μ (⌊blockScale θ (j + 1)⌋₊ + 1) s w (primeBlockSub θ j)| + h) ^ 2
        + Real.log (Real.pi * Bb) / 2
      ≤ τ * Real.log (blockScale θ (j + 1))) :
    ∀ c, |c| ≤ M → h * blockScale θ (j + 1) ^ (-τ)
      ≤ (gaussianReal (blockMean X μ (⌊blockScale θ (j + 1)⌋₊ + 1) s w (primeBlockSub θ j))
          (blockMatchedVar X μ (⌊blockScale θ (j + 1)⌋₊ + 1) s w (primeBlockSub θ j))
          (Set.Ioc c (c + h))).toReal := by
  have hsre : 0 < s.re := re_pos_of_block_of_le hres hsc hσ
  have hκ' : Real.exp η / √(blockScale θ j) ≤ 1 / 1000 := blockWeightSize_le_of_le hsc
  
  have hw100 : ∀ p ∈ primeBlockSub θ j, ‖w p‖ ≤ 1 / 100 := fun p hp =>
    le_trans (norm_le_of_mem_primeBlockSub_of_le hσ hp (hwn p hp)) (by linarith)
  have ha5 : ∀ p ∈ primeBlockSub θ j, ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 5 := fun p hp =>
    le_trans (norm_le_of_mem_primeBlockSub_of_le hσ hp (norm_sq_prime_cpow_neg p hres))
      (by linarith)
  
  have hne : (primeBlockSub θ j).Nonempty := by
    refine harperBlock_nonempty ?_
    have h2e : (2 : ℝ) ^ Real.exp 1 ≤ Real.exp 2 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine Real.exp_le_exp.2 ?_
      nlinarith [Real.log_two_lt_d9, Real.exp_one_lt_d9,
        Real.log_pos (by norm_num : (1 : ℝ) < 2), Real.exp_pos (1 : ℝ)]
    refine le_trans h2e ?_
    rw [blockScale]
    refine Real.exp_le_exp.2 ?_
    calc (2 : ℝ) ≤ (j : ℝ) + 1 + θ := by linarith
      _ ≤ Real.exp ((j : ℝ) + 1 + θ) := by linarith [Real.add_one_le_exp ((j : ℝ) + 1 + θ)]
      _ = Real.exp (((j + 1 : ℕ) : ℝ) + θ) := by push_cast; ring_nf
  have hne' : ∃ p ∈ primeBlockSub θ j, w p ≠ 0 := by
    obtain ⟨r, hr⟩ := hne
    refine ⟨r, hr, ?_⟩
    have hpos : (0 : ℝ) < ((r : ℕ) : ℝ) ^ (-1 - 2 * σ) :=
      Real.rpow_pos_of_pos (by exact_mod_cast r.2.pos) _
    have hnz : ‖w r‖ ^ 2 ≠ 0 := by rw [hwn r hr]; exact hpos.ne'
    intro h0
    rw [h0, norm_zero] at hnz
    norm_num at hnz
  have hv : blockMatchedVar X μ (⌊blockScale θ (j + 1)⌋₊ + 1) s w (primeBlockSub θ j) ≠ 0 :=
    (blockMatchedVar_pos hX _ hsre (harperBlock_subset _) hw100 ha5 hne').ne'
  have hx1 : (1 : ℝ) ≤ blockScale θ (j + 1) := by
    rw [blockScale]; exact Real.one_le_exp (Real.exp_pos _).le
  intro c hc
  exact le_toReal_measure_Ioc_gaussianReal_of_thr hv hh hA hB hV₁ hV₂ hx1 hc hthr

theorem blockMatchedVar_concrete (hX : IsSteinhausPrimeValues X μ)
    (θ σ : ℝ) (j : ℕ) (s : ℂ) (w : Nat.Primes → ℂ)
    (hjθ : (8 : ℝ) ≤ (j : ℝ) + θ) (hres : s.re = 1 / 2 + σ)
    (hσ : |σ| * Real.log (blockScale θ (j + 1)) ≤ 1)
    (hwn : ∀ p ∈ primeBlockSub θ j, ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) :
    1 / 8 ≤ 2 * ((blockMatchedVar X μ (⌊blockScale θ (j + 1)⌋₊ + 1) s w
        (primeBlockSub θ j) : ℝ≥0) : ℝ)
      ∧ 2 * ((blockMatchedVar X μ (⌊blockScale θ (j + 1)⌋₊ + 1) s w
        (primeBlockSub θ j) : ℝ≥0) : ℝ) ≤ 9 := by
  have hj3 : (3 : ℝ) ≤ (j : ℝ) + θ := by linarith
  obtain ⟨hlo, hhi⟩ := blockMatchedVar_bounds hX θ σ j s w hj3 hres hσ hwn
  have hκ := blockWeightSize_le hj3
  have hκ0 := blockWeightSize_pos θ j
  
  have hfac1 : (0.959 : ℝ) ≤ 1 - (40 * blockWeightSize θ j + 5 * blockWeightSize θ j ^ 2) := by
    nlinarith
  have hfac1' : 1 - (40 * blockWeightSize θ j + 5 * blockWeightSize θ j ^ 2) ≤ 1 := by nlinarith
  have hfac1u : 1 + (40 * blockWeightSize θ j + 5 * blockWeightSize θ j ^ 2) ≤ 1.041 := by
    nlinarith
  
  have hL : (7000 : ℝ) ≤ Real.log (blockScale θ (j + 1)) := by
    rw [log_blockScale]
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (7000 : ℝ) ≤ (2.7 : ℝ) ^ (9 : ℕ) := by norm_num
      _ ≤ Real.exp 1 ^ (9 : ℕ) := pow_le_pow_left₀ (by norm_num) he.le 9
      _ = Real.exp ((9 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (((j + 1 : ℕ) : ℝ) + θ) := Real.exp_le_exp.2 (by push_cast; linarith)
  have hLpos : (0 : ℝ) < Real.log (blockScale θ (j + 1)) := by linarith
  have hdiv0 : (0 : ℝ) ≤ 60 / Real.log (blockScale θ (j + 1)) := by positivity
  have hdiv : (60 : ℝ) / Real.log (blockScale θ (j + 1)) ≤ 0.0086 := by
    rw [div_le_iff₀ hLpos]; linarith
  have hfac2 : (0.9914 : ℝ) ≤ 1 - 60 / Real.log (blockScale θ (j + 1)) := by linarith
  have hfac2u : 1 + 60 / Real.log (blockScale θ (j + 1)) ≤ 1.0086 := by linarith
  
  have he2 : Real.exp 2 ≤ 7.39 := by
    have hrw : Real.exp 2 = Real.exp 1 ^ (2 : ℕ) := by rw [← Real.exp_nat_mul]; ring_nf
    rw [hrw]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 : ℝ)]
  have hem2 : (0.135 : ℝ) ≤ Real.exp (-2) := by
    have hpos := Real.exp_pos (2 : ℝ)
    have hrw : Real.exp (-2) = 1 / Real.exp 2 := by rw [Real.exp_neg, one_div]
    rw [hrw, le_div_iff₀ hpos]; linarith
  constructor
  · have hA : (0.135 : ℝ) * 0.9914
        ≤ Real.exp (-2) * (1 - 60 / Real.log (blockScale θ (j + 1))) :=
      mul_le_mul hem2 hfac2 (by norm_num) (Real.exp_pos _).le
    have hB : (0.959 : ℝ) * (0.135 * 0.9914)
        ≤ (1 - (40 * blockWeightSize θ j + 5 * blockWeightSize θ j ^ 2))
          * (Real.exp (-2) * (1 - 60 / Real.log (blockScale θ (j + 1)))) :=
      mul_le_mul hfac1 hA (by norm_num) (by linarith)
    nlinarith [hlo, hB]
  · have hA : Real.exp 2 * (1 + 60 / Real.log (blockScale θ (j + 1)))
        ≤ (7.39 : ℝ) * 1.0086 :=
      mul_le_mul he2 hfac2u (by linarith) (by norm_num)
    have hB : (1 + (40 * blockWeightSize θ j + 5 * blockWeightSize θ j ^ 2))
          * (Real.exp 2 * (1 + 60 / Real.log (blockScale θ (j + 1))))
        ≤ (1.041 : ℝ) * (7.39 * 1.0086) :=
      mul_le_mul hfac1u hA (by positivity) (by norm_num)
    nlinarith [hhi, hB]

lemma hthr_of_fourteen_le {θ : ℝ} {j : ℕ} (hjθ : (14 : ℝ) ≤ (j : ℝ) + θ) :
    (8 : ℝ) / 20 * 2 * √(Real.log (blockScale θ (j + 1))) + 8 * 2 ^ 2
        + Real.log (Real.pi * 9) / 2
      ≤ (9 - 8) / 1600 * Real.log (blockScale θ (j + 1)) := by
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  
  have hL : (2890000 : ℝ) ≤ Real.log (blockScale θ (j + 1)) := by
    rw [log_blockScale]
    calc (2890000 : ℝ) ≤ (2.7 : ℝ) ^ (15 : ℕ) := by norm_num
      _ ≤ Real.exp 1 ^ (15 : ℕ) := pow_le_pow_left₀ (by norm_num) he.le 15
      _ = Real.exp ((15 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (((j + 1 : ℕ) : ℝ) + θ) := Real.exp_le_exp.2 (by push_cast; linarith)
  have hL0 : (0 : ℝ) ≤ Real.log (blockScale θ (j + 1)) := by linarith
  have hsq : √(Real.log (blockScale θ (j + 1))) ^ 2 = Real.log (blockScale θ (j + 1)) :=
    Real.sq_sqrt hL0
  have ht : (1700 : ℝ) ≤ √(Real.log (blockScale θ (j + 1))) := by
    calc (1700 : ℝ) = √((1700 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ √(Real.log (blockScale θ (j + 1))) := by
          refine Real.sqrt_le_sqrt ?_
          rw [show ((1700 : ℝ)) ^ 2 = 2890000 by norm_num]
          exact hL
  
  have hpi : Real.log (Real.pi * 9) ≤ 4 := by
    have h29 : Real.pi * 9 ≤ 36 := by nlinarith [Real.pi_le_four]
    have he4 : (36 : ℝ) ≤ Real.exp 4 := by
      simpa using le_exp_natCast_of_le_pow (c := 2.7) (k := 4)
        (by norm_num) he.le (by norm_num)
    exact (Real.log_le_iff_le_exp (by positivity)).2 (le_trans h29 he4)
  nlinarith [ht, hsq, hpi]

lemma log_pi_nine_le : Real.log (Real.pi * 9) ≤ 4 := by
  have h29 : Real.pi * 9 ≤ 36 := by nlinarith [Real.pi_le_four]
  have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he4 : (36 : ℝ) ≤ Real.exp 4 := by
    simpa using le_exp_natCast_of_le_pow (c := 2.7) (k := 4)
      (by norm_num) he1.le (by norm_num)
  exact (Real.log_le_iff_le_exp (by positivity)).2 (le_trans h29 he4)

lemma hthr₂_of_fourteen_le {θ : ℝ} {j : ℕ} (hjθ : (14 : ℝ) ≤ (j : ℝ) + θ) :
    2 * 9 * (1 / 32 : ℝ) * 3 * √(Real.log (blockScale θ (j + 1))) + 9 * 3 ^ 2
        + Real.log (Real.pi * 9) / 2
      ≤ (1 / 100 - 9 * (1 / 32 : ℝ) ^ 2) * Real.log (blockScale θ (j + 1)) := by
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hL : (2890000 : ℝ) ≤ Real.log (blockScale θ (j + 1)) := by
    rw [log_blockScale]
    calc (2890000 : ℝ) ≤ (2.7 : ℝ) ^ (15 : ℕ) := by norm_num
      _ ≤ Real.exp 1 ^ (15 : ℕ) := pow_le_pow_left₀ (by norm_num) he.le 15
      _ = Real.exp ((15 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (((j + 1 : ℕ) : ℝ) + θ) := Real.exp_le_exp.2 (by push_cast; linarith)
  have hL0 : (0 : ℝ) ≤ Real.log (blockScale θ (j + 1)) := by linarith
  have hsq : √(Real.log (blockScale θ (j + 1))) ^ 2 = Real.log (blockScale θ (j + 1)) :=
    Real.sq_sqrt hL0
  have ht : (1700 : ℝ) ≤ √(Real.log (blockScale θ (j + 1))) := by
    calc (1700 : ℝ) = √((1700 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ √(Real.log (blockScale θ (j + 1))) := by
          refine Real.sqrt_le_sqrt ?_
          rw [show ((1700 : ℝ)) ^ 2 = 2890000 by norm_num]
          exact hL
  have hpi : Real.log (Real.pi * 9) ≤ 4 := log_pi_nine_le
  nlinarith [ht, hsq, hpi,
    mul_nonneg (by linarith : (0 : ℝ) ≤ √(Real.log (blockScale θ (j + 1))) - 1700)
      (by linarith : (0 : ℝ) ≤ √(Real.log (blockScale θ (j + 1))) + 48)]

lemma sq_succ_le_exp (j : ℕ) : (1 + (j : ℝ)) ^ 2 ≤ 4 * Real.exp (1 + (j : ℝ)) := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have ht0 : (0 : ℝ) ≤ (1 + (j : ℝ)) / 2 := by linarith
  have ht : (1 + (j : ℝ)) / 2 ≤ Real.exp ((1 + (j : ℝ)) / 2) := by
    linarith [Real.add_one_le_exp ((1 + (j : ℝ)) / 2)]
  have hee : Real.exp ((1 + (j : ℝ)) / 2) ^ 2 = Real.exp (1 + (j : ℝ)) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hp := pow_le_pow_left₀ ht0 ht 2
  rw [hee] at hp
  nlinarith

lemma thr_direct_aux {A S τ θ : ℝ} {j : ℕ} (hA : 1 ≤ A) (hS : (7 : ℝ) ≤ S)
    (hθ : 5 * A * S ^ 2 ≤ τ * Real.exp θ) :
    A * (S * (1 + (j : ℝ))) ^ 2 + Real.log (Real.pi * 9) / 2
      ≤ τ * Real.log (blockScale θ (j + 1)) := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hE0 : (0 : ℝ) < Real.exp (1 + (j : ℝ)) := Real.exp_pos _
  have hE1 : (1 : ℝ) ≤ Real.exp (1 + (j : ℝ)) := Real.one_le_exp (by linarith)
  have hS2 : (49 : ℝ) ≤ S ^ 2 := by nlinarith
  have hAS : (2 : ℝ) ≤ A * S ^ 2 := by nlinarith
  have hAS0 : (0 : ℝ) ≤ A * S ^ 2 := by linarith
  have hlogb : Real.log (blockScale θ (j + 1)) = Real.exp (1 + (j : ℝ)) * Real.exp θ := by
    rw [log_blockScale, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hlogb]
  have hstep : A * (S * (1 + (j : ℝ))) ^ 2 ≤ A * S ^ 2 * (4 * Real.exp (1 + (j : ℝ))) := by
    have hre : A * (S * (1 + (j : ℝ))) ^ 2 = A * S ^ 2 * (1 + (j : ℝ)) ^ 2 := by ring
    rw [hre]
    exact mul_le_mul_of_nonneg_left (sq_succ_le_exp j) hAS0
  have hlog2 : Real.log (Real.pi * 9) / 2 ≤ 2 * Real.exp (1 + (j : ℝ)) := by
    linarith [log_pi_nine_le]
  have hfive : A * S ^ 2 * (4 * Real.exp (1 + (j : ℝ))) + 2 * Real.exp (1 + (j : ℝ))
      ≤ 5 * A * S ^ 2 * Real.exp (1 + (j : ℝ)) := by
    nlinarith [hE0, hAS]
  have hlast : 5 * A * S ^ 2 * Real.exp (1 + (j : ℝ))
      ≤ τ * Real.exp θ * Real.exp (1 + (j : ℝ)) := mul_le_mul_of_nonneg_right hθ hE0.le
  nlinarith [hstep, hlog2, hfive, hlast]

lemma thr_direct_of_offset {θ a Bs h A τ : ℝ} {j : ℕ}
    (hA : 1 ≤ A) (ha : 0 ≤ a) (hB : 0 < Bs) (hh : 0 ≤ h)
    (hθ : 5 * A * (a + Bs + Real.exp 2 + h) ^ 2 ≤ τ * Real.exp θ) :
    A * (a + Bs * j + Real.exp 2 + h) ^ 2 + Real.log (Real.pi * 9) / 2
      ≤ τ * Real.log (blockScale θ (j + 1)) := by
  have he2 : (7 : ℝ) ≤ Real.exp 2 := by
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 ^ (2 : ℕ) := by rw [← Real.exp_nat_mul]; ring_nf
    rw [h2]; nlinarith
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hS7 : (7 : ℝ) ≤ a + Bs + Real.exp 2 + h := by linarith
  have hA0 : (0 : ℝ) < A := by linarith
  have hprod : Bs * (j : ℝ) ≤ (a + Bs + Real.exp 2 + h) * (j : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hj0
  have hlin : a + Bs * j + Real.exp 2 + h ≤ (a + Bs + Real.exp 2 + h) * (1 + (j : ℝ)) := by
    have hre : (a + Bs + Real.exp 2 + h) * (1 + (j : ℝ))
        = (a + Bs + Real.exp 2 + h) + (a + Bs + Real.exp 2 + h) * (j : ℝ) := by ring
    rw [hre]
    linarith
  have hlin0 : (0 : ℝ) ≤ a + Bs * j + Real.exp 2 + h := by
    have := mul_nonneg hB.le hj0
    linarith
  have hsq : (a + Bs * j + Real.exp 2 + h) ^ 2
      ≤ ((a + Bs + Real.exp 2 + h) * (1 + (j : ℝ))) ^ 2 := pow_le_pow_left₀ hlin0 hlin 2
  have haux := thr_direct_aux (S := a + Bs + Real.exp 2 + h) (j := j) hA hS7 hθ
  have hmono : A * (a + Bs * j + Real.exp 2 + h) ^ 2
      ≤ A * ((a + Bs + Real.exp 2 + h) * (1 + (j : ℝ))) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hA0.le
  linarith

theorem exists_thr_direct (A a Bs h τ : ℝ) (hA : 1 ≤ A) (ha : 0 ≤ a) (hB : 0 < Bs) (hh : 0 ≤ h)
    (hτ : 0 < τ) :
    ∃ θ₀ : ℝ, ∀ (θ : ℝ) (j : ℕ), θ₀ ≤ θ →
      A * (a + Bs * j + Real.exp 2 + h) ^ 2 + Real.log (Real.pi * 9) / 2
        ≤ τ * Real.log (blockScale θ (j + 1)) := by
  have hA0 : (0 : ℝ) < A := by linarith
  have hSpos : (0 : ℝ) < a + Bs + Real.exp 2 + h := by
    have := Real.exp_pos (2 : ℝ)
    linarith
  have hq : (0 : ℝ) < 5 * A * (a + Bs + Real.exp 2 + h) ^ 2 / τ := by positivity
  refine ⟨Real.log (5 * A * (a + Bs + Real.exp 2 + h) ^ 2 / τ), fun θ j hθ => ?_⟩
  refine thr_direct_of_offset hA ha hB hh ?_
  have hexp : 5 * A * (a + Bs + Real.exp 2 + h) ^ 2 / τ ≤ Real.exp θ := by
    rw [← Real.exp_log hq]
    exact Real.exp_le_exp.2 hθ
  rw [div_le_iff₀ hτ] at hexp
  rw [mul_comm τ (Real.exp θ)]
  exact hexp

noncomputable def blockCutoff (θ : ℝ) (n : ℕ) : ℕ := ⌊blockScale θ (n + 1)⌋₊ + 1

lemma primesBelowSub_mono {y y' : ℕ} (h : y ≤ y') : primesBelowSub y ⊆ primesBelowSub y' := by
  intro p hp
  rw [mem_primesBelowSub, Nat.mem_primesBelow] at hp ⊢
  exact ⟨lt_of_lt_of_le hp.1 h, hp.2⟩

lemma blockCutoff_mono (θ : ℝ) : Monotone (blockCutoff θ) := fun i j h => by
  rw [blockCutoff, blockCutoff]
  exact Nat.succ_le_succ (Nat.floor_le_floor (blockScale_mono θ (by omega)))

lemma pairwise_disjoint_primeBlockSub (θ : ℝ) :
    Pairwise fun k l => Disjoint (primeBlockSub θ k) (primeBlockSub θ l) := by
  intro k l hkl
  rcases lt_or_gt_of_ne hkl with h | h
  · exact disjoint_primeBlockSub h
  · exact (disjoint_primeBlockSub h).symm

lemma primeBlockSub_subset_primesBelowSub (θ : ℝ) {m n : ℕ} (h : m ≤ n) :
    primeBlockSub θ m ⊆ primesBelowSub (blockCutoff θ n) :=
  primesIcoSub_subset_primesBelowSub
    (Nat.succ_le_succ (Nat.floor_mono (blockScale_mono θ (by omega))))

lemma primeBlockSub_subset_primesBelowSub_of_le {θ : ℝ} {n m y : ℕ} (hm : m ≤ n)
    (hy : blockCutoff θ n ≤ y) : primeBlockSub θ m ⊆ primesBelowSub y :=
  fun _ hp => primesBelowSub_mono hy (primeBlockSub_subset_primesBelowSub θ hm hp)

theorem iIndepFun_blockSum_tiltedMeasure (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) (θ : ℝ) (w : Nat.Primes → ℂ) :
    iIndepFun (fun m ω => ∑ p ∈ primeBlockSub θ m, localLog (w p) (X (p : ℕ) ω))
      (tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ) :=
  iIndepFun_finsetSum_of_pairwiseDisjoint
    (fun p => (measurable_localLog (w p)).comp (hX.measurable (p : ℕ) p.2))
    (hX.iIndepFun_localLog_tiltedMeasure y hs w) (pairwise_disjoint_primeBlockSub θ)

noncomputable def primeMean (X : ℕ → Ω → ℂ) (μ : Measure Ω) (y : ℕ) (s : ℂ)
    (w : Nat.Primes → ℂ) (p : Nat.Primes) : ℝ :=
  ∫ ω, localLog (w p) (X (p : ℕ) ω)
    ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ)

noncomputable def primeMoment₂ (X : ℕ → Ω → ℂ) (μ : Measure Ω) (y : ℕ) (s : ℂ)
    (w : Nat.Primes → ℂ) (p : Nat.Primes) : ℝ :=
  max (∫ ω, localLog (w p) (X (p : ℕ) ω) * localLog (w p) (X (p : ℕ) ω)
        ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ))
    (primeMean X μ y s w p ^ 2)

lemma sq_primeMean_le (X : ℕ → Ω → ℂ) (μ : Measure Ω) (y : ℕ) (s : ℂ)
    (w : Nat.Primes → ℂ) (p : Nat.Primes) :
    primeMean X μ y s w p ^ 2 ≤ primeMoment₂ X μ y s w p := le_max_right _ _

lemma primeMoment₂_eq_of_le (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re)
    {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : Nat.Primes → ℂ} (hw : ‖w p‖ ≤ 1 / 5) :
    primeMoment₂ X μ y s w p
      = ∫ ω, localLog (w p) (X (p : ℕ) ω) * localLog (w p) (X (p : ℕ) ω)
          ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ) :=
  max_eq_left (sq_integral_localLog_le_integral_mul_self hX y hs hp hw)

lemma blockMatchedVar_eq_sum (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re)
    {B : Finset Nat.Primes} (hB : B ⊆ primesBelowSub y) {w : Nat.Primes → ℂ}
    (hw : ∀ p ∈ B, ‖w p‖ ≤ 1 / 5) :
    blockMatchedVar X μ y s w B
      = ∑ p ∈ B, matchingVar (primeMean X μ y s w p) (primeMoment₂ X μ y s w p) := by
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [primeMoment₂_eq_of_le hX y hs (hB hp) (hw p hp)]
  rfl

lemma integral_comp_tiltedMeasure_congr_cutoff (hX : IsSteinhausPrimeValues X μ) {s : ℂ}
    (hs : 0 < s.re) {y y' : ℕ} {p : Nat.Primes} (hp : p ∈ primesBelowSub y)
    (hp' : p ∈ primesBelowSub y') {g : ℂ → ℝ} (hg : Measurable g) :
    (∫ ω, g (X (p : ℕ) ω)
        ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ))
      = ∫ ω, g (X (p : ℕ) ω)
          ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y' s μ) := by
  rw [integral_comp_tiltedMeasure hX y hs hp hg, integral_comp_tiltedMeasure hX y' hs hp' hg]

lemma blockMean_congr_cutoff (hX : IsSteinhausPrimeValues X μ) {s : ℂ} (hs : 0 < s.re)
    {y y' : ℕ} {B : Finset Nat.Primes} (hB : B ⊆ primesBelowSub y)
    (hB' : B ⊆ primesBelowSub y') (w : Nat.Primes → ℂ) :
    blockMean X μ y s w B = blockMean X μ y' s w B :=
  Finset.sum_congr rfl fun p hp =>
    integral_comp_tiltedMeasure_congr_cutoff hX hs (hB hp) (hB' hp) (measurable_localLog (w p))

lemma blockMatchedVar_congr_cutoff (hX : IsSteinhausPrimeValues X μ) {s : ℂ} (hs : 0 < s.re)
    {y y' : ℕ} {B : Finset Nat.Primes} (hB : B ⊆ primesBelowSub y)
    (hB' : B ⊆ primesBelowSub y') (w : Nat.Primes → ℂ) :
    blockMatchedVar X μ y s w B = blockMatchedVar X μ y' s w B := by
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [integral_comp_tiltedMeasure_congr_cutoff hX hs (hB hp) (hB' hp)
      (measurable_localLog (w p)),
    integral_comp_tiltedMeasure_congr_cutoff (g := fun z => localLog (w p) z * localLog (w p) z)
      hX hs (hB hp) (hB' hp) ((measurable_localLog (w p)).mul (measurable_localLog (w p)))]

noncomputable def blockIndex (θ : ℝ) (n m : ℕ) : Finset (Nat.Primes ⊕ ℕ) :=
  if m ≤ n then (primeBlockSub θ m).map ⟨Sum.inl, Sum.inl_injective⟩ else {Sum.inr m}

@[simp]
lemma mem_blockIndex_inl {θ : ℝ} {n m : ℕ} {p : Nat.Primes} :
    Sum.inl p ∈ blockIndex θ n m ↔ m ≤ n ∧ p ∈ primeBlockSub θ m := by
  rw [blockIndex]
  by_cases hm : m ≤ n <;> simp [hm]

@[simp]
lemma mem_blockIndex_inr {θ : ℝ} {n m k : ℕ} :
    Sum.inr k ∈ blockIndex θ n m ↔ ¬ m ≤ n ∧ k = m := by
  rw [blockIndex]
  by_cases hm : m ≤ n <;> simp [hm]

lemma pairwise_disjoint_blockIndex (θ : ℝ) (n : ℕ) :
    Pairwise fun k l => Disjoint (blockIndex θ n k) (blockIndex θ n l) := by
  intro k l hkl
  refine Finset.disjoint_left.2 ?_
  rintro (q | j) hik hil
  · rw [mem_blockIndex_inl] at hik hil
    exact Finset.disjoint_left.1 (pairwise_disjoint_primeBlockSub θ hkl) hik.2 hil.2
  · rw [mem_blockIndex_inr] at hik hil
    exact hkl (hik.2.symm.trans hil.2)

noncomputable def blockGaussMean (X : ℕ → Ω → ℂ) (μ : Measure Ω) (θ : ℝ) (n : ℕ) (s : ℂ)
    (w : Nat.Primes → ℂ) (m : ℕ) : ℝ :=
  if m ≤ n then blockMean X μ (blockCutoff θ n) s w (primeBlockSub θ m) else 0

noncomputable def blockGaussVar (X : ℕ → Ω → ℂ) (μ : Measure Ω) (θ : ℝ) (n : ℕ) (s : ℂ)
    (w : Nat.Primes → ℂ) (m : ℕ) : ℝ≥0 :=
  if m ≤ n then blockMatchedVar X μ (blockCutoff θ n) s w (primeBlockSub θ m) else 1

@[simp]
lemma blockGaussMean_of_le {X : ℕ → Ω → ℂ} {μ : Measure Ω} {θ : ℝ} {n : ℕ} {s : ℂ}
    {w : Nat.Primes → ℂ} {m : ℕ} (hm : m ≤ n) :
    blockGaussMean X μ θ n s w m = blockMean X μ (blockCutoff θ n) s w (primeBlockSub θ m) :=
  if_pos hm

@[simp]
lemma blockGaussVar_of_le {X : ℕ → Ω → ℂ} {μ : Measure Ω} {θ : ℝ} {n : ℕ} {s : ℂ}
    {w : Nat.Primes → ℂ} {m : ℕ} (hm : m ≤ n) :
    blockGaussVar X μ θ n s w m
      = blockMatchedVar X μ (blockCutoff θ n) s w (primeBlockSub θ m) :=
  if_pos hm

lemma blockMean_blockCutoff_eq (hX : IsSteinhausPrimeValues X μ) {s : ℂ} (hs : 0 < s.re)
    {θ : ℝ} {n j : ℕ} (hj : j ≤ n) (w : Nat.Primes → ℂ) :
    blockMean X μ (blockCutoff θ n) s w (primeBlockSub θ j)
      = blockMean X μ (blockCutoff θ j) s w (primeBlockSub θ j) :=
  blockMean_congr_cutoff hX hs (primeBlockSub_subset_primesBelowSub θ hj)
    (primeBlockSub_subset_primesBelowSub θ le_rfl) w

lemma blockMatchedVar_blockCutoff_eq (hX : IsSteinhausPrimeValues X μ) {s : ℂ} (hs : 0 < s.re)
    {θ : ℝ} {n j : ℕ} (hj : j ≤ n) (w : Nat.Primes → ℂ) :
    blockMatchedVar X μ (blockCutoff θ n) s w (primeBlockSub θ j)
      = blockMatchedVar X μ (blockCutoff θ j) s w (primeBlockSub θ j) :=
  blockMatchedVar_congr_cutoff hX hs (primeBlockSub_subset_primesBelowSub θ hj)
    (primeBlockSub_subset_primesBelowSub θ le_rfl) w

theorem blockGaussVar_bounds (hX : IsSteinhausPrimeValues X μ) {θ σ : ℝ} {n : ℕ} {s : ℂ}
    {w : Nat.Primes → ℂ} (hθ : (8 : ℝ) ≤ θ) (hs : 0 < s.re) (hres : s.re = 1 / 2 + σ)
    (hσ : ∀ j, j ≤ n → |σ| * Real.log (blockScale θ (j + 1)) ≤ 1)
    (hwn : ∀ j, j ≤ n → ∀ p ∈ primeBlockSub θ j,
      ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) :
    ∀ m, 1 / 16 ≤ ((blockGaussVar X μ θ n s w m : ℝ≥0) : ℝ)
      ∧ ((blockGaussVar X μ θ n s w m : ℝ≥0) : ℝ) ≤ 9 / 2 := by
  intro m
  by_cases hm : m ≤ n
  · have hmθ : (8 : ℝ) ≤ (m : ℝ) + θ := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    rw [blockGaussVar, if_pos hm, blockMatchedVar_blockCutoff_eq hX hs hm w, blockCutoff]
    obtain ⟨hlo, hhi⟩ :=
      blockMatchedVar_concrete hX θ σ m s w hmθ hres (hσ m hm) (hwn m hm)
    constructor <;> linarith
  · rw [blockGaussVar, if_neg hm]
    norm_num

theorem blockGaussVar_bounds_of_le (hX : IsSteinhausPrimeValues X μ) {θ σ η : ℝ} {n : ℕ} {s : ℂ}
    {w : Nat.Primes → ℂ} (hθ : (8 : ℝ) ≤ θ) (hs : 0 < s.re) (hres : s.re = 1 / 2 + σ)
    (hσ0 : 0 ≤ σ) (hsc : ∀ j : ℕ, 14 + 2 * η ≤ Real.exp ((j : ℝ) + θ))
    (hσ : ∀ j, j ≤ n → |σ| * Real.log (blockScale θ (j + 1)) ≤ η)
    (hwn : ∀ j, j ≤ n → ∀ p ∈ primeBlockSub θ j,
      ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) :
    ∀ m, Real.exp (-(2 * η)) / 4 ≤ ((blockGaussVar X μ θ n s w m : ℝ≥0) : ℝ)
      ∧ ((blockGaussVar X μ θ n s w m : ℝ≥0) : ℝ) ≤ 9 / 2 := by
  have hlog0 : (0 : ℝ) ≤ Real.log (blockScale θ (0 + 1)) := by
    rw [log_blockScale]; positivity
  have hη0 : (0 : ℝ) ≤ η :=
    le_trans (mul_nonneg (abs_nonneg σ) hlog0) (hσ 0 (Nat.zero_le n))
  have he1 : Real.exp (-(2 * η)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  intro m
  by_cases hm : m ≤ n
  · have hmθ : (8 : ℝ) ≤ (m : ℝ) + θ := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    rw [blockGaussVar, if_pos hm, blockMatchedVar_blockCutoff_eq hX hs hm w, blockCutoff]
    obtain ⟨hlo, hhi⟩ :=
      blockMatchedVar_concrete_of_le hX θ σ η m s w hmθ hres hσ0 (hsc m) (hσ m hm) (hwn m hm)
    constructor <;> linarith
  · rw [blockGaussVar, if_neg hm]
    refine ⟨?_, by norm_num⟩
    push_cast
    linarith

noncomputable def blockGaussMeanAt (X : ℕ → Ω → ℂ) (μ : Measure Ω) (θ : ℝ) (y n : ℕ) (s : ℂ)
    (w : Nat.Primes → ℂ) (m : ℕ) : ℝ :=
  if m ≤ n then blockMean X μ y s w (primeBlockSub θ m) else 0

noncomputable def blockGaussVarAt (X : ℕ → Ω → ℂ) (μ : Measure Ω) (θ : ℝ) (y n : ℕ) (s : ℂ)
    (w : Nat.Primes → ℂ) (m : ℕ) : ℝ≥0 :=
  if m ≤ n then blockMatchedVar X μ y s w (primeBlockSub θ m) else 1

@[simp]
lemma blockGaussMeanAt_blockCutoff (X : ℕ → Ω → ℂ) (μ : Measure Ω) (θ : ℝ) (n : ℕ) (s : ℂ)
    (w : Nat.Primes → ℂ) :
    blockGaussMeanAt X μ θ (blockCutoff θ n) n s w = blockGaussMean X μ θ n s w := rfl

@[simp]
lemma blockGaussVarAt_blockCutoff (X : ℕ → Ω → ℂ) (μ : Measure Ω) (θ : ℝ) (n : ℕ) (s : ℂ)
    (w : Nat.Primes → ℂ) :
    blockGaussVarAt X μ θ (blockCutoff θ n) n s w = blockGaussVar X μ θ n s w := rfl

lemma blockGaussMeanAt_eq (hX : IsSteinhausPrimeValues X μ) {s : ℂ} (hs : 0 < s.re) {θ : ℝ}
    {n y : ℕ} (hy : blockCutoff θ n ≤ y) (w : Nat.Primes → ℂ) :
    blockGaussMeanAt X μ θ y n s w = blockGaussMean X μ θ n s w := by
  funext m
  rw [blockGaussMeanAt, blockGaussMean]
  by_cases hm : m ≤ n
  · rw [if_pos hm, if_pos hm]
    exact blockMean_congr_cutoff hX hs (primeBlockSub_subset_primesBelowSub_of_le hm hy)
      (primeBlockSub_subset_primesBelowSub θ hm) w
  · rw [if_neg hm, if_neg hm]

lemma blockGaussVarAt_eq (hX : IsSteinhausPrimeValues X μ) {s : ℂ} (hs : 0 < s.re) {θ : ℝ}
    {n y : ℕ} (hy : blockCutoff θ n ≤ y) (w : Nat.Primes → ℂ) :
    blockGaussVarAt X μ θ y n s w = blockGaussVar X μ θ n s w := by
  funext m
  rw [blockGaussVarAt, blockGaussVar]
  by_cases hm : m ≤ n
  · rw [if_pos hm, if_pos hm]
    exact blockMatchedVar_congr_cutoff hX hs (primeBlockSub_subset_primesBelowSub_of_le hm hy)
      (primeBlockSub_subset_primesBelowSub θ hm) w
  · rw [if_neg hm, if_neg hm]

set_option maxHeartbeats 2500000 in

theorem exists_isWindowComparison_primeBlockSub_of_cutoff (hX : IsSteinhausPrimeValues X μ)
    {s : ℂ} {θ : ℝ} {n y : ℕ} {w : Nat.Primes → ℂ} (hs : 0 < s.re)
    (hy : blockCutoff θ n ≤ y)
    (hw : ∀ m, m ≤ n → ∀ p ∈ primeBlockSub θ m, ‖w p‖ ≤ 1 / 5)
    (ha : ∀ m, m ≤ n → ∀ p ∈ primeBlockSub θ m, ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 5)
    {W M T q ε : ℕ → ℝ} {E : ℝ}
    (hT : ∀ m, m < n → 0 < T m) (hq : ∀ m, m < n → 0 < q m)
    (hv : ∀ m, m < n →
      blockMatchedVar X μ (y) s w (primeBlockSub θ m) ≠ 0)
    (hTb : ∀ m, m < n →
      blockThirdConst * ∑ p ∈ primeBlockSub θ m, ‖w p‖ ^ 3 ≤ T m)
    (hqlow : ∀ m, m < n → ∀ c, |c| ≤ M m → q m ≤ (gaussianReal
      (blockMean X μ (y) s w (primeBlockSub θ m))
      (blockMatchedVar X μ (y) s w (primeBlockSub θ m))
      (Set.Ioc c (c + W m))).toReal)
    (hnum : ∀ m, m < n → (450 + 4 / Real.sqrt (2 * Real.pi *
        (blockMatchedVar X μ (y) s w (primeBlockSub θ m) : ℝ)))
      * T m ^ (1 / 4 : ℝ) ≤ ε m * q m)
    (hε0 : ∀ m, m < n → 0 ≤ ε m) (hsum : ∑ m ∈ Finset.range n, ε m ≤ E) (hE : E ≤ 1 / 2) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (N : ℕ → Ω' → ℝ),
      IsProbabilityMeasure Q ∧ (∀ m, Measurable (N m)) ∧ iIndepFun N Q ∧
      (∀ m, Q.map (N m)
        = gaussianReal (blockGaussMeanAt X μ θ y n s w m) (blockGaussVarAt X μ θ y n s w m)) ∧
      (∀ k, k ≤ n → IsWindowComparison
        (tiltedMeasure (fun ω => compMultExtension fun p => X p ω) (y) s μ) Q
        (fun m ω => ∑ p ∈ primeBlockSub θ (m + k), localLog (w p) (X (p : ℕ) ω))
        (fun m => N (m + k)) (fun m => W (m + k)) (fun m => M (m + k)) (n - k) (2 * E)) := by
  classical
  have hprob := hX.isProbabilityMeasure_tiltedMeasure (y) hs
  have hξm : ∀ p : Nat.Primes, Measurable (fun ω => localLog (w p) (X (p : ℕ) ω)) := fun p =>
    (measurable_localLog (w p)).comp (hX.measurable (p : ℕ) p.2)
  have hξi := hX.iIndepFun_localLog_tiltedMeasure (y) hs w
  
  obtain ⟨Ω', mΩ', Q, G, hQ, hGm, hGi, hGlaw, hGm₁, hGm₂⟩ :=
    exists_gaussian_matching_moments
      (Sum.elim (primeMean X μ (y) s w) (fun _ : ℕ => (0 : ℝ)))
      (Sum.elim (primeMoment₂ X μ (y) s w) (fun _ : ℕ => (1 : ℝ)))
      (by
        rintro (q | j)
        · exact sq_primeMean_le X μ (y) s w q
        · norm_num)
  
  have hPm : ∀ q : Nat.Primes, Measurable (G (Sum.inl q)) := fun q => hGm _
  have hPi : iIndepFun (fun q : Nat.Primes => G (Sum.inl q)) Q := hGi.precomp Sum.inl_injective
  have hPlaw : ∀ q : Nat.Primes, Q.map (G (Sum.inl q))
      = gaussianReal (primeMean X μ (y) s w q)
        (matchingVar (primeMean X μ (y) s w q)
          (primeMoment₂ X μ (y) s w q)) := fun q => hGlaw (Sum.inl q)
  have hPm₁ : ∀ q : Nat.Primes, ∫ ω, G (Sum.inl q) ω ∂Q
      = primeMean X μ (y) s w q := fun q => hGm₁ (Sum.inl q)
  have hPm₂ : ∀ q : Nat.Primes, ∫ ω, G (Sum.inl q) ω * G (Sum.inl q) ω ∂Q
      = primeMoment₂ X μ (y) s w q := fun q => hGm₂ (Sum.inl q)
  
  have hvar : ∀ m, m ≤ n →
      (∑ p ∈ primeBlockSub θ m, matchingVar (primeMean X μ (y) s w p)
          (primeMoment₂ X μ (y) s w p))
        = blockMatchedVar X μ (y) s w (primeBlockSub θ m) := fun m hm =>
    (blockMatchedVar_eq_sum hX _ hs (primeBlockSub_subset_primesBelowSub_of_le hm hy)
      (hw m hm)).symm
  
  have hNblock : ∀ m, m ≤ n → (fun ω => ∑ i ∈ blockIndex θ n m, G i ω)
      = fun ω => ∑ p ∈ primeBlockSub θ m, G (Sum.inl p) ω := by
    intro m hm
    funext ω
    rw [blockIndex, if_pos hm, Finset.sum_map]
    rfl
  have hNm : ∀ m, Measurable (fun ω => ∑ i ∈ blockIndex θ n m, G i ω) := fun m =>
    Finset.measurable_sum _ fun i _ => hGm i
  have hNi : iIndepFun (fun m ω => ∑ i ∈ blockIndex θ n m, G i ω) Q :=
    iIndepFun_finsetSum_of_pairwiseDisjoint hGm hGi (pairwise_disjoint_blockIndex θ n)
  have hNlaw : ∀ m, Q.map (fun ω => ∑ i ∈ blockIndex θ n m, G i ω)
      = gaussianReal (blockGaussMeanAt X μ θ y n s w m) (blockGaussVarAt X μ θ y n s w m) := by
    intro m
    rw [map_sum_gaussianReal hGm hGi hGlaw (blockIndex θ n m), blockGaussMeanAt,
      blockGaussVarAt]
    by_cases hm : m ≤ n
    · rw [if_pos hm, if_pos hm, blockIndex, if_pos hm, Finset.sum_map, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, Sum.elim_inl]
      rw [hvar m hm]
      rfl
    · rw [if_neg hm, if_neg hm, blockIndex, if_neg hm, Finset.sum_singleton,
        Finset.sum_singleton]
      norm_num [matchingVar]
  refine ⟨Ω', mΩ', Q, fun m ω => ∑ i ∈ blockIndex θ n m, G i ω, hQ, hNm, hNi, hNlaw, ?_⟩
  
  have hblock : ∀ m, m < n → IsWindowComparison₁
      (tiltedMeasure (fun ω => compMultExtension fun p => X p ω) (y) s μ) Q
      (fun ω => ∑ p ∈ primeBlockSub θ m, localLog (w p) (X (p : ℕ) ω))
      (fun ω => ∑ i ∈ blockIndex θ n m, G i ω) (W m) (M m) (ε m) := by
    intro m hm
    have hmn : m ≤ n := le_of_lt hm
    rw [hNblock m hmn]
    have hB := primeBlockSub_subset_primesBelowSub_of_le hmn hy
    
    have hGlaw' : ∀ p ∈ primeBlockSub θ m, Q.map (G (Sum.inl p)) = gaussianReal
        (∫ ω, localLog (w p) (X (p : ℕ) ω)
          ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) (y) s μ))
        (matchingVar
          (∫ ω, localLog (w p) (X (p : ℕ) ω)
            ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω) (y) s μ))
          (∫ ω, localLog (w p) (X (p : ℕ) ω) * localLog (w p) (X (p : ℕ) ω)
            ∂(tiltedMeasure (fun ω => compMultExtension fun p => X p ω)
              (y) s μ))) := by
      intro p hp
      rw [hPlaw p, primeMoment₂_eq_of_le hX _ hs (hB hp) (hw m hmn p hp)]
      rfl
    
    have hTsum := sum_third_moment_block_le hX (y) hs hB (hw m hmn) (ha m hmn)
      hPm hGlaw'
    refine isWindowComparison₁_of_gaussian_family_of_third_moment hξm hPm hξi hPi hPlaw
      (fun p hp => integrable_localLog_tiltedMeasure hX _ hs (hB hp) (hw m hmn p hp))
      (fun p hp => integrable_localLog_mul_self_tiltedMeasure hX _ hs (hB hp) (hw m hmn p hp))
      (fun p _ => integrable_of_hasLaw_gaussianReal (hPm p) (hPlaw p))
      (fun p _ => integrable_mul_self_of_hasLaw_gaussianReal (hPm p) (hPlaw p))
      (fun p _ => (hPm₁ p).symm)
      (fun p hp => by
        rw [hPm₂ p, primeMoment₂_eq_of_le hX _ hs (hB hp) (hw m hmn p hp)])
      (fun p hp => integrable_abs_cube_localLog_tiltedMeasure hX _ hs (hB hp) (hw m hmn p hp))
      (fun p _ => integrable_abs_cube_of_hasLaw_gaussianReal (hPm p) (hPlaw p))
      (hT m hm) (hq m hm) (by rw [hvar m hmn]; exact hv m hm)
      (le_trans hTsum (hTb m hm))
      (by intro c hc; rw [hvar m hmn]; exact hqlow m hm c hc)
      (by rw [hvar m hmn]; exact hnum m hm)
  intro k hkn
  exact isWindowComparison_shift_of_indep
    (iIndepFun_blockSum_tiltedMeasure hX (y) hs θ w) hNi hkn hε0 hsum hE hblock

theorem exists_isWindowComparison_primeBlockSub (hX : IsSteinhausPrimeValues X μ)
    {s : ℂ} {θ : ℝ} {n : ℕ} {w : Nat.Primes → ℂ} (hs : 0 < s.re)
    (hw : ∀ m, m ≤ n → ∀ p ∈ primeBlockSub θ m, ‖w p‖ ≤ 1 / 5)
    (ha : ∀ m, m ≤ n → ∀ p ∈ primeBlockSub θ m, ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 5)
    {W M T q ε : ℕ → ℝ} {E : ℝ}
    (hT : ∀ m, m < n → 0 < T m) (hq : ∀ m, m < n → 0 < q m)
    (hv : ∀ m, m < n →
      blockMatchedVar X μ (blockCutoff θ n) s w (primeBlockSub θ m) ≠ 0)
    (hTb : ∀ m, m < n →
      blockThirdConst * ∑ p ∈ primeBlockSub θ m, ‖w p‖ ^ 3 ≤ T m)
    (hqlow : ∀ m, m < n → ∀ c, |c| ≤ M m → q m ≤ (gaussianReal
      (blockMean X μ (blockCutoff θ n) s w (primeBlockSub θ m))
      (blockMatchedVar X μ (blockCutoff θ n) s w (primeBlockSub θ m))
      (Set.Ioc c (c + W m))).toReal)
    (hnum : ∀ m, m < n → (450 + 4 / Real.sqrt (2 * Real.pi *
        (blockMatchedVar X μ (blockCutoff θ n) s w (primeBlockSub θ m) : ℝ)))
      * T m ^ (1 / 4 : ℝ) ≤ ε m * q m)
    (hε0 : ∀ m, m < n → 0 ≤ ε m) (hsum : ∑ m ∈ Finset.range n, ε m ≤ E) (hE : E ≤ 1 / 2) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (N : ℕ → Ω' → ℝ),
      IsProbabilityMeasure Q ∧ (∀ m, Measurable (N m)) ∧ iIndepFun N Q ∧
      (∀ m, Q.map (N m)
        = gaussianReal (blockGaussMean X μ θ n s w m) (blockGaussVar X μ θ n s w m)) ∧
      (∀ k, k ≤ n → IsWindowComparison
        (tiltedMeasure (fun ω => compMultExtension fun p => X p ω) (blockCutoff θ n) s μ) Q
        (fun m ω => ∑ p ∈ primeBlockSub θ (m + k), localLog (w p) (X (p : ℕ) ω))
        (fun m => N (m + k)) (fun m => W (m + k)) (fun m => M (m + k)) (n - k) (2 * E)) :=
  exists_isWindowComparison_primeBlockSub_of_cutoff hX hs le_rfl hw ha hT hq hv hTb hqlow hnum
    hε0 hsum hE

lemma re_mul_conj_self (z : ℂ) : (z * (starRingEnd ℂ) z).re = ‖z‖ ^ 2 := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

lemma sum_re_self_mul_conj_eq {s : ℂ} {σ : ℝ} (hres : s.re = 1 / 2 + σ)
    (B : Finset Nat.Primes) :
    (∑ p ∈ B, ((((p : ℕ) : ℂ) ^ (-s)) * (starRingEnd ℂ) (((p : ℕ) : ℂ) ^ (-s))).re)
      = ∑ p ∈ B, ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) := by
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [re_mul_conj_self, norm_sq_prime_cpow_neg p hres]

noncomputable def blockOffsetIndex (θ : ℝ) (p : Nat.Primes) : ℕ :=
  ⌈Real.log (Real.log ((p : ℕ) : ℝ)) - θ⌉₊ - 1

lemma blockOffsetIndex_eq_of_mem {θ : ℝ} {m : ℕ} {p : Nat.Primes}
    (hp : p ∈ primeBlockSub θ m) : blockOffsetIndex θ p = m := by
  obtain ⟨h1, h2⟩ := mem_primeBlockSub.1 hp
  have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
  have hlow : Real.exp ((m : ℝ) + θ) < Real.log ((p : ℕ) : ℝ) := by
    have h := Real.log_lt_log (blockScale_pos θ m) h1
    rwa [log_blockScale] at h
  have hhigh : Real.log ((p : ℕ) : ℝ) ≤ Real.exp (((m : ℝ) + 1) + θ) := by
    have h := Real.log_le_log hp0 h2
    rw [log_blockScale] at h
    push_cast at h
    linarith
  have hL0 : (0 : ℝ) < Real.log ((p : ℕ) : ℝ) := lt_trans (Real.exp_pos _) hlow
  have hlow2 : (m : ℝ) + θ < Real.log (Real.log ((p : ℕ) : ℝ)) := by
    have h := Real.log_lt_log (Real.exp_pos ((m : ℝ) + θ)) hlow
    rwa [Real.log_exp] at h
  have hhigh2 : Real.log (Real.log ((p : ℕ) : ℝ)) ≤ ((m : ℝ) + 1) + θ := by
    have h := Real.log_le_log hL0 hhigh
    rwa [Real.log_exp] at h
  have hceil : ⌈Real.log (Real.log ((p : ℕ) : ℝ)) - θ⌉₊ = m + 1 := by
    rw [Nat.ceil_eq_iff (by omega), Nat.add_sub_cancel]
    refine ⟨by linarith, ?_⟩
    push_cast
    linarith
  rw [blockOffsetIndex, hceil]
  omega

noncomputable def blockOffsetWeight (θ : ℝ) (t : ℕ → ℝ) (s : ℂ) (p : Nat.Primes) : ℂ :=
  ((p : ℕ) : ℂ) ^ (-(s + (t (blockOffsetIndex θ p) : ℂ) * Complex.I))

lemma blockOffsetWeight_eq_of_mem {θ : ℝ} {t : ℕ → ℝ} {s : ℂ} {m : ℕ} {p : Nat.Primes}
    (hp : p ∈ primeBlockSub θ m) :
    blockOffsetWeight θ t s p = ((p : ℕ) : ℂ) ^ (-(s + (t m : ℂ) * Complex.I)) := by
  rw [blockOffsetWeight, blockOffsetIndex_eq_of_mem hp]

lemma blockOffsetWeight_zero (θ : ℝ) (s : ℂ) :
    blockOffsetWeight θ (fun _ => 0) s = fun p : Nat.Primes => ((p : ℕ) : ℂ) ^ (-s) := by
  funext q
  rw [blockOffsetWeight]
  norm_num

lemma norm_sq_blockOffsetWeight {θ σ : ℝ} {t : ℕ → ℝ} {s : ℂ} (hres : s.re = 1 / 2 + σ)
    (p : Nat.Primes) :
    ‖blockOffsetWeight θ t s p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) := by
  rw [blockOffsetWeight]
  exact norm_sq_prime_cpow_neg p (by simp [hres])

theorem abs_blockMean_sub_sum_re_le (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) {B : Finset Nat.Primes} (hB : B ⊆ primesBelowSub y) {w : Nat.Primes → ℂ}
    (hw : ∀ p ∈ B, ‖w p‖ ≤ 1 / 5) :
    |blockMean X μ y s w B - ∑ p ∈ B, (w p * (starRingEnd ℂ) (((p : ℕ) : ℂ) ^ (-s))).re|
      ≤ ∑ p ∈ B, ‖w p * (starRingEnd ℂ) (((p : ℕ) : ℂ) ^ (-s))‖ ^ 2
          * (1 - ‖w p * (starRingEnd ℂ) (((p : ℕ) : ℂ) ^ (-s))‖)⁻¹ / 2 := by
  have h := abs_integral_sum_localLog_tiltedMeasure_sub_le hX y hs hB hw
  rwa [integral_finsetSum B
    (fun p hp => integrable_localLog_tiltedMeasure hX y hs (hB hp) (hw p hp))] at h

theorem abs_sum_rpow_primeBlockSub_sub_one_le (θ σ η : ℝ) (m : ℕ)
    (hmθ : (3 : ℝ) ≤ (m : ℝ) + θ)
    (hη : 0 ≤ η) (hσ : |σ| * Real.log (blockScale θ (m + 1)) ≤ η) :
    |(∑ p ∈ primeBlockSub θ m, ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) - 1|
      ≤ (Real.exp (2 * η) - 1)
        + Real.exp (2 * η) * (60 / Real.log (blockScale θ (m + 1))) := by
  have hbig : Real.exp (Real.exp 1) ≤ blockScale θ (m + 1) := by
    rw [blockScale]
    refine Real.exp_le_exp.2 (Real.exp_le_exp.2 ?_)
    push_cast
    linarith [Real.exp_one_lt_d9]
  have hrw : (∑ p ∈ primeBlockSub θ m, ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))
      = ∑ p ∈ {p ∈ Finset.Ioc ⌊blockScale θ (m + 1) ^ (Real.exp 1)⁻¹⌋₊
          ⌊blockScale θ (m + 1)⌋₊ | Nat.Prime p}, (p : ℝ) ^ (-1 - 2 * σ) := by
    rw [primeBlockSub, harperBlock, sum_primesIcoSub _ _ fun q => (q : ℝ) ^ (-1 - 2 * σ),
      filter_prime_Ioc_eq_primesIco]
  rw [hrw]
  exact abs_sum_prime_block_rpow_sub_one_le _ σ η hη hbig hσ

theorem abs_blockMean_sub_one_le (hX : IsSteinhausPrimeValues X μ) {s : ℂ} {θ σ η : ℝ} {m n : ℕ}
    (hmθ : (5 : ℝ) ≤ (m : ℝ) + θ) (hmn : m ≤ n) (hres : s.re = 1 / 2 + σ)
    (hη0 : 0 ≤ η) (hsc : 14 + 2 * η ≤ Real.exp ((m : ℝ) + θ))
    (hσ : |σ| * Real.log (blockScale θ (m + 1)) ≤ η) :
    |blockMean X μ (blockCutoff θ n) s (fun p => ((p : ℕ) : ℂ) ^ (-s)) (primeBlockSub θ m) - 1|
      ≤ (Real.exp (2 * η) - 1)
        + Real.exp (2 * η) * (60 / Real.log (blockScale θ (m + 1)))
        + 2 * Real.exp (4 * η) / blockScale θ m := by
  have hm3 : (3 : ℝ) ≤ (m : ℝ) + θ := by linarith
  have hsre : 0 < s.re := re_pos_of_block_of_le hres hsc hσ
  have hB := primeBlockSub_subset_primesBelowSub θ hmn
  have hb0 : (0 : ℝ) < blockScale θ m := blockScale_pos θ m
  have hκ0 : (0 : ℝ) < Real.exp η / √(blockScale θ m) := by
    have := Real.sqrt_pos.2 hb0
    positivity
  
  have hκsq : (Real.exp η / √(blockScale θ m)) ^ 2 = Real.exp (2 * η) / blockScale θ m := by
    rw [div_pow, Real.sq_sqrt hb0.le, ← Real.exp_nat_mul]
    norm_num
  have hκ : Real.exp η / √(blockScale θ m) ≤ 1 / 1000 := blockWeightSize_le_of_le hsc
  
  have hκ' : ∀ p ∈ primeBlockSub θ m,
      ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ Real.exp η / √(blockScale θ m) := fun p hp =>
    norm_le_of_mem_primeBlockSub_of_le hσ hp (norm_sq_prime_cpow_neg p hres)
  have hw5 : ∀ p ∈ primeBlockSub θ m, ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 5 := fun p hp =>
    le_trans (hκ' p hp) (by linarith)
  
  have hnorm : ∀ p : Nat.Primes,
      ‖(((p : ℕ) : ℂ) ^ (-s)) * (starRingEnd ℂ) (((p : ℕ) : ℂ) ^ (-s))‖
        = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) := by
    intro p
    rw [norm_mul, Complex.norm_conj, ← pow_two, norm_sq_prime_cpow_neg p hres]
  
  have h1 := abs_blockMean_sub_sum_re_le hX (blockCutoff θ n) hsre hB hw5
  rw [sum_re_self_mul_conj_eq hres (primeBlockSub θ m)] at h1
  
  have h2 := abs_sum_rpow_primeBlockSub_sub_one_le θ σ η m hm3 hη0 hσ
  set S : ℝ := ∑ p ∈ primeBlockSub θ m, ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) with hS
  set L : ℝ := Real.log (blockScale θ (m + 1)) with hL
  
  have hLbig : (54.5 : ℝ) ≤ L := by
    rw [hL, log_blockScale]
    have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (54.5 : ℝ) ≤ (2.718 : ℝ) ^ (4 : ℕ) := by norm_num
      _ ≤ Real.exp 1 ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) he.le 4
      _ = Real.exp ((4 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (((m + 1 : ℕ) : ℝ) + θ) := Real.exp_le_exp.2 (by push_cast; linarith)
  have hL0 : (0 : ℝ) < L := by linarith
  have hd : (0 : ℝ) ≤ 60 / L := by positivity
  have hd2 : (60 : ℝ) / L ≤ 1.11 := by rw [div_le_iff₀ hL0]; linarith
  have hexp : (0 : ℝ) < Real.exp (2 * η) := Real.exp_pos _
  
  have herr : ∑ p ∈ primeBlockSub θ m,
        ‖(((p : ℕ) : ℂ) ^ (-s)) * (starRingEnd ℂ) (((p : ℕ) : ℂ) ^ (-s))‖ ^ 2
          * (1 - ‖(((p : ℕ) : ℂ) ^ (-s)) * (starRingEnd ℂ) (((p : ℕ) : ℂ) ^ (-s))‖)⁻¹ / 2
      ≤ (25 / 48 * (Real.exp η / √(blockScale θ m)) ^ 2) * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [hnorm p]
    have hu : ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) = ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2 :=
      (norm_sq_prime_cpow_neg p hres).symm
    have hu0 : (0 : ℝ) ≤ ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) := by rw [hu]; positivity
    have huk : ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) ≤ (Real.exp η / √(blockScale θ m)) ^ 2 := by
      rw [hu]; exact pow_le_pow_left₀ (norm_nonneg _) (hκ' p hp) 2
    have hu25 : ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) ≤ 1 / 25 := by
      rw [hu]
      nlinarith [norm_nonneg (((p : ℕ) : ℂ) ^ (-s)), hw5 p hp]
    have hinv : (1 - ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))⁻¹ ≤ 25 / 24 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    nlinarith [hu0, huk, hinv, hκ0]
  
  have hSle : S ≤ Real.exp (2 * η) * (1 + 60 / L) := by
    have := (abs_le.1 h2).2
    nlinarith [this, hexp, hd]
  have htri := abs_sub_le (blockMean X μ (blockCutoff θ n) s
    (fun p => ((p : ℕ) : ℂ) ^ (-s)) (primeBlockSub θ m)) S 1
  have hS384 : S ≤ 96 / 25 * Real.exp (2 * η) := by
    have h1' : Real.exp (2 * η) * (1 + 60 / L) ≤ Real.exp (2 * η) * 2.11 :=
      mul_le_mul_of_nonneg_left (by linarith) hexp.le
    linarith
  have hfac : (25 / 48 : ℝ) * (Real.exp η / √(blockScale θ m)) ^ 2 * S
      ≤ 2 * Real.exp (4 * η) / blockScale θ m := by
    have hexp4 : Real.exp (2 * η) * Real.exp (2 * η) = Real.exp (4 * η) := by
      rw [← Real.exp_add]; ring_nf
    rw [hκsq]
    have heq : (25 / 48 : ℝ) * (Real.exp (2 * η) / blockScale θ m) * S
        = 25 / 48 * Real.exp (2 * η) * S / blockScale θ m := by ring
    rw [heq]
    refine div_le_div_of_nonneg_right ?_ hb0.le
    rw [← hexp4]
    nlinarith [mul_le_mul_of_nonneg_left hS384 hexp.le, hexp]
  linarith [htri, h1, h2, herr, hfac]

lemma norm_eq_rpow_of_sq_eq {u : ℂ} {a σ : ℝ} (ha : 0 < a)
    (hu : ‖u‖ ^ 2 = a ^ (-1 - 2 * σ)) :
    ‖u‖ = a ^ (-(1 / 2) - σ) := by
  have h := congrArg Real.sqrt hu
  rw [Real.sqrt_sq (norm_nonneg u), Real.sqrt_eq_rpow, ← Real.rpow_mul ha.le] at h
  rw [h]
  congr 1
  ring

theorem sum_rpow_primeBlockSub_le_of_nonneg (θ σ : ℝ) (m : ℕ) (hmθ : (3 : ℝ) ≤ (m : ℝ) + θ)
    (hσ : 0 ≤ σ) :
    (∑ p ∈ primeBlockSub θ m, ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))
      ≤ 1 + 60 / Real.log (blockScale θ (m + 1)) := by
  have hbig : Real.exp (Real.exp 1) ≤ blockScale θ (m + 1) := by
    rw [blockScale]
    refine Real.exp_le_exp.2 (Real.exp_le_exp.2 ?_)
    push_cast
    linarith [Real.exp_one_lt_d9]
  have hrw : (∑ p ∈ primeBlockSub θ m, ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))
      = ∑ p ∈ {p ∈ Finset.Ioc ⌊blockScale θ (m + 1) ^ (Real.exp 1)⁻¹⌋₊
          ⌊blockScale θ (m + 1)⌋₊ | Nat.Prime p}, (p : ℝ) ^ (-1 - 2 * σ) := by
    rw [primeBlockSub, harperBlock, sum_primesIcoSub _ _ fun q => (q : ℝ) ^ (-1 - 2 * σ),
      filter_prime_Ioc_eq_primesIco]
  rw [hrw]
  exact sum_prime_block_rpow_le_of_nonneg _ σ hbig hσ

theorem abs_blockMean_le_of_le (hX : IsSteinhausPrimeValues X μ) {s : ℂ} {θ σ η : ℝ} {m n : ℕ}
    {w : Nat.Primes → ℂ} (hmθ : (5 : ℝ) ≤ (m : ℝ) + θ) (hmn : m ≤ n)
    (hres : s.re = 1 / 2 + σ) (hσ0 : 0 ≤ σ) (hsc : 14 + 2 * η ≤ Real.exp ((m : ℝ) + θ))
    (hσ : |σ| * Real.log (blockScale θ (m + 1)) ≤ η)
    (hwn : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) :
    |blockMean X μ (blockCutoff θ n) s w (primeBlockSub θ m)|
      ≤ 1 + 60 / Real.log (blockScale θ (m + 1))
        + 2 * Real.exp (2 * η) / blockScale θ m := by
  have hm3 : (3 : ℝ) ≤ (m : ℝ) + θ := by linarith
  have hsre : 0 < s.re := re_pos_of_block_of_le hres hsc hσ
  have hB := primeBlockSub_subset_primesBelowSub θ hmn
  have hb0 : (0 : ℝ) < blockScale θ m := blockScale_pos θ m
  have hκ0 : (0 : ℝ) < Real.exp η / √(blockScale θ m) := by
    have := Real.sqrt_pos.2 hb0
    positivity
  have hκsq : (Real.exp η / √(blockScale θ m)) ^ 2 = Real.exp (2 * η) / blockScale θ m := by
    rw [div_pow, Real.sq_sqrt hb0.le, ← Real.exp_nat_mul]
    norm_num
  have hκ : Real.exp η / √(blockScale θ m) ≤ 1 / 1000 := blockWeightSize_le_of_le hsc
  have hwκ : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ≤ Real.exp η / √(blockScale θ m) := fun p hp =>
    norm_le_of_mem_primeBlockSub_of_le hσ hp (hwn p hp)
  have haκ : ∀ p ∈ primeBlockSub θ m,
      ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ Real.exp η / √(blockScale θ m) := fun p hp =>
    norm_le_of_mem_primeBlockSub_of_le hσ hp (norm_sq_prime_cpow_neg p hres)
  have hw5 : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ≤ 1 / 5 := fun p hp =>
    le_trans (hwκ p hp) (by linarith)
  
  have hnorm : ∀ p ∈ primeBlockSub θ m,
      ‖w p * (starRingEnd ℂ) (((p : ℕ) : ℂ) ^ (-s))‖
        = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) := by
    intro p hp
    have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
    rw [norm_mul, Complex.norm_conj, norm_eq_rpow_of_sq_eq hp0 (hwn p hp),
      norm_eq_rpow_of_sq_eq hp0 (norm_sq_prime_cpow_neg p hres), ← Real.rpow_add hp0]
    congr 1
    ring
  have h1 := abs_blockMean_sub_sum_re_le hX (blockCutoff θ n) hsre hB hw5
  set S : ℝ := ∑ p ∈ primeBlockSub θ m, ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) with hS
  
  have hmain : |∑ p ∈ primeBlockSub θ m,
      (w p * (starRingEnd ℂ) (((p : ℕ) : ℂ) ^ (-s))).re| ≤ S := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    rw [hS]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [← hnorm p hp]
    exact Complex.abs_re_le_norm _
  
  have herr : ∑ p ∈ primeBlockSub θ m,
        ‖w p * (starRingEnd ℂ) (((p : ℕ) : ℂ) ^ (-s))‖ ^ 2
          * (1 - ‖w p * (starRingEnd ℂ) (((p : ℕ) : ℂ) ^ (-s))‖)⁻¹ / 2
      ≤ (25 / 48 * (Real.exp η / √(blockScale θ m)) ^ 2) * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [hnorm p hp]
    have hu : ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)
        = ‖w p‖ * ‖((p : ℕ) : ℂ) ^ (-s)‖ := by
      rw [← hnorm p hp, norm_mul, Complex.norm_conj]
    have hu0 : (0 : ℝ) ≤ ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) := by rw [hu]; positivity
    have huk : ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) ≤ (Real.exp η / √(blockScale θ m)) ^ 2 := by
      rw [hu, sq]
      exact mul_le_mul (hwκ p hp) (haκ p hp) (norm_nonneg _) hκ0.le
    have hu25 : ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) ≤ 1 / 25 := by nlinarith [huk, hκ, hκ0]
    have hinv : (1 - ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))⁻¹ ≤ 25 / 24 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    nlinarith [hu0, huk, hinv, hκ0]
  set L : ℝ := Real.log (blockScale θ (m + 1)) with hL
  have hLbig : (54.5 : ℝ) ≤ L := by
    rw [hL, log_blockScale]
    have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (54.5 : ℝ) ≤ (2.718 : ℝ) ^ (4 : ℕ) := by norm_num
      _ ≤ Real.exp 1 ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) he.le 4
      _ = Real.exp ((4 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (((m + 1 : ℕ) : ℝ) + θ) := Real.exp_le_exp.2 (by push_cast; linarith)
  have hL0 : (0 : ℝ) < L := by linarith
  have hd : (0 : ℝ) ≤ 60 / L := by positivity
  have hd2 : (60 : ℝ) / L ≤ 1.11 := by rw [div_le_iff₀ hL0]; linarith
  
  have hSle : S ≤ 1 + 60 / L := by
    rw [hS, hL]
    exact sum_rpow_primeBlockSub_le_of_nonneg θ σ m hm3 hσ0
  have hS384 : S ≤ 96 / 25 := by linarith
  have hfac : (25 / 48 : ℝ) * (Real.exp η / √(blockScale θ m)) ^ 2 * S
      ≤ 2 * Real.exp (2 * η) / blockScale θ m := by
    rw [hκsq]
    have hq0 : (0 : ℝ) ≤ 25 / 48 * (Real.exp (2 * η) / blockScale θ m) := by positivity
    have hstep : 25 / 48 * (Real.exp (2 * η) / blockScale θ m) * S
        ≤ 25 / 48 * (Real.exp (2 * η) / blockScale θ m) * (96 / 25) :=
      mul_le_mul_of_nonneg_left hS384 hq0
    have hre : 25 / 48 * (Real.exp (2 * η) / blockScale θ m) * (96 / 25)
        = 2 * Real.exp (2 * η) / blockScale θ m := by ring
    linarith
  have htri : |blockMean X μ (blockCutoff θ n) s w (primeBlockSub θ m)|
      ≤ |blockMean X μ (blockCutoff θ n) s w (primeBlockSub θ m)
            - ∑ p ∈ primeBlockSub θ m, (w p * (starRingEnd ℂ) (((p : ℕ) : ℂ) ^ (-s))).re|
          + |∑ p ∈ primeBlockSub θ m,
              (w p * (starRingEnd ℂ) (((p : ℕ) : ℂ) ^ (-s))).re| := by
    simpa using abs_sub_le (blockMean X μ (blockCutoff θ n) s w (primeBlockSub θ m))
      (∑ p ∈ primeBlockSub θ m, (w p * (starRingEnd ℂ) (((p : ℕ) : ℂ) ^ (-s))).re) 0
  linarith [htri, h1, hmain, herr, hfac, hSle]

lemma sum_exp_neg_nat_le (j : ℕ) : ∑ m ∈ Finset.range j, Real.exp (-(m : ℝ)) ≤ 2 := by
  have hpos : (0 : ℝ) ≤ Real.exp (-1) := (Real.exp_pos _).le
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlt : Real.exp (-1) < 1 := by linarith
  have hrw : ∀ m : ℕ, Real.exp (-(m : ℝ)) = Real.exp (-1) ^ m := by
    intro m
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [Finset.sum_congr rfl (fun m _ => hrw m), Finset.range_eq_Ico]
  refine le_trans (geom_sum_Ico_le_of_lt_one hpos hlt) ?_
  rw [pow_zero, div_le_iff₀ (by linarith)]
  linarith

lemma sigma_le_exp_sub (θ σ : ℝ) {m n : ℕ}
    (hσ : |σ| * Real.log (blockScale θ (n + 1)) ≤ 1) :
    |σ| * Real.log (blockScale θ (m + 1)) ≤ Real.exp ((m : ℝ) - n) := by
  rw [log_blockScale] at hσ ⊢
  have hfac : Real.exp (((m + 1 : ℕ) : ℝ) + θ)
      = Real.exp (((n + 1 : ℕ) : ℝ) + θ) * Real.exp ((m : ℝ) - n) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hfac, ← mul_assoc]
  have h0 : (0 : ℝ) < Real.exp ((m : ℝ) - n) := Real.exp_pos _
  nlinarith [hσ, h0, abs_nonneg σ]

lemma sigma_le_mul_exp_sub (θ σ K : ℝ) {m n : ℕ}
    (hσ : |σ| * Real.log (blockScale θ (n + 1)) ≤ K) :
    |σ| * Real.log (blockScale θ (m + 1)) ≤ K * Real.exp ((m : ℝ) - n) := by
  rw [log_blockScale] at hσ ⊢
  have hfac : Real.exp (((m + 1 : ℕ) : ℝ) + θ)
      = Real.exp (((n + 1 : ℕ) : ℝ) + θ) * Real.exp ((m : ℝ) - n) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hfac, ← mul_assoc]
  have h0 : (0 : ℝ) < Real.exp ((m : ℝ) - n) := Real.exp_pos _
  nlinarith [hσ, h0, abs_nonneg σ]

lemma exp_sub_one_le_mul_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have hx := Real.exp_pos x
  have hmul : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  nlinarith [h, hx, hmul]

lemma sum_exp_sub_le {n j : ℕ} (hj : j ≤ n + 1) :
    ∑ m ∈ Finset.range j, Real.exp ((m : ℝ) - n) ≤ 2 := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hne : Real.exp 1 ≠ 1 := by linarith
  have hrw : ∀ m : ℕ, Real.exp ((m : ℝ) - n) = Real.exp (-(n : ℝ)) * Real.exp 1 ^ m := by
    intro m
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [Finset.sum_congr rfl (fun m _ => hrw m), ← Finset.mul_sum, geom_sum_eq hne]
  have hjn : Real.exp (-(n : ℝ)) * Real.exp 1 ^ j ≤ Real.exp 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (j : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hj
    linarith
  have hden : (0 : ℝ) < Real.exp 1 - 1 := by linarith
  have hnn : (0 : ℝ) < Real.exp (-(n : ℝ)) := Real.exp_pos _
  rw [mul_div_assoc'] at *
  rw [div_le_iff₀ hden]
  nlinarith [hjn, hnn, he2]

lemma sqrt_exp (t : ℝ) : √(Real.exp t) = Real.exp (t / 2) := by
  rw [show Real.exp t = Real.exp (t / 2) * Real.exp (t / 2) by rw [← Real.exp_add]; ring_nf]
  exact Real.sqrt_mul_self (Real.exp_pos _).le

lemma min_one_le_sqrt {x : ℝ} (hx : 0 ≤ x) : min x 1 ≤ √x := by
  rcases le_or_gt x 1 with h | h
  · rw [min_eq_left h]
    exact (Real.le_sqrt hx hx).2 (by nlinarith)
  · rw [min_eq_right h.le]
    nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]

lemma sum_exp_half_sub_le {n j : ℕ} (hj : j ≤ n + 1) :
    ∑ m ∈ Finset.range j, Real.exp (((m : ℝ) - n) / 2) ≤ 3 := by
  have he2 : (1.5 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hne : Real.exp (1 / 2 : ℝ) ≠ 1 := by
    intro h; rw [h] at he2; linarith
  have hrw : ∀ m : ℕ, Real.exp (((m : ℝ) - n) / 2)
      = Real.exp (-(n : ℝ) / 2) * Real.exp (1 / 2 : ℝ) ^ m := by
    intro m
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [Finset.sum_congr rfl (fun m _ => hrw m), ← Finset.mul_sum, geom_sum_eq hne]
  have hjn : Real.exp (-(n : ℝ) / 2) * Real.exp (1 / 2 : ℝ) ^ j ≤ Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (j : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hj
    linarith
  have hden : (0 : ℝ) < Real.exp (1 / 2 : ℝ) - 1 := by linarith
  have hnn : (0 : ℝ) < Real.exp (-(n : ℝ) / 2) := Real.exp_pos _
  rw [mul_div_assoc'] at *
  rw [div_le_iff₀ hden]
  nlinarith [hjn, hnn, he2]

lemma blockWeightSize_sq (θ : ℝ) (m : ℕ) :
    blockWeightSize θ m ^ 2 = Real.exp 2 / blockScale θ m := by
  rw [blockWeightSize, div_pow, Real.sq_sqrt (blockScale_pos θ m).le, ← Real.exp_nat_mul]
  norm_num

lemma sum_blockWeightSize_sq_le (θ : ℝ) (j : ℕ) :
    ∑ m ∈ Finset.range j, blockWeightSize θ m ^ 2 ≤ 2 * Real.exp 2 * Real.exp (-θ) := by
  have hc : (0 : ℝ) ≤ Real.exp 2 * Real.exp (-θ) := by positivity
  have hb : ∀ m : ℕ, blockWeightSize θ m ^ 2
      ≤ Real.exp 2 * Real.exp (-θ) * Real.exp (-(m : ℝ)) := by
    intro m
    rw [blockWeightSize_sq, blockScale, div_le_iff₀ (Real.exp_pos _)]
    have hmono : Real.exp ((m : ℝ) + θ) ≤ Real.exp (Real.exp ((m : ℝ) + θ)) :=
      Real.exp_le_exp.2 (by linarith [Real.add_one_le_exp ((m : ℝ) + θ)])
    have heq : Real.exp 2 * Real.exp (-θ) * Real.exp (-(m : ℝ)) * Real.exp ((m : ℝ) + θ)
        = Real.exp 2 := by
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add,
        show -θ + (-(m : ℝ) + ((m : ℝ) + θ)) = 0 by ring, Real.exp_zero, mul_one]
    calc Real.exp 2
        = Real.exp 2 * Real.exp (-θ) * Real.exp (-(m : ℝ)) * Real.exp ((m : ℝ) + θ) := heq.symm
      _ ≤ Real.exp 2 * Real.exp (-θ) * Real.exp (-(m : ℝ))
            * Real.exp (Real.exp ((m : ℝ) + θ)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
  calc ∑ m ∈ Finset.range j, blockWeightSize θ m ^ 2
      ≤ ∑ m ∈ Finset.range j, Real.exp 2 * Real.exp (-θ) * Real.exp (-(m : ℝ)) :=
        Finset.sum_le_sum fun m _ => hb m
    _ = Real.exp 2 * Real.exp (-θ) * ∑ m ∈ Finset.range j, Real.exp (-(m : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp 2 * Real.exp (-θ) * 2 := mul_le_mul_of_nonneg_left (sum_exp_neg_nat_le j) hc
    _ = 2 * Real.exp 2 * Real.exp (-θ) := by ring

lemma blockWeightSize_le_exp_neg (θ : ℝ) (m : ℕ) :
    blockWeightSize θ m ≤ Real.exp 1 * Real.exp (-(θ / 2)) * Real.exp (-((m : ℝ) / 2)) := by
  have hsqrt : ∀ x : ℝ, Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
    intro x
    rw [show Real.exp x = Real.exp (x / 2) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf]
    exact Real.sqrt_sq (Real.exp_pos _).le
  rw [blockWeightSize, blockScale, hsqrt, div_le_iff₀ (Real.exp_pos _)]
  have hmono : ((m : ℝ) + θ) / 2 ≤ Real.exp ((m : ℝ) + θ) / 2 := by
    linarith [Real.add_one_le_exp ((m : ℝ) + θ)]
  calc Real.exp 1
      = Real.exp 1 * Real.exp (-(θ / 2)) * Real.exp (-((m : ℝ) / 2))
          * Real.exp (((m : ℝ) + θ) / 2) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        rw [show -(θ / 2) + (-((m : ℝ) / 2) + ((m : ℝ) + θ) / 2) = 0 by ring, Real.exp_zero,
          mul_one]
    _ ≤ Real.exp 1 * Real.exp (-(θ / 2)) * Real.exp (-((m : ℝ) / 2))
          * Real.exp (Real.exp ((m : ℝ) + θ) / 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hmono) (by positivity)

lemma sum_blockWeightSize_shift_le (θ : ℝ) (r j : ℕ) :
    (∑ m ∈ Finset.range j, blockWeightSize θ (m + r))
      ≤ Real.exp 1 * Real.exp (-(θ / 2)) * Real.exp (-((r : ℝ) / 2))
        * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ := by
  have he0 : (0 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
  have he1 : Real.exp (-(1 / 2 : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have hpow : ∀ m : ℕ, Real.exp (-(1 / 2 : ℝ)) ^ m = Real.exp (-((m : ℝ) / 2)) := by
    intro m
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hb : ∀ m ∈ Finset.range j, blockWeightSize θ (m + r)
      ≤ Real.exp 1 * Real.exp (-(θ / 2)) * Real.exp (-((r : ℝ) / 2))
        * Real.exp (-(1 / 2 : ℝ)) ^ m := by
    intro m _
    refine le_trans (blockWeightSize_le_exp_neg θ (m + r)) (le_of_eq ?_)
    rw [hpow m]
    have hcast : ((m + r : ℕ) : ℝ) = (m : ℝ) + (r : ℝ) := by push_cast; ring
    rw [hcast]
    simp only [← Real.exp_add]
    congr 1
    ring
  have hgeo : (∑ m ∈ Finset.range j, Real.exp (-(1 / 2 : ℝ)) ^ m)
      ≤ (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ := by
    have hsummable : Summable (fun m : ℕ => Real.exp (-(1 / 2 : ℝ)) ^ m) :=
      summable_geometric_of_lt_one he0.le he1
    calc (∑ m ∈ Finset.range j, Real.exp (-(1 / 2 : ℝ)) ^ m)
        ≤ ∑' m : ℕ, Real.exp (-(1 / 2 : ℝ)) ^ m :=
          hsummable.sum_le_tsum _ (fun m _ => by positivity)
      _ = (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ := tsum_geometric_of_lt_one he0.le he1
  calc (∑ m ∈ Finset.range j, blockWeightSize θ (m + r))
      ≤ ∑ m ∈ Finset.range j, Real.exp 1 * Real.exp (-(θ / 2)) * Real.exp (-((r : ℝ) / 2))
          * Real.exp (-(1 / 2 : ℝ)) ^ m := Finset.sum_le_sum hb
    _ = Real.exp 1 * Real.exp (-(θ / 2)) * Real.exp (-((r : ℝ) / 2))
          * ∑ m ∈ Finset.range j, Real.exp (-(1 / 2 : ℝ)) ^ m := by rw [← Finset.mul_sum]
    _ ≤ Real.exp 1 * Real.exp (-(θ / 2)) * Real.exp (-((r : ℝ) / 2))
          * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ :=
        mul_le_mul_of_nonneg_left hgeo (by positivity)

lemma sixty_div_log_blockScale (θ : ℝ) (m : ℕ) :
    (60 : ℝ) / Real.log (blockScale θ (m + 1))
      = 60 * (Real.exp (-(1 + θ)) * Real.exp (-(m : ℝ))) := by
  have hL : Real.log (blockScale θ (m + 1)) = Real.exp (1 + θ) * Real.exp ((m : ℝ)) := by
    rw [log_blockScale, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hL, div_eq_mul_inv, mul_inv, ← Real.exp_neg, ← Real.exp_neg]

theorem abs_sum_blockMean_sub_le (hX : IsSteinhausPrimeValues X μ) {s : ℂ} {θ σ : ℝ} {n j : ℕ}
    (hθ3 : (5 : ℝ) ≤ θ) (hj : j ≤ n + 1) (hres : s.re = 1 / 2 + σ)
    (hσ : |σ| * Real.log (blockScale θ (n + 1)) ≤ 1) :
    |(∑ m ∈ Finset.range j, blockMean X μ (blockCutoff θ n) s
        (fun p => ((p : ℕ) : ℂ) ^ (-s)) (primeBlockSub θ m)) - (j : ℝ)|
      ≤ 4 * Real.exp 2 + 120 * Real.exp 2 * Real.exp (-(1 + θ))
        + 4 * Real.exp 2 * (Real.exp 2 * Real.exp (-θ)) := by
  have hθ0 : (0 : ℝ) ≤ θ := by linarith
  have he2 : (0 : ℝ) < Real.exp 2 := Real.exp_pos _
  have h16 : (14 : ℝ) + 2 * 1 ≤ Real.exp θ := by
    have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h5 : (16 : ℝ) ≤ Real.exp 5 := by
      simpa using le_exp_natCast_of_le_pow (c := 2.718) (k := 5)
        (by norm_num) he1.le (by norm_num)
    have h5θ : Real.exp 5 ≤ Real.exp θ := Real.exp_le_exp.2 hθ3
    linarith
  have hblock : ∀ m ∈ Finset.range j,
      |blockMean X μ (blockCutoff θ n) s (fun p => ((p : ℕ) : ℂ) ^ (-s))
          (primeBlockSub θ m) - 1|
        ≤ 2 * Real.exp 2 * Real.exp ((m : ℝ) - n)
          + 60 * Real.exp 2 * (Real.exp (-(1 + θ)) * Real.exp (-(m : ℝ)))
          + 2 * Real.exp 2 * blockWeightSize θ m ^ 2 := by
    intro m hm
    have hmj : m < j := Finset.mem_range.1 hm
    have hmn : m ≤ n := by omega
    have hmθ : (5 : ℝ) ≤ (m : ℝ) + θ := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hη0 : (0 : ℝ) ≤ Real.exp ((m : ℝ) - n) := (Real.exp_pos _).le
    have hη1 : Real.exp ((m : ℝ) - n) ≤ 1 := by
      refine Real.exp_le_one_iff.2 ?_
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith
    have hmain := abs_blockMean_sub_one_le hX hmθ hmn hres hη0
      (scale_cond_of_le hη1 h16) (sigma_le_exp_sub θ σ hσ)
    rw [sixty_div_log_blockScale] at hmain
    have hle2 : Real.exp (2 * Real.exp ((m : ℝ) - n)) ≤ Real.exp 2 :=
      Real.exp_le_exp.2 (by linarith)
    have hlin := exp_sub_one_le_mul_exp (2 * Real.exp ((m : ℝ) - n))
    have hk0 : (0 : ℝ) ≤ blockWeightSize θ m ^ 2 := sq_nonneg _
    have hd0 : (0 : ℝ) ≤ Real.exp (-(1 + θ)) * Real.exp (-(m : ℝ)) := by positivity
    
    have hbsq : blockWeightSize θ m ^ 2 = Real.exp 2 / blockScale θ m := by
      rw [blockWeightSize, div_pow, Real.sq_sqrt (blockScale_pos θ m).le,
        ← Real.exp_nat_mul]
      norm_num
    have hthird : 2 * Real.exp (4 * Real.exp ((m : ℝ) - n)) / blockScale θ m
        ≤ 2 * Real.exp 2 * blockWeightSize θ m ^ 2 := by
      rw [hbsq]
      have h4 : Real.exp (4 * Real.exp ((m : ℝ) - n)) ≤ Real.exp 4 :=
        Real.exp_le_exp.2 (by linarith)
      have he4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by
        rw [← Real.exp_add]; norm_num
      have heq : 2 * Real.exp 2 * (Real.exp 2 / blockScale θ m)
          = 2 * (Real.exp 2 * Real.exp 2) / blockScale θ m := by ring
      rw [heq, ← he4]
      exact div_le_div_of_nonneg_right (by linarith) (blockScale_pos θ m).le
    nlinarith [hmain, hle2, hlin, hη0, hk0, hd0, he2, hthird]
  have hsplit : (∑ m ∈ Finset.range j, blockMean X μ (blockCutoff θ n) s
        (fun p => ((p : ℕ) : ℂ) ^ (-s)) (primeBlockSub θ m)) - (j : ℝ)
      = ∑ m ∈ Finset.range j, (blockMean X μ (blockCutoff θ n) s
        (fun p => ((p : ℕ) : ℂ) ^ (-s)) (primeBlockSub θ m) - 1) := by
    rw [Finset.sum_sub_distrib]
    simp
  have hd0 : (0 : ℝ) < Real.exp (-(1 + θ)) := Real.exp_pos _
  have hA : ∑ m ∈ Finset.range j, 2 * Real.exp 2 * Real.exp ((m : ℝ) - n)
      ≤ 4 * Real.exp 2 := by
    rw [← Finset.mul_sum]
    calc 2 * Real.exp 2 * ∑ m ∈ Finset.range j, Real.exp ((m : ℝ) - n)
        ≤ 2 * Real.exp 2 * 2 :=
          mul_le_mul_of_nonneg_left (sum_exp_sub_le hj) (by positivity)
      _ = 4 * Real.exp 2 := by ring
  have hB : ∑ m ∈ Finset.range j,
        60 * Real.exp 2 * (Real.exp (-(1 + θ)) * Real.exp (-(m : ℝ)))
      ≤ 120 * Real.exp 2 * Real.exp (-(1 + θ)) := by
    have hre : ∀ m : ℕ, 60 * Real.exp 2 * (Real.exp (-(1 + θ)) * Real.exp (-(m : ℝ)))
        = 60 * Real.exp 2 * Real.exp (-(1 + θ)) * Real.exp (-(m : ℝ)) := fun m => by ring
    rw [Finset.sum_congr rfl (fun m _ => hre m), ← Finset.mul_sum]
    calc 60 * Real.exp 2 * Real.exp (-(1 + θ)) * ∑ m ∈ Finset.range j, Real.exp (-(m : ℝ))
        ≤ 60 * Real.exp 2 * Real.exp (-(1 + θ)) * 2 :=
          mul_le_mul_of_nonneg_left (sum_exp_neg_nat_le j) (by positivity)
      _ = 120 * Real.exp 2 * Real.exp (-(1 + θ)) := by ring
  have hC : ∑ m ∈ Finset.range j, 2 * Real.exp 2 * blockWeightSize θ m ^ 2
      ≤ 4 * Real.exp 2 * (Real.exp 2 * Real.exp (-θ)) := by
    rw [← Finset.mul_sum]
    calc 2 * Real.exp 2 * ∑ m ∈ Finset.range j, blockWeightSize θ m ^ 2
        ≤ 2 * Real.exp 2 * (2 * Real.exp 2 * Real.exp (-θ)) :=
          mul_le_mul_of_nonneg_left (sum_blockWeightSize_sq_le θ j) (by positivity)
      _ = 4 * Real.exp 2 * (Real.exp 2 * Real.exp (-θ)) := by ring
  rw [hsplit]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum hblock) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith [hA, hB, hC]

theorem abs_sum_blockMean_sub_le_of_le (hX : IsSteinhausPrimeValues X μ) {s : ℂ} {θ σ K : ℝ}
    {n j : ℕ} (hθ3 : (5 : ℝ) ≤ θ) (hj : j ≤ n + 1) (hres : s.re = 1 / 2 + σ)
    (hσ0 : 0 ≤ σ) (hK0 : 0 ≤ K) (hsc : 14 + 2 * K ≤ Real.exp θ)
    (hσ : |σ| * Real.log (blockScale θ (n + 1)) ≤ K) :
    |(∑ m ∈ Finset.range j, blockMean X μ (blockCutoff θ n) s
        (fun p => ((p : ℕ) : ℂ) ^ (-s)) (primeBlockSub θ m)) - (j : ℝ)|
      ≤ 45 * √K + 120 * Real.exp 2 * Real.exp (-(1 + θ))
        + 4 * Real.exp (4 * K) * (Real.exp 2 * Real.exp (-θ)) := by
  have hθ0 : (0 : ℝ) ≤ θ := by linarith
  have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have he2u : Real.exp 2 ≤ 7.4 := by
    have hrw : Real.exp 2 = Real.exp 1 ^ (2 : ℕ) := by rw [← Real.exp_nat_mul]; ring_nf
    rw [hrw]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 : ℝ)]
  have hblock : ∀ m ∈ Finset.range j,
      |blockMean X μ (blockCutoff θ n) s (fun p => ((p : ℕ) : ℂ) ^ (-s))
          (primeBlockSub θ m) - 1|
        ≤ 15 * min (K * Real.exp ((m : ℝ) - n)) 1
          + Real.exp 2 * (60 * (Real.exp (-(1 + θ)) * Real.exp (-(m : ℝ))))
          + 2 * Real.exp (4 * K) * blockWeightSize θ m ^ 2 := by
    intro m hm
    have hmj : m < j := Finset.mem_range.1 hm
    have hmn : m ≤ n := by omega
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hmθ : (5 : ℝ) ≤ (m : ℝ) + θ := by linarith
    have hem0 : (0 : ℝ) < Real.exp ((m : ℝ) - n) := Real.exp_pos _
    have hem1 : Real.exp ((m : ℝ) - n) ≤ 1 := by
      refine Real.exp_le_one_iff.2 ?_
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith
    have hη0 : (0 : ℝ) ≤ K * Real.exp ((m : ℝ) - n) := by positivity
    have hηK : K * Real.exp ((m : ℝ) - n) ≤ K := by nlinarith
    have hd0 : (0 : ℝ) ≤ 60 * (Real.exp (-(1 + θ)) * Real.exp (-(m : ℝ))) := by positivity
    
    have hscm : (14 : ℝ) + 2 * (K * Real.exp ((m : ℝ) - n)) ≤ Real.exp ((m : ℝ) + θ) := by
      have hmt : Real.exp θ ≤ Real.exp ((m : ℝ) + θ) := Real.exp_le_exp.2 (by linarith)
      linarith
    have hbs0 : (0 : ℝ) < blockScale θ m := blockScale_pos θ m
    have hwn : ∀ p ∈ primeBlockSub θ m,
        ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) :=
      fun p _ => norm_sq_prime_cpow_neg p hres
    rcases le_or_gt (K * Real.exp ((m : ℝ) - n)) 1 with hcase | hcase
    · 
      have hmain := abs_blockMean_sub_one_le hX hmθ hmn hres hη0 hscm
        (sigma_le_mul_exp_sub θ σ K hσ)
      rw [sixty_div_log_blockScale] at hmain
      have hle2 : Real.exp (2 * (K * Real.exp ((m : ℝ) - n))) ≤ Real.exp 2 :=
        Real.exp_le_exp.2 (by linarith)
      have hlin := exp_sub_one_le_mul_exp (2 * (K * Real.exp ((m : ℝ) - n)))
      have hthird : 2 * Real.exp (4 * (K * Real.exp ((m : ℝ) - n))) / blockScale θ m
          ≤ 2 * Real.exp (4 * K) * blockWeightSize θ m ^ 2 := by
        rw [blockWeightSize_sq]
        have heq : 2 * Real.exp (4 * K) * (Real.exp 2 / blockScale θ m)
            = 2 * (Real.exp (4 * K) * Real.exp 2) / blockScale θ m := by ring
        rw [heq]
        refine div_le_div_of_nonneg_right ?_ hbs0.le
        have h4 : Real.exp (4 * (K * Real.exp ((m : ℝ) - n))) ≤ Real.exp (4 * K) :=
          Real.exp_le_exp.2 (by nlinarith)
        nlinarith [h4, he2, Real.exp_pos (4 * K)]
      rw [min_eq_left hcase]
      nlinarith [hmain, hle2, hlin, hη0, hd0, he2u, hthird]
    · 
      have hup := abs_blockMean_le_of_le hX hmθ hmn hres hσ0 hscm
        (sigma_le_mul_exp_sub θ σ K hσ) hwn
      rw [sixty_div_log_blockScale] at hup
      have habs : |blockMean X μ (blockCutoff θ n) s (fun p => ((p : ℕ) : ℂ) ^ (-s))
            (primeBlockSub θ m) - 1|
          ≤ |blockMean X μ (blockCutoff θ n) s (fun p => ((p : ℕ) : ℂ) ^ (-s))
            (primeBlockSub θ m)| + 1 := by
        have h := abs_sub (a := blockMean X μ (blockCutoff θ n) s
          (fun p => ((p : ℕ) : ℂ) ^ (-s)) (primeBlockSub θ m)) (b := (1 : ℝ))
        simpa using h
      have hthird : 2 * Real.exp (2 * (K * Real.exp ((m : ℝ) - n))) / blockScale θ m
          ≤ 2 * Real.exp (4 * K) * blockWeightSize θ m ^ 2 := by
        rw [blockWeightSize_sq]
        have heq : 2 * Real.exp (4 * K) * (Real.exp 2 / blockScale θ m)
            = 2 * (Real.exp (4 * K) * Real.exp 2) / blockScale θ m := by ring
        rw [heq]
        refine div_le_div_of_nonneg_right ?_ hbs0.le
        have h4 : Real.exp (2 * (K * Real.exp ((m : ℝ) - n))) ≤ Real.exp (4 * K) :=
          Real.exp_le_exp.2 (by nlinarith)
        nlinarith [h4, he2, Real.exp_pos (4 * K)]
      rw [min_eq_right hcase.le]
      nlinarith [hup, habs, hd0, he2, hthird]
  have hsplit : (∑ m ∈ Finset.range j, blockMean X μ (blockCutoff θ n) s
        (fun p => ((p : ℕ) : ℂ) ^ (-s)) (primeBlockSub θ m)) - (j : ℝ)
      = ∑ m ∈ Finset.range j, (blockMean X μ (blockCutoff θ n) s
        (fun p => ((p : ℕ) : ℂ) ^ (-s)) (primeBlockSub θ m) - 1) := by
    rw [Finset.sum_sub_distrib]
    simp
  have hA : ∑ m ∈ Finset.range j, 15 * min (K * Real.exp ((m : ℝ) - n)) 1 ≤ 45 * √K := by
    have hterm : ∀ m ∈ Finset.range j,
        15 * min (K * Real.exp ((m : ℝ) - n)) 1
          ≤ 15 * √K * Real.exp (((m : ℝ) - n) / 2) := by
      intro m _
      have h := min_one_le_sqrt (show (0 : ℝ) ≤ K * Real.exp ((m : ℝ) - n) by positivity)
      rw [Real.sqrt_mul hK0, sqrt_exp] at h
      nlinarith [h]
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.mul_sum]
    calc 15 * √K * ∑ m ∈ Finset.range j, Real.exp (((m : ℝ) - n) / 2)
        ≤ 15 * √K * 3 :=
          mul_le_mul_of_nonneg_left (sum_exp_half_sub_le hj) (by positivity)
      _ = 45 * √K := by ring
  have hB : ∑ m ∈ Finset.range j,
        Real.exp 2 * (60 * (Real.exp (-(1 + θ)) * Real.exp (-(m : ℝ))))
      ≤ 120 * Real.exp 2 * Real.exp (-(1 + θ)) := by
    have hre : ∀ m : ℕ, Real.exp 2 * (60 * (Real.exp (-(1 + θ)) * Real.exp (-(m : ℝ))))
        = 60 * Real.exp 2 * Real.exp (-(1 + θ)) * Real.exp (-(m : ℝ)) := fun m => by ring
    rw [Finset.sum_congr rfl (fun m _ => hre m), ← Finset.mul_sum]
    calc 60 * Real.exp 2 * Real.exp (-(1 + θ)) * ∑ m ∈ Finset.range j, Real.exp (-(m : ℝ))
        ≤ 60 * Real.exp 2 * Real.exp (-(1 + θ)) * 2 :=
          mul_le_mul_of_nonneg_left (sum_exp_neg_nat_le j) (by positivity)
      _ = 120 * Real.exp 2 * Real.exp (-(1 + θ)) := by ring
  have hC : ∑ m ∈ Finset.range j, 2 * Real.exp (4 * K) * blockWeightSize θ m ^ 2
      ≤ 4 * Real.exp (4 * K) * (Real.exp 2 * Real.exp (-θ)) := by
    rw [← Finset.mul_sum]
    calc 2 * Real.exp (4 * K) * ∑ m ∈ Finset.range j, blockWeightSize θ m ^ 2
        ≤ 2 * Real.exp (4 * K) * (2 * Real.exp 2 * Real.exp (-θ)) :=
          mul_le_mul_of_nonneg_left (sum_blockWeightSize_sq_le θ j) (by positivity)
      _ = 4 * Real.exp (4 * K) * (Real.exp 2 * Real.exp (-θ)) := by ring
  rw [hsplit]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum hblock) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith [hA, hB, hC]

lemma norm_cube_eq_rpow {u : ℂ} {a σ : ℝ} (ha : 0 < a)
    (hu : ‖u‖ ^ 2 = a ^ (-1 - 2 * σ)) :
    ‖u‖ ^ 3 = a ^ (-(3 / 2) - 3 * σ) := by
  have h1 := norm_eq_rpow_of_sq_eq ha hu
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, hu, h1, ← Real.rpow_add ha]
  congr 1
  ring

theorem sum_norm_cube_primeBlockSub_le {θ σ : ℝ} {m : ℕ} {w : Nat.Primes → ℂ}
    (hmθ : (3 : ℝ) ≤ (m : ℝ) + θ)
    (hσ : |σ| * Real.log (blockScale θ (m + 1)) ≤ 1)
    (hwn : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) :
    ∑ p ∈ primeBlockSub θ m, ‖w p‖ ^ 3
      ≤ Real.exp 3 * (8 * Real.log 4
          / (Real.sqrt (blockScale θ m) * Real.log (blockScale θ m))) := by
  have hx2 : (2 : ℝ) ≤ blockScale θ m := by
    rw [blockScale]
    have h1 : (1 : ℝ) ≤ Real.exp ((m : ℝ) + θ) := Real.one_le_exp (by linarith)
    calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      _ ≤ Real.exp (Real.exp ((m : ℝ) + θ)) := Real.exp_le_exp.2 h1
  have hxy : blockScale θ m ≤ blockScale θ (m + 1) := blockScale_mono θ (by omega)
  have hcube : ∀ p ∈ primeBlockSub θ m,
      ‖w p‖ ^ 3 = ((p : ℕ) : ℝ) ^ (-(3 / 2) - 3 * σ) := fun q hq =>
    norm_cube_eq_rpow (by exact_mod_cast q.2.pos) (hwn q hq)
  have hrw : ∑ p ∈ primeBlockSub θ m, ‖w p‖ ^ 3
      = ∑ p ∈ {p ∈ Finset.Ioc ⌊blockScale θ m⌋₊ ⌊blockScale θ (m + 1)⌋₊ | Nat.Prime p},
          (p : ℝ) ^ (-(3 / 2) - 3 * σ) := by
    rw [Finset.sum_congr rfl hcube, primeBlockSub, harperBlock, blockScale_rpow_inv_exp_one,
      sum_primesIcoSub _ _ fun q => (q : ℝ) ^ (-(3 / 2) - 3 * σ),
      filter_prime_Ioc_eq_primesIco]
  rw [hrw]
  exact sum_prime_Ioc_rpow_cube_le hx2 hxy hσ

theorem sum_norm_cube_primeBlockSub_le_of_le {θ σ η : ℝ} {m : ℕ} {w : Nat.Primes → ℂ}
    (hmθ : (3 : ℝ) ≤ (m : ℝ) + θ)
    (hσ : |σ| * Real.log (blockScale θ (m + 1)) ≤ η)
    (hwn : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) :
    ∑ p ∈ primeBlockSub θ m, ‖w p‖ ^ 3
      ≤ Real.exp (3 * η) * (8 * Real.log 4
          / (Real.sqrt (blockScale θ m) * Real.log (blockScale θ m))) := by
  have hx2 : (2 : ℝ) ≤ blockScale θ m := by
    rw [blockScale]
    have h1 : (1 : ℝ) ≤ Real.exp ((m : ℝ) + θ) := Real.one_le_exp (by linarith)
    calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      _ ≤ Real.exp (Real.exp ((m : ℝ) + θ)) := Real.exp_le_exp.2 h1
  have hxy : blockScale θ m ≤ blockScale θ (m + 1) := blockScale_mono θ (by omega)
  have hcube : ∀ p ∈ primeBlockSub θ m,
      ‖w p‖ ^ 3 = ((p : ℕ) : ℝ) ^ (-(3 / 2) - 3 * σ) := fun q hq =>
    norm_cube_eq_rpow (by exact_mod_cast q.2.pos) (hwn q hq)
  have hrw : ∑ p ∈ primeBlockSub θ m, ‖w p‖ ^ 3
      = ∑ p ∈ {p ∈ Finset.Ioc ⌊blockScale θ m⌋₊ ⌊blockScale θ (m + 1)⌋₊ | Nat.Prime p},
          (p : ℝ) ^ (-(3 / 2) - 3 * σ) := by
    rw [Finset.sum_congr rfl hcube, primeBlockSub, harperBlock, blockScale_rpow_inv_exp_one,
      sum_primesIcoSub _ _ fun q => (q : ℝ) ^ (-(3 / 2) - 3 * σ),
      filter_prime_Ioc_eq_primesIco]
  rw [hrw]
  exact sum_prime_Ioc_rpow_cube_le_of_le hx2 hxy hσ

lemma harperBlock_exp_seven_ge : (1096 : ℝ) ≤ Real.exp 7 := by
  have he : (2.7182 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  simpa using le_exp_natCast_of_le_pow (c := 2.7182) (k := 7)
    (by norm_num) he.le (by norm_num)

lemma harperBlock_exp_fourteen_ge : (1200000 : ℝ) ≤ Real.exp 14 := by
  have h7 := harperBlock_exp_seven_ge
  have hmul : Real.exp 7 * Real.exp 7 = Real.exp 14 := by
    rw [← Real.exp_add]
    norm_num
  nlinarith [h7, hmul]

lemma harperBlock_exp_eleven_ge : (29000 : ℝ) ≤ Real.exp 11 := by
  have he : (2.7182 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  simpa using le_exp_natCast_of_le_pow (c := 2.7182) (k := 11)
    (by norm_num) he.le (by norm_num)

lemma blockNum_margin {θ : ℝ} {m : ℕ} (hmθ : (14 : ℝ) ≤ (m : ℝ) + θ) (hθ0 : (0 : ℝ) ≤ θ) :
    457 * Real.exp 25 * ((m : ℝ) + 1) ^ 2
      ≤ Real.exp (5 / 64 * Real.exp ((m : ℝ) + θ)) := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hEbig : (1200000 : ℝ) ≤ Real.exp ((m : ℝ) + θ) :=
    le_trans harperBlock_exp_fourteen_ge (Real.exp_le_exp.2 hmθ)
  have hEm : Real.exp (m : ℝ) ≤ Real.exp ((m : ℝ) + θ) :=
    Real.exp_le_exp.2 (by linarith)
  have hhalf : 1 + (m : ℝ) / 2 ≤ Real.exp ((m : ℝ) / 2) := by
    linarith [Real.add_one_le_exp ((m : ℝ) / 2)]
  have hsq : (1 + (m : ℝ) / 2) ^ 2 ≤ Real.exp (m : ℝ) := by
    have hmul : Real.exp ((m : ℝ) / 2) * Real.exp ((m : ℝ) / 2) = Real.exp (m : ℝ) := by
      rw [← Real.exp_add]
      ring_nf
    nlinarith [hhalf, (Real.exp_pos ((m : ℝ) / 2)).le, hm0]
  
  have hm1 : (m : ℝ) + 1 ≤ Real.exp (m : ℝ) := by linarith [Real.add_one_le_exp (m : ℝ)]
  have h2m : Real.exp (m : ℝ) ^ 2 = Real.exp (2 * (m : ℝ)) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have h32 : Real.exp 7 * Real.exp 25 = Real.exp 32 := by
    rw [← Real.exp_add]
    norm_num
  have hlhs : 457 * Real.exp 25 * ((m : ℝ) + 1) ^ 2 ≤ Real.exp (32 + 2 * (m : ℝ)) := by
    have hsq' : ((m : ℝ) + 1) ^ 2 ≤ Real.exp (2 * (m : ℝ)) := by
      rw [← h2m]
      nlinarith [hm1, hm0]
    have h1 : (457 : ℝ) ≤ Real.exp 7 := le_trans (by norm_num) harperBlock_exp_seven_ge
    have hstep : 457 * Real.exp 25 ≤ Real.exp 7 * Real.exp 25 :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos 25).le
    calc 457 * Real.exp 25 * ((m : ℝ) + 1) ^ 2
        ≤ 457 * Real.exp 25 * Real.exp (2 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq' (by positivity)
      _ ≤ Real.exp 7 * Real.exp 25 * Real.exp (2 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le
      _ = Real.exp (32 + 2 * (m : ℝ)) := by rw [h32, ← Real.exp_add]
  refine le_trans hlhs (Real.exp_le_exp.2 ?_)
  nlinarith [hEbig, hEm, hsq, hm0, sq_nonneg ((m : ℝ) - 1000)]

end RMF
end HarperUnit93
