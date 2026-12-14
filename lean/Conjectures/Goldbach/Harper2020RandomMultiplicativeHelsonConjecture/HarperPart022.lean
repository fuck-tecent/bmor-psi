import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart020

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.Probability.RademacherWindowComparison -/
section HarperUnit101
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℂ} {μ : Measure Ω}

lemma memLp_two_localLogAdd_tiltedMeasure (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : ℂ} (hw : ‖w‖ ≤ 1 / 5) :
    MemLp (fun ω => localLogAdd w (X (p : ℕ) ω)) 2
      (tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ) := by
  have hmeas : Measurable (fun ω => localLogAdd w (X (p : ℕ) ω)) :=
    (measurable_localLogAdd w).comp (hX.measurable (p : ℕ) p.2)
  exact (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2
    (integrable_localLogAdd_sq_tiltedMeasure hX y hs hp hw)

lemma sq_integral_localLogAdd_le_integral_mul_self (hX : IsRademacherPrimeValues X μ) (y : ℕ)
    {s : ℂ} (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 5) :
    (∫ ω, localLogAdd w (X (p : ℕ) ω)
        ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ)) ^ 2
      ≤ ∫ ω, localLogAdd w (X (p : ℕ) ω) * localLogAdd w (X (p : ℕ) ω)
        ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ) := by
  have := isProbabilityMeasure_tiltedMeasure_rademacher hX y hs
  exact sq_integral_le_integral_mul_self (memLp_two_localLogAdd_tiltedMeasure hX y hs hp hw)

lemma abs_integral_localLogAdd_tiltedMeasure_le' (hX : IsRademacherPrimeValues X μ) (y : ℕ)
    {s : ℂ} (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 5) (ha : ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 5) :
    |(∫ ω, localLogAdd w (X (p : ℕ) ω)
        ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ))|
      ≤ 12 / 5 * ‖w‖ := by
  have h := abs_integral_localLogAdd_tiltedMeasure_le hX y hs hp hw
  have hw0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg w
  nlinarith [mul_nonneg (norm_nonneg (((p : ℕ) : ℂ) ^ (-s))) hw0]

lemma integral_localLogAdd_sq_tiltedMeasure_le (hX : IsRademacherPrimeValues X μ) (y : ℕ)
    {s : ℂ} (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 5) :
    (∫ ω, localLogAdd w (X (p : ℕ) ω) ^ 2
        ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ))
      ≤ (12 / 5 : ℝ) ^ 2 * ‖w‖ ^ 2 := by
  have h := abs_integral_localLogAdd_sq_tiltedMeasure_sub_le hX y hs hp hw
  have hw0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg w
  have hre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  rw [abs_le] at h hre
  nlinarith [h.2, hre.1, hre.2, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 5 - ‖w‖) (sq_nonneg ‖w‖)]

noncomputable def blockThirdConstAdd : ℝ :=
  (11 / 5 : ℝ) ^ 3 + 4 * (absMomentConst 3 * (12 / 5 : ℝ) ^ 3 + (12 / 5 : ℝ) ^ 3)

theorem integral_abs_cube_matching_localLogAdd_le {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {Y : Ω' → ℝ} (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : ℂ} (hw : ‖w‖ ≤ 1 / 5)
    (ha : ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 5) (hYm : Measurable Y)
    (hlaw : Q.map Y = gaussianReal
      (∫ ω, localLogAdd w (X (p : ℕ) ω)
        ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ))
      (matchingVar
        (∫ ω, localLogAdd w (X (p : ℕ) ω)
          ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ))
        (∫ ω, localLogAdd w (X (p : ℕ) ω) * localLogAdd w (X (p : ℕ) ω)
          ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ)))) :
    ∫ ω, |Y ω| ^ 3 ∂Q
      ≤ 4 * (absMomentConst 3 * (12 / 5 : ℝ) ^ 3 + (12 / 5 : ℝ) ^ 3) * ‖w‖ ^ 3 := by
  set Pt := tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ with hPt
  set m₁ : ℝ := ∫ ω, localLogAdd w (X (p : ℕ) ω) ∂Pt with hm₁
  set m₂ : ℝ := ∫ ω, localLogAdd w (X (p : ℕ) ω) * localLogAdd w (X (p : ℕ) ω) ∂Pt with hm₂
  have hw0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg _
  have hcs : m₁ ^ 2 ≤ m₂ := sq_integral_localLogAdd_le_integral_mul_self hX y hs hp hw
  have hmean : |m₁| ≤ 12 / 5 * ‖w‖ := abs_integral_localLogAdd_tiltedMeasure_le' hX y hs hp hw ha
  have hmean₃ : |m₁| ^ 3 ≤ (12 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by
    calc |m₁| ^ 3 ≤ (12 / 5 * ‖w‖) ^ 3 := pow_le_pow_left₀ (abs_nonneg m₁) hmean 3
      _ = (12 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by ring
  have hsq : m₂ ≤ (12 / 5 * ‖w‖) ^ 2 := by
    have h := integral_localLogAdd_sq_tiltedMeasure_le hX y hs hp hw
    have hpow : (∫ ω, localLogAdd w (X (p : ℕ) ω) ^ 2 ∂Pt) = m₂ := by
      rw [hm₂]; simp only [pow_two]
    rw [hpow] at h
    calc m₂ ≤ (12 / 5 : ℝ) ^ 2 * ‖w‖ ^ 2 := h
      _ = (12 / 5 * ‖w‖) ^ 2 := by ring
  have hroot : √m₂ ≤ 12 / 5 * ‖w‖ := by
    refine le_trans (Real.sqrt_le_sqrt hsq) ?_
    rw [Real.sqrt_sq (by positivity)]
  have hroot₃ : √m₂ ^ 3 ≤ (12 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by
    calc √m₂ ^ 3 ≤ (12 / 5 * ‖w‖) ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 3
      _ = (12 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by ring
  refine le_trans (integral_abs_cube_of_hasLaw_matching hYm hcs hlaw) ?_
  have hc := absMomentConst_nonneg 3
  nlinarith [hroot₃, hmean₃]

theorem third_moment_add_matching_leAdd {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {Y : Ω' → ℝ} (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re)
    {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : ℂ} (hw : ‖w‖ ≤ 1 / 5)
    (ha : ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 5) (hYm : Measurable Y)
    (hlaw : Q.map Y = gaussianReal
      (∫ ω, localLogAdd w (X (p : ℕ) ω)
        ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ))
      (matchingVar
        (∫ ω, localLogAdd w (X (p : ℕ) ω)
          ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ))
        (∫ ω, localLogAdd w (X (p : ℕ) ω) * localLogAdd w (X (p : ℕ) ω)
          ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ)))) :
    (∫ ω, |localLogAdd w (X (p : ℕ) ω)| ^ 3
        ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ))
      + ∫ ω, |Y ω| ^ 3 ∂Q ≤ blockThirdConstAdd * ‖w‖ ^ 3 := by
  have hξ := integral_abs_localLogAdd_cube_tiltedMeasure_le hX y hs hp hw
  have hG := integral_abs_cube_matching_localLogAdd_le hX y hs hp hw ha hYm hlaw
  unfold blockThirdConstAdd
  nlinarith [hξ, hG]

noncomputable def primeMeanAdd (X : ℕ → Ω → ℂ) (μ : Measure Ω) (y : ℕ) (s : ℂ)
    (w : Nat.Primes → ℂ) (p : Nat.Primes) : ℝ :=
  ∫ ω, localLogAdd (w p) (X (p : ℕ) ω)
    ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ)

noncomputable def primeMoment₂Add (X : ℕ → Ω → ℂ) (μ : Measure Ω) (y : ℕ) (s : ℂ)
    (w : Nat.Primes → ℂ) (p : Nat.Primes) : ℝ :=
  max (∫ ω, localLogAdd (w p) (X (p : ℕ) ω) * localLogAdd (w p) (X (p : ℕ) ω)
        ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ))
    (primeMeanAdd X μ y s w p ^ 2)

lemma sq_primeMeanAdd_le (X : ℕ → Ω → ℂ) (μ : Measure Ω) (y : ℕ) (s : ℂ)
    (w : Nat.Primes → ℂ) (p : Nat.Primes) :
    primeMeanAdd X μ y s w p ^ 2 ≤ primeMoment₂Add X μ y s w p := le_max_right _ _

lemma primeMoment₂Add_eq_of_le (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : Nat.Primes → ℂ}
    (hw : ‖w p‖ ≤ 1 / 5) :
    primeMoment₂Add X μ y s w p
      = ∫ ω, localLogAdd (w p) (X (p : ℕ) ω) * localLogAdd (w p) (X (p : ℕ) ω)
          ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ) :=
  max_eq_left (sq_integral_localLogAdd_le_integral_mul_self hX y hs hp hw)

lemma blockMatchedVarAdd_eq_sum (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) {B : Finset Nat.Primes} (hB : B ⊆ primesBelowSub y) {w : Nat.Primes → ℂ}
    (hw : ∀ p ∈ B, ‖w p‖ ≤ 1 / 5) :
    blockMatchedVarAdd X μ y s w B
      = ∑ p ∈ B, matchingVar (primeMeanAdd X μ y s w p) (primeMoment₂Add X μ y s w p) := by
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [primeMoment₂Add_eq_of_le hX y hs (hB hp) (hw p hp)]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω =>
    pow_two (localLogAdd (w p) (X (p : ℕ) ω)))

theorem sum_third_moment_blockAdd_le {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {G : Nat.Primes → Ω' → ℝ} (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) {B : Finset Nat.Primes} (hB : B ⊆ primesBelowSub y) {w : Nat.Primes → ℂ}
    (hw : ∀ p ∈ B, ‖w p‖ ≤ 1 / 5) (ha : ∀ p ∈ B, ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 5)
    (hGm : ∀ p, Measurable (G p))
    (hGlaw : ∀ p ∈ B, Q.map (G p) = gaussianReal
      (∫ ω, localLogAdd (w p) (X (p : ℕ) ω)
        ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ))
      (matchingVar
        (∫ ω, localLogAdd (w p) (X (p : ℕ) ω)
          ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ))
        (∫ ω, localLogAdd (w p) (X (p : ℕ) ω) * localLogAdd (w p) (X (p : ℕ) ω)
          ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ)))) :
    (∑ p ∈ B, ((∫ ω, |localLogAdd (w p) (X (p : ℕ) ω)| ^ 3
        ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ))
        + ∫ ω, |G p ω| ^ 3 ∂Q))
      ≤ blockThirdConstAdd * ∑ p ∈ B, ‖w p‖ ^ 3 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p hp =>
    third_moment_add_matching_leAdd hX y hs (hB hp) (hw p hp) (ha p hp) (hGm p) (hGlaw p hp)

theorem iIndepFun_blockSumAdd_tiltedMeasure (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) (θ : ℝ) (w : Nat.Primes → ℂ) :
    iIndepFun (fun m ω => ∑ p ∈ primeBlockSub θ m, localLogAdd (w p) (X (p : ℕ) ω))
      (tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ) :=
  iIndepFun_finsetSum_of_pairwiseDisjoint
    (fun p => (measurable_localLogAdd (w p)).comp (hX.measurable (p : ℕ) p.2))
    (iIndepFun_localLogAdd_tiltedMeasure_rademacher hX y hs w) (pairwise_disjoint_primeBlockSub θ)

noncomputable def blockGaussMeanAddAt (X : ℕ → Ω → ℂ) (μ : Measure Ω) (θ : ℝ) (y n : ℕ) (s : ℂ)
    (w : Nat.Primes → ℂ) (m : ℕ) : ℝ :=
  if m ≤ n then blockMeanAdd X μ y s w (primeBlockSub θ m) else 0

noncomputable def blockGaussVarAddAt (X : ℕ → Ω → ℂ) (μ : Measure Ω) (θ : ℝ) (y n : ℕ) (s : ℂ)
    (w : Nat.Primes → ℂ) (m : ℕ) : ℝ≥0 :=
  if m ≤ n then blockMatchedVarAdd X μ y s w (primeBlockSub θ m) else 1

@[simp]
lemma blockGaussMeanAddAt_of_le {X : ℕ → Ω → ℂ} {μ : Measure Ω} {θ : ℝ} {y n : ℕ} {s : ℂ}
    {w : Nat.Primes → ℂ} {m : ℕ} (hm : m ≤ n) :
    blockGaussMeanAddAt X μ θ y n s w m = blockMeanAdd X μ y s w (primeBlockSub θ m) :=
  if_pos hm

@[simp]
lemma blockGaussVarAddAt_of_le {X : ℕ → Ω → ℂ} {μ : Measure Ω} {θ : ℝ} {y n : ℕ} {s : ℂ}
    {w : Nat.Primes → ℂ} {m : ℕ} (hm : m ≤ n) :
    blockGaussVarAddAt X μ θ y n s w m = blockMatchedVarAdd X μ y s w (primeBlockSub θ m) :=
  if_pos hm

theorem integrable_localLogAdd_mul_self_tiltedMeasure (hX : IsRademacherPrimeValues X μ) (y : ℕ)
    {s : ℂ} (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 5) :
    Integrable (fun ω => localLogAdd w (X (p : ℕ) ω) * localLogAdd w (X (p : ℕ) ω))
      (tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ) := by
  have h := integrable_localLogAdd_sq_tiltedMeasure hX y hs hp hw
  simpa only [pow_two] using h

lemma coe_blockMatchedVarAdd (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re)
    {B : Finset Nat.Primes} (hB : B ⊆ primesBelowSub y) {w : Nat.Primes → ℂ}
    (hw : ∀ p ∈ B, ‖w p‖ ≤ 1 / 5) :
    ((blockMatchedVarAdd X μ y s w B : ℝ≥0) : ℝ)
      = ∑ p ∈ B, ((∫ ω, localLogAdd (w p) (X (p : ℕ) ω) ^ 2
            ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ))
          - (∫ ω, localLogAdd (w p) (X (p : ℕ) ω)
            ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ)) ^ 2) := by
  rw [blockMatchedVarAdd, NNReal.coe_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hcs := sq_integral_localLogAdd_le_integral_mul_self hX y hs (hB hp) (hw p hp)
  have hpow : (∫ ω, localLogAdd (w p) (X (p : ℕ) ω) ^ 2
      ∂(tiltedMeasure (fun ω => squarefreeExtension fun q => X q ω) y s μ))
      = ∫ ω, localLogAdd (w p) (X (p : ℕ) ω) * localLogAdd (w p) (X (p : ℕ) ω)
          ∂(tiltedMeasure (fun ω => squarefreeExtension fun q => X q ω) y s μ) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω =>
      pow_two (localLogAdd (w p) (X (p : ℕ) ω)))
  rw [hpow]
  exact coe_matchingVar hcs

theorem abs_coe_blockMatchedVarAdd_sub_le (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) {B : Finset Nat.Primes} (hB : B ⊆ primesBelowSub y) {w : Nat.Primes → ℂ}
    (hw : ∀ p ∈ B, ‖w p‖ ≤ 1 / 5) :
    |((blockMatchedVarAdd X μ y s w B : ℝ≥0) : ℝ) - ∑ p ∈ B, (w p).re ^ 2|
      ≤ ∑ p ∈ B, (42 * ‖w p‖ ^ 3
          + 48 * ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2 * ‖w p‖ ^ 2) := by
  rw [coe_blockMatchedVarAdd hX y hs hB hw]
  exact abs_blockVarAdd_sub_le hX y hs hB hw

lemma sum_norm_cube_primeBlockSub_le_of_nine {θ σ : ℝ} {m : ℕ} {w : Nat.Primes → ℂ}
    (hmθ : (9 : ℝ) ≤ (m : ℝ) + θ)
    (hσ : |σ| * Real.log (blockScale θ (m + 1)) ≤ 1)
    (hwn : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) :
    ∑ p ∈ primeBlockSub θ m, ‖w p‖ ^ 3 ≤ 1 / 1000 := by
  have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he9 : (1000 : ℝ) ≤ Real.exp 9 := by
    simpa using le_exp_natCast_of_le_pow (c := 2.7) (k := 9) (by norm_num) he1.le (by norm_num)
  have hexp : (1000 : ℝ) ≤ Real.exp ((m : ℝ) + θ) := he9.trans (Real.exp_le_exp.2 hmθ)
  
  have hroot0 : (0 : ℝ) < √(blockScale θ m) := Real.sqrt_pos.2 (blockScale_pos θ m)
  have hroot : (1000 : ℝ) ≤ √(blockScale θ m) := by
    have h := blockWeightSize_le_of_le (θ := θ) (η := 0) (j := m) (by simpa using by linarith)
    rw [Real.exp_zero] at h
    rw [div_le_div_iff₀ hroot0 (by norm_num)] at h
    linarith
  
  have hlog : (1000 : ℝ) ≤ Real.log (blockScale θ m) := by
    rw [log_blockScale]
    exact hexp
  have hden : (1000000 : ℝ) ≤ √(blockScale θ m) * Real.log (blockScale θ m) := by
    nlinarith
  have hl40 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hnum : Real.exp 3 * (8 * Real.log 4) ≤ 1000 := by
    have h3 : Real.exp 3 ≤ 21 := by
      simpa using exp_natCast_le_of_pow_le (c := 2.7182818286) (k := 3)
        (by linarith [Real.exp_one_lt_d9]) (by norm_num)
    have hl4 : Real.log 4 ≤ 1.4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    nlinarith [Real.exp_pos (3 : ℝ)]
  have hd0 : (0 : ℝ) < √(blockScale θ m) * Real.log (blockScale θ m) :=
    mul_pos hroot0 (by linarith)
  refine (sum_norm_cube_primeBlockSub_le (by linarith : (3 : ℝ) ≤ (m : ℝ) + θ) hσ hwn).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hd0]
  linarith

theorem exists_blockMatchedVarAdd_concrete_top :
    ∃ Tsh > 0,
      ∀ (Ω : Type*) [MeasurableSpace Ω] (X : ℕ → Ω → ℂ) (μ : Measure Ω),
        IsRademacherPrimeValues X μ →
      ∀ (θ σ η : ℝ) (m y : ℕ) (s u : ℂ) (w : Nat.Primes → ℂ),
      0 < s.re → s.re = 1 / 2 + σ → u.re = 1 / 2 + σ →
      (9 : ℝ) ≤ (m : ℝ) + θ → 0 ≤ θ → 0 ≤ η → η ≤ 1 / 10 →
      |σ| * Real.log (blockScale θ (m + 1)) ≤ η →
      0 < 2 * u.im → (2 * u.im) ^ 2 ≤ Real.exp ((m : ℝ) + θ) →
      Tsh ≤ 2 * u.im * Real.exp ((m : ℝ) + θ) →
      (∀ p ∈ primeBlockSub θ m, w p = ((p : ℕ) : ℂ) ^ (-u)) →
      primeBlockSub θ m ⊆ primesBelowSub y →
      1 / 8 ≤ 2 * ((blockMatchedVarAdd X μ y s w (primeBlockSub θ m) : ℝ≥0) : ℝ)
        ∧ 2 * ((blockMatchedVarAdd X μ y s w (primeBlockSub θ m) : ℝ≥0) : ℝ) ≤ 9 := by
  obtain ⟨Tsh, hTsh0, hbr⟩ := exists_sum_re_cpow_neg_sq_primeBlockSub_bounds
  refine ⟨Tsh, hTsh0, ?_⟩
  intro Ω _ X μ hX θ σ η m y s u w hs hres hu hmθ hθ hη hη' hσ hτ hτ2 hTsh hwv hB
  have hm3 : (3 : ℝ) ≤ (m : ℝ) + θ := by linarith
  have hσ1 : |σ| * Real.log (blockScale θ (m + 1)) ≤ 1 := by linarith
  
  have hwn : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) := fun p hp => by
    rw [hwv p hp]
    exact norm_sq_prime_cpow_neg p hu
  have han : ∀ p ∈ primeBlockSub θ m,
      ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) := fun p _ =>
    norm_sq_prime_cpow_neg p hres
  have hw5 : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ≤ 1 / 5 := fun p hp => by
    rw [hwv p hp]
    exact norm_prime_cpow_le_fifth hm3 hu hσ1 hp
  
  have hcube := sum_norm_cube_primeBlockSub_le_of_nine hmθ hσ1 hwn
  have hterm : ∀ p ∈ primeBlockSub θ m,
      42 * ‖w p‖ ^ 3 + 48 * ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2 * ‖w p‖ ^ 2
        ≤ 52 * ‖w p‖ ^ 3 := fun p hp => by
    have heq : ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2 = ‖w p‖ ^ 2 := by rw [han p hp, hwn p hp]
    have h5 := hw5 p hp
    have h0 : (0 : ℝ) ≤ ‖w p‖ := norm_nonneg _
    rw [heq]
    nlinarith [mul_nonneg (mul_nonneg h0 h0) h0, pow_nonneg h0 3]
  have herr : (∑ p ∈ primeBlockSub θ m,
      (42 * ‖w p‖ ^ 3 + 48 * ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2 * ‖w p‖ ^ 2)) ≤ 52 / 1000 := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    linarith
  
  have hsum : (∑ p ∈ primeBlockSub θ m, (w p).re ^ 2)
      = ∑ p ∈ primeBlockSub θ m, ((((p : ℕ) : ℂ)) ^ (-u)).re ^ 2 :=
    Finset.sum_congr rfl fun p hp => by rw [hwv p hp]
  obtain ⟨hlo, hhi⟩ := hbr θ σ η m u hu hmθ hθ hη hη' hσ hτ hτ2 hTsh
  have hgap := abs_coe_blockMatchedVarAdd_sub_le hX y hs hB hw5
  rw [abs_le] at hgap
  rw [hsum] at hgap
  constructor <;> linarith [hgap.1, hgap.2]

lemma blockThirdConstAdd_pos : 0 < blockThirdConstAdd := by
  unfold blockThirdConstAdd
  have := absMomentConst_nonneg 3
  positivity

lemma blockThirdConstAdd_le : blockThirdConstAdd ≤ 200 := by
  have h := absMomentConst_three_le
  have h0 := absMomentConst_nonneg 3
  rw [blockThirdConstAdd]
  nlinarith [h, h0]

noncomputable def blockTAdd (θ : ℝ) (m : ℕ) : ℝ :=
  blockThirdConstAdd * (Real.exp 3 * (8 * Real.log 4
    / (Real.sqrt (blockScale θ m) * Real.log (blockScale θ m))))

lemma blockTAdd_pos {θ : ℝ} {m : ℕ} (hθ : (0 : ℝ) < Real.log (blockScale θ m)) :
    0 < blockTAdd θ m := by
  have hs : (0 : ℝ) < Real.sqrt (blockScale θ m) := Real.sqrt_pos.2 (blockScale_pos θ m)
  have hl4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  unfold blockTAdd
  have := blockThirdConstAdd_pos
  positivity

lemma blockThirdConstAdd_mul_sum_le {θ σ : ℝ} {m : ℕ} {w : Nat.Primes → ℂ}
    (hmθ : (3 : ℝ) ≤ (m : ℝ) + θ)
    (hσ : |σ| * Real.log (blockScale θ (m + 1)) ≤ 1)
    (hwn : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) :
    blockThirdConstAdd * ∑ p ∈ primeBlockSub θ m, ‖w p‖ ^ 3 ≤ blockTAdd θ m := by
  rw [blockTAdd]
  exact mul_le_mul_of_nonneg_left (sum_norm_cube_primeBlockSub_le hmθ hσ hwn)
    blockThirdConstAdd_pos.le

lemma blockNumAdd_le {θ : ℝ} {m : ℕ} {V : ℝ} (hmθ : (14 : ℝ) ≤ (m : ℝ) + θ)
    (hθ0 : (0 : ℝ) ≤ θ) (hV : 1 / 16 ≤ V) :
    (450 + 4 / Real.sqrt (2 * Real.pi * V)) * blockTAdd θ m ^ (1 / 4 : ℝ)
      ≤ blockEps θ m * blockQ θ m := by
  have hexp3 : Real.exp 3 ≤ 21 := by
    simpa using exp_natCast_le_of_pow_le (c := 2.7182818286) (k := 3)
      (by linarith [Real.exp_one_lt_d9]) (by norm_num)
  have hexp30 : (0 : ℝ) < Real.exp 3 := Real.exp_pos _
  have hlog4 : 8 * Real.log 4 ≤ 12 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast
      ring
    rw [h4]
    linarith [Real.log_two_lt_d9]
  have hlog40 : (0 : ℝ) ≤ 8 * Real.log 4 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    linarith
  have hlogpos : (0 : ℝ) < Real.log (blockScale θ m) := by
    rw [log_blockScale]
    exact Real.exp_pos _
  rw [blockEps, blockQ, blockWindow]
  refine blockNum_le_of_le (Kb := blockThirdConstAdd * (Real.exp 3 * (8 * Real.log 4)))
    hmθ hθ0 hV (blockTAdd_pos hlogpos).le
    (mul_nonneg blockThirdConstAdd_pos.le (mul_nonneg hexp30.le hlog40)) ?_ ?_
  · 
    have hA : Real.exp 3 * (8 * Real.log 4) ≤ 21 * 12 :=
      mul_le_mul hexp3 hlog4 hlog40 (by norm_num)
    have hA0 : (0 : ℝ) ≤ Real.exp 3 * (8 * Real.log 4) := mul_nonneg hexp30.le hlog40
    have h1 : blockThirdConstAdd * (Real.exp 3 * (8 * Real.log 4)) ≤ 50400 := by
      calc blockThirdConstAdd * (Real.exp 3 * (8 * Real.log 4))
          ≤ 200 * (Real.exp 3 * (8 * Real.log 4)) :=
            mul_le_mul_of_nonneg_right blockThirdConstAdd_le hA0
        _ ≤ 200 * (21 * 12) := mul_le_mul_of_nonneg_left hA (by norm_num)
        _ = 50400 := by norm_num
    have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (1000000 : ℝ) ≤ Real.exp 14 := by
      simpa using le_exp_natCast_of_le_pow (c := 2.718) (k := 14)
        (by norm_num) he1.le (by norm_num)
    have h3 : Real.exp 14 ≤ Real.exp 100 := Real.exp_le_exp.2 (by norm_num)
    linarith
  · rw [blockTAdd]
    apply le_of_eq
    ring

noncomputable def blockThirdConstAdd₂ : ℝ :=
  2 * ((11 / 5 : ℝ) ^ 3 + 4 * (absMomentConst 3 * (11 / 5 : ℝ) ^ 3 + (18 / 5 : ℝ) ^ 3))

lemma blockThirdConstAdd₂_pos : 0 < blockThirdConstAdd₂ := by
  unfold blockThirdConstAdd₂
  have := absMomentConst_nonneg 3
  positivity

lemma blockThirdConstAdd₂_le_blockThirdConst₂ : blockThirdConstAdd₂ ≤ blockThirdConst₂ := by
  rw [blockThirdConstAdd₂, blockThirdConst₂]
  norm_num

noncomputable def blockTAdd₂ (θ : ℝ) (m : ℕ) : ℝ :=
  blockThirdConstAdd₂ * (Real.exp 3 * (8 * Real.log 4
    / (Real.sqrt (blockScale θ m) * Real.log (blockScale θ m))))

lemma blockTAdd₂_pos {θ : ℝ} {m : ℕ} (hθ : (0 : ℝ) < Real.log (blockScale θ m)) :
    0 < blockTAdd₂ θ m := by
  have hs : (0 : ℝ) < Real.sqrt (blockScale θ m) := Real.sqrt_pos.2 (blockScale_pos θ m)
  have hl4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  unfold blockTAdd₂
  have := blockThirdConstAdd₂_pos
  positivity

lemma blockNumAdd₂_le {θ : ℝ} {m : ℕ} {V₁ V₂ : ℝ} (hmθ : (14 : ℝ) ≤ (m : ℝ) + θ)
    (hθ0 : (0 : ℝ) ≤ θ) (hV₁ : 1 / 16 ≤ V₁) (hV₂ : 1 / 16 ≤ V₂) :
    (3600 + 4 / Real.sqrt (2 * Real.pi * V₁) + 4 / Real.sqrt (2 * Real.pi * V₂))
        * blockTAdd₂ θ m ^ (1 / 4 : ℝ)
      ≤ blockEps θ m * blockQ₂ θ m := by
  have hlogpos : (0 : ℝ) < Real.log (blockScale θ m) := by
    rw [log_blockScale]
    exact Real.exp_pos _
  have hs : (0 : ℝ) < Real.sqrt (blockScale θ m) := Real.sqrt_pos.2 (blockScale_pos θ m)
  have hl4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [blockEps, blockQ₂, blockWindow]
  refine blockNum₂_le hmθ hθ0 hV₁ hV₂ (blockTAdd₂_pos hlogpos).le ?_
  rw [blockTAdd₂]
  exact mul_le_mul_of_nonneg_right blockThirdConstAdd₂_le_blockThirdConst₂ (by positivity)

set_option maxHeartbeats 1800000 in

theorem abs_blockMeanAdd_le (hX : IsRademacherPrimeValues X μ) {s : ℂ} {θ σ η : ℝ} {m n y : ℕ}
    {w : Nat.Primes → ℂ} (hmθ : (3 : ℝ) ≤ (m : ℝ) + θ) (hmn : m ≤ n)
    (hy : blockCutoff θ n ≤ y)
    (hres : s.re = 1 / 2 + σ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hσ : |σ| * Real.log (blockScale θ (m + 1)) ≤ η)
    (hwn : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) :
    |blockMeanAdd X μ y s w (primeBlockSub θ m)|
      ≤ 3 * (Real.exp (2 * η) * (1 + 60 / Real.log (blockScale θ (m + 1)))) := by
  have hσ1 : |σ| * Real.log (blockScale θ (m + 1)) ≤ 1 := le_trans hσ hη1
  have hsre : 0 < s.re := re_pos_of_block hmθ hres hσ1
  have hB := primeBlockSub_subset_primesBelowSub_of_le hmn hy
  have hκ0 : (0 : ℝ) < blockWeightSize θ m := blockWeightSize_pos θ m
  have hκ : blockWeightSize θ m ≤ 1 / 1000 := blockWeightSize_le hmθ
  have han : ∀ p ∈ primeBlockSub θ m,
      ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) := fun p _ =>
    norm_sq_prime_cpow_neg p hres
  have haw : ∀ p ∈ primeBlockSub θ m, ‖((p : ℕ) : ℂ) ^ (-s)‖ = ‖w p‖ := fun p hp => by
    have h : ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2 = ‖w p‖ ^ 2 := by rw [han p hp, hwn p hp]
    have h1 := Real.sqrt_sq (norm_nonneg (((p : ℕ) : ℂ) ^ (-s)))
    have h2 := Real.sqrt_sq (norm_nonneg (w p))
    rw [← h1, ← h2, h]
  have hwκ : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ≤ blockWeightSize θ m := fun p hp =>
    norm_le_of_mem_primeBlockSub hσ1 hp (hwn p hp)
  have hw5 : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ≤ 1 / 5 := fun p hp =>
    le_trans (hwκ p hp) (by linarith)
  
  have hblk := abs_sum_rpow_primeBlockSub_sub_one_le θ σ η m hmθ hη0 hσ
  set S : ℝ := ∑ p ∈ primeBlockSub θ m, ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) with hSdef
  set L : ℝ := Real.log (blockScale θ (m + 1)) with hLdef
  have hL0 : (0 : ℝ) < L := by
    rw [hLdef, log_blockScale]
    exact Real.exp_pos _
  have hS0 : (0 : ℝ) ≤ S := Finset.sum_nonneg fun p _ => Real.rpow_nonneg (by positivity) _
  have hSle : S ≤ Real.exp (2 * η) * (1 + 60 / L) := by
    rw [abs_le] at hblk
    have h60 : (0 : ℝ) ≤ 60 / L := by positivity
    nlinarith [hblk.2, Real.exp_pos (2 * η)]
  
  have hmain : |∑ p ∈ primeBlockSub θ m,
      (2 * (((p : ℕ) : ℂ) ^ (-s)).re * (w p).re - ((w p) ^ 2).re / 2)| ≤ 5 / 2 * S := by
    rw [hSdef, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    have h0 : (0 : ℝ) ≤ ‖w p‖ := norm_nonneg _
    have hare : |(((p : ℕ) : ℂ) ^ (-s)).re| ≤ ‖w p‖ := by
      rw [← haw p hp]
      exact Complex.abs_re_le_norm _
    have hwre : |(w p).re| ≤ ‖w p‖ := Complex.abs_re_le_norm _
    have hsq : |((w p) ^ 2).re| ≤ ‖w p‖ ^ 2 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_pow]
    have h1 : |2 * (((p : ℕ) : ℂ) ^ (-s)).re * (w p).re| ≤ 2 * ‖w p‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_two]
      nlinarith [abs_nonneg (((p : ℕ) : ℂ) ^ (-s)).re, abs_nonneg (w p).re]
    have h2 : |((w p) ^ 2).re / 2| ≤ ‖w p‖ ^ 2 / 2 := by
      rw [abs_div, abs_two]
      linarith
    rw [← hwn p hp]
    exact (abs_sub _ _).trans (by linarith)
  
  have herr : (∑ p ∈ primeBlockSub θ m,
      (36 * ‖w p‖ ^ 3 + 2 * ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 3 * ‖w p‖)) ≤ 37 / 1000 * S := by
    rw [hSdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have h0 : (0 : ℝ) ≤ ‖w p‖ := norm_nonneg _
    have hk := hwκ p hp
    have hk1 : ‖w p‖ ≤ 1 / 1000 := le_trans hk hκ
    rw [haw p hp, ← hwn p hp]
    nlinarith [pow_nonneg h0 2, pow_nonneg h0 3, mul_nonneg h0 h0]
  have hgap := abs_blockMeanAdd_sub_sum_le hX y hsre hB hw5
  rw [abs_le] at hgap hmain ⊢
  have hpos : (0 : ℝ) < Real.exp (2 * η) * (1 + 60 / L) := by
    have : (0 : ℝ) < 60 / L := by positivity
    have := Real.exp_pos (2 * η)
    nlinarith
  constructor <;> nlinarith [hgap.1, hgap.2, hmain.1, hmain.2, hSle, hS0, herr]

theorem blockQAdd_le_measure (hX : IsRademacherPrimeValues X μ) {θ σ η : ℝ} {m n y : ℕ}
    {s : ℂ} {w : Nat.Primes → ℂ} {M : ℝ}
    (hmθ : (14 : ℝ) ≤ (m : ℝ) + θ) (hmn : m ≤ n)
    (hy : blockCutoff θ n ≤ y) (hres : s.re = 1 / 2 + σ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hσ : |σ| * Real.log (blockScale θ (m + 1)) ≤ η)
    (hwn : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))
    (hV₁ : 1 / 8 ≤ 2 * ((blockMatchedVarAdd X μ y s w
      (primeBlockSub θ m) : ℝ≥0) : ℝ))
    (hV₂ : 2 * ((blockMatchedVarAdd X μ y s w
      (primeBlockSub θ m) : ℝ≥0) : ℝ) ≤ 9)
    (henv : M + 3 * (Real.exp (2 * η) * (1 + 60 / Real.log (blockScale θ (m + 1))))
        + blockWindow m
      ≤ 1 / 40 * Real.sqrt (Real.log (blockScale θ (m + 1))) + 2) :
    ∀ c, |c| ≤ M → blockQ θ m ≤ (gaussianReal
        (blockMeanAdd X μ y s w (primeBlockSub θ m))
        (blockMatchedVarAdd X μ y s w (primeBlockSub θ m))
        (Set.Ioc c (c + blockWindow m))).toReal := by
  
  have hv : blockMatchedVarAdd X μ y s w (primeBlockSub θ m) ≠ 0 := by
    intro hzero
    rw [hzero] at hV₁
    norm_num at hV₁
  
  have hdrift := abs_blockMeanAdd_le hX (by linarith : (3 : ℝ) ≤ (m : ℝ) + θ) hmn hy hres
    hη0 hη1 hσ hwn
  have henv' : M + |blockMeanAdd X μ y s w (primeBlockSub θ m)|
      + blockWindow m ≤ 1 / 40 * Real.sqrt (Real.log (blockScale θ (m + 1))) + 2 := by
    linarith
  have hx1 : (1 : ℝ) ≤ blockScale θ (m + 1) := by
    rw [blockScale]
    exact Real.one_le_exp (Real.exp_pos _).le
  intro c hc
  rw [blockQ]
  exact le_toReal_measure_Ioc_gaussianReal_of_bounds hv (blockWindow_pos m).le
    (by norm_num : (0 : ℝ) < 8) (by norm_num : (0 : ℝ) < 9) hV₁ hV₂ hx1 hc henv'
    (hthr_of_fourteen_le hmθ)

set_option maxHeartbeats 2500000 in

theorem exists_isWindowComparison_primeBlockSubAdd_of_cutoff (hX : IsRademacherPrimeValues X μ)
    {s : ℂ} {θ : ℝ} {n y : ℕ} {w : Nat.Primes → ℂ} (hs : 0 < s.re)
    (hy : blockCutoff θ n ≤ y)
    (hw : ∀ m, m ≤ n → ∀ p ∈ primeBlockSub θ m, ‖w p‖ ≤ 1 / 5)
    (ha : ∀ m, m ≤ n → ∀ p ∈ primeBlockSub θ m, ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 5)
    {W M T q ε : ℕ → ℝ} {E : ℝ}
    (hT : ∀ m, m < n → 0 < T m) (hq : ∀ m, m < n → 0 < q m)
    (hv : ∀ m, m < n → blockMatchedVarAdd X μ (y) s w (primeBlockSub θ m) ≠ 0)
    (hTb : ∀ m, m < n →
      blockThirdConstAdd * ∑ p ∈ primeBlockSub θ m, ‖w p‖ ^ 3 ≤ T m)
    (hqlow : ∀ m, m < n → ∀ c, |c| ≤ M m → q m ≤ (gaussianReal
      (blockMeanAdd X μ (y) s w (primeBlockSub θ m))
      (blockMatchedVarAdd X μ (y) s w (primeBlockSub θ m))
      (Set.Ioc c (c + W m))).toReal)
    (hnum : ∀ m, m < n → (450 + 4 / Real.sqrt (2 * Real.pi *
        (blockMatchedVarAdd X μ (y) s w (primeBlockSub θ m) : ℝ)))
      * T m ^ (1 / 4 : ℝ) ≤ ε m * q m)
    (hε0 : ∀ m, m < n → 0 ≤ ε m) (hsum : ∑ m ∈ Finset.range n, ε m ≤ E) (hE : E ≤ 1 / 2) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (N : ℕ → Ω' → ℝ),
      IsProbabilityMeasure Q ∧ (∀ m, Measurable (N m)) ∧ iIndepFun N Q ∧
      (∀ m, Q.map (N m) = gaussianReal (blockGaussMeanAddAt X μ θ y n s w m)
        (blockGaussVarAddAt X μ θ y n s w m)) ∧
      (∀ k, k ≤ n → IsWindowComparison
        (tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) (y) s μ) Q
        (fun m ω => ∑ p ∈ primeBlockSub θ (m + k), localLogAdd (w p) (X (p : ℕ) ω))
        (fun m => N (m + k)) (fun m => W (m + k)) (fun m => M (m + k)) (n - k) (2 * E)) := by
  classical
  have hprob := isProbabilityMeasure_tiltedMeasure_rademacher hX (y) hs
  have hξm : ∀ p : Nat.Primes, Measurable (fun ω => localLogAdd (w p) (X (p : ℕ) ω)) := fun p =>
    (measurable_localLogAdd (w p)).comp (hX.measurable (p : ℕ) p.2)
  have hξi := iIndepFun_localLogAdd_tiltedMeasure_rademacher hX (y) hs w
  
  obtain ⟨Ω', mΩ', Q, G, hQ, hGm, hGi, hGlaw, hGm₁, hGm₂⟩ :=
    exists_gaussian_matching_moments
      (Sum.elim (primeMeanAdd X μ (y) s w) (fun _ : ℕ => (0 : ℝ)))
      (Sum.elim (primeMoment₂Add X μ (y) s w) (fun _ : ℕ => (1 : ℝ)))
      (by
        rintro (q | j)
        · exact sq_primeMeanAdd_le X μ (y) s w q
        · norm_num)
  have hPm : ∀ q : Nat.Primes, Measurable (G (Sum.inl q)) := fun q => hGm _
  have hPi : iIndepFun (fun q : Nat.Primes => G (Sum.inl q)) Q := hGi.precomp Sum.inl_injective
  have hPlaw : ∀ q : Nat.Primes, Q.map (G (Sum.inl q))
      = gaussianReal (primeMeanAdd X μ (y) s w q)
        (matchingVar (primeMeanAdd X μ (y) s w q)
          (primeMoment₂Add X μ (y) s w q)) := fun q => hGlaw (Sum.inl q)
  have hPm₁ : ∀ q : Nat.Primes, ∫ ω, G (Sum.inl q) ω ∂Q
      = primeMeanAdd X μ (y) s w q := fun q => hGm₁ (Sum.inl q)
  have hPm₂ : ∀ q : Nat.Primes, ∫ ω, G (Sum.inl q) ω * G (Sum.inl q) ω ∂Q
      = primeMoment₂Add X μ (y) s w q := fun q => hGm₂ (Sum.inl q)
  have hvar : ∀ m, m ≤ n →
      (∑ p ∈ primeBlockSub θ m, matchingVar (primeMeanAdd X μ (y) s w p)
          (primeMoment₂Add X μ (y) s w p))
        = blockMatchedVarAdd X μ (y) s w (primeBlockSub θ m) := fun m hm =>
    (blockMatchedVarAdd_eq_sum hX _ hs (primeBlockSub_subset_primesBelowSub_of_le hm hy)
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
      = gaussianReal (blockGaussMeanAddAt X μ θ y n s w m)
        (blockGaussVarAddAt X μ θ y n s w m) := by
    intro m
    rw [map_sum_gaussianReal hGm hGi hGlaw (blockIndex θ n m), blockGaussMeanAddAt,
      blockGaussVarAddAt]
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
      (tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) (y) s μ) Q
      (fun ω => ∑ p ∈ primeBlockSub θ m, localLogAdd (w p) (X (p : ℕ) ω))
      (fun ω => ∑ i ∈ blockIndex θ n m, G i ω) (W m) (M m) (ε m) := by
    intro m hm
    have hmn : m ≤ n := le_of_lt hm
    rw [hNblock m hmn]
    have hB := primeBlockSub_subset_primesBelowSub_of_le hmn hy
    have hGlaw' : ∀ p ∈ primeBlockSub θ m, Q.map (G (Sum.inl p)) = gaussianReal
        (∫ ω, localLogAdd (w p) (X (p : ℕ) ω)
          ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) (y) s μ))
        (matchingVar
          (∫ ω, localLogAdd (w p) (X (p : ℕ) ω)
            ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) (y) s μ))
          (∫ ω, localLogAdd (w p) (X (p : ℕ) ω) * localLogAdd (w p) (X (p : ℕ) ω)
            ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω)
              (y) s μ))) := by
      intro p hp
      rw [hPlaw p, primeMoment₂Add_eq_of_le hX _ hs (hB hp) (hw m hmn p hp)]
      rfl
    have hTsum := sum_third_moment_blockAdd_le hX (y) hs hB (hw m hmn) (ha m hmn)
      hPm hGlaw'
    refine isWindowComparison₁_of_gaussian_family_of_third_moment hξm hPm hξi hPi hPlaw
      (fun p hp => integrable_localLogAdd_tiltedMeasure hX _ hs (hB hp) (hw m hmn p hp))
      (fun p hp =>
        integrable_localLogAdd_mul_self_tiltedMeasure hX _ hs (hB hp) (hw m hmn p hp))
      (fun p _ => integrable_of_hasLaw_gaussianReal (hPm p) (hPlaw p))
      (fun p _ => integrable_mul_self_of_hasLaw_gaussianReal (hPm p) (hPlaw p))
      (fun p _ => (hPm₁ p).symm)
      (fun p hp => by
        rw [hPm₂ p, primeMoment₂Add_eq_of_le hX _ hs (hB hp) (hw m hmn p hp)])
      (fun p hp =>
        integrable_abs_cube_localLogAdd_tiltedMeasure hX _ hs (hB hp) (hw m hmn p hp))
      (fun p _ => integrable_abs_cube_of_hasLaw_gaussianReal (hPm p) (hPlaw p))
      (hT m hm) (hq m hm) (by rw [hvar m hmn]; exact hv m hm)
      (le_trans hTsum (hTb m hm))
      (by intro c hc; rw [hvar m hmn]; exact hqlow m hm c hc)
      (by rw [hvar m hmn]; exact hnum m hm)
  intro k hkn
  exact isWindowComparison_shift_of_indep
    (iIndepFun_blockSumAdd_tiltedMeasure hX (y) hs θ w) hNi hkn hε0 hsum hE hblock

theorem exists_isWindowComparison_primeBlockSubAdd (hX : IsRademacherPrimeValues X μ)
    {s : ℂ} {θ : ℝ} {n : ℕ} {w : Nat.Primes → ℂ} (hs : 0 < s.re)
    (hw : ∀ m, m ≤ n → ∀ p ∈ primeBlockSub θ m, ‖w p‖ ≤ 1 / 5)
    (ha : ∀ m, m ≤ n → ∀ p ∈ primeBlockSub θ m, ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 5)
    {W M T q ε : ℕ → ℝ} {E : ℝ}
    (hT : ∀ m, m < n → 0 < T m) (hq : ∀ m, m < n → 0 < q m)
    (hv : ∀ m, m < n →
      blockMatchedVarAdd X μ (blockCutoff θ n) s w (primeBlockSub θ m) ≠ 0)
    (hTb : ∀ m, m < n →
      blockThirdConstAdd * ∑ p ∈ primeBlockSub θ m, ‖w p‖ ^ 3 ≤ T m)
    (hqlow : ∀ m, m < n → ∀ c, |c| ≤ M m → q m ≤ (gaussianReal
      (blockMeanAdd X μ (blockCutoff θ n) s w (primeBlockSub θ m))
      (blockMatchedVarAdd X μ (blockCutoff θ n) s w (primeBlockSub θ m))
      (Set.Ioc c (c + W m))).toReal)
    (hnum : ∀ m, m < n → (450 + 4 / Real.sqrt (2 * Real.pi *
        (blockMatchedVarAdd X μ (blockCutoff θ n) s w (primeBlockSub θ m) : ℝ)))
      * T m ^ (1 / 4 : ℝ) ≤ ε m * q m)
    (hε0 : ∀ m, m < n → 0 ≤ ε m) (hsum : ∑ m ∈ Finset.range n, ε m ≤ E) (hE : E ≤ 1 / 2) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (N : ℕ → Ω' → ℝ),
      IsProbabilityMeasure Q ∧ (∀ m, Measurable (N m)) ∧ iIndepFun N Q ∧
      (∀ m, Q.map (N m) = gaussianReal
        (blockGaussMeanAddAt X μ θ (blockCutoff θ n) n s w m)
        (blockGaussVarAddAt X μ θ (blockCutoff θ n) n s w m)) ∧
      (∀ k, k ≤ n → IsWindowComparison
        (tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) (blockCutoff θ n) s μ) Q
        (fun m ω => ∑ p ∈ primeBlockSub θ (m + k), localLogAdd (w p) (X (p : ℕ) ω))
        (fun m => N (m + k)) (fun m => W (m + k)) (fun m => M (m + k)) (n - k) (2 * E)) :=
  exists_isWindowComparison_primeBlockSubAdd_of_cutoff hX hs le_rfl hw ha hT hq hv hTb hqlow
    hnum hε0 hsum hE

theorem exists_isWindowComparison_rademacher_of_cutoff
    (hX : IsRademacherPrimeValues X μ)
    {θ σ : ℝ} {n y : ℕ} {s : ℂ} {w : Nat.Primes → ℂ} {M : ℕ → ℝ}
    (hθ : (125 : ℝ) ≤ θ) (hy : blockCutoff θ n ≤ y) (hres : s.re = 1 / 2 + σ)
    (hσtop : |σ| * Real.log (blockScale θ (n + 1)) ≤ 1)
    (hwn : ∀ m : ℕ, ∀ p ∈ primeBlockSub θ m,
      ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))
    (hV : ∀ m, m ≤ n →
      1 / 8 ≤ 2 * ((blockMatchedVarAdd X μ (y) s w
          (primeBlockSub θ m) : ℝ≥0) : ℝ)
        ∧ 2 * ((blockMatchedVarAdd X μ (y) s w
          (primeBlockSub θ m) : ℝ≥0) : ℝ) ≤ 9)
    (henvc : ∀ m, m < n →
      M m + blockWindow m + 21 ≤ 1 / 40 * Real.sqrt (Real.log (blockScale θ (m + 1)))) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (N : ℕ → Ω' → ℝ),
      IsProbabilityMeasure Q ∧ (∀ m, Measurable (N m)) ∧ iIndepFun N Q ∧
      (∀ m, Q.map (N m) = gaussianReal
        (blockGaussMeanAddAt X μ θ (y) n s w m)
        (blockGaussVarAddAt X μ θ (y) n s w m)) ∧
      (∀ k, k ≤ n → IsWindowComparison
        (tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) (y) s μ) Q
        (fun m ω => ∑ p ∈ primeBlockSub θ (m + k), localLogAdd (w p) (X (p : ℕ) ω))
        (fun m => N (m + k)) (fun m => blockWindow (m + k)) (fun m => M (m + k)) (n - k)
        (1 / 2)) := by
  have hσ : ∀ m, m ≤ n → |σ| * Real.log (blockScale θ (m + 1)) ≤ 1 := hsigma_of_top hσtop
  have hmθ : ∀ m : ℕ, (14 : ℝ) ≤ (m : ℝ) + θ := fun m => by
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hm3 : ∀ m : ℕ, (3 : ℝ) ≤ (m : ℝ) + θ := fun m => by linarith [hmθ m]
  have hw5 : ∀ m : ℕ, m ≤ n → ∀ p ∈ primeBlockSub θ m, ‖w p‖ ≤ 1 / 5 := fun m hm p hp =>
    le_trans (le_trans (norm_le_of_mem_primeBlockSub (hσ m hm) hp (hwn m p hp))
      (blockWeightSize_le (hm3 m))) (by norm_num)
  have hs : 0 < s.re := re_pos_of_block (hm3 0) hres (hσ 0 (Nat.zero_le n))
  
  have he2 : Real.exp 2 ≤ 7.4 := by
    simpa using exp_natCast_le_of_pow_le (c := 2.7182818286) (k := 2)
      (by linarith [Real.exp_one_lt_d9]) (by norm_num)
  have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h10 : (6000 : ℝ) ≤ Real.exp 10 := by
    simpa using le_exp_natCast_of_le_pow (c := 2.7) (k := 10) (by norm_num) he1.le (by norm_num)
  have henv : ∀ m, m < n →
      M m + 3 * (Real.exp (2 * 1) * (1 + 60 / Real.log (blockScale θ (m + 1))))
          + blockWindow m
        ≤ 1 / 40 * Real.sqrt (Real.log (blockScale θ (m + 1))) + 2 := fun m hm => by
    have hL : (6000 : ℝ) ≤ Real.log (blockScale θ (m + 1)) := by
      rw [log_blockScale]
      refine h10.trans (Real.exp_le_exp.2 ?_)
      push_cast
      linarith [hmθ m]
    have hL0 : (0 : ℝ) < Real.log (blockScale θ (m + 1)) := by linarith
    have hfrac : 60 / Real.log (blockScale θ (m + 1)) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ hL0 (by norm_num)]
      linarith
    have hfrac0 : (0 : ℝ) ≤ 60 / Real.log (blockScale θ (m + 1)) := by positivity
    have hc := henvc m hm
    have hexp : Real.exp (2 * 1) = Real.exp 2 := by norm_num
    rw [hexp]
    nlinarith [Real.exp_pos (2 : ℝ)]
  obtain ⟨Ω', mΩ', Q, N, hQ, hNm, hNi, hNlaw, hcmp⟩ :=
    exists_isWindowComparison_primeBlockSubAdd_of_cutoff (X := X) (μ := μ)
      (W := blockWindow) (M := M) (T := blockTAdd θ) (q := blockQ θ)
      (ε := blockEps θ) (E := 1 / 4) hX hs hy
      (fun m hm p hp => hw5 m hm p hp)
      (fun m _ p hp => norm_prime_cpow_le_fifth (hm3 m) hres (hσ m (by omega)) hp)
      (fun m _ => blockTAdd_pos (by rw [log_blockScale]; exact Real.exp_pos _))
      (fun m _ => blockQ_pos θ m)
      (fun m hm => by
        have h := (hV m (le_of_lt hm)).1
        intro hzero
        rw [hzero] at h
        norm_num at h)
      (fun m hm => blockThirdConstAdd_mul_sum_le (hm3 m) (hσ m (le_of_lt hm)) (hwn m))
      (fun m hm => blockQAdd_le_measure hX (hmθ m) (le_of_lt hm) hy hres (by norm_num) le_rfl
        (hσ m (le_of_lt hm)) (hwn m) (hV m (le_of_lt hm)).1 (hV m (le_of_lt hm)).2
        (henv m hm))
      (fun m hm => blockNumAdd_le (hmθ m) (by linarith) (by linarith [(hV m (le_of_lt hm)).1]))
      (fun m _ => blockEps_nonneg θ m) (sum_blockEps_le (by linarith) n) (by norm_num)
  refine ⟨Ω', mΩ', Q, N, hQ, hNm, hNi, hNlaw, fun k hk => ?_⟩
  have h := hcmp k hk
  rwa [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at h

lemma blockGaussVarAddAt_bounds {θ : ℝ} {n y : ℕ} {s : ℂ} {w : Nat.Primes → ℂ}
    (hV : ∀ m, m ≤ n →
      1 / 8 ≤ 2 * ((blockMatchedVarAdd X μ y s w (primeBlockSub θ m) : ℝ≥0) : ℝ)
        ∧ 2 * ((blockMatchedVarAdd X μ y s w (primeBlockSub θ m) : ℝ≥0) : ℝ) ≤ 9) :
    ∀ i, (1 : ℝ) / 16 ≤ ((blockGaussVarAddAt X μ θ y n s w i : ℝ≥0) : ℝ)
      ∧ ((blockGaussVarAddAt X μ θ y n s w i : ℝ≥0) : ℝ) ≤ 9 / 2 := by
  intro i
  by_cases hi : i ≤ n
  · rw [blockGaussVarAddAt_of_le hi]
    obtain ⟨h1, h2⟩ := hV i hi
    constructor <;> linarith
  · rw [blockGaussVarAddAt, if_neg hi]
    norm_num

theorem exists_isGaussianWalk_rademacher_of_cutoff
    (hX : IsRademacherPrimeValues X μ)
    {θ σ : ℝ} {n y : ℕ} {s : ℂ} {w : Nat.Primes → ℂ} {M : ℕ → ℝ}
    (hθ : (125 : ℝ) ≤ θ) (hy : blockCutoff θ n ≤ y) (hres : s.re = 1 / 2 + σ)
    (hσtop : |σ| * Real.log (blockScale θ (n + 1)) ≤ 1)
    (hwn : ∀ m : ℕ, ∀ p ∈ primeBlockSub θ m,
      ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))
    (hV : ∀ m, m ≤ n →
      1 / 8 ≤ 2 * ((blockMatchedVarAdd X μ (y) s w
          (primeBlockSub θ m) : ℝ≥0) : ℝ)
        ∧ 2 * ((blockMatchedVarAdd X μ (y) s w
          (primeBlockSub θ m) : ℝ≥0) : ℝ) ≤ 9)
    (henvc : ∀ m, m < n →
      M m + blockWindow m + 21 ≤ 1 / 40 * Real.sqrt (Real.log (blockScale θ (m + 1)))) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (G N : ℕ → Ω' → ℝ) (v : ℕ → ℝ≥0),
      IsProbabilityMeasure Q ∧ IsGaussianWalk G v Q ∧ (∀ m, Measurable (N m)) ∧
      (∀ m ω, N m ω
        = G m ω + blockGaussMeanAddAt X μ θ (y) n s w m) ∧
      (∀ i, (1 : ℝ) / 16 ≤ (v i : ℝ)) ∧ (∀ i, (v i : ℝ) ≤ 9 / 2) ∧
      (∀ k, k ≤ n → IsWindowComparison
        (tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) (y) s μ) Q
        (fun m ω => ∑ p ∈ primeBlockSub θ (m + k), localLogAdd (w p) (X (p : ℕ) ω))
        (fun m => N (m + k)) (fun m => blockWindow (m + k)) (fun m => M (m + k)) (n - k)
        (1 / 2)) := by
  obtain ⟨Ω', mΩ', Q, N, hQ, hNm, hNi, hNlaw, hcmp⟩ :=
    exists_isWindowComparison_rademacher_of_cutoff hX hθ hy hres hσtop hwn hV henvc
  have hvb := blockGaussVarAddAt_bounds (θ := θ) (n := n) (y := y) (s := s) (w := w) hV
  exact ⟨Ω', mΩ', Q, fun m ω => N m ω - blockGaussMeanAddAt X μ θ y n s w m, N,
    blockGaussVarAddAt X μ θ y n s w, hQ,
    isGaussianWalk_sub_const hNm hNi hNlaw, hNm, fun m ω => by ring,
    fun i => (hvb i).1, fun i => (hvb i).2, hcmp⟩

theorem exists_blockMatchedVarAdd_concrete_of_offset_top :
    ∃ Tsh > 0,
      ∀ (Ω : Type*) [MeasurableSpace Ω] (X : ℕ → Ω → ℂ) (μ : Measure Ω),
        IsRademacherPrimeValues X μ →
      ∀ (θ σ η : ℝ) (t : ℕ → ℝ) (m y : ℕ) (s : ℂ),
      0 < s.re → s.re = 1 / 2 + σ →
      (9 : ℝ) ≤ (m : ℝ) + θ → 0 ≤ θ → 0 ≤ η → η ≤ 1 / 10 →
      |σ| * Real.log (blockScale θ (m + 1)) ≤ η →
      0 < 2 * (s.im + t m) → (2 * (s.im + t m)) ^ 2 ≤ Real.exp ((m : ℝ) + θ) →
      Tsh ≤ 2 * (s.im + t m) * Real.exp ((m : ℝ) + θ) →
      primeBlockSub θ m ⊆ primesBelowSub y →
      1 / 8 ≤ 2 * ((blockMatchedVarAdd X μ y s (blockOffsetWeight θ t s)
          (primeBlockSub θ m) : ℝ≥0) : ℝ)
        ∧ 2 * ((blockMatchedVarAdd X μ y s (blockOffsetWeight θ t s)
          (primeBlockSub θ m) : ℝ≥0) : ℝ) ≤ 9 := by
  obtain ⟨Tsh, hTsh0, H⟩ := exists_blockMatchedVarAdd_concrete_top
  refine ⟨Tsh, hTsh0, ?_⟩
  intro Ω _ X μ hX θ σ η t m y s hs hres hmθ hθ hη hη' hσ hτ hτ2 hTsh hB
  have hre : (s + (t m : ℂ) * Complex.I).re = 1 / 2 + σ := by
    simp [hres]
  have him : (s + (t m : ℂ) * Complex.I).im = s.im + t m := by
    simp
  refine H _ X μ hX θ σ η m y s (s + (t m : ℂ) * Complex.I) (blockOffsetWeight θ t s)
    hs hres hre hmθ hθ
    hη hη' hσ (by rw [him]; exact hτ) (by rw [him]; exact hτ2) (by rw [him]; exact hTsh)
    (fun p hp => blockOffsetWeight_eq_of_mem hp) hB

theorem exists_isGaussianWalk_rademacher_of_offset_of_cutoff
    (hX : IsRademacherPrimeValues X μ)
    {θ σ : ℝ} {t : ℕ → ℝ} {n y : ℕ} {s : ℂ} {M : ℕ → ℝ}
    (hθ : (125 : ℝ) ≤ θ) (hy : blockCutoff θ n ≤ y) (hres : s.re = 1 / 2 + σ)
    (hσtop : |σ| * Real.log (blockScale θ (n + 1)) ≤ 1)
    (hV : ∀ m, m ≤ n →
      1 / 8 ≤ 2 * ((blockMatchedVarAdd X μ (y) s (blockOffsetWeight θ t s)
          (primeBlockSub θ m) : ℝ≥0) : ℝ)
        ∧ 2 * ((blockMatchedVarAdd X μ (y) s (blockOffsetWeight θ t s)
          (primeBlockSub θ m) : ℝ≥0) : ℝ) ≤ 9)
    (henvc : ∀ m, m < n →
      M m + blockWindow m + 21 ≤ 1 / 40 * Real.sqrt (Real.log (blockScale θ (m + 1)))) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (G N : ℕ → Ω' → ℝ) (v : ℕ → ℝ≥0),
      IsProbabilityMeasure Q ∧ IsGaussianWalk G v Q ∧ (∀ m, Measurable (N m)) ∧
      (∀ m ω, N m ω = G m ω
        + blockGaussMeanAddAt X μ θ (y) n s (blockOffsetWeight θ t s) m) ∧
      (∀ i, (1 : ℝ) / 16 ≤ (v i : ℝ)) ∧ (∀ i, (v i : ℝ) ≤ 9 / 2) ∧
      (∀ k, k ≤ n → IsWindowComparison
        (tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) (y) s μ) Q
        (fun m ω => ∑ p ∈ primeBlockSub θ (m + k),
          localLogAdd (blockOffsetWeight θ t s p) (X (p : ℕ) ω))
        (fun m => N (m + k)) (fun m => blockWindow (m + k)) (fun m => M (m + k)) (n - k)
        (1 / 2)) :=
  exists_isGaussianWalk_rademacher_of_cutoff hX hθ hy hres hσtop
    (fun _ p _ => norm_sq_blockOffsetWeight hres p) hV henvc

lemma sum_rademacherDrift_primeBlockSub_eq {θ σ : ℝ} (t : ℕ → ℝ) (m : ℕ) {s : ℂ}
    (hres : s.re = 1 / 2 + σ) :
    (∑ p ∈ primeBlockSub θ m,
        (2 * (((p : ℕ) : ℂ) ^ (-s)).re * (blockOffsetWeight θ t s p).re
          - (blockOffsetWeight θ t s p ^ 2).re / 2))
      = (∑ p ∈ primeBlockSub θ m,
            Real.cos (t m * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))
        + (∑ p ∈ primeBlockSub θ m,
            Real.cos ((2 * s.im + t m) * Real.log ((p : ℕ) : ℝ))
              * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))
        - (∑ p ∈ primeBlockSub θ m,
            Real.cos (2 * (s.im + t m) * Real.log ((p : ℕ) : ℝ))
              * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) / 2 := by
  rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  set u : ℂ := s + (t m : ℂ) * Complex.I with hu_def
  have hure : u.re = 1 / 2 + σ := by simp [hu_def, hres]
  have huim : u.im = s.im + t m := by simp [hu_def]
  have hw : blockOffsetWeight θ t s p = ((p : ℕ) : ℂ) ^ (-u) := blockOffsetWeight_eq_of_mem hp
  rw [hw, rademacherDrift_prime_eq p.2 hres hure, huim]
  
  rw [show (s.im - (s.im + t m)) * Real.log ((p : ℕ) : ℝ)
        = -(t m * Real.log ((p : ℕ) : ℝ)) by ring,
    Real.cos_neg, show s.im + (s.im + t m) = 2 * s.im + t m by ring]
  ring

theorem abs_blockMeanAdd_sub_one_le_of_offset (hX : IsRademacherPrimeValues X μ) {s : ℂ}
    {θ σ η : ℝ} {t : ℕ → ℝ} {m n y : ℕ}
    (hmθ : (14 : ℝ) ≤ (m : ℝ) + θ) (hmn : m ≤ n)
    (hy : blockCutoff θ n ≤ y) (hres : s.re = 1 / 2 + σ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hσ : |σ| * Real.log (blockScale θ (m + 1)) ≤ η)
    (ht : |t m| * Real.log (blockScale θ (m + 1)) ≤ ((m : ℝ) + 1) ^ (-((2 : ℝ) / 3))) :
    |blockMeanAdd X μ (y) s (blockOffsetWeight θ t s) (primeBlockSub θ m) - 1|
      ≤ (Real.exp (2 * η) - 1)
        + Real.exp (2 * η) * (60 / Real.log (blockScale θ (m + 1)))
        + 4 * ((m : ℝ) + 1) ^ (-((4 : ℝ) / 3))
        + 76 * blockWeightSize θ m * Real.exp (2 * η)
        + |∑ p ∈ primeBlockSub θ m,
            Real.cos ((2 * s.im + t m) * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
        + |∑ p ∈ primeBlockSub θ m,
            Real.cos (2 * (s.im + t m) * Real.log ((p : ℕ) : ℝ))
              * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)| / 2 := by
  have hm3 : (3 : ℝ) ≤ (m : ℝ) + θ := by linarith
  have hσ1 : |σ| * Real.log (blockScale θ (m + 1)) ≤ 1 := le_trans hσ hη1
  have hsre : 0 < s.re := re_pos_of_block hm3 hres hσ1
  have hB := primeBlockSub_subset_primesBelowSub_of_le hmn hy
  have hκ0 : (0 : ℝ) < blockWeightSize θ m := blockWeightSize_pos θ m
  have hκ : blockWeightSize θ m ≤ 1 / 1000 := blockWeightSize_le hm3
  have hκw : ∀ q ∈ primeBlockSub θ m,
      ‖blockOffsetWeight θ t s q‖ ≤ blockWeightSize θ m :=
    fun q hq => norm_le_of_mem_primeBlockSub hσ1 hq (norm_sq_blockOffsetWeight hres q)
  have hw5 : ∀ q ∈ primeBlockSub θ m, ‖blockOffsetWeight θ t s q‖ ≤ 1 / 5 := fun q hq =>
    le_trans (hκw q hq) (by linarith)
  
  have hnormeq : ∀ q : Nat.Primes,
      ‖blockOffsetWeight θ t s q‖ = ‖((q : ℕ) : ℂ) ^ (-s)‖ := by
    intro q
    have hq0 : (0 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.2.pos
    rw [norm_eq_rpow_of_sq_eq hq0 (norm_sq_blockOffsetWeight hres q),
      norm_eq_rpow_of_sq_eq hq0 (norm_sq_prime_cpow_neg q hres)]
  set S : ℝ := ∑ q ∈ primeBlockSub θ m, ((q : ℕ) : ℝ) ^ (-1 - 2 * σ) with hSdef
  have herr : (∑ q ∈ primeBlockSub θ m,
        (36 * ‖blockOffsetWeight θ t s q‖ ^ 3
          + 2 * ‖((q : ℕ) : ℂ) ^ (-s)‖ ^ 3 * ‖blockOffsetWeight θ t s q‖))
      ≤ 38 * blockWeightSize θ m * S := by
    rw [hSdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have hsq : ‖blockOffsetWeight θ t s q‖ ^ 2 = ((q : ℕ) : ℝ) ^ (-1 - 2 * σ) :=
      norm_sq_blockOffsetWeight hres q
    have h0 : (0 : ℝ) ≤ ‖blockOffsetWeight θ t s q‖ := norm_nonneg _
    have hle := hκw q hq
    have hw2 : (0 : ℝ) ≤ ‖blockOffsetWeight θ t s q‖ ^ 2 := sq_nonneg _
    have hwle1 : ‖blockOffsetWeight θ t s q‖ ≤ 1 := le_trans hle (by linarith)
    
    have h3 : ‖blockOffsetWeight θ t s q‖ ^ 3
        ≤ blockWeightSize θ m * ‖blockOffsetWeight θ t s q‖ ^ 2 := by
      rw [show ‖blockOffsetWeight θ t s q‖ ^ 3
          = ‖blockOffsetWeight θ t s q‖ * ‖blockOffsetWeight θ t s q‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hle hw2
    have h4 : ‖blockOffsetWeight θ t s q‖ ^ 3 * ‖blockOffsetWeight θ t s q‖
        ≤ blockWeightSize θ m * ‖blockOffsetWeight θ t s q‖ ^ 2 := by
      have a1 : ‖blockOffsetWeight θ t s q‖ ^ 3 * ‖blockOffsetWeight θ t s q‖
          ≤ blockWeightSize θ m * ‖blockOffsetWeight θ t s q‖ ^ 2
            * ‖blockOffsetWeight θ t s q‖ := mul_le_mul_of_nonneg_right h3 h0
      have a2 : blockWeightSize θ m * ‖blockOffsetWeight θ t s q‖ ^ 2
            * ‖blockOffsetWeight θ t s q‖
          ≤ blockWeightSize θ m * ‖blockOffsetWeight θ t s q‖ ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hwle1 (by positivity)
      linarith
    rw [← hnormeq q, ← hsq]
    linarith [h3, h4]
  
  have h1 := abs_blockMeanAdd_sub_sum_le hX (y) hsre hB hw5
  rw [sum_rademacherDrift_primeBlockSub_eq t m hres] at h1
  
  have hsplit : (∑ q ∈ primeBlockSub θ m,
      Real.cos (t m * Real.log ((q : ℕ) : ℝ)) * ((q : ℕ) : ℝ) ^ (-1 - 2 * σ))
      = S + ∑ q ∈ primeBlockSub θ m,
          (Real.cos (t m * Real.log ((q : ℕ) : ℝ)) - 1) * ((q : ℕ) : ℝ) ^ (-1 - 2 * σ) := by
    rw [hSdef, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [hsplit] at h1
  have hcos : |∑ q ∈ primeBlockSub θ m,
      (Real.cos (t m * Real.log ((q : ℕ) : ℝ)) - 1) * ((q : ℕ) : ℝ) ^ (-1 - 2 * σ)|
      ≤ 4 * ((m : ℝ) + 1) ^ (-((4 : ℝ) / 3)) :=
    abs_sum_cos_sub_one_primeBlockSub_le hmθ hσ1 ht
  have h2 := abs_sum_rpow_primeBlockSub_sub_one_le θ σ η m hm3 hη0 hσ
  rw [← hSdef] at h2
  
  set L : ℝ := Real.log (blockScale θ (m + 1)) with hLdef
  have hLbig : (60 : ℝ) ≤ L := by
    rw [hLdef, log_blockScale]
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (60 : ℝ) ≤ (2.7 : ℝ) ^ (5 : ℕ) := by norm_num
      _ ≤ Real.exp 1 ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) he.le 5
      _ = Real.exp ((5 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (((m + 1 : ℕ) : ℝ) + θ) := Real.exp_le_exp.2 (by push_cast; linarith)
  have hL0 : (0 : ℝ) < L := by linarith
  have hd : (0 : ℝ) ≤ 60 / L := by positivity
  have hd1 : (60 : ℝ) / L ≤ 1 := by rw [div_le_one hL0]; linarith
  have hexp : (1 : ℝ) ≤ Real.exp (2 * η) := Real.one_le_exp (by linarith)
  have hS2 : S ≤ 2 * Real.exp (2 * η) := by nlinarith [(abs_le.1 h2).2, hexp, hd1, hd]
  have hcub : 38 * blockWeightSize θ m * S ≤ 76 * blockWeightSize θ m * Real.exp (2 * η) := by
    nlinarith [hS2, hκ0]
  set A : ℝ := ∑ p ∈ primeBlockSub θ m,
    Real.cos ((2 * s.im + t m) * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) with hAdef
  set C : ℝ := ∑ p ∈ primeBlockSub θ m,
    Real.cos (2 * (s.im + t m) * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) with hCdef
  rw [abs_le] at h1 h2 hcos
  rw [abs_le]
  constructor <;>
    linarith [h1.1, h1.2, h2.1, h2.2, hcos.1, hcos.2, herr, hcub,
      neg_abs_le A, le_abs_self A, neg_abs_le C, le_abs_self C]

theorem abs_sum_blockMeanAdd_sub_le_of_offset (hX : IsRademacherPrimeValues X μ) {s : ℂ}
    {θ σ Kd : ℝ} {t : ℕ → ℝ} {n j y : ℕ}
    (hθ14 : (14 : ℝ) ≤ θ) (hj : j ≤ n + 1)
    (hy : blockCutoff θ n ≤ y) (hres : s.re = 1 / 2 + σ)
    (hσ : |σ| * Real.log (blockScale θ (n + 1)) ≤ 1)
    (ht : ∀ m, m < j →
      |t m| * Real.log (blockScale θ (m + 1)) ≤ ((m : ℝ) + 1) ^ (-((2 : ℝ) / 3)))
    (hKd : 0 ≤ Kd)
    (hosc : ∀ m, m < j →
      |∑ p ∈ primeBlockSub θ m,
          Real.cos ((2 * s.im + t m) * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
        + |∑ p ∈ primeBlockSub θ m,
            Real.cos (2 * (s.im + t m) * Real.log ((p : ℕ) : ℝ))
              * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)| / 2
        ≤ Kd * Real.exp (-(m : ℝ))) :
    |(∑ m ∈ Finset.range j, blockMeanAdd X μ (y) s
        (blockOffsetWeight θ t s) (primeBlockSub θ m)) - (j : ℝ)|
      ≤ 4 * Real.exp 2 + 120 * Real.exp 2 * Real.exp (-(1 + θ))
        + 4 * blockDriftConst
        + 76 * Real.exp 2 * (Real.exp 1 * Real.exp (-(θ / 2))
            * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹)
        + 2 * Kd := by
  have hθ0 : (0 : ℝ) ≤ θ := by linarith
  have he2 : (0 : ℝ) < Real.exp 2 := Real.exp_pos _
  have hblock : ∀ m ∈ Finset.range j,
      |blockMeanAdd X μ (y) s (blockOffsetWeight θ t s)
          (primeBlockSub θ m) - 1|
        ≤ 2 * Real.exp 2 * Real.exp ((m : ℝ) - n)
          + 60 * Real.exp 2 * (Real.exp (-(1 + θ)) * Real.exp (-(m : ℝ)))
          + 4 * ((m : ℝ) + 1) ^ (-((4 : ℝ) / 3))
          + 76 * Real.exp 2 * blockWeightSize θ m
          + Kd * Real.exp (-(m : ℝ)) := by
    intro m hm
    have hmj : m < j := Finset.mem_range.1 hm
    have hmn : m ≤ n := by omega
    have hmθ : (14 : ℝ) ≤ (m : ℝ) + θ := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hη0 : (0 : ℝ) ≤ Real.exp ((m : ℝ) - n) := (Real.exp_pos _).le
    have hη1 : Real.exp ((m : ℝ) - n) ≤ 1 := by
      refine Real.exp_le_one_iff.2 ?_
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith
    have hmain := abs_blockMeanAdd_sub_one_le_of_offset hX hmθ hmn hy hres hη0 hη1
      (sigma_le_exp_sub θ σ hσ) (ht m hmj)
    rw [sixty_div_log_blockScale] at hmain
    have hle2 : Real.exp (2 * Real.exp ((m : ℝ) - n)) ≤ Real.exp 2 :=
      Real.exp_le_exp.2 (by linarith)
    have hlin := exp_sub_one_le_mul_exp (2 * Real.exp ((m : ℝ) - n))
    have hκ0 : (0 : ℝ) ≤ blockWeightSize θ m := (blockWeightSize_pos θ m).le
    have hd0 : (0 : ℝ) ≤ Real.exp (-(1 + θ)) * Real.exp (-(m : ℝ)) := by positivity
    have hosc' := hosc m hmj
    nlinarith [hmain, hle2, hlin, hη0, hκ0, hd0, he2, hosc']
  have hsplit : (∑ m ∈ Finset.range j, blockMeanAdd X μ (y) s
        (blockOffsetWeight θ t s) (primeBlockSub θ m)) - (j : ℝ)
      = ∑ m ∈ Finset.range j, (blockMeanAdd X μ (y) s
        (blockOffsetWeight θ t s) (primeBlockSub θ m) - 1) := by
    rw [Finset.sum_sub_distrib]
    simp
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
  have hC : ∑ m ∈ Finset.range j, 4 * ((m : ℝ) + 1) ^ (-((4 : ℝ) / 3))
      ≤ 4 * blockDriftConst := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_blockDrift_le j) (by norm_num)
  
  have hD : ∑ m ∈ Finset.range j, 76 * Real.exp 2 * blockWeightSize θ m
      ≤ 76 * Real.exp 2 * (Real.exp 1 * Real.exp (-(θ / 2))
          * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hshift := sum_blockWeightSize_shift_le θ 0 j
    simpa using hshift
  
  have hE : ∑ m ∈ Finset.range j, Kd * Real.exp (-(m : ℝ)) ≤ 2 * Kd := by
    rw [← Finset.mul_sum]
    calc Kd * ∑ m ∈ Finset.range j, Real.exp (-(m : ℝ))
        ≤ Kd * 2 := mul_le_mul_of_nonneg_left (sum_exp_neg_nat_le j) hKd
      _ = 2 * Kd := by ring
  rw [hsplit]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum hblock) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  linarith [hA, hB, hC, hD, hE]

noncomputable def driftConstAdd (Kd θ : ℝ) : ℝ :=
  4 * Real.exp 2 + 120 * Real.exp 2 * Real.exp (-(1 + θ))
    + 4 * blockDriftConst
    + 76 * Real.exp 2 * (Real.exp 1 * Real.exp (-(θ / 2))
        * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹)
    + 2 * Kd

lemma one_sub_exp_neg_half_pos : (0 : ℝ) < 1 - Real.exp (-(1 / 2 : ℝ)) := by
  have : Real.exp (-(1 / 2 : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  linarith

lemma driftConstAdd_nonneg {Kd θ : ℝ} (hKd : 0 ≤ Kd) : 0 ≤ driftConstAdd Kd θ := by
  have hinv : (0 : ℝ) ≤ (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ :=
    (inv_pos.2 one_sub_exp_neg_half_pos).le
  have h1 : (0 : ℝ) ≤ 4 * Real.exp 2 + 120 * Real.exp 2 * Real.exp (-(1 + θ)) := by positivity
  have h2 : (0 : ℝ) ≤ 76 * Real.exp 2 * (Real.exp 1 * Real.exp (-(θ / 2))
      * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹) := by positivity
  rw [driftConstAdd]
  linarith [blockDriftConst_nonneg, hKd]

lemma sum_blockGaussMeanAddAt_eq (X : ℕ → Ω → ℂ) (μ : Measure Ω) (θ : ℝ) (y n : ℕ) (s : ℂ)
    (w : Nat.Primes → ℂ) {j : ℕ} (hj : j ≤ n + 1) :
    ∑ m ∈ Finset.range j, blockGaussMeanAddAt X μ θ y n s w m
      = ∑ m ∈ Finset.range j, blockMeanAdd X μ y s w (primeBlockSub θ m) :=
  Finset.sum_congr rfl fun m hm => by
    have : m < j := Finset.mem_range.1 hm
    exact blockGaussMeanAddAt_of_le (by omega)

theorem abs_sum_blockGaussMeanAddAt_sub_le_of_offset (hX : IsRademacherPrimeValues X μ) {s : ℂ}
    {θ σ Kd : ℝ} {t : ℕ → ℝ} {n j y : ℕ}
    (hθ14 : (14 : ℝ) ≤ θ) (hj : j ≤ n + 1)
    (hy : blockCutoff θ n ≤ y) (hres : s.re = 1 / 2 + σ)
    (hσ : |σ| * Real.log (blockScale θ (n + 1)) ≤ 1)
    (ht : ∀ m, m < j →
      |t m| * Real.log (blockScale θ (m + 1)) ≤ ((m : ℝ) + 1) ^ (-((2 : ℝ) / 3)))
    (hKd : 0 ≤ Kd)
    (hosc : ∀ m, m < j →
      |∑ p ∈ primeBlockSub θ m,
          Real.cos ((2 * s.im + t m) * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
        + |∑ p ∈ primeBlockSub θ m,
            Real.cos (2 * (s.im + t m) * Real.log ((p : ℕ) : ℝ))
              * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)| / 2
        ≤ Kd * Real.exp (-(m : ℝ))) :
    |(∑ m ∈ Finset.range j,
        blockGaussMeanAddAt X μ θ (y) n s (blockOffsetWeight θ t s) m) - (j : ℝ)|
      ≤ driftConstAdd Kd θ := by
  rw [sum_blockGaussMeanAddAt_eq X μ θ (y) n s _ hj, driftConstAdd]
  exact abs_sum_blockMeanAdd_sub_le_of_offset hX hθ14 hj hy hres hσ ht hKd hosc

theorem exists_abs_sum_cos_primeBlockSub_rpow_le :
    ∃ K > 0, ∀ (τ σ θ : ℝ) (m : ℕ), 0 < τ → 0 ≤ θ → τ ^ 2 ≤ Real.exp ((m : ℝ) + θ) →
      |σ| * Real.log (blockScale θ (m + 1)) ≤ 1 →
      |∑ p ∈ primeBlockSub θ m,
          Real.cos (τ * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
        ≤ K / (τ * Real.exp ((m : ℝ) + θ)) := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_sum_cos_primeBlockSub_le'
  refine ⟨K, hK0, fun τ σ θ m hτ hθ hτ2 hσ => ?_⟩
  have hrw : ∀ p ∈ primeBlockSub θ m,
      Real.cos (τ * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)
        = Real.cos (τ * Real.log ((p : ℕ) : ℝ)) / ((p : ℕ) : ℝ) ^ (1 + 2 * σ) := by
    intro p _
    have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
    rw [show (-1 - 2 * σ : ℝ) = -(1 + 2 * σ) by ring, Real.rpow_neg hp0.le]
    ring
  rw [Finset.sum_congr rfl hrw]
  exact hK τ σ θ m hτ hθ hτ2 hσ

theorem abs_sum_cos_pair_le_of_threshold {K Tsh τ₁ τ₂ σ θ : ℝ} {m : ℕ}
    (hK0 : 0 < K) (hTsh : 0 < Tsh)
    (hA : |∑ p ∈ primeBlockSub θ m,
        Real.cos (τ₁ * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
      ≤ K / (τ₁ * Real.exp ((m : ℝ) + θ)))
    (hC : |∑ p ∈ primeBlockSub θ m,
        Real.cos (τ₂ * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
      ≤ K / (τ₂ * Real.exp ((m : ℝ) + θ)))
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hT₁ : Tsh ≤ τ₁ * Real.exp θ) (hT₂ : Tsh ≤ τ₂ * Real.exp θ) :
    |∑ p ∈ primeBlockSub θ m,
        Real.cos (τ₁ * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
      + |∑ p ∈ primeBlockSub θ m,
          Real.cos (τ₂ * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)| / 2
      ≤ (3 / 2 * (K / Tsh)) * Real.exp (-(m : ℝ)) := by
  have hem : (0 : ℝ) < Real.exp ((m : ℝ)) := Real.exp_pos _
  have heθ : (0 : ℝ) < Real.exp θ := Real.exp_pos _
  
  have hkey : ∀ τ : ℝ, 0 < τ → Tsh ≤ τ * Real.exp θ →
      K / (τ * Real.exp ((m : ℝ) + θ)) ≤ (K / Tsh) * Real.exp (-(m : ℝ)) := by
    intro τ hτ hT
    have hτe : (0 : ℝ) < τ * Real.exp θ := by positivity
    have hsplit : τ * Real.exp ((m : ℝ) + θ) = (τ * Real.exp θ) * Real.exp ((m : ℝ)) := by
      rw [Real.exp_add]; ring
    have hrhs : (K / Tsh) * Real.exp (-(m : ℝ)) = K / (Tsh * Real.exp ((m : ℝ))) := by
      rw [Real.exp_neg]
      field_simp
    rw [hsplit, hrhs]
    exact div_le_div_of_nonneg_left hK0.le (by positivity)
      (mul_le_mul_of_nonneg_right hT hem.le)
  have h1 := le_trans hA (hkey τ₁ hτ₁ hT₁)
  have h2 := le_trans hC (hkey τ₂ hτ₂ hT₂)
  have hexp : (0 : ℝ) < Real.exp (-(m : ℝ)) := Real.exp_pos _
  linarith

lemma driftConstAdd_antitone {Kd θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂) :
    driftConstAdd Kd θ₂ ≤ driftConstAdd Kd θ₁ := by
  have hinv : (0 : ℝ) ≤ (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ :=
    (inv_pos.2 one_sub_exp_neg_half_pos).le
  have h1 : Real.exp (-(1 + θ₂)) ≤ Real.exp (-(1 + θ₁)) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-(θ₂ / 2)) ≤ Real.exp (-(θ₁ / 2)) := Real.exp_le_exp.2 (by linarith)
  have he2 : (0 : ℝ) < Real.exp 2 := Real.exp_pos _
  have he1 : (0 : ℝ) < Real.exp 1 := Real.exp_pos _
  rw [driftConstAdd, driftConstAdd]
  have hA : 120 * Real.exp 2 * Real.exp (-(1 + θ₂))
      ≤ 120 * Real.exp 2 * Real.exp (-(1 + θ₁)) := by nlinarith
  have hB : 76 * Real.exp 2 * (Real.exp 1 * Real.exp (-(θ₂ / 2))
        * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹)
      ≤ 76 * Real.exp 2 * (Real.exp 1 * Real.exp (-(θ₁ / 2))
        * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 he1.le) hinv)
      (by positivity)
  linarith

noncomputable def blockSlopeAdd (Kd θ : ℝ) : ℝ :=
  result2Slope (1 / 16) (9 / 2) + 2 + driftConstAdd Kd θ

lemma blockSlopeAdd_pos {Kd θ : ℝ} (hKd : 0 ≤ Kd) : 0 < blockSlopeAdd Kd θ := by
  have h := driftConstAdd_nonneg (Kd := Kd) (θ := θ) hKd
  have hs : 0 < result2Slope (1 / 16 : ℝ) (9 / 2 : ℝ) := by
    linarith [le_result2Slope (1 / 16 : ℝ) (9 / 2 : ℝ)]
  rw [blockSlopeAdd]
  linarith

lemma twenty_le_blockSlopeAdd {Kd θ : ℝ} (hKd : 0 ≤ Kd) : (20 : ℝ) ≤ blockSlopeAdd Kd θ := by
  have h := driftConstAdd_nonneg (Kd := Kd) (θ := θ) hKd
  have hs := le_result2Slope (1 / 16 : ℝ) (9 / 2 : ℝ)
  rw [blockSlopeAdd]
  linarith

lemma measurable_blockLocalLogAdd_weight (hX : IsRademacherPrimeValues X μ) (θ : ℝ)
    (w : Nat.Primes → ℂ) (m : ℕ) :
    Measurable (fun ω => ∑ p ∈ primeBlockSub θ m, localLogAdd (w p) (X (p : ℕ) ω)) :=
  Finset.measurable_sum _ fun p _ =>
    (measurable_localLogAdd (w p)).comp (hX.measurable (p : ℕ) p.2)

theorem proposition5_lower_rademacher_of_offset_of_cutoff
    (hX : IsRademacherPrimeValues X μ)
    {ϑ σ a Kd : ℝ} {t : ℕ → ℝ} {n y : ℕ} {s : ℂ} {M M' hf : ℕ → ℝ}
    (hϑ : (125 : ℝ) ≤ ϑ) (hy : blockCutoff ϑ n ≤ y)
    (hres : s.re = 1 / 2 + σ)
    (hσtop : |σ| * Real.log (blockScale ϑ (n + 1)) ≤ 1)
    (ht : ∀ m, m < n →
      |t m| * Real.log (blockScale ϑ (m + 1)) ≤ ((m : ℝ) + 1) ^ (-((2 : ℝ) / 3)))
    (hKd : 0 ≤ Kd)
    (hosc : ∀ m, m < n →
      |∑ p ∈ primeBlockSub ϑ m,
          Real.cos ((2 * s.im + t m) * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
        + |∑ p ∈ primeBlockSub ϑ m,
            Real.cos (2 * (s.im + t m) * Real.log ((p : ℕ) : ℝ))
              * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)| / 2
        ≤ Kd * Real.exp (-(m : ℝ)))
    (hV : ∀ m, m ≤ n →
      1 / 8 ≤ 2 * ((blockMatchedVarAdd X μ (y) s (blockOffsetWeight ϑ t s)
          (primeBlockSub ϑ m) : ℝ≥0) : ℝ)
        ∧ 2 * ((blockMatchedVarAdd X μ (y) s (blockOffsetWeight ϑ t s)
          (primeBlockSub ϑ m) : ℝ≥0) : ℝ) ≤ 9)
    (henvc : ∀ m, m < n →
      M' m + blockWindow m + 21
        ≤ 1 / 40 * Real.sqrt (Real.log (blockScale ϑ (m + 1))))
    (hM0 : ∀ j, 0 ≤ M j)
    (hMcap : ∀ j, 1 ≤ j → j ≤ n →
      blockSlopeAdd Kd 125 * j ≤ M j ∧
        blockSlopeAdd Kd 125 * j + j + hf j ≤ M j)
    (hMM : ∀ m, m < n → M m + M (m + 1) + blockWindow m ≤ M' m)
    (ha : max (max 1 (result2Threshold (1 / 16) (9 / 2) + 2 + driftConstAdd Kd ϑ))
      (4 + 2 * driftConstAdd Kd ϑ) ≤ a)
    (hn : 1 ≤ n) (hbig : 4 * Real.log n ^ 20 ≤ (n : ℝ))
    (hbig2 : 4 * Real.log n ^ 8 ≤ (n : ℝ) * (1 / 16))
    (hhf : ∀ j, 1 ≤ j → j ≤ n → |hf j| ≤ 10 * Real.log j) :
    result1LowerConst (1 / 16) (9 / 2) / 2 / 4 * min 1 (a / Real.sqrt n)
      ≤ ((tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) (y) s μ)
          (barrierEvent
            (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
              localLogAdd (blockOffsetWeight ϑ t s p) (X (p : ℕ) ω)) n
            (fun j => -a - blockSlopeAdd Kd 125 * j)
            (fun j => a + j + hf j))).toReal := by
  obtain ⟨Ω', mΩ', Q, G, N, v, hQ, hGw, hNm, hNG, hvlo, hvhi, hcmp⟩ :=
    exists_isGaussianWalk_rademacher_of_offset_of_cutoff hX hϑ hy hres hσtop hV henvc
  have hσ := hsigma_of_top hσtop
  have h14 : (14 : ℝ) ≤ ϑ := by linarith
  have hm3' : (3 : ℝ) ≤ ((0 : ℕ) : ℝ) + ϑ := by
    push_cast
    linarith
  have hs : 0 < s.re := re_pos_of_block hm3' hres (hσ 0 (Nat.zero_le n))
  have hP : IsProbabilityMeasure
      (tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) (y) s μ) :=
    isProbabilityMeasure_tiltedMeasure_rademacher hX (y) hs
  have hslope : result2Slope (1 / 16 : ℝ) (9 / 2 : ℝ) + 2 + driftConstAdd Kd ϑ
      ≤ blockSlopeAdd Kd 125 := by
    rw [blockSlopeAdd]
    linarith [driftConstAdd_antitone (Kd := Kd) hϑ]
  have hMcap' : ∀ j, 1 ≤ j → j ≤ n →
      (result2Slope (1 / 16 : ℝ) (9 / 2 : ℝ) + 2 + driftConstAdd Kd ϑ) * j ≤ M j ∧
        (result2Slope (1 / 16 : ℝ) (9 / 2 : ℝ) + 2 + driftConstAdd Kd ϑ) * j + j + hf j
          ≤ M j := by
    intro j hj1 hjn
    have hb := hMcap j hj1 hjn
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hmul := mul_le_mul_of_nonneg_right hslope hj
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  refine proposition5_lower (B := blockSlopeAdd Kd 125) hGw (by norm_num) hvlo hvhi
    (driftConstAdd_nonneg hKd) hslope _ hP _ N
    blockWindow M M' n (1 / 2) a hf
    (fun m => measurable_blockLocalLogAdd_weight hX ϑ (blockOffsetWeight ϑ t s) m) hNm hNG
    (fun j hj => abs_sum_blockGaussMeanAddAt_sub_le_of_offset hX h14 (by omega) hy hres
      (hσ n le_rfl) (fun m hm => ht m (by omega)) hKd (fun m hm => hosc m (by omega)))
    (fun m => blockWindow_pos m)
    (fun j _ => sum_inv_sq_range_le_two j) hM0 hMcap' hMM (by norm_num) le_rfl
    (hcmp 0 (Nat.zero_le n)) ha hn hbig hbig2 hhf

theorem proposition5_upper_rademacher_of_offset_of_cutoff
    (hX : IsRademacherPrimeValues X μ)
    {ϑ σ a Kd : ℝ} {t : ℕ → ℝ} {n y : ℕ} {s : ℂ} {M M' hf : ℕ → ℝ}
    (hϑ : (125 : ℝ) ≤ ϑ) (hy : blockCutoff ϑ n ≤ y)
    (hres : s.re = 1 / 2 + σ)
    (hσtop : |σ| * Real.log (blockScale ϑ (n + 1)) ≤ 1)
    (ht : ∀ m, m < n →
      |t m| * Real.log (blockScale ϑ (m + 1)) ≤ ((m : ℝ) + 1) ^ (-((2 : ℝ) / 3)))
    (hKd : 0 ≤ Kd)
    (hosc : ∀ m, m < n →
      |∑ p ∈ primeBlockSub ϑ m,
          Real.cos ((2 * s.im + t m) * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
        + |∑ p ∈ primeBlockSub ϑ m,
            Real.cos (2 * (s.im + t m) * Real.log ((p : ℕ) : ℝ))
              * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)| / 2
        ≤ Kd * Real.exp (-(m : ℝ)))
    (hV : ∀ m, m ≤ n →
      1 / 8 ≤ 2 * ((blockMatchedVarAdd X μ (y) s (blockOffsetWeight ϑ t s)
          (primeBlockSub ϑ m) : ℝ≥0) : ℝ)
        ∧ 2 * ((blockMatchedVarAdd X μ (y) s (blockOffsetWeight ϑ t s)
          (primeBlockSub ϑ m) : ℝ≥0) : ℝ) ≤ 9)
    (henvc : ∀ m, m < n →
      M' m + blockWindow m + 21
        ≤ 1 / 40 * Real.sqrt (Real.log (blockScale ϑ (m + 1))))
    (hM0 : ∀ j, 0 ≤ M j)
    (hMup : ∀ j : ℕ, a < (j : ℝ) → j ≤ n →
      (3 + blockSlopeAdd Kd 125) * a
        + blockSlopeAdd Kd 125 * j + j
        + 20 * Real.log j ≤ M j)
    (hMM : ∀ m, m < n → M m + M (m + 1) + blockWindow m ≤ M' m)
    (ha : max 1 (result1Threshold (1 / 16) (9 / 2)) ≤ a) (hn4 : 4 ≤ n)
    (hbig : 4 * Real.log n ^ 20 ≤ (n : ℝ))
    (hbig2 : 4 * Real.log n ^ 8 ≤ (n : ℝ) * (1 / 16))
    (hhf : ∀ j, 1 ≤ j → j ≤ n → |hf j| ≤ 10 * Real.log j) :
    ((tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) (y) s μ)
        (barrierEvent
          (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
            localLogAdd (blockOffsetWeight ϑ t s p) (X (p : ℕ) ω)) n
          (fun j => -a - blockSlopeAdd Kd 125 * j)
          (fun j => a + j + hf j))).toReal
      ≤ 2 * result1Const (1 / 16) (9 / 2)
          * (Real.sqrt 2 * (15 + blockSlopeAdd Kd 125
              + 2 * driftConstAdd Kd ϑ + 10 * Real.log 2))
        * min 1 (a / Real.sqrt n) := by
  obtain ⟨Ω', mΩ', Q, G, N, v, hQ, hGw, hNm, hNG, hvlo, hvhi, hcmp⟩ :=
    exists_isGaussianWalk_rademacher_of_offset_of_cutoff hX hϑ hy hres hσtop hV henvc
  have hσ := hsigma_of_top hσtop
  have h14 : (14 : ℝ) ≤ ϑ := by linarith
  have hm3' : (3 : ℝ) ≤ ((0 : ℕ) : ℝ) + ϑ := by
    push_cast
    linarith
  have hs : 0 < s.re := re_pos_of_block hm3' hres (hσ 0 (Nat.zero_le n))
  have hP : IsProbabilityMeasure
      (tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) (y) s μ) :=
    isProbabilityMeasure_tiltedMeasure_rademacher hX (y) hs
  
  have hcmp' : IsWindowComparison
      (tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) (y) s μ) Q
      (fun m ω => ∑ p ∈ primeBlockSub ϑ (m + ⌊a⌋₊),
        localLogAdd (blockOffsetWeight ϑ t s p) (X (p : ℕ) ω))
      (fun m => N (m + ⌊a⌋₊)) (fun m => blockWindow (m + ⌊a⌋₊))
      (fun m => M' (m + ⌊a⌋₊)) (n - ⌊a⌋₊) (1 / 2) := by
    by_cases hk : ⌊a⌋₊ ≤ n
    · exact hcmp ⌊a⌋₊ hk
    · rw [show n - ⌊a⌋₊ = 0 from by omega]
      exact isWindowComparison_zero _ _ _ _ (by norm_num)
  exact proposition5_upper hGw (by norm_num) hvlo hvhi (driftConstAdd_nonneg hKd)
    (blockSlopeAdd_pos hKd)
    _ hP _ N blockWindow M M' n (1 / 2) a hf
    (fun m => measurable_blockLocalLogAdd_weight hX ϑ (blockOffsetWeight ϑ t s) m) hNm hNG
    (fun j hj => abs_sum_blockGaussMeanAddAt_sub_le_of_offset hX h14 (by omega) hy hres
      (hσ n le_rfl) (fun m hm => ht m (by omega)) hKd (fun m hm => hosc m (by omega)))
    (fun m => blockWindow_pos m)
    (fun j _ => sum_inv_sq_range_le_two j) hM0 hMup hMM (by norm_num) le_rfl hcmp' ha hn4
    hbig hbig2 hhf

noncomputable def blockOffsetThresholdAdd (Kd : ℝ) : ℝ :=
  max 125 (2 * Real.log (80 * (4 * blockSlopeAdd Kd 125 + 76)) - 1)

lemma le_blockOffsetThresholdAdd (Kd : ℝ) : (125 : ℝ) ≤ blockOffsetThresholdAdd Kd :=
  le_max_left _ _

lemma envelope_of_le_add {Kd ϑ a : ℝ} {m : ℕ} (hKd : 0 ≤ Kd)
    (hϑ : blockOffsetThresholdAdd Kd ≤ ϑ) (ha : 1 ≤ a) :
    2 * (3 + blockSlopeAdd Kd 125) * min a ((m : ℝ) + 1)
        + blockSlopeAdd Kd 125 * (2 * (m : ℝ) + 1)
        + (2 * (m : ℝ) + 1) + 40 * Real.log ((m : ℝ) + 1) + 28
      ≤ 1 / 40 * Real.sqrt (Real.log (blockScale ϑ (m + 1))) := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hB0 : (0 : ℝ) < blockSlopeAdd Kd 125 := blockSlopeAdd_pos hKd
  have hsq : Real.sqrt (Real.log (blockScale ϑ (m + 1)))
      = Real.exp ((((m : ℝ) + 1) + ϑ) / 2) := by
    rw [log_blockScale, ← Real.exp_half]
    congr 2
    push_cast
    ring
  
  have hkey : 80 * (4 * blockSlopeAdd Kd 125 + 76) ≤ Real.exp ((1 + ϑ) / 2) := by
    have hpos : (0 : ℝ) < 80 * (4 * blockSlopeAdd Kd 125 + 76) := by linarith
    have hlog : Real.log (80 * (4 * blockSlopeAdd Kd 125 + 76)) ≤ (1 + ϑ) / 2 := by
      have := le_trans (le_max_right (125 : ℝ) _) hϑ
      linarith
    calc 80 * (4 * blockSlopeAdd Kd 125 + 76)
        = Real.exp (Real.log (80 * (4 * blockSlopeAdd Kd 125 + 76))) := (Real.exp_log hpos).symm
      _ ≤ Real.exp ((1 + ϑ) / 2) := Real.exp_le_exp.2 hlog
  have hexpm : ((m : ℝ) + 1) / 2 ≤ Real.exp ((m : ℝ) / 2) := by
    linarith [Real.add_one_le_exp ((m : ℝ) / 2)]
  have hsplit : Real.exp ((((m : ℝ) + 1) + ϑ) / 2)
      = Real.exp ((1 + ϑ) / 2) * Real.exp ((m : ℝ) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hlogm : Real.log ((m : ℝ) + 1) ≤ (m : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) + 1 by linarith)]
  have hmin : min a ((m : ℝ) + 1) ≤ (m : ℝ) + 1 := min_le_right _ _
  have hmin0 : (0 : ℝ) ≤ min a ((m : ℝ) + 1) := le_min (by linarith) (by linarith)
  have hlhs : 2 * (3 + blockSlopeAdd Kd 125) * min a ((m : ℝ) + 1)
      + blockSlopeAdd Kd 125 * (2 * (m : ℝ) + 1)
      + (2 * (m : ℝ) + 1) + 40 * Real.log ((m : ℝ) + 1) + 28
        ≤ (4 * blockSlopeAdd Kd 125 + 76) * ((m : ℝ) + 1) := by
    nlinarith [hmin, hmin0, hlogm, hm0, hB0]
  have hrhs : (4 * blockSlopeAdd Kd 125 + 76) * ((m : ℝ) + 1)
      ≤ 1 / 40 * Real.exp ((((m : ℝ) + 1) + ϑ) / 2) := by
    rw [hsplit]
    have hstep : 80 * (4 * blockSlopeAdd Kd 125 + 76) * (((m : ℝ) + 1) / 2)
        ≤ Real.exp ((1 + ϑ) / 2) * Real.exp ((m : ℝ) / 2) :=
      mul_le_mul hkey hexpm (by linarith) (le_trans (by linarith) hkey)
    linarith
  rw [hsq]
  linarith

set_option maxHeartbeats 400000 in

theorem exists_const_proposition5_rademacher_of_offset_of_cutoff :
    ∃ (ϑ₀ : ℝ) (n₀ : ℕ) (a₀ α A B Tsh : ℝ),
      0 < α ∧ 0 < A ∧ 20 ≤ B ∧ 0 < Tsh ∧
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsRademacherPrimeValues Y ν →
        ∀ (ϑ σ a : ℝ) (n y : ℕ) (s : ℂ) (t hf : ℕ → ℝ),
          ϑ₀ ≤ ϑ → blockCutoff ϑ n ≤ y → s.re = 1 / 2 + σ →
          |σ| * Real.log (blockScale ϑ (n + 1)) ≤ 1 / 10 →
          (∀ m, m < n →
            |t m| * Real.log (blockScale ϑ (m + 1)) ≤ ((m : ℝ) + 1) ^ (-((2 : ℝ) / 3))) →
          (∀ m, m ≤ n →
            0 < 2 * s.im + t m ∧ (2 * s.im + t m) ^ 2 ≤ Real.exp ϑ
              ∧ Tsh ≤ (2 * s.im + t m) * Real.exp ϑ
              ∧ 0 < 2 * (s.im + t m) ∧ (2 * (s.im + t m)) ^ 2 ≤ Real.exp ϑ
              ∧ Tsh ≤ 2 * (s.im + t m) * Real.exp ϑ) →
          a₀ ≤ a → n₀ ≤ n →
          (∀ j, 1 ≤ j → j ≤ n → |hf j| ≤ 10 * Real.log j) →
            α * min 1 (a / Real.sqrt n)
                ≤ ((tiltedMeasure (fun ω => squarefreeExtension fun p => Y p ω)
                      (y) s ν)
                    (barrierEvent
                      (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                        localLogAdd (blockOffsetWeight ϑ t s p) (Y (p : ℕ) ω)) n
                      (fun j => -a - B * j) (fun j => a + j + hf j))).toReal
              ∧ ((tiltedMeasure (fun ω => squarefreeExtension fun p => Y p ω)
                      (y) s ν)
                    (barrierEvent
                      (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                        localLogAdd (blockOffsetWeight ϑ t s p) (Y (p : ℕ) ω)) n
                      (fun j => -a - B * j) (fun j => a + j + hf j))).toReal
                  ≤ A * min 1 (a / Real.sqrt n) := by
  obtain ⟨n₀, hn₀⟩ := exists_blockSizeThreshold
  obtain ⟨Tsh, hTsh0, HV⟩ := exists_blockMatchedVarAdd_concrete_of_offset_top
  obtain ⟨K, hK0, HK⟩ := exists_abs_sum_cos_primeBlockSub_rpow_le
  set Kd : ℝ := 3 / 2 * (K / Tsh) with hKddef
  have hKd : (0 : ℝ) ≤ Kd := by
    rw [hKddef]
    positivity
  have hB0 : (0 : ℝ) < blockSlopeAdd Kd 125 := blockSlopeAdd_pos hKd
  have hB20 : (20 : ℝ) ≤ blockSlopeAdd Kd 125 := twenty_le_blockSlopeAdd hKd
  have hdc0 : (0 : ℝ) ≤ driftConstAdd Kd 125 := driftConstAdd_nonneg hKd
  have hRC1 : (1 : ℝ) ≤ result1Const (1 / 16) (9 / 2) := one_le_result1Const _ _
  have h2s : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨blockOffsetThresholdAdd Kd, n₀,
    max (max 1 (result2Threshold (1 / 16) (9 / 2) + 2 + driftConstAdd Kd 125))
      (max (4 + 2 * driftConstAdd Kd 125) (max 1 (result1Threshold (1 / 16) (9 / 2)))),
    result1LowerConst (1 / 16) (9 / 2) / 2 / 4,
    2 * result1Const (1 / 16) (9 / 2)
      * (Real.sqrt 2 * (15 + blockSlopeAdd Kd 125 + 2 * driftConstAdd Kd 125 + 10 * Real.log 2)),
    blockSlopeAdd Kd 125, Tsh, ?_, ?_, hB20, hTsh0, ?_⟩
  · have hlc : (0 : ℝ) < result1LowerConst (1 / 16) (9 / 2) :=
      result1LowerConst_pos (by norm_num) (by norm_num)
    linarith
  · have hp1 : (0 : ℝ) < 2 * result1Const (1 / 16) (9 / 2) := by linarith
    have hin : (0 : ℝ)
        < 15 + blockSlopeAdd Kd 125 + 2 * driftConstAdd Kd 125 + 10 * Real.log 2 := by
      linarith
    exact mul_pos hp1 (by nlinarith [h2s, hin])
  intro Ω' _ Y ν hY ϑ σ a n y s t hf hϑ hy hres hσtop ht hfreq ha hn hhf
  have h125 : (125 : ℝ) ≤ ϑ := le_trans (le_blockOffsetThresholdAdd Kd) hϑ
  have hϑ0 : (0 : ℝ) ≤ ϑ := by linarith
  obtain ⟨hn4, hbig, hbig2⟩ := hn₀ n hn
  have hn1 : 1 ≤ n := by omega
  have hσtop1 : |σ| * Real.log (blockScale ϑ (n + 1)) ≤ 1 := by linarith
  have hσm : ∀ m : ℕ, m ≤ n → |σ| * Real.log (blockScale ϑ (m + 1)) ≤ 1 / 10 := by
    intro m hmn
    have h := sigma_le_mul_exp_sub ϑ σ (1 / 10) hσtop (m := m) (n := n)
    have hle : Real.exp ((m : ℝ) - n) ≤ 1 := by
      refine Real.exp_le_one_iff.2 ?_
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith
    nlinarith [h, hle, Real.exp_pos ((m : ℝ) - n)]
  have hm3' : (3 : ℝ) ≤ ((0 : ℕ) : ℝ) + ϑ := by
    push_cast
    linarith
  have hs : 0 < s.re := re_pos_of_block hm3' hres (hsigma_of_top hσtop1 0 (Nat.zero_le n))
  
  have hV : ∀ m, m ≤ n →
      1 / 8 ≤ 2 * ((blockMatchedVarAdd Y ν (y) s (blockOffsetWeight ϑ t s)
          (primeBlockSub ϑ m) : ℝ≥0) : ℝ)
        ∧ 2 * ((blockMatchedVarAdd Y ν (y) s (blockOffsetWeight ϑ t s)
          (primeBlockSub ϑ m) : ℝ≥0) : ℝ) ≤ 9 := by
    intro m hmn
    obtain ⟨-, -, -, hτ0, hτsq, hT⟩ := hfreq m hmn
    have hm9 : (9 : ℝ) ≤ (m : ℝ) + ϑ := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hexp : Real.exp ϑ ≤ Real.exp ((m : ℝ) + ϑ) := by
      refine Real.exp_le_exp.2 ?_
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    refine HV Ω' Y ν hY ϑ σ (1 / 10) t m (y) s hs hres hm9 hϑ0
      (by norm_num) le_rfl (hσm m hmn) hτ0 (le_trans hτsq hexp) ?_
      (primeBlockSub_subset_primesBelowSub_of_le hmn hy)
    exact le_trans hT (mul_le_mul_of_nonneg_left hexp (by linarith))
  
  have hosc : ∀ m, m < n →
      |∑ p ∈ primeBlockSub ϑ m,
          Real.cos ((2 * s.im + t m) * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
        + |∑ p ∈ primeBlockSub ϑ m,
            Real.cos (2 * (s.im + t m) * Real.log ((p : ℕ) : ℝ))
              * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)| / 2
        ≤ Kd * Real.exp (-(m : ℝ)) := by
    intro m hmn
    obtain ⟨hτ10, hτ1sq, hT1, hτ20, hτ2sq, hT2⟩ := hfreq m hmn.le
    have hσ1 : |σ| * Real.log (blockScale ϑ (m + 1)) ≤ 1 := by
      linarith [hσm m hmn.le]
    have hexp : Real.exp ϑ ≤ Real.exp ((m : ℝ) + ϑ) := by
      refine Real.exp_le_exp.2 ?_
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hA := HK (2 * s.im + t m) σ ϑ m hτ10 hϑ0 (le_trans hτ1sq hexp) hσ1
    have hC := HK (2 * (s.im + t m)) σ ϑ m hτ20 hϑ0 (le_trans hτ2sq hexp) hσ1
    exact abs_sum_cos_pair_le_of_threshold hK0 hTsh0 hA hC hτ10 hτ20 hT1 hT2
  
  set M : ℕ → ℝ := fun j =>
    (3 + blockSlopeAdd Kd 125) * min a (j : ℝ) + blockSlopeAdd Kd 125 * (j : ℝ) + (j : ℝ)
      + 20 * Real.log (j : ℝ) with hMdef
  set M' : ℕ → ℝ := fun m => M m + M (m + 1) + blockWindow m with hM'def
  have ha1 : (1 : ℝ) ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hlogn : ∀ j : ℕ, (0 : ℝ) ≤ Real.log (j : ℝ) := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hj)
  have henvc : ∀ m, m < n →
      M' m + blockWindow m + 21
        ≤ 1 / 40 * Real.sqrt (Real.log (blockScale ϑ (m + 1))) := by
    intro m _
    have hW0 : (0 : ℝ) < blockWindow m := blockWindow_pos m
    have hW : blockWindow m ≤ 1 := by
      rw [blockWindow, div_le_one (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hlogm : Real.log (m : ℝ) ≤ Real.log ((m : ℝ) + 1) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp
      · exact Real.log_le_log (by exact_mod_cast hm0) (by linarith)
    have hminmono : min a (m : ℝ) ≤ min a ((m : ℝ) + 1) := min_le_min le_rfl (by linarith)
    have hmm : (3 + blockSlopeAdd Kd 125) * min a (m : ℝ)
        ≤ (3 + blockSlopeAdd Kd 125) * min a ((m : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hminmono (by linarith)
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hbud := envelope_of_le_add (Kd := Kd) (ϑ := ϑ) (a := a) (m := m) hKd hϑ ha1
    simp only [hM'def, hMdef, hcast]
    nlinarith [hbud, hlogm, hW, hW0, hmm]
  have hM0 : ∀ j, 0 ≤ M j := by
    intro j
    have hmin : (0 : ℝ) ≤ min a (j : ℝ) := le_min ha0 (Nat.cast_nonneg j)
    simp only [hMdef]
    nlinarith [hlogn j, Nat.cast_nonneg (α := ℝ) j, hB0, ha0, hmin]
  have hMcap : ∀ j, 1 ≤ j → j ≤ n →
      blockSlopeAdd Kd 125 * j ≤ M j ∧
        blockSlopeAdd Kd 125 * j + j + hf j ≤ M j := by
    intro j hj1 hjn
    have habs := abs_le.1 (hhf j hj1 hjn)
    have hmin : (0 : ℝ) ≤ min a (j : ℝ) := le_min ha0 (Nat.cast_nonneg j)
    simp only [hMdef]
    exact ⟨by nlinarith [hlogn j, ha0, hB0, hmin],
      by nlinarith [habs.2, hlogn j, ha0, hB0, hmin]⟩
  have hMup : ∀ j : ℕ, a < (j : ℝ) → j ≤ n →
      (3 + blockSlopeAdd Kd 125) * a + blockSlopeAdd Kd 125 * j + j
        + 20 * Real.log j ≤ M j := by
    intro j hj _
    have hmin : min a (j : ℝ) = a := min_eq_left hj.le
    simp only [hMdef, hmin]
    exact le_rfl
  have hMM : ∀ m, m < n → M m + M (m + 1) + blockWindow m ≤ M' m := by
    intro m _
    simp only [hM'def]
    exact le_rfl
  have hdc : driftConstAdd Kd ϑ ≤ driftConstAdd Kd 125 := driftConstAdd_antitone h125
  have halow : max (max 1 (result2Threshold (1 / 16) (9 / 2) + 2 + driftConstAdd Kd ϑ))
      (4 + 2 * driftConstAdd Kd ϑ) ≤ a := by
    refine max_le (max_le ?_ ?_) ?_
    · exact ha1
    · refine le_trans ?_ ha
      refine le_trans ?_ (le_max_left _ _)
      refine le_trans ?_ (le_max_right _ _)
      linarith
    · refine le_trans ?_ ha
      refine le_trans ?_ (le_max_right _ _)
      refine le_trans ?_ (le_max_left _ _)
      linarith
  have haup : max 1 (result1Threshold (1 / 16) (9 / 2)) ≤ a :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha
  refine ⟨proposition5_lower_rademacher_of_offset_of_cutoff hY h125 hy hres hσtop1 ht hKd
      hosc hV henvc
      hM0 hMcap hMM halow hn1 hbig hbig2 hhf, ?_⟩
  refine le_trans (proposition5_upper_rademacher_of_offset_of_cutoff hY h125 hy hres hσtop1
    ht hKd hosc hV henvc hM0 hMup hMM haup hn4 hbig hbig2 hhf) ?_
  have hmin0 : (0 : ℝ) ≤ min 1 (a / Real.sqrt n) := le_min zero_le_one (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ hmin0
  have hstep : 15 + blockSlopeAdd Kd 125 + 2 * driftConstAdd Kd ϑ + 10 * Real.log 2
      ≤ 15 + blockSlopeAdd Kd 125 + 2 * driftConstAdd Kd 125 + 10 * Real.log 2 := by linarith
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep (by linarith))
    (by linarith)

theorem exists_const_proposition5_rademacher_of_cutoff :
    ∃ (ϑ₀ : ℝ) (n₀ : ℕ) (a₀ α A B Tsh : ℝ),
      0 < α ∧ 0 < A ∧ 20 ≤ B ∧ 0 < Tsh ∧
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsRademacherPrimeValues Y ν →
        ∀ (ϑ σ a : ℝ) (n y : ℕ) (s : ℂ) (hf : ℕ → ℝ),
          ϑ₀ ≤ ϑ → blockCutoff ϑ n ≤ y → s.re = 1 / 2 + σ →
          |σ| * Real.log (blockScale ϑ (n + 1)) ≤ 1 / 10 →
          0 < 2 * s.im → (2 * s.im) ^ 2 ≤ Real.exp ϑ → Tsh ≤ 2 * s.im * Real.exp ϑ →
          a₀ ≤ a → n₀ ≤ n →
          (∀ j, 1 ≤ j → j ≤ n → |hf j| ≤ 10 * Real.log j) →
            α * min 1 (a / Real.sqrt n)
                ≤ ((tiltedMeasure (fun ω => squarefreeExtension fun p => Y p ω)
                      (y) s ν)
                    (barrierEvent
                      (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                        localLogAdd (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) n
                      (fun j => -a - B * j) (fun j => a + j + hf j))).toReal
              ∧ ((tiltedMeasure (fun ω => squarefreeExtension fun p => Y p ω)
                      (y) s ν)
                    (barrierEvent
                      (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                        localLogAdd (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) n
                      (fun j => -a - B * j) (fun j => a + j + hf j))).toReal
                  ≤ A * min 1 (a / Real.sqrt n) := by
  obtain ⟨ϑ₀, n₀, a₀, α, A, B, Tsh, hα, hA, hB, hTsh, H⟩ :=
    exists_const_proposition5_rademacher_of_offset_of_cutoff
  refine ⟨ϑ₀, n₀, a₀, α, A, B, Tsh, hα, hA, hB, hTsh, ?_⟩
  intro Ω' _ Y ν hY ϑ σ a n y s hf hϑ hy hres hσtop hτ0 hτsq hT ha hn hhf
  have h := H Ω' Y ν hY ϑ σ a n y s (fun _ => 0) hf hϑ hy hres hσtop
    (fun m _ => by
      simpa using Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1) _)
    (fun m _ => by
      exact ⟨by simpa using hτ0, by simpa using hτsq, by simpa using hT,
        by simpa using hτ0, by simpa using hτsq, by simpa using hT⟩)
    ha hn hhf
  simpa only [blockOffsetWeight_zero] using h

end RMF
end HarperUnit101
