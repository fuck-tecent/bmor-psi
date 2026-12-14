import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart014
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart017
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart032
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart034
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart035
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart036
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart037

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.Probability.RademacherRestrictedSecondMoment.Ranges -/
section HarperUnit132
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}

theorem integral_sq_setIntegral_indicator_normSq_le_rademacher {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsRademacherPrimeValues Y ν) (y : ℕ) {σ : ℝ}
    (hσ : 0 ≤ σ) (L : ℝ → Set Ω') (hLmeas : ∀ t, MeasurableSet (L t))
    (hSmeas : MeasurableSet {q : Ω' × ℝ | q.1 ∈ L q.2}) {T : Set ℝ} (hTm : MeasurableSet T)
    (hTsub : T ⊆ Set.Icc (-1 : ℝ) 1) {C Lc D ε : ℝ} (hC : 0 ≤ C) (hLc : 1 ≤ Lc)
    (hD : 0 ≤ D) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hpt : ∀ t ∈ T, ∀ u ∈ T, t ≠ u →
      (tiltedMeasure₂ (fun ω => squarefreeExtension fun p => Y p ω) y
            (shiftLine σ t) (shiftLine σ u) ν (L t ∩ L u)).toReal
          * (∫ ω, ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
                (shiftLine σ t) ω‖ ^ 2
              * ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
                  (shiftLine σ u) ω‖ ^ 2 ∂ν)
        ≤ outerEnvelope C Lc D ε |t - u|) :
    (∫ ω, (∫ t in T, Set.indicator (L t)
        (fun ω => ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
          (shiftLine σ t) ω‖ ^ 2) ω) ^ 2 ∂ν)
      ≤ (volume T).toReal * (2 * C * (1 + Real.log (2 * Lc)) + 2 * D / Real.log 2) := by
  have hTfin : volume T ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono hTsub) ?_)
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  rw [integral_sq_setIntegral_indicator_normSq_sqfree_eq hY y hσ L hLmeas hSmeas hTfin]
  have hnn : ∀ t u : ℝ, (0 : ℝ) ≤
      (tiltedMeasure₂ (fun ω => squarefreeExtension fun p => Y p ω) y
            (shiftLine σ t) (shiftLine σ u) ν (L t ∩ L u)).toReal
        * ∫ ω, ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
              (shiftLine σ t) ω‖ ^ 2
            * ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
                (shiftLine σ u) ω‖ ^ 2 ∂ν := fun t u =>
    mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun ω => by positivity)
  have hinner : ∀ t ∈ T, (∫ u in T,
      (tiltedMeasure₂ (fun ω => squarefreeExtension fun p => Y p ω) y
            (shiftLine σ t) (shiftLine σ u) ν (L t ∩ L u)).toReal
        * ∫ ω, ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
              (shiftLine σ t) ω‖ ^ 2
            * ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
                (shiftLine σ u) ω‖ ^ 2 ∂ν)
      ≤ 2 * C * (1 + Real.log (2 * Lc)) + 2 * D / Real.log 2 := by
    intro t ht
    have hmaj : IntegrableOn (fun u => outerEnvelope C Lc D ε |t - u|) T := by
      refine Measure.integrableOn_of_bounded (M := C * Lc + D / (ε * Real.log 2 ^ 2)) hTfin ?_ ?_
      · exact ((measurable_outerEnvelope C Lc D ε).comp
          ((measurable_const.sub measurable_id).norm)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun u => ?_
        rw [Real.norm_eq_abs,
          abs_of_nonneg (outerEnvelope_nonneg (Lc := Lc) hC (by linarith) hD hε0 _)]
        exact outerEnvelope_le (Lc := Lc) hC hD hε0 _
    calc (∫ u in T,
        (tiltedMeasure₂ (fun ω => squarefreeExtension fun p => Y p ω) y
              (shiftLine σ t) (shiftLine σ u) ν (L t ∩ L u)).toReal
          * ∫ ω, ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
                (shiftLine σ t) ω‖ ^ 2
              * ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
                  (shiftLine σ u) ω‖ ^ 2 ∂ν)
        ≤ ∫ u in T, outerEnvelope C Lc D ε |t - u| :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => hnn t u) hmaj
            (by
              have hne : ∀ᵐ u : ℝ, u ≠ t := by
                have h0 : (volume ({t} : Set ℝ)) = 0 := by simp
                filter_upwards [compl_mem_ae_iff.2 h0] with u hu
                simpa using hu
              filter_upwards [ae_restrict_mem hTm, ae_restrict_of_ae hne] with u hu hune
              exact hpt t ht u hu (Ne.symm hune))
      _ ≤ ∫ v in Set.Icc (-2 : ℝ) 2, outerEnvelope C Lc D ε |v| :=
          setIntegral_sub_le_of_subset
            (outerEnvelope_nonneg (Lc := Lc) hC (by linarith) hD hε0) hTsub (hTsub ht)
            (integrableOn_outerEnvelope (Lc := Lc) hC (by linarith) hD hε0 (-2 : ℝ) 2)
      _ ≤ 2 * C * (1 + Real.log (2 * Lc)) + 2 * D / Real.log 2 :=
          integral_outerEnvelope_le hC hLc hD hε0 hε1
  calc (∫ t in T, ∫ u in T,
        (tiltedMeasure₂ (fun ω => squarefreeExtension fun p => Y p ω) y
              (shiftLine σ t) (shiftLine σ u) ν (L t ∩ L u)).toReal
          * ∫ ω, ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
                (shiftLine σ t) ω‖ ^ 2
              * ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
                  (shiftLine σ u) ω‖ ^ 2 ∂ν)
      ≤ ∫ _t in T, (2 * C * (1 + Real.log (2 * Lc)) + 2 * D / Real.log 2) :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun t => integral_nonneg fun u => hnn t u)
          (integrableOn_const hTfin)
          ((ae_restrict_iff' hTm).2 (Filter.Eventually.of_forall fun t ht => hinner t ht))
    _ = (volume T).toReal • (2 * C * (1 + Real.log (2 * Lc)) + 2 * D / Real.log 2) :=
        setIntegral_const _
    _ = (volume T).toReal * (2 * C * (1 + Real.log (2 * Lc)) + 2 * D / Real.log 2) :=
        smul_eq_mul _ _

theorem integral_sq_setIntegral_indicator_normSq_le_of_cases_rademacher {Ω' : Type*}
    [MeasurableSpace Ω'] {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsRademacherPrimeValues Y ν)
    (y : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (L : ℝ → Set Ω') (hLmeas : ∀ t, MeasurableSet (L t))
    (hSmeas : MeasurableSet {q : Ω' × ℝ | q.1 ∈ L q.2}) {T : Set ℝ} (hTm : MeasurableSet T)
    (hTsub : T ⊆ Set.Icc (-(1 / 2) : ℝ) (1 / 2)) {C Lc D ε : ℝ} (hC : 0 ≤ C) (hLc : 1 ≤ Lc)
    (hD : 0 ≤ D) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hcrude : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → |t - u| ≤ ε →
      (tiltedMeasure₂ (fun ω => squarefreeExtension fun p => Y p ω) y
            (shiftLine σ t) (shiftLine σ u) ν (L t ∩ L u)).toReal
          * (∫ ω, ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
                (shiftLine σ t) ω‖ ^ 2
              * ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
                  (shiftLine σ u) ω‖ ^ 2 ∂ν)
        ≤ C * min Lc (1 / |t - u|))
    (hout : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → ε < |t - u| →
      (tiltedMeasure₂ (fun ω => squarefreeExtension fun p => Y p ω) y
            (shiftLine σ t) (shiftLine σ u) ν (L t ∩ L u)).toReal
          * (∫ ω, ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
                (shiftLine σ t) ω‖ ^ 2
              * ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
                  (shiftLine σ u) ω‖ ^ 2 ∂ν)
        ≤ D / (|t - u| * Real.log (2 / |t - u|) ^ 2)) :
    (∫ ω, (∫ t in T, Set.indicator (L t)
        (fun ω => ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
          (shiftLine σ t) ω‖ ^ 2) ω) ^ 2 ∂ν)
      ≤ (volume T).toReal * (2 * C * (1 + Real.log (2 * Lc)) + 2 * D / Real.log 2) := by
  have hTsub' : T ⊆ Set.Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [(hTsub ht).1], by linarith [(hTsub ht).2]⟩
  refine integral_sq_setIntegral_indicator_normSq_le_rademacher hY y hσ L hLmeas hSmeas hTm
    hTsub' hC hLc hD hε0 hε1 ?_
  intro t ht u hu htu
  have hτ0 : 0 < |t - u| := abs_pos.2 (sub_ne_zero.2 htu)
  have hτ1 : |t - u| ≤ 1 := by
    have h1 := hTsub ht
    have h2 := hTsub hu
    rw [abs_le]
    constructor
    · linarith [h1.1, h2.2]
    · linarith [h1.2, h2.1]
  exact le_outerEnvelope_of_cases hC (by linarith) hD hε0 hτ0 hτ1
    (fun h => hcrude t ht u hu htu h) (fun h => hout t ht u hu htu h)

end RMF
end HarperUnit132

/- Source: RMF.Probability.RestrictedSecondMoment.RangeNumerals -/
section HarperUnit133
open MeasureTheory ProbabilityTheory

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def primeIocTailConst : ℝ :=
  (Real.log 2 + 20 / Real.log 2) * (Real.exp (-1 : ℝ) * (1 - Real.exp (-1 : ℝ))⁻¹)

noncomputable def mertensIcoInvSubConst : ℝ := 2 * primesBelowInvLogLogConst

lemma mertensIcoInvSubConst_pos : 0 < mertensIcoInvSubConst := by
  have h := (exists_abs_sum_primesBelow_inv_sub_log_log_le_explicit).1
  rw [mertensIcoInvSubConst]
  positivity

theorem abs_sum_primesIco_inv_sub_le :
    ∀ N₁ N₂ : ℕ, 2 ≤ N₁ → N₁ ≤ N₂ →
      |∑ p ∈ primesIco (N₁ + 1) (N₂ + 1), ((p : ℝ))⁻¹
        - (Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ)))|
        ≤ mertensIcoInvSubConst := by
  obtain ⟨hC, h⟩ := exists_abs_sum_primesBelow_inv_sub_log_log_le_explicit
  rw [mertensIcoInvSubConst]
  set C : ℝ := primesBelowInvLogLogConst with hCdef
  refine fun N₁ N₂ hN₁ hN12 => ?_
  have hN₂ : 2 ≤ N₂ := le_trans hN₁ hN12
  have hsub : Nat.primesBelow (N₁ + 1) ⊆ Nat.primesBelow (N₂ + 1) := primesBelow_mono (by omega)
  have hsum : (∑ p ∈ primesIco (N₁ + 1) (N₂ + 1), ((p : ℝ))⁻¹)
      = (∑ p ∈ Nat.primesBelow (N₂ + 1), ((p : ℝ))⁻¹)
        - ∑ p ∈ Nat.primesBelow (N₁ + 1), ((p : ℝ))⁻¹ :=
    eq_sub_of_add_eq (Finset.sum_sdiff hsub)
  have h₁ := h N₁ hN₁
  have h₂ := h N₂ hN₂
  rw [hsum, abs_le]
  rw [abs_le] at h₁ h₂
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

noncomputable def cosRpowLowConst : ℝ := 4 * mertensIcoInvSubConst

lemma cosRpowLowConst_pos : 0 < cosRpowLowConst := by
  have h := mertensIcoInvSubConst_pos
  rw [cosRpowLowConst]
  positivity

theorem sum_two_add_two_cos_rpow_low_le :
    ∀ (t σ : ℝ), 0 ≤ σ → ∀ N₁ N₂ : ℕ, 2 ≤ N₁ → N₁ ≤ N₂ →
      (∑ p ∈ primesIco (N₁ + 1) (N₂ + 1),
          (2 + 2 * Real.cos (t * Real.log p)) * (p : ℝ) ^ (-1 - 2 * σ))
        ≤ 4 * (Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ))) + cosRpowLowConst := by
  have hmert := abs_sum_primesIco_inv_sub_le
  rw [cosRpowLowConst]
  set C : ℝ := mertensIcoInvSubConst with hCdef
  refine fun t σ hσ N₁ N₂ hN₁ hN12 => ?_
  have hterm : ∀ p ∈ primesIco (N₁ + 1) (N₂ + 1),
      (2 + 2 * Real.cos (t * Real.log p)) * (p : ℝ) ^ (-1 - 2 * σ) ≤ 4 * ((p : ℝ))⁻¹ := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (prime_of_mem_primesIco hp).one_lt.le
    have hrpow : (p : ℝ) ^ (-1 - 2 * σ) ≤ (p : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    have hcos : (2 : ℝ) + 2 * Real.cos (t * Real.log p) ≤ 4 := by
      linarith [Real.cos_le_one (t * Real.log p)]
    calc (2 + 2 * Real.cos (t * Real.log p)) * (p : ℝ) ^ (-1 - 2 * σ)
        ≤ 4 * (p : ℝ) ^ (-1 : ℝ) :=
          mul_le_mul hcos hrpow (by positivity) (by norm_num)
      _ = 4 * ((p : ℝ))⁻¹ := by rw [Real.rpow_neg_one]
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have h := hmert N₁ N₂ hN₁ hN12
  rw [abs_le] at h
  linarith [hsum, h.2]

noncomputable def pairIcoConst : ℝ := Real.exp (cosRpowLowConst + twoPointTailConst)

noncomputable def pairIcoConstAt (y : ℝ) : ℝ :=
  Real.exp (cosRpowLowConst + twoPointTailConstAt y)

lemma pairIcoConstAt_four_hundred : pairIcoConstAt 400 = pairIcoConst := rfl

lemma pairIcoConstAt_pos (y : ℝ) : 0 < pairIcoConstAt y := Real.exp_pos _

lemma one_le_pairIcoConstAt {y : ℝ} (hy : 400 ≤ y) : 1 ≤ pairIcoConstAt y :=
  Real.one_le_exp (by linarith [cosRpowLowConst_pos, twoPointTailConstAt_pos hy])

theorem integral_normSq_pairIco_le_at (y : ℝ) (hy : 400 ≤ y) :
    ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
      ∀ (σ t : ℝ) (N₁ N₂ : ℕ), 0 ≤ σ → y ≤ (N₁ : ℝ) → N₁ ≤ N₂ →
        (∫ ω, ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1) ((1 / 2 + σ : ℝ) : ℂ) ω‖ ^ 2
            * ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1)
                (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ)
          ≤ pairIcoConstAt y * (Real.log (N₂ : ℝ) / Real.log (N₁ : ℝ)) ^ 4 := by
  have h51 := abs_log_integral_two_point_le (Ω := Ω)
  have hsum := sum_two_add_two_cos_rpow_low_le
  rw [pairIcoConstAt]
  set C : ℝ := twoPointMomentConst with hCdef
  set D : ℝ := cosRpowLowConst with hDdef
  set T : ℝ := twoPointTailConstAt y with hTdef
  refine fun f μ hf σ t N₁ N₂ hσ hyN₁ hN12 => ?_
  have hN₁ : (400 : ℝ) ≤ (N₁ : ℝ) := le_trans hy hyN₁
  have hexp4 : ∀ r : ℝ, 0 < r → Real.exp (4 * Real.log r) = r ^ 4 := by
    intro r hr
    rw [show (4 : ℝ) * Real.log r = Real.log r + Real.log r + Real.log r + Real.log r by ring,
      Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hr]
    ring
  have hN₁pos : (0 : ℝ) < (N₁ : ℝ) := by linarith
  have hlogN : (1 : ℝ) ≤ Real.log (N₁ : ℝ) := by
    rw [Real.le_log_iff_exp_le hN₁pos]
    linarith [Real.exp_one_lt_d9]
  have hN₂R : ((N₁ : ℕ) : ℝ) ≤ ((N₂ : ℕ) : ℝ) := by exact_mod_cast hN12
  have hlogN₂ : (1 : ℝ) ≤ Real.log (N₂ : ℝ) := le_trans hlogN (Real.log_le_log hN₁pos hN₂R)
  have hre : (0 : ℝ) < 1 / 2 + σ := by linarith
  have hs₁ : (0 : ℝ) < (((1 / 2 + σ : ℝ) : ℂ)).re := by simpa using hre
  have hs₂ : (0 : ℝ) < ((((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re := by simpa using hre
  have hσ' : -(1 / Real.log ((N₂ : ℕ) : ℝ)) ≤ σ := by
    have hpos : (0 : ℝ) < Real.log ((N₂ : ℕ) : ℝ) := by linarith
    have : (0 : ℝ) ≤ 1 / Real.log ((N₂ : ℕ) : ℝ) := by positivity
    linarith
  have h := h51 f μ hf σ t ((N₁ : ℕ) : ℝ) ((N₂ : ℕ) : ℝ) (by exact_mod_cast hN₁) hN₂R hσ'
  rw [Nat.floor_natCast, Nat.floor_natCast] at h
  have herr : C / (Real.sqrt ((N₁ : ℕ) : ℝ) * Real.log ((N₁ : ℕ) : ℝ)) ≤ T :=
    twoPointMomentConst_div_le_tailAt hy hyN₁
  have hps := hsum t σ hσ N₁ N₂ (by exact_mod_cast (by linarith : (2 : ℝ) ≤ (N₁ : ℝ))) hN12
  rw [filter_prime_Ioc_eq_primesIco] at h
  rw [abs_le] at h
  have hlogE : Real.log (∫ ω, ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1)
        ((1 / 2 + σ : ℝ) : ℂ) ω‖ ^ 2
      * ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1)
          (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ)
      ≤ 4 * (Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ))) + (D + T) := by
    linarith [h.2, hps, herr]
  have hEpos := hf.integral_normSq_mul_normSq_Ico_pos (N₁ + 1) (N₂ + 1) hs₁ hs₂
  have hratio : (0 : ℝ) < Real.log (N₂ : ℝ) / Real.log (N₁ : ℝ) := by
    apply div_pos <;> linarith
  have hconv : Real.exp (4 * (Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ)))
      + (D + T)) = Real.exp (D + T) * (Real.log (N₂ : ℝ) / Real.log (N₁ : ℝ)) ^ 4 := by
    rw [← Real.log_div (by linarith) (by linarith), Real.exp_add, hexp4 _ hratio]
    ring
  calc (∫ ω, ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1) ((1 / 2 + σ : ℝ) : ℂ) ω‖ ^ 2
        * ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1)
            (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ)
      = Real.exp (Real.log (∫ ω, ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1)
            ((1 / 2 + σ : ℝ) : ℂ) ω‖ ^ 2
          * ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1)
              (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ)) :=
        (Real.exp_log hEpos).symm
    _ ≤ Real.exp (4 * (Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ))) + (D + T)) :=
        Real.exp_le_exp.2 hlogE
    _ = Real.exp (D + T) * (Real.log (N₂ : ℝ) / Real.log (N₁ : ℝ)) ^ 4 := hconv

lemma one_le_pairIcoConst : 1 ≤ pairIcoConst :=
  Real.one_le_exp (by linarith [cosRpowLowConst_pos, twoPointTailConst_pos])

theorem integral_normSq_pair_below_le_at (y : ℕ) (hy : 400 ≤ y) :
    ∀ (X : ℕ → Ω → ℂ) (μ : Measure Ω), IsSteinhausPrimeValues X μ →
      ∀ (σ t u : ℝ) (z : ℕ), 0 ≤ σ → (y : ℝ) ≤ (z : ℝ) →
        (∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => X p ω) (z + 1)
                (shiftLine σ t) ω‖ ^ 2
            * ‖randomEulerProduct (fun ω => compMultExtension fun p => X p ω) (z + 1)
                (shiftLine σ u) ω‖ ^ 2 ∂μ)
          ≤ (1 + eulerBound (y + 1) ^ 4) * pairIcoConstAt (y : ℝ) / Real.log (y : ℝ) ^ 4
              * Real.log (z : ℝ) ^ 4 := by
  have hyR : (400 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hlow := integral_normSq_pairIco_le_at (Ω := Ω) (y : ℝ) hyR
  have hK₁ : 0 < pairIcoConstAt (y : ℝ) := pairIcoConstAt_pos _
  set K₁ : ℝ := pairIcoConstAt (y : ℝ) with hK₁def
  have hlog400 : (0 : ℝ) < Real.log (y : ℝ) := Real.log_pos (by linarith)
  intro X μ hX σ t u z hσ hz
  haveI := hX.isProbabilityMeasure
  have hf : IsSteinhausRMF (fun ω => compMultExtension fun p => X p ω) μ := hX.isSteinhausRMF
  have hσ' : (0 : ℝ) < 1 / 2 + σ := by linarith
  have hs₁ : (0 : ℝ) < (((1 / 2 + σ : ℝ) : ℂ)).re := by simpa using hσ'
  have hs₂ : (0 : ℝ) < ((((1 / 2 + σ : ℝ) : ℂ) + ((u - t : ℝ) : ℂ) * Complex.I)).re := by
    simpa using hσ'
  have hh₁ : (1 : ℝ) / 2 ≤ (((1 / 2 + σ : ℝ) : ℂ)).re := by
    simpa using (by linarith : (1 : ℝ) / 2 ≤ 1 / 2 + σ)
  have hh₂ : (1 : ℝ) / 2 ≤ ((((1 / 2 + σ : ℝ) : ℂ) + ((u - t : ℝ) : ℂ) * Complex.I)).re := by
    simpa using (by linarith : (1 : ℝ) / 2 ≤ 1 / 2 + σ)
  have hzN : y ≤ z := by exact_mod_cast hz
  simp only [← randomEulerProductIco_zero]
  rw [integral_normSq_ico_pair_shift hX 0 (z + 1) hσ' t u, shiftLine_zero_height, shiftLine,
    hf.integral_normSq_mul_normSq_Ico_split (Nat.zero_le (y + 1))
      (by omega : y + 1 ≤ z + 1) hs₁ hs₂]
  have hbot : (∫ ω, ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) 0 (y + 1)
            ((1 / 2 + σ : ℝ) : ℂ) ω‖ ^ 2
        * ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) 0 (y + 1)
            (((1 / 2 + σ : ℝ) : ℂ) + ((u - t : ℝ) : ℂ) * Complex.I) ω‖ ^ 2 ∂μ)
      ≤ 1 + eulerBound (y + 1) ^ 4 := by
    have hae : ∀ᵐ ω ∂μ,
        ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) 0 (y + 1)
              ((1 / 2 + σ : ℝ) : ℂ) ω‖ ^ 2
            * ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) 0 (y + 1)
                (((1 / 2 + σ : ℝ) : ℂ) + ((u - t : ℝ) : ℂ) * Complex.I) ω‖ ^ 2
          ≤ 1 + eulerBound (y + 1) ^ 4 := by
      filter_upwards [ae_forall_norm_le_one hX norm_le_one_steinhausLaw (y + 1)] with ω hω
      rw [randomEulerProductIco_zero, randomEulerProductIco_zero]
      have h1 := norm_randomEulerProduct_le hω hh₁
      have h2 := norm_randomEulerProduct_le hω hh₂
      have hE : (0 : ℝ) ≤ eulerBound (y + 1) := eulerBound_nonneg (y + 1)
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2,
        pow_nonneg (norm_nonneg (randomEulerProduct
          (fun ω => compMultExtension fun p => X p ω) (y + 1) ((1 / 2 + σ : ℝ) : ℂ) ω)) 2,
        pow_nonneg hE 2, sq_nonneg (eulerBound (y + 1) ^ 2)]
    refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by positivity)
      (integrable_const _) hae) ?_
    simp
  have hmid := hlow (fun ω => compMultExtension fun p => X p ω) μ hf σ (u - t) y z hσ
    le_rfl hzN
  have hmid0 := (hf.integral_normSq_mul_normSq_Ico_pos (y + 1) (z + 1) hs₁ hs₂).le
  calc (∫ ω, ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) 0 (y + 1)
              ((1 / 2 + σ : ℝ) : ℂ) ω‖ ^ 2
          * ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) 0 (y + 1)
              (((1 / 2 + σ : ℝ) : ℂ) + ((u - t : ℝ) : ℂ) * Complex.I) ω‖ ^ 2 ∂μ)
        * ∫ ω, ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) (y + 1) (z + 1)
              ((1 / 2 + σ : ℝ) : ℂ) ω‖ ^ 2
            * ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) (y + 1) (z + 1)
                (((1 / 2 + σ : ℝ) : ℂ) + ((u - t : ℝ) : ℂ) * Complex.I) ω‖ ^ 2 ∂μ
      ≤ (1 + eulerBound (y + 1) ^ 4)
          * (K₁ * (Real.log (z : ℝ) / Real.log ((y : ℕ) : ℝ)) ^ 4) :=
        mul_le_mul hbot hmid hmid0 (by positivity)
    _ = (1 + eulerBound (y + 1) ^ 4) * K₁ / Real.log (y : ℝ) ^ 4 * Real.log (z : ℝ) ^ 4 := by
        rw [div_pow]
        field_simp

lemma eulerBound_mono {M N : ℕ} (h : M ≤ N) : eulerBound M ≤ eulerBound N := by
  unfold eulerBound
  refine Finset.prod_le_prod_of_subset_of_one_le₀ (Nat.primesBelow_mono h)
    (fun p hp => (inv_pos.2 (one_sub_inv_sqrt_pos (Nat.prime_of_mem_primesBelow hp))).le)
    (fun p hp _ => ?_)
  have hpos := one_sub_inv_sqrt_pos (Nat.prime_of_mem_primesBelow hp)
  rw [one_le_inv₀ hpos]
  have : 0 ≤ (Real.sqrt p)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  linarith

end RMF
end HarperUnit133

/- Source: RMF.Probability.StrongChaosMoment -/
section HarperUnit134
open MeasureTheory ProbabilityTheory

namespace RMF

private lemma max_one_mul_le_mul_max_one {u K : ℝ} (_hu : 0 ≤ u) (hK : 1 ≤ K) :
    max 1 (u * K) ≤ K * max 1 u := by
  rcases le_total (u * K) 1 with h | h
  · rw [max_eq_left h]
    nlinarith [le_max_left (1 : ℝ) u]
  · rw [max_eq_right h]
    nlinarith [le_max_right (1 : ℝ) u]

private lemma goodFamily_const_le_mul_sq {C₁ Cc A K : ℝ} (hCc : 0 < Cc) (hA : 0 ≤ A)
    (hK : 1 ≤ K) :
    3 * (max 1 C₁ + max 1 (2 * (Cc * K) * (A + 1))
        + 2 * (max 1 (2 * (Cc * K)) * max 1 (2 * (Cc * K)))
        + max 1 (2 * (Cc * K)) * max 1 C₁)
      ≤ 3 * (max 1 C₁ + max 1 (2 * Cc * (A + 1))
        + 2 * (max 1 (2 * Cc) * max 1 (2 * Cc))
        + max 1 (2 * Cc) * max 1 C₁) * K ^ 2 := by
  have hM₁ : (1 : ℝ) ≤ max 1 C₁ := le_max_left _ _
  have hMA : (1 : ℝ) ≤ max 1 (2 * Cc * (A + 1)) := le_max_left _ _
  have hMb : (1 : ℝ) ≤ max 1 (2 * Cc) := le_max_left _ _
  have heqA : 2 * (Cc * K) * (A + 1) = 2 * Cc * (A + 1) * K := by ring
  have heqb : 2 * (Cc * K) = 2 * Cc * K := by ring
  have hA' : max 1 (2 * (Cc * K) * (A + 1)) ≤ K * max 1 (2 * Cc * (A + 1)) := by
    rw [heqA]
    exact max_one_mul_le_mul_max_one (by positivity) hK
  have hb' : max 1 (2 * (Cc * K)) ≤ K * max 1 (2 * Cc) := by
    rw [heqb]
    exact max_one_mul_le_mul_max_one (by positivity) hK
  have hb0 : (0 : ℝ) ≤ max 1 (2 * (Cc * K)) := by linarith [le_max_left (1 : ℝ) (2 * (Cc * K))]
  have hK0 : (0 : ℝ) < K := by linarith
  have hsq : K ≤ K ^ 2 := by nlinarith
  nlinarith [mul_le_mul hb' hb' hb0 (by positivity : (0 : ℝ) ≤ K * max 1 (2 * Cc)),
    mul_le_mul_of_nonneg_right hb' (by linarith : (0 : ℝ) ≤ max 1 C₁),
    mul_nonneg (le_of_lt hK0) (by linarith : (0 : ℝ) ≤ max 1 (2 * Cc)),
    mul_nonneg (by linarith : (0 : ℝ) ≤ max 1 (2 * Cc)) (by linarith : (0 : ℝ) ≤ max 1 C₁)]

theorem exists_const_measureReal_notMem_harperGoodRangeAdd_window_raise_of_top {Ω' : Type*}
    [MeasurableSpace Ω'] :
    ∃ a₀ C : ℝ, 0 < C ∧
      ∀ (E₀ : ℝ) (d : ℕ), 0 ≤ E₀ → E₀ ≤ Real.exp d →
      ∀ (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'), IsRademacherPrimeValues Y ν →
        ∀ (D₀ : ℕ) (x δ η a c cr w : ℝ), 4 ≤ D₀ → 1 < x →
          ((harperDwExp D₀ cr w : ℕ) : ℝ) ≤ Real.log (Real.log x) →
          0 ≤ δ → 0 ≤ η → η ≤ E₀ → |δ| * Real.log x ≤ η → a₀ ≤ a → 20 ≤ c →
            ν.real {ω | ∃ h ∈ Set.Ioc w (w + 1),
                ω ∉ harperGoodRangeAdd Y c (harperDwExp D₀ cr w) x δ
                  (a + ((harperDwExp D₀ cr w - D₀ : ℕ) : ℝ))
                  (harperBlockCount (harperDwExp D₀ cr w) x - d) h}
              ≤ C * Real.exp D₀ * Real.exp (-(2 * a)) := by
  obtain ⟨a₀, C, hC, H⟩ :=
    exists_const_measureReal_notMem_harperGoodRangeAdd_of_top (Ω' := Ω')
  refine ⟨a₀, 2 * C, by linarith, ?_⟩
  intro E₀ d hE₀ hEd Y ν hY D₀ x δ η a c cr w hD₀ hx1 hDL hδ0 hη0 hηE hδx ha hc
  haveI := hY.isProbabilityMeasure
  set D : ℕ := harperDwExp D₀ cr w with hDdef
  set k : ℕ := D - D₀ with hkdef
  have hD₀D : D₀ ≤ D := by rw [hDdef]; exact le_harperDwExp D₀ cr w
  have hDk : D = D₀ + k := by omega
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hD4 : 4 ≤ D := le_trans hD₀ hD₀D
  have ha' : a₀ ≤ a + (k : ℝ) := by linarith

  have hsub : {ω : Ω' | ∃ h ∈ Set.Ioc w (w + 1),
      ω ∉ harperGoodRangeAdd Y c D x δ (a + (k : ℝ)) (harperBlockCount D x - d) h}
      ⊆ {ω | ∃ h ∈ Set.Ico w (w + 2),
        ω ∉ harperGoodRangeAdd Y c D x δ (a + (k : ℝ))
          (harperBlockCount D x - d) h} := by
    rintro ω ⟨h, hh, hnot⟩
    exact ⟨h, ⟨hh.1.le, by linarith [hh.2]⟩, hnot⟩
  
  have hoff : (0 : ℝ) ≤ harperOffset D x := by
    have h4 : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD4
    linarith [sub_one_le_harperOffset D x]
  have hwid : Real.exp (-((⌈(a + (k : ℝ)) / 4⌉₊ : ℝ) + harperOffset D x)) ≤ 2 := by
    have hceil : (0 : ℝ) ≤ ((⌈(a + (k : ℝ)) / 4⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
    have h := Real.exp_le_one_iff.2 (by linarith :
      -((⌈(a + (k : ℝ)) / 4⌉₊ : ℝ) + harperOffset D x) ≤ 0)
    linarith
  have hmain := H E₀ d hE₀ hEd Y ν hY D x δ η (a + (k : ℝ)) c w 2 hD4 hx1 hDL
    hδ0 hη0 hηE hδx ha' hc hwid
  refine le_trans (measureReal_mono hsub (measure_ne_top _ _)) (le_trans hmain ?_)
  
  have hcast : ((D : ℕ) : ℝ) = ((D₀ : ℕ) : ℝ) + (k : ℝ) := by rw [hDk]; push_cast; ring
  have hsplit : Real.exp ((D : ℕ) : ℝ) * Real.exp (-(2 * (a + (k : ℝ))))
      = Real.exp ((D₀ : ℕ) : ℝ) * Real.exp (-(2 * a)) * Real.exp (-(k : ℝ)) := by
    rw [hcast, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  have hkexp : Real.exp (-(k : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hpos : (0 : ℝ) < Real.exp ((D₀ : ℕ) : ℝ) * Real.exp (-(2 * a)) := by positivity
  calc C * Real.exp ((D : ℕ) : ℝ) * 2 * Real.exp (-(2 * (a + (k : ℝ))))
      = 2 * C * (Real.exp ((D₀ : ℕ) : ℝ) * Real.exp (-(2 * a)) * Real.exp (-(k : ℝ))) := by
        rw [← hsplit]; ring
    _ ≤ 2 * C * (Real.exp ((D₀ : ℕ) : ℝ) * Real.exp (-(2 * a)) * 1) := by
        have := mul_le_mul_of_nonneg_left hkexp hpos.le
        nlinarith
    _ = 2 * C * Real.exp ((D₀ : ℕ) : ℝ) * Real.exp (-(2 * a)) := by ring

theorem exists_const_harperGoodRangeAdd_bounds_window_rademacher_of_top {Ω' : Type*}
    [MeasurableSpace Ω'] :
    ∃ (D₀ : ℕ) (a₀ Cc B cr : ℝ), 4 ≤ D₀ ∧ 0 < Cc ∧ 20 ≤ B ∧ 0 < cr ∧
      ∀ (E₀ : ℝ) (d : ℕ), 0 ≤ E₀ → 10 * E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
      ∀ (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'), IsRademacherPrimeValues Y ν →
        ∀ (x σ η a w : ℝ), x₀ ≤ x → 0 ≤ σ → 0 ≤ η → η ≤ E₀ → |σ| * Real.log x ≤ η →
          a₀ ≤ a → 1 ≤ a → 1 ≤ w →
          harperWindowLevel cr w ≤ Real.log (Real.log x) / 3 →
            ν.real {ω | ∃ h ∈ Set.Ioc w (w + 1),
                ω ∉ harperGoodRangeAdd Y B (harperDwExp D₀ cr w) x σ
                  (a + ((harperDwExp D₀ cr w - D₀ : ℕ) : ℝ))
                  (harperBlockCount (harperDwExp D₀ cr w) x - d) h}
              ≤ Cc * (((harperDwExp D₀ cr w - D₀ : ℕ) : ℝ) + 1) * Real.exp (-(2 * a))
            ∧ (8 * (⌈a / 4⌉₊ : ℝ) ≤ (harperBlockCount D₀ x : ℝ) →
              (∫ ω, restrictedChaosWindowShift
                  (fun ω => squarefreeExtension fun p => Y p ω) x σ w
                  (fun h => harperGoodRangeAdd Y B (harperDwExp D₀ cr w) x σ
                    (a + ((harperDwExp D₀ cr w - D₀ : ℕ) : ℝ))
                    (harperBlockCount (harperDwExp D₀ cr w) x - d) h) ω ∂ν)
                ≤ Cc * (((harperDwExp D₀ cr w - D₀ : ℕ) : ℝ) + 1)
                  * min 1 (a / Real.sqrt ((harperBlockCount D₀ x : ℝ) - (⌈a / 4⌉₊ : ℝ)))) := by
  obtain ⟨D₀, -, a₁, Cq, B, cr, hD₀, hCq, hB, hcr, HQ₀⟩ :=
    exists_const_integral_restrictedChaosWindowShift_raise_le_rademacher_of_drop_wide
  obtain ⟨a₂, Cb, hCb, HB⟩ :=
    exists_const_measureReal_notMem_harperGoodRangeAdd_window_raise_of_top (Ω' := Ω')
  obtain ⟨x₂, hx₂⟩ := exists_harperThreshold_of_blockCount (2 * D₀ + 4) 0
  refine ⟨D₀, max (max a₁ a₂) 1, max (Cb * Real.exp D₀) Cq, B, cr,
    hD₀, lt_of_lt_of_le hCb (le_trans (by nlinarith [Real.one_le_exp (Nat.cast_nonneg (α := ℝ) D₀)])
      (le_max_left _ _)), hB, hcr, ?_⟩
  intro E₀ d hE₀ hE₁
  obtain ⟨x₁, HQ⟩ := HQ₀ E₀ d hE₀ hE₁
  have hEd : E₀ ≤ Real.exp d := by linarith
  refine ⟨max x₁ x₂, ?_⟩
  intro Y ν hY x σ η a w hx hσ0 hη0 hηE hσx ha ha1 hw hcut
  have hx₁ : x₁ ≤ x := le_trans (le_max_left _ _) hx
  obtain ⟨hx1, hDL2, -⟩ := hx₂ x (le_trans (le_max_right _ _) hx)
  have ha₁ : a₁ ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have ha₂ : a₂ ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have hD₀R : (0 : ℝ) ≤ (D₀ : ℝ) := Nat.cast_nonneg _
  have hcast : ((2 * D₀ + 4 : ℕ) : ℝ) = 2 * (D₀ : ℝ) + 4 := by push_cast; ring
  have hΛ : 2 * ((D₀ : ℝ) + ((max (2 * 0) (0 + 0) : ℕ) : ℝ) + 2) ≤ Real.log (Real.log x) := by
    rw [hcast] at hDL2
    simp only [Nat.mul_zero, Nat.add_zero, Nat.max_self, Nat.cast_zero]
    linarith
  have hDL : ((harperDwExp D₀ cr w : ℕ) : ℝ) ≤ Real.log (Real.log x) :=
    (harper_block_count_of_window_wide (D₀ := D₀) (d := 0) (n₀ := 0) hcut hΛ).2.1
  have hk1 : (1 : ℝ) ≤ ((harperDwExp D₀ cr w - D₀ : ℕ) : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (harperDwExp D₀ cr w - D₀)]
  have hCb0 : Cb * Real.exp D₀ ≤ max (Cb * Real.exp D₀) Cq := le_max_left _ _
  have hCq0 : Cq ≤ max (Cb * Real.exp D₀) Cq := le_max_right _ _
  have hCm : (0 : ℝ) < max (Cb * Real.exp D₀) Cq := lt_of_lt_of_le hCq hCq0
  constructor
  · refine le_trans
      (HB E₀ d hE₀ hEd Y ν hY D₀ x σ η a B cr w hD₀ hx1 hDL hσ0 hη0 hηE hσx ha₂ hB) ?_
    have hexp : (0 : ℝ) < Real.exp (-(2 * a)) := Real.exp_pos _
    have h1 : Cb * Real.exp D₀
        ≤ max (Cb * Real.exp D₀) Cq * (((harperDwExp D₀ cr w - D₀ : ℕ) : ℝ) + 1) := by
      nlinarith
    exact mul_le_mul_of_nonneg_right h1 hexp.le
  · intro hR
    refine le_trans (HQ Ω' Y ν hY x σ η a w hx₁ hσ0 hη0 hηE hσx ha₁ ha1 hw hcut hR) ?_
    have hmin0 : (0 : ℝ)
        ≤ min 1 (a / Real.sqrt ((harperBlockCount D₀ x : ℝ) - (⌈a / 4⌉₊ : ℝ))) :=
      le_min zero_le_one (div_nonneg (by linarith) (Real.sqrt_nonneg _))
    have h1 : Cq * (((harperDwExp D₀ cr w - D₀ : ℕ) : ℝ) + 1)
        ≤ max (Cb * Real.exp D₀) Cq * (((harperDwExp D₀ cr w - D₀ : ℕ) : ℝ) + 1) := by
      nlinarith
    calc Cq * ((((harperDwExp D₀ cr w - D₀ : ℕ) : ℝ) + 1)
          * min 1 (a / Real.sqrt ((harperBlockCount D₀ x : ℝ) - (⌈a / 4⌉₊ : ℝ))))
        = Cq * (((harperDwExp D₀ cr w - D₀ : ℕ) : ℝ) + 1)
            * min 1 (a / Real.sqrt ((harperBlockCount D₀ x : ℝ) - (⌈a / 4⌉₊ : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hmin0

theorem exists_const_integral_chaosWindowShift_rpow_le_rademacher_of_top {Ω' : Type*}
    [MeasurableSpace Ω'] :
    ∃ (D₀ : ℕ) (C cr : ℝ), 0 < C ∧ 0 < cr ∧
      ∀ (E₀ : ℝ) (d : ℕ), 0 ≤ E₀ → 10 * E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
      ∀ (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'), IsRademacherPrimeValues Y ν →
        ∀ x σ η q w : ℝ, x₀ ≤ x → 0 ≤ σ → 0 ≤ η → η ≤ E₀ →
          |σ| * Real.log x ≤ η → 0 ≤ q → q ≤ 1 → 1 ≤ w →
          harperWindowLevel cr w ≤ Real.log (Real.log x) / 3 →
          (∫ ω, chaosWindowShift
              (fun ω => squarefreeExtension fun p => Y p ω) x σ w ω ^ q ∂ν)
            ≤ C * (((harperDwExp D₀ cr w - D₀ : ℕ) : ℝ) + 1) ^ 2
              * (1 + (1 - q) * Real.sqrt ((harperBlockCount D₀ x / 4 : ℕ) : ℝ)) ^ (-q) := by
  obtain ⟨D₀, a₀c, Cc, B, cr, hD₀, hCc, hB, hcr, H₂₀⟩ :=
    exists_const_harperGoodRangeAdd_bounds_window_rademacher_of_top (Ω' := Ω')
  obtain ⟨CM, hCM, hMert⟩ := exists_const_inv_log_mul_integral_normSq_shift_le_rademacher
  obtain ⟨x₂, hx₂⟩ := exists_harperThreshold_of_blockCount D₀ (4 * ⌈max (max a₀c 1) 3⌉₊ ^ 2)
  have hA0 : (0 : ℝ) ≤ max (max a₀c 1) 3 := by
    have : (3 : ℝ) ≤ max (max a₀c 1) 3 := le_max_right _ _
    linarith
  have hM1 : (1 : ℝ) ≤ max 1 CM := le_max_left _ _
  have hMA : (1 : ℝ) ≤ max 1 (2 * Cc * (max (max a₀c 1) 3 + 1)) := le_max_left _ _
  have hMb : (1 : ℝ) ≤ max 1 (2 * Cc) := le_max_left _ _
  have hCout : (0 : ℝ) < 3 * (max 1 CM + max 1 (2 * Cc * (max (max a₀c 1) 3 + 1))
      + 2 * (max 1 (2 * Cc) * max 1 (2 * Cc)) + max 1 (2 * Cc) * max 1 CM) := by nlinarith
  refine ⟨D₀,
    3 * (max 1 CM + max 1 (2 * Cc * (max (max a₀c 1) 3 + 1))
      + 2 * (max 1 (2 * Cc) * max 1 (2 * Cc))
      + max 1 (2 * Cc) * max 1 CM), cr, hCout, hcr, ?_⟩
  intro E₀ d hE₀ hE₁
  obtain ⟨x₁, H₂⟩ := H₂₀ E₀ d hE₀ hE₁
  refine ⟨max (max x₁ x₂) 2, ?_⟩
  intro Y ν hY x σ η q w hx hσ0 hη0 hηE hσ hq0 hq1 hw hcut
  haveI := hY.isProbabilityMeasure
  have hxa : max x₁ x₂ ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_max_left _ _) hxa
  obtain ⟨hxgt1, -, hcount⟩ := hx₂ x (le_trans (le_max_right _ _) hxa)
  have hYm : ∀ p : Nat.Primes, Measurable (Y ((p : Nat.Primes) : ℕ)) :=
    fun p => hY.measurable _ (p : Nat.Primes).2
  have hσre : (0 : ℝ) < 1 / 2 + σ := by linarith
  set K : ℝ := ((harperDwExp D₀ cr w - D₀ : ℕ) : ℝ) + 1 with hKdef
  have hK1 : (1 : ℝ) ≤ K := by
    rw [hKdef]; linarith [Nat.cast_nonneg (α := ℝ) (harperDwExp D₀ cr w - D₀)]
  have hC₂ : (0 : ℝ) < Cc * K := by positivity
  have hT2 : ⌈max (max a₀c 1) 3⌉₊ ^ 2 ≤ harperBlockCount D₀ x / 4 := by
    refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
    rw [Nat.mul_comm]
    exact hcount
  
  have hmean : (∫ ω, chaosWindowShift
      (fun ω => squarefreeExtension fun p => Y p ω) x σ w ω ∂ν) ≤ CM := by
    have h := integral_rpow_chaosWindowShift_le_rademacher hY hxgt1 hσre w
      (q := 1) zero_le_one le_rfl
    simp only [Real.rpow_one] at h
    exact le_trans h (hMert Ω' Y ν hY x σ hx2 hσ0)
  refine le_trans (integral_rpow_le_of_goodFamily_rademacher (n₀ := 0) (w := w)
    (t := harperBlockCount D₀ x / 4) (a₀ := max a₀c 1) (C₁ := CM) (C₂ := Cc * K)
    hY hx2 hxgt1 hσ0 hq0 hq1 hCM hC₂ ?_
    (by omega) hT2 ?_) ?_
  · exact hmean
  · refine
      { set := fun a h => harperGoodRangeAdd Y B (harperDwExp D₀ cr w) x σ
          (a + ((harperDwExp D₀ cr w - D₀ : ℕ) : ℝ))
          (harperBlockCount (harperDwExp D₀ cr w) x - d) h
        measurableSet := fun a h => measurableSet_harperGoodRangeAdd hYm _ _ _ _ _ _ _
        measurableSet_uncurry := fun a =>
          measurableSet_harperGoodRangeAdd_uncurry hYm B (harperDwExp D₀ cr w) x σ
            (a + ((harperDwExp D₀ cr w - D₀ : ℕ) : ℝ))
            (harperBlockCount (harperDwExp D₀ cr w) x - d)
        measure_bad_le := ?_
        integral_restricted_le := ?_ }
    · intro a ha
      have hac : a₀c ≤ a := le_trans (le_max_left _ _) ha
      have ha1 : (1 : ℝ) ≤ a := le_trans (le_max_right _ _) ha
      exact (H₂ Y ν hY x σ η a w hxx₁ hσ0 hη0 hηE hσ hac ha1 hw hcut).1
    · intro a ha h2 _
      have hac : a₀c ≤ a := le_trans (le_max_left _ _) ha
      have ha1 : (1 : ℝ) ≤ a := le_trans (le_max_right _ _) ha
      have ha0 : (0 : ℝ) ≤ a := by linarith
      have hR1 : 1 ≤ ⌈a / 4⌉₊ := Nat.ceil_pos.2 (by linarith)
      have hRm : 8 * ⌈a / 4⌉₊ ≤ harperBlockCount D₀ x := by omega
      have hRmR : 8 * (⌈a / 4⌉₊ : ℝ) ≤ (harperBlockCount D₀ x : ℝ) := by exact_mod_cast hRm
      have hbound := (H₂ Y ν hY x σ η a w hxx₁ hσ0 hη0 hηE hσ hac ha1 hw hcut).2 hRmR
      have htmR : ((harperBlockCount D₀ x / 4 : ℕ) : ℝ) ≤ (harperBlockCount D₀ x : ℝ) := by
        exact_mod_cast Nat.div_le_self _ _
      have hposN : ⌈a / 4⌉₊ < harperBlockCount D₀ x / 4 := by omega
      have hpos : (0 : ℝ) < ((harperBlockCount D₀ x / 4 : ℕ) : ℝ) - (⌈a / 4⌉₊ : ℝ) := by
        have h1 : ((⌈a / 4⌉₊ : ℕ) : ℝ) < ((harperBlockCount D₀ x / 4 : ℕ) : ℝ) := by
          exact_mod_cast hposN
        linarith
      have hmin : min 1 (a / Real.sqrt ((harperBlockCount D₀ x : ℝ) - (⌈a / 4⌉₊ : ℝ)))
          ≤ min 1 (a / Real.sqrt (((harperBlockCount D₀ x / 4 : ℕ) : ℝ) - (⌈a / 4⌉₊ : ℝ))) := by
        gcongr
      exact le_trans hbound (mul_le_mul_of_nonneg_left hmin hC₂.le)
  · have hstep := goodFamily_const_le_mul_sq (C₁ := CM) hCc hA0 hK1
    have htarget : (0 : ℝ)
        ≤ (1 + (1 - q) * Real.sqrt ((harperBlockCount D₀ x / 4 : ℕ) : ℝ)) ^ (-q) :=
      Real.rpow_nonneg (by nlinarith [Real.sqrt_nonneg ((harperBlockCount D₀ x / 4 : ℕ) : ℝ)]) _
    exact mul_le_mul_of_nonneg_right hstep htarget

end RMF
end HarperUnit134
