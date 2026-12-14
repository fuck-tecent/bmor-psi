import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart002
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart003
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart005
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart006
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart009

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.Probability.HarperChain -/
section HarperUnit55
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace RMF

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

def barrierEvent (X : ℕ → Ω → ℝ) (n : ℕ) (u v : ℕ → ℝ) : Set Ω :=
  {ω | ∀ j, 1 ≤ j → j ≤ n → walk X j ω ∈ Set.Icc (u j) (v j)}

def sliceEvent (X : ℕ → Ω → ℝ) (w : ℕ → ℝ) (n : ℕ) (c : ℕ → ℝ) : Set Ω :=
  {ω | ∀ m, m < n → X m ω ∈ Set.Ioc (c m) (c m + w m)}

lemma measurable_walk_of {X : ℕ → Ω → ℝ} (hX : ∀ m, Measurable (X m)) (j : ℕ) :
    Measurable (walk X j) := by
  rw [funext (walk_apply X j)]
  exact Finset.measurable_sum _ fun m _ => hX m

lemma measurableSet_barrierEvent {X : ℕ → Ω → ℝ} (hX : ∀ m, Measurable (X m)) (n : ℕ)
    (u v : ℕ → ℝ) : MeasurableSet (barrierEvent X n u v) := by
  have hrw : barrierEvent X n u v
      = ⋂ j ∈ Set.Icc 1 n, (walk X j) ⁻¹' (Set.Icc (u j) (v j)) := by
    ext ω
    simp only [barrierEvent, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Icc]
    exact ⟨fun h j hj => h j hj.1 hj.2, fun h j h1 h2 => h j ⟨h1, h2⟩⟩
  rw [hrw]
  exact MeasurableSet.biInter (Set.to_countable _) fun j _ =>
    (measurable_walk_of hX j) measurableSet_Icc

omit [MeasurableSpace Ω] in

lemma barrierEvent_mono {X : ℕ → Ω → ℝ} {n : ℕ} {u v u' v' : ℕ → ℝ}
    (hu : ∀ j, 1 ≤ j → j ≤ n → u j ≤ u' j) (hv : ∀ j, 1 ≤ j → j ≤ n → v' j ≤ v j) :
    barrierEvent X n u' v' ⊆ barrierEvent X n u v := by
  intro ω hω j hj1 hjn
  have h := Set.mem_Icc.1 (hω j hj1 hjn)
  exact Set.mem_Icc.2 ⟨le_trans (hu j hj1 hjn) h.1, le_trans h.2 (hv j hj1 hjn)⟩

lemma measurableSet_sliceEvent {X : ℕ → Ω → ℝ} (hX : ∀ m, Measurable (X m)) (w : ℕ → ℝ) (n : ℕ)
    (c : ℕ → ℝ) : MeasurableSet (sliceEvent X w n c) := by
  have hrw : sliceEvent X w n c
      = ⋂ m ∈ Set.Iio n, (X m) ⁻¹' (Set.Ioc (c m) (c m + w m)) := by
    ext ω
    simp only [sliceEvent, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Iio]
  rw [hrw]
  exact MeasurableSet.biInter (Set.to_countable _) fun m _ => (hX m) measurableSet_Ioc

def IsWindowComparison (P : Measure Ω) (Q : Measure Ω') (X : ℕ → Ω → ℝ) (N : ℕ → Ω' → ℝ)
    (w M : ℕ → ℝ) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ c : ℕ → ℝ, (∀ m, m < n → |c m| ≤ M m) →
    (1 - ε) * (Q (sliceEvent N w n c)).toReal ≤ (P (sliceEvent X w n c)).toReal ∧
      (P (sliceEvent X w n c)).toReal ≤ (1 + ε) * (Q (sliceEvent N w n c)).toReal

lemma isWindowComparison_zero {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (X : ℕ → Ω → ℝ) (N : ℕ → Ω' → ℝ) (w M : ℕ → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) : IsWindowComparison P Q X N w M 0 ε := by
  intro c _
  have hXu : sliceEvent X w 0 c = Set.univ := by
    ext ω
    simp [sliceEvent]
  have hNu : sliceEvent N w 0 c = Set.univ := by
    ext ω
    simp [sliceEvent]
  rw [hXu, hNu, measure_univ, measure_univ, ENNReal.toReal_one]
  constructor <;> linarith

def IsWindowComparison₁ (P : Measure Ω) (Q : Measure Ω') (X : Ω → ℝ) (N : Ω' → ℝ)
    (w M ε : ℝ) : Prop :=
  ∀ c : ℝ, |c| ≤ M →
    (1 - ε) * (Q {ω | N ω ∈ Set.Ioc c (c + w)}).toReal
        ≤ (P {ω | X ω ∈ Set.Ioc c (c + w)}).toReal ∧
      (P {ω | X ω ∈ Set.Ioc c (c + w)}).toReal
        ≤ (1 + ε) * (Q {ω | N ω ∈ Set.Ioc c (c + w)}).toReal

private lemma integrable_of_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) (h0 : ∀ a, 0 ≤ f a)
    (h1 : ∀ a, f a ≤ 1) : Integrable f μ := by
  refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable ?_
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 a)]
  exact h1 a

private lemma indicator_unit_nonneg {E : Type*} (S : Set E) (x : E) :
    0 ≤ S.indicator (1 : E → ℝ) x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) x

private lemma indicator_unit_le_one {E : Type*} (S : Set E) (x : E) :
    S.indicator (1 : E → ℝ) x ≤ 1 := by
  by_cases h : x ∈ S <;> simp [Set.indicator, h]

private lemma indicator_unit_comp {α E : Type*} (f : α → E) (S : Set E) :
    (fun a => S.indicator (1 : E → ℝ) (f a)) = (f ⁻¹' S).indicator (1 : α → ℝ) := by
  funext a
  by_cases h : f a ∈ S
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_preimage.mpr h)]; rfl
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun hm => h (Set.mem_preimage.mp hm)]

private lemma measurable_indicator_unit {E : Type*} [MeasurableSpace E] {S : Set E}
    (hS : MeasurableSet S) : Measurable (S.indicator (1 : E → ℝ)) :=
  measurable_const.indicator hS

theorem le_measure_of_swap_sandwich {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {E : Type*} [MeasurableSpace E] {X : Ω → E} {N : Ω' → E}
    (hX : Measurable X) (hN : Measurable N) {φu φl : E → ℝ} {I Cl : Set E} {D K q ε : ℝ}
    (hI : MeasurableSet I) (hCl : MeasurableSet Cl)
    (hφum : Measurable φu) (hφlm : Measurable φl)
    (hφu0 : ∀ z, 0 ≤ φu z) (hφu1 : ∀ z, φu z ≤ 1)
    (hφl0 : ∀ z, 0 ≤ φl z) (hφl1 : ∀ z, φl z ≤ 1)
    (hsandL : ∀ z, φl z ≤ I.indicator (1 : E → ℝ) z)
    (hsandU : ∀ z, I.indicator (1 : E → ℝ) z ≤ φu z)
    (hcol : ∀ z, φu z - φl z ≤ Cl.indicator (1 : E → ℝ) z)
    (hswapU : |(∫ ω, φu (X ω) ∂P) - ∫ ω, φu (N ω) ∂Q| ≤ D)
    (hswapL : |(∫ ω, φl (X ω) ∂P) - ∫ ω, φl (N ω) ∂Q| ≤ D)
    (hcollar : (Q (N ⁻¹' Cl)).toReal ≤ K)
    (hq : 0 < q) (hqlow : q ≤ (Q (N ⁻¹' I)).toReal) (hεq : D + K ≤ ε * q) :
    (1 - ε) * (Q (N ⁻¹' I)).toReal ≤ (P (X ⁻¹' I)).toReal
      ∧ (P (X ⁻¹' I)).toReal ≤ (1 + ε) * (Q (N ⁻¹' I)).toReal := by
  have iPu : Integrable (fun ω => φu (X ω)) P :=
    integrable_of_le_one (hφum.comp hX) (fun _ => hφu0 _) (fun _ => hφu1 _)
  have iPl : Integrable (fun ω => φl (X ω)) P :=
    integrable_of_le_one (hφlm.comp hX) (fun _ => hφl0 _) (fun _ => hφl1 _)
  have iQu : Integrable (fun ω => φu (N ω)) Q :=
    integrable_of_le_one (hφum.comp hN) (fun _ => hφu0 _) (fun _ => hφu1 _)
  have iQl : Integrable (fun ω => φl (N ω)) Q :=
    integrable_of_le_one (hφlm.comp hN) (fun _ => hφl0 _) (fun _ => hφl1 _)
  have iPI : Integrable (fun ω => I.indicator (1 : E → ℝ) (X ω)) P :=
    integrable_of_le_one ((measurable_indicator_unit hI).comp hX)
      (fun _ => indicator_unit_nonneg _ _) (fun _ => indicator_unit_le_one _ _)
  have iQI : Integrable (fun ω => I.indicator (1 : E → ℝ) (N ω)) Q :=
    integrable_of_le_one ((measurable_indicator_unit hI).comp hN)
      (fun _ => indicator_unit_nonneg _ _) (fun _ => indicator_unit_le_one _ _)
  have iQC : Integrable (fun ω => Cl.indicator (1 : E → ℝ) (N ω)) Q :=
    integrable_of_le_one ((measurable_indicator_unit hCl).comp hN)
      (fun _ => indicator_unit_nonneg _ _) (fun _ => indicator_unit_le_one _ _)
  have hindP : (∫ ω, I.indicator (1 : E → ℝ) (X ω) ∂P) = (P (X ⁻¹' I)).toReal := by
    rw [indicator_unit_comp X I, integral_indicator_one (hX hI)]
    rfl
  have hindQI : (∫ ω, I.indicator (1 : E → ℝ) (N ω) ∂Q) = (Q (N ⁻¹' I)).toReal := by
    rw [indicator_unit_comp N I, integral_indicator_one (hN hI)]
    rfl
  have hindQC : (∫ ω, Cl.indicator (1 : E → ℝ) (N ω) ∂Q) = (Q (N ⁻¹' Cl)).toReal := by
    rw [indicator_unit_comp N Cl, integral_indicator_one (hN hCl)]
    rfl
  have hPl : (∫ ω, φl (X ω) ∂P) ≤ (P (X ⁻¹' I)).toReal := by
    rw [← hindP]
    exact integral_mono iPl iPI fun ω => hsandL (X ω)
  have hPu : (P (X ⁻¹' I)).toReal ≤ ∫ ω, φu (X ω) ∂P := by
    rw [← hindP]
    exact integral_mono iPI iPu fun ω => hsandU (X ω)
  have hQu : (∫ ω, φu (N ω) ∂Q) ≤ (Q (N ⁻¹' I)).toReal + (Q (N ⁻¹' Cl)).toReal := by
    rw [← hindQI, ← hindQC, ← integral_add iQI iQC]
    refine integral_mono iQu (iQI.add iQC) fun ω => ?_
    linarith [hsandL (N ω), hcol (N ω)]
  have hQl : (Q (N ⁻¹' I)).toReal - (Q (N ⁻¹' Cl)).toReal ≤ ∫ ω, φl (N ω) ∂Q := by
    rw [← hindQI, ← hindQC, ← integral_sub iQI iQC]
    refine integral_mono (iQI.sub iQC) iQl fun ω => ?_
    linarith [hsandU (N ω), hcol (N ω)]
  have hDU := abs_le.mp hswapU
  have hDL := abs_le.mp hswapL
  have hK0 : 0 ≤ K := le_trans ENNReal.toReal_nonneg hcollar
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) hswapU
  have hε0 : 0 ≤ ε := nonneg_of_mul_nonneg_right (by linarith) hq
  have hshift : 0 ≤ ε * ((Q (N ⁻¹' I)).toReal - q) := mul_nonneg hε0 (sub_nonneg.mpr hqlow)
  refine ⟨?_, ?_⟩
  · nlinarith [hQl, hDL.1, hPl, hcollar, hqlow, hshift]
  · nlinarith [hQu, hDU.2, hPu, hcollar, hqlow, hshift]

theorem isWindowComparison₁_of_swap {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {X : Ω → ℝ} {N : Ω' → ℝ}
    (hX : Measurable X) (hN : Measurable N) {δ w M ε D K q : ℝ} (hδ : 0 < δ) (hq : 0 < q)
    (hswapU : ∀ c, |c| ≤ M →
      |(∫ ω, smoothIndicatorUpper δ c (c + w) (X ω) ∂P)
        - ∫ ω, smoothIndicatorUpper δ c (c + w) (N ω) ∂Q| ≤ D)
    (hswapL : ∀ c, |c| ≤ M →
      |(∫ ω, smoothIndicatorLower δ c (c + w) (X ω) ∂P)
        - ∫ ω, smoothIndicatorLower δ c (c + w) (N ω) ∂Q| ≤ D)
    (hcollar : ∀ c, |c| ≤ M →
      (Q (N ⁻¹' (Set.Icc (c - δ) (c + δ) ∪ Set.Icc (c + w - δ) (c + w + δ)))).toReal ≤ K)
    (hlow : ∀ c, |c| ≤ M → q ≤ (Q (N ⁻¹' Set.Ioc c (c + w))).toReal) (hεq : D + K ≤ ε * q) :
    IsWindowComparison₁ P Q X N w M ε := by
  intro c hc
  exact le_measure_of_swap_sandwich hX hN measurableSet_Ioc
    (measurableSet_Icc.union measurableSet_Icc)
    (contDiff_smoothIndicatorUpper δ c (c + w)).continuous.measurable
    (contDiff_smoothIndicatorLower δ c (c + w)).continuous.measurable
    (fun _ => window_nonneg _ _ _ _) (fun _ => smoothIndicatorUpper_le_one _ _ _ _)
    (fun _ => smoothIndicatorLower_nonneg _ _ _ _) (fun _ => window_le_one _ _ _ _)
    (fun z => smoothIndicatorLower_le_indicator_Ioc hδ z)
    (fun z => indicator_Ioc_le_smoothIndicatorUpper hδ z)
    (fun z => smoothIndicatorUpper_sub_lower_le_indicator hδ z)
    (hswapU c hc) (hswapL c hc) (hcollar c hc) hq (hlow c hc) hεq

theorem le_measure_box_of_swap {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {X : Ω → ℝ × ℝ} {N : Ω' → ℝ × ℝ}
    (hX : Measurable X) (hN : Measurable N)
    {δ u₁ v₁ u₂ v₂ D K q ε : ℝ} (hδ : 0 < δ)
    (hswapU : |(∫ ω, smoothIndicatorUpper δ u₁ v₁ (X ω).1
            * smoothIndicatorUpper δ u₂ v₂ (X ω).2 ∂P)
          - ∫ ω, smoothIndicatorUpper δ u₁ v₁ (N ω).1
            * smoothIndicatorUpper δ u₂ v₂ (N ω).2 ∂Q| ≤ D)
    (hswapL : |(∫ ω, smoothIndicatorLower δ u₁ v₁ (X ω).1
            * smoothIndicatorLower δ u₂ v₂ (X ω).2 ∂P)
          - ∫ ω, smoothIndicatorLower δ u₁ v₁ (N ω).1
            * smoothIndicatorLower δ u₂ v₂ (N ω).2 ∂Q| ≤ D)
    (hcollar : (Q (N ⁻¹' (smoothCollar δ u₁ v₁ ×ˢ (Set.univ : Set ℝ)
        ∪ (Set.univ : Set ℝ) ×ˢ smoothCollar δ u₂ v₂))).toReal ≤ K)
    (hq : 0 < q)
    (hqlow : q ≤ (Q (N ⁻¹' (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂))).toReal)
    (hεq : D + K ≤ ε * q) :
    (1 - ε) * (Q (N ⁻¹' (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂))).toReal
        ≤ (P (X ⁻¹' (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂))).toReal
      ∧ (P (X ⁻¹' (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂))).toReal
        ≤ (1 + ε) * (Q (N ⁻¹' (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂))).toReal := by
  have hm₁ : Measurable (smoothIndicatorUpper δ u₁ v₁) :=
    (contDiff_smoothIndicatorUpper δ u₁ v₁).continuous.measurable
  have hm₂ : Measurable (smoothIndicatorUpper δ u₂ v₂) :=
    (contDiff_smoothIndicatorUpper δ u₂ v₂).continuous.measurable
  have hn₁ : Measurable (smoothIndicatorLower δ u₁ v₁) :=
    (contDiff_smoothIndicatorLower δ u₁ v₁).continuous.measurable
  have hn₂ : Measurable (smoothIndicatorLower δ u₂ v₂) :=
    (contDiff_smoothIndicatorLower δ u₂ v₂).continuous.measurable
  have hCl₁ : MeasurableSet (smoothCollar δ u₁ v₁) := measurableSet_Icc.union measurableSet_Icc
  have hCl₂ : MeasurableSet (smoothCollar δ u₂ v₂) := measurableSet_Icc.union measurableSet_Icc
  refine le_measure_of_swap_sandwich hX hN (measurableSet_Ioc.prod measurableSet_Ioc)
    ((hCl₁.prod MeasurableSet.univ).union (MeasurableSet.univ.prod hCl₂))
    ((hm₁.comp measurable_fst).mul (hm₂.comp measurable_snd))
    ((hn₁.comp measurable_fst).mul (hn₂.comp measurable_snd))
    (fun z => mul_nonneg (window_nonneg _ _ _ _) (window_nonneg _ _ _ _)) (fun z => ?_)
    (fun z => mul_nonneg (smoothIndicatorLower_nonneg _ _ _ _)
      (smoothIndicatorLower_nonneg _ _ _ _)) (fun z => ?_)
    (fun z => prod_smoothIndicatorLower_le_indicator hδ z)
    (fun z => indicator_le_prod_smoothIndicatorUpper hδ z)
    (fun z => prod_smoothIndicatorUpper_sub_lower_le_indicator hδ z)
    hswapU hswapL hcollar hq hqlow hεq
  · calc smoothIndicatorUpper δ u₁ v₁ z.1 * smoothIndicatorUpper δ u₂ v₂ z.2 ≤ 1 * 1 :=
          mul_le_mul (smoothIndicatorUpper_le_one _ _ _ _)
            (smoothIndicatorUpper_le_one _ _ _ _) (window_nonneg _ _ _ _) zero_le_one
      _ = 1 := one_mul 1
  · calc smoothIndicatorLower δ u₁ v₁ z.1 * smoothIndicatorLower δ u₂ v₂ z.2 ≤ 1 * 1 :=
          mul_le_mul (window_le_one _ _ _ _) (window_le_one _ _ _ _)
            (smoothIndicatorLower_nonneg _ _ _ _) zero_le_one
      _ = 1 := one_mul 1

private lemma window_hasDerivAt_chain (δ a b : ℝ) :
    (∀ x, HasDerivAt (window δ a b) (deriv (window δ a b) x) x) ∧
      (∀ x, HasDerivAt (deriv (window δ a b)) (deriv (deriv (window δ a b)) x) x) ∧
      (∀ x, HasDerivAt (deriv (deriv (window δ a b)))
        (deriv (deriv (deriv (window δ a b))) x) x) :=
  ⟨fun x => (hasDerivAt_window δ a b x).differentiableAt.hasDerivAt,
   fun x => (hasDerivAt_deriv_window δ a b x).differentiableAt.hasDerivAt,
   fun x => (hasDerivAt_deriv2_window δ a b x).differentiableAt.hasDerivAt⟩

theorem abs_integral_window_sum_sub_le {ι : Type*} {s : Finset ι}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ξ : ι → Ω → ℝ} {G : ι → Ω' → ℝ}
    (hξm : ∀ i, Measurable (ξ i)) (hGm : ∀ i, Measurable (G i))
    (hξi : iIndepFun ξ P) (hGi : iIndepFun G Q)
    (hξ₁ : ∀ i ∈ s, Integrable (ξ i) P)
    (hξ₂ : ∀ i ∈ s, Integrable (fun ω => ξ i ω * ξ i ω) P)
    (hG₁ : ∀ i ∈ s, Integrable (G i) Q)
    (hG₂ : ∀ i ∈ s, Integrable (fun ω => G i ω * G i ω) Q)
    (hm₁ : ∀ i ∈ s, ∫ ω, ξ i ω ∂P = ∫ ω, G i ω ∂Q)
    (hm₂ : ∀ i ∈ s, ∫ ω, ξ i ω * ξ i ω ∂P = ∫ ω, G i ω * G i ω ∂Q)
    (hTξ : ∀ i ∈ s, Integrable (fun ω => |ξ i ω| ^ 3) P)
    (hTG : ∀ i ∈ s, Integrable (fun ω => |G i ω| ^ 3) Q)
    {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    |(∫ ω, window δ a b (∑ i ∈ s, ξ i ω) ∂P)
        - ∫ ω, window δ a b (∑ i ∈ s, G i ω) ∂Q|
      ≤ 450 / δ ^ 3 * ∑ i ∈ s, ((∫ ω, |ξ i ω| ^ 3 ∂P) + ∫ ω, |G i ω| ^ 3 ∂Q) := by
  obtain ⟨hd₁, hd₂, hd₃⟩ := window_hasDerivAt_chain δ a b
  exact abs_integral_sum_sub_le hd₁ hd₂ hd₃
    (fun x => by
      rw [abs_of_nonneg (window_nonneg δ a b x)]; exact window_le_one δ a b x)
    (fun x => abs_deriv_window_le hδ a b x)
    (fun x => abs_deriv2_window_le hδ a b x) (fun x => abs_deriv3_window_le hδ a b x)
    hξm hGm hξi hGi hξ₁ hξ₂ hG₁ hG₂ hm₁ hm₂ hTξ hTG

theorem isWindowComparison₁_of_gaussian_family {ι : Type*} {s : Finset ι}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ξ : ι → Ω → ℝ} {G : ι → Ω' → ℝ} {m : ι → ℝ} {v : ι → ℝ≥0}
    (hξm : ∀ i, Measurable (ξ i)) (hGm : ∀ i, Measurable (G i))
    (hξi : iIndepFun ξ P) (hGi : iIndepFun G Q)
    (hlaw : ∀ i, Q.map (G i) = gaussianReal (m i) (v i))
    (hξ₁ : ∀ i ∈ s, Integrable (ξ i) P)
    (hξ₂ : ∀ i ∈ s, Integrable (fun ω => ξ i ω * ξ i ω) P)
    (hG₁ : ∀ i ∈ s, Integrable (G i) Q)
    (hG₂ : ∀ i ∈ s, Integrable (fun ω => G i ω * G i ω) Q)
    (hm₁ : ∀ i ∈ s, ∫ ω, ξ i ω ∂P = ∫ ω, G i ω ∂Q)
    (hm₂ : ∀ i ∈ s, ∫ ω, ξ i ω * ξ i ω ∂P = ∫ ω, G i ω * G i ω ∂Q)
    (hTξ : ∀ i ∈ s, Integrable (fun ω => |ξ i ω| ^ 3) P)
    (hTG : ∀ i ∈ s, Integrable (fun ω => |G i ω| ^ 3) Q)
    {δ w M ε q : ℝ} (hδ : 0 < δ) (hq : 0 < q) (hv : (∑ i ∈ s, v i) ≠ 0)
    (hqlow : ∀ c, |c| ≤ M →
      q ≤ (gaussianReal (∑ i ∈ s, m i) (∑ i ∈ s, v i) (Set.Ioc c (c + w))).toReal)
    (hnum : 450 / δ ^ 3 * (∑ i ∈ s, ((∫ ω, |ξ i ω| ^ 3 ∂P) + ∫ ω, |G i ω| ^ 3 ∂Q))
        + 4 * δ / Real.sqrt (2 * Real.pi * (∑ i ∈ s, v i)) ≤ ε * q) :
    IsWindowComparison₁ P Q (fun ω => ∑ i ∈ s, ξ i ω) (fun ω => ∑ i ∈ s, G i ω) w M ε := by
  have hNm : Measurable (fun ω => ∑ i ∈ s, G i ω) :=
    Finset.measurable_sum s fun i _ => hGm i
  have hXm : Measurable (fun ω => ∑ i ∈ s, ξ i ω) :=
    Finset.measurable_sum s fun i _ => hξm i
  
  have hsumlaw : Q.map (fun ω => ∑ i ∈ s, G i ω)
      = gaussianReal (∑ i ∈ s, m i) (∑ i ∈ s, v i) :=
    map_sum_gaussianReal hGm hGi hlaw s
  have htrans : ∀ S : Set ℝ, MeasurableSet S →
      Q ((fun ω => ∑ i ∈ s, G i ω) ⁻¹' S)
        = gaussianReal (∑ i ∈ s, m i) (∑ i ∈ s, v i) S := by
    intro S hS
    rw [← Measure.map_apply hNm hS, hsumlaw]
  refine isWindowComparison₁_of_swap hXm hNm (D := 450 / δ ^ 3 *
      (∑ i ∈ s, ((∫ ω, |ξ i ω| ^ 3 ∂P) + ∫ ω, |G i ω| ^ 3 ∂Q)))
      (K := 4 * δ / Real.sqrt (2 * Real.pi * (∑ i ∈ s, v i))) hδ hq ?_ ?_ ?_ ?_ hnum
  · 
    intro c _
    exact abs_integral_window_sum_sub_le hξm hGm hξi hGi hξ₁ hξ₂ hG₁ hG₂ hm₁ hm₂ hTξ hTG hδ _ _
  · 
    intro c _
    exact abs_integral_window_sum_sub_le hξm hGm hξi hGi hξ₁ hξ₂ hG₁ hG₂ hm₁ hm₂ hTξ hTG hδ _ _
  · 
    intro c _
    rw [htrans _ (measurableSet_Icc.union measurableSet_Icc)]
    exact measure_collar_gaussianReal_le _ hv c (c + w) hδ.le
  · 
    intro c hc
    rw [htrans _ measurableSet_Ioc]
    exact hqlow c hc

lemma swap_error_at_quarter (A : ℝ) {T : ℝ} (hT : 0 < T) :
    A / (T ^ (1 / 4 : ℝ)) ^ 3 * T = A * T ^ (1 / 4 : ℝ) := by
  have h3 : (T ^ (1 / 4 : ℝ)) ^ (3 : ℕ) = T ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast (T ^ (1 / 4 : ℝ)) 3, ← Real.rpow_mul hT.le]
    norm_num
  have hdiv : T / T ^ (3 / 4 : ℝ) = T ^ (1 / 4 : ℝ) := by
    rw [show (1 / 4 : ℝ) = 1 - 3 / 4 by norm_num, Real.rpow_sub hT, Real.rpow_one]
  have hpos : (0 : ℝ) < T ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hT _
  rw [h3, div_mul_eq_mul_div, mul_comm A T, mul_div_assoc, mul_comm]
  rw [← hdiv]
  ring

theorem isWindowComparison₁_of_gaussian_family_of_third_moment {ι : Type*} {s : Finset ι}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ξ : ι → Ω → ℝ} {G : ι → Ω' → ℝ} {m : ι → ℝ} {v : ι → ℝ≥0}
    (hξm : ∀ i, Measurable (ξ i)) (hGm : ∀ i, Measurable (G i))
    (hξi : iIndepFun ξ P) (hGi : iIndepFun G Q)
    (hlaw : ∀ i, Q.map (G i) = gaussianReal (m i) (v i))
    (hξ₁ : ∀ i ∈ s, Integrable (ξ i) P)
    (hξ₂ : ∀ i ∈ s, Integrable (fun ω => ξ i ω * ξ i ω) P)
    (hG₁ : ∀ i ∈ s, Integrable (G i) Q)
    (hG₂ : ∀ i ∈ s, Integrable (fun ω => G i ω * G i ω) Q)
    (hm₁ : ∀ i ∈ s, ∫ ω, ξ i ω ∂P = ∫ ω, G i ω ∂Q)
    (hm₂ : ∀ i ∈ s, ∫ ω, ξ i ω * ξ i ω ∂P = ∫ ω, G i ω * G i ω ∂Q)
    (hTξ : ∀ i ∈ s, Integrable (fun ω => |ξ i ω| ^ 3) P)
    (hTG : ∀ i ∈ s, Integrable (fun ω => |G i ω| ^ 3) Q)
    {T w M ε q : ℝ} (hT : 0 < T) (hq : 0 < q) (hv : (∑ i ∈ s, v i) ≠ 0)
    (hTb : (∑ i ∈ s, ((∫ ω, |ξ i ω| ^ 3 ∂P) + ∫ ω, |G i ω| ^ 3 ∂Q)) ≤ T)
    (hqlow : ∀ c, |c| ≤ M →
      q ≤ (gaussianReal (∑ i ∈ s, m i) (∑ i ∈ s, v i) (Set.Ioc c (c + w))).toReal)
    (hnum : (450 + 4 / Real.sqrt (2 * Real.pi * (∑ i ∈ s, v i))) * T ^ (1 / 4 : ℝ) ≤ ε * q) :
    IsWindowComparison₁ P Q (fun ω => ∑ i ∈ s, ξ i ω) (fun ω => ∑ i ∈ s, G i ω) w M ε := by
  have hδ : (0 : ℝ) < T ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hT _
  refine isWindowComparison₁_of_gaussian_family hξm hGm hξi hGi hlaw hξ₁ hξ₂ hG₁ hG₂ hm₁ hm₂
    hTξ hTG hδ hq hv hqlow (le_trans ?_ hnum)
  
  have hswap : 450 / (T ^ (1 / 4 : ℝ)) ^ 3
      * (∑ i ∈ s, ((∫ ω, |ξ i ω| ^ 3 ∂P) + ∫ ω, |G i ω| ^ 3 ∂Q))
      ≤ 450 * T ^ (1 / 4 : ℝ) := by
    rw [← swap_error_at_quarter 450 hT]
    exact mul_le_mul_of_nonneg_left hTb (by positivity)
  
  have hcollar : 4 * T ^ (1 / 4 : ℝ) / Real.sqrt (2 * Real.pi * ((∑ i ∈ s, v i : ℝ≥0) : ℝ))
      = 4 / Real.sqrt (2 * Real.pi * ((∑ i ∈ s, v i : ℝ≥0) : ℝ)) * T ^ (1 / 4 : ℝ) := by
    ring
  rw [hcollar, add_mul]
  linarith [hswap]

lemma one_sub_sum_le_prod_one_sub {ι : Type*} (t : Finset ι) {ε : ι → ℝ}
    (h0 : ∀ i ∈ t, 0 ≤ ε i) (h1 : ∀ i ∈ t, ε i ≤ 1) :
    1 - ∑ i ∈ t, ε i ≤ ∏ i ∈ t, (1 - ε i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0a := h0 a (Finset.mem_insert_self a t)
    have h1a := h1 a (Finset.mem_insert_self a t)
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hS : 0 ≤ ∑ i ∈ t, ε i :=
      Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hstep : (1 - ε a) * (1 - ∑ i ∈ t, ε i) ≤ (1 - ε a) * ∏ i ∈ t, (1 - ε i) :=
      mul_le_mul_of_nonneg_left ih' (by linarith)
    nlinarith [mul_nonneg h0a hS]

lemma one_sub_sum_mul_prod_one_add_le {ι : Type*} (t : Finset ι) {ε : ι → ℝ}
    (h0 : ∀ i ∈ t, 0 ≤ ε i) :
    (1 - ∑ i ∈ t, ε i) * ∏ i ∈ t, (1 + ε i) ≤ 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0a := h0 a (Finset.mem_insert_self a t)
    have ih' := ih fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hS : 0 ≤ ∑ i ∈ t, ε i :=
      Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hP : 0 ≤ ∏ i ∈ t, (1 + ε i) :=
      Finset.prod_nonneg fun i hi => by linarith [h0 i (Finset.mem_insert_of_mem hi)]
    nlinarith [mul_nonneg (mul_nonneg h0a h0a) hP, mul_nonneg (mul_nonneg h0a hS) hP]

def sliceEventOf {β : Type*} (X : ℕ → Ω → β) (n : ℕ) (I : ℕ → Set β) : Set Ω :=
  {ω | ∀ m, m < n → X m ω ∈ I m}

lemma measure_sliceEventOf_eq_prod {β : Type*} [MeasurableSpace β] {P : Measure Ω}
    {X : ℕ → Ω → β} (hXi : iIndepFun X P) (n : ℕ) {I : ℕ → Set β}
    (hI : ∀ m, MeasurableSet (I m)) :
    P (sliceEventOf X n I) = ∏ m ∈ Finset.range n, P (X m ⁻¹' I m) := by
  have hrw : sliceEventOf X n I = ⋂ m ∈ Finset.range n, X m ⁻¹' I m := by
    ext ω
    simp only [sliceEventOf, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Finset.mem_range]
  rw [hrw]
  exact hXi.meas_biInter fun m _ => ⟨I m, hI m, rfl⟩

lemma toReal_measure_sliceEventOf_eq_prod {β : Type*} [MeasurableSpace β] {P : Measure Ω}
    {X : ℕ → Ω → β} (hXi : iIndepFun X P) (n : ℕ) {I : ℕ → Set β}
    (hI : ∀ m, MeasurableSet (I m)) :
    (P (sliceEventOf X n I)).toReal = ∏ m ∈ Finset.range n, (P (X m ⁻¹' I m)).toReal := by
  rw [measure_sliceEventOf_eq_prod hXi n hI, ENNReal.toReal_prod]

theorem le_measure_sliceEventOf_of_indep {β : Type*} [MeasurableSpace β]
    {P : Measure Ω} {Q : Measure Ω'} {X : ℕ → Ω → β} {N : ℕ → Ω' → β} {n : ℕ}
    {I : ℕ → Set β} {ε : ℕ → ℝ} {Eb : ℝ}
    (hXi : iIndepFun X P) (hNi : iIndepFun N Q) (hI : ∀ m, MeasurableSet (I m))
    (hε0 : ∀ m, m < n → 0 ≤ ε m) (hsum : ∑ m ∈ Finset.range n, ε m ≤ Eb) (hE : Eb ≤ 1 / 2)
    (hcmp : ∀ m, m < n →
      (1 - ε m) * (Q (N m ⁻¹' I m)).toReal ≤ (P (X m ⁻¹' I m)).toReal ∧
        (P (X m ⁻¹' I m)).toReal ≤ (1 + ε m) * (Q (N m ⁻¹' I m)).toReal) :
    (1 - 2 * Eb) * (Q (sliceEventOf N n I)).toReal ≤ (P (sliceEventOf X n I)).toReal ∧
      (P (sliceEventOf X n I)).toReal ≤ (1 + 2 * Eb) * (Q (sliceEventOf N n I)).toReal := by
  have hSnn : 0 ≤ ∑ m ∈ Finset.range n, ε m :=
    Finset.sum_nonneg fun m hm => hε0 m (Finset.mem_range.mp hm)
  have hE0 : 0 ≤ Eb := le_trans hSnn hsum
  have hpq : ∀ m ∈ Finset.range n,
      (1 - ε m) * (Q (N m ⁻¹' I m)).toReal ≤ (P (X m ⁻¹' I m)).toReal ∧
        (P (X m ⁻¹' I m)).toReal ≤ (1 + ε m) * (Q (N m ⁻¹' I m)).toReal :=
    fun m hm => hcmp m (Finset.mem_range.mp hm)
  have hεle : ∀ m ∈ Finset.range n, ε m ≤ Eb := fun m hm =>
    le_trans (Finset.single_le_sum (fun i hi => hε0 i (Finset.mem_range.mp hi)) hm) hsum
  have hQnn : 0 ≤ ∏ m ∈ Finset.range n, (Q (N m ⁻¹' I m)).toReal :=
    Finset.prod_nonneg fun m _ => ENNReal.toReal_nonneg
  rw [toReal_measure_sliceEventOf_eq_prod hXi n hI, toReal_measure_sliceEventOf_eq_prod hNi n hI]
  constructor
  · have hlow : 1 - 2 * Eb ≤ ∏ m ∈ Finset.range n, (1 - ε m) := by
      refine le_trans ?_ (one_sub_sum_le_prod_one_sub (Finset.range n)
        (fun m hm => hε0 m (Finset.mem_range.mp hm))
        (fun m hm => le_trans (hεle m hm) (by linarith)))
      linarith
    calc (1 - 2 * Eb) * ∏ m ∈ Finset.range n, (Q (N m ⁻¹' I m)).toReal
        ≤ (∏ m ∈ Finset.range n, (1 - ε m))
            * ∏ m ∈ Finset.range n, (Q (N m ⁻¹' I m)).toReal :=
          mul_le_mul_of_nonneg_right hlow hQnn
      _ = ∏ m ∈ Finset.range n, ((1 - ε m) * (Q (N m ⁻¹' I m)).toReal) :=
          (Finset.prod_mul_distrib).symm
      _ ≤ ∏ m ∈ Finset.range n, (P (X m ⁻¹' I m)).toReal :=
          Finset.prod_le_prod₀
            (fun m hm => mul_nonneg (by linarith [hεle m hm, hE]) ENNReal.toReal_nonneg)
            (fun m hm => (hpq m hm).1)
  · have hkey := one_sub_sum_mul_prod_one_add_le (Finset.range n)
        fun m hm => hε0 m (Finset.mem_range.mp hm)
    have hPnn : 0 ≤ ∏ m ∈ Finset.range n, (1 + ε m) :=
      Finset.prod_nonneg fun m hm => by linarith [hε0 m (Finset.mem_range.mp hm)]
    have hhigh : (∏ m ∈ Finset.range n, (1 + ε m)) ≤ 1 + 2 * Eb := by
      nlinarith [hkey, hPnn, hSnn, hsum, hE, hE0]
    calc ∏ m ∈ Finset.range n, (P (X m ⁻¹' I m)).toReal
        ≤ ∏ m ∈ Finset.range n, ((1 + ε m) * (Q (N m ⁻¹' I m)).toReal) :=
          Finset.prod_le_prod₀ (fun m _ => ENNReal.toReal_nonneg) (fun m hm => (hpq m hm).2)
      _ = (∏ m ∈ Finset.range n, (1 + ε m))
            * ∏ m ∈ Finset.range n, (Q (N m ⁻¹' I m)).toReal := Finset.prod_mul_distrib
      _ ≤ (1 + 2 * Eb) * ∏ m ∈ Finset.range n, (Q (N m ⁻¹' I m)).toReal :=
          mul_le_mul_of_nonneg_right hhigh hQnn

theorem isWindowComparison_of_indep {P : Measure Ω} {Q : Measure Ω'}
    {X : ℕ → Ω → ℝ} {N : ℕ → Ω' → ℝ} {w M : ℕ → ℝ} {n : ℕ}
    {ε : ℕ → ℝ} {E : ℝ}
    (hXi : iIndepFun X P) (hNi : iIndepFun N Q)
    (hε0 : ∀ m, m < n → 0 ≤ ε m) (hsum : ∑ m ∈ Finset.range n, ε m ≤ E) (hE : E ≤ 1 / 2)
    (hcmp : ∀ m, m < n → IsWindowComparison₁ P Q (X m) (N m) (w m) (M m) (ε m)) :
    IsWindowComparison P Q X N w M n (2 * E) := by
  intro c hc
  exact le_measure_sliceEventOf_of_indep hXi hNi (fun _ => measurableSet_Ioc) hε0 hsum hE
    fun m hm => hcmp m hm (c m) (hc m hm)

theorem mul_measure_le_of_cellwise {ι : Type*} [Countable ι] {μ : Measure Ω} {ν : Measure Ω'}
    {S : Set Ω} {T : Set Ω'} {F : ι → Set Ω} {G : ι → Set Ω'} {a b : ℝ≥0∞}
    (hFmeas : ∀ k, MeasurableSet (F k)) (hGmeas : ∀ k, MeasurableSet (G k))
    (hFdisj : Pairwise (Function.onFun Disjoint F))
    (hGdisj : Pairwise (Function.onFun Disjoint G))
    (hcover : S ⊆ ⋃ k, F k) (hsub : (⋃ k, G k) ⊆ T)
    (hcell : ∀ k, a * μ (F k) ≤ b * ν (G k)) :
    a * μ S ≤ b * ν T :=
  calc a * μ S ≤ a * μ (⋃ k, F k) := mul_le_mul_right (measure_mono hcover) a
    _ = a * ∑' k, μ (F k) := by rw [measure_iUnion hFdisj hFmeas]
    _ = ∑' k, a * μ (F k) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' k, b * ν (G k) := ENNReal.tsum_le_tsum hcell
    _ = b * ∑' k, ν (G k) := ENNReal.tsum_mul_left
    _ = b * ν (⋃ k, G k) := by rw [measure_iUnion hGdisj hGmeas]
    _ ≤ b * ν T := mul_le_mul_right (measure_mono hsub) b

omit [MeasurableSpace Ω] in

lemma sliceEvent_disjoint_of_le {X : ℕ → Ω → ℝ} {w : ℕ → ℝ} {n : ℕ} {c c' : ℕ → ℝ} {m : ℕ}
    (hm : m < n) (hsep : w m ≤ |c m - c' m|) :
    Disjoint (sliceEvent X w n c) (sliceEvent X w n c') := by
  rw [Set.disjoint_left]
  intro ω h h'
  have h1 := h m hm
  have h2 := h' m hm
  rw [Set.mem_Ioc] at h1 h2
  rcases le_or_gt (c m) (c' m) with hle | hlt
  · have : w m ≤ c' m - c m := by
      rwa [abs_of_nonpos (by linarith), neg_sub] at hsep
    linarith [h1.2, h2.1]
  · have : w m ≤ c m - c' m := by
      rwa [abs_of_nonneg (by linarith)] at hsep
    linarith [h2.2, h1.1]

omit [MeasurableSpace Ω] [MeasurableSpace Ω'] in

lemma abs_walk_sub_walk_le {X : ℕ → Ω → ℝ} {Y : ℕ → Ω' → ℝ} {w : ℕ → ℝ} {n : ℕ} {c : ℕ → ℝ}
    {ω : Ω} {ω' : Ω'} (hx : ω ∈ sliceEvent X w n c) (hy : ω' ∈ sliceEvent Y w n c)
    {j : ℕ} (hj : j ≤ n) :
    |walk X j ω - walk Y j ω'| ≤ ∑ m ∈ Finset.range j, w m := by
  rw [walk_apply, walk_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  have hmn : m < n := lt_of_lt_of_le (Finset.mem_range.mp hm) hj
  have h1 := hx m hmn
  have h2 := hy m hmn
  rw [Set.mem_Ioc] at h1 h2
  rw [abs_sub_le_iff]
  exact ⟨by linarith [h1.2, h2.1], by linarith [h2.2, h1.1]⟩

omit [MeasurableSpace Ω] [MeasurableSpace Ω'] in

lemma sliceEvent_subset_barrierEvent_widen {X : ℕ → Ω → ℝ} {Y : ℕ → Ω' → ℝ} {w : ℕ → ℝ}
    {n : ℕ} {c u v : ℕ → ℝ} {ω : Ω}
    (hwsum : ∀ j, j ≤ n → ∑ m ∈ Finset.range j, w m ≤ 2)
    (hx : ω ∈ sliceEvent X w n c) (hb : ω ∈ barrierEvent X n u v) :
    sliceEvent Y w n c ⊆ barrierEvent Y n (fun j => u j - 2) (fun j => v j + 2) := by
  intro ω' hy j hj1 hjn
  have hd := abs_sub_le_iff.mp ((abs_walk_sub_walk_le hx hy hjn).trans (hwsum j hjn))
  have hbj := hb j hj1 hjn
  rw [Set.mem_Icc] at hbj ⊢
  exact ⟨by linarith [hbj.1, hd.1], by linarith [hbj.2, hd.2]⟩

omit [MeasurableSpace Ω] [MeasurableSpace Ω'] in

lemma sliceEvent_subset_barrierEvent_of_narrow {X : ℕ → Ω → ℝ} {Y : ℕ → Ω' → ℝ} {w : ℕ → ℝ}
    {n : ℕ} {c u v : ℕ → ℝ} {ω : Ω}
    (hwsum : ∀ j, j ≤ n → ∑ m ∈ Finset.range j, w m ≤ 2)
    (hx : ω ∈ sliceEvent X w n c)
    (hb : ω ∈ barrierEvent X n (fun j => u j + 2) (fun j => v j - 2)) :
    sliceEvent Y w n c ⊆ barrierEvent Y n u v := by
  intro ω' hy j hj1 hjn
  have hd := abs_sub_le_iff.mp ((abs_walk_sub_walk_le hx hy hjn).trans (hwsum j hjn))
  have hbj := hb j hj1 hjn
  rw [Set.mem_Icc] at hbj ⊢
  simp only at hbj
  exact ⟨by linarith [hbj.1, hd.1], by linarith [hbj.2, hd.2]⟩

noncomputable def gridPoint (w : ℕ → ℝ) (n : ℕ) (k : Fin n → ℤ) (m : ℕ) : ℝ :=
  if h : m < n then w m * (k ⟨m, h⟩ : ℤ) - w m else 0

noncomputable def gridIndex (X : ℕ → Ω → ℝ) (w : ℕ → ℝ) (n : ℕ) (ω : Ω) : Fin n → ℤ :=
  fun i => ⌈X i ω / w i⌉

omit [MeasurableSpace Ω] in

lemma mem_sliceEvent_gridPoint {X : ℕ → Ω → ℝ} {w : ℕ → ℝ} {n : ℕ} (hw : ∀ m, 0 < w m) (ω : Ω) :
    ω ∈ sliceEvent X w n (gridPoint w n (gridIndex X w n ω)) := by
  intro m hm
  simp only [gridPoint, dif_pos hm, gridIndex]
  rw [Set.mem_Ioc]
  have hwm := hw m
  constructor
  · have h := Int.ceil_lt_add_one (X m ω / w m)
    have := (mul_lt_mul_of_pos_left h hwm)
    rw [mul_add, mul_one, mul_div_cancel₀ _ hwm.ne'] at this
    linarith
  · have h := Int.le_ceil (X m ω / w m)
    have := (mul_le_mul_of_nonneg_left h hwm.le)
    rw [mul_div_cancel₀ _ hwm.ne'] at this
    linarith

omit [MeasurableSpace Ω] in

lemma sliceEvent_gridPoint_disjoint {X : ℕ → Ω → ℝ} {w : ℕ → ℝ} {n : ℕ} (hw : ∀ m, 0 < w m)
    {k k' : Fin n → ℤ} (hne : k ≠ k') :
    Disjoint (sliceEvent X w n (gridPoint w n k)) (sliceEvent X w n (gridPoint w n k')) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  refine sliceEvent_disjoint_of_le (m := (i : ℕ)) i.isLt ?_
  have hwi := hw (i : ℕ)
  simp only [gridPoint, dif_pos i.isLt, Fin.eta]
  have hsub : w (i : ℕ) * (k i : ℝ) - w (i : ℕ) - (w (i : ℕ) * (k' i : ℝ) - w (i : ℕ))
      = w (i : ℕ) * ((k i : ℝ) - (k' i : ℝ)) := by ring
  rw [hsub, abs_mul, abs_of_pos hwi]
  have h1 : (1 : ℝ) ≤ |(k i : ℝ) - (k' i : ℝ)| := by
    have : ((k i - k' i : ℤ) : ℝ) = (k i : ℝ) - (k' i : ℝ) := by push_cast; ring
    rw [← this, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
  nlinarith

omit [MeasurableSpace Ω] in

lemma abs_walk_le_of_mem_barrierEvent {X : ℕ → Ω → ℝ} {n : ℕ} {u v M : ℕ → ℝ}
    (hM : ∀ j, 1 ≤ j → j ≤ n → -M j ≤ u j ∧ v j ≤ M j) {ω : Ω}
    (hb : ω ∈ barrierEvent X n u v) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    |walk X j ω| ≤ M j := by
  have h := hb j hj1 hjn
  rw [Set.mem_Icc] at h
  obtain ⟨h1, h2⟩ := hM j hj1 hjn
  rw [abs_le]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

omit [MeasurableSpace Ω] in

lemma abs_increment_le_of_mem_barrierEvent {X : ℕ → Ω → ℝ} {n : ℕ} {u v M : ℕ → ℝ}
    (hM0 : ∀ j, 0 ≤ M j) (hM : ∀ j, 1 ≤ j → j ≤ n → -M j ≤ u j ∧ v j ≤ M j) {ω : Ω}
    (hb : ω ∈ barrierEvent X n u v) {m : ℕ} (hm : m < n) :
    |X m ω| ≤ M m + M (m + 1) := by
  have hsucc : X m ω = walk X (m + 1) ω - walk X m ω := by
    rw [walk_apply, walk_apply, Finset.sum_range_succ]; ring
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · have h0 : walk X 0 ω = 0 := by rw [walk_apply]; simp
    rw [hsucc, h0, sub_zero]
    exact le_trans (abs_walk_le_of_mem_barrierEvent hM hb le_rfl hm) (by linarith [hM0 0])
  · rw [hsucc]
    refine (abs_sub _ _).trans ?_
    have h1 := abs_walk_le_of_mem_barrierEvent hM hb (by omega) hm
    have h2 := abs_walk_le_of_mem_barrierEvent hM hb (by omega : 1 ≤ m) (by omega)
    linarith

omit [MeasurableSpace Ω] in

lemma abs_gridPoint_le_of_mem_barrierEvent {X : ℕ → Ω → ℝ} {w M M' u v : ℕ → ℝ} {n : ℕ}
    (hw : ∀ m, 0 < w m) (hM0 : ∀ j, 0 ≤ M j)
    (hM : ∀ j, 1 ≤ j → j ≤ n → -M j ≤ u j ∧ v j ≤ M j)
    (hMM : ∀ m, m < n → M m + M (m + 1) + w m ≤ M' m) {ω : Ω}
    (hb : ω ∈ barrierEvent X n u v) {m : ℕ} (hm : m < n) :
    |gridPoint w n (gridIndex X w n ω) m| ≤ M' m := by
  have hmem := mem_sliceEvent_gridPoint (X := X) hw ω m hm
  rw [Set.mem_Ioc] at hmem
  have hinc := abs_le.mp (abs_increment_le_of_mem_barrierEvent hM0 hM hb hm)
  have hMMm := hMM m hm
  have hwm := hw m
  rw [abs_le]
  exact ⟨by linarith [hmem.2, hinc.1], by linarith [hmem.1, hinc.2]⟩

theorem measure_barrierEvent_le {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {X : ℕ → Ω → ℝ} {N : ℕ → Ω' → ℝ} {w M M' u v : ℕ → ℝ} {n : ℕ}
    {ε : ℝ}
    (hX : ∀ m, Measurable (X m)) (hN : ∀ m, Measurable (N m))
    (hw : ∀ m, 0 < w m)
    (hwsum : ∀ j, j ≤ n → ∑ m ∈ Finset.range j, w m ≤ 2)
    (hM0 : ∀ j, 0 ≤ M j)
    (hM : ∀ j, 1 ≤ j → j ≤ n → -M j ≤ u j ∧ v j ≤ M j) (hε : 0 ≤ ε)
    (hMM : ∀ m, m < n → M m + M (m + 1) + w m ≤ M' m)
    (hcmp : IsWindowComparison P Q X N w M' n ε) :
    (P (barrierEvent X n u v)).toReal
      ≤ (1 + ε) * (Q (barrierEvent N n (fun j => u j - 2) (fun j => v j + 2))).toReal := by
  classical
  set A := barrierEvent X n u v with hAdef
  set Bw := barrierEvent N n (fun j => u j - 2) (fun j => v j + 2) with hBwdef
  set F : (Fin n → ℤ) → Set Ω := fun k => A ∩ sliceEvent X w n (gridPoint w n k) with hFdef
  set G : (Fin n → ℤ) → Set Ω' :=
    fun k => if (F k).Nonempty then sliceEvent N w n (gridPoint w n k) else ∅ with hGdef
  
  have hFmeas : ∀ k, MeasurableSet (F k) := fun k =>
    (measurableSet_barrierEvent hX n u v).inter (measurableSet_sliceEvent hX w n _)
  have hGmeas : ∀ k, MeasurableSet (G k) := by
    intro k
    by_cases h : (F k).Nonempty
    · simpa only [hGdef, if_pos h] using measurableSet_sliceEvent hN w n (gridPoint w n k)
    · simpa only [hGdef, if_neg h] using MeasurableSet.empty
  
  have hFdisj : Pairwise (Function.onFun Disjoint F) := fun k k' hne =>
    (sliceEvent_gridPoint_disjoint hw hne).mono Set.inter_subset_right Set.inter_subset_right
  have hGdisj : Pairwise (Function.onFun Disjoint G) := by
    intro k k' hne
    simp only [hGdef, Function.onFun]
    split_ifs
    · exact sliceEvent_gridPoint_disjoint hw hne
    all_goals simp
  
  have hAunion : A = ⋃ k, F k := by
    ext ω
    refine ⟨fun hω => Set.mem_iUnion.mpr ⟨gridIndex X w n ω, hω, mem_sliceEvent_gridPoint hw ω⟩,
      fun h => ?_⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
    exact hk.1
  
  have hconv : ∀ (s : Set Ω) (t : Set Ω'), (P s).toReal ≤ (1 + ε) * (Q t).toReal →
      P s ≤ ENNReal.ofReal (1 + ε) * Q t := by
    intro s t h
    rw [← ENNReal.ofReal_toReal (measure_ne_top P s), ← ENNReal.ofReal_toReal (measure_ne_top Q t),
      ← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal h
  have hGpos : ∀ k, (F k).Nonempty → G k = sliceEvent N w n (gridPoint w n k) := by
    intro k h
    simp only [hGdef]
    rw [if_pos h]
  
  have hslice : ∀ k, P (F k) ≤ ENNReal.ofReal (1 + ε) * Q (G k) := by
    intro k
    by_cases h : (F k).Nonempty
    · obtain ⟨ω, hωA, hωs⟩ := h
      
      have hkeq : k = gridIndex X w n ω := by
        by_contra hne
        exact Set.disjoint_left.mp (sliceEvent_gridPoint_disjoint (X := X) hw hne) hωs
          (mem_sliceEvent_gridPoint hw ω)
      have henv : ∀ m, m < n → |gridPoint w n k m| ≤ M' m := by
        intro m hm
        rw [hkeq]
        exact abs_gridPoint_le_of_mem_barrierEvent hw hM0 hM hMM hωA hm
      have hup := (hcmp (gridPoint w n k) henv).2
      rw [hGpos k ⟨ω, hωA, hωs⟩]
      exact le_trans (measure_mono Set.inter_subset_right) (hconv _ _ hup)
    · have : F k = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      simp [this]
  
  have hGsub : (⋃ k, G k) ⊆ Bw := by
    refine Set.iUnion_subset fun k => ?_
    by_cases h : (F k).Nonempty
    · obtain ⟨ω, hωA, hωs⟩ := h
      rw [hGpos k ⟨ω, hωA, hωs⟩]
      exact sliceEvent_subset_barrierEvent_widen hwsum hωs hωA
    · simp only [hGdef, if_neg h]
      exact Set.empty_subset _
  
  have key : P A ≤ ENNReal.ofReal (1 + ε) * Q Bw := by
    have h := mul_measure_le_of_cellwise (μ := P) (ν := Q) (S := A) (T := Bw) (a := 1)
      (b := ENNReal.ofReal (1 + ε)) hFmeas hGmeas hFdisj hGdisj hAunion.subset hGsub
      fun k => by rw [one_mul]; exact hslice k
    rwa [one_mul] at h
  
  have hle := ENNReal.toReal_mono (by
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q Bw)) key
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at hle

theorem le_measure_barrierEvent {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {X : ℕ → Ω → ℝ} {N : ℕ → Ω' → ℝ} {w M M' u v : ℕ → ℝ} {n : ℕ}
    {ε : ℝ}
    (hX : ∀ m, Measurable (X m)) (hN : ∀ m, Measurable (N m))
    (hw : ∀ m, 0 < w m)
    (hwsum : ∀ j, j ≤ n → ∑ m ∈ Finset.range j, w m ≤ 2)
    (hM0 : ∀ j, 0 ≤ M j)
    (hM : ∀ j, 1 ≤ j → j ≤ n → -M j ≤ u j ∧ v j ≤ M j)
    (hMM : ∀ m, m < n → M m + M (m + 1) + w m ≤ M' m)
    (hcmp : IsWindowComparison P Q X N w M' n ε) :
    (1 - ε) * (Q (barrierEvent N n (fun j => u j + 2) (fun j => v j - 2))).toReal
      ≤ (P (barrierEvent X n u v)).toReal := by
  classical
  set A := barrierEvent X n u v with hAdef
  set B := barrierEvent N n (fun j => u j + 2) (fun j => v j - 2) with hBdef
  rcases le_or_gt (1 - ε) 0 with hneg | hpos
  · 
    nlinarith [ENNReal.toReal_nonneg (a := Q B), ENNReal.toReal_nonneg (a := P A)]
  
  have hMnar : ∀ j, 1 ≤ j → j ≤ n → -M j ≤ u j + 2 ∧ v j - 2 ≤ M j := by
    intro j hj1 hjn
    obtain ⟨h1, h2⟩ := hM j hj1 hjn
    exact ⟨by linarith, by linarith⟩
  set F : (Fin n → ℤ) → Set Ω' := fun k => B ∩ sliceEvent N w n (gridPoint w n k) with hFdef
  set G : (Fin n → ℤ) → Set Ω :=
    fun k => if (F k).Nonempty then sliceEvent X w n (gridPoint w n k) else ∅ with hGdef
  have hFmeas : ∀ k, MeasurableSet (F k) := fun k =>
    (measurableSet_barrierEvent hN n _ _).inter (measurableSet_sliceEvent hN w n _)
  have hGmeas : ∀ k, MeasurableSet (G k) := by
    intro k
    by_cases h : (F k).Nonempty
    · simpa only [hGdef, if_pos h] using measurableSet_sliceEvent hX w n (gridPoint w n k)
    · simpa only [hGdef, if_neg h] using MeasurableSet.empty
  have hFdisj : Pairwise (Function.onFun Disjoint F) := fun k k' hne =>
    (sliceEvent_gridPoint_disjoint hw hne).mono Set.inter_subset_right Set.inter_subset_right
  have hGdisj : Pairwise (Function.onFun Disjoint G) := by
    intro k k' hne
    simp only [hGdef, Function.onFun]
    split_ifs
    · exact sliceEvent_gridPoint_disjoint hw hne
    all_goals simp
  have hBunion : B = ⋃ k, F k := by
    ext ω
    refine ⟨fun hω => Set.mem_iUnion.mpr ⟨gridIndex N w n ω, hω, mem_sliceEvent_gridPoint hw ω⟩,
      fun h => ?_⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
    exact hk.1
  have hGpos : ∀ k, (F k).Nonempty → G k = sliceEvent X w n (gridPoint w n k) := by
    intro k h
    simp only [hGdef]
    rw [if_pos h]
  have hconv : ∀ (t : Set Ω') (r : Set Ω), (1 - ε) * (Q t).toReal ≤ (P r).toReal →
      ENNReal.ofReal (1 - ε) * Q t ≤ P r := by
    intro t r h
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q t), ← ENNReal.ofReal_toReal (measure_ne_top P r),
      ← ENNReal.ofReal_mul hpos.le]
    exact ENNReal.ofReal_le_ofReal h
  have hslice : ∀ k, ENNReal.ofReal (1 - ε) * Q (F k) ≤ P (G k) := by
    intro k
    by_cases h : (F k).Nonempty
    · obtain ⟨ω, hωB, hωs⟩ := h
      have hkeq : k = gridIndex N w n ω := by
        by_contra hne
        exact Set.disjoint_left.mp (sliceEvent_gridPoint_disjoint (X := N) hw hne) hωs
          (mem_sliceEvent_gridPoint hw ω)
      have henv : ∀ m, m < n → |gridPoint w n k m| ≤ M' m := by
        intro m hm
        rw [hkeq]
        exact abs_gridPoint_le_of_mem_barrierEvent hw hM0 hMnar hMM hωB hm
      have hlow := (hcmp (gridPoint w n k) henv).1
      rw [hGpos k ⟨ω, hωB, hωs⟩]
      refine le_trans ?_ (hconv _ _ hlow)
      gcongr
      exact Set.inter_subset_right
    · have : F k = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      simp [this]
  have hGsub : (⋃ k, G k) ⊆ A := by
    refine Set.iUnion_subset fun k => ?_
    by_cases h : (F k).Nonempty
    · obtain ⟨ω, hωB, hωs⟩ := h
      rw [hGpos k ⟨ω, hωB, hωs⟩]
      exact sliceEvent_subset_barrierEvent_of_narrow hwsum hωs hωB
    · simp only [hGdef, if_neg h]
      exact Set.empty_subset _
  have key : ENNReal.ofReal (1 - ε) * Q B ≤ P A := by
    have h := mul_measure_le_of_cellwise (μ := Q) (ν := P) (S := B) (T := A)
      (a := ENNReal.ofReal (1 - ε)) (b := 1) hFmeas hGmeas hFdisj hGdisj hBunion.subset hGsub
      fun k => by rw [one_mul]; exact hslice k
    rwa [one_mul] at h
  have hle := ENNReal.toReal_mono (measure_ne_top P A) key
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos.le] at hle

omit [MeasurableSpace Ω'] in

theorem barrierEvent_recentre {N G : ℕ → Ω' → ℝ} {θ : ℕ → ℝ} {C : ℝ} {n : ℕ} {u v : ℕ → ℝ}
    (hNG : ∀ m ω, N m ω = G m ω + θ m)
    (hθ : ∀ j, j ≤ n → |(∑ m ∈ Finset.range j, θ m) - j| ≤ C) :
    barrierEvent N n u v
      ⊆ barrierEvent G n (fun j => u j - j - C) (fun j => v j - j + C) := by
  intro ω hω j hj1 hjn
  have hwalk : walk N j ω = walk G j ω + ∑ m ∈ Finset.range j, θ m := by
    rw [walk_apply, walk_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => hNG m ω
  have hb := hω j hj1 hjn
  have hθj := abs_le.1 (hθ j hjn)
  rw [Set.mem_Icc, hwalk] at hb
  rw [Set.mem_Icc]
  constructor <;> simp only <;> linarith [hb.1, hb.2, hθj.1, hθj.2]

omit [MeasurableSpace Ω'] in

theorem barrierEvent_recentre_subset {N G : ℕ → Ω' → ℝ} {θ : ℕ → ℝ} {C : ℝ} {n : ℕ} {u v : ℕ → ℝ}
    (hNG : ∀ m ω, N m ω = G m ω + θ m)
    (hθ : ∀ j, j ≤ n → |(∑ m ∈ Finset.range j, θ m) - j| ≤ C) :
    barrierEvent G n (fun j => u j - j + C) (fun j => v j - j - C)
      ⊆ barrierEvent N n u v := by
  intro ω hω j hj1 hjn
  have hwalk : walk N j ω = walk G j ω + ∑ m ∈ Finset.range j, θ m := by
    rw [walk_apply, walk_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => hNG m ω
  have hb := hω j hj1 hjn
  have hθj := abs_le.1 (hθ j hjn)
  rw [Set.mem_Icc] at hb
  simp only at hb
  rw [Set.mem_Icc, hwalk]
  constructor <;> linarith [hb.1, hb.2, hθj.1, hθj.2]

theorem probabilityResult2_of_result1Lower {G : ℕ → Ω → ℝ} {v : ℕ → ℝ≥0} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : IsGaussianWalk G v μ) {vmin vmax : ℝ} (hv : VarBracket v vmin
      vmax)
    {R : ℝ} (hR : Result1LowerOn G μ vmin R (result1LowerConst vmin vmax)) :
      ∀ a : ℝ, result2ThresholdOf R ≤ a → ∀ n : ℕ, 1 ≤ n →
        4 * Real.log n ^ 20 ≤ (n : ℝ) → 4 * Real.log n ^ 8 ≤ (n : ℝ) * vmin →
        ∀ hf g : ℕ → ℝ, (∀ j, 1 ≤ j → j ≤ n → |hf j| ≤ 10 * Real.log j) →
          (∀ j, g j ≤ -(result2Slope vmin vmax * j)) →
            result1LowerConst vmin vmax / 2 * min 1 (a / Real.sqrt n)
                ≤ (μ {ω | ∀ j, 1 ≤ j → j ≤ n → g j ≤ walk G j ω ∧
                      walk G j ω ≤ min a (result2Slope vmin vmax * j) + hf j}).toReal ∧
              (μ {ω | ∀ j, 1 ≤ j → j ≤ n → g j ≤ walk G j ω ∧
                    walk G j ω ≤ min a (result2Slope vmin vmax * j) + hf j}).toReal
                ≤ result1Const vmin vmax * min 1 (a / Real.sqrt n) := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  have hlow := h.le_measure_bandEvent_of_result1Lower ⟨hvmin, hlo, hhi⟩ hR
  refine fun a ha n hn hbig hbig2 hf g hhf hg =>
    ⟨hlow a ha n hn hbig hbig2 hf g hhf hg, ?_⟩
  have hlog20 : (0 : ℝ) ≤ Real.log n ^ 20 := by positivity
  have hlog8 : (0 : ℝ) ≤ Real.log n ^ 8 := by positivity
  exact h.measure_bandEvent_le ⟨hvmin, hlo, hhi⟩
    (le_trans (le_result2ThresholdOf R) ha) hn (by linarith) (by linarith)
    (fun j hj1 hjn => le_trans (le_abs_self _) (hhf j hj1 hjn))

lemma min_one_div_sqrt_add_le {a c : ℝ} {n : ℕ} (ha : 1 ≤ a) (hc : 0 ≤ c) (hn : 1 ≤ n) :
    min 1 ((a + c) / Real.sqrt n) ≤ (1 + c) * min 1 (a / Real.sqrt n) := by
  have hs : (1 : ℝ) ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hs0 : (0 : ℝ) < Real.sqrt n := lt_of_lt_of_le one_pos hs
  have hstep : (a + c) / Real.sqrt n ≤ (1 + c) * (a / Real.sqrt n) := by
    rw [div_le_iff₀ hs0]
    have : (1 + c) * (a / Real.sqrt n) * Real.sqrt n = (1 + c) * a := by
      field_simp
    rw [this]
    nlinarith
  refine le_trans (min_le_min le_rfl hstep) ?_
  exact min_one_mul_le (by linarith)

lemma half_min_one_div_sqrt_le {a c : ℝ} {n : ℕ} (hc : 2 * c ≤ a) (hn : 1 ≤ n) :
    1 / 2 * min 1 (a / Real.sqrt n) ≤ min 1 ((a - c) / Real.sqrt n) := by
  have hs : (1 : ℝ) ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hs0 : (0 : ℝ) < Real.sqrt n := lt_of_lt_of_le one_pos hs
  have hhalf : a / Real.sqrt n / 2 ≤ (a - c) / Real.sqrt n := by
    rw [div_div, div_le_div_iff₀ (by positivity) hs0]
    nlinarith
  refine le_trans ?_ (min_le_min le_rfl hhalf)
  rcases le_or_gt 1 (a / Real.sqrt n) with h | h
  · rw [min_eq_left h]
    rcases le_or_gt 1 (a / Real.sqrt n / 2) with h2 | h2
    · rw [min_eq_left h2]; norm_num
    · rw [min_eq_right h2.le]; linarith
  · rw [min_eq_right h.le, min_eq_right (by linarith : a / Real.sqrt n / 2 ≤ 1)]
    linarith

omit [MeasurableSpace Ω] in

lemma barrierEvent_subset_suffix {X : ℕ → Ω → ℝ} {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {u v : ℕ → ℝ} :
    barrierEvent X n u v
      ⊆ barrierEvent (fun m => X (m + k)) (n - k)
          (fun i => u (k + i) - v k) (fun i => v (k + i) - u k) := by
  intro ω hω i hi1 hin
  have hbk := Set.mem_Icc.1 (hω k hk1 hkn)
  have hbi := Set.mem_Icc.1 (hω (k + i) (by omega) (by omega))
  simp only at hbk hbi ⊢
  rw [Set.mem_Icc, walk_shift]
  exact ⟨by linarith [hbi.1, hbk.2], by linarith [hbi.2, hbk.1]⟩

lemma sum_range_add_shift {f : ℕ → ℝ} (k j : ℕ) :
    (∑ m ∈ Finset.range (k + j), f m)
      = (∑ m ∈ Finset.range k, f m) + ∑ m ∈ Finset.range j, f (m + k) := by
  rw [Finset.sum_range_add]
  exact congrArg _ (Finset.sum_congr rfl fun m _ => by rw [add_comm])

lemma sum_shift_le {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m) {n k : ℕ} (hkn : k ≤ n)
    (hwsum : ∀ j, j ≤ n → ∑ m ∈ Finset.range j, w m ≤ 2) :
    ∀ j, j ≤ n - k → ∑ m ∈ Finset.range j, w (m + k) ≤ 2 := by
  intro j hj
  have h1 := hwsum (k + j) (by omega)
  rw [sum_range_add_shift] at h1
  have h2 : (0 : ℝ) ≤ ∑ m ∈ Finset.range k, w m := Finset.sum_nonneg fun m _ => hw m
  linarith

theorem isWindowComparison_shift_of_indep {P : Measure Ω} {Q : Measure Ω'}
    {X : ℕ → Ω → ℝ} {N : ℕ → Ω' → ℝ} {w M : ℕ → ℝ} {n k : ℕ}
    {ε : ℕ → ℝ} {E : ℝ}
    (hXi : iIndepFun X P) (hNi : iIndepFun N Q) (hkn : k ≤ n)
    (hε0 : ∀ m, m < n → 0 ≤ ε m) (hsum : ∑ m ∈ Finset.range n, ε m ≤ E) (hE : E ≤ 1 / 2)
    (hcmp : ∀ m, m < n → IsWindowComparison₁ P Q (X m) (N m) (w m) (M m) (ε m)) :
    IsWindowComparison P Q (fun m => X (m + k)) (fun m => N (m + k))
      (fun m => w (m + k)) (fun m => M (m + k)) (n - k) (2 * E) := by
  refine isWindowComparison_of_indep (ε := fun m => ε (m + k))
    (hXi.precomp fun x y h => by omega) (hNi.precomp fun x y h => by omega)
    (fun m hm => hε0 _ (by omega)) ?_ hE (fun m hm => hcmp _ (by omega))
  have hsplit := sum_range_add_shift (f := ε) k (n - k)
  rw [show k + (n - k) = n from by omega] at hsplit
  have hnn : (0 : ℝ) ≤ ∑ m ∈ Finset.range k, ε m :=
    Finset.sum_nonneg fun m hm => hε0 m (by have := Finset.mem_range.1 hm; omega)
  linarith

lemma drift_shift_le {θ : ℕ → ℝ} {C : ℝ} {n k : ℕ} (hkn : k ≤ n)
    (hθ : ∀ j, j ≤ n → |(∑ m ∈ Finset.range j, θ m) - j| ≤ C) :
    ∀ i, i ≤ n - k → |(∑ m ∈ Finset.range i, θ (m + k)) - i| ≤ 2 * C := by
  intro i hi
  have h1 := hθ (k + i) (by omega)
  have h2 := hθ k (by omega)
  rw [sum_range_add_shift] at h1
  have hcast : (((k + i : ℕ)) : ℝ) = (k : ℝ) + (i : ℝ) := by push_cast; ring
  rw [hcast] at h1
  have := abs_le.1 h1
  have h2' := abs_le.1 h2
  rw [abs_le]
  constructor <;> linarith [this.1, this.2, h2'.1, h2'.2]

lemma log_natCast_add_le {k i : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i) :
    Real.log ((k : ℝ) + i) ≤ Real.log k + Real.log i + Real.log 2 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hle : (k : ℝ) + i ≤ 2 * ((k : ℝ) * i) := by nlinarith
  calc Real.log ((k : ℝ) + i)
      ≤ Real.log (2 * ((k : ℝ) * i)) := Real.log_le_log (by positivity) hle
    _ = Real.log 2 + (Real.log k + Real.log i) := by
        rw [Real.log_mul (by norm_num) (by positivity),
          Real.log_mul (by linarith) (by linarith)]
    _ = Real.log k + Real.log i + Real.log 2 := by ring

lemma min_one_div_sqrt_suffix_le {a K : ℝ} {n m : ℕ} (hK : 1 ≤ K) (ha : 0 ≤ a)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ≤ 2 * m) :
    min 1 (K * a / Real.sqrt m) ≤ Real.sqrt 2 * K * min 1 (a / Real.sqrt n) := by
  have hm0 : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hn0 : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hsn : Real.sqrt n ≤ Real.sqrt 2 * Real.sqrt m := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hnm)
  have hstep : K * a / Real.sqrt m ≤ Real.sqrt 2 * K * (a / Real.sqrt n) := by
    rw [div_le_iff₀ hm0]
    have hcalc : Real.sqrt 2 * K * (a / Real.sqrt n) * Real.sqrt m
        = K * a * (Real.sqrt 2 * Real.sqrt m / Real.sqrt n) := by
      field_simp
    rw [hcalc]
    have hge : (1 : ℝ) ≤ Real.sqrt 2 * Real.sqrt m / Real.sqrt n := (one_le_div hn0).2 hsn
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ K) ha]
  refine le_trans (min_le_min le_rfl hstep) (min_one_mul_le ?_)
  nlinarith [h2, hK]

theorem le_measure_barrierEvent_capped_of_result1Lower {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {G N : ℕ → Ω' → ℝ} {v : ℕ → ℝ≥0} (hGw : IsGaussianWalk G v Q)
    {vmin vmax : ℝ} (hvmin : 0 < vmin)
    (hvlo : ∀ i, vmin ≤ (v i : ℝ)) (hvhi : ∀ i, (v i : ℝ) ≤ vmax)
    {R : ℝ} (hR : Result1LowerOn G Q vmin R (result1LowerConst vmin vmax))
    {θ : ℕ → ℝ} {C narrow a : ℝ} {n : ℕ} {hf : ℕ → ℝ}
    (hC : 0 ≤ C) (hnar : 0 ≤ narrow)
    (hNG : ∀ m ω, N m ω = G m ω + θ m)
    (hθ : ∀ j, j ≤ n → |(∑ m ∈ Finset.range j, θ m) - j| ≤ C)
    (ha : result2ThresholdOf R + narrow + C ≤ a) (hn : 1 ≤ n)
    (hbig : 4 * Real.log n ^ 20 ≤ (n : ℝ)) (hbig2 : 4 * Real.log n ^ 8 ≤ (n : ℝ) * vmin)
    (hhf : ∀ j, 1 ≤ j → j ≤ n → |hf j| ≤ 10 * Real.log j) :
    result1LowerConst vmin vmax / 2 * min 1 ((a - narrow - C) / Real.sqrt n)
      ≤ (Q (barrierEvent N n
            (fun j => -((result2Slope vmin vmax + narrow + C) * j) + narrow)
            (fun j => min a ((result2Slope vmin vmax + narrow + C) * j)
              + j + hf j - narrow))).toReal := by
  have hres2 := probabilityResult2_of_result1Lower hGw ⟨hvmin, hvlo, hvhi⟩ hR
  set B₂ := result2Slope vmin vmax with hB₂d
  
  have hgeq : ∀ j : ℕ, 1 ≤ j →
      min (-((B₂ + narrow + C) * j) + narrow - j + C) (-(B₂ * j))
        = -((B₂ + narrow + C) * j) + narrow - j + C := by
    intro j hj1
    refine min_eq_left ?_
    have hj1' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    nlinarith [hj1', hC, hnar]
  
  have hcap : ∀ j : ℕ, 1 ≤ j →
      min (a - narrow - C) (B₂ * j) + narrow + C ≤ min a ((B₂ + narrow + C) * j) := by
    intro j hj1
    have hj1' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    rcases le_total ((B₂ + narrow + C) * j) a with h | h
    · rw [min_eq_right h]
      nlinarith [min_le_right (a - narrow - C) (B₂ * j), hj1', hC, hnar]
    · rw [min_eq_left h]
      linarith [min_le_left (a - narrow - C) (B₂ * j)]
  have hr2 := (hres2 (a - narrow - C) (by linarith) n hn hbig hbig2 hf
    (fun j => min (-((B₂ + narrow + C) * j) + narrow - j + C) (-(B₂ * j))) hhf
    (fun j => min_le_right _ _)).1
  have hsub : {ω | ∀ j, 1 ≤ j → j ≤ n →
        min (-((B₂ + narrow + C) * j) + narrow - j + C) (-(B₂ * j)) ≤ walk G j ω ∧
          walk G j ω ≤ min (a - narrow - C) (B₂ * j) + hf j}
      ⊆ barrierEvent G n (fun j => -((B₂ + narrow + C) * j) + narrow - j + C)
          (fun j => min a ((B₂ + narrow + C) * j) + j + hf j - narrow - j - C) := by
    intro ω hω j hj1 hjn
    obtain ⟨hlo, hhi⟩ := hω j hj1 hjn
    rw [hgeq j hj1] at hlo
    rw [Set.mem_Icc]
    exact ⟨by simp only; linarith, by simp only; linarith [hcap j hj1]⟩
  have hsub2 := barrierEvent_recentre_subset (N := N) (G := G) hNG hθ
    (u := fun j => -((B₂ + narrow + C) * j) + narrow)
    (v := fun j => min a ((B₂ + narrow + C) * j) + j + hf j - narrow)
  exact le_trans hr2
    (ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono (le_trans hsub hsub2)))

theorem measure_barrierEvent_drift_le_of_threshold {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {G N : ℕ → Ω' → ℝ} {v : ℕ → ℝ≥0} (hGw : IsGaussianWalk G v Q)
    {vmin vmax : ℝ} (hvmin : 0 < vmin)
    (hvlo : ∀ i, vmin ≤ (v i : ℝ)) (hvhi : ∀ i, (v i : ℝ) ≤ vmax)
    {θ : ℕ → ℝ} {C s a : ℝ} {n : ℕ} {hf u v' : ℕ → ℝ}
    (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hNG : ∀ m ω, N m ω = G m ω + θ m)
    (hθ : ∀ j, j ≤ n → |(∑ m ∈ Finset.range j, θ m) - j| ≤ C)
    (hv : ∀ j, 1 ≤ j → j ≤ n → v' j ≤ a + s + j + hf j)
    {R : ℝ} (hR : 1000 ≤ R) (ha : max 1 R ≤ a) (hn : 1 ≤ n)
    (hbig : 2 * Real.log n ^ 20 ≤ (n : ℝ)) (hbig2 : 2 * Real.log n ^ 8 ≤ (n : ℝ) * vmin)
    (hhf : ∀ j, 1 ≤ j → j ≤ n → |hf j| ≤ 10 * Real.log j) :
    (Q (barrierEvent N n u v')).toReal
      ≤ result1Const vmin vmax * (1 + s + C) * min 1 (a / Real.sqrt n) := by
  have ha1 : (1 : ℝ) ≤ a := le_trans (le_max_left _ _) ha
  have haT : R ≤ a := le_trans (le_max_right _ _) ha
  have hr1 := hGw.measure_forall_le_le ⟨hvmin, hvlo, hvhi⟩ (a := a + (s + C)) (by linarith) hn
    hbig hbig2 (fun j hj1 hjn => le_trans (le_abs_self _) (hhf j hj1 hjn))
  have hshift := barrierEvent_recentre (N := N) (G := G) hθ (u := u) (v := v') (hNG := hNG)
  have hsub : barrierEvent N n u v'
      ⊆ {ω | ∀ j, 1 ≤ j → j ≤ n → walk G j ω ≤ a + (s + C) + hf j} := by
    intro ω hω j hj1 hjn
    have h := Set.mem_Icc.1 (hshift hω j hj1 hjn)
    have hvj := hv j hj1 hjn
    simp only at h
    linarith [h.2]
  refine le_trans (le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)) hr1) ?_
  have hmm := min_one_div_sqrt_add_le (a := a) (c := s + C) (n := n) ha1 (by linarith) hn
  have hrc : (1 : ℝ) ≤ result1Const vmin vmax := one_le_result1Const vmin vmax
  have hmin0 : (0 : ℝ) ≤ min 1 (a / Real.sqrt n) :=
    le_min zero_le_one (div_nonneg (by linarith) (Real.sqrt_nonneg _))
  nlinarith [hmm, hrc, hmin0]

theorem proposition5_lower_of_result1Lower {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {G : ℕ → Ω' → ℝ} {v : ℕ → ℝ≥0} (hGw : IsGaussianWalk G v Q)
    {vmin vmax : ℝ} (hvmin : 0 < vmin)
    (hvlo : ∀ i, vmin ≤ (v i : ℝ)) (hvhi : ∀ i, (v i : ℝ) ≤ vmax)
    {R : ℝ} (hR : Result1LowerOn G Q vmin R (result1LowerConst vmin vmax))
    {θ : ℕ → ℝ} {C B : ℝ} (hC : 0 ≤ C)
    (hB : result2Slope vmin vmax + 2 + C ≤ B) :
      ∀ (P : Measure Ω) (_ : IsProbabilityMeasure P) (L : ℕ → Ω → ℝ) (N : ℕ → Ω' → ℝ)
        (w M M' : ℕ → ℝ) (n : ℕ) (ε a : ℝ) (hf : ℕ → ℝ),
        (∀ m, Measurable (L m)) → (∀ m, Measurable (N m)) →
        (∀ m ω, N m ω = G m ω + θ m) →
        (∀ j, j ≤ n → |(∑ m ∈ Finset.range j, θ m) - j| ≤ C) →
        (∀ m, 0 < w m) →
        (∀ j, j ≤ n → ∑ m ∈ Finset.range j, w m ≤ 2) →
        (∀ j, 0 ≤ M j) →
        
        (∀ j, 1 ≤ j → j ≤ n →
          (result2Slope vmin vmax + 2 + C) * j ≤ M j ∧
            (result2Slope vmin vmax + 2 + C) * j + j + hf j ≤ M j) →
        (∀ m, m < n → M m + M (m + 1) + w m ≤ M' m) →
        0 ≤ ε → ε ≤ 1 / 2 → IsWindowComparison P Q L N w M' n ε →
        max (max 1 (result2ThresholdOf R + 2 + C)) (4 + 2 * C) ≤ a → 1 ≤ n →
        4 * Real.log n ^ 20 ≤ (n : ℝ) → 4 * Real.log n ^ 8 ≤ (n : ℝ) * vmin →
        (∀ j, 1 ≤ j → j ≤ n → |hf j| ≤ 10 * Real.log j) →
          result1LowerConst vmin vmax / 2 / 4 * min 1 (a / Real.sqrt n)
            ≤ (P (barrierEvent L n
                  (fun j => -a - B * j)
                  (fun j => a + j + hf j))).toReal := by
  have hα₂ : (0 : ℝ) < result1LowerConst vmin vmax / 2 := by
    linarith [result1LowerConst_pos hvmin (lt_of_lt_of_le hvmin ((hvlo 0).trans (hvhi 0)))]
  set B₂ := result2Slope vmin vmax with hB₂d
  set a₀₂ := result2ThresholdOf R with ha₀₂d
  set α₂ := result1LowerConst vmin vmax / 2 with hα₂d
  intro P hP L N w M M' n ε a hf hL hN hNG hθ hw hwsum hM0 hMcap hMM hε0 hε hcmp ha hn hbig
    hbig2 hhf
  have ha1 : (1 : ℝ) ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have ha2 : a₀₂ + 2 + C ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have ha4 : 4 + 2 * C ≤ a := le_trans (le_max_right _ _) ha
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsn : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  
  have hchain := le_measure_barrierEvent_capped_of_result1Lower hGw hvmin hvlo hvhi hR hC
    (by norm_num : (0 : ℝ) ≤ 2) hNG hθ ha2 hn hbig hbig2 hhf
  rw [← hB₂d, ← hα₂d] at hchain
  
  have hM' : ∀ j, 1 ≤ j → j ≤ n → -M j ≤ -((B₂ + 2 + C) * j) ∧
      min a ((B₂ + 2 + C) * j) + j + hf j ≤ M j := by
    intro j hj1 hjn
    obtain ⟨h1, h2⟩ := hMcap j hj1 hjn
    exact ⟨by linarith, by linarith [min_le_right a ((B₂ + 2 + C) * j)]⟩
  have h4 := le_measure_barrierEvent hL hN hw hwsum hM0 hM' hMM hcmp
  
  have hwide : barrierEvent L n (fun j => -((B₂ + 2 + C) * j))
        (fun j => min a ((B₂ + 2 + C) * j) + j + hf j)
      ⊆ barrierEvent L n (fun j => -a - B * j) (fun j => a + j + hf j) := by
    intro ω hω j hj1 hjn
    have hb := Set.mem_Icc.1 (hω j hj1 hjn)
    have hBj : (B₂ + 2 + C) * (j : ℝ) ≤ B * (j : ℝ) :=
      mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg j)
    simp only at hb ⊢
    rw [Set.mem_Icc]
    exact ⟨by linarith [hb.1], by linarith [hb.2, min_le_left a ((B₂ + 2 + C) * (j : ℝ))]⟩
  have hlast : (P (barrierEvent L n (fun j => -((B₂ + 2 + C) * j))
        (fun j => min a ((B₂ + 2 + C) * j) + j + hf j))).toReal
      ≤ (P (barrierEvent L n (fun j => -a - B * j)
            (fun j => a + j + hf j))).toReal :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hwide)
  have hhalf : 1 / 2 * min 1 (a / Real.sqrt n) ≤ min 1 ((a - 2 - C) / Real.sqrt n) := by
    have := half_min_one_div_sqrt_le (a := a) (c := 2 + C) (n := n) (by linarith) hn
    simpa only [show a - (2 + C) = a - 2 - C by ring] using this
  have hmin0 : (0 : ℝ) ≤ min 1 (a / Real.sqrt n) := le_min zero_le_one (by positivity)
  nlinarith [h4, hchain, hhalf, hlast, hα₂.le, hmin0,
    ENNReal.toReal_nonneg (a := Q (barrierEvent N n (fun j => -((B₂ + 2 + C) * j) + 2)
      (fun j => min a ((B₂ + 2 + C) * j) + j + hf j - 2)))]

theorem proposition5_lower {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {G : ℕ → Ω' → ℝ} {v : ℕ → ℝ≥0} (hGw : IsGaussianWalk G v Q)
    {vmin vmax : ℝ} (hvmin : 0 < vmin)
    (hvlo : ∀ i, vmin ≤ (v i : ℝ)) (hvhi : ∀ i, (v i : ℝ) ≤ vmax)
    {θ : ℕ → ℝ} {C B : ℝ} (hC : 0 ≤ C)
    (hB : result2Slope vmin vmax + 2 + C ≤ B) :
      ∀ (P : Measure Ω) (_ : IsProbabilityMeasure P) (L : ℕ → Ω → ℝ) (N : ℕ → Ω' → ℝ)
        (w M M' : ℕ → ℝ) (n : ℕ) (ε a : ℝ) (hf : ℕ → ℝ),
        (∀ m, Measurable (L m)) → (∀ m, Measurable (N m)) →
        (∀ m ω, N m ω = G m ω + θ m) →
        (∀ j, j ≤ n → |(∑ m ∈ Finset.range j, θ m) - j| ≤ C) →
        (∀ m, 0 < w m) →
        (∀ j, j ≤ n → ∑ m ∈ Finset.range j, w m ≤ 2) →
        (∀ j, 0 ≤ M j) →
        
        (∀ j, 1 ≤ j → j ≤ n →
          (result2Slope vmin vmax + 2 + C) * j ≤ M j ∧
            (result2Slope vmin vmax + 2 + C) * j + j + hf j ≤ M j) →
        (∀ m, m < n → M m + M (m + 1) + w m ≤ M' m) →
        0 ≤ ε → ε ≤ 1 / 2 → IsWindowComparison P Q L N w M' n ε →
        max (max 1 (result2Threshold vmin vmax + 2 + C)) (4 + 2 * C) ≤ a → 1 ≤ n →
        4 * Real.log n ^ 20 ≤ (n : ℝ) → 4 * Real.log n ^ 8 ≤ (n : ℝ) * vmin →
        (∀ j, 1 ≤ j → j ≤ n → |hf j| ≤ 10 * Real.log j) →
          result1LowerConst vmin vmax / 2 / 4 * min 1 (a / Real.sqrt n)
            ≤ (P (barrierEvent L n
                  (fun j => -a - B * j)
                  (fun j => a + j + hf j))).toReal :=
  proposition5_lower_of_result1Lower hGw hvmin hvlo hvhi
    ((result1Lower_iteratedLog vmin vmax).on hGw ⟨hvmin, hvlo, hvhi⟩) hC hB

set_option maxHeartbeats 1000000 in

theorem proposition5_upper_of_threshold {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {G : ℕ → Ω' → ℝ} {v : ℕ → ℝ≥0} (hGw : IsGaussianWalk G v Q)
    {vmin vmax : ℝ} (hvmin : 0 < vmin)
    (hvlo : ∀ i, vmin ≤ (v i : ℝ)) (hvhi : ∀ i, (v i : ℝ) ≤ vmax)
    {θ : ℕ → ℝ} {C B : ℝ} (hC : 0 ≤ C) (hB : 0 < B) {R : ℝ} (hR : 1000 ≤ R) :
      ∀ (P : Measure Ω) (_ : IsProbabilityMeasure P) (L : ℕ → Ω → ℝ) (N : ℕ → Ω' → ℝ)
        (w M M' : ℕ → ℝ) (n : ℕ) (ε a : ℝ) (hf : ℕ → ℝ),
        (∀ m, Measurable (L m)) → (∀ m, Measurable (N m)) →
        (∀ m ω, N m ω = G m ω + θ m) →
        (∀ j, j ≤ n → |(∑ m ∈ Finset.range j, θ m) - j| ≤ C) →
        (∀ m, 0 < w m) →
        (∀ j, j ≤ n → ∑ m ∈ Finset.range j, w m ≤ 2) →
        (∀ j, 0 ≤ M j) →
        
        (∀ j : ℕ, a < (j : ℝ) → j ≤ n →
          (3 + B) * a + B * j + j + 20 * Real.log j ≤ M j) →
        (∀ m, m < n → M m + M (m + 1) + w m ≤ M' m) →
        0 ≤ ε → ε ≤ 1 / 2 →
        
        IsWindowComparison P Q (fun m => L (m + ⌊a⌋₊)) (fun m => N (m + ⌊a⌋₊))
          (fun m => w (m + ⌊a⌋₊)) (fun m => M' (m + ⌊a⌋₊)) (n - ⌊a⌋₊) ε →
        max 1 R ≤ a → 4 ≤ n →
        4 * Real.log n ^ 20 ≤ (n : ℝ) → 4 * Real.log n ^ 8 ≤ (n : ℝ) * vmin →
        (∀ j, 1 ≤ j → j ≤ n → |hf j| ≤ 10 * Real.log j) →
          (P (barrierEvent L n (fun j => -a - B * j) (fun j => a + j + hf j))).toReal
            ≤ 2 * result1Const vmin vmax
                * (Real.sqrt 2 * (15 + B + 2 * C + 10 * Real.log 2))
              * min 1 (a / Real.sqrt n) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hRC : (1 : ℝ) ≤ result1Const vmin vmax := one_le_result1Const vmin vmax
  have h2s : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hKpos : (15 : ℝ) ≤ 15 + B + 2 * C + 10 * Real.log 2 := by linarith
  intro P hP L N w M M' n ε a hf hL hN hNG hθ hw hwsum hM0 hMup hMM hε0 hε hcmp ha hn4 hbig
    hbig2 hhf
  have ha1 : (1 : ℝ) ≤ a := le_trans (le_max_left _ _) ha
  have haT : R ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hn1 : 1 ≤ n := by omega
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn4' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hsn : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hmin0 : (0 : ℝ) ≤ min 1 (a / Real.sqrt n) := le_min zero_le_one (by positivity)
  have hprob : (P (barrierEvent L n (fun j => -a - B * j)
      (fun j => a + j + hf j))).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono (by norm_num) prob_le_one
  have hSK : (1 : ℝ) ≤ Real.sqrt 2 * (15 + B + 2 * C + 10 * Real.log 2) := by
    nlinarith [h2s, hKpos]
  have hAge : (1 : ℝ) ≤ 2 * result1Const vmin vmax
      * (Real.sqrt 2 * (15 + B + 2 * C + 10 * Real.log 2)) := by
    nlinarith [hRC, hSK]
  rcases le_or_gt (Real.sqrt n) a with htriv | hsmall
  · 
    have h1 : min 1 (a / Real.sqrt n) = 1 :=
      min_eq_left (by rw [le_div_iff₀ hsn]; linarith)
    rw [h1, mul_one]
    linarith [hprob, hAge]
  · 
    set k := ⌊a⌋₊ with hkdef
    have hk1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast ha1)
    have hka : ((⌊a⌋₊ : ℕ) : ℝ) ≤ a := Nat.floor_le ha0
    have hak : a < ((⌊a⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one a
    have hsq : (2 : ℝ) ≤ Real.sqrt n := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) by linarith), Real.sqrt_nonneg (n : ℝ)]
    have hkn2 : 2 * ⌊a⌋₊ ≤ n := by
      have hr : 2 * ((⌊a⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) by linarith)]
      exact_mod_cast hr
    have hkn : ⌊a⌋₊ ≤ n := by omega
    have hnk1 : 1 ≤ n - ⌊a⌋₊ := by omega
    have hklog : (0 : ℝ) ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk1)
    have hiR0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    
    have hLs : ∀ m, Measurable (L (m + k)) := fun m => hL _
    have hNs : ∀ m, Measurable (N (m + k)) := fun m => hN _
    have hws : ∀ m, 0 < w (m + k) := fun m => hw _
    have hwsums := sum_shift_le (fun m => (hw m).le) hkn hwsum
    have hM0s : ∀ j, 0 ≤ M (k + j) := fun j => hM0 _
    have hMMs : ∀ m, m < n - k →
        M (k + m) + M (k + (m + 1)) + w (m + k) ≤ M' (m + k) := by
      intro m hm
      have h := hMM (k + m) (by omega)
      rw [show m + k = k + m from Nat.add_comm m k]
      exact h
    
    have hMs : ∀ i, 1 ≤ i → i ≤ n - k →
        -M (k + i) ≤ (-a - B * ((k + i : ℕ) : ℝ)) - (a + (k : ℝ) + hf k) ∧
          (a + ((k + i : ℕ) : ℝ) + hf (k + i)) - (-a - B * (k : ℝ)) ≤ M (k + i) := by
      intro i hi1 hin
      have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
      have hki : a < ((k + i : ℕ) : ℝ) := by push_cast; linarith [hak]
      have hkin : k + i ≤ n := by omega
      have henv := hMup (k + i) hki hkin
      have hlogki : Real.log k ≤ Real.log ((k + i : ℕ) : ℝ) := by
        refine Real.log_le_log (by exact_mod_cast hk1) ?_
        push_cast
        linarith
      have hlogki0 : (0 : ℝ) ≤ Real.log ((k + i : ℕ) : ℝ) := le_trans hklog hlogki
      have habs1 := abs_le.1 (hhf k hk1 hkn)
      have habs2 := abs_le.1 (hhf (k + i) (by omega) hkin)
      have hBa : (0 : ℝ) ≤ B * a := mul_nonneg hB.le ha0
      have hBi : (0 : ℝ) ≤ B * (i : ℝ) := mul_nonneg hB.le (Nat.cast_nonneg i)
      push_cast at henv habs2 hlogki hlogki0 ⊢
      rw [show (3 + B) * a = 3 * a + B * a from by ring,
        show B * ((k : ℝ) + (i : ℝ)) = B * (k : ℝ) + B * (i : ℝ) from by ring] at henv
      exact ⟨by linarith [habs1.2, hlogki], by linarith [habs2.2]⟩
    
    have h4 := measure_barrierEvent_le (X := fun m => L (m + k)) (N := fun m => N (m + k))
      (w := fun m => w (m + k)) (M := fun j => M (k + j)) (M' := fun m => M' (m + k))
      (n := n - k)
      (u := fun i => (-a - B * ((k + i : ℕ) : ℝ)) - (a + (k : ℝ) + hf k))
      (v := fun i => (a + ((k + i : ℕ) : ℝ) + hf (k + i)) - (-a - B * (k : ℝ)))
      hLs hNs hws hwsums hM0s hMs hε0 hMMs hcmp
    
    have hP1 : (P (barrierEvent L n (fun j => -a - B * j) (fun j => a + j + hf j))).toReal
        ≤ (P (barrierEvent (fun m => L (m + k)) (n - k)
              (fun i => (-a - B * ((k + i : ℕ) : ℝ)) - (a + (k : ℝ) + hf k))
              (fun i => (a + ((k + i : ℕ) : ℝ) + hf (k + i))
                - (-a - B * (k : ℝ))))).toReal :=
      ENNReal.toReal_mono (measure_ne_top P _)
        (measure_mono (barrierEvent_subset_suffix (X := L) (n := n) (k := k)
          (u := fun j => -a - B * (j : ℝ)) (v := fun j => a + (j : ℝ) + hf j) hk1 hkn))
    
    have hNGs : ∀ m ω, N (m + k) ω = G (m + k) ω + θ (m + k) := fun m ω => hNG _ _
    have hshift := barrierEvent_recentre (N := fun m => N (m + k)) (G := fun m => G (m + k))
      (θ := fun m => θ (m + k)) (C := 2 * C) (n := n - k) hNGs (drift_shift_le hkn hθ)
      (u := fun i => ((-a - B * ((k + i : ℕ) : ℝ)) - (a + (k : ℝ) + hf k)) - 2)
      (v := fun i => ((a + ((k + i : ℕ) : ℝ) + hf (k + i)) - (-a - B * (k : ℝ))) + 2)
    
    have hstep2 : barrierEvent (fun m => G (m + k)) (n - k)
          (fun i => (((-a - B * ((k + i : ℕ) : ℝ)) - (a + (k : ℝ) + hf k)) - 2)
            - i - 2 * C)
          (fun i => (((a + ((k + i : ℕ) : ℝ) + hf (k + i)) - (-a - B * (k : ℝ))) + 2)
            - i + 2 * C)
        ⊆ {ω | ∀ i, 1 ≤ i → i ≤ n - k → walk (fun m => G (m + k)) i ω
            ≤ (2 * a + (1 + B) * (k : ℝ) + 10 * Real.log k + 10 * Real.log 2 + 2 + 2 * C)
              + 10 * Real.log i} := by
      intro ω hω i hi1 hin
      have hb := Set.mem_Icc.1 (hω i hi1 hin)
      have habs2 := abs_le.1 (hhf (k + i) (by omega) (by omega))
      have hlog := log_natCast_add_le hk1 hi1
      push_cast at hb habs2
      linarith [hb.2, habs2.2, hlog]
    
    have hlogn0 : (0 : ℝ) ≤ Real.log ((n - k : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hnk1)
    have hlognk : Real.log ((n - k : ℕ) : ℝ) ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast hnk1) (by exact_mod_cast Nat.sub_le n k)
    have hnkR : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by
      have h : n ≤ 2 * (n - k) := by omega
      exact_mod_cast h
    have hbig' : 2 * Real.log ((n - k : ℕ) : ℝ) ^ 20 ≤ ((n - k : ℕ) : ℝ) := by
      have hp : Real.log ((n - k : ℕ) : ℝ) ^ 20 ≤ Real.log n ^ 20 := by gcongr
      linarith
    have hbig2' : 2 * Real.log ((n - k : ℕ) : ℝ) ^ 8 ≤ ((n - k : ℕ) : ℝ) * vmin := by
      have hp : Real.log ((n - k : ℕ) : ℝ) ^ 8 ≤ Real.log n ^ 8 := by gcongr
      nlinarith only [hp, hbig2, hvmin, hnkR]
    have hlogk_le : Real.log k ≤ a := by
      have h1 : Real.log (k : ℝ) ≤ (k : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by exact_mod_cast hk1)
      linarith [hka]
    have haT' : R
        ≤ 2 * a + (1 + B) * (k : ℝ) + 10 * Real.log k + 10 * Real.log 2 + 2 + 2 * C := by
      nlinarith only [haT, ha0, hklog, hlog2.le, hiR0, hC,
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + B) hiR0]
    have hr1 := (hGw.shift k).measure_forall_le_le ⟨hvmin, fun i => hvlo (i + k),
      fun i => hvhi (i + k)⟩ (le_trans hR haT') hnk1 hbig' hbig2'
      (hf := fun i => 10 * Real.log i) (fun j _ _ => le_rfl)
    
    have hQsub : (Q (barrierEvent (fun m => N (m + k)) (n - k)
          (fun i => ((-a - B * ((k + i : ℕ) : ℝ)) - (a + (k : ℝ) + hf k)) - 2)
          (fun i => ((a + ((k + i : ℕ) : ℝ) + hf (k + i))
            - (-a - B * (k : ℝ))) + 2))).toReal
        ≤ (Q {ω | ∀ i, 1 ≤ i → i ≤ n - k → walk (fun m => G (m + k)) i ω
            ≤ (2 * a + (1 + B) * (k : ℝ) + 10 * Real.log k + 10 * Real.log 2 + 2 + 2 * C)
              + 10 * Real.log i}).toReal :=
      ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono (le_trans hshift hstep2))
    have hQ1 := le_trans hQsub hr1
    
    have hKa : 2 * a + (1 + B) * (k : ℝ) + 10 * Real.log k + 10 * Real.log 2 + 2 + 2 * C
        ≤ (15 + B + 2 * C + 10 * Real.log 2) * a := by
      nlinarith only [hka, hlogk_le, ha1, hC, hB.le, hlog2.le, mul_nonneg hB.le ha0]
    have hsk : (0 : ℝ) < Real.sqrt ((n - k : ℕ) : ℝ) :=
      Real.sqrt_pos.2 (by exact_mod_cast hnk1)
    have hmono : min 1 ((2 * a + (1 + B) * (k : ℝ) + 10 * Real.log k + 10 * Real.log 2
          + 2 + 2 * C) / Real.sqrt ((n - k : ℕ) : ℝ))
        ≤ min 1 ((15 + B + 2 * C + 10 * Real.log 2) * a
            / Real.sqrt ((n - k : ℕ) : ℝ)) := min_le_min le_rfl (by gcongr)
    have hresc := min_one_div_sqrt_suffix_le (a := a) (K := 15 + B + 2 * C + 10 * Real.log 2)
      (n := n) (m := n - k) (by linarith) ha0 hn1 hnk1 (by omega)
    have hRC0 : (0 : ℝ) < result1Const vmin vmax := by linarith
    have hbase : (0 : ℝ) ≤ result1Const vmin vmax
        * (Real.sqrt 2 * (15 + B + 2 * C + 10 * Real.log 2) * min 1 (a / Real.sqrt n)) := by
      refine mul_nonneg hRC0.le (mul_nonneg ?_ hmin0)
      nlinarith only [hKpos, Real.sqrt_nonneg 2, h2s]
    have hchain : (P (barrierEvent L n (fun j => -a - B * j)
          (fun j => a + j + hf j))).toReal
        ≤ (1 + ε) * (result1Const vmin vmax
            * (Real.sqrt 2 * (15 + B + 2 * C + 10 * Real.log 2)
              * min 1 (a / Real.sqrt n))) := by
      refine le_trans hP1 (le_trans h4 ?_)
      refine mul_le_mul_of_nonneg_left ?_ (by linarith : (0 : ℝ) ≤ 1 + ε)
      exact le_trans hQ1 (mul_le_mul_of_nonneg_left (le_trans hmono hresc) hRC0.le)
    refine le_trans hchain ?_
    have hfin : (1 + ε) * (result1Const vmin vmax
          * (Real.sqrt 2 * (15 + B + 2 * C + 10 * Real.log 2) * min 1 (a / Real.sqrt n)))
        ≤ 2 * (result1Const vmin vmax
          * (Real.sqrt 2 * (15 + B + 2 * C + 10 * Real.log 2) * min 1 (a / Real.sqrt n))) := by
      nlinarith only [mul_nonneg (show (0 : ℝ) ≤ 1 - ε by linarith) hbase]
    refine le_trans hfin (le_of_eq ?_)
    ring

theorem proposition5_upper {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {G : ℕ → Ω' → ℝ} {v : ℕ → ℝ≥0} (hGw : IsGaussianWalk G v Q)
    {vmin vmax : ℝ} (hvmin : 0 < vmin)
    (hvlo : ∀ i, vmin ≤ (v i : ℝ)) (hvhi : ∀ i, (v i : ℝ) ≤ vmax)
    {θ : ℕ → ℝ} {C B : ℝ} (hC : 0 ≤ C) (hB : 0 < B) :
      ∀ (P : Measure Ω) (_ : IsProbabilityMeasure P) (L : ℕ → Ω → ℝ) (N : ℕ → Ω' → ℝ)
        (w M M' : ℕ → ℝ) (n : ℕ) (ε a : ℝ) (hf : ℕ → ℝ),
        (∀ m, Measurable (L m)) → (∀ m, Measurable (N m)) →
        (∀ m ω, N m ω = G m ω + θ m) →
        (∀ j, j ≤ n → |(∑ m ∈ Finset.range j, θ m) - j| ≤ C) →
        (∀ m, 0 < w m) →
        (∀ j, j ≤ n → ∑ m ∈ Finset.range j, w m ≤ 2) →
        (∀ j, 0 ≤ M j) →
        
        (∀ j : ℕ, a < (j : ℝ) → j ≤ n →
          (3 + B) * a + B * j + j + 20 * Real.log j ≤ M j) →
        (∀ m, m < n → M m + M (m + 1) + w m ≤ M' m) →
        0 ≤ ε → ε ≤ 1 / 2 →
        
        IsWindowComparison P Q (fun m => L (m + ⌊a⌋₊)) (fun m => N (m + ⌊a⌋₊))
          (fun m => w (m + ⌊a⌋₊)) (fun m => M' (m + ⌊a⌋₊)) (n - ⌊a⌋₊) ε →
        max 1 (result1Threshold vmin vmax) ≤ a → 4 ≤ n →
        4 * Real.log n ^ 20 ≤ (n : ℝ) → 4 * Real.log n ^ 8 ≤ (n : ℝ) * vmin →
        (∀ j, 1 ≤ j → j ≤ n → |hf j| ≤ 10 * Real.log j) →
          (P (barrierEvent L n (fun j => -a - B * j) (fun j => a + j + hf j))).toReal
            ≤ 2 * result1Const vmin vmax
                * (Real.sqrt 2 * (15 + B + 2 * C + 10 * Real.log 2))
              * min 1 (a / Real.sqrt n) :=
  proposition5_upper_of_threshold hGw hvmin hvlo hvhi hC hB (thousand_le_result1Threshold vmin vmax)

end RMF
end HarperUnit55

/- Source: RMF.EulerProduct.RademacherTiltedMoments -/
section HarperUnit56
open MeasureTheory ProbabilityTheory

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℂ} {μ : Measure Ω}

lemma integrable_of_ae_bound_tilted_rademacherLaw {a : ℂ} (ha : ‖a‖ < 1) {g : ℂ → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ z : ℂ, ‖z‖ = 1 → |g z| ≤ C) :
    Integrable g (rademacherLaw.tilted fun z => 2 * localLogAdd a z) := by
  have hprob := isProbabilityMeasure_tilted_localLogAdd ha
  have hcirc : ∀ᵐ z ∂(rademacherLaw.tilted fun z => 2 * localLogAdd a z), ‖z‖ = 1 :=
    (tilted_absolutelyContinuous rademacherLaw _) norm_eq_one_rademacherLaw
  refine (memLp_top_of_bound hg.aestronglyMeasurable C ?_).integrable le_top
  filter_upwards [hcirc] with z hz
  rw [Real.norm_eq_abs]
  exact hC z hz

lemma integrable_localLogAdd_tilted {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1 / 5) :
    Integrable (localLogAdd w) (rademacherLaw.tilted fun z => 2 * localLogAdd a z) :=
  integrable_of_ae_bound_tilted_rademacherLaw ha (measurable_localLogAdd w)
    fun _ hz => abs_localLogAdd_le_of_norm_le hz hw

lemma integrable_localLogAdd_sq_tilted {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1 / 5) :
    Integrable (fun z => localLogAdd w z ^ 2)
      (rademacherLaw.tilted fun z => 2 * localLogAdd a z) :=
  integrable_of_ae_bound_tilted_rademacherLaw ha ((measurable_localLogAdd w).pow_const 2)
    (C := (11 / 5 * ‖w‖) ^ 2) fun _ hz => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_localLogAdd_le_of_norm_le hz hw) 2

lemma measurable_abs_cube_localLogAdd (w : ℂ) :
    Measurable fun z : ℂ => |localLogAdd w z| ^ 3 := by
  simp only [← Real.norm_eq_abs]
  exact (measurable_localLogAdd w).norm.pow_const 3

lemma integrable_abs_cube_localLogAdd_tilted {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1 / 5) :
    Integrable (fun z => |localLogAdd w z| ^ 3)
      (rademacherLaw.tilted fun z => 2 * localLogAdd a z) :=
  integrable_of_ae_bound_tilted_rademacherLaw ha
    (measurable_abs_cube_localLogAdd w) (C := (11 / 5 * ‖w‖) ^ 3) fun _ hz => by
      rw [abs_pow, abs_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_localLogAdd_le_of_norm_le hz hw) 3

theorem integral_comp_tiltedMeasure_rademacher (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {g : ℂ → ℝ} (hg : Measurable g) :
    ∫ ω, g (X (p : ℕ) ω) ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ)
      = ∫ z, g z ∂(rademacherLaw.tilted fun z => 2 * localLogAdd (((p : ℕ) : ℂ) ^ (-s)) z) := by
  rw [← integral_map (hX.measurable (p : ℕ) p.2).aemeasurable hg.aestronglyMeasurable,
    map_tiltedMeasure_rademacher hX y hs hp]
  rfl

theorem integrable_comp_tiltedMeasure_rademacher (hX : IsRademacherPrimeValues X μ) (y : ℕ)
    {s : ℂ} (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {g : ℂ → ℝ}
    (hg : Integrable g
      (rademacherLaw.tilted fun z => 2 * localLogAdd (((p : ℕ) : ℂ) ^ (-s)) z)) :
    Integrable (fun ω => g (X (p : ℕ) ω))
      (tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ) := by
  refine Integrable.comp_aemeasurable ?_ (hX.measurable (p : ℕ) p.2).aemeasurable
  rw [map_tiltedMeasure_rademacher hX y hs hp]
  exact hg

theorem integrable_localLogAdd_tiltedMeasure (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : ℂ} (hw : ‖w‖ ≤ 1 / 5) :
    Integrable (fun ω => localLogAdd w (X (p : ℕ) ω))
      (tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ) :=
  integrable_comp_tiltedMeasure_rademacher hX y hs hp
    (integrable_localLogAdd_tilted (norm_prime_cpow_neg_lt_one p.2 hs) hw)

theorem integrable_localLogAdd_sq_tiltedMeasure (hX : IsRademacherPrimeValues X μ) (y : ℕ)
    {s : ℂ} (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 5) :
    Integrable (fun ω => localLogAdd w (X (p : ℕ) ω) ^ 2)
      (tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ) :=
  integrable_comp_tiltedMeasure_rademacher hX y hs hp (g := fun z => localLogAdd w z ^ 2)
    (integrable_localLogAdd_sq_tilted (norm_prime_cpow_neg_lt_one p.2 hs) hw)

theorem integrable_abs_cube_localLogAdd_tiltedMeasure (hX : IsRademacherPrimeValues X μ) (y : ℕ)
    {s : ℂ} (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 5) :
    Integrable (fun ω => |localLogAdd w (X (p : ℕ) ω)| ^ 3)
      (tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ) :=
  integrable_comp_tiltedMeasure_rademacher hX y hs hp (g := fun z => |localLogAdd w z| ^ 3)
    (integrable_abs_cube_localLogAdd_tilted (norm_prime_cpow_neg_lt_one p.2 hs) hw)

theorem abs_integral_localLogAdd_tiltedMeasure_sub_le (hX : IsRademacherPrimeValues X μ) (y : ℕ)
    {s : ℂ} (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 5) :
    |(∫ ω, localLogAdd w (X (p : ℕ) ω)
          ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ))
        - (2 * (((p : ℕ) : ℂ) ^ (-s)).re * w.re - (w ^ 2).re / 2)|
      ≤ 36 * ‖w‖ ^ 3 + 2 * ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 3 * ‖w‖ := by
  rw [integral_comp_tiltedMeasure_rademacher hX y hs hp (measurable_localLogAdd w)]
  exact abs_integral_localLogAdd_tilted_sub_le (norm_prime_cpow_neg_lt_one p.2 hs) hw

theorem abs_integral_localLogAdd_sq_tiltedMeasure_sub_le (hX : IsRademacherPrimeValues X μ)
    (y : ℕ) {s : ℂ} (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 5) :
    |(∫ ω, localLogAdd w (X (p : ℕ) ω) ^ 2
          ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ)) - w.re ^ 2|
      ≤ 22 * ‖w‖ ^ 3 := by
  rw [integral_comp_tiltedMeasure_rademacher hX y hs hp
    ((measurable_localLogAdd w).pow_const 2)]
  exact abs_integral_localLogAdd_sq_tilted_sub_le (norm_prime_cpow_neg_lt_one p.2 hs) hw

theorem integral_abs_localLogAdd_cube_tiltedMeasure_le (hX : IsRademacherPrimeValues X μ) (y : ℕ)
    {s : ℂ} (hs : 0 < s.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 5) :
    (∫ ω, |localLogAdd w (X (p : ℕ) ω)| ^ 3
        ∂(tiltedMeasure (fun ω => squarefreeExtension fun p => X p ω) y s μ))
      ≤ (11 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by
  rw [integral_comp_tiltedMeasure_rademacher hX y hs hp (measurable_abs_cube_localLogAdd w)]
  exact integral_abs_localLogAdd_cube_tilted_le (norm_prime_cpow_neg_lt_one p.2 hs) hw

end RMF
end HarperUnit56

/- Source: RMF.EulerProduct.RademacherTwoPointTilt -/
section HarperUnit57
open Finset MeasureTheory ProbabilityTheory

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def localTiltAdd₂ (s₁ s₂ : ℂ) (p : Nat.Primes) (z : ℂ) : ℝ :=
  localTiltAdd s₁ p z + localTiltAdd s₂ p z

lemma localTiltAdd₂_apply (s₁ s₂ : ℂ) (p : Nat.Primes) (z : ℂ) :
    localTiltAdd₂ s₁ s₂ p z = localTiltAdd s₁ p z + localTiltAdd s₂ p z := rfl

lemma measurable_localTiltAdd₂ (s₁ s₂ : ℂ) (p : Nat.Primes) :
    Measurable (localTiltAdd₂ s₁ s₂ p) :=
  (measurable_localTiltAdd s₁ p).add (measurable_localTiltAdd s₂ p)

lemma integrable_exp_localTiltAdd₂ {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsRademacherPrimeValues X μ) (p : Nat.Primes) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re)
    (hs₂ : 0 < s₂.re) :
    Integrable (fun ω => Real.exp (localTiltAdd₂ s₁ s₂ p (X (p : ℕ) ω))) μ := by
  have hprob := hX.isProbabilityMeasure
  have hw₁ : ‖((p : ℕ) : ℂ) ^ (-s₁)‖ < 1 := norm_prime_cpow_neg_lt_one p.2 hs₁
  have hw₂ : ‖((p : ℕ) : ℂ) ^ (-s₂)‖ < 1 := norm_prime_cpow_neg_lt_one p.2 hs₂
  have hae : ∀ᵐ ω ∂μ, ‖X (p : ℕ) ω‖ = 1 := by
    refine ((hX.hasLaw (p : ℕ) p.2).ae_iff ?_).2 norm_eq_one_rademacherLaw
    exact measurableSet_setOf.1 (measurableSet_eq_fun measurable_norm measurable_const)
  refine (memLp_top_of_bound
    (((measurable_localTiltAdd₂ s₁ s₂ p).comp
      (hX.measurable (p : ℕ) p.2)).exp.aestronglyMeasurable)
    ((1 + ‖((p : ℕ) : ℂ) ^ (-s₁)‖) ^ 2 * (1 + ‖((p : ℕ) : ℂ) ^ (-s₂)‖) ^ 2) ?_).integrable le_top
  filter_upwards [hae] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), Function.comp_apply,
    localTiltAdd₂_apply, Real.exp_add]
  exact mul_le_mul (exp_two_localLogAdd_le hω hw₁) (exp_two_localLogAdd_le hω hw₂)
    (Real.exp_nonneg _) (by positivity)

lemma tiltExponent₂_ae_eq_sum_rademacher {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re)
    (hs₂ : 0 < s₂.re) :
    tiltExponent₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂
      =ᵐ[μ] fun ω => ∑ p ∈ primesBelowSub y, localTiltAdd₂ s₁ s₂ p (X (p : ℕ) ω) := by
  filter_upwards [tiltExponent_ae_eq_sum_rademacher hX y hs₁,
    tiltExponent_ae_eq_sum_rademacher hX y hs₂] with ω h1 h2
  rw [tiltExponent₂, h1, h2,
    ← sum_primesBelowSub y (fun p => 2 * localLogAdd ((p : ℂ) ^ (-s₁)) (X p ω)),
    ← sum_primesBelowSub y (fun p => 2 * localLogAdd ((p : ℂ) ^ (-s₂)) (X p ω)),
    ← Finset.sum_add_distrib]
  rfl

lemma tiltedMeasure₂_eq_tilted_finsetSum_rademacher {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re)
    (hs₂ : 0 < s₂.re) :
    tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ
      = μ.tilted fun ω => ∑ p ∈ primesBelowSub y, localTiltAdd₂ s₁ s₂ p (X (p : ℕ) ω) :=
  tilted_congr (tiltExponent₂_ae_eq_sum_rademacher hX y hs₁ hs₂)

theorem iIndepFun_tiltedMeasure₂_rademacher {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re)
    (hs₂ : 0 < s₂.re) :
    iIndepFun (fun p : Nat.Primes => X (p : ℕ))
      (tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ) := by
  rw [tiltedMeasure₂_eq_tilted_finsetSum_rademacher hX y hs₁ hs₂]
  exact iIndepFun_tilted_finsetSum (𝓧 := fun _ : Nat.Primes => ℂ)
    (X := fun p : Nat.Primes => X (p : ℕ)) (g := localTiltAdd₂ s₁ s₂)
    hX.iIndep (fun p => hX.measurable (p : ℕ) p.2) (measurable_localTiltAdd₂ s₁ s₂)
    (fun p _ => integrable_exp_localTiltAdd₂ hX p hs₁ hs₂)

lemma integrable_exp_tiltExponent₂_rademacher {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re)
    (hs₂ : 0 < s₂.re) :
    Integrable (fun ω =>
      Real.exp (tiltExponent₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ ω)) μ := by
  have hprob := hX.isProbabilityMeasure
  have hrmf : IsRademacherRMF (fun ω => squarefreeExtension fun p => X p ω) μ := hX.isRademacherRMF
  have hae : ∀ᵐ ω ∂μ, ∀ p ∈ primesBelowSub y, ‖X (p : ℕ) ω‖ = 1 := by
    refine (Filter.eventually_all_finset _).2 fun p _ => ?_
    refine ((hX.hasLaw (p : ℕ) p.2).ae_iff ?_).2 norm_eq_one_rademacherLaw
    exact measurableSet_setOf.1 (measurableSet_eq_fun measurable_norm measurable_const)
  have hm : AEStronglyMeasurable (fun ω =>
      Real.exp (tiltExponent₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ ω)) μ :=
    (((hrmf.aemeasurable_logNormEuler y hs₁).const_mul 2).add
      ((hrmf.aemeasurable_logNormEuler y hs₂).const_mul 2)).exp.aestronglyMeasurable
  refine (memLp_top_of_bound hm (∏ p ∈ primesBelowSub y,
    (1 + ‖((p : ℕ) : ℂ) ^ (-s₁)‖) ^ 2 * (1 + ‖((p : ℕ) : ℂ) ^ (-s₂)‖) ^ 2) ?_).integrable le_top
  filter_upwards [tiltExponent₂_ae_eq_sum_rademacher hX y hs₁ hs₂, hae] with ω hω hn
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), hω, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun p _ => (Real.exp_pos _).le) fun p hp => ?_
  rw [localTiltAdd₂_apply, Real.exp_add]
  exact mul_le_mul (exp_two_localLogAdd_le (hn p hp) (norm_prime_cpow_neg_lt_one p.2 hs₁))
    (exp_two_localLogAdd_le (hn p hp) (norm_prime_cpow_neg_lt_one p.2 hs₂))
    (Real.exp_nonneg _) (by positivity)

theorem isProbabilityMeasure_tiltedMeasure₂_rademacher {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re)
    (hs₂ : 0 < s₂.re) :
    IsProbabilityMeasure
      (tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ) := by
  have hprob := hX.isProbabilityMeasure
  exact isProbabilityMeasure_tilted (integrable_exp_tiltExponent₂_rademacher hX y hs₁ hs₂)

theorem iIndepFun_localLogAdd_tiltedMeasure₂_rademacher {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re)
    (hs₂ : 0 < s₂.re) (w : Nat.Primes → ℂ) :
    iIndepFun (fun (p : Nat.Primes) (ω : Ω) => localLogAdd (w p) (X (p : ℕ) ω))
      (tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ) :=
  (iIndepFun_tiltedMeasure₂_rademacher hX y hs₁ hs₂).comp (fun p => localLogAdd (w p))
    (fun p => measurable_localLogAdd (w p))

theorem map_tiltedMeasure₂_rademacher {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re)
    {p : Nat.Primes} (hp : p ∈ primesBelowSub y) :
    (tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ).map (X (p : ℕ))
      = rademacherLaw.tilted (localTiltAdd₂ s₁ s₂ p) := by
  rw [tiltedMeasure₂_eq_tilted_finsetSum_rademacher hX y hs₁ hs₂,
    map_tilted_finsetSum_of_mem (𝓧 := fun _ : Nat.Primes => ℂ)
      (X := fun q : Nat.Primes => X (q : ℕ)) (g := localTiltAdd₂ s₁ s₂)
      hX.iIndep (fun q => hX.measurable (q : ℕ) q.2) (measurable_localTiltAdd₂ s₁ s₂)
      (fun q _ => integrable_exp_localTiltAdd₂ hX q hs₁ hs₂) hp,
    (hX.hasLaw (p : ℕ) p.2).map_eq]

section IsRademacherRMF

variable {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}

lemma IsRademacherRMF.exp_tiltExponent₂_ae_eq (hf : IsRademacherRMF f μ) (y : ℕ) {s₁ s₂ : ℂ}
    (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) :
    (fun ω => Real.exp (tiltExponent₂ f y s₁ s₂ ω))
      =ᵐ[μ] fun ω => ‖randomEulerProduct f y s₁ ω‖ ^ 2 * ‖randomEulerProduct f y s₂ ω‖ ^ 2 := by
  filter_upwards [hf.exp_tiltExponent_ae_eq y hs₁, hf.exp_tiltExponent_ae_eq y hs₂]
    with ω h1 h2
  rw [tiltExponent₂, Real.exp_add, h1, h2]

theorem IsRademacherRMF.integral_tiltedMeasure₂ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hf : IsRademacherRMF f μ) (y : ℕ) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re)
    (hs₂ : 0 < s₂.re) (g : Ω → E) :
    (∫ ω, g ω ∂(tiltedMeasure₂ f y s₁ s₂ μ))
      = (∫ ω, ‖randomEulerProduct f y s₁ ω‖ ^ 2
              * ‖randomEulerProduct f y s₂ ω‖ ^ 2 ∂μ)⁻¹
          • ∫ ω, (‖randomEulerProduct f y s₁ ω‖ ^ 2
              * ‖randomEulerProduct f y s₂ ω‖ ^ 2) • g ω ∂μ := by
  have hZ : (∫ ω, Real.exp (tiltExponent₂ f y s₁ s₂ ω) ∂μ)
      = ∫ ω, ‖randomEulerProduct f y s₁ ω‖ ^ 2
          * ‖randomEulerProduct f y s₂ ω‖ ^ 2 ∂μ :=
    integral_congr_ae (hf.exp_tiltExponent₂_ae_eq y hs₁ hs₂)
  rw [tiltedMeasure₂, integral_tilted, hZ, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [hf.exp_tiltExponent₂_ae_eq y hs₁ hs₂] with ω hω
  rw [hω, div_eq_inv_mul, mul_smul]

theorem IsRademacherRMF.integral_tiltedMeasure₂_real (hf : IsRademacherRMF f μ) (y : ℕ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) (g : Ω → ℝ) :
    (∫ ω, g ω ∂(tiltedMeasure₂ f y s₁ s₂ μ))
      = (∫ ω, ‖randomEulerProduct f y s₁ ω‖ ^ 2
              * ‖randomEulerProduct f y s₂ ω‖ ^ 2 * g ω ∂μ)
          / ∫ ω, ‖randomEulerProduct f y s₁ ω‖ ^ 2
              * ‖randomEulerProduct f y s₂ ω‖ ^ 2 ∂μ := by
  rw [hf.integral_tiltedMeasure₂ y hs₁ hs₂ g, smul_eq_mul, inv_mul_eq_div]
  simp only [smul_eq_mul]

theorem IsRademacherRMF.isProbabilityMeasure_tiltedMeasure₂ (hf : IsRademacherRMF f μ) (y : ℕ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) :
    IsProbabilityMeasure (tiltedMeasure₂ f y s₁ s₂ μ) := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  exact isProbabilityMeasure_tiltedMeasure₂_rademacher hX y hs₁ hs₂

end IsRademacherRMF

end RMF
end HarperUnit57

/- Source: RMF.EulerProduct.TwoPointTiltMoments -/
section HarperUnit58
open MeasureTheory

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℂ} {μ : Measure Ω}

theorem integral_comp_tiltedMeasure₂ (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s₁ s₂ : ℂ}
    (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y)
    {g : ℂ → ℝ} (hg : Measurable g) :
    ∫ ω, g (X (p : ℕ) ω)
        ∂(tiltedMeasure₂ (fun ω => compMultExtension fun p => X p ω) y s₁ s₂ μ)
      = ∫ z, g z ∂(steinhausLaw.tilted fun z =>
          2 * localLog (((p : ℕ) : ℂ) ^ (-s₁)) z + 2 * localLog (((p : ℕ) : ℂ) ^ (-s₂)) z) := by
  rw [← integral_map (hX.measurable (p : ℕ) p.2).aemeasurable hg.aestronglyMeasurable,
    hX.map_tiltedMeasure₂ y hs₁ hs₂ hp]
  rfl

theorem abs_integral_localLog_tiltedMeasure₂_sub_le (hX : IsSteinhausPrimeValues X μ) (y : ℕ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {p : Nat.Primes}
    (hp : p ∈ primesBelowSub y)
    (hA : ‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ 1 / 5)
    {w : ℂ} (hw : ‖w‖ ≤ 1 / 5) :
    |(∫ ω, localLog w (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => compMultExtension fun p => X p ω) y s₁ s₂ μ))
        - ((w * (starRingEnd ℂ) (((p : ℕ) : ℂ) ^ (-s₁))).re
            + (w * (starRingEnd ℂ) (((p : ℕ) : ℂ) ^ (-s₂))).re)|
      ≤ 160 * ‖w‖ ^ 2 * (‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖)
          + 120 * ‖w‖ * (‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖) ^ 2 := by
  rw [integral_comp_tiltedMeasure₂ hX y hs₁ hs₂ hp (measurable_localLog w)]
  exact abs_integral_localLog_tilted_pair_sub_le hA hw

theorem abs_integral_localLog_sq_tiltedMeasure₂_sub_le (hX : IsSteinhausPrimeValues X μ) (y : ℕ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {p : Nat.Primes}
    (hp : p ∈ primesBelowSub y)
    (hA : ‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ 1 / 5)
    {w : ℂ} (hw : ‖w‖ ≤ 1 / 5) :
    |(∫ ω, localLog w (X (p : ℕ) ω) ^ 2
          ∂(tiltedMeasure₂ (fun ω => compMultExtension fun p => X p ω) y s₁ s₂ μ))
        - ‖w‖ ^ 2 / 2|
      ≤ 20 * ‖w‖ ^ 3
          + 240 * ‖w‖ ^ 2 * (‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖) := by
  rw [integral_comp_tiltedMeasure₂ hX y hs₁ hs₂ hp ((measurable_localLog w).pow_const 2)]
  exact abs_integral_localLog_sq_tilted_pair_sub_le hA hw

theorem abs_integral_localLog_mul_tiltedMeasure₂_sub_le (hX : IsSteinhausPrimeValues X μ) (y : ℕ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {p : Nat.Primes}
    (hp : p ∈ primesBelowSub y)
    (hA : ‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ 1 / 5)
    {w₁ w₂ : ℂ} (h₁ : ‖w₁‖ ≤ 1 / 5) (h₂ : ‖w₂‖ ≤ 1 / 5) :
    |(∫ ω, localLog w₁ (X (p : ℕ) ω) * localLog w₂ (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => compMultExtension fun p => X p ω) y s₁ s₂ μ))
        - (w₁ * (starRingEnd ℂ) w₂).re / 2|
      ≤ 20 * (‖w₁‖ ^ 3 + ‖w₂‖ ^ 3)
          + 240 * (‖w₁‖ * ‖w₂‖)
              * (‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖) := by
  rw [integral_comp_tiltedMeasure₂ (g := fun z => localLog w₁ z * localLog w₂ z)
    hX y hs₁ hs₂ hp ((measurable_localLog w₁).mul (measurable_localLog w₂))]
  exact abs_integral_localLog_mul_tilted_pair_sub_le hA h₁ h₂

theorem integral_abs_localLog_cube_tiltedMeasure₂_le (hX : IsSteinhausPrimeValues X μ) (y : ℕ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {p : Nat.Primes}
    (hp : p ∈ primesBelowSub y)
    (hA : ‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ 1 / 5)
    {w : ℂ} (hw : ‖w‖ ≤ 1 / 5) :
    (∫ ω, |localLog w (X (p : ℕ) ω)| ^ 3
        ∂(tiltedMeasure₂ (fun ω => compMultExtension fun p => X p ω) y s₁ s₂ μ))
      ≤ (11 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by
  have hg : Measurable fun z : ℂ => |localLog w z| ^ 3 := by
    simp only [← Real.norm_eq_abs]
    exact (measurable_localLog w).norm.pow_const 3
  rw [integral_comp_tiltedMeasure₂ hX y hs₁ hs₂ hp hg]
  exact integral_abs_localLog_cube_tilted_pair_le hA hw

theorem integrable_comp_tiltedMeasure₂ (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s₁ s₂ : ℂ}
    (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y)
    {g : ℂ → ℝ} (hg : Integrable g (steinhausLaw.tilted fun z =>
      2 * localLog (((p : ℕ) : ℂ) ^ (-s₁)) z + 2 * localLog (((p : ℕ) : ℂ) ^ (-s₂)) z)) :
    Integrable (fun ω => g (X (p : ℕ) ω))
      (tiltedMeasure₂ (fun ω => compMultExtension fun p => X p ω) y s₁ s₂ μ) := by
  refine Integrable.comp_aemeasurable ?_ (hX.measurable (p : ℕ) p.2).aemeasurable
  rw [hX.map_tiltedMeasure₂ y hs₁ hs₂ hp]
  exact hg

theorem integrable_localLog_tiltedMeasure₂ (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s₁ s₂ : ℂ}
    (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {p : Nat.Primes} (hp : p ∈ primesBelowSub y)
    (hA : ‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ 1 / 5)
    {w : ℂ} (hw : ‖w‖ ≤ 1 / 5) :
    Integrable (fun ω => localLog w (X (p : ℕ) ω))
      (tiltedMeasure₂ (fun ω => compMultExtension fun p => X p ω) y s₁ s₂ μ) :=
  integrable_comp_tiltedMeasure₂ hX y hs₁ hs₂ hp (integrable_localLog_tilted_pair hA hw)

theorem abs_integral_sum_localLog_tiltedMeasure₂_sub_le (hX : IsSteinhausPrimeValues X μ)
    (y : ℕ) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {B : Finset Nat.Primes}
    (hB : B ⊆ primesBelowSub y)
    (hA : ∀ p ∈ B, ‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ 1 / 5)
    {w : Nat.Primes → ℂ} (hw : ∀ p ∈ B, ‖w p‖ ≤ 1 / 5) :
    |(∫ ω, ∑ p ∈ B, localLog (w p) (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => compMultExtension fun p => X p ω) y s₁ s₂ μ))
        - ∑ p ∈ B, ((w p * (starRingEnd ℂ) (((p : ℕ) : ℂ) ^ (-s₁))).re
            + (w p * (starRingEnd ℂ) (((p : ℕ) : ℂ) ^ (-s₂))).re)|
      ≤ ∑ p ∈ B, (160 * ‖w p‖ ^ 2 * (‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖)
          + 120 * ‖w p‖ * (‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖) ^ 2) := by
  rw [integral_finsetSum B fun p hp =>
      integrable_localLog_tiltedMeasure₂ hX y hs₁ hs₂ (hB hp) (hA p hp) (hw p hp),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  exact abs_integral_localLog_tiltedMeasure₂_sub_le hX y hs₁ hs₂ (hB hp) (hA p hp) (hw p hp)

theorem abs_sum_integral_localLog_sq_tiltedMeasure₂_sub_le (hX : IsSteinhausPrimeValues X μ)
    (y : ℕ) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {B : Finset Nat.Primes}
    (hB : B ⊆ primesBelowSub y)
    (hA : ∀ p ∈ B, ‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ 1 / 5)
    {w : Nat.Primes → ℂ} (hw : ∀ p ∈ B, ‖w p‖ ≤ 1 / 5) :
    |(∑ p ∈ B, ∫ ω, localLog (w p) (X (p : ℕ) ω) ^ 2
          ∂(tiltedMeasure₂ (fun ω => compMultExtension fun p => X p ω) y s₁ s₂ μ))
        - ∑ p ∈ B, ‖w p‖ ^ 2 / 2|
      ≤ ∑ p ∈ B, (20 * ‖w p‖ ^ 3
          + 240 * ‖w p‖ ^ 2 * (‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖)) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  exact abs_integral_localLog_sq_tiltedMeasure₂_sub_le hX y hs₁ hs₂ (hB hp) (hA p hp) (hw p hp)

end RMF
end HarperUnit58

/- Source: RMF.Probability.TiltTransfer -/
section HarperUnit59
open MeasureTheory
open scoped ENNReal NNReal

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in

lemma subset_barrierEvent_shift {X : ℕ → Ω → ℝ} {Z : Ω → ℝ} {n r : ℕ} {u v : ℕ → ℝ}
    (hrn : r ≤ n) :
    {ω | ∀ j, r ≤ j → j ≤ n → walk X j ω + Z ω ∈ Set.Icc (u j) (v j)}
      ⊆ barrierEvent (fun m => X (m + r)) (n - r)
          (fun m => u (m + r) - v r) (fun m => v (m + r) - u r) := by
  intro ω hω m hm1 hmn
  have hr : walk X r ω + Z ω ∈ Set.Icc (u r) (v r) := hω r le_rfl hrn
  have hmr : walk X (m + r) ω + Z ω ∈ Set.Icc (u (m + r)) (v (m + r)) :=
    hω (m + r) (Nat.le_add_left r m) (by omega)
  rw [Set.mem_Icc] at hr hmr ⊢
  have hshift : walk (fun i => X (i + r)) m ω = walk X (m + r) ω - walk X r ω := by
    rw [walk_shift X r m, Nat.add_comm r m]
  rw [hshift]
  exact ⟨by linarith [hmr.1, hr.2], by linarith [hmr.2, hr.1]⟩

end RMF
end HarperUnit59
