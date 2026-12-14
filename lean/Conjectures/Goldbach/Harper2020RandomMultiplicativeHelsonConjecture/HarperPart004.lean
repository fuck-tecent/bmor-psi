import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart003
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Probability.Independence.Integration

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.EulerProduct.Defs -/
section HarperUnit25
open Finset MeasureTheory ProbabilityTheory

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def localFactor (f : ℕ → ℂ) (p : ℕ) (s : ℂ) : ℂ :=
  ∑' k : ℕ, f (p ^ k) * ((p : ℂ) ^ (-s)) ^ k

noncomputable def eulerProduct (f : ℕ → ℂ) (y : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ Nat.primesBelow y, localFactor f p s

noncomputable def randomEulerProduct (f : Ω → ArithmeticFunction ℂ) (y : ℕ) (s : ℂ) (ω : Ω) :
    ℂ := eulerProduct (fun n => f ω n) y s

lemma one_lt_prime_rpow {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) : 1 < (p : ℝ) ^ σ :=
  (Real.one_lt_rpow_iff_of_pos (by exact_mod_cast hp.pos)).2
    (Or.inl ⟨by exact_mod_cast hp.one_lt, hσ⟩)

lemma norm_prime_cpow_neg_lt_one {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

lemma localFactor_compMultExtension (x : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {s : ℂ}
    (hx : ‖x p‖ < (p : ℝ) ^ s.re) :
    localFactor (fun n => compMultExtension x n) p s = (1 - x p * (p : ℂ) ^ (-s))⁻¹ := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hz : ‖x p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re,
      Real.rpow_neg hp0.le, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hp0 _)]
    exact hx
  rw [localFactor, ← tsum_geometric_of_norm_lt_one hz]
  refine tsum_congr fun k => ?_
  rw [compMultExtension_apply_prime_pow _ hp, mul_pow]

lemma localFactor_squarefreeExtension (x : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (s : ℂ) :
    localFactor (fun n => squarefreeExtension x n) p s = 1 + x p * (p : ℂ) ^ (-s) := by
  rw [localFactor, tsum_eq_sum (s := {0, 1}) fun k hk => ?_]
  · rw [Finset.sum_pair (by norm_num)]
    simp [squarefreeExtension_apply_prime _ hp]
  · have hk2 : 2 ≤ k := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      omega
    rw [squarefreeExtension_apply_prime_pow _ hp hk2, zero_mul]

lemma primesBelow_eq_empty {y : ℕ} (hy : y ≤ 2) : Nat.primesBelow y = ∅ := by
  ext p
  simp only [Nat.primesBelow, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
    iff_false, not_and]
  intro hpy hp
  exact absurd hp.two_le (by omega)

@[simp]
lemma eulerProduct_of_le_two (f : ℕ → ℂ) {y : ℕ} (hy : y ≤ 2) (s : ℂ) :
    eulerProduct f y s = 1 := by
  rw [eulerProduct, primesBelow_eq_empty hy, Finset.prod_empty]

lemma eulerProduct_compMultExtension (x : ℕ → ℂ) (y : ℕ) {s : ℂ}
    (hx : ∀ p ∈ Nat.primesBelow y, ‖x p‖ < (p : ℝ) ^ s.re) :
    eulerProduct (fun n => compMultExtension x n) y s
      = ∏ p ∈ Nat.primesBelow y, (1 - x p * (p : ℂ) ^ (-s))⁻¹ :=
  Finset.prod_congr rfl fun p hp =>
    localFactor_compMultExtension x (Nat.prime_of_mem_primesBelow hp) (hx p hp)

lemma eulerProduct_squarefreeExtension (x : ℕ → ℂ) (y : ℕ) (s : ℂ) :
    eulerProduct (fun n => squarefreeExtension x n) y s
      = ∏ p ∈ Nat.primesBelow y, (1 + x p * (p : ℂ) ^ (-s)) :=
  Finset.prod_congr rfl fun _p hp =>
    localFactor_squarefreeExtension x (Nat.prime_of_mem_primesBelow hp) s

lemma ae_forall_norm_le_one {X : ℕ → Ω → ℂ} {ν : Measure ℂ} {μ : Measure Ω}
    (hX : IsIIDPrimeValues X ν μ) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (y : ℕ) :
    ∀ᵐ ω ∂μ, ∀ p ∈ Nat.primesBelow y, ‖X p ω‖ ≤ 1 := by
  refine (Filter.eventually_all_finset _).2 fun p hp => ?_
  have hmeasP : Measurable fun z : ℂ => ‖z‖ ≤ 1 :=
    measurableSet_setOf.1 (measurableSet_le measurable_norm measurable_const)
  exact ((hX.hasLaw p (Nat.prime_of_mem_primesBelow hp)).ae_iff hmeasP).2 hν

omit [MeasurableSpace Ω] in

lemma randomEulerProduct_compMult_eq {X : ℕ → Ω → ℂ} {y : ℕ} {s : ℂ} (hs : 0 < s.re) {ω : Ω}
    (hω : ∀ p ∈ Nat.primesBelow y, ‖X p ω‖ ≤ 1) :
    randomEulerProduct (fun ω => compMultExtension fun p => X p ω) y s ω
      = ∏ p ∈ Nat.primesBelow y, (1 - X p ω * (p : ℂ) ^ (-s))⁻¹ :=
  eulerProduct_compMultExtension _ y fun p hp =>
    lt_of_le_of_lt (hω p hp) (one_lt_prime_rpow (Nat.prime_of_mem_primesBelow hp) hs)

theorem IsSteinhausRMF.randomEulerProduct_eq {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsSteinhausRMF f μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ∀ᵐ ω ∂μ, randomEulerProduct f y s ω
      = ∏ p ∈ Nat.primesBelow y, (1 - f ω p * (p : ℂ) ^ (-s))⁻¹ := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  filter_upwards [ae_forall_norm_le_one hX norm_le_one_steinhausLaw y] with ω hω
  rw [randomEulerProduct_compMult_eq hs hω]
  exact Finset.prod_congr rfl fun p hp => by
    rw [compMultExtension_apply_prime _ (Nat.prime_of_mem_primesBelow hp)]

theorem IsRademacherRMF.randomEulerProduct_eq {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsRademacherRMF f μ) (y : ℕ) (s : ℂ) (ω : Ω) :
    randomEulerProduct f y s ω = ∏ p ∈ Nat.primesBelow y, (1 + f ω p * (p : ℂ) ^ (-s)) := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  rw [randomEulerProduct, eulerProduct_squarefreeExtension _ y s]
  exact Finset.prod_congr rfl fun p hp => by
    rw [squarefreeExtension_apply_prime _ (Nat.prime_of_mem_primesBelow hp)]

end RMF
end HarperUnit25

/- Source: RMF.Probability.Overshoot -/
section HarperUnit26
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω] {G : ℕ → Ω → ℝ} {v : ℕ → ℝ≥0} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
lemma mem_firstPassage_succ {c : ℝ} {j : ℕ} {ω : Ω} :
    ω ∈ firstPassage G c (j + 1) ↔ (∀ l ≤ j, walk G l ω ≤ c) ∧ c < walk G (j + 1) ω := by
  simp only [firstPassage, Set.mem_setOf_eq, Nat.lt_succ_iff]

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma passageZ_succ_eq (G : ℕ → Ω → ℝ) (c : ℝ) (j : ℕ) (ω : Ω) :
    passageZ G c (j + 1) ω
      = {ω | ∀ l ≤ j, walk G l ω ≤ c}.indicator
          (fun ω => max (G j ω - (c - walk G j ω)) 0) ω := by
  have hw : walk G (j + 1) ω - c = G j ω - (c - walk G j ω) := by
    rw [walk_succ]
    simp only [Pi.add_apply]
    ring
  by_cases hW : ω ∈ {ω | ∀ l ≤ j, walk G l ω ≤ c}
  · rw [Set.indicator_of_mem hW]
    by_cases hF : ω ∈ firstPassage G c (j + 1)
    · rw [passageZ, Set.indicator_of_mem hF, hw,
        max_eq_left (by linarith [(mem_firstPassage_succ.mp hF).2, hw])]
    · have hle : walk G (j + 1) ω ≤ c := by
        by_contra hcon
        exact hF (mem_firstPassage_succ.mpr ⟨hW, not_le.mp hcon⟩)
      rw [passageZ, Set.indicator_of_notMem hF, max_eq_right (by linarith)]
  · rw [Set.indicator_of_notMem hW, passageZ,
      Set.indicator_of_notMem fun hcon => hW (mem_firstPassage_succ.mp hcon).1]

omit [IsProbabilityMeasure μ] in

lemma IsGaussianWalk.indepFun_prefixSums_incr (h : IsGaussianWalk G v μ) (j : ℕ) :
    IndepFun (fun ω => prefixSums j fun i => G i ω) (G j) μ := by
  have hcomp := (h.indepFun_prefixSums_blockSums j (j + 1)).comp
    (measurable_id : Measurable (id : (ℕ → ℝ) → (ℕ → ℝ))) (measurable_pi_apply (j + 1))
  simp only [Function.comp_def, id] at hcomp
  have h2 : (fun ω => (blockSums j (j + 1) fun i => G i ω) (j + 1)) = G j := by
    funext ω
    rw [blockSums_comp G (Nat.le_succ j) le_rfl ω, walk_succ]
    simp
  rwa [h2] at hcomp

omit [IsProbabilityMeasure μ] in

lemma lintegral_preimage_comp_of_indepFun {β : Type*} [MeasurableSpace β] {Y : Ω → β}
    {R : Ω → ℝ} {S : Set β} {f : ℝ → ℝ≥0∞} (hY : Measurable Y) (hR : Measurable R)
    (hS : MeasurableSet S) (hf : Measurable f) (hind : IndepFun Y R μ) :
    ∫⁻ ω in Y ⁻¹' S, f (R ω) ∂μ = μ (Y ⁻¹' S) * ∫⁻ ω, f (R ω) ∂μ := by
  have hFY : (Y ⁻¹' S).indicator (1 : Ω → ℝ≥0∞)
      = fun ω => (S.indicator (1 : β → ℝ≥0∞)) (Y ω) := by
    ext ω
    by_cases hω : Y ω ∈ S
    · rw [Set.indicator_of_mem (show ω ∈ Y ⁻¹' S from hω), Set.indicator_of_mem hω,
        Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem (show ω ∉ Y ⁻¹' S from hω), Set.indicator_of_notMem hω]
  have hindep : IndepFun ((Y ⁻¹' S).indicator (1 : Ω → ℝ≥0∞)) (fun ω => f (R ω)) μ := by
    rw [hFY]
    exact hind.comp (measurable_one.indicator hS) hf
  have hmeas1 : Measurable ((Y ⁻¹' S).indicator (1 : Ω → ℝ≥0∞)) :=
    measurable_one.indicator (hY hS)
  have hpt : ∀ ω, ((Y ⁻¹' S).indicator (1 : Ω → ℝ≥0∞) * fun ω => f (R ω)) ω
      = (Y ⁻¹' S).indicator (fun ω => f (R ω)) ω := by
    intro ω
    by_cases hω : ω ∈ Y ⁻¹' S
    · simp [Set.indicator_of_mem hω]
    · simp [Set.indicator_of_notMem hω]
  calc ∫⁻ ω in Y ⁻¹' S, f (R ω) ∂μ
      = ∫⁻ ω, (Y ⁻¹' S).indicator (fun ω => f (R ω)) ω ∂μ :=
        (lintegral_indicator (hY hS) _).symm
    _ = ∫⁻ ω, ((Y ⁻¹' S).indicator (1 : Ω → ℝ≥0∞) * fun ω => f (R ω)) ω ∂μ :=
        lintegral_congr fun ω => (hpt ω).symm
    _ = (∫⁻ ω, (Y ⁻¹' S).indicator (1 : Ω → ℝ≥0∞) ω ∂μ) * ∫⁻ ω, f (R ω) ∂μ :=
        lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hmeas1 (hf.comp hR) hindep
    _ = μ (Y ⁻¹' S) * ∫⁻ ω, f (R ω) ∂μ := by
        rw [lintegral_indicator_one (hY hS)]

def survivedGap (G : ℕ → Ω → ℝ) (c : ℝ) (i j : ℕ) : Set Ω :=
  {ω | (∀ l ≤ j, walk G l ω ≤ c) ∧ (i : ℝ) ≤ c - walk G j ω ∧ c - walk G j ω < i + 1}

private def survivedGapSet (c : ℝ) (i j : ℕ) : Set (ℕ → ℝ) :=
  {f | (∀ l ≤ j, f l ≤ c) ∧ (i : ℝ) ≤ c - f j ∧ c - f j < i + 1}

private lemma measurableSet_survivedGapSet (c : ℝ) (i j : ℕ) :
    MeasurableSet (survivedGapSet c i j) := by
  have hrw : survivedGapSet c i j = (⋂ l ∈ Set.Iic j, {f : ℕ → ℝ | f l ≤ c})
      ∩ {f : ℕ → ℝ | (i : ℝ) ≤ c - f j} ∩ {f : ℕ → ℝ | c - f j < i + 1} := by
    ext f
    simp [survivedGapSet, and_assoc]
  rw [hrw]
  refine ((MeasurableSet.biInter (Set.to_countable _) fun l _ =>
    measurableSet_le (measurable_pi_apply l) measurable_const).inter ?_).inter ?_
  · exact measurableSet_le measurable_const (measurable_const.sub (measurable_pi_apply j))
  · exact measurableSet_lt (measurable_const.sub (measurable_pi_apply j)) measurable_const

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
private lemma survivedGap_eq_preimage (G : ℕ → Ω → ℝ) (c : ℝ) (i j : ℕ) :
    survivedGap G c i j
      = (fun ω => prefixSums j fun t => G t ω) ⁻¹' survivedGapSet c i j := by
  ext ω
  simp only [survivedGap, survivedGapSet, Set.mem_preimage, Set.mem_setOf_eq,
    prefixSums_comp G le_rfl ω]
  refine and_congr_left fun _ => forall_congr' fun l => forall_congr' fun hl => ?_
  rw [prefixSums_comp G hl ω]

omit [IsProbabilityMeasure μ] in
lemma IsGaussianWalk.measurableSet_survivedGap (h : IsGaussianWalk G v μ) (c : ℝ) (i j : ℕ) :
    MeasurableSet (survivedGap G c i j) := by
  rw [survivedGap_eq_preimage]
  exact (measurable_prefixSums j).comp
    (measurable_pi_lambda fun t => h.measurable t) (measurableSet_survivedGapSet c i j)

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
lemma iUnion_survivedGap (G : ℕ → Ω → ℝ) (c : ℝ) (j : ℕ) :
    ⋃ i : ℕ, survivedGap G c i j = {ω | ∀ l ≤ j, walk G l ω ≤ c} := by
  ext ω
  simp only [Set.mem_iUnion, survivedGap, Set.mem_setOf_eq]
  constructor
  · rintro ⟨i, hs, -, -⟩
    exact hs
  · intro hs
    have hnn : 0 ≤ c - walk G j ω := by linarith [hs j le_rfl]
    refine ⟨⌊c - walk G j ω⌋₊, hs, ?_, ?_⟩
    · exact Nat.floor_le hnn
    · exact Nat.lt_floor_add_one _

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
lemma pairwise_disjoint_survivedGap (G : ℕ → Ω → ℝ) (c : ℝ) (j : ℕ) :
    Pairwise (Function.onFun Disjoint (fun i => survivedGap G c i j)) := by
  intro i i' hii
  refine Set.disjoint_left.mpr fun ω h1 h2 => ?_
  have hi : (i : ℝ) ≤ c - walk G j ω := h1.2.1
  have hi' : (i' : ℝ) ≤ c - walk G j ω := h2.2.1
  have hu : c - walk G j ω < i + 1 := h1.2.2
  have hu' : c - walk G j ω < i' + 1 := h2.2.2
  have : i = i' := by
    have h1' : (i : ℝ) < i' + 1 := lt_of_le_of_lt hi hu'
    have h2' : (i' : ℝ) < i + 1 := lt_of_le_of_lt hi' hu
    have e1 : i < i' + 1 := by exact_mod_cast h1'
    have e2 : i' < i + 1 := by exact_mod_cast h2'
    omega
  exact hii this

omit [IsProbabilityMeasure μ] in

theorem IsGaussianWalk.lintegral_passageZ_le (h : IsGaussianWalk G v μ) (c : ℝ) (j : ℕ)
    {b : ℕ → ℝ}
    (hb : ∀ i : ℕ, ∫ x, max (x - i) 0 ∂(gaussianReal 0 (v j)) ≤ b i) :
    ∫⁻ ω, ENNReal.ofReal (passageZ G c (j + 1) ω) ∂μ
      ≤ ∑' i : ℕ, μ (survivedGap G c i j) * ENNReal.ofReal (b i) := by
  have hGmeas := h.measurable j
  have hind := h.indepFun_prefixSums_incr j
  
  have hone : ∀ i : ℕ, ∫⁻ ω, ENNReal.ofReal (max (G j ω - i) 0) ∂μ
      ≤ ENNReal.ofReal (b i) := by
    intro i
    have hmeas : Measurable fun x : ℝ => ENNReal.ofReal (max (x - i) 0) := by fun_prop
    rw [← lintegral_map hmeas hGmeas, h.map_eq j,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_posPart_sub_gaussianReal _ _)
        (Filter.Eventually.of_forall fun x => le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal (hb i)
  calc ∫⁻ ω, ENNReal.ofReal (passageZ G c (j + 1) ω) ∂μ
      = ∫⁻ ω in {ω | ∀ l ≤ j, walk G l ω ≤ c},
          ENNReal.ofReal (max (G j ω - (c - walk G j ω)) 0) ∂μ := by
        rw [← lintegral_indicator (h.measurableSet_forall_le c j)]
        refine lintegral_congr fun ω => ?_
        rw [passageZ_succ_eq G c j ω]
        by_cases hω : ω ∈ {ω | ∀ l ≤ j, walk G l ω ≤ c}
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
        · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, ENNReal.ofReal_zero]
    _ = ∑' i : ℕ, ∫⁻ ω in survivedGap G c i j,
          ENNReal.ofReal (max (G j ω - (c - walk G j ω)) 0) ∂μ := by
        rw [← iUnion_survivedGap G c j,
          lintegral_iUnion (fun i => h.measurableSet_survivedGap c i j)
            (pairwise_disjoint_survivedGap G c j)]
    _ ≤ ∑' i : ℕ, ∫⁻ ω in survivedGap G c i j,
          ENNReal.ofReal (max (G j ω - i) 0) ∂μ := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        refine setLIntegral_mono' (h.measurableSet_survivedGap c i j) fun ω hω => ?_
        refine ENNReal.ofReal_le_ofReal ?_
        have hgap : (i : ℝ) ≤ c - walk G j ω := hω.2.1
        rcases le_total (G j ω - (c - walk G j ω)) 0 with hle | hle
        · rw [max_eq_right hle]
          exact le_max_right _ _
        · rw [max_eq_left hle]
          exact le_trans (by linarith) (le_max_left _ _)
    _ = ∑' i : ℕ, μ (survivedGap G c i j) * ∫⁻ ω, ENNReal.ofReal (max (G j ω - i) 0) ∂μ := by
        refine tsum_congr fun i => ?_
        rw [survivedGap_eq_preimage]
        exact lintegral_preimage_comp_of_indepFun (R := G j)
          (f := fun x => ENNReal.ofReal (max (x - (i : ℝ)) 0))
          ((measurable_prefixSums j).comp (measurable_pi_lambda fun t => h.measurable t))
          hGmeas (measurableSet_survivedGapSet c i j) (by fun_prop) hind
    _ ≤ ∑' i : ℕ, μ (survivedGap G c i j) * ENNReal.ofReal (b i) :=
        ENNReal.tsum_le_tsum fun i => mul_le_mul' le_rfl (hone i)

noncomputable abbrev prefixAlgebra (G : ℕ → Ω → ℝ) (s : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => prefixSums s fun t => G t ω) inferInstance

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma measurableSet_prefixAlgebra_survivedGap (G : ℕ → Ω → ℝ) (c : ℝ) (i : ℕ) {j s : ℕ}
    (hjs : j ≤ s) : MeasurableSet[prefixAlgebra G s] (survivedGap G c i j) := by
  refine ⟨survivedGapSet c i j, measurableSet_survivedGapSet c i j, ?_⟩
  ext ω
  simp only [survivedGap, survivedGapSet, Set.mem_preimage, Set.mem_setOf_eq,
    prefixSums_comp G hjs ω]
  refine and_congr_left fun _ => forall_congr' fun l => forall_congr' fun hl => ?_
  rw [prefixSums_comp G (hl.trans hjs) ω]

theorem IsGaussianWalk.measure_inter_survived_le_of (h : IsGaussianWalk G v μ) {c : ℝ}
    {i s T : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ENNReal.ofReal ρ ≤ gaussianReal 0 1 (Set.Ioi 1))
    (hV1 : ((i : ℝ) + 1) ^ 2 ≤ ((∑ m ∈ Finset.Ico s (s + T), v m : ℝ≥0) : ℝ))
    {B : Set Ω} (hB : MeasurableSet[prefixAlgebra G s] B)
    (hsub : B ⊆ survivedGap G c i s) :
    μ (B ∩ {ω | ∀ l ≤ s + T, walk G l ω ≤ c})
      ≤ ENNReal.ofReal (1 - ρ) * μ B := by
  obtain ⟨S, hS, rfl⟩ := hB
  set y : ℝ := (i : ℝ) + 1 with hy
  set V := (∑ m ∈ Finset.Ico s (s + T), v m) with hVdef
  have hypos : (0 : ℝ) < y := by positivity
  
  have hcross : ENNReal.ofReal ρ
      ≤ μ {ω | y < walk G (s + T) ω - walk G s ω} := by
    have hlaw : μ.map (fun ω => walk G (s + T) ω - walk G s ω) = gaussianReal 0 V :=
      h.map_walk_sub (Nat.le_add_right s T)
    have hmeasR : Measurable (fun ω => walk G (s + T) ω - walk G s ω) :=
      (h.measurable_walk (s + T)).sub (h.measurable_walk s)
    have hset : {ω | y < walk G (s + T) ω - walk G s ω}
        = (fun ω => walk G (s + T) ω - walk G s ω) ⁻¹' Set.Ioi y := rfl
    rw [hset, ← Measure.map_apply hmeasR measurableSet_Ioi, hlaw]
    exact le_measure_Ioi_gaussianReal_of hρ hypos hV1
  
  have hfail : μ {ω | walk G (s + T) ω - walk G s ω ≤ y}
      ≤ ENNReal.ofReal (1 - ρ) := by
    have hcompl : {ω | walk G (s + T) ω - walk G s ω ≤ y}
        = {ω | y < walk G (s + T) ω - walk G s ω}ᶜ := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_lt]
    have hmeasgt : MeasurableSet {ω | y < walk G (s + T) ω - walk G s ω} :=
      measurableSet_lt measurable_const
        ((h.measurable_walk (s + T)).sub (h.measurable_walk s) :
          Measurable (fun ω => walk G (s + T) ω - walk G s ω))
    rw [hcompl, prob_compl_eq_one_sub hmeasgt]
    have hρ1 : ENNReal.ofReal (1 - ρ) = 1 - ENNReal.ofReal ρ := by
      rw [ENNReal.ofReal_sub _ hρ0, ENNReal.ofReal_one]
    rw [hρ1]
    exact tsub_le_tsub_left hcross 1
  
  have hincl : (fun ω => prefixSums s fun t => G t ω) ⁻¹' S
        ∩ {ω | ∀ l ≤ s + T, walk G l ω ≤ c}
      ⊆ (fun ω => prefixSums s fun t => G t ω) ⁻¹' S
        ∩ {ω | walk G (s + T) ω - walk G s ω ≤ y} := by
    rintro ω ⟨hB, hsurv⟩
    refine ⟨hB, ?_⟩
    have hgap : c - walk G s ω < y := (hsub hB).2.2
    have hle : walk G (s + T) ω ≤ c := hsurv (s + T) le_rfl
    simp only [Set.mem_setOf_eq]
    linarith
  
  have hblock : {ω | walk G (s + T) ω - walk G s ω ≤ y}
      = (fun ω => blockSums s (s + T) fun t => G t ω) ⁻¹' {f : ℕ → ℝ | f (s + T) ≤ y} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_setOf_eq,
      blockSums_comp G (Nat.le_add_right s T) le_rfl ω]
  calc μ ((fun ω => prefixSums s fun t => G t ω) ⁻¹' S
        ∩ {ω | ∀ l ≤ s + T, walk G l ω ≤ c})
      ≤ μ ((fun ω => prefixSums s fun t => G t ω) ⁻¹' S
          ∩ {ω | walk G (s + T) ω - walk G s ω ≤ y}) := measure_mono hincl
    _ = μ ((fun ω => prefixSums s fun t => G t ω) ⁻¹' S)
          * μ {ω | walk G (s + T) ω - walk G s ω ≤ y} := by
        rw [hblock]
        exact (h.indepFun_prefixSums_blockSums s (s + T)).measure_inter_preimage_eq_mul _ _ hS
          (measurableSet_le (measurable_pi_apply (s + T)) measurable_const)
    _ ≤ μ ((fun ω => prefixSums s fun t => G t ω) ⁻¹' S)
          * ENNReal.ofReal (1 - ρ) := mul_le_mul' le_rfl hfail
    _ = ENNReal.ofReal (1 - ρ)
          * μ ((fun ω => prefixSums s fun t => G t ω) ⁻¹' S) := mul_comm _ _

open scoped Classical in

noncomputable def nextVisit (G : ℕ → Ω → ℝ) (c : ℝ) (i N t : ℕ) (ω : Ω) : ℕ :=
  Nat.find (p := fun j => j = N + 1 ∨ (t ≤ j ∧ j ≤ N ∧ ω ∈ survivedGap G c i j))
    ⟨N + 1, Or.inl rfl⟩

noncomputable def visitTime (G : ℕ → Ω → ℝ) (c : ℝ) (i N T : ℕ) : ℕ → Ω → ℕ
  | 0 => nextVisit G c i N 0
  | r + 1 => fun ω => nextVisit G c i N (visitTime G c i N T r ω + T) ω

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma nextVisit_spec {G : ℕ → Ω → ℝ} {c : ℝ} {i N t : ℕ} {ω : Ω}
    (h : nextVisit G c i N t ω ≤ N) :
    t ≤ nextVisit G c i N t ω ∧ ω ∈ survivedGap G c i (nextVisit G c i N t ω) := by
  classical
  simp only [nextVisit] at h ⊢
  rcases Nat.find_spec (p := fun j => j = N + 1 ∨ (t ≤ j ∧ j ≤ N ∧ ω ∈ survivedGap G c i j))
    ⟨N + 1, Or.inl rfl⟩ with hsent | ⟨ht, -, hmem⟩
  · exact absurd hsent (by omega)
  · exact ⟨ht, hmem⟩

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma nextVisit_le_of_mem {G : ℕ → Ω → ℝ} {c : ℝ} {i N t : ℕ} {ω : Ω} {j : ℕ}
    (htj : t ≤ j) (hjN : j ≤ N) (hmem : ω ∈ survivedGap G c i j) :
    nextVisit G c i N t ω ≤ j := by
  classical
  exact Nat.find_min' _ (Or.inr ⟨htj, hjN, hmem⟩)

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma visitTime_succ_ge (G : ℕ → Ω → ℝ) (c : ℝ) (i N T : ℕ) (r : ℕ) (ω : Ω)
    (h : visitTime G c i N T (r + 1) ω ≤ N) :
    visitTime G c i N T r ω + T ≤ visitTime G c i N T (r + 1) ω :=
  (nextVisit_spec h).1

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma mem_survivedGap_visitTime {G : ℕ → Ω → ℝ} {c : ℝ} {i N T r : ℕ} {ω : Ω}
    (h : visitTime G c i N T r ω ≤ N) :
    ω ∈ survivedGap G c i (visitTime G c i N T r ω) := by
  cases r with
  | zero => exact (nextVisit_spec h).2
  | succ r => exact (nextVisit_spec h).2

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma nextVisit_eq_iff_of_le {G : ℕ → Ω → ℝ} {c : ℝ} {i N t s : ℕ} (hs : s ≤ N) (ω : Ω) :
    nextVisit G c i N t ω = s ↔
      t ≤ s ∧ ω ∈ survivedGap G c i s ∧ ∀ j, t ≤ j → j < s → ω ∉ survivedGap G c i j := by
  classical
  rw [nextVisit, Nat.find_eq_iff]
  constructor
  · rintro ⟨hps, hmin⟩
    rcases hps with hsent | ⟨ht, -, hmem⟩
    · exact absurd hsent (by omega)
    · exact ⟨ht, hmem, fun j htj hjs hmemj => hmin j hjs (Or.inr ⟨htj, by omega, hmemj⟩)⟩
  · rintro ⟨ht, hmem, hno⟩
    refine ⟨Or.inr ⟨ht, hs, hmem⟩, fun j hjs hpj => ?_⟩
    rcases hpj with hsent | ⟨htj, -, hmemj⟩
    · exact absurd hsent (by omega)
    · exact hno j htj hjs hmemj

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
lemma measurableSet_prefixAlgebra_nextVisit (G : ℕ → Ω → ℝ) (c : ℝ) (i N t : ℕ) {s s' : ℕ}
    (hs's : s' ≤ s) (hs' : s' ≤ N) :
    MeasurableSet[prefixAlgebra G s] {ω | nextVisit G c i N t ω = s'} := by
  by_cases hts : t ≤ s'
  · have hrw : {ω | nextVisit G c i N t ω = s'}
        = survivedGap G c i s' ∩ ⋂ j ∈ Set.Ico t s', (survivedGap G c i j)ᶜ := by
      ext ω
      rw [Set.mem_setOf_eq, nextVisit_eq_iff_of_le hs' ω]
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_Ico, Set.mem_compl_iff]
      constructor
      · rintro ⟨-, hmem, hno⟩
        exact ⟨hmem, fun j hj => hno j hj.1 hj.2⟩
      · rintro ⟨hmem, hno⟩
        exact ⟨hts, hmem, fun j h1 h2 => hno j ⟨h1, h2⟩⟩
    rw [hrw]
    refine (measurableSet_prefixAlgebra_survivedGap G c i hs's).inter ?_
    refine MeasurableSet.biInter (Set.to_countable _) fun j hj => ?_
    exact (measurableSet_prefixAlgebra_survivedGap G c i
      (le_of_lt (lt_of_lt_of_le hj.2 hs's))).compl
  · have hrw : {ω | nextVisit G c i N t ω = s'} = (∅ : Set Ω) := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hcon
      exact hts ((nextVisit_eq_iff_of_le hs' ω).mp hcon).1
    rw [hrw]
    exact @MeasurableSet.empty Ω (prefixAlgebra G s)

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma visitTime_succ_eq_iff {G : ℕ → Ω → ℝ} {c : ℝ} {i N T r s' : ℕ} (hs' : s' ≤ N) (ω : Ω) :
    visitTime G c i N T (r + 1) ω = s'
      ↔ ∃ s'' ≤ s', visitTime G c i N T r ω = s'' ∧ nextVisit G c i N (s'' + T) ω = s' := by
  constructor
  · intro hv
    refine ⟨visitTime G c i N T r ω, ?_, rfl, hv⟩
    have := (nextVisit_eq_iff_of_le hs' ω).mp hv
    omega
  · rintro ⟨s'', -, hr, hnext⟩
    change nextVisit G c i N (visitTime G c i N T r ω + T) ω = s'
    rw [hr]
    exact hnext

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma measurableSet_prefixAlgebra_visitTime (G : ℕ → Ω → ℝ) (c : ℝ) (i N T : ℕ) (r : ℕ)
    {s s' : ℕ} (hs's : s' ≤ s) (hs' : s' ≤ N) :
    MeasurableSet[prefixAlgebra G s] {ω | visitTime G c i N T r ω = s'} := by
  induction r generalizing s' with
  | zero => exact measurableSet_prefixAlgebra_nextVisit G c i N 0 hs's hs'
  | succ r ih =>
      have hrw : {ω | visitTime G c i N T (r + 1) ω = s'}
          = ⋃ s'' ∈ Set.Iic s', ({ω | visitTime G c i N T r ω = s''}
              ∩ {ω | nextVisit G c i N (s'' + T) ω = s'}) := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_Iic, Set.mem_inter_iff,
          exists_prop]
        rw [visitTime_succ_eq_iff hs' ω]
      rw [hrw]
      refine MeasurableSet.biUnion (Set.to_countable _) fun s'' hs'' => ?_
      exact (ih (le_trans hs'' hs's) (le_trans hs'' hs')).inter
        (measurableSet_prefixAlgebra_nextVisit G c i N _ hs's hs')

omit [IsProbabilityMeasure μ] in
lemma IsGaussianWalk.measurableSet_of_prefixAlgebra (h : IsGaussianWalk G v μ) {s : ℕ}
    {B : Set Ω} (hB : MeasurableSet[prefixAlgebra G s] B) : MeasurableSet B := by
  obtain ⟨S, hS, rfl⟩ := hB
  exact ((measurable_prefixSums s).comp (measurable_pi_lambda fun t => h.measurable t)) hS

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma visitTime_le_eq_biUnion (G : ℕ → Ω → ℝ) (c : ℝ) (i N T r : ℕ) :
    {ω | visitTime G c i N T r ω ≤ N}
      = ⋃ s ∈ Finset.range (N + 1), {ω | visitTime G c i N T r ω = s} := by
  ext ω
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq, exists_prop]
  constructor
  · exact fun hv => ⟨_, by omega, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    omega

omit [IsProbabilityMeasure μ] in
lemma IsGaussianWalk.measurableSet_visitTime_le (h : IsGaussianWalk G v μ) (c : ℝ)
    (i N T r : ℕ) : MeasurableSet {ω | visitTime G c i N T r ω ≤ N} := by
  rw [visitTime_le_eq_biUnion]
  exact MeasurableSet.biUnion (Set.to_countable _) fun s hs =>
    h.measurableSet_of_prefixAlgebra (measurableSet_prefixAlgebra_visitTime G c i N T r
      (le_refl s) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)))

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma survivedGap_forall_le {G : ℕ → Ω → ℝ} {c : ℝ} {i j : ℕ} {ω : Ω}
    (hmem : ω ∈ survivedGap G c i j) {j' : ℕ} (hj : j' ≤ j) : ∀ l ≤ j', walk G l ω ≤ c :=
  fun l hl => hmem.1 l (hl.trans hj)

theorem IsGaussianWalk.measure_visitTime_succ_le_of (h : IsGaussianWalk G v μ) {c : ℝ}
    {i N T : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ENNReal.ofReal ρ ≤ gaussianReal 0 1 (Set.Ioi 1))
    (hV1 : ∀ s, ((i : ℝ) + 1) ^ 2 ≤ ((∑ m ∈ Finset.Ico s (s + T), v m : ℝ≥0) : ℝ))
    (r : ℕ) :
    μ {ω | visitTime G c i N T (r + 1) ω ≤ N}
      ≤ ENNReal.ofReal (1 - ρ)
          * μ {ω | visitTime G c i N T r ω ≤ N} := by
  classical
  have hfibre : ∀ s ≤ N, MeasurableSet {ω | visitTime G c i N T r ω = s} := fun s hs =>
    h.measurableSet_of_prefixAlgebra
      (measurableSet_prefixAlgebra_visitTime G c i N T r (le_refl s) hs)
  have hmeasSucc := h.measurableSet_visitTime_le c i N T (r + 1)
  
  have hunion : {ω | visitTime G c i N T (r + 1) ω ≤ N}
      = ⋃ s ∈ Finset.range (N + 1), ({ω | visitTime G c i N T r ω = s}
          ∩ {ω | visitTime G c i N T (r + 1) ω ≤ N}) := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff, Set.mem_setOf_eq,
      exists_prop]
    constructor
    · intro hv
      refine ⟨visitTime G c i N T r ω, ?_, rfl, hv⟩
      have hsep := visitTime_succ_ge G c i N T r ω hv
      omega
    · rintro ⟨s, -, -, hv⟩
      exact hv
  have hdisj : ((Finset.range (N + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun s => {ω | visitTime G c i N T r ω = s}
        ∩ {ω | visitTime G c i N T (r + 1) ω ≤ N} := by
    intro s _ s' _ hss
    refine Set.disjoint_left.mpr fun ω h1 h2 => ?_
    exact hss (h1.1.symm.trans h2.1)
  rw [hunion, measure_biUnion_finset hdisj fun s hs =>
    (hfibre s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))).inter hmeasSucc]
  
  have hstep : ∀ s ∈ Finset.range (N + 1),
      μ ({ω | visitTime G c i N T r ω = s} ∩ {ω | visitTime G c i N T (r + 1) ω ≤ N})
        ≤ ENNReal.ofReal (1 - ρ) * μ {ω | visitTime G c i N T r ω = s} := by
    intro s hs
    have hsN : s ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hsub : {ω | visitTime G c i N T r ω = s} ⊆ survivedGap G c i s := by
      intro ω hω
      have : visitTime G c i N T r ω ≤ N := by rw [hω]; exact hsN
      have hmem := mem_survivedGap_visitTime this
      rwa [hω] at hmem
    have hincl : {ω | visitTime G c i N T r ω = s}
          ∩ {ω | visitTime G c i N T (r + 1) ω ≤ N}
        ⊆ {ω | visitTime G c i N T r ω = s} ∩ {ω | ∀ l ≤ s + T, walk G l ω ≤ c} := by
      rintro ω ⟨h1, h2⟩
      simp only [Set.mem_setOf_eq] at h1 h2
      refine ⟨h1, ?_⟩
      have hnext : visitTime G c i N T (r + 1) ω = nextVisit G c i N (s + T) ω := by
        rw [← h1]
        rfl
      rw [hnext] at h2
      obtain ⟨hge, hmem⟩ := nextVisit_spec h2
      exact survivedGap_forall_le hmem hge
    refine le_trans (measure_mono hincl) ?_
    exact h.measure_inter_survived_le_of hρ0 hρ (hV1 s)
      (measurableSet_prefixAlgebra_visitTime G c i N T r (le_refl s) hsN) hsub
  calc ∑ s ∈ Finset.range (N + 1),
        μ ({ω | visitTime G c i N T r ω = s} ∩ {ω | visitTime G c i N T (r + 1) ω ≤ N})
      ≤ ∑ s ∈ Finset.range (N + 1),
          ENNReal.ofReal (1 - ρ) * μ {ω | visitTime G c i N T r ω = s} :=
        Finset.sum_le_sum hstep
    _ = ENNReal.ofReal (1 - ρ) * ∑ s ∈ Finset.range (N + 1),
          μ {ω | visitTime G c i N T r ω = s} := by rw [Finset.mul_sum]
    _ = ENNReal.ofReal (1 - ρ) * μ {ω | visitTime G c i N T r ω ≤ N} := by
        congr 1
        rw [visitTime_le_eq_biUnion, measure_biUnion_finset ?_ fun s hs =>
          hfibre s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
        intro s _ s' _ hss
        exact Set.disjoint_left.mpr fun ω h1 h2 => hss (h1.symm.trans h2)

theorem IsGaussianWalk.measure_visitTime_le_of (h : IsGaussianWalk G v μ) {c : ℝ}
    {i N T : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ENNReal.ofReal ρ ≤ gaussianReal 0 1 (Set.Ioi 1))
    (hV1 : ∀ s, ((i : ℝ) + 1) ^ 2 ≤ ((∑ m ∈ Finset.Ico s (s + T), v m : ℝ≥0) : ℝ))
    (r : ℕ) :
    μ {ω | visitTime G c i N T r ω ≤ N}
      ≤ ENNReal.ofReal (1 - ρ) ^ r := by
  induction r with
  | zero => simpa using prob_le_one
  | succ r ih =>
      calc μ {ω | visitTime G c i N T (r + 1) ω ≤ N}
          ≤ ENNReal.ofReal (1 - ρ)
              * μ {ω | visitTime G c i N T r ω ≤ N} :=
            h.measure_visitTime_succ_le_of hρ0 hρ hV1 r
        _ ≤ ENNReal.ofReal (1 - ρ)
              * ENNReal.ofReal (1 - ρ) ^ r := by gcongr
        _ = ENNReal.ofReal (1 - ρ) ^ (r + 1) := by ring

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma le_visitTime (G : ℕ → Ω → ℝ) (c : ℝ) (i N T : ℕ) (hT : 1 ≤ T) (r : ℕ) (ω : Ω)
    (h : visitTime G c i N T r ω ≤ N) : r ≤ visitTime G c i N T r ω := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
      have hsep := visitTime_succ_ge G c i N T r ω h
      have hr : visitTime G c i N T r ω ≤ N := by omega
      have := ih hr
      omega

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma exists_visitTime_covering (G : ℕ → Ω → ℝ) (c : ℝ) {i N T : ℕ} (hT : 1 ≤ T) {j : ℕ}
    (hjN : j ≤ N) {ω : Ω} (hmem : ω ∈ survivedGap G c i j) :
    ∃ r ≤ N, visitTime G c i N T r ω ≤ j ∧ j < visitTime G c i N T r ω + T := by
  classical
  have hP0 : visitTime G c i N T 0 ω ≤ j := nextVisit_le_of_mem (Nat.zero_le j) hjN hmem
  have hPbound : ∀ r, visitTime G c i N T r ω ≤ j → r ≤ N := by
    intro r hr
    have h1 : visitTime G c i N T r ω ≤ N := le_trans hr hjN
    exact le_trans (le_visitTime G c i N T hT r ω h1) (le_trans hr hjN)
  set r := Nat.findGreatest (fun r => visitTime G c i N T r ω ≤ j) N with hrdef
  have hPr : visitTime G c i N T r ω ≤ j :=
    Nat.findGreatest_spec (P := fun r => visitTime G c i N T r ω ≤ j) (Nat.zero_le N) hP0
  have hnot : ¬ visitTime G c i N T (r + 1) ω ≤ j := by
    intro hcon
    have hle : r + 1 ≤ N := hPbound _ hcon
    exact absurd hcon (Nat.findGreatest_is_greatest
      (P := fun r => visitTime G c i N T r ω ≤ j) (by omega) hle)
  refine ⟨r, hPbound r hPr, hPr, ?_⟩
  by_contra hcon
  push Not at hcon
  refine hnot ?_
  have hnext : visitTime G c i N T (r + 1) ω
      = nextVisit G c i N (visitTime G c i N T r ω + T) ω := rfl
  rw [hnext]
  exact nextVisit_le_of_mem hcon hjN hmem

open scoped Classical in
omit [IsProbabilityMeasure μ] in

lemma sum_measure_eq_lintegral_card {E : ℕ → Set Ω} (hE : ∀ j, MeasurableSet (E j))
    (s : Finset ℕ) :
    ∑ j ∈ s, μ (E j) = ∫⁻ ω, (((s.filter fun j => ω ∈ E j).card : ℕ) : ℝ≥0∞) ∂μ := by
  calc ∑ j ∈ s, μ (E j)
      = ∑ j ∈ s, ∫⁻ ω, (E j).indicator 1 ω ∂μ :=
        Finset.sum_congr rfl fun j _ => (lintegral_indicator_one (hE j)).symm
    _ = ∫⁻ ω, ∑ j ∈ s, (E j).indicator 1 ω ∂μ :=
        (lintegral_finsetSum _ fun j _ => measurable_one.indicator (hE j)).symm
    _ = ∫⁻ ω, (((s.filter fun j => ω ∈ E j).card : ℕ) : ℝ≥0∞) ∂μ := by
        refine lintegral_congr fun ω => ?_
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : ω ∈ E j
        · rw [if_pos hj, Set.indicator_of_mem hj, Pi.one_apply]
        · rw [if_neg hj, Set.indicator_of_notMem hj]

open scoped Classical in
omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma card_filter_survivedGap_le (G : ℕ → Ω → ℝ) (c : ℝ) {i N T : ℕ} (hT : 1 ≤ T) (ω : Ω) :
    ((Finset.range (N + 1)).filter fun j => ω ∈ survivedGap G c i j).card
      ≤ T * ((Finset.range (N + 1)).filter fun r => visitTime G c i N T r ω ≤ N).card := by
  classical
  have hsub : ((Finset.range (N + 1)).filter fun j => ω ∈ survivedGap G c i j)
      ⊆ ((Finset.range (N + 1)).filter fun r => visitTime G c i N T r ω ≤ N).biUnion
          fun r => Finset.Ico (visitTime G c i N T r ω) (visitTime G c i N T r ω + T) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨r, hrN, h1, h2⟩ := exists_visitTime_covering G c hT (by omega : j ≤ N) hj.2
    refine Finset.mem_biUnion.mpr ⟨r, ?_, Finset.mem_Ico.mpr ⟨h1, h2⟩⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, le_trans h1 (by omega)⟩
  calc ((Finset.range (N + 1)).filter fun j => ω ∈ survivedGap G c i j).card
      ≤ (((Finset.range (N + 1)).filter fun r => visitTime G c i N T r ω ≤ N).biUnion
          fun r => Finset.Ico (visitTime G c i N T r ω)
            (visitTime G c i N T r ω + T)).card := Finset.card_le_card hsub
    _ ≤ ∑ r ∈ (Finset.range (N + 1)).filter fun r => visitTime G c i N T r ω ≤ N,
          (Finset.Ico (visitTime G c i N T r ω) (visitTime G c i N T r ω + T)).card :=
        Finset.card_biUnion_le
    _ = T * ((Finset.range (N + 1)).filter fun r => visitTime G c i N T r ω ≤ N).card := by
        simp [Nat.card_Ico, Finset.sum_const, mul_comm]

open scoped Classical in
omit [IsProbabilityMeasure μ] in

theorem IsGaussianWalk.sum_measure_survivedGap_le (h : IsGaussianWalk G v μ) (c : ℝ)
    {i N T : ℕ} (hT : 1 ≤ T) :
    ∑ j ∈ Finset.range (N + 1), μ (survivedGap G c i j)
      ≤ (T : ℝ≥0∞) * ∑ r ∈ Finset.range (N + 1), μ {ω | visitTime G c i N T r ω ≤ N} := by
  have hEmeas : ∀ j, MeasurableSet (survivedGap G c i j) := fun j =>
    h.measurableSet_survivedGap c i j
  have hVmeas : ∀ r, MeasurableSet {ω | visitTime G c i N T r ω ≤ N} :=
    fun r => h.measurableSet_visitTime_le c i N T r
  rw [sum_measure_eq_lintegral_card hEmeas, sum_measure_eq_lintegral_card hVmeas,
    ← lintegral_const_mul' _ _ (by simp : (T : ℝ≥0∞) ≠ ⊤)]
  refine lintegral_mono fun ω => ?_
  have hcard := card_filter_survivedGap_le G c hT ω (i := i) (N := N) (T := T)
  have hcast : ((((Finset.range (N + 1)).filter fun j => ω ∈ survivedGap G c i j).card : ℕ)
        : ℝ≥0∞)
      ≤ (((T * ((Finset.range (N + 1)).filter
          fun r => ω ∈ {ω | visitTime G c i N T r ω ≤ N}).card : ℕ)) : ℝ≥0∞) :=
    Nat.cast_le.mpr hcard
  simpa using hcast

theorem IsGaussianWalk.tsum_measure_survivedGap_le_of (h : IsGaussianWalk G v μ) (c : ℝ)
    {i T : ℕ} (hT : 1 ≤ T) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ENNReal.ofReal ρ ≤ gaussianReal 0 1 (Set.Ioi 1))
    (hV1 : ∀ s, ((i : ℝ) + 1) ^ 2 ≤ ((∑ m ∈ Finset.Ico s (s + T), v m : ℝ≥0) : ℝ)) :
    ∑' j, μ (survivedGap G c i j)
      ≤ (T : ℝ≥0∞) * (ENNReal.ofReal ρ)⁻¹ := by
  have hρ1 : ρ ≤ 1 := ENNReal.ofReal_le_one.1 (le_trans hρ prob_le_one)
  
  have hbdd : ∀ N : ℕ, ∑ j ∈ Finset.range (N + 1), μ (survivedGap G c i j)
      ≤ (T : ℝ≥0∞) * (ENNReal.ofReal ρ)⁻¹ := by
    intro N
    have hgeo : ∑ r ∈ Finset.range (N + 1), ENNReal.ofReal (1 - ρ) ^ r
        ≤ (ENNReal.ofReal ρ)⁻¹ := by
      calc ∑ r ∈ Finset.range (N + 1), ENNReal.ofReal (1 - ρ) ^ r
          ≤ ∑' r : ℕ, ENNReal.ofReal (1 - ρ) ^ r := ENNReal.sum_le_tsum _
        _ = (1 - ENNReal.ofReal (1 - ρ))⁻¹ := ENNReal.tsum_geometric _
        _ = (ENNReal.ofReal ρ)⁻¹ := by
            congr 1
            rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
              ← ENNReal.ofReal_sub _ (by linarith : (0 : ℝ) ≤ 1 - ρ)]
            norm_num
    calc ∑ j ∈ Finset.range (N + 1), μ (survivedGap G c i j)
        ≤ (T : ℝ≥0∞) * ∑ r ∈ Finset.range (N + 1), μ {ω | visitTime G c i N T r ω ≤ N} :=
          h.sum_measure_survivedGap_le c hT
      _ ≤ (T : ℝ≥0∞) * ∑ r ∈ Finset.range (N + 1), ENNReal.ofReal (1 - ρ) ^ r := by
          gcongr with r _
          exact h.measure_visitTime_le_of hρ0.le hρ hV1 r
      _ ≤ (T : ℝ≥0∞) * (ENNReal.ofReal ρ)⁻¹ := by gcongr
  
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  exact le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ n))) (hbdd n)

noncomputable def blockLen (vmin : ℝ) (i : ℕ) : ℕ := ⌈((i : ℝ) + 1) ^ 2 / vmin⌉₊

lemma one_le_blockLen {vmin : ℝ} (hvmin : 0 < vmin) (i : ℕ) : 1 ≤ blockLen vmin i := by
  rw [blockLen, Nat.one_le_ceil_iff]
  positivity

lemma blockLen_bounds {vmin : ℝ} (hvmin : 0 < vmin) (i : ℕ) :
    ((i : ℝ) + 1) ^ 2 / vmin ≤ (blockLen vmin i : ℝ) ∧
      (blockLen vmin i : ℝ) ≤ ((i : ℝ) + 1) ^ 2 / vmin + 1 :=
  ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩

lemma blockVar_lower {w : ℕ → ℝ≥0} {vmin : ℝ} (hvmin : 0 < vmin)
    (hlo : ∀ m, vmin ≤ (w m : ℝ)) (i s : ℕ) :
    ((i : ℝ) + 1) ^ 2
      ≤ ((∑ m ∈ Finset.Ico s (s + blockLen vmin i), w m : ℝ≥0) : ℝ) := by
  have hcard : ((Finset.Ico s (s + blockLen vmin i)).card : ℝ) = (blockLen vmin i : ℝ) := by
    rw [Nat.card_Ico]
    congr 1
    omega
  have hsum : (blockLen vmin i : ℝ) * vmin
      ≤ ((∑ m ∈ Finset.Ico s (s + blockLen vmin i), w m : ℝ≥0) : ℝ) := by
    push_cast
    calc (blockLen vmin i : ℝ) * vmin
        = ∑ _m ∈ Finset.Ico s (s + blockLen vmin i), vmin := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ m ∈ Finset.Ico s (s + blockLen vmin i), (w m : ℝ) :=
          Finset.sum_le_sum fun m _ => hlo m
  have hlow := (blockLen_bounds hvmin i).1
  have : ((i : ℝ) + 1) ^ 2 ≤ (blockLen vmin i : ℝ) * vmin := by
    rw [div_le_iff₀ hvmin] at hlow
    linarith
  linarith

noncomputable def bandBoundMgf (vmax : ℝ) (i : ℕ) : ℝ :=
  rexp 1 * √vmax / 2 * rexp (-(2 / √vmax)) ^ i

lemma integral_posPart_sub_le_bandBoundMgf {V : ℝ≥0} {vmax : ℝ} (hvmax : 0 < vmax)
    (hV : (V : ℝ) ≤ vmax) (i : ℕ) :
    ∫ x, max (x - (i : ℝ)) 0 ∂(gaussianReal 0 V) ≤ bandBoundMgf vmax i := by
  have hs : 0 < √vmax := Real.sqrt_pos.2 hvmax
  have ht : 0 < 2 / √vmax := div_pos two_pos hs
  refine le_trans (integral_posPart_sub_le_mgf V i ht) ?_
  have hvt : (V : ℝ) * (2 / √vmax) ^ 2 / 2 ≤ 2 := by
    have h4 : vmax * (2 / √vmax) ^ 2 = 4 := by
      rw [div_pow, Real.sq_sqrt hvmax.le]
      field_simp
      norm_num
    have hV0 : (0 : ℝ) ≤ V := V.coe_nonneg
    nlinarith [sq_nonneg (2 / √vmax)]
  calc rexp ((V : ℝ) * (2 / √vmax) ^ 2 / 2 - 2 / √vmax * i) / (rexp 1 * (2 / √vmax))
      ≤ rexp (2 - 2 / √vmax * i) / (rexp 1 * (2 / √vmax)) := by
        gcongr
    _ = bandBoundMgf vmax i := by
        rw [bandBoundMgf, ← Real.exp_nat_mul, sub_eq_add_neg, Real.exp_add,
          show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        field_simp

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma passageZ_zero_eq_zero (G : ℕ → Ω → ℝ) {c : ℝ} (hc : 0 ≤ c) (ω : Ω) :
    passageZ G c 0 ω = 0 := by
  have hnot : ω ∉ firstPassage G c 0 := by
    rintro ⟨-, hlt⟩
    rw [walk_zero] at hlt
    simp only [Pi.zero_apply] at hlt
    linarith
  simp [passageZ, Set.indicator_of_notMem hnot]

omit [IsProbabilityMeasure μ] in

theorem IsGaussianWalk.lintegral_overshoot_le_tsum_of (h : IsGaussianWalk G v μ) {c : ℝ}
    (hc : 0 ≤ c) {b : ℕ → ℝ}
    (hb : ∀ j i : ℕ, ∫ x, max (x - i) 0 ∂(gaussianReal 0 (v j)) ≤ b i) (m : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (overshoot G c m ω) ∂μ
      ≤ ∑' i : ℕ, (∑' j : ℕ, μ (survivedGap G c i j))
          * ENNReal.ofReal (b i) := by
  have hsplit : ∫⁻ ω, ENNReal.ofReal (overshoot G c m ω) ∂μ
      = ∑ k ∈ Finset.range (m + 1), ∫⁻ ω, ENNReal.ofReal (passageZ G c k ω) ∂μ := by
    have hpt : (fun ω => ENNReal.ofReal (overshoot G c m ω))
        = fun ω => ∑ k ∈ Finset.range (m + 1), ENNReal.ofReal (passageZ G c k ω) := by
      funext ω
      simp only [overshoot]
      exact ENNReal.ofReal_sum_of_nonneg (fun k _ => passageZ_nonneg G c k ω)
    rw [hpt, lintegral_finsetSum _ fun k _ => (h.measurable_passageZ c k).ennreal_ofReal]
  have hzero : ∫⁻ ω, ENNReal.ofReal (passageZ G c 0 ω) ∂μ = 0 := by
    simp [passageZ_zero_eq_zero G hc]
  rw [hsplit, Finset.sum_range_succ', hzero, add_zero]
  calc ∑ j ∈ Finset.range m, ∫⁻ ω, ENNReal.ofReal (passageZ G c (j + 1) ω) ∂μ
      ≤ ∑ j ∈ Finset.range m,
          ∑' i : ℕ, μ (survivedGap G c i j) * ENNReal.ofReal (b i) :=
        Finset.sum_le_sum fun j _ =>
          h.lintegral_passageZ_le c j fun i => hb j i
    _ ≤ ∑' j : ℕ, ∑' i : ℕ, μ (survivedGap G c i j) * ENNReal.ofReal (b i) :=
        ENNReal.sum_le_tsum _
    _ = ∑' i : ℕ, ∑' j : ℕ, μ (survivedGap G c i j) * ENNReal.ofReal (b i) :=
        ENNReal.tsum_comm
    _ = ∑' i : ℕ, (∑' j : ℕ, μ (survivedGap G c i j)) * ENNReal.ofReal (b i) := by
        exact tsum_congr fun i => ENNReal.tsum_mul_right

noncomputable def occConstOf (ρ vmin : ℝ) : ℝ := (1 / vmin + 1) / ρ

theorem IsGaussianWalk.tsum_measure_survivedGap_le_occConstOf (h : IsGaussianWalk G v μ) (c : ℝ)
    {vmin : ℝ} (hvmin : 0 < vmin) (hlo : ∀ m, vmin ≤ (v m : ℝ)) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ENNReal.ofReal ρ ≤ gaussianReal 0 1 (Set.Ioi 1)) (i : ℕ) :
    ∑' j, μ (survivedGap G c i j) ≤ ENNReal.ofReal (occConstOf ρ vmin * ((i : ℝ) + 1) ^ 2) := by
  refine le_trans (h.tsum_measure_survivedGap_le_of c (one_le_blockLen hvmin i) hρ0 hρ
    (fun s => blockVar_lower hvmin hlo i s)) ?_
  have hT : (blockLen vmin i : ℝ) ≤ (1 / vmin + 1) * ((i : ℝ) + 1) ^ 2 := by
    have hup := (blockLen_bounds hvmin i).2
    have hone : (1 : ℝ) ≤ ((i : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) i]
    have he : (1 / vmin + 1) * ((i : ℝ) + 1) ^ 2
        = ((i : ℝ) + 1) ^ 2 / vmin + ((i : ℝ) + 1) ^ 2 := by ring
    rw [he]
    linarith
  have hreal : (blockLen vmin i : ℝ) / ρ ≤ occConstOf ρ vmin * ((i : ℝ) + 1) ^ 2 := by
    rw [occConstOf, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hρ0]
    exact hT
  calc (blockLen vmin i : ℝ≥0∞) * (ENNReal.ofReal ρ)⁻¹
      = ENNReal.ofReal ((blockLen vmin i : ℝ) / ρ) := by
        rw [ENNReal.ofReal_div_of_pos hρ0, ENNReal.ofReal_natCast, div_eq_mul_inv]
    _ ≤ ENNReal.ofReal (occConstOf ρ vmin * ((i : ℝ) + 1) ^ 2) := ENNReal.ofReal_le_ofReal hreal

lemma hasSum_succ_sq_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun i : ℕ => ((i : ℝ) + 1) ^ 2 * r ^ i) ((1 + r) / (1 - r) ^ 3) := by
  have hr : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 hr
  have h1 := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hr
  have h := (h2.mul_left 2).sub h1
  have hne : (1 - r) ≠ 0 := by linarith
  have hfun : (fun i : ℕ => ((i : ℝ) + 1) ^ 2 * r ^ i)
      = fun i : ℕ => 2 * ((((i + 2).choose 2 : ℕ) : ℝ) * r ^ i)
          - (((i + 1).choose 1 : ℕ) : ℝ) * r ^ i := by
    funext i
    rw [Nat.cast_choose_two, Nat.choose_one_right]
    push_cast
    ring
  have hval : (1 + r) / (1 - r) ^ 3
      = 2 * (1 / (1 - r) ^ (2 + 1)) - 1 / (1 - r) ^ (1 + 1) := by
    field_simp
    ring
  rw [hfun, hval]
  exact h

noncomputable def overshootConstMgf (vmin vmax : ℝ) : ℝ :=
  8 * (1 / vmin + 1) * (rexp 1 * √vmax / 2)
    * ((1 + rexp (-(2 / √vmax))) / (1 - rexp (-(2 / √vmax))) ^ 3)

lemma overshootConstMgf_nonneg {vmin vmax : ℝ} (hvmin : 0 < vmin) :
    0 ≤ overshootConstMgf vmin vmax := by
  have hr1 : rexp (-(2 / √vmax)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg zero_le_two (Real.sqrt_nonneg _)))
  have h1 : 0 ≤ 1 - rexp (-(2 / √vmax)) := by linarith
  rw [overshootConstMgf]
  have : 0 < 1 / vmin + 1 := by positivity
  positivity

theorem IsGaussianWalk.lintegral_overshoot_le_mgf (h : IsGaussianWalk G v μ) {c : ℝ}
    (hc : 0 ≤ c) {vmin vmax : ℝ} (hvmin : 0 < vmin) (hlo : ∀ m, vmin ≤ (v m : ℝ))
    (hhi : ∀ m, (v m : ℝ) ≤ vmax) (m : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (overshoot G c m ω) ∂μ
      ≤ ENNReal.ofReal (overshootConstMgf vmin vmax) := by
  have hvmax : 0 < vmax := lt_of_lt_of_le hvmin (le_trans (hlo 0) (hhi 0))
  have hs : 0 < √vmax := Real.sqrt_pos.2 hvmax
  set r := rexp (-(2 / √vmax)) with hrdef
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (div_pos two_pos hs))
  have hsum := hasSum_succ_sq_mul_pow hr0 hr1
  set C := 8 * (1 / vmin + 1) * (rexp 1 * √vmax / 2) with hCdef
  have hC : 0 ≤ C := by
    have : 0 < 1 / vmin + 1 := by positivity
    positivity
  have hterm : ∀ i : ℕ, occConstOf (1 / 8) vmin * ((i : ℝ) + 1) ^ 2 * bandBoundMgf vmax i
      = C * (((i : ℝ) + 1) ^ 2 * r ^ i) := by
    intro i
    rw [occConstOf, bandBoundMgf, hCdef, hrdef]
    ring
  have hocc0 : ∀ i : ℕ, 0 ≤ occConstOf (1 / 8) vmin * ((i : ℝ) + 1) ^ 2 := fun i => by
    rw [occConstOf]
    have : 0 < 1 / vmin + 1 := by positivity
    positivity
  refine le_trans (h.lintegral_overshoot_le_tsum_of hc
    (fun j i => integral_posPart_sub_le_bandBoundMgf hvmax (hhi j) i) m) ?_
  calc ∑' i : ℕ, (∑' j : ℕ, μ (survivedGap G c i j)) * ENNReal.ofReal (bandBoundMgf vmax i)
      ≤ ∑' i : ℕ, ENNReal.ofReal (occConstOf (1 / 8) vmin * ((i : ℝ) + 1) ^ 2)
          * ENNReal.ofReal (bandBoundMgf vmax i) :=
        ENNReal.tsum_le_tsum fun i => by
          gcongr
          exact h.tsum_measure_survivedGap_le_occConstOf c hvmin hlo (by norm_num)
            le_measure_Ioi_one_gaussianReal_eighth i
    _ = ∑' i : ℕ, ENNReal.ofReal (C * (((i : ℝ) + 1) ^ 2 * r ^ i)) :=
        tsum_congr fun i => by
          rw [← ENNReal.ofReal_mul (hocc0 i), hterm]
    _ = ENNReal.ofReal (∑' i : ℕ, C * (((i : ℝ) + 1) ^ 2 * r ^ i)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) (hsum.summable.mul_left C)).symm
    _ = ENNReal.ofReal (overshootConstMgf vmin vmax) := by
        rw [tsum_mul_left, hsum.tsum_eq, overshootConstMgf, hCdef, hrdef]

theorem IsGaussianWalk.barrierProb_le_of_comparable_mgf (h : IsGaussianWalk G v μ) {c : ℝ}
    (hc : 0 ≤ c) {vmin vmax : ℝ} (hv : VarBracket v vmin vmax) {n : ℕ} (hn : 1 ≤ n) :
    barrierProb μ G c n
      ≤ (√3 + 5 * ((c + 1) / √(2 * π * vmin)
          + overshootConstMgf vmin vmax / √(π * vmin))) / √n :=
  h.barrierProb_le hc hv.pos hv.lo (overshootConstMgf_nonneg hv.pos)
    (fun m => h.lintegral_overshoot_le_mgf hc hv.pos hv.lo hv.hi m) hn

universe u

lemma barrierProb_mono (G : ℕ → Ω → ℝ) {c c' : ℝ} (hcc : c ≤ c') (n : ℕ) :
    barrierProb μ G c n ≤ barrierProb μ G c' n :=
  ENNReal.toReal_mono (measure_ne_top μ _)
    (measure_mono fun _ hω j hj => (hω j hj).trans hcc)

theorem IsGaussianWalk.le_barrierProb (h : IsGaussianWalk G v μ) {n : ℕ}
    (hV : (∑ m ∈ Finset.range n, v m) ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    2 * c * rexp (-c ^ 2 / (2 * (∑ m ∈ Finset.range n, v m : ℝ≥0)))
        / √(2 * π * (∑ m ∈ Finset.range n, v m : ℝ≥0))
      ≤ barrierProb μ G c n :=
  (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).1 (h.le_measure_forall_le hV hc)

end RMF
end HarperUnit26

/- Source: RMF.Analysis.Lindeberg -/
section HarperUnit27
open Set

namespace RMF

lemma abs_sub_taylor2_le {h h₁ h₂ h₃ : ℝ → ℝ} {K : ℝ}
    (hd : ∀ x, HasDerivAt h (h₁ x) x) (hd₁ : ∀ x, HasDerivAt h₁ (h₂ x) x)
    (hd₂ : ∀ x, HasDerivAt h₂ (h₃ x) x) (hK : ∀ x, |h₃ x| ≤ K) :
    |h 1 - h 0 - h₁ 0 - h₂ 0 / 2| ≤ K := by
  have hK0 : (0 : ℝ) ≤ K := le_trans (abs_nonneg _) (hK 0)
  have hdR₁ : ∀ x, HasDerivAt (fun s : ℝ => h₁ s - h₁ 0 - s * h₂ 0) (h₂ x - h₂ 0) x := fun x =>
    (((hd₁ x).sub_const (h₁ 0)).sub ((hasDerivAt_id x).mul_const (h₂ 0))).congr_deriv (by ring)
  have hdR : ∀ x, HasDerivAt (fun s : ℝ => h s - h 0 - s * h₁ 0 - s ^ 2 / 2 * h₂ 0)
      (h₁ x - h₁ 0 - x * h₂ 0) x := fun x => by
    have hx2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2 * h₂ 0) (x * h₂ 0) x :=
      (((hasDerivAt_pow 2 x).div_const 2).mul_const (h₂ 0)).congr_deriv (by push_cast; ring)
    exact ((((hd x).sub_const (h 0)).sub ((hasDerivAt_id x).mul_const (h₁ 0))).sub
      hx2).congr_deriv (by ring)
  
  have b₂ : ∀ x ∈ Icc (0 : ℝ) 1, |h₂ x - h₂ 0| ≤ K := by
    intro x hx
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := h₂) (f' := h₃) (C := K)
      (fun y _ => (hd₂ y).hasDerivWithinAt) (fun y _ => by simpa using hK y) x hx
    simp only [Real.norm_eq_abs, sub_zero] at hmv
    nlinarith [hx.1, hx.2, abs_nonneg (h₂ x - h₂ 0)]
  have b₁ : ∀ x ∈ Icc (0 : ℝ) 1, |h₁ x - h₁ 0 - x * h₂ 0| ≤ K := by
    intro x hx
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun s : ℝ => h₁ s - h₁ 0 - s * h₂ 0) (f' := fun s => h₂ s - h₂ 0) (C := K)
      (fun y _ => (hdR₁ y).hasDerivWithinAt)
      (fun y hy => by simpa using b₂ y (Ico_subset_Icc_self hy)) x hx
    simp only [Real.norm_eq_abs, sub_self, zero_mul, sub_zero] at hmv
    nlinarith [hx.1, hx.2, abs_nonneg (h₁ x - h₁ 0 - x * h₂ 0)]
  have b₀ := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s : ℝ => h s - h 0 - s * h₁ 0 - s ^ 2 / 2 * h₂ 0)
    (f' := fun s => h₁ s - h₁ 0 - s * h₂ 0) (C := K)
    (fun y _ => (hdR y).hasDerivWithinAt)
    (fun y hy => by simpa using b₁ y (Ico_subset_Icc_self hy)) 1 (by norm_num)
  simp only [Real.norm_eq_abs, sub_self, zero_mul, sub_zero, one_mul, one_pow] at b₀
  have hform : |h 1 - h 0 - h₁ 0 - h₂ 0 / 2|
      = |h 1 - h 0 - h₁ 0 - 1 / 2 * h₂ 0 - (0 - 0 ^ 2 / 2 * h₂ 0)| := by congr 1; ring
  rw [hform]
  linarith [b₀]

lemma hasDerivAt_affine_comp {F F' : ℝ → ℝ} (hF : ∀ y, HasDerivAt F (F' y) y) (a α s : ℝ) :
    HasDerivAt (fun t : ℝ => F (a + t * α)) (F' (a + s * α) * α) s := by
  have hin : HasDerivAt (fun t : ℝ => a + t * α) α s := by
    simpa using ((hasDerivAt_id s).mul_const α).const_add a
  exact HasDerivAt.comp s (hF (a + s * α)) hin

theorem abs_taylor2_prod_le {f f₁ f₂ f₃ g g₁ g₂ g₃ : ℝ → ℝ} {M₀ M₁ M₂ M₃ N₀ N₁ N₂ N₃ : ℝ}
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (hf₂ : ∀ x, HasDerivAt f₂ (f₃ x) x)
    (hg : ∀ x, HasDerivAt g (g₁ x) x) (hg₁ : ∀ x, HasDerivAt g₁ (g₂ x) x)
    (hg₂ : ∀ x, HasDerivAt g₂ (g₃ x) x)
    (hM₀ : ∀ x, |f x| ≤ M₀) (hM₁ : ∀ x, |f₁ x| ≤ M₁) (hM₂ : ∀ x, |f₂ x| ≤ M₂)
    (hM₃ : ∀ x, |f₃ x| ≤ M₃)
    (hN₀ : ∀ x, |g x| ≤ N₀) (hN₁ : ∀ x, |g₁ x| ≤ N₁) (hN₂ : ∀ x, |g₂ x| ≤ N₂)
    (hN₃ : ∀ x, |g₃ x| ≤ N₃) (a b α β : ℝ) :
    |f (a + α) * g (b + β) - f a * g b
        - (f₁ a * α * g b + f a * (g₁ b * β))
        - (f₂ a * α * α * g b + 2 * (f₁ a * α * (g₁ b * β)) + f a * (g₂ b * β * β)) / 2|
      ≤ M₃ * N₀ * |α| ^ 3 + 3 * (M₂ * N₁) * (|α| ^ 2 * |β|)
        + 3 * (M₁ * N₂) * (|α| * |β| ^ 2) + M₀ * N₃ * |β| ^ 3 := by
  have hM₀0 : (0 : ℝ) ≤ M₀ := le_trans (abs_nonneg _) (hM₀ 0)
  have hM₁0 : (0 : ℝ) ≤ M₁ := le_trans (abs_nonneg _) (hM₁ 0)
  have hM₂0 : (0 : ℝ) ≤ M₂ := le_trans (abs_nonneg _) (hM₂ 0)
  have hM₃0 : (0 : ℝ) ≤ M₃ := le_trans (abs_nonneg _) (hM₃ 0)
  have hN₀0 : (0 : ℝ) ≤ N₀ := le_trans (abs_nonneg _) (hN₀ 0)
  have hN₁0 : (0 : ℝ) ≤ N₁ := le_trans (abs_nonneg _) (hN₁ 0)
  have hN₂0 : (0 : ℝ) ≤ N₂ := le_trans (abs_nonneg _) (hN₂ 0)
  have hN₃0 : (0 : ℝ) ≤ N₃ := le_trans (abs_nonneg _) (hN₃ 0)
  
  have hdA₀ : ∀ s : ℝ, HasDerivAt (fun t : ℝ => f (a + t * α))
      (f₁ (a + s * α) * α) s := fun s => hasDerivAt_affine_comp hf a α s
  have hdA₁ : ∀ s : ℝ, HasDerivAt (fun t : ℝ => f₁ (a + t * α) * α)
      (f₂ (a + s * α) * α * α) s := fun s =>
    ((hasDerivAt_affine_comp hf₁ a α s).mul_const α)
  have hdA₂ : ∀ s : ℝ, HasDerivAt (fun t : ℝ => f₂ (a + t * α) * α * α)
      (f₃ (a + s * α) * α * α * α) s := fun s =>
    (((hasDerivAt_affine_comp hf₂ a α s).mul_const α).mul_const α)
  have hdB₀ : ∀ s : ℝ, HasDerivAt (fun t : ℝ => g (b + t * β))
      (g₁ (b + s * β) * β) s := fun s => hasDerivAt_affine_comp hg b β s
  have hdB₁ : ∀ s : ℝ, HasDerivAt (fun t : ℝ => g₁ (b + t * β) * β)
      (g₂ (b + s * β) * β * β) s := fun s =>
    ((hasDerivAt_affine_comp hg₁ b β s).mul_const β)
  have hdB₂ : ∀ s : ℝ, HasDerivAt (fun t : ℝ => g₂ (b + t * β) * β * β)
      (g₃ (b + s * β) * β * β * β) s := fun s =>
    (((hasDerivAt_affine_comp hg₂ b β s).mul_const β).mul_const β)
  
  have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ => f (a + t * α) * g (b + t * β))
      (f₁ (a + s * α) * α * g (b + s * β) + f (a + s * α) * (g₁ (b + s * β) * β)) s :=
    fun s => (hdA₀ s).mul (hdB₀ s)
  have hd₁ : ∀ s : ℝ, HasDerivAt
      (fun t : ℝ => f₁ (a + t * α) * α * g (b + t * β) + f (a + t * α) * (g₁ (b + t * β) * β))
      (f₂ (a + s * α) * α * α * g (b + s * β)
        + 2 * (f₁ (a + s * α) * α * (g₁ (b + s * β) * β))
        + f (a + s * α) * (g₂ (b + s * β) * β * β)) s := fun s =>
    (((hdA₁ s).mul (hdB₀ s)).add ((hdA₀ s).mul (hdB₁ s))).congr_deriv (by ring)
  have hd₂ : ∀ s : ℝ, HasDerivAt
      (fun t : ℝ => f₂ (a + t * α) * α * α * g (b + t * β)
        + 2 * (f₁ (a + t * α) * α * (g₁ (b + t * β) * β))
        + f (a + t * α) * (g₂ (b + t * β) * β * β))
      (f₃ (a + s * α) * α * α * α * g (b + s * β)
        + 3 * (f₂ (a + s * α) * α * α * (g₁ (b + s * β) * β))
        + 3 * (f₁ (a + s * α) * α * (g₂ (b + s * β) * β * β))
        + f (a + s * α) * (g₃ (b + s * β) * β * β * β)) s := fun s =>
    ((((hdA₂ s).mul (hdB₀ s)).add (((hdA₁ s).mul (hdB₁ s)).const_mul 2)).add
      ((hdA₀ s).mul (hdB₂ s))).congr_deriv (by ring)
  
  have hK : ∀ s : ℝ, |f₃ (a + s * α) * α * α * α * g (b + s * β)
      + 3 * (f₂ (a + s * α) * α * α * (g₁ (b + s * β) * β))
      + 3 * (f₁ (a + s * α) * α * (g₂ (b + s * β) * β * β))
      + f (a + s * α) * (g₃ (b + s * β) * β * β * β)|
      ≤ M₃ * N₀ * |α| ^ 3 + 3 * (M₂ * N₁) * (|α| ^ 2 * |β|)
        + 3 * (M₁ * N₂) * (|α| * |β| ^ 2) + M₀ * N₃ * |β| ^ 3 := by
    intro s
    have e₁ : |f₃ (a + s * α) * α * α * α * g (b + s * β)| ≤ M₃ * N₀ * |α| ^ 3 := by
      simp only [abs_mul]
      calc |f₃ (a + s * α)| * |α| * |α| * |α| * |g (b + s * β)|
          ≤ M₃ * |α| * |α| * |α| * N₀ := by gcongr <;> [exact hM₃ _; exact hN₀ _]
        _ = M₃ * N₀ * |α| ^ 3 := by ring
    have e₂ : |3 * (f₂ (a + s * α) * α * α * (g₁ (b + s * β) * β))|
        ≤ 3 * (M₂ * N₁) * (|α| ^ 2 * |β|) := by
      simp only [abs_mul]
      calc |(3 : ℝ)| * (|f₂ (a + s * α)| * |α| * |α| * (|g₁ (b + s * β)| * |β|))
          ≤ |(3 : ℝ)| * (M₂ * |α| * |α| * (N₁ * |β|)) := by
            gcongr <;> [exact hM₂ _; exact hN₁ _]
        _ = 3 * (M₂ * N₁) * (|α| ^ 2 * |β|) := by
            rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; ring
    have e₃ : |3 * (f₁ (a + s * α) * α * (g₂ (b + s * β) * β * β))|
        ≤ 3 * (M₁ * N₂) * (|α| * |β| ^ 2) := by
      simp only [abs_mul]
      calc |(3 : ℝ)| * (|f₁ (a + s * α)| * |α| * (|g₂ (b + s * β)| * |β| * |β|))
          ≤ |(3 : ℝ)| * (M₁ * |α| * (N₂ * |β| * |β|)) := by
            gcongr <;> [exact hM₁ _; exact hN₂ _]
        _ = 3 * (M₁ * N₂) * (|α| * |β| ^ 2) := by
            rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; ring
    have e₄ : |f (a + s * α) * (g₃ (b + s * β) * β * β * β)| ≤ M₀ * N₃ * |β| ^ 3 := by
      simp only [abs_mul]
      calc |f (a + s * α)| * (|g₃ (b + s * β)| * |β| * |β| * |β|)
          ≤ M₀ * (N₃ * |β| * |β| * |β|) := by gcongr <;> [exact hM₀ _; exact hN₃ _]
        _ = M₀ * N₃ * |β| ^ 3 := by ring
    refine le_trans (abs_add_le _ _) ?_
    refine le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_
    refine le_trans (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) ?_
    linarith
  have key := abs_sub_taylor2_le hd hd₁ hd₂ hK
  simp only [zero_mul, add_zero, one_mul] at key
  convert key using 2

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma integral_prefix_mul_summand {V : Ω → ℝ × ℝ × ℝ} {Z : Ω → ℝ × ℝ}
    (hind : IndepFun V Z μ) {Φ : ℝ × ℝ × ℝ → ℝ} {m : ℝ × ℝ → ℝ}
    (hΦ : Measurable Φ) (hm : Measurable m) (hV : Measurable V) (hZ : Measurable Z) :
    ∫ ω, Φ (V ω) * m (Z ω) ∂μ = (∫ ω, Φ (V ω) ∂μ) * ∫ ω, m (Z ω) ∂μ :=
  (hind.comp hΦ hm).integral_fun_mul_eq_mul_integral
    ((hΦ.comp hV).aestronglyMeasurable) ((hm.comp hZ).aestronglyMeasurable)

lemma abs_integral_sub_le_of_integral_eq {F G DF DG TF TG : Ω → ℝ}
    (hF : ∀ ω, |F ω - DF ω| ≤ TF ω) (hG : ∀ ω, |G ω - DG ω| ≤ TG ω)
    (hD : ∫ ω, DF ω ∂μ = ∫ ω, DG ω ∂μ)
    (hFi : Integrable F μ) (hGi : Integrable G μ)
    (hDFi : Integrable DF μ) (hDGi : Integrable DG μ)
    (hTFi : Integrable TF μ) (hTGi : Integrable TG μ) :
    |(∫ ω, F ω ∂μ) - ∫ ω, G ω ∂μ| ≤ (∫ ω, TF ω ∂μ) + ∫ ω, TG ω ∂μ := by
  have e1 : (∫ ω, F ω ∂μ) - ∫ ω, G ω ∂μ
      = (∫ ω, (F ω - DF ω) ∂μ) - ∫ ω, (G ω - DG ω) ∂μ := by
    rw [integral_sub hFi hDFi, integral_sub hGi hDGi, hD]; ring
  have h1 : |∫ ω, (F ω - DF ω) ∂μ| ≤ ∫ ω, TF ω ∂μ :=
    le_trans (abs_integral_le_integral_abs)
      (integral_mono (hFi.sub hDFi).abs hTFi (fun ω => hF ω))
  have h2 : |∫ ω, (G ω - DG ω) ∂μ| ≤ ∫ ω, TG ω ∂μ :=
    le_trans (abs_integral_le_integral_abs)
      (integral_mono (hGi.sub hDGi).abs hTGi (fun ω => hG ω))
  rw [e1]
  have htri := abs_add_le (∫ ω, (F ω - DF ω) ∂μ) (-∫ ω, (G ω - DG ω) ∂μ)
  rw [← sub_eq_add_neg, abs_neg] at htri
  linarith

lemma integral_sum_indep_eq {ι : Type*} [Fintype ι]
    {V : Ω → ℝ × ℝ × ℝ} {X Y : Ω → ℝ × ℝ} {Φ : ι → ℝ × ℝ × ℝ → ℝ} {m : ι → ℝ × ℝ → ℝ}
    (hindX : IndepFun V X μ) (hindY : IndepFun V Y μ)
    (hV : Measurable V) (hX : Measurable X) (hY : Measurable Y)
    (hΦ : ∀ i, Measurable (Φ i)) (hm : ∀ i, Measurable (m i))
    (hmom : ∀ i, ∫ ω, m i (X ω) ∂μ = ∫ ω, m i (Y ω) ∂μ)
    (hiX : ∀ i, Integrable (fun ω => Φ i (V ω) * m i (X ω)) μ)
    (hiY : ∀ i, Integrable (fun ω => Φ i (V ω) * m i (Y ω)) μ) :
    ∫ ω, ∑ i, Φ i (V ω) * m i (X ω) ∂μ = ∫ ω, ∑ i, Φ i (V ω) * m i (Y ω) ∂μ := by
  rw [integral_finsetSum _ (fun i _ => hiX i), integral_finsetSum _ (fun i _ => hiY i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_prefix_mul_summand hindX (hΦ i) (hm i) hV hX,
    integral_prefix_mul_summand hindY (hΦ i) (hm i) hV hY, hmom i]

def quadMonomial : Fin 5 → ℝ × ℝ → ℝ
  | 0 => fun z => z.1
  | 1 => fun z => z.2
  | 2 => fun z => z.1 * z.1
  | 3 => fun z => z.1 * z.2
  | 4 => fun z => z.2 * z.2

lemma measurable_quadMonomial (i : Fin 5) : Measurable (quadMonomial i) := by
  fin_cases i <;> simp only [quadMonomial] <;> fun_prop

noncomputable def taylorCoeff (f f₁ f₂ g g₁ g₂ : ℝ → ℝ) : Fin 5 → ℝ × ℝ × ℝ → ℝ
  | 0 => fun p => p.1 * (f₁ p.2.1 * g p.2.2)
  | 1 => fun p => p.1 * (f p.2.1 * g₁ p.2.2)
  | 2 => fun p => p.1 * (f₂ p.2.1 * g p.2.2) / 2
  | 3 => fun p => p.1 * (f₁ p.2.1 * g₁ p.2.2)
  | 4 => fun p => p.1 * (f p.2.1 * g₂ p.2.2) / 2

def lindebergBound (M₀ M₁ M₂ M₃ N₀ N₁ N₂ N₃ : ℝ) (z : ℝ × ℝ) : ℝ :=
  M₃ * N₀ * |z.1| ^ 3 + 3 * (M₂ * N₁) * (|z.1| ^ 2 * |z.2|)
    + 3 * (M₁ * N₂) * (|z.1| * |z.2| ^ 2) + M₀ * N₃ * |z.2| ^ 3

theorem abs_integral_swap_le [IsProbabilityMeasure μ]
    {f f₁ f₂ f₃ g g₁ g₂ g₃ : ℝ → ℝ} {M₀ M₁ M₂ M₃ N₀ N₁ N₂ N₃ : ℝ}
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (hf₂ : ∀ x, HasDerivAt f₂ (f₃ x) x)
    (hg : ∀ x, HasDerivAt g (g₁ x) x) (hg₁ : ∀ x, HasDerivAt g₁ (g₂ x) x)
    (hg₂ : ∀ x, HasDerivAt g₂ (g₃ x) x)
    (hM₀ : ∀ x, |f x| ≤ M₀) (hM₁ : ∀ x, |f₁ x| ≤ M₁) (hM₂ : ∀ x, |f₂ x| ≤ M₂)
    (hM₃ : ∀ x, |f₃ x| ≤ M₃)
    (hN₀ : ∀ x, |g x| ≤ N₀) (hN₁ : ∀ x, |g₁ x| ≤ N₁) (hN₂ : ∀ x, |g₂ x| ≤ N₂)
    (hN₃ : ∀ x, |g₃ x| ≤ N₃)
    {C U₁ U₂ : Ω → ℝ} {X Y : Ω → ℝ × ℝ}
    (hC0 : ∀ ω, 0 ≤ C ω) (hC1 : ∀ ω, C ω ≤ 1)
    (hCm : Measurable C) (hU₁ : Measurable U₁) (hU₂ : Measurable U₂)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hindX : IndepFun (fun ω => (C ω, U₁ ω, U₂ ω)) X μ)
    (hindY : IndepFun (fun ω => (C ω, U₁ ω, U₂ ω)) Y μ)
    (hmX : ∀ i, Integrable (fun ω => quadMonomial i (X ω)) μ)
    (hmY : ∀ i, Integrable (fun ω => quadMonomial i (Y ω)) μ)
    (hmom : ∀ i, ∫ ω, quadMonomial i (X ω) ∂μ = ∫ ω, quadMonomial i (Y ω) ∂μ)
    (hTX : Integrable (fun ω => lindebergBound M₀ M₁ M₂ M₃ N₀ N₁ N₂ N₃ (X ω)) μ)
    (hTY : Integrable (fun ω => lindebergBound M₀ M₁ M₂ M₃ N₀ N₁ N₂ N₃ (Y ω)) μ) :
    |(∫ ω, C ω * (f (U₁ ω + (X ω).1) * g (U₂ ω + (X ω).2)) ∂μ)
        - ∫ ω, C ω * (f (U₁ ω + (Y ω).1) * g (U₂ ω + (Y ω).2)) ∂μ|
      ≤ (∫ ω, lindebergBound M₀ M₁ M₂ M₃ N₀ N₁ N₂ N₃ (X ω) ∂μ)
        + ∫ ω, lindebergBound M₀ M₁ M₂ M₃ N₀ N₁ N₂ N₃ (Y ω) ∂μ := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hf₁c : Continuous f₁ := continuous_iff_continuousAt.2 fun x => (hf₁ x).continuousAt
  have hf₂c : Continuous f₂ := continuous_iff_continuousAt.2 fun x => (hf₂ x).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have hg₁c : Continuous g₁ := continuous_iff_continuousAt.2 fun x => (hg₁ x).continuousAt
  have hg₂c : Continuous g₂ := continuous_iff_continuousAt.2 fun x => (hg₂ x).continuousAt
  have hV : Measurable (fun ω => (C ω, U₁ ω, U₂ ω)) := hCm.prodMk (hU₁.prodMk hU₂)
  have hM₀₀ : (0 : ℝ) ≤ M₀ := le_trans (abs_nonneg _) (hM₀ 0)
  have hM₁₀ : (0 : ℝ) ≤ M₁ := le_trans (abs_nonneg _) (hM₁ 0)
  have hM₂₀ : (0 : ℝ) ≤ M₂ := le_trans (abs_nonneg _) (hM₂ 0)
  have hN₀₀ : (0 : ℝ) ≤ N₀ := le_trans (abs_nonneg _) (hN₀ 0)
  have hN₁₀ : (0 : ℝ) ≤ N₁ := le_trans (abs_nonneg _) (hN₁ 0)
  have hN₂₀ : (0 : ℝ) ≤ N₂ := le_trans (abs_nonneg _) (hN₂ 0)
  have habsC : ∀ ω, |C ω| ≤ 1 := fun ω => by rw [abs_of_nonneg (hC0 ω)]; exact hC1 ω
  have hcoeffm : ∀ i, Measurable (taylorCoeff f f₁ f₂ g g₁ g₂ i) := by
    intro i; fin_cases i <;> simp only [taylorCoeff] <;> fun_prop
  
  have hcb : ∀ i, ∃ c : ℝ, ∀ ω, ‖taylorCoeff f f₁ f₂ g g₁ g₂ i (C ω, U₁ ω, U₂ ω)‖ ≤ c := by
    intro i
    fin_cases i
    · exact ⟨M₁ * N₀, fun ω => by
        simp only [taylorCoeff, Real.norm_eq_abs, abs_mul]
        calc |C ω| * (|f₁ (U₁ ω)| * |g (U₂ ω)|) ≤ 1 * (M₁ * N₀) := by
              gcongr <;> first | exact habsC _ | exact hM₁ _ | exact hN₀ _
          _ = M₁ * N₀ := by ring⟩
    · exact ⟨M₀ * N₁, fun ω => by
        simp only [taylorCoeff, Real.norm_eq_abs, abs_mul]
        calc |C ω| * (|f (U₁ ω)| * |g₁ (U₂ ω)|) ≤ 1 * (M₀ * N₁) := by
              gcongr <;> first | exact habsC _ | exact hM₀ _ | exact hN₁ _
          _ = M₀ * N₁ := by ring⟩
    · exact ⟨M₂ * N₀ / 2, fun ω => by
        simp only [taylorCoeff, Real.norm_eq_abs, abs_div, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        calc |C ω| * (|f₂ (U₁ ω)| * |g (U₂ ω)|) / 2 ≤ 1 * (M₂ * N₀) / 2 := by
              gcongr <;> first | exact habsC _ | exact hM₂ _ | exact hN₀ _
          _ = M₂ * N₀ / 2 := by ring⟩
    · exact ⟨M₁ * N₁, fun ω => by
        simp only [taylorCoeff, Real.norm_eq_abs, abs_mul]
        calc |C ω| * (|f₁ (U₁ ω)| * |g₁ (U₂ ω)|) ≤ 1 * (M₁ * N₁) := by
              gcongr <;> first | exact habsC _ | exact hM₁ _ | exact hN₁ _
          _ = M₁ * N₁ := by ring⟩
    · exact ⟨M₀ * N₂ / 2, fun ω => by
        simp only [taylorCoeff, Real.norm_eq_abs, abs_div, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        calc |C ω| * (|f (U₁ ω)| * |g₂ (U₂ ω)|) / 2 ≤ 1 * (M₀ * N₂) / 2 := by
              gcongr <;> first | exact habsC _ | exact hM₀ _ | exact hN₂ _
          _ = M₀ * N₂ / 2 := by ring⟩
  have hiX : ∀ i, Integrable (fun ω => taylorCoeff f f₁ f₂ g g₁ g₂ i (C ω, U₁ ω, U₂ ω)
      * quadMonomial i (X ω)) μ := fun i => by
    obtain ⟨c, hc⟩ := hcb i
    exact (hmX i).bdd_mul (((hcoeffm i).comp hV).aestronglyMeasurable)
      (Filter.Eventually.of_forall hc)
  have hiY : ∀ i, Integrable (fun ω => taylorCoeff f f₁ f₂ g g₁ g₂ i (C ω, U₁ ω, U₂ ω)
      * quadMonomial i (Y ω)) μ := fun i => by
    obtain ⟨c, hc⟩ := hcb i
    exact (hmY i).bdd_mul (((hcoeffm i).comp hV).aestronglyMeasurable)
      (Filter.Eventually.of_forall hc)
  
  have hbdd : ∀ (V₁ V₂ : Ω → ℝ), Measurable V₁ → Measurable V₂ →
      Integrable (fun ω => C ω * (f (V₁ ω) * g (V₂ ω))) μ := by
    intro V₁ V₂ h₁ h₂
    refine Integrable.mono' (integrable_const (M₀ * N₀))
      (by fun_prop) (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    calc |C ω| * (|f (V₁ ω)| * |g (V₂ ω)|) ≤ 1 * (M₀ * N₀) := by
          gcongr <;> first | exact habsC _ | exact hM₀ _ | exact hN₀ _
      _ = M₀ * N₀ := by ring
  have hFi := hbdd _ _ (hU₁.add (hXm.fst)) (hU₂.add (hXm.snd))
  have hGi := hbdd _ _ (hU₁.add (hYm.fst)) (hU₂.add (hYm.snd))
  have hbase := hbdd U₁ U₂ hU₁ hU₂
  
  have hDFi : Integrable (fun ω => C ω * (f (U₁ ω) * g (U₂ ω))
      + ∑ i, taylorCoeff f f₁ f₂ g g₁ g₂ i (C ω, U₁ ω, U₂ ω) * quadMonomial i (X ω)) μ :=
    hbase.add (integrable_finsetSum _ fun i _ => hiX i)
  have hDGi : Integrable (fun ω => C ω * (f (U₁ ω) * g (U₂ ω))
      + ∑ i, taylorCoeff f f₁ f₂ g g₁ g₂ i (C ω, U₁ ω, U₂ ω) * quadMonomial i (Y ω)) μ :=
    hbase.add (integrable_finsetSum _ fun i _ => hiY i)
  have hDeq : ∫ ω, (C ω * (f (U₁ ω) * g (U₂ ω))
        + ∑ i, taylorCoeff f f₁ f₂ g g₁ g₂ i (C ω, U₁ ω, U₂ ω) * quadMonomial i (X ω)) ∂μ
      = ∫ ω, (C ω * (f (U₁ ω) * g (U₂ ω))
        + ∑ i, taylorCoeff f f₁ f₂ g g₁ g₂ i (C ω, U₁ ω, U₂ ω) * quadMonomial i (Y ω)) ∂μ := by
    rw [integral_add hbase (integrable_finsetSum _ fun i _ => hiX i),
      integral_add hbase (integrable_finsetSum _ fun i _ => hiY i)]
    congr 1
    exact integral_sum_indep_eq hindX hindY hV hXm hYm hcoeffm measurable_quadMonomial hmom hiX hiY
  
  have hpt : ∀ (Z : Ω → ℝ × ℝ) (ω : Ω),
      |C ω * (f (U₁ ω + (Z ω).1) * g (U₂ ω + (Z ω).2))
        - (C ω * (f (U₁ ω) * g (U₂ ω))
          + ∑ i, taylorCoeff f f₁ f₂ g g₁ g₂ i (C ω, U₁ ω, U₂ ω) * quadMonomial i (Z ω))|
        ≤ lindebergBound M₀ M₁ M₂ M₃ N₀ N₁ N₂ N₃ (Z ω) := by
    intro Z ω
    have hcore := abs_taylor2_prod_le hf hf₁ hf₂ hg hg₁ hg₂ hM₀ hM₁ hM₂ hM₃ hN₀ hN₁ hN₂ hN₃
      (U₁ ω) (U₂ ω) (Z ω).1 (Z ω).2
    have hrw : C ω * (f (U₁ ω + (Z ω).1) * g (U₂ ω + (Z ω).2))
        - (C ω * (f (U₁ ω) * g (U₂ ω))
          + ∑ i, taylorCoeff f f₁ f₂ g g₁ g₂ i (C ω, U₁ ω, U₂ ω) * quadMonomial i (Z ω))
        = C ω * (f (U₁ ω + (Z ω).1) * g (U₂ ω + (Z ω).2) - f (U₁ ω) * g (U₂ ω)
            - (f₁ (U₁ ω) * (Z ω).1 * g (U₂ ω) + f (U₁ ω) * (g₁ (U₂ ω) * (Z ω).2))
            - (f₂ (U₁ ω) * (Z ω).1 * (Z ω).1 * g (U₂ ω)
              + 2 * (f₁ (U₁ ω) * (Z ω).1 * (g₁ (U₂ ω) * (Z ω).2))
              + f (U₁ ω) * (g₂ (U₂ ω) * (Z ω).2 * (Z ω).2)) / 2) := by
      simp only [Fin.sum_univ_five, taylorCoeff, quadMonomial]
      ring
    rw [hrw, abs_mul, abs_of_nonneg (hC0 ω)]
    have hb0 : (0 : ℝ) ≤ lindebergBound M₀ M₁ M₂ M₃ N₀ N₁ N₂ N₃ (Z ω) :=
      le_trans (abs_nonneg _) hcore
    calc C ω * |f (U₁ ω + (Z ω).1) * g (U₂ ω + (Z ω).2) - f (U₁ ω) * g (U₂ ω) - _ - _|
        ≤ 1 * lindebergBound M₀ M₁ M₂ M₃ N₀ N₁ N₂ N₃ (Z ω) := by
          gcongr
          · exact hC1 ω
          · exact hcore
      _ = lindebergBound M₀ M₁ M₂ M₃ N₀ N₁ N₂ N₃ (Z ω) := by ring
  exact abs_integral_sub_le_of_integral_eq (hpt X) (hpt Y) hDeq hFi hGi hDFi hDGi hTX hTY

theorem abs_integral_swap_le_one [IsProbabilityMeasure μ]
    {f f₁ f₂ f₃ : ℝ → ℝ} {M₀ M₁ M₂ M₃ : ℝ}
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (hf₂ : ∀ x, HasDerivAt f₂ (f₃ x) x)
    (hM₀ : ∀ x, |f x| ≤ M₀) (hM₁ : ∀ x, |f₁ x| ≤ M₁) (hM₂ : ∀ x, |f₂ x| ≤ M₂)
    (hM₃ : ∀ x, |f₃ x| ≤ M₃)
    {C U X Y : Ω → ℝ}
    (hC0 : ∀ ω, 0 ≤ C ω) (hC1 : ∀ ω, C ω ≤ 1)
    (hCm : Measurable C) (hU : Measurable U) (hXm : Measurable X) (hYm : Measurable Y)
    (hindX : IndepFun (fun ω => (C ω, U ω)) X μ)
    (hindY : IndepFun (fun ω => (C ω, U ω)) Y μ)
    (hX₁ : Integrable X μ) (hX₂ : Integrable (fun ω => X ω * X ω) μ)
    (hY₁ : Integrable Y μ) (hY₂ : Integrable (fun ω => Y ω * Y ω) μ)
    (hm₁ : ∫ ω, X ω ∂μ = ∫ ω, Y ω ∂μ)
    (hm₂ : ∫ ω, X ω * X ω ∂μ = ∫ ω, Y ω * Y ω ∂μ)
    (hTX : Integrable (fun ω => |X ω| ^ 3) μ) (hTY : Integrable (fun ω => |Y ω| ^ 3) μ) :
    |(∫ ω, C ω * f (U ω + X ω) ∂μ) - ∫ ω, C ω * f (U ω + Y ω) ∂μ|
      ≤ M₃ * ((∫ ω, |X ω| ^ 3 ∂μ) + ∫ ω, |Y ω| ^ 3 ∂μ) := by
  
  have hg : ∀ x : ℝ, HasDerivAt (fun _ : ℝ => (1:ℝ)) ((fun _ : ℝ => (0:ℝ)) x) x :=
    fun x => hasDerivAt_const x 1
  have hg₁ : ∀ x : ℝ, HasDerivAt (fun _ : ℝ => (0:ℝ)) ((fun _ : ℝ => (0:ℝ)) x) x :=
    fun x => hasDerivAt_const x 0
  have hN₀ : ∀ x : ℝ, |(1:ℝ)| ≤ 1 := fun _ => by norm_num
  have hN₁ : ∀ x : ℝ, |(0:ℝ)| ≤ 0 := fun _ => by norm_num
  have hindX' : IndepFun (fun ω => (C ω, U ω, (0:ℝ))) (fun ω => (X ω, (0:ℝ))) μ :=
    hindX.comp (φ := fun q : ℝ × ℝ => (q.1, q.2, (0:ℝ)))
      (ψ := fun x : ℝ => (x, (0:ℝ))) (by fun_prop) (by fun_prop)
  have hindY' : IndepFun (fun ω => (C ω, U ω, (0:ℝ))) (fun ω => (Y ω, (0:ℝ))) μ :=
    hindY.comp (φ := fun q : ℝ × ℝ => (q.1, q.2, (0:ℝ)))
      (ψ := fun x : ℝ => (x, (0:ℝ))) (by fun_prop) (by fun_prop)
  
  have hmon : ∀ (Z : Ω → ℝ), Integrable Z μ → Integrable (fun ω => Z ω * Z ω) μ →
      ∀ i, Integrable (fun ω => quadMonomial i (Z ω, (0:ℝ))) μ := by
    intro Z h₁ h₂ i
    fin_cases i <;> simp only [quadMonomial, mul_zero] <;>
      first | exact h₁ | exact h₂ | exact integrable_zero _ _ _
  have hmom : ∀ i, ∫ ω, quadMonomial i (X ω, (0:ℝ)) ∂μ
      = ∫ ω, quadMonomial i (Y ω, (0:ℝ)) ∂μ := by
    intro i
    fin_cases i <;> simp only [quadMonomial, mul_zero] <;>
      first | exact hm₁ | exact hm₂
  
  have hcollapse : ∀ (Z : Ω → ℝ),
      (fun ω => lindebergBound M₀ M₁ M₂ M₃ 1 0 0 0 (Z ω, (0:ℝ)))
        = fun ω => M₃ * |Z ω| ^ 3 := by
    intro Z
    funext ω
    simp only [lindebergBound, abs_zero]
    ring
  have hTX' : Integrable (fun ω => lindebergBound M₀ M₁ M₂ M₃ 1 0 0 0 (X ω, (0:ℝ))) μ := by
    rw [hcollapse]; exact hTX.const_mul M₃
  have hTY' : Integrable (fun ω => lindebergBound M₀ M₁ M₂ M₃ 1 0 0 0 (Y ω, (0:ℝ))) μ := by
    rw [hcollapse]; exact hTY.const_mul M₃
  have hIval : ∀ (Z : Ω → ℝ),
      (∫ ω, lindebergBound M₀ M₁ M₂ M₃ 1 0 0 0 (Z ω, (0:ℝ)) ∂μ) = M₃ * ∫ ω, |Z ω| ^ 3 ∂μ := by
    intro Z
    rw [hcollapse, integral_const_mul]
  have hkey := abs_integral_swap_le (μ := μ) hf hf₁ hf₂ hg hg₁ hg₁ hM₀ hM₁ hM₂ hM₃
    hN₀ hN₁ hN₁ hN₁ hC0 hC1 hCm hU measurable_const (hXm.prodMk measurable_const)
    (hYm.prodMk measurable_const) hindX' hindY' (hmon X hX₁ hX₂) (hmon Y hY₁ hY₂) hmom
    hTX' hTY'
  rw [hIval, hIval, ← mul_add] at hkey
  simpa using hkey

theorem abs_integral_telescope_le [IsProbabilityMeasure μ]
    {ι : Type*} {s : Finset ι}
    {f f₁ f₂ f₃ : ℝ → ℝ} {M₀ M₁ M₂ M₃ : ℝ}
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (hf₂ : ∀ x, HasDerivAt f₂ (f₃ x) x)
    (hM₀ : ∀ x, |f x| ≤ M₀) (hM₁ : ∀ x, |f₁ x| ≤ M₁) (hM₂ : ∀ x, |f₂ x| ≤ M₂)
    (hM₃ : ∀ x, |f₃ x| ≤ M₃)
    {C U : Ω → ℝ} {X Y : ι → Ω → ℝ}
    (hC0 : ∀ ω, 0 ≤ C ω) (hC1 : ∀ ω, C ω ≤ 1) (hCm : Measurable C) (hUm : Measurable U)
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ i, Measurable (Y i))
    (hX₁ : ∀ i ∈ s, Integrable (X i) μ)
    (hX₂ : ∀ i ∈ s, Integrable (fun ω => X i ω * X i ω) μ)
    (hY₁ : ∀ i ∈ s, Integrable (Y i) μ)
    (hY₂ : ∀ i ∈ s, Integrable (fun ω => Y i ω * Y i ω) μ)
    (hm₁ : ∀ i ∈ s, ∫ ω, X i ω ∂μ = ∫ ω, Y i ω ∂μ)
    (hm₂ : ∀ i ∈ s, ∫ ω, X i ω * X i ω ∂μ = ∫ ω, Y i ω * Y i ω ∂μ)
    (hTX : ∀ i ∈ s, Integrable (fun ω => |X i ω| ^ 3) μ)
    (hTY : ∀ i ∈ s, Integrable (fun ω => |Y i ω| ^ 3) μ)
    (hind : ∀ a ∈ s, ∀ t r : Finset ι, a ∉ t → a ∉ r →
      IndepFun (fun ω => (C ω, U ω + ((∑ i ∈ t, Y i ω) + ∑ i ∈ r, X i ω))) (X a) μ ∧
        IndepFun (fun ω => (C ω, U ω + ((∑ i ∈ t, Y i ω) + ∑ i ∈ r, X i ω))) (Y a) μ) :
    |(∫ ω, C ω * f (U ω + ∑ i ∈ s, X i ω) ∂μ)
        - ∫ ω, C ω * f (U ω + ∑ i ∈ s, Y i ω) ∂μ|
      ≤ M₃ * ∑ i ∈ s, ((∫ ω, |X i ω| ^ 3 ∂μ) + ∫ ω, |Y i ω| ^ 3 ∂μ) := by
  classical
  
  have key : ∀ r : Finset ι, r ⊆ s → ∀ t : Finset ι, Disjoint t r →
      |(∫ ω, C ω * f (U ω + ((∑ i ∈ t, Y i ω) + ∑ i ∈ r, X i ω)) ∂μ)
          - ∫ ω, C ω * f (U ω + ∑ i ∈ t ∪ r, Y i ω) ∂μ|
        ≤ M₃ * ∑ i ∈ r, ((∫ ω, |X i ω| ^ 3 ∂μ) + ∫ ω, |Y i ω| ^ 3 ∂μ) := by
    intro r
    induction r using Finset.induction_on with
    | empty => intro _ t _; simp
    | insert a r' ha ih =>
      intro hsub t hdisj
      have has : a ∈ s := hsub (Finset.mem_insert_self a r')
      have hr's : r' ⊆ s := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      have hta : a ∉ t := fun hmem =>
        Finset.disjoint_left.mp hdisj hmem (Finset.mem_insert_self a r')
      have htr' : Disjoint t r' := hdisj.mono_right (Finset.subset_insert a r')
      
      have hVm : Measurable (fun ω => U ω + ((∑ i ∈ t, Y i ω) + ∑ i ∈ r', X i ω)) :=
        hUm.add ((Finset.measurable_sum t fun i _ => hYm i).add
          (Finset.measurable_sum r' fun i _ => hXm i))
      have h1 := abs_integral_swap_le_one (μ := μ) hf hf₁ hf₂ hM₀ hM₁ hM₂ hM₃ hC0 hC1 hCm hVm
        (hXm a) (hYm a) (hind a has t r' hta ha).1 (hind a has t r' hta ha).2
        (hX₁ a has) (hX₂ a has) (hY₁ a has) (hY₂ a has) (hm₁ a has) (hm₂ a has)
        (hTX a has) (hTY a has)
      have h2 := ih hr's (insert a t) (by
        rw [Finset.disjoint_insert_left]
        exact ⟨ha, htr'⟩)
      
      have e1 : ∀ ω, U ω + ((∑ i ∈ t, Y i ω) + ∑ i ∈ insert a r', X i ω)
          = (U ω + ((∑ i ∈ t, Y i ω) + ∑ i ∈ r', X i ω)) + X a ω := by
        intro ω; rw [Finset.sum_insert ha]; ring
      have e2 : ∀ ω, U ω + ((∑ i ∈ insert a t, Y i ω) + ∑ i ∈ r', X i ω)
          = (U ω + ((∑ i ∈ t, Y i ω) + ∑ i ∈ r', X i ω)) + Y a ω := by
        intro ω; rw [Finset.sum_insert hta]; ring
      have e3 : insert a t ∪ r' = t ∪ insert a r' := by
        rw [Finset.insert_union, Finset.union_insert]
      simp only [e1]
      simp only [e2, e3] at h2
      rw [Finset.sum_insert ha, mul_add]
      exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)
  simpa using key s (subset_refl s) ∅ (Finset.disjoint_empty_left s)

theorem abs_integral_telescope_le_of_indep [IsProbabilityMeasure μ]
    {ι : Type*} {s : Finset ι}
    {f f₁ f₂ f₃ : ℝ → ℝ} {M₀ M₁ M₂ M₃ : ℝ}
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (hf₂ : ∀ x, HasDerivAt f₂ (f₃ x) x)
    (hM₀ : ∀ x, |f x| ≤ M₀) (hM₁ : ∀ x, |f₁ x| ≤ M₁) (hM₂ : ∀ x, |f₂ x| ≤ M₂)
    (hM₃ : ∀ x, |f₃ x| ≤ M₃)
    {X Y : ι → Ω → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ i, Measurable (Y i))
    (hX₁ : ∀ i ∈ s, Integrable (X i) μ)
    (hX₂ : ∀ i ∈ s, Integrable (fun ω => X i ω * X i ω) μ)
    (hY₁ : ∀ i ∈ s, Integrable (Y i) μ)
    (hY₂ : ∀ i ∈ s, Integrable (fun ω => Y i ω * Y i ω) μ)
    (hm₁ : ∀ i ∈ s, ∫ ω, X i ω ∂μ = ∫ ω, Y i ω ∂μ)
    (hm₂ : ∀ i ∈ s, ∫ ω, X i ω * X i ω ∂μ = ∫ ω, Y i ω * Y i ω ∂μ)
    (hTX : ∀ i ∈ s, Integrable (fun ω => |X i ω| ^ 3) μ)
    (hTY : ∀ i ∈ s, Integrable (fun ω => |Y i ω| ^ 3) μ)
    (hind : ∀ a ∈ s, ∀ t r : Finset ι, a ∉ t → a ∉ r →
      IndepFun (fun ω => (∑ i ∈ t, Y i ω) + ∑ i ∈ r, X i ω) (X a) μ ∧
        IndepFun (fun ω => (∑ i ∈ t, Y i ω) + ∑ i ∈ r, X i ω) (Y a) μ) :
    |(∫ ω, f (∑ i ∈ s, X i ω) ∂μ) - ∫ ω, f (∑ i ∈ s, Y i ω) ∂μ|
      ≤ M₃ * ∑ i ∈ s, ((∫ ω, |X i ω| ^ 3 ∂μ) + ∫ ω, |Y i ω| ^ 3 ∂μ) := by
  have hpair : ∀ (V W : Ω → ℝ), IndepFun V W μ →
      IndepFun (fun ω => ((1 : ℝ), (0 : ℝ) + V ω)) W μ := by
    intro V W h
    exact h.comp (φ := fun v : ℝ => ((1 : ℝ), (0 : ℝ) + v)) (ψ := id) (by fun_prop) measurable_id
  have h := abs_integral_telescope_le (μ := μ) (s := s) (C := fun _ => 1) (U := fun _ => 0)
    hf hf₁ hf₂ hM₀ hM₁ hM₂ hM₃ (fun _ => zero_le_one) (fun _ => le_rfl) measurable_const
    measurable_const hXm hYm hX₁ hX₂ hY₁ hY₂ hm₁ hm₂ hTX hTY
    (fun a has t r hat har =>
      ⟨hpair _ _ (hind a has t r hat har).1, hpair _ _ (hind a has t r hat har).2⟩)
  simpa using h

lemma abs_window_le_one (δ a b x : ℝ) : |window δ a b x| ≤ 1 := by
  rw [abs_of_nonneg (window_nonneg δ a b x)]
  exact window_le_one δ a b x

lemma hasDerivAt_window_deriv (δ a b x : ℝ) :
    HasDerivAt (window δ a b) (deriv (window δ a b) x) x := by
  rw [(hasDerivAt_window δ a b x).deriv]
  exact hasDerivAt_window δ a b x

lemma hasDerivAt_window_deriv2 (δ a b x : ℝ) :
    HasDerivAt (deriv (window δ a b)) (deriv (deriv (window δ a b)) x) x := by
  rw [(hasDerivAt_deriv_window δ a b x).deriv]
  exact hasDerivAt_deriv_window δ a b x

lemma hasDerivAt_window_deriv3 (δ a b x : ℝ) :
    HasDerivAt (deriv (deriv (window δ a b)))
      (deriv (deriv (deriv (window δ a b))) x) x := by
  rw [(hasDerivAt_deriv2_window δ a b x).deriv]
  exact hasDerivAt_deriv2_window δ a b x

lemma lindebergBound_window_le {δ : ℝ} (hδ : 0 < δ) (z : ℝ × ℝ) :
    lindebergBound 1 (35 / 8 / δ) (63 / δ ^ 2) (450 / δ ^ 3)
        1 (35 / 8 / δ) (63 / δ ^ 2) (450 / δ ^ 3) z
      ≤ 900 / δ ^ 3 * (|z.1| + |z.2|) ^ 3 := by
  have hd : (0 : ℝ) < δ ^ 3 := by positivity
  have h1 : (0 : ℝ) ≤ |z.1| := abs_nonneg _
  have h2 : (0 : ℝ) ≤ |z.2| := abs_nonneg _
  rw [lindebergBound, ← sub_nonneg]
  have key : 900 / δ ^ 3 * (|z.1| + |z.2|) ^ 3
      - (450 / δ ^ 3 * 1 * |z.1| ^ 3
          + 3 * (63 / δ ^ 2 * (35 / 8 / δ)) * (|z.1| ^ 2 * |z.2|)
          + 3 * (35 / 8 / δ * (63 / δ ^ 2)) * (|z.1| * |z.2| ^ 2)
          + 1 * (450 / δ ^ 3) * |z.2| ^ 3)
      = (450 * |z.1| ^ 3 + 14985 / 8 * (|z.1| ^ 2 * |z.2|)
          + 14985 / 8 * (|z.1| * |z.2| ^ 2) + 450 * |z.2| ^ 3) / δ ^ 3 := by
    field_simp
    ring
  rw [key]
  positivity

theorem abs_integral_swap_window_le [IsProbabilityMeasure μ]
    {δ a₁ b₁ a₂ b₂ : ℝ} (hδ : 0 < δ)
    {C U₁ U₂ : Ω → ℝ} {X Y : Ω → ℝ × ℝ}
    (hC0 : ∀ ω, 0 ≤ C ω) (hC1 : ∀ ω, C ω ≤ 1)
    (hCm : Measurable C) (hU₁ : Measurable U₁) (hU₂ : Measurable U₂)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hindX : IndepFun (fun ω => (C ω, U₁ ω, U₂ ω)) X μ)
    (hindY : IndepFun (fun ω => (C ω, U₁ ω, U₂ ω)) Y μ)
    (hmX : ∀ i, Integrable (fun ω => quadMonomial i (X ω)) μ)
    (hmY : ∀ i, Integrable (fun ω => quadMonomial i (Y ω)) μ)
    (hmom : ∀ i, ∫ ω, quadMonomial i (X ω) ∂μ = ∫ ω, quadMonomial i (Y ω) ∂μ)
    (hTX : Integrable (fun ω => lindebergBound 1 (35 / 8 / δ) (63 / δ ^ 2) (450 / δ ^ 3)
      1 (35 / 8 / δ) (63 / δ ^ 2) (450 / δ ^ 3) (X ω)) μ)
    (hTY : Integrable (fun ω => lindebergBound 1 (35 / 8 / δ) (63 / δ ^ 2) (450 / δ ^ 3)
      1 (35 / 8 / δ) (63 / δ ^ 2) (450 / δ ^ 3) (Y ω)) μ) :
    |(∫ ω, C ω * (window δ a₁ b₁ (U₁ ω + (X ω).1)
          * window δ a₂ b₂ (U₂ ω + (X ω).2)) ∂μ)
        - ∫ ω, C ω * (window δ a₁ b₁ (U₁ ω + (Y ω).1)
            * window δ a₂ b₂ (U₂ ω + (Y ω).2)) ∂μ|
      ≤ (∫ ω, lindebergBound 1 (35 / 8 / δ) (63 / δ ^ 2) (450 / δ ^ 3)
            1 (35 / 8 / δ) (63 / δ ^ 2) (450 / δ ^ 3) (X ω) ∂μ)
        + ∫ ω, lindebergBound 1 (35 / 8 / δ) (63 / δ ^ 2) (450 / δ ^ 3)
            1 (35 / 8 / δ) (63 / δ ^ 2) (450 / δ ^ 3) (Y ω) ∂μ :=
  abs_integral_swap_le
    (hasDerivAt_window_deriv δ a₁ b₁) (hasDerivAt_window_deriv2 δ a₁ b₁)
    (hasDerivAt_window_deriv3 δ a₁ b₁)
    (hasDerivAt_window_deriv δ a₂ b₂) (hasDerivAt_window_deriv2 δ a₂ b₂)
    (hasDerivAt_window_deriv3 δ a₂ b₂)
    (abs_window_le_one δ a₁ b₁) (abs_deriv_window_le hδ a₁ b₁)
    (abs_deriv2_window_le hδ a₁ b₁) (abs_deriv3_window_le hδ a₁ b₁)
    (abs_window_le_one δ a₂ b₂) (abs_deriv_window_le hδ a₂ b₂)
    (abs_deriv2_window_le hδ a₂ b₂) (abs_deriv3_window_le hδ a₂ b₂)
    hC0 hC1 hCm hU₁ hU₂ hXm hYm hindX hindY hmX hmY hmom hTX hTY

noncomputable def windowLindebergBound (δ : ℝ) (z : ℝ × ℝ) : ℝ :=
  lindebergBound 1 (35 / 8 / δ) (63 / δ ^ 2) (450 / δ ^ 3)
    1 (35 / 8 / δ) (63 / δ ^ 2) (450 / δ ^ 3) z

lemma windowLindebergBound_le {δ : ℝ} (hδ : 0 < δ) (z : ℝ × ℝ) :
    windowLindebergBound δ z ≤ 900 / δ ^ 3 * (|z.1| + |z.2|) ^ 3 :=
  lindebergBound_window_le hδ z

lemma measurable_window (δ a b : ℝ) : Measurable (window δ a b) :=
  (continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_window δ a b x).continuousAt).measurable

lemma measurable_windowLindebergBound (δ : ℝ) : Measurable (windowLindebergBound δ) := by
  unfold windowLindebergBound lindebergBound
  fun_prop

theorem abs_integral_telescope_window_le [IsProbabilityMeasure μ]
    {ι : Type*} {s : Finset ι} {δ a₁ b₁ a₂ b₂ : ℝ} (hδ : 0 < δ)
    {C U₁ U₂ : Ω → ℝ} {X Y : ι → Ω → ℝ × ℝ}
    (hC0 : ∀ ω, 0 ≤ C ω) (hC1 : ∀ ω, C ω ≤ 1) (hCm : Measurable C)
    (hU₁ : Measurable U₁) (hU₂ : Measurable U₂)
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ i, Measurable (Y i))
    (hmX : ∀ i ∈ s, ∀ j, Integrable (fun ω => quadMonomial j (X i ω)) μ)
    (hmY : ∀ i ∈ s, ∀ j, Integrable (fun ω => quadMonomial j (Y i ω)) μ)
    (hmom : ∀ i ∈ s, ∀ j, (∫ ω, quadMonomial j (X i ω) ∂μ)
      = ∫ ω, quadMonomial j (Y i ω) ∂μ)
    (hTX : ∀ i ∈ s, Integrable (fun ω => windowLindebergBound δ (X i ω)) μ)
    (hTY : ∀ i ∈ s, Integrable (fun ω => windowLindebergBound δ (Y i ω)) μ)
    (hind : ∀ a ∈ s, ∀ t r : Finset ι, a ∉ t → a ∉ r →
      IndepFun (fun ω => (C ω,
          U₁ ω + ((∑ i ∈ t, (Y i ω).1) + ∑ i ∈ r, (X i ω).1),
          U₂ ω + ((∑ i ∈ t, (Y i ω).2) + ∑ i ∈ r, (X i ω).2))) (X a) μ ∧
        IndepFun (fun ω => (C ω,
          U₁ ω + ((∑ i ∈ t, (Y i ω).1) + ∑ i ∈ r, (X i ω).1),
          U₂ ω + ((∑ i ∈ t, (Y i ω).2) + ∑ i ∈ r, (X i ω).2))) (Y a) μ) :
    |(∫ ω, C ω * (window δ a₁ b₁ (U₁ ω + ∑ i ∈ s, (X i ω).1)
            * window δ a₂ b₂ (U₂ ω + ∑ i ∈ s, (X i ω).2)) ∂μ)
        - ∫ ω, C ω * (window δ a₁ b₁ (U₁ ω + ∑ i ∈ s, (Y i ω).1)
            * window δ a₂ b₂ (U₂ ω + ∑ i ∈ s, (Y i ω).2)) ∂μ|
      ≤ ∑ i ∈ s, ((∫ ω, windowLindebergBound δ (X i ω) ∂μ)
          + ∫ ω, windowLindebergBound δ (Y i ω) ∂μ) := by
  classical
  have key : ∀ r : Finset ι, r ⊆ s → ∀ t : Finset ι, Disjoint t r →
      |(∫ ω, C ω * (window δ a₁ b₁ (U₁ ω + ((∑ i ∈ t, (Y i ω).1) + ∑ i ∈ r, (X i ω).1))
              * window δ a₂ b₂ (U₂ ω + ((∑ i ∈ t, (Y i ω).2) + ∑ i ∈ r, (X i ω).2))) ∂μ)
          - ∫ ω, C ω * (window δ a₁ b₁ (U₁ ω + ∑ i ∈ t ∪ r, (Y i ω).1)
              * window δ a₂ b₂ (U₂ ω + ∑ i ∈ t ∪ r, (Y i ω).2)) ∂μ|
        ≤ ∑ i ∈ r, ((∫ ω, windowLindebergBound δ (X i ω) ∂μ)
            + ∫ ω, windowLindebergBound δ (Y i ω) ∂μ) := by
    intro r
    induction r using Finset.induction_on with
    | empty => intro _ t _; simp
    | insert a r' ha ih =>
      intro hsub t hdisj
      have has : a ∈ s := hsub (Finset.mem_insert_self a r')
      have hr's : r' ⊆ s := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      have hta : a ∉ t := fun hmem =>
        Finset.disjoint_left.mp hdisj hmem (Finset.mem_insert_self a r')
      have htr' : Disjoint t r' := hdisj.mono_right (Finset.subset_insert a r')
      have hV₁ : Measurable fun ω => U₁ ω + ((∑ i ∈ t, (Y i ω).1) + ∑ i ∈ r', (X i ω).1) :=
        hU₁.add ((Finset.measurable_sum t fun i _ => (hYm i).fst).add
          (Finset.measurable_sum r' fun i _ => (hXm i).fst))
      have hV₂ : Measurable fun ω => U₂ ω + ((∑ i ∈ t, (Y i ω).2) + ∑ i ∈ r', (X i ω).2) :=
        hU₂.add ((Finset.measurable_sum t fun i _ => (hYm i).snd).add
          (Finset.measurable_sum r' fun i _ => (hXm i).snd))
      have h1 := abs_integral_swap_window_le (μ := μ) (δ := δ) (a₁ := a₁) (b₁ := b₁)
        (a₂ := a₂) (b₂ := b₂) hδ hC0 hC1 hCm hV₁ hV₂ (hXm a) (hYm a)
        (hind a has t r' hta ha).1 (hind a has t r' hta ha).2
        (hmX a has) (hmY a has) (hmom a has) (hTX a has) (hTY a has)
      have h2 := ih hr's (insert a t) (by
        rw [Finset.disjoint_insert_left]
        exact ⟨ha, htr'⟩)
      have e1 : ∀ ω, U₁ ω + ((∑ i ∈ t, (Y i ω).1) + ∑ i ∈ insert a r', (X i ω).1)
          = (U₁ ω + ((∑ i ∈ t, (Y i ω).1) + ∑ i ∈ r', (X i ω).1)) + (X a ω).1 := by
        intro ω; rw [Finset.sum_insert ha]; ring
      have e1' : ∀ ω, U₂ ω + ((∑ i ∈ t, (Y i ω).2) + ∑ i ∈ insert a r', (X i ω).2)
          = (U₂ ω + ((∑ i ∈ t, (Y i ω).2) + ∑ i ∈ r', (X i ω).2)) + (X a ω).2 := by
        intro ω; rw [Finset.sum_insert ha]; ring
      have e2 : ∀ ω, U₁ ω + ((∑ i ∈ insert a t, (Y i ω).1) + ∑ i ∈ r', (X i ω).1)
          = (U₁ ω + ((∑ i ∈ t, (Y i ω).1) + ∑ i ∈ r', (X i ω).1)) + (Y a ω).1 := by
        intro ω; rw [Finset.sum_insert hta]; ring
      have e2' : ∀ ω, U₂ ω + ((∑ i ∈ insert a t, (Y i ω).2) + ∑ i ∈ r', (X i ω).2)
          = (U₂ ω + ((∑ i ∈ t, (Y i ω).2) + ∑ i ∈ r', (X i ω).2)) + (Y a ω).2 := by
        intro ω; rw [Finset.sum_insert hta]; ring
      have e3 : insert a t ∪ r' = t ∪ insert a r' := by
        rw [Finset.insert_union, Finset.union_insert]
      simp only [e1, e1']
      simp only [e2, e2', e3] at h2
      rw [Finset.sum_insert ha]
      exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)
  simpa using key s (subset_refl s) ∅ (Finset.disjoint_empty_left s)

theorem abs_integral_telescope_window_le_of_indep [IsProbabilityMeasure μ]
    {ι : Type*} {s : Finset ι} {δ a₁ b₁ a₂ b₂ : ℝ} (hδ : 0 < δ)
    {X Y : ι → Ω → ℝ × ℝ}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ i, Measurable (Y i))
    (hmX : ∀ i ∈ s, ∀ j, Integrable (fun ω => quadMonomial j (X i ω)) μ)
    (hmY : ∀ i ∈ s, ∀ j, Integrable (fun ω => quadMonomial j (Y i ω)) μ)
    (hmom : ∀ i ∈ s, ∀ j, (∫ ω, quadMonomial j (X i ω) ∂μ)
      = ∫ ω, quadMonomial j (Y i ω) ∂μ)
    (hTX : ∀ i ∈ s, Integrable (fun ω => windowLindebergBound δ (X i ω)) μ)
    (hTY : ∀ i ∈ s, Integrable (fun ω => windowLindebergBound δ (Y i ω)) μ)
    (hind : ∀ a ∈ s, ∀ t r : Finset ι, a ∉ t → a ∉ r →
      IndepFun (fun ω => (((∑ i ∈ t, (Y i ω).1) + ∑ i ∈ r, (X i ω).1),
          ((∑ i ∈ t, (Y i ω).2) + ∑ i ∈ r, (X i ω).2))) (X a) μ ∧
        IndepFun (fun ω => (((∑ i ∈ t, (Y i ω).1) + ∑ i ∈ r, (X i ω).1),
          ((∑ i ∈ t, (Y i ω).2) + ∑ i ∈ r, (X i ω).2))) (Y a) μ) :
    |(∫ ω, window δ a₁ b₁ (∑ i ∈ s, (X i ω).1)
            * window δ a₂ b₂ (∑ i ∈ s, (X i ω).2) ∂μ)
        - ∫ ω, window δ a₁ b₁ (∑ i ∈ s, (Y i ω).1)
            * window δ a₂ b₂ (∑ i ∈ s, (Y i ω).2) ∂μ|
      ≤ ∑ i ∈ s, ((∫ ω, windowLindebergBound δ (X i ω) ∂μ)
          + ∫ ω, windowLindebergBound δ (Y i ω) ∂μ) := by
  have htriple : ∀ (V : Ω → ℝ × ℝ) (W : Ω → ℝ × ℝ), IndepFun V W μ →
      IndepFun (fun ω => ((1 : ℝ), (0 : ℝ) + (V ω).1, (0 : ℝ) + (V ω).2)) W μ := by
    intro V W h
    exact h.comp (φ := fun v : ℝ × ℝ => ((1 : ℝ), (0 : ℝ) + v.1, (0 : ℝ) + v.2))
      (ψ := id) (by fun_prop) measurable_id
  have h := abs_integral_telescope_window_le (μ := μ) (s := s) (C := fun _ => 1)
    (U₁ := fun _ => 0) (U₂ := fun _ => 0) (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
    hδ (fun _ => zero_le_one) (fun _ => le_rfl)
    measurable_const measurable_const measurable_const hXm hYm hmX hmY hmom hTX hTY
    (fun a has t r hat har =>
      ⟨htriple _ _ (hind a has t r hat har).1, htriple _ _ (hind a has t r hat har).2⟩)
  simpa using h

end RMF
end HarperUnit27

/- Source: RMF.InterpolationForRademacher -/
section HarperUnit28
open MeasureTheory
namespace RMF
variable {Ω : Type*} [MeasurableSpace Ω]
private lemma min_rpow_le_rpow_interpolation {z t t₁ t₂ : ℝ} (hz : 0 < z) (h1 : t₁ ≤ t) (h2 : t ≤ t₂) :
    min (z ^ t₁) (z ^ t₂) ≤ z ^ t := by
  rcases le_total 1 z with h | h
  · exact le_trans (min_le_left _ _) (Real.rpow_le_rpow_of_exponent_le h h1)
  · exact le_trans (min_le_right _ _) (Real.rpow_le_rpow_of_exponent_ge hz h h2)

lemma rpow_two_eq_sq (t : ℝ) : t ^ (2 : ℝ) = t ^ 2 := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

lemma le_integral_rpow_of_second_moment {S : Ω → ℂ} {μ : Measure Ω} {q M m : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hM : 1 ≤ M)
    (hbdd : ∀ᵐ ω ∂μ, ‖S ω‖ ≤ M)
    (hm : m ≤ ∫ ω, ‖S ω‖ ^ (2 : ℝ) ∂μ)
    (hint : Integrable (fun ω => ‖S ω‖ ^ (2 * q)) μ) :
    m / M ^ 2 ≤ ∫ ω, ‖S ω‖ ^ (2 * q) ∂μ := by
  have hM0 : (0 : ℝ) < M := by linarith
  have hM2 : M ^ (2 : ℝ) = M ^ 2 := rpow_two_eq_sq M
  have hptw : ∀ᵐ ω ∂μ, ‖S ω‖ ^ (2 : ℝ) ≤ M ^ 2 * ‖S ω‖ ^ (2 * q) := by
    filter_upwards [hbdd] with ω hω
    have hn := norm_nonneg (S ω)
    rcases eq_or_lt_of_le hn with h0 | h0
    · rw [← h0, Real.zero_rpow (by norm_num)]
      positivity
    · have hsplit : ‖S ω‖ ^ (2 : ℝ) = ‖S ω‖ ^ (2 * q) * ‖S ω‖ ^ (2 - 2 * q) := by
        rw [← Real.rpow_add h0]
        ring_nf
      have hle : ‖S ω‖ ^ (2 - 2 * q) ≤ M ^ (2 - 2 * q) :=
        Real.rpow_le_rpow hn hω (by linarith)
      have hMle : M ^ (2 - 2 * q) ≤ M ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hM (by linarith)
      rw [hsplit]
      calc ‖S ω‖ ^ (2 * q) * ‖S ω‖ ^ (2 - 2 * q)
          ≤ ‖S ω‖ ^ (2 * q) * M ^ (2 : ℝ) := by
            gcongr
            exact le_trans hle hMle
        _ = M ^ 2 * ‖S ω‖ ^ (2 * q) := by rw [hM2]; ring
  have hmono : ∫ ω, ‖S ω‖ ^ (2 : ℝ) ∂μ ≤ ∫ ω, M ^ 2 * ‖S ω‖ ^ (2 * q) ∂μ :=
    integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (norm_nonneg _) _)
      (hint.const_mul _) hptw
  rw [integral_const_mul] at hmono
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hm, hmono]

lemma le_target_of_two_thirds_lower_of {S : Ω → ℂ} {μ : Measure Ω} {q q' c C t : ℝ}
    (hq0 : 0 ≤ q) (hq23 : q ≤ 2 / 3) (hq'23 : 2 / 3 < q') (hq'1 : q' < 1)
    (hc : 0 < c) (hC : 0 < C) (ht : 0 ≤ t)
    (hlow : c * (1 + (1 - 2 / 3) * t) ^ (-(2 / 3) : ℝ) ≤ ∫ ω, ‖S ω‖ ^ (4 / 3 : ℝ) ∂μ)
    (hup : (∫ ω, ‖S ω‖ ^ (2 * q') ∂μ) ≤ C * (1 + (1 - q') * t) ^ (-q'))
    (hIq : Integrable (fun ω => ‖S ω‖ ^ (2 * q)) μ)
    (hIq' : Integrable (fun ω => ‖S ω‖ ^ (2 * q')) μ)
    (hI43 : Integrable (fun ω => ‖S ω‖ ^ (4 / 3 : ℝ)) μ) :
    1 / 3 * min (c / max 1 (C / (1 - q'))) ((c / max 1 (C / (1 - q'))) ^ (q' / (q' - 2 / 3)))
        * (1 + (1 - q) * t) ^ (-q)
      ≤ ∫ ω, ‖S ω‖ ^ (2 * q) ∂μ := by
  have hq1' : q ≤ 1 := by linarith
  have hδ : (0 : ℝ) < 1 - q' := by linarith
  have hd : (0 : ℝ) < 2 * q' - 2 * q := by linarith
  have he : (0 : ℝ) < 2 * q' - 4 / 3 := by linarith
  have hd' : (2 * q' - 2 * q : ℝ) ≠ 0 := hd.ne'
  
  set α : ℝ := (2 * q' - 4 / 3) / (2 * q' - 2 * q) with hαdef
  set β : ℝ := (4 / 3 - 2 * q) / (2 * q' - 2 * q) with hβdef
  have hα0 : 0 < α := div_pos he hd
  have hβ0 : 0 ≤ β := div_nonneg (by linarith) hd.le
  have hαd : α * (2 * q' - 2 * q) = 2 * q' - 4 / 3 := by rw [hαdef]; exact div_mul_cancel₀ _ hd'
  have hβd : β * (2 * q' - 2 * q) = 4 / 3 - 2 * q := by rw [hβdef]; exact div_mul_cancel₀ _ hd'
  have hαβ : α + β = 1 := by
    apply mul_right_cancel₀ hd'
    linear_combination hαd + hβd
  have habc : 2 * q * α + 2 * q' * β = 4 / 3 := by
    apply mul_right_cancel₀ hd'
    linear_combination 2 * q * hαd + 2 * q' * hβd
  have hβ1 : β ≤ 1 := by linarith
  set u : ℝ := 1 + t with hudef
  have hu1 : (1 : ℝ) ≤ u := by rw [hudef]; linarith
  have hu0 : (0 : ℝ) < u := by linarith
  set D : ℝ := C / (1 - q') with hDdef
  have hD0 : (0 : ℝ) < D := div_pos hC hδ
  
  set A : ℝ := c * u ^ (-(2 / 3) : ℝ) with hAdef
  set B : ℝ := D * u ^ (-q') with hBdef
  have hA0 : (0 : ℝ) < A := by rw [hAdef]; positivity
  have hB0 : (0 : ℝ) < B := by rw [hBdef]; positivity
  have hAle : A ≤ ∫ ω, ‖S ω‖ ^ (4 / 3 : ℝ) ∂μ := by
    refine le_trans ?_ hlow
    have hb : (0 : ℝ) < 1 + (1 - 2 / 3) * t := by linarith
    have hmono : u ^ (-(2 / 3) : ℝ) ≤ (1 + (1 - 2 / 3) * t) ^ (-(2 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hb (by rw [hudef]; linarith) (by norm_num)
    rw [hAdef]
    exact mul_le_mul_of_nonneg_left hmono hc.le
  have hBge : (∫ ω, ‖S ω‖ ^ (2 * q') ∂μ) ≤ B := by
    refine le_trans hup ?_
    have hbase : (1 - q') * u ≤ 1 + (1 - q') * t := by rw [hudef]; nlinarith
    have hmono : (1 + (1 - q') * t) ^ (-q') ≤ ((1 - q') * u) ^ (-q') :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith)
    have hsplit : ((1 - q') * u) ^ (-q') = (1 - q') ^ (-q') * u ^ (-q') :=
      Real.mul_rpow hδ.le hu0.le
    have hδq : (1 - q') ^ (-q') ≤ (1 - q') ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hδ (by linarith) (by linarith)
    have hδ1 : (1 - q') ^ (-1 : ℝ) = 1 / (1 - q') := by
      rw [Real.rpow_neg_one, one_div]
    have hu' : (0 : ℝ) ≤ u ^ (-q') := Real.rpow_nonneg hu0.le _
    rw [hBdef, hDdef]
    calc C * (1 + (1 - q') * t) ^ (-q')
        ≤ C * (((1 - q') * u) ^ (-q')) := mul_le_mul_of_nonneg_left hmono hC.le
      _ = C * ((1 - q') ^ (-q') * u ^ (-q')) := by rw [hsplit]
      _ ≤ C * ((1 - q') ^ (-1 : ℝ) * u ^ (-q')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδq hu') hC.le
      _ = C / (1 - q') * u ^ (-q') := by rw [hδ1]; ring
  
  have hcore := integral_rpow_le_mul_rpow (S := S) (μ := μ) (a := 2 * q) (b := 2 * q')
    (c := 4 / 3) hα0.le hβ0 hαβ habc (by norm_num) hIq hIq' hI43
  have hIq0 : (0 : ℝ) ≤ ∫ ω, ‖S ω‖ ^ (2 * q) ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _
  have hIq'0 : (0 : ℝ) ≤ ∫ ω, ‖S ω‖ ^ (2 * q') ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _
  have hstep : A ≤ (∫ ω, ‖S ω‖ ^ (2 * q) ∂μ) ^ α * B ^ β := by
    refine hAle.trans (hcore.trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hIq'0 hBge hβ0)
      (Real.rpow_nonneg hIq0 _)
  have hBb : (0 : ℝ) < B ^ β := Real.rpow_pos_of_pos hB0 _
  have hdiv : A / B ^ β ≤ (∫ ω, ‖S ω‖ ^ (2 * q) ∂μ) ^ α := (div_le_iff₀ hBb).2 hstep
  have hdesc : (A / B ^ β) ^ α⁻¹ ≤ ∫ ω, ‖S ω‖ ^ (2 * q) ∂μ := by
    calc (A / B ^ β) ^ α⁻¹
        ≤ ((∫ ω, ‖S ω‖ ^ (2 * q) ∂μ) ^ α) ^ α⁻¹ :=
          Real.rpow_le_rpow (le_of_lt (div_pos hA0 hBb)) hdiv (inv_nonneg.2 hα0.le)
      _ = ∫ ω, ‖S ω‖ ^ (2 * q) ∂μ := by
          rw [← Real.rpow_mul hIq0, mul_inv_cancel₀ hα0.ne', Real.rpow_one]
  refine le_trans ?_ hdesc
  
  have hquot : A / B ^ β = c / D ^ β * u ^ (-(2 / 3 : ℝ) + q' * β) := by
    have hBp : B ^ β = D ^ β * u ^ (-q' * β) := by
      rw [hBdef, Real.mul_rpow hD0.le (Real.rpow_pos_of_pos hu0 _).le,
        ← Real.rpow_mul hu0.le]
    have h1 : D ^ β ≠ 0 := (Real.rpow_pos_of_pos hD0 β).ne'
    have h2 : u ^ (-q' * β) ≠ 0 := (Real.rpow_pos_of_pos hu0 _).ne'
    have hexp : -(2 / 3 : ℝ) + q' * β = -(2 / 3 : ℝ) - -q' * β := by ring
    rw [hAdef, hBp, hexp, Real.rpow_sub hu0]
    field_simp
  have hexpq : (-(2 / 3 : ℝ) + q' * β) * α⁻¹ = -q := by
    have hkey : -(2 / 3 : ℝ) + q' * β = -q * α := by
      apply mul_right_cancel₀ hd'
      linear_combination q' * hβd + q * hαd
    rw [hkey, mul_assoc, mul_inv_cancel₀ hα0.ne', mul_one]
  have hKq : (A / B ^ β) ^ α⁻¹ = (c / D ^ β) ^ α⁻¹ * u ^ (-q) := by
    rw [hquot, Real.mul_rpow (div_nonneg hc.le (Real.rpow_pos_of_pos hD0 β).le)
      (Real.rpow_pos_of_pos hu0 _).le, ← Real.rpow_mul hu0.le, hexpq]
  rw [hKq]
  
  have hK0 : (0 : ℝ) < c / max 1 D :=
    div_pos hc (lt_of_lt_of_le one_pos (le_max_left _ _))
  have hDβ : D ^ β ≤ max 1 D := by
    rcases le_total D 1 with h | h
    · exact le_trans (Real.rpow_le_one hD0.le h hβ0) (le_max_left _ _)
    · refine le_trans (Real.rpow_le_rpow_of_exponent_le h hβ1) ?_
      rw [Real.rpow_one]
      exact le_max_right _ _
  have hKle : c / max 1 D ≤ c / D ^ β :=
    div_le_div_of_nonneg_left hc.le (Real.rpow_pos_of_pos hD0 β) hDβ
  have hαinv : α⁻¹ = (2 * q' - 2 * q) / (2 * q' - 4 / 3) := by
    rw [hαdef, inv_div]
  have hα1 : 1 ≤ α⁻¹ := by
    rw [hαinv, le_div_iff₀ he]
    linarith
  have hαp : α⁻¹ ≤ q' / (q' - 2 / 3) := by
    rw [hαinv, div_le_div_iff₀ he (by linarith)]
    nlinarith [mul_nonneg hq0 he.le]
  have hmin : min (c / max 1 D) ((c / max 1 D) ^ (q' / (q' - 2 / 3)))
      ≤ (c / D ^ β) ^ α⁻¹ := by
    refine le_trans ?_ (Real.rpow_le_rpow hK0.le hKle (by linarith))
    have h := min_rpow_le_rpow_interpolation hK0 hα1 hαp
    rwa [Real.rpow_one] at h
  
  have hqt : (0 : ℝ) ≤ (2 / 3 - q) * t := mul_nonneg (by linarith) ht
  have hb0 : (0 : ℝ) < 1 + (1 - q) * t := by linarith
  have hbase : (1 + (1 - q) * t) ^ (-q) ≤ 3 * u ^ (-q) := by
    have hu3 : u / 3 ≤ 1 + (1 - q) * t := by rw [hudef]; linarith
    have hmono : (1 + (1 - q) * t) ^ (-q) ≤ (u / 3) ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hu0 (by norm_num)) hu3 (neg_nonpos.2 hq0)
    have hsplit : (u / 3) ^ (-q) = 3 ^ q * u ^ (-q) := by
      rw [Real.div_rpow hu0.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3)]
      field_simp
    have h3q : (3 : ℝ) ^ q ≤ 3 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) hq1'
      rwa [Real.rpow_one] at h
    rw [hsplit] at hmono
    refine le_trans hmono ?_
    have hup0 : (0 : ℝ) ≤ u ^ (-q) := Real.rpow_nonneg hu0.le _
    exact mul_le_mul_of_nonneg_right h3q hup0
  have hmin0 : (0 : ℝ) ≤ min (c / max 1 D) ((c / max 1 D) ^ (q' / (q' - 2 / 3))) :=
    le_min hK0.le (Real.rpow_nonneg hK0.le _)
  have hMq0 : (0 : ℝ) ≤ (c / D ^ β) ^ α⁻¹ :=
    Real.rpow_nonneg (div_nonneg hc.le (Real.rpow_pos_of_pos hD0 β).le) _
  calc 1 / 3 * min (c / max 1 D) ((c / max 1 D) ^ (q' / (q' - 2 / 3)))
          * (1 + (1 - q) * t) ^ (-q)
      ≤ 1 / 3 * (c / D ^ β) ^ α⁻¹ * (3 * u ^ (-q)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmin (by norm_num)) hbase
          (Real.rpow_nonneg hb0.le _) (mul_nonneg (by norm_num) hMq0)
    _ = (c / D ^ β) ^ α⁻¹ * u ^ (-q) := by ring

lemma le_target_of_two_thirds_lower {S : Ω → ℂ} {μ : Measure Ω} {q c C t : ℝ}
    (hq0 : 0 ≤ q) (hq23 : q ≤ 2 / 3) (hc : 0 < c) (hC : 0 < C) (ht : 0 ≤ t)
    (hlow : c * (1 + (1 - 2 / 3) * t) ^ (-(2 / 3) : ℝ) ≤ ∫ ω, ‖S ω‖ ^ (4 / 3 : ℝ) ∂μ)
    (hup : (∫ ω, ‖S ω‖ ^ (3 / 2 : ℝ) ∂μ) ≤ C * (1 + (1 - 3 / 4) * t) ^ (-(3 / 4) : ℝ))
    (hIq : Integrable (fun ω => ‖S ω‖ ^ (2 * q)) μ)
    (hI32 : Integrable (fun ω => ‖S ω‖ ^ (3 / 2 : ℝ)) μ)
    (hI43 : Integrable (fun ω => ‖S ω‖ ^ (4 / 3 : ℝ)) μ) :
    1 / 3 * min (c / max 1 (4 * C)) ((c / max 1 (4 * C)) ^ (9 : ℝ))
        * (1 + (1 - q) * t) ^ (-q)
      ≤ ∫ ω, ‖S ω‖ ^ (2 * q) ∂μ := by
  have h32 : (2 : ℝ) * (3 / 4) = 3 / 2 := by norm_num
  have h := le_target_of_two_thirds_lower_of (q' := 3 / 4) hq0 hq23 (by norm_num) (by norm_num)
    hc hC ht hlow (by rw [h32]; exact hup) hIq (by rw [h32]; exact hI32) hI43
  rw [show C / (1 - 3 / 4 : ℝ) = 4 * C by ring,
    show (3 / 4 : ℝ) / (3 / 4 - 2 / 3) = 9 by norm_num] at h
  exact h

noncomputable def harperFullConstOf (sm C₁ c₁ x₀ : ℝ) : ℝ :=
  min (min (sm / max 1 (max x₀ 3)) c₁)
    (min sm (1 / 3 * min (c₁ / max 1 (4 * C₁)) ((c₁ / max 1 (4 * C₁)) ^ (9 : ℝ))))

lemma harperFullConstOf_pos {sm C₁ c₁ x₀ : ℝ} (hsm : 0 < sm) (hc₁ : 0 < c₁) :
    0 < harperFullConstOf sm C₁ c₁ x₀ := by
  have hX : (0 : ℝ) < max 1 (max x₀ 3) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hK : (0 : ℝ) < c₁ / max 1 (4 * C₁) :=
    div_pos hc₁ (lt_of_lt_of_le one_pos (le_max_left _ _))
  rw [harperFullConstOf]
  exact lt_min (lt_min (div_pos hsm hX) hc₁)
    (lt_min hsm (mul_pos (by norm_num) (lt_min hK (Real.rpow_pos_of_pos hK (9 : ℝ)))))

theorem le_integral_rpow_normalisedSum_full_of_law {Ω : Type*} [MeasurableSpace Ω]
    (P : (Ω → ArithmeticFunction ℂ) → Measure Ω → Prop) {sm C₁ c₁ x₀ : ℝ}
    (hsm : 0 < sm) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁)
    (hae : ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), P f μ → ∀ x : ℝ,
      ∀ᵐ ω ∂μ, ‖normalisedSum f x ω‖ ≤ (⌊x⌋₊ : ℝ) / Real.sqrt x)
    (hsq : ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), P f μ → ∀ x : ℝ, 3 ≤ x →
      sm ≤ ∫ ω, ‖normalisedSum f x ω‖ ^ (2 : ℝ) ∂μ)
    (hint : ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), P f μ → ∀ x r : ℝ, 0 ≤ r →
      Integrable (fun ω => ‖normalisedSum f x ω‖ ^ r) μ)
    (HA : ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), P f μ →
      ∀ x q : ℝ, x₀ ≤ x → 2 / 3 ≤ q → q < 1 →
        c₁ * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q)
          ≤ ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ)
    (HU : ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), P f μ →
      ∀ x q : ℝ, 3 ≤ x → 0 ≤ q → q ≤ 1 →
        (∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ)
          ≤ C₁ * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q)) :
    ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), P f μ →
      ∀ x q : ℝ, 3 ≤ x → 0 ≤ q → q ≤ 1 →
        harperFullConstOf sm C₁ c₁ x₀
            * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q)
          ≤ ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ := by
  set X₀ : ℝ := max x₀ 3 with hX₀def
  have hX₀3 : (3 : ℝ) ≤ X₀ := le_max_right _ _
  have hX1 : (0 : ℝ) < max 1 X₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  set K₀ : ℝ := c₁ / max 1 (4 * C₁) with hK₀def
  have hK₀ : (0 : ℝ) < K₀ := by
    rw [hK₀def]
    exact div_pos hc₁ (lt_of_lt_of_le one_pos (le_max_left _ _))
  set cs : ℝ := sm / max 1 X₀ with hcsdef
  have hcs : (0 : ℝ) < cs := by
    rw [hcsdef]
    exact div_pos hsm hX1
  set cd : ℝ := 1 / 3 * min K₀ (K₀ ^ (9 : ℝ)) with hcddef
  have hcd : (0 : ℝ) < cd := by
    rw [hcddef]
    exact mul_pos (by norm_num) (lt_min hK₀ (Real.rpow_pos_of_pos hK₀ (9 : ℝ)))
  have hconst : harperFullConstOf sm C₁ c₁ x₀ = min (min cs c₁) (min sm cd) := by
    rw [harperFullConstOf, hcsdef, hcddef, hK₀def, hX₀def]
  intro f μ hf x q hx hq0 hq1
  rw [hconst]
  set t : ℝ := Real.sqrt (Real.log (Real.log x)) with htdef
  have ht0 : (0 : ℝ) ≤ t := Real.sqrt_nonneg _
  have hW1 : (1 : ℝ) ≤ 1 + (1 - q) * t := by nlinarith
  have hW0 : (0 : ℝ) < 1 + (1 - q) * t := by linarith
  have hWq0 : (0 : ℝ) ≤ (1 + (1 - q) * t) ^ (-q) := Real.rpow_nonneg hW0.le _
  have hWq1 : (1 + (1 - q) * t) ^ (-q) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hW1 (by linarith)
  have hx0 : (0 : ℝ) < x := by linarith
  
  have hmin : ∀ b : ℝ, min (min cs c₁) (min sm cd) ≤ b →
      b * (1 + (1 - q) * t) ^ (-q) ≤ ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ →
      min (min cs c₁) (min sm cd) * (1 + (1 - q) * t) ^ (-q)
        ≤ ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ := by
    intro b hb hbound
    exact le_trans (mul_le_mul_of_nonneg_right hb hWq0) hbound
  rcases (le_or_gt X₀ x).symm with hsmall | hlarge
  · 
    refine hmin cs (le_trans (min_le_left _ _) (min_le_left _ _)) ?_
    
    have hMx : (1 : ℝ) ≤ Real.sqrt x := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt (by linarith)
    have hbdd : ∀ᵐ ω ∂μ, ‖normalisedSum f x ω‖ ≤ Real.sqrt x := by
      filter_upwards [hae f μ hf x] with ω hω
      refine le_trans hω ?_
      rw [div_le_iff₀ (Real.sqrt_pos.2 hx0), Real.mul_self_sqrt hx0.le]
      exact Nat.floor_le hx0.le
    have hsm2 := le_integral_rpow_of_second_moment (S := normalisedSum f x) (μ := μ)
      hq0 hq1 hMx hbdd (hsq f μ hf x hx) (hint f μ hf x _ (by linarith))
    rw [Real.sq_sqrt hx0.le] at hsm2
    refine le_trans (le_trans (mul_le_mul_of_nonneg_left hWq1 hcs.le) ?_) hsm2
    rw [mul_one, hcsdef]
    have hle : x ≤ max 1 X₀ := le_trans hsmall.le (le_max_right _ _)
    have hsm0 : (0 : ℝ) ≤ sm := hsm.le
    gcongr
  
  have hxx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hlarge
  rcases eq_or_lt_of_le hq1 with hq1' | hq1'
  · 
    refine hmin sm (le_trans (min_le_right _ _) (min_le_left _ _)) ?_
    subst hq1'
    have hWone : (1 : ℝ) + (1 - 1) * t = 1 := by ring
    rw [hWone, Real.one_rpow, mul_one, show (2 : ℝ) * 1 = 2 by norm_num]
    exact hsq f μ hf x hx
  rcases le_or_gt (2 / 3 : ℝ) q with hq23 | hq23
  · 
    exact hmin c₁ (le_trans (min_le_left _ _) (min_le_right _ _))
      (HA f μ hf x q hxx₀ hq23 hq1')
  · 
    refine hmin cd (le_trans (min_le_right _ _) (min_le_right _ _)) ?_
    have hA23 := HA f μ hf x (2 / 3) hxx₀ le_rfl (by norm_num)
    rw [show (2 : ℝ) * (2 / 3) = 4 / 3 by norm_num] at hA23
    have hU34 := HU f μ hf x (3 / 4) hx (by norm_num) (by norm_num)
    rw [show (2 : ℝ) * (3 / 4) = 3 / 2 by norm_num] at hU34
    rw [hcddef, hK₀def]
    exact le_target_of_two_thirds_lower hq0 hq23.le hc₁ hC₁ ht0 hA23 hU34
      (hint f μ hf x _ (by linarith)) (hint f μ hf x _ (by norm_num))
      (hint f μ hf x _ (by norm_num))
end RMF
end HarperUnit28
