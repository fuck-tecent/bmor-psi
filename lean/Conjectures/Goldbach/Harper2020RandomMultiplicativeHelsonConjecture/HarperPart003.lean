import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart001
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart002
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.Basic

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.Probability.GaussianWalk -/
section HarperUnit17
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace RMF

variable {Ω : Type*}

noncomputable def walk (G : ℕ → Ω → ℝ) (j : ℕ) : Ω → ℝ := ∑ m ∈ Finset.range j, G m

lemma walk_apply (G : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) :
    walk G j ω = ∑ m ∈ Finset.range j, G m ω := by
  simp [walk, Finset.sum_apply]

@[simp]
lemma walk_zero (G : ℕ → Ω → ℝ) : walk G 0 = 0 := by simp [walk]

lemma walk_succ (G : ℕ → Ω → ℝ) (j : ℕ) : walk G (j + 1) = walk G j + G j := by
  simp [walk, Finset.sum_range_succ]

variable [MeasurableSpace Ω]

structure IsGaussianWalk (G : ℕ → Ω → ℝ) (v : ℕ → ℝ≥0) (μ : Measure Ω) : Prop where
  
  measurable : ∀ m, Measurable (G m)
  
  indep : iIndepFun G μ
  
  map_eq : ∀ m, μ.map (G m) = gaussianReal 0 (v m)

structure VarBracket (v : ℕ → ℝ≥0) (vmin vmax : ℝ) : Prop where
  
  pos : 0 < vmin
  
  lo : ∀ i, vmin ≤ (v i : ℝ)
  
  hi : ∀ i, (v i : ℝ) ≤ vmax

variable {G : ℕ → Ω → ℝ} {v : ℕ → ℝ≥0} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma IsGaussianWalk.measurable_walk (h : IsGaussianWalk G v μ) (j : ℕ) :
    Measurable (walk G j) := by
  rw [funext (walk_apply G j)]
  exact Finset.measurable_sum _ fun m _ => h.measurable m

lemma IsGaussianWalk.map_finsetSum (h : IsGaussianWalk G v μ) (s : Finset ℕ) :
    μ.map (∑ m ∈ s, G m) = gaussianReal 0 (∑ m ∈ s, v m) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty, gaussianReal_zero_var]
      rw [show (0 : Ω → ℝ) = fun _ => (0 : ℝ) from rfl, Measure.map_const]
      simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm (G a), add_comm (v a),
        gaussianReal_add_gaussianReal_of_indepFun
          (h.indep.indepFun_finsetSum_of_notMem h.measurable ha)
            ⟨by
              change AEMeasurable (fun ω => (∑ i ∈ s, G i) ω) μ
              simp only [Finset.sum_apply]
              exact (Finset.measurable_sum s fun i _ => h.measurable i).aemeasurable, ih⟩
            ⟨(h.measurable a).aemeasurable, h.map_eq a⟩, zero_add]

lemma IsGaussianWalk.map_walk (h : IsGaussianWalk G v μ) (j : ℕ) :
    μ.map (walk G j) = gaussianReal 0 (∑ m ∈ Finset.range j, v m) :=
  h.map_finsetSum _

lemma sum_var_ne_zero_and_sqrt_le {vmin : ℝ}
    (hvmin : 0 < vmin) (hv : ∀ m, vmin ≤ (v m : ℝ)) {j : ℕ} (hj : j ≠ 0) :
    (∑ m ∈ Finset.range j, v m) ≠ 0 ∧
      √(2 * π * ((j : ℝ) * vmin)) ≤ √(2 * π * ((∑ m ∈ Finset.range j, v m : ℝ≥0) : ℝ)) := by
  have hsum : (vmin * j : ℝ) ≤ ((∑ m ∈ Finset.range j, v m : ℝ≥0) : ℝ) := by
    push_cast
    calc (vmin * j : ℝ) = ∑ _m ∈ Finset.range j, vmin := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ m ∈ Finset.range j, (v m : ℝ) := Finset.sum_le_sum fun m _ => hv m
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
  refine ⟨?_, Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos, hsum])⟩
  intro hcon
  rw [hcon] at hsum
  simp at hsum
  nlinarith

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma walk_sub_eq (G : ℕ → Ω → ℝ) {k n : ℕ} (hkn : k ≤ n) :
    walk G n - walk G k = ∑ m ∈ Finset.Ico k n, G m := by
  rw [walk, walk, Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) hkn]
  abel

lemma IsGaussianWalk.map_walk_sub (h : IsGaussianWalk G v μ) {k n : ℕ} (hkn : k ≤ n) :
    μ.map (walk G n - walk G k) = gaussianReal 0 (∑ m ∈ Finset.Ico k n, v m) := by
  rw [walk_sub_eq G hkn]
  exact h.map_finsetSum _

lemma IsGaussianWalk.half_le_measure_walk_sub_nonneg (h : IsGaussianWalk G v μ) {k n : ℕ}
    (hkn : k ≤ n) : 1 / 2 ≤ μ {ω | 0 ≤ walk G n ω - walk G k ω} := by
  have hmeas : Measurable (walk G n - walk G k) :=
    (h.measurable_walk n).sub (h.measurable_walk k)
  have hset : μ {ω | 0 ≤ walk G n ω - walk G k ω}
      = μ.map (walk G n - walk G k) (Set.Ici 0) := by
    rw [Measure.map_apply hmeas measurableSet_Ici]
    rfl
  rw [hset, h.map_walk_sub hkn]
  exact half_le_gaussianReal_Ici _

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma walk_eq_sum_attach (G : ℕ → Ω → ℝ) {j k : ℕ} (hjk : j ≤ k) (ω : Ω) :
    walk G j ω = ∑ i ∈ (Finset.range k).attach, if (i : ℕ) < j then G i ω else 0 := by
  rw [Finset.sum_attach (Finset.range k) fun m => if m < j then G m ω else 0, walk_apply,
    ← Finset.sum_filter]
  congr 1
  ext m
  simp only [Finset.mem_range, Finset.mem_filter]
  omega

noncomputable def prefixSums (k : ℕ) (x : ↥(Finset.range k) → ℝ) : ℕ → ℝ :=
  fun j => ∑ i ∈ (Finset.range k).attach, if (i : ℕ) < j then x i else 0

noncomputable def blockSums (k n : ℕ) (y : ↥(Finset.Ico k n) → ℝ) : ℕ → ℝ :=
  fun j => ∑ i ∈ (Finset.Ico k n).attach, if (i : ℕ) < j then y i else 0

lemma measurable_prefixSums (k : ℕ) : Measurable (prefixSums k) := by
  refine measurable_pi_lambda fun j => Finset.measurable_sum _ fun i _ => ?_
  by_cases hij : (i : ℕ) < j
  · simpa [prefixSums, hij] using measurable_pi_apply i
  · simp [hij]

lemma measurable_blockSums (k n : ℕ) : Measurable (blockSums k n) := by
  refine measurable_pi_lambda fun j => Finset.measurable_sum _ fun i _ => ?_
  by_cases hij : (i : ℕ) < j
  · simpa [hij] using measurable_pi_apply i
  · simp [hij]

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
lemma prefixSums_comp (G : ℕ → Ω → ℝ) {j k : ℕ} (hjk : j ≤ k) (ω : Ω) :
    prefixSums k (fun i => G i ω) j = walk G j ω :=
  (walk_eq_sum_attach G hjk ω).symm

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
lemma blockSums_comp (G : ℕ → Ω → ℝ) {k n j : ℕ} (hkj : k ≤ j) (hjn : j ≤ n) (ω : Ω) :
    blockSums k n (fun i => G i ω) j = walk G j ω - walk G k ω := by
  rw [blockSums, Finset.sum_attach (Finset.Ico k n) fun m => if m < j then G m ω else 0,
    ← Finset.sum_filter]
  have hfil : (Finset.Ico k n).filter (· < j) = Finset.Ico k j := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [hfil, walk_apply, walk_apply, Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) hkj]
  ring

omit [IsProbabilityMeasure μ] in

lemma IsGaussianWalk.indepFun_prefixSums_blockSums (h : IsGaussianWalk G v μ) (k n : ℕ) :
    IndepFun (fun ω => prefixSums k fun i => G i ω)
      (fun ω => blockSums k n fun i => G i ω) μ := by
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k n) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_range] at ha
    simp only [Finset.mem_Ico] at hb
    omega
  exact (h.indep.indepFun_finset _ _ hdisj h.measurable).comp
    (measurable_prefixSums k) (measurable_blockSums k n)

def firstPassage (G : ℕ → Ω → ℝ) (c : ℝ) (k : ℕ) : Set Ω :=
  {ω | (∀ j < k, walk G j ω ≤ c) ∧ c < walk G k ω}

omit [IsProbabilityMeasure μ] in
lemma IsGaussianWalk.measurableSet_firstPassage (h : IsGaussianWalk G v μ) (c : ℝ) (k : ℕ) :
    MeasurableSet (firstPassage G c k) := by
  have hrw : firstPassage G c k
      = (⋂ j ∈ Set.Iio k, {ω | walk G j ω ≤ c}) ∩ {ω | c < walk G k ω} := by
    ext ω
    simp [firstPassage]
  rw [hrw]
  exact (MeasurableSet.biInter (Set.to_countable _) fun j _ =>
    measurableSet_le (h.measurable_walk j) measurable_const).inter
    (measurableSet_lt measurable_const (h.measurable_walk k))

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
lemma pairwiseDisjoint_firstPassage (G : ℕ → Ω → ℝ) (c : ℝ) (s : Set ℕ) :
    s.PairwiseDisjoint (firstPassage G c) := by
  intro k _ l _ hkl
  refine Set.disjoint_left.mpr fun ω hk hl => ?_
  rcases lt_or_gt_of_ne hkl with hlt | hlt
  · exact absurd (hl.1 k hlt) (not_le.mpr hk.2)
  · exact absurd (hk.1 l hlt) (not_le.mpr hl.2)

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
lemma iUnion_firstPassage (G : ℕ → Ω → ℝ) (c : ℝ) (m : ℕ) :
    ⋃ k ∈ Finset.range (m + 1), firstPassage G c k = {ω | ∃ j ≤ m, c < walk G j ω} := by
  classical
  ext ω
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq, firstPassage, exists_prop]
  constructor
  · rintro ⟨k, hk, -, hck⟩
    exact ⟨k, Nat.lt_succ_iff.mp hk, hck⟩
  · rintro ⟨j, hjm, hj⟩
    have hex : ∃ j, c < walk G j ω := ⟨j, hj⟩
    refine ⟨Nat.find hex, ?_, fun i hi => ?_, Nat.find_spec hex⟩
    · exact Nat.lt_succ_of_le ((Nat.find_min' hex hj).trans hjm)
    · exact not_lt.mp (Nat.find_min hex hi)

lemma measurableSet_passagePaths (c : ℝ) (k : ℕ) :
    MeasurableSet {f : ℕ → ℝ | (∀ j < k, f j ≤ c) ∧ c < f k} := by
  have hsplit : {f : ℕ → ℝ | (∀ j < k, f j ≤ c) ∧ c < f k}
      = (⋂ j ∈ Set.Iio k, {f : ℕ → ℝ | f j ≤ c}) ∩ {f : ℕ → ℝ | c < f k} := by
    ext f; simp
  rw [hsplit]
  exact (MeasurableSet.biInter (Set.to_countable _) fun j _ =>
    measurableSet_le (measurable_pi_apply j) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_pi_apply k))

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma firstPassage_eq_preimage_prefixSums (G : ℕ → Ω → ℝ) (c : ℝ) (k : ℕ) :
    firstPassage G c k
      = (fun ω => prefixSums k fun i => G i ω) ⁻¹' {f : ℕ → ℝ | (∀ j < k, f j ≤ c) ∧ c < f k} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_setOf_eq, firstPassage]
  rw [prefixSums_comp G le_rfl ω]
  exact and_congr_left fun _ =>
    forall_congr' fun j => forall_congr' fun hj => by rw [prefixSums_comp G hj.le ω]

theorem IsGaussianWalk.measure_exists_gt_le (h : IsGaussianWalk G v μ) (n : ℕ) (c : ℝ) :
    μ {ω | ∃ j ≤ n, c < walk G j ω} ≤ 2 * μ {ω | c < walk G n ω} := by
  classical
  set A : ℕ → Set Ω := firstPassage G c with hA
  have hAmeas : ∀ k, MeasurableSet (A k) := h.measurableSet_firstPassage c
  have hunion : {ω | ∃ j ≤ n, c < walk G j ω} = ⋃ k ∈ Finset.range (n + 1), A k :=
    (iUnion_firstPassage G c n).symm
  have hdisj : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint A :=
    pairwiseDisjoint_firstPassage G c _
  
  have hkey : ∀ k ∈ Finset.range (n + 1),
      μ (A k) ≤ 2 * μ (A k ∩ {ω | c < walk G n ω}) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    
    have hApre : A k = (fun ω => prefixSums k fun i => G i ω) ⁻¹'
        {f : ℕ → ℝ | (∀ j < k, f j ≤ c) ∧ c < f k} := by
      rw [hA]; exact firstPassage_eq_preimage_prefixSums G c k
    have hBpre : {ω | 0 ≤ walk G n ω - walk G k ω}
        = (fun ω => blockSums k n fun i => G i ω) ⁻¹' {f : ℕ → ℝ | 0 ≤ f n} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_setOf_eq, blockSums_comp G hkn le_rfl ω]
    have hBmeas : MeasurableSet {f : ℕ → ℝ | (∀ j < k, f j ≤ c) ∧ c < f k} :=
      measurableSet_passagePaths c k
    have hprod : μ (A k ∩ {ω | 0 ≤ walk G n ω - walk G k ω})
        = μ (A k) * μ {ω | 0 ≤ walk G n ω - walk G k ω} := by
      rw [hApre, hBpre]
      exact (h.indepFun_prefixSums_blockSums k n).measure_inter_preimage_eq_mul _ _ hBmeas
        (measurableSet_le measurable_const (measurable_pi_apply n))
    have hsub : A k ∩ {ω | 0 ≤ walk G n ω - walk G k ω} ⊆ A k ∩ {ω | c < walk G n ω} := by
      rintro ω ⟨hω, hω'⟩
      exact ⟨hω, lt_of_lt_of_le hω.2 (by simpa using sub_nonneg.mp hω')⟩
    have htwo : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
      rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    calc μ (A k) = 2 * (1 / 2) * μ (A k) := by rw [htwo, one_mul]
      _ = 2 * (μ (A k) * (1 / 2)) := by ring
      _ ≤ 2 * (μ (A k) * μ {ω | 0 ≤ walk G n ω - walk G k ω}) := by
          gcongr
          exact h.half_le_measure_walk_sub_nonneg hkn
      _ = 2 * μ (A k ∩ {ω | 0 ≤ walk G n ω - walk G k ω}) := by rw [hprod]
      _ ≤ 2 * μ (A k ∩ {ω | c < walk G n ω}) := by gcongr
  calc μ {ω | ∃ j ≤ n, c < walk G j ω}
      = ∑ k ∈ Finset.range (n + 1), μ (A k) := by
        rw [hunion, measure_biUnion_finset hdisj fun k _ => hAmeas k]
    _ ≤ ∑ k ∈ Finset.range (n + 1), 2 * μ (A k ∩ {ω | c < walk G n ω}) :=
        Finset.sum_le_sum hkey
    _ = 2 * ∑ k ∈ Finset.range (n + 1), μ (A k ∩ {ω | c < walk G n ω}) := by
        rw [Finset.mul_sum]
    _ = 2 * μ ((⋃ k ∈ Finset.range (n + 1), A k) ∩ {ω | c < walk G n ω}) := by
        rw [Set.iUnion₂_inter, measure_biUnion_finset
          (hdisj.mono fun k => Set.inter_subset_left)
          fun k _ => (hAmeas k).inter (measurableSet_lt measurable_const (h.measurable_walk n))]
    _ ≤ 2 * μ {ω | c < walk G n ω} := by gcongr; exact Set.inter_subset_right

lemma IsGaussianWalk.measure_lt_neg_eq (h : IsGaussianWalk G v μ) (n : ℕ) (c : ℝ) :
    μ {ω | walk G n ω < -c} = μ {ω | c < walk G n ω} := by
  have h1 : μ {ω | walk G n ω < -c} = μ.map (walk G n) (Set.Iio (-c)) := by
    rw [Measure.map_apply (h.measurable_walk n) measurableSet_Iio]; rfl
  have h2 : μ {ω | c < walk G n ω} = μ.map (walk G n) (Set.Ioi c) := by
    rw [Measure.map_apply (h.measurable_walk n) measurableSet_Ioi]; rfl
  rw [h1, h2, h.map_walk n]
  exact gaussianReal_Iio_neg_eq_Ioi _ _

theorem IsGaussianWalk.measure_abs_le_le_measure_forall_le (h : IsGaussianWalk G v μ)
    (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    μ {ω | |walk G n ω| ≤ c} ≤ μ {ω | ∀ j ≤ n, walk G j ω ≤ c} := by
  have hEm : MeasurableSet {ω | |walk G n ω| ≤ c} :=
    measurableSet_le (continuous_abs.measurable.comp (h.measurable_walk n)) measurable_const
  have hFm : MeasurableSet {ω | ∀ j ≤ n, walk G j ω ≤ c} := by
    have : {ω | ∀ j ≤ n, walk G j ω ≤ c} = ⋂ j ∈ Set.Iic n, {ω | walk G j ω ≤ c} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.biInter (Set.to_countable _) fun j _ =>
      measurableSet_le (h.measurable_walk j) measurable_const
  
  have hFc : {ω | ∀ j ≤ n, walk G j ω ≤ c}ᶜ = {ω | ∃ j ≤ n, c < walk G j ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_le, exists_prop]
  have hEc : {ω | |walk G n ω| ≤ c}ᶜ
      = {ω | walk G n ω < -c} ∪ {ω | c < walk G n ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_union, abs_le, not_and_or, not_le]
  have hdisj : Disjoint {ω | walk G n ω < -c} {ω | c < walk G n ω} := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_setOf_eq] at h1 h2
    linarith
  
  have hcompl : μ {ω | ∀ j ≤ n, walk G j ω ≤ c}ᶜ ≤ μ {ω | |walk G n ω| ≤ c}ᶜ := by
    rw [hFc, hEc, measure_union hdisj (measurableSet_lt measurable_const (h.measurable_walk n)),
      h.measure_lt_neg_eq n c, ← two_mul]
    exact h.measure_exists_gt_le n c
  
  have hE := measure_add_measure_compl hEm (μ := μ)
  have hF := measure_add_measure_compl hFm (μ := μ)
  have hle : μ {ω | |walk G n ω| ≤ c} + μ {ω | |walk G n ω| ≤ c}ᶜ
      ≤ μ {ω | ∀ j ≤ n, walk G j ω ≤ c} + μ {ω | |walk G n ω| ≤ c}ᶜ := by
    rw [hE, ← hF]
    gcongr
  exact ENNReal.add_le_add_iff_right (measure_ne_top _ _) |>.mp hle

theorem IsGaussianWalk.le_measure_forall_le (h : IsGaussianWalk G v μ) {n : ℕ}
    (hV : (∑ m ∈ Finset.range n, v m) ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal (2 * c * rexp (-c ^ 2 / (2 * (∑ m ∈ Finset.range n, v m : ℝ≥0)))
        / √(2 * π * (∑ m ∈ Finset.range n, v m : ℝ≥0)))
      ≤ μ {ω | ∀ j ≤ n, walk G j ω ≤ c} := by
  refine le_trans ?_ (h.measure_abs_le_le_measure_forall_le n hc)
  have hset : μ {ω | |walk G n ω| ≤ c}
      = gaussianReal 0 (∑ m ∈ Finset.range n, v m) (Set.Icc (-c) c) := by
    rw [← h.map_walk n, Measure.map_apply (h.measurable_walk n) measurableSet_Icc]
    congr 1
    ext ω
    simp [abs_le]
  rw [hset]
  exact le_measure_Icc_gaussianReal hV c

omit [IsProbabilityMeasure μ] in

lemma IsGaussianWalk.neg (h : IsGaussianWalk G v μ) : IsGaussianWalk (fun m => -G m) v μ where
  measurable m := (h.measurable m).neg
  indep := h.indep.comp (fun _ x => -x) fun _ => measurable_neg
  map_eq m := by
    have hcomp : (-G m : Ω → ℝ) = (fun x : ℝ => -x) ∘ G m := rfl
    rw [hcomp, ← Measure.map_map measurable_neg (h.measurable m), h.map_eq m,
      gaussianReal_map_neg, neg_zero]

omit [IsProbabilityMeasure μ] in

lemma map_sub_const_of_map_eq_gaussianReal {N : Ω → ℝ} {c : ℝ} {u : ℝ≥0} (hN : Measurable N)
    (hlaw : μ.map N = gaussianReal c u) :
    μ.map (fun ω => N ω - c) = gaussianReal 0 u := by
  have hcomp : (fun ω => N ω - c) = (fun x : ℝ => x - c) ∘ N := rfl
  have hsub : Measurable fun x : ℝ => x - c := measurable_id.sub_const c
  rw [hcomp, ← Measure.map_map hsub hN, hlaw,
    gaussianReal_map_sub_const, sub_self]

omit [IsProbabilityMeasure μ] in

theorem isGaussianWalk_sub_const {N : ℕ → Ω → ℝ} {c : ℕ → ℝ}
    (hNm : ∀ m, Measurable (N m)) (hNi : iIndepFun N μ)
    (hlaw : ∀ m, μ.map (N m) = gaussianReal (c m) (v m)) :
    IsGaussianWalk (fun m ω => N m ω - c m) v μ where
  measurable m := (hNm m).sub_const (c m)
  indep := by
    have h := hNi.comp (fun m => fun x : ℝ => x - c m) fun m => measurable_id.sub_const (c m)
    simpa [Function.comp_def] using h
  map_eq m := map_sub_const_of_map_eq_gaussianReal (hNm m) (hlaw m)

end RMF
end HarperUnit17

/- Source: RMF.Analysis.Smoothstep -/
section HarperUnit18
namespace RMF

noncomputable def smoothstep (x : ℝ) : ℝ :=
  35 * truncPow 4 x - 84 * truncPow 5 x + 70 * truncPow 6 x - 20 * truncPow 7 x
    + 35 * truncPow 4 (x - 1) + 84 * truncPow 5 (x - 1) + 70 * truncPow 6 (x - 1)
    + 20 * truncPow 7 (x - 1)

lemma contDiff_smoothstep : ContDiff ℝ 3 smoothstep := by
  have key : ∀ n : ℕ, ContDiff ℝ 3 (truncPow (n + 4)) := by
    intro n
    refine (contDiff_truncPow (n + 3)).of_le ?_
    exact_mod_cast (by omega : (3 : ℕ) ≤ n + 3)
  have shift : ∀ n : ℕ, ContDiff ℝ 3 fun x : ℝ => truncPow (n + 4) (x - 1) := fun n =>
    (key n).comp (contDiff_id.sub contDiff_const)
  have h4 := key 0
  have h5 := key 1
  have h6 := key 2
  have h7 := key 3
  have s4 := shift 0
  have s5 := shift 1
  have s6 := shift 2
  have s7 := shift 3
  norm_num at h4 h5 h6 h7 s4 s5 s6 s7
  exact ((((((((contDiff_const.mul h4).sub (contDiff_const.mul h5)).add
    (contDiff_const.mul h6)).sub (contDiff_const.mul h7)).add
    (contDiff_const.mul s4)).add (contDiff_const.mul s5)).add
    (contDiff_const.mul s6)).add (contDiff_const.mul s7))

lemma smoothstep_of_nonpos {x : ℝ} (hx : x ≤ 0) : smoothstep x = 0 := by
  have h1 : x - 1 ≤ 0 := by linarith
  have h : ∀ n : ℕ, n ≠ 0 → truncPow n x = 0 := fun n hn => truncPow_of_nonpos hx hn
  have h' : ∀ n : ℕ, n ≠ 0 → truncPow n (x - 1) = 0 := fun n hn => truncPow_of_nonpos h1 hn
  rw [smoothstep, h 4 (by norm_num), h 5 (by norm_num), h 6 (by norm_num), h 7 (by norm_num),
    h' 4 (by norm_num), h' 5 (by norm_num), h' 6 (by norm_num), h' 7 (by norm_num)]
  ring

lemma smoothstep_of_mem_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    smoothstep x = 35 * x ^ 4 - 84 * x ^ 5 + 70 * x ^ 6 - 20 * x ^ 7 := by
  have hx1 : x - 1 ≤ 0 := by linarith
  have h' : ∀ n : ℕ, n ≠ 0 → truncPow n (x - 1) = 0 := fun n hn => truncPow_of_nonpos hx1 hn
  rw [smoothstep, truncPow_of_nonneg h0 4, truncPow_of_nonneg h0 5, truncPow_of_nonneg h0 6,
    truncPow_of_nonneg h0 7, h' 4 (by norm_num), h' 5 (by norm_num), h' 6 (by norm_num),
    h' 7 (by norm_num)]
  ring

lemma smoothstep_of_one_le {x : ℝ} (hx : 1 ≤ x) : smoothstep x = 1 := by
  have h0 : (0 : ℝ) ≤ x := by linarith
  have h1 : (0 : ℝ) ≤ x - 1 := by linarith
  rw [smoothstep, truncPow_of_nonneg h0 4, truncPow_of_nonneg h0 5, truncPow_of_nonneg h0 6,
    truncPow_of_nonneg h0 7, truncPow_of_nonneg h1 4, truncPow_of_nonneg h1 5,
    truncPow_of_nonneg h1 6, truncPow_of_nonneg h1 7]
  ring

@[simp] lemma smoothstep_zero : smoothstep 0 = 0 := smoothstep_of_nonpos le_rfl

@[simp] lemma smoothstep_one : smoothstep 1 = 1 := smoothstep_of_one_le le_rfl

lemma smoothstep_add_smoothstep_one_sub (x : ℝ) : smoothstep x + smoothstep (1 - x) = 1 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [smoothstep_of_nonpos hx, smoothstep_of_one_le (by linarith), zero_add]
  · rcases le_or_gt x 1 with hx1 | hx1
    · rw [smoothstep_of_mem_Icc hx.le hx1,
        smoothstep_of_mem_Icc (by linarith) (by linarith)]
      ring
    · rw [smoothstep_of_one_le hx1.le, smoothstep_of_nonpos (by linarith), add_zero]

lemma smoothstep_nonneg (x : ℝ) : 0 ≤ smoothstep x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [smoothstep_of_nonpos hx]
  · rcases le_or_gt x 1 with hx1 | hx1
    · rw [smoothstep_of_mem_Icc hx.le hx1]
      nlinarith [pow_nonneg hx.le 4, sq_nonneg (x - 1), sq_nonneg x, hx.le, hx1,
        mul_nonneg (pow_nonneg hx.le 4) (sub_nonneg.2 hx1)]
    · rw [smoothstep_of_one_le hx1.le]
      norm_num

lemma smoothstep_le_one (x : ℝ) : smoothstep x ≤ 1 := by
  have h := smoothstep_add_smoothstep_one_sub x
  have h' := smoothstep_nonneg (1 - x)
  linarith

set_option maxHeartbeats 1500000 in

lemma hasDerivAt_smoothstep (x : ℝ) :
    HasDerivAt smoothstep
      (140 * truncPow 3 x - 420 * truncPow 4 x + 420 * truncPow 5 x - 140 * truncPow 6 x
        + 140 * truncPow 3 (x - 1) + 420 * truncPow 4 (x - 1) + 420 * truncPow 5 (x - 1)
        + 140 * truncPow 6 (x - 1)) x := by
  have hshift : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have sh : ∀ n : ℕ, HasDerivAt (fun y : ℝ => truncPow (n + 2) (y - 1))
      (((n : ℝ) + 2) * truncPow (n + 1) (x - 1) * 1) x := fun n => by
    simpa [Function.comp_def] using HasDerivAt.comp x (hasDerivAt_truncPow n (x - 1)) hshift
  have h4 := (hasDerivAt_truncPow 2 x).const_mul (35 : ℝ)
  have h5 := (hasDerivAt_truncPow 3 x).const_mul (84 : ℝ)
  have h6 := (hasDerivAt_truncPow 4 x).const_mul (70 : ℝ)
  have h7 := (hasDerivAt_truncPow 5 x).const_mul (20 : ℝ)
  have s4 := (sh 2).const_mul (35 : ℝ)
  have s5 := (sh 3).const_mul (84 : ℝ)
  have s6 := (sh 4).const_mul (70 : ℝ)
  have s7 := (sh 5).const_mul (20 : ℝ)
  have hall := HasDerivAt.add (HasDerivAt.add (HasDerivAt.add (HasDerivAt.add
    (HasDerivAt.sub (HasDerivAt.add (HasDerivAt.sub h4 h5) h6) h7) s4) s5) s6) s7
  refine hall.congr_deriv ?_
  norm_num
  ring

lemma deriv_smoothstep (x : ℝ) :
    deriv smoothstep x
      = 140 * truncPow 3 x - 420 * truncPow 4 x + 420 * truncPow 5 x - 140 * truncPow 6 x
        + 140 * truncPow 3 (x - 1) + 420 * truncPow 4 (x - 1) + 420 * truncPow 5 (x - 1)
        + 140 * truncPow 6 (x - 1) :=
  (hasDerivAt_smoothstep x).deriv

lemma deriv_smoothstep_of_mem_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    deriv smoothstep x = 140 * (x * (1 - x)) ^ 3 := by
  have hx1 : x - 1 ≤ 0 := by linarith
  have hq : ∀ n : ℕ, n ≠ 0 → truncPow n (x - 1) = 0 := fun n hn => truncPow_of_nonpos hx1 hn
  rw [deriv_smoothstep, truncPow_of_nonneg h0 3, truncPow_of_nonneg h0 4,
    truncPow_of_nonneg h0 5, truncPow_of_nonneg h0 6, hq 3 (by norm_num), hq 4 (by norm_num),
    hq 5 (by norm_num), hq 6 (by norm_num)]
  ring

lemma deriv_smoothstep_of_nonpos {x : ℝ} (hx : x ≤ 0) : deriv smoothstep x = 0 := by
  have h1 : x - 1 ≤ 0 := by linarith
  have hp : ∀ n : ℕ, n ≠ 0 → truncPow n x = 0 := fun n hn => truncPow_of_nonpos hx hn
  have hq : ∀ n : ℕ, n ≠ 0 → truncPow n (x - 1) = 0 := fun n hn => truncPow_of_nonpos h1 hn
  rw [deriv_smoothstep, hp 3 (by norm_num), hp 4 (by norm_num), hp 5 (by norm_num),
    hp 6 (by norm_num), hq 3 (by norm_num), hq 4 (by norm_num), hq 5 (by norm_num),
    hq 6 (by norm_num)]
  ring

lemma deriv_smoothstep_of_one_le {x : ℝ} (hx : 1 ≤ x) : deriv smoothstep x = 0 := by
  have h0 : (0 : ℝ) ≤ x := by linarith
  have h1 : (0 : ℝ) ≤ x - 1 := by linarith
  rw [deriv_smoothstep, truncPow_of_nonneg h0 3, truncPow_of_nonneg h0 4,
    truncPow_of_nonneg h0 5, truncPow_of_nonneg h0 6, truncPow_of_nonneg h1 3,
    truncPow_of_nonneg h1 4, truncPow_of_nonneg h1 5, truncPow_of_nonneg h1 6]
  ring

lemma abs_deriv_smoothstep_le (x : ℝ) : |deriv smoothstep x| ≤ 35 / 16 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [deriv_smoothstep_of_nonpos hx]
    norm_num
  · rcases le_or_gt x 1 with hx1 | hx1
    · rw [deriv_smoothstep_of_mem_Icc hx.le hx1]
      have hu0 : 0 ≤ x * (1 - x) := mul_nonneg hx.le (by linarith)
      have hu4 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
      have hcube : (x * (1 - x)) ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hu0 hu4 3
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    · rw [deriv_smoothstep_of_one_le hx1.le]
      norm_num

set_option maxHeartbeats 1500000 in

lemma hasDerivAt_deriv_smoothstep (x : ℝ) :
    HasDerivAt (deriv smoothstep)
      (420 * truncPow 2 x - 1680 * truncPow 3 x + 2100 * truncPow 4 x - 840 * truncPow 5 x
        + 420 * truncPow 2 (x - 1) + 1680 * truncPow 3 (x - 1) + 2100 * truncPow 4 (x - 1)
        + 840 * truncPow 5 (x - 1)) x := by
  rw [funext deriv_smoothstep]
  have hshift : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have sh : ∀ n : ℕ, HasDerivAt (fun y : ℝ => truncPow (n + 2) (y - 1))
      (((n : ℝ) + 2) * truncPow (n + 1) (x - 1) * 1) x := fun n => by
    simpa [Function.comp_def] using HasDerivAt.comp x (hasDerivAt_truncPow n (x - 1)) hshift
  have h3 := (hasDerivAt_truncPow 1 x).const_mul (140 : ℝ)
  have h4 := (hasDerivAt_truncPow 2 x).const_mul (420 : ℝ)
  have h5 := (hasDerivAt_truncPow 3 x).const_mul (420 : ℝ)
  have h6 := (hasDerivAt_truncPow 4 x).const_mul (140 : ℝ)
  have s3 := (sh 1).const_mul (140 : ℝ)
  have s4 := (sh 2).const_mul (420 : ℝ)
  have s5 := (sh 3).const_mul (420 : ℝ)
  have s6 := (sh 4).const_mul (140 : ℝ)
  have hall := ((((((h3.sub h4).add h5).sub h6).add s3).add s4).add s5).add s6
  refine hall.congr_deriv ?_
  norm_num
  ring

lemma deriv2_smoothstep (x : ℝ) :
    deriv (deriv smoothstep) x
      = 420 * truncPow 2 x - 1680 * truncPow 3 x + 2100 * truncPow 4 x - 840 * truncPow 5 x
        + 420 * truncPow 2 (x - 1) + 1680 * truncPow 3 (x - 1) + 2100 * truncPow 4 (x - 1)
        + 840 * truncPow 5 (x - 1) :=
  (hasDerivAt_deriv_smoothstep x).deriv

set_option maxHeartbeats 1500000 in

lemma hasDerivAt_deriv2_smoothstep (x : ℝ) :
    HasDerivAt (deriv (deriv smoothstep))
      (840 * truncPow 1 x - 5040 * truncPow 2 x + 8400 * truncPow 3 x - 4200 * truncPow 4 x
        + 840 * truncPow 1 (x - 1) + 5040 * truncPow 2 (x - 1) + 8400 * truncPow 3 (x - 1)
        + 4200 * truncPow 4 (x - 1)) x := by
  rw [funext deriv2_smoothstep]
  have hshift : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have sh : ∀ n : ℕ, HasDerivAt (fun y : ℝ => truncPow (n + 2) (y - 1))
      (((n : ℝ) + 2) * truncPow (n + 1) (x - 1) * 1) x := fun n => by
    simpa [Function.comp_def] using HasDerivAt.comp x (hasDerivAt_truncPow n (x - 1)) hshift
  have h2 := (hasDerivAt_truncPow 0 x).const_mul (420 : ℝ)
  have h3 := (hasDerivAt_truncPow 1 x).const_mul (1680 : ℝ)
  have h4 := (hasDerivAt_truncPow 2 x).const_mul (2100 : ℝ)
  have h5 := (hasDerivAt_truncPow 3 x).const_mul (840 : ℝ)
  have s2 := (sh 0).const_mul (420 : ℝ)
  have s3 := (sh 1).const_mul (1680 : ℝ)
  have s4 := (sh 2).const_mul (2100 : ℝ)
  have s5 := (sh 3).const_mul (840 : ℝ)
  have hall := ((((((h2.sub h3).add h4).sub h5).add s2).add s3).add s4).add s5
  refine hall.congr_deriv ?_
  norm_num
  ring

lemma deriv3_smoothstep (x : ℝ) :
    deriv (deriv (deriv smoothstep)) x
      = 840 * truncPow 1 x - 5040 * truncPow 2 x + 8400 * truncPow 3 x - 4200 * truncPow 4 x
        + 840 * truncPow 1 (x - 1) + 5040 * truncPow 2 (x - 1) + 8400 * truncPow 3 (x - 1)
        + 4200 * truncPow 4 (x - 1) :=
  (hasDerivAt_deriv2_smoothstep x).deriv

lemma deriv2_smoothstep_of_mem_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    deriv (deriv smoothstep) x = 420 * (x * (1 - x)) ^ 2 * (1 - 2 * x) := by
  have hx1 : x - 1 ≤ 0 := by linarith
  have hq : ∀ n : ℕ, n ≠ 0 → truncPow n (x - 1) = 0 := fun n hn => truncPow_of_nonpos hx1 hn
  rw [deriv2_smoothstep, truncPow_of_nonneg h0 2, truncPow_of_nonneg h0 3,
    truncPow_of_nonneg h0 4, truncPow_of_nonneg h0 5, hq 2 (by norm_num), hq 3 (by norm_num),
    hq 4 (by norm_num), hq 5 (by norm_num)]
  ring

lemma deriv2_smoothstep_of_nonpos {x : ℝ} (hx : x ≤ 0) : deriv (deriv smoothstep) x = 0 := by
  have h1 : x - 1 ≤ 0 := by linarith
  have hp : ∀ n : ℕ, n ≠ 0 → truncPow n x = 0 := fun n hn => truncPow_of_nonpos hx hn
  have hq : ∀ n : ℕ, n ≠ 0 → truncPow n (x - 1) = 0 := fun n hn => truncPow_of_nonpos h1 hn
  rw [deriv2_smoothstep, hp 2 (by norm_num), hp 3 (by norm_num), hp 4 (by norm_num),
    hp 5 (by norm_num), hq 2 (by norm_num), hq 3 (by norm_num), hq 4 (by norm_num),
    hq 5 (by norm_num)]
  ring

lemma deriv2_smoothstep_of_one_le {x : ℝ} (hx : 1 ≤ x) : deriv (deriv smoothstep) x = 0 := by
  have h0 : (0 : ℝ) ≤ x := by linarith
  have h1 : (0 : ℝ) ≤ x - 1 := by linarith
  rw [deriv2_smoothstep, truncPow_of_nonneg h0 2, truncPow_of_nonneg h0 3,
    truncPow_of_nonneg h0 4, truncPow_of_nonneg h0 5, truncPow_of_nonneg h1 2,
    truncPow_of_nonneg h1 3, truncPow_of_nonneg h1 4, truncPow_of_nonneg h1 5]
  ring

lemma abs_deriv2_smoothstep_le (x : ℝ) : |deriv (deriv smoothstep) x| ≤ 105 / 4 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [deriv2_smoothstep_of_nonpos hx]; norm_num
  · rcases le_or_gt x 1 with hx1 | hx1
    · rw [deriv2_smoothstep_of_mem_Icc hx.le hx1]
      have hu0 : 0 ≤ x * (1 - x) := mul_nonneg hx.le (by linarith)
      have hu4 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
      have hsq : (x * (1 - x)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hu0 hu4 2
      have habs : |1 - 2 * x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      rw [abs_mul, abs_of_nonneg (by positivity)]
      nlinarith [abs_nonneg (1 - 2 * x)]
    · rw [deriv2_smoothstep_of_one_le hx1.le]; norm_num

lemma deriv3_smoothstep_of_mem_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    deriv (deriv (deriv smoothstep)) x
      = 840 * (x * (1 - x)) * (1 - 5 * (x * (1 - x))) := by
  have hx1 : x - 1 ≤ 0 := by linarith
  have hq : ∀ n : ℕ, n ≠ 0 → truncPow n (x - 1) = 0 := fun n hn => truncPow_of_nonpos hx1 hn
  rw [deriv3_smoothstep, truncPow_of_nonneg h0 1, truncPow_of_nonneg h0 2,
    truncPow_of_nonneg h0 3, truncPow_of_nonneg h0 4, hq 1 (by norm_num), hq 2 (by norm_num),
    hq 3 (by norm_num), hq 4 (by norm_num)]
  ring

lemma deriv3_smoothstep_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    deriv (deriv (deriv smoothstep)) x = 0 := by
  have h1 : x - 1 ≤ 0 := by linarith
  have hp : ∀ n : ℕ, n ≠ 0 → truncPow n x = 0 := fun n hn => truncPow_of_nonpos hx hn
  have hq : ∀ n : ℕ, n ≠ 0 → truncPow n (x - 1) = 0 := fun n hn => truncPow_of_nonpos h1 hn
  rw [deriv3_smoothstep, hp 1 (by norm_num), hp 2 (by norm_num), hp 3 (by norm_num),
    hp 4 (by norm_num), hq 1 (by norm_num), hq 2 (by norm_num), hq 3 (by norm_num),
    hq 4 (by norm_num)]
  ring

lemma deriv3_smoothstep_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    deriv (deriv (deriv smoothstep)) x = 0 := by
  have h0 : (0 : ℝ) ≤ x := by linarith
  have h1 : (0 : ℝ) ≤ x - 1 := by linarith
  rw [deriv3_smoothstep, truncPow_of_nonneg h0 1, truncPow_of_nonneg h0 2,
    truncPow_of_nonneg h0 3, truncPow_of_nonneg h0 4, truncPow_of_nonneg h1 1,
    truncPow_of_nonneg h1 2, truncPow_of_nonneg h1 3, truncPow_of_nonneg h1 4]
  ring

lemma abs_deriv3_smoothstep_le (x : ℝ) : |deriv (deriv (deriv smoothstep)) x| ≤ 105 / 2 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [deriv3_smoothstep_of_nonpos hx]; norm_num
  · rcases le_or_gt x 1 with hx1 | hx1
    · rw [deriv3_smoothstep_of_mem_Icc hx.le hx1, abs_le]
      have hu0 : 0 ≤ x * (1 - x) := mul_nonneg hx.le (by linarith)
      have hu4 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.2 hu4) (by linarith : (0 : ℝ) ≤ x * (1 - x) + 1 / 20)]
      · nlinarith [sq_nonneg (x * (1 - x) - 1 / 10)]
    · rw [deriv3_smoothstep_of_one_le hx1.le]; norm_num

end RMF
end HarperUnit18

/- Source: RMF.Basic -/
section HarperUnit19
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

structure IsRademacherRMF (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω) : Prop where
  
  measurable_apply : ∀ n, Measurable fun ω => f ω n
  
  iIndepFun_primes : iIndepFun (fun (p : Nat.Primes) ω => f ω p) μ
  
  hasLaw_primes : ∀ p : Nat.Primes, HasLaw (fun ω => f ω p) rademacherLaw μ
  
  apply_of_squarefree : ∀ ω n, Squarefree n → f ω n = ∏ p ∈ n.primeFactors, f ω p
  
  apply_of_not_squarefree : ∀ ω n, ¬ Squarefree n → f ω n = 0

structure IsSteinhausRMF (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω) : Prop where
  
  measurable_apply : ∀ n, Measurable fun ω => f ω n
  
  iIndepFun_primes : iIndepFun (fun (p : Nat.Primes) ω => f ω p) μ
  
  hasLaw_primes : ∀ p : Nat.Primes, HasLaw (fun ω => f ω p) steinhausLaw μ
  
  apply_one : ∀ ω, f ω 1 = 1
  
  apply_mul : ∀ ω m n, f ω (m * n) = f ω m * f ω n

structure IsSquarefreeRMF (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω) : Prop where
  
  measurable_apply : ∀ n, Measurable fun ω => f ω n
  
  iIndepFun_primes : iIndepFun (fun (p : Nat.Primes) ω => f ω p) μ
  
  identDistrib_primes : ∀ p q : Nat.Primes, IdentDistrib (fun ω => f ω p) (fun ω => f ω q) μ μ
  
  centered_primes : ∀ p : Nat.Primes, ∫ ω, f ω p ∂μ = 0
  
  memLp_primes : ∀ p : Nat.Primes, MemLp (fun ω => f ω p) 2 μ
  
  apply_of_squarefree : ∀ ω n, Squarefree n → f ω n = ∏ p ∈ n.primeFactors, f ω p
  
  apply_of_not_squarefree : ∀ ω n, ¬ Squarefree n → f ω n = 0

theorem isRademacherRMF_iff_exists {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} :
    IsRademacherRMF f μ ↔ ∃ X : ℕ → Ω → ℂ,
      IsRademacherPrimeValues X μ ∧ f = fun ω => squarefreeExtension fun p => X p ω := by
  refine ⟨fun hf => ⟨fun n ω => f ω n,
    ⟨fun p _ => hf.measurable_apply p, hf.iIndepFun_primes, fun p hp => hf.hasLaw_primes ⟨p, hp⟩⟩,
    funext fun ω => eq_squarefreeExtension_of_apply (hf.apply_of_squarefree ω)
      (hf.apply_of_not_squarefree ω)⟩, ?_⟩
  rintro ⟨X, hX, rfl⟩
  refine ⟨hX.measurable_squarefreeExtension, ?_, fun p => ?_,
    fun ω n hn => squarefreeExtension_apply_eq_prod_primeFactors _ hn,
    fun ω n hn => squarefreeExtension_apply_of_not_squarefree _ hn⟩
  · convert hX.iIndep using 1
    funext p ω
    exact squarefreeExtension_apply_prime _ p.2
  · convert hX.hasLaw p p.2 using 1
    funext ω
    exact squarefreeExtension_apply_prime _ p.2

theorem isSteinhausRMF_iff_exists {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} :
    IsSteinhausRMF f μ ↔ ∃ X : ℕ → Ω → ℂ,
      IsSteinhausPrimeValues X μ ∧ f = fun ω => compMultExtension fun p => X p ω := by
  refine ⟨fun hf => ⟨fun n ω => f ω n,
    ⟨fun p _ => hf.measurable_apply p, hf.iIndepFun_primes, fun p hp => hf.hasLaw_primes ⟨p, hp⟩⟩,
    funext fun ω => eq_compMultExtension_of_apply_mul (hf.apply_one ω) (hf.apply_mul ω)⟩, ?_⟩
  rintro ⟨X, hX, rfl⟩
  refine ⟨hX.measurable_compMultExtension, ?_, fun p => ?_,
    fun ω => compMultExtension_apply_one _, fun ω m n => compMultExtension_apply_mul' _ m n⟩
  · convert hX.iIndep using 1
    funext p ω
    exact compMultExtension_apply_prime _ p.2
  · convert hX.hasLaw p p.2 using 1
    funext ω
    exact compMultExtension_apply_prime _ p.2

theorem isSquarefreeRMF_iff_exists {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} :
    IsSquarefreeRMF f μ ↔ ∃ X : ℕ → Ω → ℂ,
      IsRMFPrimeValues X μ ∧ f = fun ω => squarefreeExtension fun p => X p ω := by
  refine ⟨fun hf => ⟨fun n ω => f ω n,
    ⟨fun p _ => hf.measurable_apply p, hf.iIndepFun_primes,
      fun p q hp hq => hf.identDistrib_primes ⟨p, hp⟩ ⟨q, hq⟩,
      fun p hp => hf.centered_primes ⟨p, hp⟩, fun p hp => hf.memLp_primes ⟨p, hp⟩⟩,
    funext fun ω => eq_squarefreeExtension_of_apply (hf.apply_of_squarefree ω)
      (hf.apply_of_not_squarefree ω)⟩, ?_⟩
  rintro ⟨X, hX, rfl⟩
  have hp : ∀ p : Nat.Primes, (fun ω => squarefreeExtension (fun q => X q ω) p) = X p :=
    fun p => funext fun ω => squarefreeExtension_apply_prime _ p.2
  refine ⟨fun n => ?_, ?_, fun p q => ?_, fun p => ?_, fun p => ?_,
    fun ω n hn => squarefreeExtension_apply_eq_prod_primeFactors _ hn,
    fun ω n hn => squarefreeExtension_apply_of_not_squarefree _ hn⟩
  · by_cases hn : Squarefree n
    · simp only [squarefreeExtension_apply_of_squarefree _ hn]
      exact Finset.measurable_prod _ fun p hp =>
        hX.measurable p (Nat.prime_of_mem_primeFactors hp)
    · simp only [squarefreeExtension_apply_of_not_squarefree _ hn]
      exact measurable_const
  · convert hX.iIndep using 1
    funext p
    exact hp p
  · rw [hp p, hp q]
    exact hX.identDistrib p q p.2 q.2
  · rw [hp p]
    exact hX.centered p p.2
  · rw [hp p]
    exact hX.memLp p p.2

theorem IsRademacherRMF.exists_primeValues {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsRademacherRMF f μ) : ∃ X : ℕ → Ω → ℂ,
      IsRademacherPrimeValues X μ ∧ f = fun ω => squarefreeExtension fun p => X p ω :=
  isRademacherRMF_iff_exists.1 hf

theorem IsSteinhausRMF.exists_primeValues {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsSteinhausRMF f μ) : ∃ X : ℕ → Ω → ℂ,
      IsSteinhausPrimeValues X μ ∧ f = fun ω => compMultExtension fun p => X p ω :=
  isSteinhausRMF_iff_exists.1 hf

theorem IsSquarefreeRMF.exists_primeValues {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsSquarefreeRMF f μ) : ∃ X : ℕ → Ω → ℂ,
      IsRMFPrimeValues X μ ∧ f = fun ω => squarefreeExtension fun p => X p ω :=
  isSquarefreeRMF_iff_exists.1 hf

theorem IsRademacherPrimeValues.isRademacherRMF {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsRademacherPrimeValues X μ) :
    IsRademacherRMF (fun ω => squarefreeExtension fun p => X p ω) μ :=
  isRademacherRMF_iff_exists.2 ⟨X, hX, rfl⟩

theorem IsSteinhausPrimeValues.isSteinhausRMF {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsSteinhausPrimeValues X μ) :
    IsSteinhausRMF (fun ω => compMultExtension fun p => X p ω) μ :=
  isSteinhausRMF_iff_exists.2 ⟨X, hX, rfl⟩

theorem IsRMFPrimeValues.isSquarefreeRMF {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsRMFPrimeValues X μ) :
    IsSquarefreeRMF (fun ω => squarefreeExtension fun p => X p ω) μ :=
  isSquarefreeRMF_iff_exists.2 ⟨X, hX, rfl⟩

theorem IsRademacherRMF.isSquarefreeRMF {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsRademacherRMF f μ) : IsSquarefreeRMF f μ := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  exact hX.isRMFPrimeValues.isSquarefreeRMF

lemma IsSquarefreeRMF.isMultiplicative {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsSquarefreeRMF f μ) (ω : Ω) : (f ω).IsMultiplicative := by
  obtain ⟨X, -, rfl⟩ := hf.exists_primeValues
  exact isMultiplicative_squarefreeExtension _

lemma IsSteinhausRMF.isMultiplicative {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsSteinhausRMF f μ) (ω : Ω) : (f ω).IsMultiplicative :=
  ⟨hf.apply_one ω, fun {_ _} _ => hf.apply_mul ω _ _⟩

lemma IsRademacherRMF.isMultiplicative {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsRademacherRMF f μ) (ω : Ω) : (f ω).IsMultiplicative :=
  hf.isSquarefreeRMF.isMultiplicative ω

end RMF
end HarperUnit19

/- Source: RMF.Probability.Barrier -/
section HarperUnit20
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω] {G : ℕ → Ω → ℝ} {v : ℕ → ℝ≥0} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

theorem measure_Ioc_neg_le {Z R : Ω → ℝ} {K : ℝ} (hK : 0 ≤ K) (hZ : Measurable Z)
    (hR : Measurable R) (hind : IndepFun Z R μ)
    (hanti : ∀ a b : ℝ, μ.map R (Set.Ioc a (a + b)) ≤ ENNReal.ofReal (K * b)) :
    μ {ω | R ω ∈ Set.Ioc (-Z ω) 0}
      ≤ ENNReal.ofReal K * ∫⁻ ω, ENNReal.ofReal (max (Z ω) 0) ∂μ := by
  have hSmeas : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioc (-p.1) 0} := by
    have hrw : {p : ℝ × ℝ | p.2 ∈ Set.Ioc (-p.1) 0}
        = {p : ℝ × ℝ | -p.1 < p.2} ∩ {p : ℝ × ℝ | p.2 ≤ 0} := by
      ext p
      simp [Set.mem_Ioc]
    rw [hrw]
    exact (measurableSet_lt measurable_fst.neg measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hslice : ∀ z : ℝ, Prod.mk z ⁻¹' {p : ℝ × ℝ | p.2 ∈ Set.Ioc (-p.1) 0}
      = Set.Ioc (-z) 0 := fun z => rfl
  calc μ {ω | R ω ∈ Set.Ioc (-Z ω) 0}
      = ((μ.map Z).prod (μ.map R)) {p : ℝ × ℝ | p.2 ∈ Set.Ioc (-p.1) 0} := by
        rw [← hind.map_prod_eq_prod_map_map hZ.aemeasurable hR.aemeasurable,
          Measure.map_apply (hZ.prodMk hR) hSmeas]
        rfl
    _ = ∫⁻ z, (μ.map R) (Set.Ioc (-z) 0) ∂(μ.map Z) := by
        rw [Measure.prod_apply hSmeas]
        exact lintegral_congr fun z => by rw [hslice z]
    _ ≤ ∫⁻ z, ENNReal.ofReal (K * max z 0) ∂(μ.map Z) := by
        refine lintegral_mono fun z => ?_
        refine le_trans (measure_mono ?_) (hanti (-z) (max z 0))
        rcases le_total 0 z with hz | hz
        · rw [max_eq_left hz, neg_add_cancel]
        · rw [Set.Ioc_eq_empty (by simpa using hz)]
          exact Set.empty_subset _
    _ = ENNReal.ofReal K * ∫⁻ z, ENNReal.ofReal (max z 0) ∂(μ.map Z) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun z => ENNReal.ofReal_mul hK
    _ = ENNReal.ofReal K * ∫⁻ ω, ENNReal.ofReal (max (Z ω) 0) ∂μ := by
        rw [lintegral_map (by fun_prop) hZ]

noncomputable def passageZ (G : ℕ → Ω → ℝ) (c : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  (firstPassage G c k).indicator (fun ω => walk G k ω - c) ω

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
lemma firstPassage_eq_preimage (G : ℕ → Ω → ℝ) (c : ℝ) (k : ℕ) :
    firstPassage G c k = passageZ G c k ⁻¹' Set.Ioi 0 := by
  ext ω
  constructor
  · intro hk
    simp only [Set.mem_preimage, Set.mem_Ioi, passageZ, Set.indicator_of_mem hk]
    linarith [hk.2]
  · intro hz
    by_contra hk
    simp only [Set.mem_preimage, Set.mem_Ioi, passageZ, Set.indicator_of_notMem hk] at hz
    exact lt_irrefl 0 hz

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
lemma passageZ_nonneg (G : ℕ → Ω → ℝ) (c : ℝ) (k : ℕ) (ω : Ω) :
    0 ≤ passageZ G c k ω := by
  by_cases hk : ω ∈ firstPassage G c k
  · simp only [passageZ, Set.indicator_of_mem hk]
    linarith [hk.2]
  · simp [passageZ, Set.indicator_of_notMem hk]

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
lemma max_passageZ_eq (G : ℕ → Ω → ℝ) (c : ℝ) (k : ℕ) (ω : Ω) :
    max (passageZ G c k ω) 0 = passageZ G c k ω :=
  max_eq_left (passageZ_nonneg G c k ω)

noncomputable def overshoot (G : ℕ → Ω → ℝ) (c : ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), passageZ G c k ω

private noncomputable def passageφ (c : ℝ) (k : ℕ) (f : ℕ → ℝ) : ℝ :=
  {g : ℕ → ℝ | (∀ j < k, g j ≤ c) ∧ c < g k}.indicator (fun g => g k - c) f

private lemma measurableSet_passageSet (c : ℝ) (k : ℕ) :
    MeasurableSet {g : ℕ → ℝ | (∀ j < k, g j ≤ c) ∧ c < g k} := by
  have hrw : {g : ℕ → ℝ | (∀ j < k, g j ≤ c) ∧ c < g k}
      = (⋂ j ∈ Set.Iio k, {g : ℕ → ℝ | g j ≤ c}) ∩ {g : ℕ → ℝ | c < g k} := by
    ext g
    simp
  rw [hrw]
  exact (MeasurableSet.biInter (Set.to_countable _) fun j _ =>
    measurableSet_le (measurable_pi_apply j) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_pi_apply k))

private lemma measurable_passageφ (c : ℝ) (k : ℕ) : Measurable (passageφ c k) :=
  Measurable.indicator (by fun_prop) (measurableSet_passageSet c k)

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
private lemma passageφ_comp (G : ℕ → Ω → ℝ) (c : ℝ) (k : ℕ) (ω : Ω) :
    passageφ c k (prefixSums k fun i => G i ω) = passageZ G c k ω := by
  have hmem : (prefixSums k (fun i => G i ω) ∈
      {g : ℕ → ℝ | (∀ j < k, g j ≤ c) ∧ c < g k}) ↔ ω ∈ firstPassage G c k := by
    simp only [Set.mem_setOf_eq, firstPassage]
    rw [prefixSums_comp G le_rfl ω]
    exact and_congr_left fun _ =>
      forall_congr' fun j => forall_congr' fun hj => by rw [prefixSums_comp G hj.le ω]
  by_cases hk : ω ∈ firstPassage G c k
  · rw [passageφ, Set.indicator_of_mem (hmem.mpr hk), passageZ, Set.indicator_of_mem hk,
      prefixSums_comp G le_rfl ω]
  · rw [passageφ, Set.indicator_of_notMem (fun hcon => hk (hmem.mp hcon)), passageZ,
      Set.indicator_of_notMem hk]

omit [IsProbabilityMeasure μ] in
lemma IsGaussianWalk.measurable_passageZ (h : IsGaussianWalk G v μ) (c : ℝ) (k : ℕ) :
    Measurable (passageZ G c k) :=
  Measurable.indicator ((h.measurable_walk k).sub measurable_const)
    (h.measurableSet_firstPassage c k)

omit [IsProbabilityMeasure μ] in

lemma IsGaussianWalk.indepFun_passageZ (h : IsGaussianWalk G v μ) (c : ℝ) {n k : ℕ}
    (hkn : k ≤ n) : IndepFun (passageZ G c k) (fun ω => walk G n ω - walk G k ω) μ := by
  have hcomp := (h.indepFun_prefixSums_blockSums k n).comp (measurable_passageφ c k)
    (measurable_pi_apply n)
  simp only [Function.comp_def] at hcomp
  have h1 : (fun ω => passageφ c k (prefixSums k fun i => G i ω)) = passageZ G c k :=
    funext (passageφ_comp G c k)
  have h2 : (fun ω => (blockSums k n fun i => G i ω) n)
      = fun ω => walk G n ω - walk G k ω :=
    funext fun ω => blockSums_comp G hkn le_rfl ω
  rwa [h1, h2] at hcomp

theorem IsGaussianWalk.half_measure_firstPassage_le (h : IsGaussianWalk G v μ) (c : ℝ)
    {n k : ℕ} (hkn : k ≤ n) (hV : (∑ i ∈ Finset.Ico k n, v i) ≠ 0) :
    μ (firstPassage G c k) * (1 / 2)
      ≤ μ (firstPassage G c k ∩ {ω | walk G n ω ≤ c})
        + ENNReal.ofReal ((√(2 * π * ((∑ i ∈ Finset.Ico k n, v i : ℝ≥0) : ℝ)))⁻¹)
          * ∫⁻ ω, ENNReal.ofReal (max (passageZ G c k ω) 0) ∂μ := by
  have hRmeas : Measurable fun ω => walk G n ω - walk G k ω :=
    (h.measurable_walk n).sub (h.measurable_walk k)
  have hZmeas := h.measurable_passageZ c k
  have hind := h.indepFun_passageZ c hkn
  have hRlaw : μ.map (fun ω => walk G n ω - walk G k ω)
      = gaussianReal 0 (∑ i ∈ Finset.Ico k n, v i) := h.map_walk_sub hkn
  have hsplit : firstPassage G c k ∩ {ω | walk G n ω - walk G k ω ≤ 0}
      = (firstPassage G c k ∩ {ω | walk G n ω ≤ c})
        ∪ (firstPassage G c k ∩
            {ω | walk G n ω - walk G k ω ∈ Set.Ioc (-passageZ G c k ω) 0}) := by
    ext ω
    by_cases hk : ω ∈ firstPassage G c k
    · have hZ : passageZ G c k ω = walk G k ω - c := by
        simp only [passageZ, Set.indicator_of_mem hk]
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq, Set.mem_Ioc, hZ, hk,
        true_and]
      constructor
      · intro hle
        rcases lt_or_ge c (walk G n ω) with hc | hc
        · exact Or.inr ⟨by linarith, hle⟩
        · exact Or.inl hc
      · rintro (hc | ⟨-, h2⟩)
        · linarith [hk.2]
        · exact h2
    · simp [hk]
  have hdisj : Disjoint (firstPassage G c k ∩ {ω | walk G n ω ≤ c})
      (firstPassage G c k ∩
        {ω | walk G n ω - walk G k ω ∈ Set.Ioc (-passageZ G c k ω) 0}) := by
    refine Set.disjoint_left.mpr fun ω h1 h2 => ?_
    have hZ : passageZ G c k ω = walk G k ω - c := by
      simp only [passageZ, Set.indicator_of_mem h1.1]
    have hlow := h2.2.1
    have hup := h1.2
    rw [hZ] at hlow
    simp only [Set.mem_setOf_eq] at hup
    linarith
  have hmeas2 : MeasurableSet (firstPassage G c k ∩
      {ω | walk G n ω - walk G k ω ∈ Set.Ioc (-passageZ G c k ω) 0}) := by
    refine (h.measurableSet_firstPassage c k).inter ?_
    exact (measurableSet_lt hZmeas.neg hRmeas).inter (measurableSet_le hRmeas measurable_const)
  have hprod : μ (firstPassage G c k ∩ {ω | walk G n ω - walk G k ω ≤ 0})
      = μ (firstPassage G c k) * μ {ω | walk G n ω - walk G k ω ≤ 0} := by
    rw [firstPassage_eq_preimage]
    exact hind.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Iic
  have hhalf : (1 : ℝ≥0∞) / 2 ≤ μ {ω | walk G n ω - walk G k ω ≤ 0} := by
    rw [show {ω | walk G n ω - walk G k ω ≤ 0}
        = (fun ω => walk G n ω - walk G k ω) ⁻¹' Set.Iic 0 from rfl,
      ← Measure.map_apply hRmeas measurableSet_Iic, hRlaw]
    exact half_le_gaussianReal_Iic _
  calc μ (firstPassage G c k) * (1 / 2)
      ≤ μ (firstPassage G c k) * μ {ω | walk G n ω - walk G k ω ≤ 0} := by gcongr
    _ = μ (firstPassage G c k ∩ {ω | walk G n ω - walk G k ω ≤ 0}) := hprod.symm
    _ = μ (firstPassage G c k ∩ {ω | walk G n ω ≤ c})
          + μ (firstPassage G c k ∩
              {ω | walk G n ω - walk G k ω ∈ Set.Ioc (-passageZ G c k ω) 0}) := by
        rw [hsplit, measure_union hdisj hmeas2]
    _ ≤ μ (firstPassage G c k ∩ {ω | walk G n ω ≤ c})
          + μ {ω | walk G n ω - walk G k ω ∈ Set.Ioc (-passageZ G c k ω) 0} := by
        gcongr
        exact Set.inter_subset_right
    _ ≤ _ := by
        gcongr
        refine measure_Ioc_neg_le (by positivity) hZmeas hRmeas hind fun a b => ?_
        rw [hRlaw]
        exact measure_Ioc_gaussianReal_le hV a b

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
lemma overshoot_eq_sum_max (G : ℕ → Ω → ℝ) (c : ℝ) (m : ℕ) (ω : Ω) :
    overshoot G c m ω = ∑ k ∈ Finset.range (m + 1), max (passageZ G c k ω) 0 :=
  Finset.sum_congr rfl fun k _ => (max_passageZ_eq G c k ω).symm

theorem IsGaussianWalk.half_measure_exists_le (h : IsGaussianWalk G v μ) (c : ℝ) {vmin : ℝ}
    (hvmin : 0 < vmin) (hv : ∀ i, vmin ≤ (v i : ℝ)) {n m : ℕ} (hmn : 2 * m ≤ n) (hn : 0 < n) :
    μ {ω | ∃ j ≤ m, c < walk G j ω} * (1 / 2)
      ≤ μ ({ω | ∃ j ≤ m, c < walk G j ω} ∩ {ω | walk G n ω ≤ c})
        + ENNReal.ofReal ((√(π * n * vmin))⁻¹)
          * ∫⁻ ω, ENNReal.ofReal (overshoot G c m ω) ∂μ := by
  have hmn' : m ≤ n := by omega
  
  have hVlow : ∀ k ≤ m,
      π * n * vmin ≤ 2 * π * ((∑ i ∈ Finset.Ico k n, v i : ℝ≥0) : ℝ) := by
    intro k hk
    have hcard : (n : ℝ) ≤ 2 * ((Finset.Ico k n).card : ℝ) := by
      rw [Nat.card_Ico]
      have : k ≤ n := hk.trans hmn'
      push_cast [Nat.cast_sub this]
      have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
      have h2 : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith
    have hsum : ((Finset.Ico k n).card : ℝ) * vmin
        ≤ ((∑ i ∈ Finset.Ico k n, v i : ℝ≥0) : ℝ) := by
      push_cast
      calc ((Finset.Ico k n).card : ℝ) * vmin = ∑ _i ∈ Finset.Ico k n, vmin := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.Ico k n, (v i : ℝ) := Finset.sum_le_sum fun i _ => hv i
    have hpi := Real.pi_pos
    calc π * n * vmin ≤ π * (2 * ((Finset.Ico k n).card : ℝ)) * vmin :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hpi.le) hvmin.le
      _ = 2 * π * (((Finset.Ico k n).card : ℝ) * vmin) := by ring
      _ ≤ 2 * π * ((∑ i ∈ Finset.Ico k n, v i : ℝ≥0) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
  have hVne : ∀ k ≤ m, (∑ i ∈ Finset.Ico k n, v i) ≠ 0 := by
    intro k hk hcon
    have hlow := hVlow k hk
    rw [hcon] at hlow
    simp only [NNReal.coe_zero, mul_zero] at hlow
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have : (0 : ℝ) < π * n * vmin := by positivity
    linarith
  have hmeasS : MeasurableSet {ω | walk G n ω ≤ c} :=
    measurableSet_le (h.measurable_walk n) measurable_const
  have hdisj := pairwiseDisjoint_firstPassage G c (Finset.range (m + 1) : Finset ℕ)
  calc μ {ω | ∃ j ≤ m, c < walk G j ω} * (1 / 2)
      = (∑ k ∈ Finset.range (m + 1), μ (firstPassage G c k)) * (1 / 2) := by
        rw [← iUnion_firstPassage G c m,
          measure_biUnion_finset hdisj fun k _ => h.measurableSet_firstPassage c k]
    _ = ∑ k ∈ Finset.range (m + 1), μ (firstPassage G c k) * (1 / 2) := Finset.sum_mul _ _ _
    _ ≤ ∑ k ∈ Finset.range (m + 1), (μ (firstPassage G c k ∩ {ω | walk G n ω ≤ c})
          + ENNReal.ofReal ((√(π * n * vmin))⁻¹)
            * ∫⁻ ω, ENNReal.ofReal (max (passageZ G c k ω) 0) ∂μ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        refine (h.half_measure_firstPassage_le c (hkm.trans hmn') (hVne k hkm)).trans ?_
        have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
        have h1 : (0 : ℝ) < √(π * n * vmin) := by
          have hp : (0 : ℝ) < π * n * vmin := by positivity
          positivity
        have hsq : √(π * n * vmin)
            ≤ √(2 * π * ((∑ i ∈ Finset.Ico k n, v i : ℝ≥0) : ℝ)) :=
          Real.sqrt_le_sqrt (hVlow k hkm)
        have hfac : ENNReal.ofReal ((√(2 * π * ((∑ i ∈ Finset.Ico k n, v i : ℝ≥0) : ℝ)))⁻¹)
            ≤ ENNReal.ofReal ((√(π * n * vmin))⁻¹) :=
          ENNReal.ofReal_le_ofReal ((inv_le_inv₀ (lt_of_lt_of_le h1 hsq) h1).mpr hsq)
        exact add_le_add le_rfl (mul_le_mul' hfac le_rfl)
    _ = (∑ k ∈ Finset.range (m + 1), μ (firstPassage G c k ∩ {ω | walk G n ω ≤ c}))
          + ENNReal.ofReal ((√(π * n * vmin))⁻¹)
            * ∑ k ∈ Finset.range (m + 1),
              ∫⁻ ω, ENNReal.ofReal (max (passageZ G c k ω) 0) ∂μ := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by
        congr 1
        · rw [← iUnion_firstPassage G c m, Set.iUnion₂_inter,
            measure_biUnion_finset (hdisj.mono fun k => Set.inter_subset_left)
              fun k _ => (h.measurableSet_firstPassage c k).inter hmeasS]
        · congr 1
          rw [← lintegral_finsetSum _ fun k _ =>
            ((h.measurable_passageZ c k).max measurable_const).ennreal_ofReal]
          refine lintegral_congr fun ω => ?_
          rw [overshoot_eq_sum_max, ENNReal.ofReal_sum_of_nonneg fun k _ => le_max_right _ _]

noncomputable def barrierProb (μ : Measure Ω) (G : ℕ → Ω → ℝ) (c : ℝ) (n : ℕ) : ℝ :=
  (μ {ω | ∀ j ≤ n, walk G j ω ≤ c}).toReal

omit [IsProbabilityMeasure μ] in
lemma IsGaussianWalk.measurableSet_forall_le (h : IsGaussianWalk G v μ) (c : ℝ) (n : ℕ) :
    MeasurableSet {ω | ∀ j ≤ n, walk G j ω ≤ c} := by
  have hrw : {ω | ∀ j ≤ n, walk G j ω ≤ c} = ⋂ j ∈ Set.Iic n, {ω | walk G j ω ≤ c} := by
    ext ω
    simp
  rw [hrw]
  exact MeasurableSet.biInter (Set.to_countable _) fun j _ =>
    measurableSet_le (h.measurable_walk j) measurable_const

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
lemma compl_forall_le (G : ℕ → Ω → ℝ) (c : ℝ) (n : ℕ) :
    {ω | ∀ j ≤ n, walk G j ω ≤ c}ᶜ = {ω | ∃ j ≤ n, c < walk G j ω} := by
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_le, exists_prop]

lemma measure_exists_gt_toReal (h : IsGaussianWalk G v μ) (c : ℝ) (n : ℕ) :
    (μ {ω | ∃ j ≤ n, c < walk G j ω}).toReal = 1 - barrierProb μ G c n := by
  rw [← compl_forall_le G c n, prob_compl_eq_one_sub (h.measurableSet_forall_le c n),
    ENNReal.toReal_sub_of_le prob_le_one (by finiteness), ENNReal.toReal_one, barrierProb]

lemma IsGaussianWalk.half_le_measure_gt (h : IsGaussianWalk G v μ) (c : ℝ) {n : ℕ}
    (hVn : (∑ i ∈ Finset.range n, v i) ≠ 0) :
    (1 : ℝ≥0∞) / 2 ≤ μ {ω | c < walk G n ω}
      + ENNReal.ofReal ((√(2 * π * ((∑ i ∈ Finset.range n, v i : ℝ≥0) : ℝ)))⁻¹ * (c + 1)) := by
  have hsub : Set.Ici (0 : ℝ) ⊆ Set.Ioi c ∪ Set.Ioc (-1) ((-1) + (c + 1)) := by
    intro x hx
    simp only [Set.mem_Ici] at hx
    rcases lt_or_ge c x with hcx | hcx
    · exact Or.inl hcx
    · refine Or.inr ⟨by linarith, by linarith⟩
  have hgt : μ {ω | c < walk G n ω}
      = gaussianReal 0 (∑ i ∈ Finset.range n, v i) (Set.Ioi c) := by
    rw [← h.map_walk n, Measure.map_apply (h.measurable_walk n) measurableSet_Ioi]
    rfl
  calc (1 : ℝ≥0∞) / 2
      ≤ gaussianReal 0 (∑ i ∈ Finset.range n, v i) (Set.Ici 0) := half_le_gaussianReal_Ici _
    _ ≤ gaussianReal 0 (∑ i ∈ Finset.range n, v i) (Set.Ioi c)
        + gaussianReal 0 (∑ i ∈ Finset.range n, v i) (Set.Ioc (-1) ((-1) + (c + 1))) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ _ := by
        rw [hgt]
        exact add_le_add le_rfl (measure_Ioc_gaussianReal_le hVn _ _)

theorem IsGaussianWalk.barrierProb_recursion (h : IsGaussianWalk G v μ) {c : ℝ} (hc : 0 ≤ c)
    {vmin : ℝ} (hvmin : 0 < vmin) (hv : ∀ i, vmin ≤ (v i : ℝ)) {D₀ : ℝ} (hD₀ : 0 ≤ D₀)
    (hD : ∀ m, ∫⁻ ω, ENNReal.ofReal (overshoot G c m ω) ∂μ ≤ ENNReal.ofReal D₀)
    {n m : ℕ} (hmn : 2 * m ≤ n) (hn : 0 < n) :
    barrierProb μ G c n ≤ barrierProb μ G c m / 2
      + (c + 1) / √(2 * π * (n * vmin)) + D₀ / √(π * n * vmin) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hVn : (n : ℝ) * vmin ≤ ((∑ i ∈ Finset.range n, v i : ℝ≥0) : ℝ) := by
    push_cast
    calc (n : ℝ) * vmin = ∑ _i ∈ Finset.range n, vmin := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range n, (v i : ℝ) := Finset.sum_le_sum fun i _ => hv i
  have hVne : (∑ i ∈ Finset.range n, v i) ≠ 0 := by
    intro hcon
    rw [hcon] at hVn
    simp only [NNReal.coe_zero] at hVn
    nlinarith
  
  have hsubU : {ω | c < walk G n ω}
      ∪ ({ω | ∃ j ≤ m, c < walk G j ω} ∩ {ω | walk G n ω ≤ c})
      ⊆ {ω | ∃ j ≤ n, c < walk G j ω} := by
    rintro ω (hω | ⟨⟨j, hjm, hj⟩, -⟩)
    · exact ⟨n, le_rfl, hω⟩
    · exact ⟨j, hjm.trans (by omega), hj⟩
  have hdisjU : Disjoint {ω | c < walk G n ω}
      ({ω | ∃ j ≤ m, c < walk G j ω} ∩ {ω | walk G n ω ≤ c}) := by
    refine Set.disjoint_left.mpr fun ω h1 h2 => ?_
    have hA : c < walk G n ω := h1
    have hB : walk G n ω ≤ c := h2.2
    linarith
  have hmeas2 : MeasurableSet ({ω | ∃ j ≤ m, c < walk G j ω} ∩ {ω | walk G n ω ≤ c}) := by
    rw [← compl_forall_le G c m]
    exact (h.measurableSet_forall_le c m).compl.inter
      (measurableSet_le (h.measurable_walk n) measurable_const)
  have hU : μ {ω | c < walk G n ω}
      + μ ({ω | ∃ j ≤ m, c < walk G j ω} ∩ {ω | walk G n ω ≤ c})
      ≤ μ {ω | ∃ j ≤ n, c < walk G j ω} := by
    rw [← measure_union hdisjU hmeas2]
    exact measure_mono hsubU
  
  have hmain : (1 : ℝ≥0∞) / 2 + μ {ω | ∃ j ≤ m, c < walk G j ω} * (1 / 2)
      ≤ μ {ω | ∃ j ≤ n, c < walk G j ω}
        + ENNReal.ofReal ((√(2 * π * ((∑ i ∈ Finset.range n, v i : ℝ≥0) : ℝ)))⁻¹ * (c + 1))
        + ENNReal.ofReal ((√(π * n * vmin))⁻¹ * D₀) := by
    have h1 := h.half_le_measure_gt c hVne
    have h2 := h.half_measure_exists_le c hvmin hv hmn hn
    have h3 : ENNReal.ofReal ((√(π * n * vmin))⁻¹)
        * ∫⁻ ω, ENNReal.ofReal (overshoot G c m ω) ∂μ
        ≤ ENNReal.ofReal ((√(π * n * vmin))⁻¹ * D₀) := by
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' le_rfl (hD m)
    calc (1 : ℝ≥0∞) / 2 + μ {ω | ∃ j ≤ m, c < walk G j ω} * (1 / 2)
        ≤ (μ {ω | c < walk G n ω}
            + ENNReal.ofReal ((√(2 * π * ((∑ i ∈ Finset.range n, v i : ℝ≥0) : ℝ)))⁻¹ * (c + 1)))
          + (μ ({ω | ∃ j ≤ m, c < walk G j ω} ∩ {ω | walk G n ω ≤ c})
            + ENNReal.ofReal ((√(π * n * vmin))⁻¹ * D₀)) := add_le_add h1 (h2.trans (by gcongr))
      _ = (μ {ω | c < walk G n ω}
            + μ ({ω | ∃ j ≤ m, c < walk G j ω} ∩ {ω | walk G n ω ≤ c}))
          + ENNReal.ofReal ((√(2 * π * ((∑ i ∈ Finset.range n, v i : ℝ≥0) : ℝ)))⁻¹ * (c + 1))
          + ENNReal.ofReal ((√(π * n * vmin))⁻¹ * D₀) := by ring
      _ ≤ _ := by gcongr
  
  have hfin : ∀ s : Set Ω, μ s ≠ ⊤ := fun s => measure_ne_top μ s
  have htoReal := ENNReal.toReal_mono (by finiteness) hmain
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    measure_exists_gt_toReal h c n, measure_exists_gt_toReal h c m] at htoReal
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at htoReal
  
  have hsqrt1 : (c + 1) / √(2 * π * ((n : ℝ) * vmin))
      ≥ (√(2 * π * ((∑ i ∈ Finset.range n, v i : ℝ≥0) : ℝ)))⁻¹ * (c + 1) := by
    rw [ge_iff_le, div_eq_inv_mul]
    have hb : (0 : ℝ) < √(2 * π * ((n : ℝ) * vmin)) := by
      have : (0 : ℝ) < 2 * π * ((n : ℝ) * vmin) := by positivity
      positivity
    have hle : √(2 * π * ((n : ℝ) * vmin))
        ≤ √(2 * π * ((∑ i ∈ Finset.range n, v i : ℝ≥0) : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      nlinarith [Real.pi_pos]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (lt_of_lt_of_le hb hle) hb).mpr hle)
      (by linarith)
  have hsqrt2 : (√(π * n * vmin))⁻¹ * D₀ = D₀ / √(π * n * vmin) := by
    rw [div_eq_inv_mul]
  linarith [htoReal, hsqrt1]

lemma iterate_halving {q : ℕ → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (hq1 : ∀ n, q n ≤ 1)
    (hrec : ∀ n, 4 ≤ n → q n ≤ q (n / 2) / 2 + κ / √n) :
    ∀ n, 1 ≤ n → q n ≤ (√3 + 5 * κ) / √n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hsq : (0 : ℝ) < √n := Real.sqrt_pos.mpr hnpos
    have hC : √3 ≤ √3 + 5 * κ := by linarith
    by_cases hn4 : 4 ≤ n
    · 
      have hhalf : 1 ≤ n / 2 := by omega
      have hlt : n / 2 < n := by omega
      have hIH := ih (n / 2) hlt hhalf
      have hh : (0 : ℝ) < √((n / 2 : ℕ) : ℝ) := by
        have : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hhalf
        exact Real.sqrt_pos.mpr this
      
      have hten : 4 * (n : ℝ) ≤ 10 * ((n / 2 : ℕ) : ℝ) := by
        have h45 : 4 * n ≤ 10 * (n / 2) := by omega
        exact_mod_cast h45
      have hCpos : (0 : ℝ) ≤ √3 + 5 * κ := by positivity
      have hkey : 2 * √n ≤ √10 * √((n / 2 : ℕ) : ℝ) := by
        have h1 : √(4 * (n : ℝ)) ≤ √(10 * ((n / 2 : ℕ) : ℝ)) := Real.sqrt_le_sqrt hten
        rwa [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num),
          show √(4 : ℝ) = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
      have hstep : (√3 + 5 * κ) / √((n / 2 : ℕ) : ℝ) / 2
          ≤ (√10 / 4) * ((√3 + 5 * κ) / √n) := by
        have hrw : (√10 / 4) * ((√3 + 5 * κ) / √n) = (√10 * (√3 + 5 * κ)) / (4 * √n) := by
          field_simp
        rw [div_div, hrw, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hkey hCpos]
      have hfin : (√10 / 4) * ((√3 + 5 * κ) / √n) + κ / √n ≤ (√3 + 5 * κ) / √n := by
        rw [← sub_nonneg]
        have hs10 : √10 * √10 = 10 := Real.mul_self_sqrt (by norm_num)
        have hs3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
        have hid : (√3 + 5 * κ) / √n - ((√10 / 4) * ((√3 + 5 * κ) / √n) + κ / √n)
            = ((1 - √10 / 4) * (√3 + 5 * κ) - κ) / √n := by
          field_simp
          ring
        rw [hid]
        refine div_nonneg ?_ hsq.le
        have h10 : √10 ≤ 3.1623 := by nlinarith [hs10, Real.sqrt_nonneg 10]
        have h31 : (1.73 : ℝ) ≤ √3 := by nlinarith [hs3, Real.sqrt_nonneg 3]
        nlinarith [h10, h31, hκ, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - √10 / 4) hκ]
      calc q n ≤ q (n / 2) / 2 + κ / √n := hrec n hn4
        _ ≤ (√3 + 5 * κ) / √((n / 2 : ℕ) : ℝ) / 2 + κ / √n := by gcongr
        _ ≤ (√10 / 4) * ((√3 + 5 * κ) / √n) + κ / √n := by gcongr
        _ ≤ (√3 + 5 * κ) / √n := hfin
    · 
      have hn3 : (n : ℝ) ≤ 3 := by
        have : n ≤ 3 := by omega
        exact_mod_cast this
      have : √n ≤ √3 := Real.sqrt_le_sqrt hn3
      calc q n ≤ 1 := hq1 n
        _ = √n / √n := (div_self hsq.ne').symm
        _ ≤ (√3 + 5 * κ) / √n := by
            gcongr
            exact this.trans hC

theorem IsGaussianWalk.barrierProb_le (h : IsGaussianWalk G v μ) {c : ℝ} (hc : 0 ≤ c)
    {vmin : ℝ} (hvmin : 0 < vmin) (hv : ∀ i, vmin ≤ (v i : ℝ)) {D₀ : ℝ} (hD₀ : 0 ≤ D₀)
    (hD : ∀ m, ∫⁻ ω, ENNReal.ofReal (overshoot G c m ω) ∂μ ≤ ENNReal.ofReal D₀) {n : ℕ}
    (hn : 1 ≤ n) :
    barrierProb μ G c n
      ≤ (√3 + 5 * ((c + 1) / √(2 * π * vmin) + D₀ / √(π * vmin))) / √n := by
  set κ := (c + 1) / √(2 * π * vmin) + D₀ / √(π * vmin) with hκdef
  have hκ : 0 ≤ κ := by positivity
  have hq1 : ∀ j, barrierProb μ G c j ≤ 1 := fun j => by
    rw [barrierProb, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono (by finiteness) prob_le_one
  have hrec : ∀ j, 4 ≤ j → barrierProb μ G c j ≤ barrierProb μ G c (j / 2) / 2 + κ / √j := by
    intro j hj
    have hjpos : 0 < j := by omega
    refine (h.barrierProb_recursion hc hvmin hv hD₀ hD (m := j / 2) (by omega) hjpos).trans ?_
    have e1 : √(2 * π * ((j : ℝ) * vmin)) = √(2 * π * vmin) * √j := by
      rw [show 2 * π * ((j : ℝ) * vmin) = (2 * π * vmin) * j by ring,
        Real.sqrt_mul (by positivity)]
    have e2 : √(π * (j : ℝ) * vmin) = √(π * vmin) * √j := by
      rw [show π * (j : ℝ) * vmin = (π * vmin) * j by ring, Real.sqrt_mul (by positivity)]
    have hs1 : √(2 * π * vmin) ≠ 0 := by positivity
    have hs2 : √(π * vmin) ≠ 0 := by positivity
    have hs3 : √((j : ℝ)) ≠ 0 := by
      have hjr : (0 : ℝ) < j := by exact_mod_cast hjpos
      positivity
    have heq : ((c + 1) / √(2 * π * vmin) + D₀ / √(π * vmin)) / √((j : ℝ))
        = (c + 1) / (√(2 * π * vmin) * √((j : ℝ)))
          + D₀ / (√(π * vmin) * √((j : ℝ))) := by
      field_simp
    rw [e1, e2, hκdef, heq]
    linarith
  exact iterate_halving hκ hq1 hrec n hn

end RMF
end HarperUnit20

/- Source: RMF.Probability.Result1Lower -/
section HarperUnit21
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace RMF

universe u

section On

variable {Ω : Type*} [MeasurableSpace Ω]

def Result1LowerOn (G : ℕ → Ω → ℝ) (μ : Measure Ω) (vmin R α : ℝ) : Prop :=
  ∀ a : ℝ, R ≤ a → ∀ n : ℕ, 1 ≤ n →
    2 * Real.log n ^ 20 ≤ (n : ℝ) → 2 * Real.log n ^ 8 ≤ (n : ℝ) * vmin →
    ∀ hf : ℕ → ℝ, (∀ j, 1 ≤ j → j ≤ n → -(10 * Real.log j) ≤ hf j) →
      α * min 1 (a / Real.sqrt n)
        ≤ (μ {ω | ∀ j, 1 ≤ j → j ≤ n → walk G j ω ≤ a + hf j}).toReal

end On

def Result1Lower (vmin vmax R α : ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (G : ℕ → Ω → ℝ)
    (v : ℕ → ℝ≥0), IsGaussianWalk G v μ → VarBracket v vmin vmax → Result1LowerOn G μ vmin R α

lemma Result1Lower.on {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ℕ → Ω → ℝ} {v : ℕ → ℝ≥0} {vmin vmax R α : ℝ} (h : Result1Lower.{u} vmin vmax R α)
    (hG : IsGaussianWalk G v μ) (hv : VarBracket v vmin vmax) : Result1LowerOn G μ vmin R α :=
  h Ω μ G v hG hv

end RMF
end HarperUnit21

/- Source: RMF.Analysis.SmoothIndicator -/
section HarperUnit22
namespace RMF

noncomputable def window (δ a b x : ℝ) : ℝ :=
  smoothstep ((x - a) / δ) * smoothstep ((b - x) / δ)

lemma window_nonneg (δ a b x : ℝ) : 0 ≤ window δ a b x :=
  mul_nonneg (smoothstep_nonneg _) (smoothstep_nonneg _)

lemma window_le_one (δ a b x : ℝ) : window δ a b x ≤ 1 := by
  have h₁ := smoothstep_nonneg ((x - a) / δ)
  have h₂ := smoothstep_le_one ((x - a) / δ)
  have h₃ := smoothstep_nonneg ((b - x) / δ)
  have h₄ := smoothstep_le_one ((b - x) / δ)
  rw [window]
  nlinarith

lemma window_eq_zero_of_le {δ a b x : ℝ} (hδ : 0 < δ) (hx : x ≤ a) : window δ a b x = 0 := by
  rw [window, smoothstep_of_nonpos (by apply div_nonpos_of_nonpos_of_nonneg <;> linarith),
    zero_mul]

lemma window_eq_zero_of_ge {δ a b x : ℝ} (hδ : 0 < δ) (hx : b ≤ x) : window δ a b x = 0 := by
  have h : smoothstep ((b - x) / δ) = 0 :=
    smoothstep_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  rw [window, h, mul_zero]

lemma window_eq_one_of_mem_Icc {δ a b x : ℝ} (hδ : 0 < δ) (h₁ : a + δ ≤ x) (h₂ : x ≤ b - δ) :
    window δ a b x = 1 := by
  rw [window, smoothstep_of_one_le (by rw [le_div_iff₀ hδ]; linarith),
    smoothstep_of_one_le (by rw [le_div_iff₀ hδ]; linarith), one_mul]

lemma contDiff_window (δ a b : ℝ) : ContDiff ℝ 3 (window δ a b) := by
  have h₁ : ContDiff ℝ 3 fun x : ℝ => smoothstep ((x - a) / δ) :=
    contDiff_smoothstep.comp ((contDiff_id.sub contDiff_const).div_const δ)
  have h₂ : ContDiff ℝ 3 fun x : ℝ => smoothstep ((b - x) / δ) :=
    contDiff_smoothstep.comp ((contDiff_const.sub contDiff_id).div_const δ)
  exact ContDiff.mul h₁ h₂

noncomputable def smoothIndicatorLower (δ u v : ℝ) : ℝ → ℝ := window δ u v

noncomputable def smoothIndicatorUpper (δ u v : ℝ) : ℝ → ℝ := window δ (u - δ) (v + δ)

lemma contDiff_smoothIndicatorLower (δ u v : ℝ) : ContDiff ℝ 3 (smoothIndicatorLower δ u v) :=
  contDiff_window δ u v

lemma contDiff_smoothIndicatorUpper (δ u v : ℝ) : ContDiff ℝ 3 (smoothIndicatorUpper δ u v) :=
  contDiff_window δ (u - δ) (v + δ)

lemma smoothIndicatorLower_nonneg (δ u v x : ℝ) : 0 ≤ smoothIndicatorLower δ u v x :=
  window_nonneg _ _ _ _

lemma smoothIndicatorUpper_le_one (δ u v x : ℝ) : smoothIndicatorUpper δ u v x ≤ 1 :=
  window_le_one _ _ _ _

lemma smoothIndicatorUpper_eq_one_of_mem_Icc {δ u v x : ℝ} (hδ : 0 < δ) (h₁ : u ≤ x)
    (h₂ : x ≤ v) : smoothIndicatorUpper δ u v x = 1 :=
  window_eq_one_of_mem_Icc hδ (by linarith) (by linarith)

lemma indicator_le_smoothIndicatorUpper {δ u v : ℝ} (hδ : 0 < δ) (x : ℝ) :
    (Set.Icc u v).indicator (1 : ℝ → ℝ) x ≤ smoothIndicatorUpper δ u v x := by
  by_cases hx : x ∈ Set.Icc u v
  · rw [Set.indicator_of_mem hx, smoothIndicatorUpper_eq_one_of_mem_Icc hδ hx.1 hx.2,
      Pi.one_apply]
  · rw [Set.indicator_of_notMem hx]
    exact window_nonneg _ _ _ _

lemma smoothIndicatorLower_le_indicator_Ioc {δ u v : ℝ} (hδ : 0 < δ) (x : ℝ) :
    smoothIndicatorLower δ u v x ≤ (Set.Ioc u v).indicator (1 : ℝ → ℝ) x := by
  by_cases hx : x ∈ Set.Ioc u v
  · rw [Set.indicator_of_mem hx]
    exact window_le_one _ _ _ _
  · rw [Set.indicator_of_notMem hx]
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with h | h
    · exact le_of_eq (window_eq_zero_of_le hδ h)
    · exact le_of_eq (window_eq_zero_of_ge hδ h.le)

lemma indicator_Ioc_le_smoothIndicatorUpper {δ u v : ℝ} (hδ : 0 < δ) (x : ℝ) :
    (Set.Ioc u v).indicator (1 : ℝ → ℝ) x ≤ smoothIndicatorUpper δ u v x := by
  refine le_trans ?_ (indicator_le_smoothIndicatorUpper hδ x)
  by_cases hx : x ∈ Set.Ioc u v
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.Ioc_subset_Icc_self hx)]
  · rw [Set.indicator_of_notMem hx]
    by_cases hx' : x ∈ Set.Icc u v
    · rw [Set.indicator_of_mem hx']; exact zero_le_one
    · rw [Set.indicator_of_notMem hx']

lemma smoothIndicatorUpper_eq_lower_of_notMem {δ u v x : ℝ} (hδ : 0 < δ)
    (hx : x ∉ Set.Icc (u - δ) (u + δ) ∪ Set.Icc (v - δ) (v + δ)) :
    smoothIndicatorUpper δ u v x = smoothIndicatorLower δ u v x := by
  simp only [Set.mem_union, Set.mem_Icc, not_or, not_and_or, not_le] at hx
  obtain ⟨h₁, h₂⟩ := hx
  rcases h₁ with h₁ | h₁
  · 
    rw [smoothIndicatorUpper, window_eq_zero_of_le hδ h₁.le, smoothIndicatorLower,
      window_eq_zero_of_le hδ (by linarith)]
  · rcases h₂ with h₂ | h₂
    · 
      rw [smoothIndicatorUpper, window_eq_one_of_mem_Icc hδ (by linarith) (by linarith),
        smoothIndicatorLower, window_eq_one_of_mem_Icc hδ h₁.le h₂.le]
    · 
      rw [smoothIndicatorUpper, window_eq_zero_of_ge hδ h₂.le, smoothIndicatorLower,
        window_eq_zero_of_ge hδ (by linarith)]

lemma smoothIndicatorUpper_sub_lower_le_indicator {δ u v : ℝ} (hδ : 0 < δ) (x : ℝ) :
    smoothIndicatorUpper δ u v x - smoothIndicatorLower δ u v x
      ≤ (Set.Icc (u - δ) (u + δ) ∪ Set.Icc (v - δ) (v + δ)).indicator (1 : ℝ → ℝ) x := by
  by_cases hx : x ∈ Set.Icc (u - δ) (u + δ) ∪ Set.Icc (v - δ) (v + δ)
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    have h₁ := smoothIndicatorUpper_le_one δ u v x
    have h₂ := smoothIndicatorLower_nonneg δ u v x
    linarith
  · rw [Set.indicator_of_notMem hx, smoothIndicatorUpper_eq_lower_of_notMem hδ hx, sub_self]

lemma hasDerivAt_smoothstep' (x : ℝ) : HasDerivAt smoothstep (deriv smoothstep x) x := by
  rw [deriv_smoothstep]
  exact hasDerivAt_smoothstep x

lemma hasDerivAt_deriv_smoothstep' (x : ℝ) :
    HasDerivAt (deriv smoothstep) (deriv (deriv smoothstep) x) x := by
  rw [deriv2_smoothstep]
  exact hasDerivAt_deriv_smoothstep x

lemma hasDerivAt_deriv2_smoothstep' (x : ℝ) :
    HasDerivAt (deriv (deriv smoothstep)) (deriv (deriv (deriv smoothstep)) x) x := by
  rw [deriv3_smoothstep]
  exact hasDerivAt_deriv2_smoothstep x

lemma hasDerivAt_comp_rise {F Fd : ℝ → ℝ} (hF : ∀ y, HasDerivAt F (Fd y) y) (δ a x : ℝ) :
    HasDerivAt (fun y : ℝ => F ((y - a) / δ)) (Fd ((x - a) / δ) / δ) x := by
  have hin : HasDerivAt (fun y : ℝ => (y - a) / δ) (1 / δ) x :=
    ((hasDerivAt_id x).sub_const a).div_const δ
  exact (HasDerivAt.comp x (hF ((x - a) / δ)) hin).congr_deriv (by ring)

lemma hasDerivAt_comp_fall {F Fd : ℝ → ℝ} (hF : ∀ y, HasDerivAt F (Fd y) y) (δ b x : ℝ) :
    HasDerivAt (fun y : ℝ => F ((b - y) / δ)) (-(Fd ((b - x) / δ) / δ)) x := by
  have hin : HasDerivAt (fun y : ℝ => (b - y) / δ) (-1 / δ) x :=
    (((hasDerivAt_const x b).sub (hasDerivAt_id x)).div_const δ).congr_deriv (by ring)
  exact (HasDerivAt.comp x (hF ((b - x) / δ)) hin).congr_deriv (by ring)

lemma hasDerivAt_rise (δ a x : ℝ) :
    HasDerivAt (fun y : ℝ => smoothstep ((y - a) / δ))
      (deriv smoothstep ((x - a) / δ) / δ) x :=
  hasDerivAt_comp_rise hasDerivAt_smoothstep' δ a x

lemma hasDerivAt_rise₁ (δ a x : ℝ) :
    HasDerivAt (fun y : ℝ => deriv smoothstep ((y - a) / δ) / δ)
      (deriv (deriv smoothstep) ((x - a) / δ) / δ / δ) x :=
  (hasDerivAt_comp_rise hasDerivAt_deriv_smoothstep' δ a x).div_const δ

lemma hasDerivAt_rise₂ (δ a x : ℝ) :
    HasDerivAt (fun y : ℝ => deriv (deriv smoothstep) ((y - a) / δ) / δ / δ)
      (deriv (deriv (deriv smoothstep)) ((x - a) / δ) / δ / δ / δ) x :=
  ((hasDerivAt_comp_rise hasDerivAt_deriv2_smoothstep' δ a x).div_const δ).div_const δ

lemma hasDerivAt_fall (δ b x : ℝ) :
    HasDerivAt (fun y : ℝ => smoothstep ((b - y) / δ))
      (-(deriv smoothstep ((b - x) / δ) / δ)) x :=
  hasDerivAt_comp_fall hasDerivAt_smoothstep' δ b x

lemma hasDerivAt_fall₁ (δ b x : ℝ) :
    HasDerivAt (fun y : ℝ => -(deriv smoothstep ((b - y) / δ) / δ))
      (deriv (deriv smoothstep) ((b - x) / δ) / δ / δ) x :=
  (((hasDerivAt_comp_fall hasDerivAt_deriv_smoothstep' δ b x).div_const δ).neg).congr_deriv
    (by ring)

lemma hasDerivAt_fall₂ (δ b x : ℝ) :
    HasDerivAt (fun y : ℝ => deriv (deriv smoothstep) ((b - y) / δ) / δ / δ)
      (-(deriv (deriv (deriv smoothstep)) ((b - x) / δ) / δ / δ / δ)) x :=
  (((hasDerivAt_comp_fall hasDerivAt_deriv2_smoothstep' δ b x).div_const δ).div_const
    δ).congr_deriv (by ring)

lemma hasDerivAt_window (δ a b x : ℝ) :
    HasDerivAt (window δ a b)
      (deriv smoothstep ((x - a) / δ) / δ * smoothstep ((b - x) / δ)
        + smoothstep ((x - a) / δ) * -(deriv smoothstep ((b - x) / δ) / δ)) x :=
  (hasDerivAt_rise δ a x).mul (hasDerivAt_fall δ b x)

lemma deriv_window (δ a b x : ℝ) :
    deriv (window δ a b) x
      = deriv smoothstep ((x - a) / δ) / δ * smoothstep ((b - x) / δ)
        + smoothstep ((x - a) / δ) * -(deriv smoothstep ((b - x) / δ) / δ) :=
  (hasDerivAt_window δ a b x).deriv

lemma abs_deriv_window_le {δ : ℝ} (hδ : 0 < δ) (a b x : ℝ) :
    |deriv (window δ a b) x| ≤ 35 / 8 / δ := by
  rw [deriv_window]
  have h1 := abs_deriv_smoothstep_le ((x - a) / δ)
  have h2 := abs_deriv_smoothstep_le ((b - x) / δ)
  have h3 : |smoothstep ((b - x) / δ)| ≤ 1 := by
    rw [abs_of_nonneg (smoothstep_nonneg _)]; exact smoothstep_le_one _
  have h4 : |smoothstep ((x - a) / δ)| ≤ 1 := by
    rw [abs_of_nonneg (smoothstep_nonneg _)]; exact smoothstep_le_one _
  calc |deriv smoothstep ((x - a) / δ) / δ * smoothstep ((b - x) / δ)
          + smoothstep ((x - a) / δ) * -(deriv smoothstep ((b - x) / δ) / δ)|
      ≤ |deriv smoothstep ((x - a) / δ) / δ * smoothstep ((b - x) / δ)|
        + |smoothstep ((x - a) / δ) * -(deriv smoothstep ((b - x) / δ) / δ)| := abs_add_le _ _
    _ ≤ 35 / 16 / δ * 1 + 1 * (35 / 16 / δ) := by
        rw [abs_mul, abs_mul, abs_neg, abs_div, abs_div, abs_of_pos hδ]
        gcongr
    _ = 35 / 8 / δ := by ring

lemma deriv_window_eq (δ a b : ℝ) :
    deriv (window δ a b) = fun x =>
      deriv smoothstep ((x - a) / δ) / δ * smoothstep ((b - x) / δ)
        + smoothstep ((x - a) / δ) * -(deriv smoothstep ((b - x) / δ) / δ) :=
  funext (deriv_window δ a b)

lemma hasDerivAt_deriv_window (δ a b x : ℝ) :
    HasDerivAt (deriv (window δ a b))
      (deriv (deriv smoothstep) ((x - a) / δ) / δ / δ * smoothstep ((b - x) / δ)
        + 2 * (deriv smoothstep ((x - a) / δ) / δ
            * -(deriv smoothstep ((b - x) / δ) / δ))
        + smoothstep ((x - a) / δ) * (deriv (deriv smoothstep) ((b - x) / δ) / δ / δ)) x := by
  rw [deriv_window_eq]
  exact (((hasDerivAt_rise₁ δ a x).mul (hasDerivAt_fall δ b x)).add
    ((hasDerivAt_rise δ a x).mul (hasDerivAt_fall₁ δ b x))).congr_deriv (by ring)

lemma deriv2_window (δ a b x : ℝ) :
    deriv (deriv (window δ a b)) x
      = deriv (deriv smoothstep) ((x - a) / δ) / δ / δ * smoothstep ((b - x) / δ)
        + 2 * (deriv smoothstep ((x - a) / δ) / δ
            * -(deriv smoothstep ((b - x) / δ) / δ))
        + smoothstep ((x - a) / δ) * (deriv (deriv smoothstep) ((b - x) / δ) / δ / δ) :=
  (hasDerivAt_deriv_window δ a b x).deriv

lemma deriv2_window_eq (δ a b : ℝ) :
    deriv (deriv (window δ a b)) = fun x =>
      deriv (deriv smoothstep) ((x - a) / δ) / δ / δ * smoothstep ((b - x) / δ)
        + 2 * (deriv smoothstep ((x - a) / δ) / δ
            * -(deriv smoothstep ((b - x) / δ) / δ))
        + smoothstep ((x - a) / δ) * (deriv (deriv smoothstep) ((b - x) / δ) / δ / δ) :=
  funext (deriv2_window δ a b)

lemma hasDerivAt_deriv2_window (δ a b x : ℝ) :
    HasDerivAt (deriv (deriv (window δ a b)))
      (deriv (deriv (deriv smoothstep)) ((x - a) / δ) / δ / δ / δ
            * smoothstep ((b - x) / δ)
        + 3 * (deriv (deriv smoothstep) ((x - a) / δ) / δ / δ
            * -(deriv smoothstep ((b - x) / δ) / δ))
        + 3 * (deriv smoothstep ((x - a) / δ) / δ
            * (deriv (deriv smoothstep) ((b - x) / δ) / δ / δ))
        + smoothstep ((x - a) / δ)
            * -(deriv (deriv (deriv smoothstep)) ((b - x) / δ) / δ / δ / δ)) x := by
  rw [deriv2_window_eq]
  exact ((((hasDerivAt_rise₂ δ a x).mul (hasDerivAt_fall δ b x)).add
    (((hasDerivAt_rise₁ δ a x).mul (hasDerivAt_fall₁ δ b x)).const_mul 2)).add
    ((hasDerivAt_rise δ a x).mul (hasDerivAt_fall₂ δ b x))).congr_deriv (by ring)

lemma deriv3_window (δ a b x : ℝ) :
    deriv (deriv (deriv (window δ a b))) x
      = deriv (deriv (deriv smoothstep)) ((x - a) / δ) / δ / δ / δ
            * smoothstep ((b - x) / δ)
        + 3 * (deriv (deriv smoothstep) ((x - a) / δ) / δ / δ
            * -(deriv smoothstep ((b - x) / δ) / δ))
        + 3 * (deriv smoothstep ((x - a) / δ) / δ
            * (deriv (deriv smoothstep) ((b - x) / δ) / δ / δ))
        + smoothstep ((x - a) / δ)
            * -(deriv (deriv (deriv smoothstep)) ((b - x) / δ) / δ / δ / δ) :=
  (hasDerivAt_deriv2_window δ a b x).deriv

lemma abs_deriv2_window_le {δ : ℝ} (hδ : 0 < δ) (a b x : ℝ) :
    |deriv (deriv (window δ a b)) x| ≤ 63 / δ ^ 2 := by
  have hδ0 : δ ≠ 0 := ne_of_gt hδ
  have hδ2 : (0 : ℝ) < δ ^ 2 := by positivity
  have hs1 : |deriv smoothstep ((x - a) / δ)| ≤ 35 / 16 := abs_deriv_smoothstep_le _
  have hs2 : |deriv smoothstep ((b - x) / δ)| ≤ 35 / 16 := abs_deriv_smoothstep_le _
  have hd1 : |deriv (deriv smoothstep) ((x - a) / δ)| ≤ 105 / 4 := abs_deriv2_smoothstep_le _
  have hd2 : |deriv (deriv smoothstep) ((b - x) / δ)| ≤ 105 / 4 := abs_deriv2_smoothstep_le _
  have hw1 : |smoothstep ((x - a) / δ)| ≤ 1 := by
    rw [abs_of_nonneg (smoothstep_nonneg _)]; exact smoothstep_le_one _
  have hw2 : |smoothstep ((b - x) / δ)| ≤ 1 := by
    rw [abs_of_nonneg (smoothstep_nonneg _)]; exact smoothstep_le_one _
  rw [deriv2_window]
  have hA : |deriv (deriv smoothstep) ((x - a) / δ) / δ / δ * smoothstep ((b - x) / δ)|
      ≤ 105 / 4 / δ ^ 2 := by
    rw [abs_mul, abs_div, abs_div, abs_of_pos hδ, div_div, ← pow_two]
    calc |deriv (deriv smoothstep) ((x - a) / δ)| / δ ^ 2 * |smoothstep ((b - x) / δ)|
        ≤ 105 / 4 / δ ^ 2 * 1 := by gcongr
      _ = 105 / 4 / δ ^ 2 := by ring
  have hB : |2 * (deriv smoothstep ((x - a) / δ) / δ
      * -(deriv smoothstep ((b - x) / δ) / δ))| ≤ 1225 / 128 / δ ^ 2 := by
    rw [abs_mul, abs_mul, abs_neg, abs_div, abs_div, abs_of_pos hδ]
    calc |(2 : ℝ)| * (|deriv smoothstep ((x - a) / δ)| / δ
          * (|deriv smoothstep ((b - x) / δ)| / δ))
        ≤ |(2 : ℝ)| * (35 / 16 / δ * (35 / 16 / δ)) := by gcongr
      _ = 1225 / 128 / δ ^ 2 := by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; field_simp; ring
  have hC : |smoothstep ((x - a) / δ) * (deriv (deriv smoothstep) ((b - x) / δ) / δ / δ)|
      ≤ 105 / 4 / δ ^ 2 := by
    rw [abs_mul, abs_div, abs_div, abs_of_pos hδ, div_div, ← pow_two]
    calc |smoothstep ((x - a) / δ)| * (|deriv (deriv smoothstep) ((b - x) / δ)| / δ ^ 2)
        ≤ 1 * (105 / 4 / δ ^ 2) := by gcongr
      _ = 105 / 4 / δ ^ 2 := by ring
  have hsum : 105 / 4 / δ ^ 2 + 1225 / 128 / δ ^ 2 + 105 / 4 / δ ^ 2 ≤ 63 / δ ^ 2 := by
    rw [show (105 : ℝ) / 4 / δ ^ 2 + 1225 / 128 / δ ^ 2 + 105 / 4 / δ ^ 2
        = 7945 / 128 / δ ^ 2 from by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hδ2.le
  refine le_trans (abs_add_le _ _) ?_
  refine le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_
  linarith

lemma abs_deriv3_window_le {δ : ℝ} (hδ : 0 < δ) (a b x : ℝ) :
    |deriv (deriv (deriv (window δ a b))) x| ≤ 450 / δ ^ 3 := by
  have hδ0 : δ ≠ 0 := ne_of_gt hδ
  have hδ3 : (0 : ℝ) < δ ^ 3 := by positivity
  have hs1 : |deriv smoothstep ((x - a) / δ)| ≤ 35 / 16 := abs_deriv_smoothstep_le _
  have hs2 : |deriv smoothstep ((b - x) / δ)| ≤ 35 / 16 := abs_deriv_smoothstep_le _
  have hd1 : |deriv (deriv smoothstep) ((x - a) / δ)| ≤ 105 / 4 := abs_deriv2_smoothstep_le _
  have hd2 : |deriv (deriv smoothstep) ((b - x) / δ)| ≤ 105 / 4 := abs_deriv2_smoothstep_le _
  have ht1 : |deriv (deriv (deriv smoothstep)) ((x - a) / δ)| ≤ 105 / 2 :=
    abs_deriv3_smoothstep_le _
  have ht2 : |deriv (deriv (deriv smoothstep)) ((b - x) / δ)| ≤ 105 / 2 :=
    abs_deriv3_smoothstep_le _
  have hw1 : |smoothstep ((x - a) / δ)| ≤ 1 := by
    rw [abs_of_nonneg (smoothstep_nonneg _)]; exact smoothstep_le_one _
  have hw2 : |smoothstep ((b - x) / δ)| ≤ 1 := by
    rw [abs_of_nonneg (smoothstep_nonneg _)]; exact smoothstep_le_one _
  rw [deriv3_window]
  have hA : |deriv (deriv (deriv smoothstep)) ((x - a) / δ) / δ / δ / δ
      * smoothstep ((b - x) / δ)| ≤ 105 / 2 / δ ^ 3 := by
    rw [abs_mul, abs_div, abs_div, abs_div, abs_of_pos hδ, div_div, div_div,
      show δ * (δ * δ) = δ ^ 3 from by ring]
    calc |deriv (deriv (deriv smoothstep)) ((x - a) / δ)| / δ ^ 3
          * |smoothstep ((b - x) / δ)|
        ≤ 105 / 2 / δ ^ 3 * 1 := by gcongr
      _ = 105 / 2 / δ ^ 3 := by ring
  have hB : |3 * (deriv (deriv smoothstep) ((x - a) / δ) / δ / δ
      * -(deriv smoothstep ((b - x) / δ) / δ))| ≤ 11025 / 64 / δ ^ 3 := by
    rw [abs_mul, abs_mul, abs_neg, abs_div, abs_div, abs_div, abs_of_pos hδ]
    calc |(3 : ℝ)| * (|deriv (deriv smoothstep) ((x - a) / δ)| / δ / δ
          * (|deriv smoothstep ((b - x) / δ)| / δ))
        ≤ |(3 : ℝ)| * (105 / 4 / δ / δ * (35 / 16 / δ)) := by gcongr
      _ = 11025 / 64 / δ ^ 3 := by
          rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; field_simp; ring
  have hC : |3 * (deriv smoothstep ((x - a) / δ) / δ
      * (deriv (deriv smoothstep) ((b - x) / δ) / δ / δ))| ≤ 11025 / 64 / δ ^ 3 := by
    rw [abs_mul, abs_mul, abs_div, abs_div, abs_div, abs_of_pos hδ]
    calc |(3 : ℝ)| * (|deriv smoothstep ((x - a) / δ)| / δ
          * (|deriv (deriv smoothstep) ((b - x) / δ)| / δ / δ))
        ≤ |(3 : ℝ)| * (35 / 16 / δ * (105 / 4 / δ / δ)) := by gcongr
      _ = 11025 / 64 / δ ^ 3 := by
          rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; field_simp; ring
  have hD : |smoothstep ((x - a) / δ)
      * -(deriv (deriv (deriv smoothstep)) ((b - x) / δ) / δ / δ / δ)| ≤ 105 / 2 / δ ^ 3 := by
    rw [abs_mul, abs_neg, abs_div, abs_div, abs_div, abs_of_pos hδ, div_div, div_div,
      show δ * (δ * δ) = δ ^ 3 from by ring]
    calc |smoothstep ((x - a) / δ)|
          * (|deriv (deriv (deriv smoothstep)) ((b - x) / δ)| / δ ^ 3)
        ≤ 1 * (105 / 2 / δ ^ 3) := by gcongr
      _ = 105 / 2 / δ ^ 3 := by ring
  have hsum : 105 / 2 / δ ^ 3 + 11025 / 64 / δ ^ 3 + 11025 / 64 / δ ^ 3 + 105 / 2 / δ ^ 3
      ≤ 450 / δ ^ 3 := by
    rw [show (105 : ℝ) / 2 / δ ^ 3 + 11025 / 64 / δ ^ 3 + 11025 / 64 / δ ^ 3 + 105 / 2 / δ ^ 3
        = 14385 / 32 / δ ^ 3 from by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hδ3.le
  refine le_trans (abs_add_le _ _) ?_
  refine le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_
  refine le_trans (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) ?_
  linarith

def smoothCollar (δ u v : ℝ) : Set ℝ :=
  Set.Icc (u - δ) (u + δ) ∪ Set.Icc (v - δ) (v + δ)

lemma prod_smoothIndicatorLower_le_indicator {δ u₁ v₁ u₂ v₂ : ℝ} (hδ : 0 < δ) (z : ℝ × ℝ) :
    smoothIndicatorLower δ u₁ v₁ z.1 * smoothIndicatorLower δ u₂ v₂ z.2
      ≤ (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂).indicator (1 : ℝ × ℝ → ℝ) z := by
  by_cases hz : z ∈ Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂
  · rw [Set.indicator_of_mem hz, Pi.one_apply]
    calc smoothIndicatorLower δ u₁ v₁ z.1 * smoothIndicatorLower δ u₂ v₂ z.2 ≤ 1 * 1 :=
          mul_le_mul (window_le_one _ _ _ _) (window_le_one _ _ _ _)
            (smoothIndicatorLower_nonneg _ _ _ _) zero_le_one
      _ = 1 := one_mul 1
  · rw [Set.indicator_of_notMem hz]
    rw [Set.mem_prod, not_and_or] at hz
    rcases hz with h | h
    · have h1 := smoothIndicatorLower_le_indicator_Ioc (δ := δ) (u := u₁) (v := v₁) hδ z.1
      rw [Set.indicator_of_notMem h] at h1
      have h2 := smoothIndicatorLower_nonneg δ u₂ v₂ z.2
      nlinarith [smoothIndicatorLower_nonneg δ u₁ v₁ z.1]
    · have h1 := smoothIndicatorLower_le_indicator_Ioc (δ := δ) (u := u₂) (v := v₂) hδ z.2
      rw [Set.indicator_of_notMem h] at h1
      nlinarith [smoothIndicatorLower_nonneg δ u₁ v₁ z.1,
        smoothIndicatorLower_nonneg δ u₂ v₂ z.2]

lemma indicator_le_prod_smoothIndicatorUpper {δ u₁ v₁ u₂ v₂ : ℝ} (hδ : 0 < δ) (z : ℝ × ℝ) :
    (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂).indicator (1 : ℝ × ℝ → ℝ) z
      ≤ smoothIndicatorUpper δ u₁ v₁ z.1 * smoothIndicatorUpper δ u₂ v₂ z.2 := by
  by_cases hz : z ∈ Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂
  · rw [Set.indicator_of_mem hz, Pi.one_apply]
    rw [Set.mem_prod] at hz
    have h1 := indicator_Ioc_le_smoothIndicatorUpper (δ := δ) (u := u₁) (v := v₁) hδ z.1
    have h2 := indicator_Ioc_le_smoothIndicatorUpper (δ := δ) (u := u₂) (v := v₂) hδ z.2
    rw [Set.indicator_of_mem hz.1, Pi.one_apply] at h1
    rw [Set.indicator_of_mem hz.2, Pi.one_apply] at h2
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ smoothIndicatorUpper δ u₁ v₁ z.1 * smoothIndicatorUpper δ u₂ v₂ z.2 :=
          mul_le_mul h1 h2 zero_le_one (by linarith)
  · rw [Set.indicator_of_notMem hz]
    exact mul_nonneg (window_nonneg _ _ _ _) (window_nonneg _ _ _ _)

lemma prod_smoothIndicatorUpper_sub_lower_le_indicator {δ u₁ v₁ u₂ v₂ : ℝ} (hδ : 0 < δ)
    (z : ℝ × ℝ) :
    smoothIndicatorUpper δ u₁ v₁ z.1 * smoothIndicatorUpper δ u₂ v₂ z.2
        - smoothIndicatorLower δ u₁ v₁ z.1 * smoothIndicatorLower δ u₂ v₂ z.2
      ≤ (smoothCollar δ u₁ v₁ ×ˢ (Set.univ : Set ℝ)
          ∪ (Set.univ : Set ℝ) ×ˢ smoothCollar δ u₂ v₂).indicator (1 : ℝ × ℝ → ℝ) z := by
  by_cases hz : z ∈ smoothCollar δ u₁ v₁ ×ˢ (Set.univ : Set ℝ)
      ∪ (Set.univ : Set ℝ) ×ˢ smoothCollar δ u₂ v₂
  · rw [Set.indicator_of_mem hz, Pi.one_apply]
    have hu1 := smoothIndicatorUpper_le_one δ u₁ v₁ z.1
    have hu2 := smoothIndicatorUpper_le_one δ u₂ v₂ z.2
    have hl1 := smoothIndicatorLower_nonneg δ u₁ v₁ z.1
    have hl2 := smoothIndicatorLower_nonneg δ u₂ v₂ z.2
    have hup : smoothIndicatorUpper δ u₁ v₁ z.1 * smoothIndicatorUpper δ u₂ v₂ z.2 ≤ 1 := by
      calc smoothIndicatorUpper δ u₁ v₁ z.1 * smoothIndicatorUpper δ u₂ v₂ z.2 ≤ 1 * 1 :=
            mul_le_mul hu1 hu2 (window_nonneg _ _ _ _) zero_le_one
        _ = 1 := one_mul 1
    have hlo : (0 : ℝ)
        ≤ smoothIndicatorLower δ u₁ v₁ z.1 * smoothIndicatorLower δ u₂ v₂ z.2 :=
      mul_nonneg hl1 hl2
    linarith
  · rw [Set.indicator_of_notMem hz]
    rw [Set.mem_union, not_or, Set.mem_prod, Set.mem_prod, not_and_or, not_and_or] at hz
    have h1 : z.1 ∉ smoothCollar δ u₁ v₁ := by
      rcases hz.1 with h | h
      · exact h
      · exact absurd (Set.mem_univ z.2) h
    have h2 : z.2 ∉ smoothCollar δ u₂ v₂ := by
      rcases hz.2 with h | h
      · exact absurd (Set.mem_univ z.1) h
      · exact h
    rw [smoothIndicatorUpper_eq_lower_of_notMem hδ h1,
      smoothIndicatorUpper_eq_lower_of_notMem hδ h2, sub_self]

end RMF
end HarperUnit22

/- Source: RMF.Main -/
section HarperUnit23
open MeasureTheory

open scoped ENNReal NNReal

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def randomSum (f : Ω → ArithmeticFunction ℂ) (x : ℝ) (ω : Ω) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f ω n

noncomputable def normalisedSum (f : Ω → ArithmeticFunction ℂ) (x : ℝ) (ω : Ω) : ℂ :=
  randomSum f x ω / (Real.sqrt x : ℂ)

theorem integral_rpow_le_mul_rpow {S : Ω → ℂ} {μ : Measure Ω} {a b c α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) (habc : a * α + b * β = c) (hc : c ≠ 0)
    (hIa : Integrable (fun ω => ‖S ω‖ ^ a) μ) (hIb : Integrable (fun ω => ‖S ω‖ ^ b) μ)
    (hIc : Integrable (fun ω => ‖S ω‖ ^ c) μ) :
    (∫ ω, ‖S ω‖ ^ c ∂μ) ≤ (∫ ω, ‖S ω‖ ^ a ∂μ) ^ α * (∫ ω, ‖S ω‖ ^ b ∂μ) ^ β := by
  have hna : ∀ ω, (0 : ℝ) ≤ ‖S ω‖ ^ a := fun ω => Real.rpow_nonneg (norm_nonneg _) _
  have hnb : ∀ ω, (0 : ℝ) ≤ ‖S ω‖ ^ b := fun ω => Real.rpow_nonneg (norm_nonneg _) _
  have hnc : ∀ ω, (0 : ℝ) ≤ ‖S ω‖ ^ c := fun ω => Real.rpow_nonneg (norm_nonneg _) _
  have hIa0 : (0 : ℝ) ≤ ∫ ω, ‖S ω‖ ^ a ∂μ := integral_nonneg hna
  have hIb0 : (0 : ℝ) ≤ ∫ ω, ‖S ω‖ ^ b ∂μ := integral_nonneg hnb
  
  have hpt : ∀ ω, ENNReal.ofReal (‖S ω‖ ^ c)
      = ENNReal.ofReal (‖S ω‖ ^ a) ^ α * ENNReal.ofReal (‖S ω‖ ^ b) ^ β := by
    intro ω
    rw [ENNReal.ofReal_rpow_of_nonneg (hna ω) hα, ENNReal.ofReal_rpow_of_nonneg (hnb ω) hβ,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (hna ω) _), ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_add' (norm_nonneg _) (by rw [habc]; exact hc),
      habc]
  
  have hma : AEMeasurable (fun ω => ENNReal.ofReal (‖S ω‖ ^ a)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hIa.aemeasurable
  have hmb : AEMeasurable (fun ω => ENNReal.ofReal (‖S ω‖ ^ b)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hIb.aemeasurable
  have hkey := ENNReal.lintegral_mul_norm_pow_le hma hmb hα hβ hαβ
  
  rw [← lintegral_congr hpt, ← ofReal_integral_eq_lintegral_ofReal hIa (.of_forall hna),
    ← ofReal_integral_eq_lintegral_ofReal hIb (.of_forall hnb),
    ← ofReal_integral_eq_lintegral_ofReal hIc (.of_forall hnc),
    ENNReal.ofReal_rpow_of_nonneg hIa0 hα, ENNReal.ofReal_rpow_of_nonneg hIb0 hβ,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hIa0 _)] at hkey
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg hIa0 _) (Real.rpow_nonneg hIb0 _))).1 hkey

theorem integral_rpow_le_rpow_integral_of_le_two_thirds {S : Ω → ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 2 / 3)
    (hS : MemLp S (ENNReal.ofReal (4 / 3)) μ) :
    (∫ ω, ‖S ω‖ ^ (2 * q) ∂μ) ≤ (∫ ω, ‖S ω‖ ^ (4 / 3 : ℝ) ∂μ) ^ (3 * q / 2) := by
  have hIq : (0 : ℝ) ≤ ∫ ω, ‖S ω‖ ^ (2 * q) ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _
  have hI43 : (0 : ℝ) ≤ ∫ ω, ‖S ω‖ ^ (4 / 3 : ℝ) ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _
  rcases eq_or_lt_of_le hq0 with hq0' | hq0'
  · 
    subst_vars
    simp
  
  have h2q : (0 : ℝ) < 2 * q := by linarith
  set p : ℝ≥0∞ := ENNReal.ofReal (2 * q) with hpdef
  have hple : p ≤ ENNReal.ofReal (4 / 3) := ENNReal.ofReal_le_ofReal (by linarith)
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.2 h2q).ne'
  have hptop : p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpre : p.toReal = 2 * q := ENNReal.toReal_ofReal h2q.le
  have hrre : (ENNReal.ofReal (4 / 3)).toReal = (4 / 3 : ℝ) :=
    ENNReal.toReal_ofReal (by norm_num)
  have hSp : MemLp S p μ := hS.mono_exponent hple
  
  have hmono := eLpNorm_le_eLpNorm_of_exponent_le (f := S) hple (μ := μ)
  rw [hSp.eLpNorm_eq_integral_rpow_norm hp0 hptop,
    hS.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 (by norm_num)).ne'
      ENNReal.ofReal_ne_top, hpre, hrre] at hmono
  have hkey : (∫ ω, ‖S ω‖ ^ (2 * q) ∂μ) ^ (2 * q)⁻¹
      ≤ (∫ ω, ‖S ω‖ ^ (4 / 3 : ℝ) ∂μ) ^ (4 / 3 : ℝ)⁻¹ :=
    (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hI43 _)).1 hmono
  
  calc ∫ ω, ‖S ω‖ ^ (2 * q) ∂μ
      = ((∫ ω, ‖S ω‖ ^ (2 * q) ∂μ) ^ (2 * q)⁻¹) ^ (2 * q) := by
        rw [← Real.rpow_mul hIq, inv_mul_cancel₀ h2q.ne', Real.rpow_one]
    _ ≤ ((∫ ω, ‖S ω‖ ^ (4 / 3 : ℝ) ∂μ) ^ (4 / 3 : ℝ)⁻¹) ^ (2 * q) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hIq _) hkey h2q.le
    _ = (∫ ω, ‖S ω‖ ^ (4 / 3 : ℝ) ∂μ) ^ (3 * q / 2) := by
        rw [← Real.rpow_mul hI43]
        congr 1
        ring

end RMF
end HarperUnit23

/- Source: RMF.SecondMoment -/
section HarperUnit24
open MeasureTheory ProbabilityTheory Real Complex

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

lemma eq_of_factorization_agree {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : ∀ p ∈ (m * n).primeFactors, m.factorization p = n.factorization p) : m = n := by
  refine Nat.eq_of_factorization_eq hm hn fun q => ?_
  by_cases hq : q ∈ (m * n).primeFactors
  · exact h q hq
  · rw [Nat.primeFactors_mul hm hn, Finset.mem_union] at hq
    have h1 : m.factorization q = 0 :=
      Finsupp.notMem_support_iff.1 (by simp only [Nat.support_factorization]; tauto)
    have h2 : n.factorization q = 0 :=
      Finsupp.notMem_support_iff.1 (by simp only [Nat.support_factorization]; tauto)
    rw [h1, h2]

theorem IsSteinhausRMF.orthogonality {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsSteinhausRMF f μ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (∫ ω, f ω m * (starRingEnd ℂ) (f ω n) ∂μ) = if m = n then 1 else 0 := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  rw [hX.integral_compMultExtension_mul_conj hm hn]
  simp only [integral_pow_mul_conj_steinhausLaw]
  rcases eq_or_ne m n with rfl | hne
  · simp
  · rw [if_neg hne]
    obtain ⟨p, hpS, hp⟩ : ∃ p ∈ (m * n).primeFactors,
        m.factorization p ≠ n.factorization p := by
      by_contra hcon
      exact hne (eq_of_factorization_agree hm hn fun q hq => by
        by_contra hne2; exact hcon ⟨q, hq, hne2⟩)
    exact Finset.prod_eq_zero hpS (by simp [hp])

theorem IsSteinhausRMF.norm_apply {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsSteinhausRMF f μ) {n : ℕ} (hn : n ≠ 0) : ∀ᵐ ω ∂μ, ‖f ω n‖ = 1 := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  have hmeasP : Measurable fun z : ℂ => ‖z‖ = 1 :=
    measurableSet_setOf.1 (measurable_norm (measurableSet_singleton 1))
  have hprimes : ∀ p ∈ n.primeFactors, ∀ᵐ ω ∂μ, ‖X p ω‖ = 1 := fun p hp =>
    ((hX.hasLaw p (Nat.prime_of_mem_primeFactors hp)).ae_iff hmeasP).2 norm_eq_one_steinhausLaw
  filter_upwards [(Filter.eventually_all_finset n.primeFactors).2 hprimes] with ω hω
  rw [compMultExtension_apply_of_ne_zero _ hn, Finsupp.prod, Nat.support_factorization, norm_prod]
  exact Finset.prod_eq_one fun p hp => by rw [norm_pow, hω p hp, one_pow]

lemma IsSteinhausRMF.integrable_mul_conj {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hf : IsSteinhausRMF f μ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    Integrable (fun ω => f ω m * (starRingEnd ℂ) (f ω n)) μ := by
  have hm1 := hf.measurable_apply m
  have hm2 := hf.measurable_apply n
  have hmeas : AEStronglyMeasurable (fun ω => f ω m * (starRingEnd ℂ) (f ω n)) μ := by fun_prop
  have hb : ∀ᵐ ω ∂μ, ‖f ω m * (starRingEnd ℂ) (f ω n)‖ ≤ 1 := by
    filter_upwards [hf.norm_apply hm, hf.norm_apply hn] with ω h1 h2
    rw [norm_mul, Complex.norm_conj, h1, h2, one_mul]
  exact (memLp_top_of_bound hmeas 1 hb).integrable le_top

noncomputable def partialSum (f : Ω → ArithmeticFunction ℂ) (N : ℕ) (ω : Ω) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, f ω n

theorem integral_norm_partialSum_sq_of_orthogonality {f : Ω → ArithmeticFunction ℂ}
    {μ : Measure Ω} {d : ℕ → ℂ} {N : ℕ}
    (hint : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 N,
      Integrable (fun ω => f ω m * (starRingEnd ℂ) (f ω n)) μ)
    (horth : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 N,
      (∫ ω, f ω m * (starRingEnd ℂ) (f ω n) ∂μ) = if m = n then d m else 0) :
    ((∫ ω, ‖partialSum f N ω‖ ^ 2 ∂μ : ℝ) : ℂ) = ∑ m ∈ Finset.Icc 1 N, d m := by
  have hpt : ∀ ω, ((‖partialSum f N ω‖ ^ 2 : ℝ) : ℂ)
      = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, f ω m * (starRingEnd ℂ) (f ω n) := by
    intro ω
    rw [Complex.ofReal_pow, ← Complex.mul_conj', partialSum, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
  have hcast : ((∫ ω, ‖partialSum f N ω‖ ^ 2 ∂μ : ℝ) : ℂ)
      = ∫ ω, ((‖partialSum f N ω‖ ^ 2 : ℝ) : ℂ) ∂μ := (integral_complex_ofReal).symm
  rw [hcast]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun m hm => integrable_finsetSum _ fun n hn => hint m hm n hn]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [integral_finsetSum _ fun n hn => hint m hm n hn,
    Finset.sum_congr rfl fun n hn => horth m hm n hn, Finset.sum_ite_eq]
  simp [hm]

theorem IsSteinhausRMF.second_moment {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsSteinhausRMF f μ) (N : ℕ) :
    (∫ ω, ‖partialSum f N ω‖ ^ 2 ∂μ) = N := by
  have hne : ∀ m ∈ Finset.Icc 1 N, m ≠ 0 := fun m hm => by
    have := (Finset.mem_Icc.1 hm).1; omega
  have key := integral_norm_partialSum_sq_of_orthogonality (d := fun _ => (1 : ℂ))
    (fun m hm n hn => hf.integrable_mul_conj (hne m hm) (hne n hn))
    (fun m hm n hn => hf.orthogonality (hne m hm) (hne n hn))
  rw [Finset.sum_const, Nat.card_Icc] at key
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at key
  exact_mod_cast key

theorem integral_normSq_sum_of_orthogonality' {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    {d : ℕ → ℂ} {s : Finset ℕ}
    (hint : ∀ m ∈ s, ∀ n ∈ s, Integrable (fun ω => f ω m * (starRingEnd ℂ) (f ω n)) μ)
    (horth : ∀ m ∈ s, ∀ n ∈ s,
      (∫ ω, f ω m * (starRingEnd ℂ) (f ω n) ∂μ) = if m = n then d m else 0) :
    ((∫ ω, ‖∑ n ∈ s, f ω n‖ ^ 2 ∂μ : ℝ) : ℂ) = ∑ m ∈ s, d m := by
  have hpt : ∀ ω : Ω, ((‖∑ n ∈ s, f ω n‖ ^ 2 : ℝ) : ℂ)
      = ∑ m ∈ s, ∑ n ∈ s, f ω m * (starRingEnd ℂ) (f ω n) := by
    intro ω
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
  have hcast : ((∫ ω, ‖∑ n ∈ s, f ω n‖ ^ 2 ∂μ : ℝ) : ℂ)
      = ∫ ω, ((‖∑ n ∈ s, f ω n‖ ^ 2 : ℝ) : ℂ) ∂μ := integral_complex_ofReal.symm
  have hrow : ∀ m ∈ s, (∫ ω, ∑ n ∈ s, f ω m * (starRingEnd ℂ) (f ω n) ∂μ) = d m := by
    intro m hm
    rw [integral_finsetSum _ fun n hn => hint m hm n hn,
      Finset.sum_congr rfl fun n hn => horth m hm n hn, Finset.sum_ite_eq]
    simp [hm]
  rw [hcast]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun m hm =>
    integrable_finsetSum _ fun n hn => hint m hm n hn, Finset.sum_congr rfl hrow]

theorem integral_normSq_sum_of_orthogonality {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsSteinhausRMF f μ) {s : Finset ℕ} (hs : ∀ n ∈ s, n ≠ 0) :
    (∫ ω, ‖∑ n ∈ s, f ω n‖ ^ 2 ∂μ) = s.card := by
  have key := integral_normSq_sum_of_orthogonality' (d := fun _ => (1 : ℂ))
    (fun m hm n hn => hf.integrable_mul_conj (hs m hm) (hs n hn))
    (fun m hm n hn => hf.orthogonality (hs m hm) (hs n hn))
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at key
  exact_mod_cast key

lemma integral_pow_mul_conj_rademacherLaw (a b : ℕ) :
    (∫ z, z ^ a * (starRingEnd ℂ) (z ^ b) ∂rademacherLaw) = if Even (a + b) then 1 else 0 := by
  have h2 : ((-1 : ℂ) ^ a * (starRingEnd ℂ) ((-1 : ℂ) ^ b)) = (-1) ^ (a + b) := by
    rw [map_pow, map_neg, map_one, pow_add]
  rw [rademacherLaw, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, h2]
  rcases Nat.even_or_odd (a + b) with h | h
  · rw [if_pos h, h.neg_one_pow]
    simp
    norm_num
  · rw [if_neg (Nat.not_even_iff_odd.2 h), h.neg_one_pow]
    simp

private lemma even_add_iff_eq_of_le_one {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    Even (a + b) ↔ a = b := by
  interval_cases a <;> interval_cases b <;> simp

theorem IsRademacherRMF.orthogonality {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsRademacherRMF f μ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (∫ ω, f ω m * (starRingEnd ℂ) (f ω n) ∂μ) = if m = n ∧ Squarefree m then 1 else 0 := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  by_cases hsm : Squarefree m
  · by_cases hsn : Squarefree n
    · have hconv : ∀ ω : Ω, squarefreeExtension (fun p => X p ω) m
          * (starRingEnd ℂ) (squarefreeExtension (fun p => X p ω) n)
          = compMultExtension (fun p => X p ω) m
            * (starRingEnd ℂ) (compMultExtension (fun p => X p ω) n) := fun ω => by
        rw [compMultExtension_eq_squarefreeExtension_of_squarefree _ hsm,
          compMultExtension_eq_squarefreeExtension_of_squarefree _ hsn]
      simp_rw [hconv]
      rw [hX.integral_compMultExtension_mul_conj hm hn]
      simp only [integral_pow_mul_conj_rademacherLaw]
      rw [Finset.prod_congr rfl fun p _ => if_congr
        (even_add_iff_eq_of_le_one ((Nat.squarefree_iff_factorization_le_one hm).1 hsm p)
          ((Nat.squarefree_iff_factorization_le_one hn).1 hsn p)) rfl rfl]
      rcases eq_or_ne m n with rfl | hne
      · simp [hsm]
      · rw [if_neg (by tauto)]
        obtain ⟨p, hpS, hp⟩ : ∃ p ∈ (m * n).primeFactors,
            m.factorization p ≠ n.factorization p := by
          by_contra hcon
          exact hne (eq_of_factorization_agree hm hn fun q hq => by
            by_contra hne2; exact hcon ⟨q, hq, hne2⟩)
        exact Finset.prod_eq_zero hpS (by simp [hp])
    · simp only [squarefreeExtension_apply_of_not_squarefree _ hsn, map_zero, mul_zero,
        integral_zero]
      rw [if_neg]
      rintro ⟨rfl, -⟩
      exact hsn hsm
  · simp only [squarefreeExtension_apply_of_not_squarefree _ hsm, zero_mul, integral_zero]
    rw [if_neg (by tauto)]

lemma IsRademacherRMF.norm_apply_le_one {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsRademacherRMF f μ) (n : ℕ) : ∀ᵐ ω ∂μ, ‖f ω n‖ ≤ 1 := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  by_cases hn : Squarefree n
  · have hmeasP : Measurable fun z : ℂ => ‖z‖ ≤ 1 :=
      measurableSet_setOf.1 (measurableSet_le measurable_norm measurable_const)
    have hprimes : ∀ p ∈ n.primeFactors, ∀ᵐ ω ∂μ, ‖X p ω‖ ≤ 1 := fun p hp =>
      ((hX.hasLaw p (Nat.prime_of_mem_primeFactors hp)).ae_iff hmeasP).2 norm_le_one_rademacherLaw
    filter_upwards [(Filter.eventually_all_finset n.primeFactors).2 hprimes] with ω hω
    rw [squarefreeExtension_apply_of_squarefree _ hn, norm_prod]
    exact Finset.prod_le_one₀ (fun p _ => norm_nonneg _) fun p hp => hω p hp
  · filter_upwards with ω
    simp [squarefreeExtension_apply_of_not_squarefree _ hn]

lemma IsRademacherRMF.integrable_mul_conj {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hf : IsRademacherRMF f μ) (m n : ℕ) :
    Integrable (fun ω => f ω m * (starRingEnd ℂ) (f ω n)) μ := by
  have hm1 := hf.measurable_apply m
  have hm2 := hf.measurable_apply n
  have hmeas : AEStronglyMeasurable (fun ω => f ω m * (starRingEnd ℂ) (f ω n)) μ := by fun_prop
  have hb : ∀ᵐ ω ∂μ, ‖f ω m * (starRingEnd ℂ) (f ω n)‖ ≤ 1 := by
    filter_upwards [hf.norm_apply_le_one m, hf.norm_apply_le_one n] with ω h1 h2
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_one₀ h1 (norm_nonneg _) h2
  exact (memLp_top_of_bound hmeas 1 hb).integrable le_top

theorem IsRademacherRMF.second_moment {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsRademacherRMF f μ) (N : ℕ) :
    (∫ ω, ‖partialSum f N ω‖ ^ 2 ∂μ) = ((Finset.Icc 1 N).filter Squarefree).card := by
  have hne : ∀ m ∈ Finset.Icc 1 N, m ≠ 0 := fun m hm => by
    have := (Finset.mem_Icc.1 hm).1; omega
  have key := integral_norm_partialSum_sq_of_orthogonality
    (d := fun m => if Squarefree m then (1 : ℂ) else 0)
    (fun m _ n _ => hf.integrable_mul_conj m n)
    (fun m hm n hn => by
      rw [hf.orthogonality (hne m hm) (hne n hn)]
      by_cases h : m = n <;> simp [h])
  rw [Finset.sum_boole] at key
  exact_mod_cast key

theorem IsRademacherRMF.integral_normSq_sum {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsRademacherRMF f μ) {s : Finset ℕ} (hs : ∀ n ∈ s, n ≠ 0) :
    (∫ ω, ‖∑ n ∈ s, f ω n‖ ^ 2 ∂μ) = (s.filter Squarefree).card := by
  have key := integral_normSq_sum_of_orthogonality'
    (d := fun m => if Squarefree m then (1 : ℂ) else 0)
    (fun m _ n _ => hf.integrable_mul_conj m n)
    (fun m hm n hn => by
      rw [hf.orthogonality (hs m hm) (hs n hn)]
      by_cases h : m = n <;> simp [h])
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at key
  exact_mod_cast key

theorem IsRademacherRMF.integral_normSq_sum_le {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsRademacherRMF f μ) {s : Finset ℕ} (hs : ∀ n ∈ s, n ≠ 0) :
    (∫ ω, ‖∑ n ∈ s, f ω n‖ ^ 2 ∂μ) ≤ s.card := by
  rw [hf.integral_normSq_sum hs]
  exact_mod_cast Finset.card_filter_le _ _

lemma norm_partialSum_le {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} {N : ℕ}
    (hbdd : ∀ n ∈ Finset.Icc 1 N, ∀ᵐ ω ∂μ, ‖f ω n‖ ≤ 1) :
    ∀ᵐ ω ∂μ, ‖partialSum f N ω‖ ≤ (N : ℝ) := by
  filter_upwards [(Filter.eventually_all_finset (Finset.Icc 1 N)).2 hbdd] with ω hω
  calc ‖partialSum f N ω‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖f ω n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum fun n hn => hω n hn
    _ = (N : ℝ) := by simp

omit [MeasurableSpace Ω] in

lemma rpow_le_one_add {t q : ℝ} (ht : 0 ≤ t) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : t ^ q ≤ 1 + t := by
  rcases le_or_gt t 1 with h | h
  · have hle : t ^ q ≤ (1 : ℝ) ^ q := Real.rpow_le_rpow ht h hq0
    rw [Real.one_rpow] at hle
    linarith
  · have hle : t ^ q ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.le hq1
    rw [Real.rpow_one] at hle
    linarith

omit [MeasurableSpace Ω] in

lemma rpow_le_max_one {a q : ℝ} (ha : 0 < a) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    a ^ q ≤ max 1 a := by
  rcases le_total a 1 with h | h
  · refine le_trans ?_ (le_max_left 1 a)
    calc a ^ q ≤ a ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ha h hq0
      _ = 1 := Real.rpow_zero a
  · refine le_trans ?_ (le_max_right 1 a)
    calc a ^ q ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h hq1
      _ = a := Real.rpow_one a

lemma integrable_rpow_of_integrable {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ}
    {q : ℝ} (hg : Integrable g μ) (h0 : 0 ≤ᵐ[μ] g) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Integrable (fun ω => g ω ^ q) μ := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hg)
    ((Real.continuous_rpow_const hq0).comp_aestronglyMeasurable hg.aestronglyMeasurable) ?_
  filter_upwards [h0] with ω h1
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h1 q)]
  exact rpow_le_one_add h1 hq0 hq1

lemma integral_rpow_le_rpow_integral {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ}
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hg0 : ∀ᵐ ω ∂μ, g ω ∈ Set.Ici (0 : ℝ))
    (hgi : Integrable g μ) (hgqi : Integrable (fun ω => g ω ^ q) μ) :
    (∫ ω, g ω ^ q ∂μ) ≤ (∫ ω, g ω ∂μ) ^ q :=
  (Real.concaveOn_rpow hq0 hq1).le_map_integral
    (fun x _ => (Real.continuousAt_rpow_const x q (Or.inr hq0)).continuousWithinAt)
    isClosed_Ici hg0 hgi hgqi

lemma integral_rpow_le_rpow_integral_of_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} {q M : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hmeas : Measurable g)
    (h0 : ∀ᵐ ω ∂μ, 0 ≤ g ω) (hbd : ∀ᵐ ω ∂μ, g ω ≤ M) :
    (∫ ω, g ω ^ q ∂μ) ≤ (∫ ω, g ω ∂μ) ^ q := by
  have hnorm : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ M := by
    filter_upwards [h0, hbd] with ω h1 h2
    rwa [Real.norm_eq_abs, abs_of_nonneg h1]
  have hgi : Integrable g μ :=
    (memLp_top_of_bound hmeas.aestronglyMeasurable M hnorm).integrable le_top
  exact integral_rpow_le_rpow_integral hq0 hq1 h0 hgi
    (integrable_rpow_of_integrable hgi h0 hq0 hq1)

theorem integral_rpow_le_rpow_of_integral_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} {q B : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (h0 : ∀ᵐ ω ∂μ, 0 ≤ g ω)
    (hgi : Integrable g μ) (hB : (∫ ω, g ω ∂μ) ≤ B) :
    (∫ ω, g ω ^ q ∂μ) ≤ B ^ q := by
  have hint0 : (0 : ℝ) ≤ ∫ ω, g ω ∂μ := integral_nonneg_of_ae h0
  refine le_trans (integral_rpow_le_rpow_integral hq0 hq1 h0 hgi
    (integrable_rpow_of_integrable hgi h0 hq0 hq1)) ?_
  exact Real.rpow_le_rpow hint0 hB hq0

lemma memLp_rpow_div_of_integrable_rpow {X : Ω → ℝ} {μ : Measure Ω} {s r : ℝ}
    (hr : 0 < r) (hX0 : 0 ≤ᵐ[μ] X) (h : Integrable (fun ω => X ω ^ s) μ) :
    MemLp (fun ω => X ω ^ (s / r)) (ENNReal.ofReal r) μ := by
  have hr' : (0 : ℝ) < 1 / r := by positivity
  have h1 := (memLp_one_iff_integrable.2 h).norm_rpow_div (ENNReal.ofReal (1 / r))
  have hexp : (1 : ENNReal) / ENNReal.ofReal (1 / r) = ENNReal.ofReal r := by
    rw [one_div r, ENNReal.ofReal_inv_of_pos hr, one_div, inv_inv]
  rw [ENNReal.toReal_ofReal hr'.le, hexp] at h1
  refine (memLp_congr_ae ?_).1 h1
  filter_upwards [hX0] with ω hω
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hω s), ← Real.rpow_mul hω, mul_one_div]

theorem integral_le_rpow_integral_rpow_mul_rpow_integral_sq
    {X : Ω → ℝ} {μ : Measure Ω} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hX0 : 0 ≤ᵐ[μ] X) (hXq : Integrable (fun ω => X ω ^ q) μ)
    (hX2 : Integrable (fun ω => X ω ^ (2 : ℝ)) μ) :
    (∫ ω, X ω ∂μ)
      ≤ (∫ ω, X ω ^ q ∂μ) ^ (1 / (2 - q))
          * (∫ ω, X ω ^ (2 : ℝ) ∂μ) ^ ((1 - q) / (2 - q)) := by
  have h2q : (0 : ℝ) < 2 - q := by linarith
  have h1q : (0 : ℝ) < 1 - q := by linarith
  have hpq : Real.HolderConjugate (2 - q) ((2 - q) / (1 - q)) := by
    have h := Real.holderConjugate_one_div (a := 1 / (2 - q)) (b := (1 - q) / (2 - q))
      (by positivity) (by positivity)
      (by field_simp; ring)
    rwa [one_div_one_div, one_div_div] at h
  have hf0 : 0 ≤ᵐ[μ] fun ω => X ω ^ (q / (2 - q)) := by
    filter_upwards [hX0] with ω hω
    exact Real.rpow_nonneg hω _
  have hg0 : 0 ≤ᵐ[μ] fun ω => X ω ^ (2 * (1 - q) / (2 - q)) := by
    filter_upwards [hX0] with ω hω
    exact Real.rpow_nonneg hω _
  have hfL : MemLp (fun ω => X ω ^ (q / (2 - q))) (ENNReal.ofReal (2 - q)) μ :=
    memLp_rpow_div_of_integrable_rpow h2q hX0 hXq
  have hgL : MemLp (fun ω => X ω ^ (2 * (1 - q) / (2 - q)))
      (ENNReal.ofReal ((2 - q) / (1 - q))) μ := by
    have h := memLp_rpow_div_of_integrable_rpow (r := (2 - q) / (1 - q)) (by positivity) hX0 hX2
    rwa [show (2 : ℝ) / ((2 - q) / (1 - q)) = 2 * (1 - q) / (2 - q) by
      rw [div_div_eq_mul_div]] at h
  have hHold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hf0 hg0 hfL hgL
  rw [one_div_div] at hHold
  
  have hsum : q / (2 - q) + 2 * (1 - q) / (2 - q) = 1 := by
    field_simp
    ring
  have e1 : (∫ ω, X ω ^ (q / (2 - q)) * X ω ^ (2 * (1 - q) / (2 - q)) ∂μ) = ∫ ω, X ω ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hX0] with ω hω
    rw [← Real.rpow_add' hω (by rw [hsum]; norm_num), hsum, Real.rpow_one]
  have e2 : (∫ ω, (X ω ^ (q / (2 - q))) ^ (2 - q) ∂μ) = ∫ ω, X ω ^ q ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hX0] with ω hω
    rw [← Real.rpow_mul hω, div_mul_cancel₀ _ (by linarith : (2 : ℝ) - q ≠ 0)]
  have e3 : (∫ ω, (X ω ^ (2 * (1 - q) / (2 - q))) ^ ((2 - q) / (1 - q)) ∂μ)
      = ∫ ω, X ω ^ (2 : ℝ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hX0] with ω hω
    rw [← Real.rpow_mul hω]
    congr 1
    field_simp
  rw [e1, e2, e3] at hHold
  exact hHold

theorem rpow_integral_div_rpow_integral_sq_le_integral_rpow
    {X : Ω → ℝ} {μ : Measure Ω} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hX0 : 0 ≤ᵐ[μ] X) (hXq : Integrable (fun ω => X ω ^ q) μ)
    (hX2 : Integrable (fun ω => X ω ^ (2 : ℝ)) μ)
    (hpos : 0 < ∫ ω, X ω ^ (2 : ℝ) ∂μ) :
    (∫ ω, X ω ∂μ) ^ (2 - q) / (∫ ω, X ω ^ (2 : ℝ) ∂μ) ^ (1 - q)
      ≤ ∫ ω, X ω ^ q ∂μ := by
  have h2q : (0 : ℝ) < 2 - q := by linarith
  have hH := integral_le_rpow_integral_rpow_mul_rpow_integral_sq hq0 hq1 hX0 hXq hX2
  have hX0' : (0 : ℝ) ≤ ∫ ω, X ω ∂μ := integral_nonneg_of_ae hX0
  have hXq0 : (0 : ℝ) ≤ ∫ ω, X ω ^ q ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hX0] with ω hω
    exact Real.rpow_nonneg hω _
  have hden : (0 : ℝ) < (∫ ω, X ω ^ (2 : ℝ) ∂μ) ^ (1 - q) := Real.rpow_pos_of_pos hpos _
  rw [div_le_iff₀ hden]
  have hraise := Real.rpow_le_rpow hX0' hH h2q.le
  rwa [Real.mul_rpow (Real.rpow_nonneg hXq0 _) (Real.rpow_nonneg hpos.le _),
    ← Real.rpow_mul hXq0, ← Real.rpow_mul hpos.le,
    one_div_mul_cancel (by linarith : (2 : ℝ) - q ≠ 0), Real.rpow_one,
    div_mul_cancel₀ _ (by linarith : (2 : ℝ) - q ≠ 0)] at hraise

structure IsBoundedRMF (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω) : Prop where
  
  measurable_apply : ∀ n : ℕ, Measurable fun ω => f ω n
  
  ae_norm_le_one : ∀ n : ℕ, ∀ᵐ ω ∂μ, ‖f ω n‖ ≤ 1

  integral_normSq_sum_le : ∀ s : Finset ℕ, (∀ n ∈ s, n ≠ 0) →
    (∫ ω, ‖∑ n ∈ s, f ω n‖ ^ 2 ∂μ) ≤ s.card

lemma IsSteinhausRMF.isBoundedRMF {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsSteinhausRMF f μ) : IsBoundedRMF f μ where
  measurable_apply := hf.measurable_apply
  ae_norm_le_one n := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact Filter.Eventually.of_forall fun ω => by simp
    · filter_upwards [hf.norm_apply hn] with ω hω
      exact hω.le
  integral_normSq_sum_le s hs := by
    obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
    haveI := hX.isProbabilityMeasure
    exact le_of_eq (integral_normSq_sum_of_orthogonality hX.isSteinhausRMF hs)

lemma IsRademacherRMF.isBoundedRMF {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsRademacherRMF f μ) : IsBoundedRMF f μ where
  measurable_apply := hf.measurable_apply
  ae_norm_le_one := hf.norm_apply_le_one
  integral_normSq_sum_le s hs := by
    obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
    haveI := hX.isProbabilityMeasure
    exact IsRademacherRMF.integral_normSq_sum_le hX.isRademacherRMF hs

end RMF
end HarperUnit24
