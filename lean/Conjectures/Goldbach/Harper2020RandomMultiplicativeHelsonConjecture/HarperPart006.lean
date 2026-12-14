import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart001
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart002
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart004
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart005
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Covariance

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.Probability.Anticoncentration -/
section HarperUnit32
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω] {G : ℕ → Ω → ℝ} {v : ℕ → ℝ≥0} {μ : Measure Ω}
variable [IsProbabilityMeasure μ]

lemma measurableSet_suffixPaths (c : ℝ) (k n : ℕ) :
    MeasurableSet {f : ℕ → ℝ | ∀ j, k ≤ j → j ≤ n → f j ≤ c} := by
  have hsplit : {f : ℕ → ℝ | ∀ j, k ≤ j → j ≤ n → f j ≤ c}
      = ⋂ j ∈ Set.Icc k n, {f : ℕ → ℝ | f j ≤ c} := by
    ext f
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_Icc]
    exact ⟨fun hf j hj => hf j hj.1 hj.2, fun hf j h1 h2 => hf j ⟨h1, h2⟩⟩
  rw [hsplit]
  exact MeasurableSet.biInter (Set.to_countable _) fun j _ =>
    measurableSet_le (measurable_pi_apply j) measurable_const

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma suffixBarrier_eq_preimage_blockSums (G : ℕ → Ω → ℝ) (c : ℝ) (k n : ℕ) :
    {ω | ∀ j, k ≤ j → j ≤ n → walk G j ω - walk G k ω ≤ c}
      = (fun ω => blockSums k n fun i => G i ω) ⁻¹'
          {f : ℕ → ℝ | ∀ j, k ≤ j → j ≤ n → f j ≤ c} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_setOf_eq]
  exact forall_congr' fun j => forall_congr' fun hkj => forall_congr' fun hjn => by
    rw [blockSums_comp G hkj hjn ω]

omit [IsProbabilityMeasure μ] in

lemma IsGaussianWalk.measure_firstPassage_inter_suffixBarrier (h : IsGaussianWalk G v μ)
    (b c : ℝ) (k n : ℕ) :
    μ (firstPassage G b k ∩ {ω | ∀ j, k ≤ j → j ≤ n → walk G j ω - walk G k ω ≤ c})
      = μ (firstPassage G b k) * μ {ω | ∀ j, k ≤ j → j ≤ n → walk G j ω - walk G k ω ≤ c} := by
  rw [firstPassage_eq_preimage_prefixSums, suffixBarrier_eq_preimage_blockSums]
  exact (h.indepFun_prefixSums_blockSums k n).measure_inter_preimage_eq_mul _ _
    (measurableSet_passagePaths b k) (measurableSet_suffixPaths c k n)

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma firstPassage_inter_barrier_subset (G : ℕ → Ω → ℝ) (b c : ℝ) (k n : ℕ) :
    firstPassage G b k ∩ {ω | ∀ j ≤ n, walk G j ω ≤ b + c}
      ⊆ firstPassage G b k ∩ {ω | ∀ j, k ≤ j → j ≤ n → walk G j ω - walk G k ω ≤ c} := by
  rintro ω ⟨hk, hb⟩
  exact ⟨hk, fun j _ hjn => by linarith [hb j hjn, hk.2]⟩

omit [IsProbabilityMeasure μ] in

lemma IsGaussianWalk.shift (h : IsGaussianWalk G v μ) (k : ℕ) :
    IsGaussianWalk (fun m => G (m + k)) (fun m => v (m + k)) μ where
  measurable m := h.measurable (m + k)
  indep := h.indep.precomp fun _ _ hab => by omega
  map_eq m := h.map_eq (m + k)

omit [MeasurableSpace Ω] in

lemma walk_shift (G : ℕ → Ω → ℝ) (k j : ℕ) (ω : Ω) :
    walk (fun m => G (m + k)) j ω = walk G (k + j) ω - walk G k ω := by
  simp only [walk_apply, Finset.sum_range_add]
  rw [add_sub_cancel_left]
  exact Finset.sum_congr rfl fun m _ => by rw [add_comm]

lemma IsGaussianWalk.measure_walk_add_mem_Icc_le (h : IsGaussianWalk G v μ) {vmin : ℝ}
    (hvmin : 0 < vmin) (hv : ∀ m, vmin ≤ (v m : ℝ)) {j : ℕ} (hj : j ≠ 0)
    {M : Ω → ℝ} (hM : Measurable M) (hindep : IndepFun (walk G j) M μ)
    (b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (μ {ω | walk G j ω + M ω ∈ Set.Icc b (b + c)}).toReal ≤ c / √(2 * π * ((j : ℝ) * vmin)) := by
  obtain ⟨hne, hsqrt⟩ := sum_var_ne_zero_and_sqrt_le hvmin hv hj
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
  have hspos : (0 : ℝ) < √(2 * π * ((j : ℝ) * vmin)) :=
    Real.sqrt_pos.mpr (by positivity)
  refine ENNReal.toReal_le_of_le_ofReal (div_nonneg hc hspos.le) ?_
  refine (measure_add_mem_Icc_le_of_indepFun hne (h.measurable_walk j) hM hindep
    (h.map_walk j) b c).trans ?_
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hc hspos hsqrt)

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma suffixBarrier_eq_shiftBarrier (G : ℕ → Ω → ℝ) (c : ℝ) {k n : ℕ} (hkn : k ≤ n) :
    {ω | ∀ j, k ≤ j → j ≤ n → walk G j ω - walk G k ω ≤ c}
      = {ω | ∀ i ≤ n - k, walk (fun m => G (m + k)) i ω ≤ c} := by
  ext ω
  simp only [Set.mem_setOf_eq]
  constructor
  · intro hf i hi
    rw [walk_shift]
    exact hf (k + i) (Nat.le_add_right _ _) (by omega)
  · intro hg j hkj hjn
    have hi := hg (j - k) (by omega)
    rw [walk_shift, show k + (j - k) = j from by omega] at hi
    exact hi

noncomputable def barrierConst (vmin vmax c : ℝ) : ℝ :=
  √3 + 5 * ((c + 1) / √(2 * π * vmin) + overshootConstMgf vmin vmax / √(π * vmin))

theorem IsGaussianWalk.measure_firstPassage_inter_barrier_le (h : IsGaussianWalk G v μ)
    {vmin vmax : ℝ} (hv : VarBracket v vmin vmax)
    (b : ℝ) {c : ℝ} (hc : 0 ≤ c) {n k : ℕ} (hkn : k ≤ n)
    (hnk : 1 ≤ n - k) :
    (μ (firstPassage G b k ∩ {ω | ∀ j ≤ n, walk G j ω ≤ b + c})).toReal
      ≤ (μ (firstPassage G b k)).toReal * (barrierConst vmin vmax c / √((n - k : ℕ) : ℝ)) := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  calc (μ (firstPassage G b k ∩ {ω | ∀ j ≤ n, walk G j ω ≤ b + c})).toReal
      ≤ (μ (firstPassage G b k ∩
          {ω | ∀ j, k ≤ j → j ≤ n → walk G j ω - walk G k ω ≤ c})).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono (firstPassage_inter_barrier_subset G b c k n))
    _ = (μ (firstPassage G b k)).toReal
          * (μ {ω | ∀ j, k ≤ j → j ≤ n → walk G j ω - walk G k ω ≤ c}).toReal := by
        rw [h.measure_firstPassage_inter_suffixBarrier, ENNReal.toReal_mul]
    _ = (μ (firstPassage G b k)).toReal * barrierProb μ (fun m => G (m + k)) c (n - k) := by
        rw [suffixBarrier_eq_shiftBarrier G c hkn, barrierProb]
    _ ≤ (μ (firstPassage G b k)).toReal * (barrierConst vmin vmax c / √((n - k : ℕ) : ℝ)) := by
        gcongr
        exact (h.shift k).barrierProb_le_of_comparable_mgf hc
          ⟨hvmin, fun i => hlo (i + k), fun i => hhi (i + k)⟩ hnk

lemma barrierConst_nonneg {vmin vmax c : ℝ} (hvmin : 0 < vmin) (hc : 0 ≤ c) :
    0 ≤ barrierConst vmin vmax c := by
  have hD := overshootConstMgf_nonneg (vmax := vmax) hvmin
  have h2 : (0 : ℝ) < √(π * vmin) := Real.sqrt_pos.2 (by positivity)
  have ha : (0 : ℝ) ≤ (c + 1) / √(2 * π * vmin) := by positivity
  have hb : (0 : ℝ) ≤ overshootConstMgf vmin vmax / √(π * vmin) := div_nonneg hD h2.le
  have hs : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  rw [barrierConst]
  linarith

theorem IsGaussianWalk.measure_biUnion_firstPassage_inter_barrier_le (h : IsGaussianWalk G v μ)
    {vmin vmax : ℝ} (hv : VarBracket v vmin vmax)
    (b : ℝ) {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    (μ (⋃ k ∈ Finset.range (n / 2 + 1),
        (firstPassage G b k ∩ {ω | ∀ j ≤ n, walk G j ω ≤ b + c}))).toReal
      ≤ barrierConst vmin vmax c * √2 / √(n : ℝ) := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  classical
  set K := barrierConst vmin vmax c with hK
  have hKnn : 0 ≤ K := barrierConst_nonneg hvmin hc
  have hnR : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set B := {ω | ∀ j ≤ n, walk G j ω ≤ b + c} with hBdef
  have hBmeas : MeasurableSet B := h.measurableSet_forall_le (b + c) n
  have hmeas : ∀ k, MeasurableSet (firstPassage G b k ∩ B) := fun k =>
    (h.measurableSet_firstPassage b k).inter hBmeas
  have hdisj : (↑(Finset.range (n / 2 + 1)) : Set ℕ).PairwiseDisjoint
      fun k => firstPassage G b k ∩ B := fun i hi j hj hij =>
    (pairwiseDisjoint_firstPassage G b _ hi hj hij).mono Set.inter_subset_left
      Set.inter_subset_left
  
  have hstep : ∀ k ∈ Finset.range (n / 2 + 1),
      (μ (firstPassage G b k ∩ B)).toReal
        ≤ (μ (firstPassage G b k)).toReal * (K * √2 / √(n : ℝ)) := by
    intro k hk
    have hk2 : k ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkn : k ≤ n := by omega
    have hnk : 1 ≤ n - k := by omega
    have hnkR : (0 : ℝ) < √((n - k : ℕ) : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hnk)
    have hcmp : √(n : ℝ) ≤ √2 * √((n - k : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      have : n ≤ 2 * (n - k) := by omega
      exact_mod_cast this
    refine (h.measure_firstPassage_inter_barrier_le ⟨hvmin, hlo, hhi⟩ b hc hkn hnk).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [div_le_div_iff₀ hnkR hnR]
    nlinarith [Real.sqrt_nonneg ((n - k : ℕ) : ℝ), Real.sqrt_nonneg (n : ℝ)]
  
  have hsum1 : ∑ k ∈ Finset.range (n / 2 + 1), (μ (firstPassage G b k)).toReal ≤ 1 := by
    rw [← ENNReal.toReal_sum (fun k _ => measure_ne_top μ _),
      ← measure_biUnion_finset (pairwiseDisjoint_firstPassage G b _)
        (fun k _ => h.measurableSet_firstPassage b k)]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  rw [measure_biUnion_finset hdisj (fun k _ => hmeas k),
    ENNReal.toReal_sum (fun k _ => measure_ne_top μ _)]
  calc ∑ k ∈ Finset.range (n / 2 + 1), (μ (firstPassage G b k ∩ B)).toReal
      ≤ ∑ k ∈ Finset.range (n / 2 + 1),
          (μ (firstPassage G b k)).toReal * (K * √2 / √(n : ℝ)) := Finset.sum_le_sum hstep
    _ = (∑ k ∈ Finset.range (n / 2 + 1), (μ (firstPassage G b k)).toReal)
          * (K * √2 / √(n : ℝ)) := by rw [← Finset.sum_mul]
    _ ≤ 1 * (K * √2 / √(n : ℝ)) := by gcongr
    _ = K * √2 / √(n : ℝ) := one_mul _

noncomputable def pathMax (s : Finset ℕ) (f : ℕ → ℝ) : ℝ := s.fold max 0 f

lemma pathMax_le {s : Finset ℕ} {f : ℕ → ℝ} {C : ℝ} (h0 : 0 ≤ C) (hf : ∀ j ∈ s, f j ≤ C) :
    pathMax s f ≤ C :=
  (Finset.fold_max_le C).2 ⟨h0, hf⟩

lemma le_pathMax {s : Finset ℕ} {f : ℕ → ℝ} {j : ℕ} (hj : j ∈ s) : f j ≤ pathMax s f :=
  (Finset.le_fold_max (f j)).2 (Or.inr ⟨j, hj, le_rfl⟩)

lemma measurable_pathMax (s : Finset ℕ) : Measurable (pathMax s) := by
  classical
  induction s using Finset.induction with
  | empty =>
      have hrw : pathMax (∅ : Finset ℕ) = fun _ : ℕ → ℝ => (0 : ℝ) := by
        funext f; simp [pathMax]
      rw [hrw]; exact measurable_const
  | insert a s ha ih =>
      have hrw : pathMax (insert a s) = fun f : ℕ → ℝ => max (f a) (pathMax s f) := by
        funext f; simp only [pathMax, Finset.fold_insert ha]
      rw [hrw]
      exact (measurable_pi_apply a).max ih

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma pathMax_eq_blockSums (G : ℕ → Ω → ℝ) {m n : ℕ} (ω : Ω) :
    pathMax (Finset.Ico (m + 1) (n + 1)) (fun j => walk G j ω - walk G m ω)
      = pathMax (Finset.Ico (m + 1) (n + 1)) (blockSums m n fun i => G i ω) := by
  refine Finset.fold_congr ?_
  intro j hj
  rw [Finset.mem_Ico] at hj
  exact (blockSums_comp G (by omega) (by omega) ω).symm

omit [IsProbabilityMeasure μ] in

lemma IsGaussianWalk.indepFun_walk_pathMax (h : IsGaussianWalk G v μ) (m n : ℕ) :
    IndepFun (walk G m)
      (fun ω => pathMax (Finset.Ico (m + 1) (n + 1)) fun j => walk G j ω - walk G m ω) μ := by
  refine ((h.indepFun_prefixSums_blockSums m n).comp (measurable_pi_apply m)
    (measurable_pathMax (Finset.Ico (m + 1) (n + 1)))).congr ?_ ?_
  · filter_upwards with ω
    exact prefixSums_comp G le_rfl ω
  · filter_upwards with ω
    exact (pathMax_eq_blockSums G ω).symm

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma firstPassage_inter_barrier_subset_far (G : ℕ → Ω → ℝ) (b : ℝ) {c : ℝ} (hc : 0 ≤ c)
    {m n k : ℕ} (hmk : m < k) (hkn : k ≤ n) :
    firstPassage G b k ∩ {ω | ∀ j ≤ n, walk G j ω ≤ b + c}
      ⊆ {ω | walk G m ω
          + pathMax (Finset.Ico (m + 1) (n + 1)) (fun j => walk G j ω - walk G m ω)
            ∈ Set.Icc b (b + c)} := by
  rintro ω ⟨hk, hB⟩
  have hmb : walk G m ω ≤ b := hk.1 m hmk
  constructor
  · have hmem : k ∈ Finset.Ico (m + 1) (n + 1) := Finset.mem_Ico.2 ⟨by omega, by omega⟩
    have := le_pathMax (f := fun j => walk G j ω - walk G m ω) hmem
    linarith [hk.2]
  · have : pathMax (Finset.Ico (m + 1) (n + 1)) (fun j => walk G j ω - walk G m ω)
        ≤ b + c - walk G m ω := by
      refine pathMax_le (by linarith) fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      have := hB j (by omega)
      linarith
    linarith

theorem IsGaussianWalk.measure_biUnion_firstPassage_far_le (h : IsGaussianWalk G v μ) {vmin : ℝ}
    (hvmin : 0 < vmin) (hlo : ∀ i, vmin ≤ (v i : ℝ)) (b : ℝ) {c : ℝ} (hc : 0 ≤ c) {n : ℕ}
    (hn : 2 ≤ n) :
    (μ (⋃ k ∈ Finset.Ico (n / 2 + 1) (n + 1),
        (firstPassage G b k ∩ {ω | ∀ j ≤ n, walk G j ω ≤ b + c}))).toReal
      ≤ c / √(2 * π * (((n / 2 : ℕ) : ℝ) * vmin)) := by
  set m := n / 2 with hmdef
  have hm0 : m ≠ 0 := by omega
  have hMmeas : Measurable fun ω =>
      pathMax (Finset.Ico (m + 1) (n + 1)) fun j => walk G j ω - walk G m ω :=
    (measurable_pathMax _).comp
      (measurable_pi_lambda fun j => (h.measurable_walk j).sub (h.measurable_walk m))
  have hsub : (⋃ k ∈ Finset.Ico (m + 1) (n + 1),
      (firstPassage G b k ∩ {ω | ∀ j ≤ n, walk G j ω ≤ b + c}))
      ⊆ {ω | walk G m ω
          + pathMax (Finset.Ico (m + 1) (n + 1)) (fun j => walk G j ω - walk G m ω)
            ∈ Set.Icc b (b + c)} := by
    refine Set.iUnion₂_subset fun k hk => ?_
    have hk' := Finset.mem_Ico.1 hk
    exact firstPassage_inter_barrier_subset_far G b hc (by omega) (by omega)
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)) ?_
  exact h.measure_walk_add_mem_Icc_le hvmin hlo hm0 hMmeas (h.indepFun_walk_pathMax m n) b hc

noncomputable def maxWindowConst (vmin vmax c : ℝ) : ℝ :=
  barrierConst vmin vmax c * √2 + 2 * c / √(2 * π * vmin)

lemma one_le_maxWindowConst {vmin vmax c : ℝ} (hvmin : 0 < vmin) (hc : 0 ≤ c) :
    1 ≤ maxWindowConst vmin vmax c := by
  have hD := overshootConstMgf_nonneg (vmax := vmax) hvmin
  have hpv : (0 : ℝ) < √(π * vmin) := Real.sqrt_pos.2 (by positivity)
  have hb : (0 : ℝ) ≤ overshootConstMgf vmin vmax / √(π * vmin) := div_nonneg hD hpv.le
  have ha : (0 : ℝ) ≤ (c + 1) / √(2 * π * vmin) := by positivity
  have h3 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  have h2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hK : (1 : ℝ) ≤ barrierConst vmin vmax c := by rw [barrierConst]; linarith
  have hlast : (0 : ℝ) ≤ 2 * c / √(2 * π * vmin) := by positivity
  have hprod : (1 : ℝ) ≤ barrierConst vmin vmax c * √2 := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ barrierConst vmin vmax c * √2 := by
          exact mul_le_mul hK h2 (by norm_num) (by linarith)
  rw [maxWindowConst]
  linarith

lemma barrierConst_mono {vmin vmax c c' : ℝ} (hvmin : 0 < vmin) (hcc : c ≤ c') :
    barrierConst vmin vmax c ≤ barrierConst vmin vmax c' := by
  have hpos : (0 : ℝ) < √(2 * π * vmin) := Real.sqrt_pos.2 (by positivity)
  rw [barrierConst, barrierConst]
  gcongr

lemma barrierConst_eq_affine (vmin vmax c : ℝ) :
    barrierConst vmin vmax c = barrierConst vmin vmax 0 + 5 * c / √(2 * π * vmin) := by
  rw [barrierConst, barrierConst]
  ring

noncomputable def barrierConstBound (vmin vmax K : ℝ) : ℝ :=
  barrierConst vmin vmax 0 + 5 * K / √(2 * π * vmin)

lemma barrierConstBound_nonneg {vmin vmax K : ℝ} (hvmin : 0 < vmin) (hK : 0 ≤ K) :
    0 ≤ barrierConstBound vmin vmax K := by
  have h0 : (0 : ℝ) ≤ barrierConst vmin vmax 0 := barrierConst_nonneg hvmin le_rfl
  have h1 : (0 : ℝ) ≤ 5 * K / √(2 * π * vmin) := by positivity
  rw [barrierConstBound]
  linarith

lemma barrierConst_le_mul {vmin vmax c K M : ℝ} (hvmin : 0 < vmin) (hM : 1 ≤ M)
    (hc : c ≤ K * M) :
    barrierConst vmin vmax c ≤ barrierConstBound vmin vmax K * M := by
  have hs : (0 : ℝ) < √(2 * π * vmin) := Real.sqrt_pos.2 (by positivity)
  have h0 : (0 : ℝ) ≤ barrierConst vmin vmax 0 := barrierConst_nonneg hvmin le_rfl
  have hkey : 5 * c / √(2 * π * vmin) ≤ 5 * K / √(2 * π * vmin) * M := by
    rw [show 5 * K / √(2 * π * vmin) * M = 5 * (K * M) / √(2 * π * vmin) by ring]
    gcongr
  have h3 : barrierConst vmin vmax 0 ≤ barrierConst vmin vmax 0 * M :=
    le_mul_of_one_le_right h0 hM
  rw [barrierConst_eq_affine, barrierConstBound, add_mul]
  linarith

noncomputable def maxWindowConstBound (vmin vmax K : ℝ) : ℝ :=
  barrierConstBound vmin vmax K * √2 + 2 * K / √(2 * π * vmin)

lemma maxWindowConstBound_nonneg {vmin vmax K : ℝ} (hvmin : 0 < vmin) (hK : 0 ≤ K) :
    0 ≤ maxWindowConstBound vmin vmax K := by
  have hb : (0 : ℝ) ≤ barrierConstBound vmin vmax K := barrierConstBound_nonneg hvmin hK
  have h1 : (0 : ℝ) ≤ barrierConstBound vmin vmax K * √2 := mul_nonneg hb (Real.sqrt_nonneg 2)
  have h2 : (0 : ℝ) ≤ 2 * K / √(2 * π * vmin) := by positivity
  rw [maxWindowConstBound]
  linarith

lemma maxWindowConst_le_mul {vmin vmax c K M : ℝ} (hvmin : 0 < vmin) (hM : 1 ≤ M)
    (hc : c ≤ K * M) :
    maxWindowConst vmin vmax c ≤ maxWindowConstBound vmin vmax K * M := by
  have hs : (0 : ℝ) < √(2 * π * vmin) := Real.sqrt_pos.2 (by positivity)
  have hs2 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  have h1 := barrierConst_le_mul (vmax := vmax) hvmin hM hc
  have h2 : 2 * c / √(2 * π * vmin) ≤ 2 * K / √(2 * π * vmin) * M := by
    rw [show 2 * K / √(2 * π * vmin) * M = 2 * (K * M) / √(2 * π * vmin) by ring]
    gcongr
  have h3 : barrierConst vmin vmax c * √2 ≤ barrierConstBound vmin vmax K * √2 * M :=
    calc barrierConst vmin vmax c * √2 ≤ barrierConstBound vmin vmax K * M * √2 :=
          mul_le_mul_of_nonneg_right h1 hs2
      _ = barrierConstBound vmin vmax K * √2 * M := by ring
  rw [maxWindowConst, maxWindowConstBound, add_mul]
  linarith

theorem IsGaussianWalk.measure_max_mem_Ioc_le (h : IsGaussianWalk G v μ) {vmin vmax : ℝ}
    (hv : VarBracket v vmin vmax)
    (b : ℝ) {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    (μ ({ω | ∃ j ≤ n, b < walk G j ω} \ {ω | ∃ j ≤ n, b + c < walk G j ω})).toReal
      ≤ maxWindowConst vmin vmax c / √(n : ℝ) := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  classical
  set B := {ω | ∀ j ≤ n, walk G j ω ≤ b + c} with hBdef
  have hnR : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  
  rcases eq_or_lt_of_le hn with h1 | h2
  · have hn1 : (n : ℝ) = 1 := by rw [← h1]; norm_num
    rw [hn1, Real.sqrt_one, div_one]
    refine le_trans ?_ (one_le_maxWindowConst (vmax := vmax) hvmin hc)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  
  have hn2 : 2 ≤ n := h2
  have hsub : {ω | ∃ j ≤ n, b < walk G j ω} \ {ω | ∃ j ≤ n, b + c < walk G j ω}
      ⊆ (⋃ k ∈ Finset.range (n / 2 + 1), (firstPassage G b k ∩ B))
        ∪ (⋃ k ∈ Finset.Ico (n / 2 + 1) (n + 1), (firstPassage G b k ∩ B)) := by
    rintro ω ⟨h₁, h₂⟩
    have hB : ω ∈ B := fun j hj => not_lt.1 fun hcon => h₂ ⟨j, hj, hcon⟩
    have hF : ω ∈ ⋃ k ∈ Finset.range (n + 1), firstPassage G b k := by
      rw [iUnion_firstPassage G b n]; exact h₁
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hF
    obtain ⟨k, hk, hFk⟩ := hF
    by_cases hcase : k ≤ n / 2
    · exact Or.inl (Set.mem_biUnion (Finset.mem_range.2 (by omega)) ⟨hFk, hB⟩)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_Ico.2 ⟨by omega, by omega⟩) ⟨hFk, hB⟩)
  
  have hfar : (μ (⋃ k ∈ Finset.Ico (n / 2 + 1) (n + 1), (firstPassage G b k ∩ B))).toReal
      ≤ 2 * c / √(2 * π * vmin) / √(n : ℝ) := by
    refine (h.measure_biUnion_firstPassage_far_le hvmin hlo b hc hn2).trans ?_
    have hvpos : (0 : ℝ) < √(2 * π * vmin) := Real.sqrt_pos.2 (by positivity)
    have hmpos : (0 : ℝ) < √(((n / 2 : ℕ) : ℝ)) := Real.sqrt_pos.2 (by
      have : 0 < n / 2 := by omega
      exact_mod_cast this)
    have hsplit : √(2 * π * (((n / 2 : ℕ) : ℝ) * vmin))
        = √(2 * π * vmin) * √(((n / 2 : ℕ) : ℝ)) := by
      rw [show 2 * π * (((n / 2 : ℕ) : ℝ) * vmin) = (2 * π * vmin) * ((n / 2 : ℕ) : ℝ) by ring,
        Real.sqrt_mul (by positivity)]
    have hnm : √(n : ℝ) ≤ 2 * √(((n / 2 : ℕ) : ℝ)) := by
      rw [show (2 : ℝ) * √(((n / 2 : ℕ) : ℝ)) = √(4 * ((n / 2 : ℕ) : ℝ)) by
        rw [Real.sqrt_mul (by norm_num),
          show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
      refine Real.sqrt_le_sqrt ?_
      have : n ≤ 4 * (n / 2) := by omega
      exact_mod_cast this
    have hkey : c * √(2 * π * vmin) * √(n : ℝ)
        ≤ c * √(2 * π * vmin) * (2 * √(((n / 2 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left hnm (by positivity)
    rw [hsplit, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [hkey]
  
  have hnear :=
    h.measure_biUnion_firstPassage_inter_barrier_le ⟨hvmin, hlo, hhi⟩ b hc (by omega : 1 ≤ n)
  calc (μ ({ω | ∃ j ≤ n, b < walk G j ω} \ {ω | ∃ j ≤ n, b + c < walk G j ω})).toReal
      ≤ (μ ((⋃ k ∈ Finset.range (n / 2 + 1), (firstPassage G b k ∩ B))
          ∪ (⋃ k ∈ Finset.Ico (n / 2 + 1) (n + 1), (firstPassage G b k ∩ B)))).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ (μ (⋃ k ∈ Finset.range (n / 2 + 1), (firstPassage G b k ∩ B))).toReal
          + (μ (⋃ k ∈ Finset.Ico (n / 2 + 1) (n + 1), (firstPassage G b k ∩ B))).toReal := by
        rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        exact ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) (measure_union_le _ _)
    _ ≤ barrierConst vmin vmax c * √2 / √(n : ℝ) + 2 * c / √(2 * π * vmin) / √(n : ℝ) :=
        by exact add_le_add hnear hfar
    _ = maxWindowConst vmin vmax c / √(n : ℝ) := by rw [maxWindowConst, add_div]

end RMF
end HarperUnit32

/- Source: RMF.Probability.CurvedBarrier -/
section HarperUnit33
open MeasureTheory ProbabilityTheory Real

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω] {G : ℕ → Ω → ℝ} {μ : Measure Ω}

noncomputable def frozenBarrier (a L : ℝ) (j : ℕ) : ℝ := a + 10 * Real.log (min (j : ℝ) L)

@[simp] lemma frozenBarrier_zero (a : ℝ) {L : ℝ} (hL : 0 < L) : frozenBarrier a L 0 = a := by
  simp [frozenBarrier, min_eq_left hL.le]

lemma frozenBarrier_of_le {a L : ℝ} {j : ℕ} (hj : (j : ℝ) ≤ L) :
    frozenBarrier a L j = a + 10 * Real.log j := by
  rw [frozenBarrier, min_eq_left hj]

lemma frozenBarrier_mono {a L L' : ℝ} (hL : 0 < L) (hLL : L ≤ L') (j : ℕ) :
    frozenBarrier a L j ≤ frozenBarrier a L' j := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    rw [frozenBarrier_zero a hL, frozenBarrier_zero a (lt_of_lt_of_le hL hLL)]
  · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hpos : (0 : ℝ) < min (j : ℝ) L := lt_min (by linarith) hL
    have := Real.log_le_log hpos (min_le_min le_rfl hLL)
    simp only [frozenBarrier]
    linarith

lemma frozenBarrier_le_const {a L : ℝ} (hL : 1 ≤ L) (j : ℕ) :
    frozenBarrier a L j ≤ a + 10 * Real.log L := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    rw [frozenBarrier_zero a (by linarith)]
    linarith [Real.log_nonneg hL]
  · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hpos : (0 : ℝ) < min (j : ℝ) L := lt_min (by linarith) (by linarith)
    have := Real.log_le_log hpos (min_le_right (j : ℝ) L)
    simp only [frozenBarrier]
    linarith

noncomputable def curvedBarrierProb (μ : Measure Ω) (G : ℕ → Ω → ℝ) (a L : ℝ) (n : ℕ) : ℝ :=
  (μ {ω | ∀ j ≤ n, walk G j ω ≤ frozenBarrier a L j}).toReal

variable [IsProbabilityMeasure μ]

lemma curvedBarrierProb_mono {a L L' : ℝ} (hL : 0 < L) (hLL : L ≤ L') (n : ℕ) :
    curvedBarrierProb μ G a L n ≤ curvedBarrierProb μ G a L' n :=
  ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun _ hω j hj => (hω j hj).trans (frozenBarrier_mono hL hLL j))

lemma curvedBarrierProb_le_barrierProb {a L : ℝ} (hL : 1 ≤ L) (n : ℕ) :
    curvedBarrierProb μ G a L n ≤ barrierProb μ G (a + 10 * Real.log L) n :=
  ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun _ hω j hj => (hω j hj).trans (frozenBarrier_le_const hL j))

omit [IsProbabilityMeasure μ] in

lemma curvedBarrierProb_of_le {a L : ℝ} {n : ℕ} (hL : (n : ℝ) ≤ L) :
    curvedBarrierProb μ G a L n
      = (μ {ω | ∀ j ≤ n, walk G j ω ≤ a + 10 * Real.log j}).toReal := by
  refine congrArg ENNReal.toReal (congrArg μ (Set.ext fun ω => ?_))
  simp only [Set.mem_setOf_eq]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  rw [frozenBarrier_of_le (le_trans (by exact_mod_cast hj) hL)]

end RMF
end HarperUnit33

/- Source: RMF.Probability.ProductIndependence -/
section HarperUnit34
open MeasureTheory ProbabilityTheory

namespace RMF

variable {ι Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]

noncomputable def sumElimProd (X : ι → Ω → E) (Y : ι → Ω' → E) : ι ⊕ ι → Ω × Ω' → E :=
  Sum.elim (fun i (ω : Ω × Ω') => X i ω.1) (fun i (ω : Ω × Ω') => Y i ω.2)

omit [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] in
@[simp] lemma sumElimProd_inl (X : ι → Ω → E) (Y : ι → Ω' → E) (i : ι) (ω : Ω × Ω') :
    sumElimProd X Y (Sum.inl i) ω = X i ω.1 := rfl

omit [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] in
@[simp] lemma sumElimProd_inr (X : ι → Ω → E) (Y : ι → Ω' → E) (i : ι) (ω : Ω × Ω') :
    sumElimProd X Y (Sum.inr i) ω = Y i ω.2 := rfl

lemma measurable_sumElimProd {X : ι → Ω → E} {Y : ι → Ω' → E}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ i, Measurable (Y i)) :
    ∀ i, Measurable (sumElimProd X Y i) := by
  rintro (i | i)
  · exact (hXm i).comp measurable_fst
  · exact (hYm i).comp measurable_snd

open scoped Classical in

private noncomputable def prefixIdx (t r : Finset ι) : Finset (ι ⊕ ι) :=
  r.image Sum.inl ∪ t.image Sum.inr

open scoped Classical in
omit [MeasurableSpace Ω] [MeasurableSpace Ω'] in
omit [MeasurableSpace E] in
private lemma sum_prefixIdx [AddCommMonoid E] {X : ι → Ω → E} {Y : ι → Ω' → E}
    (t r : Finset ι)
    (ω : Ω × Ω') :
    (∑ i ∈ (prefixIdx t r).attach, sumElimProd X Y (i : ι ⊕ ι) ω)
      = (∑ i ∈ t, Y i ω.2) + ∑ i ∈ r, X i ω.1 := by
  have hdisj : Disjoint (r.image Sum.inl) (t.image (Sum.inr : ι → ι ⊕ ι)) := by
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hx'
    simp at hv
  rw [Finset.sum_attach _ fun i => sumElimProd X Y i ω, prefixIdx, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h => Sum.inl_injective h),
    Finset.sum_image (fun _ _ _ _ h => Sum.inr_injective h)]
  simp only [sumElimProd_inl, sumElimProd_inr]
  exact add_comm _ _

variable {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem iIndepFun_sumElim_prod {X : ι → Ω → E} {Y : ι → Ω' → E}
    (hX : iIndepFun X P) (hY : iIndepFun Y Q) :
    iIndepFun (sumElimProd X Y) (P.prod Q) := by
  rw [iIndepFun_iff]
  intro s f' hf'
  simp only [MeasurableSpace.measurableSet_comap] at hf'
  choose! A hAm hAeq using hf'
  
  set U : Set Ω := ⋂ i ∈ s.toLeft, X i ⁻¹' A (Sum.inl i) with hUdef
  set V : Set Ω' := ⋂ i ∈ s.toRight, Y i ⁻¹' A (Sum.inr i) with hVdef
  
  have hinl : ∀ i ∈ s.toLeft,
      f' (Sum.inl i) = (X i ⁻¹' A (Sum.inl i)) ×ˢ (Set.univ : Set Ω') := by
    intro i hi
    rw [← hAeq _ (Finset.mem_toLeft.mp hi)]
    ext ω
    simp [sumElimProd]
  have hinr : ∀ i ∈ s.toRight,
      f' (Sum.inr i) = (Set.univ : Set Ω) ×ˢ (Y i ⁻¹' A (Sum.inr i)) := by
    intro i hi
    rw [← hAeq _ (Finset.mem_toRight.mp hi)]
    ext ω
    simp [sumElimProd]
  
  have hset : (⋂ i ∈ s, f' i) = U ×ˢ V := by
    ext ω
    simp only [Set.mem_iInter, hUdef, hVdef, Set.mem_prod, Set.mem_preimage]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have hmem := h (Sum.inl i) (Finset.mem_toLeft.mp hi)
        rw [hinl i hi] at hmem
        exact hmem.1
      · have hmem := h (Sum.inr i) (Finset.mem_toRight.mp hi)
        rw [hinr i hi] at hmem
        exact hmem.2
    · rintro ⟨h1, h2⟩ i hi
      cases i with
      | inl j =>
        rw [hinl j (Finset.mem_toLeft.mpr hi)]
        exact ⟨h1 j (Finset.mem_toLeft.mpr hi), Set.mem_univ _⟩
      | inr j =>
        rw [hinr j (Finset.mem_toRight.mpr hi)]
        exact ⟨Set.mem_univ _, h2 j (Finset.mem_toRight.mpr hi)⟩
  
  have hU : P U = ∏ i ∈ s.toLeft, P (X i ⁻¹' A (Sum.inl i)) :=
    hX.meas_biInter fun i hi =>
      ⟨A (Sum.inl i), hAm _ (Finset.mem_toLeft.mp hi), rfl⟩
  have hV : Q V = ∏ i ∈ s.toRight, Q (Y i ⁻¹' A (Sum.inr i)) :=
    hY.meas_biInter fun i hi =>
      ⟨A (Sum.inr i), hAm _ (Finset.mem_toRight.mp hi), rfl⟩
  rw [hset, Measure.prod_prod, hU, hV,
    Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by
      rw [hinl i hi, Measure.prod_prod, measure_univ, mul_one]
  · exact Finset.prod_congr rfl fun i hi => by
      rw [hinr i hi, Measure.prod_prod, measure_univ, one_mul]

theorem iIndepFun_curry {κ : Type*} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ι → κ → Ω → E} (mY : ∀ i j, Measurable (Y i j))
    (h : iIndepFun (fun (p : ι × κ) ω => Y p.1 p.2 ω) P) :
    iIndepFun (fun i ω => fun j => Y i j ω) P := by
  have _ : ∀ i j, IsProbabilityMeasure (P.map (Y i j)) := fun i j =>
    inferInstance
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
  have hcur : (fun ω i => fun j => Y i j ω)
      = (MeasurableEquiv.curry ι κ E) ∘ (fun ω (p : ι × κ) => Y p.1 p.2 ω) := rfl
  rw [hcur, ← Measure.map_map (MeasurableEquiv.curry ι κ E).measurable (by fun_prop),
    (iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)).1 h,
    MeasureTheory.Measure.infinitePi_map_curry (fun i j => P.map (Y i j))]
  refine congrArg MeasureTheory.Measure.infinitePi (funext fun i => ?_)
  have hi : iIndepFun (fun j => Y i j) P :=
    h.precomp (g := fun j : κ => (i, j)) fun a b hab => (Prod.mk.injEq .. ▸ hab).2
  exact ((iIndepFun_iff_map_fun_eq_infinitePi_map (fun j => mY i j)).1 hi).symm

theorem iIndepFun_pairProd {X : ι → Ω → E} {Y : ι → Ω' → E}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ i, Measurable (Y i))
    (hX : iIndepFun X P) (hY : iIndepFun Y Q) :
    iIndepFun (fun i (ω : Ω × Ω') => (X i ω.1, Y i ω.2)) (P.prod Q) := by
  set gmap : ι × Bool → ι ⊕ ι := fun p => cond p.2 (Sum.inr p.1) (Sum.inl p.1) with hgmap
  have hginj : Function.Injective gmap := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ h
    cases b <;> cases b' <;> simp_all
  set Yb : ι → Bool → Ω × Ω' → E := fun i b ω => cond b (Y i ω.2) (X i ω.1) with hYbdef
  have hYbm : ∀ i b, Measurable (Yb i b) := by
    intro i b
    cases b
    · exact (hXm i).comp measurable_fst
    · exact (hYm i).comp measurable_snd
  have hpair : iIndepFun (fun (p : ι × Bool) => Yb p.1 p.2) (P.prod Q) := by
    have h := (iIndepFun_sumElim_prod hX hY).precomp hginj
    have hfun : (fun p : ι × Bool => sumElimProd X Y (gmap p))
        = fun p : ι × Bool => Yb p.1 p.2 := by
      funext p ω
      rcases p with ⟨i, b⟩
      cases b <;> rfl
    exact hfun ▸ h
  exact (iIndepFun_curry hYbm hpair).comp
    (fun _ => fun u : Bool → E => (u false, u true)) fun _ => by fun_prop

theorem indepFun_comp_fst_snd {F : Type*} [MeasurableSpace F] (X : Ω → E) (Y : Ω' → F) :
    IndepFun (fun ω : Ω × Ω' => X ω.1) (fun ω : Ω × Ω' => Y ω.2) (P.prod Q) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro t r ht hr
  have h1 : (fun ω : Ω × Ω' => X ω.1) ⁻¹' t ∩ (fun ω : Ω × Ω' => Y ω.2) ⁻¹' r
      = (X ⁻¹' t) ×ˢ (Y ⁻¹' r) := by ext ω; simp
  have h2 : (fun ω : Ω × Ω' => X ω.1) ⁻¹' t = (X ⁻¹' t) ×ˢ (Set.univ : Set Ω') := by
    ext ω; simp
  have h3 : (fun ω : Ω × Ω' => Y ω.2) ⁻¹' r = (Set.univ : Set Ω) ×ˢ (Y ⁻¹' r) := by
    ext ω; simp
  rw [h1, h2, h3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ,
    measure_univ, mul_one, one_mul]

lemma map_fst_prod_eq {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure Q] :
    Measure.map Prod.fst (P.prod Q) = P := by
  rw [Measure.map_fst_prod, measure_univ, one_smul]

lemma map_snd_prod_eq {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] : Measure.map Prod.snd (P.prod Q) = Q := by
  rw [Measure.map_snd_prod, measure_univ, one_smul]

lemma integral_comp_fst {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
    ∫ z, f z.1 ∂(P.prod Q) = ∫ ω, f ω ∂P := by
  have h := integral_map (μ := P.prod Q) (φ := Prod.fst) (f := f)
    measurable_fst.aemeasurable (by rwa [map_fst_prod_eq])
  rw [map_fst_prod_eq] at h
  exact h.symm

lemma integral_comp_snd {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {g : Ω' → ℝ} (hg : AEStronglyMeasurable g Q) :
    ∫ z, g z.2 ∂(P.prod Q) = ∫ ω, g ω ∂Q := by
  have h := integral_map (μ := P.prod Q) (φ := Prod.snd) (f := g)
    measurable_snd.aemeasurable (by rwa [map_snd_prod_eq])
  rw [map_snd_prod_eq] at h
  exact h.symm

lemma integrable_comp_fst {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {f : Ω → ℝ} (hf : Integrable f P) :
    Integrable (fun z : Ω × Ω' => f z.1) (P.prod Q) := by
  refine Integrable.comp_aemeasurable ?_ measurable_fst.aemeasurable
  rwa [map_fst_prod_eq]

lemma integrable_comp_snd {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {g : Ω' → ℝ} (hg : Integrable g Q) :
    Integrable (fun z : Ω × Ω' => g z.2) (P.prod Q) := by
  refine Integrable.comp_aemeasurable ?_ measurable_snd.aemeasurable
  rwa [map_snd_prod_eq]

open scoped Classical in

theorem indepFun_prefix_left [AddCommMonoid E] [MeasurableAdd₂ E]
    {X : ι → Ω → E} {Y : ι → Ω' → E}
    (hX : iIndepFun X P) (hY : iIndepFun Y Q)
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ i, Measurable (Y i))
    {t r : Finset ι} {a : ι} (har : a ∉ r) :
    IndepFun (fun ω : Ω × Ω' => (∑ i ∈ t, Y i ω.2) + ∑ i ∈ r, X i ω.1)
      (fun ω : Ω × Ω' => X a ω.1) (P.prod Q) := by
  have hnot : (Sum.inl a : ι ⊕ ι) ∉ prefixIdx t r := by
    simp only [prefixIdx, Finset.mem_union, Finset.mem_image, not_or]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, hxeq⟩
      rw [Sum.inl.injEq] at hxeq
      exact har (hxeq ▸ hx)
    · rintro ⟨x, _, hxeq⟩
      simp at hxeq
  have hind := (iIndepFun_sumElim_prod hX hY).indepFun_finset
    (prefixIdx t r) {Sum.inl a} (Finset.disjoint_singleton_right.2 hnot)
    (measurable_sumElimProd hXm hYm)
  have hcomp := hind.comp
    (φ := fun v : ↑(prefixIdx t r) → E => ∑ i ∈ Finset.univ, v i)
    (ψ := fun v : ↑({Sum.inl a} : Finset (ι ⊕ ι)) → E => ∑ i ∈ Finset.univ, v i)
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  have heq₂ : ∀ ω : Ω × Ω',
      (∑ i ∈ ({Sum.inl a} : Finset (ι ⊕ ι)).attach, sumElimProd X Y (i : ι ⊕ ι) ω)
        = X a ω.1 := by
    intro ω
    rw [Finset.sum_attach _ fun i => sumElimProd X Y i ω, Finset.sum_singleton]
    rfl
  simpa only [Function.comp_def, Finset.univ_eq_attach, sum_prefixIdx, heq₂] using hcomp

open scoped Classical in

theorem indepFun_prefix_right [AddCommMonoid E] [MeasurableAdd₂ E]
    {X : ι → Ω → E} {Y : ι → Ω' → E}
    (hX : iIndepFun X P) (hY : iIndepFun Y Q)
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ i, Measurable (Y i))
    {t r : Finset ι} {a : ι} (hat : a ∉ t) :
    IndepFun (fun ω : Ω × Ω' => (∑ i ∈ t, Y i ω.2) + ∑ i ∈ r, X i ω.1)
      (fun ω : Ω × Ω' => Y a ω.2) (P.prod Q) := by
  have hnot : (Sum.inr a : ι ⊕ ι) ∉ prefixIdx t r := by
    simp only [prefixIdx, Finset.mem_union, Finset.mem_image, not_or]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, _, hxeq⟩
      simp at hxeq
    · rintro ⟨x, hx, hxeq⟩
      rw [Sum.inr.injEq] at hxeq
      exact hat (hxeq ▸ hx)
  have hind := (iIndepFun_sumElim_prod hX hY).indepFun_finset
    (prefixIdx t r) {Sum.inr a} (Finset.disjoint_singleton_right.2 hnot)
    (measurable_sumElimProd hXm hYm)
  have hcomp := hind.comp
    (φ := fun v : ↑(prefixIdx t r) → E => ∑ i ∈ Finset.univ, v i)
    (ψ := fun v : ↑({Sum.inr a} : Finset (ι ⊕ ι)) → E => ∑ i ∈ Finset.univ, v i)
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  have heq₂ : ∀ ω : Ω × Ω',
      (∑ i ∈ ({Sum.inr a} : Finset (ι ⊕ ι)).attach, sumElimProd X Y (i : ι ⊕ ι) ω)
        = Y a ω.2 := by
    intro ω
    rw [Finset.sum_attach _ fun i => sumElimProd X Y i ω, Finset.sum_singleton]
    rfl
  simpa only [Function.comp_def, Finset.univ_eq_attach, sum_prefixIdx, heq₂] using hcomp

theorem abs_integral_sum_sub_le {ι : Type*} {s : Finset ι}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f f₁ f₂ f₃ : ℝ → ℝ} {M₀ M₁ M₂ M₃ : ℝ}
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (hf₂ : ∀ x, HasDerivAt f₂ (f₃ x) x)
    (hM₀ : ∀ x, |f x| ≤ M₀) (hM₁ : ∀ x, |f₁ x| ≤ M₁) (hM₂ : ∀ x, |f₂ x| ≤ M₂)
    (hM₃ : ∀ x, |f₃ x| ≤ M₃)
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
    (hTG : ∀ i ∈ s, Integrable (fun ω => |G i ω| ^ 3) Q) :
    |(∫ ω, f (∑ i ∈ s, ξ i ω) ∂P) - ∫ ω, f (∑ i ∈ s, G i ω) ∂Q|
      ≤ M₃ * ∑ i ∈ s, ((∫ ω, |ξ i ω| ^ 3 ∂P) + ∫ ω, |G i ω| ^ 3 ∂Q) := by
  classical
  set R : Measure (Ω × Ω') := P.prod Q with hRdef
  set X : ι → Ω × Ω' → ℝ := fun i z => ξ i z.1 with hXdef
  set Y : ι → Ω × Ω' → ℝ := fun i z => G i z.2 with hYdef
  have hXm : ∀ i, Measurable (X i) := fun i => (hξm i).comp measurable_fst
  have hYm : ∀ i, Measurable (Y i) := fun i => (hGm i).comp measurable_snd
  
  have eX₁ : ∀ i, (∫ z, X i z ∂R) = ∫ ω, ξ i ω ∂P := fun i =>
    integral_comp_fst (hξm i).aestronglyMeasurable
  have eY₁ : ∀ i, (∫ z, Y i z ∂R) = ∫ ω, G i ω ∂Q := fun i =>
    integral_comp_snd (hGm i).aestronglyMeasurable
  have eX₂ : ∀ i, (∫ z, X i z * X i z ∂R) = ∫ ω, ξ i ω * ξ i ω ∂P := by
    intro i; have hi := hξm i
    exact integral_comp_fst (f := fun ω => ξ i ω * ξ i ω) (by fun_prop)
  have eY₂ : ∀ i, (∫ z, Y i z * Y i z ∂R) = ∫ ω, G i ω * G i ω ∂Q := by
    intro i; have hi := hGm i
    exact integral_comp_snd (g := fun ω => G i ω * G i ω) (by fun_prop)
  have eX₃ : ∀ i, (∫ z, |X i z| ^ 3 ∂R) = ∫ ω, |ξ i ω| ^ 3 ∂P := by
    intro i; have hi := hξm i
    exact integral_comp_fst (f := fun ω => |ξ i ω| ^ 3) (by fun_prop)
  have eY₃ : ∀ i, (∫ z, |Y i z| ^ 3 ∂R) = ∫ ω, |G i ω| ^ 3 ∂Q := by
    intro i; have hi := hGm i
    exact integral_comp_snd (g := fun ω => |G i ω| ^ 3) (by fun_prop)
  
  have hsumX : ∀ z : Ω × Ω', (∑ i ∈ s, X i z) = ∑ i ∈ s, ξ i z.1 := fun z => rfl
  have hsumY : ∀ z : Ω × Ω', (∑ i ∈ s, Y i z) = ∑ i ∈ s, G i z.2 := fun z => rfl
  have eEndX : (∫ z, f (∑ i ∈ s, X i z) ∂R) = ∫ ω, f (∑ i ∈ s, ξ i ω) ∂P := by
    simp only [hsumX]
    exact integral_comp_fst (Ω' := Ω')
      (((continuous_iff_continuousAt.2 fun x => (hf x).continuousAt).measurable.comp
        (Finset.measurable_sum s fun i _ => hξm i))).aestronglyMeasurable
  have eEndY : (∫ z, f (∑ i ∈ s, Y i z) ∂R) = ∫ ω, f (∑ i ∈ s, G i ω) ∂Q := by
    simp only [hsumY]
    exact integral_comp_snd (Ω := Ω)
      (((continuous_iff_continuousAt.2 fun x => (hf x).continuousAt).measurable.comp
        (Finset.measurable_sum s fun i _ => hGm i))).aestronglyMeasurable
  
  have key := abs_integral_telescope_le_of_indep (μ := R) (s := s) hf hf₁ hf₂ hM₀ hM₁ hM₂ hM₃
    hXm hYm
    (fun i hi => by rw [hXdef]; exact integrable_comp_fst (hξ₁ i hi))
    (fun i hi => by rw [hXdef]; exact integrable_comp_fst (hξ₂ i hi))
    (fun i hi => by rw [hYdef]; exact integrable_comp_snd (hG₁ i hi))
    (fun i hi => by rw [hYdef]; exact integrable_comp_snd (hG₂ i hi))
    (fun i hi => by rw [eX₁, eY₁]; exact hm₁ i hi)
    (fun i hi => by rw [eX₂, eY₂]; exact hm₂ i hi)
    (fun i hi => by rw [hXdef]; exact integrable_comp_fst (hTξ i hi))
    (fun i hi => by rw [hYdef]; exact integrable_comp_snd (hTG i hi))
    (fun a _ t r hat har =>
      ⟨indepFun_prefix_left hξi hGi hξm hGm har, indepFun_prefix_right hξi hGi hξm hGm hat⟩)
  rw [eEndX, eEndY] at key
  refine key.trans (le_of_eq ?_)
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [eX₃, eY₃]

omit [MeasurableSpace Ω] [MeasurableSpace Ω'] in

private lemma prefix_pair_eq {ι : Type*} (ξ : ι → Ω → ℝ × ℝ) (G : ι → Ω' → ℝ × ℝ)
    (t r : Finset ι) :
    (fun z : Ω × Ω' => (((∑ i ∈ t, (G i z.2).1) + ∑ i ∈ r, (ξ i z.1).1),
        ((∑ i ∈ t, (G i z.2).2) + ∑ i ∈ r, (ξ i z.1).2)))
      = fun z : Ω × Ω' => (∑ i ∈ t, G i z.2) + ∑ i ∈ r, ξ i z.1 := by
  funext z
  rw [Prod.ext_iff]
  refine ⟨?_, ?_⟩
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum]

set_option maxHeartbeats 1300000 in

theorem abs_integral_window_pair_sum_sub_le {ι : Type*} {s : Finset ι}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ξ : ι → Ω → ℝ × ℝ} {G : ι → Ω' → ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ) (a₁ b₁ a₂ b₂ : ℝ)
    (hξm : ∀ i, Measurable (ξ i)) (hGm : ∀ i, Measurable (G i))
    (hξi : iIndepFun ξ P) (hGi : iIndepFun G Q)
    (hmξ : ∀ i ∈ s, ∀ j, Integrable (fun ω => quadMonomial j (ξ i ω)) P)
    (hmG : ∀ i ∈ s, ∀ j, Integrable (fun ω => quadMonomial j (G i ω)) Q)
    (hmom : ∀ i ∈ s, ∀ j, (∫ ω, quadMonomial j (ξ i ω) ∂P)
      = ∫ ω, quadMonomial j (G i ω) ∂Q)
    (hTξ : ∀ i ∈ s, Integrable (fun ω => windowLindebergBound δ (ξ i ω)) P)
    (hTG : ∀ i ∈ s, Integrable (fun ω => windowLindebergBound δ (G i ω)) Q) :
    |(∫ ω, window δ a₁ b₁ (∑ i ∈ s, (ξ i ω).1)
          * window δ a₂ b₂ (∑ i ∈ s, (ξ i ω).2) ∂P)
        - ∫ ω, window δ a₁ b₁ (∑ i ∈ s, (G i ω).1)
            * window δ a₂ b₂ (∑ i ∈ s, (G i ω).2) ∂Q|
      ≤ ∑ i ∈ s, ((∫ ω, windowLindebergBound δ (ξ i ω) ∂P)
          + ∫ ω, windowLindebergBound δ (G i ω) ∂Q) := by
  classical
  have hξc : ∀ i, Measurable fun z : Ω × Ω' => ξ i z.1 := fun i => (hξm i).comp measurable_fst
  have hGc : ∀ i, Measurable fun z : Ω × Ω' => G i z.2 := fun i => (hGm i).comp measurable_snd
  
  have eXq : ∀ i j, (∫ z, quadMonomial j (ξ i z.1) ∂(P.prod Q))
      = ∫ ω, quadMonomial j (ξ i ω) ∂P := fun i j =>
    integral_comp_fst (f := fun ω => quadMonomial j (ξ i ω))
      ((measurable_quadMonomial j).comp (hξm i)).aestronglyMeasurable
  have eYq : ∀ i j, (∫ z, quadMonomial j (G i z.2) ∂(P.prod Q))
      = ∫ ω, quadMonomial j (G i ω) ∂Q := fun i j =>
    integral_comp_snd (g := fun ω => quadMonomial j (G i ω))
      ((measurable_quadMonomial j).comp (hGm i)).aestronglyMeasurable
  have eXT : ∀ i, (∫ z, windowLindebergBound δ (ξ i z.1) ∂(P.prod Q))
      = ∫ ω, windowLindebergBound δ (ξ i ω) ∂P := fun i =>
    integral_comp_fst (f := fun ω => windowLindebergBound δ (ξ i ω))
      ((measurable_windowLindebergBound δ).comp (hξm i)).aestronglyMeasurable
  have eYT : ∀ i, (∫ z, windowLindebergBound δ (G i z.2) ∂(P.prod Q))
      = ∫ ω, windowLindebergBound δ (G i ω) ∂Q := fun i =>
    integral_comp_snd (g := fun ω => windowLindebergBound δ (G i ω))
      ((measurable_windowLindebergBound δ).comp (hGm i)).aestronglyMeasurable
  
  have hendX : Measurable fun ω : Ω => window δ a₁ b₁ (∑ i ∈ s, (ξ i ω).1)
      * window δ a₂ b₂ (∑ i ∈ s, (ξ i ω).2) :=
    ((measurable_window δ a₁ b₁).comp
        (Finset.measurable_sum s fun i _ => (hξm i).fst)).mul
      ((measurable_window δ a₂ b₂).comp (Finset.measurable_sum s fun i _ => (hξm i).snd))
  have hendY : Measurable fun ω : Ω' => window δ a₁ b₁ (∑ i ∈ s, (G i ω).1)
      * window δ a₂ b₂ (∑ i ∈ s, (G i ω).2) :=
    ((measurable_window δ a₁ b₁).comp
        (Finset.measurable_sum s fun i _ => (hGm i).fst)).mul
      ((measurable_window δ a₂ b₂).comp (Finset.measurable_sum s fun i _ => (hGm i).snd))
  have eEndX : (∫ z, window δ a₁ b₁ (∑ i ∈ s, (ξ i z.1).1)
        * window δ a₂ b₂ (∑ i ∈ s, (ξ i z.1).2) ∂(P.prod Q))
      = ∫ ω, window δ a₁ b₁ (∑ i ∈ s, (ξ i ω).1)
          * window δ a₂ b₂ (∑ i ∈ s, (ξ i ω).2) ∂P :=
    integral_comp_fst (Ω' := Ω') hendX.aestronglyMeasurable
  have eEndY : (∫ z, window δ a₁ b₁ (∑ i ∈ s, (G i z.2).1)
        * window δ a₂ b₂ (∑ i ∈ s, (G i z.2).2) ∂(P.prod Q))
      = ∫ ω, window δ a₁ b₁ (∑ i ∈ s, (G i ω).1)
          * window δ a₂ b₂ (∑ i ∈ s, (G i ω).2) ∂Q :=
    integral_comp_snd (Ω := Ω) hendY.aestronglyMeasurable
  
  have key := abs_integral_telescope_window_le_of_indep (μ := P.prod Q) (s := s)
    (X := fun i z => ξ i z.1) (Y := fun i z => G i z.2)
    (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) hδ hξc hGc
    (fun i hi j => integrable_comp_fst (hmξ i hi j))
    (fun i hi j => integrable_comp_snd (hmG i hi j))
    (fun i hi j => by rw [eXq i j, eYq i j]; exact hmom i hi j)
    (fun i hi => integrable_comp_fst (hTξ i hi))
    (fun i hi => integrable_comp_snd (hTG i hi))
    (fun a _ t r hat har => by
      rw [prefix_pair_eq ξ G t r]
      exact ⟨indepFun_prefix_left hξi hGi hξm hGm har,
        indepFun_prefix_right hξi hGi hξm hGm hat⟩)
  rw [eEndX, eEndY] at key
  refine key.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  rw [eXT i, eYT i]

theorem abs_integral_smoothIndicator_pair_sum_sub_le {ι : Type*} {t : Finset ι}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ξ : ι → Ω → ℝ × ℝ} {G : ι → Ω' → ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ) (u₁ v₁ u₂ v₂ : ℝ)
    (hξm : ∀ i, Measurable (ξ i)) (hGm : ∀ i, Measurable (G i))
    (hξi : iIndepFun ξ P) (hGi : iIndepFun G Q)
    (hmξ : ∀ i ∈ t, ∀ j, Integrable (fun ω => quadMonomial j (ξ i ω)) P)
    (hmG : ∀ i ∈ t, ∀ j, Integrable (fun ω => quadMonomial j (G i ω)) Q)
    (hmom : ∀ i ∈ t, ∀ j, (∫ ω, quadMonomial j (ξ i ω) ∂P)
      = ∫ ω, quadMonomial j (G i ω) ∂Q)
    (hTξ : ∀ i ∈ t, Integrable (fun ω => windowLindebergBound δ (ξ i ω)) P)
    (hTG : ∀ i ∈ t, Integrable (fun ω => windowLindebergBound δ (G i ω)) Q) :
    |(∫ ω, smoothIndicatorUpper δ u₁ v₁ (∑ i ∈ t, (ξ i ω).1)
            * smoothIndicatorUpper δ u₂ v₂ (∑ i ∈ t, (ξ i ω).2) ∂P)
          - ∫ ω, smoothIndicatorUpper δ u₁ v₁ (∑ i ∈ t, (G i ω).1)
              * smoothIndicatorUpper δ u₂ v₂ (∑ i ∈ t, (G i ω).2) ∂Q|
        ≤ ∑ i ∈ t, ((∫ ω, windowLindebergBound δ (ξ i ω) ∂P)
            + ∫ ω, windowLindebergBound δ (G i ω) ∂Q)
      ∧ |(∫ ω, smoothIndicatorLower δ u₁ v₁ (∑ i ∈ t, (ξ i ω).1)
            * smoothIndicatorLower δ u₂ v₂ (∑ i ∈ t, (ξ i ω).2) ∂P)
          - ∫ ω, smoothIndicatorLower δ u₁ v₁ (∑ i ∈ t, (G i ω).1)
              * smoothIndicatorLower δ u₂ v₂ (∑ i ∈ t, (G i ω).2) ∂Q|
        ≤ ∑ i ∈ t, ((∫ ω, windowLindebergBound δ (ξ i ω) ∂P)
            + ∫ ω, windowLindebergBound δ (G i ω) ∂Q) :=
  ⟨abs_integral_window_pair_sum_sub_le hδ (u₁ - δ) (v₁ + δ) (u₂ - δ) (v₂ + δ)
      hξm hGm hξi hGi hmξ hmG hmom hTξ hTG,
    abs_integral_window_pair_sum_sub_le hδ u₁ v₁ u₂ v₂ hξm hGm hξi hGi hmξ hmG hmom hTξ hTG⟩

theorem integral_windowLindebergBound_le {P : Measure Ω}
    {ξ : Ω → ℝ × ℝ} {δ T₁ T₂ : ℝ} (hδ : 0 < δ)
    (hint : Integrable (fun ω => windowLindebergBound δ (ξ ω)) P)
    (h₁ : Integrable (fun ω => |(ξ ω).1| ^ 3) P) (h₂ : Integrable (fun ω => |(ξ ω).2| ^ 3) P)
    (hT₁ : (∫ ω, |(ξ ω).1| ^ 3 ∂P) ≤ T₁) (hT₂ : (∫ ω, |(ξ ω).2| ^ 3 ∂P) ≤ T₂) :
    (∫ ω, windowLindebergBound δ (ξ ω) ∂P) ≤ 3600 / δ ^ 3 * (T₁ + T₂) := by
  have hc : (0 : ℝ) ≤ 900 / δ ^ 3 := by positivity
  have hc' : (0 : ℝ) ≤ 3600 / δ ^ 3 := by positivity
  have hmono : (∫ ω, windowLindebergBound δ (ξ ω) ∂P)
      ≤ ∫ ω, 3600 / δ ^ 3 * (|(ξ ω).1| ^ 3 + |(ξ ω).2| ^ 3) ∂P := by
    refine integral_mono hint ((h₁.add h₂).const_mul _) fun ω => ?_
    calc windowLindebergBound δ (ξ ω)
        ≤ 900 / δ ^ 3 * (|(ξ ω).1| + |(ξ ω).2|) ^ 3 := windowLindebergBound_le hδ (ξ ω)
      _ ≤ 900 / δ ^ 3 * (4 * (|(ξ ω).1| ^ 3 + |(ξ ω).2| ^ 3)) :=
          mul_le_mul_of_nonneg_left (add_cube_le (abs_nonneg _) (abs_nonneg _)) hc
      _ = 3600 / δ ^ 3 * (|(ξ ω).1| ^ 3 + |(ξ ω).2| ^ 3) := by ring
  rw [integral_const_mul, integral_add h₁ h₂] at hmono
  nlinarith [hmono, hT₁, hT₂, hc']

theorem sum_integral_windowLindebergBound_le {ι : Type*} {t : Finset ι}
    {P : Measure Ω} {Q : Measure Ω'}
    {ξ : ι → Ω → ℝ × ℝ} {G : ι → Ω' → ℝ × ℝ} {δ T : ℝ} (hδ : 0 < δ)
    (hintξ : ∀ i ∈ t, Integrable (fun ω => windowLindebergBound δ (ξ i ω)) P)
    (hintG : ∀ i ∈ t, Integrable (fun ω => windowLindebergBound δ (G i ω)) Q)
    (hξ₁ : ∀ i ∈ t, Integrable (fun ω => |(ξ i ω).1| ^ 3) P)
    (hξ₂ : ∀ i ∈ t, Integrable (fun ω => |(ξ i ω).2| ^ 3) P)
    (hG₁ : ∀ i ∈ t, Integrable (fun ω => |(G i ω).1| ^ 3) Q)
    (hG₂ : ∀ i ∈ t, Integrable (fun ω => |(G i ω).2| ^ 3) Q)
    (hsum : ∑ i ∈ t, ((∫ ω, |(ξ i ω).1| ^ 3 ∂P) + (∫ ω, |(ξ i ω).2| ^ 3 ∂P)
        + (∫ ω, |(G i ω).1| ^ 3 ∂Q) + ∫ ω, |(G i ω).2| ^ 3 ∂Q) ≤ T) :
    ∑ i ∈ t, ((∫ ω, windowLindebergBound δ (ξ i ω) ∂P)
        + ∫ ω, windowLindebergBound δ (G i ω) ∂Q) ≤ 3600 / δ ^ 3 * T := by
  have hc : (0 : ℝ) ≤ 3600 / δ ^ 3 := by positivity
  have hterm : ∀ i ∈ t, (∫ ω, windowLindebergBound δ (ξ i ω) ∂P)
        + (∫ ω, windowLindebergBound δ (G i ω) ∂Q)
      ≤ 3600 / δ ^ 3 * ((∫ ω, |(ξ i ω).1| ^ 3 ∂P) + (∫ ω, |(ξ i ω).2| ^ 3 ∂P)
          + (∫ ω, |(G i ω).1| ^ 3 ∂Q) + ∫ ω, |(G i ω).2| ^ 3 ∂Q) := by
    intro i hi
    have hξ := integral_windowLindebergBound_le hδ (hintξ i hi) (hξ₁ i hi) (hξ₂ i hi)
      le_rfl le_rfl
    have hG := integral_windowLindebergBound_le hδ (hintG i hi) (hG₁ i hi) (hG₂ i hi)
      le_rfl le_rfl
    nlinarith [hξ, hG, hc]
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hsum hc

end RMF
end HarperUnit34

/- Source: RMF.EulerProduct.LogField -/
section HarperUnit35
open Finset MeasureTheory ProbabilityTheory

namespace RMF

noncomputable def localLog (w : ℂ) (z : ℂ) : ℝ := -Real.log ‖1 - z * w‖

lemma measurable_localLog (w : ℂ) : Measurable (localLog w) :=
  (Real.measurable_log.comp (by fun_prop : Measurable fun z : ℂ => ‖1 - z * w‖)).neg

lemma norm_one_sub_mul_bounds {w z : ℂ} (hz : ‖z‖ = 1) :
    1 - ‖w‖ ≤ ‖1 - z * w‖ ∧ ‖1 - z * w‖ ≤ 1 + ‖w‖ := by
  have hzw : ‖z * w‖ = ‖w‖ := by rw [norm_mul, hz, one_mul]
  constructor
  · have h := norm_sub_norm_le (1 : ℂ) (z * w)
    rwa [norm_one, hzw] at h
  · have h := norm_sub_le (1 : ℂ) (z * w)
    rwa [norm_one, hzw] at h

lemma localLog_eq_neg_log_one_sub_localW (w : ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    localLog w z = -(Real.log (1 - localW w z) / 2) := by
  have hsq : ‖1 - z * w‖ ^ 2 = 1 - localW w z := norm_one_sub_mul_sq_eq hz
  rw [localLog, ← hsq, Real.log_pow]
  push_cast
  ring

lemma abs_localW_le {w z : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ 1 / 5) :
    |localW w z| ≤ 11 / 5 * ‖w‖ := by
  have ht0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg w
  have hre : |(z * w).re| ≤ ‖w‖ :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hz, one_mul])
  have h := abs_sub (2 * (z * w).re) (‖w‖ ^ 2)
  rw [abs_mul, abs_two, abs_pow, abs_of_nonneg ht0] at h
  rw [localW]
  nlinarith

lemma abs_localLog_le {w z : ℂ} {θ : ℝ} (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ θ) (hθ : θ < 1) :
    |localLog w z| ≤ Real.log ((1 - θ)⁻¹) := by
  obtain ⟨hlow, hhigh⟩ := norm_one_sub_mul_bounds (w := w) hz
  have ht0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg w
  have ht1 : ‖w‖ < 1 := hw.trans_lt hθ
  have hlow' : (1 - ‖w‖) ^ (1 : ℝ) ≤ ‖1 - z * w‖ := by rwa [Real.rpow_one]
  have hhigh' : ‖1 - z * w‖ ≤ ((1 - ‖w‖)⁻¹) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    refine hhigh.trans ?_
    rw [← one_div, le_div_iff₀ (by linarith : (0 : ℝ) < 1 - ‖w‖)]
    nlinarith
  rw [localLog, abs_neg]
  have h := abs_log_le_of_rpow_bounds (R := 1) zero_le_one le_rfl ht0 hw hθ hlow' hhigh'
  rwa [one_mul] at h

lemma prod_norm_inv_one_sub_rpow_eq_exp {ι : Type*} (A : Finset ι) (q : ι → ℝ) (w : ι → ℂ)
    {z : ℂ} (hz : ‖z‖ = 1) (hw : ∀ a ∈ A, ‖w a‖ < 1) :
    (∏ a ∈ A, ‖(1 - z * w a)⁻¹‖ ^ (2 * q a))
      = Real.exp (2 * ∑ a ∈ A, q a * localLog (w a) z) := by
  have hpos : ∀ a ∈ A, (0 : ℝ) < ‖1 - z * w a‖ := by
    intro a ha
    have h1 : ‖z * w a‖ = ‖w a‖ := by rw [norm_mul, hz, one_mul]
    have h2 := norm_sub_norm_le (1 : ℂ) (z * w a)
    rw [norm_one, h1] at h2
    linarith [hw a ha]
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun a ha => ?_
  rw [norm_inv, Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _),
    Real.rpow_def_of_pos (hpos a ha)]
  simp only [localLog]
  congr 1
  ring

lemma abs_localLog_sub_localTaylorTwo_le {w z : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ 1 / 5) :
    |localLog w z - localTaylorTwo w z| ≤ 12 * ‖w‖ ^ 3 := by
  have ht0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg w
  have hW := abs_localW_le hz hw
  have hWhalf : |localW w z| ≤ 1 / 2 := by nlinarith
  have hlog := abs_neg_log_one_sub_sub_le hWhalf
  have hL : localLog w z = -(Real.log (1 - localW w z)) / 2 := by
    rw [localLog_eq_neg_log_one_sub_localW w hz]
    ring
  have hre : |(z * w).re| ≤ ‖w‖ :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hz, one_mul])
  
  have e1 : (z * w) * (z * w) = z ^ 2 * w ^ 2 := by ring
  have e2 : ((z * w) * (starRingEnd ℂ) (z * w)).re = ‖w‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_mul, hz, one_mul]
  have hre2 : (z * w).re * (z * w).re = ((z ^ 2 * w ^ 2).re + ‖w‖ ^ 2) / 2 := by
    rw [re_mul_re, e1, e2]
  have hWdef : localW w z = 2 * (z * w).re - ‖w‖ ^ 2 := rfl
  have hid : (localW w z + localW w z ^ 2 / 2) / 2
      = localTaylorTwo w z - (z * w).re * ‖w‖ ^ 2 + ‖w‖ ^ 4 / 4 := by
    rw [hWdef, localTaylorTwo]
    nlinarith [hre2]
  have hsplit : localLog w z - localTaylorTwo w z
      = (-(Real.log (1 - localW w z)) - (localW w z + localW w z ^ 2 / 2)) / 2
        + (-((z * w).re * ‖w‖ ^ 2) + ‖w‖ ^ 4 / 4) := by
    rw [hL]
    linarith [hid]
  have hcube : |localW w z| ^ 3 ≤ (11 / 5 * ‖w‖) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) hW 3
  have h1 : |(-(Real.log (1 - localW w z)) - (localW w z + localW w z ^ 2 / 2)) / 2|
      ≤ |localW w z| ^ 3 := by
    rw [abs_div, abs_two]
    linarith [hlog]
  have h2 : |(-((z * w).re * ‖w‖ ^ 2) + ‖w‖ ^ 4 / 4)| ≤ ‖w‖ ^ 3 + ‖w‖ ^ 4 / 4 := by
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖w‖ ^ 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖w‖ ^ 4 / 4)]
    nlinarith [hre]
  rw [hsplit]
  refine le_trans (abs_add_le _ _) ?_
  nlinarith [h1, h2, hcube, pow_nonneg ht0 3]

lemma abs_sum_smul_localLog_sub_sum_smul_localTaylorTwo_le {ι : Type*} {A : Finset ι}
    {q : ι → ℝ} {w : ι → ℂ} {z : ℂ} {Q t : ℝ} (hz : ‖z‖ = 1)
    (hq : ∀ a ∈ A, |q a| ≤ Q) (hw : ∀ a ∈ A, ‖w a‖ ≤ t) (ht : t ≤ 1 / 5) :
    |(∑ a ∈ A, q a * localLog (w a) z) - ∑ a ∈ A, q a * localTaylorTwo (w a) z|
      ≤ 12 * Q * A.card * t ^ 3 := by
  rcases A.eq_empty_or_nonempty with hA | ⟨a₀, ha₀⟩
  · subst hA
    simp
  have hQ0 : 0 ≤ Q := le_trans (abs_nonneg _) (hq a₀ ha₀)
  have hterm : ∀ a ∈ A, |q a * localLog (w a) z - q a * localTaylorTwo (w a) z|
      ≤ 12 * Q * t ^ 3 := by
    intro a ha
    have hwa : ‖w a‖ ≤ 1 / 5 := le_trans (hw a ha) ht
    have hloc := abs_localLog_sub_localTaylorTwo_le hz hwa
    have hcube : ‖w a‖ ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (norm_nonneg _) (hw a ha) 3
    calc |q a * localLog (w a) z - q a * localTaylorTwo (w a) z|
        = |q a| * |localLog (w a) z - localTaylorTwo (w a) z| := by
          rw [← mul_sub, abs_mul]
      _ ≤ Q * (12 * t ^ 3) := by
          refine mul_le_mul (hq a ha) (le_trans hloc (by linarith)) (abs_nonneg _) hQ0
      _ = 12 * Q * t ^ 3 := by ring
  calc |(∑ a ∈ A, q a * localLog (w a) z) - ∑ a ∈ A, q a * localTaylorTwo (w a) z|
      = |∑ a ∈ A, (q a * localLog (w a) z - q a * localTaylorTwo (w a) z)| := by
        rw [Finset.sum_sub_distrib]
    _ ≤ ∑ a ∈ A, |q a * localLog (w a) z - q a * localTaylorTwo (w a) z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ A, 12 * Q * t ^ 3 := Finset.sum_le_sum hterm
    _ = 12 * Q * A.card * t ^ 3 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

lemma abs_localLog_sub_re_le {w z : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ 1 / 5) :
    |localLog w z - (z * w).re| ≤ 6 * ‖w‖ ^ 2 := by
  have ht0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg w
  have hW := abs_localW_le hz hw
  have hWhalf : |(-localW w z)| ≤ 1 / 2 := by rw [abs_neg]; nlinarith
  have hlog := abs_log_one_add_sub_le hWhalf
  rw [show (1 : ℝ) + -localW w z = 1 - localW w z by ring] at hlog
  have hstep : |localLog w z - localW w z / 2| ≤ localW w z ^ 2 := by
    rw [localLog_eq_neg_log_one_sub_localW w hz,
      show -(Real.log (1 - localW w z) / 2) - localW w z / 2
        = -((Real.log (1 - localW w z) - -localW w z) / 2) by ring, abs_neg, abs_div, abs_two]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    nlinarith [sq_abs (localW w z)]
  have hhalf : localW w z / 2 - (z * w).re = -(‖w‖ ^ 2 / 2) := by rw [localW]; ring
  have hWsq : localW w z ^ 2 ≤ (11 / 5 * ‖w‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hW 2
  have htri := abs_sub_le (localLog w z) (localW w z / 2) ((z * w).re)
  rw [hhalf, abs_neg, abs_div, abs_two, abs_pow, abs_of_nonneg ht0] at htri
  nlinarith

lemma ae_abs_localLog_le {w : ℂ} {θ : ℝ} (hw : ‖w‖ ≤ θ) (hθ : θ < 1) :
    ∀ᵐ z ∂steinhausLaw, ‖localLog w z‖ ≤ Real.log ((1 - θ)⁻¹) := by
  filter_upwards [norm_eq_one_steinhausLaw] with z hz
  rw [Real.norm_eq_abs]
  exact abs_localLog_le hz hw hθ

lemma integrable_localLog_mul {w₁ w₂ : ℂ} {θ : ℝ} (h₁ : ‖w₁‖ ≤ θ) (h₂ : ‖w₂‖ ≤ θ)
    (hθ : θ < 1) :
    Integrable (fun z => localLog w₁ z * localLog w₂ z) steinhausLaw :=
  integrable_of_norm_le_steinhausLaw
    (((measurable_localLog w₁).mul (measurable_localLog w₂)).aestronglyMeasurable)
    (Real.log ((1 - θ)⁻¹) ^ 2) <| by
      filter_upwards [ae_abs_localLog_le h₁ hθ, ae_abs_localLog_le h₂ hθ] with z hz₁ hz₂
      rw [Real.norm_eq_abs, abs_mul, sq]
      rw [Real.norm_eq_abs] at hz₁ hz₂
      exact mul_le_mul hz₁ hz₂ (abs_nonneg _) ((abs_nonneg _).trans hz₁)

lemma integral_localLog_eq_zero {w : ℂ} (hw : ‖w‖ < 1) :
    ∫ z, localLog w z ∂steinhausLaw = 0 := by
  have hne : ∀ x : ℂ, ‖x‖ ≤ 1 → (1 : ℂ) - x * w ≠ 0 := by
    intro x hx1 h
    have hlt : ‖x * w‖ < 1 := by
      rw [norm_mul]
      calc ‖x‖ * ‖w‖ ≤ 1 * ‖w‖ := by gcongr
        _ = ‖w‖ := one_mul _
        _ < 1 := hw
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hharm : InnerProductSpace.HarmonicOnNhd (fun z : ℂ => Real.log ‖1 - z * w‖)
      (Metric.closedBall (0 : ℂ) |(1 : ℝ)|) := fun x hx =>
    AnalyticAt.harmonicAt_log_norm (f := fun z : ℂ => 1 - z * w) (by fun_prop)
      (hne x (by simpa using mem_closedBall_zero_iff.mp hx))
  have hmeas : Measurable fun z : ℂ => Real.log ‖1 - z * w‖ :=
    Real.measurable_log.comp (by fun_prop)
  simp only [localLog]
  rw [integral_neg, integral_steinhausLaw_eq_circleAverage hmeas,
    HarmonicOnNhd.circleAverage_eq hharm]
  simp

private lemma sq_mul_le_cube_add_cube {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 * b ≤ a ^ 3 + b ^ 3 := by
  rcases le_total a b with h | h
  · have h1 : a ^ 2 * b ≤ b ^ 2 * b :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h 2) hb
    nlinarith [pow_nonneg ha 3]
  · have h1 : a ^ 2 * b ≤ a ^ 2 * a := mul_le_mul_of_nonneg_left h (sq_nonneg a)
    nlinarith [pow_nonneg hb 3]

lemma abs_localLog_mul_sub_le {w₁ w₂ z : ℂ} (hz : ‖z‖ = 1) (h₁ : ‖w₁‖ ≤ 1 / 5)
    (h₂ : ‖w₂‖ ≤ 1 / 5) :
    |localLog w₁ z * localLog w₂ z - (z * w₁).re * (z * w₂).re|
      ≤ 20 * (‖w₁‖ ^ 3 + ‖w₂‖ ^ 3) := by
  have hn₁ : (0 : ℝ) ≤ ‖w₁‖ := norm_nonneg w₁
  have hn₂ : (0 : ℝ) ≤ ‖w₂‖ := norm_nonneg w₂
  have ha₁ : |(z * w₁).re| ≤ ‖w₁‖ :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hz, one_mul])
  have ha₂ : |(z * w₂).re| ≤ ‖w₂‖ :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hz, one_mul])
  have hr₁ := abs_localLog_sub_re_le hz h₁
  have hr₂ := abs_localLog_sub_re_le hz h₂
  have hc₁ : |(localLog w₁ z - (z * w₁).re) * (z * w₂).re| ≤ 6 * (‖w₁‖ ^ 2 * ‖w₂‖) := by
    rw [abs_mul]
    exact (mul_le_mul hr₁ ha₂ (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hc₂ : |(z * w₁).re * (localLog w₂ z - (z * w₂).re)| ≤ 6 * (‖w₂‖ ^ 2 * ‖w₁‖) := by
    rw [abs_mul]
    exact (mul_le_mul ha₁ hr₂ (abs_nonneg _) hn₁).trans_eq (by ring)
  have hc₃ : |(localLog w₁ z - (z * w₁).re) * (localLog w₂ z - (z * w₂).re)|
      ≤ 36 * (‖w₁‖ ^ 2 * ‖w₂‖ ^ 2) := by
    rw [abs_mul]
    exact (mul_le_mul hr₁ hr₂ (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hcube₁ := sq_mul_le_cube_add_cube hn₁ hn₂
  have hcube₂ := sq_mul_le_cube_add_cube hn₂ hn₁
  have hcube₃ : ‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 ≤ (‖w₁‖ ^ 3 + ‖w₂‖ ^ 3) / 5 := by
    have h : ‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 ≤ ‖w₁‖ ^ 2 * ‖w₂‖ * (1 / 5) :=
      calc ‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 = ‖w₁‖ ^ 2 * ‖w₂‖ * ‖w₂‖ := by ring
        _ ≤ ‖w₁‖ ^ 2 * ‖w₂‖ * (1 / 5) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    linarith
  rw [show localLog w₁ z * localLog w₂ z - (z * w₁).re * (z * w₂).re
      = (localLog w₁ z - (z * w₁).re) * (z * w₂).re
        + (z * w₁).re * (localLog w₂ z - (z * w₂).re)
        + (localLog w₁ z - (z * w₁).re) * (localLog w₂ z - (z * w₂).re) by ring]
  refine (abs_add_three _ _ _).trans ?_
  linarith [pow_nonneg hn₁ 3, pow_nonneg hn₂ 3]

lemma abs_integral_localLog_mul_sub_le {w₁ w₂ : ℂ} (h₁ : ‖w₁‖ ≤ 1 / 5) (h₂ : ‖w₂‖ ≤ 1 / 5) :
    |(∫ z, localLog w₁ z * localLog w₂ z ∂steinhausLaw)
      - (w₁ * (starRingEnd ℂ) w₂).re / 2| ≤ 20 * (‖w₁‖ ^ 3 + ‖w₂‖ ^ 3) := by
  have hθ : (1 : ℝ) / 5 < 1 := by norm_num
  have hprod := integrable_localLog_mul h₁ h₂ hθ
  have hre : Integrable (fun z : ℂ => (z * w₁).re * (z * w₂).re) steinhausLaw :=
    integrable_of_norm_le_steinhausLaw (by fun_prop) (‖w₁‖ * ‖w₂‖) <| by
      filter_upwards [norm_eq_one_steinhausLaw] with z hz
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hz, one_mul]))
        ((Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hz, one_mul]))
        (abs_nonneg _) (norm_nonneg _)
  rw [← integral_re_mul_mul_re_steinhausLaw, ← integral_sub hprod hre]
  have key := norm_integral_le_of_norm_le_const (μ := steinhausLaw)
    (C := 20 * (‖w₁‖ ^ 3 + ‖w₂‖ ^ 3))
    (f := fun z => localLog w₁ z * localLog w₂ z - (z * w₁).re * (z * w₂).re) <| by
      filter_upwards [norm_eq_one_steinhausLaw] with z hz
      rw [Real.norm_eq_abs]
      exact abs_localLog_mul_sub_le hz h₁ h₂
  rw [Real.norm_eq_abs] at key
  simpa using key

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def logNormEuler (f : Ω → ArithmeticFunction ℂ) (y : ℕ) (s : ℂ) (ω : Ω) : ℝ :=
  Real.log ‖randomEulerProduct f y s ω‖

lemma logNormEuler_ae_eq_sum {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re) :
    logNormEuler (fun ω => compMultExtension fun p => X p ω) y s
      =ᵐ[μ] fun ω => ∑ p ∈ Nat.primesBelow y, localLog ((p : ℂ) ^ (-s)) (X p ω) := by
  have hrmf : IsSteinhausRMF (fun ω => compMultExtension fun p => X p ω) μ := hX.isSteinhausRMF
  filter_upwards [hrmf.randomEulerProduct_eq y hs,
    ae_forall_norm_le_one hX norm_le_one_steinhausLaw y] with ω hω hnorm
  have hpos : ∀ p ∈ Nat.primesBelow y,
      (0 : ℝ) < ‖1 - (compMultExtension fun q => X q ω) p * (p : ℂ) ^ (-s)‖ := by
    intro p hp
    have hprime := Nat.prime_of_mem_primesBelow hp
    rw [compMultExtension_apply_prime _ hprime]
    have hw : ‖(p : ℂ) ^ (-s)‖ < 1 := norm_prime_cpow_neg_lt_one hprime hs
    have h := norm_sub_norm_le (1 : ℂ) (X p ω * (p : ℂ) ^ (-s))
    rw [norm_one, norm_mul] at h
    nlinarith [hnorm p hp, norm_nonneg (X p ω), norm_nonneg ((p : ℂ) ^ (-s))]
  rw [logNormEuler, hω, norm_prod,
    Real.log_prod fun p hp => by
      rw [norm_inv]
      exact inv_ne_zero (hpos p hp).ne']
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [norm_inv, Real.log_inv, compMultExtension_apply_prime _ (Nat.prime_of_mem_primesBelow hp),
    localLog]

lemma norm_one_sub_mul_pos {w z : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ < 1) : 0 < ‖1 - z * w‖ := by
  have h1 : ‖z * w‖ < 1 := by
    rw [norm_mul]
    calc ‖z‖ * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
      _ = ‖w‖ := one_mul _
      _ < 1 := hw
  have h2 := norm_sub_norm_le (1 : ℂ) (z * w)
  rw [norm_one] at h2
  linarith

end RMF
end HarperUnit35

/- Source: RMF.EulerProduct.JointMoments -/
section HarperUnit36
open Finset MeasureTheory

namespace RMF

variable {ι : Type*}

noncomputable def taylorPoly (J : Finset ι) (α a : ι → ℝ) : ℝ :=
  1 + (∑ j ∈ J, α j * a j) + (∑ j ∈ J, α j * a j) ^ 2 / 2 + (∑ j ∈ J, α j * a j ^ 2) / 2

@[simp] lemma taylorPoly_empty (α a : ι → ℝ) : taylorPoly (∅ : Finset ι) α a = 1 := by
  simp [taylorPoly]

lemma one_sub_rpow_neg_eq_exp {α a : ℝ} (ha : |a| ≤ 1 / 2) :
    (1 - a) ^ (-α) = Real.exp (α * (-Real.log (1 - a))) := by
  obtain ⟨h1, h2⟩ := abs_le.mp ha
  rw [Real.rpow_def_of_pos (by linarith)]
  congr 1
  ring

lemma prod_one_sub_rpow_neg_eq_exp (J : Finset ι) {α a : ι → ℝ}
    (ha : ∀ j ∈ J, |a j| ≤ 1 / 2) :
    ∏ j ∈ J, (1 - a j) ^ (-α j) = Real.exp (∑ j ∈ J, α j * (-Real.log (1 - a j))) := by
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun j hj => one_sub_rpow_neg_eq_exp (ha j hj)

lemma abs_sum_mul_negLog_sub_le {Q : ℝ} (hQ : 0 ≤ Q) (J : Finset ι) {α a : ι → ℝ}
    (hα : ∀ j ∈ J, |α j| ≤ Q) {δ : ℝ} (hδ2 : δ ≤ 1 / 2) (ha : ∀ j ∈ J, |a j| ≤ δ) :
    |(∑ j ∈ J, α j * (-Real.log (1 - a j)))
        - ((∑ j ∈ J, α j * a j) + (∑ j ∈ J, α j * a j ^ 2) / 2)|
      ≤ 2 * Q * J.card * δ ^ 3 := by
  have hterm : ∀ j ∈ J,
      |α j * (-Real.log (1 - a j)) - (α j * a j + α j * a j ^ 2 / 2)| ≤ 2 * Q * δ ^ 3 := by
    intro j hj
    have haj : |a j| ≤ 1 / 2 := (ha j hj).trans hδ2
    have hL := abs_neg_log_one_sub_sub_le haj
    have hcube : |a j| ^ 3 ≤ δ ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) (ha j hj) 3
    have hrw : α j * (-Real.log (1 - a j)) - (α j * a j + α j * a j ^ 2 / 2)
        = α j * ((-Real.log (1 - a j)) - (a j + a j ^ 2 / 2)) := by ring
    rw [hrw, abs_mul]
    calc |α j| * |(-Real.log (1 - a j)) - (a j + a j ^ 2 / 2)|
        ≤ Q * (2 * |a j| ^ 3) := mul_le_mul (hα j hj) hL (abs_nonneg _) hQ
      _ ≤ Q * (2 * δ ^ 3) := by
          have : (0:ℝ) ≤ Q := hQ
          nlinarith
      _ = 2 * Q * δ ^ 3 := by ring
  have hsplit : (∑ j ∈ J, α j * (-Real.log (1 - a j)))
      - ((∑ j ∈ J, α j * a j) + (∑ j ∈ J, α j * a j ^ 2) / 2)
      = ∑ j ∈ J, (α j * (-Real.log (1 - a j)) - (α j * a j + α j * a j ^ 2 / 2)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [hsplit]
  calc |∑ j ∈ J, (α j * (-Real.log (1 - a j)) - (α j * a j + α j * a j ^ 2 / 2))|
      ≤ ∑ j ∈ J, |α j * (-Real.log (1 - a j)) - (α j * a j + α j * a j ^ 2 / 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ J, 2 * Q * δ ^ 3 := Finset.sum_le_sum hterm
    _ = 2 * Q * J.card * δ ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma abs_sum_mul_negLog_le {Q : ℝ} (hQ : 0 ≤ Q) (J : Finset ι) {α a : ι → ℝ}
    (hα : ∀ j ∈ J, |α j| ≤ Q) {δ : ℝ} (hδ2 : δ ≤ 1 / 2) (ha : ∀ j ∈ J, |a j| ≤ δ) :
    |∑ j ∈ J, α j * (-Real.log (1 - a j))| ≤ 2 * Q * J.card * δ := by
  have hterm : ∀ j ∈ J, |α j * (-Real.log (1 - a j))| ≤ 2 * Q * δ := by
    intro j hj
    have haj : |a j| ≤ 1 / 2 := (ha j hj).trans hδ2
    have hL := abs_neg_log_one_sub_sub_le haj
    have h1 : |(-Real.log (1 - a j))| ≤ 2 * |a j| := by
      have h2 : |a j + a j ^ 2 / 2| ≤ |a j| + |a j| ^ 2 / 2 := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_div, abs_pow, abs_two]
      have h3 := (abs_sub_abs_le_abs_sub (-Real.log (1 - a j)) (a j + a j ^ 2 / 2)).trans hL
      have h4 : |a j| ^ 2 ≤ |a j| / 2 := by nlinarith [abs_nonneg (a j), haj]
      have h5 : |a j| ^ 3 ≤ |a j| / 4 := by nlinarith [abs_nonneg (a j), haj]
      linarith [abs_nonneg (a j)]
    rw [abs_mul]
    calc |α j| * |(-Real.log (1 - a j))| ≤ Q * (2 * |a j|) :=
          mul_le_mul (hα j hj) h1 (abs_nonneg _) hQ
      _ ≤ Q * (2 * δ) := by nlinarith [ha j hj]
      _ = 2 * Q * δ := by ring
  calc |∑ j ∈ J, α j * (-Real.log (1 - a j))|
      ≤ ∑ j ∈ J, |α j * (-Real.log (1 - a j))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ J, 2 * Q * δ := Finset.sum_le_sum hterm
    _ = 2 * Q * J.card * δ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma abs_sum_mul_le {Q : ℝ} (hQ : 0 ≤ Q) (J : Finset ι) {α a : ι → ℝ}
    (hα : ∀ j ∈ J, |α j| ≤ Q) {δ : ℝ} (ha : ∀ j ∈ J, |a j| ≤ δ) :
    |∑ j ∈ J, α j * a j| ≤ Q * J.card * δ := by
  have hterm : ∀ j ∈ J, |α j * a j| ≤ Q * δ := by
    intro j hj
    rw [abs_mul]
    exact mul_le_mul (hα j hj) (ha j hj) (abs_nonneg _) hQ
  calc |∑ j ∈ J, α j * a j| ≤ ∑ j ∈ J, |α j * a j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ J, Q * δ := Finset.sum_le_sum hterm
    _ = Q * J.card * δ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma abs_sum_mul_sq_le {Q : ℝ} (hQ : 0 ≤ Q) (J : Finset ι) {α a : ι → ℝ}
    (hα : ∀ j ∈ J, |α j| ≤ Q) {δ : ℝ} (ha : ∀ j ∈ J, |a j| ≤ δ) :
    |∑ j ∈ J, α j * a j ^ 2| ≤ Q * J.card * δ ^ 2 := by
  have hterm : ∀ j ∈ J, |α j * a j ^ 2| ≤ Q * δ ^ 2 := by
    intro j hj
    rw [abs_mul, abs_pow]
    exact mul_le_mul (hα j hj) (pow_le_pow_left₀ (abs_nonneg _) (ha j hj) 2)
      (by positivity) hQ
  calc |∑ j ∈ J, α j * a j ^ 2| ≤ ∑ j ∈ J, |α j * a j ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ J, Q * δ ^ 2 := Finset.sum_le_sum hterm
    _ = Q * J.card * δ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma abs_one_add_add_sq_add_le {M S V : ℝ} (hM : 0 ≤ M) (hS : |S| ≤ M / 2) (hV : |V| ≤ M / 4) :
    |1 + S + S ^ 2 / 2 + V / 2| ≤ 1 + M / 2 + M ^ 2 / 8 + M / 8 := by
  obtain ⟨hS1, hS2⟩ := abs_le.mp hS
  obtain ⟨hV1, hV2⟩ := abs_le.mp hV
  have hsq : S ^ 2 ≤ M ^ 2 / 4 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg S]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg S]

lemma abs_exp_sub_quadratic_le {M u S V δ : ℝ} (hM : 0 ≤ M) (hδ2 : δ ≤ 1 / 2)
    (hu : |u| ≤ 2 * M * δ) (hS : |S| ≤ M * δ) (hV : |V| ≤ M * δ ^ 2)
    (hbig : 1 < 2 * M * δ) :
    |Real.exp u - (1 + S + S ^ 2 / 2 + V / 2)|
      ≤ (Real.exp M + (1 + M / 2 + M ^ 2 / 8 + M / 8)) * (2 * M) ^ 3 * δ ^ 3 := by
  have hMδ : 0 < 2 * M * δ := lt_trans zero_lt_one hbig
  have hδpos : 0 < δ := by nlinarith
  have hSb : |S| ≤ M / 2 := by nlinarith [abs_nonneg S]
  have hVb : |V| ≤ M / 4 := by nlinarith [abs_nonneg V, sq_nonneg δ]
  have hexpb : |Real.exp u| ≤ Real.exp M := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self u).trans (hu.trans (by nlinarith)))
  have hquad := abs_one_add_add_sq_add_le hM hSb hVb
  have hsum : |Real.exp u - (1 + S + S ^ 2 / 2 + V / 2)|
      ≤ Real.exp M + (1 + M / 2 + M ^ 2 / 8 + M / 8) := by
    linarith [abs_sub (Real.exp u) (1 + S + S ^ 2 / 2 + V / 2)]
  have hone : (1:ℝ) ≤ (2 * M * δ) ^ 3 := one_le_pow₀ hbig.le
  have hpos : (0:ℝ) < Real.exp M + (1 + M / 2 + M ^ 2 / 8 + M / 8) := by positivity
  calc |Real.exp u - (1 + S + S ^ 2 / 2 + V / 2)|
      ≤ Real.exp M + (1 + M / 2 + M ^ 2 / 8 + M / 8) := hsum
    _ = (Real.exp M + (1 + M / 2 + M ^ 2 / 8 + M / 8)) * 1 := (mul_one _).symm
    _ ≤ (Real.exp M + (1 + M / 2 + M ^ 2 / 8 + M / 8)) * (2 * M * δ) ^ 3 :=
        mul_le_mul_of_nonneg_left hone hpos.le
    _ = (Real.exp M + (1 + M / 2 + M ^ 2 / 8 + M / 8)) * (2 * M) ^ 3 * δ ^ 3 := by ring

theorem exists_taylor_bound_prod {Q : ℝ} (hQ : 0 ≤ Q) (J : Finset ι) :
    ∃ C > 0, ∀ (α a : ι → ℝ) (δ : ℝ), (∀ j ∈ J, |α j| ≤ Q) → 0 ≤ δ → δ ≤ 1 / 2 →
      (∀ j ∈ J, |a j| ≤ δ) →
      |∏ j ∈ J, (1 - a j) ^ (-α j) - taylorPoly J α a| ≤ C * δ ^ 3 := by
  set n : ℝ := (J.card : ℝ) with hn
  have hn0 : 0 ≤ n := by positivity
  have hQn : 0 ≤ Q * n := mul_nonneg hQ hn0
  set B : ℝ := 1 + Q * n / 2 + (Q * n) ^ 2 / 8 + Q * n / 8 with hB
  have hB0 : 0 < B := by rw [hB]; positivity
  refine ⟨1 + 2 * Q * n + (2 * Q * n) ^ 3 + 9 / 4 * (Q * n) ^ 2
    + (Real.exp (Q * n) + B) * (2 * Q * n) ^ 3, by positivity, ?_⟩
  intro α a δ hα hδ0 hδ2 ha
  have hahalf : ∀ j ∈ J, |a j| ≤ 1 / 2 := fun j hj => (ha j hj).trans hδ2
  set u : ℝ := ∑ j ∈ J, α j * (-Real.log (1 - a j)) with hu
  set S : ℝ := ∑ j ∈ J, α j * a j with hS
  set V : ℝ := ∑ j ∈ J, α j * a j ^ 2 with hV
  have hprod : ∏ j ∈ J, (1 - a j) ^ (-α j) = Real.exp u :=
    prod_one_sub_rpow_neg_eq_exp J hahalf
  have hT : taylorPoly J α a = 1 + S + S ^ 2 / 2 + V / 2 := rfl
  have huSV : |u - (S + V / 2)| ≤ 2 * Q * n * δ ^ 3 :=
    abs_sum_mul_negLog_sub_le hQ J hα hδ2 ha
  have huK : |u| ≤ 2 * Q * n * δ := abs_sum_mul_negLog_le hQ J hα hδ2 ha
  have hSb : |S| ≤ Q * n * δ := abs_sum_mul_le hQ J hα ha
  have hVb : |V| ≤ Q * n * δ ^ 2 := abs_sum_mul_sq_le hQ J hα ha
  have hcube : (0:ℝ) ≤ δ ^ 3 := by positivity
  rw [hprod, hT]
  by_cases hsmall : 2 * Q * n * δ ≤ 1
  · 
    have hexp : |Real.exp u - (1 + u + u ^ 2 / 2)| ≤ |u| ^ 3 :=
      abs_exp_sub_taylor_le (huK.trans hsmall)
    have hexp' : |Real.exp u - (1 + u + u ^ 2 / 2)| ≤ (2 * Q * n) ^ 3 * δ ^ 3 := by
      refine hexp.trans ?_
      calc |u| ^ 3 ≤ (2 * Q * n * δ) ^ 3 := pow_le_pow_left₀ (abs_nonneg u) huK 3
        _ = (2 * Q * n) ^ 3 * δ ^ 3 := by ring
    have huS : |u - S| ≤ 3 / 2 * (Q * n) * δ ^ 2 := by
      have h2 : |u - S| ≤ |u - (S + V / 2)| + |V| / 2 := by
        have h1 : u - S = (u - (S + V / 2)) + V / 2 := by ring
        rw [h1]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_div, abs_two]
      have h3 : 2 * Q * n * δ ^ 3 ≤ Q * n * δ ^ 2 := by
        have h := mul_nonneg (mul_nonneg hQn (sq_nonneg δ)) (by linarith : (0:ℝ) ≤ 1 - 2 * δ)
        nlinarith [h]
      linarith
    have huplusS : |u + S| ≤ 3 * (Q * n) * δ := by
      have h := abs_add_le u S
      linarith
    have hsq : |u ^ 2 - S ^ 2| ≤ 9 / 2 * (Q * n) ^ 2 * δ ^ 3 := by
      have h1 : u ^ 2 - S ^ 2 = (u - S) * (u + S) := by ring
      rw [h1, abs_mul]
      calc |u - S| * |u + S| ≤ (3 / 2 * (Q * n) * δ ^ 2) * (3 * (Q * n) * δ) :=
            mul_le_mul huS huplusS (abs_nonneg _) (by positivity)
        _ = 9 / 2 * (Q * n) ^ 2 * δ ^ 3 := by ring
    have hquad : |(1 + u + u ^ 2 / 2) - (1 + S + S ^ 2 / 2 + V / 2)|
        ≤ 2 * Q * n * δ ^ 3 + 9 / 4 * (Q * n) ^ 2 * δ ^ 3 := by
      have h1 : (1 + u + u ^ 2 / 2) - (1 + S + S ^ 2 / 2 + V / 2)
          = (u - (S + V / 2)) + (u ^ 2 - S ^ 2) / 2 := by ring
      rw [h1]
      have h2 : |(u - (S + V / 2)) + (u ^ 2 - S ^ 2) / 2|
          ≤ |u - (S + V / 2)| + |u ^ 2 - S ^ 2| / 2 := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_div, abs_two]
      linarith
    have htri : |Real.exp u - (1 + S + S ^ 2 / 2 + V / 2)|
        ≤ |Real.exp u - (1 + u + u ^ 2 / 2)|
          + |(1 + u + u ^ 2 / 2) - (1 + S + S ^ 2 / 2 + V / 2)| := by
      exact abs_sub_le _ (1 + u + u ^ 2 / 2) _
    have hrest : 0 ≤ (1 + (Real.exp (Q * n) + B) * (2 * Q * n) ^ 3) * δ ^ 3 := by positivity
    linarith [htri, hexp', hquad, hrest]
  · 
    rw [not_le] at hsmall
    have huK' : |u| ≤ 2 * (Q * n) * δ := by rw [← mul_assoc]; exact huK
    have hsmall' : 1 < 2 * (Q * n) * δ := by rw [← mul_assoc]; exact hsmall
    have hcrude := abs_exp_sub_quadratic_le hQn hδ2 huK' hSb hVb hsmall'
    have hrest : 0 ≤ (1 + 2 * Q * n + (2 * Q * n) ^ 3 + 9 / 4 * (Q * n) ^ 2) * δ ^ 3 := by
      positivity
    rw [hB]
    linarith [hcrude, hrest]

lemma sum_re_mul (J : Finset ι) (q : ι → ℝ) (w : ι → ℂ) (z : ℂ) :
    ∑ j ∈ J, q j * (z * w j).re = (z * ∑ j ∈ J, (q j : ℂ) * w j).re := by
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show z * ((q j : ℂ) * w j) = (q j : ℂ) * (z * w j) by ring]
  simp [Complex.mul_re]

lemma sum_mul_localW (J : Finset ι) (q : ι → ℝ) (w : ι → ℂ) (z : ℂ) :
    ∑ j ∈ J, q j * localW (w j) z
      = localW (∑ j ∈ J, (q j : ℂ) * w j) z
        + (‖∑ j ∈ J, (q j : ℂ) * w j‖ ^ 2 - ∑ j ∈ J, q j * ‖w j‖ ^ 2) := by
  simp only [localW]
  have h : ∑ j ∈ J, q j * (2 * (z * w j).re - ‖w j‖ ^ 2)
      = 2 * (∑ j ∈ J, q j * (z * w j).re) - ∑ j ∈ J, q j * ‖w j‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h, sum_re_mul]
  ring

theorem integral_taylorPoly_localW (J : Finset ι) (q : ι → ℝ) (w : ι → ℂ) :
    (∫ z, taylorPoly J q (fun j => localW (w j) z) ∂steinhausLaw)
      = 1 + ‖∑ j ∈ J, (q j : ℂ) * w j‖ ^ 2
        + (∑ j ∈ J, q j * ‖w j‖ ^ 2) ^ 2 / 2 + (∑ j ∈ J, q j * ‖w j‖ ^ 4) / 2 := by
  set Ω : ℂ := ∑ j ∈ J, (q j : ℂ) * w j with hΩ
  set P : ℝ := ∑ j ∈ J, q j * ‖w j‖ ^ 2 with hP
  set c : ℝ := ‖Ω‖ ^ 2 - P with hc
  
  have hS : ∀ z, ∑ j ∈ J, q j * localW (w j) z = localW Ω z + c := fun z => sum_mul_localW J q w z
  have hV : ∀ z, ∑ j ∈ J, q j * (localW (w j) z) ^ 2
      = ∑ j ∈ J, q j * (localW (w j) z) ^ 2 := fun _ => rfl
  have hpt : ∀ z, taylorPoly J q (fun j => localW (w j) z)
      = 1 + (localW Ω z + c) + (localW Ω z + c) ^ 2 / 2
        + (∑ j ∈ J, q j * (localW (w j) z) ^ 2) / 2 := by
    intro z
    rw [taylorPoly, hS z]
  simp_rw [hpt]
  
  have hI1 : Integrable (fun z : ℂ => 1 + (localW Ω z + c)) steinhausLaw :=
    (integrable_const _).add ((integrable_localW Ω).add (integrable_const _))
  have hI2 : Integrable (fun z : ℂ => (localW Ω z + c) ^ 2 / 2) steinhausLaw := by
    have h : ∀ z : ℂ, (localW Ω z + c) ^ 2 / 2
        = (localW Ω z ^ 2 + 2 * c * localW Ω z + c ^ 2) / 2 := fun z => by ring
    simp_rw [h]
    exact ((((integrable_localW_sq Ω).add ((integrable_localW Ω).const_mul (2 * c))).add
      (integrable_const _)).div_const 2)
  have hI3 : Integrable
      (fun z : ℂ => (∑ j ∈ J, q j * (localW (w j) z) ^ 2) / 2) steinhausLaw :=
    (integrable_finsetSum _ fun j _ => (integrable_localW_sq (w j)).const_mul (q j)).div_const 2
  have hI12 : Integrable
      (fun z : ℂ => 1 + (localW Ω z + c) + (localW Ω z + c) ^ 2 / 2) steinhausLaw := hI1.add hI2
  rw [integral_add hI12 hI3, integral_add hI1 hI2]
  
  have e1 : (∫ z, (1 + (localW Ω z + c)) ∂steinhausLaw) = 1 + (-‖Ω‖ ^ 2 + c) := by
    have hA : Integrable (fun z : ℂ => localW Ω z + c) steinhausLaw :=
      (integrable_localW Ω).add (integrable_const _)
    rw [integral_add (integrable_const _) hA,
      integral_add (integrable_localW Ω) (integrable_const _), integral_localW, integral_const,
      integral_const]
    simp
  have e2 : (∫ z, (localW Ω z + c) ^ 2 / 2 ∂steinhausLaw)
      = ((2 * ‖Ω‖ ^ 2 + ‖Ω‖ ^ 4) + 2 * c * (-‖Ω‖ ^ 2) + c ^ 2) / 2 := by
    have h : ∀ z : ℂ, (localW Ω z + c) ^ 2 / 2
        = (localW Ω z ^ 2 + 2 * c * localW Ω z + c ^ 2) / 2 := fun z => by ring
    simp_rw [h]
    have hB : Integrable (fun z : ℂ => localW Ω z ^ 2 + 2 * c * localW Ω z) steinhausLaw :=
      (integrable_localW_sq Ω).add ((integrable_localW Ω).const_mul (2 * c))
    rw [integral_div, integral_add hB (integrable_const _),
      integral_add (integrable_localW_sq Ω) ((integrable_localW Ω).const_mul (2 * c)),
      integral_const_mul, integral_localW_sq, integral_localW, integral_const]
    simp
  have e3 : (∫ z, (∑ j ∈ J, q j * (localW (w j) z) ^ 2) / 2 ∂steinhausLaw)
      = (∑ j ∈ J, q j * (2 * ‖w j‖ ^ 2 + ‖w j‖ ^ 4)) / 2 := by
    rw [integral_div, integral_finsetSum _ fun j _ => (integrable_localW_sq (w j)).const_mul (q j)]
    simp_rw [integral_const_mul, integral_localW_sq]
  rw [e1, e2, e3, hc]
  have hsplit : ∑ j ∈ J, q j * (2 * ‖w j‖ ^ 2 + ‖w j‖ ^ 4)
      = 2 * P + ∑ j ∈ J, q j * ‖w j‖ ^ 4 := by
    rw [hP, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  ring

lemma integrable_taylorPoly_localW (J : Finset ι) (q : ι → ℝ) (w : ι → ℂ) :
    Integrable (fun z => taylorPoly J q (fun j => localW (w j) z)) steinhausLaw := by
  set Ω : ℂ := ∑ j ∈ J, (q j : ℂ) * w j with hΩ
  set c : ℝ := ‖Ω‖ ^ 2 - ∑ j ∈ J, q j * ‖w j‖ ^ 2 with hc
  have hpt : ∀ z, taylorPoly J q (fun j => localW (w j) z)
      = 1 + (localW Ω z + c) + (localW Ω z + c) ^ 2 / 2
        + (∑ j ∈ J, q j * (localW (w j) z) ^ 2) / 2 := by
    intro z
    rw [taylorPoly, sum_mul_localW J q w z]
  simp_rw [hpt]
  have hI1 : Integrable (fun z : ℂ => 1 + (localW Ω z + c)) steinhausLaw :=
    (integrable_const _).add ((integrable_localW Ω).add (integrable_const _))
  have hI2 : Integrable (fun z : ℂ => (localW Ω z + c) ^ 2 / 2) steinhausLaw := by
    have h : ∀ z : ℂ, (localW Ω z + c) ^ 2 / 2
        = (localW Ω z ^ 2 + 2 * c * localW Ω z + c ^ 2) / 2 := fun z => by ring
    simp_rw [h]
    exact ((((integrable_localW_sq Ω).add ((integrable_localW Ω).const_mul (2 * c))).add
      (integrable_const _)).div_const 2)
  have hI3 : Integrable
      (fun z : ℂ => (∑ j ∈ J, q j * (localW (w j) z) ^ 2) / 2) steinhausLaw :=
    (integrable_finsetSum _ fun j _ => (integrable_localW_sq (w j)).const_mul (q j)).div_const 2
  have hI12 : Integrable
      (fun z : ℂ => 1 + (localW Ω z + c) + (localW Ω z + c) ^ 2 / 2) steinhausLaw := hI1.add hI2
  exact hI12.add hI3

theorem exists_local_expansion_prod_steinhausLaw {Q : ℝ} (hQ : 0 ≤ Q) (J : Finset ι) :
    ∃ C > 0, ∀ (q : ι → ℝ) (w : ι → ℂ) (δ : ℝ), (∀ j ∈ J, q j ∈ Set.Icc 0 Q) →
      0 ≤ δ → δ ≤ 1 / 5 → (∀ j ∈ J, ‖w j‖ ≤ δ) →
      |(∫ z, ∏ j ∈ J, ‖(1 - z * w j)⁻¹‖ ^ (2 * q j) ∂steinhausLaw)
        - (1 + ‖∑ j ∈ J, (q j : ℂ) * w j‖ ^ 2)| ≤ C * δ ^ 3 := by
  obtain ⟨C₀, hC₀, htaylor⟩ := exists_taylor_bound_prod hQ J
  set n : ℝ := (J.card : ℝ) with hn
  have hn0 : 0 ≤ n := by positivity
  refine ⟨11 * C₀ + (Q * n) ^ 2 / 10 + Q * n / 10, by positivity, ?_⟩
  intro q w δ hq hδ0 hδ5 hw
  have hqQ : ∀ j ∈ J, |q j| ≤ Q := fun j hj => by
    rw [abs_of_nonneg (hq j hj).1]; exact (hq j hj).2
  have hw1 : ∀ j ∈ J, ‖w j‖ < 1 := fun j hj => lt_of_le_of_lt (hw j hj) (by linarith)
  set δ' : ℝ := 11 * δ / 5 with hδ'
  have hδ'0 : 0 ≤ δ' := by rw [hδ']; positivity
  have hδ'2 : δ' ≤ 1 / 2 := by rw [hδ']; linarith
  
  have hae : ∀ᵐ z ∂steinhausLaw,
      |(∏ j ∈ J, ‖(1 - z * w j)⁻¹‖ ^ (2 * q j))
        - taylorPoly J q (fun j => localW (w j) z)| ≤ C₀ * δ' ^ 3 := by
    filter_upwards [norm_eq_one_steinhausLaw] with z hz
    have heq : (∏ j ∈ J, ‖(1 - z * w j)⁻¹‖ ^ (2 * q j))
        = ∏ j ∈ J, (1 - localW (w j) z) ^ (-q j) :=
      Finset.prod_congr rfl fun j hj => norm_inv_one_sub_rpow_eq (q j) hz (hw1 j hj)
    have hWb : ∀ j ∈ J, |localW (w j) z| ≤ δ' := by
      intro j hj
      have hre : |(z * w j).re| ≤ ‖w j‖ :=
        (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hz, one_mul])
      have h2 : |localW (w j) z| ≤ 2 * ‖w j‖ + ‖w j‖ ^ 2 := by
        rw [localW]
        have := abs_add_le (2 * (z * w j).re) (-‖w j‖ ^ 2)
        rw [abs_mul, abs_neg, abs_two, abs_pow, abs_of_nonneg (norm_nonneg (w j))] at this
        simpa [sub_eq_add_neg] using this.trans (by linarith)
      have hwj := hw j hj
      have hsq : ‖w j‖ ^ 2 ≤ δ / 5 := by nlinarith [norm_nonneg (w j)]
      rw [hδ']; linarith
    rw [heq]
    exact htaylor q (fun j => localW (w j) z) δ' hqQ hδ'0 hδ'2 hWb
  
  have hTint := integrable_taylorPoly_localW J q w
  have hmeas : AEStronglyMeasurable
      (fun z => ∏ j ∈ J, ‖(1 - z * w j)⁻¹‖ ^ (2 * q j)) steinhausLaw := by
    refine Finset.aestronglyMeasurable_fun_prod _ fun j hj => ?_
    have h2q : (0:ℝ) ≤ 2 * q j := by linarith [(hq j hj).1]
    exact aestronglyMeasurable_localIntegrand (hw1 j hj) (2 * q j)
  have hdiff : Integrable
      (fun z => (∏ j ∈ J, ‖(1 - z * w j)⁻¹‖ ^ (2 * q j))
        - taylorPoly J q (fun j => localW (w j) z)) steinhausLaw :=
    integrable_of_norm_le_steinhausLaw (hmeas.sub hTint.1) (C₀ * δ' ^ 3) <| by
      filter_upwards [hae] with z hz
      rwa [Real.norm_eq_abs]
  have hPint : Integrable (fun z => ∏ j ∈ J, ‖(1 - z * w j)⁻¹‖ ^ (2 * q j)) steinhausLaw := by
    have h := hdiff.add hTint
    simpa only [Pi.add_def, sub_add_cancel] using h
  
  have h1 : |(∫ z, ∏ j ∈ J, ‖(1 - z * w j)⁻¹‖ ^ (2 * q j) ∂steinhausLaw)
      - ∫ z, taylorPoly J q (fun j => localW (w j) z) ∂steinhausLaw| ≤ C₀ * δ' ^ 3 := by
    rw [← integral_sub hPint hTint]
    have key := norm_integral_le_of_norm_le_const (μ := steinhausLaw) (C := C₀ * δ' ^ 3)
      (f := fun z => (∏ j ∈ J, ‖(1 - z * w j)⁻¹‖ ^ (2 * q j))
        - taylorPoly J q (fun j => localW (w j) z))
      (by filter_upwards [hae] with z hz; rwa [Real.norm_eq_abs])
    rw [Real.norm_eq_abs] at key
    simpa using key
  have hP : |∑ j ∈ J, q j * ‖w j‖ ^ 2| ≤ Q * n * δ ^ 2 := by
    have hterm : ∀ j ∈ J, |q j * ‖w j‖ ^ 2| ≤ Q * δ ^ 2 := by
      intro j hj
      rw [abs_mul, abs_pow, abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul (hqQ j hj) (pow_le_pow_left₀ (norm_nonneg _) (hw j hj) 2)
        (by positivity) hQ
    calc |∑ j ∈ J, q j * ‖w j‖ ^ 2| ≤ ∑ j ∈ J, |q j * ‖w j‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ J, Q * δ ^ 2 := Finset.sum_le_sum hterm
      _ = Q * n * δ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hR : |∑ j ∈ J, q j * ‖w j‖ ^ 4| ≤ Q * n * δ ^ 4 := by
    have hterm : ∀ j ∈ J, |q j * ‖w j‖ ^ 4| ≤ Q * δ ^ 4 := by
      intro j hj
      rw [abs_mul, abs_pow, abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul (hqQ j hj) (pow_le_pow_left₀ (norm_nonneg _) (hw j hj) 4)
        (by positivity) hQ
    calc |∑ j ∈ J, q j * ‖w j‖ ^ 4| ≤ ∑ j ∈ J, |q j * ‖w j‖ ^ 4| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ J, Q * δ ^ 4 := Finset.sum_le_sum hterm
      _ = Q * n * δ ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have h2 : |(∫ z, taylorPoly J q (fun j => localW (w j) z) ∂steinhausLaw)
      - (1 + ‖∑ j ∈ J, (q j : ℂ) * w j‖ ^ 2)|
      ≤ ((Q * n) ^ 2 / 10 + Q * n / 10) * δ ^ 3 := by
    rw [integral_taylorPoly_localW]
    have hrw : 1 + ‖∑ j ∈ J, (q j : ℂ) * w j‖ ^ 2 + (∑ j ∈ J, q j * ‖w j‖ ^ 2) ^ 2 / 2
        + (∑ j ∈ J, q j * ‖w j‖ ^ 4) / 2 - (1 + ‖∑ j ∈ J, (q j : ℂ) * w j‖ ^ 2)
        = (∑ j ∈ J, q j * ‖w j‖ ^ 2) ^ 2 / 2 + (∑ j ∈ J, q j * ‖w j‖ ^ 4) / 2 := by ring
    rw [hrw]
    have hPsq : (∑ j ∈ J, q j * ‖w j‖ ^ 2) ^ 2 ≤ (Q * n) ^ 2 * δ ^ 4 := by
      rw [← sq_abs]
      calc |∑ j ∈ J, q j * ‖w j‖ ^ 2| ^ 2 ≤ (Q * n * δ ^ 2) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hP 2
        _ = (Q * n) ^ 2 * δ ^ 4 := by ring
    have hδ4 : δ ^ 4 ≤ δ ^ 3 / 5 := by nlinarith [pow_nonneg hδ0 3]
    have hRle : ∑ j ∈ J, q j * ‖w j‖ ^ 4 ≤ Q * n * δ ^ 4 := (le_abs_self _).trans hR
    have hRge : -(Q * n * δ ^ 4) ≤ ∑ j ∈ J, q j * ‖w j‖ ^ 4 := neg_le_of_abs_le hR
    have hQn : 0 ≤ Q * n := mul_nonneg hQ hn0
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (∑ j ∈ J, q j * ‖w j‖ ^ 2), pow_nonneg hδ0 3]
  
  have htri : |(∫ z, ∏ j ∈ J, ‖(1 - z * w j)⁻¹‖ ^ (2 * q j) ∂steinhausLaw)
      - (1 + ‖∑ j ∈ J, (q j : ℂ) * w j‖ ^ 2)|
      ≤ |(∫ z, ∏ j ∈ J, ‖(1 - z * w j)⁻¹‖ ^ (2 * q j) ∂steinhausLaw)
          - ∫ z, taylorPoly J q (fun j => localW (w j) z) ∂steinhausLaw|
        + |(∫ z, taylorPoly J q (fun j => localW (w j) z) ∂steinhausLaw)
          - (1 + ‖∑ j ∈ J, (q j : ℂ) * w j‖ ^ 2)| := by
    exact abs_sub_le _ (∫ z, taylorPoly J q (fun j => localW (w j) z) ∂steinhausLaw) _
  have hδ'cube : C₀ * δ' ^ 3 ≤ 11 * C₀ * δ ^ 3 := by
    rw [hδ']
    nlinarith [pow_nonneg hδ0 3, hC₀.le]
  linarith [htri, h1, h2, hδ'cube]

end RMF
end HarperUnit36

/- Source: RMF.EulerProduct.RademacherPrimeSum -/
section HarperUnit37
open Finset MeasureTheory

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

lemma norm_rpow_two_mul (v : ℂ) (q : ℝ) : ‖v‖ ^ (2 * q) = (‖v‖ ^ 2) ^ q := by
  rw [Real.rpow_mul (norm_nonneg v), ← Real.rpow_natCast ‖v‖ 2]
  norm_num

theorem integral_norm_one_add_mul_rpow_rademacherLaw (q : ℝ) (w : ℂ) :
    (∫ z, ‖1 + z * w‖ ^ (2 * q) ∂rademacherLaw)
      = ((1 + 2 * w.re + ‖w‖ ^ 2) ^ q + (1 - 2 * w.re + ‖w‖ ^ 2) ^ q) / 2 := by
  rw [integral_rademacherLaw_eq]
  have h1 : ‖1 + (1 : ℂ) * w‖ ^ (2 * q) = (1 + 2 * w.re + ‖w‖ ^ 2) ^ q := by
    rw [norm_rpow_two_mul, norm_one_add_mul_sq_eq (by simp)]
    simp
  have h2 : ‖1 + (-1 : ℂ) * w‖ ^ (2 * q) = (1 - 2 * w.re + ‖w‖ ^ 2) ^ q := by
    rw [norm_rpow_two_mul, norm_one_add_mul_sq_eq (by simp)]
    congr 1
    simp [Complex.neg_re]
    ring
  rw [h1, h2, smul_eq_mul]
  ring

theorem integral_prod_norm_one_add_mul_rpow_rademacherLaw {ι : Type*} (A : Finset ι)
    (q : ι → ℝ) (w : ι → ℂ) :
    (∫ z, ∏ a ∈ A, ‖1 + z * w a‖ ^ (2 * q a) ∂rademacherLaw)
      = ((∏ a ∈ A, (1 + 2 * (w a).re + ‖w a‖ ^ 2) ^ q a)
          + ∏ a ∈ A, (1 - 2 * (w a).re + ‖w a‖ ^ 2) ^ q a) / 2 := by
  rw [integral_rademacherLaw_eq]
  have hP : (∏ a ∈ A, ‖1 + (1 : ℂ) * w a‖ ^ (2 * q a))
      = ∏ a ∈ A, (1 + 2 * (w a).re + ‖w a‖ ^ 2) ^ q a := by
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [norm_rpow_two_mul, norm_one_add_mul_sq_eq (by simp)]
    simp
  have hM : (∏ a ∈ A, ‖1 + (-1 : ℂ) * w a‖ ^ (2 * q a))
      = ∏ a ∈ A, (1 - 2 * (w a).re + ‖w a‖ ^ 2) ^ q a := by
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [norm_rpow_two_mul, norm_one_add_mul_sq_eq (by simp)]
    congr 1
    simp [Complex.neg_re]
    ring
  rw [hP, hM, smul_eq_mul]
  ring

theorem exists_local_expansion_rademacherLaw {Q : ℝ} (hQ : 0 ≤ Q) :
    ∃ C > 0, ∀ q ∈ Set.Icc (-Q) Q, ∀ w : ℂ, ‖w‖ ≤ 1 / 5 →
      |(∫ z, ‖1 + z * w‖ ^ (2 * q) ∂rademacherLaw)
        - (1 + q * ‖w‖ ^ 2 + 2 * q * (q - 1) * w.re ^ 2)| ≤ C * ‖w‖ ^ 3 := by
  obtain ⟨C₀, hC₀, htaylor⟩ := exists_taylor_bound_one_sub_rpow hQ
  refine ⟨11 * C₀ + Q * (Q + 1) / 10, by positivity, ?_⟩
  rintro q ⟨hq0, hqQ⟩ w hw
  have ht0 : (0:ℝ) ≤ ‖w‖ := norm_nonneg w
  have hre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have hsq : ‖w‖ ^ 2 ≤ ‖w‖ / 5 := by nlinarith
  have hcube : (0:ℝ) ≤ ‖w‖ ^ 3 := by positivity
  
  set aP : ℝ := -(2 * w.re + ‖w‖ ^ 2) with haP
  set aM : ℝ := 2 * w.re - ‖w‖ ^ 2 with haM
  have hb : ∀ a : ℝ, |a| ≤ 2 * ‖w‖ + ‖w‖ ^ 2 → |a| ≤ 1 / 2 := by
    intro a h
    nlinarith
  have habP : |aP| ≤ 2 * ‖w‖ + ‖w‖ ^ 2 := by
    rw [haP, abs_neg]
    have := abs_add_le (2 * w.re) (‖w‖ ^ 2)
    rw [abs_mul, abs_two, abs_pow, abs_of_nonneg ht0] at this
    linarith
  have habM : |aM| ≤ 2 * ‖w‖ + ‖w‖ ^ 2 := by
    rw [haM, sub_eq_add_neg]
    have := abs_add_le (2 * w.re) (-(‖w‖ ^ 2))
    rw [abs_mul, abs_two, abs_neg, abs_pow, abs_of_nonneg ht0] at this
    linarith
  have hαmem : (-q) ∈ Set.Icc (-Q) Q := ⟨by linarith, by linarith⟩
  have eP := htaylor (-q) hαmem aP (hb _ habP)
  have eM := htaylor (-q) hαmem aM (hb _ habM)
  
  have hclosed : (∫ z, ‖1 + z * w‖ ^ (2 * q) ∂rademacherLaw)
      = ((1 - aP) ^ (-(-q)) + (1 - aM) ^ (-(-q))) / 2 := by
    rw [integral_norm_one_add_mul_rpow_rademacherLaw, haP, haM, neg_neg,
      show (1 : ℝ) - -(2 * w.re + ‖w‖ ^ 2) = 1 + 2 * w.re + ‖w‖ ^ 2 by ring,
      show (1 : ℝ) - (2 * w.re - ‖w‖ ^ 2) = 1 - 2 * w.re + ‖w‖ ^ 2 by ring]
  
  have hpoly : ((1 + -q * aP + -q * (-q + 1) / 2 * aP ^ 2)
      + (1 + -q * aM + -q * (-q + 1) / 2 * aM ^ 2)) / 2
      = 1 + q * ‖w‖ ^ 2 + 2 * q * (q - 1) * w.re ^ 2 + q * (q - 1) * ‖w‖ ^ 4 / 2 := by
    rw [haP, haM]; ring
  have hquart : |q * (q - 1) * ‖w‖ ^ 4 / 2| ≤ Q * (Q + 1) / 10 * ‖w‖ ^ 3 := by
    have h1 : |q * (q - 1)| ≤ Q * (Q + 1) := by
      rw [abs_mul]
      have h2 : |q - 1| ≤ Q + 1 := by rw [abs_le]; constructor <;> linarith
      exact mul_le_mul (abs_le.2 ⟨hq0, hqQ⟩) h2 (abs_nonneg _) hQ
    have h3 : ‖w‖ ^ 4 ≤ ‖w‖ ^ 3 / 5 := by nlinarith
    rw [abs_div, abs_two, abs_mul, abs_pow, abs_of_nonneg ht0]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    nlinarith [abs_nonneg (q * (q - 1)), pow_nonneg ht0 4, pow_nonneg ht0 3]
  
  have hcube' : (2 * ‖w‖ + ‖w‖ ^ 2) ^ 3 ≤ 11 * ‖w‖ ^ 3 := by
    have h : 2 * ‖w‖ + ‖w‖ ^ 2 ≤ 11 * ‖w‖ / 5 := by linarith
    calc (2 * ‖w‖ + ‖w‖ ^ 2) ^ 3 ≤ (11 * ‖w‖ / 5) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h 3
      _ ≤ 11 * ‖w‖ ^ 3 := by nlinarith [pow_nonneg ht0 3]
  have herr : ∀ a : ℝ, |a| ≤ 2 * ‖w‖ + ‖w‖ ^ 2 → C₀ * |a| ^ 3 ≤ 11 * C₀ * ‖w‖ ^ 3 := by
    intro a h
    have h1 : |a| ^ 3 ≤ (2 * ‖w‖ + ‖w‖ ^ 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg a) h 3
    nlinarith [hC₀.le]
  rw [hclosed]
  have hsplit : ((1 - aP) ^ (-(-q)) + (1 - aM) ^ (-(-q))) / 2
      - (1 + q * ‖w‖ ^ 2 + 2 * q * (q - 1) * w.re ^ 2)
      = (((1 - aP) ^ (-(-q)) - (1 + -q * aP + -q * (-q + 1) / 2 * aP ^ 2))
        + ((1 - aM) ^ (-(-q)) - (1 + -q * aM + -q * (-q + 1) / 2 * aM ^ 2))) / 2
        + q * (q - 1) * ‖w‖ ^ 4 / 2 := by
    linarith [hpoly]
  rw [hsplit]
  have htri : |(((1 - aP) ^ (-(-q)) - (1 + -q * aP + -q * (-q + 1) / 2 * aP ^ 2))
        + ((1 - aM) ^ (-(-q)) - (1 + -q * aM + -q * (-q + 1) / 2 * aM ^ 2))) / 2
        + q * (q - 1) * ‖w‖ ^ 4 / 2|
      ≤ (|(1 - aP) ^ (-(-q)) - (1 + -q * aP + -q * (-q + 1) / 2 * aP ^ 2)|
          + |(1 - aM) ^ (-(-q)) - (1 + -q * aM + -q * (-q + 1) / 2 * aM ^ 2)|) / 2
        + |q * (q - 1) * ‖w‖ ^ 4 / 2| := by
    refine (abs_add_le _ _).trans ?_
    gcongr
    rw [abs_div, abs_two]
    gcongr
    exact abs_add_le _ _
  refine htri.trans ?_
  have hP := (eP.trans (herr aP habP))
  have hM := (eM.trans (herr aM habM))
  linarith [hquart]

lemma localMoment_rademacher_bounds {w : ℂ} (hw : ‖w‖ < 1) (r : ℝ) :
    (1 - ‖w‖) ^ |r| ≤ (∫ z, ‖1 + z * w‖ ^ r ∂rademacherLaw)
      ∧ (∫ z, ‖1 + z * w‖ ^ r ∂rademacherLaw) ≤ ((1 - ‖w‖)⁻¹) ^ |r| := by
  have h0 : (0 : ℝ) < 1 - ‖w‖ := by linarith
  have ht0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg w
  have hinv : ∀ x y : ℝ, 0 < x → (x⁻¹) ^ y = x ^ (-y) := fun x y hx => by
    rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
  have key : ∀ v : ℂ, ‖v‖ = 1 →
      (1 - ‖w‖) ^ |r| ≤ ‖1 + v * w‖ ^ r ∧ ‖1 + v * w‖ ^ r ≤ ((1 - ‖w‖)⁻¹) ^ |r| := by
    intro v hv
    have hvw : ‖v * w‖ = ‖w‖ := by rw [norm_mul, hv, one_mul]
    have hlow : 1 - ‖w‖ ≤ ‖1 + v * w‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (-(v * w))
      rw [norm_one, norm_neg, hvw, sub_neg_eq_add] at h
      exact h
    have hpos : (0 : ℝ) < ‖1 + v * w‖ := lt_of_lt_of_le h0 hlow
    have hhigh : ‖1 + v * w‖ ≤ (1 - ‖w‖)⁻¹ := by
      have h := norm_add_le (1 : ℂ) (v * w)
      rw [norm_one, hvw] at h
      refine h.trans ?_
      have hmul : (1 + ‖w‖) * (1 - ‖w‖) ≤ 1 := by nlinarith
      calc (1 : ℝ) + ‖w‖ = (1 + ‖w‖) * (1 - ‖w‖) / (1 - ‖w‖) := by field_simp
        _ ≤ 1 / (1 - ‖w‖) := by gcongr
        _ = (1 - ‖w‖)⁻¹ := one_div _
    rcases le_or_gt 0 r with hr | hr
    · rw [abs_of_nonneg hr]
      exact ⟨Real.rpow_le_rpow h0.le hlow hr, Real.rpow_le_rpow hpos.le hhigh hr⟩
    · rw [abs_of_neg hr]
      refine ⟨?_, ?_⟩
      · calc (1 - ‖w‖) ^ (-r) = ((1 - ‖w‖)⁻¹) ^ r := (hinv _ _ h0).symm
          _ ≤ ‖1 + v * w‖ ^ r := Real.rpow_le_rpow_of_nonpos hpos hhigh hr.le
      · calc ‖1 + v * w‖ ^ r ≤ (1 - ‖w‖) ^ r := Real.rpow_le_rpow_of_nonpos h0 hlow hr.le
          _ = ((1 - ‖w‖)⁻¹) ^ (-r) := by rw [hinv _ _ h0, neg_neg]
  obtain ⟨l1, u1⟩ := key 1 (by simp)
  obtain ⟨l2, u2⟩ := key (-1) (by simp)
  rw [integral_rademacherLaw_eq, smul_eq_mul]
  constructor <;> linarith

lemma abs_log_localMoment_rademacher_le {w : ℂ} {θ : ℝ} (hθ : θ < 1) (hw : ‖w‖ ≤ θ)
    {q Q : ℝ} (hq0 : -Q ≤ q) (hqQ : q ≤ Q) :
    |Real.log (∫ z, ‖1 + z * w‖ ^ (2 * q) ∂rademacherLaw)|
      ≤ 2 * Q * Real.log ((1 - θ)⁻¹) := by
  have ht0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg w
  have ht : ‖w‖ < 1 := hw.trans_lt hθ
  obtain ⟨hlow, hhigh⟩ := localMoment_rademacher_bounds ht (2 * q)
  exact abs_log_le_of_rpow_bounds (abs_nonneg _)
    (abs_le.2 ⟨by linarith, by linarith⟩) ht0 hw hθ hlow hhigh

theorem exists_local_log_bound_rademacherLaw {Q θ : ℝ} (hQ : 0 ≤ Q) (hθ0 : 0 ≤ θ)
    (hθ : θ < 1) :
    ∃ C > 0, ∀ q ∈ Set.Icc (-Q) Q, ∀ w : ℂ, ‖w‖ ≤ θ →
      |Real.log (∫ z, ‖1 + z * w‖ ^ (2 * q) ∂rademacherLaw)
        - (q * ‖w‖ ^ 2 + 2 * q * (q - 1) * w.re ^ 2)| ≤ C * ‖w‖ ^ 3 := by
  obtain ⟨C₀, hC₀, hexp⟩ := exists_local_expansion_rademacherLaw hQ
  have hL0 : 0 ≤ Real.log ((1 - θ)⁻¹) :=
    Real.log_nonneg (one_le_inv_iff₀.mpr ⟨by linarith, by linarith⟩)
  obtain ⟨C, hC, hbound⟩ := exists_abs_log_sub_poly_le (M₀ := 2 * Q * Real.log ((1 - θ)⁻¹))
    hC₀.le (by positivity : (0 : ℝ) ≤ Q * (2 * Q + 3)) (by positivity)
  refine ⟨C, hC, ?_⟩
  rintro q ⟨hq0, hqQ⟩ w hw
  have ht0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg w
  have hresq : w.re ^ 2 ≤ ‖w‖ ^ 2 := by
    nlinarith [Complex.abs_re_le_norm w, abs_nonneg w.re, sq_abs w.re]
  
  have hfine : ‖w‖ ≤ 1 / 5 →
      |(∫ z, ‖1 + z * w‖ ^ (2 * q) ∂rademacherLaw)
        - (1 + (q * ‖w‖ ^ 2 + 2 * q * (q - 1) * w.re ^ 2))| ≤ C₀ * ‖w‖ ^ 3 := fun h => by
    rw [show (1 : ℝ) + (q * ‖w‖ ^ 2 + 2 * q * (q - 1) * w.re ^ 2)
      = 1 + q * ‖w‖ ^ 2 + 2 * q * (q - 1) * w.re ^ 2 by ring]
    exact hexp q ⟨hq0, hqQ⟩ w h
  
  have hpoly : |q * ‖w‖ ^ 2 + 2 * q * (q - 1) * w.re ^ 2| ≤ Q * (2 * Q + 3) * ‖w‖ ^ 2 := by
    have hqabs : |q| ≤ Q := abs_le.2 ⟨hq0, hqQ⟩
    have h1 : |q * ‖w‖ ^ 2| ≤ Q * ‖w‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖w‖)]
      exact mul_le_mul_of_nonneg_right hqabs (sq_nonneg _)
    have hq1 : |q - 1| ≤ Q + 1 := by rw [abs_le]; constructor <;> linarith
    have hcoef : 2 * |q| * |q - 1| ≤ 2 * Q * (Q + 1) := by
      nlinarith [abs_nonneg (q - 1), abs_nonneg q]
    have h2 : |2 * q * (q - 1) * w.re ^ 2| ≤ 2 * Q * (Q + 1) * ‖w‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg w.re), abs_mul, abs_mul, abs_two]
      exact mul_le_mul hcoef hresq (sq_nonneg _) (by positivity)
    calc |q * ‖w‖ ^ 2 + 2 * q * (q - 1) * w.re ^ 2|
        ≤ |q * ‖w‖ ^ 2| + |2 * q * (q - 1) * w.re ^ 2| := abs_add_le _ _
      _ ≤ Q * ‖w‖ ^ 2 + 2 * Q * (Q + 1) * ‖w‖ ^ 2 := by linarith
      _ = Q * (2 * Q + 3) * ‖w‖ ^ 2 := by ring
  exact hbound _ _ _ ht0 (by linarith) hfine hpoly
    (abs_log_localMoment_rademacher_le hθ hw hq0 hqQ)

lemma local_poly_eq {p : ℕ} (hp : p.Prime) (q : ℝ) (s : ℂ) :
    q * ‖(p : ℂ) ^ (-s)‖ ^ 2 + 2 * q * (q - 1) * (((p : ℂ) ^ (-s)).re) ^ 2
      = (p : ℝ) ^ (-2 * s.re)
        * (q ^ 2 + q * (q - 1) * Real.cos (2 * (s.im * Real.log p))) := by
  have hre := re_natCast_cpow_neg hp.pos s
  have hcos : Real.cos (s.im * Real.log p) ^ 2
      = 1 / 2 + Real.cos (2 * (s.im * Real.log p)) / 2 := Real.cos_sq _
  have hsq : ((p : ℝ) ^ (-s.re)) ^ 2 = (p : ℝ) ^ (-2 * s.re) := by
    rw [rpow_neg_pow (by positivity : (0 : ℝ) ≤ (p : ℝ))]; norm_num
  rw [norm_prime_cpow_neg_sq hp, hre, mul_pow, hsq, hcos]
  ring

theorem exists_prime_sum_bound_rademacherLaw {Q σ₀ : ℝ} (hQ : 0 ≤ Q) (hσ₀ : 1 / 3 < σ₀) :
    ∃ C > 0, ∀ q ∈ Set.Icc (-Q) Q, ∀ s : ℂ, σ₀ ≤ s.re → ∀ y : ℕ,
      |Real.log (∏ p ∈ Nat.primesBelow y,
          ∫ z, ‖1 + z * (p : ℂ) ^ (-s)‖ ^ (2 * q) ∂rademacherLaw)
        - ∑ p ∈ Nat.primesBelow y, ((p : ℝ) ^ (-2 * s.re)
            * (q ^ 2 + q * (q - 1) * Real.cos (2 * (s.im * Real.log p))))| ≤ C := by
  have hθ0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-σ₀) := Real.rpow_nonneg (by norm_num) _
  have hθ : (2 : ℝ) ^ (-σ₀) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨C₁, hC₁, hlocal⟩ := exists_local_log_bound_rademacherLaw hQ hθ0 hθ
  have hT0 : (0 : ℝ) ≤ ∑' n : ℕ, (n : ℝ) ^ (-3 * σ₀) :=
    tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  refine ⟨C₁ * ∑' n : ℕ, (n : ℝ) ^ (-3 * σ₀) + C₁, by positivity, ?_⟩
  rintro q ⟨hq0, hqQ⟩ s hs y
  
  have hsum : ∑ p ∈ Nat.primesBelow y,
        (q * ‖(p : ℂ) ^ (-s)‖ ^ 2 + 2 * q * (q - 1) * (((p : ℂ) ^ (-s)).re) ^ 2)
      = ∑ p ∈ Nat.primesBelow y, ((p : ℝ) ^ (-2 * s.re)
          * (q ^ 2 + q * (q - 1) * Real.cos (2 * (s.im * Real.log p)))) :=
    Finset.sum_congr rfl fun p hp => local_poly_eq (Nat.prime_of_mem_primesBelow hp) q s
  rw [← hsum]
  have hbounds : ∀ w : ℂ, ‖w‖ ≤ (2 : ℝ) ^ (-σ₀) →
      0 < ∫ z, ‖1 + z * w‖ ^ (2 * q) ∂rademacherLaw := fun w hw => by
    have hb := (localMoment_rademacher_bounds (hw.trans_lt hθ) (2 * q)).1
    have hpp : (0 : ℝ) < (1 - ‖w‖) ^ |2 * q| :=
      Real.rpow_pos_of_pos (by linarith [hw.trans_lt hθ]) _
    linarith
  have key := abs_log_prod_prime_sub_sum_le hσ₀ hC₁.le
    (I := fun w => ∫ z, ‖1 + z * w‖ ^ (2 * q) ∂rademacherLaw)
    (P := fun w => q * ‖w‖ ^ 2 + 2 * q * (q - 1) * w.re ^ 2)
    hbounds (fun w hw => hlocal q ⟨hq0, hqQ⟩ w hw) hs y
  nlinarith [hC₁.le]

end RMF
end HarperUnit37
