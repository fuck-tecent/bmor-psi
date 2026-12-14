import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart002
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart006
import Mathlib.Probability.Distributions.Gaussian.Basic

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.Probability.ProbabilityLemma1 -/
section HarperUnit38
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace RMF

lemma budget_of_le {X Y K₁ K₂ L D s : ℝ} (hL : 1 ≤ L) (hD : 0 < D)
    (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hX : X ≤ K₁ * L ^ 4) (hY : Y ≤ K₂ * L ^ 4)
    (hs : L ^ 10 / D ≤ s) :
    X * Y / s ≤ K₁ * K₂ * D / L ^ 2 := by
  have hL0 : (0 : ℝ) < L := by linarith
  have hL4 : (0 : ℝ) < L ^ 4 := by positivity
  have hK₁ : (0 : ℝ) ≤ K₁ := nonneg_of_mul_nonneg_left (hX0.trans hX) hL4
  have hK₂ : (0 : ℝ) ≤ K₂ := nonneg_of_mul_nonneg_left (hY0.trans hY) hL4
  have hspos : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hs
  have hDs : L ^ 10 ≤ D * s := by
    rw [div_le_iff₀ hD] at hs; linarith
  have hprod : X * Y ≤ K₁ * K₂ * L ^ 8 :=
    (mul_le_mul hX hY hY0 (mul_nonneg hK₁ hL4.le)).trans_eq (by ring)
  rw [div_le_div_iff₀ hspos (by positivity)]
  have h1 : X * Y * L ^ 2 ≤ K₁ * K₂ * L ^ 10 := by
    linarith [mul_le_mul_of_nonneg_right hprod (pow_pos hL0 2).le]
  have h3 : K₁ * K₂ * L ^ 10 ≤ K₁ * K₂ * D * s := by
    linarith [mul_le_mul_of_nonneg_left hDs (mul_nonneg hK₁ hK₂)]
  linarith

lemma middle_term_le {A₁ Y s Λ D K₁ K₂ : ℝ} {m n : ℕ} (hΛ : 1 ≤ Λ) (hD : 0 < D)
    (hA0 : 0 ≤ A₁) (hY0 : 0 ≤ Y) (hA : A₁ ≤ K₁ * Λ ^ 4) (hY : Y ≤ K₂ * Λ ^ 4)
    (hs : Λ ^ 10 / D ≤ s) (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : (n : ℝ) ≤ 2 * (m : ℝ)) :
    A₁ / √((m : ℝ)) * (Y / s) ≤ √2 * (K₁ * K₂ * D) / (Λ ^ 2 * √((n : ℝ))) := by
  have hΛ0 : (0 : ℝ) < Λ := by linarith
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsm : (0 : ℝ) < √((m : ℝ)) := Real.sqrt_pos.2 hmR
  have hsn : (0 : ℝ) < √((n : ℝ)) := Real.sqrt_pos.2 hnR
  have hspos : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hs
  have hbud := budget_of_le hΛ hD hA0 hY0 hA hY hs
  have hprodnn : (0 : ℝ) ≤ A₁ * Y / s := by positivity
  have hKnn : (0 : ℝ) ≤ K₁ * K₂ * D := by
    simpa using (le_div_iff₀ (by positivity : (0 : ℝ) < Λ ^ 2)).1 (hprodnn.trans hbud)
  have hsq : √((n : ℝ)) ≤ √2 * √((m : ℝ)) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hmn
  calc A₁ / √((m : ℝ)) * (Y / s) = (A₁ * Y / s) / √((m : ℝ)) := by ring
    _ ≤ (K₁ * K₂ * D / Λ ^ 2) / √((m : ℝ)) := by gcongr
    _ = (K₁ * K₂ * D) / (Λ ^ 2 * √((m : ℝ))) := by ring
    _ ≤ √2 * (K₁ * K₂ * D) / (Λ ^ 2 * √((n : ℝ))) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [mul_le_mul_of_nonneg_left hsq (mul_nonneg hKnn (pow_pos hΛ0 2).le)]

lemma tail_term_le {ρ A₂ Λ Kρ B : ℝ} {n : ℕ} (hΛ : 1 ≤ Λ) (hn : 1 ≤ n)
    (hρ0 : 0 ≤ ρ) (hA0 : 0 ≤ A₂) (hρ : ρ ≤ Kρ / Λ ^ 3) (hA : A₂ ≤ B * Λ) :
    ρ * (A₂ / √((n : ℝ))) ≤ Kρ * B / (Λ ^ 2 * √((n : ℝ))) := by
  have hΛ0 : (0 : ℝ) < Λ := by linarith
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsn : (0 : ℝ) < √((n : ℝ)) := Real.sqrt_pos.2 hnR
  have hKρ : (0 : ℝ) ≤ Kρ := by
    simpa using (le_div_iff₀ (by positivity : (0 : ℝ) < Λ ^ 3)).1 (hρ0.trans hρ)
  have hB : (0 : ℝ) ≤ B := nonneg_of_mul_nonneg_left (hA0.trans hA) hΛ0
  calc ρ * (A₂ / √((n : ℝ)))
      ≤ (Kρ / Λ ^ 3) * (B * Λ / √((n : ℝ))) := by
        refine mul_le_mul hρ (by gcongr) (by positivity) (by positivity)
    _ = Kρ * B / (Λ ^ 2 * √((n : ℝ))) := by field_simp

lemma abs_sub_le_relative {P P' ε δ : ℝ} (hδ : 0 < δ) (hδP : δ ≤ P') (h : |P - P'| ≤ ε) :
    |P - P'| ≤ (ε / δ) * P' := by
  have hε0 : (0 : ℝ) ≤ ε := le_trans (abs_nonneg _) h
  calc |P - P'| ≤ ε := h
    _ = (ε / δ) * δ := by field_simp
    _ ≤ (ε / δ) * P' := mul_le_mul_of_nonneg_left hδP (div_nonneg hε0 hδ.le)

lemma abs_sub_telescope {f e : ℕ → ℝ} {k : ℕ} (h : ∀ i < k, |f i - f (i + 1)| ≤ e i) :
    |f 0 - f k| ≤ ∑ i ∈ Finset.range k, e i := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hk := h k (Nat.lt_succ_self k)
      have hprev := ih fun i hi => h i (hi.trans (Nat.lt_succ_self k))
      rw [Finset.sum_range_succ]
      calc |f 0 - f (k + 1)| = |(f 0 - f k) + (f k - f (k + 1))| := by congr 1; ring
        _ ≤ |f 0 - f k| + |f k - f (k + 1)| := abs_add_le _ _
        _ ≤ (∑ i ∈ Finset.range k, e i) + e k := add_le_add hprev hk

lemma sum_inv_sq_iterLog_succ_le {k : ℕ} {x : ℝ} (h : IterLogGood k x) :
    ∑ i ∈ Finset.range k, 1 / iterLog (i + 1) x ^ 2
      ≤ (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹ / iterLog k x ^ 2 := by
  refine le_trans ?_ (sum_inv_sq_iterLog_le h)
  rw [Finset.sum_range_succ' (fun i => 1 / iterLog i x ^ 2) k]
  have h0 : (0 : ℝ) ≤ 1 / iterLog 0 x ^ 2 := by positivity
  linarith

lemma abs_sub_telescope_iterLog {f : ℕ → ℝ} {C R x : ℝ} {k : ℕ}
    (hC : 0 ≤ C) (hR : 0 < R) (hgood : IterLogGood k x)
    (h : ∀ i < k, |f i - f (i + 1)| ≤ C / (R * iterLog (i + 1) x ^ 2)) :
    |f 0 - f k| ≤ C * (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹ / (R * iterLog k x ^ 2) := by
  have htk : 1 ≤ iterLog k x := hgood.one_le le_rfl
  have htk0 : iterLog k x ≠ 0 := by intro hc; rw [hc] at htk; linarith
  refine le_trans (abs_sub_telescope h) ?_
  have hrw : ∀ i ∈ Finset.range k,
      C / (R * iterLog (i + 1) x ^ 2) = (C / R) * (1 / iterLog (i + 1) x ^ 2) := by
    intro i _
    ring
  rw [Finset.sum_congr rfl hrw, ← Finset.mul_sum]
  calc (C / R) * ∑ i ∈ Finset.range k, 1 / iterLog (i + 1) x ^ 2
      ≤ (C / R) * ((1 - (Real.exp 1 ^ 2)⁻¹)⁻¹ / iterLog k x ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_iterLog_succ_le hgood) (div_nonneg hC hR.le)
    _ = C * (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹ / (R * iterLog k x ^ 2) := by ring

variable {Ω : Type*} [MeasurableSpace Ω] {G : ℕ → Ω → ℝ} {v : ℕ → ℝ≥0} {μ : Measure Ω}

variable [IsProbabilityMeasure μ]

theorem IsGaussianWalk.measure_stat_inter_block {α : Type*} [MeasurableSpace α]
    (h : IsGaussianWalk G v μ) (N n : ℕ) {T : (ℕ → ℝ) → α} (hT : Measurable T)
    {A : Set α} (hA : MeasurableSet A) {E : α → Set (ℕ → ℝ)}
    (hE : MeasurableSet {p : α × (ℕ → ℝ) | p.2 ∈ E p.1}) :
    μ ({ω | T (prefixSums N fun i => G i ω) ∈ A} ∩
        {ω | (blockSums N n fun i => G i ω) ∈ E (T (prefixSums N fun i => G i ω))})
      = ∫⁻ t in A, μ {ω | (blockSums N n fun i => G i ω) ∈ E t}
          ∂(μ.map fun ω => T (prefixSums N fun i => G i ω)) := by
  classical
  have hmP : Measurable fun ω => prefixSums N fun i => G i ω :=
    (measurable_prefixSums N).comp (measurable_pi_lambda fun i => h.measurable (i : ℕ))
  have hmT : Measurable fun ω => T (prefixSums N fun i => G i ω) := hT.comp hmP
  have hmB : Measurable fun ω => blockSums N n fun i => G i ω :=
    (measurable_blockSums N n).comp (measurable_pi_lambda fun i => h.measurable (i : ℕ))
  have hind : IndepFun (fun ω => T (prefixSums N fun i => G i ω))
      (fun ω => blockSums N n fun i => G i ω) μ :=
    (h.indepFun_prefixSums_blockSums N n).comp hT measurable_id
  set S : Set (α × (ℕ → ℝ)) := {p | p.1 ∈ A} ∩ {p | p.2 ∈ E p.1} with hSdef
  have hS : MeasurableSet S := (hA.preimage measurable_fst).inter hE
  have hset : {ω | T (prefixSums N fun i => G i ω) ∈ A} ∩
      {ω | (blockSums N n fun i => G i ω) ∈ E (T (prefixSums N fun i => G i ω))}
      = (fun ω => (T (prefixSums N fun i => G i ω), blockSums N n fun i => G i ω)) ⁻¹' S := rfl
  rw [hset, ← Measure.map_apply (hmT.prodMk hmB) hS,
    hind.map_prod_eq_prod_map_map hmT.aemeasurable hmB.aemeasurable, Measure.prod_apply hS]
  have hslice : ∀ t : α,
      (μ.map fun ω => blockSums N n fun i => G i ω) (Prod.mk t ⁻¹' S)
        = A.indicator (fun t => μ {ω | (blockSums N n fun i => G i ω) ∈ E t}) t := by
    intro t
    by_cases ht : t ∈ A
    · have hEt : MeasurableSet (E t) := hE.preimage measurable_prodMk_left
      have hpre : Prod.mk t ⁻¹' S = E t := by
        ext y
        simp only [hSdef, Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq, ht, true_and]
      rw [hpre, Set.indicator_of_mem ht, Measure.map_apply hmB hEt]
      rfl
    · have hpre : Prod.mk t ⁻¹' S = ∅ := by
        ext y
        simp only [hSdef, Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq, ht,
          false_and, Set.mem_empty_iff_false]
      rw [hpre, Set.indicator_of_notMem ht, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator hA (fun t => μ {ω | (blockSums N n fun i => G i ω) ∈ E t})]

theorem IsGaussianWalk.measure_prefix_inter_block (h : IsGaussianWalk G v μ) (N n : ℕ)
    {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) {E : (ℕ → ℝ) → Set (ℕ → ℝ)}
    (hE : MeasurableSet {p : (ℕ → ℝ) × (ℕ → ℝ) | p.2 ∈ E p.1}) :
    μ ({ω | (prefixSums N fun i => G i ω) ∈ A} ∩
        {ω | (blockSums N n fun i => G i ω) ∈ E (prefixSums N fun i => G i ω)})
      = ∫⁻ x in A, μ {ω | (blockSums N n fun i => G i ω) ∈ E x}
          ∂(μ.map fun ω => prefixSums N fun i => G i ω) :=
  h.measure_stat_inter_block N n measurable_id hA hE

theorem IsGaussianWalk.measure_endpoint_inter_block (h : IsGaussianWalk G v μ) (N n : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) {E : ℝ → Set (ℕ → ℝ)}
    (hE : MeasurableSet {p : ℝ × (ℕ → ℝ) | p.2 ∈ E p.1}) :
    μ ({ω | walk G N ω ∈ A} ∩ {ω | (blockSums N n fun i => G i ω) ∈ E (walk G N ω)})
      = ∫⁻ u in A, μ {ω | (blockSums N n fun i => G i ω) ∈ E u} ∂(μ.map (walk G N)) := by
  have hrw : (fun ω => (fun x : ℕ → ℝ => x N) (prefixSums N fun i => G i ω)) = walk G N :=
    funext fun ω => prefixSums_comp G le_rfl ω
  have key := h.measure_stat_inter_block N n (T := fun x : ℕ → ℝ => x N)
    (measurable_pi_apply N) hA hE
  rw [hrw] at key
  have hs1 : {ω | walk G N ω ∈ A} = {ω | prefixSums N (fun i => G i ω) N ∈ A} := by
    ext ω
    simp only [Set.mem_setOf_eq, prefixSums_comp G (le_refl N) ω]
  have hs2 : {ω | (blockSums N n fun i => G i ω) ∈ E (walk G N ω)}
      = {ω | (blockSums N n fun i => G i ω) ∈ E (prefixSums N (fun i => G i ω) N)} := by
    ext ω
    simp only [Set.mem_setOf_eq, prefixSums_comp G (le_refl N) ω]
  rw [hs1, hs2]
  exact key

def prefixSet (β : ℕ → ℝ) (N : ℕ) : Set (ℕ → ℝ) :=
  {x | ∀ j ≤ N, x j ≤ β j}

def suffixSet (β : ℕ → ℝ) (N n : ℕ) (x : ℕ → ℝ) : Set (ℕ → ℝ) :=
  {y | ∀ j, N < j → j ≤ n → y j ≤ β j - x N}

omit [MeasurableSpace Ω] in

lemma barrier_event_eq (G : ℕ → Ω → ℝ) (β : ℕ → ℝ) {N n : ℕ} (hNn : N ≤ n) :
    {ω | ∀ j ≤ n, walk G j ω ≤ β j}
      = {ω | (prefixSums N fun i => G i ω) ∈ prefixSet β N}
          ∩ {ω | (blockSums N n fun i => G i ω)
              ∈ suffixSet β N n (prefixSums N fun i => G i ω)} := by
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, prefixSet, suffixSet]
  constructor
  · intro hf
    refine ⟨fun j hj => ?_, fun j hNj hjn => ?_⟩
    · rw [prefixSums_comp G hj ω]
      exact hf j (hj.trans hNn)
    · rw [blockSums_comp G hNj.le hjn ω, prefixSums_comp G (le_refl N) ω]
      linarith [hf j hjn]
  · rintro ⟨hpre, hsuf⟩ j hjn
    rcases le_or_gt j N with hj | hj
    · have := hpre j hj
      rwa [prefixSums_comp G hj ω] at this
    · have := hsuf j hj hjn
      rw [blockSums_comp G hj.le hjn ω, prefixSums_comp G (le_refl N) ω] at this
      linarith

lemma prefixSet_congr {β β' : ℕ → ℝ} {N : ℕ} (hagree : ∀ j ≤ N, β j = β' j) :
    prefixSet β N = prefixSet β' N := by
  ext x
  simp only [prefixSet, Set.mem_setOf_eq]
  exact forall_congr' fun j => forall_congr' fun hj => by rw [hagree j hj]

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma suffix_subset_const {β : ℕ → ℝ} {chi u : ℝ} {N n : ℕ}
    (hβ : ∀ j, N < j → β j ≤ chi) (hu : u ≤ chi) :
    {ω | ∀ j, N < j → j ≤ n → walk G j ω - walk G N ω ≤ β j - u}
      ⊆ {ω | ∀ i ≤ n - N, walk (fun m => G (m + N)) i ω ≤ chi - u} := by
  intro ω hω i hi
  rcases Nat.eq_zero_or_pos i with hi0 | hi0
  · subst hi0
    simpa [walk] using by linarith
  · have hj : N < N + i := by omega
    have := hω (N + i) hj (by omega)
    rw [walk_shift]
    linarith [hβ (N + i) hj]

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma suffixSet_eq_shift (G : ℕ → Ω → ℝ) (β : ℕ → ℝ) {N n : ℕ} (x : ℕ → ℝ) :
    {ω | (blockSums N n fun i => G i ω) ∈ suffixSet β N n x}
      = {ω | ∀ i, 1 ≤ i → i ≤ n - N →
          walk (fun m => G (m + N)) i ω ≤ β (N + i) - x N} := by
  ext ω
  simp only [suffixSet, Set.mem_setOf_eq]
  constructor
  · intro hf i hi1 hi
    have hj : N < N + i := by omega
    have := hf (N + i) hj (by omega)
    rw [blockSums_comp G hj.le (by omega) ω] at this
    rw [walk_shift]
    linarith
  · intro hg j hNj hjn
    have hi := hg (j - N) (by omega) (by omega)
    rw [walk_shift, show N + (j - N) = j from by omega] at hi
    rw [blockSums_comp G hNj.le hjn ω]
    linarith

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma const_subset_suffix {β : ℕ → ℝ} {clo u : ℝ} {N n : ℕ}
    (hβ : ∀ j, N < j → clo ≤ β j) :
    {ω | ∀ i ≤ n - N, walk (fun m => G (m + N)) i ω ≤ clo - u}
      ⊆ {ω | ∀ j, N < j → j ≤ n → walk G j ω - walk G N ω ≤ β j - u} := by
  intro ω hω j hNj hjn
  have hi : j - N ≤ n - N := by omega
  have := hω (j - N) hi
  rw [walk_shift, show N + (j - N) = j from by omega] at this
  linarith [hβ j hNj]

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma suffixSet_const_eq (G : ℕ → Ω → ℝ) {β : ℕ → ℝ} {c : ℝ} {N n : ℕ}
    (hβ : ∀ j, N < j → β j = c) {x : ℕ → ℝ} (hx : x N ≤ c) :
    {ω | (blockSums N n fun i => G i ω) ∈ suffixSet β N n x}
      = {ω | ∀ i ≤ n - N, walk (fun m => G (m + N)) i ω ≤ c - x N} := by
  ext ω
  simp only [suffixSet, Set.mem_setOf_eq]
  constructor
  · intro hf i hi
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · subst hi0
      simpa [walk] using by linarith
    · have hj : N < N + i := by omega
      have := hf (N + i) hj (by omega)
      rw [blockSums_comp G hj.le (by omega) ω, hβ (N + i) hj] at this
      rw [walk_shift]
      linarith
  · intro hg j hNj hjn
    have hi : j - N ≤ n - N := by omega
    have := hg (j - N) hi
    rw [walk_shift, show N + (j - N) = j from by omega] at this
    rw [blockSums_comp G hNj.le hjn ω, hβ j hNj]
    linarith

lemma measurableSet_prefixSet (β : ℕ → ℝ) (N : ℕ) : MeasurableSet (prefixSet β N) := by
  have hrw : prefixSet β N = ⋂ j ∈ Set.Iic N, {x : ℕ → ℝ | x j ≤ β j} := by
    ext x
    simp only [prefixSet, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_Iic]
  rw [hrw]
  exact MeasurableSet.biInter (Set.to_countable _) fun j _ =>
    measurableSet_le (measurable_pi_apply j) measurable_const

lemma measurableSet_suffixSet (β : ℕ → ℝ) (N n : ℕ) :
    MeasurableSet {p : (ℕ → ℝ) × (ℕ → ℝ) | p.2 ∈ suffixSet β N n p.1} := by
  have hrw : {p : (ℕ → ℝ) × (ℕ → ℝ) | p.2 ∈ suffixSet β N n p.1}
      = ⋂ j ∈ Set.Ioc N n, {p : (ℕ → ℝ) × (ℕ → ℝ) | p.2 j ≤ β j - p.1 N} := by
    ext p
    simp only [suffixSet, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_Ioc]
    exact ⟨fun hf j hj => hf j hj.1 hj.2, fun hf j h1 h2 => hf j ⟨h1, h2⟩⟩
  rw [hrw]
  refine MeasurableSet.biInter (Set.to_countable _) fun j _ => ?_
  exact measurableSet_le ((measurable_pi_apply j).comp measurable_snd)
    (measurable_const.sub ((measurable_pi_apply N).comp measurable_fst))

def prefixBarrierSet (a L : ℝ) (N : ℕ) : Set (ℕ → ℝ) :=
  {x | ∀ j ≤ N, x j ≤ frozenBarrier a L j}

def suffixBarrierSet (a L : ℝ) (N n : ℕ) (x : ℕ → ℝ) : Set (ℕ → ℝ) :=
  {y | ∀ j, N < j → j ≤ n → y j ≤ frozenBarrier a L j - x N}

omit [MeasurableSpace Ω] in

lemma frozenBarrier_event_eq (G : ℕ → Ω → ℝ) (a L : ℝ) {N n : ℕ} (hNn : N ≤ n) :
    {ω | ∀ j ≤ n, walk G j ω ≤ frozenBarrier a L j}
      = {ω | (prefixSums N fun i => G i ω) ∈ prefixBarrierSet a L N}
          ∩ {ω | (blockSums N n fun i => G i ω)
              ∈ suffixBarrierSet a L N n (prefixSums N fun i => G i ω)} :=
  barrier_event_eq G (frozenBarrier a L) hNn

lemma prefixBarrierSet_congr {a L L' : ℝ} {N : ℕ} (hN : (N : ℝ) ≤ L') (hLL : L' ≤ L) :
    prefixBarrierSet a L N = prefixBarrierSet a L' N :=
  prefixSet_congr fun j hj => by
    have hjL' : (j : ℝ) ≤ L' := le_trans (by exact_mod_cast hj) hN
    rw [frozenBarrier_of_le (le_trans hjL' hLL), frozenBarrier_of_le hjL']

lemma measurableSet_suffixBarrierSet (a L : ℝ) (N n : ℕ) :
    MeasurableSet {p : (ℕ → ℝ) × (ℕ → ℝ) | p.2 ∈ suffixBarrierSet a L N n p.1} :=
  measurableSet_suffixSet (frozenBarrier a L) N n

theorem IsGaussianWalk.measure_prefixSet_inter_suffixSet_le (h : IsGaussianWalk G v μ)
    {vmin vmax : ℝ} (hv : VarBracket v vmin vmax) {β : ℕ → ℝ} {chi T : ℝ} {N n : ℕ}
    (hβ : ∀ j, N ≤ j → β j ≤ chi)
    (hnN : 1 ≤ n - N) {A : Set (ℕ → ℝ)} (hA : MeasurableSet A)
    (hAsub : A ⊆ prefixSet β N ∩ {x | -T < x N}) :
    μ ({ω | (prefixSums N fun i => G i ω) ∈ A}
        ∩ {ω | (blockSums N n fun i => G i ω)
            ∈ suffixSet β N n (prefixSums N fun i => G i ω)})
      ≤ ENNReal.ofReal (barrierConst vmin vmax (chi + T) / √((n - N : ℕ) : ℝ))
          * μ {ω | (prefixSums N fun i => G i ω) ∈ A} := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  classical
  have hmP : Measurable fun ω => prefixSums N fun i => G i ω :=
    (measurable_prefixSums N).comp (measurable_pi_lambda fun i => h.measurable (i : ℕ))
  have hpt : ∀ x ∈ A, μ {ω | (blockSums N n fun i => G i ω) ∈ suffixSet β N n x}
      ≤ ENNReal.ofReal (barrierConst vmin vmax (chi + T) / √((n - N : ℕ) : ℝ)) := by
    intro x hx
    obtain ⟨hxP, hxT⟩ := hAsub hx
    simp only [Set.mem_setOf_eq] at hxT
    have hxN : x N ≤ chi := le_trans (hxP N le_rfl) (hβ N le_rfl)
    have hc0 : (0 : ℝ) ≤ chi - x N := by linarith
    have hset : {ω | (blockSums N n fun i => G i ω) ∈ suffixSet β N n x}
        = {ω | ∀ j, N < j → j ≤ n → walk G j ω - walk G N ω ≤ β j - x N} := by
      ext ω
      simp only [suffixSet, Set.mem_setOf_eq]
      exact forall_congr' fun j => forall_congr' fun h1 => forall_congr' fun h2 => by
        rw [blockSums_comp G h1.le h2 ω]
    rw [hset]
    refine le_trans (measure_mono (suffix_subset_const (fun j hj => hβ j hj.le) hxN)) ?_
    have hbp := (h.shift N).barrierProb_le_of_comparable_mgf hc0 ⟨hvmin, fun i => hlo (i + N), fun i
      => hhi (i + N)⟩
      hnN
    have hmono : barrierConst vmin vmax (chi - x N) ≤ barrierConst vmin vmax (chi + T) :=
      barrierConst_mono hvmin (by linarith)
    have hnR : (0 : ℝ) < √((n - N : ℕ) : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hnN)
    have hCnn : (0 : ℝ) ≤ barrierConst vmin vmax (chi + T) / √((n - N : ℕ) : ℝ) :=
      div_nonneg (barrierConst_nonneg hvmin (by linarith)) hnR.le
    refine ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hCnn |>.2 ?_
    calc (μ {ω | ∀ i ≤ n - N, walk (fun m => G (m + N)) i ω ≤ chi - x N}).toReal
        = barrierProb μ (fun m => G (m + N)) (chi - x N) (n - N) := rfl
      _ ≤ barrierConst vmin vmax (chi - x N) / √((n - N : ℕ) : ℝ) := hbp
      _ ≤ barrierConst vmin vmax (chi + T) / √((n - N : ℕ) : ℝ) := by gcongr
  have hpre : {ω | (prefixSums N fun i => G i ω) ∈ A}
      = (fun ω => prefixSums N fun i => G i ω) ⁻¹' A := rfl
  rw [h.measure_prefix_inter_block N n hA (measurableSet_suffixSet β N n), hpre,
    ← Measure.map_apply hmP hA]
  calc ∫⁻ x in A, μ {ω | (blockSums N n fun i => G i ω) ∈ suffixSet β N n x}
        ∂(μ.map fun ω => prefixSums N fun i => G i ω)
      ≤ ∫⁻ _ in A, ENNReal.ofReal
          (barrierConst vmin vmax (chi + T) / √((n - N : ℕ) : ℝ))
          ∂(μ.map fun ω => prefixSums N fun i => G i ω) := by
        refine setLIntegral_mono measurable_const ?_
        intro x hx
        exact hpt x hx
    _ = _ := by rw [setLIntegral_const]

theorem IsGaussianWalk.measure_prefix_inter_suffix_le (h : IsGaussianWalk G v μ)
    {vmin vmax : ℝ} (hv : VarBracket v vmin vmax) {a L T : ℝ} (hL : 1 ≤ L)
    {N n : ℕ} (hnN : 1 ≤ n - N) {A : Set (ℕ → ℝ)} (hA : MeasurableSet A)
    (hAsub : A ⊆ prefixBarrierSet a L N ∩ {x | -T < x N}) :
    μ ({ω | (prefixSums N fun i => G i ω) ∈ A}
        ∩ {ω | (blockSums N n fun i => G i ω)
            ∈ suffixBarrierSet a L N n (prefixSums N fun i => G i ω)})
      ≤ ENNReal.ofReal (barrierConst vmin vmax (a + 10 * Real.log L + T) / √((n - N : ℕ) : ℝ))
          * μ {ω | (prefixSums N fun i => G i ω) ∈ A} :=
  h.measure_prefixSet_inter_suffixSet_le hv
    (fun j _ => frozenBarrier_le_const hL j) hnN hA hAsub

theorem IsGaussianWalk.barrierProb_sub_le (h : IsGaussianWalk G v μ) {vmin vmax : ℝ}
    (hv : VarBracket v vmin vmax)
    (b : ℝ) {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    barrierProb μ G (b + c) n - barrierProb μ G b n
      ≤ maxWindowConst vmin vmax c / √(n : ℝ) := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  classical
  set Eb := {ω | ∀ j ≤ n, walk G j ω ≤ b} with hEb
  set Ec := {ω | ∀ j ≤ n, walk G j ω ≤ b + c} with hEc
  have hmb : MeasurableSet Eb := h.measurableSet_forall_le b n
  have hsub : Eb ⊆ Ec := fun ω hω j hj => (hω j hj).trans (by linarith)
  
  have hc1 : {ω | ∃ j ≤ n, b < walk G j ω} = Ebᶜ := by
    ext ω
    rw [Set.mem_compl_iff, hEb, Set.mem_setOf_eq, Set.mem_setOf_eq]
    push Not
    rfl
  have hc2 : {ω | ∃ j ≤ n, b + c < walk G j ω} = Ecᶜ := by
    ext ω
    rw [Set.mem_compl_iff, hEc, Set.mem_setOf_eq, Set.mem_setOf_eq]
    push Not
    rfl
  have hdiff : Ec \ Eb
      = {ω | ∃ j ≤ n, b < walk G j ω} \ {ω | ∃ j ≤ n, b + c < walk G j ω} := by
    rw [hc1, hc2, Set.sdiff_eq, Set.sdiff_eq, compl_compl]
    exact Set.inter_comm _ _
  have hmeas : μ (Ec \ Eb) = μ Ec - μ Eb :=
    measure_sdiff hsub hmb.nullMeasurableSet (by finiteness)
  have hkey : barrierProb μ G (b + c) n - barrierProb μ G b n = (μ (Ec \ Eb)).toReal := by
    rw [hmeas, barrierProb, barrierProb,
      ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _)]
  rw [hkey, hdiff]
  exact h.measure_max_mem_Ioc_le ⟨hvmin, hlo, hhi⟩ b hc hn

theorem IsGaussianWalk.explicit_le_barrierProb (h : IsGaussianWalk G v μ) {vmin vmax : ℝ}
    (hv : VarBracket v vmin vmax)
    {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) (hcn : c ≤ √((n : ℝ) * vmin)) :
    2 * c * Real.exp (-(1 : ℝ) / 2) / √(2 * π * ((n : ℝ) * vmax)) ≤ barrierProb μ G c n := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set V : ℝ := ((∑ m ∈ Finset.range n, v m : ℝ≥0) : ℝ) with hVdef
  have hVlo : (n : ℝ) * vmin ≤ V := by
    rw [hVdef]
    push_cast
    calc (n : ℝ) * vmin = ∑ _m ∈ Finset.range n, vmin := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.range n, (v m : ℝ) := Finset.sum_le_sum fun m _ => hlo m
  have hVhi : V ≤ (n : ℝ) * vmax := by
    rw [hVdef]
    push_cast
    calc ∑ m ∈ Finset.range n, (v m : ℝ) ≤ ∑ _m ∈ Finset.range n, vmax :=
          Finset.sum_le_sum fun m _ => hhi m
      _ = (n : ℝ) * vmax := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hVpos : (0 : ℝ) < V := lt_of_lt_of_le (by positivity) hVlo
  have hne : (∑ m ∈ Finset.range n, v m) ≠ 0 := by
    intro hcon
    rw [hVdef, hcon] at hVpos
    simp at hVpos
  
  have hcsq : c ^ 2 ≤ V := ((Real.le_sqrt hc (by positivity)).1 hcn).trans hVlo
  have hexp : Real.exp (-(1 : ℝ) / 2) ≤ Real.exp (-c ^ 2 / (2 * V)) := by
    refine Real.exp_le_exp.2 ?_
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hsqrt : √(2 * π * V) ≤ √(2 * π * ((n : ℝ) * vmax)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hVhi (by positivity))
  have hsqpos : (0 : ℝ) < √(2 * π * V) := Real.sqrt_pos.2 (by positivity)
  refine le_trans ?_ (h.le_barrierProb hne hc)
  rw [← hVdef]
  gcongr

theorem IsGaussianWalk.explicit_le_barrierProb_exp (h : IsGaussianWalk G v μ)
    {vmin vmax : ℝ} (hv : VarBracket v vmin vmax) {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    2 * c * Real.exp (-c ^ 2 / (2 * ((n : ℝ) * vmin))) / √(2 * π * ((n : ℝ) * vmax))
      ≤ barrierProb μ G c n := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set V : ℝ := ((∑ m ∈ Finset.range n, v m : ℝ≥0) : ℝ) with hVdef
  have hVlo : (n : ℝ) * vmin ≤ V := by
    rw [hVdef]
    push_cast
    calc (n : ℝ) * vmin = ∑ _m ∈ Finset.range n, vmin := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.range n, (v m : ℝ) := Finset.sum_le_sum fun m _ => hlo m
  have hVhi : V ≤ (n : ℝ) * vmax := by
    rw [hVdef]
    push_cast
    calc ∑ m ∈ Finset.range n, (v m : ℝ) ≤ ∑ _m ∈ Finset.range n, vmax :=
          Finset.sum_le_sum fun m _ => hhi m
      _ = (n : ℝ) * vmax := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hnv : (0 : ℝ) < (n : ℝ) * vmin := by positivity
  have hVpos : (0 : ℝ) < V := lt_of_lt_of_le hnv hVlo
  have hne : (∑ m ∈ Finset.range n, v m) ≠ 0 := by
    intro hcon
    rw [hVdef, hcon] at hVpos
    simp at hVpos
  have hexp : Real.exp (-c ^ 2 / (2 * ((n : ℝ) * vmin))) ≤ Real.exp (-c ^ 2 / (2 * V)) := by
    refine Real.exp_le_exp.2 ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg c, hVlo, hnv]
  have hsqrt : √(2 * π * V) ≤ √(2 * π * ((n : ℝ) * vmax)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hVhi (by positivity))
  have hsqpos : (0 : ℝ) < √(2 * π * V) := Real.sqrt_pos.2 (by positivity)
  refine le_trans ?_ (h.le_barrierProb hne hc)
  rw [← hVdef]
  gcongr

theorem IsGaussianWalk.explicit_le_barrierProb_posPart (h : IsGaussianWalk G v μ)
    {vmin vmax : ℝ} (hv : VarBracket v vmin vmax) (c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    2 * max c 0 * Real.exp (-(max c 0) ^ 2 / (2 * ((n : ℝ) * vmin)))
        / √(2 * π * ((n : ℝ) * vmax))
      ≤ barrierProb μ G c n := by
  rcases le_or_gt 0 c with hc | hc
  · rw [max_eq_left hc]
    exact h.explicit_le_barrierProb_exp hv hc hn
  · rw [max_eq_right hc.le]
    simp only [mul_zero, zero_mul, zero_div]
    exact ENNReal.toReal_nonneg

noncomputable def ballotLower (vmin vmax : ℝ) (n : ℕ) (c : ℝ) : ℝ :=
  2 * max c 0 * Real.exp (-(max c 0) ^ 2 / (2 * ((n : ℝ) * vmin)))
    / √(2 * π * ((n : ℝ) * vmax))

noncomputable def ballotLinear (vmin vmax : ℝ) (n : ℕ) (c : ℝ) : ℝ :=
  2 * max c 0 * (1 - (max c 0) ^ 2 / (2 * ((n : ℝ) * vmin)))
    / √(2 * π * ((n : ℝ) * vmax))

lemma ballotLinear_le_ballotLower {vmin vmax : ℝ} (hvmin : 0 < vmin) {n : ℕ} (hn : 1 ≤ n)
    (c : ℝ) : ballotLinear vmin vmax n c ≤ ballotLower vmin vmax n c := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnv : (0 : ℝ) < (n : ℝ) * vmin := by positivity
  have hc0 : (0 : ℝ) ≤ max c 0 := le_max_right _ _
  rw [ballotLinear, ballotLower]
  have hlin : 1 - (max c 0) ^ 2 / (2 * ((n : ℝ) * vmin))
      ≤ Real.exp (-(max c 0) ^ 2 / (2 * ((n : ℝ) * vmin))) := by
    have hx := Real.add_one_le_exp (-((max c 0) ^ 2 / (2 * ((n : ℝ) * vmin))))
    have hrw : -(max c 0) ^ 2 / (2 * ((n : ℝ) * vmin))
        = -((max c 0) ^ 2 / (2 * ((n : ℝ) * vmin))) := by ring
    rw [hrw]
    linarith
  gcongr

lemma ofReal_integral_le_lintegral_ofReal {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : Integrable f ν) :
    ENNReal.ofReal (∫ x, f x ∂ν) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν := by
  have hpos : Integrable (fun x => max (f x) 0) ν := hf.pos_part
  have hle : (∫ x, f x ∂ν) ≤ ∫ x, max (f x) 0 ∂ν :=
    integral_mono hf hpos fun x => le_max_left _ _
  refine le_trans (ENNReal.ofReal_le_ofReal hle) ?_
  rw [ofReal_integral_eq_lintegral_ofReal hpos (Filter.Eventually.of_forall
    fun x => le_max_right _ _)]
  refine le_of_eq (lintegral_congr fun x => ?_)
  rcases le_or_gt 0 (f x) with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h.le, ENNReal.ofReal_eq_zero.2 h.le, ENNReal.ofReal_zero]

theorem IsGaussianWalk.barrierProb_sub_le_relative (h : IsGaussianWalk G v μ) {vmin vmax : ℝ}
    (hv : VarBracket v vmin vmax)
    {b c T : ℝ} (hT : 0 < T) (hTb : T ≤ b) (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n)
    (hTn : T ≤ √((n : ℝ) * vmin)) :
    |barrierProb μ G (b + c) n - barrierProb μ G b n|
      ≤ (maxWindowConst vmin vmax c / √(n : ℝ))
          / (2 * T * Real.exp (-(1 : ℝ) / 2) / √(2 * π * ((n : ℝ) * vmax)))
        * barrierProb μ G b n := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  have hvmax : (0 : ℝ) < vmax := lt_of_lt_of_le hvmin ((hlo 0).trans (hhi 0))
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnum : (0 : ℝ) < 2 * T * Real.exp (-(1 : ℝ) / 2) := by positivity
  have hδ : (0 : ℝ) < 2 * T * Real.exp (-(1 : ℝ) / 2) / √(2 * π * ((n : ℝ) * vmax)) :=
    div_pos hnum (Real.sqrt_pos.2 (by positivity))
  have hδP : 2 * T * Real.exp (-(1 : ℝ) / 2) / √(2 * π * ((n : ℝ) * vmax))
      ≤ barrierProb μ G b n :=
    le_trans (h.explicit_le_barrierProb ⟨hvmin, hlo, hhi⟩ hT.le hn hTn)
      (barrierProb_mono (μ := μ) G hTb n)
  refine abs_sub_le_relative hδ hδP ?_
  have hmono := barrierProb_mono (μ := μ) G (by linarith : b ≤ b + c) n
  rw [abs_of_nonneg (by linarith)]
  exact h.barrierProb_sub_le ⟨hvmin, hlo, hhi⟩ b hc hn

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

noncomputable def tailRatio (vmin vmax c T : ℝ) (m : ℕ) : ℝ :=
  (maxWindowConst vmin vmax c / √(m : ℝ))
    / (2 * T * Real.exp (-(1 : ℝ) / 2) / √(2 * π * ((m : ℝ) * vmax)))

lemma tailRatio_nonneg {vmin vmax c T : ℝ} (hvmin : 0 < vmin) (hc : 0 ≤ c) (hT : 0 ≤ T) (m : ℕ) :
    0 ≤ tailRatio vmin vmax c T m := by
  have hK : (0 : ℝ) ≤ maxWindowConst vmin vmax c :=
    le_trans zero_le_one (one_le_maxWindowConst hvmin hc)
  rw [tailRatio]
  exact div_nonneg (div_nonneg hK (Real.sqrt_nonneg _)) (by positivity)

lemma tailRatio_eq {vmin vmax c T : ℝ} (hvmax : 0 < vmax) (hT : T ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    tailRatio vmin vmax c T m
      = maxWindowConst vmin vmax c * √(2 * π * vmax) / (2 * T * Real.exp (-(1 : ℝ) / 2)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsm : (0 : ℝ) < √(m : ℝ) := Real.sqrt_pos.2 hmR
  have hsplit : √(2 * π * ((m : ℝ) * vmax)) = √(2 * π * vmax) * √(m : ℝ) := by
    rw [show 2 * π * ((m : ℝ) * vmax) = (2 * π * vmax) * (m : ℝ) by ring,
      Real.sqrt_mul (by positivity)]
  have hspv : (0 : ℝ) < √(2 * π * vmax) := Real.sqrt_pos.2 (by positivity)
  have he : (0 : ℝ) < Real.exp (-(1 : ℝ) / 2) := Real.exp_pos _
  rw [tailRatio, hsplit]
  field_simp

lemma tailRatio_le {vmin vmax c T K : ℝ} (hvmax : 0 < vmax) (hT : 0 < T)
    {m : ℕ} (hm : 1 ≤ m) (hK : maxWindowConst vmin vmax c ≤ K) :
    tailRatio vmin vmax c T m
      ≤ K * √(2 * π * vmax) / (2 * T * Real.exp (-(1 : ℝ) / 2)) := by
  rw [tailRatio_eq hvmax (ne_of_gt hT) hm]
  have hden : (0 : ℝ) < 2 * T * Real.exp (-(1 : ℝ) / 2) := by positivity
  gcongr

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma suffixSet_mem_eq (G : ℕ → Ω → ℝ) (β : ℕ → ℝ) (N n : ℕ) (x : ℕ → ℝ) :
    {ω | (blockSums N n fun i => G i ω) ∈ suffixSet β N n x}
      = {ω | ∀ j, N < j → j ≤ n → walk G j ω - walk G N ω ≤ β j - x N} := by
  ext ω
  simp only [suffixSet, Set.mem_setOf_eq]
  exact forall_congr' fun j => forall_congr' fun h1 => forall_congr' fun h2 => by
    rw [blockSums_comp G h1.le h2 ω]

lemma IsGaussianWalk.suffixSet_tail_pointwise (h : IsGaussianWalk G v μ) {vmin vmax : ℝ}
    (hv : VarBracket v vmin vmax)
    {β β₀ : ℕ → ℝ} {c clo chi T : ℝ} {N n : ℕ} (hT : 0 < T) (hnN : 1 ≤ n - N)
    (hTn : T ≤ √((((n - N : ℕ)) : ℝ) * vmin))
    (hβ₀ : ∀ j, N < j → β₀ j = c) (hβlo : ∀ j, N < j → clo ≤ β j)
    (hβhi : ∀ j, N < j → β j ≤ chi) (hclo : clo ≤ c) (hchi : c ≤ chi)
    {x : ℕ → ℝ} (hfloor : T ≤ clo - x N) :
    μ {ω | (blockSums N n fun i => G i ω) ∈ suffixSet β N n x}
        ≤ ENNReal.ofReal (1 + tailRatio vmin vmax (chi - clo) T (n - N))
          * μ {ω | (blockSums N n fun i => G i ω) ∈ suffixSet β₀ N n x}
      ∧ μ {ω | (blockSums N n fun i => G i ω) ∈ suffixSet β₀ N n x}
        ≤ ENNReal.ofReal (1 + tailRatio vmin vmax (chi - clo) T (n - N))
          * μ {ω | (blockSums N n fun i => G i ω) ∈ suffixSet β N n x} := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  have hvmax : (0 : ℝ) < vmax := lt_of_lt_of_le hvmin ((hlo 0).trans (hhi 0))
  have hxclo : x N ≤ clo := by linarith
  have hw0 : (0 : ℝ) ≤ chi - clo := by linarith
  set b : ℝ := clo - x N with hb
  have hTb : T ≤ b := by simp only [hb]; linarith
  
  have hlowsub : {ω | ∀ i ≤ n - N, walk (fun m => G (m + N)) i ω ≤ b}
      ⊆ {ω | (blockSums N n fun i => G i ω) ∈ suffixSet β N n x} := by
    rw [suffixSet_mem_eq]
    exact const_subset_suffix hβlo
  have huppsub : {ω | (blockSums N n fun i => G i ω) ∈ suffixSet β N n x}
      ⊆ {ω | ∀ i ≤ n - N, walk (fun m => G (m + N)) i ω ≤ b + (chi - clo)} := by
    rw [suffixSet_mem_eq, show b + (chi - clo) = chi - x N by simp only [hb]; ring]
    exact suffix_subset_const hβhi (by linarith)
  have hzero : {ω | (blockSums N n fun i => G i ω) ∈ suffixSet β₀ N n x}
      = {ω | ∀ i ≤ n - N, walk (fun m => G (m + N)) i ω ≤ c - x N} :=
    suffixSet_const_eq G hβ₀ (by linarith)
  
  have hratio : (0 : ℝ) ≤ tailRatio vmin vmax (chi - clo) T (n - N) :=
    tailRatio_nonneg hvmin hw0 hT.le _
  have hrel := (h.shift N).barrierProb_sub_le_relative ⟨hvmin, fun i => hlo (i + N), fun i => hhi
    (i + N)⟩
    hT hTb hw0 hnN hTn
  have hmono := barrierProb_mono (μ := μ) (fun m => G (m + N))
    (by linarith : b ≤ b + (chi - clo)) (n - N)
  have hreal : barrierProb μ (fun m => G (m + N)) (b + (chi - clo)) (n - N)
      ≤ (1 + tailRatio vmin vmax (chi - clo) T (n - N))
        * barrierProb μ (fun m => G (m + N)) b (n - N) := by
    rw [abs_of_nonneg (by linarith)] at hrel
    simp only [tailRatio]
    linarith
  have hfin0 : μ {ω | ∀ i ≤ n - N, walk (fun m => G (m + N)) i ω ≤ b} ≠ ⊤ := measure_ne_top _ _
  have hfin1 : μ {ω | ∀ i ≤ n - N, walk (fun m => G (m + N)) i ω ≤ b + (chi - clo)} ≠ ⊤ :=
    measure_ne_top _ _
  have hstep : μ {ω | ∀ i ≤ n - N, walk (fun m => G (m + N)) i ω ≤ b + (chi - clo)}
      ≤ ENNReal.ofReal (1 + tailRatio vmin vmax (chi - clo) T (n - N))
        * μ {ω | ∀ i ≤ n - N, walk (fun m => G (m + N)) i ω ≤ b} := by
    rw [← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_toReal hfin0,
      ← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal hreal
  
  have hmid1 : {ω | ∀ i ≤ n - N, walk (fun m => G (m + N)) i ω ≤ b}
      ⊆ {ω | (blockSums N n fun i => G i ω) ∈ suffixSet β₀ N n x} := by
    rw [hzero]
    exact fun ω hω i hi => le_trans (hω i hi) (by simp only [hb]; linarith)
  have hmid2 : {ω | (blockSums N n fun i => G i ω) ∈ suffixSet β₀ N n x}
      ⊆ {ω | ∀ i ≤ n - N, walk (fun m => G (m + N)) i ω ≤ b + (chi - clo)} := by
    rw [hzero]
    exact fun ω hω i hi => le_trans (hω i hi) (by simp only [hb]; linarith)
  constructor
  · exact le_trans (le_trans (measure_mono huppsub) hstep)
      (mul_le_mul_right (measure_mono hmid1) _)
  · exact le_trans (le_trans (measure_mono hmid2) hstep)
      (mul_le_mul_right (measure_mono hlowsub) _)

noncomputable def barrierConstLow (vmin vmax : ℝ) : ℝ :=
  2 * Real.exp (-(1 : ℝ) / 2) * min 1 (√vmin) / √(2 * π * vmax)

lemma barrierConstLow_pos {vmin vmax : ℝ} (hvmin : 0 < vmin) (hvmax : 0 < vmax) :
    0 < barrierConstLow vmin vmax := by
  have h1 : (0 : ℝ) < min 1 (√vmin) := lt_min one_pos (Real.sqrt_pos.2 hvmin)
  have h2 : (0 : ℝ) < √(2 * π * vmax) := Real.sqrt_pos.2 (by positivity)
  rw [barrierConstLow]
  exact div_pos (mul_pos (by positivity) h1) h2

theorem IsGaussianWalk.barrierConstLow_le_barrierProb (h : IsGaussianWalk G v μ) {vmin vmax : ℝ}
    (hv : VarBracket v vmin vmax)
    {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    barrierConstLow vmin vmax * min 1 (c / √(n : ℝ)) ≤ barrierProb μ G c n := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  have hvmax : (0 : ℝ) < vmax := lt_of_lt_of_le hvmin ((hlo 0).trans (hhi 0))
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsn : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsvmin : (0 : ℝ) < √vmin := Real.sqrt_pos.2 hvmin
  have hspv : (0 : ℝ) < √(2 * π * vmax) := Real.sqrt_pos.2 (by positivity)
  have he : (0 : ℝ) < Real.exp (-(1 : ℝ) / 2) := Real.exp_pos _
  have hmv : (0 : ℝ) < min 1 (√vmin) := lt_min one_pos hsvmin
  have hsv : √((n : ℝ) * vmin) = √(n : ℝ) * √vmin := Real.sqrt_mul (by linarith) _
  have hs2 : √(2 * π * ((n : ℝ) * vmax)) = √(2 * π * vmax) * √(n : ℝ) := by
    rw [show 2 * π * ((n : ℝ) * vmax) = (2 * π * vmax) * (n : ℝ) by ring,
      Real.sqrt_mul (by positivity)]
  rcases le_or_gt c (√((n : ℝ) * vmin)) with hcase | hcase
  · refine le_trans ?_ (h.explicit_le_barrierProb ⟨hvmin, hlo, hhi⟩ hc hn hcase)
    rw [hs2, barrierConstLow]
    have hstep : 2 * Real.exp (-(1 : ℝ) / 2) * min 1 (√vmin) / √(2 * π * vmax)
        * min 1 (c / √(n : ℝ))
        ≤ 2 * Real.exp (-(1 : ℝ) / 2) * 1 / √(2 * π * vmax) * (c / √(n : ℝ)) := by
      refine mul_le_mul ?_ (min_le_right _ _) (le_min zero_le_one (by positivity)) (by positivity)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) hspv.le
    refine le_trans hstep (le_of_eq ?_)
    field_simp
  · refine le_trans ?_ (le_trans (h.explicit_le_barrierProb ⟨hvmin, hlo, hhi⟩
      (Real.sqrt_nonneg _) hn le_rfl) (barrierProb_mono (μ := μ) G hcase.le n))
    rw [hs2, hsv, barrierConstLow]
    have hstep : 2 * Real.exp (-(1 : ℝ) / 2) * min 1 (√vmin) / √(2 * π * vmax)
        * min 1 (c / √(n : ℝ))
        ≤ 2 * Real.exp (-(1 : ℝ) / 2) * √vmin / √(2 * π * vmax) * 1 := by
      refine mul_le_mul ?_ (min_le_left _ _) (le_min zero_le_one (by positivity)) (by positivity)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) hspv.le
    refine le_trans hstep (le_of_eq ?_)
    field_simp

lemma IsGaussianWalk.suffix_tail_pointwise (h : IsGaussianWalk G v μ) {vmin vmax : ℝ}
    (hv : VarBracket v vmin vmax)
    {a L M T : ℝ} (ha : 0 ≤ a) (hT : 0 < T) {N n : ℕ} (hN : 1 ≤ N) (hNM : (N : ℝ) ≤ M)
    (hMN : M ≤ (N : ℝ) + 1) (hML : M ≤ L)
    (hnN : 1 ≤ n - N) (hTn : T ≤ √((((n - N : ℕ)) : ℝ) * vmin))
    {x : ℕ → ℝ} (hxT : x N ≤ -T) :
    μ {ω | (blockSums N n fun i => G i ω) ∈ suffixBarrierSet a L N n x}
      ≤ ENNReal.ofReal
            (1 + tailRatio vmin vmax (10 * Real.log L - 10 * Real.log M) T (n - N))
        * μ {ω | (blockSums N n fun i => G i ω) ∈ suffixBarrierSet a M N n x} := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hM1 : (1 : ℝ) ≤ M := le_trans hN1 hNM
  have hL1 : (1 : ℝ) ≤ L := le_trans hM1 hML
  have hlogM : (0 : ℝ) ≤ Real.log M := Real.log_nonneg hM1
  have hlogML : Real.log M ≤ Real.log L := Real.log_le_log (by linarith) hML
  have hβ₀ : ∀ j, N < j → frozenBarrier a M j = a + 10 * Real.log M := by
    intro j hj
    have hjR : M ≤ (j : ℝ) := le_trans hMN (by exact_mod_cast hj)
    rw [frozenBarrier, min_eq_right hjR]
  have hβlo : ∀ j, N < j → a + 10 * Real.log M ≤ frozenBarrier a L j := by
    intro j hj
    have hjR : M ≤ (j : ℝ) := le_trans hMN (by exact_mod_cast hj)
    have hmin : M ≤ min (j : ℝ) L := le_min hjR hML
    have := Real.log_le_log (by linarith) hmin
    simp only [frozenBarrier]
    linarith
  have hgen := h.suffixSet_tail_pointwise ⟨hvmin, hlo, hhi⟩ hT hnN hTn hβ₀ hβlo
    (fun j _ => frozenBarrier_le_const hL1 j) (le_refl (a + 10 * Real.log M))
    (by linarith : a + 10 * Real.log M ≤ a + 10 * Real.log L)
    (x := x) (by linarith)
  rw [show a + 10 * Real.log L - (a + 10 * Real.log M)
      = 10 * Real.log L - 10 * Real.log M by ring] at hgen
  exact hgen.1

theorem IsGaussianWalk.measure_prefix_inter_suffix_tail_le (h : IsGaussianWalk G v μ)
    {vmin vmax : ℝ} (hv : VarBracket v vmin vmax)
    {a L M T : ℝ} (ha : 0 ≤ a) (hT : 0 < T) {N n : ℕ} (hN : 1 ≤ N)
    (hNM : (N : ℝ) ≤ M) (hMN : M ≤ (N : ℝ) + 1) (hML : M ≤ L)
    (hnN : 1 ≤ n - N) (hTn : T ≤ √((((n - N : ℕ)) : ℝ) * vmin))
    {A : Set (ℕ → ℝ)} (hA : MeasurableSet A)
    (hAsub : A ⊆ prefixBarrierSet a L N ∩ {x | x N ≤ -T}) :
    μ ({ω | (prefixSums N fun i => G i ω) ∈ A}
        ∩ {ω | (blockSums N n fun i => G i ω)
            ∈ suffixBarrierSet a L N n (prefixSums N fun i => G i ω)})
      ≤ ENNReal.ofReal
            (1 + tailRatio vmin vmax (10 * Real.log L - 10 * Real.log M) T (n - N))
        * μ ({ω | (prefixSums N fun i => G i ω) ∈ A}
            ∩ {ω | (blockSums N n fun i => G i ω)
                ∈ suffixBarrierSet a M N n (prefixSums N fun i => G i ω)}) := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  classical
  rw [h.measure_prefix_inter_block N n hA (measurableSet_suffixBarrierSet a L N n),
    h.measure_prefix_inter_block N n hA (measurableSet_suffixBarrierSet a M N n),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [self_mem_ae_restrict hA] with x hx
  obtain ⟨-, hxT⟩ := hAsub hx
  simp only [Set.mem_setOf_eq] at hxT
  exact h.suffix_tail_pointwise ⟨hvmin, hlo, hhi⟩ ha hT hN hNM hMN hML hnN hTn hxT

lemma measurableSet_prefixBarrierSet (a L : ℝ) (N : ℕ) :
    MeasurableSet (prefixBarrierSet a L N) :=
  measurableSet_prefixSet (frozenBarrier a L) N

theorem IsGaussianWalk.curvedBarrier_step_le (h : IsGaussianWalk G v μ) {vmin vmax : ℝ}
    (hv : VarBracket v vmin vmax)
    {a L M T : ℝ} (ha : 0 ≤ a) (hT : 0 < T) {N n : ℕ} (hN : 1 ≤ N)
    (hNM : (N : ℝ) ≤ M) (hMN : M ≤ (N : ℝ) + 1) (hML : M ≤ L)
    (hNn : N ≤ n) (hnN : 1 ≤ n - N)
    (hTn : T ≤ √((((n - N : ℕ)) : ℝ) * vmin)) :
    μ {ω | ∀ j ≤ n, walk G j ω ≤ frozenBarrier a L j}
      ≤ ENNReal.ofReal
            (barrierConst vmin vmax (a + 10 * Real.log L + T) / √((((n - N : ℕ)) : ℝ)))
          * μ {ω | (prefixSums N fun i => G i ω)
              ∈ prefixBarrierSet a L N ∩ {x | -T < x N}}
        + ENNReal.ofReal
            (1 + tailRatio vmin vmax (10 * Real.log L - 10 * Real.log M) T (n - N))
          * μ {ω | ∀ j ≤ n, walk G j ω ≤ frozenBarrier a M j} := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  classical
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL : (1 : ℝ) ≤ L := le_trans hN1 (le_trans hNM hML)
  set Pm : Set (ℕ → ℝ) := prefixBarrierSet a L N ∩ {x | -T < x N} with hPm
  set Pt : Set (ℕ → ℝ) := prefixBarrierSet a L N ∩ {x | x N ≤ -T} with hPt
  have hmP : Measurable fun ω => prefixSums N fun i => G i ω :=
    (measurable_prefixSums N).comp (measurable_pi_lambda fun i => h.measurable (i : ℕ))
  have hmB : Measurable fun ω => blockSums N n fun i => G i ω :=
    (measurable_blockSums N n).comp (measurable_pi_lambda fun i => h.measurable (i : ℕ))
  have hPmm : MeasurableSet Pm :=
    (measurableSet_prefixBarrierSet a L N).inter
      (measurableSet_lt measurable_const (measurable_pi_apply N))
  have hPtm : MeasurableSet Pt :=
    (measurableSet_prefixBarrierSet a L N).inter
      (measurableSet_le (measurable_pi_apply N) measurable_const)
  have hunion : prefixBarrierSet a L N = Pm ∪ Pt := by
    ext x
    simp only [hPm, hPt, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro hx
      rcases lt_or_ge (-T) (x N) with hlt | hge
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, hge⟩
    · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
  have hdisj : Disjoint ({ω | (prefixSums N fun i => G i ω) ∈ Pm}
        ∩ {ω | (blockSums N n fun i => G i ω)
            ∈ suffixBarrierSet a L N n (prefixSums N fun i => G i ω)})
      ({ω | (prefixSums N fun i => G i ω) ∈ Pt}
        ∩ {ω | (blockSums N n fun i => G i ω)
            ∈ suffixBarrierSet a L N n (prefixSums N fun i => G i ω)}) := by
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    have hm := h1.1
    have ht := h2.1
    simp only [hPm, hPt, Set.mem_setOf_eq, Set.mem_inter_iff] at hm ht
    linarith [hm.2, ht.2]
  have hmeasT : MeasurableSet ({ω | (prefixSums N fun i => G i ω) ∈ Pt}
      ∩ {ω | (blockSums N n fun i => G i ω)
          ∈ suffixBarrierSet a L N n (prefixSums N fun i => G i ω)}) :=
    (hmP hPtm).inter ((hmP.prodMk hmB) (measurableSet_suffixBarrierSet a L N n))
  
  have hpre : {ω | (prefixSums N fun i => G i ω) ∈ Pm ∪ Pt}
      = {ω | (prefixSums N fun i => G i ω) ∈ Pm}
        ∪ {ω | (prefixSums N fun i => G i ω) ∈ Pt} := rfl
  rw [frozenBarrier_event_eq G a L hNn, hunion, hpre, Set.union_inter_distrib_right,
    measure_union hdisj hmeasT]
  gcongr
  · exact h.measure_prefix_inter_suffix_le ⟨hvmin, hlo, hhi⟩ hL hnN hPmm (by rw [hPm])
  · refine le_trans (h.measure_prefix_inter_suffix_tail_le ⟨hvmin, hlo, hhi⟩ ha hT hN hNM hMN hML
      hnN hTn hPtm (by rw [hPt])) ?_
    gcongr
    rw [frozenBarrier_event_eq G a M hNn]
    refine Set.inter_subset_inter_left _ fun ω hω => ?_
    have hmem : (prefixSums N fun i => G i ω) ∈ prefixBarrierSet a L N := hω.1
    rwa [prefixBarrierSet_congr hNM hML] at hmem

theorem IsGaussianWalk.measure_prefix_mid_le (h : IsGaussianWalk G v μ) {a L T : ℝ}
    {N : ℕ} (hNL : (N : ℝ) ≤ L) (hV : (∑ m ∈ Finset.range N, v m) ≠ 0) :
    μ {ω | (prefixSums N fun i => G i ω) ∈ prefixBarrierSet a L N ∩ {x | -T < x N}}
      ≤ ENNReal.ofReal ((a + 10 * Real.log N + T)
          / √(2 * π * ((∑ m ∈ Finset.range N, v m : ℝ≥0) : ℝ))) := by
  have hsub : {ω | (prefixSums N fun i => G i ω) ∈ prefixBarrierSet a L N ∩ {x | -T < x N}}
      ⊆ walk G N ⁻¹' Set.Icc (-T) (-T + (a + 10 * Real.log N + T)) := by
    rintro ω ⟨h1, h2⟩
    have hpe : prefixSums N (fun i => G i ω) N = walk G N ω := prefixSums_comp G (le_refl N) ω
    simp only [Set.mem_setOf_eq] at h2
    rw [hpe] at h2
    have hup := h1 N le_rfl
    rw [frozenBarrier, min_eq_left hNL, hpe] at hup
    exact ⟨h2.le, by linarith⟩
  refine le_trans (measure_mono hsub) ?_
  rw [← Measure.map_apply (h.measurable_walk N) measurableSet_Icc, h.map_walk N]
  exact measure_Icc_gaussianReal_le_ofReal 0 hV _ _

theorem IsGaussianWalk.measure_frozenBarrier_le (h : IsGaussianWalk G v μ) {vmin vmax : ℝ}
    (hv : VarBracket v vmin vmax)
    {a L : ℝ} (hL : 1 ≤ L) (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    μ {ω | ∀ j ≤ n, walk G j ω ≤ frozenBarrier a L j}
      ≤ ENNReal.ofReal (barrierConst vmin vmax (a + 10 * Real.log L) / √(n : ℝ)) := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  have hc0 : (0 : ℝ) ≤ a + 10 * Real.log L := by
    linarith [Real.log_nonneg hL]
  have hnR : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsub : {ω | ∀ j ≤ n, walk G j ω ≤ frozenBarrier a L j}
      ⊆ {ω | ∀ j ≤ n, walk G j ω ≤ a + 10 * Real.log L} :=
    fun ω hω j hj => (hω j hj).trans (frozenBarrier_le_const hL j)
  refine le_trans (measure_mono hsub) ?_
  refine ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (div_nonneg (barrierConst_nonneg hvmin hc0) hnR.le) |>.2 ?_
  exact h.barrierProb_le_of_comparable_mgf hc0 ⟨hvmin, hlo, hhi⟩ hn

theorem IsGaussianWalk.curvedBarrierProb_step_le (h : IsGaussianWalk G v μ) {vmin vmax : ℝ}
    (hv : VarBracket v vmin vmax)
    {a L M T : ℝ} (ha : 0 ≤ a) (hT : 0 < T) {N n : ℕ} (hN : 1 ≤ N)
    (hNM : (N : ℝ) ≤ M) (hMN : M ≤ (N : ℝ) + 1) (hML : M ≤ L)
    (hNn : N ≤ n) (hnN : 1 ≤ n - N)
    (hTn : T ≤ √((((n - N : ℕ)) : ℝ) * vmin)) :
    curvedBarrierProb μ G a L n
      ≤ barrierConst vmin vmax (a + 10 * Real.log L + T) / √((((n - N : ℕ)) : ℝ))
          * (μ {ω | (prefixSums N fun i => G i ω)
              ∈ prefixBarrierSet a L N ∩ {x | -T < x N}}).toReal
        + (1 + tailRatio vmin vmax (10 * Real.log L - 10 * Real.log M) T (n - N))
          * curvedBarrierProb μ G a M n := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  have hvmax : (0 : ℝ) < vmax := lt_of_lt_of_le hvmin ((hlo 0).trans (hhi 0))
  have hm : (0 : ℝ) < (((n - N : ℕ)) : ℝ) := by exact_mod_cast hnN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hM1 : (1 : ℝ) ≤ M := le_trans hN1 hNM
  have hL : (1 : ℝ) ≤ L := le_trans hM1 hML
  have hlogL : (0 : ℝ) ≤ Real.log L := Real.log_nonneg hL
  have hlogM : (0 : ℝ) ≤ Real.log M := Real.log_nonneg hM1
  have hc0 : (0 : ℝ) ≤ 10 * Real.log L - 10 * Real.log M :=
    by linarith [Real.log_le_log (by linarith : (0 : ℝ) < M) hML]
  have hA1 : (0 : ℝ) ≤ barrierConst vmin vmax (a + 10 * Real.log L + T) / √((((n - N : ℕ)) : ℝ)) :=
    div_nonneg (barrierConst_nonneg hvmin (by linarith)) (Real.sqrt_nonneg _)
  have hratio : (0 : ℝ) ≤ tailRatio vmin vmax (10 * Real.log L - 10 * Real.log M) T (n - N) := by
    have hK : (0 : ℝ) ≤ maxWindowConst vmin vmax (10 * Real.log L - 10 * Real.log M) :=
      le_trans zero_le_one (one_le_maxWindowConst hvmin hc0)
    have hden : (0 : ℝ)
        < 2 * T * Real.exp (-(1 : ℝ) / 2) / √(2 * π * ((((n - N : ℕ)) : ℝ) * vmax)) := by
      exact div_pos (by positivity) (Real.sqrt_pos.2 (by positivity))
    exact div_nonneg (div_nonneg hK (Real.sqrt_nonneg _)) hden.le
  have hstep := h.curvedBarrier_step_le ⟨hvmin, hlo, hhi⟩ ha hT hN hNM hMN hML hNn hnN hTn
  have hfin1 : ENNReal.ofReal (barrierConst vmin vmax (a + 10 * Real.log L + T)
        / √((((n - N : ℕ)) : ℝ)))
      * μ {ω | (prefixSums N fun i => G i ω) ∈ prefixBarrierSet a L N ∩ {x | -T < x N}} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hfin2 : ENNReal.ofReal
        (1 + tailRatio vmin vmax (10 * Real.log L - 10 * Real.log M) T (n - N))
      * μ {ω | ∀ j ≤ n, walk G j ω ≤ frozenBarrier a M j} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have := ENNReal.toReal_mono (by finiteness) hstep
  rwa [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hA1, ENNReal.toReal_ofReal (by linarith)] at this

noncomputable def stepConst (vmin vmax c₀ : ℝ) : ℝ :=
  √2 * (barrierConstBound vmin vmax (1001 + c₀) * (1001 + c₀) * (√2 / √(2 * π * vmin)))
    + maxWindowConstBound vmin vmax c₀ * √(2 * π * vmax) / (2 * Real.exp (-(1 : ℝ) / 2))
        * barrierConstBound vmin vmax (1000 + c₀)

lemma stepConst_nonneg {vmin vmax c₀ : ℝ} (hvmin : 0 < vmin) (hc₀ : 0 ≤ c₀) :
    0 ≤ stepConst vmin vmax c₀ := by
  have h1 : (0 : ℝ) ≤ barrierConstBound vmin vmax (1001 + c₀) :=
    barrierConstBound_nonneg hvmin (by linarith)
  have h2 : (0 : ℝ) ≤ barrierConstBound vmin vmax (1000 + c₀) :=
    barrierConstBound_nonneg hvmin (by linarith)
  have h3 : (0 : ℝ) ≤ maxWindowConstBound vmin vmax c₀ := maxWindowConstBound_nonneg hvmin hc₀
  have hA : (0 : ℝ)
      ≤ √2 * (barrierConstBound vmin vmax (1001 + c₀) * (1001 + c₀) * (√2 / √(2 * π * vmin))) :=
    mul_nonneg (Real.sqrt_nonneg 2)
      (mul_nonneg (mul_nonneg h1 (by linarith)) (by positivity))
  have hB : (0 : ℝ) ≤ maxWindowConstBound vmin vmax c₀ * √(2 * π * vmax)
      / (2 * Real.exp (-(1 : ℝ) / 2)) * barrierConstBound vmin vmax (1000 + c₀) :=
    mul_nonneg (div_nonneg (mul_nonneg h3 (Real.sqrt_nonneg _)) (by positivity)) h2
  rw [stepConst]
  linarith

theorem IsGaussianWalk.abs_curvedBarrierProb_sub_le (h : IsGaussianWalk G v μ) {vmin vmax : ℝ}
    (hv : VarBracket v vmin vmax)
    {a Λ L M c₀ : ℝ} {N n : ℕ} (hΛ : 1 ≤ Λ) (ha : 0 ≤ a) (haΛ : a ≤ 1000 * Λ)
    (hML : M ≤ L) (hlogL : 10 * Real.log L ≤ c₀ * Λ) (hΛM : Λ ^ 20 ≤ M)
    (hNM : (N : ℝ) ≤ M) (hMN : M ≤ (N : ℝ) + 1) (hN : 1 ≤ N) (hNn : 2 * N ≤ n)
    (hTn : Λ ^ 4 ≤ √((((n - N : ℕ)) : ℝ) * vmin)) :
    |curvedBarrierProb μ G a L n - curvedBarrierProb μ G a M n|
      ≤ stepConst vmin vmax c₀ / (Λ ^ 2 * √(n : ℝ)) := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  
  have hvmax : (0 : ℝ) < vmax := lt_of_lt_of_le hvmin ((hlo 0).trans (hhi 0))
  have hΛ0 : (0 : ℝ) < Λ := by linarith
  have hΛ4 : (1 : ℝ) ≤ Λ ^ 4 := one_le_pow₀ hΛ
  have hT : (0 : ℝ) < Λ ^ 4 := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hM1 : (1 : ℝ) ≤ M := le_trans hN1 hNM
  have hL1 : (1 : ℝ) ≤ L := le_trans hM1 hML
  have hNL : (N : ℝ) ≤ L := le_trans hNM hML
  have hNn' : N ≤ n := by omega
  have hn : 1 ≤ n := by omega
  have hnN : 1 ≤ n - N := by omega
  have hmn : (n : ℝ) ≤ 2 * (((n - N : ℕ)) : ℝ) := by
    have hcast : (((n - N : ℕ)) : ℝ) = (n : ℝ) - (N : ℝ) := Nat.cast_sub hNn'
    have h2N : (2 : ℝ) * (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
    rw [hcast]; linarith
  
  have hlogN0 : (0 : ℝ) ≤ Real.log N := Real.log_nonneg hN1
  have hlogM0 : (0 : ℝ) ≤ Real.log M := Real.log_nonneg hM1
  have hlogL0 : (0 : ℝ) ≤ Real.log L := Real.log_nonneg hL1
  have hlogNM : Real.log N ≤ Real.log M := Real.log_le_log (by linarith) hNM
  have hlogML : Real.log M ≤ Real.log L := Real.log_le_log (by linarith) hML
  have hc₀ : (0 : ℝ) ≤ c₀ := nonneg_of_mul_nonneg_left (by linarith) hΛ0
  have hΛΛ4 : Λ ≤ Λ ^ 4 := le_self_pow₀ hΛ (by norm_num)
  have hargL : a + 10 * Real.log L + Λ ^ 4 ≤ (1001 + c₀) * Λ ^ 4 := by
    linarith [mul_le_mul_of_nonneg_left hΛΛ4 hc₀]
  have hargN : a + 10 * Real.log N + Λ ^ 4 ≤ (1001 + c₀) * Λ ^ 4 := by linarith
  have hargM : a + 10 * Real.log M ≤ (1000 + c₀) * Λ := by linarith
  have hwin : 10 * Real.log L - 10 * Real.log M ≤ c₀ * Λ := by linarith
  
  have hA1 : barrierConst vmin vmax (a + 10 * Real.log L + Λ ^ 4)
      ≤ barrierConstBound vmin vmax (1001 + c₀) * Λ ^ 4 := barrierConst_le_mul hvmin hΛ4 hargL
  have hA2 : barrierConst vmin vmax (a + 10 * Real.log M)
      ≤ barrierConstBound vmin vmax (1000 + c₀) * Λ := barrierConst_le_mul hvmin hΛ hargM
  have hA1nn : (0 : ℝ) ≤ barrierConst vmin vmax (a + 10 * Real.log L + Λ ^ 4) :=
    barrierConst_nonneg hvmin (by linarith)
  have hA2nn : (0 : ℝ) ≤ barrierConst vmin vmax (a + 10 * Real.log M) :=
    barrierConst_nonneg hvmin (by linarith)

  have hΛ2N : Λ ^ 20 ≤ 2 * (N : ℝ) := by linarith
  have hVcast : ((∑ m ∈ Finset.range N, v m : ℝ≥0) : ℝ) = ∑ m ∈ Finset.range N, ((v m : ℝ)) :=
    NNReal.coe_sum _ _
  have hsum : (N : ℝ) * vmin ≤ ∑ m ∈ Finset.range N, ((v m : ℝ)) := by
    calc (N : ℝ) * vmin = ∑ _m ∈ Finset.range N, vmin := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.range N, ((v m : ℝ)) := Finset.sum_le_sum fun m _ => hlo m
  have hVpos : (0 : ℝ) < ((∑ m ∈ Finset.range N, v m : ℝ≥0) : ℝ) := by
    rw [hVcast]
    exact Finset.sum_pos (fun m _ => lt_of_lt_of_le hvmin (hlo m))
      (Finset.nonempty_range_iff.2 (by omega))
  have hVN : (∑ m ∈ Finset.range N, v m) ≠ 0 := by
    intro hc
    rw [hc] at hVpos
    simp at hVpos
  have hVlow : Λ ^ 20 * vmin ≤ 2 * ((∑ m ∈ Finset.range N, v m : ℝ≥0) : ℝ) := by
    rw [hVcast]
    have h1 : Λ ^ 20 * vmin ≤ (2 * (N : ℝ)) * vmin := mul_le_mul_of_nonneg_right hΛ2N hvmin.le
    have h2 : (2 * (N : ℝ)) * vmin = 2 * ((N : ℝ) * vmin) := by ring
    linarith
  have hs : Λ ^ 10 / (√2 / √(2 * π * vmin))
      ≤ √(2 * π * ((∑ m ∈ Finset.range N, v m : ℝ≥0) : ℝ)) := by
    have hs2 : √2 ≠ 0 := ne_of_gt (by positivity)
    have hpv : √(π * vmin) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
    have e1 : √((Λ ^ 10) ^ 2 * (π * vmin)) = Λ ^ 10 * √(π * vmin) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have e2 : √(2 * π * vmin) = √2 * √(π * vmin) := by
      rw [show 2 * π * vmin = 2 * (π * vmin) by ring, Real.sqrt_mul (by norm_num)]
    have hrw : Λ ^ 10 / (√2 / √(2 * π * vmin)) = √((Λ ^ 10) ^ 2 * (π * vmin)) := by
      rw [e1, e2]
      field_simp
    rw [hrw]
    refine Real.sqrt_le_sqrt ?_
    have hπ := Real.pi_pos
    linarith [mul_le_mul_of_nonneg_left hVlow hπ.le]
  
  have hmidR : (μ {ω | (prefixSums N fun i => G i ω)
        ∈ prefixBarrierSet a L N ∩ {x | -(Λ ^ 4) < x N}}).toReal
      ≤ (a + 10 * Real.log N + Λ ^ 4)
          / √(2 * π * ((∑ m ∈ Finset.range N, v m : ℝ≥0) : ℝ)) :=
    ENNReal.toReal_le_of_le_ofReal
      (div_nonneg (by linarith) (Real.sqrt_nonneg _))
      (h.measure_prefix_mid_le hNL hVN)
  
  have hQM : curvedBarrierProb μ G a M n
      ≤ barrierConst vmin vmax (a + 10 * Real.log M) / √(n : ℝ) := by
    simp only [curvedBarrierProb]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hA2nn (Real.sqrt_nonneg _))
      (h.measure_frozenBarrier_le ⟨hvmin, hlo, hhi⟩ hM1 ha hn)
  
  have hρ0 : (0 : ℝ) ≤ tailRatio vmin vmax (10 * Real.log L - 10 * Real.log M) (Λ ^ 4) (n - N) :=
    tailRatio_nonneg hvmin (by linarith) (by positivity) _
  have hρ : tailRatio vmin vmax (10 * Real.log L - 10 * Real.log M) (Λ ^ 4) (n - N)
      ≤ maxWindowConstBound vmin vmax c₀ * √(2 * π * vmax)
          / (2 * Real.exp (-(1 : ℝ) / 2)) / Λ ^ 3 := by
    refine le_trans (tailRatio_le hvmax hT hnN (maxWindowConst_le_mul hvmin hΛ hwin)) (le_of_eq ?_)
    have hE : Real.exp (-(1 : ℝ) / 2) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hΛne : Λ ≠ 0 := ne_of_gt hΛ0
    field_simp
  
  have h1 : curvedBarrierProb μ G a L n
      ≤ √2 * (barrierConstBound vmin vmax (1001 + c₀) * (1001 + c₀) * (√2 / √(2 * π * vmin)))
            / (Λ ^ 2 * √(n : ℝ))
        + (1 + tailRatio vmin vmax (10 * Real.log L - 10 * Real.log M) (Λ ^ 4) (n - N))
            * curvedBarrierProb μ G a M n := by
    refine le_trans (h.curvedBarrierProb_step_le ⟨hvmin, hlo, hhi⟩
      ha hT hN hNM hMN hML hNn' hnN hTn)
      (add_le_add ?_ le_rfl)
    refine le_trans (mul_le_mul_of_nonneg_left hmidR (by positivity)) ?_
    exact middle_term_le hΛ (by positivity) hA1nn (by linarith) hA1 hargN hs hnN hn hmn
  
  have h2 : tailRatio vmin vmax (10 * Real.log L - 10 * Real.log M) (Λ ^ 4) (n - N)
        * curvedBarrierProb μ G a M n
      ≤ maxWindowConstBound vmin vmax c₀ * √(2 * π * vmax) / (2 * Real.exp (-(1 : ℝ) / 2))
          * barrierConstBound vmin vmax (1000 + c₀) / (Λ ^ 2 * √(n : ℝ)) :=
    le_trans (mul_le_mul_of_nonneg_left hQM hρ0) (tail_term_le hΛ hn hρ0 hA2nn hρ hA2)
  
  have hmono : curvedBarrierProb μ G a M n ≤ curvedBarrierProb μ G a L n :=
    curvedBarrierProb_mono (μ := μ) (by linarith : (0 : ℝ) < M) hML n
  have hring : (1 + tailRatio vmin vmax (10 * Real.log L - 10 * Real.log M) (Λ ^ 4) (n - N))
        * curvedBarrierProb μ G a M n
      = curvedBarrierProb μ G a M n
        + tailRatio vmin vmax (10 * Real.log L - 10 * Real.log M) (Λ ^ 4) (n - N)
          * curvedBarrierProb μ G a M n := by ring
  have hsplit : stepConst vmin vmax c₀ / (Λ ^ 2 * √(n : ℝ))
      = √2 * (barrierConstBound vmin vmax (1001 + c₀) * (1001 + c₀) * (√2 / √(2 * π * vmin)))
            / (Λ ^ 2 * √(n : ℝ))
        + maxWindowConstBound vmin vmax c₀ * √(2 * π * vmax) / (2 * Real.exp (-(1 : ℝ) / 2))
            * barrierConstBound vmin vmax (1000 + c₀) / (Λ ^ 2 * √(n : ℝ)) := by
    rw [stepConst]; ring
  have hMb0 : (0 : ℝ)
      ≤ √2 * (barrierConstBound vmin vmax (1001 + c₀) * (1001 + c₀) * (√2 / √(2 * π * vmin)))
        / (Λ ^ 2 * √(n : ℝ)) :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg 2)
      (mul_nonneg (mul_nonneg (barrierConstBound_nonneg hvmin (by linarith)) (by linarith))
        (by positivity))) (by positivity)
  have hTb0 : (0 : ℝ) ≤ maxWindowConstBound vmin vmax c₀ * √(2 * π * vmax)
      / (2 * Real.exp (-(1 : ℝ) / 2)) * barrierConstBound vmin vmax (1000 + c₀)
      / (Λ ^ 2 * √(n : ℝ)) := by
    have h3 : (0 : ℝ) ≤ maxWindowConstBound vmin vmax c₀ := maxWindowConstBound_nonneg hvmin hc₀
    exact div_nonneg (mul_nonneg (div_nonneg (mul_nonneg h3 (Real.sqrt_nonneg _))
      (by positivity)) (barrierConstBound_nonneg hvmin (by linarith))) (by positivity)
  rw [abs_le, hsplit]
  exact ⟨by linarith, by linarith⟩

theorem IsGaussianWalk.abs_curvedBarrierProb_sub_iterLog (h : IsGaussianWalk G v μ)
    {vmin vmax : ℝ} (hv : VarBracket v vmin vmax) {a c₀ : ℝ} (ha : 0 ≤ a) (hc₀ : 0 ≤ c₀)
    {L : ℕ → ℝ} {N : ℕ → ℕ} {k n : ℕ}
    (hgood : IterLogGood k (n : ℝ)) (haΛ : a ≤ 1000 * iterLog k (n : ℝ))
    (hmono : ∀ i < k, L (i + 1) ≤ L i)
    (hlogL : ∀ i < k, 10 * Real.log (L i) ≤ c₀ * iterLog (i + 1) (n : ℝ))
    (hpow : ∀ i < k, iterLog (i + 1) (n : ℝ) ^ 20 ≤ L (i + 1))
    (hsplitL : ∀ i < k, ((N i : ℕ) : ℝ) ≤ L (i + 1))
    (hsplitU : ∀ i < k, L (i + 1) ≤ ((N i : ℕ) : ℝ) + 1)
    (hNone : ∀ i < k, 1 ≤ N i)
    (hhalf : ∀ i < k, 2 * N i ≤ n)
    (hfloor : ∀ i < k, iterLog (i + 1) (n : ℝ) ^ 4 ≤ √(((n - N i : ℕ) : ℝ) * vmin)) :
    |curvedBarrierProb μ G a (L 0) n - curvedBarrierProb μ G a (L k) n|
      ≤ stepConst vmin vmax c₀ * (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹
          / (√(n : ℝ) * iterLog k (n : ℝ) ^ 2) := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by simpa using hgood.one_le (Nat.zero_le k)
  have hR : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  refine abs_sub_telescope_iterLog (f := fun i => curvedBarrierProb μ G a (L i) n)
    (stepConst_nonneg hvmin hc₀) hR hgood ?_
  intro i hi
  have hΛ : (1 : ℝ) ≤ iterLog (i + 1) (n : ℝ) := hgood.one_le hi
  have haΛi : a ≤ 1000 * iterLog (i + 1) (n : ℝ) := by
    have := iterLog_le_iterLog hi hgood
    linarith
  have key := h.abs_curvedBarrierProb_sub_le ⟨hvmin, hlo, hhi⟩ hΛ ha haΛi (hmono i hi) (hlogL i hi)
    (hpow i hi) (hsplitL i hi) (hsplitU i hi) (hNone i hi) (hhalf i hi) (hfloor i hi)
  rwa [mul_comm (iterLog (i + 1) (n : ℝ) ^ 2) (√(n : ℝ))] at key

theorem IsGaussianWalk.abs_measure_forall_le_sub_iterLog (h : IsGaussianWalk G v μ)
    {vmin vmax : ℝ} (hv : VarBracket v vmin vmax) {a c₀ : ℝ} (ha : 0 ≤ a) (hc₀ : 0 ≤ c₀)
    {L : ℕ → ℝ} {N : ℕ → ℕ} {k n : ℕ}
    (hgood : IterLogGood k (n : ℝ)) (haΛ : a ≤ 1000 * iterLog k (n : ℝ))
    (hL0 : (n : ℝ) ≤ L 0)
    (hmono : ∀ i < k, L (i + 1) ≤ L i)
    (hlogL : ∀ i < k, 10 * Real.log (L i) ≤ c₀ * iterLog (i + 1) (n : ℝ))
    (hpow : ∀ i < k, iterLog (i + 1) (n : ℝ) ^ 20 ≤ L (i + 1))
    (hsplitL : ∀ i < k, ((N i : ℕ) : ℝ) ≤ L (i + 1))
    (hsplitU : ∀ i < k, L (i + 1) ≤ ((N i : ℕ) : ℝ) + 1)
    (hNone : ∀ i < k, 1 ≤ N i)
    (hhalf : ∀ i < k, 2 * N i ≤ n)
    (hfloor : ∀ i < k, iterLog (i + 1) (n : ℝ) ^ 4 ≤ √(((n - N i : ℕ) : ℝ) * vmin)) :
    |(μ {ω | ∀ j ≤ n, walk G j ω ≤ a + 10 * Real.log j}).toReal
        - curvedBarrierProb μ G a (L k) n|
      ≤ stepConst vmin vmax c₀ * (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹
          / (√(n : ℝ) * iterLog k (n : ℝ) ^ 2) := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  rw [← curvedBarrierProb_of_le (μ := μ) (G := G) (a := a) hL0]
  exact h.abs_curvedBarrierProb_sub_iterLog ⟨hvmin, hlo, hhi⟩ ha hc₀ hgood haΛ hmono hlogL hpow
    hsplitL hsplitU hNone hhalf hfloor

theorem IsGaussianWalk.abs_measure_forall_le_sub_iterLog_pow (h : IsGaussianWalk G v μ)
    {vmin vmax : ℝ} (hv : VarBracket v vmin vmax) {a : ℝ} (ha : 0 ≤ a) {k n : ℕ}
    (hgood : IterLogGood k (n : ℝ)) (haΛ : a ≤ 1000 * iterLog k (n : ℝ))
    (hbig : 2 * Real.log n ^ 20 ≤ (n : ℝ))
    (hbig2 : 2 * Real.log n ^ 8 ≤ (n : ℝ) * vmin) :
    |(μ {ω | ∀ j ≤ n, walk G j ω ≤ a + 10 * Real.log j}).toReal
        - curvedBarrierProb μ G a (iterLog k (n : ℝ) ^ 20) n|
      ≤ stepConst vmin vmax 200 * (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹
          / (√(n : ℝ) * iterLog k (n : ℝ) ^ 2) := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by simpa using hgood.one_le (Nat.zero_le k)
  
  have hle1 : ∀ i, i < k → iterLog (i + 1) (n : ℝ) ≤ Real.log n := by
    intro i hi
    have h2 := iterLog_le_iterLog (Nat.succ_le_succ (Nat.zero_le i)) (hgood.mono hi)
    rwa [iterLog_one] at h2
  have hpos : ∀ i, i < k → (0 : ℝ) < iterLog (i + 1) (n : ℝ) := fun i hi => hgood.pos hi
  have hpow8 : ∀ i, i < k → ∀ m : ℕ, iterLog (i + 1) (n : ℝ) ^ m ≤ Real.log n ^ m :=
    fun i hi m => pow_le_pow_left₀ (hpos i hi).le (hle1 i hi) m
  
  have hhalfAll : ∀ i < k, 2 * ⌊iterLog (i + 1) (n : ℝ) ^ 20⌋₊ ≤ n := by
    intro i hi
    have hfl : ((⌊iterLog (i + 1) (n : ℝ) ^ 20⌋₊ : ℕ) : ℝ) ≤ iterLog (i + 1) (n : ℝ) ^ 20 :=
      Nat.floor_le (by positivity)
    have hR : (2 : ℝ) * ((⌊iterLog (i + 1) (n : ℝ) ^ 20⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) := by
      linarith [hpow8 i hi 20]
    exact_mod_cast hR
  refine h.abs_measure_forall_le_sub_iterLog (L := fun i => iterLog i (n : ℝ) ^ 20)
    (N := fun i => ⌊iterLog (i + 1) (n : ℝ) ^ 20⌋₊) ⟨hvmin, hlo, hhi⟩ ha (by norm_num) hgood haΛ
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hhalfAll ?_
  · 
    simpa using le_self_pow₀ hn1 (by norm_num)
  · 
    intro i hi
    exact pow_le_pow_left₀ (hpos i hi).le (iterLog_le_iterLog (Nat.le_succ i) (hgood.mono hi)) 20
  · 
    intro i hi
    rw [Real.log_pow, iterLog_succ]
    push_cast
    linarith
  · 
    intro i _
    exact le_rfl
  · 
    intro i _
    exact Nat.floor_le (by positivity)
  · 
    intro i _
    exact (Nat.lt_floor_add_one _).le
  · 
    intro i hi
    refine Nat.le_floor ?_
    push_cast
    exact one_le_pow₀ (hgood.one_le hi)
  · 
    intro i hi
    have h4 : (0 : ℝ) < iterLog (i + 1) (n : ℝ) ^ 4 := pow_pos (hpos i hi) 4
    have hhi2 := hhalfAll i hi
    have hcast : ((n - ⌊iterLog (i + 1) (n : ℝ) ^ 20⌋₊ : ℕ) : ℝ)
        = (n : ℝ) - ((⌊iterLog (i + 1) (n : ℝ) ^ 20⌋₊ : ℕ) : ℝ) :=
      Nat.cast_sub (by omega)
    have hNn : (2 : ℝ) * ((⌊iterLog (i + 1) (n : ℝ) ^ 20⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hhi2
    have hNv : ((⌊iterLog (i + 1) (n : ℝ) ^ 20⌋₊ : ℕ) : ℝ) * vmin ≤ ((n : ℝ) / 2) * vmin :=
      mul_le_mul_of_nonneg_right (by linarith) hvmin.le
    rw [Real.le_sqrt' h4, hcast]
    linarith [hpow8 i hi 8, hbig2, hNv]

end RMF
end HarperUnit38

/- Source: RMF.Probability.CurvedBarrierLower -/
section HarperUnit39
open MeasureTheory ProbabilityTheory Real

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω] {G : ℕ → Ω → ℝ} {μ : Measure Ω}

noncomputable def frozenBarrierLower (a L : ℝ) (j : ℕ) : ℝ := a - 10 * Real.log (min (j : ℝ) L)

@[simp] lemma frozenBarrierLower_zero (a : ℝ) {L : ℝ} (hL : 0 < L) :
    frozenBarrierLower a L 0 = a := by
  simp [frozenBarrierLower, min_eq_left hL.le]

lemma frozenBarrierLower_of_le {a L : ℝ} {j : ℕ} (hj : (j : ℝ) ≤ L) :
    frozenBarrierLower a L j = a - 10 * Real.log j := by
  rw [frozenBarrierLower, min_eq_left hj]

lemma frozenBarrierLower_anti {a L L' : ℝ} (hL : 0 < L) (hLL : L ≤ L') (j : ℕ) :
    frozenBarrierLower a L' j ≤ frozenBarrierLower a L j := by
  have hmin : min (j : ℝ) L ≤ min (j : ℝ) L' := min_le_min le_rfl hLL
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [frozenBarrierLower, min_eq_left hL.le, min_eq_left (hL.trans_le hLL).le]
  · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hpos : (0 : ℝ) < min (j : ℝ) L := lt_min (by linarith) hL
    have := Real.log_le_log hpos hmin
    simp only [frozenBarrierLower]
    linarith

lemma frozenBarrierLower_le_const {a L : ℝ} (hL : 1 ≤ L) (j : ℕ) :
    frozenBarrierLower a L j ≤ a := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [frozenBarrierLower, min_eq_left (by linarith : (0 : ℝ) ≤ L)]
  · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have : (1 : ℝ) ≤ min (j : ℝ) L := le_min hj1 hL
    simp only [frozenBarrierLower]
    linarith [Real.log_nonneg this]

lemma const_le_frozenBarrierLower {a L : ℝ} (hL : 1 ≤ L) (j : ℕ) :
    a - 10 * Real.log L ≤ frozenBarrierLower a L j := by
  have hlogL : (0 : ℝ) ≤ Real.log L := Real.log_nonneg hL
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [frozenBarrierLower, Nat.cast_zero, min_eq_left (by linarith : (0 : ℝ) ≤ L),
      Real.log_zero]
    linarith
  · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hpos : (0 : ℝ) < min (j : ℝ) L := lt_min (by linarith) (by linarith)
    have := Real.log_le_log hpos (min_le_right (j : ℝ) L)
    simp only [frozenBarrierLower]
    linarith

noncomputable def curvedBarrierProbLower (μ : Measure Ω) (G : ℕ → Ω → ℝ) (a L : ℝ) (n : ℕ) : ℝ :=
  (μ {ω | ∀ j ≤ n, walk G j ω ≤ frozenBarrierLower a L j}).toReal

variable [IsProbabilityMeasure μ]

lemma curvedBarrierProbLower_anti {a L L' : ℝ} (hL : 0 < L) (hLL : L ≤ L') (n : ℕ) :
    curvedBarrierProbLower μ G a L' n ≤ curvedBarrierProbLower μ G a L n :=
  ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun _ hω j hj => (hω j hj).trans (frozenBarrierLower_anti hL hLL j))

lemma barrierProb_le_curvedBarrierProbLower {a L : ℝ} (hL : 1 ≤ L) (n : ℕ) :
    barrierProb μ G (a - 10 * Real.log L) n ≤ curvedBarrierProbLower μ G a L n :=
  ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun _ hω j hj => (hω j hj).trans (const_le_frozenBarrierLower hL j))

omit [IsProbabilityMeasure μ] in

lemma curvedBarrierProbLower_of_le {a L : ℝ} {n : ℕ} (hL : (n : ℝ) ≤ L) :
    curvedBarrierProbLower μ G a L n
      = (μ {ω | ∀ j ≤ n, walk G j ω ≤ a - 10 * Real.log j}).toReal := by
  refine congrArg ENNReal.toReal (congrArg μ (Set.ext fun ω => ?_))
  simp only [Set.mem_setOf_eq]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  rw [frozenBarrierLower_of_le (le_trans (by exact_mod_cast hj) hL)]

end RMF
end HarperUnit39

/- Source: RMF.Probability.MatchingGaussianPair -/
section HarperUnit40
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

universe u

namespace RMF

noncomputable def pairSlope (V₁ c : ℝ) : ℝ := c / V₁

noncomputable def pairResidVar (V₁ V₂ c : ℝ) : ℝ := V₂ - c ^ 2 / V₁

lemma pairResidVar_bracket {V₁ V₂ cv : ℝ} (hV₁ : 0 < V₁) (hV₂l : 1 / 8 ≤ 2 * V₂)
    (hV₂u : 2 * V₂ ≤ 9) (hcs : cv ^ 2 ≤ V₁ * V₂ / 16) :
    1 / 9 ≤ 2 * pairResidVar V₁ V₂ cv ∧ 2 * pairResidVar V₁ V₂ cv ≤ 9 := by
  have hdiv : cv ^ 2 / V₁ ≤ V₂ / 16 := by
    rw [div_le_iff₀ hV₁]
    calc cv ^ 2 ≤ V₁ * V₂ / 16 := hcs
      _ = V₂ / 16 * V₁ := by ring
  have hnn : (0 : ℝ) ≤ cv ^ 2 / V₁ := div_nonneg (sq_nonneg cv) hV₁.le
  rw [pairResidVar]
  constructor <;> linarith

lemma abs_pairSlope_le_and_cs_of_abs_le {V₁ V₂ cv : ℝ} (hV₁ : 1 / 16 ≤ V₁)
    (hV₂ : 1 / 16 ≤ V₂) (hcv : |cv| ≤ 1 / 100) :
    |pairSlope V₁ cv| ≤ 1 / 4 ∧ cv ^ 2 ≤ V₁ * V₂ / 16 := by
  have hV₁pos : (0 : ℝ) < V₁ := by linarith
  constructor
  · rw [pairSlope, abs_div, abs_of_pos hV₁pos, div_le_iff₀ hV₁pos]
    linarith
  · have hsq : cv ^ 2 ≤ (1 / 100) ^ 2 := by
      have := abs_nonneg cv
      nlinarith [sq_abs cv, hcv]
    nlinarith [hV₁, hV₂, hsq]

lemma eq_zero_of_cs_of_var_eq_zero {V₁ V₂ c : ℝ} (hV₁ : V₁ = 0) (hCS : c ^ 2 ≤ V₁ * V₂) :
    c = 0 := by
  rw [hV₁, zero_mul] at hCS
  have hsq : c ^ 2 = 0 := le_antisymm hCS (sq_nonneg c)
  exact (pow_eq_zero_iff (n := 2) (by norm_num)).1 hsq

lemma pairResidVar_nonneg {V₁ V₂ c : ℝ} (hV₁ : 0 ≤ V₁) (hV₂ : 0 ≤ V₂)
    (hCS : c ^ 2 ≤ V₁ * V₂) : 0 ≤ pairResidVar V₁ V₂ c := by
  rcases eq_or_lt_of_le hV₁ with h | h
  · have hc : c = 0 := eq_zero_of_cs_of_var_eq_zero h.symm hCS
    rw [pairResidVar, ← h, hc]
    simpa using hV₂
  · rw [pairResidVar, sub_nonneg, div_le_iff₀ h]
    nlinarith [hCS]

lemma pairSlope_mul_var {V₁ V₂ c : ℝ} (hV₁ : 0 ≤ V₁) (hCS : c ^ 2 ≤ V₁ * V₂) :
    pairSlope V₁ c * V₁ = c := by
  rcases eq_or_lt_of_le hV₁ with h | h
  · have hc : c = 0 := eq_zero_of_cs_of_var_eq_zero h.symm hCS
    rw [pairSlope, ← h, hc]
    simp
  · rw [pairSlope, div_mul_cancel₀ _ (ne_of_gt h)]

lemma pairSlope_sq_mul_var_add_residVar {V₁ V₂ c : ℝ} (hV₁ : 0 ≤ V₁) :
    pairSlope V₁ c ^ 2 * V₁ + pairResidVar V₁ V₂ c = V₂ := by
  rcases eq_or_lt_of_le hV₁ with h | h
  · rw [pairSlope, pairResidVar, ← h]
    simp
  · rw [pairSlope, pairResidVar, div_pow]
    field_simp
    ring

noncomputable def gaussianPairLaw (m₁ m₂ V₁ V₂ c : ℝ) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 V₁.toNNReal).prod (gaussianReal 0 1)).map
    (fun z => (m₁ + z.1,
      m₂ + pairSlope V₁ c * z.1 + Real.sqrt (pairResidVar V₁ V₂ c) * z.2))

lemma measurable_gaussianPairMap (m₁ m₂ V₁ V₂ c : ℝ) :
    Measurable (fun z : ℝ × ℝ => (m₁ + z.1,
      m₂ + pairSlope V₁ c * z.1 + Real.sqrt (pairResidVar V₁ V₂ c) * z.2)) := by
  fun_prop

instance isProbabilityMeasure_gaussianPairLaw (m₁ m₂ V₁ V₂ c : ℝ) :
    IsProbabilityMeasure (gaussianPairLaw m₁ m₂ V₁ V₂ c) := by
  rw [gaussianPairLaw]
  exact inferInstance

instance isGaussian_gaussianPairLaw (m₁ m₂ V₁ V₂ c : ℝ) :
    IsGaussian (gaussianPairLaw m₁ m₂ V₁ V₂ c) := by
  set ρ := pairSlope V₁ c with hρ
  set sc := Real.sqrt (pairResidVar V₁ V₂ c) with hsc
  set A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ρ • ContinuousLinearMap.fst ℝ ℝ ℝ + sc • ContinuousLinearMap.snd ℝ ℝ ℝ) with hA
  have hfun : (fun z : ℝ × ℝ => (m₁ + z.1, m₂ + ρ * z.1 + sc * z.2))
      = (fun x : ℝ × ℝ => (m₁, m₂) + x) ∘ A := by
    funext z
    simp only [hA, Function.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Prod.mk_add_mk]
    exact Prod.ext rfl (by ring)
  rw [gaussianPairLaw, hfun, ← Measure.map_map (by fun_prop) A.continuous.measurable]
  infer_instance

theorem exists_gaussian_pair_matching_moments {ι : Type u} (m₁ m₂ V₁ V₂ c : ι → ℝ) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (Q : Measure Ω') (N : ι → Ω' → ℝ × ℝ),
      IsProbabilityMeasure Q ∧ (∀ i, Measurable (N i)) ∧ iIndepFun N Q ∧
        (∀ i, Q.map (N i) = gaussianPairLaw (m₁ i) (m₂ i) (V₁ i) (V₂ i) (c i)) := by
  obtain ⟨Ω', mΩ', Q, N, hNm, hNlaw, hNind, hQ⟩ :=
    exists_hasLaw_indepFun (fun _ : ι => ℝ × ℝ)
      (fun i => gaussianPairLaw (m₁ i) (m₂ i) (V₁ i) (V₂ i) (c i))
  exact ⟨Ω', mΩ', Q, N, hQ, hNm, hNind, fun i => (hNlaw i).map_eq⟩

theorem exists_gaussian_pair_regression {ι : Type u} (m₁ m₂ V₁ V₂ c : ι → ℝ) :
    ∃ (Ω₁ Ω₂ : Type u) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (Q₁ : Measure Ω₁) (Q₂ : Measure Ω₂) (Z : ι → Ω₁ → ℝ) (W : ι → Ω₂ → ℝ),
      IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧
        (∀ i, Measurable (Z i)) ∧ (∀ i, Measurable (W i)) ∧
        iIndepFun Z Q₁ ∧ iIndepFun W Q₂ ∧
        (∀ i, Q₁.map (Z i) = gaussianReal 0 (V₁ i).toNNReal) ∧
        (∀ i, Q₂.map (W i) = gaussianReal 0 1) ∧
        iIndepFun (fun i (ω : Ω₁ × Ω₂) => (m₁ i + Z i ω.1,
          m₂ i + pairSlope (V₁ i) (c i) * Z i ω.1
            + Real.sqrt (pairResidVar (V₁ i) (V₂ i) (c i)) * W i ω.2)) (Q₁.prod Q₂) ∧
        (∀ i, (Q₁.prod Q₂).map (fun ω : Ω₁ × Ω₂ => (m₁ i + Z i ω.1,
            m₂ i + pairSlope (V₁ i) (c i) * Z i ω.1
              + Real.sqrt (pairResidVar (V₁ i) (V₂ i) (c i)) * W i ω.2))
          = gaussianPairLaw (m₁ i) (m₂ i) (V₁ i) (V₂ i) (c i)) := by
  obtain ⟨Ω₁, mΩ₁, Q₁, Z, hZm, hZlaw, hZind, hQ₁⟩ :=
    exists_hasLaw_indepFun (fun _ : ι => ℝ) (fun i => gaussianReal 0 (V₁ i).toNNReal)
  obtain ⟨Ω₂, mΩ₂, Q₂, W, hWm, hWlaw, hWind, hQ₂⟩ :=
    exists_hasLaw_indepFun (fun _ : ι => ℝ) (fun _ : ι => gaussianReal 0 1)
  refine ⟨Ω₁, Ω₂, mΩ₁, mΩ₂, Q₁, Q₂, Z, W, hQ₁, hQ₂, hZm, hWm, hZind, hWind,
    fun i => (hZlaw i).map_eq, fun i => (hWlaw i).map_eq, ?_, fun i => ?_⟩
  · exact (iIndepFun_pairProd hZm hWm hZind hWind).comp
      (fun i => fun p : ℝ × ℝ => (m₁ i + p.1, m₂ i + pairSlope (V₁ i) (c i) * p.1
        + Real.sqrt (pairResidVar (V₁ i) (V₂ i) (c i)) * p.2)) fun _ => by fun_prop
  · have hcomp : (fun ω : Ω₁ × Ω₂ => (m₁ i + Z i ω.1,
        m₂ i + pairSlope (V₁ i) (c i) * Z i ω.1
          + Real.sqrt (pairResidVar (V₁ i) (V₂ i) (c i)) * W i ω.2))
      = (fun z : ℝ × ℝ => (m₁ i + z.1, m₂ i + pairSlope (V₁ i) (c i) * z.1
          + Real.sqrt (pairResidVar (V₁ i) (V₂ i) (c i)) * z.2)) ∘ Prod.map (Z i) (W i) := rfl
    rw [hcomp, ← Measure.map_map (measurable_gaussianPairMap _ _ _ _ _) (by fun_prop),
      ← Measure.map_prod_map _ _ (hZm i) (hWm i), (hZlaw i).map_eq, (hWlaw i).map_eq]
    rfl

lemma integral_mul_self_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ x, x * x ∂gaussianReal m v = (v : ℝ) + m ^ 2 :=
  integral_sq_of_hasLaw_gaussianReal measurable_id Measure.map_id

noncomputable def gaussianPairBase (V₁ : ℝ) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 V₁.toNNReal).prod (gaussianReal 0 1)

instance isProbabilityMeasure_gaussianPairBase (V₁ : ℝ) :
    IsProbabilityMeasure (gaussianPairBase V₁) := by
  rw [gaussianPairBase]
  infer_instance

lemma integral_fst_gaussianPairBase (V₁ : ℝ) :
    ∫ z : ℝ × ℝ, z.1 ∂gaussianPairBase V₁ = 0 := by
  have h : ∫ z : ℝ × ℝ, z.1 * (1 : ℝ) ∂gaussianPairBase V₁
      = (∫ x, x ∂gaussianReal 0 V₁.toNNReal) * ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 :=
    integral_prod_mul (fun x : ℝ => x) (fun _ : ℝ => (1 : ℝ))
  simpa [integral_id_gaussianReal] using h

lemma integral_snd_gaussianPairBase (V₁ : ℝ) :
    ∫ z : ℝ × ℝ, z.2 ∂gaussianPairBase V₁ = 0 := by
  have h : ∫ z : ℝ × ℝ, (1 : ℝ) * z.2 ∂gaussianPairBase V₁
      = (∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 V₁.toNNReal) * ∫ y, y ∂gaussianReal 0 1 :=
    integral_prod_mul (fun _ : ℝ => (1 : ℝ)) (fun y : ℝ => y)
  simpa [integral_id_gaussianReal] using h

lemma integral_fst_sq_gaussianPairBase {V₁ : ℝ} (hV₁ : 0 ≤ V₁) :
    ∫ z : ℝ × ℝ, z.1 * z.1 ∂gaussianPairBase V₁ = V₁ := by
  have h : ∫ z : ℝ × ℝ, (z.1 * z.1) * (1 : ℝ) ∂gaussianPairBase V₁
      = (∫ x, x * x ∂gaussianReal 0 V₁.toNNReal) * ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 :=
    integral_prod_mul (fun x : ℝ => x * x) (fun _ : ℝ => (1 : ℝ))
  rw [integral_mul_self_gaussianReal] at h
  simpa [Real.coe_toNNReal _ hV₁] using h

lemma integral_snd_sq_gaussianPairBase (V₁ : ℝ) :
    ∫ z : ℝ × ℝ, z.2 * z.2 ∂gaussianPairBase V₁ = 1 := by
  have h : ∫ z : ℝ × ℝ, (1 : ℝ) * (z.2 * z.2) ∂gaussianPairBase V₁
      = (∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 V₁.toNNReal) * ∫ y, y * y ∂gaussianReal 0 1 :=
    integral_prod_mul (fun _ : ℝ => (1 : ℝ)) (fun y : ℝ => y * y)
  rw [integral_mul_self_gaussianReal] at h
  simpa using h

lemma integral_fst_mul_snd_gaussianPairBase (V₁ : ℝ) :
    ∫ z : ℝ × ℝ, z.1 * z.2 ∂gaussianPairBase V₁ = 0 := by
  have h : ∫ z : ℝ × ℝ, z.1 * z.2 ∂gaussianPairBase V₁
      = (∫ x, x ∂gaussianReal 0 V₁.toNNReal) * ∫ y, y ∂gaussianReal 0 1 :=
    integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y)
  simpa [integral_id_gaussianReal] using h

lemma integrable_id_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => x) (gaussianReal m v) :=
  memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)

lemma integrable_mul_self_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => x * x) (gaussianReal m v) := by
  have h := (memLp_id_gaussianReal (μ := m) (v := v) 2).integrable_sq
  simpa [pow_two] using h

lemma integrable_fst_gaussianPairBase (V₁ : ℝ) :
    Integrable (fun z : ℝ × ℝ => z.1) (gaussianPairBase V₁) := by
  rw [gaussianPairBase]
  exact integrable_comp_fst (integrable_id_gaussianReal 0 V₁.toNNReal)

lemma integrable_snd_gaussianPairBase (V₁ : ℝ) :
    Integrable (fun z : ℝ × ℝ => z.2) (gaussianPairBase V₁) := by
  rw [gaussianPairBase]
  exact integrable_comp_snd (integrable_id_gaussianReal 0 1)

lemma integrable_fst_sq_gaussianPairBase (V₁ : ℝ) :
    Integrable (fun z : ℝ × ℝ => z.1 * z.1) (gaussianPairBase V₁) := by
  rw [gaussianPairBase]
  exact integrable_comp_fst (integrable_mul_self_gaussianReal 0 V₁.toNNReal)

lemma integrable_snd_sq_gaussianPairBase (V₁ : ℝ) :
    Integrable (fun z : ℝ × ℝ => z.2 * z.2) (gaussianPairBase V₁) := by
  rw [gaussianPairBase]
  exact integrable_comp_snd (integrable_mul_self_gaussianReal 0 1)

lemma gaussianPairLaw_eq_map (m₁ m₂ V₁ V₂ c : ℝ) :
    gaussianPairLaw m₁ m₂ V₁ V₂ c
      = (gaussianPairBase V₁).map
          (fun z => (m₁ + z.1,
            m₂ + pairSlope V₁ c * z.1 + Real.sqrt (pairResidVar V₁ V₂ c) * z.2)) := rfl

lemma integral_gaussianPairLaw {m₁ m₂ V₁ V₂ c : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : AEStronglyMeasurable g (gaussianPairLaw m₁ m₂ V₁ V₂ c)) :
    ∫ w, g w ∂gaussianPairLaw m₁ m₂ V₁ V₂ c
      = ∫ z, g (m₁ + z.1, m₂ + pairSlope V₁ c * z.1
          + Real.sqrt (pairResidVar V₁ V₂ c) * z.2) ∂gaussianPairBase V₁ := by
  rw [gaussianPairLaw_eq_map] at hg ⊢
  exact integral_map (measurable_gaussianPairMap m₁ m₂ V₁ V₂ c).aemeasurable hg

lemma integrable_fst_mul_snd_gaussianPairBase (V₁ : ℝ) :
    Integrable (fun z : ℝ × ℝ => z.1 * z.2) (gaussianPairBase V₁) := by
  rw [gaussianPairBase]
  exact (integrable_id_gaussianReal 0 V₁.toNNReal).mul_prod (integrable_id_gaussianReal 0 1)

lemma integral_quad_gaussianPairBase {V₁ : ℝ} (hV₁ : 0 ≤ V₁) (a b d e f g : ℝ) :
    ∫ z : ℝ × ℝ, (a + b * z.1 + d * z.2 + e * (z.1 * z.1) + f * (z.1 * z.2)
        + g * (z.2 * z.2)) ∂gaussianPairBase V₁
      = a + e * V₁ + g := by
  have hA : Integrable (fun _ : ℝ × ℝ => a) (gaussianPairBase V₁) := integrable_const a
  have hB : Integrable (fun z : ℝ × ℝ => b * z.1) (gaussianPairBase V₁) :=
    (integrable_fst_gaussianPairBase V₁).const_mul b
  have hD : Integrable (fun z : ℝ × ℝ => d * z.2) (gaussianPairBase V₁) :=
    (integrable_snd_gaussianPairBase V₁).const_mul d
  have hE : Integrable (fun z : ℝ × ℝ => e * (z.1 * z.1)) (gaussianPairBase V₁) :=
    (integrable_fst_sq_gaussianPairBase V₁).const_mul e
  have hF : Integrable (fun z : ℝ × ℝ => f * (z.1 * z.2)) (gaussianPairBase V₁) :=
    (integrable_fst_mul_snd_gaussianPairBase V₁).const_mul f
  have hG : Integrable (fun z : ℝ × ℝ => g * (z.2 * z.2)) (gaussianPairBase V₁) :=
    (integrable_snd_sq_gaussianPairBase V₁).const_mul g
  have j1 : Integrable (fun z : ℝ × ℝ => a + b * z.1) (gaussianPairBase V₁) := hA.add hB
  have j2 : Integrable (fun z : ℝ × ℝ => a + b * z.1 + d * z.2) (gaussianPairBase V₁) :=
    j1.add hD
  have j3 : Integrable (fun z : ℝ × ℝ => a + b * z.1 + d * z.2 + e * (z.1 * z.1))
      (gaussianPairBase V₁) := j2.add hE
  have j4 : Integrable (fun z : ℝ × ℝ => a + b * z.1 + d * z.2 + e * (z.1 * z.1)
      + f * (z.1 * z.2)) (gaussianPairBase V₁) := j3.add hF
  rw [integral_add j4 hG, integral_add j3 hF, integral_add j2 hE, integral_add j1 hD,
    integral_add hA hB,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul,
    integral_fst_gaussianPairBase, integral_snd_gaussianPairBase,
    integral_fst_sq_gaussianPairBase hV₁, integral_fst_mul_snd_gaussianPairBase,
    integral_snd_sq_gaussianPairBase, integral_const]
  simp

lemma integral_fst_gaussianPairLaw {m₁ m₂ V₁ V₂ c : ℝ} (hV₁ : 0 ≤ V₁) :
    ∫ w : ℝ × ℝ, w.1 ∂gaussianPairLaw m₁ m₂ V₁ V₂ c = m₁ := by
  rw [integral_gaussianPairLaw (by fun_prop)]
  have h : ∀ z : ℝ × ℝ, m₁ + z.1
      = m₁ + 1 * z.1 + 0 * z.2 + 0 * (z.1 * z.1) + 0 * (z.1 * z.2) + 0 * (z.2 * z.2) :=
    fun z => by ring
  simp_rw [h]
  rw [integral_quad_gaussianPairBase hV₁]
  ring

lemma integral_snd_gaussianPairLaw {m₁ m₂ V₁ V₂ c : ℝ} (hV₁ : 0 ≤ V₁) :
    ∫ w : ℝ × ℝ, w.2 ∂gaussianPairLaw m₁ m₂ V₁ V₂ c = m₂ := by
  rw [integral_gaussianPairLaw (by fun_prop)]
  calc ∫ z : ℝ × ℝ, (m₂ + pairSlope V₁ c * z.1
          + Real.sqrt (pairResidVar V₁ V₂ c) * z.2) ∂gaussianPairBase V₁
      = ∫ z : ℝ × ℝ, (m₂ + pairSlope V₁ c * z.1
          + Real.sqrt (pairResidVar V₁ V₂ c) * z.2
          + 0 * (z.1 * z.1) + 0 * (z.1 * z.2) + 0 * (z.2 * z.2)) ∂gaussianPairBase V₁ :=
        integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
    _ = m₂ := by
        rw [integral_quad_gaussianPairBase hV₁]
        ring

lemma integral_fst_sq_gaussianPairLaw {m₁ m₂ V₁ V₂ c : ℝ} (hV₁ : 0 ≤ V₁) :
    ∫ w : ℝ × ℝ, w.1 * w.1 ∂gaussianPairLaw m₁ m₂ V₁ V₂ c = V₁ + m₁ ^ 2 := by
  rw [integral_gaussianPairLaw (by fun_prop)]
  have h : ∀ z : ℝ × ℝ, (m₁ + z.1) * (m₁ + z.1)
      = m₁ ^ 2 + (2 * m₁) * z.1 + 0 * z.2 + 1 * (z.1 * z.1) + 0 * (z.1 * z.2)
        + 0 * (z.2 * z.2) := fun z => by ring
  simp_rw [h]
  rw [integral_quad_gaussianPairBase hV₁]
  ring

lemma integral_fst_mul_snd_gaussianPairLaw {m₁ m₂ V₁ V₂ c : ℝ} (hV₁ : 0 ≤ V₁)
    (hCS : c ^ 2 ≤ V₁ * V₂) :
    ∫ w : ℝ × ℝ, w.1 * w.2 ∂gaussianPairLaw m₁ m₂ V₁ V₂ c = c + m₁ * m₂ := by
  rw [integral_gaussianPairLaw (by fun_prop)]
  have h : ∀ z : ℝ × ℝ, (m₁ + z.1)
        * (m₂ + pairSlope V₁ c * z.1 + Real.sqrt (pairResidVar V₁ V₂ c) * z.2)
      = m₁ * m₂ + (m₁ * pairSlope V₁ c + m₂) * z.1
        + (m₁ * Real.sqrt (pairResidVar V₁ V₂ c)) * z.2
        + pairSlope V₁ c * (z.1 * z.1)
        + Real.sqrt (pairResidVar V₁ V₂ c) * (z.1 * z.2) + 0 * (z.2 * z.2) :=
    fun z => by ring
  simp_rw [h]
  rw [integral_quad_gaussianPairBase hV₁, pairSlope_mul_var hV₁ hCS]
  ring

lemma integral_snd_sq_gaussianPairLaw {m₁ m₂ V₁ V₂ c : ℝ} (hV₁ : 0 ≤ V₁) (hV₂ : 0 ≤ V₂)
    (hCS : c ^ 2 ≤ V₁ * V₂) :
    ∫ w : ℝ × ℝ, w.2 * w.2 ∂gaussianPairLaw m₁ m₂ V₁ V₂ c = V₂ + m₂ ^ 2 := by
  rw [integral_gaussianPairLaw (by fun_prop)]
  calc ∫ z : ℝ × ℝ, ((m₂ + pairSlope V₁ c * z.1
            + Real.sqrt (pairResidVar V₁ V₂ c) * z.2)
          * (m₂ + pairSlope V₁ c * z.1
            + Real.sqrt (pairResidVar V₁ V₂ c) * z.2)) ∂gaussianPairBase V₁
      = ∫ z : ℝ × ℝ, (m₂ ^ 2 + (2 * m₂ * pairSlope V₁ c) * z.1
          + (2 * m₂ * Real.sqrt (pairResidVar V₁ V₂ c)) * z.2
          + (pairSlope V₁ c ^ 2) * (z.1 * z.1)
          + (2 * pairSlope V₁ c * Real.sqrt (pairResidVar V₁ V₂ c)) * (z.1 * z.2)
          + (Real.sqrt (pairResidVar V₁ V₂ c) * Real.sqrt (pairResidVar V₁ V₂ c))
              * (z.2 * z.2)) ∂gaussianPairBase V₁ :=
        integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
    _ = V₂ + m₂ ^ 2 := by
        rw [integral_quad_gaussianPairBase hV₁,
          Real.mul_self_sqrt (pairResidVar_nonneg hV₁ hV₂ hCS)]
        linarith [pairSlope_sq_mul_var_add_residVar (V₂ := V₂) (c := c) hV₁]

lemma dual_apply_pair (L : StrongDual ℝ (ℝ × ℝ)) (x : ℝ × ℝ) :
    L x = L (1, 0) * x.1 + L (0, 1) * x.2 := by
  have hx : x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hx]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm x.2]

lemma integral_lin_gaussianPairLaw {m₁ m₂ V₁ V₂ c t₁ t₂ : ℝ} (hV₁ : 0 ≤ V₁) :
    ∫ w : ℝ × ℝ, (t₁ * w.1 + t₂ * w.2) ∂gaussianPairLaw m₁ m₂ V₁ V₂ c
      = t₁ * m₁ + t₂ * m₂ := by
  rw [integral_gaussianPairLaw (by fun_prop)]
  have h : ∀ z : ℝ × ℝ,
      t₁ * (m₁ + z.1) + t₂ * (m₂ + pairSlope V₁ c * z.1
          + Real.sqrt (pairResidVar V₁ V₂ c) * z.2)
        = (t₁ * m₁ + t₂ * m₂) + (t₁ + t₂ * pairSlope V₁ c) * z.1
          + (t₂ * Real.sqrt (pairResidVar V₁ V₂ c)) * z.2
          + 0 * (z.1 * z.1) + 0 * (z.1 * z.2) + 0 * (z.2 * z.2) := fun z => by ring
  simp_rw [h]
  rw [integral_quad_gaussianPairBase hV₁]
  ring

lemma integral_lin_sq_gaussianPairLaw {m₁ m₂ V₁ V₂ c t₁ t₂ : ℝ} (hV₁ : 0 ≤ V₁)
    (hV₂ : 0 ≤ V₂) (hCS : c ^ 2 ≤ V₁ * V₂) :
    ∫ w : ℝ × ℝ, (t₁ * w.1 + t₂ * w.2) ^ 2 ∂gaussianPairLaw m₁ m₂ V₁ V₂ c
      = t₁ ^ 2 * V₁ + 2 * t₁ * t₂ * c + t₂ ^ 2 * V₂ + (t₁ * m₁ + t₂ * m₂) ^ 2 := by
  rw [integral_gaussianPairLaw (by fun_prop)]
  have hres : Real.sqrt (pairResidVar V₁ V₂ c) ^ 2 = pairResidVar V₁ V₂ c :=
    Real.sq_sqrt (pairResidVar_nonneg hV₁ hV₂ hCS)
  have hc : pairSlope V₁ c * V₁ = c := pairSlope_mul_var hV₁ hCS
  have hv : pairSlope V₁ c ^ 2 * V₁ + pairResidVar V₁ V₂ c = V₂ :=
    pairSlope_sq_mul_var_add_residVar hV₁
  have h : ∀ z : ℝ × ℝ,
      (t₁ * (m₁ + z.1) + t₂ * (m₂ + pairSlope V₁ c * z.1
          + Real.sqrt (pairResidVar V₁ V₂ c) * z.2)) ^ 2
        = (t₁ * m₁ + t₂ * m₂) ^ 2
          + (2 * (t₁ * m₁ + t₂ * m₂) * (t₁ + t₂ * pairSlope V₁ c)) * z.1
          + (2 * (t₁ * m₁ + t₂ * m₂) * (t₂ * Real.sqrt (pairResidVar V₁ V₂ c))) * z.2
          + ((t₁ + t₂ * pairSlope V₁ c) ^ 2) * (z.1 * z.1)
          + (2 * (t₁ + t₂ * pairSlope V₁ c)
              * (t₂ * Real.sqrt (pairResidVar V₁ V₂ c))) * (z.1 * z.2)
          + ((t₂ * Real.sqrt (pairResidVar V₁ V₂ c)) ^ 2) * (z.2 * z.2) := fun z => by ring
  simp_rw [h]
  rw [integral_quad_gaussianPairBase hV₁]
  linear_combination (2 * t₁ * t₂) * hc + t₂ ^ 2 * hv + t₂ ^ 2 * hres

lemma integral_dual_gaussianPairLaw {m₁ m₂ V₁ V₂ c : ℝ} (hV₁ : 0 ≤ V₁)
    (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ w, L w ∂gaussianPairLaw m₁ m₂ V₁ V₂ c = L (1, 0) * m₁ + L (0, 1) * m₂ := by
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall (dual_apply_pair L))) ?_
  exact integral_lin_gaussianPairLaw hV₁

lemma variance_dual_gaussianPairLaw {m₁ m₂ V₁ V₂ c : ℝ} (hV₁ : 0 ≤ V₁) (hV₂ : 0 ≤ V₂)
    (hCS : c ^ 2 ≤ V₁ * V₂) (L : StrongDual ℝ (ℝ × ℝ)) :
    variance (⇑L) (gaussianPairLaw m₁ m₂ V₁ V₂ c)
      = L (1, 0) ^ 2 * V₁ + 2 * L (1, 0) * L (0, 1) * c + L (0, 1) ^ 2 * V₂ := by
  have hmem : MemLp (⇑L) 2 (gaussianPairLaw m₁ m₂ V₁ V₂ c) :=
    IsGaussian.memLp_dual _ L 2 (by simp)
  have hsq : (fun w : ℝ × ℝ => ((⇑L : ℝ × ℝ → ℝ) ^ 2) w)
      =ᵐ[gaussianPairLaw m₁ m₂ V₁ V₂ c]
      fun w : ℝ × ℝ => (L (1, 0) * w.1 + L (0, 1) * w.2) ^ 2 :=
    Filter.Eventually.of_forall fun w => by
      simp only [Pi.pow_apply]
      rw [dual_apply_pair L w]
  have hlin : (⇑L : ℝ × ℝ → ℝ) =ᵐ[gaussianPairLaw m₁ m₂ V₁ V₂ c]
      fun w : ℝ × ℝ => L (1, 0) * w.1 + L (0, 1) * w.2 :=
    Filter.Eventually.of_forall (dual_apply_pair L)
  rw [variance_eq_sub hmem, integral_congr_ae hsq, integral_congr_ae hlin,
    integral_lin_sq_gaussianPairLaw hV₁ hV₂ hCS, integral_lin_gaussianPairLaw hV₁]
  ring

lemma add_cauchy_schwarz {V₁ V₂ c V₁' V₂' c' : ℝ} (hV₁ : 0 ≤ V₁) (hV₂ : 0 ≤ V₂)
    (hV₁' : 0 ≤ V₁') (hV₂' : 0 ≤ V₂') (h : c ^ 2 ≤ V₁ * V₂) (h' : c' ^ 2 ≤ V₁' * V₂') :
    (c + c') ^ 2 ≤ (V₁ + V₁') * (V₂ + V₂') := by
  rcases eq_or_lt_of_le hV₁ with h1 | h1
  · have hc2 : c ^ 2 ≤ 0 := by rw [← h1] at h; linarith [h]
    have hc : c = 0 := sq_eq_zero_iff.mp (le_antisymm hc2 (sq_nonneg c))
    rw [hc, ← h1]
    nlinarith [h', mul_nonneg hV₁' hV₂]
  rcases eq_or_lt_of_le hV₁' with h2 | h2
  · have hc2 : c' ^ 2 ≤ 0 := by rw [← h2] at h'; linarith [h']
    have hc : c' = 0 := sq_eq_zero_iff.mp (le_antisymm hc2 (sq_nonneg c'))
    rw [hc, ← h2]
    nlinarith [h, mul_nonneg hV₁ hV₂']
  · have hpos : (0 : ℝ) < V₁ * V₁' := mul_pos h1 h2
    have key : (V₁ * V₁') * (2 * (c * c')) ≤ (V₁ * V₁') * (V₁ * V₂' + V₁' * V₂) := by
      nlinarith [sq_nonneg (V₁ * c' - V₁' * c),
        mul_le_mul_of_nonneg_left h' (sq_nonneg V₁),
        mul_le_mul_of_nonneg_left h (sq_nonneg V₁')]
    have h2cc := le_of_mul_le_mul_left key hpos
    nlinarith [h, h', h2cc]

lemma sum_cauchy_schwarz {ι : Type*} {V₁ V₂ cv : ι → ℝ} (hV₁ : ∀ i, 0 ≤ V₁ i)
    (hV₂ : ∀ i, 0 ≤ V₂ i) (hCS : ∀ i, cv i ^ 2 ≤ V₁ i * V₂ i) (t : Finset ι) :
    (∑ i ∈ t, cv i) ^ 2 ≤ (∑ i ∈ t, V₁ i) * ∑ i ∈ t, V₂ i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
      exact add_cauchy_schwarz (hV₁ a) (hV₂ a) (Finset.sum_nonneg fun i _ => hV₁ i)
        (Finset.sum_nonneg fun i _ => hV₂ i) (hCS a) ih

theorem gaussianPairLaw_conv {m₁ m₂ V₁ V₂ c m₁' m₂' V₁' V₂' c' : ℝ}
    (hV₁ : 0 ≤ V₁) (hV₂ : 0 ≤ V₂) (hCS : c ^ 2 ≤ V₁ * V₂)
    (hV₁' : 0 ≤ V₁') (hV₂' : 0 ≤ V₂') (hCS' : c' ^ 2 ≤ V₁' * V₂') :
    (gaussianPairLaw m₁ m₂ V₁ V₂ c).conv (gaussianPairLaw m₁' m₂' V₁' V₂' c')
      = gaussianPairLaw (m₁ + m₁') (m₂ + m₂') (V₁ + V₁') (V₂ + V₂') (c + c') := by
  have hCSsum : (c + c') ^ 2 ≤ (V₁ + V₁') * (V₂ + V₂') :=
    by exact add_cauchy_schwarz hV₁ hV₂ hV₁' hV₂' hCS hCS'
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_conv, IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq,
    IsGaussian.charFunDual_eq, ← Complex.exp_add, integral_complex_ofReal,
    integral_complex_ofReal, integral_complex_ofReal,
    integral_dual_gaussianPairLaw hV₁, integral_dual_gaussianPairLaw hV₁',
    integral_dual_gaussianPairLaw (by linarith : (0 : ℝ) ≤ V₁ + V₁'),
    variance_dual_gaussianPairLaw hV₁ hV₂ hCS,
    variance_dual_gaussianPairLaw hV₁' hV₂' hCS',
    variance_dual_gaussianPairLaw (by linarith : (0 : ℝ) ≤ V₁ + V₁')
      (by linarith : (0 : ℝ) ≤ V₂ + V₂') hCSsum]
  push_cast
  ring_nf

lemma gaussianPairLaw_zero : gaussianPairLaw 0 0 0 0 0 = Measure.dirac 0 := by
  have hslope : pairSlope (0 : ℝ) 0 = 0 := by rw [pairSlope, div_zero]
  have hresid : pairResidVar (0 : ℝ) 0 0 = 0 := by rw [pairResidVar]; norm_num
  rw [gaussianPairLaw, hslope, hresid, Real.sqrt_zero, Real.toNNReal_zero,
    gaussianReal_zero_var, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : (fun z : ℝ × ℝ => ((0 : ℝ) + z.1,
        (0 : ℝ) + 0 * z.1 + 0 * z.2)) ∘ (Prod.mk (0 : ℝ))
      = fun _ : ℝ => ((0 : ℝ), (0 : ℝ)) := by
    funext y
    simp
  rw [hcomp, Measure.map_const, measure_univ, one_smul]
  rfl

theorem map_sum_eq_gaussianPairLaw {ι Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {G : ι → Ω' → ℝ × ℝ} {m₁ m₂ V₁ V₂ cv : ι → ℝ}
    (hGm : ∀ i, Measurable (G i)) (hGi : iIndepFun G Q)
    (hlaw : ∀ i, Q.map (G i) = gaussianPairLaw (m₁ i) (m₂ i) (V₁ i) (V₂ i) (cv i))
    (hV₁ : ∀ i, 0 ≤ V₁ i) (hV₂ : ∀ i, 0 ≤ V₂ i) (hCS : ∀ i, cv i ^ 2 ≤ V₁ i * V₂ i)
    (t : Finset ι) :
    Q.map (fun ω => ∑ i ∈ t, G i ω)
      = gaussianPairLaw (∑ i ∈ t, m₁ i) (∑ i ∈ t, m₂ i) (∑ i ∈ t, V₁ i) (∑ i ∈ t, V₂ i)
          (∑ i ∈ t, cv i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      rw [gaussianPairLaw_zero, Measure.map_const, measure_univ, one_smul]
  | insert a s ha ih =>
      have hsm : Measurable (fun ω => ∑ i ∈ s, G i ω) :=
        Finset.measurable_sum s fun i _ => hGm i
      have hfs : (fun ω => ∑ i ∈ s, G i ω) = ∑ j ∈ s, G j := by
        funext ω
        simp
      have hind : IndepFun (G a) (fun ω => ∑ i ∈ s, G i ω) Q := by
        rw [hfs]
        exact (hGi.indepFun_finsetSum_of_notMem hGm ha).symm
      have hfun : (fun ω => ∑ i ∈ insert a s, G i ω)
          = (fun ω => G a ω) + fun ω => ∑ i ∈ s, G i ω := by
        funext ω
        simp [Finset.sum_insert ha]
      rw [hfun, hind.map_add_eq_map_conv_map (hGm a) hsm, hlaw a, ih,
        Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
        Finset.sum_insert ha, Finset.sum_insert ha]
      exact gaussianPairLaw_conv (hV₁ a) (hV₂ a) (hCS a)
        (Finset.sum_nonneg fun i _ => hV₁ i) (Finset.sum_nonneg fun i _ => hV₂ i)
        (sum_cauchy_schwarz hV₁ hV₂ hCS s)

lemma map_fst_gaussianPairLaw {m₁ m₂ V₁ V₂ c : ℝ} (hV₁ : 0 ≤ V₁) (hV₂ : 0 ≤ V₂)
    (hCS : c ^ 2 ≤ V₁ * V₂) :
    (gaussianPairLaw m₁ m₂ V₁ V₂ c).map Prod.fst = gaussianReal m₁ V₁.toNNReal := by
  have h := IsGaussian.map_eq_gaussianReal (μ := gaussianPairLaw m₁ m₂ V₁ V₂ c)
    (ContinuousLinearMap.fst ℝ ℝ ℝ)
  rw [integral_dual_gaussianPairLaw hV₁, variance_dual_gaussianPairLaw hV₁ hV₂ hCS] at h
  simpa using h

lemma map_snd_gaussianPairLaw {m₁ m₂ V₁ V₂ c : ℝ} (hV₁ : 0 ≤ V₁) (hV₂ : 0 ≤ V₂)
    (hCS : c ^ 2 ≤ V₁ * V₂) :
    (gaussianPairLaw m₁ m₂ V₁ V₂ c).map Prod.snd = gaussianReal m₂ V₂.toNNReal := by
  have h := IsGaussian.map_eq_gaussianReal (μ := gaussianPairLaw m₁ m₂ V₁ V₂ c)
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
  rw [integral_dual_gaussianPairLaw hV₁, variance_dual_gaussianPairLaw hV₁ hV₂ hCS] at h
  simpa using h

lemma integrable_abs_cube_fst_gaussianPairLaw {m₁ m₂ V₁ V₂ c : ℝ} (hV₁ : 0 ≤ V₁)
    (hV₂ : 0 ≤ V₂) (hCS : c ^ 2 ≤ V₁ * V₂) :
    Integrable (fun w : ℝ × ℝ => |w.1| ^ 3) (gaussianPairLaw m₁ m₂ V₁ V₂ c) :=
  integrable_abs_cube_of_hasLaw_gaussianReal measurable_fst
    (map_fst_gaussianPairLaw hV₁ hV₂ hCS)

lemma integrable_abs_cube_snd_gaussianPairLaw {m₁ m₂ V₁ V₂ c : ℝ} (hV₁ : 0 ≤ V₁)
    (hV₂ : 0 ≤ V₂) (hCS : c ^ 2 ≤ V₁ * V₂) :
    Integrable (fun w : ℝ × ℝ => |w.2| ^ 3) (gaussianPairLaw m₁ m₂ V₁ V₂ c) :=
  integrable_abs_cube_of_hasLaw_gaussianReal measurable_snd
    (map_snd_gaussianPairLaw hV₁ hV₂ hCS)

lemma toReal_measure_collar_gaussianPairLaw_le {m₁ m₂ V₁ V₂ c : ℝ} (hV₁ : 0 ≤ V₁)
    (hV₂ : 0 ≤ V₂) (hCS : c ^ 2 ≤ V₁ * V₂) (h₁ : V₁.toNNReal ≠ 0) (h₂ : V₂.toNNReal ≠ 0)
    (u₁ v₁ u₂ v₂ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (gaussianPairLaw m₁ m₂ V₁ V₂ c (smoothCollar δ u₁ v₁ ×ˢ (Set.univ : Set ℝ)
        ∪ (Set.univ : Set ℝ) ×ˢ smoothCollar δ u₂ v₂)).toReal
      ≤ 4 * δ / Real.sqrt (2 * Real.pi * V₁) + 4 * δ / Real.sqrt (2 * Real.pi * V₂) := by
  set μ := gaussianPairLaw m₁ m₂ V₁ V₂ c with hμd
  have hCl₁ : MeasurableSet (smoothCollar δ u₁ v₁) := measurableSet_Icc.union measurableSet_Icc
  have hCl₂ : MeasurableSet (smoothCollar δ u₂ v₂) := measurableSet_Icc.union measurableSet_Icc
  have hset : (smoothCollar δ u₁ v₁ ×ˢ (Set.univ : Set ℝ)
      ∪ (Set.univ : Set ℝ) ×ˢ smoothCollar δ u₂ v₂)
      = Prod.fst ⁻¹' smoothCollar δ u₁ v₁ ∪ Prod.snd ⁻¹' smoothCollar δ u₂ v₂ := by
    ext w
    simp
  have hA : μ (Prod.fst ⁻¹' smoothCollar δ u₁ v₁)
      = gaussianReal m₁ V₁.toNNReal (smoothCollar δ u₁ v₁) := by
    rw [← Measure.map_apply measurable_fst hCl₁, hμd, map_fst_gaussianPairLaw hV₁ hV₂ hCS]
  have hB : μ (Prod.snd ⁻¹' smoothCollar δ u₂ v₂)
      = gaussianReal m₂ V₂.toNNReal (smoothCollar δ u₂ v₂) := by
    rw [← Measure.map_apply measurable_snd hCl₂, hμd, map_snd_gaussianPairLaw hV₁ hV₂ hCS]
  have hle := measure_union_le (μ := μ) (Prod.fst ⁻¹' smoothCollar δ u₁ v₁)
    (Prod.snd ⁻¹' smoothCollar δ u₂ v₂)
  rw [hset]
  refine le_trans (ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hle) ?_
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hA, hB]
  have h₁' : (gaussianReal m₁ V₁.toNNReal (smoothCollar δ u₁ v₁)).toReal
      ≤ 4 * δ / Real.sqrt (2 * Real.pi * V₁) := by
    have h := measure_collar_gaussianReal_le m₁ h₁ u₁ v₁ hδ
    rw [Real.coe_toNNReal V₁ hV₁] at h
    exact h
  have h₂' : (gaussianReal m₂ V₂.toNNReal (smoothCollar δ u₂ v₂)).toReal
      ≤ 4 * δ / Real.sqrt (2 * Real.pi * V₂) := by
    have h := measure_collar_gaussianReal_le m₂ h₂ u₂ v₂ hδ
    rw [Real.coe_toNNReal V₂ hV₂] at h
    exact h
  linarith

private lemma integral_quad_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ × ℝ}
    (h₁ : Integrable (fun ω => (ξ ω).1) P) (h₂ : Integrable (fun ω => (ξ ω).2) P)
    (h₁₁ : Integrable (fun ω => (ξ ω).1 * (ξ ω).1) P)
    (h₁₂ : Integrable (fun ω => (ξ ω).1 * (ξ ω).2) P)
    (h₂₂ : Integrable (fun ω => (ξ ω).2 * (ξ ω).2) P) (a b d e f g : ℝ) :
    (∫ ω, (a + b * (ξ ω).1 + d * (ξ ω).2 + e * ((ξ ω).1 * (ξ ω).1)
        + f * ((ξ ω).1 * (ξ ω).2) + g * ((ξ ω).2 * (ξ ω).2)) ∂P)
      = a + b * (∫ ω, (ξ ω).1 ∂P) + d * (∫ ω, (ξ ω).2 ∂P)
          + e * (∫ ω, (ξ ω).1 * (ξ ω).1 ∂P) + f * (∫ ω, (ξ ω).1 * (ξ ω).2 ∂P)
          + g * (∫ ω, (ξ ω).2 * (ξ ω).2 ∂P) := by
  have i0 : Integrable (fun _ : Ω => a) P := integrable_const a
  have i1 : Integrable (fun ω => b * (ξ ω).1) P := h₁.const_mul b
  have i2 : Integrable (fun ω => d * (ξ ω).2) P := h₂.const_mul d
  have i3 : Integrable (fun ω => e * ((ξ ω).1 * (ξ ω).1)) P := h₁₁.const_mul e
  have i4 : Integrable (fun ω => f * ((ξ ω).1 * (ξ ω).2)) P := h₁₂.const_mul f
  have i5 : Integrable (fun ω => g * ((ξ ω).2 * (ξ ω).2)) P := h₂₂.const_mul g
  have j1 : Integrable (fun ω => a + b * (ξ ω).1) P := i0.add i1
  have j2 : Integrable (fun ω => a + b * (ξ ω).1 + d * (ξ ω).2) P := j1.add i2
  have j3 : Integrable
      (fun ω => a + b * (ξ ω).1 + d * (ξ ω).2 + e * ((ξ ω).1 * (ξ ω).1)) P := j2.add i3
  have j4 : Integrable (fun ω => a + b * (ξ ω).1 + d * (ξ ω).2
      + e * ((ξ ω).1 * (ξ ω).1) + f * ((ξ ω).1 * (ξ ω).2)) P := j3.add i4
  rw [integral_add j4 i5, integral_add j3 i4, integral_add j2 i3, integral_add j1 i2,
    integral_add i0 i1, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const]
  simp

theorem psd_of_integrable_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ × ℝ}
    (h₁ : Integrable (fun ω => (ξ ω).1) P) (h₂ : Integrable (fun ω => (ξ ω).2) P)
    (h₁₁ : Integrable (fun ω => (ξ ω).1 * (ξ ω).1) P)
    (h₁₂ : Integrable (fun ω => (ξ ω).1 * (ξ ω).2) P)
    (h₂₂ : Integrable (fun ω => (ξ ω).2 * (ξ ω).2) P) :
    0 ≤ (∫ ω, (ξ ω).1 * (ξ ω).1 ∂P) - (∫ ω, (ξ ω).1 ∂P) ^ 2 ∧
      0 ≤ (∫ ω, (ξ ω).2 * (ξ ω).2 ∂P) - (∫ ω, (ξ ω).2 ∂P) ^ 2 ∧
      ((∫ ω, (ξ ω).1 * (ξ ω).2 ∂P) - (∫ ω, (ξ ω).1 ∂P) * (∫ ω, (ξ ω).2 ∂P)) ^ 2
        ≤ ((∫ ω, (ξ ω).1 * (ξ ω).1 ∂P) - (∫ ω, (ξ ω).1 ∂P) ^ 2)
          * ((∫ ω, (ξ ω).2 * (ξ ω).2 ∂P) - (∫ ω, (ξ ω).2 ∂P) ^ 2) := by
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℝ, m₁ = ∫ ω, (ξ ω).1 ∂P := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m₂ : ℝ, m₂ = ∫ ω, (ξ ω).2 ∂P := ⟨_, rfl⟩
  
  have hquad : ∀ t : ℝ,
      ((∫ ω, (ξ ω).1 * (ξ ω).1 ∂P) - m₁ ^ 2) * (t * t)
        + (2 * ((∫ ω, (ξ ω).1 * (ξ ω).2 ∂P) - m₁ * m₂)) * t
        + ((∫ ω, (ξ ω).2 * (ξ ω).2 ∂P) - m₂ ^ 2)
      = ∫ ω, (t * ((ξ ω).1 - m₁) + ((ξ ω).2 - m₂)) ^ 2 ∂P := by
    intro t
    have hpt : ∀ ω, (t * ((ξ ω).1 - m₁) + ((ξ ω).2 - m₂)) ^ 2
        = (t * m₁ + m₂) ^ 2 + (-(2 * (t * m₁ + m₂) * t)) * (ξ ω).1
          + (-(2 * (t * m₁ + m₂))) * (ξ ω).2 + (t * t) * ((ξ ω).1 * (ξ ω).1)
          + (2 * t) * ((ξ ω).1 * (ξ ω).2) + 1 * ((ξ ω).2 * (ξ ω).2) := by
      intro ω; ring
    simp_rw [hpt]
    rw [integral_quad_pair h₁ h₂ h₁₁ h₁₂ h₂₂, ← hm₁, ← hm₂]
    ring
  have hnn : ∀ t : ℝ,
      0 ≤ ((∫ ω, (ξ ω).1 * (ξ ω).1 ∂P) - m₁ ^ 2) * (t * t)
        + (2 * ((∫ ω, (ξ ω).1 * (ξ ω).2 ∂P) - m₁ * m₂)) * t
        + ((∫ ω, (ξ ω).2 * (ξ ω).2 ∂P) - m₂ ^ 2) := by
    intro t
    rw [hquad t]
    exact integral_nonneg fun ω => sq_nonneg _
  
  have hvar₁ : (∫ ω, ((ξ ω).1 - m₁) ^ 2 ∂P) = (∫ ω, (ξ ω).1 * (ξ ω).1 ∂P) - m₁ ^ 2 := by
    have hpt : ∀ ω, ((ξ ω).1 - m₁) ^ 2
        = m₁ ^ 2 + (-(2 * m₁)) * (ξ ω).1 + 0 * (ξ ω).2 + 1 * ((ξ ω).1 * (ξ ω).1)
          + 0 * ((ξ ω).1 * (ξ ω).2) + 0 * ((ξ ω).2 * (ξ ω).2) := by
      intro ω; ring
    simp_rw [hpt]
    rw [integral_quad_pair h₁ h₂ h₁₁ h₁₂ h₂₂, ← hm₁]
    ring
  have hvar₂ : (∫ ω, ((ξ ω).2 - m₂) ^ 2 ∂P) = (∫ ω, (ξ ω).2 * (ξ ω).2 ∂P) - m₂ ^ 2 := by
    have hpt : ∀ ω, ((ξ ω).2 - m₂) ^ 2
        = m₂ ^ 2 + 0 * (ξ ω).1 + (-(2 * m₂)) * (ξ ω).2 + 0 * ((ξ ω).1 * (ξ ω).1)
          + 0 * ((ξ ω).1 * (ξ ω).2) + 1 * ((ξ ω).2 * (ξ ω).2) := by
      intro ω; ring
    simp_rw [hpt]
    rw [integral_quad_pair h₁ h₂ h₁₁ h₁₂ h₂₂, ← hm₂]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← hm₁, ← hvar₁]
    exact integral_nonneg fun ω => sq_nonneg _
  · rw [← hm₂, ← hvar₂]
    exact integral_nonneg fun ω => sq_nonneg _
  · have hd := discrim_le_zero hnn
    rw [discrim] at hd
    rw [← hm₁, ← hm₂]
    nlinarith [hd]

theorem exists_gaussian_pair_matching_quadMonomial {ι : Type u} (μ₁ μ₂ s₁ s₁₂ s₂ : ι → ℝ)
    (hV₁ : ∀ i, 0 ≤ s₁ i - μ₁ i ^ 2) (hV₂ : ∀ i, 0 ≤ s₂ i - μ₂ i ^ 2)
    (hCS : ∀ i, (s₁₂ i - μ₁ i * μ₂ i) ^ 2 ≤ (s₁ i - μ₁ i ^ 2) * (s₂ i - μ₂ i ^ 2)) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (Q : Measure Ω') (N : ι → Ω' → ℝ × ℝ),
      IsProbabilityMeasure Q ∧ (∀ i, Measurable (N i)) ∧ iIndepFun N Q ∧
        (∀ i, Q.map (N i) = gaussianPairLaw (μ₁ i) (μ₂ i) (s₁ i - μ₁ i ^ 2)
          (s₂ i - μ₂ i ^ 2) (s₁₂ i - μ₁ i * μ₂ i)) ∧
        (∀ i, (∫ ω, quadMonomial 0 (N i ω) ∂Q) = μ₁ i) ∧
        (∀ i, (∫ ω, quadMonomial 1 (N i ω) ∂Q) = μ₂ i) ∧
        (∀ i, (∫ ω, quadMonomial 2 (N i ω) ∂Q) = s₁ i) ∧
        (∀ i, (∫ ω, quadMonomial 3 (N i ω) ∂Q) = s₁₂ i) ∧
        (∀ i, (∫ ω, quadMonomial 4 (N i ω) ∂Q) = s₂ i) := by
  obtain ⟨Ω', mΩ', Q, N, hQ, hNm, hNi, hNlaw⟩ :=
    exists_gaussian_pair_matching_moments μ₁ μ₂ (fun i => s₁ i - μ₁ i ^ 2)
      (fun i => s₂ i - μ₂ i ^ 2) (fun i => s₁₂ i - μ₁ i * μ₂ i)
  have hmap : ∀ (i : ι) (g : ℝ × ℝ → ℝ), Measurable g →
      (∫ ω, g (N i ω) ∂Q) = ∫ z, g z ∂(Q.map (N i)) := by
    intro i g hg
    rw [integral_map (hNm i).aemeasurable hg.aestronglyMeasurable]
  refine ⟨Ω', mΩ', Q, N, hQ, hNm, hNi, hNlaw, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [show quadMonomial 0 = fun z : ℝ × ℝ => z.1 from rfl,
      hmap i (fun z : ℝ × ℝ => z.1) measurable_fst, hNlaw i,
      integral_fst_gaussianPairLaw (hV₁ i)]
  · intro i
    rw [show quadMonomial 1 = fun z : ℝ × ℝ => z.2 from rfl,
      hmap i (fun z : ℝ × ℝ => z.2) measurable_snd, hNlaw i,
      integral_snd_gaussianPairLaw (hV₁ i)]
  · intro i
    rw [show quadMonomial 2 = fun z : ℝ × ℝ => z.1 * z.1 from rfl,
      hmap i (fun z : ℝ × ℝ => z.1 * z.1) (measurable_fst.mul measurable_fst), hNlaw i,
      integral_fst_sq_gaussianPairLaw (hV₁ i)]
    ring
  · intro i
    rw [show quadMonomial 3 = fun z : ℝ × ℝ => z.1 * z.2 from rfl,
      hmap i (fun z : ℝ × ℝ => z.1 * z.2) (measurable_fst.mul measurable_snd), hNlaw i,
      integral_fst_mul_snd_gaussianPairLaw (hV₁ i) (hCS i)]
    ring
  · intro i
    rw [show quadMonomial 4 = fun z : ℝ × ℝ => z.2 * z.2 from rfl,
      hmap i (fun z : ℝ × ℝ => z.2 * z.2) (measurable_snd.mul measurable_snd), hNlaw i,
      integral_snd_sq_gaussianPairLaw (hV₁ i) (hV₂ i) (hCS i)]
    ring

end RMF
end HarperUnit40

/- Source: RMF.EulerProduct.RademacherLogField -/
section HarperUnit41
open Finset MeasureTheory ProbabilityTheory

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def localLogAdd (w : ℂ) (z : ℂ) : ℝ := Real.log ‖1 + z * w‖

lemma measurable_localLogAdd (w : ℂ) : Measurable (localLogAdd w) :=
  Real.measurable_log.comp (by fun_prop : Measurable fun z : ℂ => ‖1 + z * w‖)

lemma localLogAdd_eq_neg_localLog (w z : ℂ) : localLogAdd w z = -localLog (-w) z := by
  simp [localLogAdd, localLog, mul_neg, sub_neg_eq_add]

lemma abs_localLogAdd_le {w z : ℂ} {θ : ℝ} (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ θ) (hθ : θ < 1) :
    |localLogAdd w z| ≤ Real.log ((1 - θ)⁻¹) := by
  rw [localLogAdd_eq_neg_localLog, abs_neg]
  exact abs_localLog_le hz (by rwa [norm_neg]) hθ

lemma localLogAdd_eq (w : ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    localLogAdd w z = Real.log (1 + (2 * (z * w).re + ‖w‖ ^ 2)) / 2 := by
  rw [localLogAdd, show (1 : ℝ) + (2 * (z * w).re + ‖w‖ ^ 2)
      = 1 + 2 * (z * w).re + ‖w‖ ^ 2 by ring, ← norm_one_add_mul_sq_eq hz, Real.log_pow]
  push_cast
  ring

lemma localLogAdd_one (w : ℂ) :
    localLogAdd w 1 = Real.log (1 + (2 * w.re + ‖w‖ ^ 2)) / 2 := by
  rw [localLogAdd_eq w (by simp), one_mul]

lemma localLogAdd_neg_one (w : ℂ) :
    localLogAdd w (-1) = Real.log (1 + (-(2 * w.re) + ‖w‖ ^ 2)) / 2 := by
  have h : ((-1 : ℂ) * w).re = -w.re := by simp
  rw [localLogAdd_eq w (by simp), h, show 2 * -w.re = -(2 * w.re) by ring]

private lemma abs_log_one_add_sub_quadratic_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ 2 * |x| ^ 3 := by
  have h := abs_neg_log_one_sub_sub_le (w := -x) (by rwa [abs_neg])
  rw [show (1 : ℝ) - -x = 1 + x by ring,
    show -Real.log (1 + x) - (-x + (-x) ^ 2 / 2)
      = -(Real.log (1 + x) - (x - x ^ 2 / 2)) by ring, abs_neg, abs_neg] at h
  exact h

private lemma abs_two_mul_add_sq_le {a r : ℝ} (hr : 0 ≤ r) (har : |a| ≤ r) (hr5 : r ≤ 1 / 5) :
    |2 * a + r ^ 2| ≤ 11 / 5 * r ∧ |-(2 * a) + r ^ 2| ≤ 11 / 5 * r := by
  constructor
  · have h := abs_add_le (2 * a) (r ^ 2)
    rw [abs_mul, abs_two, abs_pow, abs_of_nonneg hr] at h
    nlinarith
  · have h := abs_add_le (-(2 * a)) (r ^ 2)
    rw [abs_neg, abs_mul, abs_two, abs_pow, abs_of_nonneg hr] at h
    nlinarith

private lemma abs_log_sub_quadratic_le_of_le {x r : ℝ} (hr : 0 ≤ r) (hx : |x| ≤ 11 / 5 * r)
    (hr5 : r ≤ 1 / 5) :
    |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ 22 * r ^ 3 := by
  have h := abs_log_one_add_sub_quadratic_le (x := x) (by nlinarith)
  have hc : |x| ^ 3 ≤ (11 / 5 * r) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hx 3
  nlinarith [pow_nonneg hr 3]

private lemma abs_log_diff_sub_le {a r : ℝ} (hr : 0 ≤ r) (har : |a| ≤ r) (hr5 : r ≤ 1 / 5) :
    |(Real.log (1 + (2 * a + r ^ 2)) - Real.log (1 + (-(2 * a) + r ^ 2))) / 2 - 2 * a|
      ≤ 24 * r ^ 3 := by
  obtain ⟨hxp, hxm⟩ := abs_two_mul_add_sq_le hr har hr5
  have hp := abs_log_sub_quadratic_le_of_le hr hxp hr5
  have hm := abs_log_sub_quadratic_le_of_le hr hxm hr5
  have hdrift : |2 * a * r ^ 2| ≤ 2 * r ^ 3 := by
    rw [abs_mul, abs_mul, abs_two, abs_pow, abs_of_nonneg hr]
    nlinarith
  rw [abs_le] at hp hm hdrift ⊢
  constructor <;> nlinarith [hp.1, hp.2, hm.1, hm.2, hdrift.1, hdrift.2]

private lemma abs_log_sum_sub_le {a r : ℝ} (hr : 0 ≤ r) (har : |a| ≤ r) (hr5 : r ≤ 1 / 5) :
    |(Real.log (1 + (2 * a + r ^ 2)) + Real.log (1 + (-(2 * a) + r ^ 2))) / 4
        - (r ^ 2 / 2 - a ^ 2)| ≤ 12 * r ^ 3 := by
  obtain ⟨hxp, hxm⟩ := abs_two_mul_add_sq_le hr har hr5
  have hp := abs_log_sub_quadratic_le_of_le hr hxp hr5
  have hm := abs_log_sub_quadratic_le_of_le hr hxm hr5
  have hquartic : r ^ 4 ≤ r ^ 3 / 5 := by nlinarith [pow_nonneg hr 3]
  have hq0 : (0 : ℝ) ≤ r ^ 4 := by positivity
  rw [abs_le] at hp hm ⊢
  constructor <;> nlinarith [hp.1, hp.2, hm.1, hm.2]

lemma abs_localLogAdd_diff_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 5) :
    |(localLogAdd w 1 - localLogAdd w (-1)) - 2 * w.re| ≤ 24 * ‖w‖ ^ 3 := by
  rw [localLogAdd_one, localLogAdd_neg_one,
    show Real.log (1 + (2 * w.re + ‖w‖ ^ 2)) / 2 - Real.log (1 + (-(2 * w.re) + ‖w‖ ^ 2)) / 2
      = (Real.log (1 + (2 * w.re + ‖w‖ ^ 2))
          - Real.log (1 + (-(2 * w.re) + ‖w‖ ^ 2))) / 2 by ring]
  exact abs_log_diff_sub_le (norm_nonneg w) (Complex.abs_re_le_norm w) hw

lemma abs_integral_localLogAdd_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 5) :
    |(∫ z, localLogAdd w z ∂rademacherLaw) - (‖w‖ ^ 2 / 2 - w.re ^ 2)| ≤ 12 * ‖w‖ ^ 3 := by
  rw [integral_rademacherLaw_eq, smul_eq_mul, localLogAdd_one, localLogAdd_neg_one,
    show (2 : ℝ)⁻¹ * (Real.log (1 + (2 * w.re + ‖w‖ ^ 2)) / 2
        + Real.log (1 + (-(2 * w.re) + ‖w‖ ^ 2)) / 2)
      = (Real.log (1 + (2 * w.re + ‖w‖ ^ 2))
          + Real.log (1 + (-(2 * w.re) + ‖w‖ ^ 2))) / 4 by ring]
  exact abs_log_sum_sub_le (norm_nonneg w) (Complex.abs_re_le_norm w) hw

lemma logNormEuler_ae_eq_sum_rademacher {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re) :
    logNormEuler (fun ω => squarefreeExtension fun p => X p ω) y s
      =ᵐ[μ] fun ω => ∑ p ∈ Nat.primesBelow y, localLogAdd ((p : ℂ) ^ (-s)) (X p ω) := by
  have hrmf : IsRademacherRMF (fun ω => squarefreeExtension fun p => X p ω) μ := hX.isRademacherRMF
  filter_upwards [ae_forall_norm_le_one hX norm_le_one_rademacherLaw y] with ω hnorm
  have hpos : ∀ p ∈ Nat.primesBelow y,
      (0 : ℝ) < ‖1 + (squarefreeExtension fun q => X q ω) p * (p : ℂ) ^ (-s)‖ := by
    intro p hp
    have hprime := Nat.prime_of_mem_primesBelow hp
    rw [squarefreeExtension_apply_prime _ hprime]
    have hw : ‖(p : ℂ) ^ (-s)‖ < 1 := norm_prime_cpow_neg_lt_one hprime hs
    have h := norm_sub_norm_le (1 : ℂ) (-(X p ω * (p : ℂ) ^ (-s)))
    rw [norm_one, norm_neg, norm_mul, sub_neg_eq_add] at h
    nlinarith [hnorm p hp, norm_nonneg (X p ω), norm_nonneg ((p : ℂ) ^ (-s))]
  rw [logNormEuler, hrmf.randomEulerProduct_eq y s ω, norm_prod,
    Real.log_prod fun p hp => (hpos p hp).ne']
  exact Finset.sum_congr rfl fun p hp => by
    rw [squarefreeExtension_apply_prime _ (Nat.prime_of_mem_primesBelow hp), localLogAdd]

lemma IsRademacherRMF.aemeasurable_logNormEuler {f : Ω → ArithmeticFunction ℂ}
    {μ : Measure Ω} (hf : IsRademacherRMF f μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re) :
    AEMeasurable (logNormEuler f y s) μ := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  refine AEMeasurable.congr ?_ (logNormEuler_ae_eq_sum_rademacher hX y hs).symm
  exact (Finset.measurable_sum _ fun p hp => (measurable_localLogAdd _).comp
    (hX.measurable p (Nat.prime_of_mem_primesBelow hp))).aemeasurable

lemma localMean_prime_eq {p : ℕ} (hp : p.Prime) (s : ℂ) :
    ‖(p : ℂ) ^ (-s)‖ ^ 2 / 2 - ((p : ℂ) ^ (-s)).re ^ 2
      = -((p : ℝ) ^ (-2 * s.re) * Real.cos (2 * (s.im * Real.log p)) / 2) := by
  have hsq : ((p : ℝ) ^ (-s.re)) ^ 2 = (p : ℝ) ^ (-2 * s.re) := by
    rw [rpow_neg_pow (by positivity : (0 : ℝ) ≤ (p : ℝ))]; norm_num
  rw [norm_prime_cpow_neg_sq hp, re_natCast_cpow_neg hp.pos, mul_pow, hsq,
    Real.cos_sq (s.im * Real.log p)]
  ring

lemma re_mul_re_prime_eq {p : ℕ} (hp : p.Prime) (s₁ s₂ : ℂ) :
    ((p : ℂ) ^ (-s₁)).re * ((p : ℂ) ^ (-s₂)).re
      = (p : ℝ) ^ (-(s₁.re + s₂.re))
        * (Real.cos ((s₁.im - s₂.im) * Real.log p)
            + Real.cos ((s₁.im + s₂.im) * Real.log p)) / 2 := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpow : (p : ℝ) ^ (-(s₁.re + s₂.re)) = (p : ℝ) ^ (-s₁.re) * (p : ℝ) ^ (-s₂.re) := by
    rw [show -(s₁.re + s₂.re) = -s₁.re + -s₂.re by ring, Real.rpow_add hp0]
  have hcos : Real.cos (s₁.im * Real.log p) * Real.cos (s₂.im * Real.log p)
      = (Real.cos ((s₁.im - s₂.im) * Real.log p)
          + Real.cos ((s₁.im + s₂.im) * Real.log p)) / 2 := by
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]
    ring
  rw [re_natCast_cpow_neg hp.pos, re_natCast_cpow_neg hp.pos, hpow]
  rw [show (p : ℝ) ^ (-s₁.re) * Real.cos (s₁.im * Real.log p)
        * ((p : ℝ) ^ (-s₂.re) * Real.cos (s₂.im * Real.log p))
      = (p : ℝ) ^ (-s₁.re) * (p : ℝ) ^ (-s₂.re)
        * (Real.cos (s₁.im * Real.log p) * Real.cos (s₂.im * Real.log p)) by ring, hcos]
  ring

end RMF
end HarperUnit41
