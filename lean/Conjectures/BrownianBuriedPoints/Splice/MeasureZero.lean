import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Data.ZMod.Basic

namespace Conjectures.BrownianBuriedPoints.SpliceAux

open MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise

abbrev F := ContinuousMap NNReal ℝ
abbrev Ω := F × F

noncomputable def X (f : Ω) (t : ℝ) : ℂ :=
  (f.1 t.toNNReal : ℂ) + (f.2 t.toNNReal : ℂ) * Complex.I

noncomputable def T (f : Ω) (u : ℝ) : Set ℂ :=
  X f '' Set.Icc 0 u

def K (S : Set ℂ) : Set ℂ :=
  S \ {x | ∃ y : ℂ, y ∉ S ∧ x ∈ frontier (connectedComponentIn Sᶜ y)}

lemma continuous_X (f : Ω) : Continuous (X f) := by
  unfold X
  fun_prop

lemma K_mono {S₁ S₂ : Set ℂ} (h : S₁ ⊆ S₂) : K S₁ ⊆ K S₂ := by
  intro x ⟨hx₁, hxK⟩
  refine ⟨h hx₁, ?_⟩
  rintro ⟨y, hy₂, hxf⟩
  have hy₁ : y ∉ S₁ := fun hy => hy₂ (h hy)
  apply hxK
  refine ⟨y, hy₁, ?_⟩
  have hsub : connectedComponentIn S₂ᶜ y ⊆ connectedComponentIn S₁ᶜ y :=
    connectedComponentIn_mono y (Set.compl_subset_compl.mpr h)
  refine ⟨closure_mono hsub hxf.1, ?_⟩
  intro hmem
  have := connectedComponentIn_subset S₁ᶜ y (interior_subset hmem)
  exact this hx₁

lemma conjunct1 (f : Ω) (c : ℝ) (C : Set ℂ) (a b : ℚ)
    (hac : (a : ℝ) < c) (hcb : c < (b : ℝ))
    (hdisj : Disjoint (X f '' Set.Icc (a : ℝ) b) (closure C)) :
    C ∩ (T f c ∩ (X f '' Set.Icc c 1)) = C ∩ (T f a ∩ (X f '' Set.Icc (b : ℝ) 1)) := by
  have hdisjC : Disjoint (X f '' Set.Icc (a : ℝ) b) C := hdisj.mono_right subset_closure
  ext x
  constructor
  · rintro ⟨hxC, ⟨s, ⟨hs0, hsc⟩, rfl⟩, ⟨t, ⟨hct, ht1⟩, htx⟩⟩
    refine ⟨hxC, ⟨s, ⟨hs0, ?_⟩, rfl⟩, ⟨t, ⟨?_, ht1⟩, htx⟩⟩
    · by_contra hsa
      have hsa' : (a : ℝ) < s := lt_of_not_ge hsa
      exact Set.disjoint_left.mp hdisjC ⟨s, ⟨hsa'.le, hsc.trans hcb.le⟩, rfl⟩ hxC
    · by_contra htb
      have htb' : t < (b : ℝ) := lt_of_not_ge htb
      exact Set.disjoint_left.mp hdisjC ⟨t, ⟨hac.le.trans hct, htb'.le⟩, htx⟩ hxC
  · rintro ⟨hxC, ⟨s, ⟨hs0, hsa⟩, rfl⟩, ⟨t, ⟨hbt, ht1⟩, htx⟩⟩
    exact ⟨hxC, ⟨s, ⟨hs0, hsa.trans hac.le⟩, rfl⟩, ⟨t, ⟨hcb.le.trans hbt, ht1⟩, htx⟩⟩

lemma conjunct4 (f : Ω) (Q : Set (ℝ × ℝ)) (hQ : Q.Countable) :
    ∀ᶠ z in ae (volume : Measure ℂ), ∀ p ∈ Q, X f p.1 ≠ X f p.2 + z := by
  have hzero : ∀ p : ℝ × ℝ, (volume : Measure ℂ) {z : ℂ | X f p.1 = X f p.2 + z} = 0 := by
    intro p
    have hset : {z : ℂ | X f p.1 = X f p.2 + z} = {X f p.1 - X f p.2} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro h; exact eq_sub_of_add_eq' h.symm
      · intro h; rw [h, add_sub_cancel]
    rw [hset]
    exact measure_singleton _
  have hunion : (volume : Measure ℂ) (⋃ p ∈ Q, {z : ℂ | X f p.1 = X f p.2 + z}) = 0 :=
    (measure_biUnion_null_iff hQ).mpr fun p _ => hzero p
  filter_upwards [compl_mem_ae_iff.mpr hunion] with z hz p hp heq
  exact hz (Set.mem_biUnion hp heq)

private lemma volume_image_sub_left (y : ℂ) (S : Set ℂ) :
    (volume : Measure ℂ) ((fun x : ℂ => y - x) '' S) = (volume : Measure ℂ) S := by
  have h : (fun x : ℂ => y - x) '' S = (fun z : ℂ => y - z) ⁻¹' S := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hz; exact ⟨y - z, hz, by ring⟩
  have hmp : MeasurePreserving (fun z : ℂ => y - z) (volume : Measure ℂ) volume := by
    have hcomp : (fun z : ℂ => y - z) = (fun z : ℂ => y + z) ∘ (fun z : ℂ => -z) := by
      ext z; simp [sub_eq_add_neg]
    rw [hcomp]
    exact (measurePreserving_add_left (volume : Measure ℂ) y).comp
      (Measure.measurePreserving_neg (volume : Measure ℂ))
  rw [h, hmp.measure_preimage_emb (MeasurableEquiv.subLeft y).measurableEmbedding]

private lemma volume_image_add_left (y : ℂ) (S : Set ℂ) :
    (volume : Measure ℂ) ((fun x : ℂ => y + x) '' S) = (volume : Measure ℂ) S := by
  have h : (fun x : ℂ => y + x) '' S = (fun z : ℂ => (-y) + z) ⁻¹' S := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hz; exact ⟨-y + z, hz, by ring⟩
  have hmp : MeasurePreserving (fun z : ℂ => (-y) + z) (volume : Measure ℂ) volume :=
    measurePreserving_add_left (volume : Measure ℂ) (-y)
  rw [h, hmp.measure_preimage_emb (MeasurableEquiv.addLeft (-y)).measurableEmbedding]

private lemma volume_image_smul_real (r : ℝ) (S : Set ℂ) :
    (volume : Measure ℂ) ((fun x : ℂ => (r : ℂ) * x) '' S) =
      ENNReal.ofReal (|r| ^ 2) * (volume : Measure ℂ) S := by
  have heq : (fun x : ℂ => (r : ℂ) * x) '' S = r • S := by
    ext z
    simp only [Set.mem_image, Set.mem_smul_set, Complex.real_smul]
  rw [heq, Measure.addHaar_smul]
  have hdim : Module.finrank ℝ ℂ = 2 := by
    rw [Complex.equivRealProdCLM.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]
  rw [hdim, abs_pow]

lemma conjunct5_of_volume_zero (f : Ω) (b : ℚ) (hb0 : 0 ≤ (b : ℝ))
    (hvol : (volume : Measure ℂ) (T f 1) = 0)
    (B : Set ℂ) (hB : B.Countable) :
    ∀ᶠ z in ae (volume : Measure ℂ),
      Disjoint B ((fun x : ℂ => x + z) '' (X f '' Set.Icc (b : ℝ) 1)) := by
  set V := X f '' Set.Icc (b : ℝ) 1
  have hVsub : V ⊆ T f 1 := Set.image_mono (fun t ht => ⟨hb0.trans ht.1, ht.2⟩)
  have hVvol : (volume : Measure ℂ) V = 0 := measure_mono_null hVsub hvol
  have hzero : ∀ y : ℂ, (volume : Measure ℂ) {z : ℂ | y ∈ (fun x : ℂ => x + z) '' V} = 0 := by
    intro y
    have hset : {z : ℂ | y ∈ (fun x : ℂ => x + z) '' V} = (fun x : ℂ => y - x) '' V := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨x, hxV, hxz⟩
        exact ⟨x, hxV, (eq_sub_of_add_eq' hxz).symm⟩
      · rintro ⟨x, hxV, hxz⟩
        exact ⟨x, hxV, by rw [← hxz]; ring⟩
    rw [hset, volume_image_sub_left, hVvol]
  have hunion : (volume : Measure ℂ) (⋃ y ∈ B, {z : ℂ | y ∈ (fun x : ℂ => x + z) '' V}) = 0 :=
    (measure_biUnion_null_iff hB).mpr fun y _ => hzero y
  filter_upwards [compl_mem_ae_iff.mpr hunion] with z hz
  rw [Set.disjoint_left]
  intro y hyB hyV
  exact hz (Set.mem_biUnion hyB hyV)

/-! ### Uniqueness of Wiener measure on `C(NNReal, ℝ)` and scaling/shift invariance -/

private lemma measurableSpace_F_eq_comap :
    (inferInstance : MeasurableSpace F) =
      MeasurableSpace.comap (fun (f : F) (t : ℝ≥0) => f t) MeasurableSpace.pi := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  simp [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
    Function.comp_def]

private lemma measure_eq_of_isPreBrownianReal {P₁ P₂ : Measure F}
    (h₁ : IsPreBrownianReal (fun t (x : F) => x t) P₁)
    (h₂ : IsPreBrownianReal (fun t (x : F) => x t) P₂) :
    P₁ = P₂ := by
  let e : F → (NNReal → ℝ) := fun f t => f t
  have he_meas : Measurable e := Measurable.of_eval fun t => ContinuousMap.measurable_eval t
  have hlim₁ : IsProjectiveLimit (P₁.map e) BrownianReal.projectiveFamily := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict I) he_meas]
    exact (h₁.hasLaw I).map_eq
  have hlim₂ : IsProjectiveLimit (P₂.map e) BrownianReal.projectiveFamily := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict I) he_meas]
    exact (h₂.hasLaw I).map_eq
  have hmap : P₁.map e = P₂.map e := hlim₁.unique hlim₂
  ext s hs
  have hs' : MeasurableSet[MeasurableSpace.comap e MeasurableSpace.pi] s :=
    measurableSpace_F_eq_comap ▸ hs
  rcases hs' with ⟨t, ht, rfl⟩
  rw [← Measure.map_apply he_meas ht, ← Measure.map_apply he_meas ht, hmap]

private noncomputable def scaleMap (c : ℝ≥0) : F → F :=
  fun f => ⟨fun t => (Real.sqrt c)⁻¹ * f (c * t), by fun_prop⟩

private lemma measurable_scaleMap (c : ℝ≥0) : Measurable (scaleMap c) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  show Measurable (fun f : F => (Real.sqrt c)⁻¹ * f (c * t))
  exact (ContinuousMap.measurable_eval (c * t)).const_mul _

private lemma measurePreserving_scaleMap {P : Measure F}
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) {c : ℝ≥0} (hc : c ≠ 0) :
    MeasurePreserving (scaleMap c) P P := by
  refine ⟨measurable_scaleMap c, ?_⟩
  refine measure_eq_of_isPreBrownianReal ?_ hB
  refine ⟨fun I => ?_⟩
  have hsmul := (hB.smul hc).hasLaw I
  have hm : Measurable (fun (x : F) => I.restrict (fun t => x t)) :=
    (Finset.measurable_restrict I).comp (Measurable.of_eval fun t => ContinuousMap.measurable_eval t)
  refine ⟨hm.aemeasurable, ?_⟩
  rw [Measure.map_map hm (measurable_scaleMap c)]
  exact hsmul.map_eq

private noncomputable def shiftMap (t₀ : ℝ≥0) : F → F :=
  fun f => ⟨fun t => f (t₀ + t) - f t₀, by fun_prop⟩

private lemma measurable_shiftMap (t₀ : ℝ≥0) : Measurable (shiftMap t₀) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  show Measurable (fun f : F => f (t₀ + t) - f t₀)
  exact (ContinuousMap.measurable_eval (t₀ + t)).sub (ContinuousMap.measurable_eval t₀)

private lemma measurePreserving_shiftMap {P : Measure F}
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (t₀ : ℝ≥0) :
    MeasurePreserving (shiftMap t₀) P P := by
  refine ⟨measurable_shiftMap t₀, ?_⟩
  refine measure_eq_of_isPreBrownianReal ?_ hB
  refine ⟨fun I => ?_⟩
  have hsh := (hB.shift t₀).hasLaw I
  have hm : Measurable (fun (x : F) => I.restrict (fun t => x t)) :=
    (Finset.measurable_restrict I).comp (Measurable.of_eval fun t => ContinuousMap.measurable_eval t)
  refine ⟨hm.aemeasurable, ?_⟩
  rw [Measure.map_map hm (measurable_shiftMap t₀)]
  exact hsh.map_eq

private noncomputable def stopMap (t₀ : ℝ≥0) : F → F :=
  fun f => ⟨fun t => f (min t t₀), by fun_prop⟩

private lemma measurable_stopMap (t₀ : ℝ≥0) : Measurable (stopMap t₀) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  exact ContinuousMap.measurable_eval (min t t₀)

/-! ### Joint measurability of Brownian trace and its Lebesgue measure -/

private lemma measurable_X_eval (t : ℝ) : Measurable (fun f : Ω => X f t) := by
  unfold X
  have h1 : Measurable (fun f : Ω => f.1 t.toNNReal) :=
    (ContinuousMap.measurable_eval t.toNNReal).comp measurable_fst
  have h2 : Measurable (fun f : Ω => f.2 t.toNNReal) :=
    (ContinuousMap.measurable_eval t.toNNReal).comp measurable_snd
  exact (Complex.continuous_ofReal.measurable.comp h1).add
    ((Complex.continuous_ofReal.measurable.comp h2).mul_const Complex.I)

private lemma measurableSet_trace_Icc (a b : ℝ) (hab : a ≤ b) :
    MeasurableSet {p : Ω × ℂ | p.2 ∈ X p.1 '' Set.Icc a b} := by
  let clamp : ℚ → ℝ := fun q => min b (max a (q : ℝ))
  have hclamp_mem : ∀ q : ℚ, clamp q ∈ Set.Icc a b := fun q =>
    ⟨le_min hab (le_max_left a _), min_le_left b _⟩
  have heq : {p : Ω × ℂ | p.2 ∈ X p.1 '' Set.Icc a b} =
      ⋂ n : ℕ, ⋃ q : ℚ, {p : Ω × ℂ | dist (X p.1 (clamp q)) p.2 < (1 : ℝ) / (n + 1)} := by
    ext ⟨f, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht, rfl⟩ n
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      have hcont := (continuous_X f).continuousAt (x := t)
      rw [Metric.continuousAt_iff] at hcont
      rcases hcont _ hpos with ⟨δ, hδ, hball⟩
      rcases exists_rat_btwn (sub_lt_self t hδ) with ⟨q, hq1, hq2⟩
      refine ⟨q, hball ?_⟩
      rw [Real.dist_eq, abs_lt]
      have h1 : a ≤ t := ht.1
      have h2 : t ≤ b := ht.2
      have hq3 : t - δ < clamp q := by
        dsimp [clamp]
        exact lt_min (by linarith) (lt_max_of_lt_right hq1)
      have hq4 : clamp q ≤ t := by
        dsimp [clamp]
        exact (min_le_right _ _).trans (max_le h1 hq2.le)
      constructor <;> linarith
    · intro h
      have hclosed : IsClosed (X f '' Set.Icc a b) :=
        (isCompact_Icc.image (continuous_X f)).isClosed
      rw [← hclosed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      rcases exists_nat_one_div_lt hε with ⟨n, hn⟩
      rcases h n with ⟨q, hq⟩
      exact ⟨X f (clamp q), ⟨clamp q, hclamp_mem q, rfl⟩,
        by rw [dist_comm]; exact hq.trans hn⟩
  rw [heq]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => ?_
  have hm : Measurable (fun p : Ω × ℂ => dist (X p.1 (clamp q)) p.2) :=
    ((measurable_X_eval (clamp q)).comp measurable_fst).dist measurable_snd
  exact measurableSet_lt hm measurable_const

private lemma measurable_volume_trace_Icc (a b : ℝ) (hab : a ≤ b) :
    Measurable (fun f : Ω => (volume : Measure ℂ) (X f '' Set.Icc a b)) := by
  have h : Measurable (Set.indicator {p : Ω × ℂ | p.2 ∈ X p.1 '' Set.Icc a b}
      (1 : Ω × ℂ → ℝ≥0∞)) :=
    measurable_const.indicator (measurableSet_trace_Icc a b hab)
  have h' : Measurable (fun f : Ω => ∫⁻ z : ℂ,
      Set.indicator {p : Ω × ℂ | p.2 ∈ X p.1 '' Set.Icc a b} (1 : Ω × ℂ → ℝ≥0∞) (f, z) ∂volume) :=
    h.lintegral_prod_right'
  have hfun : (fun f : Ω => ∫⁻ z : ℂ,
      Set.indicator {p : Ω × ℂ | p.2 ∈ X p.1 '' Set.Icc a b} (1 : Ω × ℂ → ℝ≥0∞) (f, z) ∂volume) =
      (fun f : Ω => (volume : Measure ℂ) (X f '' Set.Icc a b)) := by
    ext f
    have hslice : (fun z : ℂ => Set.indicator {p : Ω × ℂ | p.2 ∈ X p.1 '' Set.Icc a b}
        (1 : Ω × ℂ → ℝ≥0∞) (f, z)) =
        Set.indicator (X f '' Set.Icc a b) (1 : ℂ → ℝ≥0∞) := by
      ext z; simp [Set.indicator]
    rw [hslice, lintegral_indicator_one]
    exact (isCompact_Icc.image (continuous_X f)).measurableSet
  rwa [hfun] at h'

/-! ### Finiteness of expected 2D Lebesgue measure of Brownian trace -/

private noncomputable def dyadicMax (k : ℕ) (ω : F) : ℝ≥0∞ :=
  ⨆ j : Fin (2 ^ k),
    ‖ω (((j.1 + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k) - ω ((j.1 : ℝ≥0) / (2 : ℝ≥0) ^ k)‖ₑ

private noncomputable def dyadicSum (ω : F) : ℝ≥0∞ :=
  ∑' k : ℕ, dyadicMax k ω

private lemma measurable_dyadicMax (k : ℕ) : Measurable (dyadicMax k) := by
  unfold dyadicMax
  refine Measurable.iSup fun j => ?_
  exact ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).eNorm

private lemma measurable_dyadicSum : Measurable dyadicSum := by
  have heq : dyadicSum = fun ω => ⨆ n : ℕ, ∑ k ∈ Finset.range n, dyadicMax k ω := by
    ext ω; exact ENNReal.tsum_eq_iSup_nat
  rw [heq]
  exact Measurable.iSup fun n => Finset.measurable_sum _ fun k _ => measurable_dyadicMax k

private lemma dyadic_bound_aux (ω : F) (h0 : ω 0 = 0) :
    ∀ n : ℕ, ∀ m : ℕ, m ≤ 2 ^ n →
      ‖ω ((m : ℝ≥0) / (2 : ℝ≥0) ^ n)‖ₑ ≤ ∑ k ∈ Finset.range (n + 1), dyadicMax k ω := by
  intro n
  induction n with
  | zero =>
    intro m hm
    have hm' : m = 0 ∨ m = 1 := by omega
    rcases hm' with rfl | rfl
    · simp [h0]
    · simp only [pow_zero, div_one, Nat.cast_one]
      have h1 : ω 1 = ω 1 - ω 0 := by rw [h0, sub_zero]
      rw [h1]
      unfold dyadicMax
      have hle := le_iSup (fun j : Fin (2 ^ 0) =>
        ‖ω (((j.1 + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 0) - ω ((j.1 : ℝ≥0) / (2 : ℝ≥0) ^ 0)‖ₑ) ⟨0, by norm_num⟩
      simp at hle ⊢
  | succ n ih =>
    intro m hm
    rw [Finset.sum_range_succ]
    set q := m / 2
    have hq : q ≤ 2 ^ n := by omega
    by_cases hpar : m % 2 = 0
    · have hdiv : (m : ℝ≥0) / (2 : ℝ≥0) ^ (n + 1) = (q : ℝ≥0) / (2 : ℝ≥0) ^ n := by
        have hm2 : m = 2 * q := by omega
        rw [hm2, pow_succ', Nat.cast_mul, Nat.cast_ofNat, mul_div_mul_left _ _ (by norm_num : (2 : ℝ≥0) ≠ 0)]
      rw [hdiv]
      exact (ih q hq).trans le_self_add
    · have hm2 : m = 2 * q + 1 := by omega
      have h2q : 2 * q < 2 ^ (n + 1) := by omega
      have hdiv : ((2 * q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n + 1) = (q : ℝ≥0) / (2 : ℝ≥0) ^ n := by
        rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, mul_div_mul_left _ _ (by norm_num : (2 : ℝ≥0) ≠ 0)]
      have htri : ‖ω ((m : ℝ≥0) / (2 : ℝ≥0) ^ (n + 1))‖ₑ ≤
          ‖ω (((2 * q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n + 1))‖ₑ +
            ‖ω ((m : ℝ≥0) / (2 : ℝ≥0) ^ (n + 1)) -
              ω (((2 * q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n + 1))‖ₑ := by
        calc ‖ω ((m : ℝ≥0) / (2 : ℝ≥0) ^ (n + 1))‖ₑ
            = ‖ω (((2 * q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n + 1)) +
                (ω ((m : ℝ≥0) / (2 : ℝ≥0) ^ (n + 1)) -
                  ω (((2 * q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n + 1)))‖ₑ := by ring_nf
          _ ≤ _ := eNorm_add_le _ _
      refine htri.trans (add_le_add ?_ ?_)
      · rw [hdiv]; exact ih q hq
      · unfold dyadicMax
        have hle := le_iSup (fun j : Fin (2 ^ (n + 1)) =>
          ‖ω (((j.1 + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n + 1)) -
            ω ((j.1 : ℝ≥0) / (2 : ℝ≥0) ^ (n + 1))‖ₑ) ⟨2 * q, h2q⟩
        simpa [hm2] using hle

private lemma enorm_le_dyadicSum (ω : F) (h0 : ω 0 = 0) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖ω t.toNNReal‖ₑ ≤ dyadicSum ω := by
  have hbound : ∀ n : ℕ, ‖ω ((Nat.floor (t * (2 : ℝ) ^ n) : ℝ≥0) / (2 : ℝ≥0) ^ n)‖ₑ ≤ dyadicSum ω := by
    intro n
    have hm : Nat.floor (t * (2 : ℝ) ^ n) ≤ 2 ^ n := by
      refine Nat.floor_le_of_le ?_
      have : t * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n := by gcongr; exact ht.2
      simpa using this
    exact (dyadic_bound_aux ω h0 n _ hm).trans (sum_le_tsum (Finset.range (n + 1)))
  have hseq : Filter.Tendsto (fun n : ℕ => ((Nat.floor (t * (2 : ℝ) ^ n) : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0))
      Filter.atTop (𝓝 t.toNNReal) := by
    rw [← NNReal.tendsto_coe]
    have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
    rw [hcoe, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (g := fun n : ℕ => ((1 : ℝ) / 2) ^ n) ?_ ?_
    · intro n
      simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat,
        Real.norm_eq_abs, one_div, inv_pow]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h1 : (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) ≤ t * (2 : ℝ) ^ n :=
        Nat.floor_le (mul_nonneg ht.1 hpos.le)
      have h2 : t * (2 : ℝ) ^ n - 1 < (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) := by
        linarith [Nat.lt_floor_add_one (t * (2 : ℝ) ^ n)]
      have h3 : (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n ≤ t :=
        (div_le_iff₀ hpos).mpr h1
      have h4 : t - ((2 : ℝ) ^ n)⁻¹ < (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n := by
        rw [lt_div_iff₀ hpos, sub_mul, inv_mul_cancel₀ hpos.ne']
        exact h2
      rw [abs_le]
      constructor <;> linarith
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hcont : Filter.Tendsto (fun n : ℕ => ‖ω ((Nat.floor (t * (2 : ℝ) ^ n) : ℝ≥0) / (2 : ℝ≥0) ^ n)‖ₑ)
      Filter.atTop (𝓝 ‖ω t.toNNReal‖ₑ) :=
    (continuous_eNorm.comp ω.continuous).continuousAt.tendsto.comp hseq
  exact le_of_tendsto hcont (Filter.Eventually.of_forall hbound)

private lemma lintegral_fourth_gaussianReal (v : ℝ≥0) :
    ∫⁻ x : ℝ, ‖x‖ₑ ^ 4 ∂(gaussianReal 0 v) =
      (v : ℝ≥0∞) ^ 2 * ∫⁻ x : ℝ, ‖x‖ₑ ^ 4 ∂(gaussianReal 0 1) := by
  have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun x : ℝ => Real.sqrt v * x) := by
    rw [gaussianReal_map_const_mul]
    simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
  rw [hmap, lintegral_map (by fun_prop) (by fun_prop)]
  have hmul : ∀ x : ℝ, ‖Real.sqrt v * x‖ₑ ^ 4 = (v : ℝ≥0∞) ^ 2 * ‖x‖ₑ ^ 4 := by
    intro x
    rw [eNorm_mul, mul_pow]
    congr 1
    rw [Real.eNorm_eq_ofReal (Real.sqrt_nonneg v), ← ENNReal.ofReal_pow (Real.sqrt_nonneg v)]
    have h4 : (Real.sqrt (v : ℝ)) ^ 4 = ((v : ℝ) ^ 2) := by
      have : (Real.sqrt (v : ℝ)) ^ 2 = (v : ℝ) := Real.sq_sqrt (NNReal.coe_nonneg v)
      calc (Real.sqrt (v : ℝ)) ^ 4 = ((Real.sqrt (v : ℝ)) ^ 2) ^ 2 := by ring
        _ = (v : ℝ) ^ 2 := by rw [this]
    rw [h4, ENNReal.ofReal_pow (NNReal.coe_nonneg v), ENNReal.ofReal_coe_nnreal]
  simp_rw [hmul]
  rw [lintegral_const_mul _ (by fun_prop)]

private lemma lintegral_fourth_gaussianReal_one_lt_top :
    ∫⁻ x : ℝ, ‖x‖ₑ ^ 4 ∂(gaussianReal 0 1) < ⊤ := by
  have hmem : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 1) := memLp_id_gaussianReal 4
  have hlt := hmem.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hmem.aestronglyMeasurable] at hlt
  simp only [ENNReal.toReal_ofNat, id_eq] at hlt
  have hpos : (0 : ℝ) < (1 : ℝ) / 4 := by norm_num
  by_contra h
  rw [not_lt, top_le_iff] at h
  have h4 : ∀ x : ℝ, ‖x‖ₑ ^ (4 : ℝ) = ‖x‖ₑ ^ (4 : ℕ) := fun x => ENNReal.rpow_natCast _ 4
  simp_rw [h4] at hlt
  rw [h, ENNReal.top_rpow_of_pos hpos] at hlt
  exact lt_irrefl _ hlt

private lemma lintegral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : Measurable (f i) := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, Measurable (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [lintegral_add_left hfi, ih hfs]

private lemma lintegral_dyadicSum_lt_top {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) :
    ∫⁻ ω, dyadicSum ω ∂P < ⊤ := by
  unfold dyadicSum
  rw [lintegral_tsum (fun k => (measurable_dyadicMax k).aemeasurable)]
  set C := ∫⁻ x : ℝ, ‖x‖ₑ ^ 4 ∂(gaussianReal 0 1)
  have hC : C < ⊤ := lintegral_fourth_gaussianReal_one_lt_top
  set r : ℝ≥0∞ := (7 : ℝ≥0∞) / 8
  have hr_ne0 : r ≠ 0 := ENNReal.div_ne_zero.mpr ⟨by norm_num, by norm_num⟩
  have hr_ne_top : r ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hterm : ∀ k : ℕ, ∫⁻ ω, dyadicMax k ω ∂P ≤
      r ^ k + C * ((256 : ℝ≥0∞) / 343) ^ k := by
    intro k
    have hpt : ∀ ω : F, dyadicMax k ω ≤
        r ^ k + (r ^ k)⁻¹ ^ 3 * ∑ j : Fin (2 ^ k),
          ‖ω (((j.1 + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k) - ω ((j.1 : ℝ≥0) / (2 : ℝ≥0) ^ k)‖ₑ ^ 4 := by
      intro ω
      refine iSup_le fun j => ?_
      set x := ‖ω (((j.1 + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k) - ω ((j.1 : ℝ≥0) / (2 : ℝ≥0) ^ k)‖ₑ
      have h1 : x ≤ r ^ k + (r ^ k)⁻¹ ^ 3 * x ^ 4 := by
        by_cases hx : x ≤ r ^ k
        · exact hx.trans le_self_add
        · push Not at hx
          refine le_trans ?_ le_add_self
          have hpow : (r ^ k) ^ 3 ≤ x ^ 3 := pow_le_pow_left' hx.le 3
          have hmul : (r ^ k) ^ 3 * x ≤ x ^ 4 := by
            calc (r ^ k) ^ 3 * x ≤ x ^ 3 * x := by gcongr
              _ = x ^ 4 := by ring
          calc x = 1 * x := (one_mul x).symm
            _ = ((r ^ k)⁻¹ ^ 3 * (r ^ k) ^ 3) * x := by
                rw [← mul_pow, ENNReal.inv_mul_cancel (pow_ne_zero k hr_ne0) (ENNReal.pow_ne_top hr_ne_top), one_pow]
            _ = (r ^ k)⁻¹ ^ 3 * ((r ^ k) ^ 3 * x) := by ring
            _ ≤ (r ^ k)⁻¹ ^ 3 * x ^ 4 := by gcongr
      refine h1.trans (add_le_add_right ?_ _)
      gcongr
      exact Finset.single_le_sum (f := fun i : Fin (2 ^ k) =>
        ‖ω (((i.1 + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k) - ω ((i.1 : ℝ≥0) / (2 : ℝ≥0) ^ k)‖ₑ ^ 4)
        (fun _ _ => zero_le) (Finset.mem_univ j)
    have hmeas_j : ∀ j : Fin (2 ^ k), Measurable (fun ω : F =>
        ‖ω (((j.1 + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k) - ω ((j.1 : ℝ≥0) / (2 : ℝ≥0) ^ k)‖ₑ ^ 4) := fun j =>
      (((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).eNorm).pow_const 4
    have hmeas_sum : Measurable (fun ω : F => ∑ j : Fin (2 ^ k),
        ‖ω (((j.1 + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k) - ω ((j.1 : ℝ≥0) / (2 : ℝ≥0) ^ k)‖ₑ ^ 4) :=
      Finset.measurable_sum _ fun j _ => hmeas_j j
    calc ∫⁻ ω, dyadicMax k ω ∂P
        ≤ ∫⁻ ω, (r ^ k + (r ^ k)⁻¹ ^ 3 * ∑ j : Fin (2 ^ k),
            ‖ω (((j.1 + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k) - ω ((j.1 : ℝ≥0) / (2 : ℝ≥0) ^ k)‖ₑ ^ 4) ∂P :=
          lintegral_mono hpt
      _ = r ^ k + (r ^ k)⁻¹ ^ 3 * ∑ j : Fin (2 ^ k),
            ∫⁻ ω, ‖ω (((j.1 + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k) -
              ω ((j.1 : ℝ≥0) / (2 : ℝ≥0) ^ k)‖ₑ ^ 4 ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ hmeas_sum,
            lintegral_finset_sum_aux P Finset.univ _ fun j _ => hmeas_j j]
      _ = r ^ k + (r ^ k)⁻¹ ^ 3 * ((2 ^ k : ℕ) * (((2 : ℝ≥0∞)⁻¹ ^ k) ^ 2 * C)) := by
          congr 2
          rw [Finset.sum_eq_card_nsmul (b := ((2 : ℝ≥0∞)⁻¹ ^ k) ^ 2 * C)]
          · simp
          · intro j _
            set t1 : ℝ≥0 := ((j.1 + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k
            set t0 : ℝ≥0 := (j.1 : ℝ≥0) / (2 : ℝ≥0) ^ k
            have hlaw := hB.hasLaw_sub t1 t0
            have hdist : nndist t1.1 t0.1 = (1 : ℝ≥0) / (2 : ℝ≥0) ^ k := by
              apply NNReal.eq
              rw [coe_nndist, Real.dist_eq]
              change |(t1 : ℝ) - (t0 : ℝ)| = ((1 : ℝ≥0) / (2 : ℝ≥0) ^ k : ℝ)
              dsimp only [t1, t0]
              push_cast
              rw [← sub_div, add_sub_cancel_left, abs_of_nonneg (by positivity)]
            have hlaw' : HasLaw (fun x : F => x t1 - x t0)
                (gaussianReal 0 ((1 : ℝ≥0) / (2 : ℝ≥0) ^ k)) P := by
              convert hlaw using 2
              exact hdist.symm
            have hint : ∫⁻ ω, ‖ω t1 - ω t0‖ₑ ^ 4 ∂P =
                ∫⁻ x : ℝ, ‖x‖ₑ ^ 4 ∂(gaussianReal 0 ((1 : ℝ≥0) / (2 : ℝ≥0) ^ k)) := by
              have hmd : Measurable (fun x : F => x t1 - x t0) :=
                (ContinuousMap.measurable_eval t1).sub (ContinuousMap.measurable_eval t0)
              have hm4 : Measurable (fun x : ℝ => ‖x‖ₑ ^ 4) := measurable_id.eNorm.pow_const 4
              rw [← hlaw'.map_eq, lintegral_map hm4 hmd]
            rw [hint, lintegral_fourth_gaussianReal]
            have hcoe : (((1 : ℝ≥0) / (2 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ ^ k := by
              rw [one_div, ENNReal.coe_inv (by positivity), ENNReal.coe_pow, ENNReal.coe_ofNat,
                ENNReal.inv_pow]
            rw [hcoe]
      _ = r ^ k + C * ((256 : ℝ≥0∞) / 343) ^ k := by
          congr 1
          have hstep : (r ^ k)⁻¹ ^ 3 * ((2 ^ k : ℕ) * (((2 : ℝ≥0∞)⁻¹ ^ k) ^ 2 * C)) =
              C * (((r⁻¹ ^ 3) * (2 : ℝ≥0∞)⁻¹) ^ k) := by
            have h2 : ((2 ^ k : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ k := by norm_cast
            rw [h2]
            have h3 : (2 : ℝ≥0∞) ^ k * (((2 : ℝ≥0∞)⁻¹) ^ k) ^ 2 = ((2 : ℝ≥0∞)⁻¹) ^ k := by
              calc (2 : ℝ≥0∞) ^ k * (((2 : ℝ≥0∞)⁻¹) ^ k) ^ 2
                  = ((2 : ℝ≥0∞) ^ k * ((2 : ℝ≥0∞)⁻¹) ^ k) * ((2 : ℝ≥0∞)⁻¹) ^ k := by ring
                _ = 1 * ((2 : ℝ≥0∞)⁻¹) ^ k := by
                    rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
                _ = ((2 : ℝ≥0∞)⁻¹) ^ k := one_mul _
            have h4 : (r ^ k)⁻¹ ^ 3 = (r⁻¹ ^ 3) ^ k := by
              rw [ENNReal.inv_pow, ← pow_mul, mul_comm k 3, pow_mul]
            rw [h4, mul_pow]
            calc (r⁻¹ ^ 3) ^ k * ((2 : ℝ≥0∞) ^ k * (((2 : ℝ≥0∞)⁻¹ ^ k) ^ 2 * C))
                = (r⁻¹ ^ 3) ^ k * (((2 : ℝ≥0∞) ^ k * ((2 : ℝ≥0∞)⁻¹ ^ k) ^ 2) * C) := by ring
              _ = (r⁻¹ ^ 3) ^ k * (((2 : ℝ≥0∞)⁻¹) ^ k * C) := by rw [h3]
              _ = C * ((r⁻¹ ^ 3) ^ k * ((2 : ℝ≥0∞)⁻¹) ^ k) := by ring
          rw [hstep]
          congr 2
          have hbase : r⁻¹ ^ 3 * (2 : ℝ≥0∞)⁻¹ = (256 : ℝ≥0∞) / 343 := by
            change ((7 / 8 : ℝ≥0∞)⁻¹) ^ 3 * (2 : ℝ≥0∞)⁻¹ = (256 : ℝ≥0∞) / 343
            rw [ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]
            rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_pow, ← ENNReal.inv_pow]
            have h8 : (8 : ℝ≥0∞) ^ 3 = 512 := by norm_num
            have h7 : (7 : ℝ≥0∞) ^ 3 = 343 := by norm_num
            rw [h8, h7]
            have h512 : (512 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 256 := by
              rw [show (512 : ℝ≥0∞) = 256 * 2 by norm_num, mul_assoc,
                ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
            calc (343 : ℝ≥0∞)⁻¹ * 512 * (2 : ℝ≥0∞)⁻¹
                = (343 : ℝ≥0∞)⁻¹ * (512 * (2 : ℝ≥0∞)⁻¹) := by ring
              _ = (343 : ℝ≥0∞)⁻¹ * 256 := by rw [h512]
          exact hbase
  calc ∑' k : ℕ, ∫⁻ ω, dyadicMax k ω ∂P
      ≤ ∑' k : ℕ, (r ^ k + C * ((256 : ℝ≥0∞) / 343) ^ k) := tsum_le_tsum hterm
    _ = (∑' k : ℕ, r ^ k) + C * (∑' k : ℕ, ((256 : ℝ≥0∞) / 343) ^ k) := by
        rw [tsum_add, ENNReal.tsum_mul_left]
    _ < ⊤ := by
        refine ENNReal.add_lt_top.mpr ⟨?_, ENNReal.mul_lt_top hC ?_⟩
        · rw [ENNReal.tsum_geometric]
          refine ENNReal.inv_lt_top.mpr ?_
          rw [pos_iff_ne_zero]
          intro h0
          have hle : (1 : ℝ≥0∞) ≤ r := tsub_eq_zero_iff_le.mp h0
          have hlt : r < 1 := by
            show (7 : ℝ≥0∞) / 8 < 1
            rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
            norm_num
          exact not_le_of_gt hlt hle
        · rw [ENNReal.tsum_geometric]
          refine ENNReal.inv_lt_top.mpr ?_
          rw [pos_iff_ne_zero]
          intro h0
          have hle : (1 : ℝ≥0∞) ≤ (256 : ℝ≥0∞) / 343 := tsub_eq_zero_iff_le.mp h0
          have hlt : (256 : ℝ≥0∞) / 343 < 1 := by
            rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
            norm_num
          exact not_le_of_gt hlt hle

private lemma lintegral_volume_T_one_lt_top {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) :
    ∫⁻ f, (volume : Measure ℂ) (T f 1) ∂(P.prod P) < ⊤ := by
  have hfin : ∀ᵐ ω ∂P, dyadicSum ω < ⊤ :=
    ae_lt_top measurable_dyadicSum (lintegral_dyadicSum_lt_top hB).ne
  have h0 : ∀ᵐ f ∂(P.prod P), (f.1 0 = 0 ∧ f.2 0 = 0) ∧ (dyadicSum f.1 ≠ ⊤ ∧ dyadicSum f.2 ≠ ⊤) := by
    have h1 := hB.eval_zero_ae_eq_zero
    have hf1 : ∀ᵐ f ∂(P.prod P), f.1 0 = 0 := Measure.quasiMeasurePreserving_fst.ae h1
    have hf2 : ∀ᵐ f ∂(P.prod P), f.2 0 = 0 := Measure.quasiMeasurePreserving_snd.ae h1
    have hlt1 : ∀ᵐ f ∂(P.prod P), dyadicSum f.1 < ⊤ := Measure.quasiMeasurePreserving_fst.ae hfin
    have hlt2 : ∀ᵐ f ∂(P.prod P), dyadicSum f.2 < ⊤ := Measure.quasiMeasurePreserving_snd.ae hfin
    filter_upwards [hf1, hf2, hlt1, hlt2] with f a b c d using ⟨⟨a, b⟩, ⟨c.ne, d.ne⟩⟩
  have hle : ∀ᵐ f ∂(P.prod P), (volume : Measure ℂ) (T f 1) ≤
      (2 * dyadicSum f.1) * (2 * dyadicSum f.2) := by
    filter_upwards [h0] with f ⟨⟨hf1, hf2⟩, ⟨h1, h2⟩⟩
    set s1 := (dyadicSum f.1).toReal
    set s2 := (dyadicSum f.2).toReal
    have hsub : T f 1 ⊆ Complex.measurableEquivRealProd ⁻¹'
        (Set.Icc (-s1) s1 ×ˢ Set.Icc (-s2) s2) := by
      rintro z ⟨t, ht, rfl⟩
      simp only [Set.mem_preimage, Complex.measurableEquivRealProd_apply, Set.mem_prod,
        Set.mem_Icc]
      have hre : (X f t).re = f.1 t.toNNReal := by simp [X]
      have him : (X f t).im = f.2 t.toNNReal := by simp [X]
      rw [hre, him]
      have hb1 : |f.1 t.toNNReal| ≤ s1 := by
        have := enorm_le_dyadicSum f.1 hf1 t ht
        rw [Real.eNorm_eq_ofReal_abs] at this
        exact (ENNReal.ofReal_le_iff_le_toReal h1).mp this
      have hb2 : |f.2 t.toNNReal| ≤ s2 := by
        have := enorm_le_dyadicSum f.2 hf2 t ht
        rw [Real.eNorm_eq_ofReal_abs] at this
        exact (ENNReal.ofReal_le_iff_le_toReal h2).mp this
      exact ⟨abs_le.mp hb1, abs_le.mp hb2⟩
    calc (volume : Measure ℂ) (T f 1)
        ≤ (volume : Measure ℂ) (Complex.measurableEquivRealProd ⁻¹'
            (Set.Icc (-s1) s1 ×ˢ Set.Icc (-s2) s2)) := measure_mono hsub
      _ = volume (Set.Icc (-s1) s1 ×ˢ Set.Icc (-s2) s2) :=
          Complex.volume_preserving_equiv_real_prod.measure_preimage_emb
            Complex.measurableEquivRealProd.measurableEmbedding _
      _ = ENNReal.ofReal (s1 - -s1) * ENNReal.ofReal (s2 - -s2) := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      _ = (2 * dyadicSum f.1) * (2 * dyadicSum f.2) := by
          have hs1 : ENNReal.ofReal (s1 - -s1) = 2 * dyadicSum f.1 := by
            rw [sub_neg_eq_add, ← two_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
              ENNReal.ofReal_toReal h1]
          have hs2 : ENNReal.ofReal (s2 - -s2) = 2 * dyadicSum f.2 := by
            rw [sub_neg_eq_add, ← two_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
              ENNReal.ofReal_toReal h2]
          rw [hs1, hs2]
  calc ∫⁻ f, (volume : Measure ℂ) (T f 1) ∂(P.prod P)
      ≤ ∫⁻ f, (2 * dyadicSum f.1) * (2 * dyadicSum f.2) ∂(P.prod P) := lintegral_mono_ae hle
    _ = (∫⁻ ω, 2 * dyadicSum ω ∂P) * (∫⁻ ω, 2 * dyadicSum ω ∂P) := by
        rw [lintegral_prod_mul (measurable_dyadicSum.const_mul 2).aemeasurable
          (measurable_dyadicSum.const_mul 2).aemeasurable]
    _ = (2 * ∫⁻ ω, dyadicSum ω ∂P) * (2 * ∫⁻ ω, dyadicSum ω ∂P) := by
        rw [lintegral_const_mul _ measurable_dyadicSum]
    _ < ⊤ := by
        have hlt := lintegral_dyadicSum_lt_top hB
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hlt)
          (ENNReal.mul_lt_top (by norm_num) hlt)

/-! ### Independence of `(stopMap 1, eval 2 - eval 1, shiftMap 2)` and Lévy 1940 proof -/

private lemma indepFun_shiftMap_stop_inc {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) :
    IndepFun (shiftMap 2) (fun x : F => (stopMap 1 x, x 2 - x 1)) P := by
  have hsh := hB.indepFun_shift 2
  have h1 : MeasurableSpace.comap (shiftMap 2) (inferInstance : MeasurableSpace F) ≤
      MeasurableSpace.comap (fun (x : F) (t : ℝ≥0) => x (2 + t) - x 2) MeasurableSpace.pi := by
    rw [measurableSpace_F_eq_comap, MeasurableSpace.comap_comp]
    rfl
  have h2a : MeasurableSpace.comap (stopMap 1) (inferInstance : MeasurableSpace F) ≤
      MeasurableSpace.comap (fun (x : F) (t : Set.Iic (2 : ℝ≥0)) => x t.1) MeasurableSpace.pi := by
    rw [measurableSpace_F_eq_comap, MeasurableSpace.comap_comp]
    let g : (Set.Iic (2 : ℝ≥0) → ℝ) → (ℝ≥0 → ℝ) := fun y t =>
      y ⟨min t 1, Set.mem_Iic.mpr ((min_le_right t 1).trans (by norm_num))⟩
    have hmeas : Measurable g :=
      Measurable.of_eval fun t => measurable_pi_apply _
    have hcomp : ((fun (f : F) (t : ℝ≥0) => f t) ∘ stopMap 1) =
        g ∘ (fun (x : F) (t : Set.Iic (2 : ℝ≥0)) => x t.1) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hmeas.comap_le
  have h2b : MeasurableSpace.comap (fun x : F => x 2 - x 1) inferInstance ≤
      MeasurableSpace.comap (fun (x : F) (t : Set.Iic (2 : ℝ≥0)) => x t.1) MeasurableSpace.pi := by
    let g : (Set.Iic (2 : ℝ≥0) → ℝ) → ℝ := fun y =>
      y ⟨2, Set.mem_Iic.mpr le_rfl⟩ - y ⟨1, Set.mem_Iic.mpr (by norm_num)⟩
    have hmeas : Measurable g :=
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    have hcomp : (fun x : F => x 2 - x 1) =
        g ∘ (fun (x : F) (t : Set.Iic (2 : ℝ≥0)) => x t.1) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hmeas.comap_le
  have h2 : MeasurableSpace.comap (fun x : F => (stopMap 1 x, x 2 - x 1)) inferInstance ≤
      MeasurableSpace.comap (fun (x : F) (t : Set.Iic (2 : ℝ≥0)) => x t.1) MeasurableSpace.pi := by
    change MeasurableSpace.comap (fun x : F => (stopMap 1 x, x 2 - x 1))
        (MeasurableSpace.comap Prod.fst inferInstance ⊔ MeasurableSpace.comap Prod.snd inferInstance) ≤ _
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    exact sup_le h2a h2b
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hsh h2) h1

private lemma indepFun_inc_stop {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) :
    IndepFun (fun x : F => x 2 - x 1) (stopMap 1) P := by
  have hsh := hB.indepFun_shift 1
  have h1 : MeasurableSpace.comap (fun x : F => x 2 - x 1) inferInstance ≤
      MeasurableSpace.comap (fun (x : F) (t : ℝ≥0) => x (1 + t) - x 1) MeasurableSpace.pi := by
    have hmeas : Measurable (fun (y : ℝ≥0 → ℝ) => y 1) := measurable_pi_apply 1
    have hcomp : (fun x : F => x 2 - x 1) = (fun (y : ℝ≥0 → ℝ) => y 1) ∘
        (fun (x : F) (t : ℝ≥0) => x (1 + t) - x 1) := by
      ext x; simp; norm_num
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hmeas.comap_le
  have h2 : MeasurableSpace.comap (stopMap 1) (inferInstance : MeasurableSpace F) ≤
      MeasurableSpace.comap (fun (x : F) (t : Set.Iic (1 : ℝ≥0)) => x t.1) MeasurableSpace.pi := by
    rw [measurableSpace_F_eq_comap, MeasurableSpace.comap_comp]
    let g : (Set.Iic (1 : ℝ≥0) → ℝ) → (ℝ≥0 → ℝ) := fun y t =>
      y ⟨min t 1, Set.mem_Iic.mpr (min_le_right t 1)⟩
    have hmeas : Measurable g :=
      Measurable.of_eval fun t => measurable_pi_apply _
    have hcomp : ((fun (f : F) (t : ℝ≥0) => f t) ∘ stopMap 1) =
        g ∘ (fun (x : F) (t : Set.Iic (1 : ℝ≥0)) => x t.1) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hmeas.comap_le
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hsh h2) h1

private lemma map_triple_1d {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) :
    P.map (fun x : F => (stopMap 1 x, (x 2 - x 1, shiftMap 2 x))) =
      (P.map (stopMap 1)).prod ((gaussianReal 0 1).prod P) := by
  have hm_stop : Measurable (stopMap 1) := measurable_stopMap 1
  have hm_inc : Measurable (fun x : F => x 2 - x 1) :=
    (ContinuousMap.measurable_eval 2).sub (ContinuousMap.measurable_eval 1)
  have hm_sh : Measurable (shiftMap 2) := measurable_shiftMap 2
  have hind1 : P.map (fun x : F => ((stopMap 1 x, x 2 - x 1), shiftMap 2 x)) =
      (P.map (fun x : F => (stopMap 1 x, x 2 - x 1))).prod (P.map (shiftMap 2)) :=
    (indepFun_iff_map_prod_eq_prod_map_map (hm_stop.prodMk hm_inc).aemeasurable
      hm_sh.aemeasurable).mp (indepFun_shiftMap_stop_inc hB).symm
  have hind2 : P.map (fun x : F => (stopMap 1 x, x 2 - x 1)) =
      (P.map (stopMap 1)).prod (P.map (fun x : F => x 2 - x 1)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hm_stop.aemeasurable hm_inc.aemeasurable).mp
      (indepFun_inc_stop hB).symm
  have hlaw_inc : P.map (fun x : F => x 2 - x 1) = gaussianReal 0 1 := by
    have h := hB.hasLaw_sub 2 1
    have hd : nndist (2 : ℝ≥0).1 (1 : ℝ≥0).1 = 1 := by
      ext; simp [coe_nndist, Real.dist_eq]; norm_num
    have h' : HasLaw (fun x : F => x 2 - x 1) (gaussianReal 0 1) P := by
      convert h using 2
      exact hd.symm
    exact h'.map_eq
  have hlaw_sh : P.map (shiftMap 2) = P := (measurePreserving_shiftMap hB 2).map_eq
  have hmap_assoc : P.map (fun x : F => (stopMap 1 x, (x 2 - x 1, shiftMap 2 x))) =
      (P.map (fun x : F => ((stopMap 1 x, x 2 - x 1), shiftMap 2 x))).map
        MeasurableEquiv.prodAssoc := by
    rw [Measure.map_map (MeasurableEquiv.prodAssoc).measurable ((hm_stop.prodMk hm_inc).prodMk hm_sh)]
    rfl
  have hP1 : IsProbabilityMeasure (P.map (stopMap 1)) :=
    (Measure.isProbabilityMeasure_map_iff (f := stopMap 1) hm_stop.aemeasurable).mpr inferInstance
  rw [hmap_assoc, hind1, hind2, hlaw_inc, hlaw_sh]
  exact (measurePreserving_prodAssoc (P.map (stopMap 1)) (gaussianReal 0 1) P).map_eq

private lemma measurePreserving_prod4 {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ) (μ₄ : Measure δ)
    [SFinite μ₁] [SFinite μ₂] [SFinite μ₃] [SFinite μ₄] :
    MeasurePreserving (fun p : (α × β) × (γ × δ) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μ₁.prod μ₂).prod (μ₃.prod μ₄)) ((μ₁.prod μ₃).prod (μ₂.prod μ₄)) := by
  have h1 := measurePreserving_prodAssoc μ₁ μ₂ (μ₃.prod μ₄)
  have h2 := (MeasurePreserving.id μ₁).prod (measurePreserving_prodAssoc μ₂ μ₃ μ₄).symm
  have h3 := (MeasurePreserving.id μ₁).prod
    ((Measure.measurePreserving_swap (μ := μ₂) (ν := μ₃)).prod (MeasurePreserving.id μ₄))
  have h4 := (MeasurePreserving.id μ₁).prod (measurePreserving_prodAssoc μ₃ μ₂ μ₄)
  have h5 := (measurePreserving_prodAssoc μ₁ μ₃ (μ₂.prod μ₄)).symm
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

private lemma map_triple_2d {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) :
    let μ := P.prod P
    let stop2 : Ω → Ω := Prod.map (stopMap 1) (stopMap 1)
    let shift2 : Ω → Ω := Prod.map (shiftMap 2) (shiftMap 2)
    let ν : Measure ℂ := ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      Complex.measurableEquivRealProd.symm
    μ.map (fun f : Ω => (stop2 f, (X f 2 - X f 1, shift2 f))) =
      (μ.map stop2).prod (ν.prod μ) := by
  intro μ stop2 shift2 ν
  let ψ : F → F × (ℝ × F) := fun x => (stopMap 1 x, (x 2 - x 1, shiftMap 2 x))
  have hmψ : Measurable ψ :=
    (measurable_stopMap 1).prodMk (((ContinuousMap.measurable_eval 2).sub
      (ContinuousMap.measurable_eval 1)).prodMk (measurable_shiftMap 2))
  let resh : (F × (ℝ × F)) × (F × (ℝ × F)) → Ω × (ℂ × Ω) := fun p =>
    ((p.1.1, p.2.1), (Complex.measurableEquivRealProd.symm (p.1.2.1, p.2.2.1), (p.1.2.2, p.2.2.2)))
  have hP1 : IsProbabilityMeasure (P.map (stopMap 1)) :=
    (Measure.isProbabilityMeasure_map_iff (f := stopMap 1) (measurable_stopMap 1).aemeasurable).mpr
      inferInstance
  have hmp_resh : MeasurePreserving resh
      (((P.map (stopMap 1)).prod ((gaussianReal 0 1).prod P)).prod
        ((P.map (stopMap 1)).prod ((gaussianReal 0 1).prod P)))
      (((P.map (stopMap 1)).prod (P.map (stopMap 1))).prod (ν.prod μ)) := by
    have h1 := measurePreserving_prod4 (P.map (stopMap 1)) ((gaussianReal 0 1).prod P)
      (P.map (stopMap 1)) ((gaussianReal 0 1).prod P)
    have h2 := (MeasurePreserving.id ((P.map (stopMap 1)).prod (P.map (stopMap 1)))).prod
      (measurePreserving_prod4 (gaussianReal 0 1) P (gaussianReal 0 1) P)
    have h3 : MeasurePreserving (Prod.map id (Prod.map Complex.measurableEquivRealProd.symm id))
        (((P.map (stopMap 1)).prod (P.map (stopMap 1))).prod
          (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (P.prod P)))
        (((P.map (stopMap 1)).prod (P.map (stopMap 1))).prod (ν.prod μ)) :=
      (MeasurePreserving.id _).prod
        ((MeasurePreserving.mk Complex.measurableEquivRealProd.symm.measurable rfl).prod
          (MeasurePreserving.id _))
    exact h3.comp (h2.comp h1)
  have hcomp : (fun f : Ω => (stop2 f, (X f 2 - X f 1, shift2 f))) = resh ∘ Prod.map ψ ψ := by
    ext f
    · rfl
    · rfl
    · simp only [Function.comp_apply, resh, ψ, X,
        Complex.measurableEquivRealProd_symm_apply]
      have h2 : (2 : ℝ).toNNReal = 2 := by norm_num
      have h1 : (1 : ℝ).toNNReal = 1 := by norm_num
      rw [h2, h1]
      apply Complex.ext <;> simp
    · rfl
    · rfl
  rw [hcomp, ← Measure.map_map hmp_resh.measurable (hmψ.prodMap hmψ)]
  have hprod : μ.map (Prod.map ψ ψ) =
      ((P.map (stopMap 1)).prod ((gaussianReal 0 1).prod P)).prod
        ((P.map (stopMap 1)).prod ((gaussianReal 0 1).prod P)) := by
    rw [← Measure.map_prod_map _ _ hmψ hmψ, map_triple_1d hB]
  rw [hprod, hmp_resh.map_eq,
    (Measure.map_prod_map P P (measurable_stopMap 1) (measurable_stopMap 1)).symm]

lemma ae_volume_T_eq_zero {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    ∀ᵐ f ∂(P.prod P), (volume : Measure ℂ) (T f 1) = 0 := by
  let μ := P.prod P
  set c := ∫⁻ f, (volume : Measure ℂ) (T f 1) ∂μ
  have hc_lt_top : c < ⊤ := lintegral_volume_T_one_lt_top hB.toIsPreBrownianReal
  -- 1. Scaling: ∫⁻ volume (T f 3) = 3 * c
  have hscale3 : ∫⁻ f, (volume : Measure ℂ) (T f 3) ∂μ = 3 * c := by
    let sc2 : Ω → Ω := Prod.map (scaleMap 3) (scaleMap 3)
    have hmp : MeasurePreserving sc2 μ μ :=
      (measurePreserving_scaleMap hB.toIsPreBrownianReal (by norm_num)).prod
        (measurePreserving_scaleMap hB.toIsPreBrownianReal (by norm_num))
    have hTsc : ∀ f : Ω, T (sc2 f) 1 = (fun z : ℂ => ((Real.sqrt 3)⁻¹ : ℂ) * z) '' T f 3 := by
      intro f
      ext z
      simp only [T, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        refine ⟨X f (3 * t), ⟨3 * t, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
        have ht3 : (3 * t).toNNReal = 3 * t.toNNReal := by
          ext; simp [Real.coe_toNNReal t ht0, Real.coe_toNNReal (3 * t) (by linarith)]
        change ((Real.sqrt (3 : ℝ≥0))⁻¹ : ℂ) *
            ((f.1 (3 * t).toNNReal : ℂ) + (f.2 (3 * t).toNNReal : ℂ) * Complex.I) =
          (((Real.sqrt (3 : ℝ≥0))⁻¹ * f.1 (3 * t.toNNReal) : ℝ) : ℂ) +
            (((Real.sqrt (3 : ℝ≥0))⁻¹ * f.2 (3 * t.toNNReal) : ℝ) : ℂ) * Complex.I
        rw [ht3]
        push_cast
        ring
      · rintro ⟨w, ⟨u, ⟨hu0, hu3⟩, rfl⟩, rfl⟩
        refine ⟨u / 3, ⟨by linarith, by linarith⟩, ?_⟩
        have hu : 3 * (u / 3).toNNReal = u.toNNReal := by
          ext
          simp only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal u hu0,
            Real.coe_toNNReal (u / 3) (by linarith)]
          ring
        change (((Real.sqrt (3 : ℝ≥0))⁻¹ * f.1 (3 * (u / 3).toNNReal) : ℝ) : ℂ) +
            (((Real.sqrt (3 : ℝ≥0))⁻¹ * f.2 (3 * (u / 3).toNNReal) : ℝ) : ℂ) * Complex.I =
          ((Real.sqrt (3 : ℝ))⁻¹ : ℂ) * ((f.1 u.toNNReal : ℂ) + (f.2 u.toNNReal : ℂ) * Complex.I)
        rw [hu]
        push_cast
        ring
    have hvol_sc : ∀ f : Ω, (volume : Measure ℂ) (T (sc2 f) 1) =
        (3 : ℝ≥0∞)⁻¹ * (volume : Measure ℂ) (T f 3) := by
      intro f
      rw [hTsc f]
      have h := volume_image_smul_real (Real.sqrt 3)⁻¹ (T f 3)
      have hsq : |(Real.sqrt (3 : ℝ))⁻¹| ^ 2 = (3 : ℝ)⁻¹ := by
        rw [abs_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (by norm_num)]
      rw [hsq] at h
      simpa [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3)] using h
    have hint : c = (3 : ℝ≥0∞)⁻¹ * ∫⁻ f, (volume : Measure ℂ) (T f 3) ∂μ := by
      calc c = ∫⁻ f, (volume : Measure ℂ) (T (sc2 f) 1) ∂μ :=
            (hmp.lintegral_comp (measurable_volume_trace_Icc 0 1 (by norm_num))).symm
        _ = ∫⁻ f, (3 : ℝ≥0∞)⁻¹ * (volume : Measure ℂ) (T f 3) ∂μ := by simp_rw [hvol_sc]
        _ = (3 : ℝ≥0∞)⁻¹ * ∫⁻ f, (volume : Measure ℂ) (T f 3) ∂μ :=
            lintegral_const_mul _ (measurable_volume_trace_Icc 0 3 (by norm_num))
    calc ∫⁻ f, (volume : Measure ℂ) (T f 3) ∂μ
        = 3 * ((3 : ℝ≥0∞)⁻¹ * ∫⁻ f, (volume : Measure ℂ) (T f 3) ∂μ) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      _ = 3 * c := by rw [hint]
  -- 2. Shift: ∫⁻ volume (X '' [t₀, t₀+1]) = c
  have hshift_vol : ∀ t₀ : ℝ≥0,
      ∫⁻ f, (volume : Measure ℂ) (X f '' Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + 1)) ∂μ = c := by
    intro t₀
    let sh2 : Ω → Ω := Prod.map (shiftMap t₀) (shiftMap t₀)
    have hmp : MeasurePreserving sh2 μ μ :=
      (measurePreserving_shiftMap hB.toIsPreBrownianReal t₀).prod
        (measurePreserving_shiftMap hB.toIsPreBrownianReal t₀)
    have hTsh : ∀ f : Ω, X f '' Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + 1) =
        (fun z : ℂ => X f t₀ + z) '' T (sh2 f) 1 := by
      intro f
      ext z
      simp only [T, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
        refine ⟨X (sh2 f) (u - t₀), ⟨u - t₀, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
        have hu : t₀ + (u - t₀).toNNReal = u.toNNReal := by
          ext
          simp [Real.coe_toNNReal (u - t₀) (by linarith),
            Real.coe_toNNReal u (le_trans (NNReal.coe_nonneg t₀) hu0)]
        have ht0 : ((t₀ : ℝ)).toNNReal = t₀ := Real.toNNReal_coe
        change ((f.1 ((t₀ : ℝ)).toNNReal : ℂ) + (f.2 ((t₀ : ℝ)).toNNReal : ℂ) * Complex.I) +
            (((f.1 (t₀ + (u - t₀).toNNReal) - f.1 t₀ : ℝ) : ℂ) +
              ((f.2 (t₀ + (u - t₀).toNNReal) - f.2 t₀ : ℝ) : ℂ) * Complex.I) =
          (f.1 u.toNNReal : ℂ) + (f.2 u.toNNReal : ℂ) * Complex.I
        rw [hu, ht0]
        push_cast
        ring
      · rintro ⟨w, ⟨t, ⟨ht0, ht1⟩, rfl⟩, rfl⟩
        refine ⟨(t₀ : ℝ) + t, ⟨by linarith, by linarith⟩, ?_⟩
        have hu : ((t₀ : ℝ) + t).toNNReal = t₀ + t.toNNReal := by
          ext
          simp [Real.coe_toNNReal t ht0,
            Real.coe_toNNReal ((t₀ : ℝ) + t) (by linarith [NNReal.coe_nonneg t₀])]
        have ht0' : ((t₀ : ℝ)).toNNReal = t₀ := Real.toNNReal_coe
        change (f.1 ((t₀ : ℝ) + t).toNNReal : ℂ) + (f.2 ((t₀ : ℝ) + t).toNNReal : ℂ) * Complex.I =
          ((f.1 ((t₀ : ℝ)).toNNReal : ℂ) + (f.2 ((t₀ : ℝ)).toNNReal : ℂ) * Complex.I) +
            (((f.1 (t₀ + t.toNNReal) - f.1 t₀ : ℝ) : ℂ) +
              ((f.2 (t₀ + t.toNNReal) - f.2 t₀ : ℝ) : ℂ) * Complex.I)
        rw [hu, ht0']
        push_cast
        ring
    have hv : ∀ f : Ω, (volume : Measure ℂ) (X f '' Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + 1)) =
        (volume : Measure ℂ) (T (sh2 f) 1) := fun f => by
      rw [hTsh f, volume_image_add_left]
    simp_rw [hv]
    exact hmp.lintegral_comp (measurable_volume_trace_Icc 0 1 (by norm_num))
  -- 3. Overlap integral = 0
  have hoverlap_zero : ∫⁻ f, (volume : Measure ℂ) (T f 1 ∩ X f '' Set.Icc 2 3) ∂μ = 0 := by
    have hpt : ∀ f : Ω, (volume : Measure ℂ) (T f 3) +
        (volume : Measure ℂ) (T f 1 ∩ X f '' Set.Icc 2 3) ≤
        (volume : Measure ℂ) (T f 1) + (volume : Measure ℂ) (X f '' Set.Icc 1 2) +
          (volume : Measure ℂ) (X f '' Set.Icc 2 3) := by
      intro f
      have hunion : T f 3 = (T f 1 ∪ X f '' Set.Icc 2 3) ∪ X f '' Set.Icc 1 2 := by
        ext z
        simp only [T, Set.mem_union, Set.mem_image, Set.mem_Icc]
        constructor
        · rintro ⟨t, ⟨ht0, ht3⟩, rfl⟩
          by_cases h1 : t ≤ 1
          · exact Or.inl (Or.inl ⟨t, ⟨ht0, h1⟩, rfl⟩)
          · by_cases h2 : t ≤ 2
            · exact Or.inr ⟨t, ⟨le_of_not_ge h1, h2⟩, rfl⟩
            · exact Or.inl (Or.inr ⟨t, ⟨le_of_not_ge h2, ht3⟩, rfl⟩)
        · rintro ((⟨t, ⟨ht0, ht1⟩, rfl⟩ | ⟨t, ⟨ht2, ht3⟩, rfl⟩) | ⟨t, ⟨ht1, ht2⟩, rfl⟩)
          · exact ⟨t, ⟨ht0, by linarith⟩, rfl⟩
          · exact ⟨t, ⟨by linarith, ht3⟩, rfl⟩
          · exact ⟨t, ⟨by linarith, by linarith⟩, rfl⟩
      have hm23 : MeasurableSet (X f '' Set.Icc (2 : ℝ) 3) :=
        (isCompact_Icc.image (continuous_X f)).measurableSet
      have h1 : (volume : Measure ℂ) (T f 3) ≤
          (volume : Measure ℂ) (T f 1 ∪ X f '' Set.Icc 2 3) +
            (volume : Measure ℂ) (X f '' Set.Icc 1 2) := by
        rw [hunion]
        exact measure_union_le _ _
      have h2 := measure_union_add_inter (μ := (volume : Measure ℂ)) (T f 1) hm23
      calc (volume : Measure ℂ) (T f 3) + (volume : Measure ℂ) (T f 1 ∩ X f '' Set.Icc 2 3)
          ≤ ((volume : Measure ℂ) (T f 1 ∪ X f '' Set.Icc 2 3) +
              (volume : Measure ℂ) (X f '' Set.Icc 1 2)) +
              (volume : Measure ℂ) (T f 1 ∩ X f '' Set.Icc 2 3) := add_le_add_left h1 _
        _ = ((volume : Measure ℂ) (T f 1 ∪ X f '' Set.Icc 2 3) +
              (volume : Measure ℂ) (T f 1 ∩ X f '' Set.Icc 2 3)) +
              (volume : Measure ℂ) (X f '' Set.Icc 1 2) := by ring
        _ = ((volume : Measure ℂ) (T f 1) + (volume : Measure ℂ) (X f '' Set.Icc 2 3)) +
              (volume : Measure ℂ) (X f '' Set.Icc 1 2) := by rw [h2]
        _ = (volume : Measure ℂ) (T f 1) + (volume : Measure ℂ) (X f '' Set.Icc 1 2) +
              (volume : Measure ℂ) (X f '' Set.Icc 2 3) := by ring
    have hle_int : 3 * c + ∫⁻ f, (volume : Measure ℂ) (T f 1 ∩ X f '' Set.Icc 2 3) ∂μ ≤ 3 * c := by
      have h12 : ∫⁻ f, (volume : Measure ℂ) (X f '' Set.Icc (1 : ℝ) 2) ∂μ = c := by
        have h := hshift_vol 1
        norm_num at h
        exact h
      have h23 : ∫⁻ f, (volume : Measure ℂ) (X f '' Set.Icc (2 : ℝ) 3) ∂μ = c := by
        have h := hshift_vol 2
        norm_num at h
        exact h
      have hm01 : Measurable (fun f : Ω => (volume : Measure ℂ) (T f 1)) :=
        measurable_volume_trace_Icc 0 1 (by norm_num)
      have hm12 : Measurable (fun f : Ω => (volume : Measure ℂ) (X f '' Set.Icc 1 2)) :=
        measurable_volume_trace_Icc 1 2 (by norm_num)
      have hm012 : Measurable (fun f : Ω => (volume : Measure ℂ) (T f 1) +
          (volume : Measure ℂ) (X f '' Set.Icc 1 2)) := hm01.add hm12
      calc 3 * c + ∫⁻ f, (volume : Measure ℂ) (T f 1 ∩ X f '' Set.Icc 2 3) ∂μ
          = (∫⁻ f, (volume : Measure ℂ) (T f 3) ∂μ) +
              ∫⁻ f, (volume : Measure ℂ) (T f 1 ∩ X f '' Set.Icc 2 3) ∂μ := by rw [hscale3]
        _ = ∫⁻ f, ((volume : Measure ℂ) (T f 3) +
              (volume : Measure ℂ) (T f 1 ∩ X f '' Set.Icc 2 3)) ∂μ :=
            (lintegral_add_left (measurable_volume_trace_Icc 0 3 (by norm_num)) _).symm
        _ ≤ ∫⁻ f, ((volume : Measure ℂ) (T f 1) + (volume : Measure ℂ) (X f '' Set.Icc 1 2) +
              (volume : Measure ℂ) (X f '' Set.Icc 2 3)) ∂μ := lintegral_mono hpt
        _ = c + c + c := by
            rw [lintegral_add_left hm012, lintegral_add_left hm01, h12, h23]
        _ = 3 * c := by ring
    have h3c_ne_top : 3 * c ≠ ⊤ := (ENNReal.mul_lt_top (by norm_num) hc_lt_top).ne
    exact le_antisymm ((ENNReal.add_le_add_iff_left h3c_ne_top).mp (by simpa using hle_int)) zero_le
  -- 4. Push forward via independent triple and conclude by Fubini!
  let stop2 : Ω → Ω := Prod.map (stopMap 1) (stopMap 1)
  let shift2 : Ω → Ω := Prod.map (shiftMap 2) (shiftMap 2)
  let ν : Measure ℂ := ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
    Complex.measurableEquivRealProd.symm
  let Φ : Ω → Ω × (ℂ × Ω) := fun f => (stop2 f, (X f 2 - X f 1, shift2 f))
  have hmΦ : Measurable Φ :=
    ((measurable_stopMap 1).prodMap (measurable_stopMap 1)).prodMk
      (((measurable_X_eval 2).sub (measurable_X_eval 1)).prodMk
        ((measurable_shiftMap 2).prodMap (measurable_shiftMap 2)))
  let g_ov : Ω × (ℂ × Ω) → ℝ≥0∞ := fun p =>
    (volume : Measure ℂ) (T p.1 1 ∩ (fun w : ℂ => X p.1 1 + p.2.1 + w) '' T p.2.2 1)
  have hset_ov : MeasurableSet {q : (Ω × (ℂ × Ω)) × ℂ |
      q.2 ∈ T q.1.1 1 ∩ (fun w : ℂ => X q.1.1 1 + q.1.2.1 + w) '' T q.1.2.2 1} := by
    have h1 : MeasurableSet {q : (Ω × (ℂ × Ω)) × ℂ | q.2 ∈ T q.1.1 1} :=
      (measurableSet_trace_Icc 0 1 (by norm_num)).preimage
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have h2 : MeasurableSet {q : (Ω × (ℂ × Ω)) × ℂ |
        q.2 - (X q.1.1 1 + q.1.2.1) ∈ T q.1.2.2 1} :=
      (measurableSet_trace_Icc 0 1 (by norm_num)).preimage
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
          (measurable_snd.sub (((measurable_X_eval 1).comp (measurable_fst.comp measurable_fst)).add
            (measurable_fst.comp (measurable_snd.comp measurable_fst)))))
    have h2eq : {q : (Ω × (ℂ × Ω)) × ℂ |
        q.2 ∈ (fun w : ℂ => X q.1.1 1 + q.1.2.1 + w) '' T q.1.2.2 1} =
        {q : (Ω × (ℂ × Ω)) × ℂ | q.2 - (X q.1.1 1 + q.1.2.1) ∈ T q.1.2.2 1} := by
      ext ⟨⟨f1, z, f2⟩, u⟩
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨w, hw, hwu⟩; simpa [← hwu] using hw
      · intro hu; exact ⟨u - (X f1 1 + z), hu, by ring⟩
    rw [show {q : (Ω × (ℂ × Ω)) × ℂ |
        q.2 ∈ T q.1.1 1 ∩ (fun w : ℂ => X q.1.1 1 + q.1.2.1 + w) '' T q.1.2.2 1} =
        {q : (Ω × (ℂ × Ω)) × ℂ | q.2 ∈ T q.1.1 1} ∩
        {q : (Ω × (ℂ × Ω)) × ℂ | q.2 ∈ (fun w : ℂ => X q.1.1 1 + q.1.2.1 + w) '' T q.1.2.2 1} from rfl,
      h2eq]
    exact h1.inter h2
  have hmg : Measurable g_ov := by
    have h0 : Measurable (Set.indicator {q : (Ω × (ℂ × Ω)) × ℂ |
        q.2 ∈ T q.1.1 1 ∩ (fun w : ℂ => X q.1.1 1 + q.1.2.1 + w) '' T q.1.2.2 1}
        (1 : (Ω × (ℂ × Ω)) × ℂ → ℝ≥0∞)) :=
      measurable_const.indicator hset_ov
    have h := h0.lintegral_prod_right' (ν := (volume : Measure ℂ))
    have hfun : (fun p : Ω × (ℂ × Ω) => ∫⁻ u : ℂ, Set.indicator {q : (Ω × (ℂ × Ω)) × ℂ |
        q.2 ∈ T q.1.1 1 ∩ (fun w : ℂ => X q.1.1 1 + q.1.2.1 + w) '' T q.1.2.2 1}
        (1 : (Ω × (ℂ × Ω)) × ℂ → ℝ≥0∞) (p, u) ∂volume) = g_ov := by
      ext ⟨f1, z, f2⟩
      have hs : (fun u : ℂ => Set.indicator {q : (Ω × (ℂ × Ω)) × ℂ |
          q.2 ∈ T q.1.1 1 ∩ (fun w : ℂ => X q.1.1 1 + q.1.2.1 + w) '' T q.1.2.2 1}
          (1 : (Ω × (ℂ × Ω)) × ℂ → ℝ≥0∞) ((f1, z, f2), u)) =
          Set.indicator (T f1 1 ∩ (fun w : ℂ => X f1 1 + z + w) '' T f2 1) (1 : ℂ → ℝ≥0∞) := by
        ext u; simp [Set.indicator]
      rw [hs, lintegral_indicator_one]
      exact ((isCompact_Icc.image (continuous_X f1)).measurableSet).inter
        (((isCompact_Icc.image (continuous_X f2)).image (continuous_const.add continuous_id)).measurableSet)
    rwa [hfun] at h
  have hcomp_ov : ∀ f : Ω, g_ov (Φ f) = (volume : Measure ℂ) (T f 1 ∩ X f '' Set.Icc 2 3) := by
    intro f
    have hT1 : T (stop2 f) 1 = T f 1 := by
      ext u
      simp only [T, Set.mem_image, Set.mem_Icc]
      refine exists_congr fun t => and_congr_right fun ht => ?_
      have hmin : min t.toNNReal 1 = t.toNNReal :=
        min_eq_left (Real.toNNReal_le_iff_le_coe.mpr ht.2)
      simp [stop2, stopMap, X, hmin]
    have hX1 : X (stop2 f) 1 = X f 1 := by
      have h1 : (1 : ℝ).toNNReal = 1 := by norm_num
      simp [stop2, stopMap, X, h1]
    have hT23 : (fun w : ℂ => X (stop2 f) 1 + (X f 2 - X f 1) + w) '' T (shift2 f) 1 =
        X f '' Set.Icc 2 3 := by
      rw [hX1]
      ext u
      simp only [T, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨w, ⟨t, ⟨ht0, ht1⟩, rfl⟩, rfl⟩
        refine ⟨2 + t, ⟨by linarith, by linarith⟩, ?_⟩
        have h2t : (2 + t).toNNReal = 2 + t.toNNReal := by
          ext; simp [Real.coe_toNNReal t ht0, Real.coe_toNNReal (2 + t) (by linarith)]
        have h2 : (2 : ℝ).toNNReal = 2 := by norm_num
        change (f.1 (2 + t).toNNReal : ℂ) + (f.2 (2 + t).toNNReal : ℂ) * Complex.I =
          X f 1 + (X f 2 - X f 1) +
            (((f.1 (2 + t.toNNReal) - f.1 2 : ℝ) : ℂ) +
              ((f.2 (2 + t.toNNReal) - f.2 2 : ℝ) : ℂ) * Complex.I)
        simp only [X]
        rw [h2t, h2]
        push_cast; ring
      · rintro ⟨s, ⟨hs2, hs3⟩, rfl⟩
        refine ⟨X (shift2 f) (s - 2), ⟨s - 2, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
        have hs : 2 + (s - 2).toNNReal = s.toNNReal := by
          ext; simp [Real.coe_toNNReal (s - 2) (by linarith), Real.coe_toNNReal s (by linarith)]
        have h2 : (2 : ℝ).toNNReal = 2 := by norm_num
        change X f 1 + (X f 2 - X f 1) +
            (((f.1 (2 + (s - 2).toNNReal) - f.1 2 : ℝ) : ℂ) +
              ((f.2 (2 + (s - 2).toNNReal) - f.2 2 : ℝ) : ℂ) * Complex.I) =
          (f.1 s.toNNReal : ℂ) + (f.2 s.toNNReal : ℂ) * Complex.I
        simp only [X]
        rw [hs, h2]
        push_cast; ring
    dsimp [g_ov, Φ]
    rw [hT1, hT23]
  have hint_prod : ∫⁻ p : Ω × (ℂ × Ω), g_ov p ∂((μ.map stop2).prod (ν.prod μ)) = 0 := by
    rw [← map_triple_2d hB.toIsPreBrownianReal, lintegral_map hmg hmΦ]
    simp_rw [hcomp_ov]
    exact hoverlap_zero
  have hP1 : IsProbabilityMeasure (μ.map stop2) :=
    (Measure.isProbabilityMeasure_map_iff (f := stop2)
      ((measurable_stopMap 1).prodMap (measurable_stopMap 1)).aemeasurable).mpr inferInstance
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (f := Complex.measurableEquivRealProd.symm)
      Complex.measurableEquivRealProd.symm.measurable.aemeasurable).mpr inferInstance
  have hν_ac : (volume : Measure ℂ) ≪ ν := by
    have h1 : (volume : Measure ℝ) ≪ gaussianReal 0 1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero
    have h2 : (volume : Measure (ℝ × ℝ)) ≪ (gaussianReal 0 1).prod (gaussianReal 0 1) := by
      rw [Measure.volume_eq_prod]
      exact h1.prod h1
    have h3 := h2.map Complex.measurableEquivRealProd.symm.measurable
    have hvol_map : (volume : Measure (ℝ × ℝ)).map Complex.measurableEquivRealProd.symm =
        (volume : Measure ℂ) :=
      Complex.volume_preserving_equiv_real_prod.symm.map_eq
    rwa [hvol_map] at h3
  have hae_zero : ∀ᵐ f1 ∂(μ.map stop2), ∀ᵐ f2 ∂μ,
      (volume : Measure ℂ) (T f1 1) = 0 ∨ (volume : Measure ℂ) (T f2 1) = 0 := by
    rw [lintegral_prod _ hmg.aemeasurable] at hint_prod
    have h1 := (lintegral_eq_zero_iff (hmg.lintegral_prod_right')).mp hint_prod
    filter_upwards [h1] with f1 hf1
    have hmg1 : Measurable (fun q : ℂ × Ω => g_ov (f1, q)) :=
      hmg.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod_symm _ hmg1.aemeasurable] at hf1
    have h2 := (lintegral_eq_zero_iff (hmg1.lintegral_prod_left')).mp hf1
    filter_upwards [h2] with f2 hf2
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hv1, hv2⟩
    have hpos_inner : ∀ u : ℂ, 0 < ν ((fun w : ℂ => u - X f1 1 - w) '' T f2 1) := by
      intro u
      rw [pos_iff_ne_zero]
      intro hν0
      have hv0 := hν_ac hν0
      rw [volume_image_sub_left] at hv0
      exact hv2 hv0
    have hset2 : MeasurableSet {zu : ℂ × ℂ |
        zu.2 ∈ T f1 1 ∧ zu.2 - (X f1 1 + zu.1) ∈ T f2 1} :=
      (((isCompact_Icc.image (continuous_X f1)).measurableSet).preimage measurable_snd).inter
        (((isCompact_Icc.image (continuous_X f2)).measurableSet).preimage
          (measurable_snd.sub (measurable_const.add measurable_fst)))
    have hslice_u : ∀ u : ℂ, ∫⁻ z : ℂ, Set.indicator {zu : ℂ × ℂ |
        zu.2 ∈ T f1 1 ∧ zu.2 - (X f1 1 + zu.1) ∈ T f2 1} (1 : ℂ × ℂ → ℝ≥0∞) (z, u) ∂ν =
        Set.indicator (T f1 1) (fun u : ℂ => ν ((fun w : ℂ => u - X f1 1 - w) '' T f2 1)) u := by
      intro u
      by_cases hu : u ∈ T f1 1
      · simp only [Set.indicator_of_mem hu]
        have hs : (fun z : ℂ => Set.indicator {zu : ℂ × ℂ | zu.2 ∈ T f1 1 ∧ zu.2 - (X f1 1 + zu.1) ∈ T f2 1}
            (1 : ℂ × ℂ → ℝ≥0∞) (z, u)) =
            Set.indicator ((fun w : ℂ => u - X f1 1 - w) '' T f2 1) (1 : ℂ → ℝ≥0∞) := by
          ext z
          simp only [Set.indicator, Set.mem_ofPred_eq, Set.mem_image, Pi.one_apply]
          congr 1
          refine propext ⟨fun ⟨_, hz⟩ => ⟨u - (X f1 1 + z), hz, by ring⟩, ?_⟩
          rintro ⟨w, hw, hwz⟩
          have hEq : u - (X f1 1 + z) = w := by dsimp at hwz; linear_combination hwz
          exact ⟨hu, hEq ▸ hw⟩
        rw [hs, lintegral_indicator_one]
        exact ((isCompact_Icc.image (continuous_X f2)).image (continuous_const.sub continuous_id)).measurableSet
      · simp only [Set.indicator_of_notMem hu]
        have hs : (fun z : ℂ => Set.indicator {zu : ℂ × ℂ | zu.2 ∈ T f1 1 ∧ zu.2 - (X f1 1 + zu.1) ∈ T f2 1}
            (1 : ℂ × ℂ → ℝ≥0∞) (z, u)) = fun _ => 0 := by
          ext z; simp [Set.indicator, hu]
        rw [hs, lintegral_zero]
    have htonelli : ∫⁻ z : ℂ, g_ov (f1, (z, f2)) ∂ν =
        ∫⁻ u : ℂ, Set.indicator (T f1 1)
          (fun u => ν ((fun w : ℂ => u - X f1 1 - w) '' T f2 1)) u ∂volume := by
      have hind_eq : ∀ z : ℂ, g_ov (f1, (z, f2)) = ∫⁻ u : ℂ,
          Set.indicator {zu : ℂ × ℂ | zu.2 ∈ T f1 1 ∧ zu.2 - (X f1 1 + zu.1) ∈ T f2 1}
            (1 : ℂ × ℂ → ℝ≥0∞) (z, u) ∂volume := by
        intro z
        have hs : (fun u : ℂ => Set.indicator {zu : ℂ × ℂ | zu.2 ∈ T f1 1 ∧ zu.2 - (X f1 1 + zu.1) ∈ T f2 1}
            (1 : ℂ × ℂ → ℝ≥0∞) (z, u)) =
            Set.indicator (T f1 1 ∩ (fun w : ℂ => X f1 1 + z + w) '' T f2 1) (1 : ℂ → ℝ≥0∞) := by
          ext u
          simp only [Set.indicator, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_image, Pi.one_apply]
          congr 1
          refine propext (and_congr_right fun _ => ?_)
          constructor
          · intro hu; exact ⟨u - (X f1 1 + z), hu, by ring⟩
          · rintro ⟨w, hw, hwu⟩; simpa [← hwu] using hw
        rw [hs, lintegral_indicator_one]
        exact ((isCompact_Icc.image (continuous_X f1)).measurableSet).inter
          (((isCompact_Icc.image (continuous_X f2)).image (continuous_const.add continuous_id)).measurableSet)
      simp_rw [hind_eq]
      have hswap := lintegral_lintegral_swap (μ := ν) (ν := (volume : Measure ℂ))
        (f := fun z u => Set.indicator {zu : ℂ × ℂ | zu.2 ∈ T f1 1 ∧ zu.2 - (X f1 1 + zu.1) ∈ T f2 1}
          (1 : ℂ × ℂ → ℝ≥0∞) (z, u))
        (measurable_const.indicator hset2).aemeasurable
      rw [hswap]
      congr 1
      ext u
      exact hslice_u u
    rw [htonelli] at hf2
    have hgt : 0 < ∫⁻ u : ℂ, Set.indicator (T f1 1)
        (fun u => ν ((fun w : ℂ => u - X f1 1 - w) '' T f2 1)) u ∂volume := by
      rw [pos_iff_ne_zero]
      intro h0
      have hmeas_ind : Measurable (Set.indicator (T f1 1)
          (fun u : ℂ => ν ((fun w : ℂ => u - X f1 1 - w) '' T f2 1))) := by
        have h0 : Measurable (Set.indicator {zu : ℂ × ℂ |
            zu.2 ∈ T f1 1 ∧ zu.2 - (X f1 1 + zu.1) ∈ T f2 1} (1 : ℂ × ℂ → ℝ≥0∞)) :=
          measurable_const.indicator hset2
        have h' := h0.lintegral_prod_left' (μ := ν)
        have hfun : (fun u : ℂ => ∫⁻ z : ℂ, Set.indicator {zu : ℂ × ℂ |
            zu.2 ∈ T f1 1 ∧ zu.2 - (X f1 1 + zu.1) ∈ T f2 1} (1 : ℂ × ℂ → ℝ≥0∞) (z, u) ∂ν) =
            Set.indicator (T f1 1) (fun u : ℂ => ν ((fun w : ℂ => u - X f1 1 - w) '' T f2 1)) := by
          ext u; exact hslice_u u
        rwa [hfun] at h'
      have hae0 := (lintegral_eq_zero_iff hmeas_ind).mp h0
      have hsub : T f1 1 ⊆ {u : ℂ | Set.indicator (T f1 1)
          (fun u => ν ((fun w : ℂ => u - X f1 1 - w) '' T f2 1)) u ≠ 0} := by
        intro u hu
        simp only [Set.mem_ofPred_eq, Set.indicator_of_mem hu]
        exact (hpos_inner u).ne'
      exact hv1 (measure_mono_null hsub hae0)
    exact hgt.ne' hf2
  -- Finish: μ {f | vol (T f 1) ≠ 0} = 0
  set Epos : Set Ω := {f : Ω | (volume : Measure ℂ) (T f 1) ≠ 0}
  have hmE : MeasurableSet Epos :=
    (measurableSet_singleton 0).compl.preimage (measurable_volume_trace_Icc 0 1 (by norm_num))
  have hE_stop : stop2 ⁻¹' Epos = Epos := by
    ext f
    simp only [Set.mem_preimage, Epos, Set.mem_ofPred_eq]
    have hT1 : T (stop2 f) 1 = T f 1 := by
      ext u
      simp only [T, Set.mem_image, Set.mem_Icc]
      refine exists_congr fun t => and_congr_right fun ht => ?_
      have hmin : min t.toNNReal 1 = t.toNNReal :=
        min_eq_left (Real.toNNReal_le_iff_le_coe.mpr ht.2)
      simp [stop2, stopMap, X, hmin]
    rw [hT1]
  have hprod_zero : ((μ.map stop2).prod μ) (Epos ×ˢ Epos) = 0 := by
    rw [Measure.prod_apply (hmE.prod hmE)]
    have hzero_ae : ∀ᵐ f1 ∂(μ.map stop2), μ (Prod.mk f1 ⁻¹' (Epos ×ˢ Epos)) = 0 := by
      filter_upwards [hae_zero] with f1 hf1
      by_cases h1 : f1 ∈ Epos
      · have h2 : ∀ᵐ f2 ∂μ, f2 ∈ Eposᶜ := by
          filter_upwards [hf1] with f2 hf2
          rcases hf2 with h | h
          · exact absurd h h1
          · exact fun hc => hc h
        have hpre : Prod.mk f1 ⁻¹' (Epos ×ˢ Epos) = Epos := by
          ext f2; simp [h1]
        rw [hpre]
        exact ae_iff.mp (by simpa [Epos] using h2)
      · have hpre : Prod.mk f1 ⁻¹' (Epos ×ˢ Epos) = ∅ := by
          ext f2; simp [h1]
        rw [hpre, measure_empty]
    have hmeas_sec : Measurable (fun f1 : Ω => μ (Prod.mk f1 ⁻¹' (Epos ×ˢ Epos))) :=
      measurable_measure_prodMk_left (hmE.prod hmE)
    exact (lintegral_eq_zero_iff hmeas_sec).mpr hzero_ae
  rw [Measure.prod_prod, Measure.map_apply ((measurable_stopMap 1).prodMap (measurable_stopMap 1)) hmE,
    hE_stop] at hprod_zero
  have hμE : μ Epos = 0 := by
    rcases mul_eq_zero.mp hprod_zero with h | h <;> exact h
  rw [ae_iff]
  simpa [Epos] using hμE

end Conjectures.BrownianBuriedPoints.SpliceAux
