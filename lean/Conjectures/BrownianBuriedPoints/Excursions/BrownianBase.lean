import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Constructions.Projective

namespace Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase

open MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise

abbrev F := ContinuousMap NNReal ℝ
abbrev Ω := F × F

noncomputable def X (f : Ω) (t : ℝ) : ℂ :=
  (f.1 t.toNNReal : ℂ) + (f.2 t.toNNReal : ℂ) * Complex.I

noncomputable def T (f : Ω) (u : ℝ) : Set ℂ :=
  X f '' Set.Icc 0 u

lemma continuous_X (f : Ω) : Continuous (X f) := by
  unfold X
  fun_prop

lemma measurable_X_eval (t : ℝ) : Measurable (fun f : Ω => X f t) := by
  unfold X
  have h1 : Measurable (fun f : Ω => f.1 t.toNNReal) :=
    (ContinuousMap.measurable_eval t.toNNReal).comp measurable_fst
  have h2 : Measurable (fun f : Ω => f.2 t.toNNReal) :=
    (ContinuousMap.measurable_eval t.toNNReal).comp measurable_snd
  exact (Complex.continuous_ofReal.measurable.comp h1).add
    ((Complex.continuous_ofReal.measurable.comp h2).mul_const Complex.I)

lemma volume_image_sub_left (y : ℂ) (S : Set ℂ) :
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

lemma volume_image_add_left (y : ℂ) (S : Set ℂ) :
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

lemma volume_image_smul_real (r : ℝ) (S : Set ℂ) :
    (volume : Measure ℂ) ((fun x : ℂ => (r : ℂ) * x) '' S) =
      ENNReal.ofReal (|r| ^ 2) * (volume : Measure ℂ) S := by
  have heq : (fun x : ℂ => (r : ℂ) * x) '' S = r • S := by
    ext z
    simp only [Set.mem_image, Set.mem_smul_set, Complex.real_smul]
  rw [heq, Measure.addHaar_smul]
  have hdim : Module.finrank ℝ ℂ = 2 := by
    rw [Complex.equivRealProdCLM.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]
  rw [hdim, abs_pow]

/-! ### Uniqueness of Wiener measure on `C(NNReal, ℝ)` and Brownian symmetries -/

lemma measurableSpace_F_eq_comap :
    (inferInstance : MeasurableSpace F) =
      MeasurableSpace.comap (fun (f : F) (t : ℝ≥0) => f t) MeasurableSpace.pi := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  simp [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
    Function.comp_def]

lemma measure_eq_of_isPreBrownianReal {P₁ P₂ : Measure F}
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

noncomputable def scaleMap (c : ℝ≥0) : F → F :=
  fun f => ⟨fun t => (Real.sqrt c)⁻¹ * f (c * t), by fun_prop⟩

lemma measurable_scaleMap (c : ℝ≥0) : Measurable (scaleMap c) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  show Measurable (fun f : F => (Real.sqrt c)⁻¹ * f (c * t))
  exact (ContinuousMap.measurable_eval (c * t)).const_mul _

lemma measurePreserving_scaleMap {P : Measure F}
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

noncomputable def scaleMap2 (c : ℝ≥0) : Ω → Ω := Prod.map (scaleMap c) (scaleMap c)

lemma measurable_scaleMap2 (c : ℝ≥0) : Measurable (scaleMap2 c) :=
  (measurable_scaleMap c).prodMap (measurable_scaleMap c)

lemma measurePreserving_scaleMap2 {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) {c : ℝ≥0} (hc : c ≠ 0) :
    MeasurePreserving (scaleMap2 c) (P.prod P) (P.prod P) :=
  (measurePreserving_scaleMap hB hc).prod (measurePreserving_scaleMap hB hc)

lemma X_scaleMap2 (c : ℝ≥0) (f : Ω) {t : ℝ} (ht : 0 ≤ t) :
    X (scaleMap2 c f) t = ((Real.sqrt c)⁻¹ : ℂ) * X f ((c : ℝ) * t) := by
  have hct : ((c : ℝ) * t).toNNReal = c * t.toNNReal := by
    ext
    simp [Real.coe_toNNReal t ht, Real.coe_toNNReal ((c : ℝ) * t) (mul_nonneg c.2 ht)]
  change (((Real.sqrt (c : ℝ))⁻¹ * f.1 (c * t.toNNReal) : ℝ) : ℂ) +
      (((Real.sqrt (c : ℝ))⁻¹ * f.2 (c * t.toNNReal) : ℝ) : ℂ) * Complex.I =
    ((Real.sqrt (c : ℝ))⁻¹ : ℂ) *
      ((f.1 ((c : ℝ) * t).toNNReal : ℂ) + (f.2 ((c : ℝ) * t).toNNReal : ℂ) * Complex.I)
  rw [hct]
  push_cast
  ring

noncomputable def shiftMap (t₀ : ℝ≥0) : F → F :=
  fun f => ⟨fun t => f (t₀ + t) - f t₀, by fun_prop⟩

lemma measurable_shiftMap (t₀ : ℝ≥0) : Measurable (shiftMap t₀) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  show Measurable (fun f : F => f (t₀ + t) - f t₀)
  exact (ContinuousMap.measurable_eval (t₀ + t)).sub (ContinuousMap.measurable_eval t₀)

lemma measurePreserving_shiftMap {P : Measure F}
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

noncomputable def shiftMap2 (t₀ : ℝ≥0) : Ω → Ω := Prod.map (shiftMap t₀) (shiftMap t₀)

lemma measurable_shiftMap2 (t₀ : ℝ≥0) : Measurable (shiftMap2 t₀) :=
  (measurable_shiftMap t₀).prodMap (measurable_shiftMap t₀)

lemma measurePreserving_shiftMap2 {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (t₀ : ℝ≥0) :
    MeasurePreserving (shiftMap2 t₀) (P.prod P) (P.prod P) :=
  (measurePreserving_shiftMap hB t₀).prod (measurePreserving_shiftMap hB t₀)

lemma X_shiftMap2 (t₀ : ℝ≥0) (f : Ω) {t : ℝ} (ht : 0 ≤ t) :
    X (shiftMap2 t₀ f) t = X f ((t₀ : ℝ) + t) - X f (t₀ : ℝ) := by
  have ht' : ((t₀ : ℝ) + t).toNNReal = t₀ + t.toNNReal := by
    ext
    simp [Real.coe_toNNReal t ht, Real.coe_toNNReal ((t₀ : ℝ) + t) (add_nonneg t₀.2 ht)]
  have ht0 : ((t₀ : ℝ)).toNNReal = t₀ := Real.toNNReal_coe
  change (((f.1 (t₀ + t.toNNReal) - f.1 t₀ : ℝ) : ℂ) +
      ((f.2 (t₀ + t.toNNReal) - f.2 t₀ : ℝ) : ℂ) * Complex.I) =
    ((f.1 ((t₀ : ℝ) + t).toNNReal : ℂ) + (f.2 ((t₀ : ℝ) + t).toNNReal : ℂ) * Complex.I) -
    ((f.1 ((t₀ : ℝ)).toNNReal : ℂ) + (f.2 ((t₀ : ℝ)).toNNReal : ℂ) * Complex.I)
  rw [ht', ht0]
  push_cast
  ring

noncomputable def stopMap (t₀ : ℝ≥0) : F → F :=
  fun f => ⟨fun t => f (min t t₀), by fun_prop⟩

lemma measurable_stopMap (t₀ : ℝ≥0) : Measurable (stopMap t₀) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  exact ContinuousMap.measurable_eval (min t t₀)

noncomputable def stopMap2 (t₀ : ℝ≥0) : Ω → Ω := Prod.map (stopMap t₀) (stopMap t₀)

lemma measurable_stopMap2 (t₀ : ℝ≥0) : Measurable (stopMap2 t₀) :=
  (measurable_stopMap t₀).prodMap (measurable_stopMap t₀)

lemma X_stopMap2_of_le (t₀ : ℝ≥0) (f : Ω) {t : ℝ} (ht : t ≤ (t₀ : ℝ)) :
    X (stopMap2 t₀ f) t = X f t := by
  have hmin : min t.toNNReal t₀ = t.toNNReal :=
    min_eq_left (Real.toNNReal_le_iff_le_coe.mpr ht)
  simp [stopMap2, stopMap, X, hmin]

/-- Time-reversal of Brownian motion on `[0, q]`, continued after `q` by `x t - x 0`. -/
noncomputable def revFull (q : ℝ≥0) : F → F :=
  fun f => ⟨fun t => f (max t q) - f (q - t), by fun_prop⟩

lemma measurable_revFull (q : ℝ≥0) : Measurable (revFull q) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  show Measurable (fun f : F => f (max t q) - f (q - t))
  exact (ContinuousMap.measurable_eval (max t q)).sub (ContinuousMap.measurable_eval (q - t))

lemma measurePreserving_revFull {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (q : ℝ≥0) :
    MeasurePreserving (revFull q) P P := by
  refine ⟨measurable_revFull q, ?_⟩
  have hpre : IsPreBrownianReal (fun t (x : F) => revFull q x t) P := by
    have hgp : IsGaussianProcess (fun t (x : F) => revFull q x t) P := by
      apply hB.isGaussianProcess.of_isGaussianProcess
      intro t
      refine ⟨{max t q, q - t},
        { toFun := fun y => y ⟨max t q, by simp⟩ - y ⟨q - t, by simp⟩
          map_add' := fun y z => by simp; ring
          map_smul' := fun c y => by simp; ring },
        fun x => rfl⟩
    refine hgp.isPreBrownianReal_of_covariance (fun t => ?_) (fun s t hst => ?_)
    · change ∫ x : F, (x (max t q) - x (q - t)) ∂P = 0
      rw [integral_sub, hB.integral_eval, hB.integral_eval, sub_zero]
      all_goals exact (hB.isGaussianProcess.hasGaussianLaw_eval _).integrable
    · change cov[fun x : F => x (max s q) - x (q - s), fun x : F => x (max t q) - x (q - t); P] = s
      rw [covariance_fun_sub_left, covariance_fun_sub_right, covariance_fun_sub_right,
        hB.covariance_fun_eval, hB.covariance_fun_eval,
        hB.covariance_fun_eval, hB.covariance_fun_eval]
      · have h1 : min (max s q) (max t q) = max s q := min_eq_left (max_le_max_right q hst)
        have h2 : min (max s q) (q - t) = q - t := min_eq_right (tsub_le_self.trans (le_max_right s q))
        have h3 : min (q - s) (max t q) = q - s := min_eq_left (tsub_le_self.trans (le_max_right t q))
        have h4 : min (q - s) (q - t) = q - t := min_eq_right (tsub_le_tsub_left hst q)
        rw [h1, h2, h3, h4]
        by_cases hsq : s ≤ q
        · rw [max_eq_right hsq, NNReal.coe_sub hsq]
          ring
        · push Not at hsq
          rw [max_eq_left hsq.le, tsub_eq_zero_of_le hsq.le]
          simp
      all_goals
        first
        | exact (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
        | exact ((hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two).sub
            ((hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two)
  refine measure_eq_of_isPreBrownianReal ?_ hB
  refine ⟨fun I => ?_⟩
  have hm : Measurable (fun (x : F) => I.restrict (fun t => x t)) :=
    (Finset.measurable_restrict I).comp (Measurable.of_eval fun t => ContinuousMap.measurable_eval t)
  refine ⟨hm.aemeasurable, ?_⟩
  rw [Measure.map_map hm (measurable_revFull q)]
  exact (hpre.hasLaw I).map_eq

noncomputable def revFull2 (q : ℝ≥0) : Ω → Ω := Prod.map (revFull q) (revFull q)

lemma measurable_revFull2 (q : ℝ≥0) : Measurable (revFull2 q) :=
  (measurable_revFull q).prodMap (measurable_revFull q)

lemma measurePreserving_revFull2 {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (q : ℝ≥0) :
    MeasurePreserving (revFull2 q) (P.prod P) (P.prod P) :=
  (measurePreserving_revFull hB q).prod (measurePreserving_revFull hB q)

lemma X_revFull2_of_le (q : ℝ≥0) (f : Ω) {t : ℝ} (ht0 : 0 ≤ t) (htq : t ≤ (q : ℝ)) :
    X (revFull2 q f) t = X f (q : ℝ) - X f ((q : ℝ) - t) := by
  have ht_le : t.toNNReal ≤ q := Real.toNNReal_le_iff_le_coe.mpr htq
  have hmax : max t.toNNReal q = q := max_eq_right ht_le
  have hsub : ((q : ℝ) - t).toNNReal = q - t.toNNReal := by
    ext
    simp [Real.coe_toNNReal ((q : ℝ) - t) (by linarith), NNReal.coe_sub ht_le,
      Real.coe_toNNReal t ht0]
  have hq : ((q : ℝ)).toNNReal = q := Real.toNNReal_coe
  change (((f.1 (max t.toNNReal q) - f.1 (q - t.toNNReal) : ℝ) : ℂ) +
      ((f.2 (max t.toNNReal q) - f.2 (q - t.toNNReal) : ℝ) : ℂ) * Complex.I) =
    ((f.1 ((q : ℝ)).toNNReal : ℂ) + (f.2 ((q : ℝ)).toNNReal : ℂ) * Complex.I) -
    ((f.1 ((q : ℝ) - t).toNNReal : ℂ) + (f.2 ((q : ℝ) - t).toNNReal : ℂ) * Complex.I)
  rw [hmax, hsub, hq]
  push_cast
  ring

/-! ### Joint measurability of Brownian trace and its Lebesgue measure -/

lemma measurableSet_trace_Icc (a b : ℝ) (hab : a ≤ b) :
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

lemma measurable_volume_trace_Icc (a b : ℝ) (hab : a ≤ b) :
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

/-! ### 4th-moment dyadic supremum bound on `[0, 1]` -/

private noncomputable def dyadicMax (k : ℕ) (ω : F) : ℝ≥0∞ :=
  ⨆ j : Fin (2 ^ k),
    ‖ω (((j.1 + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k) - ω ((j.1 : ℝ≥0) / (2 : ℝ≥0) ^ k)‖ₑ

noncomputable def dyadicSum (ω : F) : ℝ≥0∞ :=
  ∑' k : ℕ, dyadicMax k ω

private lemma measurable_dyadicMax (k : ℕ) : Measurable (dyadicMax k) := by
  unfold dyadicMax
  refine Measurable.iSup fun j => ?_
  exact ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).eNorm

lemma measurable_dyadicSum : Measurable dyadicSum := by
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

lemma enorm_le_dyadicSum (ω : F) (h0 : ω 0 = 0) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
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

private lemma ennreal_iSup_sq_le {ι : Sort*} (g : ι → ℝ≥0∞) :
    (⨆ i, g i) ^ 2 ≤ ⨆ i, (g i) ^ 2 := by
  rw [sq, ENNReal.iSup_mul]
  refine iSup_le fun a => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun b => ?_
  rcases le_total (g a) (g b) with hab | hba
  · calc g a * g b ≤ g b * g b := mul_le_mul_left hab _
      _ = (g b) ^ 2 := (sq _).symm
      _ ≤ ⨆ i, (g i) ^ 2 := le_iSup (fun i => (g i) ^ 2) b
  · calc g a * g b ≤ g a * g a := mul_le_mul_right hba _
      _ = (g a) ^ 2 := (sq _).symm
      _ ≤ ⨆ i, (g i) ^ 2 := le_iSup (fun i => (g i) ^ 2) a

private lemma ennreal_iSup_pow4_le {ι : Sort*} (g : ι → ℝ≥0∞) :
    (⨆ i, g i) ^ 4 ≤ ⨆ i, (g i) ^ 4 := by
  have h1 : (⨆ i, g i) ^ 4 = ((⨆ i, g i) ^ 2) ^ 2 := by ring
  rw [h1]
  calc ((⨆ i, g i) ^ 2) ^ 2
      ≤ (⨆ i, (g i) ^ 2) ^ 2 := pow_le_pow_left' (ennreal_iSup_sq_le g) 2
    _ ≤ ⨆ i, ((g i) ^ 2) ^ 2 := ennreal_iSup_sq_le (fun i => (g i) ^ 2)
    _ = ⨆ i, (g i) ^ 4 := by congr 1; ext i; ring

lemma lintegral_dyadicSum_pow4_lt_top {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) :
    ∫⁻ ω, (dyadicSum ω) ^ 4 ∂P < ⊤ := by
  set C := ∫⁻ x : ℝ, ‖x‖ₑ ^ 4 ∂(gaussianReal 0 1)
  have hC : C < ⊤ := lintegral_fourth_gaussianReal_one_lt_top
  set r : ℝ≥0∞ := (7 : ℝ≥0∞) / 8
  have hr_ne0 : r ≠ 0 := ENNReal.div_ne_zero.mpr ⟨by norm_num, by norm_num⟩
  have hr_ne_top : r ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  set W : ℝ≥0∞ := ∑' k : ℕ, r ^ k
  have hW_lt_top : W < ⊤ := by
    dsimp only [W]
    rw [ENNReal.tsum_geometric]
    refine ENNReal.inv_lt_top.mpr ?_
    rw [pos_iff_ne_zero]
    intro h0
    have hle : (1 : ℝ≥0∞) ≤ r := tsub_eq_zero_iff_le.mp h0
    have hlt : r < 1 := by
      show (7 : ℝ≥0∞) / 8 < 1
      rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    exact not_le_of_gt hlt hle
  have hpt : ∀ ω : F, (dyadicSum ω) ^ 4 ≤
      W ^ 4 * ∑' k : ℕ, (r ^ k)⁻¹ ^ 4 * (dyadicMax k ω) ^ 4 := by
    intro ω
    have hsum : dyadicSum ω ≤ W * ⨆ m : ℕ, (r ^ m)⁻¹ * dyadicMax m ω := by
      unfold dyadicSum
      dsimp only [W]
      rw [← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun k => ?_
      calc dyadicMax k ω
          = (r ^ k * (r ^ k)⁻¹) * dyadicMax k ω := by
            rw [ENNReal.mul_inv_cancel (pow_ne_zero k hr_ne0) (ENNReal.pow_ne_top hr_ne_top), one_mul]
        _ = r ^ k * ((r ^ k)⁻¹ * dyadicMax k ω) := mul_assoc _ _ _
        _ ≤ r ^ k * ⨆ m : ℕ, (r ^ m)⁻¹ * dyadicMax m ω :=
            mul_le_mul_right (le_iSup (fun m : ℕ => (r ^ m)⁻¹ * dyadicMax m ω) k) _
    calc (dyadicSum ω) ^ 4
        ≤ (W * ⨆ m : ℕ, (r ^ m)⁻¹ * dyadicMax m ω) ^ 4 := pow_le_pow_left' hsum 4
      _ = W ^ 4 * (⨆ m : ℕ, (r ^ m)⁻¹ * dyadicMax m ω) ^ 4 := mul_pow _ _ 4
      _ ≤ W ^ 4 * ⨆ m : ℕ, ((r ^ m)⁻¹ * dyadicMax m ω) ^ 4 :=
          mul_le_mul_right (ennreal_iSup_pow4_le _) _
      _ ≤ W ^ 4 * ∑' k : ℕ, (r ^ k)⁻¹ ^ 4 * (dyadicMax k ω) ^ 4 := by
          refine mul_le_mul_right (iSup_le fun m => ?_) _
          rw [mul_pow]
          exact le_tsum (f := fun k : ℕ => (r ^ k)⁻¹ ^ 4 * (dyadicMax k ω) ^ 4) m
  have hterm : ∀ k : ℕ, ∫⁻ ω, (r ^ k)⁻¹ ^ 4 * (dyadicMax k ω) ^ 4 ∂P ≤
      C * ((2048 : ℝ≥0∞) / 2401) ^ k := by
    intro k
    have hmax4 : ∀ ω : F, (dyadicMax k ω) ^ 4 ≤ ∑ j : Fin (2 ^ k),
        ‖ω (((j.1 + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k) - ω ((j.1 : ℝ≥0) / (2 : ℝ≥0) ^ k)‖ₑ ^ 4 := by
      intro ω
      unfold dyadicMax
      refine (ennreal_iSup_pow4_le _).trans (iSup_le fun j => ?_)
      exact Finset.single_le_sum (f := fun i : Fin (2 ^ k) =>
        ‖ω (((i.1 + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k) - ω ((i.1 : ℝ≥0) / (2 : ℝ≥0) ^ k)‖ₑ ^ 4)
        (fun _ _ => zero_le) (Finset.mem_univ j)
    have hmeas_j : ∀ j : Fin (2 ^ k), Measurable (fun ω : F =>
        ‖ω (((j.1 + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k) - ω ((j.1 : ℝ≥0) / (2 : ℝ≥0) ^ k)‖ₑ ^ 4) := fun j =>
      (((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).eNorm).pow_const 4
    have hmeas_sum : Measurable (fun ω : F => ∑ j : Fin (2 ^ k),
        ‖ω (((j.1 + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k) - ω ((j.1 : ℝ≥0) / (2 : ℝ≥0) ^ k)‖ₑ ^ 4) :=
      Finset.measurable_sum _ fun j _ => hmeas_j j
    calc ∫⁻ ω, (r ^ k)⁻¹ ^ 4 * (dyadicMax k ω) ^ 4 ∂P
        ≤ ∫⁻ ω, (r ^ k)⁻¹ ^ 4 * ∑ j : Fin (2 ^ k),
            ‖ω (((j.1 + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k) - ω ((j.1 : ℝ≥0) / (2 : ℝ≥0) ^ k)‖ₑ ^ 4 ∂P :=
          lintegral_mono fun ω => mul_le_mul_right (hmax4 ω) _
      _ = (r ^ k)⁻¹ ^ 4 * ∑ j : Fin (2 ^ k),
            ∫⁻ ω, ‖ω (((j.1 + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k) -
              ω ((j.1 : ℝ≥0) / (2 : ℝ≥0) ^ k)‖ₑ ^ 4 ∂P := by
          rw [lintegral_const_mul _ hmeas_sum,
            lintegral_finset_sum_aux P Finset.univ _ fun j _ => hmeas_j j]
      _ = (r ^ k)⁻¹ ^ 4 * ((2 ^ k : ℕ) * (((2 : ℝ≥0∞)⁻¹ ^ k) ^ 2 * C)) := by
          congr 1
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
      _ = C * ((2048 : ℝ≥0∞) / 2401) ^ k := by
          have hstep : (r ^ k)⁻¹ ^ 4 * ((2 ^ k : ℕ) * (((2 : ℝ≥0∞)⁻¹ ^ k) ^ 2 * C)) =
              C * (((r⁻¹ ^ 4) * (2 : ℝ≥0∞)⁻¹) ^ k) := by
            have h2 : ((2 ^ k : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ k := by norm_cast
            rw [h2]
            have h3 : (2 : ℝ≥0∞) ^ k * (((2 : ℝ≥0∞)⁻¹) ^ k) ^ 2 = ((2 : ℝ≥0∞)⁻¹) ^ k := by
              calc (2 : ℝ≥0∞) ^ k * (((2 : ℝ≥0∞)⁻¹) ^ k) ^ 2
                  = ((2 : ℝ≥0∞) ^ k * ((2 : ℝ≥0∞)⁻¹) ^ k) * ((2 : ℝ≥0∞)⁻¹) ^ k := by ring
                _ = 1 * ((2 : ℝ≥0∞)⁻¹) ^ k := by
                    rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
                _ = ((2 : ℝ≥0∞)⁻¹) ^ k := one_mul _
            have h4 : (r ^ k)⁻¹ ^ 4 = (r⁻¹ ^ 4) ^ k := by
              rw [ENNReal.inv_pow, ← pow_mul, mul_comm k 4, pow_mul]
            rw [h4, mul_pow]
            calc (r⁻¹ ^ 4) ^ k * ((2 : ℝ≥0∞) ^ k * (((2 : ℝ≥0∞)⁻¹ ^ k) ^ 2 * C))
                = (r⁻¹ ^ 4) ^ k * (((2 : ℝ≥0∞) ^ k * ((2 : ℝ≥0∞)⁻¹ ^ k) ^ 2) * C) := by ring
              _ = (r⁻¹ ^ 4) ^ k * (((2 : ℝ≥0∞)⁻¹) ^ k * C) := by rw [h3]
              _ = C * ((r⁻¹ ^ 4) ^ k * ((2 : ℝ≥0∞)⁻¹) ^ k) := by ring
          rw [hstep]
          congr 2
          show ((7 / 8 : ℝ≥0∞)⁻¹) ^ 4 * (2 : ℝ≥0∞)⁻¹ = (2048 : ℝ≥0∞) / 2401
          rw [ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_pow, ← ENNReal.inv_pow]
          have h8 : (8 : ℝ≥0∞) ^ 4 = 4096 := by norm_num
          have h7 : (7 : ℝ≥0∞) ^ 4 = 2401 := by norm_num
          rw [h8, h7]
          have h4096 : (4096 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 2048 := by
            rw [show (4096 : ℝ≥0∞) = 2048 * 2 by norm_num, mul_assoc,
              ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
          calc (2401 : ℝ≥0∞)⁻¹ * 4096 * (2 : ℝ≥0∞)⁻¹
              = (2401 : ℝ≥0∞)⁻¹ * (4096 * (2 : ℝ≥0∞)⁻¹) := by ring
            _ = (2401 : ℝ≥0∞)⁻¹ * 2048 := by rw [h4096]
  have hmeas_tsum : Measurable (fun ω : F => ∑' k : ℕ, (r ^ k)⁻¹ ^ 4 * (dyadicMax k ω) ^ 4) := by
    have heq : (fun ω : F => ∑' k : ℕ, (r ^ k)⁻¹ ^ 4 * (dyadicMax k ω) ^ 4) =
        fun ω => ⨆ n : ℕ, ∑ k ∈ Finset.range n, (r ^ k)⁻¹ ^ 4 * (dyadicMax k ω) ^ 4 := by
      ext ω; exact ENNReal.tsum_eq_iSup_nat
    rw [heq]
    exact Measurable.iSup fun n => Finset.measurable_sum _ fun k _ =>
      ((measurable_dyadicMax k).pow_const 4).const_mul _
  calc ∫⁻ ω, (dyadicSum ω) ^ 4 ∂P
      ≤ ∫⁻ ω, W ^ 4 * ∑' k : ℕ, (r ^ k)⁻¹ ^ 4 * (dyadicMax k ω) ^ 4 ∂P := lintegral_mono hpt
    _ = W ^ 4 * ∫⁻ ω, ∑' k : ℕ, (r ^ k)⁻¹ ^ 4 * (dyadicMax k ω) ^ 4 ∂P :=
        lintegral_const_mul _ hmeas_tsum
    _ = W ^ 4 * ∑' k : ℕ, ∫⁻ ω, (r ^ k)⁻¹ ^ 4 * (dyadicMax k ω) ^ 4 ∂P := by
        rw [lintegral_tsum (fun k => (((measurable_dyadicMax k).pow_const 4).const_mul _).aemeasurable)]
    _ ≤ W ^ 4 * ∑' k : ℕ, C * ((2048 : ℝ≥0∞) / 2401) ^ k :=
        mul_le_mul_right (tsum_le_tsum hterm) _
    _ = W ^ 4 * (C * ∑' k : ℕ, ((2048 : ℝ≥0∞) / 2401) ^ k) := by rw [ENNReal.tsum_mul_left]
    _ < ⊤ := by
        refine ENNReal.mul_lt_top (ENNReal.pow_lt_top hW_lt_top) (ENNReal.mul_lt_top hC ?_)
        rw [ENNReal.tsum_geometric]
        refine ENNReal.inv_lt_top.mpr ?_
        rw [pos_iff_ne_zero]
        intro h0
        have hle : (1 : ℝ≥0∞) ≤ (2048 : ℝ≥0∞) / 2401 := tsub_eq_zero_iff_le.mp h0
        have hlt : (2048 : ℝ≥0∞) / 2401 < 1 := by
          rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
          norm_num
        exact not_le_of_gt hlt hle

lemma lintegral_dyadicSum_lt_top {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) :
    ∫⁻ ω, dyadicSum ω ∂P < ⊤ := by
  have hpt : ∀ ω : F, dyadicSum ω ≤ 1 + (dyadicSum ω) ^ 4 := by
    intro ω
    by_cases h : dyadicSum ω ≤ 1
    · exact h.trans le_self_add
    · push Not at h
      refine le_trans ?_ le_add_self
      calc dyadicSum ω = 1 ^ 3 * dyadicSum ω := by simp
        _ ≤ (dyadicSum ω) ^ 3 * dyadicSum ω := mul_le_mul_left (pow_le_pow_left' h.le 3) _
        _ = (dyadicSum ω) ^ 4 := by ring
  calc ∫⁻ ω, dyadicSum ω ∂P
      ≤ ∫⁻ ω, (1 + (dyadicSum ω) ^ 4) ∂P := lintegral_mono hpt
    _ = 1 + ∫⁻ ω, (dyadicSum ω) ^ 4 ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨by norm_num, lintegral_dyadicSum_pow4_lt_top hB⟩

lemma lintegral_volume_T_one_lt_top {P : Measure F} [IsProbabilityMeasure P]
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

/-! ### Independence of `stopMap`, increment, and `shiftMap` for general times -/

lemma measurePreserving_prod4 {α β γ δ : Type*}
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

lemma indepFun_stopMap_shiftMap {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (t₀ : ℝ≥0) :
    IndepFun (stopMap t₀) (shiftMap t₀) P := by
  have hsh := (hB.indepFun_shift t₀).symm
  have h1 : MeasurableSpace.comap (stopMap t₀) (inferInstance : MeasurableSpace F) ≤
      MeasurableSpace.comap (fun (x : F) (t : Set.Iic t₀) => x t.1) MeasurableSpace.pi := by
    rw [measurableSpace_F_eq_comap, MeasurableSpace.comap_comp]
    let g : (Set.Iic t₀ → ℝ) → (ℝ≥0 → ℝ) := fun y t =>
      y ⟨min t t₀, Set.mem_Iic.mpr (min_le_right t t₀)⟩
    have hmeas : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
    have hcomp : ((fun (f : F) (t : ℝ≥0) => f t) ∘ stopMap t₀) =
        g ∘ (fun (x : F) (t : Set.Iic t₀) => x t.1) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hmeas.comap_le
  have h2 : MeasurableSpace.comap (shiftMap t₀) (inferInstance : MeasurableSpace F) ≤
      MeasurableSpace.comap (fun (x : F) (t : ℝ≥0) => x (t₀ + t) - x t₀) MeasurableSpace.pi := by
    rw [measurableSpace_F_eq_comap, MeasurableSpace.comap_comp]
    rfl
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hsh h2) h1

lemma map_stopMap2_shiftMap2 {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (t₀ : ℝ≥0) :
    (P.prod P).map (fun f : Ω => (stopMap2 t₀ f, shiftMap2 t₀ f)) =
      ((P.prod P).map (stopMap2 t₀)).prod (P.prod P) := by
  let ψ : F → F × F := fun x => (stopMap t₀ x, shiftMap t₀ x)
  have hmψ : Measurable ψ := (measurable_stopMap t₀).prodMk (measurable_shiftMap t₀)
  have h1d : P.map ψ = (P.map (stopMap t₀)).prod P := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_stopMap t₀).aemeasurable
      (measurable_shiftMap t₀).aemeasurable).mp (indepFun_stopMap_shiftMap hB t₀),
      (measurePreserving_shiftMap hB t₀).map_eq]
  have hP1 : IsProbabilityMeasure (P.map (stopMap t₀)) :=
    (Measure.isProbabilityMeasure_map_iff (f := stopMap t₀)
      (measurable_stopMap t₀).aemeasurable).mpr inferInstance
  let resh : (F × F) × (F × F) → Ω × Ω := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hmp : MeasurePreserving resh
      (((P.map (stopMap t₀)).prod P).prod ((P.map (stopMap t₀)).prod P))
      (((P.map (stopMap t₀)).prod (P.map (stopMap t₀))).prod (P.prod P)) :=
    measurePreserving_prod4 (P.map (stopMap t₀)) P (P.map (stopMap t₀)) P
  have hcomp : (fun f : Ω => (stopMap2 t₀ f, shiftMap2 t₀ f)) = resh ∘ Prod.map ψ ψ := rfl
  rw [hcomp, ← Measure.map_map hmp.measurable (hmψ.prodMap hmψ),
    ← Measure.map_prod_map P P hmψ hmψ, h1d, hmp.map_eq]
  dsimp only [stopMap2]
  rw [(Measure.map_prod_map P P (measurable_stopMap t₀) (measurable_stopMap t₀)).symm]

lemma measure_stop_inter_shift {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (t₀ : ℝ≥0)
    {A B : Set Ω} (hA : MeasurableSet A) (hB' : MeasurableSet B) :
    (P.prod P) ((stopMap2 t₀ ⁻¹' A) ∩ (shiftMap2 t₀ ⁻¹' B)) =
      (P.prod P) (stopMap2 t₀ ⁻¹' A) * (P.prod P) B := by
  have hm : Measurable (fun f : Ω => (stopMap2 t₀ f, shiftMap2 t₀ f)) :=
    (measurable_stopMap2 t₀).prodMk (measurable_shiftMap2 t₀)
  have hpre : (stopMap2 t₀ ⁻¹' A) ∩ (shiftMap2 t₀ ⁻¹' B) =
      (fun f : Ω => (stopMap2 t₀ f, shiftMap2 t₀ f)) ⁻¹' (A ×ˢ B) := rfl
  rw [hpre, ← Measure.map_apply hm (hA.prod hB'), map_stopMap2_shiftMap2 hB t₀,
    Measure.prod_prod, Measure.map_apply (measurable_stopMap2 t₀) hA]

noncomputable def gauss2D (v : ℝ≥0) : Measure ℂ :=
  ((gaussianReal 0 v).prod (gaussianReal 0 v)).map Complex.measurableEquivRealProd.symm

instance instIsProbabilityMeasureGauss2D (v : ℝ≥0) : IsProbabilityMeasure (gauss2D v) :=
  (Measure.isProbabilityMeasure_map_iff
    Complex.measurableEquivRealProd.symm.measurable.aemeasurable).mpr inferInstance

lemma gauss2D_ac_volume {v : ℝ≥0} (hv : v ≠ 0) : gauss2D v ≪ (volume : Measure ℂ) := by
  have h1 : gaussianReal 0 v ≪ (volume : Measure ℝ) := gaussianReal_absolutelyContinuous 0 hv
  have h2 : (gaussianReal 0 v).prod (gaussianReal 0 v) ≪ (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact h1.prod h1
  have h3 := h2.map Complex.measurableEquivRealProd.symm.measurable
  have hvol_map : (volume : Measure (ℝ × ℝ)).map Complex.measurableEquivRealProd.symm =
      (volume : Measure ℂ) :=
    Complex.volume_preserving_equiv_real_prod.symm.map_eq
  rwa [hvol_map] at h3

lemma volume_ac_gauss2D {v : ℝ≥0} (hv : v ≠ 0) : (volume : Measure ℂ) ≪ gauss2D v := by
  have h1 : (volume : Measure ℝ) ≪ gaussianReal 0 v := gaussianReal_absolutelyContinuous' 0 hv
  have h2 : (volume : Measure (ℝ × ℝ)) ≪ (gaussianReal 0 v).prod (gaussianReal 0 v) := by
    rw [Measure.volume_eq_prod]
    exact h1.prod h1
  have h3 := h2.map Complex.measurableEquivRealProd.symm.measurable
  have hvol_map : (volume : Measure (ℝ × ℝ)).map Complex.measurableEquivRealProd.symm =
      (volume : Measure ℂ) :=
    Complex.volume_preserving_equiv_real_prod.symm.map_eq
  rwa [hvol_map] at h3

private lemma indepFun_shiftMap_stop_inc_general {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) {b c : ℝ≥0} (hbc : b ≤ c) :
    IndepFun (shiftMap c) (fun x : F => (stopMap b x, x c - x b)) P := by
  have hsh := hB.indepFun_shift c
  have h1 : MeasurableSpace.comap (shiftMap c) (inferInstance : MeasurableSpace F) ≤
      MeasurableSpace.comap (fun (x : F) (t : ℝ≥0) => x (c + t) - x c) MeasurableSpace.pi := by
    rw [measurableSpace_F_eq_comap, MeasurableSpace.comap_comp]
    rfl
  have h2a : MeasurableSpace.comap (stopMap b) (inferInstance : MeasurableSpace F) ≤
      MeasurableSpace.comap (fun (x : F) (t : Set.Iic c) => x t.1) MeasurableSpace.pi := by
    rw [measurableSpace_F_eq_comap, MeasurableSpace.comap_comp]
    let g : (Set.Iic c → ℝ) → (ℝ≥0 → ℝ) := fun y t =>
      y ⟨min t b, Set.mem_Iic.mpr ((min_le_right t b).trans hbc)⟩
    have hmeas : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
    have hcomp : ((fun (f : F) (t : ℝ≥0) => f t) ∘ stopMap b) =
        g ∘ (fun (x : F) (t : Set.Iic c) => x t.1) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hmeas.comap_le
  have h2b : MeasurableSpace.comap (fun x : F => x c - x b) inferInstance ≤
      MeasurableSpace.comap (fun (x : F) (t : Set.Iic c) => x t.1) MeasurableSpace.pi := by
    let g : (Set.Iic c → ℝ) → ℝ := fun y =>
      y ⟨c, Set.mem_Iic.mpr le_rfl⟩ - y ⟨b, Set.mem_Iic.mpr hbc⟩
    have hmeas : Measurable g := (measurable_pi_apply _).sub (measurable_pi_apply _)
    have hcomp : (fun x : F => x c - x b) =
        g ∘ (fun (x : F) (t : Set.Iic c) => x t.1) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hmeas.comap_le
  have h2 : MeasurableSpace.comap (fun x : F => (stopMap b x, x c - x b)) inferInstance ≤
      MeasurableSpace.comap (fun (x : F) (t : Set.Iic c) => x t.1) MeasurableSpace.pi := by
    change MeasurableSpace.comap (fun x : F => (stopMap b x, x c - x b))
        (MeasurableSpace.comap Prod.fst inferInstance ⊔ MeasurableSpace.comap Prod.snd inferInstance) ≤ _
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    exact sup_le h2a h2b
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hsh h2) h1

private lemma indepFun_inc_stop_general {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) {b c : ℝ≥0} (hbc : b ≤ c) :
    IndepFun (fun x : F => x c - x b) (stopMap b) P := by
  have hsh := hB.indepFun_shift b
  have h1 : MeasurableSpace.comap (fun x : F => x c - x b) inferInstance ≤
      MeasurableSpace.comap (fun (x : F) (t : ℝ≥0) => x (b + t) - x b) MeasurableSpace.pi := by
    have hmeas : Measurable (fun (y : ℝ≥0 → ℝ) => y (c - b)) := measurable_pi_apply (c - b)
    have hcomp : (fun x : F => x c - x b) = (fun (y : ℝ≥0 → ℝ) => y (c - b)) ∘
        (fun (x : F) (t : ℝ≥0) => x (b + t) - x b) := by
      ext x
      simp [add_tsub_cancel_of_le hbc]
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hmeas.comap_le
  have h2 : MeasurableSpace.comap (stopMap b) (inferInstance : MeasurableSpace F) ≤
      MeasurableSpace.comap (fun (x : F) (t : Set.Iic b) => x t.1) MeasurableSpace.pi := by
    rw [measurableSpace_F_eq_comap, MeasurableSpace.comap_comp]
    let g : (Set.Iic b → ℝ) → (ℝ≥0 → ℝ) := fun y t =>
      y ⟨min t b, Set.mem_Iic.mpr (min_le_right t b)⟩
    have hmeas : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
    have hcomp : ((fun (f : F) (t : ℝ≥0) => f t) ∘ stopMap b) =
        g ∘ (fun (x : F) (t : Set.Iic b) => x t.1) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hmeas.comap_le
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hsh h2) h1

private lemma map_triple_1d_general {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) {b c : ℝ≥0} (hbc : b ≤ c) :
    P.map (fun x : F => (stopMap b x, (x c - x b, shiftMap c x))) =
      (P.map (stopMap b)).prod ((gaussianReal 0 (c - b)).prod P) := by
  have hm_stop : Measurable (stopMap b) := measurable_stopMap b
  have hm_inc : Measurable (fun x : F => x c - x b) :=
    (ContinuousMap.measurable_eval c).sub (ContinuousMap.measurable_eval b)
  have hm_sh : Measurable (shiftMap c) := measurable_shiftMap c
  have hind1 : P.map (fun x : F => ((stopMap b x, x c - x b), shiftMap c x)) =
      (P.map (fun x : F => (stopMap b x, x c - x b))).prod (P.map (shiftMap c)) :=
    (indepFun_iff_map_prod_eq_prod_map_map (hm_stop.prodMk hm_inc).aemeasurable
      hm_sh.aemeasurable).mp (indepFun_shiftMap_stop_inc_general hB hbc).symm
  have hind2 : P.map (fun x : F => (stopMap b x, x c - x b)) =
      (P.map (stopMap b)).prod (P.map (fun x : F => x c - x b)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hm_stop.aemeasurable hm_inc.aemeasurable).mp
      (indepFun_inc_stop_general hB hbc).symm
  have hlaw_inc : P.map (fun x : F => x c - x b) = gaussianReal 0 (c - b) := by
    have h := hB.hasLaw_sub c b
    have hd : nndist c.1 b.1 = c - b := by
      apply NNReal.eq
      rw [coe_nndist, Real.dist_eq]
      change |(c : ℝ) - (b : ℝ)| = ((c - b : ℝ≥0) : ℝ)
      rw [NNReal.coe_sub hbc, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hbc))]
    have h' : HasLaw (fun x : F => x c - x b) (gaussianReal 0 (c - b)) P := by
      convert h using 2
      exact hd.symm
    exact h'.map_eq
  have hlaw_sh : P.map (shiftMap c) = P := (measurePreserving_shiftMap hB c).map_eq
  have hmap_assoc : P.map (fun x : F => (stopMap b x, (x c - x b, shiftMap c x))) =
      (P.map (fun x : F => ((stopMap b x, x c - x b), shiftMap c x))).map
        MeasurableEquiv.prodAssoc := by
    rw [Measure.map_map (MeasurableEquiv.prodAssoc).measurable ((hm_stop.prodMk hm_inc).prodMk hm_sh)]
    rfl
  have hP1 : IsProbabilityMeasure (P.map (stopMap b)) :=
    (Measure.isProbabilityMeasure_map_iff (f := stopMap b) hm_stop.aemeasurable).mpr inferInstance
  rw [hmap_assoc, hind1, hind2, hlaw_inc, hlaw_sh]
  exact (measurePreserving_prodAssoc (P.map (stopMap b)) (gaussianReal 0 (c - b)) P).map_eq

lemma map_triple_2d_general {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) {b c : ℝ≥0} (hbc : b ≤ c) :
    (P.prod P).map (fun f : Ω => (stopMap2 b f, (X f (c : ℝ) - X f (b : ℝ), shiftMap2 c f))) =
      ((P.prod P).map (stopMap2 b)).prod ((gauss2D (c - b)).prod (P.prod P)) := by
  let μ := P.prod P
  let ν := gauss2D (c - b)
  let ψ : F → F × (ℝ × F) := fun x => (stopMap b x, (x c - x b, shiftMap c x))
  have hmψ : Measurable ψ :=
    (measurable_stopMap b).prodMk (((ContinuousMap.measurable_eval c).sub
      (ContinuousMap.measurable_eval b)).prodMk (measurable_shiftMap c))
  let resh : (F × (ℝ × F)) × (F × (ℝ × F)) → Ω × (ℂ × Ω) := fun p =>
    ((p.1.1, p.2.1), (Complex.measurableEquivRealProd.symm (p.1.2.1, p.2.2.1), (p.1.2.2, p.2.2.2)))
  have hP1 : IsProbabilityMeasure (P.map (stopMap b)) :=
    (Measure.isProbabilityMeasure_map_iff (f := stopMap b) (measurable_stopMap b).aemeasurable).mpr
      inferInstance
  have hmp_resh : MeasurePreserving resh
      (((P.map (stopMap b)).prod ((gaussianReal 0 (c - b)).prod P)).prod
        ((P.map (stopMap b)).prod ((gaussianReal 0 (c - b)).prod P)))
      (((P.map (stopMap b)).prod (P.map (stopMap b))).prod (ν.prod μ)) := by
    have h1 := measurePreserving_prod4 (P.map (stopMap b)) ((gaussianReal 0 (c - b)).prod P)
      (P.map (stopMap b)) ((gaussianReal 0 (c - b)).prod P)
    have h2 := (MeasurePreserving.id ((P.map (stopMap b)).prod (P.map (stopMap b)))).prod
      (measurePreserving_prod4 (gaussianReal 0 (c - b)) P (gaussianReal 0 (c - b)) P)
    have h3 : MeasurePreserving (Prod.map id (Prod.map Complex.measurableEquivRealProd.symm id))
        (((P.map (stopMap b)).prod (P.map (stopMap b))).prod
          (((gaussianReal 0 (c - b)).prod (gaussianReal 0 (c - b))).prod (P.prod P)))
        (((P.map (stopMap b)).prod (P.map (stopMap b))).prod (ν.prod μ)) :=
      (MeasurePreserving.id _).prod
        ((MeasurePreserving.mk Complex.measurableEquivRealProd.symm.measurable rfl).prod
          (MeasurePreserving.id _))
    exact h3.comp (h2.comp h1)
  have hcomp : (fun f : Ω => (stopMap2 b f, (X f (c : ℝ) - X f (b : ℝ), shiftMap2 c f))) =
      resh ∘ Prod.map ψ ψ := by
    ext f
    · rfl
    · rfl
    · simp only [Function.comp_apply, resh, ψ, X,
        Complex.measurableEquivRealProd_symm_apply, Real.toNNReal_coe]
      apply Complex.ext <;> simp
    · rfl
    · rfl
  rw [hcomp, ← Measure.map_map hmp_resh.measurable (hmψ.prodMap hmψ)]
  have hprod : μ.map (Prod.map ψ ψ) =
      ((P.map (stopMap b)).prod ((gaussianReal 0 (c - b)).prod P)).prod
        ((P.map (stopMap b)).prod ((gaussianReal 0 (c - b)).prod P)) := by
    rw [← Measure.map_prod_map _ _ hmψ hmψ, map_triple_1d_general hB hbc]
  rw [hprod, hmp_resh.map_eq]
  dsimp only [stopMap2, ν, μ]
  rw [(Measure.map_prod_map P P (measurable_stopMap b) (measurable_stopMap b)).symm]

/-! ### Planar Brownian trace has Lebesgue measure zero a.s., and endpoint avoidance -/

lemma ae_volume_T_eq_zero {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) :
    ∀ᵐ f ∂(P.prod P), (volume : Measure ℂ) (T f 1) = 0 := by
  let μ := P.prod P
  set c := ∫⁻ f, (volume : Measure ℂ) (T f 1) ∂μ
  have hc_lt_top : c < ⊤ := lintegral_volume_T_one_lt_top hB
  have hscale3 : ∫⁻ f, (volume : Measure ℂ) (T f 3) ∂μ = 3 * c := by
    have hmp : MeasurePreserving (scaleMap2 3) μ μ :=
      measurePreserving_scaleMap2 hB (by norm_num)
    have hTsc : ∀ f : Ω, T (scaleMap2 3 f) 1 = (fun z : ℂ => ((Real.sqrt 3)⁻¹ : ℂ) * z) '' T f 3 := by
      intro f
      ext z
      simp only [T, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        refine ⟨X f (3 * t), ⟨3 * t, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
        exact (X_scaleMap2 3 f ht0).symm
      · rintro ⟨w, ⟨u, ⟨hu0, hu3⟩, rfl⟩, rfl⟩
        refine ⟨u / 3, ⟨by linarith, by linarith⟩, ?_⟩
        rw [X_scaleMap2 3 f (by linarith)]
        have h3u : ((3 : ℝ≥0) : ℝ) * (u / 3) = u := by norm_num; ring
        rw [h3u]
        rfl
    have hvol_sc : ∀ f : Ω, (volume : Measure ℂ) (T (scaleMap2 3 f) 1) =
        (3 : ℝ≥0∞)⁻¹ * (volume : Measure ℂ) (T f 3) := by
      intro f
      rw [hTsc f]
      have h := volume_image_smul_real (Real.sqrt 3)⁻¹ (T f 3)
      have hsq : |(Real.sqrt (3 : ℝ))⁻¹| ^ 2 = (3 : ℝ)⁻¹ := by
        rw [abs_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (by norm_num)]
      rw [hsq] at h
      simpa [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3)] using h
    have hint : c = (3 : ℝ≥0∞)⁻¹ * ∫⁻ f, (volume : Measure ℂ) (T f 3) ∂μ := by
      calc c = ∫⁻ f, (volume : Measure ℂ) (T (scaleMap2 3 f) 1) ∂μ :=
            (hmp.lintegral_comp (measurable_volume_trace_Icc 0 1 (by norm_num))).symm
        _ = ∫⁻ f, (3 : ℝ≥0∞)⁻¹ * (volume : Measure ℂ) (T f 3) ∂μ := by simp_rw [hvol_sc]
        _ = (3 : ℝ≥0∞)⁻¹ * ∫⁻ f, (volume : Measure ℂ) (T f 3) ∂μ :=
            lintegral_const_mul _ (measurable_volume_trace_Icc 0 3 (by norm_num))
    calc ∫⁻ f, (volume : Measure ℂ) (T f 3) ∂μ
        = 3 * ((3 : ℝ≥0∞)⁻¹ * ∫⁻ f, (volume : Measure ℂ) (T f 3) ∂μ) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      _ = 3 * c := by rw [hint]
  have hshift_vol : ∀ t₀ : ℝ≥0,
      ∫⁻ f, (volume : Measure ℂ) (X f '' Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + 1)) ∂μ = c := by
    intro t₀
    have hmp : MeasurePreserving (shiftMap2 t₀) μ μ := measurePreserving_shiftMap2 hB t₀
    have hTsh : ∀ f : Ω, X f '' Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + 1) =
        (fun z : ℂ => X f t₀ + z) '' T (shiftMap2 t₀ f) 1 := by
      intro f
      ext z
      simp only [T, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
        refine ⟨X (shiftMap2 t₀ f) (u - t₀), ⟨u - t₀, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
        rw [X_shiftMap2 t₀ f (by linarith)]
        ring_nf
      · rintro ⟨w, ⟨t, ⟨ht0, ht1⟩, rfl⟩, rfl⟩
        refine ⟨(t₀ : ℝ) + t, ⟨by linarith, by linarith⟩, ?_⟩
        rw [X_shiftMap2 t₀ f ht0]
        ring
    have hv : ∀ f : Ω, (volume : Measure ℂ) (X f '' Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + 1)) =
        (volume : Measure ℂ) (T (shiftMap2 t₀ f) 1) := fun f => by
      rw [hTsh f, volume_image_add_left]
    simp_rw [hv]
    exact hmp.lintegral_comp (measurable_volume_trace_Icc 0 1 (by norm_num))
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
        have h := hshift_vol 1; norm_num at h; exact h
      have h23 : ∫⁻ f, (volume : Measure ℂ) (X f '' Set.Icc (2 : ℝ) 3) ∂μ = c := by
        have h := hshift_vol 2; norm_num at h; exact h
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
  let ν : Measure ℂ := gauss2D 1
  let Φ : Ω → Ω × (ℂ × Ω) := fun f => (stopMap2 1 f, (X f 2 - X f 1, shiftMap2 2 f))
  have hmΦ : Measurable Φ :=
    (measurable_stopMap2 1).prodMk
      (((measurable_X_eval 2).sub (measurable_X_eval 1)).prodMk (measurable_shiftMap2 2))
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
    have hT1 : T (stopMap2 1 f) 1 = T f 1 := by
      ext u
      simp only [T, Set.mem_image, Set.mem_Icc]
      refine exists_congr fun t => and_congr_right fun ht => ?_
      rw [X_stopMap2_of_le 1 f (by simpa using ht.2)]
    have hX1 : X (stopMap2 1 f) 1 = X f 1 := X_stopMap2_of_le 1 f (by norm_num)
    have hT23 : (fun w : ℂ => X (stopMap2 1 f) 1 + (X f 2 - X f 1) + w) '' T (shiftMap2 2 f) 1 =
        X f '' Set.Icc 2 3 := by
      rw [hX1]
      ext u
      simp only [T, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨w, ⟨t, ⟨ht0, ht1⟩, rfl⟩, rfl⟩
        refine ⟨2 + t, ⟨by linarith, by linarith⟩, ?_⟩
        rw [X_shiftMap2 2 f ht0]
        simp only [NNReal.coe_ofNat]; ring
      · rintro ⟨s, ⟨hs2, hs3⟩, rfl⟩
        refine ⟨X (shiftMap2 2 f) (s - 2), ⟨s - 2, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
        rw [X_shiftMap2 2 f (by linarith)]
        simp only [NNReal.coe_ofNat]
        rw [show (2 : ℝ) + (s - 2) = s by ring]
        ring
    dsimp [g_ov, Φ]
    rw [hT1, hT23]
  have hint_prod : ∫⁻ p : Ω × (ℂ × Ω), g_ov p ∂((μ.map (stopMap2 1)).prod (ν.prod μ)) = 0 := by
    have hmap := map_triple_2d_general hB (by norm_num : (1 : ℝ≥0) ≤ 2)
    have hsub21 : ((2 : ℝ≥0) - 1 : ℝ≥0) = 1 := by
      apply NNReal.eq; rw [NNReal.coe_sub (by norm_num)]; norm_num
    rw [hsub21] at hmap
    have hmap' : μ.map Φ = (μ.map (stopMap2 1)).prod (ν.prod μ) := by
      simpa [μ, ν, Φ] using hmap
    rw [← hmap', lintegral_map hmg hmΦ]
    simp_rw [hcomp_ov]
    exact hoverlap_zero
  have hP1 : IsProbabilityMeasure (μ.map (stopMap2 1)) :=
    (Measure.isProbabilityMeasure_map_iff (f := stopMap2 1)
      (measurable_stopMap2 1).aemeasurable).mpr inferInstance
  have hν_ac : (volume : Measure ℂ) ≪ ν := volume_ac_gauss2D one_ne_zero
  have hae_zero : ∀ᵐ f1 ∂(μ.map (stopMap2 1)), ∀ᵐ f2 ∂μ,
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
  set Epos : Set Ω := {f : Ω | (volume : Measure ℂ) (T f 1) ≠ 0}
  have hmE : MeasurableSet Epos :=
    (measurableSet_singleton 0).compl.preimage (measurable_volume_trace_Icc 0 1 (by norm_num))
  have hE_stop : stopMap2 1 ⁻¹' Epos = Epos := by
    ext f
    simp only [Set.mem_preimage, Epos, Set.mem_ofPred_eq]
    have hT1 : T (stopMap2 1 f) 1 = T f 1 := by
      ext u
      simp only [T, Set.mem_image, Set.mem_Icc]
      refine exists_congr fun t => and_congr_right fun ht => ?_
      rw [X_stopMap2_of_le 1 f (by simpa using ht.2)]
    rw [hT1]
  have hprod_zero : ((μ.map (stopMap2 1)).prod μ) (Epos ×ˢ Epos) = 0 := by
    rw [Measure.prod_apply (hmE.prod hmE)]
    have hzero_ae : ∀ᵐ f1 ∂(μ.map (stopMap2 1)), μ (Prod.mk f1 ⁻¹' (Epos ×ˢ Epos)) = 0 := by
      filter_upwards [hae_zero] with f1 hf1
      by_cases h1 : f1 ∈ Epos
      · have h2 : ∀ᵐ f2 ∂μ, f2 ∈ Eposᶜ := by
          filter_upwards [hf1] with f2 hf2
          rcases hf2 with h | h
          · exact absurd h h1
          · exact fun hc => hc h
        have hpre : Prod.mk f1 ⁻¹' (Epos ×ˢ Epos) = Epos := by ext f2; simp [h1]
        rw [hpre]
        exact ae_iff.mp (by simpa [Epos] using h2)
      · have hpre : Prod.mk f1 ⁻¹' (Epos ×ˢ Epos) = ∅ := by ext f2; simp [h1]
        rw [hpre, measure_empty]
    have hmeas_sec : Measurable (fun f1 : Ω => μ (Prod.mk f1 ⁻¹' (Epos ×ˢ Epos))) :=
      measurable_measure_prodMk_left (hmE.prod hmE)
    exact (lintegral_eq_zero_iff hmeas_sec).mpr hzero_ae
  rw [Measure.prod_prod, Measure.map_apply (measurable_stopMap2 1) hmE, hE_stop] at hprod_zero
  have hμE : μ Epos = 0 := by
    rcases mul_eq_zero.mp hprod_zero with h | h <;> exact h
  rw [ae_iff]
  simpa [Epos] using hμE

lemma ae_volume_T_u_eq_zero {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) {u : ℝ} (hu : 0 ≤ u) :
    ∀ᵐ f ∂(P.prod P), (volume : Measure ℂ) (T f u) = 0 := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · refine Filter.Eventually.of_forall fun f => ?_
    have h0 : T f 0 = {X f 0} := by
      ext z; simp [T]
    rw [h0, measure_singleton]
  · set c : ℝ≥0 := u.toNNReal
    have hc : c ≠ 0 := by
      intro hc0
      have : u ≤ 0 := Real.toNNReal_eq_zero.mp hc0
      linarith
    have hmp := measurePreserving_scaleMap2 hB hc
    have h1 := hmp.quasiMeasurePreserving.ae (ae_volume_T_eq_zero hB)
    filter_upwards [h1] with f hf
    have hTsc : T (scaleMap2 c f) 1 = (fun z : ℂ => (((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ) * z) '' T f u := by
      ext z
      simp only [T, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have hcu : (c : ℝ) = u := Real.coe_toNNReal u hu
        refine ⟨X f (u * t), ⟨u * t, ⟨by nlinarith, by nlinarith⟩, rfl⟩, ?_⟩
        rw [X_scaleMap2 c f ht0, hcu]; push_cast; rfl
      · rintro ⟨w, ⟨s, ⟨hs0, hsu⟩, rfl⟩, rfl⟩
        have hcu : (c : ℝ) = u := Real.coe_toNNReal u hu
        refine ⟨s / u, ⟨div_nonneg hs0 hpos.le, (div_le_one hpos).mpr hsu⟩, ?_⟩
        rw [X_scaleMap2 c f (div_nonneg hs0 hpos.le), hcu, mul_div_cancel₀ s hpos.ne']; push_cast; rfl
    rw [hTsc, volume_image_smul_real] at hf
    have hne : ENNReal.ofReal (|(Real.sqrt (c : ℝ))⁻¹| ^ 2) ≠ 0 := by
      rw [ENNReal.ofReal_ne_zero_iff]
      have hpos_c : (0 : ℝ) < (c : ℝ) := by rw [Real.coe_toNNReal u hu]; exact hpos
      positivity
    rcases mul_eq_zero.mp hf with h | h
    · exact absurd h hne
    · exact h

lemma ae_point_notMem_future {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {t₀ c d : ℝ} (ht₀ : 0 ≤ t₀) (htc : t₀ < c) (hcd : c ≤ d) :
    ∀ᵐ f ∂(P.prod P), X f t₀ ∉ X f '' Set.Icc c d := by
  let μ := P.prod P
  set tb : ℝ≥0 := t₀.toNNReal
  set tc : ℝ≥0 := c.toNNReal
  have hbc : tb < tc := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal t₀ ht₀, Real.coe_toNNReal c (ht₀.trans htc.le)]
    exact htc
  have hne : tc - tb ≠ 0 := ne_of_gt (tsub_pos_of_lt hbc)
  let Φ : Ω → Ω × (ℂ × Ω) := fun f => (stopMap2 tb f, (X f (tc : ℝ) - X f (tb : ℝ), shiftMap2 tc f))
  have hmΦ : Measurable Φ :=
    (measurable_stopMap2 tb).prodMk
      (((measurable_X_eval (tc : ℝ)).sub (measurable_X_eval (tb : ℝ))).prodMk (measurable_shiftMap2 tc))
  let BadP : Set (Ω × (ℂ × Ω)) := {p | -p.2.1 ∈ T p.2.2 (d - c)}
  have hmBadP : MeasurableSet BadP :=
    (measurableSet_trace_Icc 0 (d - c) (sub_nonneg.mpr hcd)).preimage
      ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd).neg)
  have hsub : {f : Ω | X f t₀ ∈ X f '' Set.Icc c d} ⊆ Φ ⁻¹' BadP := by
    intro f ⟨s, ⟨hsc, hsd⟩, hsx⟩
    show -(X f (tc : ℝ) - X f (tb : ℝ)) ∈ T (shiftMap2 tc f) (d - c)
    refine ⟨s - c, ⟨sub_nonneg.mpr hsc, sub_le_sub_right hsd c⟩, ?_⟩
    rw [X_shiftMap2 tc f (sub_nonneg.mpr hsc)]
    have htc_eq : (tc : ℝ) = c := Real.coe_toNNReal c (ht₀.trans htc.le)
    have htb_eq : (tb : ℝ) = t₀ := Real.coe_toNNReal t₀ ht₀
    rw [htc_eq, htb_eq, show c + (s - c) = s by ring, hsx]
    ring
  have hP1 : IsProbabilityMeasure (μ.map (stopMap2 tb)) :=
    (Measure.isProbabilityMeasure_map_iff (f := stopMap2 tb)
      (measurable_stopMap2 tb).aemeasurable).mpr inferInstance
  have hzero : ((μ.map (stopMap2 tb)).prod ((gauss2D (tc - tb)).prod μ)) BadP = 0 := by
    have hBadP_eq : BadP = Set.univ ×ˢ {q : ℂ × Ω | -q.1 ∈ T q.2 (d - c)} := by
      ext ⟨f1, z, f2⟩; simp [BadP]
    rw [hBadP_eq, Measure.prod_prod, measure_univ, one_mul]
    have hmQ : MeasurableSet {q : ℂ × Ω | -q.1 ∈ T q.2 (d - c)} :=
      (measurableSet_trace_Icc 0 (d - c) (sub_nonneg.mpr hcd)).preimage
        (measurable_snd.prodMk measurable_fst.neg)
    rw [Measure.prod_apply_symm hmQ]
    have hae : ∀ᵐ g ∂μ, gauss2D (tc - tb) ((fun z : ℂ => (z, g)) ⁻¹' {q : ℂ × Ω | -q.1 ∈ T q.2 (d - c)}) = 0 := by
      filter_upwards [ae_volume_T_u_eq_zero hB (sub_nonneg.mpr hcd)] with g hg
      have hpre : (fun z : ℂ => (z, g)) ⁻¹' {q : ℂ × Ω | -q.1 ∈ T q.2 (d - c)} =
          (fun w : ℂ => (0 : ℂ) - w) '' T g (d - c) := by
        ext z
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_image, zero_sub]
        constructor
        · intro hz; exact ⟨-z, hz, by ring⟩
        · rintro ⟨w, hw, rfl⟩; simpa using hw
      rw [hpre]
      apply gauss2D_ac_volume hne
      rw [volume_image_sub_left, hg]
    exact (lintegral_eq_zero_iff (measurable_measure_prodMk_right hmQ)).mpr hae
  have hmeas0 : μ (Φ ⁻¹' BadP) = 0 := by
    rw [← Measure.map_apply hmΦ hmBadP, map_triple_2d_general hB hbc.le]
    exact hzero
  rw [ae_iff]
  have hcompl : {f : Ω | ¬ X f t₀ ∉ X f '' Set.Icc c d} = {f : Ω | X f t₀ ∈ X f '' Set.Icc c d} := by
    ext f; simp only [Set.mem_ofPred_eq, not_not]
  rw [hcompl]
  exact measure_mono_null hsub hmeas0

lemma ae_point_notMem_past {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {a b t₁ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b < t₁) :
    ∀ᵐ f ∂(P.prod P), X f t₁ ∉ X f '' Set.Icc a b := by
  let μ := P.prod P
  set tb : ℝ≥0 := b.toNNReal
  set tc : ℝ≥0 := t₁.toNNReal
  have hbc : tb < tc := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal b (ha.trans hab),
      Real.coe_toNNReal t₁ ((ha.trans hab).trans hbt.le)]
    exact hbt
  have hne : tc - tb ≠ 0 := ne_of_gt (tsub_pos_of_lt hbc)
  let Φ : Ω → Ω × (ℂ × Ω) := fun f => (stopMap2 tb f, (X f (tc : ℝ) - X f (tb : ℝ), shiftMap2 tc f))
  have hmΦ : Measurable Φ :=
    (measurable_stopMap2 tb).prodMk
      (((measurable_X_eval (tc : ℝ)).sub (measurable_X_eval (tb : ℝ))).prodMk (measurable_shiftMap2 tc))
  let BadP : Set (Ω × (ℂ × Ω)) := {p | X p.1 b + p.2.1 ∈ X p.1 '' Set.Icc a b}
  have hmBadP : MeasurableSet BadP :=
    (measurableSet_trace_Icc a b hab).preimage
      (measurable_fst.prodMk (((measurable_X_eval b).comp measurable_fst).add
        (measurable_fst.comp measurable_snd)))
  have hsub : {f : Ω | X f t₁ ∈ X f '' Set.Icc a b} ⊆ Φ ⁻¹' BadP := by
    intro f ⟨s, ⟨hsa, hsb⟩, hsx⟩
    show X (stopMap2 tb f) b + (X f (tc : ℝ) - X f (tb : ℝ)) ∈ X (stopMap2 tb f) '' Set.Icc a b
    have htb_eq : (tb : ℝ) = b := Real.coe_toNNReal b (ha.trans hab)
    have htc_eq : (tc : ℝ) = t₁ := Real.coe_toNNReal t₁ ((ha.trans hab).trans hbt.le)
    rw [X_stopMap2_of_le tb f (by rw [htb_eq]), htb_eq, htc_eq]
    refine ⟨s, ⟨hsa, hsb⟩, ?_⟩
    rw [X_stopMap2_of_le tb f (by rw [htb_eq]; exact hsb), hsx]
    ring
  have hP1 : IsProbabilityMeasure (μ.map (stopMap2 tb)) :=
    (Measure.isProbabilityMeasure_map_iff (f := stopMap2 tb)
      (measurable_stopMap2 tb).aemeasurable).mpr inferInstance
  have hvol_stop : ∀ᵐ g ∂(μ.map (stopMap2 tb)), (volume : Measure ℂ) (X g '' Set.Icc a b) = 0 := by
    rw [ae_map_iff (measurable_stopMap2 tb).aemeasurable]
    · filter_upwards [ae_volume_T_u_eq_zero hB (ha.trans hab)] with f hf
      have heq : X (stopMap2 tb f) '' Set.Icc a b = X f '' Set.Icc a b := by
        ext z; simp only [Set.mem_image]
        refine exists_congr fun s => and_congr_right fun hs => ?_
        rw [X_stopMap2_of_le tb f (by rw [Real.coe_toNNReal b (ha.trans hab)]; exact hs.2)]
      rw [heq]
      exact measure_mono_null (Set.image_mono (f := X f) (show Set.Icc a b ⊆ Set.Icc 0 b from fun s hs => ⟨ha.trans hs.1, hs.2⟩)) hf
    · exact (measurableSet_singleton 0).preimage (measurable_volume_trace_Icc a b hab)
  have hzero : ((μ.map (stopMap2 tb)).prod ((gauss2D (tc - tb)).prod μ)) BadP = 0 := by
    rw [Measure.prod_apply hmBadP]
    have hae : ∀ᵐ g ∂(μ.map (stopMap2 tb)),
        ((gauss2D (tc - tb)).prod μ) (Prod.mk g ⁻¹' BadP) = 0 := by
      filter_upwards [hvol_stop] with g hg
      have hpre : Prod.mk g ⁻¹' BadP =
          ((fun w : ℂ => (-X g b) + w) '' (X g '' Set.Icc a b)) ×ˢ Set.univ := by
        ext ⟨z, h⟩
        simp only [Set.mem_preimage, BadP, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true,
          Set.mem_image]
        constructor
        · rintro ⟨s, hs, hsg⟩
          exact ⟨X g s, ⟨s, hs, rfl⟩, by rw [hsg]; ring⟩
        · rintro ⟨w, ⟨s, hs, rfl⟩, hw⟩
          exact ⟨s, hs, by linear_combination hw⟩
      rw [hpre, Measure.prod_prod, measure_univ, mul_one]
      apply gauss2D_ac_volume hne
      rw [volume_image_add_left, hg]
    exact (lintegral_eq_zero_iff (measurable_measure_prodMk_left hmBadP)).mpr hae
  have hmeas0 : μ (Φ ⁻¹' BadP) = 0 := by
    rw [← Measure.map_apply hmΦ hmBadP, map_triple_2d_general hB hbc.le]
    exact hzero
  rw [ae_iff]
  have hcompl : {f : Ω | ¬ X f t₁ ∉ X f '' Set.Icc a b} = {f : Ω | X f t₁ ∈ X f '' Set.Icc a b} := by
    ext f; simp only [Set.mem_ofPred_eq, not_not]
  rw [hcompl]
  exact measure_mono_null hsub hmeas0

lemma ae_endpoints_avoid_other {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ∀ᵐ f ∂(P.prod P),
      X f a ∉ X f '' Set.Icc c d ∧
      X f b ∉ X f '' Set.Icc c d ∧
      X f c ∉ X f '' Set.Icc a b ∧
      X f d ∉ X f '' Set.Icc a b := by
  filter_upwards [
    ae_point_notMem_future hB ha (hab.trans hbc) hcd.le,
    ae_point_notMem_future hB (ha.trans hab.le) hbc hcd.le,
    ae_point_notMem_past hB ha hab.le hbc,
    ae_point_notMem_past hB ha hab.le (hbc.trans hcd)] with f h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
