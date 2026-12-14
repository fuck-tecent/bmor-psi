import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set
open scoped Topology FourierTransform SchwartzMap InnerProductSpace ENNReal

private theorem l2_square {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def]
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

private noncomputable def cut_l2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)

private theorem cut_l2_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s) (f : Lp ℂ 2 μ) :
    (cut_l2 hs f : X → ℂ) =ᵐ[μ] s.indicator f :=
  MemLp.coeFn_toLp _

private theorem cut_l2_dist_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s) (f g : Lp ℂ 2 μ) :
    dist (cut_l2 hs f) (cut_l2 hs g) ≤ dist f g := by
  simp only [dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub f g, Lp.coeFn_sub (cut_l2 hs f) (cut_l2 hs g),
    cut_l2_ae hs f, cut_l2_ae hs g] with x hfg hcut hf hg
  change ‖(cut_l2 hs f - cut_l2 hs g) x‖ ≤ ‖(f - g) x‖
  simp only [hfg, hcut, hf, hg, Pi.sub_apply]
  by_cases hx : x ∈ s <;> simp [hx]

private theorem cut_l2_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s) (f : Lp ℂ 2 μ) :
    ‖cut_l2 hs f‖ ^ 2 = ∫ x in s, ‖f x‖ ^ 2 ∂μ := by
  rw [l2_square, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [cut_l2_ae hs f] with x hx
  change ‖cut_l2 hs f x‖ ^ 2 = s.indicator (fun y => ‖f y‖ ^ 2) x
  by_cases hxs : x ∈ s <;> simp [hx, hxs]

private theorem cut_l2_err_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s) (f : Lp ℂ 2 μ) :
    (dist f (cut_l2 hs f)) ^ 2 = ∫ x in sᶜ, ‖f x‖ ^ 2 ∂μ := by
  rw [dist_eq_norm, l2_square, ← integral_indicator hs.compl]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f (cut_l2 hs f), cut_l2_ae hs f] with x hz hx
  change ‖(f - cut_l2 hs f) x‖ ^ 2 = sᶜ.indicator (fun y => ‖f y‖ ^ 2) x
  change (f - cut_l2 hs f) x = f x - cut_l2 hs f x at hz
  rw [hz, hx]
  by_cases hxs : x ∈ s <;> simp [hxs]

private theorem spectral_l1_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.HasTemperateGrowth]
    (a : 𝓢(X, ℂ)) {s : Set X} (hsμ : μ s ≠ ⊤)
    (hsa : Function.support a ⊆ s) :
    (∫ x, ‖a x‖ ∂μ) ≤ ((μ s) ^ (1 / 2 : ℝ)).toReal * ‖a.toLp 2 μ‖ := by
  rw [← SchwartzMap.norm_toLp_one, SchwartzMap.norm_toLp, SchwartzMap.norm_toLp]
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := μ.restrict s) (f := (a : X → ℂ)) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    a.continuous.aestronglyMeasurable.restrict
  simp only [Measure.restrict_apply MeasurableSet.univ, univ_inter, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, div_one] at hle
  rw [eLpNorm_restrict_eq_of_support_subset a.continuous.aestronglyMeasurable hsa,
    eLpNorm_restrict_eq_of_support_subset a.continuous.aestronglyMeasurable hsa,
    show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hle
  have hFin : eLpNorm (a : X → ℂ) 2 μ * (μ s) ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.mul_ne_top (a.memLp 2 μ).eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hsμ)
  simpa only [ENNReal.toReal_mul, mul_comm] using ENNReal.toReal_mono hFin hle

private theorem inverse_equicontinuous {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    (a : ℕ → 𝓢(X, ℂ)) (s t : Set X) (hs : IsCompact s) (ht : IsCompact t)
    (hSupp : ∀ j, Function.support (a j) ⊆ t) (B : ℝ) (hB : 0 ≤ B)
    (ha : ∀ j, (∫ y, ‖a j y‖) ≤ B) :
    (∀ j (x : s), ‖(𝓕⁻ (a j)) (x : X)‖ ≤ B) ∧
      UniformEquicontinuous (fun j (x : s) => (𝓕⁻ (a j)) (x : X)) := by
  let K : X × X → ℂ := fun z => ((Real.fourierChar (⟪z.1, z.2⟫_ℝ) : Circle) : ℂ)
  have hK : Continuous K := continuous_subtype_val.comp (Real.continuous_fourierChar.comp continuous_inner)
  have hKn (z : X × X) : ‖K z‖ = 1 := Circle.norm_coe _
  have hf (j : ℕ) (x : X) : (𝓕⁻ (a j)) x = ∫ y, K (y, x) * a j y := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    rfl
  have hfI (j : ℕ) (x : X) : Integrable (fun y => K (y, x) * a j y) := by
    refine (a j).integrable.norm.mono'
      (((hK.comp (continuous_id.prodMk continuous_const)).mul (a j).continuous).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    simp [hKn]
  constructor
  · intro j x
    rw [hf]
    apply (norm_integral_le_integral_norm _).trans
    simpa [norm_mul, hKn] using ha j
  · rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    let η := ε / (B + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    have hKU := (ht.prod hs).uniformContinuousOn_of_continuous hK.continuousOn
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp hKU η hη
    refine ⟨δ, hδ, fun x x' hxx j => ?_⟩
    rw [dist_eq_norm, hf, hf, ← integral_sub (hfI j x) (hfI j x')]
    apply (norm_integral_le_integral_norm _).trans_lt
    have hmag (y : X) : ‖K (y, x) * a j y - K (y, x') * a j y‖ ≤ η * ‖a j y‖ := by
      by_cases hy : y ∈ t
      · have hh := hmod (y, (x : X)) ⟨hy, x.property⟩ (y, (x' : X)) ⟨hy, x'.property⟩
          (by
            change dist (x : X) (x' : X) < δ at hxx
            simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hxx)
        rw [← sub_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right (by simpa only [dist_eq_norm] using hh.le) (norm_nonneg _)
      · have hz : a j y = 0 := by by_contra hz; exact hy (hSupp j hz)
        simp [hz]
    calc
      _ ≤ ∫ y, η * ‖a j y‖ := integral_mono ((hfI j x).sub (hfI j x')).norm
        ((a j).integrable.norm.const_mul η) hmag
      _ = η * ∫ y, ‖a j y‖ := integral_const_mul _ _
      _ ≤ η * B := mul_le_mul_of_nonneg_left (ha j) hη.le
      _ < ε := by dsimp only [η]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
set_option maxHeartbeats 1500000 in
theorem Conjectures.Tfc.V2K2 : (by
    classical
    exact ∀ (N : ℕ), 0 < N →
      let X := EuclideanSpace ℝ (Fin N)
      let μ : MeasureTheory.Measure X := MeasureTheory.volume
      let L := MeasureTheory.Lp ℂ 2 μ
      let tail := fun (f : L) (R : ℝ) => MeasureTheory.integral
        (μ.restrict {x : X | R < ‖x‖}) (fun x => ‖f x‖^2)
      ∀ (f : ℕ → L), (∃ C : ℝ, ∀ j, ‖f j‖ ≤ C) →
        (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ j, tail (f j) R < ε) →
        (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ j,
          tail ((MeasureTheory.Lp.fourierTransformₗᵢ X ℂ) (f j)) M < ε) →
        ∃ (l : ℕ → ℕ) (g : L), StrictMono l ∧ Filter.Tendsto (f ∘ l) Filter.atTop (nhds g)) := by

  classical
  intro N hN X μ L tail f ⟨C, hC⟩ hf hx
  let FT : L ≃ₗᵢ[ℂ] L := Lp.fourierTransformₗᵢ X ℂ
  have hCn : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0)
  let : Nontrivial X := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [X] using hN)
  suffices htot : TotallyBounded (range f) by
    obtain ⟨g, _, l, hl, hg⟩ := (htot.closure.isCompact_of_isClosed isClosed_closure).tendsto_subseq
      (fun j => subset_closure (mem_range_self j))
    exact ⟨l, g, hl, hg⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  let δ := ε / 20
  have hδ : 0 < δ := div_pos hε (by norm_num)
  obtain ⟨R, hR, hRtail⟩ := hf (δ ^ 2) (by positivity)
  obtain ⟨M, hM, hMtail⟩ := hx (δ ^ 2) (by positivity)
  let s := Metric.closedBall (0 : X) R
  let b := Metric.closedBall (0 : X) M
  let t := Metric.closedBall (0 : X) (M + 1)
  have hs : MeasurableSet s := measurableSet_closedBall
  have hb : MeasurableSet b := measurableSet_closedBall
  have hsC : IsCompact s := isCompact_closedBall _ _
  have htC : IsCompact t := isCompact_closedBall _ _
  have htail (j : ℕ) : dist (f j) (cut_l2 hs (f j)) < δ := by
    have hh := hRtail j
    change (∫ x in {x : X | R < ‖x‖}, ‖f j x‖ ^ 2 ∂μ) < δ ^ 2 at hh
    have hset : sᶜ = {x : X | R < ‖x‖} := by ext x; simp [s, Metric.mem_closedBall, dist_zero_right]
    rw [← hset, ← cut_l2_err_sq hs] at hh
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le hh
  have htFT (j : ℕ) : dist (FT (f j)) (cut_l2 hb (FT (f j))) < δ := by
    have hh := hMtail j
    change (∫ x in {x : X | M < ‖x‖}, ‖FT (f j) x‖ ^ 2 ∂μ) < δ ^ 2 at hh
    have hset : bᶜ = {x : X | M < ‖x‖} := by ext x; simp [b, Metric.mem_closedBall, dist_zero_right]
    rw [← hset, ← cut_l2_err_sq hb] at hh
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le hh
  have hDense : DenseRange (fun g : 𝓢(X, ℂ) => g.toLp 2 μ) :=
    SchwartzMap.denseRange_toLpCLM (p := 2) (by simp)
  have hApprox (j : ℕ) : ∃ g : 𝓢(X, ℂ), dist (FT (f j)) (g.toLp 2 μ) < δ := by
    obtain ⟨_, ⟨g, rfl⟩, h⟩ := Metric.mem_closure_iff.mp (hDense (FT (f j))) δ hδ
    exact ⟨g, h⟩
  choose a ha using hApprox
  let φ : ContDiffBump (0 : X) := ⟨M, M + 1, hM, by linarith⟩
  let w (j : ℕ) : X → ℂ := fun x => φ x • a j x
  have hw (j : ℕ) : HasCompactSupport (w j) := φ.hasCompactSupport.smul_right
  let A : ℕ → 𝓢(X, ℂ) := fun j => (hw j).toSchwartzMap (φ.contDiff.smul ((a j).smooth ⊤))
  have hA (j : ℕ) (x : X) : A j x = φ x • a j x := rfl
  have hAs (j : ℕ) : Function.support (A j) ⊆ t := by
    intro x hx
    apply Metric.ball_subset_closedBall
    change x ∈ Metric.ball (0 : X) φ.rOut
    rw [← φ.support_eq]
    by_contra hp
    exact hx (show A j x = 0 by rw [hA, Function.notMem_support.mp hp, zero_smul])
  have hAbd (j : ℕ) : ‖(A j).toLp 2 μ‖ ≤ C + δ := by
    have hle : ‖(A j).toLp 2 μ‖ ≤ ‖(a j).toLp 2 μ‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [(A j).coeFn_toLp 2 μ, (a j).coeFn_toLp 2 μ] with x hAx hax
      change ‖(A j).toLp 2 μ x‖ ≤ ‖(a j).toLp 2 μ x‖
      rw [hAx, hax, hA, norm_smul, Real.norm_of_nonneg φ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) φ.le_one
    apply hle.trans
    calc
      ‖(a j).toLp 2 μ‖ ≤ ‖FT (f j)‖ + ‖(a j).toLp 2 μ - FT (f j)‖ := norm_le_insert' _ _
      _ ≤ C + δ := by
        rw [FT.norm_map, ← dist_eq_norm, dist_comm]
        exact add_le_add (hC j) (ha j).le
  have hAerr (j : ℕ) : dist (FT (f j)) ((A j).toLp 2 μ) < 3 * δ := by
    have hcomp : dist ((a j).toLp 2 μ) ((A j).toLp 2 μ) ≤ ‖cut_l2 hb.compl ((a j).toLp 2 μ)‖ := by
      rw [dist_eq_norm]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [Lp.coeFn_sub ((a j).toLp 2 μ) ((A j).toLp 2 μ),
        cut_l2_ae hb.compl ((a j).toLp 2 μ), (a j).coeFn_toLp 2 μ, (A j).coeFn_toLp 2 μ]
        with x hsub hcut hax hAx
      change ‖((a j).toLp 2 μ - (A j).toLp 2 μ) x‖ ≤ ‖cut_l2 hb.compl ((a j).toLp 2 μ) x‖
      change ((a j).toLp 2 μ - (A j).toLp 2 μ) x = (a j).toLp 2 μ x - (A j).toLp 2 μ x at hsub
      rw [hsub, hcut]
      by_cases hxb : x ∈ b
      · simp [hax, hAx, hA, φ.one_of_mem_closedBall hxb, hxb]
      · rw [indicator_of_mem (show x ∈ bᶜ from hxb), hax, hAx, hA,
          show a j x - φ x • a j x = (1 - φ x) • a j x by rw [sub_smul, one_smul],
          norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr φ.le_one)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [φ.nonneg (x := x)])
    have hall : ‖cut_l2 hb.compl (FT (f j))‖ < δ := by
      have hz : ‖cut_l2 hb.compl (FT (f j))‖ ^ 2 =
          (dist (FT (f j)) (cut_l2 hb (FT (f j)))) ^ 2 := by rw [cut_l2_norm_sq, cut_l2_err_sq]
      rw [← sq_lt_sq₀ (norm_nonneg _) hδ.le, hz]
      exact pow_lt_pow_left₀ (htFT j) dist_nonneg (by norm_num)
    have hnorm : ‖cut_l2 hb.compl ((a j).toLp 2 μ)‖ < 2 * δ := by
      calc
        _ ≤ dist (cut_l2 hb.compl ((a j).toLp 2 μ)) (cut_l2 hb.compl (FT (f j))) +
            ‖cut_l2 hb.compl (FT (f j))‖ := by
          simpa only [dist_zero_right] using
            dist_triangle (cut_l2 hb.compl ((a j).toLp 2 μ)) (cut_l2 hb.compl (FT (f j))) (0 : L)
        _ ≤ dist ((a j).toLp 2 μ) (FT (f j)) + ‖cut_l2 hb.compl (FT (f j))‖ := by
          exact add_le_add_left (cut_l2_dist_le hb.compl ((a j).toLp 2 μ) (FT (f j)))
            ‖cut_l2 hb.compl (FT (f j))‖
        _ < 2 * δ := by rw [dist_comm ((a j).toLp 2 μ)]; linarith only [ha j, hall]
    exact (dist_triangle _ ((a j).toLp 2 μ) _).trans_lt (by linarith only [ha j, hnorm, hcomp])
  let U : ℕ → 𝓢(X, ℂ) := fun j => 𝓕⁻ (A j)
  let U₂ : ℕ → L := fun j => (U j).toLp 2 μ
  have hU₂ (j : ℕ) : U₂ j = FT.symm ((A j).toLp 2 μ) :=
    (SchwartzMap.toLp_fourierInv_eq (A j)).symm
  have hUerr (j : ℕ) : dist (f j) (U₂ j) < 3 * δ := by
    rw [← FT.isometry.dist_eq, hU₂, FT.apply_symm_apply]
    exact hAerr j
  let B := ((μ t) ^ (1 / 2 : ℝ)).toReal * (C + δ)
  have hB : 0 ≤ B := mul_nonneg ENNReal.toReal_nonneg (by linarith)
  have hAint (j : ℕ) : (∫ y, ‖A j y‖) ≤ B :=
    (spectral_l1_le (A j) htC.measure_ne_top (hAs j)).trans
      (mul_le_mul_of_nonneg_left (hAbd j) ENNReal.toReal_nonneg)
  obtain ⟨hUb, hUc⟩ := inverse_equicontinuous A s t hsC htC hAs B hB hAint
  let : CompactSpace s := isCompact_iff_compactSpace.mp hsC
  let F : ℕ → BoundedContinuousFunction s ℂ := fun j => BoundedContinuousFunction.mkOfCompact
    ⟨fun x : s => U j x, (U j).continuous.comp continuous_subtype_val⟩
  have hFC : IsCompact (closure (range F)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 B) (isCompact_closedBall _ _)
      (range F) ?_ ?_
    · rintro _ x ⟨j, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hUb j x
    · let pick : range F → ℕ := fun z => Classical.choose z.property
      have heq : (fun z : range F => ⇑(z : BoundedContinuousFunction s ℂ)) =
          (fun j (x : s) => U j x) ∘ pick := by
        funext z
        exact congrArg (fun b : BoundedContinuousFunction s ℂ => ⇑b)
          (Classical.choose_spec z.property).symm
      rw [heq]
      exact hUc.equicontinuous.comp pick
  let J : L := indicatorConstLp 2 hs hsC.measure_ne_top (1 : ℂ)
  have hcut (i j : ℕ) : dist (cut_l2 hs (U₂ i)) (cut_l2 hs (U₂ j)) ≤ dist (F i) (F j) * ‖J‖ := by
    rw [dist_eq_norm (cut_l2 hs (U₂ i))]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (cut_l2 hs (U₂ i)) (cut_l2 hs (U₂ j)), cut_l2_ae hs (U₂ i),
      cut_l2_ae hs (U₂ j), (U i).coeFn_toLp 2 μ, (U j).coeFn_toLp 2 μ,
      indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hs) (hμs := hsC.measure_ne_top) (c := (1 : ℂ))]
      with x hsub hi hj hui huj hJ
    change ‖(cut_l2 hs (U₂ i) - cut_l2 hs (U₂ j)) x‖ ≤ dist (F i) (F j) * ‖J x‖
    change (cut_l2 hs (U₂ i) - cut_l2 hs (U₂ j)) x = cut_l2 hs (U₂ i) x - cut_l2 hs (U₂ j) x at hsub
    rw [hsub, hi, hj, show J x = s.indicator (fun _ => (1 : ℂ)) x from hJ]
    by_cases hx : x ∈ s
    · simp only [indicator_of_mem hx, U₂, hui, huj, norm_one, mul_one, ← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist (f := F i) (g := F j) ⟨x, hx⟩
    · simp [indicator_of_notMem hx]
  have hnear (j : ℕ) : dist (f j) (cut_l2 hs (U₂ j)) < 4 * δ := by
    have he := (cut_l2_dist_le hs (f j) (U₂ j)).trans_lt (hUerr j)
    exact (dist_triangle _ (cut_l2 hs (f j)) _).trans_lt (by linarith only [htail j, he])
  have hFB : TotallyBounded (range F) := hFC.totallyBounded.subset subset_closure
  let η := δ / (‖J‖ + 1)
  have hη : 0 < η := div_pos hδ (by positivity)
  obtain ⟨T, hTs, hTf, hTc⟩ := Metric.finite_approx_of_totallyBounded hFB η hη
  let : Finite T := finite_coe_iff.mpr hTf
  let pick : T → ℕ := fun x => Classical.choose (hTs x.property)
  refine ⟨range (fun z : T => f (pick z)), finite_range _, ?_⟩
  rintro _ ⟨j, rfl⟩
  have hc := hTc (mem_range_self j)
  simp only [mem_iUnion] at hc ⊢
  obtain ⟨z, hzT, hzd⟩ := hc
  let z' : T := ⟨z, hzT⟩
  let i := pick z'
  have hi : F i = z := Classical.choose_spec (hTs hzT)
  have hdF : dist (F j) (F i) < η := by rw [hi]; exact hzd
  have hmid : dist (cut_l2 hs (U₂ j)) (cut_l2 hs (U₂ i)) < δ := by
    apply (hcut j i).trans_lt
    have hle : dist (F j) (F i) * ‖J‖ ≤ η * ‖J‖ := mul_le_mul_of_nonneg_right hdF.le (norm_nonneg _)
    apply hle.trans_lt
    dsimp only [η]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨f i, ⟨z', rfl⟩, ?_⟩
  change dist (f j) (f i) < ε
  have hlast := hnear i
  rw [dist_comm] at hlast
  apply (dist_triangle4 (f j) (cut_l2 hs (U₂ j)) (cut_l2 hs (U₂ i)) (f i)).trans_lt
  have hfirst := hnear j
  dsimp only [δ] at hfirst hmid hlast
  linarith only [hfirst, hmid, hlast, hε]
