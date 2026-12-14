import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set
open scoped Topology

private theorem integral_translation_limit {X : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddRightInvariant]
    (K : X → ℝ) (hK : Integrable K μ) (hn : ∀ x, 0 ≤ K x)
    (hc : ∀ᵐ x ∂μ, ContinuousAt K x) :
    Tendsto (fun t : X => ∫ z, |K (z + t) - K z| ∂μ) (𝓝 0) (𝓝 0) := by
  have hmin (t : X) : Integrable (fun z => min (K (z + t)) (K z)) μ :=
    hK.mono' (((hK.comp_add_right t).aemeasurable.min hK.aemeasurable).aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hn _) (hn _))]
        exact min_le_right _ _)
  have hlim : Tendsto (fun t : X => ∫ z, min (K (z + t)) (K z) ∂μ) (𝓝 0) (𝓝 (∫ z, K z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence K
      (Eventually.of_forall fun t => (hmin t).aestronglyMeasurable) ?_ hK ?_
    · exact Eventually.of_forall fun t => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hn _) (hn _))]
        exact min_le_right _ _
    · filter_upwards [hc] with z hz
      have hshift : Tendsto (fun t : X => z + t) (𝓝 0) (𝓝 z) := by
        have h : ContinuousAt (fun t : X => z + t) 0 := continuous_const.add continuous_id |>.continuousAt
        simpa only [ContinuousAt, add_zero] using h
      simpa using (hz.tendsto.comp hshift).min (tendsto_const_nhds (x := K z))
  have heq (t : X) :
      (∫ z, |K (z + t) - K z| ∂μ) = 2 * (∫ z, K z ∂μ) - 2 * (∫ z, min (K (z + t)) (K z) ∂μ) := by
    calc
      _ = ∫ z, K (z + t) + K z - 2 * min (K (z + t)) (K z) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by
          change |K (z + t) - K z| = K (z + t) + K z - 2 * min (K (z + t)) (K z)
          rcases le_total (K (z + t)) (K z) with h | h
          · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
            ring
          · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
            ring
      _ = _ := by
        have hsum : Integrable (fun z => K (z + t) + K z) μ := (hK.comp_add_right t).add hK
        rw [integral_sub hsum ((hmin t).const_mul 2),
          integral_add (hK.comp_add_right t) hK, integral_const_mul, integral_add_right_eq_self]
        ring
  simp only [heq]
  simpa using (tendsto_const_nhds (x := 2 * (∫ z, K z ∂μ))).sub (hlim.const_mul 2)

private theorem uniform_subsequence {X : Type*} [MetricSpace X] {s : Set X}
    (hs : IsCompact s) (F : ℕ → X → ℝ) (C : ℝ)
    (hbound : ∀ i (x : s), |F i x| ≤ C)
    (hunif : UniformEquicontinuous (fun i (x : s) => F i x)) :
    ∃ (l : ℕ → ℕ) (v : X → ℝ), StrictMono l ∧ ContinuousOn v s ∧
      TendstoUniformlyOn (fun j => F (l j)) v atTop s := by
  classical
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let seq : ℕ → BoundedContinuousFunction s ℝ := fun i => BoundedContinuousFunction.mkOfCompact
    ⟨fun x : s => F i x, hunif.equicontinuous.continuous i⟩
  have hcmp : IsCompact (closure (range seq)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-C) C) isCompact_Icc (range seq) ?_ ?_
    · rintro f x ⟨i, rfl⟩
      exact abs_le.mp (hbound i x)
    · let pick : range seq → ℕ := fun f => Classical.choose f.property
      have heq : (fun f : range seq => ⇑(f : BoundedContinuousFunction s ℝ)) =
          (fun i (x : s) => F i x) ∘ pick := by
        funext f
        exact congrArg (fun b : BoundedContinuousFunction s ℝ => ⇑b)
          (Classical.choose_spec f.property).symm
      rw [heq]
      exact hunif.equicontinuous.comp pick
  obtain ⟨g, _, l, hl, hg⟩ := hcmp.tendsto_subseq (fun i => subset_closure (mem_range_self i))
  let v : X → ℝ := fun x => if hx : x ∈ s then g ⟨x, hx⟩ else 0
  have hv : (fun x : s => v x) = g := by
    funext x
    simp [v, x.property]
  refine ⟨l, v, hl, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun x : s => v x)
    rw [hv]
    exact g.continuous
  · rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    change TendstoUniformly (fun j (x : s) => F (l j) x) (fun x : s => v x) atTop
    rw [hv]
    exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg
theorem Conjectures.Tfc.V2K3 : (by
    classical
    exact ∀ (N : ℕ) (α : ℝ), 0 < N → 0 < α → α < (N : ℝ) →
      let X := EuclideanSpace ℝ (Fin N)
      let μ : MeasureTheory.Measure X := MeasureTheory.volume
      let A : ℝ := Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2))
      let ball := Metric.closedBall (0 : X) 1
      let k := fun z : X => if z = 0 then (0 : ℝ) else A * ‖z‖ ^ (α-(N : ℝ))
      let T := fun (h : X → ℝ) (x : X) =>
        MeasureTheory.integral (μ.restrict ball) (fun y => k (x-y)*h y)
      ∀ (h : ℕ → X → ℝ) (B : ℝ), 0 < B →
        (∀ j, Measurable (h j) ∧ ∀ x ∈ ball, |h j x| ≤ B) →
        (∃ (l : ℕ → ℕ) (v : X → ℝ), StrictMono l ∧ ContinuousOn v ball ∧
          TendstoUniformlyOn (fun j => T (h (l j))) v Filter.atTop ball) ∧
        (∀ L : ℝ, 0 < L →
          (∀ j, ∀ x ∈ ball, ∀ y ∈ ball,
            |h j x - h j y| ≤ L * |T (h j) x - T (h j) y|) →
          ∃ (l : ℕ → ℕ) (u : X → ℝ), StrictMono l ∧ ContinuousOn u ball ∧
            TendstoUniformlyOn (fun j => h (l j)) u Filter.atTop ball)) := by

  classical
  intro N α hN hα hαN X μ A ball k T h B hB hh
  have hA : 0 < A := by
    dsimp only [A]
    have h1 := Real.Gamma_pos_of_pos (show 0 < ((N : ℝ) - α) / 2 by linarith)
    have h2 := Real.Gamma_pos_of_pos (show 0 < α / 2 by linarith)
    exact div_pos h1 (mul_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
      (Real.rpow_pos_of_pos (by norm_num) _)) h2)
  have hd : Module.finrank ℝ X = N := by simp [X]
  let : Nontrivial X := Module.nontrivial_of_finrank_pos (R := ℝ) (by rwa [hd])
  have hk_nonneg (z : X) : 0 ≤ k z := by
    dsimp only [k]
    split_ifs
    · exact le_rfl
    · positivity
  have hk_meas : Measurable k := by
    have heq : k = fun z : X => if z = 0 then (0 : ℝ) else
        A * Real.exp (Real.log ‖z‖ * (α - (N : ℝ))) := by
      funext z
      dsimp only [k]
      split_ifs with hz
      · rfl
      · rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
    rw [heq]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (measurable_const.mul (Real.continuous_exp.measurable.comp
        ((Real.measurable_log.comp continuous_norm.measurable).mul measurable_const)))
  have hk_loc : LocallyIntegrable k μ := by
    refine locallyIntegrable_of_norm_le_rpow (C := A) (α := (N : ℝ) - α)
      (by rwa [hd]) (by rw [hd]; linarith)
      (Eventually.of_forall fun z => ?_) hk_meas.aestronglyMeasurable
    dsimp only [k]
    split_ifs with hz
    · rw [norm_zero]
      positivity
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ A * ‖z‖ ^ (α - (N : ℝ)))]
      rw [show -((N : ℝ) - α) = α - (N : ℝ) by ring]
  let cutoff : X → ℝ := fun z => max 0 (min 1 (3 - ‖z‖))
  let K : X → ℝ := fun z => cutoff z * k z
  have hcm : Continuous cutoff := continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hKn (z : X) : 0 ≤ K z := mul_nonneg (le_max_left _ _) (hk_nonneg z)
  have hKm : Measurable K := hcm.measurable.mul hk_meas
  have hKi : Integrable K μ := by
    have hdom : IntegrableOn k (Metric.closedBall (0 : X) 3) μ :=
      hk_loc.integrableOn_isCompact (isCompact_closedBall 0 3)
    have hsupport : Function.support K ⊆ Metric.closedBall (0 : X) 3 := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra! hr
      have hz' : cutoff z = 0 := by
        dsimp only [cutoff]
        rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
      exact hz (show K z = 0 by simp [K, hz'])
    refine (integrableOn_iff_integrable_of_support_subset hsupport).mp
      (hdom.mono' hKm.aestronglyMeasurable (Eventually.of_forall fun z => ?_))
    rw [Real.norm_of_nonneg (hKn z)]
    exact mul_le_of_le_one_left (hk_nonneg z) (max_le (by norm_num) (min_le_left _ _))
  have hKa : ∀ᵐ z ∂μ, ContinuousAt K z := by
    have hne : ∀ᵐ z ∂μ, z ≠ (0 : X) := by simp [ae_iff, μ]
    filter_upwards [hne] with z hz
    have hne' : ∀ᶠ w in 𝓝 z, w ≠ (0 : X) := isOpen_ne.mem_nhds hz
    have hkrewrite : k =ᶠ[𝓝 z] (fun w : X => A * ‖w‖ ^ (α - (N : ℝ))) := by
      filter_upwards [hne'] with w hw
      simp [k, hw]
    exact hcm.continuousAt.mul ((continuousAt_congr hkrewrite).mpr
      (continuousAt_const.mul (continuous_norm.continuousAt.rpow_const
        (Or.inl (norm_ne_zero_iff.mpr hz)))))
  have hKeq (x y : ball) : K ((x : X) - (y : X)) = k ((x : X) - (y : X)) := by
    have hx : ‖(x : X)‖ ≤ 1 := by simpa only [dist_zero_right] using Metric.mem_closedBall.mp x.property
    have hy : ‖(y : X)‖ ≤ 1 := by simpa only [dist_zero_right] using Metric.mem_closedBall.mp y.property
    have hxy := (norm_sub_le (x : X) (y : X)).trans (add_le_add hx hy)
    simp [K, cutoff, min_eq_left (show (1 : ℝ) ≤ 3 - ‖(x : X) - (y : X)‖ by linarith)]
  let ν := μ.restrict ball
  have hball : MeasurableSet ball := measurableSet_closedBall
  have hballae : ∀ᵐ y ∂ν, y ∈ ball := ae_restrict_mem hball
  let F : ℕ → X → ℝ := fun i x => ∫ y, K (x - y) * h i y ∂ν
  have hF (i : ℕ) (x : ball) : F i x = T (h i) x := by
    apply integral_congr_ae
    filter_upwards [hballae] with y hy
    rw [hKeq x ⟨y, hy⟩]
  have hshift (x : X) : Integrable (fun y => K (x - y)) μ := hKi.comp_sub_left x
  have hFi (i : ℕ) (x : X) : Integrable (fun y => K (x - y) * h i y) ν := by
    refine ((hshift x).const_mul B).restrict.mono'
      (((hKm.comp (measurable_const.sub measurable_id)).mul (hh i).1).aestronglyMeasurable) ?_
    filter_upwards [hballae] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKn _), mul_comm B]
    exact mul_le_mul_of_nonneg_left ((hh i).2 y hy) (hKn _)
  have hbound (i : ℕ) (x : X) : |F i x| ≤ B * ∫ z, K z ∂μ := by
    calc
      _ ≤ ∫ y, ‖K (x - y) * h i y‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ y, B * K (x - y) ∂ν := by
        refine integral_mono_ae (hFi i x).norm ((hshift x).const_mul B).restrict ?_
        filter_upwards [hballae] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKn _), mul_comm B]
        exact mul_le_mul_of_nonneg_left ((hh i).2 y hy) (hKn _)
      _ ≤ ∫ y, B * K (x - y) ∂μ :=
        integral_mono_measure Measure.restrict_le_self
          (Eventually.of_forall fun y => mul_nonneg hB.le (hKn _)) ((hshift x).const_mul B)
      _ = _ := by rw [integral_const_mul, integral_sub_left_eq_self]
  let D : X → ℝ := fun t => ∫ z, |K (z + t) - K z| ∂μ
  have hD : Tendsto D (𝓝 0) (𝓝 0) := integral_translation_limit μ K hKi hKn hKa
  have hdiff (i : ℕ) (x w : X) : |F i x - F i w| ≤ B * D (x - w) := by
    let d : X → ℝ := fun y => K (x - y) - K (w - y)
    have hdi : Integrable d μ := (hshift x).sub (hshift w)
    have hdom : Integrable (fun y => B * |d y|) μ := hdi.abs.const_mul B
    have hprod : Integrable (fun y => d y * h i y) ν := by
      refine hdom.restrict.mono' ?_ ?_
      · exact (((hKm.comp (measurable_const.sub measurable_id)).sub
          (hKm.comp (measurable_const.sub measurable_id))).mul (hh i).1).aestronglyMeasurable
      · filter_upwards [hballae] with y hy
        rw [Real.norm_eq_abs, abs_mul, mul_comm B]
        exact mul_le_mul_of_nonneg_left ((hh i).2 y hy) (abs_nonneg _)
    have heq : F i x - F i w = ∫ y, d y * h i y ∂ν := by
      dsimp only [F]
      rw [← integral_sub (hFi i x) (hFi i w)]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by dsimp only [d]; rw [sub_mul]
    rw [heq]
    calc
      _ ≤ ∫ y, ‖d y * h i y‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ y, B * |d y| ∂ν := by
        refine integral_mono_ae hprod.norm hdom.restrict ?_
        filter_upwards [hballae] with y hy
        rw [Real.norm_eq_abs, abs_mul, mul_comm B]
        exact mul_le_mul_of_nonneg_left ((hh i).2 y hy) (abs_nonneg _)
      _ ≤ ∫ y, B * |d y| ∂μ :=
        integral_mono_measure Measure.restrict_le_self
          (Eventually.of_forall fun y => mul_nonneg hB.le (abs_nonneg _)) hdom
      _ = _ := by
        rw [integral_const_mul]
        congr 1
        calc
          _ = ∫ y, |K ((w - y) + (x - w)) - K (w - y)| ∂μ := by
            congr 1
            funext y
            dsimp only [d]
            rw [show w - y + (x - w) = x - y by abel]
          _ = _ := integral_sub_left_eq_self (fun z => |K (z + (x - w)) - K z|) μ w
  have hunif : UniformEquicontinuous (fun i (x : ball) => T (h i) x) := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    have hBD : Tendsto (fun t => B * D t) (𝓝 0) (𝓝 0) := by simpa using hD.const_mul B
    obtain ⟨δ, hδ, hmod⟩ := Metric.tendsto_nhds_nhds.mp hBD ε hε
    refine ⟨δ, hδ, fun x y hxy i => ?_⟩
    calc
      dist (T (h i) x) (T (h i) y) = |F i x - F i y| := by rw [Real.dist_eq, hF, hF]
      _ ≤ B * D ((x : X) - (y : X)) := hdiff i x y
      _ < ε := by
        have he := hmod (x := (x : X) - (y : X)) (by
          rw [dist_zero_right, ← dist_eq_norm]
          exact hxy)
        have hn : 0 ≤ B * D ((x : X) - (y : X)) :=
          mul_nonneg hB.le (integral_nonneg fun _ => abs_nonneg _)
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hn] using he
  have hcompact : IsCompact ball := isCompact_closedBall _ _
  constructor
  · apply uniform_subsequence hcompact (fun i => T (h i)) (B * ∫ z, K z ∂μ) ?_ hunif
    intro i x
    rw [← hF i x]
    exact hbound i x
  · intro L hL hLip
    apply uniform_subsequence hcompact h B (fun i x => (hh i).2 x x.property)
    rw [Metric.uniformEquicontinuous_iff] at hunif ⊢
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := hunif (ε / L) (div_pos hε hL)
    refine ⟨δ, hδ, fun x y hxy i => ?_⟩
    rw [Real.dist_eq]
    apply (hLip i x x.property y y.property).trans_lt
    simpa only [Real.dist_eq, mul_comm L] using (lt_div_iff₀ hL).mp (hmod x y hxy i)
