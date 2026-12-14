import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Tfc.V2R1 : (by
    classical
    exact ∀ (N : ℕ) (α : ℝ), 0 < N → 0 < α → α < (N : ℝ) →
      let X := EuclideanSpace ℝ (Fin N)
      let μ : MeasureTheory.Measure X := MeasureTheory.volume
      let A : ℝ := Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2))
      let k := fun z : X => if z = 0 then (0 : ℝ) else A * ‖z‖ ^ (α - (N : ℝ))
      let pair := fun (f g : X → ℝ) => MeasureTheory.integral μ (fun x =>
        f x * MeasureTheory.integral μ (fun y => k (x-y) * g y))
      ∀ R B : ℝ, 0 < R → 0 ≤ B →
        let bound := fun f : X → ℝ => Measurable f ∧ ∀ x, |f x| ≤ B ∧ (R < ‖x‖ → f x = 0)
        let J := MeasureTheory.integral (μ.restrict (Metric.closedBall (0 : X) (2*R))) k
        ∀ f g : X → ℝ, bound f → bound g →
        (∀ x : X, ‖x‖ ≤ R →
          |MeasureTheory.integral μ (fun y => k (x-y) * f y)| ≤ B*J) ∧
        |pair f f - pair g g| ≤ 2*B*J * MeasureTheory.integral μ (fun y => |f y-g y|)) := by
  intro N α hN hα hαN X μ A k pair R B hR hB bound J f g hf hg
  have hA_pos : 0 < A := by
    dsimp only [A]
    have h1 : 0 < Real.Gamma (((N : ℝ) - α) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h2 : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h3 : 0 < Real.pi ^ ((N : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
    have h4 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hk_nonneg : ∀ z : X, 0 ≤ k z := by
    intro z
    dsimp only [k]
    split_ifs
    · exact le_rfl
    · positivity
  have hk_symm : ∀ z : X, k (-z) = k z := by
    intro z
    dsimp only [k]
    simp [neg_eq_zero, norm_neg]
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
  have hfinrank : Module.finrank ℝ X = N := by
    dsimp only [X]
    simp [finrank_euclideanSpace_fin]
  have hk_loc : MeasureTheory.LocallyIntegrable k μ := by
    refine MeasureTheory.locallyIntegrable_of_norm_le_rpow (C := A) (α := (N : ℝ) - α)
      (by rw [hfinrank]; exact hN) (by rw [hfinrank]; linarith)
      (Filter.Eventually.of_forall fun z => ?_) hk_meas.aestronglyMeasurable
    dsimp only [k]
    split_ifs with hz
    · rw [norm_zero]
      positivity
    · rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < A * ‖z‖ ^ (α - (N : ℝ)))]
      have hexp : -((N : ℝ) - α) = α - (N : ℝ) := by ring
      rw [hexp]
  have hk_int : MeasureTheory.IntegrableOn k (Metric.closedBall (0 : X) (2 * R)) μ :=
    hk_loc.integrableOn_isCompact (isCompact_closedBall (0 : X) (2 * R))
  have hJ_nonneg : 0 ≤ J := MeasureTheory.integral_nonneg (fun z => hk_nonneg z)
  have hinner : ∀ (h : X → ℝ), bound h → ∀ x : X, ‖x‖ ≤ R →
      MeasureTheory.Integrable (fun y => k (x - y) * h y) μ ∧
      MeasureTheory.integral μ (fun y => ‖k (x - y) * h y‖) ≤ B * J := by
    intro h hh x hx
    let dom : X → ℝ := fun y => B * (Metric.closedBall (0 : X) (2 * R)).indicator k (x - y)
    have hdom_int : MeasureTheory.Integrable dom μ := by
      have h1 : MeasureTheory.Integrable
          ((Metric.closedBall (0 : X) (2 * R)).indicator k) μ :=
        hk_int.integrable_indicator measurableSet_closedBall
      exact (h1.comp_sub_left x).const_mul B
    have hdom_val : MeasureTheory.integral μ dom = B * J := by
      dsimp only [dom, J]
      rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_sub_left_eq_self
            ((Metric.closedBall (0 : X) (2 * R)).indicator k) μ x,
          MeasureTheory.integral_indicator measurableSet_closedBall]
    have hpt : ∀ y : X, ‖k (x - y) * h y‖ ≤ dom y := by
      intro y
      dsimp only [dom]
      by_cases hy : R < ‖y‖
      · rw [(hh.2 y).2 hy, mul_zero, norm_zero]
        exact mul_nonneg hB (Set.indicator_nonneg (fun z _ => hk_nonneg z) _)
      · push Not at hy
        have hxy : x - y ∈ Metric.closedBall (0 : X) (2 * R) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          calc
            ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
            _ ≤ R + R := by linarith
            _ = 2 * R := by ring
        rw [Set.indicator_of_mem hxy, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hk_nonneg _),
            Real.norm_eq_abs, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hh.2 y).1 (hk_nonneg _)
    have hmeas_y : Measurable (fun y => k (x - y) * h y) :=
      (hk_meas.comp (measurable_const.sub measurable_id)).mul hh.1
    have hint_y : MeasureTheory.Integrable (fun y => k (x - y) * h y) μ :=
      hdom_int.mono' hmeas_y.aestronglyMeasurable (Filter.Eventually.of_forall hpt)
    refine ⟨hint_y, ?_⟩
    rw [← hdom_val]
    exact MeasureTheory.integral_mono hint_y.norm hdom_int hpt
  have hinner_abs : ∀ (h : X → ℝ), bound h → ∀ x : X, ‖x‖ ≤ R →
      |MeasureTheory.integral μ (fun y => k (x - y) * h y)| ≤ B * J := by
    intro h hh x hx
    exact (MeasureTheory.norm_integral_le_integral_norm _).trans (hinner h hh x hx).2
  refine ⟨hinner_abs f hf, ?_⟩
  have hprod_int : ∀ (h₁ h₂ : X → ℝ), bound h₁ → bound h₂ →
      MeasureTheory.Integrable (fun z : X × X => h₁ z.1 * (k (z.1 - z.2) * h₂ z.2)) (μ.prod μ) := by
    intro h₁ h₂ hh₁ hh₂
    rw [MeasureTheory.integrable_prod_iff]
    · refine ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩
      · by_cases hx : R < ‖x‖
        · simp [(hh₁.2 x).2 hx]
        · push Not at hx
          exact (hinner h₂ hh₂ x hx).1.const_mul (h₁ x)
      · let outerDom : X → ℝ := (Metric.closedBall (0 : X) R).indicator (fun _ => B * (B * J))
        have houter_int : MeasureTheory.Integrable outerDom μ := by
          rw [MeasureTheory.integrable_indicator_iff measurableSet_closedBall]
          exact MeasureTheory.integrableOn_const (hs := MeasureTheory.measure_closedBall_lt_top.ne)
        have hmeas_outer : MeasureTheory.AEStronglyMeasurable
            (fun x => MeasureTheory.integral μ (fun y => ‖h₁ x * (k (x - y) * h₂ y)‖)) μ := by
          have hm : Measurable (fun z : X × X => ‖h₁ z.1 * (k (z.1 - z.2) * h₂ z.2)‖) :=
            ((hh₁.1.comp measurable_fst).mul
              ((hk_meas.comp (measurable_fst.sub measurable_snd)).mul
                (hh₂.1.comp measurable_snd))).norm
          exact hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        refine houter_int.mono' hmeas_outer (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (MeasureTheory.integral_nonneg fun _ => norm_nonneg _)]
        dsimp only [outerDom]
        by_cases hx : R < ‖x‖
        · simp [(hh₁.2 x).2 hx]
          exact Set.indicator_nonneg (fun _ _ => by positivity) _
        · push Not at hx
          have hxB : x ∈ Metric.closedBall (0 : X) R := by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact hx
          rw [Set.indicator_of_mem hxB]
          have heq : (fun y => ‖h₁ x * (k (x - y) * h₂ y)‖) =
              (fun y => |h₁ x| * ‖k (x - y) * h₂ y‖) := by
            funext y
            rw [norm_mul, Real.norm_eq_abs]
          rw [heq, MeasureTheory.integral_const_mul]
          exact mul_le_mul (hh₁.2 x).1 (hinner h₂ hh₂ x hx).2
            (MeasureTheory.integral_nonneg fun _ => norm_nonneg _) hB
    · exact ((hh₁.1.comp measurable_fst).mul
        ((hk_meas.comp (measurable_fst.sub measurable_snd)).mul
          (hh₂.1.comp measurable_snd))).aestronglyMeasurable
  have hpair_eq_prod : ∀ (h₁ h₂ : X → ℝ),
      pair h₁ h₂ = MeasureTheory.integral μ (fun x =>
        MeasureTheory.integral μ (fun y => h₁ x * (k (x - y) * h₂ y))) := by
    intro h₁ h₂
    dsimp only [pair]
    congr 1
    funext x
    rw [MeasureTheory.integral_const_mul]
  have hpair_symm : pair f g = pair g f := by
    rw [hpair_eq_prod f g, hpair_eq_prod g f,
        MeasureTheory.integral_integral_swap (hprod_int f g hf hg)]
    congr 1
    funext y
    congr 1
    funext x
    have hks : k (x - y) = k (y - x) := by
      have : x - y = -(y - x) := by abel
      rw [this, hk_symm]
    rw [hks]
    ring
  have hslice_int : ∀ (h₁ h₂ : X → ℝ), bound h₁ → bound h₂ →
      MeasureTheory.Integrable (fun x => h₁ x * MeasureTheory.integral μ (fun y => k (x - y) * h₂ y)) μ := by
    intro h₁ h₂ hh₁ hh₂
    have h1 := (hprod_int h₁ h₂ hh₁ hh₂).integral_prod_left
    simpa [MeasureTheory.integral_const_mul] using h1
  have hsub_pair : ∀ (h : X → ℝ), bound h →
      pair f h - pair g h =
        MeasureTheory.integral μ (fun x => (f x - g x) * MeasureTheory.integral μ (fun y => k (x - y) * h y)) := by
    intro h hh
    dsimp only [pair]
    rw [← MeasureTheory.integral_sub (hslice_int f h hf hh) (hslice_int g h hg hh)]
    congr 1
    funext x
    ring
  have hdiff_eq : pair f f - pair g g =
      MeasureTheory.integral μ (fun x => (f x - g x) * MeasureTheory.integral μ (fun y => k (x - y) * f y)) +
      MeasureTheory.integral μ (fun x => (f x - g x) * MeasureTheory.integral μ (fun y => k (x - y) * g y)) := by
    have h1 := hsub_pair f hf
    have h2 := hsub_pair g hg
    linarith [hpair_symm]
  have habs_int : MeasureTheory.Integrable (fun x => |f x - g x|) μ := by
    let domfg : X → ℝ := (Metric.closedBall (0 : X) R).indicator (fun _ => 2 * B)
    have hdom_int : MeasureTheory.Integrable domfg μ := by
      rw [MeasureTheory.integrable_indicator_iff measurableSet_closedBall]
      exact MeasureTheory.integrableOn_const (hs := MeasureTheory.measure_closedBall_lt_top.ne)
    refine hdom_int.mono' (continuous_abs.measurable.comp (hf.1.sub hg.1)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    dsimp only [domfg]
    by_cases hx : R < ‖x‖
    · rw [(hf.2 x).2 hx, (hg.2 x).2 hx, sub_self, abs_zero]
      exact Set.indicator_nonneg (fun _ _ => by linarith) _
    · push Not at hx
      have hxB : x ∈ Metric.closedBall (0 : X) R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hx
      rw [Set.indicator_of_mem hxB]
      have htri := abs_sub (f x) (g x)
      linarith [(hf.2 x).1, (hg.2 x).1]
  have hterm_bd : ∀ (h : X → ℝ), bound h →
      |MeasureTheory.integral μ (fun x => (f x - g x) * MeasureTheory.integral μ (fun y => k (x - y) * h y))| ≤
        B * J * MeasureTheory.integral μ (fun x => |f x - g x|) := by
    intro h hh
    have hint_fg : MeasureTheory.Integrable
        (fun x => (f x - g x) * MeasureTheory.integral μ (fun y => k (x - y) * h y)) μ := by
      have h1 := (hslice_int f h hf hh).sub (hslice_int g h hg hh)
      exact h1.congr (Filter.Eventually.of_forall fun x => by
        change f x * MeasureTheory.integral μ (fun y => k (x - y) * h y) -
          g x * MeasureTheory.integral μ (fun y => k (x - y) * h y) = _
        ring)
    calc
      |MeasureTheory.integral μ (fun x => (f x - g x) * MeasureTheory.integral μ (fun y => k (x - y) * h y))|
          ≤ MeasureTheory.integral μ (fun x => ‖(f x - g x) * MeasureTheory.integral μ (fun y => k (x - y) * h y)‖) :=
            MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ MeasureTheory.integral μ (fun x => B * J * |f x - g x|) := by
            refine MeasureTheory.integral_mono hint_fg.norm (habs_int.const_mul (B * J)) (fun x => ?_)
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            by_cases hx : R < ‖x‖
            · rw [(hf.2 x).2 hx, (hg.2 x).2 hx, sub_self, abs_zero, zero_mul, mul_zero]
            · push Not at hx
              rw [mul_comm (B * J)]
              exact mul_le_mul_of_nonneg_left (hinner_abs h hh x hx) (abs_nonneg _)
      _ = B * J * MeasureTheory.integral μ (fun x => |f x - g x|) :=
            MeasureTheory.integral_const_mul _ _
  rw [hdiff_eq]
  have h1 := hterm_bd f hf
  have h2 := hterm_bd g hg
  have htri := abs_add_le
    (MeasureTheory.integral μ (fun x => (f x - g x) * MeasureTheory.integral μ (fun y => k (x - y) * f y)))
    (MeasureTheory.integral μ (fun x => (f x - g x) * MeasureTheory.integral μ (fun y => k (x - y) * g y)))
  linarith
