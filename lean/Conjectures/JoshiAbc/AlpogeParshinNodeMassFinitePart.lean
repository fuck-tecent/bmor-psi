import Mathlib

namespace AlpogeParshinNodeMassFinitePartAux

open MeasureTheory Set Real Complex
open scoped Real ENNReal Topology

private def bidisc : Set (ℂ × ℂ) := {zw | ‖zw.1‖ < 2 ∧ ‖zw.2‖ < 2}

private def annulus (a b : ℝ) : Set ℂ := {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}

private noncomputable def density (m : ℕ) (u : ℂ) : ℝ := Real.rpow ‖u‖ (2 / (m : ℝ))

private lemma measurableSet_annulus (a b : ℝ) : MeasurableSet (annulus a b) := by
  have h1 : MeasurableSet {z : ℂ | a < ‖z‖} := isOpen_lt continuous_const continuous_norm |>.measurableSet
  have h2 : MeasurableSet {z : ℂ | ‖z‖ < b} := isOpen_lt continuous_norm continuous_const |>.measurableSet
  exact h1.inter h2

private lemma rpow_add_le_add_rpow {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (a + b) ^ α ≤ a ^ α + b ^ α := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0
    simp [Real.zero_rpow hα0.ne']
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have hpow_pos : 0 < (a + b) ^ α := Real.rpow_pos_of_pos hpos α
    have h1 : a / (a + b) ≤ (a / (a + b)) ^ α := by
      by_cases ha0 : a = 0
      · subst ha0; simp [Real.zero_rpow hα0.ne']
      · have hq0 : 0 < a / (a + b) := div_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hpos
        have hq1 : a / (a + b) ≤ 1 := (div_le_one hpos).mpr (by linarith)
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hq0 hq1 hα1
    have h2 : b / (a + b) ≤ (b / (a + b)) ^ α := by
      by_cases hb0 : b = 0
      · subst hb0; simp [Real.zero_rpow hα0.ne']
      · have hq0 : 0 < b / (a + b) := div_pos (lt_of_le_of_ne hb (Ne.symm hb0)) hpos
        have hq1 : b / (a + b) ≤ 1 := (div_le_one hpos).mpr (by linarith)
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hq0 hq1 hα1
    have hsum : (1 : ℝ) ≤ (a / (a + b)) ^ α + (b / (a + b)) ^ α := by
      have hadd : a / (a + b) + b / (a + b) = 1 := by
        rw [← add_div, div_self hpos.ne']
      linarith
    rw [Real.div_rpow ha hpos.le, Real.div_rpow hb hpos.le, ← add_div] at hsum
    exact (one_le_div hpow_pos).mp hsum

private lemma abs_density_sub_le {m : ℕ} (hm : 2 ≤ m) (u v : ℂ) :
    |density m u - density m v| ≤ ‖u - v‖ ^ (2 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hα0 : 0 < 2 / (m : ℝ) := div_pos (by norm_num) hm_pos
  have hα1 : 2 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hm)
  have hle1 : density m u - density m v ≤ ‖u - v‖ ^ (2 / (m : ℝ)) := by
    have htri : ‖u‖ ≤ ‖v‖ + ‖u - v‖ := by
      have h := norm_add_le (u - v) v
      rw [sub_add_cancel] at h
      linarith
    have h1 : ‖u‖ ^ (2 / (m : ℝ)) ≤ (‖v‖ + ‖u - v‖) ^ (2 / (m : ℝ)) :=
      Real.rpow_le_rpow (norm_nonneg u) htri hα0.le
    have h2 := rpow_add_le_add_rpow (norm_nonneg v) (norm_nonneg (u - v)) hα0 hα1
    dsimp [density]
    linarith
  have hle2 : density m v - density m u ≤ ‖u - v‖ ^ (2 / (m : ℝ)) := by
    have htri : ‖v‖ ≤ ‖u‖ + ‖u - v‖ := by
      have h := norm_add_le (v - u) u
      rw [sub_add_cancel, norm_sub_rev] at h
      linarith
    have h1 : ‖v‖ ^ (2 / (m : ℝ)) ≤ (‖u‖ + ‖u - v‖) ^ (2 / (m : ℝ)) :=
      Real.rpow_le_rpow (norm_nonneg v) htri hα0.le
    have h2 := rpow_add_le_add_rpow (norm_nonneg u) (norm_nonneg (u - v)) hα0 hα1
    dsimp [density]
    linarith
  exact abs_le.mpr ⟨by linarith, hle1⟩

private lemma schwarz_first {F : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F bidisc)
    (hFb : ∀ zw ∈ bidisc, ‖F zw‖ ≤ 1) {z w : ℂ} (hz : ‖z‖ < 2) (hw : ‖w‖ < 2) :
    ‖F (z, w) - F (0, w)‖ ≤ ‖z‖ := by
  let g : ℂ → ℂ := fun ζ => F (ζ, w)
  have hmaps_bidisc : MapsTo (fun ζ : ℂ => (ζ, w)) (Metric.ball 0 2) bidisc := by
    intro ζ hζ
    exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hζ, hw⟩
  have hdg : DifferentiableOn ℂ g (Metric.ball 0 2) :=
    hF.comp ((differentiable_id.prodMk (differentiable_const w)).differentiableOn) hmaps_bidisc
  have hmaps_ball : MapsTo g (Metric.ball 0 2) (Metric.closedBall (g 0) 2) := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : ‖F (ζ, w)‖ ≤ 1 := hFb (ζ, w) (hmaps_bidisc hζ)
    have h2 : ‖F (0, w)‖ ≤ 1 := hFb (0, w) ⟨by simp, hw⟩
    calc ‖F (ζ, w) - F (0, w)‖ ≤ ‖F (ζ, w)‖ + ‖F (0, w)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add h1 h2
      _ = 2 := by norm_num
  have h := Complex.dist_le_dist_of_mapsTo_ball hdg hmaps_ball (by simpa [Metric.mem_ball] using hz)
  simpa [g, dist_eq_norm] using h

private lemma schwarz_second {F : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F bidisc)
    (hFb : ∀ zw ∈ bidisc, ‖F zw‖ ≤ 1) {z w : ℂ} (hz : ‖z‖ < 2) (hw : ‖w‖ < 2) :
    ‖F (z, w) - F (z, 0)‖ ≤ ‖w‖ := by
  let g : ℂ → ℂ := fun ζ => F (z, ζ)
  have hmaps_bidisc : MapsTo (fun ζ : ℂ => (z, ζ)) (Metric.ball 0 2) bidisc := by
    intro ζ hζ
    exact ⟨hz, by simpa [Metric.mem_ball, dist_zero_right] using hζ⟩
  have hdg : DifferentiableOn ℂ g (Metric.ball 0 2) :=
    hF.comp (((differentiable_const z).prodMk differentiable_id).differentiableOn) hmaps_bidisc
  have hmaps_ball : MapsTo g (Metric.ball 0 2) (Metric.closedBall (g 0) 2) := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : ‖F (z, ζ)‖ ≤ 1 := hFb (z, ζ) (hmaps_bidisc hζ)
    have h2 : ‖F (z, 0)‖ ≤ 1 := hFb (z, 0) ⟨hz, by simp⟩
    calc ‖F (z, ζ) - F (z, 0)‖ ≤ ‖F (z, ζ)‖ + ‖F (z, 0)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add h1 h2
      _ = 2 := by norm_num
  have h := Complex.dist_le_dist_of_mapsTo_ball hdg hmaps_ball (by simpa [Metric.mem_ball] using hw)
  simpa [g, dist_eq_norm] using h

private lemma density_sub_first_le {m : ℕ} (hm : 2 ≤ m) {F : ℂ × ℂ → ℂ}
    (hF : DifferentiableOn ℂ F bidisc) (hFb : ∀ zw ∈ bidisc, ‖F zw‖ ≤ 1)
    {z w : ℂ} (hz : ‖z‖ < 2) (hw : ‖w‖ < 2) :
    |density m (F (z, w)) - density m (F (0, w))| ≤ ‖z‖ ^ (2 / (m : ℝ)) := by
  have hα0 : 0 ≤ 2 / (m : ℝ) := by positivity
  exact (abs_density_sub_le hm _ _).trans
    (Real.rpow_le_rpow (norm_nonneg _) (schwarz_first hF hFb hz hw) hα0)

private lemma density_sub_second_le {m : ℕ} (hm : 2 ≤ m) {F : ℂ × ℂ → ℂ}
    (hF : DifferentiableOn ℂ F bidisc) (hFb : ∀ zw ∈ bidisc, ‖F zw‖ ≤ 1)
    {z w : ℂ} (hz : ‖z‖ < 2) (hw : ‖w‖ < 2) :
    |density m (F (z, w)) - density m (F (z, 0))| ≤ ‖w‖ ^ (2 / (m : ℝ)) := by
  have hα0 : 0 ≤ 2 / (m : ℝ) := by positivity
  exact (abs_density_sub_le hm _ _).trans
    (Real.rpow_le_rpow (norm_nonneg _) (schwarz_second hF hFb hz hw) hα0)

private lemma polarCoord_symm_eq_mul_exp (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma norm_polarCoord_symm_of_pos {r θ : ℝ} (hr : 0 < r) :
    ‖Complex.polarCoord.symm (r, θ)‖ = r := by
  rw [Complex.norm_polarCoord_symm, abs_of_pos hr]

private lemma mem_annulus_polarCoord_iff {a b : ℝ} {p : ℝ × ℝ} (hr : 0 < p.1) :
    Complex.polarCoord.symm p ∈ annulus a b ↔ p.1 ∈ Ioo a b := by
  simp only [annulus, mem_ofPred_eq, Complex.norm_polarCoord_symm, abs_of_pos hr, mem_Ioo]

private lemma lintegral_annulus_eq_polar {a b : ℝ} (ha : 0 ≤ a) (g : ℂ → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ z in annulus a b, g z =
      ∫⁻ r in Ioo a b, ∫⁻ θ in Ioo (-π) π,
        ENNReal.ofReal r * g (Complex.polarCoord.symm (r, θ)) := by
  rw [← lintegral_indicator (measurableSet_annulus a b)]
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have hsub : Ioo a b ×ˢ Ioo (-π) π ⊆ polarCoord.target := by
    intro p hp
    exact ⟨lt_of_le_of_lt ha hp.1.1, hp.2⟩
  have heq : ∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 • (annulus a b).indicator g (Complex.polarCoord.symm p) =
      ∫⁻ p in Ioo a b ×ˢ Ioo (-π) π,
        ENNReal.ofReal p.1 * g (Complex.polarCoord.symm p) := by
    rw [← lintegral_indicator polarCoord.open_target.measurableSet,
      ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ polarCoord.target
    · rw [Set.indicator_of_mem hp]
      have hr : 0 < p.1 := hp.1
      by_cases h : p.1 ∈ Ioo a b
      · have hm : Complex.polarCoord.symm p ∈ annulus a b :=
          (mem_annulus_polarCoord_iff hr).mpr h
        have hp' : p ∈ Ioo a b ×ˢ Ioo (-π) π := ⟨h, hp.2⟩
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hp', smul_eq_mul]
      · have hm : Complex.polarCoord.symm p ∉ annulus a b :=
          fun h' => h ((mem_annulus_polarCoord_iff hr).mp h')
        have hp' : p ∉ Ioo a b ×ˢ Ioo (-π) π := fun h' => h h'.1
        rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hp', smul_zero]
    · have hp' : p ∉ Ioo a b ×ˢ Ioo (-π) π := fun h' => hp (hsub h')
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp']
  rw [heq]
  have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g (Complex.polarCoord.symm p)) := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).mul ?_
    exact hg.comp (Complex.equivRealProdCLM.symm.continuous.comp continuous_polarCoord_symm).measurable
  change ∫⁻ p in Ioo a b ×ˢ Ioo (-π) π,
      ENNReal.ofReal p.1 * g (Complex.polarCoord.symm p) ∂(volume.prod volume) = _
  rw [setLIntegral_prod _ hmeas.aemeasurable]

private lemma integral_annulus_eq_polar {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (f : ℂ → ℝ)
    (hf : IntegrableOn f (annulus a b) volume) :
    ∫ z in annulus a b, f z =
      ∫ r in a..b, ∫ θ in (-π)..π, r * f (Complex.polarCoord.symm (r, θ)) := by
  have h1 : ∫ z in annulus a b, f z = ∫ z, (annulus a b).indicator f z :=
    (integral_indicator (measurableSet_annulus a b)).symm
  rw [h1, ← Complex.integral_comp_polarCoord_symm]
  have hsub : Ioo a b ×ˢ Ioo (-π) π ⊆ polarCoord.target := by
    intro p hp
    exact ⟨lt_of_le_of_lt ha hp.1.1, hp.2⟩
  have h2 : ∫ p in polarCoord.target,
      p.1 • (annulus a b).indicator f (Complex.polarCoord.symm p) =
      ∫ p in Ioo a b ×ˢ Ioo (-π) π, p.1 * f (Complex.polarCoord.symm p) := by
    rw [← integral_indicator polarCoord.open_target.measurableSet,
      ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ polarCoord.target
    · rw [Set.indicator_of_mem hp]
      have hr : 0 < p.1 := hp.1
      by_cases h : p.1 ∈ Ioo a b
      · have hm : Complex.polarCoord.symm p ∈ annulus a b :=
          (mem_annulus_polarCoord_iff hr).mpr h
        have hp' : p ∈ Ioo a b ×ˢ Ioo (-π) π := ⟨h, hp.2⟩
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hp', smul_eq_mul]
      · have hm : Complex.polarCoord.symm p ∉ annulus a b :=
          fun h' => h ((mem_annulus_polarCoord_iff hr).mp h')
        have hp' : p ∉ Ioo a b ×ˢ Ioo (-π) π := fun h' => h h'.1
        rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hp', smul_zero]
    · have hp' : p ∉ Ioo a b ×ˢ Ioo (-π) π := fun h' => hp (hsub h')
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp']
  rw [h2]
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ => p.1 * f (Complex.polarCoord.symm p))
      (Ioo a b ×ˢ Ioo (-π) π) volume := by
    have hcont_symm : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) :=
      Complex.equivRealProdCLM.symm.continuous.comp continuous_polarCoord_symm
    have haesm : AEStronglyMeasurable (fun p : ℝ × ℝ => p.1 * f (Complex.polarCoord.symm p))
        (volume.restrict (Ioo a b ×ˢ Ioo (-π) π)) := by
      have hf_m := hf.aestronglyMeasurable
      have hqm : QuasiMeasurePreserving (fun p : ℝ × ℝ => Complex.polarCoord.symm p)
          (volume.restrict (Ioo a b ×ˢ Ioo (-π) π)) (volume.restrict (annulus a b)) := by
        refine ⟨hcont_symm.measurable.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hzero => ?_⟩
        rw [Measure.map_apply hcont_symm.measurable hs]
        have hmeas_ind : ∫⁻ z in annulus a b, s.indicator 1 z = 0 := by
          rw [lintegral_indicator_one hs]
          exact hzero
        have hpolar := lintegral_annulus_eq_polar (b := b) ha (s.indicator 1) (measurable_const.indicator hs)
        rw [hmeas_ind] at hpolar
        have hmeas_p : Measurable (fun p : ℝ × ℝ =>
            ENNReal.ofReal p.1 * s.indicator 1 (Complex.polarCoord.symm p)) :=
          (ENNReal.measurable_ofReal.comp measurable_fst).mul
            ((measurable_const.indicator hs).comp hcont_symm.measurable)
        have hprod0 : ∫⁻ p in Ioo a b ×ˢ Ioo (-π) π,
            ENNReal.ofReal p.1 * s.indicator 1 (Complex.polarCoord.symm p) = 0 := by
          change ∫⁻ p in Ioo a b ×ˢ Ioo (-π) π,
            ENNReal.ofReal p.1 * s.indicator 1 (Complex.polarCoord.symm p) ∂(volume.prod volume) = 0
          rw [setLIntegral_prod _ hmeas_p.aemeasurable]
          exact hpolar.symm
        have hae0 := (lintegral_eq_zero_iff hmeas_p).mp hprod0
        have hae_sub : ∀ᵐ p ∂(volume.restrict (Ioo a b ×ˢ Ioo (-π) π)),
            p ∉ (fun p : ℝ × ℝ => Complex.polarCoord.symm p) ⁻¹' s := by
          filter_upwards [hae0, ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp hmem
          intro hps
          have hr : 0 < p.1 := lt_of_le_of_lt ha hmem.1.1
          have hps' : Complex.polarCoord.symm p ∈ s := hps
          have hne : ENNReal.ofReal p.1 * s.indicator 1 (Complex.polarCoord.symm p) ≠ 0 := by
            rw [Set.indicator_of_mem hps', Pi.one_apply, mul_one]
            exact (ENNReal.ofReal_pos.mpr hr).ne'
          exact hne hp
        rw [ae_iff] at hae_sub
        simpa only [Classical.not_not, Set.ofPred_mem_eq] using hae_sub
      exact (continuous_fst.aestronglyMeasurable).mul (hf_m.comp_quasiMeasurePreserving hqm)
    refine ⟨haesm, ?_⟩
    have hfin : HasFiniteIntegral f (volume.restrict (annulus a b)) := hf.hasFiniteIntegral
    rw [HasFiniteIntegral] at hfin ⊢
    have hnorm : ∀ p ∈ Ioo a b ×ˢ Ioo (-π) π,
        ‖p.1 * f (Complex.polarCoord.symm p)‖ₑ =
          ENNReal.ofReal p.1 * ‖f (Complex.polarCoord.symm p)‖ₑ := by
      intro p hp
      have hr : 0 < p.1 := lt_of_le_of_lt ha hp.1.1
      rw [eNorm_mul, Real.eNorm_eq_ofReal hr.le]
    have hle : ∫⁻ p in Ioo a b ×ˢ Ioo (-π) π, ‖p.1 * f (Complex.polarCoord.symm p)‖ₑ =
        ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • ‖(annulus a b).indicator f (Complex.polarCoord.symm p)‖ₑ := by
      rw [← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
        ← lintegral_indicator polarCoord.open_target.measurableSet]
      refine lintegral_congr fun p => ?_
      by_cases hp : p ∈ polarCoord.target
      · rw [Set.indicator_of_mem hp]
        have hr : 0 < p.1 := hp.1
        by_cases h : p.1 ∈ Ioo a b
        · have hm : Complex.polarCoord.symm p ∈ annulus a b :=
            (mem_annulus_polarCoord_iff hr).mpr h
          have hp' : p ∈ Ioo a b ×ˢ Ioo (-π) π := ⟨h, hp.2⟩
          rw [Set.indicator_of_mem hp', Set.indicator_of_mem hm, smul_eq_mul, hnorm p hp']
        · have hm : Complex.polarCoord.symm p ∉ annulus a b :=
            fun h' => h ((mem_annulus_polarCoord_iff hr).mp h')
          have hp' : p ∉ Ioo a b ×ˢ Ioo (-π) π := fun h' => h h'.1
          rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hp', eNorm_zero, smul_zero]
      · have hp' : p ∉ Ioo a b ×ˢ Ioo (-π) π := fun h' => hp (hsub h')
        rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp']
    rw [hle]
    have hpc := Complex.lintegral_comp_polarCoord_symm (fun z => ‖(annulus a b).indicator f z‖ₑ)
    rw [hpc]
    have hind : ∫⁻ z, ‖(annulus a b).indicator f z‖ₑ = ∫⁻ z in annulus a b, ‖f z‖ₑ := by
      rw [← lintegral_indicator (measurableSet_annulus a b)]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ annulus a b <;> simp [hz]
    rw [hind]
    exact hfin
  change ∫ p in Ioo a b ×ˢ Ioo (-π) π,
      p.1 * f (Complex.polarCoord.symm p) ∂(volume.prod volume) = _
  rw [setIntegral_prod _ hint_prod]
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]

private lemma integrableOn_annulus_rpow {a b β : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hβ : a = 0 → -2 < β) :
    IntegrableOn (fun z : ℂ => ‖z‖ ^ β) (annulus a b) volume := by
  have hcont : ContinuousOn (fun z : ℂ => ‖z‖ ^ β) (annulus a b) := by
    intro z hz
    have hz0 : ‖z‖ ≠ 0 := (lt_of_le_of_lt ha hz.1).ne'
    exact (continuous_norm.continuousAt.rpow_const (Or.inl hz0)).continuousWithinAt
  refine ⟨hcont.aestronglyMeasurable (measurableSet_annulus a b), ?_⟩
  rw [HasFiniteIntegral]
  have hmeas : Measurable (fun z : ℂ => ‖‖z‖ ^ β‖ₑ) :=
    (continuous_norm.measurable.pow_const β).eNorm
  rw [lintegral_annulus_eq_polar ha _ hmeas]
  have hstep : ∀ r ∈ Ioo a b,
      ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r * ‖‖Complex.polarCoord.symm (r, θ)‖ ^ β‖ₑ =
        ENNReal.ofReal (2 * π) * ENNReal.ofReal (r ^ (β + 1)) := by
    intro r hr
    have hr0 : 0 < r := lt_of_le_of_lt ha hr.1
    have heq : ∀ θ : ℝ, ENNReal.ofReal r * ‖‖Complex.polarCoord.symm (r, θ)‖ ^ β‖ₑ =
        ENNReal.ofReal (r ^ (β + 1)) := by
      intro θ
      rw [norm_polarCoord_symm_of_pos hr0, Real.eNorm_eq_ofReal (Real.rpow_nonneg hr0.le _),
        ← ENNReal.ofReal_mul hr0.le, mul_comm, ← Real.rpow_add_one hr0.ne']
    simp_rw [heq]
    rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul, mul_comm]
  rw [setLIntegral_congr_fun measurableSet_Ioo hstep, lintegral_const_mul _ (by fun_prop)]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hint : IntervalIntegrable (fun r : ℝ => r ^ (β + 1)) volume a b := by
    by_cases ha0 : a = 0
    · subst ha0
      have hgt : -1 < β + 1 := by linarith [hβ rfl]
      exact intervalIntegral.intervalIntegrable_rpow' hgt
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      intro r hr
      exact (continuousAt_id.rpow_const (Or.inl (lt_of_lt_of_le ha_pos hr.1).ne')).continuousWithinAt
  have hfin := hint.1.hasFiniteIntegral
  rw [HasFiniteIntegral] at hfin
  have heq2 : ∫⁻ r in Ioo a b, ENNReal.ofReal (r ^ (β + 1)) =
      ∫⁻ r in Ioc a b, ‖r ^ (β + 1)‖ₑ := by
    rw [setLIntegral_congr Ioo_ae_eq_Ioc]
    refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have hr0 : 0 < r := lt_of_le_of_lt ha hr.1
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hr0.le _)]
  rw [heq2]
  exact hfin

private lemma integral_annulus_rpow {a b β : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hβ : a = 0 → -2 < β) :
    ∫ z in annulus a b, ‖z‖ ^ β = 2 * π * ∫ r in a..b, r ^ (β + 1) := by
  rw [integral_annulus_eq_polar ha hab _ (integrableOn_annulus_rpow ha hab hβ)]
  have h1 : ∀ r ∈ Ioo a b,
      ∫ θ in (-π)..π, r * ‖Complex.polarCoord.symm (r, θ)‖ ^ β = 2 * π * r ^ (β + 1) := by
    intro r hr
    have hr0 : 0 < r := lt_of_le_of_lt ha hr.1
    have hconst : ∀ θ : ℝ, r * ‖Complex.polarCoord.symm (r, θ)‖ ^ β = r ^ (β + 1) := by
      intro θ
      rw [norm_polarCoord_symm_of_pos hr0, mul_comm, ← Real.rpow_add_one hr0.ne']
    simp_rw [hconst]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, ← two_mul]
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo h1, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]

private lemma integral_annulus_inv_sq {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∫ z in annulus a 1, (1 : ℝ) / ‖z‖ ^ 2 = 2 * π * Real.log a⁻¹ := by
  have heq : EqOn (fun z : ℂ => (1 : ℝ) / ‖z‖ ^ 2) (fun z : ℂ => ‖z‖ ^ (-2 : ℝ)) (annulus a 1) := by
    intro z hz
    have hz0 : 0 < ‖z‖ := lt_trans ha hz.1
    dsimp only
    rw [one_div, Real.rpow_neg hz0.le, Real.rpow_ofNat]
  rw [setIntegral_congr_fun (measurableSet_annulus a 1) heq,
    integral_annulus_rpow ha.le ha1 (fun h => by linarith)]
  have hr : ∀ r ∈ uIcc a 1, r ^ ((-2 : ℝ) + 1) = r⁻¹ := by
    intro r hr
    rw [uIcc_of_le ha1] at hr
    have hr0 : 0 < r := lt_of_lt_of_le ha hr.1
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  rw [intervalIntegral.integral_congr hr, integral_inv_of_pos ha (by norm_num), one_div]

private lemma measure_sphere_zero (r : ℝ) : volume {z : ℂ | ‖z‖ = r} = 0 := by
  by_cases hr : r ≤ 0
  · by_cases hr0 : r = 0
    · subst hr0
      have : {z : ℂ | ‖z‖ = 0} = {0} := by ext z; simp
      rw [this]; exact measure_singleton 0
    · have hneg : r < 0 := lt_of_le_of_ne hr hr0
      have : {z : ℂ | ‖z‖ = r} = ∅ := by
        ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        linarith [norm_nonneg z]
      rw [this, measure_empty]
  · have hrpos : 0 < r := lt_of_not_ge hr
    have hmem : {z : ℂ | ‖z‖ = r} ⊆ Metric.sphere (0 : ℂ) r := by
      intro z hz; simpa [Metric.mem_sphere] using hz
    exact measure_mono_null hmem (Measure.addHaar_sphere volume 0 r)

private lemma setIntegral_annulus_split {a c b : ℝ} (hac : a < c) (hcb : c < b) {f : ℂ → ℝ}
    (hf : IntegrableOn f (annulus a b) volume) :
    ∫ z in annulus a b, f z = (∫ z in annulus a c, f z) + (∫ z in annulus c b, f z) := by
  have hsub1 : annulus a c ⊆ annulus a b := fun z hz => ⟨hz.1, hz.2.trans hcb⟩
  have hsub2 : annulus c b ⊆ annulus a b := fun z hz => ⟨hac.trans hz.1, hz.2⟩
  have hdisj : Disjoint (annulus a c) (annulus c b) := by
    rw [Set.disjoint_left]
    intro z h1 h2
    linarith [h1.2, h2.1]
  have hae : annulus a b =ᵐ[volume] annulus a c ∪ annulus c b := by
    rw [ae_eq_set]
    constructor
    · have hdiff : annulus a b \ (annulus a c ∪ annulus c b) ⊆ {z : ℂ | ‖z‖ = c} := by
        intro z hz
        simp only [mem_sdiff, mem_union, annulus, mem_ofPred_eq] at hz ⊢
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hz.2 (Or.inl ⟨hz.1.1, hlt⟩)
        · exact hz.2 (Or.inr ⟨hgt, hz.1.2⟩)
      exact measure_mono_null hdiff (measure_sphere_zero c)
    · have hempty : (annulus a c ∪ annulus c b) \ annulus a b = ∅ := by
        rw [Set.sdiff_eq_empty]
        exact Set.union_subset hsub1 hsub2
      rw [hempty, measure_empty]
  rw [setIntegral_congr_set hae,
    setIntegral_union hdisj (measurableSet_annulus c b) (hf.mono_set hsub1) (hf.mono_set hsub2)]

private lemma theta_integral_shift (r α : ℝ) (h : ℂ → ℝ) :
    ∫ θ in (-π)..π, h ((r : ℂ) * Complex.exp (((α - θ : ℝ) : ℂ) * Complex.I)) =
      ∫ θ in (-π)..π, h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let g : ℝ → ℝ := fun t => h ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
  have hper : Function.Periodic g (2 * π) := by
    intro t
    dsimp [g]
    congr 2
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    have : ((2 * π : ℝ) : ℂ) * Complex.I = 2 * ↑π * Complex.I := by push_cast; ring
    rw [this, Complex.exp_two_pi_mul_I, mul_one]
  change ∫ θ in (-π)..π, g (α - θ) = ∫ θ in (-π)..π, g θ
  rw [intervalIntegral.integral_comp_sub_left g α]
  have hlen : (α - -π) = (α - π) + 2 * π := by ring
  rw [hlen, hper.intervalIntegral_add_eq (α - π) (-π)]
  have hlen2 : (-π) + 2 * π = π := by ring
  rw [hlen2]

private lemma isCompact_closedAnnulus (a b : ℝ) :
    IsCompact {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} :=
  Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := b)).subset fun z hz => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz.2)

private lemma continuousOn_theta_integral {a b : ℝ} (ha : 0 < a)
    {h : ℂ → ℝ} (hcont : ContinuousOn h {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b}) :
    ContinuousOn (fun r : ℝ => ∫ θ in (-π)..π, h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (Icc a b) := by
  let Φ : ℝ × ℝ → ℝ := fun p => h ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
  have hΦ_cont : ContinuousOn Φ (Icc a b ×ˢ Icc (-π) π) := by
    have hmaps : MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Icc a b ×ˢ Icc (-π) π) {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} := by
      intro p hp
      have hp1 : 0 < p.1 := lt_of_lt_of_le ha hp.1.1
      dsimp only [mem_ofPred_eq]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp1,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hp.1
    exact hcont.comp (by fun_prop) hmaps
  have huc : UniformContinuousOn Φ (Icc a b ×ˢ Icc (-π) π) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hΦ_cont
  rw [Metric.continuousOn_iff]
  intro r hr ε hε
  have hpi_pos : 0 < 2 * π := by positivity
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_prop⟩ := huc (ε / (2 * π + 1)) (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun r' hr' hdist => ?_⟩
  have hint_r : IntervalIntegrable (fun θ => Φ (r, θ)) volume (-π) π := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith [Real.pi_pos])]
    exact hΦ_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun θ hθ => ⟨hr, hθ⟩
  have hint_r' : IntervalIntegrable (fun θ => Φ (r', θ)) volume (-π) π := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith [Real.pi_pos])]
    exact hΦ_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun θ hθ => ⟨hr', hθ⟩
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_r' hint_r]
  have hbd : ∀ θ ∈ Icc (-π) π, ‖Φ (r', θ) - Φ (r, θ)‖ ≤ ε / (2 * π + 1) := by
    intro θ hθ
    have hpd : dist (r', θ) (r, θ) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hdist
    have hlt := hδ_prop (r', θ) ⟨hr', hθ⟩ (r, θ) ⟨hr, hθ⟩ hpd
    rw [Real.dist_eq] at hlt
    exact hlt.le
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π)
    (C := ε / (2 * π + 1)) fun θ hθ => by
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ
      exact hbd θ (Ioc_subset_Icc_self hθ)
  rw [Real.norm_eq_abs] at hle
  have hlen : |π - -π| = 2 * π := by
    rw [sub_neg_eq_add, ← two_mul, abs_of_pos hpi_pos]
  rw [hlen] at hle
  have hstrict : ε / (2 * π + 1) * (2 * π) < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  exact lt_of_le_of_lt hle hstrict

set_option maxHeartbeats 800000 in
private lemma radial_inv_subst {q_norm r₀ : ℝ} (hq0 : 0 < q_norm) (hqr0 : q_norm < r₀)
    (hr01 : r₀ < 1) (hr0_sq : r₀ * r₀ = q_norm)
    {K : ℝ → ℝ} (hK_cont : ContinuousOn K (Icc q_norm r₀)) :
    ∫ r in q_norm..r₀, r⁻¹ * K r = ∫ s in r₀..1, s⁻¹ * K (q_norm / s) := by
  have hr0_pos : 0 < r₀ := lt_trans hq0 hqr0
  have hq_div_r0 : q_norm / r₀ = r₀ := by
    rw [div_eq_iff hr0_pos.ne']; exact hr0_sq.symm
  have hf_cont : ContinuousOn (fun r : ℝ => r⁻¹ * K r) (Icc q_norm r₀) :=
    (continuousOn_inv₀.mono fun r (hr : r ∈ Icc q_norm r₀) => (lt_of_lt_of_le hq0 hr.1).ne').mul hK_cont
  let φ : ℝ → ℝ := fun s => q_norm / s
  have hφ_deriv : ∀ s ∈ uIcc r₀ 1, HasDerivAt φ (-(q_norm / s ^ 2)) s := by
    intro s hs
    rw [uIcc_of_le hr01.le] at hs
    have hs0 : s ≠ 0 := (lt_of_lt_of_le hr0_pos hs.1).ne'
    have h1 : HasDerivAt (fun x : ℝ => q_norm * x⁻¹) (q_norm * -(s ^ 2)⁻¹) s :=
      (hasDerivAt_inv hs0).const_mul q_norm
    have heq1 : (fun x : ℝ => q_norm * x⁻¹) = φ := by
      ext t; exact (div_eq_mul_inv q_norm t).symm
    have heq2 : q_norm * -(s ^ 2)⁻¹ = -(q_norm / s ^ 2) := by
      rw [mul_neg, ← div_eq_mul_inv]
    rw [heq1, heq2] at h1
    exact h1
  have hφ'_cont : ContinuousOn (fun s : ℝ => -(q_norm / s ^ 2)) (uIcc r₀ 1) := by
    rw [uIcc_of_le hr01.le]
    refine ContinuousOn.neg (ContinuousOn.div continuousOn_const (continuousOn_pow 2) ?_)
    intro s hs
    exact pow_ne_zero 2 (lt_of_lt_of_le hr0_pos hs.1).ne'
  have hφ_maps : MapsTo φ (uIcc r₀ 1) (Icc q_norm r₀) := by
    intro s hs
    rw [uIcc_of_le hr01.le] at hs
    have hs0 : 0 < s := lt_of_lt_of_le hr0_pos hs.1
    refine ⟨?_, ?_⟩
    · exact le_div_iff₀ hs0 |>.mpr (by nlinarith [hs.2])
    · exact div_le_iff₀ hs0 |>.mpr (by nlinarith [hr0_sq, hs.1])
  have hsub_eq : ∫ s in r₀..1, ((φ s)⁻¹ * K (φ s)) * -(q_norm / s ^ 2) =
      ∫ r in φ r₀..φ 1, r⁻¹ * K r :=
    intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont
      (hf_cont.mono hφ_maps.image_subset)
  have hφr0 : φ r₀ = r₀ := hq_div_r0
  have hφ1 : φ 1 = q_norm := div_one q_norm
  rw [hφr0, hφ1, intervalIntegral.integral_symm q_norm r₀] at hsub_eq
  have hsimp : ∫ s in r₀..1, ((φ s)⁻¹ * K (φ s)) * -(q_norm / s ^ 2) =
      -(∫ s in r₀..1, s⁻¹ * K (q_norm / s)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hr01.le] at hs
    have hs0 : s ≠ 0 := (lt_of_lt_of_le hr0_pos hs.1).ne'
    dsimp only [φ]
    have hcoeff : (-(q_norm / s ^ 2)) * (q_norm / s)⁻¹ = -(s⁻¹) := by
      rw [inv_div, neg_mul, div_mul_div_comm, sq,
        show q_norm * s / (s * s * q_norm) = ((q_norm * s) * 1) / ((q_norm * s) * s) by ring,
        mul_div_mul_left 1 s (mul_ne_zero hq0.ne' hs0), one_div]
    calc ((q_norm / s)⁻¹ * K (q_norm / s)) * -(q_norm / s ^ 2)
        = ((-(q_norm / s ^ 2)) * (q_norm / s)⁻¹) * K (q_norm / s) := by ring
      _ = -(s⁻¹) * K (q_norm / s) := by rw [hcoeff]
      _ = -(s⁻¹ * K (q_norm / s)) := by ring
  linarith

private lemma integral_annulus_inv_change {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {h : ℂ → ℝ} (hcont : ContinuousOn h {z : ℂ | ‖q‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1}) :
    ∫ z in annulus ‖q‖ (Real.sqrt ‖q‖), h z / ‖z‖ ^ 2 =
      ∫ w in annulus (Real.sqrt ‖q‖) 1, h (q / w) / ‖w‖ ^ 2 := by
  set r₀ := Real.sqrt ‖q‖
  have hr0_pos : 0 < r₀ := Real.sqrt_pos.mpr hq0
  have hqr0 : ‖q‖ < r₀ := by
    have hlt : ‖q‖ ^ 2 < ‖q‖ := by nlinarith
    have hsq : Real.sqrt (‖q‖ ^ 2) < Real.sqrt ‖q‖ := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    rwa [Real.sqrt_sq hq0.le] at hsq
  have hr01 : r₀ < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hq0.le hq1
  have hr0_sq : r₀ * r₀ = ‖q‖ := Real.mul_self_sqrt hq0.le
  have hcomp_cont1 : ContinuousOn (fun z : ℂ => h z / ‖z‖ ^ 2) {z : ℂ | ‖q‖ ≤ ‖z‖ ∧ ‖z‖ ≤ r₀} := by
    refine ContinuousOn.div (hcont.mono fun z hz => ⟨hz.1, hz.2.trans hr01.le⟩)
      (continuous_norm.pow 2).continuousOn ?_
    intro z hz
    exact pow_ne_zero 2 (lt_of_lt_of_le hq0 hz.1).ne'
  have hcomp_cont2 : ContinuousOn (fun w : ℂ => h (q / w) / ‖w‖ ^ 2)
      {w : ℂ | r₀ ≤ ‖w‖ ∧ ‖w‖ ≤ 1} := by
    have hmaps : MapsTo (fun w : ℂ => q / w) {w : ℂ | r₀ ≤ ‖w‖ ∧ ‖w‖ ≤ 1}
        {z : ℂ | ‖q‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
      intro w hw
      have hw0 : 0 < ‖w‖ := lt_of_lt_of_le hr0_pos hw.1
      dsimp only [mem_ofPred_eq]
      rw [norm_div]
      refine ⟨?_, ?_⟩
      · exact le_div_iff₀ hw0 |>.mpr (by nlinarith [hw.2])
      · exact div_le_iff₀ hw0 |>.mpr (by linarith [hqr0.le.trans hw.1])
    have hdiv_cont : ContinuousOn (fun w : ℂ => q / w) {w : ℂ | r₀ ≤ ‖w‖ ∧ ‖w‖ ≤ 1} :=
      ContinuousOn.div continuousOn_const continuousOn_id fun w hw =>
        norm_ne_zero_iff.mp (lt_of_lt_of_le hr0_pos hw.1).ne'
    refine ContinuousOn.div (hcont.comp hdiv_cont hmaps) (continuous_norm.pow 2).continuousOn ?_
    intro w hw
    exact pow_ne_zero 2 (lt_of_lt_of_le hr0_pos hw.1).ne'
  have hint1 : IntegrableOn (fun z : ℂ => h z / ‖z‖ ^ 2) (annulus ‖q‖ r₀) volume :=
    (hcomp_cont1.integrableOn_compact (isCompact_closedAnnulus ‖q‖ r₀)).mono_set
      fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hint2 : IntegrableOn (fun w : ℂ => h (q / w) / ‖w‖ ^ 2) (annulus r₀ 1) volume :=
    (hcomp_cont2.integrableOn_compact (isCompact_closedAnnulus r₀ 1)).mono_set
      fun w hw => ⟨hw.1.le, hw.2.le⟩
  rw [integral_annulus_eq_polar hq0.le hqr0.le _ hint1,
    integral_annulus_eq_polar hr0_pos.le hr01.le _ hint2]
  let K : ℝ → ℝ := fun r => ∫ θ in (-π)..π, h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hLHS : ∫ r in ‖q‖..r₀, ∫ θ in (-π)..π, r * (h (Complex.polarCoord.symm (r, θ)) /
      ‖Complex.polarCoord.symm (r, θ)‖ ^ 2) = ∫ r in ‖q‖..r₀, r⁻¹ * K r := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hqr0.le] at hr
    have hr_pos : 0 < r := lt_of_lt_of_le hq0 hr.1
    have hinner : ∀ θ : ℝ, r * (h (Complex.polarCoord.symm (r, θ)) /
        ‖Complex.polarCoord.symm (r, θ)‖ ^ 2) =
        r⁻¹ * h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      intro θ
      rw [polarCoord_symm_eq_mul_exp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos, Complex.norm_exp_ofReal_mul_I, mul_one]
      field_simp [hr_pos.ne']
    simp_rw [hinner, intervalIntegral.integral_const_mul]
    rfl
  have hq_polar : q = (‖q‖ : ℂ) * Complex.exp (((Complex.arg q : ℝ) : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I q).symm
  have hRHS : ∫ s in r₀..1, ∫ θ in (-π)..π, s * (h (q / Complex.polarCoord.symm (s, θ)) /
      ‖Complex.polarCoord.symm (s, θ)‖ ^ 2) = ∫ s in r₀..1, s⁻¹ * K (‖q‖ / s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hr01.le] at hs
    have hs_pos : 0 < s := lt_of_lt_of_le hr0_pos hs.1
    have hinner : ∀ θ : ℝ, s * (h (q / Complex.polarCoord.symm (s, θ)) /
        ‖Complex.polarCoord.symm (s, θ)‖ ^ 2) =
        s⁻¹ * h (((‖q‖ / s : ℝ) : ℂ) * Complex.exp (((Complex.arg q - θ : ℝ) : ℂ) * Complex.I)) := by
      intro θ
      rw [polarCoord_symm_eq_mul_exp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs_pos, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hquot : q / ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
          ((‖q‖ / s : ℝ) : ℂ) * Complex.exp (((Complex.arg q - θ : ℝ) : ℂ) * Complex.I) := by
        conv_lhs => rw [hq_polar]
        rw [Complex.ofReal_div, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
        have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
        have hexp_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
        field_simp [hs_ne, hexp_ne]
      rw [hquot]
      field_simp [hs_pos.ne']
    simp_rw [hinner, intervalIntegral.integral_const_mul]
    rw [theta_integral_shift (‖q‖ / s) (Complex.arg q) h]
  rw [hLHS, hRHS]
  have hK_cont : ContinuousOn K (Icc ‖q‖ r₀) :=
    continuousOn_theta_integral hq0 (hcont.mono fun z hz => ⟨hz.1, hz.2.trans hr01.le⟩)
  exact radial_inv_subst hq0 hqr0 hr01 hr0_sq hK_cont

private lemma radial_small_bound {α s : ℝ} (hα : 0 < α) :
    ∫ r in (0 : ℝ)..s, r ^ (α - 1) = s ^ α / α := by
  have h := integral_rpow (a := (0 : ℝ)) (b := s) (r := α - 1) (Or.inl (by linarith))
  rw [sub_add_cancel, Real.zero_rpow hα.ne', sub_zero] at h
  exact h

private lemma radial_large_bound {α s : ℝ} (hα : 0 < α) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∫ r in s..1, r ^ (-1 - α) ≤ s ^ (-α) / α := by
  have h := integral_rpow (a := s) (b := 1) (r := -1 - α)
    (Or.inr ⟨by linarith, by rw [uIcc_of_le hs1]; intro h0; linarith [h0.1]⟩)
  rw [show (-1 - α) + 1 = -α by ring, Real.one_rpow] at h
  rw [h]
  have h1 : (1 - s ^ (-α)) / (-α) = (s ^ (-α) - 1) / α := by field_simp [hα.ne']; ring
  rw [h1]
  exact div_le_div_of_nonneg_right (by linarith) hα.le

private lemma collar_axis_integrable {m : ℕ} (hm : 2 ≤ m) {F : ℂ × ℂ → ℂ}
    (hF : DifferentiableOn ℂ F bidisc) (hFb : ∀ zw ∈ bidisc, ‖F zw‖ ≤ 1)
    {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    IntegrableOn (fun z => density m (F (z, q / z)) / ‖z‖ ^ 2) (annulus ‖q‖ 1) volume ∧
    IntegrableOn (fun z => (density m (F (z, 0)) - density m (F (0, 0))) / ‖z‖ ^ 2) (annulus 0 1) volume ∧
    IntegrableOn (fun z => (density m (F (0, z)) - density m (F (0, 0))) / ‖z‖ ^ 2) (annulus 0 1) volume := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let α : ℝ := 2 / (m : ℝ)
  have hα0 : 0 < α := div_pos (by norm_num) hm_pos
  have hF_cont : ContinuousOn F bidisc := hF.continuousOn
  have hdens_cont : Continuous (density m) :=
    continuous_norm.rpow_const fun _ => Or.inr hα0.le
  have hcollar_cont : ContinuousOn (fun z => density m (F (z, q / z)) / ‖z‖ ^ 2)
      {z : ℂ | ‖q‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
    have hmaps : MapsTo (fun z : ℂ => (z, q / z)) {z : ℂ | ‖q‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1} bidisc := by
      intro z hz
      have hz0 : 0 < ‖z‖ := lt_of_lt_of_le hq0 hz.1
      refine ⟨by linarith [hz.2], ?_⟩
      rw [norm_div]
      calc ‖q‖ / ‖z‖ ≤ ‖z‖ / ‖z‖ := div_le_div_of_nonneg_right hz.1 hz0.le
        _ = 1 := div_self hz0.ne'
        _ < 2 := by norm_num
    have hpair_cont : ContinuousOn (fun z : ℂ => (z, q / z)) {z : ℂ | ‖q‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
      continuousOn_id.prodMk (ContinuousOn.div continuousOn_const continuousOn_id
        fun z (hz : z ∈ {z : ℂ | ‖q‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1}) =>
          norm_ne_zero_iff.mp (lt_of_lt_of_le hq0 hz.1).ne')
    refine ContinuousOn.div (hdens_cont.comp_continuousOn (hF_cont.comp hpair_cont hmaps))
      (continuous_norm.pow 2).continuousOn fun z hz => pow_ne_zero 2 (lt_of_lt_of_le hq0 hz.1).ne'
  have hint_collar : IntegrableOn (fun z => density m (F (z, q / z)) / ‖z‖ ^ 2)
      (annulus ‖q‖ 1) volume :=
    (hcollar_cont.integrableOn_compact (isCompact_closedAnnulus ‖q‖ 1)).mono_set
      fun z hz => ⟨hz.1.le, hz.2.le⟩
  have haxis1_cont : ContinuousOn (fun z => (density m (F (z, 0)) - density m (F (0, 0))) / ‖z‖ ^ 2)
      (annulus 0 1) := by
    have hmaps : MapsTo (fun z : ℂ => (z, (0 : ℂ))) (annulus 0 1) bidisc :=
      fun z hz => ⟨by linarith [hz.2], by simp⟩
    refine ContinuousOn.div
      ((hdens_cont.comp_continuousOn (hF_cont.comp (continuousOn_id.prodMk continuousOn_const) hmaps)).sub
        continuousOn_const)
      (continuous_norm.pow 2).continuousOn fun z hz => pow_ne_zero 2 hz.1.ne'
  have haxis2_cont : ContinuousOn (fun z => (density m (F (0, z)) - density m (F (0, 0))) / ‖z‖ ^ 2)
      (annulus 0 1) := by
    have hmaps : MapsTo (fun z : ℂ => ((0 : ℂ), z)) (annulus 0 1) bidisc :=
      fun z hz => ⟨by simp, by linarith [hz.2]⟩
    refine ContinuousOn.div
      ((hdens_cont.comp_continuousOn (hF_cont.comp (continuousOn_const.prodMk continuousOn_id) hmaps)).sub
        continuousOn_const)
      (continuous_norm.pow 2).continuousOn fun z hz => pow_ne_zero 2 hz.1.ne'
  have hdom_disk : IntegrableOn (fun z : ℂ => ‖z‖ ^ (α - 2)) (annulus 0 1) volume :=
    integrableOn_annulus_rpow le_rfl zero_le_one (fun _ => by linarith)
  have haxis1_bd : ∀ z ∈ annulus 0 1,
      ‖(density m (F (z, 0)) - density m (F (0, 0))) / ‖z‖ ^ 2‖ ≤ ‖z‖ ^ (α - 2) := by
    intro z hz
    have hz0 : 0 < ‖z‖ := hz.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hz0)]
    have h1 := density_sub_first_le hm hF hFb (z := z) (w := 0) (by linarith [hz.2]) (by simp)
    calc |density m (F (z, 0)) - density m (F (0, 0))| / ‖z‖ ^ 2
        ≤ ‖z‖ ^ α / ‖z‖ ^ 2 := div_le_div_of_nonneg_right h1 (sq_nonneg _)
      _ = ‖z‖ ^ (α - 2) := by rw [← Real.rpow_ofNat ‖z‖ 2, ← Real.rpow_sub hz0]
  have haxis2_bd : ∀ z ∈ annulus 0 1,
      ‖(density m (F (0, z)) - density m (F (0, 0))) / ‖z‖ ^ 2‖ ≤ ‖z‖ ^ (α - 2) := by
    intro z hz
    have hz0 : 0 < ‖z‖ := hz.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hz0)]
    have h1 := density_sub_second_le hm hF hFb (z := 0) (w := z) (by simp) (by linarith [hz.2])
    calc |density m (F (0, z)) - density m (F (0, 0))| / ‖z‖ ^ 2
        ≤ ‖z‖ ^ α / ‖z‖ ^ 2 := div_le_div_of_nonneg_right h1 (sq_nonneg _)
      _ = ‖z‖ ^ (α - 2) := by rw [← Real.rpow_ofNat ‖z‖ 2, ← Real.rpow_sub hz0]
  have hint_axis1 : IntegrableOn (fun z => (density m (F (z, 0)) - density m (F (0, 0))) / ‖z‖ ^ 2)
      (annulus 0 1) volume :=
    hdom_disk.mono' (haxis1_cont.aestronglyMeasurable (measurableSet_annulus 0 1))
      ((ae_restrict_iff' (measurableSet_annulus 0 1)).mpr (Filter.Eventually.of_forall haxis1_bd))
  have hint_axis2 : IntegrableOn (fun z => (density m (F (0, z)) - density m (F (0, 0))) / ‖z‖ ^ 2)
      (annulus 0 1) volume :=
    hdom_disk.mono' (haxis2_cont.aestronglyMeasurable (measurableSet_annulus 0 1))
      ((ae_restrict_iff' (measurableSet_annulus 0 1)).mpr (Filter.Eventually.of_forall haxis2_bd))
  exact ⟨hint_collar, hint_axis1, hint_axis2⟩

private lemma outer_pieces_bound {m : ℕ} (hm : 2 ≤ m) {F : ℂ × ℂ → ℂ}
    (hF : DifferentiableOn ℂ F bidisc) (hFb : ∀ zw ∈ bidisc, ‖F zw‖ ≤ 1)
    {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hint_outer1 : IntegrableOn
      (fun z => (density m (F (z, q / z)) - density m (F (0, 0))) / ‖z‖ ^ 2)
      (annulus (Real.sqrt ‖q‖) 1) volume)
    (hint_outer_a1 : IntegrableOn
      (fun z => (density m (F (z, 0)) - density m (F (0, 0))) / ‖z‖ ^ 2)
      (annulus (Real.sqrt ‖q‖) 1) volume)
    (hint_outer2 : IntegrableOn
      (fun w => (density m (F (q / w, w)) - density m (F (0, 0))) / ‖w‖ ^ 2)
      (annulus (Real.sqrt ‖q‖) 1) volume)
    (hint_outer_a2 : IntegrableOn
      (fun w => (density m (F (0, w)) - density m (F (0, 0))) / ‖w‖ ^ 2)
      (annulus (Real.sqrt ‖q‖) 1) volume) :
    |(∫ z in annulus (Real.sqrt ‖q‖) 1, (density m (F (z, q / z)) - density m (F (0, 0))) / ‖z‖ ^ 2) -
      (∫ z in annulus (Real.sqrt ‖q‖) 1, (density m (F (z, 0)) - density m (F (0, 0))) / ‖z‖ ^ 2)| ≤
      π * (m : ℝ) * ‖q‖ ^ (1 / (m : ℝ)) ∧
    |(∫ w in annulus (Real.sqrt ‖q‖) 1, (density m (F (q / w, w)) - density m (F (0, 0))) / ‖w‖ ^ 2) -
      (∫ w in annulus (Real.sqrt ‖q‖) 1, (density m (F (0, w)) - density m (F (0, 0))) / ‖w‖ ^ 2)| ≤
      π * (m : ℝ) * ‖q‖ ^ (1 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let α : ℝ := 2 / (m : ℝ)
  have hα0 : 0 < α := div_pos (by norm_num) hm_pos
  set r₀ : ℝ := Real.sqrt ‖q‖
  have hr0_pos : 0 < r₀ := Real.sqrt_pos.mpr hq0
  have hqr0 : ‖q‖ < r₀ := by
    have hlt : ‖q‖ ^ 2 < ‖q‖ := by nlinarith
    have hsq : Real.sqrt (‖q‖ ^ 2) < Real.sqrt ‖q‖ := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    rwa [Real.sqrt_sq hq0.le] at hsq
  have hr01 : r₀ < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hq0.le hq1
  have hq_r0_rpow : ‖q‖ ^ α * r₀ ^ (-α) = ‖q‖ ^ (1 / (m : ℝ)) := by
    dsimp [r₀, α]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]
    congr 1; ring
  have hconst_eq : 2 * π / α = π * (m : ℝ) := by
    dsimp [α]; field_simp [hm_pos.ne']
  have hdom_outer : IntegrableOn (fun z : ℂ => ‖q‖ ^ α * ‖z‖ ^ (-α - 2)) (annulus r₀ 1) volume :=
    (integrableOn_annulus_rpow hr0_pos.le hr01.le (fun h => by linarith)).const_mul _
  have houter_int_bd : ∫ z in annulus r₀ 1, ‖q‖ ^ α * ‖z‖ ^ (-α - 2) ≤
      π * (m : ℝ) * ‖q‖ ^ (1 / (m : ℝ)) := by
    rw [integral_const_mul, integral_annulus_rpow hr0_pos.le hr01.le (fun h => by linarith)]
    have hrexp : (-α - 2) + 1 = -1 - α := by ring
    rw [hrexp]
    have hrad := radial_large_bound hα0 hr0_pos hr01.le
    calc ‖q‖ ^ α * (2 * π * ∫ r in r₀..1, r ^ (-1 - α))
        ≤ ‖q‖ ^ α * (2 * π * (r₀ ^ (-α) / α)) := by gcongr
      _ = (2 * π / α) * (‖q‖ ^ α * r₀ ^ (-α)) := by ring
      _ = π * (m : ℝ) * ‖q‖ ^ (1 / (m : ℝ)) := by rw [hconst_eq, hq_r0_rpow]
  constructor
  · rw [← integral_sub hint_outer1 hint_outer_a1]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (setIntegral_mono_on (hint_outer1.sub hint_outer_a1).abs hdom_outer
      (measurableSet_annulus r₀ 1) fun z hz => ?_).trans houter_int_bd
    have hz0 : 0 < ‖z‖ := lt_trans hr0_pos hz.1
    have hqz : ‖q / z‖ < 2 := by
      rw [norm_div]
      calc ‖q‖ / ‖z‖ ≤ ‖z‖ / ‖z‖ := div_le_div_of_nonneg_right (hqr0.trans hz.1).le hz0.le
        _ = 1 := div_self hz0.ne'
        _ < 2 := by norm_num
    have hdiff_eq : (density m (F (z, q / z)) - density m (F (0, 0))) / ‖z‖ ^ 2 -
        (density m (F (z, 0)) - density m (F (0, 0))) / ‖z‖ ^ 2 =
        (density m (F (z, q / z)) - density m (F (z, 0))) / ‖z‖ ^ 2 := by ring
    dsimp only [Pi.sub_apply]
    rw [hdiff_eq, abs_div, abs_of_pos (sq_pos_of_pos hz0)]
    have hsch := density_sub_second_le hm hF hFb (z := z) (w := q / z) (by linarith [hz.2]) hqz
    rw [norm_div, Real.div_rpow hq0.le hz0.le] at hsch
    calc |density m (F (z, q / z)) - density m (F (z, 0))| / ‖z‖ ^ 2
        ≤ (‖q‖ ^ α / ‖z‖ ^ α) / ‖z‖ ^ 2 := div_le_div_of_nonneg_right hsch (sq_nonneg _)
      _ = ‖q‖ ^ α * ‖z‖ ^ (-α - 2) := by
          rw [div_div, ← Real.rpow_ofNat ‖z‖ 2, ← Real.rpow_add hz0, div_eq_mul_inv,
            ← Real.rpow_neg hz0.le]
          congr 2; ring
  · rw [← integral_sub hint_outer2 hint_outer_a2]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (setIntegral_mono_on (hint_outer2.sub hint_outer_a2).abs hdom_outer
      (measurableSet_annulus r₀ 1) fun w hw => ?_).trans houter_int_bd
    have hw0 : 0 < ‖w‖ := lt_trans hr0_pos hw.1
    have hqw : ‖q / w‖ < 2 := by
      rw [norm_div]
      calc ‖q‖ / ‖w‖ ≤ ‖w‖ / ‖w‖ := div_le_div_of_nonneg_right (hqr0.trans hw.1).le hw0.le
        _ = 1 := div_self hw0.ne'
        _ < 2 := by norm_num
    have hdiff_eq : (density m (F (q / w, w)) - density m (F (0, 0))) / ‖w‖ ^ 2 -
        (density m (F (0, w)) - density m (F (0, 0))) / ‖w‖ ^ 2 =
        (density m (F (q / w, w)) - density m (F (0, w))) / ‖w‖ ^ 2 := by ring
    dsimp only [Pi.sub_apply]
    rw [hdiff_eq, abs_div, abs_of_pos (sq_pos_of_pos hw0)]
    have hsch := density_sub_first_le hm hF hFb (z := q / w) (w := w) hqw (by linarith [hw.2])
    rw [norm_div, Real.div_rpow hq0.le hw0.le] at hsch
    calc |density m (F (q / w, w)) - density m (F (0, w))| / ‖w‖ ^ 2
        ≤ (‖q‖ ^ α / ‖w‖ ^ α) / ‖w‖ ^ 2 := div_le_div_of_nonneg_right hsch (sq_nonneg _)
      _ = ‖q‖ ^ α * ‖w‖ ^ (-α - 2) := by
          rw [div_div, ← Real.rpow_ofNat ‖w‖ 2, ← Real.rpow_add hw0, div_eq_mul_inv,
            ← Real.rpow_neg hw0.le]
          congr 2; ring

private lemma small_pieces_bound {m : ℕ} (hm : 2 ≤ m) {F : ℂ × ℂ → ℂ}
    (hF : DifferentiableOn ℂ F bidisc) (hFb : ∀ zw ∈ bidisc, ‖F zw‖ ≤ 1)
    {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hint_axis1 : IntegrableOn (fun z => (density m (F (z, 0)) - density m (F (0, 0))) / ‖z‖ ^ 2)
      (annulus 0 1) volume)
    (hint_axis2 : IntegrableOn (fun z => (density m (F (0, z)) - density m (F (0, 0))) / ‖z‖ ^ 2)
      (annulus 0 1) volume) :
    |∫ z in annulus 0 (Real.sqrt ‖q‖), (density m (F (z, 0)) - density m (F (0, 0))) / ‖z‖ ^ 2| ≤
      π * (m : ℝ) * ‖q‖ ^ (1 / (m : ℝ)) ∧
    |∫ z in annulus 0 (Real.sqrt ‖q‖), (density m (F (0, z)) - density m (F (0, 0))) / ‖z‖ ^ 2| ≤
      π * (m : ℝ) * ‖q‖ ^ (1 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let α : ℝ := 2 / (m : ℝ)
  have hα0 : 0 < α := div_pos (by norm_num) hm_pos
  set r₀ : ℝ := Real.sqrt ‖q‖
  have hr0_pos : 0 < r₀ := Real.sqrt_pos.mpr hq0
  have hr01 : r₀ < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hq0.le hq1
  have hr0_rpow : r₀ ^ α = ‖q‖ ^ (1 / (m : ℝ)) := by
    dsimp [r₀, α]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq0.le]
    congr 1; ring
  have hconst_eq : 2 * π / α = π * (m : ℝ) := by
    dsimp [α]; field_simp [hm_pos.ne']
  have hsmall_int_bd : ∫ z in annulus 0 r₀, ‖z‖ ^ (α - 2) =
      π * (m : ℝ) * ‖q‖ ^ (1 / (m : ℝ)) := by
    rw [integral_annulus_rpow le_rfl hr0_pos.le (fun _ => by linarith)]
    have hrexp : (α - 2) + 1 = α - 1 := by ring
    rw [hrexp, radial_small_bound hα0]
    calc 2 * π * (r₀ ^ α / α) = (2 * π / α) * r₀ ^ α := by ring
      _ = π * (m : ℝ) * ‖q‖ ^ (1 / (m : ℝ)) := by rw [hconst_eq, hr0_rpow]
  have hsub_0r0 : annulus 0 r₀ ⊆ annulus 0 1 := fun z hz => ⟨hz.1, hz.2.trans hr01⟩
  constructor
  · rw [← hsmall_int_bd]
    refine (abs_integral_le_integral_abs).trans ?_
    refine setIntegral_mono_on (hint_axis1.mono_set hsub_0r0).abs
      (integrableOn_annulus_rpow le_rfl hr0_pos.le (fun _ => by linarith))
      (measurableSet_annulus 0 r₀) fun z hz => ?_
    have hz0 : 0 < ‖z‖ := hz.1
    rw [abs_div, abs_of_pos (sq_pos_of_pos hz0)]
    have h1 := density_sub_first_le hm hF hFb (z := z) (w := 0) (by linarith [hz.2.trans hr01]) (by simp)
    calc |density m (F (z, 0)) - density m (F (0, 0))| / ‖z‖ ^ 2
        ≤ ‖z‖ ^ α / ‖z‖ ^ 2 := div_le_div_of_nonneg_right h1 (sq_nonneg _)
      _ = ‖z‖ ^ (α - 2) := by rw [← Real.rpow_ofNat ‖z‖ 2, ← Real.rpow_sub hz0]
  · rw [← hsmall_int_bd]
    refine (abs_integral_le_integral_abs).trans ?_
    refine setIntegral_mono_on (hint_axis2.mono_set hsub_0r0).abs
      (integrableOn_annulus_rpow le_rfl hr0_pos.le (fun _ => by linarith))
      (measurableSet_annulus 0 r₀) fun z hz => ?_
    have hz0 : 0 < ‖z‖ := hz.1
    rw [abs_div, abs_of_pos (sq_pos_of_pos hz0)]
    have h1 := density_sub_second_le hm hF hFb (z := 0) (w := z) (by simp) (by linarith [hz.2.trans hr01])
    calc |density m (F (0, z)) - density m (F (0, 0))| / ‖z‖ ^ 2
        ≤ ‖z‖ ^ α / ‖z‖ ^ 2 := div_le_div_of_nonneg_right h1 (sq_nonneg _)
      _ = ‖z‖ ^ (α - 2) := by rw [← Real.rpow_ofNat ‖z‖ 2, ← Real.rpow_sub hz0]

private lemma main_core :
    ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, 0 < C ∧
      ∀ (F : ℂ × ℂ → ℂ), DifferentiableOn ℂ F bidisc →
        (∀ zw ∈ bidisc, ‖F zw‖ ≤ 1) →
        ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ ≤ 1 / 4 →
          IntegrableOn (fun z => density m (F (z, q / z)) / ‖z‖ ^ 2) (annulus ‖q‖ 1) volume ∧
          IntegrableOn (fun z => (density m (F (z, 0)) - density m (F (0, 0))) / ‖z‖ ^ 2) (annulus 0 1) volume ∧
          IntegrableOn (fun z => (density m (F (0, z)) - density m (F (0, 0))) / ‖z‖ ^ 2) (annulus 0 1) volume ∧
          |(∫ z in annulus ‖q‖ 1, density m (F (z, q / z)) / ‖z‖ ^ 2) -
            2 * π * density m (F (0, 0)) * Real.log (‖q‖⁻¹) -
            (∫ z in annulus 0 1, (density m (F (z, 0)) - density m (F (0, 0))) / ‖z‖ ^ 2) -
            (∫ z in annulus 0 1, (density m (F (0, z)) - density m (F (0, 0))) / ‖z‖ ^ 2)| ≤
            C * Real.rpow ‖q‖ (1 / (m : ℝ)) := by
  intro m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let α : ℝ := 2 / (m : ℝ)
  have hα0 : 0 < α := div_pos (by norm_num) hm_pos
  refine ⟨4 * π * (m : ℝ), by positivity, ?_⟩
  intro F hF hFb q hq0 hq14
  have hq1 : ‖q‖ < 1 := by linarith
  set r₀ : ℝ := Real.sqrt ‖q‖
  have hr0_pos : 0 < r₀ := Real.sqrt_pos.mpr hq0
  have hqr0 : ‖q‖ < r₀ := by
    have hlt : ‖q‖ ^ 2 < ‖q‖ := by nlinarith
    have hsq : Real.sqrt (‖q‖ ^ 2) < Real.sqrt ‖q‖ := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    rwa [Real.sqrt_sq hq0.le] at hsq
  have hr01 : r₀ < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hq0.le hq1
  obtain ⟨hint_collar, hint_axis1, hint_axis2⟩ := collar_axis_integrable hm hF hFb hq0 hq1
  refine ⟨hint_collar, hint_axis1, hint_axis2, ?_⟩
  have hF_cont : ContinuousOn F bidisc := hF.continuousOn
  have hdens_cont : Continuous (density m) :=
    continuous_norm.rpow_const fun _ => Or.inr hα0.le
  have hint_const : IntegrableOn (fun z : ℂ => density m (F (0, 0)) / ‖z‖ ^ 2)
      (annulus ‖q‖ 1) volume := by
    have h1 : IntegrableOn (fun z : ℂ => ‖z‖ ^ (-2 : ℝ)) (annulus ‖q‖ 1) volume :=
      integrableOn_annulus_rpow hq0.le hq1.le (fun h => by linarith)
    have h2 : IntegrableOn (fun z : ℂ => density m (F (0, 0)) * ‖z‖ ^ (-2 : ℝ))
        (annulus ‖q‖ 1) volume := h1.const_mul _
    refine h2.congr_fun (fun z hz => ?_) (measurableSet_annulus ‖q‖ 1)
    have hz0 : 0 < ‖z‖ := lt_trans hq0 hz.1
    dsimp only
    rw [Real.rpow_neg hz0.le, Real.rpow_ofNat, div_eq_mul_inv]
  have hlog_eq : ∫ z in annulus ‖q‖ 1, density m (F (0, 0)) / ‖z‖ ^ 2 =
      2 * π * density m (F (0, 0)) * Real.log (‖q‖⁻¹) := by
    have heq : ∀ z : ℂ, density m (F (0, 0)) / ‖z‖ ^ 2 =
        density m (F (0, 0)) * ((1 : ℝ) / ‖z‖ ^ 2) := fun z => by ring
    simp_rw [heq, integral_const_mul, integral_annulus_inv_sq hq0 hq1.le]
    ring
  have hint_centered : IntegrableOn
      (fun z => (density m (F (z, q / z)) - density m (F (0, 0))) / ‖z‖ ^ 2)
      (annulus ‖q‖ 1) volume := by
    have hsub := hint_collar.sub hint_const
    refine hsub.congr_fun (fun z _ => ?_) (measurableSet_annulus ‖q‖ 1)
    dsimp only [Pi.sub_apply]
    ring
  have hsub_log : (∫ z in annulus ‖q‖ 1, density m (F (z, q / z)) / ‖z‖ ^ 2) -
      2 * π * density m (F (0, 0)) * Real.log (‖q‖⁻¹) =
      ∫ z in annulus ‖q‖ 1, (density m (F (z, q / z)) - density m (F (0, 0))) / ‖z‖ ^ 2 := by
    rw [← hlog_eq, ← integral_sub hint_collar hint_const]
    refine setIntegral_congr_fun (measurableSet_annulus ‖q‖ 1) fun z _ => by ring
  have hsplit_collar := setIntegral_annulus_split hqr0 hr01 hint_centered
  have hsplit_axis1 := setIntegral_annulus_split hr0_pos hr01 hint_axis1
  have hsplit_axis2 := setIntegral_annulus_split hr0_pos hr01 hint_axis2
  have hinv_cont : ContinuousOn (fun z : ℂ => density m (F (z, q / z)) - density m (F (0, 0)))
      {z : ℂ | ‖q‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
    have hmaps : MapsTo (fun z : ℂ => (z, q / z)) {z : ℂ | ‖q‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1} bidisc := by
      intro z hz
      have hz0 : 0 < ‖z‖ := lt_of_lt_of_le hq0 hz.1
      refine ⟨by linarith [hz.2], ?_⟩
      rw [norm_div]
      calc ‖q‖ / ‖z‖ ≤ ‖z‖ / ‖z‖ := div_le_div_of_nonneg_right hz.1 hz0.le
        _ = 1 := div_self hz0.ne'
        _ < 2 := by norm_num
    have hpair_cont : ContinuousOn (fun z : ℂ => (z, q / z)) {z : ℂ | ‖q‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
      continuousOn_id.prodMk (ContinuousOn.div continuousOn_const continuousOn_id
        fun z (hz : z ∈ {z : ℂ | ‖q‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1}) =>
          norm_ne_zero_iff.mp (lt_of_lt_of_le hq0 hz.1).ne')
    exact (hdens_cont.comp_continuousOn (hF_cont.comp hpair_cont hmaps)).sub continuousOn_const
  have hinv := integral_annulus_inv_change hq0 hq1 hinv_cont
  have hinv_eq : ∫ w in annulus r₀ 1,
      (density m (F (q / w, q / (q / w))) - density m (F (0, 0))) / ‖w‖ ^ 2 =
      ∫ w in annulus r₀ 1, (density m (F (q / w, w)) - density m (F (0, 0))) / ‖w‖ ^ 2 := by
    refine setIntegral_congr_fun (measurableSet_annulus r₀ 1) fun w _ => ?_
    rw [div_div_cancel₀ (norm_ne_zero_iff.mp hq0.ne')]
  have hinv' : ∫ z in annulus ‖q‖ r₀,
      (density m (F (z, q / z)) - density m (F (0, 0))) / ‖z‖ ^ 2 =
      ∫ w in annulus r₀ 1, (density m (F (q / w, w)) - density m (F (0, 0))) / ‖w‖ ^ 2 :=
    hinv.trans hinv_eq
  have hint_outer1 : IntegrableOn
      (fun z => (density m (F (z, q / z)) - density m (F (0, 0))) / ‖z‖ ^ 2)
      (annulus r₀ 1) volume :=
    hint_centered.mono_set fun z hz => ⟨hqr0.trans hz.1, hz.2⟩
  have hint_outer_a1 : IntegrableOn
      (fun z => (density m (F (z, 0)) - density m (F (0, 0))) / ‖z‖ ^ 2)
      (annulus r₀ 1) volume :=
    hint_axis1.mono_set fun z hz => ⟨hr0_pos.trans hz.1, hz.2⟩
  have hint_outer2 : IntegrableOn
      (fun w => (density m (F (q / w, w)) - density m (F (0, 0))) / ‖w‖ ^ 2)
      (annulus r₀ 1) volume := by
    have hcont2 : ContinuousOn (fun w => (density m (F (q / w, w)) - density m (F (0, 0))) / ‖w‖ ^ 2)
        {w : ℂ | r₀ ≤ ‖w‖ ∧ ‖w‖ ≤ 1} := by
      have hmaps : MapsTo (fun w : ℂ => (q / w, w)) {w : ℂ | r₀ ≤ ‖w‖ ∧ ‖w‖ ≤ 1} bidisc := by
        intro w hw
        have hw0 : 0 < ‖w‖ := lt_of_lt_of_le hr0_pos hw.1
        refine ⟨?_, by linarith [hw.2]⟩
        rw [norm_div]
        calc ‖q‖ / ‖w‖ ≤ ‖w‖ / ‖w‖ := div_le_div_of_nonneg_right (hqr0.le.trans hw.1) hw0.le
          _ = 1 := div_self hw0.ne'
          _ < 2 := by norm_num
      have hpair_cont : ContinuousOn (fun w : ℂ => (q / w, w)) {w : ℂ | r₀ ≤ ‖w‖ ∧ ‖w‖ ≤ 1} :=
        (ContinuousOn.div continuousOn_const continuousOn_id
          fun w (hw : w ∈ {w : ℂ | r₀ ≤ ‖w‖ ∧ ‖w‖ ≤ 1}) =>
            norm_ne_zero_iff.mp (lt_of_lt_of_le hr0_pos hw.1).ne').prodMk continuousOn_id
      refine ContinuousOn.div
        ((hdens_cont.comp_continuousOn (hF_cont.comp hpair_cont hmaps)).sub continuousOn_const)
        (continuous_norm.pow 2).continuousOn fun w hw => pow_ne_zero 2 (lt_of_lt_of_le hr0_pos hw.1).ne'
    exact (hcont2.integrableOn_compact (isCompact_closedAnnulus r₀ 1)).mono_set
      fun w hw => ⟨hw.1.le, hw.2.le⟩
  have hint_outer_a2 : IntegrableOn
      (fun w => (density m (F (0, w)) - density m (F (0, 0))) / ‖w‖ ^ 2)
      (annulus r₀ 1) volume :=
    hint_axis2.mono_set fun w hw => ⟨hr0_pos.trans hw.1, hw.2⟩
  obtain ⟨hpiece1, hpiece2⟩ := outer_pieces_bound hm hF hFb hq0 hq1
    hint_outer1 hint_outer_a1 hint_outer2 hint_outer_a2
  obtain ⟨hpiece3, hpiece4⟩ := small_pieces_bound hm hF hFb hq0 hq1 hint_axis1 hint_axis2
  have h4bound : ∀ a b c d B : ℝ, |a| ≤ B → |b| ≤ B → |c| ≤ B → |d| ≤ B →
      |a + b - c - d| ≤ 4 * B := fun a b c d B ha hb hc hd => by
    have h1 : |a + b - c - d| ≤ |a + b - c| + |d| := abs_sub _ _
    have h2 : |a + b - c| ≤ |a + b| + |c| := abs_sub _ _
    have h3 : |a + b| ≤ |a| + |b| := abs_add_le _ _
    linarith
  have halg : (∫ z in annulus ‖q‖ 1, density m (F (z, q / z)) / ‖z‖ ^ 2) -
      2 * π * density m (F (0, 0)) * Real.log (‖q‖⁻¹) -
      (∫ z in annulus 0 1, (density m (F (z, 0)) - density m (F (0, 0))) / ‖z‖ ^ 2) -
      (∫ z in annulus 0 1, (density m (F (0, z)) - density m (F (0, 0))) / ‖z‖ ^ 2) =
      ((∫ z in annulus r₀ 1, (density m (F (z, q / z)) - density m (F (0, 0))) / ‖z‖ ^ 2) -
        (∫ z in annulus r₀ 1, (density m (F (z, 0)) - density m (F (0, 0))) / ‖z‖ ^ 2)) +
      ((∫ w in annulus r₀ 1, (density m (F (q / w, w)) - density m (F (0, 0))) / ‖w‖ ^ 2) -
        (∫ w in annulus r₀ 1, (density m (F (0, w)) - density m (F (0, 0))) / ‖w‖ ^ 2)) -
      (∫ z in annulus 0 r₀, (density m (F (z, 0)) - density m (F (0, 0))) / ‖z‖ ^ 2) -
      (∫ z in annulus 0 r₀, (density m (F (0, z)) - density m (F (0, 0))) / ‖z‖ ^ 2) := by
    rw [hsub_log, hsplit_collar, hinv', hsplit_axis1, hsplit_axis2]
    ring
  rw [halg]
  have hfin := h4bound _ _ _ _ (π * (m : ℝ) * Real.rpow ‖q‖ (1 / (m : ℝ))) hpiece1 hpiece2 hpiece3 hpiece4
  calc _ ≤ 4 * (π * (m : ℝ) * Real.rpow ‖q‖ (1 / (m : ℝ))) := hfin
    _ = 4 * π * (m : ℝ) * Real.rpow ‖q‖ (1 / (m : ℝ)) := by ring

end AlpogeParshinNodeMassFinitePartAux

theorem Conjectures.JoshiAbc.AlpogeParshinNodeMassFinitePart : (by
  let bidisc : Set (ℂ × ℂ) := {zw | ‖zw.1‖ < 2 ∧ ‖zw.2‖ < 2}
  let collar := fun (q : ℂ) => ({z : ℂ | ‖q‖ < ‖z‖ ∧ ‖z‖ < 1} : Set ℂ)
  let disk : Set ℂ := {z | 0 < ‖z‖ ∧ ‖z‖ < 1}
  let area := (MeasureTheory.volume : MeasureTheory.Measure ℂ)
  let density := fun (m : ℕ) (u : ℂ) => Real.rpow ‖u‖ (2 / (m : ℝ))
  let collarDensity := fun (m : ℕ) (F : ℂ × ℂ → ℂ) (q z : ℂ) =>
    density m (F (z, q / z)) / ‖z‖ ^ 2
  let axisDensity := fun (m : ℕ) (F : ℂ × ℂ → ℂ) (second : Bool) (z : ℂ) =>
    (density m (F (if second then (0, z) else (z, 0))) - density m (F (0, 0))) / ‖z‖ ^ 2
  exact ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, 0 < C ∧
    ∀ (F : ℂ × ℂ → ℂ), DifferentiableOn ℂ F bidisc →
      (∀ zw ∈ bidisc, ‖F zw‖ ≤ 1) →
      ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ ≤ 1 / 4 →
        MeasureTheory.IntegrableOn (collarDensity m F q) (collar q) area ∧
        MeasureTheory.IntegrableOn (axisDensity m F false) disk area ∧
        MeasureTheory.IntegrableOn (axisDensity m F true) disk area ∧
        |MeasureTheory.integral (area.restrict (collar q)) (collarDensity m F q) -
          2 * Real.pi * density m (F (0, 0)) * Real.log (‖q‖⁻¹) -
          MeasureTheory.integral (area.restrict disk) (axisDensity m F false) -
          MeasureTheory.integral (area.restrict disk) (axisDensity m F true)| ≤
          C * Real.rpow ‖q‖ (1 / (m : ℝ))) := by
  exact AlpogeParshinNodeMassFinitePartAux.main_core
