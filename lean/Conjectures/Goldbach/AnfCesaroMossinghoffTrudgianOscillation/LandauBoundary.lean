import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.LandauTaylor

/-!
A Mellin integral of a nonnegative function cannot have an analytic continuation
across its real abscissa of absolute convergence. We use the classical argument
of Landau, applying the Taylor expansion on a disk centered just to its right.
-/

noncomputable section

open Filter Set
open scoped Topology
namespace CesOsc.Landau

/-- Identify two analytic germs along a connected real ray. -/
private theorem germ_real {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {a : ℝ}
    (hg : ∀ z : ℂ, a < z.re → good01 f z)
    {F : ℂ → ℂ} (hF : ∀ x : ℝ, a < x → AnalyticAt ℂ F (x : ℂ))
    (heq : ∀ z : ℂ, 1 < z.re → F z = mell01 f z)
    {x : ℝ} (hx : a < x) : F =ᶠ[𝓝 (x : ℂ)] mell01 f := by
  have hnear' : ∀ᶠ w : ℂ in 𝓝 (x : ℂ), a < w.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hx
  have hnear := hnear'.and (hF x hx).eventually_analyticAt
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hnear
  let ray := Complex.ofReal '' Ioi a
  let S := ray ∪ Metric.ball (x : ℂ) r
  have hpre : IsPreconnected S :=
    IsPreconnected.union (x : ℂ) (show (x : ℂ) ∈ ray from ⟨x,hx,rfl⟩)
      (Metric.mem_ball_self hr) (isPreconnected_Ioi.image _ Complex.continuous_ofReal.continuousOn)
      (convex_ball _ _).isPreconnected
  have hpair : ∀ w ∈ S, a < w.re ∧ AnalyticAt ℂ F w := by
    rintro w (⟨v,hv,rfl⟩ | hw)
    · exact ⟨hv,hF v hv⟩
    · exact hr' hw
  have hF' : AnalyticOnNhd ℂ F S := fun w hw ↦ (hpair w hw).2
  have hM : AnalyticOnNhd ℂ (mell01 f) S :=
    fun w hw ↦ analyticAt_mell01 hf hg (hpair w hw).1
  obtain ⟨b,hb⟩ := exists_gt (max a 1)
  have hbase : (b : ℂ) ∈ S := Or.inl ⟨b, (max_lt_iff.mp hb).1, rfl⟩
  have hstart : F =ᶠ[𝓝 (b : ℂ)] mell01 f := by
    have hb' : 1 < (b : ℂ).re := (max_lt_iff.mp hb).2
    have hnb : ∀ᶠ w : ℂ in 𝓝 (b : ℂ), 1 < w.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hb'
    filter_upwards [hnb] with w hw using heq w hw
  have hvalid : EqOn F (mell01 f) S :=
    hF'.eqOn_of_preconnected_of_eventuallyEq hM hpre hbase hstart
  filter_upwards [Metric.ball_mem_nhds (x : ℂ) hr] with w hw using hvalid (Or.inr hw)

/-- Landau's theorem for a nonnegative Mellin integrand supported in `(0,1]`. -/
theorem good_nonneg {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (hp : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ f t) {F : ℂ → ℂ}
    (hF : ∀ x : ℝ, 1 / 2 < x → AnalyticAt ℂ F (x : ℂ))
    (hg : ∀ z : ℂ, 1 < z.re → good01 f z)
    (heq : ∀ z : ℂ, 1 < z.re → F z = mell01 f z)
    {z : ℂ} (hz : 1 / 2 < z.re) : good01 f z := by
  by_contra hbad
  let S := {a : ℝ | ∀ w : ℂ, a < w.re → good01 f w}
  have hne : S.Nonempty := ⟨1,hg⟩
  have hl : z.re ∈ lowerBounds S := fun _ ha ↦ le_of_not_gt fun h ↦ hbad (ha z h)
  let a := sInf S
  have ha : 1 / 2 < a := hz.trans_le (le_csInf hne hl)
  have hga : ∀ w : ℂ, a < w.re → good01 f w := by
    intro w hw
    obtain ⟨b,hb,hbw⟩ := exists_lt_of_csInf_lt hne hw
    exact hb w hbw
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (hF a ha).eventually_analyticAt
  let x := a + r / 4
  let y := a - r / 4
  have hx : a < x := by unfold x; linarith
  have hy : y < a := by unfold y; linarith
  have hcx : dist (x : ℂ) (a : ℂ) = r / 4 := by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hx)]
    unfold x
    ring
  have hd : DifferentiableOn ℂ F (Metric.ball (x : ℂ) (3 * r / 4)) := by
    intro w hw
    have hw' : w ∈ Metric.ball (a : ℂ) r := by
      rw [Metric.mem_ball] at hw ⊢
      linarith [dist_triangle w (x : ℂ) (a : ℂ)]
    exact (show AnalyticAt ℂ F w from hr' hw').differentiableAt.differentiableWithinAt
  have hball : (y : ℂ) ∈ Metric.ball (x : ℂ) (3 * r / 4) := by
    rw [mem_ball_iff_norm', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr (hy.trans hx))]
    unfold x y
    linarith
  have hx' := germ_real hf hga (fun v hv ↦ hF v (ha.trans hv)) heq hx
  have hgy := good_left_of_analytic hf hp hga hx (hy.trans hx).le hx' hd hball
  have hys : y ∈ S := fun _ hw ↦ good_mono hf hgy (le_of_lt hw)
  exact hy.not_ge (csInf_le (show BddBelow S from ⟨z.re,hl⟩) hys)

end CesOsc.Landau
