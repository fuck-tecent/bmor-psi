import Mathlib

theorem Conjectures.Goldbach.LiuSmoothAbump : (by
  classical
  exact
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    ∃ W, Small W ∧ 0 < ‖D W 1‖) := by
  intro Good Small D J
  let f : ContDiffBump (1/2 : ℝ) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
  let W : ℝ → ℂ := fun x => (f x : ℂ)
  have hs : tsupport W ⊆ tsupport f :=
    tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero f
  have hi : tsupport W ⊆ Set.Ioo (0:ℝ) 1 := by
    intro x hx
    have hx' := hs hx
    rw [f.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hx'
    change -(1/4 : ℝ) ≤ x - 1/2 ∧ x - 1/2 ≤ 1/4 at hx'
    constructor <;> linarith
  have hc : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W := Complex.ofRealCLM.contDiff.comp f.contDiff
  have hk : HasCompactSupport W :=
    IsCompact.of_isClosed_subset f.hasCompactSupport (isClosed_tsupport W) hs
  refine ⟨W, ⟨⟨hc, hk, fun x hx => (hi hx).1⟩, hi⟩, ?_⟩
  have hp : 0 < ∫ x in (0:ℝ)..1, f x * f (1-x) := by
    refine intervalIntegral.integral_pos zero_lt_one
      (f.continuous.mul (f.continuous.comp (continuous_const.sub continuous_id))).continuousOn
      (fun _ _ => mul_nonneg f.nonneg f.nonneg) ⟨1/2, by norm_num, ?_⟩
    have hf := f.pos_of_mem_ball (Metric.mem_ball_self f.rOut_pos)
    rw [show (1:ℝ) - 1/2 = 1/2 by norm_num]
    exact mul_pos hf hf
  unfold D W
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  exact hp
