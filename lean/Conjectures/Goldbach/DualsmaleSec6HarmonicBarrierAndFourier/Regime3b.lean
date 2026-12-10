import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Regime3a

noncomputable section
namespace DualSmale.Sec6

open DualSmale DualSmale.Proofs Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical Polynomial

set_option maxHeartbeats 1200000 in
/-- Local inverse chart `ζ` solving `F_poly.eval (μ₁ * ζ w) = exp(-w)` on `{-1 ≤ Re w ≤ 3, |Im w| ≤ 1100}`
    via a quantitative `(1/2)`-contraction around `A_d * w`. -/
lemma r3_local_chart_contraction
    {d : ℕ} (hd2 : 2 ≤ d) (c : Fin (d - 1) → ℂ) {A_d μ₁ Z : ℂ}
    (hA : ‖A_d‖ = 1) (hμ₁_ne : μ₁ ≠ 0)
    (F_poly : ℂ[X])
    (hF_eval : ∀ z : ℂ, F_poly.eval (μ₁ * z) = 1 - Z * μ₁ * normalizedEval d c z)
    (hlam_close : ‖Z * μ₁ * A_d - 1‖ ≤ 4 * Real.exp (-100))
    (happrox : ∀ z : ℂ, ‖z‖ ≤ 4 * (4 * Real.exp (8 * (10 : ℝ) ^ 16)) →
      ‖normalizedEval d c z - A_d * (1 - Complex.exp (-z / A_d))‖ ≤
        (10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * (4 * Real.exp (8 * (10 : ℝ) ^ 16)))) :
    let W_big : Set ℂ := {w : ℂ | -1 ≤ w.re ∧ w.re ≤ 3 ∧ |w.im| ≤ 1100}
    ∃ ζ : ℂ → ℂ,
      ContinuousOn ζ W_big ∧
      InjOn ζ W_big ∧
      (∀ w ∈ W_big,
        ‖ζ w - A_d * w‖ ≤ Real.exp (-80) ∧
        F_poly.eval (μ₁ * ζ w) = Complex.exp (-w) ∧
        F_poly.derivative.eval (μ₁ * ζ w) ≠ 0) ∧
      (∀ w ∈ W_big, ∀ z : ℂ, ‖z - A_d * w‖ ≤ 1 / 10 →
        F_poly.eval (μ₁ * z) = Complex.exp (-w) → z = ζ w) := by
  intro W_big
  have hA_ne : A_d ≠ 0 := norm_pos_iff.mp (by rw [hA]; norm_num)
  set S' : ℝ := 4 * Real.exp (8 * (10 : ℝ) ^ 16)
  have hS'_ge : (10000 : ℝ) ≤ S' := by
    dsimp [S']
    have h1 := Real.add_one_le_exp (8 * (10 : ℝ) ^ 16)
    linarith
  set lam : ℂ := Z * μ₁ * A_d
  have hlam_norm : ‖lam‖ ≤ 2 := by
    have htri := norm_sub_norm_le lam 1
    rw [norm_one] at htri
    have he : Real.exp (-100) ≤ 1 / 10 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (100 : ℝ)]
    linarith only [htri, hlam_close, he]
  let g : ℂ → ℂ := fun z => F_poly.eval (μ₁ * z)
  let E : ℂ → ℂ := fun z => g z - Complex.exp (-z / A_d)
  have hg_diff : Differentiable ℂ g := fun z =>
    (F_poly.differentiableAt).comp z (differentiableAt_id.const_mul μ₁)
  have hE_diff : Differentiable ℂ E :=
    hg_diff.sub (Complex.differentiable_exp.comp (differentiable_id.neg.div_const A_d))
  -- For `‖z‖ ≤ 2000` and `-2 ≤ (z / A_d).re`: `‖E z‖ ≤ 40 * exp(-100)`.
  -- Even simpler: on `‖z‖ ≤ 1500` with `‖z - A_d * w‖ ≤ 1/2` and `w ∈ W_big`, `(z / A_d).re ≥ -2`, so `‖exp(-z/A_d)‖ ≤ exp 2 ≤ 8`!
  have hE_bound_pt : ∀ z : ℂ, ‖z‖ ≤ 2000 → -(3 : ℝ) ≤ (z / A_d).re →
      ‖E z‖ ≤ 100 * Real.exp (-100) := by
    intro z hz hre
    have hz_4S : ‖z‖ ≤ 4 * S' := by linarith only [hz, hS'_ge]
    have hP := happrox z hz_4S
    have hrew : E z = -(lam - 1) * (1 - Complex.exp (-z / A_d)) -
        Z * μ₁ * (normalizedEval d c z - A_d * (1 - Complex.exp (-z / A_d))) := by
      dsimp [E, g, lam]; rw [hF_eval z]; ring
    rw [hrew]
    have hexp_le : ‖Complex.exp (-z / A_d)‖ ≤ 21 := by
      have hre_neg : (-z / A_d).re = -(z / A_d).re := by rw [neg_div, Complex.neg_re]
      rw [Complex.norm_exp, hre_neg]
      have h3 : -(z / A_d).re ≤ 3 := by linarith only [hre]
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have he3 : Real.exp 3 ≤ 27 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        calc (Real.exp 1) ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le he1 3
          _ = 27 := by norm_num
      have he3' : Real.exp 3 ≤ 21 := by
        have h272 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        calc (Real.exp 1) ^ 3 ≤ (2.72 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le h272 3
          _ ≤ 21 := by norm_num
      exact (Real.exp_le_exp.mpr h3).trans he3'
    have h1me : ‖(1 : ℂ) - Complex.exp (-z / A_d)‖ ≤ 22 := by
      calc ‖(1 : ℂ) - Complex.exp (-z / A_d)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-z / A_d)‖ := norm_sub_le _ _
        _ ≤ 1 + 21 := by rw [norm_one]; linarith only [hexp_le]
        _ = 22 := by norm_num
    have hZμ : ‖Z * μ₁‖ ≤ 2 := by
      have : ‖Z * μ₁‖ = ‖lam‖ := by
        dsimp [lam]; rw [norm_mul (Z * μ₁) A_d, hA, mul_one]
      linarith only [this, hlam_norm]
    have hterm1 : ‖-(lam - 1) * (1 - Complex.exp (-z / A_d))‖ ≤ 88 * Real.exp (-100) := by
      rw [norm_mul, norm_neg]
      have := mul_le_mul hlam_close h1me (norm_nonneg _) (by positivity)
      linarith only [this]
    have hterm2 : ‖Z * μ₁ * (normalizedEval d c z - A_d * (1 - Complex.exp (-z / A_d)))‖ ≤ Real.exp (-100) := by
      rw [norm_mul]
      have h4S : Real.exp (-4 * S') ≤ Real.exp (-100) := Real.exp_le_exp.mpr (by linarith only [hS'_ge])
      have h1 := mul_le_mul hZμ hP (norm_nonneg _) (by norm_num)
      have hc : (2 : ℝ) * (10 : ℝ)⁻¹ ^ 6 ≤ 1 := by norm_num
      calc ‖Z * μ₁‖ * ‖normalizedEval d c z - A_d * (1 - Complex.exp (-z / A_d))‖
          ≤ 2 * ((10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * S')) := h1
        _ = (2 * (10 : ℝ)⁻¹ ^ 6) * Real.exp (-4 * S') := by ring
        _ ≤ 1 * Real.exp (-100) := mul_le_mul hc h4S (Real.exp_pos _).le (by norm_num)
        _ = Real.exp (-100) := one_mul _
    calc ‖-(lam - 1) * (1 - Complex.exp (-z / A_d)) -
            Z * μ₁ * (normalizedEval d c z - A_d * (1 - Complex.exp (-z / A_d)))‖
        ≤ 88 * Real.exp (-100) + Real.exp (-100) := (norm_sub_le _ _).trans (add_le_add hterm1 hterm2)
      _ ≤ 100 * Real.exp (-100) := by linarith [Real.exp_pos (-100 : ℝ)]
  -- Derivative bound for `E` on `ball (A_d * w) (1/2)` (using Cauchy bound on radius `1/2`!):
  have hE'_bound : ∀ w ∈ W_big, ∀ u ∈ Metric.closedBall (0 : ℂ) (1 / 10),
      ‖deriv E (A_d * (w + u))‖ ≤ 200 * Real.exp (-100) := by
    intro w hw u hu
    have hu_le : ‖u‖ ≤ 1 / 10 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hw_norm : ‖w‖ ≤ 1103 := by
      have hre_abs : |w.re| ≤ 3 := abs_le.mpr ⟨by linarith only [hw.1], hw.2.1⟩
      have h1 : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      linarith only [h1, hre_abs, hw.2.2]
    have hdiff : DiffContOnCl ℂ E (Metric.ball (A_d * (w + u)) (1 / 2)) := hE_diff.differentiableOn.diffContOnCl
    have hsphere : ∀ z ∈ Metric.sphere (A_d * (w + u)) (1 / 2), ‖E z‖ ≤ 100 * Real.exp (-100) := by
      intro z hz
      have hdist : ‖z - A_d * (w + u)‖ = 1 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      have hz_norm : ‖z‖ ≤ 2000 := by
        have h1 : ‖A_d * (w + u)‖ ≤ 1104 := by
          rw [norm_mul, hA, one_mul]
          exact (norm_add_le w u).trans (by linarith only [hw_norm, hu_le])
        calc ‖z‖ = ‖(z - A_d * (w + u)) + A_d * (w + u)‖ := by ring_nf
          _ ≤ ‖z - A_d * (w + u)‖ + ‖A_d * (w + u)‖ := norm_add_le _ _
          _ ≤ 2000 := by linarith only [hdist, h1]
      have hz_re : -(3 : ℝ) ≤ (z / A_d).re := by
        have hdiff_div : ‖z / A_d - (w + u)‖ = 1 / 2 := by
          have : z / A_d - (w + u) = (z - A_d * (w + u)) / A_d := by field_simp [hA_ne]
          rw [this, norm_div, hA, div_one, hdist]
        have hre1 : (z / A_d).re - (w + u).re ≥ -(1 / 2) := by
          have := Complex.re_le_norm ((w + u) - z / A_d)
          rw [norm_sub_rev, hdiff_div, Complex.sub_re] at this; linarith only [this]
        have hu_re : -1 / 10 ≤ u.re := by
          have := Complex.re_le_norm (-u); rw [Complex.neg_re, norm_neg] at this; linarith only [this, hu_le]
        rw [Complex.add_re] at hre1; linarith only [hre1, hu_re, hw.1]
      exact hE_bound_pt z hz_norm hz_re
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 2) hdiff hsphere
    have hrew : (1 / 2 : ℝ)⁻¹ * (100 * Real.exp (-100)) = 200 * Real.exp (-100) := by ring
    linarith only [hc, hrew]
  -- Define contraction `T w u := u + Complex.exp w * (g (A_d * (w + u)) - Complex.exp (-w))` on `closedBall 0 (1/10)`:
  let T : ℂ → ℂ → ℂ := fun w u => u + Complex.exp w * (g (A_d * (w + u)) - Complex.exp (-w))
  have hT_deriv : ∀ w u : ℂ, HasDerivAt (T w) ((1 - Complex.exp (-u)) + Complex.exp w * A_d * deriv E (A_d * (w + u))) u := by
    intro w u
    have h1 : HasDerivAt (fun v : ℂ => A_d * (w + v)) A_d u := by
      have := ((hasDerivAt_id u).const_add w).const_mul A_d
      simpa [mul_one] using this
    have hg_d : HasDerivAt (fun v : ℂ => g (A_d * (w + v))) (deriv g (A_d * (w + u)) * A_d) u := by
      simpa [Function.comp_def] using (hg_diff (A_d * (w + u))).hasDerivAt.comp u h1
    have hE_d : deriv g (A_d * (w + u)) = deriv E (A_d * (w + u)) - A_d⁻¹ * Complex.exp (-(w + u)) := by
      have hge : g = fun z => E z + Complex.exp (-z / A_d) := by ext z; dsimp [E]; ring
      have he_d : HasDerivAt (fun z : ℂ => Complex.exp (-z / A_d)) (Complex.exp (-(A_d * (w + u)) / A_d) * (-A_d⁻¹)) (A_d * (w + u)) := by
        have hlin : HasDerivAt (fun z : ℂ => -z / A_d) (-A_d⁻¹) (A_d * (w + u)) := by
          simpa [div_eq_mul_inv] using
            ((hasDerivAt_id (A_d * (w + u))).neg.div_const A_d).congr_deriv (by ring)
        exact hlin.cexp
      have hsum : HasDerivAt g (deriv E (A_d * (w + u)) + Complex.exp (-(A_d * (w + u)) / A_d) * (-A_d⁻¹)) (A_d * (w + u)) := by
        rw [hge]; exact (hE_diff (A_d * (w + u))).hasDerivAt.add he_d
      have hdiv_eq : -(A_d * (w + u)) / A_d = -(w + u) := by field_simp [hA_ne]
      rw [hsum.deriv, hdiv_eq]
      ring
    have hT_d := (hasDerivAt_id u).fun_add ((hg_d.sub_const (Complex.exp (-w))).const_mul (Complex.exp w))
    refine hT_d.congr_deriv ?_
    rw [hE_d]
    have hcancel : Complex.exp w * Complex.exp (-(w + u)) = Complex.exp (-u) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc 1 + Complex.exp w * ((deriv E (A_d * (w + u)) - A_d⁻¹ * Complex.exp (-(w + u))) * A_d)
        = 1 - Complex.exp w * Complex.exp (-(w + u)) + Complex.exp w * A_d * deriv E (A_d * (w + u)) := by
            field_simp [hA_ne]; ring
      _ = 1 - Complex.exp (-u) + Complex.exp w * A_d * deriv E (A_d * (w + u)) := by rw [hcancel]
  have hT_lip : ∀ w ∈ W_big, ∀ u₁ ∈ Metric.closedBall (0 : ℂ) (1 / 10), ∀ u₂ ∈ Metric.closedBall (0 : ℂ) (1 / 10),
      ‖T w u₁ - T w u₂‖ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := by
    intro w hw u₁ hu₁ u₂ hu₂
    have hbd : ∀ u ∈ Metric.closedBall (0 : ℂ) (1 / 10),
        ‖(1 - Complex.exp (-u)) + Complex.exp w * A_d * deriv E (A_d * (w + u))‖ ≤ 1 / 2 := by
      intro u hu
      have hu_le : ‖u‖ ≤ 1 / 10 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      have h1 : ‖1 - Complex.exp (-u)‖ ≤ 2 / 10 := by
        have hce := Complex.norm_exp_sub_one_le (x := -u) (by rw [norm_neg]; linarith only [hu_le])
        rw [norm_sub_rev, norm_neg] at hce; linarith only [hce, hu_le]
      have hEw : ‖Complex.exp w‖ ≤ 21 := by
        rw [Complex.norm_exp]
        have h272 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
        have he3 : Real.exp 3 ≤ 21 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          calc (Real.exp 1) ^ 3 ≤ (2.72 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le h272 3
            _ ≤ 21 := by norm_num
        exact (Real.exp_le_exp.mpr hw.2.1).trans he3
      have h2 : ‖Complex.exp w * A_d * deriv E (A_d * (w + u))‖ ≤ 1 / 10 := by
        rw [norm_mul, norm_mul, hA, mul_one]
        have hE' := hE'_bound w hw u hu
        have he : Real.exp (-100) ≤ (10 : ℝ)⁻¹ ^ 6 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
          have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h100 : (10 : ℝ) ^ 6 ≤ Real.exp 100 := by
            have h20 : (2.7 : ℝ) ^ 20 ≤ Real.exp 20 := by
              rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
              exact pow_le_pow_left₀ (by norm_num) h27 20
            have h20_le : Real.exp 20 ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
            have hc : (10 : ℝ) ^ 6 ≤ (2.7 : ℝ) ^ 20 := by norm_num
            linarith only [hc, h20, h20_le]
          simpa [inv_pow] using h100
        have hm := mul_le_mul hEw hE' (norm_nonneg _) (by norm_num)
        have hc : (21 : ℝ) * (200 * (10 : ℝ)⁻¹ ^ 6) ≤ 1 / 10 := by norm_num
        nlinarith only [hm, he, hc]
      exact (norm_add_le _ _).trans (by linarith only [h1, h2])
    have hcvx : Convex ℝ (Metric.closedBall (0 : ℂ) (1 / 10)) := convex_closedBall 0 (1 / 10)
    have hdiff : DifferentiableOn ℂ (T w) (Metric.closedBall 0 (1 / 10)) :=
      fun u _ => (hT_deriv w u).differentiableAt.differentiableWithinAt
    have hnorm_d : ∀ u ∈ Metric.closedBall (0 : ℂ) (1 / 10), ‖deriv (T w) u‖ ≤ 1 / 2 := fun u hu => by
      rw [(hT_deriv w u).deriv]; exact hbd u hu
    exact hcvx.norm_image_sub_le_of_norm_deriv_le
      (fun u _ => (hT_deriv w u).differentiableAt) hnorm_d hu₂ hu₁
  -- Note: `Convex.norm_image_sub_le_of_norm_deriv_le` uses `DifferentiableOn` + `norm_deriv_le`,
  -- let us prove `hT_0` (displacement at `u = 0` is `≤ (1/2) * exp(-80) ≤ 1/20`)!
  have hT_0 : ∀ w ∈ W_big, ‖T w 0 - 0‖ ≤ (1 / 2 : ℝ) * Real.exp (-80) := by
    intro w hw
    have h0_eq : T w 0 - 0 = Complex.exp w * E (A_d * w) := by
      dsimp [T, E]
      have hdiv_eq : -(A_d * w) / A_d = -w := by field_simp [hA_ne]
      rw [add_zero, hdiv_eq]; ring
    rw [h0_eq, norm_mul]
    have hw_norm : ‖A_d * w‖ ≤ 2000 := by
      rw [norm_mul, hA, one_mul]
      have hre_abs : |w.re| ≤ 3 := abs_le.mpr ⟨by linarith only [hw.1], hw.2.1⟩
      linarith only [Complex.norm_le_abs_re_add_abs_im w, hre_abs, hw.2.2]
    have hw_re : -(3 : ℝ) ≤ (A_d * w / A_d).re := by
      rw [mul_div_cancel_left₀ w hA_ne]; linarith only [hw.1]
    have hEw : ‖Complex.exp w‖ ≤ 21 := by
      rw [Complex.norm_exp]
      have h272 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      have he3 : Real.exp 3 ≤ 21 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        calc (Real.exp 1) ^ 3 ≤ (2.72 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le h272 3
          _ ≤ 21 := by norm_num
      exact (Real.exp_le_exp.mpr hw.2.1).trans he3
    have hE0 := hE_bound_pt (A_d * w) hw_norm hw_re
    have he20 : (4200 : ℝ) ≤ Real.exp 20 := by
      have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have hnum : (4200 : ℝ) ≤ (2.7 : ℝ) ^ 20 := by norm_num
      exact hnum.trans (pow_le_pow_left₀ (by norm_num) h27 20)
    have hexp_ratio : (2100 : ℝ) * Real.exp (-100) ≤ (1 / 2 : ℝ) * Real.exp (-80) := by
      have heq : Real.exp (-80) = Real.exp 20 * Real.exp (-100) := by rw [← Real.exp_add]; norm_num
      rw [heq]; nlinarith only [he20, Real.exp_pos (-100 : ℝ)]
    have hm := mul_le_mul hEw hE0 (norm_nonneg _) (by norm_num)
    linarith only [hm, hexp_ratio]
  have hT_0_half : ∀ w ∈ W_big, ‖T w 0 - 0‖ ≤ (1 / 10 : ℝ) / 2 := fun w hw => by
    have h1 := hT_0 w hw
    have he : Real.exp (-80) ≤ 1 / 10 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (80 : ℝ)]
    linarith only [h1, he]
  have hex : ∀ w ∈ W_big, ∃ u ∈ Metric.closedBall (0 : ℂ) (1 / 10),
      T w u = u ∧ ‖u - 0‖ ≤ 2 * ‖T w 0 - 0‖ ∧ ∀ u' ∈ Metric.closedBall (0 : ℂ) (1 / 10), T w u' = u' → u' = u :=
    fun w hw => closedBall_contraction_unique (by norm_num : (0 : ℝ) < 1 / 10) (hT_lip w hw) (hT_0_half w hw)
  let u_fn : ℂ → ℂ := fun w => if hw : w ∈ W_big then (hex w hw).choose else 0
  let ζ : ℂ → ℂ := fun w => A_d * (w + u_fn w)
  have hu_spec : ∀ w ∈ W_big, u_fn w ∈ Metric.closedBall (0 : ℂ) (1 / 10) ∧ T w (u_fn w) = u_fn w ∧
      ‖u_fn w‖ ≤ Real.exp (-80) := fun w hw => by
    have hc := (hex w hw).choose_spec
    have hnorm : ‖(hex w hw).choose‖ ≤ Real.exp (-80) := by
      have h1 := hc.2.2.1; rw [sub_zero] at h1; linarith only [h1, hT_0 w hw]
    dsimp [u_fn]; rw [dif_pos hw]; exact ⟨hc.1, hc.2.1, hnorm⟩
  have hζ_cont : ContinuousOn ζ W_big := by
    have hu_cont : ContinuousOn u_fn W_big := by
      intro w₀ hw₀
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hTw_cont : Continuous (fun w : ℂ => T w (u_fn w₀)) := by
        dsimp [T, g]
        have hp : Continuous (fun w : ℂ => F_poly.eval (μ₁ * (A_d * (w + u_fn w₀)))) :=
          F_poly.continuous.comp (continuous_const.mul (continuous_const.mul (continuous_id.add continuous_const)))
        exact continuous_const.add (Complex.continuous_exp.mul (hp.sub (Complex.continuous_exp.comp continuous_neg)))
      obtain ⟨δ, hδ, hδ_maps⟩ := Metric.continuousAt_iff.mp hTw_cont.continuousAt (ε / 2) (half_pos hε)
      refine ⟨δ, hδ, fun w hw hdist => ?_⟩
      have hfix0 : T w₀ (u_fn w₀) = u_fn w₀ := (hu_spec w₀ hw₀).2.1
      have hfix : T w (u_fn w) = u_fn w := (hu_spec w hw).2.1
      have hlip := hT_lip w hw (u_fn w) (hu_spec w hw).1 (u_fn w₀) (hu_spec w₀ hw₀).1
      have htri : ‖u_fn w - u_fn w₀‖ ≤ ‖T w (u_fn w) - T w (u_fn w₀)‖ + ‖T w (u_fn w₀) - T w₀ (u_fn w₀)‖ := by
        rw [hfix, hfix0]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hTw_d : ‖T w (u_fn w₀) - T w₀ (u_fn w₀)‖ < ε / 2 := by
        simpa [dist_eq_norm] using hδ_maps hdist
      rw [dist_eq_norm]; linarith only [htri, hlip, hTw_d]
    exact continuousOn_const.mul (continuousOn_id.add hu_cont)
  have hζ_eq : ∀ w ∈ W_big, F_poly.eval (μ₁ * ζ w) = Complex.exp (-w) := fun w hw => by
    have hfix := (hu_spec w hw).2.1
    dsimp [T, g] at hfix
    have h0 : Complex.exp w * (F_poly.eval (μ₁ * ζ w) - Complex.exp (-w)) = 0 := by
      dsimp [ζ]; linear_combination hfix
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (Complex.exp_ne_zero w))
  have hζ_close : ∀ w ∈ W_big, ‖ζ w - A_d * w‖ ≤ Real.exp (-80) := fun w hw => by
    have hrew : ζ w - A_d * w = A_d * u_fn w := by dsimp [ζ]; ring
    rw [hrew, norm_mul, hA, one_mul]; exact (hu_spec w hw).2.2
  have hζ_inj : InjOn ζ W_big := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hexp : Complex.exp (w₂ - w₁) = 1 := by
      have h1 := hζ_eq w₁ hw₁
      have h2 := hζ_eq w₂ hw₂
      rw [heq] at h1
      have h3 : Complex.exp (-w₁) = Complex.exp (-w₂) := h1.symm.trans h2
      have h4 : Complex.exp (w₂ - w₁) = Complex.exp (-w₁) * Complex.exp w₂ := by rw [← Complex.exp_add]; congr 1; ring
      rw [h4, h3, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
    have hnorm_diff : ‖w₂ - w₁‖ ≤ 2 * Real.exp (-80) := by
      have h1 : A_d * (w₂ - w₁) = (A_d * w₂ - ζ w₂) - (A_d * w₁ - ζ w₁) := by rw [heq]; ring
      have h2 : ‖w₂ - w₁‖ = ‖A_d * (w₂ - w₁)‖ := by rw [norm_mul, hA, one_mul]
      rw [h2, h1]
      calc ‖(A_d * w₂ - ζ w₂) - (A_d * w₁ - ζ w₁)‖
          ≤ ‖A_d * w₂ - ζ w₂‖ + ‖A_d * w₁ - ζ w₁‖ := norm_sub_le _ _
        _ = ‖ζ w₂ - A_d * w₂‖ + ‖ζ w₁ - A_d * w₁‖ := by rw [norm_sub_rev (A_d * w₂), norm_sub_rev (A_d * w₁)]
        _ ≤ Real.exp (-80) + Real.exp (-80) := add_le_add (hζ_close w₂ hw₂) (hζ_close w₁ hw₁)
        _ = 2 * Real.exp (-80) := by ring
    have hm0 : m = 0 := by
      by_contra hne
      have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
        have : (1 : ℤ) ≤ |m| := Int.one_le_abs hne
        exact_mod_cast this
      have hnorm_m : ‖w₂ - w₁‖ = |(m : ℝ)| * (2 * Real.pi) := by
        rw [hm, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have he : Real.exp (-80) ≤ 1 / 10 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith [Real.add_one_le_exp (80 : ℝ)]
      nlinarith [hnorm_m, hnorm_diff, Real.pi_gt_three, hm1, he]
    rw [hm0, Int.cast_zero, zero_mul] at hm
    exact (sub_eq_zero.mp hm).symm
  have hζ_dne : ∀ w ∈ W_big, F_poly.derivative.eval (μ₁ * ζ w) ≠ 0 := by
    intro w hw h0
    have hg'_0 : deriv g (ζ w) = 0 := by
      have hc : HasDerivAt g (F_poly.derivative.eval (μ₁ * ζ w) * μ₁) (ζ w) :=
        (F_poly.hasDerivAt (μ₁ * ζ w)).comp (ζ w) (by simpa using (hasDerivAt_id (ζ w)).const_mul μ₁)
      rw [hc.deriv, h0, zero_mul]
    have hE'_eq : deriv E (ζ w) = A_d⁻¹ * Complex.exp (-ζ w / A_d) := by
      have h1 : HasDerivAt E (deriv g (ζ w) - Complex.exp (-ζ w / A_d) * (-A_d⁻¹)) (ζ w) := by
        have hlin : HasDerivAt (fun z : ℂ => -z / A_d) (-A_d⁻¹) (ζ w) := by
          simpa [div_eq_mul_inv] using
            ((hasDerivAt_id (ζ w)).neg.div_const A_d).congr_deriv (by ring)
        exact (hg_diff (ζ w)).hasDerivAt.sub hlin.cexp
      rw [h1.deriv, hg'_0]; ring
    have hE'_le := hE'_bound w hw (u_fn w) (hu_spec w hw).1
    have hrew : A_d * (w + u_fn w) = ζ w := rfl
    rw [hrew, hE'_eq, norm_mul, norm_inv, hA, inv_one, one_mul, Complex.norm_exp] at hE'_le
    have hre_ge : -4 ≤ (-ζ w / A_d).re := by
      have h1 : -ζ w / A_d = -(w + u_fn w) := by dsimp [ζ]; field_simp [hA_ne]
      rw [h1, Complex.neg_re, Complex.add_re]
      have hu_le : (u_fn w).re ≤ 1 / 10 := (Complex.re_le_norm _).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using (hu_spec w hw).1)
      linarith only [hw.2.1, hu_le]
    have hlo : Real.exp (-4) ≤ Real.exp (-ζ w / A_d).re := Real.exp_le_exp.mpr hre_ge
    have hbad : 200 * Real.exp (-100) < Real.exp (-4) := by
      have heq : Real.exp (-4) = Real.exp 96 * Real.exp (-100) := by rw [← Real.exp_add]; norm_num
      rw [heq]
      have h96 : (200 : ℝ) < Real.exp 96 := by
        have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h10 : (2.7 : ℝ) ^ 10 ≤ Real.exp 10 := by
          rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) h27 10
        have h10_96 : Real.exp 10 ≤ Real.exp 96 := Real.exp_le_exp.mpr (by norm_num)
        have hc : (200 : ℝ) < (2.7 : ℝ) ^ 10 := by norm_num
        linarith only [hc, h10, h10_96]
      exact mul_lt_mul_of_pos_right h96 (Real.exp_pos _)
    linarith only [hE'_le, hlo, hbad]
  have hζ_uniq : ∀ w ∈ W_big, ∀ z : ℂ, ‖z - A_d * w‖ ≤ 1 / 10 →
      F_poly.eval (μ₁ * z) = Complex.exp (-w) → z = ζ w := by
    intro w hw z hz_le hFz
    set u' : ℂ := A_d⁻¹ * (z - A_d * w)
    have hu'_mem : u' ∈ Metric.closedBall (0 : ℂ) (1 / 10) := by
      rw [Metric.mem_closedBall, dist_zero_right]; dsimp [u']
      rw [norm_mul, norm_inv, hA, inv_one, one_mul]; exact hz_le
    have hAz : A_d * (w + u') = z := by dsimp [u']; field_simp [hA_ne]; ring
    have hfix : T w u' = u' := by dsimp [T, g]; rw [hAz, hFz, sub_self, mul_zero, add_zero]
    have hu'_eq : u' = u_fn w := by
      dsimp [u_fn]; rw [dif_pos hw]
      exact (hex w hw).choose_spec.2.2.2 u' hu'_mem hfix
    rw [← hAz, hu'_eq]
  exact ⟨ζ, hζ_cont, hζ_inj, fun w hw => ⟨hζ_close w hw, hζ_eq w hw, hζ_dne w hw⟩, hζ_uniq⟩

end DualSmale.Sec6
