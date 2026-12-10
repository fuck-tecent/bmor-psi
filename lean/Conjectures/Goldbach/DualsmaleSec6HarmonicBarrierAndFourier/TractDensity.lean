import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.BasicCore
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.TangentCont
import Conjectures.Goldbach.DualsmaleUnivalentKoebeAndSmaleBounds.Koebe
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.TractCore
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

noncomputable section
namespace DualSmale.Sec6

open DualSmale DualSmale.Proofs Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical Polynomial

lemma cauchy_deriv_bound_on_ball {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    {R r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hbound : ∀ z : ℂ, ‖z‖ ≤ R + r → ‖E z‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ R) : ‖deriv E z‖ ≤ M / r := by
  have hdiff : DiffContOnCl ℂ E (Metric.ball z r) := hE.differentiableOn.diffContOnCl
  have hsphere : ∀ w ∈ Metric.sphere z r, ‖E w‖ ≤ M := fun w hw => by
    apply hbound
    have hdist : ‖w - z‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
    calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ R + r := by linarith
  have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdiff hsphere
  simpa [div_eq_inv_mul] using h1

set_option maxHeartbeats 800000 in
lemma exists_contraction_tract
    {P : ℂ[X]} {A_d : ℂ} (hA : ‖A_d‖ = 1) (hP0 : P.eval 0 = 0)
    {S' : ℝ} (hS'_ge : 100 ≤ S')
    (happrox : ∀ z : ℂ, ‖z‖ ≤ 4 * S' →
      ‖P.eval z - A_d * (1 - Complex.exp (-z / A_d))‖ ≤ (10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * S')) :
    let L : ℝ := S' / 4
    let D : Set ℂ := Metric.ball (L : ℂ) L ∪ Metric.ball (0 : ℂ) 1
    ∃ Ψ : ℂ → ℂ,
      Ψ 0 = 0 ∧
      DifferentiableOn ℂ Ψ D ∧
      (∀ s ∈ D, P.eval (Ψ s) = A_d * (1 - Complex.exp (-s)) ∧
        ‖Ψ s - A_d * s‖ ≤ Real.exp (-S') ∧
        ‖Ψ s‖ ≤ S') := by
  intro L D
  have hA_ne : A_d ≠ 0 := by intro h; rw [h, norm_zero] at hA; norm_num at hA
  have hS'_pos : 0 < S' := by linarith
  let E : ℂ → ℂ := fun z => P.eval z - A_d * (1 - Complex.exp (-z / A_d))
  have hE_diff : Differentiable ℂ E :=
    P.differentiable.sub (differentiable_const _ |>.mul
      ((differentiable_const _).sub (Complex.differentiable_exp.comp
        (differentiable_id.neg.div_const A_d))))
  have hE_deriv_eq : ∀ z : ℂ, deriv E z = P.derivative.eval z - Complex.exp (-z / A_d) := fun z => by
    have h1 : HasDerivAt (fun w : ℂ => P.eval w) (P.derivative.eval z) z := P.hasDerivAt z
    have h2 : HasDerivAt (fun w : ℂ => -w / A_d) (-(1 / A_d)) z :=
      ((hasDerivAt_id z).neg.div_const A_d).congr_deriv (by ring)
    have h3 : HasDerivAt (fun w : ℂ => A_d * (1 - Complex.exp (-w / A_d))) (Complex.exp (-z / A_d)) z := by
      have he := (Complex.hasDerivAt_exp (-z / A_d)).comp z h2
      have hsub := (hasDerivAt_const z (1 : ℂ)).sub he
      exact (hsub.const_mul A_d).congr_deriv (by field_simp [hA_ne]; ring)
    exact (h1.sub h3).deriv
  have hE'_bdd : ∀ z : ℂ, ‖z‖ ≤ 3 * S' → ‖deriv E z‖ ≤ (10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * S') / S' :=
    fun z hz => cauchy_deriv_bound_on_ball hE_diff hS'_pos (by positivity)
      (fun w hw => happrox w (by linarith)) hz
  set ρ : ℝ := Real.exp (-S')
  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hρ_lt1 : ρ < 1 / 100 := by
    dsimp [ρ]
    have h1 : Real.exp (-S') ≤ Real.exp (-100) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-100) < 1 / 100 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_lt_exp (by norm_num : (100 : ℝ) ≠ 0)
      linarith
    linarith
  have hs_norm_D : ∀ s ∈ D, ‖s‖ ≤ S' / 2 + 1 := fun s hs => by
    rcases hs with hs1 | hs2
    · rw [Metric.mem_ball, dist_eq_norm] at hs1
      have h1 : ‖s‖ ≤ ‖s - (L : ℂ)‖ + ‖(L : ℂ)‖ := by
        calc ‖s‖ = ‖(s - (L : ℂ)) + (L : ℂ)‖ := by ring_nf
          _ ≤ ‖s - (L : ℂ)‖ + ‖(L : ℂ)‖ := norm_add_le _ _
      have hL_norm : ‖(L : ℂ)‖ = L := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by dsimp [L]; linarith)]
      dsimp [L] at h1 hL_norm hs1 ⊢
      linarith
    · rw [Metric.mem_ball, dist_zero_right] at hs2
      linarith
  -- For every `s ∈ D`, define the contraction map `T s w := w - exp s * A_d⁻¹ * (P (A_d * (s + w)) - A_d * (1 - exp (-s)))`.
  let T : ℂ → ℂ → ℂ := fun s w =>
    w - Complex.exp s * A_d⁻¹ * (P.eval (A_d * (s + w)) - A_d * (1 - Complex.exp (-s)))
  have hT_deriv : ∀ s w : ℂ, HasDerivAt (T s)
      ((1 - Complex.exp (-w)) - Complex.exp s * deriv E (A_d * (s + w))) w := fun s w => by
    have hcomp : HasDerivAt (fun u : ℂ => P.eval (A_d * (s + u)))
        (P.derivative.eval (A_d * (s + w)) * A_d) w := by
      have ha : HasDerivAt (fun u : ℂ => A_d * (s + u)) A_d w :=
        (((hasDerivAt_const w s).add (hasDerivAt_id w)).const_mul A_d).congr_deriv (by ring)
      exact (P.hasDerivAt (A_d * (s + w))).comp w ha
    have hsub := hcomp.sub_const (A_d * (1 - Complex.exp (-s)))
    have hmul := hsub.const_mul (Complex.exp s * A_d⁻¹)
    have hfin := (hasDerivAt_id w).sub hmul
    refine hfin.congr_deriv ?_
    have hdiv : -(A_d * (s + w)) / A_d = -(s + w) := by field_simp [hA_ne]
    rw [hE_deriv_eq (A_d * (s + w)), hdiv, neg_add, Complex.exp_add]
    have hcancel : Complex.exp s * Complex.exp (-s) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hA_inv : A_d⁻¹ * A_d = 1 := inv_mul_cancel₀ hA_ne
    calc 1 - Complex.exp s * A_d⁻¹ * (P.derivative.eval (A_d * (s + w)) * A_d)
        = 1 - Complex.exp s * P.derivative.eval (A_d * (s + w)) := by
            rw [mul_assoc (Complex.exp s), mul_left_comm A_d⁻¹, hA_inv, mul_one]
      _ = 1 - Complex.exp s * P.derivative.eval (A_d * (s + w)) +
            (Complex.exp s * Complex.exp (-s) - 1) * Complex.exp (-w) := by rw [hcancel]; ring
      _ = (1 - Complex.exp (-w)) - Complex.exp s * (P.derivative.eval (A_d * (s + w)) - Complex.exp (-s) * Complex.exp (-w)) := by ring
  have hT_lip : ∀ s ∈ D, ∀ w₁ ∈ Metric.closedBall (0 : ℂ) ρ, ∀ w₂ ∈ Metric.closedBall (0 : ℂ) ρ,
      ‖T s w₁ - T s w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by
    intro s hs w₁ hw₁ w₂ hw₂
    have hs_le := hs_norm_D s hs
    have hbd : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ,
        ‖(1 - Complex.exp (-w)) - Complex.exp s * deriv E (A_d * (s + w))‖ ≤ (1 / 2 : ℝ) := by
      intro w hw
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      have h1 : ‖1 - Complex.exp (-w)‖ ≤ 2 * ‖w‖ := by
        have hce := Complex.norm_exp_sub_one_le (x := -w) (by rw [norm_neg]; linarith)
        rw [norm_sub_rev, norm_neg] at hce
        exact hce
      have hz_le : ‖A_d * (s + w)‖ ≤ 3 * S' := by
        rw [norm_mul, hA, one_mul]
        calc ‖s + w‖ ≤ ‖s‖ + ‖w‖ := norm_add_le _ _
          _ ≤ (S' / 2 + 1) + ρ := by linarith
          _ ≤ 3 * S' := by linarith
      have he_le : ‖Complex.exp s‖ ≤ Real.exp (S' / 2 + 1) := by
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.mpr ((Complex.re_le_norm s).trans hs_le)
      have hE' := hE'_bdd (A_d * (s + w)) hz_le
      have h2 : ‖Complex.exp s * deriv E (A_d * (s + w))‖ ≤ 1 / 4 := by
        rw [norm_mul]
        calc ‖Complex.exp s‖ * ‖deriv E (A_d * (s + w))‖
            ≤ Real.exp (S' / 2 + 1) * ((10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * S') / S') :=
              mul_le_mul he_le hE' (norm_nonneg _) (by positivity)
          _ ≤ Real.exp (S' / 2 + 1) * Real.exp (-4 * S') := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have : (10 : ℝ)⁻¹ ^ 6 / S' ≤ 1 := by
                rw [div_le_one hS'_pos]; norm_num; linarith
              calc (10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * S') / S'
                  = ((10 : ℝ)⁻¹ ^ 6 / S') * Real.exp (-4 * S') := by ring
                _ ≤ 1 * Real.exp (-4 * S') := mul_le_mul_of_nonneg_right this (by positivity)
                _ = Real.exp (-4 * S') := one_mul _
          _ = Real.exp (S' / 2 + 1 - 4 * S') := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-100) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ 1 / 4 := by
              rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
              have := Real.add_one_lt_exp (by norm_num : (100 : ℝ) ≠ 0)
              linarith
      calc ‖(1 - Complex.exp (-w)) - Complex.exp s * deriv E (A_d * (s + w))‖
          ≤ ‖1 - Complex.exp (-w)‖ + ‖Complex.exp s * deriv E (A_d * (s + w))‖ := norm_sub_le _ _
        _ ≤ 2 * ρ + 1 / 4 := by linarith
        _ ≤ 1 / 2 := by linarith
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (hT_deriv s w).hasDerivWithinAt) hbd (convex_closedBall 0 ρ) hw₂ hw₁
  have hT_0 : ∀ s ∈ D, ‖T s 0 - 0‖ ≤ ρ / 2 := by
    intro s hs
    have hs_le := hs_norm_D s hs
    have hAs_le : ‖A_d * s‖ ≤ 4 * S' := by
      rw [norm_mul, hA, one_mul]; linarith
    have hT0_eq : T s 0 - 0 = -(Complex.exp s * A_d⁻¹ * E (A_d * s)) := by
      dsimp [T, E]
      have hdiv : -(A_d * s) / A_d = -s := by field_simp [hA_ne]
      rw [add_zero, hdiv]; ring
    rw [hT0_eq, norm_neg, norm_mul, norm_mul, norm_inv, hA, inv_one, mul_one, Complex.norm_exp]
    have hre : s.re ≤ S' / 2 + 1 := (Complex.re_le_norm s).trans hs_le
    calc Real.exp s.re * ‖E (A_d * s)‖
        ≤ Real.exp (S' / 2 + 1) * ((10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * S')) :=
          mul_le_mul (Real.exp_le_exp.mpr hre) (happrox (A_d * s) hAs_le) (norm_nonneg _) (by positivity)
      _ = (10 : ℝ)⁻¹ ^ 6 * Real.exp (S' / 2 + 1 - 4 * S') := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (-S') := by
          apply mul_le_mul (by norm_num) (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by norm_num)
      _ = ρ / 2 := by dsimp [ρ]; ring
  have hex : ∀ s ∈ D, ∃ w ∈ Metric.closedBall (0 : ℂ) ρ,
      T s w = w ∧ ‖w - 0‖ ≤ 2 * ‖T s 0 - 0‖ ∧ ∀ w' ∈ Metric.closedBall (0 : ℂ) ρ, T s w' = w' → w' = w :=
    fun s hs => closedBall_contraction_unique hρ_pos (hT_lip s hs) (hT_0 s hs)
  let w_fn : ℂ → ℂ := fun s => if hs : s ∈ D then (hex s hs).choose else 0
  let Ψ : ℂ → ℂ := fun s => A_d * (s + w_fn s)
  have hw_spec : ∀ s ∈ D, w_fn s ∈ Metric.closedBall (0 : ℂ) ρ ∧ T s (w_fn s) = w_fn s := fun s hs => by
    dsimp [w_fn]; rw [dif_pos hs]; exact ⟨(hex s hs).choose_spec.1, (hex s hs).choose_spec.2.1⟩
  have hΨ_eq : ∀ s ∈ D, P.eval (Ψ s) = A_d * (1 - Complex.exp (-s)) := fun s hs => by
    have hfix := (hw_spec s hs).2
    dsimp [T] at hfix
    have h0 : Complex.exp s * A_d⁻¹ * (P.eval (Ψ s) - A_d * (1 - Complex.exp (-s))) = 0 := by
      dsimp [Ψ]; linear_combination -hfix
    have hfac_ne : Complex.exp s * A_d⁻¹ ≠ 0 := mul_ne_zero (Complex.exp_ne_zero s) (inv_ne_zero hA_ne)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hfac_ne)
  have hΨ0 : Ψ 0 = 0 := by
    have h0D : (0 : ℂ) ∈ D := Or.inr (mem_ball_self zero_lt_one)
    have hfix0 : T 0 0 = 0 := by dsimp [T]; simp [hP0]
    have huniq := (hex 0 h0D).choose_spec.2.2.2 0 (mem_closedBall_self hρ_pos.le) hfix0
    have hw0 : w_fn 0 = 0 := by dsimp [w_fn]; rw [dif_pos h0D]; exact huniq.symm
    dsimp [Ψ]; rw [hw0, add_zero, mul_zero]
  have hΨ_close : ∀ s ∈ D, ‖Ψ s - A_d * s‖ ≤ ρ := fun s hs => by
    have h1 : Ψ s - A_d * s = A_d * w_fn s := by dsimp [Ψ]; ring
    rw [h1, norm_mul, hA, one_mul]
    simpa [Metric.mem_closedBall, dist_zero_right] using (hw_spec s hs).1
  have hΨ_norm : ∀ s ∈ D, ‖Ψ s‖ ≤ S' := fun s hs => by
    have h1 := hΨ_close s hs
    have h2 := hs_norm_D s hs
    calc ‖Ψ s‖ = ‖(Ψ s - A_d * s) + A_d * s‖ := by ring_nf
      _ ≤ ‖Ψ s - A_d * s‖ + ‖A_d * s‖ := norm_add_le _ _
      _ = ‖Ψ s - A_d * s‖ + ‖s‖ := by rw [norm_mul, hA, one_mul]
      _ ≤ ρ + (S' / 2 + 1) := by linarith
      _ ≤ S' := by linarith
  have hD_open : IsOpen D := isOpen_ball.union isOpen_ball
  have hΨ_diff : DifferentiableOn ℂ Ψ D := by
    intro s₀ hs₀
    -- Show `P'(Ψ s₀) ≠ 0`, build a local holomorphic inverse of `P` at `Ψ s₀`, and identify `Ψ` with it near `s₀`!
    have hP'_ne : P.derivative.eval (Ψ s₀) ≠ 0 := by
      have h1 := hE_deriv_eq (Ψ s₀)
      have hz_le : ‖Ψ s₀‖ ≤ 3 * S' := (hΨ_norm s₀ hs₀).trans (by linarith)
      have hE' := hE'_bdd (Ψ s₀) hz_le
      have hexp_lo : Real.exp (-S') ≤ ‖Complex.exp (-Ψ s₀ / A_d)‖ := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have : |(-Ψ s₀ / A_d).re| ≤ ‖-Ψ s₀ / A_d‖ := Complex.abs_re_le_norm _
        have hnorm : ‖-Ψ s₀ / A_d‖ ≤ S' := by
          rw [norm_div, norm_neg, hA, div_one]; exact hΨ_norm s₀ hs₀
        linarith [(abs_le.mp (this.trans hnorm)).1]
      have hlt : ‖deriv E (Ψ s₀)‖ < ‖Complex.exp (-Ψ s₀ / A_d)‖ := by
        calc ‖deriv E (Ψ s₀)‖ ≤ (10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * S') / S' := hE'
          _ ≤ Real.exp (-4 * S') := by
              have : (10 : ℝ)⁻¹ ^ 6 / S' ≤ 1 := by rw [div_le_one hS'_pos]; norm_num; linarith
              calc (10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * S') / S'
                  = ((10 : ℝ)⁻¹ ^ 6 / S') * Real.exp (-4 * S') := by ring
                _ ≤ 1 * Real.exp (-4 * S') := mul_le_mul_of_nonneg_right this (by positivity)
                _ = Real.exp (-4 * S') := one_mul _
          _ < Real.exp (-S') := Real.exp_lt_exp.mpr (by linarith)
          _ ≤ ‖Complex.exp (-Ψ s₀ / A_d)‖ := hexp_lo
      intro h0
      rw [h0, zero_sub] at h1
      rw [h1, norm_neg] at hlt
      exact lt_irrefl _ hlt
    have hstrict : HasStrictDerivAt (fun z => P.eval z) (P.derivative.eval (Ψ s₀)) (Ψ s₀) := by
      have h0 := (P.differentiable.analyticAt (Ψ s₀)).hasStrictDerivAt
      rwa [(P.hasDerivAt (Ψ s₀)).deriv] at h0
    let g := hstrict.localInverse (fun z => P.eval z) (P.derivative.eval (Ψ s₀)) (Ψ s₀) hP'_ne
    have hg_at : HasStrictDerivAt g (P.derivative.eval (Ψ s₀))⁻¹ (P.eval (Ψ s₀)) :=
      hstrict.to_localInverse hP'_ne
    have hg_right : ∀ᶠ y in 𝓝 (P.eval (Ψ s₀)), P.eval (g y) = y :=
      hstrict.eventually_right_inverse hP'_ne
    have hg_val : g (P.eval (Ψ s₀)) = Ψ s₀ := (hstrict.eventually_left_inverse hP'_ne).self_of_nhds
    let loc : ℂ → ℂ := fun s => g (A_d * (1 - Complex.exp (-s)))
    have hF_cont : ContinuousAt (fun s : ℂ => A_d * (1 - Complex.exp (-s))) s₀ :=
      (continuous_const.mul (continuous_const.sub (Complex.continuous_exp.comp continuous_neg))).continuousAt
    have hF_diff : DifferentiableAt ℂ (fun s : ℂ => A_d * (1 - Complex.exp (-s))) s₀ :=
      (differentiable_const _ |>.mul
        ((differentiable_const _).sub (Complex.differentiable_exp.comp differentiable_neg))).differentiableAt
    have hloc_diff : DifferentiableAt ℂ loc s₀ := by
      have hg_d : DifferentiableAt ℂ g (A_d * (1 - Complex.exp (-s₀))) := by
        rw [← hΨ_eq s₀ hs₀]; exact hg_at.hasDerivAt.differentiableAt
      exact hg_d.comp s₀ hF_diff
    have hloc_s₀ : loc s₀ = Ψ s₀ := by dsimp [loc]; rw [← hΨ_eq s₀ hs₀, hg_val]
    -- Show `‖loc s - A_d * s‖ < ρ` near `s₀` (since `‖Ψ s₀ - A_d * s₀‖ ≤ ρ / 2 < ρ`! Wait: check strict `< ρ`!)
    -- Actually `‖w_fn s₀‖ ≤ ρ` might be on the boundary; wait: `hT_0` + `hT_lip` gives `‖w_fn s₀‖ ≤ ρ`!
    -- Even better: `T s` is a contraction on `closedBall 0 (2 * ρ)` as well? No, `‖w_fn s₀‖ ≤ 2 * ‖T s₀ 0‖ ≤ 2 * (10⁻⁶ exp(-3.5 S')) < ρ / 2`!
    have hw_half : ‖w_fn s₀‖ < ρ := by
      have hfix := (hw_spec s₀ hs₀).2
      have hlip0 := hT_lip s₀ hs₀ (w_fn s₀) (hw_spec s₀ hs₀).1 0 (mem_closedBall_self hρ_pos.le)
      rw [hfix, sub_zero] at hlip0
      have htri : ‖w_fn s₀‖ ≤ ‖w_fn s₀ - T s₀ 0‖ + ‖T s₀ 0‖ := by
        calc ‖w_fn s₀‖ = ‖(w_fn s₀ - T s₀ 0) + T s₀ 0‖ := by ring_nf
          _ ≤ ‖w_fn s₀ - T s₀ 0‖ + ‖T s₀ 0‖ := norm_add_le _ _
      have hT0_tiny : ‖T s₀ 0‖ ≤ ρ / 4 := by
        have hs_le := hs_norm_D s₀ hs₀
        have hAs_le : ‖A_d * s₀‖ ≤ 4 * S' := by rw [norm_mul, hA, one_mul]; linarith
        have hT0_eq : T s₀ 0 = -(Complex.exp s₀ * A_d⁻¹ * E (A_d * s₀)) := by
          dsimp [T, E]; have hdiv : -(A_d * s₀) / A_d = -s₀ := by field_simp [hA_ne]
          rw [add_zero, hdiv]; ring
        rw [hT0_eq, norm_neg, norm_mul, norm_mul, norm_inv, hA, inv_one, mul_one, Complex.norm_exp]
        have hre : s₀.re ≤ S' / 2 + 1 := (Complex.re_le_norm s₀).trans hs_le
        calc Real.exp s₀.re * ‖E (A_d * s₀)‖
            ≤ Real.exp (S' / 2 + 1) * ((10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * S')) :=
              mul_le_mul (Real.exp_le_exp.mpr hre) (happrox (A_d * s₀) hAs_le) (norm_nonneg _) (by positivity)
          _ = (10 : ℝ)⁻¹ ^ 6 * Real.exp (S' / 2 + 1 - 4 * S') := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
          _ ≤ (1 / 4 : ℝ) * Real.exp (-S') := by
              apply mul_le_mul (by norm_num) (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by norm_num)
          _ = ρ / 4 := by dsimp [ρ]; ring
      linarith
    have hev_eq : Ψ =ᶠ[𝓝 s₀] loc := by
      have hcont_diff : ContinuousAt (fun s => A_d⁻¹ * (loc s - A_d * s)) s₀ :=
        continuousAt_const.mul (hloc_diff.continuousAt.sub (continuousAt_const.mul continuousAt_id))
      have hval0 : ‖A_d⁻¹ * (loc s₀ - A_d * s₀)‖ < ρ := by
        rw [hloc_s₀]
        have : A_d⁻¹ * (Ψ s₀ - A_d * s₀) = w_fn s₀ := by
          dsimp [Ψ]; rw [show A_d * (s₀ + w_fn s₀) - A_d * s₀ = A_d * w_fn s₀ by ring,
            ← mul_assoc, inv_mul_cancel₀ hA_ne, one_mul]
        rw [this]; exact hw_half
      have hev_ball : ∀ᶠ s in 𝓝 s₀, A_d⁻¹ * (loc s - A_d * s) ∈ Metric.ball (0 : ℂ) ρ :=
        hcont_diff.eventually (isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rwa [dist_zero_right])))
      have hev_P : ∀ᶠ s in 𝓝 s₀, P.eval (loc s) = A_d * (1 - Complex.exp (-s)) := by
        have hF_t : Tendsto (fun s : ℂ => A_d * (1 - Complex.exp (-s))) (𝓝 s₀) (𝓝 (P.eval (Ψ s₀))) := by
          rw [hΨ_eq s₀ hs₀]; exact hF_cont.tendsto
        exact hF_t.eventually hg_right
      filter_upwards [hD_open.mem_nhds hs₀, hev_ball, hev_P] with s hsD hball hPloc
      let w' : ℂ := A_d⁻¹ * (loc s - A_d * s)
      have hw'_cl : w' ∈ Metric.closedBall (0 : ℂ) ρ := ball_subset_closedBall hball
      have hAw' : A_d * (s + w') = loc s := by
        dsimp [w']; rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hA_ne, one_mul]; ring
      have hfix' : T s w' = w' := by dsimp [T]; rw [hAw', hPloc, sub_self, mul_zero, sub_zero]
      have huniq := (hex s hsD).choose_spec.2.2.2 w' hw'_cl hfix'
      have hw_eq : w_fn s = w' := by dsimp [w_fn]; rw [dif_pos hsD]; exact huniq.symm
      dsimp [Ψ]; rw [hw_eq, hAw']
    exact (hloc_diff.congr_of_eventuallyEq hev_eq).differentiableWithinAt
  exact ⟨Ψ, hΨ0, hΨ_diff, fun s hs => ⟨hΨ_eq s hs, hΨ_close s hs, hΨ_norm s hs⟩⟩

private lemma tract_density_arith {L : ℝ} (hL_eq : L = Real.exp (8 * (10 : ℝ) ^ 16)) :
    let S₁ : ℝ := 100
    let δ₁ : ℝ := Real.exp (-S₁)
    let u₁ : ℝ := (10 : ℝ) ^ 50
    let x : ℝ := S₁ + u₁
    x < L ∧
    Real.log (20 * u₁) ≤ 200 ∧
    1 - (10 : ℝ)⁻¹ ^ 45 ≤ (u₁ - Real.log (20 * u₁)) / x ∧
    1 - (10 : ℝ)⁻¹ ^ 45 ≤ 1 - x / (2 * L) ∧
    δ₁ ≤ (10 : ℝ)⁻¹ ^ 42 ∧
    1 - (10 : ℝ)⁻¹ ^ 40 ≤ (1 - x / (2 * L)) * ((u₁ - Real.log (20 * u₁)) / x) * (1 - δ₁) ^ 2 := by
  intro S₁ δ₁ u₁ x
  have hx_pos : 0 < x := by dsimp [x, S₁, u₁]; positivity
  have hL_ge_1e128 : (10 : ℝ) ^ 128 ≤ L := by
    rw [hL_eq]
    have h1 : (10 : ℝ) ^ 16 ≤ Real.exp ((10 : ℝ) ^ 16) := by linarith [Real.add_one_le_exp ((10 : ℝ) ^ 16)]
    have h8 : Real.exp (8 * (10 : ℝ) ^ 16) = (Real.exp ((10 : ℝ) ^ 16)) ^ 8 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h8]
    calc (10 : ℝ) ^ 128 = ((10 : ℝ) ^ 16) ^ 8 := by norm_num
      _ ≤ (Real.exp ((10 : ℝ) ^ 16)) ^ 8 := pow_le_pow_left₀ (by positivity) h1 8
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge_1e128
  have hx_lt_L : x < L := by dsimp [x, S₁, u₁]; linarith
  have hexp10_ge : (20000 : ℝ) ≤ Real.exp 10 := by
    have h2a : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h10]
    have : (2.7 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h2a 10
    norm_num at this; linarith
  have hlog20u : Real.log (20 * u₁) ≤ 200 := by
    have h1 : 20 * u₁ ≤ Real.exp 200 := by
      have h20 : Real.exp 200 = (Real.exp 10) ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h20]
      have : (20000 : ℝ) ^ 20 ≤ (Real.exp 10) ^ 20 := pow_le_pow_left₀ (by norm_num) hexp10_ge 20
      dsimp [u₁]; norm_num at this ⊢; linarith
    calc Real.log (20 * u₁) ≤ Real.log (Real.exp 200) := Real.log_le_log (by positivity) h1
      _ = 200 := Real.log_exp 200
  have hux_ge : 1 - (10 : ℝ)⁻¹ ^ 45 ≤ (u₁ - Real.log (20 * u₁)) / x := by
    rw [le_div_iff₀ hx_pos]
    dsimp [x, S₁, u₁] at hlog20u ⊢
    have hnum : (1 - (10 : ℝ)⁻¹ ^ 45) * (100 + (10 : ℝ) ^ 50) ≤ (10 : ℝ) ^ 50 - 200 := by norm_num
    exact hnum.trans (sub_le_sub_left hlog20u _)
  have h1mxL : 1 - (10 : ℝ)⁻¹ ^ 45 ≤ 1 - x / (2 * L) := by
    have hL_big : (10 : ℝ) ^ 45 * x ≤ 2 * L := by dsimp [x, S₁, u₁]; linarith
    have hdiv : x / (2 * L) ≤ (10 : ℝ)⁻¹ ^ 45 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hδ₁_tiny : δ₁ ≤ (10 : ℝ)⁻¹ ^ 42 := by
    dsimp [δ₁, S₁]
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    have h2 : Real.exp 100 = (Real.exp 10) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    have h3 : (20000 : ℝ) ^ 10 ≤ (Real.exp 10) ^ 10 := pow_le_pow_left₀ (by norm_num) hexp10_ge 10
    have h4 : (10 : ℝ) ^ 42 ≤ (20000 : ℝ) ^ 10 := by norm_num
    norm_num at h4 ⊢; linarith
  have hprod : 1 - (10 : ℝ)⁻¹ ^ 40 ≤ (1 - x / (2 * L)) * ((u₁ - Real.log (20 * u₁)) / x) * (1 - δ₁) ^ 2 := by
    have hδ1_nn : 0 ≤ δ₁ := (Real.exp_pos _).le
    have hsq_ge : 1 - 2 * (10 : ℝ)⁻¹ ^ 42 ≤ (1 - δ₁) ^ 2 := by nlinarith only [hδ₁_tiny, hδ1_nn]
    have h12 : (1 - (10 : ℝ)⁻¹ ^ 45) * (1 - (10 : ℝ)⁻¹ ^ 45) ≤
        (1 - x / (2 * L)) * ((u₁ - Real.log (20 * u₁)) / x) :=
      mul_le_mul h1mxL hux_ge (by norm_num) (by linarith)
    have h123 : ((1 - (10 : ℝ)⁻¹ ^ 45) * (1 - (10 : ℝ)⁻¹ ^ 45)) * (1 - 2 * (10 : ℝ)⁻¹ ^ 42) ≤
        (1 - x / (2 * L)) * ((u₁ - Real.log (20 * u₁)) / x) * (1 - δ₁) ^ 2 :=
      mul_le_mul h12 hsq_ge (by norm_num) (by positivity)
    norm_num at h123 ⊢; linarith
  exact ⟨hx_lt_L, hlog20u, hux_ge, h1mxL, hδ₁_tiny, hprod⟩

set_option maxHeartbeats 2400000 in
theorem sec6_inner_count_le
    {d : ℕ} (hd : Nat.ceil (Real.exp (Real.exp (Real.exp (121 * (10 : ℝ) ^ 15)))) ≤ d)
    (c : Fin (d - 1) → ℂ) (A_d : ℂ)
    (hc_ne : ∀ j : Fin (d - 1), c j ≠ 0)
    (hA : ‖A_d‖ = 1)
    (hweak : ∀ j : Fin (d - 1), ‖normalizedEval d c (c j)‖ ≤ ‖c j‖ / (d : ℝ))
    (happrox : ∀ z : ℂ, ‖z‖ ≤ 4 * (4 * Real.exp (8 * (10 : ℝ) ^ 16)) →
      ‖normalizedEval d c z - A_d * (1 - Complex.exp (-z / A_d))‖ ≤
        (10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * (4 * Real.exp (8 * (10 : ℝ) ^ 16))))
    (hclear : ∀ j : Fin (d - 1), 2 * (4 * Real.exp (8 * (10 : ℝ) ^ 16)) < ‖c j‖) :
    ((Finset.univ.filter (fun j : Fin (d - 1) => ‖c j‖ < (d : ℝ) / 2)).card : ℝ) ≤
      (10 : ℝ)⁻¹ ^ 40 * (d : ℝ) ∧
    ∃ K : Finset (Fin (d - 1)),
      (∀ j ∈ K, ‖normalizedEval d c (c j) - A_d‖ < Real.exp (-100) ∧ (1 - Real.exp (-100)) * (d : ℝ) < ‖c j‖) ∧
      (1 - (10 : ℝ)⁻¹ ^ 40) * (d : ℝ) ≤ (K.card : ℝ) := by
  have hd_ge2 : 2 ≤ d := by
    have h1 : (2 : ℝ) ≤ Real.exp (Real.exp (Real.exp (121 * (10 : ℝ) ^ 15))) := by
      have ha : (1 : ℝ) ≤ 121 * (10 : ℝ) ^ 15 := by norm_num
      have hb : (2 : ℝ) ≤ Real.exp (121 * (10 : ℝ) ^ 15) := by linarith [Real.add_one_le_exp (121 * (10 : ℝ) ^ 15)]
      have hc : (2 : ℝ) ≤ Real.exp (Real.exp (121 * (10 : ℝ) ^ 15)) := by linarith [Real.add_one_le_exp (Real.exp (121 * (10 : ℝ) ^ 15))]
      linarith [Real.add_one_le_exp (Real.exp (Real.exp (121 * (10 : ℝ) ^ 15)))]
    have h2R : (2 : ℝ) ≤ (Nat.ceil (Real.exp (Real.exp (Real.exp (121 * (10 : ℝ) ^ 15)))) : ℝ) :=
      h1.trans (Nat.le_ceil _)
    have h2 : 2 ≤ Nat.ceil (Real.exp (Real.exp (Real.exp (121 * (10 : ℝ) ^ 15)))) := by exact_mod_cast h2R
    omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA_ne : A_d ≠ 0 := by intro h; rw [h, norm_zero] at hA; norm_num at hA
  let P : ℂ[X] := criticalPolynomial c
  have hP_norm : IsNormalized d P := normalized_criticalPolynomial hd_ge2 c hc_ne
  have hP_eval : ∀ z : ℂ, P.eval z = normalizedEval d c z := eval_criticalPolynomial hd_ge2 c
  have hP_weak : ∀ j : Fin (d - 1), ‖P.eval (c j)‖ ≤ ‖c j‖ / (d : ℝ) := fun j => by
    rw [hP_eval]; exact hweak j
  set S' : ℝ := 4 * Real.exp (8 * (10 : ℝ) ^ 16)
  have hS'_ge : 100 ≤ S' := by
    dsimp [S']
    have := Real.add_one_le_exp (8 * (10 : ℝ) ^ 16)
    linarith
  have hS'_pos : 0 < S' := by linarith
  have hP_approx : ∀ z : ℂ, ‖z‖ ≤ 4 * S' →
      ‖P.eval z - A_d * (1 - Complex.exp (-z / A_d))‖ ≤ (10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * S') := fun z hz => by
    rw [hP_eval]; exact happrox z hz
  -- Build contraction tract `Ψ` on `D = B(L, L) ∪ B(0, 1)` where `L = S' / 4 = exp(8e16)`.
  obtain ⟨Ψ, hΨ0, hΨ_diff, hΨ_spec⟩ := exists_contraction_tract hA hP_norm.2.1 hS'_ge hP_approx
  set L : ℝ := S' / 4
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hL_eq : L = Real.exp (8 * (10 : ℝ) ^ 16) := by dsimp [L, S']; ring
  set D : Set ℂ := Metric.ball (L : ℂ) L ∪ Metric.ball (0 : ℂ) 1
  -- Set `S₁ = 100`, `δ₁ = exp(-100)`, `u₁ = 10^50`, `x = 10^50 + 100` (keeping big exponents inside `tract_density_arith`).
  set S₁ : ℝ := 100
  set δ₁ : ℝ := Real.exp (-S₁)
  set u₁ : ℝ := (10 : ℝ) ^ 50
  set x : ℝ := S₁ + u₁
  have hδ₁_pos : 0 < δ₁ := Real.exp_pos _
  have hδ₁_lt : δ₁ < 1 / 100 := by
    dsimp [δ₁, S₁]
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (100 : ℝ) ≠ 0)]
  have hu₁_ge2 : (2 : ℝ) ≤ u₁ := by dsimp [u₁]; norm_num
  have hx_pos : 0 < x := by dsimp [x, S₁]; linarith only [hu₁_ge2]
  obtain ⟨hx_lt_L, hlog20u, hux_ge, h1mxL, hδ₁_tiny, hprod_arith⟩ := tract_density_arith hL_eq
  have hx_lt_2L : x < 2 * L := by linarith only [hx_lt_L, hL_pos]
  -- Uniformize `U := cc(P⁻¹(tangentDisc A_d 1), Ψ 1)` via `exists_tangentDisc_unit_uniformization`.
  have h1_in_BL : (1 : ℂ) ∈ Metric.ball (L : ℂ) L := by
    rw [Metric.mem_ball, dist_eq_norm, show (1 : ℂ) - (L : ℂ) = ((1 - L : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonpos (by linarith)]
    linarith
  have h1_in_D : (1 : ℂ) ∈ D := Or.inl h1_in_BL
  have hΨ_td : ∀ s ∈ Metric.ball (L : ℂ) L, P.eval (Ψ s) ∈ tangentDisc A_d 1 := fun s hs => by
    have hre : 0 < s.re := by
      rw [Metric.mem_ball, dist_eq_norm] at hs
      have hsq : (s.re - L) ^ 2 + s.im ^ 2 < L ^ 2 := by
        have := sq_lt_sq' (by linarith [norm_nonneg (s - (L : ℂ))]) hs
        rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, sub_zero, ← sq, ← sq] at this
      nlinarith only [hsq, sq_nonneg s.im, hL_pos]
    change ‖P.eval (Ψ s) - ((1 : ℝ) : ℂ) * A_d‖ < 1 * ‖A_d‖
    rw [(hΨ_spec s (Or.inl hs)).1, Complex.ofReal_one, one_mul, one_mul, hA]
    have hsub : A_d * (1 - Complex.exp (-s)) - A_d = -(A_d * Complex.exp (-s)) := by ring
    rw [hsub, norm_neg, norm_mul, hA, one_mul, Complex.norm_exp, Complex.neg_re]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hΨ_sub_U : ∀ s ∈ Metric.ball (L : ℂ) L,
      Ψ s ∈ connectedComponentIn (P.eval ⁻¹' tangentDisc A_d 1) (Ψ 1) := by
    have hconn : IsPreconnected (Ψ '' Metric.ball (L : ℂ) L) :=
      (convex_ball (L : ℂ) L).isPreconnected.image Ψ (hΨ_diff.continuousOn.mono Set.subset_union_left)
    have hsub : Ψ '' Metric.ball (L : ℂ) L ⊆ P.eval ⁻¹' tangentDisc A_d 1 := by
      rintro _ ⟨s, hs, rfl⟩; exact hΨ_td s hs
    have hcc := hconn.subset_connectedComponentIn ⟨1, h1_in_BL, rfl⟩ hsub
    exact fun s hs => hcc ⟨s, hs, rfl⟩
  let loc : ℂ → ℂ := fun w => Ψ (-Complex.log (1 - w / A_d))
  have hlog_in_ball : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2 : ℝ), -Complex.log (1 - w / A_d) ∈ Metric.ball (0 : ℂ) 1 := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    have hwA : ‖w / A_d‖ < 1 / 2 := by rw [norm_div, hA, div_one]; exact hw
    have h1 := Complex.norm_log_one_add_le (z := -(w / A_d)) (by rw [norm_neg]; linarith)
    rw [norm_neg] at h1 ⊢
    have hrew : (1 : ℂ) + -(w / A_d) = 1 - w / A_d := by ring
    rw [hrew] at h1
    have h2 : ‖w / A_d‖ ^ 2 * (1 - ‖w / A_d‖)⁻¹ / 2 ≤ 1 / 4 := by
      have hpos : (1 / 2 : ℝ) ≤ 1 - ‖w / A_d‖ := by linarith
      have hinv : (1 - ‖w / A_d‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have hsq : ‖w / A_d‖ ^ 2 ≤ 1 / 4 := by nlinarith only [hwA, norm_nonneg (w / A_d)]
      nlinarith only [hinv, hsq, sq_nonneg ‖w / A_d‖]
    have htri : ‖Complex.log (1 - w / A_d)‖ ≤ ‖Complex.log (1 - w / A_d) - (-(w / A_d))‖ + ‖-(w / A_d)‖ := by
      calc ‖Complex.log (1 - w / A_d)‖ = ‖(Complex.log (1 - w / A_d) - (-(w / A_d))) + (-(w / A_d))‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    rw [norm_neg] at htri
    linarith
  have hloc_diff : DifferentiableOn ℂ loc (Metric.ball 0 (1 / 2 : ℝ)) := by
    intro w hw
    have hwA : ‖w / A_d‖ < 1 / 2 := by rw [Metric.mem_ball, dist_zero_right] at hw; rw [norm_div, hA, div_one]; exact hw
    have hslit : 1 - w / A_d ∈ Complex.slitPlane := by
      left
      simp only [Complex.sub_re, Complex.one_re]
      linarith [(Complex.abs_re_le_norm (w / A_d)).trans hwA.le, (abs_le.mp ((Complex.abs_re_le_norm (w / A_d)).trans hwA.le)).2]
    have h1 : DifferentiableAt ℂ (fun z => -Complex.log (1 - z / A_d)) w :=
      ((Complex.differentiableAt_log hslit).comp (f := fun z => 1 - z / A_d) w
        ((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.div_const A_d))).neg
    have h2 : DifferentiableAt ℂ Ψ (-Complex.log (1 - w / A_d)) :=
      hΨ_diff.differentiableAt ((isOpen_ball.union isOpen_ball).mem_nhds (Or.inr (hlog_in_ball w hw)))
    exact (h2.comp w h1).differentiableWithinAt
  have hloc0 : loc 0 = 0 := by dsimp [loc]; simp [hΨ0]
  have hloc_inv : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2 : ℝ), P.eval (loc w) = w := fun w hw => by
    have hmem : -Complex.log (1 - w / A_d) ∈ D := Or.inr (hlog_in_ball w hw)
    have hne : 1 - w / A_d ≠ 0 := by
      intro h0
      have h1 : w / A_d = 1 := (sub_eq_zero.mp h0).symm
      have hwA : ‖w / A_d‖ < 1 / 2 := by rw [Metric.mem_ball, dist_zero_right] at hw; rw [norm_div, hA, div_one]; exact hw
      rw [h1, norm_one] at hwA; norm_num at hwA
    dsimp [loc]
    rw [(hΨ_spec _ hmem).1, neg_neg, Complex.exp_log hne]
    field_simp [hA_ne]; ring
  have hloc_in : ∀ t : ℝ, 0 < t → t * ‖A_d‖ < 1 / 2 → t < 2 →
      loc ((t : ℂ) * A_d) ∈ connectedComponentIn (P.eval ⁻¹' tangentDisc A_d 1) (Ψ 1) := by
    intro t ht0 ht1 _
    rw [hA, mul_one] at ht1
    have h1mt : 0 < 1 - t := by linarith
    have hlog_eq : -Complex.log (1 - ((t : ℂ) * A_d) / A_d) = ((-Real.log (1 - t) : ℝ) : ℂ) := by
      rw [mul_div_cancel_right₀ _ hA_ne, show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_log h1mt.le, Complex.ofReal_neg]
    dsimp [loc]; rw [hlog_eq]
    have hs_pos : 0 < -Real.log (1 - t) := neg_pos.mpr (Real.log_neg h1mt (by linarith))
    have hs_lt1 : -Real.log (1 - t) < 1 := by
      have : -Real.log (1 - t) < Real.log 2 := by
        rw [neg_lt, ← Real.log_inv]; exact Real.log_lt_log (by norm_num) (by linarith)
      linarith [Real.log_two_lt_d9]
    have hmem_BL : ((-Real.log (1 - t) : ℝ) : ℂ) ∈ Metric.ball (L : ℂ) L := by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonpos (by linarith)]
      linarith
    exact hΨ_sub_U _ hmem_BL
  obtain ⟨hU_noHoles, ξ, hξ_diff, hξ_bij, hξ_asymp, hξ_grunsky⟩ :=
    exists_tangentDisc_unit_uniformization hd_ge2 hP_norm (by rw [hA]; exact zero_lt_one)
      (hΨ_td 1 h1_in_BL) (by norm_num : (0 : ℝ) < 1 / 2) hloc_diff hloc0 hloc_inv hloc_in
  set U : Set ℂ := connectedComponentIn (P.eval ⁻¹' tangentDisc A_d 1) (Ψ 1)
  -- Define `Y := Ψ x`, `V := cc(P⁻¹(ball A_d δ₁), Y)`, Riemann map `φ_V : V → 𝔻`, `ψ_V : 𝔻 → V`!
  have hx_BL : (x : ℂ) ∈ Metric.ball (L : ℂ) L := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonpos (by linarith)]
    linarith
  set Y : ℂ := Ψ (x : ℂ)
  have hPY_sub : P.eval Y - A_d = -(A_d * ((Real.exp (-x) : ℝ) : ℂ)) := by
    dsimp [Y]
    rw [(hΨ_spec (x : ℂ) (Or.inl hx_BL)).1, ← Complex.ofReal_neg, Complex.ofReal_exp]
    ring
  have hPY_norm : ‖P.eval Y - A_d‖ = Real.exp (-x) := by
    rw [hPY_sub, norm_neg, norm_mul, hA, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hPY_in_V : ‖P.eval Y - A_d‖ < δ₁ := by
    rw [hPY_norm]; dsimp [δ₁, x]; exact Real.exp_lt_exp.mpr (by dsimp [u₁]; linarith)
  set V : Set ℂ := connectedComponentIn (P.eval ⁻¹' Metric.ball A_d δ₁) Y
  have hY_in_V : Y ∈ V := mem_connectedComponentIn (by simpa [Metric.mem_ball, dist_eq_norm] using hPY_in_V)
  have hV_sub_U : V ⊆ U := by
    have hsub : P.eval ⁻¹' Metric.ball A_d δ₁ ⊆ P.eval ⁻¹' tangentDisc A_d 1 := fun z hz => by
      change ‖P.eval z - ((1 : ℝ) : ℂ) * A_d‖ < 1 * ‖A_d‖
      rw [Complex.ofReal_one, one_mul, one_mul, hA]
      have hz1 : ‖P.eval z - A_d‖ < δ₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      linarith
    have hYU : Y ∈ connectedComponentIn (P.eval ⁻¹' tangentDisc A_d 1) (Ψ 1) := hΨ_sub_U (x : ℂ) hx_BL
    have hU_eq : connectedComponentIn (P.eval ⁻¹' tangentDisc A_d 1) Y = U :=
      (connectedComponentIn_eq hYU).symm
    have hV_conn : IsPreconnected V := isPreconnected_connectedComponentIn
    have hV_pre : V ⊆ P.eval ⁻¹' tangentDisc A_d 1 := (connectedComponentIn_subset _ _).trans hsub
    rw [← hU_eq]
    exact hV_conn.subset_connectedComponentIn hY_in_V hV_pre
  have hV_eq_sublevel : V = connectedComponentIn {z : ℂ | ‖P.eval z - A_d‖ < δ₁} Y := by
    dsimp only [V]
    congr 1; ext z; simp [Metric.mem_ball, dist_eq_norm]
  have hV_noHoles : HasNoHoles V := by
    rw [hV_eq_sublevel]
    exact hasNoHoles_polySublevel_component P A_d δ₁ (by rw [hP_norm.1]; omega) hPY_in_V
  -- `V ≠ univ` since `0 ∉ V` (`P 0 = 0`, `‖0 - A_d‖ = 1 > δ₁`)!
  have hV_ne_univ : V ≠ Set.univ := fun huniv => by
    have h0V : (0 : ℂ) ∈ V := huniv ▸ Set.mem_univ 0
    have h0b := connectedComponentIn_subset _ _ h0V
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, hP_norm.2.1, zero_sub, norm_neg, hA] at h0b
    linarith
  obtain ⟨φ_V, ψ_V, hφV_diff, hψV_diff, hφV_bij, hψV_bij, hψφ, hφψ, hφV_Y0, _, _⟩ :=
    riemann_mapping_of_hasSqrt (isAnalyticallySimplyConnected_of_hasNoHoles hV_noHoles) hV_ne_univ hY_in_V
  have hψV_0 : ψ_V 0 = Y := by rw [← hφV_Y0]; exact hψφ Y hY_in_V
  -- Build `B(ζ) := (P (ψ_V ζ) - A_d) / δ₁ : 𝔻 → 𝔻` and prove `B` is zero-free on `|ζ| ≤ 1/2` via Koebe growth!
  let B : ℂ → ℂ := fun ζ => (P.eval (ψ_V ζ) - A_d) / (δ₁ : ℂ)
  have hB_diff : DifferentiableOn ℂ B (Metric.ball 0 1) := fun ζ hζ =>
    (((P.differentiableAt.comp_differentiableWithinAt ζ (hψV_diff ζ hζ)).sub (differentiableWithinAt_const _)).div_const _)
  have hB_maps : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖B ζ‖ < 1 := fun ζ hζ => by
    dsimp [B]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hδ₁_pos.le, div_lt_one hδ₁_pos]
    have hzV : ψ_V ζ ∈ V := hψV_bij.mapsTo hζ
    simpa [Metric.mem_ball, dist_eq_norm] using connectedComponentIn_subset _ _ hzV
  have hB0_val : B 0 = -(A_d * ((Real.exp (-u₁) : ℝ) : ℂ)) := by
    dsimp [B]; rw [hψV_0, hPY_sub]
    have hδ_ne : (δ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ₁_pos.ne'
    have hexp_div : ((Real.exp (-x) : ℝ) : ℂ) / (δ₁ : ℂ) = ((Real.exp (-u₁) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div]; congr 1
      dsimp [δ₁, x]; rw [← Real.exp_sub]; congr 1; ring
    rw [neg_div, mul_div_assoc, hexp_div]
  have hB0_norm : ‖B 0‖ = Real.exp (-u₁) := by
    rw [hB0_val, norm_neg, norm_mul, hA, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  -- Bound `‖deriv P Y‖ ≥ (1/2) * exp(-x)` using `cauchy_deriv_bound_on_ball` on `E`!
  let E : ℂ → ℂ := fun z => P.eval z - A_d * (1 - Complex.exp (-z / A_d))
  have hE_diff : Differentiable ℂ E :=
    P.differentiable.sub (differentiable_const _ |>.mul
      ((differentiable_const _).sub (Complex.differentiable_exp.comp
        (differentiable_id.neg.div_const A_d))))
  have hE'_Y : ‖P.derivative.eval Y - Complex.exp (-Y / A_d)‖ ≤ (10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * S') / S' := by
    have hY_le : ‖Y‖ ≤ 3 * S' := (hΨ_spec (x : ℂ) (Or.inl hx_BL)).2.2.trans (by linarith)
    have hEq : deriv E Y = P.derivative.eval Y - Complex.exp (-Y / A_d) := by
      have h1 := P.hasDerivAt Y
      have h2 : HasDerivAt (fun w : ℂ => -w / A_d) (-(1 / A_d)) Y :=
        ((hasDerivAt_id Y).neg.div_const A_d).congr_deriv (by ring)
      have h3 : HasDerivAt (fun w : ℂ => A_d * (1 - Complex.exp (-w / A_d))) (Complex.exp (-Y / A_d)) Y := by
        have he := (Complex.hasDerivAt_exp (-Y / A_d)).comp Y h2
        exact (((hasDerivAt_const Y (1 : ℂ)).sub he).const_mul A_d).congr_deriv (by field_simp [hA_ne]; ring)
      exact (h1.sub h3).deriv
    rw [← hEq]
    exact cauchy_deriv_bound_on_ball hE_diff hS'_pos (by positivity)
      (fun w hw => hP_approx w (by linarith)) hY_le
  have hPY'_lo : (1 / 2 : ℝ) * Real.exp (-x) ≤ ‖P.derivative.eval Y‖ := by
    have hY_close := (hΨ_spec (x : ℂ) (Or.inl hx_BL)).2.1
    have hre_diff : |(-Y / A_d).re - (-x)| ≤ Real.exp (-S') := by
      have h1 : -Y / A_d - (-(x : ℂ)) = -((Y - A_d * (x : ℂ)) / A_d) := by field_simp [hA_ne]; ring
      have h2 : |(-Y / A_d).re - (-x)| = |(-Y / A_d - (-(x : ℂ))).re| := by simp
      rw [h2, h1]
      calc |(-((Y - A_d * (x : ℂ)) / A_d)).re| ≤ ‖-((Y - A_d * (x : ℂ)) / A_d)‖ := Complex.abs_re_le_norm _
        _ = ‖Y - A_d * (x : ℂ)‖ := by rw [norm_neg, norm_div, hA, div_one]
        _ ≤ Real.exp (-S') := hY_close
    have hexp_lo : (3 / 4 : ℝ) * Real.exp (-x) ≤ ‖Complex.exp (-Y / A_d)‖ := by
      rw [Complex.norm_exp]
      have hre : -x - Real.exp (-S') ≤ (-Y / A_d).re := by linarith [(abs_le.mp hre_diff).1]
      have h34 : (3 / 4 : ℝ) ≤ Real.exp (-Real.exp (-S')) := by
        have h1 : Real.exp (-S') ≤ 1 / 4 := by
          have : Real.exp (-S') ≤ Real.exp (-100) := Real.exp_le_exp.mpr (by linarith)
          have h2 : Real.exp (-100) < 1 / 4 := by
            rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
            linarith [Real.add_one_lt_exp (by norm_num : (100 : ℝ) ≠ 0)]
          linarith
        linarith [Real.add_one_le_exp (-Real.exp (-S'))]
      calc (3 / 4 : ℝ) * Real.exp (-x) ≤ Real.exp (-Real.exp (-S')) * Real.exp (-x) :=
            mul_le_mul_of_nonneg_right h34 (Real.exp_pos _).le
        _ = Real.exp (-x - Real.exp (-S')) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-Y / A_d).re := Real.exp_le_exp.mpr hre
    have herr_le : ‖P.derivative.eval Y - Complex.exp (-Y / A_d)‖ ≤ (1 / 4 : ℝ) * Real.exp (-x) := by
      calc ‖P.derivative.eval Y - Complex.exp (-Y / A_d)‖
          ≤ (10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * S') / S' := hE'_Y
        _ ≤ (1 / 4 : ℝ) * Real.exp (-4 * S') := by
            have : (10 : ℝ)⁻¹ ^ 6 / S' ≤ 1 / 4 := by rw [div_le_iff₀ hS'_pos]; norm_num; linarith
            calc (10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * S') / S'
                = ((10 : ℝ)⁻¹ ^ 6 / S') * Real.exp (-4 * S') := by ring
              _ ≤ (1 / 4 : ℝ) * Real.exp (-4 * S') := mul_le_mul_of_nonneg_right this (by positivity)
        _ ≤ (1 / 4 : ℝ) * Real.exp (-x) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact Real.exp_le_exp.mpr (by dsimp [L] at hx_lt_L; linarith)
    have htri : ‖Complex.exp (-Y / A_d)‖ - ‖P.derivative.eval Y - Complex.exp (-Y / A_d)‖ ≤ ‖P.derivative.eval Y‖ := by
      have := norm_sub_norm_le (Complex.exp (-Y / A_d)) (P.derivative.eval Y)
      rw [norm_sub_rev] at this; linarith
    linarith
  have hPY'_ne : P.derivative.eval Y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hPY'_lo)
  have hPY'_hi : ‖P.derivative.eval Y‖ ≤ 3 * Real.exp (-x) := by
    have hY_close := (hΨ_spec (x : ℂ) (Or.inl hx_BL)).2.1
    have hre_diff : |(-Y / A_d).re - (-x)| ≤ Real.exp (-S') := by
      have h1 : -Y / A_d - (-(x : ℂ)) = -((Y - A_d * (x : ℂ)) / A_d) := by field_simp [hA_ne]; ring
      have h2 : |(-Y / A_d).re - (-x)| = |(-Y / A_d - (-(x : ℂ))).re| := by simp
      rw [h2, h1]
      calc |(-((Y - A_d * (x : ℂ)) / A_d)).re| ≤ ‖-((Y - A_d * (x : ℂ)) / A_d)‖ := Complex.abs_re_le_norm _
        _ = ‖Y - A_d * (x : ℂ)‖ := by rw [norm_neg, norm_div, hA, div_one]
        _ ≤ Real.exp (-S') := hY_close
    have hexp_hi : ‖Complex.exp (-Y / A_d)‖ ≤ 2 * Real.exp (-x) := by
      rw [Complex.norm_exp]
      have hre : (-Y / A_d).re ≤ -x + Real.exp (-S') := by linarith [(abs_le.mp hre_diff).2]
      have hle2 : Real.exp (Real.exp (-S')) ≤ 2 := by
        have h1 : Real.exp (-S') ≤ 1 / 4 := by
          have : Real.exp (-S') ≤ Real.exp (-100) := Real.exp_le_exp.mpr (by linarith)
          have h2 : Real.exp (-100) < 1 / 4 := by
            rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
            linarith [Real.add_one_lt_exp (by norm_num : (100 : ℝ) ≠ 0)]
          linarith
        have hsq : (Real.exp (Real.exp (-S'))) ^ 2 ≤ (2 : ℝ) ^ 2 := by
          rw [← Real.exp_nat_mul]
          calc Real.exp ((2 : ℕ) * Real.exp (-S')) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num; linarith)
            _ ≤ (2 : ℝ) ^ 2 := by linarith [Real.exp_one_lt_d9]
        nlinarith only [hsq, Real.exp_pos (Real.exp (-S'))]
      calc Real.exp (-Y / A_d).re ≤ Real.exp (-x + Real.exp (-S')) := Real.exp_le_exp.mpr hre
        _ = Real.exp (-x) * Real.exp (Real.exp (-S')) := Real.exp_add _ _
        _ ≤ Real.exp (-x) * 2 := mul_le_mul_of_nonneg_left hle2 (Real.exp_pos _).le
        _ = 2 * Real.exp (-x) := mul_comm _ _
    have herr_le : ‖P.derivative.eval Y - Complex.exp (-Y / A_d)‖ ≤ Real.exp (-x) := by
      calc ‖P.derivative.eval Y - Complex.exp (-Y / A_d)‖
          ≤ (10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * S') / S' := hE'_Y
        _ ≤ Real.exp (-4 * S') := by
            have : (10 : ℝ)⁻¹ ^ 6 / S' ≤ 1 := by rw [div_le_one hS'_pos]; norm_num; linarith
            calc (10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * S') / S'
                = ((10 : ℝ)⁻¹ ^ 6 / S') * Real.exp (-4 * S') := by ring
              _ ≤ 1 * Real.exp (-4 * S') := mul_le_mul_of_nonneg_right this (by positivity)
              _ = Real.exp (-4 * S') := one_mul _
        _ ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by dsimp [L] at hx_lt_L; linarith)
    calc ‖P.derivative.eval Y‖ = ‖(P.derivative.eval Y - Complex.exp (-Y / A_d)) + Complex.exp (-Y / A_d)‖ := by ring_nf
      _ ≤ ‖P.derivative.eval Y - Complex.exp (-Y / A_d)‖ + ‖Complex.exp (-Y / A_d)‖ := norm_add_le _ _
      _ ≤ 3 * Real.exp (-x) := by linarith
  -- Chain rule for `deriv B 0 = P'(Y) * deriv ψ_V 0 / δ₁`:
  have hB'_0 : deriv B 0 = P.derivative.eval Y * deriv ψ_V 0 / (δ₁ : ℂ) := by
    have hψ0_da : DifferentiableAt ℂ ψ_V 0 := hψV_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hc : HasDerivAt B (P.derivative.eval Y * deriv ψ_V 0 / (δ₁ : ℂ)) 0 := by
      have hψ0 : HasDerivAt ψ_V (deriv ψ_V 0) 0 := hψ0_da.hasDerivAt
      have hP0 : HasDerivAt (fun z => P.eval z) (P.derivative.eval (ψ_V 0)) (ψ_V 0) := P.hasDerivAt (ψ_V 0)
      have h1 := (hP0.comp 0 hψ0).sub_const A_d
      rw [hψV_0] at h1
      exact h1.div_const (δ₁ : ℂ)
    exact hc.deriv
  -- Linear bound `‖deriv ψ_V 0‖ ≤ 4 * (u₁ + 1)` via Koebe 1/4 + `Ψ S₁ ∉ V`!
  have hψV'_ne : deriv ψ_V 0 ≠ 0 :=
    deriv_ne_zero_of_injOn isOpen_ball hψV_diff hψV_bij.injOn 0 (mem_ball_self zero_lt_one)
  have hψV'_le : ‖deriv ψ_V 0‖ ≤ 4 * (u₁ + 1) := by
    have hS₁_BL : (S₁ : ℂ) ∈ Metric.ball (L : ℂ) L := by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonpos (by dsimp [S₁]; linarith)]
      dsimp [S₁]; linarith
    have hΨS₁_notV : Ψ (S₁ : ℂ) ∉ V := by
      intro hmem
      have hb : ‖P.eval (Ψ (S₁ : ℂ)) - A_d‖ < δ₁ := by
        simpa [Metric.mem_ball, dist_eq_norm] using connectedComponentIn_subset _ _ hmem
      rw [(hΨ_spec (S₁ : ℂ) (Or.inl hS₁_BL)).1] at hb
      have hsub : A_d * (1 - Complex.exp (-(S₁ : ℂ))) - A_d = -(A_d * Complex.exp (-(S₁ : ℂ))) := by ring
      rw [hsub, norm_neg, norm_mul, hA, one_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re] at hb
      exact lt_irrefl _ hb
    let g_sc : ℂ → ℂ := fun w => (ψ_V w - Y) / deriv ψ_V 0
    have hg_an : AnalyticOnNhd ℂ g_sc (Metric.ball 0 1) :=
      ((hψV_diff.sub (differentiableOn_const Y)).div_const (deriv ψ_V 0)).analyticOnNhd isOpen_ball
    have hg_inj : Set.InjOn g_sc (Metric.ball 0 1) := fun w₁ hw₁ w₂ hw₂ heq => by
      dsimp [g_sc] at heq
      have h1 := (div_left_inj₀ hψV'_ne).mp heq
      exact hψV_bij.injOn hw₁ hw₂ (sub_left_inj.mp h1)
    have hg0 : g_sc 0 = 0 := by dsimp [g_sc]; rw [hψV_0, sub_self, zero_div]
    have hg'0 : deriv g_sc 0 = 1 := by
      have hψ0_da := hψV_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      have hd0 : HasDerivAt g_sc (deriv ψ_V 0 / deriv ψ_V 0) 0 :=
        (hψ0_da.hasDerivAt.sub_const Y).div_const (deriv ψ_V 0)
      rw [hd0.deriv, div_self hψV'_ne]
    have hk4 := DUKSB.koebe_quarter hg_an hg_inj hg0 hg'0
    have hdist_ge : (1 / 4 : ℝ) * ‖deriv ψ_V 0‖ ≤ ‖Ψ (S₁ : ℂ) - Y‖ := by
      by_contra hlt
      push_neg at hlt
      have hw_mem : (Ψ (S₁ : ℂ) - Y) / deriv ψ_V 0 ∈ Metric.ball (0 : ℂ) ((1 : ℝ) / 4) := by
        rw [Metric.mem_ball, dist_zero_right, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hψV'_ne)]
        linarith
      obtain ⟨ζ, hζ, hζ_eq⟩ := hk4 hw_mem
      dsimp [g_sc] at hζ_eq
      have hψ_eq : ψ_V ζ = Ψ (S₁ : ℂ) := sub_left_inj.mp ((div_left_inj₀ hψV'_ne).mp hζ_eq)
      exact hΨS₁_notV (hψ_eq ▸ hψV_bij.mapsTo hζ)
    have hdist_le : ‖Ψ (S₁ : ℂ) - Y‖ ≤ u₁ + 1 := by
      have h1 := (hΨ_spec (S₁ : ℂ) (Or.inl hS₁_BL)).2.1
      have h2 := (hΨ_spec (x : ℂ) (Or.inl hx_BL)).2.1
      have hsplit : Ψ (S₁ : ℂ) - Y = (Ψ (S₁ : ℂ) - A_d * (S₁ : ℂ)) - (Y - A_d * (x : ℂ)) - A_d * ((u₁ : ℝ) : ℂ) := by
        dsimp [x]; push_cast; ring
      have htri : ‖Ψ (S₁ : ℂ) - Y‖ ≤ ‖Ψ (S₁ : ℂ) - A_d * (S₁ : ℂ)‖ + ‖Y - A_d * (x : ℂ)‖ + ‖A_d * ((u₁ : ℝ) : ℂ)‖ := by
        rw [hsplit]
        calc ‖(Ψ (S₁ : ℂ) - A_d * (S₁ : ℂ)) - (Y - A_d * (x : ℂ)) - A_d * ((u₁ : ℝ) : ℂ)‖
            ≤ ‖(Ψ (S₁ : ℂ) - A_d * (S₁ : ℂ)) - (Y - A_d * (x : ℂ))‖ + ‖A_d * ((u₁ : ℝ) : ℂ)‖ := norm_sub_le _ _
          _ ≤ ‖Ψ (S₁ : ℂ) - A_d * (S₁ : ℂ)‖ + ‖Y - A_d * (x : ℂ)‖ + ‖A_d * ((u₁ : ℝ) : ℂ)‖ := add_le_add (norm_sub_le _ _) le_rfl
      have hAu : ‖A_d * ((u₁ : ℝ) : ℂ)‖ = u₁ := by
        rw [norm_mul, hA, one_mul, Complex.norm_real, Real.norm_of_nonneg (by dsimp [u₁]; positivity)]
      have heS : Real.exp (-S') ≤ 1 / 2 := by
        have : Real.exp (-S') ≤ Real.exp (-100) := Real.exp_le_exp.mpr (by linarith)
        have h2' : Real.exp (-100) < 1 / 2 := by
          rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith [Real.add_one_lt_exp (by norm_num : (100 : ℝ) ≠ 0)]
        linarith
      linarith
    linarith
  have hB'_sharp : ‖deriv B 0‖ ≤ 13 * u₁ * Real.exp (-u₁) := by
    rw [hB'_0, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ₁_pos.le]
    have hmul : ‖P.derivative.eval Y‖ * ‖deriv ψ_V 0‖ ≤ 3 * Real.exp (-x) * (4 * (u₁ + 1)) :=
      mul_le_mul hPY'_hi hψV'_le (norm_nonneg _) (by positivity)
    have hdiv : 3 * Real.exp (-x) * (4 * (u₁ + 1)) / δ₁ = 12 * (u₁ + 1) * Real.exp (-u₁) := by
      dsimp [δ₁, x]
      rw [show 3 * Real.exp (-(S₁ + u₁)) * (4 * (u₁ + 1)) / Real.exp (-S₁) =
        12 * (u₁ + 1) * (Real.exp (-(S₁ + u₁)) / Real.exp (-S₁)) by ring, ← Real.exp_sub]
      congr 2; ring
    have h1 : ‖P.derivative.eval Y‖ * ‖deriv ψ_V 0‖ / δ₁ ≤ 12 * (u₁ + 1) * Real.exp (-u₁) :=
      (div_le_div_of_nonneg_right hmul hδ₁_pos.le).trans_eq hdiv
    have h2 : 12 * (u₁ + 1) ≤ 13 * u₁ := by dsimp [u₁]; norm_num
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
  -- Apply `blaschke_hyperbolic_deriv_le_green_sum` at `Y`!
  set K₁ : Multiset ℂ := (criticalCopies P).filter (fun z => z ∈ V)
  let u_green : ℂ → ℝ := fun z =>
    (K₁.map (fun c_k => -Real.log ‖(ξ z - ξ c_k) / (ξ z + star (ξ c_k))‖)).sum
  have hblaschke := blaschke_hyperbolic_deriv_le_green_sum hd_ge2 hP_norm hδ₁_pos hPY_in_V
    hV_sub_U hξ_diff hξ_bij.injOn (fun z hz => hξ_bij.mapsTo hz)
    hφV_diff hψV_diff hφV_bij hψV_bij hψφ hφψ hY_in_V hPY'_ne
  -- Identify `β = ‖deriv B 0‖ / (1 - ‖B 0‖ ^ 2)`!
  have hderiv_inv : deriv ψ_V 0 * deriv φ_V Y = 1 := by
    have hψ0_da := hψV_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hφY_da := hφV_diff.differentiableAt (hV_noHoles.1.mem_nhds hY_in_V)
    have hφ0 : HasDerivAt φ_V (deriv φ_V (ψ_V 0)) (ψ_V 0) := by rw [hψV_0]; exact hφY_da.hasDerivAt
    have hcomp : HasDerivAt (fun ζ => φ_V (ψ_V ζ)) (deriv φ_V Y * deriv ψ_V 0) 0 := by
      have h := hφ0.comp 0 hψ0_da.hasDerivAt; rwa [hψV_0] at h
    have hid : id =ᶠ[𝓝 0] (fun ζ => φ_V (ψ_V ζ)) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) (fun ζ hζ => (hφψ ζ hζ).symm)
    have h1 := (hcomp.congr_of_eventuallyEq hid).unique (hasDerivAt_id 0)
    rw [mul_comm]; exact h1
  have hφY'_ne : deriv φ_V Y ≠ 0 := right_ne_zero_of_mul_eq_one hderiv_inv
  have hψV'_norm : ‖deriv ψ_V 0‖ = ‖deriv φ_V Y‖⁻¹ := by
    have h1 := congrArg norm hderiv_inv
    rw [norm_mul, norm_one] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hβ_eq : (1 - ‖φ_V Y‖ ^ 2) * ‖P.derivative.eval Y‖ /
      (δ₁ * ‖deriv φ_V Y‖ * (1 - ‖(P.eval Y - A_d) / (δ₁ : ℂ)‖ ^ 2)) =
      ‖deriv B 0‖ / (1 - Real.exp (-u₁) ^ 2) := by
    rw [hφV_Y0, norm_zero, sq, mul_zero, sub_zero, one_mul]
    have hB0_eq : ‖(P.eval Y - A_d) / (δ₁ : ℂ)‖ = Real.exp (-u₁) := by
      simpa [B, hψV_0] using hB0_norm
    rw [hB0_eq, hB'_0, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ₁_pos.le, hψV'_norm]
    have h1 : 0 < δ₁ := hδ₁_pos
    have h2 : 0 < ‖deriv φ_V Y‖ := norm_pos_iff.mpr hφY'_ne
    have h3 : 1 - Real.exp (-u₁) ^ 2 ≠ 0 := by
      have hlt1 : Real.exp (-u₁) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hu₁_ge2])
      nlinarith only [hlt1, Real.exp_pos (-u₁)]
    field_simp [h1.ne', h2.ne', h3]
  have huY_lower : u₁ - Real.log (20 * u₁) ≤ u_green Y := by
    have h1 : -Real.log (‖deriv B 0‖ / (1 - Real.exp (-u₁) ^ 2)) ≤ u_green Y := by
      simpa only [hβ_eq] using hblaschke
    have hB'_pos : 0 < ‖deriv B 0‖ := by
      rw [hB'_0, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ₁_pos.le]
      exact div_pos (mul_pos (norm_pos_iff.mpr hPY'_ne) (norm_pos_iff.mpr hψV'_ne)) hδ₁_pos
    have hden_ge : (2 / 3 : ℝ) ≤ 1 - Real.exp (-u₁) ^ 2 := by
      have hlt : Real.exp (-u₁) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have h2e : (2 : ℝ) ≤ Real.exp u₁ := by
          have := Real.add_one_le_exp u₁
          exact le_trans (by norm_num : (2 : ℝ) ≤ 2 + 1) (le_trans (add_le_add hu₁_ge2 le_rfl) this)
        rw [show ((1 / 2 : ℝ)⁻¹) = 2 by norm_num]; exact h2e
      have hsq : Real.exp (-u₁) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hlt 2
      have hsub : 1 - (1 / 2 : ℝ) ^ 2 ≤ 1 - Real.exp (-u₁) ^ 2 := sub_le_sub_left hsq 1
      exact le_trans (by norm_num : (2 / 3 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ 2) hsub
    have hden_pos : 0 < 1 - Real.exp (-u₁) ^ 2 := lt_of_lt_of_le (by norm_num) hden_ge
    have hratio : ‖deriv B 0‖ / (1 - Real.exp (-u₁) ^ 2) ≤ 20 * u₁ * Real.exp (-u₁) := by
      rw [div_le_iff₀ hden_pos]
      have hpos : 0 ≤ u₁ * Real.exp (-u₁) := mul_nonneg (le_trans (by norm_num) hu₁_ge2) (Real.exp_pos _).le
      calc ‖deriv B 0‖ ≤ 13 * u₁ * Real.exp (-u₁) := hB'_sharp
        _ = 13 * (u₁ * Real.exp (-u₁)) := by ring
        _ ≤ (20 * (2 / 3 : ℝ)) * (u₁ * Real.exp (-u₁)) :=
            mul_le_mul_of_nonneg_right (by norm_num) hpos
        _ ≤ (20 * (1 - Real.exp (-u₁) ^ 2)) * (u₁ * Real.exp (-u₁)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hden_ge (by norm_num)) hpos
        _ = 20 * u₁ * Real.exp (-u₁) * (1 - Real.exp (-u₁) ^ 2) := by ring
    have hlog_le : Real.log (‖deriv B 0‖ / (1 - Real.exp (-u₁) ^ 2)) ≤ Real.log (20 * u₁) - u₁ := by
      have h20_pos : 0 < 20 * u₁ := mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) hu₁_ge2)
      calc Real.log (‖deriv B 0‖ / (1 - Real.exp (-u₁) ^ 2))
          ≤ Real.log (20 * u₁ * Real.exp (-u₁)) := Real.log_le_log (div_pos hB'_pos hden_pos) hratio
        _ = Real.log (20 * u₁) + Real.log (Real.exp (-u₁)) := Real.log_mul h20_pos.ne' (Real.exp_pos _).ne'
        _ = Real.log (20 * u₁) - u₁ := by rw [Real.log_exp]; ring
    exact le_trans (by have := neg_le_neg hlog_le; rw [neg_sub] at this; exact this) h1
  -- Apply `harnack_tangent_disc_origin` to `u_green (Ψ s)` on `Metric.ball (L : ℂ) L`!
  have hΨ_avoids_K : ∀ s ∈ Metric.ball (L : ℂ) L, ∀ ck ∈ K₁, Ψ s ≠ ck := by
    intro s hs ck hck heq
    have hck_crit : ck ∈ criticalCopies P := (Multiset.mem_filter.mp hck).1
    rw [criticalCopies_criticalPolynomial c hc_ne] at hck_crit
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hck_crit
    have h1 := (hΨ_spec s (Or.inl hs)).2.2
    have h2 := hclear j
    rw [heq] at h1; linarith
  set h'0 : ℝ := (K₁.map (fun ck => 2 * (ξ ck).re)).sum
  have hharnack : (1 - x / (2 * L)) * (u_green Y / x) ≤ h'0 := by
    by_cases hK0 : K₁ = 0
    · simp [u_green, h'0, hK0]
    · obtain ⟨lK, hlK⟩ := Quotient.exists_rep K₁
      have hlK_mem : ∀ ck ∈ lK, ck ∈ K₁ := fun ck h => hlK ▸ Multiset.mem_coe.mpr h
      have hex_log : ∀ ck ∈ K₁, ∃ Hc : ℂ → ℂ,
          DifferentiableOn ℂ Hc (Metric.ball (L : ℂ) L) ∧
          ∀ s ∈ Metric.ball (L : ℂ) L,
            (Hc s).re = -Real.log ‖(ξ (Ψ s) - ξ ck) / (ξ (Ψ s) + star (ξ ck))‖ := by
        intro ck hck
        have hckU : ck ∈ U := hV_sub_U (Multiset.mem_filter.mp hck).2
        have hck_re : 0 < (ξ ck).re := hξ_bij.mapsTo hckU
        let q : ℂ → ℂ := fun s => (ξ (Ψ s) - ξ ck) / (ξ (Ψ s) + star (ξ ck))
        have hq_diff : DifferentiableOn ℂ q (Metric.ball (L : ℂ) L) := fun s hs => by
          have hsU : Ψ s ∈ U := hΨ_sub_U s hs
          have hξΨ_d : DifferentiableAt ℂ (fun w => ξ (Ψ w)) s :=
            (hξ_diff.differentiableAt (hU_noHoles.1.mem_nhds hsU)).comp s
              (hΨ_diff.differentiableAt ((isOpen_ball.union isOpen_ball).mem_nhds (Or.inl hs)))
          have hden : ξ (Ψ s) + star (ξ ck) ≠ 0 := fun h0 => by
            have hre := congrArg Complex.re h0; simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre
            have h1 : 0 < (ξ (Ψ s)).re := hξ_bij.mapsTo hsU
            linarith only [hre, h1, hck_re]
          exact ((hξΨ_d.sub (differentiableAt_const _)).div (hξΨ_d.add (differentiableAt_const _)) hden).differentiableWithinAt
        have hq_nz : ∀ s ∈ Metric.ball (L : ℂ) L, q s ≠ 0 := fun s hs => by
          have hsU : Ψ s ∈ U := hΨ_sub_U s hs
          have hnum : ξ (Ψ s) - ξ ck ≠ 0 := sub_ne_zero.mpr fun h0 =>
            hΨ_avoids_K s hs ck hck (hξ_bij.injOn hsU hckU h0)
          have hden : ξ (Ψ s) + star (ξ ck) ≠ 0 := fun h0 => by
            have hre := congrArg Complex.re h0; simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre
            have h1 : 0 < (ξ (Ψ s)).re := hξ_bij.mapsTo hsU
            linarith only [hre, h1, hck_re]
          exact div_ne_zero hnum hden
        obtain ⟨Lc, hLc_diff, _, hLc_exp⟩ :=
          exists_holomorphic_log_on_ball hL_pos (mem_ball_self hL_pos) hq_diff hq_nz
            (Complex.exp_log (hq_nz (L : ℂ) (mem_ball_self hL_pos)))
        refine ⟨fun s => -Lc s, hLc_diff.neg, fun s hs => ?_⟩
        rw [Complex.neg_re]
        have h1 : Real.exp (Lc s).re = ‖q s‖ := by rw [← Complex.norm_exp, hLc_exp s hs]
        rw [← Real.log_exp (Lc s).re, h1]
      let L_of : ℂ → ℂ → ℂ := fun ck s => if h : ck ∈ K₁ then (hex_log ck h).choose s else 0
      let H_ext : ℂ → ℂ := fun s => if 0 < s.re then (lK.map (fun ck => L_of ck s)).sum else 0
      have hBL_re : ∀ s ∈ Metric.ball (L : ℂ) L, 0 < s.re := fun s hs => by
        rw [Metric.mem_ball, dist_eq_norm] at hs
        have hsq : (s.re - L) ^ 2 + s.im ^ 2 < L ^ 2 := by
          have := sq_lt_sq' (by linarith only [hs, norm_nonneg (s - (L : ℂ)), hL_pos]) hs
          rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
            Complex.ofReal_re, Complex.ofReal_im, sub_zero, ← sq, ← sq] at this
        nlinarith only [hsq, sq_nonneg s.im, hL_pos]
      have hH_diff : DifferentiableOn ℂ H_ext (Metric.ball (L : ℂ) L) := by
        have hsum_d : ∀ (l : List ℂ), (∀ ck ∈ l, ck ∈ K₁) →
            DifferentiableOn ℂ (fun s => (l.map (fun ck => L_of ck s)).sum) (Metric.ball (L : ℂ) L) := by
          intro l hl
          induction l with
          | nil => simpa using differentiableOn_const (0 : ℂ)
          | cons ck cs ih =>
            have hck : ck ∈ K₁ := hl ck List.mem_cons_self
            have h1 : DifferentiableOn ℂ (L_of ck) (Metric.ball (L : ℂ) L) := by
              dsimp [L_of]; simp only [dif_pos hck]; exact (hex_log ck hck).choose_spec.1
            change DifferentiableOn ℂ (fun s => L_of ck s + (cs.map (fun ck => L_of ck s)).sum) (Metric.ball (L : ℂ) L)
            exact h1.add (ih (fun c' hc' => hl c' (List.mem_cons_of_mem ck hc')))
        exact (hsum_d lK hlK_mem).congr (fun s hs => if_pos (hBL_re s hs))
      have hH_re : ∀ s ∈ Metric.ball (L : ℂ) L, (H_ext s).re = u_green (Ψ s) := fun s hs => by
        dsimp [H_ext]; rw [if_pos (hBL_re s hs)]
        have hsum_re : ∀ (l : List ℂ), (∀ ck ∈ l, ck ∈ K₁) →
            ((l.map (fun ck => L_of ck s)).sum).re =
              (l.map (fun ck => -Real.log ‖(ξ (Ψ s) - ξ ck) / (ξ (Ψ s) + star (ξ ck))‖)).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons ck cs ih =>
            have hck := hl ck List.mem_cons_self
            simp only [List.map_cons, List.sum_cons, Complex.add_re, ih (fun c' hc' => hl c' (List.mem_cons_of_mem ck hc'))]
            congr 1; dsimp [L_of]; rw [dif_pos hck]; exact (hex_log ck hck).choose_spec.2 s hs
        rw [hsum_re lK hlK_mem]; dsimp [u_green]; rw [← hlK]; rfl
      have hH_pos : ∀ s ∈ Metric.ball (L : ℂ) L, 0 < (H_ext s).re := fun s hs => by
        rw [hH_re s hs]
        have hterm : ∀ ck ∈ K₁, 0 < -Real.log ‖(ξ (Ψ s) - ξ ck) / (ξ (Ψ s) + star (ξ ck))‖ := fun ck hck => by
          have hckU : ck ∈ U := hV_sub_U (Multiset.mem_filter.mp hck).2
          have ha_re : 0 < (ξ (Ψ s)).re := hξ_bij.mapsTo (hΨ_sub_U s hs)
          have hb_re : 0 < (ξ ck).re := hξ_bij.mapsTo hckU
          have hden : ξ (Ψ s) + star (ξ ck) ≠ 0 := fun h0 => by
            have := congrArg Complex.re h0; simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at this; linarith
          have hnum : ξ (Ψ s) - ξ ck ≠ 0 := sub_ne_zero.mpr fun h0 =>
            hΨ_avoids_K s hs ck hck (hξ_bij.injOn (hΨ_sub_U s hs) hckU h0)
          have hlt1 : ‖(ξ (Ψ s) - ξ ck) / (ξ (Ψ s) + star (ξ ck))‖ < 1 := by
            rw [norm_div, div_lt_one (norm_pos_iff.mpr hden)]
            have hsq : ‖ξ (Ψ s) + star (ξ ck)‖ ^ 2 - ‖ξ (Ψ s) - ξ ck‖ ^ 2 = 4 * (ξ (Ψ s)).re * (ξ ck).re := by
              simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
                Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
            nlinarith only [hsq, ha_re, hb_re, norm_nonneg (ξ (Ψ s) + star (ξ ck)), norm_nonneg (ξ (Ψ s) - ξ ck)]
          exact neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr (div_ne_zero hnum hden)) hlt1)
        obtain ⟨c₀, hc₀⟩ := Multiset.exists_mem_of_ne_zero hK0
        obtain ⟨M', hM'⟩ := Multiset.exists_cons_of_mem hc₀
        dsimp [u_green]; rw [hM', Multiset.map_cons, Multiset.sum_cons]
        have h1 := hterm c₀ hc₀
        have h2 : 0 ≤ (M'.map (fun ck => -Real.log ‖(ξ (Ψ s) - ξ ck) / (ξ (Ψ s) + star (ξ ck))‖)).sum :=
          Multiset.sum_nonneg fun y hy => by
            rcases Multiset.mem_map.mp hy with ⟨ck, hckM, rfl⟩
            exact (hterm ck (by rw [hM']; exact Multiset.mem_cons_of_mem hckM)).le
        exact add_pos_of_pos_of_nonneg h1 h2
      have hH0_re : (H_ext 0).re = 0 := by simp [H_ext]
      let H_sym : ℂ → ℂ := fun s => if 0 < s.re then H_ext s else -H_ext (-s)
      have hHsym_eq : ∀ s ∈ Metric.ball (L : ℂ) L, H_sym s = H_ext s := fun s hs => by
        dsimp [H_sym]; exact if_pos (hBL_re s hs)
      have hHsym_diff : DifferentiableOn ℂ H_sym (Metric.ball (L : ℂ) L) := hH_diff.congr hHsym_eq
      have hHsym_pos : ∀ s ∈ Metric.ball (L : ℂ) L, 0 < (H_sym s).re := fun s hs => by
        rw [hHsym_eq s hs]; exact hH_pos s hs
      have hHsym0 : (H_sym 0).re = 0 := by simp [H_sym, H_ext]
      have ht_in_BL : ∀ t : ℝ, 0 < t → t < 2 * L → (t : ℂ) ∈ Metric.ball (L : ℂ) L := fun t ht0 ht2 => by
        rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith only [ht0, ht2]
      have hW_asymp : Tendsto (fun t : ℝ => (t : ℂ) * ξ (Ψ (t : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hΨ_t0 : Tendsto (fun t : ℝ => Ψ (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[U] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have hΨ0_c : ContinuousAt Ψ ((0 : ℝ) : ℂ) := by
              rw [Complex.ofReal_zero]
              exact hΨ_diff.continuousOn.continuousAt ((isOpen_ball.union isOpen_ball).mem_nhds (Or.inr (mem_ball_self zero_lt_one)))
            have hc : ContinuousAt (fun t : ℝ => Ψ (t : ℂ)) (0 : ℝ) :=
              hΨ0_c.comp Complex.continuous_ofReal.continuousAt
            simpa [hΨ0] using hc.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * L by positivity)] with t ht
            exact hΨ_sub_U (t : ℂ) (ht_in_BL t ht.1 ht.2)
        have hcomp := hξ_asymp.comp hΨ_t0
        have ht_num : Tendsto (fun t : ℝ => (t : ℂ) * (A_d / P.eval (Ψ (t : ℂ)) - (1 / 2 : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          have hexp_d : HasDerivAt (fun t : ℝ => (1 : ℂ) - Complex.exp (-(t : ℂ))) 1 (0 : ℝ) := by
            have h1 : HasDerivAt (fun t : ℝ => -(t : ℂ)) (-1) (0 : ℝ) :=
              (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).neg
            have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-(t : ℂ))) (Complex.exp (-(0 : ℂ)) * (-1)) (0 : ℝ) := h1.cexp
            have h3 := (hasDerivAt_const (0 : ℝ) (1 : ℂ)).fun_sub h2
            convert h3 using 1; simp
          have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hexp_d).mono_left
            (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun t ht => ne_of_gt ht))
          have hinv := hslope.inv₀ (by norm_num : (1 : ℂ) ≠ 0)
          simp only [inv_one] at hinv
          have hhalf : Tendsto (fun t : ℝ => (t : ℂ) * (1 / 2 : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have hc : Continuous (fun t : ℝ => (t : ℂ) * (1 / 2 : ℂ)) :=
              Complex.continuous_ofReal.mul continuous_const
            simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
          have hdiff_lim := hinv.sub hhalf
          rw [sub_zero] at hdiff_lim
          refine hdiff_lim.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * L by positivity)] with t ht
          have htB := ht_in_BL t ht.1 ht.2
          rw [(hΨ_spec (t : ℂ) (Or.inl htB)).1, mul_sub]
          have h1me_ne : (1 : ℂ) - Complex.exp (-(t : ℂ)) ≠ 0 := by
            intro h0
            have h1 := congrArg norm (sub_eq_zero.mp h0)
            rw [norm_one, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re] at h1
            linarith only [h1, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht.1)]
          have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
          simp only [zero_add, Complex.ofReal_zero, neg_zero, Complex.exp_zero, sub_self, sub_zero,
            Complex.real_smul, Complex.ofReal_inv, mul_inv, inv_inv]
          field_simp [hA_ne, h1me_ne, ht_ne]
        have hdiv := ht_num.div hcomp (by norm_num : (1 : ℂ) ≠ 0)
        rw [div_one] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * L by positivity),
          hcomp.eventually (Metric.ball_mem_nhds (1 : ℂ) zero_lt_one)] with t ht hball
        have htB := ht_in_BL t ht.1 ht.2
        have hξ_ne : ξ (Ψ (t : ℂ)) ≠ 0 := fun h0 => by
          have hre : 0 < (ξ (Ψ (t : ℂ))).re := hξ_bij.mapsTo (hΨ_sub_U (t : ℂ) htB)
          rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
        have hnum_ne : A_d / P.eval (Ψ (t : ℂ)) - (1 / 2 : ℂ) ≠ 0 := fun h0 => by
          simp only [Function.comp_apply] at hball
          rw [h0, zero_div, dist_eq_norm, zero_sub, norm_neg, norm_one] at hball
          exact lt_irrefl 1 hball
        change ((t : ℂ) * (A_d / P.eval (Ψ (t : ℂ)) - (1 / 2 : ℂ))) /
          ((A_d / P.eval (Ψ (t : ℂ)) - (1 / 2 : ℂ)) / ξ (Ψ (t : ℂ))) = (t : ℂ) * ξ (Ψ (t : ℂ))
        rw [div_div_eq_mul_div, mul_assoc, mul_comm (A_d / P.eval (Ψ (t : ℂ)) - (1 / 2 : ℂ)),
          ← mul_assoc, mul_div_cancel_right₀ _ hnum_ne]
      have hW_rhp : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), 0 < (ξ (Ψ (t : ℂ))).re := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * L by positivity)] with t ht
        exact hξ_bij.mapsTo (hΨ_sub_U (t : ℂ) (ht_in_BL t ht.1 ht.2))
      have hright_lim : Tendsto (fun t : ℝ => (H_ext (t : ℂ)).re / t) (𝓝[>] (0 : ℝ)) (𝓝 h'0) := by
        have hsum_lim : ∀ (l : List ℂ), (∀ ck ∈ l, ck ∈ K₁) →
            Tendsto (fun t : ℝ =>
              ((l.map (fun ck => -Real.log ‖(ξ (Ψ (t : ℂ)) - ξ ck) / (ξ (Ψ (t : ℂ)) + star (ξ ck))‖)).sum) / t)
              (𝓝[>] (0 : ℝ)) (𝓝 ((l.map (fun ck => 2 * (ξ ck).re)).sum)) := by
          intro l hl
          induction l with
          | nil => simp
          | cons ck cs ih =>
            have hck := hl ck List.mem_cons_self
            have hck_re : 0 < (ξ ck).re := hξ_bij.mapsTo (hV_sub_U (Multiset.mem_filter.mp hck).2)
            have h1 := tendsto_rhp_green_div_t hck_re hW_rhp hW_asymp
            have h2 := ih (fun c' hc' => hl c' (List.mem_cons_of_mem ck hc'))
            simpa only [List.map_cons, List.sum_cons, add_div] using h1.add h2
        have hlim := hsum_lim lK hlK_mem
        have hh'0_eq : (lK.map (fun ck => 2 * (ξ ck).re)).sum = h'0 := by dsimp [h'0]; rw [← hlK]; rfl
        rw [hh'0_eq] at hlim
        refine hlim.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * L by positivity)] with t ht
        rw [hH_re (t : ℂ) (ht_in_BL t ht.1 ht.2)]; dsimp [u_green]; rw [← hlK]; rfl
      have hHsym_deriv0 : HasDerivAt (fun t : ℝ => (H_sym (t : ℂ)).re) h'0 0 := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hleft_lim : Tendsto (fun t : ℝ => t⁻¹ • ((H_sym (t : ℂ)).re - (H_sym 0).re)) (𝓝[<] (0 : ℝ)) (𝓝 h'0) := by
          have hneg : Tendsto (fun t : ℝ => -t) (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds, ?_⟩
            filter_upwards [self_mem_nhdsWithin] with t ht
            exact neg_pos.mpr (Set.mem_Iio.mp ht)
          refine (hright_lim.comp hneg).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht0 : t < 0 := Set.mem_Iio.mp ht
          rw [hHsym0, sub_zero, smul_eq_mul]
          dsimp [Function.comp_def, H_sym]
          rw [if_neg (by linarith only [ht0]), Complex.neg_re,
            show -((t : ℂ)) = ((-t : ℝ) : ℂ) by push_cast; ring]
          field_simp [ht0.ne]
        have hright_slope : Tendsto (fun t : ℝ => t⁻¹ • ((H_sym (t : ℂ)).re - (H_sym 0).re)) (𝓝[>] (0 : ℝ)) (𝓝 h'0) := by
          refine hright_lim.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht0 : 0 < t := Set.mem_Ioi.mp ht
          rw [hHsym0, sub_zero, smul_eq_mul, div_eq_inv_mul]
          dsimp [H_sym]
          rw [if_pos ht0]
        have hnhds : 𝓝[≠] (0 : ℝ) = 𝓝[<] (0 : ℝ) ⊔ 𝓝[>] (0 : ℝ) := by
          rw [← nhdsWithin_union, Set.Iio_union_Ioi]
        rw [hnhds, tendsto_sup]
        exact ⟨by simpa only [zero_add, Complex.ofReal_zero] using hleft_lim,
               by simpa only [zero_add, Complex.ofReal_zero] using hright_slope⟩
      have hres := harnack_tangent_disc_origin hL_pos hx_pos hx_lt_2L hHsym_diff hHsym_pos hHsym0 hHsym_deriv0
      rwa [hHsym_eq (x : ℂ) hx_BL, hH_re (x : ℂ) hx_BL] at hres
  -- Combine `huY_lower`, `hharnack`, and `hξ_grunsky` to get `card K₁` lower bound!
  let K_idx : Finset (Fin (d - 1)) := Finset.univ.filter (fun j => c j ∈ V)
  have hK₁_eq : K₁ = K_idx.val.map c := by
    dsimp [K₁, K_idx]
    rw [criticalCopies_criticalPolynomial c hc_ne, Multiset.filter_map]
    rfl
  have h1mδ₁_pos : 0 < 1 - δ₁ := by linarith only [hδ₁_lt]
  have hK_norm : ∀ j ∈ K_idx, (1 - δ₁) * (d : ℝ) < ‖c j‖ := fun j hj => by
    have hjV : c j ∈ V := (Finset.mem_filter.mp hj).2
    have hball : ‖P.eval (c j) - A_d‖ < δ₁ := by
      simpa [Metric.mem_ball, dist_eq_norm] using connectedComponentIn_subset _ _ hjV
    have h1 : 1 - δ₁ < ‖P.eval (c j)‖ := by
      have htri : ‖A_d‖ - ‖P.eval (c j) - A_d‖ ≤ ‖P.eval (c j)‖ := by
        have := norm_sub_norm_le A_d (P.eval (c j)); rw [norm_sub_rev] at this; linarith only [this]
      linarith only [htri, hball, hA]
    have h2 : ‖P.eval (c j)‖ ≤ ‖c j‖ / (d : ℝ) := hP_weak j
    exact (lt_div_iff₀ hd_pos).mp (lt_of_lt_of_le h1 h2)
  have hh'0_le : h'0 ≤ (K_idx.card : ℝ) / ((d : ℝ) * (1 - δ₁) ^ 2) := by
    dsimp [h'0]; rw [hK₁_eq, Multiset.map_map]
    change (∑ j ∈ K_idx, 2 * (ξ (c j)).re) ≤ _
    have hterm : ∀ j ∈ K_idx, 2 * (ξ (c j)).re ≤ 1 / ((d : ℝ) * (1 - δ₁) ^ 2) := fun j hj => by
      have hjU : c j ∈ U := hV_sub_U (Finset.mem_filter.mp hj).2
      have hg := hξ_grunsky (c j) hjU
      rw [hA, one_pow, div_le_iff₀ hd_pos] at hg
      have hc_lo := hK_norm j hj
      have hsq : ((1 - δ₁) * (d : ℝ)) ^ 2 ≤ ‖c j‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg h1mδ₁_pos.le hd_pos.le) hc_lo.le 2
      have hden_pos : 0 < ((1 - δ₁) * (d : ℝ)) ^ 2 := sq_pos_of_pos (mul_pos h1mδ₁_pos hd_pos)
      calc 2 * (ξ (c j)).re ≤ 1 / ‖c j‖ ^ 2 * (d : ℝ) := hg
        _ = (d : ℝ) / ‖c j‖ ^ 2 := by ring
        _ ≤ (d : ℝ) / ((1 - δ₁) * (d : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_left hd_pos.le hden_pos hsq
        _ = 1 / ((d : ℝ) * (1 - δ₁) ^ 2) := by field_simp [hd_pos.ne']
    calc (∑ j ∈ K_idx, 2 * (ξ (c j)).re)
        ≤ ∑ _j ∈ K_idx, (1 / ((d : ℝ) * (1 - δ₁) ^ 2)) := Finset.sum_le_sum hterm
      _ = (K_idx.card : ℝ) / ((d : ℝ) * (1 - δ₁) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hK_card_ge : (1 - (10 : ℝ)⁻¹ ^ 40) * (d : ℝ) ≤ (K_idx.card : ℝ) := by
    have h1mx_nn : 0 ≤ 1 - x / (2 * L) := by
      have : x / (2 * L) ≤ 1 := (div_le_one (by linarith only [hL_pos])).mpr (by linarith only [hx_lt_2L])
      linarith only [this]
    have h1 : (1 - x / (2 * L)) * ((u₁ - Real.log (20 * u₁)) / x) ≤ (K_idx.card : ℝ) / ((d : ℝ) * (1 - δ₁) ^ 2) := by
      have hmono : (1 - x / (2 * L)) * ((u₁ - Real.log (20 * u₁)) / x) ≤ (1 - x / (2 * L)) * (u_green Y / x) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right huY_lower hx_pos.le) h1mx_nn
      exact hmono.trans (hharnack.trans hh'0_le)
    have hden_pos : 0 < (d : ℝ) * (1 - δ₁) ^ 2 := mul_pos hd_pos (sq_pos_of_pos h1mδ₁_pos)
    have hmul := (le_div_iff₀ hden_pos).mp h1
    have hmul' : (1 - x / (2 * L)) * ((u₁ - Real.log (20 * u₁)) / x) * (1 - δ₁) ^ 2 * (d : ℝ) ≤ (K_idx.card : ℝ) := by
      linarith only [hmul]
    exact (mul_le_mul_of_nonneg_right hprod_arith hd_pos.le).trans hmul'
  -- Every `j ∈ K_idx` satisfies `‖c j‖ > (1 - δ₁) d ≥ d / 2`, so `K_idx` is disjoint from `{‖c j‖ < d / 2}`!
  let B_idx : Finset (Fin (d - 1)) := Finset.univ.filter (fun j => ‖c j‖ < (d : ℝ) / 2)
  have hdisj : Disjoint B_idx K_idx := Finset.disjoint_left.mpr fun j hjB hjK => by
    have h1 : ‖c j‖ < (d : ℝ) / 2 := (Finset.mem_filter.mp hjB).2
    have h2 : (1 - δ₁) * (d : ℝ) < ‖c j‖ := hK_norm j hjK
    have h3 : (d : ℝ) / 2 ≤ (1 - δ₁) * (d : ℝ) := by
      have : (1 / 2 : ℝ) ≤ 1 - δ₁ := by linarith only [hδ₁_lt]
      nlinarith only [this, hd_pos]
    linarith only [h1, h2, h3]
  have hcard_sum : B_idx.card + K_idx.card ≤ d - 1 := by
    have h1 := Finset.card_union_of_disjoint hdisj
    have h2 : (B_idx ∪ K_idx).card ≤ (Finset.univ : Finset (Fin (d - 1))).card :=
      Finset.card_le_card (Finset.subset_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    omega
  have hcard_R : (B_idx.card : ℝ) + (K_idx.card : ℝ) ≤ (d : ℝ) := by
    have : (B_idx.card + K_idx.card : ℕ) ≤ d := by omega
    exact_mod_cast this
  refine ⟨by linarith only [hcard_R, hK_card_ge], K_idx, fun j hj => ?_, hK_card_ge⟩
  have hjV : c j ∈ V := (Finset.mem_filter.mp hj).2
  have hball : ‖P.eval (c j) - A_d‖ < δ₁ := by
    simpa [Metric.mem_ball, dist_eq_norm] using connectedComponentIn_subset _ _ hjV
  rw [hP_eval] at hball
  exact ⟨hball, hK_norm j hj⟩

end DualSmale.Sec6
end
