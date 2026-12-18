import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Conjectures.TriangleLogSaving.Ir6.Scan

/- Adapted for IR6 from SI10V3 by yxydw98, goldbach-proofs
9959581cb24288677a08c394bed8693e57f2c22e.
Allow the lower frequency X/2, double the upper curvature constant,
and remove the restriction T ≤ X. -/
open TriangleLogSavingSI10V3

open Finset Filter MeasureTheory
open scoped Topology ContDiff

noncomputable section

namespace FullWindow

/-! Section 2: Morse change of variables and stationary phase for k ∈ inW -/

lemma Y_range_le_T {u T : ℝ} {B : ℝ → ℝ}
    (hB : ∀ n : ℕ, ContDiff ℝ n B) (hTp : 0 < T)
    (hs : ∀ y ∈ Set.Icc u (u + T),
      5 / 7 ≤ 2 * Real.pi * deriv (fun t => Real.exp (-deriv B t)) y ∧
      2 * Real.pi * deriv (fun t => Real.exp (-deriv B t)) y ≤ 5 / 3) :
    Real.exp (-deriv B (u + T)) - Real.exp (-deriv B u) ≤ T := by
  let Y : ℝ → ℝ := fun y => Real.exp (-deriv B y)
  have hdY_at : ∀ y : ℝ, HasDerivAt Y (-iteratedDeriv 2 B y * Y y) y := fun y => by
    have h1 : HasDerivAt (fun t => -deriv B t) (-iteratedDeriv 2 B y) y := by
      have h0 := (iteratedDeriv_succ_hasDerivAt (f := B) (n := 1) (hB 2) y).fun_neg
      simpa only [iteratedDeriv_one] using h0
    exact (h1.exp).congr_deriv (by dsimp only [Y]; ring)
  have hdY : Continuous (deriv Y) := by
    have heq : deriv Y = fun y => -iteratedDeriv 2 B y * Y y := funext fun y => (hdY_at y).deriv
    rw [heq]
    exact ((hB 2).continuous_iteratedDeriv' 2).neg.mul
      (Real.continuous_exp.comp ((hB 2).continuous_deriv (by norm_num)).neg)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => (hdY_at y).congr_deriv (hdY_at y).deriv.symm)
    (hdY.continuousOn.intervalIntegrable (a := u) (b := u + T))
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hle : ∫ y in u..(u + T), deriv Y y ≤ ∫ _ in u..(u + T), (1 : ℝ) :=
    intervalIntegral.integral_mono_on (by linarith) (hdY.continuousOn.intervalIntegrable)
      (intervalIntegrable_const (μ := volume)) fun y hy => by
        have h2 := (hs y hy).2
        have h3 : 5 / 3 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        nlinarith [h2, hpi, h3]
  rw [hftc, intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

private lemma parametric_integral_hasDerivAt {g f : ℝ → ℝ} (y₀ x₀ : ℝ)
    (hg : ContinuousOn g (Set.Icc 0 1)) (hf : ContDiff ℝ 1 f) :
    HasDerivAt (fun x => ∫ s in (0 : ℝ)..1, g s * f (y₀ + s * (x - y₀)))
      (∫ s in (0 : ℝ)..1, (g s * s) * deriv f (y₀ + s * (x₀ - y₀))) x₀ := by
  let F : ℝ → ℝ → ℝ := fun x s => g s * f (y₀ + s * (x - y₀))
  let F' : ℝ → ℝ → ℝ := fun x s => (g s * s) * deriv f (y₀ + s * (x - y₀))
  have hc_F : ∀ x : ℝ, ContinuousOn (F x) (Set.Icc 0 1) := fun x =>
    hg.mul (hf.continuous.comp (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
  have hc_F' : ∀ x : ℝ, ContinuousOn (F' x) (Set.Icc 0 1) := fun x =>
    (hg.mul continuousOn_id).mul
      ((hf.continuous_deriv (by norm_num)).comp
        (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
  have hcont_joint : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2)
      (Set.Icc (x₀ - 1) (x₀ + 1) ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine ContinuousOn.mul ?_ ?_
    · exact (ContinuousOn.comp hg continuousOn_snd
        (fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc (x₀ - 1) (x₀ + 1) ×ˢ Set.Icc (0 : ℝ) 1) => hp.2)).mul
        continuousOn_snd
    · refine (hf.continuous_deriv (by norm_num)).comp_continuousOn ?_
      exact continuousOn_const.add (continuousOn_snd.mul (continuousOn_fst.sub continuousOn_const))
  have hcompact : IsCompact (Set.Icc (x₀ - 1) (x₀ + 1) ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hcont_joint
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict (Set.uIoc 0 1)) :=
    Eventually.of_forall fun x => by
      have hc : ContinuousOn (F x) (Set.uIoc 0 1) :=
        (hc_F x).mono (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)
      exact hc.aestronglyMeasurable measurableSet_uIoc
  have hF_int : IntervalIntegrable (F x₀) volume 0 1 := by
    rw [← Set.uIcc_of_le zero_le_one] at hc_F
    exact (hc_F x₀).intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Set.uIoc 0 1)) := by
    have hc : ContinuousOn (F' x₀) (Set.uIoc 0 1) :=
      (hc_F' x₀).mono (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)
    exact hc.aestronglyMeasurable measurableSet_uIoc
  have h_bound : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 1 → ∀ x ∈ Metric.ball x₀ 1, ‖F' x s‖ ≤ M :=
    Eventually.of_forall fun s hs x hx => by
      rw [Set.uIoc_of_le zero_le_one] at hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      exact hM (x, s) ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, Set.Ioc_subset_Icc_self hs⟩
  have h_diff : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 1 →
      ∀ x ∈ Metric.ball x₀ 1, HasDerivAt (fun x => F x s) (F' x s) x :=
    Eventually.of_forall fun s _ x _ => by
      have harg : HasDerivAt (fun y => y₀ + s * (y - y₀)) s x := by
        have h0 := ((hasDerivAt_id x).sub_const y₀).const_mul s |>.const_add y₀
        refine h0.congr_deriv ?_; simp
      have hf' : HasDerivAt f (deriv f (y₀ + s * (x - y₀))) (y₀ + s * (x - y₀)) :=
        (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt
      exact ((hf'.comp x harg).const_mul (g s)).congr_deriv (by dsimp only [F']; ring)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x₀ one_pos) hF_meas hF_int hF'_meas h_bound
    (intervalIntegrable_const (μ := volume)) h_diff).2

private lemma convex_comb_mem_Icc {u T y₀ y s : ℝ}
    (hy₀ : y₀ ∈ Set.Icc u (u + T)) (hy : y ∈ Set.Icc u (u + T)) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    y₀ + s * (y - y₀) ∈ Set.Icc u (u + T) := by
  have heq : y₀ + s * (y - y₀) = (1 - s) * y₀ + s * y := by ring
  rw [heq]
  exact ⟨by nlinarith [hs.1, hs.2, hy₀.1, hy.1], by nlinarith [hs.1, hs.2, hy₀.2, hy.2]⟩

private def morseQ (B : ℝ → ℝ) (y₀ y : ℝ) : ℝ :=
  2 * ∫ s in (0 : ℝ)..1, (1 - s) * (-iteratedDeriv 2 B (y₀ + s * (y - y₀)))

private def morseR (B : ℝ → ℝ) (y₀ y : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (-iteratedDeriv 2 B (y₀ + s * (y - y₀)))

private def morseTmap (B : ℝ → ℝ) (y₀ y : ℝ) : ℝ :=
  (y - y₀) * Real.sqrt (morseQ B y₀ y)

private lemma contDiff_one_neg_iteratedDeriv (B : ℝ → ℝ) (hB : ∀ n : ℕ, ContDiff ℝ n B) (m : ℕ) :
    ContDiff ℝ 1 (fun x => -iteratedDeriv m B x) := by
  refine contDiff_of_differentiable_iteratedDeriv fun j hj => ?_
  have hj1 : j ≤ 1 := by exact_mod_cast hj
  interval_cases j
  · rw [iteratedDeriv_zero]
    exact ((hB (m + 1)).differentiable_iteratedDeriv' m).neg
  · rw [iteratedDeriv_one]
    have hd : deriv (fun x => -iteratedDeriv m B x) = fun x => -iteratedDeriv (m + 1) B x :=
      funext fun x => (iteratedDeriv_succ_hasDerivAt (hB (m + 1)) x).neg.deriv
    rw [hd]
    exact ((hB (m + 2)).differentiable_iteratedDeriv' (m + 1)).neg

private lemma parametric_integral_abs_le {g f : ℝ → ℝ} (M : ℝ) (_hM : 0 ≤ M)
    (hg : ContinuousOn g (Set.Icc 0 1)) (hf : Continuous f)
    (hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, |g s * f s| ≤ M) :
    |∫ s in (0 : ℝ)..1, g s * f s| ≤ M := by
  have hc : ContinuousOn (fun s => g s * f s) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact hg.mul hf.continuousOn
  have hnorm : |∫ s in (0 : ℝ)..1, g s * f s| ≤ ∫ s in (0 : ℝ)..1, |g s * f s| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun s => g s * f s) zero_le_one
  have hm := intervalIntegral.integral_mono_on (μ := volume) zero_le_one hc.norm.intervalIntegrable
    (intervalIntegrable_const (μ := volume) (c := M)) fun s hs => by
      simpa only [Real.norm_eq_abs] using hbd s hs
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hm
  exact hnorm.trans hm

private lemma morse_qr_derivs {u T X y₀ : ℝ} {B : ℝ → ℝ} {D : ℕ → ℝ}
    (hB : ∀ n : ℕ, ContDiff ℝ n B) (_hXp : 0 < X)
    (hB_bd : ∀ j : ℕ, 2 ≤ j → ∀ y ∈ Set.Icc u (u + T), |iteratedDeriv j B y| ≤ D j * X ^ ((1 : ℤ) - j))
    (hB2_bd : ∀ y ∈ Set.Icc u (u + T),
      5 / (28 * Real.pi * X) ≤ -iteratedDeriv 2 B y ∧ -iteratedDeriv 2 B y ≤ 5 / (3 * Real.pi * X))
    (hy₀ : y₀ ∈ Set.Icc u (u + T)) :
    let J := Set.Icc u (u + T)
    let c₀ := 5 / (28 * Real.pi)
    let C₀ := 5 / (3 * Real.pi)
    (∀ y ∈ J, c₀ / X ≤ morseQ B y₀ y ∧ morseQ B y₀ y ≤ C₀ / X ∧
      c₀ / X ≤ morseR B y₀ y ∧ morseR B y₀ y ≤ C₀ / X) ∧
    (∃ q' q'' r' r'' : ℝ → ℝ,
      (∀ y : ℝ, HasDerivAt (morseQ B y₀) (q' y) y) ∧
      (∀ y : ℝ, HasDerivAt q' (q'' y) y) ∧
      (∀ y : ℝ, HasDerivAt (morseR B y₀) (r' y) y) ∧
      (∀ y : ℝ, HasDerivAt r' (r'' y) y) ∧
      Continuous q'' ∧ Continuous r'' ∧
      (∀ y ∈ J, |q' y| ≤ 2 * D 3 / X ^ 2 ∧ |r' y| ≤ D 3 / X ^ 2 ∧
        |q'' y| ≤ 2 * D 4 / X ^ 3 ∧ |r'' y| ≤ D 4 / X ^ 3)) := by
  intro J c₀ C₀
  let f₂ : ℝ → ℝ := fun x => -iteratedDeriv 2 B x
  let f₃ : ℝ → ℝ := fun x => -iteratedDeriv 3 B x
  let f₄ : ℝ → ℝ := fun x => -iteratedDeriv 4 B x
  have hf₂_c : ContDiff ℝ 1 f₂ := contDiff_one_neg_iteratedDeriv B hB 2
  have hf₃_c : ContDiff ℝ 1 f₃ := contDiff_one_neg_iteratedDeriv B hB 3
  have hf₄_cont : Continuous f₄ := ((hB 4).continuous_iteratedDeriv' 4).neg
  have hdf₂ : ∀ x : ℝ, deriv f₂ x = f₃ x := fun x =>
    (iteratedDeriv_succ_hasDerivAt (f := B) (n := 2) (hB 3) x).neg.deriv
  have hdf₃ : ∀ x : ℝ, deriv f₃ x = f₄ x := fun x =>
    (iteratedDeriv_succ_hasDerivAt (f := B) (n := 3) (hB 4) x).neg.deriv
  let q' : ℝ → ℝ := fun y => 2 * ∫ s in (0 : ℝ)..1, ((1 - s) * s) * f₃ (y₀ + s * (y - y₀))
  let q'' : ℝ → ℝ := fun y => 2 * ∫ s in (0 : ℝ)..1, ((1 - s) * s ^ 2) * f₄ (y₀ + s * (y - y₀))
  let r' : ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..1, s * f₃ (y₀ + s * (y - y₀))
  let r'' : ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..1, s ^ 2 * f₄ (y₀ + s * (y - y₀))
  have hq_d : ∀ y : ℝ, HasDerivAt (morseQ B y₀) (q' y) y := fun y => by
    have h := (parametric_integral_hasDerivAt (g := fun s => 1 - s) (f := f₂) y₀ y
      (continuous_const.sub continuous_id).continuousOn hf₂_c).const_mul 2
    refine h.congr_deriv ?_
    dsimp only [q']; congr 1
    exact intervalIntegral.integral_congr fun s _ => by rw [hdf₂]
  have hq'_d : ∀ y : ℝ, HasDerivAt q' (q'' y) y := fun y => by
    have h := (parametric_integral_hasDerivAt (g := fun s => (1 - s) * s) (f := f₃) y₀ y
      ((continuous_const.sub continuous_id).mul continuous_id).continuousOn hf₃_c).const_mul 2
    refine h.congr_deriv ?_
    dsimp only [q'']; congr 1
    exact intervalIntegral.integral_congr fun s _ => by rw [hdf₃]; ring
  have hr_d : ∀ y : ℝ, HasDerivAt (morseR B y₀) (r' y) y := fun y => by
    have h := parametric_integral_hasDerivAt (g := fun _ => (1 : ℝ)) (f := f₂) y₀ y
      continuousOn_const hf₂_c
    have hfun : (fun x => ∫ s in (0 : ℝ)..1, (1 : ℝ) * f₂ (y₀ + s * (x - y₀))) = morseR B y₀ :=
      funext fun x => by simp only [one_mul, morseR, f₂]
    rw [hfun] at h
    refine h.congr_deriv ?_
    dsimp only [r']
    exact intervalIntegral.integral_congr fun s _ => by rw [one_mul, hdf₂]
  have hr'_d : ∀ y : ℝ, HasDerivAt r' (r'' y) y := fun y => by
    have h := parametric_integral_hasDerivAt (g := id) (f := f₃) y₀ y continuousOn_id hf₃_c
    refine h.congr_deriv ?_
    dsimp only [r'']
    exact intervalIntegral.integral_congr fun s _ => by rw [id_eq, hdf₃]; ring
  have hqr_bd : ∀ y ∈ J, c₀ / X ≤ morseQ B y₀ y ∧ morseQ B y₀ y ≤ C₀ / X ∧
      c₀ / X ≤ morseR B y₀ y ∧ morseR B y₀ y ≤ C₀ / X := fun y hy => by
    have hc_r : ContinuousOn (fun s => f₂ (y₀ + s * (y - y₀))) (Set.Icc 0 1) :=
      (hf₂_c.continuous.comp (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
    have hc_q : ContinuousOn (fun s => (1 - s) * f₂ (y₀ + s * (y - y₀))) (Set.Icc 0 1) :=
      (continuous_const.sub continuous_id).continuousOn.mul hc_r
    rw [← Set.uIcc_of_le zero_le_one] at hc_r hc_q
    have hc_1s : ContinuousOn (fun s : ℝ => (1 - s) * (c₀ / X)) (Set.uIcc 0 1) :=
      ((continuous_const.sub continuous_id).mul continuous_const).continuousOn
    have hc_1s' : ContinuousOn (fun s : ℝ => (1 - s) * (C₀ / X)) (Set.uIcc 0 1) :=
      ((continuous_const.sub continuous_id).mul continuous_const).continuousOn
    have hq_lo : c₀ / X ≤ morseQ B y₀ y := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        hc_1s.intervalIntegrable hc_q.intervalIntegrable fun s hs => by
          have hlo := (hB2_bd (y₀ + s * (y - y₀)) (convex_comb_mem_Icc hy₀ hy hs)).1
          dsimp only [f₂]
          rw [show c₀ / X = 5 / (28 * Real.pi * X) by dsimp only [c₀]; ring]
          exact mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hs.2)
      have hint : ∫ s in (0 : ℝ)..1, (1 - s) * (c₀ / X) = (1 / 2) * (c₀ / X) := by
        have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun t : ℝ => (t - t ^ 2 / 2) * (c₀ / X)) ((1 - s) * (c₀ / X)) s := fun s _ => by
          have h0 := ((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).mul_const (c₀ / X)
          refine h0.congr_deriv ?_; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc_1s.intervalIntegrable]; ring
      rw [hint] at hm
      dsimp only [morseQ]; linarith
    have hq_hi : morseQ B y₀ y ≤ C₀ / X := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        hc_q.intervalIntegrable hc_1s'.intervalIntegrable fun s hs => by
          have hhi := (hB2_bd (y₀ + s * (y - y₀)) (convex_comb_mem_Icc hy₀ hy hs)).2
          dsimp only [f₂]
          rw [show C₀ / X = 5 / (3 * Real.pi * X) by dsimp only [C₀]; ring]
          exact mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr hs.2)
      have hint : ∫ s in (0 : ℝ)..1, (1 - s) * (C₀ / X) = (1 / 2) * (C₀ / X) := by
        have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun t : ℝ => (t - t ^ 2 / 2) * (C₀ / X)) ((1 - s) * (C₀ / X)) s := fun s _ => by
          have h0 := ((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).mul_const (C₀ / X)
          refine h0.congr_deriv ?_; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc_1s'.intervalIntegrable]; ring
      rw [hint] at hm
      dsimp only [morseQ]; linarith
    have hr_lo : c₀ / X ≤ morseR B y₀ y := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        (intervalIntegrable_const (μ := volume) (c := c₀ / X)) hc_r.intervalIntegrable fun s hs => by
          have hlo := (hB2_bd (y₀ + s * (y - y₀)) (convex_comb_mem_Icc hy₀ hy hs)).1
          dsimp only [f₂]
          rwa [show c₀ / X = 5 / (28 * Real.pi * X) by dsimp only [c₀]; ring]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hm
      exact hm
    have hr_hi : morseR B y₀ y ≤ C₀ / X := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        hc_r.intervalIntegrable (intervalIntegrable_const (μ := volume) (c := C₀ / X)) fun s hs => by
          have hhi := (hB2_bd (y₀ + s * (y - y₀)) (convex_comb_mem_Icc hy₀ hy hs)).2
          dsimp only [f₂]
          rwa [show C₀ / X = 5 / (3 * Real.pi * X) by dsimp only [C₀]; ring]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hm
      exact hm
    exact ⟨hq_lo, hq_hi, hr_lo, hr_hi⟩
  have hqr_deriv_bd : ∀ y ∈ J, |q' y| ≤ 2 * D 3 / X ^ 2 ∧ |r' y| ≤ D 3 / X ^ 2 ∧
      |q'' y| ≤ 2 * D 4 / X ^ 3 ∧ |r'' y| ≤ D 4 / X ^ 3 := fun y hy => by
    have hf3_at : ∀ s ∈ Set.Icc (0 : ℝ) 1, |f₃ (y₀ + s * (y - y₀))| ≤ D 3 / X ^ 2 := fun s hs => by
      have hf3_bd := hB_bd 3 (by norm_num) (y₀ + s * (y - y₀)) (convex_comb_mem_Icc hy₀ hy hs)
      have hxp : X ^ ((1 : ℤ) - (3 : ℕ)) = (X ^ 2)⁻¹ := by
        rw [show (1 : ℤ) - (3 : ℕ) = (-2 : ℤ) by norm_num, zpow_neg]; norm_cast
      rw [hxp] at hf3_bd
      dsimp only [f₃]; rw [abs_neg, div_eq_mul_inv]; exact hf3_bd
    have hf4_at : ∀ s ∈ Set.Icc (0 : ℝ) 1, |f₄ (y₀ + s * (y - y₀))| ≤ D 4 / X ^ 3 := fun s hs => by
      have hf4_bd := hB_bd 4 (by norm_num) (y₀ + s * (y - y₀)) (convex_comb_mem_Icc hy₀ hy hs)
      have hxp : X ^ ((1 : ℤ) - (4 : ℕ)) = (X ^ 3)⁻¹ := by
        rw [show (1 : ℤ) - (4 : ℕ) = (-3 : ℤ) by norm_num, zpow_neg]; norm_cast
      rw [hxp] at hf4_bd
      dsimp only [f₄]; rw [abs_neg, div_eq_mul_inv]; exact hf4_bd
    have hD3_pos : 0 ≤ D 3 / X ^ 2 := by
      have h0 := (abs_nonneg _).trans (hf3_at 0 ⟨le_rfl, zero_le_one⟩); exact h0
    have hD4_pos : 0 ≤ D 4 / X ^ 3 := by
      have h0 := (abs_nonneg _).trans (hf4_at 0 ⟨le_rfl, zero_le_one⟩); exact h0
    have hD3 : |∫ s in (0 : ℝ)..1, ((1 - s) * s) * f₃ (y₀ + s * (y - y₀))| ≤ D 3 / X ^ 2 :=
      parametric_integral_abs_le (D 3 / X ^ 2) hD3_pos
        ((continuous_const.sub continuous_id).mul continuous_id).continuousOn
        (hf₃_c.continuous.comp (continuous_const.add (continuous_id.mul continuous_const))) fun s hs => by
          have h1s : |(1 - s) * s| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hs.1]; nlinarith [hs.1, hs.2]
          rw [abs_mul]
          exact (mul_le_mul h1s (hf3_at s hs) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hr'_bd : |r' y| ≤ D 3 / X ^ 2 :=
      parametric_integral_abs_le (D 3 / X ^ 2) hD3_pos continuousOn_id
        (hf₃_c.continuous.comp (continuous_const.add (continuous_id.mul continuous_const))) fun s hs => by
          rw [abs_mul, abs_of_nonneg hs.1]
          exact (mul_le_mul hs.2 (hf3_at s hs) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hD4 : |∫ s in (0 : ℝ)..1, ((1 - s) * s ^ 2) * f₄ (y₀ + s * (y - y₀))| ≤ D 4 / X ^ 3 :=
      parametric_integral_abs_le (D 4 / X ^ 3) hD4_pos
        ((continuous_const.sub continuous_id).mul (continuous_pow 2)).continuousOn
        (hf₄_cont.comp (continuous_const.add (continuous_id.mul continuous_const))) fun s hs => by
          have h1s : |(1 - s) * s ^ 2| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg (sq_nonneg s)]
            nlinarith [hs.1, hs.2, sq_nonneg s]
          rw [abs_mul]
          exact (mul_le_mul h1s (hf4_at s hs) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hr''_bd : |r'' y| ≤ D 4 / X ^ 3 :=
      parametric_integral_abs_le (D 4 / X ^ 3) hD4_pos (continuous_pow 2).continuousOn
        (hf₄_cont.comp (continuous_const.add (continuous_id.mul continuous_const))) fun s hs => by
          rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
          exact (mul_le_mul (by nlinarith [hs.1, hs.2]) (hf4_at s hs) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hq'_bd : |q' y| ≤ 2 * D 3 / X ^ 2 := by
      dsimp only [q']; rw [abs_mul, abs_of_pos zero_lt_two]
      exact (mul_le_mul_of_nonneg_left hD3 zero_le_two).trans_eq (by ring)
    have hq''_bd : |q'' y| ≤ 2 * D 4 / X ^ 3 := by
      dsimp only [q'']; rw [abs_mul, abs_of_pos zero_lt_two]
      exact (mul_le_mul_of_nonneg_left hD4 zero_le_two).trans_eq (by ring)
    exact ⟨hq'_bd, hr'_bd, hq''_bd, hr''_bd⟩
  have hf₄_c : ContDiff ℝ 1 f₄ := contDiff_one_neg_iteratedDeriv B hB 4
  have hq''_c : Continuous q'' := continuous_iff_continuousAt.mpr fun y => by
    have h := (parametric_integral_hasDerivAt (g := fun s => (1 - s) * s ^ 2) (f := f₄) y₀ y
      ((continuous_const.sub continuous_id).mul (continuous_pow 2)).continuousOn hf₄_c).const_mul 2
    exact h.continuousAt
  have hr''_c : Continuous r'' := continuous_iff_continuousAt.mpr fun y =>
    (parametric_integral_hasDerivAt (g := fun s => s ^ 2) (f := f₄) y₀ y
      (continuous_pow 2).continuousOn hf₄_c).continuousAt
  exact ⟨hqr_bd, q', q'', r', r'', hq_d, hq'_d, hr_d, hr'_d, hq''_c, hr''_c, hqr_deriv_bd⟩

private lemma morse_phi_id {y₀ : ℝ} {B : ℝ → ℝ} (k : ℕ)
    (hB : ∀ n : ℕ, ContDiff ℝ n B) (hcrit : deriv B y₀ + Real.log k = 0) :
    let φ : ℝ → ℝ := fun y => B y + y * Real.log k
    (∀ y : ℝ, -deriv φ y = (y - y₀) * morseR B y₀ y) ∧
    (∀ y : ℝ, φ y₀ - φ y = (1 / 2) * (y - y₀) ^ 2 * morseQ B y₀ y) := by
  intro φ
  have hderiv_φ_eq : deriv φ = fun x => deriv B x + Real.log k := funext fun x => by
    have hdB := ((hB 1).differentiable (by norm_num)).differentiableAt (x := x).hasDerivAt
    have hdk : HasDerivAt (fun t => t * Real.log k) (Real.log k) x := by
      simpa using (hasDerivAt_id x).mul_const (Real.log k)
    exact (hdB.fun_add hdk).deriv
  have hderiv_φ_at : ∀ x : ℝ, HasDerivAt (deriv φ) (iteratedDeriv 2 B x) x := fun x => by
    rw [hderiv_φ_eq]
    have hB2 := iteratedDeriv_succ_hasDerivAt (f := B) (n := 1) (hB 2) x
    simp only [iteratedDeriv_one] at hB2
    exact hB2.add_const (Real.log k)
  have hderiv_φ_id : ∀ y : ℝ, -deriv φ y = (y - y₀) * morseR B y₀ y := fun y => by
    let g : ℝ → ℝ := fun s => deriv φ (y₀ + s * (y - y₀))
    have hg_d : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt g ((y - y₀) * iteratedDeriv 2 B (y₀ + s * (y - y₀))) s := fun s _ => by
      have harg : HasDerivAt (fun t : ℝ => y₀ + t * (y - y₀)) (y - y₀) s := by
        simpa using ((hasDerivAt_id s).mul_const (y - y₀)).const_add y₀
      have hc := (hderiv_φ_at (y₀ + s * (y - y₀))).comp s harg
      refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      ring
    have hc_g' : ContinuousOn (fun s => (y - y₀) * iteratedDeriv 2 B (y₀ + s * (y - y₀))) (Set.uIcc 0 1) :=
      (continuous_const.mul (((hB 2).continuous_iteratedDeriv' 2).comp
        (continuous_const.add (continuous_id.mul continuous_const)))).continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_d hc_g'.intervalIntegrable
    have hg0 : g 0 = 0 := by dsimp only [g]; simp [hderiv_φ_eq, hcrit]
    have hg1 : g 1 = deriv φ y := by dsimp only [g]; simp
    rw [hg0, hg1, sub_zero] at hftc
    have hneg := congrArg Neg.neg hftc
    calc -deriv φ y = -(∫ s in (0 : ℝ)..1, (y - y₀) * iteratedDeriv 2 B (y₀ + s * (y - y₀))) := hneg.symm
      _ = ∫ s in (0 : ℝ)..1, -((y - y₀) * iteratedDeriv 2 B (y₀ + s * (y - y₀))) := by
            rw [← intervalIntegral.integral_neg]
      _ = ∫ s in (0 : ℝ)..1, (y - y₀) * (-iteratedDeriv 2 B (y₀ + s * (y - y₀))) := by
            refine intervalIntegral.integral_congr fun s _ => by ring
      _ = (y - y₀) * morseR B y₀ y := intervalIntegral.integral_const_mul _ _
  have hmorse_id : ∀ y : ℝ, φ y₀ - φ y = (1 / 2) * (y - y₀) ^ 2 * morseQ B y₀ y := fun y => by
    let h : ℝ → ℝ := fun s => φ (y₀ + s * (y - y₀))
    let h' : ℝ → ℝ := fun s => (y - y₀) * deriv φ (y₀ + s * (y - y₀))
    let h'' : ℝ → ℝ := fun s => (y - y₀) ^ 2 * iteratedDeriv 2 B (y₀ + s * (y - y₀))
    have hh_d : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt h (h' s) s := fun s _ => by
      have harg : HasDerivAt (fun t : ℝ => y₀ + t * (y - y₀)) (y - y₀) s := by
        simpa using ((hasDerivAt_id s).mul_const (y - y₀)).const_add y₀
      have hdφ : HasDerivAt φ (deriv φ (y₀ + s * (y - y₀))) (y₀ + s * (y - y₀)) := by
        have hdB := ((hB 1).differentiable (by norm_num)).differentiableAt (x := y₀ + s * (y - y₀)).hasDerivAt
        have hdk : HasDerivAt (fun t => t * Real.log k) (Real.log k) (y₀ + s * (y - y₀)) := by
          simpa using (hasDerivAt_id _).mul_const (Real.log k)
        rw [hderiv_φ_eq]
        exact hdB.fun_add hdk
      have hc := hdφ.comp s harg
      exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv
        (by dsimp only [h']; ring)
    have hh'_d : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t => -h' t) (-h'' s) s := fun s _ => by
      have harg : HasDerivAt (fun t => y₀ + t * (y - y₀)) (y - y₀) s := by
        simpa using ((hasDerivAt_id s).mul_const (y - y₀)).const_add y₀
      exact (((hderiv_φ_at (y₀ + s * (y - y₀))).comp s harg).const_mul (y - y₀)).neg.congr_deriv
        (by dsimp only [h'']; ring)
    have hc_dφ : Continuous (deriv φ) := by
      rw [hderiv_φ_eq]
      exact ((hB 2).continuous_deriv (by norm_num)).add continuous_const
    have hc_h' : ContinuousOn h' (Set.uIcc 0 1) :=
      (continuous_const.mul (hc_dφ.comp (continuous_const.add (continuous_id.mul continuous_const)))).continuousOn
    have hc_h'' : ContinuousOn (fun s => -h'' s) (Set.uIcc 0 1) :=
      (continuous_const.mul (((hB 2).continuous_iteratedDeriv' 2).comp
        (continuous_const.add (continuous_id.mul continuous_const)))).neg.continuousOn
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun s : ℝ => 1 - s) (u' := fun _ : ℝ => -1) (v := fun s => -h' s) (v' := fun s => -h'' s)
      (fun s _ => by simpa using (hasDerivAt_const s 1).fun_sub (hasDerivAt_id s))
      hh'_d continuousOn_const.intervalIntegrable hc_h''.intervalIntegrable
    have hftc_h := intervalIntegral.integral_eq_sub_of_hasDerivAt hh_d hc_h'.intervalIntegrable
    have h0' : h' 0 = 0 := by dsimp only [h']; simp [hderiv_φ_eq, hcrit]
    have hh0 : h 0 = φ y₀ := by dsimp only [h]; simp
    have hh1 : h 1 = φ y := by dsimp only [h]; simp
    have hneg_int : ∫ s in (0 : ℝ)..1, (-1) * (-h' s) = φ y - φ y₀ := by
      have heq : (fun s : ℝ => (-1) * (-h' s)) = h' := by ext s; ring
      rw [heq, hftc_h, hh0, hh1]
    have hmain : ∫ s in (0 : ℝ)..1, (1 - s) * (-h'' s) = φ y₀ - φ y := by
      rw [hibp, h0', hneg_int]; simp
    have heq_int : ∫ s in (0 : ℝ)..1, (1 - s) * (-h'' s) =
        (y - y₀) ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * (-iteratedDeriv 2 B (y₀ + s * (y - y₀))) := by
      calc ∫ s in (0 : ℝ)..1, (1 - s) * (-h'' s)
          = ∫ s in (0 : ℝ)..1, (y - y₀) ^ 2 * ((1 - s) * (-iteratedDeriv 2 B (y₀ + s * (y - y₀)))) := by
              refine intervalIntegral.integral_congr fun s _ => by dsimp only [h'']; ring
        _ = (y - y₀) ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * (-iteratedDeriv 2 B (y₀ + s * (y - y₀))) :=
              intervalIntegral.integral_const_mul _ _
    rw [← hmain, heq_int]
    dsimp only [morseQ]; ring
  exact ⟨hderiv_φ_id, hmorse_id⟩

private lemma morse_tmap_hasDerivAt {u T X y₀ : ℝ} {B : ℝ → ℝ} (k : ℕ)
    (hB : ∀ n : ℕ, ContDiff ℝ n B) (_hXp : 0 < X)
    (hcrit : deriv B y₀ + Real.log k = 0)
    (q' : ℝ → ℝ) (hq_d : ∀ y : ℝ, HasDerivAt (morseQ B y₀) (q' y) y)
    (hq_pos_on : ∀ y ∈ Set.Icc u (u + T), 0 < morseQ B y₀ y) :
    ∀ y ∈ Set.Icc u (u + T),
      HasDerivAt (morseTmap B y₀) (morseR B y₀ y / Real.sqrt (morseQ B y₀ y)) y := fun y hy => by
  let φ : ℝ → ℝ := fun x => B x + x * Real.log k
  obtain ⟨hderiv_φ_id, hmorse_id⟩ := morse_phi_id k hB hcrit
  have hq_pos : 0 < morseQ B y₀ y := hq_pos_on y hy
  have hsqrt_d : HasDerivAt (fun x => Real.sqrt (morseQ B y₀ x))
      (q' y / (2 * Real.sqrt (morseQ B y₀ y))) y := (hq_d y).sqrt hq_pos.ne'
  have hlin_d : HasDerivAt (fun x => x - y₀) 1 y := by
    simpa using (hasDerivAt_id y).sub_const y₀
  have hprod_d : HasDerivAt (morseTmap B y₀)
      (1 * Real.sqrt (morseQ B y₀ y) + (y - y₀) * (q' y / (2 * Real.sqrt (morseQ B y₀ y)))) y :=
    hlin_d.fun_mul hsqrt_d
  rcases eq_or_ne y y₀ with rfl | hyne
  · have hq0 : morseQ B y y = -iteratedDeriv 2 B y := by
      dsimp only [morseQ]
      have hconst : ∫ s in (0 : ℝ)..1, (1 - s) * (-iteratedDeriv 2 B (y + s * (y - y))) =
          (∫ s in (0 : ℝ)..1, (1 - s)) * (-iteratedDeriv 2 B y) := by
        have heq : (fun s : ℝ => (1 - s) * (-iteratedDeriv 2 B (y + s * (y - y)))) =
            fun s => (1 - s) * (-iteratedDeriv 2 B y) := by
          ext s; simp
        rw [heq, intervalIntegral.integral_mul_const]
      have h12 : ∫ s in (0 : ℝ)..1, (1 - s) = 1 / 2 := by
        have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - s) s := fun s _ => by
          simpa using (hasDerivAt_id s).fun_sub ((hasDerivAt_pow 2 s).div_const 2)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (continuous_const.sub continuous_id).continuousOn.intervalIntegrable]; ring
      rw [hconst, h12]; ring
    have hr0 : morseR B y y = -iteratedDeriv 2 B y := by
      dsimp only [morseR]
      have heq : (fun s : ℝ => -iteratedDeriv 2 B (y + s * (y - y))) = fun _ => -iteratedDeriv 2 B y := by
        ext s; simp
      rw [heq, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    have hderiv_val : 1 * Real.sqrt (morseQ B y y) + (y - y) * (q' y / (2 * Real.sqrt (morseQ B y y))) =
        morseR B y y / Real.sqrt (morseQ B y y) := by
      rw [sub_self, zero_mul, add_zero, one_mul, hr0, ← hq0]
      field_simp [(Real.sqrt_pos.mpr hq_pos).ne']
      exact Real.sq_sqrt hq_pos.le
    exact hprod_d.congr_deriv hderiv_val
  · have hq_cont : Continuous (morseQ B y₀) := continuous_iff_continuousAt.mpr fun x => (hq_d x).continuousAt
    have hev_pos : ∀ᶠ x in 𝓝 y, 0 < morseQ B y₀ x := hq_cont.continuousAt.eventually (lt_mem_nhds hq_pos)
    have hev_sq : (fun x => morseTmap B y₀ x ^ 2 / 2) =ᶠ[𝓝 y] (fun x => φ y₀ - φ x) := by
      filter_upwards [hev_pos] with x hx
      rw [hmorse_id x]
      dsimp only [morseTmap]
      rw [mul_pow, Real.sq_sqrt hx.le]; ring
    have hd_sq : HasDerivAt (fun x => morseTmap B y₀ x ^ 2 / 2)
        (morseTmap B y₀ y * (1 * Real.sqrt (morseQ B y₀ y) +
          (y - y₀) * (q' y / (2 * Real.sqrt (morseQ B y₀ y))))) y := by
      have hsq := ((hasDerivAt_pow 2 (morseTmap B y₀ y)).comp y hprod_d).div_const 2
      refine hsq.congr_deriv ?_; ring
    have hd_φ : HasDerivAt (fun x => φ y₀ - φ x) (-deriv φ y) y := by
      have hdB := ((hB 1).differentiable (by norm_num)).differentiableAt (x := y).hasDerivAt
      have hdk : HasDerivAt (fun t => t * Real.log k) (Real.log k) y := by
        simpa using (hasDerivAt_id y).mul_const (Real.log k)
      have hdφ : HasDerivAt φ (deriv B y + Real.log k) y := hdB.fun_add hdk
      have hdφ' : HasDerivAt φ (deriv φ y) y := by rw [hdφ.deriv]; exact hdφ
      exact hdφ'.const_sub (φ y₀)
    have hd_eq : morseTmap B y₀ y * (1 * Real.sqrt (morseQ B y₀ y) +
        (y - y₀) * (q' y / (2 * Real.sqrt (morseQ B y₀ y)))) = (y - y₀) * morseR B y₀ y := by
      have h1 := (hd_sq.congr_of_eventuallyEq hev_sq.symm).deriv
      have h2 := hd_φ.deriv
      linarith [h1, h2, hderiv_φ_id y]
    have hderiv_val : 1 * Real.sqrt (morseQ B y₀ y) +
        (y - y₀) * (q' y / (2 * Real.sqrt (morseQ B y₀ y))) = morseR B y₀ y / Real.sqrt (morseQ B y₀ y) := by
      have htm_eq : morseTmap B y₀ y = (y - y₀) * Real.sqrt (morseQ B y₀ y) := rfl
      rw [htm_eq] at hd_eq
      have hlin : (y - y₀) * (Real.sqrt (morseQ B y₀ y) * (1 * Real.sqrt (morseQ B y₀ y) +
          (y - y₀) * (q' y / (2 * Real.sqrt (morseQ B y₀ y))))) = (y - y₀) * morseR B y₀ y := by linarith
      have hcancel := mul_left_cancel₀ (sub_ne_zero.mpr hyne) hlin
      have hsq_pos : Real.sqrt (morseQ B y₀ y) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
      field_simp [hsq_pos] at hcancel ⊢
      linarith [hcancel]
    exact hprod_d.congr_deriv hderiv_val

private lemma hasDerivAt_zero_of_abs_le_sq {f : ℝ → ℝ} {x₀ C : ℝ}
    (hf0 : f x₀ = 0) (_hC : 0 ≤ C)
    (hbd : ∀ᶠ y in 𝓝 x₀, |f y| ≤ C * (y - x₀) ^ 2) :
    HasDerivAt f 0 x₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine squeeze_zero_norm' (a := fun h : ℝ => C * |h|) ?_ ?_
  · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hbd
    have hnhds : ∀ᶠ h : ℝ in 𝓝[≠] 0, |h| < δ := by
      refine nhdsWithin_le_nhds (Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun {h} hh => ?_⟩)
      simpa [Real.dist_eq] using hh
    filter_upwards [hnhds, self_mem_nhdsWithin] with h hh hh0
    change ‖h⁻¹ • (f (x₀ + h) - f x₀)‖ ≤ C * |h|
    rw [hf0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    have hball' : |f (x₀ + h)| ≤ C * (x₀ + h - x₀) ^ 2 :=
      hball (by simpa [Real.dist_eq, add_sub_cancel_left] using hh)
    have hh2 : |f (x₀ + h)| ≤ C * h ^ 2 := by simpa [add_sub_cancel_left] using hball'
    calc |h|⁻¹ * |f (x₀ + h)| ≤ |h|⁻¹ * (C * h ^ 2) :=
          mul_le_mul_of_nonneg_left hh2 (inv_nonneg.mpr (abs_nonneg h))
      _ = C * |h| := by rw [← sq_abs h]; field_simp [abs_ne_zero.mpr hh0]
  · have hlim : Filter.Tendsto (fun h : ℝ => C * |h|) (𝓝 0) (𝓝 (C * |0|)) :=
      (continuous_const.mul continuous_abs).continuousAt.tendsto
    rw [abs_zero, mul_zero] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds

private lemma continuousAt_zero_of_abs_le {f : ℝ → ℝ} {x₀ C : ℝ}
    (hf0 : f x₀ = 0) (hbd : ∀ᶠ y in 𝓝 x₀, |f y| ≤ C * |y - x₀|) :
    ContinuousAt f x₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp hbd
  refine ⟨min δ₀ (ε / (max C 1 + 1)), lt_min hδ₀ (div_pos hε (by positivity)), fun {y} hy => ?_⟩
  rw [Real.dist_eq, hf0, sub_zero]
  have h1 := hball (lt_of_lt_of_le hy (min_le_left _ _))
  have h2 : |y - x₀| < ε / (max C 1 + 1) := by
    rw [← Real.dist_eq]; exact lt_of_lt_of_le hy (min_le_right _ _)
  have hC1 : C ≤ max C 1 + 1 := le_trans (le_max_left _ _) (by linarith)
  calc |f y| ≤ C * |y - x₀| := h1
    _ ≤ (max C 1 + 1) * |y - x₀| := mul_le_mul_of_nonneg_right hC1 (abs_nonneg _)
    _ < (max C 1 + 1) * (ε / (max C 1 + 1)) :=
        mul_lt_mul_of_pos_left h2 (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

private def morseTmap1 (q r : ℝ → ℝ) (y : ℝ) : ℝ := r y / Real.sqrt (q y)

private def morseTmap2 (q q' r r' : ℝ → ℝ) (y : ℝ) : ℝ :=
  (2 * r' y * q y - r y * q' y) / (2 * q y * Real.sqrt (q y))

private def morseTmap3 (q q' q'' r r' r'' : ℝ → ℝ) (y : ℝ) : ℝ :=
  ((2 * r'' y * q y + r' y * q' y - r y * q'' y) * (2 * q y) -
    (2 * r' y * q y - r y * q' y) * (3 * q' y)) / (4 * q y ^ 2 * Real.sqrt (q y))

private lemma morse_tmap_derivs_2_3 {u T X : ℝ} {D : ℕ → ℝ}
    (hXp : 0 < X) (hD : ∀ j, 0 < D j)
    {q q' q'' r r' r'' : ℝ → ℝ}
    (hq_d : ∀ y : ℝ, HasDerivAt q (q' y) y) (hq'_d : ∀ y : ℝ, HasDerivAt q' (q'' y) y)
    (hr_d : ∀ y : ℝ, HasDerivAt r (r' y) y) (hr'_d : ∀ y : ℝ, HasDerivAt r' (r'' y) y)
    (hq''_c : Continuous q'') (hr''_c : Continuous r'')
    (hqr_bd : ∀ y ∈ Set.Icc u (u + T),
      5 / (28 * Real.pi) / X ≤ q y ∧ q y ≤ 5 / (3 * Real.pi) / X ∧
      5 / (28 * Real.pi) / X ≤ r y ∧ r y ≤ 5 / (3 * Real.pi) / X)
    (hqr_deriv_bd : ∀ y ∈ Set.Icc u (u + T),
      |q' y| ≤ 2 * D 3 / X ^ 2 ∧ |r' y| ≤ D 3 / X ^ 2 ∧
      |q'' y| ≤ 2 * D 4 / X ^ 3 ∧ |r'' y| ≤ D 4 / X ^ 3) :
    let J := Set.Icc u (u + T)
    let c₀ := 5 / (28 * Real.pi)
    let C₀ := 5 / (3 * Real.pi)
    let c₁ := c₀ / Real.sqrt C₀
    let C₁ := C₀ / Real.sqrt c₀
    let C₂ := (4 * C₀) / (2 * c₀ * Real.sqrt c₀)
    let C₃ := (8 * C₀ ^ 2 + 28 * C₀) / (4 * c₀ ^ 2 * Real.sqrt c₀)
    (0 < c₁ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃) ∧
    (∀ y ∈ J, HasDerivAt (morseTmap1 q r) (morseTmap2 q q' r r' y) y) ∧
    (∀ y ∈ J, HasDerivAt (morseTmap2 q q' r r') (morseTmap3 q q' q'' r r' r'' y) y) ∧
    ContinuousOn (morseTmap3 q q' q'' r r' r'') J ∧
    (∀ y ∈ J, c₁ / Real.sqrt X ≤ morseTmap1 q r y ∧ morseTmap1 q r y ≤ C₁ / Real.sqrt X) ∧
    (∀ y ∈ J, |morseTmap2 q q' r r' y| ≤ C₂ * D 3 / (X * Real.sqrt X)) ∧
    (∀ y ∈ J, |morseTmap3 q q' q'' r r' r'' y| ≤ C₃ * (D 3 ^ 2 + D 4) / (X ^ 2 * Real.sqrt X)) := by
  intro J c₀ C₀ c₁ C₁ C₂ C₃
  have hc₀p : 0 < c₀ := by dsimp only [c₀]; positivity
  have hC₀p : 0 < C₀ := by dsimp only [C₀]; positivity
  have hpos : 0 < c₁ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ :=
    ⟨div_pos hc₀p (Real.sqrt_pos.mpr hC₀p), div_pos hC₀p (Real.sqrt_pos.mpr hc₀p),
      div_pos (by positivity) (by positivity), div_pos (by positivity) (by positivity)⟩
  have hq_pos : ∀ y ∈ J, 0 < q y := fun y hy => lt_of_lt_of_le (by positivity) (hqr_bd y hy).1
  have ht1_d : ∀ y ∈ J, HasDerivAt (morseTmap1 q r) (morseTmap2 q q' r r' y) y := fun y hy => by
    have hqp := hq_pos y hy
    have hsq := (hq_d y).sqrt hqp.ne'
    have hdiv := (hr_d y).fun_div hsq (Real.sqrt_pos.mpr hqp).ne'
    refine hdiv.congr_deriv ?_
    dsimp only [morseTmap2]
    have hne : Real.sqrt (q y) ≠ 0 := (Real.sqrt_pos.mpr hqp).ne'
    field_simp [hne, hqp.ne']
    rw [Real.sq_sqrt hqp.le]; ring
  have ht2_d : ∀ y ∈ J, HasDerivAt (morseTmap2 q q' r r') (morseTmap3 q q' q'' r r' r'' y) y := fun y hy => by
    have hqp := hq_pos y hy
    have hsq := (hq_d y).sqrt hqp.ne'
    let num : ℝ → ℝ := fun x => 2 * r' x * q x - r x * q' x
    let den : ℝ → ℝ := fun x => 2 * q x * Real.sqrt (q x)
    have hnum_d : HasDerivAt num (2 * r'' y * q y + r' y * q' y - r y * q'' y) y := by
      have h1 : HasDerivAt (fun x => 2 * r' x * q x) (2 * r'' y * q y + 2 * r' y * q' y) y := by
        have h0 := ((hr'_d y).const_mul 2).fun_mul (hq_d y)
        refine h0.congr_deriv ?_; ring
      have h2 : HasDerivAt (fun x => r x * q' x) (r' y * q' y + r y * q'' y) y :=
        (hr_d y).fun_mul (hq'_d y)
      exact (h1.fun_sub h2).congr_deriv (by ring)
    have hden_d : HasDerivAt den (3 * q' y * Real.sqrt (q y)) y := by
      have h0 := ((hq_d y).const_mul 2).fun_mul hsq
      refine h0.congr_deriv ?_
      have hne : Real.sqrt (q y) ≠ 0 := (Real.sqrt_pos.mpr hqp).ne'
      field_simp [hne]; rw [Real.sq_sqrt hqp.le]; ring
    have hden_ne : den y ≠ 0 := by
      dsimp only [den]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hqp.ne') (Real.sqrt_pos.mpr hqp).ne'
    have hdiv := hnum_d.fun_div hden_d hden_ne
    refine hdiv.congr_deriv ?_
    dsimp only [num, den, morseTmap3]
    have hne : Real.sqrt (q y) ≠ 0 := (Real.sqrt_pos.mpr hqp).ne'
    field_simp [hne, hqp.ne']
    ring
  have hqc : Continuous q := continuous_iff_continuousAt.mpr fun y => (hq_d y).continuousAt
  have hq'c : Continuous q' := continuous_iff_continuousAt.mpr fun y => (hq'_d y).continuousAt
  have hrc : Continuous r := continuous_iff_continuousAt.mpr fun y => (hr_d y).continuousAt
  have hr'c : Continuous r' := continuous_iff_continuousAt.mpr fun y => (hr'_d y).continuousAt
  have ht3_c : ContinuousOn (morseTmap3 q q' q'' r r' r'') J := by
    refine ContinuousOn.div ?_ ?_ fun y hy => ?_
    · exact ((((continuous_const.mul hr''_c).mul hqc).add (hr'c.mul hq'c)).sub (hrc.mul hq''_c) |>.mul
        (continuous_const.mul hqc)).sub
        ((((continuous_const.mul hr'c).mul hqc).sub (hrc.mul hq'c)).mul
          (continuous_const.mul hq'c)) |>.continuousOn
    · exact ((continuous_const.mul (hqc.pow 2)).mul hqc.sqrt).continuousOn
    · have hqp := hq_pos y hy
      exact mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero 2 hqp.ne'))
        (Real.sqrt_pos.mpr hqp).ne'
  have ht1_bd : ∀ y ∈ J, c₁ / Real.sqrt X ≤ morseTmap1 q r y ∧ morseTmap1 q r y ≤ C₁ / Real.sqrt X := fun y hy => by
    obtain ⟨hqlo, hqhi, hrlo, hrhi⟩ := hqr_bd y hy
    have hsq_pos : 0 < Real.sqrt (q y) := Real.sqrt_pos.mpr (hq_pos y hy)
    have hsq_hi : Real.sqrt (q y) ≤ Real.sqrt C₀ / Real.sqrt X := by
      rw [← Real.sqrt_div hC₀p.le]
      exact Real.sqrt_le_sqrt hqhi
    have hsq_lo : Real.sqrt c₀ / Real.sqrt X ≤ Real.sqrt (q y) := by
      rw [← Real.sqrt_div hc₀p.le]
      exact Real.sqrt_le_sqrt hqlo
    dsimp only [morseTmap1, c₁, C₁]
    constructor
    · calc c₀ / Real.sqrt C₀ / Real.sqrt X
          = (c₀ / X) / (Real.sqrt C₀ / Real.sqrt X) := by
              field_simp [(Real.sqrt_pos.mpr hXp).ne', (Real.sqrt_pos.mpr hC₀p).ne']
              rw [Real.sq_sqrt hXp.le]
        _ ≤ (c₀ / X) / Real.sqrt (q y) := div_le_div_of_nonneg_left (by positivity) hsq_pos hsq_hi
        _ ≤ r y / Real.sqrt (q y) := div_le_div_of_nonneg_right hrlo hsq_pos.le
    · calc r y / Real.sqrt (q y)
          ≤ (C₀ / X) / Real.sqrt (q y) := div_le_div_of_nonneg_right hrhi hsq_pos.le
        _ ≤ (C₀ / X) / (Real.sqrt c₀ / Real.sqrt X) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_lo
        _ = C₀ / Real.sqrt c₀ / Real.sqrt X := by
            field_simp [(Real.sqrt_pos.mpr hXp).ne', (Real.sqrt_pos.mpr hc₀p).ne']
            rw [Real.sq_sqrt hXp.le]
  have ht2_bd : ∀ y ∈ J, |morseTmap2 q q' r r' y| ≤ C₂ * D 3 / (X * Real.sqrt X) := fun y hy => by
    obtain ⟨hqlo, hqhi, hrlo, hrhi⟩ := hqr_bd y hy
    obtain ⟨hq'bd, hr'bd, _, _⟩ := hqr_deriv_bd y hy
    have hqp := hq_pos y hy
    have hq_nn : 0 ≤ q y := hqp.le
    have hr_nn : 0 ≤ r y := le_trans (by positivity) hrlo
    have hD3p := hD 3
    have hnum_bd : |2 * r' y * q y - r y * q' y| ≤ 4 * C₀ * D 3 / X ^ 3 := by
      have h1 : |2 * r' y * q y| ≤ 2 * C₀ * D 3 / X ^ 3 := by
        simp only [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_of_nonneg hq_nn]
        calc 2 * |r' y| * q y ≤ 2 * (D 3 / X ^ 2) * (C₀ / X) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hr'bd zero_le_two) hqhi hq_nn (by positivity)
          _ = 2 * C₀ * D 3 / X ^ 3 := by ring
      have h2 : |r y * q' y| ≤ 2 * C₀ * D 3 / X ^ 3 := by
        simp only [abs_mul, abs_of_nonneg hr_nn]
        calc r y * |q' y| ≤ (C₀ / X) * (2 * D 3 / X ^ 2) :=
              mul_le_mul hrhi hq'bd (abs_nonneg _) (by positivity)
          _ = 2 * C₀ * D 3 / X ^ 3 := by ring
      calc |2 * r' y * q y - r y * q' y| ≤ |2 * r' y * q y| + |r y * q' y| := abs_sub _ _
        _ ≤ 2 * C₀ * D 3 / X ^ 3 + 2 * C₀ * D 3 / X ^ 3 := add_le_add h1 h2
        _ = 4 * C₀ * D 3 / X ^ 3 := by ring
    have hden_pos : 0 < 2 * q y * Real.sqrt (q y) := by positivity
    have hden_lo : 2 * c₀ * Real.sqrt c₀ / (X * Real.sqrt X) ≤ 2 * q y * Real.sqrt (q y) := by
      have hsq_lo : Real.sqrt c₀ / Real.sqrt X ≤ Real.sqrt (q y) := by
        rw [← Real.sqrt_div hc₀p.le]; exact Real.sqrt_le_sqrt hqlo
      calc 2 * c₀ * Real.sqrt c₀ / (X * Real.sqrt X)
          = 2 * (c₀ / X) * (Real.sqrt c₀ / Real.sqrt X) := by ring
        _ ≤ 2 * q y * Real.sqrt (q y) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hqlo zero_le_two) hsq_lo (by positivity) (by positivity)
    dsimp only [morseTmap2]
    rw [abs_div, abs_of_pos hden_pos]
    calc |2 * r' y * q y - r y * q' y| / (2 * q y * Real.sqrt (q y))
        ≤ (4 * C₀ * D 3 / X ^ 3) / (2 * q y * Real.sqrt (q y)) :=
          div_le_div_of_nonneg_right hnum_bd hden_pos.le
      _ ≤ (4 * C₀ * D 3 / X ^ 3) / (2 * c₀ * Real.sqrt c₀ / (X * Real.sqrt X)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lo
      _ = C₂ * D 3 / (X * Real.sqrt X) := by
          dsimp only [C₂]
          have hsqX : Real.sqrt X ≠ 0 := (Real.sqrt_pos.mpr hXp).ne'
          field_simp [hXp.ne', hsqX, hc₀p.ne', (Real.sqrt_pos.mpr hc₀p).ne']
          rw [Real.sq_sqrt hXp.le]
  have ht3_bd : ∀ y ∈ J, |morseTmap3 q q' q'' r r' r'' y| ≤
      C₃ * (D 3 ^ 2 + D 4) / (X ^ 2 * Real.sqrt X) := fun y hy => by
    obtain ⟨hqlo, hqhi, hrlo, hrhi⟩ := hqr_bd y hy
    obtain ⟨hq'bd, hr'bd, hq''bd, hr''bd⟩ := hqr_deriv_bd y hy
    have hqp := hq_pos y hy
    have hq_nn : 0 ≤ q y := hqp.le
    have hr_nn : 0 ≤ r y := le_trans (by positivity) hrlo
    have hD3p := hD 3
    have hD4p := hD 4
    have hnum_bd : |((2 * r'' y * q y + r' y * q' y - r y * q'' y) * (2 * q y) -
        (2 * r' y * q y - r y * q' y) * (3 * q' y))| ≤
        (8 * C₀ ^ 2 + 28 * C₀) * (D 3 ^ 2 + D 4) / X ^ 5 := by
      have htA1 : |2 * r'' y * q y * (2 * q y)| ≤ 4 * C₀ ^ 2 * D 4 / X ^ 5 := by
        simp only [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_of_nonneg hq_nn]
        have h1 : 2 * |r'' y| * q y * (2 * q y) ≤ 2 * (D 4 / X ^ 3) * (C₀ / X) * (2 * (C₀ / X)) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hr''bd zero_le_two) hqhi hq_nn (by positivity))
            (mul_le_mul_of_nonneg_left hqhi zero_le_two) (by positivity) (by positivity)
        exact h1.trans_eq (by ring)
      have htA2 : |r' y * q' y * (2 * q y)| ≤ 4 * C₀ * D 3 ^ 2 / X ^ 5 := by
        simp only [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_of_nonneg hq_nn]
        have h1 := mul_le_mul (mul_le_mul hr'bd hq'bd (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left hqhi zero_le_two) (by positivity) (by positivity)
        exact h1.trans_eq (by ring)
      have htA3 : |r y * q'' y * (2 * q y)| ≤ 4 * C₀ ^ 2 * D 4 / X ^ 5 := by
        simp only [abs_mul, abs_of_nonneg hr_nn, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_of_nonneg hq_nn]
        have h1 := mul_le_mul (mul_le_mul hrhi hq''bd (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left hqhi zero_le_two) (by positivity) (by positivity)
        exact h1.trans_eq (by ring)
      have htB1 : |2 * r' y * q y * (3 * q' y)| ≤ 12 * C₀ * D 3 ^ 2 / X ^ 5 := by
        simp only [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_of_nonneg hq_nn,
          abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have h1 : 2 * |r' y| * q y * (3 * |q' y|) ≤
            2 * (D 3 / X ^ 2) * (C₀ / X) * (3 * (2 * D 3 / X ^ 2)) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hr'bd zero_le_two) hqhi hq_nn (by positivity))
            (mul_le_mul_of_nonneg_left hq'bd (by norm_num)) (by positivity) (by positivity)
        exact h1.trans_eq (by ring)
      have htB2 : |r y * q' y * (3 * q' y)| ≤ 12 * C₀ * D 3 ^ 2 / X ^ 5 := by
        simp only [abs_mul, abs_of_nonneg hr_nn, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have h1 : r y * |q' y| * (3 * |q' y|) ≤
            (C₀ / X) * (2 * D 3 / X ^ 2) * (3 * (2 * D 3 / X ^ 2)) :=
          mul_le_mul (mul_le_mul hrhi hq'bd (abs_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left hq'bd (by norm_num)) (by positivity) (by positivity)
        exact h1.trans_eq (by ring)
      have hsplit : ((2 * r'' y * q y + r' y * q' y - r y * q'' y) * (2 * q y) -
          (2 * r' y * q y - r y * q' y) * (3 * q' y)) =
          ((2 * r'' y * q y * (2 * q y) + r' y * q' y * (2 * q y)) - r y * q'' y * (2 * q y)) -
          (2 * r' y * q y * (3 * q' y) - r y * q' y * (3 * q' y)) := by ring
      rw [hsplit]
      have htri : |((2 * r'' y * q y * (2 * q y) + r' y * q' y * (2 * q y)) - r y * q'' y * (2 * q y)) -
          (2 * r' y * q y * (3 * q' y) - r y * q' y * (3 * q' y))| ≤
          4 * C₀ ^ 2 * D 4 / X ^ 5 + 4 * C₀ * D 3 ^ 2 / X ^ 5 + 4 * C₀ ^ 2 * D 4 / X ^ 5 +
          (12 * C₀ * D 3 ^ 2 / X ^ 5 + 12 * C₀ * D 3 ^ 2 / X ^ 5) :=
        (abs_sub _ _).trans (add_le_add
          ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add htA1 htA2)) htA3))
          ((abs_sub _ _).trans (add_le_add htB1 htB2)))
      have hfin : 4 * C₀ ^ 2 * D 4 / X ^ 5 + 4 * C₀ * D 3 ^ 2 / X ^ 5 + 4 * C₀ ^ 2 * D 4 / X ^ 5 +
          (12 * C₀ * D 3 ^ 2 / X ^ 5 + 12 * C₀ * D 3 ^ 2 / X ^ 5) ≤
          (8 * C₀ ^ 2 + 28 * C₀) * (D 3 ^ 2 + D 4) / X ^ 5 := by
        rw [← add_div, ← add_div, ← add_div, ← add_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith [sq_nonneg C₀, hC₀p.le, sq_nonneg (D 3), hD4p.le]
      exact htri.trans hfin
    have hden_pos : 0 < 4 * q y ^ 2 * Real.sqrt (q y) := by positivity
    have hden_lo : 4 * c₀ ^ 2 * Real.sqrt c₀ / (X ^ 2 * Real.sqrt X) ≤ 4 * q y ^ 2 * Real.sqrt (q y) := by
      have hsq_lo : Real.sqrt c₀ / Real.sqrt X ≤ Real.sqrt (q y) := by
        rw [← Real.sqrt_div hc₀p.le]; exact Real.sqrt_le_sqrt hqlo
      have hq2_lo : (c₀ / X) ^ 2 ≤ q y ^ 2 := sq_le_sq' (by linarith [div_pos hc₀p hXp, hq_nn]) hqlo
      calc 4 * c₀ ^ 2 * Real.sqrt c₀ / (X ^ 2 * Real.sqrt X)
          = 4 * (c₀ / X) ^ 2 * (Real.sqrt c₀ / Real.sqrt X) := by ring
        _ ≤ 4 * q y ^ 2 * Real.sqrt (q y) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hq2_lo (by norm_num)) hsq_lo (by positivity) (by positivity)
    dsimp only [morseTmap3]
    rw [abs_div, abs_of_pos hden_pos]
    calc |((2 * r'' y * q y + r' y * q' y - r y * q'' y) * (2 * q y) -
          (2 * r' y * q y - r y * q' y) * (3 * q' y))| / (4 * q y ^ 2 * Real.sqrt (q y))
        ≤ ((8 * C₀ ^ 2 + 28 * C₀) * (D 3 ^ 2 + D 4) / X ^ 5) / (4 * q y ^ 2 * Real.sqrt (q y)) :=
          div_le_div_of_nonneg_right hnum_bd hden_pos.le
      _ ≤ ((8 * C₀ ^ 2 + 28 * C₀) * (D 3 ^ 2 + D 4) / X ^ 5) /
            (4 * c₀ ^ 2 * Real.sqrt c₀ / (X ^ 2 * Real.sqrt X)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lo
      _ = C₃ * (D 3 ^ 2 + D 4) / (X ^ 2 * Real.sqrt X) := by
          dsimp only [C₃]
          have hsqX : Real.sqrt X ≠ 0 := (Real.sqrt_pos.mpr hXp).ne'
          field_simp [hXp.ne', hsqX, hc₀p.ne', (Real.sqrt_pos.mpr hc₀p).ne']
          rw [Real.sq_sqrt hXp.le]
  exact ⟨hpos, ht1_d, ht2_d, ht3_c, ht1_bd, ht2_bd, ht3_bd⟩

lemma morse_inverse_lipschitz
    (u T y₀ : ℝ) (hTp : 0 < T) (hy₀J : y₀ ∈ Set.Icc u (u + T))
    (tmap t₁ : ℝ → ℝ) (htmap0 : tmap y₀ = 0)
    (ht₁_d : ∀ y ∈ Set.Icc u (u + T), HasDerivAt tmap (t₁ y) y)
    (_ht₁_c : ContinuousOn t₁ (Set.Icc u (u + T)))
    (t₁_lo : ℝ) (ht₁_lop : 0 < t₁_lo)
    (ht₁_bd : ∀ y ∈ Set.Icc u (u + T), t₁_lo ≤ t₁ y) :
    let a := tmap u
    let b := tmap (u + T)
    ∃ ψ : ℝ → ℝ, a ≤ 0 ∧ 0 ≤ b ∧ ψ a = u ∧ ψ b = u + T ∧ ψ 0 = y₀ ∧
      (∀ t ∈ Set.Icc a b, ψ t ∈ Set.Icc u (u + T) ∧ tmap (ψ t) = t) ∧
      (∀ t ∈ Set.Ioo a b, ψ t ∈ Set.Ioo u (u + T)) ∧
      (∀ t' ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, |ψ t' - ψ t| ≤ (1 / t₁_lo) * |t' - t|) ∧
      (∀ t ∈ Set.Ioo a b, HasDerivAt ψ (1 / t₁ (ψ t)) t) := by
  let J := Set.Icc u (u + T)
  let a := tmap u
  let b := tmap (u + T)
  have htmap_c : ContinuousOn tmap J := fun y hy => (ht₁_d y hy).continuousAt.continuousWithinAt
  have hmvt_lt : ∀ y₁ ∈ J, ∀ y₂ ∈ J, y₁ < y₂ → t₁_lo * (y₂ - y₁) ≤ tmap y₂ - tmap y₁ := by
    intro y₁ hy₁ y₂ hy₂ hlt
    have hcont : ContinuousOn tmap (Set.Icc y₁ y₂) := htmap_c.mono (Set.Icc_subset_Icc hy₁.1 hy₂.2)
    have hderiv : ∀ y ∈ Set.Ioo y₁ y₂, HasDerivAt tmap (t₁ y) y := fun y hy =>
      ht₁_d y ⟨le_trans hy₁.1 hy.1.le, le_trans hy.2.le hy₂.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope tmap t₁ hlt hcont hderiv
    have hcJ : c ∈ J := ⟨le_trans hy₁.1 hc.1.le, le_trans hc.2.le hy₂.2⟩
    have h1 := ht₁_bd c hcJ
    rw [hslope] at h1
    exact (le_div_iff₀ (sub_pos.mpr hlt)).mp h1
  have hmvt_abs : ∀ y₁ ∈ J, ∀ y₂ ∈ J, t₁_lo * |y₁ - y₂| ≤ |tmap y₁ - tmap y₂| := by
    intro y₁ hy₁ y₂ hy₂
    rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
    · rw [abs_sub_comm y₁ y₂, abs_of_pos (sub_pos.mpr hlt)]
      have hsub := hmvt_lt y₁ hy₁ y₂ hy₂ hlt
      rw [abs_sub_comm (tmap y₁) (tmap y₂), abs_of_nonneg (by nlinarith [ht₁_lop, hlt])]
      exact hsub
    · simp
    · rw [abs_of_pos (sub_pos.mpr hgt)]
      have hsub := hmvt_lt y₂ hy₂ y₁ hy₁ hgt
      rw [abs_of_nonneg (by nlinarith [ht₁_lop, hgt])]
      exact hsub
  have hab : a ≤ 0 ∧ 0 ≤ b := by
    constructor
    · rcases eq_or_lt_of_le hy₀J.1 with rfl | hlt
      · exact htmap0.le
      · have := hmvt_lt u ⟨le_rfl, by linarith⟩ y₀ hy₀J hlt
        dsimp only [a]; nlinarith [ht₁_lop, htmap0]
    · rcases eq_or_lt_of_le hy₀J.2 with rfl | hlt
      · exact htmap0.ge
      · have := hmvt_lt y₀ hy₀J (u + T) ⟨by linarith, le_rfl⟩ hlt
        dsimp only [b]; nlinarith [ht₁_lop, htmap0]
  have hivt : ∀ t ∈ Set.Icc a b, ∃ y ∈ J, tmap y = t := by
    intro t ht
    have hsub := intermediate_value_Icc (by linarith : u ≤ u + T) htmap_c
    exact hsub ht
  let ψ : ℝ → ℝ := fun t =>
    if ht : t ∈ Set.Icc a b then Classical.choose (hivt t ht) else u
  have hψ_mem : ∀ t ∈ Set.Icc a b, ψ t ∈ J ∧ tmap (ψ t) = t := fun t ht => by
    dsimp only [ψ]; split_ifs; exact Classical.choose_spec (hivt t ht)
  have hψ_inj : ∀ y₁ ∈ J, ∀ y₂ ∈ J, tmap y₁ = tmap y₂ → y₁ = y₂ := fun y₁ hy₁ y₂ hy₂ heq => by
    have h0 := hmvt_abs y₁ hy₁ y₂ hy₂
    rw [heq, sub_self, abs_zero] at h0
    have hle : |y₁ - y₂| ≤ 0 := by nlinarith [ht₁_lop]
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  have hψa : ψ a = u := by
    obtain ⟨hm, he⟩ := hψ_mem a ⟨le_rfl, hab.1.trans hab.2⟩
    exact hψ_inj _ hm u ⟨le_rfl, by linarith⟩ he
  have hψb : ψ b = u + T := by
    obtain ⟨hm, he⟩ := hψ_mem b ⟨hab.1.trans hab.2, le_rfl⟩
    exact hψ_inj _ hm (u + T) ⟨by linarith, le_rfl⟩ he
  have hψ0 : ψ 0 = y₀ := by
    obtain ⟨hm, he⟩ := hψ_mem 0 hab
    exact hψ_inj _ hm y₀ hy₀J (he.trans htmap0.symm)
  have hψ_oo : ∀ t ∈ Set.Ioo a b, ψ t ∈ Set.Ioo u (u + T) := fun t ht => by
    obtain ⟨hm, he⟩ := hψ_mem t ⟨ht.1.le, ht.2.le⟩
    refine ⟨lt_of_le_of_ne hm.1 fun h => ?_, lt_of_le_of_ne hm.2 fun h => ?_⟩
    · have : t = a := by rw [← he, ← h]
      exact ht.1.ne' this
    · have : t = b := by rw [← he, h]
      exact ht.2.ne this
  have hψ_lip : ∀ t' ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, |ψ t' - ψ t| ≤ (1 / t₁_lo) * |t' - t| := by
    intro t' ht' t ht
    obtain ⟨hm', he'⟩ := hψ_mem t' ht'
    obtain ⟨hm, he⟩ := hψ_mem t ht
    have h0 := hmvt_abs (ψ t') hm' (ψ t) hm
    rw [he', he] at h0
    rw [one_div_mul_eq_div, le_div_iff₀ ht₁_lop]
    linarith
  have hψ_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt ψ (1 / t₁ (ψ t)) t := fun t ht => by
    have hmem := (hψ_mem t ⟨ht.1.le, ht.2.le⟩).1
    have htmap_d := ht₁_d (ψ t) hmem
    have hne : t₁ (ψ t) ≠ 0 := (lt_of_lt_of_le ht₁_lop (ht₁_bd (ψ t) hmem)).ne'
    have hIoo_nhds : Set.Ioo a b ∈ nhds t := isOpen_Ioo.mem_nhds ht
    have hcont : ContinuousAt ψ t := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      let δ := min (ε * t₁_lo) (min (t - a) (b - t))
      have hδp : 0 < δ := lt_min (mul_pos hε ht₁_lop) (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
      refine ⟨δ, hδp, fun {t'} hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have h1 : |t' - t| < min (t - a) (b - t) := lt_of_lt_of_le hdist (min_le_right _ _)
      have ht'ab : t' ∈ Set.Icc a b := by
        obtain ⟨hl, hr⟩ := abs_lt.mp h1
        have hl' : -(t - a) < t' - t := by linarith [hl, min_le_left (t - a) (b - t)]
        have hr' : t' - t < b - t := by linarith [hr, min_le_right (t - a) (b - t)]
        exact ⟨by linarith, by linarith⟩
      have h2 : |t' - t| < ε * t₁_lo := lt_of_lt_of_le hdist (min_le_left _ _)
      calc |ψ t' - ψ t| ≤ (1 / t₁_lo) * |t' - t| := hψ_lip t' ht'ab t ⟨ht.1.le, ht.2.le⟩
        _ < (1 / t₁_lo) * (ε * t₁_lo) := mul_lt_mul_of_pos_left h2 (by positivity)
        _ = ε := by field_simp [ht₁_lop.ne']
    have hev : ∀ᶠ t' in nhds t, tmap (ψ t') = t' :=
      Filter.eventually_of_mem hIoo_nhds fun t' ht' => (hψ_mem t' ⟨ht'.1.le, ht'.2.le⟩).2
    simpa only [one_div] using htmap_d.of_local_left_inverse hcont hne hev
  exact ⟨ψ, hab.1, hab.2, hψa, hψb, hψ0, hψ_mem, hψ_oo, hψ_lip, hψ_deriv⟩

private noncomputable def morseG (u T : ℝ) (w : ℝ → ℝ) (t₁ ψ : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  if t ∈ Set.Icc a b then w ((ψ t - u) / T) / t₁ (ψ t) else 0

private noncomputable def morseG₁ (u T : ℝ) (w : ℝ → ℝ) (t₁ t₂ ψ : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  if t ∈ Set.Ioo a b then
    (iteratedDeriv 1 w ((ψ t - u) / T) / T) / t₁ (ψ t) ^ 2 -
      w ((ψ t - u) / T) * t₂ (ψ t) / t₁ (ψ t) ^ 3
  else 0

private noncomputable def morseG₂ (u T : ℝ) (w : ℝ → ℝ) (t₁ t₂ t₃ ψ : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  if t ∈ Set.Ioo a b then
    (iteratedDeriv 2 w ((ψ t - u) / T) / T ^ 2) / t₁ (ψ t) ^ 3 -
      3 * (iteratedDeriv 1 w ((ψ t - u) / T) / T) * t₂ (ψ t) / t₁ (ψ t) ^ 4 -
      w ((ψ t - u) / T) * t₃ (ψ t) / t₁ (ψ t) ^ 4 +
      3 * w ((ψ t - u) / T) * t₂ (ψ t) ^ 2 / t₁ (ψ t) ^ 5
  else 0

private lemma morse_G_interior_derivs
    (u T a b : ℝ) (hTp : 0 < T) {w : ℝ → ℝ} (hw_smooth : ∀ n : ℕ, ContDiff ℝ n w)
    (t₁ t₂ t₃ ψ : ℝ → ℝ)
    (hψ_oo : ∀ t ∈ Set.Ioo a b, ψ t ∈ Set.Ioo u (u + T))
    (hψ_d : ∀ t ∈ Set.Ioo a b, HasDerivAt ψ (1 / t₁ (ψ t)) t)
    (ht₂_d : ∀ y ∈ Set.Icc u (u + T), HasDerivAt t₁ (t₂ y) y)
    (ht₃_d : ∀ y ∈ Set.Icc u (u + T), HasDerivAt t₂ (t₃ y) y)
    (ht₃_c : ContinuousOn t₃ (Set.Icc u (u + T)))
    (ht₁_ne : ∀ y ∈ Set.Icc u (u + T), t₁ y ≠ 0) :
    ∀ t ∈ Set.Ioo a b,
      HasDerivAt (morseG u T w t₁ ψ a b) (morseG₁ u T w t₁ t₂ ψ a b t) t ∧
      HasDerivAt (morseG₁ u T w t₁ t₂ ψ a b) (morseG₂ u T w t₁ t₂ t₃ ψ a b t) t ∧
      ContinuousAt (morseG₂ u T w t₁ t₂ t₃ ψ a b) t := by
  intro t ht
  have hnh : Set.Ioo a b ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hy_oo : ψ t ∈ Set.Ioo u (u + T) := hψ_oo t ht
  have hy_J : ψ t ∈ Set.Icc u (u + T) := ⟨hy_oo.1.le, hy_oo.2.le⟩
  have hdψ : HasDerivAt ψ (1 / t₁ (ψ t)) t := hψ_d t ht
  have hne : t₁ (ψ t) ≠ 0 := ht₁_ne (ψ t) hy_J
  have hdW₀ : HasDerivAt (fun s => w ((ψ s - u) / T))
      ((iteratedDeriv 1 w ((ψ t - u) / T) / T) * (1 / t₁ (ψ t))) t := by
    have h1 : HasDerivAt (iteratedDeriv 0 w) (iteratedDeriv 1 w ((ψ t - u) / T)) ((ψ t - u) / T) :=
      iteratedDeriv_succ_hasDerivAt (n := 0) (hw_smooth 1) ((ψ t - u) / T)
    rw [iteratedDeriv_zero] at h1
    have h2 : HasDerivAt (fun s => (ψ s - u) / T) ((1 / t₁ (ψ t)) / T) t :=
      (hdψ.sub_const u).div_const T
    refine (h1.comp t h2).congr_deriv ?_
    ring
  have hdW₁ : HasDerivAt (fun s => iteratedDeriv 1 w ((ψ s - u) / T) / T)
      ((iteratedDeriv 2 w ((ψ t - u) / T) / T ^ 2) * (1 / t₁ (ψ t))) t := by
    have h1 : HasDerivAt (iteratedDeriv 1 w) (iteratedDeriv 2 w ((ψ t - u) / T)) ((ψ t - u) / T) := by
      have h0 := iteratedDeriv_succ_hasDerivAt (n := 1) (hw_smooth 2) ((ψ t - u) / T)
      simpa only [show (1 + 1 : ℕ) = 2 from rfl] using h0
    have h2 : HasDerivAt (fun s => (ψ s - u) / T) ((1 / t₁ (ψ t)) / T) t :=
      (hdψ.sub_const u).div_const T
    have hcomp := (h1.comp t h2).div_const T
    exact hcomp.congr_deriv (by ring)
  have hcW₂ : ContinuousAt (fun s => iteratedDeriv 2 w ((ψ s - u) / T) / T ^ 2) t := by
    have hc0 : Continuous (fun x => iteratedDeriv 2 w ((x - u) / T) / T ^ 2) :=
      (((hw_smooth 2).continuous_iteratedDeriv' 2).comp
        ((continuous_id.sub continuous_const).div_const T)).div_const (T ^ 2)
    exact hc0.continuousAt.comp hdψ.continuousAt
  have hdd₁ : HasDerivAt (fun s => t₁ (ψ s)) (t₂ (ψ t) * (1 / t₁ (ψ t))) t :=
    (ht₂_d (ψ t) hy_J).comp t hdψ
  have hdd₂ : HasDerivAt (fun s => t₂ (ψ s)) (t₃ (ψ t) * (1 / t₁ (ψ t))) t :=
    (ht₃_d (ψ t) hy_J).comp t hdψ
  have hcd₃ : ContinuousAt (fun s => t₃ (ψ s)) t := by
    have hct : ContinuousAt t₃ (ψ t) := (ht₃_c (ψ t) hy_J).continuousAt (Icc_mem_nhds hy_oo.1 hy_oo.2)
    exact hct.comp hdψ.continuousAt
  have hevG : morseG u T w t₁ ψ a b =ᶠ[𝓝 t] fun s => w ((ψ s - u) / T) / t₁ (ψ s) :=
    Filter.eventually_of_mem hnh fun s hs => by
      dsimp only [morseG]; exact ite_eq_left ⟨hs.1.le, hs.2.le⟩
  have hevG₁ : morseG₁ u T w t₁ t₂ ψ a b =ᶠ[𝓝 t] fun s =>
      (iteratedDeriv 1 w ((ψ s - u) / T) / T) / t₁ (ψ s) ^ 2 -
        w ((ψ s - u) / T) * t₂ (ψ s) / t₁ (ψ s) ^ 3 :=
    Filter.eventually_of_mem hnh fun s hs => by dsimp only [morseG₁]; exact ite_eq_left hs
  have hevG₂ : morseG₂ u T w t₁ t₂ t₃ ψ a b =ᶠ[𝓝 t] fun s =>
      (iteratedDeriv 2 w ((ψ s - u) / T) / T ^ 2) / t₁ (ψ s) ^ 3 -
        3 * (iteratedDeriv 1 w ((ψ s - u) / T) / T) * t₂ (ψ s) / t₁ (ψ s) ^ 4 -
        w ((ψ s - u) / T) * t₃ (ψ s) / t₁ (ψ s) ^ 4 +
        3 * w ((ψ s - u) / T) * t₂ (ψ s) ^ 2 / t₁ (ψ s) ^ 5 :=
    Filter.eventually_of_mem hnh fun s hs => by dsimp only [morseG₂]; exact ite_eq_left hs
  refine ⟨?_, ?_, ?_⟩
  · have hd := (hdW₀.fun_div hdd₁ hne).congr_of_eventuallyEq hevG
    refine hd.congr_deriv ?_
    dsimp only [morseG₁]; rw [ite_eq_left ht]
    generalize ((ψ t - u) / T) = x0
    field_simp [hne]
  · have hA : HasDerivAt (fun s => (iteratedDeriv 1 w ((ψ s - u) / T) / T) / t₁ (ψ s) ^ 2)
        ((iteratedDeriv 2 w ((ψ t - u) / T) / T ^ 2) / t₁ (ψ t) ^ 3 -
          2 * (iteratedDeriv 1 w ((ψ t - u) / T) / T) * t₂ (ψ t) / t₁ (ψ t) ^ 4) t := by
      have hd := hdW₁.fun_div (hdd₁.fun_pow 2) (pow_ne_zero 2 hne)
      refine hd.congr_deriv ?_
      generalize ((ψ t - u) / T) = x0
      simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
      field_simp [hne]
    have hB : HasDerivAt (fun s => w ((ψ s - u) / T) * t₂ (ψ s) / t₁ (ψ s) ^ 3)
        ((iteratedDeriv 1 w ((ψ t - u) / T) / T) * t₂ (ψ t) / t₁ (ψ t) ^ 4 +
          w ((ψ t - u) / T) * t₃ (ψ t) / t₁ (ψ t) ^ 4 -
          3 * w ((ψ t - u) / T) * t₂ (ψ t) ^ 2 / t₁ (ψ t) ^ 5) t := by
      have hd := (hdW₀.fun_mul hdd₂).fun_div (hdd₁.fun_pow 3) (pow_ne_zero 3 hne)
      refine hd.congr_deriv ?_
      generalize ((ψ t - u) / T) = x0
      simp only [show (3 : ℕ) - 1 = 2 from rfl, Nat.cast_ofNat]
      field_simp [hne]
    have hd := (hA.fun_sub hB).congr_of_eventuallyEq hevG₁
    refine hd.congr_deriv ?_
    dsimp only [morseG₂]; rw [ite_eq_left ht]
    ring
  · have hc0 : ContinuousAt (fun s => w ((ψ s - u) / T)) t := hdW₀.continuousAt
    have hc1 : ContinuousAt (fun s => iteratedDeriv 1 w ((ψ s - u) / T) / T) t := hdW₁.continuousAt
    have hcd1 : ContinuousAt (fun s => t₁ (ψ s)) t := hdd₁.continuousAt
    have hcd2 : ContinuousAt (fun s => t₂ (ψ s)) t := hdd₂.continuousAt
    have hc_expr : ContinuousAt (fun s =>
        (iteratedDeriv 2 w ((ψ s - u) / T) / T ^ 2) / t₁ (ψ s) ^ 3 -
          3 * (iteratedDeriv 1 w ((ψ s - u) / T) / T) * t₂ (ψ s) / t₁ (ψ s) ^ 4 -
          w ((ψ s - u) / T) * t₃ (ψ s) / t₁ (ψ s) ^ 4 +
          3 * w ((ψ s - u) / T) * t₂ (ψ s) ^ 2 / t₁ (ψ s) ^ 5) t := by
      have hcd1_pow (k : ℕ) : ContinuousAt (fun s => t₁ (ψ s) ^ k) t :=
        hcd1.tendsto.pow k
      have hcd2_sq : ContinuousAt (fun s => t₂ (ψ s) ^ 2) t :=
        hcd2.tendsto.pow 2
      have p1 := hcW₂.div (hcd1_pow 3) (pow_ne_zero 3 hne)
      have p2 := ((((continuousAt_const : ContinuousAt (fun _ : ℝ => (3 : ℝ)) t).mul hc1).mul hcd2).div
        (hcd1_pow 4) (pow_ne_zero 4 hne))
      have p3 := ((hc0.mul hcd₃).div (hcd1_pow 4) (pow_ne_zero 4 hne))
      have p4 := ((((continuousAt_const : ContinuousAt (fun _ : ℝ => (3 : ℝ)) t).mul hc0).mul hcd2_sq).div
        (hcd1_pow 5) (pow_ne_zero 5 hne))
      exact ((p1.sub p2).sub p3).add p4
    exact hc_expr.congr_of_eventuallyEq hevG₂

private lemma morse_G_near_endpoint
    (u T a b z : ℝ) (hTp : 0 < T)
    (w : ℝ → ℝ) (t₁ t₂ t₃ ψ : ℝ → ℝ)
    (t₁_lo t₂_hi t₃_hi : ℝ) (ht₁_lop : 0 < t₁_lo) (ht₂_n : 0 ≤ t₂_hi) (ht₃_n : 0 ≤ t₃_hi)
    (hψ_mem : ∀ t ∈ Set.Icc a b, ψ t ∈ Set.Icc u (u + T))
    (ht₁_bd : ∀ y ∈ Set.Icc u (u + T), t₁_lo ≤ t₁ y)
    (ht₂_bd : ∀ y ∈ Set.Icc u (u + T), |t₂ y| ≤ t₂_hi)
    (ht₃_bd : ∀ y ∈ Set.Icc u (u + T), |t₃ y| ≤ t₃_hi)
    (d : ℝ → ℝ) (hd_01 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ d x ∧ d x ≤ 1)
    (K₀ K₁ K₂ : ℝ) (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hw0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |w x| ≤ K₀ * d x ^ 2)
    (hw1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv 1 w x| ≤ K₁ * d x ^ 2)
    (hw2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv 2 w x| ≤ K₂ * d x)
    (L : ℝ) (hL : 0 ≤ L) (hd_le : ∀ t ∈ Set.Icc a b, d ((ψ t - u) / T) ≤ L * |t - z|) :
    ∃ C₀ C₁ C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ t : ℝ,
      |morseG u T w t₁ ψ a b t| ≤ C₀ * (t - z) ^ 2 ∧
      |morseG₁ u T w t₁ t₂ ψ a b t| ≤ C₁ * (t - z) ^ 2 ∧
      |morseG₂ u T w t₁ t₂ t₃ ψ a b t| ≤ C₂ * |t - z| := by
  let C₀ := K₀ * L ^ 2 / t₁_lo
  let C₁ := (K₁ / T) * L ^ 2 / t₁_lo ^ 2 + K₀ * L ^ 2 * t₂_hi / t₁_lo ^ 3
  let C₂ := (K₂ / T ^ 2) * L / t₁_lo ^ 3 + 3 * (K₁ / T) * L * t₂_hi / t₁_lo ^ 4 +
    K₀ * L * t₃_hi / t₁_lo ^ 4 + 3 * K₀ * L * t₂_hi ^ 2 / t₁_lo ^ 5
  refine ⟨C₀, C₁, C₂, by positivity, by positivity, by positivity, fun t => ?_⟩
  by_cases htab : t ∈ Set.Icc a b
  · have hyJ := hψ_mem t htab
    have hxJ : (ψ t - u) / T ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hyJ.1) hTp.le, (div_le_one hTp).mpr (by linarith [hyJ.2])⟩
    have hd01 := hd_01 _ hxJ
    have hdl := hd_le t htab
    have hd_sq : d ((ψ t - u) / T) ^ 2 ≤ L ^ 2 * (t - z) ^ 2 := by
      have h1 : d ((ψ t - u) / T) ^ 2 ≤ (L * |t - z|) ^ 2 :=
        sq_le_sq' (by linarith [hd01.1, mul_nonneg hL (abs_nonneg (t - z))]) hdl
      simpa only [mul_pow, sq_abs] using h1
    have hd_le1 : d ((ψ t - u) / T) ^ 2 ≤ d ((ψ t - u) / T) := by
      nlinarith [hd01.1, hd01.2]
    have ht1p := ht₁_bd (ψ t) hyJ
    have ht2p := ht₂_bd (ψ t) hyJ
    have ht3p := ht₃_bd (ψ t) hyJ
    have hW0_sq : |w ((ψ t - u) / T)| ≤ K₀ * L ^ 2 * (t - z) ^ 2 :=
      calc |w ((ψ t - u) / T)| ≤ K₀ * d ((ψ t - u) / T) ^ 2 := hw0 _ hxJ
        _ ≤ K₀ * (L ^ 2 * (t - z) ^ 2) := mul_le_mul_of_nonneg_left hd_sq hK₀
        _ = K₀ * L ^ 2 * (t - z) ^ 2 := by ring
    have hW0_lin : |w ((ψ t - u) / T)| ≤ K₀ * L * |t - z| :=
      calc |w ((ψ t - u) / T)| ≤ K₀ * d ((ψ t - u) / T) ^ 2 := hw0 _ hxJ
        _ ≤ K₀ * d ((ψ t - u) / T) := mul_le_mul_of_nonneg_left hd_le1 hK₀
        _ ≤ K₀ * (L * |t - z|) := mul_le_mul_of_nonneg_left hdl hK₀
        _ = K₀ * L * |t - z| := by ring
    have hW1_sq : |iteratedDeriv 1 w ((ψ t - u) / T)| / T ≤ (K₁ / T) * L ^ 2 * (t - z) ^ 2 := by
      have h1 : |iteratedDeriv 1 w ((ψ t - u) / T)| ≤ K₁ * L ^ 2 * (t - z) ^ 2 :=
        calc |iteratedDeriv 1 w ((ψ t - u) / T)| ≤ K₁ * d ((ψ t - u) / T) ^ 2 := hw1 _ hxJ
          _ ≤ K₁ * (L ^ 2 * (t - z) ^ 2) := mul_le_mul_of_nonneg_left hd_sq hK₁
          _ = K₁ * L ^ 2 * (t - z) ^ 2 := by ring
      calc |iteratedDeriv 1 w ((ψ t - u) / T)| / T ≤ (K₁ * L ^ 2 * (t - z) ^ 2) / T :=
            div_le_div_of_nonneg_right h1 hTp.le
        _ = (K₁ / T) * L ^ 2 * (t - z) ^ 2 := by ring
    have hW1_lin : |iteratedDeriv 1 w ((ψ t - u) / T)| / T ≤ (K₁ / T) * L * |t - z| := by
      have h1 : |iteratedDeriv 1 w ((ψ t - u) / T)| ≤ K₁ * L * |t - z| :=
        calc |iteratedDeriv 1 w ((ψ t - u) / T)| ≤ K₁ * d ((ψ t - u) / T) ^ 2 := hw1 _ hxJ
          _ ≤ K₁ * d ((ψ t - u) / T) := mul_le_mul_of_nonneg_left hd_le1 hK₁
          _ ≤ K₁ * (L * |t - z|) := mul_le_mul_of_nonneg_left hdl hK₁
          _ = K₁ * L * |t - z| := by ring
      calc |iteratedDeriv 1 w ((ψ t - u) / T)| / T ≤ (K₁ * L * |t - z|) / T :=
            div_le_div_of_nonneg_right h1 hTp.le
        _ = (K₁ / T) * L * |t - z| := by ring
    have hW2_lin : |iteratedDeriv 2 w ((ψ t - u) / T)| / T ^ 2 ≤ (K₂ / T ^ 2) * L * |t - z| := by
      have h1 : |iteratedDeriv 2 w ((ψ t - u) / T)| ≤ K₂ * L * |t - z| :=
        calc |iteratedDeriv 2 w ((ψ t - u) / T)| ≤ K₂ * d ((ψ t - u) / T) := hw2 _ hxJ
          _ ≤ K₂ * (L * |t - z|) := mul_le_mul_of_nonneg_left hdl hK₂
          _ = K₂ * L * |t - z| := by ring
      calc |iteratedDeriv 2 w ((ψ t - u) / T)| / T ^ 2 ≤ (K₂ * L * |t - z|) / T ^ 2 :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = (K₂ / T ^ 2) * L * |t - z| := by ring
    have ht1_abs : t₁_lo ≤ |t₁ (ψ t)| := ht1p.trans (le_abs_self _)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [morseG]; rw [ite_eq_left htab, abs_div]
      calc |w ((ψ t - u) / T)| / |t₁ (ψ t)| ≤ (K₀ * L ^ 2 * (t - z) ^ 2) / |t₁ (ψ t)| :=
            div_le_div_of_nonneg_right hW0_sq (abs_nonneg _)
        _ ≤ (K₀ * L ^ 2 * (t - z) ^ 2) / t₁_lo :=
            div_le_div_of_nonneg_left (by positivity) ht₁_lop ht1_abs
        _ = C₀ * (t - z) ^ 2 := by dsimp only [C₀]; ring
    · dsimp only [morseG₁]
      split_ifs
      · have hp1 : |(iteratedDeriv 1 w ((ψ t - u) / T) / T) / t₁ (ψ t) ^ 2| ≤
            ((K₁ / T) * L ^ 2 / t₁_lo ^ 2) * (t - z) ^ 2 := by
          rw [abs_div, abs_div, abs_of_pos hTp, abs_pow]
          calc (|iteratedDeriv 1 w ((ψ t - u) / T)| / T) / |t₁ (ψ t)| ^ 2
              ≤ ((K₁ / T) * L ^ 2 * (t - z) ^ 2) / |t₁ (ψ t)| ^ 2 :=
                div_le_div_of_nonneg_right hW1_sq (by positivity)
            _ ≤ ((K₁ / T) * L ^ 2 * (t - z) ^ 2) / t₁_lo ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (pow_le_pow_left₀ ht₁_lop.le ht1_abs 2)
            _ = _ := by ring
        have hp2 : |w ((ψ t - u) / T) * t₂ (ψ t) / t₁ (ψ t) ^ 3| ≤
            (K₀ * L ^ 2 * t₂_hi / t₁_lo ^ 3) * (t - z) ^ 2 := by
          rw [abs_div, abs_mul, abs_pow]
          have hnum : |w ((ψ t - u) / T)| * |t₂ (ψ t)| ≤ (K₀ * L ^ 2 * (t - z) ^ 2) * t₂_hi :=
            mul_le_mul hW0_sq ht2p (abs_nonneg _) (by positivity)
          calc |w ((ψ t - u) / T)| * |t₂ (ψ t)| / |t₁ (ψ t)| ^ 3
              ≤ ((K₀ * L ^ 2 * (t - z) ^ 2) * t₂_hi) / |t₁ (ψ t)| ^ 3 :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ ≤ ((K₀ * L ^ 2 * (t - z) ^ 2) * t₂_hi) / t₁_lo ^ 3 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (pow_le_pow_left₀ ht₁_lop.le ht1_abs 3)
            _ = _ := by ring
        calc |iteratedDeriv 1 w ((ψ t - u) / T) / T / t₁ (ψ t) ^ 2 -
                w ((ψ t - u) / T) * t₂ (ψ t) / t₁ (ψ t) ^ 3|
            ≤ |(iteratedDeriv 1 w ((ψ t - u) / T) / T) / t₁ (ψ t) ^ 2| +
                |w ((ψ t - u) / T) * t₂ (ψ t) / t₁ (ψ t) ^ 3| := abs_sub _ _
          _ ≤ ((K₁ / T) * L ^ 2 / t₁_lo ^ 2) * (t - z) ^ 2 +
                (K₀ * L ^ 2 * t₂_hi / t₁_lo ^ 3) * (t - z) ^ 2 := add_le_add hp1 hp2
          _ = C₁ * (t - z) ^ 2 := by dsimp only [C₁]; ring
      · rw [abs_zero]; positivity
    · dsimp only [morseG₂]
      split_ifs
      · have hp1 : |(iteratedDeriv 2 w ((ψ t - u) / T) / T ^ 2) / t₁ (ψ t) ^ 3| ≤
            ((K₂ / T ^ 2) * L / t₁_lo ^ 3) * |t - z| := by
          rw [abs_div, abs_div, abs_of_pos (pow_pos hTp 2), abs_pow]
          calc (|iteratedDeriv 2 w ((ψ t - u) / T)| / T ^ 2) / |t₁ (ψ t)| ^ 3
              ≤ ((K₂ / T ^ 2) * L * |t - z|) / |t₁ (ψ t)| ^ 3 :=
                div_le_div_of_nonneg_right hW2_lin (by positivity)
            _ ≤ ((K₂ / T ^ 2) * L * |t - z|) / t₁_lo ^ 3 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (pow_le_pow_left₀ ht₁_lop.le ht1_abs 3)
            _ = _ := by ring
        have hp2 : |3 * (iteratedDeriv 1 w ((ψ t - u) / T) / T) * t₂ (ψ t) / t₁ (ψ t) ^ 4| ≤
            (3 * (K₁ / T) * L * t₂_hi / t₁_lo ^ 4) * |t - z| := by
          rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_div, abs_of_pos hTp, abs_pow]
          have hnum : 3 * (|iteratedDeriv 1 w ((ψ t - u) / T)| / T) * |t₂ (ψ t)| ≤
              3 * ((K₁ / T) * L * |t - z|) * t₂_hi :=
            mul_le_mul (mul_le_mul_of_nonneg_left hW1_lin (by norm_num)) ht2p (abs_nonneg _) (by positivity)
          calc 3 * (|iteratedDeriv 1 w ((ψ t - u) / T)| / T) * |t₂ (ψ t)| / |t₁ (ψ t)| ^ 4
              ≤ (3 * ((K₁ / T) * L * |t - z|) * t₂_hi) / |t₁ (ψ t)| ^ 4 :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ ≤ (3 * ((K₁ / T) * L * |t - z|) * t₂_hi) / t₁_lo ^ 4 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (pow_le_pow_left₀ ht₁_lop.le ht1_abs 4)
            _ = _ := by ring
        have hp3 : |w ((ψ t - u) / T) * t₃ (ψ t) / t₁ (ψ t) ^ 4| ≤
            (K₀ * L * t₃_hi / t₁_lo ^ 4) * |t - z| := by
          rw [abs_div, abs_mul, abs_pow]
          have hnum := mul_le_mul hW0_lin ht3p (abs_nonneg _) (by positivity)
          calc |w ((ψ t - u) / T)| * |t₃ (ψ t)| / |t₁ (ψ t)| ^ 4
              ≤ (K₀ * L * |t - z| * t₃_hi) / |t₁ (ψ t)| ^ 4 :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ ≤ (K₀ * L * |t - z| * t₃_hi) / t₁_lo ^ 4 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (pow_le_pow_left₀ ht₁_lop.le ht1_abs 4)
            _ = _ := by ring
        have hp4 : |3 * w ((ψ t - u) / T) * t₂ (ψ t) ^ 2 / t₁ (ψ t) ^ 5| ≤
            (3 * K₀ * L * t₂_hi ^ 2 / t₁_lo ^ 5) * |t - z| := by
          rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow, abs_pow]
          have ht2sq : |t₂ (ψ t)| ^ 2 ≤ t₂_hi ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht2p 2
          have hnum : 3 * |w ((ψ t - u) / T)| * |t₂ (ψ t)| ^ 2 ≤
              3 * (K₀ * L * |t - z|) * t₂_hi ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hW0_lin (by norm_num : (0 : ℝ) ≤ 3)) ht2sq (by positivity) (by positivity)
          calc 3 * |w ((ψ t - u) / T)| * |t₂ (ψ t)| ^ 2 / |t₁ (ψ t)| ^ 5
              ≤ (3 * (K₀ * L * |t - z|) * t₂_hi ^ 2) / |t₁ (ψ t)| ^ 5 :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ ≤ (3 * (K₀ * L * |t - z|) * t₂_hi ^ 2) / t₁_lo ^ 5 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (pow_le_pow_left₀ ht₁_lop.le ht1_abs 5)
            _ = _ := by ring
        have htri := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hp1 hp2)) hp3)) hp4)
        exact htri.trans_eq (by dsimp only [C₂]; ring)
      · rw [abs_zero]; positivity
  · have hnoo : t ∉ Set.Ioo a b := fun h => htab ⟨h.1.le, h.2.le⟩
    dsimp only [morseG, morseG₁, morseG₂]
    rw [ite_eq_right htab, ite_eq_right hnoo, ite_eq_right hnoo, abs_zero]
    exact ⟨by positivity, by positivity, by positivity⟩

private lemma morse_G_contDiff
    (u T y₀ : ℝ) (hTp : 0 < T) (hy₀J : y₀ ∈ Set.Icc u (u + T))
    (w : ℝ → ℝ) (hw_smooth : ∀ n : ℕ, ContDiff ℝ n w)
    (hw_supp : ∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) 1 → w x = 0)
    (tmap t₁ t₂ t₃ : ℝ → ℝ) (htmap0 : tmap y₀ = 0)
    (ht₁_d : ∀ y ∈ Set.Icc u (u + T), HasDerivAt tmap (t₁ y) y)
    (ht₁_c : ContinuousOn t₁ (Set.Icc u (u + T)))
    (ht₂_d : ∀ y ∈ Set.Icc u (u + T), HasDerivAt t₁ (t₂ y) y)
    (ht₃_d : ∀ y ∈ Set.Icc u (u + T), HasDerivAt t₂ (t₃ y) y)
    (ht₃_c : ContinuousOn t₃ (Set.Icc u (u + T)))
    (t₁_lo t₂_hi t₃_hi : ℝ) (ht₁_lop : 0 < t₁_lo) (ht₂_n : 0 ≤ t₂_hi) (ht₃_n : 0 ≤ t₃_hi)
    (ht₁_bd : ∀ y ∈ Set.Icc u (u + T), t₁_lo ≤ t₁ y)
    (ht₂_bd : ∀ y ∈ Set.Icc u (u + T), |t₂ y| ≤ t₂_hi)
    (ht₃_bd : ∀ y ∈ Set.Icc u (u + T), |t₃ y| ≤ t₃_hi) :
    let a := tmap u
    let b := tmap (u + T)
    ∃ ψ G : ℝ → ℝ, a ≤ 0 ∧ 0 ≤ b ∧ ContDiff ℝ 2 G ∧
      (∀ t : ℝ, t ∉ Set.Icc a b → G t = 0) ∧
      (∀ t ∈ Set.Icc a b, ψ t ∈ Set.Icc u (u + T) ∧ tmap (ψ t) = t) ∧
      (∀ y ∈ Set.Icc u (u + T), G (tmap y) * t₁ y = w ((y - u) / T)) ∧
      G 0 = w ((y₀ - u) / T) / t₁ y₀ ∧
      deriv G 0 = (iteratedDeriv 1 w ((y₀ - u) / T) / T) / t₁ y₀ ^ 2 -
        w ((y₀ - u) / T) * t₂ y₀ / t₁ y₀ ^ 3 ∧
      (∀ t : ℝ, iteratedDeriv 2 G t = morseG₂ u T w t₁ t₂ t₃ ψ a b t) := by
  let J := Set.Icc u (u + T)
  let a := tmap u
  let b := tmap (u + T)
  obtain ⟨ψ, ha0, h0b, hψa, hψb, hψ0, hψ_mem, hψ_oo, hψ_lip, hψ_d⟩ :=
    morse_inverse_lipschitz u T y₀ hTp hy₀J tmap t₁ htmap0 ht₁_d ht₁_c t₁_lo ht₁_lop ht₁_bd
  let G := morseG u T w t₁ ψ a b
  let G₁ := morseG₁ u T w t₁ t₂ ψ a b
  let G₂ := morseG₂ u T w t₁ t₂ t₃ ψ a b
  have ht₁_ne : ∀ y ∈ J, t₁ y ≠ 0 := fun y hy => (lt_of_lt_of_le ht₁_lop (ht₁_bd y hy)).ne'
  have hint := morse_G_interior_derivs u T a b hTp hw_smooth t₁ t₂ t₃ ψ hψ_oo hψ_d ht₂_d ht₃_d ht₃_c ht₁_ne
  obtain ⟨K0a, hK0ap, hK0a⟩ := w_taylor_zero hw_smooth hw_supp 2 0 (by norm_num)
  obtain ⟨K1a, hK1ap, hK1a⟩ := w_taylor_zero hw_smooth hw_supp 3 1 (by norm_num)
  obtain ⟨K2a, hK2ap, hK2a⟩ := w_taylor_zero hw_smooth hw_supp 3 2 (by norm_num)
  obtain ⟨Ca0, Ca1, Ca2, hCa0, _, _, hbd_a⟩ := morse_G_near_endpoint u T a b a hTp w t₁ t₂ t₃ ψ
    t₁_lo t₂_hi t₃_hi ht₁_lop ht₂_n ht₃_n (fun t ht => (hψ_mem t ht).1) ht₁_bd ht₂_bd ht₃_bd
    id (fun x hx => hx) K0a K1a K2a hK0ap.le hK1ap.le hK2ap.le
    (fun x hx => by simpa using hK0a x hx) (fun x hx => by simpa using hK1a x hx)
    (fun x hx => by simpa using hK2a x hx) ((1 / t₁_lo) / T) (by positivity) fun t ht => by
      have hsub : (ψ t - u) / T = (ψ t - ψ a) / T := by rw [hψa]
      have hl := hψ_lip t ht a ⟨le_rfl, ha0.trans h0b⟩
      have hnn : 0 ≤ (ψ t - u) / T := div_nonneg (sub_nonneg.mpr (hψ_mem t ht).1.1) hTp.le
      rw [← abs_of_nonneg hnn, hsub, abs_div, abs_of_pos hTp]
      exact (div_le_div_of_nonneg_right hl hTp.le).trans_eq (by ring)
  obtain ⟨K0b, hK0bp, hK0b⟩ := w_taylor_one hw_smooth hw_supp 2 0 (by norm_num)
  obtain ⟨K1b, hK1bp, hK1b⟩ := w_taylor_one hw_smooth hw_supp 3 1 (by norm_num)
  obtain ⟨K2b, hK2bp, hK2b⟩ := w_taylor_one hw_smooth hw_supp 3 2 (by norm_num)
  obtain ⟨Cb0, Cb1, Cb2, hCb0, _, _, hbd_b⟩ := morse_G_near_endpoint u T a b b hTp w t₁ t₂ t₃ ψ
    t₁_lo t₂_hi t₃_hi ht₁_lop ht₂_n ht₃_n (fun t ht => (hψ_mem t ht).1) ht₁_bd ht₂_bd ht₃_bd
    (fun x => 1 - x) (fun x hx => ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩)
    K0b K1b K2b hK0bp.le hK1bp.le hK2bp.le
    (fun x hx => by simpa using hK0b x hx) (fun x hx => by simpa using hK1b x hx)
    (fun x hx => by simpa using hK2b x hx) ((1 / t₁_lo) / T) (by positivity) fun t ht => by
      have hsub : 1 - (ψ t - u) / T = (ψ b - ψ t) / T := by rw [hψb]; field_simp [hTp.ne']; ring
      have hl := hψ_lip b ⟨ha0.trans h0b, le_rfl⟩ t ht
      rw [abs_sub_comm b t] at hl
      have hnn : 0 ≤ 1 - (ψ t - u) / T := sub_nonneg.mpr ((div_le_one hTp).mpr (by linarith [(hψ_mem t ht).1.2]))
      rw [← abs_of_nonneg hnn, hsub, abs_div, abs_of_pos hTp]
      exact (div_le_div_of_nonneg_right hl hTp.le).trans_eq (by ring)
  have hGa0 : G a = 0 := by
    dsimp only [G, morseG]; rw [ite_eq_left ⟨le_rfl, ha0.trans h0b⟩, hψa, sub_self, zero_div]
    rw [hw_supp 0 (fun h => h.1.false), zero_div]
  have hGb0 : G b = 0 := by
    dsimp only [G, morseG]; rw [ite_eq_left ⟨ha0.trans h0b, le_rfl⟩, hψb, add_sub_cancel_left, div_self hTp.ne']
    rw [hw_supp 1 (fun h => h.2.ne rfl), zero_div]
  have hG₁a0 : G₁ a = 0 := by dsimp only [G₁, morseG₁]; rw [ite_eq_right (fun h => h.1.false)]
  have hG₁b0 : G₁ b = 0 := by dsimp only [G₁, morseG₁]; rw [ite_eq_right (fun h => h.2.false)]
  have hG₂a0 : G₂ a = 0 := by dsimp only [G₂, morseG₂]; rw [ite_eq_right (fun h => h.1.false)]
  have hG₂b0 : G₂ b = 0 := by dsimp only [G₂, morseG₂]; rw [ite_eq_right (fun h => h.2.false)]
  have hderivs : ∀ t : ℝ, HasDerivAt G (G₁ t) t ∧ HasDerivAt G₁ (G₂ t) t ∧ ContinuousAt G₂ t := fun t => by
    rcases lt_or_ge t a with hlt | hge
    · have hnh : Set.Iio a ∈ 𝓝 t := isOpen_Iio.mem_nhds hlt
      have hnot : ∀ s ∈ Set.Iio a, s ∉ Set.Icc a b := fun s hs hcc => not_le.mpr hs hcc.1
      have hnoo : ∀ s ∈ Set.Iio a, s ∉ Set.Ioo a b := fun s hs hoo => not_lt.mpr hs.le hoo.1
      have hg0 : G =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem hnh fun s hs => by
        dsimp only [G, morseG]; exact ite_eq_right (hnot s hs)
      have hg10 : G₁ =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem hnh fun s hs => by
        dsimp only [G₁, morseG₁]; exact ite_eq_right (hnoo s hs)
      have hg20 : G₂ =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem hnh fun s hs => by
        dsimp only [G₂, morseG₂]; exact ite_eq_right (hnoo s hs)
      have ht1 : G₁ t = 0 := hg10.eq_of_nhds
      have ht2 : G₂ t = 0 := hg20.eq_of_nhds
      rw [ht1, ht2]
      exact ⟨(hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hg0,
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hg10,
        continuousAt_const.congr_of_eventuallyEq hg20⟩
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · rw [hG₁a0, hG₂a0]
        exact ⟨hasDerivAt_zero_of_abs_le_sq hGa0 hCa0 (Eventually.of_forall fun s => (hbd_a s).1),
          hasDerivAt_zero_of_abs_le_sq hG₁a0 (by positivity) (Eventually.of_forall fun s => (hbd_a s).2.1),
          continuousAt_zero_of_abs_le hG₂a0 (Eventually.of_forall fun s => (hbd_a s).2.2)⟩
      · rcases lt_trichotomy t b with htb | rfl | hbt
        · exact hint t ⟨hgt, htb⟩
        · rw [hG₁b0, hG₂b0]
          exact ⟨hasDerivAt_zero_of_abs_le_sq hGb0 hCb0 (Eventually.of_forall fun s => (hbd_b s).1),
            hasDerivAt_zero_of_abs_le_sq hG₁b0 (by positivity) (Eventually.of_forall fun s => (hbd_b s).2.1),
            continuousAt_zero_of_abs_le hG₂b0 (Eventually.of_forall fun s => (hbd_b s).2.2)⟩
        · have hnh : Set.Ioi b ∈ 𝓝 t := isOpen_Ioi.mem_nhds hbt
          have hnot : ∀ s ∈ Set.Ioi b, s ∉ Set.Icc a b := fun s hs hcc => not_le.mpr hs hcc.2
          have hnoo : ∀ s ∈ Set.Ioi b, s ∉ Set.Ioo a b := fun s hs hoo => not_lt.mpr (le_of_lt hs) hoo.2
          have hg0 : G =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem hnh fun s hs => by
            dsimp only [G, morseG]; exact ite_eq_right (hnot s hs)
          have hg10 : G₁ =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem hnh fun s hs => by
            dsimp only [G₁, morseG₁]; exact ite_eq_right (hnoo s hs)
          have hg20 : G₂ =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem hnh fun s hs => by
            dsimp only [G₂, morseG₂]; exact ite_eq_right (hnoo s hs)
          have ht1 : G₁ t = 0 := hg10.eq_of_nhds
          have ht2 : G₂ t = 0 := hg20.eq_of_nhds
          rw [ht1, ht2]
          exact ⟨(hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hg0,
            (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hg10,
            continuousAt_const.congr_of_eventuallyEq hg20⟩
  have hG_diff : Differentiable ℝ G := fun t => (hderivs t).1.differentiableAt
  have hdG : deriv G = G₁ := funext fun t => (hderivs t).1.deriv
  have hG₁_diff : Differentiable ℝ G₁ := fun t => (hderivs t).2.1.differentiableAt
  have hdG₁ : deriv G₁ = G₂ := funext fun t => (hderivs t).2.1.deriv
  have hG₂_c : Continuous G₂ := continuous_iff_continuousAt.mpr fun t => (hderivs t).2.2
  have hG₁_cd : ContDiff ℝ 1 G₁ := contDiff_one_iff_deriv.mpr ⟨hG₁_diff, by rw [hdG₁]; exact hG₂_c⟩
  have hG_cd : ContDiff ℝ 2 G := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hG_diff, fun h => absurd h (by decide), ?_⟩
    rw [hdG]; exact hG₁_cd
  have htmap_mono : MonotoneOn tmap J :=
    monotoneOn_of_deriv_nonneg (convex_Icc u (u + T))
      (fun y hy => (ht₁_d y hy).continuousAt.continuousWithinAt)
      (fun y hy => (ht₁_d y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [(ht₁_d y (interior_subset hy)).deriv]
        exact le_trans ht₁_lop.le (ht₁_bd y (interior_subset hy)))
  have hy_inj : ∀ y₁ ∈ J, ∀ y₂ ∈ J, tmap y₁ = tmap y₂ → y₁ = y₂ := fun y₁ hy₁ y₂ hy₂ heq => by
    have htmap_c : ContinuousOn tmap J := fun y hy => (ht₁_d y hy).continuousAt.continuousWithinAt
    rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
    · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope tmap t₁ hlt (htmap_c.mono (Set.Icc_subset_Icc hy₁.1 hy₂.2))
        fun y hy => ht₁_d y ⟨hy₁.1.trans hy.1.le, hy.2.le.trans hy₂.2⟩
      have hpos := ht₁_bd c ⟨hy₁.1.trans hc.1.le, hc.2.le.trans hy₂.2⟩
      rw [hsl, heq, sub_self, zero_div] at hpos
      linarith [ht₁_lop]
    · rfl
    · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope tmap t₁ hgt (htmap_c.mono (Set.Icc_subset_Icc hy₂.1 hy₁.2))
        fun y hy => ht₁_d y ⟨hy₂.1.trans hy.1.le, hy.2.le.trans hy₁.2⟩
      have hpos := ht₁_bd c ⟨hy₂.1.trans hc.1.le, hc.2.le.trans hy₁.2⟩
      rw [hsl, heq, sub_self, zero_div] at hpos
      linarith [ht₁_lop]
  refine ⟨ψ, G, ha0, h0b, hG_cd, ?_, hψ_mem, ?_, ?_, ?_, ?_⟩
  · intro t ht; dsimp only [G, morseG]; exact ite_eq_right ht
  · intro y hy
    have htab : tmap y ∈ Set.Icc a b := ⟨htmap_mono ⟨le_rfl, by linarith⟩ hy hy.1,
      htmap_mono hy ⟨by linarith, le_rfl⟩ hy.2⟩
    obtain ⟨hm, he⟩ := hψ_mem (tmap y) htab
    have hψy : ψ (tmap y) = y := hy_inj _ hm y hy he
    dsimp only [G, morseG]
    rw [ite_eq_left htab, hψy, div_mul_cancel₀ _ (ht₁_ne y hy)]
  · dsimp only [G, morseG]
    rw [ite_eq_left ⟨ha0, h0b⟩, hψ0]
  · rw [hdG]; dsimp only [G₁, morseG₁]
    by_cases h0oo : (0 : ℝ) ∈ Set.Ioo a b
    · rw [ite_eq_left h0oo, hψ0]
    · rw [ite_eq_right h0oo]
      have hx01 : (y₀ - u) / T = 0 ∨ (y₀ - u) / T = 1 := by
        have h0or : 0 = a ∨ 0 = b := by
          by_contra h
          push Not at h
          exact h0oo ⟨lt_of_le_of_ne ha0 h.1.symm, lt_of_le_of_ne h0b h.2⟩
        rcases h0or with h0a | h0b'
        · have hyu : y₀ = u := hy_inj y₀ hy₀J u ⟨le_rfl, by linarith⟩ (htmap0.trans h0a)
          left; rw [hyu, sub_self, zero_div]
        · have hyu : y₀ = u + T := hy_inj y₀ hy₀J (u + T) ⟨by linarith, le_rfl⟩ (htmap0.trans h0b')
          right; rw [hyu, add_sub_cancel_left, div_self hTp.ne']
      rcases hx01 with hx0 | hx1
      · rw [hx0, hw_supp 0 (fun h => h.1.false), w_iteratedDeriv_eq_zero_of_not_mem hw_smooth hw_supp 1 0
          (fun h => h.1.false)]; ring
      · rw [hx1, hw_supp 1 (fun h => h.2.ne rfl), w_iteratedDeriv_eq_zero_of_not_mem hw_smooth hw_supp 1 1
          (fun h => h.2.ne rfl)]; ring
  · intro t
    rw [iteratedDeriv_succ', iteratedDeriv_one, hdG, hdG₁]

private lemma morse_G_bounds
    (u T X y₀ : ℝ) (hTp : 0 < T) (hXp : 0 < X)
    (w : ℝ → ℝ) (D : ℕ → ℝ) (hD : ∀ j, 0 < D j)
    (M₀ M₁ M₂ : ℝ) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hw0 : ∀ x, |w x| ≤ M₀) (hw1 : ∀ x, |iteratedDeriv 1 w x| ≤ M₁)
    (hw2 : ∀ x, |iteratedDeriv 2 w x| ≤ M₂)
    (t₁ t₂ t₃ ψ G : ℝ → ℝ) (a b : ℝ)
    (hψ_mem : ∀ t ∈ Set.Icc a b, ψ t ∈ Set.Icc u (u + T))
    (hy₀J : y₀ ∈ Set.Icc u (u + T))
    (c₁ C₂ C₃ : ℝ) (hc₁p : 0 < c₁) (hC₂p : 0 < C₂) (hC₃p : 0 < C₃)
    (ht₁_bd : ∀ y ∈ Set.Icc u (u + T), c₁ / Real.sqrt X ≤ t₁ y)
    (ht₂_bd : ∀ y ∈ Set.Icc u (u + T), |t₂ y| ≤ C₂ * D 3 / (X * Real.sqrt X))
    (ht₃_bd : ∀ y ∈ Set.Icc u (u + T), |t₃ y| ≤ C₃ * (D 3 ^ 2 + D 4) / (X ^ 2 * Real.sqrt X))
    (hG0_eq : G 0 = w ((y₀ - u) / T) / t₁ y₀)
    (hG'0_eq : deriv G 0 = (iteratedDeriv 1 w ((y₀ - u) / T) / T) / t₁ y₀ ^ 2 -
      w ((y₀ - u) / T) * t₂ y₀ / t₁ y₀ ^ 3)
    (hG2_eq : ∀ t : ℝ, iteratedDeriv 2 G t = morseG₂ u T w t₁ t₂ t₃ ψ a b t) :
    let C_S := M₀ / c₁ + (M₁ / c₁ ^ 2 + M₀ * C₂ * D 3 / c₁ ^ 3) +
      (M₂ / c₁ ^ 3 + 3 * M₁ * C₂ * D 3 / c₁ ^ 4 + M₀ * C₃ * (D 3 ^ 2 + D 4) / c₁ ^ 4 +
        3 * M₀ * C₂ ^ 2 * D 3 ^ 2 / c₁ ^ 5) + 1
    let S := C_S * Real.sqrt X
    let α := X / T ^ 2 + 1 / X
    0 < C_S ∧ 0 < S ∧ |G 0| ≤ S ∧ |deriv G 0| ≤ S * Real.sqrt α ∧
      ∀ t : ℝ, |iteratedDeriv 2 G t| ≤ S * α := by
  intro C_S S α
  have hD3p := hD 3
  have hD4p := hD 4
  have hCSp : 0 < C_S := by positivity
  have hSp : 0 < S := by positivity
  have hαp : 0 < α := by positivity
  have hsqX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXp
  have hinv_t1 : ∀ y ∈ Set.Icc u (u + T), 1 / |t₁ y| ≤ Real.sqrt X / c₁ := fun y hy => by
    have hpos : 0 < c₁ / Real.sqrt X := by positivity
    have h1 := one_div_le_one_div_of_le hpos ((ht₁_bd y hy).trans (le_abs_self _))
    simpa [one_div_div] using h1
  have hG0_bd : |G 0| ≤ S := by
    have hrem : (0 : ℝ) ≤ (M₁ / c₁ ^ 2 + M₀ * C₂ * D 3 / c₁ ^ 3) +
        (M₂ / c₁ ^ 3 + 3 * M₁ * C₂ * D 3 / c₁ ^ 4 + M₀ * C₃ * (D 3 ^ 2 + D 4) / c₁ ^ 4 +
          3 * M₀ * C₂ ^ 2 * D 3 ^ 2 / c₁ ^ 5) + 1 := by positivity
    rw [hG0_eq, abs_div]
    calc |w ((y₀ - u) / T)| / |t₁ y₀| = |w ((y₀ - u) / T)| * (1 / |t₁ y₀|) := by rw [div_eq_mul_one_div]
      _ ≤ M₀ * (Real.sqrt X / c₁) := mul_le_mul (hw0 _) (hinv_t1 y₀ hy₀J) (by positivity) hM₀.le
      _ = (M₀ / c₁) * Real.sqrt X := by ring
      _ ≤ C_S * Real.sqrt X := mul_le_mul_of_nonneg_right (by dsimp only [C_S]; linarith [hrem]) hsqX.le
  have hsq_alpha1 : Real.sqrt X / T ≤ Real.sqrt α := by
    have h1 : (Real.sqrt X / T) ^ 2 ≤ α := by
      rw [div_pow, Real.sq_sqrt hXp.le]; dsimp only [α]; linarith [show (0 : ℝ) ≤ 1 / X by positivity]
    calc Real.sqrt X / T = Real.sqrt ((Real.sqrt X / T) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt α := Real.sqrt_le_sqrt h1
  have hsq_alpha2 : 1 / Real.sqrt X ≤ Real.sqrt α := by
    have h1 : (1 / Real.sqrt X) ^ 2 ≤ α := by
      rw [div_pow, one_pow, Real.sq_sqrt hXp.le]; dsimp only [α]; linarith [show (0 : ℝ) ≤ X / T ^ 2 by positivity]
    calc 1 / Real.sqrt X = Real.sqrt ((1 / Real.sqrt X) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt α := Real.sqrt_le_sqrt h1
  have hG'0_bd : |deriv G 0| ≤ S * Real.sqrt α := by
    rw [hG'0_eq]
    have hy_inv := hinv_t1 y₀ hy₀J
    have hp1 : |(iteratedDeriv 1 w ((y₀ - u) / T) / T) / t₁ y₀ ^ 2| ≤
        (M₁ / c₁ ^ 2) * Real.sqrt X * Real.sqrt α := by
      rw [abs_div, abs_div, abs_of_pos hTp, abs_pow]
      have hsq_inv : (1 / |t₁ y₀|) ^ 2 ≤ (Real.sqrt X / c₁) ^ 2 := pow_le_pow_left₀ (by positivity) hy_inv 2
      calc (|iteratedDeriv 1 w ((y₀ - u) / T)| / T) / |t₁ y₀| ^ 2
          = (|iteratedDeriv 1 w ((y₀ - u) / T)| / T) * (1 / |t₁ y₀|) ^ 2 := by rw [div_eq_mul_one_div, one_div_pow]
        _ ≤ (M₁ / T) * (Real.sqrt X / c₁) ^ 2 :=
            mul_le_mul (div_le_div_of_nonneg_right (hw1 _) hTp.le) hsq_inv (by positivity) (by positivity)
        _ = (M₁ / c₁ ^ 2) * Real.sqrt X * (Real.sqrt X / T) := by
            have h2 : (M₁ / T) * (Real.sqrt X / c₁) ^ 2 = (M₁ / c₁ ^ 2) * (Real.sqrt X ^ 2 / T) := by ring
            have h3 : (M₁ / c₁ ^ 2) * Real.sqrt X * (Real.sqrt X / T) = (M₁ / c₁ ^ 2) * (Real.sqrt X ^ 2 / T) := by ring
            rw [h2, h3]
        _ ≤ (M₁ / c₁ ^ 2) * Real.sqrt X * Real.sqrt α :=
            mul_le_mul_of_nonneg_left hsq_alpha1 (by positivity)
    have hp2 : |w ((y₀ - u) / T) * t₂ y₀ / t₁ y₀ ^ 3| ≤
        (M₀ * C₂ * D 3 / c₁ ^ 3) * Real.sqrt X * Real.sqrt α := by
      rw [abs_div, abs_mul, abs_pow]
      have hcub_inv : (1 / |t₁ y₀|) ^ 3 ≤ (Real.sqrt X / c₁) ^ 3 := pow_le_pow_left₀ (by positivity) hy_inv 3
      calc |w ((y₀ - u) / T)| * |t₂ y₀| / |t₁ y₀| ^ 3
          = (|w ((y₀ - u) / T)| * |t₂ y₀|) * (1 / |t₁ y₀|) ^ 3 := by rw [div_eq_mul_one_div, one_div_pow]
        _ ≤ (M₀ * (C₂ * D 3 / (X * Real.sqrt X))) * (Real.sqrt X / c₁) ^ 3 :=
            mul_le_mul (mul_le_mul (hw0 _) (ht₂_bd y₀ hy₀J) (abs_nonneg _) hM₀.le) hcub_inv (by positivity) (by positivity)
        _ = (M₀ * C₂ * D 3 / c₁ ^ 3) * Real.sqrt X * (1 / Real.sqrt X) := by
            have h3 : (Real.sqrt X) ^ 3 = X * Real.sqrt X := by
              rw [pow_succ, Real.sq_sqrt hXp.le]
            rw [div_pow, h3]
            field_simp [hXp.ne', hsqX.ne', hc₁p.ne']
        _ ≤ (M₀ * C₂ * D 3 / c₁ ^ 3) * Real.sqrt X * Real.sqrt α :=
            mul_le_mul_of_nonneg_left hsq_alpha2 (by positivity)
    have hrem : (0 : ℝ) ≤ M₀ / c₁ + (M₂ / c₁ ^ 3 + 3 * M₁ * C₂ * D 3 / c₁ ^ 4 +
        M₀ * C₃ * (D 3 ^ 2 + D 4) / c₁ ^ 4 + 3 * M₀ * C₂ ^ 2 * D 3 ^ 2 / c₁ ^ 5) + 1 := by positivity
    calc |iteratedDeriv 1 w ((y₀ - u) / T) / T / t₁ y₀ ^ 2 - w ((y₀ - u) / T) * t₂ y₀ / t₁ y₀ ^ 3|
        ≤ |(iteratedDeriv 1 w ((y₀ - u) / T) / T) / t₁ y₀ ^ 2| + |w ((y₀ - u) / T) * t₂ y₀ / t₁ y₀ ^ 3| := abs_sub _ _
      _ ≤ (M₁ / c₁ ^ 2) * Real.sqrt X * Real.sqrt α + (M₀ * C₂ * D 3 / c₁ ^ 3) * Real.sqrt X * Real.sqrt α := add_le_add hp1 hp2
      _ = (M₁ / c₁ ^ 2 + M₀ * C₂ * D 3 / c₁ ^ 3) * (Real.sqrt X * Real.sqrt α) := by ring
      _ ≤ C_S * (Real.sqrt X * Real.sqrt α) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C_S]; linarith [hrem]) (by positivity)
      _ = S * Real.sqrt α := by dsimp only [S]; ring
  have h_inv_T : 1 / T ≤ α := by
    have hsq : 0 ≤ (Real.sqrt X / T - 1 / Real.sqrt X) ^ 2 := sq_nonneg _
    have hexp : (Real.sqrt X / T - 1 / Real.sqrt X) ^ 2 = X / T ^ 2 + 1 / X - 2 / T := by
      have h1 : (Real.sqrt X / T) * (1 / Real.sqrt X) = 1 / T := by
        field_simp [hsqX.ne', hTp.ne']
      calc (Real.sqrt X / T - 1 / Real.sqrt X) ^ 2
          = (Real.sqrt X / T) ^ 2 + (1 / Real.sqrt X) ^ 2 - 2 * ((Real.sqrt X / T) * (1 / Real.sqrt X)) := by ring
        _ = X / T ^ 2 + 1 / X - 2 / T := by
            simp only [div_pow, one_pow, Real.sq_sqrt hXp.le, h1]; ring
    dsimp only [α]
    have h2t : 2 / T ≤ X / T ^ 2 + 1 / X := by linarith
    have h1t : 1 / T ≤ 2 / T := div_le_div_of_nonneg_right (by norm_num) hTp.le
    exact h1t.trans h2t
  have hG2_bd : ∀ t : ℝ, |iteratedDeriv 2 G t| ≤ S * α := fun t => by
    rw [hG2_eq t]; dsimp only [morseG₂]
    split_ifs with ht
    · have hyJ := hψ_mem t ⟨ht.1.le, ht.2.le⟩
      have hy_inv := hinv_t1 (ψ t) hyJ
      have h3sqrt : (Real.sqrt X) ^ 3 = X * Real.sqrt X := by rw [pow_succ, Real.sq_sqrt hXp.le]
      have h4sqrt : (Real.sqrt X) ^ 4 = X ^ 2 := by
        calc (Real.sqrt X) ^ 4 = (Real.sqrt X ^ 2) ^ 2 := by ring
          _ = X ^ 2 := by rw [Real.sq_sqrt hXp.le]
      have h5sqrt : (Real.sqrt X) ^ 5 = X ^ 2 * Real.sqrt X := by rw [pow_succ, h4sqrt]
      have hp1 : |(iteratedDeriv 2 w ((ψ t - u) / T) / T ^ 2) / t₁ (ψ t) ^ 3| ≤
          (M₂ / c₁ ^ 3) * Real.sqrt X * α := by
        rw [abs_div, abs_div, abs_of_pos (pow_pos hTp 2), abs_pow]
        have hinv3 := pow_le_pow_left₀ (by positivity) hy_inv 3
        calc (|iteratedDeriv 2 w ((ψ t - u) / T)| / T ^ 2) / |t₁ (ψ t)| ^ 3
            = (|iteratedDeriv 2 w ((ψ t - u) / T)| / T ^ 2) * (1 / |t₁ (ψ t)|) ^ 3 := by rw [div_eq_mul_one_div, one_div_pow]
          _ ≤ (M₂ / T ^ 2) * (Real.sqrt X / c₁) ^ 3 :=
              mul_le_mul (div_le_div_of_nonneg_right (hw2 _) (by positivity)) hinv3 (by positivity) (by positivity)
          _ = (M₂ / c₁ ^ 3) * Real.sqrt X * (X / T ^ 2) := by rw [div_pow, h3sqrt]; ring
          _ ≤ (M₂ / c₁ ^ 3) * Real.sqrt X * α := mul_le_mul_of_nonneg_left
              (by dsimp only [α]; linarith [show (0 : ℝ) ≤ 1 / X by positivity]) (by positivity)
      have hp2 : |3 * (iteratedDeriv 1 w ((ψ t - u) / T) / T) * t₂ (ψ t) / t₁ (ψ t) ^ 4| ≤
          (3 * M₁ * C₂ * D 3 / c₁ ^ 4) * Real.sqrt X * α := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_div, abs_of_pos hTp, abs_pow]
        have hinv4 := pow_le_pow_left₀ (by positivity) hy_inv 4
        have hnum : 3 * (|iteratedDeriv 1 w ((ψ t - u) / T)| / T) * |t₂ (ψ t)| ≤
            3 * (M₁ / T) * (C₂ * D 3 / (X * Real.sqrt X)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hw1 _) hTp.le) (by norm_num : (0 : ℝ) ≤ 3))
            (ht₂_bd (ψ t) hyJ) (abs_nonneg _) (by positivity)
        calc 3 * (|iteratedDeriv 1 w ((ψ t - u) / T)| / T) * |t₂ (ψ t)| / |t₁ (ψ t)| ^ 4
            = (3 * (|iteratedDeriv 1 w ((ψ t - u) / T)| / T) * |t₂ (ψ t)|) * (1 / |t₁ (ψ t)|) ^ 4 := by
                rw [div_eq_mul_one_div, one_div_pow]
          _ ≤ (3 * (M₁ / T) * (C₂ * D 3 / (X * Real.sqrt X))) * (Real.sqrt X / c₁) ^ 4 :=
              mul_le_mul hnum hinv4 (by positivity) (by positivity)
          _ = (3 * M₁ * C₂ * D 3 / c₁ ^ 4) * Real.sqrt X * (1 / T) := by
              rw [div_pow, h4sqrt]; field_simp [hXp.ne', hsqX.ne', hc₁p.ne', hTp.ne']
              rw [Real.sq_sqrt hXp.le]
          _ ≤ (3 * M₁ * C₂ * D 3 / c₁ ^ 4) * Real.sqrt X * α := mul_le_mul_of_nonneg_left h_inv_T (by positivity)
      have hp3 : |w ((ψ t - u) / T) * t₃ (ψ t) / t₁ (ψ t) ^ 4| ≤
          (M₀ * C₃ * (D 3 ^ 2 + D 4) / c₁ ^ 4) * Real.sqrt X * α := by
        rw [abs_div, abs_mul, abs_pow]
        have hinv4 := pow_le_pow_left₀ (by positivity) hy_inv 4
        have hnum := mul_le_mul (hw0 ((ψ t - u) / T)) (ht₃_bd (ψ t) hyJ) (abs_nonneg _) hM₀.le
        calc |w ((ψ t - u) / T)| * |t₃ (ψ t)| / |t₁ (ψ t)| ^ 4
            = (|w ((ψ t - u) / T)| * |t₃ (ψ t)|) * (1 / |t₁ (ψ t)|) ^ 4 := by rw [div_eq_mul_one_div, one_div_pow]
          _ ≤ (M₀ * (C₃ * (D 3 ^ 2 + D 4) / (X ^ 2 * Real.sqrt X))) * (Real.sqrt X / c₁) ^ 4 :=
              mul_le_mul hnum hinv4 (by positivity) (by positivity)
          _ = (M₀ * C₃ * (D 3 ^ 2 + D 4) / c₁ ^ 4) * Real.sqrt X * (1 / X) := by
              rw [div_pow, h4sqrt]; field_simp [hXp.ne', hsqX.ne', hc₁p.ne']
              exact (Real.sq_sqrt hXp.le).symm
          _ ≤ (M₀ * C₃ * (D 3 ^ 2 + D 4) / c₁ ^ 4) * Real.sqrt X * α := mul_le_mul_of_nonneg_left
              (by dsimp only [α]; linarith [show (0 : ℝ) ≤ X / T ^ 2 by positivity]) (by positivity)
      have hp4 : |3 * w ((ψ t - u) / T) * t₂ (ψ t) ^ 2 / t₁ (ψ t) ^ 5| ≤
          (3 * M₀ * C₂ ^ 2 * D 3 ^ 2 / c₁ ^ 5) * Real.sqrt X * α := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow, abs_pow]
        have hinv5 := pow_le_pow_left₀ (by positivity) hy_inv 5
        have ht2sq : |t₂ (ψ t)| ^ 2 ≤ (C₂ * D 3 / (X * Real.sqrt X)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (ht₂_bd (ψ t) hyJ) 2
        have hnum : 3 * |w ((ψ t - u) / T)| * |t₂ (ψ t)| ^ 2 ≤
            3 * M₀ * (C₂ * D 3 / (X * Real.sqrt X)) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hw0 _) (by norm_num : (0 : ℝ) ≤ 3)) ht2sq (by positivity) (by positivity)
        calc 3 * |w ((ψ t - u) / T)| * |t₂ (ψ t)| ^ 2 / |t₁ (ψ t)| ^ 5
            = (3 * |w ((ψ t - u) / T)| * |t₂ (ψ t)| ^ 2) * (1 / |t₁ (ψ t)|) ^ 5 := by
                rw [div_eq_mul_one_div, one_div_pow]
          _ ≤ (3 * M₀ * (C₂ * D 3 / (X * Real.sqrt X)) ^ 2) * (Real.sqrt X / c₁) ^ 5 :=
              mul_le_mul hnum hinv5 (by positivity) (by positivity)
          _ = (3 * M₀ * C₂ ^ 2 * D 3 ^ 2 / c₁ ^ 5) * Real.sqrt X * (1 / X) := by
              have hxx : (X * Real.sqrt X) ^ 2 = X ^ 3 := by
                rw [mul_pow, Real.sq_sqrt hXp.le]; ring
              rw [div_pow, div_pow, h5sqrt, mul_pow, hxx]
              field_simp [hXp.ne', hsqX.ne', hc₁p.ne']
          _ ≤ (3 * M₀ * C₂ ^ 2 * D 3 ^ 2 / c₁ ^ 5) * Real.sqrt X * α := mul_le_mul_of_nonneg_left
              (by dsimp only [α]; linarith [show (0 : ℝ) ≤ X / T ^ 2 by positivity]) (by positivity)
      have htri := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hp1 hp2)) hp3)) hp4)
      have hsum : (M₂ / c₁ ^ 3) * Real.sqrt X * α + (3 * M₁ * C₂ * D 3 / c₁ ^ 4) * Real.sqrt X * α +
          (M₀ * C₃ * (D 3 ^ 2 + D 4) / c₁ ^ 4) * Real.sqrt X * α +
          (3 * M₀ * C₂ ^ 2 * D 3 ^ 2 / c₁ ^ 5) * Real.sqrt X * α =
          (M₂ / c₁ ^ 3 + 3 * M₁ * C₂ * D 3 / c₁ ^ 4 + M₀ * C₃ * (D 3 ^ 2 + D 4) / c₁ ^ 4 +
            3 * M₀ * C₂ ^ 2 * D 3 ^ 2 / c₁ ^ 5) * (Real.sqrt X * α) := by ring
      rw [hsum] at htri
      have hrem : (0 : ℝ) ≤ M₀ / c₁ + (M₁ / c₁ ^ 2 + M₀ * C₂ * D 3 / c₁ ^ 3) + 1 := by positivity
      have hC_le : M₂ / c₁ ^ 3 + 3 * M₁ * C₂ * D 3 / c₁ ^ 4 + M₀ * C₃ * (D 3 ^ 2 + D 4) / c₁ ^ 4 +
          3 * M₀ * C₂ ^ 2 * D 3 ^ 2 / c₁ ^ 5 ≤ C_S := by dsimp only [C_S]; linarith [hrem]
      calc _ ≤ (M₂ / c₁ ^ 3 + 3 * M₁ * C₂ * D 3 / c₁ ^ 4 + M₀ * C₃ * (D 3 ^ 2 + D 4) / c₁ ^ 4 +
            3 * M₀ * C₂ ^ 2 * D 3 ^ 2 / c₁ ^ 5) * (Real.sqrt X * α) := htri
        _ ≤ C_S * (Real.sqrt X * α) := mul_le_mul_of_nonneg_right hC_le (by positivity)
        _ = S * α := by dsimp only [S]; ring
    · rw [abs_zero]; positivity
  refine ⟨hCSp, hSp, hG0_bd, hG'0_bd, hG2_bd⟩

private lemma morse_change_of_vars
    (u T Θ : ℝ) (hTp : 0 < T) (W tmap t₁ G : ℝ → ℝ) (φ : ℝ → ℝ)
    (hW_supp : ∀ y : ℝ, y ∉ Set.Ioc u (u + T) → W y = 0)
    (hG_supp : ∀ t : ℝ, t ∉ Set.Icc (tmap u) (tmap (u + T)) → G t = 0)
    (hGa : G (tmap u) = 0)
    (hab : tmap u ≤ tmap (u + T))
    (htmap_d : ∀ y ∈ Set.Icc u (u + T), HasDerivAt tmap (t₁ y) y)
    (ht₁_nn : ∀ y ∈ Set.Icc u (u + T), 0 ≤ t₁ y)
    (hGt : ∀ y ∈ Set.Icc u (u + T), G (tmap y) * t₁ y = W y)
    (hphase : ∀ y ∈ Set.Icc u (u + T), φ y = Θ - tmap y ^ 2 / 2) :
    (∫ y : ℝ, (W y : ℂ) * Complex.exp (Complex.I * (φ y : ℂ))) =
      Complex.exp (Complex.I * (Θ : ℂ)) *
        ∫ t : ℝ, (G t : ℂ) * Complex.exp (-Complex.I * ((t ^ 2 / 2 : ℝ) : ℂ)) := by
  let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
  let g : ℝ → ℂ := fun t => (G t : ℂ) * Complex.exp (-Complex.I * ((t ^ 2 / 2 : ℝ) : ℂ))
  have h1 : (∫ y : ℝ, (W y : ℂ) * e (φ y)) = ∫ y in u..(u + T), (W y : ℂ) * e (φ y) := by
    have hset : (∫ y : ℝ, (W y : ℂ) * e (φ y)) = ∫ y in Set.Ioc u (u + T), (W y : ℂ) * e (φ y) := by
      rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro y hy
      rw [hW_supp y hy, Complex.ofReal_zero, zero_mul]
    rw [hset, ← intervalIntegral.integral_of_le (by linarith : u ≤ u + T)]
  have h2 : ∫ y in u..(u + T), (W y : ℂ) * e (φ y) =
      e Θ * ∫ y in u..(u + T), t₁ y • (g ∘ tmap) y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by linarith : u ≤ u + T)] at hy
    have hexp : e (φ y) = e Θ * Complex.exp (-Complex.I * ((tmap y ^ 2 / 2 : ℝ) : ℂ)) := by
      dsimp only [e]; rw [← Complex.exp_add]; congr 1; rw [hphase y hy]; push_cast; ring
    rw [hexp, Function.comp_apply, Complex.real_smul]
    have hGt_c : (G (tmap y) : ℂ) * (t₁ y : ℂ) = (W y : ℂ) := by exact_mod_cast hGt y hy
    dsimp only [g]
    calc (W y : ℂ) * (e Θ * Complex.exp (-Complex.I * ((tmap y ^ 2 / 2 : ℝ) : ℂ)))
        = e Θ * ((W y : ℂ) * Complex.exp (-Complex.I * ((tmap y ^ 2 / 2 : ℝ) : ℂ))) := by ring
      _ = e Θ * ((t₁ y : ℂ) * ((G (tmap y) : ℂ) * Complex.exp (-Complex.I * ((tmap y ^ 2 / 2 : ℝ) : ℂ)))) := by
          rw [← hGt_c]; ring
  have hcv : ∫ y in u..(u + T), t₁ y • (g ∘ tmap) y = ∫ t in tmap u..tmap (u + T), g t := by
    refine intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg ?_ ?_ ?_
    · rw [Set.uIcc_of_le (by linarith : u ≤ u + T)]
      exact fun y hy => (htmap_d y hy).continuousAt.continuousWithinAt
    · rw [min_eq_left (by linarith : u ≤ u + T), max_eq_right (by linarith : u ≤ u + T)]
      exact fun y hy => htmap_d y ⟨hy.1.le, hy.2.le⟩
    · rw [min_eq_left (by linarith : u ≤ u + T), max_eq_right (by linarith : u ≤ u + T)]
      exact fun y hy => ht₁_nn y ⟨hy.1.le, hy.2.le⟩
  have h3 : (∫ t in tmap u..tmap (u + T), g t) = ∫ t : ℝ, g t := by
    rw [intervalIntegral.integral_of_le hab]
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    by_cases hcc : t ∈ Set.Icc (tmap u) (tmap (u + T))
    · have hta : t = tmap u := le_antisymm (not_lt.mp fun hlt => ht ⟨hlt, hcc.2⟩) hcc.1
      dsimp only [g]; rw [hta, hGa, Complex.ofReal_zero, zero_mul]
    · dsimp only [g]; rw [hG_supp t hcc, Complex.ofReal_zero, zero_mul]
  rw [h1, h2, hcv, h3]

lemma stationary_phase_inW
    (w : ℝ → ℝ) (D : ℕ → ℝ)
    (hw_smooth : ∀ order : ℕ, ContDiff ℝ order w)
    (hw_supp : ∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) 1 → w x = 0)
    (hD : ∀ j, 0 < D j) :
    ∃ C_morse : ℝ, 0 < C_morse ∧
      ∀ (X u T : ℝ) (B : ℝ → ℝ) (k : ℕ) (y₀ : ℝ),
        2 ≤ X → 0 < T → X / T ^ 2 + 1 / X ≤ 1 / 4 →
        (∀ order : ℕ, ContDiff ℝ order B) →
        (∀ y ∈ Set.Icc u (u + T),
          5 / 7 ≤ 2 * Real.pi * deriv (fun t => Real.exp (-deriv B t)) y ∧
          2 * Real.pi * deriv (fun t => Real.exp (-deriv B t)) y ≤ 5 / 3) →
        (∀ j : ℕ, 2 ≤ j → ∀ y ∈ Set.Icc u (u + T),
          |iteratedDeriv j B y| ≤ D j * X ^ ((1 : ℤ) - (j : ℤ))) →
        X / 2 ≤ Real.exp (-deriv B u) →
        Real.exp (-deriv B (u + T)) ≤ 2 * X →
        y₀ ∈ Set.Icc u (u + T) →
        Real.exp (-deriv B y₀) = (k : ℝ) →
        Real.exp (-deriv B u) ≤ (k : ℝ) →
        (k : ℝ) ≤ Real.exp (-deriv B (u + T)) →
        let W : ℝ → ℝ := fun y => w ((y - u) / T)
        let Θ : ℝ := B y₀ + y₀ * Real.log k
        let M : ℝ := W y₀ * Real.sqrt (2 * Real.pi / |iteratedDeriv 2 B y₀|)
        let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
        ‖(∫ y : ℝ, (W y : ℂ) * e (B y + y * Real.log k)) - (M : ℂ) * e (Θ - Real.pi / 4)‖ ≤
          C_morse * Real.sqrt X * (X / T ^ 2 + 1 / X) := by
  obtain ⟨M₀, hM₀, hw0_orig⟩ := w_deriv_bound hw_smooth hw_supp 0
  have hw0 : ∀ x : ℝ, |w x| ≤ M₀ := fun x => by simpa only [iteratedDeriv_zero] using hw0_orig x
  obtain ⟨M₁, hM₁, hw1⟩ := w_deriv_bound hw_smooth hw_supp 1
  obtain ⟨M₂, hM₂, hw2⟩ := w_deriv_bound hw_smooth hw_supp 2
  let c₀ : ℝ := 5 / (28 * Real.pi)
  let C₀ : ℝ := 5 / (3 * Real.pi)
  let c₁ : ℝ := c₀ / Real.sqrt C₀
  let C₁ : ℝ := C₀ / Real.sqrt c₀
  let C₂ : ℝ := 4 * C₀ / (2 * c₀ * Real.sqrt c₀)
  let C₃ : ℝ := (8 * C₀ ^ 2 + 28 * C₀) / (4 * c₀ ^ 2 * Real.sqrt c₀)
  let C_S : ℝ := M₀ / c₁ + (M₁ / c₁ ^ 2 + M₀ * C₂ * D 3 / c₁ ^ 3) +
    (M₂ / c₁ ^ 3 + 3 * M₁ * C₂ * D 3 / c₁ ^ 4 + M₀ * C₃ * (D 3 ^ 2 + D 4) / c₁ ^ 4 +
      3 * M₀ * C₂ ^ 2 * D 3 ^ 2 / c₁ ^ 5) + 1
  have hc₀p : 0 < c₀ := by positivity
  have hC₀p : 0 < C₀ := by positivity
  have hc₁p : 0 < c₁ := by positivity
  have hC₁p : 0 < C₁ := by positivity
  have hC₂p : 0 < C₂ := by positivity
  have hC₃p : 0 < C₃ := by positivity
  have hD3p := hD 3
  have hD4p := hD 4
  have hCSp : 0 < C_S := by positivity
  refine ⟨600 * C_S, by positivity, fun X u T B k y₀ hX2 hTp hα1 hB hs hB_bd hYu hYuT hy₀J hk_eq _ _ => ?_⟩
  intro W Θ M e
  have hXp : 0 < X := by linarith
  have hk_pos : 0 < (k : ℝ) := by rw [← hk_eq]; exact Real.exp_pos _
  have hcrit : deriv B y₀ + Real.log k = 0 := by
    have hlog := congrArg Real.log hk_eq
    rw [Real.log_exp] at hlog
    linarith
  have hαp : 0 < X / T ^ 2 + 1 / X := by positivity
  let J := Set.Icc u (u + T)
  let q := morseQ B y₀
  let r := morseR B y₀
  obtain ⟨hqr_bd, q', q'', r', r'', hq_d, hq'_d, hr_d, hr'_d, hq''_c, hr''_c, hqr_deriv_bd⟩ :=
    morse_qr_derivs hB hXp hB_bd ((scan_deriv_bounds hB hXp hTp hs hYu hYuT).2.2.1) hy₀J
  obtain ⟨_, hmorse_id⟩ := morse_phi_id k hB hcrit
  have hq_pos : ∀ y ∈ J, 0 < q y := fun y hy => by
    have h1 := (hqr_bd y hy).1
    have h2 : 0 < 5 / (28 * Real.pi) / X := by positivity
    exact h2.trans_le h1
  have htmap_d : ∀ y ∈ J, HasDerivAt (morseTmap B y₀) (morseTmap1 q r y) y := fun y hy =>
    morse_tmap_hasDerivAt k hB hXp hcrit q' hq_d hq_pos y hy
  obtain ⟨_, ht1_d, ht2_d, ht3_c, ht1_bd, ht2_bd, ht3_bd⟩ :=
    morse_tmap_derivs_2_3 hXp hD hq_d hq'_d hr_d hr'_d hq''_c hr''_c hqr_bd hqr_deriv_bd
  let tmap := morseTmap B y₀
  let t₁ := morseTmap1 q r
  let t₂ := morseTmap2 q q' r r'
  let t₃ := morseTmap3 q q' q'' r r' r''
  have ht₁_c : ContinuousOn t₁ J := fun y hy => (ht1_d y hy).continuousAt.continuousWithinAt
  have htmap0 : tmap y₀ = 0 := by dsimp only [tmap, morseTmap]; simp
  obtain ⟨ψ, G, ha0, h0b, hG_cd, hG_supp, hψ_mem, hGt, hG0_eq, hG'0_eq, hG2_eq⟩ :=
    morse_G_contDiff u T y₀ hTp hy₀J w hw_smooth hw_supp tmap t₁ t₂ t₃ htmap0
      htmap_d ht₁_c ht1_d ht2_d ht3_c (c₁ / Real.sqrt X) (C₂ * D 3 / (X * Real.sqrt X))
      (C₃ * (D 3 ^ 2 + D 4) / (X ^ 2 * Real.sqrt X)) (by positivity) (by positivity) (by positivity)
      (fun y hy => (ht1_bd y hy).1) ht2_bd ht3_bd
  obtain ⟨_, hSp, hG0_bd, hG'0_bd, hG2_bd⟩ :=
    morse_G_bounds u T X y₀ hTp hXp w D hD M₀ M₁ M₂ hM₀ hM₁ hM₂ hw0 hw1 hw2
      t₁ t₂ t₃ ψ G (tmap u) (tmap (u + T)) (fun t ht => (hψ_mem t ht).1) hy₀J c₁ C₂ C₃
      hc₁p hC₂p hC₃p (fun y hy => (ht1_bd y hy).1) ht2_bd ht3_bd hG0_eq hG'0_eq hG2_eq
  have hmodel := stationary_phase_model hG_cd hG_supp hSp hαp hα1 hG0_bd hG'0_bd hG2_bd
  have hphase_eq : ∀ y ∈ J, B y + y * Real.log k = Θ - tmap y ^ 2 / 2 := fun y hy => by
    have hm := hmorse_id y
    have hq_nn : 0 ≤ morseQ B y₀ y := (hq_pos y hy).le
    have hsq : tmap y ^ 2 / 2 = (1 / 2) * (y - y₀) ^ 2 * morseQ B y₀ y := by
      dsimp only [tmap, morseTmap]
      rw [mul_pow, Real.sq_sqrt hq_nn]; ring
    dsimp only [Θ]
    linarith [hm, hsq]
  have hint_W : (∫ y : ℝ, (W y : ℂ) * e (B y + y * Real.log k)) =
      e Θ * ∫ t : ℝ, (G t : ℂ) * Complex.exp (-Complex.I * ((t ^ 2 / 2 : ℝ) : ℂ)) := by
    have hW_supp : ∀ y : ℝ, y ∉ Set.Ioc u (u + T) → W y = 0 := fun y hy => by
      have hx_not : (y - u) / T ∉ Set.Ioo (0 : ℝ) 1 := fun hx => by
        rw [Set.mem_Ioo, lt_div_iff₀ hTp, div_lt_one hTp] at hx
        exact hy ⟨by linarith, by linarith⟩
      dsimp only [W]; exact hw_supp _ hx_not
    have hGa : G (tmap u) = 0 := by
      have hmul := hGt u ⟨le_rfl, by linarith⟩
      rw [sub_self, zero_div, hw_supp 0 (fun h => h.1.false)] at hmul
      have ht1u : t₁ u ≠ 0 := (lt_of_lt_of_le (by positivity) (ht1_bd u ⟨le_rfl, by linarith⟩).1).ne'
      exact (mul_eq_zero.mp hmul).resolve_right ht1u
    exact morse_change_of_vars u T Θ hTp W tmap t₁ G (fun y => B y + y * Real.log k)
      hW_supp hG_supp hGa (ha0.trans h0b) htmap_d
      (fun y hy => le_trans (by positivity) (ht1_bd y hy).1) hGt hphase_eq
  have hB2_y0 : -iteratedDeriv 2 B y₀ = |iteratedDeriv 2 B y₀| := by
    have hbd := (scan_deriv_bounds hB hXp hTp hs hYu hYuT).2.2.1 y₀ hy₀J
    have hneg : iteratedDeriv 2 B y₀ ≤ 0 := by linarith [hbd.1, show (0 : ℝ) < 5 / (28 * Real.pi * X) by positivity]
    exact (abs_of_nonpos hneg).symm
  have ht1_y0 : t₁ y₀ = Real.sqrt |iteratedDeriv 2 B y₀| := by
    have hq0 : q y₀ = |iteratedDeriv 2 B y₀| := by
      dsimp only [q, morseQ]
      have hconst : ∫ s in (0 : ℝ)..1, (1 - s) * (-iteratedDeriv 2 B (y₀ + s * (y₀ - y₀))) =
          (∫ s in (0 : ℝ)..1, (1 - s)) * (-iteratedDeriv 2 B y₀) := by
        have heq : (fun s : ℝ => (1 - s) * (-iteratedDeriv 2 B (y₀ + s * (y₀ - y₀)))) =
            fun s => (1 - s) * (-iteratedDeriv 2 B y₀) := by ext s; simp
        rw [heq, intervalIntegral.integral_mul_const]
      have h12 : ∫ s in (0 : ℝ)..1, (1 - s) = 1 / 2 := by
        have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - s) s := fun s _ => by
          simpa using (hasDerivAt_id s).fun_sub ((hasDerivAt_pow 2 s).div_const 2)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (continuous_const.sub continuous_id).continuousOn.intervalIntegrable]; ring
      rw [hconst, h12, ← hB2_y0]; ring
    have hr0 : r y₀ = |iteratedDeriv 2 B y₀| := by
      dsimp only [r, morseR]
      have heq : (fun s : ℝ => -iteratedDeriv 2 B (y₀ + s * (y₀ - y₀))) = fun _ => -iteratedDeriv 2 B y₀ := by
        ext s; simp
      rw [heq, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, hB2_y0]
    have hB2_pos : 0 < |iteratedDeriv 2 B y₀| := by
      have hbd := (scan_deriv_bounds hB hXp hTp hs hYu hYuT).2.2.1 y₀ hy₀J
      rw [← hB2_y0]
      exact lt_of_lt_of_le (by positivity) hbd.1
    dsimp only [t₁, morseTmap1]
    rw [hq0, hr0]
    have hsq_pos : Real.sqrt |iteratedDeriv 2 B y₀| ≠ 0 := (Real.sqrt_pos.mpr hB2_pos).ne'
    field_simp [hsq_pos]
    exact (Real.sq_sqrt hB2_pos.le).symm
  have hmain_eq : e Θ * ((G 0 : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) *
      Complex.exp (-Complex.I * (Real.pi / 4 : ℂ))) = (M : ℂ) * e (Θ - Real.pi / 4) := by
    have hGM : G 0 * Real.sqrt (2 * Real.pi) = M := by
      rw [hG0_eq, ht1_y0]
      dsimp only [M]
      rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      ring
    have hexp_eq : e Θ * Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) = e (Θ - Real.pi / 4) := by
      dsimp only [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc e Θ * ((G 0 : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)))
        = (((G 0 * Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) * (e Θ * Complex.exp (-Complex.I * (Real.pi / 4 : ℂ))) := by
            push_cast; ring
      _ = (M : ℂ) * e (Θ - Real.pi / 4) := by rw [hGM, hexp_eq]
  have he_norm : ‖e Θ‖ = 1 := by
    dsimp only [e]
    rw [show Complex.I * (Θ : ℂ) = (Θ : ℂ) * Complex.I by ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hint_W, ← hmain_eq, ← mul_sub, norm_mul, he_norm, one_mul]
  exact hmodel.trans_eq (by dsimp only [C_S]; ring)

end FullWindow
