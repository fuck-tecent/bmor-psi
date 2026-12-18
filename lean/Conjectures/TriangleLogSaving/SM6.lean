import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.LinearCombination

open Filter Set Asymptotics
open scoped Topology

private lemma symmD (f : ℝ → ℂ) (x : ℝ) (hf : ContDiff ℝ 2 f)
    (H : ℝ → ℂ) (S : Set ℝ) (c : ℝ) (h0 : H 0 = 2*f x)
    (he : ∀ᶠ q in 𝓝[S] (0:ℝ), 0 ≤ c*q ∧
      H q = f (x+Real.sqrt (c*q)) + f (x-Real.sqrt (c*q))) :
    HasDerivWithinAt H ((c:ℂ)*deriv (deriv f) x) S 0 := by
  have ht := taylor_isLittleO_univ (x₀ := x) (n := 2) hf
  have hs : Tendsto (fun q : ℝ => Real.sqrt (c*q)) (𝓝[S] 0) (𝓝 0) := by
    simpa using (continuousWithinAt_const.mul (continuousWithinAt_id (s := S) (x := (0:ℝ))) :
      ContinuousWithinAt (fun q => c*q) S 0).sqrt.tendsto
  have hp := ht.comp_tendsto (show Tendsto (fun q => x+Real.sqrt (c*q)) (𝓝[S] 0) (𝓝 x) by
    simpa using (tendsto_const_nhds (x := x)).add hs)
  have hn := ht.comp_tendsto (show Tendsto (fun q => x-Real.sqrt (c*q)) (𝓝[S] 0) (𝓝 x) by
    simpa using (tendsto_const_nhds (x := x)).sub hs)
  have h1 := hp.congr' EventuallyEq.rfl (g₂ := fun q => c*q) (by
    filter_upwards [he] with q hq
    simp [Real.sq_sqrt hq.1])
  have h2 := hn.congr' EventuallyEq.rfl (g₂ := fun q => c*q) (by
    filter_upwards [he] with q hq
    simp [sub_eq_add_neg, add_comm, add_left_comm, Real.sq_sqrt hq.1])
  rw [hasDerivWithinAt_iff_isLittleO]
  simp only [sub_zero]
  refine ((h1.add h2).trans_isBigO ((isBigO_refl (fun q : ℝ => q) _).const_mul_left c)).congr' ?_ EventuallyEq.rfl
  filter_upwards [he] with q hq
  simp only [Function.comp_apply, hq.2, h0, taylorWithinEval_succ, taylor_within_zero_eval,
    iteratedDerivWithin_univ, iteratedDeriv_succ, iteratedDeriv_zero, Complex.real_smul]
  norm_num [Nat.factorial]
  have hsq := congrArg Complex.ofReal (Real.sq_sqrt hq.1)
  push_cast at hsq
  linear_combination -(deriv (deriv f) x) * hsq

theorem Conjectures.TriangleLogSaving.SM6 :
let g : ℝ → ℝ := fun x => if |x| ≤ 1 then (Real.cos (Real.pi*x/2))^2 else 0
∀ (f : ℝ → ℂ) (x L : ℝ), ContDiff ℝ 2 f → 0 < L →
 let h : ℝ → ℝ := fun y => Real.cosh y*g (max 0 (2*|y|-1))
 let H : ℝ → ℂ := fun q => if 0 ≤ q then f (x+Real.sqrt q)+f (x-Real.sqrt q)
   else 2*f x*(h (L*Real.sqrt (-q)):ℂ)
 HasDerivWithinAt H (deriv (deriv f) x) (Set.Ici 0) 0 ∧
 HasDerivWithinAt H (-(L:ℂ)^2*f x) (Set.Iic 0) 0 ∧
 (DifferentiableAt ℝ H 0 ↔ deriv (deriv f) x = -(L:ℂ)^2*f x) := by
  intro g f x L hf _ h H

  have hz : H 0 = 2*f x := by simp [H, two_mul]
  have hr : HasDerivWithinAt H (deriv (deriv f) x) (Ici 0) 0 := by
    have hh := symmD f x hf H (Ici 0) 1 hz (by
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hq' : 0 ≤ q := hq
      simp [H, hq'])
    simpa using hh
  let F : ℝ → ℂ := fun t => Real.cosh (L*t) • f x
  have hc : ContDiff ℝ 2 F :=
    (contDiff_const.mul contDiff_id).cosh.smul contDiff_const
  have hd : deriv F = fun t => (Real.sinh (L*t)*L) • f x := by
    funext t
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul L).cosh.smul_const (f x)).deriv
  have hdd : deriv (deriv F) 0 = (L:ℂ)^2 * f x := by
    rw [hd]
    simpa [Complex.real_smul, pow_two] using
      ((((hasDerivAt_id' (0:ℝ)).const_mul L).sinh.mul_const L).smul_const (f x)).deriv
  have hl : HasDerivWithinAt H (-(L:ℂ)^2*f x) (Iic 0) 0 := by
    have small : ∀ᶠ q : ℝ in 𝓝 (0:ℝ), |L*Real.sqrt (-q)| < 1/2 := by
      have ct : Continuous (fun q : ℝ => |L*Real.sqrt (-q)|) := by fun_prop
      exact ct.continuousAt.eventually (gt_mem_nhds (by norm_num : |L*Real.sqrt (-(0:ℝ))| < 1/2))
    have hh := symmD F 0 hc H (Iic 0) (-1) (by simp [hz,F]) (by
      filter_upwards [self_mem_nhdsWithin, small.filter_mono nhdsWithin_le_nhds] with q hq hs
      have hq' : q ≤ 0 := hq
      constructor
      · linarith
      rcases hq'.eq_or_lt with rfl | hn
      · simp [F, hz, two_mul]
      have hw : h (L*Real.sqrt (-q)) = Real.cosh (L*Real.sqrt (-q)) := by
        unfold h
        rw [max_eq_left (by linarith : 2*|L*Real.sqrt (-q)|-1 ≤ 0)]
        simp [g]
      simp [H, hn.not_ge, hw, F, Complex.real_smul]
      <;> ring)
    simpa [hdd] using hh
  refine ⟨hr, hl, ?_⟩
  constructor
  · intro hD
    exact ((uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ hr hD.hasDerivAt.hasDerivWithinAt).trans
      ((uniqueDiffWithinAt_Iic (0:ℝ)).eq_deriv _ hD.hasDerivAt.hasDerivWithinAt hl)
  · intro he
    rw [he] at hr
    have hu := hr.union hl
    rw [Ici_union_Iic, hasDerivWithinAt_univ] at hu
    exact hu.differentiableAt
