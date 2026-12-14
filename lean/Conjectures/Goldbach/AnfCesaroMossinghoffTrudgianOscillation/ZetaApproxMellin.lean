import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.ZetaApproxDefs

/-!
The Mellin transform of the eta kernel. The even-odd summation argument follows
`MertensBarrier.FirstZero.Accelerated.eta_eq` in the Goldbach community library.
We continue the integral from the absolutely convergent half-plane to the critical
strip through the upper half-plane, avoiding the pole at one.
-/

noncomputable section

open Complex MeasureTheory Filter Set Asymptotics
open scoped Topology

namespace CesOsc.ZetaApprox

def kernel (t : ℝ) : ℂ := ((Real.exp (-t) / (1 + Real.exp (-t)) : ℝ) : ℂ)

private theorem eta_series {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ s) (eta s) := by
  let f := fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s
  let g := fun n : ℕ => (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ s
  have hf : Summable f := by
    simpa only [f, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (summable_one_div_nat_cpow.mpr hs)
  have hz : HasSum f (riemannZeta s) := (zeta_eq_tsum_one_div_nat_add_one_cpow hs).symm ▸ hf.hasSum
  have he : Summable (fun n : ℕ => f (2 * n)) :=
    hf.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have ho : HasSum (fun n : ℕ => f (2 * n + 1)) ((2 : ℂ) ^ (-s) * riemannZeta s) := by
    refine (hz.mul_left _).congr_fun fun n => ?_
    simp only [f, ← Nat.cast_one (R := ℂ), ← Nat.cast_add]
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, Nat.cast_mul, natCast_mul_natCast_cpow,
      cpow_neg, Nat.cast_one, one_div, one_div, mul_inv]
    norm_num
  have hsum := (he.hasSum.even_add_odd ho).unique hz
  have hge : HasSum (fun n : ℕ => g (2 * n)) (∑' n : ℕ, f (2 * n)) := by
    refine he.hasSum.congr_fun fun n => ?_
    simp [g, f, pow_mul]
  have hgo : HasSum (fun n : ℕ => g (2 * n + 1)) (-((2 : ℂ) ^ (-s) * riemannZeta s)) := by
    refine ho.neg.congr_fun fun n => ?_
    simp [g, f, pow_succ, pow_mul, neg_div]
  have h := hge.even_add_odd hgo
  convert h using 1
  rw [eta]
  linear_combination -hsum

private theorem kernel_series (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * (Real.exp (-((n : ℝ) + 1) * t) : ℂ)) (kernel t) := by
  have h : ‖-(Real.exp (-t) : ℂ)‖ < 1 := by
    rw [norm_neg, norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_lt_one_iff]
    exact neg_neg_of_pos ht
  have hsum := (hasSum_geometric_of_norm_lt_one h).mul_left (Real.exp (-t) : ℂ)
  rw [sub_neg_eq_add, ← div_eq_mul_inv] at hsum
  simp only [kernel, ofReal_div, ofReal_add, ofReal_one]
  refine hsum.congr_fun fun n => ?_
  rw [show -((n : ℝ) + 1) * t = (n : ℝ) * (-t) + -t by ring, Real.exp_add,
    Real.exp_nat_mul, ofReal_mul, ofReal_pow, neg_eq_neg_one_mul, mul_pow]
  ring

private theorem mellin_kernel_large {s : ℂ} (hs : 1 < s.re) :
    mellin kernel s = Gamma s * eta s := by
  have hsum : Summable (fun i : ℕ => ‖(-1 : ℂ) ^ i‖ / ((i : ℝ) + 1) ^ s.re) := by
    simpa only [norm_pow, norm_neg, norm_one, one_pow, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)
  have h := hasSum_mellin (a := fun i : ℕ => (-1 : ℂ) ^ i) (p := fun i => (i : ℝ) + 1)
    (F := kernel) (s := s) (fun i => Or.inr (by positivity)) (by linarith) kernel_series hsum
  refine h.unique (((eta_series hs).mul_left (Gamma s)).congr_fun fun i => ?_)
  simp only [mul_div_assoc, ofReal_add, ofReal_natCast, ofReal_one]

theorem kernel_norm (t : ℝ) :
    ‖kernel t‖ = Real.exp (-t) / (1 + Real.exp (-t)) := by
  rw [kernel, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem kernel_le (t : ℝ) : ‖kernel t‖ ≤ Real.exp (-t) := by
  rw [kernel_norm]
  exact div_le_self (by positivity) (by linarith [Real.exp_pos (-t)])

private theorem kernel_decay :
    kernel =O[atTop] fun t => Real.exp (-(1 : ℝ) * t) := by
  apply isBigO_of_le
  intro t
  simpa using kernel_le t

private theorem kernel_bounded : kernel =O[𝓝[>] (0 : ℝ)] fun t : ℝ => t ^ (-(0 : ℝ)) := by
  apply isBigO_of_le
  intro t
  rw [kernel_norm, neg_zero, Real.rpow_zero, norm_one]
  exact (div_le_one (by positivity)).2 (by linarith)

private theorem kernel_locallyIntegrable : LocallyIntegrableOn kernel (Ioi 0) := by
  have hc : Continuous kernel := by
    unfold kernel
    exact continuous_ofReal.comp ((Real.continuous_exp.comp continuous_neg).div
      (continuous_const.add (Real.continuous_exp.comp continuous_neg)) (fun t => by
        change 1 + Real.exp (-t) ≠ 0
        positivity))
  exact hc.continuousOn.locallyIntegrableOn measurableSet_Ioi

theorem kernel_convergent {s : ℂ} (hs : 0 < s.re) : MellinConvergent kernel s :=
  mellinConvergent_of_isBigO_rpow_exp one_pos kernel_locallyIntegrable
    kernel_decay kernel_bounded hs

private theorem mellin_kernel_diff {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin kernel) s :=
  mellin_differentiableAt_of_isBigO_rpow_exp one_pos kernel_locallyIntegrable
    kernel_decay kernel_bounded hs

private theorem gamma_eta_diff {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (fun z => Gamma z * eta z) s := by
  have hg : DifferentiableAt ℂ Gamma s := differentiableAt_Gamma s (by
    intro n h
    rw [h, neg_re, natCast_re] at hs
    exact (neg_nonpos.mpr (Nat.cast_nonneg n)).not_gt hs)
  have hp : DifferentiableAt ℂ (fun z => (2 : ℂ) ^ (-z)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl two_ne_zero)
  exact hg.mul (((differentiableAt_const _).sub (hp.const_mul _)).mul
    (differentiableAt_riemannZeta hs1))

theorem mellin_kernel {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) :
    mellin kernel s = Gamma s * eta s := by
  let A := {z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 1}
  let B := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im}
  have ho : IsOpen (A ∪ B) := by
    have hr : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
    exact (hr.inter (isOpen_lt continuous_re continuous_const)).union
      (hr.inter (isOpen_lt continuous_const continuous_im))
  have hc : IsPreconnected (A ∪ B) := by
    have ha : Convex ℝ A := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)
    have hb : Convex ℝ B := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)
    exact ha.isPreconnected.union (1 / 2 + I) (by norm_num [A]) (by norm_num [B])
      hb.isPreconnected
  have hp {z : ℂ} (hz : z ∈ A ∪ B) : 0 < z.re := hz.elim And.left And.left
  have hn {z : ℂ} (hz : z ∈ A ∪ B) : z ≠ 1 := by
    rintro rfl
    simp [A, B] at hz
  have hf : AnalyticOnNhd ℂ (mellin kernel) (A ∪ B) :=
    DifferentiableOn.analyticOnNhd (fun _ hz =>
      (mellin_kernel_diff (hp hz)).differentiableWithinAt) ho
  have hg : AnalyticOnNhd ℂ (fun z => Gamma z * eta z) (A ∪ B) :=
    DifferentiableOn.analyticOnNhd (fun _ hz =>
      (gamma_eta_diff (hp hz) (hn hz)).differentiableWithinAt) ho
  have he : mellin kernel =ᶠ[𝓝 (2 + I)] (fun z => Gamma z * eta z) := by
    have hr : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hr.mem_nhds (by norm_num : (1 : ℝ) < (2 + I).re)] with z hz
      using mellin_kernel_large hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hc (by norm_num [A, B]) he
    (show s ∈ A ∪ B from Or.inl ⟨hs, hs'⟩)

end CesOsc.ZetaApprox
