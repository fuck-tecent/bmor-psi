import Mathlib

/- Mixed differences over a finite family of translations. The loss
from each translation is bounded independently of the base point. -/

open Filter Set Finset
open scoped ContDiff
noncomputable section
namespace CMGoldNine

variable {E : Type*} [NormedAddCommGroup E]
variable {ι : Type*} [Fintype ι]

/-- Unnormalized sum of differences over a finite family of shifts. -/
def shiftDiff (u : ι → E) (f : E → ℂ) (x : E) : ℂ :=
  ∑ i, (f x - f (x + u i))

/-- Iteration reduces the derivative order needed for a power bound. -/
def manyDiff (u : ι → E) : ℕ → (E → ℂ) → E → ℂ
  | 0, f => f
  | n + 1, f => manyDiff u n (shiftDiff u f)

theorem differentiable_manyDiff (u : ι → E) (n : ℕ)
    {g : ℂ → E → ℂ} (hd : ∀ x, Differentiable ℂ fun s => g s x) (x : E) :
    Differentiable ℂ fun s => manyDiff u n (g s) x := by
  induction n generalizing g with
  | zero => exact hd x
  | succ n ih =>
    exact ih (g := fun s => shiftDiff u (g s)) fun y =>
      Differentiable.fun_sum fun i _ => (hd y).sub (hd (y + u i))

private lemma translated_rpow_bound {r : ℝ} (hr : r ≤ 0) {x y v : E}
    (hy : y ∈ Metric.closedBall x ‖v‖) :
    (1 + ‖y‖) ^ r ≤ (1 + ‖v‖) ^ (-r) * (1 + ‖x‖) ^ r := by
  have hyx : ‖x - y‖ ≤ ‖v‖ := by
    rw [norm_sub_rev, ← dist_eq_norm_sub]; exact Metric.mem_closedBall.mp hy
  have hxy : (1 + ‖x‖) / (1 + ‖v‖) ≤ 1 + ‖y‖ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hyx, norm_le_norm_sub_add x y, mul_nonneg (norm_nonneg y) (norm_nonneg v)]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hxy hr).trans_eq ?_
  rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
    div_eq_mul_inv, mul_comm]

variable [NormedSpace ℝ E]

private lemma diff_derivative_bound {r C : ℝ} {n : ℕ} {f : E → ℂ}
    (hr : r ≤ 0) (hC : 0 ≤ C) (hf : ContDiff ℝ ∞ f)
    (hbound : ∀ x : E, ‖iteratedFDeriv ℝ (n + 1) f x‖ ≤ C * (1 + ‖x‖) ^ r)
    (v x : E) :
    ‖iteratedFDeriv ℝ n (fun z => f z - f (z + v)) x‖ ≤
      (C * (1 + ‖v‖) ^ (-r) * ‖v‖) * (1 + ‖x‖) ^ r := by
  have hfn : ContDiff ℝ n f := hf.of_le (by simp)
  have hfv : ContDiff ℝ n (fun z => f (z + v)) := hfn.comp (contDiff_id.add contDiff_const)
  rw [fun_iteratedFDeriv_sub_apply hfn.contDiffAt hfv.contDiffAt,
    iteratedFDeriv_comp_add_right, norm_sub_rev]
  have hdiff : Differentiable ℝ (iteratedFDeriv ℝ n f) :=
    hf.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top n)
  have hb : ∀ y ∈ Metric.closedBall x ‖v‖, ‖fderiv ℝ (iteratedFDeriv ℝ n f) y‖ ≤
      C * ((1 + ‖v‖) ^ (-r) * (1 + ‖x‖) ^ r) := by
    intro y hy
    rw [norm_fderiv_iteratedFDeriv]
    exact (hbound y).trans (mul_le_mul_of_nonneg_left (translated_rpow_bound hr hy) hC)
  refine ((convex_closedBall x ‖v‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hdiff z) hb (Metric.mem_closedBall_self (norm_nonneg v))
    (show x + v ∈ Metric.closedBall x ‖v‖ by simp [Metric.mem_closedBall])).trans_eq ?_
  rw [add_sub_cancel_left]
  ring

private lemma shiftDiff_smooth {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (u : ι → E) :
    ContDiff ℝ ∞ (shiftDiff u f) := by
  unfold shiftDiff
  exact ContDiff.sum fun i _ => hf.sub (hf.comp (contDiff_id.add contDiff_const))

private lemma shiftDiff_bound {r C : ℝ} {n : ℕ} {f : E → ℂ}
    (hr : r ≤ 0) (hC : 0 ≤ C) (hf : ContDiff ℝ ∞ f)
    (hbound : ∀ x : E, ‖iteratedFDeriv ℝ (n + 1) f x‖ ≤ C * (1 + ‖x‖) ^ r)
    (u : ι → E) (x : E) :
    ‖iteratedFDeriv ℝ n (shiftDiff u f) x‖ ≤
      (∑ i, C * (1 + ‖u i‖) ^ (-r) * ‖u i‖) * (1 + ‖x‖) ^ r := by
  have hfn : ContDiff ℝ n f := hf.of_le (by simp)
  have hu : ∀ i ∈ (univ : Finset ι), ContDiffAt ℝ n (fun z => f z - f (z + u i)) x :=
    fun i _ => (hfn.sub (hfn.comp (contDiff_id.add contDiff_const))).contDiffAt
  unfold shiftDiff
  rw [iteratedFDeriv_fun_sum_apply hu, Finset.sum_mul]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => diff_derivative_bound hr hC hf hbound (u i) x)

/-- A uniform bound for a derivative of order n gives the same decay for
an iterated sum of differences of order n. -/
theorem manyDiff_bound (u : ι → E) (n : ℕ) {r C : ℝ} (hr : r ≤ 0) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f : E → ℂ, ContDiff ℝ ∞ f →
      (∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C * (1 + ‖x‖) ^ r) →
      ∀ x, ‖manyDiff u n f x‖ ≤ B * (1 + ‖x‖) ^ r := by
  induction n generalizing C with
  | zero =>
    refine ⟨C, hC, fun f _ hf x => ?_⟩
    simpa only [manyDiff, norm_iteratedFDeriv_zero] using hf x
  | succ n ih =>
    let C' : ℝ := ∑ i, C * (1 + ‖u i‖) ^ (-r) * ‖u i‖
    have hc' : 0 ≤ C' := Finset.sum_nonneg fun _ _ => by positivity
    obtain ⟨B,hB,h⟩ := ih hc'
    exact ⟨B, hB, fun f hf hb => h (shiftDiff u f) (shiftDiff_smooth hf u)
      (shiftDiff_bound hr hC hf hb u)⟩

end CMGoldNine
end
