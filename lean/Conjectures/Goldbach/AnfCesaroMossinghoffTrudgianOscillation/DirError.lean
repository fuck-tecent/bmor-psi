import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.DirTail
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Generate

/-!
## Absolute convergence from a one-sided estimate

The coefficients `|err n| + s * err n` are twice the positive part of the
signed error. Their Dirichlet series converges by the one-sided bound.
Subtracting the signed Mellin transform then controls the Laplace transform
of the absolute errors. The converse for nonnegative coefficients gives
the required absolute Dirichlet convergence.
-/

noncomputable section
open Filter Set MeasureTheory
namespace CesOsc

namespace LaplaceDirichlet

private lemma laplace_U (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => err n * Real.exp (-(n : ℝ) * t)) (U t) :=
  (summable_U ht).hasSum

private def above (s : ℝ) (n : ℕ) := |err n| + s * err n

private lemma above_eq {s : ℝ} (hs : hyp s) (n : ℕ) :
    above s n = 2 * max (s * err n) 0 := by
  have h : |s * err n| = |err n| := by rcases hs.1 with rfl | rfl <;> simp
  rw [above, ← h]
  rcases le_total 0 (s * err n) with h0 | h0
  · rw [abs_of_nonneg h0, max_eq_left h0, two_mul]
  · rw [abs_of_nonpos h0, max_eq_right h0, neg_add_cancel, mul_zero]

private lemma summable_above {s σ : ℝ} (hs : hyp s) (hσ : (5 : ℝ) / 2 < σ) :
    Summable (fun n : ℕ => above s n / (n : ℝ) ^ σ) := by
  have hr : Summable (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 2 - σ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  refine Summable.of_norm_bounded_eventually_nat (hr.mul_left (2 * (2 / 25))) ?_
  filter_upwards [hs.2, eventually_gt_atTop (0 : ℕ)] with n hn hn'
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hb : 0 ≤ max (s * err n) 0 := le_max_right _ _
  rw [above_eq hs, Real.norm_of_nonneg (by positivity), Real.rpow_sub hn0,
    ← mul_div_assoc, mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (max_le hn (by positivity)) (by norm_num))
    (by positivity)

private def absolute (t : ℝ) :=
  ∑' n : ℕ, |err n| * Real.exp (-(n : ℝ) * t)

private lemma integrable_above {s σ : ℝ} (hs : hyp s) (hσ : (5 : ℝ) / 2 < σ) :
    IntegrableOn (fun t : ℝ => t ^ (σ - 1) * (absolute t + s * U t)) (Ioi 0) := by
  have h0 : above s 0 = 0 := by simp [above, err_zero]
  have hnn (n : ℕ) : 0 ≤ above s n := by
    rw [above_eq hs]
    exact mul_nonneg (by norm_num) (le_max_right _ _)
  refine (integrable_iff h0 hnn ?_ (by linarith : 0 < σ)).mpr (summable_above hs hσ)
  intro t ht
  simpa only [above, absolute, add_mul, mul_assoc] using
    (summable_abs_U ht).hasSum.add ((laplace_U t ht).mul_left s)

private lemma integrable_real_U {z : ℂ}
    (hi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * (U t : ℂ)) (Ioi 0)) :
    IntegrableOn (fun t : ℝ => t ^ (z.re - 1) * U t) (Ioi 0) := by
  refine hi.norm.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul ?_ continuousOn_U)
      measurableSet_Ioi
    exact continuousOn_of_forall_continuousAt fun t ht =>
      Real.continuousAt_rpow_const t _ (Or.inl (ne_of_gt ht))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
      Complex.one_re, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt ht) _)]

private lemma summable_abs_error {s : ℝ} (hs : hyp s) {z : ℂ} (hz : (5 : ℝ) / 2 < z.re)
    (hi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * (U t : ℂ)) (Ioi 0)) :
    Summable (fun n : ℕ => |err n| / (n : ℝ) ^ z.re) := by
  have ha := integrable_above hs hz
  have hr := integrable_real_U hi
  have h0 : |err 0| = 0 := by simp [err_zero]
  refine (integrable_iff (b := fun n => |err n|) (f := absolute) h0
    (fun _ => abs_nonneg _) (fun _ ht => (summable_abs_U ht).hasSum)
    (by linarith : 0 < z.re)).mp ?_
  refine (ha.sub (hr.const_mul s)).congr ?_
  exact Eventually.of_forall fun t => by dsimp; ring

end LaplaceDirichlet

open LaplaceDirichlet

theorem analyticAt_mellTail_U (z : ℂ) : AnalyticAt ℂ (mellTail U) z :=
  (LaplaceDirichlet.tail err_zero laplace_U continuousOn_U z).2

theorem mell_U {s : ℝ} (hs : hyp s) {z : ℂ} (hz : (5 : ℝ) / 2 < z.re)
    (h : good01 U z) :
    Summable (fun n : ℕ => (err n : ℂ) / (n : ℂ) ^ z) ∧
      mell01 U z + mellTail U z = Complex.Gamma z * dir err z := by
  have hi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * (U t : ℂ)) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
    exact ⟨h, (LaplaceDirichlet.tail err_zero laplace_U continuousOn_U z).1⟩
  have ha := summable_abs_error hs hz hi
  exact ⟨(summable_dir_iff err_zero z).mpr ha, mell_eq err_zero laplace_U (by linarith) ha hi⟩

end CesOsc
