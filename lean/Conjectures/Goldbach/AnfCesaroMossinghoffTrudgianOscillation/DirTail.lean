import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.DirBase

/-!
## The entire tail of the Mellin transform

On `t ≥ 1` every nonzero term has an `exp (-t / 2)` factor. After its removal
the sum of the absolute values is bounded by its majorant at `t = 1/2`.
-/

noncomputable section
open Filter Set MeasureTheory Asymptotics
open scoped Topology
namespace CesOsc.LaplaceDirichlet

variable {b : ℕ → ℝ} {f : ℝ → ℝ}

private def cut (f : ℝ → ℝ) : ℝ → ℂ :=
  (Ioi 1).indicator (fun t => (f t : ℂ))

private lemma cut_local (hc : ContinuousOn f (Ioi 0)) :
    LocallyIntegrableOn (cut f) (Ioi 0) := by
  have h := (Complex.continuous_ofReal.comp_continuousOn hc).locallyIntegrableOn
    (μ := volume) measurableSet_Ioi
  intro x hx
  obtain ⟨s, hs, hi⟩ := h x hx
  exact ⟨s, hs, hi.indicator measurableSet_Ioi⟩

private lemma cut_bot (f : ℝ → ℝ) (r : ℝ) :
    cut f =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-r)) := by
  apply IsBigO.of_bound 0
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht
  simp [cut, not_lt.mpr (le_of_lt ht)]

private lemma cut_top (h0 : b 0 = 0)
    (hL : ∀ t : ℝ, 0 < t → HasSum (fun n => b n * Real.exp (-(n : ℝ) * t)) (f t)) :
    cut f =O[atTop] (fun t : ℝ => Real.exp (-(1 / 2) * t)) := by
  let g := fun n : ℕ => |b n| * Real.exp (-(n : ℝ) * (1 / 2))
  have hg : Summable g := by
    simpa only [g, Real.norm_eq_abs, abs_mul, Real.abs_exp] using
      (hL (1 / 2) (by norm_num)).summable.norm
  apply IsBigO.of_bound (∑' n, g n)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have hs := hL t (zero_lt_one.trans ht)
  rw [cut, indicator_of_mem (mem_Ioi.mpr ht), Complex.norm_real, Real.norm_eq_abs (Real.exp _),
    Real.abs_exp, ← hs.tsum_eq, ← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm hs.summable.norm).trans
    (Summable.tsum_le_tsum ?_ hs.summable.norm (hg.mul_right _))
  intro n
  by_cases hn : n = 0
  · simp [g, hn, h0]
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
  dsimp [g]
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr ht.le)])) (abs_nonneg _)

lemma tail (h0 : b 0 = 0)
    (hL : ∀ t : ℝ, 0 < t → HasSum (fun n => b n * Real.exp (-(n : ℝ) * t)) (f t))
    (hc : ContinuousOn f (Ioi 0)) (z : ℂ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * (f t : ℂ)) (Ioi 1) ∧
      AnalyticAt ℂ (mellTail f) z := by
  have hloc := cut_local hc
  have htop := cut_top h0 hL
  have hi := mellinConvergent_of_isBigO_rpow_exp (by norm_num : (0 : ℝ) < 1 / 2)
    hloc htop (cut_bot f (z.re - 1)) (sub_lt_self z.re zero_lt_one)
  have hd : Differentiable ℂ (mellin (cut f)) :=
    fun w => mellin_differentiableAt_of_isBigO_rpow_exp (by norm_num : (0 : ℝ) < 1 / 2)
      hloc htop (cut_bot f (w.re - 1)) (sub_lt_self w.re zero_lt_one)
  have heq : mellTail f = mellin (cut f) := by
    funext w
    simp_rw [mellTail, mellin, cut, ← indicator_smul, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict_of_subset (Ioi_subset_Ioi zero_le_one), smul_eq_mul]
  rw [heq]
  refine ⟨?_, hd.analyticAt z⟩
  simp_rw [MellinConvergent, cut, ← indicator_smul, IntegrableOn,
    integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi zero_le_one), smul_eq_mul] at hi
  exact hi

end CesOsc.LaplaceDirichlet
