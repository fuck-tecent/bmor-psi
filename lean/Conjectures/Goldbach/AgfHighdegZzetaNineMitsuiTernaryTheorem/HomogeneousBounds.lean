import Mathlib

open Filter Topology
open scoped ContDiff

noncomputable section
namespace CMGoldNine

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth dependence of each spatial derivative on the parameter and the point. -/
theorem fiber_iteratedFDeriv_contDiff {f : ℂ → E → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (k : ℕ) :
    ContDiff ℝ ∞ (fun p : ℂ × E => iteratedFDeriv ℝ k (f p.1) p.2) := by
  induction k with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E ℂ).symm.contDiff.comp hf
  | succ k ih =>
    let F := fun (p : ℂ × E) (x : E) => iteratedFDeriv ℝ k (f p.1) x
    have hF : ContDiff ℝ ∞ (Function.uncurry F) :=
      ih.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    have hD : ContDiff ℝ ∞ (fun p : ℂ × E => fderiv ℝ (F p) p.2) :=
      hF.fderiv contDiff_snd (by simp)
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℂ).symm.contDiff.comp hD

/-- Spatial derivatives of a homogeneous family gain one power of decay
at every order. The homogeneity is only required outside the unit ball. -/
theorem homogeneous_deriv_norm {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (d k : ℕ)
    (s : ℂ) {r : ℝ} (hr : 1 ≤ r)
    (hscale : ∀ x : E, 1 < ‖x‖ → f (r • x) = (((r ^ d : ℝ) : ℂ) ^ (-s)) * f x)
    {x : E} (hx : 1 < ‖x‖) :
    ‖iteratedFDeriv ℝ k f (r • x)‖ =
      r ^ (-((d : ℝ) * s.re + k)) * ‖iteratedFDeriv ℝ k f x‖ := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hfk : ContDiff ℝ k f := hf.of_le (by simp)
  have heq : (fun y => f (r • y)) =ᶠ[𝓝 x] (fun y => (((r ^ d : ℝ) : ℂ) ^ (-s)) • f y) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact hscale y hy
  have h := (heq.iteratedFDeriv ℝ k).eq_of_nhds
  rw [iteratedFDeriv_comp_const_smul r hfk, iteratedFDeriv_const_smul_apply' hfk.contDiffAt] at h
  have hn := congrArg norm h
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hr0 k),
    Complex.norm_cpow_eq_rpow_re_of_pos (pow_pos hr0 d), Complex.neg_re,
    ← Real.rpow_natCast_mul hr0.le] at hn
  rw [← mul_right_inj' (pow_pos hr0 k).ne', hn, ← mul_assoc,
    ← Real.rpow_natCast r k, ← Real.rpow_add hr0]
  congr 2
  ring

/-- A compact family of kernels which scale outside the unit ball has a
uniform polynomial tail. The exponent retains its dependence on the parameter. -/
theorem homogeneous_deriv_bound [ProperSpace E] {f : ℂ → E → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (d k : ℕ)
    (hscale : ∀ (s : ℂ) (r : ℝ), 1 ≤ r → ∀ x : E, 1 < ‖x‖ →
      f s (r • x) = (((r ^ d : ℝ) : ℂ) ^ (-s)) * f s x) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 0 < s.re → ‖s‖ ≤ R → ∀ x : E,
      ‖iteratedFDeriv ℝ k (f s) x‖ ≤ C * (1 + ‖x‖) ^ (-((d : ℝ) * s.re + k)) := by
  have hcomp := (isCompact_closedBall (0 : ℂ) R).prod (isCompact_closedBall (0 : E) 2)
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
    (fiber_iteratedFDeriv_contDiff hf k).continuous.continuousOn
  let M := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  refine ⟨M * (3 : ℝ) ^ ((d : ℝ) * R + k), by positivity, fun s hs hsR x => ?_⟩
  have hloc (y : E) (hy : ‖y‖ ≤ 2) : ‖iteratedFDeriv ℝ k (f s) y‖ ≤ M := by
    refine (hB (s,y) ⟨?_, ?_⟩).trans (le_max_left _ _)
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hsR
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  let p := (d : ℝ) * s.re + k
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hpR : p ≤ (d : ℝ) * R + k := by
    exact add_le_add (mul_le_mul_of_nonneg_left
      ((le_abs_self s.re).trans ((Complex.abs_re_le_norm s).trans hsR)) (by positivity)) le_rfl
  have hrescale : ∃ r : ℝ, 1 ≤ r ∧ 1 + ‖x‖ ≤ 3 * r ∧
      ‖iteratedFDeriv ℝ k (f s) x‖ ≤ r ^ (-p) * M := by
    by_cases hx : ‖x‖ ≤ 2
    · exact ⟨1, le_rfl, by linarith only [hx], by simpa using hloc x hx⟩
    push Not at hx
    let r := ‖x‖ / 2
    let y := r⁻¹ • x
    have hr : 1 ≤ r := by dsimp [r]; linarith only [hx]
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have hy : ‖y‖ = 2 := by
      dsimp only [y]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0), inv_mul_eq_div, div_eq_iff hr0.ne']
      dsimp [r]; ring
    have hxy : r • y = x := smul_inv_smul₀ hr0.ne' x
    have hfs : ContDiff ℝ ∞ (f s) := hf.comp (contDiff_const.prodMk contDiff_id)
    have heq := homogeneous_deriv_norm hfs d k s hr (hscale s r hr)
      (x := y) (by rw [hy]; norm_num)
    rw [hxy] at heq
    refine ⟨r, hr, by dsimp [r]; linarith only [hx], ?_⟩
    exact heq.trans_le (mul_le_mul_of_nonneg_left (hloc y hy.le) (Real.rpow_nonneg hr0.le _))
  obtain ⟨r, _, hxr, hderiv⟩ := hrescale
  have hrpow : r ^ (-p) ≤ (3 : ℝ) ^ ((d : ℝ) * R + k) * (1 + ‖x‖) ^ (-p) := by
    calc r ^ (-p) ≤ ((1 + ‖x‖) / 3) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith only [hxr]) (neg_nonpos.mpr hp)
      _ = (3 : ℝ) ^ p * (1 + ‖x‖) ^ (-p) := by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpR) (by positivity)
  refine hderiv.trans ((mul_le_mul_of_nonneg_right hrpow hM).trans_eq ?_)
  dsimp only [p]; ring

/-- On a compact subset of the open half-plane, taking as many derivatives
as the dimension gives a strictly positive gain in the decay exponent. -/
theorem compact_deriv_bound {f : ℂ → E → ℂ} {d : ℕ} (hd : 0 < d)
    (hbound : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 0 < s.re → ‖s‖ ≤ R → ∀ x : E,
      ‖iteratedFDeriv ℝ d (f s) x‖ ≤ C * (1 + ‖x‖) ^ (-((d : ℝ) * s.re + d)))
    (S : Set ℂ) (hS : IsCompact S) (hpos : ∀ s ∈ S, 0 < s.re) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ s ∈ S, ∀ x : E,
      ‖iteratedFDeriv ℝ d (f s) x‖ ≤ C * (1 + ‖x‖) ^ (-(d : ℝ) - σ) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun _ h => (Set.notMem_empty _ h).elim⟩
  obtain ⟨z, hz, hmin⟩ := hS.exists_isMinOn hne Complex.continuous_re.continuousOn
  obtain ⟨R, hR⟩ := hS.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨C, hC, hB⟩ := hbound R
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  refine ⟨C + 1, (d : ℝ) * z.re, by positivity, mul_pos hd' (hpos z hz), fun s hs x => ?_⟩
  refine (hB s (hpos s hs) (hR s hs) x).trans (mul_le_mul (by linarith only) ?_ (by positivity)
    (by positivity))
  apply Real.rpow_le_rpow_of_exponent_le (by linarith only [norm_nonneg x])
  have hzle : z.re ≤ s.re := hmin hs
  linarith only [mul_le_mul_of_nonneg_left hzle hd'.le]

end CMGoldNine
end
