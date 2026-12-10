import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity.GBLinnikMajorAnalyticCompletionOrder
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Star

/- Adapted from the linnik-69-slab reference proof by JiangZhexin. Hadamard library copyright Nicholas Bulka. Apache-2.0. -/
open Complex Finset

namespace GBLinnikMajorAnalyticGlobalRow

noncomputable def point (σ t : ℝ) : ℂ := (σ:ℂ) + (t:ℂ)*I

noncomputable def term (ρ s : ℂ) : ℂ := (s-ρ)⁻¹ + ρ⁻¹

noncomputable def lorentz (a d : ℝ) : ℝ := 2*a/(a^2+d^2)

def canonicalLogDeriv {ι : Type*} (f : ℂ → ℂ) (ρ : ι → ℂ) (m : ι → ℕ) : Prop :=
  ∃ B : ℂ, ∀ s : ℂ, f s ≠ 0 →
    Summable (fun i => (m i:ℂ) * term (ρ i) s) ∧
    logDeriv f s = B + ∑' i, (m i:ℂ) * term (ρ i) s

theorem re_logderiv_reflect (f : ℂ → ℂ) (hf : Differentiable ℂ f) {ε : ℂ} (hε : ε ≠ 0)
    (h : ∀ x : ℂ, f (1 - x) = ε * (starRingEnd ℂ) (f ((starRingEnd ℂ) x))) (z : ℂ) :
    (logDeriv f (1-(starRingEnd ℂ) z)).re = -(logDeriv f z).re := by
  have hFD : HasDerivAt (fun x : ℂ => f (1-x))
      (-(deriv f (1-(starRingEnd ℂ) z))) ((starRingEnd ℂ) z) := by
    have hh := ((hf (1-(starRingEnd ℂ) z)).hasDerivAt).comp ((starRingEnd ℂ) z)
      ((hasDerivAt_id ((starRingEnd ℂ) z)).const_sub (1:ℂ))
    simpa [Function.comp_def] using hh
  have hFD' : HasDerivAt (fun x : ℂ => ε * (starRingEnd ℂ) (f ((starRingEnd ℂ) x)))
      (ε * (starRingEnd ℂ) (deriv f z)) ((starRingEnd ℂ) z) := by
    simpa only [Function.comp_apply] using ((hf z).hasDerivAt.conj_conj.const_mul ε)
  have hfun : (fun x : ℂ => f (1-x)) = fun x : ℂ => ε * (starRingEnd ℂ) (f ((starRingEnd ℂ) x)) := funext h
  rw [hfun] at hFD
  have hd : deriv f (1-(starRingEnd ℂ) z) = -(ε*(starRingEnd ℂ) (deriv f z)) := by
    have he := hFD.unique hFD'
    linear_combination -he
  have heq : f (1-(starRingEnd ℂ) z) = ε*(starRingEnd ℂ) (f z) := by simpa only [Complex.conj_conj] using h ((starRingEnd ℂ) z)
  rw [logDeriv_apply,logDeriv_apply,hd,heq,neg_div, mul_div_mul_left _ _ hε,
    ← map_div₀ (starRingEnd ℂ), neg_re, conj_re]

theorem reflection_point (σ t : ℝ) : point (1-σ) t = 1-(starRingEnd ℂ) (point σ t) := by
  unfold point
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im, Complex.add_re, Complex.add_im]

theorem term_difference {z : ℂ} (hz : z.re = 1/2) (σ t : ℝ) :
    (term z (point σ t)-term z (point (1-σ) t)).re =
      lorentz (σ-1/2) (t-z.im) := by
  have hR : (point σ t - z).re = σ-1/2 := by simp [point, Complex.mul_re,hz]
  have hL : (point (1-σ) t - z).re = -(σ-1/2) := by
    simp [point, Complex.mul_re,hz]
    ring
  have hIR : (point σ t - z).im = t-z.im := by simp [point,Complex.mul_im]
  have hIL : (point (1-σ) t - z).im = t-z.im := by simp [point,Complex.mul_im]
  simp only [term,add_sub_add_right_eq_sub,Complex.sub_re,Complex.inv_re,Complex.normSq_apply,
    hR,hL,hIR,hIL,neg_mul_neg,lorentz,sq]
  ring

theorem global_row {ι : Type*} (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (ρ : ι → ℂ) (m : ι → ℕ) (hρ : ∀ i, (ρ i).re = 1/2)
    {ε : ℂ} (hε : ε ≠ 0) (hFE : ∀ x : ℂ, f (1-x) = ε*(starRingEnd ℂ) (f ((starRingEnd ℂ) x)))
    (hCan : canonicalLogDeriv f ρ m) (σ : ℝ)
    (hR : ∀ t : ℝ, f (point σ t) ≠ 0) (t : ℝ) :
    HasSum (fun i => (m i:ℝ) * lorentz (σ-1/2) (t-(ρ i).im))
      (2*(logDeriv f (point σ t)).re) := by
  obtain ⟨B,hB⟩ := hCan
  have hL : f (point (1-σ) t) ≠ 0 := by
    rw [reflection_point,hFE,Complex.conj_conj]
    exact mul_ne_zero hε ((map_ne_zero _).mpr (hR t))
  obtain ⟨hRS, hRE⟩ := hB (point σ t) (hR t)
  obtain ⟨hLS, hLE⟩ := hB (point (1-σ) t) hL
  have hRe := Complex.hasSum_re (hRS.hasSum.sub hLS.hasSum)
  have hFE' : (logDeriv f (point (1-σ) t)).re = -(logDeriv f (point σ t)).re := by
    rw [reflection_point]
    exact re_logderiv_reflect f hf hε hFE _
  have hV :
      ((∑' i, (m i:ℂ)*term (ρ i) (point σ t)) -
        (∑' i, (m i:ℂ)*term (ρ i) (point (1-σ) t))).re = 2*(logDeriv f (point σ t)).re := by
    have hhR := congrArg Complex.re hRE
    have hhL := congrArg Complex.re hLE
    simp only [Complex.add_re] at hhR hhL
    rw [Complex.sub_re]
    linarith only [hhR,hhL,hFE']
  rw [hV] at hRe
  convert hRe using 1
  ext i
  change _ = ((m i:ℂ)*term (ρ i) (point σ t) - (m i:ℂ)*term (ρ i) (point (1-σ) t)).re
  rw [← mul_sub, ← Complex.ofReal_natCast, Complex.re_ofReal_mul,term_difference (hρ i)]

end GBLinnikMajorAnalyticGlobalRow
