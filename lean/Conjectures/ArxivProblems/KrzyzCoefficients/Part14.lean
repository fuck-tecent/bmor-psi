import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ExtendFrom
import Conjectures.ArxivProblems.KrzyzCoefficients.Part13

/-
Mira and contributors, Krzyz coefficient conjecture.
https://github.com/Mira-Cult/math/tree/7f4b795ce07c9d5318fa052b767281559d46b321/notes/analysis/krzyz/lean

MIT License

Copyright (c) 2026 Mira and the respective contributors

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
associated documentation files (the 'Software'), to deal in the Software without restriction, including
without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the
following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial
portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT
LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO
EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER
IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE
USE OR OTHER DEALINGS IN THE SOFTWARE.
-/

/- Original module Krzyz.Extend. -/
section SourceExtend

/-!
# Extension to the real boundary of the upper half-plane

Pointwise upper limits of the function give a continuous trace. At any
one boundary point with a finite limit of the complex derivative, the
real Fréchet derivative extends within the closed half-plane by the
mean value inequality on a convex set. Its restriction differentiates
the trace, and it gives a linear bound on the error of the value limit.
-/

open Set Filter Topology Complex Asymptotics

section
noncomputable section
namespace Krzyz.Slit

/-- Use the given function on the upper half-plane and the prescribed
boundary trace on the real axis. Values below the axis are unused. -/
def extend (F : ℂ → ℂ) (F₀ : ℝ → ℂ) (z : ℂ) : ℂ :=
  if 0 < z.im then F z else F₀ z.re

lemma extend_of_mem (F : ℂ → ℂ) (F₀ : ℝ → ℂ) {z : ℂ} (hz : z ∈ upper) :
    extend F F₀ z = F z := ite_eq_left hz

@[simp] lemma extend_ofReal (F : ℂ → ℂ) (F₀ : ℝ → ℂ) (t : ℝ) :
    extend F F₀ t = F₀ t := by simp [extend]

variable {F : ℂ → ℂ} {F₀ : ℝ → ℂ}

private lemma mem_closure_upper (t : ℝ) : (t : ℂ) ∈ closure upper := by
  rw [upper, closure_setOfPred_lt_im]
  exact le_of_eq (Complex.ofReal_im t).symm

/-- The limits alone force continuity up to the real axis. -/
theorem continuousOn_extend (hc : ContinuousOn F upper)
    (hlim : ∀ t : ℝ, Tendsto F (𝓝[upper] (t : ℂ)) (𝓝 (F₀ t))) :
    ContinuousOn (extend F F₀) (closure upper) := by
  have ht (z : ℂ) (hz : z ∈ closure upper) :
      Tendsto F (𝓝[upper] z) (𝓝 (extend F F₀ z)) := by
    by_cases hu : z ∈ upper
    · rw [extend_of_mem F F₀ hu]
      exact hc z hu
    rw [upper, closure_setOfPred_lt_im] at hz
    have hi : z.im = 0 := le_antisymm (le_of_not_gt hu) hz
    have he : z = (z.re : ℂ) := Complex.ext rfl hi
    rw [he, extend_ofReal]
    exact hlim z.re
  apply (continuousOn_extendFrom (Subset.refl (closure upper))
    (fun z hz => ⟨_, ht z hz⟩)).congr
  exact fun z hz => (extendFrom_eq hz (ht z hz)).symm

theorem diffContOnCl_extend (ha : AnalyticOnNhd ℂ F upper)
    (hlim : ∀ t : ℝ, Tendsto F (𝓝[upper] (t : ℂ)) (𝓝 (F₀ t))) :
    DiffContOnCl ℂ (extend F F₀) upper :=
  ⟨ha.differentiableOn.congr (fun _ hz => extend_of_mem F F₀ hz),
    continuousOn_extend ha.continuousOn hlim⟩

theorem continuous_trace (ha : AnalyticOnNhd ℂ F upper)
    (hlim : ∀ t : ℝ, Tendsto F (𝓝[upper] (t : ℂ)) (𝓝 (F₀ t))) :
    Continuous F₀ := by
  have h := (continuousOn_extend ha.continuousOn hlim).comp_continuous
    continuous_ofReal mem_closure_upper
  simpa [Function.comp_def] using h

/-- A derivative limit is needed only at t, without an a priori
continuity hypothesis on either trace. -/
theorem hasFDerivWithinAt_extend (ha : AnalyticOnNhd ℂ F upper)
    (hlim : ∀ t : ℝ, Tendsto F (𝓝[upper] (t : ℂ)) (𝓝 (F₀ t)))
    (t : ℝ) {g : ℂ} (hd : Tendsto (deriv F) (𝓝[upper] (t : ℂ)) (𝓝 g)) :
    HasFDerivWithinAt (extend F F₀) (g • (1 : ℂ →L[ℝ] ℂ)) (closure upper) (t : ℂ) := by
  have he := diffContOnCl_extend ha hlim
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv he.differentiableOn.real_of_complex
    (convex_halfSpace_im_gt 0) upper_open (fun z hz => (he.continuousOn z hz).mono subset_closure)
  apply (hd.smul_const (1 : ℂ →L[ℝ] ℂ)).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hg : extend F F₀ =ᶠ[𝓝 z] F :=
    eventuallyEq_of_mem (upper_open.mem_nhds hz) (fun _ hw => extend_of_mem F F₀ hw)
  have hh := (ha z hz).differentiableAt.hasDerivAt.congr_of_eventuallyEq hg
  exact hh.complexToReal_fderiv.fderiv.symm

/-- The derivative of the trace along the real line. -/
theorem hasDerivAt_trace (ha : AnalyticOnNhd ℂ F upper)
    (hlim : ∀ t : ℝ, Tendsto F (𝓝[upper] (t : ℂ)) (𝓝 (F₀ t)))
    (t : ℝ) {g : ℂ} (hd : Tendsto (deriv F) (𝓝[upper] (t : ℂ)) (𝓝 g)) :
    HasDerivAt F₀ g t := by
  have he := hasFDerivWithinAt_extend ha hlim t hd
  have ht := he.comp_hasDerivAt t (f := (ofRealCLM : ℝ → ℂ)) ofRealCLM.hasDerivAt
    (Eventually.of_forall mem_closure_upper)
  simpa [Function.comp_def] using ht

/-- A pointwise bound for approaches from the whole upper half-plane. -/
theorem isBigO_sub_trace (ha : AnalyticOnNhd ℂ F upper)
    (hlim : ∀ t : ℝ, Tendsto F (𝓝[upper] (t : ℂ)) (𝓝 (F₀ t)))
    (t : ℝ) {g : ℂ} (hd : Tendsto (deriv F) (𝓝[upper] (t : ℂ)) (𝓝 g)) :
    (fun z => F z - F₀ t) =O[𝓝[upper] (t : ℂ)] (fun z => ‖z - t‖) := by
  have he := (hasFDerivWithinAt_extend ha hlim t hd).mono subset_closure
  apply he.isBigO_sub.norm_right.congr' _ (EventuallyEq.refl _ _)
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [extend_of_mem F F₀ hz, extend_ofReal]

end Krzyz.Slit
end
end

end SourceExtend

/- Original module Krzyz.SlitGrowth. -/
section SourceSlitGrowth

/-!
# Far-field estimates for the inverse over a slit

For the branch approaching a simple pole, the cleared equation gives the
first two coefficients in the expansion at infinity. With a real pole and
real residue, the imaginary part decays quadratically on horizontal strips.
The derivative estimate uses the scaled limit from the one-pole calculation.
These bounds apply to the translated branches in §3.
-/

open Filter Topology Set Bornology Asymptotics
section
noncomputable section
namespace Krzyz

private lemma quadratic_decay {V : ℂ → ℂ} {L : ℂ}
    (h : Tendsto (fun q => q ^ 2 * V q) (cobounded ℂ) (𝓝 L)) :
    V =O[cobounded ℂ] (fun q : ℂ => (‖q‖ ^ 2)⁻¹) := by
  apply IsBigO.of_bound (‖L‖ + 1)
  filter_upwards [eventually_ne_cobounded (0 : ℂ),
    h.norm.eventually (gt_mem_nhds (show ‖L‖ < ‖L‖ + 1 by linarith))] with q hq he
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos (norm_pos_iff.mpr hq) 2), mul_comm]
  rw [norm_mul, norm_pow] at he
  exact he.le

namespace QuotientOn

variable (p : QuotientOn) {Z : ℂ → ℂ} {u : ℂ}

/-- The second scaled remainder tends to the residue times the derivative
of the cleared numerator. The branch need only satisfy the inverse equation
for all sufficiently large q. -/
theorem scaled_remainder (hd : ∀ z, p.D z = z - u)
    (hf : DifferentiableAt ℂ p.F u) (hs : ∀ᶠ q in cobounded ℂ, p.Solves q (Z q)) :
    Tendsto (fun q => q ^ 2 * (Z q - u - p.F u / q)) (cobounded ℂ)
      (𝓝 (p.F u * deriv p.F u)) := by
  have hz := p.tends_to_pole hd hs
  have hw := (continuousAt_dslope_same.mpr hf).tendsto.comp hz
  rw [dslope_same] at hw
  apply ((hf.continuousAt.tendsto.comp hz).mul hw).congr'
  filter_upwards [hs, eventually_ne_cobounded (0 : ℂ)] with q hq hne
  have he : p.F (Z q) = q * (Z q - u) := by rw [hq.2, hd]
  have hslope : (Z q - u) * dslope p.F u (Z q) = p.F (Z q) - p.F u :=
    sub_smul_dslope p.F u (Z q)
  change p.F (Z q) * dslope p.F u (Z q) = _
  rw [he, mul_assoc, hslope, he]
  field_simp

/-- The first-order term of the inverse at infinity has coefficient p.F u. -/
theorem expansion (hd : ∀ z, p.D z = z - u)
    (hf : AnalyticAt ℂ p.F u) (hs : ∀ᶠ q in cobounded ℂ, p.Solves q (Z q)) :
    (fun q => Z q - u - p.F u / q) =O[cobounded ℂ] (fun q : ℂ => (‖q‖ ^ 2)⁻¹) :=
  quadratic_decay (p.scaled_remainder hd hf.differentiableAt hs)

end QuotientOn

/-- For a real pole and residue the leading term contributes at most
|A| |Im q| / ‖q‖² to the absolute imaginary part. -/
theorem Slit.im_bound_of_expansion {Z : ℂ → ℂ} {u A : ℝ}
    (he : (fun q => Z q - (u : ℂ) - (A : ℂ) / q) =O[cobounded ℂ]
      (fun q : ℂ => (‖q‖ ^ 2)⁻¹)) :
    ∃ C > 0, ∀ᶠ q in cobounded ℂ, |(Z q).im| ≤ C * (|q.im| + 1) / ‖q‖ ^ 2 := by
  obtain ⟨D, hD, hb⟩ := he.exists_pos
  refine ⟨D + |A|, by positivity, ?_⟩
  filter_upwards [hb.bound] with q hq
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv] at hq
  have h₁ : |(Z q).im - ((A : ℂ) / q).im| ≤ D / ‖q‖ ^ 2 := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      (Complex.abs_im_le_norm _).trans hq
  have h₂ : |((A : ℂ) / q).im| = |A| * |q.im| / ‖q‖ ^ 2 := by
    simp [Complex.div_im, Complex.normSq_eq_norm_sq, abs_div, abs_mul,
      abs_of_nonneg (sq_nonneg ‖q‖)]
  calc
    |(Z q).im| ≤ |(Z q).im - ((A : ℂ) / q).im| + |((A : ℂ) / q).im| :=
      sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)
    _ ≤ D / ‖q‖ ^ 2 + |A| * |q.im| / ‖q‖ ^ 2 := add_le_add h₁ h₂.le
    _ ≤ _ := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith [abs_nonneg A, mul_nonneg hD.le (abs_nonneg q.im)]

/-- A quantitative form of quadratic decay with a strictly positive cutoff. -/
theorem Slit.bounds_of_decay {V : ℂ → ℂ}
    (h : V =O[cobounded ℂ] (fun q : ℂ => (‖q‖ ^ 2)⁻¹)) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ q : ℂ, R ≤ ‖q‖ → ‖V q‖ ≤ C / ‖q‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := h.exists_pos
  obtain ⟨s, -, hs⟩ := hasBasis_cobounded_norm.eventually_iff.mp hb.bound
  refine ⟨C, max s 1, hC, lt_max_of_lt_right zero_lt_one, ?_⟩
  intro q hq
  have hle := hs (x := q) ((le_max_left s 1).trans hq)
  rwa [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv] at hle

/-- A single pair of constants controls the expansion, the derivative and
the imaginary part in every direction outside a disk. -/
theorem Slit.bounds_of_expansion {Z : ℂ → ℂ} {u A : ℝ}
    (he : (fun q => Z q - (u : ℂ) - (A : ℂ) / q) =O[cobounded ℂ]
      (fun q : ℂ => (‖q‖ ^ 2)⁻¹))
    (hd : deriv Z =O[cobounded ℂ] (fun q : ℂ => (‖q‖ ^ 2)⁻¹)) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ q : ℂ, R ≤ ‖q‖ →
      ‖Z q - (u : ℂ) - (A : ℂ) / q‖ ≤ C / ‖q‖ ^ 2 ∧
      ‖deriv Z q‖ ≤ C / ‖q‖ ^ 2 ∧
      |(Z q).im| ≤ C * (|q.im| + 1) / ‖q‖ ^ 2 := by
  obtain ⟨B, S, hB, hS, hb⟩ := Slit.bounds_of_decay he
  obtain ⟨D, T, -, -, hd'⟩ := Slit.bounds_of_decay hd
  obtain ⟨M, -, hm⟩ := Slit.im_bound_of_expansion he
  obtain ⟨U, -, hu⟩ := hasBasis_cobounded_norm.eventually_iff.mp hm
  refine ⟨max B (max D M), max S (max T U), lt_max_of_lt_left hB, lt_max_of_lt_left hS, ?_⟩
  intro q hq
  obtain ⟨hs, ht, hu'⟩ := (show S ≤ ‖q‖ ∧ T ≤ ‖q‖ ∧ U ≤ ‖q‖ by simpa [max_le_iff] using hq)
  refine ⟨(hb q hs).trans ?_, (hd' q ht).trans ?_, (hu (x := q) hu').trans ?_⟩
  · exact div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · exact div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)) (sq_nonneg _)

namespace Phase.OnePole

variable {n N : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {j : Fin N} {K : Set ℂ}
  {l r : ℝ} {Z : ℂ → ℂ}

/-- The residue in the atomic normalization of §3. -/
theorem expansion {u : ℂ} (s : OnePole a n j u K)
    (hs : ∀ q ∈ Slit.target l r, s.quotient.Solves q (Z q)) :
    (fun q => Z q - u - 2 * n * (a.mass j : ℂ) / q) =O[cobounded ℂ]
      (fun q : ℂ => (‖q‖ ^ 2)⁻¹) := by
  have hu : s.quotient.F u = 2 * n * (a.mass j : ℂ) := by simp [quotient, cleared]
  rw [← hu]
  exact s.quotient.expansion (fun _ => rfl) (analytic_cleared a s.degree s.pole)
    ((Slit.Geometry.outside_compact l r).mono hs)

theorem derivative_decay {u : ℂ} (s : OnePole a n j u K)
    (ha : AnalyticOnNhd ℂ Z (Slit.target l r))
    (hs : ∀ q ∈ Slit.target l r, s.quotient.Solves q (Z q)) :
    deriv Z =O[cobounded ℂ] (fun q : ℂ => (‖q‖ ^ 2)⁻¹) :=
  quadratic_decay (s.limit_derivative ha hs)

theorem im_bound {u : ℝ} (s : OnePole a n j (u : ℂ) K)
    (hs : ∀ q ∈ Slit.target l r, s.quotient.Solves q (Z q)) :
    ∃ C > 0, ∀ᶠ q in cobounded ℂ, |(Z q).im| ≤ C * (|q.im| + 1) / ‖q‖ ^ 2 := by
  apply Slit.im_bound_of_expansion (u := u) (A := 2 * n * a.mass j)
  push_cast
  exact s.expansion hs

theorem im_bound_upper {u : ℝ} (s : OnePole a n j (u : ℂ) K)
    (hs : ∀ q ∈ Slit.target l r, s.quotient.Solves q (Z q)) :
    ∃ C > 0, ∀ᶠ q in cobounded ℂ, 0 ≤ q.im → |(Z q).im| ≤ C * (q.im + 1) / ‖q‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := s.im_bound hs
  refine ⟨C, hC, hb.mono fun q hq hy => ?_⟩
  rwa [abs_of_nonneg hy] at hq

theorem bounds {u : ℝ} (s : OnePole a n j (u : ℂ) K)
    (ha : AnalyticOnNhd ℂ Z (Slit.target l r))
    (hs : ∀ q ∈ Slit.target l r, s.quotient.Solves q (Z q)) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ q : ℂ, R ≤ ‖q‖ →
      ‖Z q - (u : ℂ) - ((2 * n * a.mass j : ℝ) : ℂ) / q‖ ≤ C / ‖q‖ ^ 2 ∧
      ‖deriv Z q‖ ≤ C / ‖q‖ ^ 2 ∧
      |(Z q).im| ≤ C * (|q.im| + 1) / ‖q‖ ^ 2 := by
  apply Slit.bounds_of_expansion _ (s.derivative_decay ha hs)
  push_cast
  exact s.expansion hs

/-- For estimating differences along translated segments, the same cutoff
can be chosen to guarantee differentiability in every direction. -/
theorem bounds_with_deriv {u : ℝ} (s : OnePole a n j (u : ℂ) K)
    (ha : AnalyticOnNhd ℂ Z (Slit.target l r))
    (hs : ∀ q ∈ Slit.target l r, s.quotient.Solves q (Z q)) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ q : ℂ, R ≤ ‖q‖ →
      DifferentiableAt ℂ Z q ∧
      ‖Z q - (u : ℂ) - ((2 * n * a.mass j : ℝ) : ℂ) / q‖ ≤ C / ‖q‖ ^ 2 ∧
      ‖deriv Z q‖ ≤ C / ‖q‖ ^ 2 ∧
      |(Z q).im| ≤ C * (|q.im| + 1) / ‖q‖ ^ 2 := by
  obtain ⟨C, R, hC, hR, h⟩ := s.bounds ha hs
  obtain ⟨S, -, hS⟩ := hasBasis_cobounded_norm.eventually_iff.mp
    (Slit.Geometry.outside_compact l r)
  refine ⟨C, max R S, hC, lt_max_of_lt_left hR, ?_⟩
  intro q hq
  exact ⟨(ha q (hS ((le_max_right R S).trans hq))).differentiableAt,
    h q ((le_max_left R S).trans hq)⟩

end Phase.OnePole

/-- The entire branch off the slit has values in the same compact set. -/
theorem Slit.bounded_of_solves {p : QuotientOn} {l r : ℝ} {Z : ℂ → ℂ}
    (hs : ∀ q ∈ Slit.target l r, p.Solves q (Z q)) :
    ∃ B > 0, ∀ q ∈ Slit.target l r, ‖Z q‖ ≤ B := by
  obtain ⟨B, hb⟩ := p.compact.isBounded.exists_norm_le
  exact ⟨max B 1, lt_max_of_lt_right zero_lt_one,
    fun q hq => (hb _ (hs q hq).1).trans (le_max_left B 1)⟩

/-- For a representative continuous up to the real axis from above, the
off-slit bound passes to the prescribed upper boundary values as well. -/
theorem Slit.bounded_closed_upper {p : QuotientOn} {l r : ℝ} {Z : ℂ → ℂ}
    (hs : ∀ q ∈ Slit.target l r, p.Solves q (Z q))
    (hc : ContinuousOn Z {q : ℂ | 0 ≤ q.im}) :
    ∃ B > 0, ∀ q : ℂ, 0 ≤ q.im → ‖Z q‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := Slit.bounded_of_solves hs
  refine ⟨B, hB, ?_⟩
  intro q hq
  let line (y : ℝ) := q + y * Complex.I
  have hpos : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < (line y).im := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    simpa [line] using add_pos_of_nonneg_of_pos hq (show 0 < y from hy)
  have ht : Tendsto line (𝓝[>] (0 : ℝ)) (𝓝[{z : ℂ | 0 ≤ z.im}] q) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hpos.mono fun _ h => h.le⟩
    have hline : Continuous line := by unfold line; fun_prop
    simpa [line] using (hline.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  exact le_of_tendsto ((hc q hq).tendsto.comp ht).norm
    (hpos.mono fun _ h => hb _ (Slit.mem_target.mpr (Or.inl h.ne')))

end Krzyz
end
end

end SourceSlitGrowth

/- Original module Krzyz.UpperLine. -/
section SourceUpperLine

/-!
# Vanishing of horizontal integrals in the upper half-plane

For a holomorphic function with quadratic decay, close the segment
[-T,T] at height y by three sides at distance at least T from zero.
Each of these sides has length at most 2T, so its integral tends to zero.
-/

open Set MeasureTheory Filter Topology Bornology Asymptotics Complex

section
noncomputable section
namespace Krzyz.Slit

variable {F : ℂ → ℂ} {y : ℝ}

private lemma upper_decay
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹)) :
    ∃ C > 0, ∃ R : ℝ, ∀ T : ℝ, R ≤ T → 0 < T → ∀ z ∈ upper, T ≤ ‖z‖ →
      ‖F z‖ ≤ C / T ^ 2 := by
  obtain ⟨C, hC, hc⟩ := hdecay.exists_pos
  obtain ⟨R, _, hR⟩ := atTop_basis.cobounded_of_norm.eventually_iff.mp
    (eventually_inf_principal.mp hc.bound)
  refine ⟨C, hC, R, fun T ht ht' z hz hn => ?_⟩
  have hb := hR (show R ≤ ‖z‖ from ht.trans hn) hz
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (‖z‖ ^ 2)⁻¹), ← div_eq_mul_inv] at hb
  exact hb.trans (div_le_div_of_nonneg_left hC.le (by positivity) (by gcongr))

/-- Integrability on each horizontal line follows from continuity there
and the quadratic estimate at both ends. -/
theorem integrable_upper_line (hc : ContinuousOn F upper)
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹))
    (hy : 0 < y) : Integrable (fun t : ℝ => F (t + y * I)) := by
  have hu (t : ℝ) : (t : ℂ) + y * I ∈ upper := by simpa [upper] using hy
  have hcont : Continuous (fun t : ℝ => F (t + y * I)) :=
    hc.comp_continuous (f := fun t : ℝ => (t : ℂ) + y * I) (by fun_prop) hu
  apply hcont.locallyIntegrable.integrable_of_isBigO_cocompact _
    (integrable_inv_one_add_sq.integrableAtFilter _)
  obtain ⟨C, hC, R, hb⟩ := upper_decay hdecay
  apply IsBigO.of_bound (2 * C)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop R,
    tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with t hR ht
  have hn : ‖t‖ ≤ ‖(t : ℂ) + y * I‖ := by
    simpa [Real.norm_eq_abs] using abs_re_le_norm ((t : ℂ) + y * I)
  have hp : 0 < ‖t‖ := zero_lt_one.trans_le ht
  refine (hb ‖t‖ hR hp _ (hu t) hn).trans ?_
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1 + t ^ 2)⁻¹), ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity), mul_comm 2 C, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [Real.norm_eq_abs, sq_abs]
  have hs : 1 ≤ t ^ 2 := by simpa [Real.norm_eq_abs] using one_le_pow₀ ht (n := 2)
  linarith

private lemma edge_limit
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹))
    (a b : ℝ → ℝ) (p : ℝ → ℝ → ℂ)
    (he : ∀ᶠ T in atTop, |b T - a T| ≤ 2 * T ∧
      ∀ t ∈ uIoc (a T) (b T), p T t ∈ upper ∧ T ≤ ‖p T t‖) :
    Tendsto (fun T => ∫ t in a T..b T, F (p T t)) atTop (𝓝 0) := by
  obtain ⟨C, hC, R, hb⟩ := upper_decay hdecay
  apply squeeze_zero_norm' (a := fun T : ℝ => 2 * C / T) _
    (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [he, eventually_ge_atTop R, eventually_gt_atTop 0] with T ht hR hp
  have hbound (t) (hm : t ∈ uIoc (a T) (b T)) : ‖F (p T t)‖ ≤ C / T ^ 2 :=
    hb T hR hp _ (ht.2 t hm).1 (ht.2 t hm).2
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans ?_
  calc
    _ ≤ C / T ^ 2 * (2 * T) := mul_le_mul_of_nonneg_left ht.1 (by positivity)
    _ = 2 * C / T := by field_simp

private lemma top_limit
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹)) :
    Tendsto (fun T : ℝ => ∫ t : ℝ in -T..T, F (t + T * I)) atTop (𝓝 0) := by
  apply edge_limit hdecay (fun T => -T) id (fun T t => t + T * I)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
  refine ⟨by simp [two_mul, abs_of_pos (add_pos ht ht)], fun t _ => ⟨by simpa [upper] using ht, ?_⟩⟩
  simpa [abs_of_pos ht] using abs_im_le_norm ((t : ℂ) + T * I)

private lemma side_limit
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹))
    (hy : 0 < y) (b : ℝ → ℝ) (hb : ∀ T > 0, |b T| = T) :
    Tendsto (fun T : ℝ => ∫ t : ℝ in y..T, F (b T + t * I)) atTop (𝓝 0) := by
  apply edge_limit hdecay (fun _ => y) id (fun T t => b T + t * I)
  filter_upwards [eventually_ge_atTop y] with T ht
  have hp := hy.trans_le ht
  refine ⟨?_, fun t hm => ⟨?_, ?_⟩⟩
  · rw [id_eq, abs_of_nonneg (sub_nonneg.mpr ht)]
    linarith
  · rw [id_eq, uIoc_of_le ht] at hm
    simpa [upper] using hy.trans hm.1
  · simpa [hb T hp] using abs_re_le_norm ((b T : ℂ) + t * I)

private lemma rectangle (ha : AnalyticOnNhd ℂ F upper) (hy : 0 < y)
    {T : ℝ} (ht : y ≤ T) :
    (∫ t : ℝ in -T..T, F (t + y * I)) - (∫ t : ℝ in -T..T, F (t + T * I)) +
      I * (∫ t : ℝ in y..T, F (T + t * I)) -
      I * (∫ t : ℝ in y..T, F (-(T : ℂ) + t * I)) = 0 := by
  have hr := integral_boundary_rect_eq_zero_of_differentiableOn F
    (⟨-T, y⟩ : ℂ) (⟨T, T⟩ : ℂ) (ha.differentiableOn.mono (by
      intro z hz
      have hi : z.im ∈ uIcc y T := hz.2
      rw [uIcc_of_le ht] at hi
      exact hy.trans_le hi.1))
  simpa only [smul_eq_mul, ofReal_neg] using hr

/-- Cauchy-Goursat on expanding rectangles, keeping the base at y > 0. -/
theorem integral_upper_line (ha : AnalyticOnNhd ℂ F upper)
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹))
    (hy : 0 < y) : (∫ t : ℝ, F (t + y * I)) = 0 := by
  have hbase := intervalIntegral_tendsto_integral
    (integrable_upper_line ha.continuousOn hdecay hy) tendsto_neg_atTop_atBot tendsto_id
  have hright := side_limit hdecay hy id (fun _ ht => abs_of_pos ht)
  have hleft := side_limit hdecay hy (fun T => -T)
    (fun _ ht => (abs_neg _).trans (abs_of_pos ht))
  have hr := ((hbase.sub (top_limit hdecay)).add (hright.const_mul I)).sub (hleft.const_mul I)
  have he := tendsto_nhds_unique_of_eventuallyEq hr
    (tendsto_const_nhds (x := (0 : ℂ))) (by
      filter_upwards [eventually_ge_atTop y] with T ht
      simpa only [id_eq, ofReal_neg] using rectangle ha hy ht)
  simpa using he

end Krzyz.Slit
end
end

end SourceUpperLine

/- Original module Krzyz.LineLimit. -/
section SourceLineLimit

/-!
# Boundary integrals as limits of horizontal lines

An upper half-plane function may have finitely many boundary singularities
of order strictly less than one on the interval under consideration. We
control all sufficiently low horizontal lines by one integrable function.
A separate quadratic decay hypothesis permits integration over the whole
line. No holomorphy or regularity at the exceptional points is required.
-/

open Set Filter Topology Bornology Asymptotics MeasureTheory Complex
open scoped Interval
section
noncomputable section
namespace Krzyz.Slit

variable {E : Type*} [NormedAddCommGroup E] {F : ℂ → E} {f : ℝ → E}

namespace LineLimit

private lemma mem_upper (x : ℝ) {y : ℝ} (hy : 0 < y) :
    (x : ℂ) + y * I ∈ upper := by
  simpa [upper] using hy

private lemma tends (x : ℝ) :
    Tendsto (fun y : ℝ => (x : ℂ) + y * I) (𝓝[>] 0) (𝓝[upper] ↑x) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun y : ℝ => (x : ℂ) + y * I) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  · exact eventually_mem_nhdsWithin.mono fun y hy => mem_upper x hy

private lemma meas (hF : ContinuousOn F upper) (μ : Measure ℝ) :
    ∀ᶠ y : ℝ in 𝓝[>] 0, AEStronglyMeasurable (fun t : ℝ => F (t + y * I)) μ := by
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hc : Continuous (fun t : ℝ => (t : ℂ) + y * I) := by fun_prop
  exact (hF.comp_continuous hc (fun t => mem_upper t hy)).aestronglyMeasurable

/-- A bound integrable on the full real line, required to dominate the
horizontal values only on s. Local bounds can then be added. -/
private def Dominated (F : ℂ → E) (s : Set ℝ) : Prop :=
  ∃ B : ℝ → ℝ, Integrable B ∧ (∀ t, 0 ≤ B t) ∧
    ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ᵐ t : ℝ, t ∈ s → ‖F (t + y * I)‖ ≤ B t

private lemma Dominated.mono {s t : Set ℝ} (h : Dominated F t) (hst : s ⊆ t) :
    Dominated F s := by
  obtain ⟨B, hi, hn, hb⟩ := h
  exact ⟨B, hi, hn, hb.mono fun _ h => h.mono fun _ ht hs => ht (hst hs)⟩

private lemma Dominated.union {s t : Set ℝ} (hs : Dominated F s) (ht : Dominated F t) :
    Dominated F (s ∪ t) := by
  obtain ⟨B, hi, hn, hb⟩ := hs
  obtain ⟨C, hj, hm, hc⟩ := ht
  refine ⟨fun t => B t + C t, hi.add hj, fun t => add_nonneg (hn t) (hm t), ?_⟩
  filter_upwards [hb, hc] with y hy hy'
  filter_upwards [hy, hy'] with t ht ht'
  rintro (hs | hu)
  · exact (ht hs).trans (le_add_of_nonneg_right (hm _))
  · exact (ht' hu).trans (le_add_of_nonneg_left (hn _))

/-- Local integrability of the absolute real power. Taking a complex power
and then its norm handles both signs of t - x. -/
private lemma integrable_power (x : ℝ) {a : ℝ} (ha : -1 < a) :
    Integrable ((Icc (-1 + x) (1 + x)).indicator (fun t => |t - x| ^ a)) := by
  have hc := intervalIntegral.intervalIntegrable_cpow' (a := -1) (b := 1)
    (r := (a : ℂ)) (by simpa using ha)
  have hr : IntervalIntegrable (fun t : ℝ => |t - x| ^ a) volume (-1 + x) (1 + x) := by
    simpa only [Complex.norm_cpow_real, Complex.norm_real, Real.norm_eq_abs] using
      (hc.comp_sub_right x).norm
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp hr)

/-- On a small rectangle above x the horizontal distance gives the
majorant for a nonpositive power. A positive power is bounded by one. -/
private lemma dominated_near {x a : ℝ} (ha : -1 < a)
    (h : F =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a)) :
    ∃ s ∈ 𝓝 x, Dominated F s := by
  obtain ⟨C, hC, hb⟩ := h.exists_nonneg
  have hb' : ∀ᶠ z in 𝓝 (x : ℂ), z ∈ upper →
      ‖F z‖ ≤ C * ‖z - x‖ ^ a ∧ ‖z - x‖ ≤ 1 := by
    filter_upwards [eventually_nhdsWithin_iff.mp hb.bound,
      Metric.ball_mem_nhds (x : ℂ) zero_lt_one] with z hz hm
    intro hu
    have hle := hz hu
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hle
    exact ⟨hle, by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hm).le⟩
  let p (q : ℝ × ℝ) := (q.1 : ℂ) + q.2 * I
  have hc : Continuous p := by unfold p; fun_prop
  have ht : Tendsto p (𝓝 (x, 0)) (𝓝 (x : ℂ)) := by
    simpa [p] using hc.tendsto (x, 0)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (ht.eventually hb')
  let J := Icc (-1 + x) (1 + x)
  have hJ : J ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  let B := J.indicator (fun t => |t - x| ^ min a 0)
  have hB : Integrable B := integrable_power x (lt_min ha (by norm_num))
  have hB₀ : ∀ t, 0 ≤ B t :=
    Set.indicator_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨U ∩ J, inter_mem hU hJ, fun t => C * B t, hB.const_mul C,
    fun t => mul_nonneg hC (hB₀ t), ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hV, self_mem_nhdsWithin] with y hy hy'
  have hae : ∀ᵐ t : ℝ, t ≠ x := by simp [ae_iff]
  filter_upwards [hae] with t ht'
  rintro ⟨htU, htJ⟩
  have hz : p (t, y) ∈ upper := mem_upper t hy'
  obtain ⟨hF, hnorm⟩ := hUV (a := (t, y)) ⟨htU, hy⟩ hz
  change ‖F (p (t, y))‖ ≤ C * J.indicator _ t
  rw [Set.indicator_of_mem htJ]
  refine hF.trans (mul_le_mul_of_nonneg_left ?_ hC)
  rcases le_total a 0 with hneg | hpos
  · rw [min_eq_left hneg]
    have hle : |t - x| ≤ ‖p (t, y) - x‖ := by
      simpa [p] using Complex.abs_re_le_norm (p (t, y) - x)
    exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr ht')) hle hneg
  · rw [min_eq_right hpos, Real.rpow_zero]
    exact Real.rpow_le_one (norm_nonneg _) hnorm hpos

private lemma dominated_compact {K : Set ℝ} (hK : IsCompact K) (S : Finset ℝ)
    (hlim : ∀ x ∈ K, x ∉ S → Tendsto F (𝓝[upper] (x : ℂ)) (𝓝 (f x)))
    (hex : ∀ x ∈ K, x ∈ S → ∃ a : ℝ, -1 < a ∧
      F =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a)) : Dominated F K := by
  apply hK.induction_on (p := Dominated F)
  · exact ⟨fun _ => 0, by simp, fun _ => le_rfl, by simp⟩
  · exact fun _ _ hst ht => ht.mono hst
  · exact fun _ _ hs ht => hs.union ht
  · intro x hx
    have hb : ∃ a : ℝ, -1 < a ∧ F =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a) := by
      by_cases h : x ∈ S
      · exact hex x hx h
      · exact ⟨0, by norm_num, by simpa using (hlim x hx h).isBigO_one ℝ⟩
    obtain ⟨a, ha, hb⟩ := hb
    obtain ⟨s, hs, hd⟩ := dominated_near ha hb
    exact ⟨s, mem_nhdsWithin_of_mem_nhds hs, hd⟩

/-- The far part of every horizontal line admits the same Cauchy kernel
majorant. The norm of the complex point is at least the horizontal norm. -/
private lemma dominated_tail
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹)) :
    ∃ R : ℝ, Dominated F (Icc (-R) R)ᶜ := by
  obtain ⟨C, hC, hb⟩ := hdecay.exists_nonneg
  obtain ⟨s, -, hs⟩ := hasBasis_cobounded_norm.eventually_iff.mp
    (eventually_inf_principal.mp hb.bound)
  let R := max s 1
  refine ⟨R, fun t => (C * 2) * (1 + t ^ 2)⁻¹,
    integrable_inv_one_add_sq.const_mul (C * 2), fun t => by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  apply Eventually.of_forall
  intro t ht
  have hR : R < |t| := lt_of_not_ge (fun h => ht (abs_le.mp h))
  let z := (t : ℂ) + y * I
  have htz : |t| ≤ ‖z‖ := by simpa [z] using Complex.abs_re_le_norm z
  have hzs : s ≤ ‖z‖ := (le_max_left _ _).trans (hR.le.trans htz)
  have hz1 : 1 < ‖z‖ := (le_max_right _ _).trans_lt (hR.trans_le htz)
  have hz0 : 0 < ‖z‖ ^ 2 := pow_pos (zero_lt_one.trans hz1) _
  have hb' := hs (x := z) hzs (mem_upper t hy)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (‖z‖ ^ 2)⁻¹)] at hb'
  apply hb'.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  have hsq : t ^ 2 ≤ ‖z‖ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) htz 2
  rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hz0 (by positivity)]
  nlinarith

variable [NormedSpace ℝ E]

/-- Dominated convergence for the restricted Lebesgue measure. A single
sequence of good heights also verifies integrability of the limit itself. -/
private lemma apply_dct {K : Set ℝ} (hK : MeasurableSet K) (hD : Dominated F K)
    (hF : ContinuousOn F upper) (S : Finset ℝ)
    (hlim : ∀ x ∈ K, x ∉ S → Tendsto F (𝓝[upper] (x : ℂ)) (𝓝 (f x))) :
    IntegrableOn f K ∧ Tendsto (fun y : ℝ => ∫ t in K, F (t + y * I)) (𝓝[>] 0)
      (𝓝 (∫ t in K, f t)) := by
  obtain ⟨B, hi, -, hb⟩ := hD
  let G (y t : ℝ) := F (t + y * I)
  have hmeas : ∀ᶠ y in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (G y) (volume.restrict K) :=
    meas hF _
  have hbound : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂volume.restrict K, ‖G y t‖ ≤ B t :=
    hb.mono fun _ h => (ae_restrict_iff' hK).mpr h
  have hpoint : ∀ᵐ t ∂volume.restrict K,
      Tendsto (fun y => G y t) (𝓝[>] 0) (𝓝 (f t)) := by
    have hae : ∀ᵐ t : ℝ, t ∉ S := by simpa [ae_iff] using S.measure_zero volume
    apply (ae_restrict_iff' hK).mpr
    exact hae.mono fun t ht htk => (hlim t htk ht).comp (tends t)
  have hi' : Integrable B (volume.restrict K) := hi.integrableOn
  refine ⟨?_, tendsto_integral_filter_of_dominated_convergence B hmeas hbound hi' hpoint⟩
  obtain ⟨u, hu, hall⟩ := exists_seq_forall_of_frequently (hmeas.and hbound).frequently
  have hseq : ∀ᵐ t ∂volume.restrict K, Tendsto (fun n => G (u n) t) atTop (𝓝 (f t)) :=
    hpoint.mono fun _ h => h.comp hu
  exact ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hall n).1) hseq,
    hasFiniteIntegral_of_dominated_convergence hi'.hasFiniteIntegral (fun n => (hall n).2) hseq⟩

end LineLimit

open LineLimit

variable [NormedSpace ℝ E]

/-- The boundary function is integrable on an arbitrary compact interval,
and the oriented integrals on horizontal translates converge to its integral.
The boundary and growth hypotheses are local to the unordered interval.
In particular this applies to a single period of a periodic function. -/
theorem line_limit_interval (hF : ContinuousOn F upper) (S : Finset ℝ) (c d : ℝ)
    (hlim : ∀ x ∈ uIcc c d, x ∉ S → Tendsto F (𝓝[upper] (x : ℂ)) (𝓝 (f x)))
    (hex : ∀ x ∈ uIcc c d, x ∈ S → ∃ a : ℝ, -1 < a ∧
      F =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a)) :
    IntervalIntegrable f volume c d ∧
      Tendsto (fun y : ℝ => ∫ t in c..d, F (t + y * I)) (𝓝[>] 0)
        (𝓝 (∫ t in c..d, f t)) := by
  have hd := dominated_compact isCompact_uIcc S hlim hex
  obtain ⟨hi, ht⟩ := apply_dct measurableSet_uIoc (hd.mono uIoc_subset_uIcc) hF S
    (fun x hx => hlim x (uIoc_subset_uIcc hx))
  refine ⟨intervalIntegrable_iff.mpr hi, ?_⟩
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  exact tendsto_const_nhds.smul ht

/-- With quadratic decay at infinity in the upper half-plane, the boundary
function is integrable on the whole line and its integral is the limit of
the horizontal integrals. The values assigned to f on S are arbitrary. -/
theorem line_limit (hF : ContinuousOn F upper) (S : Finset ℝ)
    (hlim : ∀ x : ℝ, x ∉ S → Tendsto F (𝓝[upper] (x : ℂ)) (𝓝 (f x)))
    (hex : ∀ x ∈ S, ∃ a : ℝ, -1 < a ∧
      F =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a))
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹)) :
    Integrable f ∧
      Tendsto (fun y : ℝ => ∫ t : ℝ, F (t + y * I)) (𝓝[>] 0) (𝓝 (∫ t, f t)) := by
  obtain ⟨R, htail⟩ := dominated_tail hdecay
  have hmid : Dominated F (Icc (-R) R) := dominated_compact isCompact_Icc S
    (fun x _ => hlim x) (fun x _ => hex x)
  have hall : Dominated F univ := by simpa using hmid.union htail
  simpa only [IntegrableOn, Measure.restrict_univ] using
    apply_dct MeasurableSet.univ hall hF S (fun x _ => hlim x)

end Krzyz.Slit
end
end

end SourceLineLimit

/- Original module Krzyz.UpperBoundary. -/
section SourceUpperBoundary

/-!
# Boundary integrals with a real simple-pole term at infinity

A real leading coefficient A allows subtraction of A / (z + I).
This regularizes the integrand at infinity without introducing a pole
in the closed upper half-plane. Its imaginary trace has integral -πA.
-/

open Set MeasureTheory Filter Topology Bornology Asymptotics Complex

section
noncomputable section
namespace Krzyz.Slit

variable {F : ℂ → ℂ} {f : ℝ → ℂ} {A : ℝ}

private lemma add_I_ne_zero {z : ℂ} (hz : 0 ≤ z.im) : z + I ≠ 0 := by
  intro he
  have hi := congrArg im he
  simp only [add_im, I_im, zero_im] at hi
  linarith

private lemma shift_decay
    (hdecay : (fun z => F z - A / z) =O[cobounded ℂ ⊓ 𝓟 upper]
      (fun z : ℂ => (‖z‖ ^ 2)⁻¹)) :
    (fun z => F z - A / (z + I)) =O[cobounded ℂ ⊓ 𝓟 upper]
      (fun z : ℂ => (‖z‖ ^ 2)⁻¹) := by
  have hterm : (fun z : ℂ => A / z - A / (z + I)) =O[cobounded ℂ ⊓ 𝓟 upper]
      (fun z : ℂ => (‖z‖ ^ 2)⁻¹) := by
    apply IsBigO.of_bound ‖(A : ℂ)‖
    rw [eventually_inf_principal]
    refine .of_forall fun z hz => ?_
    change 0 < z.im at hz
    have hn : z ≠ 0 := fun he => hz.ne' (congrArg im he)
    have hn' := add_I_ne_zero hz.le
    have hmon : ‖z‖ ≤ ‖z + I‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [Complex.sq_norm, normSq_apply, add_re, add_im, I_re, I_im, add_zero]
      linarith
    have he : (A : ℂ) / z - A / (z + I) = A * I / (z * (z + I)) := by
      field_simp
      ring
    rw [he, norm_div, norm_mul, norm_I, mul_one, norm_mul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (‖z‖ ^ 2)⁻¹), ← div_eq_mul_inv, sq]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hmon (norm_nonneg _))
  exact (hdecay.add hterm).congr_left fun z => by abel

/-- A bounded correction preserves a locally integrable power bound.
If the exponent is positive, weaken it to zero. -/
private lemma shift_bound {x a : ℝ} (A : ℝ)
    (ha : F =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a)) :
    (fun z => F z - A / (z + I)) =O[𝓝[upper] (x : ℂ)]
      (fun z => ‖z - x‖ ^ min a 0) := by
  have hdist : ∀ᶠ z : ℂ in 𝓝[upper] (x : ℂ), 0 < ‖z - x‖ ∧ ‖z - x‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (x : ℂ) zero_lt_one)] with z hz hm
    rw [Metric.mem_ball, dist_eq_norm] at hm
    refine ⟨norm_pos_iff.mpr (sub_ne_zero.mpr ?_), hm.le⟩
    intro he
    change 0 < z.im at hz
    exact hz.ne' (congrArg im he)
  apply IsBigO.sub (ha.trans ?_)
  · apply IsBigO.of_bound ‖(A : ℂ)‖
    filter_upwards [hdist, self_mem_nhdsWithin] with z hd hz
    change 0 < z.im at hz
    have h1 : 1 ≤ ‖z + I‖ := by
      refine le_trans ?_ (abs_im_le_norm _)
      rw [add_im, I_im]
      exact (le_add_of_nonneg_left hz.le).trans (le_abs_self _)
    rw [norm_div, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact (div_le_self (norm_nonneg _) h1).trans
      (le_mul_of_one_le_right (norm_nonneg _)
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd.1 hd.2 (min_le_right _ _)))
  · apply IsBigO.of_bound 1
    filter_upwards [hdist] with z hd
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 (min_le_left _ _)

private lemma integral_shift
    (hi : Integrable (fun x : ℝ => f x - A / ((x : ℂ) + I)))
    (hz : (∫ x : ℝ, f x - A / ((x : ℂ) + I)) = 0) :
    Integrable (fun x => (f x).im) ∧ (∫ x, (f x).im) = -Real.pi * A := by
  let g (x : ℝ) := f x - A / ((x : ℂ) + I)
  have him : Integrable (fun x => (g x).im) := hi.im
  have he : (∫ x, (g x).im) = 0 := by
    have hv : (∫ x, (g x).im) = (∫ x, g x).im := integral_im hi
    exact hv.trans (congrArg im hz)
  have hadd : (fun x => (f x).im) = fun x => (g x).im + (-A) * (1 + x ^ 2)⁻¹ := by
    funext x
    simp [g, Complex.div_im, normSq_apply]
    ring
  rw [hadd]
  have hc := integrable_inv_one_add_sq.const_mul (-A)
  refine ⟨him.add hc, ?_⟩
  rw [integral_add him hc, he, integral_const_mul, integral_univ_inv_one_add_sq]
  ring


/-- Integrable singularities on a finite exceptional set are allowed.
Quadratic decay gives zero integral of the full complex boundary trace. -/
theorem boundary_integral_zero (ha : AnalyticOnNhd ℂ F upper) (S : Finset ℝ)
    (hlim : ∀ x : ℝ, x ∉ S → Tendsto F (𝓝[upper] (x : ℂ)) (𝓝 (f x)))
    (hex : ∀ x ∈ S, ∃ a : ℝ, -1 < a ∧ F =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a))
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹)) :
    Integrable f ∧ (∫ x, f x) = 0 := by
  obtain ⟨hi, ht⟩ := line_limit ha.continuousOn S hlim hex hdecay
  refine ⟨hi, tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact integral_upper_line ha hdecay hy

set_option maxHeartbeats 1000000 in
/-- A real A/z leading term at infinity contributes -πA to the imaginary
boundary integral. The real part need not be integrable. -/
theorem boundary_integral_im (ha : AnalyticOnNhd ℂ F upper) (S : Finset ℝ)
    (hlim : ∀ x : ℝ, x ∉ S → Tendsto F (𝓝[upper] (x : ℂ)) (𝓝 (f x)))
    (hex : ∀ x ∈ S, ∃ a : ℝ, -1 < a ∧ F =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a))
    (hdecay : (fun z => F z - A / z) =O[cobounded ℂ ⊓ 𝓟 upper]
      (fun z : ℂ => (‖z‖ ^ 2)⁻¹)) :
    Integrable (fun x => (f x).im) ∧ (∫ x, (f x).im) = -Real.pi * A := by
  let H (z : ℂ) := F z - A / (z + I)
  have hH : AnalyticOnNhd ℂ H upper := by
    intro z hz
    change 0 < z.im at hz
    exact (ha z hz).sub (analyticAt_const.div (analyticAt_id.add analyticAt_const)
      (add_I_ne_zero hz.le))
  have hl (x : ℝ) (hx : x ∉ S) : Tendsto H (𝓝[upper] (x : ℂ))
      (𝓝 (f x - A / ((x : ℂ) + I))) :=
    (hlim x hx).sub (tendsto_const_nhds.div
      ((tendsto_id.mono_left nhdsWithin_le_nhds).add_const I) (add_I_ne_zero le_rfl))
  have hs (x : ℝ) (hx : x ∈ S) :
      ∃ a : ℝ, -1 < a ∧ H =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a) := by
    obtain ⟨a, ha', hb⟩ := hex x hx
    exact ⟨min a 0, lt_min ha' (by norm_num), shift_bound A hb⟩
  obtain ⟨hi, hz⟩ := boundary_integral_zero hH S hl hs (shift_decay hdecay)
  exact integral_shift hi hz

end Krzyz.Slit
end
end

end SourceUpperBoundary
