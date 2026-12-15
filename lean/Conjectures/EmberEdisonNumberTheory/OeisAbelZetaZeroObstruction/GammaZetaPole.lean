import Conjectures.EmberEdisonNumberTheory.OeisAbelMellinHolomorphy.AbelMellin
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The zeta-zero obstruction for an Abel limit

This file proves the analytic-continuation step in the A055615 disproof.

The function space and endpoint assumptions are the ones in `AbelMellin`:
`f : ℝ → ℂ` is locally integrable on `Ioi 0`, has a finite right limit at zero,
and is `O(exp (-a * t))` at `+∞`.  The only Mellin identity supplied as an
explicit premise is the absolutely convergent identity on `2 < s.re`:

`mellin f s = Γ s / ζ (s - 1)`.

The proof multiplies by `ζ (s - 1)` and applies the analytic identity theorem
on a convex horizontal strip which contains both a point with real part `3`
and `ρ + 1`, while avoiding the shifted zeta pole `s = 2`.  The strip is
defined using `s.im * ρ.im`, so the same proof handles positive and negative
imaginary parts.

At a nontrivial zero `ρ`, the continued identity gives
`mellin f (ρ + 1) * ζ ρ = Γ (ρ + 1)`.  The left side is zero, whereas
`Γ (ρ + 1) ≠ 0` because `0 < (ρ + 1).re`.  This contradicts the finite-limit
hypothesis.
-/

open MeasureTheory Set Filter Asymptotics TopologicalSpace
open Real
open Complex hiding exp log
open scoped Topology

namespace OEIS.A055615

noncomputable section

/-- A zero in the critical strip with nonzero imaginary part.  The nonzero
imaginary part is the only zero-location input needed to choose a continuation
strip avoiding `s = 2`. -/
def IsNontrivialZetaZero (ρ : ℂ) : Prop :=
  riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im ≠ 0

/-- A convex horizontal strip in the right half-plane.  Multiplication by the
fixed real number `ρ.im` makes the definition sign-independent. -/
def zetaContinuationStrip (ρ : ℂ) : Set ℂ :=
  ({z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im * ρ.im}) ∩
    {z : ℂ | z.im * ρ.im < 2 * ρ.im ^ 2}

theorem isOpen_zetaContinuationStrip (ρ : ℂ) :
    IsOpen (zetaContinuationStrip ρ) := by
  unfold zetaContinuationStrip
  exact ((Complex.isOpen_re_gt 0).inter
    (isOpen_lt continuous_const (Complex.continuous_im.mul continuous_const))).inter
    (isOpen_lt (Complex.continuous_im.mul continuous_const) continuous_const)

theorem convex_zetaContinuationStrip (ρ : ℂ) :
    Convex ℝ (zetaContinuationStrip ρ) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨⟨hxre, hxim⟩, hxim_top⟩
  rcases hy with ⟨⟨hyre, hyim⟩, hyim_top⟩
  change 0 < x.re at hxre
  change 0 < x.im * ρ.im at hxim
  change x.im * ρ.im < 2 * ρ.im ^ 2 at hxim_top
  change 0 < y.re at hyre
  change 0 < y.im * ρ.im at hyim
  change y.im * ρ.im < 2 * ρ.im ^ 2 at hyim_top
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hre : (a • x + b • y).re = a * x.re + b * y.re := by
      simp [add_re]
    change 0 < (a • x + b • y).re
    rw [hre]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb_one : b = 1 := by linarith
      simp [hb_one, hyre]
    · have hx' : 0 < a * x.re := mul_pos ha_pos hxre
      have hy' : 0 ≤ b * y.re := mul_nonneg hb hyre.le
      linarith
  · have him : (a • x + b • y).im * ρ.im =
        a * (x.im * ρ.im) + b * (y.im * ρ.im) := by
      simp [add_im]
      ring
    change 0 < (a • x + b • y).im * ρ.im
    rw [him]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb_one : b = 1 := by linarith
      simp [hb_one, hyim]
    · have hx' : 0 < a * (x.im * ρ.im) := mul_pos ha_pos hxim
      have hy' : 0 ≤ b * (y.im * ρ.im) := mul_nonneg hb hyim.le
      linarith
  · have him : (a • x + b • y).im * ρ.im =
        a * (x.im * ρ.im) + b * (y.im * ρ.im) := by
      simp [add_im]
      ring
    change (a • x + b • y).im * ρ.im < 2 * ρ.im ^ 2
    rw [him]
    have hsum : a * (2 * ρ.im ^ 2) + b * (2 * ρ.im ^ 2) = 2 * ρ.im ^ 2 := by
      linear_combination 2 * ρ.im ^ 2 * hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb_one : b = 1 := by linarith
      simp [hb_one, hyim_top]
    · have hx' : a * (x.im * ρ.im) < a * (2 * ρ.im ^ 2) :=
        mul_lt_mul_of_pos_left hxim_top ha_pos
      have hy' : b * (y.im * ρ.im) ≤ b * (2 * ρ.im ^ 2) :=
        mul_le_mul_of_nonneg_left hyim_top.le hb
      linarith

/-- The Mellin identity on `2 < s.re` analytically continues, in
cross-multiplied form, to a horizontal strip containing a point with real part
three. -/
theorem mellin_mul_riemannZeta_eq_gamma_on_strip {f : ℝ → ℂ} {L : ℂ} {a : ℝ}
    {ρ : ℂ} (hfc : LocallyIntegrableOn f (Ioi 0))
    (hL : Tendsto f (𝓝[>] 0) (𝓝 L)) (ha : 0 < a)
    (htop : f =O[atTop] fun t : ℝ => exp (-a * t))
    (hρ : IsNontrivialZetaZero ρ)
    (hMellin : ∀ s : ℂ, 2 < s.re →
      mellin f s = Complex.Gamma s / riemannZeta (s - 1)) :
    EqOn (fun s : ℂ => mellin f s * riemannZeta (s - 1)) Complex.Gamma
      (zetaContinuationStrip ρ) := by
  rcases hρ with ⟨_, _, _, hρim⟩
  let D := zetaContinuationStrip ρ
  have hDopen : IsOpen D := isOpen_zetaContinuationStrip ρ
  have hDconv : Convex ℝ D := convex_zetaContinuationStrip ρ
  have hMD : DifferentiableOn ℂ (mellin f) D := by
    intro s hs
    exact (mellin_differentiableAt_of_tendsto_exp hfc hL ha htop hs.1.1).differentiableWithinAt
  have hzetaD : DifferentiableOn ℂ (fun s : ℂ => riemannZeta (s - 1)) D := by
    intro s hs
    have hs_ne_two : s ≠ 2 := by
      intro hs_two
      have hlow : 0 < s.im * ρ.im := hs.1.2
      rw [hs_two] at hlow
      simp at hlow
    have hzarg : s - 1 ≠ 1 := by
      intro h
      apply hs_ne_two
      calc
        s = (s - 1) + 1 := by ring
        _ = 1 + 1 := by rw [h]
        _ = 2 := by norm_num
    have hshift : DifferentiableAt ℂ (fun z : ℂ => z - 1) s := by fun_prop
    have hzetaAt : DifferentiableAt ℂ (riemannZeta ∘ fun z : ℂ => z - 1) s :=
      DifferentiableAt.comp s (g := riemannZeta) (differentiableAt_riemannZeta hzarg) hshift
    exact hzetaAt.differentiableWithinAt
  have hgammaD : DifferentiableOn ℂ Complex.Gamma D := by
    intro s hs
    have hsre : 0 < s.re := hs.1.1
    refine (Complex.differentiableAt_Gamma s ?_).differentiableWithinAt
    intro m hm
    have hre : s.re = -(m : ℝ) := by
      rw [hm]
      simp
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hprod : AnalyticOnNhd ℂ
      (fun s : ℂ => mellin f s * riemannZeta (s - 1)) D :=
    (hMD.mul hzetaD).analyticOnNhd hDopen
  have hgamma : AnalyticOnNhd ℂ Complex.Gamma D := hgammaD.analyticOnNhd hDopen
  let z₀ : ℂ := 3 + ρ.im * I
  have hz₀re_eq : z₀.re = 3 := by simp [z₀]
  have hz₀im_eq : z₀.im = ρ.im := by simp [z₀]
  have hz₀D : z₀ ∈ D := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change 0 < z₀.re
      rw [hz₀re_eq]
      norm_num
    · change 0 < z₀.im * ρ.im
      rw [hz₀im_eq]
      exact mul_self_pos.mpr hρim
    · change z₀.im * ρ.im < 2 * ρ.im ^ 2
      rw [hz₀im_eq]
      have hsq : 0 < ρ.im * ρ.im := mul_self_pos.mpr hρim
      nlinarith
  have hz₀re : 2 < z₀.re := by
    rw [hz₀re_eq]
    norm_num
  have hnhds : D ∩ {s : ℂ | 2 < s.re} ∈ 𝓝 z₀ :=
    (hDopen.inter (Complex.isOpen_re_gt 2)).mem_nhds ⟨hz₀D, hz₀re⟩
  have heq :
      (fun s : ℂ => mellin f s * riemannZeta (s - 1)) =ᶠ[𝓝 z₀] Complex.Gamma := by
    filter_upwards [hnhds] with s hs
    have hsre : 2 < s.re := hs.2
    have hzeta : riemannZeta (s - 1) ≠ 0 :=
      riemannZeta_ne_zero_of_one_lt_re (by
        rw [sub_re, one_re]
        linarith)
    rw [hMellin s hsre, div_mul_cancel₀ _ hzeta]
  exact hprod.eqOn_of_preconnected_of_eventuallyEq hgamma hDconv.isPreconnected
    hz₀D heq

/-- A finite Abel limit at zero is incompatible with the Mellin identity for
the A055615 series at any specified nontrivial zero of `ζ`. -/
theorem no_finite_abel_limit_of_zeta_zero {f : ℝ → ℂ} {L : ℂ} {a : ℝ} {ρ : ℂ}
    (hfc : LocallyIntegrableOn f (Ioi 0))
    (hL : Tendsto f (𝓝[>] 0) (𝓝 L)) (ha : 0 < a)
    (htop : f =O[atTop] fun t : ℝ => exp (-a * t))
    (hρ : IsNontrivialZetaZero ρ)
    (hMellin : ∀ s : ℂ, 2 < s.re →
      mellin f s = Complex.Gamma s / riemannZeta (s - 1)) :
    False := by
  rcases hρ with ⟨hρzero, hρre, hρre_top, hρim⟩
  have hcont := mellin_mul_riemannZeta_eq_gamma_on_strip hfc hL ha htop
    ⟨hρzero, hρre, hρre_top, hρim⟩ hMellin
  let s₀ : ℂ := ρ + 1
  have hs₀re_eq : s₀.re = ρ.re + 1 := by simp [s₀]
  have hs₀im_eq : s₀.im = ρ.im := by simp [s₀]
  have hs₀D : s₀ ∈ zetaContinuationStrip ρ := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change 0 < s₀.re
      rw [hs₀re_eq]
      linarith
    · change 0 < s₀.im * ρ.im
      rw [hs₀im_eq]
      exact mul_self_pos.mpr hρim
    · change s₀.im * ρ.im < 2 * ρ.im ^ 2
      rw [hs₀im_eq]
      have hsq : 0 < ρ.im * ρ.im := mul_self_pos.mpr hρim
      nlinarith
  have hidentity := hcont hs₀D
  have hgamma_ne : Complex.Gamma s₀ ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    rw [hs₀re_eq]
    linarith
  have hgamma_zero : Complex.Gamma s₀ = 0 := by
    have hzero : 0 = Complex.Gamma s₀ := by
      simpa [s₀, hρzero] using hidentity
    exact hzero.symm
  exact hgamma_ne hgamma_zero

end

end OEIS.A055615
