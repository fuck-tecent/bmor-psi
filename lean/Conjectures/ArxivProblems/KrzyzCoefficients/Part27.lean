import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Conjectures.ArxivProblems.KrzyzCoefficients.Part26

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

/- Original module Krzyz.CoeffMoment. -/
section SourceCoeffMoment

/-! Boundary cosine moment of the primary inverse. -/

open Set Filter Topology Complex Asymptotics MeasureTheory
open scoped Interval
open Krzyz.Slit (upper)
section
noncomputable section
namespace Krzyz.Phase

variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f}

private theorem weighted_limit (g : Graph a n) {X : ℂ → ℂ}
    (hX : IsPrimary a n X) (σ : ℂ) (c : ℝ) :
    IntervalIntegrable (fun t : ℝ => g.D t * exp (σ * (t : ℂ))) volume
        c (c + period n) ∧
    Tendsto (fun y : ℝ => ∫ t : ℝ in c..c + period n,
      deriv X ((t : ℂ) + (y : ℂ) * I) *
        exp (σ * ((t : ℂ) + (y : ℂ) * I))) (𝓝[>] 0)
      (𝓝 (∫ t : ℝ in c..c + period n,
        g.D t * exp (σ * (t : ℂ)))) := by
  have hc : ContinuousOn (fun z : ℂ => deriv X z * exp (σ * z)) upper := by
    apply ContinuousOn.mul
    · exact fun _ hz => (hX.1 _ hz).deriv.continuousAt.continuousWithinAt
    · exact (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  classical
  let S := (g.finite_critical c (c + period n)).toFinset
  apply Krzyz.Slit.line_limit_interval hc S c (c + period n)
  · intro t ht hn
    have hd : Tendsto (deriv X) (𝓝[upper] (t : ℂ)) (𝓝 (g.D t)) :=
      g.derivative_limit hX fun he =>
        hn ((g.finite_critical c (c + period n)).mem_toFinset.mpr ⟨ht, he⟩)
    have he : Tendsto (fun z : ℂ => exp (σ * z))
        (𝓝[upper] (t : ℂ)) (𝓝 (exp (σ * (t : ℂ)))) := by
      have hcont : Continuous (fun z : ℂ => exp (σ * z)) := by fun_prop
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact hd.mul he
  · intro t _ ht
    have hb := g.critical_bound hX
      (((g.finite_critical c (c + period n)).mem_toFinset.mp ht).2)
    have he : Tendsto (fun z : ℂ => exp (σ * z))
        (𝓝[upper] (t : ℂ)) (𝓝 (exp (σ * (t : ℂ)))) := by
      have hcont : Continuous (fun z : ℂ => exp (σ * z)) := by fun_prop
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ⟨-2/3, by norm_num, ?_⟩
    simpa only [mul_one] using hb.mul (he.isBigO_one ℝ)

private theorem boundary_minus (g : Graph a n) {X : ℂ → ℂ}
    (hX : IsPrimary a n X) (c : ℝ) :
    (∫ t : ℝ in c..c + period n,
      g.D t * exp (-(I * (t : ℂ)))) =
      (period n : ℂ) * coeff n f := by
  have ht := (weighted_limit g hX (-I) c).2
  have ht' : Tendsto (fun y : ℝ => ∫ t : ℝ in c..c + period n,
      deriv X ((t : ℂ) + (y : ℂ) * I) *
        exp (-I * ((t : ℂ) + (y : ℂ) * I))) (𝓝[>] 0)
      (𝓝 (∫ t : ℝ in c..c + period n,
        g.D t * exp (-(I * (t : ℂ))))) := by
    simpa only [neg_mul] using ht
  refine tendsto_nhds_unique_of_eventuallyEq ht' tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  simpa only [neg_mul] using horizontal_minus a g.hn hX y hy c

private theorem boundary_plus (g : Graph a n) {X : ℂ → ℂ}
    (hX : IsPrimary a n X) (c : ℝ) :
    (∫ t : ℝ in c..c + period n,
      g.D t * exp (I * (t : ℂ))) = 0 := by
  have ht := (weighted_limit g hX I c).2
  refine tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact horizontal_plus a g.hn hX y hy c

private theorem exp_sum_cos (t : ℝ) :
    exp (-(I * (t : ℂ))) + exp (I * (t : ℂ)) =
      2 * (Real.cos t : ℂ) := by
  calc
    _ = 2 * Complex.cos (t : ℂ) := by rw [Complex.cos]; ring_nf
    _ = 2 * (Real.cos t : ℂ) := by rw [Complex.ofReal_cos]

private theorem boundary_cos_complex (g : Graph a n) {X : ℂ → ℂ}
    (hX : IsPrimary a n X) (c : ℝ) :
    (∫ t : ℝ in c..c + period n,
      g.D t * (Real.cos t : ℂ)) =
      ((period n : ℂ) * coeff n f) / 2 := by
  have hiMinus := (weighted_limit g hX (-I) c).1
  have hiPlus := (weighted_limit g hX I c).1
  have hiMinus' : IntervalIntegrable
      (fun t : ℝ => g.D t * exp (-(I * (t : ℂ)))) volume
      c (c + period n) := by simpa only [neg_mul] using hiMinus
  have he :
      (∫ t : ℝ in c..c + period n,
        g.D t * exp (-(I * (t : ℂ)))) +
      (∫ t : ℝ in c..c + period n,
        g.D t * exp (I * (t : ℂ))) =
      (2 : ℂ) * (∫ t : ℝ in c..c + period n,
        g.D t * (Real.cos t : ℂ)) := by
    rw [← intervalIntegral.integral_add hiMinus' hiPlus]
    conv_lhs =>
      congr
      intro t
      rw [← mul_add, exp_sum_cos]
      ring_nf
    rw [intervalIntegral.integral_mul_const]
    ring
  rw [boundary_minus g hX c, boundary_plus g hX c, add_zero] at he
  apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
  simpa only [mul_comm (2 : ℂ) (∫ t : ℝ in c..c + period n,
    g.D t * (Real.cos t : ℂ))] using he.symm

/-- The first Fourier moment of the real boundary derivative. -/
theorem Graph.cosine_moment (g : Graph a n) {X : ℂ → ℂ}
    (hX : IsPrimary a n X) (h₀ : Normalized n f) (c : ℝ) :
    (∫ t : ℝ in c..c + period n, g.ρ t * Real.cos t) =
      -(Real.pi * n * ‖coeff n f‖) := by
  have hc : Continuous (fun t : ℝ => (Real.cos t : ℂ)) := by fun_prop
  have hi : IntervalIntegrable (fun t : ℝ => g.D t * (Real.cos t : ℂ))
      volume c (c + period n) :=
    (g.integrable_D c (c + period n)).mul_continuousOn hc.continuousOn
  have he := congrArg Complex.re (boundary_cos_complex g hX c)
  have he' : (∫ t : ℝ in c..c + period n,
      (g.D t * (Real.cos t : ℂ)).re) =
      (((period n : ℂ) * coeff n f) / 2).re := by
    have hre := intervalIntegral.intervalIntegral_re hi
    simp only [RCLike.re_eq_complex_re] at hre
    rw [hre]
    exact he
  have hp (t : ℝ) : (g.D t * (Real.cos t : ℂ)).re =
      g.ρ t * Real.cos t := by
    simp only [Graph.ρ, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  simp_rw [hp] at he'
  rw [h₀.2] at he'
  have hs : (∫ t : ℝ in c..c + period n, g.ρ t * Real.cos t) =
      -(2 * Real.pi * n * ‖coeff n f‖) / 2 := by simpa [period] using he'
  calc
    _ = -(2 * Real.pi * n * ‖coeff n f‖) / 2 := hs
    _ = -(Real.pi * n * ‖coeff n f‖) := by ring

end Krzyz.Phase
end
end

end SourceCoeffMoment

/- Original module Krzyz.Moments. -/
section SourceMoments

/-!
# The three moment identities for the selected graph

The first identity supplied here is the pairing with a single branch.
Assembly of all translates uses (3) off the countable endpoint set.
The model mean is the only integral required from the test function.
-/

open Set MeasureTheory Real
section
noncomputable section
namespace Krzyz.Phase.Graph.Reps

variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {g : Graph a n} (s : g.Reps)
    {ψ L : ℝ → ℝ}

theorem abs_test_le_one (h : Average.Test (fun x => ψ x - cos x) ψ L) (x : ℝ) :
    |ψ x - cos x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [h.nonneg x, Real.cos_le_one x], h.F_le_one x⟩

theorem continuous_average (h : Average.Test (fun x => ψ x - cos x) ψ L) (i : Fin N) :
    Continuous ((s.data ψ).H i) :=
  Average.H_continuous _ _ h.cont_F (abs_test_le_one h)

theorem continuous_K (h : Average.Test (fun x => ψ x - cos x) ψ L) (i : Fin N) :
    ContinuousOn ((s.data ψ).K i) (s.pieces i) :=
  ((h.cont_F.add h.cont).sub (s.continuous_average h i)).continuousOn

/-- Equation (5) for all the representatives at once. -/
theorem pairing (h : Average.Test (fun x => ψ x - cos x) ψ L) :
    (s.data ψ).TracePairing s.realTrace := by
  intro i
  exact (Average.fubini (h := s.realTrace i) (s.L_lt_R i)
    (g.integrable_ρ (s.L i) (s.R i)) h.cont_F (abs_test_le_one h)
    (fun _ hx => Average.primitive_mass hx) (fun _ hx => s.realTrace_of_mem i hx)
    (fun _ ht => (s.slit i).hilbert ht)).2.2

theorem moments (hnorm : Normalized n f) (h : Average.Test (fun x => ψ x - cos x) ψ L)
    (hmean : (∫ x in (0 : ℝ)..2 * π, ψ x - cos x) = 2 * π / exp 1) :
    (s.data ψ).Moments n ‖coeff n f‖ := by
  obtain ⟨X, hX⟩ := primary a g.hn
  have hcoeff := g.cosine_moment hX hnorm 0
  rw [zero_add] at hcoeff
  refine Period.moments_of_short_period (s.data ψ) (c := s.c) g.hn
    (Filter.Eventually.of_forall (fun _ => Iff.rfl)) h.cont_F h.period_F s.integrable_realTrace s.density
    (s.pairing h) (fun i => (s.continuous_average h i).continuousOn) ?_ hmean hcoeff
  intro i
  obtain ⟨C, hc⟩ := (isCompact_Icc (a := s.L i) (b := s.R i)).exists_bound_of_continuousOn
    (s.continuous_average h i).continuousOn
  exact ⟨C, fun x hx => hc x (Ioo_subset_Icc_self hx)⟩

end Krzyz.Phase.Graph.Reps
end
end

end SourceMoments

/- Original module Krzyz.Patches. -/
section SourcePatches

open Set MeasureTheory Real
section
noncomputable section
namespace Krzyz.Phase.Graph.Reps

variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {g : Graph a n}
variable (s : g.Reps)

/-- Every one-period graph has `n` positive model patches.  We put a short
right-hand interval after each of `n` consecutive model centers in the cut
period, then discard the countable critical set of the graph density. -/
theorem patches {ψ : ℝ → ℝ}
    (hψ : ∀ t, 0 < ψ t ↔ ∃ k : ℤ, t - (k : ℝ) * (2 * π) ∈ Ioo (-Profile.R) Profile.R)
    (hc : ∀ i, ContinuousOn ((s.data ψ).K i) (s.pieces i))
    (hm : ∀ i, (∀ t ∈ s.pieces i, (s.data ψ).K i t = 0) →
      ∃ k : ℤ, s.L i = -Profile.R + (k : ℝ) * (2 * π) ∧
        s.R i = Profile.R + (k : ℝ) * (2 * π))
    (hl : (s.data ψ).Comparison) : Nonempty ((s.data ψ).ModelPatches n) := by
  classical
  let T : ℝ := 2 * Real.pi
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico
    (show 0 < T by positivity) s.c 0
  rw [zsmul_eq_mul] at hk
  have hfloorLo : (k : ℝ) * T ≤ s.c := by
    dsimp [T] at hk ⊢
    simp only [mem_Ico] at hk
    linarith [hk.1]
  have hfloorHi : s.c < (k : ℝ) * T + T := by
    dsimp [T] at hk ⊢
    simp only [mem_Ico] at hk
    linarith [hk.2]
  have hT : 0 < T := by dsimp [T]; positivity
  have hRpos : 0 < Profile.R := Profile.R_pos
  have hRltT : Profile.R < T := by dsimp [T]; linarith [Profile.R_lt_pi]
  have hRltTR : Profile.R < T - Profile.R := by
    dsimp [T]
    linarith [Profile.R_lt_pi]
  let start : ℤ := if s.c = (k : ℝ) * T then k else k + 1
  let κ : Fin n → ℤ := fun j => start + (j.1 : ℤ)
  let center : Fin n → ℝ := fun j => (κ j : ℝ) * T
  let width : Fin n → ℝ := fun j => min (Profile.R / 2)
    ((s.c + period n - center j) / 2)
  let critical : Set ℝ := {x | deriv (Q a n) (g.X₀ x) = 0}
  let patch : Fin n → Set ℝ := fun j => Ioo (center j) (center j + width j) \ critical
  have hstartLower : s.c ≤ (start : ℝ) * T := by
    dsimp [start]
    split_ifs with heq
    · rw [heq]
    · push_cast
      linarith [hfloorHi]
  have hstartUpper : (start : ℝ) * T < s.c + T := by
    dsimp [start]
    split_ifs with heq
    · rw [heq]
      linarith [hT]
    · push_cast
      have hlt : (k : ℝ) * T < s.c := lt_of_le_of_ne hfloorLo (Ne.symm heq)
      nlinarith [hT]
  have hcritical : critical.Countable := g.countable_critical
  have hcriticalZero : volume critical = 0 := hcritical.measure_zero volume
  have hcenterEq' (j : Fin n) : center j = (start : ℝ) * T + (j.1 : ℝ) * T := by
    dsimp [center, κ]
    push_cast
    ring
  have hcenterLower (j : Fin n) : s.c ≤ center j := by
    rw [hcenterEq']
    have hj : 0 ≤ (j.1 : ℝ) := Nat.cast_nonneg _
    nlinarith [hstartLower, hT]
  have hcenterUpper (j : Fin n) : center j < s.c + period n := by
    rw [hcenterEq']
    have hj : (j.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
    have hmul := mul_le_mul_of_nonneg_right hj hT.le
    change (start : ℝ) * T + (j.1 : ℝ) * T < s.c + 2 * Real.pi * (n : ℝ)
    dsimp [T] at hstartUpper hmul ⊢
    nlinarith
  have hwidthPos (j : Fin n) : 0 < width j := by
    dsimp [width]
    apply lt_min
    · positivity
    · exact div_pos (sub_pos.mpr (hcenterUpper j)) (by norm_num)
  have hwidthR (j : Fin n) : width j < Profile.R := by
    dsimp [width]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hRpos])
  have hwidthRoom (j : Fin n) : width j < s.c + period n - center j := by
    dsimp [width]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hcenterUpper j])
  have hwidthTR (j : Fin n) : width j < T - Profile.R :=
    (hwidthR j).trans hRltTR
  have hκ_injective : Function.Injective κ := by
    intro j₁ j₂ he
    apply Fin.ext
    dsimp [κ] at he
    omega
  have hmodelCenter (i : Fin N) (m : ℤ)
      (hL : s.L i = -Profile.R + (m : ℝ) * T)
      (hR : s.R i = Profile.R + (m : ℝ) * T)
      (j : Fin n) {x : ℝ} (hxPiece : x ∈ s.pieces i) (hxPatch : x ∈ patch j) :
      κ j = m := by
    have hp := (show x ∈ Ioo (center j) (center j + width j) ∧ x ∉ critical by
      simpa [patch] using hxPatch).1
    have hxPiece' : x ∈ Ioo (-Profile.R + (m : ℝ) * T)
        (Profile.R + (m : ℝ) * T) := by
      change x ∈ Ioo (s.L i) (s.R i) at hxPiece
      simpa [hL, hR, add_comm, add_left_comm, add_assoc] using hxPiece
    have hwidthTR' := hwidthTR j
    have hRltT' := hRltT
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hInt : κ j + 1 ≤ m := by omega
      have hReal : (κ j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hInt
      have hdist : center j + T ≤ (m : ℝ) * T := by
        calc
          center j + T = ((κ j : ℝ) + 1) * T := by dsimp [center]; ring
          _ ≤ (m : ℝ) * T := mul_le_mul_of_nonneg_right hReal hT.le
      have hupper : center j + width j < (m : ℝ) * T - Profile.R := by
        calc
          center j + width j < center j + (T - Profile.R) := by linarith
          _ = center j + T - Profile.R := by ring
          _ ≤ (m : ℝ) * T - Profile.R := by linarith
      linarith [hp.2, hxPiece'.1]
    · have hInt : m + 1 ≤ κ j := by omega
      have hReal : (m : ℝ) + 1 ≤ (κ j : ℝ) := by exact_mod_cast hInt
      have hlower : (m : ℝ) * T + Profile.R < center j := by
        calc
          (m : ℝ) * T + Profile.R < ((m : ℝ) + 1) * T := by nlinarith [hRltT]
          _ ≤ (κ j : ℝ) * T := mul_le_mul_of_nonneg_right hReal hT.le
          _ = center j := by dsimp [center]
      linarith [hp.1, hxPiece'.2]
  refine ⟨{
    patch := patch
    positive := ?_
    inside := ?_
    weight := ?_
    continuous := hc
    strict := ?_
  }⟩
  · intro j
    change 0 < volume (Ioo (center j) (center j + width j) \ critical)
    rw [measure_sdiff_null hcriticalZero]
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith [hwidthPos j])
  · intro j x hx
    change x ∈ Ioc s.c (s.c + period n)
    have hxi : x ∈ Ioo (center j) (center j + width j) :=
      (show x ∈ Ioo (center j) (center j + width j) ∧ x ∉ critical by
        simpa [patch] using hx).1
    exact ⟨(hcenterLower j).trans_lt hxi.1,
      le_of_lt (lt_trans hxi.2 (by linarith [hwidthRoom j]))⟩
  · intro j x hx
    change 0 < g.ρ x * ψ x
    have hx' : x ∈ Ioo (center j) (center j + width j) ∧ x ∉ critical := by
      simpa [patch] using hx
    have hψx : 0 < ψ x := (hψ x).2 ⟨κ j, by
      change x - center j ∈ Ioo (-Profile.R) Profile.R
      constructor
      · have hleft : 0 < x - center j := sub_pos.mpr hx'.1.1
        linarith [hRpos]
      · have hright : x - center j < width j := by linarith [hx'.1.2]
        exact hright.trans (hwidthR j)
      ⟩
    have hderiv : deriv (Q a n) (g.X₀ x) ≠ 0 := by
      intro hzero
      exact hx'.2 hzero
    exact mul_pos (g.ρ_pos hderiv) hψx
  · intro i j k hjk hij hik
    by_contra hno
    have hzero : ∀ t ∈ s.pieces i, (s.data ψ).K i t = 0 := by
      intro t ht
      have hnonneg := hl.lower i t ht
      by_contra hne
      exact hno ⟨t, ht, (hnonneg.lt_of_ne (Ne.symm hne))⟩
    obtain ⟨m, hL, hR⟩ := hm i hzero
    rcases hij with ⟨x, hxPiece, hxPatch⟩
    rcases hik with ⟨y, hyPiece, hyPatch⟩
    have hjm := hmodelCenter i m (by simpa [T] using hL) (by simpa [T] using hR)
      j hxPiece hxPatch
    have hkm := hmodelCenter i m (by simpa [T] using hL) (by simpa [T] using hR)
      k hyPiece hyPatch
    exact hjk (hκ_injective (hjm.trans hkm.symm))

end Krzyz.Phase.Graph.Reps
end
end

end SourcePatches

/- Original module Krzyz.Height. -/
section SourceHeight

section
noncomputable section

namespace Krzyz.Height

/-- The scalar summand in the inverse-phase boundary calculation. -/
def kernel (b a : ℝ) : ℝ := Real.sinh b / (b * (Real.cosh b - a))

lemma denominator_pos {b a : ℝ} (hb : 0 < b) (ha : a ≤ 1) :
    0 < b * (Real.cosh b - a) := by
  apply mul_pos hb
  have hcosh : 1 < Real.cosh b := (Real.one_lt_cosh).2 hb.ne'
  linarith

lemma kernel_hasDerivAt (a b : ℝ) (hb : 0 < b) (ha : a ≤ 1) :
    HasDerivAt (fun x : ℝ => kernel x a)
      (((Real.cosh b) * (b * (Real.cosh b - a)) -
        (Real.sinh b) * (Real.cosh b - a + b * Real.sinh b)) /
        (b * (Real.cosh b - a)) ^ 2) b := by
  have hnum := Real.hasDerivAt_sinh b
  have hden : HasDerivAt (fun x : ℝ => x * (Real.cosh x - a))
      (Real.cosh b - a + b * Real.sinh b) b := by
    convert (hasDerivAt_id b).mul ((Real.hasDerivAt_cosh b).sub_const a) using 1
    · funext x
      simp [id_eq]
    · simp [id_eq]
  have hden0 : b * (Real.cosh b - a) ≠ 0 := (denominator_pos hb ha).ne'
  have h := hnum.div hden hden0
  convert h using 1
  · funext x
    rfl

/-- The quotient-rule numerator, in the form used by the manuscript. -/
lemma kernel_deriv_formula (a b : ℝ) (hb : 0 < b) (ha : a ≤ 1) :
    deriv (fun x : ℝ => kernel x a) b =
      (b * (1 - a * Real.cosh b) - Real.sinh b * (Real.cosh b - a)) /
        (b * (Real.cosh b - a)) ^ 2 := by
  rw [(kernel_hasDerivAt a b hb ha).deriv]
  congr 1
  nlinarith [Real.cosh_sq_sub_sinh_sq b]

/-- The real kernel has strictly negative derivative on its natural domain. -/
lemma kernel_deriv_neg {a b : ℝ} (hb : 0 < b) (ha₀ : -1 ≤ a) (ha₁ : a ≤ 1) :
    deriv (fun x : ℝ => kernel x a) b < 0 := by
  rw [kernel_deriv_formula a b hb ha₁]
  have hcosh : 1 < Real.cosh b := (Real.one_lt_cosh).2 hb.ne'
  have hsinh : b < Real.sinh b := (Real.self_lt_sinh_iff).2 hb
  have hden : 0 < b * (Real.cosh b - a) := denominator_pos hb ha₁
  have hca : 0 < Real.cosh b - a := by linarith
  have hbase : 1 - a * Real.cosh b ≤ Real.cosh b - a := by
    have h1 : 0 ≤ 1 + a := by linarith
    have h2 : 0 ≤ Real.cosh b - 1 := by linarith
    have hmul := mul_nonneg h1 h2
    nlinarith
  have hnum : b * (1 - a * Real.cosh b) - Real.sinh b * (Real.cosh b - a) < 0 := by
    have hfirst : b * (1 - a * Real.cosh b) ≤ b * (Real.cosh b - a) :=
      mul_le_mul_of_nonneg_left hbase (le_of_lt hb)
    have hsecond : b * (Real.cosh b - a) < Real.sinh b * (Real.cosh b - a) :=
      mul_lt_mul_of_pos_right hsinh hca
    linarith
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hden)

/-- Thus each scalar summand is strictly decreasing in `b>0`. -/
lemma kernel_strictAntiOn (a : ℝ) (ha₀ : -1 ≤ a) (ha₁ : a ≤ 1) :
    StrictAntiOn (fun b : ℝ => kernel b a) (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
  · intro b hb
    exact (kernel_hasDerivAt a b hb (by linarith)).continuousAt.continuousWithinAt
  · intro b hb
    have hb' : 0 < b := by simpa [Set.mem_Ioi] using hb
    exact kernel_deriv_neg hb' ha₀ ha₁

/-- The phase summand after the manuscript's scaling `b = y/n`. -/
def scaledKernel (n y a : ℝ) : ℝ := kernel (y / n) a / n

lemma scaledKernel_eq {n y a : ℝ} (hn : 0 < n) :
    scaledKernel n y a = Real.sinh (y / n) / (y * (Real.cosh (y / n) - a)) := by
  unfold scaledKernel kernel
  rw [div_div, div_mul_eq_mul_div, div_mul_cancel₀ _ hn.ne']

/-- A finite positive combination of the scaled phase terms.
In §2, each c i is cos ((x - uᵢ) / n) at the given x. -/
def weightedRatio {ι : Type*} (s : Finset ι) (weight c : ι → ℝ)
    (n y : ℝ) : ℝ := ∑ i ∈ s, weight i * scaledKernel n y (c i)

variable {ι : Type*} {s : Finset ι} {weight c : ι → ℝ} {n y : ℝ}

lemma weightedRatio_hasDerivAt (hn : 0 < n) (hy : 0 < y) (ha : ∀ i ∈ s, c i ≤ 1) :
    HasDerivAt (fun z : ℝ => weightedRatio s weight c n z)
      (∑ i ∈ s, weight i *
        ((deriv (fun b => kernel b (c i)) (y / n) * (1 / n)) / n)) y := by
  unfold weightedRatio
  apply HasDerivAt.fun_sum
  intro i hi
  have hd := (kernel_hasDerivAt (c i) (y / n) (div_pos hy hn) (ha i hi)).differentiableAt
  have hlin : HasDerivAt (fun z : ℝ => z / n) (1 / n) y :=
    (hasDerivAt_id' y).div_const n
  exact ((hd.hasDerivAt.comp y hlin).div_const n).const_mul (weight i)

lemma weightedRatio_deriv_neg (hs : s.Nonempty) (hn : 0 < n) (hy : 0 < y)
    (hw : ∀ i ∈ s, 0 < weight i)
    (ha₀ : ∀ i ∈ s, -1 ≤ c i) (ha₁ : ∀ i ∈ s, c i ≤ 1) :
    deriv (fun z => weightedRatio s weight c n z) y < 0 := by
  rw [(weightedRatio_hasDerivAt hn hy ha₁).deriv]
  apply Finset.sum_neg _ hs
  intro i hi
  have hk := kernel_deriv_neg (div_pos hy hn) (ha₀ i hi) (ha₁ i hi)
  exact mul_neg_of_pos_of_neg (hw i hi) (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos hk (one_div_pos.mpr hn)) hn)

/-- At a positive solution Im Y(x+iy) = y, the vertical derivative of
y − Im Y(x+iy) is strictly positive. -/
theorem crossing_transverse_slope_pos (hs : s.Nonempty) (hn : 0 < n) (hy : 0 < y)
    (hw : ∀ i ∈ s, 0 < weight i)
    (ha₀ : ∀ i ∈ s, -1 ≤ c i) (ha₁ : ∀ i ∈ s, c i ≤ 1)
    (hc : weightedRatio s weight c n y = 1) :
    0 < deriv (fun z => z - z * weightedRatio s weight c n z) y := by
  have hr := (weightedRatio_hasDerivAt (weight := weight) hn hy ha₁).differentiableAt
  have hd := (hasDerivAt_id' y).fun_sub ((hasDerivAt_id' y).fun_mul hr.hasDerivAt)
  rw [hd.deriv, hc]
  linarith [mul_neg_of_pos_of_neg hy (weightedRatio_deriv_neg hs hn hy hw ha₀ ha₁)]

end Krzyz.Height
end
end

end SourceHeight

/- Original module Krzyz.Vertical. -/
section SourceVertical

open Filter Topology Complex
open scoped ComplexConjugate
section
noncomputable section

namespace Krzyz.Phase

private lemma cayley_re_vertical (w : ℂ) :
    ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, div_re]
  simp only [one_re, one_im, sub_re, add_re, sub_im, add_im, normSq_apply]
  ring

lemma lift_vertical (n : ℕ) (x y : ℝ) :
    lift n ((x : ℂ) + (y : ℂ) * I) =
      lift n (x : ℂ) * (Real.exp (-y / n) : ℂ) := by
  have harg : I * ((x : ℂ) + (y : ℂ) * I) / (n : ℂ) =
      I * (x : ℂ) / (n : ℂ) + ((-y / n : ℝ) : ℂ) := by
    push_cast
    rw [mul_add, add_div]
    have hiy : I * ((y : ℂ) * I) = -(y : ℂ) := by
      calc
        I * ((y : ℂ) * I) = I * (I * (y : ℂ)) := by rw [mul_comm (y : ℂ) I]
        _ = (I * I) * (y : ℂ) := by rw [← mul_assoc]
        _ = -(y : ℂ) := by rw [I_mul_I]; simp
    rw [hiy]
  simp only [lift, harg, Complex.exp_add, Complex.ofReal_exp]

private lemma normSq_one_sub_eq {r : ℂ} (hr : Complex.normSq r = 1) (b : ℝ) :
    Complex.normSq (1 - (Real.exp (-b) : ℂ) * r) =
      2 * Real.exp (-b) * (Real.cosh b - r.re) := by
  rw [Complex.normSq_sub]
  rw [Complex.normSq_one, Complex.normSq_mul, Complex.normSq_ofReal, hr]
  simp only [one_mul]
  have hc : (conj ((Real.exp (-b) : ℂ) * r)).re = Real.exp (-b) * r.re := by
    rw [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    simp
  rw [hc]
  rw [Real.cosh_eq, Real.exp_neg]
  field_simp

private lemma sinh_factor_vertical (b : ℝ) :
    Real.sinh b * (2 * Real.exp (-b)) = 1 - Real.exp (-b) ^ 2 := by
  rw [Real.sinh_eq, Real.exp_neg]
  field_simp

lemma term_vertical_ratio {v r : ℂ} {n : ℕ} {x y : ℝ}
    (hr : ‖r‖ = 1)
    (hrx : r = v * lift n (x : ℂ)) (hy : 0 < y) (hn : 1 ≤ n) :
    (term n v ((x : ℂ) + (y : ℂ) * I)).re / y =
      Krzyz.Height.scaledKernel n y r.re := by
  let b : ℝ := y / n
  have hnpos : 0 < n := by omega
  have hb : 0 < b := div_pos hy (by positivity)
  have hw : v * lift n ((x : ℂ) + (y : ℂ) * I) =
      (Real.exp (-b) : ℂ) * r := by
    rw [lift_vertical]
    calc
      v * (lift n (x : ℂ) * (Real.exp (-y / n) : ℂ)) =
          (v * lift n (x : ℂ)) * (Real.exp (-y / n) : ℂ) := by rw [mul_assoc]
      _ = r * (Real.exp (-y / n) : ℂ) := by rw [hrx]
      _ = (Real.exp (-b) : ℂ) * r := by
        have harg : -y / (n : ℝ) = -(y / n) := by ring
        rw [harg]
        exact mul_comm _ _
  have hnormw : ‖v * lift n ((x : ℂ) + (y : ℂ) * I)‖ = Real.exp (-b) := by
    rw [hw, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hr]
    ring
  have hnormwSq : ‖v * lift n ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 = Real.exp (-b) ^ 2 := by
    rw [hnormw]
  have hden : ‖1 - v * lift n ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 =
      2 * Real.exp (-b) * (Real.cosh b - r.re) := by
    have hrs : Complex.normSq r = 1 := by rw [Complex.normSq_eq_norm_sq, hr]; norm_num
    rw [← Complex.normSq_eq_norm_sq, hw, normSq_one_sub_eq hrs b]
  have hnum : 1 - ‖v * lift n ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 =
      2 * Real.exp (-b) * Real.sinh b := by
    rw [hnormwSq]
    calc
      1 - Real.exp (-b) ^ 2 = Real.sinh b * (2 * Real.exp (-b)) := (sinh_factor_vertical b).symm
      _ = 2 * Real.exp (-b) * Real.sinh b := by ring
  have hposden : 0 < Real.cosh b - r.re := by
    have hrre : r.re ≤ 1 := by
      have := Complex.re_le_norm r
      simpa [hr] using this
    have hc : 1 < Real.cosh b := (Real.one_lt_cosh).2 hb.ne'
    linarith
  rw [term, Krzyz.herglotz, cayley_re_vertical, hnum, hden]
  have he : Real.exp (-b) ≠ 0 := (Real.exp_pos _).ne'
  have hy0 : y ≠ 0 := hy.ne'
  rw [Krzyz.Height.scaledKernel_eq (by positivity)]
  simp only [b]
  field_simp [he, hy0, hposden.ne']

/-! The atomic sum and its strict vertical monotonicity. -/

/-- The vertical quotient of the phase is exactly the finite sum of the
hyperbolic kernels from `Krzyz.Height`. -/
theorem vertical_ratio_eq_weighted {n N : ℕ} {f : ℂ → ℂ} (hn : 1 ≤ n)
    (a : Atoms N f) (x y : ℝ) (hy : 0 < y) :
    (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y =
      Krzyz.Height.weightedRatio Finset.univ a.mass
        (fun j => (a.node j * lift n (x : ℂ)).re) (n : ℝ) y := by
  rw [Y, I_mul_im, re_sum, Finset.sum_div]
  unfold Krzyz.Height.weightedRatio
  apply Finset.sum_congr rfl
  intro j hj
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  let r : ℂ := a.node j * lift n (x : ℂ)
  have hr : ‖r‖ = 1 := by
    dsimp [r]
    rw [norm_mul, a.unit, lift_norm]
    simp
  have h := term_vertical_ratio hr rfl hy hn
  calc
    a.mass j * (term n (a.node j) ((x : ℂ) + (y : ℂ) * I)).re / y =
        a.mass j * ((term n (a.node j) ((x : ℂ) + (y : ℂ) * I)).re / y) := by rw [mul_div_assoc]
    _ = a.mass j * Krzyz.Height.scaledKernel (n : ℝ) y r.re := by rw [h]
    _ = a.mass j * Krzyz.Height.scaledKernel (n : ℝ) y
          (a.node j * lift n (x : ℂ)).re := by rfl

/-- The actual atomic vertical ratio is strictly decreasing at positive heights. -/
theorem vertical_ratio_strictAntiOn {n N : ℕ} {f : ℂ → ℂ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) :
    StrictAntiOn (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) (Set.Ioi 0) := by
  let c : Fin N → ℝ := fun j => (a.node j * lift n (x : ℂ)).re
  have hnonempty : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hs : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
  have hmass : ∀ j ∈ (Finset.univ : Finset (Fin N)), 0 < a.mass j := fun j _ => a.positive j
  have hc : ∀ j ∈ (Finset.univ : Finset (Fin N)), -1 ≤ c j ∧ c j ≤ 1 := by
    intro j hj
    have hr : ‖a.node j * lift n (x : ℂ)‖ = 1 := by
      rw [norm_mul, a.unit, lift_norm]
      simp
    have habs := Complex.abs_re_le_norm (a.node j * lift n (x : ℂ))
    rw [hr] at habs
    exact abs_le.mp habs
  have hStrict : StrictAntiOn
      (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass c (n : ℝ) y)
      (Set.Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
    · intro y hy
      have hder := Krzyz.Height.weightedRatio_hasDerivAt
        (s := Finset.univ) (weight := a.mass) (c := c) (n := (n : ℝ))
        (y := y) (by positivity) hy (fun j hj => (hc j hj).2)
      exact hder.continuousAt.continuousWithinAt
    · intro y hy
      have hy' : 0 < y := by simpa [Set.mem_Ioi] using hy
      exact Krzyz.Height.weightedRatio_deriv_neg
        (s := Finset.univ) (weight := a.mass) (c := c) (n := (n : ℝ))
        (y := y) hs (by positivity) hy' hmass (fun j hj => (hc j hj).1) (fun j hj => (hc j hj).2)
  intro y hy z hz hyz
  change (Y a n ((x : ℂ) + (z : ℂ) * I)).im / z <
    (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y
  rw [vertical_ratio_eq_weighted hn a x z (by simpa [Set.mem_Ioi] using hz),
    vertical_ratio_eq_weighted hn a x y (by simpa [Set.mem_Ioi] using hy)]
  exact hStrict hy hz hyz

private lemma cosh_div_tendsto_atTop {n : ℝ} (hn : 0 < n) :
    Tendsto (fun y : ℝ => Real.cosh (y / n)) atTop atTop := by
  apply tendsto_atTop_mono' atTop
    (Filter.Eventually.of_forall fun y => ?_)
    ((Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const hn)).atTop_div_const (by norm_num : (0 : ℝ) < 2))
  change Real.exp (y / n) / 2 ≤ Real.cosh (y / n)
  rw [Real.cosh_eq]
  have he : 0 < Real.exp (-(y / n)) := Real.exp_pos _
  linarith

private lemma scaledKernel_tendsto_zero {n c : ℝ} (hn : 0 < n) (hc : c ≤ 1) :
    Tendsto (fun y : ℝ => Krzyz.Height.scaledKernel n y c) atTop (𝓝 0) := by
  have hcosh := cosh_div_tendsto_atTop hn
  have hbound : ∀ᶠ y : ℝ in atTop,
      0 ≤ Krzyz.Height.scaledKernel n y c ∧
        Krzyz.Height.scaledKernel n y c ≤ 2 / y := by
    filter_upwards [hcosh.eventually_ge_atTop 2, Filter.eventually_gt_atTop 0] with y hy2 hy0
    have hb : 0 < y / n := div_pos hy0 hn
    have hcosh2 : 2 ≤ Real.cosh (y / n) := hy2
    have hsinh0 : 0 ≤ Real.sinh (y / n) := Real.sinh_nonneg_iff.mpr hb.le
    have hsinh : Real.sinh (y / n) ≤ Real.cosh (y / n) := by
      rw [Real.sinh_eq, Real.cosh_eq]
      nlinarith [Real.exp_pos (y / n), Real.exp_pos (-(y / n))]
    have hden : 0 < y * (Real.cosh (y / n) - c) :=
      mul_pos hy0 (by linarith [Real.one_lt_cosh.mpr hb.ne'])
    rw [Krzyz.Height.scaledKernel_eq hn]
    constructor
    · exact div_nonneg hsinh0 hden.le
    · apply (div_le_div_iff₀ hden hy0).2
      have hfactor : Real.cosh (y / n) ≤ 2 * (Real.cosh (y / n) - c) := by linarith
      calc
        Real.sinh (y / n) * y ≤ Real.cosh (y / n) * y := by nlinarith
        _ ≤ 2 * (Real.cosh (y / n) - c) * y := by gcongr
        _ = 2 * (y * (Real.cosh (y / n) - c)) := by ring
  have hinv : Tendsto (fun y : ℝ => 2 / y) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul (2 : ℝ))
  apply squeeze_zero'
  · exact hbound.mono fun _ h => h.1
  · exact hbound.mono fun _ h => h.2
  · exact hinv

private lemma sinh_div_scaled_tendsto_one {n : ℝ} (hn : 0 < n) :
    Tendsto (fun y : ℝ => Real.sinh (y / n) / (y / n))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hleft : (𝓝[>] (0 : ℝ)) ≤ 𝓝 (0 : ℝ) := nhdsWithin_le_nhds
  have ht : Tendsto (fun y : ℝ => y / n) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [id_eq] using (tendsto_id.div_const n).mono_left hleft
  have heq := Real.isEquivalent_sinh.comp_tendsto ht
  have hne : ∀ᶠ y in 𝓝[>] (0 : ℝ), y / n ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (div_pos (Set.mem_Ioi.mp hy) hn).ne'
  have hratio := (Asymptotics.isEquivalent_iff_tendsto_one
    (u := Real.sinh ∘ fun y : ℝ => y / n) (v := id ∘ fun y => y / n) hne).mp heq
  convert hratio using 1
  funext y
  rfl

/-- At a regular angular parameter, the scalar vertical kernel has its
boundary value `1 / (n * (1-c))`. -/
theorem scaledKernel_tendsto_nhdsGT_zero {n c : ℝ} (hn : 0 < n) (hc : c < 1) :
    Tendsto (fun y : ℝ => Krzyz.Height.scaledKernel n y c)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / (n * (1 - c)))) := by
  have ht : Tendsto (fun y : ℝ => y / n) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [id_eq] using (tendsto_id.div_const n).mono_left
      (nhdsWithin_le_nhds : (𝓝[>] (0 : ℝ)) ≤ 𝓝 (0 : ℝ))
  have hcosh : Tendsto (fun y : ℝ => Real.cosh (y / n)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [Function.comp_def, Real.cosh_zero] using
      (Real.continuous_cosh.continuousAt.tendsto.comp ht)
  have hden : Tendsto (fun y : ℝ => n * (Real.cosh (y / n) - c))
      (𝓝[>] (0 : ℝ)) (𝓝 (n * (1 - c))) := by
    simpa using tendsto_const_nhds.mul (hcosh.sub tendsto_const_nhds)
  have hquot := (sinh_div_scaled_tendsto_one hn).div hden
      (mul_ne_zero hn.ne' (sub_ne_zero.mpr (Ne.symm hc.ne)))
  have hEq : (fun y : ℝ => Krzyz.Height.scaledKernel n y c) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun y => (Real.sinh (y / n) / (y / n)) / (n * (Real.cosh (y / n) - c))) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hypos : 0 < y := Set.mem_Ioi.mp hy
    have hcd : Real.cosh (y / n) - c ≠ 0 := by
      have : 1 < Real.cosh (y / n) := (Real.one_lt_cosh).2 (div_pos hypos hn).ne'
      linarith
    rw [Krzyz.Height.scaledKernel_eq hn]
    field_simp [ne_of_gt hypos, hn.ne', hcd]
  exact hquot.congr' hEq.symm

/-- At the angular pole the scalar kernel diverges at the boundary. -/
theorem scaledKernel_tendsto_atTop_nhdsGT_zero {n : ℝ} (hn : 0 < n) :
    Tendsto (fun y : ℝ => Krzyz.Height.scaledKernel n y 1)
      (𝓝[>] (0 : ℝ)) atTop := by
  apply tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) ?_ tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hypos : 0 < y := Set.mem_Ioi.mp hy
  have hb : 0 < y / n := div_pos hypos hn
  have hexp : Real.exp (-(y / n)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb.le)
  have hfactor : Real.cosh (y / n) - 1 ≤ Real.sinh (y / n) := by
    rw [Real.cosh_eq, Real.sinh_eq]
    linarith
  have hden : 0 < y * (Real.cosh (y / n) - 1) :=
    mul_pos hypos (by linarith [Real.one_lt_cosh.mpr hb.ne'])
  rw [Krzyz.Height.scaledKernel_eq hn]
  rw [← one_div]
  apply (div_le_div_iff₀ hypos hden).2
  nlinarith

theorem vertical_ratio_tendsto_zero_atTop {n N : ℕ} {f : ℂ → ℂ} (hn : 1 ≤ n)
    (a : Atoms N f) (x : ℝ) :
    Tendsto (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y)
      atTop (𝓝 0) := by
  have hwt : Tendsto (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass
      (fun j => (a.node j * lift n (x : ℂ)).re) (n : ℝ) y) atTop (𝓝 0) := by
    unfold Krzyz.Height.weightedRatio
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun j hj => by
      have hc : (a.node j * lift n (x : ℂ)).re ≤ 1 := by
        have hnorm : ‖a.node j * lift n (x : ℂ)‖ = 1 := by
          rw [norm_mul, a.unit, lift_norm]
          simp
        exact (abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hnorm)).2
      simpa using (scaledKernel_tendsto_zero (n := (n : ℝ))
        (c := (a.node j * lift n (x : ℂ)).re) (by positivity) hc).const_mul (a.mass j)
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Finset.sum_const_zero] using hsum
  have heq : (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass
      (fun j => (a.node j * lift n (x : ℂ)).re) (n : ℝ) y) =ᶠ[atTop]
      (fun y => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with y hy
    exact (vertical_ratio_eq_weighted hn a x y hy).symm
  exact hwt.congr' heq

/-- At a regular boundary parameter, the vertical quotient tends to the sum of
the atomic boundary slopes. -/
theorem vertical_ratio_tendsto_boundary {n N : ℕ} {f : ℂ → ℂ} (hn : 1 ≤ n)
    (a : Atoms N f) (x : ℝ)
    (hreg : ∀ j : Fin N, (a.node j * lift n (x : ℂ)).re < 1) :
    Tendsto (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ j : Fin N, a.mass j *
        (1 / ((n : ℝ) * (1 - (a.node j * lift n (x : ℂ)).re))))) := by
  let c : Fin N → ℝ := fun j => (a.node j * lift n (x : ℂ)).re
  have hwt : Tendsto (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass c
      (n : ℝ) y) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ j : Fin N, a.mass j * (1 / ((n : ℝ) * (1 - c j))))) := by
    unfold Krzyz.Height.weightedRatio
    simpa using (tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun j hj => by
      simpa [c] using (scaledKernel_tendsto_nhdsGT_zero (n := (n : ℝ))
        (c := c j) (by positivity) (hreg j)).const_mul (a.mass j))
  have heq : (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass c
      (n : ℝ) y) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun y => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (vertical_ratio_eq_weighted hn a x y (Set.mem_Ioi.mp hy)).symm
  have h := hwt.congr' heq
  convert h using 1

end Krzyz.Phase
end
end

end SourceVertical
