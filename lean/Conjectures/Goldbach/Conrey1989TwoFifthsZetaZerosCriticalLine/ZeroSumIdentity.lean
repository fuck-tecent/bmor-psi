import Mathlib
import Main
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.Conrey1989TwoFifthsZetaZerosCriticalLine.SmoothFourier
import Conjectures.Goldbach.Conrey1989TwoFifthsZetaZerosCriticalLine.PrimeMoment

/-!
# Smoothed explicit formula identity for Conrey (1989)

Applies `GoldbachR581.mangoldtSum_eq_full_zero_sums_of_cubic` at `N = 1, χ = 1`
to `Gp L₀ u * e^{-u/2} cos(t u)` and `Gp L₀ u * e^{-u/2} sin(t u)`, yielding the
exact real identity relating `∑' z, m_ζ z * hatG L₀ (z.im - t)` to the local zero
sum `A(L₀, t)`, the pole term, the trivial-zero sum, and `2 * (primePoly L₀ t).re`.
-/

noncomputable section

open Complex MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Conrey1989

def zetaMult (z : ℂ) : ℝ :=
  if z.re ∈ Ioo (0 : ℝ) 1 then (analyticOrderNatAt riemannZeta z : ℝ) else 0

lemma zetaMult_nonneg (z : ℂ) : 0 ≤ zetaMult z := by
  unfold zetaMult
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

lemma prim_modOne : (1 : DirichletCharacter ℂ 1).IsPrimitive :=
  DirichletCharacter.conductor_one (R := ℂ)

lemma dirichletOrder_modOne_eq {z : ℂ} (hz : z ≠ 1) :
    GoldbachR581.dirichletOrder (1 : DirichletCharacter ℂ 1) z =
      (analyticOrderNatAt riemannZeta z : ℤ) := by
  have h1 := GoldbachR581.dirichletOrder_spec (1 : DirichletCharacter ℂ 1) z
  rw [DirichletCharacter.LFunction_modOne_eq] at h1
  have ha : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z hz
  rw [ha.meromorphicOrderAt_eq] at h1
  unfold analyticOrderNatAt
  cases h : analyticOrderAt riemannZeta z using ENat.recTopCoe with
  | top => simp [h] at h1
  | coe n =>
    simp only [h, ENat.map_natCast, ENat.toNat_natCast] at h1 ⊢
    exact_mod_cast h1

lemma zeta_re_eq_half_of_mem_strip {z : ℂ} (hz : z.re ∈ Ioo (0 : ℝ) 1) (h0 : riemannZeta z = 0) :
    z.re = 1 / 2 := by
  have hL : (1 : DirichletCharacter ℂ 1).LFunction z = 0 := by
    rw [DirichletCharacter.LFunction_modOne_eq]; exact h0
  exact LFunction_eq_zero_re 1 1 z hz.1 hz.2 hL

lemma analyticOrderNatAt_zeta_eq_zero_of_ne_zero {z : ℂ} (hz : z ≠ 1) (hne : riemannZeta z ≠ 0) :
    analyticOrderNatAt riemannZeta z = 0 := by
  unfold analyticOrderNatAt
  have ha : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z hz
  rw [ha.analyticOrderAt_eq_zero.mpr hne]
  rfl

def hCos (L₀ t u : ℝ) : ℝ := Gp L₀ u * (Real.exp (-u / 2) * Real.cos (t * u))

def hSin (L₀ t u : ℝ) : ℝ := Gp L₀ u * (Real.exp (-u / 2) * Real.sin (t * u))

lemma continuous_hCos {L₀ : ℝ} (hL : 4 ≤ L₀) (t : ℝ) : Continuous (hCos L₀ t) := by
  have hcG : Continuous (Gp L₀) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_Gp_piecewise hL u).1.continuousAt
  exact hcG.mul ((by fun_prop : Continuous (fun u : ℝ => Real.exp (-u / 2))).mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)))

lemma continuous_hSin {L₀ : ℝ} (hL : 4 ≤ L₀) (t : ℝ) : Continuous (hSin L₀ t) := by
  have hcG : Continuous (Gp L₀) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_Gp_piecewise hL u).1.continuousAt
  exact hcG.mul ((by fun_prop : Continuous (fun u : ℝ => Real.exp (-u / 2))).mul
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)))

lemma tsupport_hCos_subset {L₀ : ℝ} (hL : 4 ≤ L₀) (t : ℝ) :
    tsupport (hCos L₀ t) ⊆ Icc (1 / 4 : ℝ) L₀ := by
  have hLpos : 0 < L₀ := by linarith
  refine closure_minimal (fun u hu => ?_) isClosed_Icc
  by_contra hnot
  rw [mem_Icc, not_and_or, not_le, not_le] at hnot
  have h0 : Gp L₀ u = 0 := by
    rcases hnot with h1 | h2
    · exact Gp_eq_zero_of_le h1.le
    · exact Gp_eq_zero_of_ge hLpos.le h2.le
  exact hu (by simp [hCos, h0])

lemma tsupport_hSin_subset {L₀ : ℝ} (hL : 4 ≤ L₀) (t : ℝ) :
    tsupport (hSin L₀ t) ⊆ Icc (1 / 4 : ℝ) L₀ := by
  have hLpos : 0 < L₀ := by linarith
  refine closure_minimal (fun u hu => ?_) isClosed_Icc
  by_contra hnot
  rw [mem_Icc, not_and_or, not_le, not_le] at hnot
  have h0 : Gp L₀ u = 0 := by
    rcases hnot with h1 | h2
    · exact Gp_eq_zero_of_le h1.le
    · exact Gp_eq_zero_of_ge hLpos.le h2.le
  exact hu (by simp [hSin, h0])

lemma hasDerivAt_exp_neg_half (u : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-x / 2)) (Real.exp (-u / 2) * (-1 / 2)) u := by
  have h1 : HasDerivAt (fun x : ℝ => -x / 2) (-1 / 2) u := by
    have h := ((hasDerivAt_id' u).neg).div_const (2 : ℝ)
    exact h
  exact h1.exp

lemma hasDerivAt_exp_cos_sin (t u : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-x / 2) * Real.cos (t * x))
      ((-1 / 2) * (Real.exp (-u / 2) * Real.cos (t * u)) - t * (Real.exp (-u / 2) * Real.sin (t * u))) u ∧
    HasDerivAt (fun x : ℝ => Real.exp (-x / 2) * Real.sin (t * x))
      ((-1 / 2) * (Real.exp (-u / 2) * Real.sin (t * u)) + t * (Real.exp (-u / 2) * Real.cos (t * u))) u := by
  have he := hasDerivAt_exp_neg_half u
  have ht : HasDerivAt (fun x : ℝ => t * x) t u := by
    have h := (hasDerivAt_id' u).const_mul t; rwa [mul_one] at h
  have hc := ht.cos
  have hs := ht.sin
  constructor
  · have hm := he.mul hc
    have hv : Real.exp (-u / 2) * (-1 / 2) * Real.cos (t * u) + Real.exp (-u / 2) * (-Real.sin (t * u) * t) =
        (-1 / 2) * (Real.exp (-u / 2) * Real.cos (t * u)) - t * (Real.exp (-u / 2) * Real.sin (t * u)) := by ring
    rwa [hv] at hm
  · have hm := he.mul hs
    have hv : Real.exp (-u / 2) * (-1 / 2) * Real.sin (t * u) + Real.exp (-u / 2) * (Real.cos (t * u) * t) =
        (-1 / 2) * (Real.exp (-u / 2) * Real.sin (t * u)) + t * (Real.exp (-u / 2) * Real.cos (t * u)) := by ring
    rwa [hv] at hm

lemma hasLaplaceCubicDecay_hCos {L₀ : ℝ} (hL : 4 ≤ L₀) (t : ℝ) :
    GoldbachR581.HasLaplaceCubicDecay (hCos L₀ t) (1 / 4) L₀ := by
  let c : ℝ → ℝ := fun u => Real.exp (-u / 2) * Real.cos (t * u)
  let s : ℝ → ℝ := fun u => Real.exp (-u / 2) * Real.sin (t * u)
  let c₁ : ℝ → ℝ := fun u => (-1 / 2) * c u - t * s u
  let s₁ : ℝ → ℝ := fun u => (-1 / 2) * s u + t * c u
  let c₂ : ℝ → ℝ := fun u => (-1 / 2) * c₁ u - t * s₁ u
  let s₂ : ℝ → ℝ := fun u => (-1 / 2) * s₁ u + t * c₁ u
  let c₃ : ℝ → ℝ := fun u => (-1 / 2) * c₂ u - t * s₂ u
  have hd_c : ∀ u, HasDerivAt c (c₁ u) u := fun u => (hasDerivAt_exp_cos_sin t u).1
  have hd_s : ∀ u, HasDerivAt s (s₁ u) u := fun u => (hasDerivAt_exp_cos_sin t u).2
  have hd_c1 : ∀ u, HasDerivAt c₁ (c₂ u) u := fun u => ((hd_c u).const_mul (-1 / 2)).sub ((hd_s u).const_mul t)
  have hd_s1 : ∀ u, HasDerivAt s₁ (s₂ u) u := fun u => ((hd_s u).const_mul (-1 / 2)).add ((hd_c u).const_mul t)
  have hd_c2 : ∀ u, HasDerivAt c₂ (c₃ u) u := fun u => ((hd_c1 u).const_mul (-1 / 2)).sub ((hd_s1 u).const_mul t)
  have hc3 : Continuous c₃ := by
    have hcc : Continuous c := (by fun_prop : Continuous (fun u : ℝ => Real.exp (-u / 2))).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hcs : Continuous s := (by fun_prop : Continuous (fun u : ℝ => Real.exp (-u / 2))).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    have hc1 : Continuous c₁ := (continuous_const.mul hcc).sub (continuous_const.mul hcs)
    have hs1 : Continuous s₁ := (continuous_const.mul hcs).add (continuous_const.mul hcc)
    have hc2 : Continuous c₂ := (continuous_const.mul hc1).sub (continuous_const.mul hs1)
    have hs2 : Continuous s₂ := (continuous_const.mul hs1).add (continuous_const.mul hc1)
    exact (continuous_const.mul hc2).sub (continuous_const.mul hs2)
  exact hasLaplaceCubicDecay_mul_Gp hL hd_c hd_c1 hd_c2 hc3

lemma hasLaplaceCubicDecay_hSin {L₀ : ℝ} (hL : 4 ≤ L₀) (t : ℝ) :
    GoldbachR581.HasLaplaceCubicDecay (hSin L₀ t) (1 / 4) L₀ := by
  let c : ℝ → ℝ := fun u => Real.exp (-u / 2) * Real.cos (t * u)
  let s : ℝ → ℝ := fun u => Real.exp (-u / 2) * Real.sin (t * u)
  let c₁ : ℝ → ℝ := fun u => (-1 / 2) * c u - t * s u
  let s₁ : ℝ → ℝ := fun u => (-1 / 2) * s u + t * c u
  let c₂ : ℝ → ℝ := fun u => (-1 / 2) * c₁ u - t * s₁ u
  let s₂ : ℝ → ℝ := fun u => (-1 / 2) * s₁ u + t * c₁ u
  let s₃ : ℝ → ℝ := fun u => (-1 / 2) * s₂ u + t * c₂ u
  have hd_c : ∀ u, HasDerivAt c (c₁ u) u := fun u => (hasDerivAt_exp_cos_sin t u).1
  have hd_s : ∀ u, HasDerivAt s (s₁ u) u := fun u => (hasDerivAt_exp_cos_sin t u).2
  have hd_c1 : ∀ u, HasDerivAt c₁ (c₂ u) u := fun u => ((hd_c u).const_mul (-1 / 2)).sub ((hd_s u).const_mul t)
  have hd_s1 : ∀ u, HasDerivAt s₁ (s₂ u) u := fun u => ((hd_s u).const_mul (-1 / 2)).add ((hd_c u).const_mul t)
  have hd_s2 : ∀ u, HasDerivAt s₂ (s₃ u) u := fun u => ((hd_s1 u).const_mul (-1 / 2)).add ((hd_c1 u).const_mul t)
  have hc3 : Continuous s₃ := by
    have hcc : Continuous c := (by fun_prop : Continuous (fun u : ℝ => Real.exp (-u / 2))).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hcs : Continuous s := (by fun_prop : Continuous (fun u : ℝ => Real.exp (-u / 2))).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    have hc1 : Continuous c₁ := (continuous_const.mul hcc).sub (continuous_const.mul hcs)
    have hs1 : Continuous s₁ := (continuous_const.mul hcs).add (continuous_const.mul hcc)
    have hc2 : Continuous c₂ := (continuous_const.mul hc1).sub (continuous_const.mul hs1)
    have hs2 : Continuous s₂ := (continuous_const.mul hs1).add (continuous_const.mul hc1)
    exact (continuous_const.mul hs2).add (continuous_const.mul hc2)
  exact hasLaplaceCubicDecay_mul_Gp hL hd_s hd_s1 hd_s2 hc3

lemma laplace_hCos_sub_I_hSin {L₀ : ℝ} (hL : 4 ≤ L₀) (t : ℝ) (z : ℂ) :
    GoldbachR581.laplaceTransform (hCos L₀ t) z -
      Complex.I * GoldbachR581.laplaceTransform (hSin L₀ t) z =
      ∫ u in (1 / 4 : ℝ)..L₀, (Gp L₀ u : ℂ) *
        Complex.exp ((z - (1 / 2 : ℂ) - Complex.I * (t : ℂ)) * (u : ℂ)) := by
  have hLpos : 0 < L₀ := by linarith
  have hcs_c : HasCompactSupport (hCos L₀ t) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (tsupport_hCos_subset hL t)
  have hcs_s : HasCompactSupport (hSin L₀ t) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (tsupport_hSin_subset hL t)
  have hint_c : Integrable (fun u : ℝ => (hCos L₀ t u : ℂ) * Complex.exp (z * (u : ℂ))) := by
    refine ((Complex.continuous_ofReal.comp (continuous_hCos hL t)).mul (by fun_prop)).integrable_of_hasCompactSupport ?_
    refine hcs_c.mono fun u hu => ?_
    simp only [Function.mem_support, ne_eq] at hu ⊢
    intro h0; exact hu (by simp [h0])
  have hint_s : Integrable (fun u : ℝ => (hSin L₀ t u : ℂ) * Complex.exp (z * (u : ℂ))) := by
    refine ((Complex.continuous_ofReal.comp (continuous_hSin hL t)).mul (by fun_prop)).integrable_of_hasCompactSupport ?_
    refine hcs_s.mono fun u hu => ?_
    simp only [Function.mem_support, ne_eq] at hu ⊢
    intro h0; exact hu (by simp [h0])
  unfold GoldbachR581.laplaceTransform
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_sub hint_c (hint_s.const_mul Complex.I)]
  have hpoint : ∀ u : ℝ, (hCos L₀ t u : ℂ) * Complex.exp (z * (u : ℂ)) -
      Complex.I * ((hSin L₀ t u : ℂ) * Complex.exp (z * (u : ℂ))) =
      (Gp L₀ u : ℂ) * Complex.exp ((z - (1 / 2 : ℂ) - Complex.I * (t : ℂ)) * (u : ℂ)) := fun u => by
    unfold hCos hSin
    simp only [Complex.ofReal_mul]
    have he1 : Complex.exp (-(u : ℂ) / 2) = (Real.exp (-u / 2) : ℂ) := by
      rw [Complex.ofReal_exp]; push_cast; rfl
    have he2 : Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) =
        (Real.cos (t * u) : ℂ) - Complex.I * (Real.sin (t * u) : ℂ) := by
      rw [show -(Complex.I * (t : ℂ) * (u : ℂ)) = ((-(t * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have he3 : Complex.exp ((z - (1 / 2 : ℂ) - Complex.I * (t : ℂ)) * (u : ℂ)) =
        Complex.exp (-(u : ℂ) / 2) * Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) * Complex.exp (z * (u : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [he3, he1, he2]
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_of_le (by linarith : (1 / 4 : ℝ) ≤ L₀), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  symm
  refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at hu
  rcases hu with h1 | h2
  · simp [Gp_eq_zero_of_le h1.le]
  · simp [Gp_eq_zero_of_ge hLpos.le h2.le]

lemma mangoldtSum_combine_eq_primePoly {L₀ : ℝ} (hL : 4 ≤ L₀) (t : ℝ) :
    GoldbachR581.mangoldtSum (1 : DirichletCharacter ℂ 1) (hCos L₀ t) -
      Complex.I * GoldbachR581.mangoldtSum (1 : DirichletCharacter ℂ 1) (hSin L₀ t) =
      primePoly L₀ t := by
  have hLpos : 0 < L₀ := by linarith
  set N : ℕ := ⌊Real.exp L₀⌋₊
  have hzero_c : ∀ n : ℕ, n ∉ Finset.Icc 1 N →
      ((1 : DirichletCharacter ℂ 1) (n : ZMod 1) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
        (hCos L₀ t (Real.log (n : ℝ)) : ℂ) = 0 := fun n hn => by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with h0 | hgt
    · have : n = 0 := by omega
      subst this; simp
    · have hgt' : Real.exp L₀ < (n : ℝ) := (Nat.floor_lt (Real.exp_pos L₀).le).mp hgt
      have hlog : L₀ < Real.log (n : ℝ) := by
        rw [← Real.log_exp L₀]; exact Real.log_lt_log (Real.exp_pos L₀) hgt'
      simp [hCos, Gp_eq_zero_of_ge hLpos.le hlog.le]
  have hzero_s : ∀ n : ℕ, n ∉ Finset.Icc 1 N →
      ((1 : DirichletCharacter ℂ 1) (n : ZMod 1) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
        (hSin L₀ t (Real.log (n : ℝ)) : ℂ) = 0 := fun n hn => by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with h0 | hgt
    · have : n = 0 := by omega
      subst this; simp
    · have hgt' : Real.exp L₀ < (n : ℝ) := (Nat.floor_lt (Real.exp_pos L₀).le).mp hgt
      have hlog : L₀ < Real.log (n : ℝ) := by
        rw [← Real.log_exp L₀]; exact Real.log_lt_log (Real.exp_pos L₀) hgt'
      simp [hSin, Gp_eq_zero_of_ge hLpos.le hlog.le]
  unfold GoldbachR581.mangoldtSum primePoly
  rw [tsum_eq_sum hzero_c, tsum_eq_sum hzero_s, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  by_cases hn1 : n = 1
  · subst hn1; simp [primeCoeff]
  · have hn2 : 2 ≤ n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hchi1 : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
      have : (n : ZMod 1) = 1 := Subsingleton.elim _ _
      rw [this, map_one]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
      have hle : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
      linarith [Real.log_two_gt_d9]
    have hGp_eq : Gp L₀ (Real.log (n : ℝ)) = kernG L₀ (Real.log (n : ℝ)) := Gp_eq_kernG_of_ge hlog2
    have hexp_sqrt : Real.exp (-Real.log (n : ℝ) / 2) = (Real.sqrt (n : ℝ))⁻¹ := by
      rw [neg_div, Real.exp_neg, Real.exp_half, Real.exp_log hnpos]
    have hcpow : ((n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
        (Real.cos (t * Real.log (n : ℝ)) : ℂ) - Complex.I * (Real.sin (t * Real.log (n : ℝ)) : ℂ) := by
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega))]
      have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
        simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log hnpos.le).symm
      rw [hlog, show (Real.log (n : ℝ) : ℂ) * (-(t : ℂ) * Complex.I) =
        ((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      simp [Real.cos_neg, Real.sin_neg]
      ring
    rw [hchi1, one_mul, hcpow]
    unfold hCos hSin primeCoeff
    rw [hGp_eq, hexp_sqrt, div_eq_mul_inv]
    push_cast
    ring

lemma two_re_laplace_Gp_eq {L₀ : ℝ} (hL : 4 ≤ L₀) (t : ℝ) {z : ℂ} (hz : z.re = 1 / 2) :
    2 * (GoldbachR581.laplaceTransform (hCos L₀ t) z -
      Complex.I * GoldbachR581.laplaceTransform (hSin L₀ t) z).re =
      hatG L₀ (z.im - t) - hatReal (G0 L₀) (z.im - t) := by
  have hLpos : 0 < L₀ := by linarith
  rw [laplace_hCos_sub_I_hSin hL t z]
  have hz_eq : z - (1 / 2 : ℂ) - Complex.I * (t : ℂ) = Complex.I * ((z.im - t : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hz]
  rw [hz_eq]
  set v : ℝ := z.im - t
  have hGp_univ : (∫ u in (1 / 4 : ℝ)..L₀, (Gp L₀ u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))) =
      ∫ u : ℝ, (Gp L₀ u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by linarith : (1 / 4 : ℝ) ≤ L₀), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with h1 | h2
    · simp [Gp_eq_zero_of_le h1.le]
    · simp [Gp_eq_zero_of_ge hLpos.le h2.le]
  rw [hGp_univ]
  have hcG : Continuous (Gp L₀) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_Gp_piecewise hL u).1.continuousAt
  have hcs_Gp : HasCompactSupport (Gp L₀) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 1 / 4) (b := L₀)) fun u hu => ?_
    by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h1 | h2
    · exact hu (Gp_eq_zero_of_le h1.le)
    · exact hu (Gp_eq_zero_of_ge hLpos.le h2.le)
  have hint_Gp : Integrable (fun u : ℝ => (Gp L₀ u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))) := by
    refine ((Complex.continuous_ofReal.comp hcG).mul (by fun_prop)).integrable_of_hasCompactSupport ?_
    refine hcs_Gp.mono fun u hu => ?_
    simp only [Function.mem_support, ne_eq] at hu ⊢
    intro h0; exact hu (by simp [h0])
  have hint_Gpn : Integrable (fun u : ℝ => (Gp L₀ (-u) : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))) := by
    have h1 := hint_Gp.comp_neg
    refine ((Complex.continuous_ofReal.comp (hcG.comp continuous_neg)).mul (by fun_prop)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -L₀) (b := L₀)) fun u hu => ?_
    by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    have h0 : Gp L₀ (-u) = 0 := by
      rcases hnot with h1 | h2
      · exact Gp_eq_zero_of_ge hLpos.le (by linarith)
      · exact Gp_eq_zero_of_le (by linarith)
    exact hu (by simp [h0])
  have hint_G0 : Integrable (fun u : ℝ => (G0 L₀ u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))) := by
    have hc0 : Continuous (G0 L₀) := (continuous_kernG hLpos.le).mul continuous_chi0
    refine ((Complex.continuous_ofReal.comp hc0).mul (by fun_prop)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1 / 2) (b := 1 / 2)) fun u hu => ?_
    by_contra hnot
    have hge : 1 / 2 ≤ |u| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · exact le_abs.mpr (Or.inr (by linarith))
      · exact le_abs.mpr (Or.inl (by linarith))
    exact hu (by simp [G0, chi0_eq_zero_of_abs_ge hge])
  have hneg_re : (∫ u : ℝ, (Gp L₀ (-u) : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))).re =
      (∫ u : ℝ, (Gp L₀ u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))).re := by
    rw [← MeasureTheory.integral_neg_eq_self
      (fun u : ℝ => (Gp L₀ (-u) : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))) volume]
    have hconj : (∫ u : ℝ, (Gp L₀ (- -u) : ℂ) * Complex.exp (Complex.I * (v : ℂ) * ((-u : ℝ) : ℂ))) =
        starRingEnd ℂ (∫ u : ℝ, (Gp L₀ u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))) := by
      rw [← integral_conj]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [neg_neg, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp [Complex.conj_I]
    rw [hconj, Complex.conj_re]
  have hsplit : (∫ u : ℝ, (kernG L₀ u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))) =
      (∫ u : ℝ, (G0 L₀ u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))) +
      (∫ u : ℝ, (Gp L₀ u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))) +
      (∫ u : ℝ, (Gp L₀ (-u) : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))) := by
    have hint_sum : Integrable (fun u : ℝ =>
        (G0 L₀ u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) +
        (Gp L₀ u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))) := hint_G0.add hint_Gp
    rw [← MeasureTheory.integral_add hint_G0 hint_Gp, ← MeasureTheory.integral_add hint_sum hint_Gpn]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [kernG_split hLpos.le u]; push_cast; ring
  have hre := congr_arg Complex.re hsplit
  rw [fourier_kernG_eq_hatG hLpos v, Complex.ofReal_re, Complex.add_re, Complex.add_re, hneg_re] at hre
  unfold hatReal
  linarith

lemma norm_triv_sum_le {L₀ : ℝ} (hL : 4 ≤ L₀) (t : ℝ) :
    ‖∑' n : ℕ, (GoldbachR581.laplaceTransform (hCos L₀ t)
        (GoldbachR581.dirichletTrivialZero (1 : DirichletCharacter ℂ 1) n) -
      Complex.I * GoldbachR581.laplaceTransform (hSin L₀ t)
        (GoldbachR581.dirichletTrivialZero (1 : DirichletCharacter ℂ 1) n))‖ ≤ 5 := by
  have hLpos : 0 < L₀ := by linarith
  have hterm : ∀ n : ℕ, ‖GoldbachR581.laplaceTransform (hCos L₀ t)
      (GoldbachR581.dirichletTrivialZero (1 : DirichletCharacter ℂ 1) n) -
      Complex.I * GoldbachR581.laplaceTransform (hSin L₀ t)
      (GoldbachR581.dirichletTrivialZero (1 : DirichletCharacter ℂ 1) n)‖ ≤
      (Real.exp (-1 / 2 : ℝ)) ^ (n + 1) := fun n => by
    rw [laplace_hCos_sub_I_hSin hL t _]
    have htriv : GoldbachR581.dirichletTrivialZero (1 : DirichletCharacter ℂ 1) n = -(2 * ((n : ℂ) + 1)) := by
      simp [GoldbachR581.dirichletTrivialZero]
    rw [htriv]
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (by linarith : (1 / 4 : ℝ) ≤ L₀)
      (f := fun u : ℝ => (Gp L₀ u : ℂ) * Complex.exp ((-(2 * ((n : ℂ) + 1)) - 1 / 2 - Complex.I * (t : ℂ)) * (u : ℂ)))
    refine h1.trans ?_
    set α : ℝ := 2 * ((n : ℝ) + 1)
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have hle_exp : ∀ u ∈ Icc (1 / 4 : ℝ) L₀,
        ‖(Gp L₀ u : ℂ) * Complex.exp ((-(2 * ((n : ℂ) + 1)) - 1 / 2 - Complex.I * (t : ℂ)) * (u : ℂ))‖ ≤
          Real.exp (-α * u) := fun u hu => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : ((-(2 * ((n : ℂ) + 1)) - 1 / 2 - Complex.I * (t : ℂ)) * (u : ℂ)).re = -(α + 1 / 2) * u := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        dsimp [α]; simp; ring_nf; exact Or.inl trivial
      rw [hre]
      have hupos : 0 < u := by linarith [hu.1]
      have hGp_le : |Gp L₀ u| ≤ 1 := by
        unfold Gp; rw [if_pos hupos, abs_mul]
        have hk0 := kernG_nonneg hLpos u
        have hk1 : kernG L₀ u ≤ 1 := (kernG_le_triangle hLpos u).trans
          (max_le zero_le_one (by have : 0 ≤ |u| / L₀ := div_nonneg (abs_nonneg u) hLpos.le; linarith))
        have hc0 : 0 ≤ 1 - chi0 u := sub_nonneg.mpr (chi0_le_one u)
        have hc1 : 1 - chi0 u ≤ 1 := by linarith [chi0_nonneg u]
        rw [abs_of_nonneg hk0, abs_of_nonneg hc0]
        nlinarith
      have hexp_le : Real.exp (-(α + 1 / 2) * u) ≤ Real.exp (-α * u) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc |Gp L₀ u| * Real.exp (-(α + 1 / 2) * u) ≤ 1 * Real.exp (-α * u) :=
            mul_le_mul hGp_le hexp_le (Real.exp_pos _).le zero_le_one
        _ = Real.exp (-α * u) := one_mul _
    have hcG : Continuous (Gp L₀) :=
      continuous_iff_continuousAt.mpr fun u => (hasDerivAt_Gp_piecewise hL u).1.continuousAt
    have hi_lhs : IntervalIntegrable (fun u : ℝ =>
        ‖(Gp L₀ u : ℂ) * Complex.exp ((-(2 * ((n : ℂ) + 1)) - 1 / 2 - Complex.I * (t : ℂ)) * (u : ℂ))‖)
        volume (1 / 4) L₀ :=
      ((Complex.continuous_ofReal.comp hcG).mul (by fun_prop)).norm.intervalIntegrable _ _
    have hi_rhs : IntervalIntegrable (fun u : ℝ => Real.exp (-α * u)) volume (1 / 4) L₀ :=
      (by fun_prop : Continuous (fun u : ℝ => Real.exp (-α * u))).intervalIntegrable _ _
    have hint_eval : ∫ u in (1 / 4 : ℝ)..L₀, Real.exp (-α * u) =
        (Real.exp (-α * (1 / 4)) - Real.exp (-α * L₀)) / α := by
      have hd : ∀ u ∈ uIcc (1 / 4 : ℝ) L₀,
          HasDerivAt (fun x : ℝ => -Real.exp (-α * x) / α) (Real.exp (-α * u)) u := fun u _ => by
        have h1 : HasDerivAt (fun x : ℝ => -α * x) (-α) u := by
          have h := (hasDerivAt_id' u).const_mul (-α); rwa [mul_one] at h
        have h2 := (h1.exp.const_mul (-1 : ℝ)).div_const α
        have hv : (-1 : ℝ) * (Real.exp (-α * u) * -α) / α = Real.exp (-α * u) := by
          field_simp [hα_pos.ne']
        have hfn : (fun x : ℝ => (-1 : ℝ) * Real.exp (-α * x) / α) = (fun x : ℝ => -Real.exp (-α * x) / α) := by
          ext x; ring
        rw [hfn, hv] at h2
        exact h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi_rhs]
      ring
    refine (intervalIntegral.integral_mono_on (by linarith) hi_lhs hi_rhs hle_exp).trans ?_
    rw [hint_eval]
    have hα_ge1 : (1 : ℝ) ≤ α := by dsimp [α]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow : Real.exp (-α * (1 / 4)) = (Real.exp (-1 / 2 : ℝ)) ^ (n + 1) := by
      rw [← Real.exp_nat_mul]
      congr 1; dsimp [α]; push_cast; ring
    have hle1 : (Real.exp (-α * (1 / 4)) - Real.exp (-α * L₀)) / α ≤ Real.exp (-α * (1 / 4)) := by
      rw [div_le_iff₀ hα_pos]
      have hnn := Real.exp_pos (-α * L₀)
      have hnn1 := Real.exp_pos (-α * (1 / 4))
      nlinarith
    rw [← hpow]; exact hle1
  have hr_pos : 0 ≤ Real.exp (-1 / 2 : ℝ) := (Real.exp_pos _).le
  have hr_lt1 : Real.exp (-1 / 2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hsum_geom : Summable (fun n : ℕ => (Real.exp (-1 / 2 : ℝ)) ^ (n + 1)) :=
    (summable_geometric_of_lt_one hr_pos hr_lt1).mul_left _ |> fun h => by
      simpa only [pow_succ'] using h
  have hsum_norm : Summable (fun n : ℕ => ‖GoldbachR581.laplaceTransform (hCos L₀ t)
      (GoldbachR581.dirichletTrivialZero (1 : DirichletCharacter ℂ 1) n) -
      Complex.I * GoldbachR581.laplaceTransform (hSin L₀ t)
      (GoldbachR581.dirichletTrivialZero (1 : DirichletCharacter ℂ 1) n)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum_geom
  refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
  refine (Summable.tsum_le_tsum hterm hsum_norm hsum_geom).trans ?_
  have hval : (∑' n : ℕ, (Real.exp (-1 / 2 : ℝ)) ^ (n + 1)) =
      Real.exp (-1 / 2 : ℝ) * (1 - Real.exp (-1 / 2 : ℝ))⁻¹ := by
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos hr_lt1]
  rw [hval]
  have hexp_le : Real.exp (-1 / 2 : ℝ) ≤ 2 / 3 := by
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
    rw [neg_div, Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by norm_num; exact h1)
  have hden : 1 / 3 ≤ 1 - Real.exp (-1 / 2 : ℝ) := by linarith
  have hinv : (1 - Real.exp (-1 / 2 : ℝ))⁻¹ ≤ 3 :=
    (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  nlinarith

lemma inv_one_add_cube_shift_le (t y : ℝ) :
    1 / (1 + |y - t| ^ 3) ≤ 32 * (1 + |t|) ^ 3 / (2 + |y|) ^ 3 := by
  have h1 : 2 + |y| ≤ 2 * (1 + |t|) * (1 + |y - t|) := by
    have htri : |y| ≤ |y - t| + |t| := by
      have := abs_add_le (y - t) t; rwa [sub_add_cancel] at this
    have ht0 : 0 ≤ |t| := abs_nonneg t
    have hyt0 : 0 ≤ |y - t| := abs_nonneg (y - t)
    nlinarith
  have hcube : (2 + |y|) ^ 3 ≤ 8 * (1 + |t|) ^ 3 * (1 + |y - t|) ^ 3 := by
    calc (2 + |y|) ^ 3 ≤ (2 * (1 + |t|) * (1 + |y - t|)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h1 3
      _ = 8 * (1 + |t|) ^ 3 * (1 + |y - t|) ^ 3 := by ring
  have hsum_cube : (1 + |y - t|) ^ 3 ≤ 4 * (1 + |y - t| ^ 3) := by
    have hx : 0 ≤ |y - t| := abs_nonneg _
    nlinarith [sq_nonneg (|y - t| - 1)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have ht3 : 0 ≤ (1 + |t|) ^ 3 := by positivity
  nlinarith

lemma hatReal_G0_eq_split {L₀ : ℝ} (hL : 4 ≤ L₀) (v : ℝ) :
    hatReal (G0 L₀) v = kernG L₀ 0 * hatChi0 v + hatReal (G0Diff L₀) v := by
  have hLpos : 0 < L₀ := by linarith
  have hint_c : Integrable (fun u : ℝ => (chi0 u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))) := by
    refine ((Complex.continuous_ofReal.comp continuous_chi0).mul (by fun_prop)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1 / 2) (b := 1 / 2)) fun u hu => ?_
    by_contra hnot
    have hge : 1 / 2 ≤ |u| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · exact le_abs.mpr (Or.inr (by linarith))
      · exact le_abs.mpr (Or.inl (by linarith))
    exact hu (by simp [chi0_eq_zero_of_abs_ge hge])
  have hint_d : Integrable (fun u : ℝ => (G0Diff L₀ u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))) := by
    have hcd : Continuous (G0Diff L₀) := ((continuous_kernG hLpos.le).sub continuous_const).mul continuous_chi0
    refine ((Complex.continuous_ofReal.comp hcd).mul (by fun_prop)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1 / 2) (b := 1 / 2)) fun u hu => ?_
    by_contra hnot
    have hge : 1 / 2 ≤ |u| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · exact le_abs.mpr (Or.inr (by linarith))
      · exact le_abs.mpr (Or.inl (by linarith))
    exact hu (by simp [G0Diff, chi0_eq_zero_of_abs_ge hge])
  have hEq : (∫ u : ℝ, (G0 L₀ u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))) =
      (kernG L₀ 0 : ℂ) * (∫ u : ℝ, (chi0 u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))) +
      ∫ u : ℝ, (G0Diff L₀ u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add (hint_c.const_mul _) hint_d]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only; unfold G0 G0Diff; push_cast; ring
  unfold hatReal hatChi0 hatReal
  rw [hEq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma summable_zetaMult_inv_cube_shift (t : ℝ) :
    Summable (fun z : ℂ => zetaMult z / (1 + |z.im - t| ^ 3)) := by
  let W : ℂ → ℂ := fun z => ((32 * (1 + |t|) ^ 3 / (2 + |z.im|) ^ 3 : ℝ) : ℂ)
  have hsumW := GoldbachR581.summable_norm_dirichletCriticalZeroTerm (1 : DirichletCharacter ℂ 1)
    (W := W) (A := 32 * (1 + |t|) ^ 3) (by positivity) fun z _ => by
      dsimp [W]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine Summable.of_nonneg_of_le (fun z => div_nonneg (zetaMult_nonneg z) (by positivity)) (fun z => ?_) hsumW
  unfold zetaMult GoldbachR581.dirichletCriticalZeroTerm
  split_ifs with hz
  · have hzne1 : z ≠ 1 := fun h1 => by rw [h1, Complex.one_re] at hz; linarith [hz.2]
    rw [dirichletOrder_modOne_eq hzne1, norm_mul, Complex.norm_intCast, Int.cast_natCast,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ 32 * (1 + |t|) ^ 3 / (2 + |z.im|) ^ 3 by positivity),
      show |(analyticOrderNatAt riemannZeta z : ℝ)| = (analyticOrderNatAt riemannZeta z : ℝ) from
        abs_of_nonneg (Nat.cast_nonneg _)]
    rw [div_eq_mul_inv]
    have h1 := inv_one_add_cube_shift_le t z.im
    rw [one_div] at h1
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  · simp

lemma summable_zetaMult_mul_of_cubic {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ v : ℝ, |f v| ≤ C / (1 + |v| ^ 3)) (t : ℝ) :
    Summable (fun z : ℂ => zetaMult z * f (z.im - t)) := by
  refine Summable.of_norm ?_
  have hdom : Summable (fun z : ℂ => C * (zetaMult z / (1 + |z.im - t| ^ 3))) :=
    (summable_zetaMult_inv_cube_shift t).mul_left C
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_) hdom
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zetaMult_nonneg z)]
  calc zetaMult z * |f (z.im - t)| ≤ zetaMult z * (C / (1 + |z.im - t| ^ 3)) :=
        mul_le_mul_of_nonneg_left (hf _) (zetaMult_nonneg z)
    _ = C * (zetaMult z / (1 + |z.im - t| ^ 3)) := by ring

def localZeroSum (L₀ t : ℝ) : ℝ :=
  ∑' z : ℂ, zetaMult z * hatReal (G0 L₀) (z.im - t)

lemma explicit_zero_sum_identity {L₀ t : ℝ} (hL : 4 ≤ L₀) (ht : 0 < t) :
    Summable (fun z : ℂ => zetaMult z * hatG L₀ (z.im - t)) ∧
    ∃ B_pole B_triv : ℝ,
      |B_pole| ≤ 120 * Real.exp (L₀ / 2) / t ∧
      |B_triv| ≤ 10 ∧
      (∑' z : ℂ, zetaMult z * hatG L₀ (z.im - t)) =
        localZeroSum L₀ t + B_pole - B_triv - 2 * (primePoly L₀ t).re := by
  have hLpos : 0 < L₀ := by linarith
  have hdc := hasLaplaceCubicDecay_hCos hL t
  have hds := hasLaplaceCubicDecay_hSin hL t
  have hfc := GoldbachR581.mangoldtSum_eq_full_zero_sums_of_cubic prim_modOne
    (continuous_hCos hL t) (tsupport_hCos_subset hL t) (by linarith) hdc (by norm_num)
  have hfs := GoldbachR581.mangoldtSum_eq_full_zero_sums_of_cubic prim_modOne
    (continuous_hSin hL t) (tsupport_hSin_subset hL t) (by linarith) hds (by norm_num)
  simp only [if_true] at hfc hfs
  have hsum_zc : Summable (fun z : ℂ => GoldbachR581.dirichletCriticalZeroTerm (1 : DirichletCharacter ℂ 1)
      (GoldbachR581.laplaceTransform (hCos L₀ t)) z) :=
    (GoldbachR581.summable_norm_laplace_dirichletCriticalZero_of_cubic (1 : DirichletCharacter ℂ 1) hdc).of_norm
  have hsum_zs : Summable (fun z : ℂ => GoldbachR581.dirichletCriticalZeroTerm (1 : DirichletCharacter ℂ 1)
      (GoldbachR581.laplaceTransform (hSin L₀ t)) z) :=
    (GoldbachR581.summable_norm_laplace_dirichletCriticalZero_of_cubic (1 : DirichletCharacter ℂ 1) hds).of_norm
  have hcs_c : HasCompactSupport (hCos L₀ t) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (tsupport_hCos_subset hL t)
  have hcs_s : HasCompactSupport (hSin L₀ t) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (tsupport_hSin_subset hL t)
  have hsum_tc : Summable (fun n : ℕ => GoldbachR581.laplaceTransform (hCos L₀ t)
      (GoldbachR581.dirichletTrivialZero (1 : DirichletCharacter ℂ 1) n)) :=
    (GoldbachR581.summable_norm_laplace_dirichletTrivialZero (1 : DirichletCharacter ℂ 1)
      ((continuous_hCos hL t).integrable_of_hasCompactSupport hcs_c)
      (subset_closure.trans ((tsupport_hCos_subset hL t).trans Icc_subset_Ici_self)) (by norm_num)).of_norm
  have hsum_ts : Summable (fun n : ℕ => GoldbachR581.laplaceTransform (hSin L₀ t)
      (GoldbachR581.dirichletTrivialZero (1 : DirichletCharacter ℂ 1) n)) :=
    (GoldbachR581.summable_norm_laplace_dirichletTrivialZero (1 : DirichletCharacter ℂ 1)
      ((continuous_hSin hL t).integrable_of_hasCompactSupport hcs_s)
      (subset_closure.trans ((tsupport_hSin_subset hL t).trans Icc_subset_Ici_self)) (by norm_num)).of_norm
  let poleC : ℂ := GoldbachR581.laplaceTransform (hCos L₀ t) 1 -
    Complex.I * GoldbachR581.laplaceTransform (hSin L₀ t) 1
  let trivC : ℂ := ∑' n : ℕ, (GoldbachR581.laplaceTransform (hCos L₀ t)
      (GoldbachR581.dirichletTrivialZero (1 : DirichletCharacter ℂ 1) n) -
    Complex.I * GoldbachR581.laplaceTransform (hSin L₀ t)
      (GoldbachR581.dirichletTrivialZero (1 : DirichletCharacter ℂ 1) n))
  let critTerm : ℂ → ℂ := fun z =>
    GoldbachR581.dirichletCriticalZeroTerm (1 : DirichletCharacter ℂ 1) (GoldbachR581.laplaceTransform (hCos L₀ t)) z -
    Complex.I * GoldbachR581.dirichletCriticalZeroTerm (1 : DirichletCharacter ℂ 1) (GoldbachR581.laplaceTransform (hSin L₀ t)) z
  have hsum_crit : Summable critTerm := hsum_zc.sub (hsum_zs.mul_left Complex.I)
  have hcomb : primePoly L₀ t = poleC - trivC - ∑' z : ℂ, critTerm z := by
    rw [← mangoldtSum_combine_eq_primePoly hL t, hfc, hfs]
    have hts : (∑' n : ℕ, GoldbachR581.laplaceTransform (hCos L₀ t) (GoldbachR581.dirichletTrivialZero (1 : DirichletCharacter ℂ 1) n)) -
        Complex.I * (∑' n : ℕ, GoldbachR581.laplaceTransform (hSin L₀ t) (GoldbachR581.dirichletTrivialZero (1 : DirichletCharacter ℂ 1) n)) = trivC := by
      dsimp [trivC]
      rw [← tsum_mul_left, ← Summable.tsum_sub hsum_tc (hsum_ts.mul_left Complex.I)]
    have hzs : (∑' z : ℂ, GoldbachR581.dirichletCriticalZeroTerm (1 : DirichletCharacter ℂ 1) (GoldbachR581.laplaceTransform (hCos L₀ t)) z) -
        Complex.I * (∑' z : ℂ, GoldbachR581.dirichletCriticalZeroTerm (1 : DirichletCharacter ℂ 1) (GoldbachR581.laplaceTransform (hSin L₀ t)) z) =
        ∑' z : ℂ, critTerm z := by
      dsimp [critTerm]
      rw [← tsum_mul_left, ← Summable.tsum_sub hsum_zc (hsum_zs.mul_left Complex.I)]
    dsimp [poleC]
    linear_combination -hts - hzs
  have hre_crit : ∀ z : ℂ, 2 * (critTerm z).re = zetaMult z * hatG L₀ (z.im - t) - zetaMult z * hatReal (G0 L₀) (z.im - t) := fun z => by
    dsimp [critTerm]
    unfold GoldbachR581.dirichletCriticalZeroTerm zetaMult
    split_ifs with hz
    · have hzne1 : z ≠ 1 := fun h1 => by rw [h1, Complex.one_re] at hz; linarith [hz.2]
      rw [dirichletOrder_modOne_eq hzne1]
      by_cases hζ0 : riemannZeta z = 0
      · have hre_half : z.re = 1 / 2 := zeta_re_eq_half_of_mem_strip hz hζ0
        have h2 := two_re_laplace_Gp_eq hL t hre_half
        have hfac : (((analyticOrderNatAt riemannZeta z : ℤ) : ℂ) * GoldbachR581.laplaceTransform (hCos L₀ t) z -
            Complex.I * (((analyticOrderNatAt riemannZeta z : ℤ) : ℂ) * GoldbachR581.laplaceTransform (hSin L₀ t) z)) =
            ((analyticOrderNatAt riemannZeta z : ℝ) : ℂ) *
              (GoldbachR581.laplaceTransform (hCos L₀ t) z - Complex.I * GoldbachR581.laplaceTransform (hSin L₀ t) z) := by
          push_cast; ring
        rw [← Complex.sub_re, hfac, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hm := congr_arg (fun x : ℝ => (analyticOrderNatAt riemannZeta z : ℝ) * x) h2
        linarith
      · rw [analyticOrderNatAt_zeta_eq_zero_of_ne_zero hzne1 hζ0]; simp
    · simp
  have hsum_re : Summable (fun z : ℂ => 2 * (critTerm z).re) :=
    (Complex.reCLM.summable hsum_crit).mul_left 2
  have hsum_G0 : Summable (fun z : ℂ => zetaMult z * hatReal (G0 L₀) (z.im - t)) := by
    refine summable_zetaMult_mul_of_cubic (C := 20000000 + 100000000 / L₀) (by positivity) (fun v => ?_) t
    rw [hatReal_G0_eq_split hL v]
    have h0 := kernG_zero_bounds hL
    have hk0_nn : 0 ≤ kernG L₀ 0 := kernG_nonneg hLpos 0
    have e1 := abs_add_le (kernG L₀ 0 * hatChi0 v) (hatReal (G0Diff L₀) v)
    rw [abs_mul, abs_of_nonneg hk0_nn] at e1
    have ha : kernG L₀ 0 * |hatChi0 v| ≤ 20000000 / (1 + |v| ^ 3) :=
      (mul_le_mul h0.2 (abs_hatChi0_le v) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hb : |hatReal (G0Diff L₀) v| ≤ (100000000 / L₀) / (1 + |v| ^ 3) := by
      have h1 := abs_hatReal_G0Diff_le hL v
      rwa [← div_div] at h1
    have hadd : 20000000 / (1 + |v| ^ 3) + (100000000 / L₀) / (1 + |v| ^ 3) =
        (20000000 + 100000000 / L₀) / (1 + |v| ^ 3) := (add_div _ _ _).symm
    linarith
  have hsum_G : Summable (fun z : ℂ => zetaMult z * hatG L₀ (z.im - t)) := by
    have heq : (fun z : ℂ => zetaMult z * hatG L₀ (z.im - t)) =
        fun z : ℂ => 2 * (critTerm z).re + zetaMult z * hatReal (G0 L₀) (z.im - t) := by
      ext z; linarith [hre_crit z]
    rw [heq]
    exact hsum_re.add hsum_G0
  refine ⟨hsum_G, 2 * poleC.re, 2 * trivC.re, ?_, ?_, ?_⟩
  · have hnorm_pole : ‖poleC‖ ≤ 60 * Real.exp (L₀ / 2) / t := by
      dsimp [poleC]
      rw [laplace_hCos_sub_I_hSin hL t 1]
      have heq_int : (∫ u in (1 / 4 : ℝ)..L₀, (Gp L₀ u : ℂ) *
            Complex.exp (((1 : ℂ) - (1 / 2 : ℂ) - Complex.I * (t : ℂ)) * (u : ℂ))) =
          ∫ u in (1 / 4 : ℝ)..L₀, (Real.exp (u / 2) * Gp L₀ u : ℂ) *
            Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) := by
        refine intervalIntegral.integral_congr fun u _ => ?_
        have h1 : Complex.exp (((1 : ℂ) - (1 / 2 : ℂ) - Complex.I * (t : ℂ)) * (u : ℂ)) =
            Complex.exp ((u : ℂ) / 2) * Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) := by
          rw [← Complex.exp_add]; congr 1; ring
        have h2 : Complex.exp ((u : ℂ) / 2) = (Real.exp (u / 2) : ℂ) := by
          rw [Complex.ofReal_exp]; push_cast; rfl
        rw [h1, h2]; push_cast; ring
      rw [heq_int]
      exact norm_pole_Gp_le hL ht
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := (Complex.abs_re_le_norm poleC).trans hnorm_pole
    calc 2 * |poleC.re| ≤ 2 * (60 * Real.exp (L₀ / 2) / t) := by linarith
      _ = 120 * Real.exp (L₀ / 2) / t := by ring
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := (Complex.abs_re_le_norm trivC).trans (norm_triv_sum_le hL t)
    linarith
  · have hre_comb := congr_arg (fun w : ℂ => 2 * w.re) hcomb
    rw [Complex.sub_re, Complex.sub_re] at hre_comb
    have htsum_re : (∑' z : ℂ, critTerm z).re = ∑' z : ℂ, (critTerm z).re :=
      Complex.reCLM.map_tsum hsum_crit
    rw [htsum_re] at hre_comb
    have h2t : 2 * (∑' z : ℂ, (critTerm z).re) = ∑' z : ℂ, 2 * (critTerm z).re := tsum_mul_left.symm
    have htsum_diff : (∑' z : ℂ, 2 * (critTerm z).re) =
        (∑' z : ℂ, zetaMult z * hatG L₀ (z.im - t)) - localZeroSum L₀ t := by
      unfold localZeroSum
      rw [← Summable.tsum_sub hsum_G hsum_G0]
      exact tsum_congr hre_crit
    linarith

end Conrey1989

