import Mathlib.Analysis.Complex.RemovableSingularity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannDirichletZeroCount.Ostmann.Characters.CharacterRightHalfPlane
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.PrimeNumberTheoremAnd.RiemannZetaAbelContinuation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannDirichletZeroCount.Ostmann.ZeroDensity.CharacterLocalZeroCount
import Mathlib.Analysis.Complex.JensenFormula
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteZeroPolynomialLogDerivative
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ComplexLowZeroBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ComplexCharacterConjugation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.UnsignedPrimeMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterAbsoluteRightBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimitiveCharacterLifts
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparsePrimeIdentity

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RegularizedZeta.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter Metric Set
open scoped Topology

noncomputable def regularizedZeta : ℂ → ℂ :=
  Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1

@[simp] theorem regularizedZeta_one : regularizedZeta 1 = 1 := by simp [regularizedZeta]

theorem regularizedZeta_eq (s : ℂ) (hs : s ≠ 1) :
    regularizedZeta s = (s - 1) * riemannZeta s := by
  simp [regularizedZeta, hs]

theorem regularizedZeta_analytic (s : ℂ) : AnalyticAt ℂ regularizedZeta s := by
  have hoff (z : ℂ) (hz : z ≠ 1) : AnalyticAt ℂ regularizedZeta z := by
    have he : regularizedZeta =ᶠ[𝓝 z] (fun w => (w - 1) * riemannZeta w) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact regularizedZeta_eq w hw
    exact ((analyticAt_id.sub analyticAt_const).mul (analyticOn_riemannZeta z hz)).congr he.symm
  by_cases hs : s = 1
  · subst s
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hoff z hz).differentiableAt
    · exact continuousAt_update_same.mpr riemannZeta_residue_one
  · exact hoff s hs

theorem regularizedZeta_ne_zero_right (s : ℂ) (hs : 1 ≤ s.re) : regularizedZeta s ≠ 0 := by
  by_cases he : s = 1
  · simp [he]
  · rw [regularizedZeta_eq s he]
    exact mul_ne_zero (sub_ne_zero.mpr he) (riemannZeta_ne_zero_of_one_le_re hs)

theorem regularizedZeta_logDeriv (s : ℂ) (hs : 1 < s.re) :
    logDeriv regularizedZeta s = (s - 1)⁻¹ + logDeriv riemannZeta s := by
  have hne : s ≠ 1 := by intro he; simp [he] at hs
  have he : regularizedZeta =ᶠ[𝓝 s] ((fun z : ℂ => z - 1) * riemannZeta) := by
    filter_upwards [isOpen_ne.mem_nhds hne] with z hz
    exact regularizedZeta_eq z hz
  rw [(logDeriv_congr_nhds he).self_of_nhds,
    logDeriv_mul (f := fun z : ℂ => z - 1) (g := riemannZeta) s
      (sub_ne_zero.mpr hne) (riemannZeta_ne_zero_of_one_le_re hs.le)
      (differentiableAt_id.sub_const _) (differentiableAt_riemannZeta hne)]
  simp [logDeriv_apply]

theorem regularizedZeta_norm_bound (s : ℂ) (hs : 1 / 4 ≤ s.re) :
    ‖regularizedZeta s‖ ≤ ‖s - 1‖ + 1 + 4 * ‖s - 1‖ * ‖s‖ := by
  by_cases he : s = 1
  · simp [he]
  · have hdomain : s ∈ zetaAbelContinuationDomain := ⟨he, by
      change (1 / 10 : ℝ) < s.re
      linarith⟩
    have hb := norm_zetaAbelContinuationFormula_le s hdomain
    rw [← riemannZeta_eq_zetaAbelContinuationFormula s hdomain] at hb
    rw [regularizedZeta_eq s he, norm_mul]
    have hn : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    have hsr : 0 < s.re := by linarith
    have hc : ‖s‖ / s.re ≤ 4 * ‖s‖ := by
      apply (div_le_iff₀ hsr).mpr
      nlinarith [norm_nonneg s]
    have hm := mul_le_mul_of_nonneg_left hb (norm_nonneg (s - 1))
    rw [one_div, norm_inv, mul_add, mul_add, mul_one, mul_inv_cancel₀ hn.ne'] at hm
    nlinarith [mul_le_mul_of_nonneg_left hc (norm_nonneg (s - 1))]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ZetaDiskBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Metric Set

theorem riemannZeta_lower_re_two (s : ℂ) (hs : s.re = 2) :
    1 / 3 ≤ ‖riemannZeta s‖ := by
  let f : ℕ → ℂ := fun n => (ArithmeticFunction.moebius n : ℂ)
  have hf (n : ℕ) (_hn : n ≠ 0) : ‖f n‖ ≤ 1 := by
    dsimp [f]
    norm_cast
    exact ArithmeticFunction.abs_moebius_le_one
  have hb := lSeries_norm_bound_re_two f hf s hs
  have he : riemannZeta s * LSeries f s = 1 := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta (by rw [hs]; norm_num)]
    exact ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius (by rw [hs]; norm_num)
  have hn := congrArg norm he
  rw [norm_mul, norm_one] at hn
  have hpi : Real.pi ^ 2 / 6 ≤ 3 := by
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hm := mul_le_mul_of_nonneg_left (hb.trans hpi) (norm_nonneg (riemannZeta s))
  rw [hn] at hm
  linarith

theorem regularizedZeta_lower_center (t : ℝ) :
    1 / 3 ≤ ‖regularizedZeta (characterZeroCenter t)‖ := by
  have hne : characterZeroCenter t ≠ 1 := by
    intro he
    have hh := congrArg Complex.re he
    simp at hh
  have hlo := riemannZeta_lower_re_two (characterZeroCenter t) (characterZeroCenter_re t)
  have hnorm : 1 ≤ ‖characterZeroCenter t - 1‖ := by
    have hh := Complex.re_le_norm (characterZeroCenter t - 1)
    norm_num only [Complex.sub_re, characterZeroCenter_re, Complex.one_re, Nat.reduceSub,
      show (2 : ℝ) - 1 = 1 by norm_num] at hh
    exact hh
  rw [regularizedZeta_eq _ hne, norm_mul]
  nlinarith [norm_nonneg (riemannZeta (characterZeroCenter t))]

theorem regularizedZeta_disk_bound (t : ℝ) (z : ℂ)
    (hz : z ∈ closedBall (characterZeroCenter t) (7 / 4 : ℝ)) :
    ‖regularizedZeta z‖ ≤ 32 * (|t| + 2) ^ 2 := by
  have hbound := regularizedZeta_norm_bound z (character_disk_re t z hz)
  have hn := character_disk_norm t z hz
  have hsub : ‖z - 1‖ ≤ |t| + 5 := by
    have hh := norm_sub_le z 1
    rw [norm_one] at hh
    linarith
  have hprod : ‖z - 1‖ * ‖z‖ ≤ (|t| + 5) * (|t| + 4) :=
    mul_le_mul hsub hn (norm_nonneg _) (by positivity)
  nlinarith [abs_nonneg t, sq_nonneg t]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ZetaDiskZeros.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter Metric Set MeromorphicOn
open scoped Classical BigOperators

noncomputable def zetaAtHeight (t : ℝ) (w : ℂ) : ℂ :=
  regularizedZeta (w + characterZeroCenter t)

theorem zetaAtHeight_analytic (t : ℝ) (w : ℂ) : AnalyticAt ℂ (zetaAtHeight t) w :=
  (regularizedZeta_analytic _).comp (analyticAt_id.add analyticAt_const)

theorem zetaAtHeight_lower_zero (t : ℝ) : 1 / 3 ≤ ‖zetaAtHeight t 0‖ := by
  simpa [zetaAtHeight] using regularizedZeta_lower_center t

theorem zetaAtHeight_order_ne_top (t : ℝ) (w : ℂ) :
    analyticOrderAt (zetaAtHeight t) w ≠ ⊤ := by
  intro he
  have hz := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero w (zetaAtHeight_analytic t)).mp he
  have hl := zetaAtHeight_lower_zero t
  rw [hz] at hl
  norm_num at hl

noncomputable def zetaDiskDivisor (t : ℝ) :=
  divisor (zetaAtHeight t) (closedBall 0 (3 / 2 : ℝ))

noncomputable def zetaDiskZeros (t : ℝ) : Finset ℂ :=
  ((zetaDiskDivisor t).finiteSupport (isCompact_closedBall 0 (3 / 2 : ℝ))).toFinset

theorem zetaDiskDivisor_eq (t : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 3 / 2) :
    zetaDiskDivisor t w = (analyticOrderNatAt (zetaAtHeight t) w : ℤ) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (zetaAtHeight_order_ne_top t w)
  rw [zetaDiskDivisor, AnalyticOnNhd.divisor_apply
    (fun z _ => zetaAtHeight_analytic t z) (by simpa using hw)]
  simp [analyticOrderNatAt, ← hn]

theorem mem_zetaDiskZeros (t : ℝ) (w : ℂ) :
    w ∈ zetaDiskZeros t ↔ ‖w‖ ≤ 3 / 2 ∧ zetaAtHeight t w = 0 := by
  change w ∈ ((zetaDiskDivisor t).finiteSupport (isCompact_closedBall _ _)).toFinset ↔ _
  rw [Set.Finite.mem_toFinset]
  change zetaDiskDivisor t w ≠ 0 ↔ _
  have hord : analyticOrderNatAt (zetaAtHeight t) w ≠ 0 ↔ zetaAtHeight t w = 0 := by
    have hh := (zetaAtHeight_analytic t w).analyticOrderAt_ne_zero
    rw [← Nat.cast_analyticOrderNatAt (zetaAtHeight_order_ne_top t w)] at hh
    simpa only [Nat.cast_ne_zero] using hh
  constructor
  · intro hn
    have hw : ‖w‖ ≤ 3 / 2 := by
      simpa using (zetaDiskDivisor t).supportWithinDomain hn
    exact ⟨hw, hord.mp (by simpa only [zetaDiskDivisor_eq t w hw, Int.natCast_ne_zero] using hn)⟩
  · rintro ⟨hw, hz⟩
    rw [zetaDiskDivisor_eq t w hw, Int.natCast_ne_zero]
    exact hord.mpr hz

theorem zetaAtHeight_disk_bound (t : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 7 / 4) :
    ‖zetaAtHeight t w‖ ≤ 32 * (|t| + 2) ^ 2 := by
  apply regularizedZeta_disk_bound
  simpa [dist_eq_norm] using hw

theorem zetaDiskZeros_mass_bound (t : ℝ) :
    (∑ w ∈ zetaDiskZeros t, (analyticOrderNatAt (zetaAtHeight t) w : ℝ)) ≤
      Real.log (96 * (|t| + 2) ^ 2) / Real.log (7 / 6) := by
  let M := 32 * (|t| + 2) ^ 2
  have hM : 1 ≤ M := by dsimp [M]; nlinarith [abs_nonneg t, sq_nonneg (|t| + 2)]
  have hlo := zetaAtHeight_lower_zero t
  have hne : zetaAtHeight t 0 ≠ 0 := by intro he; rw [he, norm_zero] at hlo; linarith
  have ha : AnalyticOnNhd ℂ (zetaAtHeight t) (closedBall 0 |(7 / 4 : ℝ)|) :=
    fun z _ => zetaAtHeight_analytic t z
  have hj := ha.sum_divisor_le (r := (3 / 2 : ℝ)) (R := (7 / 4 : ℝ))
    (by norm_num) (by norm_num) hM hne (fun z hz =>
      zetaAtHeight_disk_bound t z (by
        simpa only [mem_closedBall, dist_zero_right, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 4)]
          using sphere_subset_closedBall hz))
  have hratio : M / ‖zetaAtHeight t 0‖ ≤ 3 * M := by
    apply (div_le_iff₀ (by linarith : 0 < ‖zetaAtHeight t 0‖)).mpr
    nlinarith
  have hlog := Real.log_le_log (div_pos (by linarith : 0 < M) (norm_pos_iff.mpr hne)) hratio
  have hlogp : 0 < Real.log (7 / 6 : ℝ) := Real.log_pos (by norm_num)
  have hmass : (∑ w ∈ zetaDiskZeros t, (analyticOrderNatAt (zetaAtHeight t) w : ℝ)) =
      ((∑ᶠ w, zetaDiskDivisor t w : ℤ) : ℝ) := by
    rw [finsum_eq_sum_of_support_subset (s := zetaDiskZeros t) _ (by
      intro w hw
      exact ((zetaDiskDivisor t).finiteSupport (isCompact_closedBall _ _)).mem_toFinset.mpr hw),
      Int.cast_sum]
    apply Finset.sum_congr rfl
    intro w hw
    rw [zetaDiskDivisor_eq t w ((mem_zetaDiskZeros t w).mp hw).1]
    simp
  rw [hmass]
  change ((∑ᶠ w, divisor (zetaAtHeight t) (closedBall 0 (3 / 2 : ℝ)) w : ℤ) : ℝ) ≤ _
  rw [show |(3 / 2 : ℝ)| = 3 / 2 by norm_num,
    show (7 / 4 : ℝ) / (3 / 2) = 7 / 6 by norm_num] at hj
  apply hj.trans
  convert div_le_div_of_nonneg_right hlog hlogp.le using 1
  dsimp [M]
  congr 2
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ZetaDiskQuotient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Metric Set
open scoped BigOperators

theorem zeta_disk_quotient_exists (t : ℝ) :
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧
      (∀ z, zetaAtHeight t z = finiteZeroPolynomial (zetaAtHeight t) (zetaDiskZeros t) z * g z) ∧
      (∀ z ∈ closedBall 0 (3 / 2 : ℝ), g z ≠ 0) := by
  obtain ⟨g, hg, he, hne⟩ := remove_finite_analytic_zeros (zetaAtHeight t)
    (zetaAtHeight_analytic t) (zetaAtHeight_order_ne_top t) (zetaDiskZeros t)
  refine ⟨g, hg, he, ?_⟩
  intro z hz
  by_cases hS : z ∈ zetaDiskZeros t
  · exact hne z hS
  · intro hzero
    apply hS
    apply (mem_zetaDiskZeros t z).mpr
    exact ⟨by simpa using hz, by rw [he, hzero, mul_zero]⟩

theorem zeta_disk_quotient_bound (t M : ℝ) (hM : 32 * (|t| + 2) ^ 2 ≤ M)
    (g : ℂ → ℂ) (hg : ∀ z, AnalyticAt ℂ g z)
    (he : ∀ z, zetaAtHeight t z = finiteZeroPolynomial (zetaAtHeight t) (zetaDiskZeros t) z * g z)
    (z : ℂ) (hz : ‖z‖ ≤ 7 / 4) :
    ‖g z‖ ≤ M * 4 ^ (∑ w ∈ zetaDiskZeros t, analyticOrderNatAt (zetaAtHeight t) w) := by
  let N := ∑ w ∈ zetaDiskZeros t, analyticOrderNatAt (zetaAtHeight t) w
  have hb : ∀ u ∈ sphere (0 : ℂ) (7 / 4), ‖g u‖ ≤ M * 4 ^ N := by
    intro u hu
    have hnu : ‖u‖ = 7 / 4 := by simpa using hu
    have hp : (1 / 4 : ℝ) ^ N ≤ ‖finiteZeroPolynomial (zetaAtHeight t) (zetaDiskZeros t) u‖ := by
      apply finiteZeroPolynomial_norm_ge _ _ _ _ (by norm_num)
      intro w hw
      have hnw := ((mem_zetaDiskZeros t w).mp hw).1
      have htri := norm_le_norm_sub_add u w
      linarith
    have hm := (zetaAtHeight_disk_bound t u hnu.le).trans hM
    rw [he, norm_mul] at hm
    have hprod := (mul_le_mul_of_nonneg_right hp (norm_nonneg (g u))).trans hm
    have hh := (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 1 / 4) N)).mpr
      (by simpa only [mul_comm] using hprod)
    simpa only [one_div, inv_pow, div_inv_eq_mul] using hh
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) (7 / 4)) isBounded_ball
  · exact DiffContOnCl.mk_ball (fun u _ => (hg u).differentiableAt.differentiableWithinAt)
      (fun u _ => (hg u).continuousAt.continuousWithinAt)
  · rw [frontier_ball (0 : ℂ) (by norm_num : (7 / 4 : ℝ) ≠ 0)]
    exact hb
  · simpa [closure_ball (0 : ℂ) (by norm_num : (7 / 4 : ℝ) ≠ 0)] using hz

theorem zeta_disk_quotient_log_bound (t M : ℝ) (hM : 32 * (|t| + 2) ^ 2 ≤ M)
    (g : ℂ → ℂ) (hg : ∀ z, AnalyticAt ℂ g z)
    (he : ∀ z, zetaAtHeight t z = finiteZeroPolynomial (zetaAtHeight t) (zetaDiskZeros t) z * g z)
    (hne : ∀ z ∈ closedBall 0 (3 / 2 : ℝ), g z ≠ 0)
    (z : ℂ) (hz : ‖z‖ ≤ 3 / 2) :
    Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ Real.log (3 * M) +
      (∑ w ∈ zetaDiskZeros t, (analyticOrderNatAt (zetaAtHeight t) w : ℝ)) * Real.log 6 := by
  let N := ∑ w ∈ zetaDiskZeros t, analyticOrderNatAt (zetaAtHeight t) w
  have hMp : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hgc : 0 < ‖g 0‖ := norm_pos_iff.mpr (hne 0 (mem_closedBall_self (by norm_num)))
  have hp : ‖finiteZeroPolynomial (zetaAtHeight t) (zetaDiskZeros t) 0‖ ≤ (3 / 2 : ℝ) ^ N := by
    apply finiteZeroPolynomial_norm_le _ _ _ _ (by norm_num)
    intro w hw
    simpa only [zero_sub, norm_neg] using ((mem_zetaDiskZeros t w).mp hw).1
  have hlo : (1 / 3 : ℝ) ≤ (3 / 2 : ℝ) ^ N * ‖g 0‖ := by
    have hh := zetaAtHeight_lower_zero t
    rw [he, norm_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  have hpow : (4 : ℝ) ^ N * (3 / 2 : ℝ) ^ N = 6 ^ N := by rw [← mul_pow]; norm_num
  have hm : M * 4 ^ N ≤ 3 * M * 6 ^ N * ‖g 0‖ := by
    calc
      _ = (3 * M * 4 ^ N) * (1 / 3) := by ring
      _ ≤ (3 * M * 4 ^ N) * ((3 / 2) ^ N * ‖g 0‖) :=
        mul_le_mul_of_nonneg_left hlo (by positivity)
      _ = 3 * M * (4 ^ N * (3 / 2) ^ N) * ‖g 0‖ := by ring
      _ = _ := by rw [hpow]
  have hu := zeta_disk_quotient_bound t M hM g hg he z (by linarith)
  have hratio : ‖g z‖ / ‖g 0‖ ≤ 3 * M * 6 ^ N := (div_le_iff₀ hgc).mpr (hu.trans hm)
  have hgz : 0 < ‖g z‖ := norm_pos_iff.mpr (hne z (by simpa using hz))
  rw [← Real.log_div hgz.ne' hgc.ne']
  apply (Real.log_le_log (div_pos hgz hgc) hratio).trans_eq
  rw [Real.log_mul (by positivity : 3 * M ≠ 0) (by positivity : (6 : ℝ) ^ N ≠ 0), Real.log_pow]
  simp only [N, Nat.cast_sum]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ZetaLocalLogDerivative.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Metric Set
open scoped BigOperators

theorem zetaAtHeight_zero_left (t : ℝ) (z : ℂ) (hz : zetaAtHeight t z = 0) : z.re < -1 := by
  have hn : ¬ 1 ≤ (z + characterZeroCenter t).re := by
    intro h
    exact regularizedZeta_ne_zero_right _ h hz
  simp only [Complex.add_re, characterZeroCenter_re] at hn
  linarith

theorem zetaAtHeight_logDeriv_lower (t σ : ℝ) (hσ : 1 < σ) (hσ2 : σ ≤ 2) :
    -(logDeriv (zetaAtHeight t) ((σ - 2 : ℝ) : ℂ)).re ≤
      48 * (Real.log (96 * (|t| + 2) ^ 2) +
        (Real.log (96 * (|t| + 2) ^ 2) / Real.log (7 / 6)) * Real.log 6 + 1) := by
  obtain ⟨g, hg, he, hne⟩ := zeta_disk_quotient_exists t
  let M := 32 * (|t| + 2) ^ 2
  let N := ∑ z ∈ zetaDiskZeros t, (analyticOrderNatAt (zetaAtHeight t) z : ℝ)
  let A := Real.log (3 * M) + N * Real.log 6 + 1
  let w : ℂ := ((σ - 2 : ℝ) : ℂ)
  have hM : 1 ≤ M := by dsimp [M]; nlinarith [abs_nonneg t, sq_nonneg (|t| + 2)]
  have hA : 0 < A := by
    have hl : 0 ≤ Real.log (3 * M) := Real.log_nonneg (by linarith)
    have hl6 : 0 ≤ Real.log (6 : ℝ) := Real.log_nonneg (by norm_num)
    have hN : 0 ≤ N := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    dsimp [A]
    positivity
  have hw : ‖w‖ ≤ 1 := by
    change ‖((σ - 2 : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hgb := logDeriv_norm_le_small_disk g A hA (fun z _ => hg z)
    (fun z hz => hne z (ball_subset_closedBall hz)) (fun z hz => ?_) w hw
  · have hwball : w ∈ closedBall 0 (3 / 2 : ℝ) := by
      simpa using hw.trans (by norm_num : (1 : ℝ) ≤ 3 / 2)
    have hfne : zetaAtHeight t w ≠ 0 := by
      apply regularizedZeta_ne_zero_right
      simp only [w, Complex.add_re, Complex.ofReal_re, characterZeroCenter_re]
      linarith
    have hwS : w ∉ zetaDiskZeros t := fun hh => hfne ((mem_zetaDiskZeros t w).mp hh).2
    have hsplit : logDeriv (zetaAtHeight t) w =
        (∑ z ∈ zetaDiskZeros t, (analyticOrderNatAt (zetaAtHeight t) z : ℂ) / (w - z)) +
          logDeriv g w := by
      have hfun := funext he
      conv_lhs => rw [hfun]
      rw [logDeriv_fun_mul w (finiteZeroPolynomial_ne_zero _ _ w hwS) (hne w hwball)
        (finiteZeroPolynomial_analytic _ _ w).differentiableAt (hg w).differentiableAt,
        finiteZeroPolynomial_logDeriv _ _ w hwS]
    have hsum : 0 ≤ (∑ z ∈ zetaDiskZeros t,
        (analyticOrderNatAt (zetaAtHeight t) z : ℂ) / (w - z)).re := by
      rw [Complex.re_sum]
      apply Finset.sum_nonneg
      intro z hz
      have hzleft := zetaAtHeight_zero_left t z ((mem_zetaDiskZeros t z).mp hz).2
      have hd : 0 ≤ (w - z).re := by
        simp only [Complex.sub_re, w, Complex.ofReal_re]
        linarith
      rw [div_eq_mul_inv, Complex.mul_re]
      simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (by
        rw [Complex.inv_re]
        exact div_nonneg hd (Complex.normSq_nonneg _))
    have hre := Complex.re_le_norm (-logDeriv g w)
    rw [Complex.neg_re, norm_neg] at hre
    have hmass := zetaDiskZeros_mass_bound t
    have hprod := mul_le_mul_of_nonneg_right hmass (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6))
    have hlog : Real.log (3 * M) = Real.log (96 * (|t| + 2) ^ 2) := by
      congr 1
      dsimp [M]
      ring
    rw [hsplit, Complex.add_re]
    dsimp only [A, N] at hgb
    rw [hlog] at hgb
    linarith
  · exact (zeta_disk_quotient_log_bound t M le_rfl g hg he hne z
      (by simpa using (mem_ball_iff_norm.mp hz).le)).trans (by dsimp [A, N]; linarith)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/VonMangoldtLogarithmicBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem regularizedZeta_logDeriv_lower (s : ℂ) (hs : 1 < s.re) (hs2 : s.re ≤ 2) :
    -(logDeriv regularizedZeta s).re ≤
      48 * (Real.log (96 * (|s.im| + 2) ^ 2) +
        (Real.log (96 * (|s.im| + 2) ^ 2) / Real.log (7 / 6)) * Real.log 6 + 1) := by
  have hh := zetaAtHeight_logDeriv_lower s.im s.re hs hs2
  have hcomp : logDeriv (zetaAtHeight s.im) ((s.re - 2 : ℝ) : ℂ) =
      logDeriv regularizedZeta s := by
    change logDeriv (regularizedZeta ∘ (fun z : ℂ => z + characterZeroCenter s.im)) _ = _
    rw [logDeriv_comp (g := fun z : ℂ => z + characterZeroCenter s.im)
      (regularizedZeta_analytic _).differentiableAt
      (differentiableAt_id.add_const _)]
    have he : ((s.re - 2 : ℝ) : ℂ) + characterZeroCenter s.im = s := by
      apply Complex.ext <;> simp [characterZeroCenter]
    convert congrArg (logDeriv regularizedZeta) he using 1
    simp
  rwa [hcomp] at hh

theorem exists_regularizedZeta_log_bound : ∃ C : ℝ, 0 < C ∧
    ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
      -(logDeriv regularizedZeta s).re ≤ C * Real.log (|s.im| + 2) := by
  let D := 1 + Real.log 6 / Real.log (7 / 6 : ℝ)
  let E := Real.log 96 / Real.log 2 + 2
  have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h6 : 0 < Real.log (6 : ℝ) := Real.log_pos (by norm_num)
  have h76 : 0 < Real.log (7 / 6 : ℝ) := Real.log_pos (by norm_num)
  have h96 : 0 < Real.log (96 : ℝ) := Real.log_pos (by norm_num)
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨48 * (D * E + 1 / Real.log 2), by positivity, ?_⟩
  intro s hs hs2
  let L := Real.log (|s.im| + 2)
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num)
    (show (2 : ℝ) ≤ |s.im| + 2 by linarith [abs_nonneg s.im])
  have hone : 1 ≤ (1 / Real.log 2) * L := by
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀ h2).mpr (by simpa using hL)
  have hconst : Real.log 96 ≤ (Real.log 96 / Real.log 2) * L := by
    have hh := mul_le_mul_of_nonneg_left hone h96.le
    convert hh using 1 <;> ring
  have hlog : Real.log (96 * (|s.im| + 2) ^ 2) = Real.log 96 + 2 * L := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    rfl
  have he : Real.log (96 * (|s.im| + 2) ^ 2) ≤ E * L := by
    rw [hlog]
    dsimp [E]
    nlinarith
  have hh := regularizedZeta_logDeriv_lower s hs hs2
  have hm := mul_le_mul_of_nonneg_left he hD.le
  have hform : Real.log (96 * (|s.im| + 2) ^ 2) +
      (Real.log (96 * (|s.im| + 2) ^ 2) / Real.log (7 / 6)) * Real.log 6 =
        D * Real.log (96 * (|s.im| + 2) ^ 2) := by dsimp [D]; ring
  rw [hform] at hh
  change _ ≤ 48 * (D * E + 1 / Real.log 2) * L
  nlinarith

theorem exists_vonMangoldt_logarithmic_upper : ∃ C : ℝ, 0 < C ∧
    ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
      (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s).re ≤
        realZeroKernel (s.re - 1) s.im + C * Real.log (|s.im| + 2) := by
  obtain ⟨C, hC, hb⟩ := exists_regularizedZeta_log_bound
  refine ⟨C, hC, ?_⟩
  intro s hs hs2
  have hh := hb s hs hs2
  rw [regularizedZeta_logDeriv s hs, Complex.add_re] at hh
  have he := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  change LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s = _ at he
  rw [he, neg_div, Complex.neg_re]
  have hk : ((s - 1)⁻¹).re = realZeroKernel (s.re - 1) s.im := by
    simpa using realZeroKernel_complex_sub s 1
  rw [hk] at hh
  simp only [logDeriv_apply] at hh
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ZetaLocalFactorBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Metric Set
open scoped BigOperators

theorem zeta_local_log_budget : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
    352 * (Real.log (96 * (|t| + 2) ^ 2) +
      (Real.log (96 * (|t| + 2) ^ 2) / Real.log (7 / 6)) * Real.log 6 + 1) ≤
        C * Real.log (|t| + 2) := by
  let D := 1 + Real.log 6 / Real.log (7 / 6 : ℝ)
  let E := Real.log 96 / Real.log 2 + 2
  have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h6 : 0 < Real.log (6 : ℝ) := Real.log_pos (by norm_num)
  have h76 : 0 < Real.log (7 / 6 : ℝ) := Real.log_pos (by norm_num)
  have h96 : 0 < Real.log (96 : ℝ) := Real.log_pos (by norm_num)
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨352 * (D * E + 1 / Real.log 2), by positivity, ?_⟩
  intro t
  let L := Real.log (|t| + 2)
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num)
    (show (2 : ℝ) ≤ |t| + 2 by linarith [abs_nonneg t])
  have hone : 1 ≤ (1 / Real.log 2) * L := by
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀ h2).mpr (by simpa using hL)
  have hconst : Real.log 96 ≤ (Real.log 96 / Real.log 2) * L := by
    have hh := mul_le_mul_of_nonneg_left hone h96.le
    convert hh using 1 <;> ring
  have hlog : Real.log (96 * (|t| + 2) ^ 2) = Real.log 96 + 2 * L := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    rfl
  have he : Real.log (96 * (|t| + 2) ^ 2) ≤ E * L := by
    rw [hlog]
    dsimp [E]
    nlinarith
  have hm := mul_le_mul_of_nonneg_left he hD.le
  have hform : Real.log (96 * (|t| + 2) ^ 2) +
      (Real.log (96 * (|t| + 2) ^ 2) / Real.log (7 / 6)) * Real.log 6 =
        D * Real.log (96 * (|t| + 2) ^ 2) := by dsimp [D]; ring
  rw [hform]
  change _ ≤ 352 * (D * E + 1 / Real.log 2) * L
  nlinarith

theorem zeta_local_factor_bound : ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (w : ℂ),
    ‖w‖ ≤ 5 / 4 → zetaAtHeight t w ≠ 0 →
    ‖logDeriv (zetaAtHeight t) w -
      ∑ z ∈ zetaDiskZeros t, (analyticOrderNatAt (zetaAtHeight t) z : ℂ) / (w - z)‖ ≤
        C * Real.log (|t| + 2) := by
  obtain ⟨C, hC, hbudget⟩ := zeta_local_log_budget
  refine ⟨C, hC, ?_⟩
  intro t w hw hfne
  obtain ⟨g, hg, he, hne⟩ := zeta_disk_quotient_exists t
  let M := 32 * (|t| + 2) ^ 2
  let N := ∑ z ∈ zetaDiskZeros t, (analyticOrderNatAt (zetaAtHeight t) z : ℝ)
  let A := Real.log (3 * M) + N * Real.log 6 + 1
  have hA : 0 < A := by
    have hM : 1 ≤ M := by dsimp [M]; nlinarith [abs_nonneg t, sq_nonneg (|t| + 2)]
    have hl : 0 ≤ Real.log (3 * M) := Real.log_nonneg (by linarith)
    have hl6 : 0 ≤ Real.log (6 : ℝ) := Real.log_nonneg (by norm_num)
    have hN : 0 ≤ N := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    dsimp [A]
    positivity
  have hgb := logDeriv_norm_le_five_quarters_disk g A hA (fun z _ => hg z)
    (fun z hz => hne z (ball_subset_closedBall hz)) (fun z hz => ?_) w hw
  · have hwball : w ∈ closedBall 0 (3 / 2 : ℝ) := by
      simpa using hw.trans (by norm_num : (5 / 4 : ℝ) ≤ 3 / 2)
    have hwS : w ∉ zetaDiskZeros t := fun hh => hfne ((mem_zetaDiskZeros t w).mp hh).2
    have hsplit : logDeriv (zetaAtHeight t) w =
        (∑ z ∈ zetaDiskZeros t, (analyticOrderNatAt (zetaAtHeight t) z : ℂ) / (w - z)) +
          logDeriv g w := by
      have hfun := funext he
      conv_lhs => rw [hfun]
      rw [logDeriv_fun_mul w (finiteZeroPolynomial_ne_zero _ _ w hwS) (hne w hwball)
        (finiteZeroPolynomial_analytic _ _ w).differentiableAt (hg w).differentiableAt,
        finiteZeroPolynomial_logDeriv _ _ w hwS]
    rw [hsplit, add_sub_cancel_left]
    have hmass := zetaDiskZeros_mass_bound t
    have hprod := mul_le_mul_of_nonneg_right hmass (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6))
    have hlog : Real.log (3 * M) = Real.log (96 * (|t| + 2) ^ 2) := by
      congr 1
      dsimp [M]
      ring
    apply hgb.trans
    apply le_trans _ (hbudget t)
    dsimp [A, N]
    rw [hlog]
    linarith
  · exact (zeta_disk_quotient_log_bound t M le_rfl g hg he hne z
      (by simpa using (mem_ball_iff_norm.mp hz).le)).trans (by dsimp [A, N]; linarith)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ZetaNearZeroBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Metric Set
open scoped BigOperators

theorem zetaAtHeight_logDeriv_translate (t : ℝ) (w : ℂ) :
    logDeriv (zetaAtHeight t) w = logDeriv regularizedZeta (w + characterZeroCenter t) := by
  change logDeriv (regularizedZeta ∘ (fun z : ℂ => z + characterZeroCenter t)) w = _
  rw [logDeriv_comp (g := fun z : ℂ => z + characterZeroCenter t)
    (regularizedZeta_analytic _).differentiableAt (differentiableAt_id.add_const _)]
  simp

theorem regularizedZeta_zero_re_lt_one (ρ : ℂ) (hρ : regularizedZeta ρ = 0) : ρ.re < 1 := by
  by_contra h
  exact regularizedZeta_ne_zero_right ρ (le_of_not_gt h) hρ

theorem zeta_near_zero_gap_bound : ∃ C : ℝ, 0 < C ∧ ∀ (ρ : ℂ),
    regularizedZeta ρ = 0 → 1 / 2 ≤ ρ.re → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      1 / (σ - ρ.re) ≤
        (logDeriv regularizedZeta ((σ : ℂ) + (ρ.im : ℂ) * I)).re +
          C * Real.log (|ρ.im| + 2) := by
  obtain ⟨C, hC, hbound⟩ := zeta_local_factor_bound
  refine ⟨C, hC, ?_⟩
  intro ρ hρ hρhalf σ hσ hσ2
  have hρ1 := regularizedZeta_zero_re_lt_one ρ hρ
  let t := ρ.im
  let w : ℂ := ((σ - 2 : ℝ) : ℂ)
  let z : ℂ := ρ - characterZeroCenter t
  have hzval : z = ((ρ.re - 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [z, t, characterZeroCenter]
  have hz : z ∈ zetaDiskZeros t := by
    apply (mem_zetaDiskZeros t z).mpr
    refine ⟨?_, ?_⟩
    · rw [hzval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    · simpa only [zetaAtHeight, z, sub_add_cancel] using hρ
  have hw : ‖w‖ ≤ 5 / 4 := by
    rw [show w = ((σ - 2 : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    linarith
  have hwne : zetaAtHeight t w ≠ 0 := by
    apply regularizedZeta_ne_zero_right
    simp only [w, Complex.add_re, Complex.ofReal_re, characterZeroCenter_re]
    linarith
  have hb := hbound t w hw hwne
  have hnonneg (v : ℂ) (hv : v ∈ zetaDiskZeros t) :
      0 ≤ ((analyticOrderNatAt (zetaAtHeight t) v : ℂ) / (w - v)).re := by
    have hvre := zetaAtHeight_zero_left t v ((mem_zetaDiskZeros t v).mp hv).2
    rw [div_eq_mul_inv, Complex.mul_re]
    simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    apply mul_nonneg (Nat.cast_nonneg _)
    rw [Complex.inv_re]
    apply div_nonneg _ (Complex.normSq_nonneg _)
    simp only [Complex.sub_re, w, Complex.ofReal_re]
    linarith
  have hsingle := Finset.single_le_sum hnonneg hz
  have hord : 1 ≤ analyticOrderNatAt (zetaAtHeight t) z := by
    have he := (zetaAtHeight_analytic t z).analyticOrderAt_ne_zero.mpr
      ((mem_zetaDiskZeros t z).mp hz).2
    rw [← Nat.cast_analyticOrderNatAt (zetaAtHeight_order_ne_top t z)] at he
    have hn : analyticOrderNatAt (zetaAtHeight t) z ≠ 0 := by simpa using he
    omega
  have hdiff : w - z = ((σ - ρ.re : ℝ) : ℂ) := by
    rw [hzval]
    simp only [w]
    push_cast
    ring
  have hterm : ((analyticOrderNatAt (zetaAtHeight t) z : ℂ) / (w - z)).re =
      (analyticOrderNatAt (zetaAtHeight t) z : ℝ) / (σ - ρ.re) := by
    rw [hdiff]
    exact (Complex.ofReal_div _ _).symm ▸ rfl
  rw [hterm] at hsingle
  have hone : 1 / (σ - ρ.re) ≤ (analyticOrderNatAt (zetaAtHeight t) z : ℝ) / (σ - ρ.re) := by
    apply div_le_div_of_nonneg_right _ (by linarith)
    exact_mod_cast hord
  have herr := Complex.re_le_norm
    (-(logDeriv (zetaAtHeight t) w -
      ∑ v ∈ zetaDiskZeros t, (analyticOrderNatAt (zetaAtHeight t) v : ℂ) / (w - v)))
  rw [norm_neg, Complex.neg_re, Complex.sub_re, Complex.re_sum] at herr
  have htranslate : w + characterZeroCenter t = (σ : ℂ) + (ρ.im : ℂ) * I := by
    apply Complex.ext <;> simp [w, t, characterZeroCenter]
  rw [zetaAtHeight_logDeriv_translate, htranslate] at herr
  rw [zetaAtHeight_logDeriv_translate, htranslate] at hb
  dsimp only [t] at hb herr hsingle
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/UnsignedPrimeTail.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def unsignedPrimeTail (Q : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  if Q < n then unsignedPrimeTerm s n else 0

theorem unsignedPrimeTail_nonneg (Q : ℕ) (s : ℝ) (n : ℕ) :
    0 ≤ unsignedPrimeTail Q s n := by
  unfold unsignedPrimeTail
  split_ifs
  · exact unsignedPrimeTerm_nonneg s n
  · exact le_refl _

theorem unsignedPrimeTail_pointwise (Q : ℕ) (s : ℝ) (hQ : 0 < Q) (hs : 1 < s) (n : ℕ) :
    unsignedPrimeTail Q s n ≤
      (Q : ℝ) ^ (-(s - 1) / 2) * unsignedPrimeTerm ((s + 1) / 2) n := by
  by_cases hnQ : Q < n
  · rw [unsignedPrimeTail, ite_eq_left hnQ]
    by_cases hp : n.Prime
    · rw [unsignedPrimeTerm, unsignedPrimeTerm, ite_eq_left hp, ite_eq_left hp]
      have hn : (0 : ℝ) < n := by exact_mod_cast hp.pos
      have hq : (0 : ℝ) < Q := by exact_mod_cast hQ
      have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
      have ha : 0 ≤ (s - 1) / 2 := by linarith
      have hpow : (Q : ℝ) ^ ((s - 1) / 2) ≤ (n : ℝ) ^ ((s - 1) / 2) :=
        Real.rpow_le_rpow hq.le (by exact_mod_cast hnQ.le) ha
      have heq : s = (s + 1) / 2 + (s - 1) / 2 := by ring
      calc
        Real.log n / (n : ℝ) ^ s =
            (Real.log n / (n : ℝ) ^ ((s + 1) / 2)) / (n : ℝ) ^ ((s - 1) / 2) := by
          conv_lhs => rw [heq, Real.rpow_add hn]
          exact div_mul_eq_div_div _ _ _
        _ ≤ (Real.log n / (n : ℝ) ^ ((s + 1) / 2)) / (Q : ℝ) ^ ((s - 1) / 2) :=
          div_le_div_of_nonneg_left (div_nonneg hlog (Real.rpow_nonneg hn.le _))
            (Real.rpow_pos_of_pos hq _) hpow
        _ = _ := by
          rw [show -(s - 1) / 2 = -((s - 1) / 2) by ring, Real.rpow_neg hq.le]
          ring
    · simp only [unsignedPrimeTerm, ite_eq_right hp, mul_zero, le_refl]
  · rw [unsignedPrimeTail, ite_eq_right hnQ]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg Q) _) (unsignedPrimeTerm_nonneg _ n)

theorem exists_unsignedPrimeTail_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ) (s : ℝ), 0 < Q → 1 < s → s ≤ 2 →
      Summable (unsignedPrimeTail Q s) ∧
      (∑' n, unsignedPrimeTail Q s n) ≤
        (Q : ℝ) ^ (-(s - 1) / 2) * (2 / (s - 1) + C) := by
  obtain ⟨C, hC, hmass⟩ := exists_unsignedPrimeMass_error
  refine ⟨C, hC, ?_⟩
  intro Q s hQ hs hs2
  have hs0 : 1 < (s + 1) / 2 := by linarith
  have hs02 : (s + 1) / 2 ≤ 2 := by linarith
  obtain ⟨hm, hb⟩ := hmass ((s + 1) / 2) hs0 hs02
  have hmaj := hm.mul_left ((Q : ℝ) ^ (-(s - 1) / 2))
  have htail : Summable (unsignedPrimeTail Q s) :=
    Summable.of_nonneg_of_le (unsignedPrimeTail_nonneg Q s)
      (unsignedPrimeTail_pointwise Q s hQ hs) hmaj
  refine ⟨htail, ?_⟩
  have htotal : (∑' n, unsignedPrimeTerm ((s + 1) / 2) n) ≤ 2 / (s - 1) + C := by
    have hh := (abs_le.mp hb).2
    have hfrac : 1 / ((s + 1) / 2 - 1) = 2 / (s - 1) := by
      rw [show (s + 1) / 2 - 1 = (s - 1) / 2 by ring, div_div_eq_mul_div]
      norm_num
    rw [hfrac] at hh
    linarith
  have ht := htail.tsum_le_tsum (unsignedPrimeTail_pointwise Q s hQ hs) hmaj
  rw [hm.tsum_mul_left] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left htotal (Real.rpow_nonneg (Nat.cast_nonneg Q) _))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CompletedCharacterConjugation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter Set
open scoped ComplexConjugate Topology

theorem gammaReal_conjugate (s : ℂ) : Complex.Gammaℝ (conj s) = conj (Complex.Gammaℝ s) := by
  have hpi : (Real.pi : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_pos.ne
  simp only [Complex.Gammaℝ_def, map_mul]
  have hg : Complex.Gamma (conj s / 2) = conj (Complex.Gamma (s / 2)) := by
    simpa only [map_div₀, map_ofNat] using Complex.Gamma_conj (s / 2)
  rw [hg]
  have hh := Complex.cpow_conj (Real.pi : ℂ) (-s / 2) hpi
  simpa only [map_neg, map_div₀, map_ofNat, Complex.conj_ofReal] using
    congrArg (fun z : ℂ => z * conj (Complex.Gamma (s / 2))) hh

theorem character_even_inverse_iff {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (χ⁻¹).Even ↔ χ.Even := by
  change (χ⁻¹) (-1) = 1 ↔ χ (-1) = 1
  rw [← MulChar.star_eq_inv, MulChar.star_apply, RCLike.star_def]
  constructor
  · intro h
    have hh := congrArg conj h
    simpa only [Complex.conj_conj, map_one] using hh
  · intro h
    rw [h, map_one]

theorem PrimitiveComplexCharacter.gammaFactor_inverse_conj (χ : PrimitiveComplexCharacter) (s : ℂ) :
    DirichletCharacter.gammaFactor χ.inverse.character (conj s) =
      conj (DirichletCharacter.gammaFactor χ.character s) := by
  change DirichletCharacter.gammaFactor (χ.character⁻¹) (conj s) = _
  by_cases he : χ.character.Even
  · simp only [DirichletCharacter.gammaFactor, (character_even_inverse_iff χ.character).mpr he,
      he, ite_true, gammaReal_conjugate]
  · have hi : ¬(χ.character⁻¹).Even := fun h => he ((character_even_inverse_iff χ.character).mp h)
    simpa only [DirichletCharacter.gammaFactor, he, hi, ite_false, map_add, map_one] using
      gammaReal_conjugate (s + 1)

theorem PrimitiveComplexCharacter.gammaInverse_inverse_conj (χ : PrimitiveComplexCharacter) (s : ℂ) :
    χ.inverse.gammaInverse (conj s) = conj (χ.gammaInverse s) := by
  simp only [PrimitiveComplexCharacter.gammaInverse, χ.gammaFactor_inverse_conj, map_inv₀]

theorem PrimitiveComplexCharacter.completed_inverse_conj_right (χ : PrimitiveComplexCharacter)
    (s : ℂ) (hs : 0 < s.re) : χ.inverse.completed (conj s) = conj (χ.completed s) := by
  have hsne : s ≠ 0 := by
    intro h
    rw [h] at hs
    norm_num at hs
  have hscne : conj s ≠ 0 := by intro h; apply hsne; simpa using congrArg conj h
  apply mul_right_cancel₀ (χ.inverse.gammaInverse_ne_zero (conj s) (by simpa using hs))
  calc
    _ = χ.inverse.L (conj s) := (χ.inverse.L_eq_completed_mul (conj s) hscne).symm
    _ = conj (χ.L s) := by
      have he := congrFun χ.inverse_L_eq_conjugate (conj s)
      simpa only [Function.comp_apply, Complex.conj_conj] using he
    _ = _ := by
      rw [χ.L_eq_completed_mul s hsne, map_mul, χ.gammaInverse_inverse_conj]

theorem PrimitiveComplexCharacter.inverse_completed_eq_conjugate (χ : PrimitiveComplexCharacter) :
    χ.inverse.completed = conj ∘ χ.completed ∘ conj := by
  have hd : Differentiable ℂ (conj ∘ χ.completed ∘ conj) := by
    intro z
    simpa only [Complex.conj_conj] using (χ.completed_analytic (conj z)).differentiableAt.conj_conj
  have hg := hd.differentiableOn.analyticOnNhd isOpen_univ
  have hf : AnalyticOnNhd ℂ χ.inverse.completed univ := fun z _ => χ.inverse.completed_analytic z
  apply hf.eq_of_eventuallyEq hg (z₀ := (2 : ℂ))
  filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_re).mem_nhds
    (show (2 : ℂ) ∈ {w : ℂ | 0 < w.re} by norm_num)] with z hz
  simpa only [Function.comp_apply, Complex.conj_conj] using
    χ.completed_inverse_conj_right (conj z) (by simpa using hz)

theorem PrimitiveComplexCharacter.completed_logDeriv_self_reflection
    (χ : PrimitiveComplexCharacter) (s : ℂ) (hs : 1 ≤ s.re) :
    logDeriv χ.completed (1 - conj s) =
      -Complex.log (χ.modulus : ℂ) - conj (logDeriv χ.completed s) := by
  rw [χ.completed_logDeriv_reflection (conj s) (by simpa using hs),
    χ.inverse_completed_eq_conjugate, logDeriv_apply, deriv_conj_conj]
  simp only [Function.comp_apply, Complex.conj_conj, logDeriv_apply, map_div₀]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ComplexCharacterHadamard.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter
open scoped Topology BigOperators ComplexConjugate

noncomputable def characterRealZeroSum (χ : PrimitiveComplexCharacter) (s : ℂ) : ℝ :=
  ∑' i, ((s - (actualCharacterZeros χ).zeros i)⁻¹).re

theorem character_real_zero_summable (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : 1 < s.re) (hs2 : s.re ≤ 2) :
    Summable (fun i => ((s - (actualCharacterZeros χ).zeros i)⁻¹).re) := by
  let Z := actualCharacterZeros χ
  have hh := character_zero_inverse_square_summable χ
  let C := 8 + 4 * (s.re - 1)⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply Summable.of_nonneg_of_le
    (fun i => by rw [realZeroKernel_complex_sub]; exact realZeroKernel_nonneg (by linarith [(Z.in_strip i).2]))
    (fun i => ?_) (hh.mul_left (C * (1 + |s.im|) ^ 2))
  rw [realZeroKernel_complex_sub]
  calc
    _ ≤ C * ((1 + |s.im - (Z.zeros i).im|) ^ 2)⁻¹ :=
      real_zero_kernel_square_bound _ _ (s.re - 1) (by linarith)
        (by linarith [(Z.in_strip i).2]) (by linarith [(Z.in_strip i).1])
    _ ≤ C * ((1 + |s.im|) ^ 2 * ((1 + |(Z.zeros i).im|) ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left (inverse_square_shift_bound _ _) hC
    _ = _ := by dsimp [Z]; ring

theorem character_completed_partial_real_limit (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hsum : Summable (fun i => ((s - (actualCharacterZeros χ).zeros i)⁻¹).re)) :
    Tendsto (fun n : ℕ => (completedZeroPartialFraction χ ((n : ℝ) + 1) s).re)
      atTop (𝓝 (characterRealZeroSum χ s)) := by
  let Z := actualCharacterZeros χ
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hh := hsum.hasSum.comp (Z.tendsto_diskIndices.comp hn)
  unfold characterRealZeroSum
  convert hh using 1
  funext n
  rw [completedZeroPartialFraction_index_sum χ (faithfulCharacterZeroEquiv χ), Complex.re_sum]
  rfl

theorem character_real_zero_self_reflection (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : 1 < s.re) (hs2 : s.re ≤ 2) :
    Summable (fun i => ((1 - conj s - (actualCharacterZeros χ).zeros i)⁻¹).re) ∧
      characterRealZeroSum χ (1 - conj s) = -characterRealZeroSum χ s := by
  have he (i : ℕ) : ((1 - conj s - (actualCharacterZeros χ).zeros i)⁻¹).re =
      -((s - (actualCharacterZeros χ).zeros (characterZeroIndexSelfReflection χ i))⁻¹).re := by
    rw [characterZeroIndexSelfReflection_zeros]
    have ha : s - (1 - conj ((actualCharacterZeros χ).zeros i)) =
        -conj (1 - conj s - (actualCharacterZeros χ).zeros i) := by simp; ring
    rw [ha, inv_neg, Complex.neg_re, neg_neg, ← map_inv₀, Complex.conj_re]
  have hsum := character_real_zero_summable χ s hs hs2
  constructor
  · simpa only [he, Function.comp_def] using
      (hsum.comp_injective (characterZeroIndexSelfReflection χ).injective).neg
  · unfold characterRealZeroSum
    simp_rw [he]
    rw [tsum_neg]
    congr 1
    exact (characterZeroIndexSelfReflection χ).tsum_eq
      (fun i => ((s - (actualCharacterZeros χ).zeros i)⁻¹).re)


theorem complex_character_hadamard_identity (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : 1 < s.re) (hs2 : s.re ≤ 2) :
    characterRealZeroSum χ s = (logDeriv χ.completed s).re +
      (1 / 2) * Real.log χ.modulus := by
  have hp := character_completed_partial_real_limit χ s (character_real_zero_summable χ s hs hs2)
  obtain ⟨hn, heq⟩ := character_real_zero_self_reflection χ s hs hs2
  have hm := character_completed_partial_real_limit χ (1 - conj s) hn
  have hc := completed_partial_fraction_difference_tendsto χ (1 - conj s) s
    (χ.completed_ne_zero_left _ (by simp; linarith)) (χ.completed_ne_zero_right _ hs.le)
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hc
  have hlim : characterRealZeroSum χ s - characterRealZeroSum χ (1 - conj s) =
      (logDeriv χ.completed s - logDeriv χ.completed (1 - conj s)).re := by
    apply tendsto_nhds_unique (hp.sub hm)
    simpa only [Function.comp_def, Complex.sub_re] using hr
  rw [heq, χ.completed_logDeriv_self_reflection s hs.le] at hlim
  simp only [Complex.sub_re, Complex.neg_re, Complex.conj_re, Complex.log_re, Complex.norm_natCast] at hlim
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/LowHeightShiftedBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex


theorem exists_low_height_shifted_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveRealCharacter) (σ t : ℝ), 1 < σ → σ ≤ 2 → |t| ≤ 1 →
      4 * shiftedRealCharacterZeroSum χ ((σ : ℂ) + (t : ℂ) * I) ≤
        3 / (σ - 1) + realZeroKernel (σ - 1) (2 * t) +
          2 * Real.log χ.modulus + C := by
  obtain ⟨G, hG, hg⟩ := exists_low_height_zero_sum_error
  obtain ⟨V, hV, hv⟩ := exists_low_height_vonMangoldt_upper
  refine ⟨4 * G + 4 * V, by positivity, ?_⟩
  intro χ σ t hσ hσ2 ht
  have ht2 : |2 * t| ≤ 2 := by rw [abs_mul]; norm_num; linarith
  have hzero := hg χ ((σ : ℂ) + (t : ℂ) * I) (by simpa using hσ)
    (by simpa using hσ2) (by simpa using ht.trans (by norm_num : (1 : ℝ) ≤ 2))
  have hreal := hv (σ : ℂ) hσ hσ2 (by simp)
  have hdouble := hv ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) (by simpa using hσ)
    (by simpa using hσ2) (by simpa using ht2)
  have hp := real_character_trigonometric_sum_nonneg χ σ t hσ
  have he := χ.asComplex.mangoldt_LSeries_eq ((σ : ℂ) + (t : ℂ) * I) (by simpa using hσ)
  change LSeries (fun n => χ.complexCharacter n * (ArithmeticFunction.vonMangoldt n : ℂ)) _ = _ at he
  rw [PrimitiveRealCharacter.asComplex_L] at he
  rw [he, neg_div, Complex.neg_re] at hp
  have hk : realZeroKernel (σ - 1) 0 = 1 / (σ - 1) := by
    unfold realZeroKernel
    field_simp [sub_ne_zero.mpr hσ.ne']
    ring
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_add, add_zero, sub_zero] at hdouble hreal
  rw [hk] at hreal
  rw [logDeriv_apply] at hzero
  simp only [div_eq_mul_inv] at *
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/LowHeightZeroExclusion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped ComplexConjugate

theorem near_axis_zero_indices_unique (χ : PrimitiveRealCharacter) (δ R : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : δ * R ≤ 1 / 10)
    (hupper : shiftedRealCharacterZeroSum χ ((1 + δ : ℝ) : ℂ) ≤ 1 / δ + R)
    (i j : ℕ)
    (hi : 1 - δ / 20 ≤ ((realCharacterActualZeros χ).zeros i).re)
    (hj : 1 - δ / 20 ≤ ((realCharacterActualZeros χ).zeros j).re)
    (hiy : |((realCharacterActualZeros χ).zeros i).im| ≤ δ / 2)
    (hjy : |((realCharacterActualZeros χ).zeros j).im| ≤ δ / 2) : i = j := by
  by_contra hij
  have hpair := (shifted_real_zero_pair_le χ ((1 + δ : ℝ) : ℂ)
    (by simp; linarith) (by simp; linarith) i j hij).trans hupper
  rw [realZeroKernel_complex, realZeroKernel_complex] at hpair
  have hmi := real_zero_near_mass δ (1 + δ - ((realCharacterActualZeros χ).zeros i).re)
    _ hδ (by linarith [((realCharacterActualZeros χ).in_strip i).2]) (by linarith) hiy
  have hmj := real_zero_near_mass δ (1 + δ - ((realCharacterActualZeros χ).zeros j).re)
    _ hδ (by linarith [((realCharacterActualZeros χ).in_strip j).2]) (by linarith) hjy
  have hp := mul_le_mul_of_nonneg_left hpair hδ.le
  have he : δ * (1 / δ + R) = 1 + δ * R := by field_simp
  rw [he, mul_add] at hp
  linarith

theorem near_zero_small_height (χ : PrimitiveRealCharacter) (δ S : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hS : δ * (2 * Real.log χ.modulus + S) ≤ 1 / 10)
    (hupper : ∀ t : ℝ, |t| ≤ 1 →
      4 * shiftedRealCharacterZeroSum χ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I) ≤
        3 / δ + realZeroKernel δ (2 * t) + 2 * Real.log χ.modulus + S)
    (i : ℕ) (hi : 1 - δ / 20 ≤ ((realCharacterActualZeros χ).zeros i).re)
    (hiy : |((realCharacterActualZeros χ).zeros i).im| ≤ 1) :
    |((realCharacterActualZeros χ).zeros i).im| < δ / 2 := by
  by_contra hy
  let ρ := (realCharacterActualZeros χ).zeros i
  let a : ℝ := 1 + δ - ρ.re
  let s : ℂ := ((1 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * I
  have ha : δ ≤ a := by dsimp [a, ρ]; linarith [((realCharacterActualZeros χ).in_strip i).2]
  have ha' : a ≤ (21 / 20) * δ := by dsimp [a, ρ]; linarith
  have hterm := shifted_real_zero_term_le χ s (by dsimp [s]; simp; linarith)
    (by dsimp [s]; simp; linarith) i
  have hdiff : s - (realCharacterActualZeros χ).zeros i = (a : ℂ) := by
    apply Complex.ext <;> simp [s, a, ρ]
  rw [hdiff, ← Complex.ofReal_inv, Complex.ofReal_re] at hterm
  have hb := (mul_le_mul_of_nonneg_left hterm (by norm_num : (0 : ℝ) ≤ 4)).trans (hupper ρ.im hiy)
  have hp := mul_le_mul_of_nonneg_left hb hδ.le
  have he : δ * (3 / δ + realZeroKernel δ (2 * ρ.im) + 2 * Real.log χ.modulus + S) =
      3 + δ * realZeroKernel δ (2 * ρ.im) + δ * (2 * Real.log χ.modulus + S) := by
    field_simp; ring
  rw [he] at hp
  have hm := real_zero_shifted_mass δ a hδ ha ha'
  have hk := real_zero_double_height_mass δ ρ.im hδ (le_of_not_gt hy)
  simp only [div_eq_mul_inv] at hm
  linarith


theorem near_low_height_zeros_real_unique (χ : PrimitiveRealCharacter) (δ R S : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : δ * R ≤ 1 / 10)
    (hS : δ * (2 * Real.log χ.modulus + S) ≤ 1 / 10)
    (hreal : shiftedRealCharacterZeroSum χ ((1 + δ : ℝ) : ℂ) ≤ 1 / δ + R)
    (hshift : ∀ t : ℝ, |t| ≤ 1 →
      4 * shiftedRealCharacterZeroSum χ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I) ≤
        3 / δ + realZeroKernel δ (2 * t) + 2 * Real.log χ.modulus + S) :
    (∀ i, 1 - δ / 20 ≤ ((realCharacterActualZeros χ).zeros i).re →
      |((realCharacterActualZeros χ).zeros i).im| ≤ 1 →
      ((realCharacterActualZeros χ).zeros i).im = 0) ∧
    (∀ i j, 1 - δ / 20 ≤ ((realCharacterActualZeros χ).zeros i).re →
      1 - δ / 20 ≤ ((realCharacterActualZeros χ).zeros j).re →
      |((realCharacterActualZeros χ).zeros i).im| ≤ 1 →
      |((realCharacterActualZeros χ).zeros j).im| ≤ 1 → i = j) := by
  have hsmall := near_zero_small_height χ δ S hδ hδ1 hS hshift
  have huniq := near_axis_zero_indices_unique χ δ R hδ hδ1 hR hreal
  constructor
  · intro i hi hiy
    obtain ⟨j, hj⟩ := realCharacterActualZeros_conjugate χ i
    have hjre : 1 - δ / 20 ≤ ((realCharacterActualZeros χ).zeros j).re := by simpa [hj] using hi
    have hjim : |((realCharacterActualZeros χ).zeros j).im| ≤ δ / 2 := by
      simpa [hj] using (hsmall i hi hiy).le
    have hij := huniq i j hi hjre (hsmall i hi hiy).le hjim
    rw [← hij] at hj
    have hh := congrArg Complex.im hj
    simp only [Complex.conj_im] at hh
    linarith
  · intro i j hi hj hiy hjy
    exact huniq i j hi hj (hsmall i hi hiy).le (hsmall j hj hjy).le

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ActualRealZeroRegion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped Classical


theorem exists_actual_real_low_height_region : ∃ κ : ℝ, 0 < κ ∧
    ∀ P : PublishedProgressionInput, P.kappa ≤ κ → ActualRealLowHeightRegion P := by
  obtain ⟨R, hR, hreal⟩ := exists_real_zero_sum_upper
  obtain ⟨S, hS, hshift⟩ := exists_low_height_shifted_bound
  let D : ℝ := R + S + 4
  have hD : 0 < D := by dsimp [D]; positivity
  let κ : ℝ := 1 / (2000 * D)
  refine ⟨κ, by dsimp [κ]; positivity, ?_⟩
  intro P hP χ Q hQ hq
  let H : ℝ := Real.log (4 * (Q : ℝ))
  have hQr : 2 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hH : 1 ≤ H := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < 4 * (Q : ℝ))).mpr
    exact Real.exp_one_lt_three.le.trans (by linarith)
  have hHpos : 0 < H := by linarith
  have hlog : Real.log χ.modulus ≤ H := by
    apply Real.log_le_log (by exact_mod_cast χ.positive)
    have hh : (χ.modulus : ℝ) ≤ Q := by exact_mod_cast hq
    linarith
  let δ : ℝ := 1 / (100 * D * H)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    apply (div_le_one (by positivity : 0 < 100 * D * H)).mpr
    have hh := mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ D)
    dsimp [D] at *
    nlinarith
  have hRerr : δ * ((1 / 2) * Real.log χ.modulus + R) ≤ 1 / 10 := by
    rw [show δ * ((1 / 2) * Real.log χ.modulus + R) =
      ((1 / 2) * Real.log χ.modulus + R) / (100 * D * H) by dsimp [δ]; ring]
    apply (div_le_iff₀ (by positivity : 0 < 100 * D * H)).mpr
    have hrh := mul_le_mul_of_nonneg_left hH hR.le
    have hsh := mul_nonneg hS.le hHpos.le
    dsimp [D]
    nlinarith
  have hSerr : δ * (2 * Real.log χ.modulus + S) ≤ 1 / 10 := by
    rw [show δ * (2 * Real.log χ.modulus + S) =
      (2 * Real.log χ.modulus + S) / (100 * D * H) by dsimp [δ]; ring]
    apply (div_le_iff₀ (by positivity : 0 < 100 * D * H)).mpr
    have hsh := mul_le_mul_of_nonneg_left hH hS.le
    have hrh := mul_nonneg hR.le hHpos.le
    dsimp [D]
    nlinarith
  have hr : shiftedRealCharacterZeroSum χ ((1 + δ : ℝ) : ℂ) ≤
      1 / δ + ((1 / 2) * Real.log χ.modulus + R) := by
    simpa only [add_sub_cancel_left, add_assoc] using
      hreal χ (1 + δ) (by linarith) (by linarith)
  have hs : ∀ t : ℝ, |t| ≤ 1 →
      4 * shiftedRealCharacterZeroSum χ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I) ≤
        3 / δ + realZeroKernel δ (2 * t) + 2 * Real.log χ.modulus + S := by
    intro t ht
    simpa only [add_sub_cancel_left] using
      hshift χ (1 + δ) t (by linarith) (by linarith) ht
  obtain ⟨hrealzero, huniq⟩ := near_low_height_zeros_real_unique χ δ
    ((1 / 2) * Real.log χ.modulus + R) S hδ hδ1 hRerr hSerr hr hs
  have hgap : P.kappa / H ≤ δ / 20 := by
    apply (div_le_div_of_nonneg_right hP hHpos.le).trans
    have he : κ / H = δ / 20 := by
      dsimp [κ, δ]
      field_simp
      ring
    exact he.le
  let E := ((realCharacterActualZeros χ).heightIndices 1).filter
    (fun i => 1 - P.kappa / H < ((realCharacterActualZeros χ).zeros i).re)
  have hmem (i : ℕ) : i ∈ E ↔ |((realCharacterActualZeros χ).zeros i).im| ≤ 1 ∧
      1 - P.kappa / H < ((realCharacterActualZeros χ).zeros i).re := by
    simp [E]
  refine ⟨E, Finset.card_le_one.mpr ?_, ?_, ?_⟩
  · intro i hi j hj
    have hi' := (hmem i).mp hi
    have hj' := (hmem j).mp hj
    exact huniq i j (by linarith [hi'.2]) (by linarith [hj'.2]) hi'.1 hj'.1
  · intro i hi
    have hi' := (hmem i).mp hi
    exact ⟨hrealzero i (by linarith [hi'.2]) hi'.1, hi'.2.le⟩
  · intro i hi him
    by_contra hb
    have him' : |((realCharacterActualZeros χ).zeros i).im| ≤ 1 := by
      nlinarith [sq_abs ((realCharacterActualZeros χ).zeros i).im,
        abs_nonneg ((realCharacterActualZeros χ).zeros i).im]
    exact hi ((hmem i).mpr ⟨him', lt_of_not_ge hb⟩)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RealCharacterPairEuler.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped BigOperators

theorem self_inverse_character_im_zero {N : ℕ} [NeZero N]
    (a : DirichletCharacter ℂ N) (ha : a⁻¹ = a) (n : ℕ) : (a n).im = 0 := by
  have hh : star a = a := (MulChar.star_eq_inv a).trans ha
  have hv := congrArg (fun χ : DirichletCharacter ℂ N => (χ n).im) hh
  simp at hv
  linarith

theorem real_character_pair_term_nonneg {N : ℕ} (a b : DirichletCharacter ℂ N)
    (ha : ∀ n : ℕ, (a n).im = 0) (hb : ∀ n : ℕ, (b n).im = 0) (σ : ℝ) (n : ℕ) :
    0 ≤ (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re +
      (LSeries.term (fun n => a n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re +
      (LSeries.term (fun n => b n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re +
      (LSeries.term (fun n => (a * b) n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re := by
  by_cases hn : n = 0
  · subst n; simp
  have h1 : 0 ≤ 1 + (a n).re := by linarith [(Complex.abs_re_le_norm (a n)).trans (a.norm_le_one n), neg_abs_le (a n).re]
  have h2 : 0 ≤ 1 + (b n).re := by linarith [(Complex.abs_re_le_norm (b n)).trans (b.norm_le_one n), neg_abs_le (b n).re]
  have hw : 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have he (f : ℕ → ℂ) : LSeries.term f (σ : ℂ) n = f n * ((n : ℝ) ^ (-σ) : ℝ) := by
    simpa using LSeries_term_vertical f n hn σ 0
  rw [he, he, he, he]
  simp only [MulChar.mul_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, ha, hb, mul_zero, zero_mul, sub_zero, add_zero]
  convert mul_nonneg hw (mul_nonneg h1 h2) using 1
  ring

theorem real_character_pair_sum_nonneg {N : ℕ} (a b : DirichletCharacter ℂ N)
    (ha : ∀ n : ℕ, (a n).im = 0) (hb : ∀ n : ℕ, (b n).im = 0) (σ : ℝ) (hσ : 1 < σ) :
    0 ≤ (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ)).re +
      (LSeries (fun n => a n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ)).re +
      (LSeries (fun n => b n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ)).re +
      (LSeries (fun n => (a * b) n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ)).re := by
  have h0 := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) hσ
  have h1 := a.LSeriesSummable_twist_vonMangoldt (s := (σ : ℂ)) hσ
  have h2 := b.LSeriesSummable_twist_vonMangoldt (s := (σ : ℂ)) hσ
  have h3 := (a * b).LSeriesSummable_twist_vonMangoldt (s := (σ : ℂ)) hσ
  change LSeriesSummable (fun n => a n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) at h1
  change LSeriesSummable (fun n => b n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) at h2
  change LSeriesSummable (fun n => (a * b) n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) at h3
  have hh := tsum_nonneg (L := SummationFilter.unconditional ℕ) (real_character_pair_term_nonneg a b ha hb σ)
  have h0r := (Complex.hasSum_re h0.hasSum).summable
  have h1r := (Complex.hasSum_re h1.hasSum).summable
  have h2r := (Complex.hasSum_re h2.hasSum).summable
  have h3r := (Complex.hasSum_re h3.hasSum).summable
  rw [Summable.tsum_add ((h0r.add h1r).add h2r) h3r,
    Summable.tsum_add (h0r.add h1r) h2r, Summable.tsum_add h0r h1r,
    ← Complex.re_tsum h0, ← Complex.re_tsum h1, ← Complex.re_tsum h2,
    ← Complex.re_tsum h3] at hh
  exact hh

theorem real_character_pair_logDeriv_le {N : ℕ} [NeZero N] (a b : DirichletCharacter ℂ N)
    (ha : a⁻¹ = a) (hb : b⁻¹ = b) (σ : ℝ) (hσ : 1 < σ) :
    (logDeriv (DirichletCharacter.LFunction a) (σ : ℂ)).re +
      (logDeriv (DirichletCharacter.LFunction b) (σ : ℂ)).re ≤
        (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ)).re -
          (logDeriv (DirichletCharacter.LFunction (a * b)) (σ : ℂ)).re := by
  have hh := real_character_pair_sum_nonneg a b (self_inverse_character_im_zero a ha)
    (self_inverse_character_im_zero b hb) σ hσ
  rw [dirichlet_mangoldt_LSeries_eq a _ hσ, dirichlet_mangoldt_LSeries_eq b _ hσ,
    dirichlet_mangoldt_LSeries_eq (a * b) _ hσ, Complex.neg_re, Complex.neg_re, Complex.neg_re] at hh
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterContourZeroSet.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Metric Set MeromorphicOn
open scoped BigOperators Classical

noncomputable def characterContourDivisor (χ : PrimitiveComplexCharacter) (t : ℝ) :=
  divisor χ.L (closedBall (characterZeroCenter t) (21 / 8 : ℝ))

noncomputable def characterContourZeros (χ : PrimitiveComplexCharacter) (t : ℝ) : Finset ℂ :=
  ((characterContourDivisor χ t).finiteSupport
    (isCompact_closedBall (characterZeroCenter t) (21 / 8 : ℝ))).toFinset

theorem characterContourDivisor_eq (χ : PrimitiveComplexCharacter) (t : ℝ) (z : ℂ)
    (hz : z ∈ closedBall (characterZeroCenter t) (21 / 8 : ℝ)) :
    characterContourDivisor χ t z = (analyticOrderNatAt χ.L z : ℤ) := by
  rw [← characterZeroOrder_eq_nat]
  unfold characterContourDivisor characterZeroOrder
  rw [AnalyticOnNhd.divisor_apply (fun z _ => χ.L_analytic z) hz,
    AnalyticOnNhd.divisor_apply (fun z _ => χ.L_analytic z) (mem_univ z)]

theorem mem_characterContourZeros (χ : PrimitiveComplexCharacter) (t : ℝ) (z : ℂ) :
    z ∈ characterContourZeros χ t ↔
      z ∈ closedBall (characterZeroCenter t) (21 / 8 : ℝ) ∧ χ.L z = 0 := by
  change z ∈ ((characterContourDivisor χ t).finiteSupport (isCompact_closedBall _ _)).toFinset ↔ _
  rw [Set.Finite.mem_toFinset]
  change characterContourDivisor χ t z ≠ 0 ↔ _
  constructor
  · intro hn
    have hz : z ∈ closedBall (characterZeroCenter t) (21 / 8 : ℝ) :=
      (characterContourDivisor χ t).supportWithinDomain hn
    refine ⟨hz, ?_⟩
    rw [characterContourDivisor_eq χ t z hz, ← characterZeroOrder_eq_nat] at hn
    exact (characterZeroOrder_pos_iff χ z).mp
      (lt_of_le_of_ne (characterZeroOrder_nonneg χ z) (Ne.symm hn))
  · rintro ⟨hz, he⟩
    rw [characterContourDivisor_eq χ t z hz, ← characterZeroOrder_eq_nat]
    exact ne_of_gt ((characterZeroOrder_pos_iff χ z).mpr he)

theorem characterContourZeros_mass_eq (χ : PrimitiveComplexCharacter) (t : ℝ) :
    (∑ z ∈ characterContourZeros χ t, (analyticOrderNatAt χ.L z : ℝ)) =
      ((∑ᶠ z, characterContourDivisor χ t z : ℤ) : ℝ) := by
  rw [finsum_eq_sum_of_support_subset (s := characterContourZeros χ t) _ (by
    intro z hz
    exact ((characterContourDivisor χ t).finiteSupport
      (isCompact_closedBall _ _)).mem_toFinset.mpr hz), Int.cast_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [characterContourDivisor_eq χ t z ((mem_characterContourZeros χ t z).mp hz).1]
  simp

theorem characterContourZeros_mass_bound (χ : PrimitiveComplexCharacter) (t M : ℝ)
    (hM : 1 ≤ M)
    (hbound : ∀ z ∈ closedBall (characterZeroCenter t) (11 / 4 : ℝ), ‖χ.L z‖ ≤ M) :
    (∑ z ∈ characterContourZeros χ t, (analyticOrderNatAt χ.L z : ℝ)) ≤
      Real.log (3 * M) / Real.log (22 / 21 : ℝ) := by
  have ha : AnalyticOnNhd ℂ χ.L (closedBall (characterZeroCenter t) |(11 / 4 : ℝ)|) :=
    fun z _ => χ.L_analytic z
  have hlo := χ.L_lower_re_two (characterZeroCenter t) (characterZeroCenter_re t)
  have hne : χ.L (characterZeroCenter t) ≠ 0 := by
    intro he
    rw [he, norm_zero] at hlo
    linarith
  have hj := ha.sum_divisor_le (r := (21 / 8 : ℝ)) (R := (11 / 4 : ℝ))
    (by norm_num) (by norm_num) hM hne (fun z hz => hbound z (by
      simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 11 / 4)] using
        sphere_subset_closedBall hz))
  have hn : 0 < ‖χ.L (characterZeroCenter t)‖ := by linarith
  have hr : M / ‖χ.L (characterZeroCenter t)‖ ≤ 3 * M := by
    apply (div_le_iff₀ hn).mpr
    nlinarith
  rw [characterContourZeros_mass_eq]
  change ((∑ᶠ z, divisor χ.L (closedBall (characterZeroCenter t) (21 / 8)) z : ℤ) : ℝ) ≤ _
  rw [show |(21 / 8 : ℝ)| = 21 / 8 by norm_num,
    show (11 / 4 : ℝ) / (21 / 8) = 22 / 21 by norm_num] at hj
  apply hj.trans
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos (by linarith) hn) hr)
    (Real.log_pos (by norm_num)).le

end Ostmann

end OAI

end
