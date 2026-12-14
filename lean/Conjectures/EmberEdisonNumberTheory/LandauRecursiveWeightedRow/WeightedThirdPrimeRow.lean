import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.IntegerRounding
import Conjectures.EmberEdisonNumberTheory.LandauThirdPrimeClippedIntervals.ThirdPrimeClipping
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveReciprocalDomain.WeightedReciprocalDomain

/-
SPDX-License-Identifier: Apache-2.0
Analytic lower bound for one row of the archived three-prime evaluator.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Port

/-!
# Analytic lower bounds for the actual weighted third-prime row

The analytic input is deliberately exposed per row: an interval-integrable,
nonnegative envelope must dominate every interval density emitted by the
actual `thirdPrimeLowerIntervals` call.  This file does not claim that the
upstream convolution weights have an analytically proved envelope.
-/

/-- A normalized natural-number fold is bounded by the list sum of normalized
row bounds.  No positivity of `scale` is needed for this algebraic lemma. -/
theorem foldl_nat_add_le_list_sum
    (xs : List Nat) (term : Nat → Nat) (bound : Nat → ℝ)
    (init scale : Nat)
    (hterm : ∀ j ∈ xs, ((term j : Nat) : ℝ) / scale ≤ bound j) :
    (((xs.foldl (fun total j => total + term j) init : Nat) : ℝ) / scale) ≤
      ((init : Nat) : ℝ) / scale + (xs.map bound).sum := by
  revert hterm
  induction xs generalizing init with
  | nil =>
    intro hterm
    simp
  | cons j js ih =>
    intro hterm
    simp only [List.foldl_cons]
    have hhead : ((term j : Nat) : ℝ) / scale ≤ bound j :=
      hterm j (by simp)
    have htail : ∀ k ∈ js, ((term k : Nat) : ℝ) / scale ≤ bound k :=
      fun k hk => hterm k (List.mem_cons_of_mem j hk)
    have hrest := ih (init + term j) htail
    calc
      (((js.foldl (fun total k => total + term k) (init + term j) : Nat) : ℝ) /
          scale)
        ≤ (((init + term j : Nat) : ℝ) / scale) + (js.map bound).sum := hrest
      _ = ((init : Nat) : ℝ) / scale + ((term j : Nat) : ℝ) / scale +
            (js.map bound).sum := by
          push_cast
          ring
      _ ≤ ((init : Nat) : ℝ) / scale + bound j + (js.map bound).sum := by
          linarith
      _ = ((init : Nat) : ℝ) / scale + ((j :: js).map bound).sum := by
          rw [List.map_cons, List.sum_cons]
          ring

/-- The exact row term used inside `weightedRowBoxSum`, with its two
fixed-point roundings exposed, is bounded by one analytic envelope integral
times the exact reciprocal factor.  The interval-domain premise is supplied
by `thirdPrimeLowerIntervals_domain`, not by an analytic assumption. -/
theorem weightedThirdPrimeTerm_le_integral
    (b1 b2 : Landau.ExponentCell)
    (domainLo domainHi aMax sigmaMin half den : Nat)
    (envelope : ℝ → ℝ)
    (hden : 0 < den)
    (hdomainLo : 0 < domainLo)
    (hdomain : domainLo ≤ domainHi)
    (hprod : 0 < b1.hi * b2.hi)
    (hint : IntervalIntegrable envelope MeasureTheory.volume
      ((domainLo : ℝ) / den) ((domainHi : ℝ) / den))
    (hnonneg : ∀ point ∈
      Set.Icc ((domainLo : ℝ) / den) ((domainHi : ℝ) / den),
      0 ≤ envelope point)
    (hdensity : ∀ weighted ∈ Landau.thirdPrimeLowerIntervals b1 b2
      domainLo domainHi aMax sigmaMin half, ∀ point ∈
      Set.Icc ((weighted.lo : ℝ) / den) ((weighted.hi : ℝ) / den),
      weightedIntervalDensity weighted point ≤ envelope point) :
    (((Landau.mulDown
        (Landau.weightedReciprocalLower
          (Landau.thirdPrimeLowerIntervals b1 b2
            domainLo domainHi aMax sigmaMin half) den)
        (Landau.floorScaled (den * den) (b1.hi * b2.hi)) : Nat) : ℝ) /
      Landau.scale) ≤
      (((den * den : Nat) : ℝ) / ((b1.hi * b2.hi : Nat) : ℝ)) *
        ∫ point in ((domainLo : ℝ) / den)..((domainHi : ℝ) / den),
          envelope point := by
  let intervals := Landau.thirdPrimeLowerIntervals b1 b2
    domainLo domainHi aMax sigmaMin half
  let beta3Lower := Landau.weightedReciprocalLower intervals den
  let reciprocalB1B2 := Landau.floorScaled (den * den) (b1.hi * b2.hi)
  have hinterval : ∀ weighted ∈ intervals,
      domainLo ≤ weighted.lo ∧ weighted.lo ≤ weighted.hi ∧
        weighted.hi ≤ domainHi :=
    thirdPrimeLowerIntervals_domain b1 b2 domainLo domainHi aMax sigmaMin half
  have hweighted :
      (((beta3Lower : Nat) : ℝ) / Landau.scale) ≤
        ∫ point in ((domainLo : ℝ) / den)..((domainHi : ℝ) / den),
          envelope point :=
    weightedReciprocalLower_le_integral intervals envelope den domainLo domainHi
      hden hdomainLo hdomain hinterval hint hnonneg hdensity
  have hmul :
      (((Landau.mulDown beta3Lower reciprocalB1B2 : Nat) : ℝ) /
          Landau.scale) ≤
        (((beta3Lower : Nat) : ℝ) / Landau.scale) *
          (((reciprocalB1B2 : Nat) : ℝ) / Landau.scale) := by
    have hq := (Rat.cast_le (K := ℝ)).2 (Landau.mulDown_spec beta3Lower reciprocalB1B2)
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast] using hq
  have hfloor :
      (((reciprocalB1B2 : Nat) : ℝ) / Landau.scale) ≤
        (((den * den : Nat) : ℝ) / ((b1.hi * b2.hi : Nat) : ℝ)) := by
    have hq := (Rat.cast_le (K := ℝ)).2
      (Landau.floorScaled_spec (den * den) (b1.hi * b2.hi) hprod)
    simpa only [Rat.cast_div, Rat.cast_natCast] using hq
  have hdenReal : (0 : ℝ) < den := by
    exact_mod_cast hden
  have hdomainReal : (domainLo : ℝ) ≤ domainHi := by
    exact_mod_cast hdomain
  have hdomainScaled : (domainLo : ℝ) / den ≤ (domainHi : ℝ) / den :=
    div_le_div_of_nonneg_right hdomainReal hdenReal.le
  have hintegralNonneg :
      0 ≤ ∫ point in ((domainLo : ℝ) / den)..((domainHi : ℝ) / den),
        envelope point :=
    intervalIntegral.integral_nonneg hdomainScaled hnonneg
  calc
    (((Landau.mulDown beta3Lower reciprocalB1B2 : Nat) : ℝ) / Landau.scale)
      ≤ (((beta3Lower : Nat) : ℝ) / Landau.scale) *
          (((reciprocalB1B2 : Nat) : ℝ) / Landau.scale) := hmul
    _ ≤ (∫ point in ((domainLo : ℝ) / den)..((domainHi : ℝ) / den),
          envelope point) *
          (((reciprocalB1B2 : Nat) : ℝ) / Landau.scale) :=
      mul_le_mul_of_nonneg_right hweighted (by positivity)
    _ ≤ (∫ point in ((domainLo : ℝ) / den)..((domainHi : ℝ) / den),
          envelope point) *
          (((den * den : Nat) : ℝ) / ((b1.hi * b2.hi : Nat) : ℝ)) :=
      mul_le_mul_of_nonneg_left hfloor hintegralNonneg
    _ = (((den * den : Nat) : ℝ) / ((b1.hi * b2.hi : Nat) : ℝ)) *
          ∫ point in ((domainLo : ℝ) / den)..((domainHi : ℝ) / den),
            envelope point := by
      exact mul_comm _ _

/-- Rowwise analytic lower bound for the actual `weightedRowBoxSum` program.
Every `j` gets its own envelope.  The remaining numerical premises are the
small interface actually needed by the rounded reciprocal and interval
integral: positive `den`, a positive lower domain endpoint, ordered domain
endpoints, and positive `b1.hi * b2.hi`. -/
theorem weightedRowBoxSum_le_sum_integrals
    (n b i den i1 : Nat) (envelope : Nat → ℝ → ℝ)
    (hden : 0 < den)
    (hdomainLo : ∀ j ∈ List.range (i1 - 1),
      0 < Landau.commonBetaNum n b i 0)
    (hdomain : ∀ j ∈ List.range (i1 - 1),
      Landau.commonBetaNum n b i 0 ≤ Landau.commonBetaNum n b i (j + 1))
    (hprod : ∀ j ∈ List.range (i1 - 1),
      0 < Landau.commonBetaNum n b i (i1 + 1) *
        Landau.commonBetaNum n b i ((j + 1) + 1))
    (hint : ∀ j ∈ List.range (i1 - 1),
      IntervalIntegrable (envelope j) MeasureTheory.volume
        (((Landau.commonBetaNum n b i 0 : Nat) : ℝ) / den)
        (((Landau.commonBetaNum n b i (j + 1) : Nat) : ℝ) / den))
    (hnonneg : ∀ j ∈ List.range (i1 - 1), ∀ point ∈
      Set.Icc
        (((Landau.commonBetaNum n b i 0 : Nat) : ℝ) / den)
        (((Landau.commonBetaNum n b i (j + 1) : Nat) : ℝ) / den),
      0 ≤ envelope j point)
    (hdensity : ∀ j ∈ List.range (i1 - 1),
      ∀ weighted ∈ Landau.thirdPrimeLowerIntervals
        { lo := Landau.commonBetaNum n b i i1
          hi := Landau.commonBetaNum n b i (i1 + 1) }
        { lo := Landau.commonBetaNum n b i (j + 1)
          hi := Landau.commonBetaNum n b i ((j + 1) + 1) }
        (Landau.commonBetaNum n b i 0)
        (Landau.commonBetaNum n b i (j + 1))
        ((2 * n + i + 1) * 6 * b)
        ((10 * n - i - 1) * 2 * b)
        (den / 2), ∀ point ∈
        Set.Icc ((weighted.lo : ℝ) / den) ((weighted.hi : ℝ) / den),
        weightedIntervalDensity weighted point ≤ envelope j point) :
    (((Landau.weightedRowBoxSum n b i den i1 : Nat) : ℝ) / Landau.scale) ≤
      ((List.range (i1 - 1)).map (fun j =>
        let b1 : Landau.ExponentCell :=
          { lo := Landau.commonBetaNum n b i i1
            hi := Landau.commonBetaNum n b i (i1 + 1) }
        let b2 : Landau.ExponentCell :=
          { lo := Landau.commonBetaNum n b i (j + 1)
            hi := Landau.commonBetaNum n b i ((j + 1) + 1) }
        (((den * den : Nat) : ℝ) / ((b1.hi * b2.hi : Nat) : ℝ)) *
          intervalIntegral (envelope j)
            (((Landau.commonBetaNum n b i 0 : Nat) : ℝ) / den)
            (((Landau.commonBetaNum n b i (j + 1) : Nat) : ℝ) / den) MeasureTheory.volume)).sum := by
  let b1 : Landau.ExponentCell :=
    { lo := Landau.commonBetaNum n b i i1
      hi := Landau.commonBetaNum n b i (i1 + 1) }
  let term : Nat → Nat := fun j =>
    let b2 : Landau.ExponentCell :=
      { lo := Landau.commonBetaNum n b i (j + 1)
        hi := Landau.commonBetaNum n b i ((j + 1) + 1) }
    let intervals := Landau.thirdPrimeLowerIntervals b1 b2
      (Landau.commonBetaNum n b i 0) b2.lo
      ((2 * n + i + 1) * 6 * b) ((10 * n - i - 1) * 2 * b) (den / 2)
    let beta3Lower := Landau.weightedReciprocalLower intervals den
    let reciprocalB1B2 := Landau.floorScaled (den * den) (b1.hi * b2.hi)
    Landau.mulDown beta3Lower reciprocalB1B2
  let bound : Nat → ℝ := fun j =>
    let b2 : Landau.ExponentCell :=
      { lo := Landau.commonBetaNum n b i (j + 1)
        hi := Landau.commonBetaNum n b i ((j + 1) + 1) }
    (((den * den : Nat) : ℝ) / ((b1.hi * b2.hi : Nat) : ℝ)) *
      intervalIntegral (envelope j)
            (((Landau.commonBetaNum n b i 0 : Nat) : ℝ) / den)
            (((Landau.commonBetaNum n b i (j + 1) : Nat) : ℝ) / den) MeasureTheory.volume
  have hterm : ∀ j ∈ List.range (i1 - 1),
      ((term j : Nat) : ℝ) / Landau.scale ≤ bound j := by
    intro j hj
    exact weightedThirdPrimeTerm_le_integral b1
      { lo := Landau.commonBetaNum n b i (j + 1)
        hi := Landau.commonBetaNum n b i ((j + 1) + 1) }
      (Landau.commonBetaNum n b i 0)
      (Landau.commonBetaNum n b i (j + 1))
      ((2 * n + i + 1) * 6 * b)
      ((10 * n - i - 1) * 2 * b)
      (den / 2) den (envelope j) hden
      (hdomainLo j hj) (hdomain j hj) (hprod j hj)
      (hint j hj) (hnonneg j hj) (hdensity j hj)
  have hprogram : Landau.weightedRowBoxSum n b i den i1 =
      (List.range (i1 - 1)).foldl
        (fun total j => total + term j) 0 := by
    rfl
  have hfold :=
    foldl_nat_add_le_list_sum (List.range (i1 - 1)) term bound 0 Landau.scale hterm
  rw [hprogram]
  simpa only [Nat.cast_zero, zero_div, zero_add, bound] using hfold

end Landau.Port
