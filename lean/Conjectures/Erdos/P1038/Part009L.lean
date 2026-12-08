import Conjectures.Erdos.P1038.Part008







namespace Erdos1038.SincGapAnalyticV1

noncomputable def upper (u v : ℝ) : ℝ :=
  ((22 / 7 : ℝ) - u) / u - (99 / 100 : ℝ) / v

def upperRat (u v : Rat) : Rat :=
  ((22 / 7 : Rat) - u) / u - (99 / 100 : Rat) / v

theorem upperRat_cast (u v : Rat) :
    (upperRat u v : ℝ) = upper (u : ℝ) (v : ℝ) := by
  norm_num only [upperRat, upper, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat]

theorem pi_upper : Real.pi < (22 / 7 : ℝ) := by
  linarith [Real.pi_lt_d4]


theorem sin_lower_on_window {r : ℝ}
    (hrlo : (3 / 2 : ℝ) ≤ r) (hrhi : r ≤ (171 / 100 : ℝ)) :
    (99 / 100 : ℝ) < Real.sin r := by
  have hdlo : -(7 / 50 : ℝ) ≤ r - Real.pi / 2 := by
    linarith [Real.pi_lt_d4]
  have hdhi : r - Real.pi / 2 ≤ (7 / 50 : ℝ) := by
    linarith [Real.pi_gt_d2]
  have hprod : 0 ≤ ((r - Real.pi / 2) + (7 / 50 : ℝ)) *
      ((7 / 50 : ℝ) - (r - Real.pi / 2)) :=
    mul_nonneg (by linarith) (by linarith)
  have hcos := Real.one_sub_sq_div_two_le_cos (x := r - Real.pi / 2)
  rw [Real.cos_sub_pi_div_two] at hcos
  nlinarith



theorem gap_le_upper {u v q r : ℝ}
    (hu : 0 < u)
    (hqu : u ≤ q) (hqhi : q ≤ (157 / 50 : ℝ))
    (hrlo : (3 / 2 : ℝ) ≤ r)
    (hrv : r ≤ v) (hvhi : v ≤ (171 / 100 : ℝ)) :
    Real.sin q / q - Real.sin r / r ≤ upper u v := by
  have hqpos : 0 < q := hu.trans_le hqu
  have hrpos : 0 < r := by linarith
  have hvpos : 0 < v := hrpos.trans_le hrv
  have hqpi : q < Real.pi := by linarith [Real.pi_gt_d2]
  have hsinQ : Real.sin q ≤ (22 / 7 : ℝ) - u := by
    calc
      Real.sin q = Real.sin (Real.pi - q) := (Real.sin_pi_sub q).symm
      _ ≤ Real.pi - q := Real.sin_le (by linarith)
      _ ≤ (22 / 7 : ℝ) - u := by linarith [pi_upper]
  have hA : 0 ≤ (22 / 7 : ℝ) - u := by linarith
  have hQ : Real.sin q / q ≤ ((22 / 7 : ℝ) - u) / u := by
    calc
      Real.sin q / q ≤ ((22 / 7 : ℝ) - u) / q :=
        div_le_div_of_nonneg_right hsinQ hqpos.le
      _ ≤ ((22 / 7 : ℝ) - u) / u := by
        apply (div_le_div_iff₀ hqpos hu).2
        exact mul_le_mul_of_nonneg_left hqu hA
  have hsinR : (99 / 100 : ℝ) ≤ Real.sin r :=
    (sin_lower_on_window hrlo (hrv.trans hvhi)).le
  have hR : (99 / 100 : ℝ) / v ≤ Real.sin r / r := by
    calc
      (99 / 100 : ℝ) / v ≤ (99 / 100 : ℝ) / r := by
        apply (div_le_div_iff₀ hvpos hrpos).2
        exact mul_le_mul_of_nonneg_left hrv (by norm_num)
      _ ≤ Real.sin r / r := div_le_div_of_nonneg_right hsinR hrpos.le
  unfold upper
  linarith

theorem gap_lt_of_upperRat {u v gapUpper : Rat} {q r : ℝ}
    (hu : 0 < u)
    (hqu : (u : ℝ) ≤ q) (hqhi : q ≤ (157 / 50 : ℝ))
    (hrlo : (3 / 2 : ℝ) ≤ r)
    (hrv : r ≤ (v : ℝ)) (hvhi : v ≤ (171 / 100 : Rat))
    (hprice : upperRat u v < gapUpper) :
    Real.sin q / q - Real.sin r / r < (gapUpper : ℝ) := by
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hvhiR : (v : ℝ) ≤ (171 / 100 : ℝ) := by
    have h : (v : ℝ) ≤ ((171 / 100 : Rat) : ℝ) := by exact_mod_cast hvhi
    push_cast at h
    exact h
  have hW : upper (u : ℝ) (v : ℝ) < (gapUpper : ℝ) := by
    rw [← upperRat_cast]
    exact_mod_cast hprice
  exact (gap_le_upper huR hqu hqhi hrlo hrv hvhiR).trans_lt hW

end Erdos1038.SincGapAnalyticV1













namespace Erdos1038.HighKPlatformAffineSemanticCorner

open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCornerComponents

def UniformUpper {n : ℕ} (X : Fin n → RatInterval)
    (e : HighKIntervalExpr n) (upper : Rat) : Prop :=
  ∀ x, (∀ i, (X i).Ordered) → (∀ i, (X i).Contains (x i)) →
    evalReal x e < (upper : ℝ)

abbrev UniformSincGapLower (X : Fin 5 → RatInterval)
    (sqrtSteps trigDoubles : ℕ) (edge : HighKPlatformEdge) (lower : Rat) : Prop :=
  UniformLower X (sincGapSquareE sqrtSteps trigDoubles edge) lower


abbrev AnalyticGapConditions (qOuter rOuter : RatInterval) (gapUpper : Rat) : Prop :=
  0 < qOuter.lo ∧ qOuter.hi ≤ (157 / 50 : Rat) ∧
    (3 / 2 : Rat) ≤ rOuter.lo ∧ rOuter.hi ≤ (171 / 100 : Rat) ∧
    SincGapAnalyticV1.upperRat qOuter.lo rOuter.hi < gapUpper


abbrev EndpointGapPrice (qOuter rOuter : RatInterval) (gapUpper : Rat) : Prop :=
  AnalyticGapConditions qOuter rOuter gapUpper

theorem uniformUpper_sincGapE2_of_endpoints
    {qOuter rOuter : RatInterval} {trigDoubles : ℕ} {gapUpper : Rat}
    (h : AnalyticGapConditions qOuter rOuter gapUpper) :
    UniformUpper ![qOuter, rOuter] (sincGapE2 trigDoubles) gapUpper := by
  rcases h with ⟨hu, hqhi, hrlo, hvhi, hprice⟩
  intro x hordered hcontains
  have hq : qOuter.Contains (x 0) := by simpa using hcontains (0 : Fin 2)
  have hr : rOuter.Contains (x 1) := by simpa using hcontains (1 : Fin 2)
  have hqhiR : (qOuter.hi : ℝ) ≤ (157 / 50 : ℝ) := by
    have h : (qOuter.hi : ℝ) ≤ ((157 / 50 : Rat) : ℝ) := by exact_mod_cast hqhi
    push_cast at h
    exact h
  have hrloR : (3 / 2 : ℝ) ≤ (rOuter.lo : ℝ) := by
    have h : ((3 / 2 : Rat) : ℝ) ≤ (rOuter.lo : ℝ) := by exact_mod_cast hrlo
    push_cast at h
    exact h
  have hgap := SincGapAnalyticV1.gap_lt_of_upperRat hu hq.1
    (hq.2.trans hqhiR) (hrloR.trans hr.1) hr.2 hvhi hprice
  have heval : evalReal x (sincGapE2 trigDoubles) =
      Real.sin (x 0) / x 0 - Real.sin (x 1) / x 1 := by
    simp [sincGapE2, sincE2, qE2, rE2, evalReal, HighKIntervalExpr.div,
      HighKIntervalExpr.sub, div_eq_mul_inv, sub_eq_add_neg]
  rw [heval]
  exact hgap


theorem uniformLower_sincGapSquare_of_uniformUpper
    {X : Fin 5 → RatInterval} {sqrtSteps trigDoubles : ℕ}
    {edge : HighKPlatformEdge} {qOuter rOuter : RatInterval}
    {gapUpper lower : Rat}
    (hqOuter : qOuter.Ordered) (hrOuter : rOuter.Ordered)
    (hq : EvalEnclosed X (qmaxE sqrtSteps edge) qOuter)
    (hr : EvalEnclosed X (rmaxE sqrtSteps edge) rOuter)
    (hgap : UniformUpper ![qOuter, rOuter] (sincGapE2 trigDoubles) gapUpper)
    (hgapNegative : gapUpper < 0)
    (hlower : lower < gapUpper * gapUpper) :
    UniformSincGapLower X sqrtSteps trigDoubles edge lower := by
  intro x hordered hcontains
  let q : ℝ := evalReal x (qmaxE sqrtSteps edge)
  let r : ℝ := evalReal x (rmaxE sqrtSteps edge)
  have hqContains : qOuter.Contains q := evalEnclosed_sound hordered hcontains hq
  have hrContains : rOuter.Contains r := evalEnclosed_sound hordered hcontains hr
  have hpairOrdered : ∀ i : Fin 2, ((![qOuter, rOuter] :
      Fin 2 → RatInterval) i).Ordered := by
    intro i
    fin_cases i <;> assumption
  have hpairContains : ∀ i : Fin 2, ((![qOuter, rOuter] :
      Fin 2 → RatInterval) i).Contains ((![q, r] : Fin 2 → ℝ) i) := by
    intro i
    fin_cases i <;> assumption
  have hgapReal : Real.sin q / q - Real.sin r / r < (gapUpper : ℝ) := by
    simpa using hgap ![q, r] hpairOrdered hpairContains
  have hgapNegative' : (gapUpper : ℝ) < 0 := by exact_mod_cast hgapNegative
  have hlower' : (lower : ℝ) < (gapUpper : ℝ) * (gapUpper : ℝ) := by
    exact_mod_cast hlower
  have htarget : evalReal x (sincGapSquareE sqrtSteps trigDoubles edge) =
      (Real.sin q / q - Real.sin r / r) ^ 2 := by
    simp [sincGapSquareE, sincE, HighKIntervalExpr.sq, HighKIntervalExpr.sub,
      HighKIntervalExpr.div, q, r, div_eq_mul_inv, sub_eq_add_neg, pow_two]
  rw [htarget]
  nlinarith


theorem uniformSincGapLower_of_endpoint_conditions
    {X : Fin 5 → RatInterval} {sqrtSteps trigDoubles : ℕ}
    {edge : HighKPlatformEdge} {qOuter rOuter : RatInterval}
    {gapUpper lower : Rat}
    (hqOuter : qOuter.Ordered) (hrOuter : rOuter.Ordered)
    (hq : EvalEnclosed X (qmaxE sqrtSteps edge) qOuter)
    (hr : EvalEnclosed X (rmaxE sqrtSteps edge) rOuter)
    (hendpoints : EndpointGapPrice qOuter rOuter gapUpper)
    (hgapNegative : gapUpper < 0)
    (hlower : lower < gapUpper * gapUpper) :
    UniformSincGapLower X sqrtSteps trigDoubles edge lower :=
  uniformLower_sincGapSquare_of_uniformUpper hqOuter hrOuter hq hr
    (uniformUpper_sincGapE2_of_endpoints hendpoints) hgapNegative hlower

end Erdos1038.HighKPlatformAffineSemanticCorner


/-
External proof source: Shouqiao Wang; plby/lean-proofs revision 8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
Public snapshot: https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e
MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
instance Erdos1038.RatInterval.instDecidableOrdered
    (I : Erdos1038.RatInterval) : Decidable I.Ordered :=
  inferInstanceAs (Decidable (I.lo ≤ I.hi))


/-!
Private uncompiled analytical replacement for the affine derivative grid.
No RawChecks, table data, source bundle, or numeric certificate is changed here.
The cheap rational price premise must still be proved for each actual cell.
-/

namespace Erdos1038.AffinePenaltyDerivative

open Erdos1038 Set RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner

noncomputable section

theorem sincNumerator_le_pi {Q : ℝ} (hQ0 : 0 < Q) (hQpi : Q ≤ Real.pi) :
    sincNumerator Q ≤ Real.pi := by
  have h := sincNumerator_strictMonoOn.monotoneOn
    (show Q ∈ Icc (0 : ℝ) Real.pi from ⟨hQ0.le, hQpi⟩)
    (show Real.pi ∈ Icc (0 : ℝ) Real.pi from ⟨Real.pi_pos.le, le_rfl⟩)
    hQpi
  simpa [sincNumerator] using h

/-- The same physical derivative, bounded analytically, not by EvalNegative. -/
theorem affineCircleScalarDerivative_neg
    {aPi Ceff R Q : ℝ}
    (hR : 0 < R) (hRQ : R < Q) (hQpi : Q ≤ Real.pi)
    (hPR : 2 * Real.pi < circleEffectivePenalty aPi Ceff * R) :
    affineCircleScalarDerivative aPi Ceff R Q < 0 := by
  have hQ0 : 0 < Q := hR.trans hRQ
  have hN0 : 0 ≤ sincNumerator Q := (sincNumerator_pos hQ0 hQpi).le
  have hNpi : sincNumerator Q ≤ Real.pi := sincNumerator_le_pi hQ0 hQpi
  have hQnonneg : 0 ≤ Real.sinc Q := by
    rw [Real.sinc_of_ne_zero hQ0.ne']
    exact div_nonneg
      (Real.sin_nonneg_of_mem_Icc ⟨hQ0.le, hQpi⟩) hQ0.le
  have hRupper : Real.sinc R ≤ 1 / R := by
    rw [Real.sinc_of_ne_zero hR.ne']
    exact div_le_div_of_nonneg_right (Real.sin_le_one R) hR.le
  have hgap : Real.sinc R - Real.sinc Q ≤ 1 / R :=
    (sub_le_self _ hQnonneg).trans hRupper
  have hprod : (Real.sinc R - Real.sinc Q) * sincNumerator Q ≤
      (1 / R) * Real.pi :=
    (mul_le_mul_of_nonneg_right hgap hN0).trans
      (mul_le_mul_of_nonneg_left hNpi (by positivity : 0 ≤ 1 / R))
  have hterm : 2 * (Real.sinc R - Real.sinc Q) * sincNumerator Q ≤
      2 * Real.pi / R := by
    calc
      2 * (Real.sinc R - Real.sinc Q) * sincNumerator Q =
          2 * ((Real.sinc R - Real.sinc Q) * sincNumerator Q) := by ring
      _ ≤ 2 * ((1 / R) * Real.pi) :=
          mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = 2 * Real.pi / R := by ring
  have hP : 2 * Real.pi / R < circleEffectivePenalty aPi Ceff :=
    (div_lt_iff₀ hR).2 hPR
  have hformula : affineCircleScalarDerivative aPi Ceff R Q =
      (-circleEffectivePenalty aPi Ceff +
        2 * (Real.sinc R - Real.sinc Q) * sincNumerator Q) / Q ^ 2 := by
    unfold affineCircleScalarDerivative
    ring
  rw [hformula]
  apply div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hQ0)
  linarith only [hterm, hP]

/-- The lower input is P/U. Both U and R must be paid by their positive lowers. -/
theorem penalty_mul_gt_two_pi_of_quotient_bounds
    {P U R p q r : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hr0 : 0 < r)
    (hquot : p < P / U) (hq : q ≤ U) (hr : r ≤ R)
    (hprice : (44 / 7 : ℝ) < p * q * r) :
    2 * Real.pi < P * R := by
  have hU0 : 0 < U := hq0.trans_le hq
  have hR0 : 0 < R := hr0.trans_le hr
  have hpq : p * q < P :=
    (mul_le_mul_of_nonneg_left hq hp0.le).trans_lt
      ((lt_div_iff₀ hU0).1 hquot)
  have hproduct : p * q * r < P * R := by
    calc
      p * q * r ≤ p * q * R :=
        mul_le_mul_of_nonneg_left hr (mul_nonneg hp0.le hq0.le)
      _ < P * R := mul_lt_mul_of_pos_right hpq hR0
  have hpi : 2 * Real.pi < (44 / 7 : ℝ) := by
    linarith [Real.pi_lt_d4]
  exact hpi.trans (hprice.trans hproduct)

/-- Shared component certificates imply the actual expression penalty product.
No identification of piE with Real.pi is needed for this intermediate statement. -/
theorem penalty_mul_gt_of_component_bounds
    {X : Fin 5 → RatInterval} {v : Fin 5 → ℝ}
    {logTerms sqrtSteps : ℕ} {edge : HighKPlatformEdge}
    {qBox rBox : RatInterval} {pLower : Rat}
    (hordered : ∀ i, (X i).Ordered)
    (hcontains : ∀ i, (X i).Contains (v i))
    (hpenalty : UniformLower X
      (penaltyQuotientE logTerms sqrtSteps edge) pLower)
    (hq : EvalEnclosed X (qmaxE sqrtSteps edge) qBox)
    (hr : EvalEnclosed X (rmaxE sqrtSteps edge) rBox)
    (hp0 : 0 < pLower) (hq0 : 0 < qBox.lo) (hr0 : 0 < rBox.lo)
    (hprice : (44 / 7 : Rat) < pLower * qBox.lo * rBox.lo) :
    2 * Real.pi < evalReal v (penaltyE logTerms sqrtSteps edge) *
      evalReal v (rmaxE sqrtSteps edge) := by
  have hqReal := evalEnclosed_sound hordered hcontains hq
  have hrReal := evalEnclosed_sound hordered hcontains hr
  have hquot : (pLower : ℝ) <
      evalReal v (penaltyE logTerms sqrtSteps edge) /
        evalReal v (qmaxE sqrtSteps edge) := by
    simpa only [penaltyQuotientE, HighKIntervalExpr.div,
      HighKIntervalExpr.evalReal, div_eq_mul_inv] using
      (hpenalty v hordered hcontains)
  apply penalty_mul_gt_two_pi_of_quotient_bounds
    (p := (pLower : ℝ)) (q := (qBox.lo : ℝ)) (r := (rBox.lo : ℝ))
    (U := evalReal v (qmaxE sqrtSteps edge))
  · exact_mod_cast hp0
  · exact_mod_cast hq0
  · exact_mod_cast hr0
  · exact hquot
  · exact hqReal.1
  · exact hrReal.1
  · have h : (((44 / 7 : Rat) : ℝ)) <
        ((pLower * qBox.lo * rBox.lo : Rat) : ℝ) := by exact_mod_cast hprice
    push_cast at h
    exact h

/-- Adapter to the exact real-point derivative obligation of the existing
uniform-corner consumer. This does not produce an EvalNegative witness. -/
theorem affineDerivative_neg_on_Ioo_of_penalty_product
    {v : Fin 5 → ℝ} {logTerms sqrtSteps : ℕ} {edge : HighKPlatformEdge}
    (hpi : evalReal v piE = Real.pi)
    (hR : 0 < evalReal v (rmaxE sqrtSteps edge))
    (hUpi : evalReal v (qmaxE sqrtSteps edge) ≤ Real.pi)
    (hPR : 2 * Real.pi < evalReal v (penaltyE logTerms sqrtSteps edge) *
      evalReal v (rmaxE sqrtSteps edge)) :
    ∀ Q ∈ Ioo (evalReal v (rmaxE sqrtSteps edge))
        (evalReal v (qmaxE sqrtSteps edge)),
      affineCircleScalarDerivative
        (evalReal v (apiE sqrtSteps edge))
        (evalReal v (ceffE logTerms sqrtSteps edge))
        (evalReal v (rmaxE sqrtSteps edge)) Q < 0 := by
  rw [penaltyE_eval_of_pi logTerms sqrtSteps edge hpi] at hPR
  intro Q hQ
  exact affineCircleScalarDerivative_neg hR hQ.1 (hQ.2.le.trans hUpi) hPR

end
end Erdos1038.AffinePenaltyDerivative


section
namespace Erdos1038.HighKPlatformGlobalCrossingRestriction
open Erdos1038 Set RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformGlobalCrossingProbes
open Erdos1038.HighKPlatformGlobalCrossingCertificates
open Erdos1038.HighKPlatformCrossingCertificates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem affineMinus_exterior_injOn
    (k : Icc (affineKBox.lo : ℝ) (affineKBox.hi : ℝ)) :
    Set.InjOn
      (fun x ↦ platformExteriorW k (highKPlatformEdge .affine k) x)
      (Icc (affineXmBox.lo : ℝ) (affineXmBox.hi : ℝ)) := by
  apply affineMinusCertificate.exterior_injOn
      (k := (k : ℝ)) (other := 0) (ell := 0) (pi := 0)
  · intro x hx
    change x < 0
    have hupper := hx.2
    norm_num [affineXmBox] at hupper
    linarith
  · intro x hx
    have hkUpper := k.property.2
    have hxUpper := hx.2
    norm_num [affineKBox, affineXmBox, highKPlatformEdge]
      at hkUpper hxUpper ⊢
    linarith
  · have hkLower := k.property.1
    norm_num [affineKBox, highKPlatformEdge] at hkLower ⊢
    linarith
  · intro x hx
    have hk' : affineKBox.Contains (k : ℝ) := by
      exact k.property
    have hx' : affineXmBox.Contains x := by
      simpa [RatInterval.Contains] using! hx
    have hcontains := envelopeBoxes_contains .minus hk' hx'
    have hne := evalReal_ne_zero_of_check
      affineMinusCertificate.envelope_ordered
      (by simpa [affineMinusCertificate, affineMinusEnvelope] using! hcontains)
      affineMinusCorrection_check
    simpa [affineMinusCorrectionE, highKPlatformEdge, crossingEnvironment,
      HighKIntervalExpr.sub] using! hne
  · intro x hx
    have hk' : affineKBox.Contains (k : ℝ) := by
      exact k.property
    have hx' : affineXmBox.Contains x := by
      simpa [RatInterval.Contains] using! hx
    simpa [affineMinusCertificate, affineMinusEnvelope] using!
      envelopeBoxes_contains .minus hk' hx'
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem constantMinus_exterior_injOn
    (k : Icc (constantKBox.lo : ℝ) (constantKBox.hi : ℝ)) :
    Set.InjOn
      (fun x ↦ platformExteriorW k (highKPlatformEdge .constant k) x)
      (Icc (constantXmBox.lo : ℝ) (constantXmBox.hi : ℝ)) := by
  apply constantMinusCertificate.exterior_injOn
      (k := (k : ℝ)) (other := 0) (ell := 0) (pi := 0)
  · intro x hx
    change x < 0
    have hupper := hx.2
    norm_num [constantXmBox] at hupper
    linarith
  · intro x hx
    have hxUpper := hx.2
    norm_num [constantXmBox, highKPlatformEdge] at hxUpper ⊢
    linarith
  · norm_num [highKPlatformEdge]
  · intro x hx
    have hk' : constantKBox.Contains (k : ℝ) := by
      exact k.property
    have hx' : constantXmBox.Contains x := by
      simpa [RatInterval.Contains] using! hx
    have hcontains := envelopeBoxes_contains .minus hk' hx'
    have hne := evalReal_ne_zero_of_check
      constantMinusCertificate.envelope_ordered
      (by simpa [constantMinusCertificate, constantMinusEnvelope] using! hcontains)
      constantMinusCorrection_check
    simpa [constantMinusCorrectionE, highKPlatformEdge, crossingEnvironment,
      HighKIntervalExpr.sub] using! hne
  · intro x hx
    have hk' : constantKBox.Contains (k : ℝ) := by
      exact k.property
    have hx' : constantXmBox.Contains x := by
      simpa [RatInterval.Contains] using! hx
    simpa [constantMinusCertificate, constantMinusEnvelope] using!
      envelopeBoxes_contains .minus hk' hx'
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem constantPlus_exterior_injOn
    (k : Icc (constantKBox.lo : ℝ) (constantKBox.hi : ℝ)) :
    Set.InjOn
      (fun x ↦ platformExteriorW k (highKPlatformEdge .constant k) x)
      (Icc (constantXpBox.lo : ℝ) (constantXpBox.hi : ℝ)) := by
  apply constantPlusCertificate.exterior_injOn
      (k := (k : ℝ)) (other := 0) (ell := 0) (pi := 0)
  · intro x hx
    change 0 < x
    have hlower := hx.1
    norm_num [constantXpBox] at hlower
    linarith
  · intro x hx
    have hxUpper := hx.2
    norm_num [constantXpBox, highKPlatformEdge] at hxUpper ⊢
    linarith
  · norm_num [highKPlatformEdge]
  · intro x hx
    have hk' : constantKBox.Contains (k : ℝ) := by
      exact k.property
    have hx' : constantXpBox.Contains x := by
      simpa [RatInterval.Contains] using! hx
    have hcontains := envelopeBoxes_contains .plus hk' hx'
    have hne := evalReal_ne_zero_of_check
      constantPlusCertificate.envelope_ordered
      (by simpa [constantPlusCertificate, constantPlusEnvelope] using! hcontains)
      constantPlusCorrection_check
    simpa [constantPlusCorrectionE, highKPlatformEdge, crossingEnvironment,
      HighKIntervalExpr.sub] using! hne
  · intro x hx
    have hk' : constantKBox.Contains (k : ℝ) := by
      exact k.property
    have hx' : constantXpBox.Contains x := by
      simpa [RatInterval.Contains] using! hx
    simpa [constantPlusCertificate, constantPlusEnvelope] using!
      envelopeBoxes_contains .plus hk' hx'
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem affinePlusOctantK_ordered (i : Fin 8) :
    (affinePlusOctantK i).Ordered := by
  change (affinePlusOctantK i).lo ≤ (affinePlusOctantK i).hi
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem affinePlusRect8X_ordered (j : Fin 8) :
    (affinePlusRect8X j).Ordered := by
  change (affinePlusRect8X j).lo ≤ (affinePlusRect8X j).hi
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem affinePlusRect8Envelope_ordered (i j : Fin 8) :
    ∀ q, (affinePlusRect8Envelope i j q).Ordered := by
  exact envelopeBoxes_ordered .plus
    (affinePlusOctantK_ordered i) (affinePlusRect8X_ordered j)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem exists_affinePlusOctantK {k : ℝ}
    (hk : k ∈ Icc (affineKBox.lo : ℝ) (affineKBox.hi : ℝ)) :
    ∃ i : Fin 8, (affinePlusOctantK i).Contains k := by
  have hk' : k ∈ Icc (36 / 25 : ℝ)
      ((36 / 25 : ℝ) + 8 * (33 / 400 : ℝ)) := by
    constructor
    · simpa [affineKBox] using! hk.1
    · have hupper := hk.2
      norm_num [affineKBox] at hupper ⊢
      exact hupper
  obtain ⟨i, hi⟩ := exists_uniformGrid_cell
    (start := (36 / 25 : ℝ)) (step := (33 / 400 : ℝ))
    (N := 8) (by norm_num) (by norm_num) hk'
  refine ⟨i, ?_⟩
  simpa [affinePlusOctantK, affinePlusNodeK, RatInterval.Contains,
    div_eq_mul_inv] using! hi
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem exists_affinePlusRect8X {x : ℝ}
    (hx : x ∈ Icc (affineXpBox.lo : ℝ) (affineXpBox.hi : ℝ)) :
    ∃ j : Fin 8, (affinePlusRect8X j).Contains x := by
  have hx' : x ∈ Icc (affineXpBox.lo : ℝ)
      ((affineXpBox.lo : ℝ) + 8 *
        (((affineXpBox.hi - affineXpBox.lo) / 8 : Rat) : ℝ)) := by
    constructor
    · exact hx.1
    · have hupper := hx.2
      norm_num [affineXpBox] at hupper ⊢
      exact hupper
  obtain ⟨j, hj⟩ := exists_uniformGrid_cell
    (start := (affineXpBox.lo : ℝ))
    (step := (((affineXpBox.hi - affineXpBox.lo) / 8 : Rat) : ℝ))
    (N := 8) (by norm_num [affineXpBox]) (by norm_num) hx'
  refine ⟨j, ?_⟩
  simpa [affinePlusRect8X, affinePlusRect8XNode,
    RatInterval.Contains] using! hj
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem affinePlus_exterior_injOn
    (k : Icc (affineKBox.lo : ℝ) (affineKBox.hi : ℝ)) :
    Set.InjOn
      (fun x ↦ platformExteriorW k (highKPlatformEdge .affine k) x)
      (Icc (affineXpBox.lo : ℝ) (affineXpBox.hi : ℝ)) := by
  have hcoordinate : ∀ x ∈
      Icc (affineXpBox.lo : ℝ) (affineXpBox.hi : ℝ),
      CrossingCoordinateHasSide .plus x := by
    intro x hx
    change 0 < x
    have hlower := hx.1
    norm_num [affineXpBox] at hlower
    linarith
  have hxa : ∀ x ∈
      Icc (affineXpBox.lo : ℝ) (affineXpBox.hi : ℝ),
      x < highKPlatformEdge .affine k := by
    intro x hx
    have hkUpper := k.property.2
    have hxUpper := hx.2
    norm_num [affineKBox, affineXpBox, highKPlatformEdge]
      at hkUpper hxUpper ⊢
    linarith
  have ha2 : highKPlatformEdge .affine k < 2 := by
    have hkLower := k.property.1
    norm_num [affineKBox, highKPlatformEdge] at hkLower ⊢
    linarith
  have hx0 : ∀ x ∈
      Icc (affineXpBox.lo : ℝ) (affineXpBox.hi : ℝ), x ≠ 0 := by
    intro x hx
    exact (hcoordinate x hx).ne'
  have hcorr : ∀ x ∈
      Icc (affineXpBox.lo : ℝ) (affineXpBox.hi : ℝ),
      1 - ((Real.sqrt 2 - Real.sqrt (highKPlatformEdge .affine k)) /
        (Real.sqrt 2 + Real.sqrt (highKPlatformEdge .affine k))) *
          platformRho (highKPlatformEdge .affine k) x ≠ 0 := by
    intro x hx
    have hk' : affineKBox.Contains (k : ℝ) := k.property
    have hx' : affineXpBox.Contains x := by
      simpa [RatInterval.Contains] using! hx
    have hcontains := envelopeBoxes_contains .plus hk' hx'
    have hne := evalReal_ne_zero_of_check
      (envelopeBoxes_ordered .plus (by
        norm_num [affineKBox, RatInterval.Ordered]) (by
        norm_num [affineXpBox, RatInterval.Ordered]))
      (by simpa [affinePlusEnvelope] using! hcontains)
      affinePlusCorrection_check
    simpa [affinePlusCorrectionE, highKPlatformEdge, crossingEnvironment,
      HighKIntervalExpr.sub] using! hne
  have hcontinuous : ContinuousOn
      (fun x ↦ platformExteriorW k (highKPlatformEdge .affine k) x)
      (Icc (affineXpBox.lo : ℝ) (affineXpBox.hi : ℝ)) := by
    intro x hx
    exact (hasDerivAt_platformExteriorW_x
      (hxa x hx) ha2 (hx0 x hx) (hcorr x hx)).continuousAt.continuousWithinAt
  apply (strictMonoOn_of_deriv_pos
    (convex_Icc (affineXpBox.lo : ℝ) (affineXpBox.hi : ℝ))
    hcontinuous ?_).injOn
  intro x hx
  have hxmem : x ∈
      Icc (affineXpBox.lo : ℝ) (affineXpBox.hi : ℝ) :=
    interior_subset hx
  rw [(hasDerivAt_platformExteriorW_x
    (hxa x hxmem) ha2 (hx0 x hxmem) (hcorr x hxmem)).deriv]
  obtain ⟨i, hi⟩ := exists_affinePlusOctantK k.property
  obtain ⟨j, hj⟩ := exists_affinePlusRect8X hxmem
  have hcontains := envelopeBoxes_contains .plus hi hj
  have hpositive := evalPositive_sound
    (affinePlusRect8Envelope_ordered i j)
    (by simpa [affinePlusRect8Envelope] using! hcontains)
    (evalPositive_of_check (affinePlusRect8Wx_check i j))
  simpa [crossingWxE] using! hpositive
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem affineMinus_exteriorWx_neg
    (k : Icc (affineKBox.lo : ℝ) (affineKBox.hi : ℝ))
    (x : ℝ) (hx : x ∈ Icc (affineXmBox.lo : ℝ) (affineXmBox.hi : ℝ)) :
    platformExteriorWx k (highKPlatformEdge .affine k) x < 0 := by
  have hk' : affineKBox.Contains (k : ℝ) := k.property
  have hx' : affineXmBox.Contains x := by
    simpa [RatInterval.Contains] using! hx
  have hcontains := envelopeBoxes_contains .minus hk' hx'
  exact affineMinusCertificate.wx_negative_minus
    (by simpa [affineMinusCertificate, affineMinusEnvelope,
      crossingEnvironment] using! hcontains)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem affinePlus_exteriorWx_pos
    (k : Icc (affineKBox.lo : ℝ) (affineKBox.hi : ℝ))
    (x : ℝ) (hx : x ∈ Icc (affineXpBox.lo : ℝ) (affineXpBox.hi : ℝ)) :
    0 < platformExteriorWx k (highKPlatformEdge .affine k) x := by
  obtain ⟨i, hi⟩ := exists_affinePlusOctantK k.property
  obtain ⟨j, hj⟩ := exists_affinePlusRect8X hx
  have hcontains := envelopeBoxes_contains .plus hi hj
  have hpositive := evalPositive_sound
    (affinePlusRect8Envelope_ordered i j)
    (by simpa [affinePlusRect8Envelope] using! hcontains)
    (evalPositive_of_check (affinePlusRect8Wx_check i j))
  simpa [crossingWxE] using! hpositive
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem constantMinus_exteriorWx_neg
    (k : Icc (constantKBox.lo : ℝ) (constantKBox.hi : ℝ))
    (x : ℝ) (hx : x ∈ Icc (constantXmBox.lo : ℝ) (constantXmBox.hi : ℝ)) :
    platformExteriorWx k (highKPlatformEdge .constant k) x < 0 := by
  have hk' : constantKBox.Contains (k : ℝ) := k.property
  have hx' : constantXmBox.Contains x := by
    simpa [RatInterval.Contains] using! hx
  have hcontains := envelopeBoxes_contains .minus hk' hx'
  exact constantMinusCertificate.wx_negative_minus
    (by simpa [constantMinusCertificate, constantMinusEnvelope,
      crossingEnvironment] using! hcontains)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem constantPlus_exteriorWx_pos
    (k : Icc (constantKBox.lo : ℝ) (constantKBox.hi : ℝ))
    (x : ℝ) (hx : x ∈ Icc (constantXpBox.lo : ℝ) (constantXpBox.hi : ℝ)) :
    0 < platformExteriorWx k (highKPlatformEdge .constant k) x := by
  have hk' : constantKBox.Contains (k : ℝ) := k.property
  have hx' : constantXpBox.Contains x := by
    simpa [RatInterval.Contains] using! hx
  have hcontains := envelopeBoxes_contains .plus hk' hx'
  exact constantPlusCertificate.wx_positive_plus
    (by simpa [constantPlusCertificate, constantPlusEnvelope,
      crossingEnvironment] using! hcontains)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem affineCrossingPair_explicitCertificate
    (k : Icc (affineKBox.lo : ℝ) (affineKBox.hi : ℝ)) :
    PlatformExplicitExteriorCrossingCertificate
      k (highKPlatformEdge .affine k)
      (affineCrossingPair.xMinus k) (affineCrossingPair.xPlus k) := by
  have hxm := affineCrossingPair.xMinus_mem k
  have hxp := affineCrossingPair.xPlus_mem k
  refine
    { xMinus_neg := ?_
      xPlus_pos := ?_
      xPlus_lt_platform := ?_
      xMinus_zero := affineCrossingPair.xMinus_zero k
      xPlus_zero := affineCrossingPair.xPlus_zero k
      xMinus_slope_neg := affineMinus_exteriorWx_neg k _ hxm
      xPlus_slope_pos := affinePlus_exteriorWx_pos k _ hxp }
  · have hupper := hxm.2
    norm_num [affineXmBox] at hupper
    linarith
  · have hlower := hxp.1
    norm_num [affineXpBox] at hlower
    linarith
  · have hkUpper := k.property.2
    have hxUpper := hxp.2
    norm_num [affineKBox, affineXpBox, highKPlatformEdge]
      at hkUpper hxUpper ⊢
    linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem constantCrossingPair_explicitCertificate
    (k : Icc (constantKBox.lo : ℝ) (constantKBox.hi : ℝ)) :
    PlatformExplicitExteriorCrossingCertificate
      k (highKPlatformEdge .constant k)
      (constantCrossingPair.xMinus k) (constantCrossingPair.xPlus k) := by
  have hxm := constantCrossingPair.xMinus_mem k
  have hxp := constantCrossingPair.xPlus_mem k
  refine
    { xMinus_neg := ?_
      xPlus_pos := ?_
      xPlus_lt_platform := ?_
      xMinus_zero := constantCrossingPair.xMinus_zero k
      xPlus_zero := constantCrossingPair.xPlus_zero k
      xMinus_slope_neg := constantMinus_exteriorWx_neg k _ hxm
      xPlus_slope_pos := constantPlus_exteriorWx_pos k _ hxp }
  · have hupper := hxm.2
    norm_num [constantXmBox] at hupper
    linarith
  · have hlower := hxp.1
    norm_num [constantXpBox] at hlower
    linarith
  · have hxUpper := hxp.2
    norm_num [constantXpBox, highKPlatformEdge] at hxUpper ⊢
    linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem affineCrossingPair_eq_tightPair
    {localLo localHi localXmLo localXmHi localXpLo localXpHi : ℝ}
    (tight : ContinuousPlatformCrossingPair .affine
      localLo localHi localXmLo localXmHi localXpLo localXpHi)
    (hparam : ∀ k : Icc localLo localHi,
      (k : ℝ) ∈ Icc (affineKBox.lo : ℝ) (affineKBox.hi : ℝ))
    (hxm : Icc localXmLo localXmHi ⊆
      Icc (affineXmBox.lo : ℝ) (affineXmBox.hi : ℝ))
    (hxp : Icc localXpLo localXpHi ⊆
      Icc (affineXpBox.lo : ℝ) (affineXpBox.hi : ℝ)) :
    (∀ k : Icc localLo localHi,
      affineCrossingPair.xMinus ⟨k, hparam k⟩ = tight.xMinus k) ∧
    (∀ k : Icc localLo localHi,
      affineCrossingPair.xPlus ⟨k, hparam k⟩ = tight.xPlus k) := by
  apply crossingPair_eq_of_nested_injOn
    affineCrossingPair tight hparam hxm hxp
  · intro k
    exact affineMinus_exterior_injOn ⟨k, hparam k⟩
  · intro k
    exact affinePlus_exterior_injOn ⟨k, hparam k⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem constantCrossingPair_eq_tightPair
    {localLo localHi localXmLo localXmHi localXpLo localXpHi : ℝ}
    (tight : ContinuousPlatformCrossingPair .constant
      localLo localHi localXmLo localXmHi localXpLo localXpHi)
    (hparam : ∀ k : Icc localLo localHi,
      (k : ℝ) ∈ Icc (constantKBox.lo : ℝ) (constantKBox.hi : ℝ))
    (hxm : Icc localXmLo localXmHi ⊆
      Icc (constantXmBox.lo : ℝ) (constantXmBox.hi : ℝ))
    (hxp : Icc localXpLo localXpHi ⊆
      Icc (constantXpBox.lo : ℝ) (constantXpBox.hi : ℝ)) :
    (∀ k : Icc localLo localHi,
      constantCrossingPair.xMinus ⟨k, hparam k⟩ = tight.xMinus k) ∧
    (∀ k : Icc localLo localHi,
      constantCrossingPair.xPlus ⟨k, hparam k⟩ = tight.xPlus k) := by
  apply crossingPair_eq_of_nested_injOn
    constantCrossingPair tight hparam hxm hxp
  · intro k
    exact constantMinus_exterior_injOn ⟨k, hparam k⟩
  · intro k
    exact constantPlus_exterior_injOn ⟨k, hparam k⟩
end Erdos1038.HighKPlatformGlobalCrossingRestriction
end
section
namespace Erdos1038.HighKPlatformAffinePrecision
structure ScalarPrecision where
  logTerms : ℕ
  sqrtSteps : ℕ
  trigDoubles : ℕ
  fourierTerms : ℕ
deriving DecidableEq, Repr
def scalarPrecision : ScalarPrecision where
  logTerms := 20
  sqrtSteps := 64
  trigDoubles := 12
  fourierTerms := 4
end Erdos1038.HighKPlatformAffinePrecision
end
section
namespace Erdos1038.HighKPlatformAffineCell
open Erdos1038 Set RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformCrossingCertificates
open Erdos1038.HighKPlatformGlobalCrossingProbes
open Erdos1038.HighKPlatformGlobalCrossingCertificates
open Erdos1038.HighKPlatformGlobalCrossingRestriction
open Erdos1038.HighKPlatformAffinePrecision
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
def logTerms : ℕ := 20
set_option maxHeartbeats 4000000 in
def sqrtSteps : ℕ := 64
set_option maxHeartbeats 4000000 in
def scalarLogTerms : ℕ := scalarPrecision.logTerms
set_option maxHeartbeats 4000000 in
def scalarSqrtSteps : ℕ := scalarPrecision.sqrtSteps
set_option maxHeartbeats 4000000 in
def scalarTrigDoubles : ℕ := scalarPrecision.trigDoubles
set_option maxHeartbeats 4000000 in
def scalarFourierTerms : ℕ := scalarPrecision.fourierTerms
set_option maxHeartbeats 4000000 in
def derivativeLogTerms : ℕ := 16
set_option maxHeartbeats 4000000 in
def derivativeSqrtSteps : ℕ := 20
set_option maxHeartbeats 4000000 in
def derivativeTrigDoubles : ℕ := 8
set_option maxHeartbeats 4000000 in
def zeroBox : RatInterval := point 0
set_option maxHeartbeats 4000000 in
def ellBox : RatInterval :=
  ⟨1834430475762661 / 10 ^ 15, 1834430475762662 / 10 ^ 15⟩
set_option maxHeartbeats 4000000 in
def cellCount : ℕ := 264
set_option maxHeartbeats 4000000 in
def gridStart : Rat := 36 / 25
set_option maxHeartbeats 4000000 in
def gridStep : Rat := 1 / 400
set_option maxHeartbeats 4000000 in
def gridEnd : Rat := 21 / 10
set_option maxHeartbeats 4000000 in
def gridKLo (i : Fin cellCount) : Rat :=
  gridStart + (i.val : Rat) * gridStep
set_option maxHeartbeats 4000000 in
def gridKHi (i : Fin cellCount) : Rat :=
  gridStart + ((i.val + 1 : ℕ) : Rat) * gridStep
set_option maxHeartbeats 4000000 in
def affineEdgeRat (k : Rat) : Rat := 1153 / 500 - k / 4
set_option maxHeartbeats 4000000 in
theorem exists_gridCell {k : ℝ}
    (hk : k ∈ Icc (gridStart : ℝ) (gridEnd : ℝ)) :
    ∃ i : Fin cellCount,
      k ∈ Icc (gridKLo i : ℝ) (gridKHi i : ℝ) := by
  have htop : (gridStart : ℝ) + cellCount * (gridStep : ℝ) =
      (gridEnd : ℝ) := by
    norm_num [gridStart, gridEnd, gridStep, cellCount]
  have hk' : k ∈ Icc (gridStart : ℝ)
      ((gridStart : ℝ) + cellCount * (gridStep : ℝ)) := by
    rwa [htop]
  obtain ⟨i, hi⟩ := exists_uniformGrid_cell
    (start := (gridStart : ℝ)) (step := (gridStep : ℝ))
    (N := cellCount) (by norm_num [gridStep])
      (by norm_num [cellCount]) hk'
  refine ⟨i, ?_⟩
  simpa [gridKLo, gridKHi] using! hi
set_option maxHeartbeats 4000000 in
structure Data where
  kLo : Rat
  kHi : Rat
  xmBox : RatInterval
  xpBox : RatInterval
  qCap : Rat
  rCap : Rat
deriving Repr
namespace Data
set_option maxHeartbeats 4000000 in
def kBox (d : Data) : RatInterval := ⟨d.kLo, d.kHi⟩
set_option maxHeartbeats 4000000 in
def endpoint (_d : Data) (side : PlatformCrossingSide)
    (k x : Rat) : Fin 5 → RatInterval :=
  match side with
  | .minus => ![point k, point x, zeroBox, zeroBox, zeroBox]
  | .plus => ![point k, zeroBox, point x, zeroBox, zeroBox]
set_option maxHeartbeats 4000000 in
def envelope (d : Data) (side : PlatformCrossingSide) :
    Fin 5 → RatInterval :=
  match side with
  | .minus => ![d.kBox, d.xmBox, zeroBox, zeroBox, zeroBox]
  | .plus => ![d.kBox, zeroBox, d.xpBox, zeroBox, zeroBox]
set_option maxHeartbeats 4000000 in
def slopeBox (d : Data) (side : PlatformCrossingSide) : RatInterval :=
  (evalInterval (d.envelope side)
    (crossingSlopeE logTerms sqrtSteps .affine side)).getD zeroBox
set_option maxHeartbeats 4000000 in
def correctionE (side : PlatformCrossingSide) : HighKIntervalExpr 5 :=
  match side with
  | .minus =>
      .sub e1 (.mul (rhoZeroE sqrtSteps .affine)
        (rhoE sqrtSteps .affine xmE))
  | .plus =>
      .sub e1 (.mul (rhoZeroE sqrtSteps .affine)
        (rhoE sqrtSteps .affine xpE))
set_option maxHeartbeats 4000000 in
def boxes (d : Data) : Fin 5 → RatInterval :=
  ![d.kBox, d.xmBox, d.xpBox,
    ellBox,
    Erdos1038.HighKPlatformIntervalSmoke.piBox]
set_option maxHeartbeats 4000000 in
def rBox (d : Data) : RatInterval :=
  (evalInterval d.boxes (rmaxE derivativeSqrtSteps .affine)).getD zeroBox
set_option maxHeartbeats 4000000 in
def qBox (d : Data) : RatInterval :=
  (evalInterval d.boxes (qmaxE derivativeSqrtSteps .affine)).getD zeroBox
end Data
set_option maxHeartbeats 4000000 in
def derivativeDomain (d : Data) : RatInterval := ⟨3 / 2, d.qCap⟩
set_option maxHeartbeats 4000000 in
def derivativeStep (d : Data) : Rat := (d.qCap - 3 / 2) / 8
set_option maxHeartbeats 4000000 in
def derivativeCell (d : Data) (i : Fin 8) : RatInterval :=
  ⟨3 / 2 + i * derivativeStep d,
    3 / 2 + (i + 1) * derivativeStep d⟩
set_option maxHeartbeats 4000000 in
def derivativeCells (d : Data) : List RatInterval :=
  List.ofFn (derivativeCell d)
set_option maxHeartbeats 4000000 in
structure Geometry (d : Data) : Prop where
  k_lt : d.kLo < d.kHi
  xm_lt : d.xmBox.lo < d.xmBox.hi
  xp_lt : d.xpBox.lo < d.xpBox.hi
  xm_negative : d.xmBox.hi < 0
  xp_positive : 0 < d.xpBox.lo
  edge_hi_positive : 0 < affineEdgeRat d.kHi
  xm_lt_edge_hi : d.xmBox.hi < affineEdgeRat d.kHi
  xp_lt_edge_hi : d.xpBox.hi < affineEdgeRat d.kHi
  edge_lo_lt_two : affineEdgeRat d.kLo < 2
  global_k_lo : affineKBox.lo ≤ d.kLo
  global_k_hi : d.kHi ≤ affineKBox.hi
  global_xm_lo : affineXmBox.lo ≤ d.xmBox.lo
  global_xm_hi : d.xmBox.hi ≤ affineXmBox.hi
  global_xp_lo : affineXpBox.lo ≤ d.xpBox.lo
  global_xp_hi : d.xpBox.hi ≤ affineXpBox.hi
def UniformPenaltyProduct (d : Data) : Prop :=
  ∀ v : Fin 5 → ℝ,
    (∀ i, (d.boxes i).Ordered) →
    (∀ i, (d.boxes i).Contains (v i)) →
    evalReal v piE = Real.pi →
    2 * Real.pi <
      evalReal v (penaltyE scalarLogTerms scalarSqrtSteps .affine) *
        evalReal v (rmaxE scalarSqrtSteps .affine)

theorem uniformPenaltyProduct_of_components
    {d : Data} {qBox rBox : RatInterval} {pLower : Rat}
    (hpenalty : UniformLower d.boxes
      (Erdos1038.HighKPlatformAffineCornerComponents.penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine) pLower)
    (hq : EvalEnclosed d.boxes (qmaxE scalarSqrtSteps .affine) qBox)
    (hr : EvalEnclosed d.boxes (rmaxE scalarSqrtSteps .affine) rBox)
    (hprice : 0 < pLower ∧ 0 < qBox.lo ∧ 0 < rBox.lo ∧
      (44 / 7 : Rat) < pLower * qBox.lo * rBox.lo) :
    UniformPenaltyProduct d := by
  intro v hordered hcontains _hpi
  exact Erdos1038.AffinePenaltyDerivative.penalty_mul_gt_of_component_bounds
    (X := d.boxes) (v := v)
    (logTerms := scalarLogTerms) (sqrtSteps := scalarSqrtSteps)
    (edge := .affine) (qBox := qBox) (rBox := rBox) (pLower := pLower)
    hordered hcontains hpenalty hq hr
    hprice.1 hprice.2.1 hprice.2.2.1 hprice.2.2.2

set_option maxHeartbeats 4000000 in
structure RawChecks (d : Data) : Prop extends Geometry d where
  minusAtLoLeft : evalPositiveCheck
    (d.endpoint .minus d.kLo d.xmBox.lo)
    (crossingWE logTerms sqrtSteps .affine .minus) = true
  minusAtLoRight : evalNegativeCheck
    (d.endpoint .minus d.kLo d.xmBox.hi)
    (crossingWE logTerms sqrtSteps .affine .minus) = true
  minusAtHiLeft : evalPositiveCheck
    (d.endpoint .minus d.kHi d.xmBox.lo)
    (crossingWE logTerms sqrtSteps .affine .minus) = true
  minusAtHiRight : evalNegativeCheck
    (d.endpoint .minus d.kHi d.xmBox.hi)
    (crossingWE logTerms sqrtSteps .affine .minus) = true
  plusAtLoLeft : evalNegativeCheck
    (d.endpoint .plus d.kLo d.xpBox.lo)
    (crossingWE logTerms sqrtSteps .affine .plus) = true
  plusAtLoRight : evalPositiveCheck
    (d.endpoint .plus d.kLo d.xpBox.hi)
    (crossingWE logTerms sqrtSteps .affine .plus) = true
  plusAtHiLeft : evalNegativeCheck
    (d.endpoint .plus d.kHi d.xpBox.lo)
    (crossingWE logTerms sqrtSteps .affine .plus) = true
  plusAtHiRight : evalPositiveCheck
    (d.endpoint .plus d.kHi d.xpBox.hi)
    (crossingWE logTerms sqrtSteps .affine .plus) = true
  minusWx : evalNegativeCheck (d.envelope .minus)
    (crossingWxE sqrtSteps .affine .minus) = true
  plusWx : evalPositiveCheck (d.envelope .plus)
    (crossingWxE sqrtSteps .affine .plus) = true
  minusSlope_eval : evalInterval (d.envelope .minus)
    (crossingSlopeE logTerms sqrtSteps .affine .minus) =
      some (d.slopeBox .minus)
  plusSlope_eval : evalInterval (d.envelope .plus)
    (crossingSlopeE logTerms sqrtSteps .affine .plus) =
      some (d.slopeBox .plus)
  minusSlope_ordered : (d.slopeBox .minus).Ordered
  plusSlope_ordered : (d.slopeBox .plus).Ordered
  minusSlope_negative : (d.slopeBox .minus).hi < 0
  plusSlope_positive : 0 < (d.slopeBox .plus).lo
  minusDiffDomain : diffDomainCheck (d.envelope .minus)
    (crossingWE logTerms sqrtSteps .affine .minus) = true
  plusDiffDomain : diffDomainCheck (d.envelope .plus)
    (crossingWE logTerms sqrtSteps .affine .plus) = true
  minusCorrection : evalNonzeroCheck (d.envelope .minus)
    (Data.correctionE .minus) = true
  plusCorrection : evalNonzeroCheck (d.envelope .plus)
    (Data.correctionE .plus) = true
  qCap_positive : 0 < d.qCap
  qCap_derivative_lower : 3 / 2 < d.qCap
  qCap_le_domain : d.qCap ≤ 309 / 100
  rCap_positive : 0 < d.rCap
  rCap_le_three : d.rCap ≤ 3
  api : evalPositiveCheck d.boxes (apiE scalarSqrtSteps .affine) = true
  qmax : evalPositiveCheck d.boxes (qmaxE scalarSqrtSteps .affine) = true
  rmax : evalPositiveCheck d.boxes (rmaxE scalarSqrtSteps .affine) = true
  rltq : evalNegativeCheck d.boxes
    (.sub (rmaxE scalarSqrtSteps .affine)
      (qmaxE scalarSqrtSteps .affine)) = true
  qcap : evalNegativeCheck d.boxes
    (.sub (qmaxE scalarSqrtSteps .affine) (.rat d.qCap)) = true
  rcap : evalNegativeCheck d.boxes
    (.sub (rmaxE scalarSqrtSteps .affine) (.rat d.rCap)) = true
  ceff : evalNegativeCheck d.boxes
    (ceffE scalarLogTerms scalarSqrtSteps .affine) = true
  corner : UniformPositive d.boxes
    (affineCornerLowerE scalarLogTerms scalarSqrtSteps scalarTrigDoubles
      scalarFourierTerms .affine d.qCap d.rCap)
  penaltyProduct : UniformPenaltyProduct d
set_option maxHeartbeats 4000000 in
def RawCheckTuple (d : Data) : Prop :=
  d.kLo < d.kHi ∧
  d.xmBox.lo < d.xmBox.hi ∧
  d.xpBox.lo < d.xpBox.hi ∧
  d.xmBox.hi < 0 ∧
  0 < d.xpBox.lo ∧
  0 < affineEdgeRat d.kHi ∧
  d.xmBox.hi < affineEdgeRat d.kHi ∧
  d.xpBox.hi < affineEdgeRat d.kHi ∧
  affineEdgeRat d.kLo < 2 ∧
  affineKBox.lo ≤ d.kLo ∧
  d.kHi ≤ affineKBox.hi ∧
  affineXmBox.lo ≤ d.xmBox.lo ∧
  d.xmBox.hi ≤ affineXmBox.hi ∧
  affineXpBox.lo ≤ d.xpBox.lo ∧
  d.xpBox.hi ≤ affineXpBox.hi ∧
  evalPositiveCheck (d.endpoint .minus d.kLo d.xmBox.lo)
    (crossingWE logTerms sqrtSteps .affine .minus) = true ∧
  evalNegativeCheck (d.endpoint .minus d.kLo d.xmBox.hi)
    (crossingWE logTerms sqrtSteps .affine .minus) = true ∧
  evalPositiveCheck (d.endpoint .minus d.kHi d.xmBox.lo)
    (crossingWE logTerms sqrtSteps .affine .minus) = true ∧
  evalNegativeCheck (d.endpoint .minus d.kHi d.xmBox.hi)
    (crossingWE logTerms sqrtSteps .affine .minus) = true ∧
  evalNegativeCheck (d.endpoint .plus d.kLo d.xpBox.lo)
    (crossingWE logTerms sqrtSteps .affine .plus) = true ∧
  evalPositiveCheck (d.endpoint .plus d.kLo d.xpBox.hi)
    (crossingWE logTerms sqrtSteps .affine .plus) = true ∧
  evalNegativeCheck (d.endpoint .plus d.kHi d.xpBox.lo)
    (crossingWE logTerms sqrtSteps .affine .plus) = true ∧
  evalPositiveCheck (d.endpoint .plus d.kHi d.xpBox.hi)
    (crossingWE logTerms sqrtSteps .affine .plus) = true ∧
  evalNegativeCheck (d.envelope .minus)
    (crossingWxE sqrtSteps .affine .minus) = true ∧
  evalPositiveCheck (d.envelope .plus)
    (crossingWxE sqrtSteps .affine .plus) = true ∧
  evalInterval (d.envelope .minus)
    (crossingSlopeE logTerms sqrtSteps .affine .minus) =
      some (d.slopeBox .minus) ∧
  evalInterval (d.envelope .plus)
    (crossingSlopeE logTerms sqrtSteps .affine .plus) =
      some (d.slopeBox .plus) ∧
  (d.slopeBox .minus).lo ≤ (d.slopeBox .minus).hi ∧
  (d.slopeBox .plus).lo ≤ (d.slopeBox .plus).hi ∧
  (d.slopeBox .minus).hi < 0 ∧
  0 < (d.slopeBox .plus).lo ∧
  diffDomainCheck (d.envelope .minus)
    (crossingWE logTerms sqrtSteps .affine .minus) = true ∧
  diffDomainCheck (d.envelope .plus)
    (crossingWE logTerms sqrtSteps .affine .plus) = true ∧
  evalNonzeroCheck (d.envelope .minus) (Data.correctionE .minus) = true ∧
  evalNonzeroCheck (d.envelope .plus) (Data.correctionE .plus) = true ∧
  0 < d.qCap ∧ 3 / 2 < d.qCap ∧ d.qCap ≤ 309 / 100 ∧
  0 < d.rCap ∧ d.rCap ≤ 3 ∧
  evalPositiveCheck d.boxes (apiE scalarSqrtSteps .affine) = true ∧
  evalPositiveCheck d.boxes (qmaxE scalarSqrtSteps .affine) = true ∧
  evalPositiveCheck d.boxes (rmaxE scalarSqrtSteps .affine) = true ∧
  evalNegativeCheck d.boxes
    (.sub (rmaxE scalarSqrtSteps .affine)
      (qmaxE scalarSqrtSteps .affine)) = true ∧
  evalNegativeCheck d.boxes
    (.sub (qmaxE scalarSqrtSteps .affine) (.rat d.qCap)) = true ∧
  evalNegativeCheck d.boxes
    (.sub (rmaxE scalarSqrtSteps .affine) (.rat d.rCap)) = true ∧
  evalNegativeCheck d.boxes
    (ceffE scalarLogTerms scalarSqrtSteps .affine) = true ∧
  UniformPositive d.boxes
    (affineCornerLowerE scalarLogTerms scalarSqrtSteps scalarTrigDoubles
      scalarFourierTerms .affine d.qCap d.rCap) ∧
  UniformPenaltyProduct d
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rawChecks_iff_tuple (d : Data) :
    RawChecks d ↔ RawCheckTuple d := by
  constructor <;> intro h
  · exact ⟨h.k_lt, h.xm_lt, h.xp_lt, h.xm_negative, h.xp_positive,
      h.edge_hi_positive, h.xm_lt_edge_hi, h.xp_lt_edge_hi,
      h.edge_lo_lt_two, h.global_k_lo, h.global_k_hi,
      h.global_xm_lo, h.global_xm_hi, h.global_xp_lo, h.global_xp_hi,
      h.minusAtLoLeft, h.minusAtLoRight, h.minusAtHiLeft,
      h.minusAtHiRight, h.plusAtLoLeft, h.plusAtLoRight,
      h.plusAtHiLeft, h.plusAtHiRight, h.minusWx, h.plusWx,
      h.minusSlope_eval, h.plusSlope_eval, h.minusSlope_ordered,
      h.plusSlope_ordered, h.minusSlope_negative, h.plusSlope_positive,
      h.minusDiffDomain, h.plusDiffDomain, h.minusCorrection,
      h.plusCorrection, h.qCap_positive, h.qCap_derivative_lower,
      h.qCap_le_domain,
      h.rCap_positive, h.rCap_le_three, h.api, h.qmax, h.rmax,
      h.rltq, h.qcap, h.rcap, h.ceff, h.corner, h.penaltyProduct⟩
  · simp only [RawCheckTuple] at h
    rcases h with
      ⟨hk, hxm, hxp, hxmneg, hxppos, hepos, hxme, hxpe, he2,
        hgklo, hgkhi, hgxmlo, hgxmhi, hgxplo, hgxphi,
        hmll, hmlr, hmhl, hmhr, hpll, hplr, hphl, hphr,
        hmwx, hpwx, hmse, hpse, hmso, hpso, hms, hps,
        hmdd, hpdd, hmc, hpc, hqpos, hqlo, hq3, hrpos, hr3,
        hapi, hqmax, hrmax, hrltq, hqcap, hrcap, hceff,
        hcorner, hproduct⟩
    exact {
      k_lt := hk, xm_lt := hxm, xp_lt := hxp,
      xm_negative := hxmneg, xp_positive := hxppos,
      edge_hi_positive := hepos, xm_lt_edge_hi := hxme,
      xp_lt_edge_hi := hxpe, edge_lo_lt_two := he2,
      global_k_lo := hgklo, global_k_hi := hgkhi,
      global_xm_lo := hgxmlo, global_xm_hi := hgxmhi,
      global_xp_lo := hgxplo, global_xp_hi := hgxphi,
      minusAtLoLeft := hmll, minusAtLoRight := hmlr,
      minusAtHiLeft := hmhl, minusAtHiRight := hmhr,
      plusAtLoLeft := hpll, plusAtLoRight := hplr,
      plusAtHiLeft := hphl, plusAtHiRight := hphr,
      minusWx := hmwx, plusWx := hpwx,
      minusSlope_eval := hmse, plusSlope_eval := hpse,
      minusSlope_ordered := hmso, plusSlope_ordered := hpso,
      minusSlope_negative := hms, plusSlope_positive := hps,
      minusDiffDomain := hmdd, plusDiffDomain := hpdd,
      minusCorrection := hmc, plusCorrection := hpc,
      qCap_positive := hqpos, qCap_derivative_lower := hqlo,
      qCap_le_domain := hq3,
      rCap_positive := hrpos, rCap_le_three := hr3,
      api := hapi, qmax := hqmax, rmax := hrmax, rltq := hrltq,
      qcap := hqcap, rcap := hrcap, ceff := hceff, corner := hcorner,
      penaltyProduct := hproduct }
namespace Data
set_option maxHeartbeats 4000000 in
theorem endpoint_ordered (d : Data) (side : PlatformCrossingSide)
    (k x : Rat) : ∀ i, (d.endpoint side k x i).Ordered := by
  intro i
  cases side <;> fin_cases i <;>
    simp [endpoint, zeroBox, point, RatInterval.Ordered]
set_option maxHeartbeats 4000000 in
theorem envelope_ordered (d : Data) (h : Geometry d)
    (side : PlatformCrossingSide) : ∀ i, (d.envelope side i).Ordered := by
  intro i
  cases side <;> fin_cases i <;>
    simp [envelope, kBox, zeroBox, point, RatInterval.Ordered,
      h.k_lt.le, h.xm_lt.le, h.xp_lt.le]
set_option maxHeartbeats 4000000 in
theorem boxes_ordered (d : Data) (h : Geometry d) :
    ∀ i, (d.boxes i).Ordered := by
  intro i
  fin_cases i
  · simpa [boxes, kBox, RatInterval.Ordered] using! h.k_lt.le
  · simpa [boxes, RatInterval.Ordered] using! h.xm_lt.le
  · simpa [boxes, RatInterval.Ordered] using! h.xp_lt.le
  · norm_num [boxes, ellBox, RatInterval.Ordered]
  · simpa [boxes] using!
      Erdos1038.HighKPlatformIntervalSmoke.boxes_ordered 4
set_option maxHeartbeats 4000000 in
theorem endpoint_contains (d : Data) (side : PlatformCrossingSide)
    (k x : Rat) : ∀ i,
    (d.endpoint side k x i).Contains
      (crossingEnvironment side (k : ℝ) (x : ℝ) 0 0 0 i) := by
  intro i
  cases side <;> fin_cases i <;>
    norm_num [endpoint, crossingEnvironment, zeroBox, point,
      RatInterval.Contains]
set_option maxHeartbeats 4000000 in
theorem envelope_contains (d : Data) (side : PlatformCrossingSide)
    {k x : ℝ}
    (hk : k ∈ Icc (d.kLo : ℝ) (d.kHi : ℝ))
    (hx : x ∈ match side with
      | .minus => Icc (d.xmBox.lo : ℝ) (d.xmBox.hi : ℝ)
      | .plus => Icc (d.xpBox.lo : ℝ) (d.xpBox.hi : ℝ)) : ∀ i,
    (d.envelope side i).Contains
      (crossingEnvironment side k x 0 0 0 i) := by
  cases side
  · intro i
    fin_cases i
    · simpa [envelope, kBox, RatInterval.Contains] using! hk
    · simpa [envelope, RatInterval.Contains] using! hx
    · norm_num [envelope, crossingEnvironment, zeroBox, point,
        RatInterval.Contains]
    · norm_num [envelope, crossingEnvironment, zeroBox, point,
        RatInterval.Contains]
    · norm_num [envelope, crossingEnvironment, zeroBox, point,
        RatInterval.Contains]
  · intro i
    fin_cases i
    · simpa [envelope, kBox, RatInterval.Contains] using! hk
    · norm_num [envelope, crossingEnvironment, zeroBox, point,
        RatInterval.Contains]
    · simpa [envelope, RatInterval.Contains] using! hx
    · norm_num [envelope, crossingEnvironment, zeroBox, point,
        RatInterval.Contains]
    · norm_num [envelope, crossingEnvironment, zeroBox, point,
        RatInterval.Contains]
end Data
namespace Data
set_option maxHeartbeats 4000000 in
theorem edge_pos (d : Data) (h : Geometry d) {k : ℝ}
    (hk : k ∈ Icc (d.kLo : ℝ) (d.kHi : ℝ)) :
    0 < highKPlatformEdge .affine k := by
  have hedgeHi : 0 < ((affineEdgeRat d.kHi : Rat) : ℝ) := by
    exact_mod_cast h.edge_hi_positive
  norm_num [affineEdgeRat, highKPlatformEdge] at hedgeHi ⊢
  linarith [hk.2]
set_option maxHeartbeats 4000000 in
theorem edge_lt_two (d : Data) (h : Geometry d) {k : ℝ}
    (hk : k ∈ Icc (d.kLo : ℝ) (d.kHi : ℝ)) :
    highKPlatformEdge .affine k < 2 := by
  have hedgeLo : ((affineEdgeRat d.kLo : Rat) : ℝ) < 2 := by
    exact_mod_cast h.edge_lo_lt_two
  norm_num [affineEdgeRat, highKPlatformEdge] at hedgeLo ⊢
  linarith [hk.1]
set_option maxHeartbeats 4000000 in
theorem minus_lt_edge (d : Data) (h : Geometry d) {k x : ℝ}
    (hk : k ∈ Icc (d.kLo : ℝ) (d.kHi : ℝ))
    (hx : x ∈ Icc (d.xmBox.lo : ℝ) (d.xmBox.hi : ℝ)) :
    x < highKPlatformEdge .affine k := by
  have hedge : (d.xmBox.hi : ℝ) <
      ((affineEdgeRat d.kHi : Rat) : ℝ) := by
    exact_mod_cast h.xm_lt_edge_hi
  norm_num [affineEdgeRat, highKPlatformEdge] at hedge ⊢
  linarith [hk.2, hx.2]
set_option maxHeartbeats 4000000 in
theorem plus_lt_edge (d : Data) (h : Geometry d) {k x : ℝ}
    (hk : k ∈ Icc (d.kLo : ℝ) (d.kHi : ℝ))
    (hx : x ∈ Icc (d.xpBox.lo : ℝ) (d.xpBox.hi : ℝ)) :
    x < highKPlatformEdge .affine k := by
  have hedge : (d.xpBox.hi : ℝ) <
      ((affineEdgeRat d.kHi : Rat) : ℝ) := by
    exact_mod_cast h.xp_lt_edge_hi
  norm_num [affineEdgeRat, highKPlatformEdge] at hedge ⊢
  linarith [hk.2, hx.2]
set_option maxHeartbeats 4000000 in
def minusCertificate (d : Data) (raw : RawChecks d) :
    PlatformCrossingBranchCertificate
      logTerms sqrtSteps .affine .minus where
  atLoLeft := d.endpoint .minus d.kLo d.xmBox.lo
  atLoRight := d.endpoint .minus d.kLo d.xmBox.hi
  atHiLeft := d.endpoint .minus d.kHi d.xmBox.lo
  atHiRight := d.endpoint .minus d.kHi d.xmBox.hi
  envelope := d.envelope .minus
  orientation := .decreasing
  slopeBox := d.slopeBox .minus
  atLoLeft_ordered := d.endpoint_ordered .minus _ _
  atLoRight_ordered := d.endpoint_ordered .minus _ _
  atHiLeft_ordered := d.endpoint_ordered .minus _ _
  atHiRight_ordered := d.endpoint_ordered .minus _ _
  envelope_ordered := d.envelope_ordered raw.toGeometry .minus
  atLo_signs := ⟨evalPositive_of_check raw.minusAtLoLeft,
    evalNegative_of_check raw.minusAtLoRight⟩
  atHi_signs := ⟨evalPositive_of_check raw.minusAtHiLeft,
    evalNegative_of_check raw.minusAtHiRight⟩
  wx_sign := evalNegative_of_check raw.minusWx
  slope_eval := raw.minusSlope_eval
  slope_ordered := raw.minusSlope_ordered
  slope_sign := raw.minusSlope_negative
set_option maxHeartbeats 4000000 in
def plusCertificate (d : Data) (raw : RawChecks d) :
    PlatformCrossingBranchCertificate
      logTerms sqrtSteps .affine .plus where
  atLoLeft := d.endpoint .plus d.kLo d.xpBox.lo
  atLoRight := d.endpoint .plus d.kLo d.xpBox.hi
  atHiLeft := d.endpoint .plus d.kHi d.xpBox.lo
  atHiRight := d.endpoint .plus d.kHi d.xpBox.hi
  envelope := d.envelope .plus
  orientation := .increasing
  slopeBox := d.slopeBox .plus
  atLoLeft_ordered := d.endpoint_ordered .plus _ _
  atLoRight_ordered := d.endpoint_ordered .plus _ _
  atHiLeft_ordered := d.endpoint_ordered .plus _ _
  atHiRight_ordered := d.endpoint_ordered .plus _ _
  envelope_ordered := d.envelope_ordered raw.toGeometry .plus
  atLo_signs := ⟨evalNegative_of_check raw.plusAtLoLeft,
    evalPositive_of_check raw.plusAtLoRight⟩
  atHi_signs := ⟨evalNegative_of_check raw.plusAtHiLeft,
    evalPositive_of_check raw.plusAtHiRight⟩
  wx_sign := evalPositive_of_check raw.plusWx
  slope_eval := raw.plusSlope_eval
  slope_ordered := raw.plusSlope_ordered
  slope_sign := raw.plusSlope_positive
set_option maxHeartbeats 4000000 in
theorem existsUnique_minusBranch (d : Data) (raw : RawChecks d) :
    ∃! root : Icc (d.kLo : ℝ) (d.kHi : ℝ) → ℝ,
      Continuous root ∧ ∀ k,
        root k ∈ Icc (d.xmBox.lo : ℝ) (d.xmBox.hi : ℝ) ∧
          platformExteriorW k (highKPlatformEdge .affine k) (root k) = 0 := by
  apply (d.minusCertificate raw).existsUnique_continuous_crossing
      (other := 0) (ell := 0) (pi := 0)
  · exact_mod_cast raw.k_lt.le
  · exact_mod_cast raw.xm_lt.le
  · simpa [minusCertificate] using!
      d.endpoint_contains .minus d.kLo d.xmBox.lo
  · simpa [minusCertificate] using!
      d.endpoint_contains .minus d.kLo d.xmBox.hi
  · simpa [minusCertificate] using!
      d.endpoint_contains .minus d.kHi d.xmBox.lo
  · simpa [minusCertificate] using!
      d.endpoint_contains .minus d.kHi d.xmBox.hi
  · intro k hk x hx
    simpa [minusCertificate] using! d.envelope_contains .minus hk hx
  · intro x hx
    change x < 0
    have hnegative : (d.xmBox.hi : ℝ) < 0 := by
      exact_mod_cast raw.xm_negative
    exact hx.2.trans_lt hnegative
  · intro k hk
    exact d.edge_pos raw.toGeometry hk
  · intro k hk x hx
    exact d.minus_lt_edge raw.toGeometry hk hx
  · intro k hk
    exact d.edge_lt_two raw.toGeometry hk
  · intro k hk x hx
    have hne := evalReal_ne_zero_of_check
      (d.minusCertificate raw).envelope_ordered
      (d.envelope_contains .minus hk hx) raw.minusCorrection
    simpa [Data.correctionE, highKPlatformEdge, crossingEnvironment,
      HighKIntervalExpr.sub] using! hne
  · intro k hk x hx
    exact diffDomain_of_check
      (d.minusCertificate raw).envelope_ordered
      (d.envelope_contains .minus hk hx)
      (crossingWE logTerms sqrtSteps .affine .minus)
      raw.minusDiffDomain
set_option maxHeartbeats 4000000 in
theorem existsUnique_plusBranch (d : Data) (raw : RawChecks d) :
    ∃! root : Icc (d.kLo : ℝ) (d.kHi : ℝ) → ℝ,
      Continuous root ∧ ∀ k,
        root k ∈ Icc (d.xpBox.lo : ℝ) (d.xpBox.hi : ℝ) ∧
          platformExteriorW k (highKPlatformEdge .affine k) (root k) = 0 := by
  apply (d.plusCertificate raw).existsUnique_continuous_crossing
      (other := 0) (ell := 0) (pi := 0)
  · exact_mod_cast raw.k_lt.le
  · exact_mod_cast raw.xp_lt.le
  · simpa [plusCertificate] using!
      d.endpoint_contains .plus d.kLo d.xpBox.lo
  · simpa [plusCertificate] using!
      d.endpoint_contains .plus d.kLo d.xpBox.hi
  · simpa [plusCertificate] using!
      d.endpoint_contains .plus d.kHi d.xpBox.lo
  · simpa [plusCertificate] using!
      d.endpoint_contains .plus d.kHi d.xpBox.hi
  · intro k hk x hx
    simpa [plusCertificate] using! d.envelope_contains .plus hk hx
  · intro x hx
    change 0 < x
    have hpositive : 0 < (d.xpBox.lo : ℝ) := by
      exact_mod_cast raw.xp_positive
    exact hpositive.trans_le hx.1
  · intro k hk
    exact d.edge_pos raw.toGeometry hk
  · intro k hk x hx
    exact d.plus_lt_edge raw.toGeometry hk hx
  · intro k hk
    exact d.edge_lt_two raw.toGeometry hk
  · intro k hk x hx
    have hne := evalReal_ne_zero_of_check
      (d.plusCertificate raw).envelope_ordered
      (d.envelope_contains .plus hk hx) raw.plusCorrection
    simpa [Data.correctionE, highKPlatformEdge, crossingEnvironment,
      HighKIntervalExpr.sub] using! hne
  · intro k hk x hx
    exact diffDomain_of_check
      (d.plusCertificate raw).envelope_ordered
      (d.envelope_contains .plus hk hx)
      (crossingWE logTerms sqrtSteps .affine .plus)
      raw.plusDiffDomain
set_option maxHeartbeats 4000000 in
theorem nonempty_crossingPair (d : Data) (raw : RawChecks d) :
    Nonempty (ContinuousPlatformCrossingPair .affine
      (d.kLo : ℝ) (d.kHi : ℝ)
      (d.xmBox.lo : ℝ) (d.xmBox.hi : ℝ)
      (d.xpBox.lo : ℝ) (d.xpBox.hi : ℝ)) :=
  exists_crossingPair_of_uniqueBranches
    (d.existsUnique_minusBranch raw) (d.existsUnique_plusBranch raw)
end Data
set_option maxHeartbeats 4000000 in
noncomputable def crossingPair (d : Data) (raw : RawChecks d) :
    ContinuousPlatformCrossingPair .affine
      (d.kLo : ℝ) (d.kHi : ℝ)
      (d.xmBox.lo : ℝ) (d.xmBox.hi : ℝ)
      (d.xpBox.lo : ℝ) (d.xpBox.hi : ℝ) :=
  Classical.choice (d.nonempty_crossingPair raw)
theorem platformAffineCalibration_of_uniformCorner_penaltyProduct
    {X : Fin 5 → RatInterval} {k xm xp ell : ℝ}
    {logTerms sqrtSteps trigDoubles N : ℕ}
    {edge : HighKPlatformEdge} {qCap rCap : Rat}
    (hordered : ∀ i, (X i).Ordered)
    (hcontains : ∀ i,
      (X i).Contains (![k, xm, xp, ell, Real.pi] i))
    (hxm : xm < highKPlatformEdge edge k)
    (hxp : xp < highKPlatformEdge edge k)
    (ha2 : highKPlatformEdge edge k < 2)
    (hN : 0 < N)
    (hqCapPos : 0 < (qCap : ℝ)) (hqCapPi : (qCap : ℝ) ≤ Real.pi)
    (hrCapPos : 0 < (rCap : ℝ)) (hrCapPi : (rCap : ℝ) ≤ Real.pi)
    (haPi : EvalPositive X (apiE sqrtSteps edge))
    (hQmax : EvalPositive X (qmaxE sqrtSteps edge))
    (hRmax : EvalPositive X (rmaxE sqrtSteps edge))
    (hRltQ : EvalNegative X
      (.sub (rmaxE sqrtSteps edge) (qmaxE sqrtSteps edge)))
    (hQcap : EvalNegative X
      (.sub (qmaxE sqrtSteps edge) (.rat qCap)))
    (hRcap : EvalNegative X
      (.sub (rmaxE sqrtSteps edge) (.rat rCap)))
    (hCeff : EvalNegative X (ceffE logTerms sqrtSteps edge))
    (hcorner : UniformPositive X
      (affineCornerLowerE logTerms sqrtSteps trigDoubles N edge qCap rCap))
    (hproduct : ∀ v : Fin 5 → ℝ,
      (∀ i, (X i).Ordered) →
      (∀ i, (X i).Contains (v i)) →
      evalReal v piE = Real.pi →
      2 * Real.pi < evalReal v (penaltyE logTerms sqrtSteps edge) *
        evalReal v (rmaxE sqrtSteps edge)) :
    PlatformAffineCalibration k (highKPlatformEdge edge k) xm xp
      (-1 / platformExteriorWx k (highKPlatformEdge edge k) xm)
      (1 / platformExteriorWx k (highKPlatformEdge edge k) xp)
      (platformEffectiveConstant ell k (highKPlatformEdge edge k) xm xp
        (-1 / platformExteriorWx k (highKPlatformEdge edge k) xm)
        (1 / platformExteriorWx k (highKPlatformEdge edge k) xp)) := by
  let v : Fin 5 → ℝ := ![k, xm, xp, ell, Real.pi]
  have hcontains' : ∀ i, (X i).Contains (v i) := by
    simpa only [v] using hcontains
  have hpi : evalReal v piE = Real.pi := by simp [v]
  have hR : 0 < evalReal v (rmaxE sqrtSteps edge) :=
    evalPositive_sound hordered hcontains' hRmax
  have hUcap : evalReal v (qmaxE sqrtSteps edge) ≤ (qCap : ℝ) := by
    have h := evalNegative_sound hordered hcontains' hQcap
    simpa [HighKIntervalExpr.sub] using! h.le
  have hPR := hproduct v hordered hcontains' hpi
  have hderivativeNeg :=
    Erdos1038.AffinePenaltyDerivative.affineDerivative_neg_on_Ioo_of_penalty_product
      (v := v) (logTerms := logTerms) (sqrtSteps := sqrtSteps) (edge := edge)
      hpi hR (hUcap.trans hqCapPi) hPR
  have hcert :=
    Erdos1038.HighKPlatformAffineSemanticCalibration.affineEdgeCertificate_of_uniformCorner_of_derivative
      hordered hcontains' hN hpi hqCapPos hqCapPi
      hrCapPos hrCapPi haPi hQmax hRmax hRltQ hQcap hRcap hCeff hcorner
      hderivativeNeg
  simpa only [v, PlatformAffineCalibration, capacityE_eval, apiE_eval,
    bpiE_eval sqrtSteps edge hxm hxp ha2,
    ceffE_eval logTerms sqrtSteps edge hxm hxp ha2,
    qmaxE_eval, rmaxE_eval sqrtSteps edge hxm hxp ha2] using! hcert

set_option maxHeartbeats 4000000 in
theorem affineCalibration_along_crossingPair
    (d : Data) (raw : RawChecks d) {ell : ℝ}
    (hell : ellBox.Contains ell) :
    ∀ k : Icc (d.kLo : ℝ) (d.kHi : ℝ),
      PlatformAffineCalibration k (highKPlatformEdge .affine k)
        ((crossingPair d raw).xMinus k)
        ((crossingPair d raw).xPlus k)
        (-1 / platformExteriorWx k (highKPlatformEdge .affine k)
          ((crossingPair d raw).xMinus k))
        (1 / platformExteriorWx k (highKPlatformEdge .affine k)
          ((crossingPair d raw).xPlus k))
        (platformEffectiveConstant ell k (highKPlatformEdge .affine k)
          ((crossingPair d raw).xMinus k)
          ((crossingPair d raw).xPlus k)
          (-1 / platformExteriorWx k (highKPlatformEdge .affine k)
            ((crossingPair d raw).xMinus k))
          (1 / platformExteriorWx k (highKPlatformEdge .affine k)
            ((crossingPair d raw).xPlus k))) := by
  intro k
  apply
    Erdos1038.HighKPlatformAffineCell.platformAffineCalibration_of_uniformCorner_penaltyProduct
      (X := d.boxes) (qCap := d.qCap) (rCap := d.rCap)
      (logTerms := scalarLogTerms) (sqrtSteps := scalarSqrtSteps)
      (trigDoubles := scalarTrigDoubles) (N := scalarFourierTerms)
  · exact d.boxes_ordered raw.toGeometry
  · intro i
    fin_cases i
    · change (d.kLo : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (d.kHi : ℝ)
      exact k.property
    · simpa [Data.boxes, RatInterval.Contains] using!
        (crossingPair d raw).xMinus_mem k
    · simpa [Data.boxes, RatInterval.Contains] using!
        (crossingPair d raw).xPlus_mem k
    · simpa [Data.boxes] using! hell
    · simpa [Data.boxes] using!
        Erdos1038.HighKPlatformIntervalSmoke.pi_mem_piBox
  · exact d.minus_lt_edge raw.toGeometry k.property
      ((crossingPair d raw).xMinus_mem k)
  · exact d.plus_lt_edge raw.toGeometry k.property
      ((crossingPair d raw).xPlus_mem k)
  · exact d.edge_lt_two raw.toGeometry k.property
  · norm_num [scalarFourierTerms, scalarPrecision]
  · exact_mod_cast raw.qCap_positive
  · have hcap : (d.qCap : ℝ) ≤ ((309 / 100 : Rat) : ℝ) := by
      exact_mod_cast raw.qCap_le_domain
    have hpi := Real.pi_gt_d20
    norm_num at hpi ⊢
    linarith
  · exact_mod_cast raw.rCap_positive
  · have hcap : (d.rCap : ℝ) ≤ 3 := by
      exact_mod_cast raw.rCap_le_three
    exact hcap.trans Real.pi_gt_three.le
  · exact evalPositive_of_check raw.api
  · exact evalPositive_of_check raw.qmax
  · exact evalPositive_of_check raw.rmax
  · exact evalNegative_of_check raw.rltq
  · exact evalNegative_of_check raw.qcap
  · exact evalNegative_of_check raw.rcap
  · exact evalNegative_of_check raw.ceff
  · exact raw.corner
  · exact raw.penaltyProduct
namespace Data
set_option maxHeartbeats 4000000 in
theorem parameter_mem_global (d : Data) (h : Geometry d)
    (k : Icc (d.kLo : ℝ) (d.kHi : ℝ)) :
    (k : ℝ) ∈ Icc (affineKBox.lo : ℝ) (affineKBox.hi : ℝ) := by
  have hlo : (affineKBox.lo : ℝ) ≤ (d.kLo : ℝ) := by
    exact_mod_cast h.global_k_lo
  have hhi : (d.kHi : ℝ) ≤ (affineKBox.hi : ℝ) := by
    exact_mod_cast h.global_k_hi
  exact ⟨hlo.trans k.property.1, k.property.2.trans hhi⟩
set_option maxHeartbeats 4000000 in
theorem minusBox_subset_global (d : Data) (h : Geometry d) :
    Icc (d.xmBox.lo : ℝ) (d.xmBox.hi : ℝ) ⊆
      Icc (affineXmBox.lo : ℝ) (affineXmBox.hi : ℝ) := by
  intro x hx
  have hlo : (affineXmBox.lo : ℝ) ≤ (d.xmBox.lo : ℝ) := by
    exact_mod_cast h.global_xm_lo
  have hhi : (d.xmBox.hi : ℝ) ≤ (affineXmBox.hi : ℝ) := by
    exact_mod_cast h.global_xm_hi
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩
set_option maxHeartbeats 4000000 in
theorem plusBox_subset_global (d : Data) (h : Geometry d) :
    Icc (d.xpBox.lo : ℝ) (d.xpBox.hi : ℝ) ⊆
      Icc (affineXpBox.lo : ℝ) (affineXpBox.hi : ℝ) := by
  intro x hx
  have hlo : (affineXpBox.lo : ℝ) ≤ (d.xpBox.lo : ℝ) := by
    exact_mod_cast h.global_xp_lo
  have hhi : (d.xpBox.hi : ℝ) ≤ (affineXpBox.hi : ℝ) := by
    exact_mod_cast h.global_xp_hi
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩
end Data
set_option maxHeartbeats 4000000 in
theorem globalCrossingPair_eq_localPair (d : Data) (raw : RawChecks d) :
    (∀ k : Icc (d.kLo : ℝ) (d.kHi : ℝ),
      affineCrossingPair.xMinus
          ⟨k, d.parameter_mem_global raw.toGeometry k⟩ =
        (crossingPair d raw).xMinus k) ∧
    (∀ k : Icc (d.kLo : ℝ) (d.kHi : ℝ),
      affineCrossingPair.xPlus
          ⟨k, d.parameter_mem_global raw.toGeometry k⟩ =
        (crossingPair d raw).xPlus k) := by
  exact affineCrossingPair_eq_tightPair (crossingPair d raw)
    (d.parameter_mem_global raw.toGeometry)
    (d.minusBox_subset_global raw.toGeometry)
    (d.plusBox_subset_global raw.toGeometry)
set_option maxHeartbeats 4000000 in
theorem affineCalibration_along_globalCrossingPair
    (d : Data) (raw : RawChecks d) {ell : ℝ}
    (hell : ellBox.Contains ell) :
    ∀ k : Icc (d.kLo : ℝ) (d.kHi : ℝ),
      PlatformAffineCalibration k (highKPlatformEdge .affine k)
        (affineCrossingPair.xMinus
          ⟨k, d.parameter_mem_global raw.toGeometry k⟩)
        (affineCrossingPair.xPlus
          ⟨k, d.parameter_mem_global raw.toGeometry k⟩)
        (-1 / platformExteriorWx k (highKPlatformEdge .affine k)
          (affineCrossingPair.xMinus
            ⟨k, d.parameter_mem_global raw.toGeometry k⟩))
        (1 / platformExteriorWx k (highKPlatformEdge .affine k)
          (affineCrossingPair.xPlus
            ⟨k, d.parameter_mem_global raw.toGeometry k⟩))
        (platformEffectiveConstant ell k (highKPlatformEdge .affine k)
          (affineCrossingPair.xMinus
            ⟨k, d.parameter_mem_global raw.toGeometry k⟩)
          (affineCrossingPair.xPlus
            ⟨k, d.parameter_mem_global raw.toGeometry k⟩)
          (-1 / platformExteriorWx k (highKPlatformEdge .affine k)
            (affineCrossingPair.xMinus
              ⟨k, d.parameter_mem_global raw.toGeometry k⟩))
          (1 / platformExteriorWx k (highKPlatformEdge .affine k)
            (affineCrossingPair.xPlus
              ⟨k, d.parameter_mem_global raw.toGeometry k⟩))) := by
  intro k
  exact platformAffineCalibration_transfer_crossingPair
    affineCrossingPair (crossingPair d raw)
    (d.parameter_mem_global raw.toGeometry) k
    ((globalCrossingPair_eq_localPair d raw).1 k)
    ((globalCrossingPair_eq_localPair d raw).2 k)
    (affineCalibration_along_crossingPair d raw hell k)
end Erdos1038.HighKPlatformAffineCell
end
section
namespace Erdos1038.HighKPlatformAffineTableData
open Erdos1038 RatInterval
open Erdos1038.HighKPlatformAffineCell
set_option maxRecDepth 100000 in
def xmBox : Fin cellCount → RatInterval := ![
  ⟨-529477216924859 / 1000000000000000, -528928450561710 / 1000000000000000⟩,
  ⟨-530024814424707 / 1000000000000000, -529477216924856 / 1000000000000000⟩,
  ⟨-530571246641613 / 1000000000000000, -530024814424704 / 1000000000000000⟩,
  ⟨-531116517141625 / 1000000000000000, -530571246641610 / 1000000000000000⟩,
  ⟨-531660629476545 / 1000000000000000, -531116517141622 / 1000000000000000⟩,
  ⟨-532203587183993 / 1000000000000000, -531660629476542 / 1000000000000000⟩,
  ⟨-532745393787475 / 1000000000000000, -532203587183990 / 1000000000000000⟩,
  ⟨-533286052796441 / 1000000000000000, -532745393787472 / 1000000000000000⟩,
  ⟨-533825567706354 / 1000000000000000, -533286052796438 / 1000000000000000⟩,
  ⟨-534363941998750 / 1000000000000000, -533825567706351 / 1000000000000000⟩,
  ⟨-534901179141302 / 1000000000000000, -534363941998747 / 1000000000000000⟩,
  ⟨-535437282587886 / 1000000000000000, -534901179141299 / 1000000000000000⟩,
  ⟨-535972255778637 / 1000000000000000, -535437282587883 / 1000000000000000⟩,
  ⟨-536506102140016 / 1000000000000000, -535972255778634 / 1000000000000000⟩,
  ⟨-537038825084873 / 1000000000000000, -536506102140013 / 1000000000000000⟩,
  ⟨-537570428012504 / 1000000000000000, -537038825084870 / 1000000000000000⟩,
  ⟨-538100914308718 / 1000000000000000, -537570428012501 / 1000000000000000⟩,
  ⟨-538630287345891 / 1000000000000000, -538100914308715 / 1000000000000000⟩,
  ⟨-539158550483037 / 1000000000000000, -538630287345888 / 1000000000000000⟩,
  ⟨-539685707065858 / 1000000000000000, -539158550483034 / 1000000000000000⟩,
  ⟨-540211760426812 / 1000000000000000, -539685707065855 / 1000000000000000⟩,
  ⟨-540736713885170 / 1000000000000000, -540211760426809 / 1000000000000000⟩,
  ⟨-541260570747075 / 1000000000000000, -540736713885167 / 1000000000000000⟩,
  ⟨-541783334305606 / 1000000000000000, -541260570747072 / 1000000000000000⟩,
  ⟨-542305007840831 / 1000000000000000, -541783334305603 / 1000000000000000⟩,
  ⟨-542825594619870 / 1000000000000000, -542305007840828 / 1000000000000000⟩,
  ⟨-543345097896955 / 1000000000000000, -542825594619867 / 1000000000000000⟩,
  ⟨-543863520913484 / 1000000000000000, -543345097896952 / 1000000000000000⟩,
  ⟨-544380866898084 / 1000000000000000, -543863520913481 / 1000000000000000⟩,
  ⟨-544897139066665 / 1000000000000000, -544380866898081 / 1000000000000000⟩,
  ⟨-545412340622481 / 1000000000000000, -544897139066662 / 1000000000000000⟩,
  ⟨-545926474756185 / 1000000000000000, -545412340622478 / 1000000000000000⟩,
  ⟨-546439544645888 / 1000000000000000, -545926474756182 / 1000000000000000⟩,
  ⟨-546951553457214 / 1000000000000000, -546439544645885 / 1000000000000000⟩,
  ⟨-547462504343359 / 1000000000000000, -546951553457211 / 1000000000000000⟩,
  ⟨-547972400445147 / 1000000000000000, -547462504343356 / 1000000000000000⟩,
  ⟨-548481244891083 / 1000000000000000, -547972400445144 / 1000000000000000⟩,
  ⟨-548989040797413 / 1000000000000000, -548481244891080 / 1000000000000000⟩,
  ⟨-549495791268178 / 1000000000000000, -548989040797410 / 1000000000000000⟩,
  ⟨-550001499395269 / 1000000000000000, -549495791268175 / 1000000000000000⟩,
  ⟨-550506168258482 / 1000000000000000, -550001499395266 / 1000000000000000⟩,
  ⟨-551009800925575 / 1000000000000000, -550506168258479 / 1000000000000000⟩,
  ⟨-551512400452318 / 1000000000000000, -551009800925572 / 1000000000000000⟩,
  ⟨-552013969882554 / 1000000000000000, -551512400452315 / 1000000000000000⟩,
  ⟨-552514512248246 / 1000000000000000, -552013969882551 / 1000000000000000⟩,
  ⟨-553014030569538 / 1000000000000000, -552514512248243 / 1000000000000000⟩,
  ⟨-553512527854801 / 1000000000000000, -553014030569535 / 1000000000000000⟩,
  ⟨-554010007100693 / 1000000000000000, -553512527854798 / 1000000000000000⟩,
  ⟨-554506471292209 / 1000000000000000, -554010007100690 / 1000000000000000⟩,
  ⟨-555001923402733 / 1000000000000000, -554506471292206 / 1000000000000000⟩,
  ⟨-555496366394094 / 1000000000000000, -555001923402730 / 1000000000000000⟩,
  ⟨-555989803216613 / 1000000000000000, -555496366394091 / 1000000000000000⟩,
  ⟨-556482236809161 / 1000000000000000, -555989803216610 / 1000000000000000⟩,
  ⟨-556973670099208 / 1000000000000000, -556482236809158 / 1000000000000000⟩,
  ⟨-557464106002873 / 1000000000000000, -556973670099205 / 1000000000000000⟩,
  ⟨-557953547424980 / 1000000000000000, -557464106002870 / 1000000000000000⟩,
  ⟨-558441997259103 / 1000000000000000, -557953547424977 / 1000000000000000⟩,
  ⟨-558929458387622 / 1000000000000000, -558441997259100 / 1000000000000000⟩,
  ⟨-559415933681773 / 1000000000000000, -558929458387619 / 1000000000000000⟩,
  ⟨-559901426001695 / 1000000000000000, -559415933681770 / 1000000000000000⟩,
  ⟨-560385938196483 / 1000000000000000, -559901426001692 / 1000000000000000⟩,
  ⟨-560869473104238 / 1000000000000000, -560385938196480 / 1000000000000000⟩,
  ⟨-561352033552117 / 1000000000000000, -560869473104235 / 1000000000000000⟩,
  ⟨-561833622356378 / 1000000000000000, -561352033552114 / 1000000000000000⟩,
  ⟨-562314242322437 / 1000000000000000, -561833622356375 / 1000000000000000⟩,
  ⟨-562793896244909 / 1000000000000000, -562314242322434 / 1000000000000000⟩,
  ⟨-563272586907663 / 1000000000000000, -562793896244906 / 1000000000000000⟩,
  ⟨-563750317083866 / 1000000000000000, -563272586907660 / 1000000000000000⟩,
  ⟨-564227089536035 / 1000000000000000, -563750317083863 / 1000000000000000⟩,
  ⟨-564702907016082 / 1000000000000000, -564227089536032 / 1000000000000000⟩,
  ⟨-565177772265363 / 1000000000000000, -564702907016079 / 1000000000000000⟩,
  ⟨-565651688014727 / 1000000000000000, -565177772265360 / 1000000000000000⟩,
  ⟨-566124656984560 / 1000000000000000, -565651688014724 / 1000000000000000⟩,
  ⟨-566596681884836 / 1000000000000000, -566124656984557 / 1000000000000000⟩,
  ⟨-567067765415160 / 1000000000000000, -566596681884833 / 1000000000000000⟩,
  ⟨-567537910264819 / 1000000000000000, -567067765415157 / 1000000000000000⟩,
  ⟨-568007119112825 / 1000000000000000, -567537910264816 / 1000000000000000⟩,
  ⟨-568475394627961 / 1000000000000000, -568007119112822 / 1000000000000000⟩,
  ⟨-568942739468831 / 1000000000000000, -568475394627958 / 1000000000000000⟩,
  ⟨-569409156283901 / 1000000000000000, -568942739468828 / 1000000000000000⟩,
  ⟨-569874647711547 / 1000000000000000, -569409156283898 / 1000000000000000⟩,
  ⟨-570339216380102 / 1000000000000000, -569874647711544 / 1000000000000000⟩,
  ⟨-570802864907895 / 1000000000000000, -570339216380099 / 1000000000000000⟩,
  ⟨-571265595903305 / 1000000000000000, -570802864907892 / 1000000000000000⟩,
  ⟨-571727411964797 / 1000000000000000, -571265595903302 / 1000000000000000⟩,
  ⟨-572188315680972 / 1000000000000000, -571727411964794 / 1000000000000000⟩,
  ⟨-572648309630607 / 1000000000000000, -572188315680969 / 1000000000000000⟩,
  ⟨-573107396382704 / 1000000000000000, -572648309630604 / 1000000000000000⟩,
  ⟨-573565578496530 / 1000000000000000, -573107396382701 / 1000000000000000⟩,
  ⟨-574022858521663 / 1000000000000000, -573565578496527 / 1000000000000000⟩,
  ⟨-574479238998032 / 1000000000000000, -574022858521660 / 1000000000000000⟩,
  ⟨-574934722455963 / 1000000000000000, -574479238998029 / 1000000000000000⟩,
  ⟨-575389311416223 / 1000000000000000, -574934722455960 / 1000000000000000⟩,
  ⟨-575843008390059 / 1000000000000000, -575389311416220 / 1000000000000000⟩,
  ⟨-576295815879244 / 1000000000000000, -575843008390056 / 1000000000000000⟩,
  ⟨-576747736376116 / 1000000000000000, -576295815879241 / 1000000000000000⟩,
  ⟨-577198772363625 / 1000000000000000, -576747736376113 / 1000000000000000⟩,
  ⟨-577648926315369 / 1000000000000000, -577198772363622 / 1000000000000000⟩,
  ⟨-578098200695640 / 1000000000000000, -577648926315366 / 1000000000000000⟩,
  ⟨-578546597959465 / 1000000000000000, -578098200695637 / 1000000000000000⟩,
  ⟨-578994120552645 / 1000000000000000, -578546597959462 / 1000000000000000⟩,
  ⟨-579440770911798 / 1000000000000000, -578994120552642 / 1000000000000000⟩,
  ⟨-579886551464401 / 1000000000000000, -579440770911795 / 1000000000000000⟩,
  ⟨-580331464628826 / 1000000000000000, -579886551464398 / 1000000000000000⟩,
  ⟨-580775512814386 / 1000000000000000, -580331464628823 / 1000000000000000⟩,
  ⟨-581218698421373 / 1000000000000000, -580775512814383 / 1000000000000000⟩,
  ⟨-581661023841098 / 1000000000000000, -581218698421370 / 1000000000000000⟩,
  ⟨-582102491455930 / 1000000000000000, -581661023841095 / 1000000000000000⟩,
  ⟨-582543103639338 / 1000000000000000, -582102491455927 / 1000000000000000⟩,
  ⟨-582982862755928 / 1000000000000000, -582543103639335 / 1000000000000000⟩,
  ⟨-583421771161484 / 1000000000000000, -582982862755925 / 1000000000000000⟩,
  ⟨-583859831203007 / 1000000000000000, -583421771161481 / 1000000000000000⟩,
  ⟨-584297045218755 / 1000000000000000, -583859831203004 / 1000000000000000⟩,
  ⟨-584733415538277 / 1000000000000000, -584297045218752 / 1000000000000000⟩,
  ⟨-585168944482457 / 1000000000000000, -584733415538274 / 1000000000000000⟩,
  ⟨-585603634363551 / 1000000000000000, -585168944482454 / 1000000000000000⟩,
  ⟨-586037487485223 / 1000000000000000, -585603634363548 / 1000000000000000⟩,
  ⟨-586470506142584 / 1000000000000000, -586037487485220 / 1000000000000000⟩,
  ⟨-586902692622234 / 1000000000000000, -586470506142581 / 1000000000000000⟩,
  ⟨-587334049202290 / 1000000000000000, -586902692622231 / 1000000000000000⟩,
  ⟨-587764578152434 / 1000000000000000, -587334049202287 / 1000000000000000⟩,
  ⟨-588194281733945 / 1000000000000000, -587764578152431 / 1000000000000000⟩,
  ⟨-588623162199733 / 1000000000000000, -588194281733942 / 1000000000000000⟩,
  ⟨-589051221794384 / 1000000000000000, -588623162199730 / 1000000000000000⟩,
  ⟨-589478462754190 / 1000000000000000, -589051221794381 / 1000000000000000⟩,
  ⟨-589904887307187 / 1000000000000000, -589478462754187 / 1000000000000000⟩,
  ⟨-590330497673194 / 1000000000000000, -589904887307184 / 1000000000000000⟩,
  ⟨-590755296063846 / 1000000000000000, -590330497673191 / 1000000000000000⟩,
  ⟨-591179284682631 / 1000000000000000, -590755296063843 / 1000000000000000⟩,
  ⟨-591602465724927 / 1000000000000000, -591179284682628 / 1000000000000000⟩,
  ⟨-592024841378035 / 1000000000000000, -591602465724924 / 1000000000000000⟩,
  ⟨-592446413821219 / 1000000000000000, -592024841378032 / 1000000000000000⟩,
  ⟨-592867185225734 / 1000000000000000, -592446413821216 / 1000000000000000⟩,
  ⟨-593287157754869 / 1000000000000000, -592867185225731 / 1000000000000000⟩,
  ⟨-593706333563977 / 1000000000000000, -593287157754866 / 1000000000000000⟩,
  ⟨-594124714800512 / 1000000000000000, -593706333563974 / 1000000000000000⟩,
  ⟨-594542303604061 / 1000000000000000, -594124714800509 / 1000000000000000⟩,
  ⟨-594959102106382 / 1000000000000000, -594542303604058 / 1000000000000000⟩,
  ⟨-595375112431434 / 1000000000000000, -594959102106379 / 1000000000000000⟩,
  ⟨-595790336695417 / 1000000000000000, -595375112431431 / 1000000000000000⟩,
  ⟨-596204777006799 / 1000000000000000, -595790336695414 / 1000000000000000⟩,
  ⟨-596618435466356 / 1000000000000000, -596204777006796 / 1000000000000000⟩,
  ⟨-597031314167199 / 1000000000000000, -596618435466353 / 1000000000000000⟩,
  ⟨-597443415194814 / 1000000000000000, -597031314167196 / 1000000000000000⟩,
  ⟨-597854740627092 / 1000000000000000, -597443415194811 / 1000000000000000⟩,
  ⟨-598265292534362 / 1000000000000000, -597854740627089 / 1000000000000000⟩,
  ⟨-598675072979424 / 1000000000000000, -598265292534359 / 1000000000000000⟩,
  ⟨-599084084017582 / 1000000000000000, -598675072979421 / 1000000000000000⟩,
  ⟨-599492327696677 / 1000000000000000, -599084084017579 / 1000000000000000⟩,
  ⟨-599899806057121 / 1000000000000000, -599492327696674 / 1000000000000000⟩,
  ⟨-600306521131923 / 1000000000000000, -599899806057118 / 1000000000000000⟩,
  ⟨-600712474946730 / 1000000000000000, -600306521131920 / 1000000000000000⟩,
  ⟨-601117669519852 / 1000000000000000, -600712474946727 / 1000000000000000⟩,
  ⟨-601522106862296 / 1000000000000000, -601117669519849 / 1000000000000000⟩,
  ⟨-601925788977800 / 1000000000000000, -601522106862293 / 1000000000000000⟩,
  ⟨-602328717862861 / 1000000000000000, -601925788977797 / 1000000000000000⟩,
  ⟨-602730895506767 / 1000000000000000, -602328717862858 / 1000000000000000⟩,
  ⟨-603132323891631 / 1000000000000000, -602730895506764 / 1000000000000000⟩,
  ⟨-603533004992418 / 1000000000000000, -603132323891628 / 1000000000000000⟩,
  ⟨-603932940776979 / 1000000000000000, -603533004992415 / 1000000000000000⟩,
  ⟨-604332133206079 / 1000000000000000, -603932940776976 / 1000000000000000⟩,
  ⟨-604730584233432 / 1000000000000000, -604332133206076 / 1000000000000000⟩,
  ⟨-605128295805726 / 1000000000000000, -604730584233429 / 1000000000000000⟩,
  ⟨-605525269862657 / 1000000000000000, -605128295805723 / 1000000000000000⟩,
  ⟨-605921508336956 / 1000000000000000, -605525269862654 / 1000000000000000⟩,
  ⟨-606317013154424 / 1000000000000000, -605921508336953 / 1000000000000000⟩,
  ⟨-606711786233957 / 1000000000000000, -606317013154421 / 1000000000000000⟩,
  ⟨-607105829487577 / 1000000000000000, -606711786233954 / 1000000000000000⟩,
  ⟨-607499144820462 / 1000000000000000, -607105829487574 / 1000000000000000⟩,
  ⟨-607891734130977 / 1000000000000000, -607499144820459 / 1000000000000000⟩,
  ⟨-608283599310700 / 1000000000000000, -607891734130974 / 1000000000000000⟩,
  ⟨-608674742244453 / 1000000000000000, -608283599310697 / 1000000000000000⟩,
  ⟨-609065164810331 / 1000000000000000, -608674742244450 / 1000000000000000⟩,
  ⟨-609454868879729 / 1000000000000000, -609065164810328 / 1000000000000000⟩,
  ⟨-609843856317375 / 1000000000000000, -609454868879726 / 1000000000000000⟩,
  ⟨-610232128981353 / 1000000000000000, -609843856317372 / 1000000000000000⟩,
  ⟨-610619688723135 / 1000000000000000, -610232128981350 / 1000000000000000⟩,
  ⟨-611006537387609 / 1000000000000000, -610619688723132 / 1000000000000000⟩,
  ⟨-611392676813106 / 1000000000000000, -611006537387606 / 1000000000000000⟩,
  ⟨-611778108831427 / 1000000000000000, -611392676813103 / 1000000000000000⟩,
  ⟨-612162835267874 / 1000000000000000, -611778108831424 / 1000000000000000⟩,
  ⟨-612546857941276 / 1000000000000000, -612162835267871 / 1000000000000000⟩,
  ⟨-612930178664016 / 1000000000000000, -612546857941273 / 1000000000000000⟩,
  ⟨-613312799242058 / 1000000000000000, -612930178664013 / 1000000000000000⟩,
  ⟨-613694721474977 / 1000000000000000, -613312799242055 / 1000000000000000⟩,
  ⟨-614075947155984 / 1000000000000000, -613694721474974 / 1000000000000000⟩,
  ⟨-614456478071953 / 1000000000000000, -614075947155981 / 1000000000000000⟩,
  ⟨-614836316003449 / 1000000000000000, -614456478071950 / 1000000000000000⟩,
  ⟨-615215462724752 / 1000000000000000, -614836316003446 / 1000000000000000⟩,
  ⟨-615593920003890 / 1000000000000000, -615215462724749 / 1000000000000000⟩,
  ⟨-615971689602658 / 1000000000000000, -615593920003887 / 1000000000000000⟩,
  ⟨-616348773276648 / 1000000000000000, -615971689602655 / 1000000000000000⟩,
  ⟨-616725172775276 / 1000000000000000, -616348773276645 / 1000000000000000⟩,
  ⟨-617100889841806 / 1000000000000000, -616725172775273 / 1000000000000000⟩,
  ⟨-617475926213379 / 1000000000000000, -617100889841803 / 1000000000000000⟩,
  ⟨-617850283621036 / 1000000000000000, -617475926213376 / 1000000000000000⟩,
  ⟨-618223963789742 / 1000000000000000, -617850283621033 / 1000000000000000⟩,
  ⟨-618596968438419 / 1000000000000000, -618223963789739 / 1000000000000000⟩,
  ⟨-618969299279964 / 1000000000000000, -618596968438416 / 1000000000000000⟩,
  ⟨-619340958021277 / 1000000000000000, -618969299279961 / 1000000000000000⟩,
  ⟨-619711946363288 / 1000000000000000, -619340958021274 / 1000000000000000⟩,
  ⟨-620082266000979 / 1000000000000000, -619711946363285 / 1000000000000000⟩,
  ⟨-620451918623412 / 1000000000000000, -620082266000976 / 1000000000000000⟩,
  ⟨-620820905913752 / 1000000000000000, -620451918623409 / 1000000000000000⟩,
  ⟨-621189229549290 / 1000000000000000, -620820905913749 / 1000000000000000⟩,
  ⟨-621556891201474 / 1000000000000000, -621189229549287 / 1000000000000000⟩,
  ⟨-621923892535926 / 1000000000000000, -621556891201471 / 1000000000000000⟩,
  ⟨-622290235212472 / 1000000000000000, -621923892535923 / 1000000000000000⟩,
  ⟨-622655920885161 / 1000000000000000, -622290235212469 / 1000000000000000⟩,
  ⟨-623020951202297 / 1000000000000000, -622655920885158 / 1000000000000000⟩,
  ⟨-623385327806453 / 1000000000000000, -623020951202294 / 1000000000000000⟩,
  ⟨-623749052334504 / 1000000000000000, -623385327806450 / 1000000000000000⟩,
  ⟨-624112126417645 / 1000000000000000, -623749052334501 / 1000000000000000⟩,
  ⟨-624474551681419 / 1000000000000000, -624112126417642 / 1000000000000000⟩,
  ⟨-624836329745735 / 1000000000000000, -624474551681416 / 1000000000000000⟩,
  ⟨-625197462224897 / 1000000000000000, -624836329745732 / 1000000000000000⟩,
  ⟨-625557950727625 / 1000000000000000, -625197462224894 / 1000000000000000⟩,
  ⟨-625917796857078 / 1000000000000000, -625557950727622 / 1000000000000000⟩,
  ⟨-626277002210878 / 1000000000000000, -625917796857075 / 1000000000000000⟩,
  ⟨-626635568381131 / 1000000000000000, -626277002210875 / 1000000000000000⟩,
  ⟨-626993496954454 / 1000000000000000, -626635568381128 / 1000000000000000⟩,
  ⟨-627350789511993 / 1000000000000000, -626993496954451 / 1000000000000000⟩,
  ⟨-627707447629448 / 1000000000000000, -627350789511990 / 1000000000000000⟩,
  ⟨-628063472877098 / 1000000000000000, -627707447629445 / 1000000000000000⟩,
  ⟨-628418866819819 / 1000000000000000, -628063472877095 / 1000000000000000⟩,
  ⟨-628773631017107 / 1000000000000000, -628418866819816 / 1000000000000000⟩,
  ⟨-629127767023105 / 1000000000000000, -628773631017104 / 1000000000000000⟩,
  ⟨-629481276386619 / 1000000000000000, -629127767023102 / 1000000000000000⟩,
  ⟨-629834160651145 / 1000000000000000, -629481276386616 / 1000000000000000⟩,
  ⟨-630186421354887 / 1000000000000000, -629834160651142 / 1000000000000000⟩,
  ⟨-630538060030780 / 1000000000000000, -630186421354884 / 1000000000000000⟩,
  ⟨-630889078206515 / 1000000000000000, -630538060030777 / 1000000000000000⟩,
  ⟨-631239477404556 / 1000000000000000, -630889078206512 / 1000000000000000⟩,
  ⟨-631589259142164 / 1000000000000000, -631239477404553 / 1000000000000000⟩,
  ⟨-631938424931417 / 1000000000000000, -631589259142161 / 1000000000000000⟩,
  ⟨-632286976279233 / 1000000000000000, -631938424931414 / 1000000000000000⟩,
  ⟨-632634914687391 / 1000000000000000, -632286976279230 / 1000000000000000⟩,
  ⟨-632982241652550 / 1000000000000000, -632634914687388 / 1000000000000000⟩,
  ⟨-633328958666272 / 1000000000000000, -632982241652547 / 1000000000000000⟩,
  ⟨-633675067215043 / 1000000000000000, -633328958666269 / 1000000000000000⟩,
  ⟨-634020568780292 / 1000000000000000, -633675067215040 / 1000000000000000⟩,
  ⟨-634365464838415 / 1000000000000000, -634020568780289 / 1000000000000000⟩,
  ⟨-634709756860791 / 1000000000000000, -634365464838412 / 1000000000000000⟩,
  ⟨-635053446313806 / 1000000000000000, -634709756860788 / 1000000000000000⟩,
  ⟨-635396534658874 / 1000000000000000, -635053446313803 / 1000000000000000⟩,
  ⟨-635739023352453 / 1000000000000000, -635396534658871 / 1000000000000000⟩,
  ⟨-636080913846071 / 1000000000000000, -635739023352450 / 1000000000000000⟩,
  ⟨-636422207586340 / 1000000000000000, -636080913846068 / 1000000000000000⟩,
  ⟨-636762906014980 / 1000000000000000, -636422207586337 / 1000000000000000⟩,
  ⟨-637103010568840 / 1000000000000000, -636762906014977 / 1000000000000000⟩,
  ⟨-637442522679914 / 1000000000000000, -637103010568837 / 1000000000000000⟩,
  ⟨-637781443775363 / 1000000000000000, -637442522679911 / 1000000000000000⟩,
  ⟨-638119775277534 / 1000000000000000, -637781443775360 / 1000000000000000⟩,
  ⟨-638457518603981 / 1000000000000000, -638119775277531 / 1000000000000000⟩,
  ⟨-638794675167481 / 1000000000000000, -638457518603978 / 1000000000000000⟩,
  ⟨-639131246376058 / 1000000000000000, -638794675167478 / 1000000000000000⟩,
  ⟨-639467233632998 / 1000000000000000, -639131246376055 / 1000000000000000⟩,
  ⟨-639802638336872 / 1000000000000000, -639467233632995 / 1000000000000000⟩,
  ⟨-640137461881551 / 1000000000000000, -639802638336869 / 1000000000000000⟩,
  ⟨-640471705656229 / 1000000000000000, -640137461881548 / 1000000000000000⟩,
  ⟨-640805371045440 / 1000000000000000, -640471705656226 / 1000000000000000⟩,
  ⟨-641138459429076 / 1000000000000000, -640805371045437 / 1000000000000000⟩,
  ⟨-641470972182406 / 1000000000000000, -641138459429073 / 1000000000000000⟩,
  ⟨-641802910676097 / 1000000000000000, -641470972182403 / 1000000000000000⟩
]
set_option maxRecDepth 100000 in
def xpBox : Fin cellCount → RatInterval := ![
  ⟨1091428751156203 / 1000000000000000, 1092148409502913 / 1000000000000000⟩,
  ⟨1092148409502910 / 1000000000000000, 1092860876405215 / 1000000000000000⟩,
  ⟨1092860876405212 / 1000000000000000, 1093566191462759 / 1000000000000000⟩,
  ⟨1093566191462756 / 1000000000000000, 1094264395136760 / 1000000000000000⟩,
  ⟨1094264395136757 / 1000000000000000, 1094955528731347 / 1000000000000000⟩,
  ⟨1094955528731344 / 1000000000000000, 1095639634374070 / 1000000000000000⟩,
  ⟨1095639634374067 / 1000000000000000, 1096316754995613 / 1000000000000000⟩,
  ⟨1096316754995610 / 1000000000000000, 1096986934308750 / 1000000000000000⟩,
  ⟨1096986934308747 / 1000000000000000, 1097650216786582 / 1000000000000000⟩,
  ⟨1097650216786579 / 1000000000000000, 1098306647640107 / 1000000000000000⟩,
  ⟨1098306647640104 / 1000000000000000, 1098956272795150 / 1000000000000000⟩,
  ⟨1098956272795147 / 1000000000000000, 1099599138868716 / 1000000000000000⟩,
  ⟨1099599138868713 / 1000000000000000, 1100235293144798 / 1000000000000000⟩,
  ⟨1100235293144795 / 1000000000000000, 1100864783549691 / 1000000000000000⟩,
  ⟨1100864783549688 / 1000000000000000, 1101487658626861 / 1000000000000000⟩,
  ⟨1101487658626858 / 1000000000000000, 1102103967511406 / 1000000000000000⟩,
  ⟨1102103967511403 / 1000000000000000, 1102713759904173 / 1000000000000000⟩,
  ⟨1102713759904170 / 1000000000000000, 1103317086045554 / 1000000000000000⟩,
  ⟨1103317086045551 / 1000000000000000, 1103913996689039 / 1000000000000000⟩,
  ⟨1103913996689036 / 1000000000000000, 1104504543074536 / 1000000000000000⟩,
  ⟨1104504543074533 / 1000000000000000, 1105088776901541 / 1000000000000000⟩,
  ⟨1105088776901538 / 1000000000000000, 1105666750302176 / 1000000000000000⟩,
  ⟨1105666750302173 / 1000000000000000, 1106238515814149 / 1000000000000000⟩,
  ⟨1106238515814146 / 1000000000000000, 1106804126353690 / 1000000000000000⟩,
  ⟨1106804126353687 / 1000000000000000, 1107363635188488 / 1000000000000000⟩,
  ⟨1107363635188485 / 1000000000000000, 1107917095910687 / 1000000000000000⟩,
  ⟨1107917095910684 / 1000000000000000, 1108464562409972 / 1000000000000000⟩,
  ⟨1108464562409969 / 1000000000000000, 1109006088846788 / 1000000000000000⟩,
  ⟨1109006088846785 / 1000000000000000, 1109541729625738 / 1000000000000000⟩,
  ⟨1109541729625735 / 1000000000000000, 1110071539369175 / 1000000000000000⟩,
  ⟨1110071539369172 / 1000000000000000, 1110595572891057 / 1000000000000000⟩,
  ⟨1110595572891054 / 1000000000000000, 1111113885171065 / 1000000000000000⟩,
  ⟨1111113885171062 / 1000000000000000, 1111626531329039 / 1000000000000000⟩,
  ⟨1111626531329036 / 1000000000000000, 1112133566599756 / 1000000000000000⟩,
  ⟨1112133566599753 / 1000000000000000, 1112635046308078 / 1000000000000000⟩,
  ⟨1112635046308075 / 1000000000000000, 1113131025844495 / 1000000000000000⟩,
  ⟨1113131025844492 / 1000000000000000, 1113621560641097 / 1000000000000000⟩,
  ⟨1113621560641094 / 1000000000000000, 1114106706147993 / 1000000000000000⟩,
  ⟨1114106706147990 / 1000000000000000, 1114586517810196 / 1000000000000000⟩,
  ⟨1114586517810193 / 1000000000000000, 1115061051045006 / 1000000000000000⟩,
  ⟨1115061051045003 / 1000000000000000, 1115530361219894 / 1000000000000000⟩,
  ⟨1115530361219891 / 1000000000000000, 1115994503630925 / 1000000000000000⟩,
  ⟨1115994503630922 / 1000000000000000, 1116453533481705 / 1000000000000000⟩,
  ⟨1116453533481702 / 1000000000000000, 1116907505862907 / 1000000000000000⟩,
  ⟨1116907505862904 / 1000000000000000, 1117356475732342 / 1000000000000000⟩,
  ⟨1117356475732339 / 1000000000000000, 1117800497895625 / 1000000000000000⟩,
  ⟨1117800497895622 / 1000000000000000, 1118239626987419 / 1000000000000000⟩,
  ⟨1118239626987416 / 1000000000000000, 1118673917453279 / 1000000000000000⟩,
  ⟨1118673917453276 / 1000000000000000, 1119103423532097 / 1000000000000000⟩,
  ⟨1119103423532094 / 1000000000000000, 1119528199239143 / 1000000000000000⟩,
  ⟨1119528199239140 / 1000000000000000, 1119948298349728 / 1000000000000000⟩,
  ⟨1119948298349725 / 1000000000000000, 1120363774383468 / 1000000000000000⟩,
  ⟨1120363774383465 / 1000000000000000, 1120774680589159 / 1000000000000000⟩,
  ⟨1120774680589156 / 1000000000000000, 1121181069930267 / 1000000000000000⟩,
  ⟨1121181069930264 / 1000000000000000, 1121582995071023 / 1000000000000000⟩,
  ⟨1121582995071020 / 1000000000000000, 1121980508363122 / 1000000000000000⟩,
  ⟨1121980508363119 / 1000000000000000, 1122373661833025 / 1000000000000000⟩,
  ⟨1122373661833022 / 1000000000000000, 1122762507169858 / 1000000000000000⟩,
  ⟨1122762507169855 / 1000000000000000, 1123147095713900 / 1000000000000000⟩,
  ⟨1123147095713897 / 1000000000000000, 1123527478445660 / 1000000000000000⟩,
  ⟨1123527478445657 / 1000000000000000, 1123903705975519 / 1000000000000000⟩,
  ⟨1123903705975516 / 1000000000000000, 1124275828533956 / 1000000000000000⟩,
  ⟨1124275828533953 / 1000000000000000, 1124643895962320 / 1000000000000000⟩,
  ⟨1124643895962317 / 1000000000000000, 1125007957704162 / 1000000000000000⟩,
  ⟨1125007957704159 / 1000000000000000, 1125368062797098 / 1000000000000000⟩,
  ⟨1125368062797095 / 1000000000000000, 1125724259865211 / 1000000000000000⟩,
  ⟨1125724259865208 / 1000000000000000, 1126076597111965 / 1000000000000000⟩,
  ⟨1126076597111962 / 1000000000000000, 1126425122313627 / 1000000000000000⟩,
  ⟨1126425122313624 / 1000000000000000, 1126769882813191 / 1000000000000000⟩,
  ⟨1126769882813188 / 1000000000000000, 1127110925514771 / 1000000000000000⟩,
  ⟨1127110925514768 / 1000000000000000, 1127448296878485 / 1000000000000000⟩,
  ⟨1127448296878482 / 1000000000000000, 1127782042915779 / 1000000000000000⟩,
  ⟨1127782042915776 / 1000000000000000, 1128112209185207 / 1000000000000000⟩,
  ⟨1128112209185204 / 1000000000000000, 1128438840788645 / 1000000000000000⟩,
  ⟨1128438840788642 / 1000000000000000, 1128761982367919 / 1000000000000000⟩,
  ⟨1128761982367916 / 1000000000000000, 1129081678101840 / 1000000000000000⟩,
  ⟨1129081678101837 / 1000000000000000, 1129397971703645 / 1000000000000000⟩,
  ⟨1129397971703642 / 1000000000000000, 1129710906418800 / 1000000000000000⟩,
  ⟨1129710906418797 / 1000000000000000, 1130020525023188 / 1000000000000000⟩,
  ⟨1130020525023185 / 1000000000000000, 1130326869821640 / 1000000000000000⟩,
  ⟨1130326869821637 / 1000000000000000, 1130629982646816 / 1000000000000000⟩,
  ⟨1130629982646813 / 1000000000000000, 1130929904858410 / 1000000000000000⟩,
  ⟨1130929904858407 / 1000000000000000, 1131226677342673 / 1000000000000000⟩,
  ⟨1131226677342670 / 1000000000000000, 1131520340512242 / 1000000000000000⟩,
  ⟨1131520340512239 / 1000000000000000, 1131810934306259 / 1000000000000000⟩,
  ⟨1131810934306256 / 1000000000000000, 1132098498190764 / 1000000000000000⟩,
  ⟨1132098498190761 / 1000000000000000, 1132383071159368 / 1000000000000000⟩,
  ⟨1132383071159365 / 1000000000000000, 1132664691734168 / 1000000000000000⟩,
  ⟨1132664691734165 / 1000000000000000, 1132943397966914 / 1000000000000000⟩,
  ⟨1132943397966911 / 1000000000000000, 1133219227440408 / 1000000000000000⟩,
  ⟨1133219227440405 / 1000000000000000, 1133492217270117 / 1000000000000000⟩,
  ⟨1133492217270114 / 1000000000000000, 1133762404106008 / 1000000000000000⟩,
  ⟨1133762404106005 / 1000000000000000, 1134029824134576 / 1000000000000000⟩,
  ⟨1134029824134573 / 1000000000000000, 1134294513081056 / 1000000000000000⟩,
  ⟨1134294513081053 / 1000000000000000, 1134556506211831 / 1000000000000000⟩,
  ⟨1134556506211828 / 1000000000000000, 1134815838336990 / 1000000000000000⟩,
  ⟨1134815838336987 / 1000000000000000, 1135072543813062 / 1000000000000000⟩,
  ⟨1135072543813059 / 1000000000000000, 1135326656545889 / 1000000000000000⟩,
  ⟨1135326656545886 / 1000000000000000, 1135578209993647 / 1000000000000000⟩,
  ⟨1135578209993644 / 1000000000000000, 1135827237169999 / 1000000000000000⟩,
  ⟨1135827237169996 / 1000000000000000, 1136073770647370 / 1000000000000000⟩,
  ⟨1136073770647367 / 1000000000000000, 1136317842560343 / 1000000000000000⟩,
  ⟨1136317842560340 / 1000000000000000, 1136559484609154 / 1000000000000000⟩,
  ⟨1136559484609151 / 1000000000000000, 1136798728063299 / 1000000000000000⟩,
  ⟨1136798728063296 / 1000000000000000, 1137035603765225 / 1000000000000000⟩,
  ⟨1137035603765222 / 1000000000000000, 1137270142134111 / 1000000000000000⟩,
  ⟨1137270142134108 / 1000000000000000, 1137502373169729 / 1000000000000000⟩,
  ⟨1137502373169726 / 1000000000000000, 1137732326456376 / 1000000000000000⟩,
  ⟨1137732326456373 / 1000000000000000, 1137960031166868 / 1000000000000000⟩,
  ⟨1137960031166865 / 1000000000000000, 1138185516066605 / 1000000000000000⟩,
  ⟨1138185516066602 / 1000000000000000, 1138408809517674 / 1000000000000000⟩,
  ⟨1138408809517671 / 1000000000000000, 1138629939483021 / 1000000000000000⟩,
  ⟨1138629939483018 / 1000000000000000, 1138848933530642 / 1000000000000000⟩,
  ⟨1138848933530639 / 1000000000000000, 1139065818837835 / 1000000000000000⟩,
  ⟨1139065818837832 / 1000000000000000, 1139280622195469 / 1000000000000000⟩,
  ⟨1139280622195466 / 1000000000000000, 1139493370012286 / 1000000000000000⟩,
  ⟨1139493370012283 / 1000000000000000, 1139704088319232 / 1000000000000000⟩,
  ⟨1139704088319229 / 1000000000000000, 1139912802773795 / 1000000000000000⟩,
  ⟨1139912802773792 / 1000000000000000, 1140119538664373 / 1000000000000000⟩,
  ⟨1140119538664370 / 1000000000000000, 1140324320914643 / 1000000000000000⟩,
  ⟨1140324320914640 / 1000000000000000, 1140527174087940 / 1000000000000000⟩,
  ⟨1140527174087937 / 1000000000000000, 1140728122391640 / 1000000000000000⟩,
  ⟨1140728122391637 / 1000000000000000, 1140927189681547 / 1000000000000000⟩,
  ⟨1140927189681544 / 1000000000000000, 1141124399466274 / 1000000000000000⟩,
  ⟨1141124399466271 / 1000000000000000, 1141319774911616 / 1000000000000000⟩,
  ⟨1141319774911613 / 1000000000000000, 1141513338844922 / 1000000000000000⟩,
  ⟨1141513338844919 / 1000000000000000, 1141705113759450 / 1000000000000000⟩,
  ⟨1141705113759447 / 1000000000000000, 1141895121818708 / 1000000000000000⟩,
  ⟨1141895121818705 / 1000000000000000, 1142083384860785 / 1000000000000000⟩,
  ⟨1142083384860782 / 1000000000000000, 1142269924402656 / 1000000000000000⟩,
  ⟨1142269924402653 / 1000000000000000, 1142454761644471 / 1000000000000000⟩,
  ⟨1142454761644468 / 1000000000000000, 1142637917473820 / 1000000000000000⟩,
  ⟨1142637917473817 / 1000000000000000, 1142819412469978 / 1000000000000000⟩,
  ⟨1142819412469975 / 1000000000000000, 1142999266908112 / 1000000000000000⟩,
  ⟨1142999266908109 / 1000000000000000, 1143177500763477 / 1000000000000000⟩,
  ⟨1143177500763474 / 1000000000000000, 1143354133715567 / 1000000000000000⟩,
  ⟨1143354133715564 / 1000000000000000, 1143529185152247 / 1000000000000000⟩,
  ⟨1143529185152244 / 1000000000000000, 1143702674173845 / 1000000000000000⟩,
  ⟨1143702674173842 / 1000000000000000, 1143874619597214 / 1000000000000000⟩,
  ⟨1143874619597211 / 1000000000000000, 1144045039959763 / 1000000000000000⟩,
  ⟨1144045039959760 / 1000000000000000, 1144213953523444 / 1000000000000000⟩,
  ⟨1144213953523441 / 1000000000000000, 1144381378278708 / 1000000000000000⟩,
  ⟨1144381378278705 / 1000000000000000, 1144547331948428 / 1000000000000000⟩,
  ⟨1144547331948425 / 1000000000000000, 1144711831991775 / 1000000000000000⟩,
  ⟨1144711831991772 / 1000000000000000, 1144874895608059 / 1000000000000000⟩,
  ⟨1144874895608056 / 1000000000000000, 1145036539740533 / 1000000000000000⟩,
  ⟨1145036539740530 / 1000000000000000, 1145196781080154 / 1000000000000000⟩,
  ⟨1145196781080151 / 1000000000000000, 1145355636069304 / 1000000000000000⟩,
  ⟨1145355636069301 / 1000000000000000, 1145513120905469 / 1000000000000000⟩,
  ⟨1145513120905466 / 1000000000000000, 1145669251544882 / 1000000000000000⟩,
  ⟨1145669251544879 / 1000000000000000, 1145824043706115 / 1000000000000000⟩,
  ⟨1145824043706112 / 1000000000000000, 1145977512873637 / 1000000000000000⟩,
  ⟨1145977512873634 / 1000000000000000, 1146129674301326 / 1000000000000000⟩,
  ⟨1146129674301323 / 1000000000000000, 1146280543015941 / 1000000000000000⟩,
  ⟨1146280543015938 / 1000000000000000, 1146430133820545 / 1000000000000000⟩,
  ⟨1146430133820542 / 1000000000000000, 1146578461297895 / 1000000000000000⟩,
  ⟨1146578461297892 / 1000000000000000, 1146725539813782 / 1000000000000000⟩,
  ⟨1146725539813779 / 1000000000000000, 1146871383520329 / 1000000000000000⟩,
  ⟨1146871383520326 / 1000000000000000, 1147016006359251 / 1000000000000000⟩,
  ⟨1147016006359248 / 1000000000000000, 1147159422065064 / 1000000000000000⟩,
  ⟨1147159422065061 / 1000000000000000, 1147301644168262 / 1000000000000000⟩,
  ⟨1147301644168259 / 1000000000000000, 1147442685998440 / 1000000000000000⟩,
  ⟨1147442685998437 / 1000000000000000, 1147582560687382 / 1000000000000000⟩,
  ⟨1147582560687379 / 1000000000000000, 1147721281172105 / 1000000000000000⟩,
  ⟨1147721281172102 / 1000000000000000, 1147858860197861 / 1000000000000000⟩,
  ⟨1147858860197858 / 1000000000000000, 1147995310321096 / 1000000000000000⟩,
  ⟨1147995310321093 / 1000000000000000, 1148130643912367 / 1000000000000000⟩,
  ⟨1148130643912364 / 1000000000000000, 1148264873159221 / 1000000000000000⟩,
  ⟨1148264873159218 / 1000000000000000, 1148398010069029 / 1000000000000000⟩,
  ⟨1148398010069026 / 1000000000000000, 1148530066471778 / 1000000000000000⟩,
  ⟨1148530066471775 / 1000000000000000, 1148661054022830 / 1000000000000000⟩,
  ⟨1148661054022827 / 1000000000000000, 1148790984205632 / 1000000000000000⟩,
  ⟨1148790984205629 / 1000000000000000, 1148919868334391 / 1000000000000000⟩,
  ⟨1148919868334388 / 1000000000000000, 1149047717556707 / 1000000000000000⟩,
  ⟨1149047717556704 / 1000000000000000, 1149174542856169 / 1000000000000000⟩,
  ⟨1149174542856166 / 1000000000000000, 1149300355054909 / 1000000000000000⟩,
  ⟨1149300355054906 / 1000000000000000, 1149425164816124 / 1000000000000000⟩,
  ⟨1149425164816121 / 1000000000000000, 1149548982646550 / 1000000000000000⟩,
  ⟨1149548982646547 / 1000000000000000, 1149671818898906 / 1000000000000000⟩,
  ⟨1149671818898903 / 1000000000000000, 1149793683774298 / 1000000000000000⟩,
  ⟨1149793683774295 / 1000000000000000, 1149914587324586 / 1000000000000000⟩,
  ⟨1149914587324583 / 1000000000000000, 1150034539454715 / 1000000000000000⟩,
  ⟨1150034539454712 / 1000000000000000, 1150153549925010 / 1000000000000000⟩,
  ⟨1150153549925007 / 1000000000000000, 1150271628353435 / 1000000000000000⟩,
  ⟨1150271628353432 / 1000000000000000, 1150388784217813 / 1000000000000000⟩,
  ⟨1150388784217810 / 1000000000000000, 1150505026858022 / 1000000000000000⟩,
  ⟨1150505026858019 / 1000000000000000, 1150620365478143 / 1000000000000000⟩,
  ⟨1150620365478140 / 1000000000000000, 1150734809148581 / 1000000000000000⟩,
  ⟨1150734809148578 / 1000000000000000, 1150848366808156 / 1000000000000000⟩,
  ⟨1150848366808153 / 1000000000000000, 1150961047266152 / 1000000000000000⟩,
  ⟨1150961047266149 / 1000000000000000, 1151072859204342 / 1000000000000000⟩,
  ⟨1151072859204339 / 1000000000000000, 1151183811178972 / 1000000000000000⟩,
  ⟨1151183811178969 / 1000000000000000, 1151293911622721 / 1000000000000000⟩,
  ⟨1151293911622718 / 1000000000000000, 1151403168846628 / 1000000000000000⟩,
  ⟨1151403168846625 / 1000000000000000, 1151511591041981 / 1000000000000000⟩,
  ⟨1151511591041978 / 1000000000000000, 1151619186282187 / 1000000000000000⟩,
  ⟨1151619186282184 / 1000000000000000, 1151725962524601 / 1000000000000000⟩,
  ⟨1151725962524598 / 1000000000000000, 1151831927612333 / 1000000000000000⟩,
  ⟨1151831927612330 / 1000000000000000, 1151937089276023 / 1000000000000000⟩,
  ⟨1151937089276020 / 1000000000000000, 1152041455135584 / 1000000000000000⟩,
  ⟨1152041455135581 / 1000000000000000, 1152145032701924 / 1000000000000000⟩,
  ⟨1152145032701921 / 1000000000000000, 1152247829378631 / 1000000000000000⟩,
  ⟨1152247829378628 / 1000000000000000, 1152349852463639 / 1000000000000000⟩,
  ⟨1152349852463636 / 1000000000000000, 1152451109150862 / 1000000000000000⟩,
  ⟨1152451109150859 / 1000000000000000, 1152551606531800 / 1000000000000000⟩,
  ⟨1152551606531797 / 1000000000000000, 1152651351597122 / 1000000000000000⟩,
  ⟨1152651351597119 / 1000000000000000, 1152750351238224 / 1000000000000000⟩,
  ⟨1152750351238221 / 1000000000000000, 1152848612248755 / 1000000000000000⟩,
  ⟨1152848612248752 / 1000000000000000, 1152946141326126 / 1000000000000000⟩,
  ⟨1152946141326123 / 1000000000000000, 1153042945072989 / 1000000000000000⟩,
  ⟨1153042945072986 / 1000000000000000, 1153139029998692 / 1000000000000000⟩,
  ⟨1153139029998689 / 1000000000000000, 1153234402520712 / 1000000000000000⟩,
  ⟨1153234402520709 / 1000000000000000, 1153329068966064 / 1000000000000000⟩,
  ⟨1153329068966061 / 1000000000000000, 1153423035572685 / 1000000000000000⟩,
  ⟨1153423035572682 / 1000000000000000, 1153516308490795 / 1000000000000000⟩,
  ⟨1153516308490792 / 1000000000000000, 1153608893784242 / 1000000000000000⟩,
  ⟨1153608893784239 / 1000000000000000, 1153700797431812 / 1000000000000000⟩,
  ⟨1153700797431809 / 1000000000000000, 1153792025328531 / 1000000000000000⟩,
  ⟨1153792025328528 / 1000000000000000, 1153882583286938 / 1000000000000000⟩,
  ⟨1153882583286935 / 1000000000000000, 1153972477038335 / 1000000000000000⟩,
  ⟨1153972477038332 / 1000000000000000, 1154061712234025 / 1000000000000000⟩,
  ⟨1154061712234022 / 1000000000000000, 1154150294446519 / 1000000000000000⟩,
  ⟨1154150294446516 / 1000000000000000, 1154238229170731 / 1000000000000000⟩,
  ⟨1154238229170728 / 1000000000000000, 1154325521825151 / 1000000000000000⟩,
  ⟨1154325521825148 / 1000000000000000, 1154412177752995 / 1000000000000000⟩,
  ⟨1154412177752992 / 1000000000000000, 1154498202223343 / 1000000000000000⟩,
  ⟨1154498202223340 / 1000000000000000, 1154583600432250 / 1000000000000000⟩,
  ⟨1154583600432247 / 1000000000000000, 1154668377503845 / 1000000000000000⟩,
  ⟨1154668377503842 / 1000000000000000, 1154752538491410 / 1000000000000000⟩,
  ⟨1154752538491407 / 1000000000000000, 1154836088378438 / 1000000000000000⟩,
  ⟨1154836088378435 / 1000000000000000, 1154919032079679 / 1000000000000000⟩,
  ⟨1154919032079676 / 1000000000000000, 1155001374442165 / 1000000000000000⟩,
  ⟨1155001374442162 / 1000000000000000, 1155083120246218 / 1000000000000000⟩,
  ⟨1155083120246215 / 1000000000000000, 1155164274206443 / 1000000000000000⟩,
  ⟨1155164274206440 / 1000000000000000, 1155244840972705 / 1000000000000000⟩,
  ⟨1155244840972702 / 1000000000000000, 1155324825131087 / 1000000000000000⟩,
  ⟨1155324825131084 / 1000000000000000, 1155404231204834 / 1000000000000000⟩,
  ⟨1155404231204831 / 1000000000000000, 1155483063655283 / 1000000000000000⟩,
  ⟨1155483063655280 / 1000000000000000, 1155561326882775 / 1000000000000000⟩,
  ⟨1155561326882772 / 1000000000000000, 1155639025227551 / 1000000000000000⟩,
  ⟨1155639025227548 / 1000000000000000, 1155716162970640 / 1000000000000000⟩,
  ⟨1155716162970637 / 1000000000000000, 1155792744334724 / 1000000000000000⟩,
  ⟨1155792744334721 / 1000000000000000, 1155868773484993 / 1000000000000000⟩,
  ⟨1155868773484990 / 1000000000000000, 1155944254529986 / 1000000000000000⟩,
  ⟨1155944254529983 / 1000000000000000, 1156019191522417 / 1000000000000000⟩,
  ⟨1156019191522414 / 1000000000000000, 1156093588459990 / 1000000000000000⟩,
  ⟨1156093588459987 / 1000000000000000, 1156167449286195 / 1000000000000000⟩,
  ⟨1156167449286192 / 1000000000000000, 1156240777891097 / 1000000000000000⟩,
  ⟨1156240777891094 / 1000000000000000, 1156313578112111 / 1000000000000000⟩,
  ⟨1156313578112108 / 1000000000000000, 1156385853734759 / 1000000000000000⟩,
  ⟨1156385853734756 / 1000000000000000, 1156457608493424 / 1000000000000000⟩,
  ⟨1156457608493421 / 1000000000000000, 1156528846072079 / 1000000000000000⟩,
  ⟨1156528846072076 / 1000000000000000, 1156599570105020 / 1000000000000000⟩,
  ⟨1156599570105017 / 1000000000000000, 1156669784177572 / 1000000000000000⟩,
  ⟨1156669784177569 / 1000000000000000, 1156739491826794 / 1000000000000000⟩,
  ⟨1156739491826791 / 1000000000000000, 1156808696542164 / 1000000000000000⟩,
  ⟨1156808696542161 / 1000000000000000, 1156877401766263 / 1000000000000000⟩,
  ⟨1156877401766260 / 1000000000000000, 1156945610895439 / 1000000000000000⟩,
  ⟨1156945610895436 / 1000000000000000, 1157013327280463 / 1000000000000000⟩,
  ⟨1157013327280460 / 1000000000000000, 1157080554227177 / 1000000000000000⟩,
  ⟨1157080554227174 / 1000000000000000, 1157147294997128 / 1000000000000000⟩,
  ⟨1157147294997125 / 1000000000000000, 1157213552808194 / 1000000000000000⟩,
  ⟨1157213552808191 / 1000000000000000, 1157279330835198 / 1000000000000000⟩,
  ⟨1157279330835195 / 1000000000000000, 1157344632210514 / 1000000000000000⟩
]
set_option maxRecDepth 100000 in
def qCap : Fin cellCount → Rat := ![
  309 / 100,
  309 / 100,
  309 / 100,
  309 / 100,
  309 / 100,
  309 / 100,
  309 / 100,
  309 / 100,
  309 / 100,
  309 / 100,
  309 / 100,
  309 / 100,
  309 / 100,
  309 / 100,
  308 / 100,
  308 / 100,
  308 / 100,
  308 / 100,
  308 / 100,
  308 / 100,
  308 / 100,
  308 / 100,
  308 / 100,
  308 / 100,
  308 / 100,
  308 / 100,
  307 / 100,
  307 / 100,
  307 / 100,
  307 / 100,
  307 / 100,
  307 / 100,
  307 / 100,
  307 / 100,
  307 / 100,
  307 / 100,
  307 / 100,
  307 / 100,
  306 / 100,
  306 / 100,
  306 / 100,
  306 / 100,
  306 / 100,
  306 / 100,
  306 / 100,
  306 / 100,
  306 / 100,
  306 / 100,
  306 / 100,
  306 / 100,
  305 / 100,
  305 / 100,
  305 / 100,
  305 / 100,
  305 / 100,
  305 / 100,
  305 / 100,
  305 / 100,
  305 / 100,
  305 / 100,
  305 / 100,
  304 / 100,
  304 / 100,
  304 / 100,
  304 / 100,
  304 / 100,
  304 / 100,
  304 / 100,
  304 / 100,
  304 / 100,
  304 / 100,
  303 / 100,
  303 / 100,
  303 / 100,
  303 / 100,
  303 / 100,
  303 / 100,
  303 / 100,
  303 / 100,
  303 / 100,
  303 / 100,
  303 / 100,
  302 / 100,
  302 / 100,
  302 / 100,
  302 / 100,
  302 / 100,
  302 / 100,
  302 / 100,
  302 / 100,
  302 / 100,
  302 / 100,
  301 / 100,
  301 / 100,
  301 / 100,
  301 / 100,
  301 / 100,
  301 / 100,
  301 / 100,
  301 / 100,
  301 / 100,
  301 / 100,
  301 / 100,
  300 / 100,
  300 / 100,
  300 / 100,
  300 / 100,
  300 / 100,
  300 / 100,
  300 / 100,
  300 / 100,
  300 / 100,
  300 / 100,
  299 / 100,
  299 / 100,
  299 / 100,
  299 / 100,
  299 / 100,
  299 / 100,
  299 / 100,
  299 / 100,
  299 / 100,
  299 / 100,
  298 / 100,
  298 / 100,
  298 / 100,
  298 / 100,
  298 / 100,
  298 / 100,
  298 / 100,
  298 / 100,
  298 / 100,
  297 / 100,
  297 / 100,
  297 / 100,
  297 / 100,
  297 / 100,
  297 / 100,
  297 / 100,
  297 / 100,
  297 / 100,
  297 / 100,
  296 / 100,
  296 / 100,
  296 / 100,
  296 / 100,
  296 / 100,
  296 / 100,
  296 / 100,
  296 / 100,
  296 / 100,
  295 / 100,
  295 / 100,
  295 / 100,
  295 / 100,
  295 / 100,
  295 / 100,
  295 / 100,
  295 / 100,
  295 / 100,
  294 / 100,
  294 / 100,
  294 / 100,
  294 / 100,
  294 / 100,
  294 / 100,
  294 / 100,
  294 / 100,
  294 / 100,
  294 / 100,
  293 / 100,
  293 / 100,
  293 / 100,
  293 / 100,
  293 / 100,
  293 / 100,
  293 / 100,
  293 / 100,
  293 / 100,
  292 / 100,
  292 / 100,
  292 / 100,
  292 / 100,
  292 / 100,
  292 / 100,
  292 / 100,
  292 / 100,
  292 / 100,
  291 / 100,
  291 / 100,
  291 / 100,
  291 / 100,
  291 / 100,
  291 / 100,
  291 / 100,
  291 / 100,
  290 / 100,
  290 / 100,
  290 / 100,
  290 / 100,
  290 / 100,
  290 / 100,
  290 / 100,
  290 / 100,
  290 / 100,
  289 / 100,
  289 / 100,
  289 / 100,
  289 / 100,
  289 / 100,
  289 / 100,
  289 / 100,
  289 / 100,
  289 / 100,
  288 / 100,
  288 / 100,
  288 / 100,
  288 / 100,
  288 / 100,
  288 / 100,
  288 / 100,
  288 / 100,
  287 / 100,
  287 / 100,
  287 / 100,
  287 / 100,
  287 / 100,
  287 / 100,
  287 / 100,
  287 / 100,
  287 / 100,
  286 / 100,
  286 / 100,
  286 / 100,
  286 / 100,
  286 / 100,
  286 / 100,
  286 / 100,
  286 / 100,
  285 / 100,
  285 / 100,
  285 / 100,
  285 / 100,
  285 / 100,
  285 / 100,
  285 / 100,
  285 / 100,
  284 / 100,
  284 / 100,
  284 / 100,
  284 / 100,
  284 / 100,
  284 / 100,
  284 / 100,
  284 / 100,
  284 / 100,
  283 / 100,
  283 / 100,
  283 / 100,
  283 / 100,
  283 / 100,
  283 / 100,
  283 / 100,
  283 / 100
]
set_option maxRecDepth 100000 in
def rCap : Fin cellCount → Rat := ![
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  167 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  168 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  169 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  170 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  171 / 100,
  172 / 100,
  172 / 100,
  172 / 100,
  172 / 100,
  172 / 100,
  172 / 100,
  172 / 100,
  172 / 100,
  172 / 100,
  172 / 100,
  172 / 100
]
set_option maxRecDepth 100000 in
def data (i : Fin cellCount) : Data where
  kLo := gridKLo i
  kHi := gridKHi i
  xmBox := xmBox i
  xpBox := xpBox i
  qCap := qCap i
  rCap := rCap i
end Erdos1038.HighKPlatformAffineTableData
end
