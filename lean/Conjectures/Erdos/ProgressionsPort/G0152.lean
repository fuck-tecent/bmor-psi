import Conjectures.Erdos.ProgressionsPort.G0109
import Conjectures.Erdos.ProgressionsPort.G0148
import Conjectures.Erdos.ProgressionsPort.G0149
import Conjectures.Erdos.ProgressionsPort.G0150

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Lattices.AllocatedAffineAnalyticBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped NNReal

theorem allocatedAffineFactor_exp_bound {B Q Op Pper cutoff coord Qgrid Mp period r radius : ℝ}
    (axes gridaxes : ℕ) (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hOp : 0 ≤ Op) (hPper : 0 ≤ Pper)
    (ha : (axes : ℝ) ≤ B) (hg : (gridaxes : ℝ) ≤ B)
    (hc0 : 0 ≤ cutoff) (hcoord0 : 0 ≤ coord) (hgrid0 : 0 ≤ Qgrid) (hMp0 : 0 ≤ Mp)
    (hper0 : 0 ≤ period) (hc : cutoff ≤ Real.exp B) (hcoord : coord ≤ Real.exp B)
    (hQgrid : Qgrid ≤ Real.exp B) (hMp : Mp ≤ Real.exp Pper) (hper : period ≤ Real.exp Pper)
    (hr : 1 ≤ r) (hradius : 1 ≤ radius) :
    let Llong := (axes * cutoff / (2 * r)) * coord +
      max ((Real.exp (axes + 6 * Q + 12) + axes * cutoff / (2 * radius)) * coord * Mp) (4 * Mp)
    let Lgrid := max (gridaxes * Real.exp Op * Qgrid * coord * (Real.exp Op) ^ gridaxes)
      (4 * (Real.exp Op) ^ gridaxes)
    (Llong + Lgrid) * (period * (Real.exp Op) ^ gridaxes) ≤
      Real.exp (10 * B + 6 * Q + 2 * Pper + (2 * B + 1) * Op + 19) := by
  intro Llong Lgrid
  have hax : (axes : ℝ) ≤ Real.exp B := ha.trans (by linarith [Real.add_one_le_exp B])
  have hgx : (gridaxes : ℝ) ≤ Real.exp B := hg.trans (by linarith [Real.add_one_le_exp B])
  have hcut (z : ℝ) (hz : 1 ≤ z) : (axes : ℝ) * cutoff / (2 * z) ≤ Real.exp (2 * B) := by
    calc
      _ ≤ (axes : ℝ) * cutoff := div_le_self (mul_nonneg (Nat.cast_nonneg _) hc0) (by linarith)
      _ ≤ Real.exp B * Real.exp B := mul_le_mul hax hc hc0 (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, ← two_mul]
  have hfirst : (axes * cutoff / (2 * r)) * coord ≤ Real.exp (3 * B) := by
    calc
      _ ≤ Real.exp (2 * B) * Real.exp B := mul_le_mul (hcut r hr) hcoord hcoord0 (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hsum : Real.exp (axes + 6 * Q + 12) + axes * cutoff / (2 * radius) ≤
      Real.exp (3 * B + 6 * Q + 13) := by
    have hs := add_le_exp_add_one (show 0 ≤ B + 6 * Q + 12 by positivity)
      (show 0 ≤ 2 * B by positivity)
      (Real.exp_le_exp.mpr (add_le_add (add_le_add ha le_rfl) le_rfl)) (hcut radius hradius)
    exact hs.trans_eq (by congr 1; ring)
  have hsecond : (Real.exp (axes + 6 * Q + 12) + axes * cutoff / (2 * radius)) * coord * Mp ≤
      Real.exp (4 * B + 6 * Q + Pper + 13) := by
    calc
      _ ≤ Real.exp (3 * B + 6 * Q + 13) * Real.exp B * Real.exp Pper :=
        mul_le_mul (mul_le_mul hsum hcoord hcoord0 (Real.exp_nonneg _)) hMp hMp0 (by positivity)
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hfour : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hthird : 4 * Mp ≤ Real.exp (4 * B + 6 * Q + Pper + 13) := by
    calc
      _ ≤ Real.exp 4 * Real.exp Pper := mul_le_mul hfour hMp hMp0 (Real.exp_nonneg _)
      _ = Real.exp (4 + Pper) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hlong : Llong ≤ Real.exp (7 * B + 6 * Q + Pper + 14) := by
    have h := add_le_exp_add_one (show 0 ≤ 3 * B by positivity)
      (show 0 ≤ 4 * B + 6 * Q + Pper + 13 by positivity) hfirst (max_le hsecond hthird)
    exact h.trans_eq (by congr 1; ring)
  have hpower : (Real.exp Op) ^ gridaxes ≤ Real.exp (B * Op) := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hg hOp)
  have hgridFirst : gridaxes * Real.exp Op * Qgrid * coord * (Real.exp Op) ^ gridaxes ≤
      Real.exp (3 * B + (B + 1) * Op) := by
    calc
      _ ≤ Real.exp B * Real.exp Op * Real.exp B * Real.exp B * Real.exp (B * Op) := by gcongr
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have hgrid : Lgrid ≤ Real.exp (3 * B + (B + 1) * Op + 4) := by
    apply max_le
    · exact hgridFirst.trans (Real.exp_le_exp.mpr (by linarith))
    · calc
        _ ≤ Real.exp 4 * Real.exp (B * Op) := mul_le_mul hfour hpower (by positivity) (Real.exp_nonneg _)
        _ = Real.exp (4 + B * Op) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have hboth := add_le_exp_add_one (show 0 ≤ 7 * B + 6 * Q + Pper + 14 by positivity)
    (show 0 ≤ 3 * B + (B + 1) * Op + 4 by positivity) hlong hgrid
  have hcover : period * (Real.exp Op) ^ gridaxes ≤ Real.exp (Pper + B * Op) :=
    (mul_le_mul hper hpower (by positivity) (Real.exp_nonneg _)).trans_eq (Real.exp_add _ _).symm
  calc
    _ ≤ Real.exp ((7 * B + 6 * Q + Pper + 14) + (3 * B + (B + 1) * Op + 4) + 1) *
        Real.exp (Pper + B * Op) := mul_le_mul hboth hcover (by positivity) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem allocatedAffineCover_exp_bound {B Op Pper period : ℝ}
    (gridaxes : ℕ) (hB : 0 ≤ B) (hOp : 0 ≤ Op)
    (hg : (gridaxes : ℝ) ≤ B) (hperiod : period ≤ Real.exp Pper) :
    period * (Real.exp Op) ^ gridaxes ≤ Real.exp (Pper + B * Op) := by
  have hpower : (Real.exp Op) ^ gridaxes ≤ Real.exp (B * Op) := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul hg le_rfl hOp hB)
  exact (mul_le_mul hperiod hpower (by positivity) (Real.exp_nonneg _)).trans_eq
    (Real.exp_add _ _).symm

theorem allocatedAffineFactor_nnreal_exp_bound {B Q Op Pper : ℝ}
    (cutoff coord Qgrid Mp period r radius : ℝ≥0) (axes gridaxes : ℕ)
    (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hOp : 0 ≤ Op) (hPper : 0 ≤ Pper)
    (ha : (axes : ℝ) ≤ B) (hg : (gridaxes : ℝ) ≤ B)
    (hc : (cutoff : ℝ) ≤ Real.exp B) (hcoord : (coord : ℝ) ≤ Real.exp B)
    (hQgrid : (Qgrid : ℝ) ≤ Real.exp B) (hMp : (Mp : ℝ) ≤ Real.exp Pper)
    (hper : (period : ℝ) ≤ Real.exp Pper) (hr : 1 ≤ r) (hradius : 1 ≤ radius) :
    let Llong : ℝ≥0 := (axes * cutoff / (2 * r)) * coord +
      max ((⟨Real.exp (axes + 6 * Q + 12), Real.exp_nonneg _⟩ + axes * cutoff / (2 * radius)) * coord * Mp) (4 * Mp)
    let Lprimitive : ℝ≥0 := ⟨Real.exp Op, Real.exp_nonneg _⟩
    let Lgrid : ℝ≥0 := max (gridaxes * Lprimitive * Qgrid * coord * Lprimitive ^ gridaxes)
      (4 * Lprimitive ^ gridaxes)
    (((Llong + Lgrid) * (period * Lprimitive ^ gridaxes) : ℝ≥0) : ℝ) ≤
      Real.exp (10 * B + 6 * Q + 2 * Pper + (2 * B + 1) * Op + 19) := by
  exact
    allocatedAffineFactor_exp_bound axes gridaxes hB hQ hOp hPper ha hg
      cutoff.coe_nonneg coord.coe_nonneg Qgrid.coe_nonneg Mp.coe_nonneg period.coe_nonneg
      hc hcoord hQgrid hMp hper (show (1 : ℝ) ≤ r from hr) (show (1 : ℝ) ≤ radius from hradius)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators

theorem exists_allocatedAffineModelMass_budget (m dim : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {D p v F Prho Pk target : ℝ},
      0 ≤ D → 0 ≤ p → 0 ≤ v → 0 ≤ F → 0 ≤ Prho → 0 ≤ Pk → 0 ≤ target →
      ∀ (outputs axes gridaxes ambient : ℕ),
      (outputs : ℝ) ≤ D → (axes : ℝ) ≤ D → (gridaxes : ℝ) ≤ D → (ambient : ℝ) ≤ D →
      (dim : ℝ) ≤ D → (probabilityProfileLipschitz : ℝ) ≤ D →
      let Eg := outputs * Prho + (target + F) + 1
      let Op := allocatedSlicedGridResourceLog m dim D p v Eg
      let Plong := ((m : ℝ) + 2) * dim + m + 4 + Prho + axes * max Op 0 + (target + F) + 2
      let Q := idealSiteLogBudget outputs dim Plong
      2 * (2 : ℝ) ^ dim + F + (2 : ℝ) ^ dim * (ambient * ((m + 1 : ℕ) * Pk)) +
        ((2 : ℝ) ^ dim * axes * (4 * Q + 8) + Q) + gridaxes * Op ≤
        (D + p + v + F + Prho + Pk + target + A) ^ A := by
  obtain ⟨b, hb, hgrid⟩ := exists_allocatedSlicedGridResource_budget m dim
  let X : Polynomial ℕ := Polynomial.X
  let O : Polynomial ℕ := (3 * X + (X ^ 2 + 2 * X + 1) + Polynomial.C b) ^ b
  let Pbox : Polynomial ℕ := Polynomial.C ((m + 2) * dim + m + 4)
  let Pl : Polynomial ℕ := Pbox + X + X * O + 2 * X + 2
  let Qp := allocatedFiniteIdealProfileLog X Pl
  let poly : Polynomial ℕ := 2 * (2 : Polynomial ℕ) ^ dim + X + (2 : Polynomial ℕ) ^ dim *
    (X * ((m + 1 : ℕ) * X)) + ((2 : Polynomial ℕ) ^ dim * X * (4 * Qp + 8) + Qp) + X * O
  obtain ⟨A, hA, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨A, hA, ?_⟩
  intro D p v F Prho Pk target hD hp hv hF hPrho hPk htarget outputs axes gridaxes ambient
    hout haxes hgridaxes hamb hdim hprofile Eg Op Plong Q
  let R := D + p + v + F + Prho + Pk + target
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hDR : D ≤ R := by dsimp [R]; linarith
  have hpR : p ≤ R := by dsimp [R]; linarith
  have hvR : v ≤ R := by dsimp [R]; linarith
  have hFR : F ≤ R := by dsimp [R]; linarith
  have hPrhoR : Prho ≤ R := by dsimp [R]; linarith
  have hPkR : Pk ≤ R := by dsimp [R]; linarith
  have htR : target ≤ R := by dsimp [R]; linarith
  have hEg : 0 ≤ Eg := by dsimp [Eg]; positivity
  have hEgR : Eg ≤ R ^ 2 + 2 * R + 1 := by
    have hprod := mul_le_mul (hout.trans hDR) hPrhoR hPrho hR
    dsimp only [Eg]
    nlinarith only [hprod, htR, hFR]
  let Ob := (3 * R + (R ^ 2 + 2 * R + 1) + b) ^ b
  have hOb : 0 ≤ Ob := by dsimp [Ob]; positivity
  have hOp : 0 ≤ Op := allocatedSlicedGridResourceLog_nonneg m dim hD hp hv hEg
  have hOpR : Op ≤ Ob := (hgrid hD hp hv hEg).trans
    (pow_le_pow_left₀ (by positivity) (by linarith only [hDR, hpR, hvR, hEgR]) b)
  let Plb := (((m + 2) * dim + m + 4 : ℕ) : ℝ) + R + R * Ob + 2 * R + 2
  have hPlb : 0 ≤ Plb := by dsimp [Plb]; positivity
  have hPl : 0 ≤ Plong := by dsimp [Plong]; positivity
  have hPlR : Plong ≤ Plb := by
    have hm : (axes : ℝ) * max Op 0 ≤ R * Ob := by
      rw [max_eq_left hOp]
      exact mul_le_mul (haxes.trans hDR) hOpR hOp hR
    dsimp only [Plong, Plb]
    push_cast
    linarith only [hPrhoR, htR, hFR, hm]
  let Qb := allocatedFiniteIdealProfileLog R Plb
  have hQb : 0 ≤ Qb := (allocatedFiniteIdeal_budget_nonneg m hR hPlb (le_refl (0 : ℝ))).1
  have hQ : 0 ≤ Q := (idealSiteLogBudget_bounds outputs dim hPl).1
  have hQR : Q ≤ Qb := by
    apply (idealSiteLogBudget_le_finite_profile hPl hout hdim hprofile).trans
    change allocatedFiniteIdealProfileLog D Plong ≤ allocatedFiniteIdealProfileLog R Plb
    unfold allocatedFiniteIdealProfileLog
    gcongr
  have hmass : 2 * (2 : ℝ) ^ dim + F + (2 : ℝ) ^ dim * (ambient * ((m + 1 : ℕ) * Pk)) +
      ((2 : ℝ) ^ dim * axes * (4 * Q + 8) + Q) + gridaxes * Op ≤
      2 * (2 : ℝ) ^ dim + R + (2 : ℝ) ^ dim * (R * ((m + 1 : ℕ) * R)) +
      ((2 : ℝ) ^ dim * R * (4 * Qb + 8) + Qb) + R * Ob := by
    gcongr
    · exact hamb.trans hDR
    · exact haxes.trans hDR
    · exact hgridaxes.trans hDR
  apply hmass.trans
  simpa [poly, X, O, Pbox, Pl, Qp, Ob, Plb, Qb, allocatedFiniteIdealProfileLog,
    Polynomial.eval₂_pow] using hbound R hR

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators NNReal

theorem exists_allocatedAffineAnalytic_budget (m dim : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {D p v F Prho Pk target B : ℝ},
      0 ≤ D → 0 ≤ p → 0 ≤ v → 0 ≤ F → 0 ≤ Prho → 0 ≤ Pk → 0 ≤ target → 0 ≤ B →
      ∀ (outputs axes : ℕ), (outputs : ℝ) ≤ D → (axes : ℝ) ≤ D →
      (dim : ℝ) ≤ D → (probabilityProfileLipschitz : ℝ) ≤ D →
      let Eg := outputs * Prho + (target + F) + 1
      let Op := allocatedSlicedGridResourceLog m dim D p v Eg
      let Plong := ((m : ℝ) + 2) * dim + m + 4 + Prho + axes * max Op 0 + (target + F) + 2
      let Q := idealSiteLogBudget outputs dim Plong
      10 * B + 6 * Q + 2 * ((m + 1 : ℕ) * Pk) + (2 * B + 1) * Op + 19 ≤
        (D + p + v + F + Prho + Pk + target + B + A) ^ A := by
  obtain ⟨b, hb, hgrid⟩ := exists_allocatedSlicedGridResource_budget m dim
  let X : Polynomial ℕ := Polynomial.X
  let O : Polynomial ℕ := (3 * X + (X ^ 2 + 2 * X + 1) + Polynomial.C b) ^ b
  let Pbox : Polynomial ℕ := Polynomial.C ((m + 2) * dim + m + 4)
  let Pl : Polynomial ℕ := Pbox + X + X * O + 2 * X + 2
  let Qp := allocatedFiniteIdealProfileLog X Pl
  let poly : Polynomial ℕ := 10 * X + 6 * Qp + 2 * ((m + 1 : ℕ) * X) + (2 * X + 1) * O + 19
  obtain ⟨A, hA, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨A, hA, ?_⟩
  intro D p v F Prho Pk target B hD hp hv hF hPrho hPk htarget hB outputs axes
    hout haxes hdim hprofile Eg Op Plong Q
  let R := D + p + v + F + Prho + Pk + target + B
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hBR : B ≤ R := by dsimp [R]; linarith
  have hDR : D ≤ R := by dsimp [R]; linarith
  have hpR : p ≤ R := by dsimp [R]; linarith
  have hvR : v ≤ R := by dsimp [R]; linarith
  have hFR : F ≤ R := by dsimp [R]; linarith
  have hPrhoR : Prho ≤ R := by dsimp [R]; linarith
  have hPkR : Pk ≤ R := by dsimp [R]; linarith
  have htR : target ≤ R := by dsimp [R]; linarith
  have hEg : 0 ≤ Eg := by dsimp [Eg]; positivity
  have hEgR : Eg ≤ R ^ 2 + 2 * R + 1 := by
    have hprod := mul_le_mul (hout.trans hDR) hPrhoR hPrho hR
    dsimp only [Eg]
    nlinarith only [hprod, htR, hFR]
  let Ob := (3 * R + (R ^ 2 + 2 * R + 1) + b) ^ b
  have hOb : 0 ≤ Ob := by dsimp [Ob]; positivity
  have hOp : 0 ≤ Op := allocatedSlicedGridResourceLog_nonneg m dim hD hp hv hEg
  have hOpR : Op ≤ Ob := (hgrid hD hp hv hEg).trans
    (pow_le_pow_left₀ (by positivity) (by linarith only [hDR, hpR, hvR, hEgR]) b)
  let Plb := (((m + 2) * dim + m + 4 : ℕ) : ℝ) + R + R * Ob + 2 * R + 2
  have hPlb : 0 ≤ Plb := by dsimp [Plb]; positivity
  have hPl : 0 ≤ Plong := by dsimp [Plong]; positivity
  have hPlR : Plong ≤ Plb := by
    have hm : (axes : ℝ) * max Op 0 ≤ R * Ob := by
      rw [max_eq_left hOp]
      exact mul_le_mul (haxes.trans hDR) hOpR hOp hR
    dsimp only [Plong, Plb]
    push_cast
    linarith only [hPrhoR, htR, hFR, hm]
  let Qb := allocatedFiniteIdealProfileLog R Plb
  have hQb : 0 ≤ Qb := (allocatedFiniteIdeal_budget_nonneg m hR hPlb (le_refl (0 : ℝ))).1
  have hQ : 0 ≤ Q := (idealSiteLogBudget_bounds outputs dim hPl).1
  have hQR : Q ≤ Qb := by
    apply (idealSiteLogBudget_le_finite_profile hPl hout hdim hprofile).trans
    change allocatedFiniteIdealProfileLog D Plong ≤ allocatedFiniteIdealProfileLog R Plb
    unfold allocatedFiniteIdealProfileLog
    gcongr
  have hcost : 10 * B + 6 * Q + 2 * ((m + 1 : ℕ) * Pk) + (2 * B + 1) * Op + 19 ≤
      10 * R + 6 * Qb + 2 * ((m + 1 : ℕ) * R) + (2 * R + 1) * Ob + 19 := by
    gcongr
  apply hcost.trans
  simpa [poly, X, O, Pbox, Pl, Qp, Ob, Plb, Qb, allocatedFiniteIdealProfileLog,
    Polynomial.eval₂_pow] using hbound R hR

theorem allocatedAffineAnalytic_bounds (m dim outputs axes gridaxes : ℕ)
    {D p v F Prho Pk target B : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hv : 0 ≤ v) (hF : 0 ≤ F)
    (hPrho : 0 ≤ Prho) (hPk : 0 ≤ Pk) (htarget : 0 ≤ target) (hB : 0 ≤ B)
    (hout : (outputs : ℝ) ≤ D) (haxes : (axes : ℝ) ≤ D)
    (hdim : (dim : ℝ) ≤ D) (hprofile : (probabilityProfileLipschitz : ℝ) ≤ D)
    (hDB : D ≤ B) (hgrid : (gridaxes : ℝ) ≤ B)
    (cutoff coord Qgrid r radius : ℝ≥0) (hr : 1 ≤ r) (hradius : 1 ≤ radius)
    (hc : (cutoff : ℝ) ≤ Real.exp B) (hcoord : (coord : ℝ) ≤ Real.exp B)
    (hQgrid : (Qgrid : ℝ) ≤ Real.exp B)
    (M period : ℕ) (hM : (M : ℝ) ≤ Real.exp Pk) (hperiod : period ≤ M ^ (m + 1)) :
    let A := Classical.choose (exists_allocatedAffineAnalytic_budget m dim)
    let Eg := outputs * Prho + (target + F) + 1
    let Op := allocatedSlicedGridResourceLog m dim D p v Eg
    let Plong := ((m : ℝ) + 2) * Fintype.card (Fin dim) + m + 4 + Prho + axes * max Op 0 + (target + F) + 2
    let Q := idealSiteLogBudget outputs (Fintype.card (Fin dim)) Plong
    let Llong : ℝ≥0 := (axes * cutoff / (2 * r)) * coord +
      max ((⟨Real.exp (axes + 6 * Q + 12), Real.exp_nonneg _⟩ + axes * cutoff / (2 * radius)) * coord * (M ^ (m + 1))) (4 * (M ^ (m + 1)))
    let Lprimitive : ℝ≥0 := ⟨Real.exp Op, Real.exp_nonneg _⟩
    let Lgrid : ℝ≥0 := max (gridaxes * Lprimitive * Qgrid * coord * Lprimitive ^ gridaxes)
      (4 * Lprimitive ^ gridaxes)
    (((Llong + Lgrid) * (period * Lprimitive ^ gridaxes) : ℝ≥0) : ℝ) ≤
      Real.exp ((D + p + v + F + Prho + Pk + target + B + A) ^ A) ∧
    (period : ℝ) * (Real.exp Op) ^ gridaxes ≤
      Real.exp ((D + p + v + F + Prho + Pk + target + B + A) ^ A) := by
  intro A Eg Op Plong Q Llong Lprimitive Lgrid
  have hEg : 0 ≤ Eg := by dsimp only [Eg]; positivity
  have hOp := allocatedSlicedGridResourceLog_nonneg m dim hD hp hv hEg
  have hPlong : 0 ≤ Plong := by dsimp only [Plong]; positivity
  have hQ := (idealSiteLogBudget_bounds outputs (Fintype.card (Fin dim)) hPlong).1
  have hMp : ((M ^ (m + 1) : ℝ≥0) : ℝ) ≤ Real.exp (((m + 1 : ℕ) : ℝ) * Pk) := by
    change (M : ℝ) ^ (m + 1) ≤ _
    calc
      _ ≤ (Real.exp Pk) ^ (m + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hM _
      _ = _ := (Real.exp_nat_mul _ _).symm
  have hper : (period : ℝ) ≤ Real.exp (((m + 1 : ℕ) : ℝ) * Pk) :=
    (by exact_mod_cast hperiod : (period : ℝ) ≤ (M : ℝ) ^ (m + 1)).trans hMp
  have hlog : 10 * B + 6 * Q + 2 * (((m + 1 : ℕ) : ℝ) * Pk) + (2 * B + 1) * Op + 19 ≤
      (D + p + v + F + Prho + Pk + target + B + A) ^ A := by
    simpa only [Q, Plong, Fintype.card_fin] using
      (Classical.choose_spec (exists_allocatedAffineAnalytic_budget m dim)).2
        hD hp hv hF hPrho hPk htarget hB outputs axes hout haxes hdim hprofile
  exact ⟨(allocatedAffineFactor_nnreal_exp_bound cutoff coord Qgrid (M ^ (m + 1)) period r radius
    axes gridaxes hB hQ hOp (by positivity) (haxes.trans hDB) hgrid hc hcoord hQgrid hMp hper
    hr hradius).trans (Real.exp_le_exp.mpr hlog),
    (allocatedAffineCover_exp_bound gridaxes hB hOp hgrid hper).trans
      (Real.exp_le_exp.mpr (le_trans (by
        have hper0 : 0 ≤ (((m + 1 : ℕ) : ℝ) * Pk) := mul_nonneg (Nat.cast_nonneg _) hPk
        nlinarith only [hB, hQ, hOp, hper0, mul_nonneg hB hOp]) hlog))⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedModularCanonicalDetectorPeriodBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem exists_canonicalSlicedModelPrefactor_budget (m dim : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I : Fin m → Type*} [∀ j, Fintype (I j)]
      {n : Fin m → ℕ} {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
      {P Pnum Pk : ℝ}, 0 ≤ P → Pnum ∈ Set.Icc 0 P → Pk ∈ Set.Icc 0 P →
      (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ P →
      (∀ j, (Fintype.card (Q j) : ℝ) ≤ P) →
      let Fmodel := (m * (2 : ℝ) ^ Fintype.card (Fin dim)) * (Pnum + 8) * (1 + 4 * Pnum) +
        Fintype.card (LayerSamplerAxis I n) * ((m * 2 ^ (m + 1) : ℕ) * Pk) +
        ∑ j : Fin m, (Fintype.card (Q j) : ℝ) *
          (Fintype.card (boundedBooleanJetRows (Fin dim) (j.val + 1) : Type) * ((m + 1 : ℕ) * Pk))
      Fmodel ∈ Set.Icc 0 ((P + C) ^ C) := by
  let rows : ℕ := ∑ j : Fin m,
    Fintype.card (boundedBooleanJetRows (Fin dim) (j.val + 1) : Type)
  let X : Polynomial ℕ := Polynomial.X
  let poly := Polynomial.C (m * 2 ^ dim) * (X + 8) * (1 + 4 * X) +
    X * (Polynomial.C (m * 2 ^ (m + 1)) * X) +
    X * (Polynomial.C rows * (Polynomial.C (m + 1) * X))
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨C, hC, ?_⟩
  intro I _ n Q _ P Pnum Pk hP hPnum hPk haxes hQ Fmodel
  have hnum : 0 ≤ Pnum := hPnum.1
  have hk : 0 ≤ Pk := hPk.1
  have hsum : (∑ j : Fin m, (Fintype.card (Q j) : ℝ) *
      (Fintype.card (boundedBooleanJetRows (Fin dim) (j.val + 1) : Type) * ((m + 1 : ℕ) * Pk))) ≤
      P * (rows * ((m + 1 : ℕ) * P)) := by
    calc
      _ ≤ ∑ j : Fin m, P *
          (Fintype.card (boundedBooleanJetRows (Fin dim) (j.val + 1) : Type) * ((m + 1 : ℕ) * P)) := by
        apply Finset.sum_le_sum
        intro j _
        gcongr
        exact hQ j
        exact hPk.2
      _ = _ := by
        simp only [rows, Nat.cast_sum]
        rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hF : Fmodel ≤ (m * (2 : ℝ) ^ dim) * (P + 8) * (1 + 4 * P) +
      P * ((m * 2 ^ (m + 1) : ℕ) * P) + P * (rows * ((m + 1 : ℕ) * P)) := by
    dsimp only [Fmodel]
    simp only [Fintype.card_fin]
    apply add_le_add _ hsum
    gcongr
    exact hPnum.2
    exact hPnum.2
    exact hPk.2
  refine ⟨by dsimp only [Fmodel]; positivity, hF.trans ?_⟩
  simpa [poly, X, Polynomial.eval₂_pow] using hbound P hP

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

theorem exists_canonicalSlicedPeriod_common_budget (m dim nX Cgrid : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {A : Type*} [Fintype A]
      (n : Fin m → ℕ) (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
      {P Pk Qstride p : ℝ}, 0 ≤ P → Pk ∈ Set.Icc 0 P →
      Qstride ∈ Set.Icc 0 P → p ∈ Set.Icc 0 P →
      (Fintype.card A : ℝ) ≤ P → (∀ j, (n j : ℝ) ≤ P) →
      (∀ j, (Fintype.card (Q j) : ℝ) ≤ P) →
      let O := fun j : Fin m => (boundedBooleanJetRows (Fin dim) (j.val + 1) : Type)
      let budget := (P + C) ^ C
      let L := ((m + 1 : ℕ) : ℝ) * Pk
      let qlog := L + nX * Qstride
      let maskLog := (Fintype.card A : ℝ) * ((m * 2 ^ (m + 1) : ℕ) * Pk) +
        ∑ j, (Fintype.card (Q j) : ℝ) * (Fintype.card (O j) * L)
      let labelLog := (∑ j, (n j : ℝ) * L) + ∑ j, (Fintype.card (Q j) : ℝ) * L
      P ≤ budget ∧ L ∈ Set.Icc 0 budget ∧ qlog ∈ Set.Icc 0 budget ∧
      (p + 1) ∈ Set.Icc 0 budget ∧ maskLog ∈ Set.Icc 0 budget ∧
      labelLog ∈ Set.Icc 0 budget ∧
      ((dim : ℝ) + qlog + (p + 1) + 1) ∈ Set.Icc 0 budget ∧
      ((Cgrid : ℝ) + ((dim + 1 : ℕ) : ℝ) * qlog + (p + 1) + 4) ∈ Set.Icc 0 budget ∧
      ∀ {M period : ℕ} [NeZero period],
        (M : ℝ) ≤ Real.exp Pk → period ≤ M ^ (m + 1) →
        (period : ℝ) ≤ Real.exp budget ∧
        (layerKernelIndexBound m M : ℝ) ^ Fintype.card A * coefficientDeckPeriodCap O Q period ≤
          Real.exp budget ∧
        (Fintype.card ((∀ j, Fin (n j) → ZMod period) × (∀ j, Q j → ZMod period)) : ℝ) ≤
          Real.exp budget := by
  let rows : ℕ := ∑ j : Fin m, Fintype.card
    (boundedBooleanJetRows (Fin dim) (j.val + 1) : Type)
  let X : Polynomial ℕ := Polynomial.X
  let Lp := Polynomial.C (m + 1) * X
  let Qp := Lp + Polynomial.C nX * X
  let Mp := X * (Polynomial.C (m * 2 ^ (m + 1)) * X) + X * (Polynomial.C rows * Lp)
  let labelp := Polynomial.C (2 * m) * X * Lp
  let tp := Polynomial.C dim + Qp + (X + 1) + 1
  let gp := Polynomial.C Cgrid + Polynomial.C (dim + 1) * Qp + (X + 1) + 4
  let poly := X + Lp + Mp + labelp + tp + gp
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨C, hC, ?_⟩
  intro A _ n Q _ P Pk Qstride p hP hPk hQstride hp hA hn hQ O budget L qlog maskLog labelLog
  have hPk0 : 0 ≤ Pk := hPk.1
  have hp0 : 0 ≤ p := hp.1
  let Lb := ((m + 1 : ℕ) : ℝ) * P
  let Qb := Lb + nX * P
  let Mb := P * ((m * 2 ^ (m + 1) : ℕ) * P) + P * (rows * Lb)
  let labelb := (2 * m : ℕ) * P * Lb
  let tb := (dim : ℝ) + Qb + (P + 1) + 1
  let gb := (Cgrid : ℝ) + ((dim + 1 : ℕ) : ℝ) * Qb + (P + 1) + 4
  have hLb : 0 ≤ Lb := by dsimp only [Lb]; positivity
  have hQb : 0 ≤ Qb := by dsimp only [Qb]; positivity
  have hMb : 0 ≤ Mb := by dsimp only [Mb]; positivity
  have hlb : 0 ≤ labelb := by dsimp only [labelb]; positivity
  have htb : 0 ≤ tb := by dsimp only [tb]; positivity
  have hgb : 0 ≤ gb := by dsimp only [gb]; positivity
  have htotal : P + Lb + Mb + labelb + tb + gb ≤ budget := by
    simpa [poly, X, Lp, Qp, Mp, labelp, tp, gp, Lb, Qb, Mb, labelb, tb, gb,
      Polynomial.eval₂_pow] using hbound P hP
  have hL : L ≤ Lb := mul_le_mul_of_nonneg_left hPk.2 (Nat.cast_nonneg _)
  have hL0 : 0 ≤ L := mul_nonneg (Nat.cast_nonneg _) hPk.1
  have hqlog : qlog ≤ Qb := add_le_add hL
    (mul_le_mul_of_nonneg_left hQstride.2 (Nat.cast_nonneg _))
  have hqlog0 : 0 ≤ qlog := add_nonneg hL0 (mul_nonneg (Nat.cast_nonneg _) hQstride.1)
  have hsum : (∑ j, (Fintype.card (Q j) : ℝ) * (Fintype.card (O j) * L)) ≤ P * (rows * Lb) := by
    calc
      _ ≤ ∑ j : Fin m, P * (Fintype.card (O j) * Lb) := by
        apply Finset.sum_le_sum
        intro j _
        gcongr
        exact hQ j
      _ = _ := by
        simp only [O, rows, Nat.cast_sum]
        rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hmask : maskLog ≤ Mb := by
    apply add_le_add _ hsum
    gcongr
    exact hPk.2
  have hlabel : labelLog ≤ labelb := by
    calc
      _ ≤ (∑ _j : Fin m, P * Lb) + ∑ _j : Fin m, P * Lb := by
        apply add_le_add
        · apply Finset.sum_le_sum
          intro j _
          gcongr
          exact hn j
        · apply Finset.sum_le_sum
          intro j _
          gcongr
          exact hQ j
      _ = _ := by simp only [labelb, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
  have ht : (dim : ℝ) + qlog + (p + 1) + 1 ≤ tb := by
    dsimp only [tb]
    gcongr
    exact hp.2
  have hg : (Cgrid : ℝ) + ((dim + 1 : ℕ) : ℝ) * qlog + (p + 1) + 4 ≤ gb := by
    dsimp only [gb]
    gcongr
    exact hp.2
  have hLbudget : L ≤ budget := by linarith
  have hmaskbudget : maskLog ≤ budget := by linarith
  have hlabelbudget : labelLog ≤ budget := by linarith
  refine ⟨by linarith, ⟨hL0, hLbudget⟩,
    ⟨hqlog0, ?_⟩, ⟨by positivity, ?_⟩,
    ⟨by dsimp only [maskLog]; positivity, hmaskbudget⟩,
    ⟨by dsimp only [labelLog]; positivity, hlabelbudget⟩,
    ⟨by positivity, by linarith⟩, ⟨by positivity, by linarith⟩, ?_⟩
  · dsimp only [tb] at htotal htb
    linarith [Nat.cast_nonneg (α := ℝ) dim]
  · dsimp only [tb] at htotal htb
    linarith [Nat.cast_nonneg (α := ℝ) dim, hp.2]
  · intro M period _ hM hperiod
    obtain ⟨hperiodBound, hmaskBound, hlabelBound⟩ :=
      canonicalPeriod_primitive_bounds A n O Q hM hperiod
    exact ⟨hperiodBound.trans (Real.exp_le_exp.mpr hLbudget),
      hmaskBound.trans (Real.exp_le_exp.mpr hmaskbudget),
      hlabelBound.trans (Real.exp_le_exp.mpr hlabelbudget)⟩

theorem exists_detectedCanonical_common_grid_budget (m dim nX : ℕ) (Ag : ℝ≥0) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {A : Type*} [Fintype A]
      (n : Fin m → ℕ) (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
      {P Pk Qstride p : ℝ}, 0 ≤ P → Pk ∈ Set.Icc 0 P →
      Qstride ∈ Set.Icc 0 P → p ∈ Set.Icc 0 P →
      (Fintype.card A : ℝ) ≤ P → (∀ j, (n j : ℝ) ≤ P) →
      (∀ j, (Fintype.card (Q j) : ℝ) ≤ P) →
      let O := fun j : Fin m => (boundedBooleanJetRows (Fin dim) (j.val + 1) : Type)
      let budget := (P + C) ^ C
      let δ := Real.exp (-(p + 1))
      P ≤ budget ∧ 0 < δ ∧ δ ≤ 1 ∧ δ⁻¹ ≤ Real.exp budget ∧
      ∃ T : ℕ, (T : ℝ) ≤ Real.exp budget ∧
      ∀ {M period : ℕ} [NeZero period] (stride : Fin nX → ℕ),
        (M : ℝ) ≤ Real.exp Pk → period ≤ M ^ (m + 1) →
        (∀ i, 0 < stride i) → (∀ i, (stride i : ℝ) ≤ Real.exp Qstride) →
        let modulus := residueRefinedPeriod period stride
        (period : ℝ) ≤ Real.exp budget ∧
        (layerKernelIndexBound m M : ℝ) ^ Fintype.card A * coefficientDeckPeriodCap O Q period ≤
          Real.exp budget ∧
        (Fintype.card ((∀ j, Fin (n j) → ZMod period) × (∀ j, Q j → ZMod period)) : ℝ) ≤
          Real.exp budget ∧
        (((dim + 1) * modulus : ℕ) : ℝ) / δ ≤ T ∧
        1 ≤ Real.exp budget ∧
        scalarCubePrimitiveEnvelope Empty Ag 16 (128 * probabilityProfileLipschitz) 1 ≤ Real.exp budget ∧
        scalarCubePrimitiveEnvelope (Fin dim) Ag 1 0 modulus ≤ Real.exp budget ∧
        ∀ {Y : Type*} (step : Y → ℕ),
          (∀ y, (step y : ℝ) ≤ 4 * Real.exp (p + 1)) →
          ∀ y, ((step y * modulus : ℕ) : ℝ) ≤ Real.exp budget := by
  obtain ⟨Cgrid, _, hgrid⟩ := exists_detectedCanonicalGridParameters m dim nX Ag
  obtain ⟨C, hC, hbudget⟩ := exists_canonicalSlicedPeriod_common_budget m dim nX Cgrid
  refine ⟨C, hC, ?_⟩
  intro A _ n Q _ P Pk Qstride p hP hPk hQstride hp hA hn hQ O budget δ
  obtain ⟨hPB, _, _, hF, _, _, htg, hpg, hperiodBounds⟩ :=
    hbudget n Q hP hPk hQstride hp hA hn hQ
  obtain ⟨hδ, hδone, hδinv, _, _, T, hT, hgridAll⟩ := hgrid hPk.1 hQstride.1 hp.1
  refine ⟨hPB, hδ, hδone, hδinv.trans (Real.exp_le_exp.mpr hF.2), T,
    hT.trans (Real.exp_le_exp.mpr htg.2), ?_⟩
  intro M period _ stride hM hperiod hstride hstrideBound modulus
  obtain ⟨hpBound, hmBound, hlBound⟩ := hperiodBounds hM hperiod
  obtain ⟨hQT, hPg, hcP, hsP, hstep⟩ :=
    hgridAll stride hM (NeZero.pos period) hperiod hstride hstrideBound
  have hgexp := Real.exp_le_exp.mpr hpg.2
  refine ⟨hpBound, hmBound, hlBound, hQT, hPg.trans hgexp,
    hcP.trans hgexp, hsP.trans hgexp, ?_⟩
  intro Y step hstepBound y
  exact (hstep step hstepBound y).trans hgexp

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

theorem exists_preparedModularCanonicalDetector_period_budget (m dim Cgrid : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {nX : ℕ} {A : Type*} [Fintype A]
      (n : Fin m → ℕ) (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
      {P Pk Qstride p : ℝ}, 0 ≤ P → (nX : ℝ) ≤ P → Pk ∈ Set.Icc 0 P →
      Qstride ∈ Set.Icc 0 P → p ∈ Set.Icc 0 P →
      (Fintype.card A : ℝ) ≤ P → (∀ j, (n j : ℝ) ≤ P) →
      (∀ j, (Fintype.card (Q j) : ℝ) ≤ P) →
      let O := fun j : Fin m => (boundedBooleanJetRows (Fin dim) (j.val + 1) : Type)
      let budget := (P + C) ^ C
      let L := ((m + 1 : ℕ) : ℝ) * Pk
      let qlog := L + nX * Qstride
      let maskLog := (Fintype.card A : ℝ) * ((m * 2 ^ (m + 1) : ℕ) * Pk) +
        ∑ j, (Fintype.card (Q j) : ℝ) * (Fintype.card (O j) * L)
      let labelLog := (∑ j, (n j : ℝ) * L) + ∑ j, (Fintype.card (Q j) : ℝ) * L
      P ≤ budget ∧ L ∈ Set.Icc 0 budget ∧ qlog ∈ Set.Icc 0 budget ∧
      (p + 1) ∈ Set.Icc 0 budget ∧ maskLog ∈ Set.Icc 0 budget ∧
      labelLog ∈ Set.Icc 0 budget ∧
      ((dim : ℝ) + qlog + (p + 1) + 1) ∈ Set.Icc 0 budget ∧
      ((Cgrid : ℝ) + ((dim + 1 : ℕ) : ℝ) * qlog + (p + 1) + 4) ∈ Set.Icc 0 budget ∧
      ∀ {M period : ℕ} [NeZero period],
        (M : ℝ) ≤ Real.exp Pk → period ≤ M ^ (m + 1) →
        (period : ℝ) ≤ Real.exp budget ∧
        (layerKernelIndexBound m M : ℝ) ^ Fintype.card A * coefficientDeckPeriodCap O Q period ≤
          Real.exp budget ∧
        (Fintype.card ((∀ j, Fin (n j) → ZMod period) × (∀ j, Q j → ZMod period)) : ℝ) ≤
          Real.exp budget := by
  let rows : ℕ := ∑ j : Fin m, Fintype.card
    (boundedBooleanJetRows (Fin dim) (j.val + 1) : Type)
  let X : Polynomial ℕ := Polynomial.X
  let Lp := Polynomial.C (m + 1) * X
  let Qp := Lp + X * X
  let Mp := X * (Polynomial.C (m * 2 ^ (m + 1)) * X) + X * (Polynomial.C rows * Lp)
  let labelp := Polynomial.C (2 * m) * X * Lp
  let tp := Polynomial.C dim + Qp + (X + 1) + 1
  let gp := Polynomial.C Cgrid + Polynomial.C (dim + 1) * Qp + (X + 1) + 4
  let poly := X + Lp + Mp + labelp + tp + gp
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨C, hC, ?_⟩
  intro nX A _ n Q _ P Pk Qstride p hP hnX hPk hQstride hp hA hn hQ O budget L qlog maskLog labelLog
  have hPk0 : 0 ≤ Pk := hPk.1
  have hp0 : 0 ≤ p := hp.1
  let Lb := ((m + 1 : ℕ) : ℝ) * P
  let Qb := Lb + P * P
  let Mb := P * ((m * 2 ^ (m + 1) : ℕ) * P) + P * (rows * Lb)
  let labelb := (2 * m : ℕ) * P * Lb
  let tb := (dim : ℝ) + Qb + (P + 1) + 1
  let gb := (Cgrid : ℝ) + ((dim + 1 : ℕ) : ℝ) * Qb + (P + 1) + 4
  have hLb : 0 ≤ Lb := by dsimp only [Lb]; positivity
  have hQb : 0 ≤ Qb := by dsimp only [Qb]; positivity
  have hMb : 0 ≤ Mb := by dsimp only [Mb]; positivity
  have hlb : 0 ≤ labelb := by dsimp only [labelb]; positivity
  have htb : 0 ≤ tb := by dsimp only [tb]; positivity
  have hgb : 0 ≤ gb := by dsimp only [gb]; positivity
  have htotal : P + Lb + Mb + labelb + tb + gb ≤ budget := by
    simpa [poly, X, Lp, Qp, Mp, labelp, tp, gp, Lb, Qb, Mb, labelb, tb, gb,
      Polynomial.eval₂_pow] using hbound P hP
  have hL : L ≤ Lb := mul_le_mul_of_nonneg_left hPk.2 (Nat.cast_nonneg _)
  have hL0 : 0 ≤ L := mul_nonneg (Nat.cast_nonneg _) hPk.1
  have hqlog : qlog ≤ Qb := add_le_add hL
    (mul_le_mul hnX hQstride.2 hQstride.1 hP)
  have hqlog0 : 0 ≤ qlog := add_nonneg hL0 (mul_nonneg (Nat.cast_nonneg _) hQstride.1)
  have hsum : (∑ j, (Fintype.card (Q j) : ℝ) * (Fintype.card (O j) * L)) ≤ P * (rows * Lb) := by
    calc
      _ ≤ ∑ j : Fin m, P * (Fintype.card (O j) * Lb) := by
        apply Finset.sum_le_sum
        intro j _
        gcongr
        exact hQ j
      _ = _ := by
        simp only [O, rows, Nat.cast_sum]
        rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hmask : maskLog ≤ Mb := by
    apply add_le_add _ hsum
    gcongr
    exact hPk.2
  have hlabel : labelLog ≤ labelb := by
    calc
      _ ≤ (∑ _j : Fin m, P * Lb) + ∑ _j : Fin m, P * Lb := by
        apply add_le_add
        · apply Finset.sum_le_sum
          intro j _
          gcongr
          exact hn j
        · apply Finset.sum_le_sum
          intro j _
          gcongr
          exact hQ j
      _ = _ := by simp only [labelb, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
  have ht : (dim : ℝ) + qlog + (p + 1) + 1 ≤ tb := by
    dsimp only [tb]
    gcongr
    exact hp.2
  have hg : (Cgrid : ℝ) + ((dim + 1 : ℕ) : ℝ) * qlog + (p + 1) + 4 ≤ gb := by
    dsimp only [gb]
    gcongr
    exact hp.2
  have hLbudget : L ≤ budget := by linarith
  have hmaskbudget : maskLog ≤ budget := by linarith
  have hlabelbudget : labelLog ≤ budget := by linarith
  refine ⟨by linarith, ⟨hL0, hLbudget⟩,
    ⟨hqlog0, ?_⟩, ⟨by positivity, ?_⟩,
    ⟨by dsimp only [maskLog]; positivity, hmaskbudget⟩,
    ⟨by dsimp only [labelLog]; positivity, hlabelbudget⟩,
    ⟨by positivity, by linarith⟩, ⟨by positivity, by linarith⟩, ?_⟩
  · dsimp only [tb] at htotal htb
    linarith [Nat.cast_nonneg (α := ℝ) dim]
  · dsimp only [tb] at htotal htb
    linarith [Nat.cast_nonneg (α := ℝ) dim, hp.2]
  · intro M period _ hM hperiod
    obtain ⟨hperiodBound, hmaskBound, hlabelBound⟩ :=
      canonicalPeriod_primitive_bounds A n O Q hM hperiod
    exact ⟨hperiodBound.trans (Real.exp_le_exp.mpr hLbudget),
      hmaskBound.trans (Real.exp_le_exp.mpr hmaskbudget),
      hlabelBound.trans (Real.exp_le_exp.mpr hlabelbudget)⟩

theorem exists_preparedModularCanonicalDetector_grid_parameters (m dim : ℕ) (A : ℝ≥0) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {nX : ℕ} {Pk Qstride p : ℝ},
      0 ≤ Pk → 0 ≤ Qstride → 0 ≤ p →
      let Q := ((m + 1 : ℕ) : ℝ) * Pk + nX * Qstride
      let tg := (dim : ℝ) + Q + (p + 1) + 1
      let pg := (C : ℝ) + ((dim + 1 : ℕ) : ℝ) * Q + (p + 1) + 4
      let δ := Real.exp (-(p + 1))
      0 < δ ∧ δ ≤ 1 ∧ δ⁻¹ ≤ Real.exp (p + 1) ∧ 0 ≤ tg ∧ 0 ≤ pg ∧
      ∃ T : ℕ, (T : ℝ) ≤ Real.exp tg ∧
      ∀ {M period : ℕ} (stride : Fin nX → ℕ),
        (M : ℝ) ≤ Real.exp Pk → 0 < period → period ≤ M ^ (m + 1) →
        (∀ i, 0 < stride i) → (∀ i, (stride i : ℝ) ≤ Real.exp Qstride) →
        let q := residueRefinedPeriod period stride
        (((dim + 1) * q : ℕ) : ℝ) / δ ≤ T ∧
        1 ≤ Real.exp pg ∧
        scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ Real.exp pg ∧
        scalarCubePrimitiveEnvelope (Fin dim) A 1 0 q ≤ Real.exp pg ∧
        ∀ {Y : Type*} (step : Y → ℕ),
          (∀ y, (step y : ℝ) ≤ 4 * Real.exp (p + 1)) →
          ∀ y, ((step y * q : ℕ) : ℝ) ≤ Real.exp pg := by
  obtain ⟨C, hC, hparameters⟩ := exists_uniform_slicedGridParameters dim A
  refine ⟨C, hC, ?_⟩
  intro nX Pk Qstride p hPk hQstride hp Q tg pg δ
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hF : 0 ≤ p + 1 := by positivity
  have hδ : 0 < δ := Real.exp_pos _
  have hδF : δ⁻¹ ≤ Real.exp (p + 1) := by
    simp only [δ, Real.exp_neg, inv_inv, le_refl]
  obtain ⟨T, hT, hgrid⟩ := hparameters hF hQ
  refine ⟨hδ, Real.exp_le_one_iff.mpr (by linarith), hδF,
    by dsimp only [tg]; positivity, by dsimp only [pg]; positivity, T, hT, ?_⟩
  intro M period stride hM hperiod hperiodBound hstride hstrideBound q
  have hperiodLog : (period : ℝ) ≤ Real.exp (((m + 1 : ℕ) : ℝ) * Pk) := by
    calc
      _ ≤ ((M ^ (m + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hperiodBound
      _ = (M : ℝ) ^ (m + 1) := Nat.cast_pow _ _
      _ ≤ (Real.exp Pk) ^ (m + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hM _
      _ = _ := (Real.exp_nat_mul _ _).symm
  have hq : 0 < q := residueRefinedPeriod_pos hperiod stride hstride
  have hqQ : (q : ℝ) ≤ Real.exp Q := by
    simpa only [Fintype.card_fin] using residueRefinedPeriod_exp_bound period stride hperiodLog hstrideBound
  have hstepZero : ((0 : ℕ) : ℝ) ≤ 4 * Real.exp (p + 1) := by
    simpa only [Nat.cast_zero] using
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.exp_nonneg (p + 1))
  obtain ⟨hQT, hPg, hcP, hsP, _⟩ := hgrid (step := 0) hδ hδF hq hqQ hstepZero
  refine ⟨hQT, hPg, hcP, hsP, ?_⟩
  intro Y step hstep y
  exact (hgrid hδ hδF hq hqQ (hstep y)).2.2.2.2

theorem exists_preparedModularCanonicalDetector_common_grid_budget (m dim : ℕ) (Ag : ℝ≥0) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {nX : ℕ} {A : Type*} [Fintype A]
      (n : Fin m → ℕ) (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
      {P Pk Qstride p : ℝ}, 0 ≤ P → (nX : ℝ) ≤ P → Pk ∈ Set.Icc 0 P →
      Qstride ∈ Set.Icc 0 P → p ∈ Set.Icc 0 P →
      (Fintype.card A : ℝ) ≤ P → (∀ j, (n j : ℝ) ≤ P) →
      (∀ j, (Fintype.card (Q j) : ℝ) ≤ P) →
      let O := fun j : Fin m => (boundedBooleanJetRows (Fin dim) (j.val + 1) : Type)
      let budget := (P + C) ^ C
      let δ := Real.exp (-(p + 1))
      P ≤ budget ∧ 0 < δ ∧ δ ≤ 1 ∧ δ⁻¹ ≤ Real.exp budget ∧
      ∃ T : ℕ, (T : ℝ) ≤ Real.exp budget ∧
      ∀ {M period : ℕ} [NeZero period] (stride : Fin nX → ℕ),
        (M : ℝ) ≤ Real.exp Pk → period ≤ M ^ (m + 1) →
        (∀ i, 0 < stride i) → (∀ i, (stride i : ℝ) ≤ Real.exp Qstride) →
        let modulus := residueRefinedPeriod period stride
        (period : ℝ) ≤ Real.exp budget ∧
        (layerKernelIndexBound m M : ℝ) ^ Fintype.card A * coefficientDeckPeriodCap O Q period ≤
          Real.exp budget ∧
        (Fintype.card ((∀ j, Fin (n j) → ZMod period) × (∀ j, Q j → ZMod period)) : ℝ) ≤
          Real.exp budget ∧
        (((dim + 1) * modulus : ℕ) : ℝ) / δ ≤ T ∧
        1 ≤ Real.exp budget ∧
        scalarCubePrimitiveEnvelope Empty Ag 16 (128 * probabilityProfileLipschitz) 1 ≤ Real.exp budget ∧
        scalarCubePrimitiveEnvelope (Fin dim) Ag 1 0 modulus ≤ Real.exp budget ∧
        ∀ {Y : Type*} (step : Y → ℕ),
          (∀ y, (step y : ℝ) ≤ 4 * Real.exp (p + 1)) →
          ∀ y, ((step y * modulus : ℕ) : ℝ) ≤ Real.exp budget := by
  obtain ⟨Cgrid, _, hgrid⟩ := exists_preparedModularCanonicalDetector_grid_parameters m dim Ag
  obtain ⟨C, hC, hbudget⟩ := exists_preparedModularCanonicalDetector_period_budget m dim Cgrid
  refine ⟨C, hC, ?_⟩
  intro nX A _ n Q _ P Pk Qstride p hP hnX hPk hQstride hp hA hn hQ O budget δ
  obtain ⟨hPB, _, _, hF, _, _, htg, hpg, hperiodBounds⟩ :=
    hbudget n Q hP hnX hPk hQstride hp hA hn hQ
  obtain ⟨hδ, hδone, hδinv, _, _, T, hT, hgridAll⟩ := hgrid (nX := nX) hPk.1 hQstride.1 hp.1
  refine ⟨hPB, hδ, hδone, hδinv.trans (Real.exp_le_exp.mpr hF.2), T,
    hT.trans (Real.exp_le_exp.mpr htg.2), ?_⟩
  intro M period _ stride hM hperiod hstride hstrideBound modulus
  obtain ⟨hpBound, hmBound, hlBound⟩ := hperiodBounds hM hperiod
  obtain ⟨hQT, hPg, hcP, hsP, hstep⟩ :=
    hgridAll stride hM (NeZero.pos period) hperiod hstride hstrideBound
  have hgexp := Real.exp_le_exp.mpr hpg.2
  refine ⟨hpBound, hmBound, hlBound, hQT, hPg.trans hgexp,
    hcP.trans hgexp, hsP.trans hgexp, ?_⟩
  intro Y step hstepBound y
  exact (hstep step hstepBound y).trans hgexp

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedModularGeneralNativeBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

def allocatedAmbientNormalizationLog {A : Type*} [Semiring A]
    (dim : ℕ) (D V Q E : A) : A :=
  (dim + 1 : ℕ) * D * (8 + Q + E) + (dim : ℕ) * D * (V + 1)

theorem finiteProductPower_exponential_bound {X : Type*} [Fintype X]
    (f : X → ℝ) {B D : ℝ} (hB : 0 ≤ B) (hf0 : ∀ x, 0 ≤ f x)
    (hf : ∀ x, f x ≤ Real.exp B) (hX : (Fintype.card X : ℝ) ≤ D) (n : ℕ) :
    (∏ x, f x ^ n) ≤ Real.exp ((n : ℝ) * D * B) := by
  calc
    _ ≤ ∏ _x : X, (Real.exp B) ^ n := Finset.prod_le_prod₀
      (fun x _ => pow_nonneg (hf0 x) _) (fun x _ => pow_le_pow_left₀ (hf0 x) (hf x) _)
    _ = Real.exp ((Fintype.card X : ℝ) * ((n : ℝ) * B)) := by
      rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (calc
      _ ≤ D * ((n : ℝ) * B) := mul_le_mul_of_nonneg_right hX (mul_nonneg (Nat.cast_nonneg _) hB)
      _ = _ := by ring)

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {X : Type*} [Fintype X] (N q : X → ℕ) {τ : ℝ}

local notation "W" => allocatedPhysicalRootBudget B U b S (fun _ => 0)
local notation "hW" => allocatedPhysicalRootBudget_nonneg B U b S (fun _ => 0)

theorem allocatedAmbientVolume_log_bound {D V Q E : ℝ}
    (hV : 0 ≤ V) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Real.exp V)
    (hX : (Fintype.card X : ℝ) ≤ D)
    (hN : ∀ x, 0 < N x) (hq : ∀ x, 0 < q x) (hτ : 0 < τ)
    (hqexp : ∀ x, (q x : ℝ) ≤ Real.exp Q) (hτexp : 1 / τ ≤ Real.exp E) :
    let volume := ∏ x, ∏ i, physicalSpatialOutputScale (Fin dim) (trimmedSpatialRootScale τ N q x)
      (trimmedSpatialSlopeScale W τ N q x) S.value i
    (((integerBox N).card : ℝ) ^ (dim + 1) / volume ≤
      Real.exp (allocatedAmbientNormalizationLog dim D V Q E)) ∧
    ((integerBoxCubeCount N dim : ℝ) / volume ≤
      Real.exp (allocatedAmbientNormalizationLog dim D V Q E)) := by
  intro volume
  have hS : (0 : ℝ) < S.value := Nat.cast_pos.mpr S.positive
  have hscales (x : X) := trimmedSpatial_scales_pos hW hτ N q x (hN x) (hq x)
  have hvolume : 0 < volume := Finset.prod_pos (fun x _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos (Fin dim) (hscales x).1 (hscales x).2 hS i))
  have hscalar (x : X) : 8 * (q x : ℝ) / τ ≤ Real.exp (8 + Q + E) := by
    calc
      _ = (8 * (q x : ℝ)) * (1 / τ) := by ring
      _ ≤ (Real.exp 8 * Real.exp Q) * Real.exp E := mul_le_mul
        (mul_le_mul (by linarith [Real.add_one_le_exp (8 : ℝ)] : (8 : ℝ) ≤ Real.exp 8)
          (hqexp x) (Nat.cast_nonneg _) (Real.exp_pos _).le)
        hτexp (div_nonneg zero_le_one hτ.le) (by positivity)
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]
  have hfirst : (∏ x, (8 * (q x : ℝ) / τ) ^ (dim + 1)) ≤
      Real.exp ((dim + 1 : ℕ) * D * (8 + Q + E)) :=
    finiteProductPower_exponential_bound (fun x => 8 * (q x : ℝ) / τ)
      (by linarith only [hQ, hE]) (fun x => by positivity) hscalar hX (dim + 1)
  have hratio0 : 0 ≤ (1 + W) / (S.value : ℝ) := div_nonneg (by linarith [hW]) hS.le
  have hratio : (1 + W) / (S.value : ℝ) ≤ Real.exp (V + 1) :=
    (allocatedPhysicalRootBudget_zero_ratio B U b S (Real.exp_pos V).le hvars).trans (by
      rw [(allocatedPrimitiveRootRatio_bounds (Real.exp_pos V).le).1, add_comm]
      exact one_add_le_exp_succ hV le_rfl)
  have hinner := pow_le_exp_mul_of_le_exp hratio0 hratio (by linarith only [hV]) dim
    (le_refl (dim : ℝ))
  have houter := pow_le_exp_mul_of_le_exp (pow_nonneg hratio0 dim) hinner
    (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hV])) (Fintype.card X) hX
  have hsecond : (((1 + W) / (S.value : ℝ)) ^ dim) ^ Fintype.card X ≤
      Real.exp ((dim : ℕ) * D * (V + 1)) := by
    apply houter.trans_eq
    congr 1
    ring
  have hphysical : (∏ x, (N x : ℝ)) ^ (dim + 1) / volume ≤
      Real.exp (allocatedAmbientNormalizationLog dim D V Q E) := by
    dsimp only [volume]
    rw [trimmedSpatial_ambient_volume_ratio dim N q hW hτ hS hN hq]
    apply (mul_le_mul hfirst hsecond (pow_nonneg (pow_nonneg hratio0 dim) _) (Real.exp_pos _).le).trans_eq
    rw [← Real.exp_add]
    rfl
  have hbox : ((integerBox N).card : ℝ) ^ (dim + 1) / volume ≤
      Real.exp (allocatedAmbientNormalizationLog dim D V Q E) := by
    simpa only [card_integerBox, Nat.cast_prod] using hphysical
  have hcubes : (integerBoxCubeCount N dim : ℝ) ≤ ((integerBox N).card : ℝ) ^ (dim + 1) := by
    exact_mod_cast integerBoxCubeCount_upper N dim
  exact ⟨hbox, (div_le_div_of_nonneg_right hcubes hvolume.le).trans hbox⟩

theorem allocatedAmbientVolume_pre_bound {D V Q E : ℝ}
    (hV : 0 ≤ V) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ V)
    (hX : (Fintype.card X : ℝ) ≤ D)
    (hN : ∀ x, 0 < N x) (hq : ∀ x, 0 < q x) (hτ : 0 < τ)
    (hqexp : ∀ x, (q x : ℝ) ≤ Real.exp Q) (hτexp : 1 / τ ≤ Real.exp E) :
    let volume := ∏ x, ∏ i, physicalSpatialOutputScale (Fin dim) (trimmedSpatialRootScale τ N q x)
      (trimmedSpatialSlopeScale W τ N q x) S.value i
    (((integerBox N).card : ℝ) ^ (dim + 1) / volume ≤
      Real.exp (allocatedAmbientNormalizationLog dim D V Q E)) ∧
    ((integerBoxCubeCount N dim : ℝ) / volume ≤
      Real.exp (allocatedAmbientNormalizationLog dim D V Q E))  := by
  have hvarsExp : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Real.exp V :=
    hvars.trans (by linarith [Real.add_one_le_exp V])
  exact allocatedAmbientVolume_log_bound B U b S N q hV hQ hE hvarsExp hX hN hq hτ hqexp hτexp

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open BooleanCubeKernel
open scoped BigOperators Classical

theorem physicalAmbientVolume_log_bound {X : Type*} [Fintype X] [DecidableEq X]
    (dim : ℕ) (N q : X → ℕ) {W τ L D V Q E : ℝ}
    (hW : 0 ≤ W) (hL : 1 ≤ L)
    (hV : 0 ≤ V) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (hWscale : W ≤ Real.exp V * L)
    (hX : (Fintype.card X : ℝ) ≤ D)
    (hN : ∀ x, 0 < N x) (hq : ∀ x, 0 < q x) (hτ : 0 < τ)
    (hqexp : ∀ x, (q x : ℝ) ≤ Real.exp Q) (hτexp : 1 / τ ≤ Real.exp E) :
    let volume := ∏ x, ∏ i, physicalSpatialOutputScale (Fin dim) (trimmedSpatialRootScale τ N q x)
      (trimmedSpatialSlopeScale W τ N q x) L i
    (((integerBox N).card : ℝ) ^ (dim + 1) / volume ≤
      Real.exp (allocatedAmbientNormalizationLog dim D V Q E)) ∧
    ((integerBoxCubeCount N dim : ℝ) / volume ≤
      Real.exp (allocatedAmbientNormalizationLog dim D V Q E)) := by
  intro volume
  have hS : (0 : ℝ) < L := zero_lt_one.trans_le hL
  have hscales (x : X) := trimmedSpatial_scales_pos hW hτ N q x (hN x) (hq x)
  have hvolume : 0 < volume := Finset.prod_pos (fun x _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos (Fin dim) (hscales x).1 (hscales x).2 hS i))
  have hscalar (x : X) : 8 * (q x : ℝ) / τ ≤ Real.exp (8 + Q + E) := by
    calc
      _ = (8 * (q x : ℝ)) * (1 / τ) := by ring
      _ ≤ (Real.exp 8 * Real.exp Q) * Real.exp E := mul_le_mul
        (mul_le_mul (by linarith [Real.add_one_le_exp (8 : ℝ)] : (8 : ℝ) ≤ Real.exp 8)
          (hqexp x) (Nat.cast_nonneg _) (Real.exp_pos _).le)
        hτexp (div_nonneg zero_le_one hτ.le) (by positivity)
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]
  have hfirst : (∏ x, (8 * (q x : ℝ) / τ) ^ (dim + 1)) ≤
      Real.exp ((dim + 1 : ℕ) * D * (8 + Q + E)) :=
    finiteProductPower_exponential_bound (fun x => 8 * (q x : ℝ) / τ)
      (by linarith only [hQ, hE]) (fun x => by positivity) hscalar hX (dim + 1)
  have hratio0 : 0 ≤ (1 + W) / (L : ℝ) := div_nonneg (by linarith [hW]) hS.le
  have hratio : (1 + W) / (L : ℝ) ≤ Real.exp (V + 1) :=
    calc
      _ ≤ 1 + Real.exp V := (div_le_iff₀ hS).mpr (by nlinarith only [hL, hWscale])
      _ ≤ _ := one_add_le_exp_succ hV le_rfl
  have hinner := pow_le_exp_mul_of_le_exp hratio0 hratio (by linarith only [hV]) dim
    (le_refl (dim : ℝ))
  have houter := pow_le_exp_mul_of_le_exp (pow_nonneg hratio0 dim) hinner
    (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hV])) (Fintype.card X) hX
  have hsecond : (((1 + W) / (L : ℝ)) ^ dim) ^ Fintype.card X ≤
      Real.exp ((dim : ℕ) * D * (V + 1)) := by
    apply houter.trans_eq
    congr 1
    ring
  have hphysical : (∏ x, (N x : ℝ)) ^ (dim + 1) / volume ≤
      Real.exp (allocatedAmbientNormalizationLog dim D V Q E) := by
    dsimp only [volume]
    rw [trimmedSpatial_ambient_volume_ratio dim N q hW hτ hS hN hq]
    apply (mul_le_mul hfirst hsecond (pow_nonneg (pow_nonneg hratio0 dim) _) (Real.exp_pos _).le).trans_eq
    rw [← Real.exp_add]
    rfl
  have hbox : ((integerBox N).card : ℝ) ^ (dim + 1) / volume ≤
      Real.exp (allocatedAmbientNormalizationLog dim D V Q E) := by
    simpa only [card_integerBox, Nat.cast_prod] using hphysical
  have hcubes : (integerBoxCubeCount N dim : ℝ) ≤ ((integerBox N).card : ℝ) ^ (dim + 1) := by
    exact_mod_cast integerBoxCubeCount_upper N dim
  exact ⟨hbox, (div_le_div_of_nonneg_right hcubes hvolume.le).trans hbox⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem exists_canonicalSlicedNative_input_budget (m dim Amass Aanalytic : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {P D p v F Prho Pk target Banalytic pGeometry Ecoarse gain : ℝ} {nX : ℕ},
      0 ≤ P → D ∈ Set.Icc 0 P → p ∈ Set.Icc 0 P → v ∈ Set.Icc 0 P →
      F ∈ Set.Icc 0 P → Prho ∈ Set.Icc 0 P → Pk ∈ Set.Icc 0 P →
      target ∈ Set.Icc 0 P → Banalytic ∈ Set.Icc 0 P →
      pGeometry ∈ Set.Icc 0 P → Ecoarse ∈ Set.Icc 0 P →
      gain ∈ Set.Icc 0 P → (nX : ℝ) ≤ P →
      let Emodel := (D + p + v + F + Prho + Pk + target + Amass) ^ Amass
      let analytic := (D + p + v + F + Prho + Pk + target + Banalytic + Aanalytic) ^ Aanalytic
      let Espatial := coarseSpatialPartitionLog (allocatedEarlyCoarseInput m dim (pGeometry + Ecoarse))
      let volumeLog := allocatedAmbientNormalizationLog dim (nX : ℝ) pGeometry pGeometry pGeometry
      let Pvolume := (nX : ℝ) + volumeLog
      let budget := (P + C) ^ C
      P ≤ budget ∧ Emodel ∈ Set.Icc 0 budget ∧ analytic ∈ Set.Icc 0 budget ∧
        Espatial ∈ Set.Icc 0 budget ∧ Pvolume ∈ Set.Icc 0 budget ∧
        volumeLog ≤ Pvolume ∧ (nX : ℝ) ≤ gain + 8 + Emodel + Espatial + Pvolume := by
  obtain ⟨Aspatial, _, hspatial⟩ := exists_allocatedEarlyCoarseLog_bound m dim
  let X : Polynomial ℕ := Polynomial.X
  let massPoly := (7 * X + Polynomial.C Amass) ^ Amass
  let analyticPoly := (8 * X + Polynomial.C Aanalytic) ^ Aanalytic
  let spatialPoly := (2 * X + Polynomial.C Aspatial) ^ Aspatial
  let volumePoly := X + allocatedAmbientNormalizationLog dim X X X X
  obtain ⟨C, hC, hbound⟩ :=
    exists_natPolynomial_eval_budget (X + massPoly + analyticPoly + spatialPoly + volumePoly)
  refine ⟨C, hC, ?_⟩
  intro P D p v F Prho Pk target Banalytic pGeometry Ecoarse gain nX hP hD hp hv hF hPrho hPk
    htarget hBanalytic hGeometry hEcoarse hgain hnX Emodel analytic Espatial volumeLog Pvolume budget
  let massBound := (7 * P + Amass) ^ Amass
  let analyticBound := (8 * P + Aanalytic) ^ Aanalytic
  let spatialBound := (2 * P + Aspatial) ^ Aspatial
  let volumeBound := P + allocatedAmbientNormalizationLog dim P P P P
  have hsum : P + massBound + analyticBound + spatialBound + volumeBound ≤ budget := by
    simpa [X, massPoly, analyticPoly, spatialPoly, volumePoly, massBound, analyticBound,
      spatialBound, volumeBound, allocatedAmbientNormalizationLog, Polynomial.eval₂_pow] using hbound P hP
  have hD0 : 0 ≤ D := hD.1
  have hp0 : 0 ≤ p := hp.1
  have hv0 : 0 ≤ v := hv.1
  have hF0 : 0 ≤ F := hF.1
  have hPrho0 : 0 ≤ Prho := hPrho.1
  have hPk0 : 0 ≤ Pk := hPk.1
  have htarget0 : 0 ≤ target := htarget.1
  have hBanalytic0 : 0 ≤ Banalytic := hBanalytic.1
  have hGeometry0 : 0 ≤ pGeometry := hGeometry.1
  have hEcoarse0 : 0 ≤ Ecoarse := hEcoarse.1
  have hmass0 : 0 ≤ Emodel := by dsimp [Emodel]; positivity
  have hanalytic0 : 0 ≤ analytic := by dsimp [analytic]; positivity
  have hspatial0 : 0 ≤ Espatial :=
    (coarseSpatialLogs_nonneg (allocatedEarlyCoarseInput_bounds m dim
      (add_nonneg hGeometry.1 hEcoarse.1)).1).2
  have hvolume0 : 0 ≤ volumeLog := by
    dsimp [volumeLog, allocatedAmbientNormalizationLog]
    positivity
  have hPvolume0 : 0 ≤ Pvolume := add_nonneg (Nat.cast_nonneg _) hvolume0
  have hm : Emodel ≤ massBound := by
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hD.2, hp.2, hv.2, hF.2, hPrho.2, hPk.2, htarget.2]
  have ha : analytic ≤ analyticBound := by
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hD.2, hp.2, hv.2, hF.2, hPrho.2, hPk.2, htarget.2, hBanalytic.2]
  have hs : Espatial ≤ spatialBound := by
    apply (hspatial (add_nonneg hGeometry.1 hEcoarse.1)).2.trans
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hGeometry.2, hEcoarse.2]
  have hvb : Pvolume ≤ volumeBound := by
    dsimp only [Pvolume, volumeLog, volumeBound, allocatedAmbientNormalizationLog]
    gcongr <;> first | assumption | exact hGeometry.2
  have hm0 : 0 ≤ massBound := by dsimp [massBound]; positivity
  have ha0 : 0 ≤ analyticBound := by dsimp [analyticBound]; positivity
  have hs0 : 0 ≤ spatialBound := by dsimp [spatialBound]; positivity
  have hv0 : 0 ≤ volumeBound := by
    dsimp [volumeBound, allocatedAmbientNormalizationLog]
    positivity
  refine ⟨?_, ⟨hmass0, ?_⟩, ⟨hanalytic0, ?_⟩, ⟨hspatial0, ?_⟩,
    ⟨hPvolume0, ?_⟩, ?_, ?_⟩
  · linarith only [hsum, hm0, ha0, hs0, hv0]
  · linarith only [hsum, hm, hP, ha0, hs0, hv0]
  · linarith only [hsum, ha, hP, hm0, hs0, hv0]
  · linarith only [hsum, hs, hP, hm0, ha0, hv0]
  · linarith only [hsum, hvb, hP, hm0, ha0, hs0]
  · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  · dsimp only [Pvolume]
    linarith only [hgain.1, hmass0, hspatial0, hvolume0]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators
universe uI uQ

private def generalNativePrimitiveEnvelope {α : Type*} [Semiring α]
    (m dim Cgrid Cpref : ℕ) (P : α) : α :=
  let q : α := (m + 1 : ℕ) * P + P * P
  let t : α := dim + q + (P + 1) + 1
  let g : α := Cgrid + (dim + 1 : ℕ) * q + (P + 1) + 4
  9 * P + (slicedGridGeometryLog P P P t + g) + (P + Cpref) ^ Cpref

private theorem generalNative_grid_mono
    {D v w t D' v' w' t' : ℝ} (hD : 0 ≤ D) (hv : 0 ≤ v) (hw : 0 ≤ w) (ht : 0 ≤ t)
    (hDD : D ≤ D') (hvv : v ≤ v') (hww : w ≤ w') (htt : t ≤ t') :
    slicedGridGeometryLog D v w t ≤ slicedGridGeometryLog D' v' w' t' := by
  have hD' := hD.trans hDD
  unfold slicedGridGeometryLog
  gcongr

theorem exists_preparedModularGeneralNative_budget
    (m dim Cgrid Amass Aanalytic Anorm : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {I : Fin m → Type uI} [∀ j, Fintype (I j)]
      {n : Fin m → ℕ} {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
      {nX : ℕ} {P Dg vg wg pDetect Pnum Pk Qstride Prho target Banalytic Pphysical Ecoarse pGain : ℝ},
      0 ≤ P → Dg ∈ Set.Icc 0 P → vg ∈ Set.Icc 0 P → wg ∈ Set.Icc 0 P →
      pDetect ∈ Set.Icc 0 P → Pnum ∈ Set.Icc 0 P → Pk ∈ Set.Icc 0 P →
      Qstride ∈ Set.Icc 0 P → Prho ∈ Set.Icc 0 P → target ∈ Set.Icc 0 P →
      Banalytic ∈ Set.Icc 0 P → Pphysical ∈ Set.Icc 0 P → Ecoarse ∈ Set.Icc 0 P →
      pGain ∈ Set.Icc 0 P → (nX : ℝ) ≤ P →
      (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ P →
      (∀ j, (Fintype.card (Q j) : ℝ) ≤ P) →
      let qlog := ((m + 1 : ℕ) : ℝ) * Pk + nX * Qstride
      let tg := (dim : ℝ) + qlog + (pDetect + 1) + 1
      let pg := (Cgrid : ℝ) + ((dim + 1 : ℕ) : ℝ) * qlog + (pDetect + 1) + 4
      let gridlog := slicedGridGeometryLog Dg vg wg tg + pg
      let Fmodel := (m * (2 : ℝ) ^ Fintype.card (Fin dim)) * (Pnum + 8) * (1 + 4 * Pnum) +
        Fintype.card (LayerSamplerAxis I n) * ((m * 2 ^ (m + 1) : ℕ) * Pk) +
        ∑ j : Fin m, (Fintype.card (Q j) : ℝ) *
          (Fintype.card (boundedBooleanJetRows (Fin dim) (j.val + 1) : Type) * ((m + 1 : ℕ) * Pk))
      let primitive := Dg + gridlog + vg + Fmodel + Prho + Pk + target + Banalytic +
        Pphysical + Ecoarse + pGain
      let Pnative := P + primitive
      let Cnative := Classical.choose (exists_canonicalSlicedNative_input_budget m dim Amass Aanalytic)
      let Bbudget := (Pnative + Cnative) ^ Cnative
      let normalizedCost := (Bbudget + Anorm) ^ Anorm
      let Emodel := (Dg + gridlog + vg + Fmodel + Prho + Pk + target + Amass) ^ Amass
      let analytic := (Dg + gridlog + vg + Fmodel + Prho + Pk + target + Banalytic + Aanalytic) ^ Aanalytic
      let Espatial := coarseSpatialPartitionLog (allocatedEarlyCoarseInput m dim (Pphysical + Ecoarse))
      let volumeLog := allocatedAmbientNormalizationLog dim (nX : ℝ) Pphysical Pphysical Pphysical
      let Pvolume := (nX : ℝ) + volumeLog
      let budget := (P + C) ^ C
      P ≤ Pnative ∧ primitive ∈ Set.Icc 0 budget ∧ Pnative ∈ Set.Icc 0 budget ∧
      Bbudget ∈ Set.Icc 0 budget ∧ normalizedCost ∈ Set.Icc 0 budget ∧
      Emodel ∈ Set.Icc 0 budget ∧ analytic ∈ Set.Icc 0 budget ∧
      Espatial ∈ Set.Icc 0 budget ∧ Pvolume ∈ Set.Icc 0 budget ∧
      volumeLog ≤ Pvolume ∧ (nX : ℝ) ≤ pGain + 8 + Emodel + Espatial + Pvolume := by
  let Cpref := Classical.choose (exists_canonicalSlicedModelPrefactor_budget.{uI,uQ} m dim)
  let Cnative := Classical.choose (exists_canonicalSlicedNative_input_budget m dim Amass Aanalytic)
  let X : Polynomial ℕ := Polynomial.X
  let primPoly := generalNativePrimitiveEnvelope m dim Cgrid Cpref X
  let nativePoly := X + primPoly
  let costPoly := (nativePoly + Polynomial.C Cnative) ^ Cnative
  let normPoly := (costPoly + Polynomial.C Anorm) ^ Anorm
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget (nativePoly + costPoly + normPoly)
  refine ⟨C, hC, ?_⟩
  intro I _ n Q _ nX P Dg vg wg pDetect Pnum Pk Qstride Prho target Banalytic Pphysical Ecoarse pGain
    hP hD hv hw hpDetect hPnum hPk hQstride hPrho htarget hBanalytic hPphysical hEcoarse hpGain
    hnX haxes hQ qlog tg pg gridlog Fmodel primitive Pnative Cnative' Bbudget normalizedCost
    Emodel analytic Espatial volumeLog Pvolume budget
  have hD0 := hD.1
  have hv0 := hv.1
  have hw0 := hw.1
  have hpDetect0 := hpDetect.1
  have hPk0 := hPk.1
  have hQstride0 := hQstride.1
  have hPrho0 := hPrho.1
  have htarget0 := htarget.1
  have hBanalytic0 := hBanalytic.1
  have hPphysical0 := hPphysical.1
  have hEcoarse0 := hEcoarse.1
  have hpGain0 := hpGain.1
  let qb := ((m + 1 : ℕ) : ℝ) * P + P * P
  let tb := (dim : ℝ) + qb + (P + 1) + 1
  let gb := (Cgrid : ℝ) + ((dim + 1 : ℕ) : ℝ) * qb + (P + 1) + 4
  let gridBound := slicedGridGeometryLog P P P tb + gb
  let primBound := generalNativePrimitiveEnvelope m dim Cgrid Cpref P
  let nativeBound := P + primBound
  let costBound := (nativeBound + Cnative) ^ Cnative
  let normBound := (costBound + Anorm) ^ Anorm
  have hq0 : 0 ≤ qlog := by dsimp only [qlog]; positivity
  have hq : qlog ≤ qb := add_le_add
    (mul_le_mul_of_nonneg_left hPk.2 (Nat.cast_nonneg _))
    (mul_le_mul hnX hQstride.2 hQstride0 hP)
  have ht0 : 0 ≤ tg := by dsimp only [tg]; positivity
  have ht : tg ≤ tb := by dsimp only [tg, tb]; linarith only [hq, hpDetect.2]
  have hpg0 : 0 ≤ pg := by dsimp only [pg]; positivity
  have hpg : pg ≤ gb := by
    dsimp only [pg, gb]
    exact add_le_add (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _))) (add_le_add hpDetect.2 le_rfl)) le_rfl
  have hgrid0 : 0 ≤ gridlog := by dsimp only [gridlog, slicedGridGeometryLog]; positivity
  have hgrid : gridlog ≤ gridBound := add_le_add
    (generalNative_grid_mono hD0 hv0 hw0 ht0 hD.2 hv.2 hw.2 ht) hpg
  have hf : Fmodel ∈ Set.Icc 0 ((P + Cpref) ^ Cpref) :=
    (Classical.choose_spec (exists_canonicalSlicedModelPrefactor_budget.{uI,uQ} m dim)).2
      hP hPnum hPk haxes hQ
  have hf0 := hf.1
  have hprim0 : 0 ≤ primitive := by dsimp only [primitive]; positivity
  have hprim : primitive ≤ primBound := by
    change primitive ≤ 9 * P + gridBound + (P + Cpref) ^ Cpref
    dsimp only [primitive]
    linarith only [hD.2, hgrid, hv.2, hf.2, hPrho.2, hPk.2, htarget.2,
      hBanalytic.2, hPphysical.2, hEcoarse.2, hpGain.2]
  have hPN0 : 0 ≤ Pnative := add_nonneg hP hprim0
  have hPnative : P ≤ Pnative := le_add_of_nonneg_right hprim0
  have hPN : Pnative ≤ nativeBound := add_le_add le_rfl hprim
  have hNbound0 : 0 ≤ nativeBound := hPN0.trans hPN
  have hcost0 : 0 ≤ costBound := by dsimp only [costBound]; positivity
  have hnorm0 : 0 ≤ normBound := by dsimp only [normBound]; positivity
  have htotal : nativeBound + costBound + normBound ≤ budget := by
    simpa [nativePoly, primPoly, costPoly, normPoly, X, nativeBound, primBound, costBound,
      normBound, generalNativePrimitiveEnvelope, slicedGridGeometryLog, Polynomial.eval₂_pow]
      using hbound P hP
  have hcost : Bbudget ≤ costBound := by
    apply pow_le_pow_left₀ (by positivity)
    exact add_le_add hPN le_rfl
  have hnorm : normalizedCost ≤ normBound := by
    apply pow_le_pow_left₀ (by dsimp only [Bbudget]; positivity)
    exact add_le_add hcost le_rfl
  have hbudgetB : Bbudget ≤ budget := by linarith only [htotal, hcost, hNbound0, hnorm0]
  have hBD : Dg ∈ Set.Icc 0 Pnative := ⟨hD0, hD.2.trans hPnative⟩
  have hBgrid : gridlog ∈ Set.Icc 0 Pnative := by
    refine ⟨hgrid0, ?_⟩
    dsimp only [Pnative, primitive]
    linarith only [hP, hD0, hv0, hf0, hPrho0, hPk0, htarget0,
      hBanalytic0, hPphysical0, hEcoarse0, hpGain0]
  have hBF : Fmodel ∈ Set.Icc 0 Pnative := by
    refine ⟨hf0, ?_⟩
    dsimp only [Pnative, primitive]
    linarith only [hP, hD0, hv0, hgrid0, hPrho0, hPk0, htarget0,
      hBanalytic0, hPphysical0, hEcoarse0, hpGain0]
  have lift (x : ℝ) (hx : x ∈ Set.Icc 0 P) : x ∈ Set.Icc 0 Pnative :=
    ⟨hx.1, hx.2.trans hPnative⟩
  obtain ⟨_, hmass, hanalytic, hspatial, hvolume, hvlog, hdimension⟩ :=
    (Classical.choose_spec (exists_canonicalSlicedNative_input_budget m dim Amass Aanalytic)).2
      hPN0 hBD hBgrid (lift vg hv) hBF (lift Prho hPrho) (lift Pk hPk)
      (lift target htarget) (lift Banalytic hBanalytic) (lift Pphysical hPphysical)
      (lift Ecoarse hEcoarse) (lift pGain hpGain) (hnX.trans hPnative)
  have liftBudget (x : ℝ) (hx : x ∈ Set.Icc 0 Bbudget) : x ∈ Set.Icc 0 budget :=
    ⟨hx.1, hx.2.trans hbudgetB⟩
  refine ⟨hPnative, ⟨hprim0, ?_⟩, ⟨hPN0, ?_⟩,
    ⟨by dsimp only [Bbudget]; positivity, hbudgetB⟩,
    ⟨by dsimp only [normalizedCost, Bbudget]; positivity, ?_⟩,
    liftBudget _ hmass, liftBudget _ hanalytic, liftBudget _ hspatial,
    liftBudget _ hvolume, hvlog, hdimension⟩
  · linarith only [htotal, hPN, hP, hcost0, hnorm0]
  · linarith only [htotal, hPN, hcost0, hnorm0]
  · linarith only [htotal, hnorm, hNbound0, hcost0]

theorem exists_preparedModularGeneralNative_all_stages_budget (m : ℕ)
    (Cgrid Amass Aanalytic Anorm : Fin (m + 1) → ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ P : ℝ, 0 ≤ P → ∀ s : Fin (m + 1),
      let Cs := Classical.choose (exists_preparedModularGeneralNative_budget.{uI,uQ}
        m (s.val + 1) (Cgrid s) (Amass s) (Aanalytic s) (Anorm s))
      (P + Cs) ^ Cs ≤ (P + C) ^ C := by
  let Cs (s : Fin (m + 1)) := Classical.choose
    (exists_preparedModularGeneralNative_budget.{uI,uQ}
      m (s.val + 1) (Cgrid s) (Amass s) (Aanalytic s) (Anorm s))
  let poly : Polynomial ℕ := ∑ s : Fin (m + 1),
    (Polynomial.X + Polynomial.C (Cs s)) ^ Cs s
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨C, hC, ?_⟩
  intro P hP s
  have hsum : (P + Cs s) ^ Cs s ≤ ∑ t : Fin (m + 1), (P + Cs t) ^ Cs t :=
    Finset.single_le_sum (f := fun t : Fin (m + 1) => (P + (Cs t : ℝ)) ^ Cs t)
      (fun t _ => pow_nonneg (by positivity) _) (Finset.mem_univ s)
  apply hsum.trans
  simpa [poly, Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow] using hbound P hP

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedSlicedIdealCutoff
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (rowSets : Fin m → Finset (Finset (Fin 1)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r)

local notation "rowTypes" => (fun j : Fin m => {t : Finset (Fin 1) // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset (Fin 1)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))

variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (T : Fin m → ℝ) (hT : ∀ j, 0 ≤ T j)
variable (hsource : ∀ j, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
  ((2 : ℝ) ^ Fintype.card (Fin 1) * ((Fintype.card (Fin 1) : ℝ) + 1) ^ (j.val + 1)) ≤ T j)
variable (hradius : ∀ j, (rowSets j).card * T j ≤ (r : ℝ))
variable (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)

variable [∀ a, DecidableEq (B a)]

include hT hsource hradius hC hchart hbudget in

theorem allocatedSlicedRowIdeal_cutoff_fixes
    (hσ1 : ∀ j, σ j ≤ 1) (h4 : ∀ j, 4 ≤ T j)
    (hrows : ∀ j t, t ∈ rowSets j)
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (x : G → IntegerScalarCubeBox (Fin 1) S.value)
    (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin 1) (allocatedPrincipalSides B U b S))
    (q : ℕ) (y : EuclideanJetLayers U rowTypes) :
    allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr y *
      (allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y₀ q
        (allocatedSlicedRowIdeal B U b S rowSets hR hrows hB lower width) y : ℂ) =
      (allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y₀ q
        (allocatedSlicedRowIdeal B U b S rowSets hR hrows hB lower width) y : ℂ) := by
  apply allocatedProductSiteCutoff_fixes_source B U b S rowSets o hb bW d r hr hR hσ T hT hsource hradius C hC hchart hbudget hσ1 x y₀ q
  intro v hv a₀ t
  exact (allocatedSlicedRowIdeal_coordinate_support B U b S rowSets hR hrows hB lower width
    hwidth ha hδ hprincipal hw hl v hv a₀ t).trans (mul_le_mul_of_nonneg_right (h4 _) (hR _).le)

include hT hsource hradius hC hchart hbudget in

theorem allocatedSlicedRowIdeal_cutoff_fixes_mean
    (hσ1 : ∀ j, σ j ≤ 1) (h4 : ∀ j, 4 ≤ T j)
    (hrows : ∀ j t, t ∈ rowSets j)
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (x : G → IntegerScalarCubeBox (Fin 1) S.value)
    {Ω : Type*} [Fintype Ω] (weights : FiniteProbabilityWeights Ω)
    (tuples : Ω → PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin 1) (allocatedPrincipalSides B U b S))
    (q : ℕ) (y : EuclideanJetLayers U rowTypes) :
    allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr y *
      ((weights).mean (fun u => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d (tuples u) q
        (allocatedSlicedRowIdeal B U b S rowSets hR hrows hB lower width) y) : ℂ) =
      ((weights).mean (fun u => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d (tuples u) q
        (allocatedSlicedRowIdeal B U b S rowSets hR hrows hB lower width) y) : ℂ) := by
  simp only [← weights.complexMean_ofReal]
  rw [← weights.complexMean_mul_left]
  apply congrArg weights.complexMean
  funext u
  exact allocatedSlicedRowIdeal_cutoff_fixes B U b S rowSets o hb bW d r hr hR hσ T hT hsource hradius C hC hchart hbudget
    hσ1 h4 hrows hB lower width hwidth ha hδ hprincipal hw hl x (tuples u) q y

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedAffineWholeProfileComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
variable {M : ℕ} (hM : 0 < M)
variable (hi : ∀ j : Fin m,
  fixedKernelInverseBound S.positive x (j.val + 1) (rows j) (s j) (hA j) (1 / (M : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMP : (M : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "bound" => NNReal.mk (Real.exp (allocatedDensityLog (G := G) B α O P))
  (le_of_lt (Real.exp_pos _))
local notation "cap" => bound ^ Fintype.card (LayerSamplerAxis I n)
local notation "lip" => (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound * cap

local notation "input" => PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n)
  (α := α) (fun a => ¬grid a)
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))
local notation "proxyRadius" => Real.exp (allocatedJetSupportLog (G := G) B α O P)

include hR hσ hM hi hP hMP hRP hRi hσi hcount in
theorem allocatedAffineIdeal_finite_reference_l1 (hσ1 : ∀ j, σ j ≤ 1)
    {Ω : Type*} [Fintype Ω] (weights : FiniteProbabilityWeights Ω) (F : Ω → (input → ℝ))
    (hF : ∀ v, weights.weight v ≠ 0 → ‖F v‖ ≤ 1)
    (ρ : ℝ≥0) (hρ : 0 < ρ) (hρone : ρ ≤ 1)
    (center width : input → ℝ) (hw : ∀ i, |center i| + |width i| ≤ 1)
    (modulus : ℕ)
    (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    {mesh Cmask : ℝ} (hmesh0 : 0 ≤ mesh) (hmesh1 : mesh ≤ 1)
    (hscaleMesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh)
    (hCmask : 1 ≤ Cmask)
    (hmask : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ≤ Cmask) {E : ℝ} :
    let ideal := diagonalImageDensity (fun o : output => R o.1.val.1)
      (activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
        (layerSamplerDegree I n) grid (fun a => rows a.val.1) ρ center width)
    let discrete := fun z => weights.mean (fun v => allocatedNormalizedLongJetDensity B U basis S x u rows s hA (F v) z)
    let radius := max (Real.exp P * (partitionedIdealRadius α m + 1)) proxyRadius
    let Ki : ℝ≥0 := ‖(∏ o : output, |R o.1.val.1|)⁻¹‖₊ *
      (affineProductProfileLip output ρ * ⟨Real.exp P, Real.exp_nonneg _⟩)
    let select := allocatedLongIntegerSelect B U basis S (O := O)
    (∫ z, |ideal z - discrete z|) ≤ E →
    (∫ z, |allocatedLongProfileDensity B U basis S x rows modulus residue ideal z -
        allocatedLongProfileDensity B U basis S x rows modulus residue discrete z|
      ∂allocatedLongJetReference B U basis S O) ≤
      Cmask ^ Fintype.card (LayerSamplerAxis I n) *
        (E + (2 * radius) ^ Fintype.card (UnselectedColumn select) *
          ((2 * radius + 2) ^ Fintype.card {o : output // allocatedLongIntegerCoordinate B U basis S (O := O) o} *
            ((Ki : ℝ) + lip) * mesh)) := by
  intro ideal discrete radius Ki select he
  have hreg := allocatedFiniteLongJetDensity_regularity B U basis hR hσ S x rows s hA
    hM hi hP hMP hRP hRi hσi hcount u hσ1 weights F hF
  have hRI (o : output) : |(R o.1.val.1)⁻¹| ≤ Real.exp P := by
    rw [abs_of_pos (inv_pos.mpr (hR o.1.val.1))]
    exact hRi _
  have hIb := activeScaledSlicedIdeal_bounds (G := G) (B := B) (G × Option α)
    (layerSamplerDegree I n) grid (fun a => rows a.val.1) (fun o : output => R o.1.val.1)
    (C := ⟨Real.exp P, Real.exp_nonneg _⟩) hRI ρ hρ center width
  have hispec := activeAveragedSlicedProfileIdeal_spec (G := G) (B := B) (G × Option α)
    (layerSamplerDegree I n) grid (fun a => rows a.val.1) ρ hρ center width
  have hIi : Integrable ideal := diagonalImageDensity_integrable _
    (fun o : output => (hR o.1.val.1).ne') hispec.2.2.1
  have hIs (z : output → ℝ) (hz : radius < ‖z‖) : ideal z = 0 :=
    activeScaledSlicedIdeal_zero_outside (G := G) (B := B) (G × Option α)
      (layerSamplerDegree I n) grid (fun a => rows a.val.1) (fun o : output => R o.1.val.1)
      (fun o => (hR o.1.val.1).ne') (Real.exp_nonneg P)
      (fun o => by simpa only [abs_of_pos (hR o.1.val.1)] using hRP o.1.val.1)
      (fun a => Nat.succ_le_of_lt a.1.isLt) ρ hρ hρone center width hw z
      ((le_max_left _ _).trans_lt hz)
  have hDs (z : output → ℝ) (hz : radius < ‖z‖) : discrete z = 0 :=
    hreg.2.2.1 z ((le_max_right _ _).trans_lt hz)
  exact allocatedLongReference_l1_comparison B U basis S x rows modulus residue
    ideal discrete ⟨radius, (Real.exp_nonneg _).trans (le_max_right _ _)⟩ hIb.2 hreg.2.1 hIs hDs
    (by positivity) (NNReal.coe_nonneg cap) hIb.1 hreg.1
    (hIi.sub hreg.2.2.2) he hmesh0 hmesh1 hscaleMesh hCmask hmask

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped BigOperators NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable (α : Type*) [Fintype α] [DecidableEq α] (O : Fin m → Type*) [∀ j, Fintype (O j)]

noncomputable def allocatedAffineSourceReferenceError (ρ : ℝ≥0) (P η : ℝ)
    (M H : PrincipalTupleIndex
      (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val)
      (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) → ℕ)
    (ε mesh Cmask : ℝ) : ℝ :=
      let bound : ℝ≥0 := ⟨Real.exp (allocatedDensityLog (G := G) B α O P), Real.exp_nonneg _⟩
      let cap := bound ^ Fintype.card (LayerSamplerAxis I n)
      let lip := (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound * cap
      let sourceError := η +
        ((2 * (cap : ℝ) * scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α) +
          (lip : ℝ) * 2) * ∑ j, (M j : ℝ) / H j + (lip : ℝ) * ε) *
          (2 * Real.exp (allocatedJetSupportLog (G := G) B α O P)) ^ Fintype.card (Σ a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a}, O a.val.1)
      let radius := max (Real.exp P * (partitionedIdealRadius α m + 1)) (Real.exp (allocatedJetSupportLog (G := G) B α O P))
      let Ki : ℝ≥0 := ‖(∏ o : (Σ a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a}, O a.val.1), |R o.1.val.1|)⁻¹‖₊ *
        (affineProductProfileLip (Σ a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a}, O a.val.1) ρ * ⟨Real.exp P, Real.exp_nonneg _⟩)
      let select := allocatedLongIntegerSelect B U basis S (O := O)
      Cmask ^ Fintype.card (LayerSamplerAxis I n) *
          (sourceError + (2 * radius) ^ Fintype.card (UnselectedColumn select) *
            ((2 * radius + 2) ^ Fintype.card {o : (Σ a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a}, O a.val.1) // allocatedLongIntegerCoordinate B U basis S (O := O) o} *
              ((Ki : ℝ) + lip) * mesh))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped BigOperators NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable (α : Type*) [Fintype α] [DecidableEq α] (O : Fin m → Type*) [∀ j, Fintype (O j)]

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "Outputs" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))
local notation "select" => allocatedLongIntegerSelect B U basis S (O := O)

theorem allocatedAffineSourceReferenceError_small
    (ρ : ℝ≥0) (P : ℝ)
    (M H : PrincipalTupleIndex
      (fun a : {a // ¬grid a} => B a.val)
      (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val) → ℕ)
    {D L target η ε mesh Cmask : ℝ}
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hP : P ≤ L)
    (hdensity : allocatedDensityLog (G := G) B α O P ≤ L)
    (hsupport : allocatedJetSupportLog (G := G) B α O P ≤ L)
    (hideal : partitionedIdealRadius α m + 1 ≤ Real.exp L)
    (hKi : ‖(∏ o : Outputs, |R o.1.val.1|)⁻¹‖ *
      ((affineProductProfileLip Outputs ρ : ℝ) * Real.exp P) ≤ Real.exp L)
    (hCmask0 : 0 ≤ Cmask) (hCmask : Cmask ≤ Real.exp L)
    (hb0 : 0 ≤ scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α))
    (hb : scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α) ≤ Real.exp L)
    (ha : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ D)
    (ho : (Fintype.card Outputs : ℝ) ≤ D)
    (hu : (Fintype.card (UnselectedColumn select) : ℝ) ≤ D)
    (hi : (Fintype.card {o : Outputs // allocatedLongIntegerCoordinate B U basis S (O := O) o} : ℝ) ≤ D)
    (hη0 : 0 ≤ η) (hε0 : 0 ≤ ε) (hmesh0 : 0 ≤ mesh)
    (hη : η ≤ Real.exp (-(target + affineReferenceCoefficientLog D L + 4)))
    (hratio : (∑ j, (M j : ℝ) / H j) ≤ Real.exp (-(target + affineReferenceCoefficientLog D L + 4)))
    (hε : ε ≤ Real.exp (-(target + affineReferenceCoefficientLog D L + 4)))
    (hmesh : mesh ≤ Real.exp (-(target + affineReferenceCoefficientLog D L + 4))) :
    allocatedAffineSourceReferenceError B U basis S α O ρ P η M H ε mesh Cmask ≤ Real.exp (-target) := by
  let cap := Real.exp (allocatedDensityLog (G := G) B α O P) ^ Fintype.card (LayerSamplerAxis I n)
  let lip := (Fintype.card (LayerSamplerAxis I n) : ℝ) * Real.exp (allocatedDensityLog (G := G) B α O P) * cap
  let radius := max (Real.exp P * (partitionedIdealRadius α m + 1)) (Real.exp (allocatedJetSupportLog (G := G) B α O P))
  let Ki := ‖(∏ o : Outputs, |R o.1.val.1|)⁻¹‖ * ((affineProductProfileLip Outputs ρ : ℝ) * Real.exp P)
  let vol := (2 * radius) ^ Fintype.card (UnselectedColumn select) *
    (2 * radius + 2) ^ Fintype.card {o : Outputs // allocatedLongIntegerCoordinate B U basis S (O := O) o}
  have hc := affineReferenceCoefficient_bounds hD hL hdensity hsupport hP hideal hKi hCmask0 hCmask hb0 hb
    (Fintype.card (LayerSamplerAxis I n)) (Fintype.card Outputs)
    (Fintype.card (UnselectedColumn select))
    (Fintype.card {o : Outputs // allocatedLongIntegerCoordinate B U basis S (O := O) o}) ha ho hu hi
  have hc' : Cmask ^ Fintype.card (LayerSamplerAxis I n) ≤ Real.exp (affineReferenceCoefficientLog D L) ∧
      Cmask ^ Fintype.card (LayerSamplerAxis I n) *
        (2 * cap * (scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α)) + lip * 2) *
        (2 * Real.exp (allocatedJetSupportLog (G := G) B α O P)) ^ Fintype.card Outputs ≤ Real.exp (affineReferenceCoefficientLog D L) ∧
      Cmask ^ Fintype.card (LayerSamplerAxis I n) * lip *
        (2 * Real.exp (allocatedJetSupportLog (G := G) B α O P)) ^ Fintype.card Outputs ≤ Real.exp (affineReferenceCoefficientLog D L) ∧
      Cmask ^ Fintype.card (LayerSamplerAxis I n) * vol * (Ki + lip) ≤ Real.exp (affineReferenceCoefficientLog D L) := by
    refine ⟨hc.1, hc.2.1, hc.2.2.1, ?_⟩
    convert hc.2.2.2 using 1
    dsimp only [vol, Ki, lip, cap, radius]
    ring
  have herr := affineReferenceError_accuracy hη0 (by positivity : 0 ≤ ∑ j, (M j : ℝ) / H j)
    hε0 hmesh0 hc' hη hratio hε hmesh
  let bound : ℝ≥0 := ⟨Real.exp (allocatedDensityLog (G := G) B α O P), Real.exp_nonneg _⟩
  let capNN : ℝ≥0 := bound ^ Fintype.card (LayerSamplerAxis I n)
  let lipNN : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * bound * capNN
  let KiNN : ℝ≥0 := ‖(∏ o : Outputs, |R o.1.val.1|)⁻¹‖₊ *
    (affineProductProfileLip Outputs ρ * ⟨Real.exp P, Real.exp_nonneg _⟩)
  have hcapNN : (capNN : ℝ) = cap := rfl
  have hlipNN : (lipNN : ℝ) = lip := by
    simp only [lipNN, NNReal.coe_mul, NNReal.coe_natCast, hcapNN]
    rfl
  have hKiNN : (KiNN : ℝ) = Ki := rfl
  convert herr using 1
  change Cmask ^ Fintype.card (LayerSamplerAxis I n) *
    (η + ((2 * (capNN : ℝ) * scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α) + (lipNN : ℝ) * 2) *
      (∑ j, (M j : ℝ) / H j) + (lipNN : ℝ) * ε) *
      (2 * Real.exp (allocatedJetSupportLog (G := G) B α O P)) ^ Fintype.card Outputs +
      (2 * radius) ^ Fintype.card (UnselectedColumn select) *
        ((2 * radius + 2) ^ Fintype.card {o : Outputs // allocatedLongIntegerCoordinate B U basis S (O := O) o} *
          ((KiNN : ℝ) + lipNN) * mesh)) = _
  rw [hcapNN, hlipNN, hKiNN]
  dsimp only [vol]
  ring

theorem allocatedAffineSourceReferenceError_small_separated
    (ρ : ℝ≥0) (P : ℝ)
    (M H : PrincipalTupleIndex
      (fun a : {a // ¬grid a} => B a.val)
      (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val) → ℕ)
    {D L target η ε mesh Cmask earlyMaskLog : ℝ}
    (hearlyMask : Cmask ^ Fintype.card (LayerSamplerAxis I n) ≤ Real.exp earlyMaskLog)
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hP : P ≤ L)
    (hdensity : allocatedDensityLog (G := G) B α O P ≤ L)
    (hsupport : allocatedJetSupportLog (G := G) B α O P ≤ L)
    (hideal : partitionedIdealRadius α m + 1 ≤ Real.exp L)
    (hKi : ‖(∏ o : Outputs, |R o.1.val.1|)⁻¹‖ *
      ((affineProductProfileLip Outputs ρ : ℝ) * Real.exp P) ≤ Real.exp L)
    (hCmask0 : 0 ≤ Cmask) (hCmask : Cmask ≤ Real.exp L)
    (hb0 : 0 ≤ scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α))
    (hb : scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α) ≤ Real.exp L)
    (ha : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ D)
    (ho : (Fintype.card Outputs : ℝ) ≤ D)
    (hu : (Fintype.card (UnselectedColumn select) : ℝ) ≤ D)
    (hi : (Fintype.card {o : Outputs // allocatedLongIntegerCoordinate B U basis S (O := O) o} : ℝ) ≤ D)
    (hη0 : 0 ≤ η) (hε0 : 0 ≤ ε) (hmesh0 : 0 ≤ mesh)
    (hη : η ≤ Real.exp (-(target + earlyMaskLog + 4)))
    (hratio : (∑ j, (M j : ℝ) / H j) ≤ Real.exp (-(target + affineReferenceCoefficientLog D L + 4)))
    (hε : ε ≤ Real.exp (-(target + affineReferenceCoefficientLog D L + 4)))
    (hmesh : mesh ≤ Real.exp (-(target + affineReferenceCoefficientLog D L + 4))) :
    allocatedAffineSourceReferenceError B U basis S α O ρ P η M H ε mesh Cmask ≤ Real.exp (-target) := by
  let cap := Real.exp (allocatedDensityLog (G := G) B α O P) ^ Fintype.card (LayerSamplerAxis I n)
  let lip := (Fintype.card (LayerSamplerAxis I n) : ℝ) * Real.exp (allocatedDensityLog (G := G) B α O P) * cap
  let radius := max (Real.exp P * (partitionedIdealRadius α m + 1)) (Real.exp (allocatedJetSupportLog (G := G) B α O P))
  let Ki := ‖(∏ o : Outputs, |R o.1.val.1|)⁻¹‖ * ((affineProductProfileLip Outputs ρ : ℝ) * Real.exp P)
  let vol := (2 * radius) ^ Fintype.card (UnselectedColumn select) *
    (2 * radius + 2) ^ Fintype.card {o : Outputs // allocatedLongIntegerCoordinate B U basis S (O := O) o}
  have hc := affineReferenceCoefficient_bounds hD hL hdensity hsupport hP hideal hKi hCmask0 hCmask hb0 hb
    (Fintype.card (LayerSamplerAxis I n)) (Fintype.card Outputs)
    (Fintype.card (UnselectedColumn select))
    (Fintype.card {o : Outputs // allocatedLongIntegerCoordinate B U basis S (O := O) o}) ha ho hu hi
  have hc' : Cmask ^ Fintype.card (LayerSamplerAxis I n) ≤ Real.exp earlyMaskLog ∧
      Cmask ^ Fintype.card (LayerSamplerAxis I n) *
        (2 * cap * (scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α)) + lip * 2) *
        (2 * Real.exp (allocatedJetSupportLog (G := G) B α O P)) ^ Fintype.card Outputs ≤ Real.exp (affineReferenceCoefficientLog D L) ∧
      Cmask ^ Fintype.card (LayerSamplerAxis I n) * lip *
        (2 * Real.exp (allocatedJetSupportLog (G := G) B α O P)) ^ Fintype.card Outputs ≤ Real.exp (affineReferenceCoefficientLog D L) ∧
      Cmask ^ Fintype.card (LayerSamplerAxis I n) * vol * (Ki + lip) ≤ Real.exp (affineReferenceCoefficientLog D L) := by
    refine ⟨hearlyMask, hc.2.1, hc.2.2.1, ?_⟩
    convert hc.2.2.2 using 1
    dsimp only [vol, Ki, lip, cap, radius]
    ring
  have herr := affineReferenceError_accuracy_separated hη0 (by positivity : 0 ≤ ∑ j, (M j : ℝ) / H j)
    hε0 hmesh0 hc' hη hratio hε hmesh
  let bound : ℝ≥0 := ⟨Real.exp (allocatedDensityLog (G := G) B α O P), Real.exp_nonneg _⟩
  let capNN : ℝ≥0 := bound ^ Fintype.card (LayerSamplerAxis I n)
  let lipNN : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * bound * capNN
  let KiNN : ℝ≥0 := ‖(∏ o : Outputs, |R o.1.val.1|)⁻¹‖₊ *
    (affineProductProfileLip Outputs ρ * ⟨Real.exp P, Real.exp_nonneg _⟩)
  have hcapNN : (capNN : ℝ) = cap := rfl
  have hlipNN : (lipNN : ℝ) = lip := by
    simp only [lipNN, NNReal.coe_mul, NNReal.coe_natCast, hcapNN]
    rfl
  have hKiNN : (KiNN : ℝ) = Ki := rfl
  convert herr using 1
  change Cmask ^ Fintype.card (LayerSamplerAxis I n) *
    (η + ((2 * (capNN : ℝ) * scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α) + (lipNN : ℝ) * 2) *
      (∑ j, (M j : ℝ) / H j) + (lipNN : ℝ) * ε) *
      (2 * Real.exp (allocatedJetSupportLog (G := G) B α O P)) ^ Fintype.card Outputs +
      (2 * radius) ^ Fintype.card (UnselectedColumn select) *
        ((2 * radius + 2) ^ Fintype.card {o : Outputs // allocatedLongIntegerCoordinate B U basis S (O := O) o} *
          ((KiNN : ℝ) + lipNN) * mesh)) = _
  rw [hcapNN, hlipNN, hKiNN]
  dsimp only [vol]
  ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
universe uJ
open MeasureTheory
open scoped BigOperators ContDiff NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Nonempty (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (hrows : ∀ j, Function.Injective (rows j)) (hcard : ∀ j o, (rows j o).card ≤ j.val + 1)

def AllocatedAffineReferenceComparison
    (δ η : ℝ) (ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0) (t : ℝ) : Prop :=
      ∀ {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
        (U : ∀ j, Submodule ℝ (J j → ℝ))
        (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
        {R σ : Fin m → ℝ} (_hR : ∀ j, 0 < R j) (_hσ : ∀ j, 0 < σ j)
        (S : LayerSamplerScale (G := G) B U basis R σ),
      (∀ j, σ j ≤ t) →
      ∀ (x : G → IntegerScalarCubeBox α S.value)
        (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S)),
      ∀ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0),
      ∀ {Mk : ℕ} (hMk : 0 < Mk)
        (hi : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val + 1) (rows j)
          (s j) (hA j) (1 / (Mk : ℝ)))
        {P : ℝ} (hP : 0 ≤ P) (hMkP : (Mk : ℝ) ≤ Real.exp P)
        (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
        (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
        (hcount : ∀ j : Fin m, (Fintype.card
          (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P),
      ∀ (L step H M : (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val)) → ℕ) (c : (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val)) → ℤ)
        (hL : ∀ j, 0 < L j) (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
        (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (L j : ℤ))
        (hdense : ∀ j, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
        (modulus : (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val)) → Option α → ℕ) (residue : ∀ j i, ZMod (modulus j i))
        (hm : ∀ j i, 0 < modulus j i) (hmM : ∀ j i, modulus j i ≤ M j)
        (hsize : ∀ j, (Fintype.card α + 1) * M j ≤ H j)
        (hsmall : ∀ j, scalarCubeGridBoundaryConstant α * ((M j : ℝ) / H j) < volume.real (scalarCubeDomain α))
        {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / L j ≤ ε)
        (outputModulus : ℕ)
        (outputResidue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod outputModulus))
        {mesh Cmask : ℝ} (hmesh0 : 0 ≤ mesh) (hmesh1 : mesh ≤ 1)
        (hscaleMesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh)
        (hCmask : 1 ≤ Cmask)
        (hmask : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j outputModulus (outputResidue j) z ∧
          allocatedIntegerKernelMask B U basis S x rows j outputModulus (outputResidue j) z ≤ Cmask),
      let center := principalProgressionSliceCenter (α := α) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) L c
      let width := principalProgressionSliceWidth (α := α) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) L H step
      let ideal := diagonalImageDensity (fun o : (Σ a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a}, O a.val.1) => R o.1.val.1)
        (activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
          (layerSamplerDegree I n) (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1) (ρ (allocatedGridAxis (I := I) U basis S.value)) center width)
      let discrete := fun z : (Σ a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a}, O a.val.1) → ℝ =>
        (FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights α (H j) (M j)
          (by have := hH j; omega) (modulus j) (residue j) (hm j) (hmM j) (hsize j))).mean
          (fun v => allocatedNormalizedLongJetDensity B U basis S x u rows s hA
            (principalTupleFlatten (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) α
              (fun j i => ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (v j i : ℝ)) / L j)) z)
      (∫ z, |allocatedLongProfileDensity B U basis S x rows outputModulus outputResidue ideal z -
          allocatedLongProfileDensity B U basis S x rows outputModulus outputResidue discrete z|
        ∂allocatedLongJetReference B U basis S O) ≤
        allocatedAffineSourceReferenceError B U basis S α O
          (ρ (allocatedGridAxis (I := I) U basis S.value)) P η M H ε mesh Cmask

include hrows hcard in
theorem exists_early_allocated_affine_reference_source
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (block : ∀ a : LayerSamplerAxis I n, O a.1 → B a)
    (hblock : ∀ a, Function.Injective (block a))
    {δ η : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hη : 0 < η) :
    ∃ ρmin : ℝ≥0, 0 < ρmin ∧ ∃ ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0,
      (∀ P, ρmin ≤ ρ P ∧ ρ P ≤ 1) ∧
      (∀ P, (ρ P : ℝ) = partitionedAffineSourceRadius (B := B)
        (O := fun a : {a // ¬P a} => O a.val.1) (α := α) (layerSamplerDegree I n) P A T (δ / 2) η) ∧
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      t = allocatedAffineSourceTolerance (G := G) (O := O) (α := α) B A T (δ / 2) η ∧
      AllocatedAffineReferenceComparison.{uJ, _, _, _, _, _} (G := G) B rows δ η ρ t := by
  obtain ⟨ρmin, hρmin, ρ, hρ, hρeq, t, ht, htone, hteq, hs⟩ :=
    exists_early_allocated_affine_residue_source_with_scales (G := G) B rows hrows hcard
      ψ hψ hrange hzero hone A T hLip hTransition block hblock hδ hδone hη
  refine ⟨ρmin, hρmin, ρ, hρ, hρeq, t, ht, htone, hteq, ?_⟩
  unfold AllocatedAffineReferenceComparison
  intro J _ U basis R σ hR hσ S hσsmall x u s hA Mk hMk hi P hP hMkP hRP hRi hσi hcount
    L step H M c hL hstep hH hsubset hdense modulus residue hm hmM hsize hsmall ε hε hmesh
    outputModulus outputResidue mesh Cmask hmesh0 hmesh1 hscaleMesh hCmask hmask
    center width ideal discrete
  have hσ1 : ∀ j, σ j ≤ 1 := fun j => (hσsmall j).trans htone
  have he := hs U basis hR hσ S hσsmall x u s hA hMk hi hP hMkP hRP hRi hσi hcount
    L step H M c hL hstep hH hsubset hdense modulus residue hm hmM hsize hsmall hε hmesh
  let weights := FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights α (H j) (M j)
    (by have := hH j; omega) (modulus j) (residue j) (hm j) (hmM j) (hsize j))
  let V := fun (v : ∀ j, IntegerScalarCubeBox α (H j)) => principalTupleFlatten (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) α
    (fun j i => ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (v j i : ℝ)) / L j)
  have hV (v) (hv : weights.weight v ≠ 0) : ‖V v‖ ≤ 1 := by
    apply (principalTupleFlatten_norm_apply_le _ _ _ _).trans
    apply progressionTuple_norm_le L step H c hH
      (fun j => (progression_slice_endpoint_geometry (c j) (hL j) (hstep j) (hH j) hδ
        (hsubset j) (hdense j)).2.2.1) v
    intro j
    exact scalarCubeResidueWeights_cube_support α (H j) (M j) (by have := hH j; omega)
      (modulus j) (residue j) (hm j) (hmM j) (hsize j) (v j)
      (FiniteProbabilityWeights.pi_weight_pos_component _ v
        (lt_of_le_of_ne (weights.nonneg v) (Ne.symm hv)) j)
  have hwidth := principalProgressionSlice_parameters (α := α) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val)
    L H step c hL hstep hH hδ hsubset hdense
  exact allocatedAffineIdeal_finite_reference_l1 B U basis hR hσ S x rows s hA
    hMk hi hP hMkP hRP hRi hσi hcount u hσ1 weights V hV (ρ (allocatedGridAxis (I := I) U basis S.value))
    (hρmin.trans_le (hρ (allocatedGridAxis (I := I) U basis S.value)).1) (hρ (allocatedGridAxis (I := I) U basis S.value)).2 center width (fun i => (hwidth i).2.2)
    outputModulus outputResidue hmesh0 hmesh1 hscaleMesh hCmask hmask he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
universe uJ
open MeasureTheory
open scoped BigOperators ContDiff NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Nonempty (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (hrows : ∀ j, Function.Injective (rows j)) (hcard : ∀ j o, (rows j o).card ≤ j.val + 1)

include hrows hcard in
omit [∀ index, Nonempty (O index)] in
theorem allocatedAffineCoefficient_from_reference_l1
    {δ η : ℝ} (hδ : 0 < δ) (ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0)
    (hρpos : ∀ P, 0 < ρ P) (hρone : ∀ P, ρ P ≤ 1) (t : ℝ) (htone : t ≤ 1) :
  ∀ {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
        (U : ∀ j, Submodule ℝ (J j → ℝ))
        (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
        {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
        (S : LayerSamplerScale (G := G) B U basis R σ),
      ∀ (hσsmall : ∀ j, σ j ≤ t),
      ∀ (x : G → IntegerScalarCubeBox α S.value)
        (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S)),
      ∀ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0),
      ∀ {Mk : ℕ} (_ : 0 < Mk)
        (_ : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val + 1) (rows j)
          (s j) (hA j) (1 / (Mk : ℝ)))
        {P : ℝ} (_ : 0 ≤ P) (_ : (Mk : ℝ) ≤ Real.exp P)
        (_ : ∀ j, R j ≤ Real.exp P) (_ : ∀ j, (R j)⁻¹ ≤ Real.exp P)
        (_ : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
        (_ : ∀ j : Fin m, (Fintype.card
          (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P),
      let L := principalAxisLength (fun a => ¬(allocatedGridAxis (I := I) U basis S.value) a) (allocatedPrincipalSides B U basis S)
      let hL := fun j : PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) => allocatedPrincipalSides_pos B U basis S
        (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j))
      ∀ (H step : (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val)) → ℕ) (c : (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val)) → ℤ)
        (_ : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
        (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (L j : ℤ))
        (_ : ∀ j, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
        (modulus : ℕ) (hm : 0 < modulus)
        (residue : (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val)) → Option α → ZMod modulus)
        (hsize : ∀ j, (Fintype.card α + 1) * modulus ≤ H j)
        (_ : ∀ j, scalarCubeGridBoundaryConstant α * ((modulus : ℝ) / H j) < volume.real (scalarCubeDomain α))
        {ε : ℝ} (_ : 0 ≤ ε) (_ : ∀ j, (step j : ℝ) / L j ≤ ε)
        (selection : α ↪ G) (_ : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
        (_ : Fintype.card α ≤ m + 1)
        {e εcoef : ℝ} (_ : 0 ≤ e) (_ : 0 < εcoef) (_ : εcoef⁻¹ ≤ Real.exp e)
        (_ : Real.exp (allocatedKernelReplacementLog (G := G) B α O P e) ≤ S.value)
        (_ : ∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
          (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
        (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬(allocatedGridAxis (I := I) U basis S.value) a) (allocatedPrincipalSides B U basis S))
        (_ : (containedProgressionResidueLaw (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) L H step c hL
          (fun j => lt_of_lt_of_le (by decide : 0 < 2) (hH j)) hsubset modulus hm residue hsize).weight v₀ ≠ 0),
      let outputResidue := fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v₀) modulus
      ∀ {mesh Cmask : ℝ} (_ : 0 ≤ mesh) (_ : mesh ≤ 1)
        (_ : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh)
        (_ : 1 ≤ Cmask)
        (_ : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j modulus (outputResidue j) z ∧
          allocatedIntegerKernelMask B U basis S x rows j modulus (outputResidue j) z ≤ Cmask),
      let center := principalProgressionSliceCenter (α := α) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) L c
      let width := principalProgressionSliceWidth (α := α) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) L H step
      let ideal := diagonalImageDensity (fun o : (Σ a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a}, O a.val.1) => R o.1.val.1)
        (activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
          (layerSamplerDegree I n) (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1) (ρ (allocatedGridAxis (I := I) U basis S.value)) center width)
      let law := containedProgressionResidueLaw (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) L H step c hL
        (fun j => lt_of_lt_of_le (by decide : 0 < 2) (hH j)) hsubset modulus hm residue hsize
      let proxy := fun z : (Σ a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a}, O a.val.1) → ℝ =>
        (FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights α (H j) modulus
          (lt_of_lt_of_le (by decide : 0 < 2) (hH j)) (fun _ => modulus) (residue j) (fun _ => hm) (fun _ => le_rfl) (hsize j))).mean
          (fun v => allocatedNormalizedLongJetDensity B U basis S x u rows s hA
            (principalTupleFlatten (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) α
              (fun j i => ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (v j i : ℝ)) / L j)) z)
      (∫ z, |allocatedLongProfileDensity B U basis S x rows modulus outputResidue ideal z -
        allocatedLongProfileDensity B U basis S x rows modulus outputResidue proxy z|
        ∂allocatedLongJetReference B U basis S O) ≤
        allocatedAffineSourceReferenceError B U basis S α O
          (ρ (allocatedGridAxis (I := I) U basis S.value)) P η (fun _ => modulus) H ε mesh Cmask →
      (∫ z, |law.mean (fun v => allocatedLongJetDensity B U basis hR hσ S x u v rows s hA
            (fun j => (hσsmall j).trans htone) z) -
          allocatedLongProfileDensity B U basis S x rows modulus outputResidue ideal z|
        ∂allocatedLongJetReference B U basis S O) ≤
        (2 * Real.exp (allocatedJetSupportLog (G := G) B α O P) + 1)^
          Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) *
          (Fintype.card {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} * εcoef *
            (1 + (layerKernelIndexBound m Mk : ℝ) * Real.exp (allocatedDensityLog (G := G) B α O P) + εcoef)^
              Fintype.card {a // ¬(allocatedGridAxis (I := I) U basis S.value) a}) +
        allocatedAffineSourceReferenceError B U basis S α O
          (ρ (allocatedGridAxis (I := I) U basis S.value)) P η (fun _ => modulus) H ε mesh Cmask
 := by
  intro J _ U basis R σ hR hσ S hσsmall x u s hA Mk hMk hi P hP hMkP hRP hRi hσi hcount
    L hL H step c hstep hH hsubset hdense modulus hm residue hsize hsmall ε hε hmesh
    selection hx hq e εcoef he hεcoef hεe hlarge hperiod v₀ hv₀ outputResidue
    mesh Cmask hmesh0 hmesh1 hscaleMesh hCmask hmask
    center width ideal law proxy href
  have hσ1 : ∀ j, σ j ≤ 1 := fun j => (hσsmall j).trans htone
  have hw := principalProgressionSlice_parameters (α := α) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val)
    L H step c hL hstep hH hδ hsubset hdense
  have hg := allocatedAffineIdeal_profile_integrable B U basis hR S x rows hRP hRi
    (ρ (allocatedGridAxis (I := I) U basis S.value)) (hρpos _) (hρone _)
    center width (fun i => (hw i).2.2) modulus outputResidue hCmask hmask
  have hlong := allocatedSlicedLongJet_ideal_transfer B U basis hR hσ S x rows
    hMk selection hx hq hrows hcard hσ1 hP he hεcoef hMkP hRP hRi hσi hcount hεe hlarge
    modulus hperiod s hA hi u H step c (fun j => lt_of_lt_of_le (by decide : 0 < 2) (hH j)) hsubset hm residue hsize
    v₀ hv₀ (allocatedLongProfileDensity B U basis S x rows modulus outputResidue ideal)
    hg (Eref := allocatedAffineSourceReferenceError B U basis S α O
      (ρ (allocatedGridAxis (I := I) U basis S.value)) P η (fun _ => modulus) H ε mesh Cmask) href
  exact hlong

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
universe uJ
open scoped ContDiff NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Nonempty (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)

 theorem exists_quantitative_early_affine_reference_source
    (hrows : ∀ j, Function.Injective (rows j)) (hcard : ∀ j o, (rows j o).card ≤ j.val + 1)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (block : ∀ a : LayerSamplerAxis I n, O a.1 → B a) (hblock : ∀ a, Function.Injective (block a))
    {δ η E F : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hη : 0 < η)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hηE : η⁻¹ ≤ Real.exp E) (hδF : (δ / 2)⁻¹ ≤ Real.exp F) :
    ∃ ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0,
      (∀ P, 0 < ρ P ∧ ρ P ≤ 1 ∧
        (ρ P : ℝ)⁻¹ ≤ Real.exp (allocatedAffineRadiusLog (O := O) (α := α) B A T E F)) ∧
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
        Real.log t⁻¹ ≤ allocatedAffineToleranceLog (G := G) (O := O) (α := α) B A T E F ∧
        AllocatedAffineReferenceComparison.{uJ, _, _, _, _, _} (G := G) B rows δ η ρ t := by
  obtain ⟨ρmin, hρmin, ρ, hρ, hρeq, t, ht, htone, hteq, hs⟩ :=
    exists_early_allocated_affine_reference_source (G := G) B rows hrows hcard
      ψ hψ hrange hzero hone A T hLip hTransition block hblock hδ hδone hη
  have hδhalf : δ / 2 ≤ 1 := by linarith
  refine ⟨ρ, ?_, t, ht, htone, ?_, hs⟩
  · intro P
    refine ⟨hρmin.trans_le (hρ P).1, (hρ P).2, ?_⟩
    rw [hρeq P]
    exact allocatedAffineSourceRadius_inverse_bound B A T (half_pos hδ) hδhalf hη hE hF hηE hδF P
  · rw [hteq]
    exact allocatedAffineSourceTolerance_log_bound B A T (half_pos hδ) hδhalf hη hE hF hηE hδF

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
universe uJ
open MeasureTheory
open scoped BigOperators ContDiff NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Nonempty (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (hrows : ∀ j, Function.Injective (rows j)) (hcard : ∀ j o, (rows j o).card ≤ j.val + 1)

def AllocatedAffineCoefficientComparison
    (δ η : ℝ) (ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0) (t : ℝ) (htone : t ≤ 1) : Prop :=
  ∀ {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
        (U : ∀ j, Submodule ℝ (J j → ℝ))
        (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
        {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
        (S : LayerSamplerScale (G := G) B U basis R σ),
      ∀ (hσsmall : ∀ j, σ j ≤ t),
      ∀ (x : G → IntegerScalarCubeBox α S.value)
        (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S)),
      ∀ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0),
      ∀ {Mk : ℕ} (hMk : 0 < Mk)
        (hi : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val + 1) (rows j)
          (s j) (hA j) (1 / (Mk : ℝ)))
        {P : ℝ} (hP : 0 ≤ P) (hMkP : (Mk : ℝ) ≤ Real.exp P)
        (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
        (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
        (hcount : ∀ j : Fin m, (Fintype.card
          (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P),
      let L := principalAxisLength (fun a => ¬(allocatedGridAxis (I := I) U basis S.value) a) (allocatedPrincipalSides B U basis S)
      let hL := fun j : PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) => allocatedPrincipalSides_pos B U basis S
        (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j))
      ∀ (H step : (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val)) → ℕ) (c : (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val)) → ℤ)
        (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
        (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (L j : ℤ))
        (hdense : ∀ j, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
        (modulus : ℕ) (hm : 0 < modulus)
        (residue : (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val)) → Option α → ZMod modulus)
        (hsize : ∀ j, (Fintype.card α + 1) * modulus ≤ H j)
        (hsmall : ∀ j, scalarCubeGridBoundaryConstant α * ((modulus : ℝ) / H j) < volume.real (scalarCubeDomain α))
        {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / L j ≤ ε)
        (selection : α ↪ G) (hx : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
        (hq : Fintype.card α ≤ m + 1)
        {e εcoef : ℝ} (he : 0 ≤ e) (hεcoef : 0 < εcoef) (hεe : εcoef⁻¹ ≤ Real.exp e)
        (hlarge : Real.exp (allocatedKernelReplacementLog (G := G) B α O P e) ≤ S.value)
        (hperiod : ∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
          (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
        (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬(allocatedGridAxis (I := I) U basis S.value) a) (allocatedPrincipalSides B U basis S))
        (hv₀ : (containedProgressionResidueLaw (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) L H step c hL
          (fun j => lt_of_lt_of_le (by decide : 0 < 2) (hH j)) hsubset modulus hm residue hsize).weight v₀ ≠ 0),
      let outputResidue := fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v₀) modulus
      ∀ {mesh Cmask : ℝ} (hmesh0 : 0 ≤ mesh) (hmesh1 : mesh ≤ 1)
        (hscaleMesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh)
        (hCmask : 1 ≤ Cmask)
        (hmask : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j modulus (outputResidue j) z ∧
          allocatedIntegerKernelMask B U basis S x rows j modulus (outputResidue j) z ≤ Cmask),
      let center := principalProgressionSliceCenter (α := α) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) L c
      let width := principalProgressionSliceWidth (α := α) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) L H step
      let ideal := diagonalImageDensity (fun o : (Σ a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a}, O a.val.1) => R o.1.val.1)
        (activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
          (layerSamplerDegree I n) (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1) (ρ (allocatedGridAxis (I := I) U basis S.value)) center width)
      let law := containedProgressionResidueLaw (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) L H step c hL
        (fun j => lt_of_lt_of_le (by decide : 0 < 2) (hH j)) hsubset modulus hm residue hsize
      (∫ z, |law.mean (fun v => allocatedLongJetDensity B U basis hR hσ S x u v rows s hA
            (fun j => (hσsmall j).trans htone) z) -
          allocatedLongProfileDensity B U basis S x rows modulus outputResidue ideal z|
        ∂allocatedLongJetReference B U basis S O) ≤
        (2 * Real.exp (allocatedJetSupportLog (G := G) B α O P) + 1)^
          Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) *
          (Fintype.card {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} * εcoef *
            (1 + (layerKernelIndexBound m Mk : ℝ) * Real.exp (allocatedDensityLog (G := G) B α O P) + εcoef)^
              Fintype.card {a // ¬(allocatedGridAxis (I := I) U basis S.value) a}) +
        allocatedAffineSourceReferenceError B U basis S α O
          (ρ (allocatedGridAxis (I := I) U basis S.value)) P η (fun _ => modulus) H ε mesh Cmask

include hrows hcard in
omit [∀ index, Nonempty (O index)] in
theorem allocatedAffineCoefficientComparison_of_reference
    {δ η : ℝ} (hδ : 0 < δ) (ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0)
    (hρpos : ∀ P, 0 < ρ P) (hρone : ∀ P, ρ P ≤ 1) (t : ℝ) (htone : t ≤ 1)
    (hs : AllocatedAffineReferenceComparison.{uJ, _, _, _, _, _} (G := G) B rows δ η ρ t) :
    AllocatedAffineCoefficientComparison.{uJ, _, _, _, _, _} (G := G) B rows δ η ρ t htone := by
  unfold AllocatedAffineCoefficientComparison
  intro J _ U basis R σ hR hσ S hσsmall x u s hA Mk hMk hi P hP hMkP hRP hRi hσi hcount
    L hL H step c hstep hH hsubset hdense modulus hm residue hsize hsmall ε hε hmesh
    selection hx hq e εcoef he hεcoef hεe hlarge hperiod v₀ hv₀ outputResidue
    mesh Cmask hmesh0 hmesh1 hscaleMesh hCmask hmask
    center width ideal law
  have hσ1 : ∀ j, σ j ≤ 1 := fun j => (hσsmall j).trans htone
  have href := hs U basis hR hσ S hσsmall x u s hA hMk hi hP hMkP hRP hRi hσi hcount
    L step H (fun _ => modulus) c hL hstep hH hsubset hdense (fun _ _ => modulus) residue
    (fun _ _ => hm) (fun _ _ => le_rfl) hsize hsmall hε hmesh
    modulus outputResidue hmesh0 hmesh1 hscaleMesh hCmask hmask
  with_reducible
    refine allocatedAffineCoefficient_from_reference_l1 B rows hrows hcard hδ ρ hρpos hρone t htone
      U basis hR hσ S hσsmall x u s hA hMk hi hP hMkP hRP hRi hσi hcount
      H step c hstep hH hsubset hdense modulus hm residue hsize hsmall hε hmesh
      selection hx hq he hεcoef hεe hlarge hperiod v₀ hv₀ hmesh0 hmesh1 hscaleMesh hCmask hmask ?_
  exact href

include hrows hcard in
theorem exists_early_allocated_affine_coefficient_source
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (block : ∀ a : LayerSamplerAxis I n, O a.1 → B a)
    (hblock : ∀ a, Function.Injective (block a))
    {δ η : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hη : 0 < η) :
    ∃ ρmin : ℝ≥0, 0 < ρmin ∧ ∃ ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0,
      (∀ P, ρmin ≤ ρ P ∧ ρ P ≤ 1) ∧
      (∀ P, (ρ P : ℝ) = partitionedAffineSourceRadius (B := B)
        (O := fun a : {a // ¬P a} => O a.val.1) (α := α) (layerSamplerDegree I n) P A T (δ / 2) η) ∧
      ∃ t : ℝ, 0 < t ∧ ∃ htone : t ≤ 1,
      t = allocatedAffineSourceTolerance (G := G) (O := O) (α := α) B A T (δ / 2) η ∧
      AllocatedAffineCoefficientComparison.{uJ, _, _, _, _, _} (G := G) B rows δ η ρ t htone := by
  obtain ⟨ρmin, hρmin, ρ, hρ, hρeq, t, ht, htone, hteq, hs⟩ :=
    exists_early_allocated_affine_reference_source (G := G) B rows hrows hcard
      ψ hψ hrange hzero hone A T hLip hTransition block hblock hδ hδone hη
  refine ⟨ρmin, hρmin, ρ, hρ, hρeq, t, ht, htone, hteq, ?_⟩
  exact allocatedAffineCoefficientComparison_of_reference B rows hrows hcard hδ ρ
    (fun P => hρmin.trans_le (hρ P).1) (fun P => (hρ P).2) t htone hs

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
universe uJ uQ
open MeasureTheory Module Submodule
open scoped BigOperators ContDiff NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Nonempty (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (hrows : ∀ j, Function.Injective (rows j)) (hcard : ∀ j o, (rows j o).card ≤ j.val + 1)

def AllocatedAffineCoveredComparison
    (δ η : ℝ) (ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0) (t : ℝ) (_ : t ≤ 1) : Prop :=
  ∀ {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
        (U : ∀ j, Submodule ℝ (J j → ℝ))
        (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
        {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
        (S : LayerSamplerScale (G := G) B U basis R σ),
      ∀ (hσsmall : ∀ j, σ j ≤ t),
      ∀ (x : G → IntegerScalarCubeBox α S.value)
        (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S)),
      ∀ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0),
      ∀ {Mk : ℕ} (hMk : 0 < Mk)
        (hi : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val + 1) (rows j)
          (s j) (hA j) (1 / (Mk : ℝ)))
        {P : ℝ} (hP : 0 ≤ P) (hMkP : (Mk : ℝ) ≤ Real.exp P)
        (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
        (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
        (hcount : ∀ j : Fin m, (Fintype.card
          (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P),
      let L := principalAxisLength (fun a => ¬(allocatedGridAxis (I := I) U basis S.value) a) (allocatedPrincipalSides B U basis S)
      let hL := fun j : PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) => allocatedPrincipalSides_pos B U basis S
        (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j))
      ∀ (H step : (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val)) → ℕ) (c : (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val)) → ℤ)
        (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
        (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (L j : ℤ))
        (hdense : ∀ j, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
        (modulus : ℕ) (hm : 0 < modulus)
        (residue : (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val)) → Option α → ZMod modulus)
        (hsize : ∀ j, (Fintype.card α + 1) * modulus ≤ H j)
        (hsmall : ∀ j, scalarCubeGridBoundaryConstant α * ((modulus : ℝ) / H j) < volume.real (scalarCubeDomain α))
        {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / L j ≤ ε)
        (selection : α ↪ G) (hx : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
        (hq : Fintype.card α ≤ m + 1)
        {e εcoef : ℝ} (he : 0 ≤ e) (hεcoef : 0 < εcoef) (hεe : εcoef⁻¹ ≤ Real.exp e)
        (hlarge : Real.exp (allocatedKernelReplacementLog (G := G) B α O P e) ≤ S.value)
        (hperiod : ∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
          (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
        (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬(allocatedGridAxis (I := I) U basis S.value) a) (allocatedPrincipalSides B U basis S))
        (hv₀ : (containedProgressionResidueLaw (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) L H step c hL
          (fun j => lt_of_lt_of_le (by decide : 0 < 2) (hH j)) hsubset modulus hm residue hsize).weight v₀ ≠ 0),
      let outputResidue := fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v₀) modulus
      ∀ {mesh Cmask : ℝ} (hmesh0 : 0 ≤ mesh) (hmesh1 : mesh ≤ 1)
        (hscaleMesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh)
        (hCmask : 1 ≤ Cmask)
        (hmask : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j modulus (outputResidue j) z ∧
          allocatedIntegerKernelMask B U basis S x rows j modulus (outputResidue j) z ≤ Cmask),
      let center := principalProgressionSliceCenter (α := α) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) L c
      let width := principalProgressionSliceWidth (α := α) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) L H step
      let ideal := diagonalImageDensity (fun o : (Σ a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a}, O a.val.1) => R o.1.val.1)
        (activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
          (layerSamplerDegree I n) (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1) (ρ (allocatedGridAxis (I := I) U basis S.value)) center width)
      let law := containedProgressionResidueLaw (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) L H step c hL
        (fun j => lt_of_lt_of_le (by decide : 0 < 2) (hH j)) hsubset modulus hm residue hsize
      ∀ (Q : Fin m → Type uQ) [∀ j, Fintype (Q j)]
        (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
        (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
        (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
        (d : ℕ) [NeZero d]
        (F : AllocatedFrozenCoefficients B U basis S × EuclideanJetLayers U O → ℂ)
        (hF : Measurable F) (hFbound : ∀ p, ‖F p‖ ≤ 1),
      ‖(∫ p, law.complexMean (fun v => F (((allocatedCoefficientSplit B U basis S) p.1).1,
          euclideanCoefficientJetMap U
            (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x (principalAxisJoin (allocatedGridAxis (I := I) U basis S.value) u v))
            (allocatedPhysicalCubeDirections B U basis S x (principalAxisJoin (allocatedGridAxis (I := I) U basis S.value) u v)) rows
            (canonicalCoefficientDeckSample U bW basis hb o d (Nat.pos_of_ne_zero (NeZero.ne d)) p.1 p.2)))
          ∂(allocatedCoefficientSource B U basis hR hσ S).prod
            (PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)).toMeasure) -
        ∫ a₀, ∫ z, (allocatedLongProfileDensity B U basis S x rows modulus outputResidue ideal z : ℂ) *
          allocatedCoveredFixedTest B U basis S x u v₀ rows Q hb o bW d F a₀ z
          ∂allocatedLongJetReference B U basis S O ∂allocatedFrozenCoefficientSource B U basis hR hσ S‖ ≤
        (2 * Real.exp (allocatedJetSupportLog (G := G) B α O P) + 1)^
          Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) *
          (Fintype.card {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} * εcoef *
            (1 + (layerKernelIndexBound m Mk : ℝ) * Real.exp (allocatedDensityLog (G := G) B α O P) + εcoef)^
              Fintype.card {a // ¬(allocatedGridAxis (I := I) U basis S.value) a}) +
        allocatedAffineSourceReferenceError B U basis S α O
          (ρ (allocatedGridAxis (I := I) U basis S.value)) P η (fun _ => modulus) H ε mesh Cmask

omit [∀ index, Nonempty (O index)] in
theorem allocatedAffineCoveredComparison_of_coefficient
    {δ η : ℝ} (hδ : 0 < δ) (ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0)
    (hρpos : ∀ P, 0 < ρ P) (hρone : ∀ P, ρ P ≤ 1) (t : ℝ) (htone : t ≤ 1)
    (hs : AllocatedAffineCoefficientComparison.{uJ, _, _, _, _, _} (G := G) B rows δ η ρ t htone) :
    AllocatedAffineCoveredComparison.{uJ, uQ, _, _, _, _, _} (G := G) B rows δ η ρ t htone := by
  unfold AllocatedAffineCoveredComparison
  intro J _ U basis R σ hR hσ S hσsmall x u s hA Mk hMk hi P hP hMkP hRP hRi hσi hcount
    L hL H step c hstep hH hsubset hdense modulus hm residue hsize hsmall ε hε hmesh
    selection hx hq e εcoef he hεcoef hεe hlarge hperiod v₀ hv₀ outputResidue
    mesh Cmask hmesh0 hmesh1 hscaleMesh hCmask hmask
    center width ideal law Q _ hb o bW d _ F hF hFbound
  have hσ1 : ∀ j, σ j ≤ 1 := fun j => (hσsmall j).trans htone
  have hc := hs U basis hR hσ S hσsmall x u s hA hMk hi hP hMkP hRP hRi hσi hcount
    H step c hstep hH hsubset hdense modulus hm residue hsize hsmall hε hmesh
    selection hx hq he hεcoef hεe hlarge hperiod v₀ hv₀
    hmesh0 hmesh1 hscaleMesh hCmask hmask
  have hw := principalProgressionSlice_parameters (α := α) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val)
    L H step c hL hstep hH hδ hsubset hdense
  have hg := allocatedAffineIdeal_profile_integrable B U basis hR S x rows hRP hRi
    (ρ (allocatedGridAxis (I := I) U basis S.value)) (hρpos _) (hρone _)
    center width (fun i => (hw i).2.2) modulus outputResidue hCmask hmask
  exact allocatedSlicedPhysicalCovered_test_comparison_of_l1 B U basis hR hσ S x u v₀ rows
    Q hb o bW d s hA hσ1 modulus hperiod F H step c (fun j => lt_of_lt_of_le (by decide : 0 < 2) (hH j))
    hsubset hm residue hsize hv₀ _ hg hc hF hFbound

include hrows hcard in
theorem exists_early_allocated_affine_covered_source
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (block : ∀ a : LayerSamplerAxis I n, O a.1 → B a)
    (hblock : ∀ a, Function.Injective (block a))
    {δ η : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hη : 0 < η) :
    ∃ ρmin : ℝ≥0, 0 < ρmin ∧ ∃ ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0,
      (∀ P, ρmin ≤ ρ P ∧ ρ P ≤ 1) ∧
      (∀ P, (ρ P : ℝ) = partitionedAffineSourceRadius (B := B)
        (O := fun a : {a // ¬P a} => O a.val.1) (α := α) (layerSamplerDegree I n) P A T (δ / 2) η) ∧
      ∃ t : ℝ, 0 < t ∧ ∃ htone : t ≤ 1,
      t = allocatedAffineSourceTolerance (G := G) (O := O) (α := α) B A T (δ / 2) η ∧
      AllocatedAffineCoveredComparison.{uJ, uQ, _, _, _, _, _} (G := G) B rows δ η ρ t htone := by
  obtain ⟨ρmin, hρmin, ρ, hρ, hρeq, t, ht, htone, hteq, hs⟩ :=
    exists_early_allocated_affine_coefficient_source (G := G) B rows hrows hcard
      ψ hψ hrange hzero hone A T hLip hTransition block hblock hδ hδone hη
  refine ⟨ρmin, hρmin, ρ, hρ, hρeq, t, ht, htone, hteq, ?_⟩
  exact allocatedAffineCoveredComparison_of_coefficient B rows hδ ρ
    (fun P => hρmin.trans_le (hρ P).1) (fun P => (hρ P).2) t htone hs

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
universe uJ uQ
open MeasureTheory Module Submodule
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Nonempty (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (x : G → IntegerScalarCubeBox α S.value)
variable (s : ∀ j : Fin m, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
variable {Mk : ℕ} (hMk : 0 < Mk)
variable (hi : ∀ j : Fin m, fixedKernelInverseBound (O := O j)
  S.positive x (j.val + 1) (rows j) (s j) (hA j) (1 / (Mk : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMkP : (Mk : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "jetRows" => O
local notation "activeB" => (fun a : {a // ¬grid a} => B (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => degree (Subtype.val a))
local notation "L" => principalAxisLength (fun a => ¬grid a) (allocatedPrincipalSides B U basis S)
local notation "positiveLengths" => (fun j : Tuple => allocatedPrincipalSides_pos B U basis S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

variable (Q : Fin m → Type uQ) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (F : AllocatedFrozenCoefficients B U basis S × EuclideanJetLayers U O → ℂ)

local notation "source" => allocatedCoefficientSource B U basis hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U basis hR hσ S
local notation "reference" => allocatedLongJetReference B U basis S jetRows
variable (H₀ step₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH₀ : ∀ t, 0 < H₀ t)
variable (hsubset₀ : ∀ t, integerProgressionSupport (c₀ t) (step₀ t : ℤ) (H₀ t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (modulus : ℕ) (r₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod modulus)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H₀ hH₀).mass
  (Finset.univ.filter (fun y => principalResidueLabel modulus y = r₀)))
local notation "embed" => (fun j : Tuple => (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j) : PrincipalTupleIndex B (layerSamplerDegree I n)))
local notation "H" => (fun j : Tuple => H₀ (embed j))
local notation "step" => (fun j : Tuple => step₀ (embed j))
local notation "c" => (fun j : Tuple => c₀ (embed j))
local notation "hsubset" => (fun j : Tuple => hsubset₀ (embed j))
local notation "residue" => (fun j : Tuple => r₀ (embed j))
local notation "GridTuples" => PrincipalAxisTuples (α := α) grid (allocatedPrincipalSides B U basis S)
local notation "wholeLaw" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell
local notation "gridLaw" => containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell grid
local notation "wholeRoot" y => allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y
local notation "wholeDirs" y => allocatedPhysicalCubeDirections B U basis S x y
local notation "deck" => PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)
local notation "actual" => allocatedProgressionCoveredExpectation B U basis hR hσ S rows x Q hb o bW d F
  H₀ step₀ c₀ hH₀ hsubset₀ modulus r₀ hcell

include hR hσ hMk hi hP hMkP hRP hRi hσi hcount in
omit [∀ index, Nonempty (O index)] in
theorem allocatedAffineWholeCovered_comparison
    {δ η : ℝ} (ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0) (t : ℝ) (htone : t ≤ 1)
    (hs : AllocatedAffineCoveredComparison.{uJ, uQ, _, _, _, _, _} (G := G) B rows δ η ρ t htone)
    (hσsmall : ∀ j, σ j ≤ t)
    (hstep : ∀ j : Tuple, 0 < step j) (hH : ∀ j : Tuple, 2 ≤ H j)
    (_ : 0 < δ)
    (hdense : ∀ j : Tuple, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (hm : 0 < modulus)
    (hsize : ∀ j : Tuple, (Fintype.card α + 1) * modulus ≤ H j)
    (hsmall : ∀ j : Tuple, scalarCubeGridBoundaryConstant α * ((modulus : ℝ) / H j) <
      volume.real (scalarCubeDomain α))
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j : Tuple, (step j : ℝ) / L j ≤ ε)
    (selection : α ↪ G)
    (hgood : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
    (hq : Fintype.card α ≤ m + 1)
    {e εcoef : ℝ} (he : 0 ≤ e) (hεcoef : 0 < εcoef) (hεe : εcoef⁻¹ ≤ Real.exp e)
    (hlarge : Real.exp (allocatedKernelReplacementLog (G := G) B α jetRows P e) ≤ S.value)
    (hperiod : ∀ j : Fin m, integerScalarLattice (O j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) (allocatedPrincipalSides B U basis S))
    (hv₀ : (containedProgressionResidueLaw activeB activeDegree L H step c positiveLengths
      (fun j : Tuple => hH₀ (embed j)) hsubset modulus hm residue hsize).weight v₀ ≠ 0)
    {mesh Cmask : ℝ} (hmesh0 : 0 ≤ mesh) (hmesh1 : mesh ≤ 1)
    (hscaleMesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh)
    (hCmask : 1 ≤ Cmask)
    (hmask : ∀ (u : GridTuples) j z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j
      modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v₀) modulus) z ∧ allocatedIntegerKernelMask B U basis S x rows j
      modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v₀) modulus) z ≤ Cmask)
    (hF : Measurable F) (hFbound : ∀ p, ‖F p‖ ≤ 1) :
    let center := principalProgressionSliceCenter (α := α) activeB activeDegree L c
    let width := principalProgressionSliceWidth (α := α) activeB activeDegree L H step
    let ideal := diagonalImageDensity (fun o : (Σ a : {a // ¬grid a}, O a.val.1) => R o.1.val.1)
      (activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
        (layerSamplerDegree I n) grid (fun a => rows a.val.1) (ρ grid) center width)
    let outputResidue := fun (u : GridTuples) j => integerResidueMatrix
      (allocatedNonkernelJetMatrix B U basis S x u rows j v₀) modulus
    ‖actual - FiniteProbabilityWeights.complexMean gridLaw (fun u => ∫ a₀, ∫ z,
      (allocatedLongProfileDensity B U basis S x rows modulus (outputResidue u) ideal z : ℂ) *
        allocatedCoveredFixedTest B U basis S x u v₀ rows Q hb o bW d F a₀ z
      ∂reference ∂frozenSource)‖ ≤
      (2 * Real.exp (allocatedJetSupportLog (G := G) B α O P) + 1)^
        Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) *
        (Fintype.card {a // ¬grid a} * εcoef *
          (1 + (layerKernelIndexBound m Mk : ℝ) * Real.exp (allocatedDensityLog (G := G) B α O P) + εcoef)^
            Fintype.card {a // ¬grid a}) +
      allocatedAffineSourceReferenceError B U basis S α O (ρ grid) P η (fun _ => modulus) H ε mesh Cmask
 := by
  intro center width ideal outputResidue
  let f := fun (p : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n ×
      CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)
      (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S)) =>
    F (((allocatedCoefficientSplit B U basis S) p.1).1,
      euclideanCoefficientJetMap U (wholeRoot y) (wholeDirs y) rows
        (canonicalCoefficientDeckSample U bW basis hb o d (Nat.pos_of_ne_zero (NeZero.ne d)) p.1 p.2))
  have hf (y) : Integrable (fun p => f p y) ((source).prod (deck).toMeasure) :=
    allocatedProgressionCoveredIntegrand_integrable B U basis hR hσ S rows x Q hb o bW d F y hF hFbound
  apply containedSupportedProgressionLaw_integral_comparison B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell grid
    ((source).prod (deck).toMeasure) f hf
  intro u hu
  have heq := containedSupportedProgressionAxisLaw_eq_of_size B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus hm r₀ hcell
    (fun a => ¬grid a) hsize
  rw [heq]
  exact hs U basis hR hσ S hσsmall x u s hA hMk hi hP hMkP hRP hRi hσi hcount
    H step c hstep hH hsubset hdense modulus hm residue hsize hsmall hε hmesh
    selection hgood hq he hεcoef hεe hlarge hperiod v₀ hv₀ hmesh0 hmesh1 hscaleMesh hCmask (hmask u)
    Q hb o bW d F hF hFbound

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
universe uJ uQ
open MeasureTheory
open scoped BigOperators ContDiff NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Nonempty (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (hrows : ∀ j, Function.Injective (rows j)) (hcard : ∀ j a, (rows j a).card ≤ j.val + 1)

include hrows hcard in
theorem exists_early_allocated_affine_bounded_source
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (block : ∀ a : LayerSamplerAxis I n, O a.1 → B a)
    (hblock : ∀ a, Function.Injective (block a))
    {δ target maskLog F D : ℝ}
    (hdim : AllocatedComparisonDimensions (G := G) B α O D) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (htarget : 0 ≤ target) (hmaskLog : 0 ≤ maskLog) (hF : 0 ≤ F)
    (hδF : (δ / 2)⁻¹ ≤ Real.exp F) :
    let E := target + maskLog + 5
    let η := Real.exp (-E)
    let radiusLog := 2 * affineProfileInputEnvelope D (A : ℝ) (T : ℝ) E F + 2
    let toleranceLog := affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1) (A : ℝ) (T : ℝ) E F
    ∃ ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0,
      (∀ P, 0 < ρ P ∧ ρ P ≤ 1 ∧ Real.exp (-radiusLog) ≤ ρ P) ∧
      (∀ P, (ρ P : ℝ) = partitionedAffineSourceRadius (B := B)
        (O := fun a : {a // ¬P a} => O a.val.1) (α := α)
        (layerSamplerDegree I n) P A T (δ / 2) η) ∧
      ∃ t : ℝ, 0 < t ∧ ∃ htone : t ≤ 1,
        t⁻¹ ≤ Real.exp toleranceLog ∧
        t = allocatedAffineSourceTolerance (G := G) (O := O) (α := α) B A T (δ / 2) η ∧
        AllocatedAffineCoveredComparison.{uJ,uQ,_,_,_,_,_} (G := G) B rows δ η ρ t htone := by
  intro E η radiusLog toleranceLog
  have hη : 0 < η := Real.exp_pos _
  have hE : 0 ≤ E := by dsimp [E]; linarith
  have hηE : η⁻¹ ≤ Real.exp E := by
    dsimp [η]
    rw [← Real.exp_neg]
    simp only [neg_neg, le_refl]
  have hδhalf : δ / 2 ≤ 1 := by linarith
  obtain ⟨ρmin, hρmin, ρ, hρ, hρeq, t, ht, htone, hteq, hs⟩ :=
    exists_early_allocated_affine_covered_source.{uJ,uQ} (G := G) B rows hrows hcard
      ψ hψ hrange hzero hone A T hLip hTransition block hblock hδ hδone hη
  have hρpos (P) : 0 < ρ P := hρmin.trans_le (hρ P).1
  have hfloor := allocatedAffineSourceRadius_uniform_floor (O := O) (α := α)
    B A T (half_pos hδ) hδhalf hη hE hF hηE hδF ρ hρpos hρeq
  have htlog := allocatedAffineSourceTolerance_log_bound (G := G) (O := O) (α := α)
    B A T (half_pos hδ) hδhalf hη hE hF hηE hδF
  rw [← hteq] at htlog
  have hlogs := allocatedAffine_log_costs_le_envelope B A T hdim hE hF
  refine ⟨ρ, fun P => ⟨hρpos P, (hρ P).2,
    (Real.exp_le_exp.mpr (neg_le_neg hlogs.1)).trans (hfloor P)⟩,
    hρeq, t, ht, htone, ?_, hteq, hs⟩
  exact (Real.log_le_iff_le_exp (inv_pos.mpr ht)).mp (htlog.trans hlogs.2)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
universe uJ uQ
open MeasureTheory Module Submodule
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Nonempty (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (x : G → IntegerScalarCubeBox α S.value)
variable (s : ∀ j : Fin m, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
variable {Mk : ℕ} (hMk : 0 < Mk)
variable (hi : ∀ j : Fin m, fixedKernelInverseBound (O := O j)
  S.positive x (j.val + 1) (rows j) (s j) (hA j) (1 / (Mk : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMkP : (Mk : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "jetRows" => O
local notation "activeB" => (fun a : {a // ¬grid a} => B (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => degree (Subtype.val a))
local notation "L" => principalAxisLength (fun a => ¬grid a) (allocatedPrincipalSides B U basis S)
local notation "positiveLengths" => (fun j : Tuple => allocatedPrincipalSides_pos B U basis S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

variable (Q : Fin m → Type uQ) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (F : EuclideanJetLayers U O → ℂ)

local notation "source" => allocatedCoefficientSource B U basis hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U basis hR hσ S
local notation "reference" => allocatedLongJetReference B U basis S jetRows
variable (H₀ step₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH₀ : ∀ t, 0 < H₀ t)
variable (hsubset₀ : ∀ t, integerProgressionSupport (c₀ t) (step₀ t : ℤ) (H₀ t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (modulus : ℕ) (r₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod modulus)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H₀ hH₀).mass
  (Finset.univ.filter (fun y => principalResidueLabel modulus y = r₀)))
local notation "embed" => (fun j : Tuple => (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j) : PrincipalTupleIndex B (layerSamplerDegree I n)))
local notation "H" => (fun j : Tuple => H₀ (embed j))
local notation "step" => (fun j : Tuple => step₀ (embed j))
local notation "c" => (fun j : Tuple => c₀ (embed j))
local notation "hsubset" => (fun j : Tuple => hsubset₀ (embed j))
local notation "residue" => (fun j : Tuple => r₀ (embed j))
local notation "GridTuples" => PrincipalAxisTuples (α := α) grid (allocatedPrincipalSides B U basis S)
local notation "wholeLaw" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell
local notation "gridLaw" => containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell grid
local notation "wholeRoot" y => allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y
local notation "wholeDirs" y => allocatedPhysicalCubeDirections B U basis S x y
local notation "deck" => PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)
local notation "actual" => allocatedProgressionCoveredExpectation B U basis hR hσ S rows x Q hb o bW d (fun p => F (Prod.snd p))
  H₀ step₀ c₀ hH₀ hsubset₀ modulus r₀ hcell

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

include hR hσ hMk hi hP hMkP hRP hRi hσi hcount in
omit [∀ index, Nonempty (O index)] in
theorem allocatedAffineWholeProfile_comparison
    {δ η : ℝ} (ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0) (t : ℝ) (htone : t ≤ 1)
    (hs : AllocatedAffineCoveredComparison.{uJ, uQ, _, _, _, _, _} (G := G) B rows δ η ρ t htone)
    (hρ : 0 < ρ grid) (hρ1 : ρ grid ≤ 1)
    (hσsmall : ∀ j, σ j ≤ t)
    (hstep : ∀ j : Tuple, 0 < step j) (hH : ∀ j : Tuple, 2 ≤ H j)
    (hδ : 0 < δ)
    (hdense : ∀ j : Tuple, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (hm : 0 < modulus)
    (hsize : ∀ j : Tuple, (Fintype.card α + 1) * modulus ≤ H j)
    (hsmall : ∀ j : Tuple, scalarCubeGridBoundaryConstant α * ((modulus : ℝ) / H j) <
      volume.real (scalarCubeDomain α))
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j : Tuple, (step j : ℝ) / L j ≤ ε)
    (selection : α ↪ G)
    (hgood : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
    (hq : Fintype.card α ≤ m + 1)
    {e εcoef : ℝ} (he : 0 ≤ e) (hεcoef : 0 < εcoef) (hεe : εcoef⁻¹ ≤ Real.exp e)
    (hlarge : Real.exp (allocatedKernelReplacementLog (G := G) B α jetRows P e) ≤ S.value)
    (hperiod : ∀ j : Fin m, integerScalarLattice (O j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) (allocatedPrincipalSides B U basis S))
    (hv₀ : (containedProgressionResidueLaw activeB activeDegree L H step c positiveLengths
      (fun j : Tuple => hH₀ (embed j)) hsubset modulus hm residue hsize).weight v₀ ≠ 0)
    {mesh Cmask : ℝ} (hmesh0 : 0 ≤ mesh) (hmesh1 : mesh ≤ 1)
    (hscaleMesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh)
    (hCmask : 1 ≤ Cmask)
    (hmask : ∀ (u : GridTuples) j z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j
      modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v₀) modulus) z ∧ allocatedIntegerKernelMask B U basis S x rows j
      modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v₀) modulus) z ≤ Cmask)
    (T : Fin m → ℝ) (hT : ∀ j, partitionedIdealRadius α m + 1 ≤ T j)
    (hsource : ∀ j, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
        ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) ≤ T j)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (T j * R j)) ≤ 1 / 4)
    (hF : Measurable F) (hFbound : ∀ p, ‖F p‖ ≤ 1) :
    let center := principalProgressionSliceCenter (α := α) activeB activeDegree L c
    let width := principalProgressionSliceWidth (α := α) activeB activeDegree L H step
    let ideal := diagonalImageDensity (fun o : (Σ a : {a // ¬grid a}, O a.val.1) => R o.1.val.1)
      (activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
        (layerSamplerDegree I n) grid (fun a => rows a.val.1) (ρ grid) center width)
    let _ := fun (u : GridTuples) j => integerResidueMatrix
      (allocatedNonkernelJetMatrix B U basis S x u rows j v₀) modulus
    ‖actual - (∫ y, ((gridLaw).mean (fun u => allocatedWholeMaskedCoveredProfile
      B U basis hR hσ S x rows hb o bW d (principalAxisJoin grid u v₀) modulus ideal y) : ℂ) * F y
        ∂Measure.pi (fun j => Measure.pi (fun _ : O j => ν j)))‖ ≤
      (2 * Real.exp (allocatedJetSupportLog (G := G) B α O P) + 1)^
        Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) *
        (Fintype.card {a // ¬grid a} * εcoef *
          (1 + (layerKernelIndexBound m Mk : ℝ) * Real.exp (allocatedDensityLog (G := G) B α O P) + εcoef)^
            Fintype.card {a // ¬grid a}) +
      allocatedAffineSourceReferenceError B U basis S α O (ρ grid) P η (fun _ => modulus) H ε mesh Cmask
 := by
  intro center width ideal outputResidue
  have hw := principalProgressionSlice_parameters (α := α) activeB activeDegree
    L H step c positiveLengths hstep hH hδ hsubset hdense
  have ht := allocatedAffineCoveredProfile_mean_test_integral B U basis S rows x hR (ρ grid)
    center width hσ v₀ Q hb o bW d ν hρ hρ1 (fun i => (hw i).2.2) hRP hRi
    modulus gridLaw outputResidue hCmask hmask (fun j => (hσsmall j).trans htone)
    T hT hsource C hC hchart hbudget F hF hFbound
  have hc := allocatedAffineWholeCovered_comparison B U basis hR hσ S rows x s hA hMk hi
    hP hMkP hRP hRi hσi hcount Q hb o bW d (fun p => F (Prod.snd p))
    H₀ step₀ c₀ hH₀ hsubset₀ modulus r₀ hcell ρ t htone hs hσsmall hstep hH hδ hdense
    hm hsize hsmall hε hmesh selection hgood hq he hεcoef hεe hlarge hperiod v₀ hv₀
    hmesh0 hmesh1 hscaleMesh hCmask hmask (hF.comp measurable_snd) (fun p => hFbound p.2)
  change ‖actual - (gridLaw).complexMean (fun u => ∫ a₀, ∫ z,
    (allocatedLongProfileDensity B U basis S x rows modulus (outputResidue u) ideal z : ℂ) *
      allocatedCoveredFixedTest B U basis S x u v₀ rows Q hb o bW d (fun p => F (Prod.snd p)) a₀ z
        ∂reference ∂frozenSource)‖ ≤ _ at hc
  rw [ht] at hc
  simpa only [allocatedWholeMaskedCoveredProfile_join] using hc

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedAffineSourceAccuracy
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal

variable {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
theorem allocatedRowSlicedSiteRadius_buffer_le_exp (rowSets : Fin m → Finset (Finset α)) :
    2 * (allocatedRowSlicedSiteRadius rowSets : ℝ) ≤
      Real.exp (((m : ℝ) + 2) * Fintype.card α + m + 4) := by
  let A : ℝ := ((m : ℝ) + 2) * Fintype.card α + 3
  have hT : 0 ≤ partitionedIdealRadius α m + 1 := by
    have := partitionedIdealRadius_nonneg α m
    positivity
  have hr : (allocatedRowSlicedSiteRadius rowSets : ℝ) ≤ 1 + m * idealSiteBoxRadius α m := by
    change 1 + ∑ j : Fin m, (rowSets j).card * (partitionedIdealRadius α m + 1) ≤ _
    apply add_le_add_right
    calc
      _ ≤ ∑ _j : Fin m, idealSiteBoxRadius α m := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_right _ hT
        exact_mod_cast (Finset.card_le_univ (rowSets j)).trans_eq (Fintype.card_finset (α := α))
      _ = _ := by simp
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hone : 1 ≤ Real.exp A := Real.one_le_exp_iff.mpr hA
  calc
    _ ≤ 2 + m * (2 * idealSiteBoxRadius α m) := by nlinarith only [hr]
    _ ≤ 2 + m * Real.exp A := by
      gcongr
      exact idealSiteBoxRadius_buffer_le_exp α m
    _ ≤ ((m : ℝ) + 2) * Real.exp A := by nlinarith only [hone]
    _ ≤ Real.exp ((m : ℝ) + 1) * Real.exp A := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      simpa only [add_assoc, one_add_one_eq_two] using Real.add_one_le_exp ((m : ℝ) + 1)
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [A]; ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable (E : Fin m → Type*) [∀ j, Fintype (E j)]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "inverseNormalizer" => ((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹

variable (hR : ∀ j, 0 < R j) {Pnum : ℝ} (hPnum : 0 ≤ Pnum)
variable (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ Pnum) (hn : ∀ j, (n j : ℝ) ≤ Pnum)
variable (hcoeff : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
  (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ Pnum)
variable (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp Pnum)
variable (hV : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp Pnum)

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "outputs" => (Σ a : {a // ¬grid a}, rowTypes (Sigma.fst (Subtype.val a)))

include hR hPnum hI hn hcoeff hRi hV in
omit [DecidableEq α] in
theorem allocatedAffineSourceEarly_error_budget
    {Mk period : ℕ} {Pk Pper Prho target Op : ℝ}
    (hPk : 0 ≤ Pk) (hPper : 0 ≤ Pper) (hPrho : 0 ≤ Prho) (htarget : 0 ≤ target)
    (hMk : (Mk : ℝ) ≤ Real.exp Pk) (hperiod : (period : ℝ) ≤ Real.exp Pper)
    (ρ : ℝ≥0) (hρ : (ρ : ℝ)⁻¹ ≤ Real.exp Prho) :
    let F := (m * (2 : ℝ) ^ Fintype.card α) * (Pnum + 8) * (1 + 4 * Pnum) +
      Fintype.card (LayerSamplerAxis I n) * ((m * 2 ^ (m + 1) : ℕ) * Pk) +
      ∑ j, (Fintype.card (E j) : ℝ) * (Fintype.card (rowTypes j) * Pper)
    let Dout := (Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes a.1) : ℝ)
    let Dgrid := (Fintype.card (LayerSamplerAxis I n) : ℝ)
    let Pbox := ((m : ℝ) + 2) * Fintype.card α + m + 4
    let εgrid := Real.exp (-(Dout * Prho + (target + F) + 1))
    let Gcost := Dgrid * max Op 0
    let εlong := Real.exp (-(Gcost + (target + F) + 1))
    let Plong := Pbox + Prho + Gcost + (target + F) + 2
    0 < εgrid ∧ εgrid ≤ 1 ∧ εgrid⁻¹ = Real.exp (Dout * Prho + (target + F) + 1) ∧
      0 < εlong ∧ εlong ≤ 1 ∧ εlong⁻¹ ≤ Real.exp Plong ∧ 0 ≤ Plong ∧
      2 * (allocatedRowSlicedSiteRadius rowSets : ℝ) ≤ Real.exp Plong ∧
      (ρ : ℝ)⁻¹ ≤ Real.exp Plong ∧
      ‖inverseNormalizer‖ *
        ((layerKernelIndexBound m Mk : ℝ) ^ Fintype.card (LayerSamplerAxis I n) *
          coefficientDeckPeriodCap rowTypes E period) *
        ((ρ⁻¹ ^ Fintype.card outputs : ℝ≥0) * εgrid +
          εlong * ∏ _a : {a // grid a}, Real.exp Op) ≤ Real.exp (-target) := by
  intro F Dout Dgrid Pbox εgrid Gcost εlong Plong
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hbox : 0 ≤ Pbox := by dsimp only [Pbox]; positivity
  have hout : (Fintype.card outputs : ℝ) ≤ Dout := by
    apply Nat.cast_le.mpr
    apply Fintype.card_le_of_injective (fun a : outputs =>
      (⟨a.1.val, a.2⟩ : Σ a : LayerSamplerAxis I n, rowTypes a.1))
    rintro ⟨⟨a, ha⟩, x⟩ ⟨⟨b, hb⟩, y⟩ heq
    cases heq
    rfl
  have hg : (Fintype.card {a // grid a} : ℝ) ≤ Dgrid := by
    change (Fintype.card {a // grid a} : ℝ) ≤ (Fintype.card (LayerSamplerAxis I n) : ℝ)
    exact_mod_cast Fintype.card_subtype_le grid
  have hc0 : 0 ≤ ‖inverseNormalizer‖ *
      ((layerKernelIndexBound m Mk : ℝ) ^ Fintype.card (LayerSamplerAxis I n) *
        coefficientDeckPeriodCap rowTypes E period) :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
      (coefficientDeckPeriodCap_nonneg rowTypes E period))
  obtain ⟨hg0, hg1, hgi, hl0, hl1, hli, hp, hbp, hrp, herr⟩ :=
    affineSourceAccuracy_budget (ι := {a // grid a}) (κ := outputs)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hPrho hbox htarget hF hout hg ρ hρ hc0
      (allocatedSlicedSourceEarlyPrefactor_le_exp B U b S rowSets E hR hPnum hI hn hcoeff hRi hV hMk hperiod)
  exact ⟨hg0, hg1, hgi, hl0, hl1, hli, hp,
    (allocatedRowSlicedSiteRadius_buffer_le_exp rowSets).trans (Real.exp_le_exp.mpr hbp), hrp, herr⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedSupportedSlicedUniformPhysicalSource
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S
local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))

variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U b S j : ℤ))
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "gridLaw" => containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S) hH hsubset q r hcell grid
local notation "height" => (fun a : gridAxes => basisAxisScale (b (Sigma.fst (ig a))) (Sigma.snd (ig a)))

variable (x : G → IntegerScalarCubeBox α S.value)
variable (u₀ : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S))
variable (hu₀ : ((containedSupportedProgressionAxisLaw B (layerSamplerDegree I n) (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S) hH hsubset q r hcell (allocatedGridAxis (I := I) U b S.value))).weight u₀ ≠ 0)
variable (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)] (d : ℕ) [NeZero d]
variable (hperiod : ∀ j, integerScalarLattice ((fun j : Fin m => {t : Finset α // t ∈ rowSets j}) j) (q : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1) ((fun j => (Subtype.val : rowSets j → Finset α)) j)).mulVecLin.range)
local notation "root" u => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v₀)
local notation "dirs" u => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v₀)
local notation "residue" u:max => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v₀) q)

include hu₀ hperiod in

theorem allocatedSupportedSlicedDeck_density_constant
    (u : PrincipalAxisTuples (α := α) grid (allocatedPrincipalSides B U b S))
    (hu : (gridLaw).weight u ≠ 0) (z : ∀ j, rowTypes j → Q j → ZMod d) :
    coefficientDeckJetDensity (root u) (dirs u) rows d z =
      coefficientDeckJetDensity (root u₀) (dirs u₀) rows d z := by
  have he := allocatedSupportedSlicedDeck_law_constant B U b S x H step c hH hsubset q r hcell
    u u₀ hu hu₀ v₀ rows Q hperiod d
  unfold coefficientDeckJetDensity
  convert congrArg (fun p : PMF (∀ j, rowTypes j → Q j → ZMod d) =>
    (Fintype.card (∀ j, rowTypes j → Q j → ZMod d) : ℝ) * (p z).toReal) he using 1 <;> congr!

include hu₀ hperiod in

theorem allocatedSupportedSlicedCoveredFactor_mean
    (z : ∀ j, (I j → rowTypes j → ℝ) × (Fin (n j) → rowTypes j → ℤ))
    (deck : ∀ j, rowTypes j → Q j → ZMod d) :
    (gridLaw).mean (fun u => allocatedCoveredFixedFactor B U b hR hσ S x u v₀ rows Q d z deck) =
      allocatedSupportedSlicedFullGridDensity B U b hR hσ S rowSets H step c hH hsubset q r hcell x
        (fun a => coefficientJetAxisEquiv rowTypes I n z a.val) *
        coefficientDeckJetDensity (root u₀) (dirs u₀) rows d deck / coveredJetArrayScale (O := rowTypes) U := by
  have he : (gridLaw).mean (fun u => allocatedCoveredFixedFactor B U b hR hσ S x u v₀ rows Q d z deck) =
      (gridLaw).mean (fun u => allocatedGridJetDensity B U b hR hσ S x u v₀ rows
        (fun a => coefficientJetAxisEquiv rowTypes I n z a.val) *
        coefficientDeckJetDensity (root u₀) (dirs u₀) rows d deck / coveredJetArrayScale (O := rowTypes) U) := by
    apply FiniteProbabilityWeights.mean_congr_on_support
    intro u hu
    unfold allocatedCoveredFixedFactor
    rw [allocatedSupportedSlicedDeck_density_constant B U b S rowSets H step c hH hsubset q r hcell x u₀ hu₀ v₀ Q d hperiod u hu]
  rw [he]
  simp only [div_eq_mul_inv, FiniteProbabilityWeights.mean_mul_const]
  rw [allocatedSupportedSlicedFullGridDensity_mean B U b hR hσ S rowSets H step c hH hsubset q r hcell x v₀]

include hu₀ in

theorem allocatedSupportedSlicedLongProfile_constant
    (u : PrincipalAxisTuples (α := α) grid (allocatedPrincipalSides B U b S))
    (hu : (gridLaw).weight u ≠ 0)
    (f : ((Σ a : {a // ¬grid a}, rowTypes a.val.1) → ℝ) → ℝ)
    (z : AllocatedLongJetRows B U b S rowTypes) :
    allocatedLongProfileDensity B U b S x rows q (residue u) f z =
      allocatedLongProfileDensity B U b S x rows q (residue u₀) f z := by
  have he : (residue u) = (residue u₀) := by
    funext j
    exact allocatedSupportedSlicedNonkernel_residue_constant B U b S x H step c hH hsubset q r hcell
      u u₀ hu hu₀ v₀ rows j
  rw [he]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S
local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))

variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U b S j : ℤ))
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "gridLaw" => containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S) hH hsubset q r hcell grid
local notation "height" => (fun a : gridAxes => basisAxisScale (b (Sigma.fst (ig a))) (Sigma.snd (ig a)))

variable (x : G → IntegerScalarCubeBox α S.value)
variable (u₀ : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S))
variable (hu₀ : ((containedSupportedProgressionAxisLaw B (layerSamplerDegree I n) (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S) hH hsubset q r hcell (allocatedGridAxis (I := I) U b S.value))).weight u₀ ≠ 0)
variable (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)] (d : ℕ) [NeZero d]
variable (hperiod : ∀ j, integerScalarLattice ((fun j : Fin m => {t : Finset α // t ∈ rowSets j}) j) (q : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1) ((fun j => (Subtype.val : rowSets j → Finset α)) j)).mulVecLin.range)
local notation "root" u => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v₀)
local notation "dirs" u => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v₀)
local notation "residue" u:max => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v₀) q)

include hu₀ hperiod in

theorem allocatedSupportedSlicedMaskedCoveredFactor_mean
    (f : ((Σ a : {a // ¬grid a}, rowTypes a.val.1) → ℝ) → ℝ)
    (z : ∀ j, (I j → rowTypes j → ℝ) × (Fin (n j) → rowTypes j → ℤ))
    (deck : ∀ j, rowTypes j → Q j → ZMod d) :
    (gridLaw).mean (fun u => allocatedCoveredFixedFactor B U b hR hσ S x u v₀ rows Q d z deck *
      allocatedLongProfileDensity B U b S x rows q (residue u) f
        (fun a => coefficientJetAxisEquiv rowTypes I n z a.val)) =
    (allocatedSupportedSlicedFullGridDensity B U b hR hσ S rowSets H step c hH hsubset q r hcell x
        (fun a => coefficientJetAxisEquiv rowTypes I n z a.val) *
      coefficientDeckJetDensity (root u₀) (dirs u₀) rows d deck / coveredJetArrayScale (O := rowTypes) U) *
      allocatedLongProfileDensity B U b S x rows q (residue u₀) f
        (fun a => coefficientJetAxisEquiv rowTypes I n z a.val) := by
  have he : (gridLaw).mean (fun u => allocatedCoveredFixedFactor B U b hR hσ S x u v₀ rows Q d z deck *
      allocatedLongProfileDensity B U b S x rows q (residue u) f
        (fun a => coefficientJetAxisEquiv rowTypes I n z a.val)) =
    (gridLaw).mean (fun u => allocatedCoveredFixedFactor B U b hR hσ S x u v₀ rows Q d z deck *
      allocatedLongProfileDensity B U b S x rows q (residue u₀) f
        (fun a => coefficientJetAxisEquiv rowTypes I n z a.val)) := by
    apply FiniteProbabilityWeights.mean_congr_on_support
    intro u hu
    rw [allocatedSupportedSlicedLongProfile_constant B U b S rowSets H step c hH hsubset q r hcell x
      u₀ hu₀ v₀ u hu]
  rw [he, FiniteProbabilityWeights.mean_mul_const,
    allocatedSupportedSlicedCoveredFactor_mean B U b hR hσ S rowSets H step c hH hsubset q r hcell x
      u₀ hu₀ v₀ Q d hperiod]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S
local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))

variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U b S j : ℤ))
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "gridLaw" => containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S) hH hsubset q r hcell grid
local notation "height" => (fun a : gridAxes => basisAxisScale (b (Sigma.fst (ig a))) (Sigma.snd (ig a)))

variable (x : G → IntegerScalarCubeBox α S.value)
variable (u₀ : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S))
variable (hu₀ : ((containedSupportedProgressionAxisLaw B (layerSamplerDegree I n) (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S) hH hsubset q r hcell (allocatedGridAxis (I := I) U b S.value))).weight u₀ ≠ 0)
variable (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)] (d : ℕ) [NeZero d]
variable (hperiod : ∀ j, integerScalarLattice ((fun j : Fin m => {t : Finset α // t ∈ rowSets j}) j) (q : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1) ((fun j => (Subtype.val : rowSets j → Finset α)) j)).mulVecLin.range)
local notation "root" u => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v₀)
local notation "dirs" u => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v₀)
local notation "residue" u:max => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v₀) q)

variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "quarter" => (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "region" => mixedCoveredJetRegion (E := Q) U o b d quarter
local notation "y₀" => principalAxisJoin grid u₀ v₀
local notation "gridDensity" => allocatedSupportedSlicedFullGridDensity B U b hR hσ S rowSets H step c hH hsubset q r hcell x

include hu₀ hperiod in

theorem allocatedSupportedSlicedMaskedProfile_chart_mean
    (f : ((Σ a : {a // ¬grid a}, rowTypes a.val.1) → ℝ) → ℝ)
    (z : MixedCoveredJetSource I rowTypes Q n d) (hz : z ∈ region) :
    (gridLaw).mean (fun u => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d
      (principalAxisJoin grid u v₀) q f (chart z)) =
    gridDensity (allocatedFullGridRowsOfMixed B U b S rowSets z.1) *
      allocatedWholeMaskedGridlessProfile B U b S x y₀ rows hb o bW d q f (chart z) := by
  have hinj := mixedCoveredJetChart_injOn U o b hb bW d quarter
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
  simp only [allocatedWholeMaskedCoveredProfile, allocatedWholeMaskedGridlessProfile,
    principalAxisRestrict_join_left, principalAxisRestrict_join_right,
    allocatedCoveredProfileDensity, allocatedGridlessCoveredProfile,
    restrictedChartDensity_apply _ _ _ _ hinj hz, one_mul]
  have h := allocatedSupportedSlicedMaskedCoveredFactor_mean B U b hR hσ S rowSets
    H step c hH hsubset q r hcell x u₀ hu₀ v₀ Q d hperiod f z.1 z.2
  convert h using 1 <;> try rfl
  change gridDensity (fun a => coefficientJetAxisEquiv rowTypes I n z.1 a.val) *
    (coefficientDeckJetDensity (root u₀) (dirs u₀) rows d z.2 / coveredJetArrayScale (O := rowTypes) U *
      allocatedLongProfileDensity B U b S x rows q (residue u₀) f
        (fun a => coefficientJetAxisEquiv rowTypes I n z.1 a.val)) = _
  ring

include hu₀ in

theorem allocatedSupportedSliced_referenceCell_pos
    (hv₀ : ∀ j, IntegerScalarCube (principalAxisLength (fun a => ¬grid a)
      (allocatedPrincipalSides B U b S) j) (fun a => (v₀ j a : ℤ))) :
    0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
      (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)) := by
  have hu := containedSupportedProgressionAxisLaw_cube_support B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S)
    hH hsubset q r hcell grid u₀ hu₀
  exact principalResidueCell_pos_of_cube B (layerSamplerDegree I n) (allocatedPrincipalSides B U b S)
    (allocatedPrincipalSides_pos B U b S) q y₀
    (principalAxisJoin_cube B (layerSamplerDegree I n) (allocatedPrincipalSides B U b S) grid u₀ v₀ hu hv₀)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S
local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))

variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U b S j : ℤ))
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "gridLaw" => containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S) hH hsubset q r hcell grid
local notation "height" => (fun a : gridAxes => basisAxisScale (b (Sigma.fst (ig a))) (Sigma.snd (ig a)))

variable (x : G → IntegerScalarCubeBox α S.value)
variable (u₀ : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S))
variable (hu₀ : ((containedSupportedProgressionAxisLaw B (layerSamplerDegree I n) (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S) hH hsubset q r hcell (allocatedGridAxis (I := I) U b S.value))).weight u₀ ≠ 0)
variable (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)] (d : ℕ) [NeZero d]
variable (hperiod : ∀ j, integerScalarLattice ((fun j : Fin m => {t : Finset α // t ∈ rowSets j}) j) (q : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1) ((fun j => (Subtype.val : rowSets j → Finset α)) j)).mulVecLin.range)
local notation "root" u => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v₀)
local notation "dirs" u => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v₀)
local notation "residue" u:max => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v₀) q)

variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "quarter" => (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "region" => mixedCoveredJetRegion (E := Q) U o b d quarter
local notation "y₀" => principalAxisJoin grid u₀ v₀
local notation "gridDensity" => allocatedSupportedSlicedFullGridDensity B U b hR hσ S rowSets H step c hH hsubset q r hcell x

include hu₀ hperiod in

theorem allocatedSupportedSlicedProductProfile_chart_error
    (f : ((Σ a : {a // ¬grid a}, rowTypes a.val.1) → ℝ) → ℝ)
    (hfullcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
      (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
    (rad : ℝ≥0) (hrad : 0 < rad)
    (e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α)) {ε : ℝ}
    (z : MixedCoveredJetSource I rowTypes Q n d) (hz : z ∈ region)
    (he : ‖(allocatedFullGridNaturalVolume B U b S rowSets : ℂ) *
        (gridDensity (allocatedFullGridRowsOfMixed B U b S rowSets z.1) : ℂ) -
        allocatedFullGridSiteApproximation B U b S rowSets e
          (allocatedFullGridRowsOfMixed B U b S rowSets z.1)‖ ≤ ε) :
    ‖allocatedProductSiteCutoff B U b S rowSets o hb bW d rad hrad (chart z) *
      ((gridLaw).mean (fun u => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d
        (principalAxisJoin grid u v₀) q f (chart z)) : ℂ) -
      allocatedProductFullGridProfile B U b S rowSets d rad hrad x hb o bW q y₀ f hR hσ hfullcell e (chart z)‖ ≤
    ‖allocatedProductFullGridPrefactor B U b S rowSets d rad hrad x hb o bW q y₀ f (chart z)‖ * ε := by
  rw [allocatedSupportedSlicedMaskedProfile_chart_mean B U b hR hσ S rowSets
    H step c hH hsubset q r hcell x u₀ hu₀ v₀ Q d hperiod hb o bW f z hz,
    allocatedProductFullGridProfile_mixed B U b S rowSets d rad hrad x hb o bW q y₀ f hR hσ hfullcell e z hz,
    Complex.ofReal_mul]
  let N : ℂ := (allocatedFullGridNaturalVolume B U b S rowSets : ℂ)
  have hN : N ≠ 0 := Complex.ofReal_ne_zero.mpr (allocatedFullGridNaturalVolume_pos B U b hR S rowSets).ne'
  have heq :
      allocatedProductSiteCutoff B U b S rowSets o hb bW d rad hrad (chart z) *
        ((gridDensity (allocatedFullGridRowsOfMixed B U b S rowSets z.1) : ℂ) *
          (allocatedWholeMaskedGridlessProfile B U b S x y₀ rows hb o bW d q f (chart z) : ℂ)) -
        allocatedProductFullGridPrefactor B U b S rowSets d rad hrad x hb o bW q y₀ f (chart z) *
          allocatedFullGridSiteApproximation B U b S rowSets e (allocatedFullGridRowsOfMixed B U b S rowSets z.1) =
      allocatedProductFullGridPrefactor B U b S rowSets d rad hrad x hb o bW q y₀ f (chart z) *
        (N * (gridDensity (allocatedFullGridRowsOfMixed B U b S rowSets z.1) : ℂ) -
          allocatedFullGridSiteApproximation B U b S rowSets e (allocatedFullGridRowsOfMixed B U b S rowSets z.1)) := by
    unfold allocatedProductFullGridPrefactor
    change _ - _ * (1 / N * _) * _ = (_ * (1 / N * _)) * (N * _ - _)
    field_simp
  rw [heq, norm_mul]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

include hu₀ hperiod in

theorem allocatedSupportedSlicedProductProfile_error
    (f : ((Σ a : {a // ¬grid a}, rowTypes a.val.1) → ℝ) → ℝ)
    (hfullcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
      (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
    (rad : ℝ≥0) (hrad : 0 < rad)
    (e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α)) {ε : ℝ}
    (he : ∀ z : AllocatedFrozenJetRows B U b S rowTypes,
      ‖(allocatedFullGridNaturalVolume B U b S rowSets : ℂ) * (gridDensity z : ℂ) -
        allocatedFullGridSiteApproximation B U b S rowSets e z‖ ≤ ε)
    (y : EuclideanJetLayers U rowTypes) :
    ‖allocatedProductSiteCutoff B U b S rowSets o hb bW d rad hrad y *
      ((gridLaw).mean (fun u => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d
        (principalAxisJoin grid u v₀) q f y) : ℂ) -
      allocatedProductFullGridProfile B U b S rowSets d rad hrad x hb o bW q y₀ f hR hσ hfullcell e y‖ ≤
    ‖allocatedProductFullGridPrefactor B U b S rowSets d rad hrad x hb o bW q y₀ f y‖ * ε := by
  by_cases hy : y ∈ chart '' region
  · obtain ⟨z, hz, rfl⟩ := hy
    exact allocatedSupportedSlicedProductProfile_chart_error B U b hR hσ S rowSets H step c hH hsubset q r hcell
      x u₀ hu₀ v₀ Q d hperiod hb o bW f hfullcell rad hrad e z hz (he _)
  · have hzero (u) : allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d
        (principalAxisJoin grid u v₀) q f y = 0 := by
      unfold allocatedWholeMaskedCoveredProfile allocatedCoveredProfileDensity
      exact restrictedChartDensity_zero _ _ _ _ hy
    simp only [hzero, FiniteProbabilityWeights.mean_const, Complex.ofReal_zero, mul_zero,
      allocatedProductFullGridProfile_zero B U b S rowSets d rad hrad x hb o bW q y₀ f hR hσ hfullcell e y hy,
      allocatedProductFullGridPrefactor_zero B U b S rowSets d rad hrad x hb o bW q y₀ f y hy,
      sub_zero, norm_zero, zero_mul, le_refl]

include hu₀ hperiod in

theorem allocatedSupportedSlicedProductProfile_combined_error
    (f : ((Σ a : {a // ¬grid a}, rowTypes a.val.1) → ℝ) → ℝ)
    (hfullcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
      (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
    (rad : ℝ≥0) (hrad : 0 < rad)
    (e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α)) {ε η : ℝ}
    (he : ∀ z : AllocatedFrozenJetRows B U b S rowTypes,
      ‖(allocatedFullGridNaturalVolume B U b S rowSets : ℂ) * (gridDensity z : ℂ) -
        allocatedFullGridSiteApproximation B U b S rowSets e z‖ ≤ ε)
    {Nt V Cc Hs : gridAxes → ℝ} {L : ℝ≥0}
    (heb : ∀ a, (e a).Bounds (Nt a) (V a) (Cc a) L (Hs a))
    (F : EuclideanJetLayers U rowTypes → ℂ) (hη : 0 ≤ η)
    (hF : ∀ y, ‖allocatedProductFullGridPrefactor B U b S rowSets d rad hrad x hb o bW q y₀ f y - F y‖ ≤ η)
    (y : EuclideanJetLayers U rowTypes) :
    ‖allocatedProductSiteCutoff B U b S rowSets o hb bW d rad hrad y *
      ((gridLaw).mean (fun u => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d
        (principalAxisJoin grid u v₀) q f y) : ℂ) -
      F y * allocatedFullGridChartModel B U b S rowSets d hb o bW e y‖ ≤
    ‖allocatedProductFullGridPrefactor B U b S rowSets d rad hrad x hb o bW q y₀ f y‖ * ε + η * ∏ a, Cc a := by
  have hg := allocatedSupportedSlicedProductProfile_error B U b hR hσ S rowSets H step c hH hsubset q r hcell
    x u₀ hu₀ v₀ Q d hperiod hb o bW f hfullcell rad hrad e he y
  have hl := allocatedProductFullGridProfile_prefactor_error B U b S rowSets d rad hrad x hb o bW q y₀ f
    hR hσ hfullcell e heb F hη hF y
  have ht := dist_triangle
    (allocatedProductSiteCutoff B U b S rowSets o hb bW d rad hrad y *
      ((gridLaw).mean (fun u => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d
        (principalAxisJoin grid u v₀) q f y) : ℂ))
    (allocatedProductFullGridProfile B U b S rowSets d rad hrad x hb o bW q y₀ f hR hσ hfullcell e y)
    (F y * allocatedFullGridChartModel B U b S rowSets d hb o bW e y)
  simp only [dist_eq_norm] at ht
  exact ht.trans (add_le_add hg hl)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (rowSets : Fin m → Finset (Finset (Fin 1)))

local notation "rowTypes" => (fun j : Fin m => {t : Finset (Fin 1) // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset (Fin 1)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin 1) (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (r : ℝ≥0) (hr : 0 < r)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "mask" => allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period
local notation "residue" => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q)
local notation "inverseNormalizer" => ((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹

variable (hperiod : ∀ j, integerScalarLattice {t : Finset (Fin 1) // t ∈ rowSets j} (period : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1) (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))).mulVecLin.range)
variable {M : ℝ} (hM : 1 ≤ M)
variable (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x
  (fun j => (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))) j q
  (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
    (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
    (fun j => (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))) j
    (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask B U b S x
    (fun j => (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ M)

variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset (Fin 1)) *
  (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)

variable (hrows : ∀ j t, t ∈ rowSets j)
variable (hB : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, 4 ≤ Fintype.card (B a.val))
variable (lower width : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

variable (hσ : ∀ j, 0 < σ j)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U b S j : ℤ))
variable (label : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin 1) → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := Fin 1) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = label)))
local notation "gridLaw" => containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S) hH hsubset q label hcell grid
variable (hu₀ : (containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S) hH hsubset q label hcell
  (allocatedGridAxis (I := I) U b S.value)).weight (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀) ≠ 0)
variable (hmodulus : ∀ j, integerScalarLattice {t : Finset (Fin 1) // t ∈ rowSets j} (q : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1) (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))).mulVecLin.range)
variable (hy₀ : ∀ j, IntegerScalarCube (allocatedPrincipalSides B U b S j) (fun a => (y₀ j a : ℤ)))
local notation "gridAxes" => {a // grid a}
local notation "gridDensity" => allocatedSupportedSlicedFullGridDensity B U b hR hσ S rowSets H step c hH hsubset q label hcell x
local notation "ideal" => allocatedSlicedRowIdeal B U b S rowSets hR hrows hB lower width
local notation "prefactor" => allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀ ideal

include hperiod hM hm hR hC hchart hbudget hu₀ hmodulus hy₀ in
theorem exists_allocated_supported_sliced_ideal_model
    (e : gridAxes → ScalarSiteExpansion.{0,0} (Finset (Fin 1)))
    {εgrid : ℝ}
    (he : ∀ z : AllocatedFrozenJetRows B U b S rowTypes,
      ‖(allocatedFullGridNaturalVolume B U b S rowSets : ℂ) * (gridDensity z : ℂ) -
        allocatedFullGridSiteApproximation B U b S rowSets e z‖ ≤ εgrid)
    {Nt V Cc Hs : gridAxes → ℝ} {Lg : ℝ≥0}
    (heb : ∀ a, (e a).Bounds (Nt a) (V a) (Cc a) Lg (Hs a))
    (O : ℕ) (hO : Fintype.card (OneCubeActiveRow grid) ≤ O)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    {a δ P ε : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hP : 0 ≤ P)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (hε : 0 < ε) (hHP : (4 : ℝ) ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P) :
    let cutoffLip : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / 4
    let Q := slicedJointDensityLogBudget O m P + P
    let A := Real.exp ((2 * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8) + Q)
    let maskCap := M ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period
    ∃ k : ℕ, (k : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      (Fintype.card (Finset (Fin 1) × LayerSamplerAxis I n → Fin k) : ℝ) ≤
        Real.exp ((2 * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8)) ∧
      ∃ (a : (Finset (Fin 1) × LayerSamplerAxis I n → Fin k) → ℂ)
        (f : (Finset (Fin 1) × LayerSamplerAxis I n → Fin k) → Finset (Fin 1) → (LayerSamplerAxis I n → ℝ) → ℂ),
        (∑ i, ‖a i‖) ≤ A ∧
        (∀ i s v, ‖f i s v‖ ≤ 1) ∧
        (∀ i s, LipschitzWith (⟨Real.exp (Fintype.card (LayerSamplerAxis I n) + 6 * Q + 12), Real.exp_nonneg _⟩ + cutoffLip) (f i s)) ∧
        (∀ i s v, (∃ j, (4 : ℝ) < |v j|) → f i s v = 0) ∧
        (∑ label : Finset (Fin 1) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ i,
          ‖allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label i‖) ≤
          ‖inverseNormalizer‖ * ((Fintype.card ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)) : ℝ) ^ Fintype.card (Finset (Fin 1)) * maskCap * A) ∧
        (∀ label i s y,
          ‖allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label (f i s) y‖ ≤ 1) ∧
        (∀ label i s, Measurable (allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label (f i s))) ∧
        Measurable (allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f) ∧
        (∀ y : EuclideanJetLayers U rowTypes,
          ‖allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀
              (allocatedSlicedRowIdeal B U b S rowSets hR hrows hB lower width) y -
            allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f y‖ ≤
            ‖inverseNormalizer‖ * maskCap * ε) ∧
        ∀ y : EuclideanJetLayers U rowTypes,
          ‖cutoff y * ((gridLaw).mean (fun u => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d
              (principalAxisJoin grid u (principalAxisRestrict (fun a => ¬grid a) y₀)) q ideal y) : ℂ) -
            allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f y *
              allocatedFullGridChartModel B U b S rowSets d hb o bW e y‖ ≤
            ‖prefactor y‖ * εgrid + (‖inverseNormalizer‖ * maskCap * ε) * ∏ a, Cc a := by
  intro cutoffLip Q A maskCap
  obtain ⟨k, hk, hcard, a, f, ha', hf, hLf, hs, hc, hfn, hfm, hmeas, herr⟩ :=
    exists_allocated_global_masked_sliced_approximation B U b S rowSets x y₀ q d period r hr hb o bW
      hperiod hM hm hR C hC hchart hbudget hrows hB lower width O hO hwidth
      ha hδ hP haP hδP hprincipal hw hl hε hHP hεP
  refine ⟨k, hk, hcard, a, f, ha', hf, hLf, hs, hc, hfn, hfm, hmeas, herr, ?_⟩
  have hfullcell := principalResidueCell_pos_of_cube B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S) q y₀ hy₀
  have hjoin := principalAxisJoin_restrict grid y₀
  intro y
  have hfullcell' : 0 < (principalTupleWeights (α := Fin 1) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
      (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q
        (principalAxisJoin grid (principalAxisRestrict grid y₀) (principalAxisRestrict (fun a => ¬grid a) y₀)))) := by
    simpa only [hjoin] using hfullcell
  have hlong : ∀ y, ‖allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q
      (principalAxisJoin grid (principalAxisRestrict grid y₀) (principalAxisRestrict (fun a => ¬grid a) y₀)) ideal y -
      allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f y‖ ≤
        ‖inverseNormalizer‖ * maskCap * ε := by simpa only [hjoin] using herr
  have hη : 0 ≤ ‖inverseNormalizer‖ * maskCap * ε := by
    have hmask : 0 ≤ maskCap := mul_nonneg (pow_nonneg (zero_le_one.trans hM) _) (coefficientDeckPeriodCap_nonneg rowTypes E period)
    exact mul_nonneg (mul_nonneg (norm_nonneg _) hmask) hε.le
  have h := allocatedSupportedSlicedProductProfile_combined_error B U b hR hσ S rowSets H step c hH hsubset q label hcell
    x (principalAxisRestrict grid y₀) hu₀ (principalAxisRestrict (fun a => ¬grid a) y₀) E d hmodulus hb o bW
    ideal hfullcell' r hr e he heb
    (allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f) hη hlong y
  simpa only [hjoin] using h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (rowSets : Fin m → Finset (Finset (Fin 1)))

local notation "rowTypes" => (fun j : Fin m => {t : Finset (Fin 1) // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset (Fin 1)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin 1) (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (r : ℝ≥0) (hr : 0 < r)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "mask" => allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period
local notation "residue" => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q)
local notation "inverseNormalizer" => ((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹

variable (hperiod : ∀ j, integerScalarLattice {t : Finset (Fin 1) // t ∈ rowSets j} (period : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1) (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))).mulVecLin.range)
variable {M : ℝ} (hM : 1 ≤ M)
variable (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x
  (fun j => (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))) j q
  (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
    (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
    (fun j => (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))) j
    (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask B U b S x
    (fun j => (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ M)

variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset (Fin 1)) *
  (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)

variable (hrows : ∀ j t, t ∈ rowSets j)
variable (hB : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, 4 ≤ Fintype.card (B a.val))
variable (lower width : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

variable (hσ : ∀ j, 0 < σ j)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U b S j : ℤ))
variable (label : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin 1) → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := Fin 1) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = label)))
local notation "gridLaw" => containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S) hH hsubset q label hcell grid
variable (hu₀ : (containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S) hH hsubset q label hcell
  (allocatedGridAxis (I := I) U b S.value)).weight (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀) ≠ 0)
variable (hmodulus : ∀ j, integerScalarLattice {t : Finset (Fin 1) // t ∈ rowSets j} (q : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1) (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))).mulVecLin.range)
variable (hy₀ : ∀ j, IntegerScalarCube (allocatedPrincipalSides B U b S j) (fun a => (y₀ j a : ℤ)))
local notation "gridAxes" => {a // grid a}
local notation "gridDensity" => allocatedSupportedSlicedFullGridDensity B U b hR hσ S rowSets H step c hH hsubset q label hcell x
local notation "ideal" => allocatedSlicedRowIdeal B U b S rowSets hR hrows hB lower width
local notation "prefactor" => allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀ ideal

include hperiod hM hm hR hC hchart hbudget hu₀ hmodulus hy₀ in
theorem exists_allocated_supported_sliced_source_model
    (T : Fin m → ℝ) (hT : ∀ j, 0 ≤ T j) (h4 : ∀ j, 4 ≤ T j)
    (hsource : ∀ j, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
      ((2 : ℝ) ^ Fintype.card (Fin 1) * ((Fintype.card (Fin 1) : ℝ) + 1) ^ (j.val + 1)) ≤ T j)
    (hradius : ∀ j, (rowSets j).card * T j ≤ (r : ℝ)) (hσ1 : ∀ j, σ j ≤ 1)
    (e : gridAxes → ScalarSiteExpansion.{0,0} (Finset (Fin 1)))
    {εgrid : ℝ} (hεgrid : 0 ≤ εgrid)
    (he : ∀ z : AllocatedFrozenJetRows B U b S rowTypes,
      ‖(allocatedFullGridNaturalVolume B U b S rowSets : ℂ) * (gridDensity z : ℂ) -
        allocatedFullGridSiteApproximation B U b S rowSets e z‖ ≤ εgrid)
    {Nt V Cc Hs : gridAxes → ℝ} {Lg : ℝ≥0}
    (heb : ∀ a, (e a).Bounds (Nt a) (V a) (Cc a) Lg (Hs a))
    (O : ℕ) (hO : Fintype.card (OneCubeActiveRow grid) ≤ O)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    {a δ P ε : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hP : 0 ≤ P)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P)
    {Pcap : ℝ} (hPcap : 0 ≤ Pcap) (haPcap : a⁻¹ ≤ Real.exp Pcap) (hδPcap : δ⁻¹ ≤ Real.exp Pcap)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (hε : 0 < ε) (hHP : (4 : ℝ) ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P) :
    let cutoffLip : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / 4
    let Q := slicedJointDensityLogBudget O m P + P
    let A := Real.exp ((2 * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8) + Q)
    let maskCap := M ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period
    ∃ k : ℕ, (k : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      (Fintype.card (Finset (Fin 1) × LayerSamplerAxis I n → Fin k) : ℝ) ≤
        Real.exp ((2 * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8)) ∧
      ∃ (a : (Finset (Fin 1) × LayerSamplerAxis I n → Fin k) → ℂ)
        (f : (Finset (Fin 1) × LayerSamplerAxis I n → Fin k) → Finset (Fin 1) → (LayerSamplerAxis I n → ℝ) → ℂ),
        (∑ i, ‖a i‖) ≤ A ∧
        (∀ i s v, ‖f i s v‖ ≤ 1) ∧
        (∀ i s, LipschitzWith (⟨Real.exp (Fintype.card (LayerSamplerAxis I n) + 6 * Q + 12), Real.exp_nonneg _⟩ + cutoffLip) (f i s)) ∧
        (∀ i s v, (∃ j, (4 : ℝ) < |v j|) → f i s v = 0) ∧
        (∑ label : Finset (Fin 1) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ i,
          ‖allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label i‖) ≤
          ‖inverseNormalizer‖ * ((Fintype.card ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)) : ℝ) ^ Fintype.card (Finset (Fin 1)) * maskCap * A) ∧
        (∀ label i s y,
          ‖allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label (f i s) y‖ ≤ 1) ∧
        (∀ label i s, Measurable (allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label (f i s))) ∧
        Measurable (allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f) ∧
        (∀ y : EuclideanJetLayers U rowTypes,
          ‖allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀
              (allocatedSlicedRowIdeal B U b S rowSets hR hrows hB lower width) y -
            allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f y‖ ≤
            ‖inverseNormalizer‖ * maskCap * ε) ∧
        ∀ y : EuclideanJetLayers U rowTypes,
          ‖((gridLaw).mean (fun u => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d
              (principalAxisJoin grid u (principalAxisRestrict (fun a => ¬grid a) y₀)) q ideal y) : ℂ) -
            allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f y *
              allocatedFullGridChartModel B U b S rowSets d hb o bW e y‖ ≤
            ‖inverseNormalizer‖ * maskCap *
              (Real.exp (slicedJointDensityLogBudget O m Pcap) * εgrid + ε * ∏ a, Cc a) := by
  intro cutoffLip Q A maskCap
  obtain ⟨k, hk, hcard, a, f, ha', hf, hLf, hs, hc, hfn, hfm, hmeas, hlong, herr⟩ :=
    exists_allocated_supported_sliced_ideal_model B U b S rowSets x y₀ q d period r hr hb o bW
      hperiod hM hm hR C hC hchart hbudget hrows hB lower width hσ H step c hH hsubset label hcell
      hu₀ hmodulus hy₀ e he heb O hO hwidth ha hδ hP haP hδP hprincipal hw hl hε hHP hεP
  refine ⟨k, hk, hcard, a, f, ha', hf, hLf, hs, hc, hfn, hfm, hmeas, hlong, ?_⟩
  have hb0 (j : Fin m) : C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4 := by
    have hb := hbudget j
    have hcard : (Fintype.card (Finset (Fin 1)) : ℝ) = 2 := by norm_num
    rw [hcard] at hb
    have hn := Nat.cast_nonneg (α := ℝ) (rowSets j).card
    have hp : 0 ≤ C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) :=
      mul_nonneg (hC j) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hR j).le))
    nlinarith only [hb, hn, hp]
  intro y
  have hfix := allocatedSlicedRowIdeal_cutoff_fixes_mean B U b S rowSets o hb bW d r hr hR hσ T hT hsource hradius C hC hchart hb0
    hσ1 h4 hrows hB lower width hwidth ha hδ hprincipal hw hl x gridLaw
    (fun u => principalAxisJoin grid u (principalAxisRestrict (fun a => ¬grid a) y₀)) q y
  have h := herr y
  rw [hfix] at h
  have hc := allocatedSlicedProductPrefactor_cap B U b S rowSets x y₀ q d period r hr hb o bW
    hperiod hM hm hR C hC hchart hbudget hrows hB lower width O hO
    ha hδ hPcap haPcap hδPcap hprincipal hw hl y
  calc
    _ ≤ ‖prefactor y‖ * εgrid + (‖inverseNormalizer‖ * maskCap * ε) * ∏ a, Cc a := h
    _ ≤ (‖inverseNormalizer‖ * maskCap * Real.exp (slicedJointDensityLogBudget O m Pcap)) * εgrid +
        (‖inverseNormalizer‖ * maskCap * ε) * ∏ a, Cc a :=
      add_le_add (mul_le_mul_of_nonneg_right hc hεgrid) le_rfl
    _ = _ := by ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (rowSets : Fin m → Finset (Finset (Fin 1)))

local notation "rowTypes" => (fun j : Fin m => {t : Finset (Fin 1) // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset (Fin 1)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (r : ℝ≥0) (hr : 0 < r)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "inverseNormalizer" => ((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹

variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset (Fin 1)) *
  (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)

variable (hrows : ∀ j t, t ∈ rowSets j)
variable (hB : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, 4 ≤ Fintype.card (B a.val))
variable (lower width : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

variable (hσ : ∀ j, 0 < σ j)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U b S j : ℤ))
variable (label : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin 1) → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := Fin 1) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = label)))
local notation "gridLaw" => containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S) hH hsubset q label hcell grid
local notation "gridAxes" => {a // grid a}
local notation "ideal" => allocatedSlicedRowIdeal B U b S rowSets hR hrows hB lower width

include hR hC hchart hbudget in

theorem exists_allocated_supported_sliced_uniform_source_model
    (hq : 0 < q) {δg : ℝ} (hδg : 0 < δg)
    (hdenseg : ∀ tg, δg * allocatedPrincipalSides B U b S tg ≤ (H tg : ℝ))
    (Tg : ℕ) (hQTg : (((Fintype.card (Fin 1) + 1) * q : ℕ) : ℝ) / δg ≤ Tg)
    (hstep : ∀ tg, 0 < step tg)
    (Ag : ℝ≥0) (hAg : LipschitzWith Ag Real.smoothTransition) (Pg : ℝ) (hPg : 1 ≤ Pg)
    (hcP : scalarCubePrimitiveEnvelope Empty Ag 16 (128 * probabilityProfileLipschitz) 1 ≤ Pg)
    (hsP : scalarCubePrimitiveEnvelope (Fin 1) Ag 1 0 q ≤ Pg)
    (hstride : ∀ tg, ((step tg * q : ℕ) : ℝ) ≤ Pg)
    (hrowDegree : ∀ j tg, tg ∈ rowSets j → tg.card ≤ j.val + 1)
    (hBa : ∀ j i, positiveModerateSpectrumBlockCount j.val (rowSets j).card
      ((layerTailDegree m + 1) * (rowSets j).card) ≤ Fintype.card (B ⟨j,Sum.inr i⟩))
    (hBi : ∀ j i, uniformSpectrumBlockCount j.val (rowSets j).card
      ((j.val + 1) * (rowSets j).card) ≤ Fintype.card (B ⟨j,Sum.inr i⟩))
    {Dg vg wg tg pg Eg εgrid : ℝ}
    (hDg : 0 ≤ Dg) (hvg : 0 ≤ vg) (hwg : 0 ≤ wg) (htg : 0 ≤ tg) (hpg : 0 ≤ pg) (hEg : 0 ≤ Eg)
    (hcube : (Fintype.card (Fin 1) : ℝ) ≤ Dg) (hdegree : ∀ j : Fin m, ((j.val + 1 : ℕ) : ℝ) ≤ Dg)
    (hrowsD : ∀ j, ((rowSets j).card : ℝ) ≤ Dg)
    (htail : ((layerTailDegree m + 1 : ℕ) : ℝ) ≤ Dg)
    (hblocks : ∀ j i, (Fintype.card (B ⟨j, Sum.inr i⟩) : ℝ) ≤ Dg)
    (hRv : ∀ j, R j ≤ Real.exp vg) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp vg)
    (hδw : δg⁻¹ ≤ Real.exp wg) (hTg : (Tg : ℝ) ≤ Real.exp tg)
    (hcoeff : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ Real.exp vg)
    (hPp₀ : Pg ≤ Real.exp pg) (haxes : (Fintype.card gridAxes : ℝ) ≤ Dg)
    (hεgrid : 0 < εgrid) (hεgridEg : εgrid⁻¹ ≤ Real.exp Eg) (hσgrid : ∀ j, σ j ≤ 1)
    (T : Fin m → ℝ) (hT : ∀ j, 0 ≤ T j) (h4 : ∀ j, 4 ≤ T j)
    (hsource : ∀ j, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
      ((2 : ℝ) ^ Fintype.card (Fin 1) * ((Fintype.card (Fin 1) : ℝ) + 1) ^ (j.val + 1)) ≤ T j)
    (hradius : ∀ j, (rowSets j).card * T j ≤ (r : ℝ)) (hσ1 : ∀ j, σ j ≤ 1)
    (O : ℕ) (hO : Fintype.card (OneCubeActiveRow grid) ≤ O)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    {a δ P ε : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hP : 0 ≤ P)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P)
    {Pcap : ℝ} (hPcap : 0 ≤ Pcap) (haPcap : a⁻¹ ≤ Real.exp Pcap) (hδPcap : δ⁻¹ ≤ Real.exp Pcap)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (hε : 0 < ε) (hHP : (4 : ℝ) ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P) :
    let p := slicedGridGeometryLog Dg vg wg tg + pg
    let L := fun j : Fin m => fun e : ℝ => slicedGridSiteLog j.val (rowSets j).card
      ((layerTailDegree m + 1) * (rowSets j).card) ((j.val + 1) * (rowSets j).card) Dg p e
    let Cp := ∑ j, (L j 0 + Dg * (vg + 1))
    let Eg' := uniformProductAccuracyLog Dg Cp Eg + Dg * (vg + 1) + 1
    let Op := ∑ j, (siteExponentialOutputLog (Fintype.card (Finset (Fin 1))) (L j Eg') + (Dg + 1) * (vg + 1))
    ∃ e : gridAxes → ScalarSiteExpansion.{0,0} (Finset (Fin 1)),
      (∀ a, (e a).Bounds (Real.exp Op) (Real.exp Op) (Real.exp Op)
        ⟨Real.exp Op, Real.exp_nonneg _⟩ (Real.exp (slicedGridGeometryLog Dg vg wg tg + (Dg + vg + 8)))) ∧
      ∀ (x : G → IntegerScalarCubeBox (Fin 1) S.value)
        (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin 1) (allocatedPrincipalSides B U b S))
        (_hperiod : ∀ j, integerScalarLattice {t : Finset (Fin 1) // t ∈ rowSets j} (period : ℤ) ≤
          (scalarKernelIntegerJet x (j.val + 1) (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))).mulVecLin.range)
        {M : ℝ} (_hM : 1 ≤ M)
        (_hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x
          (fun j => (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))) j q
          (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
            (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
            (fun j => (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))) j
            (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
          allocatedIntegerKernelMask B U b S x
            (fun j => (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))) j q
            (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
              (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
              (fun j => (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))) j
              (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ M)

        (_hu₀ : (containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
          (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S) hH hsubset q label hcell
          (allocatedGridAxis (I := I) U b S.value)).weight (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀) ≠ 0)
        (_hmodulus : ∀ j, integerScalarLattice {t : Finset (Fin 1) // t ∈ rowSets j} (q : ℤ) ≤
          (scalarKernelIntegerJet x (j.val + 1) (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))).mulVecLin.range)
        (_hy₀ : ∀ j, IntegerScalarCube (allocatedPrincipalSides B U b S j) (fun a => (y₀ j a : ℤ))),
    let cutoffLip : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / 4
    let Q := slicedJointDensityLogBudget O m P + P
    let A := Real.exp ((2 * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8) + Q)
    let maskCap := M ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period
    ∃ k : ℕ, (k : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      (Fintype.card (Finset (Fin 1) × LayerSamplerAxis I n → Fin k) : ℝ) ≤
        Real.exp ((2 * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8)) ∧
      ∃ (a : (Finset (Fin 1) × LayerSamplerAxis I n → Fin k) → ℂ)
        (f : (Finset (Fin 1) × LayerSamplerAxis I n → Fin k) → Finset (Fin 1) → (LayerSamplerAxis I n → ℝ) → ℂ),
        (∑ i, ‖a i‖) ≤ A ∧
        (∀ i s v, ‖f i s v‖ ≤ 1) ∧
        (∀ i s, LipschitzWith (⟨Real.exp (Fintype.card (LayerSamplerAxis I n) + 6 * Q + 12), Real.exp_nonneg _⟩ + cutoffLip) (f i s)) ∧
        (∀ i s v, (∃ j, (4 : ℝ) < |v j|) → f i s v = 0) ∧
        (∑ label : Finset (Fin 1) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ i,
          ‖allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label i‖) ≤
          ‖inverseNormalizer‖ * ((Fintype.card ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)) : ℝ) ^ Fintype.card (Finset (Fin 1)) * maskCap * A) ∧
        (∀ label i s y,
          ‖allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label (f i s) y‖ ≤ 1) ∧
        (∀ label i s, Measurable (allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label (f i s))) ∧
        Measurable (allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f) ∧
        (∀ y : EuclideanJetLayers U rowTypes,
          ‖allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀
              (allocatedSlicedRowIdeal B U b S rowSets hR hrows hB lower width) y -
            allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f y‖ ≤
            ‖inverseNormalizer‖ * maskCap * ε) ∧
        (∀ y : EuclideanJetLayers U rowTypes,
          ‖((gridLaw).mean (fun u => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d
              (principalAxisJoin grid u (principalAxisRestrict (fun a => ¬grid a) y₀)) q ideal y) : ℂ) -
            allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f y *
              allocatedFullGridChartModel B U b S rowSets d hb o bW e y‖ ≤
            ‖inverseNormalizer‖ * maskCap *
              (Real.exp (slicedJointDensityLogBudget O m Pcap) * εgrid + ε * ∏ _a : gridAxes, Real.exp Op)) ∧
        ∀ (μ : Measure (EuclideanJetLayers U rowTypes)) [IsProbabilityMeasure μ]
          (φ : EuclideanJetLayers U rowTypes → ℂ), Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
          Integrable (fun y => ((gridLaw).mean (fun u => allocatedWholeMaskedCoveredProfile
            B U b hR hσ S x rows hb o bW d
              (principalAxisJoin grid u (principalAxisRestrict (fun a => ¬grid a) y₀)) q
                (allocatedSlicedRowIdeal B U b S rowSets hR hrows hB lower width) y) : ℂ)) μ ∧
          ‖(∫ y, ((gridLaw).mean (fun u => allocatedWholeMaskedCoveredProfile
              B U b hR hσ S x rows hb o bW d
                (principalAxisJoin grid u (principalAxisRestrict (fun a => ¬grid a) y₀)) q
                  (allocatedSlicedRowIdeal B U b S rowSets hR hrows hB lower width) y) : ℂ) * φ y ∂μ) -
            ∫ y, (allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f y *
              allocatedFullGridChartModel B U b S rowSets d hb o bW e y) * φ y ∂μ‖ ≤
            ‖inverseNormalizer‖ * maskCap *
              (Real.exp (slicedJointDensityLogBudget O m Pcap) * εgrid +
                ε * ∏ _a : gridAxes, Real.exp Op) := by
  intro p L Cp E' Op
  obtain ⟨e, heb, he⟩ := exists_allocatedSupportedSliced_full_grid_site_expansion B U b hR hσ S
    rowSets H step c hH hsubset q label hcell hq hδg hdenseg Tg hQTg hstep Ag hAg Pg hPg
    hcP hsP hstride hrowDegree hBa hBi hDg hvg hwg htg hpg hEg hcube hdegree hrowsD htail hblocks
    hRv hRi hδw hTg hcoeff hPp₀ haxes hεgrid hεgridEg hσgrid
  refine ⟨e, heb, ?_⟩
  intro x y₀ hperiod M hM hm hu₀ hmodulus hy₀
  obtain ⟨k, hk, hcard, a₀, f, ha₀, hf, hLf, hs, hc, hfn, hfm, hmeas, hlong, herr⟩ :=
    exists_allocated_supported_sliced_source_model B U b S rowSets x y₀ q d period r hr hb o bW
    hperiod hM hm hR C hC hchart hbudget hrows hB lower width hσ H step c hH hsubset label hcell
    hu₀ hmodulus hy₀ T hT h4 hsource hradius hσ1 e hεgrid.le (he x) heb
    O hO hwidth ha hδ hP haP hδP hPcap haPcap hδPcap hprincipal hw hl hε hHP hεP

  refine ⟨k, hk, hcard, a₀, f, ha₀, hf, hLf, hs, hc, hfn, hfm, hmeas, hlong, herr, ?_⟩
  intro μ hμ φ hφ hφb
  exact allocatedFiniteSourceModel_test_error B U b S rowSets x y₀ q d period r hr hb o bW μ
    a₀ f hLf hf e heb _
    (allocatedWholeMaskedSlicedProfile_mean_measurable B U b hR hσ S rowSets hrows x
      hb o bW d hB lower width gridLaw
        (fun u => principalAxisJoin grid u (principalAxisRestrict (fun a => ¬grid a) y₀)) q)
    herr φ hφ hφb

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

private theorem oneCubeAllRows (m : ℕ) :
    ∀ (j : Fin m) (t : Finset (Fin 1)), t ∈ boundedBooleanJetRows (Fin 1) (j.val + 1) := by
  intro j t
  rw [boundedBooleanJetRows_oneCube (j.val + 1) (by omega)]
  exact Finset.mem_univ t

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal
attribute [local instance] ScalarSiteExpansion.termFinite

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin 1) (Fin.val j + 1))

local notation "rowTypes" => (fun j : Fin m => {t : Finset (Fin 1) // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset (Fin 1)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (r : ℝ≥0) (hr : 0 < r)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "inverseNormalizer" => ((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹

variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j : Fin m, ((boundedBooleanJetRows (Fin 1) (j.val + 1)).card + 1 : ℝ) * (Fintype.card (Finset (Fin 1)) *
  (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)

variable (hB : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, 4 ≤ Fintype.card (B a.val))
variable (lower width : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

variable (hσ : ∀ j, 0 < σ j)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U b S j : ℤ))
variable (label : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin 1) → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := Fin 1) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = label)))
local notation "gridLaw" => containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S) hH hsubset q label hcell grid
local notation "gridAxes" => {a // grid a}
local notation "ideal" => allocatedSlicedRowIdeal B U b S rowSets hR (oneCubeAllRows m) hB lower width

include hR hC hchart hbudget in
theorem exists_allocated_supported_sliced_uniform_physical_source
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (Qgrid : ℝ≥0) (hQgrid : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a},
      8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
        (allocatedGridIntegerAxis B U b S a).1 (allocatedGridIntegerAxis B U b S a).2) : ℝ) + 1) ≤ Qgrid)
    (hq : 0 < q) {δg : ℝ} (hδg : 0 < δg)
    (hdenseg : ∀ tg, δg * allocatedPrincipalSides B U b S tg ≤ (H tg : ℝ))
    (Tg : ℕ) (hQTg : (((Fintype.card (Fin 1) + 1) * q : ℕ) : ℝ) / δg ≤ Tg)
    (hstep : ∀ tg, 0 < step tg)
    (Ag : ℝ≥0) (hAg : LipschitzWith Ag Real.smoothTransition) (Pg : ℝ) (hPg : 1 ≤ Pg)
    (hcP : scalarCubePrimitiveEnvelope Empty Ag 16 (128 * probabilityProfileLipschitz) 1 ≤ Pg)
    (hsP : scalarCubePrimitiveEnvelope (Fin 1) Ag 1 0 q ≤ Pg)
    (hstride : ∀ tg, ((step tg * q : ℕ) : ℝ) ≤ Pg)
    (hBa : ∀ j i, positiveModerateSpectrumBlockCount j.val (rowSets j).card
      ((layerTailDegree m + 1) * (rowSets j).card) ≤ Fintype.card (B ⟨j,Sum.inr i⟩))
    (hBi : ∀ j i, uniformSpectrumBlockCount j.val (rowSets j).card
      ((j.val + 1) * (rowSets j).card) ≤ Fintype.card (B ⟨j,Sum.inr i⟩))
    {Dg vg wg tg pg Eg εgrid : ℝ}
    (hDg : 0 ≤ Dg) (hvg : 0 ≤ vg) (hwg : 0 ≤ wg) (htg : 0 ≤ tg) (hpg : 0 ≤ pg) (hEg : 0 ≤ Eg)
    (hcube : (Fintype.card (Fin 1) : ℝ) ≤ Dg) (hdegree : ∀ j : Fin m, ((j.val + 1 : ℕ) : ℝ) ≤ Dg)
    (hrowsD : ∀ j, ((rowSets j).card : ℝ) ≤ Dg)
    (htail : ((layerTailDegree m + 1 : ℕ) : ℝ) ≤ Dg)
    (hblocks : ∀ j i, (Fintype.card (B ⟨j, Sum.inr i⟩) : ℝ) ≤ Dg)
    (hRv : ∀ j, R j ≤ Real.exp vg) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp vg)
    (hδw : δg⁻¹ ≤ Real.exp wg) (hTg : (Tg : ℝ) ≤ Real.exp tg)
    (hcoeff : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ Real.exp vg)
    (hPp₀ : Pg ≤ Real.exp pg) (haxes : (Fintype.card gridAxes : ℝ) ≤ Dg)
    (hεgrid : 0 < εgrid) (hεgridEg : εgrid⁻¹ ≤ Real.exp Eg) (hσgrid : ∀ j, σ j ≤ 1)
    (T : Fin m → ℝ) (hT : ∀ j, 0 ≤ T j) (h4 : ∀ j, 4 ≤ T j)
    (hsource : ∀ j, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
      ((2 : ℝ) ^ Fintype.card (Fin 1) * ((Fintype.card (Fin 1) : ℝ) + 1) ^ (j.val + 1)) ≤ T j)
    (hradius : ∀ j, (rowSets j).card * T j ≤ (r : ℝ)) (hσ1 : ∀ j, σ j ≤ 1)
    (O : ℕ) (hO : Fintype.card (OneCubeActiveRow grid) ≤ O)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    {a δ P ε : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hP : 0 ≤ P)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P)
    {Pcap : ℝ} (hPcap : 0 ≤ Pcap) (haPcap : a⁻¹ ≤ Real.exp Pcap) (hδPcap : δ⁻¹ ≤ Real.exp Pcap)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (hε : 0 < ε) (hHP : (4 : ℝ) ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P) :
    let p := slicedGridGeometryLog Dg vg wg tg + pg
    let L := fun j : Fin m => fun e : ℝ => slicedGridSiteLog j.val (rowSets j).card
      ((layerTailDegree m + 1) * (rowSets j).card) ((j.val + 1) * (rowSets j).card) Dg p e
    let Cp := ∑ j, (L j 0 + Dg * (vg + 1))
    let Eg' := uniformProductAccuracyLog Dg Cp Eg + Dg * (vg + 1) + 1
    let Op := ∑ j, (siteExponentialOutputLog (Fintype.card (Finset (Fin 1))) (L j Eg') + (Dg + 1) * (vg + 1))
    ∃ e : gridAxes → ScalarSiteExpansion.{0,0} (Finset (Fin 1)),
      (∀ a, (e a).Bounds (Real.exp Op) (Real.exp Op) (Real.exp Op)
        ⟨Real.exp Op, Real.exp_nonneg _⟩ (Real.exp (slicedGridGeometryLog Dg vg wg tg + (Dg + vg + 8)))) ∧
      ∀ (x : G → IntegerScalarCubeBox (Fin 1) S.value)
        (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin 1) (allocatedPrincipalSides B U b S))
        (d period : ℕ) [NeZero d] [NeZero period] (_hdiv : period ∣ d)
        (_hperiod : ∀ j, integerScalarLattice {t : Finset (Fin 1) // t ∈ rowSets j} (period : ℤ) ≤
          (scalarKernelIntegerJet x (j.val + 1) (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))).mulVecLin.range)
        {M : ℝ} (_hM : 1 ≤ M)
        (_hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x
          (fun j => (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))) j q
          (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
            (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
            (fun j => (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))) j
            (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
          allocatedIntegerKernelMask B U b S x
            (fun j => (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))) j q
            (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
              (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
              (fun j => (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))) j
              (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ M)

        (_hu₀ : (containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
          (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S) hH hsubset q label hcell
          (allocatedGridAxis (I := I) U b S.value)).weight (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀) ≠ 0)
        (_hmodulus : ∀ j, integerScalarLattice {t : Finset (Fin 1) // t ∈ rowSets j} (q : ℤ) ≤
          (scalarKernelIntegerJet x (j.val + 1) (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))).mulVecLin.range)
        (_hy₀ : ∀ j, IntegerScalarCube (allocatedPrincipalSides B U b S j) (fun a => (y₀ j a : ℤ))),
    let cutoffLip : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / 4
    let Q := slicedJointDensityLogBudget O m P + P
    let A := Real.exp ((2 * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8) + Q)
    let maskCap := M ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period
    ∃ k : ℕ, (k : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      (Fintype.card (Finset (Fin 1) × LayerSamplerAxis I n → Fin k) : ℝ) ≤
        Real.exp ((2 * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8)) ∧
      ∃ (a : (Finset (Fin 1) × LayerSamplerAxis I n → Fin k) → ℂ)
        (f : (Finset (Fin 1) × LayerSamplerAxis I n → Fin k) → Finset (Fin 1) → (LayerSamplerAxis I n → ℝ) → ℂ),
        (∑ i, ‖a i‖) ≤ A ∧
        (∀ i s v, ‖f i s v‖ ≤ 1) ∧
        (∀ i s, LipschitzWith (⟨Real.exp (Fintype.card (LayerSamplerAxis I n) + 6 * Q + 12), Real.exp_nonneg _⟩ + cutoffLip) (f i s)) ∧
        (∀ i s v, (∃ j, (4 : ℝ) < |v j|) → f i s v = 0) ∧
        (∑ label : Finset (Fin 1) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ i,
          ‖allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label i‖) ≤
          ‖inverseNormalizer‖ * ((Fintype.card ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)) : ℝ) ^ Fintype.card (Finset (Fin 1)) * maskCap * A) ∧
        (∀ label i s y,
          ‖allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label (f i s) y‖ ≤ 1) ∧
        (∀ label i s, Measurable (allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label (f i s))) ∧
        Measurable (allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f) ∧
        (∀ y : EuclideanJetLayers U rowTypes,
          ‖allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀
              (allocatedSlicedRowIdeal B U b S rowSets hR (oneCubeAllRows m) hB lower width) y -
            allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f y‖ ≤
            ‖inverseNormalizer‖ * maskCap * ε) ∧
        (∀ y : EuclideanJetLayers U rowTypes,
          ‖((gridLaw).mean (fun u => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d
              (principalAxisJoin grid u (principalAxisRestrict (fun a => ¬grid a) y₀)) q ideal y) : ℂ) -
            allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f y *
              allocatedFullGridChartModel B U b S rowSets d hb o bW e y‖ ≤
            ‖inverseNormalizer‖ * maskCap *
              (Real.exp (slicedJointDensityLogBudget O m Pcap) * εgrid + ε * ∏ _a : gridAxes, Real.exp Op)) ∧
        ∀ {X : Type*} (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
          (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
          (hm : ∀ j e, coefficients (poly j) e ∈ U j),
          let Lcoord : ℝ≥0 := K * ∑ j, Cforward j * Fintype.card (J j)
          let Llong : ℝ≥0 := (Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * r)) * Lcoord +
            max ((⟨Real.exp (Fintype.card (LayerSamplerAxis I n) + 6 * Q + 12), Real.exp_nonneg _⟩ + cutoffLip) * Lcoord * period) (4 * period)
          let Lprimitive : ℝ≥0 := ⟨Real.exp Op, Real.exp_nonneg Op⟩
          let Lgrid : ℝ≥0 := max ((((Fintype.card gridAxes : ℝ≥0) * Lprimitive) * Qgrid) *
            Lcoord * Lprimitive ^ Fintype.card gridAxes) (4 * Lprimitive ^ Fintype.card gridAxes)
          ∃ g : (Finset (Fin 1) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))) →
              (Finset (Fin 1) × LayerSamplerAxis I n → Fin k) → (∀ a, (e a).Term) → Finset (Fin 1) →
              (((JetAmbientIndex (fun _ : Fin m => Unit) J → UnitAddCircle) × ((Σ j, J j) → UnitAddCircle)) ×
                ((Σ j, J j) → UnitAddCircle)) → ℂ,
            (∀ label i kg t, LipschitzWith (Llong + Lgrid) (g label i kg t)) ∧
            (∀ label i kg t z, ‖g label i kg t z‖ ≤ 1) ∧
            AllocatedModelPhysicalExpansionIdentity B U b S x y₀ q d period r hr hb o bW e a f poly hm g := by
  intro p L Cp E' Op
  have hrowDegree : ∀ (j : Fin m) (tg : Finset (Fin 1)),
      tg ∈ boundedBooleanJetRows (Fin 1) (j.val + 1) → tg.card ≤ j.val + 1 := by
    intro j tg htg
    exact (mem_boundedBooleanJetRows (j.val + 1) tg).mp htg
  obtain ⟨e, heb, he⟩ := exists_allocatedSupportedSliced_full_grid_site_expansion B U b hR hσ S
    rowSets H step c hH hsubset q label hcell hq hδg hdenseg Tg hQTg hstep Ag hAg Pg hPg
    hcP hsP hstride hrowDegree hBa hBi hDg hvg hwg htg hpg hEg hcube hdegree hrowsD htail hblocks
    hRv hRi hδw hTg hcoeff hPp₀ haxes hεgrid hεgridEg hσgrid
  refine ⟨e, heb, ?_⟩
  intro x y₀ d period hd hper hdiv hperiod M hM hm hu₀ hmodulus hy₀
  obtain ⟨k, hk, hcard, a₀, f, ha₀, hf, hLf, hs, hc, hfn, hfm, hmeas, hlong, herr⟩ :=
    exists_allocated_supported_sliced_source_model B U b S rowSets x y₀ q d period r hr hb o bW
      hperiod hM hm hR C hC hchart hbudget (oneCubeAllRows m) hB lower width hσ H step c hH hsubset label hcell
      hu₀ hmodulus hy₀ T hT h4 hsource hradius hσ1 e hεgrid.le (he x) heb
      O hO hwidth ha hδ hP haP hδP hPcap haPcap hδPcap hprincipal hw hl hε hHP hεP
  refine ⟨k, hk, hcard, a₀, f, ha₀, hf, hLf, hs, hc, hfn, hfm, hmeas, hlong, herr, ?_⟩
  intro X poly hp hm
  exact exists_allocated_finite_model_uniform_physical_expansion B U b S x y₀ q d period r hr hb o bW e
    hdiv hR C hC hchart hbudget Cforward hforward K hK a₀ f hLf hf heb Qgrid hQgrid poly hp hm
    (period : ℝ≥0) ⟨Real.exp Op, Real.exp_nonneg Op⟩ le_rfl (fun _ => le_rfl)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedAffineFiniteModelL2
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
local notation "jets" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "input" => PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n)
  (α := α) (fun a => ¬grid a)
local notation "output" => (Σ a : {a // ¬grid a}, jets (Sigma.fst (Subtype.val a)))

theorem allocatedRowSlicedIdeal_measurable (hR : ∀ j, 0 < R j)
    (ρ : ℝ≥0) (hρ : 0 < ρ) (center width : input → ℝ) :
    Measurable (allocatedRowSlicedIdeal B U b S rowSets ρ center width) := by
  apply diagonalImageDensity_measurable (fun q : output => R q.1.val.1)
    (fun q : output => (hR q.1.val.1).ne')
  exact (activeAveragedSlicedProfileIdeal_spec (G := G) (B := B) (G × Option α)
    (layerSamplerDegree I n) grid (fun a => (Subtype.val : jets a.val.1 → Finset α))
    ρ hρ center width).2.1.continuous.measurable

theorem allocatedRowSlicedIdeal_coordinate_support (hR : ∀ j, 0 < R j)
    (ρ : ℝ≥0) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (center width : input → ℝ) (hw : ∀ i, |center i| + |width i| ≤ 1)
    (v : output → ℝ) (hv : allocatedRowSlicedIdeal B U b S rowSets ρ center width v ≠ 0)
    (a : {a // ¬grid a}) (t : jets a.val.1) :
    |v ⟨a, t⟩| ≤ (partitionedIdealRadius α m + 1) * R a.val.1 := by
  have hn : ‖fun q : output => v q / R q.1.val.1‖ ≤ partitionedIdealRadius α m + 1 := by
    by_contra hh
    apply hv
    unfold allocatedRowSlicedIdeal diagonalImageDensity
    rw [activeAveragedSlicedProfileIdeal_zero_outside (G := G) (B := B) (G × Option α)
      (layerSamplerDegree I n) grid (fun a => (Subtype.val : jets a.val.1 → Finset α))
      (fun a => Nat.succ_le_of_lt a.1.isLt) ρ hρ hρ1 center width hw _ (lt_of_not_ge hh), mul_zero]
  have hc := (norm_le_pi_norm (fun q : output => v q / R q.1.val.1) ⟨a, t⟩).trans hn
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hR a.val.1)] at hc
  exact (div_le_iff₀ (hR a.val.1)).mp hc

theorem allocatedRowSlicedIdeal_normalized_cap (hR : ∀ j, 0 < R j)
    (ρ : ℝ≥0) (hρ : 0 < ρ) (center width : input → ℝ)
    (z : AllocatedLongJetRows B U b S jets) :
    ‖((∏ q : output, R q.1.val.1 : ℝ) : ℂ) *
      (allocatedRowSlicedIdeal B U b S rowSets ρ center width
        (allocatedLongJetRealCoordinates B U b S z) : ℂ)‖ ≤
      (ρ⁻¹ ^ Fintype.card output : ℝ≥0) := by
  rw [← Complex.ofReal_mul, allocatedRowSlicedIdealCoordinates_density B U b S rowSets hR ρ center width]
  have hb := (activeAveragedSlicedProfileIdeal_spec (G := G) (B := B) (G × Option α)
    (layerSamplerDegree I n) grid (fun a => (Subtype.val : jets a.val.1 → Finset α)) ρ hρ center width).1
    (booleanSiteJets (fun a => (Subtype.val : jets a.val.1 → Finset α))
      (fun s a => allocatedRowIdealCoordinates B U b S rowSets z s a.val))
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r)

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))

variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (T : Fin m → ℝ) (hT : ∀ j, 0 ≤ T j)
variable (hsource : ∀ j, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
  ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) ≤ T j)
variable (hradius : ∀ j, (rowSets j).card * T j ≤ (r : ℝ))
variable (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)

include hT hsource hradius hC hchart hbudget in

theorem allocatedAffineRowIdeal_cutoff_fixes
    (hσ1 : ∀ j, σ j ≤ 1) (hTideal : ∀ j, partitionedIdealRadius α m + 1 ≤ T j)
    (ρ : ℝ≥0) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (center width : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n)
      (α := α) (fun a => ¬grid a) → ℝ)
    (hw : ∀ i, |center i| + |width i| ≤ 1)
    (x : G → IntegerScalarCubeBox α S.value)
    (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
    (q : ℕ) (y : EuclideanJetLayers U rowTypes) :
    allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr y *
      (allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y₀ q
        (allocatedRowSlicedIdeal B U b S rowSets ρ center width) y : ℂ) =
      (allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y₀ q
        (allocatedRowSlicedIdeal B U b S rowSets ρ center width) y : ℂ) := by
  apply allocatedProductSiteCutoff_fixes_source B U b S rowSets o hb bW d r hr hR hσ T hT hsource hradius C hC hchart hbudget hσ1 x y₀ q
  intro v hv a₀ t
  exact (allocatedRowSlicedIdeal_coordinate_support B U b S rowSets hR ρ hρ hρ1 center width hw v hv a₀ t).trans (mul_le_mul_of_nonneg_right (hTideal _) (hR _).le)

include hT hsource hradius hC hchart hbudget in

theorem allocatedAffineRowIdeal_cutoff_fixes_mean
    (hσ1 : ∀ j, σ j ≤ 1) (hTideal : ∀ j, partitionedIdealRadius α m + 1 ≤ T j)
    (ρ : ℝ≥0) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (center width : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n)
      (α := α) (fun a => ¬grid a) → ℝ)
    (hw : ∀ i, |center i| + |width i| ≤ 1)
    (x : G → IntegerScalarCubeBox α S.value)
    {Ω : Type*} [Fintype Ω] (weights : FiniteProbabilityWeights Ω)
    (tuples : Ω → PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
    (q : ℕ) (y : EuclideanJetLayers U rowTypes) :
    allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr y *
      ((weights).mean (fun u => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d (tuples u) q
        (allocatedRowSlicedIdeal B U b S rowSets ρ center width) y) : ℂ) =
      ((weights).mean (fun u => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d (tuples u) q
        (allocatedRowSlicedIdeal B U b S rowSets ρ center width) y) : ℂ) := by
  simp only [← weights.complexMean_ofReal]
  rw [← weights.complexMean_mul_left]
  apply congrArg weights.complexMean
  funext u
  exact allocatedAffineRowIdeal_cutoff_fixes B U b S rowSets o hb bW d r hr hR hσ T hT hsource hradius C hC hchart hbudget
    hσ1 hTideal ρ hρ hρ1 center width hw x (tuples u) q y

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (r : ℝ≥0) (hr : 0 < r)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "mask" => allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period
local notation "residue" => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q)
local notation "inverseNormalizer" => ((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹

variable (hperiod : ∀ j, integerScalarLattice {t : Finset α // t ∈ rowSets j} (period : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1) (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)).mulVecLin.range)
variable {M : ℝ} (hM : 1 ≤ M)
variable (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x
  (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j q
  (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
    (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
    (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j
    (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask B U b S x
    (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ M)

variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset α) *
  (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)

include hperiod hM hm hR hC hchart hbudget in

theorem allocatedAffineProductPrefactor_cap
    (ρ : ℝ≥0) (hρ : 0 < ρ)
    (center width : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n)
      (α := α) (fun a => ¬grid a) → ℝ)
    (y : EuclideanJetLayers U rowTypes) :
    ‖allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀
        (allocatedRowSlicedIdeal B U b S rowSets ρ center width) y‖ ≤
      ‖inverseNormalizer‖ * (M ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period) *
        (ρ⁻¹ ^ Fintype.card (Σ a : {a // ¬grid a}, rowTypes a.val.1) : ℝ≥0) := by
  let aa : Empty → ℂ := fun i => i.elim
  let ff : Empty → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ := fun i => i.elim
  have herr (v : AllocatedLongJetRows B U b S rowTypes) :
      ‖((∏ q : (Σ a : {a // ¬grid a}, rowTypes a.val.1), R q.1.val.1 : ℝ) : ℂ) *
          (allocatedRowSlicedIdeal B U b S rowSets ρ center width
            (allocatedLongJetRealCoordinates B U b S v) : ℂ) -
        ∑ k, aa k * ∏ s, ff k s (allocatedRowIdealCoordinates B U b S rowSets v s)‖ ≤
      (ρ⁻¹ ^ Fintype.card (Σ a : {a // ¬grid a}, rowTypes a.val.1) : ℝ≥0) := by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    exact allocatedRowSlicedIdeal_normalized_cap B U b S rowSets hR ρ hρ center width _
  have he := allocatedProductChartDensityApproximation_error B U b S rowSets x y₀ q d period r hr hb o bW
    hperiod hM hm hR C hC hchart hbudget aa ff
    (allocatedRowSlicedIdeal B U b S rowSets ρ center width)
    (NNReal.coe_nonneg _) herr y
  simpa only [allocatedProductChartIdealApproximation, Finset.univ_eq_empty, Finset.sum_empty,
    Finset.sum_const_zero, sub_zero] using he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
universe uJ uQ
open MeasureTheory Module Submodule
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable [∀ j, Nonempty (rowSets j)]
local notation "selectedRows" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))
variable (x : G → IntegerScalarCubeBox α S.value)
variable (s : ∀ j : Fin m, ↥(rowSets j) ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (Subtype.val : rowSets j → Finset α)).submatrix id (s j)).det ≠ 0)
variable {Mk : ℕ} (hMk : 0 < Mk)
variable (hi : ∀ j : Fin m, fixedKernelInverseBound (O := ↥(rowSets j))
  S.positive x (j.val + 1) (Subtype.val : rowSets j → Finset α) (s j) (hA j) (1 / (Mk : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMkP : (Mk : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "jetRows" => selectedRows
local notation "activeB" => (fun a : {a // ¬grid a} => B (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => degree (Subtype.val a))
local notation "L" => principalAxisLength (fun a => ¬grid a) (allocatedPrincipalSides B U basis S)
local notation "positiveLengths" => (fun j : Tuple => allocatedPrincipalSides_pos B U basis S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

variable (Q : Fin m → Type uQ) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (F : EuclideanJetLayers U (fun j => ↥(rowSets j)) → ℂ)

local notation "source" => allocatedCoefficientSource B U basis hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U basis hR hσ S
local notation "reference" => allocatedLongJetReference B U basis S jetRows
variable (H₀ step₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH₀ : ∀ t, 0 < H₀ t)
variable (hsubset₀ : ∀ t, integerProgressionSupport (c₀ t) (step₀ t : ℤ) (H₀ t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (modulus : ℕ) (r₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod modulus)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H₀ hH₀).mass
  (Finset.univ.filter (fun y => principalResidueLabel modulus y = r₀)))
local notation "embed" => (fun j : Tuple => (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j) : PrincipalTupleIndex B (layerSamplerDegree I n)))
local notation "H" => (fun j : Tuple => H₀ (embed j))
local notation "step" => (fun j : Tuple => step₀ (embed j))
local notation "c" => (fun j : Tuple => c₀ (embed j))
local notation "hsubset" => (fun j : Tuple => hsubset₀ (embed j))
local notation "residue" => (fun j : Tuple => r₀ (embed j))
local notation "GridTuples" => PrincipalAxisTuples (α := α) grid (allocatedPrincipalSides B U basis S)
local notation "wholeLaw" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell
local notation "gridLaw" => containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell grid
local notation "wholeRoot" y => allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y
local notation "wholeDirs" y => allocatedPhysicalCubeDirections B U basis S x y
local notation "deck" => PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)
local notation "actual" => allocatedProgressionCoveredExpectation B U basis hR hσ S rows x Q hb o bW d (fun p => F (Prod.snd p))
  H₀ step₀ c₀ hH₀ hsubset₀ modulus r₀ hcell

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

include hR hσ hMk hi hP hMkP hRP hRi hσi hcount in
omit [∀ j, Nonempty (rowSets j)] in
theorem allocatedAffineFiniteModel_comparison
    {δ η : ℝ} (ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0) (t : ℝ) (htone : t ≤ 1)
    (hs : AllocatedAffineCoveredComparison.{uJ, uQ, _, _, _, _, _} (G := G) B rows δ η ρ t htone)
    (hρ : 0 < ρ grid) (hρ1 : ρ grid ≤ 1)
    (hσsmall : ∀ j, σ j ≤ t)
    (hstep : ∀ j : Tuple, 0 < step j) (hH : ∀ j : Tuple, 2 ≤ H j)
    (hδ : 0 < δ)
    (hdense : ∀ j : Tuple, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (hm : 0 < modulus)
    (hsize : ∀ j : Tuple, (Fintype.card α + 1) * modulus ≤ H j)
    (hsmall : ∀ j : Tuple, scalarCubeGridBoundaryConstant α * ((modulus : ℝ) / H j) <
      volume.real (scalarCubeDomain α))
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j : Tuple, (step j : ℝ) / L j ≤ ε)
    (selection : α ↪ G)
    (hgood : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
    (hq : Fintype.card α ≤ m + 1)
    {e εcoef : ℝ} (he : 0 ≤ e) (hεcoef : 0 < εcoef) (hεe : εcoef⁻¹ ≤ Real.exp e)
    (hlarge : Real.exp (allocatedKernelReplacementLog (G := G) B α jetRows P e) ≤ S.value)
    (hperiod : ∀ j : Fin m, integerScalarLattice (selectedRows j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) (allocatedPrincipalSides B U basis S))
    (hv₀ : (containedProgressionResidueLaw activeB activeDegree L H step c positiveLengths
      (fun j : Tuple => hH₀ (embed j)) hsubset modulus hm residue hsize).weight v₀ ≠ 0)
    {mesh Cmask : ℝ} (hmesh0 : 0 ≤ mesh) (hmesh1 : mesh ≤ 1)
    (hscaleMesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh)
    (hCmask : 1 ≤ Cmask)
    (hmask : ∀ (u : GridTuples) j z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j
      modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v₀) modulus) z ∧ allocatedIntegerKernelMask B U basis S x rows j
      modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v₀) modulus) z ≤ Cmask)
    (T : Fin m → ℝ) (hT : ∀ j, partitionedIdealRadius α m + 1 ≤ T j)
    (hsource : ∀ j, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
        ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) ≤ T j)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (T j * R j)) ≤ 1 / 4)
    (hF : Measurable F) (hFbound : ∀ p, ‖F p‖ ≤ 1) :
    let center := principalProgressionSliceCenter (α := α) activeB activeDegree L c
    let width := principalProgressionSliceWidth (α := α) activeB activeDegree L H step
    let ideal := diagonalImageDensity (fun o : (Σ a : {a // ¬grid a}, selectedRows a.val.1) => R o.1.val.1)
      (activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
        (layerSamplerDegree I n) grid (fun a => rows a.val.1) (ρ grid) center width)
    let _outputResidue := fun (u : GridTuples) j => integerResidueMatrix
      (allocatedNonkernelJetMatrix B U basis S x u rows j v₀) modulus
    ∀ (period : ℕ) [NeZero period] (r : ℝ≥0) (hr : 0 < r)
      (u₀ : GridTuples) {Kmodel : Type*} [Fintype Kmodel]
      (am : Kmodel → ℂ) (fm : Kmodel → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
      {Lm : ℝ≥0} (_hLm : ∀ k t, LipschitzWith Lm (fm k t)) (_hfm : ∀ k t z, ‖fm k t z‖ ≤ 1)
      (eg : {a // grid a} → ScalarSiteExpansion (Finset α))
      {Nt V Cc Hs : {a // grid a} → ℝ} {Lg : ℝ≥0}
      (_heg : ∀ a, (eg a).Bounds (Nt a) (V a) (Cc a) Lg (Hs a)) {εmodel : ℝ},
      (∀ y : EuclideanJetLayers U selectedRows,
        ‖((gridLaw).mean (fun u => allocatedWholeMaskedCoveredProfile B U basis hR hσ S x rows
          hb o bW d (principalAxisJoin grid u v₀) modulus ideal y) : ℂ) -
          (allocatedProductChartIdealApproximation B U basis S rowSets x (principalAxisJoin grid u₀ v₀)
            modulus d period r hr hb o bW am fm y *
            allocatedFullGridChartModel B U basis S rowSets d hb o bW eg y)‖ ≤ εmodel) →
      ‖actual - ∫ y, (allocatedProductChartIdealApproximation B U basis S rowSets x
        (principalAxisJoin grid u₀ v₀) modulus d period r hr hb o bW am fm y *
        allocatedFullGridChartModel B U basis S rowSets d hb o bW eg y) * F y
        ∂Measure.pi (fun j => Measure.pi (fun _ : rowSets j => ν j))‖ ≤
      (2 * Real.exp (allocatedJetSupportLog (G := G) B α selectedRows P) + 1)^
        Fintype.card (Σ a : LayerSamplerAxis I n, selectedRows a.1) *
        (Fintype.card {a // ¬grid a} * εcoef *
          (1 + (layerKernelIndexBound m Mk : ℝ) * Real.exp (allocatedDensityLog (G := G) B α selectedRows P) + εcoef)^
            Fintype.card {a // ¬grid a}) +
      allocatedAffineSourceReferenceError B U basis S α selectedRows (ρ grid) P η (fun _ => modulus) H ε mesh Cmask + εmodel
 := by
  intro center width ideal outputResidue period hperiodNZ r hr u₀ Kmodel hKmodel am fm Lm hLm hfm eg Nt V Cc Hs Lg heg εmodel happrox
  have hc := allocatedAffineWholeProfile_comparison B U basis hR hσ S rows x s hA hMk hi
    hP hMkP hRP hRi hσi hcount Q hb o bW d F H₀ step₀ c₀ hH₀ hsubset₀ modulus r₀ hcell ν
    ρ t htone hs hρ hρ1 hσsmall hstep hH hδ hdense hm hsize hsmall hε hmesh
    selection hgood hq he hεcoef hεe hlarge hperiod v₀ hv₀ hmesh0 hmesh1 hscaleMesh hCmask hmask
    T hT hsource C hC hchart hbudget hF hFbound
  have hs' := allocatedWholeMaskedCoveredProfile_mean_measurable B U basis hR hσ S x rows hb o bW d
    gridLaw (fun u => principalAxisJoin grid u v₀) modulus ideal
    (allocatedRowSlicedIdeal_measurable B U basis S rowSets hR (ρ grid) hρ center width)
  have ht := allocatedFiniteSourceModel_test_error B U basis S rowSets x (principalAxisJoin grid u₀ v₀)
    modulus d period r hr hb o bW (Measure.pi (fun j => Measure.pi (fun _ : rowSets j => ν j)))
    am fm hLm hfm eg heg _ hs' happrox F hF hFbound
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hc ht.2)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
universe uJ uQ
open MeasureTheory Module Submodule
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable [∀ j, Nonempty (rowSets j)]
local notation "selectedRows" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))
variable (x : G → IntegerScalarCubeBox α S.value)
variable (s : ∀ j : Fin m, ↥(rowSets j) ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (Subtype.val : rowSets j → Finset α)).submatrix id (s j)).det ≠ 0)
variable {Mk : ℕ} (hMk : 0 < Mk)
variable (hi : ∀ j : Fin m, fixedKernelInverseBound (O := ↥(rowSets j))
  S.positive x (j.val + 1) (Subtype.val : rowSets j → Finset α) (s j) (hA j) (1 / (Mk : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMkP : (Mk : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "jetRows" => selectedRows
local notation "activeB" => (fun a : {a // ¬grid a} => B (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => degree (Subtype.val a))
local notation "L" => principalAxisLength (fun a => ¬grid a) (allocatedPrincipalSides B U basis S)
local notation "positiveLengths" => (fun j : Tuple => allocatedPrincipalSides_pos B U basis S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

variable (Q : Fin m → Type uQ) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "source" => allocatedCoefficientSource B U basis hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U basis hR hσ S
local notation "reference" => allocatedLongJetReference B U basis S jetRows
variable (H₀ step₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH₀ : ∀ t, 0 < H₀ t)
variable (hsubset₀ : ∀ t, integerProgressionSupport (c₀ t) (step₀ t : ℤ) (H₀ t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (modulus : ℕ) (r₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod modulus)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H₀ hH₀).mass
  (Finset.univ.filter (fun y => principalResidueLabel modulus y = r₀)))
local notation "embed" => (fun j : Tuple => (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j) : PrincipalTupleIndex B (layerSamplerDegree I n)))
local notation "H" => (fun j : Tuple => H₀ (embed j))
local notation "step" => (fun j : Tuple => step₀ (embed j))
local notation "c" => (fun j : Tuple => c₀ (embed j))
local notation "hsubset" => (fun j : Tuple => hsubset₀ (embed j))
local notation "residue" => (fun j : Tuple => r₀ (embed j))
local notation "GridTuples" => PrincipalAxisTuples (α := α) grid (allocatedPrincipalSides B U basis S)
local notation "wholeLaw" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell
local notation "gridLaw" => containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell grid
local notation "wholeRoot" y => allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y
local notation "wholeDirs" y => allocatedPhysicalCubeDirections B U basis S x y
local notation "deck" => PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
local notation "ξ" => Measure.pi (fun j => Measure.pi (fun _ : rowSets j => ν j))
local notation "density" => allocatedCoefficientDensity B U basis hb o hR hσ S
local notation "cover" => quotientIntegerCover (coefficientIntegerLattice (K := LayerSamplerVariables G I n B) U) d

include hR hσ hMk hi hP hMkP hRP hRi hσi hcount in
omit [∀ j, Nonempty (rowSets j)] in
theorem allocatedAffineFiniteModel_l1
    (g : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S) →
  EuclideanJetLayers U selectedRows → ℝ)
    (hgm : ∀ y, Measurable (g y)) (hg0 : ∀ y z, 0 ≤ g y z)
    (hgi : ∀ y, Integrable (g y) ξ)
    (hglaw : ∀ y, (realDensityMeasure μ (fun z => density (cover z))).map
  (euclideanCoefficientJetMap U (wholeRoot y) (wholeDirs y) rows) = realDensityMeasure ξ (g y))
    {δ η : ℝ} (ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0) (t : ℝ) (htone : t ≤ 1)
    (hs : AllocatedAffineCoveredComparison.{uJ, uQ, _, _, _, _, _} (G := G) B rows δ η ρ t htone)
    (hρ : 0 < ρ grid) (hρ1 : ρ grid ≤ 1)
    (hσsmall : ∀ j, σ j ≤ t)
    (hstep : ∀ j : Tuple, 0 < step j) (hH : ∀ j : Tuple, 2 ≤ H j)
    (hδ : 0 < δ)
    (hdense : ∀ j : Tuple, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (hm : 0 < modulus)
    (hsize : ∀ j : Tuple, (Fintype.card α + 1) * modulus ≤ H j)
    (hsmall : ∀ j : Tuple, scalarCubeGridBoundaryConstant α * ((modulus : ℝ) / H j) <
      volume.real (scalarCubeDomain α))
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j : Tuple, (step j : ℝ) / L j ≤ ε)
    (selection : α ↪ G)
    (hgood : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
    (hq : Fintype.card α ≤ m + 1)
    {e εcoef : ℝ} (he : 0 ≤ e) (hεcoef : 0 < εcoef) (hεe : εcoef⁻¹ ≤ Real.exp e)
    (hlarge : Real.exp (allocatedKernelReplacementLog (G := G) B α jetRows P e) ≤ S.value)
    (hperiod : ∀ j : Fin m, integerScalarLattice (selectedRows j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) (allocatedPrincipalSides B U basis S))
    (hv₀ : (containedProgressionResidueLaw activeB activeDegree L H step c positiveLengths
      (fun j : Tuple => hH₀ (embed j)) hsubset modulus hm residue hsize).weight v₀ ≠ 0)
    {mesh Cmask : ℝ} (hmesh0 : 0 ≤ mesh) (hmesh1 : mesh ≤ 1)
    (hscaleMesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh)
    (hCmask : 1 ≤ Cmask)
    (hmask : ∀ (u : GridTuples) j z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j
      modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v₀) modulus) z ∧ allocatedIntegerKernelMask B U basis S x rows j
      modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v₀) modulus) z ≤ Cmask)
    (T : Fin m → ℝ) (hT : ∀ j, partitionedIdealRadius α m + 1 ≤ T j)
    (hsource : ∀ j, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
        ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) ≤ T j)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (T j * R j)) ≤ 1 / 4) :
    let center := principalProgressionSliceCenter (α := α) activeB activeDegree L c
    let width := principalProgressionSliceWidth (α := α) activeB activeDegree L H step
    let ideal := diagonalImageDensity (fun o : (Σ a : {a // ¬grid a}, selectedRows a.val.1) => R o.1.val.1)
      (activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
        (layerSamplerDegree I n) grid (fun a => rows a.val.1) (ρ grid) center width)
    let _outputResidue := fun (u : GridTuples) j => integerResidueMatrix
      (allocatedNonkernelJetMatrix B U basis S x u rows j v₀) modulus
    ∀ (period : ℕ) [NeZero period] (r : ℝ≥0) (hr : 0 < r)
      (u₀ : GridTuples) {Kmodel : Type*} [Fintype Kmodel]
      (am : Kmodel → ℂ) (fm : Kmodel → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
      {Lm : ℝ≥0} (_hLm : ∀ k t, LipschitzWith Lm (fm k t)) (_hfm : ∀ k t z, ‖fm k t z‖ ≤ 1)
      (eg : {a // grid a} → ScalarSiteExpansion (Finset α))
      {Nt V Cc Hs : {a // grid a} → ℝ} {Lg : ℝ≥0}
      (_heg : ∀ a, (eg a).Bounds (Nt a) (V a) (Cc a) Lg (Hs a)) {εmodel : ℝ},
      (∀ y : EuclideanJetLayers U selectedRows,
        ‖((gridLaw).mean (fun u => allocatedWholeMaskedCoveredProfile B U basis hR hσ S x rows
          hb o bW d (principalAxisJoin grid u v₀) modulus ideal y) : ℂ) -
          (allocatedProductChartIdealApproximation B U basis S rowSets x (principalAxisJoin grid u₀ v₀)
            modulus d period r hr hb o bW am fm y *
            allocatedFullGridChartModel B U basis S rowSets d hb o bW eg y)‖ ≤ εmodel) →
      (∫ y, ‖((wholeLaw).mean (fun v => g v y) : ℂ) -
        (allocatedProductChartIdealApproximation B U basis S rowSets x
          (principalAxisJoin grid u₀ v₀) modulus d period r hr hb o bW am fm y *
          allocatedFullGridChartModel B U basis S rowSets d hb o bW eg y)‖ ∂ξ) ≤
      (2 * Real.exp (allocatedJetSupportLog (G := G) B α selectedRows P) + 1)^
        Fintype.card (Σ a : LayerSamplerAxis I n, selectedRows a.1) *
        (Fintype.card {a // ¬grid a} * εcoef *
          (1 + (layerKernelIndexBound m Mk : ℝ) * Real.exp (allocatedDensityLog (G := G) B α selectedRows P) + εcoef)^
            Fintype.card {a // ¬grid a}) +
      allocatedAffineSourceReferenceError B U basis S α selectedRows (ρ grid) P η (fun _ => modulus) H ε mesh Cmask + εmodel
 := by
  intro center width ideal outputResidue period hperiodNZ r hr u₀ Kmodel hKmodel am fm Lm hLm hfm eg Nt V Cc Hs Lg heg εmodel happrox
  let model := fun y => allocatedProductChartIdealApproximation B U basis S rowSets x
    (principalAxisJoin grid u₀ v₀) modulus d period r hr hb o bW am fm y *
      allocatedFullGridChartModel B U basis S rowSets d hb o bW eg y
  have hmodelm : Measurable model :=
    (allocatedProductChartIdealApproximation_measurable B U basis S rowSets x
      (principalAxisJoin grid u₀ v₀) modulus d period r hr hb o bW am fm hLm hfm).mul
      (allocatedFullGridChartModel_measurable B U basis S rowSets d hb o bW eg)
  have hmodeli : Integrable model ξ := allocatedFiniteSourceModel_integrable B U basis S rowSets x
    (principalAxisJoin grid u₀ v₀) modulus d period r hr hb o bW ξ am fm hLm hfm eg heg
  have hmeanm : Measurable (fun y => ((wholeLaw).mean (fun v => g v y) : ℂ)) :=
    (Finset.measurable_sum Finset.univ (fun v _ => (hgm v).const_mul _)).complex_ofReal
  have hmeani : Integrable (fun y => ((wholeLaw).mean (fun v => g v y) : ℂ)) ξ :=
    (integrable_finsetSum Finset.univ (fun v _ => (hgi v).const_mul _)).ofReal
  apply complex_model_l1_le_of_bounded_tests ξ _ model hmeanm hmodelm hmeani hmodeli
  intro F hF hFbound
  have hc := allocatedAffineFiniteModel_comparison B U basis hR hσ S rowSets x s hA hMk hi
    hP hMkP hRP hRi hσi hcount Q hb o bW d F H₀ step₀ c₀ hH₀ hsubset₀ modulus r₀ hcell ν
    ρ t htone hs hρ hρ1 hσsmall hstep hH hδ hdense hm hsize hsmall hε hmesh
    selection hgood hq he hεcoef hεe hlarge hperiod v₀ hv₀ hmesh0 hmesh1 hscaleMesh hCmask hmask
    T hT hsource C hC hchart hbudget hF hFbound
    period r hr u₀ am fm hLm hfm eg heg happrox
  have hsmallDensity (j) : C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4 := by
    have hT1 : 1 ≤ T j := (le_add_of_nonneg_left (partitionedIdealRadius_nonneg α m)).trans (hT j)
    have hRle : R j ≤ T j * R j := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hT1 (hR j).le
    calc
      _ = C j * (((Fintype.card (I j) : ℝ) + 1) * R j) := mul_assoc _ _ _
      _ ≤ C j * (((Fintype.card (I j) : ℝ) + 1) * (T j * R j)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRle
          (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (hC j)
      _ ≤ _ := hbudget j
  have hdeck := allocatedCoefficientDeckSample_density_law B U basis hR hσ S Q hb o bW d μ ν
    (fun j => (hσsmall j).trans htone) C hC hchart hsmallDensity
  have hid := allocatedProgressionCoveredExpectation_density B U basis hR hσ S rows x Q hb o bW d
    H₀ step₀ c₀ hH₀ hsubset₀ modulus r₀ hcell μ ν hdeck g hgm hg0 hgi hglaw F hF hFbound
  rw [hid] at hc
  exact hc

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
universe uJ uQ
open MeasureTheory Module Submodule
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable [∀ j, Nonempty (rowSets j)]
local notation "selectedRows" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))
variable (x : G → IntegerScalarCubeBox α S.value)
variable (s : ∀ j : Fin m, ↥(rowSets j) ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (Subtype.val : rowSets j → Finset α)).submatrix id (s j)).det ≠ 0)
variable {Mk : ℕ} (hMk : 0 < Mk)
variable (hi : ∀ j : Fin m, fixedKernelInverseBound (O := ↥(rowSets j))
  S.positive x (j.val + 1) (Subtype.val : rowSets j → Finset α) (s j) (hA j) (1 / (Mk : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMkP : (Mk : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "jetRows" => selectedRows
local notation "activeB" => (fun a : {a // ¬grid a} => B (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => degree (Subtype.val a))
local notation "L" => principalAxisLength (fun a => ¬grid a) (allocatedPrincipalSides B U basis S)
local notation "positiveLengths" => (fun j : Tuple => allocatedPrincipalSides_pos B U basis S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

variable (Q : Fin m → Type uQ) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "source" => allocatedCoefficientSource B U basis hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U basis hR hσ S
local notation "reference" => allocatedLongJetReference B U basis S jetRows
variable (H₀ step₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH₀ : ∀ t, 0 < H₀ t)
variable (hsubset₀ : ∀ t, integerProgressionSupport (c₀ t) (step₀ t : ℤ) (H₀ t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (modulus : ℕ) (r₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod modulus)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H₀ hH₀).mass
  (Finset.univ.filter (fun y => principalResidueLabel modulus y = r₀)))
local notation "embed" => (fun j : Tuple => (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j) : PrincipalTupleIndex B (layerSamplerDegree I n)))
local notation "H" => (fun j : Tuple => H₀ (embed j))
local notation "step" => (fun j : Tuple => step₀ (embed j))
local notation "c" => (fun j : Tuple => c₀ (embed j))
local notation "hsubset" => (fun j : Tuple => hsubset₀ (embed j))
local notation "residue" => (fun j : Tuple => r₀ (embed j))
local notation "GridTuples" => PrincipalAxisTuples (α := α) grid (allocatedPrincipalSides B U basis S)
local notation "wholeLaw" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell
local notation "gridLaw" => containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell grid
local notation "wholeRoot" y => allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y
local notation "wholeDirs" y => allocatedPhysicalCubeDirections B U basis S x y
local notation "deck" => PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
local notation "ξ" => Measure.pi (fun j => Measure.pi (fun _ : rowSets j => ν j))
local notation "density" => allocatedCoefficientDensity B U basis hb o hR hσ S
local notation "cover" => quotientIntegerCover (coefficientIntegerLattice (K := LayerSamplerVariables G I n B) U) d

include hR hσ hMk hi hP hMkP hRP hRi hσi hcount in
omit [∀ j, Nonempty (rowSets j)] in
theorem allocatedAffineFiniteModel_l2
    (g : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S) →
  EuclideanJetLayers U selectedRows → ℝ)
    (hgm : ∀ y, Measurable (g y)) (hg0 : ∀ y z, 0 ≤ g y z)
    (hgi : ∀ y, Integrable (g y) ξ)
    (hglaw : ∀ y, (realDensityMeasure μ (fun z => density (cover z))).map
  (euclideanCoefficientJetMap U (wholeRoot y) (wholeDirs y) rows) = realDensityMeasure ξ (g y))
    (densityCap : ℝ≥0) (hgcap : ∀ y z, |g y z| ≤ densityCap)
    {δ η : ℝ} (ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0) (t : ℝ) (htone : t ≤ 1)
    (hs : AllocatedAffineCoveredComparison.{uJ, uQ, _, _, _, _, _} (G := G) B rows δ η ρ t htone)
    (hρ : 0 < ρ grid) (hρ1 : ρ grid ≤ 1)
    (hσsmall : ∀ j, σ j ≤ t)
    (hstep : ∀ j : Tuple, 0 < step j) (hH : ∀ j : Tuple, 2 ≤ H j)
    (hδ : 0 < δ)
    (hdense : ∀ j : Tuple, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (hm : 0 < modulus)
    (hsize : ∀ j : Tuple, (Fintype.card α + 1) * modulus ≤ H j)
    (hsmall : ∀ j : Tuple, scalarCubeGridBoundaryConstant α * ((modulus : ℝ) / H j) <
      volume.real (scalarCubeDomain α))
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j : Tuple, (step j : ℝ) / L j ≤ ε)
    (selection : α ↪ G)
    (hgood : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
    (hq : Fintype.card α ≤ m + 1)
    {e εcoef : ℝ} (he : 0 ≤ e) (hεcoef : 0 < εcoef) (hεe : εcoef⁻¹ ≤ Real.exp e)
    (hlarge : Real.exp (allocatedKernelReplacementLog (G := G) B α jetRows P e) ≤ S.value)
    (hperiod : ∀ j : Fin m, integerScalarLattice (selectedRows j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) (allocatedPrincipalSides B U basis S))
    (hv₀ : (containedProgressionResidueLaw activeB activeDegree L H step c positiveLengths
      (fun j : Tuple => hH₀ (embed j)) hsubset modulus hm residue hsize).weight v₀ ≠ 0)
    {mesh Cmask : ℝ} (hmesh0 : 0 ≤ mesh) (hmesh1 : mesh ≤ 1)
    (hscaleMesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh)
    (hCmask : 1 ≤ Cmask)
    (hmask : ∀ (u : GridTuples) j z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j
      modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v₀) modulus) z ∧ allocatedIntegerKernelMask B U basis S x rows j
      modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v₀) modulus) z ≤ Cmask)
    (T : Fin m → ℝ) (hT : ∀ j, partitionedIdealRadius α m + 1 ≤ T j)
    (hsource : ∀ j, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
        ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) ≤ T j)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (T j * R j)) ≤ 1 / 4) :
    let center := principalProgressionSliceCenter (α := α) activeB activeDegree L c
    let width := principalProgressionSliceWidth (α := α) activeB activeDegree L H step
    let ideal := diagonalImageDensity (fun o : (Σ a : {a // ¬grid a}, selectedRows a.val.1) => R o.1.val.1)
      (activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
        (layerSamplerDegree I n) grid (fun a => rows a.val.1) (ρ grid) center width)
    let _outputResidue := fun (u : GridTuples) j => integerResidueMatrix
      (allocatedNonkernelJetMatrix B U basis S x u rows j v₀) modulus
    ∀ (period : ℕ) [NeZero period] (r : ℝ≥0) (hr : 0 < r)
      (u₀ : GridTuples) {Kmodel : Type*} [Fintype Kmodel]
      (am : Kmodel → ℂ) (fm : Kmodel → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
      {Lm : ℝ≥0} (_hLm : ∀ k t, LipschitzWith Lm (fm k t)) (_hfm : ∀ k t z, ‖fm k t z‖ ≤ 1)
      (eg : {a // grid a} → ScalarSiteExpansion (Finset α))
      {Nt V Cc Hs : {a // grid a} → ℝ} {Lg : ℝ≥0}
      (_heg : ∀ a, (eg a).Bounds (Nt a) (V a) (Cc a) Lg (Hs a)) {εmodel : ℝ}
      (profileCap : ℝ≥0)
      (_hprofileCap : ∀ u y, |allocatedWholeMaskedCoveredProfile B U basis hR hσ S x rows
        hb o bW d (principalAxisJoin grid u v₀) modulus ideal y| ≤ profileCap),
      (∀ y : EuclideanJetLayers U selectedRows,
        ‖((gridLaw).mean (fun u => allocatedWholeMaskedCoveredProfile B U basis hR hσ S x rows
          hb o bW d (principalAxisJoin grid u v₀) modulus ideal y) : ℂ) -
          (allocatedProductChartIdealApproximation B U basis S rowSets x (principalAxisJoin grid u₀ v₀)
            modulus d period r hr hb o bW am fm y *
            allocatedFullGridChartModel B U basis S rowSets d hb o bW eg y)‖ ≤ εmodel) → εmodel ≤ 1 →
      (∫ y, ‖((wholeLaw).mean (fun v => g v y) : ℂ) -
        (allocatedProductChartIdealApproximation B U basis S rowSets x
          (principalAxisJoin grid u₀ v₀) modulus d period r hr hb o bW am fm y *
          allocatedFullGridChartModel B U basis S rowSets d hb o bW eg y)‖ ^ 2 ∂ξ) ≤
      ((densityCap + (profileCap + 1) : ℝ≥0) : ℝ) *
      ((2 * Real.exp (allocatedJetSupportLog (G := G) B α selectedRows P) + 1)^
        Fintype.card (Σ a : LayerSamplerAxis I n, selectedRows a.1) *
        (Fintype.card {a // ¬grid a} * εcoef *
          (1 + (layerKernelIndexBound m Mk : ℝ) * Real.exp (allocatedDensityLog (G := G) B α selectedRows P) + εcoef)^
            Fintype.card {a // ¬grid a}) +
      allocatedAffineSourceReferenceError B U basis S α selectedRows (ρ grid) P η (fun _ => modulus) H ε mesh Cmask + εmodel)
 := by
  intro center width ideal outputResidue period hperiodNZ r hr u₀ Kmodel hKmodel am fm Lm hLm hfm eg Nt V Cc Hs Lg heg εmodel profileCap hprofileCap happrox hεmodel
  let model := fun y => allocatedProductChartIdealApproximation B U basis S rowSets x
    (principalAxisJoin grid u₀ v₀) modulus d period r hr hb o bW am fm y *
      allocatedFullGridChartModel B U basis S rowSets d hb o bW eg y
  have hmodelm : Measurable model :=
    (allocatedProductChartIdealApproximation_measurable B U basis S rowSets x
      (principalAxisJoin grid u₀ v₀) modulus d period r hr hb o bW am fm hLm hfm).mul
      (allocatedFullGridChartModel_measurable B U basis S rowSets d hb o bW eg)
  have hmeanm : Measurable (fun y => ((wholeLaw).mean (fun v => g v y) : ℂ)) :=
    (Finset.measurable_sum Finset.univ (fun v _ => (hgm v).const_mul _)).complex_ofReal
  have hmeanb (y) : ‖((wholeLaw).mean (fun v => g v y) : ℂ)‖ ≤ densityCap := by
    rw [← FiniteProbabilityWeights.complexMean_ofReal]
    have hb (v) : ‖(g v y : ℂ)‖ ≤ densityCap := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hgcap v y
    exact ((wholeLaw).norm_complexMean_le_mean_norm _).trans
      (((wholeLaw).mean_mono hb).trans_eq ((wholeLaw).mean_const _))
  have hmodelb (y) : ‖model y‖ ≤ (profileCap + 1 : ℝ≥0) := by
    simpa only [NNReal.coe_add, NNReal.coe_one] using
      finiteMeanModel_norm_le_of_uniform_approximation (gridLaw)
        (fun u y => allocatedWholeMaskedCoveredProfile B U basis hR hσ S x rows
          hb o bW d (principalAxisJoin grid u v₀) modulus ideal y)
        model hprofileCap happrox hεmodel y
  have hL1 := allocatedAffineFiniteModel_l1 B U basis hR hσ S rowSets x s hA hMk hi
    hP hMkP hRP hRi hσi hcount Q hb o bW d H₀ step₀ c₀ hH₀ hsubset₀ modulus r₀ hcell ν μ
    g hgm hg0 hgi hglaw ρ t htone hs hρ hρ1 hσsmall hstep hH hδ hdense hm hsize hsmall hε hmesh
    selection hgood hq he hεcoef hεe hlarge hperiod v₀ hv₀ hmesh0 hmesh1 hscaleMesh hCmask hmask
    T hT hsource C hC hchart hbudget period r hr u₀ am fm hLm hfm eg heg happrox
  exact complex_model_l2_le_of_l1 ξ _ model hmeanm hmodelm densityCap (profileCap + 1)
    hmeanb hmodelb hL1

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedChartIdealAmbientLift
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (r : ℝ≥0) (hr : 0 < r)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "mask" => allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period
local notation "residue" => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q)
local notation "inverseNormalizer" => ((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹

theorem exists_allocated_chart_ideal_ambient_lift
    (hdiv : period ∣ d)
    (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    {T : Type*} [Fintype T] (a : T → ℂ)
    (f : T → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ) {L : ℝ≥0}
    (hf : ∀ k s, LipschitzWith L (f k s)) (hf1 : ∀ k s z, ‖f k s z‖ ≤ 1) :
    let Lcoord := K * ∑ j, Cforward j * Fintype.card (J j)
    let Lcut := (Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * r)) * Lcoord
    let Lsite := Lcut * d + max (L * Lcoord * period) (4 * period) * (d / period : ℕ)
    let Lrows := ∑ j : Fin m, ((rowSets j).card : ℝ≥0)
    let mass := ∑ label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)),
      ∑ k, ‖(2 : ℂ) ^ Fintype.card (Finset α) *
        allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label k‖₊
    ∃ F : (JetAmbientIndex rowTypes J → UnitAddCircle) → ℂ,
      LipschitzWith (mass * (Fintype.card (Finset α) * (Lsite * Lrows))) F ∧
      (∀ z, ‖F z‖ ≤ mass) ∧
      ∀ y : EuclideanJetLayers U rowTypes,
        allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f y =
          F (coveredJetAmbientTorus U 1 y) := by
  intro Lcoord Lcut Lsite Lrows mass
  let Label := Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))
  have hex (label : Label) (k : T) (s : Finset α) :=
    exists_allocated_masked_ambient_lift B U b S o hb bW d r hr period
      hdiv hR C hC hchart hbudget Cforward hforward K hK (label s) (f k s) (hf k s) (hf1 k s)
  choose g hg hgb hgv using hex
  let c := fun t : Label × T => (2 : ℂ) ^ Fintype.card (Finset α) *
    allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a t.1 t.2
  let v := fun t : Label × T => fun z : JetAmbientIndex rowTypes J → UnitAddCircle =>
    ∏ s, g t.1 t.2 s (rowsAmbientSite rowSets s z)
  have hv (t : Label × T) : (∀ z, ‖v t z‖ ≤ 1) ∧
      LipschitzWith (Fintype.card (Finset α) * (Lsite * Lrows)) (v t) := by
    have h := bounded_lipschitz_fintype_prod
      (fun s z => g t.1 t.2 s (rowsAmbientSite rowSets s z)) (B := 1) le_rfl
      (fun s => (hg t.1 t.2 s).comp (rowsAmbientSite_lipschitz rowSets s))
      (fun s z => hgb t.1 t.2 s _)
    simpa only [one_pow, mul_one, NNReal.coe_one] using h
  have hsum := finite_lipschitz_linear_combination c v (fun t => (hv t).2) (B := 1)
    (fun t z => (hv t).1 z)
  have hm : (∑ t, ‖c t‖₊) = mass := by
    rw [Fintype.sum_prod_type]
  rw [hm, mul_one] at hsum
  refine ⟨fun z => ∑ t, c t * v t z, hsum.2, hsum.1, ?_⟩
  intro y
  simp only [Fintype.sum_prod_type]
  unfold allocatedProductChartIdealApproximation
  apply Finset.sum_congr rfl
  intro label _
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [c, v]
  simp_rw [hgv, rowsAmbientSite_eq U rowSets]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ]
  ring

end Erdos3.VectorPolynomial

end

end OAI
end

