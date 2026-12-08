import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Lower bound for planar unit-distance-free subsets (Erdos Problem 1070).

Mathematical attribution:
- H. T. Croft (1967), Incidence incidents, Eureka (Cambridge) 30, 22-26:
  periodic open tortoise construction of a measurable unit-distance-free planar set.
- D. G. Larman and C. A. Rogers (1972), The realization of distances within sets in
  Euclidean space, Mathematika 19, 1-24: periodic translation averaging over finite sets.

Original clean-room formalization written from scratch. Using the rational Pythagorean
parameter t = 2 / 15 (60^2 + 221^2 = 229^2), apothem a = 221 / 458, half-chord b = 30 / 229,
and triangular lattice spacing L = 1 + 2a = 450 / 229, the cap volume is upper-bounded by
integrating the algebraic majorant 1/2 - x^2 - x^4 - 2 x^6 of sqrt(1/4 - x^2) over [-b, b],
yielding density strictly above 0.229364 = 0.22936 + 1 / 250000.
-/

namespace Erdos1070Croft

open MeasureTheory Set
open scoped ENNReal BigOperators

private abbrev Vec2 := Fin 2 → ℝ

private noncomputable def apothem : ℝ := 221 / 458
private noncomputable def halfChord : ℝ := 30 / 229
private noncomputable def sideL : ℝ := 450 / 229
private noncomputable def sq3 : ℝ := Real.sqrt 3
private noncomputable def targetEps : ℝ := 1 / 250000
private noncomputable def targetDens : ℝ := 0.22936 + targetEps

private lemma sq3_sq : sq3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma sq3_pos : 0 < sq3 := Real.sqrt_pos.mpr (by norm_num)

private lemma sq3_lt : sq3 < 1732051 / 1000000 := by
  nlinarith [sq3_sq, sq3_pos]

private lemma sideL_eq : sideL = 1 + 2 * apothem := by
  norm_num [sideL, apothem]

private lemma apothem_sq_add_halfChord_sq : apothem ^ 2 + halfChord ^ 2 = 1 / 4 := by
  norm_num [apothem, halfChord]

private def disk : Set Vec2 :=
  {p | p 0 ^ 2 + p 1 ^ 2 < 1 / 4}

private def cap (c s : ℝ) : Set Vec2 :=
  {p | p 0 ^ 2 + p 1 ^ 2 < 1 / 4 ∧ apothem ≤ c * p 0 + s * p 1}

private def tortoise : Set Vec2 :=
  {p | p 0 ^ 2 + p 1 ^ 2 < 1 / 4 ∧
    |p 0| < apothem ∧
    |p 0 / 2 + sq3 / 2 * p 1| < apothem ∧
    |-(p 0 / 2) + sq3 / 2 * p 1| < apothem}

private lemma measurableSet_disk : MeasurableSet disk := by
  refine IsOpen.measurableSet ?_
  exact isOpen_lt
    (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
    continuous_const

private lemma measurableSet_tortoise : MeasurableSet tortoise := by
  have h0 : IsOpen {p : Vec2 | p 0 ^ 2 + p 1 ^ 2 < 1 / 4} :=
    isOpen_lt (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)) continuous_const
  have h1 : IsOpen {p : Vec2 | |p 0| < apothem} :=
    isOpen_lt (continuous_apply 0).abs continuous_const
  have h2 : IsOpen {p : Vec2 | |p 0 / 2 + sq3 / 2 * p 1| < apothem} :=
    isOpen_lt
      (((continuous_apply 0).div_const 2).add (continuous_const.mul (continuous_apply 1))).abs
      continuous_const
  have h3 : IsOpen {p : Vec2 | |-(p 0 / 2) + sq3 / 2 * p 1| < apothem} :=
    isOpen_lt
      ((((continuous_apply 0).div_const 2).neg).add (continuous_const.mul (continuous_apply 1))).abs
      continuous_const
  exact (h0.inter (h1.inter (h2.inter h3))).measurableSet

private lemma measurableSet_cap (c s : ℝ) : MeasurableSet (cap c s) := by
  have h0 : MeasurableSet {p : Vec2 | p 0 ^ 2 + p 1 ^ 2 < 1 / 4} := measurableSet_disk
  have h1 : MeasurableSet {p : Vec2 | apothem ≤ c * p 0 + s * p 1} :=
    (isClosed_le continuous_const
      ((continuous_const.mul (continuous_apply 0)).add
        (continuous_const.mul (continuous_apply 1)))).measurableSet
  exact h0.inter h1

private noncomputable def latMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![sideL, sideL / 2; 0, sideL * sq3 / 2]

private noncomputable def latLin : Vec2 →ₗ[ℝ] Vec2 :=
  Matrix.toLin' latMat

private noncomputable def latInv (p : Vec2) : ℝ × ℝ :=
  (p 0 / sideL - p 1 / (sideL * sq3), 2 * p 1 / (sideL * sq3))

private lemma latLin_zero (w : Vec2) : latLin w 0 = sideL * w 0 + sideL / 2 * w 1 := by
  simp [latLin, latMat, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma latLin_one (w : Vec2) : latLin w 1 = sideL * sq3 / 2 * w 1 := by
  simp [latLin, latMat, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma latLin_det : LinearMap.det latLin = sq3 / 2 * sideL ^ 2 := by
  rw [latLin, LinearMap.det_toLin', latMat, Matrix.det_fin_two_of]
  ring

private lemma latLin_det_pos : 0 < LinearMap.det latLin := by
  rw [latLin_det]
  have hL : (0 : ℝ) < sideL := by norm_num [sideL]
  have h3 : 0 < sq3 := sq3_pos
  positivity

private lemma latLin_sq_norm (s u : ℝ) :
    (sideL * s + sideL / 2 * u) ^ 2 + (sideL * sq3 / 2 * u) ^ 2 =
      sideL ^ 2 * (s ^ 2 + s * u + u ^ 2) := by
  linear_combination (sideL * u / 2) ^ 2 * sq3_sq

private lemma latInv_recover_zero (p : Vec2) :
    sideL * (latInv p).1 + sideL / 2 * (latInv p).2 = p 0 := by
  have hL : sideL ≠ 0 := by norm_num [sideL]
  have h3 : sq3 ≠ 0 := sq3_pos.ne'
  simp only [latInv]
  field_simp [hL, h3]
  ring

private lemma latInv_recover_one (p : Vec2) :
    sideL * sq3 / 2 * (latInv p).2 = p 1 := by
  have hL : sideL ≠ 0 := by norm_num [sideL]
  have h3 : sq3 ≠ 0 := sq3_pos.ne'
  simp only [latInv]
  field_simp [hL, h3]

private lemma int_hex_quad_cases (i j : ℤ) :
    (i = 0 ∧ j = 0) ∨
    (i = 1 ∧ j = 0) ∨ (i = -1 ∧ j = 0) ∨
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = -1) ∨
    (i = 1 ∧ j = -1) ∨ (i = -1 ∧ j = 1) ∨
    3 ≤ i ^ 2 + i * j + j ^ 2 := by
  have h4 : 4 * (i ^ 2 + i * j + j ^ 2) = (2 * i + j) ^ 2 + 3 * j ^ 2 := by ring
  by_cases hge : 3 ≤ i ^ 2 + i * j + j ^ 2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hge))))))
  · have hlt : (2 * i + j) ^ 2 + 3 * j ^ 2 ≤ 8 := by linarith
    have hj1 : -1 ≤ j := by nlinarith only [hlt, sq_nonneg (2 * i + j)]
    have hj2 : j ≤ 1 := by nlinarith only [hlt, sq_nonneg (2 * i + j)]
    have hi1 : -1 ≤ i := by nlinarith only [hlt, hj1, hj2]
    have hi2 : i ≤ 1 := by nlinarith only [hlt, hj1, hj2]
    interval_cases j <;> interval_cases i <;> omega

private lemma sq_norm_gt_one_of_dot {x y c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hdot : 1 < |c * x + s * y|) : 1 < x ^ 2 + y ^ 2 := by
  have h1 : 1 < (c * x + s * y) ^ 2 := by
    nlinarith [sq_abs (c * x + s * y), abs_nonneg (c * x + s * y)]
  nlinarith [sq_nonneg (s * x - c * y)]

private lemma tortoise_lattice_avoid_one {p q : Vec2} (hp : p ∈ tortoise) (hq : q ∈ tortoise)
    (i j : ℤ) :
    (p 0 - q 0 + (sideL * (i : ℝ) + sideL / 2 * (j : ℝ))) ^ 2 +
      (p 1 - q 1 + sideL * sq3 / 2 * (j : ℝ)) ^ 2 ≠ 1 := by
  rcases hp with ⟨hp0, hp1, hp2, hp3⟩
  rcases hq with ⟨hq0, hq1, hq2, hq3⟩
  have hp1' := abs_lt.mp hp1
  have hq1' := abs_lt.mp hq1
  have hp2' := abs_lt.mp hp2
  have hq2' := abs_lt.mp hq2
  have hp3' := abs_lt.mp hp3
  have hq3' := abs_lt.mp hq3
  have hL : sideL = 1 + 2 * apothem := sideL_eq
  have h3 : sq3 ^ 2 = 3 := sq3_sq
  have hu : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 < 1 := by
    have hpar : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 0 + q 0) ^ 2 + (p 1 + q 1) ^ 2 =
        2 * (p 0 ^ 2 + p 1 ^ 2) + 2 * (q 0 ^ 2 + q 1 ^ 2) := by ring
    linarith [hpar, hp0, hq0, sq_nonneg (p 0 + q 0), sq_nonneg (p 1 + q 1)]
  have hunit1 : (1 / 2 : ℝ) ^ 2 + (sq3 / 2) ^ 2 = 1 := by linear_combination (1 / 4 : ℝ) * h3
  have hunit2 : (-(1 / 2 : ℝ)) ^ 2 + (sq3 / 2) ^ 2 = 1 := by linear_combination (1 / 4 : ℝ) * h3
  rcases int_hex_quad_cases i j with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hge
  · simp only [Int.cast_zero, mul_zero, add_zero]
    exact hu.ne
  · apply ne_of_gt
    refine sq_norm_gt_one_of_dot (c := 1) (s := 0) (by norm_num) ?_
    rw [lt_abs]; left; push_cast; linarith [hp1'.1, hq1'.2, hL]
  · apply ne_of_gt
    refine sq_norm_gt_one_of_dot (c := 1) (s := 0) (by norm_num) ?_
    rw [lt_abs]; right; push_cast; linarith [hp1'.2, hq1'.1, hL]
  · apply ne_of_gt
    refine sq_norm_gt_one_of_dot (c := 1 / 2) (s := sq3 / 2) hunit1 ?_
    rw [lt_abs]; left; push_cast
    have hdot : 1 / 2 * (p 0 - q 0 + (sideL * 0 + sideL / 2 * 1)) +
        sq3 / 2 * (p 1 - q 1 + sideL * sq3 / 2 * 1) =
        (p 0 / 2 + sq3 / 2 * p 1) - (q 0 / 2 + sq3 / 2 * q 1) + sideL := by
      linear_combination (sideL / 4) * h3
    linarith [hdot, hp2'.1, hq2'.2, hL]
  · apply ne_of_gt
    refine sq_norm_gt_one_of_dot (c := 1 / 2) (s := sq3 / 2) hunit1 ?_
    rw [lt_abs]; right; push_cast
    have hdot : 1 / 2 * (p 0 - q 0 + (sideL * 0 + sideL / 2 * (-1))) +
        sq3 / 2 * (p 1 - q 1 + sideL * sq3 / 2 * (-1)) =
        (p 0 / 2 + sq3 / 2 * p 1) - (q 0 / 2 + sq3 / 2 * q 1) - sideL := by
      linear_combination -(sideL / 4) * h3
    linarith [hdot, hp2'.2, hq2'.1, hL]
  · apply ne_of_gt
    refine sq_norm_gt_one_of_dot (c := -(1 / 2)) (s := sq3 / 2) hunit2 ?_
    rw [lt_abs]; right; push_cast
    have hdot : -(1 / 2) * (p 0 - q 0 + (sideL * 1 + sideL / 2 * (-1))) +
        sq3 / 2 * (p 1 - q 1 + sideL * sq3 / 2 * (-1)) =
        (-(p 0 / 2) + sq3 / 2 * p 1) - (-(q 0 / 2) + sq3 / 2 * q 1) - sideL := by
      linear_combination -(sideL / 4) * h3
    linarith [hdot, hp3'.2, hq3'.1, hL]
  · apply ne_of_gt
    refine sq_norm_gt_one_of_dot (c := -(1 / 2)) (s := sq3 / 2) hunit2 ?_
    rw [lt_abs]; left; push_cast
    have hdot : -(1 / 2) * (p 0 - q 0 + (sideL * (-1) + sideL / 2 * 1)) +
        sq3 / 2 * (p 1 - q 1 + sideL * sq3 / 2 * 1) =
        (-(p 0 / 2) + sq3 / 2 * p 1) - (-(q 0 / 2) + sq3 / 2 * q 1) + sideL := by
      linear_combination (sideL / 4) * h3
    linarith [hdot, hp3'.1, hq3'.2, hL]
  · apply ne_of_gt
    set ux : ℝ := p 0 - q 0
    set uy : ℝ := p 1 - q 1
    set vx : ℝ := sideL * (i : ℝ) + sideL / 2 * (j : ℝ)
    set vy : ℝ := sideL * sq3 / 2 * (j : ℝ)
    have hgeR : (3 : ℝ) ≤ (i : ℝ) ^ 2 + (i : ℝ) * (j : ℝ) + (j : ℝ) ^ 2 := by
      exact_mod_cast hge
    have hv : vx ^ 2 + vy ^ 2 = sideL ^ 2 * ((i : ℝ) ^ 2 + (i : ℝ) * (j : ℝ) + (j : ℝ) ^ 2) :=
      latLin_sq_norm (i : ℝ) (j : ℝ)
    have hL2 : (4 : ℝ) < 3 * sideL ^ 2 := by norm_num [sideL]
    have hL2nn : (0 : ℝ) ≤ sideL ^ 2 := sq_nonneg sideL
    have hv3 : 3 * sideL ^ 2 ≤ sideL ^ 2 * ((i : ℝ) ^ 2 + (i : ℝ) * (j : ℝ) + (j : ℝ) ^ 2) := by
      nlinarith only [hgeR, hL2nn]
    have hexp : 2 * ((ux + vx) ^ 2 + (uy + vy) ^ 2) =
        (vx ^ 2 + vy ^ 2) - 2 * (ux ^ 2 + uy ^ 2) + (vx + 2 * ux) ^ 2 + (vy + 2 * uy) ^ 2 := by
      ring
    linarith [hexp, hv, hv3, hL2, hu, sq_nonneg (vx + 2 * ux), sq_nonneg (vy + 2 * uy)]

private def unitSq : Set (ℝ × ℝ) :=
  Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1

private def shiftedTortoise : Set (ℝ × ℝ) :=
  {w | latLin ![w.1 - 1 / 2, w.2 - 1 / 2] ∈ tortoise}

private lemma shiftedTortoise_eq_preimage :
    shiftedTortoise =
      (fun w : ℝ × ℝ => w + (-(1 / 2 : ℝ), -(1 / 2 : ℝ))) ⁻¹'
        (MeasurableEquiv.finTwoArrow.symm ⁻¹' (latLin ⁻¹' tortoise)) := by
  ext ⟨w1, w2⟩
  simp only [shiftedTortoise, mem_ofPred_eq, mem_preimage, Prod.mk_add_mk]
  have hvec : MeasurableEquiv.finTwoArrow.symm (w1 + -(1 / 2), w2 + -(1 / 2)) =
      ![w1 - 1 / 2, w2 - 1 / 2] := by
    ext i
    fin_cases i <;> simp [MeasurableEquiv.finTwoArrow, sub_eq_add_neg]
  rw [hvec]

private lemma measurableSet_shiftedTortoise : MeasurableSet shiftedTortoise := by
  rw [shiftedTortoise_eq_preimage]
  have hcont : Continuous latLin := latLin.continuous_of_finiteDimensional
  exact ((measurableSet_tortoise.preimage hcont.measurable).preimage
    MeasurableEquiv.finTwoArrow.symm.measurable).preimage (measurable_id.add measurable_const)

private lemma shiftedTortoise_subset_unitSq : shiftedTortoise ⊆ unitSq := by
  intro w hw
  have hdisk : latLin ![w.1 - 1 / 2, w.2 - 1 / 2] 0 ^ 2 +
      latLin ![w.1 - 1 / 2, w.2 - 1 / 2] 1 ^ 2 < 1 / 4 := hw.1
  rw [latLin_zero, latLin_one] at hdisk
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hdisk
  set s : ℝ := w.1 - 1 / 2 with hs_def
  set u : ℝ := w.2 - 1 / 2 with hu_def
  rw [latLin_sq_norm s u] at hdisk
  have hquad_s : 3 / 4 * s ^ 2 ≤ s ^ 2 + s * u + u ^ 2 := by
    nlinarith [sq_nonneg (u + s / 2)]
  have hquad_u : 3 / 4 * u ^ 2 ≤ s ^ 2 + s * u + u ^ 2 := by
    nlinarith [sq_nonneg (s + u / 2)]
  have hL2 : (4 : ℝ) < 3 * sideL ^ 2 := by norm_num [sideL]
  have hL2nn : (0 : ℝ) ≤ sideL ^ 2 := sq_nonneg sideL
  have hs2 : 4 * s ^ 2 < 1 := by nlinarith
  have hu2 : 4 * u ^ 2 < 1 := by nlinarith
  have hs_lo : -(1 / 2 : ℝ) < s := by nlinarith only [hs2]
  have hs_hi : s < 1 / 2 := by nlinarith only [hs2]
  have hu_lo : -(1 / 2 : ℝ) < u := by nlinarith only [hu2]
  have hu_hi : u < 1 / 2 := by nlinarith only [hu2]
  exact ⟨⟨by linarith [hs_lo, hs_def], by linarith [hs_hi, hs_def]⟩, ⟨by linarith [hu_lo, hu_def], by linarith [hu_hi, hu_def]⟩⟩

private lemma volume_shiftedTortoise :
    volume shiftedTortoise = ENNReal.ofReal ((sq3 / 2 * sideL ^ 2)⁻¹) * volume tortoise := by
  rw [shiftedTortoise_eq_preimage, measure_preimage_add_right]
  have hmeas : MeasurableSet (latLin ⁻¹' tortoise) :=
    measurableSet_tortoise.preimage latLin.continuous_of_finiteDimensional.measurable
  rw [(volume_preserving_finTwoArrow ℝ).symm.measure_preimage hmeas.nullMeasurableSet]
  rw [Measure.addHaar_preimage_linearMap volume latLin_det_pos.ne' tortoise, latLin_det]
  have hpos : 0 < (sq3 / 2 * sideL ^ 2)⁻¹ := by
    have hL : (0 : ℝ) < sideL := by norm_num [sideL]
    have h3 : 0 < sq3 := sq3_pos
    positivity
  rw [abs_of_pos hpos]

private lemma volume_disk : volume disk = ENNReal.ofReal (Real.pi / 4) := by
  have hpre : (@WithLp.ofLp 2 Vec2) ⁻¹' disk =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
    ext x
    simp only [mem_preimage, disk, mem_ofPred_eq, Metric.mem_ball]
    have hdsq : dist x 0 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
      simp
    have hdnn : 0 ≤ dist x 0 := dist_nonneg
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [← (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_disk.nullMeasurableSet,
    hpre]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 * 1 := by
    simp
  rw [InnerProductSpace.volume_ball_of_dim_even hfin 0 (1 / 2)]
  rw [hfin]
  simp only [mul_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  rw [sq, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

private lemma volume_cap_eq (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    volume (cap c s) = volume (cap 0 1) := by
  let rot : Vec2 →ₗ[ℝ] Vec2 := Matrix.toLin' !![s, -c; c, s]
  have hdet : LinearMap.det rot = 1 := by
    rw [LinearMap.det_toLin', Matrix.det_fin_two_of]
    linarith
  have hpre : rot ⁻¹' cap 0 1 = cap c s := by
    ext p
    have h0 : rot p 0 = s * p 0 - c * p 1 := by
      simp [rot, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    have h1 : rot p 1 = c * p 0 + s * p 1 := by
      simp [rot, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [mem_preimage, cap, mem_ofPred_eq, h0, h1, zero_mul, one_mul, zero_add]
    have hsq : (s * p 0 - c * p 1) ^ 2 + (c * p 0 + s * p 1) ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
      linear_combination (p 0 ^ 2 + p 1 ^ 2) * hcs
    rw [hsq]
  rw [← hpre, Measure.addHaar_preimage_linearMap volume (by rw [hdet]; norm_num), hdet]
  simp

private lemma volume_disk_le_tortoise_add_caps :
    volume disk ≤ volume tortoise + 6 * volume (cap 0 1) := by
  have hsub : disk ⊆
      tortoise ∪
      cap 1 0 ∪ cap (-1) 0 ∪
      cap (1 / 2) (sq3 / 2) ∪ cap (-(1 / 2)) (-(sq3 / 2)) ∪
      cap (-(1 / 2)) (sq3 / 2) ∪ cap (1 / 2) (-(sq3 / 2)) := by
    intro p hp
    by_cases h1 : |p 0| < apothem
    · by_cases h2 : |p 0 / 2 + sq3 / 2 * p 1| < apothem
      · by_cases h3 : |-(p 0 / 2) + sq3 / 2 * p 1| < apothem
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hp, h1, h2, h3⟩)))))
        · rcases le_abs.mp (not_lt.mp h3) with ha | ha
          · exact Or.inl (Or.inr ⟨hp, by linarith⟩)
          · exact Or.inr ⟨hp, by linarith⟩
      · rcases le_abs.mp (not_lt.mp h2) with ha | ha
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hp, by linarith⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨hp, by linarith⟩))
    · rcases le_abs.mp (not_lt.mp h1) with ha | ha
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hp, by linarith⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hp, by linarith⟩))))
  have h3 := sq3_sq
  have hc1 : volume (cap 1 0) = volume (cap 0 1) := volume_cap_eq 1 0 (by norm_num)
  have hc2 : volume (cap (-1) 0) = volume (cap 0 1) := volume_cap_eq (-1) 0 (by norm_num)
  have hc3 : volume (cap (1 / 2) (sq3 / 2)) = volume (cap 0 1) :=
    volume_cap_eq (1 / 2) (sq3 / 2) (by nlinarith)
  have hc4 : volume (cap (-(1 / 2)) (-(sq3 / 2))) = volume (cap 0 1) :=
    volume_cap_eq (-(1 / 2)) (-(sq3 / 2)) (by nlinarith)
  have hc5 : volume (cap (-(1 / 2)) (sq3 / 2)) = volume (cap 0 1) :=
    volume_cap_eq (-(1 / 2)) (sq3 / 2) (by nlinarith)
  have hc6 : volume (cap (1 / 2) (-(sq3 / 2))) = volume (cap 0 1) :=
    volume_cap_eq (1 / 2) (-(sq3 / 2)) (by nlinarith)
  calc
    volume disk
        ≤ volume (tortoise ∪ cap 1 0 ∪ cap (-1) 0 ∪ cap (1 / 2) (sq3 / 2) ∪
            cap (-(1 / 2)) (-(sq3 / 2)) ∪ cap (-(1 / 2)) (sq3 / 2) ∪
            cap (1 / 2) (-(sq3 / 2))) := measure_mono hsub
    _ ≤ volume tortoise + volume (cap 1 0) + volume (cap (-1) 0) +
          volume (cap (1 / 2) (sq3 / 2)) + volume (cap (-(1 / 2)) (-(sq3 / 2))) +
          volume (cap (-(1 / 2)) (sq3 / 2)) + volume (cap (1 / 2) (-(sq3 / 2))) := by
        repeat' (refine le_trans (measure_union_le _ _) (add_le_add ?_ le_rfl))
        exact le_rfl
    _ = volume tortoise + 6 * volume (cap 0 1) := by
        rw [hc1, hc2, hc3, hc4, hc5, hc6]
        ring

private noncomputable def capMajorant (x : ℝ) : ℝ :=
  1 / 2 - x ^ 2 - x ^ 4 - 2 * x ^ 6

private def capPoly : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (-halfChord) halfChord ∧ p.2 ∈ Icc apothem (capMajorant p.1)}

private noncomputable def capUb : ℝ :=
  2 * ((1 / 2 - apothem) * halfChord - halfChord ^ 3 / 3 -
    halfChord ^ 5 / 5 - 2 * halfChord ^ 7 / 7)

private lemma capMajorant_sq_ge (x : ℝ) : 1 / 4 - x ^ 2 ≤ capMajorant x ^ 2 := by
  have hid : capMajorant x ^ 2 - (1 / 4 - x ^ 2) =
      5 * x ^ 8 + 4 * x ^ 10 + 4 * x ^ 12 := by
    simp only [capMajorant]; ring
  have hnn : 0 ≤ 5 * x ^ 8 + 4 * x ^ 10 + 4 * x ^ 12 := by positivity
  linarith

private lemma capMajorant_ge_apothem {x : ℝ} (hx : x ∈ Icc (-halfChord) halfChord) :
    apothem ≤ capMajorant x := by
  have hx2 : x ^ 2 ≤ halfChord ^ 2 := by nlinarith [hx.1, hx.2]
  have hb2 : halfChord ^ 2 < 1 / 16 := by norm_num [halfChord]
  have hy2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hpos : 0 ≤ capMajorant x := by
    simp only [capMajorant]
    nlinarith [show x ^ 4 = (x ^ 2) ^ 2 by ring, show x ^ 6 = (x ^ 2) ^ 3 by ring]
  have hsq : apothem ^ 2 ≤ capMajorant x ^ 2 := by
    have := capMajorant_sq_ge x
    have := apothem_sq_add_halfChord_sq
    linarith
  have ha : 0 ≤ apothem := by norm_num [apothem]
  nlinarith

private lemma volume_cap_le : volume (cap 0 1) ≤ ENNReal.ofReal capUb := by
  have hmeas_cap : MeasurableSet (cap 0 1) := measurableSet_cap 0 1
  rw [← (volume_preserving_finTwoArrow ℝ).symm.measure_preimage hmeas_cap.nullMeasurableSet]
  have hsub : MeasurableEquiv.finTwoArrow.symm ⁻¹' cap 0 1 ⊆ capPoly := by
    intro p hp
    simp only [mem_preimage, cap, mem_ofPred_eq, MeasurableEquiv.finTwoArrow,
      zero_mul, one_mul, zero_add] at hp
    change p.1 ^ 2 + p.2 ^ 2 < 1 / 4 ∧ apothem ≤ p.2 at hp
    have ha : 0 < apothem := by norm_num [apothem]
    have hx2 : p.1 ^ 2 < halfChord ^ 2 := by
      have := apothem_sq_add_halfChord_sq
      nlinarith [hp.1, hp.2]
    have hb_nn : 0 ≤ halfChord := by norm_num [halfChord]
    have hx : p.1 ∈ Icc (-halfChord) halfChord :=
      ⟨by nlinarith only [hx2, hb_nn], by nlinarith only [hx2, hb_nn]⟩
    have hm_nn : 0 ≤ capMajorant p.1 := le_trans ha.le (capMajorant_ge_apothem hx)
    have hp2_le : p.2 ≤ capMajorant p.1 := by
      have := capMajorant_sq_ge p.1
      nlinarith [hp.1, hp.2]
    exact ⟨hx, hp.2, hp2_le⟩
  refine le_trans (measure_mono hsub) ?_
  have hcont_m : Continuous capMajorant :=
    (((continuous_const.sub (continuous_pow 2)).sub (continuous_pow 4)).sub
      (continuous_const.mul (continuous_pow 6)))
  have hmeas_poly : MeasurableSet capPoly := by
    have h1 : IsClosed {p : ℝ × ℝ | p.1 ∈ Icc (-halfChord) halfChord} :=
      isClosed_Icc.preimage continuous_fst
    have h2 : IsClosed {p : ℝ × ℝ | apothem ≤ p.2} :=
      isClosed_le continuous_const continuous_snd
    have h3 : IsClosed {p : ℝ × ℝ | p.2 ≤ capMajorant p.1} :=
      isClosed_le continuous_snd (hcont_m.comp continuous_fst)
    exact (h1.inter (h2.inter h3)).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas_poly]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' capPoly) =
      (Icc (-halfChord) halfChord).indicator (fun t => ENNReal.ofReal (capMajorant t - apothem)) x := by
    intro x
    by_cases hx : x ∈ Icc (-halfChord) halfChord
    · have : Prod.mk x ⁻¹' capPoly = Icc apothem (capMajorant x) := by
        ext y
        constructor
        · exact fun hy => hy.2
        · exact fun hy => ⟨hx, hy⟩
      rw [this, Real.volume_Icc, indicator_of_mem hx]
    · have : Prod.mk x ⁻¹' capPoly = ∅ := by
        ext y
        simp only [mem_preimage, capPoly, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun hy => hx hy.1
      rw [this, measure_empty, indicator_of_notMem hx]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc]
  have hcont_sub : Continuous (fun t => capMajorant t - apothem) := hcont_m.sub continuous_const
  have hint : IntegrableOn (fun t => capMajorant t - apothem) (Icc (-halfChord) halfChord) volume :=
    hcont_sub.continuousOn.integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (-halfChord) halfChord)]
      fun t => capMajorant t - apothem :=
    (ae_restrict_iff' measurableSet_Icc).mpr
      (Filter.Eventually.of_forall fun t ht => sub_nonneg.mpr (capMajorant_ge_apothem ht))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hble : -halfChord ≤ halfChord := by norm_num [halfChord]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hble]
  have hval : ∫ t in (-halfChord)..halfChord, (capMajorant t - apothem) = capUb := by
    have hfun : (fun t => capMajorant t - apothem) =
        fun t => ((((1 / 2 - apothem) - t ^ 2) - t ^ 4) - 2 * t ^ 6) := by
      ext t; simp only [capMajorant]; ring
    rw [hfun]
    have i0 : IntervalIntegrable (fun _ : ℝ => 1 / 2 - apothem) volume (-halfChord) halfChord :=
      continuous_const.intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t : ℝ => t ^ 2) volume (-halfChord) halfChord :=
      (continuous_pow 2).intervalIntegrable _ _
    have i4 : IntervalIntegrable (fun t : ℝ => t ^ 4) volume (-halfChord) halfChord :=
      (continuous_pow 4).intervalIntegrable _ _
    have i6 : IntervalIntegrable (fun t : ℝ => 2 * t ^ 6) volume (-halfChord) halfChord :=
      (continuous_const.mul (continuous_pow 6)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub ((i0.sub i2).sub i4) i6,
      intervalIntegral.integral_sub (i0.sub i2) i4,
      intervalIntegral.integral_sub i0 i2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,
      integral_pow, integral_pow, integral_pow]
    simp only [smul_eq_mul, capUb]
    ring
  rw [hval]

private lemma volume_shiftedTortoise_ge :
    ENNReal.ofReal targetDens ≤ volume shiftedTortoise := by
  have hcap_nn : 0 ≤ 6 * capUb := by norm_num [capUb, apothem, halfChord]
  have hpi : (3141592 / 1000000 : ℝ) < Real.pi := by
    have := Real.pi_gt_d6; linarith
  have harea_pos : 0 < Real.pi / 4 - 6 * capUb := by
    have hnum : (0 : ℝ) < (3141592 / 1000000) / 4 - 6 * capUb := by
      norm_num [capUb, apothem, halfChord]
    linarith
  have hdisk_le : ENNReal.ofReal (Real.pi / 4) ≤ volume tortoise + ENNReal.ofReal (6 * capUb) := by
    calc
      ENNReal.ofReal (Real.pi / 4) = volume disk := volume_disk.symm
      _ ≤ volume tortoise + 6 * volume (cap 0 1) := volume_disk_le_tortoise_add_caps
      _ ≤ volume tortoise + 6 * ENNReal.ofReal capUb := by
          exact add_le_add le_rfl (mul_le_mul_right volume_cap_le 6)
      _ = volume tortoise + ENNReal.ofReal (6 * capUb) := by
          rw [ENNReal.ofReal_mul (by norm_num)]
          norm_num
  have htort : ENNReal.ofReal (Real.pi / 4 - 6 * capUb) ≤ volume tortoise := by
    have hsum : ENNReal.ofReal (Real.pi / 4) =
        ENNReal.ofReal (Real.pi / 4 - 6 * capUb) + ENNReal.ofReal (6 * capUb) := by
      rw [← ENNReal.ofReal_add harea_pos.le hcap_nn]
      congr 1; ring
    rw [hsum] at hdisk_le
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hdisk_le
  have hdet_pos : 0 < sq3 / 2 * sideL ^ 2 := by
    have hL : (0 : ℝ) < sideL := by norm_num [sideL]
    have h3 : 0 < sq3 := sq3_pos
    positivity
  have hrat : targetDens * ((1732051 / 1000000 : ℝ) / 2 * sideL ^ 2) <
      (3141592 / 1000000 : ℝ) / 4 - 6 * capUb := by
    norm_num [targetDens, targetEps, sideL, capUb, apothem, halfChord]
  have hmul_lt : targetDens * (sq3 / 2 * sideL ^ 2) < Real.pi / 4 - 6 * capUb := by
    have htd : (0 : ℝ) < targetDens := by norm_num [targetDens, targetEps]
    have hL2 : (0 : ℝ) < sideL ^ 2 := by norm_num [sideL]
    have hcoeff : 0 < targetDens * (sideL ^ 2 / 2) := by positivity
    have hdiff : targetDens * ((1732051 / 1000000 : ℝ) / 2 * sideL ^ 2) -
        targetDens * (sq3 / 2 * sideL ^ 2) =
        targetDens * (sideL ^ 2 / 2) * (1732051 / 1000000 - sq3) := by ring
    have hpos_diff : 0 < targetDens * (sideL ^ 2 / 2) * (1732051 / 1000000 - sq3) :=
      mul_pos hcoeff (sub_pos.mpr sq3_lt)
    linarith [hdiff, hpos_diff, hrat, hpi]
  have hdiv_le : targetDens ≤ (sq3 / 2 * sideL ^ 2)⁻¹ * (Real.pi / 4 - 6 * capUb) := by
    rw [inv_mul_eq_div, le_div_iff₀ hdet_pos]
    exact hmul_lt.le
  rw [volume_shiftedTortoise]
  calc
    ENNReal.ofReal targetDens
        ≤ ENNReal.ofReal ((sq3 / 2 * sideL ^ 2)⁻¹ * (Real.pi / 4 - 6 * capUb)) :=
          ENNReal.ofReal_le_ofReal hdiv_le
    _ = ENNReal.ofReal ((sq3 / 2 * sideL ^ 2)⁻¹) *
          ENNReal.ofReal (Real.pi / 4 - 6 * capUb) :=
          ENNReal.ofReal_mul (inv_nonneg.mpr hdet_pos.le)
    _ ≤ ENNReal.ofReal ((sq3 / 2 * sideL ^ 2)⁻¹) * volume tortoise :=
          mul_le_mul_right htort _

private def periodicE : Set (ℝ × ℝ) :=
  {w | (Int.fract w.1, Int.fract w.2) ∈ shiftedTortoise}

private lemma measurableSet_periodicE : MeasurableSet periodicE :=
  measurableSet_shiftedTortoise.preimage
    (measurable_fst.fract.prodMk measurable_snd.fract)

private lemma setLIntegral_Ico_fract_add (f : ℝ → ℝ≥0∞) (c : ℝ) :
    ∫⁻ t in Ico (0 : ℝ) 1, f (Int.fract (c + t)) = ∫⁻ u in Ico (0 : ℝ) 1, f u := by
  let r : ℝ := Int.fract c
  have hr0 : 0 ≤ r := Int.fract_nonneg c
  have hr1 : r < 1 := Int.fract_lt_one c
  have hsplit : Ico (0 : ℝ) 1 = Ico 0 (1 - r) ∪ Ico (1 - r) 1 :=
    (Ico_union_Ico_eq_Ico (by linarith) (by linarith)).symm
  have hdisj : Disjoint (Ico (0 : ℝ) (1 - r)) (Ico (1 - r) 1) :=
    disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.1 h1.2
  conv_lhs => rw [hsplit, lintegral_union measurableSet_Ico hdisj]
  have h1 : ∫⁻ t in Ico (0 : ℝ) (1 - r), f (Int.fract (c + t)) =
      ∫⁻ u in Ico r 1, f u := by
    have hcongr : ∫⁻ t in Ico (0 : ℝ) (1 - r), f (Int.fract (c + t)) =
        ∫⁻ t in Ico (0 : ℝ) (1 - r), f (t + r) := by
      refine setLIntegral_congr_fun measurableSet_Ico fun t ht => ?_
      have hct : c + t = (t + r) + (⌊c⌋ : ℝ) := by
        have := Int.floor_add_fract c
        change (⌊c⌋ : ℝ) + r = c at this
        linarith
      rw [hct, Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    rw [hcongr, ← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico,
      ← lintegral_add_right_eq_self ((Ico r 1).indicator f) r]
    congr 1; ext t
    by_cases ht : t ∈ Ico (0 : ℝ) (1 - r)
    · have ht' : t + r ∈ Ico r 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp [ht, ht']
    · have ht' : t + r ∉ Ico r 1 := fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [ht, ht']
  have h2 : ∫⁻ t in Ico (1 - r) 1, f (Int.fract (c + t)) =
      ∫⁻ u in Ico 0 r, f u := by
    have hcongr : ∫⁻ t in Ico (1 - r) 1, f (Int.fract (c + t)) =
        ∫⁻ t in Ico (1 - r) 1, f (t + (r - 1)) := by
      refine setLIntegral_congr_fun measurableSet_Ico fun t ht => ?_
      have hct : c + t = (t + (r - 1)) + ((⌊c⌋ + 1 : ℤ) : ℝ) := by
        have := Int.floor_add_fract c
        change (⌊c⌋ : ℝ) + r = c at this
        push_cast; linarith
      rw [hct, Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    rw [hcongr, ← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico,
      ← lintegral_add_right_eq_self ((Ico 0 r).indicator f) (r - 1)]
    congr 1; ext t
    by_cases ht : t ∈ Ico (1 - r) 1
    · have ht' : t + (r - 1) ∈ Ico 0 r := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp [ht, ht']
    · have ht' : t + (r - 1) ∉ Ico 0 r := fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [ht, ht']
  have hdisj2 : Disjoint (Ico (0 : ℝ) r) (Ico r 1) :=
    disjoint_left.mpr fun _ ha hb => not_lt_of_ge hb.1 ha.2
  rw [h1, h2, add_comm, ← lintegral_union measurableSet_Ico hdisj2,
    Ico_union_Ico_eq_Ico hr0 hr1.le]

private lemma setLIntegral_unitSq_periodicE (z : ℝ × ℝ) :
    ∫⁻ t in unitSq, periodicE.indicator (1 : ℝ × ℝ → ℝ≥0∞) (z + t) =
      volume shiftedTortoise := by
  have hm : Measurable (fun t : ℝ × ℝ => periodicE.indicator (1 : ℝ × ℝ → ℝ≥0∞) (z + t)) :=
    (measurable_const.indicator measurableSet_periodicE).comp (measurable_const.add measurable_id)
  rw [unitSq, Measure.volume_eq_prod, setLIntegral_prod _ hm.aemeasurable]
  have hrew : ∀ t₁ t₂ : ℝ, periodicE.indicator (1 : ℝ × ℝ → ℝ≥0∞) (z + (t₁, t₂)) =
      shiftedTortoise.indicator (1 : ℝ × ℝ → ℝ≥0∞)
        (Int.fract (z.1 + t₁), Int.fract (z.2 + t₂)) := by
    intro t₁ t₂
    by_cases h : (Int.fract (z.1 + t₁), Int.fract (z.2 + t₂)) ∈ shiftedTortoise
    · have h' : z + (t₁, t₂) ∈ periodicE := h
      simp [h, h']
    · have h' : z + (t₁, t₂) ∉ periodicE := h
      simp [h, h']
  simp_rw [hrew]
  have hinner : ∀ t₁ : ℝ,
      ∫⁻ t₂ in Ico (0 : ℝ) 1,
        shiftedTortoise.indicator (1 : ℝ × ℝ → ℝ≥0∞)
          (Int.fract (z.1 + t₁), Int.fract (z.2 + t₂)) =
      ∫⁻ u₂ in Ico (0 : ℝ) 1,
        shiftedTortoise.indicator (1 : ℝ × ℝ → ℝ≥0∞) (Int.fract (z.1 + t₁), u₂) :=
    fun t₁ => setLIntegral_Ico_fract_add
      (fun u => shiftedTortoise.indicator (1 : ℝ × ℝ → ℝ≥0∞) (Int.fract (z.1 + t₁), u)) z.2
  simp_rw [hinner]
  rw [setLIntegral_Ico_fract_add
    (fun u₁ => ∫⁻ u₂ in Ico (0 : ℝ) 1,
      shiftedTortoise.indicator (1 : ℝ × ℝ → ℝ≥0∞) (u₁, u₂)) z.1]
  have hprod :
      ∫⁻ u₁ in Ico (0 : ℝ) 1, ∫⁻ u₂ in Ico (0 : ℝ) 1,
        shiftedTortoise.indicator (1 : ℝ × ℝ → ℝ≥0∞) (u₁, u₂) =
      ∫⁻ u in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1,
        shiftedTortoise.indicator (1 : ℝ × ℝ → ℝ≥0∞) u ∂(volume.prod volume) :=
    (setLIntegral_prod (μ := volume) (ν := volume)
      (shiftedTortoise.indicator (1 : ℝ × ℝ → ℝ≥0∞))
      (measurable_const.indicator measurableSet_shiftedTortoise).aemeasurable).symm
  rw [hprod, ← Measure.volume_eq_prod,
    ← lintegral_indicator (measurableSet_Ico.prod measurableSet_Ico)]
  have heq : (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1).indicator
      (shiftedTortoise.indicator (1 : ℝ × ℝ → ℝ≥0∞)) = shiftedTortoise.indicator 1 := by
    ext u
    by_cases hu : u ∈ shiftedTortoise
    · have hu' : u ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := shiftedTortoise_subset_unitSq hu
      rw [indicator_of_mem hu', indicator_of_mem hu]
    · simp [hu]
  rw [heq, lintegral_indicator measurableSet_shiftedTortoise]
  simp only [Pi.one_apply, setLIntegral_const, one_mul]

private lemma volume_unitSq : volume unitSq = 1 := by
  rw [unitSq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
  norm_num

private noncomputable def pull (x : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  latInv (WithLp.ofLp x)

private lemma periodicE_dist_ne_one {x y : EuclideanSpace ℝ (Fin 2)} {t : ℝ × ℝ}
    (hx : pull x + t ∈ periodicE) (hy : pull y + t ∈ periodicE) :
    dist x y ≠ 1 := by
  set wx : ℝ × ℝ := pull x + t
  set wy : ℝ × ℝ := pull y + t
  let px : Vec2 := latLin ![Int.fract wx.1 - 1 / 2, Int.fract wx.2 - 1 / 2]
  let py : Vec2 := latLin ![Int.fract wy.1 - 1 / 2, Int.fract wy.2 - 1 / 2]
  have hpx : px ∈ tortoise := hx
  have hpy : py ∈ tortoise := hy
  let i : ℤ := ⌊wx.1⌋ - ⌊wy.1⌋
  let j : ℤ := ⌊wx.2⌋ - ⌊wy.2⌋
  have hd1 : (pull x).1 - (pull y).1 =
      (Int.fract wx.1 - 1 / 2) - (Int.fract wy.1 - 1 / 2) + (i : ℝ) := by
    have h1 := Int.floor_add_fract wx.1
    have h2 := Int.floor_add_fract wy.1
    have hsub : (pull x).1 - (pull y).1 = wx.1 - wy.1 := by simp [wx, wy]
    simp only [i, Int.cast_sub]; linarith
  have hd2 : (pull x).2 - (pull y).2 =
      (Int.fract wx.2 - 1 / 2) - (Int.fract wy.2 - 1 / 2) + (j : ℝ) := by
    have h1 := Int.floor_add_fract wx.2
    have h2 := Int.floor_add_fract wy.2
    have hsub : (pull x).2 - (pull y).2 = wx.2 - wy.2 := by simp [wx, wy]
    simp only [j, Int.cast_sub]; linarith
  have hpx0 : px 0 = sideL * (Int.fract wx.1 - 1 / 2) + sideL / 2 * (Int.fract wx.2 - 1 / 2) := by
    simpa [px] using latLin_zero ![Int.fract wx.1 - 1 / 2, Int.fract wx.2 - 1 / 2]
  have hpy0 : py 0 = sideL * (Int.fract wy.1 - 1 / 2) + sideL / 2 * (Int.fract wy.2 - 1 / 2) := by
    simpa [py] using latLin_zero ![Int.fract wy.1 - 1 / 2, Int.fract wy.2 - 1 / 2]
  have hpx1 : px 1 = sideL * sq3 / 2 * (Int.fract wx.2 - 1 / 2) := by
    simpa [px] using latLin_one ![Int.fract wx.1 - 1 / 2, Int.fract wx.2 - 1 / 2]
  have hpy1 : py 1 = sideL * sq3 / 2 * (Int.fract wy.2 - 1 / 2) := by
    simpa [py] using latLin_one ![Int.fract wy.1 - 1 / 2, Int.fract wy.2 - 1 / 2]
  have hrecx0 : sideL * (pull x).1 + sideL / 2 * (pull x).2 = x 0 :=
    latInv_recover_zero (WithLp.ofLp x)
  have hrecy0 : sideL * (pull y).1 + sideL / 2 * (pull y).2 = y 0 :=
    latInv_recover_zero (WithLp.ofLp y)
  have hrecx1 : sideL * sq3 / 2 * (pull x).2 = x 1 :=
    latInv_recover_one (WithLp.ofLp x)
  have hrecy1 : sideL * sq3 / 2 * (pull y).2 = y 1 :=
    latInv_recover_one (WithLp.ofLp y)
  have hdx : x 0 - y 0 = px 0 - py 0 + (sideL * (i : ℝ) + sideL / 2 * (j : ℝ)) := by
    linear_combination -hrecx0 + hrecy0 - hpx0 + hpy0 + sideL * hd1 + (sideL / 2) * hd2
  have hdy : x 1 - y 1 = px 1 - py 1 + sideL * sq3 / 2 * (j : ℝ) := by
    linear_combination -hrecx1 + hrecy1 - hpx1 + hpy1 + (sideL * sq3 / 2) * hd2
  have hsq_ne : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≠ 1 := by
    rw [hdx, hdy]
    exact tortoise_lattice_avoid_one hpx hpy i j
  intro hdist
  apply hsq_ne
  have hdsq : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
    simp [Real.dist_eq]
  rw [← hdsq, hdist, one_pow]

private lemma exists_large_unit_dist_free (n : ℕ) (X : Finset (EuclideanSpace ℝ (Fin 2)))
    (hX : X.card = n) :
    ∃ Y ⊆ X, ⌈targetDens * (n : ℝ)⌉₊ ≤ Y.card ∧
      ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → dist x y ≠ 1 := by
  classical
  set m : ℕ := ⌈targetDens * (n : ℝ)⌉₊
  by_cases hm0 : m = 0
  · exact ⟨∅, Finset.empty_subset X, by simp [hm0], by simp⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    let Y (t : ℝ × ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
      X.filter (fun x => pull x + t ∈ periodicE)
    suffices h : ∃ t ∈ unitSq, m ≤ (Y t).card by
      rcases h with ⟨t, _, hcard⟩
      refine ⟨Y t, Finset.filter_subset _ X, hcard, ?_⟩
      intro x hx y hy _
      exact periodicE_dist_ne_one (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    by_contra hno
    simp only [not_exists, not_and, not_le] at hno
    have hle_pt : ∀ t ∈ unitSq, ((Y t).card : ℝ≥0∞) ≤ ((m - 1 : ℕ) : ℝ≥0∞) := by
      intro t ht
      exact_mod_cast Nat.le_sub_one_of_lt (hno t ht)
    have hcard_eq : ∀ t : ℝ × ℝ, ((Y t).card : ℝ≥0∞) =
        ∑ x ∈ X, periodicE.indicator (1 : ℝ × ℝ → ℝ≥0∞) (pull x + t) := by
      intro t
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : pull x + t ∈ periodicE <;> simp [hx]
    have hsum_int :
        ∫⁻ t in unitSq, ((Y t).card : ℝ≥0∞) = (n : ℝ≥0∞) * volume shiftedTortoise := by
      simp_rw [hcard_eq]
      have hmeas_sum : ∀ x ∈ X,
          Measurable (fun t : ℝ × ℝ => periodicE.indicator (1 : ℝ × ℝ → ℝ≥0∞) (pull x + t)) :=
        fun x _ => (measurable_const.indicator measurableSet_periodicE).comp
          (measurable_const.add measurable_id)
      rw [lintegral_finsetSum X hmeas_sum]
      simp_rw [setLIntegral_unitSq_periodicE]
      rw [Finset.sum_const, hX, nsmul_eq_mul]
    have hupper : ∫⁻ t in unitSq, ((Y t).card : ℝ≥0∞) ≤ ((m - 1 : ℕ) : ℝ≥0∞) := by
      calc
        ∫⁻ t in unitSq, ((Y t).card : ℝ≥0∞)
            ≤ ∫⁻ _ in unitSq, ((m - 1 : ℕ) : ℝ≥0∞) := setLIntegral_mono measurable_const hle_pt
        _ = ((m - 1 : ℕ) : ℝ≥0∞) * volume unitSq := setLIntegral_const _ _
        _ = ((m - 1 : ℕ) : ℝ≥0∞) := by rw [volume_unitSq, mul_one]
    have hlt_real : ((m - 1 : ℕ) : ℝ) < targetDens * (n : ℝ) :=
      Nat.lt_ceil.mp (Nat.sub_lt hm_pos Nat.one_pos)
    have htd_nn : 0 ≤ targetDens := by norm_num [targetDens, targetEps]
    have htn_pos : 0 < targetDens * (n : ℝ) :=
      lt_of_le_of_lt (Nat.cast_nonneg _) hlt_real
    have hlt_enn : ((m - 1 : ℕ) : ℝ≥0∞) < (n : ℝ≥0∞) * volume shiftedTortoise := by
      calc
        ((m - 1 : ℕ) : ℝ≥0∞)
            = ENNReal.ofReal ((m - 1 : ℕ) : ℝ) := (ENNReal.ofReal_natCast _).symm
        _ < ENNReal.ofReal (targetDens * (n : ℝ)) :=
            (ENNReal.ofReal_lt_ofReal_iff htn_pos).mpr hlt_real
        _ = (n : ℝ≥0∞) * ENNReal.ofReal targetDens := by
            rw [mul_comm, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
        _ ≤ (n : ℝ≥0∞) * volume shiftedTortoise :=
            mul_le_mul_right volume_shiftedTortoise_ge _
    exact not_lt_of_ge (hsum_int ▸ hupper) hlt_enn

private lemma bddAbove_indep_set (n : ℕ) :
    BddAbove {m : ℕ | ∀ X : Finset (EuclideanSpace ℝ (Fin 2)), X.card = n →
      ∃ Y ⊆ X, m ≤ Y.card ∧ ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → dist x y ≠ 1} := by
  refine ⟨n, ?_⟩
  intro m hm
  let pts : ℕ → EuclideanSpace ℝ (Fin 2) := fun k => WithLp.toLp 2 ![(k : ℝ), 0]
  have hinj : Function.Injective pts := by
    intro k₁ k₂ h
    have h0 : WithLp.ofLp (pts k₁) 0 = WithLp.ofLp (pts k₂) 0 :=
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) => WithLp.ofLp p 0) h
    simp only [pts, Matrix.cons_val_zero] at h0
    exact Nat.cast_injective h0
  let X0 : Finset (EuclideanSpace ℝ (Fin 2)) := (Finset.range n).image pts
  have hcard : X0.card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  rcases hm X0 hcard with ⟨Y, hYX, hmY, _⟩
  exact hmY.trans ((Finset.card_le_card hYX).trans hcard.le)

private theorem erdos_1070 :
(
letI := Classical.propDecidable;
let Plane := EuclideanSpace ℝ (Fin 2);
let f (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∀ X : Finset Plane, X.card = n →
    ∃ Y ⊆ X, m ≤ Y.card ∧ ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → dist x y ≠ 1};
∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in Filter.atTop, (0.22936 + ε) * (n : ℝ) ≤ (f n : ℝ)
) := by
  refine ⟨targetEps, by norm_num [targetEps], Filter.Eventually.of_forall fun n => ?_⟩
  have hm : ⌈targetDens * (n : ℝ)⌉₊ ≤
      sSup {m : ℕ | ∀ X : Finset (EuclideanSpace ℝ (Fin 2)), X.card = n →
        ∃ Y ⊆ X, m ≤ Y.card ∧ ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → dist x y ≠ 1} :=
    le_csSup (bddAbove_indep_set n) (fun X hX => exists_large_unit_dist_free n X hX)
  have hceil : targetDens * (n : ℝ) ≤ (⌈targetDens * (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  exact hceil.trans (Nat.cast_le.mpr hm)

end Erdos1070Croft

theorem Conjectures.Erdos.P1070 :
(
letI := Classical.propDecidable;
let Plane := EuclideanSpace ℝ (Fin 2);
let f (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∀ X : Finset Plane, X.card = n →
    ∃ Y ⊆ X, m ≤ Y.card ∧ ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → dist x y ≠ 1};
∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in Filter.atTop, (0.22936 + ε) * (n : ℝ) ≤ (f n : ℝ)
) :=
  Erdos1070Croft.erdos_1070
