import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.FieldTheory.PurelyInseparable.Tower
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.RingTheory.Valuation.LocalSubring
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T15

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.DegreeOneReduction
section
section
open TauCeti
namespace WeierstrassCurve.Affine
variable {F K : Type*} [Field F] [Field K] [Algebra F K] (W : Affine F) (w : Place F K)
section Valuation
variable {w}
private theorem valuation_add_algebraMap_eq_one {z : K} (hz : w.valuation z < 1) {c : F}
    (hc : c ≠ 0) : w.valuation (z + algebraMap F K c) = 1 := by
  have h1 := Valuation.IsTrivialOn.eq_one (v := w.valuation) c hc
  rw [Valuation.map_add_eq_of_lt_right _ (hz.trans_eq h1.symm), h1]
private theorem valuation_mul_lt_one_of_lt_one {z m : K} (hz : w.valuation z < 1)
    (hm : m ∈ w.integers) : w.valuation (z * m) < 1 :=
  (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le hz (w.mem_integers_iff.mp hm))
private theorem valuation_mul_lt_one_of_mem_integers {m z : K} (hm : m ∈ w.integers)
    (hz : w.valuation z < 1) : w.valuation (m * z) < 1 := by
  rw [mul_comm]
  exact valuation_mul_lt_one_of_lt_one hz hm
private theorem mem_integers_of_valuation_sub_lt_one {z : K} {c : F}
    (h : w.valuation (z - algebraMap F K c) < 1) : z ∈ w.integers := by
  simpa using add_mem (w.mem_integers_iff.mpr h.le) (w.algebraMap_mem_integers c)
end Valuation
private theorem slope_mul_eq {x₁ y₁ : K} (h₁ : (W⁄K).toAffine.Equation x₁ y₁) {a b' : F}
    (hQ : W.Equation a b') (hx : x₁ ≠ algebraMap F K a) :
    (y₁ - algebraMap F K b') / (x₁ - algebraMap F K a) *
        (y₁ + algebraMap F K b' + algebraMap F K W.a₁ * x₁ + algebraMap F K W.a₃) =
      x₁ ^ 2 + x₁ * algebraMap F K a + algebraMap F K a ^ 2 +
        algebraMap F K W.a₂ * (x₁ + algebraMap F K a) + algebraMap F K W.a₄ -
        algebraMap F K W.a₁ * algebraMap F K b' := by
  have hchord : (y₁ - algebraMap F K b') *
      (y₁ + algebraMap F K b' + algebraMap F K W.a₁ * x₁ + algebraMap F K W.a₃) =
      (x₁ - algebraMap F K a) * (x₁ ^ 2 + x₁ * algebraMap F K a + algebraMap F K a ^ 2 +
        algebraMap F K W.a₂ * (x₁ + algebraMap F K a) + algebraMap F K W.a₄ -
        algebraMap F K W.a₁ * algebraMap F K b') :=
    Y_sub_Y_mul_Y_add_Y_eq h₁ ((W.map_equation (algebraMap F K).injective a b').mpr hQ)
  rw [div_mul_eq_mul_div, hchord, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hx)]
private theorem valuation_sub_lt_one_of_one_lt_slope {x₁ y₁ : K}
    (h₁ : (W⁄K).toAffine.Equation x₁ y₁) {a b : F} (hQ : W.Equation a b)
    (hx₁ : w.valuation x₁ ≤ 1) (hy₁ : w.valuation y₁ ≤ 1) (hx : x₁ ≠ algebraMap F K a)
    (hl : 1 < w.valuation ((y₁ - algebraMap F K (W.negY a b)) / (x₁ - algebraMap F K a))) :
    w.valuation (x₁ - algebraMap F K a) < 1 ∧ w.valuation (y₁ - algebraMap F K b) < 1 := by
  set v := w.valuation
  have hx₁m : x₁ ∈ w.integers := w.mem_integers_iff.mpr hx₁
  have hy₁m : y₁ ∈ w.integers := w.mem_integers_iff.mpr hy₁
  have hsl := slope_mul_eq W h₁ ((W.equation_neg a b).mpr hQ) hx
  set b' := W.negY a b with hb'
  have hxlt : v (x₁ - algebraMap F K a) < 1 := by
    by_contra hge
    push Not at hge
    rw [map_div₀, le_antisymm (v.map_sub_le hx₁
      (Valuation.IsTrivialOn.valuation_algebraMap_le_one v a)) hge, div_one] at hl
    exact hl.not_ge (v.map_sub_le hy₁ (Valuation.IsTrivialOn.valuation_algebraMap_le_one v b'))
  refine ⟨hxlt, ?_⟩
  by_contra hge
  push Not at hge
  have hy1 : v (y₁ - algebraMap F K b) = 1 :=
    le_antisymm (v.map_sub_le hy₁ (Valuation.IsTrivialOn.valuation_algebraMap_le_one v b)) hge
  have hy'lt : v (y₁ - algebraMap F K b') < 1 := by
    have hfib : (y₁ - algebraMap F K b) * (y₁ - algebraMap F K b') =
        (x₁ - algebraMap F K a) * (x₁ ^ 2 + x₁ * algebraMap F K a + algebraMap F K a ^ 2 +
          (W⁄K).a₂ * (x₁ + algebraMap F K a) + (W⁄K).a₄ - (W⁄K).a₁ * y₁) := by
      rw [hb', ← W.map_negY (algebraMap F K) a b]
      exact Y_sub_Y_mul_Y_sub_negY_eq h₁ ((W.map_equation (algebraMap F K).injective a b).mpr hQ)
    have := congrArg v hfib
    rw [map_mul, hy1, one_mul] at this
    rw [this]
    exact valuation_mul_lt_one_of_lt_one hxlt (by
      apply_rules [add_mem, sub_mem, mul_mem, pow_mem, w.algebraMap_mem_integers])
  have hne : b' - b ≠ 0 := fun h0 ↦ by
    rw [sub_eq_zero.mp h0] at hy'lt
    exact absurd hy1 hy'lt.ne
  have hD1 : v (y₁ + algebraMap F K b' + algebraMap F K W.a₁ * x₁ + algebraMap F K W.a₃) = 1 := by
    rw [show y₁ + algebraMap F K b' + algebraMap F K W.a₁ * x₁ + algebraMap F K W.a₃ =
        (y₁ - algebraMap F K b' + algebraMap F K W.a₁ * (x₁ - algebraMap F K a)) +
          algebraMap F K (b' - b) by simp only [hb', negY, map_sub, map_neg, map_mul]; ring]
    exact valuation_add_algebraMap_eq_one (v.map_add_lt hy'lt
      (valuation_mul_lt_one_of_mem_integers (w.algebraMap_mem_integers _) hxlt)) hne
  have := congrArg v hsl
  rw [map_mul, hD1, mul_one] at this
  exact (this ▸ hl).not_ge (w.mem_integers_iff.mp (by
    apply_rules [add_mem, sub_mem, mul_mem, pow_mem, w.algebraMap_mem_integers]))
private theorem one_lt_slope_of_negY_eq {x₁ y₁ : K} (h₁ : (W⁄K).toAffine.Equation x₁ y₁)
    {a b : F} (hQ : W.Nonsingular a b) (hx₁ : w.valuation x₁ ≤ 1) (hx : x₁ ≠ algebraMap F K a)
    (hbb : W.negY a b = b) (hxlt : w.valuation (x₁ - algebraMap F K a) < 1)
    (hylt : w.valuation (y₁ - algebraMap F K b) < 1) :
    1 < w.valuation ((y₁ - algebraMap F K b) / (x₁ - algebraMap F K a)) := by
  set v := w.valuation
  have hx₁m : x₁ ∈ w.integers := w.mem_integers_iff.mpr hx₁
  have hsl := slope_mul_eq W h₁ hQ.1 hx
  set M := x₁ ^ 2 + x₁ * algebraMap F K a + algebraMap F K a ^ 2 +
    algebraMap F K W.a₂ * (x₁ + algebraMap F K a) + algebraMap F K W.a₄ -
    algebraMap F K W.a₁ * algebraMap F K b with hM
  have hDlt : v (y₁ + algebraMap F K b + algebraMap F K W.a₁ * x₁ + algebraMap F K W.a₃) < 1 := by
    have h2 := congrArg (algebraMap F K) hbb
    simp only [negY, map_sub, map_neg, map_mul] at h2
    rw [show y₁ + algebraMap F K b + algebraMap F K W.a₁ * x₁ + algebraMap F K W.a₃ =
        (y₁ - algebraMap F K b) + algebraMap F K W.a₁ * (x₁ - algebraMap F K a) by
      linear_combination -h2]
    exact v.map_add_lt hylt
      (valuation_mul_lt_one_of_mem_integers (w.algebraMap_mem_integers _) hxlt)
  have hM₀ : 3 * a ^ 2 + 2 * W.a₂ * a + W.a₄ - W.a₁ * b ≠ 0 := by
    have hns := (W.nonsingular_iff a b).mp hQ
    rw [negY] at hbb
    exact sub_ne_zero.mpr (Ne.symm (hns.2.resolve_right (not_not.mpr hbb.symm)))
  have hM1 : v M = 1 := by
    rw [show M = (x₁ - algebraMap F K a) * (x₁ + 2 * algebraMap F K a + algebraMap F K W.a₂) +
        algebraMap F K (3 * a ^ 2 + 2 * W.a₂ * a + W.a₄ - W.a₁ * b) by
      rw [hM]; simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]; ring]
    exact valuation_add_algebraMap_eq_one (valuation_mul_lt_one_of_lt_one hxlt
      (by apply_rules [add_mem, mul_mem, w.algebraMap_mem_integers, ofNat_mem])) hM₀
  have := congrArg v hsl
  rw [map_mul, hM1] at this
  exact not_le.mp fun hle ↦ ((mul_comm _ _).trans_lt (mul_lt_one_of_lt_of_le hDlt hle)).ne this
private theorem one_lt_valuation_slope_iff {x₁ y₁ : K} (h₁ : (W⁄K).toAffine.Equation x₁ y₁)
    {a b : F} (hQ : W.Nonsingular a b) (hx₁ : w.valuation x₁ ≤ 1) (hy₁ : w.valuation y₁ ≤ 1)
    (hx : x₁ ≠ algebraMap F K a) :
    1 < w.valuation ((y₁ - algebraMap F K (W.negY a b)) / (x₁ - algebraMap F K a)) ↔
      w.valuation (x₁ - algebraMap F K a) < 1 ∧ w.valuation (y₁ - algebraMap F K b) < 1 := by
  refine ⟨valuation_sub_lt_one_of_one_lt_slope W w h₁ hQ.1 hx₁ hy₁ hx, fun ⟨hxlt, hylt⟩ ↦ ?_⟩
  by_cases hbb : W.negY a b = b
  · rw [hbb]
    exact one_lt_slope_of_negY_eq W w h₁ hQ hx₁ hx hbb hxlt hylt
  have hnum : w.valuation (y₁ - algebraMap F K (W.negY a b)) = 1 := by
    rw [show y₁ - algebraMap F K (W.negY a b) =
        (y₁ - algebraMap F K b) + algebraMap F K (b - W.negY a b) by rw [map_sub]; ring]
    exact valuation_add_algebraMap_eq_one hylt (sub_ne_zero.mpr (Ne.symm hbb))
  rw [map_div₀, hnum, lt_div_iff₀ ((w.valuation.pos_iff).mpr (sub_ne_zero.mpr hx)), one_mul]
  exact hxlt
theorem nonsingular_of_valuation_sub_lt_one [W.IsElliptic] {x y : K}
    (h : (W⁄K).toAffine.Equation x y) {a b : F} (ha : w.valuation (x - algebraMap F K a) < 1)
    (hb : w.valuation (y - algebraMap F K b) < 1) : W.Nonsingular a b := by
  set v := w.valuation
  set δ := b ^ 2 + W.a₁ * a * b + W.a₃ * b - (a ^ 3 + W.a₂ * a ^ 2 + W.a₄ * a + W.a₆) with hδ
  have hxm := mem_integers_of_valuation_sub_lt_one ha
  have hym := mem_integers_of_valuation_sub_lt_one hb
  have heq := (equation_iff _ _).mp h
  have hδK : algebraMap F K δ = -((y - algebraMap F K b) * (y + algebraMap F K b +
      algebraMap F K W.a₁ * x + algebraMap F K W.a₃) + algebraMap F K W.a₁ * algebraMap F K b *
      (x - algebraMap F K a) - (x - algebraMap F K a) * (x ^ 2 + x * algebraMap F K a +
      algebraMap F K a ^ 2 + algebraMap F K W.a₂ * (x + algebraMap F K a) +
      algebraMap F K W.a₄)) := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at heq
    simp only [hδ, map_sub, map_add, map_mul, map_pow]
    linear_combination heq
  have hδ0 : δ = 0 := by
    by_contra hne
    refine absurd (Valuation.IsTrivialOn.eq_one (v := v) δ hne) (ne_of_lt ?_)
    rw [hδK, Valuation.map_neg]
    refine v.map_sub_lt (v.map_add_lt ?_ ?_) ?_
    · exact valuation_mul_lt_one_of_lt_one hb (by
        apply_rules [add_mem, mul_mem, w.algebraMap_mem_integers])
    · exact valuation_mul_lt_one_of_mem_integers (by
        apply_rules [mul_mem, w.algebraMap_mem_integers]) ha
    · exact valuation_mul_lt_one_of_lt_one ha (by
        apply_rules [add_mem, mul_mem, pow_mem, w.algebraMap_mem_integers])
  exact (equation_iff_nonsingular).mp ((equation_iff _ _).mpr
    (by rw [hδ, sub_eq_zero] at hδ0; exact hδ0))
private theorem nonsingular_of_nonsingular_algebraMap {a b : F}
    (h : (W⁄K).toAffine.Nonsingular (algebraMap F K a) (algebraMap F K b)) :
    (W⁄F).toAffine.Nonsingular a b :=
  (W.map_nonsingular (algebraMap F F).injective a b).mpr
    ((W.map_nonsingular (algebraMap F K).injective a b).mp h)
private theorem some_algebraMap_eq_baseChange [DecidableEq F] [DecidableEq K] {a b : F}
    (h : (W⁄K).toAffine.Nonsingular (algebraMap F K a) (algebraMap F K b)) :
    Point.some _ _ h =
      Point.baseChange (W' := W) F K (.some a b (nonsingular_of_nonsingular_algebraMap W h)) := by
  rw [Point.baseChange, Point.map_some]
  simp only [Algebra.ofId_apply]
variable [DecidableEq K] [W.IsElliptic]
private theorem some_sub_some_mem_polePoints_iff_of_X_eq {y₁ : K} {a b : F}
    (h₁ : (W⁄K).toAffine.Nonsingular (algebraMap F K a) y₁)
    (hQK : (W⁄K).toAffine.Nonsingular (algebraMap F K a) (algebraMap F K b)) :
    Point.some (algebraMap F K a) y₁ h₁ - Point.some (algebraMap F K a) (algebraMap F K b) hQK ∈
        polePoints W w ↔ w.valuation (y₁ - algebraMap F K b) < 1 := by
  classical
  by_cases hy : y₁ = algebraMap F K b
  · subst hy
    simp only [sub_self, map_zero, zero_lt_one, iff_true]
    exact zero_mem _
  obtain rfl : y₁ = algebraMap F K (W.negY a b) :=
    ((Y_eq_of_X_eq h₁.1 hQK.1 rfl).resolve_left hy).trans (W.map_negY (algebraMap F K) a b)
  have hbb : W.negY a b ≠ b := fun h ↦ hy (by rw [h])
  rw [some_algebraMap_eq_baseChange W h₁, some_algebraMap_eq_baseChange W hQK, ← map_sub,
    baseChange_mem_polePoints_iff, sub_eq_zero, ← map_sub,
    Valuation.IsTrivialOn.eq_one _ (sub_ne_zero.mpr hbb)]
  simp only [Point.some.injEq, true_and, hbb, lt_self_iff_false]
private theorem some_sub_algebraMap_mem_polePoints_iff {x₁ y₁ : K}
    (h₁ : (W⁄K).toAffine.Nonsingular x₁ y₁) {a b : F}
    (hQK : (W⁄K).toAffine.Nonsingular (algebraMap F K a) (algebraMap F K b)) :
    Point.some x₁ y₁ h₁ - Point.some (algebraMap F K a) (algebraMap F K b) hQK ∈
        polePoints W w ↔
      w.valuation (x₁ - algebraMap F K a) < 1 ∧ w.valuation (y₁ - algebraMap F K b) < 1 := by
  classical
  set v := w.valuation
  by_cases hx : x₁ = algebraMap F K a
  · subst hx
    simp only [sub_self, map_zero, zero_lt_one, true_and]
    exact some_sub_some_mem_polePoints_iff_of_X_eq W w h₁ hQK
  by_cases hx₁ : 1 < v x₁
  ·
    have hxa : v (x₁ - algebraMap F K a) = v x₁ := Valuation.map_sub_eq_of_lt_left _
      ((Valuation.IsTrivialOn.valuation_algebraMap_le_one v a).trans_lt hx₁)
    refine ⟨fun h ↦ ?_, fun h ↦ absurd (hxa ▸ h.1) (not_lt.mpr hx₁.le)⟩
    have hA : Point.some x₁ y₁ h₁ ∈ polePoints W w :=
      (mem_polePoints_iff _ _ _).mpr (Or.inr (by rwa [Point.xCoord_some]))
    have hQm := sub_mem hA h
    rw [sub_sub_cancel, some_algebraMap_eq_baseChange W hQK, baseChange_mem_polePoints_iff] at hQm
    exact absurd hQm (Point.some_ne_zero _)
  push Not at hx₁
  have hy₁ : v y₁ ≤ 1 := valuation_y_le_one_of_valuation_x_le_one v h₁.1 hx₁
  have hnegY : (W⁄K).toAffine.negY (algebraMap F K a) (algebraMap F K b) =
      algebraMap F K (W.negY a b) := W.map_negY (algebraMap F K) a b
  rw [sub_eq_add_neg, Point.neg_some, Point.add_of_X_ne hx]
  simp only [mem_polePoints_iff, reduceCtorEq, false_or, Point.xCoord_some]
  rw [slope_of_X_ne hx, hnegY, addX]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂]
  rw [sub_sub, sub_sub, Valuation.one_lt_map_sq_add_mul_sub_iff v
    (Valuation.IsTrivialOn.valuation_algebraMap_le_one v _)
    (v.map_add_le (Valuation.IsTrivialOn.valuation_algebraMap_le_one v _)
      (v.map_add_le hx₁ (Valuation.IsTrivialOn.valuation_algebraMap_le_one v _)))]
  exact one_lt_valuation_slope_iff W w h₁.1
    ((W.map_nonsingular (algebraMap F K).injective a b).mp hQK) hx₁ hy₁ hx
variable [DecidableEq F]
theorem some_sub_baseChange_mem_polePoints_iff {x₁ y₁ : K}
    (h₁ : (W⁄K).toAffine.Nonsingular x₁ y₁) {a b : F} (hQ : (W⁄F).toAffine.Nonsingular a b) :
    Point.some x₁ y₁ h₁ - Point.baseChange (W' := W) F K (.some a b hQ) ∈ polePoints W w ↔
      w.valuation (x₁ - algebraMap F K a) < 1 ∧ w.valuation (y₁ - algebraMap F K b) < 1 := by
  rw [Point.baseChange, Point.map_some]
  simp only [Algebra.ofId_apply]
  exact some_sub_algebraMap_mem_polePoints_iff W w h₁ _
theorem exists_sub_mem_polePoints (hw : w.degree = 1) (A : (W⁄K).toAffine.Point) :
    ∃ Q : (W⁄F).toAffine.Point, A - Point.baseChange (W' := W) F K Q ∈ polePoints W w := by
  rcases A with _ | ⟨x, y, h⟩
  · exact ⟨0, by rw [map_zero, sub_zero]; exact zero_mem _⟩
  by_cases hx : 1 < w.valuation x
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero, mem_polePoints_iff, Point.xCoord_some]
    exact Or.inr hx
  push Not at hx
  have hy : w.valuation y ≤ 1 := valuation_y_le_one_of_valuation_x_le_one _ h.1 hx
  obtain ⟨a, ha⟩ := (w.degree_eq_one_iff_forall_exists_valuation_sub_lt_one).mp hw x
    (w.mem_integers_iff.mpr hx)
  obtain ⟨b, hb⟩ := (w.degree_eq_one_iff_forall_exists_valuation_sub_lt_one).mp hw y
    (w.mem_integers_iff.mpr hy)
  have habF : (W⁄F).toAffine.Nonsingular a b :=
    (W.map_nonsingular (algebraMap F F).injective a b).mpr
      (nonsingular_of_valuation_sub_lt_one W w h.1 ha hb)
  exact ⟨.some a b habF, (some_sub_baseChange_mem_polePoints_iff W w h habF).mpr ⟨ha, hb⟩⟩
variable {w} (hw : w.degree = 1)
noncomputable def reductionOfDegreeEqOne : (W⁄K).toAffine.Point →+ (W⁄F).toAffine.Point where
  toFun A := (exists_sub_mem_polePoints W w hw A).choose
  map_zero' := eq_of_sub_mem_polePoints W w (exists_sub_mem_polePoints W w hw 0).choose_spec
    (by rw [map_zero, sub_zero]; exact zero_mem _)
  map_add' A B := by
    refine eq_of_sub_mem_polePoints W w (exists_sub_mem_polePoints W w hw (A + B)).choose_spec ?_
    rw [map_add, add_sub_add_comm]
    exact add_mem (exists_sub_mem_polePoints W w hw A).choose_spec
      (exists_sub_mem_polePoints W w hw B).choose_spec
theorem sub_reductionOfDegreeEqOne_mem_polePoints (A : (W⁄K).toAffine.Point) :
    A - Point.baseChange (W' := W) F K (reductionOfDegreeEqOne W hw A) ∈ polePoints W w :=
  (exists_sub_mem_polePoints W w hw A).choose_spec
theorem reductionOfDegreeEqOne_eq_iff {A : (W⁄K).toAffine.Point} {Q : (W⁄F).toAffine.Point} :
    reductionOfDegreeEqOne W hw A = Q ↔ A - Point.baseChange (W' := W) F K Q ∈ polePoints W w :=
  ⟨fun h ↦ h ▸ sub_reductionOfDegreeEqOne_mem_polePoints W hw A,
    eq_of_sub_mem_polePoints W w (sub_reductionOfDegreeEqOne_mem_polePoints W hw A)⟩
theorem reductionOfDegreeEqOne_some {x y : K} (h : (W⁄K).toAffine.Nonsingular x y) {a b : F}
    (ha : w.valuation (x - algebraMap F K a) < 1) (hb : w.valuation (y - algebraMap F K b) < 1) :
    reductionOfDegreeEqOne W hw (.some x y h) = .some a b
      ((W.map_nonsingular (algebraMap F F).injective a b).mpr
        (nonsingular_of_valuation_sub_lt_one W w h.1 ha hb)) :=
  (reductionOfDegreeEqOne_eq_iff W hw).mpr
    ((some_sub_baseChange_mem_polePoints_iff W w h _).mpr ⟨ha, hb⟩)
@[simp]
theorem reductionOfDegreeEqOne_baseChange (Q : (W⁄F).toAffine.Point) :
    reductionOfDegreeEqOne W hw (Point.baseChange (W' := W) F K Q) = Q := by
  rw [reductionOfDegreeEqOne_eq_iff, sub_self]
  exact zero_mem _
@[simp]
theorem ker_reductionOfDegreeEqOne : (reductionOfDegreeEqOne W hw).ker = polePoints W w := by
  ext A
  rw [AddMonoidHom.mem_ker, reductionOfDegreeEqOne_eq_iff, map_zero, sub_zero]
end WeierstrassCurve.Affine
end
end

-- TauCeti.Algebra.Algebra.Tower
section
section
variable {R S A B C : Type*} [CommSemiring R] [CommSemiring S] [Semiring A] [Semiring B]
  [Semiring C] [Algebra R S] [Algebra S A] [Algebra S B] [Algebra S C] [Algebra R A] [Algebra R B]
  [Algebra R C] [IsScalarTower R S A] [IsScalarTower R S B] [IsScalarTower R S C]
@[simp]
theorem AlgHom.restrictScalars_comp (f : B →ₐ[S] C) (g : A →ₐ[S] B) :
    (f.comp g).restrictScalars R = (f.restrictScalars R).comp (g.restrictScalars R) :=
  rfl
theorem IsScalarTower.of_algebraMap_rightInverse [Algebra S R]
    (h : Function.RightInverse (algebraMap S R) (algebraMap R S)) : IsScalarTower S R A :=
  .of_algebraMap_eq fun x ↦ by rw [IsScalarTower.algebraMap_apply R S A, h x]
theorem Algebra.restrictScalars_eq : Algebra.restrictScalars R S A = ‹Algebra R A› :=
  Algebra.algebra_ext _ _ fun r ↦ (IsScalarTower.algebraMap_apply R S A r).symm
theorem AlgEquiv.toRingEquiv_algebraMap_of_tower (e : A ≃ₐ[S] B) (c : R) :
    e.toRingEquiv (algebraMap R A c) = algebraMap R B (RingEquiv.refl R c) :=
  (e.restrictScalars R).commutes c
end
end

-- TauCeti.RingTheory.Valuation.NontrivialComap
section
section
namespace Valuation
variable {K L Γ₀ : Type*} [CommRing K] [Ring L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀]
theorem isNontrivial_comap_algebraMap [Algebra.IsIntegral K L] (v : Valuation L Γ₀)
    [v.IsNontrivial] : (v.comap (algebraMap K L)).IsNontrivial := by
  by_contra hcon
  have htriv (k : K) (hk : v (algebraMap K L k) ≠ 0) : v (algebraMap K L k) = 1 :=
    of_not_not fun h ↦ hcon ⟨k, hk, h⟩
  obtain ⟨x, hx0, hx1⟩ := ‹v.IsNontrivial›.exists_val_nontrivial
  obtain ⟨p, hp, hpx⟩ := Algebra.IsIntegral.isIntegral (R := K) x
  rw [Polynomial.eval₂_eq_sum_range] at hpx
  obtain ⟨i, -, j, -, hij, hi, hj, heq⟩ := v.exists_map_eq_of_map_sum_eq_zero
    (Finset.self_mem_range_succ p.natDegree) (by simp [hp.coeff_natDegree, hx0])
    ((congrArg v hpx).trans (map_zero v))
  simp only [map_mul, map_pow] at hi hj heq
  rw [htriv _ (left_ne_zero_of_mul hi), htriv _ (left_ne_zero_of_mul hj), one_mul,
    one_mul] at heq
  exact hij (pow_right_injective₀ (zero_lt_iff.mpr hx0) hx1 heq)
end Valuation
end
end

-- TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
section
section
open IsDedekindDomain
open scoped WithZero
open scoped nonZeroDivisors
noncomputable local instance instLiftalgebraAt629L4 (R0 : Type*) [CommRing R0] (K0 : Type*) [Field K0]
    [Algebra R0 K0] [FaithfulSMul R0 K0] : Algebra (FractionRing R0) K0 :=
  FractionRing.liftAlgebra R0 K0
noncomputable local instance instIsscalartower_liftalgebraAt629L4 (R0 : Type*) [CommRing R0] (K0 : Type*) [Field K0]
    [Algebra R0 K0] [FaithfulSMul R0 K0] : IsScalarTower R0 (FractionRing R0) K0 :=
  FractionRing.isScalarTower_liftAlgebra R0 K0
open Polynomial hiding map_ne_zero
namespace TauCeti
namespace Place
universe u u' v v'
variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field F] [Algebra k F]
section LocalModel
variable (F') (P : Place k F)
section
variable [Semiring F'] [Algebra F F']
noncomputable abbrev algebraIntegersExtension : Algebra (P.integers) F' :=
  Algebra.compHom F' (algebraMap (P.integers) F)
noncomputable local instance (priority := 10) instAlgebraintegersextensionAt629L16 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    Algebra P0.integers E0 :=
  TauCeti.Place.algebraIntegersExtension E0 P0
theorem isScalarTowerIntegersExtension : IsScalarTower (P.integers) F F' :=
  .of_compHom (P.integers) F F'
noncomputable local instance (priority := 10) instIsscalartowerintegersextensionAt629L19 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    IsScalarTower P0.integers F0 E0 :=
  TauCeti.Place.isScalarTowerIntegersExtension E0 P0
instance isTorsionFree_integersExtension : Module.IsTorsionFree (P.integers) F' :=
  Module.IsTorsionFree.trans F
theorem algebraMap_integersExtension_injective [Nontrivial F'] :
    Function.Injective (algebraMap (P.integers) F') := by
  rw [IsScalarTower.algebraMap_eq (P.integers) F F', RingHom.coe_comp]
  exact (algebraMap F F').injective.comp (FaithfulSMul.algebraMap_injective (P.integers) F)
end
variable [Ring F'] [Algebra F F'] [Nontrivial F']
noncomputable local instance (priority := 10) instAlgebraintegersextensionAt629L28 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    Algebra P0.integers E0 :=
  TauCeti.Place.algebraIntegersExtension E0 P0
noncomputable local instance (priority := 10) instIsscalartowerintegersextensionAt629L28 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    IsScalarTower P0.integers F0 E0 :=
  TauCeti.Place.isScalarTowerIntegersExtension E0 P0
@[simp]
theorem isIntegral_algebraMap_iff_mem_integers {x : F} :
    IsIntegral ↥P.integers (algebraMap F F' x) ↔ x ∈ P.integers :=
  (isIntegral_algHom_iff (IsScalarTower.toAlgHom ↥P.integers F F')
      (algebraMap F F').injective (x := x)).trans
    ⟨fun hx ↦ P.mem_integers_of_isIntegral (fun r ↦ r.2) hx,
      fun hx ↦ isIntegral_algebraMap (x := (⟨x, hx⟩ : P.integers))⟩
end LocalModel
variable [Field k'] [Field F']
variable [Algebra k k'] [Algebra k' F'] [Algebra F F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']
section LocalIntegralClosure
variable (F') (P : Place k F)
noncomputable local instance (priority := 10) instAlgebraintegersextensionAt629L42 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    Algebra P0.integers E0 :=
  TauCeti.Place.algebraIntegersExtension E0 P0
noncomputable local instance (priority := 10) instIsscalartowerintegersextensionAt629L42 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    IsScalarTower P0.integers F0 E0 :=
  TauCeti.Place.isScalarTowerIntegersExtension E0 P0
variable [FiniteDimensional F F']
omit [Field k'] [Algebra k k'] [Algebra k' F'] [Algebra k F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] in
instance isFractionRing_integralClosure :
    IsFractionRing (integralClosure (P.integers) F') F' :=
  IsIntegralClosure.isFractionRing_of_finite_extension (P.integers) F F' _
omit [Field k'] [Algebra k k'] [Algebra k' F'] [Algebra k F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] in
theorem isLocalization_integralClosure :
    IsLocalization
      (Algebra.algebraMapSubmonoid (integralClosure (P.integers) F') (P.integers)⁰) F' :=
  IsIntegralClosure.isLocalization (P.integers) F F' _
variable [Algebra.IsSeparable F F']
omit [Field k'] [Algebra k k'] [Algebra k' F'] [Algebra k F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] in
instance isDedekindDomain_integralClosure :
    IsDedekindDomain (integralClosure (P.integers) F') :=
  integralClosure.isDedekindDomain (A := P.integers) (K := F) (L := F')
omit [Field k'] [Algebra k k'] [Algebra k' F'] [Algebra k F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] in
instance moduleFinite_integralClosure :
    Module.Finite (P.integers) (integralClosure (P.integers) F') :=
  IsIntegralClosure.finite (A := P.integers) (K := F) (L := F') _
omit [Field k'] [Algebra k k'] [Algebra k' F'] [Algebra k F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] in
instance isSeparable_fractionRing_integralClosure :
    Algebra.IsSeparable (FractionRing (P.integers))
      (FractionRing (integralClosure (P.integers) F')) := by
  refine Algebra.IsSeparable.of_equiv_equiv (FractionRing.algEquiv (P.integers) F).symm.toRingEquiv
    (FractionRing.algEquiv (integralClosure (P.integers) F') F').symm.toRingEquiv ?_
  apply IsLocalization.ringHom_ext (P.integers)⁰
  ext a
  simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe,
    AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  rw [IsScalarTower.algebraMap_apply (P.integers) (integralClosure (P.integers) F') F',
    AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
end LocalIntegralClosure
section Constants
variable (k k' F') [Algebra.IsIntegral k k']
def constantsEquiv : Place k F' ≃ Place k' F' where
  toFun Q :=
    { valuation := Q.valuation
      valuation_surjective := Q.valuation_surjective
      isTrivialOn := ⟨fun c hc ↦ Q.valuation_eq_one_of_isAlgebraic
        (IsIntegral.algebraMap (Algebra.IsIntegral.isIntegral (R := k) c)).isAlgebraic
        fun h ↦ hc ((algebraMap k' F').injective (by rw [h, map_zero]))⟩ }
  invFun Q :=
    { valuation := Q.valuation
      valuation_surjective := Q.valuation_surjective
      isTrivialOn := ⟨fun c hc ↦ by
        rw [IsScalarTower.algebraMap_apply k k' F']
        exact Q.isTrivialOn.eq_one _ fun h ↦
          hc ((algebraMap k k').injective (by rw [h, map_zero]))⟩ }
  left_inv _ := rfl
  right_inv _ := rfl
variable {k k' F'}
@[simp]
theorem valuation_constantsEquiv (Q : Place k F') :
    (constantsEquiv k k' F' Q).valuation = Q.valuation := (rfl)
@[simp]
theorem valuation_constantsEquiv_symm (Q : Place k' F') :
    ((constantsEquiv k k' F').symm Q).valuation = Q.valuation := (rfl)
@[simp]
theorem integers_constantsEquiv (Q : Place k F') :
    (constantsEquiv k k' F' Q).integers = Q.integers :=
  SetLike.ext fun x ↦ by rw [mem_integers_iff, mem_integers_iff, valuation_constantsEquiv]
@[simp]
theorem integers_constantsEquiv_symm (Q : Place k' F') :
    ((constantsEquiv k k' F').symm Q).integers = Q.integers :=
  SetLike.ext fun x ↦ by rw [mem_integers_iff, mem_integers_iff, valuation_constantsEquiv_symm]
end Constants
section Restrict
variable (k F) (P' : Place k' F')
private theorem ordIndex_comap_ne_zero [Algebra.IsIntegral F F'] :
    Valuation.ordIndex (P'.valuation.comap (algebraMap F F')) ≠ 0 :=
  haveI := Valuation.isNontrivial_of_surjective P'.valuation_surjective
  haveI := Valuation.isNontrivial_comap_algebraMap (K := F) P'.valuation
  Valuation.ordIndex_ne_zero_of_isNontrivial _
variable [Algebra.IsIntegral F F']
noncomputable def restrict : Place k F where
  valuation := (P'.valuation.comap (algebraMap F F')).normalization
  valuation_surjective :=
    Valuation.normalization_surjective _ (ordIndex_comap_ne_zero F P')
  isTrivialOn := by
    have : P'.valuation.IsTrivialOn k := ⟨fun c hc ↦ by
      rw [IsScalarTower.algebraMap_apply k k' F']
      exact P'.isTrivialOn.eq_one _ ((map_ne_zero (algebraMap k k')).mpr hc)⟩
    have : (P'.valuation.comap (algebraMap F F')).IsTrivialOn k :=
      Valuation.IsTrivialOn.comap P'.valuation (IsScalarTower.toAlgHom k F F')
    exact Valuation.IsTrivialOn.normalization _
noncomputable def ramificationIdx : ℕ :=
  Valuation.ordIndex (P'.valuation.comap (algebraMap F F'))
omit [Algebra.IsIntegral F F'] in
lemma ramificationIdx_def :
    ramificationIdx F P' = Valuation.ordIndex (P'.valuation.comap (algebraMap F F')) := by
  rw [ramificationIdx]
omit [Algebra.IsIntegral F F'] in
theorem ramificationIdx_eq_of_ringEquiv {F₀ : Type*} [Field F₀] [Algebra F₀ F'] (σ : F₀ ≃+* F)
    (hσ : ∀ c, algebraMap F F' (σ c) = algebraMap F₀ F' c) :
    ramificationIdx F₀ P' = ramificationIdx F P' := by
  have h : algebraMap F₀ F' = (algebraMap F F').comp σ.toRingHom :=
    RingHom.ext fun c ↦ (hσ c).symm
  rw [ramificationIdx_def, ramificationIdx_def, h, Valuation.comap_comp,
    Valuation.ordIndex_comap_of_surjective _ σ.surjective]
theorem ramificationIdx_pos : 0 < ramificationIdx F P' :=
  Nat.pos_of_ne_zero (ordIndex_comap_ne_zero F P')
private theorem valuation_restrict :
    (P'.restrict k F).valuation = (P'.valuation.comap (algebraMap F F')).normalization := (rfl)
theorem ord_algebraMap_restrict (f : F) :
    P'.ord (algebraMap F F' f) = ramificationIdx F P' * (P'.restrict k F).ord f := by
  simpa only [Valuation.ord_comap, ← valuation_restrict k F P', ord_valuation,
    ramificationIdx_def, mul_comm] using
    (Valuation.ord_normalization_mul_ordIndex (P'.valuation.comap (algebraMap F F')) f).symm
theorem ord_algebraMap_pos_iff (f : F) :
    0 < P'.ord (algebraMap F F' f) ↔ 0 < (P'.restrict k F).ord f := by
  have he : (0 : ℤ) < ramificationIdx F P' := mod_cast ramificationIdx_pos F P'
  rw [ord_algebraMap_restrict k F P' f]
  exact mul_pos_iff_of_pos_left he
theorem valuation_algebraMap_restrict (f : F) :
    P'.valuation (algebraMap F F' f) =
      (P'.restrict k F).valuation f ^ ramificationIdx F P' := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [(ramificationIdx_pos F P').ne']
  rw [P'.valuation_eq_exp_neg_ord ((map_ne_zero (algebraMap F F')).mpr hf),
    (P'.restrict k F).valuation_eq_exp_neg_ord hf, ord_algebraMap_restrict k F P' f,
    ← WithZero.exp_nsmul, Int.nsmul_eq_mul, mul_neg]
theorem mem_integers_restrict_iff (f : F) :
    f ∈ (P'.restrict k F).integers ↔ algebraMap F F' f ∈ P'.integers := by
  rw [mem_integers_iff_ord_nonneg, mem_integers_iff_ord_nonneg, ord_algebraMap_restrict k F P' f]
  exact ⟨fun h ↦ mul_nonneg (by positivity) h,
    fun h ↦ nonneg_of_mul_nonneg_right h (by exact_mod_cast ramificationIdx_pos F P')⟩
theorem restrict_eq_iff_integers_le (P : Place k F) :
    P'.restrict k F = P ↔ ∀ f ∈ P.integers, algebraMap F F' f ∈ P'.integers := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl f hf
    exact (mem_integers_restrict_iff k F P' f).mp hf
  · refine (eq_of_integers_le (IsConcreteLE.le_iff.mpr fun f hf ↦ ?_)).symm
    exact (mem_integers_restrict_iff k F P' f).mpr (h f hf)
theorem restrict_eq_iff_isEquiv_comap (P : Place k F) :
    P'.restrict k F = P ↔ (P'.valuation.comap (algebraMap F F')).IsEquiv P.valuation := by
  rw [← valuation_isEquiv_iff, valuation_restrict]
  exact ⟨(Valuation.isEquiv_normalization _).symm.trans,
    (Valuation.isEquiv_normalization _).trans⟩
theorem restrict_eq_iff_forall_ord_pos (P : Place k F) :
    P'.restrict k F = P ↔ ∀ f : F, 0 < P.ord f → 0 < P'.ord (algebraMap F F' f) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl f hf
    rw [ord_algebraMap_restrict k F P' f]
    exact mul_pos (by exact_mod_cast ramificationIdx_pos F P') hf
  rw [restrict_eq_iff_integers_le]
  intro f hf
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  rw [P.isUniformizer_iff_ord_eq_one] at ht
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have hb : 0 < P'.ord (algebraMap F F' t) := h t (by omega)
  have hmap0 : algebraMap F F' f ≠ 0 := by simpa using hf0
  have hmapt0 : algebraMap F F' t ≠ 0 := by simpa using ht0
  refine P'.mem_integers_iff_ord_nonneg.mpr ?_
  by_contra hneg
  rw [not_le] at hneg
  set m := (P'.ord (algebraMap F F' t)).toNat
  have hpos := h (f ^ m * t) (by
    rw [P.ord_mul (pow_ne_zero _ hf0) ht0, P.ord_pow, ht]
    have := P.mem_integers_iff_ord_nonneg.mp hf
    positivity)
  rw [map_mul, map_pow, P'.ord_mul (pow_ne_zero _ hmap0) hmapt0, P'.ord_pow] at hpos
  have hle : (m : ℤ) * P'.ord (algebraMap F F' f) ≤ -(m : ℤ) := by
    have : P'.ord (algebraMap F F' f) ≤ -1 := by omega
    nlinarith [Int.natCast_nonneg m]
  omega
theorem restrict_eq_iff_exists_ord_eq (P : Place k F) :
    P'.restrict k F = P ↔
      ∃ e : ℕ, 0 < e ∧ ∀ f : F, P'.ord (algebraMap F F' f) = e * P.ord f := by
  refine ⟨fun h ↦ ⟨ramificationIdx F P', ramificationIdx_pos F P', fun f ↦ ?_⟩, ?_⟩
  · rw [ord_algebraMap_restrict k F P' f, h]
  · rintro ⟨e, he, h⟩
    rw [restrict_eq_iff_forall_ord_pos]
    intro f hf
    rw [h f]
    exact mul_pos (by exact_mod_cast he) hf
theorem ramificationIdx_eq_of_forall_ord_eq {e : ℕ}
    (h : ∀ f : F, P'.ord (algebraMap F F' f) = e * (P'.restrict k F).ord f) :
    ramificationIdx F P' = e := by
  obtain ⟨f, hf⟩ := (P'.restrict k F).ord_surjective 1
  have h1 := h f
  rw [ord_algebraMap_restrict k F P' f, hf] at h1
  exact_mod_cast by omega
end Restrict
section RestrictMap
variable [Algebra.IsIntegral F F']
@[simp]
theorem restrict_map_restrictScalars {F'' : Type*} [Field F''] [Algebra k F''] [Algebra F F'']
    [IsScalarTower k F F''] [Algebra.IsIntegral F F''] (P : Place k F') (e : F' ≃ₐ[F] F'') :
    (P.map (e.restrictScalars k)).restrict k F = P.restrict k F := by
  apply integers_injective
  ext x
  rw [mem_integers_restrict_iff, mem_integers_restrict_iff, mem_integers_map_iff]
  exact Iff.of_eq (congrArg (· ∈ P.integers) (e.symm.commutes x))
end RestrictMap
section ResidueField
variable (k F) (P' : Place k' F') [Algebra.IsIntegral F F']
instance instHasExtensionValuation :
    Valuation.HasExtension (P'.restrict k F).valuation P'.valuation where
  val_isEquiv_comap := by
    rw [valuation_restrict]
    exact Valuation.isEquiv_normalization _
noncomputable instance instAlgebraIntegers : Algebra (P'.restrict k F).integers P'.integers :=
  (((algebraMap F F').comp (algebraMap (P'.restrict k F).integers F)).codRestrict
    P'.integers fun x ↦ (mem_integers_restrict_iff k F P' (x : F)).mp x.2).toAlgebra
@[simp]
theorem coe_algebraMap_integers (x : (P'.restrict k F).integers) :
    ((algebraMap (P'.restrict k F).integers P'.integers x : P'.integers) : F') =
      algebraMap F F' (x : F) := (rfl)
instance instIsLocalHomIntegers :
    IsLocalHom (algebraMap (P'.restrict k F).integers P'.integers) where
  map_nonunit a ha := by
    rw [(P'.restrict k F).isUnit_iff_valuation_eq_one]
    rw [P'.isUnit_iff_valuation_eq_one, coe_algebraMap_integers] at ha
    exact (Valuation.HasExtension.val_map_eq_one_iff _ _ _).mp ha
instance isAlgebraic_residueField_restrict :
    Algebra.IsAlgebraic (P'.restrict k F).ResidueField P'.ResidueField := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
  set p := minpoly F (y : F')
  have hp0 : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
  obtain ⟨i₀, hi₀, hdiv⟩ := (P'.restrict k F).exists_ne_zero_forall_div_mem_integers
    (fun i : Fin (p.natDegree + 1) ↦ p.coeff i) (i₁ := Fin.last _) (by simpa using hp0)
  have hlift : C (p.coeff i₀)⁻¹ * p ∈ lifts (algebraMap (P'.restrict k F).integers F) := by
    refine lifts_iff_coeff_lifts _ |>.mpr fun n ↦ ?_
    rw [coeff_C_mul]
    rcases le_or_gt n p.natDegree with hn | hn
    · exact ⟨⟨_, hdiv ⟨n, Nat.lt_succ_of_le hn⟩⟩, by simp [div_eq_inv_mul]⟩
    · exact ⟨0, by simp [coeff_eq_zero_of_natDegree_lt hn]⟩
  obtain ⟨q, hq⟩ := hlift
  rw [coe_mapRingHom] at hq
  refine ⟨q.map (algebraMap _ (P'.restrict k F).ResidueField), fun h ↦ ?_, ?_⟩
  · have hc := congrArg (fun r : (P'.restrict k F).ResidueField[X] ↦ r.coeff i₀) h
    have hc' := congrArg (fun r : F[X] ↦ r.coeff i₀) hq
    simp only [coeff_map, coeff_zero, IsLocalRing.ResidueField.algebraMap_eq,
      IsLocalRing.residue_eq_zero_iff] at hc
    simp only [coeff_map, coeff_C_mul, inv_mul_cancel₀ hi₀] at hc'
    have h1 : q.coeff i₀ = 1 := Subtype.ext hc'
    rw [h1] at hc
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).mpr hc)
  · have hy : aeval y q = 0 := by
      apply Subtype.ext
      have := hom_eval₂ q (algebraMap (P'.restrict k F).integers P'.integers) P'.integers.subtype y
      rw [show P'.integers.subtype.comp (algebraMap (P'.restrict k F).integers P'.integers) =
        (algebraMap F F').comp (algebraMap (P'.restrict k F).integers F) from
          RingHom.ext fun _ ↦ rfl, ← eval₂_map, hq] at this
      rw [ZeroMemClass.coe_zero, aeval_def]
      exact this.trans (by simp [eval₂_mul, ← aeval_def, p])
    rw [aeval_map_algebraMap, ← IsLocalRing.ResidueField.algebraMap_eq, aeval_algebraMap_apply,
      hy, map_zero]
noncomputable def relativeDegree : ℕ :=
  Module.finrank (P'.restrict k F).ResidueField P'.ResidueField
theorem relativeDegree_def :
    relativeDegree k F P' = Module.finrank (P'.restrict k F).ResidueField P'.ResidueField := by
  rw [relativeDegree]
omit [Algebra k F'] [IsScalarTower k k' F'] in
noncomputable abbrev integersAlgebraBase : Algebra k P'.integers :=
  ((algebraMap k' P'.integers).comp (algebraMap k k')).toAlgebra
omit [Algebra k F'] [IsScalarTower k k' F'] in
theorem isScalarTower_integersAlgebraBase :
    letI := integersAlgebraBase k P'
    IsScalarTower k k' P'.integers :=
  letI := integersAlgebraBase k P'
  .of_algebraMap_eq fun _ ↦ rfl
theorem isScalarTower_integers_restrict :
    letI := integersAlgebraBase k P'
    IsScalarTower k (P'.restrict k F).integers P'.integers := by
  let _ := integersAlgebraBase k P'
  have := isScalarTower_integersAlgebraBase k P'
  refine .of_algebraMap_eq fun c ↦ Subtype.ext ?_
  rw [coe_algebraMap_integers, coe_algebraMap_constants, ← IsScalarTower.algebraMap_apply k F F',
    IsScalarTower.algebraMap_apply k k' P'.integers, coe_algebraMap_constants,
    ← IsScalarTower.algebraMap_apply k k' F']
theorem finrank_mul_degree_eq_relativeDegree_mul_degree_restrict :
    Module.finrank k k' * P'.degree = relativeDegree k F P' * (P'.restrict k F).degree := by
  let _ := integersAlgebraBase k P'
  have := isScalarTower_integersAlgebraBase k P'
  have := isScalarTower_integers_restrict k F P'
  rw [degree_eq_finrank, degree_eq_finrank, relativeDegree_def,
    Module.finrank_mul_finrank k k' P'.ResidueField,
    mul_comm (Module.finrank (P'.restrict k F).ResidueField P'.ResidueField),
    Module.finrank_mul_finrank k (P'.restrict k F).ResidueField P'.ResidueField]
theorem isSeparable_residueField_of_isSeparable_restrict
    [Algebra.IsSeparable k (P'.restrict k F).ResidueField]
    [Algebra.IsSeparable (P'.restrict k F).ResidueField P'.ResidueField] :
    Algebra.IsSeparable k' P'.ResidueField := by
  let _ := integersAlgebraBase k P'
  have := isScalarTower_integersAlgebraBase k P'
  have := isScalarTower_integers_restrict k F P'
  have := Algebra.IsSeparable.trans k (P'.restrict k F).ResidueField P'.ResidueField
  exact Algebra.isSeparable_tower_top_of_isSeparable k k' P'.ResidueField
theorem degree_restrict_le_degree_of_isPurelyInseparable [IsPurelyInseparable k k']
    [FiniteDimensional k' P'.ResidueField] [Algebra.IsSeparable k (P'.restrict k F).ResidueField] :
    (P'.restrict k F).degree ≤ P'.degree := by
  set R := (P'.restrict k F).ResidueField
  by_cases hR : FiniteDimensional k R
  swap
  · rw [degree_eq_finrank, Module.finrank_of_not_finite hR]
    exact Nat.zero_le _
  let _ := integersAlgebraBase k P'
  have := isScalarTower_integersAlgebraBase k P'
  have := isScalarTower_integers_restrict k F P'
  let ι := IsScalarTower.toAlgHom k R P'.ResidueField
  let b := Module.finBasis k R
  have hli : LinearIndependent k (ι ∘ b) :=
    b.linearIndependent.map' ι.toLinearMap (LinearMap.ker_eq_bot.mpr ι.injective)
  have hli' : LinearIndependent k' (ι ∘ b) :=
    LinearIndependent.map_of_isPurelyInseparable_of_isSeparable k'
      (fun i ↦ (Algebra.IsSeparable.isSeparable k (b i)).map ι ι.injective) hli
  simpa [degree_eq_finrank] using hli'.fintype_card_le_finrank
end ResidueField
section ResidueConstants
variable [Algebra.IsIntegral F F']
theorem algebraMap_residueField_algebraMap (P' : Place k' F') (c : k) :
    algebraMap (P'.restrict k F).ResidueField P'.ResidueField
        (algebraMap k (P'.restrict k F).ResidueField c) =
      algebraMap k' P'.ResidueField (algebraMap k k' c) := by
  rw [algebraMap_residueField (R := k), algebraMap_residueField (R := k'),
    IsLocalRing.ResidueField.algebraMap_residue]
  congr 1
  apply Subtype.ext
  rw [coe_algebraMap_integers, coe_algebraMap_constants, coe_algebraMap_constants,
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
theorem not_isSeparable_residueField_of_degree_eq_one (P' : Place k' F')
    (hP : (P'.restrict k F).degree = 1) (q : ℕ) [ExpChar k q] {α : k'}
    (hα : α ∉ (algebraMap k k').range) {n : ℕ} (hn : α ^ q ^ n ∈ (algebraMap k k').range) :
    ¬ Algebra.IsSeparable (P'.restrict k F).ResidueField P'.ResidueField := by
  intro hsep
  set S := (P'.restrict k F).ResidueField
  have := expChar_of_injective_algebraMap (algebraMap k S).injective q
  obtain ⟨c, hc⟩ := hn
  have hmem : algebraMap k' P'.ResidueField α ∈ perfectClosure S P'.ResidueField := by
    rw [mem_perfectClosure_iff_pow_mem q]
    exact ⟨n, algebraMap k S c, by rw [algebraMap_residueField_algebraMap, hc, map_pow]⟩
  rw [perfectClosure.eq_bot_of_isSeparable, IntermediateField.mem_bot] at hmem
  obtain ⟨s, hs⟩ := hmem
  obtain ⟨d, rfl⟩ := (degree_eq_one_iff_algebraMap_surjective _).mp hP s
  rw [algebraMap_residueField_algebraMap] at hs
  exact hα ⟨d, (algebraMap k' P'.ResidueField).injective hs⟩
theorem isSeparable_residueField_iff_of_degree_eq_one (P' : Place k' F') (h' : P'.degree = 1)
    (h : (P'.restrict k F).degree = 1) :
    Algebra.IsSeparable (P'.restrict k F).ResidueField P'.ResidueField ↔
      Algebra.IsSeparable k k' := by
  refine (Algebra.IsSeparable.iff_of_equiv_equiv
    ((P'.restrict k F).residueFieldEquivOfDegreeEqOne h).toRingEquiv
    (P'.residueFieldEquivOfDegreeEqOne h').toRingEquiv (RingHom.ext fun c ↦ ?_)).symm
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.coe_toRingHom,
    AlgEquiv.coe_toRingEquiv, residueFieldEquivOfDegreeEqOne_apply,
    algebraMap_residueField_algebraMap]
end ResidueConstants
section Independence
variable (k F) (P' : Place k' F') [Algebra.IsIntegral F F']
private theorem exists_valuation_sum_eq {e : ℕ} (A : Fin e → F')
    (hAord : ∀ j, A j ≠ 0 → ∃ m : ℤ, P'.ord (A j) = (e : ℤ) * m + (j : ℕ))
    {j₁ : Fin e} (hj₁ : A j₁ ≠ 0) :
    ∃ j₀, A j₀ ≠ 0 ∧ P'.ord (A j₀) ≤ P'.ord (A j₁) ∧
      P'.valuation (∑ j, A j) = P'.valuation (A j₀) := by
  classical
  set J : Finset (Fin e) := {j | A j ≠ 0} with hJdef
  have hJ : J.Nonempty := ⟨j₁, by simp [hJdef, hj₁]⟩
  obtain ⟨j₀, hj₀J, hj₀⟩ := J.exists_min_image (fun j ↦ P'.ord (A j)) hJ
  have hj₀A : A j₀ ≠ 0 := by simpa [hJdef] using hj₀J
  have hlt : ∀ j ∈ (Finset.univ : Finset (Fin e)) \ {j₀},
      P'.valuation (A j) < P'.valuation (A j₀) := by
    intro j hj
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hj
    by_cases hAj : A j = 0
    · rw [hAj, map_zero]
      exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hj₀A)
    · obtain ⟨m, hm⟩ := hAord j hAj
      obtain ⟨m₀, hm₀⟩ := hAord j₀ hj₀A
      have hne : P'.ord (A j) ≠ P'.ord (A j₀) := by
        rw [hm, hm₀]
        intro hcontra
        apply hj.2
        apply Fin.ext
        have hmod := congrArg (· % (e : ℤ)) hcontra
        simpa only [Int.mul_add_emod_self_left, ← Int.natCast_mod,
          Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt j₀.isLt, Int.natCast_inj] using hmod
      have hge := hj₀ j (by simp [hJdef, hAj])
      apply (Valuation.ord_lt_ord_iff_valuation_gt P'.valuation
        (P'.valuation.ne_zero_iff.mpr hj₀A) (P'.valuation.ne_zero_iff.mpr hAj)).mp
      simpa only [Valuation.ord_def, ord_def] using lt_of_le_of_ne hge hne.symm
  exact ⟨j₀, hj₀A, hj₀ j₁ (by simp [hJdef, hj₁]),
    P'.valuation.map_sum_eq_of_lt (Finset.mem_univ j₀) hlt⟩
theorem sum_ne_zero_of_ord_eq_mul_add_natCast {e : ℕ} (A : Fin e → F')
    (hAord : ∀ j, A j ≠ 0 → ∃ m : ℤ, P'.ord (A j) = (e : ℤ) * m + (j : ℕ))
    {j₁ : Fin e} (hj₁ : A j₁ ≠ 0) : ∑ j, A j ≠ 0 := by
  obtain ⟨j₀, hj₀A, -, hval⟩ := exists_valuation_sum_eq P' A hAord hj₁
  intro hsum
  rw [hsum, map_zero] at hval
  exact (Valuation.ne_zero_iff _).mpr hj₀A hval.symm
theorem ord_sum_le_of_ord_eq_mul_add_natCast {e : ℕ} (A : Fin e → F')
    (hAord : ∀ j, A j ≠ 0 → ∃ m : ℤ, P'.ord (A j) = (e : ℤ) * m + (j : ℕ))
    {j₁ : Fin e} (hj₁ : A j₁ ≠ 0) : P'.ord (∑ j, A j) ≤ P'.ord (A j₁) := by
  obtain ⟨j₀, -, hle, hval⟩ := exists_valuation_sum_eq P' A hAord hj₁
  calc P'.ord (∑ j, A j) = P'.ord (A j₀) := by simp only [ord_def, hval]
    _ ≤ P'.ord (A j₁) := hle
private theorem ord_sum_eq_zero {ι : Type*} [Fintype ι] (s : ι → P'.integers)
    (hind : LinearIndependent (P'.restrict k F).ResidueField
      fun i ↦ IsLocalRing.residue P'.integers (s i))
    (b : ι → (P'.restrict k F).integers) {i₀ : ι} (hb₀ : IsUnit (b i₀)) :
    (∑ i, algebraMap F F' (b i : F) * (s i : F')) ≠ 0 ∧
      P'.ord (∑ i, algebraMap F F' (b i : F) * (s i : F')) = 0 := by
  classical
  set B : P'.integers := ∑ i, algebraMap _ P'.integers (b i) * s i with hB
  have hcoe : (B : F') = ∑ i, algebraMap F F' (b i : F) * (s i : F') := by
    rw [hB]
    push_cast
    simp
  have hres : IsLocalRing.residue P'.integers B =
      ∑ i, IsLocalRing.residue _ (b i) • IsLocalRing.residue P'.integers (s i) := by
    rw [hB, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_residue]
  have hne : IsLocalRing.residue P'.integers B ≠ 0 := by
    rw [hres]
    intro h
    have hz := Fintype.linearIndependent_iff.mp hind _ h i₀
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hz
    exact hz hb₀
  have hB0 : (B : F') ≠ 0 := fun h ↦ hne (by
    have hB_eq_zero : B = 0 := Subtype.ext h
    rw [hB_eq_zero, map_zero])
  have hunit : IsUnit B := by
    by_contra hu
    exact hne (by
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact hu)
  refine ⟨hcoe ▸ hB0, ?_⟩
  rw [← hcoe]
  exact (P'.isUnit_iff_ord_eq_zero hB0).mp hunit
private theorem exists_ord_sum_eq_mul {ι : Type*} [Fintype ι] (s : ι → P'.integers)
    (hind : LinearIndependent (P'.restrict k F).ResidueField
      fun i ↦ IsLocalRing.residue P'.integers (s i))
    (c : ι → F) {i₁ : ι} (hi₁ : c i₁ ≠ 0) :
    (∑ i, algebraMap F F' (c i) * (s i : F')) ≠ 0 ∧
      ∃ m : ℤ, P'.ord (∑ i, algebraMap F F' (c i) * (s i : F')) = ramificationIdx F P' * m := by
  set P := P'.restrict k F
  obtain ⟨i₀, hd, hb⟩ := P.exists_ne_zero_forall_div_mem_integers c hi₁
  set b : ι → P.integers := fun i ↦ ⟨c i / c i₀, hb i⟩ with hbdef
  have hb₀ : IsUnit (b i₀) := by
    have hb_eq_one : b i₀ = 1 := Subtype.ext (by simp [hbdef, div_self hd])
    rw [hb_eq_one]
    exact isUnit_one
  have hsum : ∑ i, algebraMap F F' (c i) * (s i : F') =
      algebraMap F F' (c i₀) * ∑ i, algebraMap F F' (b i : F) * (s i : F') := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, ← map_mul]
    congr 2
    have hbi : ((b i : F)) = c i / c i₀ := rfl
    rw [hbi]
    field_simp
  obtain ⟨hne, hord⟩ := ord_sum_eq_zero k F P' s hind b hb₀
  have hd' : algebraMap F F' (c i₀) ≠ 0 := by simpa using hd
  refine ⟨by rw [hsum]; exact mul_ne_zero hd' hne, ⟨P.ord (c i₀), ?_⟩⟩
  rw [hsum, P'.ord_mul hd' hne, hord, add_zero, ord_algebraMap_restrict k F P' (c i₀)]
theorem ord_sum_eq_zero_of_isUnit {ι : Type*} [Fintype ι] (s : ι → P'.integers)
    (hind : LinearIndependent (P'.restrict k F).ResidueField
      fun i ↦ IsLocalRing.residue P'.integers (s i))
    (b : ι → (P'.restrict k F).integers) {i₀ : ι} (hb₀ : IsUnit (b i₀)) :
    P'.ord (∑ i, algebraMap F F' (b i : F) * (s i : F')) = 0 :=
  (ord_sum_eq_zero k F P' s hind b hb₀).2
theorem sum_ne_zero_of_linearIndependent_residue {ι : Type*} [Fintype ι] (s : ι → P'.integers)
    (hind : LinearIndependent (P'.restrict k F).ResidueField
      fun i ↦ IsLocalRing.residue P'.integers (s i))
    (c : ι → F) {i₁ : ι} (hi₁ : c i₁ ≠ 0) :
    (∑ i, algebraMap F F' (c i) * (s i : F')) ≠ 0 :=
  (exists_ord_sum_eq_mul k F P' s hind c hi₁).1
theorem ramificationIdx_dvd_ord_sum_of_linearIndependent_residue {ι : Type*} [Fintype ι]
    (s : ι → P'.integers)
    (hind : LinearIndependent (P'.restrict k F).ResidueField
      fun i ↦ IsLocalRing.residue P'.integers (s i))
    (c : ι → F) :
    (ramificationIdx F P' : ℤ) ∣ P'.ord (∑ i, algebraMap F F' (c i) * (s i : F')) := by
  classical
  by_cases hc : ∀ i, c i = 0
  · simp [hc]
  · obtain ⟨i₁, hi₁⟩ := not_forall.mp hc
    exact (exists_ord_sum_eq_mul k F P' s hind c hi₁).2
private theorem linearIndependent_mul_pow_of_linearIndependent_residue_finite {ι : Type*} [Finite ι]
    (s : ι → P'.integers)
    (hind : LinearIndependent (P'.restrict k F).ResidueField
      fun i ↦ IsLocalRing.residue P'.integers (s i))
    {t : F'} (ht : P'.ord t = 1) :
    LinearIndependent F fun p : ι × Fin (ramificationIdx F P') ↦ (s p.1 : F') * t ^ (p.2 : ℕ) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  set e := ramificationIdx F P'
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hex
  rw [not_forall] at hex
  obtain ⟨⟨i₁, j₁⟩, hp₁⟩ := hex
  set A : Fin e → F' := fun j ↦ ∑ i, algebraMap F F' (c (i, j)) * (s i : F') with hA
  have hkey : ∑ j : Fin e, A j * t ^ (j : ℕ) = 0 := by
    rw [Fintype.sum_prod_type] at hc
    have hstep : ∀ j : Fin e, A j * t ^ (j : ℕ) = ∑ i, c (i, j) • ((s i : F') * t ^ (j : ℕ)) := by
      intro j
      rw [hA, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_def, mul_assoc]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    simpa using hc
  have hAord : ∀ j : Fin e, A j ≠ 0 → ∃ m : ℤ, P'.ord (A j) = (e : ℤ) * m := by
    intro j hj
    by_cases hall : ∀ i, c (i, j) = 0
    · exact absurd (by simp [hA, hall]) hj
    · obtain ⟨i, hi⟩ := not_forall.mp hall
      exact (exists_ord_sum_eq_mul k F P' s hind (fun i ↦ c (i, j)) hi).2
  have hTord : ∀ j : Fin e, A j * t ^ (j : ℕ) ≠ 0 →
      ∃ m : ℤ, P'.ord (A j * t ^ (j : ℕ)) = (e : ℤ) * m + (j : ℕ) := by
    intro j hj
    have hAj : A j ≠ 0 := fun h ↦ hj (by simp [h])
    obtain ⟨m, hm⟩ := hAord j hAj
    exact ⟨m, by rw [P'.ord_mul hAj (pow_ne_zero _ ht0), P'.ord_pow, ht, hm, mul_one]⟩
  have hA₁ : A j₁ ≠ 0 :=
    (exists_ord_sum_eq_mul k F P' s hind (fun i ↦ c (i, j₁)) (i₁ := i₁) hp₁).1
  exact (sum_ne_zero_of_ord_eq_mul_add_natCast P' (fun j ↦ A j * t ^ (j : ℕ)) hTord
    (mul_ne_zero hA₁ (pow_ne_zero _ ht0))) hkey
theorem linearIndependent_mul_pow_of_linearIndependent_residue {ι : Type*}
    (s : ι → P'.integers)
    (hind : LinearIndependent (P'.restrict k F).ResidueField
      fun i ↦ IsLocalRing.residue P'.integers (s i))
    {t : F'} (ht : P'.ord t = 1) :
    LinearIndependent F fun p : ι × Fin (ramificationIdx F P') ↦ (s p.1 : F') * t ^ (p.2 : ℕ) := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro S
  let I := S.image Prod.fst
  have hI := linearIndependent_mul_pow_of_linearIndependent_residue_finite k F P'
    (fun i : I ↦ s i) (hind.comp Subtype.val Subtype.val_injective) ht
  let f : S → I × Fin (ramificationIdx F P') :=
    fun p ↦ (⟨p.1.1, Finset.mem_image_of_mem Prod.fst p.2⟩, p.1.2)
  exact hI.comp f fun p q h ↦ Subtype.ext <|
    congrArg (fun x : I × Fin (ramificationIdx F P') ↦ (x.1.1, x.2)) h
theorem exists_sub_sum_mem_filtration {ι : Type*} [Fintype ι] (u : ι → P'.integers)
    (hu : Submodule.span (P'.restrict k F).ResidueField
      (Set.range fun i ↦ IsLocalRing.residue P'.integers (u i)) = ⊤)
    {t : F'} (ht : P'.ord t = 1) (n : ℕ) {y : F'} (hy : y ∈ P'.integers) :
    ∃ c : ℕ → ι → (P'.restrict k F).integers,
      y - ∑ m ∈ Finset.range n, ∑ i, algebraMap F F' (c m i : F) * (u i : F') * t ^ m ∈
        P'.filtration n := by
  classical
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  induction n with
  | zero => exact ⟨0, by simpa [P'.mem_filtration_zero_iff] using hy⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    set z := y - ∑ m ∈ Finset.range n, ∑ i, algebraMap F F' (c m i : F) * (u i : F') * t ^ m
    have hw : z / t ^ n ∈ P'.integers := by
      rcases eq_or_ne z 0 with h | h
      · simp [h]
      · rw [P'.mem_integers_iff_ord_nonneg, P'.ord_div h (pow_ne_zero _ ht0), P'.ord_pow, ht]
        have := (P'.mem_filtration_iff_le_ord h).mp hc
        linarith
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
      (hu ▸ Submodule.mem_top : IsLocalRing.residue P'.integers ⟨_, hw⟩ ∈ Submodule.span _ _)
    choose d hd using fun i ↦ IsLocalRing.residue_surjective (r i)
    set W : P'.integers := ∑ i, algebraMap _ P'.integers (d i) * u i with hW
    have hWres : IsLocalRing.residue P'.integers ⟨_, hw⟩ = IsLocalRing.residue P'.integers W := by
      rw [← hr, hW, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, Algebra.smul_def, ← hd, IsLocalRing.ResidueField.algebraMap_residue]
    have hWcoe : (W : F') = ∑ i, algebraMap F F' (d i : F) * (u i : F') := by
      rw [hW]
      push_cast
      simp
    have h1 : (z / t ^ n - (W : F')) * t ^ n ∈ P'.filtration (1 + n) := by
      have := P'.mul_mem_filtration ((P'.residue_eq_iff_sub_mem_filtration_one).mp hWres)
        (P'.mem_filtration_ord (t ^ n))
      rwa [P'.ord_pow, ht, mul_one] at this
    refine ⟨Function.update c n d, ?_⟩
    rw [Finset.sum_range_succ, Function.update_self,
      Finset.sum_congr rfl fun m hm ↦ by rw [Function.update_of_ne (Finset.mem_range.mp hm).ne]]
    convert h1 using 2
    · push_cast
      ring
    · rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ ht0), hWcoe, Finset.sum_mul]
      simp only [z]
      ring
end Independence
section IndependenceOverPlace
variable {k F₁ F : Type*} [Field k] [Field F₁] [Field F]
variable [Algebra k F₁] [Algebra k F] [Algebra F₁ F] [IsScalarTower k F₁ F]
variable [Algebra.IsIntegral F₁ F]
theorem ord_smul_of_restrict_eq {P₁ : Place k F₁} {P : Place k F}
    (hP : P.restrict k F₁ = P₁) {c : F₁} (hc : c ≠ 0) {z : F} (hz : z ≠ 0) :
    P.ord (c • z) = ramificationIdx F₁ P * P₁.ord c + P.ord z := by
  rw [Algebra.smul_def, P.ord_mul ((map_ne_zero _).mpr hc) hz, ord_algebraMap_restrict k F₁ P c,
    hP]
private theorem linearIndependent_of_ord_neg_of_restrict_eq_finite {ι : Type*} [Finite ι]
    {P₁ : Place k F₁}
    {P : ι → Place k F} (hP : ∀ i, (P i).restrict k F₁ = P₁) {z : ι → F} {i₀ : ι}
    (hz₀ : z i₀ ≠ 0) (hord₀ : (P i₀).ord (z i₀) ≤ 0) (hpole : ∀ i, i ≠ i₀ → (P i).ord (z i) < 0)
    (hreg : ∀ i j, i ≠ j → 0 ≤ (P i).ord (z j)) :
    LinearIndependent F₁ z := by
  classical
  have := Fintype.ofFinite ι
  have hz : ∀ i, z i ≠ 0 := fun i ↦ by
    rcases eq_or_ne i i₀ with rfl | hi
    · exact hz₀
    · rintro h
      have := hpole i hi
      rw [h, ord_zero] at this
      exact this.false
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra! hne
  obtain ⟨i₁, hi₁⟩ := hne
  obtain ⟨m, hmS, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i ↦ c i ≠ 0)
    (fun i ↦ P₁.ord (c i)) ⟨i₁, by simpa using hi₁⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmS hmin
  obtain ⟨j, hcj, hjmin, hlt⟩ : ∃ j, c j ≠ 0 ∧ P₁.ord (c j) = P₁.ord (c m) ∧
      ∀ i, i ≠ j → c i ≠ 0 →
        (P j).ord (c j • z j) < (P j).ord (c i • z i) := by
    by_cases hA : ∃ j, j ≠ i₀ ∧ c j ≠ 0 ∧ P₁.ord (c j) = P₁.ord (c m)
    · obtain ⟨j, hji₀, hcj, hjm⟩ := hA
      refine ⟨j, hcj, hjm, fun i hij hci ↦ ?_⟩
      rw [ord_smul_of_restrict_eq (hP j) hcj (hz j), ord_smul_of_restrict_eq (hP j) hci (hz i)]
      have he : (0 : ℤ) ≤ ramificationIdx F₁ (P j) := by positivity
      have := mul_le_mul_of_nonneg_left (hjm ▸ hmin i hci) he
      linarith [hpole j hji₀, hreg j i (Ne.symm hij)]
    · push Not at hA
      have hm : m = i₀ := by
        by_contra h
        exact hA m h hmS rfl
      subst hm
      refine ⟨m, hmS, rfl, fun i hij hci ↦ ?_⟩
      rw [ord_smul_of_restrict_eq (hP m) hmS (hz m), ord_smul_of_restrict_eq (hP m) hci (hz i)]
      have he : (0 : ℤ) < ramificationIdx F₁ (P m) := by exact_mod_cast ramificationIdx_pos F₁ _
      have hlt := lt_of_le_of_ne (hmin i hci) (Ne.symm (hA i hij hci))
      have := mul_lt_mul_of_pos_left hlt he
      linarith [hreg m i (Ne.symm hij)]
  refine (P j).sum_ne_zero_of_forall_ord_lt (s := Finset.univ.filter fun i ↦ c i ≠ 0)
    (f := fun i ↦ c i • z i) (by simpa using hcj) (smul_ne_zero hcj (hz j))
    (fun i hi hij ↦ hlt i hij (by simpa using hi)) ?_
  rw [Finset.sum_filter_of_ne fun i _ h ↦ left_ne_zero_of_smul h]
  exact hc
theorem linearIndependent_of_ord_neg_of_restrict_eq {ι : Type*} {P₁ : Place k F₁}
    {P : ι → Place k F} (hP : ∀ i, (P i).restrict k F₁ = P₁) {z : ι → F} {i₀ : ι}
    (hz₀ : z i₀ ≠ 0) (hord₀ : (P i₀).ord (z i₀) ≤ 0) (hpole : ∀ i, i ≠ i₀ → (P i).ord (z i) < 0)
    (hreg : ∀ i j, i ≠ j → 0 ≤ (P i).ord (z j)) :
    LinearIndependent F₁ z := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro S
  let T := insert i₀ S
  have hT := linearIndependent_of_ord_neg_of_restrict_eq_finite
    (P := fun i : T ↦ P i) (fun i ↦ hP i) (i₀ := ⟨i₀, Finset.mem_insert_self _ _⟩) hz₀ hord₀
    (fun i hi ↦ hpole i fun h ↦ hi (Subtype.ext h))
    (fun i j hij ↦ hreg i j fun h ↦ hij (Subtype.ext h))
  exact hT.comp (fun i : S ↦ (⟨i, Finset.mem_insert_of_mem i.2⟩ : T))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun i : T ↦ (i : ι)) h))
end IndependenceOverPlace
section RamificationIdxBound
variable (F) (P' : Place k' F')
theorem linearIndependent_pow_fin_ramificationIdx {t : F'} (ht : P'.ord t = 1) :
    LinearIndependent F fun j : Fin (ramificationIdx F P') ↦ t ^ (j : ℕ) := by
  classical
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  set e := ramificationIdx F P' with he
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hex
  rw [not_forall] at hex
  obtain ⟨j₁, hj₁⟩ := hex
  set A : Fin e → F' := fun j ↦ algebraMap F F' (c j) * t ^ (j : ℕ) with hA
  have hsum : ∑ j, A j = 0 := by
    simpa only [hA, Algebra.smul_def] using hc
  have hAord : ∀ j : Fin e, A j ≠ 0 →
      ∃ m : ℤ, P'.ord (A j) = (e : ℤ) * m + (j : ℕ) := by
    intro j hj
    have hjc : c j ≠ 0 := fun h ↦ hj (by simp [hA, h])
    obtain ⟨m, hm⟩ := Valuation.ordIndex_dvd_ord
      (P'.valuation.comap (algebraMap F F')) (c j)
    have hmap : algebraMap F F' (c j) ≠ 0 := by simpa using hjc
    refine ⟨m, ?_⟩
    rw [hA, P'.ord_mul hmap (pow_ne_zero _ ht0), P'.ord_pow, ht, mul_one,
      ← ord_valuation, ← Valuation.ord_comap, hm, ← ramificationIdx_def, ← he]
  have hA₁ : A j₁ ≠ 0 := by simp [hA, hj₁, ht0]
  exact (sum_ne_zero_of_ord_eq_mul_add_natCast P' A hAord hA₁) hsum
variable [FiniteDimensional F F']
theorem ramificationIdx_le_finrank : ramificationIdx F P' ≤ Module.finrank F F' := by
  obtain ⟨t, ht⟩ := P'.exists_isUniformizer
  rw [P'.isUniformizer_iff_ord_eq_one] at ht
  simpa using (linearIndependent_pow_fin_ramificationIdx F P' ht).fintype_card_le_finrank
end RamificationIdxBound
section Bound
variable (k F) (P' : Place k' F') [FiniteDimensional F F']
private theorem rank_residueField_le :
    Module.rank (P'.restrict k F).ResidueField P'.ResidueField ≤
      (Module.finrank F F' / ramificationIdx F P' : ℕ) := by
  classical
  obtain ⟨t, ht⟩ := P'.exists_isUniformizer
  rw [P'.isUniformizer_iff_ord_eq_one] at ht
  refine rank_le fun S hS ↦ ?_
  choose y hy using fun x : S ↦
    IsLocalRing.residue_surjective (R := P'.integers) (x : P'.ResidueField)
  have hind : LinearIndependent (P'.restrict k F).ResidueField
      fun x : S ↦ IsLocalRing.residue P'.integers (y x) := by
    simpa only [hy] using hS
  have hcard := (linearIndependent_mul_pow_of_linearIndependent_residue k F P' y hind
    ht).fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hcard
  exact (Nat.le_div_iff_mul_le (ramificationIdx_pos F P')).mpr hcard
instance finiteDimensional_residueField_restrict :
    FiniteDimensional (P'.restrict k F).ResidueField P'.ResidueField :=
  Module.rank_lt_aleph0_iff.mp
    (lt_of_le_of_lt (rank_residueField_le k F P') (Cardinal.natCast_lt_aleph0))
theorem one_le_relativeDegree : 1 ≤ relativeDegree k F P' :=
  Module.finrank_pos
theorem ramificationIdx_mul_relativeDegree_le_finrank :
    ramificationIdx F P' * relativeDegree k F P' ≤ Module.finrank F F' := by
  calc ramificationIdx F P' * relativeDegree k F P'
      ≤ ramificationIdx F P' * (Module.finrank F F' / ramificationIdx F P') :=
        Nat.mul_le_mul_left _ (Module.finrank_le_of_rank_le (rank_residueField_le k F P'))
    _ ≤ Module.finrank F F' := by
        rw [mul_comm]
        exact Nat.div_mul_le_self _ _
theorem relativeDegree_le_finrank : relativeDegree k F P' ≤ Module.finrank F F' :=
  le_trans (Nat.le_mul_of_pos_left _ (ramificationIdx_pos F P'))
    (ramificationIdx_mul_relativeDegree_le_finrank k F P')
end Bound
section Self
variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)
@[simp]
theorem restrict_self : restrict k F P = P := by
  refine Place.ext ?_
  rw [valuation_restrict, Algebra.algebraMap_self, Valuation.comap_id,
    Valuation.normalization_eq_self_of_surjective _ P.valuation_surjective]
@[simp]
theorem ramificationIdx_self : ramificationIdx F P = 1 := by
  rw [ramificationIdx_def, Algebra.algebraMap_self, Valuation.comap_id,
    Valuation.ordIndex_eq_one_of_surjective _ P.valuation_surjective]
end Self
end Place
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
section
section
namespace TauCeti
namespace Place
universe u v v'
variable {k : Type u} {F : Type v} {F' : Type v'}
variable [Field k] [Field F] [Field F']
variable [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F']
variable [Algebra.IsIntegral F F'] (k F) (P' : Place k F')
instance instIsScalarTowerIntegers : IsScalarTower k (P'.restrict k F).integers P'.integers :=
  .of_algebraMap_eq fun c ↦ Subtype.ext <| by
    rw [coe_algebraMap_integers, coe_algebraMap_constants, coe_algebraMap_constants,
      ← IsScalarTower.algebraMap_apply k F F']
theorem degree_eq_degree_restrict_mul_relativeDegree :
    P'.degree = (P'.restrict k F).degree * relativeDegree k F P' := by
  rw [degree_eq_finrank, degree_eq_finrank, relativeDegree_def,
    Module.finrank_mul_finrank k (P'.restrict k F).ResidueField P'.ResidueField]
@[simp]
theorem relativeDegree_eq_one_of_isSepClosed [IsSepClosed (P'.restrict k F).ResidueField]
    [Algebra.IsSeparable (P'.restrict k F).ResidueField P'.ResidueField] :
    relativeDegree k F P' = 1 := by
  rw [relativeDegree_def, Algebra.finrank_eq_one_iff_bijective_algebraMap]
  exact IsSepClosed.algebraMap_bijective _ _
theorem degree_restrict_le [FiniteDimensional F F'] :
    (P'.restrict k F).degree ≤ P'.degree := by
  rw [degree_eq_degree_restrict_mul_relativeDegree k F P']
  exact Nat.le_mul_of_pos_right _ (one_le_relativeDegree k F P')
end Place
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
section
section
namespace TauCeti
namespace Place
universe u u' v v'
variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']
section Integral
variable [Algebra.IsIntegral k k'] [Algebra.IsIntegral F F']
theorem restrict_surjective (hF' : IsFunctionField k' F') :
    Function.Surjective (fun P' : Place k' F' ↦ restrict k F P') := by
  intro P
  let f : P.integers →+* F' := (algebraMap F F').comp P.integers.subtype
  obtain ⟨A, hA, hlocal⟩ := IsLocalRing.exists_factor_valuationRing f
  have hA_ne_top : A ≠ ⊤ := by
    obtain ⟨t, ht⟩ := P.exists_isUniformizer
    have hord : P.ord t = 1 := P.isUniformizer_iff_ord_eq_one.mp ht
    have ht0 : t ≠ 0 := by rintro rfl; simp at hord
    have htmem : t ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
    let t₀ : P.integers := ⟨t, htmem⟩
    intro htop
    have hmap0 : f t₀ ≠ 0 := by simp [f, t₀, ht0]
    have hinv : (f t₀)⁻¹ ∈ A := htop.symm ▸ ValuationSubring.mem_top _
    have hunit : IsUnit ((f.codRestrict A.toSubring hA) t₀) := by
      rw [isUnit_iff_exists_inv]
      exact ⟨⟨(f t₀)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hmap0)⟩
    have htunit : IsUnit t₀ := hlocal.map_nonunit t₀ hunit
    have htord0 : P.ord t = 0 := by
      simpa only [t₀] using P.isUnit_iff_ord_eq_zero ht0 |>.mp htunit
    exact one_ne_zero (hord.symm.trans htord0)
  have hkA : ∀ c : k, algebraMap k F' c ∈ A := by
    intro c
    have hc := hA ⟨algebraMap k F c, P.algebraMap_mem_integers c⟩
    simpa only [f, RingHom.coe_comp, Function.comp_apply, ValuationSubring.coe_subtype,
      ValuationSubring.mem_toSubring, IsScalarTower.algebraMap_apply k F F'] using hc
  let _ : Algebra k A.toLocalSubring.toSubring :=
    ((algebraMap k F').codRestrict A.toLocalSubring.toSubring hkA).toAlgebra
  let _ : IsScalarTower k A.toLocalSubring.toSubring F' :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hk'A : ∀ c : k', algebraMap k' F' c ∈ A := by
    intro c
    apply LocalSubring.mem_of_isMax_of_isIntegral A.isMax_toLocalSubring
    exact (IsIntegral.algebraMap (Algebra.IsIntegral.isIntegral (R := k) c)).tower_top
  let P' : Place k' F' := ofValuationSubring hF' hk'A hA_ne_top
  refine ⟨P', (restrict_eq_iff_integers_le k F P' P).mpr ?_⟩
  intro x hx
  have hP'_integers : P'.integers = A := by
    dsimp only [P']
    exact integers_ofValuationSubring hF' hk'A hA_ne_top
  rw [hP'_integers]
  have hAx := hA ⟨x, hx⟩
  simpa only [f, RingHom.coe_comp, Function.comp_apply, ValuationSubring.coe_subtype,
    ValuationSubring.mem_toSubring] using hAx
noncomputable local instance (priority := 10) instAlgebraintegersextensionAt631L54 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    Algebra P0.integers E0 :=
  TauCeti.Place.algebraIntegersExtension E0 P0
noncomputable local instance (priority := 10) instIsscalartowerintegersextensionAt631L54 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    IsScalarTower P0.integers F0 E0 :=
  TauCeti.Place.isScalarTowerIntegersExtension E0 P0
omit [Algebra.IsIntegral F F'] in
theorem isIntegral_integers_algebraMap (P : Place k F) (c : k') :
    IsIntegral P.integers (algebraMap k' F' c) := by
  have : IsScalarTower k P.integers F' :=
    .of_algebraMap_eq fun c ↦ IsScalarTower.algebraMap_apply k F F' c
  exact ((Algebra.IsIntegral.isIntegral (R := k) c).map
    (IsScalarTower.toAlgHom k k' F')).tower_top
theorem isIntegral_iff_forall_restrict_eq_mem_integers (hF' : IsFunctionField k' F')
    (P : Place k F) {x : F'} :
    IsIntegral P.integers x ↔ ∀ P' : Place k' F', P'.restrict k F = P → x ∈ P'.integers := by
  refine ⟨fun hx P' hP' ↦ P'.mem_integers_of_isIntegral (fun a ↦ ?_) hx, fun h ↦ ?_⟩
  · subst hP'
    exact (mem_integers_restrict_iff k F P' (a : F)).mp a.2
  by_contra hx
  have hxB : x ∉ (integralClosure P.integers F').toSubring := hx
  obtain ⟨V, hBV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxB
  have hk'V : ∀ c : k', algebraMap k' F' c ∈ V := fun c ↦ hBV (isIntegral_integers_algebraMap P c)
  have hV : V ≠ ⊤ := fun hV ↦ hxV (hV ▸ ValuationSubring.mem_top _)
  have hP' : (ofValuationSubring hF' hk'V hV).restrict k F = P := by
    refine (restrict_eq_iff_integers_le k F _ P).mpr fun f hf ↦ ?_
    rw [integers_ofValuationSubring]
    exact hBV (isIntegral_algebraMap (x := (⟨f, hf⟩ : P.integers)))
  exact hxV (integers_ofValuationSubring hF' hk'V hV ▸ h _ hP')
end Integral
theorem restrict_surjective_of_finiteDimensional [FiniteDimensional F F']
    (hF : IsFunctionField k F) (hF' : IsFunctionField k' F') :
    Function.Surjective (fun P' : Place k' F' ↦ restrict k F P') :=
  have := hF.finiteDimensional_baseExtension hF'
  have := Algebra.IsIntegral.of_finite k k'
  have := Algebra.IsIntegral.of_finite F F'
  restrict_surjective hF'
end Place
end TauCeti
end
end
