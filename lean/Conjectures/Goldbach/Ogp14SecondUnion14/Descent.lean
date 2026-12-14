import Mathlib

open WeierstrassCurve hiding IsIntegral
open WeierstrassCurve.Affine Polynomial
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

def model : WeierstrassCurve ℤ := ⟨0,0,1,-1387,68046⟩

abbrev curve := (model.map (Int.castRingHom ℚ)).toAffine

def coords : Fin 7 → ℚ × ℚ :=
  ![(-49, 135),(-47, 171),(-44, 209),(-16, 293),(13, 228),(21, 219),(43, 296)]

def GivenPoints (pts : Fin 7 → curve.Point) :=
  ∀ idx, ∃ proof : curve.Nonsingular (coords idx).1 (coords idx).2,
    pts idx = Point.some _ _ proof

theorem discriminant : model.Δ = -3527 * 518717629 := by
  norm_num [model, Δ, b₂, b₄, b₆, b₈]

scoped instance elliptic : curve.IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero, curve, toAffine, map_Δ, discriminant]
  norm_num

theorem coordinates_valid (idx : Fin 7) : curve.Nonsingular (coords idx).1 (coords idx).2 := by
  fin_cases idx <;> norm_num [coords, nonsingular_iff, equation_iff, curve, model,
    toAffine, WeierstrassCurve.map]

def cubic {field : Type} [CommRing field] (arg : field) : field :=
  4 * arg^3 - 5548 * arg + 272185

lemma no_root (arg : ℚ) : cubic arg ≠ 0 := by
  intro root
  have integral : IsIntegral ℤ (4 * arg) := by
    refine ⟨X^3 - C 22192 * X + C 4354960, by monicity!, ?_⟩
    norm_num
    unfold cubic at root
    linear_combination 16 * root
  obtain ⟨num, hnum⟩ := IsIntegrallyClosed.isIntegral_iff.mp integral
  have eq : num ^ 3 - 22192 * num + 4354960 = 0 := by
    apply Int.cast_injective (α := ℚ)
    change (num : ℚ) = 4 * arg at hnum
    push_cast
    rw [hnum]
    unfold cubic at root
    linear_combination 16 * root
  have modEq := congrArg (Int.castRingHom (ZMod 3)) eq
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at modEq
  exact (show ∀ val : ZMod 3, val^3 - 22192 * val + 4354960 ≠ 0 by decide) _ modEq

lemma double_injective_zero (pt : curve.Point) (eq : (2 : ℤ) • pt = 0) : pt = 0 := by
  rw [two_zsmul] at eq
  cases pt with
  | zero => rfl
  | some xx yy good =>
    exfalso
    have same := eq_neg_of_add_eq_zero_left eq
    rw [Point.neg_some] at same
    have neg := (Point.some.inj same).2
    have heq := good.left
    rw [equation_iff] at heq
    norm_num [curve, model, toAffine, WeierstrassCurve.map, negY] at neg heq
    apply no_root xx
    unfold cubic
    linear_combination -4 * heq + (2 * yy + 1) * neg

section Character

variable {field : Type} [Field field] [CharZero field] {root : field}

def factor (root : field) : curve.Point → field
  | .zero => 1
  | .some xx _ _ => (xx : field) - root

lemma factor_ne (hr : cubic root = 0) (pt : curve.Point) : factor root pt ≠ 0 := by
  cases pt with
  | zero => exact one_ne_zero
  | some xx yy good =>
    intro eq
    have er : (xx : field) = root := sub_eq_zero.mp eq
    subst root
    apply no_root xx
    apply Rat.cast_injective (α := field)
    simpa [cubic] using hr

lemma chord (hr : cubic root = 0) (left right : curve.Point) :
    IsSquare (factor root left * factor root right * factor root (left + right)) := by
  cases left with
  | zero => simp [← Point.zero_def, factor, IsSquare.mul_self]
  | some xx yy good =>
    cases right with
    | zero => simp [← Point.zero_def, factor, IsSquare.mul_self]
    | some x' y' good' =>
      by_cases vert : xx = x' ∧ yy = curve.negY x' y'
      · rw [Point.add_of_Y_eq vert.1 vert.2]
        simp [factor, vert.1, IsSquare.mul_self]
      rw [Point.add_some vert]
      let slopeVal := curve.slope xx x' yy y'
      let third := curve.addX xx x' slopeVal
      have poly := addPolynomial_slope good.left good'.left vert
      have ev := congrArg (Polynomial.aeval root) poly
      change aeval root (curve.addPolynomial xx yy slopeVal) =
        aeval root (-((X - C xx) * (X - C x') * (X - C third))) at ev
      simp only [addPolynomial, polynomial, eval_add, eval_sub, eval_pow, eval_mul, eval_X,
        eval_C, linePolynomial, map_add, map_sub, map_mul, map_neg, map_pow, aeval_X, aeval_C] at ev
      norm_num [curve, model, toAffine, WeierstrassCurve.map] at ev
      change IsSquare (((xx : field) - root) * ((x' : field) - root) * ((third : field) - root))
      refine (isSquare_iff_exists_sq _).mpr ⟨(slopeVal : field) * (root - xx) + yy + 1 / 2, ?_⟩
      unfold cubic at hr
      linear_combination -ev - hr / 4

omit [CharZero field] in
lemma cancel_square {val den : field} (hn : den ≠ 0) (hs : IsSquare (val * den ^ 2)) :
    IsSquare val := by
  simpa [hn] using hs.div (IsSquare.sq den)

lemma factor_double (hr : cubic root = 0) (pt : curve.Point) :
    IsSquare (factor root ((2 : ℤ) • pt)) := by
  rw [two_zsmul]
  apply cancel_square (factor_ne hr pt)
  rw [mul_comm, sq]
  exact chord hr pt pt

lemma sum_square (hr : cubic root = 0) {ind : Type} (family : ind → curve.Point)
    (indices : Finset ind) :
    IsSquare ((∏ idx ∈ indices, factor root (family idx)) *
      factor root (∑ idx ∈ indices, family idx)) := by
  induction indices using Finset.induction_on with
  | empty => simp [Point.zero_def, factor]
  | @insert idx rest hn ih =>
    rw [Finset.prod_insert hn, Finset.sum_insert hn]
    apply cancel_square (factor_ne hr (∑ pos ∈ rest, family pos))
    convert ih.mul (chord hr (family idx) (∑ pos ∈ rest, family pos)) using 1
    ring

lemma selected_square (hr : cubic root = 0) (family : Fin 7 → curve.Point)
    (bits : Fin 7 → ℕ) (hb : ∀ idx, bits idx ≤ 1)
    (pt : curve.Point) (he : ∑ idx, (bits idx : ℤ) • family idx = (2 : ℤ) • pt) :
    IsSquare (∏ idx, factor root (family idx) ^ bits idx) := by
  have hs := sum_square hr (fun idx => (bits idx : ℤ) • family idx) Finset.univ
  have single (idx) : factor root ((bits idx : ℤ) • family idx) =
      factor root (family idx) ^ bits idx := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb idx) with hz | ho
    · simp [hz, factor, Point.zero_def]
    · simp [ho]
  simp_rw [he, single] at hs
  apply cancel_square (factor_ne hr ((2 : ℤ) • pt))
  rw [sq, ← mul_assoc]
  exact hs.mul (factor_double hr pt)

end Character

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
