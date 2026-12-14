import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M01
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.Frobenius

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.EllipticCurve.JLine.VarChange
section
section
namespace RamanujanPetersson
open WeierstrassCurve
variable {F : Type*} [Field F]
def vcEquiv (C : VariableChange F) : F × F ≃ F × F where
  toFun p := ((C.u : F) ^ 2 * p.1 + C.r, (C.u : F) ^ 3 * p.2 + (C.u : F) ^ 2 * C.s * p.1 + C.t)
  invFun p := ((C.u : F)⁻¹ ^ 2 * (p.1 - C.r),
    (C.u : F)⁻¹ ^ 3 * (p.2 - C.t - (C.u : F) ^ 2 * C.s * ((C.u : F)⁻¹ ^ 2 * (p.1 - C.r))))
  left_inv p := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    ext <;> simp only <;> field_simp <;> ring
  right_inv p := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    ext <;> simp only <;> field_simp <;> ring
lemma equation_variableChange (C : VariableChange F) (W : WeierstrassCurve F) (x y : F) :
    (C • W).toAffine.Equation x y ↔
      W.toAffine.Equation (vcEquiv C (x, y)).1 (vcEquiv C (x, y)).2 := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rw [Affine.equation_iff, Affine.equation_iff]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, Units.val_inv_eq_inv_val, vcEquiv, Equiv.coe_fn_mk]
  have key : ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ^ 2 +
      W.a₁ * ((C.u : F) ^ 2 * x + C.r) * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) +
      W.a₃ * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) -
      (((C.u : F) ^ 2 * x + C.r) ^ 3 + W.a₂ * ((C.u : F) ^ 2 * x + C.r) ^ 2 +
        W.a₄ * ((C.u : F) ^ 2 * x + C.r) + W.a₆) =
      (C.u : F) ^ 6 * (y ^ 2 + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x * y +
        (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) * y -
        (x ^ 3 + (C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * x ^ 2 +
          (C.u : F)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
            3 * C.r ^ 2 - 2 * C.s * C.t) * x +
          (C.u : F)⁻¹ ^ 6 * (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
            C.r * C.t * W.a₁))) := by
    field_simp
    ring
  constructor
  · intro h
    linear_combination key + (C.u : F) ^ 6 * h
  · intro h
    apply mul_left_cancel₀ (pow_ne_zero 6 hu)
    linear_combination (-1 : F) * key + h
def pointEquivOption (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    W.toAffine.Point ≃ Option {p : F × F // W.toAffine.Equation p.1 p.2} where
  toFun
    | .zero => none
    | .some x y h => some ⟨(x, y), h.1⟩
  invFun
    | none => .zero
    | some p => .some p.1.1 p.1.2 ((Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp p.2)
  left_inv P := by cases P <;> rfl
  right_inv o := by rcases o with _ | p <;> rfl
lemma natCard_point [Finite F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    Nat.card W.toAffine.Point = Nat.card {p : F × F // W.toAffine.Equation p.1 p.2} + 1 := by
  have := Fintype.ofFinite F
  classical
  rw [Nat.card_congr (pointEquivOption W hΔ), Nat.card_eq_fintype_card, Fintype.card_option,
    Nat.card_eq_fintype_card]
lemma natCard_equation_variableChange (C : VariableChange F) (W : WeierstrassCurve F) :
    Nat.card {p : F × F // (C • W).toAffine.Equation p.1 p.2} =
      Nat.card {p : F × F // W.toAffine.Equation p.1 p.2} :=
  Nat.card_congr ((vcEquiv C).subtypeEquiv fun p => equation_variableChange C W p.1 p.2)
lemma natCard_point_variableChange [Finite F] (C : VariableChange F) (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) : Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have h : (C • W).Δ ≠ 0 := by
    rw [variableChange_Δ]; exact mul_ne_zero (pow_ne_zero _ (by simp)) hΔ
  rw [natCard_point _ h, natCard_point _ hΔ, natCard_equation_variableChange]
lemma nonsingular_variableChange (C : VariableChange F) (W : WeierstrassCurve F) (x y : F) :
    (C • W).toAffine.Nonsingular x y ↔
      W.toAffine.Nonsingular (vcEquiv C (x, y)).1 (vcEquiv C (x, y)).2 := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rw [Affine.nonsingular_iff', Affine.nonsingular_iff', equation_variableChange]
  refine and_congr_right fun _ => ?_
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    Units.val_inv_eq_inv_val, vcEquiv, Equiv.coe_fn_mk]
  have g1 : (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * y -
      (3 * x ^ 2 + 2 * ((C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2)) * x +
        (C.u : F)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
          3 * C.r ^ 2 - 2 * C.s * C.t)) =
      (C.u : F)⁻¹ ^ 4 * ((W.a₁ * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) -
        (3 * ((C.u : F) ^ 2 * x + C.r) ^ 2 + 2 * W.a₂ * ((C.u : F) ^ 2 * x + C.r) + W.a₄)) +
        C.s * (2 * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) +
          W.a₁ * ((C.u : F) ^ 2 * x + C.r) + W.a₃)) := by
    field_simp
    ring
  have g2 : 2 * y + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x +
      (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) =
      (C.u : F)⁻¹ ^ 3 * (2 * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) +
          W.a₁ * ((C.u : F) ^ 2 * x + C.r) + W.a₃) := by
    field_simp
    ring
  rw [g1, g2]
  have hi : (C.u : F)⁻¹ ≠ 0 := inv_ne_zero hu
  simp only [mul_ne_zero_iff, ne_eq, pow_eq_zero_iff, hi, not_false_eq_true, true_and,
    OfNat.ofNat_ne_zero]
  by_cases h : 2 * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) +
          W.a₁ * ((C.u : F) ^ 2 * x + C.r) + W.a₃ = 0
  · simp [h]
  · simp [h]
noncomputable def pointEquivNS (W : WeierstrassCurve F) :
    W.toAffine.Point ≃ Option {p : F × F // W.toAffine.Nonsingular p.1 p.2} where
  toFun
    | .zero => none
    | .some x y h => some ⟨(x, y), h⟩
  invFun
    | none => .zero
    | some p => .some p.1.1 p.1.2 p.2
  left_inv P := by cases P <;> rfl
  right_inv o := by rcases o with _ | p <;> rfl
end RamanujanPetersson
end
end

-- RamanujanPetersson.EllipticCurve.Hasse.ShortNF
section
section
namespace RamanujanPetersson.Hasse
open WeierstrassCurve WeierstrassCurve.Affine
theorem natCard_point_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : WeierstrassCurve.VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point :=
  Nat.card_congr ((pointEquivNS (C • W)).trans
    ((Equiv.optionCongr ((vcEquiv C).subtypeEquiv fun p =>
      nonsingular_variableChange C W p.1 p.2)).trans (pointEquivNS W).symm))
theorem shortCurve_isElliptic {F : Type*} [Field F] (a b : F) (h2 : (2 : F) ≠ 0)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : (shortCurve a b).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero]
  have : (shortCurve a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [shortCurve, Δ, b₂, b₄, b₆, b₈]; ring
  rw [this]
  exact mul_ne_zero (by
    have : (-16 : F) = -(2 ^ 4) := by norm_num
    rw [this]; exact neg_ne_zero.mpr (pow_ne_zero _ h2)) hΔ
theorem exists_short {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (W : WeierstrassCurve F) [W.IsElliptic] :
    ∃ a b : F, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 ∧
      Nat.card W.toAffine.Point = Nat.card (shortCurve a b).toAffine.Point := by
  let : Invertible (2 : F) := invertibleOfNonzero h2
  let : Invertible (3 : F) := invertibleOfNonzero h3
  set C := W.toShortNF
  have hS : (C • W).IsShortNF := W.toShortNF_spec
  have heq : C • W = shortCurve (C • W).a₄ (C • W).a₆ := by
    ext <;> simp [shortCurve, a₂_of_isShortNF]
  refine ⟨(C • W).a₄, (C • W).a₆, ?_, ?_⟩
  · have h := (C • W).isUnit_Δ.ne_zero
    rw [Δ_of_isShortNF] at h
    intro h0; apply h; rw [h0]; ring
  · rw [← heq]; exact (natCard_point_variableChange W C).symm
end RamanujanPetersson.Hasse
end
end

-- RamanujanPetersson.EllipticCurve.Hasse.PointCount
section
section
namespace RamanujanPetersson.Hasse
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a b : F)
theorem natCard_point_short [(shortCurve a b).IsElliptic] (hq : Odd (Fintype.card F)) :
    Nat.card (shortCurve a b).toAffine.Point =
      1 + 2 * Fintype.card {c : F // (fPoly a b).eval c ≠ 0 ∧ IsSquare ((fPoly a b).eval c)} +
        Fintype.card {c : F // (fPoly a b).eval c = 0} := by
  have hF : ringChar F ≠ 2 := fun h => by
    have := FiniteField.even_card_iff_char_two.mp h
    have h2 := Nat.odd_iff.mp hq
    omega
  have hΔ : (shortCurve a b).Δ ≠ 0 := (shortCurve a b).isUnit_Δ.ne_zero
  have hset : ∀ p : F × F, (shortCurve a b).toAffine.Equation p.1 p.2 ↔
      p.2 ^ 2 = (fPoly a b).eval p.1 := by
    intro p
    simp [Affine.equation_iff, shortCurve, fPoly]
  have hcard : (Nat.card {p : F × F // (shortCurve a b).toAffine.Equation p.1 p.2} : ℤ) =
      ∑ x : F, (quadraticChar F ((fPoly a b).eval x) + 1) := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hset), Nat.card_eq_fintype_card,
      Fintype.card_subtype, Finset.card_filter]
    push_cast
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← quadraticChar_card_sqrts hF, Set.toFinset_card, Fintype.card_subtype, Finset.card_filter]
    simp
  have hterm : ∀ x : F, quadraticChar F ((fPoly a b).eval x) + 1 =
      (if (fPoly a b).eval x = 0 then 1 else 0) +
        2 * (if (fPoly a b).eval x ≠ 0 ∧ IsSquare ((fPoly a b).eval x) then 1 else 0) := by
    intro x
    set v := (fPoly a b).eval x
    by_cases h0 : v = 0
    · simp [h0]
    · by_cases hs : IsSquare v
      · simp [h0, hs, quadraticChar_one_iff_isSquare h0 |>.mpr hs]
      · simp [h0, hs, quadraticChar_neg_one_iff_not_isSquare.mpr hs]
  have : (Nat.card (shortCurve a b).toAffine.Point : ℤ) = 1 +
      2 * (Fintype.card {c : F // (fPoly a b).eval c ≠ 0 ∧ IsSquare ((fPoly a b).eval c)} : ℤ) +
        (Fintype.card {c : F // (fPoly a b).eval c = 0} : ℤ) := by
    rw [natCard_point _ hΔ]
    push_cast
    rw [hcard, Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_add_distrib, ← Finset.mul_sum,
      Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
    push_cast
    ring
  exact_mod_cast this
end RamanujanPetersson.Hasse
end
end

-- RamanujanPetersson.EllipticCurve.Hasse.FrobCount
section
section
namespace RamanujanPetersson.Hasse
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (RatFunc F)]
  (a b : F) [(twist a b).IsElliptic] [(shortCurve a b).IsElliptic]
omit [DecidableEq (RatFunc F)] [(twist a b).IsElliptic] [(shortCurve a b).IsElliptic] in
theorem card_partition (_hq : Odd (Fintype.card F)) :
    Fintype.card {c : F // (fPoly a b).eval c ≠ 0 ∧ ¬ IsSquare ((fPoly a b).eval c)} +
      Fintype.card {c : F // (fPoly a b).eval c ≠ 0 ∧ IsSquare ((fPoly a b).eval c)} +
      Fintype.card {c : F // (fPoly a b).eval c = 0} = Fintype.card F := by
  have e : ∀ c : F, (1 : ℕ) =
      (if (fPoly a b).eval c ≠ 0 ∧ ¬ IsSquare ((fPoly a b).eval c) then 1 else 0) +
      (if (fPoly a b).eval c ≠ 0 ∧ IsSquare ((fPoly a b).eval c) then 1 else 0) +
      (if (fPoly a b).eval c = 0 then 1 else 0) := by
    intro c
    by_cases h0 : (fPoly a b).eval c = 0 <;> by_cases hs : IsSquare ((fPoly a b).eval c) <;>
      simp [h0, hs]
  simp_rw [Fintype.card_subtype, Finset.card_filter, ← Finset.sum_add_distrib]
  calc _ = ∑ c : F, 1 := Finset.sum_congr rfl fun c _ => (e c).symm
    _ = _ := by simp
omit [DecidableEq F] in
theorem ht_Psi_sub_eq_natCard (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hq : Odd (Fintype.card F)) (hq3 : 3 ≤ Fintype.card F) :
    ht a b (Psi a b hq - P0 a b) = Nat.card (shortCurve a b).toAffine.Point := by
  classical
  rw [ht_Psi_sub a b hq hq3, natCard_point_short a b hq]
  have hN := natDegree_nPoly a b hq3 hq
  have hD : ((X ^ Fintype.card F - X : F[X]) ^ 2).natDegree = 2 * Fintype.card F := by
    rw [natDegree_pow, Polynomial.natDegree_X_pow_sub_X (Fintype.one_lt_card (α := F))]
  have hne : ¬(nPoly a b = 0 ∧ (X ^ Fintype.card F - X : F[X]) ^ 2 = 0) := by
    rintro ⟨h, -⟩
    rw [h] at hN; simp at hN
  rw [projHeight_pair _ _ hne, hN, hD, natDegree_gcd_nPoly a b h2 h3 hΔ hq]
  have := card_partition a b hq
  omega
end RamanujanPetersson.Hasse
end
end

-- RamanujanPetersson.EllipticCurve.Hasse
section
section
namespace RamanujanPetersson
open Hasse
theorem traceFrob_sq_le {F : Type*} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (W : WeierstrassCurve F) [W.IsElliptic] : traceFrob W ^ 2 ≤ 4 * (Fintype.card F : ℤ) := by
  classical
  obtain ⟨a, b, hΔ, hN⟩ := exists_short h2 h3 W
  have hq : Odd (Fintype.card F) :=
    Nat.odd_iff.mpr <| FiniteField.odd_card_of_char_ne_two fun h => h2 (by
      have : CharP F 2 := ringChar.of_eq h
      simpa using CharP.cast_eq_zero F 2)
  have hq3 : 3 ≤ Fintype.card F := by
    have := Fintype.one_lt_card (α := F)
    obtain ⟨k, hk⟩ := hq
    omega
  have : (shortCurve a b).IsElliptic := shortCurve_isElliptic a b h2 hΔ
  have : (twist a b).IsElliptic := twist_isElliptic a b h2 hΔ
  have key := sq_le_of_ht_Psi_sub a b h2 hΔ hq _
    (ht_Psi_sub_eq_natCard a b h2 h3 hΔ hq hq3)
  have : traceFrob W =
      (Fintype.card F : ℤ) + 1 - (Nat.card (shortCurve a b).toAffine.Point : ℤ) := by
    rw [traceFrob, hN]
  rw [this]
  exact key
end RamanujanPetersson
end
end
