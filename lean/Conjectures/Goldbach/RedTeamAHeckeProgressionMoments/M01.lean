import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.EllipticSums
section
noncomputable section
namespace RamanujanPetersson
open ModularForm UpperHalfPlane
def tau (n : ℕ) : ℂ := (qExpansion 1 discriminant).coeff n
def symTrace : ℕ → ℤ → ℤ → ℤ
  | 0, _, _ => 1
  | 1, a, _ => a
  | (k + 2), a, q => a * symTrace (k + 1) a q - q * symTrace k a q
def traceFrob {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F) : ℤ :=
  (Fintype.card F : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)
def weierstrassOfCoeffs {F : Type*} (a : Fin 5 → F) : WeierstrassCurve F :=
  ⟨a 0, a 1, a 2, a 3, a 4⟩
def ellSum (F : Type*) [Field F] [Fintype F] [DecidableEq F] {M : Type*} [AddCommMonoid M]
    (g : WeierstrassCurve F → M) : M :=
  ∑ a : Fin 5 → F with (weierstrassOfCoeffs a).Δ ≠ 0, g (weierstrassOfCoeffs a)
def jOf {F : Type*} [Field F] (W : WeierstrassCurve F) : F := W.c₄ ^ 3 / W.Δ
instance (p : ℕ) [Fact p.Prime] (n : ℕ) : Fintype (GaloisField p n) := Fintype.ofFinite _
instance (p : ℕ) [Fact p.Prime] (n : ℕ) : DecidableEq (GaloisField p n) := Classical.decEq _
def variableChangeCard (q : ℕ) : ℕ := (q - 1) * q ^ 3
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Basic
section
noncomputable section
namespace RamanujanPetersson
open Finset
def hurwitzWeight (a b c : ℤ) : ℚ :=
  if a = b ∧ b = c then 1 / 3 else if b = 0 ∧ a = c then 1 / 2 else 1
def IsReducedForm (a b c : ℤ) : Prop :=
  0 < a ∧ |b| ≤ a ∧ a ≤ c ∧ ((|b| = a ∨ a = c) → 0 ≤ b)
instance (a b c : ℤ) : Decidable (IsReducedForm a b c) := by
  unfold IsReducedForm; infer_instance
def hurwitz (N : ℤ) : ℚ :=
  if N = 0 then -1 / 12 else
    ∑ x ∈ Finset.Icc (1 : ℤ) N ×ˢ Finset.Icc (-N) N ×ˢ Finset.Icc (1 : ℤ) N with
      IsReducedForm x.1 x.2.1 x.2.2 ∧ 4 * x.1 * x.2.2 - x.2.1 ^ 2 = N,
      hurwitzWeight x.1 x.2.1 x.2.2
def hurwitzP (p : ℕ) (N : ℤ) : ℚ :=
  hurwitz N - if (p : ℤ) ^ 2 ∣ N then p * hurwitz (N / (p : ℤ) ^ 2) else 0
def shortW {F : Type*} [CommRing F] (a b : F) : WeierstrassCurve F := ⟨0, 0, 0, a, b⟩
def traceCount (F : Type*) [Field F] [Fintype F] [DecidableEq F] (t : ℤ) : ℕ :=
  #{x : F × F | 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = t}
def minDivSum (k m : ℕ) : ℕ := ∑ d ∈ m.divisors, min d (m / d) ^ k
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ShortWeierstrassCoeffs
section
section
namespace RamanujanPetersson
open WeierstrassCurve
variable {F : Type*} [Field F]
def coeffsOf (p : (F × F) × (F × F × F)) : Fin 5 → F :=
  ![2 * p.2.2.1, 3 * p.2.1 - p.2.2.1 ^ 2, 2 * p.2.2.2,
    p.1.1 + 3 * p.2.1 ^ 2 - 2 * p.2.2.1 * p.2.2.2,
    p.1.2 + p.2.1 * p.1.1 + p.2.1 ^ 3 - p.2.2.2 ^ 2]
theorem weierstrassOfCoeffs_coeffsOf (p : (F × F) × (F × F × F)) :
    weierstrassOfCoeffs (coeffsOf p) =
      (VariableChange.mk 1 p.2.1 p.2.2.1 p.2.2.2 : VariableChange F) • shortW p.1.1 p.1.2 := by
  obtain ⟨⟨a, b⟩, r, s, t⟩ := p
  ext <;> simp [weierstrassOfCoeffs, coeffsOf, shortW, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆]
theorem coeffsOf_injective (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Function.Injective (coeffsOf (F := F)) := by
  rintro ⟨⟨a, b⟩, r, s, t⟩ ⟨⟨a', b'⟩, r', s', t'⟩ h
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have e4 := congrFun h 4
  simp only [coeffsOf, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at e0 e1 e2 e3 e4
  have hs : s = s' := mul_left_cancel₀ h2 e0
  subst hs
  have hr : r = r' := mul_left_cancel₀ h3 (by linear_combination e1)
  subst hr
  have ht : t = t' := mul_left_cancel₀ h2 e2
  subst ht
  have ha : a = a' := by linear_combination e3
  subst ha
  have hb : b = b' := by linear_combination e4
  subst hb
  rfl
theorem coeffsOf_bijective [Finite F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Function.Bijective (coeffsOf (F := F)) := by
  have := Fintype.ofFinite F
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨coeffsOf_injective h2 h3, ?_⟩
  simp [Fintype.card_prod, pow_succ]
  ring
theorem Δ_shortW (a b : F) : (shortW a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp [shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring
theorem Δ_coeffsOf_ne_zero_iff (h2 : (2 : F) ≠ 0) (p : (F × F) × (F × F × F)) :
    (weierstrassOfCoeffs (coeffsOf p)).Δ ≠ 0 ↔ 4 * p.1.1 ^ 3 + 27 * p.1.2 ^ 2 ≠ 0 := by
  rw [weierstrassOfCoeffs_coeffsOf, variableChange_Δ, Δ_shortW]
  have hu : ((1 : Fˣ) : F) ≠ 0 := one_ne_zero
  have h16 : (-16 : F) ≠ 0 := by
    have : (-16 : F) = -(2 ^ 4) := by norm_num
    rw [this]; exact neg_ne_zero.2 (pow_ne_zero 4 h2)
  have h16' : (16 : F) ≠ 0 := by simpa using h16
  simp [h16']
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ShortWeierstrassPoints
section
section
namespace RamanujanPetersson
open WeierstrassCurve
variable {F : Type*} [Field F]
theorem varChange_equation_iff (W : WeierstrassCurve F) (C : VariableChange F) (x y : F) :
    (C • W).toAffine.Equation x y ↔
      W.toAffine.Equation (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rw [Affine.equation_iff', Affine.equation_iff']
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, Units.val_inv_eq_inv_val]
  have key : ∀ A B : F, A = (C.u : F)⁻¹ ^ 6 * B → (A = 0 ↔ B = 0) := by
    intro A B h
    rw [h]
    simp [hu]
  refine key _ _ ?_
  field_simp
  ring
theorem varChange_nonsingular_iff (W : WeierstrassCurve F) (C : VariableChange F) (x y : F) :
    (C • W).toAffine.Nonsingular x y ↔
      W.toAffine.Nonsingular (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rw [Affine.nonsingular_iff', Affine.nonsingular_iff', varChange_equation_iff]
  refine and_congr_right fun _ => ?_
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    Units.val_inv_eq_inv_val]
  have hY : 2 * y + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x +
        (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) =
      (C.u : F)⁻¹ ^ 3 * (2 * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) + W.a₁ *
        (C.u ^ 2 * x + C.r) + W.a₃) := by
    field_simp
    ring
  have hX : (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * y -
      (3 * x ^ 2 + 2 * ((C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2)) * x +
        (C.u : F)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
          3 * C.r ^ 2 - 2 * C.s * C.t)) =
      (C.u : F)⁻¹ ^ 4 * ((W.a₁ * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) -
        (3 * (C.u ^ 2 * x + C.r) ^ 2 + 2 * W.a₂ * (C.u ^ 2 * x + C.r) + W.a₄)) +
        C.s * (2 * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) + W.a₁ * (C.u ^ 2 * x + C.r) +
          W.a₃)) := by
    field_simp
    ring
  rw [hX, hY]
  generalize W.a₁ * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) -
        (3 * (C.u ^ 2 * x + C.r) ^ 2 + 2 * W.a₂ * (C.u ^ 2 * x + C.r) + W.a₄) = a
  generalize 2 * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) + W.a₁ * (C.u ^ 2 * x + C.r) + W.a₃ = b
  have hv : (C.u : F)⁻¹ ≠ 0 := inv_ne_zero hu
  by_cases hb : b = 0
  · simp [hb]
  · simp [hb]
noncomputable def varChangePointEquiv (W : WeierstrassCurve F) (C : VariableChange F) :
    (C • W).toAffine.Point ≃ W.toAffine.Point where
  toFun
    | .zero => .zero
    | .some x y h => .some (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t)
        ((varChange_nonsingular_iff W C x y).1 h)
  invFun
    | .zero => .zero
    | .some x y h => .some ((C.u : F)⁻¹ ^ 2 * (x - C.r))
        ((C.u : F)⁻¹ ^ 3 * (y - C.t - C.s * (x - C.r)))
        ((varChange_nonsingular_iff W C _ _).2 (by
          have hu : (C.u : F) ≠ 0 := C.u.ne_zero
          convert h using 2 <;> field_simp <;> ring))
  left_inv P := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    cases P with
    | zero => rfl
    | some x y h =>
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      constructor <;> field_simp <;> ring
  right_inv P := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    cases P with
    | zero => rfl
    | some x y h =>
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      constructor <;> field_simp <;> ring
theorem natCard_point_varChange [Finite F] (W : WeierstrassCurve F) (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point :=
  Nat.card_congr (varChangePointEquiv W C)
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ShortWeierstrass
section
section
namespace RamanujanPetersson
theorem traceFrob_variableChange' {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F)
    (C : WeierstrassCurve.VariableChange F) : traceFrob (C • W) = traceFrob W := by
  unfold traceFrob
  rw [natCard_point_varChange]
theorem ellSum_eq_shortSum {F : Type*} [Field F] [Fintype F] [DecidableEq F] (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (g : ℤ → ℤ) :
    ellSum F (fun W => g (traceFrob W)) = (Fintype.card F : ℤ) ^ 3 *
      ∑ x : F × F with 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0, g (traceFrob (shortW x.1 x.2)) := by
  unfold ellSum
  rw [Finset.sum_filter, ← Fintype.sum_bijective _ (coeffsOf_bijective h2 h3)
    (fun p => if (weierstrassOfCoeffs (coeffsOf p)).Δ ≠ 0 then
      g (traceFrob (weierstrassOfCoeffs (coeffsOf p))) else 0) _ (fun p => rfl)]
  have key : ∀ p : (F × F) × (F × F × F),
      (if (weierstrassOfCoeffs (coeffsOf p)).Δ ≠ 0 then
        g (traceFrob (weierstrassOfCoeffs (coeffsOf p))) else 0) =
      if 4 * p.1.1 ^ 3 + 27 * p.1.2 ^ 2 ≠ 0 then g (traceFrob (shortW p.1.1 p.1.2)) else 0 := by
    intro p
    rw [weierstrassOfCoeffs_coeffsOf, traceFrob_variableChange']
    have := Δ_coeffsOf_ne_zero_iff h2 p
    rw [weierstrassOfCoeffs_coeffsOf] at this
    simp only [this]
  simp_rw [key]
  rw [Fintype.sum_prod_type, Finset.sum_filter]
  simp [Fintype.sum_prod_type, Finset.mul_sum, Fintype.card_prod, pow_succ, mul_comm, mul_assoc]
end RamanujanPetersson
end
end

-- RamanujanPetersson.EllipticCurve.QuadraticTwistTrace
section
section
namespace RamanujanPetersson
open WeierstrassCurve WeierstrassCurve.Affine
section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def pointEquivOptionQ (W : WeierstrassCurve F) [W.IsElliptic] :
    W.toAffine.Point ≃ Option {xy : F × F // W.toAffine.Equation xy.1 xy.2} where
  toFun
    | .zero => none
    | .some x y h => some ⟨(x, y), equation_iff_nonsingular.mpr h⟩
  invFun
    | none => .zero
    | some p => .some p.1.1 p.1.2 (equation_iff_nonsingular.mp p.2)
  left_inv P := by cases P <;> rfl
  right_inv P := by rcases P with _ | ⟨⟨x, y⟩, h⟩ <;> rfl
theorem traceFrob_eq_neg_sum (hF : ringChar F ≠ 2) (W : WeierstrassCurve F) [W.IsElliptic]
    (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) :
    traceFrob W = - ∑ x : F, quadraticChar F (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by
  classical
  unfold traceFrob
  rw [Nat.card_congr (pointEquivOptionQ W), Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_subtype]
  have hsub : (Finset.univ.filter fun xy : F × F => W.toAffine.Equation xy.1 xy.2).card =
      ∑ x : F, ((x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ : F) |> fun c =>
        (Finset.univ.filter fun y : F => y ^ 2 = c).card) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    change _ = (Finset.univ.filter fun y : F => y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆).card
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    have : W.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
      rw [equation_iff]; simp [h1, h3]
    simp only [this]
  rw [hsub]
  have hq : ∀ c : F, ((Finset.univ.filter fun y : F => y ^ 2 = c).card : ℤ) =
      quadraticChar F c + 1 := by
    intro c
    have := quadraticChar_card_sqrts hF c
    simpa [Set.toFinset_ofPred] using this
  push_cast
  simp only [hq, Finset.sum_add_distrib]
  simp [Finset.card_univ]
omit [Fintype F] [DecidableEq F] in
lemma Δ_twist (W W' : WeierstrassCurve F) (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) (d : F)
    (h1' : W'.a₁ = 0) (h2' : W'.a₂ = d * W.a₂) (h3' : W'.a₃ = 0) (h4' : W'.a₄ = d ^ 2 * W.a₄)
    (h6' : W'.a₆ = d ^ 3 * W.a₆) : W'.Δ = d ^ 6 * W.Δ := by
  simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, h1, h3, h1', h2', h3', h4', h6']
  ring
omit [Fintype F] [DecidableEq F] in
lemma isElliptic_twist (W W' : WeierstrassCurve F) [W.IsElliptic] (h1 : W.a₁ = 0)
    (h3 : W.a₃ = 0) (d : F) (hd : d ≠ 0)
    (h1' : W'.a₁ = 0) (h2' : W'.a₂ = d * W.a₂) (h3' : W'.a₃ = 0) (h4' : W'.a₄ = d ^ 2 * W.a₄)
    (h6' : W'.a₆ = d ^ 3 * W.a₆) : W'.IsElliptic := by
  rw [isElliptic_iff, Δ_twist W W' h1 h3 d h1' h2' h3' h4' h6']
  exact (IsUnit.pow _ (isUnit_iff_ne_zero.mpr hd)).mul W.isUnit_Δ
omit [DecidableEq F] in
theorem traceFrob_twist (hF : ringChar F ≠ 2) (W W' : WeierstrassCurve F) [W.IsElliptic]
    [W'.IsElliptic] (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) (d : F) (hd : ¬ IsSquare d)
    (h1' : W'.a₁ = 0) (h2' : W'.a₂ = d * W.a₂) (h3' : W'.a₃ = 0) (h4' : W'.a₄ = d ^ 2 * W.a₄)
    (h6' : W'.a₆ = d ^ 3 * W.a₆) : traceFrob W' = - traceFrob W := by
  classical
  have hd0 : d ≠ 0 := fun h => hd (h ▸ ⟨0, by simp⟩)
  rw [traceFrob_eq_neg_sum hF W' h1' h3', traceFrob_eq_neg_sum hF W h1 h3, neg_neg,
    ← Equiv.sum_comp (Equiv.mulLeft₀ d hd0)]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  change -quadraticChar F ((d * y) ^ 3 + W'.a₂ * (d * y) ^ 2 + W'.a₄ * (d * y) + W'.a₆) = _
  have e : (d * y) ^ 3 + W'.a₂ * (d * y) ^ 2 + W'.a₄ * (d * y) + W'.a₆ =
      d ^ 3 * (y ^ 3 + W.a₂ * y ^ 2 + W.a₄ * y + W.a₆) := by
    rw [h2', h4', h6']; ring
  rw [e, map_mul, map_pow, quadraticChar_neg_one_iff_not_isSquare.mpr hd]
  norm_num
omit [DecidableEq F] in
theorem traceFrob_twist_short (hF : ringChar F ≠ 2) (A B d : F) (hd : ¬ IsSquare d)
    [(⟨0, 0, 0, A, B⟩ : WeierstrassCurve F).IsElliptic]
    [(⟨0, 0, 0, d ^ 2 * A, d ^ 3 * B⟩ : WeierstrassCurve F).IsElliptic] :
    traceFrob (⟨0, 0, 0, d ^ 2 * A, d ^ 3 * B⟩ : WeierstrassCurve F) =
      - traceFrob (⟨0, 0, 0, A, B⟩ : WeierstrassCurve F) :=
  traceFrob_twist hF _ _ rfl rfl d hd rfl (by simp) rfl rfl rfl
end
end RamanujanPetersson
end
end
