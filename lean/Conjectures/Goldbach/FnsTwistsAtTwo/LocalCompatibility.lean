import Conjectures.Goldbach.FnsTwistsAtTwo.LocalModels
import Conjectures.Goldbach.FnsTwistsAtTwo.ThreeTorsionModel
import Conjectures.Goldbach.FnsTwistsAtTwo.TorsionReduction

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

noncomputable section

abbrev GeometricPoint (E : WeierstrassCurve ℚ) :=
  (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point

theorem frey_supersingular_model_at_two {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation (AlgebraicClosure ℚ) Γ₀) (h2 : v 2 < 1) {a b c d : ℤ} {p : ℕ}
    (hc : Odd c) (hd : d ≠ 0) (heq : a ^ 2 + b ^ 3 = c ^ p) :
    ∃ (C : VariableChange (AlgebraicClosure ℚ)) (s : AlgebraicClosure ℚ),
      C • (freyCurve a b d).baseChange (AlgebraicClosure ℚ) = ⟨s, 0, 1, 0, 0⟩ ∧
      v s < 1 ∧ v (C • (freyCurve a b d).baseChange (AlgebraicClosure ℚ)).Δ = 1 := by
  let K := AlgebraicClosure ℚ
  let W := (freyCurve a b d).baseChange K
  let A : K := 3 * ((d : K) ^ 2 * (b : K))
  let B : K := -2 * ((d : K) ^ 3 * (a : K))
  have hW : W = shortModel A B := by
    ext <;> simp [W, freyCurve, shortModel, A, B, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have he : (a : K) ^ 2 + (b : K) ^ 3 = (c : K) ^ p := by exact_mod_cast heq
  have hΔ : W.Δ = -(12 : K) ^ 3 * (d : K) ^ 6 * (c : K) ^ p := by
    simp only [W, WeierstrassCurve.baseChange, map_Δ, frey_discriminant, map_mul, map_pow, map_neg, map_add,
      map_ofNat, map_intCast, he]
  have h₄ : W.c₄ = -(12 : K) ^ 2 * (d : K) ^ 2 * (b : K) := by
    simp only [W, WeierstrassCurve.baseChange, map_c₄, frey_c4, map_mul, map_pow, map_neg,
      map_ofNat, map_intCast]
  have hd' : (d : K) ≠ 0 := by exact_mod_cast hd
  have hvc : v (c : K) = 1 := by
    obtain ⟨k, hk⟩ := hc
    rw [hk, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one, add_comm]
    apply v.map_one_add_of_lt
    rw [map_mul]
    calc
      v 2 * v (k : K) ≤ v 2 * 1 := by gcongr; exact intCast_valuation_le_one v k
      _ < 1 := by rwa [mul_one]
  have hc' : (c : K) ≠ 0 := by
    intro h
    rw [h, map_zero] at hvc
    exact zero_ne_one hvc
  have hΔ₀ : W.Δ ≠ 0 := by
    rw [hΔ]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hd')) (pow_ne_zero _ hc')
  have h12 : v (12 : K) < 1 := by
    rw [show (12 : K) = 2 * (6 : ℤ) by norm_num, map_mul]
    calc
      v 2 * v (6 : ℤ) ≤ v 2 * 1 := by gcongr; exact intCast_valuation_le_one v 6
      _ < 1 := by rwa [mul_one]
  have h12₀ : 0 < v (12 : K) := zero_lt_iff.mpr ((map_ne_zero v).mpr (by norm_num))
  have h12₃ : v (12 : K) ^ 3 < 1 := by
    simpa only [one_pow] using pow_lt_pow_left₀ h12 zero_le (by decide : 3 ≠ 0)
  have hj : v (W.c₄ ^ 3) < v W.Δ := by
    rw [hΔ, h₄]
    simp only [map_mul, map_pow, v.map_neg, hvc, one_pow, mul_one]
    calc
      (v (12 : K) ^ 2 * v (d : K) ^ 2 * v (b : K)) ^ 3 ≤
          (v (12 : K) ^ 2 * v (d : K) ^ 2) ^ 3 := by
        calc
          _ ≤ (v (12 : K) ^ 2 * v (d : K) ^ 2 * 1) ^ 3 := by
            gcongr
            exact intCast_valuation_le_one v b
          _ = _ := by rw [mul_one]
      _ = v (12 : K) ^ 6 * v (d : K) ^ 6 := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ < v (12 : K) ^ 3 * v (d : K) ^ 6 := by
        apply mul_lt_mul_of_pos_right _ (pow_pos (zero_lt_iff.mpr ((map_ne_zero v).mpr hd')) _)
        calc
          v (12 : K) ^ 6 = v (12 : K) ^ 3 * v (12 : K) ^ 3 := by rw [← pow_add]
          _ < 1 * v (12 : K) ^ 3 := mul_lt_mul_of_pos_right h12₃ (pow_pos h12₀ _)
          _ = _ := one_mul _
  rw [hW] at hΔ₀ hj
  simpa only [← hW, W] using exists_supersingular_model v h2 A B hΔ₀ hj


def torsion (p : ℕ) (E : WeierstrassCurve ℚ) : AddSubgroup (GeometricPoint E) :=
  ((p : ℤ) • AddMonoidHom.id (GeometricPoint E)).ker

noncomputable def torsionAction (p : ℕ) (E : WeierstrassCurve ℚ)
    (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (P : torsion p E) : torsion p E :=
  let f := Point.map (W' := E.toAffine) g.toAlgHom
  ⟨f P.val, by
    change (p : ℤ) • f P.val = 0
    rw [← map_zsmul, show (p : ℤ) • P.val = 0 from P.property, map_zero]⟩

def TorsionCongruent (p : ℕ) (E F : WeierstrassCurve ℚ) : Prop :=
  ∃ u : torsion p E →+ torsion p F, Function.Bijective u ∧
    ∀ g P, u (torsionAction p E g P) = torsionAction p F g (u P)

private theorem torsionCongruent_self (p : ℕ) (E : WeierstrassCurve ℚ) :
    TorsionCongruent p E E :=
  ⟨AddMonoidHom.id _, Function.bijective_id, fun _ _ => rfl⟩

/-- Equivariant torsion isomorphisms identify the Galois elements fixing all torsion points. -/
theorem fixes_torsion_iff {p : ℕ} {E F : WeierstrassCurve ℚ} (h : TorsionCongruent p E F)
    (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    (∀ P, torsionAction p E g P = P) ↔ (∀ Q, torsionAction p F g Q = Q) := by
  obtain ⟨u, hu, heq⟩ := h
  constructor
  · intro hE Q
    obtain ⟨P, rfl⟩ := hu.surjective Q
    rw [← heq, hE]
  · intro hF P
    apply hu.injective
    rw [heq, hF]

theorem exists_place_at_two :
    ∃ A : ValuationSubring (AlgebraicClosure ℚ), A.valuation 2 < 1 := by
  let i := Int.castRingHom (AlgebraicClosure ℚ)
  let A := i.range
  let x : A := ⟨i 2, ⟨2, rfl⟩⟩
  have hx : ¬IsUnit x := by
    intro hu
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨m, hm⟩ : ∃ m, i m = (z : AlgebraicClosure ℚ) := z.property
    have hz' := congrArg (fun w : A => (w : AlgebraicClosure ℚ)) hz
    change i 2 * (z : AlgebraicClosure ℚ) = 1 at hz'
    have he : i (2 * m) = i 1 := by
      rwa [map_mul, hm, map_one]
    have he' : 2 * m = 1 := Int.cast_injective (α := AlgebraicClosure ℚ) he
    omega
  obtain ⟨V, -, hV⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {x})
    (fun h => hx (Ideal.span_singleton_eq_top.mp h))
  exact ⟨V, V.mem_nonunits_iff.mp (hV ⟨x, Ideal.subset_span rfl, by simp [x, i]⟩)⟩


theorem reference_zero_inertia_fixes_torsion {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation (AlgebraicClosure ℚ) Γ₀) (h2 : v 2 < 1)
    {p : ℕ} (hp : Odd p) (g : v.valuationSubring.inertiaSubgroup ℚ)
    (P : torsion p (referenceCurve 0)) :
    torsionAction p (referenceCurve 0) g.val.val P = P := by
  apply Subtype.ext
  change Point.map (W' := (referenceCurve 0).toAffine) g.val.val.toAlgHom P.val = P.val
  have htors : p • P.val = 0 := by
    simpa only [natCast_zsmul] using (show (p : ℤ) • P.val = 0 from P.property)
  have h7 : v 7 ≤ 1 := by simpa only [Int.cast_ofNat] using intCast_valuation_le_one v 7
  apply inertia_fixes_odd_torsion v hp (referenceCurve 0) g h2 _ _ _ _ _ htors
  all_goals norm_num [referenceCurve, Affine.baseChange, WeierstrassCurve.baseChange,
    WeierstrassCurve.map, h7]

theorem inertia_fixes_torsion_of_congruent_to_reference_zero
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation (AlgebraicClosure ℚ) Γ₀) (h2 : v 2 < 1)
    {p : ℕ} (hp : Odd p) {E : WeierstrassCurve ℚ} (h : TorsionCongruent p E (referenceCurve 0))
    (g : v.valuationSubring.inertiaSubgroup ℚ) :
    ∀ P, torsionAction p E g.val.val P = P :=
  (fixes_torsion_iff h g.val.val).mpr (reference_zero_inertia_fixes_torsion v h2 hp g)

theorem catalan_solution_fit (p : ℕ) {a : ℤ} (ha : a = 3 ∨ a = -3) :
    ∃ d : ℤ, d ∣ 6 ∧ TorsionCongruent p (freyCurve a (-2) d) (referenceCurve 5) ∧
      a % 2 = 1 ∧ (-2 : ℤ) % 8 = 6 ∧ (d = 2 ∨ d = -2 ∨ d = 6 ∨ d = -6) := by
  rcases ha with rfl | rfl
  · refine ⟨-2, by decide, ?_, by decide⟩
    have h : freyCurve 3 (-2) (-2) = referenceCurve 5 := by
      ext <;> norm_num [freyCurve, referenceCurve]
    rw [h]
    exact torsionCongruent_self p _
  · refine ⟨2, by decide, ?_, by decide⟩
    have h : freyCurve (-3) (-2) 2 = referenceCurve 5 := by
      ext <;> norm_num [freyCurve, referenceCurve]
    rw [h]
    exact torsionCongruent_self p _

end

end Conjectures.Goldbach.FnsTwistsAtTwoAux

