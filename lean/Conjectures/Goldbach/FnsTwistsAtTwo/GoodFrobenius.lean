import Conjectures.Goldbach.FnsTwistsAtTwo.FrobeniusCoordinates
import Conjectures.Goldbach.FnsTwistsAtTwo.FrobeniusLift
import Conjectures.Goldbach.FnsTwistsAtTwo.TorsionChange
import Conjectures.Goldbach.FnsTwistsAtTwo.TorsionCount

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

noncomputable section

private abbrev L := AlgebraicClosure ℚ

/-- The rational model with equation y²+y=x³+Ax+B. -/
def goodCurve (A B : ℤ) : WeierstrassCurve ℚ :=
  ⟨0, 0, 1, A, B⟩

private theorem goodCurve_reference_zero : goodCurve 0 (-7) = referenceCurve 0 := by
  ext <;> norm_num [goodCurve, referenceCurve]

private theorem valuation_good_coefficients {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation L Γ₀) (A B : ℤ) :
    let W := (goodCurve A B).baseChange L
    v W.a₁ = 0 ∧ v W.a₂ = 0 ∧ v W.a₃ = 1 ∧ v W.a₄ ≤ 1 ∧ v W.a₆ ≤ 1 := by
  norm_num [goodCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    intCast_valuation_le_one v]

theorem good_coords_integral {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation L Γ₀) (h2 : v 2 < 1) {p : ℕ} (hp : Odd p) {A B : ℤ}
    {x y : L} (hxy : ((goodCurve A B).baseChange L).toAffine.Nonsingular x y)
    (hP : p • (Point.some x y hxy) = 0) :
    v x ≤ 1 ∧ v y ≤ 1 := by
  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₆⟩ := valuation_good_coefficients v A B
  have h1 := ha₁.trans_le zero_le_one
  have h2' := ha₂.trans_le zero_le_one
  have hx := valuation_x_le_one_of_odd_torsion v hp h2 h1 h2' ha₃.le ha₄ ha₆ hxy hP
  exact ⟨hx, integral_y_of_integral_x v hxy.1 hx h1 h2' ha₃.le ha₄ ha₆⟩

theorem valuation_int_sq_sub_self_lt_one
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)
    (h2 : v 2 < 1) (B : ℤ) : v ((B : L) ^ 2 - (B : L)) < 1 := by
  have hmod : ∀ x : ZMod 2, x ^ 2 - x = 0 := by decide
  have hd : (2 : ℤ) ∣ B ^ 2 - B := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    simpa only [Int.cast_sub, Int.cast_pow] using hmod (B : ZMod 2)
  have hh := (intCast_valuation_lt_one_iff v h2 (B ^ 2 - B)).mpr hd
  simpa only [Int.cast_sub, Int.cast_pow] using hh

/-- On a nonzero odd torsion point, arithmetic Frobenius squared equals negative doubling
exactly when the coefficient of x is even. -/
private theorem good_frobenius_square_iff
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)
    (h2 : v 2 < 1) {p : ℕ} (hp : Odd p) {A B : ℤ}
    (g : L ≃ₐ[ℚ] L) {x y : L}
    (hxy : ((goodCurve A B).baseChange L).toAffine.Nonsingular x y)
    (hP : p • (Point.some x y hxy) = 0)
    (hgx : v (g (g x) - x ^ 4) < 1) (hgy : v (g (g y) - y ^ 4) < 1) :
    let P : GeometricPoint (goodCurve A B) := .some x y hxy
    let G := Point.map (W' := (goodCurve A B).toAffine) g.toAlgHom
    G (G P) = -((2 : ℕ) • P) ↔ (2 : ℤ) ∣ A := by
  let W := ((goodCurve A B).baseChange L).toAffine
  let P : W.Point := .some x y hxy
  let G := Point.map (W' := (goodCurve A B).toAffine) g.toAlgHom
  change G (G P) = -((2 : ℕ) • P) ↔ (2 : ℤ) ∣ A
  obtain ⟨hx, hy⟩ := good_coords_integral v h2 hp hxy hP
  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₆⟩ := valuation_good_coefficients v A B
  have heq : y ^ 2 + y = x ^ 3 + (A : L) * x + (B : L) := by
    simpa [W, goodCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map] using
      (W.equation_iff x y).mp hxy.1
  have hden := double_denominator_valuation v h2 hy
  have hne : y ≠ W.negY x y := by
    intro h
    have h' : y = -y - 1 := by
      simpa [W, negY, goodCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map] using h
    have h0 : 2 * y + 1 = 0 := by linear_combination h'
    rw [h0, map_zero] at hden
    exact zero_ne_one hden
  let m := (3 * x ^ 2 + (A : L)) / (2 * y + 1)
  let X := m ^ 2 - x - x
  let Y := m * (X - x) + y
  have hs : W.slope x x y y = m := by
    rw [slope_of_Y_ne rfl hne]
    simp [W, m, negY, goodCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    congr 1
    ring
  have hX : W.addX x x (W.slope x x y y) = X := by
    rw [hs, addX]
    simp [W, X, goodCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hY : W.negAddY x x y (W.slope x x y y) = Y := by
    unfold negAddY
    rw [hX, hs]
  have hXY : W.Nonsingular X Y := by
    have ht := W.nonsingular_negAdd hxy hxy (fun h => hne h.2)
    rwa [hX, hY] at ht
  have hD : -((2 : ℕ) • P) = .some X Y hXY := by
    change -((2 : ℕ) • (Point.some x y hxy)) = _
    rw [two_nsmul, Point.add_self_of_Y_ne' hne, neg_neg, Point.some.injEq]
    exact ⟨hX, hY⟩
  obtain ⟨hGxy, hG⟩ : ∃ hGxy : W.Nonsingular (g (g x)) (g (g y)),
      G (G P) = .some (g (g x)) (g (g y)) hGxy := by
    dsimp only [G, P]
    rw [Point.map_some, Point.map_some]
    exact ⟨_, rfl⟩
  have hKillD : p • (Point.some X Y hXY) = 0 := by
    have ht : p • ((2 : ℕ) • P) = 0 := by
      rw [← mul_nsmul, mul_comm, mul_nsmul, hP, nsmul_zero]
    rw [← hD]
    calc
      p • -((2 : ℕ) • P) = p • -((2 : ℕ) • P) + p • ((2 : ℕ) • P) := by rw [ht, add_zero]
      _ = 0 := by rw [← nsmul_add, neg_add_cancel, nsmul_zero]
  have hKillG : p • (Point.some (g (g x)) (g (g y)) hGxy) = 0 := by
    rw [← hG, ← map_nsmul, ← map_nsmul, hP, map_zero, map_zero]
  obtain ⟨hXcongr, hYcongr⟩ := frobenius_double_coordinates v h2 hx hy
    (intCast_valuation_le_one v A) (intCast_valuation_le_one v B)
    (valuation_int_sq_sub_self_lt_one v h2 B) heq
  change v (X - (x ^ 4 + (A : L) ^ 2)) < 1 at hXcongr
  change v (A : L) < 1 → v (Y - y ^ 4) < 1 at hYcongr
  rw [hG, hD]
  constructor
  · intro h
    have hh := (Point.some.inj h).1
    have hsum := v.map_sub_lt hgx hXcongr
    rw [hh, show X - x ^ 4 - (X - (x ^ 4 + (A : L) ^ 2)) = (A : L) ^ 2 by ring, map_pow] at hsum
    apply (intCast_valuation_lt_one_iff v h2 A).mp
    exact (sq_lt_sq₀ zero_le zero_le).mp (by simpa only [one_pow] using hsum)
  · intro h
    have hA := (intCast_valuation_lt_one_iff v h2 A).mpr h
    have hA₂ : v ((A : L) ^ 2) < 1 := by
      rw [map_pow]
      simpa only [one_pow] using pow_lt_pow_left₀ hA zero_le (by decide : 2 ≠ 0)
    have hxclose : v (g (g x) - X) < 1 := by
      have hsum := v.map_add_lt hXcongr hA₂
      rw [show X - (x ^ 4 + (A : L) ^ 2) + (A : L) ^ 2 = X - x ^ 4 by ring] at hsum
      have hsub := v.map_sub_lt hgx hsum
      rwa [show g (g x) - x ^ 4 - (X - x ^ 4) = g (g x) - X by ring] at hsub
    have hyclose : v (g (g y) - Y) < 1 := by
      have hsub := v.map_sub_lt hgy (hYcongr hA)
      rwa [show g (g y) - y ^ 4 - (Y - y ^ 4) = g (g y) - Y by ring] at hsub
    exact odd_torsion_eq_of_close v hp h2 (ha₁.trans_lt zero_lt_one) (ha₂.trans_le zero_le_one)
      ha₃ ha₄ ha₆ hGxy hXY hKillG hKillD hxclose hyclose

theorem reference_zero_has_nonzero_torsion {p : ℕ} (hp : p.Prime) :
    ∃ Q : torsion p (goodCurve 0 (-7)), Q ≠ 0 := by
  let W := (goodCurve 0 (-7)).baseChange L
  let C : VariableChange L := ⟨1, 0, 0, -1 / 2⟩
  let V := C • W
  have : W.IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero]
    norm_num [W, goodCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map, Δ, b₂, b₄, b₆, b₈]
  have h₁ : V.toAffine.a₁ = 0 := by
    norm_num [V, C, W, variableChange_a₁, goodCurve, WeierstrassCurve.baseChange,
      WeierstrassCurve.map]
  have h₃ : V.toAffine.a₃ = 0 := by
    norm_num [V, C, W, variableChange_a₃, goodCurve, WeierstrassCurve.baseChange,
      WeierstrassCurve.map]
  obtain ⟨P, hP, ht⟩ := exists_nonzero_prime_torsion h₁ h₃ hp
  let e := changePointEquiv C W
  have hKill : p • e.symm P = 0 := by rw [← map_nsmul, ht, map_zero]
  refine ⟨⟨e.symm P, ?_⟩, ?_⟩
  · change (p : ℤ) • e.symm P = 0
    simpa only [natCast_zsmul] using hKill
  intro hh
  have h0 : e.symm P = 0 := congrArg Subtype.val hh
  exact hP (e.symm.injective (h0.trans e.symm.map_zero.symm))

/-- The exceptional good-reduction row, whose x-coefficient is odd, cannot be congruent
to the reference curve 27a1. -/
theorem even_good_x_coeff_of_congruent_to_reference_zero
    {p : ℕ} (hp : p.Prime) (hp₁₁ : 11 ≤ p) {A B : ℤ}
    (h : TorsionCongruent p (goodCurve A B) (referenceCurve 0)) : (2 : ℤ) ∣ A := by
  rw [← goodCurve_reference_zero] at h
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨u, hu, hgu⟩ := h
  obtain ⟨Q, hQ₀⟩ := reference_zero_has_nonzero_torsion hp
  obtain ⟨P, hPQ⟩ := hu.surjective Q
  have hP₀ : P ≠ 0 := by
    intro h0
    exact hQ₀ (hPQ.symm.trans (h0 ▸ u.map_zero))
  obtain ⟨R, h2⟩ := exists_place_at_two
  let v := R.valuation
  rcases P with ⟨(_ | ⟨x, y, hxy⟩), hPt⟩
  · exact (hP₀ (Subtype.ext rfl)).elim
  rcases Q with ⟨(_ | ⟨x', y', hxy'⟩), hQt⟩
  · exact (hQ₀ (Subtype.ext rfl)).elim
  have hPt' : p • (Point.some x y hxy) = 0 := by
    simpa only [natCast_zsmul] using (show (p : ℤ) • (Point.some x y hxy) = 0 from hPt)
  have hQt' : p • (Point.some x' y' hxy') = 0 := by
    simpa only [natCast_zsmul] using (show (p : ℤ) • (Point.some x' y' hxy') = 0 from hQt)
  obtain ⟨hx, hy⟩ := good_coords_integral v h2 hpodd hxy hPt'
  obtain ⟨hx', hy'⟩ := good_coords_integral v h2 hpodd hxy' hQt'
  obtain ⟨g, hg⟩ := exists_frobenius_on_finset_at_two v h2 {x, y, x', y'}
  have hF := (good_frobenius_square_iff v h2 hpodd g hxy' hQt'
    (hg x' (by simp) hx').2 (hg y' (by simp) hy').2).mpr (by decide : (2 : ℤ) ∣ 0)
  have hF' : torsionAction p (goodCurve 0 (-7)) g
        (torsionAction p (goodCurve 0 (-7)) g ⟨.some x' y' hxy', hQt⟩) =
      -((2 : ℕ) • (⟨.some x' y' hxy', hQt⟩ : torsion p (goodCurve 0 (-7)))) :=
    Subtype.ext hF
  let P : torsion p (goodCurve A B) := ⟨.some x y hxy, hPt⟩
  have hE : torsionAction p (goodCurve A B) g (torsionAction p (goodCurve A B) g P) =
      -((2 : ℕ) • P) := by
    apply hu.injective
    rw [hgu, hgu, map_neg, map_nsmul, show u P = _ from hPQ]
    exact hF'
  exact (good_frobenius_square_iff v h2 hpodd g hxy hPt'
    (hg x (by simp) hx).2 (hg y (by simp) hy).2).mp (congrArg Subtype.val hE)


/-- A Frey twist with a good model and a congruence to 27a1 has b divisible by eight. -/
theorem frey_good_row_of_congruent_to_reference_zero {p : ℕ}
    (hp : p.Prime) (hp₁₁ : 11 ≤ p) {a b d : ℤ} (hd : d ∣ 6) (hb : (4 : ℤ) ∣ b)
    (hsign : (a % 4 = 1 ∧ (d = -2 ∨ d = 6)) ∨ (a % 4 = 3 ∧ (d = 2 ∨ d = -6)))
    (hfit : TorsionCongruent p (freyCurve a b d) (referenceCurve 0)) :
    (a % 4 = 1 ∧ b % 8 = 0 ∧ (d = -2 ∨ d = 6)) ∨
      (a % 4 = 3 ∧ b % 8 = 0 ∧ (d = 2 ∨ d = -6)) := by
  obtain ⟨δ, k, m, -, hW, -, hcard⟩ := frey_good_model_at_two hd hb hsign
  have hW' : scaleTwo 0 0 4 • freyCurve a b d = goodCurve (3 * k) (-m) := by
    rw [hW]
    ext <;> simp [goodCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hcongr := rational_change_torsion_congruent p (scaleTwo 0 0 4) (freyCurve a b d)
  rw [hW'] at hcongr
  have h3k := even_good_x_coeff_of_congruent_to_reference_zero hp hp₁₁
    (hcongr.symm.trans hfit)
  have hk : k % 2 = 0 := by omega
  have hb₈ : b % 8 = 0 := by
    rw [goodSpecialFiber_card, ite_eq_left hk] at hcard
    by_contra! hn
    rw [ite_eq_right hn] at hcard
    split at hcard <;> omega
  rcases hsign with ⟨ha, hδ⟩ | ⟨ha, hδ⟩
  · exact Or.inl ⟨ha, hb₈, hδ⟩
  · exact Or.inr ⟨ha, hb₈, hδ⟩

end


end Conjectures.Goldbach.FnsTwistsAtTwoAux

