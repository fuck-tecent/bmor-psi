import Conjectures.Goldbach.FnsTwistsAtTwo.TorsionChange

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve.Affine
open scoped Classical

variable {k K Γ₀ : Type*} [Field k] [Field K] [Algebra k K]
  [LinearOrderedCommGroupWithZero Γ₀]

theorem residue_trivial_at_product (v : Valuation K Γ₀) (g h : K ≃ₐ[k] K)
    (hg : ∀ z, v z ≤ 1 → v (g z - z) < 1) (hh : ∀ z, v z ≤ 1 → v (h z - z) < 1)
    (z : K) (hz : v z ≤ 1) : v ((g * h) z - z) < 1 := by
  have hhz := hh z hz
  have hint : v (h z) ≤ 1 := by simpa only [sub_add_cancel] using v.map_add_le hhz.le hz
  rw [AlgEquiv.mul_apply, show g (h z) - z = (g (h z) - h z) + (h z - z) by ring]
  exact v.map_add_lt (hg (h z) hint) hhz

/-- A residue-trivial automorphism preserves the valuation bound of a difference
when both the centre and the scale are fixed. -/
theorem valuation_sub_le_of_residue_trivial (v : Valuation K Γ₀) (g : K ≃ₐ[k] K)
    (hg : ∀ z, v z ≤ 1 → v (g z - z) < 1) {x a t : K} (ha : g a = a) (ht : g t = t)
    (ht₀ : t ≠ 0) (hx : v (x - a) ≤ v t) : v (g x - a) ≤ v t := by
  have hint : v ((x - a) / t) ≤ 1 := by
    rw [v.map_div, div_le_iff₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr ht₀)), one_mul]
    exact hx
  have himage : v (g ((x - a) / t)) ≤ 1 := by
    simpa only [sub_add_cancel] using v.map_add_le (hg _ hint).le hint
  rwa [map_div₀, map_sub, ha, ht, v.map_div,
    div_le_iff₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr ht₀)), one_mul] at himage

theorem point_map_mul (E : WeierstrassCurve k) (g h : K ≃ₐ[k] K)
    (P : (E.toAffine.baseChange K).Point) :
    Point.map (W' := E.toAffine) (g * h).toAlgHom P =
      Point.map (W' := E.toAffine) g.toAlgHom (Point.map (W' := E.toAffine) h.toAlgHom P) := by
  cases P with
  | zero => rfl
  | some x y hn => rfl

theorem torsionAction_mul (p : ℕ) (E : WeierstrassCurve ℚ)
    (g h : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (P : torsion p E) :
    torsionAction p E (g * h) P = torsionAction p E g (torsionAction p E h P) :=
  Subtype.ext (point_map_mul E g h P.val)

theorem nsmul_zero_of_mem_torsion {p : ℕ} {E : WeierstrassCurve ℚ} (P : torsion p E) :
    p • P.val = 0 := by
  simpa only [natCast_zsmul] using (show (p : ℤ) • P.val = 0 from P.property)

def ofTorsionPoint {p : ℕ} {E : WeierstrassCurve ℚ} (P : GeometricPoint E) (hP : p • P = 0) :
    torsion p E := ⟨P, by
      change (p : ℤ) • P = 0
      simpa only [natCast_zsmul] using hP⟩

section Three

variable {G : Type*} [AddCommGroup G]

private theorem three_torsion_eq_zero_of_self_eq_neg {P : G} (h : P = -P)
    (h3 : (3 : ℕ) • P = 0) : P = 0 := by
  have h2 : P + P = 0 := add_eq_zero_iff_eq_neg.mpr h
  rw [show (3 : ℕ) = 2 + 1 by decide, add_nsmul, two_nsmul, one_nsmul, h2, zero_add] at h3
  exact h3

/-- If the action on each three-torsion point is a sign, the sign is independent
of the choice of a nonzero point. -/
theorem fixes_three_of_signs (f : G →+ G)
    (hsgn : ∀ P, (3 : ℕ) • P = 0 → f P = P ∨ f P = -P)
    {Q : G} (hQ : Q ≠ 0) (htQ : (3 : ℕ) • Q = 0) (hfQ : f Q = Q)
    {P : G} (htP : (3 : ℕ) • P = 0) : f P = P := by
  rcases hsgn P htP with he | he
  · exact he
  have htS : (3 : ℕ) • (P + Q) = 0 := by rw [nsmul_add, htP, htQ, add_zero]
  rcases hsgn (P + Q) htS with hs | hs
  · rw [f.map_add, he, hfQ] at hs
    have hp := add_right_cancel hs
    have hp₀ := three_torsion_eq_zero_of_self_eq_neg hp.symm htP
    rw [hp₀, f.map_zero]
  · rw [f.map_add, he, hfQ, neg_add] at hs
    exact (hQ (three_torsion_eq_zero_of_self_eq_neg (add_left_cancel hs) htQ)).elim

/-- A permutation of three-torsion having no fixed projective point cannot become
trivial after squaring. -/
theorem square_moves_three_of_projective (f : G →+ G)
    (hmove : ∀ Q : G, Q ≠ 0 → (3 : ℕ) • Q = 0 → f Q ≠ Q ∧ f Q ≠ -Q)
    {P : G} (hP : P ≠ 0) (htP : (3 : ℕ) • P = 0) : f (f P) ≠ P := by
  intro he
  let Q := P + f P
  have hQ : Q ≠ 0 := fun e => (hmove P hP htP).2 (add_eq_zero_iff_eq_neg'.mp e)
  have htQ : (3 : ℕ) • Q = 0 := by
    dsimp only [Q]
    rw [nsmul_add, ← map_nsmul, htP, f.map_zero, add_zero]
  have hfQ : f Q = Q := by rw [show Q = P + f P from rfl, f.map_add, he, add_comm]
  exact (hmove Q hQ htQ).1 hfQ

end Three

end Conjectures.Goldbach.FnsTwistsAtTwoAux
