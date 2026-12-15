import Conjectures.Goldbach.FnsTwistsAtTwo.AdditiveRootCases
import Conjectures.Goldbach.FnsTwistsAtTwo.FractionalRadical
import Conjectures.Goldbach.FnsTwistsAtTwo.InertiaValueGroup
import Conjectures.Goldbach.FnsTwistsAtTwo.FreyProjective

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve WeierstrassCurve.Affine
open AdditiveCertificates AdditiveRootCases FractionalRadical QuarticSeparation
open scoped Classical

private abbrev L := AlgebraicClosure ℚ

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

private theorem exists_inertia_moves_of_fractional_value (v : Valuation L Γ₀)
    (h₂ : v 2 < 1) {x : L} (hx : v x ^ 2 = v (2 : L)) :
    ∃ g : L ≃ₐ[ℚ] L, (∀ z, v z ≤ 1 → v (g z - z) < 1) ∧ g x ≠ x := by
  classical
  by_contra hn
  have hx₀ : x ≠ 0 := by
    intro he
    rw [he, map_zero, zero_pow (by decide : 2 ≠ 0)] at hx
    exact ((map_ne_zero v).mpr (by norm_num)) hx.symm
  have hfix (g : L ≃ₐ[ℚ] L) (hg : ∀ z, v z ≤ 1 → v (g z - z) < 1) : g x = x := by
    by_contra hmove
    exact hn ⟨g, hg, hmove⟩
  obtain ⟨j, hj⟩ := exists_zpow_of_inertia_fixed v h₂ hx₀ hfix
  exact not_integer_power_of_two v h₂ hx j hj

private theorem residue_trivial_of_algEquiv (v : Valuation L Γ₀) (g : L ≃ₐ[ℚ] L)
    (hg : ∀ z, v z ≤ 1 → v (g z - z) < 1) : ResidueTrivial v g.toRingEquiv := by
  intro z hz
  change v (z - g z) < 1
  rw [← neg_sub (g z) z, v.map_neg]
  exact hg z hz

private theorem exists_frey_inertia_square_moves_three_of_fractional
    (v : Valuation L Γ₀) (h₂ : v 2 < 1) {a b d : ℤ} {B : RadicalBasis L} {center r t : L}
    {level : ℕ} (C : LocalRoot v B a b center level) (hd : d ≠ 0)
    (hΔ : ((freyCurve a b d).baseChange L).Δ ≠ 0) (hfrac : v (r - t) ^ 2 = v (2 : L))
    (hfix_t : ∀ g : L ≃ₐ[ℚ] L, ResidueTrivial v g.toRingEquiv → g t = t)
    (hfix_r : ∀ g : L ≃ₐ[ℚ] L, (∀ i, g (C.resolvent.root i) = C.resolvent.root i) → g r = r) :
    ∃ g : L ≃ₐ[ℚ] L, (∀ z, v z ≤ 1 → v (g z - z) < 1) ∧
      ∃ P : GeometricPoint (freyCurve a b d), (3 : ℕ) • P = 0 ∧
        Point.map (W' := (freyCurve a b d).toAffine) (g * g).toAlgHom P ≠ P := by
  obtain ⟨g, hg, hmove⟩ := exists_inertia_moves_of_fractional_value v h₂ hfrac
  have hg' := residue_trivial_of_algEquiv v g hg
  have hη := C.eta_fixed g.toRingEquiv hg'
  have hz := C.fixes_zeta h₂ g.toRingEquiv hg'
  have ha : g.toRingEquiv (a : L) = (a : L) := map_intCast _ _
  have hb : g.toRingEquiv (b : L) = (b : L) := map_intCast _ _
  rcases C.resolvent.all_fixed_or_all_moved g.toRingEquiv ha hb hη hz C.injective with hall | hall
  · exfalso
    apply hmove
    rw [map_sub, hfix_r g hall, hfix_t g hg']
  · exact ⟨g, hg, frey_three_square_moves_of_roots_move hd C.resolvent g hall hΔ⟩

/-- In the additive residue cases, the fractional radical supplies an inertia
element whose square acts nontrivially on the Frey curve's `3`-torsion. -/
theorem exists_frey_inertia_square_moves_three (v : Valuation L Γ₀) (h₂ : v 2 < 1)
    {a b d : ℤ} {B : RadicalBasis L} {center : L} {level : ℕ}
    (C : LocalRoot v B a b center level) (hodd : Odd (a ^ 2 + b ^ 3))
    (hpar : (a % 2 = 0 ∧ b % 2 = 1) ∨ (a % 2 = 1 ∧ (b % 8 = 2 ∨ b % 8 = 6)))
    (hd : d ≠ 0) (hΔ : ((freyCurve a b d).baseChange L).Δ ≠ 0) :
    ∃ g : L ≃ₐ[ℚ] L, (∀ z, v z ≤ 1 → v (g z - z) < 1) ∧
      ∃ P : GeometricPoint (freyCurve a b d), (3 : ℕ) • P = 0 ∧
        Point.map (W' := (freyCurve a b d).toAffine) (g * g).toAlgHom P ≠ P := by
  have hn := C.eta_near_one_of_odd h₂ hodd
  rcases hpar with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hfrac := even_a_radical_value v h₂ C.resolvent ha hb C.eta_cube hn
    exact exists_frey_inertia_square_moves_three_of_fractional v h₂ C hd hΔ hfrac
      (fun g hg => C.fixes_zeta h₂ g.toRingEquiv hg)
      (fun g hfix => (C.resolvent.fixes_radicals_of_fixes_roots g.toRingEquiv hfix).2.1)
  · have hb₄ : b % 4 = 2 := by omega
    have hfrac := odd_a_even_b_radical_value v h₂ C.resolvent ha hb₄ C.eta_cube hn
    exact exists_frey_inertia_square_moves_three_of_fractional v h₂ C hd hΔ hfrac
      (fun g _ => map_one g)
      (fun g hfix => (C.resolvent.fixes_radicals_of_fixes_roots g.toRingEquiv hfix).1)

/-- The reference model with `(a,b) = (-3,-1)` has the same nontrivial square action. -/
theorem exists_frey_inertia_square_moves_three_special (v : Valuation L Γ₀) (h₂ : v 2 < 1)
    {d : ℤ} {B : RadicalBasis L} {center : L} {level : ℕ}
    (C : LocalRoot v B (-3) (-1) center level) (hd : d ≠ 0)
    (hΔ : ((freyCurve (-3) (-1) d).baseChange L).Δ ≠ 0) :
    ∃ g : L ≃ₐ[ℚ] L, (∀ z, v z ≤ 1 → v (g z - z) < 1) ∧
      ∃ P : GeometricPoint (freyCurve (-3) (-1) d), (3 : ℕ) • P = 0 ∧
        Point.map (W' := (freyCurve (-3) (-1) d).toAffine) (g * g).toAlgHom P ≠ P := by
  have hcube : v (((-3 : ℤ) : L) ^ 2 + ((-1 : ℤ) : L) ^ 3) < 1 := by
    rw [show (((-3 : ℤ) : L) ^ 2 + ((-1 : ℤ) : L) ^ 3) = (2 : L) ^ 3 by norm_num, map_pow]
    simpa only [one_pow] using (pow_lt_pow_left₀ h₂ zero_le (by decide : 3 ≠ 0))
  have hspecial {a b : L} (R : Resolvent a b) (ha : a = -3) (hb : b = -1)
      (he : R.eta = 2) : v (R.r₁ - 1) ^ 2 = v (2 : L) := by
    subst a
    subst b
    exact special_radical_value v h₂ R he
  have hfrac := hspecial C.resolvent (by norm_num) (by norm_num) (C.eta_two_of_nonunit_cube h₂ hcube)
  exact exists_frey_inertia_square_moves_three_of_fractional v h₂ C hd hΔ hfrac
    (fun g _ => map_one g)
    (fun g hfix => (C.resolvent.fixes_radicals_of_fixes_roots g.toRingEquiv hfix).2.1)

end Conjectures.Goldbach.FnsTwistsAtTwoAux
