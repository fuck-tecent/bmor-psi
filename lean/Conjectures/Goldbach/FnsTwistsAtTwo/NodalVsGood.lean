import Conjectures.Goldbach.FnsTwistsAtTwo.GoodFourthFrobenius
import Conjectures.Goldbach.FnsTwistsAtTwo.NodalFrobenius
import Conjectures.Goldbach.FnsTwistsAtTwo.NodalTorsion

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

private abbrev L := AlgebraicClosure ℚ

/-- Fourth powers of Galois elements already distinguish a nodal model at two
from the good models under consideration on prime torsion of order at least eleven. -/
theorem not_nodal_good_of_fourth_power_equivariant
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀) (h2 : v (2 : L) < 1)
    {p : ℕ} (hp : p.Prime) (hp₁₁ : 11 ≤ p) {E : WeierstrassCurve ℚ} {A B : ℤ}
    (ha₁ : E.a₁ = 1) (ha₃ : E.a₃ = 0) (hΔ : (E.baseChange L).Δ ≠ 0)
    (ha₂ : v (E.baseChange L).a₂ ≤ 1)
    (ha₂sq : v ((E.baseChange L).a₂ ^ 2 - (E.baseChange L).a₂) < 1)
    (ha₄ : v (E.baseChange L).a₄ < 1) (ha₆ : v (E.baseChange L).a₆ < 1)
    (u : torsion p E →+ torsion p (goodCurve A B)) (hu : Function.Injective u)
    (heq : ∀ (g : L ≃ₐ[ℚ] L) P,
      u (torsionAction p E (g ^ 4) P) = torsionAction p (goodCurve A B) (g ^ 4) (u P)) : False := by
  have hpodd := hp.odd_of_ne_two (by omega : p ≠ 2)
  let W := E.baseChange L
  have hW : W = ⟨1, W.a₂, 0, W.a₄, W.a₆⟩ := by
    ext <;> simp [W, WeierstrassCurve.baseChange, WeierstrassCurve.map, ha₁, ha₃]
  have hLift : ∃ (x y : L) (h : W.toAffine.Nonsingular x y),
      p • Point.some x y h = 0 ∧ v x = 1 ∧ v y ≤ 1 := by
    rw [hW]
    exact exists_nodal_prime_torsion v h2 hp hpodd (hW ▸ hΔ) ha₂ ha₄ ha₆
  obtain ⟨x, y, h, hPt, hx, hy⟩ := hLift
  let P : torsion p E := ⟨Point.some x y h, by
    change (p : ℤ) • Point.some x y h = 0
    simpa only [natCast_zsmul] using hPt⟩
  have hP₀ : P ≠ 0 := fun hp₀ => Point.some_ne_zero h (congrArg Subtype.val hp₀)
  let Q := u P
  have hQ₀ : Q ≠ 0 := fun hq₀ => hP₀ (hu (hq₀.trans u.map_zero.symm))
  obtain ⟨x', y', h', hQval⟩ : ∃ (x' y' : L)
      (h' : ((goodCurve A B).baseChange L).toAffine.Nonsingular x' y'),
        Q.val = Point.some x' y' h' := by
    cases hQ : Q.val with
    | zero => exact (hQ₀ (Subtype.ext hQ)).elim
    | some x' y' h' => exact ⟨x', y', h', rfl⟩
  have hQt : p • Point.some x' y' h' = 0 := by
    rw [← hQval]
    simpa only [natCast_zsmul] using (show (p : ℤ) • Q.val = 0 from Q.property)
  obtain ⟨hx', hy'⟩ := good_coords_integral v h2 hpodd h' hQt
  obtain ⟨g, hg⟩ := exists_frobenius_powers_on_finset_at_two v h2 {x, y, x', y'}
  have hN : torsionAction p E (g ^ 4) P = (16 : ℕ) • P :=
    Subtype.ext (nodal_frobenius_fourth_eq v h2 hpodd ha₁ ha₃ ha₂ ha₂sq ha₄ ha₆
      g h hPt hx hy (hg x (by simp) hx.le 4) (hg y (by simp) hy 4))
  have hG := good_frobenius_fourth_eq v h2 hpodd g h' hQt
    (hg x' (by simp) hx' 4) (hg y' (by simp) hy' 4)
  have hact : (16 : ℕ) • Q = torsionAction p (goodCurve A B) (g ^ 4) Q := by
    calc
      (16 : ℕ) • Q = u ((16 : ℕ) • P) := (map_nsmul u 16 P).symm
      _ = u (torsionAction p E (g ^ 4) P) := congrArg u hN.symm
      _ = _ := heq g P
  let R : GeometricPoint (goodCurve A B) := Point.some x' y' h'
  have hCompare : (16 : ℕ) • R = if (2 : ℤ) ∣ A then (4 : ℕ) • R else -((4 : ℕ) • R) := by
    have hc := congrArg Subtype.val hact
    change (16 : ℕ) • Q.val = Point.map (W' := (goodCurve A B).toAffine) (g ^ 4).toAlgHom Q.val at hc
    rw [hQval] at hc
    exact hc.trans hG
  have horder : addOrderOf R = p :=
    ((Nat.dvd_prime hp).mp (addOrderOf_dvd_of_nsmul_eq_zero hQt)).resolve_left
      (fun hr => Point.some_ne_zero h' (AddMonoid.addOrderOf_eq_one_iff.mp hr))
  have hsmall {n : ℕ} (hn : 0 < n) (hnp : n < p) : ¬ p ∣ n :=
    fun hd => hnp.not_ge (Nat.le_of_dvd hn hd)
  by_cases hEven : (2 : ℤ) ∣ A
  · rw [ite_eq_left hEven] at hCompare
    have h12 : (12 : ℕ) • R = 0 := by
      have he : (12 : ℕ) • R + (4 : ℕ) • R = 0 + (4 : ℕ) • R := by
        simpa only [← add_nsmul, zero_add] using hCompare
      exact add_right_cancel he
    have hdiv := addOrderOf_dvd_of_nsmul_eq_zero h12
    rw [horder, show (12 : ℕ) = 4 * 3 by decide] at hdiv
    rcases hp.dvd_mul.mp hdiv with h4 | h3
    · exact hsmall (by decide : 0 < 4) (by omega) h4
    · exact hsmall (by decide : 0 < 3) (by omega) h3
  · rw [ite_eq_right hEven] at hCompare
    have h20 : (20 : ℕ) • R = 0 := by
      rw [show (20 : ℕ) = 16 + 4 by decide, add_nsmul, hCompare, neg_add_cancel]
    have hdiv := addOrderOf_dvd_of_nsmul_eq_zero h20
    rw [horder, show (20 : ℕ) = 4 * 5 by decide] at hdiv
    rcases hp.dvd_mul.mp hdiv with h4 | h5
    · exact hsmall (by decide : 0 < 4) (by omega) h4
    · exact hsmall (by decide : 0 < 5) (by omega) h5

/-- A rational nodal model at two and a good model `goodCurve A B` cannot have
isomorphic Galois representations on prime torsion of order at least eleven. -/
theorem not_torsionCongruent_nodal_good
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀) (h2 : v (2 : L) < 1)
    {p : ℕ} (hp : p.Prime) (hp₁₁ : 11 ≤ p) {E : WeierstrassCurve ℚ} {A B : ℤ}
    (ha₁ : E.a₁ = 1) (ha₃ : E.a₃ = 0) (hΔ : (E.baseChange L).Δ ≠ 0)
    (ha₂ : v (E.baseChange L).a₂ ≤ 1)
    (ha₂sq : v ((E.baseChange L).a₂ ^ 2 - (E.baseChange L).a₂) < 1)
    (ha₄ : v (E.baseChange L).a₄ < 1) (ha₆ : v (E.baseChange L).a₆ < 1) :
    ¬ TorsionCongruent p E (goodCurve A B) := by
  rintro ⟨u, hu, heq⟩
  exact not_nodal_good_of_fourth_power_equivariant v h2 hp hp₁₁ ha₁ ha₃ hΔ ha₂ ha₂sq ha₄ ha₆
    u hu.injective (fun g P => heq (g ^ 4) P)

end Conjectures.Goldbach.FnsTwistsAtTwoAux
