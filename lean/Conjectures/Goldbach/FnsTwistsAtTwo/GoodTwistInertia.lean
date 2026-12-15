import Conjectures.Goldbach.FnsTwistsAtTwo.GoodFrobenius
import Conjectures.Goldbach.FnsTwistsAtTwo.TwistPoint

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

private abbrev L := AlgebraicClosure ℚ

/-- A residue-trivial Galois element fixes the odd torsion of a good model at two. -/
theorem good_torsion_fixed_of_residue_trivial
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀) (h2 : v (2 : L) < 1)
    {p : ℕ} (hp : Odd p) (g : L ≃ₐ[ℚ] L) (hres : ∀ z : L, v z ≤ 1 → v (g z - z) < 1)
    {A B : ℤ} (P : torsion p (goodCurve A B)) : torsionAction p (goodCurve A B) g P = P := by
  let W := ((goodCurve A B).baseChange L).toAffine
  let F := Point.map (W' := (goodCurve A B).toAffine) g.toAlgHom
  apply Subtype.ext
  change F P.val = P.val
  cases hP : P.val with
  | zero => exact map_zero F
  | some x y h =>
    have hPt : p • Point.some x y h = 0 := by
      rw [← hP]
      simpa only [natCast_zsmul] using (show (p : ℤ) • P.val = 0 from P.property)
    obtain ⟨hx, hy⟩ := good_coords_integral v h2 hp h hPt
    obtain ⟨hG, hF⟩ : ∃ hG : W.Nonsingular (g x) (g y),
        F (Point.some x y h) = Point.some (g x) (g y) hG := by
      dsimp only [F]
      rw [Point.map_some]
      exact ⟨_, rfl⟩
    have hKillG : p • Point.some (g x) (g y) hG = 0 := by
      rw [← hF, ← map_nsmul, hPt, map_zero]
    obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₆⟩ :
        v W.a₁ < 1 ∧ v W.a₂ ≤ 1 ∧ v W.a₃ = 1 ∧ v W.a₄ ≤ 1 ∧ v W.a₆ ≤ 1 := by
      norm_num [W, goodCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map, intCast_valuation_le_one v]
    rw [hF]
    exact odd_torsion_eq_of_close v hp h2 ha₁ ha₂ ha₃ ha₄ ha₆ hG h hKillG hPt
      (hres x hx) (hres y hy)

/-- A residue-trivial Galois element flipping the square root of the twist acts by negation
on the twisted torsion, which rules out congruence to the good reference curve. -/
theorem not_torsionCongruent_good_twist_of_flip
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀) (h2 : v (2 : L) < 1)
    {p : ℕ} (hp : p.Prime) (hp₁₁ : 11 ≤ p) {a b d d₀ A B : ℤ}
    (C : VariableChange ℚ) (hC : C • freyCurve a b d₀ = goodCurve A B) (hd : d ≠ 0)
    {w : L} (hw : w ^ 2 * (d₀ : L) = (d : L))
    (g : L ≃ₐ[ℚ] L) (hg : g w = -w) (hres : ∀ z : L, v z ≤ 1 → v (g z - z) < 1) :
    ¬ TorsionCongruent p (freyCurve a b d) (referenceCurve 0) := by
  have hpodd := hp.odd_of_ne_two (by omega : p ≠ 2)
  have hd' : (d : L) ≠ 0 := by exact_mod_cast hd
  have hw₀ : w ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero, zero_mul] at hw
    exact hd' hw.symm
  let u : Lˣ := Units.mk0 w hw₀
  have hu : (u : L) ^ 2 * (d₀ : L) = (d : L) := hw
  obtain ⟨f, hf, hfeq⟩ : TorsionCongruent p (freyCurve a b d₀) (goodCurve A B) := by
    rw [← hC]
    exact rational_change_torsion_congruent p C (freyCurve a b d₀)
  have hFix₀ (Q : torsion p (freyCurve a b d₀)) : torsionAction p (freyCurve a b d₀) g Q = Q := by
    apply hf.injective
    rw [hfeq, good_torsion_fixed_of_residue_trivial v h2 hpodd g hres (f Q)]
  let e := freyTwistTorsionEquiv p a b u hu
  have hNeg (P : torsion p (freyCurve a b d)) : torsionAction p (freyCurve a b d) g P = -P := by
    apply e.injective
    change freyTwistTorsionEquiv p a b u hu (torsionAction p (freyCurve a b d) g P) =
      freyTwistTorsionEquiv p a b u hu (-P)
    rw [freyTwistTorsionEquiv_intertwines_neg p a b u hu g hg P, hFix₀, map_neg]
  have hRef : goodCurve 0 (-7) = referenceCurve 0 := by ext <;> norm_num [goodCurve, referenceCurve]
  have hFixRef (Q : torsion p (referenceCurve 0)) : torsionAction p (referenceCurve 0) g Q = Q := by
    revert Q
    rw [← hRef]
    exact good_torsion_fixed_of_residue_trivial v h2 hpodd g hres
  obtain ⟨Q, hQ⟩ : ∃ Q : torsion p (referenceCurve 0), Q ≠ 0 := by
    rw [← hRef]
    exact reference_zero_has_nonzero_torsion hp
  rintro ⟨j, hj, hjeq⟩
  obtain ⟨P, hPQ⟩ := hj.surjective Q
  have hQN : -Q = Q := by
    rw [← hPQ, ← map_neg, ← hNeg, hjeq, hFixRef]
  have h2Q : (2 : ℕ) • Q = 0 := by
    calc
      (2 : ℕ) • Q = Q + Q := two_nsmul Q
      _ = -Q + Q := congrArg (fun R => R + Q) hQN.symm
      _ = 0 := neg_add_cancel Q
  have hpQ : p • Q = 0 := by
    apply Subtype.ext
    change p • Q.val = 0
    simpa only [natCast_zsmul] using (show (p : ℤ) • Q.val = 0 from Q.property)
  obtain ⟨k, hk⟩ := hpodd
  have hQeq : p • Q = Q := by
    calc
      p • Q = (2 * k + 1) • Q := congrArg (fun n : ℕ => n • Q) hk
      _ = Q := by rw [add_nsmul, mul_nsmul, h2Q, nsmul_zero, one_nsmul, zero_add]
  exact hQ (hQeq.symm.trans hpQ)

end Conjectures.Goldbach.FnsTwistsAtTwoAux
