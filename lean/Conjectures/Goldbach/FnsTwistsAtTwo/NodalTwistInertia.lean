import Conjectures.Goldbach.FnsTwistsAtTwo.FreyNodalModel
import Conjectures.Goldbach.FnsTwistsAtTwo.NodalCoordinates
import Conjectures.Goldbach.FnsTwistsAtTwo.NodalTorsion
import Conjectures.Goldbach.FnsTwistsAtTwo.QuadraticTwistsAtTwo
import Conjectures.Goldbach.FnsTwistsAtTwo.TwistPoint

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

private abbrev L := AlgebraicClosure ℚ

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- If a residue-trivial automorphism changes the sign of the twist parameter, that twist
cannot be congruent on odd prime torsion to reference curve one. -/
theorem not_frey_twist_torsionCongruent_reference_one_of_inertia
    (v : Valuation L Γ₀) (h2 : v (2 : L) < 1) {p : ℕ} (hp : p.Prime) (hpodd : Odd p)
    {a b d d₀ : ℤ}
    (hchange : freyNodalChange a b d₀ • freyCurve a b d₀ = freyNodalCurve a b d₀)
    (ha₂ : v ((freyNodalCurve a b d₀).baseChange L).a₂ ≤ 1)
    (ha₄₆ : v ((freyNodalCurve a b d₀).baseChange L).a₄ ^ 2 <
      v ((freyNodalCurve a b d₀).baseChange L).a₆)
    (ha₆ : v ((freyNodalCurve a b d₀).baseChange L).a₆ < 1)
    (u : Lˣ) (hu : (u : L) ^ 2 * (d₀ : L) = (d : L))
    (g : L ≃ₐ[ℚ] L) (hg : ∀ z : L, v z ≤ 1 → v (g z - z) < 1)
    (hflip : g (u : L) = -(u : L)) :
    ¬ TorsionCongruent p (freyCurve a b d) (referenceCurve 1) := by
  intro hc
  let R := referenceNodalCurve
  let V := R.baseChange L
  have hVR : TorsionCongruent p (referenceCurve 1) R := by
    simpa only [R, referenceNodalCurve_change] using
      rational_change_torsion_congruent p (scaleTwo (-1) 1 0) (referenceCurve 1)
  obtain ⟨f, hf, hfG⟩ := hc.trans hVR
  obtain ⟨hΔ, hR₂, _, hR₄, hR₆, _⟩ := referenceNodalCurve_bounds v h2
  have hV : V = ⟨1, V.a₂, 0, V.a₄, V.a₆⟩ := by
    ext <;> simp [V, R, referenceNodalCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hLift : ∃ (x y : L) (h : V.toAffine.Nonsingular x y),
      p • Point.some x y h = 0 ∧ v x = 1 ∧ v y ≤ 1 := by
    rw [hV]
    exact exists_nodal_prime_torsion v h2 hp hpodd (hV ▸ hΔ) hR₂ hR₄ hR₆
  obtain ⟨x, y, hxy, hQt, hx, hy⟩ := hLift
  let Q : torsion p R := ⟨Point.some x y hxy, by
    change (p : ℤ) • Point.some x y hxy = 0
    simpa only [natCast_zsmul] using hQt⟩
  have hQ₀ : Q ≠ 0 := fun he => Point.some_ne_zero hxy (congrArg Subtype.val he)
  have hQfixed : torsionAction p R g Q = Q :=
    Subtype.ext (residue_trivial_fixes_nodal_odd_torsion v h2 hpodd
      (by rfl) (by rfl) hR₂ hR₄.le hR₆.le g hg hxy hQt hx hy)
  obtain ⟨P, hPQ⟩ := hf.surjective Q
  have hP₀ : P ≠ 0 := by
    intro he
    rw [he, map_zero] at hPQ
    exact hQ₀ hPQ.symm
  have hPfixed : torsionAction p (freyCurve a b d) g P = P := by
    apply hf.injective
    rw [hfG g P, hPQ, hQfixed]
  let e := freyTwistPointEquiv a b u hu
  let S : torsion p (freyCurve a b d₀) := ⟨e P.val, by
    change (p : ℤ) • e P.val = 0
    rw [← map_zsmul, show (p : ℤ) • P.val = 0 from P.property, map_zero]⟩
  have hS₀ : S ≠ 0 := by
    intro h
    apply hP₀
    apply Subtype.ext
    apply e.injective
    change e P.val = e 0
    rw [map_zero]
    exact congrArg Subtype.val h
  have hSg : torsionAction p (freyCurve a b d₀) g S = -S := by
    apply Subtype.ext
    have hpval : Point.map (W' := (freyCurve a b d).toAffine) g.toAlgHom P.val = P.val :=
      congrArg Subtype.val hPfixed
    have he := freyTwistPointEquiv_intertwines_neg a b u hu g hflip P.val
    rw [hpval] at he
    change Point.map (W' := (freyCurve a b d₀).toAffine) g.toAlgHom (e P.val) = -(e P.val)
    simpa only [neg_neg] using congrArg Neg.neg he.symm
  let N := freyNodalCurve a b d₀
  let W := N.baseChange L
  have hNchange : TorsionCongruent p (freyCurve a b d₀) N := by
    simpa only [N, hchange] using
      rational_change_torsion_congruent p (freyNodalChange a b d₀) (freyCurve a b d₀)
  obtain ⟨j, hj, hjG⟩ := hNchange
  let T := j S
  have hT₀ : T ≠ 0 := fun he => hS₀ (hj.injective (he.trans j.map_zero.symm))
  have hTg : torsionAction p N g T = -T := by
    change torsionAction p N g (j S) = -(j S)
    rw [← hjG g S, hSg, map_neg]
  obtain ⟨X, Y, hXY, hTval⟩ : ∃ (X Y : L) (hXY : W.toAffine.Nonsingular X Y),
      T.val = Point.some X Y hXY := by
    cases he : T.val with
    | zero => exact (hT₀ (Subtype.ext he)).elim
    | some X Y hXY => exact ⟨X, Y, hXY, rfl⟩
  have hTkill : p • Point.some X Y hXY = 0 := by
    rw [← hTval]
    simpa only [natCast_zsmul] using (show (p : ℤ) • T.val = 0 from T.property)
  have hTg' : Point.map (W' := N.toAffine) g.toAlgHom T.val = -T.val := congrArg Subtype.val hTg
  rw [hTval, Point.map_some, Point.neg_some] at hTg'
  have hW₁ : W.a₁ = 1 := by
    simp [W, N, freyNodalCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hW₃ : W.a₃ = 0 := by
    simp [W, N, freyNodalCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hgX : g X = X := (Point.some.inj hTg').1
  have hgY : g Y = -Y - X := by
    have he : g Y = W.toAffine.negY X Y := (Point.some.inj hTg').2
    simpa only [negY, hW₁, hW₃, one_mul, sub_zero] using he
  have hres (z : L) (hz : v z ≤ 1) : v (z - g.toRingEquiv z) < 1 := by
    change v (z - g z) < 1
    rw [show z - g z = -(g z - z) by ring, v.map_neg]
    exact hg z hz
  have hW : W = ⟨1, W.a₂, 0, W.a₄, W.a₆⟩ := by ext <;> simp [hW₁, hW₃]
  have hPt : ∃ h : (⟨1, W.a₂, 0, W.a₄, W.a₆⟩ : WeierstrassCurve L).toAffine.Nonsingular X Y,
      p • Point.some X Y h = 0 := by
    rw [← hW]
    exact ⟨hXY, hTkill⟩
  obtain ⟨h, hkill⟩ := hPt
  exact nodal_odd_torsion_not_fixed_neg v h2 hpodd ha₂ ha₄₆ ha₆ h hkill
    g.toRingEquiv hres hgX hgY

end Conjectures.Goldbach.FnsTwistsAtTwoAux
