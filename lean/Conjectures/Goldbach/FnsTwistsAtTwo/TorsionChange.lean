import Conjectures.Goldbach.FnsTwistsAtTwo.LocalCompatibility
import Conjectures.Goldbach.FnsTwistsAtTwo.PointChange

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

noncomputable section

variable {K : Type*} [Field K]

/-- The point equivalence for a change of variables with a specified target equation. -/
def changePointBetween (C : VariableChange K) {W V : WeierstrassCurve K}
    (h : C • W = V) : W.toAffine.Point ≃+ V.toAffine.Point :=
  (changePointEquiv C W).trans (by subst V; exact AddEquiv.refl _)

theorem changePointBetween_some (C : VariableChange K) {W V : WeierstrassCurve K}
    (h : C • W = V) {x y : K} (hxy : W.toAffine.Nonsingular x y) :
    changePointBetween C h (.some x y hxy) = .some (changeX C x) (changeY C x y)
      (h ▸ (changePointNonsingular C W x y).mp hxy) := by
  cases h
  rfl

theorem TorsionCongruent.trans {p : ℕ} {E F V : WeierstrassCurve ℚ}
    (hEF : TorsionCongruent p E F) (hFV : TorsionCongruent p F V) :
    TorsionCongruent p E V := by
  obtain ⟨u, hu, hgu⟩ := hEF
  obtain ⟨v, hv, hgv⟩ := hFV
  exact ⟨v.comp u, hv.comp hu, fun g P => by
    change v (u (torsionAction p E g P)) = torsionAction p V g (v (u P))
    rw [hgu, hgv]⟩

theorem TorsionCongruent.symm {p : ℕ} {E F : WeierstrassCurve ℚ}
    (h : TorsionCongruent p E F) : TorsionCongruent p F E := by
  obtain ⟨u, hu, hgu⟩ := h
  let v := AddEquiv.ofBijective u hu
  refine ⟨v.symm.toAddMonoidHom, v.symm.bijective, fun g Q ↦ v.injective ?_⟩
  change v (v.symm (torsionAction p F g Q)) = v (torsionAction p E g (v.symm Q))
  rw [v.apply_symm_apply]
  change torsionAction p F g Q = u (torsionAction p E g (v.symm Q))
  rw [hgu]
  exact congrArg (torsionAction p F g) (v.apply_symm_apply Q).symm

/-- A Galois-equivariant point isomorphism induces a Galois-equivariant torsion isomorphism. -/
theorem torsionCongruent_of_pointEquiv (p : ℕ) {E F : WeierstrassCurve ℚ}
    (e : GeometricPoint E ≃+ GeometricPoint F)
    (he : ∀ (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (P : GeometricPoint E),
      e (Point.map (W' := E.toAffine) g.toAlgHom P) =
        Point.map (W' := F.toAffine) g.toAlgHom (e P)) :
    TorsionCongruent p E F := by
  let u : torsion p E →+ torsion p F :=
    { toFun := fun P ↦ ⟨e P.val, by
        change (p : ℤ) • e P.val = 0
        rw [← map_zsmul, show (p : ℤ) • P.val = 0 from P.property, map_zero]⟩
      map_zero' := Subtype.ext e.map_zero
      map_add' := fun P Q => Subtype.ext (e.map_add P.val Q.val) }
  refine ⟨u, ⟨fun P Q h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)), ?_⟩, ?_⟩
  · intro Q
    refine ⟨⟨e.symm Q.val, ?_⟩, Subtype.ext (e.apply_symm_apply Q.val)⟩
    change (p : ℤ) • e.symm Q.val = 0
    rw [← map_zsmul, show (p : ℤ) • Q.val = 0 from Q.property, map_zero]
  · intro g P
    exact Subtype.ext (he g P.val)

/-- Rational changes of variables preserve the torsion congruence in the frozen statement. -/
theorem rational_change_torsion_congruent (p : ℕ) (C : VariableChange ℚ)
    (E : WeierstrassCurve ℚ) : TorsionCongruent p E (C • E) := by
  let L := AlgebraicClosure ℚ
  let D := C.baseChange L
  have hd : D • E.baseChange L = (C • E).baseChange L :=
    map_variableChange E C (algebraMap ℚ L)
  apply torsionCongruent_of_pointEquiv p (changePointBetween D hd)
  intro g P
  have hfixed (a : ℚ) : g ((algebraMap ℚ L) a) = (algebraMap ℚ L) a := g.commutes a
  cases P with
  | zero => simp only [← Point.zero_def, map_zero]
  | some x y h =>
    rw [Point.map_some, changePointBetween_some, changePointBetween_some, Point.map_some,
      Point.some.injEq]
    constructor
    · simp only [D, changeX, VariableChange.baseChange, VariableChange.map_r, VariableChange.map_u,
        Units.coe_map, MonoidHom.coe_ofClass, map_div₀, map_sub, map_pow, AlgEquiv.coe_toAlgHom,
        hfixed]
    · simp only [D, changeY, VariableChange.baseChange, VariableChange.map_t, VariableChange.map_s,
        VariableChange.map_r, VariableChange.map_u, Units.coe_map, MonoidHom.coe_ofClass,
        map_div₀, map_sub, map_mul, map_pow, AlgEquiv.coe_toAlgHom, hfixed]

end

end Conjectures.Goldbach.FnsTwistsAtTwoAux

