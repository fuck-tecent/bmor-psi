import Conjectures.Goldbach.FnsTwistsAtTwo.TorsionChange

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

noncomputable section

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The linear change identifying the conjugate model with the original model. -/
def conjugateModelChange (C : VariableChange K) (g : K ≃ₐ[k] K) : VariableChange K :=
  C * (C.map g.toRingHom)⁻¹

theorem conjugateModelChange_smul (C : VariableChange K) (E : WeierstrassCurve k)
    (g : K ≃ₐ[k] K) :
    conjugateModelChange C g • (C • E.baseChange K).map g.toRingHom = C • E.baseChange K := by
  rw [← map_variableChange, show (E.baseChange K).map g.toRingHom = E.baseChange K from
    WeierstrassCurve.map_baseChange E g.toAlgHom, ← mul_smul]
  simp [conjugateModelChange, mul_assoc]

private def originalX (C : VariableChange K) (x : K) : K := (C.u : K) ^ 2 * x + C.r

private def originalY (C : VariableChange K) (x y : K) : K :=
  (C.u : K) ^ 3 * y + (C.u : K) ^ 2 * C.s * x + C.t

private theorem originalX_changeX (C : VariableChange K) (x : K) :
    originalX C (changeX C x) = x := by
  unfold originalX changeX
  field_simp
  ring

private theorem originalY_changeY (C : VariableChange K) (x y : K) :
    originalY C (changeX C x) (changeY C x y) = y := by
  unfold originalY changeX changeY
  field_simp
  ring

private theorem originalX_mul (C D : VariableChange K) (x : K) :
    originalX (C * D) x = originalX D (originalX C x) := by
  simp only [originalX, VariableChange.mul_def, Units.val_mul]
  ring

private theorem originalY_mul (C D : VariableChange K) (x y : K) :
    originalY (C * D) x y = originalY D (originalX C x) (originalY C x y) := by
  simp only [originalX, originalY, VariableChange.mul_def, Units.val_mul]
  ring

private theorem originalX_map (C : VariableChange K) (g : K ≃ₐ[k] K) (x : K) :
    g (originalX C x) = originalX (C.map g.toRingHom) (g x) := by
  simp only [originalX, map_add, map_mul, map_pow, VariableChange.map_u, VariableChange.map_r,
    Units.coe_map, MonoidHom.coe_ofClass]
  rfl

private theorem originalY_map (C : VariableChange K) (g : K ≃ₐ[k] K) (x y : K) :
    g (originalY C x y) = originalY (C.map g.toRingHom) (g x) (g y) := by
  simp only [originalY, map_add, map_mul, map_pow, VariableChange.map_u, VariableChange.map_s,
    VariableChange.map_t, Units.coe_map, MonoidHom.coe_ofClass]
  rfl

/-- Coordinates of the conjugate point in the conjugate equation, written in terms
of the coordinates obtained by transporting that point back to the original model. -/
theorem conjugateModelChange_coordinates (C : VariableChange K) (g : K ≃ₐ[k] K)
    (x y : K) :
    let D := conjugateModelChange C g
    let x' := changeX C (g x)
    let y' := changeY C (g x) (g y)
    g (changeX C x) = (D.u : K) ^ 2 * x' + D.r ∧
      g (changeY C x y) = (D.u : K) ^ 3 * y' + (D.u : K) ^ 2 * D.s * x' + D.t := by
  let D := conjugateModelChange C g
  let Cg := C.map g.toRingHom
  let x' := changeX C (g x)
  let y' := changeY C (g x) (g y)
  change g (changeX C x) = originalX D x' ∧
    g (changeY C x y) = originalY D x' y'
  have hDC : D * Cg = C := by simp [D, Cg, conjugateModelChange, mul_assoc]
  have hX : originalX Cg (g (changeX C x)) = originalX Cg (originalX D x') := by
    rw [← originalX_map, originalX_changeX, ← originalX_mul, hDC, originalX_changeX]
  have hx : g (changeX C x) = originalX D x' := by
    apply mul_left_cancel₀ (pow_ne_zero 2 Cg.u.ne_zero)
    simpa only [originalX, add_left_inj] using hX
  refine ⟨hx, ?_⟩
  have hY : originalY Cg (g (changeX C x)) (g (changeY C x y)) =
      originalY Cg (originalX D x') (originalY D x' y') := by
    rw [← originalY_map, originalY_changeY, ← originalY_mul, hDC, originalY_changeY]
  apply mul_left_cancel₀ (pow_ne_zero 3 Cg.u.ne_zero)
  simpa only [hx, originalY, add_left_inj] using hY

end

end Conjectures.Goldbach.FnsTwistsAtTwoAux
