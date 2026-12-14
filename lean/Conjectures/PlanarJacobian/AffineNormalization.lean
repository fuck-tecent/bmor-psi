import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open MvPolynomial
open scoped Matrix

namespace PlanarAffineNormalization

private abbrev Plane (k : Type*) [Field k] := Fin 2 → MvPolynomial (Fin 2) k

private noncomputable def comp {k : Type*} [Field k] (F G : Plane k) : Plane k :=
  fun i => bind₁ G (F i)

private theorem comp_assoc {k : Type*} [Field k] (F G H : Plane k) :
    comp (comp F G) H = comp F (comp G H) := by
  funext i
  exact bind₁_bind₁ G H (F i)

private theorem comp_id {k : Type*} [Field k] (F : Plane k) : comp F X = F := by
  funext i
  simp [comp, bind₁_X_left]

private theorem id_comp {k : Type*} [Field k] (F : Plane k) : comp X F = F := by
  funext i
  simp [comp]

private def invertible {k : Type*} [Field k] (F : Plane k) : Prop :=
  ∃ G : Plane k, comp G F = X ∧ comp F G = X

private theorem invertible_comp {k : Type*} [Field k] {F G : Plane k}
    (hF : invertible F) (hG : invertible G) : invertible (comp F G) := by
  obtain ⟨F', hFleft, hFright⟩ := hF
  obtain ⟨G', hGleft, hGright⟩ := hG
  refine ⟨comp G' F', ?_, ?_⟩
  · calc
      comp (comp G' F') (comp F G) = comp G' (comp F' (comp F G)) :=
        comp_assoc _ _ _
      _ = comp G' (comp (comp F' F) G) := by rw [comp_assoc F' F G]
      _ = X := by rw [hFleft, id_comp, hGleft]
  · calc
      comp (comp F G) (comp G' F') = comp F (comp G (comp G' F')) :=
        comp_assoc _ _ _
      _ = comp F (comp (comp G G') F') := by rw [comp_assoc G G' F']
      _ = X := by rw [hGright, id_comp, hFright]

private noncomputable def linear {k : Type*} [Field k] (M : Matrix (Fin 2) (Fin 2) k)
    (v : Plane k) : Plane k :=
  (M.map (C : k →+* MvPolynomial (Fin 2) k)).mulVec v

private theorem linear_linear {k : Type*} [Field k] (M N : Matrix (Fin 2) (Fin 2) k)
    (v : Plane k) : linear M (linear N v) = linear (M * N) v := by
  unfold linear
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul (f := C)]

private theorem linear_one {k : Type*} [Field k] (v : Plane k) : linear 1 v = v := by
  unfold linear
  rw [Matrix.map_one _ (map_zero C) (map_one C), Matrix.one_mulVec]

end PlanarAffineNormalization

open PlanarAffineNormalization

theorem Conjectures.PlanarJacobian.AffineNormalization : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    let Normal : (Fin 2 → A) → Prop := fun F =>
      (∀ i, MvPolynomial.constantCoeff (F i) = 0) ∧
      (∀ i j, MvPolynomial.constantCoeff (MvPolynomial.pderiv j (F i)) =
        if i = j then 1 else 0)
    ∀ F : Fin 2 → A, IsUnit (J (F 0) (F 1)) →
    let M : Matrix (Fin 2) (Fin 2) k :=
      fun i j => MvPolynomial.constantCoeff (MvPolynomial.pderiv j (F i))
    let N : Fin 2 → A := fun i =>
      Finset.univ.sum (fun j : Fin 2 => MvPolynomial.C ((M⁻¹) i j) *
        (F j - MvPolynomial.C (MvPolynomial.constantCoeff (F j))))
    Normal N ∧ J (N 0) (N 1) = 1 ∧ (Inv N ↔ Inv F)) := by
  classical
  intro k _ _ A X J Inv Normal F hF M N
  let D : Matrix (Fin 2) (Fin 2) A := fun i j => pderiv j (F i)
  have hDetD : D.det = J (F 0) (F 1) := by
    rw [Matrix.det_fin_two]
  have hDetM : M.det = constantCoeff D.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp [M, D]
  have hDu : IsUnit D.det := hDetD ▸ hF
  have hMu : IsUnit M.det := hDetM ▸ hDu.map constantCoeff
  have hConst : D.det = C M.det := by
    obtain ⟨a, _, ha⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hDu
    simp [hDetM, ha]
  let Dnorm : Matrix (Fin 2) (Fin 2) A := fun i j => pderiv j (N i)
  let L : Matrix (Fin 2) (Fin 2) A := (M⁻¹).map C
  have hDnorm : Dnorm = L * D := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    simp [Dnorm, N, D, L]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    simp [N, M]
  · intro i j
    change constantCoeff (Dnorm i j) = _
    rw [hDnorm]
    calc
      constantCoeff ((L * D) i j) = (M⁻¹ * M) i j := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        simp [M, D, L]
      _ = _ := by simp [Matrix.nonsing_inv_mul _ hMu, Matrix.one_apply]
  · have hDetNorm : Dnorm.det = J (N 0) (N 1) := by
      rw [Matrix.det_fin_two]
    have hDetMap : L.det = C (M⁻¹).det := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two]
      simp [L]
    rw [← hDetNorm, hDnorm, Matrix.det_mul, hDetMap, hConst, ← map_mul,
      Matrix.det_nonsing_inv_mul_det _ hMu, map_one]
  · let b : Plane k := fun i => C (constantCoeff (F i))
    let minus : Plane k := linear M⁻¹ (X - b)
    let plus : Plane k := linear M X + b
    have hminus (G : Plane k) : comp minus G = linear M⁻¹ (G - b) := by
      funext i
      simp [minus, linear, comp, Matrix.mulVec, dotProduct, b, X]
    have hplus (G : Plane k) : comp plus G = linear M G + b := by
      funext i
      simp [plus, linear, comp, Matrix.mulVec, dotProduct, b, X]
    have hN : N = comp minus F := (hminus F).symm
    have hleft : comp plus minus = X := by
      rw [hplus]
      change linear M (linear M⁻¹ (X - b)) + b = X
      rw [linear_linear, Matrix.mul_nonsing_inv _ hMu, linear_one, sub_add_cancel]
    have hright : comp minus plus = X := by
      rw [hminus]
      change linear M⁻¹ (linear M X + b - b) = X
      rw [add_sub_cancel_right, linear_linear, Matrix.nonsing_inv_mul _ hMu, linear_one]
    have hm : invertible minus := ⟨plus, hleft, hright⟩
    have hp : invertible plus := ⟨minus, hright, hleft⟩
    change invertible N ↔ invertible F
    rw [hN]
    constructor
    · intro hn
      have h := invertible_comp hp hn
      rwa [← comp_assoc, hleft, id_comp] at h
    · exact invertible_comp hm
