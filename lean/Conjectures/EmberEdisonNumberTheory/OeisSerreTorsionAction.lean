import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/serre_uniformity/SerreBridge.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisSerreTorsionAction : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ), p.Prime →
    let P := (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point
    ∀ e : (Fin 2 → ZMod p) →+ P,
      Function.Injective e → (∀ T, p • T = 0 → T ∈ e.range) →
      (∀ g : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ, ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        ∀ v, WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom (e v) =
          e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)) →
      let T := AddSubgroup.torsionBy P (p : ℤ)
      ∀ f : T ≃+ T, ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        ∀ Q : T, WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom Q.val = (f Q).val) := by
  classical
  intro E _ p hp P e he_inj he_surj hgal
  have : Fact p.Prime := ⟨hp⟩
  dsimp only
  set T := AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) with hT
  intro f
  
  have hmem : ∀ v, e v ∈ T := by
    intro v
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul]
    have : p • v = 0 := by
      ext i
      simp [nsmul_eq_mul]
    rw [this, map_zero]
  let e₀ : (Fin 2 → ZMod p) →+ T := e.codRestrict T hmem
  have he₀ : Function.Bijective e₀ := by
    refine ⟨fun v w hvw => he_inj (congrArg Subtype.val hvw), fun P => ?_⟩
    obtain ⟨v, hv⟩ := he_surj P.val (AddSubgroup.torsionBy.nsmul_iff.mp P.property)
    exact ⟨v, Subtype.ext hv⟩
  let e' : (Fin 2 → ZMod p) ≃+ T := AddEquiv.ofBijective e₀ he₀
  
  let g' : (Fin 2 → ZMod p) ≃+ (Fin 2 → ZMod p) := (e'.trans f).trans e'.symm
  let L : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p) := g'.toAddMonoidHom.toZModLinearMap p
  let Linv : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p) := g'.symm.toAddMonoidHom.toZModLinearMap p
  have hLLinv : L.comp Linv = LinearMap.id := by
    ext v i
    simp [L, Linv]
  have hLinvL : Linv.comp L = LinearMap.id := by
    ext v i
    simp [L, Linv]
  let g : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ :=
    ⟨LinearMap.toMatrix' L, LinearMap.toMatrix' Linv,
      by rw [← LinearMap.toMatrix'_comp, hLLinv, LinearMap.toMatrix'_id],
      by rw [← LinearMap.toMatrix'_comp, hLinvL, LinearMap.toMatrix'_id]⟩
  obtain ⟨σ, hσ⟩ := hgal g
  refine ⟨σ, fun P => ?_⟩
  obtain ⟨v, rfl⟩ := he₀.2 P
  have h1 := hσ v
  have hg : (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = g' v := by
    show (LinearMap.toMatrix' L).mulVec v = g' v
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  rw [hg] at h1
  have h2 : e (g' v) = (f (e₀ v)).val := by
    have : e' (g' v) = f (e' v) := by simp [g']
    exact congrArg Subtype.val this
  calc WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom (e₀ v).val
      = WeierstrassCurve.Affine.Point.map (W' := E) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ) (e v) := rfl
    _ = e (g' v) := h1
    _ = (f (e₀ v)).val := h2
