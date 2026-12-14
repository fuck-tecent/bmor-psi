import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

theorem Conjectures.Goldbach.Ogp16StableLattice : (by
  classical
  exact
    ∀ (k : Type) [Field k] (I : Type) (A B : I → Matrix (Fin 2) (Fin 2) k) (M : Matrix (Fin 2) (Fin 2) k),
    M ≠ 0 → (∀ i, M * A i = B i * M) →
    (∀ W : Submodule k (Fin 2 → k), (∀ i x, x ∈ W → (A i).mulVec x ∈ W) → W = ⊥ ∨ W = ⊤) →
    M.det ≠ 0) := by
  intro k _ I A B M hM hAB hirr
  have stable : ∀ i x, x ∈ LinearMap.ker M.mulVecLin →
      (A i).mulVec x ∈ LinearMap.ker M.mulVecLin := by
    intro i x hx
    change M.mulVec x = 0 at hx
    change M.mulVec ((A i).mulVec x) = 0
    rw [Matrix.mulVec_mulVec, hAB i, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  rcases hirr _ stable with hbot | htop
  · have hinj : Function.Injective M.mulVec := LinearMap.ker_eq_bot.mp hbot
    exact (M.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero
  · exfalso
    apply hM
    apply Matrix.toLin'.injective
    rw [map_zero]
    exact LinearMap.ker_eq_top.mp htop
