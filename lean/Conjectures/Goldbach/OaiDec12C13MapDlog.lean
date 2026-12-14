import Mathlib

theorem Conjectures.Goldbach.OaiDec12C13MapDlog : (by
  classical
  exact
    ∀ (k : Type) {K : Type} [Field k] [Field K] [Algebra k K],
    let D := fun x : K => x⁻¹ • KaehlerDifferential.D k K x
    ∀ (L : Type*) [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
        (x : K), KaehlerDifferential.map k k K L (D x) = (algebraMap K L x)⁻¹ • KaehlerDifferential.D k L (algebraMap K L x)) := by
  intro k K _ _ _ D L _ _ _ _ x
  unfold D
  rw [map_smul, KaehlerDifferential.map_D, ← map_inv₀, algebraMap_smul]
