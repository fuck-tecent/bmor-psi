import Mathlib
import Conjectures.Goldbach.AntOkResidueUnitSumIffNormNeTwo

theorem Conjectures.Goldbach.AntOkPrimePowerUnitSumIff : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)) (k : ℕ),
    P.IsPrime → P ≠ ⊥ → 1 ≤ k →
    ((∀ a : NumberField.RingOfIntegers K ⧸ (P ^ k),
        ∃ u v : NumberField.RingOfIntegers K ⧸ (P ^ k), IsUnit u ∧ IsUnit v ∧ u + v = a) ↔
      P.absNorm ≠ 2)) := by
  classical
  intro K _ _ P k hP hP0 hk
  have hk0 : k ≠ 0 := by omega
  have hle : P ^ k ≤ P := Ideal.pow_le_self hk0
  let f := Ideal.Quotient.factor hle
  have sur : Function.Surjective f := Ideal.Quotient.factor_surjective hle
  have units (x : NumberField.RingOfIntegers K ⧸ (P ^ k)) : IsUnit (f x) ↔ IsUnit x := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    change IsUnit (Ideal.Quotient.mk P b) ↔ IsUnit (Ideal.Quotient.mk (P ^ k) b)
    exact (Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk P hk0).symm
  have residue := Conjectures.Goldbach.AntOkResidueUnitSumIffNormNeTwo K P hP hP0
  constructor
  · intro hall
    apply residue.mp
    intro a
    obtain ⟨b, rfl⟩ := sur a
    obtain ⟨u, v, hu, hv, huv⟩ := hall b
    exact ⟨f u, f v, (units u).mpr hu, (units v).mpr hv, by rw [← map_add, huv]⟩
  · intro hnorm a
    obtain ⟨u, v, hu, hv, huv⟩ := residue.mpr hnorm (f a)
    obtain ⟨w, hw⟩ := sur u
    have hvw : f (a - w) = v := by rw [map_sub, hw, ← huv]; abel
    exact ⟨w, a - w, (units w).mp (hw.symm ▸ hu), (units _).mp (hvw.symm ▸ hv), by abel⟩
