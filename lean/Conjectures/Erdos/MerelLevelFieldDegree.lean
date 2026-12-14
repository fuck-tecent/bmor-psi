import Mathlib
import Conjectures.Erdos.Ms15GlFqCardinalityAdelicCosetIndexAndZarhinMass

theorem Conjectures.Erdos.MerelLevelFieldDegree : (by
  classical
  exact
    ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
      [Algebra K L] [IsGalois K L] (p m : ℕ) [Fact (Nat.Prime p)], 1 ≤ m →
    ∀ ρ : (L ≃ₐ[K] L) →* Matrix.GeneralLinearGroup (Fin m) (ZMod p),
    let k := IntermediateField.fixedField ρ.ker
    Module.finrank ℚ k ∣ Module.finrank ℚ K * ∏ i : Fin m, (p^m - p^(i : ℕ))) := by
  classical
  intro K L _ _ _ _ _ _ p m hp hm ρ k
  have hGL := Conjectures.Erdos.Ms15GlFqCardinalityAdelicCosetIndexAndZarhinMass.1 m p hm hp.out
  rw [← Module.finrank_mul_finrank ℚ K k, ← hGL,
    IntermediateField.finrank_eq_fixingSubgroup_index]
  apply Nat.mul_dvd_mul_left
  change (IntermediateField.fixedField ρ.ker).fixingSubgroup.index ∣ _
  rw [IntermediateField.fixingSubgroup_fixedField, Subgroup.index_ker]
  exact Subgroup.card_subgroup_dvd_card ρ.range
