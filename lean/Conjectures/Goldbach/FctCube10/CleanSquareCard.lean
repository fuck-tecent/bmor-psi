import Conjectures.Goldbach.FctCube10.CleanSquareClasses
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.SpecificGroups.Cyclic

open NumberField NumberField.InfinitePlace Module

namespace NumberField.Units

variable (K : Type*) [Field K] [NumberField K]

theorem finrank_add_nrComplexPlaces_add_one :
    finrank ℤ (Additive (𝓞 K)ˣ) + nrComplexPlaces K + 1 = finrank ℚ K := by
  rw [finrank_eq, rank]
  have hp : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
  have h := card_eq_nrRealPlaces_add_nrComplexPlaces K
  have h' := card_add_two_mul_card_eq_rank K
  omega

end NumberField.Units

namespace FctCube10.SquareClasses

open NumberField.Units

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

private def assembleUnits :
    torsion K × Multiplicative (Fin (NumberField.Units.rank K) → ℤ) →* (𝓞 K)ˣ where
  toFun u := u.1 * ∏ i, fundSystem K i ^ (u.2.toAdd i)
  map_one' := by
    change (1 : (𝓞 K)ˣ) * ∏ i, fundSystem K i ^ (0 : ℤ) = 1
    simp
  map_mul' a b := by
    change ((a.1 : (𝓞 K)ˣ) * b.1) * ∏ i, fundSystem K i ^ (a.2.toAdd i + b.2.toAdd i) =
      ((a.1 : (𝓞 K)ˣ) * ∏ i, fundSystem K i ^ (a.2.toAdd i)) *
      ((b.1 : (𝓞 K)ˣ) * ∏ i, fundSystem K i ^ (b.2.toAdd i))
    simp only [zpow_add, Finset.prod_mul_distrib]
    exact mul_mul_mul_comm _ _ _ _

private def unitCoordinates :
    torsion K × Multiplicative (Fin (NumberField.Units.rank K) → ℤ) ≃* (𝓞 K)ˣ :=
  MulEquiv.ofBijective (assembleUnits K) (by
    apply (Function.bijective_iff_existsUnique _).mpr
    intro x
    obtain ⟨u, hu, hun⟩ := exist_unique_eq_mul_prod K x
    refine ⟨(u.1, Multiplicative.ofAdd u.2), hu.symm, ?_⟩
    intro v hv
    exact hun (v.1, v.2.toAdd) hv.symm)

private theorem squareIndexProduct (A B : Type*) [CommGroup A] [CommGroup B] :
    (powMonoidHom (α := A × B) 2).range.index =
      (powMonoidHom (α := A) 2).range.index * (powMonoidHom (α := B) 2).range.index := by
  rw [← Subgroup.index_prod]
  congr 1
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a.1, rfl⟩, ⟨a.2, rfl⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨(a,b), Prod.ext ha hb⟩

private theorem squareIndexFree (r : ℕ) :
    (powMonoidHom (α := Multiplicative (Fin r → ℤ)) 2).range.index = 2 ^ r := by
  rw [← Subgroup.index_toAddSubgroup]
  change (nsmulAddMonoidHom (α := Fin r → ℤ) 2).range.index = 2 ^ r
  rw [AddSubgroup.index_range_nsmul]
  simp

theorem card_of_integer_units :
    Nat.card (Units.ModPow (𝓞 K) 2) = 2 ^ (finrank ℤ (Additive (𝓞 K)ˣ) + 1) := by
  change Nat.card ((𝓞 K)ˣ ⧸ (powMonoidHom (α := (𝓞 K)ˣ) 2).range) = _
  rw [← Subgroup.index_eq_card, ← (unitCoordinates K).map_range_powMonoidHom 2,
    Subgroup.index_map_equiv, squareIndexProduct, squareIndexFree, finrank_eq,
    IsCyclic.index_powMonoidHom_range, ← torsionOrder, Nat.gcd_eq_right
      (even_iff_two_dvd.mp (even_torsionOrder K)), pow_succ, mul_comm]

end
end FctCube10.SquareClasses

theorem Units.card_modPow_two {K : Type*} [Field K] [NumberField K]
    (_hc : ringChar (𝓞 K) ≠ 2) :
    Nat.card (Units.ModPow (𝓞 K) 2) = 2 ^ (finrank ℤ (Additive (𝓞 K)ˣ) + 1) :=
  FctCube10.SquareClasses.card_of_integer_units K
