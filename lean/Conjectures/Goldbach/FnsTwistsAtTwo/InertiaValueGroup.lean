import Conjectures.Goldbach.FnsTwistsAtTwo.AbsoluteInertia
import Conjectures.Goldbach.FnsTwistsAtTwo.PlaceValueGroup

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open scoped NumberField

variable {K Γ₀ : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
  [LinearOrderedCommGroupWithZero Γ₀]

/-- The field fixed by inertia has ramification index one at the restricted place. -/
theorem inertiaFixed_ramificationIdx (v : Valuation K Γ₀) (h2 : v 2 < 1) :
    let H := (valuationPrime v).inertia (K ≃ₐ[ℚ] K)
    let M := IntermediateField.fixedField H
    (valuationPrime (v.comap (algebraMap M K))).ramificationIdx ℤ = 1 := by
  let P := valuationPrime v
  let H := P.inertia (K ≃ₐ[ℚ] K)
  let M := IntermediateField.fixedField H
  let q := valuationPrime (v.comap (algebraMap M K))
  let p := P.under ℤ
  have : p.IsPrime := Ideal.IsPrime.comap _
  have : P.LiesOver q := valuationPrime_liesOver v
  have : P.LiesOver p := ⟨rfl⟩
  have : IsGaloisGroup H M K := IsGaloisGroup.of_fixedPoints_eq _ _ _ _ _ rfl
  have : IsGaloisGroup H (𝓞 M) (𝓞 K) := IsGaloisGroup.of_isFractionRing H (𝓞 M) (𝓞 K) M K
  have hH : P.inertia H = ⊤ := by
    ext g
    exact ⟨fun _ => Subgroup.mem_top g, fun _ => g.property⟩
  have heK : Nat.card H = P.ramificationIdx ℤ :=
    (Ideal.card_inertia_eq_ramificationIdxIn p P).trans
      (Ideal.ramificationIdxIn_eq_ramificationIdx p P (K ≃ₐ[ℚ] K))
  have heM : Nat.card H = P.ramificationIdx (𝓞 M) := by
    have hc := (Ideal.card_inertia_eq_ramificationIdxIn (G := H) q P).trans
      (Ideal.ramificationIdxIn_eq_ramificationIdx q P H)
    rwa [hH, Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup H) ≃* H).toEquiv] at hc
  have hpos : 0 < P.ramificationIdx ℤ := by
    apply Ideal.ramificationIdx_pos_of_isDedekindDomain' (p := p) P
    change p ≠ ⊥
    rw [show p = Ideal.span {(2 : ℤ)} from valuationPrime_under_int v h2]
    exact (Ideal.span_singleton_eq_bot.not.mpr (by decide : (2 : ℤ) ≠ 0))
  have he := Ideal.ramificationIdx_tower (R := ℤ) q P
  change q.ramificationIdx ℤ = 1
  rw [← heK, ← heM] at he
  have hHpos : 0 < Nat.card H := by rw [heK]; exact hpos
  exact Nat.eq_of_mul_eq_mul_right hHpos (he.symm.trans (one_mul (Nat.card H)).symm)

/-- An algebraic number fixed by absolute inertia has integral valuation exponent. -/
theorem exists_zpow_of_inertia_fixed {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation (AlgebraicClosure ℚ) Γ₀) (h2 : v 2 < 1) {x : AlgebraicClosure ℚ}
    (hx : x ≠ 0)
    (hfix : ∀ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      (∀ z, v z ≤ 1 → v (g z - z) < 1) → g x = x) : ∃ j : ℤ, v x = v 2 ^ j := by
  let L := AlgebraicClosure ℚ
  let S := FiniteGaloisIntermediateField.adjoin ℚ ({x} : Set L)
  let M := S.toIntermediateField
  have : NumberField M := NumberField.of_module_finite ℚ M
  let w := v.comap (algebraMap M L)
  have hw2 : w 2 < 1 := by simpa only [w, Valuation.comap_apply, map_ofNat] using h2
  let y : M := ⟨x, FiniteGaloisIntermediateField.subset_adjoin ℚ {x} (by simp)⟩
  let H := (valuationPrime w).inertia (M ≃ₐ[ℚ] M)
  let N := IntermediateField.fixedField H
  have hy : y ∈ N := by
    apply (IntermediateField.mem_fixedField_iff H y).mpr
    intro g hg
    obtain ⟨g', hgg', hres⟩ := exists_absolute_inertia_lift v h2 S g hg
    apply (algebraMap M L).injective
    rw [← hgg']
    exact (AlgEquiv.restrictNormal_commutes g' M y).trans (hfix g' hres)
  let z : N := ⟨y, hy⟩
  let u := w.comap (algebraMap N M)
  have hu2 : u 2 < 1 := by simpa only [u, Valuation.comap_apply, map_ofNat] using hw2
  have hz : z ≠ 0 := fun he => hx (congrArg (fun a : N => algebraMap M L (algebraMap N M a)) he)
  obtain ⟨j, hj⟩ := exists_zpow_of_ramification_one u hu2 (inertiaFixed_ramificationIdx w hw2) hz
  have he : algebraMap M L (algebraMap N M z) = x := rfl
  exact ⟨j, by simpa only [u, w, Valuation.comap_apply, map_ofNat, he] using hj⟩

end Conjectures.Goldbach.FnsTwistsAtTwoAux
