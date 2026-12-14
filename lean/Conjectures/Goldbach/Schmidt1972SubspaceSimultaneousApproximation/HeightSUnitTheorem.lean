import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightSUnit
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.DedekindDomain.SelmerGroup

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from ArithmeticHeights.SUnitTheorem
section

open IsDedekindDomain Module
open scoped nonZeroDivisors

namespace NumberField
end NumberField
section Scope5
open NumberField

variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

noncomputable def Set.unitValuation : Additive ↥(S.unit K) →+ (↥S → ℤ) :=
  AddMonoidHom.mk'
    (fun x v => Multiplicative.toAdd ((v : HeightOneSpectrum (𝓞 K)).valuationOfNeZero
      ((Additive.toMul x : ↥(S.unit K)) : Kˣ)))
    (fun x y => by funext v; simp [map_mul])

theorem Set.unitValuation_apply (x : ↥(S.unit K)) (v : ↥S) :
    S.unitValuation (Additive.ofMul x) v =
      Multiplicative.toAdd ((v : HeightOneSpectrum (𝓞 K)).valuationOfNeZero (x : Kˣ)) := rfl

theorem Set.unitValuation_apply_eq_zero_iff (x : ↥(S.unit K)) (v : ↥S) :
    S.unitValuation (Additive.ofMul x) v = 0 ↔
      (v : HeightOneSpectrum (𝓞 K)).valuation K ((x : Kˣ) : K) = 1 := by
  have h : S.unitValuation (Additive.ofMul x) v = 0 ↔
      (v : HeightOneSpectrum (𝓞 K)).valuationOfNeZero (x : Kˣ) = 1 := Iff.rfl
  rw [h, ← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq, WithZero.coe_one]

noncomputable def Set.unitValuationₗ : Additive ↥(S.unit K) →ₗ[ℤ] (↥S → ℤ) :=
  (S.unitValuation).toIntLinearMap

noncomputable def Set.unitOfUnits : (𝓞 K)ˣ →* ↥(S.unit K) :=
  MonoidHom.codRestrict (Units.map (algebraMap (𝓞 K) K : (𝓞 K) →* K)) (S.unit K)
    fun u _ _ => NumberField.Units.valuation_eq_one _ u

@[simp]
theorem Set.unitOfUnits_apply (u : (𝓞 K)ˣ) :
    ((S.unitOfUnits u : ↥(S.unit K)) : Kˣ)
      = Units.map (algebraMap (𝓞 K) K : (𝓞 K) →* K) u := rfl

theorem Set.unitOfUnits_injective : Function.Injective (S.unitOfUnits) := by
  intro u u' h
  have hK := congrArg (fun y => ((y : ↥(S.unit K)) : Kˣ)) h
  simp only [Set.unitOfUnits_apply] at hK
  exact Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K) hK

noncomputable def Set.unitOfUnitsₗ : Additive (𝓞 K)ˣ →ₗ[ℤ] Additive ↥(S.unit K) :=
  (MonoidHom.toAdditive (S.unitOfUnits)).toIntLinearMap

theorem Set.unitOfUnitsₗ_injective : Function.Injective (S.unitOfUnitsₗ) :=
  fun _ _ h => S.unitOfUnits_injective h

theorem Set.range_unitOfUnitsₗ :
    LinearMap.range (S.unitOfUnitsₗ) = LinearMap.ker (S.unitValuationₗ) := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨u, rfl⟩
    funext v
    exact (S.unitValuation_apply_eq_zero_iff _ v).mpr
      (NumberField.Units.valuation_eq_one _ (Additive.toMul u))
  · intro hx
    have hall : ∀ v : HeightOneSpectrum (𝓞 K),
        v.valuation K ((((Additive.toMul x : ↥(S.unit K)) : Kˣ) : K)) = 1 := by
      intro v
      by_cases hv : v ∈ S
      · exact (S.unitValuation_apply_eq_zero_iff _ ⟨v, hv⟩).mp (congrFun hx ⟨v, hv⟩)
      · exact (Additive.toMul x).2 v hv
    obtain ⟨u, hu⟩ := Set.mem_unit_empty_iff.mp fun v _ => hall v
    exact ⟨Additive.ofMul u, Additive.toMul.injective (Subtype.ext (Units.ext hu))⟩

noncomputable def Set.unitKerEquiv :
    Additive (𝓞 K)ˣ ≃ₗ[ℤ] ↥(LinearMap.ker (S.unitValuationₗ)) :=
  (LinearEquiv.ofInjective _ S.unitOfUnitsₗ_injective).trans
    (LinearEquiv.ofEq _ _ S.range_unitOfUnitsₗ)

theorem Set.finrank_ker_unitValuationₗ :
    finrank ℤ ↥(LinearMap.ker (S.unitValuationₗ)) = NumberField.Units.rank K := by
  rw [← LinearEquiv.finrank_eq S.unitKerEquiv, NumberField.Units.finrank_eq]

theorem NumberField.exists_mem_asIdeal_iff_eq (v₀ : HeightOneSpectrum (𝓞 K)) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ ∀ w : HeightOneSpectrum (𝓞 K), a ∈ w.asIdeal ↔ w = v₀ := by
  have hI0 : v₀.asIdeal ≠ 0 := v₀.ne_bot
  have hImem : v₀.asIdeal ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hI0
  set c := ClassGroup.mk0 (⟨v₀.asIdeal, hImem⟩ : (Ideal (𝓞 K))⁰) with hc
  have hpos : 0 < orderOf c := orderOf_pos c
  have hprin : (v₀.asIdeal ^ orderOf c).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem hImem (orderOf c)), ← SubmonoidClass.mk_pow, map_pow]
    exact pow_orderOf_eq_one c
  obtain ⟨a, ha⟩ := hprin
  have hpowne : v₀.asIdeal ^ orderOf c ≠ ⊥ := pow_ne_zero _ hI0
  have hane : a ≠ 0 := by
    rintro rfl
    rw [Submodule.span_singleton_eq_bot.mpr rfl] at ha
    exact hpowne ha
  refine ⟨a, hane, fun w ↦ ⟨fun hmem ↦ ?_, fun hw ↦ ?_⟩⟩
  · have hle : v₀.asIdeal ^ orderOf c ≤ w.asIdeal := by
      rw [ha]; exact (Submodule.span_singleton_le_iff_mem _ _).mpr hmem
    exact HeightOneSpectrum.ext
      (v₀.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hle)).symm
  · subst hw
    have hle : (𝓞 K ∙ a) ≤ w.asIdeal := by
      rw [← ha]; exact Ideal.pow_le_self hpos.ne'
    exact hle (Submodule.mem_span_singleton_self a)

theorem Set.exists_unitValuation_apply_ne_zero (v₀ : ↥S) :
    ∃ y : Additive ↥(S.unit K), S.unitValuation y v₀ ≠ 0 ∧
      ∀ v : ↥S, v ≠ v₀ → S.unitValuation y v = 0 := by
  obtain ⟨a, hane, ha⟩ := exists_mem_asIdeal_iff_eq (K := K) (v₀ : HeightOneSpectrum (𝓞 K))
  have hmem : a ∈ (v₀ : HeightOneSpectrum (𝓞 K)).asIdeal := (ha _).mpr rfl
  have hnot : ∀ w : HeightOneSpectrum (𝓞 K), w ≠ (v₀ : HeightOneSpectrum (𝓞 K)) →
      a ∉ w.asIdeal := fun w hw hw' ↦ hw ((ha w).mp hw')
  have hK : algebraMap (𝓞 K) K a ≠ 0 :=
    fun h => hane ((injective_iff_map_eq_zero _).mp
      (FaithfulSMul.algebraMap_injective (𝓞 K) K) a h)
  have hx : (Units.mk0 (algebraMap (𝓞 K) K a) hK) ∈ S.unit K := fun w hw =>
    (HeightOneSpectrum.valuation_eq_one_iff_notMem _).mpr (hnot w fun h => hw (h ▸ v₀.2))
  refine ⟨Additive.ofMul ⟨_, hx⟩, ?_, ?_⟩
  · rw [Ne, S.unitValuation_apply_eq_zero_iff ⟨_, hx⟩ v₀]
    exact fun h => ((HeightOneSpectrum.valuation_eq_one_iff_notMem _).mp h) hmem
  · intro v hv
    rw [S.unitValuation_apply_eq_zero_iff ⟨_, hx⟩ v]
    exact (HeightOneSpectrum.valuation_eq_one_iff_notMem _).mpr
      (hnot v fun h => hv (Subtype.ext h))

theorem Set.exists_mem_unit_finitePlace (v₀ : ↥S) :
    ∃ y : ↥(S.unit K),
      NumberField.FinitePlace.mk (v₀ : HeightOneSpectrum (𝓞 K)) ((y : Kˣ) : K) ≠ 1 ∧
      ∀ v : ↥S, v ≠ v₀ →
        NumberField.FinitePlace.mk (v : HeightOneSpectrum (𝓞 K)) ((y : Kˣ) : K) = 1 := by
  obtain ⟨y, hy0, hy⟩ := S.exists_unitValuation_apply_ne_zero v₀
  refine ⟨Additive.toMul y, ?_, ?_⟩
  · exact fun h => hy0 ((S.unitValuation_apply_eq_zero_iff _ v₀).mpr
      ((FinitePlace.mk_apply_eq_one_iff _ _).mp h))
  · exact fun v hv => (FinitePlace.mk_apply_eq_one_iff _ _).mpr
      ((S.unitValuation_apply_eq_zero_iff _ v).mp (hy v hv))

theorem Set.finrank_range_unitValuationₗ (hS : S.Finite) :
    finrank ℤ ↥(LinearMap.range (S.unitValuationₗ)) = Nat.card S := by
  classical
  have := hS.fintype
  choose y hy0 hy using S.exists_unitValuation_apply_ne_zero
  set c : ↥S → ℤ := fun v => S.unitValuation (y v) v with hcdef
  have hC : (∏ v, c v) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => hy0 v
  have hmem : ∀ z : ↥S → ℤ, (∏ v, c v) • z ∈ LinearMap.range (S.unitValuationₗ) := by
    intro z
    have key : (∏ v, c v) • z
        = ∑ v : ↥S, ((∏ u ∈ Finset.univ.erase v, c u) * z v) • (S.unitValuationₗ (y v)) := by
      funext w
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [Finset.sum_eq_single w]
      · rw [show S.unitValuationₗ (y w) w = c w from rfl, mul_assoc, mul_comm (z w) (c w),
          ← mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ w)]
      · intro v _ hvw
        rw [show S.unitValuationₗ (y v) w = S.unitValuation (y v) w from rfl,
          hy v w (Ne.symm hvw), mul_zero]
      · intro h; exact absurd (Finset.mem_univ w) h
    rw [key]
    exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)
  have hrank : Module.rank ℤ ((↥S → ℤ) ⧸ LinearMap.range (S.unitValuationₗ)) = 0 := by
    rw [rank_eq_zero_iff]
    intro q
    refine ⟨∏ v, c v, hC, ?_⟩
    induction q using Submodule.Quotient.induction_on with
    | H z => exact (Submodule.Quotient.mk_eq_zero _).mpr (hmem z)
  have hq : finrank ℤ ((↥S → ℤ) ⧸ LinearMap.range (S.unitValuationₗ)) = 0 := by
    simp [Module.finrank, hrank]
  have key := Submodule.finrank_quotient_add_finrank (R := ℤ) (LinearMap.range (S.unitValuationₗ))
  rw [hq, zero_add, Module.finrank_fintype_fun_eq_card] at key
  rw [Nat.card_eq_fintype_card]
  exact key

theorem Set.unit_moduleFinite (hS : S.Finite) :
    Module.Finite ℤ (Additive ↥(S.unit K)) := by
  have := hS.fintype
  have h1 : Module.Finite ℤ ↥(LinearMap.ker (S.unitValuationₗ)) :=
    Module.Finite.equiv S.unitKerEquiv
  have h2 : Module.Finite ℤ ((Additive ↥(S.unit K)) ⧸ LinearMap.ker (S.unitValuationₗ)) :=
    Module.Finite.equiv (LinearMap.quotKerEquivRange (S.unitValuationₗ)).symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker (S.unitValuationₗ))

theorem Set.unit_fg (hS : S.Finite) : Group.FG ↥(S.unit K) := by
  rw [GroupFG.iff_add_fg, ← Module.Finite.iff_addGroup_fg]
  exact S.unit_moduleFinite hS

theorem Set.unit_finrank_numberField (hS : S.Finite) :
    finrank ℤ (Additive ↥(S.unit K)) = NumberField.Units.rank K + Nat.card S := by
  have := hS.fintype
  have hfin := S.unit_moduleFinite hS
  have key := Submodule.finrank_quotient_add_finrank (R := ℤ) (LinearMap.ker (S.unitValuationₗ))
  rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange (S.unitValuationₗ)),
    S.finrank_range_unitValuationₗ hS, S.finrank_ker_unitValuationₗ] at key
  omega

theorem Submodule.ofMul_mem_torsion_int_iff {G : Type*} [CommGroup G] {g : G} :
    Additive.ofMul g ∈ Submodule.torsion ℤ (Additive G) ↔ g ∈ CommGroup.torsion G := by
  rw [← Submodule.mem_toAddSubgroup, Submodule.torsion_int, AddCommGroup.mem_torsion,
    isOfFinAddOrder_ofMul_iff, CommGroup.mem_torsion]

theorem Set.exists_unit_fundSystem (hS : S.Finite) :
    ∃ ε : Fin (NumberField.Units.rank K + Nat.card S) → ↥(S.unit K),
      ∀ x : ↥(S.unit K), ∃! e : Fin (NumberField.Units.rank K + Nat.card S) → ℤ,
        ∃ ζ ∈ CommGroup.torsion ↥(S.unit K), x = ζ * ∏ i, ε i ^ e i := by
  classical
  have hfin := S.unit_moduleFinite hS
  have hrank : finrank ℤ ((Additive ↥(S.unit K)) ⧸ Submodule.torsion ℤ (Additive ↥(S.unit K)))
      = NumberField.Units.rank K + Nat.card S := by
    rw [finrank_quotient_eq_of_le_torsion (le_refl _), S.unit_finrank_numberField hS]
  let b : Basis (Fin (NumberField.Units.rank K + Nat.card S)) ℤ
      ((Additive ↥(S.unit K)) ⧸ Submodule.torsion ℤ (Additive ↥(S.unit K))) :=
    Basis.reindex (Module.Free.chooseBasis ℤ _) (Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, hrank, Fintype.card_fin]))
  choose m hm using fun i => Submodule.mkQ_surjective
    (Submodule.torsion ℤ (Additive ↥(S.unit K))) (b i)
  have hzero : ∀ g : ↥(S.unit K), g ∈ CommGroup.torsion ↥(S.unit K) →
      (Submodule.torsion ℤ (Additive ↥(S.unit K))).mkQ (Additive.ofMul g) = 0 := fun g hg => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.ofMul_mem_torsion_int_iff.mpr hg
  refine ⟨fun i => Additive.toMul (m i), fun x => ?_⟩
  have hprod : ∀ e : Fin (NumberField.Units.rank K + Nat.card S) → ℤ,
      (Submodule.torsion ℤ (Additive ↥(S.unit K))).mkQ
        (Additive.ofMul (∏ i, (Additive.toMul (m i)) ^ e i)) = ∑ i, e i • b i := by
    intro e
    rw [ofMul_prod, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [ofMul_zpow, map_zsmul, ofMul_toMul, hm]
  refine ⟨b.repr ((Submodule.torsion ℤ (Additive ↥(S.unit K))).mkQ (Additive.ofMul x)), ?_, ?_⟩
  · refine ⟨x * (∏ i, (Additive.toMul (m i)) ^
      (b.repr ((Submodule.torsion ℤ (Additive ↥(S.unit K))).mkQ (Additive.ofMul x)) i))⁻¹, ?_, ?_⟩
    · rw [← Submodule.ofMul_mem_torsion_int_iff, ofMul_mul, ofMul_inv,
        ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_add, map_neg, hprod,
        b.sum_repr, add_neg_cancel]
    · rw [inv_mul_cancel_right]
  · rintro e ⟨ζ, hζ, hx⟩
    have key : (Submodule.torsion ℤ (Additive ↥(S.unit K))).mkQ (Additive.ofMul x)
        = ∑ i, e i • b i := by
      rw [hx, ofMul_mul, map_add, hprod, hzero ζ hζ, zero_add]
    rw [key, b.repr_sum_self]

theorem Set.exists_unit_fundSystem' (hS : S.Finite) :
    ∃ ε : Fin (NumberField.Units.rank K + Nat.card S) → ↥(S.unit K),
      ∀ x : ↥(S.unit K),
        ∃! ζe : CommGroup.torsion ↥(S.unit K) ×
            (Fin (NumberField.Units.rank K + Nat.card S) → ℤ),
          x = (ζe.1 : ↥(S.unit K)) * ∏ i, ε i ^ ζe.2 i := by
  obtain ⟨ε, hε⟩ := S.exists_unit_fundSystem hS
  refine ⟨ε, fun x => ?_⟩
  obtain ⟨e, ⟨ζ, hζ, hx⟩, huniq⟩ := hε x
  refine ⟨⟨⟨ζ, hζ⟩, e⟩, hx, ?_⟩
  rintro ⟨⟨ζ', hζ'⟩, e'⟩ hx'
  have he' : e' = e := huniq e' ⟨ζ', hζ', hx'⟩
  subst he'
  have hzz : (ζ' : ↥(S.unit K)) = ζ := mul_right_cancel (hx'.symm.trans hx)
  simp [hzz]

section Examples

variable {K : Type*} [Field K] [NumberField K]

example :
    finrank ℤ (Additive ↥((∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K))
      = NumberField.Units.rank K := by
  rw [Set.unit_finrank_numberField _ Set.finite_empty]
  simp

example (x : ↥((∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    ∃ u : (𝓞 K)ˣ, (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unitOfUnits u = x := by
  obtain ⟨u, hu⟩ := Set.mem_unit_empty_iff.mp x.2
  exact ⟨u, Subtype.ext (Units.ext hu)⟩

example (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (hS : S.Finite)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    finrank ℤ (Additive ↥((insert v S).unit K))
      = finrank ℤ (Additive ↥(S.unit K)) + 1 := by
  rw [Set.unit_finrank_numberField _ (hS.insert v), Set.unit_finrank_numberField _ hS,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hv hS, add_assoc]

example (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (hS : S.Finite) :
    Group.FG ↥(S.unit K) := S.unit_fg hS

end Examples

end Scope5
