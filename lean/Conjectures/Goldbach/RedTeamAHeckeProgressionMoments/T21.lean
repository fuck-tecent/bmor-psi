import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.MonicSpan
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T20

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.FieldTheory.FunctionField.Differential.Weil
section
section
namespace TauCeti
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
noncomputable def weilDifferentialFiltration (D : Divisor k F) :
    Submodule k (Module.Dual k ↥(repartitionSpace k F)) :=
  (submoduleOfAdeleFiltrationSupDiagonalRepartitions D).dualAnnihilator
theorem weilDifferentialFiltration_eq_dualAnnihilator (D : Divisor k F) :
    weilDifferentialFiltration D =
      (submoduleOfAdeleFiltrationSupDiagonalRepartitions D).dualAnnihilator := by
  rfl
theorem mem_weilDifferentialFiltration_iff {D : Divisor k F}
    {ω : Module.Dual k ↥(repartitionSpace k F)} :
    ω ∈ weilDifferentialFiltration D ↔
      ∀ a ∈ submoduleOfAdeleFiltrationSupDiagonalRepartitions D, ω a = 0 :=
  Submodule.mem_dualAnnihilator ω
theorem weilDifferentialFiltration_apply_eq_zero_of_mem_adeleFiltration {D : Divisor k F}
    {ω : Module.Dual k ↥(repartitionSpace k F)} (hω : ω ∈ weilDifferentialFiltration D)
    (a : ↥(repartitionSpace k F)) (ha : (a : Place k F → F) ∈ adeleFiltration D) : ω a = 0 :=
  mem_weilDifferentialFiltration_iff.mp hω a
    (mem_submoduleOfAdeleFiltrationSupDiagonalRepartitions_iff.mpr (Submodule.mem_sup_left ha))
theorem weilDifferentialFiltration_apply_eq_zero_of_mem_diagonalRepartitions {D : Divisor k F}
    {ω : Module.Dual k ↥(repartitionSpace k F)} (hω : ω ∈ weilDifferentialFiltration D)
    (a : ↥(repartitionSpace k F)) (ha : (a : Place k F → F) ∈ diagonalRepartitions k F) :
    ω a = 0 :=
  mem_weilDifferentialFiltration_iff.mp hω a
    (mem_submoduleOfAdeleFiltrationSupDiagonalRepartitions_iff.mpr (Submodule.mem_sup_right ha))
theorem mem_weilDifferentialFiltration_of_apply_eq_zero {D : Divisor k F}
    {ω : Module.Dual k ↥(repartitionSpace k F)}
    (h₁ : ∀ a : ↥(repartitionSpace k F), (a : Place k F → F) ∈ adeleFiltration D → ω a = 0)
    (h₂ : ∀ a : ↥(repartitionSpace k F), (a : Place k F → F) ∈ diagonalRepartitions k F →
      ω a = 0) :
    ω ∈ weilDifferentialFiltration D := by
  refine mem_weilDifferentialFiltration_iff.mpr fun a ha ↦ ?_
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp
    (mem_submoduleOfAdeleFiltrationSupDiagonalRepartitions_iff.mp ha)
  have hxA : x ∈ repartitionSpace k F := adeleFiltration_le_repartitionSpace D hx
  have hyA : y ∈ repartitionSpace k F := by
    have : (a : Place k F → F) - x ∈ repartitionSpace k F :=
      (repartitionSpace k F).sub_mem a.2 hxA
    rwa [← hxy, add_sub_cancel_left] at this
  have hsplit : a = ⟨x, hxA⟩ + ⟨y, hyA⟩ := Subtype.ext hxy.symm
  rw [hsplit, map_add, h₁ ⟨x, hxA⟩ hx, h₂ ⟨y, hyA⟩ hy, add_zero]
theorem weilDifferentialFiltration_antitone :
    Antitone (weilDifferentialFiltration : Divisor k F →
      Submodule k (Module.Dual k ↥(repartitionSpace k F))) := fun _ _ h ↦
  Submodule.dualAnnihilator_anti (submoduleOfAdeleFiltrationSupDiagonalRepartitions_mono h)
@[simp]
theorem weilDifferentialFiltration_sup (D E : Divisor k F) :
    weilDifferentialFiltration (D ⊔ E) =
      weilDifferentialFiltration D ⊓ weilDifferentialFiltration E := by
  have hsub : submoduleOfAdeleFiltrationSupDiagonalRepartitions (D ⊔ E) =
      submoduleOfAdeleFiltrationSupDiagonalRepartitions D ⊔
        submoduleOfAdeleFiltrationSupDiagonalRepartitions E := by
    have htrace (X : Submodule k (Place k F → F))
        (hX : X ≤ repartitionSpace k F) :
        (X ⊔ diagonalRepartitions k F).submoduleOf (repartitionSpace k F) =
          X.submoduleOf (repartitionSpace k F) ⊔
            (diagonalRepartitions k F).submoduleOf (repartitionSpace k F) := by
      apply Submodule.map_injective_of_injective (repartitionSpace k F).subtype_injective
      simp only [Submodule.submoduleOf, Submodule.map_comap_eq, Submodule.map_sup,
        Submodule.range_subtype]
      rw [inf_comm (repartitionSpace k F) (X ⊔ diagonalRepartitions k F),
        inf_comm (repartitionSpace k F) X,
        inf_comm (repartitionSpace k F) (diagonalRepartitions k F),
        sup_inf_assoc_of_le _ hX, inf_eq_left.mpr hX]
    rw [submoduleOfAdeleFiltrationSupDiagonalRepartitions_eq_submoduleOf,
      submoduleOfAdeleFiltrationSupDiagonalRepartitions_eq_submoduleOf,
      submoduleOfAdeleFiltrationSupDiagonalRepartitions_eq_submoduleOf,
      TauCeti.adeleFiltration_sup]
    rw [htrace (adeleFiltration D ⊔ adeleFiltration E)
        (sup_le (adeleFiltration_le_repartitionSpace D)
          (adeleFiltration_le_repartitionSpace E)),
      Submodule.submoduleOf_sup_of_le (adeleFiltration_le_repartitionSpace D)
        (adeleFiltration_le_repartitionSpace E),
      htrace (adeleFiltration D) (adeleFiltration_le_repartitionSpace D),
      htrace (adeleFiltration E) (adeleFiltration_le_repartitionSpace E)]
    ac_rfl
  rw [weilDifferentialFiltration_eq_dualAnnihilator,
    weilDifferentialFiltration_eq_dualAnnihilator,
    weilDifferentialFiltration_eq_dualAnnihilator, hsub, Submodule.dualAnnihilator_sup_eq]
theorem weilDifferentialFiltration_eq_bot_iff (hF : IsFunctionField k F) (D : Divisor k F) :
    weilDifferentialFiltration D = ⊥ ↔
      adeleFiltration D ⊔ diagonalRepartitions k F = repartitionSpace k F := by
  rw [weilDifferentialFiltration_eq_dualAnnihilator, Submodule.dualAnnihilator_eq_bot_iff,
    submoduleOfAdeleFiltrationSupDiagonalRepartitions_eq_submoduleOf,
    Submodule.submoduleOf_eq_top]
  exact ⟨fun h ↦ le_antisymm (adeleFiltration_sup_diagonalRepartitions_le hF D) h, fun h ↦ h.ge⟩
variable (k F) in
noncomputable def weilDifferentialSpace : Submodule k (Module.Dual k ↥(repartitionSpace k F)) :=
  ⨆ D : Divisor k F, weilDifferentialFiltration D
theorem weilDifferentialFiltration_le_weilDifferentialSpace (D : Divisor k F) :
    weilDifferentialFiltration D ≤ weilDifferentialSpace k F :=
  le_iSup (fun D : Divisor k F ↦ weilDifferentialFiltration D) D
theorem directed_weilDifferentialFiltration :
    Directed (· ≤ ·) (weilDifferentialFiltration : Divisor k F →
      Submodule k (Module.Dual k ↥(repartitionSpace k F))) :=
  weilDifferentialFiltration_antitone.directed_le
theorem mem_weilDifferentialSpace_iff {ω : Module.Dual k ↥(repartitionSpace k F)} :
    ω ∈ weilDifferentialSpace k F ↔ ∃ D : Divisor k F, ω ∈ weilDifferentialFiltration D :=
  Submodule.mem_iSup_of_directed _ directed_weilDifferentialFiltration
noncomputable def repartitionDualMul (hF : IsFunctionField k F) :
    F →ₐ[k] Module.End k (Module.Dual k ↥(repartitionSpace k F)) where
  toFun f := (repartitionMul hF f).dualMap
  map_one' := LinearMap.ext fun ω ↦ LinearMap.ext fun a ↦ by simp
  map_mul' f g := LinearMap.ext fun ω ↦ LinearMap.ext fun a ↦ by
    simp [mul_comm f g]
  map_zero' := LinearMap.ext fun ω ↦ LinearMap.ext fun a ↦ by simp
  map_add' f g := LinearMap.ext fun ω ↦ LinearMap.ext fun a ↦ by simp
  commutes' c := LinearMap.ext fun ω ↦ LinearMap.ext fun a ↦ by simp [map_smul]
@[simp]
theorem repartitionDualMul_apply_apply (hF : IsFunctionField k F) (f : F)
    (ω : Module.Dual k ↥(repartitionSpace k F)) (a : ↥(repartitionSpace k F)) :
    repartitionDualMul hF f ω a = ω (repartitionMul hF f a) :=
  (rfl)
theorem repartitionDualMul_repartitionDualMul (hF : IsFunctionField k F) (f g : F)
    (ω : Module.Dual k ↥(repartitionSpace k F)) :
    repartitionDualMul hF f (repartitionDualMul hF g ω) = repartitionDualMul hF (f * g) ω := by
  rw [map_mul]
  rfl
@[simp]
theorem repartitionDualMul_inv_repartitionDualMul (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0)
    (ω : Module.Dual k ↥(repartitionSpace k F)) :
    repartitionDualMul hF x⁻¹ (repartitionDualMul hF x ω) = ω := by
  change (repartitionDualMul hF x⁻¹ * repartitionDualMul hF x) ω = ω
  rw [← map_mul, inv_mul_cancel₀ hx, map_one]
  rfl
noncomputable def repartitionDualMulRight (hF : IsFunctionField k F)
    (ω : Module.Dual k ↥(repartitionSpace k F)) :
    F →ₗ[k] Module.Dual k ↥(repartitionSpace k F) :=
  (repartitionDualMul hF).toLinearMap.flip ω
@[simp]
theorem repartitionDualMulRight_apply (hF : IsFunctionField k F)
    (ω : Module.Dual k ↥(repartitionSpace k F)) (x : F) :
    repartitionDualMulRight hF ω x = repartitionDualMul hF x ω :=
  (rfl)
theorem repartitionDualMulRight_injective (hF : IsFunctionField k F)
    {ω : Module.Dual k ↥(repartitionSpace k F)} (hω : ω ≠ 0) :
    Function.Injective (repartitionDualMulRight hF ω) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  obtain ⟨z, rfl⟩ : ∃ z : Fˣ, (z : F) = x := ⟨Units.mk0 x hx0, rfl⟩
  refine hω ?_
  rw [← repartitionDualMul_inv_repartitionDualMul hF (Units.ne_zero z) ω,
    ← repartitionDualMulRight_apply hF ω (z : F), hx, map_zero]
theorem repartitionDualMul_ne_zero (hF : IsFunctionField k F) {z : F} (hz : z ≠ 0)
    {ω : Module.Dual k ↥(repartitionSpace k F)} (hω : ω ≠ 0) :
    repartitionDualMul hF z ω ≠ 0 := fun h ↦ hz <|
  (injective_iff_map_eq_zero _).mp (repartitionDualMulRight_injective hF hω) z
    (by rw [repartitionDualMulRight_apply, h])
theorem linearIndependent_repartitionDualMul_pow (hF : IsFunctionField k F) {x : F}
    (hx : Transcendental k x) {ω : Module.Dual k ↥(repartitionSpace k F)} (hω : ω ≠ 0) :
    LinearIndependent k fun n : ℕ ↦ repartitionDualMul hF (x ^ n) ω :=
  hx.linearIndependent_pow.map' (repartitionDualMulRight hF ω)
    (LinearMap.ker_eq_bot.mpr (repartitionDualMulRight_injective hF hω))
theorem repartitionDualMul_mem_weilDifferentialFiltration_iff (hF : IsFunctionField k F) (z : Fˣ)
    {D : Divisor k F} {ω : Module.Dual k ↥(repartitionSpace k F)} :
    repartitionDualMul hF (z : F) ω ∈ weilDifferentialFiltration (D + Divisor.principal hF z) ↔
      ω ∈ weilDifferentialFiltration D := by
  have key : ∀ (y : Fˣ) (E : Divisor k F) (η : Module.Dual k ↥(repartitionSpace k F)),
      η ∈ weilDifferentialFiltration E →
      repartitionDualMul hF (y : F) η ∈
        weilDifferentialFiltration (E + Divisor.principal hF y) := by
    refine fun y E η hη ↦ mem_weilDifferentialFiltration_of_apply_eq_zero
      (fun a ha ↦ ?_) (fun a ha ↦ ?_)
    · rw [repartitionDualMul_apply_apply]
      refine weilDifferentialFiltration_apply_eq_zero_of_mem_adeleFiltration hη _ ?_
      rw [coe_repartitionMul_apply]
      exact (smul_mem_adeleFiltration_iff hF y E _).mpr ha
    · rw [repartitionDualMul_apply_apply]
      refine weilDifferentialFiltration_apply_eq_zero_of_mem_diagonalRepartitions hη _ ?_
      rw [coe_repartitionMul_apply]
      exact smul_mem_diagonalRepartitions (y : F) ha
  refine ⟨fun h ↦ ?_, key z D ω⟩
  have hzz : repartitionDualMul hF ((z⁻¹ : Fˣ) : F) (repartitionDualMul hF (z : F) ω) = ω := by
    simp
  have hD : D + Divisor.principal hF z + Divisor.principal hF z⁻¹ = D := by
    rw [Divisor.principal_inv, add_neg_cancel_right]
  have h' := key z⁻¹ _ _ h
  rwa [hzz, hD] at h'
theorem repartitionDualMul_mem_weilDifferentialSpace (hF : IsFunctionField k F) (f : F)
    {ω : Module.Dual k ↥(repartitionSpace k F)} (hω : ω ∈ weilDifferentialSpace k F) :
    repartitionDualMul hF f ω ∈ weilDifferentialSpace k F := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · obtain ⟨D, hD⟩ := mem_weilDifferentialSpace_iff.mp hω
    exact weilDifferentialFiltration_le_weilDifferentialSpace _
      ((repartitionDualMul_mem_weilDifferentialFiltration_iff hF (Units.mk0 f hf)).mpr hD)
noncomputable def weilDifferentialSpaceMul (hF : IsFunctionField k F) :
    F →ₐ[k] Module.End k ↥(weilDifferentialSpace k F) where
  toFun f := LinearMap.restrict (repartitionDualMul hF f)
    fun _ hω ↦ repartitionDualMul_mem_weilDifferentialSpace hF f hω
  map_one' := LinearMap.ext fun ω ↦ Subtype.ext (by simp)
  map_mul' f g := LinearMap.ext fun ω ↦ Subtype.ext (by simp)
  map_zero' := LinearMap.ext fun ω ↦ Subtype.ext (by simp)
  map_add' f g := LinearMap.ext fun ω ↦ Subtype.ext (by simp)
  commutes' c := LinearMap.ext fun ω ↦ Subtype.ext (by simp)
@[simp]
theorem coe_weilDifferentialSpaceMul_apply (hF : IsFunctionField k F) (f : F)
    (ω : ↥(weilDifferentialSpace k F)) :
    ((weilDifferentialSpaceMul hF f ω : ↥(weilDifferentialSpace k F)) :
      Module.Dual k ↥(repartitionSpace k F)) = repartitionDualMul hF f ω :=
  (rfl)
noncomputable abbrev weilDifferentialSpaceModule (hF : IsFunctionField k F) :
    Module F ↥(weilDifferentialSpace k F) :=
  Module.compHom _ (weilDifferentialSpaceMul hF).toRingHom
theorem coe_weilDifferentialSpaceModule_smul (hF : IsFunctionField k F) (f : F)
    (ω : ↥(weilDifferentialSpace k F)) :
    letI := weilDifferentialSpaceModule hF
    ((f • ω : ↥(weilDifferentialSpace k F)) :
      Module.Dual k ↥(repartitionSpace k F)) = repartitionDualMul hF f ω :=
  (rfl)
theorem isScalarTower_weilDifferentialSpace (hF : IsFunctionField k F) :
    letI := weilDifferentialSpaceModule hF
    IsScalarTower k F ↥(weilDifferentialSpace k F) := by
  let := weilDifferentialSpaceModule hF
  refine ⟨fun c f ω ↦ Subtype.ext ?_⟩
  rw [coe_weilDifferentialSpaceModule_smul, Submodule.coe_smul,
    coe_weilDifferentialSpaceModule_smul, map_smul, LinearMap.smul_apply]
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Repartition.Cokernel
section
section
namespace TauCeti
open AlgebraicGeometry
variable {k F : Type*} [Field k] [Field F] [Algebra k F] {D E : Divisor k F}
noncomputable def riemannRochSpaceToInfSupDiagonalQuotient (D E : Divisor k F) :
    ↥(riemannRochSpace E) →ₗ[k]
      ↥(adeleFiltration E ⊓ (adeleFiltration D ⊔ diagonalRepartitions k F)) ⧸
        (adeleFiltration D).submoduleOf
          (adeleFiltration E ⊓ (adeleFiltration D ⊔ diagonalRepartitions k F)) :=
  ((adeleFiltration D).submoduleOf
      (adeleFiltration E ⊓ (adeleFiltration D ⊔ diagonalRepartitions k F))).mkQ ∘ₗ
    LinearMap.codRestrict _
      ((Pi.constAlgHom k (Place k F) F).toLinearMap ∘ₗ (riemannRochSpace E).subtype)
      fun f ↦ const_mem_adeleFiltration_inf_sup_diagonalRepartitions D f.2
@[simp]
theorem riemannRochSpaceToInfSupDiagonalQuotient_apply (D E : Divisor k F)
    (f : ↥(riemannRochSpace E)) :
    riemannRochSpaceToInfSupDiagonalQuotient D E f =
      Submodule.Quotient.mk ⟨Function.const (Place k F) (f : F),
        const_mem_adeleFiltration_inf_sup_diagonalRepartitions D f.2⟩ := (rfl)
theorem riemannRochSpaceToInfSupDiagonalQuotient_surjective (h : D ≤ E) :
    Function.Surjective (riemannRochSpaceToInfSupDiagonalQuotient (k := k) D E) := by
  intro x
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have ha : (a : Place k F → F) ∈
      adeleFiltration D ⊔ (diagonalRepartitions k F ⊓ adeleFiltration E) := by
    rw [diagonalRepartitions_inf_adeleFiltration,
      ← adeleFiltration_inf_sup_diagonalRepartitions h]
    exact a.2
  obtain ⟨b, hb, c, ⟨hcd, hce⟩, hbc⟩ := Submodule.mem_sup.mp ha
  obtain ⟨f, rfl⟩ := mem_diagonalRepartitions_iff.mp hcd
  have hf : f ∈ riemannRochSpace E := const_mem_adeleFiltration_iff.mp hce
  have hval : Function.const (Place k F) f - (a : Place k F → F) = -b := by
    rw [← hbc]
    abel
  refine ⟨⟨f, hf⟩, ?_⟩
  rw [riemannRochSpaceToInfSupDiagonalQuotient_apply, Submodule.Quotient.eq]
  simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
    Submodule.coe_sub, hval]
  exact neg_mem hb
theorem ker_riemannRochSpaceToInfSupDiagonalQuotient (D E : Divisor k F) :
    LinearMap.ker (riemannRochSpaceToInfSupDiagonalQuotient (k := k) D E) =
      (riemannRochSpace D).submoduleOf (riemannRochSpace E) := by
  ext f
  rw [LinearMap.mem_ker, riemannRochSpaceToInfSupDiagonalQuotient_apply,
    Submodule.Quotient.mk_eq_zero]
  simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
    const_mem_adeleFiltration_iff]
noncomputable def riemannRochQuotientEquivInfSupDiagonalQuotient (h : D ≤ E) :
    (↥(riemannRochSpace E) ⧸ (riemannRochSpace D).submoduleOf (riemannRochSpace E)) ≃ₗ[k]
      ↥(adeleFiltration E ⊓ (adeleFiltration D ⊔ diagonalRepartitions k F)) ⧸
        (adeleFiltration D).submoduleOf
          (adeleFiltration E ⊓ (adeleFiltration D ⊔ diagonalRepartitions k F)) :=
  (Submodule.quotEquivOfEq _ _ (ker_riemannRochSpaceToInfSupDiagonalQuotient D E).symm).trans
    ((riemannRochSpaceToInfSupDiagonalQuotient D E).quotKerEquivOfSurjective
      (riemannRochSpaceToInfSupDiagonalQuotient_surjective h))
@[simp]
theorem riemannRochQuotientEquivInfSupDiagonalQuotient_apply_mk (h : D ≤ E)
    (f : ↥(riemannRochSpace E)) :
    riemannRochQuotientEquivInfSupDiagonalQuotient h (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk ⟨Function.const (Place k F) (f : F),
        const_mem_adeleFiltration_inf_sup_diagonalRepartitions D f.2⟩ := (rfl)
theorem rank_quotient_adeleFiltration_eq_add (h : D ≤ E) :
    Module.rank k (↥(adeleFiltration E) ⧸ (adeleFiltration D).submoduleOf (adeleFiltration E)) =
      Module.rank k
          (↥(riemannRochSpace E) ⧸ (riemannRochSpace D).submoduleOf (riemannRochSpace E)) +
        Module.rank k (↥(adeleFiltration E ⊔ diagonalRepartitions k F) ⧸
          (adeleFiltration D ⊔ diagonalRepartitions k F).submoduleOf
            (adeleFiltration E ⊔ diagonalRepartitions k F)) := by
  have hpq : adeleFiltration D ≤
      adeleFiltration E ⊓ (adeleFiltration D ⊔ diagonalRepartitions k F) :=
    le_inf (adeleFiltration_mono h) le_sup_left
  have hsup : adeleFiltration E ⊔ (adeleFiltration D ⊔ diagonalRepartitions k F) =
      adeleFiltration E ⊔ diagonalRepartitions k F := by
    rw [← sup_assoc, sup_eq_left.mpr (adeleFiltration_mono h)]
  have hiso : Module.rank k (↥(adeleFiltration E) ⧸
        (adeleFiltration E ⊓ (adeleFiltration D ⊔ diagonalRepartitions k F)).submoduleOf
          (adeleFiltration E)) =
      Module.rank k (↥(adeleFiltration E ⊔ diagonalRepartitions k F) ⧸
        (adeleFiltration D ⊔ diagonalRepartitions k F).submoduleOf
          (adeleFiltration E ⊔ diagonalRepartitions k F)) := by
    rw [← hsup]
    simp only [Submodule.submoduleOf, Submodule.comap_inf]
    exact (LinearMap.quotientInfEquivSupQuotient (adeleFiltration E)
      (adeleFiltration D ⊔ diagonalRepartitions k F)).rank_eq
  rw [rank_quotient_submoduleOf_tower hpq inf_le_left,
    (riemannRochQuotientEquivInfSupDiagonalQuotient h).rank_eq, hiso]
theorem rank_quotient_adeleFiltration_add_dim (hF : IsFunctionField k F) (h : D ≤ E) :
    Module.rank k (↥(adeleFiltration E) ⧸ (adeleFiltration D).submoduleOf (adeleFiltration E)) +
        (Divisor.dim D : Cardinal) =
      Module.rank k (↥(adeleFiltration E ⊔ diagonalRepartitions k F) ⧸
          (adeleFiltration D ⊔ diagonalRepartitions k F).submoduleOf
            (adeleFiltration E ⊔ diagonalRepartitions k F)) + (Divisor.dim E : Cardinal) := by
  rw [rank_quotient_adeleFiltration_eq_add h, add_right_comm,
    rank_quotient_riemannRochSpace_add_dim hF h, add_comm]
theorem finiteDimensional_quotient_adeleFiltration_sup_diagonalRepartitions_iff
    (hF : IsFunctionField k F) (h : D ≤ E) :
    FiniteDimensional k (↥(adeleFiltration E ⊔ diagonalRepartitions k F) ⧸
        (adeleFiltration D ⊔ diagonalRepartitions k F).submoduleOf
          (adeleFiltration E ⊔ diagonalRepartitions k F)) ↔
      FiniteDimensional k
        (↥(adeleFiltration E) ⧸ (adeleFiltration D).submoduleOf (adeleFiltration E)) := by
  have hfinE := finiteDimensional_riemannRochSpace hF E
  have hL : Module.rank k
      (↥(riemannRochSpace E) ⧸ (riemannRochSpace D).submoduleOf (riemannRochSpace E)) <
        Cardinal.aleph0 :=
    Module.rank_lt_aleph0_iff.mpr inferInstance
  have hrank := rank_quotient_adeleFiltration_eq_add h
  constructor
  · intro hfin
    refine Module.rank_lt_aleph0_iff.mp ?_
    rw [hrank]
    exact Cardinal.add_lt_aleph0 hL (Module.rank_lt_aleph0_iff.mpr hfin)
  · intro hfin
    refine Module.rank_lt_aleph0_iff.mp ?_
    have hlt := Module.rank_lt_aleph0_iff.mpr hfin
    rw [hrank] at hlt
    exact lt_of_le_of_lt le_add_self hlt
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Repartition.Quotient
section
section
open scoped WithZero
namespace TauCeti
open AlgebraicGeometry
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
noncomputable abbrev localFiltrationQuotient (D E : Divisor k F) (P : Place k F) : Type _ :=
  ↥(P.filtration (-E.coeff P)) ⧸
    (P.filtration (-D.coeff P)).submoduleOf (P.filtration (-E.coeff P))
noncomputable def adeleFiltrationEval (E : Divisor k F) (P : Place k F) :
    adeleFiltration E →ₗ[k] P.filtration (-E.coeff P) :=
  LinearMap.codRestrict _ ((LinearMap.proj P).comp (adeleFiltration E).subtype) fun a ↦ by
    rw [Place.mem_filtration_iff, neg_neg]
    exact mem_adeleFiltration_iff.mp a.2 P
@[simp]
theorem coe_adeleFiltrationEval (E : Divisor k F) (P : Place k F) (a : adeleFiltration E) :
    (adeleFiltrationEval E P a : F) = (a : Place k F → F) P :=
  (rfl)
noncomputable def adeleFiltrationLocalMap (D E : Divisor k F) (P : Place k F) :
    adeleFiltration E →ₗ[k] localFiltrationQuotient D E P :=
  ((P.filtration (-D.coeff P)).submoduleOf (P.filtration (-E.coeff P))).mkQ.comp
    (adeleFiltrationEval E P)
@[simp]
theorem adeleFiltrationLocalMap_apply (D E : Divisor k F) (P : Place k F)
    (a : adeleFiltration E) :
    adeleFiltrationLocalMap D E P a = Submodule.Quotient.mk (adeleFiltrationEval E P a) :=
  (rfl)
theorem adeleFiltrationLocalMap_eq_zero_iff (D E : Divisor k F) (P : Place k F)
    (a : adeleFiltration E) :
    adeleFiltrationLocalMap D E P a = 0 ↔
      P.valuation ((a : Place k F → F) P) ≤ WithZero.exp (D.coeff P) := by
  rw [adeleFiltrationLocalMap_apply, Submodule.Quotient.mk_eq_zero,
    show (adeleFiltrationEval E P a ∈
        (P.filtration (-D.coeff P)).submoduleOf (P.filtration (-E.coeff P))) ↔
      ((a : Place k F → F) P ∈ P.filtration (-D.coeff P)) from Submodule.mem_comap,
    Place.mem_filtration_iff, neg_neg]
theorem ker_adeleFiltrationLocalMap {D E : Divisor k F} {P : Place k F}
    (hoff : ∀ Q, Q ≠ P → D.coeff Q = E.coeff Q) :
    LinearMap.ker (adeleFiltrationLocalMap D E P) =
      (adeleFiltration D).submoduleOf (adeleFiltration E) := by
  ext a
  rw [LinearMap.mem_ker, adeleFiltrationLocalMap_eq_zero_iff,
    show (a ∈ (adeleFiltration D).submoduleOf (adeleFiltration E)) ↔
      ((a : Place k F → F) ∈ adeleFiltration D) from Submodule.mem_comap,
    mem_adeleFiltration_iff]
  refine ⟨fun h Q ↦ ?_, fun h ↦ h P⟩
  rcases eq_or_ne Q P with rfl | hQ
  · exact h
  · rw [hoff Q hQ]
    exact mem_adeleFiltration_iff.mp a.2 Q
theorem adeleFiltrationLocalMap_surjective (D E : Divisor k F) (P : Place k F) :
    Function.Surjective (adeleFiltrationLocalMap D E P) := by
  classical
  intro y
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine ⟨⟨fun Q ↦ if Q = P then (z : F) else 0,
    mem_adeleFiltration_iff.mpr fun Q ↦ ?_⟩, ?_⟩
  · rcases eq_or_ne Q P with rfl | hQ
    · rw [ite_eq_left (rfl : Q = Q)]
      simpa only [Place.mem_filtration_iff, neg_neg] using z.2
    · simp [ite_eq_right hQ]
  · rw [adeleFiltrationLocalMap_apply]
    exact congrArg _ (Subtype.ext (ite_eq_left rfl))
noncomputable def adeleFiltrationQuotientEquiv {D E : Divisor k F} {P : Place k F}
    (hoff : ∀ Q, Q ≠ P → D.coeff Q = E.coeff Q) :
    (↥(adeleFiltration E) ⧸ (adeleFiltration D).submoduleOf (adeleFiltration E)) ≃ₗ[k]
      localFiltrationQuotient D E P :=
  (Submodule.quotEquivOfEq _ _ (ker_adeleFiltrationLocalMap hoff).symm).trans
    ((adeleFiltrationLocalMap D E P).quotKerEquivOfSurjective
      (adeleFiltrationLocalMap_surjective D E P))
@[simp]
theorem adeleFiltrationQuotientEquiv_mk {D E : Divisor k F} {P : Place k F}
    (hoff : ∀ Q, Q ≠ P → D.coeff Q = E.coeff Q) (a : adeleFiltration E) :
    adeleFiltrationQuotientEquiv hoff (Submodule.Quotient.mk a) =
      adeleFiltrationLocalMap D E P a := by
  simp only [adeleFiltrationQuotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
noncomputable def adeleFiltrationLocalMapPi (D E : Divisor k F) (s : Finset (Place k F)) :
    adeleFiltration E →ₗ[k] ∀ P : ↥s, localFiltrationQuotient D E ↑P :=
  LinearMap.pi fun P ↦ adeleFiltrationLocalMap D E ↑P
@[simp]
theorem adeleFiltrationLocalMapPi_apply (D E : Divisor k F) (s : Finset (Place k F))
    (a : adeleFiltration E) (P : ↥s) :
    adeleFiltrationLocalMapPi D E s a P = adeleFiltrationLocalMap D E ↑P a :=
  LinearMap.pi_apply _ _ _
theorem ker_adeleFiltrationLocalMapPi {D E : Divisor k F} {s : Finset (Place k F)}
    (hs : (E - D).support ⊆ s) :
    LinearMap.ker (adeleFiltrationLocalMapPi D E s) =
      (adeleFiltration D).submoduleOf (adeleFiltration E) := by
  ext a
  rw [LinearMap.mem_ker, funext_iff,
    show (a ∈ (adeleFiltration D).submoduleOf (adeleFiltration E)) ↔
      ((a : Place k F → F) ∈ adeleFiltration D) from Submodule.mem_comap,
    mem_adeleFiltration_iff]
  simp only [adeleFiltrationLocalMapPi_apply, Pi.zero_apply, adeleFiltrationLocalMap_eq_zero_iff,
    Subtype.forall]
  refine ⟨fun h Q ↦ ?_, fun h Q _ ↦ h Q⟩
  by_cases hQ : Q ∈ s
  · exact h Q hQ
  · have hQD : D.coeff Q = E.coeff Q := by
      have h0 : (E - D).coeff Q = 0 := by
        by_contra h0
        exact hQ (hs (WeilDivisor.mem_support_iff.mpr h0))
      rw [WeilDivisor.coeff_sub] at h0
      omega
    rw [hQD]
    exact mem_adeleFiltration_iff.mp a.2 Q
theorem adeleFiltrationLocalMapPi_surjective (D E : Divisor k F) (s : Finset (Place k F)) :
    Function.Surjective (adeleFiltrationLocalMapPi D E s) := by
  classical
  intro y
  choose z hz using fun P : ↥s ↦ Submodule.Quotient.mk_surjective _ (y P)
  refine ⟨⟨fun Q ↦ if h : Q ∈ s then (z ⟨Q, h⟩ : F) else 0,
    mem_adeleFiltration_iff.mpr fun Q ↦ ?_⟩, funext fun P ↦ ?_⟩
  · rcases em (Q ∈ s) with h | h
    · rw [dite_eq_left h]
      simpa only [Place.mem_filtration_iff, neg_neg] using (z ⟨Q, h⟩).2
    · simp [dite_eq_right h]
  · rw [adeleFiltrationLocalMapPi_apply, adeleFiltrationLocalMap_apply, ← hz P]
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_adeleFiltrationEval]
    exact dite_eq_left P.2
noncomputable def adeleFiltrationQuotientLocalMapPi (D E : Divisor k F)
    (s : Finset (Place k F)) :
    (↥(adeleFiltration E) ⧸ (adeleFiltration D).submoduleOf (adeleFiltration E)) →ₗ[k]
      ∀ P : ↥s, localFiltrationQuotient D E ↑P :=
  LinearMap.pi fun P ↦
    Submodule.liftQ ((adeleFiltration D).submoduleOf (adeleFiltration E))
      (adeleFiltrationLocalMap D E ↑P) fun a ha ↦ by
        rw [LinearMap.mem_ker, adeleFiltrationLocalMap_eq_zero_iff]
        exact mem_adeleFiltration_iff.mp (Submodule.mem_comap.mp ha) ↑P
@[simp]
theorem adeleFiltrationQuotientLocalMapPi_mk (D E : Divisor k F) (s : Finset (Place k F))
    (a : adeleFiltration E) (P : ↥s) :
    adeleFiltrationQuotientLocalMapPi D E s (Submodule.Quotient.mk a) P =
      adeleFiltrationLocalMap D E ↑P a := by
  simp only [adeleFiltrationQuotientLocalMapPi, LinearMap.pi_apply, Submodule.liftQ_apply]
theorem adeleFiltrationQuotientLocalMapPi_bijective {D E : Divisor k F} {s : Finset (Place k F)}
    (hs : (E - D).support ⊆ s) :
    Function.Bijective (adeleFiltrationQuotientLocalMapPi D E s) := by
  constructor
  · intro x y hxy
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [Submodule.Quotient.eq, ← ker_adeleFiltrationLocalMapPi hs, LinearMap.mem_ker]
    refine funext fun P ↦ ?_
    rw [map_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero, adeleFiltrationLocalMapPi_apply,
      adeleFiltrationLocalMapPi_apply, ← adeleFiltrationQuotientLocalMapPi_mk D E s a P,
      ← adeleFiltrationQuotientLocalMapPi_mk D E s b P, hxy]
  · intro y
    obtain ⟨a, ha⟩ := adeleFiltrationLocalMapPi_surjective D E s y
    exact ⟨Submodule.Quotient.mk a, funext fun P ↦ by
      rw [adeleFiltrationQuotientLocalMapPi_mk, ← adeleFiltrationLocalMapPi_apply, ha]⟩
noncomputable def adeleFiltrationQuotientEquivPi {D E : Divisor k F} {s : Finset (Place k F)}
    (hs : (E - D).support ⊆ s) :
    (↥(adeleFiltration E) ⧸ (adeleFiltration D).submoduleOf (adeleFiltration E)) ≃ₗ[k]
      ∀ P : ↥s, localFiltrationQuotient D E ↑P :=
  LinearEquiv.ofBijective (adeleFiltrationQuotientLocalMapPi D E s)
    (adeleFiltrationQuotientLocalMapPi_bijective hs)
@[simp]
theorem adeleFiltrationQuotientEquivPi_mk {D E : Divisor k F} {s : Finset (Place k F)}
    (hs : (E - D).support ⊆ s) (a : adeleFiltration E) (P : ↥s) :
    adeleFiltrationQuotientEquivPi hs (Submodule.Quotient.mk a) P =
      adeleFiltrationLocalMap D E ↑P a := by
  rw [adeleFiltrationQuotientEquivPi, LinearEquiv.ofBijective_apply,
    adeleFiltrationQuotientLocalMapPi_mk]
section Rank
variable (hF : IsFunctionField k F)
include hF
private lemma rank_quotient_adeleFiltration_of_eq_off {D E : Divisor k F} {P : Place k F}
    (hDE : D ≤ E) (hoff : ∀ Q, Q ≠ P → D.coeff Q = E.coeff Q) :
    Module.rank k
        (↥(adeleFiltration E) ⧸ (adeleFiltration D).submoduleOf (adeleFiltration E)) =
      ((Divisor.degree E - Divisor.degree D).toNat : Cardinal) := by
  have hres : FiniteDimensional k P.ResidueField := Place.finiteDimensional_residueField P hF
  have hfd : FiniteDimensional k (localFiltrationQuotient D E P) :=
    Place.finiteDimensional_quotient_filtration P _ _
  have hPE : D.coeff P ≤ E.coeff P := WeilDivisor.coeff_le_coeff hDE P
  have hsingle : E - D = Finsupp.single P (E.coeff P - D.coeff P) := by
    refine Finsupp.ext fun Q ↦ ?_
    rcases eq_or_ne Q P with rfl | hQ
    · simp [WeilDivisor.coeff]
    · have h0 : D Q = E Q := hoff Q hQ
      simp [Ne.symm hQ, h0]
  have hdeg : Divisor.degree E - Divisor.degree D = (E.coeff P - D.coeff P) * P.degree := by
    rw [← Divisor.degree_sub, hsingle, Divisor.degree_single]
  have hfr : (Module.finrank k (localFiltrationQuotient D E P) : ℤ) =
      Divisor.degree E - Divisor.degree D := by
    rw [hdeg, Place.finrank_quotient_filtration P (by omega : -E.coeff P ≤ -D.coeff P)]
    ring
  rw [(adeleFiltrationQuotientEquiv hoff).rank_eq, ← Module.finrank_eq_rank]
  congr 1
  omega
private lemma rank_quotient_adeleFiltration_aux :
    ∀ (n : ℕ) (D E : Divisor k F), D ≤ E → (E - D).support.card ≤ n →
      Module.rank k
          (↥(adeleFiltration E) ⧸ (adeleFiltration D).submoduleOf (adeleFiltration E)) =
        ((Divisor.degree E - Divisor.degree D).toNat : Cardinal) := by
  classical
  intro n
  induction n with
  | zero =>
    intro D E _ hcard
    obtain rfl : E = D :=
      sub_eq_zero.mp (Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)))
    simp [Submodule.submoduleOf_self]
  | succ n ih =>
    intro D E hDE hcard
    rcases eq_or_ne (E - D) 0 with hED | hED
    · obtain rfl : E = D := sub_eq_zero.mp hED
      simp [Submodule.submoduleOf_self]
    obtain ⟨P, hP⟩ : (E - D).support.Nonempty := Finsupp.support_nonempty_iff.mpr hED
    set D' : Divisor k F := D + Finsupp.single P (E.coeff P - D.coeff P) with hD'def
    have hoff : ∀ Q, Q ≠ P → D.coeff Q = D'.coeff Q := fun Q hQ ↦ by
      simp [hD'def, WeilDivisor.coeff, hQ]
    have hD'P : D'.coeff P = E.coeff P := by
      simp [hD'def, WeilDivisor.coeff]
    have hDD' : D ≤ D' := WeilDivisor.le_iff.mpr fun Q ↦ by
      rcases eq_or_ne Q P with rfl | hQ
      · rw [hD'P]
        exact WeilDivisor.coeff_le_coeff hDE Q
      · exact (hoff Q hQ).le
    have hD'E : D' ≤ E := WeilDivisor.le_iff.mpr fun Q ↦ by
      rcases eq_or_ne Q P with rfl | hQ
      · exact hD'P.le
      · rw [← hoff Q hQ]
        exact WeilDivisor.coeff_le_coeff hDE Q
    have hcard' : (E - D').support.card ≤ n := by
      have hsub : (E - D').support ⊆ (E - D).support.erase P := fun Q hQ ↦ by
        rw [WeilDivisor.mem_support_iff, WeilDivisor.coeff_sub] at hQ
        rcases eq_or_ne Q P with rfl | hQP
        · exact absurd (by rw [hD'P, sub_self]) hQ
        · refine Finset.mem_erase.mpr ⟨hQP, WeilDivisor.mem_support_iff.mpr ?_⟩
          rw [WeilDivisor.coeff_sub, hoff Q hQP]
          exact hQ
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hP] at hle
      have hpos : 1 ≤ (E - D).support.card := Finset.card_pos.mpr ⟨P, hP⟩
      omega
    have hdegDD' : Divisor.degree D ≤ Divisor.degree D' := Divisor.degree_le_of_le hDD'
    have hdegD'E : Divisor.degree D' ≤ Divisor.degree E := Divisor.degree_le_of_le hD'E
    rw [rank_quotient_submoduleOf_tower (adeleFiltration_mono hDD') (adeleFiltration_mono hD'E),
      rank_quotient_adeleFiltration_of_eq_off hF hDD' hoff, ih D' E hD'E hcard', ← Nat.cast_add]
    congr 1
    omega
theorem rank_quotient_adeleFiltration {D E : Divisor k F} (h : D ≤ E) :
    Module.rank k
        (↥(adeleFiltration E) ⧸ (adeleFiltration D).submoduleOf (adeleFiltration E)) =
      ((Divisor.degree E - Divisor.degree D).toNat : Cardinal) :=
  rank_quotient_adeleFiltration_aux hF (E - D).support.card D E h le_rfl
theorem finiteDimensional_quotient_adeleFiltration {D E : Divisor k F} (h : D ≤ E) :
    FiniteDimensional k
      (↥(adeleFiltration E) ⧸ (adeleFiltration D).submoduleOf (adeleFiltration E)) := by
  refine Module.rank_lt_aleph0_iff.mp ?_
  rw [rank_quotient_adeleFiltration hF h]
  exact Cardinal.natCast_lt_aleph0
theorem finrank_quotient_adeleFiltration {D E : Divisor k F} (h : D ≤ E) :
    (Module.finrank k
        (↥(adeleFiltration E) ⧸ (adeleFiltration D).submoduleOf (adeleFiltration E)) : ℤ) =
      Divisor.degree E - Divisor.degree D := by
  have hdeg : Divisor.degree D ≤ Divisor.degree E := Divisor.degree_le_of_le h
  rw [Module.finrank, rank_quotient_adeleFiltration hF h, Cardinal.toNat_natCast]
  omega
end Rank
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Repartition.IndexOfSpecialty
section
section
namespace TauCeti
open AlgebraicGeometry
variable {k F : Type*} [Field k] [Field F] [Algebra k F] {D E : Divisor k F}
variable (hF : IsFunctionField k F)
include hF
theorem finiteDimensional_quotient_adeleFiltration_sup_diagonalRepartitions (h : D ≤ E) :
    FiniteDimensional k (↥(adeleFiltration E ⊔ diagonalRepartitions k F) ⧸
      (adeleFiltration D ⊔ diagonalRepartitions k F).submoduleOf
        (adeleFiltration E ⊔ diagonalRepartitions k F)) :=
  (finiteDimensional_quotient_adeleFiltration_sup_diagonalRepartitions_iff hF h).mpr
    (finiteDimensional_quotient_adeleFiltration hF h)
theorem finrank_quotient_adeleFiltration_sup_diagonalRepartitions (h : D ≤ E) :
    (Module.finrank k (↥(adeleFiltration E ⊔ diagonalRepartitions k F) ⧸
        (adeleFiltration D ⊔ diagonalRepartitions k F).submoduleOf
          (adeleFiltration E ⊔ diagonalRepartitions k F)) : ℤ) =
      Divisor.indexOfSpecialty D - Divisor.indexOfSpecialty E := by
  have hfin := finiteDimensional_quotient_adeleFiltration_sup_diagonalRepartitions hF h
  have hrank := rank_quotient_adeleFiltration_add_dim hF h
  rw [rank_quotient_adeleFiltration hF h, ← Module.finrank_eq_rank] at hrank
  have hnat : (Divisor.degree E - Divisor.degree D).toNat + Divisor.dim D =
      Module.finrank k (↥(adeleFiltration E ⊔ diagonalRepartitions k F) ⧸
          (adeleFiltration D ⊔ diagonalRepartitions k F).submoduleOf
            (adeleFiltration E ⊔ diagonalRepartitions k F)) + Divisor.dim E := by
    exact_mod_cast hrank
  have hdeg : Divisor.degree D ≤ Divisor.degree E := Divisor.degree_le_of_le h
  simp only [Divisor.indexOfSpecialty_def]
  omega
theorem adeleFiltration_sup_diagonalRepartitions_eq_of_indexOfSpecialty_eq (h : D ≤ E)
    (hi : Divisor.indexOfSpecialty D = Divisor.indexOfSpecialty E) :
    adeleFiltration D ⊔ diagonalRepartitions k F =
      adeleFiltration E ⊔ diagonalRepartitions k F := by
  have hfin := finiteDimensional_quotient_adeleFiltration_sup_diagonalRepartitions hF h
  have hzero : Module.finrank k (↥(adeleFiltration E ⊔ diagonalRepartitions k F) ⧸
      (adeleFiltration D ⊔ diagonalRepartitions k F).submoduleOf
        (adeleFiltration E ⊔ diagonalRepartitions k F)) = 0 := by
    have := finrank_quotient_adeleFiltration_sup_diagonalRepartitions hF h
    omega
  refine le_antisymm (sup_le_sup_right (adeleFiltration_mono h) _) ?_
  exact Submodule.submoduleOf_eq_top.mp
    (Submodule.Quotient.subsingleton_iff.mp (Module.finrank_zero_iff.mp hzero))
theorem exists_adeleFiltration_sup_diagonalRepartitions_eq_repartitionSpace
    (hex : IsIntegrallyClosedIn k F) (D : Divisor k F) :
    ∃ E : Divisor k F, D ≤ E ∧ Divisor.indexOfSpecialty E = 0 ∧
      adeleFiltration E ⊔ diagonalRepartitions k F = repartitionSpace k F := by
  obtain ⟨c, hc⟩ := exists_forall_indexOfSpecialty_eq_zero hF hex
  obtain ⟨P⟩ := Place.nonempty hF
  obtain ⟨n, hdeg⟩ := Divisor.exists_le_degree_add_nsmul_ofPoint hF D P c
  have hDE : D ≤ D + n • WeilDivisor.ofPoint P := le_add_of_nonneg_right
    (nsmul_nonneg (WeilDivisor.isEffective_iff_zero_le.mp (WeilDivisor.isEffective_ofPoint P)) n)
  set E := D + n • WeilDivisor.ofPoint P
  refine ⟨E, hDE, hc E hdeg, le_antisymm (adeleFiltration_sup_diagonalRepartitions_le hF E)
    fun a ha ↦ ?_⟩
  obtain ⟨E', hE'⟩ := exists_mem_adeleFiltration ha
  have hsup : Divisor.indexOfSpecialty (E ⊔ E') = 0 :=
    hc _ (hdeg.trans (Divisor.degree_le_of_le le_sup_left))
  rw [adeleFiltration_sup_diagonalRepartitions_eq_of_indexOfSpecialty_eq hF
    (le_sup_left : E ≤ E ⊔ E') (by rw [hc E hdeg, hsup])]
  exact Submodule.mem_sup_left (adeleFiltration_mono le_sup_right hE')
theorem finiteDimensional_quotient_repartitionSpace (D : Divisor k F) :
    FiniteDimensional k (↥(repartitionSpace k F) ⧸
      (adeleFiltration D ⊔ diagonalRepartitions k F).submoduleOf (repartitionSpace k F)) := by
  classical
  let p : ℕ → Prop := fun n ↦ ∃ E : Divisor k F, D ≤ E ∧ Divisor.indexOfSpecialty E = n
  have hp : ∃ n, p n := by
    refine ⟨(Divisor.indexOfSpecialty D).toNat, D, le_refl D, ?_⟩
    rw [Int.toNat_of_nonneg (Divisor.indexOfSpecialty_nonneg hF D)]
  obtain ⟨E, hDE, hiE⟩ := Nat.find_spec hp
  have hmin (E' : Divisor k F) (hDE' : D ≤ E') :
      Divisor.indexOfSpecialty E ≤ Divisor.indexOfSpecialty E' := by
    have hfind := Nat.find_min' hp (show p (Divisor.indexOfSpecialty E').toNat from
      ⟨E', hDE', by rw [Int.toNat_of_nonneg (Divisor.indexOfSpecialty_nonneg hF E')]⟩)
    have hnonneg := Divisor.indexOfSpecialty_nonneg hF E'
    omega
  have hEeq : adeleFiltration E ⊔ diagonalRepartitions k F = repartitionSpace k F := by
    refine le_antisymm (adeleFiltration_sup_diagonalRepartitions_le hF E) ?_
    intro a ha
    obtain ⟨E', hE'⟩ := exists_mem_adeleFiltration ha
    have hsup : Divisor.indexOfSpecialty E = Divisor.indexOfSpecialty (E ⊔ E') := by
      have hleft := hmin (E ⊔ E') (hDE.trans le_sup_left)
      have hright := finrank_quotient_adeleFiltration_sup_diagonalRepartitions hF
        (le_sup_left : E ≤ E ⊔ E')
      omega
    rw [adeleFiltration_sup_diagonalRepartitions_eq_of_indexOfSpecialty_eq hF
      (le_sup_left : E ≤ E ⊔ E') hsup]
    exact Submodule.mem_sup_left (adeleFiltration_mono le_sup_right hE')
  have h := finiteDimensional_quotient_adeleFiltration_sup_diagonalRepartitions hF hDE
  rwa [hEeq] at h
theorem finrank_quotient_repartitionSpace (hex : IsIntegrallyClosedIn k F) (D : Divisor k F) :
    (Module.finrank k (↥(repartitionSpace k F) ⧸
        (adeleFiltration D ⊔ diagonalRepartitions k F).submoduleOf (repartitionSpace k F)) : ℤ) =
      Divisor.indexOfSpecialty D := by
  obtain ⟨E, hDE, hiE, hEeq⟩ :=
    exists_adeleFiltration_sup_diagonalRepartitions_eq_repartitionSpace hF hex D
  have h := finrank_quotient_adeleFiltration_sup_diagonalRepartitions hF hDE
  rwa [hEeq, hiE, sub_zero] at h
theorem finrank_quotient_repartitionSpace_zero (hex : IsIntegrallyClosedIn k F) :
    Module.finrank k (↥(repartitionSpace k F) ⧸
        (adeleFiltration (0 : Divisor k F) ⊔ diagonalRepartitions k F).submoduleOf
          (repartitionSpace k F)) = genus k F := by
  have h := finrank_quotient_repartitionSpace hF hex (0 : Divisor k F)
  rw [Divisor.indexOfSpecialty_def, Divisor.dim_zero_of_isIntegrallyClosedIn hF hex,
    Divisor.degree_zero] at h
  omega
theorem adeleFiltration_sup_diagonalRepartitions_eq_repartitionSpace_iff
    (hex : IsIntegrallyClosedIn k F) (D : Divisor k F) :
    adeleFiltration D ⊔ diagonalRepartitions k F = repartitionSpace k F ↔
      Divisor.indexOfSpecialty D = 0 := by
  refine ⟨fun hD ↦ ?_, fun hD ↦ ?_⟩
  · have h := finrank_quotient_repartitionSpace hF hex D
    rw [hD, Submodule.submoduleOf_self] at h
    have : Subsingleton (↥(repartitionSpace k F) ⧸ (⊤ : Submodule k ↥(repartitionSpace k F))) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    rw [Module.finrank_zero_of_subsingleton] at h
    omega
  · obtain ⟨E, hDE, hiE, hEeq⟩ :=
      exists_adeleFiltration_sup_diagonalRepartitions_eq_repartitionSpace hF hex D
    rw [← hEeq]
    exact adeleFiltration_sup_diagonalRepartitions_eq_of_indexOfSpecialty_eq hF hDE (by omega)
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Differential.Dimension
section
section
namespace TauCeti
open AlgebraicGeometry
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
theorem finiteDimensional_weilDifferentialFiltration (hF : IsFunctionField k F)
    (D : Divisor k F) :
    FiniteDimensional k ↥(weilDifferentialFiltration D) := by
  rw [weilDifferentialFiltration_eq_dualAnnihilator,
    submoduleOfAdeleFiltrationSupDiagonalRepartitions_eq_submoduleOf]
  exact Submodule.finite_dualAnnihilator_iff.mpr
    (finiteDimensional_quotient_repartitionSpace hF D)
theorem finrank_weilDifferentialFiltration (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (D : Divisor k F) :
    (Module.finrank k ↥(weilDifferentialFiltration D) : ℤ) = Divisor.indexOfSpecialty D := by
  rw [← finrank_quotient_repartitionSpace hF hex D, weilDifferentialFiltration_eq_dualAnnihilator,
    submoduleOfAdeleFiltrationSupDiagonalRepartitions_eq_submoduleOf, Nat.cast_inj,
    ← (Submodule.dualQuotEquivDualAnnihilator _).finrank_eq]
  exact Subspace.dual_finrank_eq
theorem finrank_weilDifferentialFiltration_zero (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    Module.finrank k ↥(weilDifferentialFiltration (0 : Divisor k F)) = genus k F := by
  have h := finrank_weilDifferentialFiltration hF hex (0 : Divisor k F)
  rw [Divisor.indexOfSpecialty_def, Divisor.dim_zero_of_isIntegrallyClosedIn hF hex,
    Divisor.degree_zero] at h
  omega
theorem weilDifferentialFiltration_eq_bot_iff_indexOfSpecialty_eq_zero
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (D : Divisor k F) :
    weilDifferentialFiltration D = ⊥ ↔ Divisor.indexOfSpecialty D = 0 :=
  (weilDifferentialFiltration_eq_bot_iff hF D).trans
    (adeleFiltration_sup_diagonalRepartitions_eq_repartitionSpace_iff hF hex D)
private theorem exists_pos_le_degree (hF : IsFunctionField k F) (c : ℤ) :
    ∃ B : Divisor k F, 0 < B ∧ c ≤ Divisor.degree B := by
  obtain ⟨P⟩ := Place.nonempty hF
  set n : ℕ := max 1 c.toNat
  have hP : (1 : ℤ) ≤ P.degree := by exact_mod_cast P.one_le_degree_of_isFunctionField hF
  have hdeg : Divisor.degree (n • WeilDivisor.ofPoint P) = (n : ℤ) * P.degree := by
    rw [map_nsmul, Divisor.degree_ofPoint, nsmul_eq_mul]
  have hle : (n : ℤ) ≤ (n : ℤ) * P.degree := le_mul_of_one_le_right (Int.natCast_nonneg n) hP
  have hcn : c ≤ (n : ℤ) := by
    have : c.toNat ≤ n := le_max_right _ _
    omega
  have hpos : (1 : ℤ) ≤ Divisor.degree (n • WeilDivisor.ofPoint P) :=
    hdeg ▸ le_trans (by exact_mod_cast le_max_left 1 c.toNat) hle
  have hnonneg : (0 : Divisor k F) ≤ n • WeilDivisor.ofPoint P :=
    nsmul_nonneg (WeilDivisor.isEffective_iff_zero_le.mp (WeilDivisor.isEffective_ofPoint P)) n
  refine ⟨n • WeilDivisor.ofPoint P, lt_of_le_of_ne hnonneg fun h ↦ ?_, hdeg ▸ hcn.trans hle⟩
  rw [← h, Divisor.degree_zero] at hpos
  omega
theorem weilDifferentialSpace_ne_bot (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) : weilDifferentialSpace k F ≠ ⊥ := by
  obtain ⟨B, hBpos, hBdeg⟩ := exists_pos_le_degree hF 2
  have hi : Divisor.indexOfSpecialty (-B) ≠ 0 := by
    rw [Divisor.indexOfSpecialty_def,
      Divisor.dim_eq_zero_of_lt_zero hF (neg_lt_zero.mpr hBpos), Divisor.degree_neg]
    omega
  have hne : weilDifferentialFiltration (-B) ≠ (⊥ : Submodule k _) := fun h ↦
    hi ((weilDifferentialFiltration_eq_bot_iff_indexOfSpecialty_eq_zero hF hex (-B)).mp h)
  exact fun h ↦ hne (le_bot_iff.mp (h ▸ weilDifferentialFiltration_le_weilDifferentialSpace (-B)))
theorem repartitionDualMul_mem_weilDifferentialFiltration_neg (hF : IsFunctionField k F)
    {ω : Module.Dual k ↥(repartitionSpace k F)} {D B : Divisor k F}
    (hω : ω ∈ weilDifferentialFiltration D) {x : F} (hx : x ∈ riemannRochSpace (D + B)) :
    repartitionDualMul hF x ω ∈ weilDifferentialFiltration (-B) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  obtain ⟨z, rfl⟩ : ∃ z : Fˣ, (z : F) = x := ⟨Units.mk0 x hx0, rfl⟩
  have hle : -B ≤ D + Divisor.principal hF z := by
    refine sub_nonneg.mp ?_
    have h := (mem_riemannRochSpace_units_iff hF).mp hx
    have key : Divisor.principal hF z + (D + B) = D + Divisor.principal hF z - -B := by abel
    rwa [key] at h
  exact weilDifferentialFiltration_antitone hle
    ((repartitionDualMul_mem_weilDifferentialFiltration_iff hF z).mpr hω)
private theorem dim_add_dim_le_indexOfSpecialty_neg (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω₁ ω₂ : Module.Dual k ↥(repartitionSpace k F)}
    {D₁ D₂ : Divisor k F} (h₁ : ω₁ ∈ weilDifferentialFiltration D₁)
    (h₂ : ω₂ ∈ weilDifferentialFiltration D₂)
    (hindep : ∀ x₁ x₂ : F,
      repartitionDualMul hF x₁ ω₁ + repartitionDualMul hF x₂ ω₂ = 0 → x₁ = 0 ∧ x₂ = 0)
    (B : Divisor k F) :
    (Divisor.dim (D₁ + B) : ℤ) + Divisor.dim (D₂ + B) ≤ Divisor.indexOfSpecialty (-B) := by
  have hfd₁ := finiteDimensional_riemannRochSpace hF (D₁ + B)
  have hfd₂ := finiteDimensional_riemannRochSpace hF (D₂ + B)
  have hfdΩ := finiteDimensional_weilDifferentialFiltration hF (-B)
  set ψ := LinearMap.coprod
    (((LinearMap.applyₗ ω₁).comp (repartitionDualMul hF).toLinearMap).comp
      (riemannRochSpace (D₁ + B)).subtype)
    (((LinearMap.applyₗ ω₂).comp (repartitionDualMul hF).toLinearMap).comp
      (riemannRochSpace (D₂ + B)).subtype)
  have hψ : ∀ p : ↥(riemannRochSpace (D₁ + B)) × ↥(riemannRochSpace (D₂ + B)),
      ψ p = repartitionDualMul hF (p.1 : F) ω₁ + repartitionDualMul hF (p.2 : F) ω₂ :=
    fun _ ↦ rfl
  have hmem : ∀ p, ψ p ∈ weilDifferentialFiltration (-B) := fun p ↦ by
    rw [hψ]
    exact Submodule.add_mem _
      (repartitionDualMul_mem_weilDifferentialFiltration_neg hF h₁ p.1.2)
      (repartitionDualMul_mem_weilDifferentialFiltration_neg hF h₂ p.2.2)
  have hinj : Function.Injective (ψ.codRestrict (weilDifferentialFiltration (-B)) hmem) := by
    intro p q hpq
    have h := congrArg Subtype.val hpq
    simp only [LinearMap.codRestrict_apply, hψ] at h
    have hzero : repartitionDualMul hF ((p.1 : F) - (q.1 : F)) ω₁
        + repartitionDualMul hF ((p.2 : F) - (q.2 : F)) ω₂ = 0 := by
      simp only [map_sub, LinearMap.sub_apply]
      rw [sub_add_sub_comm, h, sub_self]
    obtain ⟨hp₁, hp₂⟩ := hindep _ _ hzero
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp hp₁)) (Subtype.ext (sub_eq_zero.mp hp₂))
  have hbound := LinearMap.finrank_le_finrank_of_injective
    (f := ψ.codRestrict (weilDifferentialFiltration (-B)) hmem) hinj
  rw [Module.finrank_prod] at hbound
  have hΩ := finrank_weilDifferentialFiltration hF hex (-B)
  rw [Divisor.dim_def, Divisor.dim_def]
  omega
theorem exists_repartitionDualMul_eq (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω₁ ω₂ : Module.Dual k ↥(repartitionSpace k F)}
    (h₁ : ω₁ ∈ weilDifferentialSpace k F) (hω₁ : ω₁ ≠ 0)
    (h₂ : ω₂ ∈ weilDifferentialSpace k F) :
    ∃ c : F, repartitionDualMul hF c ω₁ = ω₂ := by
  by_contra hcon
  simp only [not_exists] at hcon
  obtain ⟨D₁, hD₁⟩ := mem_weilDifferentialSpace_iff.mp h₁
  obtain ⟨D₂, hD₂⟩ := mem_weilDifferentialSpace_iff.mp h₂
  have hindep : ∀ x₁ x₂ : F,
      repartitionDualMul hF x₁ ω₁ + repartitionDualMul hF x₂ ω₂ = 0 → x₁ = 0 ∧ x₂ = 0 := by
    intro x₁ x₂ hx
    have hx₂ : x₂ = 0 := by
      by_contra hx₂
      refine hcon (-(x₂⁻¹ * x₁)) ?_
      have h := congrArg (repartitionDualMul hF x₂⁻¹) hx
      rw [map_add, map_zero, repartitionDualMul_inv_repartitionDualMul hF hx₂ ω₂,
        repartitionDualMul_repartitionDualMul] at h
      rw [map_neg, LinearMap.neg_apply, eq_comm, eq_neg_iff_add_eq_zero, add_comm]
      exact h
    subst hx₂
    rw [map_zero, LinearMap.zero_apply, add_zero] at hx
    refine ⟨?_, rfl⟩
    by_contra hx₁
    refine hω₁ ?_
    have h := congrArg (repartitionDualMul hF x₁⁻¹) hx
    rwa [repartitionDualMul_inv_repartitionDualMul hF hx₁ ω₁, map_zero] at h
  obtain ⟨B, hBpos, hBdeg⟩ := exists_pos_le_degree hF
    (3 * genus k F - Divisor.degree D₁ - Divisor.degree D₂)
  have hkey := dim_add_dim_le_indexOfSpecialty_neg hF hex hD₁ hD₂ hindep B
  have hr₁ := Divisor.degree_add_one_sub_genus_le_dim hF (D₁ + B)
  have hr₂ := Divisor.degree_add_one_sub_genus_le_dim hF (D₂ + B)
  rw [Divisor.indexOfSpecialty_def, Divisor.dim_eq_zero_of_lt_zero hF (neg_lt_zero.mpr hBpos),
    Divisor.degree_neg] at hkey
  rw [Divisor.degree_add] at hr₁ hr₂
  omega
theorem finrank_weilDifferentialSpace (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    letI := weilDifferentialSpaceModule hF
    Module.finrank F ↥(weilDifferentialSpace k F) = 1 := by
  let := weilDifferentialSpaceModule hF
  obtain ⟨ω, hωmem, hω0⟩ := (Submodule.ne_bot_iff _).mp (weilDifferentialSpace_ne_bot hF hex)
  refine (finrank_eq_one_iff_of_ne_zero' (V := ↥(weilDifferentialSpace k F)) ⟨ω, hωmem⟩
    (fun h ↦ hω0 (congrArg Subtype.val h))).mpr fun w ↦ ?_
  obtain ⟨c, hc⟩ := exists_repartitionDualMul_eq hF hex hωmem hω0 w.2
  exact ⟨c, Subtype.ext ((coe_weilDifferentialSpaceModule_smul hF c _).trans hc)⟩
end TauCeti
end
end

-- TauCeti.Compat.C2_Multiplicity
section
section
end
end

-- TauCeti.RingTheory.DedekindDomain.Ideal.Basic
section
section
open scoped nonZeroDivisors
namespace Ideal
section CommSemiring
variable {R R' : Type*} [CommSemiring R] [CommSemiring R']
theorem map_dvd_map_iff_of_ringEquiv (e : R ≃+* R') (I J : Ideal R) :
    Ideal.map e I ∣ Ideal.map e J ↔ I ∣ J := by
  change Ideal.map (e : R →+* R') I ∣ Ideal.map (e : R →+* R') J ↔ I ∣ J
  refine ⟨fun h ↦ ?_, fun h ↦ by
    simpa only [mapHom_apply] using map_dvd (mapHom (e : R →+* R')) h⟩
  have hcomp : (e.symm : R' →+* R).comp (e : R →+* R') = RingHom.id R := by ext x; simp
  simpa only [mapHom_apply, Ideal.map_map, hcomp, Ideal.map_id] using
    map_dvd (mapHom (e.symm : R' →+* R)) h
theorem map_pow_dvd_map_iff_of_ringEquiv (e : R ≃+* R') (p I : Ideal R) (n : ℕ) :
    (Ideal.map e p) ^ n ∣ Ideal.map e I ↔ p ^ n ∣ I := by
  rw [← Ideal.map_pow]
  exact map_dvd_map_iff_of_ringEquiv e (p ^ n) I
end CommSemiring
section RingEquivDedekind
variable {R R' : Type*} [CommRing R] [IsDedekindDomain R] [CommRing R'] [IsDedekindDomain R']
theorem count_factors_map_of_ringEquiv (e : R ≃+* R') {p I : Ideal R} (hp : Prime p) (hI : I ≠ ⊥) :
    (Associates.mk (Ideal.map e p)).count (Associates.mk (Ideal.map e I)).factors =
      (Associates.mk p).count (Associates.mk I).factors := by
  classical
  have hpb : p ≠ ⊥ := by simpa only [zero_eq_bot] using hp.ne_zero
  have hpmapb : Ideal.map e p ≠ ⊥ := by
    simpa only [ne_eq, map_eq_bot_iff_of_injective e.injective] using hpb
  have hI0 : I ≠ 0 := by simpa only [zero_eq_bot] using hI
  have : p.IsPrime := (prime_iff_isPrime hpb).mp hp
  have hpmap : Prime (Ideal.map e p) := (prime_iff_isPrime hpmapb).mpr (map_isPrime_of_equiv e)
  have hmkImap : Associates.mk (Ideal.map e I) ≠ 0 := Associates.mk_ne_zero.mpr
    (by simpa only [ne_eq, zero_eq_bot, map_eq_bot_iff_of_injective e.injective] using hI)
  have hmkI : Associates.mk I ≠ 0 := Associates.mk_ne_zero.mpr hI0
  have key : ∀ n : ℕ, n ≤ (Associates.mk (Ideal.map e p)).count
        (Associates.mk (Ideal.map e I)).factors ↔
      n ≤ (Associates.mk p).count (Associates.mk I).factors := fun n ↦ by
    rw [← Associates.prime_pow_dvd_iff_le hmkImap (Associates.irreducible_mk.mpr hpmap.irreducible),
      ← Associates.prime_pow_dvd_iff_le hmkI (Associates.irreducible_mk.mpr hp.irreducible),
      ← Associates.mk_pow, ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd,
      Associates.mk_le_mk_iff_dvd]
    exact map_pow_dvd_map_iff_of_ringEquiv e p I n
  exact le_antisymm ((key _).mp le_rfl) ((key _).mpr le_rfl)
end RingEquivDedekind
section Multiplicity
variable {B : Type*} [CommRing B] [IsDedekindDomain B]
theorem multiplicity_eq_zero_of_isPrime_ne {P Q : Ideal B} (hP0 : P ≠ ⊥) [P.IsPrime]
    [Q.IsPrime] (hne : Q ≠ P) : multiplicity Q P = 0 := by
  refine multiplicity_eq_zero_of_not_dvd fun hdvd => hne ?_
  exact (Ideal.IsMaximal.eq_of_le (‹P.IsPrime›.isMaximal hP0) (Ideal.IsPrime.ne_top ‹Q.IsPrime›)
    (Ideal.dvd_iff_le.mp hdvd)).symm
end Multiplicity
section NormalizedFactors
variable {B : Type*} [CommRing B] [IsDedekindDomain B]
open UniqueFactorizationMonoid in
theorem isMaximal_of_mem_normalizedFactors {P I : Ideal B} (hP : P ∈ normalizedFactors I) :
    P.IsMaximal :=
  have hPp := prime_of_normalized_factor P hP
  (isPrime_of_prime hPp).isMaximal (by simpa using hPp.ne_zero)
end NormalizedFactors
section Injective
theorem ne_bot_of_comap_ne_bot {R S F : Type*} [Semiring R] [Semiring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (hf : Function.Injective f) {J : Ideal S}
    (h : J.comap f ≠ ⊥) : J ≠ ⊥ :=
  fun h0 ↦ h (h0 ▸ comap_bot_of_injective f hf)
end Injective
end Ideal
namespace IsDedekindDomain.HeightOneSpectrum
section PrimeIdealPow
variable {R : Type*} [CommRing R] [IsDomain R]
def primeIdealPow (P : HeightOneSpectrum R) (e : ℕ) : (Ideal R)⁰ :=
  ⟨P.asIdeal ^ e, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero e P.ne_bot)⟩
@[simp]
theorem coe_primeIdealPow (P : HeightOneSpectrum R) (e : ℕ) :
    (primeIdealPow P e : Ideal R) = P.asIdeal ^ e :=
  (rfl)
@[simp]
theorem primeIdealPow_zero (P : HeightOneSpectrum R) : P.primeIdealPow 0 = 1 :=
  Subtype.ext (by simp)
theorem primeIdealPow_one_injective :
    Function.Injective fun P : HeightOneSpectrum R ↦ primeIdealPow P 1 := fun P Q h ↦
  HeightOneSpectrum.asIdeal_injective
    (by simpa only [coe_primeIdealPow, pow_one] using
      congrArg (Subtype.val : (Ideal R)⁰ → Ideal R) h)
end PrimeIdealPow
theorem primeIdealPow_injective {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : HeightOneSpectrum R) : Function.Injective (primeIdealPow P) := fun m n h ↦
  pow_injective_of_not_isUnit P.prime.not_isUnit P.prime.ne_zero
    (by simpa only [coe_primeIdealPow] using congrArg Subtype.val h)
section Comap
variable {B C : Type*} [CommRing B] [CommRing C]
def comapOfNeBot (ψ : B →+* C) (w : HeightOneSpectrum C) (hne : w.asIdeal.comap ψ ≠ ⊥) :
    HeightOneSpectrum B where
  asIdeal := w.asIdeal.comap ψ
  isPrime := w.isPrime.comap ψ
  ne_bot := hne
@[simp]
lemma comapOfNeBot_asIdeal (ψ : B →+* C) (w : HeightOneSpectrum C)
    (hne : w.asIdeal.comap ψ ≠ ⊥) :
    (comapOfNeBot ψ w hne).asIdeal = w.asIdeal.comap ψ :=
  (rfl)
end Comap
section RingEquivTransport
variable {R R' : Type*} [CommRing R] [CommRing R']
theorem asIdeal_equivOfRingEquiv (e : R ≃+* R') (v : HeightOneSpectrum R) :
    (equivOfRingEquiv e v).asIdeal = Ideal.map e v.asIdeal := by
  ext x
  change e.symm x ∈ v.asIdeal ↔ x ∈ Ideal.map e v.asIdeal
  exact Ideal.symm_apply_mem_of_equiv_iff
theorem asIdeal_equivOfRingEquiv_symm (e : R ≃+* R') (w : HeightOneSpectrum R') :
    ((equivOfRingEquiv e).symm w).asIdeal = Ideal.comap e w.asIdeal := rfl
end RingEquivTransport
section OfIrreducible
variable {R : Type*} [CommRing R] [DecompositionMonoid R]
def ofIrreducible {q : R} (hq : Irreducible q) : HeightOneSpectrum R where
  asIdeal := Ideal.span {q}
  isPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq.prime
  ne_bot := Ideal.span_singleton_eq_bot.not.mpr hq.ne_zero
@[simp]
theorem ofIrreducible_asIdeal {q : R} (hq : Irreducible q) :
    (ofIrreducible hq).asIdeal = Ideal.span {q} :=
  (rfl)
@[simp]
theorem ofIrreducible_eq_ofIrreducible_iff {q r : R} (hq : Irreducible q)
    (hr : Irreducible r) : ofIrreducible hq = ofIrreducible hr ↔ Associated q r := by
  rw [HeightOneSpectrum.ext_iff, ofIrreducible_asIdeal, ofIrreducible_asIdeal, le_antisymm_iff,
    Ideal.span_singleton_le_span_singleton, Ideal.span_singleton_le_span_singleton]
  exact ⟨fun h => hq.associated_of_dvd hr h.2, fun h => ⟨h.symm.dvd, h.dvd⟩⟩
end OfIrreducible
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
lemma exists_mem_notMem {v w : HeightOneSpectrum R} (h : w ≠ v) :
    ∃ a ∈ v.asIdeal, a ∉ w.asIdeal := by
  by_contra! hc
  exact h (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hc).symm)
end IsDedekindDomain.HeightOneSpectrum
open IsDedekindDomain
namespace Ideal
variable {R : Type*} [CommRing R]
def IsPrimeTo (I : Ideal R) (S : Set (HeightOneSpectrum R)) : Prop :=
  I ≠ ⊥ ∧ ∀ 𝔭 ∈ S, ¬ 𝔭.asIdeal ∣ I
variable {I J : Ideal R} {S T : Set (HeightOneSpectrum R)}
theorem isPrimeTo_iff : IsPrimeTo I S ↔ I ≠ ⊥ ∧ ∀ 𝔭 ∈ S, ¬ 𝔭.asIdeal ∣ I := Iff.rfl
theorem IsPrimeTo.ne_bot (h : IsPrimeTo I S) : I ≠ ⊥ := h.1
theorem IsPrimeTo.not_dvd (h : IsPrimeTo I S) {𝔭 : HeightOneSpectrum R} (h𝔭 : 𝔭 ∈ S) :
    ¬ 𝔭.asIdeal ∣ I := h.2 𝔭 h𝔭
@[simp]
theorem not_isPrimeTo_bot : ¬ IsPrimeTo (⊥ : Ideal R) S := fun h ↦ h.ne_bot rfl
@[simp]
theorem isPrimeTo_empty : IsPrimeTo I ∅ ↔ I ≠ ⊥ := by
  rw [isPrimeTo_iff]
  simp
theorem IsPrimeTo.mono (hST : S ⊆ T) (h : IsPrimeTo I T) : IsPrimeTo I S :=
  ⟨h.ne_bot, fun _𝔭 h𝔭 ↦ h.not_dvd (hST h𝔭)⟩
@[simp]
theorem isPrimeTo_insert_iff {𝔭 : HeightOneSpectrum R} :
    IsPrimeTo I (insert 𝔭 S) ↔ IsPrimeTo I S ∧ ¬ 𝔭.asIdeal ∣ I := by
  simp only [isPrimeTo_iff, Set.forall_mem_insert]
  tauto
theorem isPrimeTo_comap_iff {A : Type*} [CommRing A] (e : R ≃+* A)
    {I : Ideal A} {T : Set (HeightOneSpectrum R)} :
    IsPrimeTo (I.comap e) T ↔ IsPrimeTo I (HeightOneSpectrum.equivOfRingEquiv e '' T) := by
  have hbot : I.comap e = ⊥ ↔ I = ⊥ := by
    rw [← Ideal.map_symm, Ideal.map_eq_bot_iff_of_injective e.symm.injective]
  have hdvd (𝔭 : HeightOneSpectrum R) :
      𝔭.asIdeal ∣ I.comap e ↔ (HeightOneSpectrum.equivOfRingEquiv e 𝔭).asIdeal ∣ I := by
    rw [← Ideal.map_dvd_map_iff_of_ringEquiv e, ← HeightOneSpectrum.asIdeal_equivOfRingEquiv,
      Ideal.map_comap_of_surjective e e.surjective I]
  simp only [isPrimeTo_iff, ne_eq, hbot, Set.forall_mem_image, hdvd]
variable [IsDedekindDomain R]
theorem eventually_isPrimeTo_compl (hI : I ≠ ⊥) :
    ∀ᶠ S : Finset (HeightOneSpectrum R) in Filter.atTop,
      IsPrimeTo I (S : Set (HeightOneSpectrum R))ᶜ := by
  classical
  have hfinite := Ideal.finite_factors hI
  filter_upwards [Filter.eventually_ge_atTop hfinite.toFinset] with S hS
  rw [isPrimeTo_iff]
  exact ⟨hI, fun P hP hPdvd ↦ hP (hS (hfinite.mem_toFinset.mpr hPdvd))⟩
@[simp]
theorem isPrimeTo_top : IsPrimeTo (⊤ : Ideal R) S := by
  refine ⟨top_ne_bot, fun 𝔭 _ hdvd ↦ 𝔭.prime.not_isUnit ?_⟩
  exact isUnit_of_dvd_one (by simpa [Ideal.one_eq_top] using hdvd)
@[simp]
theorem isPrimeTo_mul_iff : IsPrimeTo (I * J) S ↔ IsPrimeTo I S ∧ IsPrimeTo J S := by
  simp only [IsPrimeTo, ne_eq, Ideal.mul_eq_bot, not_or]
  refine ⟨fun ⟨h0, h⟩ ↦ ⟨⟨h0.1, fun 𝔭 h𝔭 hdvd ↦ h 𝔭 h𝔭 (hdvd.mul_right _)⟩,
    ⟨h0.2, fun 𝔭 h𝔭 hdvd ↦ h 𝔭 h𝔭 (hdvd.mul_left _)⟩⟩, fun ⟨hI, hJ⟩ ↦ ⟨⟨hI.1, hJ.1⟩, ?_⟩⟩
  intro 𝔭 h𝔭 hdvd
  rcases 𝔭.prime.dvd_mul.mp hdvd with h | h
  · exact hI.2 𝔭 h𝔭 h
  · exact hJ.2 𝔭 h𝔭 h
@[simp]
theorem isPrimeTo_asIdeal_iff {𝔭 : HeightOneSpectrum R} :
    IsPrimeTo 𝔭.asIdeal S ↔ 𝔭 ∉ S := by
  refine ⟨fun h h𝔭 ↦ h.not_dvd h𝔭 dvd_rfl, fun h𝔭 ↦ ⟨𝔭.ne_bot, fun 𝔮 h𝔮 hdvd ↦ h𝔭 ?_⟩⟩
  exact HeightOneSpectrum.asIdeal_injective
    ((prime_dvd_prime_iff_eq 𝔮.prime 𝔭.prime).mp hdvd) ▸ h𝔮
theorem IsPrimeTo.induction_on {motive : Ideal R → Prop} (h : IsPrimeTo I S)
    (top : motive ⊤)
    (mul_prime : ∀ (𝔭 : HeightOneSpectrum R) (J : Ideal R), 𝔭 ∉ S →
      IsPrimeTo J S → motive J → motive (𝔭.asIdeal * J)) :
    motive I := by
  revert h
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h ↦ absurd rfl h.ne_bot
  | h₂ x hx => exact fun _ ↦ (Ideal.isUnit_iff.mp hx) ▸ top
  | h₃ J p _ hp ih =>
      intro hprime
      have hJ : IsPrimeTo J S := (isPrimeTo_mul_iff.mp hprime).2
      have hbad : HeightOneSpectrum.ofPrime hp ∉ S :=
        fun h ↦ hprime.2 _ h (dvd_mul_right p J)
      exact mul_prime (HeightOneSpectrum.ofPrime hp) J hbad hJ (ih hJ)
theorem IsPrimeTo.pow (h : IsPrimeTo I S) (n : ℕ) : IsPrimeTo (I ^ n) S := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact isPrimeTo_mul_iff.mpr ⟨ih, h⟩
@[simp]
theorem isPrimeTo_pow_iff {n : ℕ} (hn : n ≠ 0) : IsPrimeTo (I ^ n) S ↔ IsPrimeTo I S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pow n⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ] at h
  exact (isPrimeTo_mul_iff.mp h).2
@[simp]
theorem isPrimeTo_prod_iff {ι : Type*} {t : Finset ι} {I : ι → Ideal R} :
    IsPrimeTo (∏ i ∈ t, I i) S ↔ ∀ i ∈ t, IsPrimeTo (I i) S := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
      rw [Finset.prod_insert hi, isPrimeTo_mul_iff, ih, Finset.forall_mem_insert]
@[simp]
theorem isPrimeTo_univ_iff : IsPrimeTo I Set.univ ↔ I = ⊤ := by
  refine ⟨fun h ↦ h.induction_on (motive := fun J => J = ⊤) rfl fun 𝔭 _ h𝔭 _ _ ↦ absurd (Set.mem_univ 𝔭) h𝔭, ?_⟩
  rintro rfl
  exact isPrimeTo_top
theorem isPrimeTo_compl_singleton_iff {𝔭 : HeightOneSpectrum R} :
    IsPrimeTo I {𝔭}ᶜ ↔ ∃ n : ℕ, I = 𝔭.asIdeal ^ n := by
  constructor
  · intro h
    refine h.induction_on (motive := fun J => ∃ n : ℕ, J = 𝔭.asIdeal ^ n) ⟨0, by simp⟩ ?_
    rintro 𝔮 J h𝔮 - ⟨n, rfl⟩
    rw [Set.notMem_compl_iff, Set.mem_singleton_iff] at h𝔮
    exact ⟨n + 1, by rw [h𝔮, pow_succ']⟩
  · rintro ⟨n, rfl⟩
    exact (isPrimeTo_asIdeal_iff.mpr (by simp)).pow n
theorem IsPrimeTo.isRelPrime (hI : IsPrimeTo I S) (hJ : IsPrimeTo J Sᶜ) : IsRelPrime I J := by
  refine (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors
    (by simpa using hI.ne_bot)).mpr fun d hdI hdJ hd ↦ ?_
  have h𝔭 : HeightOneSpectrum.ofPrime hd ∉ Sᶜ := fun h ↦ hJ.not_dvd h hdJ
  exact hI.not_dvd (Set.notMem_compl_iff.mp h𝔭) hdI
theorem exists_eq_prod_pow (hI : I ≠ ⊥) :
    ∃ (S : Finset (HeightOneSpectrum R)) (e : HeightOneSpectrum R → ℕ),
      I = ∏ 𝔭 ∈ S, 𝔭.asIdeal ^ e 𝔭 := by
  classical
  have hI0 : I ≠ 0 := by simpa using hI
  have hfin : (Function.mulSupport fun 𝔭 : HeightOneSpectrum R ↦
      𝔭.asIdeal ^ (Associates.mk 𝔭.asIdeal).count (Associates.mk I).factors).Finite :=
    Ideal.hasFiniteMulSupport hI0
  have hprod := finprod_eq_finsetProd_of_mulSupport_subset
    (fun 𝔭 : HeightOneSpectrum R ↦
      𝔭.asIdeal ^ (Associates.mk 𝔭.asIdeal).count (Associates.mk I).factors)
    (s := hfin.toFinset) (by simp)
  exact ⟨hfin.toFinset, fun 𝔭 ↦ (Associates.mk 𝔭.asIdeal).count (Associates.mk I).factors,
    by rw [← hprod]; exact (Ideal.finprod_heightOneSpectrum_factorization hI0).symm⟩
theorem IsPrimeTo.exists_eq_pow_mul {𝔭 : HeightOneSpectrum R} (h : IsPrimeTo I (insert 𝔭 S)ᶜ) :
    ∃ (n : ℕ) (J : Ideal R), IsPrimeTo J Sᶜ ∧ I = 𝔭.asIdeal ^ n * J := by
  have hmax := 𝔭.isMaximal
  obtain ⟨Q, hQsup, heq⟩ := Ideal.eq_prime_pow_mul_coprime h.ne_bot 𝔭.asIdeal
  refine ⟨_, Q, ⟨fun hQ ↦ h.ne_bot (by rw [heq, hQ, Ideal.mul_bot]), fun 𝔮 h𝔮 hdvd ↦ ?_⟩, heq⟩
  refine h.not_dvd ?_ (by rw [heq]; exact hdvd.mul_left _)
  rw [Set.mem_compl_iff, Set.mem_insert_iff]
  rintro (rfl | h𝔮')
  · exact hmax.ne_top (by rwa [sup_eq_left.mpr (Ideal.le_of_dvd hdvd)] at hQsup)
  · exact h𝔮 h𝔮'
private theorem multiplicity_pow_mul {p J : Ideal R} (hp : p ≠ ⊥) (hJ : ¬ p ∣ J) (n : ℕ) :
    multiplicity p (p ^ n * J) = n := by
  refine multiplicity_eq_of_dvd_of_not_dvd (Dvd.intro _ rfl) fun hdvd ↦ hJ ?_
  rw [pow_succ] at hdvd
  exact (mul_dvd_mul_iff_left (pow_ne_zero n (by simpa using hp))).mp hdvd
theorem eq_and_eq_of_pow_mul_eq_pow_mul {p : Ideal R} (hp : p ≠ ⊥) {m n : ℕ} {I J : Ideal R}
    (hI : ¬ p ∣ I) (hJ : ¬ p ∣ J) (h : p ^ m * I = p ^ n * J) : m = n ∧ I = J := by
  have hmn : m = n := by
    have hm := multiplicity_pow_mul hp hI m
    rw [h, multiplicity_pow_mul hp hJ n] at hm
    exact hm.symm
  refine ⟨hmn, ?_⟩
  subst hmn
  exact mul_left_cancel₀ (pow_ne_zero _ (by simpa using hp)) h
end Ideal
section DiscreteValuationRing
namespace IsDedekindDomain.HeightOneSpectrum
lemma eq_maximalIdeal {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    (P : HeightOneSpectrum A) : P = IsDiscreteValuationRing.maximalIdeal A :=
  HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal P.isMaximal)
end IsDedekindDomain.HeightOneSpectrum
end DiscreteValuationRing
end
end

-- TauCeti.RingTheory.Polynomial.HeightOneSpectrum
section
section
open Polynomial
namespace IsDedekindDomain.HeightOneSpectrum
variable {k : Type*} [Field k]
theorem existsUnique_monic_irreducible_span (p : HeightOneSpectrum k[X]) :
    ∃! q : k[X], q.Monic ∧ Irreducible q ∧ p.asIdeal = Ideal.span {q} := by
  obtain ⟨q, hqm, hspan⟩ := Polynomial.exists_monic_span p.asIdeal p.ne_bot
  have hirr : Irreducible q :=
    ((Ideal.span_singleton_prime hqm.ne_zero).mp (hspan ▸ p.isPrime)).irreducible
  refine ⟨q, ⟨hqm, hirr, hspan⟩, ?_⟩
  rintro r ⟨hrm, -, hrs⟩
  exact eq_of_monic_of_associated hrm hqm
    (Ideal.span_singleton_eq_span_singleton.mp (hrs.symm.trans hspan))
theorem exists_monic_irreducible_eq_ofIrreducible (p : HeightOneSpectrum k[X]) :
    ∃ (q : k[X]) (hq : Irreducible q), q.Monic ∧ p = ofIrreducible hq := by
  obtain ⟨q, ⟨hqm, hqi, hspan⟩, -⟩ := p.existsUnique_monic_irreducible_span
  exact ⟨q, hqi, hqm, HeightOneSpectrum.ext (hspan.trans (ofIrreducible_asIdeal hqi).symm)⟩
noncomputable def monicIrreducibleEquiv :
    {q : k[X] // q.Monic ∧ Irreducible q} ≃ HeightOneSpectrum k[X] :=
  Equiv.ofBijective (fun q => ofIrreducible q.2.2)
    ⟨fun q r h => Subtype.ext (eq_of_monic_of_associated q.2.1 r.2.1
        ((ofIrreducible_eq_ofIrreducible_iff _ _).mp h)),
      fun p => by
        obtain ⟨q, hqi, hqm, rfl⟩ := p.exists_monic_irreducible_eq_ofIrreducible
        exact ⟨⟨q, hqm, hqi⟩, rfl⟩⟩
@[simp]
theorem monicIrreducibleEquiv_apply (q : {q : k[X] // q.Monic ∧ Irreducible q}) :
    monicIrreducibleEquiv q = ofIrreducible q.2.2 :=
  (rfl)
@[simp]
theorem span_monicIrreducibleEquiv_symm (p : HeightOneSpectrum k[X]) :
    Ideal.span {((monicIrreducibleEquiv.symm p : {q : k[X] // q.Monic ∧ Irreducible q}) : k[X])} =
      p.asIdeal := by
  rw [← ofIrreducible_asIdeal (monicIrreducibleEquiv.symm p).2.2, ← monicIrreducibleEquiv_apply,
    Equiv.apply_symm_apply]
end IsDedekindDomain.HeightOneSpectrum
end
end
