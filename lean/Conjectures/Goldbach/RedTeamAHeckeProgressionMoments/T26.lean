import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T25

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.FieldTheory.FunctionField.Repartition.Trace
section
section
namespace TauCeti
universe u u' v v'
variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k F] [Algebra F F'] [Algebra k F'] [IsScalarTower k F F']
noncomputable local instance (priority := 10) instAlgebraintegersextensionAt732L6 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    Algebra P0.integers E0 :=
  TauCeti.Place.algebraIntegersExtension E0 P0
noncomputable local instance (priority := 10) instIsscalartowerintegersextensionAt732L6 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    IsScalarTower P0.integers F0 E0 :=
  TauCeti.Place.isScalarTowerIntegersExtension E0 P0
variable (k F F') in
noncomputable def relativeRepartitionSpace : Submodule k (Place k F → F') :=
  { carrier := {β | ∀ᶠ (P : Place k F) in Filter.cofinite, IsIntegral P.integers (β P)}, add_mem' {a b} ha hb := by
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      exact (ha.and hb).mono fun _ h ↦ by simpa using h.1.add h.2
    zero_mem' := by
      simp only [Set.mem_ofPred_eq]
      exact Filter.Eventually.of_forall fun _ ↦ by simpa using isIntegral_zero
    smul_mem' c a ha := by
      simp only [Set.mem_ofPred_eq] at ha ⊢
      refine ha.mono fun P h ↦ ?_
      rw [Pi.smul_apply, Algebra.smul_def, IsScalarTower.algebraMap_apply k F F']
      exact (isIntegral_algebraMap (x := (⟨_, P.algebraMap_mem_integers c⟩ : P.integers))).mul h
  }
@[simp]
theorem mem_relativeRepartitionSpace_iff {β : Place k F → F'} :
    β ∈ relativeRepartitionSpace k F F' ↔
      ∀ᶠ (P : Place k F) in Filter.cofinite, IsIntegral P.integers (β P) :=
  (Iff.rfl)
theorem smul_mem_relativeRepartitionSpace (hF : IsFunctionField k F) (f : F)
    {β : Place k F → F'} (hβ : β ∈ relativeRepartitionSpace k F F') :
    f • β ∈ relativeRepartitionSpace k F F' := by
  have hf := (mem_repartitionSpace_iff_integers.mp (const_mem_repartitionSpace hF f))
  refine (hf.and hβ).mono fun P h ↦ ?_
  rw [Pi.smul_apply, Algebra.smul_def]
  exact (isIntegral_algebraMap (x := (⟨f, h.1⟩ : P.integers))).mul h.2
theorem const_mem_relativeRepartitionSpace [Algebra.IsIntegral F F'] (hF : IsFunctionField k F)
    (x : F') : Function.const (Place k F) x ∈ relativeRepartitionSpace k F F' :=
  Filter.eventually_cofinite.mpr
    (Place.finite_setOf_not_isIntegral hF x (Algebra.IsIntegral.isIntegral x))
section Pullback
variable [Algebra k k'] [Algebra k' F'] [IsScalarTower k k' F'] [FiniteDimensional F F']
theorem comp_restrict_mem_repartitionSpace {β : Place k F → F'}
    (hβ : β ∈ relativeRepartitionSpace k F F') :
    (fun P' : Place k' F' ↦ β (P'.restrict k F)) ∈ repartitionSpace k' F' := by
  rw [mem_repartitionSpace_iff_finite]
  have hbad : {P : Place k F | ¬ IsIntegral P.integers (β P)}.Finite :=
    Filter.eventually_cofinite.mp hβ
  refine (hbad.biUnion fun P _ ↦ Place.finite_setOf_restrict_eq (k' := k') (F' := F') k F P).subset
    fun P' hP' ↦ Set.mem_iUnion₂.mpr ⟨P'.restrict k F, fun hint ↦ hP' ?_, rfl⟩
  refine P'.mem_integers_iff.mp (P'.mem_integers_of_isIntegral (fun a ↦ ?_) hint)
  exact (Place.mem_integers_restrict_iff k F P' (a : F)).mp a.2
variable (k k' F F') in
noncomputable def relativeRepartitionPullback :
    ↥(relativeRepartitionSpace k F F') →ₗ[k] ↥(repartitionSpace k' F') where
  toFun β := ⟨fun P' ↦ (β : Place k F → F') (P'.restrict k F),
    comp_restrict_mem_repartitionSpace β.2⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ rfl
  map_smul' _ _ := Subtype.ext <| funext fun _ ↦ rfl
@[simp]
theorem relativeRepartitionPullback_apply (β : ↥(relativeRepartitionSpace k F F'))
    (P' : Place k' F') :
    (((relativeRepartitionPullback k k' F F' β : ↥(repartitionSpace k' F')) :
      Place k' F' → F') P') = (β : Place k F → F') (P'.restrict k F) :=
  by simp [relativeRepartitionPullback]
theorem relativeRepartitionPullback_injective [Algebra.IsIntegral k k']
    (hF' : IsFunctionField k' F') :
    Function.Injective (relativeRepartitionPullback k k' F F') := by
  intro β γ h
  apply Subtype.ext
  funext P
  obtain ⟨P', hP'⟩ := Place.restrict_surjective (k := k) (F := F) hF' P
  have hentry := congrArg
    (fun a : ↥(repartitionSpace k' F') ↦ (a : Place k' F' → F') P') h
  simpa only [relativeRepartitionPullback_apply, hP'] using hentry
theorem comp_restrict_mem_repartitionSpace_iff [Algebra.IsIntegral k k']
    (hF' : IsFunctionField k' F') {β : Place k F → F'} :
    (fun P' : Place k' F' ↦ β (P'.restrict k F)) ∈ repartitionSpace k' F' ↔
      β ∈ relativeRepartitionSpace k F F' := by
  refine ⟨fun h ↦ ?_, comp_restrict_mem_repartitionSpace⟩
  rw [mem_repartitionSpace_iff_finite] at h
  rw [mem_relativeRepartitionSpace_iff, Filter.eventually_cofinite]
  refine (h.image fun P' ↦ P'.restrict k F).subset fun P hP ↦ ?_
  by_contra hnot
  refine hP ((Place.isIntegral_iff_forall_restrict_eq_mem_integers hF' P).mpr fun P' hP' ↦ ?_)
  subst hP'
  exact P'.mem_integers_iff.mpr (not_not.mp fun h' ↦ hnot ⟨P', h', rfl⟩)
theorem mem_range_relativeRepartitionPullback_iff [Algebra.IsIntegral k k']
    (hF' : IsFunctionField k' F') (a : ↥(repartitionSpace k' F')) :
    a ∈ LinearMap.range (relativeRepartitionPullback k k' F F') ↔
      ∀ P' Q' : Place k' F', P'.restrict k F = Q'.restrict k F →
        (a : Place k' F' → F') P' = (a : Place k' F' → F') Q' := by
  constructor
  · rintro ⟨β, rfl⟩ P' Q' h
    exact congrArg (β : Place k F → F') h
  · intro h
    choose lift hlift using Place.restrict_surjective (k := k) (F := F) hF'
    let β : Place k F → F' := fun P ↦ (a : Place k' F' → F') (lift P)
    have hpull : (fun P' : Place k' F' ↦ β (P'.restrict k F)) = (a : Place k' F' → F') := by
      funext P'
      exact h _ _ (hlift _)
    have hβ : β ∈ relativeRepartitionSpace k F F' :=
      (comp_restrict_mem_repartitionSpace_iff hF').mp (hpull ▸ a.2)
    exact ⟨⟨β, hβ⟩, Subtype.ext hpull⟩
theorem exists_sub_relativeRepartitionPullback_mem_adeleFiltration
    (a : ↥(repartitionSpace k' F')) (B' : Divisor k' F') :
    ∃ β : ↥(relativeRepartitionSpace k F F'),
      (a : Place k' F' → F') -
          ((relativeRepartitionPullback k k' F F' β : ↥(repartitionSpace k' F')) :
            Place k' F' → F') ∈ adeleFiltration B' := by
  classical
  set T : Set (Place k' F') :=
    {P' | ¬ P'.valuation ((a : Place k' F' → F') P') ≤ WithZero.exp (B'.coeff P')} with hT
  have hTfin : T.Finite := by
    refine ((mem_repartitionSpace_iff_finite.mp a.2).union B'.support.finite_toSet).subset
      fun P' hP' ↦ ?_
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe,
      AlgebraicGeometry.WeilDivisor.mem_support_iff, not_or, not_not] at hnot
    exact hP' (by rw [hnot.2, WithZero.exp_zero]; exact hnot.1)
  set S : Set (Place k F) := (fun P' : Place k' F' ↦ P'.restrict k F) '' T
  have hSfin : S.Finite := hTfin.image _
  have happrox (P : Place k F) : ∃ z : F', ∀ P' ∈ (Place.finite_setOf_restrict_eq
      (k' := k') (F' := F') k F P).toFinset,
      P'.valuation (z - (a : Place k' F' → F') P') ≤ WithZero.exp (B'.coeff P') :=
    Place.exists_forall_mem_valuation_sub_le _ _ _
  choose z hz using happrox
  let β : Place k F → F' := fun P ↦ if P ∈ S then z P else 0
  have hβ : β ∈ relativeRepartitionSpace k F F' := by
    refine mem_relativeRepartitionSpace_iff.mpr <|
      Filter.eventually_cofinite.mpr (hSfin.subset fun P hP ↦ ?_)
    by_contra hPS
    exact hP (by simp [β, hPS, isIntegral_zero])
  refine ⟨⟨β, hβ⟩, mem_adeleFiltration_iff.mpr fun P' ↦ ?_⟩
  rw [Pi.sub_apply, relativeRepartitionPullback_apply]
  by_cases hP' : P'.restrict k F ∈ S
  · simp only [β, hP', ite_true]
    rw [Valuation.map_sub_swap]
    exact hz _ P' (by simp)
  · have hPT : P' ∉ T := fun h ↦ hP' ⟨P', h, rfl⟩
    simp only [β, hP', ite_false, sub_zero]
    simpa [hT] using hPT
theorem smul_mem_range_relativeRepartitionPullback [Algebra.IsIntegral k k']
    (hF' : IsFunctionField k' F') (c : k') {a : ↥(repartitionSpace k' F')}
    (ha : a ∈ LinearMap.range (relativeRepartitionPullback k k' F F')) :
    c • a ∈ LinearMap.range (relativeRepartitionPullback k k' F F') := by
  rw [mem_range_relativeRepartitionPullback_iff hF'] at ha ⊢
  intro P' Q' h
  simp [ha P' Q' h]
theorem const_mem_range_relativeRepartitionPullback [Algebra.IsIntegral k k']
    (hF' : IsFunctionField k' F') {a : ↥(repartitionSpace k' F')}
    (ha : (a : Place k' F' → F') ∈ diagonalRepartitions k' F') :
    a ∈ LinearMap.range (relativeRepartitionPullback k k' F F') := by
  obtain ⟨x, hx⟩ := mem_diagonalRepartitions_iff.mp ha
  rw [mem_range_relativeRepartitionPullback_iff hF']
  intro P' Q' _
  simp [← hx]
end Pullback
section Trace
variable (k F F') in
noncomputable def relativeRepartitionMul (hF : IsFunctionField k F) :
    F →ₐ[k] Module.End k ↥(relativeRepartitionSpace k F F') where
  toFun f :=
    { toFun β := ⟨f • (β : Place k F → F'), smul_mem_relativeRepartitionSpace hF f β.2⟩
      map_add' β γ := Subtype.ext (by simp [smul_add])
      map_smul' c β := Subtype.ext (by simp [smul_comm f c]) }
  map_one' := LinearMap.ext fun β ↦ Subtype.ext (by simp)
  map_mul' f g := LinearMap.ext fun β ↦ Subtype.ext (by simp [mul_smul])
  map_zero' := LinearMap.ext fun β ↦ Subtype.ext (by simp)
  map_add' f g := LinearMap.ext fun β ↦ Subtype.ext (by simp [add_smul])
  commutes' c := LinearMap.ext fun β ↦ Subtype.ext (by simp [algebraMap_smul])
noncomputable abbrev relativeRepartitionSpaceModule (hF : IsFunctionField k F) :
    Module F ↥(relativeRepartitionSpace k F F') :=
  Module.compHom _ (relativeRepartitionMul k F F' hF).toRingHom
noncomputable abbrev repartitionSpaceModule (hF : IsFunctionField k F) :
    Module F ↥(repartitionSpace k F) :=
  Module.compHom _ (repartitionMul hF).toRingHom
@[simp]
theorem coe_relativeRepartitionSpaceModule_smul (hF : IsFunctionField k F) (f : F)
    (β : ↥(relativeRepartitionSpace k F F')) :
    letI := relativeRepartitionSpaceModule (F' := F') hF
    ((f • β : ↥(relativeRepartitionSpace k F F')) : Place k F → F') =
      f • (β : Place k F → F') :=
  (rfl)
@[simp]
theorem coe_repartitionSpaceModule_smul (hF : IsFunctionField k F) (f : F)
    (a : ↥(repartitionSpace k F)) :
    letI := repartitionSpaceModule hF
    ((f • a : ↥(repartitionSpace k F)) : Place k F → F) =
      f • (a : Place k F → F) :=
  by
    change ((repartitionMul hF f a : ↥(repartitionSpace k F)) : Place k F → F) = _
    exact coe_repartitionMul_apply hF f a
variable [FiniteDimensional F F']
theorem trace_comp_mem_repartitionSpace {β : Place k F → F'}
    (hβ : β ∈ relativeRepartitionSpace k F F') :
    (fun P ↦ Algebra.trace F F' (β P)) ∈ repartitionSpace k F :=
  mem_repartitionSpace_iff_integers.mpr <| (mem_relativeRepartitionSpace_iff.mp hβ).mono fun P h ↦
    P.mem_integers_of_isIntegral (R := P.integers) (fun a ↦ a.2) (Algebra.isIntegral_trace h)
variable (k F F') in
noncomputable def repartitionTrace (hF : IsFunctionField k F) :
    letI := relativeRepartitionSpaceModule (F' := F') hF
    letI := repartitionSpaceModule hF
    ↥(relativeRepartitionSpace k F F') →ₗ[F] ↥(repartitionSpace k F) := by
  letI := relativeRepartitionSpaceModule (F' := F') hF
  letI := repartitionSpaceModule hF
  exact
    { toFun β := ⟨fun P ↦ Algebra.trace F F' ((β : Place k F → F') P),
        trace_comp_mem_repartitionSpace β.2⟩
      map_add' β γ := Subtype.ext <| funext fun _ ↦ by simp
      map_smul' f β := Subtype.ext <| funext fun P ↦ by
        change Algebra.trace F F' (f • (β : Place k F → F') P) =
          (((repartitionMul hF f)
            ⟨fun Q ↦ Algebra.trace F F' ((β : Place k F → F') Q),
              trace_comp_mem_repartitionSpace β.2⟩ : ↥(repartitionSpace k F)) :
                Place k F → F) P
        rw [congrFun (coe_repartitionMul_apply hF f _) P, Pi.smul_apply,
          LinearMap.map_smul] }
@[simp]
theorem repartitionTrace_apply (hF : IsFunctionField k F)
    (β : ↥(relativeRepartitionSpace k F F')) (P : Place k F) :
    ((repartitionTrace k F F' hF β : ↥(repartitionSpace k F)) : Place k F → F) P =
      Algebra.trace F F' ((β : Place k F → F') P) :=
  (rfl)
theorem repartitionTrace_const (hF : IsFunctionField k F)
    (β : ↥(relativeRepartitionSpace k F F')) {x : F'}
    (hβ : (β : Place k F → F') = Function.const (Place k F) x) :
    ((repartitionTrace k F F' hF β : ↥(repartitionSpace k F)) : Place k F → F) =
      Function.const (Place k F) (Algebra.trace F F' x) :=
  funext fun P ↦ by rw [repartitionTrace_apply, hβ, Function.const_apply, Function.const_apply]
theorem repartitionTrace_smul (hF : IsFunctionField k F) (f : F)
    (β : ↥(relativeRepartitionSpace k F F')) :
    repartitionTrace k F F' hF
        ⟨f • (β : Place k F → F'), smul_mem_relativeRepartitionSpace hF f β.2⟩ =
      repartitionMul hF f (repartitionTrace k F F' hF β) :=
  by
    let _ := relativeRepartitionSpaceModule (F' := F') hF
    let _ := repartitionSpaceModule hF
    exact map_smul (repartitionTrace k F F' hF) f β
theorem repartitionTrace_mem_adeleFiltration [Algebra k k'] [Algebra k' F']
    [IsScalarTower k k' F'] [Algebra.IsIntegral k k'] [Algebra.IsSeparable F F']
    (hF : IsFunctionField k F) (hF' : IsFunctionField k' F') {D : Divisor k F}
    (β : ↥(relativeRepartitionSpace k F F'))
    (hβ : ((relativeRepartitionPullback k k' F F' β : ↥(repartitionSpace k' F')) :
      Place k' F' → F') ∈
        adeleFiltration (Divisor.conorm k' F' D + Divisor.different k' F' hF)) :
    ((repartitionTrace k F F' hF β : ↥(repartitionSpace k F)) : Place k F → F) ∈
      adeleFiltration D := by
  rw [mem_adeleFiltration_iff] at hβ ⊢
  intro P
  rw [repartitionTrace_apply]
  refine Place.valuation_trace_le_exp k F hF' P (D.coeff P) fun P' hP' ↦ ?_
  have h := hβ P'
  rw [relativeRepartitionPullback_apply] at h
  rwa [AlgebraicGeometry.WeilDivisor.coeff_add, Divisor.coeff_conorm, Divisor.coeff_different,
    hP'] at h
end Trace
end TauCeti
end
end

-- TauCeti.RingTheory.Trace.Dual
section
section
namespace Module.Dual
variable {K L V : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L] [AddCommMonoid V] [Module L V] [Module K V] [IsScalarTower K L V]
private noncomputable def traceCompInvAux (μ : Module.Dual K V) (v : V) : L :=
  ((Algebra.traceForm K L).toDual (traceForm_nondegenerate K L)).symm
    (μ ∘ₗ (LinearMap.toSpanSingleton L V v).restrictScalars K)
private theorem trace_mul_traceCompInvAux (μ : Module.Dual K V) (v : V) (b : L) :
    Algebra.trace K L (traceCompInvAux (L := L) μ v * b) = μ (b • v) := by
  rw [← Algebra.traceForm_apply, traceCompInvAux, LinearMap.BilinForm.apply_toDual_symm_apply]
  simp
private theorem eq_traceCompInvAux {μ : Module.Dual K V} {v : V} {x : L}
    (h : ∀ b : L, Algebra.trace K L (x * b) = μ (b • v)) : x = traceCompInvAux μ v :=
  sub_eq_zero.mp <| (traceForm_nondegenerate K L).1 _ fun b ↦ by
    simp [h, trace_mul_traceCompInvAux]
variable (K L V) in
private noncomputable def traceCompInvFun (μ : Module.Dual K V) : Module.Dual L V where
  toFun := traceCompInvAux μ
  map_add' v w := (eq_traceCompInvAux fun b ↦ by simp [add_mul, trace_mul_traceCompInvAux]).symm
  map_smul' a v := (eq_traceCompInvAux fun b ↦ by
    simp [mul_comm a, mul_assoc, trace_mul_traceCompInvAux, mul_smul]).symm
private theorem traceCompInvFun_apply (μ : Module.Dual K V) (v : V) :
    traceCompInvFun K L V μ v = traceCompInvAux μ v :=
  (rfl)
variable (K L V) in
noncomputable def traceCompEquiv : Module.Dual L V ≃ₗ[K] Module.Dual K V where
  toFun φ := Algebra.trace K L ∘ₗ φ.restrictScalars K
  map_add' φ ψ := by ext; simp
  map_smul' c φ := by ext; simp
  invFun := traceCompInvFun K L V
  left_inv φ := LinearMap.ext fun v ↦ by
    refine (traceCompInvFun_apply _ v).trans (eq_traceCompInvAux fun b ↦ ?_).symm
    simp [mul_comm (φ v) b]
  right_inv μ := LinearMap.ext fun v ↦ by
    simpa [traceCompInvFun_apply] using trace_mul_traceCompInvAux (L := L) μ v 1
@[simp]
theorem traceCompEquiv_apply (φ : Module.Dual L V) (v : V) :
    traceCompEquiv K L V φ v = Algebra.trace K L (φ v) :=
  (rfl)
@[simp]
theorem trace_traceCompEquiv_symm_apply (μ : Module.Dual K V) (v : V) :
    Algebra.trace K L ((traceCompEquiv K L V).symm μ v) = μ v := by
  rw [← traceCompEquiv_apply, LinearEquiv.apply_symm_apply]
omit [Module K V] [IsScalarTower K L V] in
theorem apply_eq_zero_iff_forall_trace_eq_zero (φ : Module.Dual L V) (v : V) :
    φ v = 0 ↔ ∀ b : L, Algebra.trace K L (φ (b • v)) = 0 :=
  ⟨fun h b ↦ by simp [h], fun h ↦ (traceForm_nondegenerate K L).1 (φ v) fun b ↦ by
    simpa [mul_comm] using h b⟩
end Module.Dual
end
end

-- TauCeti.FieldTheory.FunctionField.Differential.Cotrace
section
section
namespace TauCeti
universe u u' v v'
variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F'] [FiniteDimensional F F']
section Cotrace
variable [Algebra.IsSeparable F F'] [FiniteDimensional k k'] [Algebra.IsSeparable k k']
omit [Algebra k k'] [IsScalarTower k k' F'] [Algebra.IsSeparable F F'] [FiniteDimensional k k']
  [Algebra.IsSeparable k k'] in
private noncomputable def traceDual (hF : IsFunctionField k F)
    (ω : Module.Dual k ↥(repartitionSpace k F)) :
    Module.Dual k ↥(relativeRepartitionSpace k F F') := by
  letI := relativeRepartitionSpaceModule (F' := F') hF
  letI := repartitionSpaceModule hF
  letI : IsScalarTower k F ↥(relativeRepartitionSpace k F F') :=
    IsScalarTower.of_algebraMap_smul fun c β ↦ by
      ext P
      rw [congrFun (coe_relativeRepartitionSpaceModule_smul hF (algebraMap k F c) β) P]
      simp only [Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def]
      rw [← IsScalarTower.algebraMap_apply k F F']
  letI : IsScalarTower k F ↥(repartitionSpace k F) :=
    IsScalarTower.of_algebraMap_smul fun c a ↦ by
      ext P
      simp [Algebra.smul_def]
  exact ω.comp ((repartitionTrace k F F' hF).restrictScalars k)
theorem exists_mem_weilDifferentialFiltration_trace_apply_eq (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') {D : Divisor k F} {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hω : ω ∈ weilDifferentialFiltration D) :
    ∃ ω' ∈ weilDifferentialFiltration (Divisor.conorm k' F' D + Divisor.different k' F' hF),
      ∀ β : ↥(relativeRepartitionSpace k F F'),
        Algebra.trace k k' (ω' (relativeRepartitionPullback k k' F F' β)) =
          ω (repartitionTrace k F F' hF β) := by
  set B' := Divisor.conorm k' F' D + Divisor.different k' F' hF
  set V := ↥(repartitionSpace k' F')
  set p := relativeRepartitionPullback k k' F F'
  set N : Submodule k V :=
    ((adeleFiltration B').comap (repartitionSpace k' F').subtype).restrictScalars k with hN
  have hvanish : ∀ β, p β ∈ N → traceDual hF ω β = 0 := fun β hβ ↦ by
    simpa only [traceDual, LinearMap.comp_apply, LinearMap.restrictScalars_apply] using
      weilDifferentialFiltration_apply_eq_zero_of_mem_adeleFiltration hω _
        (repartitionTrace_mem_adeleFiltration hF hF' β hβ)
  set q : ↥(relativeRepartitionSpace k F F') →ₗ[k] V ⧸ N := N.mkQ ∘ₗ p
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨a, rfl⟩ := N.mkQ_surjective x
    obtain ⟨β, hβ⟩ :=
      exists_sub_relativeRepartitionPullback_mem_adeleFiltration (k := k) (F := F) a B'
    refine ⟨β, (Submodule.Quotient.eq N).mpr ?_⟩
    rw [hN, Submodule.restrictScalars_mem, Submodule.mem_comap, ← neg_mem_iff, map_sub, neg_sub]
    exact hβ
  have hker : LinearMap.ker q ≤ LinearMap.ker (traceDual hF ω) := fun β hβ ↦
    hvanish β ((Submodule.Quotient.mk_eq_zero N).mp hβ)
  let μ : Module.Dual k V := (LinearMap.ker q).liftQ (traceDual hF ω) hker ∘ₗ
    (q.quotKerEquivOfSurjective hq).symm.toLinearMap ∘ₗ N.mkQ
  have hμp (β) : μ (p β) = traceDual hF ω β := by
    have hqβ : q β = N.mkQ (p β) := LinearMap.comp_apply _ _ _
    simp only [μ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, ← hqβ,
      LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  have hμN (a : V) (ha : a ∈ N) : μ a = 0 := by
    simp [μ, (Submodule.Quotient.mk_eq_zero N).mpr ha]
  refine ⟨(Module.Dual.traceCompEquiv k k' V).symm μ,
    mem_weilDifferentialFiltration_of_apply_eq_zero (fun a ha ↦ ?_) (fun a ha ↦ ?_),
    fun β ↦ by
      rw [Module.Dual.trace_traceCompEquiv_symm_apply, hμp]
      simp only [traceDual, LinearMap.comp_apply, LinearMap.restrictScalars_apply]⟩
  · refine (Module.Dual.apply_eq_zero_iff_forall_trace_eq_zero (K := k) _ a).mpr fun b ↦ ?_
    rw [Module.Dual.trace_traceCompEquiv_symm_apply]
    exact hμN _ ((adeleFiltration B').smul_mem b ha)
  · refine (Module.Dual.apply_eq_zero_iff_forall_trace_eq_zero (K := k) _ a).mpr fun b ↦ ?_
    rw [Module.Dual.trace_traceCompEquiv_symm_apply]
    obtain ⟨β, hβ⟩ := smul_mem_range_relativeRepartitionPullback (k := k) (F := F) hF' b
      (const_mem_range_relativeRepartitionPullback (F := F) hF' ha)
    obtain ⟨x, hx⟩ := mem_diagonalRepartitions_iff.mp ha
    rw [← hβ, hμp]
    simp only [traceDual, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
    refine weilDifferentialFiltration_apply_eq_zero_of_mem_diagonalRepartitions hω _
      (mem_diagonalRepartitions_iff.mpr ⟨Algebra.trace F F' (b • x), funext fun P ↦ ?_⟩)
    obtain ⟨P', rfl⟩ := Place.restrict_surjective (k := k) (F := F) hF' P
    have hentry := congrArg (fun a : V ↦ (a : Place k' F' → F') P') hβ
    simp only [relativeRepartitionPullback_apply] at hentry
    simp [hentry, ← hx]
omit [Algebra.IsSeparable F F'] in
theorem eq_of_trace_apply_relativeRepartitionPullback_eq (hF' : IsFunctionField k' F')
    {ω₁ ω₂ : Module.Dual k' ↥(repartitionSpace k' F')} (h₁ : ω₁ ∈ weilDifferentialSpace k' F')
    (h₂ : ω₂ ∈ weilDifferentialSpace k' F')
    (h : ∀ β : ↥(relativeRepartitionSpace k F F'),
      Algebra.trace k k' (ω₁ (relativeRepartitionPullback k k' F F' β)) =
        Algebra.trace k k' (ω₂ (relativeRepartitionPullback k k' F F' β))) :
    ω₁ = ω₂ := by
  rw [← sub_eq_zero]
  obtain ⟨C, hC⟩ := mem_weilDifferentialSpace_iff.mp (sub_mem h₁ h₂)
  have hrange (β : ↥(relativeRepartitionSpace k F F')) :
      (ω₁ - ω₂) (relativeRepartitionPullback k k' F F' β) = 0 := by
    refine (Module.Dual.apply_eq_zero_iff_forall_trace_eq_zero (K := k) _ _).mpr fun b ↦ ?_
    obtain ⟨γ, hγ⟩ := smul_mem_range_relativeRepartitionPullback hF' b ⟨β, rfl⟩
    rw [← hγ, LinearMap.sub_apply, map_sub, h, sub_self]
  ext a
  obtain ⟨β, hβ⟩ :=
    exists_sub_relativeRepartitionPullback_mem_adeleFiltration (k := k) (F := F) a C
  have hsplit : a = (a - relativeRepartitionPullback k k' F F' β) +
      relativeRepartitionPullback k k' F F' β := (sub_add_cancel _ _).symm
  rw [hsplit, map_add, hrange,
    weilDifferentialFiltration_apply_eq_zero_of_mem_adeleFiltration hC _ hβ, add_zero,
    LinearMap.zero_apply]
private noncomputable def cotraceAux (hF : IsFunctionField k F) (hF' : IsFunctionField k' F')
    (ω : ↥(weilDifferentialSpace k F)) : Module.Dual k' ↥(repartitionSpace k' F') :=
  (exists_mem_weilDifferentialFiltration_trace_apply_eq (k' := k') (F' := F') hF hF'
    (mem_weilDifferentialSpace_iff.mp ω.2).choose_spec).choose
private theorem cotraceAux_mem (hF : IsFunctionField k F) (hF' : IsFunctionField k' F')
    (ω : ↥(weilDifferentialSpace k F)) : cotraceAux hF hF' ω ∈ weilDifferentialSpace k' F' :=
  weilDifferentialFiltration_le_weilDifferentialSpace _
    (exists_mem_weilDifferentialFiltration_trace_apply_eq (k' := k') (F' := F') hF hF'
      (mem_weilDifferentialSpace_iff.mp ω.2).choose_spec).choose_spec.1
private theorem trace_cotraceAux_apply (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (ω : ↥(weilDifferentialSpace k F))
    (β : ↥(relativeRepartitionSpace k F F')) :
    Algebra.trace k k' (cotraceAux hF hF' ω (relativeRepartitionPullback k k' F F' β)) =
      (ω : Module.Dual k ↥(repartitionSpace k F)) (repartitionTrace k F F' hF β) :=
  (exists_mem_weilDifferentialFiltration_trace_apply_eq (k' := k') (F' := F') hF hF'
    (mem_weilDifferentialSpace_iff.mp ω.2).choose_spec).choose_spec.2 β
variable (k' F') in
noncomputable def weilDifferentialCotrace (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') :
    ↥(weilDifferentialSpace k F) →ₗ[k] ↥(weilDifferentialSpace k' F') where
  toFun ω := ⟨cotraceAux hF hF' ω, cotraceAux_mem hF hF' ω⟩
  map_add' ω₁ ω₂ := Subtype.ext <|
    eq_of_trace_apply_relativeRepartitionPullback_eq (k := k) (F := F) hF'
      (cotraceAux_mem hF hF' _) (add_mem (cotraceAux_mem hF hF' ω₁) (cotraceAux_mem hF hF' ω₂))
      fun β ↦ by
        simp only [trace_cotraceAux_apply, Submodule.coe_add, LinearMap.add_apply, map_add]
  map_smul' c ω := Subtype.ext <|
    eq_of_trace_apply_relativeRepartitionPullback_eq (k := k) (F := F) hF'
      (cotraceAux_mem hF hF' _) (Submodule.smul_of_tower_mem _ c (cotraceAux_mem hF hF' ω))
      fun β ↦ by
        simp only [trace_cotraceAux_apply, Submodule.coe_smul_of_tower, LinearMap.smul_apply,
          map_smul, RingHom.id_apply]
@[simp]
theorem trace_weilDifferentialCotrace_apply (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (ω : ↥(weilDifferentialSpace k F))
    (β : ↥(relativeRepartitionSpace k F F')) :
    Algebra.trace k k' ((weilDifferentialCotrace k' F' hF hF' ω : Module.Dual k' _)
      (relativeRepartitionPullback k k' F F' β)) =
      (ω : Module.Dual k ↥(repartitionSpace k F)) (repartitionTrace k F F' hF β) :=
  trace_cotraceAux_apply hF hF' ω β
theorem eq_weilDifferentialCotrace (hF : IsFunctionField k F) (hF' : IsFunctionField k' F')
    (ω : ↥(weilDifferentialSpace k F)) {ω' : Module.Dual k' ↥(repartitionSpace k' F')}
    (hω' : ω' ∈ weilDifferentialSpace k' F')
    (h : ∀ β : ↥(relativeRepartitionSpace k F F'),
      Algebra.trace k k' (ω' (relativeRepartitionPullback k k' F F' β)) =
        (ω : Module.Dual k ↥(repartitionSpace k F)) (repartitionTrace k F F' hF β)) :
    ω' = weilDifferentialCotrace k' F' hF hF' ω :=
  eq_of_trace_apply_relativeRepartitionPullback_eq hF' hω' (Submodule.coe_mem _) fun β ↦ by
    rw [h, trace_weilDifferentialCotrace_apply]
theorem weilDifferentialCotrace_mem_weilDifferentialFiltration (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (ω : ↥(weilDifferentialSpace k F)) {D : Divisor k F}
    (hD : (ω : Module.Dual k ↥(repartitionSpace k F)) ∈ weilDifferentialFiltration D) :
    (weilDifferentialCotrace k' F' hF hF' ω : Module.Dual k' ↥(repartitionSpace k' F')) ∈
      weilDifferentialFiltration (Divisor.conorm k' F' D + Divisor.different k' F' hF) := by
  obtain ⟨ω', hω', h⟩ := exists_mem_weilDifferentialFiltration_trace_apply_eq (k' := k')
    (F' := F') hF hF' hD
  rwa [← eq_weilDifferentialCotrace hF hF' ω
    (weilDifferentialFiltration_le_weilDifferentialSpace _ hω') h]
@[simp]
theorem weilDifferentialCotrace_eq_zero_iff (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') {ω : ↥(weilDifferentialSpace k F)} :
    weilDifferentialCotrace k' F' hF hF' ω = 0 ↔ ω = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  obtain ⟨x, hx⟩ := Algebra.trace_surjective F F' 1
  refine Subtype.ext (LinearMap.ext fun a ↦ ?_)
  have hβ : (fun P ↦ (a : Place k F → F) P • x) ∈ relativeRepartitionSpace k F F' := by
    have hx' := mem_relativeRepartitionSpace_iff.mp
      (const_mem_relativeRepartitionSpace (k := k) hF x)
    refine mem_relativeRepartitionSpace_iff.mpr <|
      ((mem_repartitionSpace_iff_integers.mp a.2).and hx').mono fun P hP ↦ ?_
    rw [Algebra.smul_def]
    exact (isIntegral_algebraMap (x := (⟨_, hP.1⟩ : P.integers))).mul hP.2
  have htr : repartitionTrace k F F' hF ⟨_, hβ⟩ = a := Subtype.ext <| funext fun P ↦ by
    rw [repartitionTrace_apply, LinearMap.map_smul, hx, smul_eq_mul, mul_one]
  have := trace_weilDifferentialCotrace_apply hF hF' ω ⟨_, hβ⟩
  rw [h, htr] at this
  simpa using this.symm
theorem weilDifferentialCotrace_injective (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') : Function.Injective (weilDifferentialCotrace k' F' hF hF') :=
  (injective_iff_map_eq_zero _).mpr fun _ ↦ (weilDifferentialCotrace_eq_zero_iff hF hF').mp
@[simp]
theorem weilDifferentialCotrace_smul (hF : IsFunctionField k F) (hF' : IsFunctionField k' F')
    (f : F) (ω : ↥(weilDifferentialSpace k F)) :
    letI := weilDifferentialSpaceModule hF
    letI := weilDifferentialSpaceModule hF'
    weilDifferentialCotrace k' F' hF hF' (f • ω) =
      algebraMap F F' f • weilDifferentialCotrace k' F' hF hF' ω := by
  let := weilDifferentialSpaceModule hF
  let := weilDifferentialSpaceModule hF'
  refine Subtype.ext (eq_weilDifferentialCotrace hF hF' (f • ω) (Submodule.coe_mem _)
    fun β ↦ ?_).symm
  have hpull : repartitionMul hF' (algebraMap F F' f) (relativeRepartitionPullback k k' F F' β) =
      relativeRepartitionPullback k k' F F'
        ⟨f • (β : Place k F → F'), smul_mem_relativeRepartitionSpace hF f β.2⟩ :=
    Subtype.ext <| funext fun P' ↦ by simp [Algebra.smul_def]
  rw [coe_weilDifferentialSpaceModule_smul, repartitionDualMul_apply_apply, hpull,
    trace_weilDifferentialCotrace_apply, repartitionTrace_smul,
    coe_weilDifferentialSpaceModule_smul, repartitionDualMul_apply_apply]
theorem conorm_add_different_le_weilDifferentialDivisor (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (hex : IsIntegrallyClosedIn k F)
    (hex' : IsIntegrallyClosedIn k' F') (ω : ↥(weilDifferentialSpace k F)) (hω : ω ≠ 0) :
    Divisor.conorm k' F' (weilDifferentialDivisor hF hex ω.2 (by simpa using hω)) +
        Divisor.different k' F' hF ≤
      weilDifferentialDivisor hF' hex' (weilDifferentialCotrace k' F' hF hF' ω).2
        (by simpa [ZeroMemClass.coe_eq_zero] using hω) :=
  (mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor hF' hex' _ _ _).mp <|
    weilDifferentialCotrace_mem_weilDifferentialFiltration hF hF' ω
      (isGreatest_weilDifferentialDivisor hF hex ω.2 _).1
open AlgebraicGeometry in
@[simp]
theorem weilDifferentialDivisor_weilDifferentialCotrace (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (hex : IsIntegrallyClosedIn k F)
    (hex' : IsIntegrallyClosedIn k' F') (ω : ↥(weilDifferentialSpace k F)) (hω : ω ≠ 0) :
    weilDifferentialDivisor hF' hex' (weilDifferentialCotrace k' F' hF hF' ω).2
        (by simpa [ZeroMemClass.coe_eq_zero] using hω) =
      Divisor.conorm k' F' (weilDifferentialDivisor hF hex ω.2 (by simpa using hω)) +
        Divisor.different k' F' hF := by
  classical
  have hω0 : (ω : Module.Dual k ↥(repartitionSpace k F)) ≠ 0 := by simpa using hω
  have hω'0 : (weilDifferentialCotrace k' F' hF hF' ω : Module.Dual k' ↥(repartitionSpace k' F')) ≠
      0 := by simpa [ZeroMemClass.coe_eq_zero] using hω
  set W := weilDifferentialDivisor hF hex ω.2 hω0
  set B' := Divisor.conorm k' F' W + Divisor.different k' F' hF with hB'
  have hge := conorm_add_different_le_weilDifferentialDivisor hF hF' hex hex' ω hω
  refine le_antisymm (WeilDivisor.le_iff.mpr fun P' ↦ ?_) hge
  by_contra hlt
  rw [not_le] at hlt
  set P := P'.restrict k F
  have hbound : (weilDifferentialCotrace k' F' hF hF' ω : Module.Dual k' _) ∈
      weilDifferentialFiltration (B' + WeilDivisor.ofPoint P') := by
    refine (mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor hF' hex' (Subtype.prop _)
      hω'0 _).mpr
      (WeilDivisor.le_iff.mpr fun Q' ↦ ?_)
    rw [WeilDivisor.coeff_add]
    rcases eq_or_ne Q' P' with rfl | hne
    · rw [WeilDivisor.coeff_ofPoint_self]
      omega
    · rw [WeilDivisor.coeff_ofPoint_of_ne hne, add_zero]
      exact WeilDivisor.coeff_le_coeff hge Q'
  obtain ⟨x, hx, hωx⟩ : ∃ x : F, P.valuation x ≤ WithZero.exp (W.coeff P + 1) ∧
      repartitionDualComponent (ω : Module.Dual k ↥(repartitionSpace k F)) P x ≠ 0 := by
    by_contra! h
    exact absurd ((le_weilDifferentialOrder_iff hF hex ω.2 hω0 P (W.coeff P + 1)).mpr h)
      (not_le.mpr (by rw [← coeff_weilDifferentialDivisor]; exact lt_add_one _))
  obtain ⟨z, hzQ, hzP, htr⟩ :=
    Place.exists_forall_valuation_le_and_trace_eq k F hF' P' (W.coeff P) hx
  have hβ : Pi.single P z ∈ relativeRepartitionSpace k F F' :=
    mem_relativeRepartitionSpace_iff.mpr <| Filter.eventually_cofinite.mpr <|
      (Set.finite_singleton P).subset fun Q hQ ↦ by
      by_contra hQP
      exact hQ (by simp [Pi.single_eq_of_ne hQP, isIntegral_zero])
  have hpull : ((relativeRepartitionPullback k k' F F' ⟨_, hβ⟩ : ↥(repartitionSpace k' F')) :
      Place k' F' → F') ∈ adeleFiltration (B' + WeilDivisor.ofPoint P') := by
    refine mem_adeleFiltration_iff.mpr fun Q' ↦ ?_
    simp only [relativeRepartitionPullback_apply]
    by_cases hQ : Q'.restrict k F = P
    · rw [hQ, Pi.single_eq_same, WeilDivisor.coeff_add, hB', WeilDivisor.coeff_add,
        Divisor.coeff_conorm, Divisor.coeff_different, hQ]
      rcases eq_or_ne Q' P' with rfl | hne
      · rwa [WeilDivisor.coeff_ofPoint_self]
      · rw [WeilDivisor.coeff_ofPoint_of_ne hne, add_zero]
        exact hzQ Q' hQ hne
    · simp [Pi.single_eq_of_ne hQ]
  have htrβ : repartitionTrace k F F' hF ⟨_, hβ⟩ = singleRepartition P x :=
    Subtype.ext <| funext fun Q ↦ by
      simp only [repartitionTrace_apply]
      rcases eq_or_ne Q P with rfl | hQ
      · rw [singleRepartition_self, Pi.single_eq_same, htr]
      · rw [singleRepartition_of_ne hQ, Pi.single_eq_of_ne hQ, map_zero]
  apply hωx
  rw [repartitionDualComponent_apply, ← htrβ, ← trace_weilDifferentialCotrace_apply hF hF' ω,
    weilDifferentialFiltration_apply_eq_zero_of_mem_adeleFiltration hbound _ hpull, map_zero]
theorem trace_finsum_repartitionDualComponent_weilDifferentialCotrace (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (ω : ↥(weilDifferentialSpace k F)) (P : Place k F) (v : F') :
    Algebra.trace k k' (∑ᶠ (P' : Place k' F') (_ : P'.restrict k F = P),
        repartitionDualComponent (weilDifferentialCotrace k' F' hF hF' ω :
          Module.Dual k' ↥(repartitionSpace k' F')) P' v) =
      repartitionDualComponent (ω : Module.Dual k ↥(repartitionSpace k F)) P
        (Algebra.trace F F' v) := by
  classical
  let β : ↥(relativeRepartitionSpace k F F') :=
    ⟨Pi.single P v, mem_relativeRepartitionSpace_iff.mpr <| Filter.eventually_cofinite.mpr <|
      (Set.finite_singleton P).subset fun Q hQ ↦ by
        by_contra hne
        exact hQ (by simp [Pi.single_eq_of_ne (Set.mem_singleton_iff.not.mp hne)])⟩
  have htr : repartitionTrace k F F' hF β = singleRepartition P (Algebra.trace F F' v) :=
    Subtype.ext <| funext fun Q ↦ by
      rw [repartitionTrace_apply]
      rcases eq_or_ne Q P with rfl | hQ
      · simp [β]
      · simp [β, hQ, singleRepartition_of_ne hQ]
  rw [repartitionDualComponent_apply, ← htr, ← trace_weilDifferentialCotrace_apply hF hF' ω β,
    apply_eq_finsum_repartitionDualComponent (weilDifferentialCotrace k' F' hF hF' ω).2]
  congr 1
  refine finsum_congr fun P' ↦ ?_
  rw [relativeRepartitionPullback_apply]
  by_cases hP' : P'.restrict k F = P <;> simp [β, hP']
end Cotrace
section Tower
universe u₀ u₁ u₂ v₀ v₁ v₂
variable {k₀ : Type u₀} {k₁ : Type u₁} {k₂ : Type u₂}
variable {F₀ : Type v₀} {F₁ : Type v₁} {F₂ : Type v₂}
variable [Field k₀] [Field k₁] [Field k₂] [Field F₀] [Field F₁] [Field F₂]
variable [Algebra k₀ k₁] [Algebra k₁ k₂] [Algebra k₀ k₂] [IsScalarTower k₀ k₁ k₂]
variable [Algebra F₀ F₁] [Algebra F₁ F₂] [Algebra F₀ F₂] [IsScalarTower F₀ F₁ F₂]
variable [Algebra k₀ F₀] [Algebra k₁ F₁] [Algebra k₂ F₂]
variable [Algebra k₀ F₁] [Algebra k₁ F₂] [Algebra k₀ F₂]
variable [IsScalarTower k₀ k₁ F₁] [IsScalarTower k₁ k₂ F₂]
variable [IsScalarTower k₀ F₀ F₁] [IsScalarTower k₁ F₁ F₂]
variable [IsScalarTower k₀ k₂ F₂] [IsScalarTower k₀ F₀ F₂]
variable [FiniteDimensional F₀ F₁] [FiniteDimensional F₁ F₂]
variable [FiniteDimensional k₀ k₁] [FiniteDimensional k₁ k₂]
noncomputable local instance (priority := 10) instAlgebraintegersextensionAt734L318 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    Algebra P0.integers E0 :=
  TauCeti.Place.algebraIntegersExtension E0 P0
noncomputable local instance (priority := 10) instIsscalartowerintegersextensionAt734L318 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    IsScalarTower P0.integers F0 E0 :=
  TauCeti.Place.isScalarTowerIntegersExtension E0 P0
private theorem comp_restrict_mem_relativeRepartitionSpace (hF₂ : IsFunctionField k₂ F₂)
    {β : Place k₀ F₀ → F₂} (hβ : β ∈ relativeRepartitionSpace k₀ F₀ F₂) :
    (fun P₁ : Place k₁ F₁ ↦ β (P₁.restrict k₀ F₀)) ∈ relativeRepartitionSpace k₁ F₁ F₂ := by
  have : FiniteDimensional F₀ F₂ := FiniteDimensional.trans F₀ F₁ F₂
  have : Algebra.IsIntegral k₀ k₂ := Algebra.IsIntegral.trans k₁
  refine mem_relativeRepartitionSpace_iff.mpr <| Filter.eventually_cofinite.mpr <|
    ((Filter.eventually_cofinite.mp (mem_relativeRepartitionSpace_iff.mp hβ)).biUnion fun P₀ _ ↦
      Place.finite_setOf_restrict_eq (k' := k₁) (F' := F₁) k₀ F₀ P₀).subset fun P₁ hP₁ ↦
        Set.mem_iUnion₂.mpr ⟨P₁.restrict k₀ F₀, fun hint ↦ hP₁ ?_, rfl⟩
  refine (Place.isIntegral_iff_forall_restrict_eq_mem_integers hF₂ P₁).mpr fun P₂ hP₂ ↦ ?_
  refine (Place.isIntegral_iff_forall_restrict_eq_mem_integers hF₂ _).mp hint P₂ ?_
  rw [← hP₂, Place.restrict_restrict]
omit [IsScalarTower k₀ k₁ k₂] [FiniteDimensional F₀ F₁] [FiniteDimensional k₀ k₁]
  [FiniteDimensional k₁ k₂] in
private theorem trace_comp_mem_relativeRepartitionSpace {β : Place k₀ F₀ → F₂}
    (hβ : β ∈ relativeRepartitionSpace k₀ F₀ F₂) :
    (fun P₀ ↦ Algebra.trace F₁ F₂ (β P₀)) ∈ relativeRepartitionSpace k₀ F₀ F₁ :=
  mem_relativeRepartitionSpace_iff.mpr <| (mem_relativeRepartitionSpace_iff.mp hβ).mono
    fun P₀ h ↦
      have : IsScalarTower P₀.integers F₁ F₂ :=
        .of_algebraMap_eq fun x ↦ IsScalarTower.algebraMap_apply F₀ F₁ F₂ (x : F₀)
      Algebra.isIntegral_trace (L := F₁) h
variable [Algebra.IsSeparable F₀ F₁] [Algebra.IsSeparable F₁ F₂]
variable [Algebra.IsSeparable k₀ k₁] [Algebra.IsSeparable k₁ k₂]
@[simp]
theorem weilDifferentialCotrace_weilDifferentialCotrace (hF₀ : IsFunctionField k₀ F₀)
    (hF₁ : IsFunctionField k₁ F₁) (hF₂ : IsFunctionField k₂ F₂)
    (ω : ↥(weilDifferentialSpace k₀ F₀)) :
    haveI : FiniteDimensional F₀ F₂ := FiniteDimensional.trans F₀ F₁ F₂
    haveI : Algebra.IsSeparable F₀ F₂ := Algebra.IsSeparable.trans F₀ F₁ F₂
    haveI : FiniteDimensional k₀ k₂ := FiniteDimensional.trans k₀ k₁ k₂
    haveI : Algebra.IsSeparable k₀ k₂ := Algebra.IsSeparable.trans k₀ k₁ k₂
    weilDifferentialCotrace k₂ F₂ hF₁ hF₂ (weilDifferentialCotrace k₁ F₁ hF₀ hF₁ ω) =
      weilDifferentialCotrace k₂ F₂ hF₀ hF₂ ω := by
  have : FiniteDimensional F₀ F₂ := FiniteDimensional.trans F₀ F₁ F₂
  have : Algebra.IsSeparable F₀ F₂ := Algebra.IsSeparable.trans F₀ F₁ F₂
  have : FiniteDimensional k₀ k₂ := FiniteDimensional.trans k₀ k₁ k₂
  have : Algebra.IsSeparable k₀ k₂ := Algebra.IsSeparable.trans k₀ k₁ k₂
  refine Subtype.ext (eq_weilDifferentialCotrace hF₀ hF₂ ω (Submodule.coe_mem _) fun β ↦ ?_)
  set β₁ : ↥(relativeRepartitionSpace k₁ F₁ F₂) :=
    ⟨fun P₁ ↦ (β : Place k₀ F₀ → F₂) (P₁.restrict k₀ F₀),
      comp_restrict_mem_relativeRepartitionSpace hF₂ β.2⟩
  have hpull : relativeRepartitionPullback k₀ k₂ F₀ F₂ β =
      relativeRepartitionPullback k₁ k₂ F₁ F₂ β₁ :=
    Subtype.ext <| funext fun P₂ ↦ by
      simp only [relativeRepartitionPullback_apply, β₁, Place.restrict_restrict]
  set γ : ↥(relativeRepartitionSpace k₀ F₀ F₁) :=
    ⟨fun P₀ ↦ Algebra.trace F₁ F₂ ((β : Place k₀ F₀ → F₂) P₀),
      trace_comp_mem_relativeRepartitionSpace β.2⟩
  have htr : repartitionTrace k₁ F₁ F₂ hF₁ β₁ = relativeRepartitionPullback k₀ k₁ F₀ F₁ γ :=
    Subtype.ext <| funext fun P₁ ↦ by
      simp only [repartitionTrace_apply, relativeRepartitionPullback_apply, β₁, γ]
  have htrγ : repartitionTrace k₀ F₀ F₁ hF₀ γ = repartitionTrace k₀ F₀ F₂ hF₀ β :=
    Subtype.ext <| funext fun P₀ ↦ by
      simp only [repartitionTrace_apply, γ, Algebra.trace_trace]
  rw [hpull, ← Algebra.trace_trace (S := k₁), trace_weilDifferentialCotrace_apply, htr,
    trace_weilDifferentialCotrace_apply, htrγ]
end Tower
section Isomorphism
variable {k : Type u} {E F₁ F₂ : Type*} [Field k] [Field E] [Field F₁] [Field F₂]
variable [Algebra k E] [Algebra k F₁] [Algebra k F₂] [i₁ : Algebra E F₁] [i₂ : Algebra E F₂]
variable [IsScalarTower k E F₁] [IsScalarTower k E F₂]
variable [FiniteDimensional E F₁] [FiniteDimensional E F₂]
variable [Algebra.IsSeparable E F₁]
theorem weilDifferentialCotrace_apply_eq_repartitionTrace (hE : IsFunctionField k E)
    (hF₁ : IsFunctionField k F₁) (σ : F₁ ≃ₐ[k] F₂)
    (hσ : ∀ r : E, σ (algebraMap E F₁ r) = algebraMap E F₂ r) (ω : ↥(weilDifferentialSpace k E))
    (β : ↥(relativeRepartitionSpace k E F₂)) (a : ↥(repartitionSpace k F₁))
    (ha : ∀ P : Place k F₁,
      (a : Place k F₁ → F₁) P = σ.symm ((β : Place k E → F₂) ((P.map σ).restrict k E))) :
    (weilDifferentialCotrace k F₁ hE hF₁ ω : Module.Dual k ↥(repartitionSpace k F₁)) a =
      (ω : Module.Dual k ↥(repartitionSpace k E)) (repartitionTrace k E F₂ hE β) := by
  let σE : F₁ ≃ₐ[E] F₂ := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) hσ
  have hres (P : Place k F₁) : (P.map σ).restrict k E = P.restrict k E :=
    Place.restrict_map_restrictScalars P σE
  have hmem : (fun Q ↦ σ.symm ((β : Place k E → F₂) Q)) ∈ relativeRepartitionSpace k E F₁ := by
    refine (comp_restrict_mem_repartitionSpace_iff hF₁).mp ?_
    convert a.2 using 1
    exact funext fun P ↦ by rw [ha, hres]
  have hpull : relativeRepartitionPullback k k E F₁ ⟨_, hmem⟩ = a :=
    Subtype.ext <| funext fun P ↦ by rw [relativeRepartitionPullback_apply, ha, hres]
  have htrace : repartitionTrace k E F₁ hE ⟨_, hmem⟩ = repartitionTrace k E F₂ hE β :=
    Subtype.ext <| funext fun Q ↦ by
      rw [repartitionTrace_apply, repartitionTrace_apply]
      exact Algebra.trace_eq_of_algEquiv σE.symm _
  have h := trace_weilDifferentialCotrace_apply hE hF₁ ω ⟨_, hmem⟩
  rwa [Algebra.trace_self_apply, hpull, htrace] at h
end Isomorphism
end TauCeti
end
end

-- TauCeti.LinearAlgebra.Trace.Prod
section
section
namespace LinearMap
theorem eq_prodMap_add_inl_comp_snd {R A C : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid C] [Module R C]
    {fA : A →ₗ[R] A} {fC : C →ₗ[R] C} (F : (A × C) →ₗ[R] A × C)
    (hinl : F ∘ₗ inl R A C = inl R A C ∘ₗ fA)
    (hsnd : snd R A C ∘ₗ F = fC ∘ₗ snd R A C) :
    F = prodMap fA fC + inl R A C ∘ₗ (fst R A C ∘ₗ F ∘ₗ inr R A C) ∘ₗ snd R A C := by
  have hinl' (a : A) : F (a, 0) = (fA a, 0) := by simpa using congr($hinl a)
  have hsnd' (x : A × C) : (F x).2 = fC x.2 := by simpa using congr($hsnd x)
  ext <;> simp [Prod.mk_zero_zero, hinl', hsnd']
theorem trace_prodMap_add_inl_comp_snd {R A C : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [Module.Free R A] [Module.Finite R A]
    [AddCommGroup C] [Module R C] [Module.Free R C] [Module.Finite R C]
    (fA : A →ₗ[R] A) (fC : C →ₗ[R] C) (u : C →ₗ[R] A) :
    trace R (A × C) (prodMap fA fC + inl R A C ∘ₗ u ∘ₗ snd R A C)
      = trace R A fA + trace R C fC := by
  rw [map_add, trace_prodMap', trace_comp_comm']
  simp [comp_assoc]
end LinearMap
end
end

-- TauCeti.LinearAlgebra.Trace.Exact
section
section
open Module
namespace LinearMap
variable {R M N Q : Type*} [CommRing R]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q]
theorem trace_eq_add_of_exact [Module.Finite R M] [Module.Free R N] [Module.Free R Q]
    {i : N →ₗ[R] M} {π : M →ₗ[R] Q}
    (hi : Function.Injective i) (hπ : Function.Surjective π) (hex : Function.Exact i π)
    {f : M →ₗ[R] M} {fN : N →ₗ[R] N} {fQ : Q →ₗ[R] Q}
    (hN : f ∘ₗ i = i ∘ₗ fN) (hQ : π ∘ₗ f = fQ ∘ₗ π) :
    trace R M f = trace R N fN + trace R Q fQ := by
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective (range_eq_top.mpr hπ)
  obtain ⟨E, hiE, hπE⟩ := hex.splitSurjectiveEquiv hi ⟨s, hs⟩
  have _ : Module.Free R M := Module.Free.of_equiv E.symm
  have _ : Module.Finite R N := Module.Finite.of_surjective
    ((fst R N Q).comp E.toLinearMap) (by
      intro n
      exact ⟨E.symm (n, 0), by simp⟩)
  have _ : Module.Finite R Q := Module.Finite.of_surjective π hπ
  have hi_apply (n : N) : E.symm (n, 0) = i n := by
    simpa using congr($hiE n).symm
  set F : (N × Q) →ₗ[R] N × Q := E.conj f with hF
  have hFapply (x : N × Q) : F x = E (f (E.symm x)) := by
    simp [hF, LinearEquiv.conj_apply]
  have hsnd (m : M) : (E m).2 = π m := by
    simpa using congr($hπE m).symm
  have hinl : F ∘ₗ (inl R N Q) = (inl R N Q) ∘ₗ fN := by
    refine ext fun n ↦ E.symm.injective ?_
    have hfi : f (i n) = i (fN n) := congr($hN n)
    simp only [comp_apply, inl_apply, hFapply, E.symm_apply_apply, hi_apply]
    exact hfi
  have hsnd' : (snd R N Q) ∘ₗ F = fQ ∘ₗ (snd R N Q) := by
    refine ext fun x ↦ ?_
    have h₃ : π (f (E.symm x)) = fQ (π (E.symm x)) := congr($hQ (E.symm x))
    simp only [comp_apply, snd_apply, hFapply, hsnd, h₃]
    rw [← hsnd (E.symm x), E.apply_symm_apply]
  rw [← LinearMap.trace_conj' f E, ← hF,
    eq_prodMap_add_inl_comp_snd (fA := fN) (fC := fQ) F hinl hsnd',
    trace_prodMap_add_inl_comp_snd]
end LinearMap
end
end

-- TauCeti.RingTheory.DedekindDomain.Ideal.QuotientPow
section
section
namespace Ideal
theorem le_comap_mulLeft_pow_succ {B : Type*} [CommSemiring B] {I : Ideal B} {a : B} {n : ℕ}
    (ha : a ∈ I ^ n) : I ≤ Submodule.comap (LinearMap.mulLeft B a) (I ^ (n + 1)) := fun x hx ↦ by
  rw [Submodule.mem_comap, LinearMap.mulLeft_apply, pow_succ]
  exact mul_mem_mul ha hx
variable {B : Type*} [CommRing B] {P : Ideal B} {a : B} {n : ℕ}
theorem mapQ_mulLeft_pow_succ_injective_iff [P.IsMaximal] (ha : a ∈ P ^ n) :
    Function.Injective
        (Submodule.mapQ P (P ^ (n + 1)) (LinearMap.mulLeft B a) (le_comap_mulLeft_pow_succ ha)) ↔
      a ∉ P ^ (n + 1) := by
  rw [injective_iff_map_eq_zero]
  refine ⟨fun h ha' ↦ ?_, fun ha' y hy ↦ ?_⟩
  · refine IsMaximal.ne_top ‹_› ((eq_top_iff_one P).2 ?_)
    refine (Submodule.Quotient.mk_eq_zero P).1 (h _ ?_)
    rwa [Submodule.mapQ_apply, LinearMap.mulLeft_apply, mul_one, Submodule.Quotient.mk_eq_zero]
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [Submodule.mapQ_apply, LinearMap.mulLeft_apply, Submodule.Quotient.mk_eq_zero] at hy
  exact (Submodule.Quotient.mk_eq_zero _).2 ((IsMaximal.mem_pow_mul P hy).resolve_left ha')
theorem exact_mapQ_mulLeft_pow_succ_iff [IsDedekindDomain B] [P.IsPrime] (hP : P ≠ ⊥)
    (ha : a ∈ P ^ n) :
    Function.Exact
        (Submodule.mapQ P (P ^ (n + 1)) (LinearMap.mulLeft B a) (le_comap_mulLeft_pow_succ ha))
        (Submodule.factor (pow_le_pow_right (I := P) (n.le_add_right 1))) ↔
      a ∉ P ^ (n + 1) := by
  simp only [Function.Exact, (Submodule.Quotient.mk_surjective _).forall,
    (Submodule.Quotient.mk_surjective _).exists, Submodule.mapQ_apply, LinearMap.id_apply,
    Submodule.Quotient.mk_eq_zero, Set.mem_range, LinearMap.mulLeft_apply, Submodule.Quotient.eq]
  refine ⟨fun h ha' ↦ ?_, fun ha' u ↦ ⟨fun hu ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩⟩
  · obtain ⟨u, hu, hu'⟩ := exists_mem_pow_notMem_pow_succ P hP IsPrime.ne_top' n
    obtain ⟨x, hx⟩ := (h u).1 hu
    exact hu' ((Submodule.sub_mem_iff_right _ (mul_mem_right x _ ha')).1 hx)
  · obtain ⟨x, w, hw, rfl⟩ := exists_mul_add_mem_pow_succ hP a u ha ha' hu
    exact ⟨x, by rwa [sub_add_cancel_left, neg_mem_iff]⟩
  · exact (Submodule.sub_mem_iff_right _ (mul_mem_right x _ ha)).1 (pow_le_pow_right n.le_succ hx)
end Ideal
end
end

-- TauCeti.RingTheory.Trace.QuotientPow
section
section
open Module
namespace Algebra
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [IsDedekindDomain B]
variable {p : Ideal A} [p.IsMaximal] {P : Ideal B} [P.IsMaximal]
noncomputable local instance instFieldAt738L5 {R0 : Type*} [CommRing R0] (J0 : Ideal R0) [J0.IsMaximal] :
    Field (R0 ⧸ J0) := Ideal.Quotient.field J0
private theorem trace_quotient_pow_succ_mk [Module.Finite A B] (hP : P ≠ ⊥) (n : ℕ)
    [Algebra (A ⧸ p) (B ⧸ P ^ (n + 1))] [IsScalarTower A (A ⧸ p) (B ⧸ P ^ (n + 1))]
    [Algebra (A ⧸ p) (B ⧸ P ^ n)] [IsScalarTower A (A ⧸ p) (B ⧸ P ^ n)]
    [Algebra (A ⧸ p) (B ⧸ P)] [IsScalarTower A (A ⧸ p) (B ⧸ P)] (z : B) :
    Algebra.trace (A ⧸ p) (B ⧸ P ^ (n + 1)) (Ideal.Quotient.mk _ z) =
      Algebra.trace (A ⧸ p) (B ⧸ P) (Ideal.Quotient.mk _ z) +
        Algebra.trace (A ⧸ p) (B ⧸ P ^ n) (Ideal.Quotient.mk _ z) := by
  have := Module.Finite.of_restrictScalars_finite A (A ⧸ p) (B ⧸ P ^ (n + 1))
  obtain ⟨a, ha, ha'⟩ := Ideal.exists_mem_pow_notMem_pow_succ P hP Ideal.IsPrime.ne_top' n
  have hsurj : Function.Surjective (algebraMap A (A ⧸ p)) :=
    Ideal.Quotient.algebraMap_eq p ▸ Ideal.Quotient.mk_surjective
  let g := Submodule.mapQ P (P ^ (n + 1)) (LinearMap.mulLeft B a)
    (Ideal.le_comap_mulLeft_pow_succ ha)
  let π := Submodule.factor (Ideal.pow_le_pow_right (I := P) (n.le_add_right 1))
  let i := (g.restrictScalars A).extendScalarsOfSurjective hsurj
  let pi := (π.restrictScalars A).extendScalarsOfSurjective hsurj
  have hi : ⇑i = g := funext fun _ ↦ by
    rw [LinearMap.extendScalarsOfSurjective_apply, LinearMap.restrictScalars_apply]
  have hpi : ⇑pi = π := funext fun _ ↦ by
    rw [LinearMap.extendScalarsOfSurjective_apply, LinearMap.restrictScalars_apply]
  simp only [Algebra.trace_apply]
  refine LinearMap.trace_eq_add_of_exact (i := i) (π := pi) ?_ ?_ ?_ ?_ ?_
  · rw [hi]; exact (Ideal.mapQ_mulLeft_pow_succ_injective_iff ha).2 ha'
  · rw [hpi]; exact Submodule.factor_surjective _
  · rw [hi, hpi]; exact (Ideal.exact_mapQ_mulLeft_pow_succ_iff hP ha).2 ha'
  all_goals simp only [LinearMap.ext_iff, LinearMap.comp_apply, Algebra.coe_lmul_eq_mul,
    LinearMap.mul_apply', hi, hpi, ← Ideal.Quotient.algebraMap_eq, ← Algebra.smul_def, map_smul,
    implies_true]
theorem trace_quotient_pow_mk [Module.Finite A B] (hP : P ≠ ⊥) (n : ℕ)
    [instA : Algebra (A ⧸ p) (B ⧸ P ^ n)] [instT : IsScalarTower A (A ⧸ p) (B ⧸ P ^ n)]
    [Algebra (A ⧸ p) (B ⧸ P)] [IsScalarTower A (A ⧸ p) (B ⧸ P)] (z : B) :
    Algebra.trace (A ⧸ p) (B ⧸ P ^ n) (Ideal.Quotient.mk _ z) =
      n • Algebra.trace (A ⧸ p) (B ⧸ P) (Ideal.Quotient.mk _ z) := by
  induction n generalizing instA instT with
  | zero =>
      have hz : z ∈ P ^ 0 := by simp
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr hz]
  | succ n ih =>
      have : Nontrivial (B ⧸ P ^ (n + 1)) := Ideal.Quotient.nontrivial_iff.mpr <|
        ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (Ideal.pow_le_self n.succ_ne_zero)
      have hcomap : p ≤ Ideal.comap (algebraMap A B) (P ^ n) :=
        (Ideal.comap_eq_of_scalar_tower_quotient (algebraMap (A ⧸ p) _).injective).ge.trans
          (Ideal.comap_mono (Ideal.pow_le_pow_right n.le_succ))
      let _ : Algebra (A ⧸ p) (B ⧸ P ^ n) := Ideal.Quotient.algebraQuotientOfLEComap hcomap
      have _ : IsScalarTower A (A ⧸ p) (B ⧸ P ^ n) := .of_algebraMap_eq fun x ↦ by
        rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.algebraMap_eq]
        exact Ideal.quotientMap_mk.symm
      rw [trace_quotient_pow_succ_mk hP n z, ih, succ_nsmul']
end Algebra
end
end

-- TauCeti.RingTheory.DedekindDomain.Different
section
section
open Module
open scoped nonZeroDivisors
noncomputable local instance instLiftalgebraAt739L3 (R0 : Type*) [CommRing R0] (K0 : Type*) [Field K0]
    [Algebra R0 K0] [FaithfulSMul R0 K0] : Algebra (FractionRing R0) K0 :=
  FractionRing.liftAlgebra R0 K0
noncomputable local instance instIsscalartower_liftalgebraAt739L3 (R0 : Type*) [CommRing R0] (K0 : Type*) [Field K0]
    [Algebra R0 K0] [FaithfulSMul R0 K0] : IsScalarTower R0 (FractionRing R0) K0 :=
  FractionRing.isScalarTower_liftAlgebra R0 K0
namespace TauCeti
variable (A : Type*) {B : Type*} [CommRing A] [CommRing B] [Algebra A B]
variable [IsDedekindDomain A] [IsDedekindDomain B] [Module.IsTorsionFree A B] [Module.Finite A B]
noncomputable local instance instFieldAt739L7 {R0 : Type*} [CommRing R0] (J0 : Ideal R0) [J0.IsMaximal] :
    Field (R0 ⧸ J0) := Ideal.Quotient.field J0
theorem pow_dvd_differentIdeal_iff_of_isCoprime
    [Algebra.IsSeparable (FractionRing A) (FractionRing B)]
    {p : Ideal A} [p.IsMaximal] (hp : p ≠ ⊥) (P Q : Ideal B) [P.IsMaximal] [P.LiesOver p] {e : ℕ}
    (hPQ : IsCoprime (P ^ e) Q) (hmul : P ^ e * Q = Ideal.map (algebraMap A B) p) :
    P ^ e ∣ differentIdeal A B ↔ ¬ Algebra.IsSeparable (A ⧸ p) (B ⧸ P) ∨ (e : A ⧸ p) = 0 := by
  have hPbot : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp P
  have hQle : p ≤ Ideal.comap (algebraMap A B) Q := by
    rw [← Ideal.map_le_iff_le_comap, ← hmul]; exact Ideal.mul_le_right
  have hPle : p ≤ Ideal.comap (algebraMap A B) (P ^ e) := by
    rw [← Ideal.map_le_iff_le_comap, ← hmul]; exact Ideal.mul_le_left
  let instQ : Algebra (A ⧸ p) (B ⧸ Q) := Ideal.Quotient.algebraQuotientOfLEComap hQle
  have : IsScalarTower A (A ⧸ p) (B ⧸ Q) := .of_algebraMap_eq' rfl
  let instPe : Algebra (A ⧸ p) (B ⧸ P ^ e) := Ideal.Quotient.algebraQuotientOfLEComap hPle
  have : IsScalarTower A (A ⧸ p) (B ⧸ P ^ e) := .of_algebraMap_eq' rfl
  have : Module.Finite (A ⧸ p) (B ⧸ Q) := .of_restrictScalars_finite A _ _
  have : Module.Finite (A ⧸ p) (B ⧸ P ^ e) := .of_restrictScalars_finite A _ _
  have : Module.Finite (A ⧸ p) (B ⧸ P) := .of_restrictScalars_finite A _ _
  let ee : (B ⧸ Ideal.map (algebraMap A B) p) ≃ₐ[A ⧸ p] ((B ⧸ P ^ e) × B ⧸ Q) :=
    { __ := (Ideal.quotEquivOfEq hmul.symm).trans
        (Ideal.quotientMulEquivQuotientProd (P ^ e) Q hPQ)
      commutes' := Quotient.ind fun _ ↦ rfl }
  have htr (x : B) (hx : x ∈ Q) : Ideal.Quotient.mk p (Algebra.intTrace A B x) =
      e • Algebra.trace (A ⧸ p) (B ⧸ P) (Ideal.Quotient.mk P x) := by
    have hx₁ : (ee (Ideal.Quotient.mk _ x)).1 = Ideal.Quotient.mk (P ^ e) x := by simp [ee]
    have hx₂ : (ee (Ideal.Quotient.mk _ x)).2 = 0 := by
      simpa [ee, Ideal.Quotient.eq_zero_iff_mem] using hx
    rw [← Algebra.trace_quotient_eq_of_isDedekindDomain, ← Algebra.trace_eq_of_algEquiv ee,
      Algebra.trace_prod_apply, hx₁, hx₂, map_zero, add_zero,
      Algebra.trace_quotient_pow_mk hPbot e x]
  rw [dvd_differentIdeal_iff_forall_intTrace_mem A hp _ Q hmul]
  refine ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩
  · by_contra! hc
    obtain ⟨hsep, he⟩ := hc
    have he₀ : e ≠ 0 := by rintro rfl; simp at he
    obtain ⟨w, hw⟩ : ∃ w, Algebra.trace (A ⧸ p) (B ⧸ P) w ≠ 0 := by
      simpa [LinearMap.ext_iff] using Algebra.trace_ne_zero (A ⧸ p) (B ⧸ P)
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (ee.symm (Ideal.Quotient.mk _ z, 0))
    have hy' := congrArg ee hy
    rw [AlgEquiv.apply_symm_apply] at hy'
    have hyQ : y ∈ Q := by
      simpa [ee, Ideal.Quotient.eq_zero_iff_mem] using congrArg Prod.snd hy'
    have hyP : Ideal.Quotient.mk P y = Ideal.Quotient.mk P z := by
      have : Ideal.Quotient.mk (P ^ e) y = Ideal.Quotient.mk (P ^ e) z := by
        simpa [ee] using congrArg Prod.fst hy'
      exact Ideal.Quotient.eq.mpr (Ideal.pow_le_self he₀ (Ideal.Quotient.eq.mp this))
    have := htr y hyQ
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (h y hyQ), hyP, nsmul_eq_mul] at this
    exact mul_ne_zero he hw this.symm
  · rw [← Ideal.Quotient.eq_zero_iff_mem, htr x hx]
    rcases h with h | h
    · rw [Algebra.trace_eq_zero_of_not_isSeparable h, LinearMap.zero_apply, smul_zero]
    · rw [nsmul_eq_mul, h, zero_mul]
theorem pow_ramificationIdx_dvd_differentIdeal_iff
    [Algebra.IsSeparable (FractionRing A) (FractionRing B)]
    {p : Ideal A} [p.IsMaximal] (hp : p ≠ ⊥) (P : Ideal B) [P.IsMaximal] [P.LiesOver p] :
    P ^ P.ramificationIdx A ∣ differentIdeal A B ↔
      ¬ Algebra.IsSeparable (A ⧸ p) (B ⧸ P) ∨ ((P.ramificationIdx A : ℕ) : A ⧸ p) = 0 := by
  have hp' : Ideal.map (algebraMap A B) p ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective A B)).not.mpr hp
  obtain ⟨Q, h₁, h₂⟩ := Ideal.eq_prime_pow_mul_coprime hp' P
  rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p P hp'] at h₂
  exact pow_dvd_differentIdeal_iff_of_isCoprime A hp P Q
    (Ideal.isCoprime_iff_sup_eq.mpr h₁).pow_left h₂.symm
section Multiplicity
variable [Algebra.IsSeparable (FractionRing A) (FractionRing B)]
variable {p : Ideal A} [p.IsMaximal] (hp : p ≠ ⊥) (P : Ideal B) [P.IsMaximal] [P.LiesOver p]
include hp
theorem ramificationIdx_le_multiplicity_differentIdeal_iff :
    P.ramificationIdx A ≤ multiplicity P (differentIdeal A B) ↔
      ¬ Algebra.IsSeparable (A ⧸ p) (B ⧸ P) ∨ ((P.ramificationIdx A : ℕ) : A ⧸ p) = 0 := by
  rw [← pow_dvd_differentIdeal_iff_le_multiplicity A (Ideal.ne_bot_of_liesOver_of_ne_bot hp P),
    pow_ramificationIdx_dvd_differentIdeal_iff A hp P]
theorem multiplicity_differentIdeal_eq_ramificationIdx_sub_one_iff :
    multiplicity P (differentIdeal A B) = P.ramificationIdx A - 1 ↔
      Algebra.IsSeparable (A ⧸ p) (B ⧸ P) ∧ ((P.ramificationIdx A : ℕ) : A ⧸ p) ≠ 0 := by
  have hle := ramificationIdx_sub_one_le_multiplicity_differentIdeal A hp P
  have hpos := Ideal.ramificationIdx_pos A P
  rw [← not_not (a := Algebra.IsSeparable (A ⧸ p) (B ⧸ P)), ne_eq, ← not_or,
    ← ramificationIdx_le_multiplicity_differentIdeal_iff A hp P]
  omega
end Multiplicity
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Different.Tame
section
section
open IsDedekindDomain
namespace TauCeti
universe u u' v v'
variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k F] [Algebra F F'] [Algebra k k'] [Algebra k' F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F'] [FiniteDimensional F F']
variable [Algebra.IsSeparable F F']
noncomputable local instance (priority := 10) instAlgebraintegersextensionAt740L9 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    Algebra P0.integers E0 :=
  TauCeti.Place.algebraIntegersExtension E0 P0
noncomputable local instance (priority := 10) instIsscalartowerintegersextensionAt740L9 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    IsScalarTower P0.integers F0 E0 :=
  TauCeti.Place.isScalarTowerIntegersExtension E0 P0
namespace Place
variable (k F) (P' : Place k' F')
def IsTame : Prop :=
  Algebra.IsSeparable
      (((P'.restrict k F).integers) ⧸ IsLocalRing.maximalIdeal ((P'.restrict k F).integers))
      (integralClosure ((P'.restrict k F).integers) F' ⧸ (centerIntegralClosure k F P').asIdeal) ∧
    ((ramificationIdx F P' : ℕ) :
      ((P'.restrict k F).integers) ⧸ IsLocalRing.maximalIdeal ((P'.restrict k F).integers)) ≠ 0
@[simp]
theorem isTame_iff :
    IsTame k F P' ↔
      Algebra.IsSeparable
          (((P'.restrict k F).integers) ⧸ IsLocalRing.maximalIdeal ((P'.restrict k F).integers))
          (integralClosure ((P'.restrict k F).integers) F' ⧸
            (centerIntegralClosure k F P').asIdeal) ∧
        ((ramificationIdx F P' : ℕ) :
          ((P'.restrict k F).integers) ⧸ IsLocalRing.maximalIdeal ((P'.restrict k F).integers)) ≠
          0 :=
  Iff.rfl
theorem isTame_iff_isSeparable_residueField :
    IsTame k F P' ↔ Algebra.IsSeparable (P'.restrict k F).ResidueField P'.ResidueField ∧
      ((ramificationIdx F P' : ℕ) : (P'.restrict k F).ResidueField) ≠ 0 := by
  have hS := algebraMap_mem_integers_of_mem_integralClosure k F P'
  have : (centerIntegralClosure k F P').asIdeal.IsMaximal :=
    (centerIntegralClosure k F P').isPrime.isMaximal (centerIntegralClosure k F P').ne_bot
  let _ : Field ((P'.restrict k F).integers ⧸
      IsLocalRing.maximalIdeal (P'.restrict k F).integers) := Ideal.Quotient.field _
  let _ : Field (integralClosure (P'.restrict k F).integers F' ⧸
      (centerIntegralClosure k F P').asIdeal) := Ideal.Quotient.field _
  let e₀ : ((P'.restrict k F).integers ⧸ IsLocalRing.maximalIdeal (P'.restrict k F).integers) ≃+*
      (P'.restrict k F).ResidueField := RingEquiv.refl _
  let e : (integralClosure (P'.restrict k F).integers F' ⧸
      (centerIntegralClosure k F P').asIdeal) ≃+* P'.ResidueField :=
    (Ideal.quotEquivOfEq (by rw [centerIntegralClosure_def])).trans
      (P'.quotientRingEquivResidueField hS)
  have he : (algebraMap (P'.restrict k F).ResidueField P'.ResidueField).comp e₀.toRingHom =
      e.toRingHom.comp (algebraMap ((P'.restrict k F).integers ⧸
        IsLocalRing.maximalIdeal (P'.restrict k F).integers) _) := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun r ↦ ?_)
    simp only [RingHom.comp_apply, Ideal.Quotient.algebraMap_mk_of_liesOver,
      e, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.trans_apply,
      Ideal.quotEquivOfEq_mk, quotientRingEquivResidueField_mk, residueRingHom_apply]
    change algebraMap _ _ (IsLocalRing.residue _ r) = _
    rw [IsLocalRing.ResidueField.algebraMap_residue]
    exact congrArg _ (Subtype.ext (by simp [IsScalarTower.algebraMap_apply _ F F']))
  rw [isTame_iff]
  exact and_congr (Algebra.IsSeparable.iff_of_equiv_equiv e₀ e he) Iff.rfl
def IsWild : Prop :=
  ¬ IsTame k F P'
@[simp]
theorem isWild_iff :
    IsWild k F P' ↔
      ¬ Algebra.IsSeparable
          (((P'.restrict k F).integers) ⧸ IsLocalRing.maximalIdeal ((P'.restrict k F).integers))
          (integralClosure ((P'.restrict k F).integers) F' ⧸
            (centerIntegralClosure k F P').asIdeal) ∨
        ((ramificationIdx F P' : ℕ) :
          ((P'.restrict k F).integers) ⧸ IsLocalRing.maximalIdeal ((P'.restrict k F).integers)) =
          0 := by
  rw [IsWild, IsTame, not_and_or, not_not]
theorem isTame_of_residueField_charZero [CharZero (P'.restrict k F).ResidueField] :
    IsTame k F P' := by
  classical
  have _ : (centerIntegralClosure k F P').asIdeal.IsMaximal :=
    (centerIntegralClosure k F P').isPrime.isMaximal (centerIntegralClosure k F P').ne_bot
  let _ : Field (((P'.restrict k F).integers) ⧸
      IsLocalRing.maximalIdeal ((P'.restrict k F).integers)) :=
    Ideal.Quotient.field _
  have _ : CharZero (((P'.restrict k F).integers) ⧸
      IsLocalRing.maximalIdeal ((P'.restrict k F).integers)) :=
    ‹CharZero (P'.restrict k F).ResidueField›
  have _ : CharZero (IsLocalRing.maximalIdeal ((P'.restrict k F).integers)).ResidueField :=
    charZero_of_injective_algebraMap
      (algebraMap (((P'.restrict k F).integers) ⧸
        IsLocalRing.maximalIdeal ((P'.restrict k F).integers)) _).injective
  exact ⟨Algebra.HasSeparableResidueFieldsAt.isSeparable_quotient _ _,
    Nat.cast_ne_zero.mpr (P'.ramificationIdx_pos F).ne'⟩
theorem isTame_iff_not_dvd_ramificationIdx [PerfectField k] (hF : IsFunctionField k F) (p : ℕ)
    [CharP k p] : IsTame k F P' ↔ ¬ p ∣ ramificationIdx F P' := by
  classical
  have _ : (centerIntegralClosure k F P').asIdeal.IsMaximal :=
    (centerIntegralClosure k F P').isPrime.isMaximal (centerIntegralClosure k F P').ne_bot
  let _ : Field (((P'.restrict k F).integers) ⧸
      IsLocalRing.maximalIdeal ((P'.restrict k F).integers)) :=
    Ideal.Quotient.field _
  have _ : FiniteDimensional k (P'.restrict k F).ResidueField :=
    Place.finiteDimensional_residueField (P'.restrict k F) hF
  have _ : PerfectField (((P'.restrict k F).integers) ⧸
      IsLocalRing.maximalIdeal ((P'.restrict k F).integers)) :=
    Algebra.IsAlgebraic.perfectField (L := (P'.restrict k F).ResidueField) k
  have _ : Algebra.IsAlgebraic (((P'.restrict k F).integers) ⧸
      IsLocalRing.maximalIdeal ((P'.restrict k F).integers))
      (IsLocalRing.maximalIdeal ((P'.restrict k F).integers)).ResidueField :=
    isAlgebraic_of_isFractionRing
      (((P'.restrict k F).integers) ⧸ IsLocalRing.maximalIdeal ((P'.restrict k F).integers))
      (((P'.restrict k F).integers) ⧸ IsLocalRing.maximalIdeal ((P'.restrict k F).integers))
      (((P'.restrict k F).integers) ⧸ IsLocalRing.maximalIdeal ((P'.restrict k F).integers))
      (IsLocalRing.maximalIdeal ((P'.restrict k F).integers)).ResidueField
  have _ : PerfectField
      (IsLocalRing.maximalIdeal ((P'.restrict k F).integers)).ResidueField :=
    Algebra.IsAlgebraic.perfectField
      (((P'.restrict k F).integers) ⧸ IsLocalRing.maximalIdeal ((P'.restrict k F).integers))
  have _ : CharP (((P'.restrict k F).integers) ⧸
      IsLocalRing.maximalIdeal ((P'.restrict k F).integers)) p :=
    charP_of_injective_algebraMap
      (algebraMap k (P'.restrict k F).ResidueField).injective p
  rw [isTame_iff, and_iff_right (Algebra.HasSeparableResidueFieldsAt.isSeparable_quotient _ _),
    Ne, CharP.cast_eq_zero_iff _ p]
theorem isTame_of_charZero [CharZero k] : IsTame k F P' :=
  have _ : CharZero (P'.restrict k F).ResidueField :=
    charZero_of_injective_algebraMap (algebraMap k (P'.restrict k F).ResidueField).injective
  isTame_of_residueField_charZero k F P'
theorem ramificationIdx_le_differentExponent_iff :
    ramificationIdx F P' ≤ differentExponent k F P' ↔ IsWild k F P' := by
  have hS := algebraMap_mem_integers_of_mem_integralClosure k F P'
  have hpbot : IsLocalRing.maximalIdeal ((P'.restrict k F).integers) ≠ ⊥ :=
    IsDiscreteValuationRing.not_a_field _
  have hmax : (centerIntegralClosure k F P').asIdeal.IsMaximal :=
    (centerIntegralClosure k F P').isPrime.isMaximal (centerIntegralClosure k F P').ne_bot
  have hidx : (centerIntegralClosure k F P').asIdeal.ramificationIdx
      ((P'.restrict k F).integers) = ramificationIdx F P' := by
    rw [centerIntegralClosure_def]
    exact (ramificationIdx_eq_ramificationIdx_center
      (R := ((P'.restrict k F).integers)) k F P' hS).symm
  rw [isWild_iff, differentExponent_def, ← hidx]
  exact ramificationIdx_le_multiplicity_differentIdeal_iff _ hpbot _
theorem ramificationIdx_eq_differentExponent_add_one_iff :
    ramificationIdx F P' = differentExponent k F P' + 1 ↔ IsTame k F P' := by
  have hle := ramificationIdx_le_differentExponent_add_one k F P'
  have hiff : ramificationIdx F P' = differentExponent k F P' + 1 ↔
      ¬ ramificationIdx F P' ≤ differentExponent k F P' := ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
  rw [hiff, ramificationIdx_le_differentExponent_iff, IsWild, not_not]
theorem ramificationIdx_eq_one_and_isSeparable_iff_isUnramifiedAt :
    (ramificationIdx F P' = 1 ∧
      Algebra.IsSeparable (P'.restrict k F).ResidueField P'.ResidueField) ↔
      Algebra.IsUnramifiedAt ((P'.restrict k F).integers)
      (centerIntegralClosure k F P').asIdeal := by
  have hle := ramificationIdx_le_differentExponent_add_one k F P'
  have hpos := ramificationIdx_pos F P'
  rw [← differentExponent_eq_zero_iff]
  constructor
  · intro h
    have htame : IsTame k F P' :=
      (isTame_iff_isSeparable_residueField k F P').mpr ⟨h.2, by simp [h.1]⟩
    have := (ramificationIdx_eq_differentExponent_add_one_iff k F P').mpr htame
    have := h.1
    omega
  · intro hd
    have he : ramificationIdx F P' = 1 := by omega
    have htame := (ramificationIdx_eq_differentExponent_add_one_iff k F P').mp (by omega)
    exact ⟨he, ((isTame_iff_isSeparable_residueField k F P').mp htame).1⟩
theorem relativeDegree_eq_one_of_isSepClosed_of_differentExponent_eq_zero
    (P' : Place k F') [IsSepClosed (P'.restrict k F).ResidueField]
    (hd : differentExponent k F P' = 0) :
    relativeDegree k F P' = 1 := by
  have htame : P'.IsTame k F :=
    (P'.ramificationIdx_eq_differentExponent_add_one_iff k F).mp <| by
      have := P'.ramificationIdx_le_differentExponent_add_one k F
      have := P'.ramificationIdx_pos F
      omega
  have hsep := (P'.isTame_iff k F).mp htame |>.1
  let _ : IsScalarTower k (P'.restrict k F).integers F' := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply (P'.restrict k F).integers F F',
      ← IsScalarTower.algebraMap_apply k (P'.restrict k F).integers F,
      ← IsScalarTower.algebraMap_apply k F F']
  have hconstants : ∀ c : k, algebraMap k F' c ∈
      integralClosure (P'.restrict k F).integers F' := fun c ↦
    (IsIntegral.algebraMap (Algebra.IsIntegral.isIntegral (R := k) c)).tower_top
  let _ : Algebra k (integralClosure (P'.restrict k F).integers F') :=
    ((algebraMap k F').codRestrict _ hconstants).toAlgebra
  let _ : IsScalarTower k (integralClosure (P'.restrict k F).integers F') F' :=
    .of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra (P'.restrict k F).ResidueField
      (integralClosure (P'.restrict k F).integers F' ⧸
        (P'.centerIntegralClosure k F).asIdeal) :=
    Ideal.Quotient.algebraOfLiesOver (P'.centerIntegralClosure k F).asIdeal
      (IsLocalRing.maximalIdeal (P'.restrict k F).integers)
  let _ : Algebra.IsSeparable (P'.restrict k F).ResidueField
      (integralClosure (P'.restrict k F).integers F' ⧸
        (P'.centerIntegralClosure k F).asIdeal) := hsep
  have hsepClosed : IsSepClosed (P'.restrict k F).ResidueField := inferInstance
  let _ : (P'.centerIntegralClosure k F).asIdeal.IsMaximal :=
    (P'.centerIntegralClosure k F).isPrime.isMaximal
      (P'.centerIntegralClosure k F).ne_bot
  let _ : Field ((P'.restrict k F).integers ⧸
      IsLocalRing.maximalIdeal (P'.restrict k F).integers) :=
    Ideal.Quotient.field (IsLocalRing.maximalIdeal (P'.restrict k F).integers)
  let _ : Field (integralClosure (P'.restrict k F).integers F' ⧸
      (P'.centerIntegralClosure k F).asIdeal) :=
    Ideal.Quotient.field (P'.centerIntegralClosure k F).asIdeal
  let _ : IsSepClosed ((P'.restrict k F).integers ⧸
      IsLocalRing.maximalIdeal (P'.restrict k F).integers) :=
    ⟨hsepClosed.splits_of_separable⟩
  rw [P'.relativeDegree_eq_inertiaDeg_center (R := (P'.restrict k F).integers) k F
    (P'.algebraMap_mem_integers_of_mem_integralClosure k F)]
  rw [← P'.centerIntegralClosure_def k F]
  rw [Ideal.inertiaDeg_eq_of_isMaximal (IsLocalRing.maximalIdeal (P'.restrict k F).integers)
      (P'.centerIntegralClosure k F).asIdeal,
    Algebra.finrank_eq_one_iff_bijective_algebraMap]
  exact IsSepClosed.algebraMap_bijective _ _
end Place
namespace Divisor
theorem ramificationIdx_le_coeff_different_iff (hF : IsFunctionField k F) (P' : Place k' F') :
    (Place.ramificationIdx F P' : ℤ) ≤ (different k' F' hF).coeff P' ↔ Place.IsWild k F P' := by
  rw [coeff_different, ← Place.ramificationIdx_le_differentExponent_iff]
  norm_cast
theorem coeff_different_add_one_eq_ramificationIdx_iff (hF : IsFunctionField k F)
    (P' : Place k' F') :
    (different k' F' hF).coeff P' + 1 = (Place.ramificationIdx F P' : ℤ) ↔ Place.IsTame k F P' := by
  rw [coeff_different, ← Place.ramificationIdx_eq_differentExponent_add_one_iff, eq_comm]
  norm_cast
open AlgebraicGeometry
variable (k' F') (hF : IsFunctionField k F)
noncomputable def tameDifferent : Divisor k' F' :=
  Finsupp.ofSupportFinite (fun P' ↦ (Place.ramificationIdx F P' : ℤ) - 1)
    ((different k' F' hF).support.finite_toSet.subset fun P' hP' ↦ by
      have hne : (Place.ramificationIdx F P' : ℤ) - 1 ≠ 0 := hP'
      have hpos := Place.ramificationIdx_pos F P'
      exact mem_support_different_of_one_lt_ramificationIdx k' F' hF (by omega))
@[simp]
theorem coeff_tameDifferent (P' : Place k' F') :
    (tameDifferent k' F' hF).coeff P' = (Place.ramificationIdx F P' : ℤ) - 1 :=
  (rfl)
theorem zero_le_tameDifferent : 0 ≤ tameDifferent k' F' hF := by
  refine WeilDivisor.isEffective_iff_zero_le.mp <| (WeilDivisor.isEffective_iff _).mpr fun P' ↦ ?_
  have := Place.ramificationIdx_pos F P'
  rw [coeff_tameDifferent]
  omega
theorem tameDifferent_le_different : tameDifferent k' F' hF ≤ different k' F' hF := by
  refine WeilDivisor.le_iff.mpr fun P' ↦ ?_
  have := ramificationIdx_le_coeff_different_add_one k' F' hF P'
  rw [coeff_tameDifferent]
  omega
@[simp]
theorem tameDifferent_eq_different_iff :
    tameDifferent k' F' hF = different k' F' hF ↔ ∀ P' : Place k' F', Place.IsTame k F P' := by
  have hcoeff : ∀ A B : WeilDivisor (Place k' F'), A = B ↔
      ∀ Q, WeilDivisor.coeff A Q = WeilDivisor.coeff B Q := by
    intro A B
    exact ⟨fun h Q => congrArg (fun D => WeilDivisor.coeff D Q) h, WeilDivisor.ext⟩
  simp only [← coeff_different_add_one_eq_ramificationIdx_iff hF, hcoeff, coeff_tameDifferent]
  exact forall_congr' fun P' ↦ by omega
end Divisor
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Different.Hurwitz
section
section
namespace TauCeti
universe u u' v v'
section Extension
variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F'] [FiniteDimensional F F']
variable [Algebra.IsSeparable F F'] [FiniteDimensional k k'] [Algebra.IsSeparable k k']
theorem hurwitz_genus_formula (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (hex : IsIntegrallyClosedIn k F)
    (hex' : IsIntegrallyClosedIn k' F') :
    (Module.finrank k k' : ℤ) * (2 * genus k' F' - 2) =
      Module.finrank F F' * (2 * genus k F - 2) +
        Module.finrank k k' * Divisor.degree (Divisor.different k' F' hF) := by
  obtain ⟨ω, hωmem, hω0⟩ := (Submodule.ne_bot_iff _).mp (weilDifferentialSpace_ne_bot hF hex)
  have hω : (⟨ω, hωmem⟩ : ↥(weilDifferentialSpace k F)) ≠ 0 := by simpa using hω0
  have h := congrArg Divisor.degree
    (weilDifferentialDivisor_weilDifferentialCotrace hF hF' hex hex' _ hω)
  rw [degree_weilDifferentialDivisor, map_add] at h
  rw [h, mul_add, Divisor.finrank_mul_degree_conorm _ _ hF, degree_weilDifferentialDivisor]
theorem hurwitz_genus_formula_geometricDegree (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (hex : IsIntegrallyClosedIn k F)
    (hex' : IsIntegrallyClosedIn k' F') :
    2 * (genus k' F' : ℤ) - 2 =
      geometricDegree F k' F' * (2 * genus k F - 2) +
        Divisor.degree (Divisor.different k' F' hF) := by
  have hpos : (0 : ℤ) < Module.finrank k k' := by exact_mod_cast Module.finrank_pos
  refine mul_left_cancel₀ hpos.ne' ?_
  rw [hurwitz_genus_formula hF hF' hex hex',
    finrank_eq_geometricDegree_mul_finrank_of_finrank_constantCompositum_eq F k' F'
      (finrank_constantCompositum_eq_finrank_of_isSeparable F k' F' hex)]
  push_cast
  ring
theorem geometricDegree_mul_add_degree_tameDifferent_le (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (hex : IsIntegrallyClosedIn k F)
    (hex' : IsIntegrallyClosedIn k' F') :
    geometricDegree F k' F' * (2 * genus k F - 2) +
        Divisor.degree (Divisor.tameDifferent k' F' hF) ≤ 2 * (genus k' F' : ℤ) - 2 := by
  rw [hurwitz_genus_formula_geometricDegree hF hF' hex hex']
  exact (add_le_add_iff_left _).mpr
    (Divisor.degree_le_of_le (Divisor.tameDifferent_le_different k' F' hF))
theorem two_mul_genus_sub_two_eq_iff_forall_isTame (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (hex : IsIntegrallyClosedIn k F)
    (hex' : IsIntegrallyClosedIn k' F') :
    2 * (genus k' F' : ℤ) - 2 =
        geometricDegree F k' F' * (2 * genus k F - 2) +
          Divisor.degree (Divisor.tameDifferent k' F' hF) ↔
      ∀ P' : Place k' F', Place.IsTame k F P' := by
  rw [hurwitz_genus_formula_geometricDegree hF hF' hex hex', add_right_inj,
    ← Divisor.tameDifferent_eq_different_iff k' F' hF]
  exact ⟨fun h ↦ Divisor.eq_of_le_of_degree_eq hF'
    (Divisor.tameDifferent_le_different k' F' hF) h.symm, fun h ↦ by rw [h]⟩
theorem genus_le_genus (hF : IsFunctionField k F) (hF' : IsFunctionField k' F')
    (hex : IsIntegrallyClosedIn k F) (hex' : IsIntegrallyClosedIn k' F') :
    genus k F ≤ genus k' F' := by
  have h := hurwitz_genus_formula_geometricDegree hF hF' hex hex'
  have hn : (1 : ℤ) ≤ geometricDegree F k' F' := by
    exact_mod_cast geometricDegree_pos F k' F'
  have hd := Divisor.zero_le_degree_different k' F' hF
  rcases Nat.eq_zero_or_pos (genus k F) with hg | hg
  · simp [hg]
  · have hg' : (0 : ℤ) ≤ 2 * genus k F - 2 := by omega
    have := mul_le_mul_of_nonneg_right hn hg'
    omega
end Extension
section RatFunc
variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
variable [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
variable [Algebra.IsSeparable (RatFunc k) F]
theorem hurwitz_genus_formula_ratFunc (hex : IsIntegrallyClosedIn k F) :
    2 * (genus k F : ℤ) - 2 =
      -2 * Module.finrank (RatFunc k) F +
        Divisor.degree (Divisor.different k F (IsFunctionField.ratFunc k)) := by
  have hF : IsFunctionField k F := isFunctionField_iff_functionField.mpr inferInstance
  rw [hurwitz_genus_formula_geometricDegree (IsFunctionField.ratFunc k) hF inferInstance hex,
    geometricDegree_eq_finrank, genus_ratFunc]
  ring
theorem different_ne_zero_of_one_lt_finrank (hex : IsIntegrallyClosedIn k F)
    (h : 1 < Module.finrank (RatFunc k) F) :
    Divisor.different k F (IsFunctionField.ratFunc k) ≠ 0 := by
  intro hD
  have hg := hurwitz_genus_formula_ratFunc hex
  rw [hD, map_zero] at hg
  have : (1 : ℤ) < Module.finrank (RatFunc k) F := by exact_mod_cast h
  omega
end RatFunc
end TauCeti
end
end
