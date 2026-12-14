import Main
import Conjectures.EmberEdisonNumberTheory.RayClassModulusProjection.ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassIdealModulusProjection

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Naganori Yamaguchi.
https://github.com/AxiomMath/DedekindZetaZeroFree
-/

theorem Conjectures.EmberEdisonNumberTheory.RayClassModulusProjection :
    (∀ (K : Type*) [Field K] [NumberField K],
    let V := IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)
    let F := FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K
    let M := (V →₀ ℕ) × Finset {v : NumberField.InfinitePlace K // v.IsReal}
    let I : M → Subgroup Fˣ := fun m => {
      carrier := {J | ∀ v : V, v ∈ m.1.support →
        FractionalIdeal.count K v (J : F) = 0}
      one_mem' := fun v _ => FractionalIdeal.count_one K v
      mul_mem' := by
        intro J L hJ hL v hv
        rw [Units.val_mul, FractionalIdeal.count_mul K v (Units.ne_zero J) (Units.ne_zero L),
          hJ v hv, hL v hv, add_zero]
      inv_mem' := by
        intro J hJ v hv
        rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv K v, hJ v hv, neg_zero] }
    let R : M → Subgroup Fˣ := fun m => Subgroup.closure {J | ∃ x : Kˣ,
      ((∀ v : V, v ∈ m.1.support →
        let A := v.adicCompletionIntegers K
        Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x ∈
          Subgroup.map A.units.subtype
            (((Units.map (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal A) ^ m.1 v)).toMonoidHom).comp
              A.toSubmonoid.unitsEquivUnitsType.toMonoidHom).ker))
       ∧ (∀ v ∈ m.2, 0 < v.1.embedding_of_isReal v.2 (x : K))) ∧
      toPrincipalIdeal (NumberField.RingOfIntegers K) K x = J}
    ∀ m n : M, ((∀ v : V, m.1 v ≤ n.1 v) ∧ m.2 ⊆ n.2) →
      ∃ h : I n ≤ I m,
        ∃ f : (I n ⧸ (R n).comap (I n).subtype) →* (I m ⧸ (R m).comap (I m).subtype),
          ∀ J : I n, f (QuotientGroup.mk J) = QuotientGroup.mk (Subgroup.inclusion h J)) := by
  intro K _ _
  dsimp only
  intro m n h
  let m' : ClassFieldTheory.RayClassModulus K := ⟨m.1, m.2⟩
  let n' : ClassFieldTheory.RayClassModulus K := ⟨n.1, n.2⟩
  have hmn : m' ≤ n' := (ClassFieldTheory.RayClassModulus.le_iff m' n').2 h
  refine ⟨ClassFieldTheory.rayPrimeToIdeals_antitone hmn,
    ClassFieldTheory.rayClassIdealModulusProjection K hmn, ?_⟩
  intro J
  rfl
