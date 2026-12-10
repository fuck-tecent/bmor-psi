import Mathlib

/-!
# Unramifiedness criterion via derivations into residue fields (PG4 for N3)
-/

open TensorProduct

namespace ParshinFibre.NodeUnram

theorem unram_of_derivations (A T : Type) [CommRing A] [CommRing T] [Algebra A T]
    [Algebra.FiniteType A T]
    (H : ∀ (q : Ideal T) [q.IsPrime] (D : Derivation A T q.ResidueField), D = 0) :
    Algebra.FormallyUnramified A T := by
  rw [← Algebra.unramifiedLocus_eq_univ_iff, Algebra.unramifiedLocus_eq_compl_support]
  refine Set.eq_univ_of_forall fun p => ?_
  intro hp
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct] at hp
  let K := p.asIdeal.ResidueField
  have hall : ∀ φ : Module.Dual K (K ⊗[T] Ω[T⁄A]), φ = 0 := by
    intro φ
    let ℓ : Ω[T⁄A] →ₗ[T] K :=
      (φ.restrictScalars T) ∘ₗ (TensorProduct.mk T K Ω[T⁄A] 1)
    have hD : ℓ.compDer (KaehlerDifferential.D A T) = 0 := H p.asIdeal _
    have hℓ : ℓ = 0 := by
      refine LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation A T) fun t => ?_
      have := congrArg (fun D : Derivation A T K => D t) hD
      simpa using this
    refine LinearMap.ext fun v => ?_
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul c ω =>
      have h1 : c ⊗ₜ[T] ω = c • ((1 : K) ⊗ₜ[T] ω) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have h2 : φ ((1 : K) ⊗ₜ[T] ω) = 0 := by
        have := congrArg (fun g : Ω[T⁄A] →ₗ[T] K => g ω) hℓ
        simpa [ℓ] using this
      rw [h1, map_smul, h2, smul_zero]; rfl
    | add x y hx hy => simp_all
  obtain ⟨v, hv⟩ := exists_ne (0 : K ⊗[T] Ω[T⁄A])
  apply hv
  rw [← Module.forall_dual_apply_eq_zero_iff K v]
  intro φ
  rw [hall φ]; rfl

theorem derivations_zero_of_field (A T : Type) [CommRing A] [CommRing T] [Algebra A T]
    (q : Ideal T) [q.IsPrime] (L : Type) [Field L] [Algebra T L] [Algebra A L]
    [IsScalarTower A T L] (hker : RingHom.ker (algebraMap T L) = q)
    (H : ∀ D : Derivation A T L, D = 0) (D : Derivation A T q.ResidueField) : D = 0 := by
  have h1 : q ≤ RingHom.ker (algebraMap T L) := hker.ge
  have h2 : q.primeCompl ≤ (IsUnit.submonoid L).comap (algebraMap T L) := by
    intro t ht
    have : algebraMap T L t ≠ 0 := by
      intro h0
      exact ht (hker ▸ (RingHom.mem_ker.mpr h0))
    exact (isUnit_iff_ne_zero.mpr this)
  let ι : q.ResidueField →+* L := Ideal.ResidueField.lift q (algebraMap T L) h1 h2
  let ιl : q.ResidueField →ₗ[T] L :=
    { toFun := ι
      map_add' := map_add ι
      map_smul' := fun t x => by
        rw [Algebra.smul_def, map_mul, Ideal.ResidueField.lift_algebraMap, RingHom.id_apply,
          Algebra.smul_def] }
  have h0 : ιl.compDer D = 0 := H _
  ext t
  have := congrArg (fun E : Derivation A T L => E t) h0
  have h3 : ι (D t) = 0 := this
  exact ι.injective (h3.trans (map_zero ι).symm)

end ParshinFibre.NodeUnram
