import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.RepresentationTheory.Character
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.NumberTheory.EulerProduct.ExpLog
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.Ideal.Over
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Tactic.Ring

/-
Based on the Alpöge–Anonymous–Claude formal proofs, readable edition, distributed
under Apache-2.0 by AndrewVSutherland/alpoge-anon-claude at revision
91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14. The original modules are identified
below. The modules are inlined, unused branches are dropped, and the final
Dedekind zeta identity takes only local Euler factors and a product limit.
See the accompanying MIT_SOURCE.md and Apache-2.0 license.
-/

section

/- Upstream module P.ArtinLFunctions.GaloisRepresentations.IsFrobeniusAt -/











namespace ArtinLSeries

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {V : Type} [AddCommGroup V] [Module ℂ V]

def inertiaInvariants (ρ : Representation ℂ (L ≃ₐ[K] L) V) (Q : Ideal (𝓞 L)) :
    Submodule ℂ V :=
  Representation.invariants (ρ.comp (Q.inertia (L ≃ₐ[K] L)).subtype)

def IsFrobeniusAt (v : HeightOneSpectrum (𝓞 K)) (σ : L ≃ₐ[K] L) (Q : Ideal (𝓞 L)) : Prop :=
  ∀ x : 𝓞 L, σ • x - x ^ Nat.card (𝓞 K ⧸ v.asIdeal) ∈ Q

def IsEulerFactor (ρ : Representation ℂ (L ≃ₐ[K] L) V) (v : HeightOneSpectrum (𝓞 K))
    (P : ℂ → ℂ) : Prop :=
  ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧
    ∃ σ : L ≃ₐ[K] L, IsFrobeniusAt v σ Q ∧
      ∃ A : Module.End ℂ (inertiaInvariants ρ Q),
        (∀ x : inertiaInvariants ρ Q, (A x : V) = ρ σ x) ∧
        ∀ z : ℂ, P z = LinearMap.det (1 - z • A)

end

end ArtinLSeries

end

section

/- Upstream module P.ArtinLFunctions.BrauerInduction.ArtinLSeriesCondition -/







namespace ArtinLSeries

open scoped Classical

open Module

variable {G : Type*} [Group G] [Fintype G]

noncomputable def subtypeToMonoidHom (H : Subgroup G) (f : H → ℂ) (g : G) : ℂ :=
  (Nat.card H : ℂ)⁻¹ * ∑ x : G, if h : x⁻¹ * g * x ∈ H then f ⟨x⁻¹ * g * x, h⟩ else 0

noncomputable def artinLSeries_3 (H : Subgroup G) (ψ : H →* ℂˣ) (g : G) : ℂ :=
  subtypeToMonoidHom H (fun h => (ψ h : ℂ)) g

def StarRingEndCondition (θ : G → ℂ) : Prop :=
  ∀ φ : G → ℂ, 0 ≤ (∑ σ : G, θ σ * ∑ τ : G, φ (σ * τ) * starRingEnd ℂ (φ τ)).re

def FiniteDimensionalRepresentation_5 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V),
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G) (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ),
      ∀ g : G, ρ.character g = ∑ i, (n i : ℂ) * artinLSeries_3 (H i) (ψ i) g

def FiniteDimensionalRepresentation_4 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (θ : G → ℂ),
    StarRingEndCondition θ → 0 ≤ (∑ g : G, θ g * ρ.character g).re

def SubgroupZpowersCondition_2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (σ g : G),
    ∑ᶠ ψ : Subgroup.zpowers σ →* ℂˣ,
        starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * artinLSeries_3 (Subgroup.zpowers σ) ψ g =
      if IsConj σ g then (Nat.card (Subgroup.centralizer {σ}) : ℂ) else 0

def FiniteDimensionalCharZeroCondition_2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G) (ψ : H →* ℂˣ) (g : G),
    ∑ j ∈ Finset.range (orderOf ψ), artinLSeries_3 H (ψ ^ j) g =
      artinLSeries_3 (ψ.ker.map H.subtype) 1 g

def SubgroupCardCondition_2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G) (ψ : H →* ℂˣ),
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, artinLSeries_3 H ψ g = if ψ = 1 then 1 else 0

def FiniteDimensionalRepresentation_3 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V),
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, ρ.character g = finrank ℂ ρ.invariants

def GenusPlaceCondition : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (c : G), c * c = 1 →
    ∃ a b : ℕ, ρ.character 1 = a + b ∧ ρ.character c = a - b ∧ finrank ℂ ρ.invariants ≤ a

def SubgroupFiniteDimensionalCondition : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G) (W : Type) [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (τ : Representation ℂ H W),
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : Representation ℂ G V),
      (∀ g : G, ρ.character g = subtypeToMonoidHom H τ.character g) ∧
        finrank ℂ ρ.invariants = finrank ℂ τ.invariants

def ArtinLSeriesCondition_13 : Prop :=
  FiniteDimensionalRepresentation_5 ∧ FiniteDimensionalRepresentation_4 ∧ SubgroupZpowersCondition_2 ∧ FiniteDimensionalCharZeroCondition_2 ∧ SubgroupCardCondition_2 ∧ FiniteDimensionalRepresentation_3 ∧ GenusPlaceCondition ∧ SubgroupFiniteDimensionalCondition

end ArtinLSeries

end

section

/- Upstream module P.ArtinLFunctions.ArtinLSeriesFactorization.PrimeDiscr -/






namespace ArtinLSeries

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

def idealGal (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) : Set (Ideal (𝓞 L) × Gal(L/K)) :=
  {x | x.1.IsPrime ∧ x.1.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧
    ∀ y : 𝓞 L, x.2 • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ x.1}

def idealGalNcard (φ : Gal(L/K) → ℂ) (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) : ℂ :=
  (∑ᶠ x ∈ idealGal (L := L) v j, φ x.2) / ((idealGal (L := L) v j).ncard : ℂ)

def idealAbsNorm_4 (φ : Gal(L/K) → ℂ) (s : ℂ) (vj : HeightOneSpectrum (𝓞 K) × ℕ) : ℂ :=
  idealGalNcard φ vj.1 (vj.2 + 1) * (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s)) /
    ((vj.2 : ℂ) + 1)

def artinLSeries_6 (φ : Gal(L/K) → ℂ) (s : ℂ) : ℂ :=
  ∑' vj, idealAbsNorm_4 φ s vj

def isCyclotomicExtensionGalEquivZMod {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Gal(L/K) V)
    (g : Gal(L/K)) : ℂ :=
  LinearMap.trace ℂ V (ρ g)

variable (K L) in
def subgroupGal : Subgroup Gal(L/ℚ) where
  carrier := {σ | ∀ x : K, σ (algebraMap K L x) = algebraMap K L x}
  mul_mem' {a b} ha hb x := by
    change a (b (algebraMap K L x)) = _
    rw [hb x, ha x]
  one_mem' x := rfl
  inv_mem' {a} ha x := by
    change a.symm (algebraMap K L x) = _
    conv_lhs => rw [← ha x]
    exact a.symm_apply_apply _

def galInProof_4 (h : subgroupGal K L) : Gal(L/K) :=
  AlgEquiv.ofRingEquiv (f := (h : Gal(L/ℚ)).toRingEquiv) h.2

def subgroupGalGal : subgroupGal K L →* Gal(L/K) where
  toFun := galInProof_4
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

def subgroupGal_3 (ψ : Gal(L/K) →* ℂˣ) : subgroupGal K L →* ℂˣ :=
  ψ.comp subgroupGalGal

def galInProof_3 (φ : Gal(L/K) → ℂ) (h : subgroupGal K L) : ℂ :=
  φ (galInProof_4 h)

end

end ArtinLSeries

end

section

/- Upstream module P.ArtinLFunctions.GaloisRepresentations.SubgroupGal -/




namespace ArtinLSeries.RestrictMapQTheory

noncomputable section

def subgroupGal_2 {M₀ : Type*} [Field M₀] [CharZero M₀] (K : IntermediateField ℚ M₀) (M : Type*)
    [Field M] [CharZero M] [Algebra M₀ M] : Subgroup Gal(M/ℚ) where
  carrier := {σ | ∀ x ∈ K, σ (algebraMap M₀ M x) = algebraMap M₀ M x}
  mul_mem' {a b} ha hb x hx := by
    change a (b (algebraMap M₀ M x)) = _
    rw [hb x hx, ha x hx]
  one_mem' _ _ := rfl
  inv_mem' {a} ha x hx := by
    change a.symm (algebraMap M₀ M x) = _
    conv_lhs => rw [← ha x hx]
    exact a.symm_apply_apply _


end

end ArtinLSeries.RestrictMapQTheory

end

section

/- Upstream module P.ArtinLFunctions.GaloisRepresentations.SubgroupGalIdentity -/


namespace ArtinLSeries.RestrictMapQTheory

theorem subgroupGalIdentity {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M]
    [Algebra M₀ M] (K : IntermediateField ℚ M₀) : subgroupGal K M = subgroupGal_2 K M := by
  ext σ
  exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x x.2⟩

end ArtinLSeries.RestrictMapQTheory

end

section

/- Upstream module P.ArtinLFunctions.GaloisRepresentations.SubgroupGalIdentity2 -/


namespace ArtinLSeries.RestrictMapQTheory

variable {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M] [Algebra M₀ M]

theorem subgroupGalEqAlgebraMap (K : IntermediateField ℚ M₀) :
    subgroupGal_2 K M = (K.map (algebraMap M₀ M).toRatAlgHom).fixingSubgroup := by
  ext σ
  change (∀ x ∈ K, σ (algebraMap M₀ M x) = algebraMap M₀ M x) ↔ _
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact h x hx
  · intro h x hx
    exact h _ ⟨x, hx, rfl⟩

theorem subgroupGalIdentity_3 (K₁ K₂ : IntermediateField ℚ M₀) :
    subgroupGal_2 (K₁ ⊔ K₂) M = subgroupGal_2 K₁ M ⊓ subgroupGal_2 K₂ M := by
  simp only [subgroupGalEqAlgebraMap, IntermediateField.map_sup,
    IntermediateField.fixingSubgroup_sup]

theorem subgroupGalIdentity_2 [IsGalois ℚ M] (K₁ K₂ : IntermediateField ℚ M₀) :
    subgroupGal_2 (K₁ ⊓ K₂) M = subgroupGal_2 K₁ M ⊔ subgroupGal_2 K₂ M := by
  have hmapImpl : (K₁ ⊓ K₂).map (algebraMap M₀ M).toRatAlgHom =
      K₁.map (algebraMap M₀ M).toRatAlgHom ⊓ K₂.map (algebraMap M₀ M).toRatAlgHom := by
    apply SetLike.coe_injective
    simp only [IntermediateField.coe_map, IntermediateField.coe_inf]
    exact Set.image_inter (algebraMap M₀ M).toRatAlgHom.toRingHom.injective
  rw [subgroupGalEqAlgebraMap, subgroupGalEqAlgebraMap,
    subgroupGalEqAlgebraMap, hmapImpl]
  exact congrArg OrderDual.ofDual
    ((IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := M)).map_inf _ _)

end ArtinLSeries.RestrictMapQTheory

end

section

/- Upstream module P.ArtinLFunctions.ArtinLSeriesFactorization.DedekindZetaEqIdeal -/



namespace ZeroFreeHalfPlane

open Filter Ideal NumberField Topology Asymptotics

variable (K : Type*) [Field K] [NumberField K]

theorem tendstoMemIcc_2 :
    ∃ l : ℝ, Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // absNorm I = k} : ℝ)) / n) atTop
        (𝓝 l) := by
  refine ⟨_, ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr
    fun n ↦ ?_⟩
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
  congr
  rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

theorem lSeriesSummableIdentity_2 {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)) s := by
  obtain ⟨l, hl⟩ := tendstoMemIcc_2 K
  exact LSeriesSummable_of_sum_norm_bigO_and_nonneg
    (f := fun n ↦ (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ))
    (isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using hl))
    (fun _ ↦ Nat.cast_nonneg _) zero_le_one hs

theorem iNeBot {I : Ideal (𝓞 K)} {n : ℕ} (hI : absNorm I = n) (hn : n ≠ 0) :
    I ≠ ⊥ := by
  rintro rfl
  exact hn (by rw [← hI, absNorm_bot])

instance instIdealAbsNorm_2 (n : ℕ) : Finite {I : Ideal (𝓞 K) // absNorm I = n} :=
  (finite_setOfPred_absNorm_eq n).to_subtype

instance instIdealAbsNorm (n : ℕ) :
    Finite {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n} :=
  Finite.of_injective (fun I ↦ (⟨I.1.1, I.2⟩ : {I : Ideal (𝓞 K) // absNorm I = n}))
    fun I J h ↦ by
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext (Subtype.ext h)

theorem cardIdentity_177 {n : ℕ} (hn : n ≠ 0) :
    Nat.card {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n} =
      Nat.card {I : Ideal (𝓞 K) // absNorm I = n} :=
  Nat.card_congr
    { toFun := fun I ↦ ⟨I.1.1, I.2⟩
      invFun := fun I ↦ ⟨⟨I.1, iNeBot K I.2 hn⟩, I.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instIsEmptyIdeal :
    IsEmpty {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = 0} :=
  ⟨fun I ↦ I.1.2 (absNorm_eq_zero_iff.mp I.2)⟩

theorem fractionalIdealPos (I : {I : Ideal (𝓞 K) // I ≠ ⊥}) : 0 < absNorm I.1 :=
  Nat.pos_of_ne_zero fun h ↦ I.2 (absNorm_eq_zero_iff.mp h)

theorem summableGtIdeal {s : ℝ} (hs : 1 < s) :
    Summable (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ (absNorm I.1 : ℝ) ^ (-s)) := by
  have hL := (lSeriesSummableIdentity_2 K (s := s) (by simpa using hs)).norm
  rw [← (Equiv.sigmaFiberEquiv fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ absNorm I.1).summable_iff]
  refine (summable_sigma_of_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _).mpr
    ⟨fun n ↦ Summable.of_finite, hL.of_nonneg_of_le
      (fun n ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hc : ∀ y : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n},
      (absNorm ((Equiv.sigmaFiberEquiv fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ absNorm I.1)
        ⟨n, y⟩).1 : ℝ) ^ (-s) = (n : ℝ) ^ (-s) := fun y ↦ by
    simp [Equiv.sigmaFiberEquiv, y.2]
  simp_rw [hc]
  rw [tsum_const, cardIdentity_177 K hn, LSeries.norm_term_eq]
  simp only [hn, ↓reduceIte]
  rw [nsmul_eq_mul, Complex.norm_natCast, Complex.ofReal_re, Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]

theorem dedekindZetaEqIdeal {w : ℂ} (hw : 1 < w.re) :
    dedekindZeta K w = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, (absNorm I.1 : ℂ) ^ (-w) := by
  have hsum : Summable (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ (absNorm I.1 : ℂ) ^ (-w)) := by
    refine (summableGtIdeal K hw).of_norm_bounded fun I ↦ ?_
    rw [Complex.norm_natCast_cpow_of_pos (fractionalIdealPos K I), Complex.neg_re]
  have h1 := ((Equiv.sigmaFiberEquiv fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ absNorm I.1).hasSum_iff.mpr
    hsum.hasSum).sigma fun n ↦ (Summable.of_finite).hasSum
  rw [← h1.tsum_eq, dedekindZeta, LSeries]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hc : ∀ y : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n},
      (absNorm ((Equiv.sigmaFiberEquiv fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ absNorm I.1)
        ⟨n, y⟩).1 : ℂ) ^ (-w) = (n : ℂ) ^ (-w) := fun y ↦ by
    simp [Equiv.sigmaFiberEquiv, y.2]
  simp only [Function.comp_def]
  simp_rw [hc]
  rw [tsum_const, cardIdentity_177 K hn, LSeries.term_def]
  simp only [hn, ↓reduceIte]
  rw [nsmul_eq_mul, Complex.cpow_neg, div_eq_mul_inv]

end ZeroFreeHalfPlane

end

section

/- Upstream module P.ArtinLFunctions.ArtinLSeriesFactorization.NormLeC -/









namespace ArtinLSeries.GalIsDedekindDomainTheory

open NumberField IsDedekindDomain

open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace NatCastLogHasDerivAtTsumOfIsTheory

theorem normLeC_10 (φ : Gal(L/K) → ℂ) (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    ‖idealGalNcard φ v j‖ ≤ ∑ g, ‖φ g‖ := by
  have hM0Impl : 0 ≤ ∑ g, ‖φ g‖ := Finset.sum_nonneg fun g _ => norm_nonneg _
  unfold idealGalNcard
  by_cases hS : (idealGal (L := L) v j).Finite
  · rw [finsum_mem_eq_finite_toFinset_sum _ hS, Set.ncard_eq_toFinset_card _ hS]
    rcases Nat.eq_zero_or_pos hS.toFinset.card with h0 | hpos
    · rw [h0, Nat.cast_zero, div_zero, norm_zero]
      exact hM0Impl
    · rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast hpos)]
      calc ‖∑ x ∈ hS.toFinset, φ x.2‖ ≤ ∑ x ∈ hS.toFinset, ‖φ x.2‖ := norm_sum_le _ _
        _ ≤ ∑ x ∈ hS.toFinset, ∑ g, ‖φ g‖ := Finset.sum_le_sum fun x _ =>
            Finset.single_le_sum (f := fun g => ‖φ g‖) (fun g _ => norm_nonneg _)
              (Finset.mem_univ x.2)
        _ = (∑ g, ‖φ g‖) * (hS.toFinset.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · rw [Set.Infinite.ncard hS, Nat.cast_zero, div_zero, norm_zero]
    exact hM0Impl

theorem sumIdentity_635 {ι : Type} (S : Finset ι) (c : ι → ℂ) (φ : ι → Gal(L/K) → ℂ)
    (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    idealGalNcard (fun g => ∑ i ∈ S, c i * φ i g) v j = ∑ i ∈ S, c i * idealGalNcard (φ i) v j := by
  unfold idealGalNcard
  by_cases hT : (idealGal (L := L) v j).Finite
  · simp only [finsum_mem_eq_finite_toFinset_sum _ hT]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
  · simp [Set.Infinite.ncard hT]

theorem sumIdentity_848 {ι : Type} (S : Finset ι) (c : ι → ℂ) (φ : ι → Gal(L/K) → ℂ) (s : ℂ)
    (vj : HeightOneSpectrum (𝓞 K) × ℕ) :
    idealAbsNorm_4 (fun g => ∑ i ∈ S, c i * φ i g) s vj = ∑ i ∈ S, c i * idealAbsNorm_4 (φ i) s vj := by
  unfold idealAbsNorm_4
  rw [sumIdentity_635, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem idealBound_3 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

theorem powBoundInProof_1668 {x σ : ℝ} (hx : 2 ≤ x) (hσ : 1 ≤ σ) (j : ℕ) :
    x ^ (-(((j : ℝ) + 1) * σ)) ≤ x ^ (-σ) * ((1 : ℝ) / 2) ^ j := by
  have hx0 : 0 < x := by linarith
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have hsplit : -(((j : ℝ) + 1) * σ) = -σ + -((j : ℝ) * σ) := by ring
  rw [hsplit, Real.rpow_add hx0]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx0.le _)
  calc x ^ (-((j : ℝ) * σ)) ≤ x ^ (-(j : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by nlinarith [mul_nonneg hj (sub_nonneg.2 hσ)])
    _ = (x ^ j)⁻¹ := by rw [Real.rpow_neg hx0.le, Real.rpow_natCast]
    _ ≤ (2 ^ j)⁻¹ := by
        gcongr
    _ = ((1 : ℝ) / 2) ^ j := by rw [one_div, inv_pow]

theorem logLePow_102 {x τ ε : ℝ} (hx : 2 ≤ x) (hε : 0 < ε) (mvPolynomialEval_45 : 1 ≤ τ - ε) (j : ℕ) :
    Real.log x * x ^ (-(((j : ℝ) + 1) * τ)) ≤
      1 / ε * (x ^ (-(τ - ε)) * ((1 : ℝ) / 2) ^ j) := by
  have hx0 : 0 < x := by linarith
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have differentiableOnEqExp := Real.log_le_rpow_div hx0.le hε
  have hp0 : 0 ≤ x ^ (-(((j : ℝ) + 1) * τ)) := Real.rpow_nonneg hx0.le _
  calc Real.log x * x ^ (-(((j : ℝ) + 1) * τ))
      ≤ x ^ ε / ε * x ^ (-(((j : ℝ) + 1) * τ)) := mul_le_mul_of_nonneg_right differentiableOnEqExp hp0
    _ = 1 / ε * x ^ (ε + -(((j : ℝ) + 1) * τ)) := by rw [Real.rpow_add hx0]; ring
    _ ≤ 1 / ε * x ^ (-(((j : ℝ) + 1) * (τ - ε))) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith [mul_nonneg hj hε.le]))
          (by positivity)
    _ ≤ 1 / ε * (x ^ (-(τ - ε)) * ((1 : ℝ) / 2) ^ j) :=
        mul_le_mul_of_nonneg_left (powBoundInProof_1668 hx mvPolynomialEval_45 j) (by positivity)

theorem summableGtIdeal_3 {σ : ℝ} (hσ : 1 < σ) :
    Summable fun vj : HeightOneSpectrum (𝓞 K) × ℕ =>
      (Ideal.absNorm vj.1.asIdeal : ℝ) ^ (-σ) * ((1 : ℝ) / 2) ^ vj.2 := by
  have hvImpl : Summable fun v : HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) :=
    (ZeroFreeHalfPlane.summableGtIdeal K hσ).comp_injective
      (i := fun v : HeightOneSpectrum (𝓞 K) =>
        (⟨v.asIdeal, v.ne_bot⟩ : {I : Ideal (𝓞 K) // I ≠ ⊥}))
      fun v w h => HeightOneSpectrum.ext (congrArg Subtype.val h)
  exact hvImpl.mul_of_nonneg summable_geometric_two
    (fun v => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun j => pow_nonneg (by norm_num) _)

theorem idealIdentity_82 (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) (s : ℂ) :
    ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-(((j : ℂ) + 1) * s))‖ =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-(((j : ℝ) + 1) * s.re)) := by
  have h2 := idealBound_3 v
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  congr 1
  simp

theorem normLeIdeal (φ : Gal(L/K) → ℂ) {s : ℂ} {τ : ℝ} (hτ : 1 ≤ τ) (hs : τ ≤ s.re)
    (vj : HeightOneSpectrum (𝓞 K) × ℕ) :
    ‖idealAbsNorm_4 φ s vj‖ ≤
      (∑ g, ‖φ g‖) * ((Ideal.absNorm vj.1.asIdeal : ℝ) ^ (-τ) * ((1 : ℝ) / 2) ^ vj.2) := by
  have hN : (2 : ℝ) ≤ Ideal.absNorm vj.1.asIdeal := by exact_mod_cast idealBound_3 vj.1
  have hj0 : (0 : ℝ) ≤ vj.2 := vj.2.cast_nonneg
  have hj : (1 : ℝ) ≤ (vj.2 : ℝ) + 1 := by linarith
  have hden : ‖((vj.2 : ℂ) + 1)‖ = (vj.2 : ℝ) + 1 := by
    rw [show ((vj.2 : ℂ) + 1) = ((vj.2 + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast
    ring
  unfold idealAbsNorm_4
  rw [norm_div, norm_mul, idealIdentity_82, hden, div_le_iff₀ (by linarith)]
  have h1 : (Ideal.absNorm vj.1.asIdeal : ℝ) ^ (-(((vj.2 : ℝ) + 1) * s.re)) ≤
      (Ideal.absNorm vj.1.asIdeal : ℝ) ^ (-(((vj.2 : ℝ) + 1) * τ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  have h2 := powBoundInProof_1668 hN hτ vj.2
  have hM := normLeC_10 φ vj.1 (vj.2 + 1)
  have hM0Impl : 0 ≤ ∑ g, ‖φ g‖ := Finset.sum_nonneg fun g _ => norm_nonneg _
  have hp0 : 0 ≤ (Ideal.absNorm vj.1.asIdeal : ℝ) ^ (-(((vj.2 : ℝ) + 1) * s.re)) :=
    Real.rpow_nonneg (by linarith) _
  have hb0Impl : 0 ≤ (∑ g, ‖φ g‖) *
      ((Ideal.absNorm vj.1.asIdeal : ℝ) ^ (-τ) * ((1 : ℝ) / 2) ^ vj.2) :=
    mul_nonneg hM0Impl (mul_nonneg (Real.rpow_nonneg (by linarith) _) (pow_nonneg (by norm_num) _))
  calc ‖idealGalNcard φ vj.1 (vj.2 + 1)‖ *
        (Ideal.absNorm vj.1.asIdeal : ℝ) ^ (-(((vj.2 : ℝ) + 1) * s.re))
      ≤ (∑ g, ‖φ g‖) * ((Ideal.absNorm vj.1.asIdeal : ℝ) ^ (-τ) * ((1 : ℝ) / 2) ^ vj.2) :=
        mul_le_mul hM (h1.trans h2) hp0 hM0Impl
    _ ≤ _ := le_mul_of_one_le_right hb0Impl hj

theorem hasDerivAtGtLog_3 (φ : Gal(L/K) → ℂ) (vj : HeightOneSpectrum (𝓞 K) × ℕ) (z : ℂ) :
    HasDerivAt (fun w => idealAbsNorm_4 φ w vj)
      (-(idealGalNcard φ vj.1 (vj.2 + 1) * Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
        (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * z)))) z := by
  have inlInr : (Ideal.absNorm vj.1.asIdeal : ℂ) ≠ 0 := by
    have := idealBound_3 vj.1
    exact_mod_cast (by omega : Ideal.absNorm vj.1.asIdeal ≠ 0)
  have hj0 : ((vj.2 : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero vj.2
  have hf : HasDerivAt (fun w : ℂ => -(((vj.2 : ℂ) + 1) * w)) (-((vj.2 : ℂ) + 1)) z := by
    have h0 := ((hasDerivAt_id' z).const_mul ((vj.2 : ℂ) + 1)).neg
    rw [mul_one] at h0
    exact h0
  have h := ((hf.const_cpow (c := (Ideal.absNorm vj.1.asIdeal : ℂ)) (Or.inl inlInr)).const_mul
    (idealGalNcard φ vj.1 (vj.2 + 1))).div_const ((vj.2 : ℂ) + 1)
  refine h.congr_deriv ?_
  beta_reduce
  rw [div_eq_iff hj0]
  ring

end NatCastLogHasDerivAtTsumOfIsTheory

open NatCastLogHasDerivAtTsumOfIsTheory

theorem summableInProof (φ : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    Summable (idealAbsNorm_4 φ s) :=
  Summable.of_norm_bounded ((summableGtIdeal_3 (K := K) hs).mul_left (∑ g, ‖φ g‖))
    (normLeIdeal φ hs.le le_rfl)

theorem sumIdentity_65 {ι : Type} (S : Finset ι) (c : ι → ℂ) (φ : ι → Gal(L/K) → ℂ) {s : ℂ}
    (hs : 1 < s.re) :
    artinLSeries_6 (fun g => ∑ i ∈ S, c i * φ i g) s = ∑ i ∈ S, c i * artinLSeries_6 (φ i) s := by
  rw [show artinLSeries_6 (fun g => ∑ i ∈ S, c i * φ i g) s =
      ∑' vj, ∑ i ∈ S, c i * idealAbsNorm_4 (φ i) s vj from
    tsum_congr fun vj => sumIdentity_848 S c φ s vj]
  rw [Summable.tsum_finsetSum fun i _ => (summableInProof (φ i) hs).mul_left (c i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact tsum_mul_left

theorem hasDerivAtHeightOneSpectrum (φ : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (artinLSeries_6 φ) (-∑' vj : HeightOneSpectrum (𝓞 K) × ℕ,
      idealGalNcard φ vj.1 (vj.2 + 1) * Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
        (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s))) s := by
  obtain ⟨τ, hτ1, tendstoAtTop_25⟩ : ∃ τ : ℝ, 1 < τ ∧ τ < s.re := ⟨(1 + s.re) / 2, by linarith, by linarith⟩
  obtain ⟨ε, hε0, mvPolynomialEval_45⟩ : ∃ ε : ℝ, 0 < ε ∧ 1 < τ - ε := ⟨(τ - 1) / 2, by linarith, by linarith⟩
  have hM0Impl : 0 ≤ ∑ g, ‖φ g‖ := Finset.sum_nonneg fun g _ => norm_nonneg _
  have hu : Summable fun vj : HeightOneSpectrum (𝓞 K) × ℕ => (∑ g, ‖φ g‖) *
      (1 / ε * ((Ideal.absNorm vj.1.asIdeal : ℝ) ^ (-(τ - ε)) * ((1 : ℝ) / 2) ^ vj.2)) :=
    ((summableGtIdeal_3 (K := K) (σ := τ - ε) (by linarith)).mul_left (1 / ε)).mul_left _
  have hg' : ∀ (vj : HeightOneSpectrum (𝓞 K) × ℕ) (z : ℂ), z ∈ {w : ℂ | τ < w.re} →
      ‖-(idealGalNcard φ vj.1 (vj.2 + 1) * Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
        (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * z)))‖ ≤ (∑ g, ‖φ g‖) *
      (1 / ε * ((Ideal.absNorm vj.1.asIdeal : ℝ) ^ (-(τ - ε)) * ((1 : ℝ) / 2) ^ vj.2)) := by
    intro vj z hz
    have hz' : τ < z.re := hz
    have hN : (2 : ℝ) ≤ Ideal.absNorm vj.1.asIdeal := by exact_mod_cast idealBound_3 vj.1
    have hj0 : (0 : ℝ) ≤ vj.2 := vj.2.cast_nonneg
    have hLogNonneg : 0 ≤ Real.log (Ideal.absNorm vj.1.asIdeal : ℝ) := Real.log_nonneg (by linarith)
    have hLogBound_38 : ‖Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ)‖ =
        Real.log (Ideal.absNorm vj.1.asIdeal : ℝ) := by
      rw [← Complex.natCast_log, Complex.norm_real, Real.norm_of_nonneg hLogNonneg]
    rw [norm_neg, norm_mul, norm_mul, idealIdentity_82, hLogBound_38, mul_assoc]
    have h1 : (Ideal.absNorm vj.1.asIdeal : ℝ) ^ (-(((vj.2 : ℝ) + 1) * z.re)) ≤
        (Ideal.absNorm vj.1.asIdeal : ℝ) ^ (-(((vj.2 : ℝ) + 1) * τ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
    have h2 := logLePow_102 hN hε0 mvPolynomialEval_45.le vj.2
    exact mul_le_mul (normLeC_10 φ vj.1 (vj.2 + 1))
      ((mul_le_mul_of_nonneg_left h1 hLogNonneg).trans h2)
      (mul_nonneg hLogNonneg (Real.rpow_nonneg (by linarith) _)) hM0Impl
  have hst : s ∈ {w : ℂ | τ < w.re} := tendstoAtTop_25
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun vj w => idealAbsNorm_4 φ w vj) hu
    (isOpen_lt continuous_const Complex.continuous_re)
    (convex_halfSpace_re_gt (r := τ)).isPreconnected
    (fun vj z _ => hasDerivAtGtLog_3 φ vj z) hg' hst (summableInProof φ hs) hst
  rw [tsum_neg] at key
  exact key

theorem normLeC_13 (φ : Gal(L/K) → ℂ) : ∃ C : ℝ, ∀ s : ℂ, 2 ≤ s.re → ‖artinLSeries_6 φ s‖ ≤ C := by
  have hb := (summableGtIdeal_3 (K := K) (σ := 2) (by norm_num)).mul_left (∑ g, ‖φ g‖)
  exact ⟨_, fun s hs => tsum_of_norm_bounded hb.hasSum
    (normLeIdeal φ (by norm_num) hs)⟩

end ArtinLSeries.GalIsDedekindDomainTheory

end

section

/- Upstream module P.ArtinLFunctions.ArtinLSeriesFactorization.Prime -/





namespace ZeroFreeHalfPlane

open Filter Ideal NumberField UniqueFactorizationMonoid

variable (K : Type*) [Field K] [NumberField K]

theorem countableInProof_24 : Countable (𝓞 K) :=
  (Module.Free.chooseBasis ℤ (𝓞 K)).equivFun.toEquiv.injective.countable

theorem countableIdeal : Countable (Ideal (𝓞 K)) := by
  have := countableInProof_24 K
  refine Function.Surjective.countable
    (f := fun s : Finset (𝓞 K) ↦ Ideal.span (s : Set (𝓞 K))) fun I ↦ ?_
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  exact ⟨s, hs⟩

noncomputable def idealInProof_55 : Ideal (𝓞 K) → ℕ :=
  (@exists_injective_nat _ (countableIdeal K)).choose

theorem injectiveIdeal_2 : Function.Injective (idealInProof_55 K) :=
  (@exists_injective_nat _ (countableIdeal K)).choose_spec

noncomputable def nthPrime (I : Ideal (𝓞 K)) : ℕ :=
  Nat.nth Nat.Prime (idealInProof_55 K I)

theorem injectiveNthPrime : Function.Injective (nthPrime K) :=
  (Nat.nth_injective Nat.infinite_setOfPred_prime).comp (injectiveIdeal_2 K)

theorem nthPrimePrime (I : Ideal (𝓞 K)) : (nthPrime K I).Prime :=
  Nat.prime_nth_prime _

noncomputable def normalizedFactorsNthPrime (I : Ideal (𝓞 K)) : ℕ :=
  ((normalizedFactors I).map (nthPrime K)).prod

omit [NumberField K] in
theorem iNeZero {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : I ≠ 0 := by
  rwa [Ideal.zero_eq_bot]

theorem mulIdentity_850 {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJImpl : J ≠ ⊥) :
    normalizedFactorsNthPrime K (I * J) = normalizedFactorsNthPrime K I * normalizedFactorsNthPrime K J := by
  simp [normalizedFactorsNthPrime, normalizedFactors_mul (iNeZero K hI) (iNeZero K hJImpl)]

theorem nthPrimeIdentity {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    normalizedFactorsNthPrime K P = nthPrime K P := by
  simp [normalizedFactorsNthPrime, normalizedFactors_irreducible (Ideal.prime_of_isPrime h0 hP).irreducible]

theorem topEqOne_4 : normalizedFactorsNthPrime K ⊤ = 1 := by
  simp [normalizedFactorsNthPrime, ← Ideal.one_eq_top, normalizedFactors_one]

theorem normalizedFactorsIdentity_2 (I : Ideal (𝓞 K)) :
    normalizedFactors (normalizedFactorsNthPrime K I) = (normalizedFactors I).map (nthPrime K) :=
  normalizedFactors_prod_of_prime fun p hp ↦ by
    obtain ⟨P, -, rfl⟩ := Multiset.mem_map.1 hp
    exact (nthPrimePrime K P).prime

theorem injectiveNeBot : Function.Injective
    (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ normalizedFactorsNthPrime K I.1) := by
  intro I J h
  have h1 := congrArg normalizedFactors h
  simp only [normalizedFactorsIdentity_2] at h1
  have h2 := Multiset.map_injective (injectiveNthPrime K) h1
  refine Subtype.ext ?_
  rw [← associated_iff_eq.mp (prod_normalizedFactors (iNeZero K I.2)),
    ← associated_iff_eq.mp (prod_normalizedFactors (iNeZero K J.2)), h2]

open scoped Classical in
noncomputable def idealIsPrime_10 (w : ℂ) (p : ℕ) : ℂ :=
  if h : ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, nthPrime K P.1 = p then
    (absNorm h.choose.1 : ℂ) ^ (-w)
  else 0

theorem nthPrimeEqAbsNorm (w : ℂ) (P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}) :
    idealIsPrime_10 K w (nthPrime K P.1) = (absNorm P.1 : ℂ) ^ (-w) := by
  have h : ∃ Q : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, nthPrime K Q.1 = nthPrime K P.1 :=
    ⟨P, rfl⟩
  rw [idealIsPrime_10, dite_eq_left_of_eq_true (eq_true h), injectiveNthPrime K h.choose_spec]

theorem nthPrimeEqP {w : ℂ} {p : ℕ} (h : idealIsPrime_10 K w p ≠ 0) :
    ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, nthPrime K P.1 = p := by
  by_contra hn
  exact h (by rw [idealIsPrime_10, dite_eq_right_of_eq_false (eq_false hn)])

noncomputable def toFunFactorization_2 (w : ℂ) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p k ↦ idealIsPrime_10 K w p ^ k
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [mul_eq_zero, hm, hn, or_self, ↓reduceIte, Nat.factorization_mul hm hn]
    exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _

theorem neZeroFactorizationEq_2 (w : ℂ) {p : ℕ} (hp : p.Prime) :
    toFunFactorization_2 K w p = idealIsPrime_10 K w p := by
  simp [toFunFactorization_2, hp.ne_zero, hp.factorization]

noncomputable def primeInProof_4 (w : ℂ) : Ideal (𝓞 K) →* ℂ where
  toFun I := (absNorm I : ℂ) ^ (-w)
  map_one' := by simp
  map_mul' I J := by simp [map_mul, Complex.natCast_mul_natCast_cpow]

theorem absNormIdentity_2 (w : ℂ) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    toFunFactorization_2 K w (normalizedFactorsNthPrime K I) = (absNorm I : ℂ) ^ (-w) := by
  have h1 : (absNorm I : ℂ) ^ (-w) = primeInProof_4 K w I := rfl
  conv_rhs => rw [h1, ← associated_iff_eq.mp (prod_normalizedFactors (iNeZero K hI))]
  rw [normalizedFactorsNthPrime, map_multiset_prod, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun P hP ↦ ?_
  have hp := prime_of_normalized_factor P hP
  have h0 : P ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact hp.ne_zero
  simp only [Function.comp_apply]
  rw [neZeroFactorizationEq_2 K w (nthPrimePrime K P),
    nthPrimeEqAbsNorm K w ⟨P, Ideal.isPrime_of_prime hp, h0⟩]
  rfl

theorem nIdentity_25 (w : ℂ) (n : ℕ) (hn : toFunFactorization_2 K w n ≠ 0) :
    ∃ I : {I : Ideal (𝓞 K) // I ≠ ⊥}, normalizedFactorsNthPrime K I.1 = n := by
  induction n using Nat.recOnMul with
  | zero => exact absurd (map_zero _) hn
  | one => exact ⟨⟨⊤, top_ne_bot⟩, topEqOne_4 K⟩
  | prime p hp =>
    obtain ⟨P, hP⟩ := nthPrimeEqP K (neZeroFactorizationEq_2 K w hp ▸ hn)
    exact ⟨⟨P.1, P.2.2⟩, (nthPrimeIdentity K P.2.1 P.2.2).trans hP⟩
  | mul a b ha hb =>
    rw [map_mul, mul_ne_zero_iff] at hn
    obtain ⟨I, hI⟩ := ha hn.1
    obtain ⟨J, hJImpl⟩ := hb hn.2
    refine ⟨⟨I.1 * J.1, fun h ↦ ?_⟩, ?_⟩
    · rcases Ideal.mul_eq_bot.mp h with h | h
      exacts [I.2 h, J.2 h]
    · rw [mulIdentity_850 K I.2 J.2, hI, hJImpl]

theorem valueEqZero_1092 (w : ℂ) (n : ℕ)
    (hn : n ∉ Set.range fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ normalizedFactorsNthPrime K I.1) :
    toFunFactorization_2 K w n = 0 := by
  by_contra h
  obtain ⟨I, hI⟩ := nIdentity_25 K w n h
  exact hn ⟨I, hI⟩

theorem summableInProof_9 {w : ℂ} (hw : 1 < w.re) :
    Summable fun n ↦ ‖toFunFactorization_2 K w n‖ := by
  rw [← (injectiveNeBot K).summable_iff fun n hn ↦ by
    rw [valueEqZero_1092 K w n hn, norm_zero]]
  refine (summableGtIdeal K hw).congr fun I ↦ ?_
  simp only [Function.comp_apply, absNormIdentity_2 K w I.2]
  rw [Complex.norm_natCast_cpow_of_pos (fractionalIdealPos K I), Complex.neg_re]

theorem sumEqIdeal (w : ℂ) :
    ∑' n, toFunFactorization_2 K w n = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, (absNorm I.1 : ℂ) ^ (-w) := by
  rw [← (injectiveNeBot K).tsum_eq (f := fun n ↦ toFunFactorization_2 K w n) fun n hn ↦ by
    by_contra h
    exact hn (valueEqZero_1092 K w n h)]
  exact tsum_congr fun I ↦ absNormIdentity_2 K w I.2

theorem primesEqIdeal_2 (w : ℂ) :
    ∑' p : Nat.Primes, -Complex.log (1 - toFunFactorization_2 K w p) =
      ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
        -Complex.log (1 - (absNorm P.1 : ℂ) ^ (-w)) := by
  have hg : Function.Injective fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      (⟨nthPrime K P.1, nthPrimePrime K P.1⟩ : Nat.Primes) := fun P Q h ↦
    Subtype.ext (injectiveNthPrime K (congrArg Subtype.val h))
  refine Eq.trans (hg.tsum_eq (f := fun p : Nat.Primes ↦ -Complex.log (1 - toFunFactorization_2 K w p))
    fun p hp ↦ ?_).symm ?_
  rotate_left
  · refine tsum_congr fun P ↦ ?_
    simp only
    rw [neZeroFactorizationEq_2 K w (nthPrimePrime K P.1), nthPrimeEqAbsNorm]
  · have h1 : idealIsPrime_10 K w p ≠ 0 := by
      intro h
      apply hp
      simp only
      rw [neZeroFactorizationEq_2 K w p.2, h, sub_zero, Complex.log_one, neg_zero]
    obtain ⟨P, hP⟩ := nthPrimeEqP K h1
    exact ⟨P, Subtype.ext hP⟩

theorem expEqDedekindZeta_2 {w : ℂ} (hw : 1 < w.re) :
    Complex.exp (∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
      -Complex.log (1 - (absNorm P.1 : ℂ) ^ (-w))) = dedekindZeta K w := by
  rw [← primesEqIdeal_2 K w,
    EulerProduct.exp_tsum_primes_log_eq_tsum (summableInProof_9 K hw), sumEqIdeal K w,
    dedekindZetaEqIdeal K hw]

end ZeroFreeHalfPlane

end

section

/- Upstream module P.ArtinLFunctions.ArtinLSeriesFactorization.LogAbsNorm -/









namespace ZeroFreeHalfPlane

open Filter Ideal NumberField

variable (K : Type*) [Field K] [NumberField K]

noncomputable def logAbsNorm (P : Ideal (𝓞 K)) (w : ℂ) : ℂ :=
  -Complex.log (1 - (absNorm P : ℂ) ^ (-w)) -
    if (absNorm P).Prime then (absNorm P : ℂ) ^ (-w) else 0

theorem idealBound_3 {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) : 2 ≤ absNorm P := by
  have h1 : absNorm P ≠ 0 := fun h ↦ h0 (absNorm_eq_zero_iff.mp h)
  have h2 : absNorm P ≠ 1 := absNorm_eq_one_iff.not.mpr hP.ne_top
  omega

omit [NumberField K] in
theorem absNormUnder {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    (absNorm (under ℤ P)).Prime := by
  have : NeZero P := ⟨by rwa [Ideal.zero_eq_bot]⟩
  exact Nat.absNorm_under_prime P

theorem idealIdentity_42 {P : Ideal (𝓞 K)} (hP : P.IsPrime) :
    absNorm (under ℤ P) ^ P.inertiaDeg ℤ = absNorm P :=
  absNorm_pow_inertiaDeg (under ℤ P) P

theorem inertiaDegNeZero {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    P.inertiaDeg ℤ ≠ 0 := by
  intro h
  have h1 := idealIdentity_42 K hP
  rw [h, pow_zero] at h1
  have := idealBound_3 K hP h0
  omega

theorem absNormBound_3 {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    absNorm (under ℤ P) ≤ absNorm P := by
  rw [← idealIdentity_42 K hP]
  exact Nat.le_self_pow (inertiaDegNeZero K hP h0) _

theorem absNormBound_2 {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥)
    (hN : ¬ (absNorm P).Prime) : absNorm (under ℤ P) ^ 2 ≤ absNorm P := by
  have rEqZero := inertiaDegNeZero K hP h0
  have hf1 : P.inertiaDeg ℤ ≠ 1 := by
    intro h
    have h1 := idealIdentity_42 K hP
    rw [h, pow_one] at h1
    exact hN (h1 ▸ absNormUnder K hP h0)
  rw [← idealIdentity_42 K hP]
  exact Nat.pow_le_pow_right (absNormUnder K hP h0).pos (by omega)

theorem normLePow_37 {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} {w : ℂ} (hw : σ ≤ w.re) :
    ‖(N : ℂ) ^ (-w)‖ ≤ (N : ℝ) ^ (-σ) := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)

theorem powBoundInProof_1372 {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    ((N : ℝ) ^ (-σ)) ^ 2 ≤ 1 / N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hN' (by push_cast; linarith)

theorem powBoundInProof_1669 {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : 0 ≤ s) :
    b ^ (-s) ≤ a ^ (-s) :=
  Real.rpow_le_rpow_of_nonpos ha hab (by linarith)

theorem normLeAbsNorm {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) {σ : ℝ}
    (hσ : 1 / 2 < σ) {w : ℂ} (hw : σ ≤ w.re) :
    ‖logAbsNorm K P w‖ ≤ 2 * (absNorm (under ℤ P) : ℝ) ^ (-(2 * σ)) := by
  have hN2 := idealBound_3 K hP h0
  have hℓ := absNormUnder K hP h0
  have hValueNonneg_25 : (0 : ℝ) < absNorm (under ℤ P) := by exact_mod_cast hℓ.pos
  set z : ℂ := (absNorm P : ℂ) ^ (-w) with hz
  have subringInProof_506 : ‖z‖ ≤ (absNorm P : ℝ) ^ (-σ) := normLePow_37 (by omega) hw
  have hSpectralNormIdentity : ((absNorm P : ℝ) ^ (-σ)) ^ 2 = (absNorm P : ℝ) ^ (-(2 * σ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    ring_nf
  have hz0Impl := norm_nonneg z
  have hsq : ‖z‖ ^ 2 ≤ 1 / 2 := by
    have h1 := powBoundInProof_1372 (N := absNorm P) (by omega) hσ.le
    have h2 : (1 : ℝ) / absNorm P ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN2)
    have h3 : ‖z‖ ^ 2 ≤ ((absNorm P : ℝ) ^ (-σ)) ^ 2 := pow_le_pow_left₀ hz0Impl subringInProof_506 2
    linarith
  unfold logAbsNorm
  rw [← hz]
  split_ifs with hN
  · have hz1Impl : ‖z‖ < 1 := by nlinarith
    have hb := Complex.norm_log_one_add_sub_self_le (z := -z) (by rwa [norm_neg])
    rw [norm_neg] at hb
    have he : -Complex.log (1     - z) - z = -(Complex.log (1 + -z) - -z) := by ring_nf
    rw [he, norm_neg]
    have ltTransPolynomialIdentityLt : ‖z‖ ≤ 3 / 4 := by nlinarith
    have hinv : (1 - ‖z‖)⁻¹ ≤     4 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have hmainImpl : ‖z‖ ^ 2 ≤ (absNorm (under ℤ P) : ℝ) ^ (-(2 * σ)) := by
      calc ‖z‖ ^ 2 ≤ ((absNorm    P : ℝ) ^ (-σ)) ^ 2 := pow_le_pow_left₀ hz0Impl subringInProof_506 2
        _ = (absNorm P : ℝ) ^     (-(2 * σ)) := hSpectralNormIdentity
        _ ≤ _ := powBoundInProof_1669          hValueNonneg_25 (by exact_mod_cast absNormBound_3 K hP h0)
          (by linarith)
    calc ‖Complex.log (1 + -z)    - -z‖ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 := hb
      _ ≤ ‖z‖ ^ 2 * 4 / 2 := by   gcongr
      _ ≤ _ := by linarith
  · have hSqrtIdentity_16 : ‖z‖ ^ 2 ≤ 1 / 4 := by
      have hl2Impl := absNormBound_2 K hP h0 hN
      have extInProof_11 : 4 ≤ absNorm P := le_trans (by nlinarith [hℓ.two_le]) hl2Impl
      have h1 := powBoundInProof_1372 (N := absNorm P) (by omega) hσ.le
      have h2 : (1 : ℝ) / absNorm P ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast extInProof_11)
      have h3 : ‖z‖ ^ 2 ≤ ((absNorm P : ℝ) ^ (-σ)) ^ 2 := pow_le_pow_left₀ hz0Impl subringInProof_506 2
      linarith
    have hPowEqHG : ‖-z‖ ≤ 1 / 2 := by rw [norm_neg]; nlinarith
    have hb := Complex.norm_log_one_add_half_le_self hPowEqHG
    rw [norm_neg] at hb
    have he : -Complex.log (1 - z) - 0 = -Complex.log (1 + -z) := by ring_nf
    rw [he, norm_neg]
    have hmainImpl : ‖z‖ ≤ (absNorm (under ℤ P) : ℝ) ^ (-(2 * σ)) := by
      calc ‖z‖ ≤ (absNorm P : ℝ) ^ (-σ) := subringInProof_506
        _ ≤ ((absNorm (under ℤ P) : ℝ) ^ 2) ^ (-σ) :=
          powBoundInProof_1669 (by positivity)
            (by exact_mod_cast absNormBound_2 K hP h0 hN) (by linarith)
        _ = (absNorm (under ℤ P) : ℝ) ^ (-(2 * σ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hValueNonneg_25.le]
          ring_nf
    calc ‖Complex.log (1 + -z)‖ ≤ 3 / 2 * ‖z‖ := hb
      _ ≤ _ := by
        have := Real.rpow_nonneg hValueNonneg_25.le (-(2 * σ))
        linarith

theorem differentiableAtInProof_30 {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥)
    {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ (logAbsNorm K P) w := by
  have hN2 := idealBound_3 K hP h0
  have inlInr : (absNorm P : ℂ) ≠ 0 := by exact_mod_cast (show absNorm P ≠ 0 by omega)
  have hz : DifferentiableAt ℂ (fun w : ℂ ↦ (absNorm P : ℂ) ^ (-w)) w :=
    differentiableAt_id.neg.const_cpow (Or.inl inlInr)
  have hlt : ‖(absNorm P : ℂ) ^ (-w)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < absNorm P by omega))
      (by linarith)
  have hConjEqOfRealMemSlitPlane : 1 - (absNorm P : ℂ) ^ (-w) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    rw [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm ((absNorm P : ℂ) ^ (-w))]
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - (absNorm P : ℂ) ^ (-w)) w :=
    (differentiableAt_const _).sub hz
  unfold logAbsNorm
  refine (DifferentiableAt.clog h1 hConjEqOfRealMemSlitPlane).neg.sub ?_
  split_ifs
  · exact hz
  · exact differentiableAt_const _

theorem idealLeFinrank_6 (ℓ : ℕ) :
    Finite {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // absNorm (under ℤ P.1) = ℓ} ∧
    Nat.card {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // absNorm (under ℤ P.1) = ℓ} ≤
      Module.finrank ℚ K := by
  by_cases hℓ : ℓ.Prime
  · have h0 : Ideal.span {(ℓ : ℤ)} ≠ ⊥ := by simp [hℓ.ne_zero]
    have : (Ideal.span {(ℓ : ℤ)}).IsMaximal :=
      ((Ideal.span_singleton_prime (by exact_mod_cast hℓ.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hℓ)).isMaximal h0
    have hmem : ∀ P : {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} //
        absNorm (under ℤ P.1) = ℓ},
        P.1.1 ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(ℓ : ℤ)}) (𝓞 K) := fun P ↦ by
      rw [IsDedekindDomain.mem_primesOverFinset_iff h0]
      refine ⟨P.1.2.1, (liesOver_iff _ _).mpr ?_⟩
      have h1 := Int.ideal_span_absNorm_eq_self (under ℤ P.1.1)
      rw [P.2] at h1
      exact h1
    let f : {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // absNorm (under ℤ P.1) = ℓ} →
        IsDedekindDomain.primesOverFinset (Ideal.span {(ℓ : ℤ)}) (𝓞 K) := fun P ↦ ⟨P.1.1, hmem P⟩
    have hf : Function.Injective f := fun P Q h ↦ by
      have h1 := congrArg Subtype.val h
      simp only [f] at h1
      exact Subtype.ext (Subtype.ext h1)
    refine ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans ?_⟩
    rw [Nat.card_eq_finsetCard]
    exact Ideal.card_primesOverFinset_le_finrank (𝓞 K) ℚ K h0
  · have : IsEmpty {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // absNorm (under ℤ P.1) = ℓ} :=
      ⟨fun P ↦ hℓ (P.2 ▸ absNormUnder K P.1.2.1 P.1.2.2)⟩
    exact ⟨inferInstance, by simp⟩

theorem summableNeAbsNorm_2 {s : ℝ} (hs : 1 < s) :
    Summable fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      (absNorm (under ℤ P.1) : ℝ) ^ (-s) := by
  rw [← (Equiv.sigmaFiberEquiv fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
    absNorm (under ℤ P.1)).summable_iff]
  have hfin := fun ℓ ↦ (idealLeFinrank_6 K ℓ).1
  refine (summable_sigma_of_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _).mpr
    ⟨fun ℓ ↦ by have := hfin ℓ; exact Summable.of_finite, ?_⟩
  have hsum : Summable fun ℓ : ℕ ↦ (Module.finrank ℚ K : ℝ) * (ℓ : ℝ) ^ (-s) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  refine hsum.of_nonneg_of_le (fun ℓ ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    fun ℓ ↦ ?_
  have hc : ∀ y : {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // absNorm (under ℤ P.1) = ℓ},
      (absNorm (under ℤ ((Equiv.sigmaFiberEquiv fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
        absNorm (under ℤ P.1)) ⟨ℓ, y⟩).1) : ℝ) ^ (-s) = (ℓ : ℝ) ^ (-s) := fun y ↦ by
    simp [Equiv.sigmaFiberEquiv, y.2]
  simp_rw [hc]
  rw [tsum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (idealLeFinrank_6 K ℓ).2)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem summableNeBot_2 {w : ℂ} (hw : 1 / 2 < w.re) :
    Summable fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦ logAbsNorm K P.1 w :=
  ((summableNeAbsNorm_2 K (s := 2 * w.re) (by linarith)).mul_left 2).of_norm_bounded
    fun P ↦ normLeAbsNorm K P.2.1 P.2.2 hw le_rfl

theorem differentiableOnStrictBound_2 :
    DifferentiableOn ℂ (fun w ↦ ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
      logAbsNorm K P.1 w) {w : ℂ | 1 / 2 < w.re} := by
  intro w₀ hw₀
  have hBallEqIoo : 1 / 2 < w₀.re := hw₀
  set σ : ℝ := (1 / 2 + w₀.re) / 2 with hσ
  have hσ1 : 1 / 2 < σ := by rw [hσ]; linarith
  have hU : IsOpen {w : ℂ | σ < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hD := Complex.differentiableOn_tsum_of_summable_norm
    ((summableNeAbsNorm_2 K (s := 2 * σ) (by linarith)).mul_left 2)
    (fun P w hw ↦ (differentiableAtInProof_30 K P.2.1 P.2.2
      (show 0 < w.re by have : σ < w.re := hw; linarith)).differentiableWithinAt) hU
    (fun P w hw ↦ normLeAbsNorm K P.2.1 P.2.2 hσ1 (le_of_lt hw))
  exact (hD.differentiableAt (hU.mem_nhds (show σ < w₀.re by rw [hσ]; linarith)))
    |>.differentiableWithinAt

end ZeroFreeHalfPlane

end

section

/- Upstream module P.ArtinLFunctions.ArtinLSeriesFactorization.ExpEqDedekindZeta2 -/









namespace ArtinLSeries.GalIsDedekindDomainTheory

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace InfinitePlaceIsDedekindDomainTheory

theorem asIdealIsMaximal (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    (idealGal (L := L) v j).Finite := by
  refine ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) v.asIdeal).prod
    Set.finite_univ).subset ?_
  rintro ⟨Q, g⟩ ⟨hQ, comapAlgebraMap_11, -⟩
  exact ⟨⟨hQ, ⟨comapAlgebraMap_11.symm⟩⟩, Set.mem_univ _⟩

theorem isInvariantGal [IsGalois K L] :
    Algebra.IsInvariant (𝓞 K) (𝓞 L) Gal(L/K) := by
  refine ⟨fun b hb => ?_⟩
  have hMem_20 := ((IsGalois.tfae (F := K) (E := L)).out 1 2).mp ‹IsGalois K L›
  have hfix : (b : L) ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(L/K)) := by
    rintro ⟨g, -⟩
    exact congrArg ((↑) : 𝓞 L → L) (hb g)
  rw [hMem_20, IntermediateField.mem_bot] at hfix
  obtain ⟨k, hk⟩ := hfix
  have hki : IsIntegral ℤ k := by
    have hb' : IsIntegral ℤ (b : L) := b.2
    rw [← hk] at hb'
    exact isIntegral_algebraMap_iff.mp hb'
  refine ⟨⟨k, hki⟩, RingOfIntegers.ext ?_⟩
  rw [← hk]
  rfl

theorem haveIIsInvariant [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    (idealGal (L := L) v j).Nonempty := by
  haveI := isInvariantGal (K := K) (L := L)
  haveI := Algebra.IsInvariant.isIntegral (𝓞 K) (𝓞 L) Gal(L/K)
  haveI := v.isMaximal
  obtain ⟨Q, hQmax, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) v.asIdeal
    (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp
        (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))]
      exact bot_le)
  haveI := hQmax
  have hQne : Q ≠ ⊥ := by
    rintro rfl
    apply v.ne_bot
    rw [← hQ]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))
  haveI : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q hQne
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
  have hq : Q.under (𝓞 K) = v.asIdeal := hQ
  have hpowImpl : ∀ (n : ℕ) (y : 𝓞 L), Ideal.Quotient.mk Q ((σ ^ n) • y) =
      Ideal.Quotient.mk Q y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ n) := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      have h := hσ.mk_apply ((σ ^ n) • y)
      rw [hq] at h
      rw [pow_succ', mul_smul]
      change Ideal.Quotient.mk Q (MulSemiringAction.toAlgHom (𝓞 K) (𝓞 L) σ ((σ ^ n) • y)) = _
      rw [h, ih, ← pow_mul, pow_succ, mul_comm]
  refine ⟨(Q, σ ^ j), hQmax.isPrime, hQ, fun y => ?_⟩
  rw [← Ideal.Quotient.eq, hpowImpl, map_pow]

theorem galEqOne_2 [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    idealGalNcard (fun _ : Gal(L/K) => (1 : ℂ)) v j = 1 := by
  have hfin := asIdealIsMaximal (L := L) v j
  have hNeInProof := haveIIsInvariant (L := L) v j
  have hpos : 0 < (idealGal (L := L) v j).ncard := (Set.ncard_pos hfin).mpr hNeInProof
  unfold idealGalNcard
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Set.ncard_eq_toFinset_card _ hfin]
  exact div_self (Nat.cast_ne_zero.mpr hpos.ne')

theorem hasSumGtLog_6 {N : ℕ} (hN : 2 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun j : ℕ => (N : ℂ) ^ (-(((j : ℂ) + 1) * s)) / ((j : ℂ) + 1))
      (-Complex.log (1 - (N : ℂ) ^ (-s))) := by
  have inlInr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hz : ‖(N : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < N)) (by linarith)
  have h := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log hz)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero, div_zero,
    sub_zero] at h
  convert h using 2 with j
  push_cast
  rw [← Complex.cpow_nat_mul]
  push_cast
  ring_nf

end InfinitePlaceIsDedekindDomainTheory

open InfinitePlaceIsDedekindDomainTheory

theorem expEqDedekindZeta [IsGalois K L] {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (artinLSeries_6 (fun _ : Gal(L/K) => (1 : ℂ)) s) = dedekindZeta K s := by
  have hS := summableInProof (fun _ : Gal(L/K) => (1 : ℂ)) hs
  have hinImpl : ∀ v : HeightOneSpectrum (𝓞 K),
      ∑' j : ℕ, idealAbsNorm_4 (fun _ : Gal(L/K) => (1 : ℂ)) s (v, j) =
        -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
    intro v
    refine Eq.trans ?_ (hasSumGtLog_6 (ZeroFreeHalfPlane.idealBound_3 K v.isPrime v.ne_bot) hs).tsum_eq
    refine tsum_congr fun j => ?_
    simp only [idealAbsNorm_4, galEqOne_2, one_mul]
  let e : HeightOneSpectrum (𝓞 K) ≃ {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} :=
    { toFun := fun v => ⟨v.asIdeal, v.isPrime, v.ne_bot⟩
      invFun := fun P => ⟨P.1, P.2.1, P.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [artinLSeries_6, hS.tsum_prod' (fun v => hS.prod_factor v), tsum_congr hinImpl,
    ← ZeroFreeHalfPlane.expEqDedekindZeta_2 K hs,
    ← e.tsum_eq (fun P => -Complex.log (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s)))]
  rfl

end ArtinLSeries.GalIsDedekindDomainTheory

end

section

/- Upstream module P.ArtinLFunctions.ArtinLSeriesFactorization.GalFinitePrimesOver -/


namespace ArtinLSeries.GalIsDedekindDomainTheory.AbsNormApplyCardQuotApplyTheory

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem asIdealIsMaximal [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    (idealGal (L := L) v j).Finite := by
  refine ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) v.asIdeal).prod
    (Set.finite_univ (α := Gal(L/K)))).subset ?_
  rintro ⟨Q, g⟩ ⟨hQ, hc, -⟩
  exact ⟨⟨hQ, ⟨hc.symm⟩⟩, Set.mem_univ _⟩

variable (L) in
theorem heightOneSpectrumEqAsIdeal_3 (p : HeightOneSpectrum (𝓞 K)) :
    {v : HeightOneSpectrum (𝓞 L) | v.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = p.asIdeal}.Finite := by
  refine ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) p.asIdeal).preimage
    (f := HeightOneSpectrum.asIdeal) ?_).subset ?_
  · intro a _ b _ hab
    exact HeightOneSpectrum.ext hab
  · intro v hvImpl
    exact ⟨v.isPrime, ⟨hvImpl.symm⟩⟩

theorem starRingEndMemSubring [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)} {j : ℕ}
    {x : Ideal (𝓞 L) × Gal(L/K)} (hx : x ∈ idealGal (L := L) v j) (τ : Gal(L/K)) :
    (x.1.comap (MulSemiringAction.toRingHom Gal(L/K) (𝓞 L) τ⁻¹), τ * x.2 * τ⁻¹) ∈
      idealGal (L := L) v j := by
  obtain ⟨hP, hc, hf⟩ := hx
  refine ⟨Ideal.IsPrime.comap _, ?_, ?_⟩
  · rw [Ideal.comap_comap, ← hc]
    congr 1
    ext a
    simp [smul_algebraMap]
  · intro y
    rw [Ideal.mem_comap]
    have := hf (τ⁻¹ • y)
    simpa [smul_sub, smul_pow', mul_smul] using this

section Lift

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

noncomputable def galInProof_6 (h : Gal(M/K)) : Gal(M/ℚ) :=
  AlgEquiv.ofRingEquiv (f := h.toRingEquiv) (fun q => by simp)

theorem galMembership (h : Gal(M/K)) : galInProof_6 h ∈ subgroupGal K M := fun x => h.commutes x

theorem galEqH (h : Gal(M/K)) : galInProof_4 ⟨galInProof_6 h, galMembership h⟩ = h := by
  ext; rfl

theorem galEqG (g : subgroupGal K M) : galInProof_6 (galInProof_4 g) = g := by
  ext; rfl

theorem galIdentity_2 (h : Gal(M/K)) (y : 𝓞 M) : galInProof_6 h • y = h • y :=
  RingOfIntegers.ext rfl

theorem galIdentity_4 (g : subgroupGal K M) (y : 𝓞 M) : galInProof_4 g • y = (g : Gal(M/ℚ)) • y :=
  RingOfIntegers.ext rfl

theorem cardEqFinrank_8 [IsGalois K M] : Nat.card (subgroupGal K M) = Module.finrank K M := by
  rw [← IsGalois.card_aut_eq_finrank]
  refine Nat.card_congr (Equiv.ofBijective galInProof_4 ⟨fun a b hab => ?_, fun h =>
    ⟨⟨galInProof_6 h, galMembership h⟩, galEqH h⟩⟩)
  apply Subtype.ext
  rw [← galEqG a, ← galEqG b, hab]

theorem algebraMapIdentity_166 :
    (algebraMap (𝓞 K) (𝓞 M)).comp (algebraMap (𝓞 ℚ) (𝓞 K)) = algebraMap (𝓞 ℚ) (𝓞 M) := by
  ext a
  change algebraMap K M (algebraMap ℚ K (a : ℚ)) = algebraMap ℚ M (a : ℚ)
  exact DFunLike.congr_fun
    (Subsingleton.elim ((algebraMap K M).comp (algebraMap ℚ K)) (algebraMap ℚ M)) _

end Lift

section Norm

variable {K : Type} [Field K] [NumberField K]

theorem cardEqIdeal_3 (I : Ideal (𝓞 K)) : Nat.card (𝓞 K ⧸ I) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem idealBound_3 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

end Norm

end ArtinLSeries.GalIsDedekindDomainTheory.AbsNormApplyCardQuotApplyTheory

end

section

/- Upstream module P.ArtinLFunctions.ArtinLSeriesFactorization.CardIdentity -/


namespace ArtinLSeries.GalIsDedekindDomainTheory.AbsNormApplyCardQuotApplyTheory

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace IsMaximalOfIsIntegralOfIsMaximalTheory

variable [IsGalois K L]

theorem cardMemQ_2 {Q : Ideal (𝓞 L)} {σ : Gal(L/K)} (hσ : IsArithFrobAt (𝓞 K) σ Q)
    (j : ℕ) (y : 𝓞 L) :
    σ ^ j • y - y ^ (Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ^ j) ∈ Q := by
  rw [← Ideal.Quotient.eq]
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : Ideal.Quotient.mk Q (σ • (σ ^ j • y)) =
        Ideal.Quotient.mk Q ((σ ^ j • y) ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K))) :=
      Ideal.Quotient.eq.mpr (by simpa using hσ (σ ^ j • y))
    rw [pow_succ', mul_smul, h1, map_pow, ih, ← map_pow, ← pow_mul, ← pow_succ]

theorem mulMemInertia {Q : Ideal (𝓞 L)} {n : ℕ} {g τ : Gal(L/K)}
    (hg : ∀ y : 𝓞 L, g • y - y ^ n ∈ Q) (hτ : ∀ y : 𝓞 L, τ • y - y ^ n ∈ Q) :
    g * τ⁻¹ ∈ Q.inertia Gal(L/K) := by
  intro x
  simpa [mul_smul] using sub_mem (hg (τ⁻¹ • x)) (hτ (τ⁻¹ • x))

theorem powMemQ {Q : Ideal (𝓞 L)} {n : ℕ} {g h : Gal(L/K)}
    (hg : ∀ y : 𝓞 L, g • y - y ^ n ∈ Q) (hh : h ∈ Q.inertia Gal(L/K)) :
    ∀ y : 𝓞 L, (h * g) • y - y ^ n ∈ Q := by
  intro y
  have h2 := add_mem (hh (g • y)) (hg y)
  rwa [sub_add_sub_cancel, ← mul_smul] at h2

theorem cardIdentity_156 (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) (Q : Ideal (𝓞 L))
    [Q.IsPrime] (comapAlgebraMap_11 : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal) :
    Nat.card {g : Gal(L/K) // ∀ y : 𝓞 L, g • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q} =
      Nat.card (Q.inertia Gal(L/K)) := by
  have hunder : Q.under (𝓞 K) = v.asIdeal := comapAlgebraMap_11
  haveI : Q.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q (by rw [hunder]; exact v.isMaximal)
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
  have h0 : ∀ y : 𝓞 L, σ ^ j • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q := by
    intro y
    have h := cardMemQ_2 hσ j y
    rwa [hunder] at h
  exact Nat.card_congr
    { toFun := fun g => ⟨g.1 * (σ ^ j)⁻¹, mulMemInertia g.2 h0⟩
      invFun := fun h => ⟨h.1 * σ ^ j, powMemQ h0 h.2⟩
      left_inv := fun g => Subtype.ext (inv_mul_cancel_right _ _)
      right_inv := fun h => Subtype.ext (mul_inv_cancel_right _ _) }

theorem ncardAsIdeal (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    (idealGal (L := L) v j).ncard =
      (v.asIdeal.primesOver (𝓞 L)).ncard * v.asIdeal.ramificationIdxIn (𝓞 L) := by
  classical
  haveI : Finite (v.asIdeal.primesOver (𝓞 L)) :=
    (IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).to_subtype
  letI := Fintype.ofFinite (v.asIdeal.primesOver (𝓞 L))
  let e : idealGal (L := L) v j ≃ Σ Q : v.asIdeal.primesOver (𝓞 L),
      {g : Gal(L/K) // ∀ y : 𝓞 L, g • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈
        (Q : Ideal (𝓞 L))} :=
    { toFun := fun x => ⟨⟨x.1.1, x.2.1, ⟨x.2.2.1.symm⟩⟩, ⟨x.1.2, x.2.2.2⟩⟩
      invFun := fun s => ⟨(s.1.1, s.2.1), s.1.2.1, s.1.2.2.over.symm, s.2.2⟩
      left_inv := fun x => rfl
      right_inv := fun s => rfl }
  have htermImpl : ∀ Q : v.asIdeal.primesOver (𝓞 L),
      Nat.card {g : Gal(L/K) // ∀ y : 𝓞 L, g • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈
        (Q : Ideal (𝓞 L))} = v.asIdeal.ramificationIdxIn (𝓞 L) := by
    rintro ⟨Q, hQp, hIsOpenEqErase⟩
    haveI := hQp
    haveI := hIsOpenEqErase
    rw [cardIdentity_156 v j Q hIsOpenEqErase.over.symm]
    exact Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal Q
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma,
    Finset.sum_congr rfl (fun Q _ => htermImpl Q), Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

end IsMaximalOfIsIntegralOfIsMaximalTheory

theorem cardIdentity_74 [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    (Q : Ideal (𝓞 L)) (hQ : Q.IsPrime) (comapAlgebraMap_11 : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal) :
    Nat.card (𝓞 K ⧸ v.asIdeal) ^ Module.finrank K L =
      Nat.card (𝓞 L ⧸ Q) ^ (idealGal (L := L) v j).ncard := by
  haveI := hQ
  haveI : Q.LiesOver v.asIdeal := ⟨comapAlgebraMap_11.symm⟩
  have hIdealIdentity_16 :=
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 L) Gal(L/K)
  rw [Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q Gal(L/K), IsGalois.card_aut_eq_finrank] at hIdealIdentity_16
  have hnorm := Ideal.absNorm_pow_inertiaDeg (p := v.asIdeal) (q := Q)
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply] at hnorm
  rw [IsMaximalOfIsIntegralOfIsMaximalTheory.ncardAsIdeal v j, ← hnorm, ← hIdealIdentity_16, ← pow_mul]
  congr 1
  ring

end ArtinLSeries.GalIsDedekindDomainTheory.AbsNormApplyCardQuotApplyTheory

end

section

/- Upstream module P.ArtinLFunctions.ArtinLSeriesFactorization.CardIdentity2 -/





namespace ArtinLSeries.GalIsDedekindDomainTheory.AbsNormApplyCardQuotApplyTheory

open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

theorem cardIdentity_113 (v : HeightOneSpectrum (𝓞 K)) (p : HeightOneSpectrum (𝓞 ℚ))
    (hvImpl : v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal) (n : ℕ)
    (h : ∀ z : 𝓞 K, z ^ (Nat.card (𝓞 ℚ ⧸ p.asIdeal) ^ n) - z ∈ v.asIdeal) :
    ∃ j, Nat.card (𝓞 K ⧸ v.asIdeal) ^ j = Nat.card (𝓞 ℚ ⧸ p.asIdeal) ^ n := by
  classical
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  have : Finite (𝓞 ℚ ⧸ p.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ p.ne_bot
  let inst1 : Field (𝓞 ℚ ⧸ p.asIdeal) := Ideal.Quotient.field _
  let inst2 : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field _
  let asIdealOfFinite_2 : Fintype (𝓞 ℚ ⧸ p.asIdeal) := Fintype.ofFinite _
  let asIdealOfFinite : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  let asIdealInProof_5 : Algebra (𝓞 ℚ ⧸ p.asIdeal) (𝓞 K ⧸ v.asIdeal) :=
    Ideal.Quotient.algebraQuotientOfLEComap hvImpl.ge
  have hcard : Nat.card (𝓞 K ⧸ v.asIdeal) = Nat.card (𝓞 ℚ ⧸ p.asIdeal) ^
      Module.finrank (𝓞 ℚ ⧸ p.asIdeal) (𝓞 K ⧸ v.asIdeal) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := 𝓞 ℚ ⧸ p.asIdeal) (V := 𝓞 K ⧸ v.asIdeal)]
  have hφ : FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 ℚ ⧸ p.asIdeal) (𝓞 K ⧸ v.asIdeal) ^ n =
      1 := by
    ext x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      AlgEquiv.one_apply, ← Nat.card_eq_fintype_card]
    beta_reduce
    rw [← map_pow, ← sub_eq_zero, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact h z
  have hdvd : Module.finrank (𝓞 ℚ ⧸ p.asIdeal) (𝓞 K ⧸ v.asIdeal) ∣ n := by
    rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (𝓞 ℚ ⧸ p.asIdeal) (𝓞 K ⧸ v.asIdeal)]
    exact orderOf_dvd_of_pow_eq_one hφ
  refine ⟨n / Module.finrank (𝓞 ℚ ⧸ p.asIdeal) (𝓞 K ⧸ v.asIdeal), ?_⟩
  rw [hcard, ← pow_mul, Nat.mul_div_cancel' hdvd]

end ArtinLSeries.GalIsDedekindDomainTheory.AbsNormApplyCardQuotApplyTheory

end

section

/- Upstream module P.ArtinLFunctions.ArtinLSeriesFactorization.HeightOneSpectrumAsIdeal -/





namespace ArtinLSeries.GalIsDedekindDomainTheory

open NumberField IsDedekindDomain AbsNormApplyCardQuotApplyTheory

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem heightOneSpectrumAsIdeal_3 {K : Type} [Field K] [NumberField K] [Algebra K M] [IsGalois K M]
    (φ : Gal(M/K) → ℂ) (p : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) (hn : 1 ≤ n) :
    idealGalNcard (K := ℚ) (subtypeToMonoidHom (subgroupGal K M) (galInProof_3 φ)) p n / n =
      ∑ᶠ (vj : HeightOneSpectrum (𝓞 K) × ℕ)
        (_ : vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧
          Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ n),
        idealGalNcard φ vj.1 vj.2 / vj.2 := by
  classical
  set X := idealGal (K := ℚ) (L := M) p n with hAlgebraMapEqEval
  have hFDivisibility : X.Finite := asIdealIsMaximal p n
  set H := subgroupGal K M
  let g : Gal(M/ℚ) → ℂ := fun σ => if h : σ ∈ H then galInProof_3 φ ⟨σ, h⟩ else 0
  set S := {vj : HeightOneSpectrum (𝓞 K) × ℕ |
    vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧
      Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ n} with hSdef
  have hSfLeMul : S.Finite := by
    refine ((heightOneSpectrumEqAsIdeal_3 K p).prod (Set.finite_Iic (Ideal.absNorm p.asIdeal ^ n))).subset ?_
    rintro ⟨v, j⟩ ⟨hvImpl, -, hN⟩
    refine ⟨hvImpl, ?_⟩
    change j ≤ Ideal.absNorm p.asIdeal ^ n
    rw [← hN]
    exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (idealBound_3 v) j)
  have hA : ∑ᶠ x ∈ X, subtypeToMonoidHom H (galInProof_3 φ) x.2 =
      (Nat.card H : ℂ)⁻¹ * (Fintype.card Gal(M/ℚ)) * ∑ᶠ x ∈ X, g x.2 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hFDivisibility, finsum_mem_eq_finite_toFinset_sum _ hFDivisibility]
    have key : ∀ τ : Gal(M/ℚ), ∑ x ∈ hFDivisibility.toFinset, g (τ⁻¹ * x.2 * τ) =
        ∑ x ∈ hFDivisibility.toFinset, g x.2 := by
      intro τ
      refine Finset.sum_nbij'
        (fun x => (x.1.comap (MulSemiringAction.toRingHom Gal(M/ℚ) (𝓞 M) τ), τ⁻¹ * x.2 * τ))
        (fun x => (x.1.comap (MulSemiringAction.toRingHom Gal(M/ℚ) (𝓞 M) τ⁻¹), τ * x.2 * τ⁻¹))
        ?_ ?_ ?_ ?_ ?_
      · intro x hx
        rw [Set.Finite.mem_toFinset] at hx ⊢
        simpa using starRingEndMemSubring hx τ⁻¹
      · intro x hx
        rw [Set.Finite.mem_toFinset] at hx ⊢
        exact starRingEndMemSubring hx τ
      · intro x _
        refine Prod.ext ?_ ?_
        · ext y
          simp [Ideal.mem_comap]
        · simp [mul_assoc]
      · intro x _
        refine Prod.ext ?_ ?_
        · ext y
          simp [Ideal.mem_comap]
        · simp [mul_assoc]
      · intro x _
        rfl
    calc ∑ x ∈ hFDivisibility.toFinset, subtypeToMonoidHom H (galInProof_3 φ) x.2
        = ∑ x ∈ hFDivisibility.toFinset, (Nat.card H : ℂ)⁻¹ * ∑ τ : Gal(M/ℚ), g (τ⁻¹ * x.2 * τ) := rfl
      _ = (Nat.card H : ℂ)⁻¹ * ∑ τ : Gal(M/ℚ), ∑ x ∈ hFDivisibility.toFinset, g (τ⁻¹ * x.2 * τ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (Nat.card H : ℂ)⁻¹ * ∑ sumLeSum : Gal(M/ℚ), ∑ x ∈ hFDivisibility.toFinset, g x.2 := by
        simp_rw [key]
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have hC : ∀ vj ∈ S, ((idealGal (L := M) vj.1 vj.2).ncard : ℂ)⁻¹ * (vj.2 : ℂ)⁻¹ =
      (Nat.card H : ℂ)⁻¹ * (Fintype.card Gal(M/ℚ)) * (X.ncard : ℂ)⁻¹ * (n : ℂ)⁻¹ := by
    rintro ⟨v, j⟩ ⟨hvImpl, hj, hN⟩
    dsimp only at hvImpl hj hN ⊢
    haveI := v.isPrime
    obtain ⟨Q, -, hQ, hEvalIdentity_22⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 M) v.asIdeal ⊥
      (Ideal.comap_bot_le_of_injective _ (RingOfIntegers.algebraMap.injective (K := K) (L := M)))
    have comapAlgebraMap_11 : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = v.asIdeal := hEvalIdentity_22
    have hQp : Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = p.asIdeal := by
      rw [← algebraMapIdentity_166 (K := K) (M := M), ← Ideal.comap_comap, comapAlgebraMap_11, hvImpl]
    have h1 := cardIdentity_74 (K := K) (L := M) v j Q hQ comapAlgebraMap_11
    have h2 := cardIdentity_74 (K := ℚ) (L := M) p n Q hQ hQp
    rw [cardEqIdeal_3] at h1 h2
    rw [← hAlgebraMapEqEval] at h2
    set a := Ideal.absNorm p.asIdeal
    set b := Ideal.absNorm v.asIdeal
    set c := Nat.card (𝓞 M ⧸ Q)
    set A := (idealGal (L := M) v j).ncard
    set x := X.ncard
    set addSubmonoidInProof_2 := Module.finrank K M
    set d := Module.finrank ℚ M
    have ha : 2 ≤ a := idealBound_3 p
    have hd : 0 < d := Module.finrank_pos
    have hx : x ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at h2
      have : 2 ^ d ≤ a ^ d := Nat.pow_le_pow_left ha d
      have : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
      omega
    have key : n * x * addSubmonoidInProof_2 = d * A * j := by
      apply Nat.pow_right_injective ha
      dsimp only
      calc a ^ (n * x * addSubmonoidInProof_2) = (a ^ n) ^ (x * addSubmonoidInProof_2) := by rw [← pow_mul, mul_assoc]
        _ = (b ^ addSubmonoidInProof_2) ^ (j * x) := by rw [← hN, ← pow_mul,    ← pow_mul]; ring_nf
        _ = (c ^ x) ^ (A * j) := by rw [h1, ← pow_mul, ←          pow_mul]; ring_nf
        _ = a ^ (d * A * j) := by rw [← h2, ← pow_mul, mul_assoc]
    have hFinrankLeFactorial : 0 < addSubmonoidInProof_2 := Module.finrank_pos
    have hA0Impl : A ≠ 0 := by
      intro h0; rw [h0] at key; simp at key; omega
    have hj0 : j ≠ 0 := by omega
    rw [cardEqFinrank_8, Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
    have hAddSubmonoidEqKey : (n : ℂ) * x * addSubmonoidInProof_2 = d * A * j := by exact_mod_cast key
    have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have h2 : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    have h3 : (addSubmonoidInProof_2 : ℂ) ≠ 0 := by exact_mod_cast hFinrankLeFactorial.ne'
    have h4 : (A : ℂ) ≠ 0 := by exact_mod_cast hA0Impl
    have h5 : (j : ℂ) ≠ 0 := by exact_mod_cast hj0
    rw [← mul_inv, eq_comm, mul_inv_eq_iff_eq_mul₀ h1, mul_inv_eq_iff_eq_mul₀ h2, inv_mul_eq_iff_eq_mul₀ h3]
    rw [eq_comm, ← sub_eq_zero]
    have h6Impl : (A : ℂ) * j ≠ 0 := mul_ne_zero h4 h5
    field_simp
    linear_combination hAddSubmonoidEqKey
  have hD : ∑ᶠ x ∈ X, g x.2 = ∑ᶠ vj ∈ S, ∑ᶠ y ∈ idealGal (L := M) vj.1 vj.2, φ y.2 := by
    have argInProof_12 : ∀ vj : HeightOneSpectrum (𝓞 K) × ℕ,
        (idealGal (L := M) vj.1 vj.2).Finite := fun vj => asIdealIsMaximal _ _
    rw [finsum_mem_eq_finite_toFinset_sum _ hFDivisibility, finsum_mem_eq_finite_toFinset_sum _ hSfLeMul]
    rw [Finset.sum_congr rfl fun vj _ => finsum_mem_eq_finite_toFinset_sum _ (argInProof_12 vj)]
    rw [Finset.sum_sigma', ← Finset.sum_filter_of_ne (p := fun x => x.2 ∈ H)
      (fun x _ hx => by by_contra h; exact hx (dif_neg h))]
    symm
    refine Finset.sum_bij (fun z _ => (z.2.1, galInProof_6 z.2.2)) ?_ ?_ ?_ ?_
    · rintro ⟨⟨v, j⟩, ⟨Q, h⟩⟩ hz
      rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hz
      obtain ⟨⟨hvImpl, -, hN⟩, hQ, comapAlgebraMap_11, hf⟩ := hz
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨⟨hQ, ?_, fun y => ?_⟩, galMembership h⟩
      · change Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = p.asIdeal
        rw [← algebraMapIdentity_166 (K := K) (M := M), ← Ideal.comap_comap, comapAlgebraMap_11, hvImpl]
      · rw [galIdentity_2, cardEqIdeal_3, ← hN, ← cardEqIdeal_3]
        exact hf y
    · rintro ⟨⟨v, j⟩, ⟨Q, h⟩⟩ hz ⟨⟨v', j'⟩, ⟨Q', h'⟩⟩ hz' he
      rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hz hz'
      obtain ⟨⟨-, -, hN⟩, -, comapAlgebraMap_11, -⟩ := hz
      obtain ⟨⟨-, -, hN'⟩, -, hEvalIdentity_22, -⟩ := hz'
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      have hh : h = h' := AlgEquiv.ext fun y => congrArg (fun σ : Gal(M/ℚ) => σ y) he
      have hvv : v = v' := HeightOneSpectrum.ext (comapAlgebraMap_11.symm.trans hEvalIdentity_22)
      subst hh hvv
      have hjj : j = j' := Nat.pow_right_injective (idealBound_3 v) (hN.trans hN'.symm)
      subst hjj
      rfl
    · rintro ⟨Q, σ⟩ hx
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hx
      obtain ⟨⟨hQ, hQp, hf⟩, hσ⟩ := hx
      have hNeInProof : Q.comap (algebraMap (𝓞 K) (𝓞 M)) ≠ ⊥ := by
        intro hbot
        apply p.ne_bot
        change Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = p.asIdeal at hQp
        rw [← hQp, ← algebraMapIdentity_166 (K := K) (M := M), ← Ideal.comap_comap, hbot]
        exact Ideal.comap_bot_of_injective _ (RingOfIntegers.algebraMap.injective ℚ K)
      let v : HeightOneSpectrum (𝓞 K) := ⟨Q.comap (algebraMap (𝓞 K) (𝓞 M)), Ideal.IsPrime.comap _, hNeInProof⟩
      have hvp : v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal := by
        change (Q.comap _).comap _ = _
        rw [Ideal.comap_comap, algebraMapIdentity_166 (K := K) (M := M)]
        exact hQp
      have hfix : ∀ z : 𝓞 K, z ^ (Nat.card (𝓞 ℚ ⧸ p.asIdeal) ^ n) - z ∈ v.asIdeal := by
        intro z
        change algebraMap (𝓞 K) (𝓞 M) _ ∈ Q
        have h1 := hf (algebraMap (𝓞 K) (𝓞 M) z)
        have h2 : σ • algebraMap (𝓞 K) (𝓞 M) z = algebraMap (𝓞 K) (𝓞 M) z :=
          RingOfIntegers.ext (hσ (z : K))
        rw [h2] at h1
        rw [map_sub, map_pow, ← neg_sub]
        exact Q.neg_mem_iff.mpr h1
      obtain ⟨j, hj⟩ := cardIdentity_113 v p hvp n hfix
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0
          rw [pow_zero, cardEqIdeal_3] at hj
          have h2 : 2 ≤ Ideal.absNorm p.asIdeal ^ n :=
            (idealBound_3 p).trans (Nat.le_self_pow (by omega) _)
          omega
        · exact h0
      refine ⟨⟨(v, j), (Q, galInProof_4 ⟨σ, hσ⟩)⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
        refine ⟨⟨hvp, hj1, ?_⟩, hQ, rfl, fun y => ?_⟩
        · rw [← cardEqIdeal_3, ← cardEqIdeal_3]
          exact hj
        · rw [galIdentity_4, hj]
          exact hf y
      · exact Prod.ext rfl (galEqG ⟨σ, hσ⟩)
    · rintro ⟨⟨v, j⟩, ⟨Q, h⟩⟩ -
      change φ h = (if h' : galInProof_6 h ∈ H then galInProof_3 φ ⟨galInProof_6 h, h'⟩ else 0)
      rw [dif_pos (galMembership h)]
      exact (congrArg φ (galEqH h)).symm
  change idealGalNcard (K := ℚ) (subtypeToMonoidHom H (galInProof_3 φ)) p n / n = ∑ᶠ vj ∈ S, idealGalNcard φ vj.1 vj.2 / vj.2
  have hR : ∑ᶠ vj ∈ S, idealGalNcard φ vj.1 vj.2 / vj.2 = ∑ᶠ vj ∈ S,
      (Nat.card H : ℂ)⁻¹ * (Fintype.card Gal(M/ℚ)) * (X.ncard : ℂ)⁻¹ * (n : ℂ)⁻¹ *
        ∑ᶠ y ∈ idealGal (L := M) vj.1 vj.2, φ y.2 := by
    refine finsum_mem_congr rfl fun vj hvj => ?_
    rw [← hC vj hvj, idealGalNcard]
    ring
  rw [hR, ← mul_finsum_mem, ← hD, idealGalNcard, hA]
  ring

end ArtinLSeries.GalIsDedekindDomainTheory

end

section

/- Upstream module P.ArtinLFunctions.GaloisRepresentations.KeyHeightOneSpectrum -/




namespace ArtinLSeries.GalIsDedekindDomainTheory

open NumberField IsDedekindDomain

noncomputable section

private lemma idealBound_3 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

private lemma powIdentity_929 {a b k n : ℕ} (h : a ^ k = b ^ n) (s : ℂ) :
    (a : ℂ) ^ (-((k : ℂ) * s)) = (b : ℂ) ^ (-((n : ℂ) * s)) := by
  rw [← mul_neg, ← mul_neg, Complex.natCast_cpow_natCast_mul, Complex.natCast_cpow_natCast_mul]
  congr 1
  exact_mod_cast h

variable {K : Type} [Field K] [NumberField K]

private lemma asIdealNeBot (v : HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) ≠ ⊥ := by
  obtain ⟨x, hxv, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  exact Ideal.comap_ne_bot_of_integral_mem hx0 hxv
    (IsIntegral.tower_top (R := ℤ) (RingOfIntegers.isIntegral x))

private def finitePlaceEqFinrank (v : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 ℚ) :=
  ⟨v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)), by haveI := v.isPrime; infer_instance,
    asIdealNeBot v⟩

private lemma idealIdentity_142 (v : HeightOneSpectrum (𝓞 K)) :
    ∃ f : ℕ, 1 ≤ f ∧ Ideal.absNorm v.asIdeal = Ideal.absNorm (finitePlaceEqFinrank v).asIdeal ^ f := by
  haveI : Module.Finite (𝓞 ℚ) (𝓞 K) := Module.Finite.of_restrictScalars_finite ℤ _ _
  haveI : v.asIdeal.LiesOver (finitePlaceEqFinrank v).asIdeal := ⟨rfl⟩
  haveI := v.isPrime
  have e := Ideal.absNorm_pow_inertiaDeg (finitePlaceEqFinrank v).asIdeal v.asIdeal
  refine ⟨v.asIdeal.inertiaDeg (𝓞 ℚ), ?_, e.symm⟩
  by_contra hf
  have h0 : v.asIdeal.inertiaDeg (𝓞 ℚ) = 0 := by omega
  rw [h0, pow_zero] at e
  have := idealBound_3 v
  omega

private def idealIdentity_131 (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  (idealIdentity_142 v).choose

private def heightOneSpectrum_36 (vj : HeightOneSpectrum (𝓞 K) × ℕ) : HeightOneSpectrum (𝓞 ℚ) × ℕ :=
  (finitePlaceEqFinrank vj.1, idealIdentity_131 vj.1 * (vj.2 + 1) - 1)

private lemma asIdealIff_12 (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) (p : HeightOneSpectrum (𝓞 ℚ))
    (m : ℕ) : heightOneSpectrum_36 (v, j) = (p, m) ↔
      v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ j + 1 ∧
        Ideal.absNorm v.asIdeal ^ (j + 1) = Ideal.absNorm p.asIdeal ^ (m + 1) := by
  obtain ⟨h1, h2⟩ := (idealIdentity_142 v).choose_spec
  have hpos : 1 ≤ idealIdentity_131 v * (j + 1) := Nat.one_le_iff_ne_zero.mpr (by unfold idealIdentity_131; positivity)
  show (finitePlaceEqFinrank v, idealIdentity_131 v * (j + 1) - 1) = (p, m) ↔ _
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl⟩
    refine ⟨rfl, by omega, ?_⟩
    rw [Nat.sub_add_cancel hpos, h2, ← pow_mul]
    rfl
  · rintro ⟨hc, -, hpowImpl⟩
    have hp : finitePlaceEqFinrank v = p := HeightOneSpectrum.ext hc
    subst hp
    refine ⟨rfl, ?_⟩
    rw [h2, ← pow_mul] at hpowImpl
    have := Nat.pow_right_injective (idealBound_3 (finitePlaceEqFinrank v)) hpowImpl
    change idealIdentity_131 v * (j + 1) = m + 1 at this
    rw [this, Nat.add_sub_cancel]

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem keyHeightOneSpectrum [Algebra K M] [IsGalois K M]
    (φ : Gal(M/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    artinLSeries_6 (K := ℚ) (subtypeToMonoidHom (subgroupGal K M) (galInProof_3 φ)) s = artinLSeries_6 φ s := by
  have key : ∀ c : HeightOneSpectrum (𝓞 ℚ) × ℕ,
      ∑' b : heightOneSpectrum_36 (K := K) ⁻¹' {c}, idealAbsNorm_4 φ s (b : HeightOneSpectrum (𝓞 K) × ℕ) =
        idealAbsNorm_4 (subtypeToMonoidHom (subgroupGal K M) (galInProof_3 φ)) s c := by
    rintro ⟨p, m⟩
    have hmem : ∀ b : HeightOneSpectrum (𝓞 K) × ℕ, b ∈ heightOneSpectrum_36 (K := K) ⁻¹' {(p, m)} ↔
        b.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ b.2 + 1 ∧
          Ideal.absNorm b.1.asIdeal ^ (b.2 + 1) = Ideal.absNorm p.asIdeal ^ (m + 1) := by
      rintro ⟨v, j⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff]
      exact asIdealIff_12 v j p m
    have hfin : (heightOneSpectrum_36 (K := K) ⁻¹' {(p, m)} : Set (HeightOneSpectrum (𝓞 K) × ℕ)).Finite := by
      refine (((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K)
        (Ideal.absNorm p.asIdeal ^ (m + 1))).preimage
          (fun a _ b _ h => HeightOneSpectrum.ext h)).prod
            (Set.finite_Iic (Ideal.absNorm p.asIdeal ^ (m + 1)))).subset ?_
      rintro ⟨v, j⟩ hb
      obtain ⟨-, -, hpowImpl⟩ := (hmem (v, j)).mp hb
      have h2 := idealBound_3 v
      refine Set.mem_prod.mpr ⟨?_, ?_⟩
      · show Ideal.absNorm v.asIdeal ≤ _
        rw [← hpowImpl]
        exact Nat.le_self_pow (by omega) _
      · show j ≤ _
        rw [← hpowImpl]
        have hj : j + 1 ≤ 2 ^ (j + 1) := by
          first
            | exact (Nat.lt_two_pow_self).le
            | exact (Nat.lt_two_pow_self (j + 1)).le
        calc j ≤ j + 1 := by omega
          _ ≤ 2 ^ (j + 1) := hj
          _ ≤ _ := Nat.pow_le_pow_left h2 _
    have htermImpl : ∀ b : (heightOneSpectrum_36 (K := K) ⁻¹' {(p, m)} : Set (HeightOneSpectrum (𝓞 K) × ℕ)),
        idealAbsNorm_4 φ s b.1 = idealGalNcard φ b.1.1 (b.1.2 + 1) / ((b.1.2 + 1 : ℕ) : ℂ) *
          (Ideal.absNorm p.asIdeal : ℂ) ^ (-(((m : ℂ) + 1) * s)) := by
      rintro ⟨⟨v, j⟩, hb⟩
      obtain ⟨-, -, hpowImpl⟩ := (hmem (v, j)).mp hb
      have hc := powIdentity_929 hpowImpl s
      push_cast at hc
      simp only [idealAbsNorm_4]
      rw [hc]
      push_cast
      ring
    have hS : {vj : HeightOneSpectrum (𝓞 K) × ℕ |
        vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧
          Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ (m + 1)} =
        (fun b : HeightOneSpectrum (𝓞 K) × ℕ => (b.1, b.2 + 1)) '' (heightOneSpectrum_36 (K := K) ⁻¹' {(p, m)}) := by
      ext ⟨v, j⟩
      constructor
      · rintro ⟨hc, hj, hpowImpl⟩
        refine ⟨(v, j - 1), (hmem (v, j - 1)).mpr ⟨hc, by omega, ?_⟩, ?_⟩
        · rw [Nat.sub_add_cancel hj]
          exact hpowImpl
        · simp only [Prod.mk.injEq, true_and]
          omega
      · rintro ⟨⟨w, i⟩, hb, he⟩
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact (hmem (w, i)).mp hb
    have hinj : Function.Injective (fun b : HeightOneSpectrum (𝓞 K) × ℕ => (b.1, b.2 + 1)) := by
      rintro ⟨a, i⟩ ⟨b, k⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [Prod.mk.injEq, true_and]
      omega
    have h1 : ∑' b : (heightOneSpectrum_36 (K := K) ⁻¹' {(p, m)} : Set (HeightOneSpectrum (𝓞 K) × ℕ)),
        idealGalNcard φ b.1.1 (b.1.2 + 1) / ((b.1.2 + 1 : ℕ) : ℂ) =
        ∑ᶠ b ∈ (heightOneSpectrum_36 (K := K) ⁻¹' {(p, m)} : Set (HeightOneSpectrum (𝓞 K) × ℕ)),
          idealGalNcard φ b.1 (b.2 + 1) / ((b.2 + 1 : ℕ) : ℂ) := by
      rw [tsum_subtype (heightOneSpectrum_36 (K := K) ⁻¹' {(p, m)})
        (fun b : HeightOneSpectrum (𝓞 K) × ℕ => idealGalNcard φ b.1 (b.2 + 1) / ((b.2 + 1 : ℕ) : ℂ)),
        tsum_eq_finsum (hfin.subset (Set.support_indicator_subset)), finsum_mem_def]
    have h2 : ∑ᶠ b ∈ (heightOneSpectrum_36 (K := K) ⁻¹' {(p, m)} : Set (HeightOneSpectrum (𝓞 K) × ℕ)),
          idealGalNcard φ b.1 (b.2 + 1) / ((b.2 + 1 : ℕ) : ℂ) =
        ∑ᶠ vj ∈ (fun b : HeightOneSpectrum (𝓞 K) × ℕ => (b.1, b.2 + 1)) ''
          (heightOneSpectrum_36 (K := K) ⁻¹' {(p, m)}), idealGalNcard φ vj.1 vj.2 / (vj.2 : ℂ) :=
      (finsum_mem_image (f := fun vj : HeightOneSpectrum (𝓞 K) × ℕ =>
        idealGalNcard φ vj.1 vj.2 / (vj.2 : ℂ)) hinj.injOn).symm
    have hloc := heightOneSpectrumAsIdeal_3 φ p (m + 1) (by omega)
    rw [tsum_congr htermImpl, tsum_mul_right, h1, h2, ← hS]
    change (∑ᶠ (vj : HeightOneSpectrum (𝓞 K) × ℕ)
        (_ : vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧
          Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ (m + 1)),
        idealGalNcard φ vj.1 vj.2 / (vj.2 : ℂ)) * _ = _
    rw [← hloc]
    simp only [idealAbsNorm_4]
    push_cast
    ring
  have hSLeUniv := (summableInProof φ hs).hasSum.tsum_fiberwise heightOneSpectrum_36
  rw [show (fun c => ∑' b : heightOneSpectrum_36 (K := K) ⁻¹' {c}, idealAbsNorm_4 φ s (b : HeightOneSpectrum (𝓞 K) × ℕ)) =
    idealAbsNorm_4 (subtypeToMonoidHom (subgroupGal K M) (galInProof_3 φ)) s from funext key] at hSLeUniv
  exact hSLeUniv.tsum_eq

end

end ArtinLSeries.GalIsDedekindDomainTheory

end

section

/- Upstream module P.ArtinLFunctions.GaloisRepresentations.HasSumEqLinearMap -/












namespace ArtinLSeries.GalIsDedekindDomainTheory

open Complex

theorem linearMapEqMatrix_2 {ι W : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup W] [Module ℂ W] (b : Module.Basis ι ℂ W) (f : Module.End ℂ W) (c : ι → ℂ)
    (hf : ∀ i, f (b i) = c i • b i) :
    LinearMap.toMatrix b b f = Matrix.diagonal c := by
  ext i j
  rw [LinearMap.toMatrix_apply, hf, map_smul, Module.Basis.repr_self, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    simp
  · simp [Finsupp.single_apply, Ne.symm h, h]

theorem hasSumEqLinearMap {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (A : Module.End ℂ W) (n : ℕ) (hn : 1 ≤ n) (hA : A ^ n = 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ w : ℂ, HasSum (fun j : ℕ => LinearMap.trace ℂ W (A ^ (j + 1)) * z ^ (j + 1) / ((j : ℂ) + 1)) w ∧
      Complex.exp w = (LinearMap.det (1 - z • A))⁻¹ := by
  classical
  have hn0Impl : n ≠ 0 := by omega
  have hsq : Squarefree (Polynomial.X ^ n - Polynomial.C (1 : ℂ)) :=
    (Polynomial.separable_X_pow_sub_C (1 : ℂ) (by exact_mod_cast hn0Impl) one_ne_zero).squarefree
  have hss : A.IsSemisimple :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq (by simp [hA])
  have htop := hss.iSup_eigenspace_eq_top
  obtain ⟨t, htsImpl, hspanImpl, hli⟩ := exists_linearIndependent ℂ {v : W | ∃ μ : ℂ, A v = μ • v}
  have hspImpl : ⊤ ≤ Submodule.span ℂ (Set.range ((↑) : t → W)) := by
    rw [Subtype.range_coe, hspanImpl, ← htop]
    exact iSup_le fun μ v hvImpl => Submodule.subset_span ⟨μ, Module.End.mem_eigenspace_iff.mp hvImpl⟩
  let b : Module.Basis t ℂ W := Module.Basis.mk hli hspImpl
  haveI : Finite t := Module.Finite.finite_basis b
  haveI : Fintype t := Fintype.ofFinite t
  have hex : ∀ i : t, ∃ μ : ℂ, A i = μ • (i : W) := fun i => htsImpl i.2
  choose d hd using hex
  have hb : ∀ i, A (b i) = d i • b i := fun i => by
    rw [Module.Basis.mk_apply]
    exact hd i
  have hpowImpl : ∀ (k : ℕ) (i : t), (A ^ k) (b i) = d i ^ k • b i := by
    intro k i
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hb, smul_smul, pow_succ]
  have hnorm : ∀ i, ‖d i‖ = 1 := fun i => by
    have h1 : d i ^ n • b i = (1 : ℂ) • b i := by
      rw [← hpowImpl, hA, one_smul, Module.End.one_apply]
    exact norm_eq_one_of_pow_eq_one (smul_left_injective ℂ (b.ne_zero i) h1) hn0Impl
  have hlt : ∀ i, ‖z * d i‖ < 1 := fun i => by
    rw [norm_mul, hnorm, mul_one]
    exact hz
  have hNeInProof : ∀ i, 1 - z * d i ≠ 0 := fun i h => by
    have h2 : ‖z * d i‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    linarith [hlt i]
  have htrImpl : ∀ k : ℕ, LinearMap.trace ℂ W (A ^ k) = ∑ i, d i ^ k := fun k => by
    rw [LinearMap.trace_eq_matrix_trace ℂ b,
      linearMapEqMatrix_2 b _ _ (hpowImpl k), Matrix.trace_diagonal]
  have hdetImpl : LinearMap.det (1 - z • A) = ∏ i, (1 - z * d i) := by
    rw [← LinearMap.det_toMatrix b,
      linearMapEqMatrix_2 b _ (fun i => 1 - z * d i) ?_, Matrix.det_diagonal]
    intro i
    simp [hb, sub_smul, smul_smul]
  refine ⟨∑ i, -log (1 - z * d i), ?_, ?_⟩
  · have hs := hasSum_sum (s := Finset.univ) fun i _ => hasSum_taylorSeries_neg_log' (hlt i)
    convert hs using 1
    funext j
    rw [htrImpl, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, mul_comm (z ^ (j + 1))]
  · rw [hdetImpl, Complex.exp_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.exp_neg, Complex.exp_log (hNeInProof i)]

end ArtinLSeries.GalIsDedekindDomainTheory

end

section

/- Upstream module P.ArtinLFunctions.ArtinLSeriesFactorization.LinearMapIdentity -/


namespace ArtinLSeries.GalIsDedekindDomainTheory

open NumberField IsDedekindDomain
open scoped Pointwise

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem cardEqC_2 {α β : Type*} [DecidableEq α] (T : Finset (α × β)) (hT : T.Nonempty)
    (f : β → ℂ) (c : ℂ) (n : ℕ) (hn : n ≠ 0)
    (h : ∀ a ∈ T.image Prod.fst,
      ∑ x ∈ T with x.1 = a, f x.2 = n * c ∧ (T.filter (fun x => x.1 = a)).card = n) :
    (∑ x ∈ T, f x.2) / (T.card : ℂ) = c := by
  have hmapImpl : ∀ x ∈ T, x.1 ∈ T.image Prod.fst := fun x hx => Finset.mem_image_of_mem _ hx
  rw [← Finset.sum_fiberwise_of_maps_to hmapImpl, Finset.card_eq_sum_card_fiberwise hmapImpl,
    Finset.sum_congr rfl (fun a ha => (h a ha).1), Finset.sum_congr rfl (fun a ha => (h a ha).2)]
  have hNeInProof : ((T.image Prod.fst).card : ℂ) ≠ 0 := by
    exact_mod_cast (hT.image Prod.fst).card_pos.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  simp only [Finset.sum_const, nsmul_eq_mul, smul_eq_mul]
  push_cast
  field_simp

theorem qMembership_8 {v : HeightOneSpectrum (𝓞 K)} {σ : Gal(L/K)}
    {Q : Ideal (𝓞 L)} (hQ : Q.IsPrime) (hσ : IsFrobeniusAt v σ Q) {r : 𝓞 L} (hr : r ∈ Q) :
    σ • r ∈ Q := by
  have hq : Nat.card (𝓞 K ⧸ v.asIdeal) ≠ 0 := by
    intro h0
    have h := hσ 0
    rw [h0, pow_zero, smul_zero, zero_sub, neg_mem_iff] at h
    exact hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h)
  have h2 : r ^ Nat.card (𝓞 K ⧸ v.asIdeal) ∈ Q := Q.pow_mem_of_mem hr _ (Nat.pos_of_ne_zero hq)
  simpa using Q.add_mem (hσ r) h2

theorem cardMemQ {v : HeightOneSpectrum (𝓞 K)} {σ : Gal(L/K)} {Q : Ideal (𝓞 L)}
    (hσ : IsFrobeniusAt v σ Q) (j : ℕ) (y : 𝓞 L) :
    (σ ^ j) • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q := by
  induction j generalizing y with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' σ j, mul_smul, pow_succ (Nat.card (𝓞 K ⧸ v.asIdeal)) j, pow_mul]
    have h2 : ((σ ^ j) • y) ^ Nat.card (𝓞 K ⧸ v.asIdeal) -
        (y ^ Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ^ Nat.card (𝓞 K ⧸ v.asIdeal) ∈ Q := by
      rw [← Ideal.Quotient.eq, map_pow, map_pow, Ideal.Quotient.eq.mpr (ih y)]
    simpa using Q.add_mem (hσ ((σ ^ j) • y)) h2

theorem cardIffInertia {v : HeightOneSpectrum (𝓞 K)} {σ : Gal(L/K)}
    {Q : Ideal (𝓞 L)} (hσ : IsFrobeniusAt v σ Q) (j : ℕ) (g : Gal(L/K)) :
    (∀ y : 𝓞 L, g • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q) ↔
      g * (σ ^ j)⁻¹ ∈ Q.inertia Gal(L/K) := by
  rw [Ideal.mem_inertia]
  constructor
  · intro hg z
    have e : (g * (σ ^ j)⁻¹) • z - z =
        (g • ((σ ^ j)⁻¹ • z) - ((σ ^ j)⁻¹ • z) ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j)) -
        ((σ ^ j) • ((σ ^ j)⁻¹ • z) - ((σ ^ j)⁻¹ • z) ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j)) := by
      rw [mul_smul, smul_inv_smul]; ring
    rw [e]
    exact Q.sub_mem (hg _) (cardMemQ hσ j _)
  · intro hg y
    have e : g • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) =
        ((g * (σ ^ j)⁻¹) • ((σ ^ j) • y) - (σ ^ j) • y) +
        ((σ ^ j) • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j)) := by
      rw [mul_smul, inv_smul_smul]; ring
    rw [e]
    exact Q.add_mem (hg _) (cardMemQ hσ j y)

theorem powIff_49 {N : ℕ} {Q : Ideal (𝓞 L)} (τ g : Gal(L/K)) :
    (∀ y : 𝓞 L, g • y - y ^ N ∈ τ • Q) ↔ ∀ y : 𝓞 L, (τ⁻¹ * g * τ) • y - y ^ N ∈ Q := by
  simp only [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow']
  constructor
  · intro h y
    simpa [mul_smul] using h (τ • y)
  · intro h y
    simpa [mul_smul] using h (τ⁻¹ • y)

theorem mulIdentity_1563 {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) (τ g : Gal(L/K)) :
    isCyclotomicExtensionGalEquivZMod ρ (τ⁻¹ * g * τ) = isCyclotomicExtensionGalEquivZMod ρ g := by
  have h : ρ τ * ρ τ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  simp only [isCyclotomicExtensionGalEquivZMod, map_mul]
  rw [mul_assoc, LinearMap.trace_mul_comm, mul_assoc, h, mul_one]

open scoped Classical in
theorem univIdentity_85 {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) (v : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 L))
    (σ : Gal(L/K)) (hσ : IsFrobeniusAt v σ Q) (A : Module.End ℂ (inertiaInvariants ρ Q))
    (hA : ∀ x : inertiaInvariants ρ Q, (A x : V) = ρ σ x) (j : ℕ) :
    ∑ g ∈ Finset.univ.filter (fun g : Gal(L/K) =>
        ∀ y : 𝓞 L, g • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q), isCyclotomicExtensionGalEquivZMod ρ g =
      ((Finset.univ.filter (fun g : Gal(L/K) =>
        ∀ y : 𝓞 L, g • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q)).card : ℂ) *
        LinearMap.trace ℂ (inertiaInvariants ρ Q) (A ^ j) := by
  have hreImpl : ∀ f : Gal(L/K) → ℂ, ∑ g ∈ Finset.univ.filter (fun g : Gal(L/K) =>
        ∀ y : 𝓞 L, g • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q), f g =
      ∑ h : Q.inertia Gal(L/K), f ((h : Gal(L/K)) * σ ^ j) := by
    intro f
    refine (Finset.sum_nbij' (fun g => g * (σ ^ j)⁻¹) (fun h => h * σ ^ j) ?_ ?_ ?_ ?_ ?_).trans
      (Finset.sum_subtype (Finset.univ.filter (· ∈ Q.inertia Gal(L/K))) (by simp)
        (fun h => f (h * σ ^ j)))
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact (cardIffInertia hσ j g).mp hg
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      exact (cardIffInertia hσ j _).mpr (by simpa using hh)
    · intro g _
      simp
    · intro h _
      simp
    · intro g _
      simp
  have hcard : ((Finset.univ.filter (fun g : Gal(L/K) =>
        ∀ y : 𝓞 L, g • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q)).card : ℂ) =
      Fintype.card (Q.inertia Gal(L/K)) := by
    simpa using hreImpl (fun _ => 1)
  rw [hreImpl, hcard]
  obtain ⟨S, hSdef⟩ : ∃ S : Module.End ℂ V, S = ∑ h : Q.inertia Gal(L/K), ρ (h : Gal(L/K)) :=
    ⟨_, rfl⟩
  have hS : ∀ x, S x ∈ inertiaInvariants ρ Q := by
    intro x
    rw [inertiaInvariants, Representation.mem_invariants]
    intro h'
    simp only [hSdef, LinearMap.sum_apply, map_sum, MonoidHom.coe_comp, Function.comp_apply,
      Subgroup.coe_subtype]
    exact Fintype.sum_equiv (Equiv.mulLeft h') _ _ (fun h => by simp [map_mul])
  have hS2 : ∀ x ∈ inertiaInvariants ρ Q, S x = (Fintype.card (Q.inertia Gal(L/K)) : ℂ) • x := by
    intro x hx
    rw [inertiaInvariants, Representation.mem_invariants] at hx
    rw [hSdef, LinearMap.sum_apply, Finset.sum_congr rfl (fun h _ => by simpa using hx h),
      Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have hJNotMemA : ∀ k : ℕ, ∀ x : inertiaInvariants ρ Q, ((A ^ k) x : V) = ρ (σ ^ k) x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, hA, ih, pow_succ', map_mul, Module.End.mul_apply]
  let π : V →ₗ[ℂ] inertiaInvariants ρ Q := S.codRestrict (inertiaInvariants ρ Q) hS
  have key1Impl : ρ (σ ^ j) * S = (inertiaInvariants ρ Q).subtype ∘ₗ ((A ^ j) ∘ₗ π) := by
    refine LinearMap.ext fun x => ?_
    rw [Module.End.mul_apply, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      hJNotMemA]
    rfl
  have key2Impl : π ∘ₗ (inertiaInvariants ρ Q).subtype =
      (Fintype.card (Q.inertia Gal(L/K)) : ℂ) • LinearMap.id := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.smul_apply,
      LinearMap.id_apply, Submodule.coe_smul, π, LinearMap.codRestrict_apply]
    exact hS2 x x.2
  simp only [isCyclotomicExtensionGalEquivZMod, map_mul]
  rw [← map_sum (LinearMap.trace ℂ V), ← Finset.sum_mul, ← hSdef, LinearMap.trace_mul_comm, key1Impl,
    LinearMap.trace_comp_comm', LinearMap.comp_assoc, key2Impl, LinearMap.comp_smul, LinearMap.comp_id,
    map_smul, smul_eq_mul]

theorem linearMapIdentity_21 [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V) (v : HeightOneSpectrum (𝓞 K))
    (Q : Ideal (𝓞 L)) (hQ : Q.IsPrime) (comapAlgebraMap_11 : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal)
    (σ : Gal(L/K)) (hσ : IsFrobeniusAt v σ Q) (A : Module.End ℂ (inertiaInvariants ρ Q))
    (hA : ∀ x : inertiaInvariants ρ Q, (A x : V) = ρ σ x) (j : ℕ) (hj : 1 ≤ j) :
    idealGalNcard (isCyclotomicExtensionGalEquivZMod ρ) v j = LinearMap.trace ℂ (inertiaInvariants ρ Q) (A ^ j) := by
  classical
  have htrans : ∀ Q' : Ideal (𝓞 L), Q'.IsPrime →
      Q'.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal → ∃ τ : Gal(L/K), τ • Q = Q' := by
    intro Q' hQ' hQInProof_4
    haveI : Q.LiesOver v.asIdeal := ⟨comapAlgebraMap_11.symm⟩
    haveI : Q'.LiesOver v.asIdeal := ⟨hQInProof_4.symm⟩
    exact Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal Q Q' Gal(L/K)
  have hfin : (idealGal (L := L) v j).Finite := by
    refine (Set.finite_range (fun p : Gal(L/K) × Gal(L/K) => (p.1 • Q, p.2))).subset ?_
    rintro ⟨Q', g⟩ ⟨hQ', hQInProof_4, -⟩
    obtain ⟨τ, hτ⟩ := htrans Q' hQ' hQInProof_4
    exact ⟨(τ, g), by simp [hτ]⟩
  rw [idealGalNcard, finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card _ hfin]
  let F : Ideal (𝓞 L) → Finset Gal(L/K) := fun Q' => Finset.univ.filter
    (fun g : Gal(L/K) => ∀ y : 𝓞 L, g • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q')
  have hQuotIdentity : ∀ Q' g, g ∈ F Q' ↔
      ∀ y : 𝓞 L, g • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q' := by
    intro Q' g
    simp [F]
  have hLogIdentity_27 : σ ^ j ∈ F Q := (hQuotIdentity _ _).mpr (cardMemQ hσ j)
  refine cardEqC_2 _ ⟨(Q, σ ^ j), hfin.mem_toFinset.mpr ⟨hQ, comapAlgebraMap_11, cardMemQ hσ j⟩⟩
    (isCyclotomicExtensionGalEquivZMod ρ) _ (F Q).card (Finset.card_ne_zero_of_mem hLogIdentity_27) ?_
  intro a ha
  obtain ⟨⟨a', g0Impl⟩, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨ha1Impl, ha2Impl, -⟩ := hfin.mem_toFinset.mp hx
  obtain ⟨τ, rfl⟩ := htrans a' ha1Impl ha2Impl
  have hSLeUniv : hfin.toFinset.filter (fun x => x.1 = τ • Q) = (F (τ • Q)).image (Prod.mk (τ • Q)) := by
    ext ⟨b, g⟩
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_image, Prod.mk.injEq,
      hQuotIdentity]
    constructor
    · rintro ⟨⟨-, -, hg⟩, rfl⟩
      exact ⟨g, hg, rfl, rfl⟩
    · rintro ⟨g', hg', rfl, rfl⟩
      exact ⟨⟨ha1Impl, ha2Impl, hg'⟩, rfl⟩
  have hconj : ∀ g, g ∈ F (τ • Q) ↔ τ⁻¹ * g * τ ∈ F Q := fun g => by
    rw [hQuotIdentity, hQuotIdentity, powIff_49]
  have hback : ∀ g ∈ F Q, τ * g * τ⁻¹ ∈ F (τ • Q) := fun g hg => by
    rw [hconj, show τ⁻¹ * (τ * g * τ⁻¹) * τ = g by group]
    exact hg
  have hSumIdentity_43 : ∑ g ∈ F (τ • Q), isCyclotomicExtensionGalEquivZMod ρ g = ∑ g ∈ F Q, isCyclotomicExtensionGalEquivZMod ρ g :=
    Finset.sum_nbij' (fun g => τ⁻¹ * g * τ) (fun g => τ * g * τ⁻¹) (fun g hg => (hconj g).mp hg)
      hback (fun g _ => by group) (fun g _ => by group) (fun g _ => (mulIdentity_1563 ρ τ g).symm)
  have hCardinalEqCard : (F (τ • Q)).card = (F Q).card :=
    Finset.card_nbij' (fun g => τ⁻¹ * g * τ) (fun g => τ * g * τ⁻¹) (fun g hg => (hconj g).mp hg)
      hback (fun g _ => by group) (fun g _ => by group)
  rw [hSLeUniv, Finset.sum_image (fun x _ y _ h => Prod.mk_right_injective _ h),
    Finset.card_image_of_injective _ (Prod.mk_right_injective _)]
  refine ⟨?_, hCardinalEqCard⟩
  dsimp only
  rw [hSumIdentity_43]
  exact univIdentity_85 ρ v Q σ hσ A hA j

end ArtinLSeries.GalIsDedekindDomainTheory

end

section

/- Upstream module P.ArtinLFunctions.GaloisRepresentations.HasProdGtExp -/



namespace ArtinLSeries.GalIsDedekindDomainTheory

open Complex

theorem hasProdGtExp {α : Type} (f : α × ℕ → ℂ) (hf : Summable f) :
    HasProd (fun a => Complex.exp (∑' j, f (a, j))) (Complex.exp (∑' x, f x)) := by
  exact (hf.hasSum.prod_fiberwise fun a => (hf.prod_factor a).hasSum).cexp

end ArtinLSeries.GalIsDedekindDomainTheory

end

section

/- Upstream module P.ArtinLFunctions.GaloisRepresentations.HasProdGtIdeal -/






namespace ArtinLSeries.GalIsDedekindDomainTheory

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace EulerProduct

theorem idealBound_36 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  omega

theorem idealLtOne_3 (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  have h2 := idealBound_36 v
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  apply Real.rpow_lt_one_of_one_lt_of_neg
  · exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)
  · simp only [Complex.neg_re]
    linarith

end EulerProduct

open EulerProduct

theorem hasProdGtIdeal [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V)
    (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) (hP : ∀ v, IsEulerFactor ρ v (P v)) {s : ℂ}
    (hs : 1 < s.re) :
    HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
      (Complex.exp (artinLSeries_6 (isCyclotomicExtensionGalEquivZMod ρ) s)) := by
  choose Q hQ comapAlgebraMap_11 σ hσ A hA absoluteValueInProof_13 using hP
  have key : ∀ v, (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ =
      Complex.exp (∑' j, idealAbsNorm_4 (isCyclotomicExtensionGalEquivZMod ρ) s (v, j)) := by
    intro v
    have hz := idealLtOne_3 v hs
    have hpowImpl : ∀ k : ℕ, ∀ x, ((A v ^ k) x : V) = ρ (σ v ^ k) x := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ', Module.End.mul_apply, hA v, ih, pow_succ', map_mul, Module.End.mul_apply]
    have hAn : A v ^ orderOf (σ v) = 1 := by
      ext x
      rw [hpowImpl, pow_orderOf_eq_one, map_one]
      rfl
    obtain ⟨w, hw, hIsIntegralIdentity_3⟩ := hasSumEqLinearMap (A v) (orderOf (σ v))
      (orderOf_pos (σ v)) hAn hz
    have htermImpl : (fun j : ℕ => idealAbsNorm_4 (isCyclotomicExtensionGalEquivZMod ρ) s (v, j)) = fun j : ℕ =>
        LinearMap.trace ℂ _ (A v ^ (j + 1)) * ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ (j + 1) /
          ((j : ℂ) + 1) := by
      funext j
      simp only [idealAbsNorm_4]
      rw [linearMapIdentity_21 ρ v (Q v) (hQ v) (comapAlgebraMap_11 v) (σ v) (hσ v) (A v) (hA v) (j + 1) (by omega),
        show -(((j : ℂ) + 1) * s) = ((j + 1 : ℕ) : ℂ) * (-s) by push_cast; ring,
        Complex.cpow_nat_mul]
    rw [htermImpl, hw.tsum_eq, hIsIntegralIdentity_3, absoluteValueInProof_13 v]
  rw [show (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) =
      fun v => Complex.exp (∑' j, idealAbsNorm_4 (isCyclotomicExtensionGalEquivZMod ρ) s (v, j)) from funext key]
  exact hasProdGtExp (idealAbsNorm_4 (isCyclotomicExtensionGalEquivZMod ρ) s) (summableInProof (isCyclotomicExtensionGalEquivZMod ρ) hs)

end ArtinLSeries.GalIsDedekindDomainTheory

end

section

/-
Adapted from the Alpöge–Anonymous–Claude formal proofs, readable edition.
AndrewVSutherland/alpoge-anon-claude @ 91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14,
P/ArtinLFunctions/GaloisRepresentations/ClearExpIdentity.lean, and its dependency files.
Apache-2.0; see MIT_SOURCE.md. Independently states and proves the right-half-plane
identity from the HasProd property of arbitrary valid Artin Euler factors.
-/







namespace ArtinLSeries.RestrictMapQTheory

open NumberField


section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem subIdentity_204 (φ ψ : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    artinLSeries_6 (fun g => φ g - ψ g) s = artinLSeries_6 φ s - artinLSeries_6 ψ s := by
  have e : (fun g => φ g - ψ g) =
      fun g => ∑ b ∈ (Finset.univ : Finset Bool), (if b then (1 : ℂ) else -1) *
        (if b then φ else ψ) g := by
    funext g
    simp [Fintype.sum_bool, sub_eq_add_neg]
  rw [e, GalIsDedekindDomainTheory.sumIdentity_65 Finset.univ (fun b : Bool => if b then (1 : ℂ) else -1)
    (fun b => if b then φ else ψ) hs]
  simp [Fintype.sum_bool, sub_eq_add_neg]

theorem addIdentity_984 (φ ψ : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    artinLSeries_6 (fun g => φ g + ψ g) s = artinLSeries_6 φ s + artinLSeries_6 ψ s := by
  have e : (fun g => φ g + ψ g) =
      fun g => ∑ b ∈ (Finset.univ : Finset Bool), (1 : ℂ) * (if b then φ else ψ) g := by
    funext g
    simp [Fintype.sum_bool]
  rw [e, GalIsDedekindDomainTheory.sumIdentity_65 Finset.univ (fun _ : Bool => (1 : ℂ)) (fun b => if b then φ else ψ) hs]
  simp [Fintype.sum_bool]

end

theorem dedekindZetaEqExp_2 {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [IsGalois ℚ M] [Algebra K M] [IsGalois K M] {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      Complex.exp (artinLSeries_6 (K := ℚ) (L := M) (subtypeToMonoidHom (subgroupGal K M) (fun _ => 1)) s) := by
  rw [← GalIsDedekindDomainTheory.expEqDedekindZeta (L := M) hs]
  congr 1
  exact (GalIsDedekindDomainTheory.keyHeightOneSpectrum (M := M) (fun _ : Gal(M/K) => (1 : ℂ)) hs).symm

theorem dedekindZetaEqExp_3 {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M]
    [Algebra M₀ M] [IsGalois ℚ M] (K : IntermediateField ℚ M₀) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      Complex.exp (artinLSeries_6 (K := ℚ) (L := M) (subtypeToMonoidHom (subgroupGal_2 K M) (fun _ => 1)) s) := by
  haveI : IsGalois K M := IsGalois.tower_top_of_isGalois ℚ K M
  rw [dedekindZetaEqExp_2 (K := K) (M := M) hs, subgroupGalIdentity K]


/-- In the Galois ambient field, the explicit subgroup of the MIT proof agrees
with the Mathlib fixing subgroup. -/
theorem subgroupGalSelf {L : Type} [Field L] [NumberField L]
    (F : IntermediateField ℚ L) : subgroupGal_2 F L = F.fixingSubgroup := by
  rw [subgroupGalEqAlgebraMap]
  congr 1
  ext x
  change (∃ y ∈ F, algebraMap L L y = x) ↔ x ∈ F
  simp

end ArtinLSeries.RestrictMapQTheory

namespace Goldbach.Compositum

open IsDedekindDomain NumberField
open ArtinLSeries ArtinLSeries.RestrictMapQTheory

set_option maxHeartbeats 2000000 in
/-- On `Re(s) > 1`, the Artin Euler product for the difference of the four
permutation characters gives the Dedekind-zeta identity. This theorem does not
assume holomorphic continuation, nor does it assert existence of the product on
any larger domain. The local factors include ramified primes. -/
theorem c3_eulerProductIdentity
    {L V : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (K M : IntermediateField ℚ L) (ρ : Representation ℂ Gal(L/ℚ) V)
    (hχ : ∀ σ,
      ρ.character σ =
        (subtypeToMonoidHom (K.fixingSubgroup ⊓ M.fixingSubgroup) (fun _ => 1) σ +
          subtypeToMonoidHom (K.fixingSubgroup ⊔ M.fixingSubgroup) (fun _ => 1) σ) -
        (subtypeToMonoidHom K.fixingSubgroup (fun _ => 1) σ +
          subtypeToMonoidHom M.fixingSubgroup (fun _ => 1) σ))
    (P : HeightOneSpectrum (𝓞 ℚ) → ℂ → ℂ) (g : ℂ → ℂ)
    (hP : ∀ v, IsEulerFactor ρ v (P v))
    (hprod : ∀ s : ℂ, 1 < s.re →
      HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (g s)) :
    ∀ s : ℂ, 1 < s.re →
      g s * (dedekindZeta K s * dedekindZeta M s) =
        dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s := by
  intro s hs
  have hfe := (GalIsDedekindDomainTheory.hasProdGtIdeal ρ P hP hs).unique (hprod s hs)
  rw [dedekindZetaEqExp_3 (M := L) (K ⊔ M) hs, dedekindZetaEqExp_3 (M := L) (K ⊓ M) hs,
    dedekindZetaEqExp_3 (M := L) K hs, dedekindZetaEqExp_3 (M := L) M hs,
    subgroupGalIdentity_3, subgroupGalIdentity_2, subgroupGalSelf, subgroupGalSelf,
    ← hfe, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hc : isCyclotomicExtensionGalEquivZMod ρ = fun σ =>
      (subtypeToMonoidHom (K.fixingSubgroup ⊓ M.fixingSubgroup) (fun _ => 1) σ +
        subtypeToMonoidHom (K.fixingSubgroup ⊔ M.fixingSubgroup) (fun _ => 1) σ) -
      (subtypeToMonoidHom K.fixingSubgroup (fun _ => 1) σ +
        subtypeToMonoidHom M.fixingSubgroup (fun _ => 1) σ) := funext hχ
  rw [hc, subIdentity_204 _ _ hs, addIdentity_984 _ _ hs, addIdentity_984 _ _ hs]
  ring

end Goldbach.Compositum

section
namespace Goldbach.Compositum

open NumberField IsDedekindDomain
open ArtinLSeries
open scoped BigOperators

set_option maxHeartbeats 2000000 in
/-- C3 with the permutation characters and legal local factors stated explicitly. -/
theorem c3 : (by
  classical
  exact
    ∀ {L V : Type} [Field L] [NumberField L] [IsGalois ℚ L]
      [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (K M : IntermediateField ℚ L) (ρ : Representation ℂ (L ≃ₐ[ℚ] L) V),
      let π : Subgroup (L ≃ₐ[ℚ] L) → (L ≃ₐ[ℚ] L) → ℂ := fun H σ =>
        (Nat.card H : ℂ)⁻¹ * ∑ τ : L ≃ₐ[ℚ] L,
          if τ⁻¹ * σ * τ ∈ H then (1 : ℂ) else 0
      let euler : HeightOneSpectrum (𝓞 ℚ) → (ℂ → ℂ) → Prop := fun v P =>
        ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.comap (algebraMap (𝓞 ℚ) (𝓞 L)) = v.asIdeal ∧
          ∃ σ : L ≃ₐ[ℚ] L, (∀ x : 𝓞 L, σ • x - x ^ Nat.card (𝓞 ℚ ⧸ v.asIdeal) ∈ Q) ∧
            let W := Representation.invariants (ρ.comp (Q.inertia (L ≃ₐ[ℚ] L)).subtype)
            ∃ A : Module.End ℂ W, (∀ x : W, (A x : V) = ρ σ x) ∧
              ∀ z : ℂ, P z = LinearMap.det (1 - z • A)
      (∀ σ,
        ρ.character σ = (π (K.fixingSubgroup ⊓ M.fixingSubgroup) σ +
          π (K.fixingSubgroup ⊔ M.fixingSubgroup) σ) -
          (π K.fixingSubgroup σ + π M.fixingSubgroup σ)) →
      ∀ (P : HeightOneSpectrum (𝓞 ℚ) → ℂ → ℂ) (g : ℂ → ℂ),
        (∀ v, euler v (P v)) →
        (∀ s : ℂ, 1 < s.re →
          HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (g s)) →
        ∀ s : ℂ, 1 < s.re →
          g s * (dedekindZeta K s * dedekindZeta M s) =
            dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s : Prop) := by
  intro L V _ _ _ _ _ _ K M ρ π euler hχ P g hP hprod
  refine c3_eulerProductIdentity K M ρ ?_ P g hP hprod
  change ∀ σ, _ = _ at hχ
  simpa only [subtypeToMonoidHom, dite_eq_ite] using hχ

end Goldbach.Compositum
end

end

open scoped BigOperators in
theorem Conjectures.Goldbach.AlreadZetaCompositumC3 : (by
  classical
  exact
    ∀ {L V : Type} [Field L] [NumberField L] [IsGalois ℚ L]
      [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (K M : IntermediateField ℚ L) (ρ : Representation ℂ (L ≃ₐ[ℚ] L) V),
      let π : Subgroup (L ≃ₐ[ℚ] L) → (L ≃ₐ[ℚ] L) → ℂ := fun H σ =>
        (Nat.card H : ℂ)⁻¹ * Finset.sum (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (fun τ =>
          if τ⁻¹ * σ * τ ∈ H then (1 : ℂ) else 0)
      let euler : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) → (ℂ → ℂ) → Prop := fun v P =>
        ∃ Q : Ideal (NumberField.RingOfIntegers L), Q.IsPrime ∧ Q.comap (algebraMap (NumberField.RingOfIntegers ℚ) (NumberField.RingOfIntegers L)) = v.asIdeal ∧
          ∃ σ : L ≃ₐ[ℚ] L, (∀ x : NumberField.RingOfIntegers L, σ • x - x ^ Nat.card (NumberField.RingOfIntegers ℚ ⧸ v.asIdeal) ∈ Q) ∧
            let W := Representation.invariants (ρ.comp (Q.inertia (L ≃ₐ[ℚ] L)).subtype)
            ∃ A : Module.End ℂ W, (∀ x : W, (A x : V) = ρ σ x) ∧
              ∀ z : ℂ, P z = LinearMap.det (1 - z • A)
      (∀ σ,
        ρ.character σ = (π (K.fixingSubgroup ⊓ M.fixingSubgroup) σ +
          π (K.fixingSubgroup ⊔ M.fixingSubgroup) σ) -
          (π K.fixingSubgroup σ + π M.fixingSubgroup σ)) →
      ∀ (P : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) → ℂ → ℂ) (g : ℂ → ℂ),
        (∀ v, euler v (P v)) →
        (∀ s : ℂ, 1 < s.re →
          HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (g s)) →
        ∀ s : ℂ, 1 < s.re →
          g s * (NumberField.dedekindZeta K s * NumberField.dedekindZeta M s) =
            NumberField.dedekindZeta ↥(K ⊔ M) s * NumberField.dedekindZeta ↥(K ⊓ M) s) :=
  @Goldbach.Compositum.c3
