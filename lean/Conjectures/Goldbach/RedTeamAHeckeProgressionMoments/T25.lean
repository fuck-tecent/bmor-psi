import Mathlib.RingTheory.Polynomial.Subring
import Mathlib.Algebra.Algebra.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.AlgebraTower
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.Relrank
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.PurelyInseparable.Tower
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T24

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.FieldTheory.FunctionField.Place.Extension.IntegralBasis.AlmostEverywhere
section
section
open Module Polynomial
namespace TauCeti
namespace Place
universe u v v'
variable {k : Type u} {F : Type v} {F' : Type v'}
variable [Field k] [Field F] [Algebra k F]
noncomputable local instance (priority := 10) instAlgebraintegersextensionAt723L7 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    Algebra P0.integers E0 :=
  TauCeti.Place.algebraIntegersExtension E0 P0
noncomputable local instance (priority := 10) instIsscalartowerintegersextensionAt723L7 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    IsScalarTower P0.integers F0 E0 :=
  TauCeti.Place.isScalarTowerIntegersExtension E0 P0
theorem finite_setOf_not_isIntegral [Ring F'] [Algebra F F']
    (hF : IsFunctionField k F) (x : F') (hx : IsIntegral F x) :
    {P : Place k F | ¬ IsIntegral P.integers x}.Finite := by
  let p : F[X] := minpoly F x
  let S : Set (Place k F) :=
    ⋃ n ∈ p.support, {P : Place k F | P.ord (p.coeff n) < 0}
  have hS : S.Finite := p.support.finite_toSet.biUnion fun n _ ↦
    finite_setOf_ord_neg hF (p.coeff n)
  refine hS.subset fun P hP ↦ ?_
  by_contra hPS
  apply hP
  have hcoeff : (↑p.coeffs : Set F) ⊆ P.integers := by
    intro a ha
    obtain ⟨n, hn, rfl⟩ := Polynomial.mem_coeffs_iff.mp ha
    exact P.mem_integers_iff_ord_nonneg.mpr
      (not_lt.mp fun hneg ↦ hPS (by
        simp only [S, Set.mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨n, hn, hneg⟩))
  refine ⟨p.toSubring P.integers.toSubring hcoeff,
    (Polynomial.monic_toSubring p P.integers.toSubring hcoeff).mpr
      (minpoly.monic hx), ?_⟩
  have hmap : (p.toSubring P.integers.toSubring hcoeff).map
      (algebraMap P.integers F) = p :=
    Polynomial.map_toSubring p P.integers.toSubring hcoeff
  rw [IsScalarTower.algebraMap_eq P.integers F F', ← Polynomial.eval₂_map, hmap,
    ← Polynomial.aeval_def]
  exact minpoly.aeval F x
theorem finite_setOf_not_exists_map_eq_and_separable (hF : IsFunctionField k F) (p : F[X])
    (hp : p.Separable) :
    {P : Place k F | ¬ ∃ φ : P.integers[X], φ.map (algebraMap P.integers F) = p ∧
      (φ.map (IsLocalRing.residue P.integers)).Separable}.Finite := by
  classical
  obtain ⟨a, b, hab⟩ := hp
  let S : Set (Place k F) := ⋃ q ∈ ({p, a, b} : Finset F[X]),
    ⋃ n ∈ q.support, {P : Place k F | P.ord (q.coeff n) < 0}
  have hS : S.Finite := Set.Finite.biUnion (Finset.finite_toSet _) fun q _ ↦
    q.support.finite_toSet.biUnion fun n _ ↦ finite_setOf_ord_neg hF (q.coeff n)
  refine hS.subset fun P hP ↦ ?_
  by_contra hPS
  apply hP
  have hcoeff : ∀ q ∈ ({p, a, b} : Finset F[X]),
      (q.coeffs : Set F) ⊆ P.integers.toSubring := fun q hq c hc ↦ by
    obtain ⟨n, hn, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
    refine P.mem_integers_iff_ord_nonneg.mpr (not_lt.mp fun hneg ↦ hPS ?_)
    simp only [S, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨q, hq, n, mem_support_iff.mpr (by simpa using hn), hneg⟩
  set φ := p.toSubring _ (hcoeff _ (by simp))
  set A := a.toSubring _ (hcoeff a (by simp))
  set B := b.toSubring _ (hcoeff b (by simp))
  have hφ : φ.map (algebraMap P.integers F) = p := map_toSubring _ _ _
  have hAB : A * φ + B * derivative φ = 1 := by
    refine map_injective _ (IsFractionRing.injective P.integers F) ?_
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map, hφ,
      Polynomial.map_one]
    exact (congrArg₂ (· * p + · * derivative p) (map_toSubring _ _ _)
      (map_toSubring _ _ _)).trans hab
  exact ⟨φ, hφ, Polynomial.Separable.map ⟨A, B, hAB⟩⟩
variable [Field F'] [Algebra F F']
theorem finite_setOf_not_isIntegralBasis (hF : IsFunctionField k F) {ι : Type*}
    [FiniteDimensional F F'] [Algebra.IsSeparable F F'] (b : Basis ι F F') :
    {P : Place k F | ¬ P.IsIntegralBasis F' b}.Finite := by
  classical
  let _ := FiniteDimensional.fintypeBasisIndex b
  have hb : (⋃ i, {P : Place k F | ¬ IsIntegral P.integers (b i)}).Finite :=
    Set.finite_iUnion fun i ↦
      finite_setOf_not_isIntegral hF (b i) (Algebra.IsIntegral.isIntegral (b i))
  have hbdual : (⋃ i, {P : Place k F | ¬ IsIntegral P.integers (b.traceDual i)}).Finite :=
    Set.finite_iUnion fun i ↦ finite_setOf_not_isIntegral hF (b.traceDual i)
      (Algebra.IsIntegral.isIntegral (b.traceDual i))
  refine (hb.union hbdual).subset fun P hP ↦ ?_
  by_contra hPmem
  apply hP
  apply IsIntegralBasis.of_isIntegral_of_isIntegral_traceDual F' P b
  · intro i
    by_contra hi
    exact hPmem (Or.inl (Set.mem_iUnion_of_mem i hi))
  · intro i
    by_contra hi
    exact hPmem (Or.inr (Set.mem_iUnion_of_mem i hi))
end Place
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Different.Divisor
section
section
open Module
open scoped nonZeroDivisors
noncomputable local instance instLiftalgebraAt724L3 (R0 : Type*) [CommRing R0] (K0 : Type*) [Field K0]
    [Algebra R0 K0] [FaithfulSMul R0 K0] : Algebra (FractionRing R0) K0 :=
  FractionRing.liftAlgebra R0 K0
noncomputable local instance instIsscalartower_liftalgebraAt724L3 (R0 : Type*) [CommRing R0] (K0 : Type*) [Field K0]
    [Algebra R0 K0] [FaithfulSMul R0 K0] : IsScalarTower R0 (FractionRing R0) K0 :=
  FractionRing.isScalarTower_liftAlgebra R0 K0
namespace TauCeti
universe u u' v v'
variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']
variable [FiniteDimensional F F'] [Algebra.IsSeparable F F']
namespace Place
noncomputable local instance (priority := 10) instAlgebraintegersextensionAt724L12 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    Algebra P0.integers E0 :=
  TauCeti.Place.algebraIntegersExtension E0 P0
noncomputable local instance (priority := 10) instIsscalartowerintegersextensionAt724L12 {k0 F0 : Type*} [Field k0] [Field F0] [Algebra k0 F0]
    (E0 : Type*) (P0 : TauCeti.Place k0 F0) [Semiring E0] [Algebra F0 E0] :
    IsScalarTower P0.integers F0 E0 :=
  TauCeti.Place.isScalarTowerIntegersExtension E0 P0
section Finiteness
variable (k F)
theorem finite_setOf_differentExponent_ne_zero (hF : IsFunctionField k F) :
    {P' : Place k' F' | differentExponent k F P' ≠ 0}.Finite := by
  classical
  set b : Basis (Fin (finrank F F')) F F' := finBasis F F'
  set bad : Set (Place k F) :=
    {P | P.ord (Algebra.discr F b) ≠ 0} ∪ ⋃ i, {P | ¬ IsIntegral P.integers (b i)} with hbaddef
  have hbad : bad.Finite :=
    (finite_setOf_ord_ne_zero hF _).union (Set.finite_iUnion fun i ↦
      finite_setOf_not_isIntegral hF (b i) (IsIntegral.of_finite F (b i)))
  refine (hbad.biUnion fun P _ ↦ finite_setOf_restrict_eq (k' := k') (F' := F') k F P).subset ?_
  intro Q hQ
  rw [Set.mem_iUnion₂]
  refine ⟨Q.restrict k F, ?_, rfl⟩
  by_contra hmem
  simp only [hbaddef, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_not,
    not_exists] at hmem
  exact hQ (differentExponent_eq_zero_of_ord_discr_eq_zero k F Q hmem.2 hmem.1)
theorem finite_setOf_exists_differentExponent_ne_zero (hF : IsFunctionField k F) :
    {P : Place k F | ∃ P' : Place k' F',
      P'.restrict k F = P ∧ differentExponent k F P' ≠ 0}.Finite := by
  have himg := (finite_setOf_differentExponent_ne_zero (k' := k') (F' := F') k F hF).image
    (fun P' : Place k' F' ↦ P'.restrict k F)
  have hsub : {P : Place k F | ∃ P' : Place k' F',
      P'.restrict k F = P ∧ differentExponent k F P' ≠ 0}
      ⊆ (fun P' : Place k' F' ↦ P'.restrict k F) '' {P' | differentExponent k F P' ≠ 0} := by
    rintro P ⟨P', hres, hne⟩
    exact ⟨P', hne, hres⟩
  exact himg.subset hsub
theorem finite_setOf_ramificationIdx_ne_one (hF : IsFunctionField k F) :
    {P' : Place k' F' | ramificationIdx F P' ≠ 1}.Finite :=
  (finite_setOf_differentExponent_ne_zero k F hF).subset fun P' hP' hd ↦ hP' <| by
    have := ramificationIdx_le_differentExponent_add_one k F P'
    have := ramificationIdx_pos F P'
    omega
end Finiteness
end Place
namespace Divisor
open AlgebraicGeometry
variable (k' F') (hF : IsFunctionField k F)
noncomputable def different : Divisor k' F' :=
  Finsupp.ofSupportFinite (fun P' ↦ (Place.differentExponent k F P' : ℤ))
    ((Place.finite_setOf_differentExponent_ne_zero (k' := k') (F' := F') k F hF).subset
      fun _ hP' ↦ by simpa using hP')
@[simp]
theorem coeff_different (P' : Place k' F') :
    (different k' F' hF).coeff P' = Place.differentExponent k F P' :=
  (rfl)
theorem mem_support_different_iff {P' : Place k' F'} :
    P' ∈ (different k' F' hF).support ↔ Place.differentExponent k F P' ≠ 0 := by
  rw [WeilDivisor.mem_support_iff, coeff_different, ne_eq, Nat.cast_eq_zero]
theorem isEffective_different : (different k' F' hF).IsEffective := by
  refine (WeilDivisor.isEffective_iff _).mpr fun P' ↦ ?_
  rw [coeff_different]
  exact Int.natCast_nonneg _
theorem zero_le_different : 0 ≤ different k' F' hF :=
  WeilDivisor.isEffective_iff_zero_le.mp (isEffective_different k' F' hF)
theorem zero_le_degree_different : 0 ≤ degree (different k' F' hF) :=
  degree_nonneg (zero_le_different k' F' hF)
theorem mem_support_different_iff_not_isUnramifiedAt {P' : Place k' F'} :
    P' ∈ (different k' F' hF).support ↔ ¬ Algebra.IsUnramifiedAt ((P'.restrict k F).integers)
      (Place.centerIntegralClosure k F P').asIdeal := by
  rw [mem_support_different_iff, ne_eq, Place.differentExponent_eq_zero_iff]
theorem mem_support_different_of_one_lt_ramificationIdx {P' : Place k' F'}
    (h : 1 < Place.ramificationIdx F P') : P' ∈ (different k' F' hF).support :=
  (mem_support_different_iff k' F' hF).mpr
    (Place.differentExponent_pos_of_one_lt_ramificationIdx k F P' h).ne'
theorem ramificationIdx_le_coeff_different_add_one (P' : Place k' F') :
    (Place.ramificationIdx F P' : ℤ) ≤ (different k' F' hF).coeff P' + 1 := by
  rw [coeff_different]
  exact_mod_cast Place.ramificationIdx_le_differentExponent_add_one k F P'
theorem different_eq_zero_iff :
    different k' F' hF = 0 ↔ ∀ P' : Place k' F', Place.differentExponent k F P' = 0 := by
  refine ⟨fun h P' ↦ ?_, fun h ↦ ?_⟩
  · simpa using congrArg (fun D ↦ WeilDivisor.coeff D P') h
  · apply WeilDivisor.ext
    intro P'
    simpa using h P'
end Divisor
end TauCeti
end
end

-- TauCeti.LinearAlgebra.LinearIndependent.Algebra
section
section
namespace TauCeti
theorem linearIndependent_of_linearIndependent_mul_of_mem_span {R S L : Type*} [CommSemiring R]
    [CommSemiring S] [Semiring L] [Algebra R L] [Algebra S L] [FaithfulSMul S L]
    {κ ι : Type*} {γ : κ → L} {β : ι → L}
    (hγ : ∀ x : S, algebraMap S L x ∈ Submodule.span R (Set.range γ))
    (h : LinearIndependent R fun p : ι × κ ↦ γ p.2 * β p.1) :
    LinearIndependent S β := by
  classical
  choose c hc using fun x ↦ Finsupp.mem_span_range_iff_exists_finsupp.mp (hγ x)
  rw [linearIndependent_iff'ₛ] at h ⊢
  intro s f g hfg i hi
  let T := s.biUnion fun j ↦ (c (f j)).support ∪ (c (g j)).support
  have hexpand (x : S) (hx : (c x).support ⊆ T) :
      algebraMap S L x = ∑ m ∈ T, c x m • γ m := by
    rw [← hc x, Finsupp.sum_of_support_subset _ hx]
    intro m _
    simp
  have hsum (a : ι → S) (ha : ∀ j ∈ s, (c (a j)).support ⊆ T) :
      ∑ j ∈ s, a j • β j = ∑ p ∈ s ×ˢ T, c (a p.1) p.2 • (γ p.2 * β p.1) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Algebra.smul_def, hexpand (a j) (ha j hj), Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ smul_mul_assoc _ _ _
  have hT (j : ι) (hj : j ∈ s) : (c (f j)).support ∪ (c (g j)).support ⊆ T :=
    Finset.subset_biUnion_of_mem (fun j ↦ (c (f j)).support ∪ (c (g j)).support) hj
  have hf : ∀ j ∈ s, (c (f j)).support ⊆ T := fun j hj ↦
    Finset.subset_union_left.trans (hT j hj)
  have hg : ∀ j ∈ s, (c (g j)).support ⊆ T := fun j hj ↦
    Finset.subset_union_right.trans (hT j hj)
  have hcoeff := h (s ×ˢ T) (fun p ↦ c (f p.1) p.2) (fun p ↦ c (g p.1) p.2)
    ((hsum f hf).symm.trans (hfg.trans (hsum g hg)))
  apply FaithfulSMul.algebraMap_injective S L
  rw [hexpand (f i) (hf i hi), hexpand (g i) (hg i hi)]
  exact Finset.sum_congr rfl fun m hm ↦ by
    rw [hcoeff (i, m) (Finset.mem_product.mpr ⟨hi, hm⟩)]
end TauCeti
end
end

-- TauCeti.RingTheory.AlgebraTower
section
section
namespace LinearIndependent
variable {R S M : Type*} [Semiring R] [Semiring S] [AddCommMonoid M]
variable [Module R S] [Module S M] [Module R M] [IsScalarTower R S M]
theorem of_smul_of_span_eq_top {ι κ : Type*} {b : κ → S} {c : ι → M}
    (h : LinearIndependent R fun p : ι × κ ↦ b p.2 • c p.1)
    (hb : Submodule.span R (Set.range b) = ⊤) : LinearIndependent S c := by
  rw [LinearIndependent, Finsupp.linearCombination_smul] at h
  have hs := (span_range_eq_top_iff_surjective_finsuppLinearCombination (R := R) (v := b)).mp hb
  exact Function.Injective.of_comp_right
    (f := Finsupp.linearCombination S c)
    (g := Finsupp.mapRange (Finsupp.linearCombination R b) (map_zero _) ∘
      Finsupp.curryLinearEquiv R) h
    ((Finsupp.mapRange_surjective _ (map_zero _) hs).comp
      (Finsupp.curryLinearEquiv R).surjective)
end LinearIndependent
end
end

-- TauCeti.FieldTheory.IntermediateField.LinearDisjoint
section
section
noncomputable section
open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin
section
namespace TauCeti
end TauCeti
open TauCeti
universe u v
variable {k : Type u} {L : Type v} [Field k] [Field L] [Algebra k L]
theorem IntermediateField.extendScalars_sup_right_eq_adjoin (A D : IntermediateField k L) :
    IntermediateField.extendScalars (le_sup_right : D ≤ A ⊔ D) =
      IntermediateField.adjoin D (A : Set L) := by
  apply IntermediateField.restrictScalars_injective k
  rw [IntermediateField.extendScalars_restrictScalars,
    IntermediateField.restrictScalars_adjoin_eq_sup, sup_comm,
    IntermediateField.adjoin_self]
theorem IntermediateField.relfinrank_sup_right_eq_finrank_of_linearDisjoint
    (A D : IntermediateField k L) [Algebra.IsAlgebraic k A] (hAD : A.LinearDisjoint D) :
    IntermediateField.relfinrank D (A ⊔ D) =
      Module.finrank k A := by
  rw [IntermediateField.relfinrank_eq_finrank_of_le (le_sup_right : D ≤ A ⊔ D),
    IntermediateField.extendScalars_sup_right_eq_adjoin]
  exact congrArg Cardinal.toNat hAD.adjoin_rank_eq_rank_left_of_isAlgebraic_left
theorem IntermediateField.coe_sup_eq_span_of_isAlgebraic_left (A D : IntermediateField k L)
    [Algebra.IsAlgebraic k A] :
    ((A ⊔ D : IntermediateField k L) : Set L) = Submodule.span A (D : Set L) := by
  have hclosure : (Submonoid.closure (D : Set L) : Set L) ⊆ Submodule.span A (D : Set L) :=
    fun _ hy ↦ Submodule.subset_span
      ((Submonoid.closure_le (S := D.toSubalgebra.toSubmonoid)).mpr subset_rfl hy)
  rw [← IntermediateField.adjoin_self k D, ← IntermediateField.restrictScalars_adjoin_eq_sup,
    IntermediateField.adjoin_self, IntermediateField.coe_restrictScalars,
    ← IntermediateField.coe_toSubalgebra,
    IntermediateField.adjoin_intermediateField_toSubalgebra_of_isAlgebraic_left,
    ← Subalgebra.coe_toSubmodule, Algebra.adjoin_eq_span_of_subset A hclosure]
theorem IntermediateField.span_subset_span_of_le {S S' : IntermediateField k L}
    (h : S ≤ S') (t : Set L) : (Submodule.span S t : Set L) ⊆ Submodule.span S' t :=
  letI : Algebra S S' := (IntermediateField.inclusion h).toAlgebra
  haveI : IsScalarTower S S' L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  Submodule.span_subset_span S S' t
theorem IntermediateField.LinearDisjoint.linearIndependent_sup_of_isAlgebraic_left
    {A B C : IntermediateField k L} [Algebra.IsAlgebraic k A] (h : A.LinearDisjoint B)
    (hCB : C ≤ B) {ι : Type*} {β : ι → L} (hβB : ∀ i, β i ∈ B) (hβ : LinearIndependent C β) :
    LinearIndependent (A ⊔ C : IntermediateField k L) β := by
  classical
  let γ := Module.Basis.ofVectorSpace k C
  let γ' : _ → L := fun m ↦ (γ m : L)
  have hprod : LinearIndependent A fun p : ι × _ ↦ γ' p.2 * β p.1 := by
    have hk : LinearIndependent k fun p : _ × ι ↦ γ p.1 • β p.2 :=
      linearIndependent_smul γ.linearIndependent hβ
    have hkB : LinearIndependent k fun p : _ × ι ↦
        (⟨γ p.1 • β p.2, B.mul_mem (hCB (γ p.1).2) (hβB p.2)⟩ : B) :=
      .of_comp B.val.toLinearMap hk
    have hA := h.linearIndependent_right hkB
    exact (hA.comp (Equiv.prodComm _ _) (Equiv.injective _))
  refine linearIndependent_of_linearIndependent_mul_of_mem_span (fun x ↦ ?_) hprod
  have hC : (C : Set L) ⊆ Submodule.span A (Set.range γ') := by
    intro c hc
    have hck : c ∈ Submodule.span k (Set.range γ') := by
      have hmem := γ.mem_span (⟨c, hc⟩ : C)
      have := Submodule.mem_map_of_mem (f := C.val.toLinearMap) hmem
      rwa [Submodule.map_span, ← Set.range_comp] at this
    exact Submodule.span_le_restrictScalars k A _ hck
  have hx : (x : L) ∈ ((A ⊔ C : IntermediateField k L) : Set L) := x.2
  rw [IntermediateField.coe_sup_eq_span_of_isAlgebraic_left] at hx
  exact Submodule.span_le.mpr hC hx
theorem IntermediateField.relrank_sup_sup_eq_relrank_of_linearDisjoint
    (A B C : IntermediateField k L) (hCB : C ≤ B) [Algebra.IsAlgebraic k A]
    (h : A.LinearDisjoint B) :
    IntermediateField.relrank (A ⊔ C) (A ⊔ B) = IntermediateField.relrank C B := by
  have hle : A ⊔ C ≤ A ⊔ B := sup_le_sup_left hCB A
  let β₀ := Module.Basis.ofVectorSpace C (IntermediateField.extendScalars hCB)
  let β : _ → L := fun i ↦ (β₀ i : L)
  have hβB : ∀ i, β i ∈ B := fun i ↦ (β₀ i).2
  have hβ : LinearIndependent C β :=
    β₀.linearIndependent.map' (IntermediateField.extendScalars hCB).val.toLinearMap
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hβ' := h.linearIndependent_sup_of_isAlgebraic_left hCB hβB hβ
  have hspan : Subalgebra.toSubmodule (IntermediateField.extendScalars hle).toSubalgebra =
      Submodule.span (A ⊔ C : IntermediateField k L) (Set.range β) := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
    · have hB : (B : Set L) ⊆ Submodule.span (A ⊔ C : IntermediateField k L) (Set.range β) := by
        intro b hb
        have hmem := β₀.mem_span (⟨b, hb⟩ : IntermediateField.extendScalars hCB)
        have := Submodule.mem_map_of_mem
          (f := (IntermediateField.extendScalars hCB).val.toLinearMap) hmem
        rw [Submodule.map_span, ← Set.range_comp] at this
        exact IntermediateField.span_subset_span_of_le le_sup_right _ this
      have hAB : x ∈ Submodule.span A (B : Set L) := by
        rw [← SetLike.mem_coe, ← IntermediateField.coe_sup_eq_span_of_isAlgebraic_left]
        exact hx
      exact Submodule.span_le.mpr hB (IntermediateField.span_subset_span_of_le le_sup_left _ hAB)
    · rintro _ ⟨i, rfl⟩
      exact le_sup_right (a := A) (hβB i)
  rw [IntermediateField.relrank_eq_rank_of_le hle, IntermediateField.relrank_eq_rank_of_le hCB,
    ← IntermediateField.rank_eq_rank_subalgebra, ← Subalgebra.rank_toSubmodule, hspan,
    rank_span hβ', ← β₀.mk_eq_rank'', Cardinal.mk_range_eq _ hβ'.injective]
theorem IntermediateField.relfinrank_sup_sup_eq_relfinrank_of_linearDisjoint
    (A B C : IntermediateField k L) (hCB : C ≤ B)
    [Algebra.IsAlgebraic k A] (h : A.LinearDisjoint B) :
    IntermediateField.relfinrank (A ⊔ C) (A ⊔ B) =
      IntermediateField.relfinrank C B :=
  congrArg Cardinal.toNat (A.relrank_sup_sup_eq_relrank_of_linearDisjoint B C hCB h)
theorem IntermediateField.relrank_eq_relrank_of_toSubfield_eq {k' : Type*} [Field k']
    [Algebra k' L] {A B : IntermediateField k L} {A' B' : IntermediateField k' L}
    (hA : A.toSubfield = A'.toSubfield) (hB : B.toSubfield = B'.toSubfield) :
    IntermediateField.relrank A B = IntermediateField.relrank A' B' :=
  congrArg₂ Subfield.relrank hA hB
theorem IntermediateField.relfinrank_eq_relfinrank_of_toSubfield_eq {k' : Type*}
    [Field k'] [Algebra k' L] {A B : IntermediateField k L} {A' B' : IntermediateField k' L}
    (hA : A.toSubfield = A'.toSubfield) (hB : B.toSubfield = B'.toSubfield) :
    IntermediateField.relfinrank A B = IntermediateField.relfinrank A' B' :=
  congrArg Cardinal.toNat (IntermediateField.relrank_eq_relrank_of_toSubfield_eq hA hB)
section ExtendScalars
variable {k' : Type*} {F : Type*} {E : Type*} [Field k'] [Field F] [Field E]
variable [Algebra k k'] [Algebra k F] [Algebra k E] [Algebra k' E] [Algebra F E]
variable [IsScalarTower k k' E] [IsScalarTower k F E]
theorem IntermediateField.LinearDisjoint.linearIndependent_algebraMap_comp
    (H : (IsScalarTower.toAlgHom k k' E).fieldRange.LinearDisjoint F) {ι : Type*} {v : ι → F}
    (hv : LinearIndependent k v) : LinearIndependent k' (algebraMap F E ∘ v) :=
  (H.linearIndependent_right' hv).map_of_injective_injective
    (IsScalarTower.toAlgHom k k' E).equivFieldRange (AddMonoidHom.id E) (by simp) (by simp)
    fun _ _ ↦ by
      simp only [AddMonoidHom.id_apply, Algebra.smul_def, IntermediateField.algebraMap_apply,
        AlgHom.equivFieldRange_apply_coe, IsScalarTower.toAlgHom_apply]
theorem IntermediateField.LinearDisjoint.transcendental_algebraMap
    (H : (IsScalarTower.toAlgHom k k' E).fieldRange.LinearDisjoint F)
    {x : F} (hx : Transcendental k x) : Transcendental k' (algebraMap F E x) := by
  have hli : LinearIndependent k' (fun n : ℕ ↦ algebraMap F E x ^ n) := by
    simpa only [Function.comp_def, map_pow] using
      H.linearIndependent_algebraMap_comp hx.linearIndependent_pow
  intro ha
  obtain ⟨d, hd⟩ := ha.exists_card_le_of_linearIndependent_pow
  have hbound := hd (fun i : Fin (d + 1) ↦ (i : ℕ)) (hli.comp _ Fin.val_injective)
  simp only [Fintype.card_fin] at hbound
  omega
theorem IntermediateField.LinearDisjoint.linearIndependent_adjoin_algebraMap_comp
    (H : (IsScalarTower.toAlgHom k k' E).fieldRange.LinearDisjoint F) (C : IntermediateField k F)
    {ι : Type*} {c : ι → F} (hc : LinearIndependent C c) :
    LinearIndependent (IntermediateField.adjoin k' (Set.range (algebraMap C E)))
      (algebraMap F E ∘ c) := by
  let b := Module.Basis.ofVectorSpace k C
  let S := Algebra.adjoin k' (Set.range (algebraMap C E))
  let w : _ → S := fun i ↦ ⟨algebraMap C E (b i), Algebra.subset_adjoin ⟨b i, rfl⟩⟩
  have hprod := H.linearIndependent_algebraMap_comp (linearIndependent_smul b.linearIndependent hc)
  have hw : Submodule.span k' (Set.range w) = ⊤ := by
    let f := IsScalarTower.toAlgHom k C E
    let e := AlgEquiv.ofInjective f f.injective
    have hspan := f.range.adjoin_eq_span_basis k' (b.map e.toLinearEquiv)
    have hrange : (f.range : Set E) = Set.range (algebraMap C E) := by
      rfl
    have hfun : (fun i ↦ ((b.map e.toLinearEquiv) i : E)) =
        algebraMap C E ∘ b := by
      ext i
      exact AlgEquiv.ofInjective_apply f f.injective (b i)
    rw [hrange, hfun] at hspan
    apply Submodule.map_injective_of_injective (f := S.val.toLinearMap) Subtype.val_injective
    rw [Submodule.map_span, Submodule.map_top, ← Set.range_comp]
    have hval : S.val.toLinearMap = S.toSubmodule.subtype :=
      (Subalgebra.toSubmodule_subtype S).symm
    rw [hval, Submodule.range_subtype]
    exact hspan.symm
  have hli : LinearIndependent S (algebraMap F E ∘ c) := by
    apply LinearIndependent.of_smul_of_span_eq_top (b := w) (hb := hw)
    convert (linearIndependent_equiv' (Equiv.prodComm ι _) (g := fun p : ι × _ ↦
      algebraMap F E (b p.2 • c p.1)) rfl).mpr hprod using 1
    ext p
    simp [Algebra.smul_def, IsScalarTower.algebraMap_apply C F E, w]
  exact (LinearIndependent.iff_fractionRing S
    (IntermediateField.adjoin k' (Set.range (algebraMap C E)))).mp hli
theorem IntermediateField.LinearDisjoint.fieldRange_intermediateField
    (H : (IsScalarTower.toAlgHom k k' E).fieldRange.LinearDisjoint F) (M : IntermediateField k k') :
    (IsScalarTower.toAlgHom k M E).fieldRange.LinearDisjoint F :=
  H.of_le_left (by rintro _ ⟨m, rfl⟩; exact ⟨m, rfl⟩)
theorem TauCeti.linearDisjoint_fieldRange_of_forall_finiteDimensional [Algebra.IsAlgebraic k k']
    (h : ∀ M : IntermediateField k k', FiniteDimensional k M →
      (IsScalarTower.toAlgHom k M E).fieldRange.LinearDisjoint F) :
    (IsScalarTower.toAlgHom k k' E).fieldRange.LinearDisjoint F := by
  let f := IsScalarTower.toAlgHom k k' E
  have : Algebra.IsAlgebraic k f.fieldRange := f.equivFieldRange.isAlgebraic
  rw [IntermediateField.linearDisjoint_iff]
  apply Subalgebra.LinearDisjoint.of_linearDisjoint_finite_left
  intro A hA hfinite
  let N : IntermediateField k E := Algebra.IsAlgebraic.toIntermediateField A
  let M : IntermediateField k k' := N.comap f
  let g : M →ₐ[k] A := (f.comp M.val).codRestrict A fun x => x.property
  have : FiniteDimensional k M :=
    FiniteDimensional.of_injective g.toLinearMap g.injective
  have hN : N ≤ f.fieldRange := hA
  have hmap : M.map f = N := IntermediateField.map_comap_eq_self hN
  have hfield : (IsScalarTower.toAlgHom k M E).fieldRange = N := by
    change (f.comp M.val).fieldRange = N
    rw [IntermediateField.fieldRange_comp_val, hmap]
  have hdisj := h M this
  rw [IntermediateField.linearDisjoint_iff, hfield] at hdisj
  exact hdisj
end ExtendScalars
end
end
end
end

-- TauCeti.FieldTheory.Minpoly.IsIntegrallyClosedIn
section
section
open IntermediateField Polynomial
namespace TauCeti
universe u v w
variable {k : Type u} {F : Type v} {E : Type w} [Field k] [Field F] [Algebra k F]
section CommRing
variable [CommRing E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
theorem minpoly.map_algebraMap_of_isIntegrallyClosedIn (hex : IsIntegrallyClosedIn k F) {x : E}
    (hx : IsIntegral k x) : (minpoly k x).map (algebraMap k F) = minpoly F x := by
  have := hex
  refine minpoly.map_algebraMap hx ((Polynomial.lifts_iff_coeff_lifts _).2 fun n ↦
    IsIntegrallyClosedIn.isIntegral_iff.1 ?_)
  exact Polynomial.isIntegral_coeff_of_dvd _ _ (minpoly.monic hx) (minpoly.monic hx.tower_top)
    (minpoly.dvd_map_of_isScalarTower k F x) n
end CommRing
section Field
variable [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
theorem IntermediateField.finrank_adjoin_simple_eq_finrank_adjoin_simple_of_isIntegrallyClosedIn
    (hex : IsIntegrallyClosedIn k F) {x : E} (hx : IsIntegral k x) :
    Module.finrank F F⟮x⟯ = Module.finrank k k⟮x⟯ := by
  rw [adjoin.finrank hx.tower_top, adjoin.finrank hx,
    ← minpoly.map_algebraMap_of_isIntegrallyClosedIn hex hx,
    Polynomial.natDegree_map_eq_of_injective (algebraMap k F).injective]
private theorem linearDisjoint_of_isIntegrallyClosedIn_of_finiteDimensional
    (hex : IsIntegrallyClosedIn k F) (K : IntermediateField k E) [FiniteDimensional k K]
    [Algebra.IsSeparable k K] : K.LinearDisjoint F := by
  let pb : PowerBasis k K := Field.powerBasisOfFiniteOfSeparable k K
  let x : E := pb.gen
  have hx : IsIntegral k x := pb.isIntegral_gen.map K.val
  have hdegree : (minpoly F x).natDegree = pb.dim := by
    rw [← minpoly.map_algebraMap_of_isIntegrallyClosedIn hex hx,
      Polynomial.natDegree_map_eq_of_injective (algebraMap k F).injective,
      ← IntermediateField.minpoly_eq, pb.natDegree_minpoly]
  let b : Module.Basis (Fin (minpoly F x).natDegree) k K :=
    pb.basis.reindex (finCongr hdegree.symm)
  have hb : K.val ∘ b = fun i : Fin (minpoly F x).natDegree ↦ x ^ (i : ℕ) := by
    ext i
    simp only [Function.comp_apply, b, Module.Basis.reindex_apply, PowerBasis.coe_basis,
      finCongr_symm_apply, Fin.val_cast, IntermediateField.coe_val, IntermediateField.coe_pow, x]
  exact .of_basis_left b (hb ▸ linearIndependent_pow x)
variable {k' : Type*} [Field k'] [Algebra k k'] [Algebra k' E]
variable [IsScalarTower k k' E]
theorem linearDisjoint_fieldRange_of_isIntegrallyClosedIn
    (hex : IsIntegrallyClosedIn k F) [Algebra.IsSeparable k k'] :
    (IsScalarTower.toAlgHom k k' E).fieldRange.LinearDisjoint F :=
  linearDisjoint_fieldRange_of_forall_finiteDimensional fun M _ ↦ by
    let e := (IsScalarTower.toAlgHom k M E).equivFieldRange
    have : FiniteDimensional k (IsScalarTower.toAlgHom k M E).fieldRange :=
      e.toLinearEquiv.finiteDimensional
    have : Algebra.IsSeparable k (IsScalarTower.toAlgHom k M E).fieldRange :=
      AlgEquiv.Algebra.isSeparable e
    exact linearDisjoint_of_isIntegrallyClosedIn_of_finiteDimensional hex _
theorem linearIndependent_algebraMap_comp_of_isIntegrallyClosedIn
    (hex : IsIntegrallyClosedIn k F) {ι : Type*} {v : ι → k'}
    (hsep : ∀ i, IsSeparable k (v i)) (hv : LinearIndependent k v) :
    LinearIndependent F (algebraMap k' E ∘ v) := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  let K₀ : IntermediateField k E :=
    adjoin k (Set.range fun i : s ↦ algebraMap k' E (v i))
  have : FiniteDimensional k K₀ := finiteDimensional_adjoin fun _ ⟨i, hi⟩ ↦
    hi ▸ (hsep i).isIntegral.map (IsScalarTower.toAlgHom k k' E)
  have : Algebra.IsSeparable k K₀ := (isSeparable_adjoin_iff_isSeparable k E).2 <| by
    rintro _ ⟨i, rfl⟩
    exact (hsep i).map (IsScalarTower.toAlgHom k k' E) (algebraMap k' E).injective
  let w : s → K₀ := fun i ↦ ⟨algebraMap k' E (v i), subset_adjoin k _ ⟨i, rfl⟩⟩
  have hw : LinearIndependent k w := by
    apply LinearIndependent.of_comp K₀.val.toLinearMap
    simpa only [Function.comp_apply, w, IntermediateField.coe_val, AlgHom.toLinearMap_apply,
      IsScalarTower.toAlgHom_apply] using!
        (hv.comp Subtype.val Subtype.val_injective).map'
          (IsScalarTower.toAlgHom k k' E).toLinearMap
          (LinearMap.ker_eq_bot.2 (algebraMap k' E).injective)
  have h := LinearDisjoint.linearIndependent_left
    (linearDisjoint_of_isIntegrallyClosedIn_of_finiteDimensional hex K₀) hw
  convert h using 1
  ext i
  rfl
theorem linearIndependent_algebraMap_comp_of_isIntegrallyClosedIn_of_isSeparable
    (hex : IsIntegrallyClosedIn k F) [Algebra.IsSeparable k k'] {ι : Type*} {v : ι → F}
    (hv : LinearIndependent k v) : LinearIndependent k' (algebraMap F E ∘ v) :=
  (linearDisjoint_fieldRange_of_isIntegrallyClosedIn hex).linearIndependent_algebraMap_comp hv
theorem IntermediateField.eq_of_le_of_adjoin_le_of_isIntegrallyClosedIn
    (hex : IsIntegrallyClosedIn k F) {K₀ K₁ : IntermediateField k E} [FiniteDimensional k K₁]
    [Algebra.IsSeparable k K₁] (hle : K₀ ≤ K₁)
    (h : adjoin F (K₁ : Set E) ≤ adjoin F (K₀ : Set E)) : K₀ = K₁ := by
  have : FiniteDimensional k K₀ :=
    Module.Finite.of_injective (inclusion hle).toLinearMap (inclusion_injective hle)
  have : Algebra.IsSeparable k K₀ := Algebra.IsSeparable.of_algHom k K₁ (inclusion hle)
  have h₀ := (linearDisjoint_of_isIntegrallyClosedIn_of_finiteDimensional hex
    K₀).adjoin_rank_eq_rank_left_of_isAlgebraic (.inl inferInstance)
  have h₁ := (linearDisjoint_of_isIntegrallyClosedIn_of_finiteDimensional hex
    K₁).adjoin_rank_eq_rank_left_of_isAlgebraic (.inl inferInstance)
  refine eq_of_le_of_finrank_eq hle (congrArg Cardinal.toNat ?_)
  rw [← h₀, ← h₁, le_antisymm (adjoin.mono F _ _ hle) h]
theorem mem_range_algebraMap_of_mem_adjoin_of_isSeparable_of_isIntegrallyClosedIn
    (hex : IsIntegrallyClosedIn k F) [Algebra.IsSeparable k k'] {z : E}
    (hz : z ∈ adjoin F (Set.range (algebraMap k' E))) (hsep : IsSeparable k' z) :
    z ∈ Set.range (algebraMap k' E) := by
  obtain ⟨T, hT, hzT⟩ := exists_finset_of_mem_adjoin hz
  have hTsep : ∀ x ∈ (T : Set E), IsSeparable k x := fun x hx ↦ by
    obtain ⟨c, rfl⟩ := hT hx
    exact (Algebra.IsSeparable.isSeparable k c).map (IsScalarTower.toAlgHom k k' E)
      (algebraMap k' E).injective
  have hsep' : ∀ x ∈ insert z (T : Set E), IsSeparable k x :=
    Set.forall_mem_insert.2 ⟨IsSeparable.of_algebra_isSeparable_of_isSeparable k hsep, hTsep⟩
  have : FiniteDimensional k (adjoin k (insert z (T : Set E))) :=
    finiteDimensional_adjoin fun x hx ↦ (hsep' x hx).isIntegral
  have : Algebra.IsSeparable k (adjoin k (insert z (T : Set E))) :=
    (isSeparable_adjoin_iff_isSeparable k E).2 hsep'
  have hadj : adjoin k (insert z (T : Set E)) ≤
      (adjoin F (adjoin k (T : Set E) : Set E)).restrictScalars k :=
    adjoin_le_iff.2 <| Set.insert_subset_iff.2
      ⟨adjoin.mono F _ _ (subset_adjoin k _) hzT, (subset_adjoin k _).trans (subset_adjoin F _)⟩
  have heq : adjoin k (T : Set E) = adjoin k (insert z (T : Set E)) :=
    IntermediateField.eq_of_le_of_adjoin_le_of_isIntegrallyClosedIn hex
      (adjoin.mono k _ _ (Set.subset_insert z _)) (adjoin_le_iff.2 fun x hx ↦ hadj hx)
  have hle : adjoin k (T : Set E) ≤ (IsScalarTower.toAlgHom k k' E).fieldRange :=
    adjoin_le_iff.2 (by rwa [AlgHom.coe_fieldRange, IsScalarTower.coe_toAlgHom'])
  exact AlgHom.mem_fieldRange.1 (hle (heq ▸ subset_adjoin k _ (Set.mem_insert z _)))
theorem relfinrank_sup_adjoin_simple_eq_relfinrank_adjoin_simple_of_isIntegrallyClosedIn
    (hex : IsIntegrallyClosedIn k F) (A : IntermediateField k E)
    [FiniteDimensional k A] [Algebra.IsSeparable k A]
    (h : A ⊔ (IsScalarTower.toAlgHom k F E).fieldRange = ⊤) (x : F) :
    IntermediateField.relfinrank (A ⊔ k⟮algebraMap F E x⟯) ⊤ =
      IntermediateField.relfinrank (k⟮x⟯ : IntermediateField k F) ⊤ := by
  let f : F →ₐ[k] E := IsScalarTower.toAlgHom k F E
  let B : IntermediateField k E := f.fieldRange
  let C : IntermediateField k E := k⟮algebraMap F E x⟯
  have hx : algebraMap F E x ∈ B := ⟨x, rfl⟩
  have hexB : IsIntegrallyClosedIn k B := (f.equivFieldRange.isIntegrallyClosedIn).mp hex
  have hCB : C ≤ B := IntermediateField.adjoin_simple_le_iff.mpr hx
  have hld : A.LinearDisjoint B :=
    linearDisjoint_of_isIntegrallyClosedIn_of_finiteDimensional hexB A
  have hdegree := A.relfinrank_sup_sup_eq_relfinrank_of_linearDisjoint B C hCB hld
  change A ⊔ B = ⊤ at h
  rw [h] at hdegree
  change IntermediateField.relfinrank (A ⊔ C) ⊤ =
    IntermediateField.relfinrank (k⟮x⟯ : IntermediateField k F) ⊤
  rw [hdegree]
  have hC : (k⟮x⟯ : IntermediateField k F).map f = C := by
    simp only [C, IntermediateField.adjoin_map, Set.image_singleton, f,
      IsScalarTower.toAlgHom_apply]
  have hrank := IntermediateField.relfinrank_map_map (k⟮x⟯ : IntermediateField k F) ⊤ f
  rw [hC, ← AlgHom.fieldRange_eq_map] at hrank
  simpa only [C] using hrank
end Field
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.GeometricDegree
section
section
open IntermediateField TauCeti.IntermediateField
namespace TauCeti
universe u u' v v'
variable {k : Type u} {F : Type v} {k' : Type u'} {F' : Type v'}
variable [Field F] [Field F']
section Compositum
variable [CommSemiring k'] [Algebra k' F'] [Algebra F F'] (F k' F')
def constantCompositum : IntermediateField F F' :=
  IntermediateField.adjoin F (Set.range (algebraMap k' F'))
@[simp]
theorem algebraMap_mem_constantCompositum (c : k') :
    algebraMap k' F' c ∈ constantCompositum F k' F' :=
  IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩
theorem constantCompositum_def :
    constantCompositum F k' F' = IntermediateField.adjoin F (Set.range (algebraMap k' F')) :=
  (rfl)
@[simp]
theorem constantCompositum_le_iff {K : IntermediateField F F'} :
    constantCompositum F k' F' ≤ K ↔ ∀ c : k', algebraMap k' F' c ∈ K := by
  simp [constantCompositum_def, IntermediateField.adjoin_le_iff, Set.range_subset_iff]
theorem constantCompositum_toSubfield_eq_of_range_eq {E : Type*} [Field E] [Algebra E F']
    (h : (algebraMap E F').range = (algebraMap F F').range) :
    (constantCompositum E k' F').toSubfield = (constantCompositum F k' F').toSubfield := by
  simp only [constantCompositum_def, adjoin_toSubfield, ← RingHom.coe_range, h]
theorem constantCompositum_eq_top_iff_of_range_eq {E : Type*} [Field E] [Algebra E F']
    (h : (algebraMap E F').range = (algebraMap F F').range) :
    constantCompositum E k' F' = ⊤ ↔ constantCompositum F k' F' = ⊤ := by
  rw [← toSubfield_inj, ← toSubfield_inj, top_toSubfield, top_toSubfield,
    constantCompositum_toSubfield_eq_of_range_eq F k' F' h]
theorem map_val_constantCompositum (E : IntermediateField F F') [Algebra k' E]
    [IsScalarTower k' E F'] :
    (constantCompositum F k' E).map E.val = constantCompositum F k' F' := by
  rw [constantCompositum_def, IntermediateField.adjoin_map, ← Set.range_comp,
    constantCompositum_def, IsScalarTower.algebraMap_eq k' E F']
  rfl
theorem constantCompositum_eq_top_iff (E : IntermediateField F F') [Algebra k' E]
    [IsScalarTower k' E F'] :
    constantCompositum F k' E = ⊤ ↔ constantCompositum F k' F' = E := by
  rw [← map_val_constantCompositum F k' F' E, ← (IntermediateField.map_injective E.val).eq_iff,
    ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
theorem constantCompositum_eq_top_of_eq_top (E : IntermediateField F F')
    (h : constantCompositum F k' F' = ⊤) : constantCompositum E k' F' = ⊤ := by
  have hle : constantCompositum F k' F' ≤ (constantCompositum E k' F').restrictScalars F :=
    (constantCompositum_le_iff F k' F').2 fun c ↦ algebraMap_mem_constantCompositum E k' F' c
  rw [h] at hle
  exact eq_top_iff.2 fun z _ ↦ hle IntermediateField.mem_top
abbrev constantCompositumAlgebra : Algebra k' (constantCompositum F k' F') :=
  ((algebraMap k' F').codRestrict _ (algebraMap_mem_constantCompositum F k' F')).toAlgebra
theorem isScalarTower_constantCompositum :
    letI := constantCompositumAlgebra F k' F'
    IsScalarTower k' (constantCompositum F k' F') F' :=
  letI := constantCompositumAlgebra F k' F'
  .of_algebraMap_eq fun _ ↦ rfl
noncomputable def geometricDegree : ℕ :=
  Module.finrank (constantCompositum F k' F') F'
theorem geometricDegree_def :
    geometricDegree F k' F' = Module.finrank (constantCompositum F k' F') F' :=
  (rfl)
theorem finrank_constantCompositum_mul_geometricDegree :
    Module.finrank F (constantCompositum F k' F') * geometricDegree F k' F' =
      Module.finrank F F' := by
  rw [geometricDegree_def]
  exact Module.finrank_mul_finrank ..
theorem geometricDegree_pos [FiniteDimensional (constantCompositum F k' F') F'] :
    0 < geometricDegree F k' F' := by
  rw [geometricDegree_def]
  exact Module.finrank_pos
theorem geometricDegree_eq_finrank_of_constantCompositum_eq_bot
    (h : constantCompositum F k' F' = ⊥) :
    geometricDegree F k' F' = Module.finrank F F' := by
  rw [geometricDegree_def, h, IntermediateField.finrank_bot']
@[simp]
theorem geometricDegree_eq_one_iff :
    geometricDegree F k' F' = 1 ↔ constantCompositum F k' F' = ⊤ := by
  rw [geometricDegree_def, IntermediateField.finrank_eq_one_iff_eq_top]
section ConstantsInBase
variable [Algebra k' F] [IsScalarTower k' F F']
@[simp]
theorem constantCompositum_eq_bot : constantCompositum F k' F' = ⊥ :=
  le_antisymm ((constantCompositum_le_iff F k' F').2 fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k' F F']
    exact IntermediateField.algebraMap_mem _ _) bot_le
@[simp]
theorem geometricDegree_eq_finrank : geometricDegree F k' F' = Module.finrank F F' :=
  geometricDegree_eq_finrank_of_constantCompositum_eq_bot F k' F'
    (constantCompositum_eq_bot F k' F')
end ConstantsInBase
end Compositum
section GeneratedCompositum
variable [Field k] [Field k'] [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F']
variable [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] (F k' F')
theorem constantCompositum_eq_adjoin_of_adjoin_eq_top (S : Set k')
    (hS : IntermediateField.adjoin k S = ⊤) :
    constantCompositum F k' F' =
      IntermediateField.adjoin F ((algebraMap k' F') '' S) := by
  have hrange : Set.range (algebraMap k' F') =
      (IntermediateField.adjoin k ((algebraMap k' F') '' S) : IntermediateField k F') := by
    rw [← IsScalarTower.toAlgHom_fieldRange k k' F', AlgHom.fieldRange_eq_map, ← hS,
      IntermediateField.adjoin_map, IsScalarTower.coe_toAlgHom']
  rw [constantCompositum_def, hrange, IntermediateField.adjoin_adjoin_right]
end GeneratedCompositum
section ConstantCompositumAlgebra
variable [CommSemiring k] [CommSemiring k'] [Algebra k k'] [SMul k F] [Algebra k F']
variable [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
variable (k F k' F')
theorem isScalarTower_base_constantCompositum :
    letI := constantCompositumAlgebra F k' F'
    IsScalarTower k k' (constantCompositum F k' F') :=
  letI := constantCompositumAlgebra F k' F'
  .of_algebraMap_eq fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply k k' F' c)
end ConstantCompositumAlgebra
section DegreeForm
variable [Semiring k] [CommSemiring k'] [Module k k'] [Algebra k' F'] [Algebra F F'] (F k' F')
theorem finrank_eq_geometricDegree_mul_finrank_of_finrank_constantCompositum_eq
    (h : Module.finrank F (constantCompositum F k' F') = Module.finrank k k') :
    Module.finrank F F' = geometricDegree F k' F' * Module.finrank k k' := by
  rw [← finrank_constantCompositum_mul_geometricDegree F k' F', h, mul_comm]
theorem finrank_dvd_finrank_of_finrank_constantCompositum_eq
    (h : Module.finrank F (constantCompositum F k' F') = Module.finrank k k') :
    Module.finrank k k' ∣ Module.finrank F F' :=
  ⟨geometricDegree F k' F', by
    rw [finrank_eq_geometricDegree_mul_finrank_of_finrank_constantCompositum_eq F k' F' h,
      mul_comm]⟩
end DegreeForm
section LinearDisjoint
variable [Field k] [Field k'] [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F']
variable [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] (F k' F')
theorem finrank_constantCompositum_eq_finrank_of_linearDisjoint [Algebra.IsAlgebraic k k']
    (H : (IsScalarTower.toAlgHom k k' F').fieldRange.LinearDisjoint F) :
    Module.finrank F (constantCompositum F k' F') = Module.finrank k k' := by
  have e := (IsScalarTower.toAlgHom k k' F').equivFieldRange
  have halg : Algebra.IsAlgebraic k (IsScalarTower.toAlgHom k k' F').fieldRange := e.isAlgebraic
  have hrank := H.adjoin_rank_eq_rank_left_of_isAlgebraic (.inl halg)
  rw [constantCompositum_def, ← IsScalarTower.toAlgHom_fieldRange k k' F',
    e.toLinearEquiv.finrank_eq]
  exact congrArg Cardinal.toNat hrank
theorem finrank_constantCompositum_eq_finrank_of_isSeparable (hex : IsIntegrallyClosedIn k F)
    [Algebra.IsSeparable k k'] :
    Module.finrank F (constantCompositum F k' F') = Module.finrank k k' :=
  finrank_constantCompositum_eq_finrank_of_linearDisjoint F k' F'
    (linearDisjoint_fieldRange_of_isIntegrallyClosedIn hex)
end LinearDisjoint
section ConstantExtension
variable [Field k'] [Algebra k' F'] [Algebra F F'] (F k' F')
variable {Ω : Type*} [Field Ω] [Algebra F Ω] [Algebra F' Ω] [IsScalarTower F F' Ω]
variable [Algebra k' Ω] [IsScalarTower k' F' Ω]
theorem geometricDegree_eq_relfinrank_adjoin (hex' : IsIntegrallyClosedIn k' F')
    (K : IntermediateField k' Ω) [Algebra.IsSeparable k' K] :
    geometricDegree F k' F' = IntermediateField.relfinrank (adjoin F (K : Set Ω))
      ((adjoin F' (K : Set Ω)).restrictScalars F) := by
  let fF : F' →ₐ[F] Ω := IsScalarTower.toAlgHom F F' Ω
  let fk : F' →ₐ[k'] Ω := IsScalarTower.toAlgHom k' F' Ω
  let B : IntermediateField k' Ω := fk.fieldRange
  let C : IntermediateField k' Ω := adjoin k' (Set.range (algebraMap F Ω))
  have hCB : C ≤ B := adjoin_le_iff.2 <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap F F' x, (IsScalarTower.algebraMap_apply F F' Ω x).symm⟩
  have hld : K.LinearDisjoint B := by
    have h := linearDisjoint_fieldRange_of_isIntegrallyClosedIn (k' := K) (E := Ω) hex'
    have hKr : (IsScalarTower.toAlgHom k' K Ω).fieldRange = K := by
      ext x
      simp [AlgHom.mem_fieldRange]
    rw [hKr] at h
    rw [linearDisjoint_iff] at h
    rw [linearDisjoint_iff', AlgHom.fieldRange_toSubalgebra]
    exact h
  have hKS : ∀ S : Set Ω, Subfield.closure (S ∪ K) = K.toSubfield ⊔ Subfield.closure S := by
    intro S
    rw [Set.union_comm, Subfield.closure_union, ← coe_toSubfield, Subfield.closure_eq]
  have hk' : Subfield.closure (Set.range (algebraMap k' Ω)) ≤ K.toSubfield :=
    Subfield.closure_le.2 fun _ ⟨c, hc⟩ ↦ hc ▸ K.algebraMap_mem c
  have hFK : (adjoin F (K : Set Ω)).toSubfield = (K ⊔ C).toSubfield := by
    simp [C, adjoin_toSubfield, sup_toSubfield, hKS, Subfield.closure_union, ← sup_assoc, hk']
  have hF'K : ((adjoin F' (K : Set Ω)).restrictScalars F).toSubfield = (K ⊔ B).toSubfield := by
    simp [B, fk, adjoin_toSubfield, sup_toSubfield, hKS, ← RingHom.coe_fieldRange]
  have hE : ((constantCompositum F k' F').map fF).toSubfield = C.toSubfield := by
    simp [C, fF, constantCompositum_def, adjoin_map, adjoin_toSubfield, Set.union_comm,
      ← Set.range_comp, ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
  have htop : ((⊤ : IntermediateField F F').map fF).toSubfield = B.toSubfield := by
    simp [B, fF, fk, ← AlgHom.fieldRange_eq_map]
  rw [geometricDegree_def, ← relfinrank_top_right, ← relfinrank_map_map _ _ fF,
    relfinrank_eq_relfinrank_of_toSubfield_eq hE htop,
    ← K.relfinrank_sup_sup_eq_relfinrank_of_linearDisjoint B C hCB hld]
  exact relfinrank_eq_relfinrank_of_toSubfield_eq hFK.symm hF'K.symm
variable [Field k] [Algebra k k'] [Algebra k F] [Algebra k F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] in
theorem finrank_eq_relfinrank_adjoin_mul_finrank (hex : IsIntegrallyClosedIn k F)
    [Algebra.IsSeparable k k'] (hex' : IsIntegrallyClosedIn k' F') (K : IntermediateField k' Ω)
    [Algebra.IsSeparable k' K] :
    Module.finrank F F' = IntermediateField.relfinrank (adjoin F (K : Set Ω))
      ((adjoin F' (K : Set Ω)).restrictScalars F) * Module.finrank k k' := by
  rw [← geometricDegree_eq_relfinrank_adjoin F k' F' hex' K]
  exact finrank_eq_geometricDegree_mul_finrank_of_finrank_constantCompositum_eq F k' F'
    (finrank_constantCompositum_eq_finrank_of_isSeparable F k' F' hex)
end ConstantExtension
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Place.Extension.Tower
section
section
namespace TauCeti
namespace Place
universe u₀ u₁ u₂ v₀ v₁ v₂
variable {k₀ : Type u₀} {k₁ : Type u₁} {k₂ : Type u₂}
variable {F₀ : Type v₀} {F₁ : Type v₁} {F₂ : Type v₂}
variable [Field k₀] [Field k₁] [Field k₂] [Field F₀] [Field F₁] [Field F₂]
variable [Algebra k₀ k₁] [Algebra k₁ k₂] [Algebra k₀ k₂]
variable [Algebra F₀ F₁] [Algebra F₁ F₂] [Algebra F₀ F₂] [IsScalarTower F₀ F₁ F₂]
variable [Algebra k₀ F₀] [Algebra k₁ F₁] [Algebra k₂ F₂]
variable [Algebra k₀ F₁] [Algebra k₁ F₂] [Algebra k₀ F₂]
variable [IsScalarTower k₀ k₁ F₁] [IsScalarTower k₁ k₂ F₂]
variable [IsScalarTower k₀ F₀ F₁] [IsScalarTower k₁ F₁ F₂]
variable [IsScalarTower k₀ k₂ F₂] [IsScalarTower k₀ F₀ F₂]
variable [Algebra.IsIntegral F₀ F₁] [Algebra.IsIntegral F₁ F₂]
@[simp]
theorem restrict_restrict (P : Place k₂ F₂) :
    (P.restrict k₁ F₁).restrict k₀ F₀ =
      @restrict k₀ k₂ F₀ F₂ _ _ _ _ _ _ _ _ _ _ _ P
        (Algebra.IsIntegral.trans F₁) := by
  let _ : Algebra.IsIntegral F₀ F₂ := Algebra.IsIntegral.trans F₁
  rw [restrict_eq_iff_integers_le]
  intro x hx
  rw [mem_integers_restrict_iff]
  rw [← IsScalarTower.algebraMap_apply F₀ F₁ F₂]
  exact (mem_integers_restrict_iff k₀ F₀ P x).mp hx
omit [Algebra.IsIntegral F₀ F₁] in
theorem ramificationIdx_restrict_mul (P : Place k₂ F₂) :
    P.ramificationIdx F₀ =
      P.ramificationIdx F₁ * (P.restrict k₁ F₁).ramificationIdx F₀ := by
  rw [ramificationIdx_def, ramificationIdx_def, ramificationIdx_def]
  apply Valuation.ordIndex_eq_mul_of_forall_ord_eq _ _
    (e := Valuation.ordIndex (P.valuation.comap (algebraMap F₁ F₂)))
  intro x
  rw [Valuation.ord_comap, Valuation.ord_comap,
    IsScalarTower.algebraMap_apply F₀ F₁ F₂, ord_valuation, ord_valuation,
    ord_algebraMap_restrict k₁ F₁ P,
    ramificationIdx_def]
end Place
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Divisor.Conorm
section
section
namespace TauCeti
open AlgebraicGeometry
namespace Divisor
section Extension
universe u u' v v'
variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F'] [Algebra.IsIntegral F F']
variable (k' F')
section FiniteFibres
variable [hfinite : ∀ P : Place k F, Finite {P' : Place k' F' // P'.restrict k F = P}]
private theorem finite_support_conormCoeff (D : Divisor k F) :
    (Function.support fun P' : Place k' F' ↦
      (Place.ramificationIdx F P' : ℤ) * D.coeff (P'.restrict k F)).Finite := by
  refine Set.Finite.subset (D.support.finite_toSet.biUnion
    fun P _ ↦ @Set.toFinite _ {P' : Place k' F' | P'.restrict k F = P} (hfinite P)) fun P' hP' ↦ ?_
  simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hP'
  exact Set.mem_biUnion (Finset.mem_coe.mpr (WeilDivisor.mem_support_iff.mpr hP'.2)) rfl
noncomputable def conorm : Divisor k F →+ Divisor k' F' where
  toFun D := Finsupp.ofSupportFinite
    (fun P' : Place k' F' ↦ (Place.ramificationIdx F P' : ℤ) * D.coeff (P'.restrict k F))
    (finite_support_conormCoeff k' F' D)
  map_zero' := by
    refine Finsupp.ext fun P' ↦ ?_
    rw [Finsupp.ofSupportFinite_coe]
    simp
  map_add' D E := by
    refine Finsupp.ext fun P' ↦ ?_
    rw [Finsupp.add_apply, Finsupp.ofSupportFinite_coe, Finsupp.ofSupportFinite_coe,
      Finsupp.ofSupportFinite_coe]
    simp [mul_add]
@[simp]
theorem coeff_conorm (D : Divisor k F) (P' : Place k' F') :
    (conorm k' F' D).coeff P' = Place.ramificationIdx F P' * D.coeff (P'.restrict k F) := (rfl)
theorem mem_support_conorm_iff {D : Divisor k F} {P' : Place k' F'} :
    P' ∈ (conorm k' F' D).support ↔ P'.restrict k F ∈ D.support := by
  have he : Place.ramificationIdx F P' ≠ 0 := (Place.ramificationIdx_pos F P').ne'
  rw [WeilDivisor.mem_support_iff, WeilDivisor.mem_support_iff, coeff_conorm, ne_eq,
    mul_eq_zero, not_or]
  simp [he]
theorem conorm_ofPoint (P : Place k F) :
    conorm k' F' (WeilDivisor.ofPoint P) =
      WeilDivisor.ofFinsetWithMultiplicity
        (@Set.toFinite _ {P' : Place k' F' | P'.restrict k F = P} (hfinite P)).toFinset
        (Place.ramificationIdx F) := by
  classical
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [coeff_conorm, WeilDivisor.coeff_ofFinsetWithMultiplicity]
  rcases eq_or_ne (Q.restrict k F) P with h | h
  · simp [h]
  · simp [h, WeilDivisor.coeff_ofPoint_of_ne h]
@[simp]
theorem conorm_self {k F : Type*} [Field k] [Field F] [Algebra k F] (D : Divisor k F) :
    conorm k F D = D := by
  refine WeilDivisor.ext fun P ↦ ?_
  rw [coeff_conorm, Place.ramificationIdx_self, Place.restrict_self, Nat.cast_one, one_mul]
theorem conorm_mono : Monotone (conorm k' F' : Divisor k F → Divisor k' F') := by
  intro D E h
  refine WeilDivisor.le_iff.mpr fun P' ↦ ?_
  rw [coeff_conorm, coeff_conorm]
  exact mul_le_mul_of_nonneg_left (WeilDivisor.coeff_le_coeff h _) (by positivity)
theorem isEffective_conorm {D : Divisor k F} (hD : D.IsEffective) :
    (conorm k' F' D).IsEffective :=
  WeilDivisor.isEffective_iff_zero_le.mpr <| by
    simpa using conorm_mono k' F' (WeilDivisor.isEffective_iff_zero_le.mp hD)
theorem exists_le_conorm (D' : Divisor k' F') : ∃ D : Divisor k F, D' ≤ conorm k' F' D := by
  classical
  induction D' using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add D₁ D₂ h₁ h₂ =>
    obtain ⟨A₁, hA₁⟩ := h₁
    obtain ⟨A₂, hA₂⟩ := h₂
    exact ⟨A₁ + A₂, by rw [map_add]; exact add_le_add hA₁ hA₂⟩
  | single P' n =>
    refine ⟨(n ⊔ 0) • WeilDivisor.ofPoint (P'.restrict k F), WeilDivisor.le_iff.mpr fun Q' ↦ ?_⟩
    have he : (1 : ℤ) ≤ Place.ramificationIdx F Q' := by
      exact_mod_cast Place.ramificationIdx_pos F Q'
    rw [coeff_conorm, WeilDivisor.single_eq_zsmul_ofPoint, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_zsmul]
    rcases eq_or_ne Q' P' with rfl | hne
    · rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_self, mul_one, mul_one]
      calc n ≤ n ⊔ 0 := le_sup_left
        _ ≤ Place.ramificationIdx F Q' * (n ⊔ 0) := le_mul_of_one_le_left le_sup_right he
    · rw [WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero]
      rcases eq_or_ne (Q'.restrict k F) (P'.restrict k F) with hQ | hQ
      · rw [hQ, WeilDivisor.coeff_ofPoint_self, mul_one]
        exact mul_nonneg (by positivity) le_sup_right
      · rw [WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero, mul_zero]
theorem conorm_injective [Algebra.IsIntegral k k'] (hF' : IsFunctionField k' F') :
    Function.Injective (conorm k' F' : Divisor k F → Divisor k' F') := by
  intro D E h
  refine WeilDivisor.ext fun P ↦ ?_
  obtain ⟨P', rfl⟩ := Place.restrict_surjective (k := k) (F := F) hF' P
  have hP' := congrArg (fun C ↦ C.coeff P') h
  simp only [coeff_conorm] at hP'
  have he : (Place.ramificationIdx F P' : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Place.ramificationIdx_pos F P').ne'
  exact mul_left_cancel₀ he hP'
end FiniteFibres
section Degree
variable [FiniteDimensional F F']
private theorem finrank_mul_degree_conorm_ofPoint (P : Place k F)
    (hfund : ∑ P' ∈
      (Place.finite_setOf_restrict_eq (k' := k') (F' := F') k F P).toFinset,
        Place.ramificationIdx F P' * Place.relativeDegree k F P' = Module.finrank F F') :
    (Module.finrank k k' : ℤ) * degree (conorm k' F' (WeilDivisor.ofPoint P)) =
      (Module.finrank F F' : ℤ) * P.degree := by
  classical
  set s := (Place.finite_setOf_restrict_eq (k' := k') (F' := F') k F P).toFinset with hsdef
  have hs : ∀ P' : Place k' F', P' ∈ s ↔ P'.restrict k F = P := fun _ ↦ Set.Finite.mem_toFinset _
  have hdeg : degree (conorm k' F' (WeilDivisor.ofPoint P)) =
      ∑ P' ∈ s, (Place.ramificationIdx F P' : ℤ) * P'.degree := by
    rw [conorm_ofPoint, ← hsdef, WeilDivisor.ofFinsetWithMultiplicity_eq_sum, map_sum]
    exact Finset.sum_congr rfl fun P' _ ↦ by rw [degree_zsmul, degree_ofPoint]
  have hterm : ∀ P' ∈ s,
      (Module.finrank k k' : ℤ) * ((Place.ramificationIdx F P' : ℤ) * P'.degree) =
        ((Place.ramificationIdx F P' * Place.relativeDegree k F P' : ℕ) : ℤ) * P.degree := by
    intro P' hP'
    have hrel := Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict k F P'
    rw [(hs P').mp hP'] at hrel
    have hrel' : (Module.finrank k k' : ℤ) * (P'.degree : ℤ) =
        (Place.relativeDegree k F P' : ℤ) * (P.degree : ℤ) := by exact_mod_cast hrel
    push_cast
    linear_combination (Place.ramificationIdx F P' : ℤ) * hrel'
  rw [hdeg, Finset.mul_sum, Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum, hfund]
private theorem finrank_mul_degree_conorm_of_fundamental_identity
    (hfund : ∀ P : Place k F, ∑ P' ∈
      (Place.finite_setOf_restrict_eq (k' := k') (F' := F') k F P).toFinset,
        Place.ramificationIdx F P' * Place.relativeDegree k F P' = Module.finrank F F')
    (D : Divisor k F) :
    (Module.finrank k k' : ℤ) * degree (conorm k' F' D) = (Module.finrank F F' : ℤ) * degree D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E hD hE => simp only [map_add, mul_add, hD, hE]
  | single P n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, degree_zsmul, degree_zsmul,
      degree_ofPoint]
    linear_combination (n : ℤ) * finrank_mul_degree_conorm_ofPoint k' F' P (hfund P)
variable [Algebra.IsIntegral k k']
theorem finrank_mul_degree_conorm_of_isSeparable [Algebra.IsSeparable F F'] (D : Divisor k F) :
    (Module.finrank k k' : ℤ) * degree (conorm k' F' D) = (Module.finrank F F' : ℤ) * degree D := by
  apply finrank_mul_degree_conorm_of_fundamental_identity k' F'
  exact fun P ↦ Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable k F P
    fun _ ↦ Set.Finite.mem_toFinset _
theorem finrank_mul_degree_conorm (hF : IsFunctionField k F) (D : Divisor k F) :
    (Module.finrank k k' : ℤ) * degree (conorm k' F' D) = (Module.finrank F F' : ℤ) * degree D := by
  apply finrank_mul_degree_conorm_of_fundamental_identity k' F'
  exact fun P ↦ Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField
    k F hF P fun _ ↦ Set.Finite.mem_toFinset _
omit [Algebra.IsIntegral k k'] in
private theorem degree_conorm_of_cross_mul
    (h : Module.finrank F (constantCompositum F k' F') = Module.finrank k k')
    (D : Divisor k F)
    (hmul : (Module.finrank k k' : ℤ) * degree (conorm k' F' D) =
      (Module.finrank F F' : ℤ) * degree D) :
    degree (conorm k' F' D) = geometricDegree F k' F' * degree D := by
  have hne : (Module.finrank k k' : ℤ) ≠ 0 := by
    have : 0 < Module.finrank k k' := h ▸ Module.finrank_pos
    exact_mod_cast this.ne'
  refine mul_left_cancel₀ hne ?_
  rw [hmul, finrank_eq_geometricDegree_mul_finrank_of_finrank_constantCompositum_eq F k' F' h]
  push_cast
  ring
theorem degree_conorm (hF : IsFunctionField k F)
    (h : Module.finrank F (constantCompositum F k' F') = Module.finrank k k') (D : Divisor k F) :
    degree (conorm k' F' D) = geometricDegree F k' F' * degree D :=
  degree_conorm_of_cross_mul k' F' h D (finrank_mul_degree_conorm k' F' hF D)
theorem degree_conorm_of_isSeparable [Algebra.IsSeparable F F']
    (h : Module.finrank F (constantCompositum F k' F') = Module.finrank k k') (D : Divisor k F) :
    degree (conorm k' F' D) = geometricDegree F k' F' * degree D :=
  degree_conorm_of_cross_mul k' F' h D (finrank_mul_degree_conorm_of_isSeparable k' F' D)
omit [Algebra.IsIntegral k k'] in
private theorem degree_conorm_of_finrank_eq_one_of_cross_mul
    (h : Module.finrank k k' = 1) (D : Divisor k F)
    (hmul : (Module.finrank k k' : ℤ) * degree (conorm k' F' D) =
      (Module.finrank F F' : ℤ) * degree D) :
    degree (conorm k' F' D) = Module.finrank F F' * degree D := by
  rw [h] at hmul
  simpa using hmul
@[simp]
theorem degree_conorm_of_finrank_eq_one (hF : IsFunctionField k F)
    (h : Module.finrank k k' = 1) (D : Divisor k F) :
    degree (conorm k' F' D) = Module.finrank F F' * degree D :=
  degree_conorm_of_finrank_eq_one_of_cross_mul k' F' h D
    (finrank_mul_degree_conorm k' F' hF D)
@[simp]
theorem degree_conorm_of_isSeparable_of_finrank_eq_one [Algebra.IsSeparable F F']
    (h : Module.finrank k k' = 1) (D : Divisor k F) :
    degree (conorm k' F' D) = Module.finrank F F' * degree D :=
  degree_conorm_of_finrank_eq_one_of_cross_mul k' F' h D
    (finrank_mul_degree_conorm_of_isSeparable k' F' D)
end Degree
section FiniteFibres
variable [hfinite : ∀ P : Place k F, Finite {P' : Place k' F' // P'.restrict k F = P}]
theorem conorm_principal (hF : IsFunctionField k F) (hF' : IsFunctionField k' F') (z : Fˣ) :
    conorm k' F' (principal hF z) =
      principal hF' (Units.map (algebraMap F F' : F →* F') z) := by
  refine WeilDivisor.ext fun P' ↦ ?_
  have hz : ((Units.map (algebraMap F F' : F →* F') z : F'ˣ) : F') = algebraMap F F' (z : F) := by
    simp
  rw [coeff_conorm, coeff_principal, coeff_principal, hz,
    Place.ord_algebraMap_restrict k F P' (z : F)]
@[simp]
theorem conorm_zeros (hF : IsFunctionField k F) (hF' : IsFunctionField k' F') (z : Fˣ) :
    conorm k' F' (zeros hF z) = zeros hF' (Units.map (algebraMap F F' : F →* F') z) := by
  refine WeilDivisor.ext fun P' ↦ ?_
  rw [coeff_conorm, coeff_zeros, coeff_zeros, Units.coe_map, MonoidHom.coe_ofClass,
    Place.ord_algebraMap_restrict k F P' (z : F), mul_max_of_nonneg _ _ (Int.natCast_nonneg _),
    mul_zero]
@[simp]
theorem conorm_poles (hF : IsFunctionField k F) (hF' : IsFunctionField k' F') (z : Fˣ) :
    conorm k' F' (poles hF z) = poles hF' (Units.map (algebraMap F F' : F →* F') z) := by
  rw [poles_eq_zeros_inv, poles_eq_zeros_inv, conorm_zeros k' F' hF hF', map_inv]
theorem conorm_mem_principalSubgroup (hF : IsFunctionField k F) (hF' : IsFunctionField k' F')
    {D : Divisor k F} (hD : D ∈ (Place.orderSystem hF).principalSubgroup) :
    conorm k' F' D ∈ (Place.orderSystem hF').principalSubgroup := by
  obtain ⟨z, rfl⟩ := (mem_principalSubgroup_iff hF).mp hD
  exact (mem_principalSubgroup_iff hF').mpr
    ⟨Units.map (algebraMap F F' : F →* F') z, (conorm_principal k' F' hF hF' z).symm⟩
theorem linearlyEquivalent_conorm (hF : IsFunctionField k F) (hF' : IsFunctionField k' F')
    {A B : Divisor k F} (h : (Place.orderSystem hF).LinearlyEquivalent A B) :
    (Place.orderSystem hF').LinearlyEquivalent (conorm k' F' A) (conorm k' F' B) := by
  rw [WeilDivisor.OrderSystem.linearlyEquivalent_iff] at h ⊢
  rw [← map_sub]
  exact conorm_mem_principalSubgroup k' F' hF hF' h
noncomputable def conormClassGroup (hF : IsFunctionField k F) (hF' : IsFunctionField k' F') :
    (Place.orderSystem hF).ClassGroup →+ (Place.orderSystem hF').ClassGroup :=
  WeilDivisor.OrderSystem.ClassGroup.lift (Place.orderSystem hF)
    ((Place.orderSystem hF').divisorClass.comp (conorm k' F')) fun z ↦ by
      rw [AddMonoidHom.coe_comp, Function.comp_apply,
        WeilDivisor.OrderSystem.divisorClass_eq_zero_iff]
      exact conorm_mem_principalSubgroup k' F' hF hF'
        ((Place.orderSystem hF).principalDivisor_mem_principalSubgroup z)
@[simp]
theorem conormClassGroup_divisorClass (hF : IsFunctionField k F) (hF' : IsFunctionField k' F')
    (D : Divisor k F) :
    conormClassGroup k' F' hF hF' ((Place.orderSystem hF).divisorClass D) =
      (Place.orderSystem hF').divisorClass (conorm k' F' D) :=
  WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass _ _ _ D
end FiniteFibres
end Extension
section Tower
universe u₀ u₁ u₂ v₀ v₁ v₂
variable {k₀ : Type u₀} {k₁ : Type u₁} {k₂ : Type u₂}
variable {F₀ : Type v₀} {F₁ : Type v₁} {F₂ : Type v₂}
variable [Field k₀] [Field k₁] [Field k₂] [Field F₀] [Field F₁] [Field F₂]
variable [Algebra k₀ k₁] [Algebra k₁ k₂] [Algebra k₀ k₂]
variable [Algebra F₀ F₁] [Algebra F₁ F₂] [Algebra F₀ F₂] [IsScalarTower F₀ F₁ F₂]
variable [Algebra k₀ F₀] [Algebra k₁ F₁] [Algebra k₂ F₂]
variable [Algebra k₀ F₁] [Algebra k₁ F₂] [Algebra k₀ F₂]
variable [IsScalarTower k₀ k₁ F₁] [IsScalarTower k₁ k₂ F₂]
variable [IsScalarTower k₀ F₀ F₁] [IsScalarTower k₁ F₁ F₂]
variable [IsScalarTower k₀ k₂ F₂] [IsScalarTower k₀ F₀ F₂]
variable [Algebra.IsIntegral F₀ F₁] [Algebra.IsIntegral F₁ F₂]
variable [hfinite₀ : ∀ P : Place k₀ F₀, Finite {P' : Place k₁ F₁ // P'.restrict k₀ F₀ = P}]
variable [hfinite₁ : ∀ P : Place k₁ F₁, Finite {P' : Place k₂ F₂ // P'.restrict k₁ F₁ = P}]
variable (k₁ F₁ k₂ F₂)
@[simp]
theorem conorm_conorm (D : Divisor k₀ F₀) :
    haveI : Algebra.IsIntegral F₀ F₂ := Algebra.IsIntegral.trans F₁
    haveI (P : Place k₀ F₀) : Finite {P' : Place k₂ F₂ // P'.restrict k₀ F₀ = P} := by
      have hfinite := (@Set.toFinite _ {Q : Place k₁ F₁ | Q.restrict k₀ F₀ = P}
        (hfinite₀ P)).preimage' (f := fun Q : Place k₂ F₂ ↦ Q.restrict k₁ F₁)
          (fun Q _ ↦ @Set.toFinite _ {Q' : Place k₂ F₂ | Q'.restrict k₁ F₁ = Q} (hfinite₁ Q))
      simp only [Set.preimage_ofPred_eq, Place.restrict_restrict] at hfinite
      exact hfinite.to_subtype
    conorm k₂ F₂ (conorm k₁ F₁ D) = conorm k₂ F₂ D := by
  have : Algebra.IsIntegral F₀ F₂ := Algebra.IsIntegral.trans F₁
  refine WeilDivisor.ext fun P ↦ ?_
  have hres : (P.restrict k₁ F₁).restrict k₀ F₀ = P.restrict k₀ F₀ := Place.restrict_restrict P
  rw [coeff_conorm, coeff_conorm, coeff_conorm, hres,
    Place.ramificationIdx_restrict_mul (k₁ := k₁) (F₀ := F₀) (F₁ := F₁) P]
  push_cast
  ring
end Tower
end Divisor
end TauCeti
end
end
