import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Order.Interval.Finset.Nat
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T22

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber
section
section
namespace TauCeti
open AlgebraicGeometry
universe u v
variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
namespace Divisor
theorem finite_setOf_isEffective_degree_le (hF : IsFunctionField k F) [Finite k] (n : ℕ) :
    {D : Divisor k F | WeilDivisor.IsEffective D ∧ degree D ≤ (n : ℤ)}.Finite := by
  set E : Set (Divisor k F) := {D | WeilDivisor.IsEffective D ∧ degree D ≤ (n : ℤ)}
  set S : Set (Place k F) := {P | P.degree ≤ n}
  have : Finite S := (Place.finite_setOf_degree_le hF n).to_subtype
  have : Finite (Set.Icc (0 : ℤ) n) := (Set.finite_Icc _ _).to_subtype
  have hle : ∀ D ∈ E, (0 : Divisor k F) ≤ D := fun _ hD ↦
    WeilDivisor.isEffective_iff_zero_le.mp hD.1
  have hmem : ∀ D ∈ E, ∀ P : Place k F, (D : Divisor k F).coeff P ∈ Set.Icc (0 : ℤ) n :=
    fun D hD P ↦ ⟨WeilDivisor.coeff_le_coeff (hle D hD) P,
      (coeff_le_degree hF (hle D hD) P).trans hD.2⟩
  have hzero : ∀ D ∈ E, ∀ P : Place k F, P ∉ S → (D : Divisor k F).coeff P = 0 := by
    intro D hD P hP
    by_contra hne
    exact hP (mod_cast (degree_le_degree_of_coeff_ne_zero (hle D hD) hne).trans hD.2)
  have : Finite E := by
    refine Finite.of_injective
      (fun D : E ↦ fun P : S ↦ (⟨(D : Divisor k F).coeff P, hmem D D.2 P⟩ : Set.Icc (0 : ℤ) n)) ?_
    intro D₁ D₂ h
    refine Subtype.ext (WeilDivisor.ext fun P ↦ ?_)
    by_cases hP : P ∈ S
    · exact congrArg Subtype.val (congrFun h ⟨P, hP⟩)
    · rw [hzero _ D₁.2 P hP, hzero _ D₂.2 P hP]
  exact Set.toFinite E
theorem exists_isEffective_linearlyEquivalent_add_nsmul (hF : IsFunctionField k F)
    {B D : Divisor k F} {n : ℕ} (hn : (genus k F : ℤ) ≤ n * degree B) (hD : degree D = 0) :
    ∃ A : Divisor k F, WeilDivisor.IsEffective A ∧ degree A = n * degree B ∧
      (Place.orderSystem hF).LinearlyEquivalent A (D + n • B) := by
  have hnB : degree (n • B) = n * degree B := by rw [map_nsmul, nsmul_eq_mul]
  have hdeg : degree (D + n • B) = n * degree B := by rw [degree_add, hD, zero_add, hnB]
  have hdim : 1 ≤ (Divisor.dim (D + n • B) : ℤ) := by
    have hR := Divisor.degree_add_one_sub_genus_le_dim hF (D + n • B)
    rw [hdeg] at hR
    omega
  obtain ⟨z, hz, hz0⟩ : ∃ z : F, z ∈ riemannRochSpace (D + n • B) ∧ z ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot
      ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF _).mp (mod_cast hdim))
  refine ⟨principal hF (Units.mk0 z hz0) + (D + n • B), ?_, ?_, ?_⟩
  · refine (WeilDivisor.isEffective_iff _).mpr fun P ↦ ?_
    have hord := (mem_riemannRochSpace_iff_neg_le_ord hz0).mp hz P
    rw [WeilDivisor.coeff_add, coeff_principal, Units.val_mk0]
    omega
  · rw [degree_add, degree_principal hF, zero_add, hdeg]
  · refine ((Place.orderSystem hF).linearlyEquivalent_iff).mpr ?_
    rw [add_sub_cancel_right]
    exact (mem_principalSubgroup_iff hF).mpr ⟨Units.mk0 z hz0, rfl⟩
theorem finite_ker_degreeClass (hF : IsFunctionField k F) [Finite k] :
    Finite (Divisor.degreeClass hF).ker := by
  obtain ⟨P⟩ := Place.nonempty hF
  set B : Divisor k F := WeilDivisor.ofPoint P with hBdef
  have hBpos : 1 ≤ degree B := by
    rw [hBdef, degree_ofPoint]
    exact_mod_cast P.one_le_degree_of_isFunctionField hF
  set n : ℕ := genus k F
  have hgen : (genus k F : ℤ) ≤ n * degree B := by nlinarith [Int.natCast_nonneg (genus k F)]
  set m : ℕ := (n * degree B).toNat
  have hmcast : (m : ℤ) = n * degree B := Int.toNat_of_nonneg (by positivity)
  set T : Set (Divisor k F) := {D | WeilDivisor.IsEffective D ∧ degree D = (m : ℤ)}
  have : Finite T :=
    ((finite_setOf_isEffective_degree_le hF m).subset (t := T) fun _ hD ↦
      ⟨hD.1, hD.2.le⟩).to_subtype
  have hnB : degree (n • B) = n * degree B := by rw [map_nsmul, nsmul_eq_mul]
  have hker : ∀ A : T, (Place.orderSystem hF).divisorClass ((A : Divisor k F) - n • B) ∈
      (Divisor.degreeClass hF).ker := by
    intro A
    rw [AddMonoidHom.mem_ker, degreeClass_divisorClass, degree_sub, hnB, A.2.2, hmcast, sub_self]
  refine Finite.of_surjective (fun A : T ↦ (⟨_, hker A⟩ : (Divisor.degreeClass hF).ker)) ?_
  rintro ⟨c, hc⟩
  obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
  rw [AddMonoidHom.mem_ker, degreeClass_divisorClass] at hc
  obtain ⟨A, hA0, hAdeg, hAeq⟩ := exists_isEffective_linearlyEquivalent_add_nsmul hF hgen hc
  refine ⟨⟨A, hA0, by rw [hAdeg, hmcast]⟩, Subtype.ext ?_⟩
  have hclass : (Place.orderSystem hF).divisorClass A =
      (Place.orderSystem hF).divisorClass (D + n • B) :=
    ((Place.orderSystem hF).divisorClass_eq_iff).mpr hAeq
  dsimp only
  rw [map_sub, hclass, map_add, add_sub_cancel_right]
theorem finite_preimage_degreeClass_singleton (hF : IsFunctionField k F)
    (hker : Finite (degreeClass hF).ker) (n : ℤ) :
    (⇑(degreeClass hF) ⁻¹' {n}).Finite := by
  rcases Set.eq_empty_or_nonempty (⇑(degreeClass hF) ⁻¹' {n}) with hempty | ⟨c₀, hc₀⟩
  · rw [hempty]
    exact Set.finite_empty
  · rw [Set.mem_preimage, Set.mem_singleton_iff] at hc₀
    subst hc₀
    have : Finite (⇑(degreeClass hF) ⁻¹' {degreeClass hF c₀} : Set _) :=
      Finite.of_equiv _ ((degreeClass hF).fiberEquivKer c₀).symm
    exact Set.toFinite _
theorem finite_preimage_degreeClass (hF : IsFunctionField k F)
    (hker : Finite (degreeClass hF).ker) {s : Set ℤ} (hs : s.Finite) :
    (⇑(degreeClass hF) ⁻¹' s).Finite :=
  hs.preimage' fun n _ ↦ finite_preimage_degreeClass_singleton hF hker n
noncomputable def classNumber (hF : IsFunctionField k F) : ℕ :=
  Nat.card (Divisor.degreeClass hF).ker
theorem classNumber_def (hF : IsFunctionField k F) :
    classNumber hF = Nat.card (Divisor.degreeClass hF).ker := (rfl)
theorem classNumber_pos (hF : IsFunctionField k F) [Finite k] : 0 < classNumber hF :=
  have := finite_ker_degreeClass hF
  Nat.card_pos
end Divisor
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.RiemannRoch.AffineClassNumber
section
section
open IsDedekindDomain
namespace TauCeti
open AlgebraicGeometry AlgebraicGeometry.WeilDivisor
universe u v w
variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
  {R : Type w} [CommRing R] [IsDedekindDomain R] [Algebra k R] [Algebra R F]
  [IsScalarTower k R F] [IsFractionRing R F]
namespace Divisor
variable (R) in
theorem finite_classGroup (hF : IsFunctionField k F) (hker : Finite (degreeClass hF).ker) :
    Finite (ClassGroup R) := by
  obtain ⟨P, hP⟩ := Place.exists_algebraMap_notMem_integers k F R hF
  have hfin : Finite (Additive (ClassGroup R)) := by
    refine Set.finite_univ_iff.mp (Set.Finite.subset
      (Set.Finite.image (classGroupHom R hF)
        (finite_preimage_degreeClass hF hker (Set.finite_Ico (0 : ℤ) (P.degree : ℤ))))
      fun x _ ↦ ?_)
    obtain ⟨c, hc, hcx⟩ := exists_degreeClass_mem_Ico_and_classGroupHom_eq R hF hP x
    exact ⟨c, hc, hcx⟩
  exact Finite.of_equiv _ (Additive.ofMul (α := ClassGroup R)).symm
variable (R) in
theorem finite_classGroup_of_finite (hF : IsFunctionField k F) [Finite k] :
    Finite (ClassGroup R) :=
  finite_classGroup R hF (finite_ker_degreeClass hF)
variable (R) in
theorem card_classGroup_dvd_classNumber (hF : IsFunctionField k F) {P : Place k F}
    (hP : ∃ r : R, algebraMap R F r ∉ P.integers) (hdeg : P.degree = 1) :
    Nat.card (ClassGroup R) ∣ classNumber hF := by
  rw [Nat.card_congr (Additive.ofMul (α := ClassGroup R)), classNumber_def]
  exact AddSubgroup.card_dvd_of_surjective
    (classGroupHom_comp_subtype_surjective R hF hP hdeg)
end Divisor
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.RiemannRoch.DegreeZero
section
section
namespace TauCeti
open AlgebraicGeometry
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
theorem riemannRochSpace_ne_bot_iff_divisorClass_eq_zero_of_degree_eq_zero
    (hF : IsFunctionField k F) {D : Divisor k F} (hD : Divisor.degree D = 0) :
    riemannRochSpace D ≠ ⊥ ↔ (Place.orderSystem hF).divisorClass D = 0 := by
  rw [riemannRochSpace_ne_bot_iff hF]
  let S := Place.orderSystem hF
  have hcriterion :=
    S.nonempty_completeLinearSystem_iff_divisorClass_eq_zero_of_weightedDegree_zero
      (fun P ↦ by exact_mod_cast P.one_le_degree_of_isFunctionField hF)
      (Place.isWeightedDegreeZero_orderSystem hF)
      (by
        rw [WeilDivisor.weightedDegree_apply]
        rw [Divisor.degree_apply] at hD
        exact hD)
  simpa only [Set.nonempty_def, WeilDivisor.OrderSystem.mem_completeLinearSystem,
    WeilDivisor.isEffective_iff_zero_le] using hcriterion
theorem riemannRochSpace_ne_bot_iff_exists_principal_eq_of_degree_eq_zero
    (hF : IsFunctionField k F) {D : Divisor k F} (hD : Divisor.degree D = 0) :
    riemannRochSpace D ≠ ⊥ ↔ ∃ z : Fˣ, Divisor.principal hF z = D := by
  rw [riemannRochSpace_ne_bot_iff_divisorClass_eq_zero_of_degree_eq_zero hF hD,
    Divisor.divisorClass_eq_zero_iff hF]
theorem Divisor.dim_eq_finrank_algebraicClosure_iff_exists_principal_eq_of_degree_eq_zero
    (hF : IsFunctionField k F) {D : Divisor k F} (hD : Divisor.degree D = 0) :
    Divisor.dim D = Module.finrank k (algebraicClosure k F) ↔
      ∃ z : Fˣ, Divisor.principal hF z = D := by
  constructor
  · intro hdim
    apply (riemannRochSpace_ne_bot_iff_exists_principal_eq_of_degree_eq_zero hF hD).mp
    rw [← Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF]
    have hconstants : 0 < Module.finrank k (algebraicClosure k F) := by
      let _ := hF.finiteDimensional_algebraicClosure
      exact Module.finrank_pos
    omega
  · rintro ⟨z, rfl⟩
    exact Divisor.dim_principal hF z
theorem Divisor.one_le_dim_iff_exists_principal_eq_of_degree_eq_zero
    (hF : IsFunctionField k F) {D : Divisor k F} (hD : Divisor.degree D = 0) :
    1 ≤ Divisor.dim D ↔ ∃ z : Fˣ, Divisor.principal hF z = D := by
  rw [Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF,
    riemannRochSpace_ne_bot_iff_exists_principal_eq_of_degree_eq_zero hF hD]
theorem Divisor.dim_eq_one_iff_exists_principal_eq_of_degree_eq_zero
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {D : Divisor k F} (hD : Divisor.degree D = 0) :
    Divisor.dim D = 1 ↔ ∃ z : Fˣ, Divisor.principal hF z = D := by
  rw [← isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp hex]
  exact Divisor.dim_eq_finrank_algebraicClosure_iff_exists_principal_eq_of_degree_eq_zero hF hD
theorem Divisor.dim_eq_zero_or_finrank_algebraicClosure_of_degree_eq_zero
    (hF : IsFunctionField k F) {D : Divisor k F} (hD : Divisor.degree D = 0) :
    Divisor.dim D = 0 ∨ Divisor.dim D = Module.finrank k (algebraicClosure k F) := by
  rcases Nat.eq_zero_or_pos (Divisor.dim D) with h | h
  · exact Or.inl h
  · exact Or.inr <|
      (Divisor.dim_eq_finrank_algebraicClosure_iff_exists_principal_eq_of_degree_eq_zero hF hD).mpr
        ((Divisor.one_le_dim_iff_exists_principal_eq_of_degree_eq_zero hF hD).mp h)
theorem Divisor.dim_eq_zero_or_one_of_degree_eq_zero
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {D : Divisor k F} (hD : Divisor.degree D = 0) :
    Divisor.dim D = 0 ∨ Divisor.dim D = 1 := by
  rw [← isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp hex]
  exact Divisor.dim_eq_zero_or_finrank_algebraicClosure_of_degree_eq_zero hF hD
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc
section
section
noncomputable section
open scoped WithZero
open IsDedekindDomain Polynomial
namespace TauCeti
open AlgebraicGeometry
variable {k : Type*} [Field k]
private lemma valuation_infty_algebraMap_le_exp_iff (q : k[X]) (n : ℕ) :
    (Place.infty k).valuation (algebraMap k[X] (RatFunc k) q) ≤ WithZero.exp (n : ℤ) ↔
      q.degree ≤ (n : WithBot ℕ) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  rw [Place.valuation_infty_apply (RatFunc.algebraMap_ne_zero hq),
    RatFunc.intDegree_polynomial, WithZero.exp_le_exp]
  exact_mod_cast natDegree_le_iff_degree_le
theorem mem_riemannRochSpace_zsmul_ofPoint_infty_iff {n : ℕ} {f : RatFunc k} :
    f ∈ riemannRochSpace ((n : ℤ) • WeilDivisor.ofPoint (Place.infty k)) ↔
      ∃ q : k[X], q.degree ≤ (n : WithBot ℕ) ∧ algebraMap k[X] (RatFunc k) q = f := by
  rw [mem_riemannRochSpace_iff]
  constructor
  · intro hf
    obtain ⟨q, rfl⟩ := Place.forall_ord_adicOfIrreducible_nonneg_iff.mp fun p hp => by
      have h := hf (Place.adicOfIrreducible hp)
      rw [WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_of_ne (Place.adicOfIrreducible_ne_infty hp), mul_zero,
        WithZero.exp_zero] at h
      exact (Place.adicOfIrreducible hp).mem_integers_iff_ord_nonneg.mp
        ((Place.adicOfIrreducible hp).mem_integers_iff.mpr h)
    refine ⟨q, ?_, rfl⟩
    have h := hf (Place.infty k)
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one,
      valuation_infty_algebraMap_le_exp_iff] at h
    exact h
  · rintro ⟨q, hq, rfl⟩ P
    rcases Place.eq_infty_or_exists_eq_ofPrime P with rfl | ⟨p, rfl⟩
    · rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one,
        valuation_infty_algebraMap_le_exp_iff]
      exact hq
    · rw [WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_of_ne (Place.ofPrime_ne_infty k p), mul_zero,
        WithZero.exp_zero, Place.valuation_ofPrime]
      exact p.valuation_le_one q
theorem riemannRochSpace_zsmul_ofPoint_infty (k : Type*) [Field k] (n : ℕ) :
    riemannRochSpace ((n : ℤ) • WeilDivisor.ofPoint (Place.infty k)) =
      (degreeLE k (n : WithBot ℕ)).map
        (IsScalarTower.toAlgHom k k[X] (RatFunc k)).toLinearMap := by
  ext f
  rw [mem_riemannRochSpace_zsmul_ofPoint_infty_iff, Submodule.mem_map]
  exact ⟨fun ⟨q, hq, hf⟩ => ⟨q, mem_degreeLE.mpr hq, hf⟩,
    fun ⟨q, hq, hf⟩ => ⟨q, mem_degreeLE.mp hq, hf⟩⟩
theorem Divisor.dim_natCast_zsmul_ofPoint_infty (k : Type*) [Field k] (n : ℕ) :
    Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint (Place.infty k)) = n + 1 := by
  have hinj : Function.Injective
      ⇑(IsScalarTower.toAlgHom k k[X] (RatFunc k)).toLinearMap :=
    by simpa using IsFractionRing.injective k[X] (RatFunc k)
  have hmap : Module.finrank k
      (riemannRochSpace ((n : ℤ) • WeilDivisor.ofPoint (Place.infty k))) =
      Module.finrank k (degreeLE k (n : WithBot ℕ)) := by
    rw [riemannRochSpace_zsmul_ofPoint_infty]
    exact (Submodule.equivMapOfInjective _ hinj (degreeLE k (n : WithBot ℕ))).finrank_eq.symm
  have hLT : Module.finrank k (degreeLT k (n + 1)) =
      Module.finrank k (degreeLE k (n : WithBot ℕ)) :=
    (LinearEquiv.ofEq (degreeLT k (n + 1)) (degreeLE k (n : WithBot ℕ))
      degreeLT_succ_eq_degreeLE).finrank_eq
  rw [Divisor.dim_def, hmap, ← hLT, Module.finrank_eq_card_basis (degreeLT.basis k (n + 1)),
    Fintype.card_fin]
@[simp]
theorem Divisor.dim_zsmul_ofPoint_infty (k : Type*) [Field k] (n : ℤ) :
    Divisor.dim (n • WeilDivisor.ofPoint (Place.infty k)) = (n + 1).toNat := by
  rcases lt_or_ge n 0 with hn | hn
  · rw [Divisor.dim_eq_zero_of_lt_zero (IsFunctionField.ratFunc k)
      (WeilDivisor.zsmul_ofPoint_lt_zero (Place.infty k) hn)]
    omega
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
    rw [Divisor.dim_natCast_zsmul_ofPoint_infty]
    omega
@[simp]
theorem genus_ratFunc (k : Type*) [Field k] : genus k (RatFunc k) = 0 := by
  obtain ⟨c, hc⟩ :=
    exists_forall_dim_eq_degree_add_one_sub_genus (IsFunctionField.ratFunc k) inferInstance
  have h := hc ((c.toNat : ℤ) • WeilDivisor.ofPoint (Place.infty k))
    (by simp)
  simp only [Divisor.dim_natCast_zsmul_ofPoint_infty, Divisor.degree_zsmul,
    Divisor.degree_ofPoint, Place.degree_infty] at h
  omega
theorem Divisor.degree_add_one_le_dim_ratFunc (D : Divisor k (RatFunc k)) :
    Divisor.degree D + 1 ≤ Divisor.dim D := by
  have h := Divisor.degree_add_one_sub_genus_le_dim (IsFunctionField.ratFunc k) D
  rw [genus_ratFunc] at h
  omega
theorem Divisor.linearlyEquivalent_zsmul_ofPoint_infty (D : Divisor k (RatFunc k)) :
    (Place.orderSystem (IsFunctionField.ratFunc k)).LinearlyEquivalent D
      (Divisor.degree D • WeilDivisor.ofPoint (Place.infty k)) := by
  have hdegW : Divisor.degree
      (Divisor.degree D • WeilDivisor.ofPoint (Place.infty k) : Divisor k (RatFunc k)) =
      Divisor.degree D := by
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, Place.degree_infty, Nat.cast_one, mul_one]
  have hdeg : Divisor.degree
      (D - Divisor.degree D • WeilDivisor.ofPoint (Place.infty k)) = 0 := by
    rw [Divisor.degree_sub, hdegW, sub_self]
  have hdim : 1 ≤ Divisor.dim (D - Divisor.degree D • WeilDivisor.ofPoint (Place.infty k)) := by
    have h := Divisor.degree_add_one_le_dim_ratFunc
      (D - Divisor.degree D • WeilDivisor.ofPoint (Place.infty k))
    rw [hdeg] at h
    omega
  obtain ⟨z, hz⟩ :=
    (Divisor.one_le_dim_iff_exists_principal_eq_of_degree_eq_zero
      (IsFunctionField.ratFunc k) hdeg).mp hdim
  exact (Divisor.linearlyEquivalent_iff _).mpr ⟨z, hz⟩
theorem Divisor.dim_ratFunc (D : Divisor k (RatFunc k)) :
    Divisor.dim D = (Divisor.degree D + 1).toNat := by
  rw [Divisor.dim_eq_of_linearlyEquivalent (IsFunctionField.ratFunc k)
      (Divisor.linearlyEquivalent_zsmul_ofPoint_infty D),
    Divisor.dim_zsmul_ofPoint_infty]
section ClassNumber
variable (k)
def Divisor.degreeZeroClassGroupEquivPolynomial :
    (Divisor.degreeClass (IsFunctionField.ratFunc k)).ker ≃+ Additive (ClassGroup k[X]) :=
  Divisor.degreeZeroClassGroupEquiv k[X] (IsFunctionField.ratFunc k)
    (Set.ext fun _ ↦ Place.exists_algebraMap_notMem_integers_iff_eq_infty)
    (Place.degree_infty k)
@[simp]
theorem Divisor.degreeZeroClassGroupEquivPolynomial_apply
    (c : (Divisor.degreeClass (IsFunctionField.ratFunc k)).ker) :
    Divisor.degreeZeroClassGroupEquivPolynomial k c =
      Divisor.classGroupHom k[X] (IsFunctionField.ratFunc k) c :=
  Divisor.degreeZeroClassGroupEquiv_apply k[X] (IsFunctionField.ratFunc k) _ _ c
@[simp]
theorem Divisor.ker_degreeClass_ratFunc_eq_bot :
    (Divisor.degreeClass (IsFunctionField.ratFunc k)).ker = ⊥ :=
  have : Subsingleton (ClassGroup k[X]) :=
    Fintype.card_le_one_iff_subsingleton.mp (card_classGroup_eq_one (R := k[X])).le
  have : Subsingleton (Additive (ClassGroup k[X])) :=
    inferInstanceAs (Subsingleton (ClassGroup k[X]))
  have : Subsingleton (Divisor.degreeClass (IsFunctionField.ratFunc k)).ker :=
    (Divisor.degreeZeroClassGroupEquivPolynomial k).toEquiv.subsingleton
  AddSubgroup.eq_bot_of_subsingleton _
@[simp]
theorem Divisor.classNumber_ratFunc : Divisor.classNumber (IsFunctionField.ratFunc k) = 1 := by
  rw [Divisor.classNumber_def, Divisor.ker_degreeClass_ratFunc_eq_bot, AddSubgroup.card_bot]
end ClassNumber
end TauCeti
end
end
end

-- TauCeti.FieldTheory.FunctionField.RiemannRoch.Uniqueness
section
section
namespace TauCeti
open AlgebraicGeometry
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
def Divisor.IsRiemannRochDivisor (W : Divisor k F) (g₀ : ℕ) : Prop :=
  ∀ D : Divisor k F, (Divisor.dim D : ℤ) = Divisor.degree D + 1 - g₀ + Divisor.dim (W - D)
theorem Divisor.isRiemannRochDivisor_iff {W : Divisor k F} {g₀ : ℕ} :
    W.IsRiemannRochDivisor g₀ ↔
      ∀ D : Divisor k F,
        (Divisor.dim D : ℤ) = Divisor.degree D + 1 - g₀ + Divisor.dim (W - D) :=
  Iff.rfl
variable {W W' : Divisor k F} {g₀ g₁ : ℕ}
theorem Divisor.IsRiemannRochDivisor.dim_eq (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hW : W.IsRiemannRochDivisor g₀) :
    Divisor.dim W = g₀ := by
  have h := hW 0
  rw [Divisor.degree_zero, Divisor.dim_zero_of_isIntegrallyClosedIn hF hex, sub_zero] at h
  omega
theorem Divisor.IsRiemannRochDivisor.degree_eq (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hW : W.IsRiemannRochDivisor g₀) :
    Divisor.degree W = 2 * g₀ - 2 := by
  have h := hW W
  rw [sub_self, Divisor.dim_zero_of_isIntegrallyClosedIn hF hex, hW.dim_eq hF hex] at h
  omega
theorem Divisor.IsRiemannRochDivisor.genus_eq (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hW : W.IsRiemannRochDivisor g₀) :
    g₀ = genus k F := by
  obtain ⟨c, hc⟩ := exists_forall_dim_eq_degree_add_one_sub_genus hF hex
  obtain ⟨P⟩ := Place.nonempty hF
  set n : ℕ := (c - Divisor.degree W).toNat + 1 with hn
  set D : Divisor k F := W + (n : ℤ) • WeilDivisor.ofPoint P with hD
  have hsub : W - D = (-(n : ℤ)) • WeilDivisor.ofPoint P := by
    rw [hD, neg_zsmul]
    abel
  have hvanish : Divisor.dim (W - D) = 0 := by
    refine hsub ▸ Divisor.dim_eq_zero_of_lt_zero hF
      (WeilDivisor.zsmul_ofPoint_lt_zero P ?_)
    omega
  have hPdeg : (1 : ℤ) ≤ P.degree := by
    exact_mod_cast P.one_le_degree_of_isFunctionField hF
  have hnge : c - Divisor.degree W ≤ (n : ℤ) := by
    rw [hn]; push_cast; omega
  have hmul : (n : ℤ) ≤ (n : ℤ) * P.degree :=
    le_mul_of_one_le_right (Int.natCast_nonneg n) hPdeg
  have hdegD : c ≤ Divisor.degree D := by
    rw [hD, Divisor.degree_add, Divisor.degree_zsmul, Divisor.degree_ofPoint]
    linarith
  have hriemann := hc D hdegD
  have hRR := hW D
  rw [hvanish] at hRR
  omega
theorem Divisor.IsRiemannRochDivisor.indexOfSpecialty_eq (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hW : W.IsRiemannRochDivisor g₀) (D : Divisor k F) :
    Divisor.indexOfSpecialty D = Divisor.dim (W - D) := by
  have h := hW D
  rw [Divisor.indexOfSpecialty_def, ← hW.genus_eq hF hex]
  omega
theorem Divisor.IsRiemannRochDivisor.linearlyEquivalent (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hW : W.IsRiemannRochDivisor g₀)
    (hW' : W'.IsRiemannRochDivisor g₁) :
    (Place.orderSystem hF).LinearlyEquivalent W W' := by
  have hg : g₀ = g₁ := by rw [hW.genus_eq hF hex, hW'.genus_eq hF hex]
  have hself := hW W
  rw [sub_self, Divisor.dim_zero_of_isIntegrallyClosedIn hF hex] at hself
  have hother := hW' W
  have hdim : 1 ≤ Divisor.dim (W' - W) := by omega
  have hdeg : Divisor.degree (W' - W) = 0 := by
    rw [Divisor.degree_sub, hW'.degree_eq hF hex, hW.degree_eq hF hex, hg]
    omega
  obtain ⟨z, hz⟩ :=
    (Divisor.one_le_dim_iff_exists_principal_eq_of_degree_eq_zero hF hdeg).mp hdim
  exact ((Divisor.linearlyEquivalent_iff hF).mpr ⟨z, hz⟩).symm
theorem Divisor.IsRiemannRochDivisor.of_linearlyEquivalent (hF : IsFunctionField k F)
    (hW : W.IsRiemannRochDivisor g₀)
    (h : (Place.orderSystem hF).LinearlyEquivalent W W') :
    W'.IsRiemannRochDivisor g₀ := by
  obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hF).mp h
  intro D
  have hequiv : (Place.orderSystem hF).LinearlyEquivalent (W - D) (W' - D) :=
    (Divisor.linearlyEquivalent_iff hF).mpr ⟨z, by rw [hz]; abel⟩
  rw [← Divisor.dim_eq_of_linearlyEquivalent hF hequiv]
  exact hW D
theorem Divisor.isRiemannRochDivisor_neg_two_zsmul_ofPoint_infty (k : Type*) [Field k] :
    Divisor.IsRiemannRochDivisor
      ((-2 : ℤ) • WeilDivisor.ofPoint (Place.infty k) : Divisor k (RatFunc k)) 0 := by
  intro D
  have hdegW : Divisor.degree
      ((-2 : ℤ) • WeilDivisor.ofPoint (Place.infty k) : Divisor k (RatFunc k)) = -2 := by
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, Place.degree_infty, Nat.cast_one, mul_one]
  rw [Divisor.dim_ratFunc, Divisor.dim_ratFunc, Divisor.degree_sub, hdegW]
  omega
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
section
section
namespace TauCeti
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
theorem exists_forall_degree_lt_of_mem_weilDifferentialFiltration (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω : Module.Dual k ↥(repartitionSpace k F)} (hω : ω ≠ 0) :
    ∃ c : ℤ, ∀ D : Divisor k F, ω ∈ weilDifferentialFiltration D → Divisor.degree D < c := by
  obtain ⟨c, hc⟩ := exists_forall_indexOfSpecialty_eq_zero hF hex
  refine ⟨c, fun D hD ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  have hbot : weilDifferentialFiltration D = ⊥ :=
    (weilDifferentialFiltration_eq_bot_iff_indexOfSpecialty_eq_zero hF hex D).2 (hc D hcon)
  exact hω (by simpa [hbot] using hD)
theorem exists_isGreatest_mem_weilDifferentialFiltration (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0) :
    ∃ W : Divisor k F, IsGreatest {D : Divisor k F | ω ∈ weilDifferentialFiltration D} W := by
  classical
  obtain ⟨c, hc⟩ := exists_forall_degree_lt_of_mem_weilDifferentialFiltration hF hex hω
  obtain ⟨D₀, hD₀⟩ := mem_weilDifferentialSpace_iff.mp hmem
  obtain ⟨m, ⟨W, hWmem, hWdeg⟩, hmax⟩ :=
    Int.exists_greatest_of_bdd
      (P := fun n : ℤ ↦ ∃ D : Divisor k F, ω ∈ weilDifferentialFiltration D ∧
        Divisor.degree D = n)
      ⟨c, fun n ⟨D, hD, hDn⟩ ↦ hDn ▸ (hc D hD).le⟩
      ⟨Divisor.degree D₀, D₀, hD₀, rfl⟩
  refine ⟨W, hWmem, fun D hD ↦ ?_⟩
  have hsup : ω ∈ weilDifferentialFiltration (D ⊔ W) := by
    rw [weilDifferentialFiltration_sup]
    exact ⟨hD, hWmem⟩
  have hle : Divisor.degree (D ⊔ W) ≤ Divisor.degree W := hWdeg ▸ hmax _ ⟨D ⊔ W, hsup, rfl⟩
  have hge : Divisor.degree W ≤ Divisor.degree (D ⊔ W) := Divisor.degree_le_of_le le_sup_right
  have hWeq : W = D ⊔ W := Divisor.eq_of_le_of_degree_eq hF le_sup_right (le_antisymm hge hle)
  exact hWeq ▸ le_sup_left
theorem mem_weilDifferentialFiltration_iff_le_of_isGreatest
    {ω : Module.Dual k ↥(repartitionSpace k F)} {W : Divisor k F}
    (hW : IsGreatest {D : Divisor k F | ω ∈ weilDifferentialFiltration D} W) (D : Divisor k F) :
    ω ∈ weilDifferentialFiltration D ↔ D ≤ W :=
  ⟨fun h ↦ hW.2 h, fun h ↦ weilDifferentialFiltration_antitone h hW.1⟩
noncomputable def weilDifferentialDivisor (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0) : Divisor k F :=
  (exists_isGreatest_mem_weilDifferentialFiltration hF hex hmem hω).choose
theorem weilDifferentialDivisor_congr (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {ω₁ ω₂ : Module.Dual k ↥(repartitionSpace k F)} (h : ω₁ = ω₂)
    (hmem₁ : ω₁ ∈ weilDifferentialSpace k F) (hω₁ : ω₁ ≠ 0)
    (hmem₂ : ω₂ ∈ weilDifferentialSpace k F) (hω₂ : ω₂ ≠ 0) :
    weilDifferentialDivisor hF hex hmem₁ hω₁ = weilDifferentialDivisor hF hex hmem₂ hω₂ := by
  subst h
  rfl
theorem isGreatest_weilDifferentialDivisor (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0) :
    IsGreatest {D : Divisor k F | ω ∈ weilDifferentialFiltration D}
      (weilDifferentialDivisor hF hex hmem hω) :=
  (exists_isGreatest_mem_weilDifferentialFiltration hF hex hmem hω).choose_spec
@[simp]
theorem mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0) (D : Divisor k F) :
    ω ∈ weilDifferentialFiltration D ↔ D ≤ weilDifferentialDivisor hF hex hmem hω :=
  mem_weilDifferentialFiltration_iff_le_of_isGreatest
    (isGreatest_weilDifferentialDivisor hF hex hmem hω) D
noncomputable def weilDifferentialOrder (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0) (P : Place k F) : ℤ :=
  (weilDifferentialDivisor hF hex hmem hω).coeff P
@[simp]
theorem coeff_weilDifferentialDivisor (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0) (P : Place k F) :
    (weilDifferentialDivisor hF hex hmem hω).coeff P = weilDifferentialOrder hF hex hmem hω P :=
  (rfl)
theorem mem_weilDifferentialFiltration_zero_iff_forall_order_nonneg
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {ω : Module.Dual k ↥(repartitionSpace k F)} (hmem : ω ∈ weilDifferentialSpace k F)
    (hω : ω ≠ 0) :
    ω ∈ weilDifferentialFiltration (0 : Divisor k F) ↔
      ∀ P : Place k F, 0 ≤ weilDifferentialOrder hF hex hmem hω P := by
  rw [mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor hF hex hmem hω,
    AlgebraicGeometry.WeilDivisor.le_iff]
  simp only [AlgebraicGeometry.WeilDivisor.coeff_zero, coeff_weilDifferentialDivisor]
@[simp]
theorem weilDifferentialDivisor_repartitionDualMul (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0) (z : Fˣ) :
    weilDifferentialDivisor hF hex (repartitionDualMul_mem_weilDifferentialSpace hF (z : F) hmem)
        (repartitionDualMul_ne_zero hF (Units.ne_zero z) hω) =
      Divisor.principal hF z + weilDifferentialDivisor hF hex hmem hω := by
  have hW := isGreatest_weilDifferentialDivisor hF hex hmem hω
  refine (isGreatest_weilDifferentialDivisor hF hex
    (repartitionDualMul_mem_weilDifferentialSpace hF (z : F) hmem)
    (repartitionDualMul_ne_zero hF (Units.ne_zero z) hω)).unique ⟨?_, fun D hD ↦ ?_⟩
  · have h := (repartitionDualMul_mem_weilDifferentialFiltration_iff hF z
      (D := weilDifferentialDivisor hF hex hmem hω) (ω := ω)).mpr hW.1
    rwa [add_comm] at h
  · have h := (repartitionDualMul_mem_weilDifferentialFiltration_iff hF z⁻¹
      (D := D) (ω := repartitionDualMul hF (z : F) ω)).mpr hD
    have hcancel : repartitionDualMul hF ((z⁻¹ : Fˣ) : F) (repartitionDualMul hF (z : F) ω) = ω :=
      by simp
    rw [hcancel, Divisor.principal_inv, ← sub_eq_add_neg] at h
    rw [add_comm]
    exact sub_le_iff_le_add.mp (hW.2 h)
@[simp]
theorem weilDifferentialOrder_repartitionDualMul (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0) (z : Fˣ) (P : Place k F) :
    weilDifferentialOrder hF hex (repartitionDualMul_mem_weilDifferentialSpace hF (z : F) hmem)
        (repartitionDualMul_ne_zero hF (Units.ne_zero z) hω) P =
      P.ord (z : F) + weilDifferentialOrder hF hex hmem hω P := by
  simp only [weilDifferentialOrder, weilDifferentialDivisor_repartitionDualMul hF hex hmem hω z,
    AlgebraicGeometry.WeilDivisor.coeff_add, Divisor.coeff_principal]
theorem weilDifferentialOrder_eq_ord_add_of_eq_repartitionDualMul (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω η : Module.Dual k ↥(repartitionSpace k F)}
    (hωmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0)
    (hηmem : η ∈ weilDifferentialSpace k F) (hη : η ≠ 0) {z : F} (hz : z ≠ 0)
    (h : ω = repartitionDualMul hF z η) (P : Place k F) :
    weilDifferentialOrder hF hex hωmem hω P =
      P.ord z + weilDifferentialOrder hF hex hηmem hη P := by
  subst h
  exact weilDifferentialOrder_repartitionDualMul hF hex hηmem hη (Units.mk0 z hz) P
theorem divisorClass_weilDifferentialDivisor_eq (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω η : Module.Dual k ↥(repartitionSpace k F)}
    (hωmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0)
    (hηmem : η ∈ weilDifferentialSpace k F) (hη : η ≠ 0) :
    (Place.orderSystem hF).divisorClass (weilDifferentialDivisor hF hex hωmem hω) =
      (Place.orderSystem hF).divisorClass (weilDifferentialDivisor hF hex hηmem hη) := by
  obtain ⟨c, hc⟩ := exists_repartitionDualMul_eq hF hex hωmem hω hηmem
  subst hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hη (by simp)
  obtain ⟨z, rfl⟩ : ∃ z : Fˣ, (z : F) = c := ⟨Units.mk0 c hc0, rfl⟩
  rw [weilDifferentialDivisor_repartitionDualMul hF hex hωmem hω z, map_add,
    (Divisor.divisorClass_eq_zero_iff hF).mpr ⟨z, rfl⟩, zero_add]
noncomputable def canonicalClass (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) : (Place.orderSystem hF).ClassGroup :=
  (Place.orderSystem hF).divisorClass
    (weilDifferentialDivisor hF hex
      ((Submodule.ne_bot_iff _).mp (weilDifferentialSpace_ne_bot hF hex)).choose_spec.1
      ((Submodule.ne_bot_iff _).mp (weilDifferentialSpace_ne_bot hF hex)).choose_spec.2)
@[simp]
theorem divisorClass_weilDifferentialDivisor (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0) :
    (Place.orderSystem hF).divisorClass (weilDifferentialDivisor hF hex hmem hω) =
      canonicalClass hF hex := by
  unfold canonicalClass
  exact divisorClass_weilDifferentialDivisor_eq hF hex hmem hω _ _
theorem repartitionDualMul_mem_weilDifferentialFiltration_iff_mem_riemannRochSpace
    (hF : IsFunctionField k F) {ω : Module.Dual k ↥(repartitionSpace k F)} {W : Divisor k F}
    (hW : IsGreatest {D : Divisor k F | ω ∈ weilDifferentialFiltration D} W)
    (D : Divisor k F) (x : F) :
    repartitionDualMul hF x ω ∈ weilDifferentialFiltration D ↔ x ∈ riemannRochSpace (W - D) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨z, rfl⟩ : ∃ z : Fˣ, (z : F) = x := ⟨Units.mk0 x hx, rfl⟩
  have habel : W - (D - Divisor.principal hF z) = Divisor.principal hF z + (W - D) := by abel
  have hrw : D - Divisor.principal hF z + Divisor.principal hF z = D := by abel
  have hiff : (D - Divisor.principal hF z ≤ W) ↔ 0 ≤ Divisor.principal hF z + (W - D) := by
    rw [← habel]; exact sub_nonneg.symm
  rw [mem_riemannRochSpace_units_iff hF, ← hiff]
  constructor
  · intro h
    refine hW.2 ((repartitionDualMul_mem_weilDifferentialFiltration_iff hF z).mp ?_)
    rwa [hrw]
  · intro h
    have hmem := (repartitionDualMul_mem_weilDifferentialFiltration_iff hF z).mpr
      (weilDifferentialFiltration_antitone h hW.1)
    rwa [hrw] at hmem
theorem map_riemannRochSpace_repartitionDualMulRight (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω : Module.Dual k ↥(repartitionSpace k F)} (hω : ω ≠ 0)
    {W : Divisor k F}
    (hW : IsGreatest {D : Divisor k F | ω ∈ weilDifferentialFiltration D} W) (D : Divisor k F) :
    Submodule.map (repartitionDualMulRight hF ω) (riemannRochSpace (W - D)) =
      weilDifferentialFiltration D := by
  have key (x : F) : repartitionDualMulRight hF ω x ∈ weilDifferentialFiltration D ↔
      x ∈ riemannRochSpace (W - D) := by
    simpa using repartitionDualMul_mem_weilDifferentialFiltration_iff_mem_riemannRochSpace hF hW D x
  refine le_antisymm ?_ fun η hη ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (key x).mpr hx
  · obtain ⟨c, hc⟩ := exists_repartitionDualMul_eq hF hex
      (weilDifferentialFiltration_le_weilDifferentialSpace W hW.1) hω
      (weilDifferentialFiltration_le_weilDifferentialSpace D hη)
    exact ⟨c, (key c).mp (by simpa [hc] using hη), by simpa using hc⟩
noncomputable def riemannRochSpaceEquivWeilDifferentialFiltration (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω : Module.Dual k ↥(repartitionSpace k F)} (hω : ω ≠ 0)
    {W : Divisor k F}
    (hW : IsGreatest {D : Divisor k F | ω ∈ weilDifferentialFiltration D} W) (D : Divisor k F) :
    ↥(riemannRochSpace (W - D)) ≃ₗ[k] ↥(weilDifferentialFiltration D) :=
  (Submodule.equivMapOfInjective _ (repartitionDualMulRight_injective hF hω)
    (riemannRochSpace (W - D))).trans
      (LinearEquiv.ofEq _ _ (map_riemannRochSpace_repartitionDualMulRight hF hex hω hW D))
@[simp]
theorem riemannRochSpaceEquivWeilDifferentialFiltration_apply (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω : Module.Dual k ↥(repartitionSpace k F)} (hω : ω ≠ 0)
    {W : Divisor k F}
    (hW : IsGreatest {D : Divisor k F | ω ∈ weilDifferentialFiltration D} W) (D : Divisor k F)
    (x : ↥(riemannRochSpace (W - D))) :
    (riemannRochSpaceEquivWeilDifferentialFiltration hF hex hω hW D x :
      Module.Dual k ↥(repartitionSpace k F)) = repartitionDualMul hF x ω := by
  rw [riemannRochSpaceEquivWeilDifferentialFiltration, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply, Submodule.coe_equivMapOfInjective_apply,
    repartitionDualMulRight_apply]
theorem dim_sub_eq_finrank_weilDifferentialFiltration (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω : Module.Dual k ↥(repartitionSpace k F)} (hω : ω ≠ 0)
    {W : Divisor k F}
    (hW : IsGreatest {D : Divisor k F | ω ∈ weilDifferentialFiltration D} W) (D : Divisor k F) :
    Divisor.dim (W - D) = Module.finrank k ↥(weilDifferentialFiltration D) := by
  rw [Divisor.dim_def]
  exact (riemannRochSpaceEquivWeilDifferentialFiltration hF hex hω hW D).finrank_eq
theorem isRiemannRochDivisor_of_isGreatest_mem_weilDifferentialFiltration
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {ω : Module.Dual k ↥(repartitionSpace k F)} (hω : ω ≠ 0) {W : Divisor k F}
    (hW : IsGreatest {D : Divisor k F | ω ∈ weilDifferentialFiltration D} W) :
    W.IsRiemannRochDivisor (genus k F) := by
  rw [Divisor.isRiemannRochDivisor_iff]
  intro D
  have hi := finrank_weilDifferentialFiltration hF hex D
  rw [← dim_sub_eq_finrank_weilDifferentialFiltration hF hex hω hW D,
    Divisor.indexOfSpecialty_def] at hi
  omega
theorem isRiemannRochDivisor_weilDifferentialDivisor (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0) :
    (weilDifferentialDivisor hF hex hmem hω).IsRiemannRochDivisor (genus k F) :=
  isRiemannRochDivisor_of_isGreatest_mem_weilDifferentialFiltration hF hex hω
    (isGreatest_weilDifferentialDivisor hF hex hmem hω)
theorem dim_weilDifferentialDivisor (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0) :
    Divisor.dim (weilDifferentialDivisor hF hex hmem hω) = genus k F :=
  (isRiemannRochDivisor_weilDifferentialDivisor hF hex hmem hω).dim_eq hF hex
theorem degree_weilDifferentialDivisor (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0) :
    Divisor.degree (weilDifferentialDivisor hF hex hmem hω) = 2 * genus k F - 2 :=
  (isRiemannRochDivisor_weilDifferentialDivisor hF hex hmem hω).degree_eq hF hex
@[simp]
theorem degreeClass_canonicalClass (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    Divisor.degreeClass hF (canonicalClass hF hex) = 2 * genus k F - 2 := by
  obtain ⟨ω, hωmem, hω0⟩ := (Submodule.ne_bot_iff _).mp (weilDifferentialSpace_ne_bot hF hex)
  rw [← divisorClass_weilDifferentialDivisor hF hex hωmem hω0, Divisor.degreeClass_divisorClass,
    degree_weilDifferentialDivisor]
theorem exists_isRiemannRochDivisor (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    ∃ W : Divisor k F, W.IsRiemannRochDivisor (genus k F) := by
  obtain ⟨ω, hωmem, hω0⟩ := (Submodule.ne_bot_iff _).mp (weilDifferentialSpace_ne_bot hF hex)
  exact ⟨weilDifferentialDivisor hF hex hωmem hω0,
    isRiemannRochDivisor_weilDifferentialDivisor hF hex hωmem hω0⟩
theorem exists_nonneg_isRiemannRochDivisor (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 1 ≤ genus k F) :
    ∃ W : Divisor k F, 0 ≤ W ∧ W.IsRiemannRochDivisor (genus k F) := by
  obtain ⟨W, hW⟩ := exists_isRiemannRochDivisor hF hex
  obtain ⟨W', hW'eff, hlin⟩ := (riemannRochSpace_ne_bot_iff hF).mp
    ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF W).mp (by rw [hW.dim_eq hF hex]; omega))
  exact ⟨W', hW'eff, hW.of_linearlyEquivalent hF hlin⟩
theorem isRiemannRochDivisor_of_divisorClass_eq_canonicalClass (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D : Divisor k F}
    (hD : (Place.orderSystem hF).divisorClass D = canonicalClass hF hex) :
    D.IsRiemannRochDivisor (genus k F) := by
  obtain ⟨ω, hωmem, hω0⟩ := (Submodule.ne_bot_iff _).mp (weilDifferentialSpace_ne_bot hF hex)
  refine (isRiemannRochDivisor_weilDifferentialDivisor hF hex hωmem hω0).of_linearlyEquivalent hF
    ((Place.orderSystem hF).divisorClass_eq_iff.mp ?_)
  rw [divisorClass_weilDifferentialDivisor hF hex hωmem hω0, hD]
theorem exists_isGreatest_of_divisorClass_eq_canonicalClass (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D : Divisor k F}
    (hD : (Place.orderSystem hF).divisorClass D = canonicalClass hF hex) :
    ∃ ω ∈ weilDifferentialSpace k F, ω ≠ 0 ∧
      IsGreatest {E : Divisor k F | ω ∈ weilDifferentialFiltration E} D := by
  obtain ⟨ω, hωmem, hω0⟩ := (Submodule.ne_bot_iff _).mp (weilDifferentialSpace_ne_bot hF hex)
  have hclass : (Place.orderSystem hF).divisorClass
      (D - weilDifferentialDivisor hF hex hωmem hω0) = 0 := by
    rw [map_sub, divisorClass_weilDifferentialDivisor hF hex hωmem hω0, hD, sub_self]
  obtain ⟨z, hz⟩ := (Divisor.divisorClass_eq_zero_iff hF).mp hclass
  refine ⟨repartitionDualMul hF (z : F) ω,
    repartitionDualMul_mem_weilDifferentialSpace hF (z : F) hωmem,
    repartitionDualMul_ne_zero hF (Units.ne_zero z) hω0, ?_⟩
  have hgreat := isGreatest_weilDifferentialDivisor hF hex
    (repartitionDualMul_mem_weilDifferentialSpace hF (z : F) hωmem)
    (repartitionDualMul_ne_zero hF (Units.ne_zero z) hω0)
  rwa [weilDifferentialDivisor_repartitionDualMul hF hex hωmem hω0 z, hz,
    sub_add_cancel] at hgreat
theorem divisorClass_eq_canonicalClass_iff (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (D : Divisor k F) :
    (Place.orderSystem hF).divisorClass D = canonicalClass hF hex ↔
      Divisor.degree D = 2 * genus k F - 2 ∧ genus k F ≤ Divisor.dim D := by
  obtain ⟨ω, hωmem, hω0⟩ := (Submodule.ne_bot_iff _).mp (weilDifferentialSpace_ne_bot hF hex)
  refine ⟨fun hD ↦ ?_, fun ⟨hdeg, _⟩ ↦ ?_⟩
  · have hRR := isRiemannRochDivisor_of_divisorClass_eq_canonicalClass hF hex hD
    exact ⟨hRR.degree_eq hF hex, (hRR.dim_eq hF hex).ge⟩
  · have hid := Divisor.isRiemannRochDivisor_iff.mp
      (isRiemannRochDivisor_weilDifferentialDivisor hF hex hωmem hω0) D
    have hdegsub : Divisor.degree (weilDifferentialDivisor hF hex hωmem hω0 - D) = 0 := by
      rw [Divisor.degree_sub, degree_weilDifferentialDivisor hF hex hωmem hω0, hdeg, sub_self]
    have hone : 1 ≤ Divisor.dim (weilDifferentialDivisor hF hex hωmem hω0 - D) := by
      rw [hdeg] at hid
      omega
    have hclass : (Place.orderSystem hF).divisorClass
        (weilDifferentialDivisor hF hex hωmem hω0 - D) = 0 :=
      (riemannRochSpace_ne_bot_iff_divisorClass_eq_zero_of_degree_eq_zero hF hdegsub).mp
        ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF _).mp hone)
    rw [map_sub, sub_eq_zero, divisorClass_weilDifferentialDivisor hF hex hωmem hω0] at hclass
    exact hclass.symm
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
section
section
namespace TauCeti
open AlgebraicGeometry
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
namespace Divisor
theorem dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {D : Divisor k F}
    (hD : 2 * (genus k F : ℤ) - 1 ≤ degree D) :
    (dim D : ℤ) = degree D + 1 - genus k F := by
  obtain ⟨W, hW⟩ := exists_isRiemannRochDivisor hF hex
  have hdegW : degree W = 2 * (genus k F : ℤ) - 2 := hW.degree_eq hF hex
  have hneg : degree (W - D) < 0 := by
    rw [degree_sub, hdegW]
    omega
  have hzero : dim (W - D) = 0 := dim_eq_zero_of_degree_neg hF hneg
  simpa [hzero] using Divisor.isRiemannRochDivisor_iff.mp hW D
theorem indexOfSpecialty_eq_zero_of_two_mul_genus_sub_one_le_degree
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {D : Divisor k F}
    (hD : 2 * (genus k F : ℤ) - 1 ≤ degree D) :
    indexOfSpecialty D = 0 := by
  rw [indexOfSpecialty_def,
    dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex hD]
  omega
theorem dim_eq_degree_of_genus_eq_one (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1) {D : Divisor k F}
    (hD : 0 < degree D) : (dim D : ℤ) = degree D := by
  have hhigh : 2 * (genus k F : ℤ) - 1 ≤ degree D := by
    rw [hg]
    norm_num
    exact hD
  have h :=
    dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex hhigh
  rw [hg] at h
  omega
theorem dim_natCast_zsmul_ofPoint_of_genus_eq_one (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1) {P : Place k F}
    {n : ℕ} (hn : 1 ≤ n) :
    dim ((n : ℤ) • WeilDivisor.ofPoint P) = n * P.degree := by
  have hdeg : degree ((n : ℤ) • WeilDivisor.ofPoint P : Divisor k F) = (n * P.degree : ℕ) := by
    rw [degree_zsmul, degree_ofPoint]
    push_cast
    ring
  have hdegpos : 0 < degree ((n : ℤ) • WeilDivisor.ofPoint P : Divisor k F) := by
    rw [hdeg]
    exact_mod_cast Nat.mul_pos hn (P.one_le_degree_of_isFunctionField hF)
  have hdim := dim_eq_degree_of_genus_eq_one hF hex hg hdegpos
  rw [hdeg] at hdim
  exact_mod_cast hdim
theorem dim_single_of_genus_eq_one (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1) {P : Place k F}
    (hP : P.degree = 1) {n : ℕ} (hn : 1 ≤ n) :
    dim (Finsupp.single P (n : ℤ) : Divisor k F) = n := by
  rw [WeilDivisor.single_eq_zsmul_ofPoint,
    dim_natCast_zsmul_ofPoint_of_genus_eq_one hF hex hg hn, hP, Nat.mul_one]
end Divisor
namespace Place
private theorem two_mul_genus_sub_one_le_sub_one_mul_degree (hF : IsFunctionField k F)
    {P : Place k F} {n : ℕ} (hn : 2 * genus k F ≤ n) (hnpos : 0 < n) :
    2 * (genus k F : ℤ) - 1 ≤ ((n : ℤ) - 1) * P.degree := by
  have hPdeg : (1 : ℤ) ≤ P.degree := by
    exact_mod_cast P.one_le_degree_of_isFunctionField hF
  have hnsub_le_mul : (n : ℤ) - 1 ≤ ((n : ℤ) - 1) * P.degree :=
    le_mul_of_one_le_right (by omega) hPdeg
  omega
theorem exists_ord_eq_neg_and_forall_ne_ord_nonneg_of_dim_lt
    (hF : IsFunctionField k F) (P : Place k F) {n : ℕ}
    (hdimlt : Divisor.dim (((n - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) <
      Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint P)) :
    ∃ x : F, x ≠ 0 ∧ P.ord x = -(n : ℤ) ∧ ∀ Q : Place k F, Q ≠ P → 0 ≤ Q.ord x := by
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hdimlt
    · exact h
  let D : Divisor k F := (n : ℤ) • WeilDivisor.ofPoint P
  let E : Divisor k F := ((n - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P
  have hnsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
    omega
  have hED : E ≤ D := by
    refine WeilDivisor.le_iff.mpr fun Q ↦ ?_
    rcases eq_or_ne Q P with rfl | hQP
    · simp only [E, D, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one,
        hnsub]
      omega
    · simp [E, D, WeilDivisor.coeff_ofPoint_of_ne hQP]
  let _ := finiteDimensional_riemannRochSpace hF D
  have hfinranklt : Module.finrank k (riemannRochSpace E) <
      Module.finrank k (riemannRochSpace D) := by
    simpa only [← Divisor.dim_def, E, D] using hdimlt
  have hlt : riemannRochSpace E < riemannRochSpace D :=
    Submodule.lt_of_le_of_finrank_lt_finrank (riemannRochSpace_mono hED) hfinranklt
  obtain ⟨x, hxD, hxE⟩ := IsConcreteLE.exists_of_lt hlt
  have hx0 : x ≠ 0 := fun hx ↦ hxE (hx ▸ Submodule.zero_mem _)
  have hxDord := (mem_riemannRochSpace_iff_neg_le_ord hx0).mp hxD
  have hxnotE : ¬∀ Q : Place k F, -E.coeff Q ≤ Q.ord x := by
    simpa [mem_riemannRochSpace_iff_neg_le_ord hx0] using hxE
  push Not at hxnotE
  obtain ⟨Q, hQ⟩ := hxnotE
  have hQP : Q = P := by
    by_contra hne
    have hxQ := hxDord Q
    simp only [E, D, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_of_ne hne] at hxQ hQ
    omega
  subst Q
  refine ⟨x, hx0, ?_, fun Q hQP ↦ ?_⟩
  · have hxP := hxDord P
    simp only [D, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one] at hxP
    simp only [E, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one,
      hnsub] at hQ
    omega
  · have hxQ := hxDord Q
    simp only [D, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQP,
      mul_zero] at hxQ
    omega
theorem exists_ord_eq_neg_and_forall_ne_ord_nonneg_of_two_mul_genus_sub_one_le_sub_one_mul_degree
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (P : Place k F) {n : ℕ}
    (hnpos : 0 < n) (hn : 2 * (genus k F : ℤ) - 1 ≤ ((n : ℤ) - 1) * P.degree) :
    ∃ x : F, x ≠ 0 ∧ P.ord x = -(n : ℤ) ∧ ∀ Q : Place k F, Q ≠ P → 0 ≤ Q.ord x := by
  let D : Divisor k F := (n : ℤ) • WeilDivisor.ofPoint P
  let E : Divisor k F := ((n - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P
  have hnsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
    omega
  have hhighE : 2 * (genus k F : ℤ) - 1 ≤ Divisor.degree E := by
    simp only [E, Divisor.degree_zsmul, Divisor.degree_ofPoint, hnsub]
    exact hn
  have hED : E ≤ D := by
    refine WeilDivisor.le_iff.mpr fun Q ↦ ?_
    rcases eq_or_ne Q P with rfl | hQP
    · simp only [E, D, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one,
        hnsub]
      omega
    · simp [E, D, WeilDivisor.coeff_ofPoint_of_ne hQP]
  have hhighD : 2 * (genus k F : ℤ) - 1 ≤ Divisor.degree D :=
    hhighE.trans (Divisor.degree_le_of_le hED)
  have hdimE :=
    Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      hF hex hhighE
  have hdimD :=
    Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      hF hex hhighD
  have hPdeg : (1 : ℤ) ≤ P.degree := by
    exact_mod_cast P.one_le_degree_of_isFunctionField hF
  have hdimlt : Divisor.dim E < Divisor.dim D := by
    have hdeg : Divisor.degree D = Divisor.degree E + P.degree := by
      simp only [D, E, Divisor.degree_zsmul, Divisor.degree_ofPoint, hnsub]
      ring
    omega
  exact P.exists_ord_eq_neg_and_forall_ne_ord_nonneg_of_dim_lt hF (by
    simpa only [E, D] using hdimlt)
theorem exists_ord_eq_neg_and_forall_ne_ord_nonneg (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (P : Place k F) {n : ℕ} (hn : 2 * genus k F ≤ n) :
    ∃ x : F, x ≠ 0 ∧ P.ord x = -(n : ℤ) ∧ ∀ Q : Place k F, Q ≠ P → 0 ≤ Q.ord x := by
  rcases n.eq_zero_or_pos with rfl | hnpos
  · refine ⟨1, one_ne_zero, ?_, fun Q _ ↦ ?_⟩
    · simp
    · simp
  · exact
      P.exists_ord_eq_neg_and_forall_ne_ord_nonneg_of_two_mul_genus_sub_one_le_sub_one_mul_degree
        hF hex hnpos (two_mul_genus_sub_one_le_sub_one_mul_degree hF hn hnpos)
theorem exists_poles_eq_natCast_zsmul_ofPoint_of_two_mul_genus_sub_one_le_sub_one_mul_degree
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (P : Place k F) {n : ℕ}
    (hnpos : 0 < n) (hn : 2 * (genus k F : ℤ) - 1 ≤ ((n : ℤ) - 1) * P.degree) :
    ∃ z : Fˣ, Divisor.poles hF z = (n : ℤ) • WeilDivisor.ofPoint P := by
  obtain ⟨x, hx0, hxP, hxQ⟩ :=
    P.exists_ord_eq_neg_and_forall_ne_ord_nonneg_of_two_mul_genus_sub_one_le_sub_one_mul_degree
      hF hex hnpos hn
  exact ⟨Units.mk0 x hx0, Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg hF hxP hxQ⟩
theorem exists_poles_eq_natCast_zsmul_ofPoint (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (P : Place k F) {n : ℕ} (hn : 2 * genus k F ≤ n) :
    ∃ z : Fˣ, Divisor.poles hF z = (n : ℤ) • WeilDivisor.ofPoint P := by
  rcases n.eq_zero_or_pos with rfl | hnpos
  · exact ⟨1, WeilDivisor.ext fun Q ↦ by simp⟩
  · exact
      P.exists_poles_eq_natCast_zsmul_ofPoint_of_two_mul_genus_sub_one_le_sub_one_mul_degree
        hF hex hnpos (two_mul_genus_sub_one_le_sub_one_mul_degree hF hn hnpos)
end Place
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Consequences.WeierstrassGaps
section
section
noncomputable section
namespace TauCeti
open AlgebraicGeometry
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
namespace Place
def IsPoleNumber (P : Place k F) (n : ℕ) : Prop :=
  ∃ x : F, x ≠ 0 ∧ P.ord x = -(n : ℤ) ∧ ∀ Q : Place k F, Q ≠ P → 0 ≤ Q.ord x
theorem isPoleNumber_iff (P : Place k F) (n : ℕ) :
    P.IsPoleNumber n ↔
      ∃ x : F, x ≠ 0 ∧ P.ord x = -(n : ℤ) ∧
        ∀ Q : Place k F, Q ≠ P → 0 ≤ Q.ord x :=
  Iff.rfl
def IsGap (P : Place k F) (n : ℕ) : Prop :=
  ¬ P.IsPoleNumber n
@[simp]
theorem isGap_iff_not_isPoleNumber (P : Place k F) (n : ℕ) :
    P.IsGap n ↔ ¬ P.IsPoleNumber n :=
  Iff.rfl
@[simp]
theorem isPoleNumber_zero (P : Place k F) : P.IsPoleNumber 0 := by
  refine ⟨1, one_ne_zero, ?_, fun Q _ ↦ ?_⟩ <;> simp
theorem not_isGap_zero (P : Place k F) : ¬ P.IsGap 0 := by
  simpa only [isGap_iff_not_isPoleNumber, not_not] using P.isPoleNumber_zero
theorem IsPoleNumber.add {P : Place k F} {m n : ℕ}
    (hm : P.IsPoleNumber m) (hn : P.IsPoleNumber n) : P.IsPoleNumber (m + n) := by
  obtain ⟨x, hx0, hxP, hx⟩ := hm
  obtain ⟨y, hy0, hyP, hy⟩ := hn
  refine ⟨x * y, mul_ne_zero hx0 hy0, ?_, fun Q hQP ↦ ?_⟩
  · rw [P.ord_mul hx0 hy0, hxP, hyP]
    push_cast
    ring
  · rw [Q.ord_mul hx0 hy0]
    exact add_nonneg (hx Q hQP) (hy Q hQP)
theorem isPoleNumber_iff_dim_lt (hF : IsFunctionField k F) (P : Place k F) {n : ℕ}
    (hn : 0 < n) :
    P.IsPoleNumber n ↔
      Divisor.dim (((n - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) <
        Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint P) := by
  let D : Divisor k F := (n : ℤ) • WeilDivisor.ofPoint P
  let E : Divisor k F := ((n - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P
  have hnsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hED : E ≤ D :=
    zsmul_le_zsmul_left
      (WeilDivisor.isEffective_iff_zero_le.mp (WeilDivisor.isEffective_ofPoint P)) (by omega)
  constructor
  · rintro ⟨x, hx0, hxP, hxQ⟩
    have hxD : x ∈ riemannRochSpace D :=
      (mem_riemannRochSpace_iff_neg_le_ord hx0).mpr fun Q ↦ by
        rcases eq_or_ne Q P with rfl | hQP
        · simp only [D, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one,
            hxP]
          exact le_rfl
        · simpa [D, WeilDivisor.coeff_ofPoint_of_ne hQP] using hxQ Q hQP
    have hxE : x ∉ riemannRochSpace E := by
      rw [mem_riemannRochSpace_iff_neg_le_ord hx0]
      push Not
      refine ⟨P, ?_⟩
      simp only [E, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one, hnsub,
        hxP]
      omega
    have hlt : riemannRochSpace E < riemannRochSpace D :=
      IsConcreteLE.lt_iff_le_and_exists.mpr ⟨riemannRochSpace_mono hED, x, hxD, hxE⟩
    let _ := finiteDimensional_riemannRochSpace hF D
    simpa only [E, D, Divisor.dim_def] using Submodule.finrank_lt_finrank_of_lt hlt
  · intro hdim
    exact P.exists_ord_eq_neg_and_forall_ne_ord_nonneg_of_dim_lt hF hdim
theorem isGap_iff_dim_eq (hF : IsFunctionField k F) (P : Place k F) {n : ℕ} (hn : 0 < n) :
    P.IsGap n ↔
      Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint P) =
        Divisor.dim (((n - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) := by
  rw [isGap_iff_not_isPoleNumber, P.isPoleNumber_iff_dim_lt hF hn, not_lt]
  have hle :
      Divisor.dim (((n - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) ≤
        Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint P) :=
    Divisor.dim_mono hF (zsmul_le_zsmul_left
      (WeilDivisor.isEffective_iff_zero_le.mp (WeilDivisor.isEffective_ofPoint P)) (by omega))
  omega
theorem dim_succ_zsmul_ofPoint_le (hF : IsFunctionField k F) {P : Place k F}
    (hP : P.degree = 1) (n : ℕ) :
    Divisor.dim (((n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) ≤
      Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint P) + 1 := by
  have hle :
      (n : ℤ) • WeilDivisor.ofPoint P ≤ ((n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P :=
    zsmul_le_zsmul_left
      (WeilDivisor.isEffective_iff_zero_le.mp (WeilDivisor.isEffective_ofPoint P)) (by omega)
  have h := Divisor.dim_le_dim_add_degree_sub hF hle
  simp only [Divisor.degree_zsmul, Divisor.degree_ofPoint, hP, Nat.cast_one, mul_one] at h
  omega
noncomputable def gapNumbersUpTo (P : Place k F) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter P.IsGap
@[simp]
theorem mem_gapNumbersUpTo_iff (P : Place k F) (m n : ℕ) :
    m ∈ P.gapNumbersUpTo n ↔ 1 ≤ m ∧ m ≤ n ∧ P.IsGap m := by
  classical
  simp only [gapNumbersUpTo, Finset.mem_filter, Finset.mem_Icc]
  tauto
theorem card_gapNumbersUpTo_add_dim (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : Place k F} (hP : P.degree = 1) (n : ℕ) :
    (P.gapNumbersUpTo n).card +
        Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint P) = n + 1 := by
  classical
  induction n with
  | zero =>
      simp [gapNumbersUpTo, Divisor.dim_zero_of_isIntegrallyClosedIn hF hex]
  | succ n ih =>
      simp only [gapNumbersUpTo] at ih
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext i
        simp
        omega
      have hdim_le := P.dim_succ_zsmul_ofPoint_le hF hP n
      have hdim_mono :
          Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint P) ≤
            Divisor.dim (((n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) :=
        Divisor.dim_mono hF (zsmul_le_zsmul_left
          (WeilDivisor.isEffective_iff_zero_le.mp (WeilDivisor.isEffective_ofPoint P)) (by omega))
      by_cases hgap : P.IsGap (n + 1)
      · have hdim_eq := (P.isGap_iff_dim_eq hF (by omega : 0 < n + 1)).mp hgap
        have hdim_eq' :
            Divisor.dim (((n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) =
              Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint P) := by
          simpa only [Nat.add_sub_cancel] using hdim_eq
        have hfilter :
            (Finset.Icc 1 (n + 1)).filter P.IsGap =
              insert (n + 1) ((Finset.Icc 1 n).filter P.IsGap) := by
          simp only [hIcc, Finset.filter_insert, hgap, ↓reduceIte]
        have hnotmemfilter : n + 1 ∉ (Finset.Icc 1 n).filter P.IsGap := by
          simp
        rw [gapNumbersUpTo, hfilter, Finset.card_insert_of_notMem hnotmemfilter]
        rw [hdim_eq']
        omega
      · have hdim_ne := (P.isGap_iff_dim_eq hF (by omega : 0 < n + 1)).not.mp hgap
        have hdim_ne' :
            Divisor.dim (((n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) ≠
              Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint P) := by
          simpa only [Nat.add_sub_cancel] using hdim_ne
        have hfilter :
            (Finset.Icc 1 (n + 1)).filter P.IsGap = (Finset.Icc 1 n).filter P.IsGap := by
          simp only [hIcc, Finset.filter_insert, hgap, ↓reduceIte]
        have hdim_succ :
            Divisor.dim (((n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) =
              Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint P) + 1 := by
          omega
        rw [gapNumbersUpTo, hfilter]
        rw [hdim_succ]
        omega
noncomputable def weierstrassGaps (P : Place k F) : Finset ℕ :=
  P.gapNumbersUpTo (2 * genus k F - 1)
@[simp]
theorem mem_weierstrassGaps_iff (P : Place k F) (n : ℕ) :
    n ∈ P.weierstrassGaps ↔ 1 ≤ n ∧ n ≤ 2 * genus k F - 1 ∧ P.IsGap n :=
  P.mem_gapNumbersUpTo_iff n (2 * genus k F - 1)
theorem not_isGap_of_two_mul_genus_le (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (P : Place k F) {n : ℕ} (hn : 2 * genus k F ≤ n) :
    ¬ P.IsGap n := by
  rw [isGap_iff_not_isPoleNumber, not_not]
  exact P.exists_ord_eq_neg_and_forall_ne_ord_nonneg hF hex hn
theorem mem_weierstrassGaps_iff_isGap (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (P : Place k F) (n : ℕ) :
    n ∈ P.weierstrassGaps ↔ P.IsGap n := by
  rw [mem_weierstrassGaps_iff]
  refine ⟨fun h ↦ h.2.2, fun hgap ↦ ⟨?_, ?_, hgap⟩⟩
  · exact Nat.one_le_iff_ne_zero.mpr fun hn ↦ by
      subst n
      exact P.not_isGap_zero hgap
  · by_contra hn
    have hlarge : 2 * genus k F ≤ n := by omega
    exact P.not_isGap_of_two_mul_genus_le hF hex hlarge hgap
theorem card_weierstrassGaps (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : Place k F} (hP : P.degree = 1) :
    P.weierstrassGaps.card = genus k F := by
  have hcount := P.card_gapNumbersUpTo_add_dim hF hex hP (2 * genus k F - 1)
  have hdim := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
    hF hex (D := ((2 * genus k F - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) (by
      simp only [Divisor.degree_zsmul, Divisor.degree_ofPoint, hP, Nat.cast_one, mul_one]
      omega)
  simp only [weierstrassGaps, Divisor.degree_zsmul, Divisor.degree_ofPoint, hP, Nat.cast_one,
    mul_one] at hcount hdim ⊢
  omega
theorem one_mem_weierstrassGaps (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : Place k F} (hP : P.degree = 1)
    (hg : 0 < genus k F) : 1 ∈ P.weierstrassGaps := by
  by_contra hone
  have hnotgap : ¬ P.IsGap 1 := fun hgap ↦ hone ((P.mem_weierstrassGaps_iff_isGap
    hF hex 1).mpr hgap)
  have hpole : P.IsPoleNumber 1 :=
    not_not.mp (by simpa only [isGap_iff_not_isPoleNumber] using hnotgap)
  have hall : ∀ n : ℕ, P.IsPoleNumber n := by
    intro n
    induction n with
    | zero => exact P.isPoleNumber_zero
    | succ n ih => simpa [Nat.add_comm] using hpole.add ih
  have hempty : P.weierstrassGaps = ∅ := by
    ext n
    simp only [mem_weierstrassGaps_iff, Finset.notMem_empty, iff_false, not_and]
    intro _ _
    simpa only [isGap_iff_not_isPoleNumber, not_not] using hall n
  have hcard := P.card_weierstrassGaps hF hex hP
  rw [hempty, Finset.card_empty] at hcard
  omega
theorem isGap_iff_dim_sub_lt (hF : IsFunctionField k F) {W : Divisor k F} {g₀ : ℕ}
    (hW : W.IsRiemannRochDivisor g₀) {P : Place k F} (hP : P.degree = 1) {n : ℕ}
    (hn : 0 < n) :
    P.IsGap n ↔
      Divisor.dim (W - (n : ℤ) • WeilDivisor.ofPoint P) <
        Divisor.dim (W - ((n - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) := by
  have h₁ := Divisor.isRiemannRochDivisor_iff.mp hW ((n : ℤ) • WeilDivisor.ofPoint P)
  have h₂ := Divisor.isRiemannRochDivisor_iff.mp hW (((n - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P)
  simp only [Divisor.degree_zsmul, Divisor.degree_ofPoint, hP, Nat.cast_one, mul_one] at h₁ h₂
  have hmono :
      Divisor.dim (((n - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) ≤
        Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint P) :=
    Divisor.dim_mono hF (zsmul_le_zsmul_left
      (WeilDivisor.isEffective_iff_zero_le.mp (WeilDivisor.isEffective_ofPoint P)) (by omega))
  rw [P.isGap_iff_dim_eq hF hn]
  omega
theorem isGap_iff_exists_mem_riemannRochSpace_ord_eq (hF : IsFunctionField k F)
    {W : Divisor k F} {g₀ : ℕ} (hW : W.IsRiemannRochDivisor g₀) {P : Place k F}
    (hP : P.degree = 1) {n : ℕ} (hn : 0 < n) :
    P.IsGap n ↔ ∃ f ∈ riemannRochSpace W, f ≠ 0 ∧ P.ord f = n - 1 - W.coeff P := by
  set E : Divisor k F := W - ((n - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P with hE
  have hP0 : (0 : Divisor k F) ≤ WeilDivisor.ofPoint P :=
    WeilDivisor.isEffective_iff_zero_le.mp (WeilDivisor.isEffective_ofPoint P)
  have hsub : W - (n : ℤ) • WeilDivisor.ofPoint P = E - WeilDivisor.ofPoint P := by
    rw [hE, Nat.cast_sub hn, Nat.cast_one, sub_smul, one_smul]
    abel
  have hEP : E.coeff P = W.coeff P - (n - 1) := by
    simp only [hE, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_self, mul_one]
    omega
  have hEQ : ∀ Q, Q ≠ P → E.coeff Q = W.coeff Q := fun Q hQP ↦ by
    simp [hE, WeilDivisor.coeff_ofPoint_of_ne hQP]
  have hle : riemannRochSpace (E - WeilDivisor.ofPoint P) ≤ riemannRochSpace E :=
    riemannRochSpace_mono (sub_le_self _ hP0)
  have := finiteDimensional_riemannRochSpace hF E
  rw [P.isGap_iff_dim_sub_lt hF hW hP hn, hsub, Divisor.dim_def, Divisor.dim_def]
  constructor
  · intro hlt
    obtain ⟨f, hfE, hfnot⟩ :=
      IsConcreteLE.exists_of_lt (Submodule.lt_of_le_of_finrank_lt_finrank hle hlt)
    refine ⟨f, riemannRochSpace_mono (sub_le_self _ (zsmul_nonneg hP0 (by omega))) hfE, ?_, ?_⟩
    · rintro rfl
      exact hfnot (Submodule.zero_mem _)
    · rw [Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hfE hfnot, hEP]
      ring
  · rintro ⟨f, hfW, hf0, hford⟩
    have hfW' := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hfW
    have hfE : f ∈ riemannRochSpace E := by
      refine (mem_riemannRochSpace_iff_neg_le_ord hf0).mpr fun Q ↦ ?_
      rcases eq_or_ne Q P with rfl | hQP
      · rw [hEP, hford]
        omega
      · rw [hEQ Q hQP]
        exact hfW' Q
    have hfnot : f ∉ riemannRochSpace (E - WeilDivisor.ofPoint P) := fun h ↦ by
      have hPord := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp h P
      rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self, hEP, hford] at hPord
      omega
    exact Submodule.finrank_lt_finrank_of_lt
      (IsConcreteLE.lt_iff_le_and_exists.mpr ⟨hle, f, hfE, hfnot⟩)
theorem IsGap.isGap_sub {P : Place k F} {m n : ℕ} (hn : P.IsGap n) (hm : P.IsPoleNumber m)
    (hmn : m ≤ n) : P.IsGap (n - m) := fun h ↦
  hn (Nat.add_sub_of_le hmn ▸ hm.add h)
theorem IsGap.sub_one_le_two_mul_card_gapNumbersUpTo {P : Place k F} {n : ℕ} (hn : P.IsGap n) :
    n - 1 ≤ 2 * (P.gapNumbersUpTo (n - 1)).card := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (n - 1)) P.IsGap
  have hpoles : ((Finset.Icc 1 (n - 1)).filter fun m ↦ ¬ P.IsGap m).card ≤
      (P.gapNumbersUpTo (n - 1)).card := by
    refine Finset.card_le_card_of_injOn (n - ·) (fun m hm ↦ ?_) fun a ha b hb hab ↦ ?_
    · simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq, isGap_iff_not_isPoleNumber,
        not_not] at hm
      simp only [Finset.mem_coe, mem_gapNumbersUpTo_iff]
      exact ⟨by omega, by omega, hn.isGap_sub hm.2 (by omega)⟩
    · simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at ha hb
      simp only at hab
      omega
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hsplit
  have hgaps : (P.gapNumbersUpTo (n - 1)).card = ((Finset.Icc 1 (n - 1)).filter P.IsGap).card := by
    rw [gapNumbersUpTo]
  omega
private theorem gapNumbersUpTo_zero (P : Place k F) : P.gapNumbersUpTo 0 = ∅ := by
  ext m
  simp only [mem_gapNumbersUpTo_iff, Finset.notMem_empty, iff_false]
  omega
private theorem gapNumbersUpTo_succ_of_isGap {P : Place k F} {N : ℕ} (h : P.IsGap (N + 1)) :
    P.gapNumbersUpTo (N + 1) = insert (N + 1) (P.gapNumbersUpTo N) := by
  rw [gapNumbersUpTo, gapNumbersUpTo, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
    Finset.filter_insert]
  exact ite_eq_left h
private theorem gapNumbersUpTo_succ_of_not_isGap {P : Place k F} {N : ℕ}
    (h : ¬ P.IsGap (N + 1)) : P.gapNumbersUpTo (N + 1) = P.gapNumbersUpTo N := by
  rw [gapNumbersUpTo, gapNumbersUpTo, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
    Finset.filter_insert]
  exact ite_eq_right h
private theorem succ_notMem_gapNumbersUpTo (P : Place k F) (N : ℕ) :
    N + 1 ∉ P.gapNumbersUpTo N := by
  simp
private theorem card_gapNumbersUpTo_le (P : Place k F) (N : ℕ) :
    (P.gapNumbersUpTo N).card ≤ N := by
  classical
  simpa [gapNumbersUpTo] using Finset.card_filter_le (Finset.Icc 1 N) P.IsGap
private theorem choose_two_add_sum_gapNumbersUpTo_le (P : Place k F) {N M : ℕ} (hNM : N ≤ M) :
    ((P.gapNumbersUpTo M).card + 1).choose 2 + ∑ n ∈ P.gapNumbersUpTo N, n ≤
      ((P.gapNumbersUpTo N).card + 1).choose 2 + ∑ n ∈ P.gapNumbersUpTo M, n := by
  induction M, hNM using Nat.le_induction with
  | base => exact le_rfl
  | succ M hNM ih =>
    by_cases h : P.IsGap (M + 1)
    · have hM := card_gapNumbersUpTo_le P M
      rw [gapNumbersUpTo_succ_of_isGap h,
        Finset.card_insert_of_notMem (succ_notMem_gapNumbersUpTo P M),
        Finset.sum_insert (succ_notMem_gapNumbersUpTo P M),
        Nat.choose_succ_succ' ((P.gapNumbersUpTo M).card + 1) 1, Nat.choose_one_right]
      simp only [Nat.reduceAdd]
      omega
    · rwa [gapNumbersUpTo_succ_of_not_isGap h]
private theorem sq_add_sum_gapNumbersUpTo_le (P : Place k F) {N M : ℕ} (hNM : N ≤ M) :
    (P.gapNumbersUpTo N).card ^ 2 + ∑ n ∈ P.gapNumbersUpTo M, n ≤
      (P.gapNumbersUpTo M).card ^ 2 + ∑ n ∈ P.gapNumbersUpTo N, n := by
  induction M, hNM using Nat.le_induction with
  | base => exact le_rfl
  | succ M hNM ih =>
    by_cases h : P.IsGap (M + 1)
    · have hM := h.sub_one_le_two_mul_card_gapNumbersUpTo
      rw [Nat.add_sub_cancel] at hM
      rw [gapNumbersUpTo_succ_of_isGap h,
        Finset.card_insert_of_notMem (succ_notMem_gapNumbersUpTo P M),
        Finset.sum_insert (succ_notMem_gapNumbersUpTo P M), add_sq]
      omega
    · rwa [gapNumbersUpTo_succ_of_not_isGap h]
private theorem gapNumbersUpTo_eq_Icc_of_sum_eq (P : Place k F) (N : ℕ)
    (h : ∑ n ∈ P.gapNumbersUpTo N, n = ((P.gapNumbersUpTo N).card + 1).choose 2) :
    P.gapNumbersUpTo N = Finset.Icc 1 (P.gapNumbersUpTo N).card := by
  induction N with
  | zero => simp [gapNumbersUpTo_zero]
  | succ N ih =>
    by_cases hN : P.IsGap (N + 1)
    · have hlow := choose_two_add_sum_gapNumbersUpTo_le P (Nat.zero_le N)
      have hle := card_gapNumbersUpTo_le P N
      simp [gapNumbersUpTo_zero] at hlow
      rw [gapNumbersUpTo_succ_of_isGap hN,
        Finset.card_insert_of_notMem (succ_notMem_gapNumbersUpTo P N),
        Finset.sum_insert (succ_notMem_gapNumbersUpTo P N),
        Nat.choose_succ_succ' ((P.gapNumbersUpTo N).card + 1) 1, Nat.choose_one_right] at h
      simp only [Nat.reduceAdd] at h
      rw [gapNumbersUpTo_succ_of_isGap hN,
        Finset.card_insert_of_notMem (succ_notMem_gapNumbersUpTo P N)]
      have hc : (P.gapNumbersUpTo N).card = N := by omega
      rw [ih (by omega), hc, Nat.card_Icc, Nat.add_sub_cancel]
      ext m
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    · rw [gapNumbersUpTo_succ_of_not_isGap hN] at h ⊢
      exact ih h
def weierstrassWeight (P : Place k F) : ℕ :=
  ∑ n ∈ P.weierstrassGaps, n - (P.weierstrassGaps.card + 1).choose 2
theorem weierstrassWeight_add_card_add_one_choose_two (P : Place k F) :
    P.weierstrassWeight + (P.weierstrassGaps.card + 1).choose 2 = ∑ n ∈ P.weierstrassGaps, n := by
  have h := choose_two_add_sum_gapNumbersUpTo_le P (Nat.zero_le (2 * genus k F - 1))
  simp only [gapNumbersUpTo_zero, Finset.card_empty, Finset.sum_empty] at h
  exact Nat.sub_add_cancel (by simpa [weierstrassGaps] using h)
private theorem weierstrassWeight_add_sq (P : Place k F) :
    P.weierstrassWeight + P.weierstrassGaps.card ^ 2 =
      P.weierstrassGaps.card.choose 2 + ∑ n ∈ P.weierstrassGaps, n := by
  have hsq : ∀ c : ℕ, (c + 1).choose 2 + c.choose 2 = c ^ 2 := fun c ↦ by
    induction c with
    | zero => rfl
    | succ c ih =>
      rw [Nat.choose_succ_succ' (c + 1) 1, Nat.choose_succ_succ' c 1, Nat.choose_one_right,
        Nat.choose_one_right] at *
      nlinarith [ih]
  rw [← P.weierstrassWeight_add_card_add_one_choose_two, ← hsq]
  ring
private theorem sum_weierstrassGaps_le_sq (P : Place k F) :
    ∑ n ∈ P.weierstrassGaps, n ≤ P.weierstrassGaps.card ^ 2 := by
  simpa [gapNumbersUpTo_zero, weierstrassGaps] using
    sq_add_sum_gapNumbersUpTo_le P (Nat.zero_le (2 * genus k F - 1))
theorem weierstrassWeight_le_card_choose_two (P : Place k F) :
    P.weierstrassWeight ≤ P.weierstrassGaps.card.choose 2 := by
  have := P.weierstrassWeight_add_sq
  have := P.sum_weierstrassGaps_le_sq
  omega
theorem weierstrassWeight_le_genus_choose_two (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : Place k F} (hP : P.degree = 1) :
    P.weierstrassWeight ≤ (genus k F).choose 2 :=
  P.card_weierstrassGaps hF hex hP ▸ P.weierstrassWeight_le_card_choose_two
theorem weierstrassWeight_eq_zero_iff_card (P : Place k F) :
    P.weierstrassWeight = 0 ↔ P.weierstrassGaps = Finset.Icc 1 P.weierstrassGaps.card := by
  have hadd := P.weierstrassWeight_add_card_add_one_choose_two
  constructor
  · intro hw
    exact P.gapNumbersUpTo_eq_Icc_of_sum_eq (2 * genus k F - 1) (by rw [← weierstrassGaps]; omega)
  · intro hgaps
    rw [hgaps, Nat.card_Icc, Nat.add_sub_cancel] at hadd
    have hsum := Nat.sum_Icc_choose P.weierstrassGaps.card 1
    simp only [Nat.choose_one_right, Nat.reduceAdd] at hsum
    omega
theorem weierstrassWeight_eq_zero_iff (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : Place k F} (hP : P.degree = 1) :
    P.weierstrassWeight = 0 ↔ P.weierstrassGaps = Finset.Icc 1 (genus k F) := by
  rw [weierstrassWeight_eq_zero_iff_card, P.card_weierstrassGaps hF hex hP]
theorem weierstrassGaps_eq_image_range_of_isPoleNumber_two (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : Place k F} (hP : P.degree = 1)
    (h2 : P.IsPoleNumber 2) :
    P.weierstrassGaps = (Finset.range (genus k F)).image fun i ↦ 2 * i + 1 := by
  have heven : ∀ j : ℕ, P.IsPoleNumber (2 * j) := by
    intro j
    induction j with
    | zero => exact P.isPoleNumber_zero
    | succ j ih => simpa [mul_add, add_comm] using h2.add ih
  refine Finset.eq_of_subset_of_card_le (fun n hn ↦ ?_) ?_
  ·
    rw [P.mem_weierstrassGaps_iff] at hn
    obtain ⟨hn1, hn2, hgap⟩ := hn
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact absurd (heven i) ((P.isGap_iff_not_isPoleNumber _).mp hgap)
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  · rw [card_weierstrassGaps hF hex hP, Finset.card_image_of_injective _
      (fun a b h ↦ by simpa using h), Finset.card_range]
theorem weierstrassWeight_eq_genus_choose_two_iff (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : Place k F} (hP : P.degree = 1) :
    P.weierstrassWeight = (genus k F).choose 2 ↔ P.IsPoleNumber 2 := by
  have hsq := P.weierstrassWeight_add_sq
  rw [P.card_weierstrassGaps hF hex hP] at hsq
  constructor
  ·
    intro hw
    by_contra h2
    have h1 : P.IsGap 1 := fun h1 ↦ h2 (h1.add h1)
    have hmem := (P.mem_weierstrassGaps_iff_isGap hF hex 2).mpr h2
    have hle : 2 ≤ 2 * genus k F - 1 := ((P.mem_weierstrassGaps_iff 2).mp hmem).2.1
    have hmono := sq_add_sum_gapNumbersUpTo_le P hle
    rw [← weierstrassGaps, P.card_weierstrassGaps hF hex hP,
      gapNumbersUpTo_succ_of_isGap (N := 1) h2, gapNumbersUpTo_succ_of_isGap (N := 0) h1,
      gapNumbersUpTo_zero] at hmono
    simp at hmono
    omega
  · intro h2
    rw [weierstrassGaps_eq_image_range_of_isPoleNumber_two hF hex hP h2,
      Finset.sum_image fun a _ b _ h ↦ by simpa using h] at hsq
    have hodd : ∀ c : ℕ, ∑ i ∈ Finset.range c, (2 * i + 1) = c ^ 2 := fun c ↦ by
      induction c with
      | zero => rfl
      | succ c ih => rw [Finset.sum_range_succ, ih]; ring
    rw [hodd] at hsq
    omega
end Place
end TauCeti
end
end
end

-- TauCeti.FieldTheory.FunctionField.Consequences.PointSeparation
section
section
namespace TauCeti
open AlgebraicGeometry
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
theorem Divisor.dim_ofPoint_eq_one_of_genus_pos (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 0 < genus k F) {P : Place k F}
    (hP : P.degree = 1) : Divisor.dim (WeilDivisor.ofPoint P : Divisor k F) = 1 := by
  have hgap := (P.mem_weierstrassGaps_iff_isGap hF hex 1).mp
    (P.one_mem_weierstrassGaps hF hex hP hg)
  have hdim := (P.isGap_iff_dim_eq hF (by norm_num : 0 < (1 : ℕ))).mp hgap
  simpa [Divisor.dim_zero_of_isIntegrallyClosedIn hF hex] using hdim
theorem Place.eq_of_linearlyEquivalent_ofPoint_of_genus_pos (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 0 < genus k F) {P Q : Place k F} (hP : P.degree = 1)
    (h : (Place.orderSystem hF).LinearlyEquivalent
      (WeilDivisor.ofPoint P) (WeilDivisor.ofPoint Q)) : P = Q := by
  exact WeilDivisor.ofPoint_injective (Divisor.eq_of_linearlyEquivalent_of_dim_eq_one hF
    (WeilDivisor.isEffective_iff_zero_le.mp (WeilDivisor.isEffective_ofPoint P))
    (WeilDivisor.isEffective_iff_zero_le.mp (WeilDivisor.isEffective_ofPoint Q))
    (Divisor.dim_ofPoint_eq_one_of_genus_pos hF hex hg hP) h)
namespace Place
variable {P₀ : Place k F}
theorem eq_of_divisorClass_pointDifference_eq (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 0 < genus k F) {P Q : Place k F} (hP : P.degree = 1)
    (h : (Place.orderSystem hF).divisorClass (WeilDivisor.pointDifference P P₀) =
      (Place.orderSystem hF).divisorClass (WeilDivisor.pointDifference Q P₀)) :
    P = Q := by
  apply eq_of_linearlyEquivalent_ofPoint_of_genus_pos hF hex hg hP
  apply ((Place.orderSystem hF).divisorClass_eq_iff).mp
  simpa [WeilDivisor.pointDifference] using h
end Place
end TauCeti
end
end
