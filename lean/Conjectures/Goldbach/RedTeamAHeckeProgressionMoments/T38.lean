import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T37

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.FieldTheory.FunctionField.Frobenius
section
section
noncomputable section
open Module KaehlerDifferential
open scoped IntermediateField WithZero
namespace TauCeti
universe u v
variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
namespace IsFunctionField
theorem finrank_fieldRange_frobenius [PerfectField k] (hF : TauCeti.IsFunctionField k F)
    (p : ℕ) [ExpChar F p] :
    Module.finrank (frobenius F p).fieldRange F = p := by
  let _ : ExpChar k p := (algebraMap k F).expChar (algebraMap k F).injective p
  obtain ⟨y, hy⟩ := hF.exists_transcendental
  have hA : k⟮y⟯.toSubfield.map (frobenius F p) = k⟮y ^ p⟯.toSubfield := by
    apply le_antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rw [IntermediateField.mem_toSubfield, frobenius_def]
      induction hz using IntermediateField.adjoin_induction with
      | mem z hz =>
        rw [Set.mem_singleton_iff.mp hz]
        exact IntermediateField.mem_adjoin_simple_self k (y ^ p)
      | algebraMap c =>
        rw [← map_pow]
        exact IntermediateField.algebraMap_mem _ _
      | add a b _ _ ha hb =>
        rw [add_pow_expChar]
        exact IntermediateField.add_mem _ ha hb
      | inv a _ ha =>
        rw [inv_pow]
        exact IntermediateField.inv_mem _ ha
      | mul a b _ _ ha hb =>
        rw [mul_pow]
        exact IntermediateField.mul_mem _ ha hb
    · intro z hz
      induction hz using IntermediateField.adjoin_induction with
      | mem z hz =>
        rw [Set.mem_singleton_iff.mp hz]
        exact ⟨y, IntermediateField.mem_adjoin_simple_self k y, rfl⟩
      | algebraMap c =>
        obtain ⟨d, hd⟩ := surjective_frobenius k p c
        exact ⟨algebraMap k F d, IntermediateField.algebraMap_mem _ _, by
          rw [← RingHom.map_frobenius, hd]⟩
      | add a b _ _ ha hb => exact Subfield.add_mem _ ha hb
      | inv a _ ha => exact Subfield.inv_mem _ ha
      | mul a b _ _ ha hb => exact Subfield.mul_mem _ ha hb
  have hAB : k⟮y⟯.toSubfield.map (frobenius F p) ≤ k⟮y⟯.toSubfield := by
    rintro _ ⟨z, hz, rfl⟩
    simpa [frobenius_def] using k⟮y⟯.toSubfield.pow_mem hz p
  have hAC : k⟮y⟯.toSubfield.map (frobenius F p) ≤ (frobenius F p).fieldRange := by
    rw [RingHom.fieldRange_eq_map]
    rintro _ ⟨z, _, rfl⟩
    exact ⟨z, trivial, rfl⟩
  have hrelAB : Subfield.relfinrank (k⟮y⟯.toSubfield.map (frobenius F p)) k⟮y⟯.toSubfield = p := by
    rw [hA]
    exact hy.relfinrank_adjoin_pow_adjoin p
  have hrelAC : Subfield.relfinrank (k⟮y⟯.toSubfield.map (frobenius F p))
      (frobenius F p).fieldRange = Subfield.relfinrank k⟮y⟯.toSubfield ⊤ := by
    rw [RingHom.fieldRange_eq_map]
    exact Subfield.relfinrank_map_map k⟮y⟯.toSubfield ⊤ (frobenius F p)
  let _ : FiniteDimensional k⟮y⟯ F := hF.finiteDimensional_adjoin hy
  have hn : Subfield.relfinrank k⟮y⟯.toSubfield ⊤ ≠ 0 := by
    rw [Subfield.relfinrank_top_right]
    exact Module.finrank_pos.ne'
  have hABF := Subfield.relfinrank_mul_finrank_top hAB
  have hACF := Subfield.relfinrank_mul_finrank_top hAC
  rw [hrelAB] at hABF
  rw [← Subfield.relfinrank_top_right] at hABF
  rw [hrelAC] at hACF
  apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_ne_zero hn)
  calc
    Subfield.relfinrank k⟮y⟯.toSubfield ⊤ * Module.finrank (frobenius F p).fieldRange F =
        Module.finrank (k⟮y⟯.toSubfield.map (frobenius F p)) F := hACF
    _ = p * Subfield.relfinrank k⟮y⟯.toSubfield ⊤ := hABF.symm
    _ = Subfield.relfinrank k⟮y⟯.toSubfield ⊤ * p := Nat.mul_comm _ _
theorem D_eq_zero_iff_mem_fieldRange_frobenius [PerfectField k]
    (hF : TauCeti.IsFunctionField k F) (p : ℕ) [ExpChar F p] [Fact p.Prime] (x : F) :
    D k F x = 0 ↔ x ∈ (frobenius F p).fieldRange := by
  let _ : ExpChar k p := (algebraMap k F).expChar (algebraMap k F).injective p
  let _ : CharP F p := by
    cases (inferInstance : ExpChar F p) with
    | zero => exact (Nat.not_prime_one Fact.out).elim
    | prime _ => infer_instance
  have hk : ∀ c : k, algebraMap k F c ∈ (frobenius F p).fieldRange := by
    intro c
    obtain ⟨d, hd⟩ := surjective_frobenius k p c
    exact ⟨algebraMap k F d, by rw [← RingHom.map_frobenius, hd]⟩
  let C : IntermediateField k F := (frobenius F p).fieldRange.toIntermediateField hk
  have hmemC (z : F) : z ∈ C ↔ z ∈ (frobenius F p).fieldRange := Iff.rfl
  let Z : Subfield F :=
    { carrier := {z | D k F z = 0}
      zero_mem' := by simp
      one_mem' := by simp, add_mem' := by
        intro a b ha hb
        simpa using congrArg₂ (· + ·) ha hb
      neg_mem' := by
        intro a ha
        simpa using congrArg Neg.neg ha
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      inv_mem' := by
        intro a ha
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [Derivation.leibniz_inv, ha, smul_zero] }
  have hkZ : ∀ c : k, algebraMap k F c ∈ Z := fun c ↦ by simp [Z]
  let K : IntermediateField k F := Z.toIntermediateField hkZ
  have hmemK (z : F) : z ∈ K ↔ D k F z = 0 := Iff.rfl
  have hCK : C ≤ K := by
    intro z hz
    obtain ⟨a, rfl⟩ := (hmemC z).mp hz
    rw [hmemK, frobenius_def, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F,
      CharP.cast_eq_zero, zero_smul]
  have hK_ne_top : K ≠ ⊤ := by
    obtain ⟨y, hy, hsep⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
    let _ := hsep
    intro hK
    have hyK : y ∈ K := hK.symm ▸ IntermediateField.mem_top
    exact D_ne_zero_of_separating hy ((hmemK y).mp hyK)
  have hdeg : Module.finrank C F = p := hF.finrank_fieldRange_frobenius p
  have hdiv : IntermediateField.relfinrank C K ∣ p := by
    rw [← hdeg]
    exact IntermediateField.relfinrank_dvd_finrank_top_of_le hCK
  have hrel : IntermediateField.relfinrank C K = 1 := by
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdiv with h | h
    · exact h
    · exfalso
      have htower := IntermediateField.relfinrank_mul_finrank_top hCK
      rw [h, hdeg] at htower
      have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
      have hfin : Module.finrank K F = 1 := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp0)
        simpa using htower
      exact hK_ne_top (IntermediateField.finrank_eq_one_iff_eq_top.mp hfin)
  have hKC : K ≤ C := IntermediateField.relfinrank_eq_one_iff.mp hrel
  exact ⟨fun h ↦ (hmemC x).mp (hKC ((hmemK x).mpr h)), fun h ↦ (hmemK x).mp (hCK ((hmemC x).mpr h))⟩
theorem isSeparable_adjoin_iff_notMem_fieldRange_frobenius [PerfectField k]
    (hF : TauCeti.IsFunctionField k F) (p : ℕ) [ExpChar F p] [Fact p.Prime] (x : F) :
    Algebra.IsSeparable k⟮x⟯ F ↔ x ∉ (frobenius F p).fieldRange := by
  rw [hF.isSeparable_adjoin_iff_D_ne_zero, ne_eq, hF.D_eq_zero_iff_mem_fieldRange_frobenius p x]
theorem transcendental_and_isSeparable_adjoin_of_notMem_fieldRange_frobenius [PerfectField k]
    (hF : TauCeti.IsFunctionField k F) (p : ℕ) [ExpChar F p] [Fact p.Prime] {x : F}
    (hx : x ∉ (frobenius F p).fieldRange) :
    Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F := by
  have hDx : D k F x ≠ 0 := fun h ↦ hx ((hF.D_eq_zero_iff_mem_fieldRange_frobenius p x).mp h)
  exact ⟨transcendental_of_D_ne_zero hDx, hF.isSeparable_adjoin_iff_D_ne_zero.mpr hDx⟩
theorem exists_pow_eq_and_adjoin_eq_top_of_finrank_prime_of_not_isSeparable [PerfectField k]
    (hF : TauCeti.IsFunctionField k F) (p : ℕ) [ExpChar F p] {x : F} (hx : Transcendental k x)
    (hprime : (Module.finrank k⟮x⟯ F).Prime) (hsep : ¬ Algebra.IsSeparable k⟮x⟯ F) :
    ∃ y : F, y ^ p = x ∧ k⟮y⟯ = ⊤ := by
  have : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  cases (inferInstance : ExpChar F p) with
  | zero => exact (hsep inferInstance).elim
  | prime hp =>
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨y, rfl⟩ : x ∈ (frobenius F p).fieldRange :=
      not_not.mp ((hF.isSeparable_adjoin_iff_notMem_fieldRange_frobenius p x).not.mp hsep)
    rw [frobenius_def] at hx hprime ⊢
    have hy : Transcendental k y := fun h ↦ hx (h.isIntegral.pow p).isAlgebraic
    have hle : k⟮y ^ p⟯ ≤ k⟮y⟯ := IntermediateField.adjoin_simple_le_iff.mpr
      (pow_mem (IntermediateField.mem_adjoin_simple_self k y) p)
    rw [← IntermediateField.relfinrank_mul_finrank_top hle, hy.relfinrank_adjoin_pow_adjoin p,
      Nat.prime_mul_iff] at hprime
    refine ⟨y, rfl, IntermediateField.finrank_eq_one_iff_eq_top.mp ?_⟩
    rcases hprime with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · exact (hp.ne_one h).elim
theorem transcendental_and_isSeparable_adjoin_of_not_dvd_ord [PerfectField k]
    (hF : TauCeti.IsFunctionField k F) (v : Valuation F ℤᵐ⁰) (p : ℕ)
    [ExpChar F p] {x : F} (hx : ¬ (p : ℤ) ∣ v.ord x) :
    Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F := by
  cases (inferInstance : ExpChar F p) with
  | zero => exact (hx (one_dvd _)).elim
  | prime hp =>
    let _ : Fact p.Prime := ⟨hp⟩
    have hnotmem : x ∉ (frobenius F p).fieldRange := by
      rw [← iterateFrobenius_one (R := F) p]
      apply v.not_mem_fieldRange_iterateFrobenius_of_not_natCast_pow_dvd_ord p 1
      simpa using hx
    exact hF.transcendental_and_isSeparable_adjoin_of_notMem_fieldRange_frobenius p hnotmem
end IsFunctionField
namespace Place
theorem transcendental_and_isSeparable_adjoin_of_not_dvd_ord [PerfectField k]
    (hF : TauCeti.IsFunctionField k F) (P : Place k F) {x : F}
    (hx : ¬ (ringChar F : ℤ) ∣ P.ord x) :
    Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F := by
  by_cases h0 : ringChar F = 0
  ·
    have : CharP F 0 := ringChar.of_eq h0
    have : CharZero F := CharP.charP_to_charZero F
    have htr : Transcendental k x := P.transcendental_of_ord_ne_zero fun h ↦ hx (by simp [h])
    have : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin htr
    exact ⟨htr, inferInstance⟩
  · have : CharP F (ringChar F) := ringChar.charP F
    have : ExpChar F (ringChar F) := .prime (CharP.char_prime_of_ne_zero F h0)
    exact hF.transcendental_and_isSeparable_adjoin_of_not_dvd_ord P.valuation (ringChar F)
      (by rwa [Valuation.ord_def, ← P.ord_def])
theorem transcendental_and_isSeparable_adjoin_of_ord_eq_one [PerfectField k]
    (hF : TauCeti.IsFunctionField k F) (P : Place k F) {t : F} (ht : P.ord t = 1) :
    Transcendental k t ∧ Algebra.IsSeparable k⟮t⟯ F :=
  P.transcendental_and_isSeparable_adjoin_of_not_dvd_ord hF <| by
    rw [ht, ← Nat.cast_one, Int.natCast_dvd_natCast, Nat.dvd_one]
    exact CharP.ringChar_ne_one
end Place
end TauCeti
end
end
end

-- TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Congr
section
section
namespace TauCeti
namespace AlgebraicGeometry
namespace WeilDivisor
variable {X Y : Type*}
namespace OrderSystem
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] {S : OrderSystem X G}
  {T : OrderSystem Y H} (e : X ≃ Y) (φ : G ≃+ H)
  (h : ∀ g, Finsupp.domCongr e (S.principalDivisor g) = T.principalDivisor (φ g))
include h in
lemma map_domCongr_principalSubgroup :
    S.principalSubgroup.map (Finsupp.domCongr e : WeilDivisor X ≃+ WeilDivisor Y).toAddMonoidHom =
      T.principalSubgroup := by
  ext D
  simp only [AddSubgroup.mem_map, mem_principalSubgroup, AddEquiv.coe_toAddMonoidHom]
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨φ g, (h g).symm⟩
  · rintro ⟨g, rfl⟩
    exact ⟨_, ⟨φ.symm g, rfl⟩, by rw [h, φ.apply_symm_apply]⟩
noncomputable def classGroupCongr : S.ClassGroup ≃+ T.ClassGroup :=
  QuotientAddGroup.congr _ _ (Finsupp.domCongr e) (map_domCongr_principalSubgroup e φ h)
@[simp]
lemma classGroupCongr_divisorClass (D : WeilDivisor X) :
    classGroupCongr e φ h (S.divisorClass D) = T.divisorClass (Finsupp.domCongr e D) := by
  rw [divisorClass_eq_mk', divisorClass_eq_mk']
  rfl
@[simp]
lemma classGroupCongr_symm_divisorClass (D : WeilDivisor Y) :
    (classGroupCongr e φ h).symm (T.divisorClass D) =
      S.divisorClass ((Finsupp.domCongr e).symm D) := by
  rw [divisorClass_eq_mk', divisorClass_eq_mk']
  rfl
variable {v : X → ℤ} {w : Y → ℤ} (hv : S.IsWeightedDegreeZero v) (hw : T.IsWeightedDegreeZero w)
  (hvw : ∀ x, w (e x) = v x)
include hvw in
lemma weightedDegreeClass_classGroupCongr (c : S.ClassGroup) :
    weightedDegreeClass w hw (classGroupCongr e φ h c) = weightedDegreeClass v hv c := by
  obtain ⟨D, rfl⟩ := S.divisorClass_surjective c
  rw [classGroupCongr_divisorClass, weightedDegreeClass_divisorClass,
    weightedDegreeClass_divisorClass, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
    ← pushforward_apply, weightedDegree_pushforward]
  exact congrArg (weightedDegree · D) (funext hvw)
include hvw in
lemma map_picZero_classGroupCongr :
    (picZero v hv).map (classGroupCongr e φ h).toAddMonoidHom = picZero w hw := by
  ext c
  rw [AddSubgroup.mem_map_equiv, mem_picZero, mem_picZero, ← weightedDegreeClass_classGroupCongr
    e φ h hv hw hvw, AddEquiv.apply_symm_apply]
noncomputable def picZeroCongr : picZero v hv ≃+ picZero w hw :=
  ((classGroupCongr e φ h).addSubgroupMap _).trans
    (AddEquiv.addSubgroupCongr (map_picZero_classGroupCongr e φ h hv hw hvw))
@[simp]
lemma coe_picZeroCongr_apply (c : picZero v hv) :
    (picZeroCongr e φ h hv hw hvw c : T.ClassGroup) = classGroupCongr e φ h c := by
  rw [picZeroCongr, AddEquiv.trans_apply]
  exact (AddEquiv.addSubgroupCongr_apply _ _).trans (AddEquiv.coe_addSubgroupMap_apply _ _ c)
@[simp]
lemma coe_picZeroCongr_symm_apply (c : picZero w hw) :
    ((picZeroCongr e φ h hv hw hvw).symm c : S.ClassGroup) = (classGroupCongr e φ h).symm c := by
  rw [picZeroCongr, AddEquiv.symm_trans_apply, AddEquiv.addSubgroupMap_symm_apply,
    AddSubgroup.coe_mk]
  exact congrArg _ (AddEquiv.addSubgroupCongr_symm_apply _ c)
end OrderSystem
end WeilDivisor
end AlgebraicGeometry
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Divisor.Equiv
section
section
namespace TauCeti
namespace Divisor
open AlgebraicGeometry
variable {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
  [Algebra k F] [Algebra k' F']
variable (σ : k ≃+* k') (τ : F ≃+* F')
  (h : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c))
  (hF : IsFunctionField k F) (hF' : IsFunctionField k' F')
@[simp]
theorem degree_domCongr_equivOfRingEquiv (D : Divisor k F) :
    degree (Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) D) = degree D := by
  rw [degree_apply, degree_apply, Finsupp.domCongr_apply, Finsupp.sum_equivMapDomain]
  simp only [Place.degree_equivOfRingEquiv]
@[simp]
theorem domCongr_equivOfRingEquiv_principal (z : Fˣ) :
    Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) (principal hF z) =
      principal hF' (Units.map (τ : F →* F') z) := by
  refine WeilDivisor.ext fun Q ↦ ?_
  obtain ⟨P, rfl⟩ := (Place.equivOfRingEquiv σ τ h).surjective Q
  simp only [WeilDivisor.coeff, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    Equiv.symm_apply_apply]
  rw [← WeilDivisor.coeff, ← WeilDivisor.coeff, coeff_principal, coeff_principal,
    Place.ord_equivOfRingEquiv, Units.coe_map, MonoidHom.coe_ofClass, RingEquiv.symm_apply_apply]
private theorem domCongr_equivOfRingEquiv_principalDivisor (z : Additive Fˣ) :
    Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) ((Place.orderSystem hF).principalDivisor z) =
      (Place.orderSystem hF').principalDivisor
        ((Units.mapEquiv (τ : F ≃* F')).toAdditive z) := by
  rw [principalDivisor_eq, principalDivisor_eq, domCongr_equivOfRingEquiv_principal σ τ h hF hF']
  exact congrArg _ (Units.ext (by simp))
noncomputable def classGroupEquivOfRingEquiv :
    (Place.orderSystem hF).ClassGroup ≃+ (Place.orderSystem hF').ClassGroup :=
  WeilDivisor.OrderSystem.classGroupCongr (Place.equivOfRingEquiv σ τ h)
    (Units.mapEquiv (τ : F ≃* F')).toAdditive
    (domCongr_equivOfRingEquiv_principalDivisor σ τ h hF hF')
@[simp]
theorem classGroupEquivOfRingEquiv_divisorClass (D : Divisor k F) :
    classGroupEquivOfRingEquiv σ τ h hF hF' ((Place.orderSystem hF).divisorClass D) =
      (Place.orderSystem hF').divisorClass (Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) D) :=
  WeilDivisor.OrderSystem.classGroupCongr_divisorClass _ _ _ D
@[simp]
theorem classGroupEquivOfRingEquiv_symm_divisorClass (D : Divisor k' F') :
    (classGroupEquivOfRingEquiv σ τ h hF hF').symm ((Place.orderSystem hF').divisorClass D) =
      (Place.orderSystem hF).divisorClass
        (Finsupp.domCongr (Place.equivOfRingEquiv σ τ h).symm D) :=
  WeilDivisor.OrderSystem.classGroupCongr_symm_divisorClass _ _ _ D
@[simp]
theorem degreeClass_classGroupEquivOfRingEquiv (c : (Place.orderSystem hF).ClassGroup) :
    degreeClass hF' (classGroupEquivOfRingEquiv σ τ h hF hF' c) = degreeClass hF c := by
  obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
  rw [classGroupEquivOfRingEquiv_divisorClass, degreeClass_divisorClass, degreeClass_divisorClass,
    degree_domCongr_equivOfRingEquiv]
noncomputable def degreeZeroClassGroupEquivOfRingEquiv :
    (degreeClass hF).ker ≃+ (degreeClass hF').ker :=
  (AddEquiv.addSubgroupCongr (ker_degreeClass_eq_picZero hF)).trans <|
    (WeilDivisor.OrderSystem.picZeroCongr (Place.equivOfRingEquiv σ τ h)
      (Units.mapEquiv (τ : F ≃* F')).toAdditive
      (domCongr_equivOfRingEquiv_principalDivisor σ τ h hF hF') _ _
      (fun P ↦ by rw [Place.degree_equivOfRingEquiv])).trans
    (AddEquiv.addSubgroupCongr (ker_degreeClass_eq_picZero hF').symm)
@[simp]
theorem coe_degreeZeroClassGroupEquivOfRingEquiv_apply (c : (degreeClass hF).ker) :
    (degreeZeroClassGroupEquivOfRingEquiv σ τ h hF hF' c : (Place.orderSystem hF').ClassGroup) =
      classGroupEquivOfRingEquiv σ τ h hF hF' c :=
  WeilDivisor.OrderSystem.coe_picZeroCongr_apply _ _ _ _ _ (fun P ↦ by rw [Place.degree_equivOfRingEquiv]) _
@[simp]
theorem coe_degreeZeroClassGroupEquivOfRingEquiv_symm_apply (c : (degreeClass hF').ker) :
    ((degreeZeroClassGroupEquivOfRingEquiv σ τ h hF hF').symm c :
        (Place.orderSystem hF).ClassGroup) =
      (classGroupEquivOfRingEquiv σ τ h hF hF').symm c :=
  WeilDivisor.OrderSystem.coe_picZeroCongr_symm_apply _ _ _ _ _ (fun P ↦ by rw [Place.degree_equivOfRingEquiv]) _
end Divisor
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
section
section
namespace TauCeti
noncomputable local instance instOf_ringequivAt910L2 {R0 S0 : Type*} [Semiring R0] [Semiring S0]
    (e0 : R0 ≃+* S0) : RingHomInvPair (↑e0 : R0 →+* S0) ↑e0.symm :=
  RingHomInvPair.of_ringEquiv e0
noncomputable local instance instOf_ringequiv_symmAt910L2 {R0 S0 : Type*} [Semiring R0] [Semiring S0]
    (e0 : R0 ≃+* S0) : RingHomInvPair (↑e0.symm : S0 →+* R0) ↑e0 :=
  RingHomInvPair.of_ringEquiv_symm e0
variable {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
  [Algebra k F] [Algebra k' F']
variable (σ : k ≃+* k') (τ : F ≃+* F')
  (h : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c))
@[simp]
theorem mem_riemannRochSpace_domCongr_equivOfRingEquiv_iff (D : Divisor k F) (z : F) :
    τ z ∈ riemannRochSpace (Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) D) ↔
      z ∈ riemannRochSpace D := by
  simp only [mem_riemannRochSpace_iff, AlgebraicGeometry.WeilDivisor.coeff,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  constructor
  · intro hz P
    simpa only [Place.valuation_equivOfRingEquiv, RingEquiv.symm_apply_apply,
      Equiv.symm_apply_apply] using hz (Place.equivOfRingEquiv σ τ h P)
  · intro hz Q
    obtain ⟨P, rfl⟩ := (Place.equivOfRingEquiv σ τ h).surjective Q
    simpa only [Place.valuation_equivOfRingEquiv, RingEquiv.symm_apply_apply,
      Equiv.symm_apply_apply] using hz P
noncomputable def riemannRochSpaceEquivOfRingEquiv (D : Divisor k F) :
    riemannRochSpace D ≃ₛₗ[(σ : k →+* k')]
      riemannRochSpace (Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) D) where
  toFun z := ⟨τ z, (mem_riemannRochSpace_domCongr_equivOfRingEquiv_iff σ τ h D z).mpr z.2⟩
  invFun z := ⟨τ.symm z,
    (mem_riemannRochSpace_domCongr_equivOfRingEquiv_iff σ τ h D (τ.symm z)).mp (by
      simpa only [RingEquiv.apply_symm_apply] using z.2)⟩
  left_inv z := Subtype.ext (τ.symm_apply_apply z)
  right_inv z := Subtype.ext (τ.apply_symm_apply z)
  map_add' z w := Subtype.ext (map_add τ (z : F) (w : F))
  map_smul' c z := Subtype.ext (by
    simp only [Submodule.coe_smul, Algebra.smul_def, map_mul, h, RingEquiv.coe_toRingHom])
@[simp]
theorem riemannRochSpaceEquivOfRingEquiv_apply (D : Divisor k F) (z : riemannRochSpace D) :
    (riemannRochSpaceEquivOfRingEquiv σ τ h D z : F') = τ (z : F) := (rfl)
@[simp]
theorem riemannRochSpaceEquivOfRingEquiv_symm_apply (D : Divisor k F)
    (z : riemannRochSpace (Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) D)) :
    ((riemannRochSpaceEquivOfRingEquiv σ τ h D).symm z : F) = τ.symm (z : F') := (rfl)
@[simp]
theorem Divisor.dim_domCongr_equivOfRingEquiv (D : Divisor k F) :
    dim (Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) D) = dim D := by
  rw [dim_def, dim_def]
  have he := riemannRochSpaceEquivOfRingEquiv σ τ h D
  have hr := lift_rank_eq_of_equiv_equiv σ he.toAddEquiv σ.bijective he.map_smulₛₗ
  simpa only [Module.finrank, Cardinal.toNat_lift] using
    (congrArg Cardinal.toNat hr).symm
include σ τ h in
theorem genus_eq_of_ringEquiv : genus k' F' = genus k F := by
  rw [genus_def, genus_def]
  congr 1
  apply Set.ext
  intro n
  constructor
  · rintro ⟨D', rfl⟩
    obtain ⟨D, rfl⟩ := (Finsupp.domCongr (Place.equivOfRingEquiv σ τ h)).surjective D'
    exact ⟨D, by simp only [Divisor.degree_domCongr_equivOfRingEquiv,
      Divisor.dim_domCongr_equivOfRingEquiv]⟩
  · rintro ⟨D, rfl⟩
    exact ⟨Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) D, by
      simp only [Divisor.degree_domCongr_equivOfRingEquiv,
        Divisor.dim_domCongr_equivOfRingEquiv]⟩
@[simp]
theorem Divisor.indexOfSpecialty_domCongr_equivOfRingEquiv (D : Divisor k F) :
    Divisor.indexOfSpecialty (Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) D) =
      Divisor.indexOfSpecialty D := by
  rw [Divisor.indexOfSpecialty_def, Divisor.indexOfSpecialty_def,
    Divisor.dim_domCongr_equivOfRingEquiv, Divisor.degree_domCongr_equivOfRingEquiv,
    genus_eq_of_ringEquiv σ τ h]
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
section
section
noncomputable section
open scoped IntermediateField
namespace TauCeti
open AlgebraicGeometry
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
theorem exists_place_degree_eq_one_of_genus_eq_zero_of_divisor_degree_eq_one
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 0)
    (hdegree : ∃ D : Divisor k F, Divisor.degree D = 1) :
    ∃ P : Place k F, P.degree = 1 := by
  obtain ⟨D, hD⟩ := hdegree
  have hhigh : 2 * (genus k F : ℤ) - 1 ≤ Divisor.degree D := by
    rw [hg, hD]
    norm_num
  have hdim :=
    Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      hF hex hhigh
  have hone : 1 ≤ Divisor.dim D := by
    rw [hD, hg] at hdim
    omega
  obtain ⟨z, hzD, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF D).mp hone)
  let E : Divisor k F := Divisor.principal hF (Units.mk0 z hz0) + D
  have hE : 0 ≤ E := by
    exact (mem_riemannRochSpace_units_iff hF).mp hzD
  have hEdeg : Divisor.degree E = 1 := by
    simp [E, hD]
  obtain ⟨P, _, hP⟩ :=
    Divisor.exists_place_degree_eq_one_of_isEffective_of_degree_eq_one hF hE hEdeg
  exact ⟨P, hP⟩
theorem nonempty_algEquiv_ratFunc_of_genus_eq_zero_of_divisor_degree_eq_one
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 0)
    (hdegree : ∃ D : Divisor k F, Divisor.degree D = 1) :
    Nonempty (F ≃ₐ[k] RatFunc k) := by
  obtain ⟨P, hP⟩ :=
    exists_place_degree_eq_one_of_genus_eq_zero_of_divisor_degree_eq_one hF hex hg hdegree
  obtain ⟨z, hpoles⟩ :=
    P.exists_poles_eq_natCast_zsmul_ofPoint hF hex (n := 1) (by simp [hg])
  have hpoles' : Divisor.poles hF z = WeilDivisor.ofPoint P := by
    simpa using hpoles
  have hz : Transcendental k (z : F) := by
    intro hzalg
    have hpoles0 : Divisor.poles hF z = 0 := by
      apply WeilDivisor.ext
      intro Q
      rw [Divisor.coeff_poles, Q.ord_eq_zero_of_isAlgebraic hzalg,
        WeilDivisor.coeff_zero]
      norm_num
    have hpoint0 : (WeilDivisor.ofPoint P : Divisor k F) = 0 := hpoles'.symm.trans hpoles0
    have := congrArg (fun D : Divisor k F ↦ D.coeff P) hpoint0
    simp at this
  let _ : FiniteDimensional k⟮(z : F)⟯ F := hF.finiteDimensional_adjoin hz
  have hfinrank : Module.finrank k⟮(z : F)⟯ F = 1 := by
    have hdeg := Divisor.degree_poles hF z hz
    rw [hpoles', Divisor.degree_ofPoint, hP] at hdeg
    exact_mod_cast hdeg.symm
  have htop : k⟮(z : F)⟯ = (⊤ : IntermediateField k F) :=
    IntermediateField.finrank_eq_one_iff_eq_top.mp hfinrank
  let e : RatFunc k ≃ₐ[k] F :=
    (RatFunc.algEquivOfTranscendental (z : F) hz).trans
      ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)
  exact ⟨e.symm⟩
theorem genus_eq_zero_of_adjoin_eq_top {x : F} (hx : Transcendental k x)
    (htop : k⟮x⟯ = (⊤ : IntermediateField k F)) :
    genus k F = 0 := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ isAlgebraic_zero)
  have hfinrank : Module.finrank k⟮x⟯ F = 1 :=
    IntermediateField.finrank_eq_one_iff_eq_top.mpr (by simpa using htop)
  have hfd : FiniteDimensional k⟮x⟯ F := Module.finite_of_finrank_pos (by omega)
  have hF : IsFunctionField k F := hx.isFunctionField_adjoin.finite_extension
  let e : RatFunc k ≃ₐ[k] F :=
    (RatFunc.algEquivOfTranscendental x hx).trans
      ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)
  have hex : IsIntegrallyClosedIn k F := by
    refine isIntegrallyClosedIn_iff_forall_isAlgebraic.mpr fun y hy ↦ ?_
    obtain ⟨c, hc⟩ := isIntegrallyClosedIn_iff_forall_isAlgebraic.mp
      (isIntegrallyClosedIn_ratFunc (k := k)) (e.symm y) (hy.algHom e.symm.toAlgHom)
    exact ⟨c, by rw [← e.commutes c, hc, e.apply_symm_apply]⟩
  have hpoles : Divisor.degree (Divisor.poles hF (Units.mk0 x hx0)) = 1 := by
    rw [Divisor.degree_poles hF (Units.mk0 x hx0) hx]
    exact_mod_cast hfinrank
  set l : ℕ := 2 * genus k F with hl
  have hlow : l + 1 ≤ Divisor.dim (l • Divisor.poles hF (Units.mk0 x hx0)) := by
    simpa only [natCast_zsmul] using
      le_dim_zsmul_poles hF (Units.mk0 x hx0) hx (n := l + 1) (m := (l : ℤ)) (by omega)
  have hdeg : Divisor.degree (l • Divisor.poles hF (Units.mk0 x hx0)) = (l : ℤ) := by
    rw [map_nsmul, hpoles, nsmul_eq_mul, mul_one]
  have heq := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
    (D := l • Divisor.poles hF (Units.mk0 x hx0)) (by rw [hdeg, hl]; omega)
  rw [hdeg] at heq
  omega
theorem genus_adjoin_simple_eq_zero {x : F} (hx : Transcendental k x) : genus k k⟮x⟯ = 0 :=
  genus_eq_zero_of_adjoin_eq_top (x := IntermediateField.AdjoinSimple.gen k x)
    (by rwa [← transcendental_algebraMap_iff (algebraMap k⟮x⟯ F).injective,
      IntermediateField.AdjoinSimple.algebraMap_gen])
    (IntermediateField.adjoin_adjoinSimple_gen_eq_top x)
theorem genus_eq_zero_of_algHom_ratFunc [Algebra.Transcendental k F] (ι : F →ₐ[k] RatFunc k) :
    genus k F = 0 := by
  have hι : ι.fieldRange ≠ ⊥ := by
    intro hbot
    obtain ⟨x, hx⟩ := Algebra.Transcendental.transcendental (R := k) (A := F)
    have hmem : ι x ∈ ι.fieldRange := ⟨x, rfl⟩
    rw [hbot, IntermediateField.mem_bot] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hxc : x = algebraMap k F c := ι.toRingHom.injective (by simpa using hc.symm)
    exact hx (hxc ▸ isAlgebraic_algebraMap c)
  rw [← genus_ratFunc k]
  exact (genus_eq_of_ringEquiv (RingEquiv.refl k)
    ((AlgEquiv.ofInjectiveField ι).trans (RatFunc.Luroth.algEquiv hι).symm).toRingEquiv
    fun c ↦ by simp).symm
theorem isSeparable_adjoin_of_finrank_prime [PerfectField k] (hg : genus k F ≠ 0) {x : F}
    (hx : Transcendental k x) (hprime : (Module.finrank k⟮x⟯ F).Prime) :
    Algebra.IsSeparable k⟮x⟯ F := by
  have : FiniteDimensional k⟮x⟯ F := Module.finite_of_finrank_pos hprime.pos
  obtain ⟨p, _⟩ := ExpChar.exists F
  by_contra hsep
  obtain ⟨y, hyx, htop⟩ := hx.isFunctionField_adjoin.finite_extension
    |>.exists_pow_eq_and_adjoin_eq_top_of_finrank_prime_of_not_isSeparable p hx hprime hsep
  exact hg (genus_eq_zero_of_adjoin_eq_top (fun h ↦ hx (hyx ▸ (h.isIntegral.pow p).isAlgebraic))
    htop)
theorem exists_degree_eq_two_and_three_le_dim_of_genus_eq_zero (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 0) :
    ∃ B : Divisor k F, 0 ≤ B ∧ Divisor.degree B = 2 ∧ 3 ≤ Divisor.dim B := by
  obtain ⟨W, hW⟩ := exists_isRiemannRochDivisor hF hex
  have hdegW : Divisor.degree W = -2 := by simpa [hg] using hW.degree_eq hF hex
  have hdimW : (3 : ℤ) ≤ Divisor.dim (-W) := by
    have := Divisor.degree_add_one_sub_genus_le_dim hF (-W)
    rw [Divisor.degree_neg, hdegW, hg] at this
    simpa using this
  obtain ⟨B, hB, hequiv⟩ := (riemannRochSpace_ne_bot_iff hF (D := -W)).mp (by
    rw [ne_eq, ← Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot hF]
    omega)
  refine ⟨B, hB, ?_, ?_⟩
  · rw [← Divisor.degree_eq_of_linearlyEquivalent hF hequiv, Divisor.degree_neg, hdegW]
    rfl
  · rw [← Divisor.dim_eq_of_linearlyEquivalent hF hequiv]
    omega
end TauCeti
end
end
end

-- TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Equation
section
open scoped IntermediateField
section
namespace TauCeti
open AlgebraicGeometry WeierstrassCurve
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
namespace Place
structure IsWeierstrassCoordinates (P : Place k F) (W : WeierstrassCurve k) (x y : F) : Prop where
  ord_x : P.ord x = -2
  ord_x_nonneg : ∀ Q : Place k F, Q ≠ P → 0 ≤ Q.ord x
  ord_y : P.ord y = -3
  ord_y_nonneg : ∀ Q : Place k F, Q ≠ P → 0 ≤ Q.ord y
  equation : (W.baseChange F).toAffine.Equation x y
namespace IsWeierstrassCoordinates
variable {P : Place k F} {W : WeierstrassCurve k} {x y : F}
  (h : P.IsWeierstrassCoordinates W x y)
include h
theorem x_ne_zero : x ≠ 0 := fun hx ↦ by simpa [hx] using h.ord_x
theorem y_ne_zero : y ≠ 0 := fun hy ↦ by simpa [hy] using h.ord_y
theorem transcendental_x : Transcendental k x :=
  P.transcendental_of_ord_ne_zero (by rw [h.ord_x]; decide)
theorem transcendental_y : Transcendental k y :=
  P.transcendental_of_ord_ne_zero (by rw [h.ord_y]; decide)
theorem poles_x (hF : IsFunctionField k F) :
    Divisor.poles hF (Units.mk0 x h.x_ne_zero) = (2 : ℤ) • WeilDivisor.ofPoint P :=
  Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg hF (n := 2) h.ord_x h.ord_x_nonneg
theorem poles_y (hF : IsFunctionField k F) :
    Divisor.poles hF (Units.mk0 y h.y_ne_zero) = (3 : ℤ) • WeilDivisor.ofPoint P :=
  Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg hF (n := 3) h.ord_y h.ord_y_nonneg
theorem finrank_adjoin_x_eq_two (hF : IsFunctionField k F) (hP : P.degree = 1) :
    Module.finrank k⟮x⟯ F = 2 := by
  rw [finrank_adjoin_eq_mul_degree_of_ord_eq_neg hF (n := 2) two_ne_zero h.ord_x h.ord_x_nonneg,
    hP, mul_one]
theorem finrank_adjoin_y_eq_three (hF : IsFunctionField k F) (hP : P.degree = 1) :
    Module.finrank k⟮y⟯ F = 3 := by
  rw [finrank_adjoin_eq_mul_degree_of_ord_eq_neg hF (n := 3) three_ne_zero h.ord_y
    h.ord_y_nonneg, hP, mul_one]
theorem adjoin_eq_top (hF : IsFunctionField k F) (hP : P.degree = 1) : k⟮x, y⟯ = ⊤ := by
  have _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin h.transcendental_x
  have _ : FiniteDimensional k⟮y⟯ F := hF.finiteDimensional_adjoin h.transcendental_y
  have hx : k⟮x⟯ ≤ k⟮x, y⟯ :=
    IntermediateField.adjoin.mono _ _ _ (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have hy : k⟮y⟯ ≤ k⟮x, y⟯ :=
    IntermediateField.adjoin.mono _ _ _
      (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl))
  have h2 := IntermediateField.finrank_dvd_of_le_left hx
  have h3 := IntermediateField.finrank_dvd_of_le_left hy
  rw [h.finrank_adjoin_x_eq_two hF hP] at h2
  rw [h.finrank_adjoin_y_eq_three hF hP] at h3
  exact IntermediateField.finrank_eq_one_iff_eq_top.mp
    (Nat.eq_one_of_dvd_coprimes (by decide) h2 h3)
theorem map {F' : Type*} [Field F'] [Algebra k F'] (e : F ≃ₐ[k] F') :
    (P.map e).IsWeierstrassCoordinates W (e x) (e y) where
  ord_x := by rw [ord_map_apply, h.ord_x]
  ord_x_nonneg Q hQ := by
    obtain ⟨R, rfl⟩ := (mapEquiv e).surjective Q
    rw [mapEquiv_apply, ord_map_apply]
    exact h.ord_x_nonneg R fun hR ↦ hQ (by rw [mapEquiv_apply, hR])
  ord_y := by rw [ord_map_apply, h.ord_y]
  ord_y_nonneg Q hQ := by
    obtain ⟨R, rfl⟩ := (mapEquiv e).surjective Q
    rw [mapEquiv_apply, ord_map_apply]
    exact h.ord_y_nonneg R fun hR ↦ hQ (by rw [mapEquiv_apply, hR])
  equation := h.equation.baseChange e.toAlgHom
theorem eq_of_isWeierstrassCoordinates {P' : Place k F} {W' : WeierstrassCurve k} {y' : F}
    (h' : P'.IsWeierstrassCoordinates W' x y') : P = P' := by
  by_contra hne
  have := h.ord_x_nonneg P' (Ne.symm hne)
  rw [h'.ord_x] at this
  omega
theorem ord_two_mul_add_nonneg {Q : Place k F} (hQ : Q ≠ P) :
    0 ≤ Q.ord (2 * y + algebraMap k F W.a₁ * x + algebraMap k F W.a₃) := by
  rw [← Q.mem_integers_iff_ord_nonneg]
  have hx : x ∈ Q.integers := Q.mem_integers_iff_ord_nonneg.mpr (h.ord_x_nonneg Q hQ)
  have hy : y ∈ Q.integers := Q.mem_integers_iff_ord_nonneg.mpr (h.ord_y_nonneg Q hQ)
  have hc (c : k) : algebraMap k F c ∈ Q.integers := Q.algebraMap_mem_integers c
  refine add_mem (add_mem (mul_mem ?_ hy) (mul_mem (hc _) hx)) (hc _)
  simp
theorem ord_two_mul_add (h2 : (2 : k) ≠ 0) :
    P.ord (2 * y + algebraMap k F W.a₁ * x + algebraMap k F W.a₃) = -3 := by
  have h2F : (2 : F) = algebraMap k F 2 := (map_ofNat (algebraMap k F) 2).symm
  have h2' : (2 : F) ≠ 0 := by rwa [h2F, map_ne_zero]
  have hord2y : P.ord (2 * y) = -3 := by
    rw [P.ord_mul h2' h.y_ne_zero, h2F, P.ord_algebraMap, h.ord_y, zero_add]
  rw [add_assoc]
  set g := algebraMap k F W.a₁ * x + algebraMap k F W.a₃
  rcases eq_or_ne g 0 with hg | hg
  · rw [hg, add_zero, hord2y]
  have hg_ge : -2 ≤ P.ord g := by
    refine le_trans ?_ (P.min_ord_le_ord_add hg)
    rw [P.ord_algebraMap, le_inf_iff]
    refine ⟨?_, by decide⟩
    rcases eq_or_ne W.a₁ 0 with ha₁ | ha₁
    · simp [ha₁]
    · rw [P.ord_mul ((map_ne_zero _).mpr ha₁) h.x_ne_zero, P.ord_algebraMap, h.ord_x, zero_add]
  rw [P.ord_add_eq_min_of_ord_ne (mul_ne_zero h2' h.y_ne_zero) hg (by omega)]
  omega
section TwoNeZero
variable (hF : IsFunctionField k F) (h2 : (2 : k) ≠ 0)
include h2
theorem two_mul_add_ne_zero_of_two_ne_zero :
    2 * y + algebraMap k F W.a₁ * x + algebraMap k F W.a₃ ≠ 0 := fun h0 ↦ by
  simpa [h0] using h.ord_two_mul_add h2
theorem poles_two_mul_add :
    Divisor.poles hF
        (Units.mk0 (2 * y + algebraMap k F W.a₁ * x + algebraMap k F W.a₃)
          (h.two_mul_add_ne_zero_of_two_ne_zero h2)) =
      (3 : ℤ) • WeilDivisor.ofPoint P :=
  Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg hF (n := 3)
    (h.ord_two_mul_add h2) (fun _ ↦ h.ord_two_mul_add_nonneg)
section CharNeTwoNF
variable [W.IsCharNeTwoNF]
theorem ord_two_mul_add_eq_ord_y (Q : Place k F) :
    Q.ord (2 * y + algebraMap k F W.a₁ * x + algebraMap k F W.a₃) = Q.ord y := by
  have h2F : (2 : F) = algebraMap k F 2 := (map_ofNat (algebraMap k F) 2).symm
  have h2' : (2 : F) ≠ 0 := by rwa [h2F, map_ne_zero]
  rw [W.a₁_of_isCharNeTwoNF, W.a₃_of_isCharNeTwoNF, map_zero, zero_mul, add_zero, add_zero,
    Q.ord_mul h2' h.y_ne_zero, h2F, Q.ord_algebraMap, zero_add]
theorem principal_two_mul_add_eq_principal_y :
    Divisor.principal hF
        (Units.mk0 (2 * y + algebraMap k F W.a₁ * x + algebraMap k F W.a₃)
          (h.two_mul_add_ne_zero_of_two_ne_zero h2)) =
      Divisor.principal hF (Units.mk0 y h.y_ne_zero) := by
  apply WeilDivisor.ext
  intro Q
  rw [Divisor.coeff_principal, Divisor.coeff_principal, Units.val_mk0, Units.val_mk0,
    h.ord_two_mul_add_eq_ord_y h2 Q]
theorem zeros_two_mul_add_eq_zeros_y :
    Divisor.zeros hF
        (Units.mk0 (2 * y + algebraMap k F W.a₁ * x + algebraMap k F W.a₃)
          (h.two_mul_add_ne_zero_of_two_ne_zero h2)) =
      Divisor.zeros hF (Units.mk0 y h.y_ne_zero) := by
  apply WeilDivisor.ext
  intro Q
  rw [Divisor.coeff_zeros, Divisor.coeff_zeros, Units.val_mk0, Units.val_mk0,
    h.ord_two_mul_add_eq_ord_y h2 Q]
end CharNeTwoNF
end TwoNeZero
end IsWeierstrassCoordinates
private theorem exists_sq_eq_sum_smul_of_genus_eq_one (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1) {P : Place k F} (hP : P.degree = 1)
    {x y : F} (hx0 : x ≠ 0) (hxP : P.ord x = -2) (hxQ : ∀ Q : Place k F, Q ≠ P → 0 ≤ Q.ord x)
    (hy0 : y ≠ 0) (hyP : P.ord y = -3) (hyQ : ∀ Q : Place k F, Q ≠ P → 0 ≤ Q.ord y) :
    ∃ c : Fin 6 → k, c 5 ≠ 0 ∧ ∑ i, c i • ![1, x, y, x ^ 2, x * y, x ^ 3] i = y ^ 2 := by
  classical
  set v : Fin 6 → F := ![1, x, y, x ^ 2, x * y, x ^ 3] with hv
  have hv0 : ∀ i, v i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hv, hx0, hy0]
  have hvP : ∀ i, P.ord (v i) = ![0, -2, -3, -4, -5, -6] i := by
    intro i
    fin_cases i <;> simp [hv, P.ord_mul hx0 hy0, P.ord_pow, hxP, hyP]
  have hvQ : ∀ Q : Place k F, Q ≠ P → ∀ i, 0 ≤ Q.ord (v i) := by
    intro Q hQ i
    have hx := hxQ Q hQ
    have hy := hyQ Q hQ
    fin_cases i <;> simp [hv, Q.ord_mul hx0 hy0, Q.ord_pow] <;> omega
  have hmem : ∀ i, v i ∈ riemannRochSpace ((6 : ℤ) • WeilDivisor.ofPoint P) := fun i ↦
    (mem_riemannRochSpace_zsmul_ofPoint_iff (hv0 i)).mpr
      ⟨by rw [hvP i]; fin_cases i <;> simp, fun Q hQ ↦ hvQ Q hQ i⟩
  have hmem5 : ∀ i, i ≠ 5 → v i ∈ riemannRochSpace ((5 : ℤ) • WeilDivisor.ofPoint P) :=
    fun i hi ↦ (mem_riemannRochSpace_zsmul_ofPoint_iff (hv0 i)).mpr
      ⟨by rw [hvP i]; fin_cases i <;> simp_all, fun Q hQ ↦ hvQ Q hQ i⟩
  have hdim : Module.finrank k (riemannRochSpace ((6 : ℤ) • WeilDivisor.ofPoint P)) = 6 := by
    have := Divisor.dim_natCast_zsmul_ofPoint_of_genus_eq_one hF hex hg (P := P) (n := 6)
      (by norm_num)
    rw [hP, mul_one] at this
    simpa [Divisor.dim_def] using this
  have hli : LinearIndependent k v :=
    P.linearIndependent_of_injective_ord hv0 (by rw [funext hvP]; decide)
  set v' : Fin 6 → riemannRochSpace ((6 : ℤ) • WeilDivisor.ofPoint P) := fun i ↦ ⟨v i, hmem i⟩
    with hv'
  have hli' : LinearIndependent k v' :=
    LinearIndependent.of_comp (riemannRochSpace ((6 : ℤ) • WeilDivisor.ofPoint P)).subtype hli
  have _ := finiteDimensional_riemannRochSpace hF ((6 : ℤ) • WeilDivisor.ofPoint P)
  have hspan : Submodule.span k (Set.range v') = ⊤ :=
    hli'.span_eq_top_of_card_eq_finrank' (by simp [hdim])
  have hy2 : y ^ 2 ∈ riemannRochSpace ((6 : ℤ) • WeilDivisor.ofPoint P) :=
    (mem_riemannRochSpace_zsmul_ofPoint_iff (pow_ne_zero 2 hy0)).mpr
      ⟨by rw [P.ord_pow, hyP]; norm_num, fun Q hQ ↦ by
        rw [Q.ord_pow]
        have := hyQ Q hQ
        omega⟩
  have hy2' : (⟨y ^ 2, hy2⟩ : riemannRochSpace _) ∈ Submodule.span k (Set.range v') :=
    hspan ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hy2'
  have hrel : ∑ i, c i • v i = y ^ 2 := by
    have := congrArg Subtype.val hc
    simpa [hv'] using this
  refine ⟨c, fun h5 ↦ ?_, hrel⟩
  have hmem' : y ^ 2 ∈ riemannRochSpace ((5 : ℤ) • WeilDivisor.ofPoint P) := by
    rw [← hrel, ← Finset.sum_erase Finset.univ (a := 5) (by simp [h5])]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (hmem5 i (Finset.ne_of_mem_erase hi))
  have := ((mem_riemannRochSpace_zsmul_ofPoint_iff (pow_ne_zero 2 hy0)).mp hmem').1
  rw [P.ord_pow, hyP] at this
  norm_num at this
theorem exists_isWeierstrassCoordinates_of_genus_eq_one (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1) {P : Place k F} (hP : P.degree = 1) :
    ∃ (W : WeierstrassCurve k) (x y : F), P.IsWeierstrassCoordinates W x y := by
  obtain ⟨x, hx0, hxP, hxQ⟩ :=
    P.exists_ord_eq_neg_and_forall_ne_ord_nonneg hF hex (n := 2) (by omega)
  obtain ⟨y, hy0, hyP, hyQ⟩ :=
    P.exists_ord_eq_neg_and_forall_ne_ord_nonneg hF hex (n := 3) (by omega)
  have hxP' : P.ord x = -2 := by simpa using hxP
  have hyP' : P.ord y = -3 := by simpa using hyP
  obtain ⟨c, hc5, hrel⟩ :=
    exists_sq_eq_sum_smul_of_genus_eq_one hF hex hg hP hx0 hxP' hxQ hy0 hyP' hyQ
  simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Algebra.smul_def, mul_one] at hrel
  have hc5' : algebraMap k F (c 5) ≠ 0 := (map_ne_zero _).mpr hc5
  refine ⟨⟨-c 4, c 3, -(c 5 * c 2), c 5 * c 1, c 5 ^ 2 * c 0⟩, algebraMap k F (c 5) * x,
    algebraMap k F (c 5) * y, ?_, fun Q hQ ↦ ?_, ?_, fun Q hQ ↦ ?_, ?_⟩
  · rw [P.ord_mul hc5' hx0, P.ord_algebraMap, hxP', zero_add]
  · rw [Q.ord_mul hc5' hx0, Q.ord_algebraMap, zero_add]
    exact hxQ Q hQ
  · rw [P.ord_mul hc5' hy0, P.ord_algebraMap, hyP', zero_add]
  · rw [Q.ord_mul hc5' hy0, Q.ord_algebraMap, zero_add]
    exact hyQ Q hQ
  · rw [Affine.equation_iff]
    simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_neg, map_mul, map_pow]
    linear_combination -(algebraMap k F (c 5)) ^ 2 * hrel
end Place
theorem IsEllipticFunctionField.exists_isWeierstrassCoordinates (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (he : IsEllipticFunctionField k F) :
    ∃ (P : Place k F) (W : WeierstrassCurve k) (x y : F),
      P.degree = 1 ∧ P.IsWeierstrassCoordinates W x y := by
  obtain ⟨P, hP⟩ := he.exists_place_degree_eq_one hF hex
  obtain ⟨W, x, y, h⟩ :=
    P.exists_isWeierstrassCoordinates_of_genus_eq_one hF hex he.genus_eq_one hP
  exact ⟨P, W, x, y, hP, h⟩
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Elliptic.VariableChange
section
section
namespace TauCeti.Place.IsWeierstrassCoordinates
open WeierstrassCurve
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
  {P : Place k F} {W : WeierstrassCurve k} {x y : F}
private theorem ord_scaled_x_add (h : P.IsWeierstrassCoordinates W x y)
    (a : kˣ) (b : k) :
    P.ord (algebraMap k F (a : k) * x + algebraMap k F b) = -2 := by
  have ha : algebraMap k F (a : k) ≠ 0 := (map_ne_zero _).mpr a.ne_zero
  have hx : P.ord (algebraMap k F (a : k) * x) = -2 := by
    rw [P.ord_mul ha h.x_ne_zero, P.ord_algebraMap, h.ord_x, zero_add]
  by_cases hb : b = 0
  · simpa [hb] using hx
  · rw [P.ord_add_eq_min_of_ord_ne (mul_ne_zero ha h.x_ne_zero)
      ((map_ne_zero _).mpr hb) (by rw [hx, P.ord_algebraMap]; decide), hx,
      P.ord_algebraMap]
    decide
private theorem ord_scaled_y_add (h : P.IsWeierstrassCoordinates W x y)
    (a : kˣ) (b c : k) :
    P.ord (algebraMap k F (a : k) * y + algebraMap k F b * x + algebraMap k F c) = -3 := by
  have ha : algebraMap k F (a : k) ≠ 0 := (map_ne_zero _).mpr a.ne_zero
  have hy : P.ord (algebraMap k F (a : k) * y) = -3 := by
    rw [P.ord_mul ha h.y_ne_zero, P.ord_algebraMap, h.ord_y, zero_add]
  have hyb : P.ord (algebraMap k F (a : k) * y + algebraMap k F b * x) = -3 := by
    by_cases hb : b = 0
    · simpa [hb] using hy
    · have hb' : algebraMap k F b ≠ 0 := (map_ne_zero _).mpr hb
      have hx : P.ord (algebraMap k F b * x) = -2 := by
        rw [P.ord_mul hb' h.x_ne_zero, P.ord_algebraMap, h.ord_x, zero_add]
      rw [P.ord_add_eq_min_of_ord_ne (mul_ne_zero ha h.y_ne_zero)
        (mul_ne_zero hb' h.x_ne_zero) (by rw [hy, hx]; decide), hy, hx]
      decide
  have hyb0 : algebraMap k F (a : k) * y + algebraMap k F b * x ≠ 0 := by
    intro heq
    simp [heq] at hyb
  by_cases hc : c = 0
  · simpa [hc] using hyb
  · rw [P.ord_add_eq_min_of_ord_ne hyb0 ((map_ne_zero _).mpr hc)
      (by rw [hyb, P.ord_algebraMap]; decide), hyb, P.ord_algebraMap]
    decide
theorem variableChange (h : P.IsWeierstrassCoordinates W x y) (C : VariableChange k) :
    P.IsWeierstrassCoordinates (C • W)
      (algebraMap k F ((C⁻¹).u : k) ^ 2 * x + algebraMap k F (C⁻¹).r)
      (algebraMap k F ((C⁻¹).u : k) ^ 3 * y +
        algebraMap k F ((C⁻¹).u : k) ^ 2 * algebraMap k F (C⁻¹).s * x +
          algebraMap k F (C⁻¹).t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hx := h.ord_scaled_x_add ((C⁻¹).u ^ 2) (C⁻¹).r
    rw [Units.val_pow_eq_pow_val, map_pow] at hx
    exact hx
  · intro Q hQ
    apply Q.mem_integers_iff_ord_nonneg.mp
    exact add_mem (mul_mem (pow_mem (Q.algebraMap_mem_integers _) _)
      (Q.mem_integers_iff_ord_nonneg.mpr (h.ord_x_nonneg Q hQ)))
      (Q.algebraMap_mem_integers _)
  · have hy := h.ord_scaled_y_add ((C⁻¹).u ^ 3)
      (((C⁻¹).u : k) ^ 2 * (C⁻¹).s) (C⁻¹).t
    rw [Units.val_pow_eq_pow_val, map_pow, map_mul, map_pow] at hy
    exact hy
  · intro Q hQ
    apply Q.mem_integers_iff_ord_nonneg.mp
    exact add_mem (add_mem
      (mul_mem (pow_mem (Q.algebraMap_mem_integers _) _)
        (Q.mem_integers_iff_ord_nonneg.mpr (h.ord_y_nonneg Q hQ)))
      (mul_mem (mul_mem (pow_mem (Q.algebraMap_mem_integers _) _)
        (Q.algebraMap_mem_integers _))
        (Q.mem_integers_iff_ord_nonneg.mpr (h.ord_x_nonneg Q hQ))))
      (Q.algebraMap_mem_integers _)
  · have heq := (Affine.variableChange_equation ((C • W).baseChange F)
      ((C⁻¹).map (algebraMap k F)) x y).mpr
      (by simpa only [baseChange, map_variableChange, inv_smul_smul] using h.equation)
    simpa only [VariableChange.map_u, VariableChange.map_r, VariableChange.map_s,
      VariableChange.map_t, Units.coe_map, MonoidHom.coe_ofClass] using heq
end TauCeti.Place.IsWeierstrassCoordinates
end
end

-- TauCeti.FieldTheory.FunctionField.Elliptic.NormalForm
section
section
namespace TauCeti
open AlgebraicGeometry WeierstrassCurve
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
namespace Place.IsWeierstrassCoordinates
variable {P : Place k F} {W : WeierstrassCurve k} {x y : F}
theorem toCharNeTwoNF (h : P.IsWeierstrassCoordinates W x y) (h2 : (2 : k) ≠ 0) :
    letI : Invertible (2 : k) := invertibleOfNonzero h2
    P.IsWeierstrassCoordinates (W.toCharNeTwoNF • W)
      x (y + algebraMap k F (W.a₁ / 2) * x + algebraMap k F (W.a₃ / 2)) := by
  let : Invertible (2 : k) := invertibleOfNonzero h2
  simpa [WeierstrassCurve.toCharNeTwoNF, VariableChange.inv_def, invOf_eq_inv,
    div_eq_mul_inv, mul_comm] using h.variableChange W.toCharNeTwoNF
end Place.IsWeierstrassCoordinates
namespace Place
theorem exists_isWeierstrassCoordinates_isCharNeTwoNF_of_genus_eq_one
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg : genus k F = 1) (h2 : (2 : k) ≠ 0) {P : Place k F} (hP : P.degree = 1) :
    ∃ (W : WeierstrassCurve k) (x y : F), W.IsCharNeTwoNF ∧
      P.IsWeierstrassCoordinates W x y := by
  obtain ⟨W, x, y, h⟩ := P.exists_isWeierstrassCoordinates_of_genus_eq_one hF hex hg hP
  let : Invertible (2 : k) := invertibleOfNonzero h2
  refine ⟨W.toCharNeTwoNF • W, x,
    y + algebraMap k F (W.a₁ / 2) * x + algebraMap k F (W.a₃ / 2), ?_, ?_⟩
  · infer_instance
  · exact h.toCharNeTwoNF h2
theorem exists_isWeierstrassCoordinates_isCharTwoNF_of_genus_eq_one
    [CharP k 2] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg : genus k F = 1) {P : Place k F} (hP : P.degree = 1) :
    ∃ (W : WeierstrassCurve k) (x y : F), W.IsCharTwoNF ∧
      P.IsWeierstrassCoordinates W x y := by
  obtain ⟨W, x, y, h⟩ := P.exists_isWeierstrassCoordinates_of_genus_eq_one hF hex hg hP
  obtain ⟨C, hC⟩ := W.exists_variableChange_isCharTwoNF
  exact ⟨_, _, _, hC, h.variableChange C⟩
end Place
theorem IsEllipticFunctionField.exists_isWeierstrassCoordinates_isCharNeTwoNF
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (he : IsEllipticFunctionField k F) (h2 : (2 : k) ≠ 0) :
    ∃ (P : Place k F) (W : WeierstrassCurve k) (x y : F),
      P.degree = 1 ∧ W.IsCharNeTwoNF ∧ P.IsWeierstrassCoordinates W x y := by
  obtain ⟨P, hP⟩ := he.exists_place_degree_eq_one hF hex
  obtain ⟨W, x, y, hW, h⟩ :=
    P.exists_isWeierstrassCoordinates_isCharNeTwoNF_of_genus_eq_one hF hex he.genus_eq_one
      h2 hP
  exact ⟨P, W, x, y, hP, hW, h⟩
theorem IsEllipticFunctionField.exists_isWeierstrassCoordinates_isCharTwoNF
    [CharP k 2] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (he : IsEllipticFunctionField k F) :
    ∃ (P : Place k F) (W : WeierstrassCurve k) (x y : F),
      P.degree = 1 ∧ W.IsCharTwoNF ∧ P.IsWeierstrassCoordinates W x y := by
  obtain ⟨P, hP⟩ := he.exists_place_degree_eq_one hF hex
  obtain ⟨W, x, y, hW, h⟩ :=
    P.exists_isWeierstrassCoordinates_isCharTwoNF_of_genus_eq_one hF hex he.genus_eq_one hP
  exact ⟨P, W, x, y, hP, hW, h⟩
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Elliptic.Nonsingular
section
open scoped IntermediateField
section
open WeierstrassCurve Polynomial
namespace TauCeti
open AlgebraicGeometry
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
namespace Place.IsWeierstrassCoordinates
variable {P : Place k F} {W : WeierstrassCurve k} {x y : F}
  (h : P.IsWeierstrassCoordinates W x y)
include h
theorem adjoin_div_eq_top_of_isSingular (hF : IsFunctionField k F) (hP : P.degree = 1)
    {x₀ y₀ : k} (hs : W.toAffine.IsSingular x₀ y₀) :
    k⟮(y - algebraMap k F y₀) / (x - algebraMap k F x₀)⟯ = ⊤ := by
  set X := x - algebraMap k F x₀ with hXdef
  set z := (y - algebraMap k F y₀) / X
  have hX0 : X ≠ 0 := sub_ne_zero.mpr fun hx ↦
    h.transcendental_x (hx ▸ isAlgebraic_algebraMap x₀)
  have hY : y - algebraMap k F y₀ = z * X := (div_mul_cancel₀ _ hX0).symm
  have hXz : X = z ^ 2 + algebraMap k F W.a₁ * z - algebraMap k F (3 * x₀ + W.a₂) := by
    have key := (Affine.equation_iff_of_isSingular (hs.map (algebraMap k F)) x y).mp h.equation
    simp only [Affine.map, map_a₁, map_a₂, ← map_ofNat (algebraMap k F) 3, ← map_mul,
      ← map_add] at key
    rw [← hXdef, hY] at key
    have : X ^ 2 * (X - (z ^ 2 + algebraMap k F W.a₁ * z - algebraMap k F (3 * x₀ + W.a₂))) =
        0 := by
      linear_combination -key
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hX0))
  set K := k⟮z⟯
  have hz : z ∈ K := IntermediateField.mem_adjoin_simple_self k z
  have hXK : X ∈ K := by
    rw [hXz]
    exact K.sub_mem (K.add_mem (pow_mem hz 2) (K.mul_mem (K.algebraMap_mem _) hz))
      (K.algebraMap_mem _)
  have hxK : x ∈ K := by
    have hx : x = X + algebraMap k F x₀ := (sub_add_cancel x _).symm
    rw [hx]
    exact K.add_mem hXK (K.algebraMap_mem x₀)
  have hyK : y ∈ K := by
    have hy : y = z * X + algebraMap k F y₀ := eq_add_of_sub_eq hY
    rw [hy]
    exact K.add_mem (K.mul_mem hz hXK) (K.algebraMap_mem y₀)
  rw [eq_top_iff, ← h.adjoin_eq_top hF hP, IntermediateField.adjoin_le_iff]
  exact Set.insert_subset_iff.mpr ⟨hxK, Set.singleton_subset_iff.mpr hyK⟩
theorem transcendental_div_of_isSingular (hF : IsFunctionField k F) (hP : P.degree = 1)
    {x₀ y₀ : k} (hs : W.toAffine.IsSingular x₀ y₀) :
    Transcendental k ((y - algebraMap k F y₀) / (x - algebraMap k F x₀)) := by
  set z := (y - algebraMap k F y₀) / (x - algebraMap k F x₀)
  have htop : k⟮z⟯ = ⊤ := h.adjoin_div_eq_top_of_isSingular hF hP hs
  refine fun hz ↦ h.transcendental_x ?_
  have := IntermediateField.isAlgebraic_adjoin_simple hz.isIntegral
  have hx : x ∈ k⟮z⟯ := htop ▸ IntermediateField.mem_top
  exact (Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : k⟮z⟯)).algHom k⟮z⟯.val
theorem genus_eq_zero_of_isSingular (hF : IsFunctionField k F) (hP : P.degree = 1)
    {x₀ y₀ : k} (hs : W.toAffine.IsSingular x₀ y₀) : genus k F = 0 :=
  genus_eq_zero_of_adjoin_eq_top (h.transcendental_div_of_isSingular hF hP hs)
    (h.adjoin_div_eq_top_of_isSingular hF hP hs)
theorem isElliptic [PerfectField k] (hF : IsFunctionField k F) (hP : P.degree = 1)
    (hg : genus k F ≠ 0) : W.IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero]
  intro hΔ
  obtain ⟨x₀, y₀, hs⟩ := Affine.exists_isSingular_of_Δ_eq_zero W.toAffine hΔ
  exact hg (h.genus_eq_zero_of_isSingular hF hP hs)
theorem squarefree_of_isCharNeTwoNF [W.IsCharNeTwoNF] (hF : IsFunctionField k F)
    (hP : P.degree = 1) (hg : genus k F ≠ 0) :
    Squarefree (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ : k[X]) := by
  set f : k[X] := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ with hfdef
  have hf3 : f.natDegree = 3 := by rw [hfdef]; compute_degree!
  have hf0 : f ≠ 0 := by rintro hf; simp [hf] at hf3
  intro g hg2
  by_contra hgu
  have hg0 : g ≠ 0 := by rintro rfl; simp [hf0] at hg2
  have hdeg : g.natDegree = 1 := by
    have := natDegree_le_of_dvd hg2 hf0
    rw [natDegree_mul hg0 hg0, hf3] at this
    have h1 : g.natDegree ≠ 0 := fun h0 ↦ hgu <| by
      rw [natDegree_eq_zero] at h0
      obtain ⟨c, rfl⟩ := h0
      exact isUnit_C.mpr (Ne.isUnit (by rintro rfl; simp at hg0))
    omega
  obtain ⟨a, ha⟩ :=
    exists_root_of_degree_eq_one ((degree_eq_iff_natDegree_eq_of_pos one_pos).mpr hdeg)
  obtain ⟨q, hq⟩ : (X - C a) ^ 2 ∣ f := by
    rw [sq]
    exact (mul_dvd_mul (dvd_iff_isRoot.mpr ha) (dvd_iff_isRoot.mpr ha)).trans hg2
  have h0 : a ^ 3 + W.a₂ * a ^ 2 + W.a₄ * a + W.a₆ = 0 := by
    have hfa : f.eval a = a ^ 3 + W.a₂ * a ^ 2 + W.a₄ * a + W.a₆ := by simp [hfdef]
    rw [← hfa]
    simp [hq]
  have h1 : 3 * a ^ 2 + 2 * W.a₂ * a + W.a₄ = 0 := by
    have hf'a : (derivative f).eval a = 3 * a ^ 2 + 2 * W.a₂ * a + W.a₄ := by
      simp [hfdef]; ring
    rw [← hf'a]
    simp [hq, derivative_mul, derivative_pow]
  refine hg (h.genus_eq_zero_of_isSingular hF hP (x₀ := a) (y₀ := 0) ?_)
  rw [Affine.isSingular_iff', Affine.equation_iff, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF]
  refine ⟨by linear_combination -h0, by linear_combination -h1, by ring⟩
theorem a₆_ne_zero_of_isCharTwoJNeZeroNF [W.IsCharTwoJNeZeroNF] (hF : IsFunctionField k F)
    (hP : P.degree = 1) (hg : genus k F ≠ 0) : W.a₆ ≠ 0 := fun h₆ ↦
  hg (h.genus_eq_zero_of_isSingular hF hP ((Affine.isSingular_zero _).mpr
    ⟨h₆, a₄_of_isCharTwoJNeZeroNF W, a₃_of_isCharTwoJNeZeroNF W⟩))
end Place.IsWeierstrassCoordinates
namespace Place
theorem exists_isWeierstrassCoordinates_isElliptic_of_genus_eq_one [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1)
    {P : Place k F} (hP : P.degree = 1) :
    ∃ (W : WeierstrassCurve k) (x y : F), W.IsElliptic ∧ P.IsWeierstrassCoordinates W x y := by
  obtain ⟨W, x, y, h⟩ := P.exists_isWeierstrassCoordinates_of_genus_eq_one hF hex hg hP
  exact ⟨W, x, y, h.isElliptic hF hP (by omega), h⟩
end Place
theorem IsEllipticFunctionField.exists_isWeierstrassCoordinates_isElliptic [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (he : IsEllipticFunctionField k F) :
    ∃ (P : Place k F) (W : WeierstrassCurve k) (x y : F),
      P.degree = 1 ∧ W.IsElliptic ∧ P.IsWeierstrassCoordinates W x y := by
  obtain ⟨P, hP⟩ := he.exists_place_degree_eq_one hF hex
  obtain ⟨W, x, y, hW, h⟩ :=
    P.exists_isWeierstrassCoordinates_isElliptic_of_genus_eq_one hF hex he.genus_eq_one hP
  exact ⟨P, W, x, y, hP, hW, h⟩
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Lift
section
open scoped IntermediateField RatFunc
section
section
open Polynomial
open scoped IntermediateField
namespace WeierstrassCurve.Affine
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {W : Affine K} {x y : L}
private theorem evalAlgHom_injective (h : (W⁄L).toAffine.Equation x y)
    (hx : Transcendental K x) : Function.Injective (CoordinateRing.evalAlgHom h) :=
  CoordinateRing.algHom_injective _ <| by
    rwa [CoordinateRing.mk, AdjoinRoot.mk_C, CoordinateRing.evalAlgHom_of_X]
noncomputable def functionFieldLift (h : (W⁄L).toAffine.Equation x y)
    (hx : Transcendental K x) : W.FunctionField →ₐ[K] L :=
  IsFractionRing.liftAlgHom (evalAlgHom_injective h hx)
@[simp]
theorem functionFieldLift_algebraMap (h : (W⁄L).toAffine.Equation x y)
    (hx : Transcendental K x) (z : W.CoordinateRing) :
    functionFieldLift h hx (algebraMap W.CoordinateRing W.FunctionField z) =
      CoordinateRing.evalAlgHom h z := by
  simp [functionFieldLift, IsFractionRing.liftAlgHom_apply]
@[simp]
theorem functionFieldLift_genericX (h : (W⁄L).toAffine.Equation x y)
    (hx : Transcendental K x) : functionFieldLift h hx W.genericX = x := by
  rw [genericX_def, functionFieldLift_algebraMap, CoordinateRing.mk, AdjoinRoot.mk_C,
    CoordinateRing.evalAlgHom_of_X]
@[simp]
theorem functionFieldLift_genericY (h : (W⁄L).toAffine.Equation x y)
    (hx : Transcendental K x) : functionFieldLift h hx W.genericY = y := by
  rw [genericY_def, functionFieldLift_algebraMap, CoordinateRing.mk, AdjoinRoot.mk_X,
    CoordinateRing.evalAlgHom_root]
theorem eq_functionFieldLift (h : (W⁄L).toAffine.Equation x y) (hx : Transcendental K x)
    (f : W.FunctionField →ₐ[K] L) (hfx : f W.genericX = x) (hfy : f W.genericY = y) :
    f = functionFieldLift h hx :=
  AlgHom.toRingHom_injective <| FunctionField.ringHom_ext (fun a ↦ by simp)
    (by simp [hfx]) (by simp [hfy])
@[simp]
theorem fieldRange_functionFieldLift (h : (W⁄L).toAffine.Equation x y)
    (hx : Transcendental K x) : (functionFieldLift h hx).fieldRange = K⟮x, y⟯ := by
  rw [fieldRange_eq_adjoin_genericX_genericY, functionFieldLift_genericX,
    functionFieldLift_genericY]
noncomputable def functionFieldEquivOfAdjoinEqTop (h : (W⁄L).toAffine.Equation x y)
    (hx : Transcendental K x) (hxy : K⟮x, y⟯ = ⊤) : W.FunctionField ≃ₐ[K] L :=
  AlgEquiv.ofBijective (functionFieldLift h hx)
    ⟨(functionFieldLift h hx).toRingHom.injective, fun z ↦ by
      have hz : z ∈ (functionFieldLift h hx).fieldRange := by
        rw [fieldRange_functionFieldLift, hxy]
        trivial
      exact hz⟩
@[simp]
theorem coe_functionFieldEquivOfAdjoinEqTop (h : (W⁄L).toAffine.Equation x y)
    (hx : Transcendental K x) (hxy : K⟮x, y⟯ = ⊤) :
    ⇑(functionFieldEquivOfAdjoinEqTop h hx hxy) = functionFieldLift h hx := (rfl)
@[simp]
theorem functionFieldEquivOfAdjoinEqTop_symm_x (h : (W⁄L).toAffine.Equation x y)
    (hx : Transcendental K x) (hxy : K⟮x, y⟯ = ⊤) :
    (functionFieldEquivOfAdjoinEqTop h hx hxy).symm x = W.genericX := by
  rw [AlgEquiv.symm_apply_eq, coe_functionFieldEquivOfAdjoinEqTop, functionFieldLift_genericX]
@[simp]
theorem functionFieldEquivOfAdjoinEqTop_symm_y (h : (W⁄L).toAffine.Equation x y)
    (hx : Transcendental K x) (hxy : K⟮x, y⟯ = ⊤) :
    (functionFieldEquivOfAdjoinEqTop h hx hxy).symm y = W.genericY := by
  rw [AlgEquiv.symm_apply_eq, coe_functionFieldEquivOfAdjoinEqTop, functionFieldLift_genericY]
@[simp]
theorem functionFieldLift_invariantDifferentialDenom
    (h : (W⁄L).toAffine.Equation x y) (hx : Transcendental K x) :
    W.functionFieldLift h hx W.invariantDifferentialDenom =
      2 * y + algebraMap K L W.a₁ * x + algebraMap K L W.a₃ := by
  simp [invariantDifferentialDenom_def, map_ofNat]
@[simp]
theorem functionFieldEquivOfAdjoinEqTop_symm_two_mul_add
    (h : (W⁄L).toAffine.Equation x y) (hx : Transcendental K x) (hxy : K⟮x, y⟯ = ⊤) :
    (W.functionFieldEquivOfAdjoinEqTop h hx hxy).symm
        (2 * y + algebraMap K L W.a₁ * x + algebraMap K L W.a₃) =
      W.invariantDifferentialDenom := by
  rw [AlgEquiv.symm_apply_eq, coe_functionFieldEquivOfAdjoinEqTop,
    functionFieldLift_invariantDifferentialDenom]
open TauCeti
open scoped RatFunc
noncomputable def functionFieldRatFuncEquivOfAdjoinEqTop
    (h : (W⁄L).toAffine.Equation x y) (hx : Transcendental K x) (hxy : K⟮x, y⟯ = ⊤) :
    letI := ratFuncAlgebraOfTranscendental hx
    W.FunctionField ≃ₐ[RatFunc K] L :=
  letI := ratFuncAlgebraOfTranscendental hx
  letI := isScalarTower_ratFuncAlgebraOfTranscendental hx
  { W.functionFieldEquivOfAdjoinEqTop h hx hxy with
    commutes' r := by
      have hcomm := map_algebraMap_ratFuncAlgebraOfTranscendental
        (W.functionFieldEquivOfAdjoinEqTop h hx hxy)
        (W.functionFieldEquivOfAdjoinEqTop h hx hxy).injective
        (transcendental_genericX W) r
      rw [ratFuncAlgebraOfTranscendental_eq_liftAlgebra
          (transcendental_genericX W)
          (genericX_eq_algebraMap W).symm] at hcomm
      refine hcomm.trans ?_
      congr! 2
      simp }
@[simp]
theorem restrictScalars_functionFieldRatFuncEquivOfAdjoinEqTop
    (h : (W⁄L).toAffine.Equation x y) (hx : Transcendental K x) (hxy : K⟮x, y⟯ = ⊤) :
    letI := ratFuncAlgebraOfTranscendental hx
    letI := isScalarTower_ratFuncAlgebraOfTranscendental hx
    (functionFieldRatFuncEquivOfAdjoinEqTop h hx hxy).restrictScalars K =
      W.functionFieldEquivOfAdjoinEqTop h hx hxy :=
  (rfl)
@[simp]
theorem restrictScalars_symm_functionFieldRatFuncEquivOfAdjoinEqTop
    (h : (W⁄L).toAffine.Equation x y) (hx : Transcendental K x) (hxy : K⟮x, y⟯ = ⊤) :
    letI := ratFuncAlgebraOfTranscendental hx
    letI := isScalarTower_ratFuncAlgebraOfTranscendental hx
    (functionFieldRatFuncEquivOfAdjoinEqTop h hx hxy).symm.restrictScalars K =
      (W.functionFieldEquivOfAdjoinEqTop h hx hxy).symm :=
  (rfl)
end WeierstrassCurve.Affine
end
namespace TauCeti
open WeierstrassCurve
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
section Equation
variable {W : WeierstrassCurve k} {x y : F}
theorem isFunctionField_of_equation (h : (W.baseChange F).toAffine.Equation x y)
    (hx : Transcendental k x) (hxy : k⟮x, y⟯ = ⊤) : IsFunctionField k F := by
  let _ := ratFuncAlgebraOfTranscendental hx
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental hx
  have := isFunctionField_iff_functionField.mp W.toAffine.isFunctionField
  exact isFunctionField_iff_functionField.mpr
    (W.toAffine.functionFieldRatFuncEquivOfAdjoinEqTop h hx hxy).toLinearEquiv.finiteDimensional
variable [W.IsElliptic]
theorem two_mul_add_ne_zero_of_equation (h : (W.baseChange F).toAffine.Equation x y)
    (hx : Transcendental k x) :
    2 * y + algebraMap k F W.a₁ * x + algebraMap k F W.a₃ ≠ 0 := by
  rw [← Affine.functionFieldLift_invariantDifferentialDenom h hx]
  exact (map_ne_zero _).mpr W.toAffine.invariantDifferentialDenom_ne_zero
theorem isSeparable_adjoin_x_of_equation (h : (W.baseChange F).toAffine.Equation x y)
    (hx : Transcendental k x) (hxy : k⟮x, y⟯ = ⊤) : Algebra.IsSeparable k⟮x⟯ F := by
  let _ := ratFuncAlgebraOfTranscendental hx
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental hx
  rw [← algebraMap_ratFuncAlgebraOfTranscendental_X hx, isSeparable_adjoin_algebraMap_X_iff]
  have := W.toAffine.isSeparable_functionField (RatFunc k)
  exact Algebra.IsSeparable.of_equiv_equiv (RingEquiv.refl (RatFunc k))
    (W.toAffine.functionFieldRatFuncEquivOfAdjoinEqTop h hx hxy).toRingEquiv
    (RingHom.ext fun r ↦
      ((W.toAffine.functionFieldRatFuncEquivOfAdjoinEqTop h hx hxy).commutes r).symm)
end Equation
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Model
section
open scoped IntermediateField RatFunc
section
open WeierstrassCurve Polynomial
namespace TauCeti
open AlgebraicGeometry
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
namespace Place
theorem isWeierstrassCoordinates_infinity (W : WeierstrassCurve k) :
    (infinity W.toAffine).IsWeierstrassCoordinates W W.toAffine.genericX W.toAffine.genericY where
  ord_x := by
    rw [ord_def, valuation_infinity, Affine.genericX_def, Affine.CoordinateRing.mk_C_eq_algebraMap,
      Affine.infinityPlace.X, WithZero.log_exp]
  ord_x_nonneg _ hQ := by
    rw [Affine.genericX_def, ← mem_integers_iff_ord_nonneg, mem_integers_iff]
    exact valuation_algebraMap_le_one_of_ne_infinity hQ _
  ord_y := by
    rw [ord_def, valuation_infinity, Affine.genericY_def, Affine.infinityPlace.mk_Y,
      WithZero.log_exp]
  ord_y_nonneg _ hQ := by
    rw [Affine.genericY_def, ← mem_integers_iff_ord_nonneg, mem_integers_iff]
    exact valuation_algebraMap_le_one_of_ne_infinity hQ _
  equation := W.toAffine.equation_genericX_genericY
variable {W : WeierstrassCurve k} {x y : F}
theorem isWeierstrassCoordinates_map_infinity (h : (W.baseChange F).toAffine.Equation x y)
    (hx : Transcendental k x) (hxy : k⟮x, y⟯ = ⊤) :
    ((infinity W.toAffine).map (W.toAffine.functionFieldEquivOfAdjoinEqTop h hx hxy)
      ).IsWeierstrassCoordinates W x y := by
  simpa using (isWeierstrassCoordinates_infinity W).map
    (W.toAffine.functionFieldEquivOfAdjoinEqTop h hx hxy)
theorem exists_isWeierstrassCoordinates_of_equation (h : (W.baseChange F).toAffine.Equation x y)
    (hx : Transcendental k x) (hxy : k⟮x, y⟯ = ⊤) :
    ∃ P : Place k F, P.degree = 1 ∧ P.IsWeierstrassCoordinates W x y :=
  ⟨_, by rw [degree_map, degree_infinity], isWeierstrassCoordinates_map_infinity h hx hxy⟩
namespace IsWeierstrassCoordinates
variable {P : Place k F} (h : P.IsWeierstrassCoordinates W x y)
include h
theorem map_infinity_functionFieldEquivOfAdjoinEqTop (hxy : k⟮x, y⟯ = ⊤) :
    (infinity W.toAffine).map
        (W.toAffine.functionFieldEquivOfAdjoinEqTop h.equation h.transcendental_x hxy) = P :=
  (isWeierstrassCoordinates_map_infinity h.equation h.transcendental_x
    hxy).eq_of_isWeierstrassCoordinates h
@[simp]
theorem map_symm_functionFieldEquivOfAdjoinEqTop (hxy : k⟮x, y⟯ = ⊤) :
    P.map (W.toAffine.functionFieldEquivOfAdjoinEqTop h.equation h.transcendental_x hxy).symm =
      infinity W.toAffine := by
  rw [← mapEquiv_symm_apply, Equiv.symm_apply_eq, mapEquiv_apply,
    h.map_infinity_functionFieldEquivOfAdjoinEqTop hxy]
end IsWeierstrassCoordinates
end Place
section Elliptic
variable {W : WeierstrassCurve k} [W.IsElliptic] {x y : F}
theorem genus_eq_one_of_equation (h : (W.baseChange F).toAffine.Equation x y)
    (hx : Transcendental k x) (hxy : k⟮x, y⟯ = ⊤) : genus k F = 1 := by
  rw [genus_eq_of_ringEquiv (RingEquiv.refl k)
    (W.toAffine.functionFieldEquivOfAdjoinEqTop h hx hxy).toRingEquiv fun c ↦ by simp]
  exact W.toAffine.genus_functionField
theorem isIntegrallyClosedIn_of_equation (h : (W.baseChange F).toAffine.Equation x y)
    (hx : Transcendental k x) (hxy : k⟮x, y⟯ = ⊤) : IsIntegrallyClosedIn k F :=
  (W.toAffine.functionFieldEquivOfAdjoinEqTop h hx hxy).isIntegrallyClosedIn.mp
    W.toAffine.isIntegrallyClosedIn_functionField
theorem isEllipticFunctionField_of_equation (h : (W.baseChange F).toAffine.Equation x y)
    (hx : Transcendental k x) (hxy : k⟮x, y⟯ = ⊤) : IsEllipticFunctionField k F := by
  obtain ⟨P, hP, -⟩ := Place.exists_isWeierstrassCoordinates_of_equation h hx hxy
  exact ⟨genus_eq_one_of_equation h hx hxy, WeilDivisor.ofPoint P, by
    rw [Divisor.degree_ofPoint, hP, Nat.cast_one]⟩
namespace Place.IsWeierstrassCoordinates
variable {P : Place k F}
theorem genus_eq_one (h : P.IsWeierstrassCoordinates W x y) (hF : IsFunctionField k F)
    (hP : P.degree = 1) : genus k F = 1 :=
  genus_eq_one_of_equation h.equation h.transcendental_x (h.adjoin_eq_top hF hP)
theorem two_mul_add_ne_zero (h : P.IsWeierstrassCoordinates W x y) :
    2 * y + algebraMap k F W.a₁ * x + algebraMap k F W.a₃ ≠ 0 :=
  two_mul_add_ne_zero_of_equation h.equation h.transcendental_x
theorem isSeparable_adjoin_x (h : P.IsWeierstrassCoordinates W x y) (hF : IsFunctionField k F)
    (hP : P.degree = 1) : Algebra.IsSeparable k⟮x⟯ F :=
  isSeparable_adjoin_x_of_equation h.equation h.transcendental_x (h.adjoin_eq_top hF hP)
end Place.IsWeierstrassCoordinates
end Elliptic
theorem Place.IsWeierstrassCoordinates.isElliptic_iff_genus_eq_one [PerfectField k]
    {P : Place k F} {W : WeierstrassCurve k} {x y : F} (h : P.IsWeierstrassCoordinates W x y)
    (hF : IsFunctionField k F) (hP : P.degree = 1) : W.IsElliptic ↔ genus k F = 1 :=
  ⟨fun _ ↦ h.genus_eq_one hF hP, fun hg ↦ h.isElliptic hF hP (by omega)⟩
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IsElliptic
section
section
open scoped IntermediateField
namespace TauCeti
namespace Isogeny
variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
private theorem isElliptic_of_perfectField [PerfectField F] [W₂.IsElliptic]
    (φ : Isogeny W₁ W₂) : W₁.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  intro hΔ
  obtain ⟨x₀, y₀, hs⟩ := WeierstrassCurve.Affine.exists_isSingular_of_Δ_eq_zero W₁ hΔ
  have hW := Place.isWeierstrassCoordinates_infinity (W₁ : WeierstrassCurve F)
  set z : W₁.FunctionField := (W₁.genericY - algebraMap F W₁.FunctionField y₀) /
    (W₁.genericX - algebraMap F W₁.FunctionField x₀)
  let e : RatFunc F ≃ₐ[F] W₁.FunctionField :=
    (RatFunc.algEquivOfTranscendental z
      (hW.transcendental_div_of_isSingular W₁.isFunctionField Place.degree_infinity hs)).trans
      ((IntermediateField.equivOfEq (hW.adjoin_div_eq_top_of_isSingular W₁.isFunctionField
        Place.degree_infinity hs)).trans IntermediateField.topEquiv)
  have : Algebra.Transcendental F W₂.FunctionField :=
    ⟨_, (Place.isWeierstrassCoordinates_infinity (W₂ : WeierstrassCurve F)).transcendental_x⟩
  have hgenus := genus_eq_zero_of_algHom_ratFunc (e.symm.toAlgHom.comp φ.fieldPullback)
  rw [WeierstrassCurve.Affine.genus_functionField] at hgenus
  exact one_ne_zero hgenus
theorem isElliptic [W₂.IsElliptic] (φ : Isogeny W₁ W₂) : W₁.IsElliptic := by
  have := isElliptic_of_perfectField (φ.map (algebraMap F (AlgebraicClosure F)))
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero] at this ⊢
  simpa using this
end Isogeny
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.FrobeniusTower
section
section
open Polynomial WeierstrassCurve IntermediateField
open scoped RatFunc
namespace WeierstrassCurve.Affine
variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)
variable [Finite K]
private theorem frobeniusAlgHom_apply_X :
    letI := Fintype.ofFinite K
    (FiniteField.frobeniusAlgHom K W.FunctionField)
        (algebraMap K[X] W.FunctionField X) =
      algebraMap K[X] W.FunctionField X ^ Nat.card K := by
  let _ := Fintype.ofFinite K
  rw [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card]
theorem relfinrank_fieldRange_frobeniusAlgHom :
    letI := Fintype.ofFinite K
    relfinrank (ratFuncAdjoinXPowRange W (Nat.card K))
      (FiniteField.frobeniusAlgHom K W.FunctionField).fieldRange = 2 := by
  let _ := Fintype.ofFinite K
  rw [ratFuncAdjoinXPowRange_eq_map_ratFuncRange W _ (frobeniusAlgHom_apply_X W),
    WeierstrassCurve.Affine.relfinrank_map_ratFuncRange_fieldRange]
@[simp]
theorem finrank_fieldRange_frobeniusAlgHom :
    letI := Fintype.ofFinite K
    Module.finrank (FiniteField.frobeniusAlgHom K W.FunctionField).fieldRange
      W.FunctionField = Nat.card K := by
  let _ := Fintype.ofFinite K
  exact finrank_fieldRange_of_apply_X_eq_pow W _ (frobeniusAlgHom_apply_X W)
end WeierstrassCurve.Affine
end
end

-- TauCeti.FieldTheory.Finite.Frobenius
section
section
namespace TauCeti.FiniteField
theorem sub_pow_natCard (K A : Type*) [Field K] [Finite K] [CommRing A] [Algebra K A] (x y : A) :
    (x - y) ^ Nat.card K = x ^ Nat.card K - y ^ Nat.card K := by
  let _ := Fintype.ofFinite K
  simpa only [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card] using
    map_sub (FiniteField.frobeniusAlgHom K A) x y
variable (K A : Type*) [Field K] [Fintype K] [CommRing A] [Algebra K A]
theorem frobeniusAlgHom_pow_apply (n : ℕ) (x : A) :
    ((FiniteField.frobeniusAlgHom K A) ^ n) x = x ^ (Nat.card K) ^ n := by
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate,
    Nat.card_eq_fintype_card]
def frobeniusFixedSubalgebra (n : ℕ) : Subalgebra K A :=
  AlgHom.equalizer ((FiniteField.frobeniusAlgHom K A) ^ n) (AlgHom.id K A)
theorem frobeniusFixedSubalgebra_def (n : ℕ) :
    frobeniusFixedSubalgebra K A n =
      AlgHom.equalizer ((FiniteField.frobeniusAlgHom K A) ^ n) (AlgHom.id K A) := by
  rw [frobeniusFixedSubalgebra]
variable {K A}
@[simp]
theorem mem_frobeniusFixedSubalgebra {n : ℕ} {a : A} :
    a ∈ frobeniusFixedSubalgebra K A n ↔ a ^ (Nat.card K) ^ n = a := by
  rw [frobeniusFixedSubalgebra, AlgHom.mem_equalizer, frobeniusAlgHom_pow_apply, AlgHom.coe_id,
    id_eq]
theorem finite_frobeniusFixedSubalgebra [IsDomain A] {n : ℕ} (hn : n ≠ 0) :
    Finite (frobeniusFixedSubalgebra K A n) := by
  have hq : 1 < Nat.card K ^ n := Nat.one_lt_pow hn Finite.one_lt_card
  refine Set.Finite.to_subtype ((Polynomial.finite_setOfPred_isRoot
    (Polynomial.X_pow_sub_X_ne_zero (R := A) hq)).subset fun a ha => ?_)
  rw [SetLike.mem_coe, mem_frobeniusFixedSubalgebra] at ha
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, ha, sub_self]
variable {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
theorem isPurelyInseparable_fieldRange_frobeniusAlgHom :
    IsPurelyInseparable (FiniteField.frobeniusAlgHom K L).fieldRange L := by
  obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' K
  have : ExpChar K p := .prime hp
  rw [isPurelyInseparable_iff_pow_mem _ p]
  intro x
  use n
  refine ⟨⟨x ^ p ^ (n : ℕ), ?_⟩, IntermediateField.algebraMap_apply _ _⟩
  rw [AlgHom.mem_fieldRange]
  use x
  rw [FiniteField.coe_frobeniusAlgHom, hcard]
section Involutive
variable {K : Type*} [Field K] [Finite K] {p : ℕ} [Fact p.Prime] [CharP K p]
theorem frobeniusEquiv_involutive (hK : Nat.card K = p ^ 2) :
    Function.Involutive (frobeniusEquiv K p) := by
  let := Fintype.ofFinite K
  have hcard : Fintype.card K = p ^ 2 := Nat.card_eq_fintype_card.symm.trans hK
  intro x
  simpa only [coe_frobeniusEquiv, pow_two, RingHom.mul_def, RingHom.comp_apply, RingHom.one_def,
    RingHom.id_apply] using DFunLike.congr_fun (FiniteField.frobenius_pow hcard) x
theorem iterateFrobenius_involutive {n : ℕ} (hK : Nat.card K = p ^ (n * 2)) :
    Function.Involutive (iterateFrobenius K p n) := by
  let := Fintype.ofFinite K
  intro x
  rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, ← mul_two, ← hK,
    Nat.card_eq_fintype_card, FiniteField.pow_card]
end Involutive
end TauCeti.FiniteField
end
end
