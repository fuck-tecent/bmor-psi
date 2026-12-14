import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book015Valuation
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book016Valuation

-- ValuedFieldTheory.Valuation.DiscreteValuationField.Extensions
section
namespace ValuationTheory

noncomputable section

universe u v w x

namespace DiscreteValuationField
namespace ValuedExtension

variable {K : Type u} {L : Type w} [Field K] [Field L]
variable [Algebra K L] [FiniteDimensional K L]
variable (base : DVF.{u, v} K) (target : DVF.{w, x} L)
variable [base.valuation.HasExtension target.valuation]

def degree (_base : DVF.{u, v} K) (_target : DVF.{w, x} L) : ℕ :=
  Module.finrank K L

omit [FiniteDimensional K L]
    [base.valuation.HasExtension target.valuation] in

@[simp] theorem degree_eq_finrank :
    degree base target = Module.finrank K L :=
  rfl

noncomputable def ramificationIndex : ℕ :=
  Ideal.ramificationIdx'
    (base.maximalIdeal : Ideal base.valuationSubring)
    (target.maximalIdeal : Ideal target.valuationSubring)

noncomputable def residueDegree : ℕ :=
  (target.maximalIdeal : Ideal target.valuationSubring).inertiaDeg
    base.valuationSubring

def integerMap :
    base.valuationSubring →+* target.valuationSubring :=
  algebraMap base.valuationSubring target.valuationSubring

omit [FiniteDimensional K L] in

theorem integerMap_injective :
    Function.Injective (integerMap base target) := by
  change Function.Injective
    (algebraMap base.valuation.valuationSubring
      target.valuation.valuationSubring)
  exact Valuation.HasExtension.algebraMap_injective
    (vK := base.valuation) (vA := target.valuation)

omit [FiniteDimensional K L] in

@[simp] theorem integerMap_apply (a : base.valuationSubring) :
    (((integerMap base target) a : target.valuationSubring) : L) =
      algebraMap K L (a : K) := by
  change ((algebraMap base.valuation.valuationSubring
    target.valuation.valuationSubring) a : L) = algebraMap K L (a : K)
  rfl

omit [FiniteDimensional K L] in

theorem algebraMap_mem_valuationSubring_iff (a : K) :
    algebraMap K L a ∈ target.valuation.valuationSubring ↔
      a ∈ base.valuation.valuationSubring := by
  rw [target.mem_valuationSubring_iff, base.mem_valuationSubring_iff]
  exact Valuation.HasExtension.val_map_le_one_iff
    (vR := base.valuation) (vA := target.valuation) a

omit [FiniteDimensional K L] in

theorem integerMap_mem_maximalIdeal_iff (a : base.valuationSubring) :
    integerMap base target a ∈ target.maximalIdeal ↔
      a ∈ base.maximalIdeal := by
  rw [target.mem_maximalIdeal_iff (integerMap base target a),
    base.mem_maximalIdeal_iff a, integerMap_apply base target a]
  exact Valuation.HasExtension.val_map_lt_one_iff
    (vR := base.valuation) (vA := target.valuation) (a : K)

omit [FiniteDimensional K L] in

theorem integerMap_not_mem_maximalIdeal_iff (a : base.valuationSubring) :
    integerMap base target a ∉ target.maximalIdeal ↔
      a ∉ base.maximalIdeal :=
  not_congr (integerMap_mem_maximalIdeal_iff base target a)

omit [FiniteDimensional K L] in

theorem integerMap_isUnit_iff (a : base.valuationSubring) :
    IsUnit (integerMap base target a) ↔ IsUnit a := by
  rw [← IsLocalRing.notMem_maximalIdeal,
    ← IsLocalRing.notMem_maximalIdeal]
  exact integerMap_not_mem_maximalIdeal_iff base target a

omit [FiniteDimensional K L] in

theorem maximalIdeal_comap_integerMap_eq :
    target.maximalIdeal.comap (integerMap base target) =
      base.maximalIdeal := by
  ext a
  exact integerMap_mem_maximalIdeal_iff base target a

omit [FiniteDimensional K L] in

theorem maximalIdeal_map_integerMap_ne_bot :
    Ideal.map (integerMap base target) base.maximalIdeal ≠ ⊥ := by
  intro h
  exact base.maximalIdeal_ne_bot
    ((Ideal.map_eq_bot_iff_of_injective
      (integerMap_injective base target)).1 h)

omit [FiniteDimensional K L] in

theorem maximalIdeal_map_integerMap_le :
    Ideal.map (integerMap base target) base.maximalIdeal ≤
      target.maximalIdeal := by
  rw [Ideal.map_le_iff_le_comap,
    maximalIdeal_comap_integerMap_eq base target]

omit [FiniteDimensional K L] in

theorem residueField_ringChar_eq_of_hasExtension :
    ringChar target.residueField = ringChar base.residueField :=
  (Algebra.ringChar_eq base.residueField target.residueField).symm

def residueMap :
    base.residueField →+* target.residueField :=
  algebraMap base.residueField target.residueField

omit [FiniteDimensional K L] in

@[simp] theorem residueMap_residue (a : base.valuationSubring) :
    residueMap base target (base.residueMap a) =
      target.residueMap (integerMap base target a) := by
  change
    (algebraMap
      (IsLocalRing.ResidueField base.valuation.valuationSubring)
      (IsLocalRing.ResidueField target.valuation.valuationSubring))
      (IsLocalRing.residue base.valuation.valuationSubring a) =
    IsLocalRing.residue target.valuation.valuationSubring
      ((algebraMap base.valuation.valuationSubring
        target.valuation.valuationSubring) a)
  rfl

omit [FiniteDimensional K L] in

theorem residueMap_injective :
    Function.Injective (residueMap base target) := by
  change Function.Injective
    (algebraMap
      (IsLocalRing.ResidueField base.valuation.valuationSubring)
      (IsLocalRing.ResidueField target.valuation.valuationSubring))
  rw [ValuationTheory.DiscreteValuationField.ResidueField.algebraMap_eq_map_algebraMap]
  exact ValuationTheory.DiscreteValuationField.ResidueField.map_algebraMap_injective

omit [FiniteDimensional K L] in

theorem residueMap_eq_zero_iff (z : base.residueField) :
    residueMap base target z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    exact residueMap_injective base target (by simpa using hz)
  · rintro rfl
    exact map_zero (residueMap base target)

omit [FiniteDimensional K L] in

theorem residueMap_ne_zero_iff (z : base.residueField) :
    residueMap base target z ≠ 0 ↔ z ≠ 0 :=
  not_congr (residueMap_eq_zero_iff base target z)

omit [FiniteDimensional K L] in

theorem residueMap_eq_iff (a b : base.residueField) :
    residueMap base target a = residueMap base target b ↔ a = b := by
  constructor
  · intro h
    exact residueMap_injective base target h
  · rintro rfl
    rfl

omit [FiniteDimensional K L] in

theorem residueMap_eq_one_iff (a : base.residueField) :
    residueMap base target a = 1 ↔ a = 1 := by
  rw [← map_one (residueMap base target),
    residueMap_eq_iff base target a 1]

omit [FiniteDimensional K L] in

theorem residueMap_bijective_of_surjective
    (hSurj : Function.Surjective (residueMap base target)) :
    Function.Bijective (residueMap base target) :=
  ⟨residueMap_injective base target, hSurj⟩

omit [FiniteDimensional K L] in

noncomputable def residueFieldEquivOfSurjective
    (hSurj : Function.Surjective (residueMap base target)) :
    base.residueField ≃+* target.residueField :=
  RingEquiv.ofBijective (residueMap base target)
    (residueMap_bijective_of_surjective base target hSurj)

omit [FiniteDimensional K L] in

@[simp] theorem residueFieldEquivOfSurjective_apply
    (hSurj : Function.Surjective (residueMap base target))
    (z : base.residueField) :
    residueFieldEquivOfSurjective base target hSurj z =
      residueMap base target z :=
  rfl

omit [FiniteDimensional K L] in

@[simp] theorem residueFieldEquivOfSurjective_symm_apply_residueMap
    (hSurj : Function.Surjective (residueMap base target))
    (z : base.residueField) :
    (residueFieldEquivOfSurjective base target hSurj).symm
        (residueMap base target z) = z := by
  simpa using
    (residueFieldEquivOfSurjective base target hSurj).symm_apply_apply z

omit [FiniteDimensional K L] in

@[simp] theorem residueMap_residueFieldEquivOfSurjective_symm_apply
    (hSurj : Function.Surjective (residueMap base target))
    (z : target.residueField) :
    residueMap base target
        ((residueFieldEquivOfSurjective base target hSurj).symm z) = z :=
  (residueFieldEquivOfSurjective base target hSurj).apply_symm_apply z

omit [FiniteDimensional K L] in

theorem residueMap_residue_eq_zero_iff (a : base.valuationSubring) :
    residueMap base target (base.residueMap a) = 0 ↔
      a ∈ base.maximalIdeal := by
  rw [residueMap_eq_zero_iff base target,
    base.residue_eq_zero_iff]

omit [FiniteDimensional K L] in

theorem residueMap_residue_ne_zero_iff (a : base.valuationSubring) :
    residueMap base target (base.residueMap a) ≠ 0 ↔
      a ∉ base.maximalIdeal :=
  not_congr (residueMap_residue_eq_zero_iff base target a)

omit [FiniteDimensional K L] in

theorem residueMap_residue_ne_zero_iff_isUnit
    (a : base.valuationSubring) :
    residueMap base target (base.residueMap a) ≠ 0 ↔ IsUnit a :=
  (residueMap_residue_ne_zero_iff base target a).trans
    (IsLocalRing.notMem_maximalIdeal (x := a))

omit [FiniteDimensional K L] in

theorem residueMap_residue_eq_iff (a b : base.valuationSubring) :
    residueMap base target (base.residueMap a) =
        residueMap base target (base.residueMap b) ↔
      base.residueMap a = base.residueMap b :=
  residueMap_eq_iff base target (base.residueMap a) (base.residueMap b)

omit [FiniteDimensional K L] in

theorem residueMap_residue_eq_target_residue_iff_sub_mem_maximalIdeal
    (a : base.valuationSubring) (b : target.valuationSubring) :
    residueMap base target (base.residueMap a) = target.residueMap b ↔
      integerMap base target a - b ∈ target.maximalIdeal := by
  rw [residueMap_residue base target]
  exact
    ValuationTheory.DiscreteValuationField.ResidueField.residue_eq_residue_iff_sub_mem_maximalIdeal
      (R := target.valuationSubring) (integerMap base target a) b

omit [FiniteDimensional K L] in

theorem target_residue_eq_residueMap_residue_iff_sub_mem_maximalIdeal
    (b : target.valuationSubring) (a : base.valuationSubring) :
    target.residueMap b = residueMap base target (base.residueMap a) ↔
      b - integerMap base target a ∈ target.maximalIdeal := by
  rw [residueMap_residue base target]
  exact
    ValuationTheory.DiscreteValuationField.ResidueField.residue_eq_residue_iff_sub_mem_maximalIdeal
      (R := target.valuationSubring) b (integerMap base target a)

omit [FiniteDimensional K L] in

theorem target_residue_integerMap_eq_zero_iff
    (a : base.valuationSubring) :
    target.residueMap (integerMap base target a) = 0 ↔
      a ∈ base.maximalIdeal := by
  rw [← residueMap_residue base target a,
    residueMap_residue_eq_zero_iff base target]

omit [FiniteDimensional K L] in

theorem target_residue_integerMap_ne_zero_iff
    (a : base.valuationSubring) :
    target.residueMap (integerMap base target a) ≠ 0 ↔
      a ∉ base.maximalIdeal :=
  not_congr (target_residue_integerMap_eq_zero_iff base target a)

omit [FiniteDimensional K L] in

theorem target_residue_integerMap_ne_zero_iff_isUnit
    (a : base.valuationSubring) :
    target.residueMap (integerMap base target a) ≠ 0 ↔ IsUnit a :=
  (target_residue_integerMap_ne_zero_iff base target a).trans
    (IsLocalRing.notMem_maximalIdeal (x := a))

omit [FiniteDimensional K L] in

theorem target_residue_integerMap_ne_zero_iff_integerMap_isUnit
    (a : base.valuationSubring) :
    target.residueMap (integerMap base target a) ≠ 0 ↔
      IsUnit (integerMap base target a) :=
  target.residue_ne_zero_iff_isUnit (integerMap base target a)

omit [FiniteDimensional K L] in

theorem target_residue_integerMap_ne_zero_iff_base_residue_ne_zero
    (a : base.valuationSubring) :
    target.residueMap (integerMap base target a) ≠ 0 ↔
      base.residueMap a ≠ 0 :=
  (target_residue_integerMap_ne_zero_iff_isUnit base target a).trans
    (base.residue_ne_zero_iff_isUnit a).symm

omit [FiniteDimensional K L] in

theorem integerMap_isUnit_iff_target_residue_integerMap_ne_zero
    (a : base.valuationSubring) :
    IsUnit (integerMap base target a) ↔
      target.residueMap (integerMap base target a) ≠ 0 :=
  (target_residue_integerMap_ne_zero_iff_integerMap_isUnit
    base target a).symm

omit [FiniteDimensional K L] in

theorem integerMap_isUnit_iff_base_residue_ne_zero
    (a : base.valuationSubring) :
    IsUnit (integerMap base target a) ↔ base.residueMap a ≠ 0 :=
  (integerMap_isUnit_iff base target a).trans
    (base.residue_ne_zero_iff_isUnit a).symm

omit [FiniteDimensional K L] in

theorem target_residue_integerMap_eq_iff
    (a b : base.valuationSubring) :
    target.residueMap (integerMap base target a) =
        target.residueMap (integerMap base target b) ↔
      base.residueMap a = base.residueMap b := by
  rw [← residueMap_residue base target a,
    ← residueMap_residue base target b,
    residueMap_residue_eq_iff base target]

omit [FiniteDimensional K L] in

theorem target_residue_integerMap_eq_one_iff_base_residue_eq_one
    (a : base.valuationSubring) :
    target.residueMap (integerMap base target a) = 1 ↔
      base.residueMap a = 1 := by
  rw [← residueMap_residue base target a,
    residueMap_eq_one_iff base target]

def unitMap :
    base.valuationSubringˣ →* target.valuationSubringˣ :=
  Units.map (integerMap base target).toMonoidHom

omit [FiniteDimensional K L] in

@[simp] theorem unitMap_apply (a : base.valuationSubringˣ) :
    ((unitMap base target a : target.valuationSubringˣ) :
        target.valuationSubring) =
      integerMap base target (a : base.valuationSubring) :=
  rfl

omit [FiniteDimensional K L] in

theorem residueUnitsMap_injective :
    Function.Injective
      (Units.map (residueMap base target).toMonoidHom) :=
  Units.map_injective (residueMap_injective base target)

omit [FiniteDimensional K L] in

theorem residueUnitsMap_surjective_of_residueMap_surjective
    (hSurj : Function.Surjective (residueMap base target)) :
    Function.Surjective
      (Units.map (residueMap base target).toMonoidHom) := by
  intro y
  obtain ⟨z, hz⟩ := hSurj (y : target.residueField)
  have hz0 : z ≠ 0 := by
    intro h
    exact y.ne_zero (by simpa [h] using hz.symm)
  refine ⟨Units.mk0 z hz0, ?_⟩
  apply Units.ext
  simpa using hz

omit [FiniteDimensional K L] in

theorem residueUnitsMap_bijective_of_residueMap_surjective
    (hSurj : Function.Surjective (residueMap base target)) :
    Function.Bijective
      (Units.map (residueMap base target).toMonoidHom) :=
  ⟨residueUnitsMap_injective base target,
    residueUnitsMap_surjective_of_residueMap_surjective base target hSurj⟩

omit [FiniteDimensional K L] in

noncomputable def residueUnitsEquivOfResidueMapSurjective
    (hSurj : Function.Surjective (residueMap base target)) :
    base.residueFieldˣ ≃* target.residueFieldˣ :=
  MulEquiv.ofBijective (Units.map (residueMap base target).toMonoidHom)
    (residueUnitsMap_bijective_of_residueMap_surjective
      base target hSurj)

omit [FiniteDimensional K L] in

@[simp] theorem residueUnitsEquivOfResidueMapSurjective_apply
    (hSurj : Function.Surjective (residueMap base target))
    (a : base.residueFieldˣ) :
    residueUnitsEquivOfResidueMapSurjective base target hSurj a =
      Units.map (residueMap base target).toMonoidHom a :=
  rfl

omit [FiniteDimensional K L] in

@[simp] theorem residueFieldEquivOfSurjective_apply_residue
    (hSurj : Function.Surjective (residueMap base target))
    (a : base.valuationSubring) :
    residueFieldEquivOfSurjective base target hSurj (base.residueMap a) =
      target.residueMap (integerMap base target a) := by
  rw [residueFieldEquivOfSurjective_apply,
    residueMap_residue]

omit [FiniteDimensional K L] in

@[simp] theorem residueFieldEquivOfSurjective_symm_apply_target_residue
    (hSurj : Function.Surjective (residueMap base target))
    (a : base.valuationSubring) :
    (residueFieldEquivOfSurjective base target hSurj).symm
        (target.residueMap (integerMap base target a)) =
      base.residueMap a := by
  rw [← residueMap_residue base target,
    residueFieldEquivOfSurjective_symm_apply_residueMap]

def IsUnramified : Prop :=
  ramificationIndex base target = 1

def IsTotallyRamified : Prop :=
  residueDegree base target = 1

def IsDefectless : Prop :=
  degree base target =
    ramificationIndex base target * residueDegree base target

end ValuedExtension
end DiscreteValuationField
end
end ValuationTheory
end


-- ValuedFieldTheory.Valuation.DiscreteValuationField.ValuationExtension
section
namespace ValuationTheory

noncomputable section

universe u v w x y

namespace DiscreteValuationField
namespace ValuedExtension

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]

section EquivalentBase

variable {Gamma₁ Gamma₂ GammaL : Type*}
variable [LinearOrderedCommGroupWithZero Gamma₁]
variable [LinearOrderedCommGroupWithZero Gamma₂]
variable [LinearOrderedCommGroupWithZero GammaL]

theorem hasExtension_of_isEquiv_base
    {v₁ : Valuation K Gamma₁}
    {v₂ : Valuation K Gamma₂}
    {wL : Valuation L GammaL}
    (h : v₁.IsEquiv v₂) [v₂.HasExtension wL] :
    v₁.HasExtension wL where
  val_isEquiv_comap :=
    h.trans
      (Valuation.HasExtension.val_isEquiv_comap
        (vR := v₂) (vA := wL))

end EquivalentBase

section ComapAlongCompatibleEmbedding

variable {M : Type y} [Field M] [Algebra K M]
variable {GammaK GammaM : Type*}
variable [LinearOrderedCommGroupWithZero GammaK]
variable [LinearOrderedCommGroupWithZero GammaM]

theorem hasExtension_comap_of_algebraMap_compatible
    {vK : Valuation K GammaK}
    {vM : Valuation M GammaM}
    (ι : L →+* M)
    (hι :
      ι.comp (algebraMap K L) =
        algebraMap K M)
    [vK.HasExtension vM] :
    vK.HasExtension (vM.comap ι) where
  val_isEquiv_comap := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro a
    change
      vK a ≤ 1 ↔
        vM (ι (algebraMap K L a)) ≤ 1
    rw [show ι (algebraMap K L a) = algebraMap K M a by
      exact DFunLike.congr_fun hι a]
    exact
      (Valuation.HasExtension.val_map_le_one_iff
        (vR := vK) (vA := vM) a).symm

end ComapAlongCompatibleEmbedding

section LocalValuationSubringMap

variable (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)

theorem valuation_hasExtension_of_local_valuationSubring_map
    (f : base.valuationSubring →+* target.valuationSubring)
    [IsLocalHom f]
    (hcoe : ∀ z : base.valuationSubring,
      ((f z : target.valuationSubring) : L) =
        algebraMap K L (z : K)) :
    base.valuation.HasExtension target.valuation := by
  apply Valuation.HasExtension.ofComapInteger
  ext z
  change
    algebraMap K L z ∈ target.valuation.valuationSubring ↔
      z ∈ base.valuation.valuationSubring
  constructor
  · intro hzTarget
    by_contra hzBase
    have hz_ne : z ≠ 0 := by
      intro hz
      subst z
      exact hzBase base.valuation.valuationSubring.zero_mem
    have hinvNonunit :
        z⁻¹ ∈ base.valuation.valuationSubring.nonunits :=
      (base.valuation.valuationSubring.inv_mem_nonunits_iff).2
        (Or.inr hzBase)
    let zinverse : base.valuationSubring :=
      ⟨z⁻¹,
        base.valuation.valuationSubring.nonunits_subset hinvNonunit⟩
    have hzinverseMaximal :
        zinverse ∈ IsLocalRing.maximalIdeal base.valuationSubring := by
      apply
        base.valuation.valuationSubring.coe_mem_nonunits_iff.mp
      exact hinvNonunit
    have hmapMaximal :
        f zinverse ∈ IsLocalRing.maximalIdeal target.valuationSubring :=
      map_nonunit f zinverse hzinverseMaximal
    let ztarget : target.valuationSubring :=
      ⟨algebraMap K L z, hzTarget⟩
    have hproduct : f zinverse * ztarget = 1 := by
      apply Subtype.ext
      change
        ((f zinverse : target.valuationSubring) : L) *
            algebraMap K L z =
          1
      rw [hcoe]
      change algebraMap K L (z⁻¹) * algebraMap K L z = 1
      rw [← map_mul, inv_mul_cancel₀ hz_ne, map_one]
    have hone :
        (1 : target.valuationSubring) ∈
          IsLocalRing.maximalIdeal target.valuationSubring := by
      rw [← hproduct]
      exact
        (IsLocalRing.maximalIdeal target.valuationSubring).mul_mem_right
          ztarget hmapMaximal
    exact
      (IsLocalRing.maximalIdeal.isMaximal target.valuationSubring).isPrime.one_notMem
        hone
  · intro hzBase
    let zbase : base.valuationSubring := ⟨z, hzBase⟩
    have hzMap :
        ((f zbase : target.valuationSubring) : L) ∈
          target.valuation.valuationSubring :=
      (f zbase).property
    rwa [hcoe] at hzMap

theorem valuation_hasExtension_of_valuationSubring_equiv
    (e : base.valuationSubring ≃+* target.valuationSubring)
    (hcoe : ∀ z : base.valuationSubring,
      ((e z : target.valuationSubring) : L) =
        algebraMap K L (z : K)) :
    base.valuation.HasExtension target.valuation := by
  let : IsLocalHom e.toRingHom :=
    IsLocalHom.of_surjective e.toRingHom e.surjective
  exact
    valuation_hasExtension_of_local_valuationSubring_map
      base target e.toRingHom hcoe

end LocalValuationSubringMap

section Pullback

variable (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
variable [base.valuation.HasExtension target.valuation]

theorem comap_valuationSubring_eq_base :
    target.valuation.valuationSubring.comap (algebraMap K L) =
      base.valuation.valuationSubring := by
  ext a
  simp [Valuation.mem_valuationSubring_iff,
    Valuation.HasExtension.val_map_le_one_iff
      (vR := base.valuation) (vA := target.valuation)]

theorem comap_valuationSubring_eq_base_of_hasExtension
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : Valuation L Gamma') [base.valuation.HasExtension v'] :
    v'.valuationSubring.comap (algebraMap K L) =
      base.valuation.valuationSubring := by
  ext a
  simp [Valuation.mem_valuationSubring_iff,
    Valuation.HasExtension.val_map_le_one_iff
      (vR := base.valuation) (vA := v')]

end Pullback

section Comparison

variable (target : CompleteDVF.{w, x} L)

theorem valuation_isEquiv_of_valuationSubring_eq
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : Valuation L Gamma')
    (hsub : target.valuation.valuationSubring = v'.valuationSubring) :
    target.valuation.IsEquiv v' :=
  (Valuation.isEquiv_iff_valuationSubring target.valuation v').2 hsub

theorem valuationSubring_eq_of_valuation_isEquiv
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    {v' : Valuation L Gamma'}
    (h : target.valuation.IsEquiv v') :
    target.valuation.valuationSubring = v'.valuationSubring :=
  (Valuation.isEquiv_iff_valuationSubring target.valuation v').1 h

theorem valuation_isEquiv_iff_valuationSubring_eq
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : Valuation L Gamma') :
    target.valuation.IsEquiv v' ↔
      target.valuation.valuationSubring = v'.valuationSubring :=
  Valuation.isEquiv_iff_valuationSubring target.valuation v'

theorem valuationSubring_eq_iff_mem_valuationSubring
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : Valuation L Gamma') :
    target.valuation.valuationSubring = v'.valuationSubring ↔
      ∀ z : L, z ∈ target.valuation.valuationSubring ↔
        z ∈ v'.valuationSubring := by
  constructor
  · intro h z
    rw [h]
  · exact fun h => SetLike.ext h

theorem valuation_isEquiv_iff_mem_valuationSubring
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : Valuation L Gamma') :
    target.valuation.IsEquiv v' ↔
      ∀ z : L, z ∈ target.valuation.valuationSubring ↔
        z ∈ v'.valuationSubring := by
  rw [valuation_isEquiv_iff_valuationSubring_eq target v',
    valuationSubring_eq_iff_mem_valuationSubring target v']

theorem valuation_isEquiv_of_mem_valuationSubring_iff
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : Valuation L Gamma')
    (hmem : ∀ z : L,
      z ∈ target.valuation.valuationSubring ↔ z ∈ v'.valuationSubring) :
    target.valuation.IsEquiv v' :=
  valuation_isEquiv_of_valuationSubring_eq target v' (SetLike.ext hmem)

end Comparison
end ValuedExtension
end DiscreteValuationField
end
end ValuationTheory
end


-- ValuedFieldTheory.Valuation.DiscreteValuationField.IntegralClosure
section
namespace ValuationTheory

noncomputable section

universe u v w x

namespace DiscreteValuationField
namespace ValuedExtension

theorem primeSpectrum_subsingleton_of_isArtinianRing_of_idempotents_trivial
    {A : Type u} [CommRing A] [IsArtinianRing A]
    (hidempotent : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) :
    Subsingleton (PrimeSpectrum A) := by
  constructor
  intro P Q
  by_contra hPQ
  have hclopen : IsClopen ({P} : Set (PrimeSpectrum A)) :=
    isClopen_discrete {P}
  rcases PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen hclopen with
    ⟨e, heidem, heopen⟩
  rcases hidempotent e heidem with rfl | rfl
  · have hPmem :
        P ∈ (PrimeSpectrum.basicOpen (0 : A) : Set (PrimeSpectrum A)) := by
      rw [← heopen]
      exact Set.mem_singleton P
    simp at hPmem
  · have hQmem : Q ∈ ({P} : Set (PrimeSpectrum A)) := by
      rw [heopen]
      simp
    exact hPQ hQmem.symm

theorem maximalIdeal_fiber_includeRight_surjective
    {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
    [Algebra R S] :
    Function.Surjective
      (Algebra.TensorProduct.includeRight :
        S →ₐ[R] (IsLocalRing.maximalIdeal R).Fiber S) := by
  intro x
  rcases Ideal.Fiber.exists_smul_eq_one_tmul
      (p := IsLocalRing.maximalIdeal R) (S := S) x with
    ⟨r, hr, s, hs⟩
  have hrunit : IsUnit r := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hr
    exact Classical.not_not.mp hr
  rcases hrunit with ⟨u, rfl⟩
  refine ⟨(↑u⁻¹ : R) • s, ?_⟩
  have hs' := congrArg (fun y =>
      (↑u⁻¹ : R) • y) hs
  simpa [Algebra.TensorProduct.includeRight_apply, smul_smul,
    Units.inv_mul, one_smul] using hs'.symm

theorem maximalIdeal_fiber_includeRight_ker_eq_maximalIdeal_map
    {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
    [Algebra R S] :
    RingHom.ker ((Algebra.TensorProduct.includeRight :
      S →ₐ[R] (IsLocalRing.maximalIdeal R).Fiber S) :
        S →+* (IsLocalRing.maximalIdeal R).Fiber S) =
      (IsLocalRing.maximalIdeal R).map (algebraMap R S) := by
  let I := (IsLocalRing.maximalIdeal R).map (algebraMap R S)
  let e : (IsLocalRing.maximalIdeal R).Fiber S ≃ₐ[R] S ⧸ I :=
    (Algebra.TensorProduct.congr (.symm <| .ofBijective _
      (Ideal.bijective_algebraMap_quotient_residueField
        (IsLocalRing.maximalIdeal R))) .refl).trans <|
    (Algebra.TensorProduct.comm _ _ _).trans
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot S
      (IsLocalRing.maximalIdeal R)).symm.restrictScalars _)
  have he_apply (s : S) :
      e ((Algebra.TensorProduct.includeRight :
        S →ₐ[R] (IsLocalRing.maximalIdeal R).Fiber S) s) =
        Ideal.Quotient.mk I s := by
    simpa [e, I, Algebra.TensorProduct.includeRight_apply] using
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul
        (B := S) (I := IsLocalRing.maximalIdeal R) s (1 : R))
  ext s
  constructor
  · intro hs
    have hq :
        e ((Algebra.TensorProduct.includeRight :
          S →ₐ[R] (IsLocalRing.maximalIdeal R).Fiber S) s) = 0 := by
      simpa using congrArg e hs
    rw [he_apply s] at hq
    simpa [I, Ideal.Quotient.eq_zero_iff_mem] using hq
  · intro hs
    change (Algebra.TensorProduct.includeRight :
      S →ₐ[R] (IsLocalRing.maximalIdeal R).Fiber S) s = 0
    apply e.injective
    rw [he_apply s, map_zero]
    simpa [I, Ideal.Quotient.eq_zero_iff_mem] using hs

theorem residueField_tensor_includeRight_ker_eq_maximalIdeal_map
    {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
    [Algebra R S] :
    RingHom.ker ((Algebra.TensorProduct.includeRight :
      S →ₐ[R] TensorProduct R (IsLocalRing.ResidueField R) S) :
        S →+* TensorProduct R (IsLocalRing.ResidueField R) S) =
      (IsLocalRing.maximalIdeal R).map (algebraMap R S) := by
  let k := IsLocalRing.ResidueField R
  let f : R →ₐ[R] k := Algebra.ofId R k
  let F : TensorProduct R R S →ₐ[R] TensorProduct R k S :=
    Algebra.TensorProduct.map f (AlgHom.id R S)
  let inc : R →+* TensorProduct R R S :=
    (Algebra.TensorProduct.includeLeft :
      R →ₐ[R] TensorProduct R R S).toRingHom
  let lid : TensorProduct R R S →+* S :=
    (Algebra.TensorProduct.lid R S).toRingEquiv.toRingHom
  have hf_eq : (f : R →+* k) = IsLocalRing.residue R := by
    change algebraMap R k = IsLocalRing.residue R
    dsimp only [k]
    exact IsLocalRing.ResidueField.algebraMap_eq R
  have hf : Function.Surjective f := by
    change Function.Surjective (algebraMap R k)
    rw [IsLocalRing.ResidueField.algebraMap_eq]
    exact IsLocalRing.residue_surjective
  have hkerf :
      RingHom.ker f = IsLocalRing.maximalIdeal R := by
    rw [AlgHom.ker_coe, hf_eq]
    exact IsLocalRing.ker_residue
  have hkerF :
      RingHom.ker F =
        (RingHom.ker f).map
          (Algebra.TensorProduct.includeLeft :
            R →ₐ[R] TensorProduct R R S) :=
    Algebra.TensorProduct.rTensor_ker (R := R) (A := R) (B := k)
      (C := S) f hf
  have hcomp :
      ∀ x : S,
        F ((Algebra.TensorProduct.lid R S).symm x) =
          (Algebra.TensorProduct.includeRight :
            S →ₐ[R] TensorProduct R k S) x := by
    intro x
    simp [F, Algebra.TensorProduct.lid_symm_apply,
      Algebra.TensorProduct.includeRight_apply]
  have hmap_lid :
      ((RingHom.ker f).map inc).map lid =
        (RingHom.ker f).map (algebraMap R S) := by
    calc
      ((RingHom.ker f).map inc).map lid =
          (RingHom.ker f).map (lid.comp inc) := by
            exact Ideal.map_map inc lid
              (I := RingHom.ker f)
      _ = (RingHom.ker f).map (algebraMap R S) := by
        congr 1
        ext r
        simp [inc, lid, Algebra.TensorProduct.includeLeft_apply,
          Algebra.smul_def]
  ext x
  rw [RingHom.mem_ker]
  change
    (Algebra.TensorProduct.includeRight :
      S →ₐ[R] TensorProduct R k S) x = 0 ↔
        x ∈ (IsLocalRing.maximalIdeal R).map (algebraMap R S)
  rw [← hcomp x]
  change (Algebra.TensorProduct.lid R S).symm x ∈
      RingHom.ker F ↔
    x ∈ (IsLocalRing.maximalIdeal R).map (algebraMap R S)
  rw [hkerF, hkerf]
  change (Algebra.TensorProduct.lid R S).symm x ∈
      (IsLocalRing.maximalIdeal R).map inc ↔
    x ∈ (IsLocalRing.maximalIdeal R).map (algebraMap R S)
  have hmap_lid_m :
      ((IsLocalRing.maximalIdeal R).map inc).map lid =
        (IsLocalRing.maximalIdeal R).map (algebraMap R S) := by
    simpa [hkerf] using hmap_lid
  constructor
  · intro hx
    have hxmap :
        lid
            ((Algebra.TensorProduct.lid R S).symm x) ∈
          ((IsLocalRing.maximalIdeal R).map inc).map lid :=
      Ideal.mem_map_of_mem lid hx
    have hxmap' : x ∈ ((IsLocalRing.maximalIdeal R).map inc).map lid := by
      simpa [lid] using hxmap
    simpa [hmap_lid_m] using hxmap'
  · intro hx
    have hxmap : x ∈ ((IsLocalRing.maximalIdeal R).map inc).map lid := by
      simpa [hmap_lid_m] using hx
    rw [Ideal.mem_map_iff_of_surjective
      lid
      (Algebra.TensorProduct.lid R S).surjective] at hxmap
    rcases hxmap with ⟨y, hy, hyx⟩
    simpa [inc, lid, ← hyx] using hy

variable {K : Type u} {L : Type w} [Field K] [Field L]
variable [Algebra K L] [FiniteDimensional K L]
variable (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
variable [base.valuation.HasExtension target.valuation]

omit [FiniteDimensional K L] in

theorem integralClosure_mem_target_valuationSubring_of_hasExtension
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [IsScalarTower base.toDVF.valuationSubring target.toDVF.valuationSubring L]
    (z : integralClosure base.toDVF.valuationSubring L) :
    (z : L) ∈ target.valuation.valuationSubring := by
  have hz_base : IsIntegral base.toDVF.valuationSubring (z : L) :=
    z.2
  have hz_target : IsIntegral target.toDVF.valuationSubring (z : L) :=
    IsIntegral.tower_top (A := target.toDVF.valuationSubring) hz_base
  exact Valuation.Integers.mem_of_integral
    (Valuation.valuationSubring.integers (v := target.valuation)) hz_target

def integralClosureToTargetValuationSubringOfHasExtension
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [IsScalarTower base.toDVF.valuationSubring target.toDVF.valuationSubring L] :
    integralClosure base.toDVF.valuationSubring L →+* target.toDVF.valuationSubring where
  toFun z :=
    ⟨(z : L),
      integralClosure_mem_target_valuationSubring_of_hasExtension
        (K := K) (L := L) base target z⟩
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' z₁ z₂ := by ext; simp
  map_mul' z₁ z₂ := by ext; simp

omit [FiniteDimensional K L] in

@[simp] theorem integralClosureToTargetValuationSubringOfHasExtension_apply
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [IsScalarTower base.toDVF.valuationSubring target.toDVF.valuationSubring L]
    (z : integralClosure base.toDVF.valuationSubring L) :
    ((integralClosureToTargetValuationSubringOfHasExtension
      (K := K) (L := L) base target z : target.toDVF.valuationSubring) : L) = z :=
  rfl

omit [FiniteDimensional K L] in

theorem integralClosureToTargetValuationSubringOfHasExtension_injective
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [IsScalarTower base.toDVF.valuationSubring target.toDVF.valuationSubring L] :
    Function.Injective
      (integralClosureToTargetValuationSubringOfHasExtension
        (K := K) (L := L) base target) := by
  intro z₁ z₂ hz
  apply Subtype.ext
  exact congrArg (fun z : target.toDVF.valuationSubring => (z : L)) hz

omit [FiniteDimensional K L] in

theorem target_valuationSubring_mem_integralClosure_of_moduleFinite
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.toDVF.valuationSubring target.toDVF.valuationSubring]
    [IsScalarTower base.toDVF.valuationSubring target.toDVF.valuationSubring L]
    (z : target.toDVF.valuationSubring) :
    (z : L) ∈ integralClosure base.toDVF.valuationSubring L := by
  have hz_target : IsIntegral base.toDVF.valuationSubring z :=
    IsIntegral.of_finite base.toDVF.valuationSubring z
  have hz_L : IsIntegral base.toDVF.valuationSubring
      (algebraMap target.toDVF.valuationSubring L z) :=
    hz_target.map
      (IsScalarTower.toAlgHom base.toDVF.valuationSubring target.toDVF.valuationSubring L)
  rw [mem_integralClosure_iff]
  simpa using hz_L

def targetValuationSubringToIntegralClosureOfModuleFinite
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.toDVF.valuationSubring target.toDVF.valuationSubring]
    [IsScalarTower base.toDVF.valuationSubring target.toDVF.valuationSubring L] :
    target.toDVF.valuationSubring →+* integralClosure base.toDVF.valuationSubring L where
  toFun z :=
    ⟨(z : L),
      target_valuationSubring_mem_integralClosure_of_moduleFinite
        (K := K) (L := L) base target z⟩
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' z₁ z₂ := by ext; simp
  map_mul' z₁ z₂ := by ext; simp

omit [FiniteDimensional K L] in

@[simp] theorem targetValuationSubringToIntegralClosureOfModuleFinite_apply
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.toDVF.valuationSubring target.toDVF.valuationSubring]
    [IsScalarTower base.toDVF.valuationSubring target.toDVF.valuationSubring L]
    (z : target.toDVF.valuationSubring) :
    ((targetValuationSubringToIntegralClosureOfModuleFinite
      (K := K) (L := L) base target z :
        integralClosure base.toDVF.valuationSubring L) : L) = z :=
  rfl

omit [FiniteDimensional K L] in

theorem integralClosureToTargetValuationSubringOfHasExtension_surjective_of_moduleFinite
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.toDVF.valuationSubring target.toDVF.valuationSubring]
    [IsScalarTower base.toDVF.valuationSubring target.toDVF.valuationSubring L] :
    Function.Surjective
      (integralClosureToTargetValuationSubringOfHasExtension
        (K := K) (L := L) base target) := by
  intro z
  refine ⟨targetValuationSubringToIntegralClosureOfModuleFinite
    (K := K) (L := L) base target z, ?_⟩
  ext
  rfl

omit [FiniteDimensional K L] in

theorem integralClosureToTargetValuationSubringOfHasExtension_bijective_of_moduleFinite
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.toDVF.valuationSubring target.toDVF.valuationSubring]
    [IsScalarTower base.toDVF.valuationSubring target.toDVF.valuationSubring L] :
    Function.Bijective
      (integralClosureToTargetValuationSubringOfHasExtension
        (K := K) (L := L) base target) :=
  ⟨integralClosureToTargetValuationSubringOfHasExtension_injective
      (K := K) (L := L) base target,
    integralClosureToTargetValuationSubringOfHasExtension_surjective_of_moduleFinite
      (K := K) (L := L) base target⟩

noncomputable def integralClosureRingEquivTargetValuationSubringOfModuleFinite
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.toDVF.valuationSubring target.toDVF.valuationSubring]
    [IsScalarTower base.toDVF.valuationSubring target.toDVF.valuationSubring L] :
    integralClosure base.toDVF.valuationSubring L ≃+* target.toDVF.valuationSubring :=
  RingEquiv.ofBijective
    (integralClosureToTargetValuationSubringOfHasExtension
      (K := K) (L := L) base target)
    (integralClosureToTargetValuationSubringOfHasExtension_bijective_of_moduleFinite
      (K := K) (L := L) base target)

omit [FiniteDimensional K L] in

@[simp] theorem integralClosureRingEquivTargetValuationSubringOfModuleFinite_apply
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.toDVF.valuationSubring target.toDVF.valuationSubring]
    [IsScalarTower base.toDVF.valuationSubring target.toDVF.valuationSubring L]
    (z : integralClosure base.toDVF.valuationSubring L) :
    (integralClosureRingEquivTargetValuationSubringOfModuleFinite
      (K := K) (L := L) base target z :
        target.toDVF.valuationSubring) =
      integralClosureToTargetValuationSubringOfHasExtension
        (K := K) (L := L) base target z :=
  rfl

noncomputable def integralClosureAlgEquivTargetValuationSubringOfModuleFinite
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.toDVF.valuationSubring target.toDVF.valuationSubring]
    [IsScalarTower base.toDVF.valuationSubring target.toDVF.valuationSubring L] :
    integralClosure base.toDVF.valuationSubring L ≃ₐ[base.toDVF.valuationSubring]
      target.toDVF.valuationSubring :=
  AlgEquiv.ofRingEquiv
    (f := integralClosureRingEquivTargetValuationSubringOfModuleFinite
      (K := K) (L := L) base target)
    (by
      intro x
      ext
      exact (IsScalarTower.algebraMap_apply
        base.toDVF.valuationSubring target.toDVF.valuationSubring L x).symm)

omit [FiniteDimensional K L] in

@[simp] theorem integralClosureAlgEquivTargetValuationSubringOfModuleFinite_apply
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.toDVF.valuationSubring target.toDVF.valuationSubring]
    [IsScalarTower base.toDVF.valuationSubring target.toDVF.valuationSubring L]
    (z : integralClosure base.toDVF.valuationSubring L) :
    (integralClosureAlgEquivTargetValuationSubringOfModuleFinite
      (K := K) (L := L) base target z :
        target.toDVF.valuationSubring) =
      integralClosureToTargetValuationSubringOfHasExtension
        (K := K) (L := L) base target z :=
  integralClosureRingEquivTargetValuationSubringOfModuleFinite_apply
    (K := K) (L := L) base target z

omit [FiniteDimensional K L] in

theorem target_valuationSubring_isIntegralClosure_of_moduleFinite
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.toDVF.valuationSubring target.toDVF.valuationSubring]
    [IsScalarTower base.toDVF.valuationSubring target.toDVF.valuationSubring L] :
    IsIntegralClosure target.toDVF.valuationSubring base.toDVF.valuationSubring L := by
  refine
    { algebraMap_injective := Subtype.coe_injective
      isIntegral_iff := ?_ }
  intro x
  constructor
  · intro hx
    refine ⟨integralClosureToTargetValuationSubringOfHasExtension
      (K := K) (L := L) base target ⟨x, hx⟩, ?_⟩
    rfl
  · rintro ⟨y, rfl⟩
    exact target_valuationSubring_mem_integralClosure_of_moduleFinite
      (K := K) (L := L) base target y

omit [FiniteDimensional K L] in

theorem target_valuationSubring_isIntegralClosure_of_moduleFinite'
    [Module.Finite base.toDVF.valuationSubring target.toDVF.valuationSubring]
    [IsScalarTower base.toDVF.valuationSubring target.toDVF.valuationSubring L] :
    IsIntegralClosure target.toDVF.valuationSubring base.toDVF.valuationSubring L :=
  target_valuationSubring_isIntegralClosure_of_moduleFinite
    (K := K) (L := L) base target

theorem base_valuationSubring_isFractionRing (base : CompleteDVF.{u, v} K) :
    IsFractionRing base.toDVF.valuationSubring K :=
  (Valuation.valuationSubring.integers (v := base.valuation)).isFractionRing

theorem base_valuationSubring_isIntegrallyClosed
    (base : CompleteDVF.{u, v} K) :
    IsIntegrallyClosed base.toDVF.valuationSubring := by
  exact inferInstanceAs (IsIntegrallyClosed base.valuation.valuationSubring)

theorem base_valuationSubring_isNoetherianRing
    (base : CompleteDVF.{u, v} K) :
    IsNoetherianRing base.toDVF.valuationSubring := by
  have : IsDiscreteValuationRing base.toDVF.valuationSubring :=
    base.valuationSubring_isDiscreteValuationRing
  infer_instance

theorem moduleFinite_target_valuationSubring_of_isIntegralClosure
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsSeparable K L]
    [IsScalarTower base.toDVF.valuationSubring target.toDVF.valuationSubring L]
    [IsIntegralClosure target.toDVF.valuationSubring base.toDVF.valuationSubring L] :
    Module.Finite base.toDVF.valuationSubring target.toDVF.valuationSubring := by
  let : IsFractionRing base.toDVF.valuationSubring K :=
    base_valuationSubring_isFractionRing (K := K) base
  let : IsIntegrallyClosed base.toDVF.valuationSubring :=
    base_valuationSubring_isIntegrallyClosed (K := K) base
  let : IsNoetherianRing base.toDVF.valuationSubring :=
    base_valuationSubring_isNoetherianRing (K := K) base
  exact IsIntegralClosure.finite base.toDVF.valuationSubring K L target.toDVF.valuationSubring

theorem moduleFinite_target_valuationSubring_of_isIntegralClosure'
    [Algebra.IsSeparable K L]
    [IsScalarTower base.toDVF.valuationSubring target.toDVF.valuationSubring L]
    [IsIntegralClosure target.toDVF.valuationSubring base.toDVF.valuationSubring L] :
    Module.Finite base.toDVF.valuationSubring target.toDVF.valuationSubring :=
  moduleFinite_target_valuationSubring_of_isIntegralClosure
    (K := K) (L := L) base target

theorem target_valuationSubring_isIntegralClosure_iff_moduleFinite
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsSeparable K L]
    [IsScalarTower base.toDVF.valuationSubring target.toDVF.valuationSubring L] :
    IsIntegralClosure target.toDVF.valuationSubring base.toDVF.valuationSubring L ↔
      Module.Finite base.toDVF.valuationSubring target.toDVF.valuationSubring := by
  constructor
  · intro hIntegralClosure
    let :
        IsIntegralClosure target.toDVF.valuationSubring base.toDVF.valuationSubring L :=
      hIntegralClosure
    exact moduleFinite_target_valuationSubring_of_isIntegralClosure
      (K := K) (L := L) base target
  · intro hFinite
    let : Module.Finite base.toDVF.valuationSubring target.toDVF.valuationSubring :=
      hFinite
    exact target_valuationSubring_isIntegralClosure_of_moduleFinite
      (K := K) (L := L) base target

theorem target_valuationSubring_isIntegralClosure_iff_moduleFinite'
    [Algebra.IsSeparable K L]
    [IsScalarTower base.toDVF.valuationSubring target.toDVF.valuationSubring L] :
    IsIntegralClosure target.toDVF.valuationSubring base.toDVF.valuationSubring L ↔
      Module.Finite base.toDVF.valuationSubring target.toDVF.valuationSubring :=
  target_valuationSubring_isIntegralClosure_iff_moduleFinite
    (K := K) (L := L) base target

omit [FiniteDimensional K L] in

theorem target_maximalIdeal_liesOver_base_maximal_of_hasExtension
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation] :
    target.maximalIdeal.LiesOver base.maximalIdeal := by
  exact inferInstanceAs
    ((IsLocalRing.maximalIdeal target.valuation.valuationSubring).LiesOver
      (IsLocalRing.maximalIdeal base.valuation.valuationSubring))

omit [FiniteDimensional K L] in

theorem target_primeOver_eq_maximalIdeal_of_isIntegral
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsIntegral base.toDVF.valuationSubring target.toDVF.valuationSubring]
    {P : Ideal target.toDVF.valuationSubring}
    (hP : P ∈ Ideal.primesOver base.maximalIdeal target.toDVF.valuationSubring) :
    P = target.maximalIdeal :=
  IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_of_mem_primesOver hP)

omit [FiniteDimensional K L] in

theorem target_primesOver_base_maximal_eq_singleton_of_isIntegral
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsIntegral base.toDVF.valuationSubring target.toDVF.valuationSubring] :
    Ideal.primesOver base.maximalIdeal target.toDVF.valuationSubring =
      {target.maximalIdeal} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
  · exact
      ⟨(IsLocalRing.maximalIdeal.isMaximal target.toDVF.valuationSubring).isPrime,
        target_maximalIdeal_liesOver_base_maximal_of_hasExtension
          (K := K) (L := L) base target⟩
  · intro P hP
    exact target_primeOver_eq_maximalIdeal_of_isIntegral
      (K := K) (L := L) base target hP

omit [FiniteDimensional K L] in

theorem target_primesOver_base_maximal_eq_singleton_of_moduleFinite
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.toDVF.valuationSubring target.toDVF.valuationSubring] :
    Ideal.primesOver base.maximalIdeal target.toDVF.valuationSubring =
      {target.maximalIdeal} := by
  let : Algebra.IsIntegral base.toDVF.valuationSubring target.toDVF.valuationSubring :=
    Algebra.IsIntegral.of_finite base.toDVF.valuationSubring target.toDVF.valuationSubring
  exact target_primesOver_base_maximal_eq_singleton_of_isIntegral
    (K := K) (L := L) base target

omit [FiniteDimensional K L] in

theorem target_primesOver_base_maximal_eq_singleton_of_isIntegralClosure
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [IsScalarTower base.toDVF.valuationSubring target.toDVF.valuationSubring L]
    [IsIntegralClosure target.toDVF.valuationSubring base.toDVF.valuationSubring L] :
    Ideal.primesOver base.maximalIdeal target.toDVF.valuationSubring =
      {target.maximalIdeal} := by
  let : Algebra.IsIntegral base.toDVF.valuationSubring target.toDVF.valuationSubring :=
    IsIntegralClosure.isIntegral_algebra base.toDVF.valuationSubring L
  exact target_primesOver_base_maximal_eq_singleton_of_isIntegral
    (K := K) (L := L) base target

omit [FiniteDimensional K L] in

theorem integralClosure_mem_or_inv_of_target_valuationSubring_isIntegralClosure
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [IsScalarTower base.toDVF.valuationSubring target.toDVF.valuationSubring L]
    [IsIntegralClosure target.toDVF.valuationSubring base.toDVF.valuationSubring L] :
    ∀ z : L,
      z ∈ (integralClosure base.toDVF.valuationSubring L).toSubring ∨
        z⁻¹ ∈ (integralClosure base.toDVF.valuationSubring L).toSubring := by
  intro z
  rcases target.valuation.valuationSubring.mem_or_inv_mem z with hz | hz
  · left
    exact
      (show IsIntegral base.toDVF.valuationSubring z from
        (IsIntegralClosure.isIntegral_iff
          (A := target.toDVF.valuationSubring) (R := base.toDVF.valuationSubring)
          (B := L)).2 ⟨⟨z, hz⟩, rfl⟩)
  · right
    exact
      (show IsIntegral base.toDVF.valuationSubring z⁻¹ from
        (IsIntegralClosure.isIntegral_iff
          (A := target.toDVF.valuationSubring) (R := base.toDVF.valuationSubring)
          (B := L)).2 ⟨⟨z⁻¹, hz⟩, rfl⟩)

abbrev integralClosureIntegers (base : CompleteDVF.{u, v} K)
    (_target : CompleteDVF.{w, x} L) : Type _ :=
  integralClosure base.toDVF.valuationSubring L

omit [FiniteDimensional K L] [base.valuation.HasExtension target.valuation] in

theorem integralClosure_isIntegralClosure :
    IsIntegralClosure (integralClosureIntegers base target) base.toDVF.valuationSubring L := by
  exact inferInstanceAs
    (IsIntegralClosure (integralClosure base.toDVF.valuationSubring L)
      base.toDVF.valuationSubring L)

omit [FiniteDimensional K L] [base.valuation.HasExtension target.valuation] in

theorem integralClosure_isIntegral :
    Algebra.IsIntegral base.toDVF.valuationSubring (integralClosureIntegers base target) := by
  exact inferInstanceAs
    (Algebra.IsIntegral base.toDVF.valuationSubring
      (integralClosure base.toDVF.valuationSubring L))

omit [base.valuation.HasExtension target.valuation] in

theorem integralClosure_algebraMap_injective :
    Function.Injective
      (algebraMap base.toDVF.valuationSubring (integralClosureIntegers base target)) := by
  intro x y hxy
  apply Subtype.ext
  apply FaithfulSMul.algebraMap_injective K L
  exact congrArg (fun z : (integralClosureIntegers base target) => (z : L)) hxy

omit [base.valuation.HasExtension target.valuation] in

theorem integralClosure_faithfulSMul :
    FaithfulSMul base.toDVF.valuationSubring (integralClosureIntegers base target) :=
  (faithfulSMul_iff_algebraMap_injective
    base.toDVF.valuationSubring (integralClosureIntegers base target)).mpr
    (integralClosure_algebraMap_injective base target)

omit [base.valuation.HasExtension target.valuation] in

theorem moduleFinite_integralClosureIntegers
    [Algebra.IsSeparable K L] :
    Module.Finite base.toDVF.valuationSubring (integralClosureIntegers base target) := by
  let : IsFractionRing base.toDVF.valuationSubring K :=
    base_valuationSubring_isFractionRing (K := K) base
  let : IsIntegrallyClosed base.toDVF.valuationSubring :=
    base_valuationSubring_isIntegrallyClosed (K := K) base
  let : IsNoetherianRing base.toDVF.valuationSubring :=
    base_valuationSubring_isNoetherianRing (K := K) base
  exact
    (show Module.Finite base.toDVF.valuationSubring
        (integralClosure base.toDVF.valuationSubring L) from
      IsIntegralClosure.finite base.toDVF.valuationSubring K L
        (integralClosure base.toDVF.valuationSubring L))

omit [base.valuation.HasExtension target.valuation] in

theorem integralClosure_quasiFinite
    [Algebra.IsSeparable K L] :
    Algebra.QuasiFinite base.toDVF.valuationSubring (integralClosureIntegers base target) := by
  let : Module.Finite base.toDVF.valuationSubring (integralClosureIntegers base target) :=
    (moduleFinite_integralClosureIntegers base target)
  infer_instance

omit [base.valuation.HasExtension target.valuation] in

theorem integralClosure_base_maximal_fiber_isArtinianRing
    [Algebra.IsSeparable K L] :
    IsArtinianRing (base.maximalIdeal.Fiber (integralClosureIntegers base target)) := by
  let : Algebra.QuasiFinite base.toDVF.valuationSubring (integralClosureIntegers base target) :=
    (integralClosure_quasiFinite base target)
  infer_instance

omit [FiniteDimensional K L] [base.valuation.HasExtension target.valuation] in

theorem integralClosure_base_maximal_fiber_includeRight_ker_eq_maximalIdeal_map
     :
    RingHom.ker
        ((Algebra.TensorProduct.includeRight :
          (integralClosureIntegers base target) →ₐ[base.toDVF.valuationSubring]
            base.maximalIdeal.Fiber (integralClosureIntegers base target)) :
          (integralClosureIntegers base target) →+*
            base.maximalIdeal.Fiber (integralClosureIntegers base target)) =
      base.maximalIdeal.map
        (algebraMap base.toDVF.valuationSubring (integralClosureIntegers base target)) := by
  simpa using
    (maximalIdeal_fiber_includeRight_ker_eq_maximalIdeal_map
      (R := base.toDVF.valuationSubring) (S := (integralClosureIntegers base target)))

omit [FiniteDimensional K L] [base.valuation.HasExtension target.valuation] in

theorem integralClosure_idempotent_eq_zero_or_one
    (e : (integralClosureIntegers base target))
    (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  let : IsDomain (integralClosureIntegers base target) := by
    exact inferInstanceAs
      (IsDomain (integralClosure base.toDVF.valuationSubring L))
  exact IsIdempotentElem.iff_eq_zero_or_one.mp he

omit [base.valuation.HasExtension target.valuation] in

theorem integralClosure_base_maximal_fiber_subsingleton_of_idempotents_lift
    [Algebra.IsSeparable K L]
    (hlift :
      ∀ e : base.maximalIdeal.Fiber (integralClosureIntegers base target),
        IsIdempotentElem e →
          ∃ b : (integralClosureIntegers base target),
            IsIdempotentElem b ∧
              Algebra.TensorProduct.includeRight b = e) :
    Subsingleton
      (PrimeSpectrum (base.maximalIdeal.Fiber (integralClosureIntegers base target))) := by
  let : IsArtinianRing
      (base.maximalIdeal.Fiber (integralClosureIntegers base target)) :=
    (integralClosure_base_maximal_fiber_isArtinianRing base target)
  refine primeSpectrum_subsingleton_of_isArtinianRing_of_idempotents_trivial ?_
  intro e he
  rcases hlift e he with ⟨b, hbidem, hbmap⟩
  rcases (integralClosure_idempotent_eq_zero_or_one base target) b hbidem with rfl | rfl
  · left
    rw [← hbmap]
    simp
  · right
    rw [← hbmap]
    exact (Algebra.TensorProduct.includeRight :
      (integralClosureIntegers base target) →ₐ[base.toDVF.valuationSubring]
        base.maximalIdeal.Fiber (integralClosureIntegers base target)).map_one

omit [FiniteDimensional K L] [base.valuation.HasExtension target.valuation] in

theorem
integralClosure_base_maximal_fiber_idempotents_lift_of_includeRight_surjective_henselianRing_ker
    (hsurj :
      Function.Surjective
        (Algebra.TensorProduct.includeRight :
          (integralClosureIntegers base target) →ₐ[base.toDVF.valuationSubring]
            base.maximalIdeal.Fiber (integralClosureIntegers base target)))
    [HenselianRing (integralClosureIntegers base target)
      (RingHom.ker
        ((Algebra.TensorProduct.includeRight :
          (integralClosureIntegers base target) →ₐ[base.toDVF.valuationSubring]
            base.maximalIdeal.Fiber (integralClosureIntegers base target)) :
          (integralClosureIntegers base target) →+*
            base.maximalIdeal.Fiber (integralClosureIntegers base target)))] :
    ∀ e : base.maximalIdeal.Fiber (integralClosureIntegers base target),
      IsIdempotentElem e →
        ∃ b : (integralClosureIntegers base target),
          IsIdempotentElem b ∧
            Algebra.TensorProduct.includeRight b = e := by
  intro e he
  let φ : (integralClosureIntegers base target) →+*
      base.maximalIdeal.Fiber (integralClosureIntegers base target) :=
    (Algebra.TensorProduct.includeRight :
      (integralClosureIntegers base target) →ₐ[base.toDVF.valuationSubring]
        base.maximalIdeal.Fiber (integralClosureIntegers base target))
  have hsurjφ : Function.Surjective φ := by
    simpa [φ] using hsurj
  rcases exists_idempotent_lift_of_surjective_henselianRing_ker
      φ hsurjφ e he with
    ⟨b, hbidem, hbmap⟩
  exact ⟨b, hbidem, by simpa [φ] using hbmap⟩

omit [base.valuation.HasExtension target.valuation] in

theorem integralClosure_base_maximal_fiber_subsingleton_of_includeRight_surjective_henselianRing_ker
    [Algebra.IsSeparable K L]
    (hsurj :
      Function.Surjective
        (Algebra.TensorProduct.includeRight :
          (integralClosureIntegers base target) →ₐ[base.toDVF.valuationSubring]
            base.maximalIdeal.Fiber (integralClosureIntegers base target)))
    [HenselianRing (integralClosureIntegers base target)
      (RingHom.ker
        ((Algebra.TensorProduct.includeRight :
          (integralClosureIntegers base target) →ₐ[base.toDVF.valuationSubring]
            base.maximalIdeal.Fiber (integralClosureIntegers base target)) :
          (integralClosureIntegers base target) →+*
            base.maximalIdeal.Fiber (integralClosureIntegers base target)))] :
    Subsingleton
      (PrimeSpectrum (base.maximalIdeal.Fiber (integralClosureIntegers base target))) := by
  refine
    (integralClosure_base_maximal_fiber_subsingleton_of_idempotents_lift base target) ?_
  exact (
integralClosure_base_maximal_fiber_idempotents_lift_of_includeRight_surjective_henselianRing_ker
    base target) hsurj

omit [FiniteDimensional K L] [base.valuation.HasExtension target.valuation] in

theorem integralClosure_base_maximal_fiber_idempotents_lift_of_includeRight_henselianRing_ker
    [HenselianRing (integralClosureIntegers base target)
      (RingHom.ker
        ((Algebra.TensorProduct.includeRight :
          (integralClosureIntegers base target) →ₐ[base.toDVF.valuationSubring]
            base.maximalIdeal.Fiber (integralClosureIntegers base target)) :
          (integralClosureIntegers base target) →+*
            base.maximalIdeal.Fiber (integralClosureIntegers base target)))] :
    ∀ e : base.maximalIdeal.Fiber (integralClosureIntegers base target),
      IsIdempotentElem e →
        ∃ b : (integralClosureIntegers base target),
          IsIdempotentElem b ∧
            Algebra.TensorProduct.includeRight b = e := by
  refine (
integralClosure_base_maximal_fiber_idempotents_lift_of_includeRight_surjective_henselianRing_ker
    base target) ?_
  simpa using
    (maximalIdeal_fiber_includeRight_surjective
      (R := base.toDVF.valuationSubring) (S := (integralClosureIntegers base target)))

omit [base.valuation.HasExtension target.valuation] in

theorem integralClosure_base_maximal_fiber_subsingleton_of_includeRight_henselianRing_ker
    [Algebra.IsSeparable K L]
    [HenselianRing (integralClosureIntegers base target)
      (RingHom.ker
        ((Algebra.TensorProduct.includeRight :
          (integralClosureIntegers base target) →ₐ[base.toDVF.valuationSubring]
            base.maximalIdeal.Fiber (integralClosureIntegers base target)) :
          (integralClosureIntegers base target) →+*
            base.maximalIdeal.Fiber (integralClosureIntegers base target)))] :
    Subsingleton
      (PrimeSpectrum (base.maximalIdeal.Fiber (integralClosureIntegers base target))) := by
  refine
    (integralClosure_base_maximal_fiber_subsingleton_of_idempotents_lift base target) ?_
  exact
    (integralClosure_base_maximal_fiber_idempotents_lift_of_includeRight_henselianRing_ker
      base target)

omit [FiniteDimensional K L] [base.valuation.HasExtension target.valuation] in

theorem integralClosure_base_maximal_fiber_idempotents_lift_of_henselianRing_maximalIdeal_map
    [HenselianRing (integralClosureIntegers base target)
      (base.maximalIdeal.map
        (algebraMap base.toDVF.valuationSubring (integralClosureIntegers base target)))] :
    ∀ e : base.maximalIdeal.Fiber (integralClosureIntegers base target),
      IsIdempotentElem e →
        ∃ b : (integralClosureIntegers base target),
          IsIdempotentElem b ∧
            Algebra.TensorProduct.includeRight b = e := by
  let : HenselianRing (integralClosureIntegers base target)
      (RingHom.ker
        ((Algebra.TensorProduct.includeRight :
          (integralClosureIntegers base target) →ₐ[base.toDVF.valuationSubring]
            base.maximalIdeal.Fiber (integralClosureIntegers base target)) :
          (integralClosureIntegers base target) →+*
            base.maximalIdeal.Fiber (integralClosureIntegers base target))) := by
    rw [(integralClosure_base_maximal_fiber_includeRight_ker_eq_maximalIdeal_map base target)]
    infer_instance
  exact
    (integralClosure_base_maximal_fiber_idempotents_lift_of_includeRight_henselianRing_ker
      base target)

omit [base.valuation.HasExtension target.valuation] in

theorem integralClosure_base_maximal_fiber_subsingleton_of_henselianRing_maximalIdeal_map
    [Algebra.IsSeparable K L]
    [HenselianRing (integralClosureIntegers base target)
      (base.maximalIdeal.map
        (algebraMap base.toDVF.valuationSubring (integralClosureIntegers base target)))] :
    Subsingleton
      (PrimeSpectrum (base.maximalIdeal.Fiber (integralClosureIntegers base target))) := by
  let : HenselianRing (integralClosureIntegers base target)
      (RingHom.ker
        ((Algebra.TensorProduct.includeRight :
          (integralClosureIntegers base target) →ₐ[base.toDVF.valuationSubring]
            base.maximalIdeal.Fiber (integralClosureIntegers base target)) :
          (integralClosureIntegers base target) →+*
            base.maximalIdeal.Fiber (integralClosureIntegers base target))) := by
    rw [(integralClosure_base_maximal_fiber_includeRight_ker_eq_maximalIdeal_map base target)]
    infer_instance
  exact
    (integralClosure_base_maximal_fiber_subsingleton_of_includeRight_henselianRing_ker base target)

omit [base.valuation.HasExtension target.valuation] in

theorem integralClosure_base_maximal_map_henselianRing
    [Algebra.IsSeparable K L] :
    HenselianRing (integralClosureIntegers base target)
      (base.maximalIdeal.map
        (algebraMap base.toDVF.valuationSubring (integralClosureIntegers base target))) := by
  let : IsNoetherianRing base.toDVF.valuationSubring :=
    base_valuationSubring_isNoetherianRing (K := K) base
  let : Module.Finite base.toDVF.valuationSubring (integralClosureIntegers base target) :=
    (moduleFinite_integralClosureIntegers base target)
  have : IsAdicComplete base.maximalIdeal base.toDVF.valuationSubring :=
    base.isAdicComplete
  have hcomplete : IsAdicComplete base.maximalIdeal (integralClosureIntegers base target) :=
    ValuationTheory.DiscreteValuationField.isAdicComplete_of_moduleFinite
      (I := base.maximalIdeal)
  have hmapComplete :
      IsAdicComplete
        (base.maximalIdeal.map
          (algebraMap base.toDVF.valuationSubring (integralClosureIntegers base target)))
        (integralClosureIntegers base target) :=
    (isAdicComplete_map_algebraMap_iff
      (I := base.maximalIdeal) (S := (integralClosureIntegers base target))).mpr hcomplete
  have := hmapComplete
  infer_instance

omit [base.valuation.HasExtension target.valuation] in

theorem integralClosure_primesOver_base_maximal_finite
    [Algebra.IsSeparable K L] :
    (Ideal.primesOver base.maximalIdeal (integralClosureIntegers base target)).Finite := by
  let : Algebra.QuasiFinite base.toDVF.valuationSubring (integralClosureIntegers base target) :=
    (integralClosure_quasiFinite base target)
  exact Algebra.QuasiFinite.finite_primesOver
    (S := (integralClosureIntegers base target)) base.maximalIdeal

omit [base.valuation.HasExtension target.valuation] in

theorem integralClosure_primesOver_base_maximal_nonempty
     :
    Nonempty (Ideal.primesOver base.maximalIdeal (integralClosureIntegers base target)) := by
  let : Algebra.IsIntegral base.toDVF.valuationSubring (integralClosureIntegers base target) :=
    (integralClosure_isIntegral base target)
  let : FaithfulSMul base.toDVF.valuationSubring (integralClosureIntegers base target) :=
    (integralClosure_faithfulSMul base target)
  rcases Ideal.exists_maximal_ideal_liesOver_of_isIntegral
      (S := (integralClosureIntegers base target)) base.maximalIdeal with
    ⟨P, hPmax, hPover⟩
  exact ⟨⟨P, hPmax.isPrime, hPover⟩⟩

omit [FiniteDimensional K L] [base.valuation.HasExtension target.valuation] in

theorem integralClosure_primesOver_base_maximal_subsingleton_of_fiber_subsingleton
    [Subsingleton
      (PrimeSpectrum (base.maximalIdeal.Fiber (integralClosureIntegers base target)))] :
    Subsingleton
      (Ideal.primesOver base.maximalIdeal (integralClosureIntegers base target)) := by
  constructor
  intro P Q
  let e := PrimeSpectrum.primesOverOrderIsoFiber
    base.toDVF.valuationSubring (integralClosureIntegers base target) base.maximalIdeal
  exact e.injective (Subsingleton.elim (e P) (e Q))

omit [base.valuation.HasExtension target.valuation] in

theorem integralClosure_primesOver_base_maximal_eq_singleton_of_fiber_subsingleton
    [Subsingleton
      (PrimeSpectrum (base.maximalIdeal.Fiber (integralClosureIntegers base target)))] :
    ∃ P : Ideal (integralClosureIntegers base target),
      Ideal.primesOver base.maximalIdeal (integralClosureIntegers base target) = {P} := by
  let : Subsingleton
      (Ideal.primesOver base.maximalIdeal (integralClosureIntegers base target)) :=
    (integralClosure_primesOver_base_maximal_subsingleton_of_fiber_subsingleton base target)
  rcases (integralClosure_primesOver_base_maximal_nonempty base target) with ⟨P⟩
  refine ⟨P, Set.eq_singleton_iff_unique_mem.mpr ⟨P.2, ?_⟩⟩
  intro Q hQ
  exact congrArg Subtype.val
    (Subsingleton.elim
      (⟨Q, hQ⟩ :
        Ideal.primesOver base.maximalIdeal (integralClosureIntegers base target)) P)

omit [base.valuation.HasExtension target.valuation] in

theorem integralClosure_isFractionRing :
    IsFractionRing (integralClosureIntegers base target) L := by
  let : IsFractionRing base.toDVF.valuationSubring K :=
    base_valuationSubring_isFractionRing (K := K) base
  exact
    (show IsFractionRing (integralClosure base.toDVF.valuationSubring L) L from
      integralClosure.isFractionRing_of_finite_extension K L)

omit [base.valuation.HasExtension target.valuation] in

theorem integralClosure_mem_or_inv_of_integralClosure_valuationRing
    [ValuationRing (integralClosureIntegers base target)] :
    ∀ z : L,
      z ∈ (integralClosure base.toDVF.valuationSubring L).toSubring ∨
        z⁻¹ ∈ (integralClosure base.toDVF.valuationSubring L).toSubring := by
  let : IsFractionRing (integralClosureIntegers base target) L :=
    (integralClosure_isFractionRing base target)
  intro z
  rcases ValuationRing.isInteger_or_isInteger
      (R := (integralClosureIntegers base target)) (K := L) z with hz | hz
  · left
    rcases hz with ⟨y, hy⟩
    rw [← hy]
    exact y.2
  · right
    rcases hz with ⟨y, hy⟩
    rw [← hy]
    exact y.2

omit [base.valuation.HasExtension target.valuation] in

theorem integralClosure_isDedekindDomain
    [IsFractionRing base.toDVF.valuationSubring K] [Algebra.IsSeparable K L] :
    IsDedekindDomain (integralClosureIntegers base target) := by
  exact
    (show IsDedekindDomain (integralClosure base.toDVF.valuationSubring L) from
      integralClosure.isDedekindDomain base.toDVF.valuationSubring K L)

omit [FiniteDimensional K L] [base.valuation.HasExtension target.valuation] in

theorem integralClosure_isLocalRing_of_primesOver_base_maximal_eq_singleton
    (P : Ideal (integralClosureIntegers base target))
    (hP :
      Ideal.primesOver base.maximalIdeal (integralClosureIntegers base target) = {P}) :
    IsLocalRing (integralClosureIntegers base target) := by
  let : Algebra.IsIntegral base.toDVF.valuationSubring (integralClosureIntegers base target) :=
    (integralClosure_isIntegral base target)
  have hPmem : P ∈ Ideal.primesOver base.maximalIdeal (integralClosureIntegers base target) := by
    rw [hP]
    exact Set.mem_singleton P
  let : Nonempty (MaximalSpectrum (integralClosureIntegers base target)) :=
    ⟨⟨P, Ideal.isMaximal_of_mem_primesOver hPmem⟩⟩
  have hsub :
      Subsingleton (MaximalSpectrum (integralClosureIntegers base target)) := by
    constructor
    intro M N
    apply MaximalSpectrum.ext
    have hMcomap :
        (M.asIdeal.comap
            (algebraMap base.toDVF.valuationSubring (integralClosureIntegers base target))) =
          base.maximalIdeal :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
          (R := base.toDVF.valuationSubring)
          (S := (integralClosureIntegers base target))
          (algebraMap base.toDVF.valuationSubring (integralClosureIntegers base target))
          (fun x => Algebra.IsIntegral.isIntegral x) M.asIdeal)
    have hNcomap :
        (N.asIdeal.comap
            (algebraMap base.toDVF.valuationSubring (integralClosureIntegers base target))) =
          base.maximalIdeal :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
          (R := base.toDVF.valuationSubring)
          (S := (integralClosureIntegers base target))
          (algebraMap base.toDVF.valuationSubring (integralClosureIntegers base target))
          (fun x => Algebra.IsIntegral.isIntegral x) N.asIdeal)
    have hMmem :
        M.asIdeal ∈ Ideal.primesOver base.maximalIdeal
          (integralClosureIntegers base target) :=
      ⟨M.isMaximal.isPrime, ⟨hMcomap.symm⟩⟩
    have hNmem :
        N.asIdeal ∈ Ideal.primesOver base.maximalIdeal
          (integralClosureIntegers base target) :=
      ⟨N.isMaximal.isPrime, ⟨hNcomap.symm⟩⟩
    have hMeq : M.asIdeal = P := by
      simpa [hP] using hMmem
    have hNeq : N.asIdeal = P := by
      simpa [hP] using hNmem
    exact hMeq.trans hNeq.symm
  exact IsLocalRing.of_singleton_maximalSpectrum

omit [base.valuation.HasExtension target.valuation] in

theorem integralClosure_isLocalRing_of_base_maximal_fiber_subsingleton
    [Subsingleton
      (PrimeSpectrum (base.maximalIdeal.Fiber (integralClosureIntegers base target)))] :
    IsLocalRing (integralClosureIntegers base target) := by
  rcases
      (integralClosure_primesOver_base_maximal_eq_singleton_of_fiber_subsingleton
        base target) with
    ⟨P, hP⟩
  exact (integralClosure_isLocalRing_of_primesOver_base_maximal_eq_singleton base target) P hP

omit [base.valuation.HasExtension target.valuation] in

theorem integralClosure_isLocalRing_of_base_maximal_fiber_idempotents_lift
    [Algebra.IsSeparable K L]
    (hlift :
      ∀ e : base.maximalIdeal.Fiber (integralClosureIntegers base target),
        IsIdempotentElem e →
          ∃ b : (integralClosureIntegers base target),
            IsIdempotentElem b ∧
              Algebra.TensorProduct.includeRight b = e) :
    IsLocalRing (integralClosureIntegers base target) := by
  let : Subsingleton
      (PrimeSpectrum (base.maximalIdeal.Fiber (integralClosureIntegers base target))) :=
    (integralClosure_base_maximal_fiber_subsingleton_of_idempotents_lift base target) hlift
  exact (integralClosure_isLocalRing_of_base_maximal_fiber_subsingleton base target)

omit [base.valuation.HasExtension target.valuation] in

theorem integralClosure_valuationRing_of_isLocalRing
    [Algebra.IsSeparable K L]
    [IsLocalRing (integralClosureIntegers base target)] :
    ValuationRing (integralClosureIntegers base target) := by
  let : IsFractionRing base.toDVF.valuationSubring K :=
    base_valuationSubring_isFractionRing (K := K) base
  let : IsIntegrallyClosed base.toDVF.valuationSubring :=
    base_valuationSubring_isIntegrallyClosed (K := K) base
  let : IsNoetherianRing base.toDVF.valuationSubring :=
    base_valuationSubring_isNoetherianRing (K := K) base
  let : IsDomain (integralClosureIntegers base target) := by
    exact inferInstanceAs
      (IsDomain (integralClosure base.toDVF.valuationSubring L))
  let : IsDedekindDomain (integralClosureIntegers base target) :=
    (integralClosure_isDedekindDomain base target)
  exact
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
      (integralClosureIntegers base target)).out 3 2).mp
      (show IsDedekindDomain (integralClosureIntegers base target) from inferInstance)

omit [base.valuation.HasExtension target.valuation] in

theorem integralClosure_mem_or_inv_of_isLocalRing
    [Algebra.IsSeparable K L]
    [IsLocalRing (integralClosureIntegers base target)] :
    ∀ z : L,
      z ∈ (integralClosure base.toDVF.valuationSubring L).toSubring ∨
        z⁻¹ ∈ (integralClosure base.toDVF.valuationSubring L).toSubring := by
  let : ValuationRing (integralClosureIntegers base target) :=
    (integralClosure_valuationRing_of_isLocalRing base target)
  exact (integralClosure_mem_or_inv_of_integralClosure_valuationRing base target)

theorem target_valuationSubring_isDiscreteValuationRing
     :
    IsDiscreteValuationRing target.toDVF.valuationSubring :=
  target.valuationSubring_isDiscreteValuationRing

end ValuedExtension

namespace ValuedExtension.Henselian

variable {K : Type u} {L : Type w} [Field K] [Field L]
variable [Algebra K L] [FiniteDimensional K L]
variable (base : HenselianDVF.{u, v} K) (target : HenselianDVF.{w, x} L)
variable [base.toDVF.valuation.HasExtension target.toDVF.valuation]

abbrev integralClosureIntegers (base : HenselianDVF.{u, v} K)
    (_target : HenselianDVF.{w, x} L) : Type _ :=
  integralClosure base.toDVF.valuationSubring L

omit [FiniteDimensional K L]
    [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_isIntegralClosure :
    IsIntegralClosure (integralClosureIntegers base target) base.toDVF.valuationSubring L := by
  exact inferInstanceAs
    (IsIntegralClosure (integralClosure base.toDVF.valuationSubring L)
      base.toDVF.valuationSubring L)

omit [FiniteDimensional K L]
    [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_isIntegral :
    Algebra.IsIntegral base.toDVF.valuationSubring (integralClosureIntegers base target) := by
  exact inferInstanceAs
    (Algebra.IsIntegral base.toDVF.valuationSubring
      (integralClosure base.toDVF.valuationSubring L))

omit [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_algebraMap_injective
     :
    Function.Injective
      (algebraMap base.toDVF.valuationSubring (integralClosureIntegers base target)) := by
  intro x y hxy
  apply Subtype.ext
  apply FaithfulSMul.algebraMap_injective K L
  exact congrArg (fun z : (integralClosureIntegers base target) => (z : L)) hxy

omit [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_faithfulSMul :
    FaithfulSMul base.toDVF.valuationSubring (integralClosureIntegers base target) :=
  (faithfulSMul_iff_algebraMap_injective
    base.toDVF.valuationSubring (integralClosureIntegers base target)).mpr
    (integralClosure_algebraMap_injective base target)

omit [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem moduleFinite_integralClosureIntegers
    [Algebra.IsSeparable K L] :
    Module.Finite base.toDVF.valuationSubring (integralClosureIntegers base target) := by
  let : IsFractionRing base.toDVF.valuationSubring K :=
    base.toDVF.valuationSubring_isFractionRing
  let : IsIntegrallyClosed base.toDVF.valuationSubring :=
    base.toDVF.valuationSubring_isIntegrallyClosed
  let : IsNoetherianRing base.toDVF.valuationSubring :=
    base.toDVF.valuationSubring_isNoetherianRing
  exact
    (show Module.Finite base.toDVF.valuationSubring
        (integralClosure base.toDVF.valuationSubring L) from
      IsIntegralClosure.finite base.toDVF.valuationSubring K L
        (integralClosure base.toDVF.valuationSubring L))

omit [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_quasiFinite
    [Algebra.IsSeparable K L] :
    Algebra.QuasiFinite base.toDVF.valuationSubring (integralClosureIntegers base target) := by
  let : Module.Finite base.toDVF.valuationSubring (integralClosureIntegers base target) :=
    (moduleFinite_integralClosureIntegers base target)
  infer_instance

omit [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_base_maximal_fiber_isArtinianRing
    [Algebra.IsSeparable K L] :
    IsArtinianRing (base.maximalIdeal.Fiber (integralClosureIntegers base target)) := by
  let : Algebra.QuasiFinite base.toDVF.valuationSubring (integralClosureIntegers base target) :=
    (integralClosure_quasiFinite base target)
  infer_instance

omit [FiniteDimensional K L]
    [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_base_maximal_fiber_includeRight_ker_eq_maximalIdeal_map
     :
    RingHom.ker
        ((Algebra.TensorProduct.includeRight :
          (integralClosureIntegers base target) →ₐ[base.toDVF.valuationSubring]
            base.maximalIdeal.Fiber (integralClosureIntegers base target)) :
          (integralClosureIntegers base target) →+*
            base.maximalIdeal.Fiber (integralClosureIntegers base target)) =
      base.maximalIdeal.map
        (algebraMap base.toDVF.valuationSubring (integralClosureIntegers base target)) := by
  simpa using
    (ValuedExtension.maximalIdeal_fiber_includeRight_ker_eq_maximalIdeal_map
      (R := base.toDVF.valuationSubring) (S := (integralClosureIntegers base target)))

omit [FiniteDimensional K L]
    [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_base_maximal_map_restrictScalars_le_module_jacobson
     :
    (base.maximalIdeal.map
        (algebraMap base.toDVF.valuationSubring
          (integralClosureIntegers base target))).restrictScalars
      base.toDVF.valuationSubring ≤
        Module.jacobson base.toDVF.valuationSubring (integralClosureIntegers base target) :=
  ideal_map_restrictScalars_le_module_jacobson_of_henselianRing

omit [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_base_maximal_map_le_jacobson_bot
    [Algebra.IsSeparable K L] :
    base.maximalIdeal.map
        (algebraMap base.toDVF.valuationSubring (integralClosureIntegers base target)) ≤
      Ideal.jacobson (⊥ : Ideal (integralClosureIntegers base target)) := by
  let : Module.Finite base.toDVF.valuationSubring (integralClosureIntegers base target) :=
    (moduleFinite_integralClosureIntegers base target)
  exact ideal_map_le_jacobson_bot_of_henselianRing_of_moduleFinite

omit [FiniteDimensional K L]
    [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_idempotent_eq_zero_or_one
    (e : (integralClosureIntegers base target))
    (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  let : IsDomain (integralClosureIntegers base target) := by
    exact inferInstanceAs
      (IsDomain (integralClosure base.toDVF.valuationSubring L))
  exact IsIdempotentElem.iff_eq_zero_or_one.mp he

omit [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_base_maximal_fiber_subsingleton_of_idempotents_lift
    [Algebra.IsSeparable K L]
    (hlift :
      ∀ e : base.maximalIdeal.Fiber (integralClosureIntegers base target),
        IsIdempotentElem e →
          ∃ b : (integralClosureIntegers base target),
            IsIdempotentElem b ∧
              Algebra.TensorProduct.includeRight b = e) :
    Subsingleton
      (PrimeSpectrum (base.maximalIdeal.Fiber (integralClosureIntegers base target))) := by
  let : IsArtinianRing
      (base.maximalIdeal.Fiber (integralClosureIntegers base target)) :=
    (integralClosure_base_maximal_fiber_isArtinianRing base target)
  refine ValuedExtension.primeSpectrum_subsingleton_of_isArtinianRing_of_idempotents_trivial ?_
  intro e he
  rcases hlift e he with ⟨b, hbidem, hbmap⟩
  rcases (integralClosure_idempotent_eq_zero_or_one base target) b hbidem with rfl | rfl
  · left
    rw [← hbmap]
    simp
  · right
    rw [← hbmap]
    exact (Algebra.TensorProduct.includeRight :
      (integralClosureIntegers base target) →ₐ[base.toDVF.valuationSubring]
        base.maximalIdeal.Fiber (integralClosureIntegers base target)).map_one

omit [FiniteDimensional K L]
    [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem
integralClosure_base_maximal_fiber_idempotents_lift_of_includeRight_surjective_henselianRing_ker
    (hsurj :
      Function.Surjective
        (Algebra.TensorProduct.includeRight :
          (integralClosureIntegers base target) →ₐ[base.toDVF.valuationSubring]
            base.maximalIdeal.Fiber (integralClosureIntegers base target)))
    [HenselianRing (integralClosureIntegers base target)
      (RingHom.ker
        ((Algebra.TensorProduct.includeRight :
          (integralClosureIntegers base target) →ₐ[base.toDVF.valuationSubring]
            base.maximalIdeal.Fiber (integralClosureIntegers base target)) :
          (integralClosureIntegers base target) →+*
            base.maximalIdeal.Fiber (integralClosureIntegers base target)))] :
    ∀ e : base.maximalIdeal.Fiber (integralClosureIntegers base target),
      IsIdempotentElem e →
        ∃ b : (integralClosureIntegers base target),
          IsIdempotentElem b ∧
            Algebra.TensorProduct.includeRight b = e := by
  intro e he
  let φ : (integralClosureIntegers base target) →+*
      base.maximalIdeal.Fiber (integralClosureIntegers base target) :=
    (Algebra.TensorProduct.includeRight :
      (integralClosureIntegers base target) →ₐ[base.toDVF.valuationSubring]
        base.maximalIdeal.Fiber (integralClosureIntegers base target))
  have hsurjφ : Function.Surjective φ := by
    simpa [φ] using hsurj
  rcases exists_idempotent_lift_of_surjective_henselianRing_ker
      φ hsurjφ e he with
    ⟨b, hbidem, hbmap⟩
  exact ⟨b, hbidem, by simpa [φ] using hbmap⟩

omit [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_base_maximal_fiber_subsingleton_of_includeRight_surjective_henselianRing_ker
    [Algebra.IsSeparable K L]
    (hsurj :
      Function.Surjective
        (Algebra.TensorProduct.includeRight :
          (integralClosureIntegers base target) →ₐ[base.toDVF.valuationSubring]
            base.maximalIdeal.Fiber (integralClosureIntegers base target)))
    [HenselianRing (integralClosureIntegers base target)
      (RingHom.ker
        ((Algebra.TensorProduct.includeRight :
          (integralClosureIntegers base target) →ₐ[base.toDVF.valuationSubring]
            base.maximalIdeal.Fiber (integralClosureIntegers base target)) :
          (integralClosureIntegers base target) →+*
            base.maximalIdeal.Fiber (integralClosureIntegers base target)))] :
    Subsingleton
      (PrimeSpectrum (base.maximalIdeal.Fiber (integralClosureIntegers base target))) := by
  refine
    (integralClosure_base_maximal_fiber_subsingleton_of_idempotents_lift base target) ?_
  exact (
integralClosure_base_maximal_fiber_idempotents_lift_of_includeRight_surjective_henselianRing_ker
    base target) hsurj

omit [FiniteDimensional K L]
    [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_base_maximal_fiber_idempotents_lift_of_includeRight_henselianRing_ker
    [HenselianRing (integralClosureIntegers base target)
      (RingHom.ker
        ((Algebra.TensorProduct.includeRight :
          (integralClosureIntegers base target) →ₐ[base.toDVF.valuationSubring]
            base.maximalIdeal.Fiber (integralClosureIntegers base target)) :
          (integralClosureIntegers base target) →+*
            base.maximalIdeal.Fiber (integralClosureIntegers base target)))] :
    ∀ e : base.maximalIdeal.Fiber (integralClosureIntegers base target),
      IsIdempotentElem e →
        ∃ b : (integralClosureIntegers base target),
          IsIdempotentElem b ∧
            Algebra.TensorProduct.includeRight b = e := by
  refine (
integralClosure_base_maximal_fiber_idempotents_lift_of_includeRight_surjective_henselianRing_ker
    base target) ?_
  simpa using
    (ValuedExtension.maximalIdeal_fiber_includeRight_surjective
      (R := base.toDVF.valuationSubring) (S := (integralClosureIntegers base target)))

omit [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_base_maximal_fiber_subsingleton_of_includeRight_henselianRing_ker
    [Algebra.IsSeparable K L]
    [HenselianRing (integralClosureIntegers base target)
      (RingHom.ker
        ((Algebra.TensorProduct.includeRight :
          (integralClosureIntegers base target) →ₐ[base.toDVF.valuationSubring]
            base.maximalIdeal.Fiber (integralClosureIntegers base target)) :
          (integralClosureIntegers base target) →+*
            base.maximalIdeal.Fiber (integralClosureIntegers base target)))] :
    Subsingleton
      (PrimeSpectrum (base.maximalIdeal.Fiber (integralClosureIntegers base target))) := by
  refine
    (integralClosure_base_maximal_fiber_subsingleton_of_idempotents_lift base target) ?_
  exact
    (integralClosure_base_maximal_fiber_idempotents_lift_of_includeRight_henselianRing_ker
      base target)

omit [FiniteDimensional K L]
    [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_base_maximal_fiber_idempotents_lift_of_henselianRing_maximalIdeal_map
    [HenselianRing (integralClosureIntegers base target)
      (base.maximalIdeal.map
        (algebraMap base.toDVF.valuationSubring (integralClosureIntegers base target)))] :
    ∀ e : base.maximalIdeal.Fiber (integralClosureIntegers base target),
      IsIdempotentElem e →
        ∃ b : (integralClosureIntegers base target),
          IsIdempotentElem b ∧
            Algebra.TensorProduct.includeRight b = e := by
  let : HenselianRing (integralClosureIntegers base target)
      (RingHom.ker
        ((Algebra.TensorProduct.includeRight :
          (integralClosureIntegers base target) →ₐ[base.toDVF.valuationSubring]
            base.maximalIdeal.Fiber (integralClosureIntegers base target)) :
          (integralClosureIntegers base target) →+*
            base.maximalIdeal.Fiber (integralClosureIntegers base target))) := by
    rw [(integralClosure_base_maximal_fiber_includeRight_ker_eq_maximalIdeal_map base target)]
    infer_instance
  exact
    (integralClosure_base_maximal_fiber_idempotents_lift_of_includeRight_henselianRing_ker
      base target)

omit [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_base_maximal_fiber_subsingleton_of_henselianRing_maximalIdeal_map
    [Algebra.IsSeparable K L]
    [HenselianRing (integralClosureIntegers base target)
      (base.maximalIdeal.map
        (algebraMap base.toDVF.valuationSubring (integralClosureIntegers base target)))] :
    Subsingleton
      (PrimeSpectrum (base.maximalIdeal.Fiber (integralClosureIntegers base target))) := by
  let : HenselianRing (integralClosureIntegers base target)
      (RingHom.ker
        ((Algebra.TensorProduct.includeRight :
          (integralClosureIntegers base target) →ₐ[base.toDVF.valuationSubring]
            base.maximalIdeal.Fiber (integralClosureIntegers base target)) :
          (integralClosureIntegers base target) →+*
            base.maximalIdeal.Fiber (integralClosureIntegers base target))) := by
    rw [(integralClosure_base_maximal_fiber_includeRight_ker_eq_maximalIdeal_map base target)]
    infer_instance
  exact
    (integralClosure_base_maximal_fiber_subsingleton_of_includeRight_henselianRing_ker base target)

omit [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_primesOver_base_maximal_nonempty
     :
    Nonempty (Ideal.primesOver base.maximalIdeal (integralClosureIntegers base target)) := by
  let : Algebra.IsIntegral base.toDVF.valuationSubring (integralClosureIntegers base target) :=
    (integralClosure_isIntegral base target)
  let : FaithfulSMul base.toDVF.valuationSubring (integralClosureIntegers base target) :=
    (integralClosure_faithfulSMul base target)
  rcases Ideal.exists_maximal_ideal_liesOver_of_isIntegral
      (S := (integralClosureIntegers base target)) base.maximalIdeal with
    ⟨P, hPmax, hPover⟩
  exact ⟨⟨P, hPmax.isPrime, hPover⟩⟩

omit [FiniteDimensional K L]
    [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_primesOver_base_maximal_subsingleton_of_fiber_subsingleton
    [Subsingleton
      (PrimeSpectrum (base.maximalIdeal.Fiber (integralClosureIntegers base target)))] :
    Subsingleton
      (Ideal.primesOver base.maximalIdeal (integralClosureIntegers base target)) := by
  constructor
  intro P Q
  let e := PrimeSpectrum.primesOverOrderIsoFiber
    base.toDVF.valuationSubring (integralClosureIntegers base target) base.maximalIdeal
  exact e.injective (Subsingleton.elim (e P) (e Q))

omit [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_primesOver_base_maximal_eq_singleton_of_fiber_subsingleton
    [Subsingleton
      (PrimeSpectrum (base.maximalIdeal.Fiber (integralClosureIntegers base target)))] :
    ∃ P : Ideal (integralClosureIntegers base target),
      Ideal.primesOver base.maximalIdeal (integralClosureIntegers base target) = {P} := by
  let : Subsingleton
      (Ideal.primesOver base.maximalIdeal (integralClosureIntegers base target)) :=
    (integralClosure_primesOver_base_maximal_subsingleton_of_fiber_subsingleton base target)
  rcases (integralClosure_primesOver_base_maximal_nonempty base target) with ⟨P⟩
  refine ⟨P, Set.eq_singleton_iff_unique_mem.mpr ⟨P.2, ?_⟩⟩
  intro Q hQ
  exact congrArg Subtype.val
    (Subsingleton.elim
      (⟨Q, hQ⟩ :
        Ideal.primesOver base.maximalIdeal (integralClosureIntegers base target)) P)

omit [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_isFractionRing :
    IsFractionRing (integralClosureIntegers base target) L := by
  let : IsFractionRing base.toDVF.valuationSubring K :=
    base.toDVF.valuationSubring_isFractionRing
  change IsFractionRing (integralClosure base.toDVF.valuationSubring L) L
  exact integralClosure.isFractionRing_of_finite_extension K L

omit [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_mem_or_inv_of_integralClosure_valuationRing
    [ValuationRing (integralClosureIntegers base target)] :
    ∀ z : L,
      z ∈ (integralClosure base.toDVF.valuationSubring L).toSubring ∨
        z⁻¹ ∈ (integralClosure base.toDVF.valuationSubring L).toSubring := by
  let : IsFractionRing (integralClosureIntegers base target) L :=
    (integralClosure_isFractionRing base target)
  intro z
  rcases ValuationRing.isInteger_or_isInteger
      (R := (integralClosureIntegers base target)) (K := L) z with hz | hz
  · left
    rcases hz with ⟨y, hy⟩
    rw [← hy]
    exact y.2
  · right
    rcases hz with ⟨y, hy⟩
    rw [← hy]
    exact y.2

omit [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_isDedekindDomain
    [IsFractionRing base.toDVF.valuationSubring K] [Algebra.IsSeparable K L] :
    IsDedekindDomain (integralClosureIntegers base target) := by
  change IsDedekindDomain (integralClosure base.toDVF.valuationSubring L)
  exact integralClosure.isDedekindDomain base.toDVF.valuationSubring K L

omit [FiniteDimensional K L]
    [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_isLocalRing_of_primesOver_base_maximal_eq_singleton
    (P : Ideal (integralClosureIntegers base target))
    (hP :
      Ideal.primesOver base.maximalIdeal (integralClosureIntegers base target) = {P}) :
    IsLocalRing (integralClosureIntegers base target) := by
  let : Algebra.IsIntegral base.toDVF.valuationSubring (integralClosureIntegers base target) :=
    (integralClosure_isIntegral base target)
  have hPmem : P ∈ Ideal.primesOver base.maximalIdeal (integralClosureIntegers base target) := by
    rw [hP]
    exact Set.mem_singleton P
  let : Nonempty (MaximalSpectrum (integralClosureIntegers base target)) :=
    ⟨⟨P, Ideal.isMaximal_of_mem_primesOver hPmem⟩⟩
  have hsub :
      Subsingleton (MaximalSpectrum (integralClosureIntegers base target)) := by
    constructor
    intro M N
    apply MaximalSpectrum.ext
    have hMcomap :
        (M.asIdeal.comap
            (algebraMap base.toDVF.valuationSubring (integralClosureIntegers base target))) =
          base.maximalIdeal :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
          (R := base.toDVF.valuationSubring)
          (S := (integralClosureIntegers base target))
          (algebraMap base.toDVF.valuationSubring (integralClosureIntegers base target))
          (fun x => Algebra.IsIntegral.isIntegral x) M.asIdeal)
    have hNcomap :
        (N.asIdeal.comap
            (algebraMap base.toDVF.valuationSubring (integralClosureIntegers base target))) =
          base.maximalIdeal :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
          (R := base.toDVF.valuationSubring)
          (S := (integralClosureIntegers base target))
          (algebraMap base.toDVF.valuationSubring (integralClosureIntegers base target))
          (fun x => Algebra.IsIntegral.isIntegral x) N.asIdeal)
    have hMmem :
        M.asIdeal ∈ Ideal.primesOver base.maximalIdeal
          (integralClosureIntegers base target) :=
      ⟨M.isMaximal.isPrime, ⟨hMcomap.symm⟩⟩
    have hNmem :
        N.asIdeal ∈ Ideal.primesOver base.maximalIdeal
          (integralClosureIntegers base target) :=
      ⟨N.isMaximal.isPrime, ⟨hNcomap.symm⟩⟩
    have hMeq : M.asIdeal = P := by
      simpa [hP] using hMmem
    have hNeq : N.asIdeal = P := by
      simpa [hP] using hNmem
    exact hMeq.trans hNeq.symm
  exact IsLocalRing.of_singleton_maximalSpectrum

omit [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_isLocalRing_of_base_maximal_fiber_subsingleton
    [Subsingleton
      (PrimeSpectrum (base.maximalIdeal.Fiber (integralClosureIntegers base target)))] :
    IsLocalRing (integralClosureIntegers base target) := by
  rcases
      (integralClosure_primesOver_base_maximal_eq_singleton_of_fiber_subsingleton
        base target) with
    ⟨P, hP⟩
  exact (integralClosure_isLocalRing_of_primesOver_base_maximal_eq_singleton base target) P hP

omit [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_isLocalRing_of_base_maximal_fiber_idempotents_lift
    [Algebra.IsSeparable K L]
    (hlift :
      ∀ e : base.maximalIdeal.Fiber (integralClosureIntegers base target),
        IsIdempotentElem e →
          ∃ b : (integralClosureIntegers base target),
            IsIdempotentElem b ∧
              Algebra.TensorProduct.includeRight b = e) :
    IsLocalRing (integralClosureIntegers base target) := by
  let : Subsingleton
      (PrimeSpectrum (base.maximalIdeal.Fiber (integralClosureIntegers base target))) :=
    (integralClosure_base_maximal_fiber_subsingleton_of_idempotents_lift base target) hlift
  exact (integralClosure_isLocalRing_of_base_maximal_fiber_subsingleton base target)

omit [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_valuationRing_of_isLocalRing
    [Algebra.IsSeparable K L]
    [IsLocalRing (integralClosureIntegers base target)] :
    ValuationRing (integralClosureIntegers base target) := by
  let : IsFractionRing base.toDVF.valuationSubring K :=
    base.toDVF.valuationSubring_isFractionRing
  let : IsIntegrallyClosed base.toDVF.valuationSubring :=
    base.toDVF.valuationSubring_isIntegrallyClosed
  let : IsNoetherianRing base.toDVF.valuationSubring :=
    base.toDVF.valuationSubring_isNoetherianRing
  let : IsDomain (integralClosureIntegers base target) := by
    change IsDomain (integralClosure base.toDVF.valuationSubring L)
    infer_instance
  let : IsDedekindDomain (integralClosureIntegers base target) :=
    (integralClosure_isDedekindDomain base target)
  exact
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
      (integralClosureIntegers base target)).out 3 2).mp
      (show IsDedekindDomain (integralClosureIntegers base target) from inferInstance)

omit [base.toDVF.valuation.HasExtension target.toDVF.valuation] in

theorem integralClosure_mem_or_inv_of_isLocalRing
    [Algebra.IsSeparable K L]
    [IsLocalRing (integralClosureIntegers base target)] :
    ∀ z : L,
      z ∈ (integralClosure base.toDVF.valuationSubring L).toSubring ∨
        z⁻¹ ∈ (integralClosure base.toDVF.valuationSubring L).toSubring := by
  let : ValuationRing (integralClosureIntegers base target) :=
    (integralClosure_valuationRing_of_isLocalRing base target)
  exact (integralClosure_mem_or_inv_of_integralClosure_valuationRing base target)

theorem target_valuationSubring_isDiscreteValuationRing
     :
    IsDiscreteValuationRing target.toDVF.valuationSubring :=
  target.valuationSubring_isDiscreteValuationRing

end ValuedExtension.Henselian
end DiscreteValuationField

end

end ValuationTheory
end


-- ValuedFieldTheory.Valuation.DiscreteValuationField.FiniteExtension.Defectless
section
noncomputable section

namespace ValuationTheory.DiscreteValuationField.ValuedExtension

universe u v w x

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]

theorem isDefectless_of_moduleFinite
    (base : DVF.{u, v} K) (target : DVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.valuationSubring target.valuationSubring]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    IsDefectless base target := by
  classical
  let : FaithfulSMul base.valuationSubring target.valuationSubring :=
    FaithfulSMul.of_field_isFractionRing
      base.valuationSubring target.valuationSubring K L
  have hprimes :=
    IsLocalRing.primesOver_eq target.valuationSubring base.maximalIdeal_ne_bot
  have hq : target.maximalIdeal ∈ base.maximalIdeal.primesOver target.valuationSubring := by
    rw [hprimes]
    exact Set.mem_singleton target.maximalIdeal
  let : target.maximalIdeal.LiesOver base.maximalIdeal := hq.2
  let : Subsingleton (base.maximalIdeal.primesOver target.valuationSubring) :=
    Set.Subsingleton.coe_sort (by
      rw [hprimes]
      exact Set.subsingleton_singleton)
  have hsum :=
    Ideal.sum_ramification_inertia_eq_finrank base.maximalIdeal target.valuationSubring
  rw [Fintype.sum_subsingleton _ ⟨target.maximalIdeal, hq⟩] at hsum
  change Module.finrank K L =
    Ideal.ramificationIdx' base.maximalIdeal target.maximalIdeal *
      target.maximalIdeal.inertiaDeg base.valuationSubring
  rw [Ideal.ramificationIdx'_eq_ramificationIdx
      base.maximalIdeal target.maximalIdeal base.maximalIdeal_ne_bot,
    IsFractionRing.finrank_eq base.valuationSubring K target.valuationSubring L]
  exact hsum.symm

end ValuationTheory.DiscreteValuationField.ValuedExtension

end
end


-- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.TransferOrbitClosure
section
namespace ClassFormation

noncomputable section

open MulAction

theorem closedSubgroupGenerated_pow_eq_inf_stabilizer
    {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (H : Subgroup Q) [H.FiniteIndex]
    (hHclosed : IsClosed (H : Set Q)) (g : Q) (x : Q ⧸ H) :
    (closedSubgroupGenerated
        ({g ^ Function.minimalPeriod (g • ·) x} : Set Q) : Subgroup Q) =
      (closedSubgroupGenerated ({g} : Set Q) : Subgroup Q) ⊓
        MulAction.stabilizer Q x := by
  let m := Function.minimalPeriod (g • ·) x
  let V := MulAction.stabilizer Q x
  let t := x.out
  have hx : x = t • (QuotientGroup.mk 1 : Q ⧸ H) := by
    symm
    change QuotientGroup.mk (t * 1) = x
    rw [mul_one]
    exact Quotient.out_eq' x
  have hVeq : V = H.map (MulAut.conj t).toMonoidHom := by
    change MulAction.stabilizer Q x = _
    rw [hx, stabilizer_smul_eq_stabilizer_map_conj,
      MulAction.stabilizer_quotient]
  have hVclosed : IsClosed (V : Set Q) := by
    rw [hVeq, Subgroup.map_equiv_eq_comap_symm'
      (MulAut.conj t) H]
    change IsClosed ((fun y : Q => t⁻¹ * y * t) ⁻¹' (H : Set Q))
    simpa only [inv_inv] using
      hHclosed.preimage (IsTopologicalGroup.continuous_conj t⁻¹)
  let : V.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, hVeq,
      Subgroup.index_map_of_bijective (MulAut.conj t).bijective H]
    exact Subgroup.FiniteIndex.index_ne_zero
  have hVopen : IsOpen (V : Set Q) :=
    V.isOpen_of_isClosed_of_finiteIndex hVclosed
  have halg : Subgroup.zpowers g ⊓ V = Subgroup.zpowers (g ^ m) := by
    ext y
    constructor
    · rintro ⟨hy, hyV⟩
      obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      have hfix : g ^ z • x = x :=
        (mem_stabilizer_iff (G := Q)).mp hyV
      have hdvd : (m : ℤ) ∣ z :=
        zpow_smul_eq_iff_minimalPeriod_dvd.mp hfix
      obtain ⟨k, rfl⟩ := hdvd
      apply Subgroup.mem_zpowers_iff.mpr
      refine ⟨k, ?_⟩
      rw [zpow_mul, zpow_natCast]
    · intro hy
      obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hy
      rw [← hz]
      constructor
      · apply Subgroup.mem_zpowers_iff.mpr
        refine ⟨(m : ℤ) * z, ?_⟩
        rw [zpow_mul, zpow_natCast]
      · apply (mem_stabilizer_iff (G := Q)).mpr
        rw [← zpow_natCast g m, ← zpow_mul]
        apply zpow_smul_eq_iff_minimalPeriod_dvd.mpr
        exact dvd_mul_right (m : ℤ) z
  have hpow_le : Subgroup.zpowers (g ^ m) ≤ Subgroup.zpowers g :=
    Subgroup.zpowers_le_of_mem (Subgroup.npow_mem_zpowers g m)
  have hpowV : Subgroup.zpowers (g ^ m) ≤ V := by
    rw [← halg]
    exact inf_le_right
  have hsets : ((Subgroup.zpowers g : Set Q) ∩ (V : Set Q)) =
      (Subgroup.zpowers (g ^ m) : Set Q) :=
    congrArg (fun U : Subgroup Q => (U : Set Q)) halg
  change (Subgroup.closure ({g ^ m} : Set Q)).topologicalClosure =
    (Subgroup.closure ({g} : Set Q)).topologicalClosure ⊓ V
  rw [← Subgroup.zpowers_eq_closure, ← Subgroup.zpowers_eq_closure]
  ext y
  change y ∈ closure (Subgroup.zpowers (g ^ m) : Set Q) ↔
    y ∈ closure (Subgroup.zpowers g : Set Q) ∧ y ∈ V
  constructor
  · intro hy
    exact ⟨closure_mono hpow_le hy,
      closure_minimal hpowV hVclosed hy⟩
  · rintro ⟨hyg, hyV⟩
    have hyInter : y ∈ closure
        ((Subgroup.zpowers g : Set Q) ∩ (V : Set Q)) :=
      hVopen.closure_inter ⟨hyg, hyV⟩
    rwa [hsets] at hyInter

theorem mem_closedSubgroupGenerated_conjugate_iff
    {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (q x c : Q) :
    c ∈ (closedSubgroupGenerated ({x} : Set Q)).toSubgroup ↔
      q * c * q⁻¹ ∈
        (closedSubgroupGenerated ({q * x * q⁻¹} : Set Q)).toSubgroup := by
  let conjugationHom (g : Q) : Q →ₜ* Q :=
    { toMonoidHom := (MulAut.conj g).toMonoidHom
      continuous_toFun := IsTopologicalGroup.continuous_conj g }
  constructor
  · intro hc
    exact map_mem_closedSubgroupGenerated_singleton
      (conjugationHom q) x hc
  · intro hc
    have h := map_mem_closedSubgroupGenerated_singleton
      (conjugationHom q⁻¹) (q * x * q⁻¹) hc
    change q⁻¹ * (q * c * q⁻¹) * (q⁻¹)⁻¹ ∈
      (closedSubgroupGenerated
        ({q⁻¹ * (q * x * q⁻¹) * (q⁻¹)⁻¹} : Set Q)).toSubgroup at h
    simpa [mul_assoc] using h

end
end ClassFormation
end


-- ValuedFieldTheory.Valuation.AbsoluteValue.Completion
section
noncomputable section

open scoped Topology

namespace AbsoluteValue

universe u v w

noncomputable def completionAbsoluteValue
    {K : Type u} [Field K] (vK : AbsoluteValue K ℝ) :
    AbsoluteValue vK.Completion ℝ :=
  NormedField.toAbsoluteValue vK.Completion

@[simp]
theorem completionAbsoluteValue_coe
    {K : Type u} [Field K] (vK : AbsoluteValue K ℝ) (x : K) :
    completionAbsoluteValue vK (algebraMap K vK.Completion x) = vK x := by
  rw [Completion.algebraMap_def]
  exact Completion.norm_coe _

theorem completionAbsoluteValue_uniformSpace_eq
    {K : Type u} [Field K] (vK : AbsoluteValue K ℝ) :
    (completionAbsoluteValue vK).uniformSpace =
      (inferInstance : UniformSpace vK.Completion) := by
  ext s
  rw [(AbsoluteValue.hasBasis_uniformity
      (completionAbsoluteValue vK)).mem_iff,
    Metric.uniformity_basis_dist.mem_iff]
  have hdist : ∀ p : vK.Completion × vK.Completion,
      dist p.1 p.2 = completionAbsoluteValue vK (p.1 - p.2) := by
    intro p
    rw [dist_eq_norm]
    rfl
  simp [hdist, AbsoluteValue.map_sub]

theorem completionAbsoluteValue_complete
    {K : Type u} [Field K] (vK : AbsoluteValue K ℝ) :
    CompleteSpace (WithAbs (completionAbsoluteValue vK)) := by
  let e := WithAbs.equiv (completionAbsoluteValue vK)
  have he : Isometry e :=
    AddMonoidHomClass.isometry_of_norm e.toRingHom fun _ ↦ rfl
  exact (completeSpace_congr (e := e.toEquiv) he.isUniformEmbedding).2 inferInstance

theorem completionAbsoluteValue_isNontrivial
    {K : Type u} [Field K] (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial) :
    (completionAbsoluteValue vK).IsNontrivial := by
  rcases hvK with ⟨x, hx0, hx1⟩
  refine ⟨algebraMap K vK.Completion x, (map_ne_zero _).mpr hx0, ?_⟩
  simpa using hx1

noncomputable def toCompletion
    {K : Type u} [Field K] (vK : AbsoluteValue K ℝ) :
    K →+* vK.Completion :=
  algebraMap K vK.Completion

@[simp]
theorem toCompletion_apply
    {K : Type u} [Field K] (vK : AbsoluteValue K ℝ) (x : K) :
    toCompletion vK x = ((WithAbs.equiv vK).symm x : vK.Completion) :=
  Completion.algebraMap_def vK x

@[simp]
theorem toCompletion_eq_algebraMap
    {K : Type u} [Field K] (vK : AbsoluteValue K ℝ) (x : K) :
    toCompletion vK x = algebraMap K vK.Completion x :=
  rfl

theorem denseRange_toCompletion
    {K : Type u} [Field K] (vK : AbsoluteValue K ℝ) :
    DenseRange (toCompletion vK) := by
  have h := (Completion.denseRange_coe vK).comp (WithAbs.toAbs_surjective vK).denseRange
    (Completion.continuous_coe vK)
  have hr (x : K) : (WithAbs.equiv vK).symm x = WithAbs.toAbs vK x := rfl
  simpa only [Function.comp_def, funext (toCompletion_apply vK),hr] using h

noncomputable def baseToExtensionCompletion
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (wL : AbsoluteValue L ℝ) :
    WithAbs vK →+* wL.Completion :=
  Completion.ofCompletion.comp (UniformSpace.Completion.coeRingHom.comp
    (algebraMap (WithAbs vK) (WithAbs wL)))

private theorem baseToExtensionCompletion_norm
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (wL : AbsoluteValue L ℝ)
    (hw : Extends vK wL) (x : WithAbs vK) :
    ‖baseToExtensionCompletion vK wL x‖ = ‖x‖ := by
  change ‖Completion.ofCompletion (((algebraMap (WithAbs vK) (WithAbs wL)) x : WithAbs wL) :
    UniformSpace.Completion (WithAbs wL))‖ = ‖x‖
  rw [Completion.norm_ofCompletion, UniformSpace.Completion.norm_coe, WithAbs.norm_eq_apply_ofAbs,
    WithAbs.norm_eq_apply_ofAbs, WithAbs.ofAbs_algebraMap]
  exact hw x.ofAbs

theorem baseToExtensionCompletion_isometry
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (wL : AbsoluteValue L ℝ)
    (hw : Extends vK wL) :
    Isometry (baseToExtensionCompletion vK wL) :=
  AddMonoidHomClass.isometry_of_norm _
    (baseToExtensionCompletion_norm vK wL hw)

noncomputable def completionMap
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (wL : AbsoluteValue L ℝ)
    (hw : Extends vK wL) :
    vK.Completion →+* wL.Completion :=
  (UniformSpace.Completion.extensionHom
    (baseToExtensionCompletion vK wL)
    (baseToExtensionCompletion_isometry vK wL hw).continuous).comp Completion.toCompletion

private theorem completionMap_withAbs_coe
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (wL : AbsoluteValue L ℝ)
    (hw : Extends vK wL) (x : WithAbs vK) :
    completionMap vK wL hw (x : vK.Completion) =
      baseToExtensionCompletion vK wL x :=
  by
    simp only [completionMap, RingHom.comp_apply, Completion.toCompletion_coe]
    exact UniformSpace.Completion.extensionHom_coe (baseToExtensionCompletion vK wL)
      (baseToExtensionCompletion_isometry vK wL hw).continuous x

@[simp]
theorem completionMap_coe
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (wL : AbsoluteValue L ℝ)
    (hw : Extends vK wL) (x : K) :
    completionMap vK wL hw (algebraMap K vK.Completion x) =
      toCompletion wL (algebraMap K L x) := by
  rw [Completion.algebraMap_def, completionMap_withAbs_coe, toCompletion_apply]
  change Completion.ofCompletion (((algebraMap (WithAbs vK) (WithAbs wL))
      ((algebraMap K (WithAbs vK)) x) : WithAbs wL) : UniformSpace.Completion (WithAbs wL)) = _
  rw [Completion.ofCompletion_coe]
  congr 1

theorem completionMap_isometry
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (wL : AbsoluteValue L ℝ)
    (hw : Extends vK wL) :
    Isometry (completionMap vK wL hw) :=
  (baseToExtensionCompletion_isometry vK wL hw).completion_extension.comp (Completion.isometry_toCompletion vK)

noncomputable abbrev completionAlgebra
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (wL : AbsoluteValue L ℝ)
    (hw : Extends vK wL) :
    Algebra vK.Completion wL.Completion :=
  (completionMap vK wL hw).toAlgebra

@[simp]
theorem completionAlgebra_algebraMap
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (wL : AbsoluteValue L ℝ)
    (hw : Extends vK wL) (x : vK.Completion) :
    @algebraMap vK.Completion wL.Completion _ _
        (completionAlgebra vK wL hw) x = completionMap vK wL hw x :=
  rfl

noncomputable abbrev extensionCompletionAlgebra
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (wL : AbsoluteValue L ℝ) :
    Algebra K wL.Completion :=
  ((toCompletion wL).comp (algebraMap K L)).toAlgebra

noncomputable def toCompletionAlgHom
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (wL : AbsoluteValue L ℝ) :
    letI := extensionCompletionAlgebra (K := K) wL
    L →ₐ[K] wL.Completion := by
  letI := extensionCompletionAlgebra (K := K) wL
  exact
    { __ := toCompletion wL
      commutes' _ := rfl }

theorem completion_isScalarTower
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (wL : AbsoluteValue L ℝ)
    (hw : Extends vK wL) :
    letI hK := extensionCompletionAlgebra (K := K) wL
    letI : SMul K wL.Completion := hK.toSMul
    letI := completionAlgebra vK wL hw
    IsScalarTower K vK.Completion wL.Completion := by
  let hK := extensionCompletionAlgebra (K := K) wL
  let : SMul K wL.Completion := hK.toSMul
  let := completionAlgebra vK wL hw
  exact IsScalarTower.of_algebraMap_eq fun x ↦
    (completionMap_coe vK wL hw x).symm

theorem completionAbsoluteValue_extends
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (wL : AbsoluteValue L ℝ)
    (hw : Extends vK wL) :
    letI := completionAlgebra vK wL hw
    Extends (completionAbsoluteValue vK) (completionAbsoluteValue wL) := by
  let := completionAlgebra vK wL hw
  intro x
  change ‖algebraMap vK.Completion wL.Completion x‖ = ‖x‖
  exact (completionMap_isometry vK wL hw).norm_map_of_map_zero
    (map_zero _) x

theorem completionAbsoluteValue_isNonarchimedean
    {K : Type u} [Field K] (vK : AbsoluteValue K ℝ)
    (hvK : IsNonarchimedean (vK : K → ℝ)) :
    IsNonarchimedean
      (completionAbsoluteValue vK : vK.Completion → ℝ) := by
  rw [isNonarchimedean_iff_bounded_nat]
  refine ⟨1, fun n ↦ ?_⟩
  rw [← map_natCast (algebraMap K vK.Completion) n, completionAbsoluteValue_coe]
  change vK (n : K) ≤ 1
  simpa using hvK.apply_natCast_le_one (by simp) (by simp)

theorem completionAbsoluteValue_range_eq
    {K : Type u} [Field K] (vK : AbsoluteValue K ℝ)
    (hvK : IsNonarchimedean (vK : K → ℝ)) :
    Set.range (completionAbsoluteValue vK) = Set.range vK := by
  let vC := completionAbsoluteValue vK
  have hvC : IsNonarchimedean (vC : vK.Completion → ℝ) :=
    completionAbsoluteValue_isNonarchimedean vK hvK
  apply Set.Subset.antisymm
  · rintro r ⟨y, rfl⟩
    by_cases hy : y = 0
    · subst y
      exact ⟨0, by simp⟩
    · have hypos : 0 < vC y := vC.pos hy
      obtain ⟨x, hx⟩ :=
        (denseRange_toCompletion vK).exists_dist_lt y hypos
      have hclose :
          vC (y - algebraMap K vK.Completion x) < vC y := by
        change dist y (toCompletion vK x) < ‖y‖ at hx
        change ‖y - toCompletion vK x‖ < ‖y‖
        simpa only [dist_eq_norm] using hx
      have hne : vC y ≠ vC (-(y - algebraMap K vK.Completion x)) := by
        rw [AbsoluteValue.map_neg]
        exact ne_of_gt hclose
      have hsum := IsNonarchimedean.add_eq_max_of_ne
        (fun a => vC.map_neg a) hvC hne
      refine ⟨x, ?_⟩
      calc
        vK x = vC (algebraMap K vK.Completion x) :=
          (completionAbsoluteValue_coe vK x).symm
        _ = vC (y + -(y - algebraMap K vK.Completion x)) := by
          congr 1
          ring
        _ = max (vC y) (vC (-(y - algebraMap K vK.Completion x))) := hsum
        _ = vC y := by
          rw [AbsoluteValue.map_neg]
          exact max_eq_left hclose.le
  · rintro r ⟨x, rfl⟩
    exact ⟨algebraMap K vK.Completion x,
      completionAbsoluteValue_coe vK x⟩

section CompleteTarget

variable {K : Type u} {D : Type w} [Field K] [Field D]

noncomputable def toCompleteTargetRingHom
    (vK : AbsoluteValue K ℝ) (vD : AbsoluteValue D ℝ)
    (i : K →+* D) :
    WithAbs vK →+* WithAbs vD :=
  (WithAbs.equiv vD).symm.toRingHom.comp
    (i.comp (WithAbs.equiv vK).toRingHom)

private theorem toCompleteTargetRingHom_norm
    (vK : AbsoluteValue K ℝ) (vD : AbsoluteValue D ℝ)
    (i : K →+* D) (hi : ∀ x : K, vD (i x) = vK x)
    (x : WithAbs vK) :
    ‖toCompleteTargetRingHom vK vD i x‖ = ‖x‖ := by
  change vD (i (WithAbs.equiv vK x)) = vK (WithAbs.equiv vK x)
  exact hi _

theorem toCompleteTargetRingHom_isometry
    (vK : AbsoluteValue K ℝ) (vD : AbsoluteValue D ℝ)
    (i : K →+* D) (hi : ∀ x : K, vD (i x) = vK x) :
    Isometry (toCompleteTargetRingHom vK vD i) :=
  AddMonoidHomClass.isometry_of_norm _
    (toCompleteTargetRingHom_norm vK vD i hi)

noncomputable def completionMapToCompleteTarget
    (vK : AbsoluteValue K ℝ) (vD : AbsoluteValue D ℝ)
    [CompleteSpace (WithAbs vD)]
    (i : K →+* D) (hi : ∀ x : K, vD (i x) = vK x) :
    vK.Completion →+* WithAbs vD :=
  (UniformSpace.Completion.extensionHom
    (toCompleteTargetRingHom vK vD i)
    (toCompleteTargetRingHom_isometry vK vD i hi).continuous).comp Completion.toCompletion

private theorem completionMapToCompleteTarget_withAbs_coe
    (vK : AbsoluteValue K ℝ) (vD : AbsoluteValue D ℝ)
    [CompleteSpace (WithAbs vD)]
    (i : K →+* D) (hi : ∀ x : K, vD (i x) = vK x)
    (x : WithAbs vK) :
    completionMapToCompleteTarget vK vD i hi
        (x : vK.Completion) =
      toCompleteTargetRingHom vK vD i x :=
  by
    simp only [completionMapToCompleteTarget, RingHom.comp_apply, Completion.toCompletion_coe]
    exact UniformSpace.Completion.extensionHom_coe (toCompleteTargetRingHom vK vD i)
      (toCompleteTargetRingHom_isometry vK vD i hi).continuous x

@[simp]
theorem completionMapToCompleteTarget_coe
    (vK : AbsoluteValue K ℝ) (vD : AbsoluteValue D ℝ)
    [CompleteSpace (WithAbs vD)]
    (i : K →+* D) (hi : ∀ x : K, vD (i x) = vK x)
    (x : K) :
    completionMapToCompleteTarget vK vD i hi
        (algebraMap K vK.Completion x) =
      (WithAbs.equiv vD).symm (i x) := by
  rw [Completion.algebraMap_def, completionMapToCompleteTarget_withAbs_coe]
  rfl

theorem completionMapToCompleteTarget_isometry
    (vK : AbsoluteValue K ℝ) (vD : AbsoluteValue D ℝ)
    [CompleteSpace (WithAbs vD)]
    (i : K →+* D) (hi : ∀ x : K, vD (i x) = vK x) :
    Isometry (completionMapToCompleteTarget vK vD i hi) :=
  (toCompleteTargetRingHom_isometry vK vD i hi).completion_extension.comp (Completion.isometry_toCompletion vK)

theorem completionMapToCompleteTarget_eq_of_coe_eq
    (vK : AbsoluteValue K ℝ) (vD : AbsoluteValue D ℝ)
    [CompleteSpace (WithAbs vD)]
    (i : K →+* D) (hi : ∀ x : K, vD (i x) = vK x)
    (g : vK.Completion →+* WithAbs vD) (hg : Continuous g)
    (hcoe : ∀ x : K,
      completionMapToCompleteTarget vK vD i hi
          (algebraMap K vK.Completion x) =
        g (algebraMap K vK.Completion x)) :
    completionMapToCompleteTarget vK vD i hi = g := by
  ext x
  refine Completion.induction_on x ?_ ?_
  · exact isClosed_eq
      (completionMapToCompleteTarget_isometry vK vD i hi).continuous hg
  · intro a
    have ha : (a : vK.Completion) =
        algebraMap K vK.Completion (WithAbs.equiv vK a) := by
      rw [Completion.algebraMap_def]
      change (a : vK.Completion) =
        (((WithAbs.equiv vK).symm (WithAbs.equiv vK a) : WithAbs vK) :
          vK.Completion)
      exact congrArg (fun z : WithAbs vK ↦ (z : vK.Completion))
        ((WithAbs.equiv vK).symm_apply_apply a).symm
    rw [ha]
    exact hcoe (WithAbs.equiv vK a)

end CompleteTarget

section CompleteTargetTower

variable {K : Type u} {L : Type v} {D : Type w}
variable [Field K] [Field L] [Field D] [Algebra K L]

@[simp]
theorem completionMapToCompleteTarget_comp_completionMap_coe
    (vK : AbsoluteValue K ℝ) (wL : AbsoluteValue L ℝ)
    (hw : Extends vK wL) (vD : AbsoluteValue D ℝ)
    [CompleteSpace (WithAbs vD)]
    (i : L →+* D) (hi : ∀ x : L, vD (i x) = wL x)
    (x : K) :
    completionMapToCompleteTarget wL vD i hi
        (completionMap vK wL hw (algebraMap K vK.Completion x)) =
      (WithAbs.equiv vD).symm (i (algebraMap K L x)) := by
  rw [completionMap_coe, toCompletion_eq_algebraMap,
    completionMapToCompleteTarget_coe]

theorem completionMapToCompleteTarget_comp_completionMap_eq_of_coe_eq
    (vK : AbsoluteValue K ℝ) (wL : AbsoluteValue L ℝ)
    (hw : Extends vK wL) (vD : AbsoluteValue D ℝ)
    [CompleteSpace (WithAbs vD)]
    (i : L →+* D) (hi : ∀ x : L, vD (i x) = wL x)
    (g : vK.Completion →+* WithAbs vD) (hg : Continuous g)
    (hcoe : ∀ x : K,
      (WithAbs.equiv vD).symm (i (algebraMap K L x)) =
        g (algebraMap K vK.Completion x)) :
    (completionMapToCompleteTarget wL vD i hi).comp
        (completionMap vK wL hw) = g := by
  ext x
  refine Completion.induction_on x ?_ ?_
  · exact isClosed_eq
      ((completionMapToCompleteTarget_isometry wL vD i hi).continuous.comp
        (completionMap_isometry vK wL hw).continuous) hg
  · intro a
    have ha : (a : vK.Completion) =
        algebraMap K vK.Completion (WithAbs.equiv vK a) := by
      rw [Completion.algebraMap_def]
      change (a : vK.Completion) =
        (((WithAbs.equiv vK).symm (WithAbs.equiv vK a) : WithAbs vK) :
          vK.Completion)
      exact congrArg (fun z : WithAbs vK ↦ (z : vK.Completion))
        ((WithAbs.equiv vK).symm_apply_apply a).symm
    rw [ha]
    exact
      (completionMapToCompleteTarget_comp_completionMap_coe
        vK wL hw vD i hi (WithAbs.equiv vK a)).trans
        (hcoe (WithAbs.equiv vK a))

end CompleteTargetTower

end AbsoluteValue

end
end


-- ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicLocalization
section
noncomputable section

namespace AbsoluteValue

universe u v

noncomputable def algebraicLocalization
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (wL : AbsoluteValue L ℝ)
    (hw : Extends vK wL) :
    letI := completionAlgebra vK wL hw
    IntermediateField vK.Completion wL.Completion := by
  let := completionAlgebra vK wL hw
  exact IntermediateField.adjoin vK.Completion
    (Set.range (toCompletion wL))

theorem toCompletion_mem_algebraicLocalization
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (wL : AbsoluteValue L ℝ)
    (hw : Extends vK wL) (x : L) :
    letI := completionAlgebra vK wL hw
    toCompletion wL x ∈ algebraicLocalization vK wL hw := by
  let := completionAlgebra vK wL hw
  exact IntermediateField.subset_adjoin vK.Completion _ ⟨x, rfl⟩

noncomputable def toAlgebraicLocalization
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (wL : AbsoluteValue L ℝ)
    (hw : Extends vK wL) :
    letI := completionAlgebra vK wL hw
    L →+* algebraicLocalization vK wL hw := by
  letI := completionAlgebra vK wL hw
  exact RingHom.codRestrict (toCompletion wL)
    (algebraicLocalization vK wL hw)
    (toCompletion_mem_algebraicLocalization vK wL hw)

@[simp]
theorem toAlgebraicLocalization_apply
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (wL : AbsoluteValue L ℝ)
    (hw : Extends vK wL) (x : L) :
    letI := completionAlgebra vK wL hw
    ((toAlgebraicLocalization vK wL hw x :
      algebraicLocalization vK wL hw) : wL.Completion) =
      toCompletion wL x := by
  let := completionAlgebra vK wL hw
  rfl

theorem algebraicLocalization_isAlgebraic
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (vK : AbsoluteValue K ℝ) (wL : AbsoluteValue L ℝ)
    (hw : Extends vK wL) :
    letI := completionAlgebra vK wL hw
    Algebra.IsAlgebraic vK.Completion
      (algebraicLocalization vK wL hw) := by
  let hK := extensionCompletionAlgebra (K := K) wL
  let : SMul K wL.Completion := hK.toSMul
  let := completionAlgebra vK wL hw
  let : IsScalarTower K vK.Completion wL.Completion :=
    completion_isScalarTower vK wL hw
  apply IntermediateField.isAlgebraic_adjoin
  intro z hz
  rcases hz with ⟨x, rfl⟩
  have hx : IsIntegral K x :=
    isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.isAlgebraic x)
  let : IsScalarTower K K wL.Completion :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hx' : IsIntegral K (toCompletion wL x) :=
    hx.map (toCompletionAlgHom (K := K) wL)
  exact IsIntegral.tower_top (A := vK.Completion) hx'

noncomputable def algebraicLocalizationAbsoluteValue
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (wL : AbsoluteValue L ℝ)
    (hw : Extends vK wL) :
    letI := completionAlgebra vK wL hw
    AbsoluteValue (algebraicLocalization vK wL hw) ℝ := by
  letI := completionAlgebra vK wL hw
  exact (completionAbsoluteValue wL).comp
    (algebraicLocalization vK wL hw).val.injective

theorem algebraicLocalizationAbsoluteValue_extends
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (wL : AbsoluteValue L ℝ)
    (hw : Extends vK wL) :
    letI := completionAlgebra vK wL hw
    Extends (completionAbsoluteValue vK)
      (algebraicLocalizationAbsoluteValue vK wL hw) := by
  let := completionAlgebra vK wL hw
  intro x
  change ‖completionMap vK wL hw x‖ = ‖x‖
  exact (completionMap_isometry vK wL hw).norm_map_of_map_zero
    (map_zero _) x

@[simp]
theorem algebraicLocalizationAbsoluteValue_toAlgebraicLocalization
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (wL : AbsoluteValue L ℝ)
    (hw : Extends vK wL) (x : L) :
    letI := completionAlgebra vK wL hw
    algebraicLocalizationAbsoluteValue vK wL hw
        (toAlgebraicLocalization vK wL hw x) = wL x := by
  let := completionAlgebra vK wL hw
  exact completionAbsoluteValue_coe wL x

@[simp]
theorem toAlgebraicLocalization_algebraMap
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (wL : AbsoluteValue L ℝ)
    (hw : Extends vK wL) (x : K) :
    letI := completionAlgebra vK wL hw
    toAlgebraicLocalization vK wL hw (algebraMap K L x) =
      algebraMap vK.Completion (algebraicLocalization vK wL hw)
        (algebraMap K vK.Completion x) := by
  let := completionAlgebra vK wL hw
  apply Subtype.ext
  exact (completionMap_coe vK wL hw x).symm

end AbsoluteValue

end
end


-- ValuedFieldTheory.Valuation.Completion.SeparablePolynomialFactors
section
noncomputable section

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

namespace ValuationTheory
namespace Completion

universe u

theorem separable_monic_eq_prod_distinctNormalizedFactors
    {F : Type u} [Field F] (p : F[X])
    (hpmonic : p.Monic) (hpsep : p.Separable) :
    p = ∏ g : DistinctNormalizedFactors p, (g.1 : F[X]) := by
  classical
  let : NormalizationMonoid F := inferInstance
  let : NormalizationMonoid F[X] := Polynomial.instNormalizationMonoid
  have hp0 : p ≠ 0 := hpmonic.ne_zero
  have hnodup : (normalizedFactors p).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hp0).1 hpsep.squarefree
  have hprod : (normalizedFactors p).prod = p := by
    simpa [hpmonic.leadingCoeff] using
      (Polynomial.leadingCoeff_mul_prod_normalizedFactors p)
  calc
    p = (normalizedFactors p).prod := hprod.symm
    _ = ∏ g : DistinctNormalizedFactors p, (g.1 : F[X]) := by
      change (normalizedFactors p).prod =
        ∏ g : {g : F[X] // g ∈ (normalizedFactors p).toFinset}, g.1
      rw [Finset.univ_eq_attach,
        Finset.prod_attach (f := fun x : F[X] ↦ x)]
      change (normalizedFactors p).prod =
        ((normalizedFactors p).toFinset.1.map id).prod
      rw [Multiset.toFinset_val, hnodup.dedup, Multiset.map_id]

theorem distinctNormalizedFactors_pairwise_coprime
    {F : Type u} [Field F] (p : F[X]) :
    ∀ i j : DistinctNormalizedFactors p, i ≠ j →
      IsCoprime (i.1 : F[X]) j.1 := by
  classical
  let : NormalizationMonoid F := inferInstance
  let : NormalizationMonoid F[X] := Polynomial.instNormalizationMonoid
  intro i j hij
  have hnorm : polynomialNormalizedFactors p = normalizedFactors p := by
    rfl
  have hi : i.1 ∈ normalizedFactors p := by
    rw [← hnorm]
    exact Multiset.mem_toFinset.mp i.2
  have hj : j.1 ∈ normalizedFactors p := by
    rw [← hnorm]
    exact Multiset.mem_toFinset.mp j.2
  rcases (prime_of_normalized_factor i.1 hi).irreducible.isCoprime_or_dvd j.1 with h | h
  · exact h
  · exfalso
    apply hij
    apply Subtype.ext
    exact normalizedFactors_eq_of_dvd p i.1 hi j.1 hj h

end Completion
end ValuationTheory

end
end


-- ValuedFieldTheory.Ramification.HilbertRamification.GaloisStabilizer
section
noncomputable section

open scoped IntermediateField

universe u v

namespace RamificationTheory.HilbertRamification
namespace Higher

variable {K : Type u} {M : Type v}
variable [Field K] [Field M] [Algebra K M]

theorem adjoin_le_adjoin_of_forall_fixed_imp_fixed
    [FiniteDimensional K M] [IsGalois K M]
    (a b : M)
    (hfixed :
      ∀ σ : Gal(M / K), σ b = b → σ a = a) :
    K⟮a⟯ ≤ K⟮b⟯ := by
  rw [← IsGalois.fixedField_fixingSubgroup K⟮b⟯,
    IntermediateField.adjoin_le_iff]
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  refine
    (IntermediateField.mem_fixedField_iff K⟮b⟯.fixingSubgroup a).2 ?_
  intro σ hσ
  exact hfixed σ
    (hσ ⟨b, IntermediateField.mem_adjoin_simple_self K b⟩)

end Higher
end RamificationTheory.HilbertRamification

end
end

