import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book018AbstractClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book019Valuation
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book020Valuation
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Support

-- ValuedFieldTheory.Valuation.DiscreteValuationField.ChevalleyExtension
section
namespace ValuationTheory

noncomputable section

universe u v w x y z

namespace DiscreteValuationField
namespace Valuation

open ValuationTheory.DiscreteValuationField.ResidueField

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
variable {ΓK : Type w} [LinearOrderedCommGroupWithZero ΓK]

def HasSomeExtensionTo (vK : Valuation K ΓK) : Prop :=
  ∃ ΓL : Type v,
    ∃ _ : LinearOrderedCommGroupWithZero ΓL,
      ∃ vL : Valuation L ΓL, vK.HasExtension vL

theorem mem_base_valuationSubring_of_lift_mem
    (vK : Valuation K ΓK)
    (B : ValuationSubring L)
    (hB : ∀ x : vK.valuationSubring, algebraMap vK.valuationSubring L x ∈ B.toSubring)
    (hlocal : IsLocalHom
      ((algebraMap vK.valuationSubring L).codRestrict B.toSubring hB))
    {x : K} (hxB : algebraMap K L x ∈ B.toSubring) :
    x ∈ vK.valuationSubring := by
  let A := vK.valuationSubring
  rcases A.mem_or_inv_mem x with hxA | hxinvA
  · exact hxA
  · by_cases hx0 : x = 0
    · simp [hx0]
    let y : A := ⟨x⁻¹, hxinvA⟩
    let f : A →+* B.toSubring :=
      (algebraMap A L).codRestrict B.toSubring hB
    let : IsLocalHom f := by
      dsimp [f, A]
      exact hlocal
    have hfy_unit : IsUnit (f y) := by
      apply IsUnit.of_mul_eq_one (⟨algebraMap K L x, hxB⟩ : B.toSubring)
      ext
      change (algebraMap K L) (x⁻¹) * (algebraMap K L) x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    have hy_unit : IsUnit y := IsUnit.of_map f y hfy_unit
    have hy_val : A.valuation (x⁻¹) = 1 := by
      simpa [y] using (A.valuation_eq_one_iff y).1 hy_unit
    have hx_val : A.valuation x = 1 := by
      rw [← inv_inv x, map_inv₀, hy_val, inv_one]
    exact A.mem_of_valuation_le_one x hx_val.le

theorem exists_extension_valuationSubring
    (vK : Valuation K ΓK) :
    ∃ B : ValuationSubring L,
      ∃ hB : ∀ x : vK.valuationSubring,
        algebraMap vK.valuationSubring L x ∈ B.toSubring,
        IsLocalHom
          ((algebraMap vK.valuationSubring L).codRestrict B.toSubring hB) ∧
        ∀ x : K, algebraMap K L x ∈ B.toSubring ↔
          x ∈ vK.valuationSubring := by
  obtain ⟨B, hB, hlocal⟩ :=
    IsLocalRing.exists_factor_valuationRing
      (f := algebraMap vK.valuationSubring L)
  refine ⟨B, hB, hlocal, ?_⟩
  intro x
  constructor
  · intro hxB
    exact mem_base_valuationSubring_of_lift_mem vK B hB hlocal hxB
  · intro hxA
    have hxB :
        algebraMap vK.valuationSubring L
            (⟨x, hxA⟩ : vK.valuationSubring) ∈ B.toSubring :=
      hB ⟨x, hxA⟩
    rw [IsScalarTower.algebraMap_apply vK.valuationSubring K L] at hxB
    simpa using hxB

theorem hasExtension_valuation_of_valuationSubring_pullback
    (vK : Valuation K ΓK) (B : ValuationSubring L)
    (hpullback : ∀ x : K, algebraMap K L x ∈ B.toSubring ↔
      x ∈ vK.valuationSubring) :
    vK.HasExtension B.valuation := by
  apply Valuation.HasExtension.ofComapInteger
  apply le_antisymm
  · intro x hx
    have hxB : algebraMap K L x ∈ B.toSubring := by
      exact B.mem_of_valuation_le_one _ hx
    have hxA : x ∈ vK.valuationSubring := (hpullback x).1 hxB
    exact (vK.mem_integer_iff x).2
      ((vK.mem_valuationSubring_iff x).2 hxA)
  · intro x hx
    have hxA : x ∈ vK.valuationSubring := by
      exact (vK.mem_valuationSubring_iff x).1
        ((vK.mem_integer_iff x).1 hx)
    have hxB : algebraMap K L x ∈ B.toSubring := (hpullback x).2 hxA
    exact (B.valuation_le_one_iff (algebraMap K L x)).2 hxB

theorem valuationSubring_pullback_of_hasExtension_valuation
    (vK : Valuation K ΓK) (B : ValuationSubring L)
    [vK.HasExtension B.valuation] (x : K) :
    algebraMap K L x ∈ B.toSubring ↔ x ∈ vK.valuationSubring := by
  constructor
  · intro hxB
    have hx_le : B.valuation (algebraMap K L x) ≤ 1 :=
      (B.valuation_le_one_iff (algebraMap K L x)).2 hxB
    have hxK_le : vK x ≤ 1 :=
      (Valuation.HasExtension.val_map_le_one_iff vK B.valuation x).1 hx_le
    exact (vK.mem_valuationSubring_iff x).1 hxK_le
  · intro hxK
    have hxK_le : vK x ≤ 1 :=
      (vK.mem_valuationSubring_iff x).2 hxK
    have hx_le : B.valuation (algebraMap K L x) ≤ 1 :=
      (Valuation.HasExtension.val_map_le_one_iff vK B.valuation x).2 hxK_le
    exact (B.valuation_le_one_iff (algebraMap K L x)).1 hx_le

theorem hasExtension_valuation_iff_valuationSubring_pullback
    (vK : Valuation K ΓK) (B : ValuationSubring L) :
    vK.HasExtension B.valuation ↔
      ∀ x : K, algebraMap K L x ∈ B.toSubring ↔
        x ∈ vK.valuationSubring := by
  constructor
  · intro hExt
    let : vK.HasExtension B.valuation := hExt
    exact valuationSubring_pullback_of_hasExtension_valuation vK B
  · intro hpullback
    exact hasExtension_valuation_of_valuationSubring_pullback vK B hpullback

theorem integralClosure_mem_valuationSubring_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL] (z : integralClosure vK.valuationSubring L) :
    (z : L) ∈ vL.valuationSubring := by
  have hz_base : IsIntegral vK.valuationSubring (z : L) :=
    z.2
  have hz_target : IsIntegral vL.valuationSubring (z : L) :=
    IsIntegral.tower_top (A := vL.valuationSubring) hz_base
  exact Valuation.Integers.mem_of_integral
    (Valuation.valuationSubring.integers (v := vL)) hz_target

theorem algebraMap_mem_integralClosure_valuationSubring_iff
    (vK : Valuation K ΓK) (a : K) :
    algebraMap K L a ∈ (integralClosure vK.valuationSubring L).toSubring ↔
      a ∈ vK.valuationSubring := by
  let A := vK.valuationSubring
  constructor
  · intro ha
    have ha_integral_L : IsIntegral A (algebraMap K L a) := ha
    have ha_integral_K : IsIntegral A a := by
      let f : K →ₐ[A] L := IsScalarTower.toAlgHom A K L
      exact (isIntegral_algHom_iff f (RingHom.injective _)).mp ha_integral_L
    have hclosed : IsIntegrallyClosedIn A K :=
      (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := A) (K := K)).mp
        inferInstance
    let : IsIntegrallyClosedIn A K := hclosed
    rcases IsIntegrallyClosedIn.algebraMap_eq_of_integral
        (R := A) (A := K) ha_integral_K with
      ⟨b, hb⟩
    rw [← hb]
    exact b.2
  · intro ha
    change algebraMap A L (⟨a, ha⟩ : A) ∈
      (integralClosure A L).toSubring
    exact algebraMap_mem (integralClosure A L) (⟨a, ha⟩ : A)

def integralClosureValuationSubringOfMemOrInv
    (vK : Valuation K ΓK)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring) :
    ValuationSubring L :=
  ValuationSubring.ofSubring
    (integralClosure vK.valuationSubring L).toSubring hval

@[simp] theorem mem_integralClosureValuationSubringOfMemOrInv
    (vK : Valuation K ΓK)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring)
    (z : L) :
    z ∈ integralClosureValuationSubringOfMemOrInv (L := L) vK hval ↔
      z ∈ (integralClosure vK.valuationSubring L).toSubring :=
  ValuationSubring.mem_ofSubring _ _ z

theorem integralClosureValuationSubringOfMemOrInv_pullback
    (vK : Valuation K ΓK)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring)
    (a : K) :
    algebraMap K L a ∈
        integralClosureValuationSubringOfMemOrInv (L := L) vK hval ↔
      a ∈ vK.valuationSubring := by
  rw [mem_integralClosureValuationSubringOfMemOrInv]
  exact algebraMap_mem_integralClosure_valuationSubring_iff (L := L) vK a

theorem integralClosureValuationSubringOfMemOrInv_hasExtension
    (vK : Valuation K ΓK)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring) :
    vK.HasExtension
      (integralClosureValuationSubringOfMemOrInv (L := L) vK hval).valuation := by
  exact hasExtension_valuation_of_valuationSubring_pullback vK
    (integralClosureValuationSubringOfMemOrInv (L := L) vK hval)
    (integralClosureValuationSubringOfMemOrInv_pullback (L := L) vK hval)

theorem integralClosureValuationSubringOfMemOrInv_isIntegralClosure
    (vK : Valuation K ΓK)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring) :
    let B := integralClosureValuationSubringOfMemOrInv (L := L) vK hval
    letI : vK.HasExtension B.valuation :=
      integralClosureValuationSubringOfMemOrInv_hasExtension (L := L) vK hval
    IsIntegralClosure B vK.valuationSubring L := by
  let B := integralClosureValuationSubringOfMemOrInv (L := L) vK hval
  let : vK.HasExtension B.valuation :=
    integralClosureValuationSubringOfMemOrInv_hasExtension (L := L) vK hval
  change IsIntegralClosure B vK.valuationSubring L
  refine
    { algebraMap_injective := Subtype.coe_injective
      isIntegral_iff := ?_ }
  intro z
  constructor
  · intro hz
    refine ⟨⟨z, ?_⟩, ?_⟩
    · exact
        (mem_integralClosureValuationSubringOfMemOrInv
          (L := L) vK hval z).2 hz
    · rfl
  · rintro ⟨y, rfl⟩
    exact
      (mem_integralClosureValuationSubringOfMemOrInv
        (L := L) vK hval (y : L)).1 y.2

theorem integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring)
    [vK.HasExtension vL] :
    integralClosureValuationSubringOfMemOrInv (L := L) vK hval ≤
      vL.valuationSubring := by
  intro z hz
  have hz_integral :
      z ∈ (integralClosure vK.valuationSubring L).toSubring := by
    exact
      (mem_integralClosureValuationSubringOfMemOrInv
        (L := L) vK hval z).1 hz
  exact integralClosure_mem_valuationSubring_of_hasExtension
    (L := L) vK vL ⟨z, hz_integral⟩

theorem exists_integralClosure_valuationSubring_of_forall_mem_or_inv
    (vK : Valuation K ΓK)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring) :
    ∃ B : ValuationSubring L,
      B.toSubring = (integralClosure vK.valuationSubring L).toSubring ∧
        vK.HasExtension B.valuation := by
  refine ⟨integralClosureValuationSubringOfMemOrInv (L := L) vK hval,
    rfl, ?_⟩
  exact integralClosureValuationSubringOfMemOrInv_hasExtension (L := L) vK hval

theorem exists_integralClosure_valuationSubring_isIntegralClosure_of_forall_mem_or_inv
    (vK : Valuation K ΓK)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring) :
    ∃ B : ValuationSubring L,
      ∃ hExt : vK.HasExtension B.valuation,
        letI : vK.HasExtension B.valuation := hExt
        B.toSubring = (integralClosure vK.valuationSubring L).toSubring ∧
          IsIntegralClosure B vK.valuationSubring L := by
  let B := integralClosureValuationSubringOfMemOrInv (L := L) vK hval
  let hExt : vK.HasExtension B.valuation :=
    integralClosureValuationSubringOfMemOrInv_hasExtension (L := L) vK hval
  refine ⟨B, hExt, ?_⟩
  let : vK.HasExtension B.valuation := hExt
  exact ⟨rfl, integralClosureValuationSubringOfMemOrInv_isIntegralClosure
    (L := L) vK hval⟩

theorem valuationSubring_eq_of_le_of_idealOfLE_eq_maximalIdeal
    (R S : ValuationSubring L) (hRS : R ≤ S)
    (hcenter :
      ValuationSubring.idealOfLE R S hRS = IsLocalRing.maximalIdeal R) :
    S = R := by
  have hcenter_self :
      ValuationSubring.idealOfLE R R le_rfl = IsLocalRing.maximalIdeal R := by
    change (IsLocalRing.maximalIdeal R).comap (R.inclusion R le_rfl) =
      IsLocalRing.maximalIdeal R
    ext x
    rfl
  have hle :
      ValuationSubring.idealOfLE R R le_rfl ≤
        ValuationSubring.idealOfLE R S hRS := by
    intro x hx
    rw [hcenter_self] at hx
    rw [hcenter]
    exact hx
  have hOfPrime :
      ValuationSubring.ofPrime R (ValuationSubring.idealOfLE R S hRS) ≤
        ValuationSubring.ofPrime R (ValuationSubring.idealOfLE R R le_rfl) :=
    ValuationSubring.ofPrime_le_of_le (A := R)
      (ValuationSubring.idealOfLE R R le_rfl)
      (ValuationSubring.idealOfLE R S hRS) hle
  have hSR : S ≤ R := by
    intro x hx
    have hx' :
        x ∈ ValuationSubring.ofPrime R
          (ValuationSubring.idealOfLE R S hRS) := by
      rwa [ValuationSubring.ofPrime_idealOfLE R S hRS]
    have hx'' := hOfPrime hx'
    rwa [ValuationSubring.ofPrime_idealOfLE R R le_rfl] at hx''
  exact le_antisymm hSR hRS

theorem idealOfLE_eq_maximalIdeal_of_mem_maximalIdeal_iff
    (R S : ValuationSubring L) (hRS : R ≤ S)
    (hmem :
      ∀ x : R,
        R.inclusion S hRS x ∈ IsLocalRing.maximalIdeal S ↔
          x ∈ IsLocalRing.maximalIdeal R) :
    ValuationSubring.idealOfLE R S hRS = IsLocalRing.maximalIdeal R := by
  ext x
  change R.inclusion S hRS x ∈ IsLocalRing.maximalIdeal S ↔
    x ∈ IsLocalRing.maximalIdeal R
  exact hmem x

theorem valuationSubring_eq_of_le_of_mem_maximalIdeal_iff
    (R S : ValuationSubring L) (hRS : R ≤ S)
    (hmem :
      ∀ x : R,
        R.inclusion S hRS x ∈ IsLocalRing.maximalIdeal S ↔
          x ∈ IsLocalRing.maximalIdeal R) :
    S = R :=
  valuationSubring_eq_of_le_of_idealOfLE_eq_maximalIdeal R S hRS
    (idealOfLE_eq_maximalIdeal_of_mem_maximalIdeal_iff R S hRS hmem)

theorem valuationSubring_eq_of_le_of_inclusion_isLocalHom
    (R S : ValuationSubring L) (hRS : R ≤ S)
    [IsLocalHom (R.inclusion S hRS)] :
    S = R := by
  refine valuationSubring_eq_of_le_of_idealOfLE_eq_maximalIdeal R S hRS ?_
  change (IsLocalRing.maximalIdeal S).comap (R.inclusion S hRS) =
    IsLocalRing.maximalIdeal R
  exact comap_maximalIdeal_eq
    (R.inclusion S hRS)

theorem mem_integralClosure_baseRange_iff_forall_valuationSubring
    (vK : Valuation K ΓK) (z : L) :
    z ∈ (integralClosure
        (Subring.closure (Set.range (algebraMap vK.valuationSubring L))) L).toSubring ↔
      ∀ V : ValuationSubring L,
        (∀ x : vK.valuationSubring,
          algebraMap vK.valuationSubring L x ∈ V.toSubring) →
        z ∈ V.toSubring := by
  rw [← iInf_valuationSubring_superset
    (s := Set.range (algebraMap vK.valuationSubring L))]
  rw [Subring.mem_iInf]
  constructor
  · intro hz V hV
    exact hz ⟨V, by
      rintro _ ⟨x, rfl⟩
      exact hV x⟩
  · intro hz V
    exact hz V.1 (fun x => V.2 (Set.mem_range_self x))

theorem integralClosure_toSubring_eq_integralClosure_botSubalgebra_toSubring
    (vK : Valuation K ΓK) :
    (integralClosure vK.valuationSubring L).toSubring =
      (integralClosure (⊥ : Subalgebra vK.valuationSubring L) L).toSubring := by
  let A := vK.valuationSubring
  let B : Subalgebra A L := ⊥
  have hsurj : Function.Surjective (algebraMap A B) := by
    intro y
    rcases Algebra.mem_bot.mp y.2 with ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  let : Algebra.IsIntegral A B :=
    Algebra.isIntegral_of_surjective hsurj
  ext z
  change IsIntegral A z ↔ IsIntegral B z
  constructor
  · intro hz
    exact IsIntegral.tower_top (A := B) hz
  · intro hz
    exact isIntegral_trans z hz

theorem integralClosure_toSubring_eq_integralClosure_baseRange
    (vK : Valuation K ΓK) :
    (integralClosure vK.valuationSubring L).toSubring =
      (integralClosure
        (Subring.closure (Set.range (algebraMap vK.valuationSubring L))) L).toSubring := by
  have hbotIntegral :
      (integralClosure (⊥ : Subalgebra vK.valuationSubring L) L).toSubring =
        (integralClosure
          ((⊥ : Subalgebra vK.valuationSubring L).toSubring) L).toSubring := by
    ext z
    change IsIntegral (⊥ : Subalgebra vK.valuationSubring L) z ↔
      IsIntegral ((⊥ : Subalgebra vK.valuationSubring L).toSubring) z
    rfl
  have hbot :
      ((⊥ : Subalgebra vK.valuationSubring L).toSubring) =
        Subring.closure (Set.range (algebraMap vK.valuationSubring L)) := by
    calc
      ((⊥ : Subalgebra vK.valuationSubring L).toSubring) =
          (Algebra.adjoin vK.valuationSubring (∅ : Set L)).toSubring := by
        rw [Algebra.adjoin_empty]
      _ = Subring.closure
          (Set.range (algebraMap vK.valuationSubring L) ∪ (∅ : Set L)) := by
        rw [Algebra.adjoin_eq_ring_closure]
      _ = Subring.closure (Set.range (algebraMap vK.valuationSubring L)) := by
        rw [Set.union_empty]
  rw [← hbot]
  rw [← hbotIntegral]
  exact integralClosure_toSubring_eq_integralClosure_botSubalgebra_toSubring (L := L) vK

theorem mem_integralClosure_iff_forall_valuationSubring
    (vK : Valuation K ΓK) (z : L) :
    z ∈ (integralClosure vK.valuationSubring L).toSubring ↔
      ∀ V : ValuationSubring L,
        (∀ x : vK.valuationSubring,
          algebraMap vK.valuationSubring L x ∈ V.toSubring) →
        z ∈ V.toSubring := by
  rw [integralClosure_toSubring_eq_integralClosure_baseRange (L := L) vK]
  exact mem_integralClosure_baseRange_iff_forall_valuationSubring
    (L := L) vK z

def integralClosureToValuationSubringOfHasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL] :
    integralClosure vK.valuationSubring L →+* vL.valuationSubring where
  toFun z :=
    ⟨(z : L),
      integralClosure_mem_valuationSubring_of_hasExtension
        (L := L) vK vL z⟩
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' z₁ z₂ := by ext; simp
  map_mul' z₁ z₂ := by ext; simp

@[simp] theorem integralClosureToValuationSubringOfHasExtension_apply
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    (z : integralClosure vK.valuationSubring L) :
    ((integralClosureToValuationSubringOfHasExtension
      (L := L) vK vL z : vL.valuationSubring) : L) = z :=
  rfl

theorem integralClosureToValuationSubringOfHasExtension_injective
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL] :
    Function.Injective
      (integralClosureToValuationSubringOfHasExtension
        (L := L) vK vL) := by
  intro z₁ z₂ hz
  apply Subtype.ext
  exact congrArg (fun z : vL.valuationSubring => (z : L)) hz

theorem valuationSubring_mem_integralClosure_of_moduleFinite
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    [Module.Finite vK.valuationSubring vL.valuationSubring]
    (z : vL.valuationSubring) :
    (z : L) ∈ integralClosure vK.valuationSubring L := by
  have hz_ring : IsIntegral vK.valuationSubring z :=
    IsIntegral.of_finite vK.valuationSubring z
  have hz_field : IsIntegral vK.valuationSubring
      (algebraMap vL.valuationSubring L z) :=
    hz_ring.map
      (IsScalarTower.toAlgHom vK.valuationSubring vL.valuationSubring L)
  rw [mem_integralClosure_iff]
  simpa using hz_field

theorem valuationSubring_mem_integralClosure_of_isIntegral
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    [Algebra.IsIntegral vK.valuationSubring vL.valuationSubring]
    (z : vL.valuationSubring) :
    (z : L) ∈ integralClosure vK.valuationSubring L := by
  have hz_ring : IsIntegral vK.valuationSubring z :=
    Algebra.IsIntegral.isIntegral (R := vK.valuationSubring) z
  have hz_field : IsIntegral vK.valuationSubring
      (algebraMap vL.valuationSubring L z) :=
    hz_ring.map
      (IsScalarTower.toAlgHom vK.valuationSubring vL.valuationSubring L)
  rw [mem_integralClosure_iff]
  simpa using hz_field

def valuationSubringToIntegralClosureOfModuleFinite
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    [Module.Finite vK.valuationSubring vL.valuationSubring] :
    vL.valuationSubring →+* integralClosure vK.valuationSubring L where
  toFun z :=
    ⟨(z : L),
      valuationSubring_mem_integralClosure_of_moduleFinite
        (L := L) vK vL z⟩
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' z₁ z₂ := by ext; simp
  map_mul' z₁ z₂ := by ext; simp

@[simp] theorem valuationSubringToIntegralClosureOfModuleFinite_apply
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    [Module.Finite vK.valuationSubring vL.valuationSubring]
    (z : vL.valuationSubring) :
    ((valuationSubringToIntegralClosureOfModuleFinite
      (L := L) vK vL z : integralClosure vK.valuationSubring L) : L) = z :=
  rfl

theorem integralClosureToValuationSubringOfHasExtension_surjective_of_moduleFinite
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    [Module.Finite vK.valuationSubring vL.valuationSubring] :
    Function.Surjective
      (integralClosureToValuationSubringOfHasExtension
        (L := L) vK vL) := by
  intro z
  refine ⟨valuationSubringToIntegralClosureOfModuleFinite
    (L := L) vK vL z, ?_⟩
  ext
  rfl

theorem integralClosureToValuationSubringOfHasExtension_bijective_of_moduleFinite
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    [Module.Finite vK.valuationSubring vL.valuationSubring] :
    Function.Bijective
      (integralClosureToValuationSubringOfHasExtension
        (L := L) vK vL) :=
  ⟨integralClosureToValuationSubringOfHasExtension_injective
      (L := L) vK vL,
    integralClosureToValuationSubringOfHasExtension_surjective_of_moduleFinite
      (L := L) vK vL⟩

noncomputable def integralClosureRingEquivValuationSubringOfModuleFinite
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    [Module.Finite vK.valuationSubring vL.valuationSubring] :
    integralClosure vK.valuationSubring L ≃+* vL.valuationSubring :=
  RingEquiv.ofBijective
    (integralClosureToValuationSubringOfHasExtension
      (L := L) vK vL)
    (integralClosureToValuationSubringOfHasExtension_bijective_of_moduleFinite
      (L := L) vK vL)

theorem valuationSubring_isIntegralClosure_of_moduleFinite
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    [Module.Finite vK.valuationSubring vL.valuationSubring] :
    IsIntegralClosure vL.valuationSubring vK.valuationSubring L := by
  refine
    { algebraMap_injective := Subtype.coe_injective
      isIntegral_iff := ?_ }
  intro z
  constructor
  · intro hz
    refine ⟨integralClosureToValuationSubringOfHasExtension
      (L := L) vK vL ⟨z, hz⟩, ?_⟩
    rfl
  · rintro ⟨y, rfl⟩
    exact valuationSubring_mem_integralClosure_of_moduleFinite
      (L := L) vK vL y

theorem valuationSubring_isIntegralClosure_of_isIntegral
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    [Algebra.IsIntegral vK.valuationSubring vL.valuationSubring] :
    IsIntegralClosure vL.valuationSubring vK.valuationSubring L := by
  refine
    { algebraMap_injective := Subtype.coe_injective
      isIntegral_iff := ?_ }
  intro z
  constructor
  · intro hz
    refine ⟨integralClosureToValuationSubringOfHasExtension
      (L := L) vK vL ⟨z, hz⟩, ?_⟩
    rfl
  · rintro ⟨y, rfl⟩
    exact valuationSubring_mem_integralClosure_of_isIntegral
      (L := L) vK vL y

theorem valuationSubring_eq_of_hasExtension_of_isIntegral
    {Γ₁ : Type x} {Γ₂ : Type y}
    [LinearOrderedCommGroupWithZero Γ₁]
    [LinearOrderedCommGroupWithZero Γ₂]
    (vK : Valuation K ΓK)
    (v₁ : Valuation L Γ₁) (v₂ : Valuation L Γ₂)
    [vK.HasExtension v₁] [vK.HasExtension v₂]
    [Algebra.IsIntegral vK.valuationSubring v₁.valuationSubring]
    [Algebra.IsIntegral vK.valuationSubring v₂.valuationSubring] :
    v₁.valuationSubring = v₂.valuationSubring := by
  ext z
  constructor
  · intro hz
    have hz_int : z ∈ integralClosure vK.valuationSubring L :=
      valuationSubring_mem_integralClosure_of_isIntegral
        (L := L) vK v₁ ⟨z, hz⟩
    exact integralClosure_mem_valuationSubring_of_hasExtension
      (L := L) vK v₂ ⟨z, hz_int⟩
  · intro hz
    have hz_int : z ∈ integralClosure vK.valuationSubring L :=
      valuationSubring_mem_integralClosure_of_isIntegral
        (L := L) vK v₂ ⟨z, hz⟩
    exact integralClosure_mem_valuationSubring_of_hasExtension
      (L := L) vK v₁ ⟨z, hz_int⟩

theorem valuation_isEquiv_of_hasExtension_of_isIntegral
    {Γ₁ : Type x} {Γ₂ : Type y}
    [LinearOrderedCommGroupWithZero Γ₁]
    [LinearOrderedCommGroupWithZero Γ₂]
    (vK : Valuation K ΓK)
    (v₁ : Valuation L Γ₁) (v₂ : Valuation L Γ₂)
    [vK.HasExtension v₁] [vK.HasExtension v₂]
    [Algebra.IsIntegral vK.valuationSubring v₁.valuationSubring]
    [Algebra.IsIntegral vK.valuationSubring v₂.valuationSubring] :
    v₁.IsEquiv v₂ :=
  (Valuation.isEquiv_iff_valuationSubring v₁ v₂).2
    (valuationSubring_eq_of_hasExtension_of_isIntegral
      (L := L) vK v₁ v₂)

theorem mem_valuationSubring_iff_of_hasExtension_of_isIntegral
    {Γ₁ : Type x} {Γ₂ : Type y}
    [LinearOrderedCommGroupWithZero Γ₁]
    [LinearOrderedCommGroupWithZero Γ₂]
    (vK : Valuation K ΓK)
    (v₁ : Valuation L Γ₁) (v₂ : Valuation L Γ₂)
    [vK.HasExtension v₁] [vK.HasExtension v₂]
    [Algebra.IsIntegral vK.valuationSubring v₁.valuationSubring]
    [Algebra.IsIntegral vK.valuationSubring v₂.valuationSubring]
    (z : L) :
    z ∈ v₁.valuationSubring ↔ z ∈ v₂.valuationSubring := by
  rw [valuationSubring_eq_of_hasExtension_of_isIntegral
    (L := L) vK v₁ v₂]

theorem valuationSubring_eq_integralClosureValuationSubringOfMemOrInv_of_isIntegral
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring)
    [vK.HasExtension vL]
    [Algebra.IsIntegral vK.valuationSubring vL.valuationSubring] :
    vL.valuationSubring =
      integralClosureValuationSubringOfMemOrInv (L := L) vK hval := by
  ext z
  constructor
  · intro hz
    exact
      (mem_integralClosureValuationSubringOfMemOrInv
        (L := L) vK hval z).2
        (valuationSubring_mem_integralClosure_of_isIntegral
          (L := L) vK vL ⟨z, hz⟩)
  · intro hz
    exact
      (integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
        (L := L) vK vL hval) hz

theorem moduleFinite_valuationSubring_of_isIntegralClosure
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [IsNoetherianRing vK.valuationSubring]
    [IsIntegralClosure vL.valuationSubring vK.valuationSubring L] :
    Module.Finite vK.valuationSubring vL.valuationSubring := by
  let : IsFractionRing vK.valuationSubring K :=
    (Valuation.valuationSubring.integers (v := vK)).isFractionRing
  let : IsIntegrallyClosed vK.valuationSubring := by
    infer_instance
  exact IsIntegralClosure.finite vK.valuationSubring K L vL.valuationSubring

theorem moduleFinite_integralClosureValuationSubringOfMemOrInv
    (vK : Valuation K ΓK)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring)
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [IsNoetherianRing vK.valuationSubring] :
    let B := integralClosureValuationSubringOfMemOrInv (L := L) vK hval
    letI : vK.HasExtension B.valuation :=
      integralClosureValuationSubringOfMemOrInv_hasExtension (L := L) vK hval
    Module.Finite vK.valuationSubring B.valuation.valuationSubring := by
  let B := integralClosureValuationSubringOfMemOrInv (L := L) vK hval
  let : vK.HasExtension B.valuation :=
    integralClosureValuationSubringOfMemOrInv_hasExtension (L := L) vK hval
  let : IsIntegralClosure B.valuation.valuationSubring vK.valuationSubring L := by
    rw [ValuationSubring.valuationSubring_valuation B]
    exact integralClosureValuationSubringOfMemOrInv_isIntegralClosure
      (L := L) vK hval
  exact moduleFinite_valuationSubring_of_isIntegralClosure
    (L := L) vK B.valuation

theorem valuationSubring_isIntegralClosure_iff_moduleFinite
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [IsNoetherianRing vK.valuationSubring] :
    IsIntegralClosure vL.valuationSubring vK.valuationSubring L ↔
      Module.Finite vK.valuationSubring vL.valuationSubring := by
  constructor
  · intro hIntegralClosure
    let : IsIntegralClosure vL.valuationSubring vK.valuationSubring L :=
      hIntegralClosure
    exact moduleFinite_valuationSubring_of_isIntegralClosure
      (L := L) vK vL
  · intro hFinite
    let : Module.Finite vK.valuationSubring vL.valuationSubring :=
      hFinite
    exact valuationSubring_isIntegralClosure_of_moduleFinite
      (L := L) vK vL

theorem valuationSubring_isIntegralClosure_iff_isIntegral
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL] :
    IsIntegralClosure vL.valuationSubring vK.valuationSubring L ↔
      Algebra.IsIntegral vK.valuationSubring vL.valuationSubring := by
  constructor
  · intro hIntegralClosure
    let : IsIntegralClosure vL.valuationSubring vK.valuationSubring L :=
      hIntegralClosure
    exact IsIntegralClosure.isIntegral_algebra vK.valuationSubring L
  · intro hIntegral
    let : Algebra.IsIntegral vK.valuationSubring vL.valuationSubring :=
      hIntegral
    exact valuationSubring_isIntegralClosure_of_isIntegral
      (L := L) vK vL

theorem valuationSubring_eq_of_hasExtension_of_moduleFinite
    {Γ₁ : Type x} {Γ₂ : Type y}
    [LinearOrderedCommGroupWithZero Γ₁]
    [LinearOrderedCommGroupWithZero Γ₂]
    (vK : Valuation K ΓK)
    (v₁ : Valuation L Γ₁) (v₂ : Valuation L Γ₂)
    [vK.HasExtension v₁] [vK.HasExtension v₂]
    [Module.Finite vK.valuationSubring v₁.valuationSubring]
    [Module.Finite vK.valuationSubring v₂.valuationSubring] :
    v₁.valuationSubring = v₂.valuationSubring := by
  ext z
  constructor
  · intro hz
    have hz_int : z ∈ integralClosure vK.valuationSubring L :=
      valuationSubring_mem_integralClosure_of_moduleFinite
        (L := L) vK v₁ ⟨z, hz⟩
    exact integralClosure_mem_valuationSubring_of_hasExtension
      (L := L) vK v₂ ⟨z, hz_int⟩
  · intro hz
    have hz_int : z ∈ integralClosure vK.valuationSubring L :=
      valuationSubring_mem_integralClosure_of_moduleFinite
        (L := L) vK v₂ ⟨z, hz⟩
    exact integralClosure_mem_valuationSubring_of_hasExtension
      (L := L) vK v₁ ⟨z, hz_int⟩

theorem valuation_isEquiv_of_hasExtension_of_moduleFinite
    {Γ₁ : Type x} {Γ₂ : Type y}
    [LinearOrderedCommGroupWithZero Γ₁]
    [LinearOrderedCommGroupWithZero Γ₂]
    (vK : Valuation K ΓK)
    (v₁ : Valuation L Γ₁) (v₂ : Valuation L Γ₂)
    [vK.HasExtension v₁] [vK.HasExtension v₂]
    [Module.Finite vK.valuationSubring v₁.valuationSubring]
    [Module.Finite vK.valuationSubring v₂.valuationSubring] :
    v₁.IsEquiv v₂ :=
  (Valuation.isEquiv_iff_valuationSubring v₁ v₂).2
    (valuationSubring_eq_of_hasExtension_of_moduleFinite
      (L := L) vK v₁ v₂)

theorem mem_valuationSubring_iff_of_hasExtension_of_moduleFinite
    {Γ₁ : Type x} {Γ₂ : Type y}
    [LinearOrderedCommGroupWithZero Γ₁]
    [LinearOrderedCommGroupWithZero Γ₂]
    (vK : Valuation K ΓK)
    (v₁ : Valuation L Γ₁) (v₂ : Valuation L Γ₂)
    [vK.HasExtension v₁] [vK.HasExtension v₂]
    [Module.Finite vK.valuationSubring v₁.valuationSubring]
    [Module.Finite vK.valuationSubring v₂.valuationSubring]
    (z : L) :
    z ∈ v₁.valuationSubring ↔ z ∈ v₂.valuationSubring := by
  rw [valuationSubring_eq_of_hasExtension_of_moduleFinite
    (L := L) vK v₁ v₂]

theorem exists_extension_valuationSubring_with_hasExtension
    (vK : Valuation K ΓK) :
    ∃ B : ValuationSubring L,
      ∃ hB : ∀ x : vK.valuationSubring,
        algebraMap vK.valuationSubring L x ∈ B.toSubring,
        IsLocalHom
          ((algebraMap vK.valuationSubring L).codRestrict B.toSubring hB) ∧
        (∀ x : K, algebraMap K L x ∈ B.toSubring ↔
          x ∈ vK.valuationSubring) ∧
        vK.HasExtension B.valuation := by
  obtain ⟨B, hB, hlocal, hpullback⟩ :=
    exists_extension_valuationSubring (L := L) vK
  refine ⟨B, hB, hlocal, hpullback, ?_⟩
  exact hasExtension_valuation_of_valuationSubring_pullback vK B hpullback

theorem chevalley_exists_extension_valuation_with_pullback
    (vK : Valuation K ΓK) :
    ∃ ΓL : Type v,
      ∃ _ : LinearOrderedCommGroupWithZero ΓL,
        ∃ vL : Valuation L ΓL,
          ∃ _ : vK.HasExtension vL,
            ∀ x : K, algebraMap K L x ∈ vL.valuationSubring ↔
              x ∈ vK.valuationSubring := by
  obtain ⟨B, _hB, _hlocal, hpullback, hExt⟩ :=
    exists_extension_valuationSubring_with_hasExtension (L := L) vK
  refine ⟨B.ValueGroup, inferInstance, B.valuation, hExt, ?_⟩
  intro x
  simpa [ValuationSubring.valuationSubring_valuation] using hpullback x

theorem exists_extension_valuationSubring_with_integralClosure
    (vK : Valuation K ΓK) :
    ∃ B : ValuationSubring L,
      ∃ hB : ∀ x : vK.valuationSubring,
        algebraMap vK.valuationSubring L x ∈ B.toSubring,
        IsLocalHom
          ((algebraMap vK.valuationSubring L).codRestrict B.toSubring hB) ∧
        (∀ x : K, algebraMap K L x ∈ B.toSubring ↔
          x ∈ vK.valuationSubring) ∧
        vK.HasExtension B.valuation ∧
        (∀ z : integralClosure vK.valuationSubring L,
          (z : L) ∈ B.toSubring) := by
  obtain ⟨B, hB, hlocal, hpullback, hExt⟩ :=
    exists_extension_valuationSubring_with_hasExtension (L := L) vK
  let : vK.HasExtension B.valuation := hExt
  refine ⟨B, hB, hlocal, hpullback, hExt, ?_⟩
  intro z
  have hz : (z : L) ∈ B.valuation.valuationSubring :=
    integralClosure_mem_valuationSubring_of_hasExtension
      (L := L) vK B.valuation z
  simpa [ValuationSubring.valuationSubring_valuation] using hz

theorem chevalley_exists_extension_valuation_with_pullback_integralClosure
    (vK : Valuation K ΓK) :
    ∃ ΓL : Type v,
      ∃ _ : LinearOrderedCommGroupWithZero ΓL,
        ∃ vL : Valuation L ΓL,
          ∃ _ : vK.HasExtension vL,
            (∀ x : K, algebraMap K L x ∈ vL.valuationSubring ↔
              x ∈ vK.valuationSubring) ∧
            (∀ z : integralClosure vK.valuationSubring L,
              (z : L) ∈ vL.valuationSubring) := by
  obtain ⟨B, _hB, _hlocal, hpullback, hExt, hIntegral⟩ :=
    exists_extension_valuationSubring_with_integralClosure (L := L) vK
  refine ⟨B.ValueGroup, inferInstance, B.valuation, hExt, ?_⟩
  constructor
  · intro x
    simpa [ValuationSubring.valuationSubring_valuation] using hpullback x
  · intro z
    simpa [ValuationSubring.valuationSubring_valuation] using hIntegral z

theorem chevalley_exists_extension_valuation_with_pullback_integralClosure_local_data
    (vK : Valuation K ΓK) :
    ∃ ΓL : Type v,
      ∃ _ : LinearOrderedCommGroupWithZero ΓL,
        ∃ vL : Valuation L ΓL,
          ∃ _ : vK.HasExtension vL,
            (∀ x : K, algebraMap K L x ∈ vL.valuationSubring ↔
              x ∈ vK.valuationSubring) ∧
            (∀ z : integralClosure vK.valuationSubring L,
              (z : L) ∈ vL.valuationSubring) ∧
            (IsLocalRing.maximalIdeal vL.valuationSubring).LiesOver
              (IsLocalRing.maximalIdeal vK.valuationSubring) ∧
            IsLocalHom
              (algebraMap vK.valuationSubring vL.valuationSubring) ∧
            Function.Injective
              (IsLocalRing.ResidueField.map
                (algebraMap vK.valuationSubring vL.valuationSubring)) := by
  obtain ⟨ΓL, hΓL, vL, hExt, hpullback, hIntegral⟩ :=
    chevalley_exists_extension_valuation_with_pullback_integralClosure
      (L := L) vK
  let : LinearOrderedCommGroupWithZero ΓL := hΓL
  let : vK.HasExtension vL := hExt
  refine ⟨ΓL, inferInstance, vL, inferInstance, hpullback, hIntegral, ?_⟩
  exact ⟨inferInstance, inferInstance,
    map_algebraMap_injective
      (R := vK.valuationSubring) (S := vL.valuationSubring)⟩

theorem chevalley_hasSomeExtensionTo
    (vK : Valuation K ΓK) :
    HasSomeExtensionTo (L := L) vK := by
  obtain ⟨B, _hB, _hlocal, _hpullback, hExt⟩ :=
    exists_extension_valuationSubring_with_hasExtension (L := L) vK
  exact ⟨B.ValueGroup, inferInstance, B.valuation, hExt⟩

theorem hasSomeExtensionTo_of_hasExtension
    {ΓL : Type v} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL] :
    HasSomeExtensionTo (L := L) vK :=
  ⟨ΓL, inferInstance, vL, inferInstance⟩

theorem valuationSubring_liesOver_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL] :
    (IsLocalRing.maximalIdeal vL.valuationSubring).LiesOver
      (IsLocalRing.maximalIdeal vK.valuationSubring) :=
  inferInstance

theorem integerMap_isLocalHom_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL] :
    IsLocalHom (algebraMap vK.valuationSubring vL.valuationSubring) :=
  inferInstance

theorem valuationSubring_isScalarTower_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL] :
    IsScalarTower vK.valuationSubring vL.valuationSubring L := by
  refine ⟨?_⟩
  intro a b z
  simp only [Algebra.smul_def]
  have hmap :
      (algebraMap vL.valuationSubring L)
          ((algebraMap vK.valuationSubring vL.valuationSubring) a) =
        (algebraMap vK.valuationSubring L) a := by
    rfl
  rw [map_mul, hmap, mul_assoc]

theorem residueMap_injective_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL] :
    Function.Injective
      (IsLocalRing.ResidueField.map
        (algebraMap vK.valuationSubring vL.valuationSubring)) := by
  exact map_algebraMap_injective
    (R := vK.valuationSubring) (S := vL.valuationSubring)

theorem residueMap_eq_zero_iff_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    (z : IsLocalRing.ResidueField vK.valuationSubring) :
    IsLocalRing.ResidueField.map
        (algebraMap vK.valuationSubring vL.valuationSubring) z = 0 ↔
      z = 0 :=
  map_algebraMap_eq_zero_iff
    (R := vK.valuationSubring) (S := vL.valuationSubring) z

theorem residueMap_eq_iff_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    (z₁ z₂ : IsLocalRing.ResidueField vK.valuationSubring) :
    IsLocalRing.ResidueField.map
        (algebraMap vK.valuationSubring vL.valuationSubring) z₁ =
        IsLocalRing.ResidueField.map
          (algebraMap vK.valuationSubring vL.valuationSubring) z₂ ↔
      z₁ = z₂ :=
  map_eq_map_iff
    (algebraMap vK.valuationSubring vL.valuationSubring) z₁ z₂

theorem residueMap_residue_eq_residue_iff_sub_mem_maximalIdeal_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    (a : vK.valuationSubring) (b : vL.valuationSubring) :
    IsLocalRing.ResidueField.map
        (algebraMap vK.valuationSubring vL.valuationSubring)
        (IsLocalRing.residue vK.valuationSubring a) =
        IsLocalRing.residue vL.valuationSubring b ↔
      algebraMap vK.valuationSubring vL.valuationSubring a - b ∈
        IsLocalRing.maximalIdeal vL.valuationSubring :=
  map_residue_eq_residue_iff_sub_mem_maximalIdeal
    (algebraMap vK.valuationSubring vL.valuationSubring) a b

theorem residue_eq_residueMap_residue_iff_sub_mem_maximalIdeal_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    (b : vL.valuationSubring) (a : vK.valuationSubring) :
    IsLocalRing.residue vL.valuationSubring b =
        IsLocalRing.ResidueField.map
          (algebraMap vK.valuationSubring vL.valuationSubring)
          (IsLocalRing.residue vK.valuationSubring a) ↔
      b - algebraMap vK.valuationSubring vL.valuationSubring a ∈
        IsLocalRing.maximalIdeal vL.valuationSubring :=
  residue_eq_map_residue_iff_sub_mem_maximalIdeal
    (algebraMap vK.valuationSubring vL.valuationSubring) b a

theorem residue_algebraMap_eq_zero_iff_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    (a : vK.valuationSubring) :
    IsLocalRing.residue vL.valuationSubring
        (algebraMap vK.valuationSubring vL.valuationSubring a) = 0 ↔
      a ∈ IsLocalRing.maximalIdeal vK.valuationSubring := by
  rw [residue_algebraMap_eq_zero_iff
      (R := vK.valuationSubring) (S := vL.valuationSubring) a,
    IsLocalRing.residue_eq_zero_iff]

theorem residue_algebraMap_eq_iff_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    (a b : vK.valuationSubring) :
    IsLocalRing.residue vL.valuationSubring
        (algebraMap vK.valuationSubring vL.valuationSubring a) =
        IsLocalRing.residue vL.valuationSubring
          (algebraMap vK.valuationSubring vL.valuationSubring b) ↔
      IsLocalRing.residue vK.valuationSubring a =
        IsLocalRing.residue vK.valuationSubring b :=
  residue_algebraMap_eq_iff
    (R := vK.valuationSubring) (S := vL.valuationSubring) a b

section Tower

variable {M : Type y} [Field M]
variable [Algebra L M] [Algebra K M] [IsScalarTower K L M]
variable {ΓL : Type x} {ΓM : Type z}
variable [LinearOrderedCommGroupWithZero ΓL]
variable [LinearOrderedCommGroupWithZero ΓM]

theorem hasExtension_trans
    (vK : Valuation K ΓK)
    (vL : Valuation L ΓL)
    (vM : Valuation M ΓM)
    [vK.HasExtension vL] [vL.HasExtension vM] :
    vK.HasExtension vM := by
  apply Valuation.HasExtension.ofComapInteger
  ext a
  simp only [Subring.mem_comap]
  rw [vM.mem_integer_iff, vK.mem_integer_iff]
  rw [IsScalarTower.algebraMap_apply K L M a]
  exact
    (Valuation.HasExtension.val_map_le_one_iff
      (vR := vL) (vA := vM) (algebraMap K L a)).trans
      (Valuation.HasExtension.val_map_le_one_iff
        (vR := vK) (vA := vL) a)

theorem valuationSubring_liesOver_tower_of_hasExtension
    (vK : Valuation K ΓK)
    (vL : Valuation L ΓL)
    (vM : Valuation M ΓM)
    [vK.HasExtension vL] [vL.HasExtension vM] :
    letI : vK.HasExtension vM := hasExtension_trans vK vL vM
    (IsLocalRing.maximalIdeal vM.valuationSubring).LiesOver
      (IsLocalRing.maximalIdeal vK.valuationSubring) := by
  let : vK.HasExtension vM := hasExtension_trans vK vL vM
  exact valuationSubring_liesOver_of_hasExtension vK vM

theorem integerMap_comp_of_hasExtension_tower
    (vK : Valuation K ΓK)
    (vL : Valuation L ΓL)
    (vM : Valuation M ΓM)
    [vK.HasExtension vL] [vL.HasExtension vM] [vK.HasExtension vM] :
    (algebraMap vL.valuationSubring vM.valuationSubring).comp
        (algebraMap vK.valuationSubring vL.valuationSubring) =
      algebraMap vK.valuationSubring vM.valuationSubring := by
  ext a
  change algebraMap L M (algebraMap K L (a : K)) =
    algebraMap K M (a : K)
  exact (IsScalarTower.algebraMap_apply K L M (a : K)).symm

theorem residueMap_comp_of_hasExtension_tower
    (vK : Valuation K ΓK)
    (vL : Valuation L ΓL)
    (vM : Valuation M ΓM)
    [vK.HasExtension vL] [vL.HasExtension vM] [vK.HasExtension vM] :
    (IsLocalRing.ResidueField.map
        (algebraMap vL.valuationSubring vM.valuationSubring)).comp
        (IsLocalRing.ResidueField.map
          (algebraMap vK.valuationSubring vL.valuationSubring)) =
      IsLocalRing.ResidueField.map
        (algebraMap vK.valuationSubring vM.valuationSubring) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change IsLocalRing.residue vM.valuationSubring
      ((algebraMap vL.valuationSubring vM.valuationSubring)
        ((algebraMap vK.valuationSubring vL.valuationSubring) a)) =
    IsLocalRing.residue vM.valuationSubring
      ((algebraMap vK.valuationSubring vM.valuationSubring) a)
  exact congrArg (IsLocalRing.residue vM.valuationSubring)
    (congrArg (fun f : vK.valuationSubring →+* vM.valuationSubring => f a)
      (integerMap_comp_of_hasExtension_tower vK vL vM))

theorem residueMap_tower_apply_of_hasExtension
    (vK : Valuation K ΓK)
    (vL : Valuation L ΓL)
    (vM : Valuation M ΓM)
    [vK.HasExtension vL] [vL.HasExtension vM] [vK.HasExtension vM]
    (x : IsLocalRing.ResidueField vK.valuationSubring) :
    IsLocalRing.ResidueField.map
        (algebraMap vL.valuationSubring vM.valuationSubring)
        (IsLocalRing.ResidueField.map
          (algebraMap vK.valuationSubring vL.valuationSubring) x) =
      IsLocalRing.ResidueField.map
        (algebraMap vK.valuationSubring vM.valuationSubring) x := by
  exact DFunLike.congr_fun
    (residueMap_comp_of_hasExtension_tower vK vL vM) x

end Tower

theorem chevalley_exists_extension_with_local_data
    (vK : Valuation K ΓK) :
    ∃ ΓL : Type v,
      ∃ _ : LinearOrderedCommGroupWithZero ΓL,
        ∃ vL : Valuation L ΓL,
          ∃ _ : vK.HasExtension vL,
            (IsLocalRing.maximalIdeal vL.valuationSubring).LiesOver
              (IsLocalRing.maximalIdeal vK.valuationSubring) ∧
            IsLocalHom
              (algebraMap vK.valuationSubring vL.valuationSubring) ∧
            Function.Injective
              (IsLocalRing.ResidueField.map
                (algebraMap vK.valuationSubring vL.valuationSubring)) := by
  obtain ⟨ΓL, hΓL, vL, hExt⟩ := chevalley_hasSomeExtensionTo (L := L) vK
  let : LinearOrderedCommGroupWithZero ΓL := hΓL
  let : vK.HasExtension vL := hExt
  refine ⟨ΓL, inferInstance, vL, inferInstance, ?_⟩
  exact ⟨valuationSubring_liesOver_of_hasExtension vK vL,
    integerMap_isLocalHom_of_hasExtension vK vL,
    residueMap_injective_of_hasExtension vK vL⟩

end Valuation
end DiscreteValuationField

end

end ValuationTheory
end


-- ValuedFieldTheory.Valuation.DiscreteValuationField.FiniteExtension.Degree
section
namespace ValuationTheory

noncomputable section

universe u v w x y

namespace DiscreteValuationField
namespace ValuedExtension

open ValuationTheory.DiscreteValuationField.Valuation

theorem mem_maximalIdeal_of_map_mem_maximalIdeal
    {R : Type u} {S : Type w} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) {x : R}
    (hx : f x ∈ IsLocalRing.maximalIdeal S) :
    x ∈ IsLocalRing.maximalIdeal R := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
  intro hxunit
  exact hx (hxunit.map f)

theorem idealOfLE_eq_maximalIdeal_of_isIntegral
    {M : Type u} [Field M] (R S : ValuationSubring M) (hRS : R ≤ S)
    (hIntegral : (R.inclusion S hRS).IsIntegral) :
    ValuationSubring.idealOfLE R S hRS = IsLocalRing.maximalIdeal R := by
  exact ((IsLocalRing.local_hom_TFAE (R.inclusion S hRS)).out 1 5).mp
    (hIntegral.isLocalHom (by
      intro x y hxy
      apply Subtype.ext
      calc
        (x : M) = ((R.inclusion S hRS x : S) : M) := rfl
        _ = ((R.inclusion S hRS y : S) : M) := congrArg Subtype.val hxy
        _ = (y : M) := rfl))

theorem idealOfLE_eq_maximalIdeal_of_finite
    {M : Type u} [Field M] (R S : ValuationSubring M) (hRS : R ≤ S)
    (hFinite : (R.inclusion S hRS).Finite) :
    ValuationSubring.idealOfLE R S hRS = IsLocalRing.maximalIdeal R :=
  idealOfLE_eq_maximalIdeal_of_isIntegral R S hRS hFinite.to_isIntegral

variable {K : Type u} {L : Type w} [Field K] [Field L]
variable [Algebra K L] [FiniteDimensional K L]
variable (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
variable [base.valuation.HasExtension target.valuation]

def integralClosureValuationSubringIntegerMapOfMemOrInv
    (base : CompleteDVF.{u, v} K)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring) :
    base.valuationSubring →+*
      integralClosureValuationSubringOfMemOrInv
        (L := L) base.valuation hval where
  toFun a :=
    ⟨algebraMap K L (a : K),
      (integralClosureValuationSubringOfMemOrInv_pullback
        (L := L) base.valuation hval (a : K)).2 a.2⟩
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' := by intro a b; ext; simp
  map_mul' := by intro a b; ext; simp

omit [FiniteDimensional K L] in

@[simp] theorem integralClosureValuationSubringIntegerMapOfMemOrInv_apply
    (base : CompleteDVF.{u, v} K)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (a : base.valuationSubring) :
    ((integralClosureValuationSubringIntegerMapOfMemOrInv
      (K := K) (L := L) base hval a :
        integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval) : L) =
      algebraMap K L (a : K) :=
  rfl

omit [FiniteDimensional K L] in

theorem integralClosureValuationSubringIntegerMapOfMemOrInv_injective
    (base : CompleteDVF.{u, v} K)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring) :
    Function.Injective
      (integralClosureValuationSubringIntegerMapOfMemOrInv
        (K := K) (L := L) base hval) := by
  intro a b hab
  apply Subtype.ext
  apply FaithfulSMul.algebraMap_injective K L
  have hvalEq := congrArg
    (fun x :
      integralClosureValuationSubringOfMemOrInv
        (L := L) base.valuation hval => (x : L)) hab
  change algebraMap K L (a : K) = algebraMap K L (b : K) at hvalEq
  exact hvalEq

omit [FiniteDimensional K L] in

theorem maximalIdeal_liesOver_of_hasExtension
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation] :
    target.maximalIdeal.LiesOver base.maximalIdeal :=
  target_maximalIdeal_liesOver_base_maximal_of_hasExtension base target

omit [FiniteDimensional K L] in

theorem idealOfLE_comap_integralClosureValuationSubringIntegerMap_eq_maximalIdeal
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (base : CompleteDVF.{u, v} K) (vL : Valuation L ΓL)
    [base.valuation.HasExtension vL]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring) :
    let B :=
      integralClosureValuationSubringOfMemOrInv
        (L := L) base.valuation hval
    let hvL_le : B ≤ vL.valuationSubring :=
      integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
        (L := L) base.valuation vL hval
    (ValuationSubring.idealOfLE B vL.valuationSubring hvL_le).comap
        (integralClosureValuationSubringIntegerMapOfMemOrInv
          (K := K) (L := L) base hval) =
      base.maximalIdeal := by
  let B :=
    integralClosureValuationSubringOfMemOrInv
      (L := L) base.valuation hval
  let hvL_le : B ≤ vL.valuationSubring :=
    integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
      (L := L) base.valuation vL hval
  let i : base.valuationSubring →+* B :=
    integralClosureValuationSubringIntegerMapOfMemOrInv
      (K := K) (L := L) base hval
  apply Ideal.ext
  intro a
  rw [Ideal.mem_comap]
  change B.inclusion vL.valuationSubring hvL_le (i a) ∈
      IsLocalRing.maximalIdeal vL.valuationSubring ↔
    a ∈ IsLocalRing.maximalIdeal base.valuation.valuationSubring
  rw [Valuation.mem_maximalIdeal_iff (v := vL)]
  rw [Valuation.mem_maximalIdeal_iff (v := base.valuation)]
  change vL
      ((B.inclusion vL.valuationSubring hvL_le (i a) :
        vL.valuationSubring) : L) < 1 ↔
    base.valuation (a : K) < 1
  have hcoe :
      ((B.inclusion vL.valuationSubring hvL_le (i a) :
        vL.valuationSubring) : L) =
        algebraMap K L (a : K) := by
    rfl
  rw [hcoe]
  exact Valuation.HasExtension.val_map_lt_one_iff base.valuation vL (a : K)

theorem prime_eq_maximalIdeal_of_comap_integralClosureValuationSubringIntegerMap_eq_maximalIdeal
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (P :
      Ideal
        (integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval))
    (hP : P.IsPrime)
    (hcomap :
      P.comap
          (integralClosureValuationSubringIntegerMapOfMemOrInv
            (K := K) (L := L) base hval) =
        base.maximalIdeal) :
    P =
      IsLocalRing.maximalIdeal
        (integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval) := by
  let B :=
    integralClosureValuationSubringOfMemOrInv
      (L := L) base.valuation hval
  let i : base.valuationSubring →+* B :=
    integralClosureValuationSubringIntegerMapOfMemOrInv
      (K := K) (L := L) base hval
  let : base.valuation.HasExtension B.valuation :=
    integralClosureValuationSubringOfMemOrInv_hasExtension
      (L := L) base.valuation hval
  let : IsFractionRing base.valuationSubring K :=
    base_valuationSubring_isFractionRing (K := K) base
  let : IsDiscreteValuationRing base.valuationSubring :=
    base.valuationSubring_isDiscreteValuationRing
  let : IsDedekindDomain base.valuationSubring := inferInstance
  let : Algebra base.valuationSubring B := RingHom.toAlgebra i
  let : IsScalarTower base.valuationSubring B L :=
    IsScalarTower.of_algebraMap_eq (by
      intro a
      rfl)
  let : IsIntegralClosure B base.valuationSubring L :=
    integralClosureValuationSubringOfMemOrInv_isIntegralClosure
      (L := L) base.valuation hval
  let : IsDedekindDomain B :=
    IsIntegralClosure.isDedekindDomain base.valuationSubring K L B
  have hi : Function.Injective i :=
    integralClosureValuationSubringIntegerMapOfMemOrInv_injective
      (K := K) (L := L) base hval
  have hP_ne_bot : P ≠ ⊥ := by
    have hnot_le_bot : ¬ base.maximalIdeal ≤ ⊥ := by
      intro hle
      exact base.maximalIdeal_ne_bot (le_antisymm hle bot_le)
    obtain ⟨a, ha_max, ha_not_bot⟩ := Set.not_subset.mp hnot_le_bot
    have ha_ne_zero : a ≠ 0 := by
      intro ha
      exact ha_not_bot (by simp [ha])
    intro hPbot
    have ha_comap : a ∈ P.comap i := by
      simpa [B, i, hcomap] using ha_max
    have hai_mem : i a ∈ P := by
      simpa [Ideal.mem_comap] using ha_comap
    have hai_zero : i a = 0 := by
      simpa [hPbot] using hai_mem
    exact ha_ne_zero (hi (by simpa using hai_zero))
  exact IsLocalRing.eq_maximalIdeal (hP.isMaximal hP_ne_bot)

omit [FiniteDimensional K L] in

theorem ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_hasExtension
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.valuationSubring target.valuationSubring]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    Ideal.ramificationIdx' base.maximalIdeal target.maximalIdeal *
      target.maximalIdeal.inertiaDeg base.valuationSubring = Module.finrank K L := by
  exact (isDefectless_of_moduleFinite base.toDVF target.toDVF).symm

theorem ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_isIntegralClosure
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    [IsIntegralClosure target.valuationSubring base.valuationSubring L] :
    Ideal.ramificationIdx' base.maximalIdeal target.maximalIdeal *
      target.maximalIdeal.inertiaDeg base.valuationSubring = Module.finrank K L := by
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_isIntegralClosure
      (K := K) (L := L) base target
  exact ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_hasExtension
    (K := K) (L := L) base target

omit [FiniteDimensional K L] in

theorem target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_local_inclusion
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetLocal :
      IsLocalHom
        ((integralClosureValuationSubringOfMemOrInv
            (L := L) base.valuation hval).inclusion
          target.valuation.valuationSubring
          (integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
            (L := L) base.valuation target.valuation hval))) :
    IsIntegralClosure target.valuationSubring base.valuationSubring L := by
  let B :=
    integralClosureValuationSubringOfMemOrInv
      (L := L) base.valuation hval
  have htarget_le : B ≤ target.valuation.valuationSubring :=
    integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
      (L := L) base.valuation target.valuation hval
  have htarget_eq : target.valuation.valuationSubring = B := by
    let : IsLocalHom (B.inclusion target.valuation.valuationSubring htarget_le) :=
      htargetLocal
    exact
      valuationSubring_eq_of_le_of_inclusion_isLocalHom
        B target.valuation.valuationSubring htarget_le
  let : base.valuation.HasExtension B.valuation :=
    integralClosureValuationSubringOfMemOrInv_hasExtension
      (L := L) base.valuation hval
  have hBIntegralClosure :
      IsIntegralClosure B base.valuationSubring L :=
    integralClosureValuationSubringOfMemOrInv_isIntegralClosure
      (L := L) base.valuation hval
  change IsIntegralClosure target.valuation.valuationSubring
    base.valuationSubring L
  rw [htarget_eq]
  exact hBIntegralClosure

omit [FiniteDimensional K L] in

theorem
target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_center_eq_maximalIdeal
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetCenter :
      ValuationSubring.idealOfLE
        (integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval)
        target.valuation.valuationSubring
        (integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
          (L := L) base.valuation target.valuation hval) =
          IsLocalRing.maximalIdeal
            (integralClosureValuationSubringOfMemOrInv
              (L := L) base.valuation hval)) :
    IsIntegralClosure target.valuationSubring base.valuationSubring L := by
  let B :=
    integralClosureValuationSubringOfMemOrInv
      (L := L) base.valuation hval
  have htarget_le : B ≤ target.valuation.valuationSubring :=
    integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
      (L := L) base.valuation target.valuation hval
  have htarget_eq : target.valuation.valuationSubring = B :=
    valuationSubring_eq_of_le_of_idealOfLE_eq_maximalIdeal
      B target.valuation.valuationSubring htarget_le htargetCenter
  let : base.valuation.HasExtension B.valuation :=
    integralClosureValuationSubringOfMemOrInv_hasExtension
      (L := L) base.valuation hval
  have hBIntegralClosure :
      IsIntegralClosure B base.valuationSubring L :=
    integralClosureValuationSubringOfMemOrInv_isIntegralClosure
      (L := L) base.valuation hval
  change IsIntegralClosure target.valuation.valuationSubring
    base.valuationSubring L
  rw [htarget_eq]
  exact hBIntegralClosure

omit [FiniteDimensional K L] in

theorem
target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_integral_inclusion
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetIntegral :
      let B :=
        integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval
      let htarget_le : B ≤ target.valuation.valuationSubring :=
        integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
          (L := L) base.valuation target.valuation hval
      (B.inclusion target.valuation.valuationSubring htarget_le).IsIntegral) :
    IsIntegralClosure target.valuationSubring base.valuationSubring L := by
  refine (
target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_center_eq_maximalIdeal
    (K := K) (L := L) base target hval ?_)
  let B :=
    integralClosureValuationSubringOfMemOrInv
      (L := L) base.valuation hval
  let htarget_le : B ≤ target.valuation.valuationSubring :=
    integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
      (L := L) base.valuation target.valuation hval
  exact idealOfLE_eq_maximalIdeal_of_isIntegral B target.valuation.valuationSubring
    htarget_le (by simpa [B, htarget_le] using htargetIntegral)

omit [FiniteDimensional K L] in

theorem target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_center_mem_iff
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetCenterMem :
      let B :=
        integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval
      let htarget_le : B ≤ target.valuation.valuationSubring :=
        integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
          (L := L) base.valuation target.valuation hval
      ∀ x : B,
        B.inclusion target.valuation.valuationSubring htarget_le x ∈
            IsLocalRing.maximalIdeal target.valuation.valuationSubring ↔
          x ∈ IsLocalRing.maximalIdeal B) :
    IsIntegralClosure target.valuationSubring base.valuationSubring L := by
  refine (
target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_center_eq_maximalIdeal
    (K := K) (L := L) base target hval ?_)
  let B :=
    integralClosureValuationSubringOfMemOrInv
      (L := L) base.valuation hval
  let htarget_le : B ≤ target.valuation.valuationSubring :=
    integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
      (L := L) base.valuation target.valuation hval
  exact
    idealOfLE_eq_maximalIdeal_of_mem_maximalIdeal_iff
      B target.valuation.valuationSubring htarget_le
      (by simpa [B, htarget_le] using htargetCenterMem)

theorem moduleFinite_target_valuationSubring_of_integralClosure_mem_or_inv_of_local_inclusion
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetLocal :
      IsLocalHom
        ((integralClosureValuationSubringOfMemOrInv
            (L := L) base.valuation hval).inclusion
          target.valuation.valuationSubring
          (integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
            (L := L) base.valuation target.valuation hval))) :
    Module.Finite base.valuationSubring target.valuationSubring := by
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_local_inclusion
      (K := K) (L := L) base target hval htargetLocal
  exact moduleFinite_target_valuationSubring_of_isIntegralClosure
    (K := K) (L := L) base target

theorem moduleFinite_target_valuationSubring_of_integralClosure_mem_or_inv_of_center_eq_maximalIdeal
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetCenter :
      ValuationSubring.idealOfLE
        (integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval)
        target.valuation.valuationSubring
        (integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
          (L := L) base.valuation target.valuation hval) =
          IsLocalRing.maximalIdeal
            (integralClosureValuationSubringOfMemOrInv
              (L := L) base.valuation hval)) :
    Module.Finite base.valuationSubring target.valuationSubring := by
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L := (
target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_center_eq_maximalIdeal
    (K := K) (L := L) base target hval htargetCenter)
  exact moduleFinite_target_valuationSubring_of_isIntegralClosure
    (K := K) (L := L) base target

theorem moduleFinite_target_valuationSubring_of_integralClosure_mem_or_inv_of_integral_inclusion
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetIntegral :
      let B :=
        integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval
      let htarget_le : B ≤ target.valuation.valuationSubring :=
        integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
          (L := L) base.valuation target.valuation hval
      (B.inclusion target.valuation.valuationSubring htarget_le).IsIntegral) :
    Module.Finite base.valuationSubring target.valuationSubring := by
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_integral_inclusion
      (K := K) (L := L) base target hval htargetIntegral
  exact moduleFinite_target_valuationSubring_of_isIntegralClosure
    (K := K) (L := L) base target

theorem moduleFinite_target_valuationSubring_of_integralClosure_mem_or_inv_of_center_mem_iff
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetCenterMem :
      let B :=
        integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval
      let htarget_le : B ≤ target.valuation.valuationSubring :=
        integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
          (L := L) base.valuation target.valuation hval
      ∀ x : B,
        B.inclusion target.valuation.valuationSubring htarget_le x ∈
            IsLocalRing.maximalIdeal target.valuation.valuationSubring ↔
          x ∈ IsLocalRing.maximalIdeal B) :
    Module.Finite base.valuationSubring target.valuationSubring := by
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_center_mem_iff
      (K := K) (L := L) base target hval htargetCenterMem
  exact moduleFinite_target_valuationSubring_of_isIntegralClosure
    (K := K) (L := L) base target

theorem
ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_integralClosure_mem_or_inv_of_local_inclusion
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetLocal :
      IsLocalHom
        ((integralClosureValuationSubringOfMemOrInv
            (L := L) base.valuation hval).inclusion
          target.valuation.valuationSubring
          (integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
            (L := L) base.valuation target.valuation hval))) :
    Ideal.ramificationIdx' base.maximalIdeal target.maximalIdeal *
      target.maximalIdeal.inertiaDeg base.valuationSubring = Module.finrank K L := by
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_local_inclusion
      (K := K) (L := L) base target hval htargetLocal
  exact ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_isIntegralClosure
    (K := K) (L := L) base target

theorem IntegralClosureMemOrInv.ideal_degree_eq_finrank_of_center_eq_maximalIdeal
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetCenter :
      ValuationSubring.idealOfLE
        (integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval)
        target.valuation.valuationSubring
        (integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
          (L := L) base.valuation target.valuation hval) =
          IsLocalRing.maximalIdeal
            (integralClosureValuationSubringOfMemOrInv
              (L := L) base.valuation hval)) :
    Ideal.ramificationIdx' base.maximalIdeal target.maximalIdeal *
      target.maximalIdeal.inertiaDeg base.valuationSubring = Module.finrank K L := by
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L := (
target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_center_eq_maximalIdeal
    (K := K) (L := L) base target hval htargetCenter)
  exact ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_isIntegralClosure
    (K := K) (L := L) base target

theorem
ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_integralClosure_mem_or_inv_of_integral_inclusion
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetIntegral :
      let B :=
        integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval
      let htarget_le : B ≤ target.valuation.valuationSubring :=
        integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
          (L := L) base.valuation target.valuation hval
      (B.inclusion target.valuation.valuationSubring htarget_le).IsIntegral) :
    Ideal.ramificationIdx' base.maximalIdeal target.maximalIdeal *
      target.maximalIdeal.inertiaDeg base.valuationSubring = Module.finrank K L := by
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_integral_inclusion
      (K := K) (L := L) base target hval htargetIntegral
  exact ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_isIntegralClosure
    (K := K) (L := L) base target

theorem
ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_integralClosure_mem_or_inv_of_center_mem_iff
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetCenterMem :
      let B :=
        integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval
      let htarget_le : B ≤ target.valuation.valuationSubring :=
        integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
          (L := L) base.valuation target.valuation hval
      ∀ x : B,
        B.inclusion target.valuation.valuationSubring htarget_le x ∈
            IsLocalRing.maximalIdeal target.valuation.valuationSubring ↔
          x ∈ IsLocalRing.maximalIdeal B) :
    Ideal.ramificationIdx' base.maximalIdeal target.maximalIdeal *
      target.maximalIdeal.inertiaDeg base.valuationSubring = Module.finrank K L := by
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_center_mem_iff
      (K := K) (L := L) base target hval htargetCenterMem
  exact ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_isIntegralClosure
    (K := K) (L := L) base target

theorem isDefectless_of_isIntegralClosure
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    [IsIntegralClosure target.valuationSubring base.valuationSubring L] :
    ValuedExtension.IsDefectless base.toDVF target.toDVF := by
  change Module.finrank K L =
    Ideal.ramificationIdx' base.maximalIdeal target.maximalIdeal *
      target.maximalIdeal.inertiaDeg base.valuationSubring
  exact (ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_isIntegralClosure
    (K := K) (L := L) base target).symm

omit [FiniteDimensional K L] in

theorem maximalIdeal_liesOver :
    target.maximalIdeal.LiesOver base.maximalIdeal :=
  maximalIdeal_liesOver_of_hasExtension (K := K) (L := L) base target

omit [FiniteDimensional K L] in

theorem residueDegree_eq_finrank_quotient
     :
    letI : target.maximalIdeal.LiesOver base.maximalIdeal :=
      (maximalIdeal_liesOver base target)
    (ValuedExtension.residueDegree base.toDVF target.toDVF) =
      Module.finrank
        (base.valuationSubring ⧸ base.maximalIdeal)
        (target.valuationSubring ⧸ target.maximalIdeal) := by
  exact Ideal.inertiaDeg_eq_of_isMaximal base.maximalIdeal target.maximalIdeal

omit [FiniteDimensional K L] in

theorem residueDegree_pos
    [Module.Finite base.valuationSubring target.valuationSubring] :
    0 < (ValuedExtension.residueDegree base.toDVF target.toDVF) := by
  let : target.maximalIdeal.LiesOver base.maximalIdeal :=
    (maximalIdeal_liesOver base target)
  simpa [residueDegree, residueDegree] using
    (target.maximalIdeal.inertiaDeg_pos base.valuationSubring)

omit [FiniteDimensional K L] in

theorem residueField_finiteDimensional_of_moduleFinite
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.valuationSubring target.valuationSubring] :
    FiniteDimensional base.residueField target.residueField := by
  have h := residueDegree_pos base target
  rw [residueDegree_eq_finrank_quotient base target] at h
  exact FiniteDimensional.of_finrank_pos h

omit [FiniteDimensional K L] in

theorem residueDegree_ne_zero
    [Module.Finite base.valuationSubring target.valuationSubring] :
    (ValuedExtension.residueDegree base.toDVF target.toDVF) ≠ 0 :=
  Nat.ne_of_gt (residueDegree_pos base target)

omit [FiniteDimensional K L] in

theorem ramificationIndex_ne_zero
    [Module.IsTorsionFree base.valuationSubring target.valuationSubring] :
    (ValuedExtension.ramificationIndex base.toDVF target.toDVF) ≠ 0 := by
  let : target.maximalIdeal.LiesOver base.maximalIdeal :=
    (maximalIdeal_liesOver base target)
  simpa [ramificationIndex] using
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver
      target.maximalIdeal base.maximalIdeal_ne_bot)

omit [FiniteDimensional K L] in

theorem ramificationIndex_mul_residueDegree_eq_degree
    [Module.Finite base.valuationSubring target.valuationSubring]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    (ValuedExtension.ramificationIndex base.toDVF target.toDVF) *
        ValuedExtension.residueDegree base.toDVF target.toDVF =
      ValuedExtension.degree base.toDVF target.toDVF := by
  simpa [ramificationIndex, residueDegree,
    ramificationIndex, residueDegree, degree] using
    (ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_hasExtension
      (K := K) (L := L) base target)

theorem ramificationIndex_mul_residueDegree_eq_degree_of_isIntegralClosure
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    [IsIntegralClosure target.valuationSubring base.valuationSubring L] :
    (ValuedExtension.ramificationIndex base.toDVF target.toDVF) *
        ValuedExtension.residueDegree base.toDVF target.toDVF =
      ValuedExtension.degree base.toDVF target.toDVF := by
  simpa [ramificationIndex, residueDegree,
    ramificationIndex, residueDegree, degree] using
    (ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_isIntegralClosure
      (K := K) (L := L) base target)

theorem
ramificationIndex_mul_residueDegree_eq_degree_of_integralClosure_mem_or_inv_of_local_inclusion
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetLocal :
      IsLocalHom
        ((integralClosureValuationSubringOfMemOrInv
            (L := L) base.valuation hval).inclusion
          target.valuation.valuationSubring
          (integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
            (L := L) base.valuation target.valuation hval))) :
    (ValuedExtension.ramificationIndex base.toDVF target.toDVF) *
        ValuedExtension.residueDegree base.toDVF target.toDVF =
      ValuedExtension.degree base.toDVF target.toDVF := by
  simpa [ramificationIndex, residueDegree,
    ramificationIndex, residueDegree, degree] using (
ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_integralClosure_mem_or_inv_of_local_inclusion
    (K := K) (L := L) base target hval htargetLocal)

theorem IntegralClosureMemOrInv.degree_eq_of_center_eq_maximalIdeal
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetCenter :
      ValuationSubring.idealOfLE
        (integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval)
        target.valuation.valuationSubring
        (integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
          (L := L) base.valuation target.valuation hval) =
          IsLocalRing.maximalIdeal
            (integralClosureValuationSubringOfMemOrInv
              (L := L) base.valuation hval)) :
    (ValuedExtension.ramificationIndex base.toDVF target.toDVF) *
        ValuedExtension.residueDegree base.toDVF target.toDVF =
      ValuedExtension.degree base.toDVF target.toDVF := by
  simpa [ramificationIndex, residueDegree,
    ramificationIndex, residueDegree, degree] using
    (IntegralClosureMemOrInv.ideal_degree_eq_finrank_of_center_eq_maximalIdeal
      (K := K) (L := L) base target hval htargetCenter)

theorem
ramificationIndex_mul_residueDegree_eq_degree_of_integralClosure_mem_or_inv_of_integral_inclusion
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetIntegral :
      let B :=
        integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval
      let htarget_le : B ≤ target.valuation.valuationSubring :=
        integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
          (L := L) base.valuation target.valuation hval
      (B.inclusion target.valuation.valuationSubring htarget_le).IsIntegral) :
    (ValuedExtension.ramificationIndex base.toDVF target.toDVF) *
        ValuedExtension.residueDegree base.toDVF target.toDVF =
      ValuedExtension.degree base.toDVF target.toDVF := by
  simpa [ramificationIndex, residueDegree,
    ramificationIndex, residueDegree, degree] using (
ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_integralClosure_mem_or_inv_of_integral_inclusion
    (K := K) (L := L) base target hval htargetIntegral)

theorem
ramificationIndex_mul_residueDegree_eq_degree_of_integralClosure_mem_or_inv_of_center_mem_iff
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetCenterMem :
      let B :=
        integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval
      let htarget_le : B ≤ target.valuation.valuationSubring :=
        integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
          (L := L) base.valuation target.valuation hval
      ∀ x : B,
        B.inclusion target.valuation.valuationSubring htarget_le x ∈
            IsLocalRing.maximalIdeal target.valuation.valuationSubring ↔
          x ∈ IsLocalRing.maximalIdeal B) :
    (ValuedExtension.ramificationIndex base.toDVF target.toDVF) *
        ValuedExtension.residueDegree base.toDVF target.toDVF =
      ValuedExtension.degree base.toDVF target.toDVF := by
  simpa [ramificationIndex, residueDegree,
    ramificationIndex, residueDegree, degree] using
    (ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_integralClosure_mem_or_inv_of_center_mem_iff
      (K := K) (L := L) base target hval htargetCenterMem)

omit [FiniteDimensional K L] in

theorem ideal_ramificationIdx_mul_inertiaDeg_eq_finrank
    [Module.Finite base.valuationSubring target.valuationSubring]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    Ideal.ramificationIdx' base.maximalIdeal target.maximalIdeal *
      target.maximalIdeal.inertiaDeg base.valuationSubring = Module.finrank K L :=
  ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_hasExtension
    (K := K) (L := L) base target
end ValuedExtension
end DiscreteValuationField

end

end ValuationTheory
end


-- ValuedFieldTheory.Valuation.UniqueRing
section
namespace ValuationTheory

noncomputable section

open scoped Pointwise

namespace Valuations

theorem algEquiv_smul_valuationSubring_hasExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation)
    (σ : L ≃ₐ[K] L) :
    V.valuation.HasExtension (σ • W).valuation := by
  let : V.valuation.HasExtension W.valuation := hW
  have hpullback : ∀ x : K,
      algebraMap K L x ∈ (σ • W).toSubring ↔ x ∈ V.toSubring := by
    intro x
    calc
      algebraMap K L x ∈ (σ • W).toSubring ↔
          algebraMap K L x ∈ (σ • W : ValuationSubring L) :=
        (σ • W).mem_toSubring (algebraMap K L x)
      _ ↔ σ⁻¹ • algebraMap K L x ∈ W :=
        ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem
      _ ↔ algebraMap K L x ∈ W := by
        simp
      _ ↔ x ∈ V := by
        simpa only [ValuationSubring.mem_toSubring,
          ValuationSubring.valuationSubring_valuation] using
          (ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_pullback_of_hasExtension_valuation
            V.valuation W x)
      _ ↔ x ∈ V.toSubring := (V.mem_toSubring x).symm
  apply
    ValuationTheory.DiscreteValuationField.Valuation.hasExtension_valuation_of_valuationSubring_pullback
  intro x
  simpa only [ValuationSubring.mem_toSubring,
    ValuationSubring.valuationSubring_valuation] using hpullback x

theorem algEquiv_smul_valuationSubring_eq_of_unique_extension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation)
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (σ : L ≃ₐ[K] L) :
    σ • W = W :=
  huniq (σ • W)
    (algEquiv_smul_valuationSubring_hasExtension V W hW σ)

theorem algEquiv_mem_valuationSubring_iff_of_unique_extension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation)
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (σ : L ≃ₐ[K] L) (x : L) :
    σ x ∈ W.toSubring ↔ x ∈ W.toSubring := by
  have hstable :=
    algEquiv_smul_valuationSubring_eq_of_unique_extension V W hW huniq σ
  constructor
  · intro hx
    have : σ x ∈ σ • W := by simpa [hstable] using hx
    exact (ValuationSubring.smul_mem_pointwise_smul_iff
      (g := σ) (S := W) (x := x)).1 this
  · intro hx
    have : σ x ∈ σ • W :=
      ValuationSubring.smul_mem_pointwise_smul σ x W hx
    simpa [hstable] using this

def valuationSubringEquivOfUniqueExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation)
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (σ : L ≃ₐ[K] L) : W ≃+* W where
  toFun x := ⟨σ (x : L),
    (algEquiv_mem_valuationSubring_iff_of_unique_extension
      V W hW huniq σ (x : L)).2 x.2⟩
  invFun x := ⟨σ⁻¹ (x : L),
    (algEquiv_mem_valuationSubring_iff_of_unique_extension
      V W hW huniq σ⁻¹ (x : L)).2 x.2⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp

@[simp]
theorem coe_valuationSubringEquivOfUniqueExtension_apply
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation)
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (σ : L ≃ₐ[K] L) (x : W) :
    ((valuationSubringEquivOfUniqueExtension V W hW huniq σ x : W) : L) =
      σ (x : L) :=
  rfl

def residueFieldEquivOfUniqueExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation)
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (σ : L ≃ₐ[K] L) :
    IsLocalRing.ResidueField W ≃+* IsLocalRing.ResidueField W :=
  IsLocalRing.ResidueField.mapEquiv
    (valuationSubringEquivOfUniqueExtension V W hW huniq σ)

theorem residueFieldEquivOfUniqueExtension_residue
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation)
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (σ : L ≃ₐ[K] L) (x : W) :
    residueFieldEquivOfUniqueExtension V W hW huniq σ
        (IsLocalRing.residue W x) =
      IsLocalRing.residue W
        ⟨σ (x : L),
          (algEquiv_mem_valuationSubring_iff_of_unique_extension
            V W hW huniq σ (x : L)).2 x.2⟩ := by
  change
    IsLocalRing.ResidueField.map
        (valuationSubringEquivOfUniqueExtension V W hW huniq σ : W →+* W)
        (IsLocalRing.residue W x) = _
  rw [IsLocalRing.ResidueField.map_residue]
  congr 1

def valuationSubringMapOfHasExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation) : V →+* W := by
  letI : V.valuation.HasExtension W.valuation := hW
  exact (algebraMap K L).restrict V.toSubring W.toSubring (by
    intro x hx
    exact
      (ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_pullback_of_hasExtension_valuation
        V.valuation W x).2 (by
          simpa only [ValuationSubring.valuationSubring_valuation,
            ValuationSubring.mem_toSubring] using hx))

theorem valuationSubringMapOfHasExtension_isLocalHom
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation) :
    IsLocalHom (valuationSubringMapOfHasExtension V W hW) := by
  let : V.valuation.HasExtension W.valuation := hW
  apply ((IsLocalRing.local_hom_TFAE
    (valuationSubringMapOfHasExtension V W hW)).out 5 1).mp
  ext x
  rw [Ideal.mem_comap, W.valuation_lt_one_iff, V.valuation_lt_one_iff]
  change
    W.valuation (algebraMap K L (x : K)) < 1 ↔
      V.valuation (x : K) < 1
  exact
    Valuation.HasExtension.val_map_lt_one_iff
      V.valuation W.valuation (x : K)

def residueFieldMapOfHasExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation) :
    IsLocalRing.ResidueField V →+* IsLocalRing.ResidueField W := by
  letI : IsLocalHom (valuationSubringMapOfHasExtension V W hW) :=
    valuationSubringMapOfHasExtension_isLocalHom V W hW
  exact IsLocalRing.ResidueField.map
    (valuationSubringMapOfHasExtension V W hW)

theorem residueFieldEquivOfUniqueExtension_algebraMap
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    [hW : V.valuation.HasExtension W.valuation]
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (σ : L ≃ₐ[K] L)
    (x : IsLocalRing.ResidueField V) :
    residueFieldEquivOfUniqueExtension V W hW huniq σ
        (residueFieldMapOfHasExtension V W hW x) =
      residueFieldMapOfHasExtension V W hW x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change
    residueFieldEquivOfUniqueExtension V W hW huniq σ
        (IsLocalRing.residue W
          (valuationSubringMapOfHasExtension V W hW a)) =
      IsLocalRing.residue W (valuationSubringMapOfHasExtension V W hW a)
  rw [residueFieldEquivOfUniqueExtension_residue]
  congr 1
  ext
  exact σ.commutes (a : K)

theorem minpoly_residue_eq_of_minpoly_eq_of_unique_extension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Normal K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    [hW : V.valuation.HasExtension W.valuation]
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    {x y : L} (hxy : minpoly K x = minpoly K y)
    (hx : x ∈ W.toSubring) (hy : y ∈ W.toSubring) :
    letI : Algebra (IsLocalRing.ResidueField V)
        (IsLocalRing.ResidueField W) :=
      (residueFieldMapOfHasExtension V W hW).toAlgebra
    minpoly (IsLocalRing.ResidueField V)
        (IsLocalRing.residue W ⟨x, hx⟩) =
      minpoly (IsLocalRing.ResidueField V)
        (IsLocalRing.residue W ⟨y, hy⟩) := by
  let : Algebra (IsLocalRing.ResidueField V)
      (IsLocalRing.ResidueField W) :=
    (residueFieldMapOfHasExtension V W hW).toAlgebra
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit L).1 hxy
  let e : IsLocalRing.ResidueField W ≃ₐ[IsLocalRing.ResidueField V]
      IsLocalRing.ResidueField W :=
    { residueFieldEquivOfUniqueExtension V W hW huniq σ with
      commutes' := fun z =>
        residueFieldEquivOfUniqueExtension_algebraMap V W huniq σ z }
  have hred :
      e (IsLocalRing.residue W ⟨y, hy⟩) =
        IsLocalRing.residue W ⟨x, hx⟩ := by
    change
      residueFieldEquivOfUniqueExtension V W hW huniq σ
          (IsLocalRing.residue W ⟨y, hy⟩) =
        IsLocalRing.residue W ⟨x, hx⟩
    rw [residueFieldEquivOfUniqueExtension_residue]
    congr 1
    exact Subtype.ext hσ
  rw [← hred]
  exact minpoly.algEquiv_eq e _

end Valuations
end

end ValuationTheory
end


-- ValuedFieldTheory.Valuation.Henselian.UniqueExtensionReduction
section
noncomputable section

open Polynomial
open UniqueFactorizationMonoid

namespace AlgebraicNumberTheory
namespace Valuations

open ValuationTheory.Valuations

universe u

theorem monic_splits_in_extension_valuationSubring
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    [hW : V.valuation.HasExtension W.valuation]
    (F : Polynomial V) (hFmonic : F.Monic)
    (hsplit : (F.map ((algebraMap K L).comp V.subtype)).Splits) :
    (F.map (valuationSubringMapOfHasExtension V W hW)).Splits := by
  let ιVW : V →+* W := valuationSubringMapOfHasExtension V W hW
  let FW : Polynomial W := F.map ιVW
  have hmap : FW.map W.subtype =
      F.map ((algebraMap K L).comp V.subtype) := by
    ext i
    simp only [FW, Polynomial.coeff_map, Function.comp_apply,
      RingHom.coe_comp, ιVW]
    rfl
  have hsplit_map : (FW.map W.subtype).Splits := by
    rw [hmap]
    exact hsplit
  apply Polynomial.Splits.of_splits_map_of_injective W.subtype_injective hsplit_map
  intro α hα
  have hαroot : (F.map ((algebraMap K L).comp V.subtype)).eval α = 0 := by
    rw [← hmap]
    exact (Polynomial.mem_roots
      ((Polynomial.map_ne_zero_iff W.subtype_injective).2
        (hFmonic.map ιVW).ne_zero)).1 hα
  have hαint : IsIntegral V α := by
    refine ⟨F, hFmonic, ?_⟩
    have hVL : (algebraMap V L) =
        (algebraMap K L).comp V.subtype := by
      ext x
      rfl
    rw [hVL]
    rw [Polynomial.eval_map] at hαroot
    exact hαroot
  have hαmem : α ∈ W := by
    have hαint' : IsIntegral V.valuation.valuationSubring α := by
      rw [ValuationSubring.valuationSubring_valuation]
      exact hαint
    have hz : α ∈ W.valuation.valuationSubring :=
      ValuationTheory.DiscreteValuationField.Valuation.integralClosure_mem_valuationSubring_of_hasExtension
        (L := L) V.valuation W.valuation ⟨α, hαint'⟩
    simpa [ValuationSubring.valuationSubring_valuation] using hz
  exact ⟨⟨α, hαmem⟩, rfl⟩

theorem monic_eq_prod_monic_irreducible_map_factors
    {K : Type*} [Field K] (V : ValuationSubring K)
    (f : Polynomial V) (hf : f.Monic) :
    ∃ factors : Multiset (Polynomial V),
      (∀ Q ∈ factors, Q.Monic ∧ Irreducible (Q.map V.subtype)) ∧
        factors.prod = f := by
  classical
  let fk : Polynomial K := f.map V.subtype
  let S : Multiset (Polynomial K) := normalizedFactors fk
  have hfk : fk.Monic := hf.map V.subtype
  have hlift : ∀ q : Polynomial K, q ∈ S →
      ∃ Q : Polynomial V, Q.Monic ∧ Q.map V.subtype = q := by
    intro q hq
    have hqdata := (Polynomial.mem_normalizedFactors_iff hfk.ne_zero).1 hq
    obtain ⟨Q, hQ⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd
      (K := K) hf hqdata.2.2
    have hAlgebraMap : algebraMap V K = V.subtype := by
      ext x
      exact V.algebraMap_apply x
    have hQmap : Q.map V.subtype = q := by
      simpa [hAlgebraMap, hqdata.2.1] using hQ
    have hQmonic : Q.Monic := by
      apply (V.subtype_injective.monic_map_iff).2
      rw [hQmap]
      exact hqdata.2.1
    exact ⟨Q, hQmonic, hQmap⟩
  choose lift hlift_monic hlift_map using hlift
  let factors : Multiset (Polynomial V) :=
    S.attach.map (fun q => lift q.1 q.2)
  have hfactors : ∀ Q ∈ factors,
      Q.Monic ∧ Irreducible (Q.map V.subtype) := by
    intro Q hQ
    rcases Multiset.mem_map.mp hQ with ⟨q, hq, rfl⟩
    have hqmem : q.1 ∈ S := q.2
    refine ⟨hlift_monic q.1 hqmem, ?_⟩
    rw [hlift_map q.1 hqmem]
    exact (Polynomial.mem_normalizedFactors_iff hfk.ne_zero).1 hqmem |>.1
  have hmapFactors : factors.map (Polynomial.map V.subtype) = S := by
    simp [factors, hlift_map]
  have hSprod : S.prod = fk := by
    have hprod := Polynomial.leadingCoeff_mul_prod_normalizedFactors fk
    simpa [S, hfk.leadingCoeff] using hprod
  refine ⟨factors, hfactors, ?_⟩
  apply Polynomial.map_injective V.subtype V.subtype_injective
  rw [Polynomial.map_multiset_prod, hmapFactors, hSprod]

theorem residueFieldMapOfHasExtension_residue
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation) (x : V) :
    residueFieldMapOfHasExtension V W hW (IsLocalRing.residue V x) =
      IsLocalRing.residue W (valuationSubringMapOfHasExtension V W hW x) := by
  let : IsLocalHom (valuationSubringMapOfHasExtension V W hW) :=
    valuationSubringMapOfHasExtension_isLocalHom V W hW
  exact IsLocalRing.ResidueField.map_residue
    (valuationSubringMapOfHasExtension V W hW) x

theorem monic_reduction_splits_in_extension_residueField
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    [hW : V.valuation.HasExtension W.valuation]
    (F : Polynomial V) (hFmonic : F.Monic)
    (hsplit : (F.map ((algebraMap K L).comp V.subtype)).Splits) :
    ((F.map (IsLocalRing.residue V)).map
      (residueFieldMapOfHasExtension V W hW)).Splits := by
  have hsplitW :
      (F.map (valuationSubringMapOfHasExtension V W hW)).Splits :=
    monic_splits_in_extension_valuationSubring V W F hFmonic hsplit
  have hsplitResidue := hsplitW.map (IsLocalRing.residue W)
  have hpoly :
      (F.map (IsLocalRing.residue V)).map
          (residueFieldMapOfHasExtension V W hW) =
        (F.map (valuationSubringMapOfHasExtension V W hW)).map
          (IsLocalRing.residue W) := by
    ext i
    simp only [Polynomial.coeff_map]
    exact residueFieldMapOfHasExtension_residue V W hW (F.coeff i)
  rw [hpoly]
  exact hsplitResidue

theorem residues_of_irreducible_roots_are_conjugate
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation)
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (F : Polynomial V)
    (hirr : Irreducible (F.map V.subtype))
    {a b : W}
    (ha : (F.map (valuationSubringMapOfHasExtension V W hW)).eval a = 0)
    (hb : (F.map (valuationSubringMapOfHasExtension V W hW)).eval b = 0) :
    ∃ σ : L ≃ₐ[K] L,
      residueFieldEquivOfUniqueExtension V W hW huniq σ
          (IsLocalRing.residue W b) =
        IsLocalRing.residue W a := by
  let p : Polynomial K := F.map V.subtype
  let ιVW : V →+* W := valuationSubringMapOfHasExtension V W hW
  have hmap :
      (F.map ιVW).map W.subtype =
        p.map (algebraMap K L) := by
    ext i
    simp only [Polynomial.coeff_map, p, ιVW]
    rfl
  have haL : (p.map (algebraMap K L)).eval (a : L) = 0 := by
    rw [← hmap]
    rw [Polynomial.eval_map]
    change Polynomial.eval₂ W.subtype (W.subtype a) (F.map ιVW) = 0
    rw [Polynomial.eval₂_hom]
    exact congrArg W.subtype ha
  have hbL : (p.map (algebraMap K L)).eval (b : L) = 0 := by
    rw [← hmap]
    rw [Polynomial.eval_map]
    change Polynomial.eval₂ W.subtype (W.subtype b) (F.map ιVW) = 0
    rw [Polynomial.eval₂_hom]
    exact congrArg W.subtype hb
  have haeval : (aeval (a : L)) p = 0 := by
    simpa [aeval_def, Polynomial.eval_map] using haL
  have hbeval : (aeval (b : L)) p = 0 := by
    simpa [aeval_def, Polynomial.eval_map] using hbL
  have hmin : minpoly K (a : L) = minpoly K (b : L) := by
    rw [← minpoly.eq_of_irreducible hirr haeval,
      ← minpoly.eq_of_irreducible hirr hbeval]
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit L).1 hmin
  refine ⟨σ, ?_⟩
  rw [residueFieldEquivOfUniqueExtension_residue]
  congr 1
  ext
  exact hσ

theorem irreducible_monic_reduction_coprime_factor_degree_zero
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    [hW : V.valuation.HasExtension W.valuation]
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (F : Polynomial V) (hFmonic : F.Monic)
    (hirr : Irreducible (F.map V.subtype))
    [IsSplittingField K L (F.map V.subtype)]
    (gbar hbar : Polynomial (IsLocalRing.ResidueField V))
    (hfactor : F.map (IsLocalRing.residue V) = gbar * hbar)
    (hcoprime : IsCoprime gbar hbar) :
    gbar.natDegree = 0 ∨ hbar.natDegree = 0 := by
  let : Normal K L := Normal.of_isSplittingField (F.map V.subtype)
  by_contra hdegrees
  push Not at hdegrees
  have hgpos : 0 < gbar.natDegree := Nat.pos_of_ne_zero hdegrees.1
  have hhpos : 0 < hbar.natDegree := Nat.pos_of_ne_zero hdegrees.2
  let k := IsLocalRing.ResidueField V
  let l := IsLocalRing.ResidueField W
  let φ : k →+* l := residueFieldMapOfHasExtension V W hW
  let Fbar : Polynomial k := F.map (IsLocalRing.residue V)
  let FW : Polynomial W := F.map (valuationSubringMapOfHasExtension V W hW)
  have hsplitL :
      (F.map ((algebraMap K L).comp V.subtype)).Splits := by
    have hs := IsSplittingField.splits L (F.map V.subtype)
    simpa [Polynomial.map_map] using hs
  have hsplitW : FW.Splits := by
    exact monic_splits_in_extension_valuationSubring V W F hFmonic hsplitL
  have hpolyResidue :
      Fbar.map φ = FW.map (IsLocalRing.residue W) := by
    ext i
    simp only [Fbar, FW, Polynomial.coeff_map, φ]
    exact residueFieldMapOfHasExtension_residue V W hW (F.coeff i)
  have hsplitBar : (Fbar.map φ).Splits := by
    rw [hpolyResidue]
    exact hsplitW.map (IsLocalRing.residue W)
  have hFbar0 : Fbar.map φ ≠ 0 :=
    (hFmonic.map (IsLocalRing.residue V)).map φ |>.ne_zero
  have hfactorMap : Fbar.map φ = gbar.map φ * hbar.map φ := by
    rw [← Polynomial.map_mul, ← hfactor]
  have hgSplit : (gbar.map φ).Splits :=
    hsplitBar.of_dvd hFbar0 (by
      rw [hfactorMap]
      exact dvd_mul_right _ _)
  have hhSplit : (hbar.map φ).Splits :=
    hsplitBar.of_dvd hFbar0 (by
      rw [hfactorMap]
      exact dvd_mul_left _ _)
  have hgRootsNe : (gbar.map φ).roots ≠ 0 := by
    intro hz
    have hc := hgSplit.natDegree_eq_card_roots
    rw [hz] at hc
    have : gbar.natDegree = 0 := by
      simpa [Polynomial.natDegree_map] using hc
    exact hdegrees.1 this
  have hhRootsNe : (hbar.map φ).roots ≠ 0 := by
    intro hz
    have hc := hhSplit.natDegree_eq_card_roots
    rw [hz] at hc
    have : hbar.natDegree = 0 := by
      simpa [Polynomial.natDegree_map] using hc
    exact hdegrees.2 this
  obtain ⟨γ, hγg⟩ := Multiset.exists_mem_of_ne_zero hgRootsNe
  obtain ⟨δ, hδh⟩ := Multiset.exists_mem_of_ne_zero hhRootsNe
  have hprod0 : gbar.map φ * hbar.map φ ≠ 0 := by
    rw [← hfactorMap]
    exact hFbar0
  have hg0 : gbar.map φ ≠ 0 := left_ne_zero_of_mul hprod0
  have hh0 : hbar.map φ ≠ 0 := right_ne_zero_of_mul hprod0
  have hγF : γ ∈ (Fbar.map φ).roots := by
    rw [hfactorMap, Polynomial.roots_mul hprod0]
    simp [hγg]
  have hδF : δ ∈ (Fbar.map φ).roots := by
    rw [hfactorMap, Polynomial.roots_mul hprod0]
    simp [hδh]
  have hγFW : γ ∈ (FW.map (IsLocalRing.residue W)).roots := by
    rwa [← hpolyResidue]
  have hδFW : δ ∈ (FW.map (IsLocalRing.residue W)).roots := by
    rwa [← hpolyResidue]
  have hrootsMap :
      FW.roots.map (IsLocalRing.residue W) =
        (FW.map (IsLocalRing.residue W)).roots :=
    (hFmonic.map (valuationSubringMapOfHasExtension V W hW)).roots_map_of_card_eq_natDegree
      (IsLocalRing.residue W) hsplitW.natDegree_eq_card_roots.symm
  rw [← hrootsMap] at hγFW hδFW
  obtain ⟨a, haRoot, haResidue⟩ := Multiset.mem_map.mp hγFW
  obtain ⟨b, hbRoot, hbResidue⟩ := Multiset.mem_map.mp hδFW
  have haEval : FW.eval a = 0 :=
    (Polynomial.mem_roots (hFmonic.map
      (valuationSubringMapOfHasExtension V W hW)).ne_zero).1 haRoot
  have hbEval : FW.eval b = 0 :=
    (Polynomial.mem_roots (hFmonic.map
      (valuationSubringMapOfHasExtension V W hW)).ne_zero).1 hbRoot
  obtain ⟨σ, hσres⟩ :=
    residues_of_irreducible_roots_are_conjugate V W hW huniq F hirr hbEval haEval
  let τ : l ≃+* l := residueFieldEquivOfUniqueExtension V W hW huniq σ
  have hτγδ : τ γ = δ := by
    dsimp [τ]
    rw [← haResidue, ← hbResidue]
    exact hσres
  have hτcoeff : (gbar.map φ).map τ.toRingHom = gbar.map φ := by
    ext i
    simp only [Polynomial.coeff_map, φ, τ]
    exact residueFieldEquivOfUniqueExtension_algebraMap
      V W huniq σ (gbar.coeff i)
  have hγeval : (gbar.map φ).eval γ = 0 :=
    (Polynomial.mem_roots hg0).1 hγg
  have hδg : (gbar.map φ).eval δ = 0 := by
    calc
      (gbar.map φ).eval δ = (gbar.map φ).eval (τ γ) := by rw [hτγδ]
      _ = ((gbar.map φ).map τ.toRingHom).eval (τ γ) := by rw [hτcoeff]
      _ = τ ((gbar.map φ).eval γ) := by
        change ((gbar.map φ).map τ.toRingHom).eval (τ.toRingHom γ) = _
        exact Polynomial.eval_map_apply (p := gbar.map φ) (f := τ.toRingHom) γ
      _ = 0 := by rw [hγeval, map_zero]
  have hδeval : (hbar.map φ).eval δ = 0 :=
    (Polynomial.mem_roots hh0).1 hδh
  have hcoprimeMap : IsCoprime (gbar.map φ) (hbar.map φ) := by
    simpa using hcoprime.map (Polynomial.mapRingHom φ)
  rcases hcoprimeMap with ⟨A, B, hbez⟩
  have hbezEval := congrArg (Polynomial.eval δ) hbez
  simp [hδg, hδeval] at hbezEval

theorem irreducible_monic_reduction_dvd_left_or_right_of_coprime
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    [hW : V.valuation.HasExtension W.valuation]
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (Q : Polynomial V) (hQmonic : Q.Monic)
    (hQirr : Irreducible (Q.map V.subtype))
    [IsSplittingField K L (Q.map V.subtype)]
    (gbar hbar : Polynomial (IsLocalRing.ResidueField V))
    (hcoprime : IsCoprime gbar hbar)
    (hQdvd : Q.map (IsLocalRing.residue V) ∣ gbar * hbar) :
    Q.map (IsLocalRing.residue V) ∣ gbar ∨
      Q.map (IsLocalRing.residue V) ∣ hbar := by
  obtain ⟨q₁, q₂, hq₁g, hq₂h, hQfactor⟩ :=
    exists_dvd_and_dvd_of_dvd_mul hQdvd
  have hqcoprime : IsCoprime q₁ q₂ := by
    rcases hcoprime with ⟨A, B, hbez⟩
    obtain ⟨g', hg'⟩ := hq₁g
    obtain ⟨h', hh'⟩ := hq₂h
    refine ⟨A * g', B * h', ?_⟩
    calc
      (A * g') * q₁ + (B * h') * q₂ =
          A * (q₁ * g') + B * (q₂ * h') := by ring
      _ = A * gbar + B * hbar := by rw [← hg', ← hh']
      _ = 1 := hbez
  have hdegrees :=
    irreducible_monic_reduction_coprime_factor_degree_zero
      V W huniq Q hQmonic hQirr q₁ q₂ hQfactor hqcoprime
  have hQbar0 : Q.map (IsLocalRing.residue V) ≠ 0 :=
    (hQmonic.map (IsLocalRing.residue V)).ne_zero
  have hqprod0 : q₁ * q₂ ≠ 0 := by
    rw [← hQfactor]
    exact hQbar0
  have hq₁0 : q₁ ≠ 0 := left_ne_zero_of_mul hqprod0
  have hq₂0 : q₂ ≠ 0 := right_ne_zero_of_mul hqprod0
  rcases hdegrees with hq₁deg | hq₂deg
  · right
    have hq₁unit : IsUnit q₁ := by
      rw [Polynomial.isUnit_iff_degree_eq_zero,
        Polynomial.degree_eq_natDegree hq₁0, hq₁deg]
      rfl
    have hassoc : Associated (q₁ * q₂) q₂ := by
      exact associated_unit_mul_left q₂ q₁ hq₁unit
    rw [hQfactor]
    exact hassoc.dvd_iff_dvd_left.mpr hq₂h
  · left
    have hq₂unit : IsUnit q₂ := by
      rw [Polynomial.isUnit_iff_degree_eq_zero,
        Polynomial.degree_eq_natDegree hq₂0, hq₂deg]
      rfl
    have hassoc : Associated (q₁ * q₂) q₁ := by
      exact associated_mul_unit_left q₁ q₂ hq₂unit
    rw [hQfactor]
    exact hassoc.dvd_iff_dvd_left.mpr hq₁g

theorem partition_monic_irreducible_factors_along_coprime_reduction
    {K : Type u} [Field K] (V : ValuationSubring K)
    (hunique : ∀ (E : Type u) [Field E] [Algebra K E]
      [Algebra.IsAlgebraic K E],
        ∃! W : ValuationSubring E,
          V.valuation.HasExtension W.valuation)
    (factors : Multiset (Polynomial V))
    (hfactors : ∀ Q ∈ factors,
      Q.Monic ∧ Irreducible (Q.map V.subtype))
    (gbar hbar : Polynomial (IsLocalRing.ResidueField V))
    (hgmonic : gbar.Monic) (hhmonic : hbar.Monic)
    (hproduct :
      (factors.map (fun Q => Q.map (IsLocalRing.residue V))).prod =
        gbar * hbar)
    (hcoprime : IsCoprime gbar hbar) :
    ∃ G H : Polynomial V,
      G.Monic ∧ H.Monic ∧ factors.prod = G * H ∧
        G.map (IsLocalRing.residue V) = gbar ∧
          H.map (IsLocalRing.residue V) = hbar := by
  classical
  induction factors using Multiset.induction_on generalizing gbar hbar with
  | empty =>
      have hgh : gbar * hbar = 1 := by simpa using hproduct.symm
      have hgunit : IsUnit gbar :=
        isUnit_iff_exists_inv'.2 ⟨hbar, by simpa [mul_comm] using hgh⟩
      have hhunit : IsUnit hbar :=
        isUnit_iff_exists_inv'.2 ⟨gbar, hgh⟩
      have hg : gbar = 1 := hgmonic.isUnit_iff.1 hgunit
      have hh : hbar = 1 := hhmonic.isUnit_iff.1 hhunit
      subst gbar
      subst hbar
      exact ⟨1, 1, Polynomial.monic_one, Polynomial.monic_one, by simp, by simp, by simp⟩
  | cons Q factors ih =>
      have hQdata : Q.Monic ∧ Irreducible (Q.map V.subtype) :=
        hfactors Q (by simp)
      have htail : ∀ R ∈ factors,
          R.Monic ∧ Irreducible (R.map V.subtype) := by
        intro R hR
        exact hfactors R (by simp [hR])
      let qbar : Polynomial (IsLocalRing.ResidueField V) :=
        Q.map (IsLocalRing.residue V)
      have hQbarMonic : qbar.Monic := hQdata.1.map (IsLocalRing.residue V)
      have hproduct' :
          qbar * (factors.map
            (fun R => R.map (IsLocalRing.residue V))).prod = gbar * hbar := by
        simpa [qbar] using hproduct
      have hQdvd : qbar ∣ gbar * hbar := by
        rw [← hproduct']
        exact dvd_mul_right _ _
      let E : Type u := (Q.map V.subtype).SplittingField
      obtain ⟨W, hW, hWuniq⟩ := hunique E
      let : V.valuation.HasExtension W.valuation := hW
      have hside : qbar ∣ gbar ∨ qbar ∣ hbar :=
        irreducible_monic_reduction_dvd_left_or_right_of_coprime
          V W hWuniq Q hQdata.1 hQdata.2 gbar hbar hcoprime hQdvd
      rcases hside with hQg | hQh
      · obtain ⟨g', hg'⟩ := hQg
        have hg'monic : g'.Monic := by
          apply hQbarMonic.of_mul_monic_left
          rw [← hg']
          exact hgmonic
        have hg'coprime : IsCoprime g' hbar := by
          rcases hcoprime with ⟨A, B, hbez⟩
          refine ⟨A * qbar, B, ?_⟩
          calc
            (A * qbar) * g' + B * hbar =
                A * (qbar * g') + B * hbar := by ring
            _ = A * gbar + B * hbar := by rw [← hg']
            _ = 1 := hbez
        have hrest :
            (factors.map
              (fun R => R.map (IsLocalRing.residue V))).prod =
              g' * hbar := by
          apply mul_left_cancel₀ hQbarMonic.ne_zero
          calc
            qbar * (factors.map
                (fun R => R.map (IsLocalRing.residue V))).prod =
                gbar * hbar := hproduct'
            _ = (qbar * g') * hbar := by rw [← hg']
            _ = qbar * (g' * hbar) := by ring
        obtain ⟨G, H, hGmonic, hHmonic, hfactorGH, hGbar, hHbar⟩ :=
          ih htail g' hbar hg'monic hhmonic hrest hg'coprime
        refine ⟨Q * G, H, hQdata.1.mul hGmonic, hHmonic, ?_, ?_, hHbar⟩
        · simp only [Multiset.prod_cons, hfactorGH]
          ring
        · rw [Polynomial.map_mul, hGbar]
          exact hg'.symm
      · obtain ⟨h', hh'⟩ := hQh
        have hh'monic : h'.Monic := by
          apply hQbarMonic.of_mul_monic_left
          rw [← hh']
          exact hhmonic
        have hh'coprime : IsCoprime gbar h' := by
          rcases hcoprime with ⟨A, B, hbez⟩
          refine ⟨A, B * qbar, ?_⟩
          calc
            A * gbar + (B * qbar) * h' =
                A * gbar + B * (qbar * h') := by ring
            _ = A * gbar + B * hbar := by rw [← hh']
            _ = 1 := hbez
        have hrest :
            (factors.map
              (fun R => R.map (IsLocalRing.residue V))).prod =
              gbar * h' := by
          apply mul_left_cancel₀ hQbarMonic.ne_zero
          calc
            qbar * (factors.map
                (fun R => R.map (IsLocalRing.residue V))).prod =
                gbar * hbar := hproduct'
            _ = gbar * (qbar * h') := by rw [← hh']
            _ = qbar * (gbar * h') := by ring
        obtain ⟨G, H, hGmonic, hHmonic, hfactorGH, hGbar, hHbar⟩ :=
          ih htail gbar h' hgmonic hh'monic hrest hh'coprime
        refine ⟨G, Q * H, hGmonic, hQdata.1.mul hHmonic, ?_, hGbar, ?_⟩
        · simp only [Multiset.prod_cons, hfactorGH]
          ring
        · rw [Polynomial.map_mul, hHbar]
          exact hh'.symm

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.UniqueValuationSubring
section
noncomputable section

universe u v w

namespace DiscreteValuationField

open ValuationTheory.DiscreteValuationField.Valuation

namespace Valuation

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

theorem normFormula_extension_valuationSubring_eq_integralClosure_of_mem_or_inv
    (V : ValuationSubring K)
    (hval :
      ∀ z : L,
        z ∈
            (integralClosure V.valuation.valuationSubring L).toSubring ∨
          z⁻¹ ∈
            (integralClosure V.valuation.valuationSubring L).toSubring)
    {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]
    (wL : Valuation L Γ) [V.valuation.HasExtension wL] :
    wL.valuationSubring =
      integralClosureValuationSubringOfMemOrInv
        (L := L) V.valuation hval := by
  let B : ValuationSubring L :=
    integralClosureValuationSubringOfMemOrInv
      (L := L) V.valuation hval
  change wL.valuationSubring = B
  let : V.valuation.HasExtension B.valuation :=
    integralClosureValuationSubringOfMemOrInv_hasExtension
      (L := L) V.valuation hval
  have hBW : B ≤ wL.valuationSubring :=
    integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
      (L := L) V.valuation wL hval
  let i : V.valuation.valuationSubring →+* B :=
    { toFun := fun a =>
        ⟨algebraMap K L (a : K),
          (integralClosureValuationSubringOfMemOrInv_pullback
            (L := L) V.valuation hval (a : K)).2 a.2⟩
      map_zero' := by ext; simp
      map_one' := by ext; simp
      map_add' := by intro a b; ext; simp
      map_mul' := by intro a b; ext; simp }
  let : Algebra V.valuation.valuationSubring B := i.toAlgebra
  let : IsScalarTower V.valuation.valuationSubring B L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let P : Ideal B :=
    ValuationSubring.idealOfLE B wL.valuationSubring hBW
  have hPcomap :
      P.comap i =
        IsLocalRing.maximalIdeal V.valuation.valuationSubring := by
    apply Ideal.ext
    intro a
    rw [Ideal.mem_comap]
    change
      B.inclusion wL.valuationSubring hBW (i a) ∈
          IsLocalRing.maximalIdeal wL.valuationSubring ↔
        a ∈ IsLocalRing.maximalIdeal V.valuation.valuationSubring
    rw [Valuation.mem_maximalIdeal_iff (v := wL)]
    rw [Valuation.mem_maximalIdeal_iff (v := V.valuation)]
    have hcoe :
        ((B.inclusion wL.valuationSubring hBW (i a) :
          wL.valuationSubring) : L) = algebraMap K L (a : K) := by
      rfl
    rw [hcoe]
    exact
      Valuation.HasExtension.val_map_lt_one_iff
        V.valuation wL (a : K)
  have hBClosure :
      IsIntegralClosure B V.valuation.valuationSubring L := by
    simpa [B] using
      (integralClosureValuationSubringOfMemOrInv_isIntegralClosure
        (L := L) V.valuation hval)
  let : IsIntegralClosure B V.valuation.valuationSubring L := hBClosure
  have hBIntegral :
      Algebra.IsIntegral V.valuation.valuationSubring B :=
    IsIntegralClosure.isIntegral_algebra V.valuation.valuationSubring L
  let : Algebra.IsIntegral V.valuation.valuationSubring B := hBIntegral
  have hPmax : P.IsMaximal := by
    have hcomapMax :
        (P.comap (algebraMap V.valuation.valuationSubring B)).IsMaximal := by
      change (P.comap i).IsMaximal
      rw [hPcomap]
      exact
        IsLocalRing.maximalIdeal.isMaximal
          V.valuation.valuationSubring
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap i
      (fun x => Algebra.IsIntegral.isIntegral x) P hcomapMax
  have hP :
      ValuationSubring.idealOfLE B wL.valuationSubring hBW =
        IsLocalRing.maximalIdeal B :=
    IsLocalRing.eq_maximalIdeal hPmax
  exact
    valuationSubring_eq_of_le_of_idealOfLE_eq_maximalIdeal
      B wL.valuationSubring hBW hP

end Valuation
end DiscreteValuationField

end
end


-- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.ClassFieldAxiom
section
namespace ClassFormation

open CyclicCohomology

noncomputable section

open CategoryTheory

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

structure ClassFieldAxiomCohomologyData (A : Rep ℤ G)
    (K : FiniteAbstractField G) (E : FiniteCyclicSubextension K) : Prop where

  finiteTateHZero : Finite (tateCohomology (E.fixedRepresentation A) 0)

  finiteTateHMinusOne :
    Finite (tateCohomology (E.fixedRepresentation A) (-1))

  tateHZero_card :
    Nat.card (tateCohomology (E.fixedRepresentation A) 0) =
      (E.toFiniteAbstractExtension.degree : ℕ)

  tateHMinusOne_card :
    Nat.card (tateCohomology (E.fixedRepresentation A) (-1)) = 1

def SatisfiesClassFieldAxiom (A : Rep ℤ G) : Prop :=
  ∀ (K : FiniteAbstractField G) (E : FiniteCyclicSubextension K),
    ClassFieldAxiomCohomologyData A K E

namespace SatisfiesClassFieldAxiom

variable {A : Rep ℤ G}

theorem tateHZero_card
    (hcf : SatisfiesClassFieldAxiom A)
    (K : FiniteAbstractField G) (E : FiniteCyclicSubextension K) :
    Nat.card (tateCohomology (E.fixedRepresentation A) 0) =
      (E.toFiniteAbstractExtension.degree : ℕ) :=
  (hcf K E).tateHZero_card

theorem tateHMinusOne_card
    (hcf : SatisfiesClassFieldAxiom A)
    (K : FiniteAbstractField G) (E : FiniteCyclicSubextension K) :
    Nat.card (tateCohomology (E.fixedRepresentation A) (-1)) = 1 :=
  (hcf K E).tateHMinusOne_card

theorem tateHMinusOne_isZero
    (hcf : SatisfiesClassFieldAxiom A)
    (K : FiniteAbstractField G) (E : FiniteCyclicSubextension K) :
    Limits.IsZero (tateCohomology (E.fixedRepresentation A) (-1)) := by
  let H := tateCohomology (E.fixedRepresentation A) (-1)
  let : Finite H := (hcf K E).finiteTateHMinusOne
  have hcard : Nat.card H = 1 := by
    simpa [H] using hcf.tateHMinusOne_card K E
  let : Subsingleton H := (Nat.card_eq_one_iff_unique.mp hcard).1
  exact ModuleCat.isZero_of_subsingleton H

end SatisfiesClassFieldAxiom

end
end ClassFormation
end


-- GaloisCohomology.Cyclic.TateH0.Main
section
namespace CyclicCohomology

open LocalFieldTheory

noncomputable section

def H0TateUnitsIsoNormQuotient (K L : Type)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    CategoryTheory.Iso (tateCohomology (Rep.ofAlgebraAutOnUnits K L) 0)
      (ModuleCat.of Int (Additive (NormQuotient K L))) := by
  letI := AlgEquiv.fintype K L
  let eInv :
      (unitsInvariantSubmodule K L ⧸ unitsTateH0NormSubmodule K L) ≃ₗ[Int]
        (Additive Kˣ ⧸ (additiveNormSubgroup K L).toIntSubmodule) :=
    Submodule.Quotient.equiv
      (unitsTateH0NormSubmodule K L)
      ((additiveNormSubgroup K L).toIntSubmodule)
      (invariantsUnitsEquivBaseUnits K L)
      (invariantsUnitsEquivBaseUnits_map_tateNormSubmodule K L)
  let eNorm :
      (Additive Kˣ ⧸ (additiveNormSubgroup K L).toIntSubmodule) ≃+
        Additive (NormQuotient K L) :=
    (QuotientAddGroup.quotientAddEquivOfEq
        (additiveNormSubgroup_eq_ker_quotient_map K L)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective
        (MonoidHom.toAdditive (normClass K L)) (by
          change Function.Surjective
            (QuotientGroup.mk' (localNormSubgroup K L))
          exact QuotientGroup.mk'_surjective _))
  exact tateUnitsH0IsoInvariantsQuotient K L ≪≫
    eInv.toModuleIso ≪≫ eNorm.toIntLinearEquiv.toModuleIso

end
end CyclicCohomology
end


-- ValuedFieldTheory.Ramification.ProfiniteInvariant
section
namespace RamificationTheory

noncomputable section

open scoped Pointwise

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
variable {G : Type*} [Group G] [MulSemiringAction G B] [SMulCommClass G A B]
variable [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G]
variable [IsTopologicalGroup G] [TopologicalSpace B] [DiscreteTopology B]
variable [ContinuousSMul G B] [Algebra.IsInvariant A B G]

namespace Ideal.Quotient

noncomputable local instance instanceProfiniteInvariant1Field :
    CatalanProofSupport.instanceType (@Ideal.Quotient.field) := @Ideal.Quotient.field


include G

theorem normal_of_profinite
    (P : Ideal A) (Q : Ideal B) [P.IsMaximal] [Q.IsMaximal] [Q.LiesOver P] :
    Normal (A ⧸ P) (B ⧸ Q) := by
  cases subsingleton_or_nontrivial B
  · cases ‹Q.IsMaximal›.ne_top (Subsingleton.elim _ _)
  have hIntegral : Algebra.IsIntegral A B :=
    Algebra.IsInvariant.isIntegral_of_profinite (G := G)
  constructor
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨N, hN⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (stabilizer_isOpen G x) (MulAction.mem_stabilizer_iff.mpr (one_smul G x))
  let B' := FixedPoints.subalgebra A B N.1.1
  let x' : B' := ⟨x, fun g ↦ hN g.2⟩
  let j : B' →ₐ[A] B := B'.val
  have hjx : j x' = x := rfl
  let : Algebra.IsInvariant A B' (G ⧸ N.1.1) := inferInstance
  cases nonempty_fintype (G ⧸ N.1.1)
  obtain ⟨p, hp, _hdegree, hpmonic⟩ :=
    Polynomial.lifts_and_degree_eq_and_monic
      (Algebra.IsInvariant.charpoly_mem_lifts A B' (G ⧸ N.1.1) x')
      (MulSemiringAction.monic_charpoly (G ⧸ N.1.1) x')
  let qB : B →+* B ⧸ Q := Ideal.Quotient.mk Q
  let qB' : B' →+* B ⧸ Q := qB.comp j.toRingHom
  have hroot : Polynomial.aeval (Ideal.Quotient.mk Q x)
      (p.map (algebraMap A (A ⧸ P))) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    have hmap :
        (p.map (algebraMap A B')).map qB' =
          p.map ((algebraMap (A ⧸ P) (B ⧸ Q)).comp
            (Ideal.Quotient.mk P)) := by
      rw [Polynomial.map_map]
      apply congrArg (fun f : A →+* B ⧸ Q ↦ p.map f)
      ext a
      rfl
    calc
      Polynomial.eval (Ideal.Quotient.mk Q x)
          ((p.map (algebraMap A (A ⧸ P))).map
            (algebraMap (A ⧸ P) (B ⧸ Q))) =
          Polynomial.eval (Ideal.Quotient.mk Q x)
            ((p.map (algebraMap A B')).map qB') := by
        rw [hmap, Polynomial.map_map, Ideal.Quotient.algebraMap_eq]
      _ = 0 := by
        rw [hp, show Ideal.Quotient.mk Q x = qB' x' from rfl,
          Polynomial.eval_map_apply, MulSemiringAction.eval_charpoly, map_zero]
  have hdiv := minpoly.dvd (A ⧸ P) (Ideal.Quotient.mk Q x)
    (p := p.map (algebraMap A (A ⧸ P))) hroot
  refine Polynomial.Splits.of_dvd ?_ ?_ ((Polynomial.map_dvd_map' _).mpr hdiv)
  · rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
      IsScalarTower.algebraMap_eq A B', ← Polynomial.map_map, hp,
      MulSemiringAction.charpoly_eq, Polynomial.map_prod]
    exact Polynomial.Splits.prod
      (fun _ _ ↦ (Polynomial.Splits.X_sub_C _).map _)
  · exact ((hpmonic.map _).map _).ne_zero

end Ideal.Quotient

end

end RamificationTheory
end


-- ClassFieldTheory.LubinTate.FormalModule.LinearTerm
section
noncomputable section

namespace LubinTate
namespace SameUniformizer

variable {R : Type*} [CommRing R]
variable {σ : Type*} [Fintype σ]

noncomputable def linearForm (L : σ → R) : MvPowerSeries σ R :=
  ∑ i, MvPowerSeries.C (L i) * MvPowerSeries.X i

@[simp]
theorem constantCoeff_linearForm (L : σ → R) :
    MvPowerSeries.constantCoeff (linearForm L) = 0 := by
  simp [linearForm]

def HasLinearTerm (H : MvPowerSeries σ R) (L : σ → R) : Prop :=
  (2 : ℕ∞) ≤ (H - linearForm L).order

namespace HasLinearTerm

variable {H : MvPowerSeries σ R} {L : σ → R}

theorem constantCoeff_eq_zero (h : HasLinearTerm H L) :
    MvPowerSeries.constantCoeff H = 0 := by
  have horder : (1 : ℕ∞) ≤ (H - linearForm L).order :=
    (by norm_num : (1 : ℕ∞) ≤ 2).trans h
  have hconstant :=
    MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mp horder
  simpa using hconstant

theorem hasSubst (h : HasLinearTerm H L) :
    PowerSeries.HasSubst H :=
  PowerSeries.HasSubst.of_constantCoeff_zero h.constantCoeff_eq_zero

end HasLinearTerm

end SameUniformizer
end LubinTate

end
end

