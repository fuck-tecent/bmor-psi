import Conjectures.Goldbach.Anon16Fermat7p11.Part7Arithmetic

noncomputable section
namespace F711.D0
open NumberField
open FractionalIdeal (spanSingleton spanSingleton_ne_zero_iff spanSingleton_eq_spanSingleton isPrincipal_iff)
open scoped nonZeroDivisors

abbrev SC (A : Type) [CommGroup A] := A ⧸ (powMonoidHom 2 : A →* A).range

def push {A B : Type} [CommGroup A] [CommGroup B] (f : A →* B) : SC A →* SC B :=
  QuotientGroup.map _ _ f (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (map_pow f x 2).symm⟩)

theorem push_mk {A B : Type} [CommGroup A] [CommGroup B] (f : A →* B) (x : A) :
    push f (↑x) = ↑(f x) := rfl

theorem trivial_iff {A : Type} [CommGroup A] (x : A) :
    (↑x : SC A) = 1 ↔ ∃ y, y^2 = x := QuotientGroup.eq_one_iff x

section
variable (E : Type) [Field E]

abbrev incl := Units.map (algebraMap (𝓞 E) E : 𝓞 E →* E)
abbrev fromUnit : USC E →* SC Eˣ := push (incl E)

theorem fromUnit_trivial (u : USC E) (hu : fromUnit E u = 1) : u = 1 := by
  induction u using QuotientGroup.induction_on with
  | _ u =>
    obtain ⟨v,hv⟩ := (trivial_iff (incl E u)).mp hu
    have hv' : (v : E)^2 = ((u : 𝓞 E) : E) := congrArg Units.val hv
    let a : 𝓞 E := ⟨v, IsIntegral.of_pow (by decide : 0 < 2) (hv' ▸ (u : 𝓞 E).prop)⟩
    have ha : a^2 = (u : 𝓞 E) := by
      apply NumberField.RingOfIntegers.ext
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_pow]
      exact hv'
    have hau : IsUnit a := (isUnit_pow_iff (by decide : (2:ℕ) ≠ 0)).mp (ha ▸ u.isUnit)
    exact (trivial_iff u).mpr ⟨hau.unit, Units.ext ha⟩

variable [NumberField E]
abbrev FI := (FractionalIdeal (𝓞 E)⁰ E)ˣ
abbrev ClTwo := {c : ClassGroup (𝓞 E) // c^2 = 1}
abbrev principal : Eˣ →* FI E := toPrincipalIdeal (𝓞 E) E

theorem principal_trivial (I : FI E) :
    ClassGroup.mk E I = 1 ↔ ∃ z : Eˣ, principal E z = I := by
  rw [ClassGroup.mk_eq_one_iff, isPrincipal_iff]
  constructor
  · rintro ⟨z,hz⟩
    have hne : z ≠ 0 := spanSingleton_ne_zero_iff.mp (hz ▸ I.ne_zero)
    exact ⟨Units.mk0 z hne, Units.ext hz.symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z, coe_toPrincipalIdeal z⟩

theorem same_ideal (x y : Eˣ) (h : principal E x = principal E y) :
    ∃ u : (𝓞 E)ˣ, incl E u * y = x := by
  have he : spanSingleton (𝓞 E)⁰ (y:E) = spanSingleton (𝓞 E)⁰ (x:E) :=
    congrArg Units.val h.symm
  obtain ⟨u,hu⟩ := spanSingleton_eq_spanSingleton.mp he
  rw [Units.smul_def, Algebra.smul_def] at hu
  exact ⟨u, Units.ext hu⟩

theorem same_half (x y : Eˣ) (I J : FI E)
    (hx : I^2 = principal E x) (hy : J^2 = principal E y)
    (h : ClassGroup.mk E I = ClassGroup.mk E J) :
    ∃ u : USC E, fromUnit E u = (↑x : SC Eˣ) / ↑y := by
  obtain ⟨z,hz⟩ := (principal_trivial E (I / J)).mp (by rw [map_div, h, div_self'])
  have hp : principal E (x/y) = principal E (z^2) := by
    rw [map_div, map_pow, hz, div_pow, hx, hy]
  obtain ⟨u, hu⟩ := same_ideal E _ _ hp
  refine ⟨↑u, ?_⟩
  change (↑(incl E u) : SC Eˣ) = _
  rw [← QuotientGroup.mk_div, ← hu, QuotientGroup.mk_mul,
    (trivial_iff (z^2)).mpr ⟨z,rfl⟩, mul_one]

end

section
variable (F E : Type) [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]

abbrev normSC : SC Eˣ →* SC Fˣ := push (Units.map (Algebra.norm F))

/-- Square classes with even valuations and square norm to the base. -/
def Global := {x : SC Eˣ // normSC F E x = 1 ∧ push (principal E) x = 1}

omit [NumberField F] in
theorem half_class (x : Global F E) :
    ∃ (z : Eˣ) (I : FI E), x.val = ↑z ∧ I^2 = principal E z ∧ (ClassGroup.mk E I)^2 = 1 := by
  obtain ⟨z,hz⟩ := QuotientGroup.mk'_surjective _ x.val
  have he : x.val = ↑z := hz.symm
  have hi := x.prop.2
  rw [he, push_mk] at hi
  obtain ⟨I,hI⟩ := (trivial_iff _).mp hi
  refine ⟨z,I,he,hI,?_⟩
  rw [← map_pow, hI]
  exact (principal_trivial E _).mpr ⟨z,rfl⟩

omit [NumberField F] [NumberField E] in
theorem norm_of_unit (u : USC E) :
    fromUnit F (unitNorm F E u) = normSC F E (fromUnit E u) := by
  induction u using QuotientGroup.induction_on with
  | _ u => rfl

omit [NumberField F] in
theorem global_embedding : Nonempty (Global F E ↪ ClTwo E × (unitNorm F E).ker) := by
  classical
  choose z I hz hI hc using half_class F E
  let c : Global F E → ClTwo E := fun x => ⟨ClassGroup.mk E (I x), hc x⟩
  have b : ∀ t : Set.range c, ∃ x, c x = t.val := fun t => t.prop
  choose a ha using b
  let idx (x : Global F E) : Set.range c := ⟨c x,x,rfl⟩
  have fiber (x : Global F E) :
      ∃ u : (unitNorm F E).ker, fromUnit E u.val = x.val / (a (idx x)).val := by
    let y := a (idx x)
    have he : c y = c x := ha (idx x)
    obtain ⟨v,hv⟩ := same_half E _ _ _ _ (hI x) (hI y) (congrArg Subtype.val he.symm)
    rw [← hz x, ← hz y] at hv
    have hv' : unitNorm F E v = 1 := by
      apply fromUnit_trivial
      rw [norm_of_unit, hv, map_div, x.prop.1, y.prop.1, div_one]
    exact ⟨⟨v,hv'⟩, hv⟩
  choose u hu using fiber
  refine ⟨⟨fun x => (c x, u x), ?_⟩⟩
  intro x y h
  obtain ⟨h₁,h₂⟩ : c x = c y ∧ u x = u y := Prod.mk.inj h
  have he := hu x
  rw [h₂, hu y, show idx x = idx y from Subtype.ext h₁] at he
  exact Subtype.ext (div_left_inj.mp he.symm)

end

local instance : Fact (Irreducible d0) := ⟨Descent.d0_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis Descent.d0_irreducible.ne_zero).finite
local instance : NumberField L := NumberField.of_module_finite K L

theorem finite_global : Finite (Global K L) := by
  have : Finite (unitNorm K L).ker := Nat.finite_of_card_ne_zero
    (by rw [relative_unit_classes]; decide)
  obtain ⟨e⟩ := global_embedding K L
  exact Finite.of_injective e e.injective

theorem global_bound : Nat.card (Global K L) ≤ Nat.card (ClTwo L) * 32768 := by
  have : Finite (unitNorm K L).ker := Nat.finite_of_card_ne_zero
    (by rw [relative_unit_classes]; decide)
  obtain ⟨e⟩ := global_embedding K L
  have h := Nat.card_le_card_of_injective e e.injective
  rwa [Nat.card_prod, relative_unit_classes] at h

/-- A complete family of distinct local obstructions exhausts the global
candidates if it has the size given by the unit and ideal bounds. -/
theorem exhaust {ι : Type} [Finite ι] (reps : ι → Global K L)
    (hinj : Function.Injective reps) (hc : Nat.card (ClTwo L) * 32768 ≤ Nat.card ι) :
    Function.Surjective reps := by
  have := finite_global
  exact ((Nat.bijective_iff_injective_and_card reps).mpr
    ⟨hinj, le_antisymm (Nat.card_le_card_of_injective _ hinj) (global_bound.trans hc)⟩).2

end F711.D0
end
