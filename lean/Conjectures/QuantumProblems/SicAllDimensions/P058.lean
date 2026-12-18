import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RingTheory.DedekindDomain.SInteger
import Conjectures.QuantumProblems.SicAllDimensions.P055
import Conjectures.QuantumProblems.SicAllDimensions.P057

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open IsDedekindDomain NumberField
open scoped NumberField
namespace SIC.IdeleGroup
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
def sUnits (S : Finset (HeightOneSpectrum (𝓞 K))) : Subgroup Lˣ :=
  (sSubgroup (L := L) S).comap (NumberField.IdeleGroup.unitEmbedding (𝓞 L) L)
omit [NumberField K] in
theorem mem_sUnits (S : Finset (HeightOneSpectrum (𝓞 K))) (x : Lˣ) :
    x ∈ sUnits (L := L) S ↔
      NumberField.IdeleGroup.unitEmbedding (𝓞 L) L x ∈ sSubgroup (L := L) S :=
  Iff.rfl
omit [NumberField K] in
theorem mem_sUnits_iff_valuation (S : Finset (HeightOneSpectrum (𝓞 K))) (x : Lˣ) :
    x ∈ sUnits (L := L) S ↔
      ∀ w : HeightOneSpectrum (𝓞 L), FinitePlace.below (K := K) w ∉ S →
        w.valuation L (x : L) = 1 := by
  rw [mem_sUnits, mem_sSubgroup]
  simp only [finiteComponent_unitEmbedding]
  exact forall_congr' fun w => imp_congr_right fun _ =>
    FinitePlace.units_map_mem_unitGroup_iff w x
omit [NumberField K] in
@[simp]
theorem pow_mem_sUnits_iff (S : Finset (HeightOneSpectrum (𝓞 K))) (x : Lˣ)
    {n : ℕ} (hn : n ≠ 0) : x ^ n ∈ sUnits (L := L) S ↔ x ∈ sUnits (L := L) S := by
  simp only [mem_sUnits_iff_valuation, Units.val_pow_eq_pow_val, map_pow,
    pow_eq_one_iff_left hn]
omit [NumberField K] in
theorem mem_sUnits_of_valuation (S : Finset (HeightOneSpectrum (𝓞 K))) (x : Lˣ)
    (h : ∀ w : HeightOneSpectrum (𝓞 L), FinitePlace.below (K := K) w ∉ S →
      w.valuation L (x : L) = 1) : x ∈ sUnits (L := L) S :=
  (mem_sUnits_iff_valuation S x).2 h
omit [NumberField K] in
theorem sUnits_valuation_eq_one (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : sUnits (L := L) S) (w : HeightOneSpectrum (𝓞 L))
    (hw : FinitePlace.below (K := K) w ∉ S) : w.valuation L (x.1 : L) = 1 :=
  (mem_sUnits_iff_valuation S x.1).1 x.2 w hw
omit [NumberField K] in
theorem sUnits_mono {S T : Finset (HeightOneSpectrum (𝓞 K))} (h : S ⊆ T) :
    sUnits (L := L) S ≤ sUnits (L := L) T :=
  Subgroup.comap_mono (sSubgroup_mono (L := L) h)
omit [NumberField K] in
theorem exists_mem_sUnits (x : Lˣ) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), x ∈ sUnits (L := L) S := by
  obtain ⟨S, hS⟩ := exists_mem_sSubgroup (K := K)
    (NumberField.IdeleGroup.unitEmbedding (𝓞 L) L x)
  exact ⟨S, (mem_sUnits S x).2 hS⟩
theorem sUnits_placesAbove (S : Finset (HeightOneSpectrum (𝓞 K))) :
    sUnits (K := L) (L := L) (FinitePlace.placesAbove (L := L) S) = sUnits (L := L) S := by
  ext x
  simp only [mem_sUnits_iff_valuation, FinitePlace.mem_placesAbove, FinitePlace.below_self]
omit [NumberField K] in
theorem smul_mem_sUnits (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L) (x : Lˣ) (hx : x ∈ sUnits (L := L) S) :
    σ • x ∈ sUnits (L := L) S := by
  apply (mem_sUnits S _).2
  rw [← smul_unitEmbedding]
  exact smul_mem_sSubgroup S σ _ ((mem_sUnits S x).1 hx)
def sUnitsSubrep (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  Representation.subgroupSubrep (sUnits (L := L) S) (smul_mem_sUnits S)
omit [NumberField K] in
@[simp]
theorem sUnitsSubrep_smul (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L) (x : (sUnitsSubrep (L := L) S).toSubmodule) :
    (((sUnitsSubrep (L := L) S).toRepresentation σ x).1.toMul) = σ • x.1.toMul :=
  rfl
omit [NumberField K] in
theorem sUnits_power_comap (S : Finset (HeightOneSpectrum (𝓞 K))) {n : ℕ} (hn : n ≠ 0) :
    ((powMonoidHom n : Lˣ →* Lˣ).range).comap (sUnits (L := L) S).subtype =
      (powMonoidHom n : sUnits (L := L) S →* sUnits (L := L) S).range := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    have hy' : y ^ n = x.val := hy
    have hyS : y ∈ sUnits (L := L) S :=
      (pow_mem_sUnits_iff S y hn).1 (hy'.symm ▸ x.property)
    exact ⟨⟨y, hyS⟩, Subtype.ext hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y.val, rfl⟩
omit [NumberField K] in
theorem sUnits_eq_setUnit (S : Finset (HeightOneSpectrum (𝓞 K))) :
    sUnits (L := L) S =
      ({w : HeightOneSpectrum (𝓞 L) | FinitePlace.below (K := K) w ∈ S} :
        Set (HeightOneSpectrum (𝓞 L))).unit L := by
  apply Subgroup.ext
  intro x
  exact mem_sUnits_iff_valuation S x
omit [NumberField K] in
private theorem sUnits_empty_eq_setUnit :
    sUnits (L := L) (∅ : Finset (HeightOneSpectrum (𝓞 K))) =
      (∅ : Set (HeightOneSpectrum (𝓞 L))).unit L := by
  simpa using (sUnits_eq_setUnit (L := L)
    (∅ : Finset (HeightOneSpectrum (𝓞 K))))
omit [NumberField K] in
def sUnitsEmptyEquiv :
    sUnits (L := L) (∅ : Finset (HeightOneSpectrum (𝓞 K))) ≃* (𝓞 L)ˣ := by
  let e₁ : sUnits (L := L) (∅ : Finset (HeightOneSpectrum (𝓞 K))) ≃*
      (∅ : Set (HeightOneSpectrum (𝓞 L))).unit L :=
    MulEquiv.subgroupCongr sUnits_empty_eq_setUnit
  let e₂ : (∅ : Set (HeightOneSpectrum (𝓞 L))).unit L ≃*
      ((∅ : Set (HeightOneSpectrum (𝓞 L))).integer L)ˣ :=
    Set.unitEquivUnitsInteger _ L
  let e₃ : ((∅ : Set (HeightOneSpectrum (𝓞 L))).integer L)ˣ ≃* (𝓞 L)ˣ :=
    Units.mapEquiv ((Subalgebra.equivOfEq _ _
      (IsDedekindDomain.integer_empty (𝓞 L) L)).trans
        (Algebra.botEquivOfInjective
          (IsFractionRing.injective (𝓞 L) L))).toMulEquiv
  exact e₁.trans (e₂.trans e₃)
omit [NumberField K] in
@[simp]
theorem sUnitsEmptyEquiv_coe
    (x : sUnits (L := L) (∅ : Finset (HeightOneSpectrum (𝓞 K)))) :
    ((sUnitsEmptyEquiv (K := K) (L := L) x : (𝓞 L)ˣ) : L) = (x.1 : L) := by
  let e₁ : sUnits (L := L) (∅ : Finset (HeightOneSpectrum (𝓞 K))) ≃*
      (∅ : Set (HeightOneSpectrum (𝓞 L))).unit L :=
    MulEquiv.subgroupCongr sUnits_empty_eq_setUnit
  let e₂ := Set.unitEquivUnitsInteger (∅ : Set (HeightOneSpectrum (𝓞 L))) L
  let e₃ := Subalgebra.equivOfEq _ _ (IsDedekindDomain.integer_empty (𝓞 L) L)
  let z : (⊥ : Subalgebra (𝓞 L) L) := e₃ ((e₂ (e₁ x) : _) : _)
  change (algebraMap (𝓞 L) L)
    (Algebra.botEquivOfInjective (IsFractionRing.injective (𝓞 L) L) z) = (x.1 : L)
  let e := Algebra.botEquivOfInjective (IsFractionRing.injective (𝓞 L) L)
  exact (congrArg Subtype.val (e.symm_apply_apply z)).trans rfl
def sUnitsValuation (S : Finset (HeightOneSpectrum (𝓞 K))) :
    sUnits (L := L) S →* (∀ _w : FinitePlace.placesAbove (L := L) S, Multiplicative ℤ) :=
  MonoidHom.pi fun w =>
    (FinitePlace.unitsValuation w.1).comp
      ((finiteComponent L w.1).comp
        ((NumberField.IdeleGroup.unitEmbedding (𝓞 L) L).comp
          (sUnits (L := L) S).subtype))
@[simp]
theorem sUnitsValuation_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : sUnits (L := L) S) (w : FinitePlace.placesAbove (L := L) S) :
    sUnitsValuation (L := L) S x w =
      FinitePlace.unitsValuation w.1
        (finiteComponent L w.1 (NumberField.IdeleGroup.unitEmbedding (𝓞 L) L x.1)) :=
  rfl
private theorem unitsValuation_principal_eq_one_iff (w : HeightOneSpectrum (𝓞 L)) (x : Lˣ) :
    FinitePlace.unitsValuation w
        (finiteComponent L w (NumberField.IdeleGroup.unitEmbedding (𝓞 L) L x)) = 1 ↔
      w.valuation L (x : L) = 1 := by
  rw [FinitePlace.unitsValuation_eq_one_iff, finiteComponent_unitEmbedding]
  exact FinitePlace.units_map_mem_unitGroup_iff w x
theorem sUnitsValuation_eq_one_iff (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : sUnits (L := L) S) :
    sUnitsValuation (L := L) S x = 1 ↔
      x.1 ∈ sUnits (L := L) (∅ : Finset (HeightOneSpectrum (𝓞 K))) := by
  rw [mem_sUnits_iff_valuation]
  constructor
  · intro hx w _
    by_cases hw : FinitePlace.below (K := K) w ∈ S
    · have hw' : w ∈ FinitePlace.placesAbove (L := L) S := (FinitePlace.mem_placesAbove S w).2 hw
      have hval := congrArg (fun f => f ⟨w, hw'⟩) hx
      have hval' : sUnitsValuation (L := L) S x ⟨w, hw'⟩ = 1 := by
        simpa using hval
      exact (unitsValuation_principal_eq_one_iff w x.1).1
        (by simpa only [sUnitsValuation_apply] using hval')
    · exact (mem_sUnits_iff_valuation S x.1).1 x.2 w hw
  · intro hx
    funext w
    have hw := hx w.1 (by simp)
    exact (unitsValuation_principal_eq_one_iff w.1 x.1).2 hw
def sUnitsValuationLinear (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Additive (sUnits (L := L) S) →ₗ[ℤ] (∀ _w : FinitePlace.placesAbove (L := L) S, ℤ) := by
  let e : Additive (∀ _w : FinitePlace.placesAbove (L := L) S, Multiplicative ℤ) ≃ₗ[ℤ]
      (∀ _w : FinitePlace.placesAbove (L := L) S, ℤ) :=
    ((AddEquiv.piAdditive fun _ : FinitePlace.placesAbove (L := L) S => Multiplicative ℤ).trans
      (AddEquiv.piCongrRight fun _ => AddEquiv.additiveMultiplicative ℤ)).toIntLinearEquiv
  exact e.toLinearMap.comp ((sUnitsValuation (L := L) S).toAdditive.toIntLinearMap)
@[simp]
theorem sUnitsValuationLinear_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : Additive (sUnits (L := L) S)) (w : FinitePlace.placesAbove (L := L) S) :
    sUnitsValuationLinear (L := L) S x w =
      (sUnitsValuation (L := L) S x.toMul w).toAdd :=
  rfl
theorem sUnitsValuationLinear_eq_zero_iff (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : Additive (sUnits (L := L) S)) :
    sUnitsValuationLinear (L := L) S x = 0 ↔
      x.toMul.1 ∈ sUnits (L := L) (∅ : Finset (HeightOneSpectrum (𝓞 K))) := by
  rw [← sUnitsValuation_eq_one_iff S x.toMul]
  constructor
  · intro hx
    funext w
    have hw := congrArg (fun f => f w) hx
    rw [sUnitsValuationLinear_apply] at hw
    exact hw
  · intro hx
    funext w
    have hw := congrArg (fun f => f w) hx
    rw [sUnitsValuationLinear_apply]
    exact hw
def emptySUnitsLinear (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Additive (sUnits (L := L) (∅ : Finset (HeightOneSpectrum (𝓞 K)))) →ₗ[ℤ]
      Additive (sUnits (L := L) S) :=
  ((Subgroup.inclusion (sUnits_mono (L := L) (Finset.empty_subset S))).toAdditive).toIntLinearMap
omit [NumberField K] in
@[simp]
theorem emptySUnitsLinear_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : Additive (sUnits (L := L) (∅ : Finset (HeightOneSpectrum (𝓞 K))))) :
    ((emptySUnitsLinear (L := L) S x).toMul.1 : Lˣ) = x.toMul.1 :=
  rfl
omit [NumberField K] in
theorem emptySUnitsLinear_injective (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Injective (emptySUnitsLinear (L := L) S) := by
  intro x y h
  have h' := congrArg (fun z : Additive (sUnits (L := L) S) => z.toMul.1) h
  simpa using h'
theorem exact_emptySUnitsLinear_sUnitsValuationLinear
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Exact (emptySUnitsLinear (L := L) S)
      (sUnitsValuationLinear (L := L) S) := by
  intro x
  rw [sUnitsValuationLinear_eq_zero_iff]
  constructor
  · intro hx
    refine ⟨Additive.ofMul (⟨x.toMul.1, hx⟩ :
      sUnits (L := L) (∅ : Finset (HeightOneSpectrum (𝓞 K)))), ?_⟩
    apply Subtype.ext
    rfl
  · rintro ⟨y, rfl⟩
    exact y.toMul.2
instance finite_sUnits (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Module.Finite ℤ (Additive (sUnits (L := L) S)) := by
  classical
  let e : Additive (sUnits (L := L) (∅ : Finset (HeightOneSpectrum (𝓞 K)))) ≃ₗ[ℤ]
      Additive (𝓞 L)ˣ := (sUnitsEmptyEquiv (K := K) (L := L)).toAdditive.toIntLinearEquiv
  have : Module.Finite ℤ
      (Additive (sUnits (L := L) (∅ : Finset (HeightOneSpectrum (𝓞 K))))) :=
    Module.Finite.equiv e.symm
  let V := sUnitsValuationLinear (L := L) S
  have : Module.Finite ℤ (∀ _w : FinitePlace.placesAbove (L := L) S, ℤ) := inferInstance
  have : IsNoetherian ℤ (∀ _w : FinitePlace.placesAbove (L := L) S, ℤ) := inferInstance
  have : Module.Finite ℤ V.range :=
    Module.Finite.of_injective V.range.subtype Subtype.val_injective
  have hexact : Function.Exact (emptySUnitsLinear (L := L) S) V.rangeRestrict :=
    (V.range.injective_subtype.comp_exact_iff_exact).mp
      (exact_emptySUnitsLinear_sUnitsValuationLinear (L := L) S)
  exact Module.Finite.of_exact hexact (LinearMap.surjective_rangeRestrict V)
theorem sUnits_fg (S : Finset (HeightOneSpectrum (𝓞 K))) : (sUnits (L := L) S).FG :=
  (Group.fg_iff_subgroup_fg _).1
    (GroupFG.iff_add_fg.2 (Module.Finite.iff_addGroup_fg.1 inferInstance))
end SIC.IdeleGroup
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped NumberField nonZeroDivisors
namespace SIC.IdeleGroup
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
def sIdealClass (S : Finset (HeightOneSpectrum (𝓞 K))) :
    sSubgroup (L := L) S →* ClassGroup (𝓞 L) :=
  (idealClass (K := L)).comp (sSubgroup (L := L) S).subtype
omit [NumberField K] in
@[simp]
theorem sIdealClass_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (y : sSubgroup (L := L) S) : sIdealClass (L := L) S y = idealClass y.1 :=
  rfl
omit [NumberField K] in
theorem sIdealClass_surjective_mono {A B : Finset (HeightOneSpectrum (𝓞 K))}
    (hAB : A ⊆ B) (hA : Function.Surjective (sIdealClass (L := L) A)) :
    Function.Surjective (sIdealClass (L := L) B) := by
  intro c
  obtain ⟨a, ha⟩ := hA c
  exact ⟨⟨a.1, sSubgroup_mono (L := L) hAB a.2⟩, ha⟩
omit [NumberField K] in
private theorem mem_sSubgroup_of_toFractionalIdeal_eq_one
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : NumberField.IdeleGroup (𝓞 L) L) (hx : toFractionalIdeal x = 1) :
    x ∈ sSubgroup (L := L) S := by
  rw [mem_sSubgroup]
  intro w _
  exact (FinitePlace.mem_unitGroup_iff_valued w _).2
    ((toFractionalIdeal_eq_one_iff x).1 hx w)
omit [NumberField K] in
private theorem mul_principal_of_idealClass_eq_one
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : NumberField.IdeleGroup (𝓞 L) L) (hx : idealClass x = 1) :
    ∃ a : Lˣ, ∃ y : sSubgroup (L := L) S,
      x = NumberField.IdeleGroup.unitEmbedding (𝓞 L) L a * y.1 := by
  obtain ⟨a, ha⟩ := (FractionalIdeal.isPrincipal_iff _).1
    ((ClassGroup.mk_eq_one_iff).1 hx)
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, FractionalIdeal.spanSingleton_zero] at ha
    exact (toFractionalIdeal x).ne_zero ha
  let aUnit : Lˣ := Units.mk0 a ha0
  have hfrac : toFractionalIdeal x =
      toFractionalIdeal (NumberField.IdeleGroup.unitEmbedding (𝓞 L) L aUnit) := by
    apply Units.ext
    simpa only [coe_toFractionalIdeal_unitEmbedding, aUnit, Units.val_mk0] using ha
  let y := (NumberField.IdeleGroup.unitEmbedding (𝓞 L) L aUnit)⁻¹ * x
  have hy : y ∈ sSubgroup (L := L) S := by
    apply mem_sSubgroup_of_toFractionalIdeal_eq_one S y
    simp [y, hfrac]
  refine ⟨aUnit, ⟨y, hy⟩, ?_⟩
  dsimp [y]
  group
omit [NumberField K] in
theorem mul_principal_of_sIdealClass_surjective
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : Function.Surjective (sIdealClass (L := L) S))
    (x : NumberField.IdeleGroup (𝓞 L) L) :
    ∃ a : Lˣ, ∃ y : sSubgroup (L := L) S,
      x = NumberField.IdeleGroup.unitEmbedding (𝓞 L) L a * y.1 := by
  obtain ⟨y, hy⟩ := hS (idealClass x)
  have hclass : idealClass (x * y.1⁻¹) = 1 := by
    rw [map_mul, map_inv, ← sIdealClass_apply S y, hy, mul_inv_cancel]
  obtain ⟨a, z, hz⟩ := mul_principal_of_idealClass_eq_one S _ hclass
  refine ⟨a, z * y, ?_⟩
  change x = NumberField.IdeleGroup.unitEmbedding (𝓞 L) L a * (z.1 * y.1)
  rw [← mul_assoc, ← hz]
  group
omit [NumberField K] in
theorem sSubgroup_sup_principal (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : Function.Surjective (sIdealClass (L := L) S)) :
    sSubgroup (L := L) S ⊔ NumberField.IdeleGroup.principalSubgroup (𝓞 L) L = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨a, y, rfl⟩ := mul_principal_of_sIdealClass_surjective S hS x
  exact (sSubgroup (L := L) S ⊔ NumberField.IdeleGroup.principalSubgroup (𝓞 L) L).mul_mem
    (Subgroup.mem_sup_right ⟨a, rfl⟩) (Subgroup.mem_sup_left y.property)
omit [NumberField K] in
theorem exists_sIdealClass_surjective :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      Function.Surjective (sIdealClass (L := L) S) := by
  classical
  let J : ClassGroup (𝓞 L) → (Ideal (𝓞 L))⁰ :=
    fun c ↦ Classical.choose (ClassGroup.mk0_surjective c)
  let x : ClassGroup (𝓞 L) → NumberField.IdeleGroup (𝓞 L) L :=
    fun c ↦ ofFractionalIdeal (FractionalIdeal.mk0 L (J c))
  let T : ClassGroup (𝓞 L) → Finset (HeightOneSpectrum (𝓞 K)) :=
    fun c ↦ Classical.choose (exists_mem_sSubgroup (K := K) (x c))
  let S := Finset.univ.biUnion T
  refine ⟨S, fun c ↦ ?_⟩
  have hc : x c ∈ sSubgroup (L := L) S :=
    sSubgroup_mono (L := L) (S := T c) (T := S)
      (by intro v hv; exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hv⟩)
      (Classical.choose_spec (exists_mem_sSubgroup (K := K) (x c)))
  refine ⟨⟨x c, hc⟩, ?_⟩
  change idealClass (x c) = c
  change ClassGroup.mk L (toFractionalIdeal (ofFractionalIdeal
    (FractionalIdeal.mk0 L (J c)))) = c
  rw [toFractionalIdeal_ofFractionalIdeal, ClassGroup.mk_mk0]
  exact Classical.choose_spec (ClassGroup.mk0_surjective c)
omit [NumberField K] in
private theorem exists_support_natCast (n : ℕ) (hn : n ≠ 0) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 K)),
      ∀ w : HeightOneSpectrum (𝓞 L), (n : 𝓞 L) ∈ w.asIdeal →
        FinitePlace.below (K := K) w ∈ T := by
  let a : Lˣ := Units.mk0 (n : L) (Nat.cast_ne_zero.mpr hn)
  obtain ⟨T, hT⟩ := exists_mem_sUnits (K := K) (L := L) a
  refine ⟨T, ?_⟩
  intro w hw
  by_contra hnot
  have hval := sUnits_valuation_eq_one T ⟨a, hT⟩ w hnot
  apply HeightOneSpectrum.intValuation_eq_one_iff.mp ?_ hw
  rw [← w.valuation_of_algebraMap (K := L)]
  simpa only [a, Units.val_mk0, RingOfIntegers.coe_eq_algebraMap, map_natCast] using hval
theorem exists_support_sIdealClass (n : ℕ) [NeZero n]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ S₁ : Finset (HeightOneSpectrum (𝓞 K)), S ⊆ S₁ ∧
      (∀ w : HeightOneSpectrum (𝓞 L), (n : 𝓞 L) ∈ w.asIdeal →
        w ∈ FinitePlace.placesAbove (L := L) S₁) ∧
      Function.Surjective (sIdealClass (K := L) (L := L)
        (FinitePlace.placesAbove (L := L) S₁)) := by
  classical
  obtain ⟨A, hA⟩ := exists_sIdealClass_surjective (K := L) (L := L)
  obtain ⟨T, hT⟩ := exists_support_natCast (K := K) (L := L) n (NeZero.ne n)
  let S₁ := S ∪ T ∪ A.image (FinitePlace.below (K := K))
  refine ⟨S₁, Finset.subset_union_left.trans Finset.subset_union_left, ?_, ?_⟩
  · intro w hw
    apply (FinitePlace.mem_placesAbove S₁ w).2
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (hT w hw))
  · refine sIdealClass_surjective_mono ?_ hA
    intro w hw
    apply (FinitePlace.mem_placesAbove S₁ w).2
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
def sClassMap (S : Finset (HeightOneSpectrum (𝓞 K))) :
    sSubgroup (L := L) S →* NumberField.IdeleClassGroup (𝓞 L) L :=
  (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 L) L)).comp
    (sSubgroup (L := L) S).subtype
omit [NumberField K] in
theorem sClassMap_range_empty :
    (sClassMap (K := K) (L := L) ∅).range = (IdeleClassGroup.idealClass (K := L)).ker := by
  ext c
  constructor
  · rintro ⟨y, rfl⟩
    have hy : toFractionalIdeal y.1 = 1 := by
      apply (toFractionalIdeal_eq_one_iff y.1).2
      intro w
      exact (FinitePlace.mem_unitGroup_iff_valued w _).1
        ((mem_sSubgroup ∅ y.1).1 y.2 w (by simp))
    change ClassGroup.mk L (toFractionalIdeal y.1) = 1
    rw [hy, map_one]
  · intro hc
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    change idealClass x = 1 at hc
    obtain ⟨a, y, hx⟩ := mul_principal_of_idealClass_eq_one (K := K) ∅ x hc
    refine ⟨y, ?_⟩
    change (y.1 : NumberField.IdeleClassGroup (𝓞 L) L) =
      (x : NumberField.IdeleClassGroup (𝓞 L) L)
    rw [hx, QuotientGroup.mk_mul, IdeleClassGroup.coe_unitEmbedding]
    exact (one_mul (y.1 : NumberField.IdeleClassGroup (𝓞 L) L)).symm
def sUnitsEmbedding (S : Finset (HeightOneSpectrum (𝓞 K))) :
    sUnits (L := L) S →* sSubgroup (L := L) S :=
  ((NumberField.IdeleGroup.unitEmbedding (𝓞 L) L).domRestrict (sUnits (L := L) S)).codRestrict
    (sSubgroup (L := L) S) (fun a => (mem_sUnits S a.1).1 a.2)
omit [NumberField K] in
@[simp]
theorem sUnitsEmbedding_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : sUnits (L := L) S) :
    (sUnitsEmbedding (L := L) S a).1 =
      NumberField.IdeleGroup.unitEmbedding (𝓞 L) L a.1 :=
  rfl
omit [NumberField K] in
theorem sClassMap_ker (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (sClassMap (L := L) S).ker = (sUnitsEmbedding (L := L) S).range := by
  ext y
  change (y.1 : NumberField.IdeleClassGroup (𝓞 L) L) = 1 ↔
    ∃ a : sUnits (L := L) S, sUnitsEmbedding (L := L) S a = y
  constructor
  · intro hy
    obtain ⟨a, ha⟩ :=
      (QuotientGroup.eq_one_iff y.1).1 hy
    have haS : a ∈ sUnits (L := L) S :=
      (mem_sUnits S a).2 (by simpa only [ha] using y.2)
    exact ⟨⟨a, haS⟩, Subtype.ext ha⟩
  · rintro ⟨a, rfl⟩
    apply (QuotientGroup.eq_one_iff _).2
    exact ⟨a.1, rfl⟩
omit [NumberField K] in
theorem sUnitsEmbedding_injective (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Injective (sUnitsEmbedding (L := L) S) := by
  intro a b hab
  apply Subtype.ext
  apply unitEmbedding_injective L
  exact congrArg Subtype.val hab
def sUnitsToSSubrep (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (sUnitsSubrep (L := L) S).toRepresentation.IntertwiningMap
      (sSubrep (L := L) S).toRepresentation where
  toLinearMap := (sUnitsEmbedding (L := L) S).toAdditive.toIntLinearMap
  isIntertwining' := by
    intro σ
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change Additive.ofMul (NumberField.IdeleGroup.unitEmbedding (𝓞 L) L (σ • x.1.toMul)) =
      Additive.ofMul (σ • NumberField.IdeleGroup.unitEmbedding (𝓞 L) L x.1.toMul)
    exact congrArg Additive.ofMul (smul_unitEmbedding σ x.1.toMul).symm
omit [NumberField K] in
@[simp]
theorem sUnitsToSSubrep_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : (sUnitsSubrep (L := L) S).toSubmodule) :
    ((sUnitsToSSubrep (L := L) S x : (sSubrep (L := L) S).toSubmodule).1.toMul) =
      NumberField.IdeleGroup.unitEmbedding (𝓞 L) L x.1.toMul :=
  rfl
omit [NumberField K] in
theorem sUnitsToSSubrep_injective (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Injective (sUnitsToSSubrep (L := L) S) := by
  intro x y h
  apply Subtype.ext
  have h' := congrArg (fun z : (sSubrep (L := L) S).toSubmodule => z.1.toMul) h
  have hunit : NumberField.IdeleGroup.unitEmbedding (𝓞 L) L x.1.toMul =
      NumberField.IdeleGroup.unitEmbedding (𝓞 L) L y.1.toMul := by
    simpa only [sUnitsToSSubrep_apply] using h'
  have he : sUnitsEmbedding S ⟨x.1.toMul, x.2⟩ =
      sUnitsEmbedding S ⟨y.1.toMul, y.2⟩ := by
    apply Subtype.ext
    simpa only [sUnitsEmbedding_apply] using hunit
  have hxy : x.1.toMul = y.1.toMul :=
    congrArg Subtype.val ((sUnitsEmbedding_injective S) he)
  exact congrArg Additive.ofMul hxy
local instance classIntModule : Module ℤ
    (Additive (NumberField.IdeleClassGroup (𝓞 L) L)) :=
  AddCommGroup.toIntModule (Additive (NumberField.IdeleClassGroup (𝓞 L) L))
def sClassMapLinear (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (sSubrep (L := L) S).toRepresentation.IntertwiningMap
      (Representation.ofMulDistribMulAction (L ≃ₐ[K] L)
        (NumberField.IdeleClassGroup (𝓞 L) L)) :=
  (Representation.ofMulDistribMulActionHom (N := NumberField.IdeleClassGroup (𝓞 L) L)
    (IdeleClassGroup.mkHom (K := K) (L := L))).comp
      (Representation.Subrepresentation.subtype (sSubrep (L := L) S))
omit [NumberField K] in
theorem finite_sClassMapLinear_cokernel :
    Finite (Additive (NumberField.IdeleClassGroup (𝓞 L) L) ⧸
      (sClassMapLinear (K := K) (L := L) ∅).range.toSubmodule) := by
  let f : Additive (NumberField.IdeleClassGroup (𝓞 L) L) →ₗ[ℤ]
      Additive (ClassGroup (𝓞 L)) :=
    AddMonoidHom.toIntLinearMap (M := Additive (NumberField.IdeleClassGroup (𝓞 L) L))
      (M₂ := Additive (ClassGroup (𝓞 L))) (IdeleClassGroup.idealClass (K := L)).toAdditive
  have hr : (sClassMapLinear (K := K) (L := L) ∅).range.toSubmodule = f.ker := by
    ext c
    change (∃ y, sClassMapLinear (K := K) (L := L) ∅ y = c) ↔
      IdeleClassGroup.idealClass c.toMul = 1
    rw [← MonoidHom.mem_ker, ← sClassMap_range_empty (K := K)]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⟨y.1.toMul, y.2⟩, rfl⟩
    · rintro ⟨y, hy⟩
      exact ⟨⟨Additive.ofMul y.1, y.2⟩, congrArg Additive.ofMul hy⟩
  rw [hr]
  exact Finite.of_equiv _ f.quotKerEquivRange.symm.toEquiv
omit [NumberField K] in
theorem exact_sUnitsToSSubrep_sClassMapLinear
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Exact (sUnitsToSSubrep (L := L) S)
      (sClassMapLinear (L := L) S) := by
  intro y
  let ym : sSubgroup (L := L) S := ⟨y.1.toMul, y.2⟩
  have hker : (y.1.toMul : NumberField.IdeleClassGroup (𝓞 L) L) = 1 ↔
      ∃ a : sUnits (L := L) S, sUnitsEmbedding (L := L) S a = ym := by
    change sClassMap (L := L) S ym = 1 ↔ _
    rw [← MonoidHom.mem_ker, sClassMap_ker]
    rfl
  change (y.1.toMul : NumberField.IdeleClassGroup (𝓞 L) L) = 1 ↔
    ∃ a : (sUnitsSubrep (L := L) S).toSubmodule,
      sUnitsToSSubrep (L := L) S a = y
  rw [hker]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨⟨Additive.ofMul a.1, a.2⟩, ?_⟩
    apply Subtype.ext
    exact congrArg Additive.ofMul (congrArg Subtype.val ha)
  · rintro ⟨a, ha⟩
    refine ⟨⟨a.1.toMul, a.2⟩, ?_⟩
    apply Subtype.ext
    exact congrArg (fun z : (sSubrep (L := L) S).toSubmodule => z.1.toMul) ha
end SIC.IdeleGroup
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped NumberField SIC.FinitePlace SIC.InfinitePlace SIC.LiesOverCompat
namespace SIC
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
namespace IdeleGroup
private theorem finiteComponent_descends [IsGalois K L]
    (x : NumberField.IdeleGroup (𝓞 L) L)
    (hx : ∀ σ : L ≃ₐ[K] L, σ • x = x)
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] :
    ∃ y : (v.adicCompletion K)ˣ,
      Units.map (FinitePlace.completionMap v w : v.adicCompletion K →* w.adicCompletion L) y =
        finiteComponent L w x := by
  apply (mem_range_unitsMap_iff (F := v.adicCompletion K)
    (E := w.adicCompletion L) _).2
  apply (FinitePlace.mem_range_completionMap_iff v w _).2
  intro σ
  have hw : FinitePlace.mapEquiv σ.1.toRingEquiv w = w :=
    (MulAction.mem_stabilizer_iff.mp σ.2)
  have hc := congrArg (finiteComponent L w) (hx σ.1)
  rw [smul_def, finiteComponent_congr σ.1.toRingEquiv w w hw] at hc
  exact congrArg Units.val hc
omit [NumberField K] in
private theorem infiniteComponent_descends [IsGalois K L]
    (x : NumberField.IdeleGroup (𝓞 L) L)
    (hx : ∀ σ : L ≃ₐ[K] L, σ • x = x)
    (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v] :
    ∃ y : v.Completionˣ,
      Units.map (SIC.LiesOverCompat.completionMap (v := v) (w := w) :
        v.Completion →* w.Completion) y = infiniteComponent L w x := by
  apply (mem_range_unitsMap_iff (F := v.Completion) (E := w.Completion) _).2
  apply (InfinitePlace.mem_range_completionMap_iff v w _).2
  intro σ
  have hw : InfinitePlace.mapEquiv σ.1.toRingEquiv w = w :=
    (MulAction.mem_stabilizer_iff.mp σ.2)
  have hc := congrArg (infiniteComponent L w) (hx σ.1)
  rw [smul_def, infiniteComponent_congr σ.1.toRingEquiv w w hw] at hc
  exact congrArg Units.val hc
private theorem finiteComponent_map_of_fixed [IsGalois K L]
    (x : NumberField.IdeleGroup (𝓞 L) L)
    (hx : ∀ σ : L ≃ₐ[K] L, σ • x = x)
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] (y : (v.adicCompletion K)ˣ)
    (hy : Units.map (FinitePlace.completionMap v w : v.adicCompletion K →* w.adicCompletion L) y =
      finiteComponent L w x)
    (w' : HeightOneSpectrum (𝓞 L)) [w'.asIdeal.LiesOver v.asIdeal] :
    Units.map (FinitePlace.completionMap v w' : v.adicCompletion K →* w'.adicCompletion L) y =
      finiteComponent L w' x := by
  obtain ⟨σ, hσ⟩ := FinitePlace.exists_smul_eq v w w'
  have hσ' : FinitePlace.mapEquiv σ.toRingEquiv w = w' := hσ
  have hc := congrArg (finiteComponent L w') (hx σ)
  rw [smul_def, finiteComponent_congr σ.toRingEquiv w w' hσ'] at hc
  calc
    _ = Units.map (FinitePlace.completionEquiv σ.toRingEquiv w w' hσ' :
          w.adicCompletion L →* w'.adicCompletion L)
          (Units.map (FinitePlace.completionMap v w :
            v.adicCompletion K →* w.adicCompletion L) y) := by
        apply Units.ext
        exact (FinitePlace.completionEquiv_completionMap σ v w w' hσ' (y :
          v.adicCompletion K)).symm
    _ = _ := by rw [hy]; exact hc
omit [NumberField K] in
private theorem infiniteComponent_map_of_fixed [IsGalois K L]
    (x : NumberField.IdeleGroup (𝓞 L) L)
    (hx : ∀ σ : L ≃ₐ[K] L, σ • x = x)
    (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v]
    (y : v.Completionˣ)
    (hy : Units.map (SIC.LiesOverCompat.completionMap (v := v) (w := w) :
      v.Completion →* w.Completion) y = infiniteComponent L w x)
    (w' : InfinitePlace L) [w'.LiesOver v] :
    Units.map (SIC.LiesOverCompat.completionMap (v := v) (w := w') :
      v.Completion →* w'.Completion) y = infiniteComponent L w' x := by
  obtain ⟨σ, hσ⟩ := InfinitePlace.exists_smul_eq v w w'
  have hσ' : InfinitePlace.mapEquiv σ.toRingEquiv w = w' := hσ
  have hc := congrArg (infiniteComponent L w') (hx σ)
  rw [smul_def, infiniteComponent_congr σ.toRingEquiv w w' hσ'] at hc
  calc
    _ = Units.map (InfinitePlace.completionEquiv σ.toRingEquiv w w' hσ' :
          w.Completion →* w'.Completion)
          (Units.map (SIC.LiesOverCompat.completionMap (v := v) (w := w) :
            v.Completion →* w.Completion) y) := by
        apply Units.ext
        exact (InfinitePlace.completionEquiv_completionMap σ v w w' hσ' (y :
          v.Completion)).symm
    _ = _ := by rw [hy]; exact hc
omit [NumberField L] in
omit [NumberField K] in
private theorem finiteAbove_injective :
    Function.Injective (fun v : HeightOneSpectrum (𝓞 K) ↦
      FinitePlace.PrimeAbove.place v
        (Classical.arbitrary (FinitePlace.PrimeAbove (L := L) v))) := by
  intro v v' h
  have h' := congrArg (FinitePlace.below (K := K) (L := L)) h
  simpa only [FinitePlace.PrimeAbove.below_place] using h'
private def finiteDescend [IsGalois K L] (x : NumberField.IdeleGroup (𝓞 L) L)
    (hx : ∀ σ : L ≃ₐ[K] L, σ • x = x) (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletion K)ˣ :=
  Classical.choose (finiteComponent_descends x hx v
    (FinitePlace.PrimeAbove.place v (Classical.arbitrary (FinitePlace.PrimeAbove (L := L) v))))
private theorem finiteDescend_spec [IsGalois K L] (x : NumberField.IdeleGroup (𝓞 L) L)
    (hx : ∀ σ : L ≃ₐ[K] L, σ • x = x) (v : HeightOneSpectrum (𝓞 K)) :
    Units.map (FinitePlace.completionMap v
      (FinitePlace.PrimeAbove.place v (Classical.arbitrary (FinitePlace.PrimeAbove (L := L) v))) :
      v.adicCompletion K →*
        (FinitePlace.PrimeAbove.place v
          (Classical.arbitrary (FinitePlace.PrimeAbove (L := L) v))).adicCompletion L)
      (finiteDescend x hx v) =
        finiteComponent L (FinitePlace.PrimeAbove.place v
          (Classical.arbitrary (FinitePlace.PrimeAbove (L := L) v))) x :=
  Classical.choose_spec (finiteComponent_descends x hx v
    (FinitePlace.PrimeAbove.place v (Classical.arbitrary (FinitePlace.PrimeAbove (L := L) v))))
private def infiniteDescend [IsGalois K L] (x : NumberField.IdeleGroup (𝓞 L) L)
    (hx : ∀ σ : L ≃ₐ[K] L, σ • x = x) (v : InfinitePlace K) : v.Completionˣ :=
  Classical.choose (infiniteComponent_descends x hx v
    (Classical.arbitrary (InfinitePlace.PlaceAbove (L := L) v)).1)
private theorem infiniteDescend_spec [IsGalois K L] (x : NumberField.IdeleGroup (𝓞 L) L)
    (hx : ∀ σ : L ≃ₐ[K] L, σ • x = x) (v : InfinitePlace K) :
    Units.map (SIC.LiesOverCompat.completionMap
      (v := v) (w := (Classical.arbitrary (InfinitePlace.PlaceAbove (L := L) v)).1) :
      v.Completion →* (Classical.arbitrary (InfinitePlace.PlaceAbove (L := L) v)).1.Completion)
      (infiniteDescend x hx v) =
        infiniteComponent L (Classical.arbitrary (InfinitePlace.PlaceAbove (L := L) v)).1 x :=
  Classical.choose_spec (infiniteComponent_descends x hx v
    (Classical.arbitrary (InfinitePlace.PlaceAbove (L := L) v)).1)
private def descendIdele [IsGalois K L] (x : NumberField.IdeleGroup (𝓞 L) L)
    (hx : ∀ σ : L ≃ₐ[K] L, σ • x = x) : NumberField.IdeleGroup (𝓞 K) K := by
  classical
  have hEv : ∀ᶠ w in (Filter.cofinite : Filter (HeightOneSpectrum (𝓞 L))),
      finiteComponent L w x ∈
        FinitePlace.unitGroup w :=
    ((componentsEquiv L x).2).2
  have hfin : ∀ᶠ v in (Filter.cofinite : Filter (HeightOneSpectrum (𝓞 K))),
      finiteDescend x hx v ∈
        FinitePlace.unitGroup v := by
    have ht := (finiteAbove_injective (K := K) (L := L)).tendsto_cofinite
    filter_upwards [ht.eventually hEv] with v hv
    apply (FinitePlace.units_map_completionMap_mem_iff v
      (FinitePlace.PrimeAbove.place v
        (Classical.arbitrary (FinitePlace.PrimeAbove (L := L) v)))).mp
    rwa [finiteDescend_spec]
  let yf : FiniteLocalIdele K :=
    RestrictedProduct.mk (fun v ↦ finiteDescend x hx v) hfin
  exact (componentsEquiv K).symm (fun v ↦ infiniteDescend x hx v, yf)
private theorem infiniteComponent_descendIdele [IsGalois K L]
    (x : NumberField.IdeleGroup (𝓞 L) L)
    (hx : ∀ σ : L ≃ₐ[K] L, σ • x = x) (v : InfinitePlace K) :
    infiniteComponent K v (descendIdele x hx) = infiniteDescend x hx v := by
  simp only [descendIdele, infiniteComponent_apply, MulEquiv.apply_symm_apply]
private theorem finiteComponent_descendIdele [IsGalois K L]
    (x : NumberField.IdeleGroup (𝓞 L) L)
    (hx : ∀ σ : L ≃ₐ[K] L, σ • x = x) (v : HeightOneSpectrum (𝓞 K)) :
    finiteComponent K v (descendIdele x hx) = finiteDescend x hx v := by
  simp only [descendIdele, finiteComponent_apply, MulEquiv.apply_symm_apply]
  rfl
private theorem inclusion_descendIdele [IsGalois K L]
    (x : NumberField.IdeleGroup (𝓞 L) L)
    (hx : ∀ σ : L ≃ₐ[K] L, σ • x = x) :
    inclusion (K := K) (L := L) (descendIdele x hx) = x := by
  apply ext L
  · intro w
    let v := InfinitePlace.below (K := K) w
    rw [infiniteComponent_inclusion v w, infiniteComponent_descendIdele]
    exact infiniteComponent_map_of_fixed x hx v
      (Classical.arbitrary (InfinitePlace.PlaceAbove (L := L) v)).1
      (infiniteDescend x hx v) (infiniteDescend_spec x hx v) w
  · intro w
    let v := FinitePlace.below (K := K) w
    rw [finiteComponent_inclusion v w, finiteComponent_descendIdele]
    exact finiteComponent_map_of_fixed x hx v
      (FinitePlace.PrimeAbove.place v (Classical.arbitrary (FinitePlace.PrimeAbove (L := L) v)))
      (finiteDescend x hx v) (finiteDescend_spec x hx v) w
theorem range_inclusion [IsGalois K L] :
    (inclusion (K := K) (L := L)).range =
      FixedPoints.subgroup (L ≃ₐ[K] L) (NumberField.IdeleGroup (𝓞 L) L) := by
  classical
  apply Subgroup.ext
  intro x
  rw [FixedPoints.mem_subgroup]
  constructor
  · rintro ⟨y, rfl⟩ σ
    simpa only [smul_def] using congr_inclusion (L := L) σ y
  · intro hx
    exact ⟨descendIdele x hx, inclusion_descendIdele x hx⟩
end IdeleGroup
namespace IdeleClassGroup
omit [NumberField K] in
private theorem principalFactor_exists (x : NumberField.IdeleGroup (𝓞 L) L)
    (hx : ∀ σ : L ≃ₐ[K] L,
      σ • (x : NumberField.IdeleClassGroup (𝓞 L) L) = (x : NumberField.IdeleClassGroup (𝓞 L) L))
    (σ : L ≃ₐ[K] L) :
    ∃ a : Lˣ, NumberField.IdeleGroup.unitEmbedding (𝓞 L) L a = σ • x / x := by
  have hq : ((σ • x / x : NumberField.IdeleGroup (𝓞 L) L) :
      NumberField.IdeleClassGroup (𝓞 L) L) = 1 := by
    rw [QuotientGroup.mk_div, ← smul_mk, hx σ]
    exact div_self' (x : NumberField.IdeleClassGroup (𝓞 L) L)
  exact (QuotientGroup.eq_one_iff _).1 hq
private def principalFactor (x : NumberField.IdeleGroup (𝓞 L) L)
    (hx : ∀ σ : L ≃ₐ[K] L,
      σ • (x : NumberField.IdeleClassGroup (𝓞 L) L) = (x : NumberField.IdeleClassGroup (𝓞 L) L))
    (σ : L ≃ₐ[K] L) : Lˣ :=
  Classical.choose (principalFactor_exists x hx σ)
omit [NumberField K] in
private theorem principalFactor_spec (x : NumberField.IdeleGroup (𝓞 L) L)
    (hx : ∀ σ : L ≃ₐ[K] L,
      σ • (x : NumberField.IdeleClassGroup (𝓞 L) L) = (x : NumberField.IdeleClassGroup (𝓞 L) L))
    (σ : L ≃ₐ[K] L) :
    NumberField.IdeleGroup.unitEmbedding (𝓞 L) L (principalFactor x hx σ) = σ • x / x :=
  Classical.choose_spec (principalFactor_exists x hx σ)
omit [NumberField K] in
private theorem principalFactor_cocycle (x : NumberField.IdeleGroup (𝓞 L) L)
    (hx : ∀ σ : L ≃ₐ[K] L,
      σ • (x : NumberField.IdeleClassGroup (𝓞 L) L) = (x : NumberField.IdeleClassGroup (𝓞 L) L)) :
    groupCohomology.IsMulCocycle₁ (principalFactor x hx) := by
  intro σ τ
  apply IdeleGroup.unitEmbedding_injective L
  calc
    NumberField.IdeleGroup.unitEmbedding (𝓞 L) L (principalFactor x hx (σ * τ)) =
        (σ * τ) • x / x := principalFactor_spec x hx (σ * τ)
    _ = (σ • (τ • x / x)) * (σ • x / x) := by
      simp only [mul_smul, IdeleGroup.smul_def, map_div]
      exact (div_mul_div_cancel _ _ _).symm
    _ = (σ • NumberField.IdeleGroup.unitEmbedding (𝓞 L) L (principalFactor x hx τ)) *
          NumberField.IdeleGroup.unitEmbedding (𝓞 L) L (principalFactor x hx σ) := by
      rw [principalFactor_spec, principalFactor_spec]
    _ = NumberField.IdeleGroup.unitEmbedding (𝓞 L) L (σ • principalFactor x hx τ) *
          NumberField.IdeleGroup.unitEmbedding (𝓞 L) L (principalFactor x hx σ) := by
      rw [IdeleGroup.smul_unitEmbedding]
    _ = NumberField.IdeleGroup.unitEmbedding (𝓞 L) L
          (σ • principalFactor x hx τ * principalFactor x hx σ) :=
      (map_mul (NumberField.IdeleGroup.unitEmbedding (𝓞 L) L) _ _).symm
omit [NumberField K] in
private theorem quotient_fixed_of_coboundary
    (x : NumberField.IdeleGroup (𝓞 L) L)
    (hx : ∀ σ : L ≃ₐ[K] L,
      σ • (x : NumberField.IdeleClassGroup (𝓞 L) L) = (x : NumberField.IdeleClassGroup (𝓞 L) L))
    (b : Lˣ) (hb : ∀ σ : L ≃ₐ[K] L, σ • b / b = principalFactor x hx σ)
    (σ : L ≃ₐ[K] L) :
    σ • (x / NumberField.IdeleGroup.unitEmbedding (𝓞 L) L b) =
      x / NumberField.IdeleGroup.unitEmbedding (𝓞 L) L b := by
  have hnum : σ • x =
      NumberField.IdeleGroup.unitEmbedding (𝓞 L) L (principalFactor x hx σ) * x :=
    eq_mul_of_div_eq (principalFactor_spec x hx σ).symm
  have hden : σ • NumberField.IdeleGroup.unitEmbedding (𝓞 L) L b =
      NumberField.IdeleGroup.unitEmbedding (𝓞 L) L (principalFactor x hx σ) *
        NumberField.IdeleGroup.unitEmbedding (𝓞 L) L b := by
    apply eq_mul_of_div_eq
    rw [IdeleGroup.smul_unitEmbedding, ← map_div, hb σ]
  rw [IdeleGroup.smul_def, map_div, ← IdeleGroup.smul_def, ← IdeleGroup.smul_def,
    hnum, hden]
  exact mul_div_mul_left_eq_div _ _ _
private theorem fixedRepresentative [IsGalois K L]
    (x : NumberField.IdeleGroup (𝓞 L) L)
    (hx : ∀ σ : L ≃ₐ[K] L,
      σ • (x : NumberField.IdeleClassGroup (𝓞 L) L) =
        (x : NumberField.IdeleClassGroup (𝓞 L) L)) :
    ∃ z : NumberField.IdeleGroup (𝓞 L) L,
      (∀ σ : L ≃ₐ[K] L, σ • z = z) ∧
        (z : NumberField.IdeleClassGroup (𝓞 L) L) =
          (x : NumberField.IdeleClassGroup (𝓞 L) L) := by
  let a := principalFactor x hx
  have ha : groupCohomology.IsMulCocycle₁ a := principalFactor_cocycle x hx
  obtain ⟨b, hb⟩ :=
    groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units a ha
  refine ⟨x / NumberField.IdeleGroup.unitEmbedding (𝓞 L) L b,
    quotient_fixed_of_coboundary x hx b hb, ?_⟩
  rw [QuotientGroup.mk_div, coe_unitEmbedding, div_one]
theorem inclusion_injective :
    Function.Injective (inclusion (K := K) (L := L)) := by
  classical
  apply (injective_iff_map_eq_one (inclusion (K := K) (L := L))).2
  intro c
  refine QuotientGroup.induction_on c ?_
  intro x hx
  have hx' : IdeleGroup.inclusion (K := K) (L := L) x ∈
      NumberField.IdeleGroup.principalSubgroup (𝓞 L) L :=
    (QuotientGroup.eq_one_iff _).1 (by simpa only [inclusion_mk] using hx)
  obtain ⟨a, ha⟩ := hx'
  let v : InfinitePlace K := (inferInstance : Nonempty (InfinitePlace K)).some
  let c : v.Completion := IdeleGroup.infiniteComponent K v x
  have ht : c ⊗ₜ[K] (1 : L) = (1 : v.Completion) ⊗ₜ[K] (a : L) := by
    apply InfinitePlace.baseChangeAlgHom_injective v
    funext w
    have hw := congrArg (fun u : (w.1.Completion)ˣ => (u : w.1.Completion))
      (congrArg (IdeleGroup.infiniteComponent L w.1) ha)
    rw [IdeleGroup.infiniteComponent_unitEmbedding,
      IdeleGroup.infiniteComponent_inclusion v w.1] at hw
    change algebraMap L w.1.Completion (a : L) =
      algebraMap v.Completion w.1.Completion
        (IdeleGroup.infiniteComponent K v x : v.Completion) at hw
    simpa only [InfinitePlace.baseChangeAlgHom_tmul, map_one, mul_one, one_mul, c]
      using hw.symm
  obtain ⟨k, hak, _⟩ := exists_eq_algebraMap_of_tmul_one_eq_one_tmul ht
  have hk : k ≠ 0 := by
    intro hk
    apply a.ne_zero
    rw [hak, hk, map_zero]
  have hu : Units.map (algebraMap K L) (Units.mk0 k hk) = a := by
    apply Units.ext
    change algebraMap K L k = (a : L)
    exact hak.symm
  apply (QuotientGroup.eq_one_iff _).2
  refine ⟨Units.mk0 k hk, ?_⟩
  apply (IdeleGroup.inclusion_injective (K := K) (L := L))
  rw [IdeleGroup.inclusion_unitEmbedding, hu]
  exact ha
theorem range_inclusion [IsGalois K L] :
    (inclusion (K := K) (L := L)).range =
      FixedPoints.subgroup (L ≃ₐ[K] L) (NumberField.IdeleClassGroup (𝓞 L) L) := by
  classical
  apply Subgroup.ext
  intro c
  rw [FixedPoints.mem_subgroup]
  constructor
  · rintro ⟨d, rfl⟩ σ
    simpa only [smul_def] using congr_inclusion (L := L) σ d
  · intro hc
    revert hc
    refine QuotientGroup.induction_on c ?_
    intro x hx
    obtain ⟨z, hz, hzc⟩ := fixedRepresentative x hx
    have hzmem : z ∈ (IdeleGroup.inclusion (K := K) (L := L)).range := by
      rw [IdeleGroup.range_inclusion]
      exact (FixedPoints.mem_subgroup _ _ _).2 hz
    obtain ⟨y, hy⟩ := hzmem
    refine ⟨(y : NumberField.IdeleClassGroup (𝓞 K) K), ?_⟩
    calc
      inclusion (y : NumberField.IdeleClassGroup (𝓞 K) K) =
          ((IdeleGroup.inclusion (K := K) (L := L) y : NumberField.IdeleGroup (𝓞 L) L) :
            NumberField.IdeleClassGroup (𝓞 L) L) := rfl
      _ = (z : NumberField.IdeleClassGroup (𝓞 L) L) :=
        congrArg (fun t : NumberField.IdeleGroup (𝓞 L) L ↦
          (t : NumberField.IdeleClassGroup (𝓞 L) L)) hy
      _ = (x : NumberField.IdeleClassGroup (𝓞 L) L) := hzc
end IdeleClassGroup
end SIC
end
end

section
noncomputable section
open IsDedekindDomain NumberField
namespace SIC
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
namespace IdeleClassGroup
def tateZeroEquiv [IsGalois K L] :
    Representation.TateZero
        (Representation.ofMulDistribMulAction (L ≃ₐ[K] L)
          (NumberField.IdeleClassGroup (𝓞 L) L)) ≃+
      Additive (NumberField.IdeleClassGroup (𝓞 K) K ⧸ (norm (K := K) (L := L)).range) := by
  have e := Representation.tateZeroEquivOfFixed (G := L ≃ₐ[K] L)
    (M := NumberField.IdeleClassGroup (𝓞 L) L) (B := NumberField.IdeleClassGroup (𝓞 K) K)
    inclusion inclusion_injective range_inclusion norm
    fun x ↦ (inclusion_norm x).trans (Representation.mulNorm_apply x).symm
  exact e
def normResidueEquiv :
    NumberField.IdeleGroup (𝓞 K) K ⧸
        (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
          (IdeleGroup.norm (K := K) (L := L)).range) ≃*
      NumberField.IdeleClassGroup (𝓞 K) K ⧸ (norm (K := K) (L := L)).range := by
  let P := NumberField.IdeleGroup.principalSubgroup (𝓞 K) K
  let R := (IdeleGroup.norm (K := K) (L := L)).range
  let q := QuotientGroup.mk' P
  have hmap : (P ⊔ R).map q = (norm (K := K) (L := L)).range := by
    rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq]
    exact map_mk_range_norm
  exact (QuotientGroup.quotientQuotientEquivQuotient P (P ⊔ R) le_sup_left).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hmap)
theorem normQuotient_pow_finrank_eq_one
    (x : NumberField.IdeleClassGroup (𝓞 K) K ⧸ (norm (K := K) (L := L)).range) :
    x ^ Module.finrank K L = 1 := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact ⟨inclusion (K := K) (L := L) y, norm_inclusion y⟩
variable {E M : Type*} [Field E] [Field M] [NumberField E] [NumberField M]
  [Algebra K E] [Algebra K M] [Algebra L M] [Algebra E M]
  [IsScalarTower K L M] [IsScalarTower K E M]
def normQuotientMap :
    (NumberField.IdeleClassGroup (𝓞 E) E ⧸ (norm (K := E) (L := M)).range) →*
      NumberField.IdeleClassGroup (𝓞 K) K ⧸ (norm (K := K) (L := L)).range := by
  apply QuotientGroup.map _ _ (norm (K := K) (L := E))
  rintro _ ⟨x, rfl⟩
  exact ⟨norm (K := L) (L := M) x,
    (norm_norm (K := K) (L := L) x).trans (norm_norm (K := K) (L := E) x).symm⟩
@[simp] theorem normQuotientMap_mk (x : NumberField.IdeleClassGroup (𝓞 E) E) :
    normQuotientMap (K := K) (L := L) (E := E) (M := M) (QuotientGroup.mk x) =
      QuotientGroup.mk (norm (K := K) (L := E) x) := by
  rfl
theorem normQuotientMap_surjective
    (hcoprime : (Module.finrank K L).Coprime (Module.finrank K E)) :
    Function.Surjective (normQuotientMap (K := K) (L := L) (E := E) (M := M)) := by
  intro x
  have horder := orderOf_dvd_of_pow_eq_one (normQuotient_pow_finrank_eq_one x)
  obtain ⟨n, hn⟩ := exists_pow_eq_self_of_coprime (hcoprime.symm.of_dvd_right horder)
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  refine ⟨QuotientGroup.mk (inclusion (K := K) (L := E) y ^ n), ?_⟩
  simpa only [normQuotientMap_mk, map_pow, norm_inclusion, QuotientGroup.mk_pow] using hn
theorem card_normQuotient_dvd_of_coprime
    (hcoprime : (Module.finrank K L).Coprime (Module.finrank K E)) :
    Nat.card (NumberField.IdeleClassGroup (𝓞 K) K ⧸ (norm (K := K) (L := L)).range) ∣
      Nat.card (NumberField.IdeleClassGroup (𝓞 E) E ⧸ (norm (K := E) (L := M)).range) := by
  exact Subgroup.card_dvd_of_surjective (normQuotientMap_surjective
    (K := K) (L := L) (E := E) (M := M) hcoprime)
theorem card_normQuotient_dvd_mul :
    Nat.card (NumberField.IdeleClassGroup (𝓞 K) K ⧸ (norm (K := K) (L := M)).range) ∣
      Nat.card (NumberField.IdeleClassGroup (𝓞 K) K ⧸ (norm (K := K) (L := L)).range) *
        Nat.card (NumberField.IdeleClassGroup (𝓞 L) L ⧸ (norm (K := L) (L := M)).range) := by
  let A := (norm (K := K) (L := L)).range
  let B := (norm (K := K) (L := M)).range
  have hBA : B ≤ A := by
    rintro _ ⟨x, rfl⟩
    exact ⟨norm (K := L) (L := M) x, norm_norm x⟩
  let f := (norm (K := K) (L := L)).rangeRestrict
  have hmap : ((norm (K := L) (L := M)).range).map f = B.subgroupOf A := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, hy⟩
      exact ⟨y, (norm_norm y).symm.trans (congrArg Subtype.val hy)⟩
    · rintro ⟨y, hy⟩
      exact ⟨norm (K := L) (L := M) y, ⟨y, rfl⟩,
        Subtype.ext ((norm_norm y).trans hy)⟩
  have hdiv : B.relIndex A ∣
      Nat.card (NumberField.IdeleClassGroup (𝓞 L) L ⧸
        (norm (K := L) (L := M)).range) := by
    rw [Subgroup.relIndex, ← hmap, ← Subgroup.index_eq_card]
    exact ((norm (K := L) (L := M)).range).index_map_dvd
      (norm (K := K) (L := L)).rangeRestrict_surjective
  rw [← Subgroup.index_eq_card B, ← Subgroup.index_eq_card A,
    ← Subgroup.relIndex_mul_index hBA]
  simpa only [mul_comm _ A.index] using mul_dvd_mul_right hdiv A.index
end IdeleClassGroup
end SIC
end
end

section
noncomputable section
namespace SIC
namespace Representation
variable {k G A : Type*} [CommRing k] [Group G] [AddCommGroup A] [Module k A]
  (S : Subgroup G) (σ : Representation k S A)
def coindInvariantsEval :
    (Representation.coind S.subtype σ).invariants →ₗ[k] σ.invariants where
  toFun f := ⟨((f : Representation.coindV S.subtype σ) : G → A) 1, by
    apply (σ.mem_invariants _).2
    intro s
    have hs := (Representation.mem_coindV S.subtype σ _).1 f.1.2 s 1
    have hi := ((Representation.coind S.subtype σ).mem_invariants f.1).1 f.2 (s : G)
    have hv := congrArg (fun x : Representation.coindV S.subtype σ => (x : G → A) 1) hi
    change (f.1 : G → A) (1 * (s : G)) = (f.1 : G → A) 1 at hv
    simpa using hs.symm.trans (by simpa using hv)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
variable [Fintype G] [Fintype S]
noncomputable local instance cosetFintype :
    Fintype (Quotient (QuotientGroup.rightRel S)) := Fintype.ofFinite _
private def cosetRep (q : Quotient (QuotientGroup.rightRel S)) : G := by
  classical
  exact if q = Quotient.mk'' (1 : G) then 1 else q.out
omit [Fintype G] [Fintype S] in
private theorem cosetRep_mk (q : Quotient (QuotientGroup.rightRel S)) :
    (Quotient.mk'' (cosetRep S q) : Quotient (QuotientGroup.rightRel S)) = q := by
  classical
  by_cases h : q = Quotient.mk'' (1 : G)
  · simp [cosetRep, h]
  · simp [cosetRep, h]
private def cosetEquiv : S × Quotient (QuotientGroup.rightRel S) ≃ G where
  toFun p := p.1.1 * cosetRep S p.2
  invFun g :=
    let q : Quotient (QuotientGroup.rightRel S) := Quotient.mk'' g
    (⟨g * (cosetRep S q)⁻¹, QuotientGroup.rightRel_apply.mp
      (Quotient.exact (cosetRep_mk S q))⟩, q)
  left_inv := by
    rintro ⟨s, q⟩
    have hq : (Quotient.mk'' (s.1 * cosetRep S q) :
        Quotient (QuotientGroup.rightRel S)) = q := by
      apply Eq.trans (b := (Quotient.mk'' (cosetRep S q) :
        Quotient (QuotientGroup.rightRel S)))
      · exact Quotient.sound (QuotientGroup.rightRel_apply.2 (by simp))
      · exact cosetRep_mk S q
    apply Prod.ext
    · apply Subtype.ext
      dsimp
      rw [hq]
      simp
    · exact hq
  right_inv := by
    intro g
    dsimp
    simp
private def coindSum : Representation.coindV S.subtype σ →ₗ[k] A :=
  (∑ q : Quotient (QuotientGroup.rightRel S),
    (LinearMap.proj (cosetRep S q) : (G → A) →ₗ[k] A)).comp
    (Representation.coindV S.subtype σ).subtype
private theorem coind_norm_one (f : Representation.coindV S.subtype σ) :
    (((Representation.coind S.subtype σ).norm f :
      Representation.coindV S.subtype σ) : G → A) 1 = σ.norm (coindSum S σ f) := by
  let Q := Quotient (QuotientGroup.rightRel S)
  have h₁ : (((Representation.coind S.subtype σ).norm f :
      Representation.coindV S.subtype σ) : G → A) 1 = ∑ g : G, (f : G → A) g := by
    simp only [Representation.norm, LinearMap.sum_apply]
    simp only [Submodule.coe_sum, Finset.sum_apply]
    change (∑ g : G, (f : G → A) (1 * g)) = _
    simp
  have h₂ : (∑ g : G, (f : G → A) g) =
      ∑ q : Q, ∑ s : S, σ s ((f : G → A) (cosetRep S q)) := by
    calc
      _ = ∑ p : S × Q, (f : G → A) ((cosetEquiv S) p) :=
        ((cosetEquiv S).sum_comp (fun g => (f : G → A) g)).symm
      _ = ∑ q : Q, ∑ s : S, σ s ((f : G → A) (cosetRep S q)) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro q _
        apply Finset.sum_congr rfl
        intro s _
        exact (Representation.mem_coindV S.subtype σ _).1 f.2 s (cosetRep S q)
  rw [h₁, h₂]
  simp only [coindSum, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply,
    Submodule.subtype_apply]
  change (∑ q : Q, ∑ s : S, σ s ((f : G → A) (cosetRep S q))) =
    σ.norm (∑ q : Q, (f : G → A) (cosetRep S q))
  simp only [Representation.norm, LinearMap.sum_apply, map_sum]
private def coindDelta : A →ₗ[k] Representation.coindV S.subtype σ := by
  classical
  refine (LinearMap.pi fun g : G => if h : g ∈ S then σ ⟨g, h⟩ else 0).codRestrict _ ?_
  intro a
  apply (Representation.mem_coindV S.subtype σ _).2
  intro s g
  by_cases hg : g ∈ S
  · have hsg : (s : G) * g ∈ S := S.mul_mem s.2 hg
    simp only [LinearMap.pi_apply]
    simpa [hsg, hg, map_mul] using congrArg (fun t : S => σ t a)
      (show (⟨(s : G) * g, hsg⟩ : S) = s * ⟨g, hg⟩ from Subtype.ext rfl)
  · have hsg : ¬(s : G) * g ∈ S := fun h => hg ((S.mul_mem_cancel_left s.2).mp h)
    simp only [LinearMap.pi_apply]
    simp [hsg, hg]
omit [Fintype G] [Fintype S] in
private theorem cosetRep_mem_iff (q : Quotient (QuotientGroup.rightRel S)) :
    cosetRep S q ∈ S ↔ q = Quotient.mk'' (1 : G) := by
  constructor
  · intro h
    calc
      q = Quotient.mk'' (cosetRep S q) := (cosetRep_mk S q).symm
      _ = Quotient.mk'' (1 : G) := Quotient.sound
        (QuotientGroup.rightRel_apply.2 (by simpa using S.inv_mem h))
  · intro h
    subst q
    simp [cosetRep]
omit [Fintype S] in
private theorem coindSum_delta (a : A) : coindSum S σ (coindDelta S σ a) = a := by
  classical
  simp only [coindSum, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply,
    Submodule.subtype_apply]
  change (∑ q : Quotient (QuotientGroup.rightRel S),
    ((coindDelta S σ a : Representation.coindV S.subtype σ) : G → A)
      (cosetRep S q)) = a
  rw [Finset.sum_eq_single (Quotient.mk'' (1 : G))]
  · simp only [coindDelta, cosetRep, ite_true, LinearMap.codRestrict_apply,
      LinearMap.pi_apply, Subgroup.one_mem, dite_true]
    change σ (1 : S) a = a
    simp
  · intro q _ hq
    have h : cosetRep S q ∉ S := fun hs => hq ((cosetRep_mem_iff S q).mp hs)
    simp [coindDelta, h]
  · simp
omit [Fintype G] [Fintype S] in
private theorem coindInvariantsEval_bijective : Function.Bijective (coindInvariantsEval S σ) := by
  constructor
  · intro f g h
    apply Subtype.ext
    apply Subtype.ext
    funext x
    have hf := ((Representation.coind S.subtype σ).mem_invariants f.1).1 f.2 x
    have hg := ((Representation.coind S.subtype σ).mem_invariants g.1).1 g.2 x
    have hfx := congrArg
      (fun v : Representation.coindV S.subtype σ => (v : G → A) 1) hf
    have hgx := congrArg
      (fun v : Representation.coindV S.subtype σ => (v : G → A) 1) hg
    change (f.1 : G → A) (1 * x) = (f.1 : G → A) 1 at hfx
    change (g.1 : G → A) (1 * x) = (g.1 : G → A) 1 at hgx
    simpa using hfx.trans ((congrArg Subtype.val h).trans hgx.symm)
  · intro a
    let v : Representation.coindV S.subtype σ :=
      ⟨fun _ => (a : A), (Representation.mem_coindV S.subtype σ _).2
        (fun s _ => (((σ.mem_invariants a.1).1 a.2 s).symm))⟩
    have hv : v ∈ (Representation.coind S.subtype σ).invariants := by
      apply ((Representation.coind S.subtype σ).mem_invariants v).2
      intro g
      apply Subtype.ext
      funext x
      rfl
    exact ⟨⟨v, hv⟩, rfl⟩
private def coindInvariantsEquiv :
    (Representation.coind S.subtype σ).invariants ≃ₗ[k] σ.invariants :=
  LinearEquiv.ofBijective (coindInvariantsEval S σ) (coindInvariantsEval_bijective S σ)
private theorem coindNormSubmodule_map :
    Submodule.map (coindInvariantsEquiv S σ).toLinearMap
      (normSubmodule (Representation.coind S.subtype σ)) = normSubmodule σ := by
  let ρ := Representation.coind S.subtype σ
  let e : ρ.invariants ≃ₗ[k] σ.invariants := coindInvariantsEquiv S σ
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    obtain ⟨v, hv⟩ : (x : Representation.coindV S.subtype σ) ∈
        LinearMap.range ρ.norm := hx
    change (e x : A) ∈ LinearMap.range σ.norm
    refine ⟨coindSum S σ v, ?_⟩
    change σ.norm (coindSum S σ v) = (e x : A)
    rw [← coind_norm_one S σ v]
    change (((ρ.norm v : Representation.coindV S.subtype σ) : G → A) 1) =
      (x.1 : G → A) 1
    exact congrArg (fun w : Representation.coindV S.subtype σ => (w : G → A) 1) hv
  · rintro y ⟨a, ha⟩
    let v := coindDelta S σ a
    let x : ρ.invariants := ⟨ρ.norm v, (range_norm_le_invariants ρ) ⟨v, rfl⟩⟩
    have hx : x ∈ normSubmodule ρ := ⟨v, rfl⟩
    refine ⟨x, hx, ?_⟩
    apply Subtype.ext
    change (((ρ.norm v : Representation.coindV S.subtype σ) : G → A) 1) = (y : A)
    rw [coind_norm_one S σ, coindSum_delta S σ, ha]
    rfl
def tateZeroCoindEquiv :
    TateZero (Representation.coind S.subtype σ) ≃ₗ[k] TateZero σ := by
  let e := coindInvariantsEquiv S σ
  have h := coindNormSubmodule_map S σ
  exact Submodule.Quotient.equiv (normSubmodule _) (normSubmodule σ) e h
omit [Fintype S] in
private theorem coind_decomp (f : Representation.coindV S.subtype σ) :
    f = ∑ q : Quotient (QuotientGroup.rightRel S),
      (Representation.coind S.subtype σ) (cosetRep S q)⁻¹
        (coindDelta S σ ((f : G → A) (cosetRep S q))) := by
  apply Subtype.ext
  funext t
  simp only [Submodule.coe_sum, Finset.sum_apply]
  symm
  rw [Finset.sum_eq_single (Quotient.mk'' t : Quotient (QuotientGroup.rightRel S))]
  · have hm : t * (cosetRep S (Quotient.mk'' t :
        Quotient (QuotientGroup.rightRel S)))⁻¹ ∈ S :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact
        (cosetRep_mk S (Quotient.mk'' t : Quotient (QuotientGroup.rightRel S))))
    have hc : (f : G → A) t = σ ⟨t * (cosetRep S (Quotient.mk'' t :
        Quotient (QuotientGroup.rightRel S)))⁻¹, hm⟩
        ((f : G → A) (cosetRep S (Quotient.mk'' t :
          Quotient (QuotientGroup.rightRel S)))) := by
      simpa using (Representation.mem_coindV S.subtype σ _).1 f.2
        ⟨t * (cosetRep S (Quotient.mk'' t :
          Quotient (QuotientGroup.rightRel S)))⁻¹, hm⟩
        (cosetRep S (Quotient.mk'' t : Quotient (QuotientGroup.rightRel S)))
    change ((coindDelta S σ ((f : G → A) (cosetRep S (Quotient.mk'' t :
      Quotient (QuotientGroup.rightRel S)))) :
      Representation.coindV S.subtype σ) : G → A)
      (t * (cosetRep S (Quotient.mk'' t :
        Quotient (QuotientGroup.rightRel S)))⁻¹) = (f : G → A) t
    simpa [coindDelta, hm] using hc.symm
  · intro q _ hq
    have hnot : t * (cosetRep S q)⁻¹ ∉ S := by
      intro h
      have heq : (Quotient.mk'' (cosetRep S q) : Quotient (QuotientGroup.rightRel S)) =
          Quotient.mk'' t := Quotient.sound (QuotientGroup.rightRel_apply.2 h)
      exact hq ((cosetRep_mk S q).symm.trans heq)
    change ((coindDelta S σ ((f : G → A) (cosetRep S q)) :
      Representation.coindV S.subtype σ) : G → A)
      (t * (cosetRep S q)⁻¹) = 0
    simp [coindDelta, hnot]
  · simp
omit [Fintype S] in
private theorem coindSum_shift_delta (g : G) (a : A) :
    Representation.Coinvariants.mk σ
      (coindSum S σ ((Representation.coind S.subtype σ) g (coindDelta S σ a))) =
        Representation.Coinvariants.mk σ a := by
  classical
  let qg : Quotient (QuotientGroup.rightRel S) := Quotient.mk'' g⁻¹
  have hmem : cosetRep S qg * g ∈ S := by
    have h := QuotientGroup.rightRel_apply.mp (Quotient.exact (cosetRep_mk S qg))
    simpa only [mul_inv_rev, inv_inv] using S.inv_mem h
  simp only [coindSum, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply,
    Submodule.subtype_apply]
  change Representation.Coinvariants.mk σ
    (∑ q : Quotient (QuotientGroup.rightRel S),
      ((coindDelta S σ a : Representation.coindV S.subtype σ) : G → A)
        (cosetRep S q * g)) = _
  rw [Finset.sum_eq_single qg]
  · simp [coindDelta, hmem, Representation.Coinvariants.mk_self_apply]
  · intro q _ hq
    have hnot : cosetRep S q * g ∉ S := by
      intro h
      have heq : (Quotient.mk'' g⁻¹ : Quotient (QuotientGroup.rightRel S)) =
          Quotient.mk'' (cosetRep S q) :=
        Quotient.sound (QuotientGroup.rightRel_apply.2 (by simpa using h))
      exact hq ((heq.trans (cosetRep_mk S q)).symm)
    simp [coindDelta, hnot]
  · simp
omit [Fintype S] in
private theorem coindSum_shift (g : G) (f : Representation.coindV S.subtype σ) :
    Representation.Coinvariants.mk σ
      (coindSum S σ ((Representation.coind S.subtype σ) g f)) =
        Representation.Coinvariants.mk σ (coindSum S σ f) := by
  let ρ := Representation.coind S.subtype σ
  let C : Representation.coindV S.subtype σ →ₗ[k]
      Representation.Coinvariants σ :=
    (Representation.Coinvariants.mk σ).comp (coindSum S σ)
  have hC (h : G) (a : A) : C (ρ h (coindDelta S σ a)) = C (coindDelta S σ a) := by
    change Representation.Coinvariants.mk σ
      (coindSum S σ (ρ h (coindDelta S σ a))) =
        Representation.Coinvariants.mk σ (coindSum S σ (coindDelta S σ a))
    rw [coindSum_shift_delta S σ, coindSum_delta S σ]
  change C (ρ g f) = C f
  conv_lhs => rw [coind_decomp S σ f]
  conv_rhs => rw [coind_decomp S σ f]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro q _
  calc
    C (ρ g (ρ (cosetRep S q)⁻¹ (coindDelta S σ ((f : G → A) (cosetRep S q))))) =
        C (ρ (g * (cosetRep S q)⁻¹)
          (coindDelta S σ ((f : G → A) (cosetRep S q)))) := by rw [map_mul]; rfl
    _ = C (coindDelta S σ ((f : G → A) (cosetRep S q))) := hC _ _
    _ = C (ρ (cosetRep S q)⁻¹
      (coindDelta S σ ((f : G → A) (cosetRep S q)))) := (hC _ _).symm
omit [Fintype S] in
private theorem coindSum_augmentation :
    Representation.Coinvariants.ker (Representation.coind S.subtype σ) ≤
      (Representation.Coinvariants.ker σ).comap (coindSum S σ) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g, f⟩, rfl⟩
  change coindSum S σ ((Representation.coind S.subtype σ) g f - f) ∈
    Representation.Coinvariants.ker σ
  apply (Representation.Coinvariants.mk_eq_zero σ).1
  simpa only [map_sub, sub_eq_zero] using coindSum_shift S σ g f
omit [Fintype G] [Fintype S] in
private theorem coindDelta_intertwine (s : S) (a : A) :
    (Representation.coind S.subtype σ) (s : G) (coindDelta S σ a) =
      coindDelta S σ (σ s a) := by
  apply Subtype.ext
  funext g
  by_cases hg : g ∈ S
  · have hgs : g * (s : G) ∈ S := S.mul_mem hg s.2
    change ((coindDelta S σ a : Representation.coindV S.subtype σ) : G → A)
      (g * (s : G)) =
        ((coindDelta S σ (σ s a) : Representation.coindV S.subtype σ) : G → A) g
    simpa [coindDelta, hg, hgs, map_mul] using congrArg (fun t : S => σ t a)
      (show (⟨g * (s : G), hgs⟩ : S) = ⟨g, hg⟩ * s from Subtype.ext rfl)
  · have hgs : g * (s : G) ∉ S := fun h => hg ((S.mul_mem_cancel_right s.2).mp h)
    change ((coindDelta S σ a : Representation.coindV S.subtype σ) : G → A)
      (g * (s : G)) =
        ((coindDelta S σ (σ s a) : Representation.coindV S.subtype σ) : G → A) g
    simp [coindDelta, hg, hgs]
omit [Fintype G] [Fintype S] in
private theorem coindDelta_augmentation :
    Representation.Coinvariants.ker σ ≤
      (Representation.Coinvariants.ker
        (Representation.coind S.subtype σ)).comap (coindDelta S σ) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨s, a⟩, rfl⟩
  change coindDelta S σ (σ s a - a) ∈
    Representation.Coinvariants.ker (Representation.coind S.subtype σ)
  rw [map_sub, ← coindDelta_intertwine S σ s a]
  exact Representation.Coinvariants.sub_mem_ker (s : G) (coindDelta S σ a)
omit [Fintype S] in
private theorem coind_sub_delta_sum_mem (f : Representation.coindV S.subtype σ) :
    f - coindDelta S σ (coindSum S σ f) ∈
      Representation.Coinvariants.ker (Representation.coind S.subtype σ) := by
  have hsum : coindSum S σ f = ∑ q : Quotient (QuotientGroup.rightRel S),
      (f : G → A) (cosetRep S q) := by
    simp [coindSum]
  have heq : f - coindDelta S σ (coindSum S σ f) =
      (∑ q : Quotient (QuotientGroup.rightRel S),
        (Representation.coind S.subtype σ) (cosetRep S q)⁻¹
          (coindDelta S σ ((f : G → A) (cosetRep S q)))) -
        coindDelta S σ (∑ q : Quotient (QuotientGroup.rightRel S),
          (f : G → A) (cosetRep S q)) := by
    rw [← coind_decomp S σ f, ← hsum]
  rw [heq, map_sum, ← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro q _
  exact Representation.Coinvariants.sub_mem_ker
    (cosetRep S q)⁻¹ (coindDelta S σ ((f : G → A) (cosetRep S q)))
private theorem coindSum_kerNorm {f : Representation.coindV S.subtype σ}
    (hf : f ∈ LinearMap.ker (Representation.coind S.subtype σ).norm) :
    coindSum S σ f ∈ LinearMap.ker σ.norm := by
  change σ.norm (coindSum S σ f) = 0
  rw [← coind_norm_one S σ f, LinearMap.mem_ker.mp hf]
  rfl
private theorem coindDelta_kerNorm {a : A} (ha : a ∈ LinearMap.ker σ.norm) :
    coindDelta S σ a ∈
      LinearMap.ker (Representation.coind S.subtype σ).norm := by
  let ρ := Representation.coind S.subtype σ
  let v := coindDelta S σ a
  let n : ρ.invariants := ⟨ρ.norm v, (range_norm_le_invariants ρ) ⟨v, rfl⟩⟩
  have hn : coindInvariantsEval S σ n = 0 := by
    apply Subtype.ext
    change (((ρ.norm v : Representation.coindV S.subtype σ) : G → A) 1) = 0
    rw [coind_norm_one S σ, coindSum_delta S σ, LinearMap.mem_ker.mp ha]
  have hzero : n = 0 := (coindInvariantsEval_bijective S σ).1 (by simpa using hn)
  exact congrArg Subtype.val hzero
private def coindKerSum :
    LinearMap.ker (Representation.coind S.subtype σ).norm →ₗ[k]
      LinearMap.ker σ.norm :=
  (coindSum S σ).restrict (fun _ hf => coindSum_kerNorm S σ hf)
private def coindKerDelta :
    LinearMap.ker σ.norm →ₗ[k]
      LinearMap.ker (Representation.coind S.subtype σ).norm :=
  (coindDelta S σ).restrict (fun _ ha => coindDelta_kerNorm S σ ha)
private def tateNegOneQuotMap {H V W : Type*} [Group H] [Fintype H]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Representation k G V) (τ : Representation k H W)
    (f : LinearMap.ker ρ.norm →ₗ[k] LinearMap.ker τ.norm)
    (hf : augmentationSubmodule ρ ≤ (augmentationSubmodule τ).comap f) :
    TateNegOne ρ →ₗ[k] TateNegOne τ :=
  (augmentationSubmodule ρ).mapQ (augmentationSubmodule τ) f hf
private def coindNegMap :
    TateNegOne (Representation.coind S.subtype σ) →ₗ[k] TateNegOne σ :=
  tateNegOneQuotMap (Representation.coind S.subtype σ) σ
    (coindKerSum S σ) (by
      intro x hx
      change (x : Representation.coindV S.subtype σ) ∈
        Representation.Coinvariants.ker
          (Representation.coind S.subtype σ) at hx
      change coindSum S σ (x : Representation.coindV S.subtype σ) ∈
        Representation.Coinvariants.ker σ
      exact coindSum_augmentation S σ hx)
private def coindNegInvMap :
    TateNegOne σ →ₗ[k]
      TateNegOne (Representation.coind S.subtype σ) :=
  tateNegOneQuotMap σ (Representation.coind S.subtype σ)
    (coindKerDelta S σ) (by
      intro x hx
      change (x : A) ∈ Representation.Coinvariants.ker σ at hx
      change coindDelta S σ (x : A) ∈
        Representation.Coinvariants.ker
          (Representation.coind S.subtype σ)
      exact coindDelta_augmentation S σ hx)
private theorem coindNegMap_comp_inv :
    coindNegMap S σ ∘ₗ coindNegInvMap S σ = LinearMap.id := by
  apply TateNegOne.hom_ext
  intro a
  change (Submodule.Quotient.mk (coindKerSum S σ (coindKerDelta S σ a)) :
    TateNegOne σ) = Submodule.Quotient.mk a
  congr 1
  apply Subtype.ext
  exact coindSum_delta S σ (a : A)
private theorem coindNegInvMap_comp :
    coindNegInvMap S σ ∘ₗ coindNegMap S σ = LinearMap.id := by
  apply TateNegOne.hom_ext
  intro f
  apply (Submodule.Quotient.eq _).2
  change coindDelta S σ (coindSum S σ (f : Representation.coindV S.subtype σ)) -
    (f : Representation.coindV S.subtype σ) ∈
    Representation.Coinvariants.ker (Representation.coind S.subtype σ)
  simpa only [neg_sub] using
    (Representation.Coinvariants.ker
      (Representation.coind S.subtype σ)).neg_mem
        (coind_sub_delta_sum_mem S σ (f : Representation.coindV S.subtype σ))
def tateNegOneCoindEquiv :
    TateNegOne (Representation.coind S.subtype σ) ≃ₗ[k] TateNegOne σ := by
  exact LinearEquiv.ofLinearMap (coindNegMap S σ) (coindNegInvMap S σ)
    (coindNegMap_comp_inv S σ) (coindNegInvMap_comp S σ)
def tateZeroEquivOfCoind {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : Representation k G V}
    (e : ρ.Equiv (Representation.coind S.subtype σ)) :
    TateZero ρ ≃ₗ[k] TateZero σ := by
  exact (tateZeroEquiv e).trans (tateZeroCoindEquiv S σ)
def tateNegOneEquivOfCoind {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : Representation k G V}
    (e : ρ.Equiv (Representation.coind S.subtype σ)) :
    TateNegOne ρ ≃ₗ[k] TateNegOne σ := by
  exact (tateNegOneEquiv e).trans (tateNegOneCoindEquiv S σ)
namespace PermutedFamily
variable {H ι : Type*} [Group H] [Fintype H] [MulAction G ι]
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (F : PermutedFamily k G ι V)
def tateZeroEquivOfFiber (i : ι) (htrans : ∀ j, ∃ g : G, g • i = j)
    (τ : Representation k H (V i))
    (e : MulAction.stabilizer G i ≃* H)
    (hF : F.fiber i = τ.comp e.toMonoidHom) :
    TateZero F.sections ≃ₗ[k] TateZero τ := by
  letI : Fintype (MulAction.stabilizer G i) := Fintype.ofFinite _
  exact (tateZeroEquivOfCoind (MulAction.stabilizer G i) (F.fiber i)
    (F.coindEquiv i htrans)).trans (by
      rw [hF]
      exact tateZeroCompEquiv τ e)
def tateNegOneEquivOfFiber (i : ι) (htrans : ∀ j, ∃ g : G, g • i = j)
    (τ : Representation k H (V i))
    (e : MulAction.stabilizer G i ≃* H)
    (hF : F.fiber i = τ.comp e.toMonoidHom) :
    TateNegOne F.sections ≃ₗ[k] TateNegOne τ := by
  letI : Fintype (MulAction.stabilizer G i) := Fintype.ofFinite _
  exact (tateNegOneEquivOfCoind (MulAction.stabilizer G i) (F.fiber i)
    (F.coindEquiv i htrans)).trans (by
      rw [hF]
      exact tateNegOneCompEquiv τ e)
theorem herbrandQuotient_sections (i : ι) (htrans : ∀ j, ∃ g : G, g • i = j)
    (τ : Representation k H (V i))
    (e : MulAction.stabilizer G i ≃* H)
    (hF : F.fiber i = τ.comp e.toMonoidHom) :
    herbrandQuotient F.sections = herbrandQuotient τ :=
  herbrandQuotient_eq_of_equivs _ _
    (F.tateZeroEquivOfFiber i htrans τ e hF).toEquiv
    (F.tateNegOneEquivOfFiber i htrans τ e hF).toEquiv
end PermutedFamily
end Representation
end SIC
end
end
