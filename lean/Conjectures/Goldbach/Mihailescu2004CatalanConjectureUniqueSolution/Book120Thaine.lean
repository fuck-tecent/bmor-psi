import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book118GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book119GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Support

-- Catalan.Density.HClassQuotient
section
open NumberField
noncomputable section
namespace Catalan.A3

lemma exists_unramifiedAbelianQ_classQuotient_degree (p q : ℕ) :
    ∃ J : IntermediateField (F p) Omega,
      UnramifiedAbelianQ p q J ∧
      Nat.card (ClassGroup (𝓞 (F p)) ⧸ UnitQuotient.qPowers (ClassGroup (𝓞 (F p))) q) =
        Module.finrank (F p) J := by
  let L := GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassField (F p)
  let instFieldL : Field L := inferInstance
  let instAlgebraFL : Algebra (F p) L :=
    GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassFieldAlgebraOverOriginal (F p)
  let instModuleFL : Module (F p) L := instAlgebraFL.toModule
  have instFiniteFL : FiniteDimensional (F p) L :=
    GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassFieldFiniteDimensionalOverOriginal (F p)
  have instNumberFieldL : NumberField L := NumberField.of_module_finite (F p) L
  let e : (L ≃ₐ[F p] L) ≃* ClassGroup (𝓞 (F p)) :=
    GlobalClassFieldTheory.GlobalClassFields.arithmeticSmallHilbertClassFieldGaloisEquivClassGroupOverOriginal
      (K := F p)
  obtain ⟨S, hS, hpow, ⟨eS⟩⟩ := FieldTower.exists_intermediateField_of_galois_power_quotient
    (F p) L (ClassGroup (𝓞 (F p))) e q
  let instFieldS : Field S := IntermediateField.toField S
  let instAlgebraFS : Algebra (F p) S := S.toSubalgebra.algebra
  let instModuleFS : Module (F p) S := instAlgebraFS.toModule
  have instAbelianS : IsAbelianGalois (F p) S := hS
  have hunram : IsEverywhereUnramified (F p) S :=
    IsEverywhereUnramified.bot (k := F p) (K := S) (F := L)
      (GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassField_isEverywhereUnramified
        (K := F p))
  obtain ⟨J, hJ, ⟨eJ⟩⟩ := exists_unramifiedAbelianQ_model p q S hpow hunram.finitePlaces
  refine ⟨J, hJ, ?_⟩
  calc
    Nat.card (ClassGroup (𝓞 (F p)) ⧸ UnitQuotient.qPowers (ClassGroup (𝓞 (F p))) q) =
        Nat.card (S ≃ₐ[F p] S) := (Nat.card_congr eS.toEquiv).symm
    _ = Module.finrank (F p) S := IsGalois.card_aut_eq_finrank (F p) S
    _ = Module.finrank (F p) J := eJ.toLinearEquiv.finrank_eq

lemma classGroupModQToHGal_injective (p q : ℕ) (hq : Odd q) :
    Function.Injective (classGroupModQToHGal p q hq) := by
  have instFiniteH : FiniteDimensional (F p) (Hsub p q) := finiteDimensional_Hsub p q hq
  have instGaloisH : IsGalois (F p) (Hsub p q) := isGalois_Hsub p q
  obtain ⟨J, hJ, hcard⟩ := exists_unramifiedAbelianQ_classQuotient_degree p q
  have hle : Nat.card (ClassGroup (𝓞 (F p)) ⧸ UnitQuotient.qPowers (ClassGroup (𝓞 (F p))) q) ≤
      Nat.card (Hsub p q ≃ₐ[F p] Hsub p q) := by
    rw [hcard, IsGalois.card_aut_eq_finrank (F p) (Hsub p q)]
    exact IntermediateField.finrank_le_of_le_right (K := F p)
      (F := J) (E := Hsub p q) (le_sSup hJ)
  exact ((classGroupModQToHGal_surjective p q hq).bijective_of_nat_card_le hle).1

def classGroupModQEquivHGal (p q : ℕ) (hq : Odd q) :
    (ClassGroup (𝓞 (F p)) ⧸ UnitQuotient.qPowers (ClassGroup (𝓞 (F p))) q) ≃*
      (Hsub p q ≃ₐ[F p] Hsub p q) :=
  MulEquiv.ofBijective (classGroupModQToHGal p q hq)
    ⟨classGroupModQToHGal_injective p q hq, classGroupModQToHGal_surjective p q hq⟩

lemma classGroupModQEquivHGal_mk (p q : ℕ) (hq : Odd q) (c : ClassGroup (𝓞 (F p))) :
    classGroupModQEquivHGal p q hq (QuotientGroup.mk c) = classGroupToHGal p q hq c := rfl

lemma classGroupToHGal_eq_one_iff (p q : ℕ) (hq : Odd q) (c : ClassGroup (𝓞 (F p))) :
    classGroupToHGal p q hq c = 1 ↔ c ∈ UnitQuotient.qPowers (ClassGroup (𝓞 (F p))) q := by
  change classGroupModQEquivHGal p q hq (QuotientGroup.mk c) = 1 ↔ _
  rw [← (classGroupModQEquivHGal p q hq).map_one,
    (classGroupModQEquivHGal p q hq).injective.eq_iff]
  exact QuotientGroup.eq_one_iff c

lemma classGroupToHGal_ker (p q : ℕ) (hq : Odd q) :
    (classGroupToHGal p q hq).ker = UnitQuotient.qPowers (ClassGroup (𝓞 (F p))) q := by
  ext c
  exact classGroupToHGal_eq_one_iff p q hq c

end Catalan.A3
end
end


-- Catalan.Density.ClassGroupLinear
section
open NumberField
noncomputable section
namespace Catalan.A3
variable (p q : ℕ) [Fact q.Prime]
noncomputable local instance instanceClassGroupLinear1HGalCommGroup :
    CatalanProofSupport.instanceType (@HGalCommGroup) := @HGalCommGroup

noncomputable local instance instanceClassGroupLinear2HGalModule :
    CatalanProofSupport.instanceType (@HGalModule) := @HGalModule


def classGroupModQLinearEquivHGal (hq : Odd q) :
    UnitQuotient.PowerQuotient (ClassGroup (𝓞 (F p))) q ≃ₗ[ZMod q]
      Additive (Hsub p q ≃ₐ[F p] Hsub p q) := by
  let e := (classGroupModQEquivHGal p q hq).toAdditive
  exact LinearEquiv.ofBijective (e.toAddMonoidHom.toZModLinearMap q) e.bijective

lemma classGroupModQLinearEquivHGal_powerClass (hq : Odd q) (c : ClassGroup (𝓞 (F p))) :
    classGroupModQLinearEquivHGal p q hq (UnitQuotient.powerClass q c) =
      Additive.ofMul (classGroupToHGal p q hq c) := rfl

end Catalan.A3
end
end


-- Catalan.Density.CyclicPrimeClasses
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.A3
variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
noncomputable local instance instanceCyclicPrimeClasses1TGalCommGroup :
    CatalanProofSupport.instanceType (@TGalCommGroup) := @TGalCommGroup

noncomputable local instance instanceCyclicPrimeClasses2TGalModule :
    CatalanProofSupport.instanceType (@TGalModule) := @TGalModule

noncomputable local instance instanceCyclicPrimeClasses3HGalCommGroup :
    CatalanProofSupport.instanceType (@HGalCommGroup) := @HGalCommGroup

noncomputable local instance instanceCyclicPrimeClasses4HGalModule :
    CatalanProofSupport.instanceType (@HGalModule) := @HGalModule

noncomputable local instance instanceCyclicPrimeClasses5KummerGalCommGroup :
    CatalanProofSupport.instanceType (@kummerGalCommGroup) := @kummerGalCommGroup

noncomputable local instance instanceCyclicPrimeClasses6KummerGalModule :
    CatalanProofSupport.instanceType (@kummerGalModule) := @kummerGalModule


def cyclicPrimeClasses (hq : Odd q) (tau : Msub p q ≃ₐ[Bsub p q] Msub p q)
    (S : Finset ℕ) : Set (UnitQuotient.PowerQuotient (ClassGroup (𝓞 (F p))) q) :=
  {c | ∃ (sigmaB : T p q ≃ₐ[Bsub p q] T p q) (rho : Msub p q ≃ₐ[ℚ] Msub p q)
      (ell : ℕ) (P : Ideal (𝓞 (T p q))) (a : ℕ) (v : HeightOneSpectrum (𝓞 (F p))),
    Selector p q (sigmaB.restrictScalars ℚ) ∧
    restrictTToM p q sigmaB = conjugateKummer p q (Fact.out : p.Prime).pos rho tau ∧
    ell.Prime ∧ ell ∉ S ∧ ell ≠ p ∧ ell ≠ q ∧ 0 < a ∧ a < q ∧
    IsArithmeticFrob ell P ((sigmaB.restrictScalars ℚ) ^ a) ∧
    v.asIdeal = P.under (𝓞 (F p)) ∧ Nat.card (𝓞 (F p) ⧸ v.asIdeal) = ell ∧
    Subgroup.zpowers
      (classGroupToHGal p q hq (ClassGroup.mk (F p) (FractionalIdealGroup.prime v))) =
        Subgroup.zpowers (restrictTToH p q sigmaB) ∧
    c = UnitQuotient.powerClass q (ClassGroup.mk (F p) (FractionalIdealGroup.prime v))}

omit [Fact p.Prime] [Fact q.Prime] in
private lemma cyclic_prime_span_image_top
    {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (A : Set M) (hA : Submodule.span R A = ⊤) :
    Submodule.span R (f '' A) = ⊤ := by
  rw [← Submodule.map_span, hA, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr hf

omit [Fact p.Prime] [Fact q.Prime] in
private lemma additive_mem_of_mem_zpowers
    {R G : Type*} [Ring R] [CommGroup G] [Module R (Additive G)]
    (W : Submodule R (Additive G)) {g h : G}
    (hh : Additive.ofMul h ∈ W) (hg : g ∈ Subgroup.zpowers h) :
    Additive.ofMul g ∈ W := by
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  exact W.toAddSubgroup.zsmul_mem hh i

lemma exists_cyclic_prime_class_generators
    (hp7 : 7 ≤ p) (hq2 : q ≠ 2) (hdegree : ¬ q ∣ (p - 1) / 2)
    (hq : Odd q) (S : Finset ℕ) :
    ∃ (gamma : G p (F p)) (tau : Msub p q ≃ₐ[Bsub p q] Msub p q),
      (∀ g : G p (F p), g ∈ Subgroup.zpowers gamma) ∧ tau ≠ 1 ∧
      Function.Surjective
        (LinearMap.toSpanSingleton (Polynomial (ZMod q))
          (Module.AEval' ((UnitModule.unitRepresentation p (F p) q).dual gamma))
          (Module.AEval'.of ((UnitModule.unitRepresentation p (F p) q).dual gamma)
            (kummerFunctional p q tau))) ∧
      Submodule.span (ZMod q) (cyclicPrimeClasses p q hq tau S) = ⊤ := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨gamma, tau, hgamma, htau, hcyc, hfamily⟩ :=
    exists_cyclic_selector_family p q hp7 hq2 hdegree
  refine ⟨gamma, tau, hgamma, htau, hcyc, ?_⟩
  let A : Set (Additive (T p q ≃ₐ[Bsub p q] T p q)) :=
    {s | Selector p q ((Additive.toMul s).restrictScalars ℚ) ∧
      ∃ rho : Msub p q ≃ₐ[ℚ] Msub p q,
        restrictTToM p q (Additive.toMul s) = conjugateKummer p q hp rho tau}
  have hA : Submodule.span (ZMod q) A = ⊤ := hfamily
  let E := classGroupModQLinearEquivHGal p q hq
  let f : Additive (T p q ≃ₐ[Bsub p q] T p q) →ₗ[ZMod q]
      UnitQuotient.PowerQuotient (ClassGroup (𝓞 (F p))) q :=
    E.symm.toLinearMap.comp (TToHLinear p q)
  have hf : Function.Surjective f :=
    E.symm.surjective.comp (TToHLinear_surjective p q hq)
  have himage : Submodule.span (ZMod q) (f '' A) = ⊤ :=
    cyclic_prime_span_image_top f hf A hA
  let W := Submodule.span (ZMod q) (cyclicPrimeClasses p q hq tau S)
  change W = ⊤
  apply top_unique
  rw [← himage]
  apply Submodule.span_le.mpr
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨hSel, rho, hrM⟩ := hs
  let sigmaB : T p q ≃ₐ[Bsub p q] T p q := Additive.toMul s
  obtain ⟨ell, hell, havoid, P, a, v, ha0, haq, hfrob, hv, hnorm, hcycle⟩ :=
    exists_prime_class_of_selector_avoiding p q hp hq sigmaB hSel (insert p (insert q S))
  have havoid' : ell ≠ p ∧ ell ≠ q ∧ ell ∉ S := by
    simpa only [Finset.mem_insert, not_or] using havoid
  let c : UnitQuotient.PowerQuotient (ClassGroup (𝓞 (F p))) q :=
    UnitQuotient.powerClass q (ClassGroup.mk (F p) (FractionalIdealGroup.prime v))
  have hc : c ∈ cyclicPrimeClasses p q hq tau S := by
    exact ⟨sigmaB, rho, ell, P, a, v, hSel, hrM, hell, havoid'.2.2,
      havoid'.1, havoid'.2.1, ha0, haq, hfrob, hv, hnorm, hcycle, rfl⟩
  have hcW : c ∈ W := Submodule.subset_span hc
  have hEc : E c = Additive.ofMul
      (classGroupToHGal p q hq (ClassGroup.mk (F p) (FractionalIdealGroup.prime v))) :=
    classGroupModQLinearEquivHGal_powerClass p q hq _
  have hbase : Additive.ofMul
      (classGroupToHGal p q hq (ClassGroup.mk (F p) (FractionalIdealGroup.prime v))) ∈
      W.comap E.symm.toLinearMap := by
    change E.symm (Additive.ofMul
      (classGroupToHGal p q hq (ClassGroup.mk (F p) (FractionalIdealGroup.prime v)))) ∈ W
    rw [← hEc, E.symm_apply_apply]
    exact hcW
  have hmem : restrictTToH p q sigmaB ∈
      Subgroup.zpowers (classGroupToHGal p q hq
        (ClassGroup.mk (F p) (FractionalIdealGroup.prime v))) := by
    rw [hcycle]
    exact Subgroup.mem_zpowers _
  have hresult := additive_mem_of_mem_zpowers (W.comap E.symm.toLinearMap) hbase hmem
  exact hresult

end Catalan.A3
end
end


-- Catalan.Density.SeparatingPrimeClasses
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.A3
variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

def separatingPrimeClasses (S : Finset ℕ) :
    Set (UnitQuotient.PowerQuotient (ClassGroup (𝓞 (F p))) q) :=
  {c | ∃ (ell : ℕ) (v : HeightOneSpectrum (𝓞 (F p))) (red : 𝓞 (F p) →+* ZMod ell),
    ell.Prime ∧ ell ∉ S ∧ ell ≠ p ∧ ell ≠ q ∧ q ∣ ell - 1 ∧
    Nat.card (𝓞 (F p) ⧸ v.asIdeal) = ell ∧ Function.Surjective red ∧
    RingHom.ker red = v.asIdeal ∧
    (∀ u : (𝓞 (F p))ˣ,
      (∀ g : G p (F p), ∃ w : (ZMod ell)ˣ,
        w ^ q = Units.map red.toMonoidHom (Circular.unitAction p (F p) g u)) →
      ∃ w : (𝓞 (F p))ˣ, w ^ q = u) ∧
    c = UnitQuotient.powerClass q (ClassGroup.mk (F p) (FractionalIdealGroup.prime v))}

lemma separatingPrimeClasses_span
    (hp7 : 7 ≤ p) (hq2 : q ≠ 2) (hdegree : ¬ q ∣ (p - 1) / 2) (S : Finset ℕ) :
    Submodule.span (ZMod q) (separatingPrimeClasses p q S) = ⊤ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : Odd q := (Fact.out : q.Prime).odd_of_ne_two hq2
  obtain ⟨gamma, tau, _, _, hcyc, hspan⟩ :=
    exists_cyclic_prime_class_generators p q hp7 hq2 hdegree hq S
  apply top_unique
  rw [← hspan]
  apply Submodule.span_mono
  intro c hc
  obtain ⟨sigmaB, rho, ell, P, a, v, _, hM, hell, havoid, hellp, hellq,
    ha0, haq, hfrob, hv, hnorm, _, hc⟩ := hc
  obtain ⟨red, hsurj, hker⟩ := exists_residueHom_to_zmod (𝓞 (F p)) v.asIdeal ell hell hnorm
  have hfrob' : IsArithmeticFrob ell P ((sigmaB ^ a).restrictScalars ℚ) := by
    have heq : (sigmaB ^ a).restrictScalars ℚ = (sigmaB.restrictScalars ℚ) ^ a :=
      (AlgEquiv.restrictScalarsHom ℚ).map_pow sigmaB a
    rw [heq]
    exact hfrob
  have hqdiv : q ∣ ell - 1 := q_dvd_ell_sub_one_of_B_frobenius p q hq ell hell
    hellq.symm P (sigmaB ^ a) hfrob'
  refine ⟨ell, v, red, hell, havoid, hellp, hellq, hqdiv, hnorm, hsurj, hker, ?_, hc⟩
  intro u hu
  apply unit_qth_power_of_cyclic_prime_residues p q hp hq gamma tau hcyc sigmaB rho hM
    ell hell hellq.symm P a ha0 haq hfrob u
  intro g
  have hg := (Kummer.residue_power_iff_of_surjective (𝓞 (F p)) (ZMod ell) red hsurj
    v.asIdeal hker q (Circular.unitAction p (F p) g u)).mpr (hu g)
  rw [← hv]
  exact hg

end Catalan.A3
end
end


-- Catalan.Density.UnitResidueCoordinates
section
open NumberField
open scoped BigOperators
noncomputable section
namespace Catalan.A3
variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
local instance unitResidueGalFintype : Fintype (G p (F p)) := Fintype.ofFinite _

def unitResidueFunctional (ell : ℕ) (red : 𝓞 (F p) →+* ZMod ell)
    (e : UnitQuotient.PowerQuotient (ZMod ell)ˣ q ≃ₗ[ZMod q] ZMod q) :
    Module.Dual (ZMod q) (UnitQuotient.PowerQuotient (𝓞 (F p))ˣ q) :=
  e.toLinearMap.comp (UnitQuotient.powerMap q (Units.map red.toMonoidHom))

def unitResidueCoordinates (ell : ℕ) (red : 𝓞 (F p) →+* ZMod ell)
    (e : UnitQuotient.PowerQuotient (ZMod ell)ˣ q ≃ₗ[ZMod q] ZMod q) :
    UnitQuotient.PowerQuotient (𝓞 (F p))ˣ q →ₗ[ZMod q] (G p (F p) → ZMod q) :=
  Residue.inverseOrbitMap (UnitModule.unitRepresentation p (F p) q)
    (unitResidueFunctional p q ell red e)

omit [Fact p.Prime] in
lemma unitResidueCoordinates_powerClass (ell : ℕ) (red : 𝓞 (F p) →+* ZMod ell)
    (e : UnitQuotient.PowerQuotient (ZMod ell)ˣ q ≃ₗ[ZMod q] ZMod q)
    (u : (𝓞 (F p))ˣ) (g : G p (F p)) :
    unitResidueCoordinates p q ell red e (UnitQuotient.powerClass q u) g =
      e (UnitQuotient.powerClass q (Units.map red.toMonoidHom
        (Circular.unitAction p (F p) g⁻¹ u))) := by
  change e (UnitQuotient.powerMap q (Units.map red.toMonoidHom)
    (UnitQuotient.powerMap q (Circular.unitAction p (F p) g⁻¹)
      (UnitQuotient.powerClass q u))) = _
  rw [UnitQuotient.powerMap_apply, UnitQuotient.powerMap_apply]

omit [Fact p.Prime] in
lemma unitResidueCoordinates_equivariant (ell : ℕ) (red : 𝓞 (F p) →+* ZMod ell)
    (e : UnitQuotient.PowerQuotient (ZMod ell)ˣ q ≃ₗ[ZMod q] ZMod q)
    (sigma : G p (F p)) (z : UnitQuotient.PowerQuotient (𝓞 (F p))ˣ q) (g : G p (F p)) :
    unitResidueCoordinates p q ell red e (UnitModule.unitRepresentation p (F p) q sigma z) g =
      unitResidueCoordinates p q ell red e z (sigma⁻¹ * g) :=
  Residue.inverseOrbitMap_equivariant _ _ sigma z g

omit [Fact p.Prime] in
lemma unitResidueCoordinates_injective (ell : ℕ) (red : 𝓞 (F p) →+* ZMod ell)
    (e : UnitQuotient.PowerQuotient (ZMod ell)ˣ q ≃ₗ[ZMod q] ZMod q)
    (hsep : ∀ u : (𝓞 (F p))ˣ,
      (∀ g : G p (F p), ∃ w : (ZMod ell)ˣ,
        w ^ q = Units.map red.toMonoidHom (Circular.unitAction p (F p) g u)) →
      ∃ w : (𝓞 (F p))ˣ, w ^ q = u) :
    Function.Injective (unitResidueCoordinates p q ell red e) := by
  apply (injective_iff_map_eq_zero (unitResidueCoordinates p q ell red e)).mpr
  intro z hz
  induction z using QuotientGroup.induction_on with
  | _ u =>
    have hu : ∃ w : (𝓞 (F p))ˣ, w ^ q = u := hsep u (by
      intro g
      have h := congrFun hz g⁻¹
      change unitResidueCoordinates p q ell red e (UnitQuotient.powerClass q u) g⁻¹ = 0 at h
      rw [unitResidueCoordinates_powerClass, inv_inv] at h
      have hzero : UnitQuotient.powerClass q
          (Units.map red.toMonoidHom (Circular.unitAction p (F p) g u)) = 0 := by
        apply e.injective
        simpa only [map_zero] using h
      change (QuotientGroup.mk (Units.map red.toMonoidHom (Circular.unitAction p (F p) g u)) :
        (ZMod ell)ˣ ⧸ UnitQuotient.qPowers (ZMod ell)ˣ q) = 1 at hzero
      exact (QuotientGroup.eq_one_iff _).mp hzero)
    change (QuotientGroup.mk u : (𝓞 (F p))ˣ ⧸ UnitQuotient.qPowers (𝓞 (F p))ˣ q) = 1
    exact (QuotientGroup.eq_one_iff u).mpr hu

lemma unitResidueCoordinates_range (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (ell : ℕ) (red : 𝓞 (F p) →+* ZMod ell)
    (e : UnitQuotient.PowerQuotient (ZMod ell)ˣ q ≃ₗ[ZMod q] ZMod q)
    (hsep : ∀ u : (𝓞 (F p))ˣ,
      (∀ g : G p (F p), ∃ w : (ZMod ell)ˣ,
        w ^ q = Units.map red.toMonoidHom (Circular.unitAction p (F p) g u)) →
      ∃ w : (𝓞 (F p))ˣ, w ^ q = u) :
    LinearMap.range (unitResidueCoordinates p q ell red e) =
      Residue.sumZero (ZMod q) (G p (F p)) :=
  Residue.inverseOrbitMap_range_eq_sumZero _ _
    (unitResidueCoordinates_injective p q ell red e hsep)
    (F_unit_norm_zero p q hp2 hq2) (F_unit_finrank_add_one p q hp2 hq2)

lemma exists_unit_augmentation_coordinates (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hdegree : ¬ q ∣ (p - 1) / 2) (ell : ℕ) (red : 𝓞 (F p) →+* ZMod ell)
    (e : UnitQuotient.PowerQuotient (ZMod ell)ˣ q ≃ₗ[ZMod q] ZMod q)
    (hsep : ∀ u : (𝓞 (F p))ˣ,
      (∀ g : G p (F p), ∃ w : (ZMod ell)ˣ,
        w ^ q = Units.map red.toMonoidHom (Circular.unitAction p (F p) g u)) →
      ∃ w : (𝓞 (F p))ˣ, w ^ q = u) :
    ∃ u : (𝓞 (F p))ˣ, ∀ g : G p (F p),
      unitResidueCoordinates p q ell red e (UnitQuotient.powerClass q u) g =
        (1 : MonoidAlgebra (ZMod q) (G p (F p))).coeff g -
          (Fintype.card (G p (F p)) : ZMod q)⁻¹ := by
  classical
  have hn : (Fintype.card (G p (F p)) : ZMod q) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff (Fintype.card (G p (F p))) q).mp hz
    rw [← Nat.card_eq_fintype_card, card_gal_F p Fact.out hp2] at hd
    exact hdegree hd
  let a : G p (F p) → ZMod q := fun g =>
    (1 : MonoidAlgebra (ZMod q) (G p (F p))).coeff g -
      (Fintype.card (G p (F p)) : ZMod q)⁻¹
  have hone : (∑ g : G p (F p),
      (1 : MonoidAlgebra (ZMod q) (G p (F p))).coeff g) = 1 := by
    simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have ha : a ∈ Residue.sumZero (ZMod q) (G p (F p)) := by
    rw [Residue.mem_sumZero]
    dsimp only [a]
    calc
      (∑ g : G p (F p),
          ((1 : MonoidAlgebra (ZMod q) (G p (F p))).coeff g -
            (Fintype.card (G p (F p)) : ZMod q)⁻¹)) =
          (∑ g : G p (F p),
            (1 : MonoidAlgebra (ZMod q) (G p (F p))).coeff g) -
          ∑ _ : G p (F p), (Fintype.card (G p (F p)) : ZMod q)⁻¹ := by
        exact Finset.sum_sub_distrib
          (s := Finset.univ)
          (fun g : G p (F p) =>
            (1 : MonoidAlgebra (ZMod q) (G p (F p))).coeff g)
          (fun _ : G p (F p) => (Fintype.card (G p (F p)) : ZMod q)⁻¹)
      _ = 1 -
          (Fintype.card (G p (F p)) : ℕ) •
            (Fintype.card (G p (F p)) : ZMod q)⁻¹ := by
        rw [hone, Finset.sum_const, Finset.card_univ]
      _ = 0 := by
        rw [nsmul_eq_mul, mul_inv_cancel₀ hn, sub_self]
  have harange : a ∈ LinearMap.range (unitResidueCoordinates p q ell red e) := by
    rw [unitResidueCoordinates_range p q hp2 hq2 ell red e hsep]
    exact ha
  obtain ⟨z, hz⟩ := harange
  induction z using QuotientGroup.induction_on with
  | _ u =>
    refine ⟨u, ?_⟩
    intro g
    exact congrFun hz g

end Catalan.A3
end
end


-- Catalan.Thaine.UnitResidueExponents
section
open NumberField
open scoped BigOperators
noncomputable section
namespace Catalan.A3
variable (p q : ℕ) [Fact q.Prime]
local instance unitExponentGalFintype : Fintype (G p (F p)) := Fintype.ofFinite _

lemma unitResidueCoordinates_integralUnitPow
    (ell : ℕ) (red : 𝓞 (F p) →+* ZMod ell)
    (e : UnitQuotient.PowerQuotient (ZMod ell)ˣ q ≃ₗ[ZMod q] ZMod q)
    (u : (𝓞 (F p))ˣ) (b : ZMod q)
    (hu : ∀ g : G p (F p),
      unitResidueCoordinates p q ell red e (UnitQuotient.powerClass q u) g =
        (1 : MonoidAlgebra (ZMod q) (G p (F p))).coeff g - b)
    (Theta : R p (F p)) (g : G p (F p)) :
    unitResidueCoordinates p q ell red e
      (UnitQuotient.powerClass q (UnitModule.integralUnitPow p (F p) u Theta)) g =
        (Theta.coeff g : ZMod q) - (weight p (F p) Theta : ZMod q) * b := by
  rw [UnitModule.powerClass_integralUnitPow]
  have h := Residue.inverseOrbitMap_canonical_action
    (UnitModule.unitRepresentation p (F p) q) (unitResidueFunctional p q ell red e)
    (UnitQuotient.powerClass q u) b hu (Runge.reduceFull p (F p) q Theta) g
  simpa only [unitResidueCoordinates, Runge.reduceFull, MonoidAlgebra.coeff_mapRingHom, Int.coe_castRingHom,
    weight_eq_sum, Int.cast_sum] using h

lemma unit_residue_exponents_of_canonical
    (ell : ℕ) (red : 𝓞 (F p) →+* ZMod ell)
    (e : UnitQuotient.PowerQuotient (ZMod ell)ˣ q ≃ₗ[ZMod q] ZMod q)
    (s : (ZMod ell)ˣ) (hs : e (UnitQuotient.powerClass q s) = 1)
    (u : (𝓞 (F p))ˣ) (b : ZMod q)
    (hu : ∀ g : G p (F p),
      unitResidueCoordinates p q ell red e (UnitQuotient.powerClass q u) g =
        (1 : MonoidAlgebra (ZMod q) (G p (F p))).coeff g - b)
    (Theta : R p (F p)) (hw : (weight p (F p) Theta : ZMod q) = 0)
    (g : G p (F p)) :
    ∃ w : (ZMod ell)ˣ,
      Units.map red.toMonoidHom (Circular.unitAction p (F p) g⁻¹
        (UnitModule.integralUnitPow p (F p) u Theta)) = s ^ (Theta.coeff g) * w ^ q := by
  apply (Residue.coordinate_eq_iff_power_error q e s hs _ _).mp
  rw [← unitResidueCoordinates_powerClass,
    unitResidueCoordinates_integralUnitPow p q ell red e u b hu Theta g,
    hw, zero_mul]
  simp

lemma exists_unit_residue_exponent_generator [Fact p.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hdegree : ¬ q ∣ (p - 1) / 2)
    (ell : ℕ) (red : 𝓞 (F p) →+* ZMod ell)
    (e : UnitQuotient.PowerQuotient (ZMod ell)ˣ q ≃ₗ[ZMod q] ZMod q)
    (s : (ZMod ell)ˣ) (hs : e (UnitQuotient.powerClass q s) = 1)
    (hsep : ∀ u : (𝓞 (F p))ˣ,
      (∀ g : G p (F p), ∃ w : (ZMod ell)ˣ,
        w ^ q = Units.map red.toMonoidHom (Circular.unitAction p (F p) g u)) →
      ∃ w : (𝓞 (F p))ˣ, w ^ q = u) :
    ∃ u : (𝓞 (F p))ˣ, ∀ Theta : R p (F p),
      (weight p (F p) Theta : ZMod q) = 0 → ∀ g : G p (F p),
        ∃ w : (ZMod ell)ˣ,
          Units.map red.toMonoidHom (Circular.unitAction p (F p) g⁻¹
            (UnitModule.integralUnitPow p (F p) u Theta)) = s ^ (Theta.coeff g) * w ^ q := by
  obtain ⟨u, hu⟩ := exists_unit_augmentation_coordinates p q hp2 hq2 hdegree ell red e hsep
  refine ⟨u, fun Theta hw g => ?_⟩
  exact unit_residue_exponents_of_canonical p q ell red e s hs u
    (Fintype.card (G p (F p)) : ZMod q)⁻¹ hu Theta hw g

end Catalan.A3
end
end


-- Catalan.Thaine.ResidueCoordinateSquare
section
open NumberField
noncomputable section
namespace Catalan.Thaine

lemma twice_unitResidueCoordinate_of_residue_power
    (p q ell : ℕ) [Fact q.Prime]
    (red : 𝓞 (A3.F p) →+* ZMod ell)
    (e : UnitQuotient.PowerQuotient (ZMod ell)ˣ q ≃ₗ[ZMod q] ZMod q)
    (s : (ZMod ell)ˣ) (hs : e (UnitQuotient.powerClass q s) = 1)
    (d : (𝓞 (A3.F p))ˣ) (g : G p (A3.F p)) (n : ℕ)
    (hres : red (A3.integralAut g⁻¹ ((d ^ 2 : (𝓞 (A3.F p))ˣ) : 𝓞 (A3.F p))) =
      (s : ZMod ell) ^ n) :
    (2 : ZMod q) * A3.unitResidueCoordinates p q ell red e
      (UnitQuotient.powerClass q d) g = (n : ZMod q) := by
  have haction : A3.integralAut g⁻¹ ((d ^ 2 : (𝓞 (A3.F p))ˣ) : 𝓞 (A3.F p)) =
      (Circular.unitAction p (A3.F p) g⁻¹ (d ^ 2) : 𝓞 (A3.F p)) := by
    apply RingOfIntegers.coe_injective
    simp [A3.integralAut, Circular.unitAction_coe,
      NumberField.RingOfIntegers.mapRingEquiv_apply]
  have hresUnit : Units.map red.toMonoidHom
      (Circular.unitAction p (A3.F p) g⁻¹ (d ^ 2)) = s ^ n := by
    apply Units.ext
    change red (Circular.unitAction p (A3.F p) g⁻¹ (d ^ 2) : 𝓞 (A3.F p)) =
      (s ^ n : (ZMod ell)ˣ)
    rw [← haction]
    exact hres
  have hclassSq : UnitQuotient.powerClass q (d ^ 2) =
      (2 : ZMod q) • UnitQuotient.powerClass q d := by
    calc
      UnitQuotient.powerClass q (d ^ 2) =
          UnitQuotient.powerClass q d + UnitQuotient.powerClass q d := by
        change Additive.ofMul (QuotientGroup.mk (d ^ 2)) = _
        rw [pow_two]
        exact (QuotientGroup.mk'
          (UnitQuotient.qPowers ((𝓞 (A3.F p))ˣ) q)).toAdditive.map_add
          (Additive.ofMul d) (Additive.ofMul d)
      _ = (2 : ZMod q) • UnitQuotient.powerClass q d :=
        (two_smul (ZMod q) (UnitQuotient.powerClass q d)).symm
  have hlinear : A3.unitResidueCoordinates p q ell red e
      (UnitQuotient.powerClass q (d ^ 2)) g =
      (2 : ZMod q) * A3.unitResidueCoordinates p q ell red e
        (UnitQuotient.powerClass q d) g := by
    rw [hclassSq, map_smul]
    simp
  have hcoordSq : A3.unitResidueCoordinates p q ell red e
      (UnitQuotient.powerClass q (d ^ 2)) g = (n : ZMod q) := by
    rw [A3.unitResidueCoordinates_powerClass]
    rw [hresUnit]
    simpa only [zpow_natCast, Int.cast_natCast] using
      (Residue.coordinate_zpow q e s hs (n : ℤ))
  rw [← hlinear]
  exact hcoordSq

end Catalan.Thaine
end
end


-- Catalan.Thaine.CircularCoordinateAnnihilator
section
open NumberField IsDedekindDomain
open scoped BigOperators
noncomputable section
namespace Catalan.Thaine

local instance circularCoordinateGalFintype (p : ℕ) : Fintype (G p (A3.F p)) :=
  Fintype.ofFinite _

lemma circular_coordinates_annihilate_prime
    (p q ell : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact ell.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpe : p ≠ ell) (hql : q ∣ ell - 1)
    (hell : (ell ≡ 1 [MOD p]) ∨ (ell + 1 ≡ 0 [MOD p]))
    (v0 : HeightOneSpectrum (𝓞 (A3.F p)))
    (hcard : Nat.card (𝓞 (A3.F p) ⧸ v0.asIdeal) = ell)
    (red : 𝓞 (A3.F p) →+* ZMod ell) (hsurj : Function.Surjective red)
    (hker : RingHom.ker red = v0.asIdeal)
    (e : UnitQuotient.PowerQuotient (ZMod ell)ˣ q ≃ₗ[ZMod q] ZMod q)
    (s : (ZMod ell)ˣ) (hs : ∀ x : (ZMod ell)ˣ, x ∈ Subgroup.zpowers s)
    (hse : e (UnitQuotient.powerClass q s) = 1)
    (d : (𝓞 (A3.F p))ˣ) (hd : d ∈ realCircularUnits p) :
    (classRepresentation (A3.F p) q).asAlgebraHom
      (groupAlgebraOfFunction (ZMod q) (G p (A3.F p))
        (A3.unitResidueCoordinates p q ell red e (UnitQuotient.powerClass q d)))
      (UnitQuotient.powerClass q (ClassGroup.mk (A3.F p) (FractionalIdealGroup.prime v0))) = 0 := by
  obtain ⟨r, hsum, hres⟩ :=
    exists_circular_orbit_relation p q ell hp2 hpe hql hell v0 hcard red hsurj hker d hd s hs
  let c := UnitQuotient.powerClass q
    (ClassGroup.mk (A3.F p) (FractionalIdealGroup.prime v0))
  let f := A3.unitResidueCoordinates p q ell red e (UnitQuotient.powerClass q d)
  have hcoeff (g : G p (A3.F p)) : (2 : ZMod q) * f g = (r g : ZMod q) :=
    twice_unitResidueCoordinate_of_residue_power p q ell red e s hse d g (r g) (hres g)
  have htwosum : (2 : ZMod q) •
      (∑ g : G p (A3.F p), f g • classRepresentation (A3.F p) q g c) = 0 := by
    calc
      _ = ∑ g : G p (A3.F p), ((2 : ZMod q) * f g) • classRepresentation (A3.F p) q g c := by
        rw [Finset.smul_sum]
        simp only [smul_smul]
      _ = ∑ g : G p (A3.F p), (r g : ZMod q) • classRepresentation (A3.F p) q g c := by
        simp_rw [hcoeff]
      _ = ∑ g : G p (A3.F p), r g • classRepresentation (A3.F p) q g c := by
        simp only [Nat.cast_smul_eq_nsmul]
      _ = 0 := by
        rw [← finsum_eq_sum_of_fintype]
        exact hsum
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp hz
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact (Fact.out : q.Prime).ne_one h1
    · exact hq2 h2
  have hsumzero := (smul_eq_zero.mp htwosum).resolve_left htwo
  simpa only [groupAlgebraOfFunction_action] using hsumzero

end Catalan.Thaine
end
end


-- Catalan.Thaine.CoordinateElement
section
open NumberField
noncomputable section
namespace Catalan.Thaine

local instance integralCoordinateGalFintype (p : ℕ) : Fintype (G p (A3.F p)) :=
  Fintype.ofFinite _

lemma integralUnit_coordinate_element
    (p q ell : ℕ) [Fact q.Prime]
    (red : 𝓞 (A3.F p) →+* ZMod ell)
    (e : UnitQuotient.PowerQuotient (ZMod ell)ˣ q ≃ₗ[ZMod q] ZMod q)
    (u : (𝓞 (A3.F p))ˣ) (b : ZMod q)
    (hu : ∀ g : G p (A3.F p),
      A3.unitResidueCoordinates p q ell red e (UnitQuotient.powerClass q u) g =
        (1 : MonoidAlgebra (ZMod q) (G p (A3.F p))).coeff g - b)
    (Theta : R p (A3.F p)) :
    groupAlgebraOfFunction (ZMod q) (G p (A3.F p))
      (A3.unitResidueCoordinates p q ell red e
        (UnitQuotient.powerClass q (UnitModule.integralUnitPow p (A3.F p) u Theta))) =
      Runge.reduceFull p (A3.F p) q Theta -
        ((weight p (A3.F p) Theta : ZMod q) * b) •
          UnitReduction.groupNorm (ZMod q) (G p (A3.F p)) := by
  classical
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [groupAlgebraOfFunction_coeff]
  rw [A3.unitResidueCoordinates_integralUnitPow p q ell red e u b hu Theta g]
  simp only [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_smul,
    Runge.reduceFull]
  have hNormCoeff :
      (UnitReduction.groupNorm (ZMod q) (G p (A3.F p))).coeff g = 1 := by
    simp [UnitReduction.groupNorm, MonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply]
  change
    (Theta.coeff g : ZMod q) -
        (weight p (A3.F p) Theta : ZMod q) * b =
      ((MonoidAlgebra.mapRingHom (G p (A3.F p))
          (Int.castRingHom (ZMod q)) Theta).coeff g) -
        ((weight p (A3.F p) Theta : ZMod q) * b) *
          (UnitReduction.groupNorm (ZMod q) (G p (A3.F p))).coeff g
  rw [MonoidAlgebra.coeff_mapRingHom, Int.coe_castRingHom, hNormCoeff]
  ring

end Catalan.Thaine
end
end


-- Catalan.Density.AugmentationPrimeClasses
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.A3
variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
local instance augmentationPrimesGalFintype : Fintype (G p (F p)) := Fintype.ofFinite _

def augmentationPrimeClasses (S : Finset ℕ) :
    Set (UnitQuotient.PowerQuotient (ClassGroup (𝓞 (F p))) q) :=
  {c | ∃ (ell : ℕ) (v : HeightOneSpectrum (𝓞 (F p))) (red : 𝓞 (F p) →+* ZMod ell)
      (s : (ZMod ell)ˣ)
      (e : UnitQuotient.PowerQuotient (ZMod ell)ˣ q ≃ₗ[ZMod q] ZMod q)
      (u : (𝓞 (F p))ˣ),
    ell.Prime ∧ ell ∉ S ∧ ell ≠ p ∧ ell ≠ q ∧ q ∣ ell - 1 ∧
    ((ell ≡ 1 [MOD p]) ∨ (ell + 1 ≡ 0 [MOD p])) ∧
    Nat.card (𝓞 (F p) ⧸ v.asIdeal) = ell ∧ Function.Surjective red ∧
    RingHom.ker red = v.asIdeal ∧
    (∀ w : (𝓞 (F p))ˣ,
      (∀ g : G p (F p), ∃ x : (ZMod ell)ˣ,
        x ^ q = Units.map red.toMonoidHom (Circular.unitAction p (F p) g w)) →
      ∃ x : (𝓞 (F p))ˣ, x ^ q = w) ∧
    (∀ x : (ZMod ell)ˣ, x ∈ Subgroup.zpowers s) ∧ e (UnitQuotient.powerClass q s) = 1 ∧
    LinearMap.range (unitResidueCoordinates p q ell red e) =
      Residue.sumZero (ZMod q) (G p (F p)) ∧
    (∀ g : G p (F p),
      unitResidueCoordinates p q ell red e (UnitQuotient.powerClass q u) g =
        (1 : MonoidAlgebra (ZMod q) (G p (F p))).coeff g -
          (Fintype.card (G p (F p)) : ZMod q)⁻¹) ∧
    c = UnitQuotient.powerClass q (ClassGroup.mk (F p) (FractionalIdealGroup.prime v))}

lemma augmentationPrimeClasses_span
    (hp7 : 7 ≤ p) (hq2 : q ≠ 2) (hdegree : ¬ q ∣ (p - 1) / 2) (S : Finset ℕ) :
    Submodule.span (ZMod q) (augmentationPrimeClasses p q S) = ⊤ := by
  have hp2 : p ≠ 2 := by omega
  apply top_unique
  rw [← separatingPrimeClasses_span p q hp7 hq2 hdegree S]
  apply Submodule.span_mono
  intro c hc
  obtain ⟨ell, v, red, hell, havoid, hellp, hellq, hdiv, hnorm, hsurj, hker, hsep, hc⟩ := hc
  have instPrimeEll : Fact ell.Prime := ⟨hell⟩
  obtain ⟨s, hs, e, he⟩ := exists_residue_power_coordinate q ell hdiv
  have hmodp := real_prime_congruence p ell (Fact.out : p.Prime) hell hellp.symm v hnorm
  obtain ⟨u, hu⟩ := exists_unit_augmentation_coordinates p q hp2 hq2 hdegree ell red e hsep
  exact ⟨ell, v, red, s, e, u, hell, havoid, hellp, hellq, hdiv, hmodp, hnorm,
    hsurj, hker, hsep, hs, he, unitResidueCoordinates_range p q hp2 hq2 ell red e hsep,
    hu, hc⟩

end Catalan.A3
end
end


-- Catalan.Thaine.ThainePrimeAnnihilator
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.Thaine

lemma real_unit_annihilator_kills_prime
    (p q ell : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact ell.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpe : p ≠ ell) (hql : q ∣ ell - 1)
    (hell : (ell ≡ 1 [MOD p]) ∨ (ell + 1 ≡ 0 [MOD p]))
    (v : HeightOneSpectrum (𝓞 (A3.F p)))
    (hcard : Nat.card (𝓞 (A3.F p) ⧸ v.asIdeal) = ell)
    (red : 𝓞 (A3.F p) →+* ZMod ell) (hsurj : Function.Surjective red)
    (hker : RingHom.ker red = v.asIdeal)
    (e : UnitQuotient.PowerQuotient (ZMod ell)ˣ q ≃ₗ[ZMod q] ZMod q)
    (s : (ZMod ell)ˣ) (hs : ∀ x : (ZMod ell)ˣ, x ∈ Subgroup.zpowers s)
    (hse : e (UnitQuotient.powerClass q s) = 1)
    (u : (𝓞 (A3.F p))ˣ) (b : ZMod q)
    (hu : ∀ g : G p (A3.F p),
      A3.unitResidueCoordinates p q ell red e (UnitQuotient.powerClass q u) g =
        (1 : MonoidAlgebra (ZMod q) (G p (A3.F p))).coeff g - b)
    (Theta : R p (A3.F p)) (hTheta : realUnitAnnihilator p q Theta) :
    (classRepresentation (A3.F p) q).asAlgebraHom (Runge.reduceFull p (A3.F p) q Theta)
      (UnitQuotient.powerClass q (ClassGroup.mk (A3.F p) (FractionalIdealGroup.prime v))) = 0 := by
  have realThainePrimeAbelian : IsAbelianGalois ℚ (A3.F p) :=
    A3.isAbelianGalois_F p (Fact.out : p.Prime).pos
  obtain ⟨d, hd, heq⟩ := (realUnitAnnihilator_iff_circular_powerClass p q Theta).mp hTheta u
  have hpoint := circular_coordinates_annihilate_prime p q ell hp2 hq2 hpe hql hell
    v hcard red hsurj hker e s hs hse d hd
  rw [heq, integralUnit_coordinate_element p q ell red e u b hu Theta] at hpoint
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    classRepresentation_groupNorm_eq_zero, smul_zero, sub_zero] at hpoint
  exact hpoint

end Catalan.Thaine
end
end


-- Catalan.Thaine.ThaineClassQuotient
section
open NumberField
noncomputable section
namespace Catalan.Thaine

lemma real_unit_annihilator_kills_class_quotient
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp7 : 7 ≤ p) (hq2 : q ≠ 2) (hdegree : ¬ q ∣ (p - 1) / 2)
    (Theta : R p (A3.F p)) (hTheta : realUnitAnnihilator p q Theta)
    (z : UnitQuotient.PowerQuotient (ClassGroup (𝓞 (A3.F p))) q) :
    (classRepresentation (A3.F p) q).asAlgebraHom (Runge.reduceFull p (A3.F p) q Theta) z = 0 := by
  let T := (classRepresentation (A3.F p) q).asAlgebraHom (Runge.reduceFull p (A3.F p) q Theta)
  have hker : ⊤ ≤ LinearMap.ker T := by
    rw [← A3.augmentationPrimeClasses_span p q hp7 hq2 hdegree (∅ : Finset ℕ)]
    apply Submodule.span_le.mpr
    intro c hc
    obtain ⟨ell, v, red, s, e, u, hell, _, hpe, _, hql, hmod, hcard, hsurj, hred,
      _, hs, hse, _, hu, hc⟩ := hc
    have thaineClassEllPrime : Fact ell.Prime := ⟨hell⟩
    subst c
    exact real_unit_annihilator_kills_prime p q ell (by omega) hq2 hpe.symm hql hmod
      v hcard red hsurj hred e s hs hse u _ hu Theta hTheta
  exact hker (Submodule.mem_top : z ∈ (⊤ : Submodule (ZMod q) _))

end Catalan.Thaine
end
end


-- Catalan.Thaine.LiteralFullThaine
section
open NumberField
noncomputable section
namespace Catalan.Thaine

local instance fullThaineCyclotomic (p : ℕ) [Fact p.Prime] :
    IsCyclotomicExtension {p} ℚ (A3.Bsub p p) := literalFullCyclotomic p

lemma literalFullUnitAnnihilator_kills_class_quotient
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp7 : 7 ≤ p) (hpq : p ≠ q) (hq2 : q ≠ 2) (hdegree : ¬ q ∣ (p - 1) / 2)
    (Theta : R p (A3.Bsub p p)) (hTheta : literalFullUnitAnnihilator p q Theta)
    (z : UnitQuotient.PowerQuotient (ClassGroup (𝓞 (A3.F p))) q) :
    (literalClassRepresentation p q).asAlgebraHom (Runge.reduceFull p (A3.Bsub p p) q Theta) z = 0 := by
  rw [literalClassRepresentation_reduce]
  exact real_unit_annihilator_kills_class_quotient p q hp7 hq2 hdegree
    (literalRestrictionRing p Theta)
    (literalFullUnitAnnihilator_restrict p q (by omega) hpq hq2 Theta hTheta) z

lemma literal_full_circular_annihilator_kills_class_quotient
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp7 : 7 ≤ p) (hpq : p ≠ q) (hq2 : q ≠ 2) (hdegree : ¬ q ∣ (p - 1) / 2)
    (Theta : R p (A3.Bsub p p))
    (hTheta : Runge.reduceFull p (A3.Bsub p p) q Theta ∈
      Module.annihilator (MonoidAlgebra (ZMod q) (G p (A3.Bsub p p)))
        ((UnitModule.UnitPowerModule p (A3.Bsub p p) q) ⧸
          UnitModule.circularImage p (A3.Bsub p p) q))
    (z : UnitQuotient.PowerQuotient (ClassGroup (𝓞 (A3.F p))) q) :
    (literalClassRepresentation p q).asAlgebraHom (Runge.reduceFull p (A3.Bsub p p) q Theta) z = 0 :=
  literalFullUnitAnnihilator_kills_class_quotient p q hp7 hpq hq2 hdegree Theta
    ((literalFullUnitAnnihilator_iff_module_annihilator p q Theta).mpr hTheta) z

end Catalan.Thaine
end
end


-- Catalan.Thaine.LiteralPrimaryLift
section
open NumberField
noncomputable section
namespace Catalan.Thaine
noncomputable local instance instanceLiteralPrimaryLift1PrimaryGroupRingFinite :
    CatalanProofSupport.instanceType (@primaryGroupRingFinite) := @primaryGroupRingFinite

noncomputable local instance instanceLiteralPrimaryLift2PrimaryGroupRingCharP :
    CatalanProofSupport.instanceType (@primaryGroupRingCharP) := @primaryGroupRingCharP


local instance primaryLiftCyclotomic (p : ℕ) [Fact p.Prime] :
    IsCyclotomicExtension {p} ℚ (A3.Bsub p p) := literalFullCyclotomic p

local instance primaryLiftGalComm (p : ℕ) [Fact p.Prime] :
    CommGroup (G p (A3.Bsub p p)) := UnitModule.cyclotomicGalCommGroup p (A3.Bsub p p)

lemma literal_full_gal_card_not_dvd
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hdegree : ¬ q ∣ (p - 1) / 2) : ¬ q ∣ Nat.card (G p (A3.Bsub p p)) := by
  have hcard : Nat.card (G p (A3.Bsub p p)) = 2 * ((p - 1) / 2) := by
    rw [UnitModule.cyclotomicGal_card]
    obtain ⟨r, hr⟩ := (Fact.out : p.Prime).even_sub_one hp2
    omega
  rw [hcard]
  intro hd
  rcases (Fact.out : q.Prime).dvd_mul.mp hd with htwo | hhalf
  · rcases (Nat.dvd_prime Nat.prime_two).mp htwo with h1 | h2
    · exact (Fact.out : q.Prime).ne_one h1
    · exact hq2 h2
  · exact hdegree hhalf

lemma literal_full_annihilator_good_primary_lift
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp7 : 7 ≤ p) (hpq : p ≠ q) (hq2 : q ≠ 2) (hdegree : ¬ q ∣ (p - 1) / 2)
    (Theta : R p (A3.Bsub p p))
    (hTheta : Runge.reduceFull p (A3.Bsub p p) q Theta ∈
      Module.annihilator (MonoidAlgebra (ZMod q) (G p (A3.Bsub p p)))
        ((UnitModule.UnitPowerModule p (A3.Bsub p p) q) ⧸
          UnitModule.circularImage p (A3.Bsub p p) q)) :
    ∃ n : ℕ, 0 < n ∧
      Runge.reduceFull p (A3.Bsub p p) q (Theta ^ n) = Runge.reduceFull p (A3.Bsub p p) q Theta ∧
      ∀ a : Additive (ClassGroup (𝓞 (A3.F p))),
        (∃ k : ℕ, (q ^ k) • a = 0) → literalIntegerClassAction p (Theta ^ n) a = 0 := by
  have instReduced : IsReduced (MonoidAlgebra (ZMod q) (G p (A3.Bsub p p))) :=
    groupRing_isReduced _ q (literal_full_gal_card_not_dvd p q (by omega) hq2 hdegree)
  apply exists_good_primary_power (R p (A3.Bsub p p))
    (MonoidAlgebra (ZMod q) (G p (A3.Bsub p p))) q (Runge.reduceFull p (A3.Bsub p p) q)
    (Additive (ClassGroup (𝓞 (A3.F p)))) (literalIntegerClassAction p) Theta
  exact literalIntegerClassAction_image_nsmul p q Theta
    (literal_full_circular_annihilator_kills_class_quotient p q hp7 hpq hq2 hdegree Theta hTheta)

lemma literal_full_annihilator_kills_q_torsion
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp7 : 7 ≤ p) (hpq : p ≠ q) (hq2 : q ≠ 2) (hdegree : ¬ q ∣ (p - 1) / 2)
    (Theta : R p (A3.Bsub p p))
    (hTheta : Runge.reduceFull p (A3.Bsub p p) q Theta ∈
      Module.annihilator (MonoidAlgebra (ZMod q) (G p (A3.Bsub p p)))
        ((UnitModule.UnitPowerModule p (A3.Bsub p p) q) ⧸
          UnitModule.circularImage p (A3.Bsub p p) q))
    (a : Additive (ClassGroup (𝓞 (A3.F p)))) (ha : q • a = 0) :
    literalIntegerClassAction p Theta a = 0 := by
  obtain ⟨n, _, hred, hn⟩ := literal_full_annihilator_good_primary_lift p q hp7 hpq hq2 hdegree Theta hTheta
  obtain ⟨U, hU⟩ := (Runge.reduceFull_eq_iff_exists_nsmul p (A3.Bsub p p) q (Theta ^ n) Theta).mp hred
  have hz := hn a ⟨1, by simpa only [pow_one] using ha⟩
  rw [hU, map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply] at hz
  have hzero : q • literalIntegerClassAction p U a = 0 := by
    rw [← map_nsmul, ha, map_zero]
  simpa only [hzero, add_zero] using hz

end Catalan.Thaine
end
end


-- Catalan.Thaine.LiteralClassUnitPower
section
open NumberField
noncomputable section
namespace Catalan.Thaine

local instance classUnitPowerCyclotomic (p : ℕ) [Fact p.Prime] :
    IsCyclotomicExtension {p} ℚ (A3.Bsub p p) := literalFullCyclotomic p

lemma literal_annihilator_unit_power
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp7 : 7 ≤ p) (hpq : p ≠ q) (hq2 : q ≠ 2) (hdegree : ¬ q ∣ (p - 1) / 2)
    (Theta : R p (A3.Bsub p p))
    (hTheta : Runge.reduceFull p (A3.Bsub p p) q Theta ∈
      Module.annihilator (MonoidAlgebra (ZMod q) (G p (A3.Bsub p p)))
        ((UnitModule.UnitPowerModule p (A3.Bsub p p) q) ⧸
          UnitModule.circularImage p (A3.Bsub p p) q))
    (lam : (A3.F p)ˣ) (J : FracIdealUnit (A3.F p))
    (hideal : principalIdeal (A3.F p) lam = J ^ q) :
    ∃ u : (𝓞 (A3.F p))ˣ, ∃ b : (A3.F p)ˣ,
      upow p (A3.F p) lam (literalRestrictionRing p Theta) =
        Units.map (algebraMap (𝓞 (A3.F p)) (A3.F p)).toMonoidHom u * b ^ q := by
  have hprincipal : ClassGroup.mk (A3.F p) (principalIdeal (A3.F p) lam) = 1 := by
    apply ClassGroup.mk_eq_one_iff.mpr
    apply (FractionalIdeal.isPrincipal_iff _).mpr
    exact ⟨(lam : A3.F p), coe_toPrincipalIdeal lam⟩
  have hqclass : q • Additive.ofMul (ClassGroup.mk (A3.F p) J) = 0 := by
    change Additive.ofMul ((ClassGroup.mk (A3.F p) J) ^ q) = 0
    rw [← map_pow, ← hideal, hprincipal]
    rfl
  have hkill := literal_full_annihilator_kills_q_torsion p q hp7 hpq hq2 hdegree
    Theta hTheta (Additive.ofMul (ClassGroup.mk (A3.F p) J)) hqclass
  exact upow_eq_unit_mul_pow_of_class_annihilation p q (A3.F p) lam J
    (literalRestrictionRing p Theta) hideal hkill

end Catalan.Thaine
end
end


-- Catalan.Thaine.LiteralLambdaPower
section
open NumberField
noncomputable section
namespace Catalan.Thaine

local instance lambdaPowerCyclotomic (p : ℕ) [Fact p.Prime] :
    IsCyclotomicExtension {p} ℚ (A3.Bsub p p) := literalFullCyclotomic p

lemma literal_lambda_norm_unit_power
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp7 : 7 ≤ p) (hpq : p ≠ q) (hq2 : q ≠ 2) (hdegree : ¬ q ∣ (p - 1) / 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1)
    (Theta : R p (A3.Bsub p p))
    (hTheta : Runge.reduceFull p (A3.Bsub p p) q Theta ∈
      Module.annihilator (MonoidAlgebra (ZMod q) (G p (A3.Bsub p p)))
        ((UnitModule.UnitPowerModule p (A3.Bsub p p) q) ⧸
          UnitModule.circularImage p (A3.Bsub p p) q)) :
    ∃ u : (𝓞 (A3.F p))ˣ, ∃ b : (A3.F p)ˣ,
      upow p (A3.F p) (literalLambdaNorm p x (by omega)) (literalRestrictionRing p Theta) =
        Units.map (algebraMap (𝓞 (A3.F p)) (A3.F p)).toMonoidHom u * b ^ q := by
  obtain ⟨J, hJ⟩ := literal_lambda_norm_principal_power p q Fact.out (by omega) hq2 x y hx hy h
  exact literal_annihilator_unit_power p q hp7 hpq hq2 hdegree Theta hTheta
    (literalLambdaNorm p x (by omega)) J hJ

lemma literal_lambda_plus_unit_power
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp7 : 7 ≤ p) (hpq : p ≠ q) (hq2 : q ≠ 2) (hdegree : ¬ q ∣ (p - 1) / 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1)
    (Theta : R p (A3.Bsub p p))
    (hTheta : Runge.reduceFull p (A3.Bsub p p) q Theta ∈
      Module.annihilator (MonoidAlgebra (ZMod q) (G p (A3.Bsub p p)))
        ((UnitModule.UnitPowerModule p (A3.Bsub p p) q) ⧸
          UnitModule.circularImage p (A3.Bsub p p) q)) :
    ∃ u : (𝓞 (A3.Bsub p p))ˣ, ∃ b : (A3.Bsub p p)ˣ,
      upow p (A3.Bsub p p) (A1e.lambdaUnit p (A3.Bsub p p) x (by omega))
        ((1 + MonoidAlgebra.single (ι p (A3.Bsub p p)) 1) * Theta) =
      Units.map (algebraMap (𝓞 (A3.Bsub p p)) (A3.Bsub p p)).toMonoidHom u * b ^ q := by
  obtain ⟨u, b, hu⟩ := literal_lambda_norm_unit_power p q hp7 hpq hq2 hdegree x y hx hy h Theta hTheta
  refine ⟨literalRealUnitMap p u, literalFieldUnitMap p b, ?_⟩
  have hmap := congrArg (literalFieldUnitMap p) hu
  dsimp only [literalLambdaNorm] at hmap
  rw [literal_norm_upow_compat p (by omega), map_mul, map_pow, literal_field_integral_unit] at hmap
  exact hmap

end Catalan.Thaine
end
end


-- Catalan.Thaine.LiteralCircularPower
section
open NumberField
noncomputable section
namespace Catalan.Thaine

local instance literalCircularPowerCyclotomic (p : ℕ) [Fact p.Prime] :
    IsCyclotomicExtension {p} ℚ (A3.Bsub p p) := literalFullCyclotomic p

local instance literalCircularPowerGalComm (p : ℕ) [Fact p.Prime] :
    CommGroup (G p (A3.Bsub p p)) := UnitModule.cyclotomicGalCommGroup p (A3.Bsub p p)

lemma literal_lambda_plus_circular_power
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp7 : 7 ≤ p) (hpq : p ≠ q) (hq2 : q ≠ 2) (hdegree : ¬ q ∣ (p - 1) / 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1)
    (Theta : R p (A3.Bsub p p))
    (hTheta : Runge.reduceFull p (A3.Bsub p p) q Theta ∈ UnitModule.topUnitAnn p (A3.Bsub p p) q) :
    ∃ c : (𝓞 (A3.Bsub p p))ˣ, c ∈ Circular.circularUnits p (A3.Bsub p p) ∧
      ∃ b : (A3.Bsub p p)ˣ,
        upow p (A3.Bsub p p) (A1e.lambdaUnit p (A3.Bsub p p) x (by omega))
          ((1 + MonoidAlgebra.single (ι p (A3.Bsub p p)) 1) * Theta) =
        Units.map (algebraMap (𝓞 (A3.Bsub p p)) (A3.Bsub p p)).toMonoidHom c * b ^ q := by
  let P : R p (A3.Bsub p p) := 1 + MonoidAlgebra.single (ι p (A3.Bsub p p)) 1
  let lam := A1e.lambdaUnit p (A3.Bsub p p) x (by omega)
  have hunit (Psi : R p (A3.Bsub p p))
      (hPsi : Runge.reduceFull p (A3.Bsub p p) q Psi ∈ UnitModule.topUnitAnn p (A3.Bsub p p) q) :
      ∃ u : (𝓞 (A3.Bsub p p))ˣ, ∃ b : (A3.Bsub p p)ˣ,
        upow p (A3.Bsub p p) (upow p (A3.Bsub p p) lam P) Psi =
          Units.map (algebraMap (𝓞 (A3.Bsub p p)) (A3.Bsub p p)).toMonoidHom u * b ^ q := by
    rw [← upow_mul, mul_comm Psi P]
    exact literal_lambda_plus_unit_power p q hp7 hpq hq2 hdegree x y hx hy h Psi hPsi
  have hc := circularize_unit_powers p q (A3.Bsub p p)
    (literal_full_gal_card_not_dvd p q (by omega) hq2 hdegree)
    (upow p (A3.Bsub p p) lam P) hunit Theta hTheta
  rw [← upow_mul, mul_comm Theta P] at hc
  exact hc

end Catalan.Thaine
end
end


-- Catalan.Thaine.LiteralRootCircularPower
section
open NumberField
noncomputable section
namespace Catalan.Thaine

local instance rootCircularPowerCyclotomic (p : ℕ) [Fact p.Prime] :
    IsCyclotomicExtension {p} ℚ (A3.Bsub p p) := literalFullCyclotomic p

local instance rootCircularPowerGalComm (p : ℕ) [Fact p.Prime] :
    CommGroup (G p (A3.Bsub p p)) := UnitModule.cyclotomicGalCommGroup p (A3.Bsub p p)

lemma literal_xm_zeta_plus_circular_power
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp7 : 7 ≤ p) (hpq : p ≠ q) (hq2 : q ≠ 2) (hdegree : ¬ q ∣ (p - 1) / 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1)
    (Theta : R p (A3.Bsub p p))
    (hTheta : Runge.reduceFull p (A3.Bsub p p) q Theta ∈ UnitModule.topUnitAnn p (A3.Bsub p p) q)
    (hw : (q : ℤ) ∣ weight p (A3.Bsub p p) Theta) :
    ∃ c : (𝓞 (A3.Bsub p p))ˣ, c ∈ Circular.circularUnits p (A3.Bsub p p) ∧
      ∃ b : (A3.Bsub p p)ˣ,
        upow p (A3.Bsub p p) (xmζ p (A3.Bsub p p) x (by omega))
          ((1 + MonoidAlgebra.single (ι p (A3.Bsub p p)) 1) * Theta) =
        Units.map (algebraMap (𝓞 (A3.Bsub p p)) (A3.Bsub p p)).toMonoidHom c * b ^ q := by
  let P : R p (A3.Bsub p p) := 1 + MonoidAlgebra.single (ι p (A3.Bsub p p)) 1
  let pi : (A3.Bsub p p)ˣ := Units.mk0 (1 - ζ p (A3.Bsub p p))
    (sub_ne_zero.mpr ((ζ_spec p (A3.Bsub p p)).ne_one (Fact.out : p.Prime).one_lt).symm)
  have hpi : (pi : A3.Bsub p p) = 1 - ζ p (A3.Bsub p p) := rfl
  have hweight : (q : ℤ) ∣ weight p (A3.Bsub p p) (P * Theta) := by
    rw [weight_mul]
    exact dvd_mul_of_dvd_right hw _
  obtain ⟨c, hc, b, hb⟩ := literal_lambda_plus_circular_power p q hp7 hpq hq2 hdegree
    x y hx hy h Theta hTheta
  obtain ⟨d, hd, v, hv⟩ := raw_pi_circular_power p q (A3.Bsub p p) pi hpi (P * Theta) hweight
  have hfactor : A1e.lambdaUnit p (A3.Bsub p p) x (by omega) * pi =
      xmζ p (A3.Bsub p p) x (by omega) := by
    change (xmζ p (A3.Bsub p p) x (by omega) / pi) * pi = _
    exact div_mul_cancel _ _
  refine ⟨c * d, (Circular.circularUnits p (A3.Bsub p p)).mul_mem hc hd, b * v, ?_⟩
  change upow p (A3.Bsub p p) (xmζ p (A3.Bsub p p) x (by omega)) (P * Theta) = _
  rw [← hfactor, upow_base_mul, hb, hv, map_mul, mul_pow]
  let φ := Units.map (algebraMap (𝓞 (A3.Bsub p p)) (A3.Bsub p p)).toMonoidHom
  calc
    (φ c * b ^ q) * (φ d * v ^ q) =
      (φ c * φ d) * (b ^ q * v ^ q) := by
      calc
        (φ c * b ^ q) * (φ d * v ^ q) =
            φ c * (b ^ q * (φ d * v ^ q)) := by rw [mul_assoc]
        _ = φ c * (φ d * (b ^ q * v ^ q)) := by
          congr 1
          rw [← mul_assoc, mul_comm (b ^ q) (φ d), mul_assoc]
        _ = (φ c * φ d) * (b ^ q * v ^ q) := by rw [← mul_assoc]

lemma literal_xm_zeta_circular_power
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp7 : 7 ≤ p) (hpq : p ≠ q) (hq2 : q ≠ 2) (hdegree : ¬ q ∣ (p - 1) / 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1)
    (Theta : R p (A3.Bsub p p))
    (hTheta : Runge.reduceFull p (A3.Bsub p p) q Theta ∈
      UnitModule.plusAugIdeal p (A3.Bsub p p) q * UnitModule.topUnitAnn p (A3.Bsub p p) q) :
    ∃ c : (𝓞 (A3.Bsub p p))ˣ, c ∈ Circular.circularUnits p (A3.Bsub p p) ∧
      ∃ b : (A3.Bsub p p)ˣ,
        upow p (A3.Bsub p p) (xmζ p (A3.Bsub p p) x (by omega)) Theta =
        Units.map (algebraMap (𝓞 (A3.Bsub p p)) (A3.Bsub p p)).toMonoidHom c * b ^ q := by
  obtain ⟨E, hEI, hw, hred⟩ := exists_plus_topAnn_lift p q (A3.Bsub p p) Theta hTheta
  exact circular_power_of_reduceFull_eq p q (A3.Bsub p p) (xmζ p (A3.Bsub p p) x (by omega))
    Theta ((1 + MonoidAlgebra.single (ι p (A3.Bsub p p)) 1) * E) hred.symm
    (literal_xm_zeta_plus_circular_power p q hp7 hpq hq2 hdegree x y hx hy h E hEI hw)

lemma literal_xm_zeta_circular_power_of_solution
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp7 : 7 ≤ p) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1)
    (Theta : R p (A3.Bsub p p))
    (hTheta : Runge.reduceFull p (A3.Bsub p p) q Theta ∈
      UnitModule.plusAugIdeal p (A3.Bsub p p) q * UnitModule.topUnitAnn p (A3.Bsub p p) q) :
    ∃ c : (𝓞 (A3.Bsub p p))ˣ, c ∈ Circular.circularUnits p (A3.Bsub p p) ∧
      ∃ b : (A3.Bsub p p)ˣ,
        upow p (A3.Bsub p p) (xmζ p (A3.Bsub p p) x (by omega)) Theta =
        Units.map (algebraMap (𝓞 (A3.Bsub p p)) (A3.Bsub p p)).toMonoidHom c * b ^ q := by
  have hpq := A1e.solution_primes_ne p q Fact.out Fact.out (by omega) hq2 x y hx hy h
  have hcard := UnitModule.not_dvd_gal_card_of_solution p (A3.Bsub p p) q (by omega) hq2 x y hx hy h
  rw [UnitModule.cyclotomicGal_card] at hcard
  have hdegree : ¬ q ∣ (p - 1) / 2 := by
    intro hd
    apply hcard
    have hp : p.Prime := Fact.out
    have heven : p - 1 = 2 * ((p - 1) / 2) := by
      obtain ⟨r, hr⟩ := hp.even_sub_one (by omega)
      omega
    rw [heven]
    exact dvd_mul_of_dvd_right hd 2
  exact literal_xm_zeta_circular_power p q hp7 hpq hq2 hdegree x y hx hy h Theta hTheta

end Catalan.Thaine
end
end


-- Catalan.Thaine.LiteralPrimaryPower
section
open NumberField
noncomputable section
namespace Catalan.Thaine

local instance literalPrimaryPowerCyclotomic (p : ℕ) [Fact p.Prime] :
    IsCyclotomicExtension {p} ℚ (A3.Bsub p p) := literalFullCyclotomic p

local instance literalPrimaryPowerGalComm (p : ℕ) [Fact p.Prime] :
    CommGroup (G p (A3.Bsub p p)) := UnitModule.cyclotomicGalCommGroup p (A3.Bsub p p)

lemma literal_xm_zeta_primary_power
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp7 : 7 ≤ p) (hpq : p ≠ q) (hq2 : q ≠ 2) (hdegree : ¬ q ∣ (p - 1) / 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1)
    (Theta : R p (A3.Bsub p p))
    (hTheta : Runge.reduceFull p (A3.Bsub p p) q Theta ∈
      UnitModule.plusAugIdeal p (A3.Bsub p p) q * UnitModule.topUnitAnn p (A3.Bsub p p) q) :
    ∃ c : (𝓞 (A3.Bsub p p))ˣ, c ∈ Circular.primaryCircularUnits p (A3.Bsub p p) q ∧
      ∃ b : (A3.Bsub p p)ˣ,
        upow p (A3.Bsub p p) (xmζ p (A3.Bsub p p) x (by omega)) Theta =
          Units.map (algebraMap (𝓞 (A3.Bsub p p)) (A3.Bsub p p)).toMonoidHom c * b ^ q := by
  obtain ⟨E, hEI, hw, hred⟩ := exists_plus_topAnn_lift p q (A3.Bsub p p) Theta hTheta
  obtain ⟨c, hc, b, hfactor⟩ := literal_xm_zeta_plus_circular_power p q hp7 hpq hq2 hdegree
    x y hx hy h E hEI hw
  let P : R p (A3.Bsub p p) := 1 + MonoidAlgebra.single (ι p (A3.Bsub p p)) 1
  let a : (A3.Bsub p p)ˣ := upow p (A3.Bsub p p) (xmζ p (A3.Bsub p p) x (by omega)) P
  have hs : (symmetrizedRootFactor p (A3.Bsub p p) x : A3.Bsub p p) = (a : A3.Bsub p p) :=
    symmetrizedRootFactor_coe p (A3.Bsub p p) x (by omega)
  have hsmod (g : G p (A3.Bsub p p)) :
      (q : 𝓞 (A3.Bsub p p)) ^ 2 ∣ integerAut (A3.Bsub p p) g
        (symmetrizedRootFactor p (A3.Bsub p p) x) - 1 :=
    symmetrizedRootFactor_congruent_one_of_solution p q Fact.out (A3.Bsub p p)
      (by omega) hq2 x y hx hy h g
  have hlocal : upow p (A3.Bsub p p) a E =
      Units.map (algebraMap (𝓞 (A3.Bsub p p)) (A3.Bsub p p)).toMonoidHom c * b ^ q := by
    dsimp only [a]
    rw [← upow_mul, mul_comm E P]
    exact hfactor
  have hcprimary : c ∈ UnitQuotient.primaryUnits (𝓞 (A3.Bsub p p)) q :=
    primary_of_upow_eq_unit_mul_pow p q (Fact.out : q.Prime).pos (A3.Bsub p p)
      a (symmetrizedRootFactor p (A3.Bsub p p) x) hs hsmod E c b hlocal
  obtain ⟨U, hU⟩ := (Runge.reduceFull_eq_iff_exists_nsmul p (A3.Bsub p p) q Theta (P * E)).mp hred.symm
  refine ⟨c, ⟨hc, hcprimary⟩, b * upow p (A3.Bsub p p) (xmζ p (A3.Bsub p p) x (by omega)) U, ?_⟩
  rw [hU, upow_add, Runge.upow_nsmul, hfactor, mul_pow, mul_assoc]

lemma literal_xm_zeta_primary_power_of_solution
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp7 : 7 ≤ p) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1)
    (Theta : R p (A3.Bsub p p))
    (hTheta : Runge.reduceFull p (A3.Bsub p p) q Theta ∈
      UnitModule.plusAugIdeal p (A3.Bsub p p) q * UnitModule.topUnitAnn p (A3.Bsub p p) q) :
    ∃ c : (𝓞 (A3.Bsub p p))ˣ, c ∈ Circular.primaryCircularUnits p (A3.Bsub p p) q ∧
      ∃ b : (A3.Bsub p p)ˣ,
        upow p (A3.Bsub p p) (xmζ p (A3.Bsub p p) x (by omega)) Theta =
          Units.map (algebraMap (𝓞 (A3.Bsub p p)) (A3.Bsub p p)).toMonoidHom c * b ^ q := by
  have hpq := A1e.solution_primes_ne p q Fact.out Fact.out (by omega) hq2 x y hx hy h
  have hcard := UnitModule.not_dvd_gal_card_of_solution p (A3.Bsub p p) q (by omega) hq2 x y hx hy h
  rw [UnitModule.cyclotomicGal_card] at hcard
  have hdegree : ¬ q ∣ (p - 1) / 2 := by
    intro hd
    apply hcard
    have heven : p - 1 = 2 * ((p - 1) / 2) := by
      obtain ⟨r, hr⟩ := (Fact.out : p.Prime).even_sub_one (by omega)
      omega
    rw [heven]
    exact dvd_mul_of_dvd_right hd 2
  exact literal_xm_zeta_primary_power p q hp7 hpq hq2 hdegree x y hx hy h Theta hTheta

end Catalan.Thaine
end
end


-- Catalan.Thaine.LiteralPurePower
section
open NumberField
noncomputable section
namespace Catalan.Thaine

local instance literalPurePowerCyclotomic (p : ℕ) [Fact p.Prime] :
    IsCyclotomicExtension {p} ℚ (A3.Bsub p p) := literalFullCyclotomic p

local instance literalPurePowerGalComm (p : ℕ) [Fact p.Prime] :
    CommGroup (G p (A3.Bsub p p)) := UnitModule.cyclotomicGalCommGroup p (A3.Bsub p p)

lemma literal_xm_zeta_pure_power_of_solution
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp7 : 7 ≤ p) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1)
    (Theta : R p (A3.Bsub p p))
    (hTheta : Runge.reduceFull p (A3.Bsub p p) q Theta ∈
      (UnitModule.plusAugIdeal p (A3.Bsub p p) q * UnitModule.topUnitAnn p (A3.Bsub p p) q) *
        UnitModule.bottomUnitAnn p (A3.Bsub p p) q (Fact.out : q.Prime).pos) :
    ∃ b : (A3.Bsub p p)ˣ,
      upow p (A3.Bsub p p) (xmζ p (A3.Bsub p p) x (by omega)) Theta = b ^ q := by
  apply pure_power_of_primary_powers p q (A3.Bsub p p)
    (UnitModule.not_dvd_gal_card_of_solution p (A3.Bsub p p) q (by omega) hq2 x y hx hy h)
    (xmζ p (A3.Bsub p p) x (by omega))
    (UnitModule.plusAugIdeal p (A3.Bsub p p) q * UnitModule.topUnitAnn p (A3.Bsub p p) q)
    ?_ Theta hTheta
  intro Psi hPsi
  exact literal_xm_zeta_primary_power_of_solution p q hp7 hq2 x y hx hy h Psi hPsi

end Catalan.Thaine
end
end


-- Catalan.Thaine.LiteralRungeContradiction
section
open NumberField
noncomputable section
namespace Catalan.Thaine

local instance literalRungeCyclotomic (p : ℕ) [Fact p.Prime] :
    IsCyclotomicExtension {p} ℚ (A3.Bsub p p) := literalFullCyclotomic p

local instance literalRungeGalComm (p : ℕ) [Fact p.Prime] :
    CommGroup (G p (A3.Bsub p p)) := UnitModule.cyclotomicGalCommGroup p (A3.Bsub p p)

lemma literal_plus_top_bottom_eq_bot
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp7 : 7 ≤ p) (hq7 : 7 ≤ q) (hqp : q < p)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1) :
    (UnitModule.plusAugIdeal p (A3.Bsub p p) q * UnitModule.topUnitAnn p (A3.Bsub p p) q) *
      UnitModule.bottomUnitAnn p (A3.Bsub p p) q (Fact.out : q.Prime).pos = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro theta htheta
  obtain ⟨Theta, rfl⟩ := Runge.reduceFull_surjective p (A3.Bsub p p) q theta
  have hpure : Theta ∈ mihIdeal p (A3.Bsub p p) q x (by omega) :=
    literal_xm_zeta_pure_power_of_solution p q hp7 (by omega) x y hx hy h Theta htheta
  have hmap : Runge.reduceFull p (A3.Bsub p p) q Theta ∈
      (mihIdeal p (A3.Bsub p p) q x (by omega)).map (Runge.reduceFull p (A3.Bsub p p) q) :=
    (Ideal.mem_map_iff_of_surjective (Runge.reduceFull p (A3.Bsub p p) q)
      (Runge.reduceFull_surjective p (A3.Bsub p p) q)).mpr ⟨Theta, hpure, rfl⟩
  have hB : Runge.reduceFull p (A3.Bsub p p) q Theta ∈ UnitModule.plusAugIdeal p (A3.Bsub p p) q :=
    (Ideal.mul_le_inf (Ideal.mul_le_inf htheta).1).1
  have hinter : Runge.reduceFull p (A3.Bsub p p) q Theta ∈
      (mihIdeal p (A3.Bsub p p) q x (by omega)).map (Runge.reduceFull p (A3.Bsub p p) q) ⊓
        UnitModule.plusAugIdeal p (A3.Bsub p p) q := ⟨hmap, hB⟩
  rw [Runge.reduce_mihIdeal_inf_plusAug_eq_bot_of_solution p (A3.Bsub p p) q
    hq7 hqp (by omega) x y hx hy h] at hinter
  exact hinter

lemma literal_large_odd_primes_no_solution
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp7 : 7 ≤ p) (hq7 : 7 ≤ q) (hqp : q < p)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) :
    x ^ p ≠ y ^ q + 1 := by
  intro h
  have hpair := UnitModule.unit_filtration_pairwise_of_solution p (A3.Bsub p p) q
    (by omega) (by omega) x y hx hy h
  have hann : (UnitModule.plusAugIdeal p (A3.Bsub p p) q).annihilator =
      (UnitModule.topUnitAnn p (A3.Bsub p p) q *
        UnitModule.middleUnitAnn p (A3.Bsub p p) q (Fact.out : q.Prime).pos) *
          UnitModule.bottomUnitAnn p (A3.Bsub p p) q (Fact.out : q.Prime).pos := by
    rw [UnitModule.plusAugIdeal_annihilator_of_solution p (A3.Bsub p p) q
      (by omega) (by omega) x y hx hy h,
      UnitModule.unit_filtration_product_of_solution p (A3.Bsub p p) q
        (by omega) (by omega) x y hx hy h]
  have hnonzero := ideal_triple_product_ne_bot
    (MonoidAlgebra (ZMod q) (G p (A3.Bsub p p)))
    (UnitModule.plusAugIdeal p (A3.Bsub p p) q) (UnitModule.topUnitAnn p (A3.Bsub p p) q)
    (UnitModule.middleUnitAnn p (A3.Bsub p p) q (Fact.out : q.Prime).pos)
    (UnitModule.bottomUnitAnn p (A3.Bsub p p) q (Fact.out : q.Prime).pos)
    hann hpair.1 (by rw [sup_comm]; exact hpair.2.2)
    (UnitModule.middleUnitAnn_ne_top p (A3.Bsub p p) q hqp)
  exact hnonzero (literal_plus_top_bottom_eq_bot p q hp7 hq7 hqp x y hx hy h)

end Catalan.Thaine
end
end


-- Catalan.Final.Assembly
section
namespace Catalan

theorem mihailescu_odd_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) : x ^ p ≠ y ^ q + 1 := by
  apply Thaine.odd_primes_no_solution_of_large ?_ p q hp hq hp2 hq2 x y hx hy
  intro r s hr hs hr7 hs7 hsr X Y hX hY
  have finalPrimeLeft : Fact r.Prime := ⟨hr⟩
  have finalPrimeRight : Fact s.Prime := ⟨hs⟩
  exact Thaine.literal_large_odd_primes_no_solution r s hr7 hs7 hsr X Y hX hY

theorem case_one (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (h1 : ¬ (q ≡ 1 [MOD p])) (h2 : ¬ (p ≡ 1 [MOD q])) (hd : DensityInput p q)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) : x ^ p ≠ y ^ q + 1 := by
  clear h1 h2 hd
  exact mihailescu_odd_primes p q hp hq hp2 hq2 x y hx hy

theorem prime_exponent_classification (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (x y : ℤ) (hx : 1 < x) (hy : 1 < y) (h : x ^ p = y ^ q + 1) :
    p = 2 ∧ q = 3 ∧ x = 3 ∧ y = 2 :=
  Thaine.prime_classification_of_odd_impossible mihailescu_odd_primes p q hp hq x y hx hy h

theorem catalan_int (x y : ℤ) (a b : ℕ) (ha : 1 < a) (hb : 1 < b) (hx : 1 < x) (hy : 1 < y)
    (h : x ^ a = y ^ b + 1) : a = 2 ∧ b = 3 ∧ x = 3 ∧ y = 2 :=
  reduce_to_primes prime_exponent_classification x y a b ha hb hx hy h

theorem catalans_conjecture (a b x y : ℕ) (ha : 1 < a) (hb : 1 < b) (hx : 0 < x) (hy : 0 < y)
    (heq : x ^ a - y ^ b = 1) : a = 2 ∧ b = 3 ∧ x = 3 ∧ y = 2 :=
  Thaine.natural_classification_of_prime prime_exponent_classification a b x y ha hb hx hy heq

theorem q_lt_three_sq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hp5 : 5 ≤ p)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1) : q < 3 * (p - 1) ^ 2 :=
  False.elim (mihailescu_odd_primes p q hp hq hp2 hq2 x y hx hy h)

end Catalan
end

