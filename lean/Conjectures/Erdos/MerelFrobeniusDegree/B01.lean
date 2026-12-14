import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Algebra
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Conjectures.Erdos.MerelFrobeniusDegree.D05
import Conjectures.Erdos.MerelFrobeniusDegree.R02
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.AlgebraicGeometry.Stalk

-- Polarization.FrobeniusDescent
section

namespace MerelFD.Polarization

private theorem flat_tower_descent (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Module.FaithfullyFlat S T] [Module.Flat R T] : Module.Flat R S := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro M N _ _ _ _ g hg
  rw [← LinearMap.baseChange_eq_lTensor,
    ← Module.FaithfullyFlat.lTensor_injective_iff_injective S T,
    ← LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_baseChange,
    LinearMap.coe_comp, LinearEquiv.coe_coe, EquivLike.comp_injective,
    LinearMap.coe_comp, LinearEquiv.coe_coe, EquivLike.injective_comp,
    LinearMap.baseChange_eq_lTensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap g hg

theorem flat_of_faithfullyFlat_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (u : R →+* S) (v : S →+* T) (hv : v.FaithfullyFlat) (h : (v.comp u).Flat) :
    u.Flat := by
  algebraize [u, v, v.comp u]
  exact flat_tower_descent R S T

variable {A B : Type*} [CommRing A] [CommRing B]

theorem faithfullyFlat_of_flat_local [IsLocalRing A] [IsLocalRing B] (f : A →+* B)
    [IsLocalHom f] (hf : f.Flat) : f.FaithfullyFlat := by
  let _ := f.toAlgebra
  exact @Module.FaithfullyFlat.of_flat_of_isLocalHom A B _ _ _ _ _ hf
    (inferInstanceAs (IsLocalHom f))

variable (p : ℕ) [Fact p.Prime] [CharP A p] [CharP B p]

theorem frobenius_flat_descent (f : A →+* B) (hf : f.FaithfullyFlat)
    (h : (frobenius B p).Flat) : (frobenius A p).Flat := by
  apply flat_of_faithfullyFlat_comp (frobenius A p) f hf
  rw [RingHom.frobenius_comm]
  exact hf.flat.comp h

theorem frobenius_flat_descent_local [IsLocalRing A] [IsLocalRing B] (f : A →+* B)
    [IsLocalHom f] (hf : f.Flat) (h : (frobenius B p).Flat) : (frobenius A p).Flat :=
  frobenius_flat_descent p f (faithfullyFlat_of_flat_local f hf) h

theorem frobenius_flat_equiv (e : A ≃+* B) :
    (frobenius A p).Flat ↔ (frobenius B p).Flat :=
  ⟨frobenius_flat_descent p e.symm.toRingHom (.of_bijective e.symm.bijective),
    frobenius_flat_descent p e.toRingHom (.of_bijective e.bijective)⟩

end MerelFD.Polarization

end

-- Polarization.FrobeniusStalk
section

open CategoryTheory AlgebraicGeometry

universe u

namespace MerelFD.Polarization

def StalkFrobeniusFlat (p : ℕ) [Fact p.Prime] {X : Scheme.{u}} (x : X) : Prop :=
  ∃ _ : CharP (X.presheaf.stalk x) p, (frobenius (X.presheaf.stalk x) p).Flat

variable {X Y : Scheme.{u}} {p : ℕ} [Fact p.Prime]

theorem StalkFrobeniusFlat.of_flat (f : X ⟶ Y) [Flat f] {x : X}
    (h : StalkFrobeniusFlat p x) : StalkFrobeniusFlat p (f x) := by
  obtain ⟨hc, hflat⟩ := h
  have hf := faithfullyFlat_of_flat_local (f.stalkMap x).hom (Flat.stalkMap f x)
  have := (f.stalkMap x).hom.charP hf.injective p
  exact ⟨this, frobenius_flat_descent p (f.stalkMap x).hom hf hflat⟩

theorem stalkFrobeniusFlat_of_surjective (f : X ⟶ Y) [Flat f] [Surjective f]
    (h : ∀ x : X, StalkFrobeniusFlat p x) (y : Y) : StalkFrobeniusFlat p y := by
  obtain ⟨x, rfl⟩ := f.surjective y
  exact (h x).of_flat f

theorem stalkFrobeniusFlat_of_cover {ι : Type*} {Z : ι → Scheme.{u}}
    (f : ∀ i, Z i ⟶ X) [∀ i, Flat (f i)] (hc : ∀ x : X, ∃ i, x ∈ Set.range (f i))
    (h : ∀ i (z : Z i), StalkFrobeniusFlat p z) (x : X) : StalkFrobeniusFlat p x := by
  obtain ⟨i, z, rfl⟩ := hc x
  exact (h i z).of_flat (f i)

variable (p)

theorem stalkFrobeniusFlat_equiv_iff {x : X} {y : Y}
    (e : X.presheaf.stalk x ≃+* Y.presheaf.stalk y) :
    StalkFrobeniusFlat p x ↔ StalkFrobeniusFlat p y := by
  constructor
  · rintro ⟨hc, hflat⟩
    have := e.symm.toRingHom.charP e.symm.injective p
    exact ⟨this, (frobenius_flat_equiv p e).mp hflat⟩
  · rintro ⟨hc, hflat⟩
    have := e.toRingHom.charP e.injective p
    exact ⟨this, (frobenius_flat_equiv p e).mpr hflat⟩

theorem stalkFrobeniusFlat_open_iff (f : X ⟶ Y) [IsOpenImmersion f] (x : X) :
    StalkFrobeniusFlat p (f x) ↔ StalkFrobeniusFlat p x :=
  stalkFrobeniusFlat_equiv_iff p (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv

theorem stalkFrobeniusFlat_iso_iff (e : X ≅ Y) (x : X) :
    StalkFrobeniusFlat p (e.hom x) ↔ StalkFrobeniusFlat p x :=
  stalkFrobeniusFlat_open_iff p e.hom x

end MerelFD.Polarization

end

-- Polarization.FrobeniusFinite
section

namespace MerelFD.Polarization

open Polynomial

/-- Frobenius on a finite type algebra over a perfect field is finite. -/
theorem frobenius_finite (K A : Type*) [Field K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (p : ℕ) [Fact p.Prime] [CharP K p] [CharP A p]
    [PerfectRing K p] : (frobenius A p).Finite := by
  refine RingHom.finite_iff_isIntegral_and_finiteType.mpr ⟨?_, ?_⟩
  · intro x
    refine ⟨X ^ p - C x, monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero, ?_⟩
    simp [frobenius_def]
  · apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K A)
    have h : (frobenius A p).comp (algebraMap K A) =
        (algebraMap K A).comp (frobenius K p) := by
      ext x
      simp [frobenius_def]
    rw [h]
    exact (RingHom.finiteType_algebraMap.mpr inferInstance).comp
      (RingHom.FiniteType.of_surjective _ (frobeniusEquiv K p).surjective)

end MerelFD.Polarization

end

-- Polarization.FrobeniusOpen
section

namespace MerelFD.Polarization

open scoped nonZeroDivisors

/-- Transfer generic freeness of a finite map to prime localizations when the
denominators from the source are cofinal for divisibility in the target. -/
private theorem finite_flat_open_aux {R S : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [CommRing S] (g : R →+* S) (hg : g.Finite) :
    ∃ f : R, f ≠ 0 ∧ ∀ (P : Ideal R) [P.IsPrime], f ∉ P →
      ∀ (Q : Ideal S) [Q.IsPrime] (h : P = Q.comap g),
        (∀ y ∉ Q, ∃ x ∉ P, y ∣ g x) → (Localization.localRingHom P Q g h).Flat := by
  let : Algebra R S := g.toAlgebra
  have : Module.Finite R S := hg
  have := Module.finitePresentation_of_finite R S
  obtain ⟨f, hf, hfree, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    R⁰ (LocalizedModule.mkLinearMap R⁰ S) (FractionRing R)
  have hsub : (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) ⊆ Module.freeLocus R S :=
    Module.basicOpen_subset_freeLocus_iff.mpr inferInstance
  refine ⟨f, mem_nonZeroDivisors_iff_ne_zero.mp hf, ?_⟩
  intro P hP hfP Q hQ h hdiv
  have hmem : (⟨P, hP⟩ : PrimeSpectrum R) ∈ Module.freeLocus R S := hsub hfP
  have hle : Algebra.algebraMapSubmonoid S P.primeCompl ≤ Q.primeCompl := by
    rintro _ ⟨x, hx, rfl⟩
    exact fun hxQ ↦ hx (show x ∈ P from h.symm ▸ (show x ∈ Q.comap g from hxQ))
  have : IsLocalization (Algebra.algebraMapSubmonoid S P.primeCompl)
      (Localization.AtPrime Q) := by
    refine (IsLocalization.iff_of_le_of_exists_dvd _ Q.primeCompl hle ?_).mpr inferInstance
    intro y hy
    obtain ⟨x, hx, hyx⟩ := hdiv y hy
    exact ⟨g x, ⟨x, hx, rfl⟩, hyx⟩
  let : Algebra (Localization.AtPrime P) (Localization.AtPrime Q) :=
    (Localization.localRingHom P Q g h).toAlgebra
  have : IsScalarTower R (Localization.AtPrime P) (Localization.AtPrime Q) :=
    .of_algebraMap_eq fun x ↦ (Localization.localRingHom_to_map P Q g h x).symm
  have : Module.Free (Localization.AtPrime P) (Localization.AtPrime Q) :=
    (Module.mem_freeLocus_of_isLocalization ⟨P, hP⟩ (Localization.AtPrime P)
      (Localization.AtPrime Q) (IsScalarTower.toAlgHom R S (Localization.AtPrime Q)).toLinearMap).mp
        hmem
  exact inferInstanceAs (Module.Flat (Localization.AtPrime P) (Localization.AtPrime Q))

theorem charP_atPrime {A : Type*} [CommRing A] [IsDomain A] (P : Ideal A) [P.IsPrime]
    (p : ℕ) [CharP A p] : CharP (Localization.AtPrime P) p :=
  charP_of_injective_algebraMap (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors) p

/-- Frobenius is flat at every prime of a nonempty principal open. -/
theorem exists_flat_frobenius_open (K A : Type*) [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (p : ℕ) [Fact p.Prime] [CharP K p] [CharP A p]
    [PerfectRing K p] :
    ∃ f : A, f ≠ 0 ∧ ∀ (P : Ideal A) [P.IsPrime], f ∉ P →
      letI := charP_atPrime P p
      (frobenius (Localization.AtPrime P) p).Flat := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨f, hf, hopen⟩ := finite_flat_open_aux (frobenius A p) (frobenius_finite K A p)
  refine ⟨f, hf, ?_⟩
  intro P hP hfP
  let := charP_atPrime P p
  have h : P = P.comap (frobenius A p) := by
    ext x
    exact (hP.pow_mem_iff_mem p (Fact.out : p.Prime).pos).symm
  have he : Localization.localRingHom P P (frobenius A p) h =
      frobenius (Localization.AtPrime P) p :=
    Localization.localRingHom_unique P P _ _ fun x ↦ (map_pow _ x p).symm
  rw [← he]
  exact hopen P hfP P h fun y hy ↦ ⟨y, hy, dvd_pow_self y (Fact.out : p.Prime).ne_zero⟩

end MerelFD.Polarization

end

-- Polarization.FrobeniusPoint
section

open CategoryTheory AlgebraicGeometry

universe u

namespace MerelFD.Polarization

/-- An integral proper scheme over an algebraically closed field of positive
characteristic has a closed point where the Frobenius on the stalk is flat. -/
theorem exists_frobenius_point {K : Type u} [Field K] [IsAlgClosed K]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of K)) [IsProper f]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ x : X, IsClosed {x} ∧ StalkFrobeniusFlat p x := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨U, hU, hx₀, _⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top x₀)
  have : Nonempty U := ⟨⟨x₀, hx₀⟩⟩
  let φ : K →+* Γ(X, U) := (f.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom
  let : Algebra K Γ(X, U) := φ.toAlgebra
  have : Algebra.FiniteType K Γ(X, U) := by
    change φ.FiniteType
    exact (f.finiteType_appLE (isAffineOpen_top _) hU (by simp)).comp
      (.of_surjective _ (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv.surjective)
  have : CharP Γ(X, U) p := charP_of_injective_ringHom φ.injective p
  obtain ⟨s, hs, hflat⟩ := exists_flat_frobenius_open K Γ(X, U) p
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hne := (X.basicOpen s).ne_bot_iff_nonempty.mp ((basicOpen_eq_bot_iff s).not.mpr hs)
  obtain ⟨x, hx, hclosed⟩ := nonempty_inter_closedPoints hne (X.basicOpen s).isOpen.isLocallyClosed
  refine ⟨x, hclosed, ?_⟩
  let y : U := ⟨x, X.basicOpen_le s hx⟩
  let P := (hU.primeIdealOf y).asIdeal
  let := X.presheaf.algebra_section_stalk y
  have := hU.isLocalization_stalk y
  let e := (IsLocalization.algEquiv P.primeCompl (X.presheaf.stalk y)
    (Localization.AtPrime P)).toRingEquiv
  have := charP_atPrime P p
  have := e.toRingHom.charP e.injective p
  exact ⟨this, (frobenius_flat_equiv p e).mpr
    (hflat P ((hU.mem_basicOpen_iff_notMem_primeIdealOf y s).mp hx))⟩

end MerelFD.Polarization

end

-- Polarization.FrobeniusGroup
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Intersection

universe u

namespace MerelFD.Polarization

variable {p : ℕ} [Fact p.Prime]

theorem frobenius_flat_atPrime {R : Type*} [CommRing R] [CharP R p]
    (h : (frobenius R p).Flat) (P : Ideal R) [hP : P.IsPrime] :
    ∃ _ : CharP (Localization.AtPrime P) p, (frobenius (Localization.AtPrime P) p).Flat := by
  have hc : CharP (Localization.AtPrime P) p := by
    obtain ⟨q, hq⟩ := CharP.exists (Localization.AtPrime P)
    have hd := CharP.dvd_of_ringHom (algebraMap R (Localization.AtPrime P)) p q
    have e := ((Fact.out : p.Prime).eq_one_or_self_of_dvd q hd).resolve_left
      (CharP.char_ne_one (Localization.AtPrime P) q)
    exact e ▸ hq
  refine ⟨hc, ?_⟩
  have he : P = P.comap (frobenius R p) := by
    ext a
    exact (hP.pow_mem_iff_mem p (Fact.out : p.Prime).pos).symm
  have eq : Localization.localRingHom P P (frobenius R p) he =
      frobenius (Localization.AtPrime P) p :=
    Localization.localRingHom_unique P P _ _ fun x ↦ (map_pow _ x p).symm
  rw [← eq]
  exact h.localRingHom P P he

theorem stalkFrobeniusFlat_spec {R : CommRingCat.{u}} [CharP R p]
    (h : (frobenius R p).Flat) (z : Spec R) : StalkFrobeniusFlat p z := by
  let P : PrimeSpectrum R := z
  let e := (Spec.stalkIso R P).commRingCatIsoToRingEquiv
  obtain ⟨hc, hf⟩ := frobenius_flat_atPrime h P.asIdeal
  have := e.toRingHom.charP e.injective p
  exact ⟨this, (frobenius_flat_equiv p e).mpr hf⟩

theorem flat_fromSpecStalk {X : Scheme.{u}} (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hx]
  change Flat (Spec.map (X.presheaf.germ U x hx) ≫ hU.fromSpec)
  have : Flat (Spec.map (X.presheaf.germ U x hx)) := by
    apply Flat.SpecMap_iff.mpr
    let : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
    have := hU.isLocalization_stalk ⟨x, hx⟩
    exact IsLocalization.flat (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  exact Flat.comp (Spec.map (X.presheaf.germ U x hx)) hU.fromSpec

theorem StalkFrobeniusFlat.of_specializes {X : Scheme.{u}} {x y : X}
    (h : StalkFrobeniusFlat p y) (hxy : x ⤳ y) : StalkFrobeniusFlat p x := by
  have hx : x ∈ Set.range (X.fromSpecStalk y) := by
    rw [Scheme.range_fromSpecStalk]
    exact hxy
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨hc, hf⟩ := h
  have := flat_fromSpecStalk y
  exact (stalkFrobeniusFlat_spec hf z).of_flat (X.fromSpecStalk y)

theorem stalkFrobeniusFlat_of_group {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {A : Over (Spec (.of Ω))} [LocallyOfFiniteType A.hom] (G : PointLaw A)
    (h : ∃ x : A.left, IsClosed {x} ∧ StalkFrobeniusFlat p x) (y : A.left) :
    StalkFrobeniusFlat p y := by
  obtain ⟨x, hx, hflat⟩ := h
  have := LocallyOfFiniteType.jacobsonSpace A.hom
  obtain ⟨z, hyz, hz⟩ := nonempty_inter_closedPoints
    (Set.singleton_nonempty y).closure isClosed_closure.isLocallyClosed
  obtain ⟨a, rfl⟩ := translation_transitive G x z hx hz
  exact ((stalkFrobeniusFlat_iso_iff p (translation G a) x).mpr hflat).of_specializes
    (specializes_iff_mem_closure.mpr hyz)

theorem stalkFrobeniusFlat_of_baseChange (Ω : Type u) [Field Ω]
    {K : Type u} [Field K] [Algebra K Ω] (A : Over (Spec (.of K)))
    (h : ∀ z : ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj A).left,
      StalkFrobeniusFlat p z) (x : A.left) : StalkFrobeniusFlat p x := by
  let k := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  have : Surjective k := ⟨Function.surjective_to_subsingleton (α := Spec (.of Ω)) k⟩
  have : Flat k := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  exact stalkFrobeniusFlat_of_surjective (pullback.fst A.hom k) h x

theorem stalkFrobeniusFlat_group (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    {K : Type u} [Field K] [Algebra K Ω] [CharP K p]
    {A : Over (Spec (.of K))} [IsProper A.hom] (G : PointLaw A)
    [IsIntegral ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj A).left]
    (x : A.left) : StalkFrobeniusFlat p x := by
  let k := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  let V := (Over.pullback k).obj A
  have : IsProper V.hom := inferInstanceAs (IsProper (pullback.snd A.hom k))
  have : CharP Ω p := charP_of_injective_ringHom (algebraMap K Ω).injective p
  exact stalkFrobeniusFlat_of_baseChange Ω A
    (stalkFrobeniusFlat_of_group (baseChangeLaw G k) (exists_frobenius_point V.hom p)) x

theorem stalkFrobeniusFlat_finiteField {K : Type u} [Field K] [Fintype K] [CharP K p]
    {A : Over (Spec (.of K))} [IsProper A.hom] [GeometricallyConnected A.hom]
    [IsReduced A.left] (G : PointLaw A) (x : A.left) : StalkFrobeniusFlat p x := by
  let k := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  let V := (Over.pullback k).obj A
  have : IsReduced (Spec (.of (AlgebraicClosure K))) :=
    (affine_isReduced_iff _).mpr inferInstance
  have : IsReduced V.left := MerelFD.Rigidity.isReduced_pullback_finiteField A.hom k
  have : IrreducibleSpace V.left := baseChange_irreducible k G
  have : IsIntegral V.left := by apply isIntegral_of_irreducibleSpace_of_isReduced
  exact stalkFrobeniusFlat_group (AlgebraicClosure K) G x

end MerelFD.Polarization

end
