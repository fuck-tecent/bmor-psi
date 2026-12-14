import Conjectures.Erdos.MerelFrobeniusDegree.B10
import Conjectures.Erdos.MerelFrobeniusDegree.S03
import Conjectures.Erdos.MerelFrobeniusDegree.B14
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Conjectures.Erdos.MerelFrobeniusDegree.S04
import Conjectures.Erdos.MerelFrobeniusDegree.B08

-- Polarization.AdditiveRepresentative
section

namespace MerelFD.Polarization

open CategoryTheory AlgebraicGeometry MerelFD.Seesaw

universe u
variable {X Y : Scheme.{u}}

/-- A finite affine cover, keeping one chart containing the marked point. -/
theorem pointed_cover [CompactSpace X] {K : Type u} [Field K] (x : Spec (.of K) ⟶ X) :
    ∃ (ι : Type u) (_ : Finite ι) (U : ι → X.Opens) (i : ι), (∀ j, IsAffineOpen (U j)) ∧
      iSup U = ⊤ ∧ ∀ z, x z ∈ U i := by
  let a : Spec (.of K) := Classical.arbitrary _
  obtain ⟨W, hw, hW, e, he⟩ := exists_affine_frame 1 (x a)
  obtain ⟨ι, hι, U, _, ha, hU, _, i, rfl⟩ := finite_frame_cover 1 W hW e he
  exact ⟨ι, hι, U, i, ha, hU, fun z => (Subsingleton.elim a z) ▸ hw⟩

theorem regular_difference_pull (f : X ⟶ Y) {a b : Coeff Y} {x : X}
    (h : SectionAt 1 (a - b) (f x)) : SectionAt 1 (coeffPull f a - coeffPull f b) x := by
  have he : coeffPull f (a - b) = coeffPull f a - coeffPull f b :=
    funext fun z => map_sub (f.stalkMap z).hom _ _
  simpa only [he, map_one] using sectionAt_pull f h

theorem regular_difference_trans {a b c : Coeff X} {x : X}
    (h : SectionAt 1 (a - b) x) (h' : SectionAt 1 (b - c) x) : SectionAt 1 (a - c) x := by
  simpa only [sub_add_sub_cancel] using sectionAt_one_add h h'

theorem regular_difference_flip {a b : Coeff X} {x : X}
    (h : SectionAt 1 (a - b) x) : SectionAt 1 (b - a) x := by
  simpa only [zero_sub, neg_sub] using sectionAt_one_sub (sectionAt_one_zero x) h

variable {ι : Type*} {U : ι → Y.Opens} {a : ι → Coeff Y}

/-- A choice of a representative, modulo regular functions, on an open. -/
def Representative (U : ι → Y.Opens) (a : ι → Coeff Y) (W : Y.Opens) (b : Coeff Y) :=
  ∀ i, ∀ y ∈ W ⊓ U i, SectionAt 1 (b - a i) y

theorem representative_difference (hU : iSup U = ⊤) {W V : Y.Opens} {b c : Coeff Y}
    (hb : Representative U a W b) (hc : Representative U a V c) {y : Y}
    (hy : y ∈ W) (hy' : y ∈ V) : SectionAt 1 (b - c) y := by
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (show y ∈ iSup U by rw [hU]; trivial)
  exact regular_difference_trans (hb i y ⟨hy, hi⟩) (regular_difference_flip (hc i y ⟨hy', hi⟩))

theorem representative_pull (hU : iSup U = ⊤) {W : Y.Opens} {b : Coeff Y}
    (hb : Representative U a W b) (f : X ⟶ Y) (c : Coeff X)
    (hc : ∀ i, ∀ x : X, f x ∈ U i → SectionAt 1 (coeffPull f (a i) - c) x)
    (x : X) (hx : f x ∈ W) : SectionAt 1 (coeffPull f b - c) x := by
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (show f x ∈ iSup U by rw [hU]; trivial)
  exact regular_difference_trans (regular_difference_pull f (hb i (f x) ⟨hx, hi⟩)) (hc i x hi)

end MerelFD.Polarization

end

-- Polarization.BaseCompare
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw

universe u
noncomputable section

variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
  {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

variable (φ : R →ₐ[K] S)

abbrev baseSpec : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom φ.toRingHom)

abbrev baseTwice := pullback (sectionBaseSnd A R) (baseSpec φ)
abbrev firstTwice : baseTwice A φ ⟶ sectionBaseScheme A R := pullback.fst _ _
abbrev secondTwice : baseTwice A φ ⟶ Spec (.of S) := pullback.snd _ _

/-- Comparison from an iterated fibre product to direct base change. -/
def baseCompare : baseTwice A φ ⟶ sectionBaseScheme A S :=
  pullback.lift (firstTwice A φ ≫ sectionBaseFst A R) (secondTwice A φ) (by
    have h : Spec.map (CommRingCat.ofHom (algebraMap K S)) =
        baseSpec φ ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
      rw [baseSpec, ← Spec.map_comp]
      congr 1
      ext k
      exact (φ.commutes k).symm
    have he : firstTwice A φ ≫ sectionBaseSnd A R = secondTwice A φ ≫ baseSpec φ :=
      pullback.condition
    rw [Category.assoc, show sectionBaseFst A R ≫ A.hom =
      sectionBaseSnd A R ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) from pullback.condition,
      ← Category.assoc, he, Category.assoc, h])

theorem baseCompare_fst :
    baseCompare A φ ≫ sectionBaseFst A S = firstTwice A φ ≫ sectionBaseFst A R :=
  pullback.lift_fst ..

theorem baseCompare_snd :
    baseCompare A φ ≫ sectionBaseSnd A S = secondTwice A φ :=
  pullback.lift_snd ..

theorem baseCompare_map : baseCompare A φ ≫ sectionBaseMap A φ = firstTwice A φ := by
  apply pullback.hom_ext
  · rw [Category.assoc, sectionBaseMap_fst, baseCompare_fst]
  · rw [Category.assoc, sectionBaseMap_snd, ← Category.assoc, baseCompare_snd]
    exact pullback.condition.symm

theorem baseCompare_divides {a b : Coeff (sectionBaseScheme A R)}
    (h : ∀ w, coeffPull (sectionBaseMap A φ) a w ∣ coeffPull (sectionBaseMap A φ) b w)
    (z : baseTwice A φ) :
    coeffPull (firstTwice A φ) a z ∣ coeffPull (firstTwice A φ) b z := by
  rw [← baseCompare_map, coeffPull_comp, coeffPull_comp]
  exact map_dvd ((baseCompare A φ).stalkMap z).hom (h _)

end

end MerelFD.Polarization

end

-- Polarization.ClosedSlice
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw

universe u
noncomputable section

variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
  {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

variable (π : R →ₐ[K] K)

theorem aug_spec_id :
    Spec.map (CommRingCat.ofHom π.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K R)) = 𝟙 (Spec (.of K)) := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext k
  exact π.commutes k

def closedSlice : A.left ⟶ sectionBaseScheme A R :=
  pullback.lift (𝟙 _) (A.hom ≫ Spec.map (CommRingCat.ofHom π.toRingHom))
    (by rw [Category.assoc, aug_spec_id, Category.comp_id, Category.id_comp])

theorem closedSlice_fst : closedSlice A π ≫ sectionBaseFst A R = 𝟙 _ :=
  pullback.lift_fst ..

theorem closedSlice_snd : closedSlice A π ≫ sectionBaseSnd A R =
    A.hom ≫ Spec.map (CommRingCat.ofHom π.toRingHom) := pullback.lift_snd ..

theorem closedSlice_apply (x : A.left) : sectionBaseFst A R (closedSlice A π x) = x :=
  congrArg (fun f : A.left ⟶ A.left => f x) (closedSlice_fst A π)

variable [FiniteDimensional K R] [IsLocalRing R]

theorem closedSlice_surjective : Function.Surjective (closedSlice A π) := by
  have := IsArtinianRing.of_finite K R
  have : Subsingleton (Spec (.of R)) := inferInstanceAs (Subsingleton (PrimeSpectrum R))
  let j := Spec.map (CommRingCat.ofHom π.toRingHom)
  let f := pullback.fst (sectionBaseSnd A R) j
  let g := pullback.snd (sectionBaseSnd A R) j
  have he : f ≫ sectionBaseSnd A R = g ≫ j := pullback.condition
  have hj : j ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) = 𝟙 _ := aug_spec_id π
  have ht : f ≫ sectionBaseFst A R ≫ A.hom = g := by
    rw [show sectionBaseFst A R ≫ A.hom =
      sectionBaseSnd A R ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) from pullback.condition,
      ← Category.assoc, he, Category.assoc, hj, Category.comp_id]
  have hv : (f ≫ sectionBaseFst A R) ≫ closedSlice A π = f := by
    apply pullback.hom_ext
    · rw [Category.assoc, closedSlice_fst, Category.comp_id]
    · rw [Category.assoc, closedSlice_snd, Category.assoc, ← Category.assoc _ A.hom,
        ← Category.assoc f, ht]
      exact he.symm
  intro w
  obtain ⟨z, rfl⟩ := f.surjective w
  exact ⟨sectionBaseFst A R (f z), congrArg (fun k : _ ⟶ sectionBaseScheme A R => k z) hv⟩

theorem closedSlice_inverse (w : sectionBaseScheme A R) :
    closedSlice A π (sectionBaseFst A R w) = w := by
  obtain ⟨x, rfl⟩ := closedSlice_surjective A π w
  rw [closedSlice_apply]

include π in
theorem closedSlice_neighbourhood (w : sectionBaseScheme A R)
    {V : (sectionBaseScheme A R).Opens} (hw : w ∈ V) :
    ∃ U : A.left.Opens, IsAffineOpen U ∧ sectionBaseFst A R w ∈ U ∧ sectionBaseFst A R ⁻¹ᵁ U ≤ V := by
  have h : sectionBaseFst A R w ∈ closedSlice A π ⁻¹ᵁ V := by
    change closedSlice A π (sectionBaseFst A R w) ∈ V
    rwa [closedSlice_inverse]
  obtain ⟨U, hU, h₁, h₂⟩ := exists_isAffineOpen_mem_and_subset h
  refine ⟨U, hU, h₁, fun z hz => ?_⟩
  have hz' : closedSlice A π (sectionBaseFst A R z) ∈ V := h₂ hz
  rwa [closedSlice_inverse] at hz'

end

end MerelFD.Polarization

end

-- Polarization.FlatRelations
section

open scoped TensorProduct

namespace MerelFD.Polarization

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {ι : Type*} [Fintype ι]

theorem exists_relation_of_flat [Module.Flat R S] {Q : Type*} [AddCommGroup Q] [Module R Q]
    (v : ι → Q) (c : ι → S) (h : (∑ i, c i ⊗ₜ[R] v i : S ⊗[R] Q) = 0)
    (i₀ : ι) (J : Ideal R) (hc : c i₀ ∉ J.map (algebraMap R S)) :
    ∃ d : ι → R, (∑ i, d i • v i) = 0 ∧ d i₀ ∉ J := by
  classical
  let g : (ι → R) →ₗ[R] Q :=
    ∑ i, (LinearMap.proj i : (ι → R) →ₗ[R] R).smulRight (v i)
  have hg (d : ι → R) : g d = ∑ i, d i • v i := by
    simp [g, LinearMap.sum_apply]
  have hsingle (i : ι) : g (Pi.single i 1) = v i := by
    simp [hg, Pi.single_apply, ite_smul]
  let u : S ⊗[R] (ι → R) := ∑ i, c i ⊗ₜ[R] (Pi.single i 1 : ι → R)
  have hu : g.lTensor S u = 0 := by
    simpa only [u, map_sum, LinearMap.lTensor_tmul, hsingle] using h
  let ev := TensorProduct.piScalarRightHom R R S ι
  have hev : ev u i₀ = c i₀ := by
    simp [ev, u, Finset.sum_apply, Pi.single_apply, ite_smul]
  obtain ⟨t, ht⟩ := (Module.Flat.lTensor_exact S g.exact_subtype_ker_map u).mp hu
  by_contra! hn
  apply hc
  rw [← hev, ← ht]
  clear ht
  induction t with
  | tmul s d =>
    have hd : g d = 0 := d.property
    rw [hg] at hd
    rw [LinearMap.lTensor_tmul, Submodule.subtype_apply]
    change TensorProduct.piScalarRightHom R R S ι (s ⊗ₜ[R] (d : ι → R)) i₀ ∈ _
    simp only [TensorProduct.piScalarRightHom_tmul, Algebra.smul_def]
    exact Ideal.mul_mem_right s _ (Ideal.mem_map_of_mem _ (hn d hd))
  | add t t' ih ih' =>
    rw [map_add, map_add, Pi.add_apply]
    exact Ideal.add_mem _ ih ih'

theorem exists_relation_ne_zero_of_flat [Module.Flat R S]
    {Q : Type*} [AddCommGroup Q] [Module R Q] (v : ι → Q) (c : ι → S)
    (h : (∑ i, c i ⊗ₜ[R] v i : S ⊗[R] Q) = 0) (i₀ : ι) (hc : c i₀ ≠ 0) :
    ∃ d : ι → R, (∑ i, d i • v i) = 0 ∧ d i₀ ≠ 0 := by
  simpa using exists_relation_of_flat v c h i₀ (⊥ : Ideal R) (by simpa using hc)

private theorem tensor_quotient_zero {A : Type*} [CommRing A] [Algebra R A]
    (v : ι → A) (δ : A) (c : ι → S)
    (h : (1 : S) ⊗ₜ[R] δ ∣ ∑ i, c i ⊗ₜ[R] v i) :
    (∑ i, c i ⊗ₜ[R] (Ideal.Quotient.mk (Ideal.span {δ}) (v i))) = 0 := by
  let q := Ideal.Quotient.mkₐ R (Ideal.span {δ})
  have hq : q δ = 0 := Ideal.Quotient.mk_singleton_self δ
  have hm := map_dvd (Algebra.TensorProduct.map (AlgHom.id R S) q) h
  simp only [map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hq,
    TensorProduct.tmul_zero, zero_dvd_iff] at hm
  simpa only [q, Ideal.Quotient.mkₐ_eq_mk] using hm

theorem exists_divisible_of_flat [Module.Flat R S] {κ : Type*} [Finite κ]
    (A : κ → Type*) [∀ j, CommRing (A j)] [∀ j, Algebra R (A j)]
    (v : ι → ∀ j, A j) (δ : ∀ j, A j) (c : ι → S)
    (h : ∀ j, (1 : S) ⊗ₜ[R] δ j ∣ ∑ i, c i ⊗ₜ[R] v i j)
    (i₀ : ι) (J : Ideal R) (hc : c i₀ ∉ J.map (algebraMap R S)) :
    ∃ d : ι → R, (∀ j, δ j ∣ ∑ i, algebraMap R (A j) (d i) * v i j) ∧ d i₀ ∉ J := by
  classical
  let _ := Fintype.ofFinite κ
  let M (j : κ) := A j ⧸ Ideal.span {δ j}
  let w (i : ι) : ∀ j, M j := fun j => Ideal.Quotient.mk (Ideal.span {δ j}) (v i j)
  have hz : (∑ i, c i ⊗ₜ[R] w i) = 0 := by
    apply (TensorProduct.piRight R R S M).injective
    funext j
    simp only [map_zero, map_sum, Finset.sum_apply, Pi.zero_apply, TensorProduct.piRight_apply,
      TensorProduct.piRightHom_tmul]
    exact tensor_quotient_zero (fun i => v i j) (δ j) c (h j)
  obtain ⟨d, hd, hJ⟩ := exists_relation_of_flat w c hz i₀ J hc
  refine ⟨d, fun j => ?_, hJ⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  have he := congrFun hd j
  rw [Finset.sum_apply, Pi.zero_apply] at he
  rw [map_sum]
  simpa only [Pi.smul_apply, w, Algebra.smul_def, map_mul,
    Ideal.Quotient.mk_algebraMap] using he

theorem exists_divisible_ne_zero_of_flat [Module.Flat R S] {κ : Type*} [Finite κ]
    (A : κ → Type*) [∀ j, CommRing (A j)] [∀ j, Algebra R (A j)]
    (v : ι → ∀ j, A j) (δ : ∀ j, A j) (c : ι → S)
    (h : ∀ j, (1 : S) ⊗ₜ[R] δ j ∣ ∑ i, c i ⊗ₜ[R] v i j)
    (i₀ : ι) (hc : c i₀ ≠ 0) :
    ∃ d : ι → R, (∀ j, δ j ∣ ∑ i, algebraMap R (A j) (d i) * v i j) ∧ d i₀ ≠ 0 := by
  simpa using exists_divisible_of_flat A v δ c h i₀ (⊥ : Ideal R) (by simpa using hc)

end MerelFD.Polarization

end

-- Polarization.DivisorRelations
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw TensorProduct

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {X : Scheme.{u}}
    {ι κ : Type*} [Fintype ι]

theorem chart_dvd_iff_germ {U : X.Opens} (hU : IsAffineOpen U) (a b : Γ(X, U)) :
    a ∣ b ↔ ∀ x : X, ∀ hx : x ∈ U, X.presheaf.germ U x hx a ∣ X.presheaf.germ U x hx b := by
  rw [← Ideal.mem_span_singleton, hU.mem_ideal_iff]
  simp only [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]

theorem descend_chart_divisibility [Module.Flat R S] [Finite κ]
    (p : X ⟶ Spec (.of R)) (U : κ → X.Opens) (hU : ∀ j, IsAffineOpen (U j))
    (δ : ∀ j, Γ(X, U j)) (v : ι → ∀ j, Γ(X, U j)) (c : ι → S)
    (h : let q := Spec.map (CommRingCat.ofHom (algebraMap R S))
         let f := pullback.fst p q
         ∀ j, f.app (U j) (δ j) ∣
           ∑ i, chartScalar (pullback.snd p q) (f ⁻¹ᵁ U j) (c i) * f.app (U j) (v i j))
    (i₀ : ι) (J : Ideal R) (hc : c i₀ ∉ J.map (algebraMap R S)) :
    ∃ d : ι → R, (∀ j, δ j ∣ ∑ i, chartScalar p (U j) (d i) * v i j) ∧ d i₀ ∉ J := by
  let _ (j : κ) := chartAlgebra p (U j)
  refine exists_divisible_of_flat (fun j ↦ Γ(X, U j)) v δ c ?_ i₀ J hc
  intro j
  let q := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let f := pullback.fst p q
  let _ := chartAlgebra p (U j)
  let _ := chartAlgebra (pullback.snd p q) (f ⁻¹ᵁ U j)
  have hδ : chartTensor S p (hU j) ((1 : S) ⊗ₜ[R] δ j) = f.app (U j) (δ j) :=
    chartTensor_one_tmul S p (hU j) (δ j)
  have hv (i : ι) : chartTensor S p (hU j) (c i ⊗ₜ[R] v i j) =
      chartScalar (pullback.snd p q) (f ⁻¹ᵁ U j) (c i) * f.app (U j) (v i j) :=
    chartTensor_tmul S p (hU j) (c i) (v i j)
  rw [← map_dvd_iff (chartTensor S p (hU j)), hδ, map_sum]
  simp only [hv]
  exact h j

end MerelFD.Polarization

end

-- Polarization.DivisorRelationsSections
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} {ι : Type*} [Fintype ι]

private theorem chart_relation_at (p : X ⟶ Spec (.of R)) {U : X.Opens}
    (δ : Γ(X, U)) (v : ι → Γ(X, U)) (c : ι → R) (x : X) (hx : x ∈ U)
    {a : Coeff X} {b : ι → Coeff X} (e w : UnitField X)
    (ha : a x = (e x : X.presheaf.stalk x) * X.presheaf.germ U x hx δ)
    (hb : ∀ i, b i x = (w x : X.presheaf.stalk x) * X.presheaf.germ U x hx (v i)) :
    a x ∣ (∑ i, ringScalar p (c i) * b i) x ↔
      X.presheaf.germ U x hx δ ∣ X.presheaf.germ U x hx (∑ i, chartScalar p U (c i) * v i) := by
  have ht : (∑ i, ringScalar p (c i) * b i) x = (w x : X.presheaf.stalk x) *
      X.presheaf.germ U x hx (∑ i, chartScalar p U (c i) * v i) := by
    rw [Finset.sum_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.mul_apply, hb, map_mul, germ_chartScalar, mul_left_comm]
  rw [ha, ht, Units.mul_left_dvd, Units.dvd_mul_left]

private theorem chart_equation_pull (f : Y ⟶ X) {U : X.Opens} {a : Coeff X} {e : UnitField X}
    {δ : Γ(X, U)} (ha : ∀ x : X, ∀ hx : x ∈ U,
      a x = (e x : X.presheaf.stalk x) * X.presheaf.germ U x hx δ)
    (y : Y) (hy : y ∈ f ⁻¹ᵁ U) :
    coeffPull f a y = (unitPull f e y : Y.presheaf.stalk y) *
      Y.presheaf.germ (f ⁻¹ᵁ U) y hy (f.app U δ) := by
  rw [coeffPull_apply, ha (f y) hy, map_mul]
  exact congrArg (fun z : Y.presheaf.stalk y ↦ (unitPull f e y : Y.presheaf.stalk y) * z)
    (f.germ_stalkMap_apply U y hy δ)

private theorem common_affine_frame (N M : GermLine X) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧
      (∀ y ∈ U, FrameAt N (N.val x) y) ∧ (∀ y ∈ U, FrameAt M (M.val x) y) := by
  obtain ⟨V, hxV, hV⟩ := N.property x
  obtain ⟨W, hxW, hW⟩ := M.property x
  obtain ⟨U, hU, hx, h⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ V ⊓ W from ⟨hxV, hxW⟩)
  exact ⟨U, hx, hU, fun y hy ↦ hV y (h hy).1, fun y hy ↦ hW y (h hy).2⟩

theorem descend_section_divisibility [CompactSpace X] [Module.Flat R S]
    (p : X ⟶ Spec (.of R)) {M N : GermLine X} {a : Coeff X} {b : ι → Coeff X}
    (ha : IsSection N a) (hb : ∀ i, IsSection M (b i)) (c : ι → S)
    (h : let q := Spec.map (CommRingCat.ofHom (algebraMap R S))
         let f := pullback.fst p q
         ∀ y, coeffPull f a y ∣ (∑ i, ringScalar (pullback.snd p q) (c i) * coeffPull f (b i)) y)
    (i₀ : ι) (J : Ideal R) (hc : c i₀ ∉ J.map (algebraMap R S)) :
    ∃ d : ι → R, (∀ x, a x ∣ (∑ i, ringScalar p (d i) * b i) x) ∧ d i₀ ∉ J := by
  choose U hu hU he hw using common_affine_frame N M
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (U x : Set X))
    (fun x ↦ (U x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hu x⟩)
  choose δ hδ using fun j : F ↦ section_equation_on_open (he j.val) (fun y _ ↦ ha y)
  choose v hv using fun (i : ι) (j : F) ↦
    section_equation_on_open (hw j.val) (fun y _ ↦ hb i y)
  let q := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let f := pullback.fst p q
  let r := pullback.snd p q
  have hchart (j : F) : f.app (U j.val) (δ j) ∣
      ∑ i, chartScalar r (f ⁻¹ᵁ U j.val) (c i) * f.app (U j.val) (v i j) := by
    have hf : IsAffineHom f := isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback p q).flip (show IsAffineHom q from inferInstance)
    apply (chart_dvd_iff_germ ((hU j.val).preimage f) _ _).mpr
    intro y hy
    exact (chart_relation_at r _ (fun i ↦ f.app (U j.val) (v i j)) c y hy
      (a := coeffPull f a) (b := fun i ↦ coeffPull f (b i))
      (unitPull f (N.val j.val)) (unitPull f (M.val j.val))
      (chart_equation_pull f (hδ j) y hy) (fun i ↦ chart_equation_pull f (hv i j) y hy)).mp (h y)
  obtain ⟨d, hd, hd₀⟩ := descend_chart_divisibility p (fun j : F ↦ U j.val)
    (fun j ↦ hU j.val) δ v c hchart i₀ J hc
  refine ⟨d, fun x ↦ ?_, hd₀⟩
  obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
  let j : F := ⟨y, hy⟩
  exact (chart_relation_at p (δ j) (fun i ↦ v i j) d x hx (a := a) (b := b)
    (N.val y) (M.val y) (hδ j x hx) (fun i ↦ hv i j x hx)).mpr
    (map_dvd (X.presheaf.germ (U y) x hx).hom (hd j))

end MerelFD.Polarization

end
