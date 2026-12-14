import Conjectures.Erdos.MerelFrobeniusDegree.B14
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Conjectures.Erdos.MerelFrobeniusDegree.B15
import Conjectures.Erdos.MerelFrobeniusDegree.S03

-- Polarization.SmallExtensionChartMap
section

/-!
# Functoriality of affine chart sections in the base algebra

Pullback along the base map respects both the scalar functions induced
from the base and the sections pulled back from the original scheme.
-/

open CategoryTheory AlgebraicGeometry MerelFD.Seesaw TensorProduct

universe u

namespace MerelFD.Polarization

variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
  {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
  (φ : R →ₐ[K] S) {U : A.left.Opens}

theorem sectionBasePreimage (U : A.left.Opens) :
    sectionBaseFst A S ⁻¹ᵁ U ≤ sectionBaseMap A φ ⁻¹ᵁ (sectionBaseFst A R ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, sectionBaseMap_fst]

/-- Pullback between the two inverse images of the same open. -/
noncomputable abbrev sectionBaseApp (U : A.left.Opens) :
    Γ(sectionBaseScheme A R, sectionBaseFst A R ⁻¹ᵁ U) ⟶
      Γ(sectionBaseScheme A S, sectionBaseFst A S ⁻¹ᵁ U) :=
  (sectionBaseMap A φ).appLE _ _ (sectionBasePreimage A φ U)

private theorem congr_appLE {X Y : Scheme.{u}} {f g : X ⟶ Y} {V : Y.Opens} {W : X.Opens}
    (h : f = g) (hf : W ≤ f ⁻¹ᵁ V) (hg : W ≤ g ⁻¹ᵁ V) :
    f.appLE V W hf = g.appLE V W hg := by
  subst g
  rfl

theorem sectionBaseApp_fst (b : Γ(A.left, U)) :
    sectionBaseApp A φ U ((sectionBaseFst A R).app U b) = (sectionBaseFst A S).app U b := by
  have he : (sectionBaseFst A R).app U ≫ sectionBaseApp A φ U = (sectionBaseFst A S).app U :=
    (Scheme.Hom.comp_appLE (sectionBaseMap A φ) (sectionBaseFst A R) U _
      (sectionBasePreimage A φ U)).symm.trans
      ((congr_appLE (sectionBaseMap_fst A φ) _ le_rfl).trans (Scheme.Hom.app_eq_appLE _).symm)
  exact congrArg (fun t : Γ(A.left, U) ⟶ Γ(sectionBaseScheme A S, sectionBaseFst A S ⁻¹ᵁ U) =>
    t b) he

theorem sectionBaseApp_scalar (U : A.left.Opens) (r : R) :
    sectionBaseApp A φ U (chartScalar (sectionBaseSnd A R) (sectionBaseFst A R ⁻¹ᵁ U) r) =
      chartScalar (sectionBaseSnd A S) (sectionBaseFst A S ⁻¹ᵁ U) (φ r) := by
  let f := sectionBaseMap A φ
  let V := sectionBaseFst A R ⁻¹ᵁ U
  let W := sectionBaseFst A S ⁻¹ᵁ U
  let t := chartScalar (sectionBaseSnd A R) V r
  apply TopCat.Presheaf.section_ext (sectionBaseScheme A S).sheaf W
  intro y hy
  have hy' : f y ∈ V := sectionBasePreimage A φ U hy
  have hg : (sectionBaseScheme A S).presheaf.germ W y hy (sectionBaseApp A φ U t) =
      f.stalkMap y ((sectionBaseScheme A R).presheaf.germ V (f y) hy' t) :=
    ((sectionBaseScheme A S).presheaf.germ_res_apply (homOfLE (sectionBasePreimage A φ U))
      y hy (f.app V t)).trans (f.germ_stalkMap_apply V y hy' t).symm
  exact hg.trans ((congrArg (f.stalkMap y) (germ_chartScalar (sectionBaseSnd A R) V
    (f y) hy' r)).trans ((congrFun (coeffPull_ringScalar A φ r) y).trans
      (germ_chartScalar (sectionBaseSnd A S) W y hy (φ r)).symm))

/-- On an affine open, change of base acts on the first tensor factor. -/
theorem sectionBaseApp_chartTensor (hU : IsAffineOpen U) :
    let _ := chartAlgebra A.hom U
    ∀ z : R ⊗[K] Γ(A.left, U),
      sectionBaseApp A φ U (chartTensor R A.hom hU z) =
        chartTensor S A.hom hU (Algebra.TensorProduct.map φ (AlgHom.id K Γ(A.left, U)) z) := by
  intro _ z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact (congrArg (sectionBaseApp A φ U) (map_add (chartTensor R A.hom hU) x y)).trans
      ((map_add (sectionBaseApp A φ U).hom _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans (by rw [map_add, map_add])))
  | tmul r b =>
    have hr : chartTensor R A.hom hU (r ⊗ₜ[K] b) =
        chartScalar (sectionBaseSnd A R) (sectionBaseFst A R ⁻¹ᵁ U) r *
          (sectionBaseFst A R).app U b := chartTensor_tmul R A.hom hU r b
    have hs : chartTensor S A.hom hU (φ r ⊗ₜ[K] b) =
        chartScalar (sectionBaseSnd A S) (sectionBaseFst A S ⁻¹ᵁ U) (φ r) *
          (sectionBaseFst A S).app U b := chartTensor_tmul S A.hom hU (φ r) b
    rw [hr, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hs]
    exact (map_mul (sectionBaseApp A φ U).hom _ _).trans
      (congrArg₂ (· * ·) (sectionBaseApp_scalar A φ U r) (sectionBaseApp_fst A φ b))

end MerelFD.Polarization

end

-- Polarization.SmallExtensionTensor
section

/-!
# Tensoring a small extension

The socle generator identifies the kernel with a copy of the base field.
Tensoring this exact pair over a field preserves both exactness and the
injectivity of the first arrow.
-/

open TensorProduct

namespace MerelFD.Polarization

variable {K R S : Type*} [Field K] [CommRing R] [CommRing S]
  [Algebra K R] [Algebra K S] (B : Type*) [CommRing B] [Algebra K B]

theorem small_tensor_surjective (φ : R →ₐ[K] S) (hs : Function.Surjective φ) :
    Function.Surjective (Algebra.TensorProduct.map φ (AlgHom.id K B)) :=
  Algebra.TensorProduct.map_surjective φ (AlgHom.id K B) hs Function.surjective_id

variable (K) in
theorem socle_tmul_injective {ε : R} (hε : ε ≠ 0) :
    Function.Injective (fun b : B => ε ⊗ₜ[K] b) := by
  let u := LinearMap.toSpanSingleton K R ε
  have hi : Function.Injective u := smul_left_injective K hε
  have ht := Module.Flat.rTensor_preserves_injective_linearMap (M := B) u hi
  intro x y h
  apply (TensorProduct.lid K B).symm.injective
  apply ht
  rw [TensorProduct.lid_symm_apply, TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul,
    LinearMap.rTensor_tmul, show u 1 = ε from LinearMap.toSpanSingleton_apply_one K R ε]
  exact h

theorem small_tensor_kernel (φ : R →ₐ[K] S) (π : R →ₐ[K] K) {ε : R} (hε : ε ≠ 0)
    (hm : ∀ r : R, r * ε = algebraMap K R (π r) * ε)
    (hker : RingHom.ker φ = Ideal.span {ε}) (hs : Function.Surjective φ)
    (z : R ⊗[K] B) :
    Algebra.TensorProduct.map φ (AlgHom.id K B) z = 0 ↔ ∃! b : B, z = ε ⊗ₜ[K] b := by
  let u := LinearMap.toSpanSingleton K R ε
  have hex : Function.Exact u φ.toLinearMap := by
    intro r
    change r ∈ RingHom.ker φ ↔ ∃ c : K, c • ε = r
    rw [hker, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨π s, (Algebra.smul_def _ _).trans (hm s).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨algebraMap K R c, (Algebra.smul_def _ _).symm⟩
  have hmap (b : B) : u.rTensor B ((TensorProduct.lid K B).symm b) = ε ⊗ₜ[K] b := by
    rw [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul,
      show u 1 = ε from LinearMap.toSpanSingleton_apply_one K R ε]
  change φ.toLinearMap.rTensor B z = 0 ↔ _
  refine (rTensor_exact B hex hs z).trans ?_
  constructor
  · rintro ⟨w, rfl⟩
    have hw : u.rTensor B w = ε ⊗ₜ[K] (TensorProduct.lid K B w) := by
      rw [← hmap, LinearEquiv.symm_apply_apply]
    exact ⟨_, hw, fun b hb => socle_tmul_injective K B hε (hb.symm.trans hw)⟩
  · rintro ⟨b, hb, _⟩
    exact ⟨(TensorProduct.lid K B).symm b, (hmap b).trans hb.symm⟩

end MerelFD.Polarization

end

-- Polarization.SmallExtensionChart
section

/-!
# Small extensions on affine charts

The change of base map on sections is surjective. In its kernel a
section has a unique coefficient on the original chart. The coefficient
is characterized by an equation of germs at every point.
-/

open CategoryTheory AlgebraicGeometry MerelFD.Seesaw TensorProduct

universe u

namespace MerelFD.Polarization

variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
  {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
  (φ : R →ₐ[K] S) {U : A.left.Opens}

theorem chart_eq_tmul_iff (hU : IsAffineOpen U) (ε : R)
    (z : Γ(sectionBaseScheme A R, sectionBaseFst A R ⁻¹ᵁ U)) (b : Γ(A.left, U)) :
    let _ := chartAlgebra A.hom U
    z = chartTensor R A.hom hU (ε ⊗ₜ[K] b) ↔
      ∀ (w : sectionBaseScheme A R) (hw : sectionBaseFst A R w ∈ U),
        (sectionBaseScheme A R).presheaf.germ (sectionBaseFst A R ⁻¹ᵁ U) w hw z =
          ringScalar (sectionBaseSnd A R) ε w *
            (sectionBaseFst A R).stalkMap w (A.left.presheaf.germ U (sectionBaseFst A R w) hw b) := by
  intro _
  let p := sectionBaseFst A R
  let q := sectionBaseSnd A R
  have ht : chartTensor R A.hom hU (ε ⊗ₜ[K] b) =
      chartScalar q (p ⁻¹ᵁ U) ε * p.app U b := chartTensor_tmul R A.hom hU ε b
  rw [ht]
  have hg (w : sectionBaseScheme A R) (hw : p w ∈ U) :
      (sectionBaseScheme A R).presheaf.germ (p ⁻¹ᵁ U) w hw
        (chartScalar q (p ⁻¹ᵁ U) ε * p.app U b) =
        ringScalar q ε w * p.stalkMap w (A.left.presheaf.germ U (p w) hw b) :=
    (map_mul ((sectionBaseScheme A R).presheaf.germ (p ⁻¹ᵁ U) w hw).hom _ _).trans
      (congrArg₂ (· * ·) (germ_chartScalar q (p ⁻¹ᵁ U) w hw ε)
        (p.germ_stalkMap_apply U w hw b).symm)
  constructor
  · rintro rfl
    exact hg
  · intro h
    apply TopCat.Presheaf.section_ext (sectionBaseScheme A R).sheaf (p ⁻¹ᵁ U)
    exact fun w hw => (h w hw).trans (hg w hw).symm

theorem small_chart_surjective (hU : IsAffineOpen U) (hs : Function.Surjective φ) :
    Function.Surjective (sectionBaseApp A φ U) := by
  let _ := chartAlgebra A.hom U
  let _ := chartAlgebra (sectionBaseSnd A S) (sectionBaseFst A S ⁻¹ᵁ U)
  intro y
  obtain ⟨v, rfl⟩ := (chartTensor S A.hom hU).surjective y
  obtain ⟨z, rfl⟩ := small_tensor_surjective Γ(A.left, U) φ hs v
  exact ⟨_, sectionBaseApp_chartTensor A φ hU z⟩

theorem small_chart_kernel (hU : IsAffineOpen U) (π : R →ₐ[K] K) {ε : R}
    (hε : ε ≠ 0) (hm : ∀ r : R, r * ε = algebraMap K R (π r) * ε)
    (hker : RingHom.ker φ = Ideal.span {ε}) (hs : Function.Surjective φ)
    (z : Γ(sectionBaseScheme A R, sectionBaseFst A R ⁻¹ᵁ U)) :
    sectionBaseApp A φ U z = 0 ↔ ∃! b : Γ(A.left, U),
      ∀ (w : sectionBaseScheme A R) (hw : sectionBaseFst A R w ∈ U),
        (sectionBaseScheme A R).presheaf.germ (sectionBaseFst A R ⁻¹ᵁ U) w hw z =
          ringScalar (sectionBaseSnd A R) ε w *
            (sectionBaseFst A R).stalkMap w (A.left.presheaf.germ U (sectionBaseFst A R w) hw b) := by
  let _ := chartAlgebra A.hom U
  let _ := chartAlgebra (sectionBaseSnd A R) (sectionBaseFst A R ⁻¹ᵁ U)
  let _ := chartAlgebra (sectionBaseSnd A S) (sectionBaseFst A S ⁻¹ᵁ U)
  obtain ⟨v, rfl⟩ := (chartTensor R A.hom hU).surjective z
  rw [sectionBaseApp_chartTensor A φ hU,
    map_eq_zero_iff _ (chartTensor S A.hom hU).injective,
    small_tensor_kernel Γ(A.left, U) φ π hε hm hker hs v]
  refine existsUnique_congr fun b => ?_
  exact (chartTensor R A.hom hU).injective.eq_iff.symm.trans
    (chart_eq_tmul_iff A hU ε _ b)

theorem small_chart_zero (hU : IsAffineOpen U) {ε : R} (hφε : φ ε = 0)
    (z : Γ(sectionBaseScheme A R, sectionBaseFst A R ⁻¹ᵁ U)) (b : Γ(A.left, U))
    (he : ∀ (w : sectionBaseScheme A R) (hw : sectionBaseFst A R w ∈ U),
        (sectionBaseScheme A R).presheaf.germ (sectionBaseFst A R ⁻¹ᵁ U) w hw z =
          ringScalar (sectionBaseSnd A R) ε w *
            (sectionBaseFst A R).stalkMap w (A.left.presheaf.germ U (sectionBaseFst A R w) hw b)) :
    sectionBaseApp A φ U z = 0 := by
  let _ := chartAlgebra A.hom U
  rw [(chart_eq_tmul_iff A hU ε z b).mpr he, sectionBaseApp_chartTensor A φ hU,
    Algebra.TensorProduct.map_tmul, hφε, TensorProduct.zero_tmul, map_zero]

theorem small_chart_coeff_zero (hU : IsAffineOpen U) {ε : R} (hε : ε ≠ 0)
    (b : Γ(A.left, U))
    (he : ∀ (w : sectionBaseScheme A R) (hw : sectionBaseFst A R w ∈ U),
      ringScalar (sectionBaseSnd A R) ε w *
        (sectionBaseFst A R).stalkMap w (A.left.presheaf.germ U (sectionBaseFst A R w) hw b) = 0) :
    b = 0 := by
  let _ := chartAlgebra A.hom U
  let _ := chartAlgebra (sectionBaseSnd A R) (sectionBaseFst A R ⁻¹ᵁ U)
  have hz : (0 : Γ(sectionBaseScheme A R, sectionBaseFst A R ⁻¹ᵁ U)) =
      chartTensor R A.hom hU (ε ⊗ₜ[K] b) :=
    (chart_eq_tmul_iff A hU ε _ b).mpr fun w hw =>
      (map_zero ((sectionBaseScheme A R).presheaf.germ _ w hw).hom).trans (he w hw).symm
  apply socle_tmul_injective K Γ(A.left, U) hε
  change ε ⊗ₜ[K] b = ε ⊗ₜ[K] (0 : Γ(A.left, U))
  rw [TensorProduct.tmul_zero]
  exact (map_eq_zero_iff _ (chartTensor R A.hom hU).injective).mp hz.symm

end MerelFD.Polarization

end

-- Polarization.SmallStep
section

namespace MerelFD.Polarization

universe u

/-- A small extension with a chosen generator of its one-dimensional kernel. -/
structure SmallStep (K R S : Type u) [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] where
  φ : R →ₐ[K] S
  π : R →ₐ[K] K
  τ : S →ₐ[K] K
  ε : R
  ne : ε ≠ 0
  aug : π ε = 0
  soc : ∀ r, r * ε = algebraMap K R (π r) * ε
  surj : Function.Surjective φ
  ker : RingHom.ker φ = Ideal.span {ε}
  comp : τ.comp φ = π

variable {K R S : Type u} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

theorem step_square_zero (s : SmallStep K R S) : s.ε * s.ε = 0 := by
  rw [s.soc, s.aug, map_zero, zero_mul]

theorem step_image_zero (s : SmallStep K R S) : s.φ s.ε = 0 := by
  change s.ε ∈ RingHom.ker s.φ
  rw [s.ker]
  exact Ideal.mem_span_singleton_self _

theorem step_exists [FiniteDimensional K R] [IsLocalRing R]
    (π : R →ₐ[K] K) (hπ : RingHom.ker π ≠ ⊥) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra K T) (_ : IsLocalRing T)
      (_ : FiniteDimensional K T) (s : SmallStep K R T),
      s.π = π ∧ Module.finrank K T < Module.finrank K R := by
  obtain ⟨ε, hε, hπε, hm⟩ := exists_socle_element π hπ
  obtain ⟨hl, hf, hd, τ, hτ⟩ := small_quotient π hε hπε
  let I := Ideal.span ({ε} : Set R)
  have hk : RingHom.ker (Ideal.Quotient.mkₐ K I) = I := by
    ext r
    exact Ideal.Quotient.eq_zero_iff_mem
  exact ⟨R ⧸ I, inferInstance, inferInstance, hl, hf,
    ⟨Ideal.Quotient.mkₐ K I, π, τ, ε, hε, hπε, hm, Ideal.Quotient.mkₐ_surjective K I, hk, hτ⟩,
      rfl, hd⟩

end MerelFD.Polarization

end

-- Polarization.SmallStepMap
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw

universe u
noncomputable section

variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
  {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

theorem map_closedSlice (s : SmallStep K R S) :
    closedSlice A s.τ ≫ sectionBaseMap A s.φ = closedSlice A s.π := by
  apply pullback.hom_ext
  · rw [Category.assoc, sectionBaseMap_fst, closedSlice_fst, closedSlice_fst]
  · have h : CommRingCat.ofHom s.φ.toRingHom ≫ CommRingCat.ofHom s.τ.toRingHom =
        CommRingCat.ofHom s.π.toRingHom := by
      ext r
      exact DFunLike.congr_fun s.comp r
    rw [Category.assoc, sectionBaseMap_snd, ← Category.assoc, closedSlice_snd,
      Category.assoc, ← Spec.map_comp, h, closedSlice_snd]

theorem map_closedSlice_apply (s : SmallStep K R S) (z : A.left) :
    sectionBaseMap A s.φ (closedSlice A s.τ z) = closedSlice A s.π z :=
  congrArg (fun f : A.left ⟶ sectionBaseScheme A R => f z) (map_closedSlice A s)

theorem sectionBaseMap_point (φ : R →ₐ[K] S) (w : sectionBaseScheme A S) :
    sectionBaseFst A R (sectionBaseMap A φ w) = sectionBaseFst A S w :=
  congrArg (fun g : sectionBaseScheme A S ⟶ A.left => g w) (sectionBaseMap_fst A φ)

theorem sectionBaseMap_bijective [FiniteDimensional K R] [IsLocalRing R]
    [FiniteDimensional K S] [IsLocalRing S] (s : SmallStep K R S) :
    Function.Bijective (sectionBaseMap A s.φ) := by
  refine ⟨fun u v h => ?_, fun w => ?_⟩
  · have h' := congrArg (sectionBaseFst A R) h
    rw [sectionBaseMap_point, sectionBaseMap_point] at h'
    exact (closedSlice_inverse A s.τ u).symm.trans
      ((congrArg (closedSlice A s.τ) h').trans (closedSlice_inverse A s.τ v))
  · exact ⟨closedSlice A s.τ (sectionBaseFst A R w),
      (map_closedSlice_apply A s _).trans (closedSlice_inverse A s.π w)⟩

/-- Base case of induction on a local Artin algebra. -/
theorem closedSlice_iso (π : R →ₐ[K] K) (h : RingHom.ker π = ⊥) :
    sectionBaseFst A R ≫ closedSlice A π = 𝟙 _ := by
  have hπ : Function.Injective π := (RingHom.injective_iff_ker_eq_bot π.toRingHom).mpr h
  have he : CommRingCat.ofHom π.toRingHom ≫ CommRingCat.ofHom (algebraMap K R) = 𝟙 _ := by
    ext r
    exact hπ (π.commutes (π r))
  apply pullback.hom_ext
  · rw [Category.assoc, closedSlice_fst, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, closedSlice_snd, ← Category.assoc, Category.id_comp,
      show sectionBaseFst A R ≫ A.hom =
        sectionBaseSnd A R ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) from pullback.condition,
      Category.assoc, ← Spec.map_comp, he, Spec.map_id, Category.comp_id]

end

end MerelFD.Polarization

end

-- Polarization.LocalFrameLiftUnit
section

/-!
# Lifting units on a chart across a small extension

On an affine chart the map on functions is surjective. A lift of a unit
is a unit since every point has a preimage and the stalk maps are local.
-/

namespace MerelFD.Polarization

open CategoryTheory AlgebraicGeometry MerelFD.Seesaw

universe u

variable {K R S : Type u} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (A : Over (Spec (.of K))) {U : A.left.Opens}

private theorem lift_germ (φ : R →ₐ[K] S)
    (z : Γ(sectionBaseScheme A R, sectionBaseFst A R ⁻¹ᵁ U))
    (y : sectionBaseScheme A S) (hy : sectionBaseFst A S y ∈ U) :
    (sectionBaseMap A φ).stalkMap y ((sectionBaseScheme A R).presheaf.germ
      (sectionBaseFst A R ⁻¹ᵁ U) (sectionBaseMap A φ y) (sectionBasePreimage A φ U hy) z) =
    (sectionBaseScheme A S).presheaf.germ (sectionBaseFst A S ⁻¹ᵁ U) y hy
      (sectionBaseApp A φ U z) := by
  let f := sectionBaseMap A φ
  let V := sectionBaseFst A R ⁻¹ᵁ U
  exact (f.germ_stalkMap_apply V y (sectionBasePreimage A φ U hy) z).trans
    ((sectionBaseScheme A S).presheaf.germ_res_apply (homOfLE (sectionBasePreimage A φ U))
      y hy (f.app V z)).symm

variable [FiniteDimensional K R] [IsLocalRing R] [FiniteDimensional K S] [IsLocalRing S]
    (s : SmallStep K R S)

theorem small_chart_unit_lift (hU : IsAffineOpen U)
    (z : Γ(sectionBaseScheme A S, sectionBaseFst A S ⁻¹ᵁ U)ˣ) :
    ∃ t : Γ(sectionBaseScheme A R, sectionBaseFst A R ⁻¹ᵁ U)ˣ,
      sectionBaseApp A s.φ U t = z.val := by
  obtain ⟨t, ht⟩ := small_chart_surjective A s.φ hU s.surj z.val
  have h : IsUnit t := by
    apply (sectionBaseScheme A R).toRingedSpace.isUnit_of_isUnit_germ (sectionBaseFst A R ⁻¹ᵁ U) t
    intro w hw
    obtain ⟨y, rfl⟩ := (sectionBaseMap_bijective A s).surjective w
    change sectionBaseFst A R (sectionBaseMap A s.φ y) ∈ U at hw
    rw [sectionBaseMap_point] at hw
    apply IsUnit.of_map ((sectionBaseMap A s.φ).stalkMap y).hom
    have he := lift_germ A s.φ t y hw
    rw [ht] at he
    exact he.symm ▸ z.isUnit.map ((sectionBaseScheme A S).presheaf.germ _ y hw).hom
  exact ⟨h.unit, ht⟩

/-- Lift a family of units that is regular on the inverse image of an affine open. -/
theorem small_chart_regular_lift (hU : IsAffineOpen U) (b : UnitField (sectionBaseScheme A S))
    (hb : ∀ y, sectionBaseFst A S y ∈ U → UnitRegularAt b y) :
    ∃ a : UnitField (sectionBaseScheme A R),
      (∀ w, sectionBaseFst A R w ∈ U → UnitRegularAt a w) ∧
      ∀ y, sectionBaseFst A S y ∈ U → unitPull (sectionBaseMap A s.φ) a y = b y := by
  classical
  let V := sectionBaseFst A R ⁻¹ᵁ U
  let X := sectionBaseScheme A R
  obtain ⟨z, hz, _⟩ := unit_gluing (sectionBaseFst A S ⁻¹ᵁ U) b hb
  obtain ⟨t, ht⟩ := small_chart_unit_lift A s hU z
  let a : UnitField X := fun w => if hw : w ∈ V then
    Units.map (X.presheaf.germ V w hw).hom.toMonoidHom t else 1
  have ha (w : X) (hw : w ∈ V) :
      X.presheaf.germ V w hw t.val = (a w : X.presheaf.stalk w) := by
    dsimp only [a]
    rw [dite_eq_left hw]
    rfl
  refine ⟨a, fun _ hw => ⟨V, hw, t, ha⟩, fun y hy => Units.ext ?_⟩
  have he := lift_germ A s.φ t.val y hy
  rw [ht, hz y hy] at he
  exact (congrArg ((sectionBaseMap A s.φ).stalkMap y)
    (ha _ (sectionBasePreimage A s.φ U hy)).symm).trans he

end MerelFD.Polarization

end
