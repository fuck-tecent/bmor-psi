import Conjectures.Erdos.MerelFrobeniusDegree.B13
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

-- Polarization.SectionBaseMap
section

/-!
# Change of algebra for coordinates of sections

For a map of base algebras, pullback acts on the expansion of a section
by applying the algebra map to each coefficient.
-/

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw

universe u v

variable {X Y : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]

noncomputable def coeffPullHom (g : Y ⟶ X) : Coeff X →+* Coeff Y where
  toFun := coeffPull g
  map_one' := funext fun y => map_one (g.stalkMap y).hom
  map_mul' a b := funext fun y => map_mul (g.stalkMap y).hom (a (g y)) (b (g y))
  map_zero' := funext fun y => map_zero (g.stalkMap y).hom
  map_add' a b := funext fun y => map_add (g.stalkMap y).hom (a (g y)) (b (g y))

theorem coeffPull_ringScalar_comp (g : Y ⟶ X) (p : X ⟶ Spec (.of R)) (r : R) :
    coeffPull g (ringScalar p r) = ringScalar (g ≫ p) r :=
  funext fun y =>
    g.germ_stalkMap_apply ⊤ y trivial (p.appTop ((Scheme.ΓSpecIso (.of R)).inv r))

theorem coeffPull_ringScalar_of_comm (p : X ⟶ Spec (.of R)) (q : Y ⟶ Spec (.of S))
    (g : Y ⟶ X) (φ : R →+* S) (h : g ≫ p = q ≫ Spec.map (CommRingCat.ofHom φ)) (r : R) :
    coeffPull g (ringScalar p r) = ringScalar q (φ r) := by
  rw [coeffPull_ringScalar_comp, h]
  have he : (Scheme.ΓSpecIso (.of R)).inv ≫ (q ≫ Spec.map (CommRingCat.ofHom φ)).appTop =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of S)).inv ≫ q.appTop := by
    rw [Scheme.Hom.comp_appTop, Scheme.ΓSpecIso_inv_naturality_assoc]
  exact funext fun y => congrArg (Y.presheaf.germ ⊤ y trivial)
    (congrArg (fun t : CommRingCat.of R ⟶ Γ(Y, ⊤) => t r) he)

variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
    [Algebra K R] [Algebra K S] (φ : R →ₐ[K] S)

/-- The pullback of the base morphism induced by a map of algebras. -/
noncomputable def sectionBaseMap : sectionBaseScheme A S ⟶ sectionBaseScheme A R :=
  pullback.lift (sectionBaseFst A S)
    (sectionBaseSnd A S ≫ Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
      have hh : CommRingCat.ofHom (algebraMap K R) ≫ CommRingCat.ofHom φ.toRingHom =
          CommRingCat.ofHom (algebraMap K S) := by
        ext k
        exact φ.commutes k
      rw [Category.assoc, ← Spec.map_comp, hh]
      exact pullback.condition)

theorem sectionBaseMap_fst : sectionBaseMap A φ ≫ sectionBaseFst A R = sectionBaseFst A S :=
  pullback.lift_fst _ _ _

theorem sectionBaseMap_snd : sectionBaseMap A φ ≫ sectionBaseSnd A R =
    sectionBaseSnd A S ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) :=
  pullback.lift_snd _ _ _

theorem coeffPull_ringScalar (r : R) :
    coeffPull (sectionBaseMap A φ) (ringScalar (sectionBaseSnd A R) r) =
      ringScalar (sectionBaseSnd A S) (φ r) :=
  coeffPull_ringScalar_of_comm _ _ _ φ.toRingHom (sectionBaseMap_snd A φ) r

variable (L : GermLine A.left) {ι : Type v} [Fintype ι] (e : Module.Basis ι K (SectionSpace A L))

theorem section_base_change (c : ι → R) :
    coeffPull (sectionBaseMap A φ) (∑ i, ringScalar (sectionBaseSnd A R) (c i) *
      coeffPull (sectionBaseFst A R) (e i).val) =
    ∑ i, ringScalar (sectionBaseSnd A S) (φ (c i)) *
      coeffPull (sectionBaseFst A S) (e i).val := by
  refine (map_sum (coeffPullHom (sectionBaseMap A φ)) _ _).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  change coeffPull _ _ * coeffPull _ _ = _
  rw [coeffPull_ringScalar, ← coeffPull_comp, sectionBaseMap_fst]

theorem section_base_change_unique (c : ι → R) (d : ι → S)
    (h : coeffPull (sectionBaseMap A φ) (∑ i, ringScalar (sectionBaseSnd A R) (c i) *
      coeffPull (sectionBaseFst A R) (e i).val) =
      ∑ i, ringScalar (sectionBaseSnd A S) (d i) * coeffPull (sectionBaseFst A S) (e i).val) :
    (fun i => φ (c i)) = d :=
  section_base_unique A L S e _ d ((section_base_change A φ L e c).symm.trans h)

end MerelFD.Polarization

end

-- Polarization.SmallExtension
section

/-!
# Small extensions of augmented local algebras

The last nonzero power of the maximal ideal provides a socle element.
Killing this element preserves the augmentation and decreases the dimension.
-/

namespace MerelFD.Polarization

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
  [IsLocalRing R] [FiniteDimensional K R]

/-- A nonzero socle element in the augmentation ideal. -/
theorem exists_socle_element (π : R →ₐ[K] K) (hπ : RingHom.ker π ≠ ⊥) :
    ∃ ε : R, ε ≠ 0 ∧ π ε = 0 ∧ ∀ r : R, r * ε = algebraMap K R (π r) * ε := by
  let I := RingHom.ker π
  have : IsArtinianRing R := IsArtinianRing.of_finite K R
  have hI : I = IsLocalRing.maximalIdeal R := IsLocalRing.ker_eq_maximalIdeal π.toRingHom
    (fun c => ⟨algebraMap K R c, π.commutes c⟩)
  have hn : IsNilpotent I := by
    rw [hI, ← IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact IsArtinianRing.isNilpotent_jacobson R
  obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero (pos_nilpotencyClass_iff.mpr hn).ne'
  obtain ⟨hz, hne⟩ := nilpotencyClass_eq_succ_iff.mp he
  have hn' : n ≠ 0 := by
    intro h
    rw [h, zero_add, pow_one] at hz
    exact hπ hz
  obtain ⟨ε, hmem, hε⟩ := (Submodule.ne_bot_iff (I ^ n : Ideal R)).mp hne
  refine ⟨ε, hε, Ideal.pow_le_self hn' hmem, fun r => ?_⟩
  have hr : r - algebraMap K R (π r) ∈ I := by
    change π (r - algebraMap K R (π r)) = 0
    rw [map_sub, π.commutes]
    exact sub_self _
  have ht := Ideal.mul_mem_mul hr hmem
  rw [← pow_succ', hz] at ht
  exact sub_eq_zero.mp ((sub_mul _ _ _).symm.trans (show _ = 0 from ht))

/-- The augmentation descends through the quotient, which is local of
strictly smaller finite dimension. -/
theorem small_quotient (π : R →ₐ[K] K) {ε : R} (hε : ε ≠ 0) (hπε : π ε = 0) :
    let S := R ⧸ Ideal.span {ε}
    IsLocalRing S ∧ FiniteDimensional K S ∧ Module.finrank K S < Module.finrank K R ∧
      ∃ π' : S →ₐ[K] K, π'.comp (Ideal.Quotient.mkₐ K (Ideal.span {ε})) = π := by
  let I : Ideal R := Ideal.span {ε}
  have hI : I ≤ RingHom.ker π := by
    unfold I
    rw [Ideal.span_singleton_le_iff_mem]
    exact hπε
  let π' := Ideal.Quotient.liftₐ I π (fun _ hx => hI hx)
  have : Nontrivial (R ⧸ I) := π'.toRingHom.domain_nontrivial
  let q := (Ideal.Quotient.mkₐ K I).toLinearMap
  have hs : Function.Surjective q := Ideal.Quotient.mkₐ_surjective K I
  have hf : FiniteDimensional K (R ⧸ I) := Module.Finite.of_surjective q hs
  refine ⟨IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
    hf, ?_, π', Ideal.Quotient.liftₐ_comp _ _ _⟩
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_surjective hs) fun e => ?_
  have hi : Function.Injective q :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.symm).mpr hs
  have hz : q ε = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  exact hε (hi (hz.trans (map_zero q).symm))

end MerelFD.Polarization

end
