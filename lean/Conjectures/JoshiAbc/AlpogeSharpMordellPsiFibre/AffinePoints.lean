import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.ChartRegularity
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.MarkedPullback

namespace PsiFibre
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section
variable {F : Type} [Field F]

def evalSpec (a : F) : SpecK F ⟶ PolySpec F :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))

def point (a : F) : SpecK F ⟶ PolyLine F := evalSpec a ≫ affinePolynomial F

theorem point_over (a : F) : point a ≫ PolyLine F ↘ SpecK F = 𝟙 _ := by
  rw [point, Category.assoc, affinePolynomial_over]
  change Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a)) ≫ Spec.map _ = _
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x : 2
  exact Polynomial.eval_C

theorem point_injective : Function.Injective (point : F → (SpecK F ⟶ PolyLine F)) := by
  intro a b h
  have h' := (cancel_mono (affinePolynomial F)).mp h
  have hr := Spec.map_injective h'
  exact (Polynomial.eval_X).symm.trans
    ((congrArg (fun f : CommRingCat.of (Polynomial F) ⟶ CommRingCat.of F => f Polynomial.X) hr).trans Polynomial.eval_X)

theorem section_ext {X : Scheme.{0}} (f : X ⟶ SpecK F) {p q : SpecK F ⟶ X}
    (hp : p ≫ f = 𝟙 _) (hq : q ≫ f = 𝟙 _)
    (h : p (IsLocalRing.closedPoint F) = q (IsLocalRing.closedPoint F)) : p = q := by
  simpa [hp] using PsiFibreMarkedCurve.geometric_point_over_section f q hq p h

theorem section_closed {X : Scheme.{0}} (f : X ⟶ SpecK F) [IsSeparated f] {p : SpecK F ⟶ X}
    (hp : p ≫ f = 𝟙 _) : IsClosed {p (IsLocalRing.closedPoint F)} := by
  have := isClosedImmersion_of_comp_eq_id f p hp
  have h := p.isClosedEmbedding.isClosed_range
  rwa [Set.range_eq_singleton] at h
  exact fun u => congrArg (fun t => p t) (Subsingleton.elim u _)

theorem affinePolynomialPoint {q : SpecK F ⟶ PolySpec F}
    (hq : q ≫ Spec.map (CommRingCat.ofHom Polynomial.C) = 𝟙 _) : ∃ a, q = evalSpec a := by
  obtain ⟨g,rfl⟩ := Spec.map_surjective q
  change Spec.map g ≫ Spec.map (CommRingCat.ofHom Polynomial.C) = 𝟙 _ at hq
  rw [← Spec.map_comp, ← Spec.map_id] at hq
  have hh := Spec.map_injective hq
  refine ⟨g Polynomial.X, congrArg Spec.map ?_⟩
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro a
    exact (congrArg (fun f : CommRingCat.of F ⟶ CommRingCat.of F => f a) hh).trans Polynomial.eval_C.symm
  · exact Polynomial.eval_X.symm

theorem section_of_mem_chart {q : SpecK F ⟶ PolyLine F} (hq : q ≫ PolyLine F ↘ SpecK F = 𝟙 _)
    {j : PolySpec F ⟶ PolyLine F} [IsOpenImmersion j]
    (hj : j ≫ PolyLine F ↘ SpecK F = Spec.map (CommRingCat.ofHom Polynomial.C))
    (hm : q (IsLocalRing.closedPoint F) ∈ j.opensRange) : ∃ a, q = evalSpec a ≫ j := by
  have hsub : Set.range q ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (IsLocalRing.closedPoint F)]
    exact hm
  let l := IsOpenImmersion.lift j q hsub
  have fac : l ≫ j = q := IsOpenImmersion.lift_fac .. 
  have hl : l ≫ Spec.map (CommRingCat.ofHom Polynomial.C) = 𝟙 _ := by
    rw [← hj, ← Category.assoc, fac, hq]
  obtain ⟨a,ha⟩ := affinePolynomialPoint hl
  exact ⟨a, ha ▸ fac.symm⟩

theorem transform_generic (a : RatFunc F ≃ₐ[F] RatFunc F) :
    (Spec.map (polToField F) ≫ affinePolynomial F) ≫ (transform F a).hom =
      Spec.map a.toRingEquiv.toCommRingCatIso.hom ≫ Spec.map (polToField F) ≫ affinePolynomial F :=
  (realizeAut F a).choose_spec.2

theorem transform_on_ring (a : RatFunc F ≃ₐ[F] RatFunc F)
    {R : CommRingCat.{0}} [IsReduced R] (ι : R ⟶ CommRingCat.of (RatFunc F)) (hi : Function.Injective ι.hom)
    (l r : CommRingCat.of (Polynomial F) ⟶ R)
    (hl : l ≫ ι = polToField F) (hr : r ≫ ι = polToField F ≫ a.toRingEquiv.toCommRingCatIso.hom) :
    (Spec.map l ≫ affinePolynomial F) ≫ (transform F a).hom = Spec.map r ≫ affinePolynomial F := by
  have : IsDominant (Spec.map ι) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical ι.hom).mpr
      (((RingHom.injective_iff_ker_eq_bot _).mp hi).le.trans bot_le)⟩
  have := Scheme.IsSeparated.psiFibre_of_isSeparated (PolyLine F ↘ SpecK F)
  apply ext_of_isDominant (ι := Spec.map ι)
  rw [Category.assoc, ← Category.assoc, ← Spec.map_comp, hl, ← Category.assoc, transform_generic,
    ← Category.assoc (Spec.map ι), ← Spec.map_comp, hr, Spec.map_comp, Category.assoc]

theorem transform_linear_point (a b x : F) (hn : a ≠ 0) :
    point x ≫ (transform F (linearSubst a b hn)).hom = point (x*a + b) := by
  let R := CommRingCat.of (Polynomial F)
  let g : R ⟶ R := CommRingCat.ofHom
    (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X * Polynomial.C a + Polynomial.C b))
  have hr : g ≫ polToField F = polToField F ≫ (linearSubst a b hn).toRingEquiv.toCommRingCatIso.hom := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro r
      change algebraMap (Polynomial F) (RatFunc F) (Polynomial.eval₂ _ _ (Polynomial.C r)) =
        linearSubst a b hn (algebraMap _ _ (Polynomial.C r))
      rw [Polynomial.eval₂_C, RatFunc.algebraMap_C]
      exact ((linearSubst a b hn).commutes r).symm
    · change algebraMap (Polynomial F) (RatFunc F) (Polynomial.eval₂ _ _ Polynomial.X) =
        linearSubst a b hn (algebraMap _ _ Polynomial.X)
      rw [Polynomial.eval₂_X, RatFunc.algebraMap_X, linearSubst_X, map_add, map_mul, RatFunc.algebraMap_X,
        RatFunc.algebraMap_C, RatFunc.algebraMap_C]
  have h := transform_on_ring (linearSubst a b hn) (polToField F) (RatFunc.algebraMap_injective F)
    (𝟙 R) g (Category.id_comp _) hr
  have hcomp : evalSpec x ≫ Spec.map g = evalSpec (x*a+b) := by
    change Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom x)) ≫ Spec.map g = _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro r
      simp [g]
    · simp [g]
      exact mul_comm _ _
  change (evalSpec x ≫ affinePolynomial F) ≫ _ = evalSpec (x*a+b) ≫ _
  have h' : affinePolynomial F ≫ (transform F (linearSubst a b hn)).hom = Spec.map g ≫ affinePolynomial F := by
    have hi : Spec.map (𝟙 R) = 𝟙 (PolySpec F) := Spec.map_id _
    rw [hi, Category.id_comp] at h
    exact h
  rw [Category.assoc, h', ← Category.assoc, hcomp]

end
end PsiFibre
