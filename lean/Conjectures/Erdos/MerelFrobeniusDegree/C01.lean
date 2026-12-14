import Conjectures.Erdos.MerelFrobeniusDegree.B25
import Conjectures.Erdos.MerelFrobeniusDegree.B17
import Conjectures.Erdos.MerelFrobeniusDegree.B05
import Conjectures.Erdos.MerelFrobeniusDegree.B04
import Conjectures.Erdos.MerelFrobeniusDegree.D14
import Conjectures.Erdos.MerelFrobeniusDegree.B16
import Conjectures.Erdos.MerelFrobeniusDegree.B26

-- Cube.MixedFibre
section

namespace MerelFD.Cube

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MerelFD.Intersection MerelFD.Seesaw MerelFD.Polarization

universe u

variable {K : Type u} [Field K] {A : Over (Spec (.of K))}
    [IsProper A.hom] [GeometricallyConnected A.hom] [GeometricallyReduced A.hom]

/-- The diagonal supplies a rational point of every fibre of the third
projection. On each fibre the third variable is a constant parameter. -/
theorem mixed_fibre (G : PointLaw A) (L : GermLine A.left) (x : A.left)
    (h : LocalMixed G L x) :
    FibreTrivial (pullback.snd (parameterProduct A A).hom A.hom) (mixedFamily G L (𝟙 A)) := by
  intro F _ q
  let W := parameterProduct A A
  let p := pullback.snd W.hom A.hom
  let T := Over.mk (pullback.snd p q)
  have hW : IsProper W.hom := pairProper A A
  have hI : GeometricallyIntegral W.hom := group_square_geometrically_integral G
  have hp : GeometricallyIntegral p :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd W.hom A.hom))
  have hT : IsIntegral T.left :=
    GeometricallyIntegral.geometrically_isIntegral q _ _ (IsPullback.of_hasPullback p q)
  have hproper : IsProper T.hom :=
    inferInstanceAs (IsProper (pullback.snd (pullback.snd W.hom A.hom) q))
  let d := pairOver (pairOver (𝟙 A) (𝟙 A)) (𝟙 A)
  have hd : d.left ≫ p = 𝟙 A.left := pairOver_snd_left _ _
  have hq : (q ≫ d.left) ≫ p = 𝟙 _ ≫ q := by
    rw [Category.assoc, hd, Category.comp_id, Category.id_comp]
  let s := pullback.lift (q ≫ d.left) (𝟙 _) hq
  have hs : s ≫ T.hom = 𝟙 _ := pullback.lift_snd _ _ _
  let k := q ≫ A.hom
  let z : Over.mk k ⟶ A := Over.homMk q rfl
  let T' := Over.mk (T.hom ≫ k)
  let i : T' ⟶ Over.mk k := Over.homMk T.hom rfl
  let v : T' ⟶ parameterProduct W A := Over.homMk (pullback.fst p q) (by
    change pullback.fst p q ≫ pullback.fst W.hom A.hom ≫ W.hom =
      pullback.snd p q ≫ q ≫ A.hom
    rw [pullback.condition, ← Category.assoc,
      show pullback.fst p q ≫ pullback.snd W.hom A.hom = pullback.snd p q ≫ q from
        pullback.condition, Category.assoc])
  have hv : v ≫ pairSnd W A = i ≫ z :=
    Over.OverMorphism.ext (pullback.condition (f := p) (g := q))
  change Trivial (linePull v.left (mixedFamily G L (𝟙 A)))
  rw [mixedFamily_pull, Category.comp_id, hv]
  exact mixed_constant G L x h k z T s hs _ _

end MerelFD.Cube

end

-- Cube.Parallelogram
section

/-!
# The parallelogram identity for pullbacks of a symmetric line

The normalized mixed line at three maps f, e, and -e contains two
factors from the zero map. These are pulled back from the base field.
-/

namespace MerelFD.Cube

open CategoryTheory AlgebraicGeometry MerelFD.Intersection MerelFD.Seesaw MerelFD.Polarization

universe u

variable {K : Type u} [Field K] {A : Over (Spec (.of K))} (G : PointLaw A) (L : GermLine A.left)

theorem pull_zero (X : Over (Spec (.of K))) :
    let _ := G.group X
    Trivial (linePull (0 : X ⟶ A).left L) := by
  let _ := G.group X
  let _ := G.group (Over.mk (𝟙 (Spec (.of K))))
  dsimp only
  rw [← precomp_zero G (toBase X), Over.comp_left, linePull_comp]
  exact trivial_pull _ (trivial_field _)

variable {X : Over (Spec (.of K))}

theorem pull_neg (h : linePull (inversion G).hom L = L) (f : X ⟶ A) :
    let _ := G.group X
    linePull (-f).left L = linePull f.left L := by
  let _ := G.group X
  dsimp only
  rw [← inversion_apply G, linePull_comp, h]

theorem parallelogram (h : linePull (inversion G).hom L = L) (f e : X ⟶ A)
    (hmix : let _ := G.group X
            Trivial (mixedLine G L f e (-e))) :
    let _ := G.group X
    Trivial ((linePull (f + e).left L * linePull (f - e).left L) /
      (linePull f.left L * linePull f.left L * (linePull e.left L * linePull e.left L))) := by
  let _ := G.group X
  have he : (linePull (f + e).left L * linePull (f - e).left L) /
      (linePull f.left L * linePull f.left L * (linePull e.left L * linePull e.left L)) =
      1 / (mixedLine G L f e (-e) * (linePull (0 : X ⟶ A).left L *
        linePull (0 : X ⟶ A).left L)) := by
    apply Additive.ofMul.injective
    simp only [mixedLine, linePair, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero,
      pull_neg G L h, ofMul_div, ofMul_mul, ofMul_one]
    abel
  dsimp only
  rw [he]
  have hz := pull_zero G L X
  exact trivial_div (trivial_one _) (trivial_mul hmix (trivial_mul hz hz))

end MerelFD.Cube

end

-- Cube.PolarizedSystem
section

namespace MerelFD.Cube

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Intersection MerelFD.Seesaw MerelFD.Polarization

universe u
noncomputable section

variable {K : Type u} [Field K] {A B : Over (Spec (.of K))}

variable [IsProper A.hom] [IrreducibleSpace A.left]
  (G : PointLaw A) (L : GermLine A.left) (E : Movable A.left)

/-- Choose effective representatives simultaneously and compare their
pullbacks using the symmetric line and its mixed relation. -/
theorem polarized_system (hL : SymmetricPair G L E.val)
    (hb : ∀ x : A.left, ∃ b : Coeff A.left, IsSection L b ∧ IsUnit (b x))
    (hmix : ∀ a b c : A ⟶ A, Trivial (mixedLine G L a b c))
    {S : Type} [AddCommGroup S] (e : S) :
    let _ := G.group A
    ∀ f : S →+ (A ⟶ A), f e = 𝟙 A →
      ∃ m : S → Movable A.left, m e = E ∧
        Nonempty (PolarizedFamily (A := A) e f m (SectionSpace A L)) := by
  intro inst f he
  obtain ⟨m,hme,⟨sys⟩,hm,hp⟩ := choose_represented_sections L E hL.1 hb e f he
  refine ⟨m,hme,⟨⟨sys, by rw [hme]; exact hL.2.1, hp, ?_, ?_, ?_⟩⟩⟩
  · have h := hm 0
    rw [map_zero] at h
    exact pencil_of_trivial (by rw [div_one]; exact pull_zero G L A) h (represents_one _)
  · intro s
    have h := hm (-s)
    rw [map_neg, pull_neg G L hL.2.2.1] at h
    exact pencil_of_represents h (hm s)
  · intro s
    have h := represents_mul (hm (s + e)) (hm (s - e))
    rw [map_add, map_sub] at h
    exact pencil_of_trivial (parallelogram G L hL.2.2.1 (f s) (f e) (hmix _ _ _))
      h (represents_mul (represents_mul (hm s) (hm s)) (represents_mul (hm e) (hm e)))

end

end MerelFD.Cube

end

-- Cube.Universal
section

namespace MerelFD.Cube

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Intersection MerelFD.Seesaw MerelFD.Polarization

universe u
noncomputable section

variable {K : Type u} [Field K] {A B : Over (Spec (.of K))}

variable [IsProper A.hom] [GeometricallyConnected A.hom] [GeometricallyReduced A.hom]
    (G : PointLaw A) (L : GermLine A.left)

/-- Triviality on every fibre upgrades to the universal identity, since
the mixed line is canonically trivial on the pair of zero sections. -/
theorem universal_mixed
    (hf : FibreTrivial (pullback.snd (parameterProduct A A).hom A.hom)
      (mixedFamily G L (𝟙 A))) : Trivial (mixedFamily G L (𝟙 A)) := by
  let _ := G.group A
  let W := parameterProduct A A
  let s := pairOver (pairOver (0 : A ⟶ A) (0 : A ⟶ A)) (𝟙 A)
  have hs : s.left ≫ pullback.snd W.hom A.hom = 𝟙 A.left :=
    pairOver_snd_left (pairOver (0 : A ⟶ A) (0 : A ⟶ A)) (𝟙 A)
  have : IsProper W.hom := pairProper A A
  have : GeometricallyConnected W.hom := group_square_geometrically_connected G
  have : GeometricallyReduced W.hom := group_square_geometrically_reduced G
  have : A.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from A.hom]
    infer_instance
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have := group_geometrically_integral G
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.hom
  apply seesaw (pullback.snd W.hom A.hom) s.left hs _ hf
  unfold s
  rw [mixedFamily_pull, pairOver_fst, pairOver_fst, mixedLine_first_zero]
  exact trivial_one _

end

end MerelFD.Cube

end

-- Cube.CubeIdentity
section

namespace MerelFD.Cube

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Intersection MerelFD.Seesaw MerelFD.Polarization

universe u
noncomputable section

variable {K : Type u} [Field K] {A B : Over (Spec (.of K))}

variable [IsProper A.hom] [GeometricallyConnected A.hom] [GeometricallyReduced A.hom]
    (G : PointLaw A) (L : GermLine A.left)

/-- The cube identity on arbitrary test schemes, with the local input
provided by algebraization at the identity of the group. -/
theorem cube_of_local (x : A.left) (h : LocalMixed G L x) (a b c : B ⟶ A) :
    Trivial (mixedLine G L a b c) := by
  have ht := universal_mixed G L (mixed_fibre G L x h)
  simpa only [Category.comp_id] using mixedFamily_apply G L (𝟙 A) ht a b c

theorem cube_symmetric [PerfectField K] [IsIntegral A.left] (D : Movable A.left)
    (hL : SymmetricPair G L D.val) (a b c : B ⟶ A) :
    Trivial (mixedLine G L a b c) :=
  cube_of_local G L _ (mixed_at_origin G D L hL) a b c

end

end MerelFD.Cube

end

-- Cube.HasPolarization
section

namespace MerelFD.Cube

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Intersection MerelFD.Seesaw MerelFD.Polarization

noncomputable section

variable {K : Type} [Field K] {A B : Over (Spec (.of K))}

variable [Fintype K] [IsProper A.hom] [GeometricallyConnected A.hom]
    [AlgebraicGeometry.IsReduced A.left]

/-- The full geometric input for the normalized intersection degree. -/
theorem has_polarization (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (G : PointLaw A) :
    HasPolarization Ω G := by
  let k := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  let Y := (Over.pullback k).obj A
  let P := baseChangeLaw G k
  have := geometricallyReduced_finiteField A.hom
  have : IsIntegral Y.left := group_family_integral G k
  have : IsProper Y.hom := baseChange_proper k A
  have : GeometricallyConnected Y.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd A.hom k))
  have : GeometricallyReduced Y.hom :=
    inferInstanceAs (GeometricallyReduced (pullback.snd A.hom k))
  let _ := G.group A
  let _ := P.group Y
  obtain ⟨H,hH,E,L,he,hs,hb,hloc⟩ := polarization_seed G k
  have hm (a b c : Y ⟶ Y) : Trivial (mixedLine P L a b c) :=
    cube_of_local P L _ hloc a b c
  obtain ⟨m,hme,hp⟩ := polarized_system P L E hs hb hm (𝟙 A) (baseChangeHom G k A)
    ((Over.pullback k).map_id A)
  exact ⟨H,hH,m,SectionSpace Y L,inferInstance,inferInstance,
    (congrArg Subtype.val hme).trans he,hp⟩

end

end MerelFD.Cube

end
