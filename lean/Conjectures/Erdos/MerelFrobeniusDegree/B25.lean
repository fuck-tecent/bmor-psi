import Conjectures.Erdos.MerelFrobeniusDegree.B17
import Conjectures.Erdos.MerelFrobeniusDegree.B19
import Conjectures.Erdos.MerelFrobeniusDegree.B16
import Conjectures.Erdos.MerelFrobeniusDegree.B23
import Conjectures.Erdos.MerelFrobeniusDegree.B24

-- Polarization.MixedAxes
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Intersection MerelFD.Seesaw

universe u
noncomputable section

variable {K R : Type u} [Field K] [CommRing R] [Algebra K R] {A B : Over (Spec (.of K))}

abbrev parameterBase (K R : Type u) [Field K] [CommRing R] [Algebra K R] :
    Over (Spec (.of K)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K R)))

def augPoint (π : R →ₐ[K] K) : SectionPoint (parameterBase K R) :=
  Over.homMk (Spec.map (CommRingCat.ofHom π.toRingHom)) (aug_spec_id π)

theorem closed_as_pair (A : Over (Spec (.of K))) (π : R →ₐ[K] K) :
    closedSlice A π = (pairOver (𝟙 A) (toBase A ≫ augPoint π)).left := by
  apply pullback.hom_ext
  · exact (closedSlice_fst A π).trans (pairOver_fst_left (𝟙 A) (toBase A ≫ augPoint π)).symm
  · exact (closedSlice_snd A π).trans (pairOver_snd_left (𝟙 A) (toBase A ≫ augPoint π)).symm

theorem along_as_pair (R : Type u) [CommRing R] [Algebra K R] (v : B ⟶ A) :
    sectionAlong R v = (pairOver (pairFst B (parameterBase K R) ≫ v)
      (pairSnd B (parameterBase K R))).left := by
  apply pullback.hom_ext
  · exact (sectionAlong_fst R v).trans (pairOver_fst_left (pairFst B (parameterBase K R) ≫ v)
      (pairSnd B (parameterBase K R))).symm
  · exact (sectionAlong_snd R v).trans (pairOver_snd_left (pairFst B (parameterBase K R) ≫ v)
      (pairSnd B (parameterBase K R))).symm

variable (G : PointLaw A) (L : GermLine A.left) (z : parameterBase K R ⟶ A)

theorem mixed_closed (π : R →ₐ[K] K) (h : augPoint π ≫ z = origin G) :
    Trivial (linePull (closedSlice (parameterProduct A A) π) (mixedFamily G L z)) := by
  let _ := G.group (parameterProduct A A)
  rw [closed_as_pair, mixedFamily_pull, pairOver_fst, pairOver_snd, Category.assoc,
    h, origin_pull, mixedLine_last_zero]
  exact trivial_one _

theorem mixed_row :
    Trivial (linePull (sectionAlong R (pairRow G)) (mixedFamily G L z)) := by
  let _ := G.group A
  let _ := G.group (parameterProduct A (parameterBase K R))
  rw [along_as_pair, mixedFamily_pull, pairOver_fst, Category.assoc, Category.assoc,
    pairRow, pairOver_snd, precomp_zero, mixedLine_second_zero]
  exact trivial_one _

theorem mixed_col :
    Trivial (linePull (sectionAlong R (pairCol G)) (mixedFamily G L z)) := by
  let _ := G.group A
  let _ := G.group (parameterProduct A (parameterBase K R))
  rw [along_as_pair, mixedFamily_pull, pairOver_fst, Category.assoc,
    pairCol, pairOver_fst, precomp_zero, mixedLine_first_zero]
  exact trivial_one _

end

end MerelFD.Polarization

end

-- Polarization.MixedConstant
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Intersection MerelFD.Seesaw

universe u

variable {K : Type u} [Field K] {A : Over (Spec (.of K))}
    (G : PointLaw A) (L : GermLine A.left) (x : A.left)

private theorem mixed_pull_of_factor (h : LocalMixed G L x)
    {D U V : Over (Spec (.of K))} (u : U ⟶ D) (r : D ⟶ V) (z : V ⟶ A)
    (a b t' : U ⟶ A) (ht' : t' = u ≫ r ≫ z) (t : D ⟶ A)
    (ht : ∃ d : D.left ⟶ Spec (A.left.presheaf.stalk x), d ≫ A.left.fromSpecStalk x = t.left)
    (htc : let _ := G.group D
           ∃ d : D.left ⟶ Spec (A.left.presheaf.stalk x),
             d ≫ A.left.fromSpecStalk x = (t + (r ≫ z)).left) :
    Trivial (mixedLine G L a b t') := by
  let _ := G.group U
  let _ := G.group D
  obtain ⟨d, hd⟩ := ht
  obtain ⟨e, he⟩ := htc
  apply local_mixed_of_translate G L x h a b t' (u ≫ t)
  · exact ⟨u.left ≫ d, (Category.assoc _ _ _).trans (congrArg (u.left ≫ ·) hd)⟩
  · change ∃ l : U.left ⟶ Spec (A.left.presheaf.stalk x),
      l ≫ A.left.fromSpecStalk x = ((u ≫ t) + t').left
    rw [ht', ← precomp_add G]
    exact ⟨u.left ≫ e, (Category.assoc _ _ _).trans (congrArg (u.left ≫ ·) he)⟩

private theorem trivial_of_field_square {F : Type u} [Field F]
    (k : Spec (.of F) ⟶ Spec (.of K))
    (T : Over (Spec (.of K))) (i : T ⟶ Over.mk k) [IsProper i.left] [IsIntegral T.left]
    (s : Spec (.of F) ⟶ T.left) (hs : s ≫ i.left = 𝟙 _) (M : GermLine T.left)
    (E : Type u) [Field E] [Algebra F E]
    (h : let j := Spec.map (CommRingCat.ofHom (algebraMap F E))
         let D := Over.mk (j ≫ k)
         let r : D ⟶ Over.mk k := Over.homMk j rfl
         ∀ (U : Over (Spec (.of K))) (u : U ⟶ D) (v : U ⟶ T),
           v ≫ i = u ≫ r → Trivial (linePull v.left M)) : Trivial M := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap F E))
  let D := Over.mk (j ≫ k)
  let P : Over (Spec (.of F)) := Over.mk i.left
  have hP : IsProper P.hom := inferInstanceAs (IsProper i.left)
  have hI : IsIntegral P.left := inferInstanceAs (IsIntegral T.left)
  let U := Over.mk (sectionBaseSnd P E ≫ j ≫ k)
  let u : U ⟶ D := Over.homMk (sectionBaseSnd P E) rfl
  let v : U ⟶ T := Over.homMk (sectionBaseFst P E) (by
    change pullback.fst i.left j ≫ T.hom = pullback.snd i.left j ≫ j ≫ k
    rw [← Category.assoc, ← pullback.condition, Category.assoc,
      show i.left ≫ k = T.hom from Over.w i])
  exact section_base_descent P s hs M E (h U u v (Over.OverMorphism.ext
    (pullback.condition (f := i.left) (g := j))))

private theorem mixed_from_extension (h : LocalMixed G L x) {F : Type u} [Field F]
    (k : Spec (.of F) ⟶ Spec (.of K)) (z : Over.mk k ⟶ A)
    (T : Over (Spec (.of K))) (i : T ⟶ Over.mk k) [IsProper i.left] [IsIntegral T.left]
    (s : Spec (.of F) ⟶ T.left) (hs : s ≫ i.left = 𝟙 _) (a b : T ⟶ A)
    (E : Type u) [Field E] [Algebra F E]
    (hex : let j := Spec.map (CommRingCat.ofHom (algebraMap F E))
           let D := Over.mk (j ≫ k)
           let r : D ⟶ Over.mk k := Over.homMk j rfl
           let _ := G.group D
           ∃ t : D ⟶ A,
             (∃ d : D.left ⟶ Spec (A.left.presheaf.stalk x), d ≫ A.left.fromSpecStalk x = t.left) ∧
             (∃ e : D.left ⟶ Spec (A.left.presheaf.stalk x),
               e ≫ A.left.fromSpecStalk x = (t + (r ≫ z)).left)) :
    Trivial (mixedLine G L a b (i ≫ z)) := by
  obtain ⟨t, ht, htc⟩ := hex
  refine trivial_of_field_square k T i s hs _ E ?_
  intro j D r U u v hp
  rw [mixedLine_pull]
  refine mixed_pull_of_factor G L x h u r z _ _ _ ?_ t ht htc
  rw [← Category.assoc, hp, Category.assoc]

variable [IsProper A.hom] [GeometricallyReduced A.hom] [GeometricallyConnected A.hom]

private theorem mixed_over_point (h : LocalMixed G L x) {F : Type u} [Field F]
    (k : Spec (.of F) ⟶ Spec (.of K)) (z : Over.mk k ⟶ A)
    (T : Over (Spec (.of K))) (i : T ⟶ Over.mk k) [IsProper i.left] [IsIntegral T.left]
    (s : Spec (.of F) ⟶ T.left) (hs : s ≫ i.left = 𝟙 _) (a b : T ⟶ A) :
    Trivial (mixedLine G L a b (i ≫ z)) := by
  let B := (Over.pullback k).obj A
  have hB : IsIntegral B.left := group_family_integral G k
  let _ := sectionAlgebra B
  exact mixed_from_extension G L x h k z T i s hs a b B.left.functionField
    (exists_generic_translate G x k z)

/-- A constant third parameter over an arbitrary field extension. -/
theorem mixed_constant (h : LocalMixed G L x) {F : Type u} [Field F]
    (k : Spec (.of F) ⟶ Spec (.of K)) (z : Over.mk k ⟶ A)
    (T : Over (Spec (.of F))) [IsProper T.hom] [IsIntegral T.left]
    (s : Spec (.of F) ⟶ T.left) (hs : s ≫ T.hom = 𝟙 _) :
    let T' := Over.mk (T.hom ≫ k)
    let i : T' ⟶ Over.mk k := Over.homMk T.hom rfl
    ∀ a b : T' ⟶ A, Trivial (mixedLine G L a b (i ≫ z)) := by
  let T' := Over.mk (T.hom ≫ k)
  let i : T' ⟶ Over.mk k := Over.homMk T.hom rfl
  have hi : IsProper i.left := inferInstanceAs (IsProper T.hom)
  have hT : IsIntegral T'.left := inferInstanceAs (IsIntegral T.left)
  exact mixed_over_point G L x h k z T' i s hs

/-- The special case of a rational third parameter over the ground field. -/
theorem mixed_point (h : LocalMixed G L x)
    (T : Over (Spec (.of K))) [IsProper T.hom] [IsIntegral T.left]
    (s : Spec (.of K) ⟶ T.left) (hs : s ≫ T.hom = 𝟙 _)
    (a b : T ⟶ A) (z : SectionPoint A) :
    Trivial (mixedLine G L a b (toBase T ≫ z)) := by
  have hi : IsProper (toBase T).left := inferInstanceAs (IsProper T.hom)
  exact mixed_over_point G L x h (𝟙 _) z T (toBase T) s hs a b

end MerelFD.Polarization

end

-- Polarization.MixedFormal
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Intersection MerelFD.Seesaw

universe u
noncomputable section

variable {K R : Type u} [Field K] [CommRing R] [Algebra K R] {A B : Over (Spec (.of K))}

variable (G : PointLaw A) (L : GermLine A.left) [IsIntegral A.left] [IsProper A.hom]

theorem mixed_detect : DetectAdditive (pairRow G).left (pairCol G).left := by
  let _ := G.group A
  exact additive_product A.hom A.hom (origin G).left (Over.w (origin G))
    (origin G).left (Over.w (origin G))
    (pairRow G).left (pairOver_fst_left (𝟙 A) (0 : A ⟶ A)) (pairRow_snd G)
    (pairCol G).left (pairCol_fst G) (pairOver_snd_left (0 : A ⟶ A) (𝟙 A))

theorem mixed_formal [IsLocalRing R] [IsNoetherianRing R] (z : parameterBase K R ⟶ A)
    (π : R →ₐ[K] K) (h : augPoint π ≫ z = origin G) :
    FormallyTrivial (parameterProduct A A) (mixedFamily G L z) :=
  formal_trivial_of_axes (origin G).left (Over.w (origin G)) (origin G).left (Over.w (origin G))
    (pairRow G) (pairCol G) (mixed_detect G) π _
    (mixed_row G L z) (mixed_col G L z) (mixed_closed G L z π h)

end

end MerelFD.Polarization

end

-- Polarization.SquareSections
section

/-!
# From the mixed-line identity to sections of the square

Evaluate the identity at a pair of opposite constant maps. The normalized
pair of these maps comes from the base field, so it is trivial. The other
factors give the two translations and the square of the original line.
-/

namespace MerelFD.Polarization

open CategoryTheory AlgebraicGeometry MerelFD.Intersection MerelFD.Seesaw

universe u

variable {K : Type u} [Field K] {A : Over (Spec (.of K))} (G : PointLaw A)

theorem translation_square_of_mixed (L : GermLine A.left)
    (hp : ∀ (b : A ⟶ A) (z : SectionPoint A),
      Trivial (mixedLine G L (𝟙 A) b (toBase A ≫ z))) :
    ∀ a : SectionPoint A, let _ := G.group (Over.mk (𝟙 (Spec (.of K))))
      Trivial ((linePull (translation G a).hom L * linePull (translation G (-a)).hom L) /
        (L * L)) := by
  let _ := G.group A
  let _ := G.group (Over.mk (𝟙 (Spec (.of K))))
  intro a
  let b := toBase A ≫ (-a)
  let c := toBase A ≫ a
  have hbc : b + c = 0 := by
    unfold b c
    rw [← precomp_add G, neg_add_cancel, precomp_zero G]
  have hpair : Trivial (linePair G L b c) := by
    unfold b c
    rw [← linePair_pull]
    exact trivial_pull _ (trivial_field _)
  have ht := trivial_div (trivial_one A.left) (trivial_mul (hp b a) hpair)
  have he : (linePull (𝟙 A + c).left L * linePull (𝟙 A + b).left L) / (L * L) =
      1 / (mixedLine G L (𝟙 A) b c * linePair G L b c) := by
    apply Additive.ofMul.injective
    simp only [mixedLine, linePair, add_assoc, hbc, add_zero, Over.id_left, linePull_id,
      ofMul_div, ofMul_mul, ofMul_one]
    abel
  change Trivial ((linePull (𝟙 A + c).left L * linePull (𝟙 A + b).left L) / (L * L))
  rw [he]
  exact ht

theorem free_square_of_mixed [IsAlgClosed K] [LocallyOfFiniteType A.hom] [IrreducibleSpace A.left]
    (D : Movable A.left) (L : GermLine A.left) (h : SymmetricPair G L D.val)
    (hp : ∀ (b : A ⟶ A) (z : SectionPoint A),
      Trivial (mixedLine G L (𝟙 A) b (toBase A ≫ z))) :
    ∀ x : A.left, ∃ b : Coeff A.left, IsSection (L * L) b ∧ IsUnit (b x) :=
  symmetric_basepoint_free G D L h (translation_square_of_mixed G L hp)

end MerelFD.Polarization

end

-- Polarization.SymmetricSeed
section

/-!
# A symmetric representative defined over the finite field

Choose the initial symmetric pair over the finite field and square its
ideal there. After scalar extension the mixed-line identity supplies
sections generating the square at every point.
-/

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Intersection MerelFD.Seesaw

universe u

theorem symmetric_seed {K Ω : Type u} [Field K] [Fintype K] [Field Ω] [IsAlgClosed Ω]
    {A : Over (Spec (.of K))} [IsProper A.hom] [GeometricallyConnected A.hom]
    [AlgebraicGeometry.IsReduced A.left] (G : PointLaw A) (k : Spec (.of Ω) ⟶ Spec (.of K))
    [IsIntegral ((Over.pullback k).obj A).left]
    (hp : let Y := (Over.pullback k).obj A
          ∀ (D : Movable Y.left) (L : GermLine Y.left),
            SymmetricPair (baseChangeLaw G k) L D.val →
            ∀ (b : Y ⟶ Y) (z : SectionPoint Y),
              Trivial (mixedLine (baseChangeLaw G k) L (𝟙 Y) b (toBase Y ≫ z))) :
    let Y := (Over.pullback k).obj A
    ∃ H : A.left.IdealSheafData, PrincipalStalks H ∧
      ∃ (E : Movable Y.left) (M : GermLine Y.left),
        E.val = H.comap (pullback.fst A.hom k) ∧
        SymmetricPair (baseChangeLaw G k) M E.val ∧
        ∀ x : Y.left, ∃ b : Coeff Y.left, IsSection M b ∧ IsUnit (b x) := by
  let Y := (Over.pullback k).obj A
  have : IsIntegral A.left := group_integral G
  have : IsProper Y.hom := inferInstanceAs (IsProper (pullback.snd A.hom k))
  obtain ⟨D, L, h⟩ := symmetric_pair G
  let D' := movableBaseChange (A := A) D k
  let L' := linePull (pullback.fst A.hom k) L
  have h' : SymmetricPair (baseChangeLaw G k) L' D'.val := h.baseChange k
  obtain ⟨hH, E, he, hm⟩ := h.baseChange_square k
  exact ⟨D.val * D.val, hH, E, L' * L', he, hm,
    free_square_of_mixed (baseChangeLaw G k) D' L' h' (hp D' L' h')⟩

end MerelFD.Polarization

end
