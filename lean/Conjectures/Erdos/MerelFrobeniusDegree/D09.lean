import Conjectures.Erdos.MerelFrobeniusDegree.D07
import Conjectures.Erdos.MerelFrobeniusDegree.D06
import Conjectures.Erdos.MerelFrobeniusDegree.D03
import Conjectures.Erdos.MerelFrobeniusDegree.D08

-- Intersection.TranslateEquations
section

/-!
# Equations at a fibre

Pass from avoidance on the scheme to a weakly regular list on each
stalk. The generators can be chosen on the total space *before* passing
to a fibre, even when the ambient ideal has no global generator.
-/

namespace MerelFD.Intersection

open CategoryTheory AlgebraicGeometry RingTheory.Sequence
open scoped Pointwise

universe u

variable {X Y : Scheme.{u}} {g : ℕ}

/-- Principal at every stalk, allowing the unit ideal. -/
def PrincipalStalks (D : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ a : X.presheaf.stalk x, stalkIdeal D x = Ideal.span {a}

theorem PrincipalStalks.comap {D : X.IdealSheafData} (h : PrincipalStalks D)
    (f : Y ⟶ X) : PrincipalStalks (D.comap f) := by
  intro y
  obtain ⟨a, ha⟩ := h (f y)
  exact ⟨(f.stalkMap y).hom a, by
    rw [stalkIdeal_comap, ha, Ideal.map_span, Set.image_singleton]⟩

variable {I : Fin g → X.IdealSheafData} (x : X) (a : Fin g → X.presheaf.stalk x)

theorem stalkIdeal_intersection (ha : ∀ i, stalkIdeal (I i) x = Ideal.span {a i}) :
    stalkIdeal (iSup I) x = Ideal.ofList (List.ofFn a) := by
  rw [stalkIdeal_iSup]
  apply le_antisymm
  · refine iSup_le fun i => ?_
    rw [ha, Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · apply Ideal.span_le.mpr
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact (le_iSup (fun i => stalkIdeal (I i) x) j)
      (by rw [ha]; exact Ideal.mem_span_singleton_self _)

theorem stalkIdeal_preceding (ha : ∀ i, stalkIdeal (I i) x = Ideal.span {a i}) (i : Fin g) :
    stalkIdeal (preceding I i) x = Ideal.ofList ((List.ofFn a).take i.val) := by
  have he (j : Fin g) : stalkIdeal (⨆ (_ : j < i), I j) x =
      ⨆ (_ : j < i), Ideal.span {a j} := by
    by_cases h : j < i
    · simp [h, ha]
    · simp [h, stalkIdeal_bot]
  rw [preceding, stalkIdeal_iSup, iSup_congr he]
  apply le_antisymm
  · refine iSup_le fun j => iSup_le fun hj => ?_
    rw [Ideal.span_singleton_le_iff_mem]
    apply Ideal.subset_span
    exact List.mem_take_iff_getElem.mpr ⟨j.val,
      lt_min (show j.val < i.val from hj) (by rw [List.length_ofFn]; exact j.isLt),
      by rw [List.getElem_ofFn]⟩
  · apply Ideal.span_le.mpr
    intro r hr
    obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp hr
    rw [List.getElem_ofFn]
    let j : Fin g := ⟨k, (lt_min_iff.mp hk).1.trans i.isLt⟩
    exact (le_iSup₂ (f := fun l (_ : l < i) => Ideal.span {a l}) j
      (show j < i from (lt_min_iff.mp hk).1)) (Ideal.mem_span_singleton_self _)

theorem RegularCuts.weaklyRegular (h : RegularCuts I)
    (ha : ∀ i, stalkIdeal (I i) x = Ideal.span {a i}) :
    IsWeaklyRegular (X.presheaf.stalk x) (List.ofFn a) := by
  constructor
  intro k hk
  let i : Fin g := ⟨k, by rwa [List.length_ofFn] at hk⟩
  have hr := (h i).stalkIdeal_generator x (a i) (ha i)
  rw [stalkIdeal_preceding x a ha i] at hr
  rw [List.getElem_ofFn, smul_eq_mul, Ideal.mul_top]
  exact hr

theorem regular_equations_of_comap (f : Y ⟶ X) (y : Y)
    (h : RegularCuts (fun i => (I i).comap f)) (hp : ∀ i, PrincipalStalks (I i)) :
    ∃ xs : List (X.presheaf.stalk (f y)), stalkIdeal (iSup I) (f y) = Ideal.ofList xs ∧
      IsWeaklyRegular (Y.presheaf.stalk y) (xs.map (f.stalkMap y).hom) := by
  choose c hc using fun i => hp i (f y)
  refine ⟨List.ofFn c, stalkIdeal_intersection _ c hc, ?_⟩
  rw [List.map_ofFn]
  apply h.weaklyRegular
  intro i
  rw [stalkIdeal_comap, hc, Ideal.map_span, Set.image_singleton]
  rfl

end MerelFD.Intersection

end

-- Intersection.TranslateRegularFibre
section

/-!
# Comparing finite regular fibres of an ambient flat family

Only regularity at points of the actual fibre intersection is needed.
Thus reordering the equations away from that intersection will never
require a global permutability hypothesis.
-/

namespace MerelFD.Intersection

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry RingTheory.Sequence

universe u

variable {X Y Z B : Scheme.{u}} {g : ℕ} {K : Type u} [Field K]

def RegularOnCut (I : Fin g → X.IdealSheafData) : Prop :=
  ∀ x : X, x ∈ (iSup I).support → ∀ a : Fin g → X.presheaf.stalk x,
    (∀ j, stalkIdeal (I j) x = Ideal.span {a j}) →
    IsWeaklyRegular (X.presheaf.stalk x) (List.ofFn a)

theorem RegularCuts.onCut {I : Fin g → X.IdealSheafData} (h : RegularCuts I) :
    RegularOnCut I := fun x _ a ha => h.weaklyRegular x a ha

variable {i : Y ⟶ X} {q : Y ⟶ Spec (.of K)} {s : Spec (.of K) ⟶ B}
    {f : X ⟶ B} {I : Fin g → X.IdealSheafData}

private theorem exists_preimage_of_square (sq : IsPullback i q f s)
    (w : X) (hw : f w = s (IsLocalRing.closedPoint K)) : ∃ y, i y = w := by
  have hw' : w ∈ Set.range (pullback.fst f s) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨_, hw.symm⟩
  obtain ⟨v, rfl⟩ := hw'
  exact ⟨sq.isoPullback.inv v, by rw [← Scheme.Hom.comp_apply, sq.isoPullback_inv_fst]⟩

variable [IsLocallyNoetherian B] [Flat f]

section
variable [LocallyOfFiniteType f]

private theorem flat_cut_local (p : B ⟶ Spec (.of K)) (hs : s ≫ p = 𝟙 _)
    (sq : IsPullback i q f s) (hp : ∀ a, PrincipalStalks (I a))
    (hr : RegularOnCut (fun j => (I j).comap i))
    (w : X) (hw : f w = s (IsLocalRing.closedPoint K)) (hw' : w ∈ (iSup I).support)
    {T : Type u} [CommRing T] (π : X.presheaf.stalk w →+* T)
    (hπ : Function.Surjective π) (hk : RingHom.ker π = stalkIdeal (iSup I) w) :
    (π.comp (f.stalkMap w).hom).Flat := by
  obtain ⟨y, rfl⟩ := exists_preimage_of_square sq w hw
  have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have : IsClosedImmersion s := isClosedImmersion_of_comp_eq_id p s hs
  have : IsClosedImmersion i := by rw [← sq.isoPullback_hom_fst]; infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have hy : y ∈ (⨆ j, (I j).comap i).support := by
    rw [← comap_intersection, Scheme.IdealSheafData.support_comap]
    exact hw'
  choose a ha using fun j => hp j (i y)
  refine flat_of_fibre_sequence _ π (i.stalkMap y).hom (Flat.stalkMap f (i y))
    hπ (i.stalkMap_surjective _) (ker_stalkMap_fibre p hs sq y) (List.ofFn a)
    (hk.trans (stalkIdeal_intersection _ a ha)) ?_
  rw [List.map_ofFn]
  apply hr y hy
  intro j
  rw [stalkIdeal_comap, ha, Ideal.map_span, Set.image_singleton]
  rfl

theorem flat_intersection_over (p : B ⟶ Spec (.of K)) (hs : s ≫ p = 𝟙 _)
    (sq : IsPullback i q f s) (hp : ∀ a, PrincipalStalks (I a))
    (hr : RegularOnCut (fun j => (I j).comap i))
    (z : (iSup I).subscheme) (hz : ((iSup I).subschemeι ≫ f) z = s (IsLocalRing.closedPoint K)) :
    (((iSup I).subschemeι ≫ f).stalkMap z).hom.Flat := by
  rw [Scheme.Hom.stalkMap_comp]
  refine flat_cut_local p hs sq hp hr ((iSup I).subschemeι z) hz ?_
    _ ((iSup I).subschemeι.stalkMap_surjective z) (stalkIdeal_eq_ker _ _).symm
  rw [← SetLike.mem_coe, ← Scheme.IdealSheafData.range_subschemeι]
  exact Set.mem_range_self z

end

/-- Compare actual intersection degrees using two isolated fibres. There
is no finiteness or flatness assumption on the total cut. -/
theorem cut_degree_eq [PreirreducibleSpace B] [IsProper f] [IsProper q]
    {j : Z ⟶ X} {r : Z ⟶ Spec (.of K)} [IsProper r] {t : Spec (.of K) ⟶ B}
    (p : B ⟶ Spec (.of K)) (hs : s ≫ p = 𝟙 _) (ht : t ≫ p = 𝟙 _)
    (sq : IsPullback i q f s) (tq : IsPullback j r f t)
    (hp : ∀ a, PrincipalStalks (I a))
    (ha : RegularOnCut (fun k => (I k).comap i)) (hb : RegularOnCut (fun k => (I k).comap j))
    (fa : FiniteCuts (fun k => (I k).comap i)) (fb : FiniteCuts (fun k => (I k).comap j)) :
    intersectionDegree q (fun k => (I k).comap i) fa =
      intersectionDegree r (fun k => (I k).comap j) fb := by
  obtain ⟨u, hu⟩ := fibre_intersection_pullback f I sq
  obtain ⟨v, hv⟩ := fibre_intersection_pullback f I tq
  have := fa.isFinite q
  have := fb.isFinite r
  exact family_endpoint_eq _ hu hv (flat_intersection_over p hs sq hp ha)
    (flat_intersection_over p ht tq hp hb)

end MerelFD.Intersection

end

-- Intersection.TranslateFamily
section

/-!
# Simultaneous families of translates

For parameters rᵢ : B → A the ith equation on A × B is pulled back along
(x,b) ↦ x + rᵢ(b). The Cartesian squares below identify scheme-theoretic
fibres, with their multiplicities.
-/

namespace MerelFD.Intersection

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {S : Scheme.{u}} (A : Over S) {B : Over S}

noncomputable abbrev parameterProduct (B : Over S) : Over S :=
  Over.mk (pullback.fst A.hom B.hom ≫ A.hom)

noncomputable def parameterGraph (s : SectionPoint B) :
    A.left ⟶ pullback A.hom B.hom :=
  pullback.lift (𝟙 A.left) (A.hom ≫ s.left) (by
    rw [Category.id_comp, Category.assoc, Over.w s]
    exact (Category.comp_id _).symm)

theorem parameterGraph_fst (s : SectionPoint B) :
    parameterGraph A s ≫ pullback.fst A.hom B.hom = 𝟙 A.left :=
  pullback.lift_fst _ _ _

theorem parameterGraph_snd (s : SectionPoint B) :
    parameterGraph A s ≫ pullback.snd A.hom B.hom = A.hom ≫ s.left :=
  pullback.lift_snd _ _ _

theorem parameterGraph_square (s : SectionPoint B) :
    IsPullback (parameterGraph A s) A.hom (pullback.snd A.hom B.hom) s.left := by
  refine IsPullback.of_right ?_ (parameterGraph_snd A s) (IsPullback.of_hasPullback _ _)
  rw [parameterGraph_fst, Over.w s]
  change IsPullback (𝟙 A.left) A.hom A.hom (𝟙 S)
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

variable {A}

noncomputable def translateMap (G : PointLaw A) (r : B ⟶ A) :
    pullback A.hom B.hom ⟶ A.left :=
  let W := parameterProduct A B
  let _ := G.group W
  let x : W ⟶ A := Over.homMk (pullback.fst _ _) rfl
  let b : W ⟶ B := Over.homMk (pullback.snd _ _) pullback.condition.symm
  (x + (b ≫ r)).left

theorem parameterGraph_translateMap (G : PointLaw A) (s : SectionPoint B) (r : B ⟶ A) :
    parameterGraph A s ≫ translateMap G r = (translation G (s ≫ r)).hom := by
  let W := parameterProduct A B
  let _ := G.group W
  let _ := G.group A
  let x : W ⟶ A := Over.homMk (pullback.fst _ _) rfl
  let b : W ⟶ B := Over.homMk (pullback.snd _ _) pullback.condition.symm
  let u : A ⟶ W := Over.homMk (parameterGraph A s)
    (by change _ ≫ pullback.fst _ _ ≫ _ = _; rw [← Category.assoc, parameterGraph_fst, Category.id_comp])
  have hu : u ≫ x = 𝟙 A := Over.OverMorphism.ext (parameterGraph_fst A s)
  have hb : u ≫ b = toBase A ≫ s := Over.OverMorphism.ext (parameterGraph_snd A s)
  have he : u ≫ (x + (b ≫ r)) = addSection G (s ≫ r) := by
    refine (G.natural A W u x (b ≫ r)).trans ?_
    rw [hu, ← Category.assoc, hb, Category.assoc]
    rfl
  exact congrArg (fun f : A ⟶ A => f.left) he

variable {g : ℕ} (G : PointLaw A) (D : Fin g → A.left.IdealSheafData) (r : Fin g → (B ⟶ A))

noncomputable def translateFamily (i : Fin g) :
    (pullback A.hom B.hom).IdealSheafData :=
  (D i).comap (translateMap G (r i))

theorem translateFamily_fibre (s : SectionPoint B) :
    (fun i => (translateFamily G D r i).comap (parameterGraph A s)) =
      translateCuts G D (fun i => s ≫ r i) := by
  funext i
  rw [translateFamily, ← Scheme.IdealSheafData.comap_comp, parameterGraph_translateMap]
  rfl

theorem translateFamily_square (s : SectionPoint B) :
    ∃ j : (iSup (translateCuts G D (fun i => s ≫ r i))).subscheme ⟶
        (iSup (translateFamily G D r)).subscheme,
      IsPullback j ((iSup (translateCuts G D (fun i => s ≫ r i))).subschemeι ≫ A.hom)
        ((iSup (translateFamily G D r)).subschemeι ≫ pullback.snd A.hom B.hom) s.left := by
  rw [← translateFamily_fibre G D r s]
  exact fibre_intersection_pullback _ (translateFamily G D r) (parameterGraph_square A s)

end MerelFD.Intersection

end

-- Intersection.TranslateParameters
section

/-!
# Parameter schemes for two tuples of translations

Over an algebraically closed field, intersect two nonempty opens of a product
by taking slices through rational points. This also covers empty factors,
which are allowed by the preirreducibility hypotheses.
-/

namespace MerelFD.Intersection

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

section Product

variable {S : Scheme.{u}} {A B T : Over S}

private noncomputable def paramProd (A B : Over S) : Over S :=
  Over.mk (pullback.fst A.hom B.hom ≫ A.hom)

private noncomputable def paramFst (A B : Over S) : paramProd A B ⟶ A :=
  Over.homMk (pullback.fst A.hom B.hom) rfl

private noncomputable def paramSnd (A B : Over S) : paramProd A B ⟶ B :=
  Over.homMk (pullback.snd A.hom B.hom) pullback.condition.symm

private noncomputable def paramPair (x : T ⟶ A) (y : T ⟶ B) : T ⟶ paramProd A B :=
  Over.homMk (pullback.lift x.left y.left ((Over.w x).trans (Over.w y).symm))
    (by change _ ≫ pullback.fst A.hom B.hom ≫ A.hom = _
        rw [← Category.assoc, pullback.lift_fst, Over.w])

private theorem paramPair_fst (x : T ⟶ A) (y : T ⟶ B) :
    paramPair x y ≫ paramFst A B = x :=
  Over.OverMorphism.ext (pullback.lift_fst _ _ _)

private theorem paramPair_snd (x : T ⟶ A) (y : T ⟶ B) :
    paramPair x y ≫ paramSnd A B = y :=
  Over.OverMorphism.ext (pullback.lift_snd _ _ _)

private theorem param_ext {x y : T ⟶ paramProd A B}
    (hx : x ≫ paramFst A B = y ≫ paramFst A B)
    (hy : x ≫ paramSnd A B = y ≫ paramSnd A B) : x = y := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact congrArg (fun e : T ⟶ A => e.left) hx
  · exact congrArg (fun e : T ⟶ B => e.left) hy

private theorem paramProd_lft (A B : Over S) [LocallyOfFiniteType A.hom]
    [LocallyOfFiniteType B.hom] : LocallyOfFiniteType (paramProd A B).hom := by
  change LocallyOfFiniteType (pullback.fst A.hom B.hom ≫ A.hom)
  infer_instance

end Product

variable {K : Type u} [Field K] [IsAlgClosed K] {A B : Over (Spec (.of K))}

private theorem param_open_point [LocallyOfFiniteType A.hom] {U : Set A.left}
    (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ a : SectionPoint A, a.left (IsLocalRing.closedPoint K) ∈ U := by
  have := LocallyOfFiniteType.jacobsonSpace A.hom
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints hn ho.isLocallyClosed
  obtain ⟨a, rfl⟩ := section_of_closed x hxc
  exact ⟨a, hx⟩

private theorem param_open_slice [LocallyOfFiniteType A.hom] [LocallyOfFiniteType B.hom]
    {U : Set (paramProd A B).left} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ W : Set B.left, IsOpen W ∧ W.Nonempty ∧ ∀ b : SectionPoint B,
      b.left (IsLocalRing.closedPoint K) ∈ W →
        ((paramPair (𝟙 A) (toBase A ≫ b)).left ⁻¹' U).Nonempty := by
  have := paramProd_lft A B
  obtain ⟨a, ha⟩ := param_open_point ho hn
  let x := a ≫ paramFst A B
  let y := a ≫ paramSnd A B
  let i := paramPair (toBase B ≫ x) (𝟙 B)
  have hx : toBase (Over.mk (𝟙 (Spec (.of K)))) = 𝟙 _ := Over.OverMorphism.ext rfl
  have he : y ≫ i = a := by
    apply param_ext
    · rw [Category.assoc, paramPair_fst, ← Category.assoc, toBase_comp, hx, Category.id_comp]
    · rw [Category.assoc, paramPair_snd, Category.comp_id]
  refine ⟨i.left ⁻¹' U, ho.preimage i.left.continuous,
    ⟨y.left (IsLocalRing.closedPoint K), ?_⟩, ?_⟩
  · change (y ≫ i).left (IsLocalRing.closedPoint K) ∈ U
    rw [he]
    exact ha
  intro b hb
  have he' : x ≫ paramPair (𝟙 A) (toBase A ≫ b) = b ≫ i := by
    apply param_ext
    · rw [Category.assoc x, Category.assoc b, paramPair_fst, paramPair_fst, Category.comp_id,
        ← Category.assoc, toBase_comp, hx, Category.id_comp]
    · rw [Category.assoc x, Category.assoc b, paramPair_snd, paramPair_snd, Category.comp_id,
        ← Category.assoc, toBase_comp, hx, Category.id_comp]
  refine ⟨x.left (IsLocalRing.closedPoint K), ?_⟩
  change (x ≫ paramPair (𝟙 A) (toBase A ≫ b)).left (IsLocalRing.closedPoint K) ∈ U
  rw [he']
  exact hb

private theorem paramProd_preirreducible (A B : Over (Spec (.of K)))
    [LocallyOfFiniteType A.hom] [LocallyOfFiniteType B.hom]
    [PreirreducibleSpace A.left] [PreirreducibleSpace B.left] :
    PreirreducibleSpace (paramProd A B).left := by
  apply PreirreducibleSpace.of_forall_nonempty_inter
  intro U V hu hv hun hvn
  obtain ⟨W, hw, hwn, cu⟩ := param_open_slice hu hun
  obtain ⟨W', hw', hwn', cv⟩ := param_open_slice hv hvn
  obtain ⟨b, hb, hb'⟩ := param_open_point (hw.inter hw')
    (nonempty_preirreducible_inter hw hw' hwn hwn')
  let i := paramPair (𝟙 A) (toBase A ≫ b)
  obtain ⟨x, hxu, hxv⟩ := nonempty_preirreducible_inter
    (hu.preimage i.left.continuous) (hv.preimage i.left.continuous) (cu b hb) (cv b hb')
  exact ⟨i.left x, hxu, hxv⟩

/-- Simultaneously interpolate two tuples of rational points by morphisms
on a common preirreducible scheme, locally of finite type over the field. -/
theorem exists_parameter_scheme [LocallyOfFiniteType A.hom] [PreirreducibleSpace A.left]
    {g : ℕ} (a b : Fin g → SectionPoint A) :
    ∃ (B : Over (Spec (.of K))) (_ : LocallyOfFiniteType B.hom)
      (_ : PreirreducibleSpace B.left) (s t : SectionPoint B) (r : Fin g → (B ⟶ A)),
      (∀ i, s ≫ r i = a i) ∧ (∀ i, t ≫ r i = b i) := by
  induction g with
  | zero =>
    let B := Over.mk (𝟙 (Spec (.of K)))
    refine ⟨B, ?_, ?_, 𝟙 B, 𝟙 B, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    · change LocallyOfFiniteType (𝟙 (Spec (.of K)))
      infer_instance
    · change PreirreducibleSpace (Spec (.of K))
      infer_instance
  | succ g ih =>
    obtain ⟨B, hB, hB', s, t, r, hs, ht⟩ :=
      ih (fun i => a i.succ) (fun i => b i.succ)
    refine ⟨paramProd A B, paramProd_lft A B, paramProd_preirreducible A B,
      paramPair (a 0) s, paramPair (b 0) t,
      Fin.cases (paramFst A B) (fun i => paramSnd A B ≫ r i), ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact paramPair_fst _ _
      | succ j =>
        change paramPair (a 0) s ≫ paramSnd A B ≫ r j = a j.succ
        rw [← Category.assoc, paramPair_snd, hs]
    · intro i
      cases i using Fin.cases with
      | zero => exact paramPair_fst _ _
      | succ j =>
        change paramPair (b 0) t ≫ paramSnd A B ≫ r j = b j.succ
        rw [← Category.assoc, paramPair_snd, ht]

end MerelFD.Intersection

end

-- Intersection.TranslateDegree
section

/-!
# Translation-independent intersection degree

A regular finite tuple may be compared with any other such tuple. The
hypotheses at the endpoints refer only to the actual intersection points.
-/

namespace MerelFD.Intersection

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

variable {K : Type u} [Field K] {A : Over (Spec (.of K))} {g : ℕ} [IsProper A.hom]

/-- A witness is a tuple of translates, together with its scheme-theoretic
degree. A priori this is a relation, so no default value for bad data is needed. -/
def IsMovedDegree (G : PointLaw A) (D : Fin g → A.left.IdealSheafData) (d : ℕ∞) : Prop :=
  ∃ a, RegularOnCut (translateCuts G D a) ∧
    ∃ h : FiniteCuts (translateCuts G D a), intersectionDegree A.hom (translateCuts G D a) h = d

variable {G : PointLaw A} {D : Fin g → A.left.IdealSheafData} {d e : ℕ∞}

theorem IsMovedDegree.lt_top (h : IsMovedDegree G D d) : d < ⊤ := by
  obtain ⟨a, _, h, rfl⟩ := h
  exact intersectionDegree_lt_top _ _ h

theorem isMovedDegree_of_regular (G : PointLaw A) (hr : RegularOnCut D) (hf : FiniteCuts D) :
    IsMovedDegree G D (intersectionDegree A.hom D hf) := by
  let _ := G.group (Over.mk (𝟙 _))
  have he : translateCuts G D (fun _ => 0) = D := by
    funext i
    have h0 : (translation G 0).hom = 𝟙 A.left :=
      congrArg (fun f : A ⟶ A => f.left) (addSection_zero G)
    rw [translateCuts, h0, Scheme.IdealSheafData.comap_id]
  refine ⟨fun _ => 0, ?_⟩
  rw [he]
  exact ⟨hr, hf, rfl⟩

theorem intersectionDegree_congr {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) [IsProper p]
    {I J : Fin g → X.IdealSheafData} {hi : FiniteCuts I} {hj : FiniteCuts J} (h : I = J) :
    intersectionDegree p I hi = intersectionDegree p J hj := by
  subst J
  rfl

variable [IsAlgClosed K] [PreconnectedSpace A.left]

theorem translate_degree_eq (G : PointLaw A) (hp : ∀ i, PrincipalStalks (D i))
    {a b : Fin g → SectionPoint A}
    (ha : RegularOnCut (translateCuts G D a)) (hb : RegularOnCut (translateCuts G D b))
    (fa : FiniteCuts (translateCuts G D a)) (fb : FiniteCuts (translateCuts G D b)) :
    intersectionDegree A.hom (translateCuts G D a) fa =
      intersectionDegree A.hom (translateCuts G D b) fb := by
  have := QuasiCompact.compactSpace_of_compactSpace A.hom
  have := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : AlgebraicGeometry.IsNoetherian A.left := ⟨⟩
  have := preirreducible_of_group G
  obtain ⟨B, hB, hB', s, t, r, hs, ht⟩ := exists_parameter_scheme a b
  have := LocallyOfFiniteType.isLocallyNoetherian B.hom
  have he := translateFamily_fibre G D r s
  have he' := translateFamily_fibre G D r t
  rw [funext hs] at he
  rw [funext ht] at he'
  rw [← he] at ha fa
  rw [← he'] at hb fb
  have H := cut_degree_eq B.hom (Over.w s) (Over.w t) (parameterGraph_square A s)
    (parameterGraph_square A t) (I := translateFamily G D r)
    (fun k => (hp k).comap _) ha hb fa fb
  exact (intersectionDegree_congr _ he.symm).trans
    (H.trans (intersectionDegree_congr _ he'))

theorem IsMovedDegree.unique (hp : ∀ i, PrincipalStalks (D i))
    (h : IsMovedDegree G D d) (h' : IsMovedDegree G D e) : d = e := by
  obtain ⟨_, ha, fa, rfl⟩ := h
  obtain ⟨_, hb, fb, rfl⟩ := h'
  exact translate_degree_eq G hp ha hb fa fb

theorem existsUnique_movedDegree (G : PointLaw A) (hdim : topologicalKrullDim A.left ≤ g)
    (hp : ∀ i, PrincipalStalks (D i)) (hd : ∀ i, ((D i).support : Set A.left) ≠ Set.univ) :
    ∃! d, IsMovedDegree G D d := by
  obtain ⟨a, h, hf⟩ := exists_regular_translates G hdim D hd
  have H : IsMovedDegree G D (intersectionDegree A.hom _ hf) := ⟨a, h.onCut, hf, rfl⟩
  exact ⟨_, H, fun _ h' => h'.unique hp H⟩

end MerelFD.Intersection

end
