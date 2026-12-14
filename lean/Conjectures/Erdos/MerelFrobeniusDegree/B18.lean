import Conjectures.Erdos.MerelFrobeniusDegree.D06
import Conjectures.Erdos.MerelFrobeniusDegree.B17
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Conjectures.Erdos.MerelFrobeniusDegree.B12
import Conjectures.Erdos.MerelFrobeniusDegree.S04
import Conjectures.Erdos.MerelFrobeniusDegree.B15
import Conjectures.Erdos.MerelFrobeniusDegree.B11
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

-- Polarization.ProperDivisibilityStalk
section

namespace MerelFD.Polarization

open MerelFD.Intersection
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

universe u

variable {R : Type u} [CommRing R] {Y : Scheme.{u}}

private theorem ker_power_of_iso {A B C : CommRingCat.{u}} (e : A ⟶ B) [IsIso e]
    (g : B ⟶ C) (J : Ideal A) (n : ℕ) (h : RingHom.ker (e ≫ g).hom = J ^ n) :
    RingHom.ker g.hom = J.map e.hom ^ n := by
  have he : Function.Surjective e.hom := (ConcreteCategory.bijective_of_isIso e).surjective
  rw [← Ideal.map_pow, ← h, CommRingCat.hom_comp, ← RingHom.comap_ker,
    Ideal.map_comap_of_surjective _ he]

private theorem spec_quotient_ker_power (I : Ideal R) (n : ℕ)
    {S : Type u} [CommRing S] (φ : R →+* S) (hs : Function.Surjective φ)
    (hφ : RingHom.ker φ = I ^ n)
    (z : Spec (.of S)) :
    ∃ J : Ideal ((Spec (.of R)).presheaf.stalk
        (Spec.map (CommRingCat.ofHom φ) z)),
      RingHom.ker ((Spec.map (CommRingCat.ofHom φ)).stalkMap z).hom = J ^ n := by
  let r := CommRingCat.ofHom φ
  let f := Spec.map r
  have hf : IsClosedImmersion f := IsClosedImmersion.spec_of_surjective r hs
  have hk : RingHom.ker f.appTop.hom =
      I.map (Scheme.ΓSpecIso (.of R)).inv.hom ^ n := by
    apply ker_power_of_iso
    change RingHom.ker ((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map r).appTop).hom = I ^ n
    rw [← Scheme.ΓSpecIso_inv_naturality, CommRingCat.hom_comp,
      RingHom.ker_comp_of_injective r.hom (show Function.Injective
        (Scheme.ΓSpecIso _).inv.hom from
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).injective)]
    exact hφ
  change ∃ J, RingHom.ker (f.stalkMap z).hom = J ^ n
  rw [← stalkIdeal_ker, stalkIdeal_eq_map f.ker ⟨⊤, isAffineOpen_top _⟩ (f z) trivial,
    f.ker_apply]
  change ∃ J, Ideal.map ((Spec (.of R)).presheaf.germ ⊤ (f z) trivial).hom
    (RingHom.ker f.appTop.hom) = J ^ n
  rw [hk, Ideal.map_pow]
  exact ⟨_, rfl⟩

theorem pullback_power_ker_le (p : Y ⟶ Spec (.of R)) (I : Ideal R) (n : ℕ)
    {S : Type u} [CommRing S] (φ : R →+* S) (hs : Function.Surjective φ)
    (hφ : RingHom.ker φ = I ^ n)
    (w : (pullback p (Spec.map (CommRingCat.ofHom φ)) : Scheme.{u})) :
    RingHom.ker ((pullback.fst p (Spec.map (CommRingCat.ofHom φ))).stalkMap w).hom ≤
      maximalIdeal (Y.presheaf.stalk (pullback.fst p
        (Spec.map (CommRingCat.ofHom φ)) w)) ^ n := by
  let r := CommRingCat.ofHom φ
  let f := Spec.map r
  have hf : IsClosedImmersion f := IsClosedImmersion.spec_of_surjective r hs
  let i := pullback.fst p f
  let q := pullback.snd p f
  have e : p (i w) = f (q w) := by
    rw [← Scheme.Hom.comp_apply, show i ≫ p = q ≫ f from pullback.condition,
      Scheme.Hom.comp_apply]
  let v := (Spec (.of R)).presheaf.stalkCongr (.of_eq e)
  obtain ⟨J, hJ⟩ := spec_quotient_ker_power I n φ hs hφ (q w)
  have h₁ : RingHom.ker (v.hom ≫ f.stalkMap (q w)).hom = J.map v.inv.hom ^ n := by
    apply ker_power_of_iso
    rw [Iso.inv_hom_id_assoc]
    exact hJ
  let D := (J.map v.inv.hom).map (p.stalkMap (i w)).hom
  have h₂ : RingHom.ker (i.stalkMap w).hom = D ^ n := by
    rw [ker_stalkMap_of_isPullback (IsPullback.of_hasPullback p f) w]
    change (RingHom.ker (v.hom ≫ f.stalkMap (q w)).hom).map (p.stalkMap (i w)).hom = _
    rw [h₁, Ideal.map_pow]
  have hD : D ≠ ⊤ := by
    intro ht
    apply RingHom.ker_ne_top (i.stalkMap w).hom
    rw [h₂, ht, ← Ideal.one_eq_top, one_pow]
  exact h₂.le.trans (Ideal.pow_right_mono (le_maximalIdeal hD) n)

end MerelFD.Polarization

end

-- Polarization.ProperDivisibility
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing MerelFD.Seesaw

universe u

variable {R : Type u} [CommRing R] [IsLocalRing R] {Y : Scheme.{u}}

private theorem approx_on_closed_fibre (p : Y ⟶ Spec (.of R)) {a b : Coeff Y}
    (n : ℕ) {S : Type u} [CommRing S] (φ : R →+* S) (hs : Function.Surjective φ)
    (hk : RingHom.ker φ = maximalIdeal R ^ (n + 1))
    (h : ∀ w, coeffPull (pullback.fst p (Spec.map (CommRingCat.ofHom φ))) a w ∣
      coeffPull (pullback.fst p (Spec.map (CommRingCat.ofHom φ))) b w)
    (y : Y) (hy : p y = closedPoint R) :
    ∃ c : Y.presheaf.stalk y, b y - a y * c ∈
      maximalIdeal (Y.presheaf.stalk y) ^ (n + 1) := by
  let f := Spec.map (CommRingCat.ofHom φ)
  have hf : IsClosedImmersion f := IsClosedImmersion.spec_of_surjective _ hs
  have hm : closedPoint R ∈ Set.range (PrimeSpectrum.comap φ) := by
    rw [range_comap_of_surjective S φ hs, hk, PrimeSpectrum.mem_zeroLocus]
    exact Ideal.pow_le_self (Nat.succ_ne_zero n)
  obtain ⟨z, hz⟩ := hm
  obtain ⟨w, rfl, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := f)
    y z (hy.trans hz.symm)
  let i := pullback.fst p f
  obtain ⟨d, hd⟩ := h w
  obtain ⟨c, hc⟩ := i.stalkMap_surjective w d
  refine ⟨c, pullback_power_ker_le p (maximalIdeal R) (n + 1) φ hs hk w ?_⟩
  change (i.stalkMap w).hom (b (i w) - a (i w) * c) = 0
  change (i.stalkMap w).hom (b (i w)) = (i.stalkMap w).hom (a (i w)) * d at hd
  change (i.stalkMap w).hom c = d at hc
  rw [map_sub, map_mul, hc, hd, sub_self]

/-- A failure of divisibility meets the closed fibre by properness.
There divisibility on all infinitesimal neighbourhoods implies divisibility
in the stalk by Krull intersection. -/
theorem proper_divisibility_of_ker [IsNoetherianRing R] (p : Y ⟶ Spec (.of R)) [IsProper p]
    {M N : GermLine Y} {a b : Coeff Y} (ha : IsSection M a) (hb : IsSection N b)
    (S : ℕ → Type u) [∀ n, CommRing (S n)] (φ : ∀ n, R →+* S n)
    (hs : ∀ n, Function.Surjective (φ n))
    (hk : ∀ n, RingHom.ker (φ n) = maximalIdeal R ^ (n + 1))
    (h : ∀ n : ℕ,
      let i := pullback.fst p (Spec.map (CommRingCat.ofHom (φ n)))
      ∀ w, coeffPull i a w ∣ coeffPull i b w) :
    ∀ y, a y ∣ b y := by
  have hY : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  intro y
  by_contra hy
  have hC := p.isClosedMap _ (isOpen_section_dvd ha hb).isClosed_compl
  have hsp := specializes_closedPoint (R := R) (p y)
  obtain ⟨x, hx, hpx⟩ := hsp.mem_closed hC ⟨y, hy, rfl⟩
  apply hx
  exact dvd_of_local_approximations (a x) (b x) fun n =>
    approx_on_closed_fibre p n (φ n) (hs n) (hk n) (h n) x hpx

end MerelFD.Polarization

end

-- Polarization.RectangleSolution
section

namespace MerelFD.Polarization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct MerelFD.Seesaw

universe u
noncomputable section

variable {K : Type u} [Field K] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))

variable [PreconnectedSpace X] [IsReduced X] [IsProper p]
  [PreconnectedSpace Y] [IsReduced Y] [IsProper q]
  {ι κ : Type u} [Finite ι] [Finite κ] (U : ι → X.Opens) (V : κ → Y.Opens)
  (hU : ∀ i, IsAffineOpen (U i)) (hV : ∀ j, IsAffineOpen (V j))
  (u : iSup U = ⊤) (v : iSup V = ⊤)
  (x : Spec (.of K) ⟶ X) (hx : x ≫ p = 𝟙 _)
  (y : Spec (.of K) ⟶ Y) (hy : y ≫ q = 𝟙 _)
  (i₀ : ι) (j₀ : κ) (hx' : ∀ z, x z ∈ U i₀) (hy' : ∀ z, y z ∈ V j₀)
  (f : X ⟶ pullback p q) (hf : f ≫ pullback.fst p q = 𝟙 X)
  (hf' : f ≫ pullback.snd p q = p ≫ y)
  (g : Y ⟶ pullback p q) (hg : g ≫ pullback.fst p q = q ≫ x)
  (hg' : g ≫ pullback.snd p q = 𝟙 Y)
  (a : ι → κ → Coeff (pullback p q))
  (c : Coeff X) (d : Coeff Y)
  (hc : ∀ i, ∀ w ∈ U i, SectionAt 1 (coeffPull f (a i j₀) - c) w)
  (hd : ∀ j, ∀ w ∈ V j, SectionAt 1 (coeffPull g (a i₀ j) - d) w)

include hU hV u v hx hy hx' hy' hf hf' hg hg' hc hd

theorem solve_rectangles
    (hr : ∀ z j, ∀ w ∈ rectangle p q (pairedOpen U z) (V j),
      SectionAt 1 (a z.1 j - a z.2 j) w)
    (hs : ∀ i t, ∀ w ∈ rectangle p q (U i) (pairedOpen V t),
      SectionAt 1 (a i t.1 - a i t.2) w) :
    ∃ b : Coeff (pullback p q), ∀ i j, ∀ w ∈ rectangle p q (U i) (V j),
      SectionAt 1 (a i j - b) w := by
  let _ (i : ι) := chartAlgebra p (U i)
  let _ (j : κ) := chartAlgebra q (V j)
  let _ (z : ι × ι) := chartAlgebra p (pairedOpen U z)
  let _ (t : κ × κ) := chartAlgebra q (pairedOpen V t)
  have hE (z : ι × ι) : IsAffineOpen (pairedOpen U z) :=
    affine_overlap p _ _ (hU z.1) (hU z.2)
  have hF (t : κ × κ) : IsAffineOpen (pairedOpen V t) :=
    affine_overlap q _ _ (hV t.1) (hV t.2)
  choose H hH using fun z j =>
    exists_rectValue p q (hE z) (hV j) _ (hr z j)
  choose T hT using fun i t =>
    exists_rectValue p q (hU i) (hF t) _ (hs i t)
  have hm := mixed_rectangle p q U V hU hV hE hF a H T hH hT
  have h₁ := difference_row_boundary p q U hE (hV j₀) y hy hy' f hf hf'
    (fun i => a i j₀) c hc (fun z => H z j₀) (fun z => hH z j₀)
  have h₂ := difference_col_boundary p q V hF (hU i₀) x hx hx' g hg hg'
    (a i₀) d hd (T i₀) (hT i₀)
  obtain ⟨W, hW, hW'⟩ := grid_criterion
    (A := fun i => Γ(X,U i)) (E := fun z => Γ(X,pairedOpen U z))
    (B := fun j => Γ(Y,V j)) (F := fun t => Γ(Y,pairedOpen V t))
    (changeLeft p U) (changeRight p U) (changeLeft q V) (changeRight q V) i₀ j₀
    (chartEval p x hx _ hx').toLinearMap (chartEval q y hy _ hy').toLinearMap
    (chartDiff_point p U x hx i₀ hx' u) (chartDiff_constant p U x hx i₀ hx')
    (chartDiff_point q V y hy j₀ hy' v) (chartDiff_constant q V y hy j₀ hy')
    H T hm h₁ h₂
  refine glue_rectangles p q U V a (fun i j => rectValue p q (hU i) (hV j) (W i j))
    u v (fun i j => rectValue_regular p q (hU i) (hV j) (W i j)) ?_ ?_
  · intro z j w hw
    refine Eq.trans ?_ (hH z j w hw)
    rw [← hW, rectValue_sub _ _ _ _ _ _ w hw]
    exact congrArg₂ (· - ·) (rectValue_left p q (hU z.1) (hV j) (hE z)
      inf_le_left _ w hw).symm (rectValue_left p q (hU z.2) (hV j) (hE z)
      inf_le_right _ w hw).symm
  · intro i t w hw
    refine Eq.trans ?_ (hT i t w hw)
    rw [← hW', rectValue_sub _ _ _ _ _ _ w hw]
    exact congrArg₂ (· - ·) (rectValue_right p q (hU i) (hV t.1) (hF t)
      inf_le_left _ w hw).symm (rectValue_right p q (hU i) (hV t.2) (hF t)
      inf_le_right _ w hw).symm

end

end MerelFD.Polarization

end

-- Polarization.AdditiveProduct
section

namespace MerelFD.Polarization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct MerelFD.Seesaw

universe u
noncomputable section

variable {K : Type u} [Field K] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))

/-- An additive gluing problem is detected on two marked subschemes. -/
def DetectAdditive {T : Scheme.{u}} (f : X ⟶ T) (g : Y ⟶ T) : Prop :=
  ∀ (ι : Type u) (W : ι → T.Opens), iSup W = ⊤ → ∀ a : ι → Coeff T,
    (∀ i j, ∀ w ∈ W i ⊓ W j, SectionAt 1 (a i - a j) w) →
    ∀ (c : Coeff X) (d : Coeff Y),
    (∀ k, ∀ z : X, f z ∈ W k → SectionAt 1 (coeffPull f (a k) - c) z) →
    (∀ k, ∀ z : Y, g z ∈ W k → SectionAt 1 (coeffPull g (a k) - d) z) →
    ∃ b : Coeff T, ∀ k, ∀ z ∈ W k, SectionAt 1 (a k - b) z

/-- The two axes detect the additive obstruction on the product, for an
arbitrary open cover, without any product topology assumption. -/
theorem additive_product [PreconnectedSpace X] [IsReduced X] [IsProper p]
    [PreconnectedSpace Y] [IsReduced Y] [IsProper q]
    (x : Spec (.of K) ⟶ X) (hx : x ≫ p = 𝟙 _)
    (y : Spec (.of K) ⟶ Y) (hy : y ≫ q = 𝟙 _)
    (f : X ⟶ pullback p q) (hf : f ≫ pullback.fst p q = 𝟙 X)
    (hf' : f ≫ pullback.snd p q = p ≫ y)
    (g : Y ⟶ pullback p q) (hg : g ≫ pullback.fst p q = q ≫ x)
    (hg' : g ≫ pullback.snd p q = 𝟙 Y) :
    DetectAdditive f g := by
  intro l W hW a ha c d hc hd
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace q
  obtain ⟨ι, hι, U, i₀, hU, u, hx'⟩ := pointed_cover x
  obtain ⟨κ, hκ, V, j₀, hV, v, hy'⟩ := pointed_cover y
  have he (i : ι) (j : κ) :
      ∃ b, Representative W a (rectangle p q (U i) (V j)) b :=
    additive_affine (rectangle_affine p q (hU i) (hV j)) W (by rw [hW]; exact le_top)
      a (fun k m w hw => ha k m w hw.2)
  choose b hb using he
  have h₁ (i : ι) (w : X) (hw : w ∈ U i) :
      SectionAt 1 (coeffPull f (b i j₀) - c) w := by
    apply representative_pull hW (hb i j₀) f c hc
    change (f ≫ pullback.fst p q) w ∈ U i ∧ (f ≫ pullback.snd p q) w ∈ V j₀
    rw [hf, hf']
    exact ⟨hw, hy' (p w)⟩
  have h₂ (j : κ) (w : Y) (hw : w ∈ V j) :
      SectionAt 1 (coeffPull g (b i₀ j) - d) w := by
    apply representative_pull hW (hb i₀ j) g d hd
    change (g ≫ pullback.fst p q) w ∈ U i₀ ∧ (g ≫ pullback.snd p q) w ∈ V j
    rw [hg, hg']
    exact ⟨hx' (q w), hw⟩
  obtain ⟨r, hr⟩ := solve_rectangles p q U V hU hV u v x hx y hy i₀ j₀ hx' hy'
    f hf hf' g hg hg' b c d h₁ h₂
    (fun z j w hw => representative_difference hW (hb z.1 j) (hb z.2 j)
      ⟨hw.1.1, hw.2⟩ ⟨hw.1.2, hw.2⟩)
    (fun i t w hw => representative_difference hW (hb i t.1) (hb i t.2)
      ⟨hw.1, hw.2.1⟩ ⟨hw.1, hw.2.2⟩)
  refine ⟨r, fun k w hw => ?_⟩
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show pullback.fst p q w ∈ iSup U by rw [u]; trivial)
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show pullback.snd p q w ∈ iSup V by rw [v]; trivial)
  exact regular_difference_trans (regular_difference_flip (hb i j k w ⟨⟨hi,hj⟩,hw⟩))
    (hr i j w ⟨hi,hj⟩)

end

end MerelFD.Polarization

end

-- Polarization.RelativeTwist
section

/-!
# Producing a twist nonzero on a prescribed slice

The inverse image of an affine unit locus stays affine, and stalk maps
reflect units. Twisting over the extended scheme therefore gives a section
which is a unit at the chosen point of the slice.
-/

namespace MerelFD.Polarization

open CategoryTheory AlgebraicGeometry MerelFD.Seesaw

universe u

theorem coeffPull_isUnit_iff {X Y : Scheme.{u}} (f : Y ⟶ X) (a : Coeff X) (y : Y) :
    IsUnit (coeffPull f a y) ↔ IsUnit (a (f y)) :=
  isUnit_map_iff (f.stalkMap y).hom _

theorem relative_twist {K R : Type u} [Field K] [CommRing R] [Algebra K R]
    (A : Over (Spec (.of K))) [IsProper A.hom] [IsIntegral (sectionBaseScheme A R)]
    (π : R →ₐ[K] K) (D : GermLine A.left) (t : Coeff A.left) (ht : IsSection D t)
    (U : A.left.Opens) (hU : IsAffineOpen U) (hu : ∀ w, w ∈ U ↔ IsUnit (t w))
    (z : A.left) (hz : z ∈ U) (L : GermLine (sectionBaseScheme A R)) :
    ∃ (M : GermLine A.left) (a : Coeff (sectionBaseScheme A R)),
      IsSection (L⁻¹ * linePull (sectionBaseFst A R) M) a ∧ coeffPull (closedSlice A π) a ≠ 0 := by
  let p := sectionBaseFst A R
  have hV : IsAffineOpen (p ⁻¹ᵁ U) := by
    have h := rectangle_affine A.hom (Spec.map (CommRingCat.ofHom (algebraMap K R)))
      hU (isAffineOpen_top _)
    rw [rectangle, Scheme.Hom.preimage_top, inf_top_eq] at h
    exact h
  have : CompactSpace (sectionBaseScheme A R) :=
    QuasiCompact.compactSpace_of_compactSpace (sectionBaseSnd A R)
  have h (w : sectionBaseScheme A R) : w ∈ p ⁻¹ᵁ U ↔ IsUnit (coeffPull p t w) :=
    (hu (p w)).trans (coeffPull_isUnit_iff p t w).symm
  have hmem : closedSlice A π z ∈ p ⁻¹ᵁ U := by
    change sectionBaseFst A R (closedSlice A π z) ∈ U
    rwa [closedSlice_apply]
  obtain ⟨n, a, ha, hn⟩ := exists_unit_twist L⁻¹ (isSection_pull p ht) hV h hmem
  refine ⟨D ^ n, a, ?_, fun he => ?_⟩
  · rw [map_pow]
    exact ha
  · exact ((coeffPull_isUnit_iff (closedSlice A π) a z).mpr hn).ne_zero (congrFun he z)

end MerelFD.Polarization

end

-- Polarization.RelativeTwistProduct
section

/-!
# An affine unit locus on a square

Multiply the sections pulled back from the two factors. The unit locus of
their product is the affine rectangle, and it has a point over the given pair.
-/

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw

universe u

variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
    (D : GermLine A.left) (t : Coeff A.left) (ht : IsSection D t)
    (U : A.left.Opens) (hU : IsAffineOpen U) (hu : ∀ w, w ∈ U ↔ IsUnit (t w))
    (z : A.left) (hz : z ∈ U)

include ht hU hu hz

theorem relative_twist_product_data {X : Scheme.{u}} (e : X ≅ pullback A.hom A.hom) :
    ∃ (D' : GermLine X) (t' : Coeff X), IsSection D' t' ∧
      ∃ V : X.Opens, IsAffineOpen V ∧ (∀ w, w ∈ V ↔ IsUnit (t' w)) ∧ ∃ y : X, y ∈ V := by
  let p := e.hom ≫ pullback.fst A.hom A.hom
  let q := e.hom ≫ pullback.snd A.hom A.hom
  let V := e.hom ⁻¹ᵁ rectangle A.hom A.hom U U
  have hV : IsAffineOpen V := (rectangle_affine A.hom A.hom hU hU).preimage e.hom
  refine ⟨_, _, isSection_mul (isSection_pull p ht) (isSection_pull q ht), V, hV, ?_, ?_⟩
  · intro w
    change (p w ∈ U ∧ q w ∈ U) ↔ IsUnit (coeffPull p t w * coeffPull q t w)
    rw [hu, hu, IsUnit.mul_iff, coeffPull_isUnit_iff, coeffPull_isUnit_iff]
  · obtain ⟨w, hw, hw'⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := A.hom) (g := A.hom) z z rfl
    refine ⟨e.inv w, ?_⟩
    change e.hom (e.inv w) ∈ rectangle A.hom A.hom U U
    rw [← Scheme.Hom.comp_apply, e.inv_hom_id]
    change pullback.fst A.hom A.hom w ∈ U ∧ pullback.snd A.hom A.hom w ∈ U
    rw [hw, hw']
    exact ⟨hz, hz⟩

theorem relative_twist_over_data :
    ∃ (D' : GermLine (A ⨯ A).left) (t' : Coeff (A ⨯ A).left), IsSection D' t' ∧
      ∃ V : (A ⨯ A).left.Opens, IsAffineOpen V ∧ (∀ w, w ∈ V ↔ IsUnit (t' w)) ∧
        ∃ y : (A ⨯ A).left, y ∈ V :=
  relative_twist_product_data A D t ht U hU hu z hz (Over.prodLeftIsoPullback A A)

theorem relative_twist_product {R : Type u} [CommRing R] [Algebra K R]
    (W : Over (Spec (.of K))) (e : W.left ≅ pullback A.hom A.hom)
    [IsProper W.hom] [IsIntegral (sectionBaseScheme W R)]
    (π : R →ₐ[K] K) (L : GermLine (sectionBaseScheme W R)) :
    ∃ (M : GermLine W.left) (a : Coeff (sectionBaseScheme W R)),
      IsSection (L⁻¹ * linePull (sectionBaseFst W R) M) a ∧ coeffPull (closedSlice W π) a ≠ 0 := by
  obtain ⟨D', t', ht', V, hV, hv, y, hy⟩ := relative_twist_product_data A D t ht U hU hu z hz e
  exact relative_twist W π D' t' ht' V hV hv y hy L

end MerelFD.Polarization

end
