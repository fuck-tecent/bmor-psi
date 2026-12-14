import Conjectures.Erdos.MerelFrobeniusDegree.B22
import Conjectures.Erdos.MerelFrobeniusDegree.S05
import Conjectures.Erdos.MerelFrobeniusDegree.B19
import Conjectures.Erdos.MerelFrobeniusDegree.B20
import Conjectures.Erdos.MerelFrobeniusDegree.B18
import Conjectures.Erdos.MerelFrobeniusDegree.B15
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Conjectures.Erdos.MerelFrobeniusDegree.B07

-- Polarization.LocalCorrections
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw

universe u
noncomputable section

variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
  {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

variable [FiniteDimensional K R] [IsLocalRing R] [FiniteDimensional K S] [IsLocalRing S]
    (s : SmallStep K R S) (L : GermLine (sectionBaseScheme A R))

theorem correction_of_lifts (u v : UnitField (sectionBaseScheme A R))
    (h : unitPull (sectionBaseMap A s.φ) u = unitPull (sectionBaseMap A s.φ) v) :
    ∃ c, correction A s c * v = u := by
  obtain ⟨c,hc⟩ := exists_correction A s (u / v) (by rw [map_div, h, div_self'])
  exact ⟨c, eq_div_iff_mul_eq'.mp hc⟩

omit [FiniteDimensional K S] [IsLocalRing S] in
theorem correction_frame_difference (u : UnitField (sectionBaseScheme A R))
    {a b : Coeff A.left} {w : sectionBaseScheme A R}
    (ha : FrameAt L (correction A s a * u) w) (hb : FrameAt L (correction A s b * u) w) :
    SectionAt 1 (a - b) (sectionBaseFst A R w) := by
  apply correction_reflect A s
  have h := frame_ratio ha hb
  rw [mul_div_mul_right_eq_div] at h
  rwa [correction_sub]

omit [FiniteDimensional K R] [IsLocalRing R] [FiniteDimensional K S] [IsLocalRing S] in
theorem correction_frame_change (u : UnitField (sectionBaseScheme A R))
    {a b : Coeff A.left} {w : sectionBaseScheme A R}
    (ha : FrameAt L (correction A s a * u) w)
    (hab : SectionAt 1 (a - b) (sectionBaseFst A R w)) :
    FrameAt L (correction A s b * u) w := by
  apply frame_of_ratio ha
  rw [mul_div_mul_right_eq_div, ← correction_sub]
  apply correction_regular
  simpa only [zero_sub, neg_sub] using sectionAt_one_sub (sectionAt_one_zero _) hab

/-- Fix a lift as a family of units. Local frames differ from it by
corrections on the special fibre, regular modulo each other on overlaps. -/
theorem local_corrections [Nonempty A.left] (b : UnitField (sectionBaseScheme A S))
    (hb : IsFrame (linePull (sectionBaseMap A s.φ) L) b) :
    ∃ (u : UnitField (sectionBaseScheme A R)) (U : A.left → A.left.Opens)
      (a : A.left → Coeff A.left), unitPull (sectionBaseMap A s.φ) u = b ∧ iSup U = ⊤ ∧
      (∀ i w, sectionBaseFst A R w ∈ U i → FrameAt L (correction A s (a i) * u) w) ∧
      (∀ i j, ∀ x ∈ U i ⊓ U j, SectionAt 1 (a i - a j) x) := by
  choose U hx v hv hv' using local_frame_lift A s L b hb
  let i₀ : A.left := Classical.arbitrary _
  choose a ha using fun i => correction_of_lifts A s (v i) (v i₀) ((hv i).trans (hv i₀).symm)
  have hf (i : A.left) (w : sectionBaseScheme A R) (hw : sectionBaseFst A R w ∈ U i) :
      FrameAt L (correction A s (a i) * v i₀) w := by
    rw [ha]
    exact hv' i w hw
  refine ⟨v i₀, U, a, hv i₀, top_unique fun x _ => (le_iSup U x) (hx x), hf, ?_⟩
  intro i j x h
  obtain ⟨w, rfl⟩ := (fst_bijective A s.π).2 x
  exact correction_frame_difference A s L (v i₀) (hf i w h.1) (hf j w h.2)

end

end MerelFD.Polarization

end

-- Polarization.AxisCorrection
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw

universe u
noncomputable section

variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
  {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

variable [FiniteDimensional K R] [IsLocalRing R] [FiniteDimensional K S] [IsLocalRing S]
    (s : SmallStep K R S) (L : GermLine (sectionBaseScheme A R))

/-- A trivialization on a slice kills the additive obstruction restricted
to that slice, even if the supplied frame was normalized elsewhere. -/
theorem corrections_on_axis (B : Over (Spec (.of K))) [PreconnectedSpace B.left]
    [IsProper B.hom] [AlgebraicGeometry.IsReduced B.left]
    (x : Spec (.of K) ⟶ B.left) (hx : x ≫ B.hom = 𝟙 _) (f : B ⟶ A)
    (h : Trivial (linePull (sectionAlong R f) L))
    (u : UnitField (sectionBaseScheme A R))
    (hu : IsFrame (linePull (sectionBaseMap A s.φ) L) (unitPull (sectionBaseMap A s.φ) u))
    {ι : Type u} (U : ι → A.left.Opens) (a : ι → Coeff A.left)
    (ha : ∀ i w, sectionBaseFst A R w ∈ U i → FrameAt L (correction A s (a i) * u) w) :
    ∃ c : Coeff B.left, ∀ i, ∀ z : B.left, f.left z ∈ U i →
      SectionAt 1 (coeffPull f.left (a i) - c) z := by
  let M := linePull (sectionAlong R f) L
  let v := unitPull (sectionAlong R f) u
  have hv : IsFrame (linePull (sectionBaseMap B s.φ) M) (unitPull (sectionBaseMap B s.φ) v) := by
    have h' := isFrame_pull (sectionAlong S f) hu
    rw [← linePull_comp, ← unitPull_comp, sectionAlong_map, linePull_comp, unitPull_comp] at h'
    exact h'
  obtain ⟨w, hw, hw'⟩ := sectionBaseLift B x hx s.φ s.surj M h _ hv
  obtain ⟨c, hc⟩ := correction_of_lifts B s w v hw'
  rw [← hc] at hw
  refine ⟨c, fun i z hz => ?_⟩
  obtain ⟨y,rfl⟩ := (fst_bijective B s.π).2 z
  apply correction_frame_difference B s M v _ (hw y)
  have he : sectionBaseFst A R (sectionAlong R f y) = f.left (sectionBaseFst B R y) :=
    congrArg (fun j : sectionBaseScheme B R ⟶ A.left => j y) (sectionAlong_fst R f)
  have h' := frameAt_pull (sectionAlong R f) (y := y) (ha i _ (he.symm ▸ hz))
  rw [map_mul, correction_pull A s B f.left _ (sectionAlong_fst R f) (sectionAlong_snd R f)] at h'
  exact h'

end

end MerelFD.Polarization

end

-- Polarization.ArtinStep
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw

universe u
noncomputable section


variable {K : Type u} [Field K] {A B C : Over (Spec (.of K))}
  [PreconnectedSpace B.left] [IsProper B.hom] [AlgebraicGeometry.IsReduced B.left]
  [PreconnectedSpace C.left] [IsProper C.hom] [AlgebraicGeometry.IsReduced C.left]
  (x : Spec (.of K) ⟶ B.left) (hx : x ≫ B.hom = 𝟙 _)
  (y : Spec (.of K) ⟶ C.left) (hy : y ≫ C.hom = 𝟙 _)
  (f : B ⟶ A) (g : C ⟶ A) (hdet : DetectAdditive f.left g.left)

include hx hy hdet

theorem lift_trivial_step {R S : Type u} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [FiniteDimensional K R] [IsLocalRing R]
    [FiniteDimensional K S] [IsLocalRing S] (s : SmallStep K R S)
    (L : GermLine (sectionBaseScheme A R))
    (hf : Trivial (linePull (sectionAlong R f) L))
    (hg : Trivial (linePull (sectionAlong R g) L))
    (h : Trivial (linePull (sectionBaseMap A s.φ) L)) :
    Trivial L := by
  have : Nonempty A.left := ⟨f.left (x (Classical.arbitrary _))⟩
  obtain ⟨b,hb⟩ := h
  obtain ⟨u,U,a,hu,hU,ha,hdiff⟩ := local_corrections A s L b hb
  rw [← hu] at hb
  obtain ⟨c,hc⟩ := corrections_on_axis A s L B x hx f hf u hb U a ha
  obtain ⟨d,hd⟩ := corrections_on_axis A s L C y hy g hg u hb U a ha
  obtain ⟨r,hr⟩ := hdet A.left U hU a hdiff c d hc hd
  refine ⟨correction A s r * u, fun w => ?_⟩
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show sectionBaseFst A R w ∈ iSup U by rw [hU]; trivial)
  exact correction_frame_change A s L u (ha i w hi) (hr i _ hi)

end

end MerelFD.Polarization

end

-- Polarization.ArtinTrivial
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw

universe u
noncomputable section


variable {K : Type u} [Field K] {A B C : Over (Spec (.of K))}
  [PreconnectedSpace B.left] [IsProper B.hom] [AlgebraicGeometry.IsReduced B.left]
  [PreconnectedSpace C.left] [IsProper C.hom] [AlgebraicGeometry.IsReduced C.left]
  (x : Spec (.of K) ⟶ B.left) (hx : x ≫ B.hom = 𝟙 _)
  (y : Spec (.of K) ⟶ C.left) (hy : y ≫ C.hom = 𝟙 _)
  (f : B ⟶ A) (g : C ⟶ A) (hdet : DetectAdditive f.left g.left)

include hx hy hdet

/-- Triviality on the closed fibre and on both thickened axes suffices
over any finite local augmented algebra. -/
theorem artin_trivial {R : Type u} [CommRing R] [Algebra K R]
    [FiniteDimensional K R] [IsLocalRing R] (π : R →ₐ[K] K)
    (L : GermLine (sectionBaseScheme A R))
    (hf : Trivial (linePull (sectionAlong R f) L))
    (hg : Trivial (linePull (sectionAlong R g) L))
    (h : Trivial (linePull (closedSlice A π) L)) : Trivial L := by
  generalize hn : Module.finrank K R = n
  induction n using Nat.strong_induction_on generalizing R with
  | ind n ih =>
    by_cases hπ : RingHom.ker π = ⊥
    · have h' := trivial_pull (sectionBaseFst A R) h
      rwa [← linePull_comp, closedSlice_iso A π hπ, linePull_id] at h'
    obtain ⟨S, hS, hA, hl, hd, s, hs, hlt⟩ := step_exists π hπ
    rw [hn] at hlt
    apply lift_trivial_step x hx y hy f g hdet s L hf hg
    refine ih _ hlt s.τ _ ?_ ?_ ?_ rfl
    · rw [← linePull_comp, sectionAlong_map, linePull_comp]
      exact trivial_pull _ hf
    · rw [← linePull_comp, sectionAlong_map, linePull_comp]
      exact trivial_pull _ hg
    · rw [← linePull_comp, map_closedSlice, hs]
      exact h

end

end MerelFD.Polarization

end

-- Polarization.FormalAxes
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw

universe u
noncomputable section


variable {K : Type u} [Field K] {A B C : Over (Spec (.of K))}
  [PreconnectedSpace B.left] [IsProper B.hom] [AlgebraicGeometry.IsReduced B.left]
  [PreconnectedSpace C.left] [IsProper C.hom] [AlgebraicGeometry.IsReduced C.left]
  (x : Spec (.of K) ⟶ B.left) (hx : x ≫ B.hom = 𝟙 _)
  (y : Spec (.of K) ⟶ C.left) (hy : y ≫ C.hom = 𝟙 _)
  (f : B ⟶ A) (g : C ⟶ A) (hdet : DetectAdditive f.left g.left)

include hx hy hdet

theorem formal_trivial_of_axes {R : Type u} [CommRing R] [Algebra K R]
    [IsNoetherianRing R] [IsLocalRing R] (π : R →ₐ[K] K)
    (L : GermLine (sectionBaseScheme A R))
    (hf : Trivial (linePull (sectionAlong R f) L))
    (hg : Trivial (linePull (sectionAlong R g) L))
    (h : Trivial (linePull (closedSlice A π) L)) : FormallyTrivial A L := by
  intro n
  have := infinitesimal_finite π n
  apply artin_trivial x hx y hy f g hdet (infinitesimalAug π n)
  · rw [thickSlice, ← linePull_comp, sectionAlong_map, linePull_comp]
    exact trivial_pull _ hf
  · rw [thickSlice, ← linePull_comp, sectionAlong_map, linePull_comp]
    exact trivial_pull _ hg
  · rwa [← linePull_comp, closedSlice_thick]

end

end MerelFD.Polarization

end

-- Polarization.SpecialUnit
section

/-!
# Detecting triviality on the closed fibre

A nonzero section of a trivial line on the closed fibre is a unit at
every point there. Properness over a local base then rules out any
points in the complement of the unit locus.
-/

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw

universe u

theorem section_isOpen_isUnit {X : Scheme.{u}} {L : GermLine X} {a : Coeff X}
    (ha : IsSection L a) : IsOpen {y | IsUnit (a y)} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨U, hU, z, hz⟩ := ha x
  refine ⟨X.basicOpen z, fun y hy => ?_, (X.basicOpen z).isOpen, ?_⟩
  · have hyU := X.basicOpen_le z hy
    have hu := (X.mem_basicOpen z y hyU).mp hy
    rw [hz y hyU] at hu
    exact (IsUnit.mul_iff.mp hu).2
  · apply (X.mem_basicOpen z x hU).mpr
    rw [hz x hU]
    exact ((L.val x x)⁻¹).isUnit.mul hx

variable {K R : Type u} [Field K] [CommRing R] [Algebra K R] [IsLocalRing R]
    (A : Over (Spec (.of K)))

/-- The closed slice contains the entire fibre above the closed point. -/
theorem closedSlice_of_closedPoint (π : R →ₐ[K] K) (w : sectionBaseScheme A R)
    (hw : sectionBaseSnd A R w = IsLocalRing.closedPoint R) :
    closedSlice A π (sectionBaseFst A R w) = w := by
  let j := Spec.map (CommRingCat.ofHom π.toRingHom)
  have : IsLocalHom π.toRingHom := IsLocalHom.of_surjective _ fun k =>
    ⟨algebraMap K R k, π.commutes k⟩
  have hj : j (IsLocalRing.closedPoint K) = IsLocalRing.closedPoint R :=
    IsLocalRing.comap_closedPoint π.toRingHom
  let f := pullback.fst (sectionBaseSnd A R) j
  let g := pullback.snd (sectionBaseSnd A R) j
  have he : f ≫ sectionBaseSnd A R = g ≫ j := pullback.condition
  have ht : f ≫ sectionBaseFst A R ≫ A.hom = g := by
    have h : j ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) = 𝟙 _ := aug_spec_id π
    rw [show sectionBaseFst A R ≫ A.hom =
      sectionBaseSnd A R ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) from pullback.condition,
      ← Category.assoc, he, Category.assoc, h, Category.comp_id]
  have hv : (f ≫ sectionBaseFst A R) ≫ closedSlice A π = f := by
    apply pullback.hom_ext
    · rw [Category.assoc, closedSlice_fst, Category.comp_id]
    · rw [Category.assoc, closedSlice_snd, Category.assoc, ← Category.assoc _ A.hom,
        ← Category.assoc f, ht]
      exact he.symm
  obtain ⟨z, rfl, _⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := sectionBaseSnd A R) (g := j) w (IsLocalRing.closedPoint K) (hw.trans hj.symm)
  exact congrArg (fun k : _ ⟶ sectionBaseScheme A R => k z) hv

variable [IsProper A.hom]

theorem section_unit_of_closedSlice (π : R →ₐ[K] K) {L : GermLine (sectionBaseScheme A R)}
    {b : Coeff (sectionBaseScheme A R)} (hb : IsSection L b)
    (hu : ∀ y, IsUnit (coeffPull (closedSlice A π) b y)) (w : sectionBaseScheme A R) :
    IsUnit (b w) := by
  let Z := {z | IsUnit (b z)}ᶜ
  let p := sectionBaseSnd A R
  have hc : IsClosed (p '' Z) := p.isClosedMap _ (section_isOpen_isUnit hb).isClosed_compl
  by_contra hw
  have hm : IsLocalRing.closedPoint R ∈ p '' Z :=
    (IsLocalRing.specializes_closedPoint (p w)).mem_closed hc ⟨w, hw, rfl⟩
  obtain ⟨z, hz, he⟩ := hm
  have hv := IsUnit.of_map ((closedSlice A π).stalkMap (sectionBaseFst A R z)).hom
    (b (closedSlice A π (sectionBaseFst A R z))) (hu (sectionBaseFst A R z))
  rw [closedSlice_of_closedPoint A π z he] at hv
  exact hz hv

variable [PreconnectedSpace A.left] [AlgebraicGeometry.IsReduced A.left]
    (x : Spec (.of K) ⟶ A.left) (hx : x ≫ A.hom = 𝟙 _)

include hx

theorem unit_of_trivial_nonzero (L : GermLine A.left) (hL : Trivial L) (a : Coeff A.left)
    (ha : IsSection L a) (h0 : a ≠ 0) (y : A.left) : IsUnit (a y) := by
  obtain ⟨u, hu⟩ := hL
  have hi : IsFrame L⁻¹ u⁻¹ := by
    intro z
    change UnitRegularAt (u⁻¹ / (L.val z)⁻¹) z
    rw [← inv_div']
    exact unit_regular_inv (hu z)
  have h := isSection_mul ha (isSection_of_frame hi)
  rw [mul_inv_cancel] at h
  obtain ⟨k, hk⟩ := section_constant A x hx _ h
  have hn : k ≠ 0 := by
    intro he
    rw [he, map_zero] at hk
    apply h0
    funext z
    apply ((u z)⁻¹).mul_left_inj.mp
    rw [Pi.zero_apply, zero_mul]
    exact congrFun hk z
  have hunit : IsUnit (sectionScalar A k) := (isUnit_iff_ne_zero.mpr hn).map (sectionScalar A)
  rw [← hk] at hunit
  exact (IsUnit.mul_iff.mp hunit).1.apply y

theorem trivial_of_special_nonzero (π : R →ₐ[K] K) (L : GermLine (sectionBaseScheme A R))
    (hL : Trivial (linePull (closedSlice A π) L)) (b : Coeff (sectionBaseScheme A R))
    (hb : IsSection L b) (h0 : coeffPull (closedSlice A π) b ≠ 0) : Trivial L := by
  have hu := unit_of_trivial_nonzero A x hx _ hL _ (isSection_pull (closedSlice A π) hb) h0
  exact ⟨_, frame_of_unit_section hb (section_unit_of_closedSlice A π hb hu)⟩

end MerelFD.Polarization

end

-- Polarization.Algebraize
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw IsLocalRing

universe u
noncomputable section
variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
    {R : Type u} [CommRing R] [Algebra K R] [IsLocalRing R]

variable [PerfectField K] [IsIntegral A.left] [IsProper A.hom] [IsNoetherianRing R]
    [IsIntegral (sectionBaseScheme A R)]
    (x : Spec (.of K) ⟶ A.left) (hx : x ≫ A.hom = 𝟙 _)
    (π : R →ₐ[K] K) (L : GermLine (sectionBaseScheme A R))

include hx

/-- Algebraize a formal trivialization using a single fixed twist. The
coefficient surviving on the closed fibre is retained during flat descent. -/
theorem algebraize_with_twist (M : GermLine A.left) (a : Coeff (sectionBaseScheme A R))
    (ha : IsSection (L⁻¹ * linePull (sectionBaseFst A R) M) a)
    (hne : coeffPull (closedSlice A π) a ≠ 0)
    (hL : Trivial (linePull (closedSlice A π) L)) (h : FormallyTrivial A L) : Trivial L := by
  have := finite_sections A M
  let e := (Module.finBasis K (SectionSpace A M)).reindex (Equiv.ulift.{u}).symm
  obtain ⟨c,hc,hd,i₀,hi⟩ := formal_combinations A M e x hx L a ha h π hne
  obtain ⟨d,hd',h₀⟩ := descend_formal_combinations A M e ha c hc hd π i₀ hi
  have ha₀ : a ≠ 0 := by
    intro ha'
    apply hne
    rw [ha']
    exact map_zero (coeffPullHom _)
  obtain ⟨b,hb,he⟩ := section_divide L _ a _ ha (basisSum_section A M e d) ha₀ hd'
  apply trivial_of_special_nonzero A x hx π L hL b hb
  intro hz
  apply h₀
  rw [← he]
  exact (map_mul (coeffPullHom (closedSlice A π)) a b).trans (by
    change coeffPull _ _ * coeffPull _ _ = _
    rw [hz, mul_zero])

theorem algebraize_formal (D : GermLine A.left) (t : Coeff A.left) (ht : IsSection D t)
    (U : A.left.Opens) (hU : IsAffineOpen U) (hu : ∀ w, w ∈ U ↔ IsUnit (t w))
    (z : A.left) (hz : z ∈ U) (hL : Trivial (linePull (closedSlice A π) L))
    (h : FormallyTrivial A L) : Trivial L := by
  obtain ⟨M,a,ha,hne⟩ := relative_twist A π D t ht U hU hu z hz L
  exact algebraize_with_twist A x hx π L M a ha hne hL h

end

end MerelFD.Polarization

end
