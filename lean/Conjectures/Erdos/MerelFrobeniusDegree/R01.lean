import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.JacobsonSpace
import Conjectures.Erdos.MerelFrobeniusDegree.D09
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

-- Rigidity.AffineConstant
section

/-!
# Maps from proper preconnected schemes into affine schemes

The ring of global sections is integral over the ground field, so all
points of its spectrum are closed. The finite dense set of generic points
of the source therefore has closed image. Preconnectedness forces that
image to consist of at most one point.
-/

namespace MerelFD.Rigidity

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

variable {K : Type u} [Field K] {X Z : Scheme.{u}} [PreconnectedSpace X]

private theorem spectrum_constant (p : X ⟶ Spec (.of K)) [IsProper p] (x y : X) :
    X.toSpecΓ x = X.toSpecΓ y := by
  let F := (Scheme.ΓSpecIso _).inv ≫ p.appTop
  have hi : F.hom.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2 (e := (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed p
  have : T1Space (Spec Γ(X, ⊤)) := by
    change T1Space (PrimeSpectrum Γ(X, ⊤))
    refine ⟨fun z => (PrimeSpectrum.isClosed_singleton_iff_isMaximal z).mpr ?_⟩
    apply Ideal.isMaximal_of_isIntegral_of_isMaximal_comap F.hom hi
    exact (Ideal.comap_isPrime F.hom z.asIdeal).isMaximal'
  have := QuasiCompact.compactSpace_of_compactSpace p
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  have hs : (genericPoints X).Finite :=
    genericPoints.finite NoetherianSpace.finite_irreducibleComponents
  have ht := hs.image X.toSpecΓ
  have hm : Set.MapsTo X.toSpecΓ Set.univ (X.toSpecΓ '' genericPoints X) := by
    rw [← genericPoints.closure]
    exact (Set.mapsTo_image _ _).closure_left X.toSpecΓ.continuous ht.isClosed
  exact isPreconnected_univ.constant_of_mapsTo ht.isDiscrete X.toSpecΓ.continuous.continuousOn
    hm (Set.mem_univ x) (Set.mem_univ y)

/-- A morphism over a field from a proper preconnected scheme to an affine
scheme is constant on the underlying points. -/
theorem affine_constant [IsAffine Z] (p : X ⟶ Spec (.of K)) [IsProper p]
    (q : Z ⟶ Spec (.of K)) (f : X ⟶ Z) (hf : f ≫ q = p) (x y : X) : f x = f y := by
  subst p
  have hinj : Function.Injective Z.toSpecΓ := Z.toSpecΓ.homeomorph.injective
  apply hinj
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Scheme.toSpecΓ_naturality,
    Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, spectrum_constant (f ≫ q) x y]

end MerelFD.Rigidity

end

-- Rigidity.Agreement
section

/-!
# The agreement locus of two morphisms over a base

Use the image of the relative diagonal so that membership retains the
residue-field information of the pair. For a separated target, pulling back
the diagonal is a closed immersion. If it is surjective onto a reduced
scheme, it is an isomorphism.
-/

namespace MerelFD.Rigidity

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {W Z S X : Scheme.{u}} (f g : W ⟶ Z) (q : Z ⟶ S) (h : f ≫ q = g ≫ q)

/-- The inverse image of the relative diagonal under the pair of maps. -/
noncomputable def agreement : Set W := (pullback.lift f g h) ⁻¹' Set.range (pullback.diagonal q)

theorem isClosed_agreement [IsSeparated q] : IsClosed (agreement f g q h) :=
  (pullback.diagonal q).isClosedEmbedding.isClosed_range.preimage
    (pullback.lift f g h).continuous

theorem eq_of_mem_agreement {w : W} (hw : w ∈ agreement f g q h) : f w = g w := by
  obtain ⟨z, hz⟩ := hw
  calc
    f w = pullback.fst q q (pullback.lift f g h w) := by
      rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
    _ = z := by rw [← hz, ← Scheme.Hom.comp_apply, pullback.diagonal_fst, show (𝟙 Z) z = z from rfl]
    _ = pullback.snd q q (pullback.lift f g h w) := by
      rw [← hz, ← Scheme.Hom.comp_apply, pullback.diagonal_snd, show (𝟙 Z) z = z from rfl]
    _ = g w := by rw [← Scheme.Hom.comp_apply, pullback.lift_snd]

theorem mem_agreement_of_comp_eq (i : X ⟶ W) (he : i ≫ f = i ≫ g) (x : X) :
    i x ∈ agreement f g q h := by
  have e : (i ≫ f) ≫ pullback.diagonal q = i ≫ pullback.lift f g h := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, Category.assoc, pullback.lift_fst]
    · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, Category.assoc, pullback.lift_snd, he]
  refine ⟨(i ≫ f) x, ?_⟩
  rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply]

/-- On a reduced source, agreement along the diagonal at all points implies
equality as morphisms, including their maps on structure sheaves. -/
theorem eq_of_agreement_eq_univ [IsReduced W] [IsSeparated q]
    (ha : agreement f g q h = Set.univ) : f = g := by
  let p := pullback.fst (pullback.lift f g h) (pullback.diagonal q)
  let r := pullback.snd (pullback.lift f g h) (pullback.diagonal q)
  have hp : Surjective p := by
    refine ⟨Set.range_eq_univ.mp ?_⟩
    rw [Scheme.Pullback.range_fst]
    exact ha
  have : IsIso p := isIso_of_isClosedImmersion_of_surjective p
  have e : p ≫ pullback.lift f g h = r ≫ pullback.diagonal q := pullback.condition
  apply (cancel_epi p).mp
  calc
    p ≫ f = (p ≫ pullback.lift f g h) ≫ pullback.fst q q := by
      rw [Category.assoc, pullback.lift_fst]
    _ = r := by rw [e, Category.assoc, pullback.diagonal_fst, Category.comp_id]
    _ = (p ≫ pullback.lift f g h) ≫ pullback.snd q q := by
      rw [e, Category.assoc, pullback.diagonal_snd, Category.comp_id]
    _ = p ≫ g := by rw [Category.assoc, pullback.lift_snd]

end MerelFD.Rigidity

end

-- Rigidity.FibreLocus
section

/-!
# Propagation of a closed condition from one fibre

The set E may be the underlying closed set of a scheme-theoretic equalizer.
Only the implication from membership in E to equality of the two underlying
values is used.
-/

namespace MerelFD.Rigidity

variable {W Y Z : Type*}

/-- Parameters whose entire fibre belongs to E. -/
def fibreLocus (p : W → Y) (E : Set W) : Set Y :=
  {y | ∀ w, p w = y → w ∈ E}

variable {p : W → Y} {E : Set W}

theorem fibreLocus_eq_compl_image (p : W → Y) (E : Set W) :
    fibreLocus p E = (p '' Eᶜ)ᶜ := by
  ext y
  constructor
  · rintro hy ⟨w, hw, he⟩
    exact hw (hy w he)
  · intro hy w hw
    by_contra he
    exact hy ⟨w, he, hw⟩

variable [TopologicalSpace W] [TopologicalSpace Y]

theorem isClosed_fibreLocus (hp : IsOpenMap p) (hE : IsClosed E) :
    IsClosed (fibreLocus p E) := by
  rw [fibreLocus_eq_compl_image]
  exact (hp _ hE.isOpen_compl).isClosed_compl

theorem isOpen_fibreLocus (hp : IsClosedMap p) (hE : IsOpen E) :
    IsOpen (fibreLocus p E) := by
  rw [fibreLocus_eq_compl_image]
  exact (hp _ hE.isClosed_compl).isOpen_compl

variable [TopologicalSpace Z] [JacobsonSpace Y] {f : W → Z} {s : Y → Z} {ι : Type*}

/-- On each open patch of the target, it suffices to test the fibre
condition on closed parameters. These patches give a neighbourhood of
each parameter already satisfying the condition. -/
theorem isClopen_fibreLocus (hp : IsOpenMap p) (hc : IsClosedMap p)
    (hf : Continuous f) (hE : IsClosed E) (he : ∀ w ∈ E, f w = s (p w))
    (U : ι → Set Z) (hu : ∀ i, IsOpen (U i)) (hcover : ∀ z, ∃ i, z ∈ U i)
    (hclosed : ∀ y : Y, IsClosed {y} →
      (∃ i, ∀ w, p w = y → f w ∈ U i) → y ∈ fibreLocus p E) :
    IsClopen (fibreLocus p E) := by
  have hC := isClosed_fibreLocus hp hE
  refine ⟨hC, isOpen_iff_forall_mem_open.mpr ?_⟩
  intro y hy
  obtain ⟨i, hi⟩ := hcover (s y)
  have hv := isOpen_fibreLocus hc ((hu i).preimage hf)
  refine ⟨fibreLocus p (f ⁻¹' U i), ?_, hv, ?_⟩
  · apply subset_closure.trans
    rw [← JacobsonSpace.closure_inter_closedPoints_eq_closure hv.isLocallyClosed]
    exact closure_minimal (fun z hz => hclosed z hz.2 ⟨i, hz.1⟩) hC
  · intro w hw
    change f w ∈ U i
    rw [he w (hy w hw), hw]
    exact hi

/-- A nonempty fibre locus satisfying the closed-parameter test is the
whole preconnected parameter space. -/
theorem fibreLocus_eq_univ [PreconnectedSpace Y] (hp : IsOpenMap p) (hc : IsClosedMap p)
    (hf : Continuous f) (hE : IsClosed E) (he : ∀ w ∈ E, f w = s (p w))
    (U : ι → Set Z) (hu : ∀ i, IsOpen (U i)) (hcover : ∀ z, ∃ i, z ∈ U i)
    (hclosed : ∀ y : Y, IsClosed {y} →
      (∃ i, ∀ w, p w = y → f w ∈ U i) → y ∈ fibreLocus p E)
    (hne : (fibreLocus p E).Nonempty) :
    fibreLocus p E = Set.univ :=
  (isClopen_fibreLocus hp hc hf hE he U hu hcover hclosed).eq_univ hne

end MerelFD.Rigidity

end

-- Rigidity.FibreSections
section

/-!
# The two families of sections in a product

Topological fibres over rational parameters are exactly the ranges of
the parameter graphs, including nonclosed points in the fibres.
-/

namespace MerelFD.Rigidity

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MerelFD.Intersection

universe u
variable {S : Scheme.{u}} {A B : Over S}

noncomputable def fixedSection (a : SectionPoint A) (B : Over S) :
    B.left ⟶ pullback A.hom B.hom :=
  pullback.lift (B.hom ≫ a.left) (𝟙 _) (by
    rw [Category.assoc, Over.w a, Category.id_comp]
    exact Category.comp_id _)

theorem fixedSection_fst (a : SectionPoint A) :
    fixedSection a B ≫ pullback.fst A.hom B.hom = B.hom ≫ a.left :=
  pullback.lift_fst _ _ _

theorem fixedSection_snd (a : SectionPoint A) :
    fixedSection a B ≫ pullback.snd A.hom B.hom = 𝟙 B.left :=
  pullback.lift_snd _ _ _

theorem fixedSection_parameterGraph (a : SectionPoint A) (b : SectionPoint B) :
    b.left ≫ fixedSection a B = a.left ≫ parameterGraph A b := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, fixedSection_fst, parameterGraph_fst,
      ← Category.assoc, Over.w b, Category.comp_id]
    exact Category.id_comp _
  · rw [Category.assoc, Category.assoc, fixedSection_snd, parameterGraph_snd,
      ← Category.assoc, Over.w a, Category.comp_id]
    exact (Category.id_comp _).symm

theorem mem_parameterGraph (b : SectionPoint B) (o : S)
    (w : ↥(pullback A.hom B.hom : Scheme.{u}))
    (hw : pullback.snd A.hom B.hom w = b.left o) :
    ∃ x : A.left, parameterGraph A b x = w := by
  have hm : w ∈ Set.range (pullback.fst (pullback.snd A.hom B.hom) b.left) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨o, hw.symm⟩
  obtain ⟨v, rfl⟩ := hm
  have h := parameterGraph_square A b
  exact ⟨h.isoPullback.inv v, by rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_fst]⟩

theorem on_graph_of_constant {Z : Scheme.{u}} (a : SectionPoint A) (b : SectionPoint B)
    (f : pullback A.hom B.hom ⟶ Z)
    (h : ∀ x y : A.left, f (parameterGraph A b x) = f (parameterGraph A b y)) :
    ∀ x : A.left, (parameterGraph A b ≫ f) x =
      (parameterGraph A b ≫ pullback.snd A.hom B.hom ≫ fixedSection a B ≫ f) x := by
  intro x
  rw [← Category.assoc, parameterGraph_snd, Category.assoc,
    ← Category.assoc b.left, fixedSection_parameterGraph]
  exact h x (a.left (A.hom x))

variable {K : Type u} [Field K] [IsAlgClosed K]
    {X Y : Over (Spec (.of K))} {Z : Scheme.{u}}

/-- On a reduced fibre, equality of values upgrades to equality of morphisms. -/
theorem eq_on_graph [IsReduced X.left] [LocallyOfFiniteType X.hom]
    (a : SectionPoint X) (b : SectionPoint Y)
    (q : Z ⟶ Spec (.of K)) [IsSeparated q] [LocallyOfFiniteType q]
    (f : pullback X.hom Y.hom ⟶ Z)
    (hf : f ≫ q = pullback.snd X.hom Y.hom ≫ Y.hom)
    (h : ∀ x y : X.left, f (parameterGraph X b x) = f (parameterGraph X b y)) :
    parameterGraph X b ≫ f =
      parameterGraph X b ≫ pullback.snd X.hom Y.hom ≫ fixedSection a Y ≫ f := by
  have he : (parameterGraph X b ≫ f) ≫ q = X.hom := by
    rw [Category.assoc, hf, ← Category.assoc, parameterGraph_snd, Category.assoc, Over.w b]
    exact Category.comp_id _
  have : LocallyOfFiniteType ((parameterGraph X b ≫ f) ≫ q) := he.symm ▸ ‹LocallyOfFiniteType X.hom›
  refine ext_of_apply_eq q Set.univ isOpen_univ.isLocallyClosed dense_univ
    (fun x _ _ => on_graph_of_constant a b f h x) ?_
  simp only [Category.assoc, hf, ← Category.assoc (fixedSection a Y), fixedSection_snd,
    Category.id_comp]

end MerelFD.Rigidity

end

-- Rigidity.Rigidity
section

/-!
# Rigidity for a product over an algebraically closed field

X is the proper factor and Y is the parameter. Constancy on one fibre
forces factorization through Y. The agreement locus uses the diagonal,
so it tests equality as morphisms even over nonclosed points.
-/

namespace MerelFD.Rigidity

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Intersection
universe u

variable {K : Type u} [Field K] {Z : Scheme.{u}}

theorem constant_in_affine_open {X : Scheme.{u}} [PreconnectedSpace X]
    (p : X ⟶ Spec (.of K)) [IsProper p] (q : Z ⟶ Spec (.of K))
    (f : X ⟶ Z) (h : f ≫ q = p)
    (U : Z.Opens) (ha : IsAffineOpen U) (hu : ∀ x, f x ∈ U) (x y : X) : f x = f y := by
  have : IsAffine U.toScheme := ha
  have hr : Set.range f ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨t, rfl⟩
    exact hu t
  let u := IsOpenImmersion.lift U.ι f hr
  have he : u ≫ U.ι = f := IsOpenImmersion.lift_fac _ _ _
  have hv := affine_constant p (U.ι ≫ q) u (by rw [← Category.assoc, he, h]) x y
  rw [← he, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hv]

variable [IsAlgClosed K] {X Y : Over (Spec (.of K))}
    [IsProper X.hom] [PreconnectedSpace X.left] [IsReduced X.left]
    [LocallyOfFiniteType Y.hom] [PreconnectedSpace Y.left]

theorem rigidity [IsReduced (pullback X.hom Y.hom)]
    (a : SectionPoint X) (b : SectionPoint Y)
    (q : Z ⟶ Spec (.of K)) [IsSeparated q] [LocallyOfFiniteType q]
    (f : pullback X.hom Y.hom ⟶ Z)
    (hf : f ≫ q = pullback.snd X.hom Y.hom ≫ Y.hom)
    (h0 : ∀ x y : X.left, f (parameterGraph X b x) = f (parameterGraph X b y)) :
    f = pullback.snd X.hom Y.hom ≫ fixedSection a Y ≫ f := by
  have := LocallyOfFiniteType.jacobsonSpace Y.hom
  let p := pullback.snd X.hom Y.hom
  let s := fixedSection a Y ≫ f
  have hq : f ≫ q = (p ≫ s) ≫ q := by
    unfold s
    rw [Category.assoc, Category.assoc, hf, ← Category.assoc (fixedSection a Y),
      fixedSection_snd, Category.id_comp]
  let E := agreement f (p ≫ s) q hq
  have mem (c : SectionPoint Y)
      (hc : ∀ x y : X.left, f (parameterGraph X c x) = f (parameterGraph X c y)) :
      c.left (IsLocalRing.closedPoint K) ∈ fibreLocus p E := by
    intro w hw
    obtain ⟨x, rfl⟩ := mem_parameterGraph c _ w hw
    exact mem_agreement_of_comp_eq f _ q hq (parameterGraph X c)
      (eq_on_graph a c q f hf hc) x
  have h : fibreLocus p E = Set.univ := by
    refine fibreLocus_eq_univ (p := p) (s := s) p.isOpenMap p.isClosedMap f.continuous
      (isClosed_agreement f _ q hq) (fun _ hw => eq_of_mem_agreement f _ q hq hw)
      (fun U : Z.affineOpens => (U.1 : Set Z)) (fun U => U.1.isOpen) ?_ ?_ ⟨_, mem b h0⟩
    · intro z
      obtain ⟨U, hu, hz, _⟩ :=
        exists_isAffineOpen_mem_and_subset (show z ∈ (⊤ : Z.Opens) from Set.mem_univ _)
      exact ⟨⟨U, hu⟩, hz⟩
    · rintro y hy ⟨U, hu⟩
      obtain ⟨c, rfl⟩ := section_of_closed (A := Y) y hy
      apply mem c
      have hc : (parameterGraph X c ≫ f) ≫ q = X.hom := by
        rw [Category.assoc, hf, ← Category.assoc, parameterGraph_snd, Category.assoc, Over.w c]
        exact Category.comp_id _
      apply constant_in_affine_open X.hom q _ hc U.1 U.2
      intro x
      apply hu (parameterGraph X c x)
      unfold p
      rw [← Scheme.Hom.comp_apply, parameterGraph_snd, Scheme.Hom.comp_apply]
      exact congrArg c.left (Subsingleton.elim (X.hom x) (IsLocalRing.closedPoint K))
  apply eq_of_agreement_eq_univ f _ q hq
  refine Set.eq_univ_of_forall fun w => ?_
  have hw : p w ∈ fibreLocus p E := h.symm ▸ Set.mem_univ _
  exact hw w rfl

end MerelFD.Rigidity

end
