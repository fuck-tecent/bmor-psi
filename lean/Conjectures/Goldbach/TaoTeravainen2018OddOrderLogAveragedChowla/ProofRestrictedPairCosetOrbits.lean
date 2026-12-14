import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofHorizontalReductionInheritance
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRelativeCompactOrbitModel
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofPoweredPairLawInvariance
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofOpenOrbitReduction
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSpatialHaarHomogeneousModel

section

namespace OddLogChowla

open Set Function Topology MulAction

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [WeaklyLocallyCompactSpace G]

/-- In a compact coset space with a discrete lattice, the component of
any closed subgroup containing the lattice is open if its compact orbit
is locally connected. This uses the actual subgroup quotient covering. -/
theorem subgroup_component_open_of_toral_orbits (Λ P : Subgroup G) [DiscreteTopology Λ] [CompactSpace (G ⧸ Λ)]
    (hP : IsClosed (P : Set G)) (hΛ : Λ ≤ P)
    (hX : HasLocallyConnectedCompactOrbits G (QuotientGroup.mk (1 : G) : G ⧸ Λ)) :
    IsOpen (Subgroup.connectedComponentOfOne P : Set P) := by
  let _ : IsClosed (Λ : Set G) := Λ.isClosed_of_discreteTopology
  let _ : CompactSpace (P ⧸ Λ.subgroupOf P) := compact_subgroup_cosets_of_lattice_le Λ P hP hΛ
  let f := subgroupCosetMap P Λ
  let x := (QuotientGroup.mk (1 : G) : G ⧸ Λ)
  have hr : range f = orbit P x := by
    ext y
    constructor
    · rintro ⟨q,rfl⟩
      obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
      refine ⟨g,?_⟩
      change QuotientGroup.mk (g.val*1) = (QuotientGroup.mk g.val : G ⧸ Λ)
      rw [mul_one]
    · rintro ⟨g,rfl⟩
      refine ⟨QuotientGroup.mk g,?_⟩
      change (QuotientGroup.mk g.val : G ⧸ Λ) = QuotientGroup.mk (g.val*1)
      rw [mul_one]
  have hf := continuous_subgroupCosetMap P Λ
  let _ : LocallyConnectedSpace (range f) := hr.symm ▸ hX P (hr ▸ isCompact_range hf)
  let e := (hf.isClosedEmbedding (subgroupCosetMap_injective P Λ)).isEmbedding.toHomeomorph
  let _ : LocallyConnectedSpace (P ⧸ Λ.subgroupOf P) := e.isOpenEmbedding.locallyConnectedSpace
  let j (k : Λ.subgroupOf P) : Λ := ⟨k.val.val,k.property⟩
  let _ : DiscreteTopology (Λ.subgroupOf P) := DiscreteTopology.of_continuous_injective
    (show Continuous j from (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : Λ => (z : G)) h)))
  let _ : LocallyConnectedSpace P := locallyConnected_of_discrete_cosets (Λ.subgroupOf P)
  exact isOpen_connectedComponent

variable {B : Type} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]

/-- The horizontal inverse image acquires its open identity component
from the ambient toral tower before invoking the time-component reduction. -/
theorem horizontal_component_open_of_toral_orbits (p : G →* B) (hp : Continuous p)
    (Λ : Subgroup G) [DiscreteTopology Λ] [CompactSpace (G ⧸ Λ)] (hl : Λ ≤ p.ker) (a : G)
    (hX : HasLocallyConnectedCompactOrbits G (QuotientGroup.mk (1 : G) : G ⧸ Λ)) :
    IsOpen (Subgroup.connectedComponentOfOne (horizontalOrbitGroup p a) : Set (horizontalOrbitGroup p a)) := by
  apply subgroup_component_open_of_toral_orbits Λ _ ((Subgroup.isClosed_topologicalClosure _).preimage hp) _ hX
  intro l h
  change p l ∈ (Subgroup.zpowers (p a)).topologicalClosure
  rw [show p l = 1 from hl h]
  exact Subgroup.one_mem _

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function Topology MulAction TopologicalSpace

noncomputable section

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]

/-- The identity component of the subgroup acting on a locally connected compact
orbit is open when the actual point stabilizer is discrete. -/
theorem open_component_of_compact_suborbit (J : Subgroup G) (hJ : IsClosed (J : Set G)) (x : X)
    [DiscreteTopology (stabilizer G x)] (hc : IsCompact (orbit J x)) (hO : LocallyConnectedSpace (orbit J x)) :
    IsOpen (Subgroup.connectedComponentOfOne J : Set J) := by
  let _ : LocallyCompactSpace J := hJ.locallyCompactSpace
  let _ : SecondCountableTopology J := Subtype.secondCountableTopology (J : Set G)
  let i (v : stabilizer J x) : stabilizer G x := ⟨v.val.val,v.property⟩
  let _ : DiscreteTopology (stabilizer J x) := DiscreteTopology.of_continuous_injective
    (show Continuous i from (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : stabilizer G x => (z:G)) h)))
  let e := compactOrbitCosetHomeomorph (G := J) x hc
  let _ : LocallyConnectedSpace (J ⧸ stabilizer J x) := e.isOpenEmbedding.locallyConnectedSpace
  let _ : LocallyConnectedSpace J := locallyConnected_of_discrete_cosets (stabilizer J x)
  exact isOpen_connectedComponent

/-- Select a closed subgroup through a given start with compact orbit, generated by
its own component and time, on which the point stabilizer and time jointly generate densely. -/
theorem exists_generated_minimal_time_orbit (a : G) (x : X) [DiscreteTopology (stabilizer G x)]
    (R : HomogeneousOrbitRelations G x) (hO : HasLocallyConnectedCompactOrbits G x)
    (h : ∃ J : Subgroup G, IsClosed (J : Set G) ∧ a ∈ J ∧ IsCompact (orbit J x)) :
    ∃ (L : Subgroup G) (ha : a ∈ L), IsClosed (L : Set G) ∧ IsCompact (orbit L x) ∧
      Subgroup.closure (insert (⟨a,ha⟩ : L) (connectedComponent (1:L))) = ⊤ ∧
      TimeStabilizerGenerates (stabilizer L x) (⟨a,ha⟩ : L) := by
  obtain ⟨J,hJ,ha,hc,hmin⟩ := exists_minimal_compact_time_orbit a x R h
  let _ : LocallyCompactSpace J := hJ.locallyCompactSpace
  let _ : SecondCountableTopology J := Subtype.secondCountableTopology (J : Set G)
  let t : J := ⟨a,ha⟩
  let M := Subgroup.connectedComponentOfOne J ⊔ Subgroup.zpowers t
  have ho : IsOpen (M : Set J) := Subgroup.isOpen_mono (show Subgroup.connectedComponentOfOne J ≤ M from le_sup_left)
    (open_component_of_compact_suborbit J hJ x hc (hO J hc))
  have ht : t ∈ M := (show Subgroup.zpowers t ≤ M from le_sup_right) (Subgroup.mem_zpowers t)
  let L := M.map J.subtype
  have hL : IsClosed (L : Set G) := hJ.isClosedEmbedding_subtypeVal.isClosedMap _ (M.isClosed_of_isOpen ho)
  have hal : a ∈ L := ⟨t,ht,rfl⟩
  let O := orbit J x
  let : CompactSpace O := isCompact_iff_compactSpace.mp hc
  let _ : ContinuousSMul J O := ⟨((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  let y : O := ⟨x,mem_orbit_self x⟩
  have hLM : IsCompact (orbit L x) := nested_subgroup_orbit_image J M x ▸
    (isClopen_open_subgroup_orbit M ho y).isClosed.isCompact.image continuous_subtype_val
  have hsub := nested_subgroup_orbit_subset J M x
  have hmL : MinimalCompactTimeOrbit L a x := fun K hK hak hk hle => hsub.trans (hmin K hK hak hk (hle.trans hsub))
  let i := (J.subtype.comp M.subtype).codRestrict L (fun k => ⟨k.val,k.property,rfl⟩)
  have hi : Surjective i := by
    intro l
    obtain ⟨m,hm,he⟩ := l.property
    exact ⟨⟨m,hm⟩,Subtype.ext he⟩
  have hgen := time_generates_quotient_component_group i (⟨t,ht⟩ : M)
    (show Continuous i from (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) hi
    (component_time_inherits_generation t)
  exact ⟨L,hal,hL,hLM,hgen,timeStabilizerGenerates_of_minimal_orbit L hL a hal x hLM hmL⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter Topology MulAction TopologicalSpace

noncomputable section

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G]
  [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]

/-- All forward prefixes at the prescribed start have one homogeneous limit.
Its support is exactly the compact suborbit of a closed subgroup containing the time. -/
theorem homogeneous_prefix_law_at_point (a : G) (x : X) [DiscreteTopology (stabilizer G x)]
    (n : ℕ) (hn : (⊤ : Subgroup G).lowerCentralSeries (n+1) = ⊥)
    (R : HomogeneousOrbitRelations G x) (hO : HasLocallyConnectedCompactOrbits G x)
    (h : ∃ J : Subgroup G, IsClosed (J : Set G) ∧ a ∈ J ∧ IsCompact (orbit J x)) :
    ∃ (J : Subgroup G) (μ : Measure X), IsClosed (J : Set G) ∧ a ∈ J ∧ IsCompact (orbit J x) ∧
      IsProbabilityMeasure μ ∧ μ.support = orbit J x ∧
      (∀ g ∈ J, MeasurePreserving (fun z : X => g • z) μ μ) ∧
      ∀ f : C(X,ℝ), Tendsto (fun N => integerMean N (fun k => f ((fun y : X => a⁻¹ • y)^[k] x)))
        atTop (𝓝 (∫ y, f y ∂μ)) := by
  obtain ⟨J,ha,hJ,hc,hgen,hd⟩ := exists_generated_minimal_time_orbit a x R hO h
  let t : J := ⟨a,ha⟩
  let Λ := stabilizer J x
  let Z := J ⧸ Λ
  let _ : LocallyCompactSpace J := hJ.locallyCompactSpace
  let _ : SecondCountableTopology J := Subtype.secondCountableTopology (J : Set G)
  let _ : IsClosed (Λ : Set J) := isClosed_eq (continuous_subtype_val.smul continuous_const) continuous_const
  let : CompactSpace (orbit J x) := isCompact_iff_compactSpace.mp hc
  let e := compactOrbitCosetHomeomorph (G := J) x hc
  let _ : CompactSpace Z := e.symm.compactSpace
  let _ : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric _
  let _ : MeasurableSpace Z := borel Z
  let _ : BorelSpace Z := ⟨rfl⟩
  have hjn : (⊤ : Subgroup J).lowerCentralSeries (n+1) = ⊥ := by
    apply le_bot_iff.mp
    intro g hg
    change g = 1
    apply Subtype.ext
    change g.val = (1 : G)
    have hmem : g.val ∈ J.lowerCentralSeries (n+1) := by
      rw [←J.top_subtype_lowerCentralSeries]
      exact ⟨g,hg,rfl⟩
    have hb := (Subgroup.lowerCentralSeries_mono (n+1) (le_top : J ≤ ⊤)) hmem
    simpa only [hn,Subgroup.mem_bot] using hb
  obtain ⟨ν,hν⟩ := nilpotent_time_law_of_dense_time_stabilizer n Λ hjn t hgen hd
  let : IsProbabilityMeasure ν := hν.probability
  let : ν.IsOpenPosMeasure := homogeneous_probability_open_pos ν hν.invariant
  let f : C(Z,X) := ⟨fun z => (e z).val,continuous_subtype_val.comp e.continuous⟩
  let μ := ν.map f
  have hp : MeasurePreserving f ν μ := ⟨f.continuous.measurable,rfl⟩
  have hs (g : J) : Semiconj f (fun z : Z => g • z) (fun u : X => g.val • u) :=
    ofQuotientStabilizer_smul J x g
  refine ⟨J,μ,hJ,ha,hc,(Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).mpr inferInstance,?_,?_,?_⟩
  · change (ν.map f).support = orbit J x
    rw [compact_image_measure_support,Measure.support_eq_univ,image_univ]
    exact Subset.antisymm (fun _ ⟨z,hz⟩ => hz ▸ (e z).property) (fun z hz =>
      ⟨e.symm ⟨z,hz⟩,congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)⟩)
  · intro g hg
    exact hp.of_semiconj (hν.invariant ⟨g,hg⟩) (hs ⟨g,hg⟩) (continuous_const_smul g).measurable
  · intro F
    let z := (QuotientGroup.mk (1:J) : Z)
    have h₀ : f z = x := one_smul J x
    have hi (k : ℕ) : f ((fun y : Z => t⁻¹ • y)^[k] z) = (fun y : X => a⁻¹ • y)^[k] x :=
      ((hs t⁻¹).iterate_right k z).trans (congrArg ((fun y : X => a⁻¹ • y)^[k]) h₀)
    have hlim := hν.prefixMean z (F.comp f)
    change Tendsto _ atTop (𝓝 (∫ y, F y ∂ν.map f))
    rw [integral_map hp.measurable.aemeasurable F.continuous.aestronglyMeasurable]
    apply hlim.congr
    intro N
    exact congrArg (integerMean N) (funext fun k => congrArg F (hi k))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter Topology MulAction

noncomputable section

variable {G Q X Y : Type*} [Group G] [TopologicalSpace G] [Group Q] [TopologicalSpace Q]
  [TopologicalSpace X] [MeasurableSpace X] [MulAction G X]
  [TopologicalSpace Y] [MeasurableSpace Y] [MulAction Q Y]

/-- The actual joint limits at the specified starting point, retaining the
group that preserves each law and generates its entire support. -/
def HasHomogeneousPoweredLaws (a : G) (x : X) : Prop :=
  ∀ p q : ℕ, ∃ (S : Subgroup (G × G)) (μ : ProbabilityMeasure (X × X)),
    SigmaCompactSpace S ∧ (a^p,a^q) ∈ S ∧
    μ.toMeasure.support = range (fun g : S => (g.val.1 • x,g.val.2 • x)) ∧
    (∀ g ∈ S, MeasurePreserving (fun z : X × X => (g.1 • z.1,g.2 • z.2)) μ.toMeasure μ.toMeasure) ∧
    ∀ F : C(X × X,ℝ), Tendsto (fun N => integerMean N (fun k => F (a^(p*k) • x,a^(q*k) • x)))
      atTop (𝓝 (∫ z, F z ∂μ.toMeasure))

/-- Continuous factors inherit the powered pair laws. Their acting subgroups
are the actual images and can be nonclosed. -/
theorem HasHomogeneousPoweredLaws.factor [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [T2Space Y] [SecondCountableTopology Y] [BorelSpace Y] [ContinuousConstSMul Q Y]
    {a : G} {x : X} (h : HasHomogeneousPoweredLaws a x)
    (r : G →* Q) (hr : Continuous r) (f : C(X,Y)) (he : ∀ g y, f (g • y) = r g • f y) :
    HasHomogeneousPoweredLaws (r a) (f x) := by
  intro p q
  obtain ⟨S,μ,hσ,hat,hs,hm,hl⟩ := h p q
  let : SigmaCompactSpace S := hσ
  let R := r.prodMap r
  let W := S.map R
  let F : C(X × X,Y × Y) := ⟨Prod.map f f,f.continuous.prodMap f.continuous⟩
  let ν : ProbabilityMeasure (Y × Y) := ⟨μ.toMeasure.map F,
    (Measure.isProbabilityMeasure_map_iff F.continuous.measurable.aemeasurable).mpr inferInstance⟩
  have hp : MeasurePreserving F μ.toMeasure ν.toMeasure := ⟨F.continuous.measurable,rfl⟩
  have hW : SigmaCompactSpace W := by
    apply isSigmaCompact_iff_sigmaCompactSpace.mp
    change IsSigmaCompact (R '' (S : Set (G × G)))
    exact (isSigmaCompact_iff_sigmaCompactSpace.mpr hσ).image (hr.prodMap hr)
  have hat' : ((r a)^p,(r a)^q) ∈ W :=
    ⟨(a^p,a^q),hat,Prod.ext (map_pow r _ _) (map_pow r _ _)⟩
  refine ⟨W,ν,hW,hat',?_,?_,?_⟩
  · change (μ.toMeasure.map F).support = _
    rw [compact_image_measure_support,hs]
    ext z
    constructor
    · rintro ⟨_,⟨g,rfl⟩,rfl⟩
      exact ⟨⟨R g.val,⟨g.val,g.property,rfl⟩⟩,Prod.ext (he _ _).symm (he _ _).symm⟩
    · rintro ⟨⟨_,g,hg,rfl⟩,rfl⟩
      exact ⟨_,⟨⟨g,hg⟩,rfl⟩,Prod.ext (he _ _) (he _ _)⟩
  · rintro _ ⟨g,hg,rfl⟩
    apply hp.of_semiconj (hm g hg) (gb := fun z : Y × Y => (r g.1 • z.1,r g.2 • z.2))
      (fun z => Prod.ext (he g.1 z.1) (he g.2 z.2))
    exact (((continuous_const_smul _).comp continuous_fst).prodMk ((continuous_const_smul _).comp continuous_snd)).measurable
  · intro B
    change Tendsto _ atTop (𝓝 (∫ z, B z ∂μ.toMeasure.map F))
    rw [integral_map F.continuous.measurable.aemeasurable B.continuous.aestronglyMeasurable]
    apply (hl (B.comp F)).congr
    intro N
    apply congrArg (integerMean N)
    funext k
    change B (f (a^(p*k) • x),f (a^(q*k) • x)) = _
    rw [he,he,map_pow,map_pow]

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function Filter Topology MeasureTheory MulAction

noncomputable section

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MulAction G X] [ContinuousSMul G X]

local instance : MulAction (G × G) (X × X) := independentPairAction G X
local instance : ContinuousSMul (G × G) (X × X) := continuous_independentPairAction G X

/-- The geometry of the pair space at one starting point supplies every
joint power limit needed for successive central quotients. -/
theorem homogeneous_powered_laws_of_pair_orbits (a : G) (x : X)
    [DiscreteTopology (stabilizer (G × G) (x,x))]
    (n : ℕ) (hn : (⊤ : Subgroup G).lowerCentralSeries (n+1) = ⊥)
    (R : HomogeneousOrbitRelations (G × G) (x,x)) (hO : HasLocallyConnectedCompactOrbits (G × G) (x,x))
    (hc : IsCompact (orbit (⊤ : Subgroup (G × G)) (x,x))) : HasHomogeneousPoweredLaws a x := by
  intro p q
  let t : G × G := (a^p,a^q)
  have hn' : (⊤ : Subgroup (G × G)).lowerCentralSeries (n+1) = ⊥ := by
    rw [Subgroup.top_lowerCentralSeries_prod,hn,Subgroup.bot_prod_bot]
  obtain ⟨S,μ,hS,ht,_,hμ,hs,hinv,hlim⟩ := homogeneous_prefix_law_at_point t⁻¹ (x,x) n hn' R hO
    ⟨⊤,isClosed_univ,Subgroup.mem_top _,hc⟩
  have hat : t ∈ S := by simpa only [inv_inv] using S.inv_mem ht
  let ν : ProbabilityMeasure (X × X) := ⟨μ,hμ⟩
  refine ⟨S,ν,hS.sigmaCompactSpace,hat,hs,hinv,?_⟩
  intro f
  apply (hlim f).congr
  intro N
  apply congrArg (integerMean N)
  funext k
  rw [inv_inv,smul_iterate_apply]
  change f ((a^p)^k • x,(a^q)^k • x) = _
  rw [←pow_mul,←pow_mul]

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function MeasureTheory Topology MulAction TopologicalSpace

noncomputable section

variable {G H Y : Type} [Group G] [Group H] [TopologicalSpace Y] [MulAction H Y] [MulAction G Y]

/-- Orbit relations on a base carry over to any homomorphism acting by
the given base action. Surjectivity of the group homomorphism is not
required, since each actual subgroup is sent to its actual image. -/
def HomogeneousOrbitRelations.pullAlong (p : H →* G) (ha : ∀ (h : H) (y : Y), h • y = p h • y)
    (y : Y) (R : HomogeneousOrbitRelations G y) : HomogeneousOrbitRelations H y := by
  have he (J : Subgroup H) : orbit J y = orbit (J.map p) y := by
    ext z
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨⟨p g.val,Subgroup.mem_map_of_mem p g.property⟩,(ha g.val y).symm⟩
    · rintro ⟨⟨_,h⟩,rfl⟩
      obtain ⟨g,hg,rfl⟩ := h
      exact ⟨⟨g,hg⟩,ha g y⟩
  exact {
    Coeff := R.Coeff
    addGroup := R.addGroup
    module := R.module
    noetherian := R.noetherian
    relations J := R.relations (J.map p)
    antitone := fun J K h => R.antitone _ _ (he J ▸ he K ▸ h)
    reflect := fun J K hJ h hr => (he J).trans ((R.reflect _ _ (he J ▸ hJ) (he J ▸ he K ▸ h) hr).trans (he K).symm) }

variable {ι : Type} [Fintype ι] [TopologicalSpace H] [IsTopologicalGroup H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [ContinuousSMul H Y]
  {η : Measure Y} [IsProbabilityMeasure η] [η.IsOpenPosMeasure]

/-- The strict compact model of a measured finite torus extension has
the well-founded orbit relations inherited from the base. Its actual
central Haar orbits supply the new layer at every basepoint. -/
def RelativeCompactOrbitModel.torusOrbitRelations (m : Measure H) [SFinite m] [m.IsMulLeftInvariant] [NeZero m]
    (y₀ : Y) (hbase : IsQuotientMap (fun h : H => h • y₀))
    (hy : ∀ h : H, MeasurePreserving (fun y : Y => h • y) η η)
    (A : MeasuredGroupRepresentatives H (Y × (ι → Circle)) (η.prod (compactHaarProbability (ι → Circle))))
    (j : (ι → Circle) →* H) (hj : Continuous j) (hc : ∀ (g : H) u, Commute g (j u))
    (hjy : ∀ (u : ι → Circle) (y : Y), j u • y = y)
    (hjx : ∀ u : ι → Circle, A.act (j u) =ᵐ[η.prod (compactHaarProbability (ι → Circle))] fiberRight u)
    (E : RelativeCompactOrbitModel A Prod.fst η) (x : E.Space)
    (R : HomogeneousOrbitRelations H (E.project x)) : HomogeneousOrbitRelations H x := by
  obtain ⟨hf,_,_⟩ := E.homogeneous_haar_fibers m y₀ hbase hy A j hj hc hjy hjx
  let _ : MulAction (ι → Circle) E.Space := MulAction.compHom E.Space j
  let _ : ContinuousSMul (ι → Circle) E.Space := ⟨(hj.comp continuous_fst).smul continuous_snd⟩
  let _ : SMulCommClass H (ι → Circle) E.Space := ⟨fun g u k => by
    change g • (j u • k) = j u • (g • k)
    rw [←mul_smul,←mul_smul,(hc g u).eq]⟩
  exact R.extend x E.project E.project.continuous E.project_equivariant (fun k l => (hf k l).mp)
    (MonoidHom.id _) continuous_id Function.injective_id

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set MulAction Topology

noncomputable section

variable {G H X Y : Type} [Group G] [Group H] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction H Y]

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem image_suborbit_of_equivariant (p : H →* G) (f : Y → X) (he : ∀ h y, f (h • y) = p h • f y)
    (L : Subgroup H) (y : Y) : f '' orbit L y = orbit (L.map p) (f y) := by
  ext x
  constructor
  · rintro ⟨_,⟨h,rfl⟩,rfl⟩
    exact ⟨⟨p h.val,⟨h.val,h.property,rfl⟩⟩,(he h.val y).symm⟩
  · rintro ⟨⟨_,h,hh,rfl⟩,rfl⟩
    exact ⟨h • y,⟨⟨h,hh⟩,rfl⟩,he h y⟩

/-- Restrict the relation module through a continuous injective equivariant map. -/
def HomogeneousOrbitRelations.restrictThrough (p : H →* G) (f : Y → X) (hf : Continuous f)
    (hi : Injective f) (he : ∀ h y, f (h • y) = p h • f y) (y : Y)
    (R : HomogeneousOrbitRelations G (f y)) : HomogeneousOrbitRelations H y := by
  have hO := fun L => image_suborbit_of_equivariant p f he L y
  refine {
    Coeff := R.Coeff
    addGroup := R.addGroup
    module := R.module
    noetherian := R.noetherian
    relations L := R.relations (L.map p)
    antitone := fun L M h => R.antitone _ _ (hO L ▸ hO M ▸ image_mono h)
    reflect := ?_ }
  intro L M hL h heq
  apply (image_injective.mpr hi)
  rw [hO,hO]
  exact R.reflect _ _ (hO L ▸ hL.image hf) (hO L ▸ hO M ▸ image_mono h) heq

/-- Local connectivity of compact homogeneous suborbits passes to the
same restricted chart, even when the group homomorphism is not onto. -/
theorem HasLocallyConnectedCompactOrbits.restrictThrough [T2Space X] (p : H →* G) (f : Y → X) (hf : Continuous f)
    (hi : Injective f) (he : ∀ h y, f (h • y) = p h • f y) (y : Y)
    (R : HasLocallyConnectedCompactOrbits G (f y)) : HasLocallyConnectedCompactOrbits H y := by
  intro L hL
  let O := orbit L y
  let W := orbit (L.map p) (f y)
  have heq : f '' O = W := image_suborbit_of_equivariant p f he L y
  let _ : CompactSpace O := isCompact_iff_compactSpace.mp hL
  have hW : IsCompact W := heq ▸ (show IsCompact (f '' O) from hL.image hf)
  let _ : LocallyConnectedSpace W := R (L.map p) hW
  let i (v : O) : W := ⟨f v,heq ▸ mem_image_of_mem f v.property⟩
  let e := Equiv.ofBijective i ⟨fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h)),by
    intro v
    obtain ⟨z,hz,he'⟩ := (show v.val ∈ f '' O from heq.symm ▸ v.property)
    exact ⟨⟨z,hz⟩,Subtype.ext he'⟩⟩
  let H := Continuous.homeoOfEquivCompactToT2 (f := e) ((hf.comp continuous_subtype_val).subtype_mk _)
  exact H.isOpenEmbedding.locallyConnectedSpace

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function Topology MeasureTheory MulAction TopologicalSpace

noncomputable section

variable {H G X Y : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]
  [MulAction G X] [MulAction H Y]

/-- Discreteness of point stabilizers survives faithful restriction of the acting group. -/
theorem discrete_stabilizer_of_equivariant (p : H →* G) (hp : Continuous p) (hinj : Injective p)
    (f : Y → X) (he : ∀ h y, f (h • y) = p h • f y) (y : Y) [DiscreteTopology (stabilizer G (f y))] :
    DiscreteTopology (stabilizer H y) := by
  let i (g : stabilizer H y) : stabilizer G (f y) := ⟨p g.val,(he g.val y).symm.trans (congrArg f g.property)⟩
  exact DiscreteTopology.of_continuous_injective (show Continuous i from (hp.comp continuous_subtype_val).subtype_mk _)
    (fun _ _ h => Subtype.ext (hinj (congrArg Subtype.val h)))

variable [TopologicalSpace X] [T2Space X] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [ContinuousSMul G X]

local instance : MulAction (G × G) (X × X) := independentPairAction G X

omit [TopologicalSpace X] [T2Space X] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [ContinuousSMul G X] in
theorem discrete_independent_pair_stabilizer (x : X) [DiscreteTopology (stabilizer G x)] :
    DiscreteTopology (stabilizer (G × G) (x,x)) := by
  let i (g : stabilizer (G × G) (x,x)) : stabilizer G x × stabilizer G x :=
    (⟨g.val.1,congrArg Prod.fst g.property⟩,⟨g.val.2,congrArg Prod.snd g.property⟩)
  have hi : Continuous i := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  apply DiscreteTopology.of_continuous_injective hi
  intro u v he
  exact Subtype.ext (Prod.ext (congrArg (fun z : stabilizer G x × stabilizer G x => z.1.val) he)
    (congrArg (fun z : stabilizer G x × stabilizer G x => z.2.val) he))

/-- Construct all powered laws at the identity coset of an actual compact
suborbit, using only the ambient pair-space geometry at the same start. -/
theorem powered_laws_on_restricted_cosets (J : Subgroup G) (hJ : IsClosed (J : Set G)) (x : X)
    [DiscreteTopology (stabilizer G x)] (hc : IsCompact (orbit J x))
    [MeasurableSpace (J ⧸ stabilizer J x)] [BorelSpace (J ⧸ stabilizer J x)]
    (n : ℕ) (hn : (⊤ : Subgroup J).lowerCentralSeries (n+1) = ⊥) (a : J)
    (R : HomogeneousOrbitRelations (G × G) (x,x)) (hO : HasLocallyConnectedCompactOrbits (G × G) (x,x)) :
    HasHomogeneousPoweredLaws a (QuotientGroup.mk (1:J) : J ⧸ stabilizer J x) := by
  let Λ := stabilizer J x
  let Z := J ⧸ Λ
  let _ : LocallyCompactSpace J := hJ.locallyCompactSpace
  let _ : SecondCountableTopology J := Subtype.secondCountableTopology (J : Set G)
  let _ : IsClosed (Λ : Set J) := isClosed_eq (continuous_subtype_val.smul continuous_const) continuous_const
  let _ : CompactSpace (orbit J x) := isCompact_iff_compactSpace.mp hc
  let e := compactOrbitCosetHomeomorph (G := J) x hc
  let _ : CompactSpace Z := e.symm.compactSpace
  let _ := independentPairAction J Z
  let z := (QuotientGroup.mk (1:J) : Z)
  let f (y : Z) : X := (e y).val
  have hf : Continuous f := continuous_subtype_val.comp e.continuous
  have hi : Injective f := Subtype.val_injective.comp e.injective
  have he (g : J) (y : Z) : f (g • y) = g.val • f y := ofQuotientStabilizer_smul J x g y
  let i := J.subtype.prodMap J.subtype
  let F : Z × Z → X × X := Prod.map f f
  have hE (g : J × J) (y : Z × Z) : F (g • y) = i g • F y := Prod.ext (he g.1 y.1) (he g.2 y.2)
  have hx : F (z,z) = (x,x) := Prod.ext (one_smul J x) (one_smul J x)
  let : DiscreteTopology (stabilizer (G × G) (F (z,z))) := hx.symm ▸ discrete_independent_pair_stabilizer x
  let : DiscreteTopology (stabilizer (J × J) (z,z)) := discrete_stabilizer_of_equivariant i
    (continuous_subtype_val.prodMap continuous_subtype_val) (Subtype.val_injective.prodMap Subtype.val_injective) F hE _
  apply homogeneous_powered_laws_of_pair_orbits a z n hn
    (HomogeneousOrbitRelations.restrictThrough i F (hf.prodMap hf) (hi.prodMap hi) hE (z,z) (hx.symm ▸ R))
    (HasLocallyConnectedCompactOrbits.restrictThrough i F (hf.prodMap hf) (hi.prodMap hi) hE (z,z) (hx.symm ▸ hO))
  have hfull : orbit (⊤ : Subgroup (J × J)) (z,z) = univ := by
    apply eq_univ_of_forall
    rintro ⟨v,w⟩
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective v
    obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective w
    exact ⟨⟨(g,h),Subgroup.mem_top _⟩,Prod.ext (congrArg QuotientGroup.mk (mul_one g)) (congrArg QuotientGroup.mk (mul_one h))⟩
  exact hfull ▸ isCompact_univ

end

end OddLogChowla

end
