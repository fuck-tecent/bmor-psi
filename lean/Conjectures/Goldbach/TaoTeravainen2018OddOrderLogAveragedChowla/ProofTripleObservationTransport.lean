import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRefineTorusModel
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompatibleTorusStages
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRebasedCornerProjections
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofComponentTypeInvariance
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRotationLiftGroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofJointCutObservation
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSynchronizedCommutators
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTripleModels
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRectangleTests

section

namespace OddLogChowla

open MeasureTheory Function

noncomputable section

variable {X V ι : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace V]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure V} {T : StationaryIntAction X μ} {S : StationaryIntAction V ν}
  [Finite ι]

/-- The actual quadratic cover, with any spatial rotation model of its
Kronecker base, admits a single finite vertical factor for all given bounded
observables. The continuous readouts pull back along the base code and the
exact projection that intertwines every integer time. -/
theorem AbelianQuadraticCover.finite_character_observations (A : AbelianQuadraticCover T S)
    (M : KroneckerRotationModel T) (f : ι → X × A.Fiber → ℂ) (hf : ∀ i, Measurable (f i))
    (hb : ∀ i, ∀ᵐ z ∂μ.prod (compactHaarProbability A.Fiber), ‖f i z‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset (ContinuousMonoidHom A.Fiber Circle)) (b : ι → C(M.Group × FiniteCharacterImage F,ℂ)),
      (∀ i p, ‖b i p‖ ≤ 1) ∧ ∀ i, (∫ z, ‖f i z - b i (M.code z.1,finiteCharacterProjection F z.2)‖
        ∂μ.prod (compactHaarProbability A.Fiber)) < ε := by
  let ξ := compactHaarProbability A.Fiber
  let γ := compactHaarProbability M.Group
  let p := Prod.map M.code (id : A.Fiber → A.Fiber)
  let r := Prod.map M.readout (id : A.Fiber → A.Fiber)
  have hp : MeasurePreserving p (μ.prod ξ) (γ.prod ξ) := M.projects.prod (MeasurePreserving.id ξ)
  have hr : MeasurePreserving r (γ.prod ξ) (μ.prod ξ) := M.lifts.prod (MeasurePreserving.id ξ)
  obtain ⟨F,b,hb',herr⟩ := measurable_vertical_character_approximation (γ.prod ξ) (fun i => f i ∘ r)
    (fun i => ((hf i).comp hr.measurable).aestronglyMeasurable) (fun i => hr.quasiMeasurePreserving.ae (hb i)) hε
  refine ⟨F,b,hb',fun i => ?_⟩
  let e (z : M.Group × A.Fiber) := ‖f i (r z) - b i (z.1,finiteCharacterProjection F z.2)‖
  have hem : Measurable e := ((hf i |>.comp hr.measurable).sub
    ((b i).continuous.measurable.comp (measurable_fst.prodMk ((finiteCharacterProjection_continuous F).measurable.comp measurable_snd)))).norm
  have hdec := (measurePreserving_fst (μ := μ) (ν := ξ)).quasiMeasurePreserving.ae M.decode
  calc
    _ = ∫ z, e (p z) ∂μ.prod ξ := by
      apply integral_congr_ae
      filter_upwards [hdec] with z hz
      change M.readout (M.code z.1) = z.1 at hz
      change ‖f i z - b i (M.code z.1,finiteCharacterProjection F z.2)‖ =
        ‖f i (M.readout (M.code z.1),z.2) - b i (M.code z.1,finiteCharacterProjection F z.2)‖
      rw [hz]
    _ = ∫ z, e z ∂γ.prod ξ := by
      calc
        _ = ∫ z, e z ∂(μ.prod ξ).map p := (integral_map hp.measurable.aemeasurable hem.aestronglyMeasurable).symm
        _ = _ := by rw [hp.map_eq]
    _ < ε := herr i

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function

noncomputable section

variable {X V ι : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace V]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure V} {T : StationaryIntAction X μ} {S : StationaryIntAction V ν} [Finite ι]

/-- Every bounded finite family on the quadratic cover admits continuous
unit-disk approximants in one ergodic Haar torus skew factor. The same
factor map intertwines all signed times. -/
theorem AbelianQuadraticCover.finite_torus_observations (A : AbelianQuadraticCover T S)
    (f : ι → X × A.Fiber → ℂ) (hf : ∀ i, Measurable (f i))
    (hb : ∀ i, ∀ᵐ z ∂μ.prod (compactHaarProbability A.Fiber), ‖f i z‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : KroneckerRotationModel T) (L : QuadraticTorusModel A M)
      (c : ι → C(FiniteCharacterImage L.base × (Fin L.dim → Circle),ℂ)),
      (∀ i z, ‖c i z‖ ≤ 1) ∧ ∀ i, (∫ z, ‖f i z - c i (L.factorMap z)‖
        ∂μ.prod (compactHaarProbability A.Fiber)) < ε := by
  obtain ⟨M,hM⟩ := A.exists_refining_torus_model
  obtain ⟨F,b,hb',h₁⟩ := A.finite_character_observations M f hf hb (half_pos hε)
  obtain ⟨L,σ,hσ⟩ := hM F
  obtain ⟨J,c,hc,h₂⟩ := L.approximate_readouts F σ hσ b hb' (half_pos hε)
  refine ⟨M,L.enlarge J,c,hc,fun i => ?_⟩
  let ρ := μ.prod (compactHaarProbability A.Fiber)
  let B (z : X × A.Fiber) := b i (M.code z.1,finiteCharacterProjection F z.2)
  let C := (c i) ∘ (L.enlarge J).factorMap
  have hmB : Measurable B := (b i).continuous.measurable.comp ((M.projects.measurable.comp measurable_fst).prodMk
    ((finiteCharacterProjection_continuous F).measurable.comp measurable_snd))
  have hmC : Measurable C := (c i).continuous.measurable.comp (L.enlarge J).preserves.measurable
  have If : Integrable (f i) ρ := memLp_one_iff_integrable.mp (MemLp.of_bound (hf i).aestronglyMeasurable 1 (hb i))
  have IB : Integrable B ρ := memLp_one_iff_integrable.mp (MemLp.of_bound hmB.aestronglyMeasurable 1
    (ae_of_all _ fun z => hb' i _))
  have IC : Integrable C ρ := memLp_one_iff_integrable.mp (MemLp.of_bound hmC.aestronglyMeasurable 1
    (ae_of_all _ fun z => hc i _))
  have e₁ : (∫ z, ‖f i z - B z‖ ∂ρ) < ε / 2 := h₁ i
  have e₂ : (∫ z, ‖B z - C z‖ ∂ρ) < ε / 2 := h₂ i
  calc
    _ ≤ ∫ z, ‖f i z - B z‖ + ‖B z - C z‖ ∂ρ :=
      integral_mono_ae (If.sub IC).norm ((If.sub IB).norm.add (IB.sub IC).norm)
        (ae_of_all _ fun z => by simpa only [Pi.sub_apply,dist_eq_norm] using dist_triangle (f i z) (B z) (C z))
    _ = (∫ z, ‖f i z - B z‖ ∂ρ) + ∫ z, ‖B z - C z‖ ∂ρ := integral_add (If.sub IB).norm (IB.sub IC).norm
    _ < ε := by linarith

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

/-- Continuous tests must be approximated again after a merely Borel
conjugacy. This transfers an L¹ approximation through the same compact
homogeneous factor, keeping every new test in the unit disk. -/
theorem transfer_disk_observation {X Y Q : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Q] [SecondCountableTopology Q] [T2Space Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {μ : Measure X} [IsProbabilityMeasure μ] {η : Measure Y} {ν : Measure Q} [IsProbabilityMeasure ν]
    {p : X → Y} (hp : MeasurePreserving p μ η) (E : Y ≃ᵐ Q) (hE : MeasurePreserving E η ν)
    (f : X → ℂ) (hf : Measurable f) (hf' : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1)
    (g : Y → ℂ) (hg : Measurable g) (hg' : ∀ y, ‖g y‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (hfg : (∫ x, ‖f x - g (p x)‖ ∂μ) < ε/2) :
    ∃ d : C(Q,ℂ), (∀ q, ‖d q‖ ≤ 1) ∧ (∫ x, ‖f x - d (E (p x))‖ ∂μ) < ε := by
  let : MetricSpace Q := TopologicalSpace.metrizableSpaceMetric _
  let u := g ∘ E.symm
  have hu : Measurable u := hg.comp E.symm.measurable
  obtain ⟨d,hd,hδ⟩ := continuous_disk_approximation ν hu.aestronglyMeasurable
    (ae_of_all _ (fun q => hg' (E.symm q))) (half_pos hε)
  have hd' := (ContinuousMap.norm_le d zero_le_one).mp hd
  refine ⟨d,hd',?_⟩
  let q := E ∘ p
  have hq : MeasurePreserving q μ ν := hE.comp hp
  let err (z : Q) := ‖u z - d z‖
  have hm : Measurable err := (hu.sub d.continuous.measurable).norm
  have hmap := integral_map (μ := μ) (f := err) hq.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hq.map_eq] at hmap
  have eq (x : X) : err (q x) = ‖g (p x) - d (q x)‖ := by simp [err,u,q]
  have h₂ : (∫ x, ‖g (p x)-d (q x)‖ ∂μ) ≤ ε/2 := by
    change (∫ z, err z ∂ν) ≤ ε/2 at hδ
    rw [hmap] at hδ
    simpa only [eq] using hδ
  have If : Integrable f μ := memLp_one_iff_integrable.mp (MemLp.of_bound hf.aestronglyMeasurable 1 hf')
  have Ig : Integrable (g ∘ p) μ := memLp_one_iff_integrable.mp (MemLp.of_bound (hg.comp hp.measurable).aestronglyMeasurable
    1 (ae_of_all _ fun x => hg' (p x)))
  have Id : Integrable (d ∘ q) μ := memLp_one_iff_integrable.mp (MemLp.of_bound
    (d.continuous.measurable.comp hq.measurable).aestronglyMeasurable 1 (ae_of_all _ fun x => hd' (q x)))
  calc
    _ ≤ ∫ x, ‖f x - g (p x)‖ + ‖g (p x) - d (q x)‖ ∂μ :=
      integral_mono_ae (If.sub Id).norm ((If.sub Ig).norm.add (Ig.sub Id).norm)
        (ae_of_all _ fun x => by
          change ‖f x-d (q x)‖ ≤ ‖f x-g (p x)‖ + ‖g (p x)-d (q x)‖
          simpa only [dist_eq_norm] using dist_triangle (f x) (g (p x)) (d (q x)))
    _ = (∫ x, ‖f x-g (p x)‖ ∂μ) + ∫ x, ‖g (p x)-d (q x)‖ ∂μ := integral_add (If.sub Ig).norm (Ig.sub Id).norm
    _ < ε := by linarith

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter

noncomputable section

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} (T : StationaryIntAction X μ)
  {H : Type*} [Group H] [TopologicalSpace H]

/-- A compact homogeneous factor with continuous observations at the
specified L¹ accuracy and an ergodic translation as its time evolution. -/
def ObservedHomogeneousFactor (Γ : Subgroup H) (τ : H) (f : ι → X → ℂ) (ε : ℝ) : Prop :=
  let Q := H ⧸ Γ
  letI : MeasurableSpace Q := borel Q
  CompactSpace Q ∧ DiscreteTopology Γ ∧ IsClosed (Γ : Set H) ∧
  ∃ (p : X → Q) (law : Measure Q) (u : ι → C(Q,ℂ)),
    IsProbabilityMeasure law ∧ MeasurePreserving p μ law ∧
    (∀ g : H, MeasurePreserving (fun q : Q => g • q) law law) ∧ Ergodic (fun q : Q => τ • q) law ∧
    (∀ᵐ r ∂μ, ∀ k : ℤ, p (T.shift k r) = τ^k • p r) ∧
    (∀ i q, ‖u i q‖ ≤ 1) ∧ (∀ i, (∫ r, ‖f i r-u i (p r)‖ ∂μ) < ε)

variable {Y : Type*} [MeasurableSpace Y] {η : Measure Y} [IsProbabilityMeasure μ]
  [IsTopologicalGroup H] [hcount : SecondCountableTopology H]

include hcount in
theorem observed_factor_of_conjugacy (Γ : Subgroup H) (hΓ : IsClosed (Γ : Set H))
    (hd : DiscreteTopology Γ) (hc : CompactSpace (H ⧸ Γ)) (τ : H) (f : ι → X → ℂ)
    (hf : ∀ i, Measurable (f i)) (hb : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (U : StationaryIntAction Y η) (hU : Ergodic (U.shift 1) η) {p : X → Y} (hp : MeasurePreserving p μ η)
    (hpT : ∀ᵐ x ∂μ, ∀ k, p (T.shift k x) = U.shift k (p x))
    (g : ι → Y → ℂ) (hg : ∀ i, Measurable (g i)) (hg' : ∀ i y, ‖g i y‖ ≤ 1)
    (hfg : ∀ i, (∫ x, ‖f i x-g i (p x)‖ ∂μ) < ε/2) :
    let Q := H ⧸ Γ
    letI : MeasurableSpace Q := borel Q
    ∀ (E : Y ≃ᵐ Q) (law : Measure Q), IsProbabilityMeasure law → MeasurePreserving E η law →
      (∀ g : H, MeasurePreserving (fun q : Q => g • q) law law) →
      (∀ᵐ y ∂η, ∀ k : ℤ, E (U.shift k y) = τ^k • E y) →
      ObservedHomogeneousFactor T Γ τ f ε := by
  let : IsClosed (Γ : Set H) := hΓ
  let : CompactSpace (H ⧸ Γ) := hc
  borelize (H ⧸ Γ)
  dsimp only
  intro E law hμ hE hinv ht
  let : IsProbabilityMeasure law := hμ
  have he : Ergodic (fun q : H ⧸ Γ => τ • q) law := by
    apply ergodic_ae_factor hE hU (hinv τ).measurable
    exact ht.mono fun _ h => by simpa only [zpow_one,Function.comp_apply] using h 1
  choose d hd' herr using fun i => transfer_disk_observation hp E hE (f i) (hf i) (hb i) (g i) (hg i) (hg' i) hε (hfg i)
  refine ⟨hc,hd,hΓ,E ∘ p,law,d,hμ,hE.comp hp,hinv,he,?_,hd',herr⟩
  filter_upwards [hpT,hp.quasiMeasurePreserving.ae ht] with x h₁ h₂
  exact fun k => (congrArg E (h₁ k)).trans (h₂ k)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {X V ι : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace V] [Finite ι]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure V} {T : StationaryIntAction X μ} {S : StationaryIntAction V ν}

set_option maxHeartbeats 2400000 in
/-- Finite bounded tests on the original quadratic cover are approximated
in one compact homogeneous factor by continuous unit-disk tests. The
same factor preserves probability and intertwines all signed times. -/
theorem AbelianQuadraticCover.finite_homogeneous_observations (A : AbelianQuadraticCover T S)
    (f : ι → X × A.Fiber → ℂ) (hf : ∀ i, Measurable (f i))
    (hb : ∀ i, ∀ᵐ r ∂μ.prod (compactHaarProbability A.Fiber), ‖f i r‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : KroneckerRotationModel T) (L : QuadraticTorusModel A M) (x₀ : FiniteCharacterImage L.base),
      let a := finiteCharacterProjection L.base M.generator
      let b := strictCoordinatePhase L.cocycle
      ObservedHomogeneousFactor (A.cocycle.groupLift (compactHaarProbability A.Fiber))
        (synchronizedLattice a b L.base_ergodic x₀) (synchronizedTime a b)⁻¹ f ε := by
  obtain ⟨M,L,g,hg,hfg⟩ := A.finite_torus_observations f hf hb (half_pos hε)
  let a := finiteCharacterProjection L.base M.generator
  let b := strictCoordinatePhase L.cocycle
  obtain ⟨_,x₀,hΓ,hdisc,hc,E,law,hprob,hE,hinv,ht,_⟩ :=
    strict_toral_homogeneous_presentation L.cocycle L.base_ergodic L.coordinate_cl
  exact ⟨M,L,x₀,observed_factor_of_conjugacy _ (synchronizedLattice a b L.base_ergodic x₀)
    hΓ hdisc hc (synchronizedTime a b)⁻¹ f hf hb hε L.system L.ergodic L.preserves L.intertwines
    (fun i => g i) (fun i => (g i).continuous.measurable) hg hfg E law hprob hE hinv ht⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function MeasureTheory Filter Topology

noncomputable section

variable {B ι κ : Type} [CommGroup B] [MetricSpace B] [IsTopologicalGroup B] [CompactSpace B]
  [MeasurableSpace B] [BorelSpace B] [Fintype ι] [Fintype κ] (a : B) (f : ι → HaarPhase B Circle)
  (hE : Ergodic (fun x => a*x) (compactHaarProbability B)) (hs : ∀ i, Surjective (liftBase a (f i)))

include hE hs in
theorem synchronized_local_group_section : HasLocalGroupSection (synchronizedBase a f) := by
  classical
  choose θ V hO h1 hθ1 hθ using fun i => exists_continuous_local_lift a (f i) hE (hs i)
  let U := ⋂ i, V i
  have hU : U ∈ 𝓝 1 := (isOpen_iInter_of_finite hO).mem_nhds (mem_iInter.mpr h1)
  let s (u : U) : synchronizedLifts a f := ⟨(u.val,fun i => θ i u.val),
    fun i => (hθ i _ (mem_iInter.mp u.property i)).2⟩
  have hc : Continuous s := by
    apply Continuous.subtype_mk
    apply continuous_subtype_val.prodMk
    apply continuous_pi
    intro i
    exact continuous_iff_continuousAt.mpr fun u => (hθ i u.val (mem_iInter.mp u.property i)).1.comp continuous_subtype_val.continuousAt
  exact ⟨U,hU,s,hc,Subtype.ext (Prod.ext rfl (funext hθ1)),fun _ => rfl⟩

/-- The finite measured model produces the concrete presentation used
by the product orbit theorem, retaining the exact quotient and time. -/
def synchronizedToralPresentation (φ : B →* (κ → Circle)) (hφ : Continuous φ) (hinj : Injective φ) (x₀ : B) :
    ToralCosetPresentation := by
  borelize ↥(synchronizedLifts a f)
  let h := synchronized_borel_section a f hE hs
  exact {
    H := ↥(synchronizedLifts a f)
    B := B
    I := ι
    J := κ
    embed := φ
    embed_continuous := hφ
    embed_injective := hinj
    p := synchronizedBase a f
    projection_continuous := continuous_fst.comp continuous_subtype_val
    local_section := synchronized_local_group_section a f hE hs
    j := Classical.choose h
    section_measurable := (Classical.choose_spec h).1
    section_right := (Classical.choose_spec h).2
    e := synchronizedEvaluation a f hE x₀
    evaluation_continuous := continuous_synchronizedEvaluation a f hE x₀
    z := synchronizedKernelVertical a f
    vertical_left := synchronizedEvaluation_vertical a f hE x₀
    vertical_continuous := (continuous_synchronizedVertical a f).subtype_mk _
    central := fun v => Subgroup.mem_center_iff.mpr fun g => (synchronizedVertical_central a f v g).symm.eq
    derived := synchronized_commutator_vertical a hE f
    compact_cosets := synchronizedCoset_compact a f hE hs x₀ }

variable {X W : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace W]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure W} {T : StationaryIntAction X μ} {S : StationaryIntAction W ν}
  {A : AbelianQuadraticCover T S} {M : KroneckerRotationModel T}

def QuadraticTorusModel.toralPresentation (L : QuadraticTorusModel A M) (x₀ : FiniteCharacterImage L.base) :
    ToralCosetPresentation :=
  let a := finiteCharacterProjection L.base M.generator
  let f := strictCoordinatePhase L.cocycle
  synchronizedToralPresentation a f L.base_ergodic (by
    intro i s
    obtain ⟨c,b,hb,he⟩ := L.coordinate_cl i s
    exact ⟨⟨(_,c),rotationLiftGroup_mem_of_ae a s _ b ((measurable_pi_apply i).comp (L.cocycle.measurable 1)) hb c he⟩,rfl⟩)
    (finiteCharacterMap L.base).range.subtype continuous_subtype_val Subtype.val_injective x₀

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset Filter Submodule

noncomputable section

theorem IntegerDilationCancellation.smul {f : ℕ → ℝ} (hf : IntegerDilationCancellation f) (c : ℝ) :
    IntegerDilationCancellation (c • f) := by
  intro δ hδ
  let t := δ/(c^2+1)
  have ht : 0 < t := div_pos hδ (by positivity)
  obtain ⟨M,hM,J,hJ⟩ := hf t ht
  refine ⟨M,hM,J,fun p hp Q hQ => ?_⟩
  have he : dilationDifference (c • f) p Q = c • dilationDifference f p Q := by
    funext n
    simp only [dilationDifference,Pi.smul_apply,smul_eq_mul,←mul_sub,←mul_sum,mul_div_assoc]
  filter_upwards [hJ p hp Q hQ] with N hN
  rw [he]
  have hs (g : ℕ → ℝ) : integerSquareMean (c • g) N = c^2*integerSquareMean g N := by
    simp only [integerSquareMean,Pi.smul_apply,smul_eq_mul,mul_pow,←mul_sum,mul_div_assoc]
  rw [hs]
  have hbound : c^2*t ≤ (c^2+1)*t := mul_le_mul_of_nonneg_right (by linarith) ht.le
  have hval : (c^2+1)*t = δ := by dsimp [t]; field_simp
  exact (mul_le_mul_of_nonneg_left hN (sq_nonneg c)).trans (hbound.trans_eq hval)

/-- The joint requirements for the common real approximation space
extend from its generators: cancellation is linear, and pair means
extend by bilinearity at every fixed dilation. -/
theorem dilation_span_properties (S : Set (ℕ → ℝ))
    (hc : ∀ f ∈ S, IntegerDilationCancellation f)
    (hm : ∀ f ∈ S, ∀ g ∈ S, ∀ d : ℕ, 0 < d → HasIntegerMean (fun n => f (d*n)*g (d*n))) :
    (∀ f ∈ span ℝ S, IntegerDilationCancellation f) ∧
    ∀ f ∈ span ℝ S, ∀ g ∈ span ℝ S, ∀ d : ℕ, 0 < d → HasIntegerMean (fun n => f (d*n)*g (d*n)) := by
  have hzero : HasIntegerMean (0 : ℕ → ℝ) := ⟨0,by simpa only [map_zero] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop))⟩
  let L (g : ℕ → ℝ) (d : ℕ) : Submodule ℝ (ℕ → ℝ) := {
    carrier := {f | HasIntegerMean (fun n => f (d*n)*g (d*n))}, add_mem' := fun {f h} hf hh => by
      change HasIntegerMean (fun n => (f (d*n)+h (d*n))*g (d*n))
      simp only [add_mul]
      exact HasIntegerMean.add hf hh
    zero_mem' := by
      change HasIntegerMean (fun n => (0:ℝ)*g (d*n))
      simp only [zero_mul]
      exact hzero
    smul_mem' := fun c f hf => by
      change HasIntegerMean (fun n => (c*f (d*n))*g (d*n))
      simp only [mul_assoc]
      exact HasIntegerMean.smul hf c }
  let A : Submodule ℝ (ℕ → ℝ) := {
    carrier := {f | IntegerDilationCancellation f}, add_mem' := fun hf hg => hf.add hg
    zero_mem' := integerMeanNull_zero.integer_cancellation
    smul_mem' := fun c _ h => h.smul c }
  refine ⟨fun _ hf => (show span ℝ S ≤ A from span_le.mpr (fun f hf => hc f hf)) hf,?_⟩
  intro f hf g hg d hd
  have hx (v : ℕ → ℝ) (hv : v ∈ S) : span ℝ S ≤ L v d := span_le.mpr (fun u hu => hm u hu v hv d hd)
  have hy : span ℝ S ≤ L f d := by
    apply span_le.mpr
    intro v hv
    have h : HasIntegerMean (fun n => f (d*n)*v (d*n)) := hx v hv hf
    change HasIntegerMean (fun n => v (d*n)*f (d*n))
    simpa only [mul_comm] using h
  have h : HasIntegerMean (fun n => g (d*n)*f (d*n)) := hy hg
  simpa only [mul_comm] using h

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

/-- All three observations may be lifted to any probability extension.
The exceptional sets for the time intertwining may depend on the time. -/
theorem threeOrbitCorrelation_pullback (T : StationaryIntAction X μ) (S : StationaryIntAction Y ν)
    (p : X → Y) (hp : MeasurePreserving p μ ν)
    (ht : ∀ k, p ∘ T.shift k =ᵐ[μ] S.shift k ∘ p)
    (a b c : ℤ) (f g h : UnitObservation Y) :
    threeOrbitCorrelation T a b c (f.pullback p hp.measurable)
      (g.pullback p hp.measurable) (h.pullback p hp.measurable) = threeOrbitCorrelation S a b c f g h := by
  funext n
  let G (y : Y) := orbitTripleValue S a b c f g h y n
  calc
    _ = ∫ x, G (p x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ht (a*n),ht (b*n),ht (c*n)] with x ha hb hc
      change f (p (T.shift (a*n) x))*(g (p (T.shift (b*n) x))*h (p (T.shift (c*n) x))) = _
      simp only [comp_apply] at ha hb hc
      rw [ha,hb,hc]
      rfl
    _ = _ := by
      change (∫ x, G (p x) ∂μ) = ∫ y, G y ∂ν
      rw [←hp.map_eq,integral_map hp.measurable.aemeasurable
        (orbitTripleValue_measurable S a b c f g h n).aestronglyMeasurable]

variable {H : Type*} [Group H] [TopologicalSpace H]

/-- A finite factor uses one orbit starting point for the three real
observations, simultaneously for all choices of signed slopes and times. -/
theorem ObservedHomogeneousFactor.real_triple_observations [IsProbabilityMeasure μ]
    (T : StationaryIntAction X μ) (Γ : Subgroup H) (τ : H)
    (f : Fin 3 → UnitObservation X) {ε : ℝ}
    (h : ObservedHomogeneousFactor T Γ τ (fun i x => (f i x : ℂ)) ε) :
    ∃ (u : Fin 3 → UnitObservation X) (g : Fin 3 → C(H ⧸ Γ,ℂ)),
      (∀ i, (∫ x, |f i x-u i x| ∂μ) < ε) ∧ (∀ i q, ‖g i q‖ ≤ 1) ∧
      ∀ᵐ x ∂μ, ∃ q : H ⧸ Γ, ∀ (a b c : ℤ) (n : ℕ),
        orbitTripleValue T a b c (u 0) (u 1) (u 2) x n =
        (g 0 (τ^(a*n) • q)).re*((g 1 (τ^(b*n) • q)).re*(g 2 (τ^(c*n) • q)).re) := by
  borelize (H ⧸ Γ)
  obtain ⟨_,_,_,p,law,g,_,hp,_,_,ht,hb,he⟩ := h
  let u (i : Fin 3) : UnitObservation X := ⟨fun x => (g i (p x)).re,
    Complex.continuous_re.measurable.comp ((g i).continuous.measurable.comp hp.measurable),
    fun x => (Complex.abs_re_le_norm _).trans (hb i _)⟩
  refine ⟨u,g,?_,hb,?_⟩
  · intro i
    let F (x : X) : ℂ := f i x
    let G (x : X) : ℂ := g i (p x)
    have hF : Integrable F μ := Integrable.of_bound
      (Complex.continuous_ofReal.measurable.comp (f i).measurable).aestronglyMeasurable 1
      (ae_of_all _ fun x => by simpa only [F,Complex.norm_real,Real.norm_eq_abs] using (f i).unit x)
    have hG : Integrable G μ := Integrable.of_bound
      ((g i).continuous.measurable.comp hp.measurable).aestronglyMeasurable 1 (ae_of_all _ fun x => hb i _)
    apply lt_of_le_of_lt _ (he i)
    apply integral_mono (((f i).integrable (μ := μ)).sub (u i).integrable).abs (hF.sub hG).norm
    exact fun x => Complex.abs_re_le_norm (F x-G x)
  · filter_upwards [ht] with x hx
    refine ⟨p x,fun a b c n => ?_⟩
    change (g 0 (p (T.shift (a*n) x))).re*((g 1 (p (T.shift (b*n) x))).re*(g 2 (p (T.shift (c*n) x))).re) = _
    rw [hx,hx,hx]

end

end OddLogChowla

end
