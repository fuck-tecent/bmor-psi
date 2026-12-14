import Mathlib.MeasureTheory.Group.Prod
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofAbelianCornerCover
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.ProperAction.Basic
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofErgodicEigenlines
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRelativeCompactOrbitModel

section

namespace OddLogChowla

open MeasureTheory MeasureTheory.Measure Function Filter Set

noncomputable section

variable {H X W : Type*} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H]
  {m : Measure H} [SFinite m] [m.IsMulLeftInvariant] [NeZero m]
  [MeasurableSpace W] [MeasurableEq W]

/-- Separate translation invariance for each parameter gives an actual
constant representative, even for a noncompact, nonunimodular group. -/
theorem ae_constant_of_left_translates (b : H → W) (hb : Measurable b)
    (hi : ∀ k : H, ∀ᵐ g ∂m, b (k*g) = b g) : ∃ w, ∀ᵐ g ∂m, b g = w := by
  have hpair : ∀ᵐ g ∂m, ∀ᵐ k ∂m, b (k*g) = b g := by
    apply (ae_ae_comm (μ := m) (ν := m) (p := fun k g : H => b (k*g) = b g)
      (measurableSet_eq_fun (hb.comp measurable_mul) (hb.comp measurable_snd))).mp
    exact ae_of_all _ hi
  obtain ⟨a,ha⟩ := hpair.exists
  refine ⟨b a,?_⟩
  filter_upwards [(quasiMeasurePreserving_mul_right m a⁻¹).ae ha] with g hg
  simpa only [inv_mul_cancel_right] using hg

variable [MeasurableSpace X] [MulAction H X] [MulAction H W] [MeasurableSMul₂ H W] {μ : Measure X}

/-- An almost everywhere equivariant measurable map on a homogeneous
base is represented along its Haar orbit by a single point. Every member
of the actual point stabilizer fixes this point, with no common conull
set assumed for all parameters. -/
theorem ae_equivariant_homogeneous_orbit (x : X)
    (hx : QuasiMeasurePreserving (fun g : H => g • x) m μ) (hmx : Measurable (fun g : H => g • x))
    (a : X → W) (ha : Measurable a) (he : ∀ k : H, ∀ᵐ y ∂μ, a (k • y) = k • a y) :
    ∃ w : W, (∀ᵐ g ∂m, a (g • x) = g • w) ∧ ∀ k : H, k • x = x → k • w = w := by
  let b (g : H) := g⁻¹ • a (g • x)
  have hm : Measurable b := measurable_inv.smul (ha.comp hmx)
  have hi (k : H) : ∀ᵐ g ∂m, b (k*g) = b g := by
    filter_upwards [hx.ae (he k)] with g hg
    simp only [b,mul_smul,mul_inv_rev,hg,inv_smul_smul]
  obtain ⟨w,hw⟩ := ae_constant_of_left_translates b hm hi
  have ho : ∀ᵐ g ∂m, a (g • x) = g • w := by
    filter_upwards [hw] with g hg
    exact (smul_inv_smul g (a (g • x))).symm.trans (congrArg (fun z => g • z) hg)
  refine ⟨w,ho,fun k hk => ?_⟩
  obtain ⟨g,hg,hgk⟩ := (ho.and ((quasiMeasurePreserving_mul_right m k).ae ho)).exists
  have eq : g • (k • w) = g • w := by
    rw [←mul_smul,←hgk,mul_smul,hk,hg]
  exact (MulAction.injective g) eq

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory MeasureTheory.Measure Function Filter Set

noncomputable section

variable {H X : Type*} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H]
  {m : Measure H} [SFinite m] [m.IsMulLeftInvariant] [NeZero m]
  [MeasurableSpace X] [MulAction H X] [MeasurableSMul₂ H X]
  {μ : Measure X} [SFinite μ] [NeZero μ]

/-- Every orbit parametrization of a transitive measure preserving action
has exactly the invariant measure class. Haar measure may be infinite. -/
theorem homogeneous_orbit_ae_iff (x : X) (htr : ∀ y : X, ∃ k : H, k • x = y)
    (hp : ∀ k : H, MeasurePreserving (fun y : X => k • y) μ μ)
    (s : Set X) (hs : MeasurableSet s) :
    (∀ᵐ k ∂m, k • x ∈ s) ↔ ∀ᵐ y ∂μ, y ∈ s := by
  have move (y : X) (k : H) (hy : ∀ᵐ g ∂m, g • y ∈ s) : ∀ᵐ g ∂m, g • (k • y) ∈ s := by
    filter_upwards [(quasiMeasurePreserving_mul_right m k).ae hy] with g hg
    simpa only [mul_smul] using hg
  have ht (y : X) : (∀ᵐ g ∂m, g • x ∈ s) ↔ ∀ᵐ g ∂m, g • y ∈ s := by
    obtain ⟨k,rfl⟩ := htr y
    exact ⟨move x k,fun h => by simpa only [inv_smul_smul] using move (k • x) k⁻¹ h⟩
  have hf : (∀ᵐ g ∂m, ∀ᵐ y ∂μ, g • y ∈ s) ↔ ∀ᵐ y ∂μ, ∀ᵐ g ∂m, g • y ∈ s :=
    ae_ae_comm (p := fun (g : H) (y : X) => g • y ∈ s) (hs.preimage (measurable_fst.smul measurable_snd))
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (hf.mpr (ae_of_all _ fun y => (ht y).mp h)).exists
    filter_upwards [(hp k⁻¹).quasiMeasurePreserving.ae hk] with y hy
    simpa only [smul_inv_smul] using hy
  · intro h
    obtain ⟨y,hy⟩ := (hf.mp (ae_of_all _ fun k => (hp k).quasiMeasurePreserving.ae h)).exists
    exact (ht y).mpr hy

theorem homogeneous_orbit_quasiMeasurePreserving (x : X) (htr : ∀ y : X, ∃ k : H, k • x = y)
    (hp : ∀ k : H, MeasurePreserving (fun y : X => k • y) μ μ) :
    QuasiMeasurePreserving (fun g : H => g • x) m μ := by
  have hm : Measurable (fun g : H => g • x) := measurable_id.smul measurable_const
  refine ⟨hm.aemeasurable,AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply hm hs,measure_eq_zero_iff_ae_notMem]
  exact (homogeneous_orbit_ae_iff x htr hp sᶜ hs.compl).mpr (measure_eq_zero_iff_ae_notMem.mp h0)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set Topology

noncomputable section

variable {H X W : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H]
  (m : Measure H) [SFinite m] [m.IsMulLeftInvariant] [NeZero m]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction H X] [MeasurableSMul₂ H X]
  {μ : Measure X} [SFinite μ] [NeZero μ]
  [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] [MeasurableEq W]
  [MulAction H W] [ContinuousSMul H W] [MeasurableSMul₂ H W]

include m in
/-- Over a transitive base with its quotient topology, a measurable
equivariant section into a strict continuous model has a continuous,
everywhere equivariant version. Only a separate conull set for each group
element is needed. -/
theorem continuous_version_of_homogeneous_equivariance (x : X)
    (hx : IsQuotientMap (fun g : H => g • x))
    (hp : ∀ k : H, MeasurePreserving (fun y : X => k • y) μ μ)
    (a : X → W) (ha : Measurable a) (he : ∀ k : H, ∀ᵐ y ∂μ, a (k • y) = k • a y) :
    ∃ f : C(X,W), (∀ g : H, ∀ y, f (g • y) = g • f y) ∧ a =ᵐ[μ] f := by
  have hs : ∀ y : X, ∃ k : H, k • x = y := hx.surjective
  have hq := homogeneous_orbit_quasiMeasurePreserving (m := m) x hs hp
  obtain ⟨w,ho,hw⟩ := ae_equivariant_homogeneous_orbit x hq (measurable_id.smul measurable_const) a ha he
  choose s hs' using hs
  let f (y : X) := s y • w
  have hf (g : H) : f (g • x) = g • w := by
    let l := s (g • x)
    have hl : (g⁻¹*l) • x = x := by rw [mul_smul,show l • x = g • x from hs' _,inv_smul_smul]
    calc
      f (g • x) = g • ((g⁻¹*l) • w) := by rw [smul_smul,mul_inv_cancel_left]
      _ = g • w := congrArg (fun z => g • z) (hw _ hl)
  have hc : Continuous f := hx.continuous_iff.mpr (by
    have eq : f ∘ (fun g : H => g • x) = (fun g : H => g • w) := funext hf
    rw [eq]
    exact continuous_id.smul continuous_const)
  refine ⟨⟨f,hc⟩,?_,?_⟩
  · intro g y
    obtain ⟨k,rfl⟩ := hx.surjective y
    change f (g • (k • x)) = g • f (k • x)
    rw [←mul_smul,hf,hf,mul_smul]
  · apply (homogeneous_orbit_ae_iff (m := m) x hx.surjective hp {y | a y = f y} (measurableSet_eq_fun ha hc.measurable)).mp
    exact ho.mono fun g hg => hg.trans (hf g).symm

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Topology Set

noncomputable section

variable {H X W : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H]
  (m : Measure H) [SFinite m] [m.IsMulLeftInvariant] [NeZero m]
  [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [MeasurableEq X]
  [MulAction H X] [MeasurableSMul₂ H X] {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
  [TopologicalSpace W] [T2Space W] [MeasurableSpace W] [BorelSpace W] [MeasurableEq W]
  [MulAction H W] [ContinuousSMul H W] [MeasurableSMul₂ H W]
  {ν : Measure W} [ν.IsOpenPosMeasure]

include m in
/-- A continuous factor onto a homogeneous base, invertible in measure,
is an equivariant homeomorphism on its full-support models. The inverse
need only be initially measurable; its equivariance follows from the
factor and preservation of the law by each group element. -/
theorem homeomorph_of_ae_homogeneous_factor (x : X) (hx : IsQuotientMap (fun g : H => g • x))
    (hp : ∀ g : H, MeasurePreserving (fun y : X => g • y) μ μ)
    (hv : ∀ g : H, MeasurePreserving (fun w : W => g • w) ν ν)
    (π : C(W,X)) (hπ : MeasurePreserving π ν μ) (hπg : ∀ g : H, ∀ y, π (g • y) = g • π y)
    (a : X → W) (ha : Measurable a) (hleft : a ∘ π =ᵐ[ν] id) :
    ∃ e : W ≃ₜ X, (∀ w, e w = π w) ∧ (∀ g : H, ∀ y, e.symm (g • y) = g • e.symm y) ∧ a =ᵐ[μ] e.symm := by
  have he (g : H) : ∀ᵐ y ∂μ, a (g • y) = g • a y := by
    apply ae_eq_of_comp_cover hπ (ha.comp (measurable_const.smul measurable_id)) (measurable_const.smul ha)
    filter_upwards [hleft,(hv g).quasiMeasurePreserving.ae hleft] with w hw hgw
    change a (g • π w) = g • a (π w)
    rw [←hπg]
    exact hgw.trans (congrArg (fun z => g • z) hw.symm)
  obtain ⟨f,hf,haf⟩ := continuous_version_of_homogeneous_equivariance m x hx hp a ha he
  have fl : f ∘ π =ᵐ[ν] id := (hπ.quasiMeasurePreserving.ae_eq_comp haf.symm).trans hleft
  have fl' : f ∘ π = id := Measure.eq_of_ae_eq fl (f.continuous.comp π.continuous) continuous_id
  have fr : π ∘ f =ᵐ[μ] id := by
    apply ae_eq_of_comp_cover hπ (π.measurable.comp f.measurable) measurable_id
    exact fl.fun_comp π
  have fr' : π ∘ f = id := Measure.eq_of_ae_eq fr (π.continuous.comp f.continuous) continuous_id
  let e : W ≃ₜ X := {
    toFun := π
    invFun := f
    left_inv := congrFun fl'
    right_inv := congrFun fr'
    continuous_toFun := π.continuous
    continuous_invFun := f.continuous }
  exact ⟨e,fun _ => rfl,hf,haf⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Topology MeasureTheory MulAction

noncomputable section

variable {H U K : Type*} [Group H] [Group U] [MulAction H K] [MulAction U K] [SMulCommClass H U K]

/-- An action commuting with the vertical action descends strictly to
the actual space of vertical point orbits. -/
def commutingOrbitMove (g : H) : orbitRel.Quotient U K → orbitRel.Quotient U K :=
  Quotient.map (fun k : K => g • k) (by
    rintro x y ⟨u,hu⟩
    exact ⟨u,(smul_comm g u y).symm.trans (congrArg (fun z : K => g • z) hu)⟩)

abbrev commutingOrbitAction : MulAction H (orbitRel.Quotient U K) where
  smul := commutingOrbitMove
  one_smul z := Quotient.inductionOn z (fun k => congrArg (Quotient.mk (orbitRel U K)) (one_smul H k))
  mul_smul g h z := Quotient.inductionOn z (fun k => congrArg (Quotient.mk (orbitRel U K)) (mul_smul g h k))

local instance : MulAction H (orbitRel.Quotient U K) := commutingOrbitAction

variable [TopologicalSpace H] [TopologicalSpace K] [ContinuousSMul H K] [ContinuousConstSMul U K]

theorem continuous_commutingOrbitAction : ContinuousSMul H (orbitRel.Quotient U K) := by
  refine ⟨?_⟩
  have hq := (IsOpenQuotientMap.id (X := H)).prodMap (MulAction.isOpenQuotientMap_quotientMk (Γ := U) (T := K))
  apply hq.isQuotientMap.continuous_iff.mpr
  exact continuous_quot_mk.comp (continuous_fst.smul continuous_snd)

/-- Descend a continuous map constant on every vertical orbit to the
topological orbit quotient, retaining its values on all representatives. -/
def continuousOrbitFactor {Y : Type*} [TopologicalSpace Y] (p : C(K,Y)) (hp : ∀ (u : U) k, p (u • k) = p k) :
    C(orbitRel.Quotient U K,Y) where
  toFun := Quotient.lift p (by rintro x y ⟨u,hu⟩; exact hu ▸ hp u y)
  continuous_toFun := continuous_quot_lift _ p.continuous

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {X U W : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [Group U] [MetricSpace U] [IsTopologicalGroup U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
  [MeasurableSpace W] [MeasurableEq W] {ν : Measure W}

/-- Projecting the measurable torus model to the vertical orbit space gives
an actual measurable inverse to the base map modulo its law. -/
theorem ae_inverse_from_haar_fibers (p : W → X) (hp : Measurable p) (a : X × U → W)
    (ha : MeasurePreserving a (μ.prod (compactHaarProbability U)) ν)
    (hbase : ∀ᵐ z ∂μ.prod (compactHaarProbability U), p (a z) = z.1)
    (hv : ∀ u, ∀ᵐ z ∂μ.prod (compactHaarProbability U), a (fiberRight u z) = a z) :
    ∃ b : X → W, Measurable b ∧ b ∘ p =ᵐ[ν] id := by
  obtain ⟨b,hb,he⟩ := exists_base_of_right_invariant a ha.measurable hv
  refine ⟨b,hb,ae_eq_of_comp_cover ha (hb.comp hp) measurable_id ?_⟩
  filter_upwards [hbase,he] with z hz hz'
  exact (congrArg b hz).trans hz'.symm

section Algebra

variable {H Y V Z : Type*} [Group H] [Group V] [MulAction H Y] [MulAction H Z] [MulAction V Y]

/-- Transitivity on the quotient and vertical transitivity on each fiber
give transitivity of the whole action. -/
theorem transitive_of_vertical_fibers (q : Y → Z) (j : V →* H)
    (hq : ∀ g : H, ∀ y, q (g • y) = g • q y)
    (hj : ∀ u : V, ∀ y : Y, j u • y = u • y)
    (hb : ∀ z z' : Z, ∃ h : H, h • z = z')
    (hV : ∀ y y' : Y, q y = q y' → ∃ u : V, u • y = y') :
    ∀ y y' : Y, ∃ h : H, h • y = y' := by
  intro y y'
  obtain ⟨g,hg⟩ := hb (q y) (q y')
  obtain ⟨u,hu⟩ := hV (g • y) y' ((hq g y).trans hg)
  exact ⟨j u*g,by rw [mul_smul,hj,hu]⟩

/-- In a transitive strict model, measured faithfulness of a central
fiber action implies freeness at every point. -/
theorem central_fiber_action_free [MeasurableSpace Y] (νY : Measure Y)
    (ht : ∀ y y' : Y, ∃ g : H, g • y = y') (hc : ∀ u : V, ∀ g : H, ∀ y : Y, u • (g • y) = g • (u • y))
    (hfaith : ∀ u : V, (∀ᵐ y ∂νY, u • y = y) → u = 1) :
    ∀ u : V, ∀ y : Y, u • y = y → u = 1 := by
  intro u y hu
  apply hfaith
  apply ae_of_all
  intro z
  obtain ⟨g,rfl⟩ := ht y z
  rw [hc,hu]

end Algebra

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function Filter Topology MeasureTheory MulAction

noncomputable section

variable {G K Y U : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group U] [MetricSpace U] [CompactSpace U] [IsTopologicalGroup U] [MeasurableSpace U] [BorelSpace U]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace K] [T2Space K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  [MulAction G Y] [ContinuousSMul G Y] [MulAction G K] [ContinuousSMul G K]
  [MulAction U K] [ContinuousSMul U K] [SMulCommClass G U K]
  {η : Measure Y} [IsProbabilityMeasure η] [η.IsOpenPosMeasure]
  {ν : Measure K} [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]

omit [IsProbabilityMeasure ν] in
/-- Over a transitive continuous base, each fiber in the actual strict
compact model is a single compact vertical orbit. This conclusion is
pointwise; the input coding of the Haar fibers is only equivariant a.e. -/
theorem fibers_eq_vertical_orbits_of_haar_code (m : Measure G) [SFinite m] [m.IsMulLeftInvariant] [NeZero m]
    (y₀ : Y) (hy₀ : IsQuotientMap (fun g : G => g • y₀)) (hy : ∀ g : G, MeasurePreserving (fun y : Y => g • y) η η)
    (hk : ∀ g : G, MeasurePreserving (fun z : K => g • z) ν ν)
    (p : C(K,Y)) (hp : MeasurePreserving p ν η) (hpg : ∀ (g : G) z, p (g • z) = g • p z)
    (hpU : ∀ (u : U) z, p (u • z) = p z) (b : Y × U → K) (hb : MeasurePreserving b (η.prod (compactHaarProbability U)) ν)
    (hbp : ∀ᵐ z ∂η.prod (compactHaarProbability U), p (b z) = z.1)
    (hbu : ∀ u : U, ∀ᵐ z ∂η.prod (compactHaarProbability U), b (fiberRight u z) = u • b z) :
    ∀ k l : K, p k = p l ↔ ∃ u : U, u • k = l := by
  let Q := orbitRel.Quotient U K
  let _ : ProperSMul U K := ⟨(continuous_smul.prodMk continuous_snd).isProperMap⟩
  let _ : SecondCountableTopology Q := ContinuousConstSMul.secondCountableTopology
  let _ : MeasurableSpace Q := borel _
  let _ : BorelSpace Q := ⟨rfl⟩
  let _ : MulAction G Q := commutingOrbitAction
  let _ : ContinuousSMul G Q := continuous_commutingOrbitAction
  let q : K → Q := Quotient.mk (orbitRel U K)
  have hq : Continuous q := continuous_quot_mk
  let ξ := ν.map q
  let _ : ξ.IsOpenPosMeasure := hq.isOpenPosMeasure_map (μ := ν) Quot.mk_surjective
  have hqc : MeasurePreserving q ν ξ := ⟨hq.measurable,rfl⟩
  let f := continuousOrbitFactor p hpU
  have hfg (g : G) (z : Q) : f (g • z) = g • f z :=
    Quotient.inductionOn z (hpg g)
  have hqg (g : G) : MeasurePreserving (fun z : Q => g • z) ξ ξ := by
    refine ⟨(continuous_const_smul g).measurable,?_⟩
    change (ν.map q).map (fun z : Q => g • z) = ν.map q
    rw [Measure.map_map (continuous_const_smul g).measurable hq.measurable]
    exact (Measure.map_map hq.measurable (hk g).measurable).symm.trans (congrArg (Measure.map q) (hk g).map_eq)
  have hf : MeasurePreserving f ξ η := ⟨f.measurable,(Measure.map_map f.measurable hq.measurable).trans hp.map_eq⟩
  have horb (u : U) : ∀ᵐ z ∂η.prod (compactHaarProbability U), (q ∘ b) (fiberRight u z) = (q ∘ b) z := by
    filter_upwards [hbu u] with z hz
    exact (congrArg q hz).trans orbitRel.Quotient.quotient_smul_eq
  obtain ⟨r,hr,hle⟩ := ae_inverse_from_haar_fibers f f.measurable (q ∘ b) (hqc.comp hb) hbp horb
  obtain ⟨e,he,_,_⟩ := homeomorph_of_ae_homogeneous_factor m y₀ hy₀ hy hqg f hf hfg r hr hle
  intro k l
  refine ⟨fun h => ?_,by rintro ⟨u,rfl⟩; exact (hpU u k).symm⟩
  have heq : q l = q k := e.injective ((he (q l)).trans (h.symm.trans (he (q k)).symm))
  exact Quotient.exact heq

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Filter Topology MeasureTheory MulAction

noncomputable section

variable {H Y U : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  [CommGroup U] [MetricSpace U] [CompactSpace U] [IsTopologicalGroup U] [MeasurableSpace U] [BorelSpace U]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [MulAction H Y] [ContinuousSMul H Y] {η : Measure Y} [IsProbabilityMeasure η] [η.IsOpenPosMeasure]

/-- A central Haar fiber over a transitive base becomes a free, genuinely
transitive fiber in the compact realization, at every point. -/
theorem RelativeCompactOrbitModel.homogeneous_haar_fibers (m : Measure H) [SFinite m] [m.IsMulLeftInvariant] [NeZero m]
    (y₀ : Y) (hbase : IsQuotientMap (fun h : H => h • y₀))
    (hy : ∀ h : H, MeasurePreserving (fun y : Y => h • y) η η)
    (A : MeasuredGroupRepresentatives H (Y × U) (η.prod (compactHaarProbability U)))
    (j : U →* H) (hj : Continuous j) (hc : ∀ (g : H) u, Commute g (j u))
    (hjy : ∀ (u : U) (y : Y), j u • y = y)
    (hjx : ∀ u : U, A.act (j u) =ᵐ[η.prod (compactHaarProbability U)] fiberRight u)
    (E : RelativeCompactOrbitModel A Prod.fst η) :
    (∀ k l : E.Space, E.project k = E.project l ↔ ∃ u : U, j u • k = l) ∧
    (∀ k l : E.Space, ∃ h : H, h • k = l) ∧
    ∀ (u : U) (k : E.Space), j u • k = k → u = 1 := by
  let _ : MulAction U E.Space := MulAction.compHom E.Space j
  let _ : ContinuousSMul U E.Space := ⟨(hj.comp continuous_fst).smul continuous_snd⟩
  let _ : SMulCommClass H U E.Space := ⟨fun g u k => by
    change g • (j u • k) = j u • (g • k)
    rw [←mul_smul,←mul_smul,(hc g u).eq]⟩
  have hbu (u : U) : ∀ᵐ z ∂η.prod (compactHaarProbability U), E.code (fiberRight u z) = u • E.code z := by
    filter_upwards [hjx u,E.equivariant (j u)] with z h₁ h₂
    exact (congrArg E.code h₁.symm).trans h₂
  have hf := fibers_eq_vertical_orbits_of_haar_code m y₀ hbase hy E.invariant E.project E.project_law E.project_equivariant
    (fun (u : U) k => (E.project_equivariant (j u) k).trans (hjy u _)) E.code E.preserves E.project_code hbu
  have ht := transitive_of_vertical_fibers E.project j E.project_equivariant (fun _ _ => rfl)
    (fun y z => by
      obtain ⟨g,rfl⟩ := hbase.surjective y
      obtain ⟨h,rfl⟩ := hbase.surjective z
      exact ⟨h*g⁻¹,by rw [mul_smul,inv_smul_smul]⟩)
    (fun k l => (hf k l).mp)
  refine ⟨hf,ht,central_fiber_action_free E.law ht (fun u g k => (smul_comm g u k).symm) ?_⟩
  intro u hu
  have hfix : ∀ᵐ z ∂η.prod (compactHaarProbability U), fiberRight u z = z := by
    filter_upwards [E.preserves.quasiMeasurePreserving.ae hu,hbu u,E.decode,
      (measurePreserving_fiberRight (η := η) u).quasiMeasurePreserving.ae E.decode] with z hk hc hd hv
    exact hv.symm.trans ((congrArg E.readout (hc.trans hk)).trans hd)
  obtain ⟨z,hz⟩ := hfix.exists
  exact mul_left_cancel ((congrArg Prod.snd hz).trans (mul_one z.2).symm)

end

end OddLogChowla

end
