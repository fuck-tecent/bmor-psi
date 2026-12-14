import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofHaarCoordinateCover
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofPoweredPairLawInvariance
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSignedSquareCoboundary
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantProductTests
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCornerFactorMaps
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Function.AEEqFun.DomAct
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.Tactic.Group

section

namespace OddLogChowla

open MeasureTheory Set Filter Function TopologicalSpace

noncomputable section

variable {G X : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- An ergodic family of rotation coordinates is distributed as a single
Haar coset of the closure of the powers of its frequency. Translation
back to the subgroup gives the actual Haar factor map. -/
theorem rotation_coordinate_haar (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    (a : G) {p : X → G} (hp : Measurable p) (ht : ∀ᵐ x ∂μ, p (T.shift 1 x) = a * p x) :
    let H := (Subgroup.zpowers a).topologicalClosure
    let hH := (Subgroup.zpowers a).isClosed_topologicalClosure
    let t : H := ⟨a,(Subgroup.zpowers a).le_topologicalClosure (Subgroup.mem_zpowers a)⟩
    ∃ (v : G) (b : X → H), MeasurePreserving b μ (closedSubgroupHaar H hH) ∧
      (∀ᵐ x ∂μ, p x = (b x : G)*v) ∧ (∀ᵐ x ∂μ, b (T.shift 1 x) = t*b x) := by
  let H := (Subgroup.zpowers a).topologicalClosure
  have hH : IsClosed (H : Set G) := (Subgroup.zpowers a).isClosed_topologicalClosure
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let t : H := ⟨a,(Subgroup.zpowers a).le_topologicalClosure (Subgroup.mem_zpowers a)⟩
  let ν := μ.map p
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  let ω : ProbabilityMeasure G := ⟨ν,inferInstance⟩
  let : MulAction G (ProbabilityMeasure G) := probabilityPushAction
  let : ContinuousSMul G (ProbabilityMeasure G) := continuous_probabilityPushAction
  let B := MulAction.stabilizer G ω
  have hB : IsClosed (B : Set G) := isClosed_eq (continuous_id.smul continuous_const) continuous_const
  have ha : a ∈ B := by
    apply ProbabilityMeasure.toMeasure_injective
    change (μ.map p).map (fun z => a*z) = μ.map p
    have he : (fun z => a*z) ∘ p =ᵐ[μ] p ∘ T.shift 1 := ht.mono fun _ hx => hx.symm
    rw [Measure.map_map (measurable_const_mul a) hp,Measure.map_congr he,
      ←Measure.map_map hp (T.preserves 1).measurable,(T.preserves 1).map_eq]
  have hle : H ≤ B := (Subgroup.zpowers a).topologicalClosure_minimal (Subgroup.zpowers_le.mpr ha) hB
  have horb : ∀ᵐ x ∂μ, p (T.shift 1 x) ∈ MulAction.orbit H (p x) := ht.mono fun _ hx => ⟨t,hx.symm⟩
  obtain ⟨v,b,hb,hpval⟩ := exists_ergodic_orbit_gauge (G := H) hE hp horb
  let q (g : H) := (g : G)*v
  have hq : MeasurableEmbedding q :=
    (MeasurableEquiv.mulRight v).measurableEmbedding.comp (MeasurableEmbedding.subtype_coe hH.measurableSet)
  have hs : ∀ᵐ z ∂ν, z ∈ MulAction.orbit H v := by
    have hO : IsClosed (MulAction.orbit H v) := (isCompact_range (continuous_id.smul (continuous_const (y := v)))).isClosed
    apply (ae_map_iff hp.aemeasurable hO.measurableSet).mpr
    exact hpval.mono fun x hx => ⟨b x,hx.symm⟩
  have heq := eq_haar_orbit_of_invariant (G := H) ν v hs (fun g => congrArg ProbabilityMeasure.toMeasure (hle g.property))
  have hfactor : MeasurePreserving b μ (closedSubgroupHaar H hH) := by
    refine ⟨hb,hq.map_injective ?_⟩
    rw [Measure.map_map hq.measurable hb]
    have he : q ∘ b =ᵐ[μ] p := hpval.mono fun _ hx => hx.symm
    exact (Measure.map_congr he).trans heq
  refine ⟨v,b,hfactor,hpval,?_⟩
  filter_upwards [ht,hpval,(T.preserves 1).quasiMeasurePreserving.ae hpval] with x hx hz hw
  apply hq.injective
  change (b (T.shift 1 x) : G)*v = (a*(b x : G))*v
  change p x = (b x : G)*v at hz
  change p (T.shift 1 x) = (b (T.shift 1 x) : G)*v at hw
  rw [←hw,hx,hz,mul_assoc]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory TopologicalSpace Set Filter Function

noncomputable section

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A countable family of eigenphases generates the entire order-one
system modulo null sets. Countability follows from separability of L²
and is independent of a choice of spectral multiplicity coordinates. -/
theorem countable_kronecker_coordinates (T : StationaryIntAction X μ)
    (hE : Ergodic (T.shift 1) μ) (hK : cornerFactor 2 T = mX) :
    ∃ (a : ℕ → Circle) (p : X → ℕ → Circle), Measurable p ∧
      (∀ᵐ x ∂μ, p (T.shift 1 x) = a * p x) ∧
      ∀ v : Lp ℂ 2 μ, AEStronglyMeasurable[(inferInstance : MeasurableSpace (ℕ → Circle)).comap p] v μ := by
  let U := pullComplex (T.preserves 1)
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp ℂ 2 μ) := inferInstance
  let Z := {v : Lp ℂ 2 μ | ∃ c : ℂ, U v = c • v}
  obtain ⟨s,hs,hsub,hd⟩ := exists_countable_dense_subset Z
  have hne : s.Nonempty := by
    by_contra h
    have h0 := hd (show (0 : Lp ℂ 2 μ) ∈ Z from ⟨1,by simp⟩)
    rw [Set.not_nonempty_iff_eq_empty.mp h,closure_empty] at h0
    exact h0
  have : Countable s := hs.to_subtype
  have : Nonempty s := hne.to_subtype
  obtain ⟨e,he⟩ := exists_surjective_nat s
  let v (n : ℕ) : Lp ℂ 2 μ := (e n).val
  have phase (n : ℕ) : ∃ (a : Circle) (r : ℝ) (u : X → Circle), Measurable u ∧
      (∀ᵐ x ∂μ, v n x = (r : ℂ) * (u x : ℂ)) ∧ ∀ᵐ x ∂μ, u (T.shift 1 x) = a * u x := by
    by_cases hzero : v n = 0
    · exact ⟨1,0,fun _ => 1,measurable_const,by simp [hzero],by simp⟩
    obtain ⟨c,hc⟩ := hsub (e n).property
    obtain ⟨a,r,u,_,_,hu,hv,ht⟩ := koopman_eigenvector_phase T hE (v n) hzero c hc
    exact ⟨a,r,u,hu,hv,ht⟩
  choose a r u hu hv ht using phase
  let p (x : X) (n : ℕ) := u n x
  let m := (inferInstance : MeasurableSpace (ℕ → Circle)).comap p
  let : MeasurableSpace X := mX
  have hp : Measurable p := Measurable.of_eval hu
  refine ⟨a,p,hp,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr ht] with x hx
    exact funext (hx : ∀ n, u n (T.shift 1 x) = a n * u n x)
  · let N := lpMeas ℂ ℂ m 2 μ
    have hcl : IsClosed (N : Set (Lp ℂ 2 μ)) := isClosed_aestronglyMeasurable hp.comap_le
    have hsN : s ⊆ N := by
      intro w hw
      obtain ⟨n,hen⟩ := he ⟨w,hw⟩
      have hev : v n = w := congrArg Subtype.val hen
      rw [←hev]
      apply mem_lpMeas_iff_aestronglyMeasurable.mpr
      have hmp : Measurable[m] p := Measurable.of_comap_le le_rfl
      have hmn : Measurable[m] (u n) := (measurable_pi_apply n).comp hmp
      exact ((measurable_const.mul (measurable_subtype_coe.comp hmn)).stronglyMeasurable.aestronglyMeasurable).congr
        ((hv n).mono fun _ hx => hx.symm)
    have hspan : koopmanEigenSpan T ≤ N := by
      apply Submodule.topologicalClosure_minimal _ _ hcl
      apply iSup_le
      intro c w hw
      exact hcl.closure_subset_iff.mpr hsN (hd ⟨c,Module.End.mem_eigenspace_iff.mp hw⟩)
    intro w
    apply mem_lpMeas_iff_aestronglyMeasurable.mp (hspan ?_)
    rw [←kronecker_corner_eq_eigenSpan T hE,hK]
    exact mem_lpMeas_self μ w

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function

noncomputable section

variable {X Y : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [mY : MeasurableSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- If every square-integrable observable is measurable modulo null
sets in a factor, then the factor map admits a measurable left inverse
modulo null sets. A bounded injective real test suffices. -/
theorem spatial_inverse_of_full_lp {p : X → Y}
    (h : ∀ v : Lp ℂ 2 μ, AEStronglyMeasurable[mY.comap p] v μ) :
    ∃ r : Y → X, Measurable r ∧ r ∘ p =ᵐ[μ] id := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let e := embeddingReal X
  have he := measurableEmbedding_embeddingReal X
  let U (x : X) := (Real.arctan (e x) : ℂ)
  have hm : Measurable U := Complex.continuous_ofReal.measurable.comp (Real.continuous_arctan.measurable.comp he.measurable)
  have hi : MemLp U 2 μ := MemLp.of_bound hm.aestronglyMeasurable (Real.pi/2) (ae_of_all _ fun x => by
    change ‖(Real.arctan (e x) : ℂ)‖ ≤ Real.pi/2
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩)
  have hU : AEStronglyMeasurable[mY.comap p] U μ := (h (hi.toLp U)).congr hi.coeFn_toLp
  obtain ⟨b,hb,heq⟩ := hU.stronglyMeasurable_mk.measurable.exists_eq_measurable_comp
  obtain ⟨r,hr,hleft⟩ := he.exists_measurable_extend (measurable_id : Measurable (id : X → X)) (fun _ => inferInstance)
  have htan : Measurable Real.tan := by
    change Measurable (fun x : ℝ => Real.tan x)
    simp_rw [Real.tan_eq_sin_div_cos]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  refine ⟨fun y => r (Real.tan (b y).re),hr.comp (htan.comp (Complex.continuous_re.measurable.comp hb)),?_⟩
  filter_upwards [hU.ae_eq_mk] with x hx
  have hv : U x = b (p x) := hx.trans (congrFun heq x)
  change r (Real.tan (b (p x)).re) = x
  rw [←hv]
  change r (Real.tan (Real.arctan (e x))) = x
  rw [Real.tan_arctan]
  exact congrFun hleft x

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory TopologicalSpace Set Function Filter

noncomputable section

variable {G X : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [mX : MeasurableSpace X] {μ : Measure X}

/-- Haar rotation as a strict signed action. -/
def haarRotation (a : G) : StationaryIntAction G (compactHaarProbability G) where
  shift k x := a^k*x
  shift_zero x := by simp
  shift_add k l x := by rw [zpow_add,mul_assoc]
  preserves k := measurePreserving_mul_left _ _

/-- Integer powers of the distinguished generator are dense in their
closed subgroup, including the finite and the trivial cases. -/
theorem dense_closed_cyclic_generator (a : G) :
    let H := (Subgroup.zpowers a).topologicalClosure
    let t : H := ⟨a,(Subgroup.zpowers a).le_topologicalClosure (Subgroup.mem_zpowers a)⟩
    DenseRange (fun n : ℤ => t^n) := by
  let H := (Subgroup.zpowers a).topologicalClosure
  let t : H := ⟨a,(Subgroup.zpowers a).le_topologicalClosure (Subgroup.mem_zpowers a)⟩
  change DenseRange (fun n : ℤ => t^n)
  intro x
  apply closure_subtype.mpr
  change (x : G) ∈ closure (Subtype.val '' range (fun n : ℤ => t^n))
  rw [←Set.range_comp]
  exact x.property

def rotationPowerCocycle (T : StationaryIntAction X μ) (a : G) : StrictFactorCocycle T mX G where
  val n _ := a^n
  measurable _ := measurable_const
  add k l _ := by rw [zpow_add,mul_comm]

variable [StandardBorelSpace X] [IsProbabilityMeasure μ]

/-- A spatial Haar rotation model of the entire supplied system,
with almost-sure inverse maps for the original and Haar laws. -/
structure KroneckerRotationModel (T : StationaryIntAction X μ) where
  Group : Type
  [commGroup : CommGroup Group]
  [metric : MetricSpace Group]
  [topGroup : IsTopologicalGroup Group]
  [compact : CompactSpace Group]
  [measurable : MeasurableSpace Group]
  [borel : BorelSpace Group]
  generator : Group
  dense : DenseRange (fun n : ℤ => generator^n)
  code : X → Group
  readout : Group → X
  projects : MeasurePreserving code μ (compactHaarProbability Group)
  lifts : MeasurePreserving readout (compactHaarProbability Group) μ
  decode : readout ∘ code =ᵐ[μ] id
  encode : code ∘ readout =ᵐ[compactHaarProbability Group] id
  time : ∀ᵐ x ∂μ, ∀ k : ℤ, code (T.shift k x) = generator^k*code x

instance KroneckerRotationModel.commGroupInstance.{proofLevel1} :
    {X : Type proofLevel1} → [_mX : MeasurableSpace X] → {μ : MeasureTheory.Measure X} → {T : StationaryIntAction X μ} → (self : KroneckerRotationModel T) → CommGroup self.Group := @KroneckerRotationModel.commGroup
instance KroneckerRotationModel.metricInstance.{proofLevel1} :
    {X : Type proofLevel1} → [_mX : MeasurableSpace X] → {μ : MeasureTheory.Measure X} → {T : StationaryIntAction X μ} → (self : KroneckerRotationModel T) → MetricSpace self.Group := @KroneckerRotationModel.metric
instance KroneckerRotationModel.topGroupInstance.{proofLevel1} :
    ∀ {X : Type proofLevel1} [_mX : MeasurableSpace X] {μ : MeasureTheory.Measure X} {T : StationaryIntAction X μ} (self : KroneckerRotationModel T), IsTopologicalGroup self.Group := @KroneckerRotationModel.topGroup
instance KroneckerRotationModel.compactInstance.{proofLevel1} :
    ∀ {X : Type proofLevel1} [_mX : MeasurableSpace X] {μ : MeasureTheory.Measure X} {T : StationaryIntAction X μ} (self : KroneckerRotationModel T), CompactSpace self.Group := @KroneckerRotationModel.compact
instance KroneckerRotationModel.measurableInstance.{proofLevel1} :
    {X : Type proofLevel1} → [_mX : MeasurableSpace X] → {μ : MeasureTheory.Measure X} → {T : StationaryIntAction X μ} → (self : KroneckerRotationModel T) → MeasurableSpace self.Group := @KroneckerRotationModel.measurable
instance KroneckerRotationModel.borelInstance.{proofLevel1} :
    ∀ {X : Type proofLevel1} [_mX : MeasurableSpace X] {μ : MeasureTheory.Measure X} {T : StationaryIntAction X μ} (self : KroneckerRotationModel T), BorelSpace self.Group := @KroneckerRotationModel.borel

theorem kronecker_rotation_model (T : StationaryIntAction X μ)
    (hE : Ergodic (T.shift 1) μ) (hK : cornerFactor 2 T = mX) : Nonempty (KroneckerRotationModel T) := by
  obtain ⟨a,p,hp,ht,hfull⟩ := countable_kronecker_coordinates T hE hK
  obtain ⟨r,hr,hleft⟩ := spatial_inverse_of_full_lp hfull
  let : MetricSpace (ℕ → Circle) := TopologicalSpace.metrizableSpaceMetric _
  let H := (Subgroup.zpowers a).topologicalClosure
  have hH : IsClosed (H : Set (ℕ → Circle)) := (Subgroup.zpowers a).isClosed_topologicalClosure
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let t : H := ⟨a,(Subgroup.zpowers a).le_topologicalClosure (Subgroup.mem_zpowers a)⟩
  obtain ⟨v,b,hb,he,htb⟩ := rotation_coordinate_haar T hE a hp ht
  let q (g : H) := (g : ℕ → Circle)*v
  have hq : Measurable q := measurable_subtype_coe.mul measurable_const
  let u := r ∘ q
  have hu : Measurable u := hr.comp hq
  have hlu : u ∘ b =ᵐ[μ] id := by
    filter_upwards [hleft,he] with x h₁ h₂
    change r (q (b x)) = x
    exact (congrArg r h₂.symm).trans h₁
  have hb' : MeasurePreserving b μ (compactHaarProbability H) := hb
  have hs : ∀ᵐ x ∂μ, b (T.shift 1 x) = (rotationPowerCocycle T t).val 1 x*b x := by
    simpa [rotationPowerCocycle] using htb
  exact ⟨{
    Group := H
    generator := t
    dense := dense_closed_cyclic_generator a
    code := b
    readout := u
    projects := hb'
    lifts := measurePreserving_ae_inverse hb' hu hlu
    decode := hlu
    encode := ae_right_inverse_of_ae_left hb' hu hlu
    time := (rotationPowerCocycle T t).transfer_all_times b hs }⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function

noncomputable section

variable (G B : Type*) [CommGroup G] [MetricSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]

/-- Measurable fiber translations identified under Haar almost-everywhere equality. -/
abbrev HaarPhase := G →ₘ[compactHaarProbability G] B

/-- Pullback along translation on the abelian base acts by group automorphisms. -/
def haarPhaseAction : G →* MulAut (HaarPhase G B) :=
  (MulDistribMulAction.toMulAut Gᵈᵐᵃ (HaarPhase G B)).comp
    { toFun := DomMulAct.mk, map_one' := DomMulAct.mk_one,
      map_mul' := fun r s => by rw [mul_comm r s,DomMulAct.mk_mul] }

/-- A motion records a base translation and a measurable vertical multiplier. -/
abbrev HaarPhaseMotion := SemidirectProduct (HaarPhase G B) G (haarPhaseAction G B)

theorem haarPhaseAction_ae (s : G) (b : HaarPhase G B) :
    haarPhaseAction G B s b =ᵐ[compactHaarProbability G] fun x => b (s*x) :=
  DomMulAct.smul_aeeqFun_aeeq (DomMulAct.mk s) b

@[simp] theorem haarPhaseAction_const (s : G) (c : B) :
    haarPhaseAction G B s (AEEqFun.const G c) = AEEqFun.const G c :=
  DomMulAct.smul_aeeqFun_const (DomMulAct.mk s) c

/-- Constant vertical translations commute with every motion. -/
def verticalPhase : B →* HaarPhaseMotion G B :=
  SemidirectProduct.inl.comp
    { toFun := AEEqFun.const G, map_one' := rfl, map_mul' := fun _ _ => rfl }

theorem verticalPhase_commute (c : B) (p : HaarPhaseMotion G B) : Commute (verticalPhase G B c) p := by
  change (verticalPhase G B c)*p = p*(verticalPhase G B c)
  apply SemidirectProduct.ext
  · change AEEqFun.const G c * haarPhaseAction G B 1 p.left = p.left * haarPhaseAction G B p.right (AEEqFun.const G c)
    simp [mul_comm]
  · change 1*p.right = p.right*1
    simp

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter
open scoped Topology

noncomputable section

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- The Haar mean in the phase group is the Hilbert coefficient against one. -/
def circlePhaseMean (b : X →ₘ[μ] Circle) : ℂ :=
  inner ℂ (circlePhaseVector μ 1) (circlePhaseVector μ b)

theorem continuous_circlePhaseMean : Continuous (circlePhaseMean μ) :=
  continuous_const.inner (circlePhaseVector_isometry μ).continuous

theorem circlePhaseMean_integral (b : X →ₘ[μ] Circle) :
    circlePhaseMean μ b = ∫ x, (b x : ℂ) ∂μ := by
  rw [circlePhaseMean,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [circlePhaseVector_apply μ 1,circlePhaseVector_apply μ b] with x h1 hb
  simp [h1,hb,AEEqFun.coeFn_one_eq]

theorem circlePhaseMean_one : circlePhaseMean μ 1 = 1 := by
  simp [circlePhaseMean_integral,AEEqFun.coeFn_one_eq]

theorem circlePhaseVector_const_mul (c : Circle) (b : X →ₘ[μ] Circle) :
    circlePhaseVector μ (AEEqFun.const X c * b) = (c : ℂ) • circlePhaseVector μ b := by
  apply Lp.ext
  filter_upwards [circlePhaseVector_apply μ (AEEqFun.const X c*b),circlePhaseVector_apply μ b,
    AEEqFun.coeFn_mul (AEEqFun.const X c) b,Lp.coeFn_smul (c : ℂ) (circlePhaseVector μ b)] with x h₁ h₂ h₃ h₄
  simp only [h₁,h₃,Pi.mul_apply,Circle.coe_mul,AEEqFun.coeFn_const_eq,h₄,Pi.smul_apply,smul_eq_mul,h₂]

theorem circlePhaseMean_const_mul (c : Circle) (b : X →ₘ[μ] Circle) :
    circlePhaseMean μ (AEEqFun.const X c * b) = (c:ℂ)*circlePhaseMean μ b := by
  rw [circlePhaseMean,circlePhaseVector_const_mul,inner_smul_right]
  rfl

theorem continuous_circlePhaseConst : Continuous (fun c : Circle => (AEEqFun.const X c : X →ₘ[μ] Circle)) := by
  apply (circlePhaseVector_isometry μ).isEmbedding.isInducing.continuous_iff.mpr
  have he (c : Circle) : circlePhaseVector μ (AEEqFun.const X c) = (c:ℂ) • circlePhaseVector μ 1 := by
    simpa only [mul_one] using circlePhaseVector_const_mul μ c 1
  change Continuous (fun c : Circle => circlePhaseVector μ (AEEqFun.const X c))
  simp_rw [he]
  have hc : Continuous (fun c : Circle => (c:ℂ)) := continuous_subtype_val
  exact hc.smul continuous_const

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

theorem circlePhaseVector_translation (s : G) (b : HaarPhase G Circle) :
    circlePhaseVector (compactHaarProbability G) (haarPhaseAction G Circle s b) =
      DomMulAct.mk s • circlePhaseVector (compactHaarProbability G) b := by
  let ν := compactHaarProbability G
  apply Lp.ext
  filter_upwards [circlePhaseVector_apply ν (haarPhaseAction G Circle s b),haarPhaseAction_ae G Circle s b,
    DomMulAct.smul_Lp_ae_eq (DomMulAct.mk s) (circlePhaseVector ν b),
    (measurePreserving_mul_left ν s).quasiMeasurePreserving.ae_eq_comp (circlePhaseVector_apply ν b)] with x h₁ h₂ h₃ h₄
  exact h₁.trans ((congrArg Subtype.val h₂).trans (h₄.symm.trans h₃.symm))

theorem continuous_circlePhase_translation :
    Continuous (fun p : G × HaarPhase G Circle => haarPhaseAction G Circle p.1 p.2) := by
  let ν := compactHaarProbability G
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  apply (circlePhaseVector_isometry ν).isEmbedding.isInducing.continuous_iff.mpr
  change Continuous (fun p : G × HaarPhase G Circle => circlePhaseVector (compactHaarProbability G) (haarPhaseAction G Circle p.1 p.2))
  simp_rw [circlePhaseVector_translation]
  exact ((DomMulAct.continuous_mk : Continuous (DomMulAct.mk : G → Gᵈᵐᵃ)).comp continuous_fst).smul ((circlePhaseVector_isometry ν).continuous.comp continuous_snd)

theorem circlePhaseMean_translation (s : G) (b : HaarPhase G Circle) :
    circlePhaseMean (compactHaarProbability G) (haarPhaseAction G Circle s b) = circlePhaseMean (compactHaarProbability G) b := by
  simp only [circlePhaseMean_integral]
  exact (integral_congr_ae ((haarPhaseAction_ae G Circle s b).fun_comp (fun c : Circle => (c:ℂ)))).trans
    (integral_mul_left_eq_self (fun x => (b x : ℂ)) s)

/-- A base eigenphase with nonzero Haar mean has eigenvalue one and is a
constant in the measurable phase group. -/
theorem circlePhase_eigen_const_of_mean_ne_zero (a : G) (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    (b : HaarPhase G Circle) (c : Circle)
    (he : haarPhaseAction G Circle a b = AEEqFun.const G c * b)
    (hm : circlePhaseMean (compactHaarProbability G) b ≠ 0) :
    c = 1 ∧ ∃ d, b = AEEqFun.const G d := by
  let ν := compactHaarProbability G
  have h := congrArg (circlePhaseMean ν) he
  rw [circlePhaseMean_translation,circlePhaseMean_const_mul] at h
  have hc : c = 1 := Circle.ext (mul_right_cancel₀ hm (h.symm.trans (one_mul _).symm))
  subst c
  have hinv : haarPhaseAction G Circle a b = b := by
    change haarPhaseAction G Circle a b = 1*b at he
    simpa only [one_mul] using he
  have h' := (haarPhaseAction_ae G Circle a b).symm
  rw [hinv] at h'
  obtain ⟨d,hd⟩ := hE.ae_eq_const_of_ae_eq_comp₀ b.measurable.nullMeasurable h'
  exact ⟨rfl,d,AEEqFun.ext (hd.trans (AEEqFun.coeFn_const G d).symm)⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function

variable {D C : Type*} [Group D] [CommGroup C] (z : C →* D)
  (hz : ∀ c x, Commute (z c) x) (F : D)

/-- Pairs consisting of a transformation and its central commutation
constant with the fixed time transformation form a subgroup. -/
def centralTwistGroup : Subgroup (D × C) where
  carrier := {p | p.1 * F = z p.2 * (F * p.1)}
  one_mem' := by simp
  mul_mem' := by
    rintro ⟨x,c⟩ ⟨y,d⟩ hx hy
    change x * F = z c * (F*x) at hx
    change y * F = z d * (F*y) at hy
    change (x*y)*F = z (c*d)*(F*(x*y))
    calc
      _ = x*(z d*(F*y)) := by rw [mul_assoc,hy]
      _ = z d*((x*F)*y) := by rw [←mul_assoc x (z d),(hz d x).symm.eq]; group
      _ = z d*((z c*(F*x))*y) := by rw [hx]
      _ = _ := by rw [mul_comm c d,map_mul]; group
  inv_mem' := by
    rintro ⟨x,c⟩ hx
    change x*F = z c*(F*x) at hx
    change x⁻¹*F = z c⁻¹*(F*x⁻¹)
    apply mul_left_cancel (a := x)
    calc
      x*(x⁻¹*F) = F := by group
      _ = (z c)⁻¹*((x*F)*x⁻¹) := by rw [hx]; group
      _ = x*(z c⁻¹*(F*x⁻¹)) := by
        rw [←mul_assoc x (z c⁻¹),(hz c⁻¹ x).symm.eq,map_inv]
        group

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter TopologicalSpace

noncomputable section

variable {G B : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]

/-- The group of CL lifts of a particular cocycle. Its second coordinate is
the central commutation constant and is retained under composition. -/
abbrev rotationLiftGroup (a : G) (f : HaarPhase G B) :=
  centralTwistGroup (verticalPhase G B) (verticalPhase_commute G B) (⟨f,a⟩ : HaarPhaseMotion G B)

theorem rotationLiftGroup_mem_iff (a s : G) (f b : HaarPhase G B) (c : B) :
    ((⟨b,s⟩ : HaarPhaseMotion G B),c) ∈ rotationLiftGroup a f ↔
    b * haarPhaseAction G B s f = AEEqFun.const G c * (f * haarPhaseAction G B a b) := by
  change (⟨b,s⟩ : HaarPhaseMotion G B)*⟨f,a⟩ = verticalPhase G B c*(⟨f,a⟩*⟨b,s⟩) ↔ _
  constructor
  · intro h
    have e := congrArg SemidirectProduct.left h
    change b * haarPhaseAction G B s f = AEEqFun.const G c * haarPhaseAction G B 1 (f * haarPhaseAction G B a b) at e
    simpa using e
  · intro h
    apply SemidirectProduct.ext
    · change b * haarPhaseAction G B s f = AEEqFun.const G c * haarPhaseAction G B 1 (f * haarPhaseAction G B a b)
      simpa using h
    · change s*a = 1*(a*s)
      simp [mul_comm]

/-- The base translation and the scalar together give a homomorphism
into an abelian group. -/
def rotationLiftParameters (a : G) (f : HaarPhase G B) : rotationLiftGroup a f →* G × B where
  toFun p := (p.val.1.right,p.val.2)
  map_one' := rfl
  map_mul' _ _ := rfl

variable [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B] [PseudoMetrizableSpace B]

/-- The CL equation for ordinary measurable representatives gives membership
in the group of lifts modulo Haar almost-everywhere equality. -/
theorem rotationLiftGroup_mem_of_ae (a s : G) (f b : G → B) (hf : Measurable f) (hb : Measurable b) (c : B)
    (ht : ∀ᵐ x ∂compactHaarProbability G, f (s*x)/f x = c*(b (a*x)/b x)) :
    ((⟨AEEqFun.mk b hb.stronglyMeasurable.aestronglyMeasurable,s⟩ : HaarPhaseMotion G B),c) ∈
      rotationLiftGroup a (AEEqFun.mk f hf.stronglyMeasurable.aestronglyMeasurable) := by
  rw [rotationLiftGroup_mem_iff]
  apply AEEqFun.mk_eq_mk.mpr
  filter_upwards [ht] with x hx
  change b x * f (s*x) = c*(f x * b (a*x))
  rw [div_eq_iff_eq_mul] at hx
  rw [hx]
  calc
    _ = ((b (a*x)/b x)*b x)*(c*f x) := by ac_rfl
    _ = _ := by rw [div_mul_cancel]; ac_rfl

end

end OddLogChowla

end
