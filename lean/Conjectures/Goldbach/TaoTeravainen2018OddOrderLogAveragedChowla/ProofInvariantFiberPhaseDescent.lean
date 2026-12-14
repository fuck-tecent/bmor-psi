import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofMeasuredPhaseMotionTopology
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Connected.Clopen
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactLatticeWitness
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRotationLiftGroup
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactOrbitTopology
import Mathlib.Topology.Maps.OpenQuotient
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactFiberUniqueErgodicity
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSpatialHaarHomogeneousModel

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : StationaryIntAction X μ)

/-- The multiplicative time difference of a measurable circle phase. -/
def phaseTimeRatio : (X →ₘ[μ] Circle) →* (X →ₘ[μ] Circle) :=
  phasePull (T.preserves 1) / MonoidHom.id _

theorem cubePhaseHom_time (n : ℕ) (f : X →ₘ[μ] Circle) :
    cubePhaseHom T n (phasePull (T.preserves 1) f) =
      phasePull ((fullCubeCoordinates n T).cube.diagonal.preserves 1) (cubePhaseHom T n f) := by
  let B := (fullCubeCoordinates n T).cube.diagonal
  have h (v : CubeAddress n) := (cubeVertex_preserves T n v).quasiMeasurePreserving.ae
    (AEEqFun.coeFn_compMeasurePreserving f (T.preserves 1))
  apply AEEqFun.ext
  filter_upwards [cubePhaseHom_value T n (phasePull (T.preserves 1) f),ae_all_iff.mpr h,
    AEEqFun.coeFn_compMeasurePreserving (cubePhaseHom T n f) (B.preserves 1),
    (B.preserves 1).quasiMeasurePreserving.ae (cubePhaseHom_value T n f)] with z hl hv hr hs
  apply hl.trans
  apply Eq.trans _ (hs.symm.trans hr.symm)
  unfold circleCubeMode
  apply congrArg (alternatingCubeHom n)
  funext v
  exact (hv v).trans (congrArg f (cubeVertex_shift T n v 1 z).symm)

/-- A trivial alternating phase on the next genuine cube gives a trivial
alternating phase for the time difference on the current cube. -/
theorem phaseTimeRatio_mem_cubePhaseKernel (n : ℕ) {f : X →ₘ[μ] Circle}
    (hf : f ∈ cubePhaseKernel T (n+1)) : phaseTimeRatio T f ∈ cubePhaseKernel T n := by
  let B := (fullCubeCoordinates n T).cube.diagonal
  let J := cubePhaseHom T n f
  have e : phasePullAlong (cubeFstMeasure T n) J = phasePullAlong (cubeSndMeasure T n) J :=
    div_eq_one.mp (show phasePullAlong (cubeFstMeasure T n) J / phasePullAlong (cubeSndMeasure T n) J = 1 from hf)
  have h := invariant_of_square_agreement B J J.measurable (by
    filter_upwards [AEEqFun.coeFn_compMeasurePreserving J (cubeFstMeasure T n),
      AEEqFun.coeFn_compMeasurePreserving J (cubeSndMeasure T n)] with z hl hr
    exact hl.symm.trans ((congrArg (fun b => b z) e).trans hr))
  change cubePhaseHom T n (phasePull (T.preserves 1) f / f) = 1
  rw [map_div,cubePhaseHom_time]
  apply div_eq_one.mpr
  apply AEEqFun.ext
  exact (AEEqFun.coeFn_compMeasurePreserving J (B.preserves 1)).trans h

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set
open scoped Topology

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def constantCirclePhases (μ : Measure X) : Subgroup (X →ₘ[μ] Circle) :=
  ({ toFun := AEEqFun.const X, map_one' := rfl, map_mul' := fun _ _ => rfl } : Circle →* (X →ₘ[μ] Circle)).range

variable [StandardBorelSpace X] (T : StationaryIntAction X μ)

omit [StandardBorelSpace X] in
theorem phaseTimeRatio_continuous : Continuous (phaseTimeRatio T) :=
  (continuous_phasePull (T.preserves 1)).div' continuous_id

omit [StandardBorelSpace X] in
/-- An eigenphase with nonzero mean on an ergodic system is constant. -/
theorem phase_constant_of_ratio_constant (hE : Ergodic (T.shift 1) μ) (f : X →ₘ[μ] Circle)
    (hr : phaseTimeRatio T f ∈ constantCirclePhases μ) (hm : circlePhaseMean μ f ≠ 0) :
    f ∈ constantCirclePhases μ := by
  obtain ⟨c,hc⟩ := hr
  have he : phasePull (T.preserves 1) f = AEEqFun.const X c * f :=
    div_eq_iff_eq_mul.mp hc.symm
  have hmean : circlePhaseMean μ (phasePull (T.preserves 1) f) = circlePhaseMean μ f := by
    simp only [circlePhaseMean_integral]
    exact (integral_congr_ae ((AEEqFun.coeFn_compMeasurePreserving f (T.preserves 1)).fun_comp
(fun v : Circle => (v : ℂ)))).trans ((T.preserves 1).integral_comp (T.shiftMeasurableEquiv 1).measurableEmbedding (fun x => (f x : ℂ)))
  rw [he,circlePhaseMean_const_mul] at hmean
  have hc1 : c = 1 := Circle.ext (mul_right_cancel₀ hm (hmean.trans (one_mul _).symm))
  subst c
  change phasePull (T.preserves 1) f = 1*f at he
  rw [one_mul] at he
  have hfix : f ∘ T.shift 1 =ᵐ[μ] f := (AEEqFun.coeFn_compMeasurePreserving f (T.preserves 1)).symm.trans
    (ae_of_all _ fun x => congrArg (fun b : X →ₘ[μ] Circle => b x) he)
  obtain ⟨a,ha⟩ := hE.ae_eq_const_of_ae_eq_comp₀ f.measurable.nullMeasurable hfix
  exact ⟨a,AEEqFun.ext ((AEEqFun.coeFn_const X a).trans ha.symm)⟩

/-- In every degree, the constants form an open subgroup of the genuine
phase-polynomial kernel. Near the identity the mean is nonzero, while the
time difference belongs to the preceding kernel. -/
theorem cubePhaseConstants_open (hE : Ergodic (T.shift 1) μ) (n : ℕ) :
    IsOpen ((constantCirclePhases μ).subgroupOf (cubePhaseKernel T n) : Set (cubePhaseKernel T n)) := by
  induction n with
  | zero =>
    convert isOpen_univ using 1
    apply Set.eq_univ_of_forall
    intro f
    have hf : f.val = 1 := f.property
    change f.val ∈ constantCirclePhases μ
    rw [hf]
    exact (constantCirclePhases μ).one_mem
  | succ n ih =>
    let D := cubePhaseKernel T (n+1)
    let δ (f : D) : cubePhaseKernel T n := ⟨phaseTimeRatio T f.val,phaseTimeRatio_mem_cubePhaseKernel T n f.property⟩
    have hc : Continuous δ := ((phaseTimeRatio_continuous T).comp continuous_subtype_val).subtype_mk _
    let K := (constantCirclePhases μ).subgroupOf (cubePhaseKernel T n)
    let M (f : D) := circlePhaseMean μ f.val
    have ho : IsOpen (δ ⁻¹' (K : Set _) ∩ {f : D | M f ≠ 0}) :=
      (ih.preimage hc).inter (isOpen_ne_fun ((continuous_circlePhaseMean μ).comp continuous_subtype_val) continuous_const)
    have h1 : (1 : D) ∈ δ ⁻¹' (K : Set _) ∩ {f : D | M f ≠ 0} := by
      constructor
      · change phaseTimeRatio T 1 ∈ constantCirclePhases μ
        rw [map_one]
        exact (constantCirclePhases μ).one_mem
      · change circlePhaseMean μ 1 ≠ 0
        rw [circlePhaseMean_one]
        exact one_ne_zero
    exact Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (ho.mem_nhds h1)
      (fun f hf => phase_constant_of_ratio_constant T hE f.val hf.1 hf.2))

theorem cubePhaseConstants_compact (n : ℕ) :
    IsCompact ((constantCirclePhases μ).subgroupOf (cubePhaseKernel T n) : Set (cubePhaseKernel T n)) :=
  (isClosed_cubePhaseKernel T n).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_range (continuous_circlePhaseConst μ))

theorem cubePhaseKernel_locallyCompact (hE : Ergodic (T.shift 1) μ) (n : ℕ) :
    LocallyCompactSpace (cubePhaseKernel T n) :=
  (cubePhaseConstants_compact T n).locallyCompactSpace_of_mem_nhds_of_group
    ((cubePhaseConstants_open T hE n).mem_nhds (Subgroup.one_mem _))

theorem cubePhaseKernel_mod_constants_countable (hE : Ergodic (T.shift 1) μ) (n : ℕ) :
    Countable ((cubePhaseKernel T n) ⧸ (constantCirclePhases μ).subgroupOf (cubePhaseKernel T n)) := by
  let := QuotientGroup.discreteTopology (cubePhaseConstants_open T hE n)
  exact TopologicalSpace.separableSpace_iff_countable.mp inferInstance

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set Topology
open scoped commutatorElement

noncomputable section

variable {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (A : MeasuredGroupRepresentatives G X μ)

namespace MeasuredGroupRepresentatives

omit [IsProbabilityMeasure μ] in
theorem phaseTranslate_const (g : G) (c : Circle) :
    A.phaseTranslate g (AEEqFun.const X c) = AEEqFun.const X c := rfl

theorem phaseMean_translate (g : G) (f : X →ₘ[μ] Circle) :
    circlePhaseMean μ (A.phaseTranslate g f) = circlePhaseMean μ f := by
  rw [circlePhaseMean_integral,circlePhaseMean_integral]
  have h := A.preserves g⁻¹
  calc
    _ = ∫ x, (f (A.act g⁻¹ x) : ℂ) ∂μ :=
      integral_congr_ae ((AEEqFun.coeFn_compMeasurePreserving f h).fun_comp (fun u : Circle => (u : ℂ)))
    _ = ∫ x, (f x : ℂ) ∂μ.map (A.act g⁻¹) :=
      (integral_map h.measurable.aemeasurable (measurable_subtype_coe.comp f.measurable).aestronglyMeasurable).symm
    _ = _ := by rw [h.map_eq]

/-- A scalar commutator between two motions has trivial character at any
nonzero matrix coefficient of the moved phase when the other motion
preserves its complex line. -/
theorem scalar_commutator_of_nonzero_overlap (b g d : G) (f : X →ₘ[μ] Circle) (β χ : Circle)
    (hbg : b*g = (g*b)*d) (hb : A.phaseTranslate b f = AEEqFun.const X β*f)
    (hd : A.phaseTranslate d f = AEEqFun.const X χ*f) (hne : circlePhaseMean μ (A.phaseTranslate g f/f) ≠ 0) :
    χ = 1 := by
  have hmove : A.phaseTranslate b (A.phaseTranslate g f) = AEEqFun.const X χ*(AEEqFun.const X β*A.phaseTranslate g f) := by
    rw [← A.phaseTranslate_mul,hbg,A.phaseTranslate_mul,hd,map_mul,A.phaseTranslate_const,A.phaseTranslate_mul,hb,map_mul,
      A.phaseTranslate_const]
  have he : A.phaseTranslate b (A.phaseTranslate g f/f) = AEEqFun.const X χ*(A.phaseTranslate g f/f) := by
    rw [map_div,hmove,hb]
    simp [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
  have hmean := congrArg (circlePhaseMean μ) he
  rw [A.phaseMean_translate,circlePhaseMean_const_mul] at hmean
  exact Circle.ext (mul_right_cancel₀ hne (hmean.symm.trans (one_mul _).symm))

end MeasuredGroupRepresentatives

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set Topology
open scoped commutatorElement

noncomputable section

variable {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (A : MeasuredGroupRepresentatives G X μ)

namespace MeasuredGroupRepresentatives

/-- The projective stabilizer of a nonzero circle phase in the measured
base representation is a subgroup. -/
def scalarPhaseDirections (f : X →ₘ[μ] Circle) : Subgroup G where
  carrier := {b | ∃ c : Circle, A.phaseTranslate b f = AEEqFun.const X c*f}
  one_mem' := ⟨1,by rw [A.phaseTranslate_one]; exact (one_mul f).symm⟩
  mul_mem' {g h} hg hh := by
    obtain ⟨c,hc⟩ := hg
    obtain ⟨d,hd⟩ := hh
    refine ⟨d*c,?_⟩
    rw [A.phaseTranslate_mul,hd,map_mul,A.phaseTranslate_const,hc,←mul_assoc]
    rfl
  inv_mem' {g} hg := by
    obtain ⟨c,hc⟩ := hg
    have eq := congrArg (A.phaseTranslate g⁻¹) hc
    rw [← A.phaseTranslate_mul,inv_mul_cancel,A.phaseTranslate_one,map_mul,A.phaseTranslate_const] at eq
    refine ⟨c⁻¹,?_⟩
    change A.phaseTranslate g⁻¹ f = (AEEqFun.const X c)⁻¹*f
    exact (inv_mul_eq_iff_eq_mul.mpr eq).symm

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The scalar eigencharacter on the actual central subgroup kills all
commutators with a projective stabilizer element in the penultimate
layer. A nonzero coefficient near one and the actual time generator
suffice; the character is never extended to the ambient center. -/
theorem annihilate_central_brackets (a b : G) (f : X →ₘ[μ] Circle)
    (hg : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤)
    (hf : Continuous fun g : G => A.phaseTranslate g f) (ht : A.phaseTranslate a f = f)
    (hb : b ∈ A.scalarPhaseDirections f)
    (C : Subgroup G) (hC : C ≤ Subgroup.center G) (hbr : ∀ g : G, ⁅b,g⁆ ∈ C)
    (χ : C →* Circle) (hχ : ∀ d : C, A.phaseTranslate d.val f = AEEqFun.const X (χ d)*f) :
    ∀ g : G, χ ⟨⁅b,g⁆,hbr g⟩ = 1 := by
  let t := centralBracketHom b (fun g => hC (hbr g))
  let u : G →* C := ((Subgroup.center G).subtype.comp t).codRestrict C hbr
  let θ := χ.comp u
  let M (g : G) := circlePhaseMean μ (A.phaseTranslate g f/f)
  have hM : Continuous M := (continuous_circlePhaseMean μ).comp (hf.div' continuous_const)
  have hM1 : M 1 = 1 := by rw [show M 1 = circlePhaseMean μ (A.phaseTranslate 1 f/f) from rfl,
    A.phaseTranslate_one,div_self',circlePhaseMean_one]
  have hMa : M a = 1 := by rw [show M a = circlePhaseMean μ (A.phaseTranslate a f/f) from rfl,ht,div_self',circlePhaseMean_one]
  obtain ⟨β,hβ⟩ := hb
  have hkill (g : G) (hm : M g ≠ 0) : g ∈ θ.ker := by
    have he : b*g = (g*b)*⁅b,g⁆ := by
      calc
        _ = ⁅b,g⁆*(g*b) := by simp [commutatorElement_def,mul_assoc]
        _ = _ := (Subgroup.mem_center_iff.mp (hC (hbr g)) (g*b)).symm
    exact A.scalar_commutator_of_nonzero_overlap b g ⁅b,g⁆ f β (χ (u g)) he hβ (hχ (u g)) hm
  have hne : ∀ᶠ g in 𝓝 (1:G), M g ≠ 0 := hM.continuousAt.eventually_ne (hM1 ▸ one_ne_zero)
  have ho : IsOpen (θ.ker : Set G) := θ.ker.isOpen_of_mem_nhds (g := (1:G)) (hne.mono hkill)
  have hcc : connectedComponent (1:G) ⊆ θ.ker :=
    (show IsClopen (θ.ker : Set G) from ⟨θ.ker.isClosed_of_isOpen ho,ho⟩).connectedComponent_subset θ.ker.one_mem
  have htop : ⊤ ≤ θ.ker := hg ▸ (Subgroup.closure_le θ.ker).mpr (insert_subset (hkill a (hMa ▸ one_ne_zero)) hcc)
  exact fun g => htop (Subgroup.mem_top g)

end MeasuredGroupRepresentatives

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter
open scoped Topology Pointwise

variable {H G : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
  [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- A local Borel slice with the same image as a neighborhood is sufficient
for openness of a surjection onto a compact metrizable group. -/
theorem isOpenMap_of_borel_neighborhood_images (p : H →* G) (hp : Surjective p)
    (hs : ∀ V ∈ 𝓝 (1 : H), ∃ E : Set G, MeasurableSet E ∧ E ⊆ p '' V ∧
      ∃ W ∈ 𝓝 (1 : H), p '' W ⊆ E) : IsOpenMap p := by
  rw [IsTopologicalGroup.isOpenMap_iff_nhds_one,Filter.le_map_iff]
  intro U hU
  obtain ⟨V,hV,_,hVinv,hVs⟩ := exists_closed_nhds_one_inv_eq_mul_subset hU
  obtain ⟨E,hE,hEV,W,hW,hWE⟩ := hs V hV
  obtain ⟨t,ht,htcov⟩ : ∃ t : Set H, t.Countable ∧ ⋃ x ∈ t, x • W = univ :=
    countable_cover_nhds (fun x => by simpa using smul_mem_nhds_smul x hW)
  have hcover : ⋃ x ∈ t, p x • E = univ := by
    apply eq_univ_iff_forall.mpr
    intro y
    obtain ⟨h,rfl⟩ := hp y
    have hm : h ∈ ⋃ x ∈ t, x • W := htcov ▸ mem_univ _
    obtain ⟨x,hx,hh⟩ := mem_iUnion₂.mp hm
    obtain ⟨w,hw,he⟩ := hh
    exact mem_iUnion₂.mpr ⟨x,hx,p w,hWE ⟨w,hw,rfl⟩,by rw [← he]; exact (map_mul p x w).symm⟩
  let μ := compactHaarProbability G
  have hpos : 0 < μ E := by
    apply pos_iff_ne_zero.mpr
    intro h
    have hz : μ (⋃ x ∈ t, p x • E) = 0 := (measure_biUnion_null_iff ht).mpr (fun x _ => by rwa [measure_smul])
    simp [hcover] at hz
  apply mem_of_superset (Measure.div_mem_nhds_one_of_haar_pos μ E hE hpos)
  calc
    E / E ⊆ p '' V / p '' V := div_subset_div hEV hEV
    _ = p '' (V / V) := (Set.image_div p).symm
    _ ⊆ p '' U := image_mono (by simpa only [div_eq_mul_inv,hVinv] using hVs)

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter
open scoped Topology Pointwise

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (a : G) (f : HaarPhase G Circle)

def normalizedLifts : Set (rotationLiftGroup a f) := {h | liftMean a f h = (‖liftMean a f h‖:ℂ)}

theorem normalizedLifts_closed : IsClosed (normalizedLifts a f) :=
  isClosed_eq (continuous_liftMean a f) (Complex.continuous_ofReal.comp (continuous_liftMean a f).norm)

theorem normalizeLift_mem (h : rotationLiftGroup a f) : normalizeLift a f h ∈ normalizedLifts a f := by
  change liftMean a f (normalizeLift a f h) = (‖liftMean a f (normalizeLift a f h)‖:ℂ)
  rw [liftMean_normalize,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]

theorem normalizeLift_eq_self {h : rotationLiftGroup a f} (hh : h ∈ normalizedLifts a f) : normalizeLift a f h = h := by
  change liftMean a f h = (‖liftMean a f h‖:ℂ) at hh
  have he : meanDirection (liftMean a f h) = 1 := by
    rw [hh,meanDirection,Complex.arg_ofReal_of_nonneg (norm_nonneg _),Circle.exp_zero]
  simp [normalizeLift,he]

/-- Nearby lifts over the same base point have exactly the same normalized
representative. Only the value of the mean of their quotient is needed. -/
theorem exists_lift_normalization_neighborhood (hE : Ergodic (fun x => a*x) (compactHaarProbability G)) :
    ∃ D : Set (rotationLiftGroup a f), IsOpen D ∧ 1 ∈ D ∧
      (∀ h ∈ D, liftMean a f h ∈ Complex.slitPlane) ∧
      ∀ h ∈ D, ∀ k ∈ D, liftBase a f h = liftBase a f k → normalizeLift a f h = normalizeLift a f k := by
  let O := (liftMean a f) ⁻¹' Complex.slitPlane
  have hop : IsOpen O := Complex.isOpen_slitPlane.preimage (continuous_liftMean a f)
  have hone : (1 : rotationLiftGroup a f) ∈ O := by simp [O,liftMean_one]
  obtain ⟨V,hV,_,hVi,hVs⟩ := exists_closed_nhds_one_inv_eq_mul_subset (hop.mem_nhds hone)
  let D := interior V ∩ O
  refine ⟨D,isOpen_interior.inter hop,⟨mem_interior_iff_mem_nhds.mpr hV,hone⟩,fun _ h => h.2,?_⟩
  intro h hh k hk he
  have hdiv : h/k ∈ V/V := div_mem_div (interior_subset hh.1) (interior_subset hk.1)
  rw [div_eq_mul_inv,hVi] at hdiv
  have hn : liftMean a f (h/k) ≠ 0 := Complex.slitPlane_ne_zero (hVs hdiv)
  have hb : liftBase a f (h/k) = 1 := by rw [map_div,he,div_self']
  obtain ⟨c,hc⟩ := lift_eq_vertical_of_nonzero_mean a f hE (h/k) hb hn
  rw [div_eq_iff_eq_mul] at hc
  rw [hc,normalizeLift_vertical a f c k (Complex.slitPlane_ne_zero hk.2)]

/-- Openness of the base projection on the actual scalar CL lift group. -/
theorem liftBase_isOpenMap (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    (hsur : Surjective (liftBase a f)) : IsOpenMap (liftBase a f) := by
  let H : Type _ := rotationLiftGroup a f
  let : PolishSpace H := (rotationLiftGroup_isClosed a f).polishSpace
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  obtain ⟨D,hDo,hD1,_,huniq⟩ := exists_lift_normalization_neighborhood a f hE
  apply isOpenMap_of_borel_neighborhood_images _ hsur
  intro V hV
  let U := D ∩ interior V
  let S := U ∩ normalizedLifts a f
  have hU : IsOpen U := hDo.inter isOpen_interior
  have h1 : (1 : H) ∈ U := ⟨hD1, mem_interior_iff_mem_nhds.mpr hV⟩
  have hm : @MeasurableSet H _ S := hU.measurableSet.inter (normalizedLifts_closed a f).measurableSet
  have hi : InjOn (liftBase a f) S := by
    intro x hx y hy he
    simpa only [normalizeLift_eq_self a f hx.2,normalizeLift_eq_self a f hy.2] using huniq x hx.1.1 y hy.1.1 he
  refine ⟨liftBase a f '' S,hm.image_of_continuousOn_injOn (continuous_liftBase a f).continuousOn hi,
    image_mono (fun _ h => interior_subset h.1.2),normalizeLift a f ⁻¹' U,?_,?_⟩
  · have hc := continuousAt_normalizeLift a f (1 : H) (by simp [liftMean_one])
    exact hc.preimage_mem_nhds (by simpa only [normalizeLift_one] using hU.mem_nhds h1)
  · rintro _ ⟨h,hh,rfl⟩
    exact ⟨normalizeLift a f h,⟨hh,normalizeLift_mem a f h⟩,liftBase_normalize a f h⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter
open scoped Topology Pointwise

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (a : G) (f : HaarPhase G Circle)

/-- Normalization descends through the open projection and gives a continuous
local choice of lifts through the identity. -/
theorem exists_continuous_local_lift (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    (hsur : Surjective (liftBase a f)) :
    ∃ (θ : G → rotationLiftGroup a f) (V : Set G), IsOpen V ∧ 1 ∈ V ∧ θ 1 = 1 ∧
      ∀ s ∈ V, ContinuousAt θ s ∧ liftBase a f (θ s) = s := by
  classical
  let p := liftBase a f
  have ho : IsOpenQuotientMap p := ⟨hsur,continuous_liftBase a f,liftBase_isOpenMap a f hE hsur⟩
  obtain ⟨D,hDo,hD1,hslit,huniq⟩ := exists_lift_normalization_neighborhood a f hE
  let V := p '' D
  let θ (s : G) := if hs : s ∈ V then normalizeLift a f hs.choose else 1
  have he (h : rotationLiftGroup a f) (hh : h ∈ D) : θ (p h) = normalizeLift a f h := by
    have hs : p h ∈ V := ⟨h,hh,rfl⟩
    dsimp only [θ]
    rw [dite_eq_left hs]
    exact huniq _ hs.choose_spec.1 _ hh hs.choose_spec.2
  have hp1 : p 1 = 1 := map_one p
  refine ⟨θ,V,ho.isOpenMap D hDo,⟨1,hD1,hp1⟩,?_,?_⟩
  · simpa only [hp1,normalizeLift_one] using he 1 hD1
  · rintro _ ⟨h,hh,rfl⟩
    refine ⟨ho.continuousAt_comp_iff.mp ?_,by rw [he h hh,liftBase_normalize]⟩
    apply (continuousAt_normalizeLift a f h (hslit h hh)).congr_of_eventuallyEq
    filter_upwards [hDo.mem_nhds hh] with x hx
    exact he x hx

theorem meanDirection_coe (c : Circle) : meanDirection (c:ℂ) = c := by
  simpa only [mul_one,meanDirection_one] using meanDirection_circle_mul c (z := 1) one_ne_zero

theorem liftMean_vertical (c : Circle) : liftMean a f (liftVertical a f c) = (c:ℂ) := by
  have h := liftMean_vertical_mul a f c 1
  simpa only [mul_one,liftMean_one] using h

/-- On the open nonzero-mean part of the kernel, its unique scalar is read
continuously from the polar direction of the mean. -/
theorem lift_kernel_scalar (hE : Ergodic (fun x => a*x) (compactHaarProbability G)) (h : rotationLiftGroup a f)
    (hp : liftBase a f h = 1) (hm : liftMean a f h ≠ 0) :
    h = liftVertical a f (meanDirection (liftMean a f h)) := by
  obtain ⟨c,rfl⟩ := lift_eq_vertical_of_nonzero_mean a f hE h hp hm
  rw [liftMean_vertical,meanDirection_coe]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {U X Y : Type*} [Group U] [MeasurableSpace U] [MeasurableMul₂ U] [MeasurableSpace X]
  [MeasurableSpace Y] [MulAction U X] [MeasurableSMul₂ U X]
  (m : Measure U) [IsProbabilityMeasure m] [m.IsMulRightInvariant]
  {μ : Measure X} [IsProbabilityMeasure μ]

include m in
/-- A measured phase invariant under every vertical shift separately
has a Borel representative downstairs. Haar averaging removes the
dependence of its exceptional set on the shift. -/
theorem descend_phase_over_transitive_fibers (p : X → Y) (s : Y → X) (hs : Measurable s)
    (hr : RightInverse s p) (htrans : ∀ x y : X, p x = p y → ∃ u : U, u • x = y)
    (f : X → Circle) (hf : Measurable f) (hfix : ∀ u : U, ∀ᵐ x ∂μ, f (u • x) = f x) :
    ∃ b : Y → Circle, Measurable b ∧ f =ᵐ[μ] b ∘ p := by
  let B (x : X) := ∫ u : U, (f (u • x) : ℂ) ∂m
  have hm : Measurable (fun z : X × U => f (z.2 • z.1)) := hf.comp (measurable_snd.smul measurable_fst)
  have hB : Measurable B := (measurable_subtype_coe.comp hm).stronglyMeasurable.integral_prod_right'.measurable
  have hswap : ∀ᵐ x ∂μ, ∀ᵐ u ∂m, f (u • x) = f x :=
    (Measure.ae_ae_comm (μ := m) (ν := μ) (p := fun u x => f (u • x) = f x)
      (measurableSet_eq_fun (hm.comp measurable_swap) (hf.comp measurable_snd))).mp (ae_of_all _ hfix)
  have hval : ∀ᵐ x ∂μ, B x = (f x : ℂ) := by
    filter_upwards [hswap] with x hx
    change (∫ u : U, (f (u • x) : ℂ) ∂m) = _
    rw [integral_congr_ae (show (fun u : U => (f (u • x) : ℂ)) =ᵐ[m] (fun _ => (f x : ℂ)) from
      hx.mono fun _ eq => congrArg Subtype.val eq)]
    simp
  have hc (x : X) (u : U) : B (u • x) = B x := by
    simpa only [B,mul_smul] using integral_mul_right_eq_self (μ := m) (fun g : U => (f (g • x) : ℂ)) u
  refine ⟨fun y => meanDirection (B (s y)),Circle.exp.continuous.measurable.comp (Complex.measurable_arg.comp (hB.comp hs)),?_⟩
  filter_upwards [hval] with x hx
  obtain ⟨u,hu⟩ := htrans x (s (p x)) (hr (p x)).symm
  change f x = meanDirection (B (s (p x)))
  rw [←hu,hc,hx,meanDirection_coe]

include m in
/-- On a compact group extension of an ergodic factor, a circle phase
invariant both vertically and in time is constant, without assuming
ergodicity upstairs. -/
theorem invariant_phase_constant_over_ergodic_base (p : X → Y) (hp : Measurable p)
    (s : Y → X) (hs : Measurable s) (hr : RightInverse s p)
    (htrans : ∀ x y : X, p x = p y → ∃ u : U, u • x = y)
    {T : X → X} {S : Y → Y} (ht : MeasurePreserving T μ μ) (hcomm : Semiconj p T S)
    (hE : Ergodic S (μ.map p)) (f : X → Circle) (hf : Measurable f)
    (hfix : ∀ u : U, ∀ᵐ x ∂μ, f (u • x) = f x) (htime : f ∘ T =ᵐ[μ] f) :
    ∃ d : Circle, f =ᵐ[μ] fun _ => d := by
  obtain ⟨b,hb,he⟩ := descend_phase_over_transitive_fibers m p s hs hr htrans f hf hfix
  have hdown : b ∘ S =ᵐ[μ.map p] b := by
    apply (ae_map_iff hp.aemeasurable (measurableSet_eq_fun (hb.comp hE.measurable) hb)).mpr
    filter_upwards [ht.quasiMeasurePreserving.ae_eq_comp he,he,htime] with x hx hx' hxt
    exact (congrArg b (hcomm x)).symm.trans (hx.symm.trans (hxt.trans hx'))
  obtain ⟨d,hd⟩ := hE.ae_eq_const_of_ae_eq_comp₀ hb.nullMeasurable hdown
  exact ⟨d,he.trans ((ae_map_iff hp.aemeasurable (measurableSet_eq_fun hb measurable_const)).mp hd)⟩

end

end OddLogChowla

end
