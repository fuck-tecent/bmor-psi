import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofHaarCoordinateCover
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantProductTests
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofErgodicEigenlines
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCornerFactorMaps

section

namespace OddLogChowla

open MeasureTheory Set Filter Function

noncomputable section

variable {Y G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [Group G] [MetricSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {η : Measure Y} [IsProbabilityMeasure η]

/-- If the given base is of order at most d, an ergodic group extension can
be written as a Haar group extension of its *own* order-d factor. Its old base
descends through the latter by cube functoriality and factor coding. -/
theorem group_model_over_own_corner (S : StationaryIntAction Y η) (C : StrictFactorCocycle S mY G)
    (hE : Ergodic ((C.groupLift (compactHaarProbability G)).shift 1) (η.prod (compactHaarProbability G)))
    (d : ℕ) (horder : cornerFactor (d+1) S = mY) :
    let E := C.groupLift (compactHaarProbability G)
    HasHaarGroupModelOver G E (E.codedBase (cornerFactor_le (d+1) E) (cornerFactor_invariant (d+1) E))
      (E.factorCode (cornerFactor (d+1) E)) := by
  let γ := η.prod (compactHaarProbability G)
  let E := C.groupLift (compactHaarProbability G)
  let ω := E.factorCode (cornerFactor (d+1) E)
  let R := E.codedBase (cornerFactor_le (d+1) E) (cornerFactor_invariant (d+1) E)
  have hω : Measurable ω := (E.measurable_factorCode (cornerFactor_invariant (d+1) E)).mono (cornerFactor_le _ E) le_rfl
  let : IsProbabilityMeasure (γ.map ω) := (Measure.isProbabilityMeasure_map_iff hω.aemeasurable).mpr inferInstance
  have hfst : MeasurePreserving Prod.fst γ η := measurePreserving_fst
  have hf : @Measurable (Y × G) Y (cornerFactor (d+1) E) mY Prod.fst := by
    have h := measurable_cornerFactor_map (T := E) (S := S) hfst (fun _ _ => rfl) (d+1)
    rwa [horder] at h
  let : Nonempty Y := nonempty_of_isProbabilityMeasure η
  obtain ⟨p,hp,he⟩ := E.exists_factorCode_version (cornerFactor_le (d+1) E) hf
  have ht (k : ℤ) (z : Y × G) : ω (E.shift k z) = R.shift k (ω z) := E.factorCode_shift k z
  have htp (k : ℤ) : p ∘ R.shift k =ᵐ[γ.map ω] S.shift k ∘ p := by
    apply (ae_map_iff hω.aemeasurable (measurableSet_eq_fun (hp.comp (R.preserves k).measurable)
      ((S.preserves k).measurable.comp hp))).mpr
    filter_upwards [(E.preserves k).quasiMeasurePreserving.ae he,he] with z h₁ h₂
    change p (R.shift k (ω z)) = S.shift k (p (ω z))
    rw [←ht]
    exact h₁.symm.trans (congrArg (S.shift k) h₂)
  exact intermediate_haar_group_extension S R C hE ⟨hω,rfl⟩ (fun k => ae_of_all _ (ht k)) hp htp he.symm

section Cover

variable {H V : Type*} [Group H] [MeasurableSpace H] [MeasurableSpace V] [SMul H V]
  {S : StationaryIntAction Y η} {C : StrictFactorCocycle S mY H} {ν : Measure (Y × V)}

/-- The actual ergodic cover can therefore use its own Kronecker base at
cube dimension two, or its own higher cube field when the initial base is
already of the corresponding order. -/
theorem HaarCoordinateCover.model_over_own_corner (A : HaarCoordinateCover S C ν)
    (d : ℕ) (hS : cornerFactor (d+1) S = mY) :
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    HasHaarGroupModelOver A.Fiber E (E.codedBase (cornerFactor_le (d+1) E) (cornerFactor_invariant (d+1) E))
      (E.factorCode (cornerFactor (d+1) E)) :=
  group_model_over_own_corner S A.cocycle A.ergodic d hS

end Cover

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Matrix TopologicalSpace

noncomputable section

def coordinateBallSet (n : ℕ) : Set (Fin n → ℂ) := {v | ∑ i, ‖v i‖^2 ≤ (n:ℝ)}

abbrev CoordinateBall (n : ℕ) := ↥(coordinateBallSet n)

theorem isClosed_coordinateBallSet (n : ℕ) : IsClosed (coordinateBallSet n) :=
  isClosed_le (continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2) continuous_const

theorem coordinateBall_compact (n : ℕ) : CompactSpace (CoordinateBall n) := by
  apply isCompact_iff_compactSpace.mp
  let D := Metric.closedBall (0:ℂ) ((n:ℝ)+1)
  have hd : IsCompact D := isCompact_closedBall _ _
  apply (isCompact_univ_pi fun (_ : Fin n) => hd).of_isClosed_subset (isClosed_coordinateBallSet n)
  intro v hv i _
  change ∑ j, ‖v j‖^2 ≤ (n:ℝ) at hv
  apply mem_closedBall_zero_iff.mpr
  have hi := (Finset.single_le_sum (s := Finset.univ) (f := fun j => ‖v j‖^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hv
  nlinarith [norm_nonneg (v i),sq_nonneg (‖v i‖ - 1)]

def coordinateBallZero (n : ℕ) : CoordinateBall n := ⟨0,by simp [coordinateBallSet]⟩

open Classical in
/-- Outside the compact ball the coordinate tuple is replaced equivariantly by zero. -/
def intoCoordinateBall {n : ℕ} (v : Fin n → ℂ) : CoordinateBall n :=
  if hv : v ∈ coordinateBallSet n then ⟨v,hv⟩ else coordinateBallZero n

theorem measurable_intoCoordinateBall {n : ℕ} : Measurable (intoCoordinateBall (n := n)) := by
  classical
  apply Measurable.subtype_mk
  have he : (fun v : Fin n → ℂ => (intoCoordinateBall v).val) = (coordinateBallSet n).indicator id := by
    funext v
    by_cases h : v ∈ coordinateBallSet n <;> simp [intoCoordinateBall,h,coordinateBallZero]
  change Measurable (fun v : Fin n → ℂ => (intoCoordinateBall v).val)
  rw [he]
  exact measurable_id.indicator (isClosed_coordinateBallSet n).measurableSet

abbrev coordinateBallAction (n : ℕ) : MulAction (Matrix.unitaryGroup (Fin n) ℂ) (CoordinateBall n) where
  smul A v := ⟨A.val.mulVec v.val,(unitary_mulVec_sum_sq A v.val).le.trans v.property⟩
  one_smul v := Subtype.ext (Matrix.one_mulVec v.val)
  mul_smul A B v := Subtype.ext (Matrix.mulVec_mulVec v.val A.val B.val).symm

local instance (n : ℕ) : MulAction (Matrix.unitaryGroup (Fin n) ℂ) (CoordinateBall n) := coordinateBallAction n

theorem continuous_coordinateBallAction (n : ℕ) : ContinuousSMul (Matrix.unitaryGroup (Fin n) ℂ) (CoordinateBall n) := by
  constructor
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  change Continuous (fun z : Matrix.unitaryGroup (Fin n) ℂ × CoordinateBall n => ∑ j, z.1.val i j * z.2.val j)
  apply continuous_finsetSum _ fun j _ => Continuous.mul ?_ ?_
  · exact (continuous_subtype_val.comp continuous_fst).matrix_elem i j
  · exact (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)

theorem intoCoordinateBall_mulVec {n : ℕ} (A : Matrix.unitaryGroup (Fin n) ℂ) (v : Fin n → ℂ) :
    intoCoordinateBall (A.val.mulVec v) = A • intoCoordinateBall v := by
  classical
  have he : A.val.mulVec v ∈ coordinateBallSet n ↔ v ∈ coordinateBallSet n := by
    change (∑ i, ‖A.val.mulVec v i‖^2) ≤ (n:ℝ) ↔ (∑ i, ‖v i‖^2) ≤ (n:ℝ)
    rw [unitary_mulVec_sum_sq]
  apply Subtype.ext
  change (intoCoordinateBall (A.val.mulVec v)).val = A.val.mulVec (intoCoordinateBall v).val
  by_cases h : v ∈ coordinateBallSet n
  · simp [intoCoordinateBall,h,he.mpr h]
  · simp [intoCoordinateBall,h,mt he.mp h,coordinateBallZero]

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {hm : m ≤ mX} {M : Submodule ℂ (Lp ℂ 2 μ)} {n : ℕ}
  (B : FiniteFactorFrame hm M n) (T : StationaryIntAction X μ)

def FiniteFactorFrame.compactCoordinates (x : X) : CoordinateBall n := intoCoordinateBall (B.coordinates x)

omit [StandardBorelSpace X] [IsProbabilityMeasure μ] in
theorem FiniteFactorFrame.measurable_compactCoordinates : Measurable B.compactCoordinates :=
  measurable_intoCoordinateBall.comp B.measurable_coordinates

/-- The compact model retains the actual finite tuple almost surely. -/
theorem FiniteFactorFrame.compactCoordinates_ae (hI : MeasurableSpace.invariants (T.shift 1) ≤ m)
    (hT : ∀ k, @Measurable X X m m (T.shift k))
    (hM : ∀ (k : ℤ) (u : Lp ℂ 2 μ), u ∈ M → pullComplex (T.preserves k) u ∈ M) :
    ∀ᵐ x ∂μ, (B.compactCoordinates x).val = B.coordinates x := by
  classical
  filter_upwards [B.normSq_eq_rank T hI hT hM] with x hx
  have hr : B.rankAt x ≤ n := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
  have hv : B.coordinates x ∈ coordinateBallSet n := hx.le.trans (by exact_mod_cast hr)
  simp only [compactCoordinates,intoCoordinateBall,dite_eq_left hv]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Set Filter Matrix TopologicalSpace

noncomputable section

local instance (n : ℕ) : MetricSpace (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (MetricSpace (Fin n → Fin n → ℂ))
local instance (n : ℕ) : BorelSpace (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (BorelSpace (Fin n → Fin n → ℂ))
local instance (n : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) := finiteUnitary_compact n
local instance (n : ℕ) : CompactSpace (CoordinateBall n) := coordinateBall_compact n
local instance (n : ℕ) : Nonempty (CoordinateBall n) := ⟨coordinateBallZero n⟩
local instance (n : ℕ) : MulAction (Matrix.unitaryGroup (Fin n) ℂ) (CoordinateBall n) := coordinateBallAction n
local instance (n : ℕ) : ContinuousSMul (Matrix.unitaryGroup (Fin n) ℂ) (CoordinateBall n) := continuous_coordinateBallAction n

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {hm : m ≤ mX} {M : Submodule ℂ (Lp ℂ 2 μ)}
  {n : ℕ} (B : FiniteFactorFrame hm M n) (T : StationaryIntAction X μ)

/-- The actual coordinates of an ergodic finite invariant module over a
shift-stable lower field containing the invariants have homogeneous Haar
fiber law. The joint measure identifies the concrete coordinate factor. -/
theorem FiniteFactorFrame.exists_homogeneous_coordinates (heT : Ergodic (T.shift 1) μ)
    (hI : MeasurableSpace.invariants (T.shift 1) ≤ m)
    (hT : ∀ k, @Measurable X X m m (T.shift k))
    (hM : ∀ (k : ℤ) (u : Lp ℂ 2 μ), u ∈ M → pullComplex (T.preserves k) u ∈ M) :
    (∀ᵐ x ∂μ, (B.compactCoordinates x).val = B.coordinates x) ∧
    ∃ (C : StrictFactorCocycle (T.codedBase hm hT) (inferInstance : MeasurableSpace LawSignal)
        (Matrix.unitaryGroup (Fin n) ℂ)),
      (∀ k, ∀ᵐ x ∂μ, B.compactCoordinates (T.shift k x) = C.val k (T.factorCode m x) • B.compactCoordinates x) ∧
      ∃ b : LawSignal → Matrix.unitaryGroup (Fin n) ℂ,
      Measurable b ∧ ∃ (H : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) (hH : IsClosed (H : Set (Matrix.unitaryGroup (Fin n) ℂ))) (v : CoordinateBall n),
        μ.map (fun x => (T.factorCode m x,(b (T.factorCode m x))⁻¹ • B.compactCoordinates x)) =
          (μ.map (T.factorCode m)).prod (closedOrbitLaw H hH v) ∧
        ∀ k, ∀ᵐ y ∂μ.map (T.factorCode m), (b (lawSignalShift k y))⁻¹ * C.val k y * b y ∈ H := by
  let S := T.codedBase hm hT
  have hp : Measurable (T.factorCode m) := (T.measurable_factorCode hT).mono hm le_rfl
  let : IsProbabilityMeasure (μ.map (T.factorCode m)) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  obtain ⟨C,hC⟩ := B.exists_coded_coordinates T hT hM
  have he (k : ℤ) : ∀ᵐ x ∂μ, B.compactCoordinates (T.shift k x) = C.val k (T.factorCode m x) • B.compactCoordinates x := by
    filter_upwards [hC k] with x hx
    exact (congrArg intoCoordinateBall hx).trans (intoCoordinateBall_mulVec _ _)
  exact ⟨B.compactCoordinates_ae T hI hT hM,C,he,
    exists_homogeneous_coordinate_law T S heT ⟨hp,rfl⟩ T.factorCode_shift B.measurable_compactCoordinates C he⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Matrix

noncomputable section

local instance (n : ℕ) : MetricSpace (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (MetricSpace (Fin n → Fin n → ℂ))
local instance (n : ℕ) : BorelSpace (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (BorelSpace (Fin n → Fin n → ℂ))
local instance (n : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) := finiteUnitary_compact n
local instance (n : ℕ) : CompactSpace (CoordinateBall n) := coordinateBall_compact n
local instance (n : ℕ) : Nonempty (CoordinateBall n) := ⟨coordinateBallZero n⟩
local instance (n : ℕ) : MulAction (Matrix.unitaryGroup (Fin n) ℂ) (CoordinateBall n) := coordinateBallAction n
local instance (n : ℕ) : ContinuousSMul (Matrix.unitaryGroup (Fin n) ℂ) (CoordinateBall n) := continuous_coordinateBallAction n

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {hm : m ≤ mX} {M : Submodule ℂ (Lp ℂ 2 μ)}
  {n : ℕ} (B : FiniteFactorFrame hm M n) (T : StationaryIntAction X μ)

/-- A finite invariant module admits an ergodic Haar group extension covering
the actual joint coordinate law and its dynamics, over the coded lower field. -/
theorem FiniteFactorFrame.exists_haar_cover (hE : Ergodic (T.shift 1) μ)
    (hI : MeasurableSpace.invariants (T.shift 1) ≤ m) (hT : ∀ k, @Measurable X X m m (T.shift k))
    (hM : ∀ (k : ℤ) (u : Lp ℂ 2 μ), u ∈ M → pullComplex (T.preserves k) u ∈ M) :
    (∀ᵐ x ∂μ, (B.compactCoordinates x).val = B.coordinates x) ∧
    ∃ C : StrictFactorCocycle (T.codedBase hm hT) (inferInstance : MeasurableSpace LawSignal)
        (Matrix.unitaryGroup (Fin n) ℂ),
      (∀ k, ∀ᵐ x ∂μ, B.compactCoordinates (T.shift k x) = C.val k (T.factorCode m x) • B.compactCoordinates x) ∧
      Nonempty (HaarCoordinateCover.{0} (T.codedBase hm hT) C
        (μ.map (fun x => (T.factorCode m x,B.compactCoordinates x)))) := by
  have hp := (T.measurable_factorCode hT).mono hm le_rfl
  let : IsProbabilityMeasure (μ.map (T.factorCode m)) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  obtain ⟨hh,C,hC,_⟩ := B.exists_homogeneous_coordinates T hE hI hT hM
  exact ⟨hh,C,hC,exists_ergodic_haar_coordinate_cover T (T.codedBase hm hT) hE ⟨hp,rfl⟩
    T.factorCode_shift B.measurable_compactCoordinates C hC⟩

/-- Applied at each positive cube level to a spectral cut of its invariant
kernel. The bound on frame length is the actual inverse threshold. -/
theorem cube_cut_ergodic_haar_cover (hE : Ergodic (T.shift 1) μ) (d : ℕ)
    (J : UnitObservation (fullCubeCoordinates (d+1) T).cube.Space)
    (hJ : ∀ k, J.val ∘ (fullCubeCoordinates (d+1) T).cube.diagonal.shift k =ᵐ[(fullCubeCoordinates (d+1) T).cube.measure] J.val)
    {t : ℝ} (ht : 0 < t) :
    let B := (fullCubeCoordinates (d+1) T).cutFrame J ht
    let S := T.codedBase (cornerFactor_le (d+1) T) (cornerFactor_invariant (d+1) T)
    (∀ᵐ x ∂μ, (B.compactCoordinates x).val = B.coordinates x) ∧
    ∃ C : StrictFactorCocycle S (inferInstance : MeasurableSpace LawSignal)
        (Matrix.unitaryGroup (Fin ⌊t⁻¹⌋₊) ℂ),
      (∀ k, ∀ᵐ x ∂μ, B.compactCoordinates (T.shift k x) = C.val k (T.factorCode (cornerFactor (d+1) T) x) • B.compactCoordinates x) ∧
      Nonempty (HaarCoordinateCover.{0} S C (μ.map (fun x => (T.factorCode (cornerFactor (d+1) T) x,B.compactCoordinates x)))) :=
  ((fullCubeCoordinates (d+1) T).cutFrame J ht).exists_haar_cover T hE (invariants_le_cornerFactor T d)
    (cornerFactor_invariant (d+1) T) (fun k _ hx => (fullCubeCoordinates (d+1) T).kernelCut_time J hJ t k hx)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Matrix

noncomputable section

local instance (n : ℕ) : MulAction (Matrix.unitaryGroup (Fin n) ℂ) (CoordinateBall n) := coordinateBallAction n

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- In particular, at d = 1 this covers an actual quadratic-factor kernel
cut by a group extension of the cover's own Kronecker factor, while retaining
the joint distribution and all translates of its finite-frame coordinates. -/
theorem cube_cut_cover_over_own_factor (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ) (d : ℕ)
    (J : UnitObservation (fullCubeCoordinates (d+1) T).cube.Space)
    (hJ : ∀ k, J.val ∘ (fullCubeCoordinates (d+1) T).cube.diagonal.shift k =ᵐ[(fullCubeCoordinates (d+1) T).cube.measure] J.val)
    {t : ℝ} (ht : 0 < t) :
    let B := (fullCubeCoordinates (d+1) T).cutFrame J ht
    let S := T.codedBase (cornerFactor_le (d+1) T) (cornerFactor_invariant (d+1) T)
    let p := T.factorCode (cornerFactor (d+1) T)
    (∀ᵐ x ∂μ, (B.compactCoordinates x).val = B.coordinates x) ∧
    ∃ (C : StrictFactorCocycle S (inferInstance : MeasurableSpace LawSignal) (Matrix.unitaryGroup (Fin ⌊t⁻¹⌋₊) ℂ))
      (A : HaarCoordinateCover.{0} S C (μ.map (fun x => (p x,B.compactCoordinates x)))),
      (∀ k, ∀ᵐ x ∂μ, B.compactCoordinates (T.shift k x) = C.val k (p x) • B.compactCoordinates x) ∧
      let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
      HasHaarGroupModelOver A.Fiber E (E.codedBase (cornerFactor_le (d+1) E) (cornerFactor_invariant (d+1) E))
        (E.factorCode (cornerFactor (d+1) E)) := by
  let p := T.factorCode (cornerFactor (d+1) T)
  have hp : Measurable p := (T.measurable_factorCode (cornerFactor_invariant (d+1) T)).mono (cornerFactor_le _ T) le_rfl
  let : IsProbabilityMeasure (μ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  obtain ⟨hh,C,he,⟨A⟩⟩ := cube_cut_ergodic_haar_cover T hE d J hJ ht
  exact ⟨hh,C,A,he,A.model_over_own_corner d (coded_cornerFactor_eq T d)⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Filter Set Function

noncomputable section

/-- In a grouped square, each base ergodic component lifts by taking
its independent product with two copies of the specified group law. -/
def HasProductSquareComponents {Y G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    [Group G] [MeasurableSpace G] [StandardBorelSpace G] {η : Measure Y} [IsProbabilityMeasure η]
    (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G) (ξ : Measure G) [IsProbabilityMeasure ξ] : Prop :=
  let H := ξ.prod ξ
  let σ := η.prod η
  let u (z : (Y × Y) × G × G) := (S.diagonal.shift 1 z.1,D.onSquare.val 1 z.1*z.2)
  (∀ᵐ z ∂σ.prod H, ergodicComponentKernel (σ.prod H) u z =
    (ergodicComponentKernel σ (S.diagonal.shift 1) z.1).prod H) ∧
  ∀ᵐ y ∂σ, Ergodic u ((ergodicComponentKernel σ (S.diagonal.shift 1) y).prod H)

variable {Y G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [Group G] [MetricSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {η : Measure Y} [IsProbabilityMeasure η]

/-- In the normal cover of an order-one base, the representation over the
cover's own Kronecker factor satisfies the product formula for square
components. The same coordinates preserve the joint law and all times. -/
theorem group_cover_kronecker_square_components (S : StationaryIntAction Y η) (C : StrictFactorCocycle S mY G)
    (hE : Ergodic ((C.groupLift (compactHaarProbability G)).shift 1) (η.prod (compactHaarProbability G)))
    (hbase : cornerFactor 2 S = mY) :
    let γ := η.prod (compactHaarProbability G)
    let E := C.groupLift (compactHaarProbability G)
    let p := E.factorCode (cornerFactor 2 E)
    let R := E.codedBase (cornerFactor_le 2 E) (cornerFactor_invariant 2 E)
    let hp : Measurable p := (E.measurable_factorCode (cornerFactor_invariant 2 E)).mono (cornerFactor_le 2 E) le_rfl
    let : IsProbabilityMeasure (γ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
    ∃ (K : Subgroup G) (hK : IsClosed (K : Set G)) (D : StrictFactorCocycle R (inferInstance : MeasurableSpace LawSignal) K)
      (q : LawSignal × K → Y × G) (r : Y × G → LawSignal × K),
      MeasurePreserving q ((γ.map p).prod (closedSubgroupHaar K hK)) γ ∧
      MeasurePreserving r γ ((γ.map p).prod (closedSubgroupHaar K hK)) ∧
      q ∘ r =ᵐ[γ] id ∧ r ∘ q =ᵐ[(γ.map p).prod (closedSubgroupHaar K hK)] id ∧
      p ∘ q =ᵐ[(γ.map p).prod (closedSubgroupHaar K hK)] Prod.fst ∧
      (∀ k, ∀ᵐ z ∂(γ.map p).prod (closedSubgroupHaar K hK), q (R.shift k z.1,D.val k z.1*z.2) = E.shift k (q z)) ∧
      let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
      HasProductSquareComponents R D (closedSubgroupHaar K hK) := by
  let γ := η.prod (compactHaarProbability G)
  let E := C.groupLift (compactHaarProbability G)
  let p := E.factorCode (cornerFactor 2 E)
  let R := E.codedBase (cornerFactor_le 2 E) (cornerFactor_invariant 2 E)
  have hp : Measurable p := (E.measurable_factorCode (cornerFactor_invariant 2 E)).mono (cornerFactor_le 2 E) le_rfl
  let : IsProbabilityMeasure (γ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  obtain ⟨K,hK,D,q,r,hq,hr,hiq,hir,hpq,_,ht⟩ := group_model_over_own_corner S C hE 1 hbase
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  refine ⟨K,hK,D,q,r,hq,hr,hiq,hir,hpq,ht,?_⟩
  exact square_group_model_components E R D hq hr hir (ht 1) hpq (invariant_product_coded_kronecker E hE)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ProbabilityTheory MeasureTheory

noncomputable section

/-- A measurable assertion on the relative square holds exactly when it
holds on the independent square of almost every ergodic component. -/
theorem ae_relativeSquare_iff_component_squares {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (T : StationaryIntAction X μ) {P : X × X → Prop}
    (hP : MeasurableSet {z | P z}) :
    (∀ᵐ z ∂relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1)), P z) ↔
      ∀ᵐ x ∂μ, ∀ᵐ z ∂(ergodicComponentKernel μ (T.shift 1) x).prod (ergodicComponentKernel μ (T.shift 1) x), P z := by
  let I := MeasurableSpace.invariants (T.shift 1)
  let : MeasurableSpace X := mX
  let hm := MeasurableSpace.invariants_le (T.shift 1)
  let K := condExpKernel μ I
  let Q := K ×ₖ K
  change (∀ᵐ z ∂Q ∘ₘ μ.trim hm, P z) ↔ ∀ᵐ x ∂μ, ∀ᵐ z ∂(K x).prod (K x), P z
  rw [Measure.ae_comp_iff hP]
  change (∀ᵐ x ∂μ.trim hm, ∀ᵐ z ∂Q x, P z) ↔ ∀ᵐ x ∂μ, ∀ᵐ z ∂(K x).prod (K x), P z
  have hQ (x : X) : Q x = (K x).prod (K x) := Kernel.prod_apply _ _ _
  simp only [←hQ]
  constructor
  · exact ae_of_ae_trim hm
  · intro h
    let s := {z | ¬ P z}
    have hs : MeasurableSet s := hP.compl
    have hv : (fun x => Q x s) =ᵐ[μ] 0 := h.mono fun _ hx => ae_iff.mp hx
    have hv' := ae_eq_trim_of_measurable hm (Q.measurable_coe hs) measurable_const hv
    exact hv'.mono fun _ hx => ae_iff.mpr hx

variable {Y G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [Group G]
  [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {η : Measure Y} [IsProbabilityMeasure η]

/-- When every component is a genuine product Haar group extension,
diagonal left translations fix the bounded invariants of its relative
square. Ergodicity is used separately on each actual component. -/
theorem relative_square_diagonal_fiberLeft (S : StationaryIntAction Y η) (C : StrictFactorCocycle S mY G)
    (ξ : Measure G) [IsProbabilityMeasure ξ] [Measure.IsHaarMeasure ξ]
    (hflat : ∀ᵐ z ∂η.prod ξ, ergodicComponentKernel (η.prod ξ) ((C.groupLift ξ).shift 1) z =
      (ergodicComponentKernel η (S.shift 1) z.1).prod ξ)
    (J : UnitObservation ((Y × G) × Y × G))
    (hJ : J.val ∘ (C.groupLift ξ).cubeStep.shift 1 =ᵐ[relativeSquare (η.prod ξ)
      (MeasurableSpace.invariants_le ((C.groupLift ξ).shift 1))] J.val) (g : G) :
    J.val ∘ Prod.map (fiberLeft g) (fiberLeft g) =ᵐ[relativeSquare (η.prod ξ)
      (MeasurableSpace.invariants_le ((C.groupLift ξ).shift 1))] J.val := by
  have hξ := Measure.isHaarMeasure_eq_of_isProbabilityMeasure ξ (compactHaarProbability G)
  subst ξ
  let H := compactHaarProbability G
  let γ := η.prod H
  let E := C.groupLift H
  have hJc := (ae_relativeSquare_iff_component_squares E
    (measurableSet_eq_fun (J.measurable.comp (E.cubeStep.preserves 1).measurable) J.measurable)).mp hJ
  have hL := (measurePreserving_fiberLeft (η := η) g).measurable
  apply (ae_relativeSquare_iff_component_squares E (measurableSet_eq_fun
    (J.measurable.comp (hL.prodMap hL)) J.measurable)).mpr
  have hf : MeasurePreserving Prod.fst γ η := measurePreserving_fst
  filter_upwards [hflat,hJc,ae_ergodic_ergodicComponentKernel (E.preserves 1),
    hf.quasiMeasurePreserving.ae (ae_ergodic_ergodicComponentKernel (S.preserves 1))] with z hμ hJz hE hS
  let θ := ergodicComponentKernel η (S.shift 1) z.1
  let V := S.withInvariantMeasure θ hS.toMeasurePreserving
  let D : StrictFactorCocycle V mY G := ⟨C.val,C.measurable,C.add⟩
  change ergodicComponentKernel γ (E.shift 1) z = θ.prod H at hμ
  rw [hμ] at hJz hE ⊢
  exact invariant_square_diagonal_fiberLeft V D hE J hJz g

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ProbabilityTheory MeasureTheory

noncomputable section

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Two maps preserving almost every ergodic component can be applied
independently on the two halves of the associated relative square. -/
theorem relativeSquare_preserves_components (T : StationaryIntAction X μ) {p q : X → X}
    (hp : Measurable p) (hq : Measurable q)
    (h : ∀ᵐ x ∂μ, let κ := ergodicComponentKernel μ (T.shift 1) x
      MeasurePreserving p κ κ ∧ MeasurePreserving q κ κ) :
    let ρ := relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))
    MeasurePreserving (Prod.map p q) ρ ρ := by
  let I := MeasurableSpace.invariants (T.shift 1)
  let : MeasurableSpace X := mX
  let hm := MeasurableSpace.invariants_le (T.shift 1)
  let K := condExpKernel μ I
  have hpq := hp.prodMap hq
  refine ⟨hpq,Measure.ext_prod fun {s t} hs ht => ?_⟩
  rw [Measure.map_apply hpq (hs.prod ht),preimage_prod_map_prod,relativeSquare_rectangle hm (hp hs) (hq ht),
    relativeSquare_rectangle hm hs ht]
  have h₁ : (fun x => K x (p ⁻¹' s)) =ᵐ[μ] fun x => K x s := h.mono fun _ hx => hx.1.measure_preimage hs.nullMeasurableSet
  have h₂ : (fun x => K x (q ⁻¹' t)) =ᵐ[μ] fun x => K x t := h.mono fun _ hx => hx.2.measure_preimage ht.nullMeasurableSet
  exact lintegral_congr_ae ((ae_eq_trim_of_measurable hm (K.measurable_coe (hp hs)) (K.measurable_coe hs) h₁).mul
    (ae_eq_trim_of_measurable hm (K.measurable_coe (hq ht)) (K.measurable_coe ht) h₂))

/-- An automorphism fixing the bounded invariant observables of a system
may be applied to a single half of its next cube. -/
theorem cube_half_preserves_of_fixing_invariants (T : StationaryIntAction X μ) {p : X → X}
    (hp : MeasurePreserving p μ μ) (hi : ∀ J : UnitObservation X,
      J.val ∘ T.shift 1 =ᵐ[μ] J.val → J.val ∘ p =ᵐ[μ] J.val) :
    let ρ := relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))
    MeasurePreserving (Prod.map p id) ρ ρ := by
  let hm := MeasurableSpace.invariants_le (T.shift 1)
  apply relativeSquare_preserves_ae hm hp (MeasurePreserving.id μ) _ (fun s _ => by rw [preimage_id])
  intro s hs
  let J := UnitObservation.indicatorOne s (hm s hs)
  have hT : J.val ∘ T.shift 1 =ᵐ[μ] J.val := ae_of_all _ fun x => by
    have hx : T.shift 1 x ∈ s ↔ x ∈ s := Set.ext_iff.mp hs.2 x
    by_cases h : x ∈ s <;> simp [J,UnitObservation.indicatorOne,h,hx]
  filter_upwards [hi J hT] with x hx
  change p x ∈ s ↔ x ∈ s
  change s.indicator (fun _ => (1:ℝ)) (p x) = s.indicator (fun _ => (1:ℝ)) x at hx
  by_cases h : p x ∈ s <;> by_cases h' : x ∈ s <;> simp_all

variable {Y G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [Group G] [MetricSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {η : Measure Y} [IsProbabilityMeasure η]

/-- Translate the same group element at the two ends of one edge, in just
one half of the next cube. The proof uses the actual component laws. -/
theorem relative_cube_edge_preserves (S : StationaryIntAction Y η) (C : StrictFactorCocycle S mY G)
    (ξ : Measure G) [IsProbabilityMeasure ξ] [Measure.IsHaarMeasure ξ]
    (hflat : ∀ᵐ z ∂η.prod ξ, ergodicComponentKernel (η.prod ξ) ((C.groupLift ξ).shift 1) z =
      (ergodicComponentKernel η (S.shift 1) z.1).prod ξ) (g : G) :
    let U := C.groupLift ξ
    let ρ := relativeSquare (η.prod ξ) (MeasurableSpace.invariants_le (U.shift 1))
    let θ := relativeSquare ρ (MeasurableSpace.invariants_le (U.cubeStep.shift 1))
    MeasurePreserving (Prod.map (Prod.map (fiberLeft g) (fiberLeft g)) id) θ θ := by
  let γ := η.prod ξ
  let U := C.groupLift ξ
  let f := fiberLeft (Y := Y) g
  have hf : Measurable f := measurable_fst.prodMk (measurable_const.mul measurable_snd)
  have ht : ∀ᵐ z ∂γ, let κ := ergodicComponentKernel γ (U.shift 1) z
      MeasurePreserving f κ κ ∧ MeasurePreserving f κ κ := hflat.mono fun z hz => by
    dsimp only
    rw [hz]
    have h : MeasurePreserving f ((ergodicComponentKernel η (S.shift 1) z.1).prod ξ)
        ((ergodicComponentKernel η (S.shift 1) z.1).prod ξ) :=
      (MeasurePreserving.id _).prod (measurePreserving_mul_left ξ g)
    exact ⟨h,h⟩
  exact cube_half_preserves_of_fixing_invariants U.cubeStep (relativeSquare_preserves_components U hf hf ht)
    (fun J hJ => relative_square_diagonal_fiberLeft S C ξ hflat J hJ g)

end

end OddLogChowla

end
