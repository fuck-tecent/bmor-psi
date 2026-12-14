import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofGoodWindows
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTripleModels
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofModuleOrbits
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral

section

namespace OddLogChowla

open MeasureTheory Finset

noncomputable section

def coordinateObservation : UnitObservation SignalSpace :=
  ⟨signalCoordinate,signalCoordinate_measurable,signalCoordinate_unit⟩

private theorem distinct_slopes {h : Fin 3 → ℕ} (hh : Function.Injective h) {i j : Fin 3} (hij : i ≠ j) :
    (h i : ℤ) ≠ (h j : ℤ) := fun e => hij (hh (Int.ofNat_injective e))

/-- Each genuine stationary Liouville triple limit has a representative using a single
observable on the constructed cube factor, up to a square-Cesàro null sequence. -/
theorem IsCorrelationLimit.exists_three_cube_factor {h : Fin 3 → ℕ} (hh : Function.Injective h)
    {F : ℕ → ℝ} (hF : IsCorrelationLimit (k := 1) h F) :
    ∃ (ν : ProbabilityMeasure SignalSpace) (hν : MeasurePreserving signalShift (ν : Measure SignalSpace) ν),
      let T := signalAction ν hν
      let f := cubeFactorProjection 3 T coordinateObservation
      IntegerMeanNull (F-threeOrbitCorrelation T (h 0) (h 1) (h 2) f f f) := by
  obtain ⟨ν,hν,hrep⟩ := hF.exists_three_orbit_representation
  refine ⟨ν,hν,?_⟩
  rw [hrep]
  exact threeOrbitCorrelation_cubeFactor (signalAction ν hν) _ _ _
    (distinct_slopes hh (by decide : (0:Fin 3) ≠ 1)) (distinct_slopes hh (by decide : (0:Fin 3) ≠ 2))
    (distinct_slopes hh (by decide : (1:Fin 3) ≠ 2)) coordinateObservation coordinateObservation coordinateObservation

/-- To prove the arithmetic three-shift estimate it suffices to approximate the one projected
coordinate in L¹ by bounded models whose pointwise orbit triples lie in the common class. -/
theorem estimate_three_of_cube_factor_models (h : Fin 3 → ℕ) (hh : Function.Injective h)
    (A : Submodule ℝ (ℕ → ℝ)) (hcan : ∀ f ∈ A, IntegerDilationCancellation f)
    (hpair : ∀ f ∈ A, ∀ g ∈ A, ∀ d : ℕ, 0 < d → HasIntegerMean (fun n => f (d*n)*g (d*n)))
    (hmodel : ∀ (ν : ProbabilityMeasure SignalSpace) (hν : MeasurePreserving signalShift (ν : Measure SignalSpace) ν),
      let T := signalAction ν hν
      let f := cubeFactorProjection 3 T coordinateObservation
      ∀ δ : ℝ, 0 < δ → ∃ u : UnitObservation SignalSpace, (∫ x, |f x-u x| ∂(ν : Measure SignalSpace)) ≤ δ ∧
        ∀ᵐ x ∂(ν : Measure SignalSpace), orbitTripleValue T (h 0) (h 1) (h 2) u u u x ∈ A)
    {ε : ℝ} (hε : 0 < ε) : ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |∑ n ∈ Icc 1 ⌊x⌋₊, (∏ j, (-1 : ℝ)^(n+h j).primeFactorsList.length)/(n : ℝ)| ≤ ε * Real.log x := by
  apply estimate_of_mean_dilation_approximation (k := 1) h _ hε
  intro F hF
  obtain ⟨ν,hν,hrep⟩ := hF.exists_three_orbit_representation
  let T := signalAction ν hν
  let f := coordinateObservation
  let g := cubeFactorProjection 3 T f
  have hr := cubeFactorProjection_residual 2 T f
  rw [hrep]
  apply threeOrbitCorrelation_approximation_of_models T (h 0) (h 1) (h 2)
    (distinct_slopes hh (by decide : (0:Fin 3) ≠ 1)) (distinct_slopes hh (by decide : (0:Fin 3) ≠ 2))
    (distinct_slopes hh (by decide : (1:Fin 3) ≠ 2)) f f f g g g hr hr hr A hcan hpair
  intro δ hδ
  obtain ⟨u,hu,hA⟩ := hmodel ν hν (δ/3) (by positivity)
  refine ⟨u,u,u,?_,hA⟩
  change (∫ x, |g x-u x| ∂(ν : Measure SignalSpace)) ≤ δ/3 at hu
  linarith only [hu]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter

noncomputable section

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem cornerFactor_le_succ (d : ℕ) (T : StationaryIntAction X μ) : cornerFactor d T ≤ cornerFactor (d+1) T := by
  let P := fullCubeCoordinates d T
  intro s hs
  obtain ⟨hs,t,ht,he⟩ := hs
  have hp : MeasurePreserving Prod.fst P.step.cube.measure P.cube.measure :=
    ⟨measurable_fst,relativeSquare_map_fst P.cube.measure _⟩
  exact ⟨hs,Prod.fst ⁻¹' t,measurable_fst ht,hp.quasiMeasurePreserving.preimage_ae_eq he⟩

theorem cornerProjection_hasModuleApprox (d : ℕ) (T : StationaryIntAction X μ) (a : UnitObservation X) :
    HasModuleApprox T ⟨cornerFactor d T,cornerFactor_le d T⟩ ((cornerProjection (d+1) T a).toL2 μ) := by
  let g := cornerProjection (d+1) T a
  have hg : Measurable[cornerFactor (d+1) T] g.val := a.measurable.stronglyMeasurable.integral_condExpKernel.measurable
  exact cornerFactor_lpMeas_hasModuleApprox d T _ (hg.stronglyMeasurable.aestronglyMeasurable.congr (g.coe_toL2 μ).symm)

/-- The actual Liouville triple limit is represented, up to a square-mean null
sequence, by one canonical second-order observable whose signed orbit has the
proved uniform finite-module approximation over the first-order factor. -/
theorem IsCorrelationLimit.exists_three_recoverable_module {h : Fin 3 → ℕ} (hh : Function.Injective h)
    {F : ℕ → ℝ} (hF : IsCorrelationLimit (k := 1) h F) :
    ∃ (ν : ProbabilityMeasure SignalSpace) (hν : MeasurePreserving signalShift (ν : Measure SignalSpace) ν),
      let T := signalAction ν hν
      let f := cornerProjection 3 T coordinateObservation
      IntegerMeanNull (F-threeOrbitCorrelation T (h 0) (h 1) (h 2) f f f) ∧
        HasModuleApprox T ⟨cornerFactor 2 T,cornerFactor_le 2 T⟩ (f.toL2 (ν : Measure SignalSpace)) := by
  obtain ⟨ν,hν,hrep⟩ := hF.exists_three_orbit_representation
  let T := signalAction ν hν
  have hs {i j : Fin 3} (hij : i ≠ j) : (h i : ℤ) ≠ (h j : ℤ) := fun e => hij (hh (Int.ofNat_injective e))
  refine ⟨ν,hν,?_,cornerProjection_hasModuleApprox 2 T coordinateObservation⟩
  rw [hrep]
  exact threeOrbitCorrelation_cornerFactor T _ _ _ (hs (by decide : (0:Fin 3) ≠ 1))
    (hs (by decide : (0:Fin 3) ≠ 2)) (hs (by decide : (1:Fin 3) ≠ 2))
    coordinateObservation coordinateObservation coordinateObservation

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter

noncomputable section

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] [StandardBorelSpace X]

abbrev conditionedCubeKernel (d : ℕ) (T : StationaryIntAction X μ)
    (v : UnitObservation (fullCubeCoordinates d T).cube.Space) :=
  let P := fullCubeCoordinates d T
  P.complexKernel (v.conditioned P.cube.measure (MeasurableSpace.invariants_le (P.cube.diagonal.shift 1)))

/-- Density of separated half-tests passes from conditioned kernels to
the dual of every real puncture input in the next cube. -/
private theorem complex_dual_mem_of_kernels (d : ℕ) (T : StationaryIntAction X μ)
    (H : Submodule ℂ (Lp ℂ 2 μ)) (hH : IsClosed (H : Set (Lp ℂ 2 μ)))
    (hK : ∀ v g, conditionedCubeKernel d T v g ∈ H)
    (w : Lp ℝ 2 ((fullCubeCoordinates (d+1) T).cube.measure.map (fullCubeCoordinates (d+1) T).puncture)) :
    Complex.ofRealCLM.compLp ((fullCubeCoordinates (d+1) T).dualOperator w) ∈ H := by
  let P := fullCubeCoordinates d T
  let Q := P.step
  let η : Measure (P.Other × P.cube.Space) := Q.cube.measure.map Q.puncture
  let : IsProbabilityMeasure η := (show IsProbabilityMeasure (Q.cube.measure.map Q.puncture) from inferInstance)
  let D : Lp ℝ 2 η →L[ℝ] Lp ℂ 2 μ := (Complex.ofRealCLM.compLpL 2 μ).comp Q.dualOperator
  let A := (H.restrictScalars ℝ).comap D.toLinearMap
  have hA : IsClosed (A : Set (Lp ℝ 2 η)) := hH.preimage D.continuous
  let F (ij : UnitObservation P.Other × UnitObservation P.cube.Space) := (ij.1.tensor ij.2).toL2 η
  have hspan : Submodule.span ℝ (range F) ≤ A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,v⟩,rfl⟩
    let J := v.conditioned P.cube.measure (MeasurableSpace.invariants_le (P.cube.diagonal.shift 1))
    have he : Q.dualOperator ((g.tensor v).toL2 η) = (P.crossKernel J g).toL2 μ :=
      (Q.dualOperator_observation (show UnitObservation Q.Other from g.tensor v)).trans
        (UnitObservation.toL2_congr (P.originDual_step g v))
    change Complex.ofRealCLM.compLp (Q.dualOperator ((g.tensor v).toL2 η)) ∈ H
    rw [he]
    change (P.crossKernel J g).toComplexL2 μ ∈ H
    rw [←P.complexKernel_observation]
    exact hK v _
  exact closure_minimal hspan hA (separated_tensor_dense η w)

omit [StandardBorelSpace X] in
private theorem complex_indicator_as_observation {s : Set X} (hs : MeasurableSet s) (c : ℂ) :
    indicatorConstLp 2 hs (measure_ne_top μ s) c = c • (UnitObservation.indicatorOne s hs).toComplexL2 μ := by
  apply Lp.ext
  filter_upwards [@indicatorConstLp_coeFn X _ _ 2 μ _ s hs (measure_ne_top μ s) c,
    Lp.coeFn_smul c ((UnitObservation.indicatorOne s hs).toComplexL2 μ),
    (UnitObservation.indicatorOne s hs).coe_toComplexL2 μ] with x hx hy hz
  rw [hx,hy,Pi.smul_apply,hz]
  by_cases h : x ∈ s <;> simp [UnitObservation.indicatorOne,h]

/-- A closed complex subspace containing every conditioned kernel
range contains all observations of the next corner factor. -/
theorem cornerFactor_le_of_conditionedKernel_range_le (d : ℕ) (T : StationaryIntAction X μ)
    (H : Submodule ℂ (Lp ℂ 2 μ)) (hH : IsClosed (H : Set (Lp ℂ 2 μ)))
    (hK : ∀ v g, conditionedCubeKernel d T v g ∈ H) :
    lpMeas ℂ ℂ (cornerFactor (d+1) T) 2 μ ≤ H := by
  let Q := fullCubeCoordinates (d+1) T
  intro f hf
  apply Lp.induction_stronglyMeasurable_aux (cornerFactor_le (d+1) T) (by norm_num : (2:ENNReal) ≠ ⊤)
    (fun w => w ∈ H) _ (fun _ _ _ _ _ _ _ hu hv => H.add_mem hu hv) (hH.preimage continuous_subtype_val)
    f (mem_lpMeas_iff_aestronglyMeasurable.mp hf)
  intro c s hs hμs
  obtain ⟨hs,t,ht,he⟩ := hs
  let a := UnitObservation.indicatorOne s hs
  let b := UnitObservation.indicatorOne t ht
  have hab : a.val ∘ Q.cube.origin =ᵐ[Q.cube.measure] b.val ∘ Q.puncture := by
    filter_upwards [he] with z hz
    change Q.cube.origin z ∈ s ↔ Q.puncture z ∈ t at hz
    by_cases hx : Q.cube.origin z ∈ s <;>
      simp [a,b,Function.comp_apply,UnitObservation.indicatorOne,hx,hz.mp,mt hz.mpr]
  have hD := complex_dual_mem_of_kernels d T H hH hK (b.toL2 (Q.cube.measure.map Q.puncture))
  change Complex.ofRealCLM.compLp (Q.dualOperator _) ∈ H at hD
  rw [Q.dualOperator_observation,Q.dual_eq_of_recovered a b hab] at hD
  change indicatorConstLp 2 hs hμs.ne c ∈ H
  rw [complex_indicator_as_observation]
  exact H.smul_mem c hD

/-- Relative compactness of consecutive cube factors: the upper complex L² is
spanned densely by finite invariant modules over the lower factor, all inside the
upper factor. Ergodicity of the original measure is not needed. -/
theorem cornerFactor_finiteInvariantHull_eq (d : ℕ) (T : StationaryIntAction X μ) :
    finiteInvariantHull T (cornerFactor_le d T) (lpMeas ℂ ℂ (cornerFactor (d+1) T) 2 μ) =
      lpMeas ℂ ℂ (cornerFactor (d+1) T) 2 μ := by
  apply le_antisymm (finiteInvariantHull_le T _ _ (isClosed_aestronglyMeasurable (cornerFactor_le (d+1) T)))
  exact cornerFactor_le_of_conditionedKernel_range_le d T _ (finiteInvariantHull_closed T _ _)
    (conditionedKernel_mem_finiteInvariantHull d T)

/-- The observable representing the logarithmic three-point Liouville limit
up to square-mean null error lies in the upper factor's finite invariant hull. -/
theorem IsCorrelationLimit.three_relative_compact {h : Fin 3 → ℕ} (hh : Function.Injective h)
    {F : ℕ → ℝ} (hF : IsCorrelationLimit (k := 1) h F) :
    ∃ (ν : ProbabilityMeasure SignalSpace) (hν : MeasurePreserving signalShift (ν : Measure SignalSpace) ν),
      let T := signalAction ν hν
      let f := cornerProjection 3 T coordinateObservation
      IntegerMeanNull (F-threeOrbitCorrelation T (h 0) (h 1) (h 2) f f f) ∧
        f.toComplexL2 (ν : Measure SignalSpace) ∈
          finiteInvariantHull T (cornerFactor_le 2 T) (lpMeas ℂ ℂ (cornerFactor 3 T) 2 ν) := by
  obtain ⟨ν,hν,he,_⟩ := hF.exists_three_recoverable_module hh
  let T := signalAction ν hν
  let f := cornerProjection 3 T coordinateObservation
  refine ⟨ν,hν,he,?_⟩
  rw [cornerFactor_finiteInvariantHull_eq 2 T]
  have hf : Measurable[cornerFactor 3 T] f.val := coordinateObservation.measurable.stronglyMeasurable.integral_condExpKernel.measurable
  apply mem_lpMeas_iff_aestronglyMeasurable.mpr
  exact (Complex.continuous_ofReal.comp_stronglyMeasurable hf.stronglyMeasurable).aestronglyMeasurable.congr
    (f.coe_toComplexL2 (ν : Measure SignalSpace)).symm

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Set Filter Function

noncomputable section

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- On an ergodic system the first cube is the ordinary product probability. -/
theorem ergodic_relativeSquare_eq_prod (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ) :
    relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1)) = μ.prod μ := by
  let I := MeasurableSpace.invariants (T.shift 1)
  let : MeasurableSpace X := mX
  have hI := MeasurableSpace.invariants_le (T.shift 1)
  have hk := ae_ergodicComponent_projects (T.preserves 1) hE (MeasurePreserving.id μ) (fun _ => rfl)
  have hc : ∀ᵐ x ∂μ, condExpKernel μ I x = μ := hk.mono fun x hx => by
    simpa only [Measure.map_id,ergodicComponentKernel_apply] using hx
  have ht {s : Set X} (hs : MeasurableSet s) : ∀ᵐ x ∂μ.trim hI, condExpKernel μ I x s = μ s := by
    apply StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable hI (measurable_condExpKernel (m := I) (μ := μ) hs).stronglyMeasurable stronglyMeasurable_const
    exact hc.mono fun _ hx => congrArg (fun σ : Measure X => σ s) hx
  let : IsProbabilityMeasure (μ.trim hI) := ⟨by rw [trim_measurableSet_eq hI MeasurableSet.univ,measure_univ]⟩
  apply Measure.ext_prod
  intro s t hs ht'
  rw [relativeSquare_rectangle hI hs ht',Measure.prod_prod]
  have he := (ht hs).and (ht ht')
  rw [lintegral_congr_ae (g := fun _ => μ s * μ t) (he.mono fun x hx => congrArg₂ (· * ·) hx.1 hx.2)]
  simp

/-- An event recoverable from the other end of an independent pair has
probability zero or one. Both assertions are stated directly almost surely. -/
theorem ergodic_corner_one_trivial (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    {s : Set X} (hs : MeasurableSet[cornerFactor 1 T] s) :
    (∀ᵐ x ∂μ, x ∈ s) ∨ ∀ᵐ x ∂μ, x ∉ s := by
  obtain ⟨hs,t,ht,he⟩ := hs
  change ∀ᵐ z : X × X ∂relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1)),
    z.1 ∈ s ↔ (PUnit.unit,z.2) ∈ t at he
  rw [ergodic_relativeSquare_eq_prod T hE] at he
  obtain ⟨y,hy⟩ := (Measure.ae_ae_comm (μ := μ) (ν := μ) (p := fun x y => x ∈ s ↔ (PUnit.unit,y) ∈ t)
    ((measurable_fst hs).iff ((measurable_const.prodMk measurable_snd) ht))).mp (Measure.ae_ae_of_ae_prod he) |>.exists
  by_cases h : (PUnit.unit,y) ∈ t
  · exact Or.inl (hy.mono fun _ hx => hx.mpr h)
  · exact Or.inr (hy.mono fun _ hx => mt hx.mp h)

/-- Finite modules over the first cube field of an ergodic system are
ordinary finite-dimensional vector spaces. -/
theorem factorSpan_ergodic_one (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    {n : ℕ} (e : Fin n → Lp ℂ 2 μ) :
    factorSpan (cornerFactor_le 1 T) (range e) = Submodule.span ℂ (range e) := by
  let V := Submodule.span ℂ (range e)
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (finite_range e)
  apply le_antisymm _ (Submodule.span_le.mpr fun _ hx => mem_factorSpan _ hx)
  apply Submodule.topologicalClosure_minimal _ _ V.isClosed_of_finiteDimensional
  apply Submodule.span_le.mpr
  rintro _ ⟨v,hv,s,hs,rfl⟩
  have hs' := cornerFactor_le 1 T s hs
  obtain hall | hnone := ergodic_corner_one_trivial T hE hs
  · have h : maskL2 s hs' v = v := by
      apply Lp.ext
      filter_upwards [maskL2_apply hs' v,hall] with x hx hx'
      simpa [hx'] using hx
    rw [h]
    exact Submodule.subset_span hv
  · have h : maskL2 s hs' v = 0 := by
      apply Lp.ext
      filter_upwards [maskL2_apply hs' v,hnone,Lp.coeFn_zero ℂ 2 μ] with x hx hx' hzero
      simpa [hx',hzero] using hx
    rw [h]
    exact V.zero_mem

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter

noncomputable section

/-- Finite-dimensional complex isometries are semisimple. An invariant
subspace is mapped onto itself, so its ordinary orthogonal complement is
invariant as well. -/
theorem finite_isometry_semisimple {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (U : V →ₗᵢ[ℂ] V) : Module.End.IsSemisimple U.toLinearMap := by
  rw [Module.End.isSemisimple_iff]
  intro M hM
  refine ⟨Mᗮ,?_,M.isCompl_orthogonal⟩
  intro x hx y hy
  let A := U.toLinearMap.restrict hM
  have hinj : Injective A := fun a b h => Subtype.ext (U.injective (congrArg Subtype.val h))
  obtain ⟨w,hw⟩ := A.surjective_of_injective hinj ⟨y,hy⟩
  have he : U w.val = y := congrArg Subtype.val hw
  change inner ℂ y (U x) = 0
  rw [←he,U.inner_map_map]
  exact hx w w.property

/-- Ordinary eigenspaces span under a finite-dimensional complex isometry. -/
theorem finite_isometry_eigenspaces {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (U : V →ₗᵢ[ℂ] V) : (⨆ a : ℂ, Module.End.eigenspace U.toLinearMap a) = ⊤ :=
  (finite_isometry_semisimple U).iSup_eigenspace_eq_top

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Closed span of all complex eigenfunctions of the Koopman operator. -/
def koopmanEigenSpan (T : StationaryIntAction X μ) : Submodule ℂ (Lp ℂ 2 μ) :=
  (⨆ a : ℂ, Module.End.eigenspace (pullComplex (T.preserves 1)).toLinearMap a).topologicalClosure

/-- Any ordinary finite-dimensional invariant subspace lies in the
algebraic sum of the ambient eigenspaces. -/
theorem invariant_le_koopman_eigen (T : StationaryIntAction X μ) (M : Submodule ℂ (Lp ℂ 2 μ))
    [FiniteDimensional ℂ M] (ht : ∀ x ∈ M, pullComplex (T.preserves 1) x ∈ M) :
    M ≤ koopmanEigenSpan T := by
  let A := Lp.compMeasurePreservingₗᵢ ℂ (T.shift 1) (T.preserves 1) (p := 2) (E := ℂ)
  let U : M →ₗᵢ[ℂ] M :=
    { toLinearMap := A.toLinearMap.restrict ht, norm_map' := fun x => A.norm_map (x : Lp ℂ 2 μ) }
  let H := ⨆ a : ℂ, Module.End.eigenspace (pullComplex (T.preserves 1)).toLinearMap a
  have htop : (⊤ : Submodule ℂ M) ≤ H.comap M.subtype := by
    rw [←finite_isometry_eigenspaces U]
    refine iSup_le fun a x hx => (le_iSup (fun a : ℂ => Module.End.eigenspace (pullComplex (T.preserves 1)).toLinearMap a) a) ?_
    apply Module.End.mem_eigenspace_iff.mpr
    exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx)
  intro x hx
  exact Submodule.le_topologicalClosure H (htop (show (⟨x,hx⟩ : M) ∈ ⊤ from trivial))

variable [StandardBorelSpace X] [IsProbabilityMeasure μ]

/-- Every observable on the order-one cube factor of an ergodic system
is an L² limit of finite sums of Koopman eigenfunctions. -/
theorem kronecker_corner_le_eigenSpan (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ) :
    lpMeas ℂ ℂ (cornerFactor 2 T) 2 μ ≤ koopmanEigenSpan T := by
  rw [←cornerFactor_finiteInvariantHull_eq 1 T]
  apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
  apply Submodule.span_le.mpr
  rintro _ ⟨n,e,hx,_,ht⟩
  let M := factorSpan (cornerFactor_le 1 T) (range e)
  let : FiniteDimensional ℂ M := by
    exact (congrArg (fun P : Submodule ℂ (Lp ℂ 2 μ) => FiniteDimensional ℂ P)
      (factorSpan_ergodic_one T hE e)).mpr (FiniteDimensional.span_of_finite ℂ (finite_range e))
  exact invariant_le_koopman_eigen T M (ht 1) hx

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- All simultaneous eigenspaces of a commuting family of finite-dimensional
complex isometries span the whole space, even for an infinite family. -/
theorem joint_isometry_eigenspaces {ι : Type*} [FiniteDimensional ℂ V] (U : ι → V →ₗᵢ[ℂ] V)
    (h : Pairwise fun i j => Commute (U i).toLinearMap (U j).toLinearMap) :
    (⨆ q : ι → ℂ, ⨅ i, Module.End.eigenspace (U i).toLinearMap (q i)) = ⊤ := by
  have he (i : ι) (z : ℂ) := (finite_isometry_semisimple (U i)).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace z
  simpa only [he] using Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (fun i => (U i).toLinearMap) h (fun i => Module.End.iSup_maxGenEigenspace_eq_top _)

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- A common eigenline of a strongly continuous representation carries a
continuous circle character. The coefficient formula also proves continuity. -/
theorem character_of_common_eigenline (U : G → V →ₗᵢ[ℂ] V) (h1 : ∀ v, U 1 v = v)
    (hm : ∀ s t v, U (s*t) v = U s (U t v)) (hc : ∀ v, Continuous fun s => U s v)
    (q : G → ℂ) {v : V} (hv : v ≠ 0) (he : ∀ s, U s v = q s • v) :
    ∃ χ : G →* Circle, Continuous χ ∧ ∀ s, (χ s : ℂ) = q s := by
  have hn (s : G) : ‖q s‖ = 1 := by
    have h := congrArg norm (he s)
    rw [(U s).norm_map,norm_smul] at h
    nlinarith [norm_pos_iff.mpr hv]
  have hq : Continuous q := by
    have hpos : inner ℂ v v ≠ 0 := fun h => hv (inner_self_eq_zero.mp h)
    have heq : q = fun s => inner ℂ v (U s v) / inner ℂ v v := by
      funext s
      rw [he,inner_smul_right,mul_div_cancel_right₀ _ hpos]
    rw [heq]
    exact (continuous_const.inner (hc v)).div_const _
  let χ : G →* Circle := {
    toFun := fun s => ⟨q s,by simpa [Submonoid.unitSphere] using hn s⟩
    map_one' := by
      apply Subtype.ext
      change q 1 = 1
      apply smul_left_injective ℂ hv
      change q 1 • v = (1 : ℂ) • v
      rw [←he,h1,one_smul]
    map_mul' := by
      intro s t
      apply Subtype.ext
      change q (s*t) = q s*q t
      apply smul_left_injective ℂ hv
      change q (s*t) • v = (q s*q t) • v
      rw [←he,hm,he t,map_smul,he s,smul_smul,mul_comm]
  }
  exact ⟨χ,hq.subtype_mk _,fun _ => rfl⟩

/-- A nonidentity element in a finite-dimensional abelian unitary
representation is detected by a continuous one-dimensional character. -/
theorem character_of_moved_vector [FiniteDimensional ℂ V] (U : G → V →ₗᵢ[ℂ] V)
    (h1 : ∀ v, U 1 v = v) (hm : ∀ s t v, U (s*t) v = U s (U t v))
    (hc : ∀ v, Continuous fun s => U s v) {g : G} {w : V} (hw : U g w ≠ w) :
    ∃ χ : G →* Circle, Continuous χ ∧ χ g ≠ 1 := by
  classical
  let E (q : G → ℂ) := ⨅ i, Module.End.eigenspace (U i).toLinearMap (q i)
  let F := Module.End.eigenspace (U g).toLinearMap 1
  have ht : (⨆ q, E q) = ⊤ := by
    apply joint_isometry_eigenspaces
    intro s t _
    apply LinearMap.ext
    intro v
    exact ((hm s t v).symm.trans (congrArg (fun i => U i v) (mul_comm s t))).trans (hm t s v)
  obtain ⟨q,hq⟩ : ∃ q, ¬ E q ≤ F := by
    by_contra! hall
    have hle : ⊤ ≤ F := ht ▸ iSup_le hall
    exact hw (by simpa [F] using Module.End.mem_eigenspace_iff.mp (hle (show w ∈ ⊤ from trivial)))
  obtain ⟨v,hv,hf⟩ := Set.not_subset.mp hq
  have hn : v ≠ 0 := fun e => hf (e ▸ F.zero_mem)
  have he (s : G) : U s v = q s • v :=
    Module.End.mem_eigenspace_iff.mp ((iInf_le (fun i => Module.End.eigenspace (U i).toLinearMap (q i)) s) hv)
  obtain ⟨χ,hχ,heq⟩ := character_of_common_eigenline U h1 hm hc q hn he
  refine ⟨χ,hχ,fun h => hf (Module.End.mem_eigenspace_iff.mpr ?_)⟩
  have hqg : q g = 1 := (heq g).symm.trans (congrArg Subtype.val h)
  change U g v = (1 : ℂ) • v
  exact hqg ▸ he g

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function InnerProductSpace
open scoped ComplexConjugate

noncomputable section

variable {X H : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
  (μ : Measure X) [IsProbabilityMeasure μ]

/-- The covariance of a continuous Hilbert-valued function is the norm
integral of its rank-one operators. -/
def orbitCovariance (f : X → H) : H →L[ℂ] H := ∫ t, rankOne ℂ (f t) (f t) ∂μ

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H] in
private theorem covariance_integrable {f : X → H} (hf : Continuous f) :
    Integrable (fun t => rankOne ℂ (f t) (f t)) μ := by
  apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
  exact (ContinuousLinearMap.smulRightL ℂ H H).continuous₂.comp₂ ((innerSL ℂ).continuous.comp hf) hf

theorem orbitCovariance_apply {f : X → H} (hf : Continuous f) (v : H) :
    orbitCovariance μ f v = ∫ t, inner ℂ (f t) v • f t ∂μ :=
  ContinuousLinearMap.integral_apply (covariance_integrable μ hf) v

/-- Integration preserves compactness in the operator norm. -/
theorem orbitCovariance_compact {f : X → H} (hf : Continuous f) : IsCompactOperator (orbitCovariance μ f) := by
  let M := (compactOperator (RingHom.id ℂ) H H).restrictScalars ℝ
  apply M.convex.integral_mem isClosed_setOfPred_isCompactOperator _ (covariance_integrable μ hf)
  refine ae_of_all _ fun t => ?_
  change IsCompactOperator (rankOne ℂ (f t) (f t))
  rw [rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (f t))).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ (f t))

private theorem orbitCovariance_inner {f : X → H} (hf : Continuous f) (v w : H) :
    inner ℂ v (orbitCovariance μ f w) = ∫ t, inner ℂ (f t) w * inner ℂ v (f t) ∂μ := by
  rw [orbitCovariance_apply μ hf,←integral_inner]
  · simp only [inner_smul_right]
  · apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    fun_prop

theorem orbitCovariance_symmetric {f : X → H} (hf : Continuous f) :
    (orbitCovariance μ f).IsSymmetric := by
  intro v w
  change inner ℂ (orbitCovariance μ f v) w = inner ℂ v (orbitCovariance μ f w)
  rw [←inner_conj_symm (orbitCovariance μ f v) w,orbitCovariance_inner μ hf,orbitCovariance_inner μ hf,←integral_conj]
  simp only [map_mul,inner_conj_symm,mul_comm]

/-- If one vector of the continuous orbit is nonzero and the measure is
positive on open sets, the covariance has positive mass on that vector. -/
theorem orbitCovariance_ne_zero [μ.IsOpenPosMeasure] {f : X → H} (hf : Continuous f) {t₀ : X}
    (ht : f t₀ ≠ 0) : orbitCovariance μ f ≠ 0 := by
  let w := f t₀
  let b (t : X) : ℝ := ‖inner ℂ (f t) w‖^2
  have hb : Continuous b := (hf.inner continuous_const).norm.pow 2
  have hp : 0 < ∫ t, b t ∂μ := hb.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (.of_compactSpace _) (fun _ => sq_nonneg _) (x := t₀) (by
      change ‖inner ℂ (f t₀) (f t₀)‖^2 ≠ 0
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr (fun h => ht (inner_self_eq_zero.mp h))))
  have hi : inner ℂ w (orbitCovariance μ f w) = ((∫ t, b t ∂μ : ℝ) : ℂ) := by
    rw [orbitCovariance_inner μ hf,←integral_complex_ofReal]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    change inner ℂ (f t) w * inner ℂ w (f t) = ((‖inner ℂ (f t) w‖^2 : ℝ) : ℂ)
    rw [←inner_conj_symm (𝕜 := ℂ) w (f t),Complex.mul_conj',Complex.ofReal_pow]
  intro hz
  rw [hz,zero_apply,inner_zero_right] at hi
  exact hp.ne' (Complex.ofReal_injective (by simpa using hi.symm))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function

noncomputable section

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]

omit [μ.IsOpenPosMeasure] in
/-- The orbit covariance commutes with the representation by Haar invariance.
Only the vector orbits need to be continuous. -/
theorem orbitCovariance_commutes (U : G → H →ₗᵢ[ℂ] H)
    (hm : ∀ s t v, U (s*t) v = U s (U t v)) (hc : ∀ v, Continuous fun s => U s v)
    (w : H) (s : G) (v : H) :
    U s (orbitCovariance μ (fun t => U t w) v) = orbitCovariance μ (fun t => U t w) (U s v) := by
  rw [orbitCovariance_apply μ (hc w),←(U s).integral_comp_comm,orbitCovariance_apply μ (hc w)]
  let b (t : G) := inner ℂ (U t w) (U s v) • U t w
  calc
    _ = ∫ t, b (s*t) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun t => by simp [b,hm,(U s).inner_map_map]
    _ = _ := integral_mul_left_eq_self _ s

include μ in
/-- The orbit of a displacement produces a nonzero compact self-adjoint
operator annihilating all vectors fixed by the displacing element. Each
nonzero eigenspace gives a finite-dimensional continuous representation. -/
theorem character_of_compact_unitary_displacement (U : G → H →ₗᵢ[ℂ] H)
    (h1 : ∀ v, U 1 v = v) (hm : ∀ s t v, U (s*t) v = U s (U t v))
    (hc : ∀ v, Continuous fun s => U s v) {g : G} {v : H} (hv : U g v ≠ v) :
    ∃ χ : G →* Circle, Continuous χ ∧ χ g ≠ 1 := by
  classical
  let w := U g v - v
  let f (t : G) := U t w
  let K := orbitCovariance μ f
  have hK : K ≠ 0 := orbitCovariance_ne_zero μ (hc w) (t₀ := 1) (by simpa [f,h1,w] using sub_ne_zero.mpr hv)
  have hcomp : IsCompactOperator K := orbitCovariance_compact μ (hc w)
  have hs : K.IsSymmetric := orbitCovariance_symmetric μ (hc w)
  obtain ⟨z,hz,hne⟩ : ∃ z : ℂ, Module.End.HasEigenvalue K.toLinearMap z ∧ z ≠ 0 := by
    by_contra! hall
    exact hK ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hcomp hs).mp hall)
  let E := Module.End.eigenspace K.toLinearMap z
  let : FiniteDimensional ℂ E := ContinuousLinearMap.finite_dimensional_eigenspace hcomp z hne
  have hi (s : G) : E ∈ Module.End.invtSubmodule (U s).toLinearMap := by
    intro x hx
    apply Module.End.mem_eigenspace_iff.mpr
    change K (U s x) = z • U s x
    have he : K x = z • x := Module.End.mem_eigenspace_iff.mp hx
    rw [←orbitCovariance_commutes μ U hm hc w s x,he,map_smul]
  let R (s : G) : E →ₗᵢ[ℂ] E := {
    toLinearMap := (U s).toLinearMap.restrict (hi s)
    norm_map' := fun x => (U s).norm_map x.val }
  obtain ⟨x,hx,hx0⟩ := hz.exists_hasEigenvector
  apply character_of_moved_vector R (fun x => Subtype.ext (h1 x.val))
    (fun s t x => Subtype.ext (hm s t x.val)) (fun x => (hc x.val).subtype_mk _) (w := ⟨x,hx⟩)
  intro he
  have hfix : U g x = x := congrArg Subtype.val he
  have hzK : K x = 0 := by
    rw [orbitCovariance_apply μ (hc w)]
    apply integral_eq_zero_of_ae
    refine ae_of_all _ fun t => ?_
    have hmove : U t (U g v) = U g (U t v) := by rw [←hm,←hm,mul_comm]
    have ho : inner ℂ (U t w) x = 0 := by
      change inner ℂ (U t (U g v-v)) x = 0
      rw [map_sub,hmove,inner_sub_left,←hfix, (U g).inner_map_map,hfix,sub_self]
    simp [ho]
  have heig : K x = z • x := Module.End.mem_eigenspace_iff.mp hx
  exact hx0 ((smul_eq_zero.mp (heig.symm.trans hzK)).resolve_left hne)

end

end OddLogChowla

end
