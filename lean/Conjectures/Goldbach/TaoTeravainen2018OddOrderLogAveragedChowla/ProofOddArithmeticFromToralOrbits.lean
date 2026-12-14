import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTripleObservationTransport
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRefineTorusModel
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRebasedCornerProjections
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofJointCutObservation
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofModuleOrbits
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactUnitaryCharacters
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCubeBlockGeometry

section

namespace OddLogChowla

open MeasureTheory Filter

noncomputable section

/-- Products sampled on one compact homogeneous orbit, with each
observation allowed its own slope. -/
def ContainsHomogeneousTriples {H : Type*} [Group H] [TopologicalSpace H]
    (Γ : Subgroup H) (τ : H) (a b c : ℤ) (D : Submodule ℝ (ℕ → ℝ)) : Prop :=
  ∀ (g : Fin 3 → C(H ⧸ Γ,ℂ)), (∀ i q, ‖g i q‖ ≤ 1) → ∀ q : H ⧸ Γ,
    (fun n : ℕ => (g 0 (τ^(a*n) • q)).re*((g 1 (τ^(b*n) • q)).re*(g 2 (τ^(c*n) • q)).re)) ∈ D

variable {X W : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace W]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure W}
  {T : StationaryIntAction X μ} {S : StationaryIntAction W ν}

/-- Sample the actual three-observation correlation on a factor of a
quadratic cover. The approximating orbit observations only need to live
on the cover. The square-mean error can be prescribed independently of
the uniform bound on the difference. -/
theorem AbelianQuadraticCover.sample_three (A : AbelianQuadraticCover T S)
    (a b c : ℤ) (f : Fin 3 → UnitObservation W) (D : Submodule ℝ (ℕ → ℝ))
    (hpair : ∀ u ∈ D, ∀ v ∈ D, ∀ d : ℕ, 0 < d → HasIntegerMean (fun n => u (d*n)*v (d*n)))
    (hmodel : ∀ (M : KroneckerRotationModel T) (L : QuadraticTorusModel A M) (x₀ : FiniteCharacterImage L.base),
      let t := finiteCharacterProjection L.base M.generator
      let g := strictCoordinatePhase L.cocycle
      ContainsHomogeneousTriples (synchronizedLattice t g L.base_ergodic x₀) (synchronizedTime t g)⁻¹ a b c D)
    {η : ℝ} (hη : 0 < η) :
    ∃ t ∈ D, (∀ n, |threeOrbitCorrelation S a b c (f 0) (f 1) (f 2) n-t n| ≤ 4) ∧
      ∀ᶠ N in atTop, integerSquareMean (threeOrbitCorrelation S a b c (f 0) (f 1) (f 2)-t) N ≤ η := by
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  let ρ := μ.prod (compactHaarProbability A.Fiber)
  let F (i : Fin 3) := (f i).pullback A.observe A.projects.measurable
  let corr (U : Fin 3 → UnitObservation (X × A.Fiber)) := threeOrbitCorrelation E a b c (U 0) (U 1) (U 2)
  rw [←threeOrbitCorrelation_pullback E S A.observe A.projects A.time a b c (f 0) (f 1) (f 2)]
  change ∃ t ∈ D, (∀ n, |corr F n-t n| ≤ 4) ∧ ∀ᶠ N in atTop, integerSquareMean (corr F-t) N ≤ η
  let r := η/4
  have hr : 0 < r := by dsimp [r]; positivity
  let δ := Real.sqrt r/3
  have hδ : 0 < δ := div_pos (Real.sqrt_pos.mpr hr) (by norm_num)
  obtain ⟨M,L,x₀,hL⟩ := A.finite_homogeneous_observations (fun i x => (F i x : ℂ))
    (fun i => Complex.continuous_ofReal.measurable.comp (F i).measurable)
    (fun i => ae_of_all _ fun x => by simpa only [Complex.norm_real,Real.norm_eq_abs] using (F i).unit x) hδ
  obtain ⟨U,g,hU,hg,hq⟩ := hL.real_triple_observations E _ _ F
  have hmem : ∀ᵐ x ∂ρ, orbitTripleValue E a b c (U 0) (U 1) (U 2) x ∈ D := by
    filter_upwards [hq] with x hx
    obtain ⟨q,hq'⟩ := hx
    rw [funext (hq' a b c)]
    exact hmodel M L x₀ g hg q
  obtain ⟨t,ht,hbd,hs⟩ := sample_orbit_triples E a b c (U 0) (U 1) (U 2) D hpair hmem hr
  have hb (u : Fin 3 → UnitObservation (X × A.Fiber)) (n : ℕ) : |corr u n| ≤ 1 :=
    abs_fiberIntegral_le ρ (orbitTripleValue_unit E a b c (u 0) (u 1) (u 2)) n
  have herr (n : ℕ) : |corr F n-corr U n| ≤ Real.sqrt r := by
    apply (threeOrbitCorrelation_L1_bound E a b c (F 0) (F 1) (F 2) (U 0) (U 1) (U 2) n).trans
    have h0 := hU 0
    have h1 := hU 1
    have h2 := hU 2
    dsimp only [δ] at h0 h1 h2
    linarith only [h0,h1,h2]
  refine ⟨t,ht,fun n => ?_,?_⟩
  · have h₁ := (abs_sub _ _).trans (add_le_add (hb F n) (hb U n))
    change ∀ n, |corr U n-t n| ≤ 2 at hbd
    calc
      _ = |(corr F n-corr U n)+(corr U n-t n)| := by rw [sub_add_sub_cancel]
      _ ≤ _ := (abs_add_le ..).trans (by linarith only [h₁,hbd n])
  · filter_upwards [hs,eventually_gt_atTop 0] with N hN hpos
    have he : integerSquareMean (corr F-corr U) N ≤ r := by
      apply (integerMean_mono N (g := fun _ => r) (fun n => ?_)).trans_eq (integerMean_const hpos r)
      change (corr F n-corr U n)^2 ≤ r
      simpa only [sq_abs,Real.sq_sqrt hr.le] using pow_le_pow_left₀ (abs_nonneg _) (herr n) 2
    have H := integerSquareMean_add_le (corr F-corr U) (corr U-t) N
    rw [sub_add_sub_cancel] at H
    change integerSquareMean (corr U-t) N ≤ r at hN
    dsimp [r] at hN he
    linarith only [hN,he,H]

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Submodule MeasureTheory Filter

noncomputable section

def IsToralOrbitSequence (u : ℕ → ℝ) : Prop :=
  ∃ (M : ToralCosetPresentation) (τ : M.H) (x : M.Q) (F : C(M.Q,ℂ)),
    ∀ n : ℕ, u n = (F ((τ^n)⁻¹ • x)).re

theorem IsToralOrbitSequence.statistics {u : ℕ → ℝ} (h : IsToralOrbitSequence u) :
    IntegerDilationCancellation u ∧ ∀ d : ℕ, 0 < d → HasIntegerMean (fun n => u (d*n)) := by
  obtain ⟨M,τ,x,F,hu⟩ := h
  rw [funext hu]
  exact M.orbit_statistics τ x F

theorem IsToralOrbitSequence.mul {u v : ℕ → ℝ} (hu : IsToralOrbitSequence u) (hv : IsToralOrbitSequence v) :
    IsToralOrbitSequence (fun n => u n*v n) := by
  obtain ⟨M,τ,x,F,hF⟩ := hu
  obtain ⟨N,σ,y,G,hG⟩ := hv
  obtain ⟨E,hE⟩ := M.product_chart N
  let P := M.product N
  let z := E.symm (x,y)
  let U : C(P.Q,ℂ) := ⟨fun q => ((F (E q).1).re*(G (E q).2).re : ℝ),
    Complex.continuous_ofReal.comp ((Complex.continuous_re.comp (F.continuous.comp (continuous_fst.comp E.continuous))).mul
      (Complex.continuous_re.comp (G.continuous.comp (continuous_snd.comp E.continuous))))⟩
  refine ⟨P,(τ,σ),z,U,fun n => ?_⟩
  change u n*v n = _
  rw [hF,hG]
  change _ = (F (E ((((τ,σ)^n)⁻¹ : M.H × N.H) • z)).1).re*(G (E ((((τ,σ)^n)⁻¹ : M.H × N.H) • z)).2).re
  rw [hE,show E z = (x,y) from E.apply_symm_apply _]
  rfl

theorem signed_toral_orbit_sequence (M : ToralCosetPresentation) (τ : M.H) (x : M.Q) (a : ℤ) (F : C(M.Q,ℂ)) :
    IsToralOrbitSequence (fun n : ℕ => (F (τ^(a*n) • x)).re) := by
  refine ⟨M,(τ^a)⁻¹,x,F,fun n => ?_⟩
  change (F (τ^(a*(n:ℤ)) • x)).re = _
  rw [inv_pow,inv_inv,zpow_mul,zpow_natCast]

def toralOrbitClass : Submodule ℝ (ℕ → ℝ) := Submodule.span ℝ {f | IsToralOrbitSequence f}

theorem toralOrbitClass_properties :
    (∀ u ∈ toralOrbitClass, IntegerDilationCancellation u) ∧
    (∀ u ∈ toralOrbitClass, ∀ v ∈ toralOrbitClass, ∀ d : ℕ, 0 < d → HasIntegerMean (fun n => u (d*n)*v (d*n))) :=
  dilation_span_properties _ (fun _ h => h.statistics.1) (fun _ hu _ hv => (hu.mul hv).statistics.2)

theorem toralOrbitClass_contains_triples (M : ToralCosetPresentation) (τ : M.H) (a b c : ℤ) :
    ContainsHomogeneousTriples (liftOriginLattice M.p M.e) τ a b c toralOrbitClass := by
  intro g _ x
  apply Submodule.subset_span
  exact (signed_toral_orbit_sequence M τ x a (g 0)).mul
    ((signed_toral_orbit_sequence M τ x b (g 1)).mul (signed_toral_orbit_sequence M τ x c (g 2)))

variable {X W : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace W]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure W} {T : StationaryIntAction X μ} {S : StationaryIntAction W ν}

/-- A quadratic cover of the actual observed factor suffices: every
finite homogeneous approximation belongs to one common real class,
including all cross means between different models and starting points. -/
theorem AbelianQuadraticCover.sample_three_toral (A : AbelianQuadraticCover T S)
    (a b c : ℤ) (f : Fin 3 → UnitObservation W) {η : ℝ} (hη : 0 < η) :
    ∃ t ∈ toralOrbitClass, (∀ n, |threeOrbitCorrelation S a b c (f 0) (f 1) (f 2) n-t n| ≤ 4) ∧
      ∀ᶠ N in atTop, integerSquareMean (threeOrbitCorrelation S a b c (f 0) (f 1) (f 2)-t) N ≤ η := by
  apply A.sample_three a b c f toralOrbitClass toralOrbitClass_properties.2 _ hη
  intro M L x₀
  exact toralOrbitClass_contains_triples (L.toralPresentation x₀) _ a b c

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function MeasureTheory Filter

noncomputable section

local instance (n : ℕ) : MetricSpace (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (MetricSpace (Fin n → Fin n → ℂ))
local instance (n : ℕ) : BorelSpace (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (BorelSpace (Fin n → Fin n → ℂ))
local instance (n : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) := finiteUnitary_compact n
local instance (n : ℕ) : MulAction (Matrix.unitaryGroup (Fin n) ℂ) (CoordinateBall n) := coordinateBallAction n
local instance (n : ℕ) : ContinuousSMul (Matrix.unitaryGroup (Fin n) ℂ) (CoordinateBall n) := continuous_coordinateBallAction n
local instance (n : ℕ) : CompactSpace (CoordinateBall n) := coordinateBall_compact n
local instance (n : ℕ) : Nonempty (CoordinateBall n) := ⟨coordinateBallZero n⟩

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Sample the three correlations of an observation of an actual joint
cut from the same class of homogeneous sequences, on the original system. -/
theorem sample_joint_cut_observation (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    {n : ℕ} (v : Fin n → UnitObservation (fullCubeCoordinates 2 T).cube.Space)
    (t : Fin n → ℝ) (ht : ∀ i, 0 < t i) (q : UnitObservation (LawSignal × CutTuple t))
    (a b c : ℤ) {η : ℝ} (hη : 0 < η) :
    let u := q.pullback (jointCutCode T v t ht) (measurable_jointCutCode T v t ht)
    let F := threeOrbitCorrelation T a b c u u u
    ∃ s ∈ toralOrbitClass, (∀ n, |F n-s n| ≤ 4) ∧ ∀ᶠ N in atTop, integerSquareMean (F-s) N ≤ η := by
  dsimp only
  let p := T.factorCode (cornerFactor 2 T)
  let S := T.codedBase (cornerFactor_le 2 T) (cornerFactor_invariant 2 T)
  have hp : Measurable p := (T.measurable_factorCode (cornerFactor_invariant 2 T)).mono (cornerFactor_le 2 T) le_rfl
  let : IsProbabilityMeasure (μ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  let z := jointCutCode T v t ht
  have hz : MeasurePreserving z μ (μ.map z) := ⟨measurable_jointCutCode T v t ht,rfl⟩
  let : IsProbabilityMeasure (μ.map z) := (Measure.isProbabilityMeasure_map_iff hz.measurable.aemeasurable).mpr inferInstance
  let : SMul (CutTupleGroup t) (CutTuple t) := (cutTupleAction t).toSMul
  let : MulAction (CutTupleGroup t) (CutTuple t) := cutTupleAction t
  let : ContinuousSMul (CutTupleGroup t) (CutTuple t) := cutTupleContinuousAction t
  obtain ⟨C,A,hpure,htime⟩ := joint_conditioned_cut_factor T v t ht hE
  let γ := (μ.map p).prod (compactHaarProbability A.Fiber)
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  let p₂ := E.factorCode (cornerFactor 2 E)
  have hp₂ : Measurable p₂ := (E.measurable_factorCode (cornerFactor_invariant 2 E)).mono (cornerFactor_le 2 E) le_rfl
  let : IsProbabilityMeasure (γ.map p₂) := (Measure.isProbabilityMeasure_map_iff hp₂.aemeasurable).mpr inferInstance
  obtain ⟨Q⟩ := A.quadratic_cover (coded_cornerFactor_eq T 1) hpure
  rw [threeOrbitCorrelation_pullback T A.coordinateAction z hz htime a b c q q q]
  exact Q.sample_three_toral a b c (fun _ => q) hη

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The raw triple of any real unit observation on an ergodic component
can be approximated in ordinary square mean by the common toral class.
The uniform error bound is independent of the component and precision. -/
theorem ergodic_three_toral_approx (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    (a b c : ℤ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : UnitObservation X) {η : ℝ} (hη : 0 < η) :
    let C := threeOrbitCorrelation T a b c f f f
    ∃ s ∈ toralOrbitClass, (∀ n, |C n-s n| ≤ 6) ∧ ∀ᶠ N in atTop, integerSquareMean (C-s) N ≤ η := by
  let C (u : UnitObservation X) := threeOrbitCorrelation T a b c u u u
  let F := cornerProjection 3 T f
  have hF : Measurable[cornerFactor 3 T] F.val := f.measurable.stronglyMeasurable.integral_condExpKernel.measurable
  have hnull : IntegerMeanNull (C f-C F) := threeOrbitCorrelation_cornerFactor T a b c hab hac hbc f f f
  let r := η/16
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨m,v,t,ht,q,hq⟩ := exists_joint_cut_observation T F hF (div_pos (Real.sqrt_pos.mpr hr) (by norm_num : (0:ℝ)<3))
  let u := q.pullback (jointCutCode T v t ht) (measurable_jointCutCode T v t ht)
  have hd (n : ℕ) : |(C F-C u) n| ≤ Real.sqrt r := by
    apply (threeOrbitCorrelation_L1_bound T a b c F F F u u u n).trans
    change (∫ x, |F x-u x| ∂μ) ≤ Real.sqrt r/3 at hq
    linarith only [hq]
  obtain ⟨s,hs,hbd,hfit⟩ := sample_joint_cut_observation T hE v t ht q a b c hr
  have hb (u : UnitObservation X) (n : ℕ) : |C u n| ≤ 1 :=
    abs_fiberIntegral_le μ (orbitTripleValue_unit T a b c u u u) n
  refine ⟨s,hs,fun n => ?_,?_⟩
  · change |C f n-s n| ≤ 6
    have h := (abs_sub _ _).trans (add_le_add (hb f n) (hb u n))
    change ∀ n, |C u n-s n| ≤ 4 at hbd
    rw [show C f n-s n = (C f n-C u n)+(C u n-s n) by ring]
    exact (abs_add_le ..).trans (by linarith only [h,hbd n])
  · filter_upwards [hnull.eventually_le_const hr,hfit,eventually_gt_atTop 0] with N hn hN hpos
    have he : integerSquareMean (C F-C u) N ≤ r := by
      apply (integerMean_mono N (g := fun _ => r) (fun n => ?_)).trans_eq (integerMean_const hpos r)
      simpa only [sq_abs,Real.sq_sqrt hr.le] using pow_le_pow_left₀ (abs_nonneg _) (hd n) 2
    have h₁ := integerSquareMean_add_le (C f-C F) (C F-C u) N
    have h₂ := integerSquareMean_add_le (C f-C u) (C u-s) N
    rw [sub_add_sub_cancel] at h₁ h₂
    change integerSquareMean (C u-s) N ≤ r at hN
    change integerSquareMean (C f-s) N ≤ η
    dsimp [r] at he hn hN
    linarith only [h₁,h₂,hn,he,hN,hη]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Filter

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Disintegrate the raw observables before choosing any characteristic
factor or approximation. Only the component integrals, and not their
approximating witnesses, need to vary measurably with the component. -/
theorem meanDilationApproximation_of_ergodic_components (U : X → X) (hU : MeasurePreserving U μ μ)
    (G : ℕ → UnitObservation X) (A : Submodule ℝ (ℕ → ℝ)) {D : ℝ} (hD : 0 ≤ D)
    (hcan : ∀ f ∈ A, IntegerDilationCancellation f)
    (hpair : ∀ f ∈ A, ∀ g ∈ A, ∀ d : ℕ, 0 < d → HasIntegerMean (fun n => f (d*n)*g (d*n)))
    (hfit : ∀ (ρ : ProbabilityMeasure X), Ergodic U ρ.toMeasure → ∀ η : ℝ, 0 < η →
      ∃ s ∈ A, (∀ n, |(∫ x, G n x ∂ρ.toMeasure)-s n| ≤ D) ∧
        ∀ᶠ N in atTop, integerSquareMean ((fun n => ∫ x, G n x ∂ρ.toMeasure)-s) N ≤ η) :
    HasMeanDilationApproximation (fun n => ∫ x, G n x ∂μ) := by
  classical
  let K := ergodicComponentKernel μ U
  let v (x : X) (n : ℕ) := ∫ y, G n y ∂K x
  let u (x : X) : ℕ → ℝ := if Ergodic U (K x) then v x else 0
  have he : u =ᵐ[μ] v := (ae_ergodic_ergodicComponentKernel hU).mono fun x hx => ite_eq_left hx
  have hm (n : ℕ) : AEStronglyMeasurable (fun x => u x n) μ :=
    ((G n).measurable.stronglyMeasurable.integral_kernel (κ := K)).aestronglyMeasurable.congr
      (he.mono fun x hx => congrFun hx.symm n)
  have hb (x : X) (n : ℕ) : |u x n| ≤ 1 := by
    by_cases hx : Ergodic U (K x)
    · rw [show u x = v x from ite_eq_left hx]
      exact abs_fiberIntegral_le (K x) (u := fun y n => G n y) (fun y m => (G m).unit y) n
    · simp [u,hx]
  have hf (x : X) (η : ℝ) (hη : 0 < η) : ∃ s ∈ A, (∀ n, |u x n-s n| ≤ D) ∧
      ∀ᶠ N in atTop, integerSquareMean (u x-s) N ≤ η := by
    by_cases hx : Ergodic U (K x)
    · rw [show u x = v x from ite_eq_left hx]
      exact hfit (ergodicComponentProbMeasure μ U x) hx η hη
    · rw [show u x = 0 from ite_eq_right hx]
      exact ⟨0,A.zero_mem,fun n => by simpa using hD,Eventually.of_forall fun N => by simpa [integerSquareMean] using hη.le⟩
  have hmix : fiberIntegral μ u = fun n => ∫ x, G n x ∂μ := by
    funext n
    have hcond := condExp_invariants_ae_eq_integral_ergodicComponentKernel U ((G n).integrable (μ := μ))
    have hv : (fun x => u x n) =ᵐ[μ] fun x => v x n := he.mono fun x hx => congrFun hx n
    exact (integral_congr_ae (hv.trans hcond.symm)).trans
      (integral_condExp (MeasurableSpace.invariants_le U))
  rw [←hmix]
  exact meanDilationApproximation_fiberIntegral μ zero_le_one hm hb A hcan hpair hf

/-- The triple correlation of a stationary probability system admits
integer mean-dilation approximation for every three distinct slopes. -/
theorem threeOrbitCorrelation_meanDilationApproximation (T : StationaryIntAction X μ) (a b c : ℤ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : UnitObservation X) :
    HasMeanDilationApproximation (threeOrbitCorrelation T a b c f f f) := by
  let G (n : ℕ) : UnitObservation X := ⟨fun x => orbitTripleValue T a b c f f f x n,
    orbitTripleValue_measurable T a b c f f f n,fun x => orbitTripleValue_unit T a b c f f f x n⟩
  apply meanDilationApproximation_of_ergodic_components (T.shift 1) (T.preserves 1) G toralOrbitClass
    (D := 6) (by norm_num) toralOrbitClass_properties.1 toralOrbitClass_properties.2
  intro ρ hE η hη
  let S := stationaryOfGenerator ρ.toMeasure T.shift T.shift_zero T.shift_add (fun k => (T.preserves k).measurable) hE.1
  exact ergodic_three_toral_approx S hE a b c hab hac hbc f hη

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Finset

/-- The three-shift instance of the frozen logarithmically averaged
odd-order Chowla statement, for arbitrary distinct natural shifts. -/
theorem three_point_log_averaged_chowla (h : Fin 3 → ℕ) (hh : Function.Injective h)
    {ε : ℝ} (hε : 0 < ε) : ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |∑ n ∈ Icc 1 ⌊x⌋₊, (∏ j, (-1 : ℝ)^(n+h j).primeFactorsList.length)/(n : ℝ)| ≤ ε * Real.log x := by
  apply estimate_of_mean_dilation_approximation (k := 1) h _ hε
  intro F hF
  obtain ⟨ν,hν,hrep⟩ := hF.exists_three_orbit_representation
  rw [hrep]
  have hd {i j : Fin 3} (hij : i ≠ j) : (h i : ℤ) ≠ (h j : ℤ) := fun e => hij (hh (Int.ofNat_injective e))
  exact threeOrbitCorrelation_meanDilationApproximation (signalAction ν hν) _ _ _
    (hd (by decide : (0:Fin 3) ≠ 1)) (hd (by decide : (0:Fin 3) ≠ 2)) (hd (by decide : (1:Fin 3) ≠ 2))
    coordinateObservation

end OddLogChowla

end

section

namespace OddLogChowla

open Finset Function

/-- All odd arities from the toral orbit estimates for tuples of length
five or more. The one- and three-shift branches are unconditional. -/
theorem odd_log_chowla_of_toral_orbits (hgeo : ∀ (j : ℕ) (h : Fin (2*j+5) → ℕ), Injective h →
    HasToralOrbitCancellation (2*j+3) (fun i => (h i : ℤ))) :
    ∀ (k : ℕ) (h : Fin (2*k+1) → ℕ), Injective h → ∀ ε : ℝ, 0 < ε →
      ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |∑ n ∈ Icc 1 ⌊x⌋₊, (∏ j, (-1 : ℝ)^(n+h j).primeFactorsList.length)/(n : ℝ)| ≤ ε * Real.log x := by
  intro k h hh ε hε
  cases k with
  | zero => exact one_point h ε hε
  | succ k =>
    cases k with
    | zero => exact three_point_log_averaged_chowla h hh hε
    | succ j => exact odd_point_of_toral_orbit_cancellation (j+1) h hh (hgeo j h hh) hε

end OddLogChowla

end
