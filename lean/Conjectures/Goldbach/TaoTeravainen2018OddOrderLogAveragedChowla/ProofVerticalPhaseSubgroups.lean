import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofPureRotationDifferences
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofComponentPhaseDescent
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTwistedProductCoboundary
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSquareCharacterModes
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCornerFactorMaps
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofHigherVerticalDifferences
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofModuleOrbits
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofQuadraticAbelianExtension
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofMeasuredPhaseMotionTopology
import Mathlib.Topology.Algebra.OpenSubgroup

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Vanishing of every translation difference in circle cohomology on
an ergodic rotation implies a scalar times a single time coboundary. -/
theorem quasi_of_pure_rotation_differences (a : G) (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    {f : G → Circle} (hf : Measurable f)
    (h : ∀ s, HasInvariantPhase (fun x => a*x) (rotationDifference f s) (compactHaarProbability G)) :
    rotationQuasiCoboundary a f := by
  let H := compactHaarProbability G
  let T := haarRotation a
  have he : Ergodic (T.shift 1) H := by simpa only [T,haarRotation,zpow_one] using hE
  let q (z : G × G) := rotationDifference f z.1 z.2
  have hq : Measurable q := (hf.comp (measurable_fst.mul measurable_snd)).div (hf.comp measurable_snd)
  have hs (s : G) : HasInvariantPhase (T.shift 1) (fun x => q (s,x)) H := by
    simpa only [T,haarRotation,zpow_one,q,H] using h s
  obtain ⟨b,hb,ht⟩ := joint_circle_coboundary H T he q hq (ae_of_all _ hs)
  let p (z : G × G) := (z.2/z.1,z.1)
  have hP : MeasurePreserving p (H.prod H) (H.prod H) := Measure.measurePreserving_swap.comp (measurePreserving_prod_div H H)
  have hc : ∀ᵐ z ∂H.prod H, (b ∘ p) (T.shift 1 z.1,T.shift 1 z.2) = (f z.2/f z.1)*(b ∘ p) z := by
    filter_upwards [hP.quasiMeasurePreserving.ae ht] with z hz
    change b (z.2/z.1,a^(1:ℤ)*z.1) = (f ((z.2/z.1)*z.1)/f z.1)*b (z.2/z.1,z.1) at hz
    change b ((a^(1:ℤ)*z.2)/(a^(1:ℤ)*z.1),a^(1:ℤ)*z.1) = (f z.2/f z.1)*b (z.2/z.1,z.1)
    simpa only [mul_div_mul_left_eq_div,div_mul_cancel] using hz
  obtain ⟨d,v,hv,hh⟩ := scalar_coboundary_of_circle_kernel T he f hf (b ∘ p) (hb.comp hP.measurable) hc
  exact ⟨d,v,hv,by simpa only [T,haarRotation,zpow_one] using hh⟩

/-- The positive-power root theorem for scalar CL cocycles on an ergodic
compact abelian rotation (Host–Kra, Lemma 8.2). -/
theorem rotationQuasiCoboundary_of_power (a : G) (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    {f : G → Circle} (hf : Measurable f) (hcl : ∀ s, HasScalarDifference a f s)
    {n : ℕ} (hn : 0 < n) (hp : rotationQuasiCoboundary a fun x => f x^n) : rotationQuasiCoboundary a f := by
  exact quasi_of_pure_rotation_differences a hE hf (pure_differences_of_quasi_power a hE hf hcl hn hp)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {X Y : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {η : Measure Y} [IsProbabilityMeasure η]

theorem hasCubePhase_pullback_ae (T : StationaryIntAction X μ) (S : StationaryIntAction Y η) (d : ℕ)
    (p : X → Y) (hp : MeasurePreserving p μ η) (ht : ∀ k, p ∘ T.shift k =ᵐ[μ] S.shift k ∘ p)
    (q : Y → Circle) (hq : HasCubePhase S d q) : HasCubePhase T d (q ∘ p) := by
  let C (j : ℕ) := fullCubeCoordinateFactorAE (hp := hp) ht j
  have he (j : ℕ) : (C j).full = fullCubeFactorMap T S p j := by
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg₂ Prod.map ih ih
  obtain ⟨b,hb,hbt⟩ := hq
  refine ⟨b ∘ (C d).full,hb.comp (C d).preserves.measurable,?_⟩
  filter_upwards [(C d).preserves.quasiMeasurePreserving.ae hbt,(C d).time_ae 1] with z hz hc
  change b ((C d).full ((fullCubeCoordinates d T).cube.diagonal.shift 1 z)) =
    circleCubeMode T d (q ∘ p) z * b ((C d).full z)
  rw [hc,hz]
  congr 1
  simp only [circleCubeMode,he,fullCubeFactorMap_vertex,comp_apply]

theorem hasCubePhase_one_iff_quasi (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    (q : X → Circle) (hq : Measurable q) : HasCubePhase T 1 q ↔
      ∃ (a : Circle) (b : X → Circle), Measurable b ∧ ∀ᵐ x ∂μ, q x = a*(b (T.shift 1 x)/b x) := by
  constructor
  · rintro ⟨W,hW,ht⟩
    change X × X → Circle at W
    apply scalar_coboundary_of_circle_kernel T hE q hq (fun z => (W z)⁻¹) hW.inv
    change ∀ᵐ z ∂relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1)),
      W (T.shift 1 z.1,T.shift 1 z.2) = q z.1 / q z.2 * W z at ht
    rw [ergodic_relativeSquare_eq_prod T hE] at ht
    filter_upwards [ht] with z hz
    rw [hz,mul_inv_rev,inv_div,mul_comm]
  · rintro ⟨a,b,hb,hbt⟩
    apply (hasCubePhase_iff_of_ae_gauge T 1 (fun _ => a) q b hb hbt).mp
    refine ⟨fun _ => 1,measurable_const,ae_of_all _ fun z => ?_⟩
    change (1 : Circle) = (a/a)*1
    simp

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

theorem rotation_cl_of_type_two (a : G) (hE : Ergodic ((haarRotation a).shift 1) (compactHaarProbability G))
    (q : G → Circle) (hq : Measurable q) (ht : HasCubePhase (haarRotation a) 2 q) (s : G) :
    HasScalarDifference a q s := by
  let T := haarRotation a
  let ξ := compactHaarProbability G
  let L := fun x : G => s*x
  have hL := measurePreserving_mul_left ξ s
  have hroot : MeasurePreserving (singleCubeRoot T L 1) (fullCubeCoordinates 1 T).cube.measure (fullCubeCoordinates 1 T).cube.measure := by
    change MeasurePreserving (Prod.map L id) (relativeSquare ξ (MeasurableSpace.invariants_le (T.shift 1)))
      (relativeSquare ξ (MeasurableSpace.invariants_le (T.shift 1)))
    rw [ergodic_relativeSquare_eq_prod T hE]
    exact hL.prod (MeasurePreserving.id ξ)
  have h := vertical_difference_quasi_coboundary T 1 L hL.measurable (fun k x => mul_left_comm _ _ _) hroot hE q hq ht
  simpa only [T,haarRotation,zpow_one,HasScalarDifference,rotationDifference,L] using h

theorem rotation_type_root (a : G) (hE : Ergodic ((haarRotation a).shift 1) (compactHaarProbability G))
    (q : G → Circle) (hq : Measurable q) {n : ℕ} (hn : 0 < n) (ht : HasCubePhase (haarRotation a) 2 q)
    (hp : HasCubePhase (haarRotation a) 1 (fun x => q x^n)) : HasCubePhase (haarRotation a) 1 q := by
  let T := haarRotation a
  have hcl := rotation_cl_of_type_two a hE q hq ht
  have hpow := (hasCubePhase_one_iff_quasi T hE _ (hq.pow_const n)).mp hp
  have h := rotationQuasiCoboundary_of_power a (by simpa only [haarRotation,zpow_one] using hE) hq hcl hn
    (by simpa only [T,haarRotation,zpow_one,rotationQuasiCoboundary] using hpow)
  exact (hasCubePhase_one_iff_quasi T hE q hq).mpr (by simpa only [T,haarRotation,zpow_one,rotationQuasiCoboundary] using h)

/-- On every ergodic order-one system the square type of a circle cocycle
and the first type of one positive power imply the first type of the cocycle. -/
theorem order_one_type_root (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    (horder : cornerFactor 2 T = mX) (q : X → Circle) (hq : Measurable q) {n : ℕ} (hn : 0 < n)
    (ht : HasCubePhase T 2 q) (hp : HasCubePhase T 1 (fun x => q x^n)) : HasCubePhase T 1 q := by
  obtain ⟨M⟩ := kronecker_rotation_model T hE horder
  let S := haarRotation M.generator
  let r := M.readout
  have ht' := hasCubePhase_pullback_ae S T 2 r M.lifts M.readout_time q ht
  have hp' := hasCubePhase_pullback_ae S T 1 r M.lifts M.readout_time _ hp
  have h1 := rotation_type_root M.generator (M.rotation_ergodic hE) (q ∘ r) (hq.comp M.lifts.measurable) hn ht' hp'
  have h := hasCubePhase_pullback_ae T S 1 M.code M.projects (fun k => M.time.mono fun _ hx => hx k) _ h1
  exact (hasCubePhase_congr T 1 (M.decode.fun_comp q)).mp h

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Function Set Filter

noncomputable section

variable {X Y : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
  [mY : MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
  {ν : Measure Y} [IsProbabilityMeasure ν]

/-- Both coordinates of any stationary joining of two order-d systems
are measurable on its order-d factor. Together they generate the joining. -/
theorem cornerFactor_joining_of_pure (T : StationaryIntAction X μ) (S : StationaryIntAction Y ν)
    {γ : Measure (X × Y)} [IsProbabilityMeasure γ] (V : StationaryIntAction (X × Y) γ) (d : ℕ)
    (hX : cornerFactor d T = mX) (hY : cornerFactor d S = mY)
    (h₁ : MeasurePreserving Prod.fst γ μ) (h₂ : MeasurePreserving Prod.snd γ ν)
    (ht₁ : ∀ k z, (V.shift k z).1 = T.shift k z.1) (ht₂ : ∀ k z, (V.shift k z).2 = S.shift k z.2) :
    cornerFactor d V = (inferInstance : MeasurableSpace (X × Y)) := by
  have h₁' := measurable_cornerFactor_map (T := V) (S := T) h₁ ht₁ d
  have h₂' := measurable_cornerFactor_map (T := V) (S := S) h₂ ht₂ d
  rw [hX] at h₁'
  rw [hY] at h₂'
  exact le_antisymm (cornerFactor_le d V) (h₁'.prodMk h₂')

/-- Almost every ergodic self-joining in the first cube retains the order
of the original system. The two marginal laws are individually forced by
ergodicity of the base. -/
theorem ae_square_components_pure (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ) (d : ℕ)
    (hord : cornerFactor d T = mX) :
    let V := T.cubeStep
    let γ := relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))
    ∀ᵐ z ∂γ, ∃ h : Ergodic (V.shift 1) (ergodicComponentKernel γ (V.shift 1) z),
      cornerFactor d (V.withInvariantMeasure _ h.toMeasurePreserving) = (inferInstance : MeasurableSpace (X × X)) := by
  let V := T.cubeStep
  let γ := relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))
  have h₁ : MeasurePreserving Prod.fst γ μ := ⟨measurable_fst,relativeSquare_map_fst μ (MeasurableSpace.invariants_le (T.shift 1))⟩
  have h₂ : MeasurePreserving Prod.snd γ μ := ⟨measurable_snd,relativeSquare_map_snd μ (MeasurableSpace.invariants_le (T.shift 1))⟩
  have ha := ae_ergodicComponent_projects (V.preserves 1) hE h₁ (fun _ => rfl)
  have hb := ae_ergodicComponent_projects (V.preserves 1) hE h₂ (fun _ => rfl)
  filter_upwards [ha,hb,ae_ergodic_ergodicComponentKernel (V.preserves 1)] with z h₁z h₂z he
  exact ⟨he,cornerFactor_joining_of_pure T T (V.withInvariantMeasure _ he.toMeasurePreserving) d hord hord
    ⟨measurable_fst,h₁z⟩ ⟨measurable_snd,h₂z⟩ (fun _ _ => rfl) (fun _ _ => rfl)⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Function Set Filter Finset
open scoped Topology ProbabilityTheory MeasureTheory

noncomputable section

variable {I X : Type*} [MeasurableSpace I] [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] (T : StationaryIntAction X μ)
  (K : Kernel I X) [IsMarkovKernel K] (hK : ∀ i, MeasurePreserving (T.shift 1) (K i) (K i))

private def squareRowLag (f g : UnitObservation X) (j : ℕ) : UnitObservation I := by
  let F := f.mul (g.pullback (T.shift j) (T.preserves _).measurable)
  exact ⟨fun i => ∫ x, F x ∂K i,F.measurable.stronglyMeasurable.integral_kernel.measurable,
    fun i => abs_fiberIntegral_le (K i) (u := fun x _ => F x) (fun x _ => F.unit x) 0⟩

omit [StandardBorelSpace X] [IsProbabilityMeasure μ] in
private theorem measurable_squareRowWindow (f g : UnitObservation X) (N : ℕ) :
    Measurable (fun i => windowMean N (fun j => squareRowLag T K f g j i)) := by
  simp only [windowMean_real]
  exact (Finset.measurable_sum _ fun j _ => (squareRowLag T K f g j).measurable).div_const _

omit [StandardBorelSpace X] in
private theorem tensorIndicator_integral (ν : Measure (X × X)) {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (∫ z, (UnitObservation.indicatorOne s hs) z.1*(UnitObservation.indicatorOne t ht) z.2 ∂ν) = ν.real (s ×ˢ t) := by
  rw [←integral_indicator_one (hs.prod ht)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    by_cases hx : z.1 ∈ s <;> by_cases hy : z.2 ∈ t <;> simp [UnitObservation.indicatorOne,Set.indicator,Set.mem_prod,hx,hy]

omit [IsProbabilityMeasure μ] in
include hK in
theorem measurable_relativeSquare_rows :
    Measurable (fun i => relativeSquare (K i) (MeasurableSpace.invariants_le (T.shift 1))) := by
  let Q i := relativeSquare (K i) (MeasurableSpace.invariants_le (T.shift 1))
  apply Measure.measurable_of_measurable_coe
  intro s hs
  change Measurable (fun i => Q i s)
  induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic _ hs =>
    obtain ⟨s,hs,t,ht,rfl⟩ := hs
    let f := UnitObservation.indicatorOne s hs
    let g := UnitObservation.indicatorOne t ht
    have hm : Measurable (fun i => (Q i).real (s ×ˢ t)) := by
      apply measurable_of_tendsto_metrizable (measurable_squareRowWindow T K f g)
      apply tendsto_pi_nhds.mpr
      intro i
      change Tendsto (fun N => windowMean N (fun j => ∫ x, f x*g (T.shift j x) ∂K i)) atTop (𝓝 ((Q i).real (s ×ˢ t)))
      rw [←tensorIndicator_integral (Q i) hs ht]
      exact tendsto_relativeSquare_product (T.withInvariantMeasure (K i) (hK i)) f g
    simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hm.ennreal_ofReal
  | compl s hs ih =>
    simp only [measure_compl hs (measure_ne_top _ _),measure_univ]
    exact measurable_const.sub ih
  | iUnion f hd hf ih =>
    simp only [measure_iUnion hd hf]
    exact Measurable.tsum ih

/-- Apply the relatively independent square to a Borel family of stationary
probability laws with common time transformation. -/
def stationarySquareKernel : Kernel I (X × X) :=
  ⟨fun i => relativeSquare (K i) (MeasurableSpace.invariants_le (T.shift 1)),measurable_relativeSquare_rows T K hK⟩

instance : IsMarkovKernel (stationarySquareKernel T K hK) := ⟨fun i =>
  inferInstanceAs (IsProbabilityMeasure (relativeSquare (K i) (MeasurableSpace.invariants_le (T.shift 1))))⟩

theorem stationarySquareKernel_invariant (i : I) (k : ℤ) :
    MeasurePreserving (T.cubeStep.shift k) (stationarySquareKernel T K hK i) (stationarySquareKernel T K hK i) :=
  (T.withInvariantMeasure (K i) (hK i)).cubeStep.preserves k

private theorem integral_kernel_mixture {Y : Type*} [MeasurableSpace Y] (J : Kernel I Y) [IsMarkovKernel J]
    (σ : Measure I) [IsProbabilityMeasure σ] (v : UnitObservation Y) :
    (∫ y, v y ∂((J : I → Measure Y) ∘ₘ σ)) = ∫ i, ∫ y, v y ∂J i ∂σ := by
  have hi : Integrable v.val ((J : I → Measure Y) ∘ₘ σ) := v.integrable
  exact Kernel.integral_comp (κ := Kernel.const Unit σ) (η := J) (a := ()) hi

/-- Squaring commutes with an arbitrary mixture of invariant probability
laws. The Cesàro limits for bounded rectangle tests pass through the mixture
by dominated convergence. -/
theorem stationarySquareKernel_mixture (σ : Measure I) [IsProbabilityMeasure σ]
    (hmix : (K : I → Measure X) ∘ₘ σ = μ) :
    (stationarySquareKernel T K hK : I → Measure (X × X)) ∘ₘ σ =
      relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1)) := by
  let Q := stationarySquareKernel T K hK
  apply Measure.ext_prod
  intro s t hs ht
  let f := UnitObservation.indicatorOne s hs
  let g := UnitObservation.indicatorOne t ht
  let A (n : ℕ) := squareRowLag T K f g n
  let Z (n : ℕ) (i : I) := windowMean n (fun j => A j i)
  let M (i : I) := ∫ z, (f.tensor g) z ∂Q i
  have hloc (i : I) : Tendsto (fun n => Z n i) atTop (𝓝 (M i)) :=
    tendsto_relativeSquare_product (T.withInvariantMeasure (K i) (hK i)) f g
  have hb (N : ℕ) : ∀ᵐ i ∂σ, ‖Z N i‖ ≤ 1 := ae_of_all _ fun i => by
    rcases N.eq_zero_or_pos with rfl|hN
    · simp [Z,windowMean]
    · exact (windowMean_norm_le N _).trans (windowMean_le_const hN fun j _ => (Real.norm_eq_abs _).trans_le ((A j).unit i))
  have hd := tendsto_integral_of_dominated_convergence (μ := σ) (fun _ => (1:ℝ))
    (fun n => (measurable_squareRowWindow T K f g n).aestronglyMeasurable)
    (integrable_const 1) hb (ae_of_all _ hloc)
  have hstep (j : ℕ) : (∫ i, A j i ∂σ) = ∫ x, f x * g (T.shift j x) ∂μ := by
    have he := integral_kernel_mixture K σ (f.mul (g.pullback (T.shift j) (T.preserves _).measurable))
    rw [hmix] at he
    exact he.symm
  have hseq (N : ℕ) : (∫ i, Z N i ∂σ) = windowMean N (fun j => ∫ x, f x*g (T.shift j x) ∂μ) := by
    simp only [Z,windowMean_real]
    rw [integral_div,integral_finsetSum _ (fun j _ => (A j).integrable)]
    simp only [hstep]
  have hglob := tendsto_relativeSquare_product T f g
  have he := tendsto_nhds_unique (hd.congr hseq) hglob
  apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp
  calc
    _ = ∫ z, (f.tensor g) z ∂((Q : I → Measure (X × X)) ∘ₘ σ) := (tensorIndicator_integral _ hs ht).symm
    _ = ∫ i, M i ∂σ := integral_kernel_mixture Q σ (f.tensor g)
    _ = _ := he.trans (tensorIndicator_integral _ hs ht)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ProbabilityTheory MeasureTheory

noncomputable section

universe u v
variable {I : Type v} [MeasurableSpace I] {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- Type on every level commutes with any probability mixture of stationary
rows. Only the conditional laws enter, so exceptional transfer functions
on different rows need not be chosen coherently. -/
theorem hasCubePhase_iff_ae_rows (d : ℕ) (T : StationaryIntAction X μ) (K : Kernel I X) [IsMarkovKernel K]
    (hK : ∀ i, MeasurePreserving (T.shift 1) (K i) (K i)) (σ : Measure I) [IsProbabilityMeasure σ]
    (hmix : (K : I → Measure X) ∘ₘ σ = μ) (q : X → Circle) (hq : Measurable q) :
    HasCubePhase T d q ↔ ∀ᵐ i ∂σ, HasCubePhase (T.withInvariantMeasure (K i) (hK i)) d q := by
  induction d generalizing X with
  | zero =>
    exact phase_iff_ae_kernel_phase K hmix (T.preserves 1) (ae_of_all _ hK) q hq
  | succ d ih =>
    let Q := stationarySquareKernel T K hK
    let r (z : X × X) := q z.1/q z.2
    have hr : Measurable r := (hq.comp measurable_fst).div (hq.comp measurable_snd)
    have hQ (i) := stationarySquareKernel_invariant T K hK i 1
    rw [hasCubePhase_succ_iff]
    apply (ih T.cubeStep Q hQ (stationarySquareKernel_mixture T K hK σ hmix) r hr).trans
    apply Filter.eventually_congr
    exact ae_of_all _ fun i => (hasCubePhase_succ_iff (T.withInvariantMeasure (K i) (hK i)) d q).symm

/-- Borel membership in the group of type-d phases for a jointly Borel
family of cocycles and a simultaneously varying stationary law. -/
theorem measurableSet_kernel_cubePhase (d : ℕ) (T : StationaryIntAction X μ) (K : Kernel I X) [IsMarkovKernel K]
    (hK : ∀ i, MeasurePreserving (T.shift 1) (K i) (K i)) (q : I × X → Circle) (hq : Measurable q) :
    MeasurableSet {i | HasCubePhase (T.withInvariantMeasure (K i) (hK i)) d (fun x => q (i,x))} := by
  induction d generalizing X with
  | zero => exact measurableSet_kernel_phase (T.preserves 1).measurable q hq K hK
  | succ d ih =>
    let Q := stationarySquareKernel T K hK
    let r (z : I × (X × X)) := q (z.1,z.2.1)/q (z.1,z.2.2)
    have hr : Measurable r := (hq.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).div
      (hq.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    have hQ (i) := stationarySquareKernel_invariant T K hK i 1
    have hh := ih T.cubeStep Q hQ r hr
    convert hh using 1
    exact Set.ext fun i => hasCubePhase_succ_iff (T.withInvariantMeasure (K i) (hK i)) d (fun x => q (i,x))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ProbabilityTheory MeasureTheory

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The true ergodic component kernel can be made stationary on every row
while preserving its mixture and agreeing with the given kernel almost surely. -/
theorem exists_stationary_component_version (T : StationaryIntAction X μ) :
    ∃ (K : Kernel X X) (_ : IsMarkovKernel K),
      (∀ x, MeasurePreserving (T.shift 1) (K x) (K x)) ∧ K ∘ₘ μ = μ ∧
      K =ᵐ[μ] (ergodicComponentKernel μ (T.shift 1) : X → Measure X) := by
  classical
  let J := ergodicComponentKernel μ (T.shift 1)
  have he : ∀ᵐ x ∂μ, Ergodic (T.shift 1) (J x) := ae_ergodic_ergodicComponentKernel (T.preserves 1)
  obtain ⟨s,hsub,hs,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  let K := Kernel.piecewise hs (Kernel.const X μ) J
  have heq : (K : X → Measure X) =ᵐ[μ] J := (measure_eq_zero_iff_ae_notMem.mp hnull).mono fun x hx => by
    simp only [K,Kernel.piecewise_apply,ite_eq_right hx]
  refine ⟨K,inferInstance,fun x => ?_,(Measure.bind_congr_right heq).trans (ergodicComponentKernel_comp_self μ (T.shift 1)),heq⟩
  by_cases hx : x ∈ s
  · simpa only [K,Kernel.piecewise_apply,ite_eq_left hx,Kernel.const_apply] using T.preserves 1
  · have h : Ergodic (T.shift 1) (J x) := not_not.mp fun hn => hx (hsub hn)
    simpa only [K,Kernel.piecewise_apply,ite_eq_right hx] using h.toMeasurePreserving

theorem hasCubePhase_iff_ae_ergodicComponent (T : StationaryIntAction X μ) (d : ℕ) (q : X → Circle) (hq : Measurable q) :
    HasCubePhase T d q ↔ ∀ᵐ x ∂μ, ∃ h : Ergodic (T.shift 1) (ergodicComponentKernel μ (T.shift 1) x),
      HasCubePhase (T.withInvariantMeasure _ h.toMeasurePreserving) d q := by
  obtain ⟨K,hM,hK,hmix,heq⟩ := exists_stationary_component_version T
  let : IsMarkovKernel K := hM
  apply (hasCubePhase_iff_ae_rows d T K hK μ hmix q hq).trans
  apply Filter.eventually_congr
  filter_upwards [heq,ae_ergodic_ergodicComponentKernel (T.preserves 1)] with x hx he
  have law_change (ν ρ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] (h : ν = ρ)
      (ht : MeasurePreserving (T.shift 1) ν ν) (ht' : MeasurePreserving (T.shift 1) ρ ρ) :
      HasCubePhase (T.withInvariantMeasure ν ht) d q ↔ HasCubePhase (T.withInvariantMeasure ρ ht') d q := by
    subst ρ
    rfl
  exact ⟨fun h => ⟨he,(law_change _ _ hx (hK x) he.toMeasurePreserving).mp h⟩,
    fun ⟨ht,h⟩ => (law_change _ _ hx (hK x) ht.toMeasurePreserving).mpr h⟩

/-- Host–Kra's square-component test for all orders, in the intrinsic
ergodic-component parametrization of the relative square. -/
theorem hasCubePhase_succ_iff_square_components (T : StationaryIntAction X μ) (d : ℕ) (q : X → Circle) (hq : Measurable q) :
    let V := T.cubeStep
    let ν := relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))
    HasCubePhase T (d+1) q ↔ ∀ᵐ z ∂ν, ∃ h : Ergodic (V.shift 1) (ergodicComponentKernel ν (V.shift 1) z),
      HasCubePhase (V.withInvariantMeasure _ h.toMeasurePreserving) d (fun z => q z.1/q z.2) :=
  (hasCubePhase_succ_iff T d q).trans (hasCubePhase_iff_ae_ergodicComponent T.cubeStep d _ ((hq.comp measurable_fst).div (hq.comp measurable_snd)))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function

noncomputable section

variable {Y W V : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace W] [MeasurableSpace V]
  {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W} {ν : Measure V}
  {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ} {U : StationaryIntAction V ν}

theorem AbelianCornerCover.vertical_root_preserves {d : ℕ} (A : AbelianCornerCover d S R) (u : A.Fiber) :
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    let P := fullCubeCoordinates (d+1) E
    MeasurePreserving (singleCubeRoot E (fiberRight u) (d+1)) P.cube.measure P.cube.measure :=
  singleCubeRoot_preserves_through _ S (d+1) (p := Prod.fst) measurePreserving_fst
    (fun _ _ => rfl) A.lower_projects (fiberRight u) (measurePreserving_fiberRight u) (fun _ => rfl)

theorem AbelianCornerCover.vertical_pure_difference {d : ℕ} (A : AbelianCornerCover d S R)
    (q : Y × A.Fiber → Circle) (hq : Measurable q) (u : A.Fiber)
    (ht : let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
      let P := fullCubeCoordinates (d+1) E
      HasInvariantPhase (P.cube.diagonal.shift 1) (circleCubeMode E (d+1) q) P.cube.measure) :
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    HasInvariantPhase (E.shift 1) (fun x => q (fiberRight u x)/q x) (η.prod (compactHaarProbability A.Fiber)) := by
  apply vertical_difference_coboundary _ (d+1) (fiberRight u) (measurePreserving_fiberRight (η := η) u).measurable _ (A.vertical_root_preserves u) q hq ht
  exact fun k z => Prod.ext rfl (mul_assoc _ _ _)

/-- In two consecutive pure abelian levels, every character of the upper
cocycle satisfies the vertical Conze–Lesigne equation on the lower system.
The rotation may be any element of the lower vertical structure group. -/
theorem AbelianCornerCover.tower_character_CL {d : ℕ} (A : AbelianCornerCover d S R)
    (B : AbelianCornerCover (d+1) (A.cocycle.groupLift (compactHaarProbability A.Fiber)) U)
    (χ : B.Fiber →* Circle) (hχ : Continuous χ) (u : A.Fiber) :
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    let q (x : Y × A.Fiber) := χ (B.cocycle.val 1 x)
    ∃ (c : Circle) (b : Y × A.Fiber → Circle), Measurable b ∧ ∀ᵐ x ∂η.prod (compactHaarProbability A.Fiber),
      q (fiberRight u x)/q x = c*(b (E.shift 1 x)/b x) := by
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  let q (x : Y × A.Fiber) := χ (B.cocycle.val 1 x)
  obtain ⟨g,hg,ht⟩ := B.character_type χ hχ
  have htype : HasInvariantPhase ((fullCubeCoordinates (d+2) E).cube.diagonal.shift 1)
      (circleCubeMode E (d+2) q) (fullCubeCoordinates (d+2) E).cube.measure := ⟨g,hg,ht.mono fun _ hx => hx 1⟩
  exact vertical_difference_quasi_coboundary E (d+1) (fiberRight u) (measurePreserving_fiberRight (η := η) u).measurable
    (fun k z => Prod.ext rfl (mul_assoc _ _ _)) (A.vertical_root_preserves u) A.ergodic q (hχ.measurable.comp (B.cocycle.measurable 1)) htype

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter
open scoped Pointwise Topology

noncomputable section

variable {Y G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [CommGroup G] [MetricSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {η : Measure Y} [IsProbabilityMeasure η]
  {S : StationaryIntAction Y η} (C : StrictFactorCocycle S mY G)

abbrev verticalPhaseCondition (q : Y × G → Circle) (u : G) (c : Circle) : Prop :=
  HasInvariantPhase ((C.groupLift (compactHaarProbability G)).shift 1) (fun x => (q (fiberRight u x)/q x)/c) (η.prod (compactHaarProbability G))

private theorem ratio_of_relations (u v z a b p t : Circle) :
    ((u/z)/a*p)/((v/z)/b*t) = ((u/v)/(a/b))*(p/t) := by
  rw [mul_div_mul_comm,div_div_div_comm,div_div_div_cancel_right]

/-- Possible scalar phases of vertical differences form a subgroup of the
structure group times the circle. Its fixed-scalar sections are measurable. -/
def verticalPhaseSubgroup (q : Y × G → Circle) : Subgroup (G × Circle) := by
  let E := C.groupLift (compactHaarProbability G)
  let L := {p : G × Circle | verticalPhaseCondition C q p.1 p.2}
  apply Subgroup.ofDiv L
  · refine ⟨(1,1),fun _ => 1,measurable_const,ae_of_all _ fun z => ?_⟩
    simp [fiberRight]
  · rintro ⟨u,a⟩ ⟨b,hb,ht⟩ ⟨v,c⟩ ⟨d,hd,ht'⟩
    let r := fiberRight (Y := Y) v⁻¹
    have hr := measurePreserving_fiberRight (η := η) v⁻¹
    refine ⟨fun z => b (r z)/d (r z),(hb.comp hr.measurable).div (hd.comp hr.measurable),?_⟩
    filter_upwards [hr.quasiMeasurePreserving.ae ht,hr.quasiMeasurePreserving.ae ht'] with z hu hv
    have hcomm : r (E.shift 1 z) = E.shift 1 (r z) := Prod.ext rfl (mul_assoc _ _ _)
    have hru : fiberRight u (r z) = fiberRight (u*v⁻¹) z := Prod.ext rfl (by change z.2*v⁻¹*u = z.2*(u*v⁻¹); ac_rfl)
    have hrv : fiberRight v (r z) = z := Prod.ext rfl (by change z.2*v⁻¹*v = z.2; simp)
    change b (E.shift 1 (r z)) = (q (fiberRight u (r z))/q (r z))/a*b (r z) at hu
    change d (E.shift 1 (r z)) = (q (fiberRight v (r z))/q (r z))/c*d (r z) at hv
    change b (r (E.shift 1 z))/d (r (E.shift 1 z)) = (q (fiberRight (u*v⁻¹) z)/q z)/(a*c⁻¹)*(b (r z)/d (r z))
    rw [hcomm,hu,hv,hru,hrv,ratio_of_relations,div_eq_mul_inv a c]

theorem measurable_verticalPhaseSection (hE : Ergodic ((C.groupLift (compactHaarProbability G)).shift 1) (η.prod (compactHaarProbability G)))
    (q : Y × G → Circle) (hq : Measurable q) (c : Circle) :
    MeasurableSet {u : G | (u,c) ∈ verticalPhaseSubgroup C q} := by
  let D (p : G × (Y × G)) := (q (fiberRight p.1 p.2)/q p.2)/c
  have hD : Measurable D := ((hq.comp ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_snd.comp measurable_snd).mul measurable_fst))).div (hq.comp measurable_snd)).div measurable_const
  exact measurableSet_invariantPhase _ hE D hD

def pureVerticalSubgroup (q : Y × G → Circle) : Subgroup G :=
  (verticalPhaseSubgroup C q).comap (MonoidHom.prod (MonoidHom.id G) 1)

/-- A countable family of scalar obstructions and full parameter coverage
force the pure vertical directions to contain an identity neighborhood. -/
theorem pureVerticalSubgroup_open_of_countable (hE : Ergodic ((C.groupLift (compactHaarProbability G)).shift 1) (η.prod (compactHaarProbability G)))
    (q : Y × G → Circle) (hq : Measurable q) (Λ : Set Circle) (hc : Λ.Countable)
    (hcover : ∀ u : G, ∃ c ∈ Λ, (u,c) ∈ verticalPhaseSubgroup C q) : IsOpen ((pureVerticalSubgroup C q : Subgroup G) : Set G) := by
  let : Countable Λ := hc.to_subtype
  let H := compactHaarProbability G
  let A (c : Λ) := {u : G | (u,(c:Circle)) ∈ verticalPhaseSubgroup C q}
  have hm (c : Λ) : MeasurableSet (A c) := measurable_verticalPhaseSection C hE q hq c
  obtain ⟨c,hpos⟩ : ∃ c : Λ, 0 < H (A c) := by
    by_contra! hn
    have ht (c : Λ) := measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp (hn c))
    obtain ⟨u,hu⟩ := (ae_all_iff.mpr ht).exists
    obtain ⟨t,ht',hut⟩ := hcover u
    exact hu ⟨t,ht'⟩ hut
  apply Subgroup.isOpen_of_mem_nhds _ (g := (1:G))
  apply mem_of_superset (Measure.div_mem_nhds_one_of_haar_pos_ne_top H (A c) (hm c) hpos (measure_ne_top _ _))
  rintro _ ⟨u,hu,v,hv,rfl⟩
  have h := (verticalPhaseSubgroup C q).div_mem hu hv
  change (u/v,(c:Circle)/(c:Circle)) ∈ verticalPhaseSubgroup C q at h
  change (u/v,(1:Circle)) ∈ verticalPhaseSubgroup C q
  simpa only [div_self'] using h

end

end OddLogChowla

end
