import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofAllOrderCharacteristicFactor
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofMeanApproximation
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRebasedCornerProjections
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofModuleOrbits
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofStationaryPairPowers
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofDilationStructure
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofDilationMixtureEnergy
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofOpenOrbitReduction
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofHorizontalReductionInheritance
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCornerFactorMaps
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofMeasuredPhaseMotionTopology
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofHigherVerticalDifferences
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofQuadraticCommutators
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofWeakDualOrbitModel
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantFiberPhaseDescent
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofComponentPhaseDescent

section

namespace OddLogChowla

open MeasureTheory Function Set Filter
open scoped Topology

noncomputable section

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem exists_toral_correlation_approx (d : ℕ) (T : StationaryIntAction X μ)
    (hT : Ergodic (T.shift 1) μ) (a : Fin (d+2) → ℤ) (ha : Injective a) (f : Fin (d+2) → UnitObservation X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : BorelStationarySystem) (u : Fin (d+2) → UnitObservation V.Space),
      FiniteToralTower (d+1) V ∧ Ergodic (V.action.shift 1) V.law ∧
      ∀ k : ℕ, 0 < k → ∀ᶠ N in atTop, integerSquareMean (fun j =>
        finiteOrbitCorrelation T a f (k*j)-finiteOrbitCorrelation V.action a u (k*j)) N ≤ ε := by
  let m := cornerFactor (d+2) T
  let : MeasurableSpace X := mX
  let p := T.factorCode m
  let S := T.codedBase (cornerFactor_le (d+2) T) (cornerFactor_invariant (d+2) T)
  have hp : MeasurePreserving p μ (μ.map p) :=
    ⟨(T.measurable_factorCode (cornerFactor_invariant _ T)).mono (cornerFactor_le _ T) le_rfl,rfl⟩
  let : IsProbabilityMeasure (μ.map p) := (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).mpr inferInstance
  have hpt (k : ℤ) : p ∘ T.shift k =ᵐ[μ] S.shift k ∘ p := ae_of_all _ (T.factorCode_shift k)
  have hS := ergodic_ae_factor hp hT (S.preserves 1).measurable (hpt 1)
  let F (i : Fin (d+2)) := cornerProjection (d+2) T (f i)
  have hf (i : Fin (d+2)) : Measurable[m] (F i).val := (f i).measurable.stronglyMeasurable.integral_condExpKernel.measurable
  choose v hv using fun i => T.bounded_factorCode_version (cornerFactor_le (d+2) T) (F i) (hf i)
  have hseq : finiteOrbitCorrelation T a F = finiteOrbitCorrelation S a v := by
    rw [←finiteOrbitCorrelation_pullback T S p hp hpt a v]
    funext n
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr fun i => (T.preserves (a i*n)).quasiMeasurePreserving.ae (hv i)] with x hx
    change (∏ i, F i (T.shift (a i*n) x)) = ∏ i, v i (p (T.shift (a i*n) x))
    exact Finset.prod_congr rfl (fun i _ => hx i)
  obtain ⟨B,_,⟨P⟩,he,_,w,hw,hwt⟩ := exists_generating_toral_cover d S hS (coded_cornerFactor_eq T (d+1))
  let G (i : Fin (d+2)) := (v i).pullback w hw.measurable
  have hG := finiteOrbitCorrelation_pullback B.action S w hw hwt a v
  let δ := ε/4
  have hδ : 0 < δ := div_pos hε (by norm_num)
  obtain ⟨l,u,happrox⟩ := P.approximate_correlations G (Real.sqrt_pos.mpr hδ)
  let Q := P.stage l
  have hQ := ergodic_ae_factor Q.projects he (Q.model.action.preserves 1).measurable (Q.time 1)
  have hb (j : ℕ) : |finiteOrbitCorrelation T a F j-finiteOrbitCorrelation Q.model.action a u j| ≤ Real.sqrt δ := by
    rw [hseq,←hG]
    exact (happrox a j).le
  have hnull : IntegerMeanNull (finiteOrbitCorrelation T a f-finiteOrbitCorrelation T a F) := finiteOrbitCorrelation_cornerFactor T a ha f
  refine ⟨Q.model,u,Q.toral,hQ,fun k hk => ?_⟩
  let g (j : ℕ) := finiteOrbitCorrelation T a f (k*j)
  let v' (j : ℕ) := finiteOrbitCorrelation T a F (k*j)
  let u' (j : ℕ) := finiteOrbitCorrelation Q.model.action a u (k*j)
  have hn : IntegerMeanNull (g-v') := hnull.dilate hk
  filter_upwards [hn.eventually_le_const hδ,eventually_gt_atTop (0:ℕ)] with N hN hpN
  have hs : integerSquareMean (v'-u') N ≤ δ := by
    apply (integerMean_mono N (g := fun _ => δ) (fun j => ?_)).trans_eq (integerMean_const hpN δ)
    change (finiteOrbitCorrelation T a F (k*j)-finiteOrbitCorrelation Q.model.action a u (k*j))^2 ≤ δ
    simpa only [sq_abs,Real.sq_sqrt hδ.le] using pow_le_pow_left₀ (abs_nonneg _) (hb (k*j)) 2
  have H := integerSquareMean_add_le (g-v') (v'-u') N
  rw [sub_add_sub_cancel] at H
  change integerSquareMean (g-v') N ≤ δ at hN
  change integerSquareMean (g-u') N ≤ ε
  dsimp only [δ] at hs hN
  linarith only [H,hs,hN]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Finset

noncomputable section

/-- One approximant handles every positive dilation. The ordinary square
mean only needs an eventual upper bound for each fixed dilation. -/
theorem integer_cancellation_of_dilation_square_approx (F : ℕ → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g : ℕ → ℝ, IntegerDilationCancellation g ∧ ∀ d : ℕ, 0 < d →
      ∀ᶠ N in atTop, integerSquareMean (fun n => F (d*n)-g (d*n)) N ≤ ε) : IntegerDilationCancellation F := by
  intro δ hδ
  obtain ⟨g,hg,he⟩ := h (δ/32) (by positivity)
  obtain ⟨M,hM,j,hmain⟩ := hg (δ/4) (by positivity)
  refine ⟨M,hM,max 1 j,?_⟩
  intro p hp Q hQ
  let e := F-g
  have hlim : ∀ᶠ N in atTop, ∀ q ∈ Q, integerSquareMean (fun n => e (q.val*n)) N +
      integerSquareMean (fun n => e ((p.val*q.val)*n)) N ≤ δ/32+δ/32 :=
    (eventually_all_finset Q).mpr fun q _ => (he q.val q.property.pos).and (he _ (Nat.mul_pos p.property.pos q.property.pos)) |>.mono
      (fun _ hx => add_le_add hx.1 hx.2)
  filter_upwards [dilationDifference_energy_of_eventual_le e p Q (by omega) hlim,hmain p hp Q (by omega)] with N h₁ h₂
  have hsum : e+g = F := sub_add_cancel F g
  rw [←hsum,dilationDifference_add]
  exact (integerSquareMean_add_le _ _ N).trans (by linarith only [h₁,h₂,hδ])

/-- It suffices to prove integer dilation cancellation on actual ergodic
toral stages of the specified order. -/
theorem integer_cancellation_of_toral_stages {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (d : ℕ) (T : StationaryIntAction X μ)
    (hT : Ergodic (T.shift 1) μ) (a : Fin (d+2) → ℤ) (ha : Injective a) (f : Fin (d+2) → UnitObservation X)
    (ht : ∀ (V : BorelStationarySystem) (u : Fin (d+2) → UnitObservation V.Space),
      FiniteToralTower (d+1) V → Ergodic (V.action.shift 1) V.law → IntegerDilationCancellation (finiteOrbitCorrelation V.action a u)) :
    IntegerDilationCancellation (finiteOrbitCorrelation T a f) := by
  apply integer_cancellation_of_dilation_square_approx
  intro ε hε
  obtain ⟨V,u,hV,hE,happrox⟩ := exists_toral_correlation_approx d T hT a ha f hε
  exact ⟨_,ht V u hV hE,happrox⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Filter Function Finset

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Integrate cancellation over the ergodic decomposition. The witnesses for
individual components need not be chosen measurably. -/
theorem integer_cancellation_of_ergodic_components (U : X → X) (hU : MeasurePreserving U μ μ)
    (G : ℕ → UnitObservation X) (hfit : ∀ (ρ : ProbabilityMeasure X), Ergodic U ρ.toMeasure →
      IntegerDilationCancellation (fun n => ∫ x, G n x ∂ρ.toMeasure)) :
    IntegerDilationCancellation (fun n => ∫ x, G n x ∂μ) := by
  let K := ergodicComponentKernel μ U
  let v (x : X) (n : ℕ) := ∫ y, G n y ∂K x
  have hm (n : ℕ) : Measurable (fun x => v x n) :=
    ((G n).measurable.stronglyMeasurable.integral_kernel (κ := K)).measurable
  have hb (x : X) (n : ℕ) : |v x n| ≤ 1 :=
    abs_fiberIntegral_le (K x) (u := fun y n => G n y) (fun y m => (G m).unit y) n
  have hc : ∀ᵐ x ∂μ, IntegerDilationCancellation (v x) :=
    (ae_ergodic_ergodicComponentKernel hU).mono fun x hx => hfit (ergodicComponentProbMeasure μ U x) hx
  have e : fiberIntegral μ v = fun n => ∫ x, G n x ∂μ := by
    funext n
    exact (integral_congr_ae (condExp_invariants_ae_eq_integral_ergodicComponentKernel U
      ((G n).integrable (μ := μ))).symm).trans (integral_condExp (MeasurableSpace.invariants_le U))
  rw [←e]
  exact integer_cancellation_fiberIntegral μ hm hb hc

/-- On each real toral stage it suffices to approximate the finite tuple
in L¹ by observations whose products cancel along almost every single orbit. -/
def HasToralOrbitCancellation (d : ℕ) (a : Fin (d+2) → ℤ) : Prop :=
  ∀ (V : BorelStationarySystem), FiniteToralTower (d+1) V → Ergodic (V.action.shift 1) V.law →
  ∀ (f : Fin (d+2) → UnitObservation V.Space) (ε : ℝ), 0 < ε →
  ∃ g : Fin (d+2) → UnitObservation V.Space,
    (∑ i, ∫ x, |f i x-g i x| ∂V.law) ≤ ε ∧
    ∀ᵐ x ∂V.law, IntegerDilationCancellation (fun n => finiteOrbitTest V.action a g n x)

/-- Pass from dense pointwise orbit estimates on ergodic toral stages to
the correlation sequence of an arbitrary stationary probability system. -/
theorem finiteOrbitCorrelation_cancellation_of_toral_orbits (d : ℕ) (T : StationaryIntAction X μ)
    (a : Fin (d+2) → ℤ) (ha : Injective a) (f : Fin (d+2) → UnitObservation X)
    (hgeo : HasToralOrbitCancellation d a) : IntegerDilationCancellation (finiteOrbitCorrelation T a f) := by
  apply integer_cancellation_of_ergodic_components (T.shift 1) (T.preserves 1) (finiteOrbitTest T a f)
  intro ρ hE
  let S := stationaryOfGenerator ρ.toMeasure T.shift T.shift_zero T.shift_add (fun k => (T.preserves k).measurable) hE.1
  apply integer_cancellation_of_toral_stages d S hE a ha f
  intro V u hV hET
  apply integer_cancellation_of_uniform_approx
  intro ε hε
  obtain ⟨g,hg,hc⟩ := hgeo V hV hET u ε hε
  refine ⟨finiteOrbitCorrelation V.action a g,?_,fun n => (finiteOrbitCorrelation_L1_bound V.action a u g n).trans hg⟩
  exact integer_cancellation_fiberIntegral V.law (fun n => (finiteOrbitTest V.action a g n).measurable)
    (fun x n => (finiteOrbitTest V.action a g n).unit x) hc

/-- At every odd arity of at least three, dense toral orbit estimates at
its given slopes imply the exact logarithmic arithmetic inequality. -/
theorem odd_point_of_toral_orbit_cancellation (k : ℕ) (h : Fin (2*k+3) → ℕ) (hh : Injective h)
    (hgeo : HasToralOrbitCancellation (2*k+1) (fun i => (h i : ℤ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
    |∑ n ∈ Icc 1 ⌊x⌋₊, (∏ j, (-1 : ℝ)^(n+h j).primeFactorsList.length)/(n : ℝ)| ≤ ε * Real.log x := by
  apply estimate_of_integer_cancellation (k := k+1) h _ hε
  intro F hF
  obtain ⟨ν,hν,hrep⟩ := hF.exists_finite_orbit_representation
  rw [hrep]
  exact finiteOrbitCorrelation_cancellation_of_toral_orbits (2*k+1) (signalAction ν hν) _
    (fun _ _ e => hh (Int.ofNat_injective e)) (fun _ => coordinateObservation) hgeo

/-- The exact five-shift arithmetic inequality from dense four-stage
toral orbit cancellation at its five specified slopes. -/
theorem five_point_of_toral_orbit_cancellation (h : Fin 5 → ℕ) (hh : Injective h)
    (hgeo : HasToralOrbitCancellation 3 (fun i => (h i : ℤ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
    |∑ n ∈ Icc 1 ⌊x⌋₊, (∏ j, (-1 : ℝ)^(n+h j).primeFactorsList.length)/(n : ℝ)| ≤ ε * Real.log x :=
  odd_point_of_toral_orbit_cancellation 1 h hh hgeo hε

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Finset

noncomputable section

/-- A common homogeneous realization for all observations on one stationary system. -/
structure FiniteHomogeneousObservationModel (V : BorelStationarySystem) where
  GroupType : Type
  [group : Group GroupType]
  [groupTopology : TopologicalSpace GroupType]
  [groupContinuous : IsTopologicalGroup GroupType]
  [locallyCompact : LocallyCompactSpace GroupType]
  [secondCountable : SecondCountableTopology GroupType]
  Space : Type
  [metric : MetricSpace Space]
  [compact : CompactSpace Space]
  [measurable : MeasurableSpace Space]
  [borel : BorelSpace Space]
  [action : MulAction GroupType Space]
  [continuousAction : ContinuousSMul GroupType Space]
  step : ℕ
  nilpotent : (⊤ : Subgroup GroupType).lowerCentralSeries (step+1) = ⊥
  transitive : ∀ x y : Space, ∃ g : GroupType, g • x = y
  discrete : ∀ x : Space, DiscreteTopology (MulAction.stabilizer GroupType x)
  geometry : FinitePowerOrbitGeometry GroupType Space
  time : GroupType
  code : V.Space → Space
  code_measurable : Measurable code
  readout : Space → V.Space
  readout_measurable : Measurable readout
  decode : readout ∘ code =ᵐ[V.law] id
  signedTime : ∀ k : ℤ, ∀ᵐ x ∂V.law, code (V.action.shift k x) = time^k • code x

instance FiniteHomogeneousObservationModel.groupInstance :
    {V : BorelStationarySystem} → (self : FiniteHomogeneousObservationModel V) → Group self.GroupType := @FiniteHomogeneousObservationModel.group
instance FiniteHomogeneousObservationModel.groupTopologyInstance :
    {V : BorelStationarySystem} → (self : FiniteHomogeneousObservationModel V) → TopologicalSpace self.GroupType := @FiniteHomogeneousObservationModel.groupTopology
instance FiniteHomogeneousObservationModel.groupContinuousInstance :
    ∀ {V : BorelStationarySystem} (self : FiniteHomogeneousObservationModel V), IsTopologicalGroup self.GroupType := @FiniteHomogeneousObservationModel.groupContinuous
instance FiniteHomogeneousObservationModel.locallyCompactInstance :
    ∀ {V : BorelStationarySystem} (self : FiniteHomogeneousObservationModel V), LocallyCompactSpace self.GroupType := @FiniteHomogeneousObservationModel.locallyCompact
instance FiniteHomogeneousObservationModel.secondCountableInstance :
    ∀ {V : BorelStationarySystem} (self : FiniteHomogeneousObservationModel V), SecondCountableTopology self.GroupType := @FiniteHomogeneousObservationModel.secondCountable
instance FiniteHomogeneousObservationModel.metricInstance :
    {V : BorelStationarySystem} → (self : FiniteHomogeneousObservationModel V) → MetricSpace self.Space := @FiniteHomogeneousObservationModel.metric
instance FiniteHomogeneousObservationModel.compactInstance :
    ∀ {V : BorelStationarySystem} (self : FiniteHomogeneousObservationModel V), CompactSpace self.Space := @FiniteHomogeneousObservationModel.compact
instance FiniteHomogeneousObservationModel.measurableInstance :
    {V : BorelStationarySystem} → (self : FiniteHomogeneousObservationModel V) → MeasurableSpace self.Space := @FiniteHomogeneousObservationModel.measurable
instance FiniteHomogeneousObservationModel.borelInstance :
    ∀ {V : BorelStationarySystem} (self : FiniteHomogeneousObservationModel V), BorelSpace self.Space := @FiniteHomogeneousObservationModel.borel
instance FiniteHomogeneousObservationModel.actionInstance :
    {V : BorelStationarySystem} → (self : FiniteHomogeneousObservationModel V) → MulAction self.GroupType self.Space := @FiniteHomogeneousObservationModel.action
instance FiniteHomogeneousObservationModel.continuousActionInstance :
    ∀ {V : BorelStationarySystem} (self : FiniteHomogeneousObservationModel V), ContinuousSMul self.GroupType self.Space := @FiniteHomogeneousObservationModel.continuousAction

/-- One common finite homogeneous model supplies simultaneous bounded L¹
approximants and almost-everywhere orbit cancellation at every finite arity. -/
theorem FiniteHomogeneousObservationModel.sample {V : BorelStationarySystem} (M : FiniteHomogeneousObservationModel V)
    {m : ℕ} (a : Fin m → ℤ) (f : Fin m → UnitObservation V.Space) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Fin m → UnitObservation V.Space, (∑ i, ∫ x, |f i x-g i x| ∂V.law) ≤ ε ∧
      ∀ᵐ x ∂V.law, IntegerDilationCancellation (fun k : ℕ => finiteOrbitTest V.action a g k x) := by
  let μ := V.law.map M.code
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff M.code_measurable.aemeasurable).mpr inferInstance
  let v (i : Fin m) (y : M.Space) : ℂ := (f i (M.readout y) : ℝ)
  let δ := ε/((m:ℝ)+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  choose B hB herr using fun i => continuous_disk_approximation μ
    (Complex.continuous_ofReal.measurable.comp ((f i).measurable.comp M.readout_measurable)).aestronglyMeasurable
    (ae_of_all _ (fun y => (show ‖v i y‖ ≤ 1 from by simpa [v] using (f i).unit (M.readout y)))) hδ
  let g (i : Fin m) : UnitObservation V.Space := {
    val := fun x => (B i (M.code x)).re
    measurable := (Complex.continuous_re.measurable.comp (B i).continuous.measurable).comp M.code_measurable
    unit := fun x => (Complex.abs_re_le_norm _).trans (((B i).norm_coe_le_norm _).trans (hB i)) }
  have h₁ (i : Fin m) : (∫ x, |f i x-g i x| ∂V.law) ≤ δ := by
    let h (y : M.Space) := ‖v i y-B i y‖
    have hm : Measurable h := ((Complex.continuous_ofReal.measurable.comp
      ((f i).measurable.comp M.readout_measurable)).sub (B i).continuous.measurable).norm
    have hi : Integrable h μ := Integrable.of_bound hm.aestronglyMeasurable 2 (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      apply (norm_sub_le _ _).trans
      have h₁ : ‖v i y‖ ≤ 1 := by simpa [v] using (f i).unit (M.readout y)
      linarith [(B i).norm_coe_le_norm y,hB i])
    have hmp : MeasurePreserving M.code V.law μ := ⟨M.code_measurable,rfl⟩
    calc
      _ ≤ ∫ x, h (M.code x) ∂V.law := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hmp.integrable_comp_of_integrable hi)
        filter_upwards [M.decode] with x hx
        have hx' : M.readout (M.code x) = x := hx
        change |f i x-(B i (M.code x)).re| ≤ ‖((f i (M.readout (M.code x)) : ℝ) : ℂ)-B i (M.code x)‖
        rw [hx']
        exact Complex.abs_re_le_norm _
      _ = ∫ y, h y ∂μ := (integral_map M.code_measurable.aemeasurable hm.aestronglyMeasurable).symm
      _ ≤ δ := herr i
  refine ⟨g,?_,?_⟩
  · apply (sum_le_sum (fun i _ => h₁ i)).trans
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hm : (m:ℝ) ≤ (m:ℝ)+1 := by linarith
    calc (m:ℝ)*δ ≤ ((m:ℝ)+1)*δ := mul_le_mul_of_nonneg_right hm hδ.le
         _ = ε := by dsimp [δ]; field_simp
  · filter_upwards [ae_all_iff.mpr M.signedTime] with x hx
    let F : C(Fin m → M.Space,ℂ) := ⟨fun y => ((∏ i, (B i (y i)).re : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (continuous_finsetProd _ fun i _ => Complex.continuous_re.comp ((B i).continuous.comp (continuous_apply i)))⟩
    have hc := finite_power_orbit_dilation_cancellation M.geometry M.transitive M.discrete M.step M.nilpotent
      (fun i => M.time^(a i)) (fun _ => M.code x) F
    convert hc using 1
    funext k
    change (∏ i, (B i (M.code (V.action.shift (a i*k) x))).re) = ∏ i, (B i (((M.time^(a i))^k) • M.code x)).re
    apply prod_congr rfl
    intro i _
    rw [hx,zpow_mul,zpow_natCast]

/-- Apply the arithmetic reduction once common homogeneous models exist on the
ergodic finite toral stages. -/
theorem hasToralOrbitCancellation_of_homogeneous_models {d : ℕ}
    (h : ∀ V : BorelStationarySystem, FiniteToralTower (d+1) V → Ergodic (V.action.shift 1) V.law →
      Nonempty (FiniteHomogeneousObservationModel V)) (a : Fin (d+2) → ℤ) : HasToralOrbitCancellation d a := by
  intro V hV hE f ε hε
  exact (Classical.choice (h V hV hE)).sample a f hε

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Topology
open scoped commutatorElement

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The parameter groups at successive stages of the face-lift induction. -/
abbrev closedLowerCentralLayer (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (j : ℕ) :=
  ((⊤ : Subgroup G).lowerCentralSeries j).topologicalClosure

theorem commutator_mem_closedLowerCentralLayer (j : ℕ) {g : G} (hg : g ∈ closedLowerCentralLayer G j) (a : G) :
    ⁅g,a⁆ ∈ closedLowerCentralLayer G (j+1) := by
  let f (u : G) := ⁅u,a⁆
  have hf : Continuous f := by dsimp [f,commutatorElement_def]; fun_prop
  have hc := (((⊤ : Subgroup G).lowerCentralSeries (j+1)).isClosed_topologicalClosure).preimage hf
  apply closure_minimal (t := f ⁻¹' (closedLowerCentralLayer G (j+1) : Set G)) _ hc hg
  intro u hu
  exact ((⊤ : Subgroup G).lowerCentralSeries (j+1)).le_topologicalClosure
    (Subgroup.commutator_mem_commutator hu (Subgroup.mem_top a))

theorem connected_closedLowerCentralLayer (a : G) (hgen : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤)
    (j : ℕ) : ConnectedSpace (closedLowerCentralLayer G (j+1)) := by
  have h := connected_lowerCentral_of_component_and_time a hgen j
  exact isConnected_iff_connectedSpace.mp (isConnected_iff_connectedSpace.mpr h).closure

/-- Once Steinhaus gives an open image, it contains every element of a
positive commutator layer. At level zero the lifted time supplies the
remaining cyclic component. -/
theorem surjective_open_lift_on_closed_layer {H : Type*} [Group H] (a : G)
    (hgen : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤)
    (j : ℕ) (p : H →* closedLowerCentralLayer G (j+1)) (ho : IsOpen (p.range : Set (closedLowerCentralLayer G (j+1)))) : Surjective p := by
  let _ := connected_closedLowerCentralLayer a hgen j
  apply MonoidHom.range_eq_top.mp
  apply SetLike.coe_injective
  exact (show IsClopen (p.range : Set (closedLowerCentralLayer G (j+1))) from ⟨p.range.isClosed_of_isOpen ho,ho⟩).eq_univ ⟨1,p.range.one_mem⟩

theorem surjective_open_lift_of_time {H : Type*} [Group H] (a : G)
    (hgen : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤)
    (p : H →* G) (ho : IsOpen (p.range : Set G)) (ha : a ∈ p.range) : Surjective p := by
  apply MonoidHom.range_eq_top.mp
  by_contra h
  exact not_open_of_proper_time_subgroup a hgen p.range ha h ho

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : StationaryIntAction X μ)

/-- Pullbacks by the map send invariant observations to invariant observations. -/
def PullsBackInvariants (p : X → X) : Prop := ∀ J : UnitObservation X, J.val ∘ T.shift 1 =ᵐ[μ] J.val →
  (J.val ∘ p) ∘ T.shift 1 =ᵐ[μ] J.val ∘ p

theorem pullsBackInvariants_of_diagonal_square {u : X → X} (hu : Measurable u)
    (hs : let ν := relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))
      MeasurePreserving (Prod.map u u) ν ν) : PullsBackInvariants T u := by
  intro f hf
  apply invariant_of_square_agreement T _ (f.measurable.comp hu)
  exact hs.quasiMeasurePreserving.ae (relativeSquare_shared_invariant T f.measurable hf)

/-- The normalizer of the invariant field preserves the true relative square
diagonally. A one-sided inverse modulo null sets suffices for this direction. -/
theorem diagonal_square_of_normalizer {u v : X → X}
    (hu : MeasurePreserving u μ μ) (hv : MeasurePreserving v μ μ) (huv : u ∘ v =ᵐ[μ] id)
    (hi : PullsBackInvariants T u) (hj : PullsBackInvariants T v) :
    let ν := relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))
    MeasurePreserving (Prod.map u u) ν ν := by
  let hm := MeasurableSpace.invariants_le (T.shift 1)
  let ν := relativeSquare μ hm
  let P (f : UnitObservation X) := f.conditioned μ hm
  let U (f : UnitObservation X) := f.pullback u hu.measurable
  let V (f : UnitObservation X) := f.pullback v hv.measurable
  let I := observationPairing μ
  have inv (f : UnitObservation X) : (P f).val ∘ T.shift 1 =ᵐ[μ] (P f).val :=
    ae_of_all _ (f.conditioned_invariant T 1)
  have transU (f h : UnitObservation X) : I (U f) h = I f (V h) := by
    refine (observationPairing_pullback hv (U f) h).symm.trans (observationPairing_congr ?_ EventuallyEq.rfl)
    exact huv.fun_comp f.val
  have projectR (f h : UnitObservation X) (hf : f.val ∘ T.shift 1 =ᵐ[μ] f.val) : I f (P h) = I f h :=
    (observationPairing_comm μ f (P h)).trans ((observationPairing_project_invariant T h f hf).symm.trans (observationPairing_comm μ h f))
  have pair (a b : UnitObservation X) : I (U a) (P (U b)) = I a (P b) := by
    let J := P (U b)
    calc
      I (U a) J = I a (V J) := transU _ _
      _ = I (P a) (V J) := observationPairing_project_invariant T a _ (hj J (inv (U b)))
      _ = I (U (P a)) J := (transU (P a) J).symm
      _ = I (U (P a)) (U b) := projectR _ _ (hi (P a) (inv a))
      _ = I (P a) b := observationPairing_pullback hu (P a) b
      _ = I (P a) (P b) := (projectR _ _ (inv a)).symm
      _ = I a (P b) := (observationPairing_project_invariant T a _ (inv b)).symm
  let L := Prod.map u u
  have hL : Measurable L := hu.measurable.prodMap hu.measurable
  refine ⟨hL,measure_eq_of_tensor_tests fun a b => ?_⟩
  change (∫ z : X × X, a z.1*b z.2 ∂ν.map L) = ∫ z : X × X, a z.1*b z.2 ∂ν
  rw [integral_map (μ := ν) (φ := L) (f := fun z : X × X => a z.1*b z.2) hL.aemeasurable (a.tensor b).measurable.aestronglyMeasurable]
  exact (integral_tensor_eq_conditioned_right hm (U a) (U b)).trans ((pair a b).trans (integral_tensor_eq_conditioned_right hm a b).symm)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : StationaryIntAction X μ)

def FixesInvariants (U : X → X) : Prop :=
  ∀ f : UnitObservation X, f.val ∘ T.shift 1 =ᵐ[μ] f.val → f.val ∘ U =ᵐ[μ] f.val

/-- On a true relative square a single side is equivalent to fixing the
invariant field of its marginal, for arbitrary measurable maps. -/
theorem half_preserves_iff_fixes {U : X → X} (hU : Measurable U) :
    MeasurePreserving (Prod.map U (id : X → X)) ((fullCubeCoordinates 1 T).cube.measure) ((fullCubeCoordinates 1 T).cube.measure) ↔
      MeasurePreserving U μ μ ∧ FixesInvariants T U := by
  constructor
  · intro h
    obtain ⟨hp,hi⟩ := fixed_of_preserving_half T hU h
    refine ⟨hp,fun f hf => ?_⟩
    have he := hi (fun x => (f x : ℂ)) (Complex.continuous_ofReal.measurable.comp f.measurable) (hf.fun_comp Complex.ofReal)
    exact he.mono fun _ hx => Complex.ofReal_injective hx
  · rintro ⟨hp,hi⟩
    exact cube_half_preserves_of_fixing_invariants T hp hi

/-- The two adjacent face conditions of HK 5.3. Moving the same tuple
on two parallel faces fixes the whole invariant field precisely when
moving it on one face normalizes the invariant field (in both directions).
The inner system can itself be a nonergodic cube. -/
theorem face_normalizer_iff_parallel_fix {u v : X → X}
    (hu : Measurable u) (hv : Measurable v) (huv : u ∘ v =ᵐ[μ] id) (hvu : v ∘ u =ᵐ[μ] id) :
    let R := T.cubeStep
    let ν := (fullCubeCoordinates 1 T).cube.measure
    let L (w : X → X) := Prod.map w (id : X → X)
    let H (w : X → X) := Prod.map w w
    ((MeasurePreserving (L u) ν ν ∧ PullsBackInvariants R (L u)) ∧
      (MeasurePreserving (L v) ν ν ∧ PullsBackInvariants R (L v))) ↔
    ((MeasurePreserving (H u) ν ν ∧ FixesInvariants R (H u)) ∧
      (MeasurePreserving (H v) ν ν ∧ FixesInvariants R (H v))) := by
  let R := T.cubeStep
  let ν := (fullCubeCoordinates 1 T).cube.measure
  let ξ := (fullCubeCoordinates 1 R).cube.measure
  let L (w : X → X) := Prod.map w (id : X → X)
  let H (w : X → X) := Prod.map w w
  have cross (w : X → X) : MeasurePreserving (Prod.map (L w) (L w)) ξ ξ ↔
      MeasurePreserving (Prod.map (H w) (id : X × X → X × X)) ξ ξ := by
    have ht := secondCube_transpose_preserves T
    exact ⟨fun h => ht.comp (h.comp ht),fun h => ht.comp (h.comp ht)⟩
  have inv {g g' : X → X} (hi : g ∘ g' =ᵐ[μ] id) : L g ∘ L g' =ᵐ[ν] id :=
    ((cubeFstMeasure T 0).quasiMeasurePreserving.ae hi).mono fun x hx => Prod.ext hx rfl
  have back (w : X → X) (hw : Measurable w)
      (h : MeasurePreserving (H w) ν ν ∧ FixesInvariants R (H w)) :
      MeasurePreserving (L w) ν ν ∧ PullsBackInvariants R (L w) := by
    have e := (cross w).mpr ((half_preserves_iff_fixes R (hw.prodMap hw)).mpr h)
    have hm : Measurable (L w) := hw.prodMap measurable_id
    exact ⟨preserves_of_cover_semiconj (cubeFstMeasure R 0) e hm rfl,
      pullsBackInvariants_of_diagonal_square R hm e⟩
  constructor
  · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
    exact ⟨(half_preserves_iff_fixes R (hu.prodMap hu)).mp ((cross u).mp
      (diagonal_square_of_normalizer R h₁ h₃ (inv huv) h₂ h₄)),
      (half_preserves_iff_fixes R (hv.prodMap hv)).mp ((cross v).mp
      (diagonal_square_of_normalizer R h₃ h₁ (inv hvu) h₄ h₂))⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨back u hu h₁,back v hv h₂⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : StationaryIntAction X μ)

/-- The face on which the outer j coordinates are zero. -/
def cubeBlockProjection (n : ℕ) : (j : ℕ) → (fullCubeCoordinates (n+j) T).cube.Space → (fullCubeCoordinates n T).cube.Space
  | 0 => id
  | j+1 => cubeBlockProjection n j ∘ Prod.fst

/-- Move all vertices of that face by the same map, fixing the other vertices. -/
def cubeBlockMap (n : ℕ) (g : X → X) : (j : ℕ) → (fullCubeCoordinates (n+j) T).cube.Space → (fullCubeCoordinates (n+j) T).cube.Space
  | 0 => vertexwiseCubeMap T n (fun _ => g)
  | j+1 => Prod.map (cubeBlockMap n g j) id

theorem cubeBlockProjection_preserves (n j : ℕ) : MeasurePreserving (cubeBlockProjection T n j)
    (fullCubeCoordinates (n+j) T).cube.measure (fullCubeCoordinates n T).cube.measure := by
  induction j with
  | zero => exact MeasurePreserving.id _
  | succ j ih => exact ih.comp (cubeFstMeasure T (n+j))

theorem block_vertex_after_map (n j : ℕ) (g : X → X) (v : CubeAddress n) (z : (fullCubeCoordinates (n+j) T).cube.Space) :
    cubeVertex T n v (cubeBlockProjection T n j (cubeBlockMap T n g j z)) =
      g (cubeVertex T n v (cubeBlockProjection T n j z)) := by
  induction j with
  | zero => exact vertexwiseCubeMap_vertex T n _ v z
  | succ j ih => exact ih z.1

theorem block_vertex_after_time (n j : ℕ) (k : ℤ) (v : CubeAddress n) (z : (fullCubeCoordinates (n+j) T).cube.Space) :
    cubeVertex T n v (cubeBlockProjection T n j ((fullCubeCoordinates (n+j) T).cube.diagonal.shift k z)) =
      T.shift k (cubeVertex T n v (cubeBlockProjection T n j z)) := by
  induction j with
  | zero => exact cubeVertex_shift T n v k z
  | succ j ih => exact ih z.1

theorem circleCubeMode_block_ratio (n j : ℕ) (q : X → Circle) (g : X → X) (z : (fullCubeCoordinates (n+j) T).cube.Space) :
    circleCubeMode T (n+j) q (cubeBlockMap T n g j z) / circleCubeMode T (n+j) q z =
      circleCubeMode T n (fun x => q (g x)/q x) (cubeBlockProjection T n j z) := by
  induction j with
  | zero =>
    change circleCubeMode T n q (vertexwiseCubeMap T n (fun _ => g) z) / circleCubeMode T n q z =
      circleCubeMode T n (fun x => q (g x)/q x) z
    unfold circleCubeMode
    simp only [vertexwiseCubeMap_vertex]
    exact (map_div (alternatingCubeHom n) (fun w => q (g (cubeVertex T n w z))) (fun w => q (cubeVertex T n w z))).symm
  | succ j ih =>
    change (circleCubeMode T (n+j) q (cubeBlockMap T n g j z.1)/circleCubeMode T (n+j) q z.2) /
      (circleCubeMode T (n+j) q z.1/circleCubeMode T (n+j) q z.2) = _
    rw [div_div_div_cancel_right]
    exact ih z.1

theorem cubeBlockMap_time_commutator (n j : ℕ) {g c : X → X}
    (hc : g ∘ T.shift 1 =ᵐ[μ] c ∘ T.shift 1 ∘ g) :
    let B := (fullCubeCoordinates (n+j) T).cube.diagonal
    cubeBlockMap T n g j ∘ B.shift 1 =ᵐ[(fullCubeCoordinates (n+j) T).cube.measure]
      cubeBlockMap T n c j ∘ B.shift 1 ∘ cubeBlockMap T n g j := by
  induction j with
  | zero =>
    have h (v : CubeAddress n) := (cubeVertex_preserves T n v).quasiMeasurePreserving.ae hc
    filter_upwards [ae_all_iff.mpr h] with z hz
    apply cubeVertex_ext T n
    intro v
    change cubeVertex T n v (vertexwiseCubeMap T n (fun _ => g) ((fullCubeCoordinates n T).cube.diagonal.shift 1 z)) =
      cubeVertex T n v (vertexwiseCubeMap T n (fun _ => c) ((fullCubeCoordinates n T).cube.diagonal.shift 1 (vertexwiseCubeMap T n (fun _ => g) z)))
    simp only [vertexwiseCubeMap_vertex,cubeVertex_shift]
    exact hz v
  | succ j ih =>
    filter_upwards [(cubeFstMeasure T (n+j)).quasiMeasurePreserving.ae ih] with z hz
    exact Prod.ext hz rfl

/-- Repeated descent along the first marginal of a relative square.
No ergodicity of an intermediate cube is required. -/
theorem invariantPhase_block_descends (n j : ℕ) (q : (fullCubeCoordinates n T).cube.Space → Circle) (hq : Measurable q)
    (h : HasInvariantPhase ((fullCubeCoordinates (n+j) T).cube.diagonal.shift 1)
      (q ∘ cubeBlockProjection T n j) (fullCubeCoordinates (n+j) T).cube.measure) :
    HasInvariantPhase ((fullCubeCoordinates n T).cube.diagonal.shift 1) q (fullCubeCoordinates n T).cube.measure := by
  induction j with
  | zero => exact h
  | succ j ih =>
    obtain ⟨b,hb,ht⟩ := h
    apply ih
    exact relativeSquare_phase_fst (fullCubeCoordinates (n+j) T).cube.diagonal (q ∘ cubeBlockProjection T n j)
      (hq.comp (cubeBlockProjection_preserves T n j).measurable) b hb ht

end

end OddLogChowla

end
