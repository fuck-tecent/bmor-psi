import Conjectures.Tfc.Tf052.Prior45LiftTest
import Conjectures.Tfc.Tf052.Prior45LiftPairEvent

-- Adapted from Goldbach Proofs Tf039.CriticalProfileCenteredSequence
-- (Apache-2.0), keeping the trials inside an open pairing constraint.
noncomputable section
open MeasureTheory Filter Set TfcTf000 TfcTf000.CriticalProfile
open scoped Topology ENNReal
namespace TF45
theorem centeredImprovement {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (_hp2 : p < 2) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {f rho : Profile N} (hf : DensityClass N (2/p) f)
    (hr : CenteredRadial f)
    (hrho : DensityClass N (2 / p) rho) {b : ℝ} (hb : b < l2Pairing rho f)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ tau : Profile N, DensityClass N (2 / p) tau ∧ CenteredRadial tau ∧ b < l2Pairing tau f ∧
      rieszDensityEnergy N alpha rho - epsilon < rieszDensityEnergy N alpha tau := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hm : 0 < 2 / p := div_pos two_pos hp0
  have hErho := hrho.rieszDensityEnergy_pos hN hp ha haN hac
  obtain ⟨g, hgLip, hgB, hgR, hgAm, hgMass, hgEnergy,hgPair⟩ :=
    pairTrial hN hf.memLp_two hp ha haN hac hrho
  have hgMem (j : ℕ) (e : ENNReal) : MemLp (g j) e (lebesgue N) := by
    obtain ⟨K, hK⟩ := hgLip j
    exact compact_test_memLp hK.continuous (hgR j) e
  let r : ℕ → Profile N := fun j => OriginalRearrangement.schwarzRearrangement (N := N) (g j)
  have hrepr (j : ℕ) : OriginalRearrangement.IsSymmetricDecreasingRearrangement (g j) (r j) :=
    schwarzRearrangement_spec_of_nonnegative_memLp_two hN (hgMem j 2)
      (Eventually.of_forall fun x => (hgB j x).1)
  have hrM (j : ℕ) : MemLp (r j) (ENNReal.ofReal (2 / p)) (lebesgue N) :=
    (hrepr j).memLp hm (hgMem j _)
  have hrTwo (j : ℕ) : MemLp (r j) 2 (lebesgue N) := by
    have h := (hrepr j).memLp (by norm_num : (0 : ℝ) < 2)
      (hgMem j (ENNReal.ofReal (2 : ℝ)))
    simpa only [ENNReal.ofReal_ofNat] using h
  have hAm (j : ℕ) : localLq (2 / p) (r j) = localLq (2 / p) (g j) :=
    (hrepr j).localLq_eq hm (hgMem j _)
  have hMass (j : ℕ) : massL2 (r j) = massL2 (g j) := by
    have h := (hrepr j).localLq_eq (by norm_num : (0 : ℝ) < 2)
      (hgMem j (ENNReal.ofReal (2 : ℝ)))
    simpa only [localLq, absPow, Real.rpow_two, massL2] using h
  have hComparison (j : ℕ) : rieszDensityEnergy N alpha (g j) ≤ rieszDensityEnergy N alpha (r j) := by
    obtain ⟨K, hK⟩ := hgLip j
    exact (compact_test_schwarz_riesz_data hN ha haN
      (by positivity : 0 ≤ (j : ℝ) + 3) hK (hgB j) (hgR j)).2
  let denominator : ℕ → ℝ := fun j =>
    AlphaZero.criticalTrialDenominator N p (localLq (2 / p) (g j)) (massL2 (g j)) alpha
  have hdenominator : Tendsto denominator atTop (𝓝 (1 : ℝ)) := by
    have hA := hgAm.rpow_const (p := p * alpha / ((N : ℝ) * (p - 1))) (Or.inl one_ne_zero)
    have hB := hgMass.rpow_const (p := 1 - alpha / ((N : ℝ) * (p - 1))) (Or.inl one_ne_zero)
    simpa only [denominator, AlphaZero.criticalTrialDenominator, Real.one_rpow, one_mul] using hA.mul hB
  have hquotient : Tendsto (fun j => rieszDensityEnergy N alpha (g j) / denominator j)
      atTop (𝓝 (rieszDensityEnergy N alpha rho)) := by
    convert hgEnergy.div hdenominator one_ne_zero using 1
    simp only [div_one]
  have hpositive : ∀ᶠ j in atTop, 0 < rieszDensityEnergy N alpha (g j) :=
    hgEnergy.eventually (lt_mem_nhds hErho)
  have hclose : ∀ᶠ j in atTop, rieszDensityEnergy N alpha rho - epsilon <
      rieszDensityEnergy N alpha (g j) / denominator j :=
    hquotient.eventually (lt_mem_nhds (sub_lt_self _ hepsilon))
  obtain ⟨B,hbB,hBg⟩ := exists_between hb
  have hrA : Tendsto (fun j => localLq (2/p) (r j)) atTop (𝓝 1) :=
    hgAm.congr (fun j => (hAm j).symm)
  have hrB : Tendsto (fun j => massL2 (r j)) atTop (𝓝 1) :=
    hgMass.congr (fun j => (hMass j).symm)
  have hpairs : ∀ᶠ j in atTop, NonnegativeAE (r j) ∧ MemLp (r j) 2 (lebesgue N) ∧
      B ≤ l2Pairing (r j) f := by
    filter_upwards [hgPair.eventually (lt_mem_nhds hBg)] with j hj
    obtain ⟨K, hK⟩ := hgLip j
    exact ⟨Eventually.of_forall (hrepr j).target_nonnegative,hrTwo j,
      hj.le.trans (testSchwarzPair hN hf.memLp_two hr (by positivity : 0 ≤ (j:ℝ)+3)
        hK (hgB j) (hgR j))⟩
  have hpair := gaugeEventual hN hp hf hr hbB (a:=fun _ => alpha) hrA hrB hpairs
  obtain ⟨j, hjPositive, hjClose,hjP⟩ := (hpositive.and (hclose.and hpair)).exists
  have hrPositive : 0 < rieszDensityEnergy N alpha (r j) := hjPositive.trans_le (hComparison j)
  have hrNN : NonnegativeAE (r j) := Eventually.of_forall (hrepr j).target_nonnegative
  obtain ⟨hA, hB, hclass, henergy⟩ :=
    densityGauge_data hN hp ha haN hac hrNN (hrM j) (hrTwo j) hrPositive
  have hradial := densityGauge_centered_of_rearrangement hN hp ha haN hac
    (hrepr j) (hrM j) (hrTwo j) hrPositive
  have hdenEq : AlphaZero.criticalTrialDenominator N p
      (localLq (2 / p) (r j)) (massL2 (r j)) alpha = denominator j := by
    rw [hAm j, hMass j]
  have hdenPos := AlphaZero.criticalTrialDenominator_pos N p hA hB alpha
  rw [hdenEq] at hdenPos
  refine ⟨densityGauge p alpha (r j), hclass, hradial, hjP, ?_⟩
  rw [henergy, hdenEq]
  exact hjClose.trans_le (div_le_div_of_nonneg_right (hComparison j) hdenPos.le)

end TF45
