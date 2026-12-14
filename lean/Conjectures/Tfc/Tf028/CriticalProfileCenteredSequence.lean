import Conjectures.Tfc.Tf028.CriticalProfileDensityGauge
import Conjectures.Tfc.Tf028.CriticalProfileFullTests

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual centered maximizing sequence for the WHOLE nonradial supremum

F042 / TF029, original Section 1 direct-method consumer. Every original
full-class density produces genuine compact tests. The paid compact-test
Riesz comparison and exact Schwarz power preservation center each test;
the literal original density gauge restores both moments. Its denominator
really tends to one. Thus centered unit trials approach EVERY full-class
energy, and an actual centered sequence approaches the SAME full nonradial
supremum. Fixed-alpha extraction and no-loss then give a nonvacuous density
maximizer. This is not yet a physical original ground: the source Euler
equation, physical normalization and full-real own-P minimum remain distinct.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- Every full nonradial member, including m<1, has an ACTUAL centered
two-unit-moment trial arbitrarily close from below in original energy. -/
theorem DensityClass.exists_centered_density_energy_gt {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ tau : Profile N, DensityClass N (2 / p) tau ∧ CenteredRadial tau ∧
      rieszDensityEnergy N alpha rho - epsilon < rieszDensityEnergy N alpha tau := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hm : 0 < 2 / p := div_pos two_pos hp0
  have hErho := hrho.rieszDensityEnergy_pos hN hp ha haN hac
  obtain ⟨g, hgLip, hgB, hgR, hgAm, hgMass, hgEnergy⟩ :=
    hrho.exists_compact_tests_moments_energy hN hp ha haN hac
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
    convert hgEnergy.div hdenominator one_ne_zero using 1 <;> first | rfl | simp only [div_one]
  have hpositive : ∀ᶠ j in atTop, 0 < rieszDensityEnergy N alpha (g j) :=
    hgEnergy.eventually (lt_mem_nhds hErho)
  have hclose : ∀ᶠ j in atTop, rieszDensityEnergy N alpha rho - epsilon <
      rieszDensityEnergy N alpha (g j) / denominator j :=
    hquotient.eventually (lt_mem_nhds (sub_lt_self _ hepsilon))
  obtain ⟨j, hjPositive, hjClose⟩ := (hpositive.and hclose).exists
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
  refine ⟨densityGauge p alpha (r j), hclass, hradial, ?_⟩
  rw [henergy, hdenEq]
  exact hjClose.trans_le (div_le_div_of_nonneg_right (hComparison j) hdenPos.le)

/-- The centered sequence is PRODUCED at the literal supremum over every
nonradial unit density, rather than supplied as a compactness hypothesis. -/
theorem exists_centered_unit_density_maximizing_sequence {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) :
    ∃ f : ℕ → Profile N, (∀ j, DensityClass N (2 / p) (f j)) ∧
      (∀ j, CenteredRadial (f j)) ∧
      Tendsto (fun j => rieszDensityEnergy N alpha (f j)) atTop
        (𝓝 (unitDensitySupremum N p alpha)) := by
  classical
  obtain ⟨g, hg, hmax⟩ := exists_unit_density_maximizing_sequence hN hp ha haN hac
  have htrial (j : ℕ) : ∃ f : Profile N, DensityClass N (2 / p) f ∧ CenteredRadial f ∧
      rieszDensityEnergy N alpha (g j) - 1 / ((j : ℝ) + 1) < rieszDensityEnergy N alpha f :=
    (hg j).exists_centered_density_energy_gt hN hp ha haN hac (by positivity)
  choose f hf hradial hgt using htrial
  refine ⟨f, hf, hradial, ?_⟩
  have hlow : Tendsto (fun j : ℕ => rieszDensityEnergy N alpha (g j) - 1 / ((j : ℝ) + 1))
      atTop (𝓝 (unitDensitySupremum N p alpha)) := by
    simpa only [sub_zero] using hmax.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun j => (hgt j).le) (fun j => (hf j).rieszDensityEnergy_le_supremum hN hp ha haN hac)

/-- NONVACUOUS attainment of the fixed-alpha FULL nonradial density
supremum. The separate physical original ground existence is not inferred. -/
theorem exists_centered_fixed_alpha_density_maximizer {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) :
    ∃ rho : Profile N, CenteredRadial rho ∧ DensityClass N (2 / p) rho ∧
      rieszDensityEnergy N alpha rho = unitDensitySupremum N p alpha ∧
      ∀ tau : Profile N, DensityClass N (2 / p) tau →
        rieszDensityEnergy N alpha tau ≤ rieszDensityEnergy N alpha rho := by
  obtain ⟨f, hf, hradial, hmax⟩ := exists_centered_unit_density_maximizing_sequence hN hp ha haN hac
  exact centered_maximizing_sequence_attains_supremum hN hp ha haN hac hf hradial hmax

end TfcTf000.CriticalProfile
