import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Support.P12Compat
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.SieveBridge
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.SieveMassBounds
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.SieveResonancePower

/- The prime-band normalization uses the attributed P12 support and the six
finite coefficient estimates. No distribution estimate is added as a premise. -/
noncomputable section
namespace KcNpcShift
open Erdos12Proof Filter

abbrev bandModulus (y R : ℝ) (p : primeBand y R) : ℕ := p.val

theorem bandModulus_prime (y R : ℝ) (p : primeBand y R) :
    (bandModulus y R p).Prime :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp p.property).1).2

instance bandModulusNeZero (y R : ℝ) (p : primeBand y R) :
    NeZero (bandModulus y R p) :=
  ⟨(bandModulus_prime y R p).ne_zero⟩

theorem bandModulus_lower (y R : ℝ) (p : primeBand y R) :
    y < (bandModulus y R p : ℝ) :=
  (Finset.mem_filter.mp p.property).2

theorem bandModulus_upper (y R : ℝ) (hR : 0 ≤ R) (p : primeBand y R) :
    (bandModulus y R p : ℝ) ≤ R :=
  ((mem_primesThrough hR).mp (Finset.mem_filter.mp p.property).1).2

theorem bandModulus_pairwise_coprime (y R : ℝ)
    (i j : primeBand y R) (hij : i ≠ j) :
    (bandModulus y R i).Coprime (bandModulus y R j) :=
  (Nat.coprime_primes (bandModulus_prime y R i)
    (bandModulus_prime y R j)).mpr (fun h => hij (Subtype.ext h))

theorem band_beta_nonneg (y R : ℝ) (hR : 1 < R) (n : ℤ) :
    0 ≤ betaWeight (bandModulus y R) R n :=
  betaWeight_nonneg (bandModulus y R)
    (fun p => (bandModulus_prime y R p).one_lt) R hR n

theorem band_beta_on_prime (y R : ℝ) (hR : 1 < R)
    (p : ℕ) (hp : p.Prime) (hRp : R < (p : ℝ)) :
    betaWeight (bandModulus y R) R (p : ℤ) = sieveMass (bandModulus y R) R := by
  apply betaWeight_on_survivor (bandModulus y R)
    (fun i => (bandModulus_prime y R i).one_lt) R hR
  intro i
  have hz : (p : ZMod (bandModulus y R i)) ≠ 0 := by
    intro hzero
    have hdiv : bandModulus y R i ∣ p :=
      (CharP.cast_eq_zero_iff (ZMod (bandModulus y R i)) (bandModulus y R i) p).mp hzero
    rcases hp.eq_one_or_self_of_dvd _ hdiv with h1 | heq
    · exact (bandModulus_prime y R i).ne_one h1
    · have hle := bandModulus_upper y R (by linarith) i
      rw [heq] at hle
      linarith
  simpa only [Int.cast_natCast] using hz

theorem band_beta_spectral_mass (y R : ℝ) (hR : 1 < R) :
    (∑ k : ComplexSieveCube (bandModulus y R)
      with (spectralDenominator (bandModulus y R) k : ℝ) < R ^ 2,
      |betaCoefficient (bandModulus y R) R k|) ≤ Real.exp 4 * R ^ 4 := by
  simpa only [betaCoefficient] using
    scaled_spectrum_mass_bound (bandModulus y R)
      (fun p => (bandModulus_prime y R p).one_lt) Subtype.val_injective R hR

theorem band_beta_denominator_mass (y R : ℝ) (hR : 1 < R) :
    (∑ k : ComplexSieveCube (bandModulus y R)
      with (spectralDenominator (bandModulus y R) k : ℝ) < R ^ 2,
      (spectralDenominator (bandModulus y R) k : ℝ) *
        |betaCoefficient (bandModulus y R) R k|) ≤ Real.exp 4 * R ^ 6 := by
  simpa only [betaCoefficient] using
    scaled_spectrum_denominator_mass_bound (bandModulus y R)
      (fun p => (bandModulus_prime y R p).one_lt) Subtype.val_injective R hR

def bandLower (D : ℕ) : ℝ := (5 : ℝ) ^ (2 * D)

def bandLevelExponent (D : ℕ) : ℝ := 1 / (1024 * (D : ℝ))

def bandLevel (D N : ℕ) : ℝ := (N : ℝ) ^ bandLevelExponent D

def bandLogConstant (D : ℕ) : ℝ :=
  primeBandDensityConstant * bandLevelExponent D / Real.log (bandLower D)

theorem bandLower_two_le (D : ℕ) (hD : 0 < D) : 2 ≤ bandLower D := by
  have hp : (5 : ℝ) ≤ (5 : ℝ) ^ (2 * D) :=
    le_self_pow₀ (by norm_num) (by omega)
  exact (by norm_num : (2 : ℝ) ≤ 5).trans hp

theorem bandLevelExponent_pos (D : ℕ) (hD : 0 < D) :
    0 < bandLevelExponent D := by
  unfold bandLevelExponent
  exact one_div_pos.mpr (mul_pos (by norm_num) (Nat.cast_pos.mpr hD))

theorem bandLogConstant_pos (D : ℕ) (hD : 0 < D) : 0 < bandLogConstant D := by
  unfold bandLogConstant
  exact div_pos (mul_pos primeBandDensityConstant_pos (bandLevelExponent_pos D hD))
    (Real.log_pos (lt_of_lt_of_le (by norm_num) (bandLower_two_le D hD)))

theorem band_beta_resonant_mass (D : ℕ) (hD : 0 < D) (R : ℝ) (hR : 1 < R)
    (q : ℕ) (hq : 0 < q) :
    (∑ k : ComplexSieveCube (bandModulus (bandLower D) R)
      with unitExp ((q : ℝ) * sieveFrequency (bandModulus (bandLower D) R) k) = 1,
      |betaCoefficient (bandModulus (bandLower D) R) R k|) ≤
        (q : ℝ) ^ (1 / (2 * (D : ℝ))) := by
  have hlarge (i : primeBand (bandLower D) R) :
      5 ^ (2 * D) ≤ bandModulus (bandLower D) R i := by
    have hi := (bandModulus_lower (bandLower D) R i).le
    unfold bandLower at hi
    exact_mod_cast hi
  simpa only [betaCoefficient] using
    scaled_resonant_coefficient_power_bound (bandModulus (bandLower D) R)
      (bandModulus_prime (bandLower D) R)
      (bandModulus_pairwise_coprime (bandLower D) R)
      D q hD hq hlarge R hR

theorem band_mass_log_lower (D : ℕ) (hD : 0 < D) (N : ℕ) (hN : 0 < N)
    (hR : 1 < bandLevel D N)
    (hcut : bandLower D ≤ (bandLevel D N) ^ sieveMassExponent) :
    bandLogConstant D * Real.log (N : ℝ) ≤
      sieveMass (bandModulus (bandLower D) (bandLevel D N)) (bandLevel D N) := by
  have hmass := primeBand_density_bound (bandLevel D N) (bandLower D) hR
    (bandLower_two_le D hD) hcut
  rw [← finitePrimeSieveMass_eq] at hmass
  calc
    _ = primeBandDensityConstant * Real.log (bandLevel D N) /
        Real.log (bandLower D) := by
      rw [bandLogConstant, bandLevel, Real.log_rpow (Nat.cast_pos.mpr hN)]
      ring
    _ ≤ _ := hmass

theorem band_parameters_eventually (D : ℕ) (hD : 0 < D) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      1 < bandLevel D N ∧ bandLower D ≤ (bandLevel D N) ^ sieveMassExponent := by
  have hlevel : Tendsto (bandLevel D) atTop atTop := by
    change Tendsto (fun N : ℕ => (N : ℝ) ^ bandLevelExponent D) atTop atTop
    simpa only [Function.comp_def] using
      (tendsto_rpow_atTop (bandLevelExponent_pos D hD)).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  have hpower : Tendsto (fun N : ℕ => (bandLevel D N) ^ sieveMassExponent) atTop atTop :=
    (tendsto_rpow_atTop sieveMassExponent_pos).comp hlevel
  have hevent : ∀ᶠ N : ℕ in atTop,
      1 < bandLevel D N ∧ bandLower D ≤ (bandLevel D N) ^ sieveMassExponent :=
    (hlevel.eventually (eventually_gt_atTop 1)).and
      (hpower.eventually (eventually_ge_atTop (bandLower D)))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hevent
  refine ⟨max N₁ 2, le_max_right _ _, ?_⟩
  intro N hN
  exact hN₁ N ((le_max_left _ _).trans hN)

/-- One threshold supplies the density, majorization, and finite spectral estimates. -/
theorem primeBand_beta_package (D : ℕ) (hD : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let R := bandLevel D N
      let m := bandModulus (bandLower D) R
      c * Real.log (N : ℝ) ≤ sieveMass m R ∧
      (∀ n : ℤ, 0 ≤ betaWeight m R n) ∧
      (∀ p : ℕ, p.Prime → R < (p : ℝ) → betaWeight m R (p : ℤ) = sieveMass m R) ∧
      (∑ k : ComplexSieveCube m with (spectralDenominator m k : ℝ) < R ^ 2,
        |betaCoefficient m R k|) ≤ Real.exp 4 * R ^ 4 ∧
      (∑ k : ComplexSieveCube m with (spectralDenominator m k : ℝ) < R ^ 2,
        (spectralDenominator m k : ℝ) * |betaCoefficient m R k|) ≤ Real.exp 4 * R ^ 6 ∧
      (∀ q : ℕ, 0 < q →
        (∑ k : ComplexSieveCube m with unitExp ((q : ℝ) * sieveFrequency m k) = 1,
          |betaCoefficient m R k|) ≤ (q : ℝ) ^ (1 / (2 * (D : ℝ)))) := by
  obtain ⟨N₀, hN₀, hparams⟩ := band_parameters_eventually D hD
  refine ⟨bandLogConstant D, bandLogConstant_pos D hD, N₀, hN₀, ?_⟩
  intro N hN
  dsimp only
  obtain ⟨hR, hcut⟩ := hparams N hN
  have hNpos : 0 < N := lt_of_lt_of_le (by omega : 0 < N₀) hN
  exact ⟨band_mass_log_lower D hD N hNpos hR hcut,
    band_beta_nonneg (bandLower D) (bandLevel D N) hR,
    band_beta_on_prime (bandLower D) (bandLevel D N) hR,
    band_beta_spectral_mass (bandLower D) (bandLevel D N) hR,
    band_beta_denominator_mass (bandLower D) (bandLevel D N) hR,
    band_beta_resonant_mass D hD (bandLevel D N) hR⟩

end KcNpcShift
