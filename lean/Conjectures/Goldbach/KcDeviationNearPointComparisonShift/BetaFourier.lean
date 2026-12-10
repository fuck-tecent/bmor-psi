import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.SieveBridge
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.PhaseBridge

/- Finite-window consequences of the normalized sieve expansion.
The phase and all coefficients are the actual attributed support definitions. -/
noncomputable section
namespace KcNpcShift
open Erdos12Proof

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (m : ι → ℕ) [∀ i, NeZero (m i)]

def betaPowerSum (R : ℝ) (d : ℕ) (α : ℝ) (u ℓ : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ℓ,
    (betaWeight m R ((u + n : ℕ) : ℤ) : ℂ) *
      KcNpc.eK (α * ((u + n : ℕ) : ℝ) ^ d)

def powerSpectrumSum (d : ℕ) (α : ℝ) (u ℓ : ℕ) (k : ComplexSieveCube m) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ℓ,
    KcNpc.eK (α * ((u + n : ℕ) : ℝ) ^ d +
      sieveFrequency m k * ((u + n : ℕ) : ℝ))

def betaWindowMass (R : ℝ) (u ℓ : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ℓ, betaWeight m R ((u + n : ℕ) : ℤ)

/-- Exact finite interchange; no interval-size hypothesis is needed for this identity. -/
theorem betaPowerSum_eq_spectral (hm : ∀ i, 1 < m i)
    (R : ℝ) (hR : 0 < R) (d : ℕ) (α : ℝ) (u ℓ : ℕ) :
    betaPowerSum m R d α u ℓ =
      ∑ k : ComplexSieveCube m with (spectralDenominator m k : ℝ) < R ^ 2,
        (betaCoefficient m R k : ℂ) * powerSpectrumSum m d α u ℓ k := by
  classical
  unfold betaPowerSum
  simp_rw [betaWeight_expansion m hm R hR, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  unfold powerSpectrumSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hphase :
      unitExp (((u + n : ℕ) : ℤ) * sieveFrequency m k) *
          KcNpc.eK (α * ((u + n : ℕ) : ℝ) ^ d) =
        KcNpc.eK (α * ((u + n : ℕ) : ℝ) ^ d +
          sieveFrequency m k * ((u + n : ℕ) : ℝ)) := by
    rw [unitExp_eq_eK, ← KcNpc.model_eK_add]
    apply congrArg KcNpc.eK
    push_cast
    ring
  rw [mul_assoc, hphase]

theorem betaPowerSum_norm_le_spectral (hm : ∀ i, 1 < m i)
    (R : ℝ) (hR : 0 < R) (d : ℕ) (α : ℝ) (u ℓ : ℕ) :
    ‖betaPowerSum m R d α u ℓ‖ ≤
      ∑ k : ComplexSieveCube m with (spectralDenominator m k : ℝ) < R ^ 2,
        |betaCoefficient m R k| * ‖powerSpectrumSum m d α u ℓ k‖ := by
  rw [betaPowerSum_eq_spectral m hm R hR d α u ℓ]
  apply (norm_sum_le _ _).trans
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro k hk
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

theorem betaWindowMass_nonneg (hm : ∀ i, 1 < m i)
    (R : ℝ) (hR : 1 < R) (u ℓ : ℕ) : 0 ≤ betaWindowMass m R u ℓ := by
  unfold betaWindowMass
  apply Finset.sum_nonneg
  intro n hn
  exact betaWeight_nonneg m hm R hR _

theorem betaPowerSum_norm_le_mass (hm : ∀ i, 1 < m i)
    (R : ℝ) (hR : 1 < R) (d : ℕ) (α : ℝ) (u ℓ : ℕ) :
    ‖betaPowerSum m R d α u ℓ‖ ≤ betaWindowMass m R u ℓ := by
  unfold betaPowerSum betaWindowMass
  apply (norm_sum_le _ _).trans
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro n hn
  rw [norm_mul, KcNpc.model_eK_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (betaWeight_nonneg m hm R hR _)]

theorem betaPowerSum_zero_eq_mass (R : ℝ) (d : ℕ) (u ℓ : ℕ) :
    betaPowerSum m R d 0 u ℓ = (betaWindowMass m R u ℓ : ℂ) := by
  simp [betaPowerSum, betaWindowMass, KcNpc.eK]

theorem betaPowerSum_zero_norm (hm : ∀ i, 1 < m i)
    (R : ℝ) (hR : 1 < R) (d : ℕ) (u ℓ : ℕ) :
    ‖betaPowerSum m R d 0 u ℓ‖ = betaWindowMass m R u ℓ := by
  rw [betaPowerSum_zero_eq_mass, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (betaWindowMass_nonneg m hm R hR u ℓ)]

end KcNpcShift
