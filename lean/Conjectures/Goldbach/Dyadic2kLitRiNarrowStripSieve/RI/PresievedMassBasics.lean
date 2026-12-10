import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.AuxiliaryCutoff
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserUpperDensity
import Conjectures.Goldbach.Dyadic2kLitP3starUpperSieveGrh.Proof1

/-! Density and normalization for the two disjoint sets of sieving primes. -/

open Filter Finset
open scoped Topology
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace Dyadic2k.RI
noncomputable section

open Dyadic2k.P3star (twinConstant)

theorem rosserDensityProduct_nonneg (P : Finset ℕ) (hP : ∀ p ∈ P, 2 < p) :
    0 ≤ rosserDensityProduct P := by
  unfold rosserDensityProduct
  apply prod_nonneg
  intro p hp
  have h : (2 : ℝ) < p := by exact_mod_cast hP p hp
  exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith))

theorem goldbachEulerProduct_nonneg (z : ℕ) : 0 ≤ goldbachEulerProduct z := by
  change 0 ≤ rosserDensityProduct (oddPrimesUpTo z)
  apply rosserDensityProduct_nonneg
  intro p hp
  obtain ⟨_, hP, hodd⟩ := mem_filter.mp hp
  have h := hP.two_le
  exact lt_of_le_of_ne h fun he => by subst p; exact (by decide : ¬ Odd (2 : ℕ)) hodd

theorem largeRosserPrimes_mem {z z₀ p : ℕ} (hp : p ∈ largeRosserPrimes z z₀) :
    p.Prime ∧ 2 < p ∧ p < z₀ := by
  obtain ⟨hrange, hP, hodd⟩ := mem_filter.mp (mem_sdiff.mp hp).1
  have h₂ := hP.two_le
  have hlt : 2 < p := lt_of_le_of_ne h₂ fun he => by subst p; exact (by decide : ¬ Odd (2 : ℕ)) hodd
  exact ⟨hP, hlt, by have := mem_range.mp hrange; omega⟩

theorem goldbachEulerProduct_mul_large {z z₀ : ℕ} (hz : z < z₀) :
    goldbachEulerProduct z * rosserDensityProduct (largeRosserPrimes z z₀) =
      goldbachEulerProduct (z₀ - 1) := by
  classical
  have hsub : oddPrimesUpTo z ⊆ oddPrimesUpTo (z₀ - 1) := by
    intro p hp
    obtain ⟨hr, hpr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hr; omega), hpr⟩
  unfold goldbachEulerProduct rosserDensityProduct largeRosserPrimes
  rw [mul_comm, prod_sdiff hsub]

def rosserNormalizer (k : ℕ) : ℝ :=
  suzukiLowerSieveAmplitude *
    (Real.log ((2 ^ k : ℕ) : ℝ) * goldbachEulerProduct (cutoffLo k - 1))

theorem rosserNormalizer_tendsto :
    Tendsto rosserNormalizer atTop (𝓝 (4 * twinConstant / a)) := by
  have h := goldbachEulerProduct_cutoffLo_tendsto.const_mul suzukiLowerSieveAmplitude
  change Tendsto rosserNormalizer atTop (𝓝 _) at h
  have he : Real.exp Real.eulerMascheroniConstant ≠ 0 := (Real.exp_pos _).ne'
  have hC : suzukiLowerSieveAmplitude *
      ((2 * Real.exp (-Real.eulerMascheroniConstant) * twinConstant) / a) = 4 * twinConstant / a := by
    rw [rosserSieveAmplitude_eq, Real.exp_neg]
    field_simp
    ring
  rwa [hC] at h

end
end Dyadic2k.RI
