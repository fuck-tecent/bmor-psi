import Conjectures.Cuts.Taske724d7d203de1af512de02c5
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserSource

namespace Dyadic2k.RI
noncomputable section

open Filter Finset
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2Sieve

theorem rosserSieveAmplitude_eq :
    suzukiLowerSieveAmplitude = 2 * Real.exp Real.eulerMascheroniConstant :=
  suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
    jr1965Section13HatSourceContract

/-- The workbench's uniform upper density theorem specializes to the actual
    Rosser coefficients used here with multiplicative density `1/φ(d)`. -/
theorem rosser_upper_density {s ε : ℝ} (hs : 3 / 2 ≤ s) (hs' : s ≤ 4) (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p) → (∀ p ∈ P, p < ⌈(D : ℝ) ^ (1 / s)⌉₊) →
      oddTotientMass D (rosserArithmeticWeight P D true) ≤
        rosserDensityProduct P * (suzukiContinuousUpperFactor s + ε) := by
  classical
  obtain ⟨K, hK, hlocal⟩ := rosser_band_local
  have hsrc : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by constructor <;> norm_num
  obtain ⟨C₁, _, h₁⟩ := exists_upperRosserDensity_at_natCeil_of_suzuki_allDepth
    jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_, _, A, _, _, hA, hup⟩ := h₁ C₁ le_rfl
  obtain ⟨Dσ, _, hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16 : ℝ) s (by norm_num)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hUB := ht.eventually (eventually_all_depth_suzuki_error_half
    jr1965Section13HatLayers (K := K) (s := s) jr1965Section13HatSourceContract.toSection13HatContract
    (show 0 ≤ A by linarith) (by linarith) ε hε)
  filter_upwards [hUB, ht.eventually_ge_atTop Dσ, eventually_ge_atTop (2 : ℕ)] with D hUB hD hD₂
  intro P hp hcut
  let S := rosserBand P hp
  let V := rosserDensityProduct P
  let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
  have hf : S.prodPrimes.primeFactors = P := Nat.primeFactors_prod fun p hp' => (hp p hp').1
  have hz : 2 ≤ z := Nat.lt_ceil.mpr (by
    change (1 : ℝ) < (D : ℝ) ^ (1 / s)
    exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < D)) (by positivity : 0 < 1 / s))
  have hc (p : ℕ) (h : p ∈ S.prodPrimes.primeFactors) : p < z := hcut p (hf ▸ h)
  have he : suzukiVProduct S (z : ℝ) = V := by
    unfold suzukiVProduct
    rw [filter_eq_self.mpr (fun p h => by exact_mod_cast hc p h), hf]
    apply prod_congr rfl
    intro p h
    change 1 - GoldbachRoughFifth.progressionDensity p = _
    rw [GoldbachRoughFifth.progressionDensity_prime (hp p h).1]
  have hV : 0 ≤ V := he ▸ (suzukiVProduct_pos S (z : ℝ)).le
  have h := hup S K hK (hlocal P hp) D hD₂ s hs hs' (hσ _ hD) hz hc
  have hp' := suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt S (z := (z : ℝ))
    (fun p h => by exact_mod_cast hc p h)
  rw [← hp', he] at h
  have hmass := rosserBand_mainSum_eq_oddTotientMass P D true hp
  change S.mainSum (MathlibNt.SieveTheory.LinearSieve.upperRosserWeight S.prodPrimes D) = _ at hmass
  rw [hmass] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hUB _).2.le) hV)

end
end Dyadic2k.RI
