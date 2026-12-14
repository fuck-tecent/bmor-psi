import Conjectures.Goldbach.Ogp12FactorPrimes.FpBudget
import Conjectures.Goldbach.Ogp12FiPrimes.Assembly

namespace Conjectures.Goldbach.Ogp12FactorPrimes_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Conjectures.Goldbach.Ogp12FiPrimes_aux
open Conjectures.Goldbach.Ogp12FactorWeighted_aux
open Finset Filter ArithmeticFunction MeasureTheory Topology
noncomputable section

theorem fp_endpoint1_transfer {θ σ η ξ γ : ℝ} (hη : 0 < η) (hξ : Region ξ γ)
    (ha : θ - σ ≤ η * (ξ - γ)) (hb : σ ≤ η * γ)
    (h : FpEndpoint1 ξ γ) (j : ℕ) : ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, X ^ η ≤ Y → Y ≤ X →
      ∀ c : ℕ, ∑ q ∈ fwModuli X θ σ, unweightedErr Y q c ≤ X / Real.log X ^ j := by
  obtain ⟨T, ht⟩ := eventually_atTop.mp (h (j + 1))
  filter_upwards [eventually_gt_atTop 1, log_large 1, log_large ((η ^ (j + 1))⁻¹),
    (tendsto_rpow_atTop hη).eventually (eventually_ge_atTop T)] with X hx hl hl' hT
  intro Y hy hyX c
  have hx' : 0 < X := by linarith
  have hl₀ : 0 < Real.log X := by linarith
  have hs := fw_mono hx.le hy (by linarith [hξ.sub_bound] : γ ≤ ξ) hξ.pos.le ha hb
  have hlog : η * Real.log X ≤ Real.log Y := by
    rw [← Real.log_rpow hx']
    exact Real.log_le_log (by positivity) hy
  have hpow : Real.log X ^ j ≤ Real.log Y ^ (j + 1) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hlog (j + 1))
    rw [mul_pow, pow_succ (Real.log X), mul_left_comm]
    exact le_mul_of_one_le_right (by positivity) ((inv_le_iff_one_le_mul₀' (by positivity)).mp hl')
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans ?_
  refine (ht Y (hT.trans hy) c).trans ?_
  exact (div_le_div_of_nonneg_right hyX ((pow_pos hl₀ j).le.trans hpow)).trans
    (div_le_div_of_nonneg_left hx'.le (pow_pos hl₀ _) hpow)

lemma fp_trivial {X θ t : ℝ} (hX : 4 ≤ X) (hL : 1 ≤ Real.log X)
    (hθ : 0 ≤ θ) (hθ' : θ < 3/22) (ht : 3 ≤ t) (htX : t ≤ X) (c : ℕ → ℕ) :
    ∑ q ∈ moduli X θ, unweightedErr t q (c q) ≤
      trivialConst * t * Real.log X ^ 16 + 16 * X ^ θ * Real.log X ^ 2 := by
  have hx1 : 1 ≤ X := by linarith
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hlt : Real.log t ≤ Real.log X := Real.log_le_log (by linarith) htX
  have hlt0 : 0 ≤ Real.log t := Real.log_nonneg ht1
  obtain ⟨hN, hNX⟩ := modulus_range hx1 hθ (by linarith)
  have hNlog : Real.log (⌊X ^ θ⌋₊ : ℝ) ≤ Real.log X :=
    Real.log_le_log (Nat.cast_pos.mpr hN) hNX
  have hN0 : 0 ≤ Real.log (⌊X ^ θ⌋₊ : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  have hterm (q : ℕ) (hq : q ∈ moduli X θ) :
      unweightedErr t q (c q) ≤
        16 * Real.log X ^ 2 * t * (1 / (q : ℝ)) + 16 * Real.log X ^ 2 +
          psi 1 * Real.pi * t * (tau q ^ 4 / q) := by
    have hq1 := (mem_Icc.mp hq).1
    unfold unweightedErr
    refine (abs_sub _ _).trans ?_
    have hmn : 0 ≤ unweightedMain t q (c q) := mul_nonneg (density_nonneg hq1 _) (unweightedIntegral_nonneg t)
    rw [abs_of_nonneg (unweightedMass_nonneg _ _ _), abs_of_nonneg hmn]
    have h1 : unweightedMass t q (c q) ≤ 16 * Real.log X ^ 2 * t * (1 / (q : ℝ)) + 16 * Real.log X ^ 2 := by
      have hm := (unweightedMass_le_two_mass t q (c q)).trans
        (mul_le_mul_of_nonneg_left (mass_le_general ht1 hq1 (c q)) (by norm_num))
      have hsq : Real.log t ^ 2 ≤ Real.log X ^ 2 := pow_le_pow_left₀ hlt0 hlt 2
      have hnon : 0 ≤ t / (q : ℝ) + 1 := by positivity
      calc
        _ ≤ 2 * (8 * Real.log X ^ 2 * (t / q + 1)) := by
          refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hnon
        _ = _ := by ring
    have h2 : unweightedMain t q (c q) ≤ psi 1 * Real.pi * t * (tau q ^ 4 / q) := by
      unfold unweightedMain
      have hd := density_le hq1 (c q)
      have hi := unweightedIntegral_le_two_area ht0
      rw [area_eq] at hi
      refine (mul_le_mul hd hi (unweightedIntegral_nonneg t) (by have := psi_one.1; unfold tau; positivity)).trans_eq ?_
      ring
    linarith
  calc
    _ ≤ ∑ q ∈ moduli X θ, (16 * Real.log X ^ 2 * t * (1 / (q : ℝ)) + 16 * Real.log X ^ 2 +
          psi 1 * Real.pi * t * (tau q ^ 4 / q)) := sum_le_sum hterm
    _ = 16 * Real.log X ^ 2 * t * (∑ q ∈ moduli X θ, 1 / (q : ℝ)) +
          16 * Real.log X ^ 2 * ((moduli X θ).card : ℝ) +
          psi 1 * Real.pi * t * (∑ q ∈ moduli X θ, tau q ^ 4 / q) := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← mul_sum]
      ring
    _ ≤ 16 * Real.log X ^ 2 * t * (2 * Real.log X) +
          16 * Real.log X ^ 2 * X ^ θ +
          psi 1 * Real.pi * t * (2 * Real.log X) ^ 16 := by
      have hh0 : ∑ q ∈ moduli X θ, 1 / (q : ℝ) ≤ 2 * Real.log X := by
        have h := harmonic_majorant hN 0
        simp only [pow_zero, pow_one] at h
        exact h.trans (by linarith)
      have hcard : ((moduli X θ).card : ℝ) ≤ X ^ θ := by
        rw [moduli, Nat.card_Icc, Nat.add_sub_cancel]
        exact Nat.floor_le (by positivity)
      have hh4 : ∑ q ∈ moduli X θ, tau q ^ 4 / q ≤ (2 * Real.log X) ^ 16 := by
        have h := harmonic_majorant hN 4
        exact h.trans (pow_le_pow_left₀ (by linarith) (by linarith) 16)
      have hψ := psi_one.1
      have hπ := Real.pi_pos
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hh0 (by positivity))
        (mul_le_mul_of_nonneg_left hcard (by positivity)))
        (mul_le_mul_of_nonneg_left hh4 (by positivity))
    _ ≤ _ := by
      have hpow : Real.log X ^ 3 ≤ Real.log X ^ 16 := pow_le_pow_right₀ hL (by decide)
      unfold trivialConst
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ 32 * t by positivity)]


end
end Conjectures.Goldbach.Ogp12FactorPrimes_aux
