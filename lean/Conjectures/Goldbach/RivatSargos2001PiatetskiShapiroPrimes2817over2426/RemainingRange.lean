import Conjectures.Cuts.Task31e1f893f221331ee19710f3
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.CompensationTransfer
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.SawtoothReduction
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.VaalerTransfer

namespace RivatSargos2001

noncomputable section
open Finset Filter Real PSScratch.ExceptionalCount

private theorem official_zero_frequency_prefix {g : ℝ} (hg : 9 / 10 ≤ g) (hg1 : g < 1) :
    ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ n ≥ K, |∑ k ∈ range n, compensation g k| ≤ η*(n : ℝ) := by
  have hAll (u : ℝ) (hu : 9 / 10 ≤ u) (hu1 : u < 1) :
      PSScratch.CompensatedPowerBound.MangoldtOscillatoryBound u :=
    PSScratch.HeathBrownDyadic.mangoldt_oscillatory_bound_of_prop2_prop3 hu hu1
      (PSScratch.TypeIIProp2.bf_prop2 hu hu1)
      (PSScratch.TypeIBeta.typeI_beta_bound_of_method2 hu hu1
        (PSScratch.TypeIMethod2.typeI_method2_inner (by linarith) hu1))
  obtain ⟨C,δ,_,hδ,hF⟩ :=
    PSScratch.CompensatedPowerBound.compensated_power_bound_of_mangoldt hAll g hg hg1
  obtain ⟨N,hN⟩ := eventually_atTop.mp hF
  intro η hη
  have ht : Tendsto (fun n : ℕ => (n : ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (C / η))
  refine ⟨max N K + 2, ?_⟩
  intro n hn
  obtain _ | m := n
  · omega
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hf := hN m (by omega) 0 (by norm_num)
  have hz : fourierSum m (compensation g) 0 = ((∑ k ∈ range (m+1), compensation g k : ℝ) : ℂ) := by
    simp [fourierSum, additivePhase]
  rw [hz, Complex.norm_real, Real.norm_eq_abs] at hf
  have hc := (div_le_iff₀ hη).mp (hK m (by omega))
  calc
    _ ≤ C*(m : ℝ)^(1 - δ) := hf
    _ ≤ ((m : ℝ)^δ * η) * (m : ℝ)^(1-δ) :=
      mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hm.le _)
    _ = η*m := by
      rw [mul_comm ((m : ℝ)^δ) η, mul_assoc, ← Real.rpow_add hm]
      simp
    _ ≤ _ := by rw [Nat.cast_succ]; linarith

private theorem official_pointwise_error {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (k : ℕ) :
    |primeLog k * (sampledFlag (1/g) k - powerIncrement g k) -
      compensation g k * powerIncrement g k| ≤ Real.log k / ((k : ℝ) + 1) := by
  classical
  have hr : 0 ≤ Real.log k / ((k : ℝ) + 1) :=
    div_nonneg (Real.log_natCast_nonneg _) (by positivity)
  by_cases hp : k.Prime
  · by_cases h : sampled (1/g) k
    · have hs : ∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ) ^ (1/g)⌋₊ = k := h
      have hmem : k ∈ {p : ℕ | p.Prime ∧ ∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ) ^ (1/g)⌋₊ = p} := ⟨hp,hs⟩
      simp only [primeLog, sampledFlag, ite_eq_left hp, ite_eq_left h, compensation,
        Set.indicator_of_mem hmem, primeWeight]
      have he := PSScratch.PSIndicator.compensated_smooth_error hg hg1 hp.one_le
      rw [show Real.log k * (1 - powerIncrement g k) -
        ((k : ℝ)^(1-g)*Real.log k/g - Real.log k)*powerIncrement g k =
        -(Real.log k * ((k : ℝ)^(1-g)/g * ((((k : ℝ)+1)^g) - (k : ℝ)^g) - 1)) by
          unfold powerIncrement; push_cast; ring, abs_neg]
      exact he
    · have hmem : k ∉ {p : ℕ | p.Prime ∧ ∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ) ^ (1/g)⌋₊ = p} :=
        fun hk => h hk.2
      simp only [primeLog, sampledFlag, ite_eq_left hp, ite_eq_right h, compensation, Set.indicator_of_notMem hmem, primeWeight]
      simpa only [zero_sub, mul_neg, neg_mul, sub_self, abs_zero] using hr
  · have hmem : k ∉ {p : ℕ | p.Prime ∧ ∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ) ^ (1/g)⌋₊ = p} :=
      fun hk => hp hk.1
    simpa [primeLog, hp, compensation, Set.indicator_of_notMem hmem, primeWeight] using hr

/-- The true discrepancy has cancellation on the interval furnished by the verified
    Balog–Friedlander bounds in the official module. -/
theorem verified_low_range_discrepancy {g : ℝ} (hg : 9/10 ≤ g) (hg1 : g < 1) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n ≥ K, |primeDiscrepancy (1/g) g n| ≤ ε*(n : ℝ)^g :=
  discrepancy_of_compensated_prefix (1/g) (by linarith) hg1.le (compensation g)
    (official_zero_frequency_prefix hg hg1)
    (official_pointwise_error (by linarith) hg1.le)

/-- The actual von Mangoldt sawtooth error is subleading in the proven interval. -/
theorem verified_low_range_mangoldt {g : ℝ} (hg : 9 / 10 ≤ g) (hg1 : g < 1) :
    MangoldtSawEstimate g := by
  intro ε hε
  have hg0 : 0 < g := by linarith
  have hc : 1 < 1 / g := (lt_div_iff₀ hg0).mpr (by linarith)
  have heq (X : ℕ) : primeDiscrepancy (1/g) g X =
      ∑ p ∈ range X with p.Prime, Real.log p * sawDifference g p := by
    simpa only [one_div_one_div] using primeDiscrepancy_eq_saw hc X
  obtain ⟨K, hK⟩ := verified_low_range_discrepancy hg hg1 (ε/2) (half_pos hε)
  obtain ⟨N, hN⟩ := primePower_error_small (γ := g) (by linarith) (ε/2) (half_pos hε)
  refine ⟨max N K, ?_⟩
  intro X hX
  have hprim := hK X ((le_max_right ..).trans hX)
  rw [heq] at hprim
  obtain ⟨hl, hu⟩ := abs_le.mp hprim
  obtain ⟨el, eu⟩ := abs_le.mp (hN X ((le_max_left ..).trans hX)
    (range X) (sawDifference g) (fun n hn => (mem_range.mp hn).le)
    (fun n _ => abs_sawDifference_le g n))
  exact abs_le.mpr ⟨by linarith only [hl,el], by linarith only [hu,eu]⟩

/-- Only the open interval below 9/10 is needed as an additional analytic input. -/
theorem mangoldt_full_range_of_remaining
    (h : ∀ g : ℝ, 2426/2817 < g → g < 9/10 → MangoldtSawEstimate g) :
    ∀ g : ℝ, 2426/2817 < g → g < 1 → MangoldtSawEstimate g := by
  intro g h₀ h₁
  rcases lt_or_ge g (9/10) with hlow | hhigh
  · exact h g h₀ hlow
  · exact verified_low_range_mangoldt hhigh h₁

/-- The prime-value count throughout 1<c≤10/9. -/
theorem verified_low_range_count {c : ℝ} (hc : 1 < c) (hc1 : c ≤ 10/9) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ x ≥ X₀,
      |((primeValues c x).card : ℝ) - x^(1/c)/Real.log x| ≤ ε*(x^(1/c)/Real.log x) := by
  apply count_of_discrepancy hc
  have hc0 : 0 < c := by linarith
  have hg : 9 / 10 ≤ 1 / c := (le_div_iff₀ hc0).mpr (by linarith)
  have hg1 : 1 / c < 1 := (div_lt_one hc0).mpr hc
  simpa only [one_div_one_div] using verified_low_range_discrepancy hg hg1

end
end RivatSargos2001

namespace RivatSargos2001

/-- The official prime-value formula, including the search cutoff, throughout
    the closed upper endpoint c = 10/9 and all smaller c > 1. -/
theorem frozen_low_range :
    (letI := Classical.propDecidable;
     ∀ c : ℝ, 1 < c → c ≤ (10 : ℝ) / 9 → ∀ ε : ℝ, 0 < ε →
       ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
         |((((Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧
            ∃ n ∈ Finset.Icc 2 ⌊x⌋₊, ⌊(n : ℝ)^c⌋₊ = p)).card : ℝ)) -
             x^(1/c)/Real.log x| ≤ ε*(x^(1/c)/Real.log x)) := by
  classical
  intro c hc hc' ε hε
  obtain ⟨X₀, hX₀, h⟩ := verified_low_range_count hc hc' ε hε
  refine ⟨X₀, hX₀, ?_⟩
  intro x hx
  rw [frozen_eq_primeValues c x]
  exact h x hx

/-- To prove the full frozen formula it suffices to bound the signed von Mangoldt
    sawtooth sum strictly between 2426/2817 and 9/10. -/
theorem frozen_of_remaining_range
    (h : ∀ γ : ℝ, 2426/2817 < γ → γ < 9/10 → MangoldtSawEstimate γ) :
    (letI := Classical.propDecidable;
     ∀ c : ℝ, 1 < c → c < (2817 : ℝ) / 2426 → ∀ ε : ℝ, 0 < ε →
       ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
         |((((Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧
            ∃ n ∈ Finset.Icc 2 ⌊x⌋₊, ⌊(n : ℝ)^c⌋₊ = p)).card : ℝ)) -
             x^(1/c)/Real.log x| ≤ ε*(x^(1/c)/Real.log x)) :=
  frozen_of_mangoldt_saw (mangoldt_full_range_of_remaining h)


/-- Uniform cancellation over one frequency block on a truncated dyadic interval. -/
def mangoldtBlockCancellation (γ : ℝ) : Prop :=
  ∃ κ A : ℝ, 0 < κ ∧ 0 ≤ A ∧ ∃ N : ℕ, ∀ X ≥ N, ∀ r ∈ Finset.Ioc (X/2) X, ∀ j : ℕ,
    ((2^j : ℕ) : ℝ) ≤ ((X:ℝ)+1)^(1-γ+κ) →
      ∑ h ∈ Finset.Ico ((2:ℕ)^j) (2*2^j), ‖weightedMode (Finset.Ioc (X/2) r)
        ArithmeticFunction.vonMangoldt (fun n => (n:ℝ)^γ) h‖ ≤ A*((X:ℝ)+1)^(1-κ)

/-- The sole input here is the exponential estimate for von Mangoldt on the
    remaining open range. All Fourier and prime-counting steps are included. -/
theorem frozen_of_block_cancellation
    (h : ∀ γ : ℝ, 2426/2817 < γ → γ < 9/10 → mangoldtBlockCancellation γ) :
    (letI := Classical.propDecidable;
     ∀ c : ℝ, 1 < c → c < (2817 : ℝ) / 2426 → ∀ ε : ℝ, 0 < ε →
       ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
         |((((Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧
            ∃ n ∈ Finset.Icc 2 ⌊x⌋₊, ⌊(n : ℝ)^c⌋₊ = p)).card : ℝ)) -
             x^(1/c)/Real.log x| ≤ ε*(x^(1/c)/Real.log x)) := by
  apply frozen_of_remaining_range
  intro γ hlow hhigh
  obtain ⟨κ,A,hκ,hA,N,hN⟩ := h γ hlow hhigh
  exact mangoldt_saw_of_uniform_unshifted (by linarith) (by linarith) hκ hA hN

end RivatSargos2001
