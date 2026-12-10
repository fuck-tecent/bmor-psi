import Conjectures.Cuts.Refuted0433ff96e50a765e89f3b86
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.Ford
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordUpperRectangle

namespace Conjectures.Goldbach.Ford.UpperWeight

open Filter Finset Real MeasureTheory

private theorem window_le_subset_support {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    windowLength (∏ p ∈ S, p) ≤ volume.real (Erdos859Verification.primeSubsetSumSupport S (log 2)) := by
  let K := Erdos859Verification.primeSubsetSumSupport S (log 2)
  let shift := fun u : ℝ ↦ log 2 + u
  have hf : volume (shift ⁻¹' K) = volume K := measure_preimage_add _ _ _
  have hsub : divisorWindows (∏ p ∈ S, p) ⊆ shift ⁻¹' K := by
    intro u hu
    obtain ⟨d, hd, hu⟩ := Set.mem_iUnion₂.mp hu
    have hprod := Nat.primeFactors_prod hS
    have hsquare : Squarefree (∏ p ∈ S, p) := by
      have h := Nat.squarefree_prod_primeFactors (∏ p ∈ S, p)
      rwa [hprod] at h
    have hdd := Nat.dvd_of_mem_divisors hd
    have hdS : d.primeFactors ⊆ S := hprod ▸ Nat.primeFactors_mono hdd hsquare.ne_zero
    have hlog : (∑ p ∈ d.primeFactors, log (p : ℝ)) = log (d : ℝ) := by
      rw [← log_prod (fun p hp ↦ by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
      have h := congrArg (fun k : ℕ ↦ (k : ℝ))
        (Nat.prod_primeFactors_of_squarefree (hsquare.squarefree_of_dvd hdd))
      simp only [Nat.cast_prod] at h
      rw [h]
    apply Erdos859Verification.mem_primeSubsetSumSupport.mpr
    refine ⟨d.primeFactors, hdS, ?_⟩
    rw [hlog]
    change log (d : ℝ) - log 2 ≤ u ∧ u < log (d : ℝ) at hu
    change log (d : ℝ) ≤ log 2 + u ∧ log 2 + u ≤ log (d : ℝ) + log 2
    constructor <;> linarith [hu.1, hu.2]
  have hcompact := Erdos859Verification.isCompact_primeSubsetSumSupport S (log 2)
  have hfin : volume (shift ⁻¹' K) ≠ ⊤ := hf ▸ hcompact.measure_ne_top
  change volume.real _ ≤ _
  exact (measureReal_mono hsub hfin).trans_eq (congrArg ENNReal.toReal hf)

noncomputable def squarefreeWindowSum (P : Finset ℕ) : ℝ :=
  ∑ S ∈ P.powerset, windowLength (∏ q ∈ S, q) / (∏ q ∈ S, q : ℕ)

theorem squarefreeWindowSum_le_support {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) :
    squarefreeWindowSum P ≤ Erdos859Verification.insertionWeightedSum P
      Erdos859Verification.fordPrimeOdds (fun S ↦ volume.real
        (Erdos859Verification.primeSubsetSumSupport S (log 2))) := by
  unfold squarefreeWindowSum Erdos859Verification.insertionWeightedSum
  apply sum_le_sum
  intro S hS
  have hprime : ∀ q ∈ S, q.Prime := fun _ hq ↦ hP _ ((mem_powerset.mp hS) hq)
  have hw : (∏ q ∈ S, (q : ℝ)⁻¹) ≤ ∏ q ∈ S, Erdos859Verification.fordPrimeOdds q := by
    apply prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
    intro q hq
    rw [Erdos859Verification.fordPrimeOdds_eq (hprime _ hq), ← one_div]
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast (hprime _ hq).two_le
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have h := mul_le_mul hw (window_le_subset_support hprime) measureReal_nonneg
    (prod_nonneg (fun q _ ↦ Erdos859Verification.fordPrimeOdds_nonneg q))
  simpa only [Nat.cast_prod, prod_inv_distrib, div_eq_mul_inv, mul_comm] using h

def primeSupportEstimate (r C : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ (P : Finset ℕ) (d : ℝ), (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≤ N) →
    0 ≤ d → Erdos859Verification.insertionWeightedSum P Erdos859Verification.fordPrimeOdds
        (fun S ↦ volume.real (Erdos859Verification.primeSubsetSumSupport S d)) ≤
      2*d+C*(d+Erdos859Verification.fordPrimeCoordinateConstant) * (log (N : ℝ)) ^
        Erdos859Verification.fordUpperExponent / (log (log (N : ℝ))) ^ r

theorem five_fourths_primeSupportEstimate :
    primeSupportEstimate (5/4) Erdos859Verification.fordSupportTotalConstant :=
  Erdos859Verification.ford_prime_support_total_logarithmic


theorem window_sum_bound_of_estimate {r C : ℝ} (hr : 0 ≤ r) (hC : 0 < C)
    (hest : primeSupportEstimate r C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ in atTop,
      squarefreeWindowSum (primesUpTo (2*t)) / (log (2*t))^2 ≤
        K / ((log t)^fordExponent * (log (log t))^r) := by
  let e := Erdos859Verification.fordUpperExponent
  let B := C * (log 2 + Erdos859Verification.fordPrimeCoordinateConstant)
  let K := 2*log 2 + B
  have he : 0 < e := Erdos859Verification.fordUpperExponent_pos
  have hg : 0 < fordExponent := by
    rw [← show Erdos859Verification.fordDecayExponent = fordExponent from
      Erdos859Verification.fordDecayExponent_eq]
    exact Erdos859Verification.fordDecayExponent_pos
  have heq : e + fordExponent = 2 := by
    dsimp [e, fordExponent]
    rw [Erdos859Verification.fordUpperExponent_eq]
    ring
  have hl2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hB : 0 < B := mul_pos hC (add_pos hl2 Erdos859Verification.fordPrimeCoordinateConstant_pos)
  have hK : 0 < K := by dsimp [K]; linarith
  refine ⟨K, hK, ?_⟩
  have htend : Tendsto (fun t : ℝ ↦ ⌊2*t⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  have hsmall := ((isLittleO_log_rpow_rpow_atTop r he).comp_tendsto tendsto_log_atTop).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [htend.eventually hest, hsmall, tendsto_log_atTop.eventually_gt_atTop 1,
    eventually_ge_atTop (2:ℝ)] with t hN hsmall hlog ht
  let L := log (2*t)
  let l := log (log t)
  let N := ⌊2*t⌋₊
  have ht0 : 0 < t := by linarith
  have hl : 0 < l := log_pos hlog
  have htN : t ≤ (N : ℝ) := by
    have h := Nat.div_two_lt_floor (show 1 ≤ 2*t by linarith)
    dsimp [N]
    linarith
  have hNt : (N : ℝ) ≤ 2*t := Nat.floor_le (by linarith)
  have hNlog : log t ≤ log (N : ℝ) := log_le_log ht0 htN
  have hNL : log (N : ℝ) ≤ L := log_le_log (ht0.trans_le htN) hNt
  have hL : 0 < L := by linarith
  have hlN : l ≤ log (log (N : ℝ)) := log_le_log (by linarith) hNlog
  have hle : (log t)^e ≤ L^e := rpow_le_rpow (by linarith) (hNlog.trans hNL) he.le
  have hsmall' : l^r ≤ L^e := by
    have h : |l^r| ≤ 1 * |(log t)^e| := hsmall
    rw [abs_of_pos (rpow_pos_of_pos hl _), abs_of_pos (rpow_pos_of_pos (by linarith) _), one_mul] at h
    exact h.trans hle
  have hLP := rpow_pos_of_pos hl r
  have hratio : 1 ≤ L^e / l^r := (le_div_iff₀ hLP).mpr (by simpa using hsmall')
  have hdec : (log (N : ℝ))^e / (log (log (N : ℝ)))^r ≤ L^e/l^r :=
    div_le_div₀ (rpow_nonneg (by linarith) _) (rpow_le_rpow (by linarith) hNL he.le) hLP
      (rpow_le_rpow hl.le hlN hr)
  have hP : ∀ p ∈ primesUpTo (2*t), p.Prime := fun _ hp ↦ (mem_filter.mp hp).2
  have hPN : ∀ p ∈ primesUpTo (2*t), p ≤ N := fun _ hp ↦ (mem_Ioc.mp (mem_filter.mp hp).1).2
  have H := (squarefreeWindowSum_le_support hP).trans (hN _ (log 2) hP hPN hl2.le)
  change squarefreeWindowSum (primesUpTo (2*t)) ≤ 2*log 2+B * (log (N : ℝ))^e /
    (log (log (N : ℝ)))^r at H
  rw [mul_div_assoc] at H
  have hinv : L^e * L^fordExponent = L^2 := by
    rw [← rpow_add hL, heq]
    norm_num
  calc
    _ ≤ (K * (L^e / l^r)) / L^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply H.trans
      dsimp [K]
      nlinarith [mul_le_mul_of_nonneg_left hdec hB.le,
        mul_le_mul_of_nonneg_left hratio (show 0 ≤ 2*log 2 by positivity)]
    _ = K / (L^fordExponent * l^r) := by
      have hp := rpow_pos_of_pos hL fordExponent
      field_simp
      linear_combination hinv
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left hK.le (mul_pos (rpow_pos_of_pos (by linarith) _) hLP)
      exact mul_le_mul_of_nonneg_right
        (rpow_le_rpow (by linarith) (hNlog.trans hNL) hg.le) hLP.le

theorem sharp_window_sum_bound {C : ℝ} (hC : 0 < C) (hest : primeSupportEstimate (3/2) C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ in atTop,
      squarefreeWindowSum (primesUpTo (2*t)) / (log (2*t))^2 ≤ K / logWeight t :=
  window_sum_bound_of_estimate (by norm_num) hC hest

theorem five_fourths_window_sum_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ in atTop,
      squarefreeWindowSum (primesUpTo (2*t)) / (log (2*t))^2 ≤
        K / ((log t)^fordExponent * (log (log t))^(5/4 : ℝ)) :=
  window_sum_bound_of_estimate (by norm_num) Erdos859Verification.fordSupportTotalConstant_pos
    five_fourths_primeSupportEstimate

theorem squarefree_rectangle_of_primeSupportEstimate
    (h : ∃ C : ℝ, 0 < C ∧ primeSupportEstimate (3/2) C) : SquarefreeRectEstimate := by
  obtain ⟨C, hC, hest⟩ := h
  obtain ⟨K, hK, hmass⟩ := sharp_window_sum_bound hC hest
  obtain ⟨T, hT⟩ := eventually_atTop.mp hmass
  exact squarefree_rectangle_of_normalized_mass ⟨K, T, hK, hT⟩

end Conjectures.Goldbach.Ford.UpperWeight
