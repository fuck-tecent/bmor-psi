import Mathlib
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle010

section
namespace SmoothPred

noncomputable section

open scoped BigOperators Classical

private def primeReciprocalSum (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹

private theorem sqrt_le_cut {Y : ℕ} {η : ℝ} (hY : 1 ≤ (Y : ℝ)) (hη : η < 1 / 4) :
    Real.sqrt (Y : ℝ) ≤ cut Y η := by
  rw [Real.sqrt_eq_rpow, cut]
  exact Real.rpow_le_rpow_of_exponent_le hY (by linarith)

private theorem interior_eq_sdiff {Y : ℕ} {η : ℝ} (hY : 1 ≤ (Y : ℝ)) (hη : 0 ≤ η) :
    interior Y η = Nat.primesLE ⌊cut Y η⌋₊ \ Nat.primesLE ⌊Real.sqrt (Y : ℝ)⌋₊ := by
  have hY0 : 0 ≤ (Y : ℝ) := Nat.cast_nonneg _
  have hCut0 : 0 ≤ cut Y η := Real.rpow_nonneg hY0 _
  have hCutY : cut Y η ≤ (Y : ℝ) := Real.rpow_le_self_of_one_le hY (by linarith)
  ext q
  simp only [interior, Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesLE]
  have hLower : ¬ q ≤ ⌊Real.sqrt (Y : ℝ)⌋₊ ↔ Y < q ^ (2 : ℕ) := by
    rw [Nat.le_floor_iff (Real.sqrt_nonneg _), not_le, Real.sqrt_lt hY0 (Nat.cast_nonneg q)]
    norm_cast
  rw [Nat.le_floor_iff hCut0]
  constructor
  · rintro ⟨⟨_, hprime⟩, hsq, hq⟩
    exact ⟨⟨hq, hprime⟩, fun hmem => (hLower.mpr hsq) hmem.1⟩
  · rintro ⟨⟨hq, hprime⟩, hnot⟩
    have hqY : q ≤ Y := by exact_mod_cast hq.trans hCutY
    exact ⟨⟨hqY, hprime⟩, hLower.mp (fun hlo => hnot ⟨hlo, hprime⟩), hq⟩

private theorem ci_eq_sub {Y : ℕ} {η : ℝ} (hY : 1 ≤ (Y : ℝ))
    (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    CI Y η = primeReciprocalSum (cut Y η) - primeReciprocalSum (Real.sqrt (Y : ℝ)) := by
  have hsubset : Nat.primesLE ⌊Real.sqrt (Y : ℝ)⌋₊ ⊆ Nat.primesLE ⌊cut Y η⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono (sqrt_le_cut hY hη.2))
  unfold CI primeReciprocalSum
  rw [interior_eq_sdiff hY hη.1.le, Finset.sum_sdiff_eq_sub hsubset]

private theorem log_difference_bound {Y : ℕ} {η : ℝ} (hY : 1 < (Y : ℝ))
    (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    |Real.log 2 - (Real.log (Real.log (cut Y η)) -
      Real.log (Real.log (Real.sqrt (Y : ℝ))))| ≤ 2 * η := by
  have hFactor : 0 < 1 - η := by linarith [hη.2]
  have hLogY : 0 < Real.log (Y : ℝ) := Real.log_pos hY
  have hIdentity : Real.log 2 - (Real.log (Real.log (cut Y η)) -
      Real.log (Real.log (Real.sqrt (Y : ℝ)))) = -Real.log (1 - η) := by
    rw [cut, Real.sqrt_eq_rpow, Real.log_rpow (by linarith : 0 < (Y : ℝ)),
      Real.log_rpow (by linarith : 0 < (Y : ℝ)), Real.log_mul hFactor.ne' hLogY.ne',
      Real.log_mul (by norm_num : (1 / 2 : ℝ) ≠ 0) hLogY.ne',
      show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  have hInv : 1 ≤ (1 - η)⁻¹ := (one_le_inv₀ hFactor).2 (by linarith [hη.1])
  have hInvBound : (1 - η)⁻¹ ≤ 1 + 2 * η := by
    have hprod : 0 ≤ η * (1 - 2 * η) :=
      mul_nonneg hη.1.le (by linarith [hη.2])
    rw [← one_div]
    apply (div_le_iff₀ hFactor).2
    nlinarith only [hprod]
  rw [hIdentity, ← Real.log_inv, abs_of_nonneg (Real.log_nonneg hInv)]
  exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hFactor)).trans (by linarith)

theorem centering_of_mertens
    (h : ∃ M C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - (Real.log (Real.log x) + M)| ≤ C / Real.log x) :
    LinearError (fun η Y => |Real.log 2 - CI Y η| * logMass Y) := by
  obtain ⟨M, C, hC, hM⟩ := h
  have hLogFour : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨2 * Real.log 4, by positivity, ?_⟩
  intro η hη δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (max (4 : ℝ) (Real.exp (2 * C * Real.log 4 / δ) ^ (2 : ℕ)))
  refine ⟨N, ?_⟩
  intro Y hY
  have hYBound : max (4 : ℝ) (Real.exp (2 * C * Real.log 4 / δ) ^ (2 : ℕ)) ≤
      (Y : ℝ) := hN.le.trans (by exact_mod_cast hY)
  have hYFour : (4 : ℝ) ≤ Y := (le_max_left _ _).trans hYBound
  have hYOne : 1 < (Y : ℝ) := by linarith
  let L := Real.sqrt (Y : ℝ)
  let U := cut Y η
  have hL : 2 ≤ L := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hYFour)
  have hLU : L ≤ U := sqrt_le_cut hYOne.le hη.2
  have hLogL : 0 < Real.log L := Real.log_pos (by linarith)
  have hLogLU : Real.log L ≤ Real.log U := Real.log_le_log (by linarith) hLU
  have hLerr : |primeReciprocalSum L - (Real.log (Real.log L) + M)| ≤ C / Real.log L :=
    hM L hL
  have hUerr : |primeReciprocalSum U - (Real.log (Real.log U) + M)| ≤ C / Real.log L :=
    (hM U (hL.trans hLU)).trans (div_le_div_of_nonneg_left hC.le hLogL hLogLU)
  have hMain : |Real.log 2 - (Real.log (Real.log U) - Real.log (Real.log L))| ≤ 2 * η :=
    log_difference_bound hYOne hη
  have hCenter : |Real.log 2 - CI Y η| ≤ 2 * η + 2 * C / Real.log L := by
    have hCI : CI Y η = primeReciprocalSum U - primeReciprocalSum L := ci_eq_sub hYOne.le hη
    have hCombine : 2 * C / Real.log L = C / Real.log L + C / Real.log L := by ring
    rw [hCI, hCombine, abs_le]
    rw [abs_le] at hLerr hUerr hMain
    constructor
    · linarith only [hLerr.1, hUerr.2, hMain.1]
    · linarith only [hLerr.2, hUerr.1, hMain.2]
  have hExp : Real.exp (2 * C * Real.log 4 / δ) ≤ L :=
    Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hYBound)
  have hLogBound : 2 * C * Real.log 4 / δ ≤ Real.log L :=
    (Real.le_log_iff_exp_le (by linarith : 0 < L)).2 hExp
  have hScaled : (2 * C / Real.log L) * Real.log 4 ≤ δ := by
    calc
      (2 * C / Real.log L) * Real.log 4 = (2 * C * Real.log 4) / Real.log L := by ring
      _ ≤ δ := (div_le_iff₀ hLogL).2 (by
        rw [mul_comm δ]
        exact (div_le_iff₀ hδ).1 hLogBound)
  calc
    |Real.log 2 - CI Y η| * logMass Y ≤ |Real.log 2 - CI Y η| * (Real.log 4 * (Y : ℝ)) :=
      mul_le_mul_of_nonneg_left (logMass_le Y) (abs_nonneg _)
    _ ≤ (2 * η + 2 * C / Real.log L) * (Real.log 4 * (Y : ℝ)) :=
      mul_le_mul_of_nonneg_right hCenter (mul_nonneg hLogFour.le (Nat.cast_nonneg Y))
    _ = (2 * Real.log 4 * η + (2 * C / Real.log L) * Real.log 4) * (Y : ℝ) := by ring
    _ ≤ (2 * Real.log 4 * η + δ) * (Y : ℝ) :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl hScaled) (Nat.cast_nonneg Y)

end

end SmoothPred

end


section
namespace SmoothPred

theorem centering : LinearError (fun η Y => |Real.log 2 - CI Y η| * logMass Y) :=
  centering_of_mertens Mertens.mertensEstimate

theorem center_factor_bounded (η : ℝ)  :
    ∃ B : ℝ, 0 < B ∧ ∀ Y : ℕ, 4 ≤ Y → 1 + |CI Y η| ≤ B := by
  obtain ⟨M, C, hC, h⟩ := Mertens.mertensEstimate
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 + Real.log 2 + 2 * (C / Real.log 2), by positivity, ?_⟩
  intro Y hY
  have h4 : (4 : ℝ) ≤ Y := by exact_mod_cast hY
  have hy : 1 < (Y : ℝ) := by linarith
  have hl : 2 ≤ Real.sqrt (Y : ℝ) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsub : Nat.primesLE ⌊Real.sqrt (Y : ℝ)⌋₊ ⊆ Nat.primesLE Y := by
    apply Nat.primesLE_mono
    have hsq : Real.sqrt (Y : ℝ) ≤ (Y : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_self_of_one_le hy.le (by norm_num)
    simpa only [Nat.floor_natCast] using Nat.floor_mono hsq
  have hci : CI Y η ≤
      (∑ p ∈ Nat.primesLE Y, (p : ℝ)⁻¹) -
        ∑ p ∈ Nat.primesLE ⌊Real.sqrt (Y : ℝ)⌋₊, (p : ℝ)⁻¹ := by
    rw [← Finset.sum_sdiff_eq_sub hsub]
    unfold CI
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      obtain ⟨hmem, hgt, _⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_sdiff.mpr ⟨hmem, ?_⟩
      intro hbad
      have hqle := (Nat.le_floor_iff (Real.sqrt_nonneg _)).mp (Nat.mem_primesLE.mp hbad).1
      have hlt : Real.sqrt (Y : ℝ) < (q : ℝ) :=
        (Real.sqrt_lt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr (by exact_mod_cast hgt)
      exact hlt.not_ge hqle
    · intro q _ _
      positivity
  have hn : 0 ≤ CI Y η := Finset.sum_nonneg fun p _ => by positivity
  have hu := (abs_le.mp (h Y (by linarith))).2
  rw [Nat.floor_natCast] at hu
  have hv := (abs_le.mp (h _ hl)).1
  have hb := div_le_div_of_nonneg_left hC.le h2
    (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hl)
  have ha := div_le_div_of_nonneg_left hC.le h2
    (Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ Y))
  have hlog : Real.log (Real.log (Real.sqrt (Y : ℝ))) =
      Real.log (Real.log (Y : ℝ)) - Real.log 2 := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (by linarith : 0 < (Y : ℝ)),
      Real.log_mul (by norm_num : (1 / 2 : ℝ) ≠ 0) (Real.log_pos hy).ne',
      one_div, Real.log_inv]
    ring
  rw [abs_of_nonneg hn]
  linarith only [hu, hv, hb, ha, hlog, hci]

end SmoothPred

end


section
namespace SmoothPred

noncomputable section

open scoped BigOperators Classical

def mangoldtSum (Y : ℕ) (η a : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 3 Y,
    (ArithmeticFunction.vonMangoldt n : ℂ) *
      Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I) *
      ((F Y η (n - 1) - CI Y η : ℝ) : ℂ)

private theorem F_le_one {Y n : ℕ} (η : ℝ) (hn : 0 < n) (hY : n ≤ Y) :
    F Y η n ≤ 1 := by
  have hsubset : (interior Y η).filter (fun q => q ∣ n) ⊆ large Y n := by
    intro q hq
    simp only [interior, large, Finset.mem_filter, Nat.mem_primesLE] at hq ⊢
    have hprime : q.Prime := by tauto
    have hdvd : q ∣ n := by tauto
    exact ⟨Nat.mem_primeFactors.mpr ⟨hprime, hdvd, Nat.ne_of_gt hn⟩, by tauto⟩
  have hcard := (Finset.card_le_card hsubset).trans (card_large_le_one hn hY)
  unfold F
  exact_mod_cast hcard

set_option maxHeartbeats 600000 in
theorem norm_E_sub_mangoldt (Y : ℕ) (η a : ℝ) :
    ‖E Y η a - mangoldtSum Y η a‖ ≤
      (1 + |CI Y η|) * (Chebyshev.psi Y - Chebyshev.theta Y) := by
  let w : ℕ → ℂ := fun n =>
    (ArithmeticFunction.vonMangoldt n : ℂ) *
      Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I) *
      ((F Y η (n - 1) - CI Y η : ℝ) : ℂ)
  have hprime : (∑ n ∈ (Finset.Icc 3 Y).filter Nat.Prime, w n) = E Y η a := by
    unfold E primesUpTo
    apply Finset.sum_congr rfl
    intro n hn
    simp only [w, term, ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hn).2]
  have hsplit : mangoldtSum Y η a =
      E Y η a + ∑ n ∈ (Finset.Icc 3 Y).filter (fun n => ¬n.Prime), w n := by
    change (∑ n ∈ Finset.Icc 3 Y, w n) =
      E Y η a + ∑ n ∈ (Finset.Icc 3 Y).filter (fun n => ¬n.Prime), w n
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 3 Y) Nat.Prime w, hprime]
  have hdiff : E Y η a - mangoldtSum Y η a =
      -(∑ n ∈ (Finset.Icc 3 Y).filter (fun n => ¬n.Prime), w n) := by
    rw [hsplit]
    abel
  have hmass : (∑ n ∈ (Finset.Icc 3 Y).filter (fun n => ¬n.Prime),
      ArithmeticFunction.vonMangoldt n) ≤ Chebyshev.psi Y - Chebyshev.theta Y := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      obtain ⟨hn, hnPrime⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnLow, hnHigh⟩ := Finset.mem_Icc.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hnHigh⟩, hnPrime⟩
    · intro n _ _
      exact ArithmeticFunction.vonMangoldt_nonneg
  rw [hdiff, norm_neg]
  calc
    ‖∑ n ∈ (Finset.Icc 3 Y).filter (fun n => ¬n.Prime), w n‖ ≤
        ∑ n ∈ (Finset.Icc 3 Y).filter (fun n => ¬n.Prime), ‖w n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ (Finset.Icc 3 Y).filter (fun n => ¬n.Prime),
          (1 + |CI Y η|) * ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hnLow, hnHigh⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      have hF0 : 0 ≤ F Y η (n - 1) := by
        unfold F
        exact Nat.cast_nonneg _
      have hF1 : F Y η (n - 1) ≤ 1 :=
        F_le_one η (by omega) ((Nat.sub_le n 1).trans hnHigh)
      have hcenter : |F Y η (n - 1) - CI Y η| ≤ 1 + |CI Y η| := by
        calc
          |F Y η (n - 1) - CI Y η| ≤ F Y η (n - 1) + |CI Y η| := by
            simpa only [sub_eq_add_neg, abs_neg, abs_of_nonneg hF0] using
              (abs_add_le (F Y η (n - 1)) (-CI Y η))
          _ ≤ _ := add_le_add hF1 le_rfl
      have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      simp only [w, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hΛ]
      rw [mul_comm (ArithmeticFunction.vonMangoldt n)]
      exact mul_le_mul_of_nonneg_right hcenter hΛ
    _ ≤ (1 + |CI Y η|) * (Chebyshev.psi Y - Chebyshev.theta Y) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hmass (by positivity)

end

end SmoothPred

end


section
namespace SmoothPred

open scoped BigOperators

theorem norm_D_le (Y : ℕ) (η a : ℝ) :
    ‖D Y a‖ ≤ ‖E Y η a‖ + |Real.log 2 - CI Y η| * logMass Y + tailMass Y η := by
  rw [decompose Y η a]
  calc
    ‖-E Y η a + ((Real.log 2 - CI Y η : ℝ) : ℂ) * P Y a - tail Y η a‖ ≤
        ‖-E Y η a + ((Real.log 2 - CI Y η : ℝ) : ℂ) * P Y a‖ + ‖tail Y η a‖ :=
      norm_sub_le _ _
    _ ≤ ‖-E Y η a‖ + ‖((Real.log 2 - CI Y η : ℝ) : ℂ) * P Y a‖ + ‖tail Y η a‖ :=
      by exact add_le_add (norm_add_le _ _) le_rfl
    _ = ‖E Y η a‖ + |Real.log 2 - CI Y η| * ‖P Y a‖ + ‖tail Y η a‖ := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ _ := by
      have hp := mul_le_mul_of_nonneg_left (norm_P_le Y a) (abs_nonneg (Real.log 2 - CI Y η))
      exact add_le_add (add_le_add le_rfl hp) (norm_tail_le Y η a)

theorem reduceToEstimates
    (he : ∀ η ∈ Set.Ioo (0 : ℝ) (1/4), Small (fun Y a => ‖E Y η a‖))
    (hr : LinearError (fun η Y => |Real.log 2 - CI Y η| * logMass Y))
    (ht : LinearError (fun η Y => tailMass Y η)) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ a : ℝ, ‖D (2 * X) a‖ ≤ ε * (X : ℝ) := by
  intro ε hε
  have hsmall : Small (fun Y a => ‖D Y a‖) :=
    combineBudget
      (fun Y a => ‖D Y a‖)
      (fun η Y a => ‖E Y η a‖)
      (fun η Y => |Real.log 2 - CI Y η| * logMass Y)
      (fun η Y => tailMass Y η)
      (fun η _ Y a => norm_D_le Y η a) he hr ht
  obtain ⟨N, hN⟩ := hsmall (ε / 2) (by positivity)
  refine ⟨N, ?_⟩
  intro X hX a
  have hbound : N ≤ 2 * X := by omega
  calc
    ‖D (2 * X) a‖ ≤ (ε / 2) * ((2 * X : ℕ) : ℝ) := hN (2 * X) hbound a
    _ = ε * (X : ℝ) := by push_cast <;> ring

theorem frozen_of_estimates
    (he : ∀ η ∈ Set.Ioo (0 : ℝ) (1/4), Small (fun Y a => ‖E Y η a‖))
    (hr : LinearError (fun η Y => |Real.log 2 - CI Y η| * logMass Y))
    (ht : LinearError (fun η Y => tailMass Y η)) :
    (by
      classical
      exact
        let term : ℕ → ℝ → ℂ := fun p a =>
          (Real.log (p : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * a * (p : ℝ) : ℝ) : ℂ) * Complex.I)
        let primes : ℕ → Finset ℕ := fun X =>
          (Finset.Icc 3 (2 * X)).filter Nat.Prime
        let smooth : ℕ → Finset ℕ := fun X =>
          (primes X).filter (fun p : ℕ =>
            ∀ q ∈ (p - 1).primeFactors, q ^ (2 : ℕ) ≤ 2 * X)
        ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ a : ℝ,
          ‖(∑ p ∈ smooth X, term p a) -
            ((1 - Real.log 2 : ℝ) : ℂ) * (∑ p ∈ primes X, term p a)‖ ≤ ε * (X : ℝ)) := by
  exact reduceToEstimates he hr ht

end SmoothPred

end


section
namespace SmoothPred

noncomputable section

open scoped BigOperators Classical

def evenMultipliers (Y : ℕ) (η : ℝ) : Finset ℕ :=
  (Finset.Icc 1 Y).filter (fun m => Even m ∧ (m : ℝ) < (Y : ℝ) ^ η)

def pairPrimes (Y : ℕ) (η : ℝ) (m : ℕ) : Finset ℕ :=
  (Nat.primesLE ((Y - 1) / m)).filter (fun q => cut Y η < (q : ℝ) ∧ (m * q + 1).Prime)

theorem tailMass_le_pairs (Y : ℕ) (η : ℝ) (hY : 4 ≤ Y) :
    tailMass Y η ≤ ∑ m ∈ evenMultipliers Y η, ((pairPrimes Y η m).card : ℝ) * Real.log Y := by
  let source := (primesUpTo Y).sigma (fun p => tailFactors Y (p - 1) (cut Y η))
  let target := (evenMultipliers Y η).sigma (pairPrimes Y η)
  let toPair (pq : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨(pq.1 - 1) / pq.2, pq.2⟩
  have hyReal : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hcutPos : 0 < cut Y η := Real.rpow_pos_of_pos hyReal _
  have hcutMul : (Y : ℝ) ^ η * cut Y η = (Y : ℝ) := by
    unfold cut
    rw [mul_comm, ← Real.rpow_add hyReal, show 1 - η + η = 1 by ring, Real.rpow_one]
  have hRecover (pq : Σ _ : ℕ, ℕ) (hpq : pq ∈ source) :
      (toPair pq).1 * (toPair pq).2 + 1 = pq.1 := by
    change pq ∈ (primesUpTo Y).sigma (fun p => tailFactors Y (p - 1) (cut Y η)) at hpq
    obtain ⟨hp, hq⟩ := Finset.mem_sigma.mp hpq
    have hpThree := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hqFactor := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have hprod := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hqFactor)
    change (pq.1 - 1) / pq.2 * pq.2 + 1 = pq.1
    omega
  have hcard : source.card ≤ target.card := by
    apply Finset.card_le_card_of_injOn toPair
    · intro pq hpq
      change pq ∈ source at hpq
      have hrec := hRecover pq hpq
      change pq ∈ (primesUpTo Y).sigma (fun p => tailFactors Y (p - 1) (cut Y η)) at hpq
      obtain ⟨hp, hq⟩ := Finset.mem_sigma.mp hpq
      obtain ⟨hpIcc, hpPrime⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpThree, hpY⟩ := Finset.mem_Icc.mp hpIcc
      obtain ⟨hqLarge, hqCut⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqFactor, hqSquare⟩ := Finset.mem_filter.mp hqLarge
      have hqPrime := Nat.prime_of_mem_primeFactors hqFactor
      have hqTwo : pq.2 ≠ 2 := by
        intro heq
        have : Y < 4 := by simpa [heq] using hqSquare
        omega
      let m := (toPair pq).1
      change m * pq.2 + 1 = pq.1 at hrec
      have hprod : m * pq.2 = pq.1 - 1 := by omega
      have hmPos : 0 < m := by
        by_contra! h
        have hmZero : m = 0 := by omega
        rw [hmZero, zero_mul] at hrec
        omega
      have hmDvd : m ∣ pq.1 - 1 := hprod ▸ dvd_mul_right m pq.2
      have hmY : m ≤ Y :=
        (Nat.le_of_dvd (by omega : 0 < pq.1 - 1) hmDvd).trans ((Nat.sub_le _ _).trans hpY)
      have hmEven : Even m := by
        have hEven : Even (pq.1 - 1) := hpPrime.even_sub_one (by omega)
        rw [← hprod] at hEven
        refine even_iff_two_dvd.mpr ((Nat.prime_two.dvd_mul.mp hEven.two_dvd).resolve_right ?_)
        exact fun h => hqTwo (hqPrime.even_iff.mp (even_iff_two_dvd.mpr h))
      have hmBound : (m : ℝ) < (Y : ℝ) ^ η := by
        have hmReal : 0 < (m : ℝ) := by exact_mod_cast hmPos
        have hprodReal : (m : ℝ) * (pq.2 : ℝ) ≤ (Y : ℝ) := by
          exact_mod_cast (show m * pq.2 ≤ Y by omega)
        by_contra! h
        have hle := mul_le_mul_of_nonneg_right h hcutPos.le
        have hlt := mul_lt_mul_of_pos_left hqCut hmReal
        linarith only [hcutMul, hle, hlt, hprodReal]
      have hqBound : pq.2 ≤ (Y - 1) / m := by
        apply (Nat.le_div_iff_mul_le hmPos).mpr
        rw [mul_comm, hprod]
        omega
      change toPair pq ∈ (evenMultipliers Y η).sigma (pairPrimes Y η)
      refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
      · change m ∈ evenMultipliers Y η
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmPos, hmY⟩, hmEven, hmBound⟩
      · change pq.2 ∈ pairPrimes Y η m
        exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hqBound, hqPrime⟩, hqCut, hrec.symm ▸ hpPrime⟩
    · intro a ha b hb hab
      change a ∈ source at ha
      change b ∈ source at hb
      have hp : a.1 = b.1 :=
        (hRecover a ha).symm.trans
          ((congrArg (fun x : Σ _ : ℕ, ℕ => x.1 * x.2 + 1) hab).trans (hRecover b hb))
      have hq : a.2 = b.2 := by
        change (toPair a).2 = (toPair b).2
        exact congrArg (fun x : Σ _ : ℕ, ℕ => x.2) hab
      rcases a with ⟨p, q⟩
      rcases b with ⟨p', q'⟩
      change p = p' at hp
      change q = q' at hq
      subst p'
      subst q'
      rfl
  have hlog : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y by omega))
  have hcardReal : (source.card : ℝ) ≤ (target.card : ℝ) := by exact_mod_cast hcard
  calc
    tailMass Y η ≤ ∑ p ∈ primesUpTo Y,
        ((tailFactors Y (p - 1) (cut Y η)).card : ℝ) * Real.log (Y : ℝ) := by
      unfold tailMass
      apply Finset.sum_le_sum
      intro p hp
      have hpBounds := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hpPos : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hpPos (by exact_mod_cast hpBounds.2))
        (Nat.cast_nonneg _)
    _ ≤ _ := by
      simpa only [source, target, Finset.card_sigma, Nat.cast_sum, Finset.sum_mul] using
        mul_le_mul_of_nonneg_right hcardReal hlog

end

end SmoothPred

end


section
namespace SmoothPred

open Filter

noncomputable def pairMass (η : ℝ) (Y : ℕ) : ℝ :=
  ∑ m ∈ evenMultipliers Y η, ((pairPrimes Y η m).card : ℝ) * Real.log Y

theorem tail_of_pairs (h : LinearError pairMass) :
    LinearError (fun η Y => tailMass Y η) := by
  obtain ⟨C, hc, h⟩ := h
  refine ⟨C, hc, ?_⟩
  intro η hη δ hδ
  obtain ⟨N, hn⟩ := h η hη δ hδ
  refine ⟨max 4 N, ?_⟩
  intro Y hY
  exact (tailMass_le_pairs Y η ((le_max_left _ _).trans hY)).trans
    (hn Y ((le_max_right _ _).trans hY))

theorem small_E_of_mangoldt (η : ℝ) (h : Small (fun Y a => ‖mangoldtSum Y η a‖)) :
    Small (fun Y a => ‖E Y η a‖) := by
  intro ε hε
  obtain ⟨B, hb, hbnd⟩ := center_factor_bounded η
  obtain ⟨N, hn⟩ := h (ε / 2) (by positivity)
  have he := Chebyshev.isLittleO_psi_sub_theta_id.def
    (show 0 < ε / (2 * B) by positivity)
  obtain ⟨R, hr⟩ := eventually_atTop.1 he
  obtain ⟨M, hm⟩ := exists_nat_gt R
  refine ⟨max 4 (max M N), ?_⟩
  intro Y hY a
  have h4 : 4 ≤ Y := by omega
  have hR : R ≤ (Y : ℝ) := hm.le.trans (by exact_mod_cast (show M ≤ Y by omega))
  have hnn := sub_nonneg.mpr (Chebyshev.theta_le_psi (Y : ℝ))
  have hpsi : Chebyshev.psi Y - Chebyshev.theta Y ≤ ε / (2 * B) * (Y : ℝ) := by
    simpa only [Pi.sub_apply, id_eq, Real.norm_eq_abs, abs_of_nonneg hnn,
      abs_of_nonneg (Nat.cast_nonneg Y : 0 ≤ (Y : ℝ))] using hr (Y : ℝ) hR
  calc
    ‖E Y η a‖ ≤ ‖E Y η a - mangoldtSum Y η a‖ + ‖mangoldtSum Y η a‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ (1 + |CI Y η|) * (Chebyshev.psi Y - Chebyshev.theta Y) + (ε / 2) * (Y : ℝ) :=
      by exact add_le_add (norm_E_sub_mangoldt Y η a) (hn Y (by omega) a)
    _ ≤ B * (ε / (2 * B) * (Y : ℝ)) + (ε / 2) * (Y : ℝ) := by
      exact add_le_add (mul_le_mul (hbnd Y h4) hpsi hnn hb.le) le_rfl
    _ = ε * (Y : ℝ) := by field_simp; ring

theorem frozen_of_pair_and_mangoldt
    (hp : LinearError pairMass)
    (hm : ∀ η ∈ Set.Ioo (0 : ℝ) (1 / 4), Small (fun Y a => ‖mangoldtSum Y η a‖)) :
    (by
      classical
      exact
        let term : ℕ → ℝ → ℂ := fun p a =>
          (Real.log (p : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * a * (p : ℝ) : ℝ) : ℂ) * Complex.I)
        let primes : ℕ → Finset ℕ := fun X =>
          (Finset.Icc 3 (2 * X)).filter Nat.Prime
        let smooth : ℕ → Finset ℕ := fun X =>
          (primes X).filter (fun p : ℕ =>
            ∀ q ∈ (p - 1).primeFactors, q ^ (2 : ℕ) ≤ 2 * X)
        ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ a : ℝ,
          ‖(∑ p ∈ smooth X, term p a) -
            ((1 - Real.log 2 : ℝ) : ℂ) * (∑ p ∈ primes X, term p a)‖ ≤ ε * (X : ℝ)) := by
  exact frozen_of_estimates (fun η hη => small_E_of_mangoldt η (hm η hη))
    centering (tail_of_pairs hp)

end SmoothPred

end


section
namespace SmoothPred

def PairSieveBound : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ η ∈ Set.Ioo (0 : ℝ) (1 / 4), ∃ N : ℕ, ∀ Y : ℕ, N ≤ Y →
    ∀ m ∈ evenMultipliers Y η, ((pairPrimes Y η m).card : ℝ) ≤
      (K * Y / (Real.log Y) ^ 2) * (1 / (m.totient : ℝ))

theorem linear_pairMass (hp : PairSieveBound) : LinearError pairMass := by
  obtain ⟨K, hk, h⟩ := hp
  let A := K * Real.exp 1
  have ha : 0 ≤ A := mul_nonneg hk (Real.exp_pos _).le
  refine ⟨A, ha, ?_⟩
  intro η hη δ hδ
  obtain ⟨N, hn⟩ := h η hη
  obtain ⟨R, hr⟩ := exists_nat_gt (Real.exp (A / δ))
  refine ⟨max 2 (max R N), ?_⟩
  intro Y hY
  have hy : (1 : ℝ) < Y := by exact_mod_cast (show 1 < Y by omega)
  have hy0 : (0 : ℝ) < Y := by linarith
  have hl := Real.log_pos hy
  have hlog : A / δ ≤ Real.log Y := by
    apply (Real.le_log_iff_exp_le hy0).2
    exact hr.le.trans (by exact_mod_cast (show R ≤ Y by omega))
  have herr : A / Real.log Y ≤ δ := (div_le_iff₀ hl).2 (by
    rw [mul_comm δ]
    exact (div_le_iff₀ hδ).1 hlog)
  let T := ⌊(Y : ℝ) ^ η⌋₊
  have ht : 1 ≤ T := (Nat.one_le_floor_iff _).2 (Real.one_le_rpow hy.le hη.1.le)
  have hsub : evenMultipliers Y η ⊆ Finset.Icc 1 T := by
    intro m hm
    obtain ⟨hi, _, hm⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, Nat.le_floor hm.le⟩
  have hlt : Real.log T ≤ η * Real.log Y := by
    rw [← Real.log_rpow hy0 η]
    exact Real.log_le_log (by exact_mod_cast (show 0 < T from ht))
      (Nat.floor_le (Real.rpow_nonneg hy0.le η))
  have hphi : (∑ m ∈ evenMultipliers Y η, 1 / (m.totient : ℝ)) ≤
      Real.exp 1 * (1 + η * Real.log Y) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    exact (sum_inv_totient_le T ht).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlt) (Real.exp_pos _).le)
  have hmain : 0 ≤ K * (Y : ℝ) / (Real.log Y) ^ 2 := by positivity
  calc
    pairMass η Y ≤ ∑ m ∈ evenMultipliers Y η,
        (K * Y / (Real.log Y) ^ 2) * (1 / (m.totient : ℝ)) * Real.log Y := by
      exact Finset.sum_le_sum fun m hm =>
        mul_le_mul_of_nonneg_right (hn Y (by omega) m hm) hl.le
    _ = (K * Y / (Real.log Y) ^ 2) *
        (∑ m ∈ evenMultipliers Y η, 1 / (m.totient : ℝ)) * Real.log Y := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (K * Y / (Real.log Y) ^ 2) * (Real.exp 1 * (1 + η * Real.log Y)) * Real.log Y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hphi hmain) hl.le
    _ = (A * η + A / Real.log Y) * Y := by
      unfold A
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add le_rfl herr) hy0.le

end SmoothPred

end


section
namespace SmoothPred

def rootCount (m d : ℕ) [NeZero d] : ℕ :=
  (Finset.univ.filter (fun x : ZMod d => x * ((m : ZMod d) * x + 1) = 0)).card

theorem rootCount_prime (m p : ℕ) [NeZero p] (hp : Nat.Prime p) :
    rootCount m p = if p ∣ m then 1 else 2 := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  by_cases hm : p ∣ m
  · have hm0 : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).2 hm
    have hfilter :
        (Finset.univ.filter (fun x : ZMod p => x * ((m : ZMod p) * x + 1) = 0)) =
          ({0} : Finset (ZMod p)) := by
      ext x
      simp [hm0]
    simp only [rootCount, hfilter, Finset.card_singleton, ite_eq_left hm]
  · have hm0 : (m : ZMod p) ≠ 0 := fun hz => hm ((ZMod.natCast_eq_zero_iff m p).1 hz)
    let y : ZMod p := -((m : ZMod p)⁻¹)
    have hy : (m : ZMod p) * y + 1 = 0 := by
      dsimp only [y]
      rw [mul_neg, mul_inv_cancel₀ hm0, neg_add_cancel]
    have hy0 : y ≠ 0 := by
      intro hz
      rw [hz, mul_zero, zero_add] at hy
      exact one_ne_zero hy
    have hfilter :
        (Finset.univ.filter (fun x : ZMod p => x * ((m : ZMod p) * x + 1) = 0)) =
          insert 0 ({y} : Finset (ZMod p)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, mul_eq_zero]
      constructor
      · rintro (hx | hx)
        · exact Or.inl hx
        · exact Or.inr (mul_left_cancel₀ hm0 (add_right_cancel (hx.trans hy.symm)))
      · rintro (hx | hx)
        · exact Or.inl hx
        · exact Or.inr (hx.symm ▸ hy)
    have hy_notMem : (0 : ZMod p) ∉ ({y} : Finset (ZMod p)) := by
      simpa only [Finset.mem_singleton] using Ne.symm hy0
    rw [rootCount, hfilter, Finset.card_insert_of_notMem hy_notMem,
      Finset.card_singleton, ite_eq_right hm]

theorem rootCount_mul (m a b : ℕ) [NeZero a] [NeZero b] (h : a.Coprime b) :
    rootCount m (a * b) = rootCount m a * rootCount m b := by
  let e := ZMod.chineseRemainder h
  unfold rootCount
  rw [← Finset.card_product]
  apply Finset.card_equiv e.toEquiv
  intro x
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
  calc
    _ ↔ e (x * ((m : ZMod (a * b)) * x + 1)) = 0 := e.map_eq_zero_iff.symm
    _ ↔ _ := by
      simp only [map_mul, map_add, map_natCast, map_one, Prod.eq_iff_fst_eq_snd_eq,
        Prod.fst_mul, Prod.snd_mul, Prod.fst_add, Prod.snd_add, Prod.fst_natCast,
        Prod.snd_natCast, Prod.fst_one, Prod.snd_one, Prod.fst_zero, Prod.snd_zero]
      rfl

theorem rootCount_le (m d : ℕ) [NeZero d] : rootCount m d ≤ d := by
  calc
    rootCount m d ≤ Fintype.card (ZMod d) :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = d := ZMod.card d

end SmoothPred

end


section
namespace SmoothPred
open scoped BigOperators

theorem card_range_zmod_eq {d : ℕ} [NeZero d] (N : ℕ) (r : ZMod d) :
    ((Finset.range N).filter (fun n : ℕ => (n : ZMod d) = r)).card =
      N / d + if r.val < N % d then 1 else 0 := by
  have hd : 0 < d := NeZero.pos d
  have he : (Finset.range N).filter (fun n : ℕ => (n : ZMod d) = r) =
      (Finset.range N).filter (fun n => Nat.ModEq d n r.val) := by
    apply Finset.filter_congr
    intro n hn
    simpa only [ZMod.natCast_zmod_val] using
      (ZMod.natCast_eq_natCast_iff n r.val d)
  rw [he, ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card N hd r.val, Nat.mod_eq_of_lt r.val_lt]


theorem card_range_zmod_mem {d : ℕ} [NeZero d] (N : ℕ) (S : Finset (ZMod d)) :
    ((Finset.range N).filter (fun n : ℕ => (n : ZMod d) ∈ S)).card =
      (N / d) * S.card + (S.filter (fun r => r.val < N % d)).card := by
  classical
  rw [← Finset.sum_card_fiberwise_eq_card_filter (Finset.range N) S
    (fun n : ℕ => (n : ZMod d))]
  simp_rw [card_range_zmod_eq]
  rw [Finset.sum_add_distrib]
  simp [mul_comm]

theorem periodic_count_mul {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hp : Function.Periodic p d) (q : ℕ) :
    Nat.count p (q * d) = q * Nat.count p d := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Nat.count_add']
    have hshift : (fun k => p (k + d)) = p := by
      funext k
      exact hp k
    simp only [hshift, ih]
    ring


theorem periodic_count_div_mod {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hp : Function.Periodic p d) (N : ℕ) :
    Nat.count p N = (N / d) * Nat.count p d + Nat.count p (N % d) := by
  conv_lhs => rw [← Nat.mod_add_div N d]
  rw [Nat.count_add']
  have hshift : (fun k => p (k + d * (N / d))) = p := by
    funext k
    simpa [Nat.mul_comm] using hp.nsmul (N / d) k
  simp only [hshift]
  rw [Nat.mul_comm d, periodic_count_mul hp]
  omega


theorem periodic_count_discrepancy {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hd : 0 < d) (hp : Function.Periodic p d) (N : ℕ) :
    |(Nat.count p N : ℝ) - (N : ℝ) * Nat.count p d / d| ≤ Nat.count p d := by
  have hcount := periodic_count_div_mod hp N
  have hrem := Nat.count_monotone p (Nat.mod_lt N hd).le
  have hdiv := Nat.mod_add_div N d
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hremR : (Nat.count p (N % d) : ℝ) ≤ Nat.count p d := by exact_mod_cast hrem
  have hmodR : ((N % d : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt N hd).le
  have hdivR : ((N % d : ℕ) : ℝ) + (d : ℝ) * (N / d : ℕ) = N := by exact_mod_cast hdiv
  have hcountR : (Nat.count p N : ℝ) =
      (N / d : ℕ) * (Nat.count p d : ℝ) + Nat.count p (N % d) := by exact_mod_cast hcount
  have hnonneg : (0 : ℝ) ≤ Nat.count p d := by positivity
  have hterm0 : 0 ≤ ((N % d : ℕ) : ℝ) * Nat.count p d / d := by positivity
  have hterm : ((N % d : ℕ) : ℝ) * Nat.count p d / d ≤ Nat.count p d := by
    apply (div_le_iff₀ hdR).2
    nlinarith [mul_le_mul_of_nonneg_right hmodR hnonneg]
  have heq : (Nat.count p N : ℝ) - (N : ℝ) * Nat.count p d / d =
      Nat.count p (N % d) - ((N % d : ℕ) : ℝ) * Nat.count p d / d := by
    rw [hcountR, ← hdivR]
    field_simp
    ring
  rw [heq, abs_le]
  constructor <;> linarith [show (0 : ℝ) ≤ Nat.count p (N % d) by positivity]


theorem periodic_count_shift_period {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hp : Function.Periodic p d) (a : ℕ) :
    Nat.count (fun n => p (a + n)) d = Nat.count p d := by
  have h₁ := Nat.count_add p a d
  have h₂ := Nat.count_add' p a d
  have hshift : (fun n => p (n + d)) = p := funext hp
  simp only [hshift] at h₂
  omega


theorem filter_Ico_card_eq_count_shift (p : ℕ → Prop) [DecidablePred p]
    (a N : ℕ) :
    ((Finset.Ico a (a + N)).filter p).card =
      Nat.count (fun n => p (a + n)) N := by
  rw [Nat.count_eq_card_filter_range, ← Nat.Ico_zero_eq_range]
  have hmap := Finset.map_add_left_Ico 0 N a
  rw [Nat.add_zero] at hmap
  rw [← hmap, Finset.filter_map, Finset.card_map]
  rfl


theorem periodic_Ico_count_discrepancy {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hd : 0 < d) (hp : Function.Periodic p d) (a N : ℕ) :
    |(((Finset.Ico a (a + N)).filter p).card : ℝ) -
      (N : ℝ) * Nat.count p d / d| ≤ Nat.count p d := by
  have hshift : Function.Periodic (fun n => p (a + n)) d := by
    intro n
    simpa only [Nat.add_assoc] using hp (a + n)
  have h := periodic_count_discrepancy hd hshift N
  rw [periodic_count_shift_period hp a] at h
  simpa only [filter_Ico_card_eq_count_shift] using h


theorem zmod_predicate_period_count (d : ℕ) [NeZero d]
    (P : ZMod d → Prop) [DecidablePred P] :
    Nat.count (fun n : ℕ => P (n : ZMod d)) d =
      (Finset.univ.filter P).card := by
  classical
  simpa [Nat.count_eq_card_filter_range, Nat.div_self (NeZero.pos d)] using
    (card_range_zmod_mem d (Finset.univ.filter P))


theorem zmod_predicate_Ico_discrepancy (d : ℕ) [NeZero d]
    (P : ZMod d → Prop) [DecidablePred P] (a N : ℕ) :
    |(((Finset.Ico a (a + N)).filter (fun n : ℕ => P (n : ZMod d))).card : ℝ) -
      (N : ℝ) * (Finset.univ.filter P).card / d| ≤ (Finset.univ.filter P).card := by
  have hp : Function.Periodic (fun n : ℕ => P (n : ZMod d)) d := by
    intro n
    simp
  have h := periodic_Ico_count_discrepancy (NeZero.pos d) hp a N
  simpa only [zmod_predicate_period_count d P] using h


theorem sieve_count_discrepancy (m N d : ℕ) [NeZero d] :
    |(((Finset.Icc 1 N).filter (fun n => d ∣ n * (m * n + 1))).card : ℝ) -
      (N : ℝ) * rootCount m d / d| ≤ (rootCount m d : ℝ) := by
  let P : ZMod d → Prop := fun x => x * ((m : ZMod d) * x + 1) = 0
  let _ : DecidablePred P := fun x => inferInstanceAs (Decidable (x * ((m : ZMod d) * x + 1) = 0))
  have hI : Finset.Icc 1 N = Finset.Ico 1 (1 + N) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have he : (Finset.Icc 1 N).filter (fun n => d ∣ n * (m * n + 1)) =
      (Finset.Ico 1 (1 + N)).filter (fun n : ℕ => P (n : ZMod d)) := by
    rw [hI]
    apply Finset.filter_congr
    intro n _
    rw [← ZMod.natCast_eq_zero_iff (n * (m * n + 1)) d]
    simp only [P, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [he]
  exact zmod_predicate_Ico_discrepancy d P 1 N

end SmoothPred

end


section
namespace SmoothPred

open scoped BigOperators

noncomputable section

def density (m d : ℕ) : ℝ :=
  if h : d = 0 then 0 else
    let _ : NeZero d := ⟨h⟩
    (rootCount m d : ℝ) / d

theorem density_of_neZero (m d : ℕ) [NeZero d] :
    density m d = (rootCount m d : ℝ) / d := by
  simp [density, NeZero.ne d]

private def selbergTerm (m : ℕ) (w : ℕ → ℝ) (n d : ℕ) : ℝ :=
  if d ∣ n * (m * n + 1) then w d else 0

private def selbergWeight (m z : ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 z, selbergTerm m w n d

private def divisibleCount (m N d : ℕ) : ℝ :=
  ((Finset.Icc 1 N).filter (fun n => d ∣ n * (m * n + 1))).card

private theorem pair_dvd_eq_one {Y m z q d : ℕ} {η : ℝ} (hm : 1 ≤ m)
    (hz : (z : ℝ) ≤ cut Y η) (hq : q ∈ pairPrimes Y η m)
    (hd : d ∈ Finset.Icc 1 z) (hdiv : d ∣ q * (m * q + 1)) : d = 1 := by
  have hpair := Finset.mem_filter.mp hq
  have hqPrime := (Nat.mem_primesLE.mp hpair.1).2
  have hqLower : z < q := by
    exact_mod_cast hz.trans_lt hpair.2.1
  have hqMul : q ≤ m * q := by
    simpa using Nat.mul_le_mul_right q hm
  have hdBounds := Finset.mem_Icc.mp hd
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpz := (Nat.le_of_dvd hdBounds.1 hpd).trans hdBounds.2
  rcases hp.dvd_mul.mp (hpd.trans hdiv) with hpq | hpmq
  · have heq := (hqPrime.eq_one_or_self_of_dvd p hpq).resolve_left hp.ne_one
    omega
  · have heq := (hpair.2.2.eq_one_or_self_of_dvd p hpmq).resolve_left hp.ne_one
    omega

private theorem selbergWeight_eq_one {Y m z q : ℕ} {η : ℝ} {w : ℕ → ℝ}
    (hm : 1 ≤ m) (hz : 1 ≤ z) (hcut : (z : ℝ) ≤ cut Y η)
    (hw : w 1 = 1) (hq : q ∈ pairPrimes Y η m) : selbergWeight m z w q = 1 := by
  rw [selbergWeight, Finset.sum_eq_single 1]
  · simp [selbergTerm, hw]
  · intro d hd hne
    unfold selbergTerm
    exact ite_eq_right (fun hdiv => hne (pair_dvd_eq_one hm hcut hq hd hdiv))
  · intro h
    exact (h (Finset.mem_Icc.mpr ⟨le_rfl, hz⟩)).elim

private theorem pair_card_le_selberg_square (Y : ℕ) (η : ℝ) (m z : ℕ)
    (hm : 1 ≤ m) (hz : 1 ≤ z) (hcut : (z : ℝ) ≤ cut Y η)
    (w : ℕ → ℝ) (hw : w 1 = 1) :
    ((pairPrimes Y η m).card : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 ((Y - 1) / m), selbergWeight m z w n ^ 2 := by
  have hsub : pairPrimes Y η m ⊆ Finset.Icc 1 ((Y - 1) / m) := by
    intro q hq
    have hp := Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1
    exact Finset.mem_Icc.mpr ⟨hp.2.pos, hp.1⟩
  calc
    ((pairPrimes Y η m).card : ℝ) =
        ∑ q ∈ pairPrimes Y η m, selbergWeight m z w q ^ 2 := by
      symm
      calc
        _ = ∑ _q ∈ pairPrimes Y η m, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro q hq
          rw [selbergWeight_eq_one hm hz hcut hw hq, one_pow]
        _ = _ := by simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => sq_nonneg _)

private theorem selberg_term_product_sum (m N d e : ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 N, selbergTerm m w n d * selbergTerm m w n e) =
      w d * w e * divisibleCount m N (d.lcm e) := by
  calc
    _ = ∑ n ∈ Finset.Icc 1 N,
        if d.lcm e ∣ n * (m * n + 1) then w d * w e else 0 := by
      apply Finset.sum_congr rfl
      intro n _
      by_cases hd : d ∣ n * (m * n + 1) <;>
        by_cases he : e ∣ n * (m * n + 1) <;>
        simp [selbergTerm, Nat.lcm_dvd_iff, hd, he]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [divisibleCount, nsmul_eq_mul, mul_comm]

private theorem selberg_square_expand (m N z : ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 N, selbergWeight m z w n ^ 2) =
      ∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z,
        w d * w e * divisibleCount m N (d.lcm e) := by
  calc
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z,
        selbergTerm m w n d * selbergTerm m w n e := by
      simp only [selbergWeight, pow_two, Finset.sum_mul_sum]
    _ = ∑ d ∈ Finset.Icc 1 z, ∑ n ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 z,
        selbergTerm m w n d * selbergTerm m w n e := Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z, ∑ n ∈ Finset.Icc 1 N,
        selbergTerm m w n d * selbergTerm m w n e := by
      exact Finset.sum_congr rfl (fun d _ => Finset.sum_comm)
    _ = _ := by simp only [selberg_term_product_sum]

private theorem selberg_weighted_count_le (m N z d e : ℕ) (w : ℕ → ℝ)
    (hd : d ∈ Finset.Icc 1 z) (he : e ∈ Finset.Icc 1 z)
    (hwd : |w d| ≤ 1) (hwe : |w e| ≤ 1) :
    w d * w e * divisibleCount m N (d.lcm e) ≤
      (N : ℝ) * (w d * w e * density m (d.lcm e)) + (z : ℝ) ^ 2 := by
  obtain ⟨hdPos, hdLe⟩ := Finset.mem_Icc.mp hd
  obtain ⟨hePos, heLe⟩ := Finset.mem_Icc.mp he
  let _ : NeZero (d.lcm e) := NeZero.of_pos (Nat.lcm_pos hdPos hePos)
  have hrootsNat : rootCount m (d.lcm e) ≤ z * z :=
    (rootCount_le m (d.lcm e)).trans
      ((Nat.lcm_le_mul hdPos hePos).trans (Nat.mul_le_mul hdLe heLe))
  have hroots : (rootCount m (d.lcm e) : ℝ) ≤ (z : ℝ) ^ 2 := by
    rw [pow_two]
    exact_mod_cast hrootsNat
  have herror : |divisibleCount m N (d.lcm e) - (N : ℝ) * density m (d.lcm e)| ≤
      (rootCount m (d.lcm e) : ℝ) := by
    rw [density_of_neZero, ← mul_div_assoc]
    exact sieve_count_discrepancy m N (d.lcm e)
  have hprod : |w d * w e| ≤ 1 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hwd hwe (abs_nonneg (w e)) zero_le_one
  let error := divisibleCount m N (d.lcm e) - (N : ℝ) * density m (d.lcm e)
  have hweighted : |(w d * w e) * error| ≤ (z : ℝ) ^ 2 := by
    rw [abs_mul]
    calc
      _ ≤ 1 * (rootCount m (d.lcm e) : ℝ) :=
        mul_le_mul hprod herror (abs_nonneg _) zero_le_one
      _ ≤ _ := by simpa only [one_mul] using hroots
  calc
    _ = (N : ℝ) * (w d * w e * density m (d.lcm e)) + (w d * w e) * error := by
      dsimp only [error]
      ring
    _ ≤ _ := add_le_add le_rfl ((le_abs_self _).trans hweighted)


private theorem selberg_square_upper_bound (m N z : ℕ) (w : ℕ → ℝ)
    (hweights : ∀ d ∈ Finset.Icc 1 z, |w d| ≤ 1) :
    (∑ n ∈ Finset.Icc 1 N, selbergWeight m z w n ^ 2) ≤
        (N : ℝ) *
        (∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z, w d * w e * density m (d.lcm e)) +
        (z : ℝ) ^ 4 := by
  have hcard : (Finset.Icc 1 z).card = z := by
    rw [Nat.card_Icc]
    omega
  have hconstant :
      (∑ _d ∈ Finset.Icc 1 z, ∑ _e ∈ Finset.Icc 1 z, (z : ℝ) ^ 2) =
        (z : ℝ) ^ 4 := by
    simp only [Finset.sum_const, hcard, nsmul_eq_mul]
    ring
  calc
    _ = ∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z,
        w d * w e * divisibleCount m N (d.lcm e) := selberg_square_expand m N z w
    _ ≤ ∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z,
        ((N : ℝ) * (w d * w e * density m (d.lcm e)) + (z : ℝ) ^ 2) := by
      apply Finset.sum_le_sum
      intro d hd
      apply Finset.sum_le_sum
      intro e he
      exact selberg_weighted_count_le m N z d e w hd he (hweights d hd) (hweights e he)
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hconstant]



theorem selberg_survivors_bound (m N P z : ℕ) (hz : 1 ≤ z)
    (w : ℕ → ℝ) (hw : w 1 = 1) (hweights : ∀ d ∈ Finset.Icc 1 z, |w d| ≤ 1)
    (hsupp : ∀ d, ¬ d ∣ P → w d = 0)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hsurv : ∀ n ∈ S, (n * (m * n + 1)).Coprime P) :
    (S.card : ℝ) ≤ (N : ℝ) *
      (∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z, w d * w e * density m (d.lcm e)) +
        (z : ℝ) ^ 4 := by
  have hsum (n : ℕ) (hn : n ∈ S) : selbergWeight m z w n = 1 := by
    rw [selbergWeight, Finset.sum_eq_single 1]
    · simp [selbergTerm, hw]
    · intro d _ hne
      unfold selbergTerm
      split
      · rename_i hdiv
        exact hsupp d (fun hd => hne (Nat.eq_one_of_dvd_coprimes (hsurv n hn) hdiv hd))
      · rfl
    · exact fun h => (h (Finset.mem_Icc.mpr ⟨le_rfl, hz⟩)).elim
  calc
    (S.card : ℝ) = ∑ _n ∈ S, (1:ℝ) := by simp
    _ = ∑ n ∈ S, selbergWeight m z w n ^ 2 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hsum n hn, one_pow]
    _ ≤ ∑ n ∈ Finset.Icc 1 N, selbergWeight m z w n ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := selberg_square_upper_bound m N z w hweights

set_option maxHeartbeats 800000 in
theorem selberg_pair_bound (Y : ℕ) (η : ℝ) (m z : ℕ) (hm : 1 ≤ m) (hz : 1 ≤ z)
    (hcut : (z : ℝ) ≤ cut Y η) (w : ℕ → ℝ) (hw : w 1 = 1)
    (hweights : ∀ d ∈ Finset.Icc 1 z, |w d| ≤ 1) :
    ((pairPrimes Y η m).card : ℝ) ≤
      (((Y - 1) / m : ℕ) : ℝ) *
        (∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z, w d * w e * density m (d.lcm e)) +
        (z : ℝ) ^ 4 := by
  let N := (Y - 1) / m
  change _ ≤ (N : ℝ) *
    (∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z, w d * w e * density m (d.lcm e)) +
    (z : ℝ) ^ 4
  exact (pair_card_le_selberg_square Y η m z hm hz hcut w hw).trans
    (selberg_square_upper_bound m N z w hweights)

end

end SmoothPred

end


section
namespace SmoothPred

open Filter

noncomputable def sieveForm (m z : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z, w d * w e * density m (d.lcm e)

def WeightEstimate : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ η ∈ Set.Ioo (0 : ℝ) (1 / 4), ∃ N : ℕ, ∀ Y : ℕ, N ≤ Y →
    ∀ m ∈ evenMultipliers Y η, ∃ z : ℕ, ∃ w : ℕ → ℝ,
      1 ≤ z ∧ (z : ℝ) ≤ (Y : ℝ) ^ (1 / 8 : ℝ) ∧
      w 1 = 1 ∧ (∀ d ∈ Finset.Icc 1 z, |w d| ≤ 1) ∧
      sieveForm m z w ≤ K * m / ((m.totient : ℝ) * (Real.log Y) ^ 2)

private theorem bound_sieve_error {Y m z : ℕ} {η : ℝ}
    (hy : 1 < (Y : ℝ)) (hη : η < 1 / 4) (hm : m ∈ evenMultipliers Y η)
    (hz : (z : ℝ) ≤ (Y : ℝ) ^ (1 / 8 : ℝ))
    (hl : (Real.log Y) ^ 2 ≤ (Y : ℝ) ^ (1 / 4 : ℝ)) :
    (z : ℝ) ^ 4 ≤ (Y : ℝ) / (Real.log Y) ^ 2 * (1 / (m.totient : ℝ)) := by
  obtain ⟨hi, _, hsmall⟩ := Finset.mem_filter.mp hm
  have hm1 : 0 < m := (Finset.mem_Icc.mp hi).1
  have ht : 0 < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm1
  have ht' : (m.totient : ℝ) ≤ (Y : ℝ) ^ (1 / 4 : ℝ) :=
    (Nat.cast_le.mpr (Nat.totient_le m)).trans
      (hsmall.le.trans (Real.rpow_le_rpow_of_exponent_le hy.le hη.le))
  have hy0 : 0 < (Y : ℝ) := by linarith
  have hlog := Real.log_pos hy
  rw [one_div (m.totient : ℝ), ← div_eq_mul_inv, le_div_iff₀ ht, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((Y : ℝ) ^ (1 / 8 : ℝ)) ^ 4 * ((Y : ℝ) ^ (1 / 4 : ℝ)) *
        ((Y : ℝ) ^ (1 / 4 : ℝ)) :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hz 4) ht'
        ht.le (by positivity)) hl (sq_nonneg _) (by positivity)
    _ = (Y : ℝ) := by
      rw [← Real.rpow_mul_natCast hy0.le, ← Real.rpow_add hy0, ← Real.rpow_add hy0]
      norm_num

set_option maxHeartbeats 500000 in
theorem sieve_to_pairs (h : WeightEstimate) : PairSieveBound := by
  obtain ⟨K, hk, h⟩ := h
  refine ⟨K + 1, by positivity, ?_⟩
  intro η hη
  obtain ⟨N, hn⟩ := h η hη
  obtain ⟨R, hr⟩ := eventually_atTop.1
    ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)).def
      (by norm_num : (0 : ℝ) < 1))
  obtain ⟨M, hm⟩ := exists_nat_gt R
  refine ⟨max 2 (max M N), ?_⟩
  intro Y hY m hmem
  have hy : 1 < (Y : ℝ) := by exact_mod_cast (show 1 < Y by omega)
  have hy0 : 0 < (Y : ℝ) := by linarith
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm1)
  have hl : (Real.log Y) ^ 2 ≤ (Y : ℝ) ^ (1 / 4 : ℝ) := by
    have hr' := hr (Y : ℝ) (hm.le.trans (by exact_mod_cast (show M ≤ Y by omega)))
    simp only [one_mul, Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg (Real.log (Y : ℝ))),
      abs_of_nonneg (Real.rpow_nonneg hy0.le (1 / 4 : ℝ))] at hr'
    exact hr'
  obtain ⟨z, w, hz, hzu, hw, hw', hform⟩ := hn Y (by omega) m hmem
  have hcut : (z : ℝ) ≤ cut Y η :=
    hzu.trans (Real.rpow_le_rpow_of_exponent_le hy.le (by linarith [hη.2]))
  have err := bound_sieve_error hy hη.2 hmem hzu hl
  have hN : (((Y - 1) / m : ℕ) : ℝ) ≤ (Y : ℝ) / m := by
    rw [le_div_iff₀ hm0]
    exact_mod_cast (Nat.div_mul_le_self (Y - 1) m).trans (Nat.sub_le Y 1)
  refine (selberg_pair_bound Y η m z hm1 hz hcut w hw hw').trans ?_
  calc
    _ ≤ (Y : ℝ) / m * (K * m / ((m.totient : ℝ) * (Real.log Y) ^ 2)) +
        (Y : ℝ) / (Real.log Y) ^ 2 * (1 / (m.totient : ℝ)) := by
      exact add_le_add ((mul_le_mul_of_nonneg_left hform (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hN (by positivity))) err
    _ = _ := by
      have ht : 0 < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm1
      have hlog := Real.log_pos hy
      field_simp

theorem frozen_of_weights_and_mangoldt
    (h : WeightEstimate)
    (hm : ∀ η ∈ Set.Ioo (0 : ℝ) (1 / 4), Small (fun Y a => ‖mangoldtSum Y η a‖)) :
    (by
      classical
      exact
        let term : ℕ → ℝ → ℂ := fun p a =>
          (Real.log (p : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * a * (p : ℝ) : ℝ) : ℂ) * Complex.I)
        let primes : ℕ → Finset ℕ := fun X =>
          (Finset.Icc 3 (2 * X)).filter Nat.Prime
        let smooth : ℕ → Finset ℕ := fun X =>
          (primes X).filter (fun p : ℕ =>
            ∀ q ∈ (p - 1).primeFactors, q ^ (2 : ℕ) ≤ 2 * X)
        ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ a : ℝ,
          ‖(∑ p ∈ smooth X, term p a) -
            ((1 - Real.log 2 : ℝ) : ℂ) * (∑ p ∈ primes X, term p a)‖ ≤ ε * (X : ℝ)) := by
  exact frozen_of_pair_and_mangoldt (linear_pairMass (sieve_to_pairs h)) hm

end SmoothPred

end


section
namespace SmoothPred.Sieve

noncomputable section
open Finset

def nu (m : ℕ) : ArithmeticFunction ℝ where
  toFun := density m
  map_zero' := by simp [density]

theorem nu_apply (m d : ℕ) : nu m d = density m d := rfl

theorem nu_isMultiplicative (m : ℕ) : (nu m).IsMultiplicative := by
  constructor
  · change density m 1 = 1
    rw [density_of_neZero]
    have h : rootCount m 1 = 1 := by
      have hf : (univ.filter (fun x : ZMod 1 => x * ((m : ZMod 1) * x + 1) = 0)) = univ := by
        ext x
        exact iff_of_true (mem_filter.mpr ⟨mem_univ _, Subsingleton.elim _ _⟩) (mem_univ _)
      rw [rootCount, hf, card_univ, ZMod.card]
    simp [h]
  · intro a b hab
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    letI : NeZero a := ⟨ha⟩
    letI : NeZero b := ⟨hb⟩
    simp only [nu_apply, density_of_neZero, rootCount_mul m a b hab, Nat.cast_mul,
      mul_div_mul_comm]

theorem nu_prime (u p : ℕ) (hp : p.Prime) :
    nu u p = if p ∣ u then 1 / (p : ℝ) else 2 / (p : ℝ) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  rw [nu_apply, density_of_neZero, rootCount_prime u p hp]
  split_ifs <;> norm_num


theorem nu_prime_pos (u p : ℕ) (hp : p.Prime) :
    0 < nu u p := by
  rw [nu_prime u p hp]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  split_ifs <;> positivity


theorem nu_prime_lt_one (u p : ℕ) (hp : p.Prime)
    (hparity : p = 2 → 2 ∣ u) : nu u p < 1 := by
  rw [nu_prime u p hp]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  split_ifs with h
  · rw [div_lt_one hpR]
    exact_mod_cast hp.one_lt
  · have hp2 : 2 < p := by
      have := hp.two_le
      by_contra hnot
      have heq : p = 2 := by omega
      exact h (heq ▸ hparity heq)
    rw [div_lt_one hpR]
    exact_mod_cast hp2

def denominator (N P z : ℕ) : ℝ :=
  ∑ d ∈ P.divisors, if d ≤ z then
    nu N d *
      ∏ p ∈ d.primeFactors, (1 - nu N p)⁻¹ else 0



theorem smooth_sum_le_euler_product
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hf1 : f 1 = 1)
    (hmul : ∀ {m n}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hsum : ∀ {p : ℕ}, p.Prime → Summable (fun j : ℕ => ‖f (p ^ j)‖))
    (N : ℕ) (s : Finset ℕ) (hs : ∀ n ∈ s, n ∈ N.smoothNumbers) :
    (∑ n ∈ s, f n) ≤ ∏ p ∈ N.primesBelow, ∑' j : ℕ, f (p ^ j) := by
  classical
  obtain ⟨_, hprod⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    hf1 hmul hsum N
  calc
    (∑ n ∈ s, f n) = ∑ n ∈ s.subtype (fun n => n ∈ N.smoothNumbers), f n :=
      (Finset.sum_subtype_of_mem f hs).symm
    _ ≤ ∑' n : N.smoothNumbers, f n :=
      hprod.summable.sum_le_tsum _ (fun n _ => hf n)
    _ = ∏ p ∈ N.primesBelow, ∑' j : ℕ, f (p ^ j) := hprod.tsum_eq

open Finset



theorem prime_log_mass (m : ℕ) (hm : 0 < m) :
    (∑ p ∈ m.primeFactors, Real.log (p:ℝ)) ≤ Real.log m := by
  rw [← Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  rw [← Nat.cast_prod]
  apply Real.log_le_log
  · exact_mod_cast Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  · exact_mod_cast Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)


theorem weighted_harmonic (y : ℕ) (hy : 1 ≤ y) :
    (∑ p ∈ y.primesLE, Real.log (p:ℝ)/(p:ℝ)) ≤ 2*Real.log y := by
  let T := Finset.Ioc 0 y
  have hcnt (p : ℕ) : ((T.filter (p ∣ ·)).card:ℝ) = (y/p:ℕ) := by
    exact_mod_cast Nat.Ioc_filter_dvd_card_eq_div y p
  have hsum : (∑ p ∈ y.primesLE, ((y/p:ℕ):ℝ)*Real.log p) ≤ (y:ℝ)*Real.log y := by
    calc
      _ = ∑ p ∈ y.primesLE, ∑ k ∈ T, if p ∣ k then Real.log p else 0 := by
        refine sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt]
      _ = ∑ k ∈ T, ∑ p ∈ y.primesLE, if p ∣ k then Real.log p else 0 := Finset.sum_comm
      _ ≤ ∑ _k ∈ T, Real.log y := by
        refine sum_le_sum fun k hk => ?_
        obtain ⟨hkpos, hky⟩ := Finset.mem_Ioc.mp hk
        rw [← Finset.sum_filter]
        have heq : (y.primesLE.filter (· ∣ k)) = k.primeFactors := by
          ext p
          simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
          exact ⟨fun h => ⟨h.1.2, h.2, hkpos.ne'⟩, fun h => ⟨⟨(Nat.le_of_dvd hkpos h.2.1).trans hky, h.1⟩, h.2.1⟩⟩
        rw [heq]
        exact (prime_log_mass _ hkpos).trans (Real.log_le_log (by exact_mod_cast hkpos) (by exact_mod_cast hky))
      _ = _ := by simp [T]
  have hyR : (0:ℝ) < y := by exact_mod_cast hy
  apply (le_of_mul_le_mul_left (a := (y:ℝ)) ?_ hyR)
  calc
    _ = ∑ p ∈ y.primesLE, (y:ℝ)*(Real.log p/p) := Finset.mul_sum ..
    _ ≤ ∑ p ∈ y.primesLE, 2*(((y/p:ℕ):ℝ)*Real.log p) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpy,hprime⟩ := Nat.mem_primesLE.mp hp
      have hp0 : (0:ℝ) < p := by exact_mod_cast hprime.pos
      have hd : 1 ≤ y/p := (Nat.le_div_iff_mul_le hprime.pos).mpr (by simpa)
      have hdiv : y ≤ 2*((y/p)*p) := by
        have he := Nat.div_add_mod y p
        have hr := Nat.mod_lt y hprime.pos
        have hpq := Nat.mul_le_mul_right p hd
        rw [Nat.mul_comm p] at he
        omega
      have hr : (y:ℝ) ≤ 2*(((y/p:ℕ):ℝ)*p) := by exact_mod_cast hdiv
      rw [← mul_div_assoc, div_le_iff₀ hp0]
      calc
        _ ≤ (2*(((y/p:ℕ):ℝ)*p))*Real.log p :=
          mul_le_mul_of_nonneg_right hr (Real.log_nonneg (by exact_mod_cast hprime.one_le))
        _ = _ := by ring
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith


theorem powerset_moment (s : Finset ℕ) (g l : ℕ → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∑ t ∈ s.powerset, (∏ i ∈ t, g i)*(∑ i ∈ t, l i)) =
      (∏ i ∈ s, (1+g i)) * (∑ i ∈ s, g i/(1+g i)*l i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hn : 1+g a ≠ 0 := by have := hg a (Finset.mem_insert_self ..); linarith
    have hi := ih (fun p hp => hg p (mem_insert_of_mem hp))
    rw [Finset.sum_powerset_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hexp : (∑ t ∈ s.powerset, (∏ i ∈ insert a t, g i)*(∑ i ∈ insert a t, l i)) =
        g a*l a * (∏ i ∈ s, (1+g i)) +
        g a * (∑ t ∈ s.powerset, (∏ i ∈ t, g i)*(∑ i ∈ t, l i)) := by
      rw [Finset.prod_one_add s, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hat : a ∉ t := fun h => ha ((Finset.mem_powerset.mp ht) h)
      rw [Finset.prod_insert hat, Finset.sum_insert hat]
      ring
    rw [hexp, hi]
    field_simp
    ring

def rho (n p : ℕ) := nu n p

def wgt (n p : ℕ) : ℝ := rho n p * (1-rho n p)⁻¹

theorem rho_bounds (n : ℕ) (hn : 2∣n) (p : ℕ) (hp : p.Prime) :
    0 < rho n p ∧ rho n p < 1 :=
  ⟨nu_prime_pos n p hp, nu_prime_lt_one n p hp (fun _ => hn)⟩

theorem wgt_pos (n : ℕ) (hn : 2∣n) (p : ℕ) (hp : p.Prime) : 0 < wgt n p := by
  have h := rho_bounds n hn p hp
  exact mul_pos h.1 (inv_pos.mpr (by linarith [h.2]))

theorem wgt_ratio (n : ℕ) (hn : 2∣n) (p : ℕ) (hp : p.Prime) :
    wgt n p/(1+wgt n p) = rho n p := by
  have h := (rho_bounds n hn p hp).2
  have hpos := wgt_pos n hn p hp
  unfold wgt at *
  field_simp
  ring


theorem harmonic_product (y : ℕ) :
    Real.log ((y:ℝ)+1) ≤ ∏ p ∈ y.primesLE, (1-(p:ℝ)⁻¹)⁻¹ := by
  let S := Finset.Icc 1 y
  have hsm (k : ℕ) (hk : k ∈ S) : k ∈ (y+1).smoothNumbers :=
    Nat.mem_smoothNumbers_of_lt (Finset.mem_Icc.mp hk).1 (by have := (Finset.mem_Icc.mp hk).2; omega)
  have hsu {p : ℕ} (hp : p.Prime) : Summable (fun j : ℕ => ‖(((p ^ j : ℕ) : ℝ))⁻¹‖) := by
    have hl : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    simp only [Nat.cast_pow, ← inv_pow, norm_pow, Real.norm_eq_abs, abs_of_nonneg
      (by positivity : 0 ≤ (p : ℝ)⁻¹)]
    exact summable_geometric_of_lt_one (by positivity) hl
  have H := smooth_sum_le_euler_product (fun n => (n:ℝ)⁻¹) (fun n => by positivity)
    (by simp) (by intros; simp [mul_comm]) hsu (y+1) S hsm
  simp only [Nat.cast_pow, ← inv_pow] at H
  have hgeo (p : ℕ) (hp : p∈y.primesLE) : (∑' j : ℕ, ((p:ℝ)⁻¹)^j) = (1-(p:ℝ)⁻¹)⁻¹ := by
    apply tsum_geometric_of_lt_one
    · positivity
    · exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt)
  calc
    _ ≤ (harmonic y:ℝ) := by simpa using log_add_one_le_harmonic y
    _ = ∑ k ∈ S, (k:ℝ)⁻¹ := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rfl
    _ ≤ _ := H.trans_eq (Finset.prod_congr rfl hgeo)

def mass (n y : ℕ) : ℝ := ∏ p ∈ y.primesLE, (1+wgt n p)
def index (t : Finset ℕ) : ℕ := ∏ p ∈ t, p
def weight (n : ℕ) (t : Finset ℕ) : ℝ := ∏ p ∈ t, wgt n p

theorem denominator_as_sum (n y z : ℕ) :
    denominator n (primorial y) z =
      ∑ t ∈ y.primesLE.powerset, if index t ≤ z then weight n t else 0 := by
  classical
  let P := primorial y
  have prime (t : Finset ℕ) (ht : t∈y.primesLE.powerset) : ∀ p∈t, p.Prime :=
    fun p hp => Nat.prime_of_mem_primesLE ((Finset.mem_powerset.mp ht) hp)
  have hfac (t : Finset ℕ) (ht : t∈y.primesLE.powerset) :
      (index t).primeFactors=t := Nat.primeFactors_prod (prime t ht)
  have hmap : P.divisors = y.primesLE.powerset.image index := by
    ext d
    constructor
    · intro hd
      have hsq := (squarefree_primorial y).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
      have hmono := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) (primorial_ne_zero y)
      rw [primeFactors_primorial] at hmono
      exact Finset.mem_image.mpr ⟨d.primeFactors, Finset.mem_powerset.mpr hmono, Nat.prod_primeFactors_of_squarefree hsq⟩
    · rintro hd
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hd
      exact Nat.mem_divisors.mpr ⟨Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp ht),primorial_ne_zero y⟩
  unfold denominator
  change (∑ d ∈ P.divisors, _) = _
  rw [hmap, Finset.sum_image (fun a ha b hb hh => (hfac a ha).symm.trans ((congrArg Nat.primeFactors hh).trans (hfac b hb)))]
  refine Finset.sum_congr rfl fun t ht => ?_
  split_ifs
  · rw [hfac t ht, index, (nu_isMultiplicative n).map_prod_of_prime t (prime t ht)]
    exact (Finset.prod_mul_distrib).symm
  · rfl

theorem retained (n y : ℕ) (hn : 2∣n) (hy : 2≤y) :
    mass n y ≤ 2 * denominator n (primorial y) (y^8) := by
  let T := y.primesLE.powerset
  let W := weight n
  let D := denominator n (primorial y) (y^8)
  have wp (t : Finset ℕ) (ht : t ∈ T) : 0 ≤ W t :=
    Finset.prod_nonneg fun p hp => (wgt_pos n hn p (Nat.prime_of_mem_primesLE ((Finset.mem_powerset.mp ht) hp))).le
  have total : (∑ t ∈ T, W t) = mass n y := (Finset.prod_one_add _).symm
  have heavy_point (t : Finset ℕ) (ht : t ∈ T) :
      (if y^8 < index t then W t else 0)*(8*Real.log y) ≤ W t*Real.log (index t) := by
    have hip : 0 < index t := Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primesLE ((Finset.mem_powerset.mp ht) hp)).pos
    split
    · rename_i hl
      apply mul_le_mul_of_nonneg_left _ (wp t ht)
      have hlog := Real.log_le_log (show (0:ℝ) < ((y^8:ℕ):ℝ) by positivity) (show ((y^8:ℕ):ℝ) ≤ index t by exact_mod_cast hl.le)
      simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using hlog
    · rw [zero_mul]
      exact mul_nonneg (wp t ht) (Real.log_nonneg (by exact_mod_cast hip))
  have mean := powerset_moment y.primesLE (wgt n) (fun p => Real.log (p:ℝ))
    (fun p hp => (wgt_pos n hn p (Nat.prime_of_mem_primesLE hp)).le)
  have hsumlog (t : Finset ℕ) (ht : t∈T) :
      Real.log (index t) = ∑ p ∈ t, Real.log (p:ℝ) := by
    unfold index
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp; exact_mod_cast (Nat.prime_of_mem_primesLE ((Finset.mem_powerset.mp ht) hp)).ne_zero
  have bound : (∑ p ∈ y.primesLE, wgt n p/(1+wgt n p)*Real.log p) ≤ 4*Real.log y := by
    calc
      _ ≤ ∑ p ∈ y.primesLE, 2*(Real.log p/p) := by
        refine sum_le_sum fun p hp => ?_
        have hpP := Nat.prime_of_mem_primesLE hp
        have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpP.one_le)
        rw [wgt_ratio n hn p hpP]
        unfold rho
        rw [nu_prime n p hpP]
        split <;> ring_nf <;> first | rfl | nlinarith [mul_nonneg hlog (inv_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ) ≤ _))]
      _ ≤ _ := by rw [←Finset.mul_sum]; linarith [weighted_harmonic y (by omega)]
  have hmass : 0 ≤ mass n y := Finset.prod_nonneg (fun p hp => by
    linarith [wgt_pos n hn p (Nat.prime_of_mem_primesLE hp)])
  have moment : (∑ t ∈ T, W t*Real.log (index t)) ≤ mass n y * (4*Real.log y) := by
    calc
      _ = ∑ t ∈ y.primesLE.powerset, (∏ p ∈ t, wgt n p)*(∑ p ∈ t, Real.log p) :=
        sum_congr rfl (fun t ht => by rw [hsumlog t ht]; rfl)
      _ = _ := mean
      _ ≤ _ := mul_le_mul_of_nonneg_left bound hmass
  have hdiff : (∑ t ∈ T, if y^8 < index t then W t else 0) = mass n y - D := by
    rw [← total, show D = _ from denominator_as_sum n y (y^8), ← Finset.sum_sub_distrib]
    apply sum_congr rfl; intro t _; by_cases h : index t ≤ y^8 <;> simp [h,not_lt.mpr,lt_of_not_ge,W]
  have hh := (sum_le_sum heavy_point).trans moment
  rw [← Finset.sum_mul, hdiff] at hh
  have hl : 0 < Real.log y := Real.log_pos (by exact_mod_cast (show 1<y by omega))
  change mass n y ≤ 2*D
  apply (le_of_mul_le_mul_right (a := Real.log y) ?_ hl)
  linarith only [hh]


end
end SmoothPred.Sieve

end


section
namespace SmoothPred.Optim
noncomputable section
open scoped BigOperators ArithmeticFunction.Moebius
open Finset ArithmeticFunction


theorem sum_multiples_complement (P l : ℕ) (hP : P ≠ 0) (hl : l ∣ P)
    (f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then f (P / d) else 0) =
      ∑ d ∈ (P / l).divisors, f d := by
  calc
    _ = ∑ d ∈ P.divisors, if l ∣ P / d then f d else 0 := by
      rw [← Nat.sum_div_divisors P (fun d => if l ∣ d then f (P / d) else 0)]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hP]
    _ = ∑ d ∈ (P / l).divisors, f d := by
      rw [← Finset.sum_filter]
      congr 1
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd, _⟩, hld⟩
        refine ⟨?_, Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hl)
          (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hl)))⟩
        apply (Nat.dvd_div_iff_mul_dvd hl).2
        rw [Nat.mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hd).1 hld
      · rintro ⟨hd, _⟩
        have hdP : d ∣ P := hd.trans (Nat.div_dvd_of_dvd hl)
        refine ⟨⟨hdP, hP⟩, ?_⟩
        apply (Nat.dvd_div_iff_mul_dvd hdP).2
        rw [Nat.mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hl).1 hd



def upperInverse (P : ℕ) (y : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ x ∈ (P / d).divisorsAntidiagonal, (μ x.1 : ℝ) * y (P / x.2)

theorem sum_upperInverse (P l : ℕ) (hP : P ≠ 0) (hl : l ∣ P)
    (y : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then upperInverse P y d else 0) = y l := by
  let f : ℕ → ℝ := fun n =>
    ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * y (P / x.2)
  have hmob : ∀ n > 0, ∑ d ∈ n.divisors, f d = y (P / n) := by
    apply ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr
    intro n hn
    rfl
  change (∑ d ∈ P.divisors, if l ∣ d then f (P / d) else 0) = y l
  rw [sum_multiples_complement P l hP hl f]
  rw [hmob (P / l) (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hl)
    (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hl)))]
  rw [Nat.div_div_self hl hP]

theorem upperInverse_one (P : ℕ) (hP : P ≠ 0) (y : ℕ → ℝ) :
    upperInverse P y 1 = ∑ d ∈ P.divisors, (μ d : ℝ) * y d := by
  unfold upperInverse
  rw [Nat.div_one, Nat.sum_divisorsAntidiagonal (f := fun d e => (μ d : ℝ) * y (P / e))]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hP]


def normalizer (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ d ∈ s.prodPrimes.divisors, if d ≤ z then s.selbergTerms d else 0

theorem normalizer_pos (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    0 < normalizer s z := by
  apply Finset.sum_pos'
  · intro d hd
    split_ifs
    · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le
    · exact le_rfl
  · refine ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, s.prodPrimes_ne_zero⟩, ?_⟩
    rw [ite_eq_left hz]
    exact s.selbergTerms_pos (one_dvd _)


def optimalDiagonal (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ≤ z then (μ d : ℝ) * s.selbergTerms d / normalizer s z else 0


def optimalWeight (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes then
    upperInverse s.prodPrimes (optimalDiagonal s z) d / s.nu d else 0

theorem optimalWeight_transform (s : BoundingSieve) (z l : ℕ)
    (hl : l ∣ s.prodPrimes) :
    (∑ d ∈ s.prodPrimes.divisors,
      if l ∣ d then s.nu d * optimalWeight s z d else 0) =
      optimalDiagonal s z l := by
  calc
    _ = ∑ d ∈ s.prodPrimes.divisors,
        if l ∣ d then upperInverse s.prodPrimes (optimalDiagonal s z) d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdP := Nat.dvd_of_mem_divisors hd
      rw [optimalWeight, ite_eq_left hdP]
      have hnu := s.nu_ne_zero hdP
      congr 1
      field_simp
    _ = _ := sum_upperInverse _ _ s.prodPrimes_ne_zero hl _

theorem optimalWeight_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    optimalWeight s z 1 = 1 := by
  rw [optimalWeight, ite_eq_left (one_dvd _), s.nu_mult.map_one, div_one,
    upperInverse_one _ s.prodPrimes_ne_zero]
  have hG : normalizer s z ≠ 0 := (normalizer_pos s hz).ne'
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hmu : (μ d : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      unfold optimalDiagonal
      split_ifs with he
      · rw [mul_div_assoc, ← mul_assoc, ← pow_two, hmu, one_mul]
      · simp
    _ = 1 := div_self hG



theorem mainSum_optimalWeight (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (optimalWeight s z)) =
      1 / normalizer s z := by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hG : normalizer s z ≠ 0 := (normalizer_pos s hz).ne'
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hdP := Nat.dvd_of_mem_divisors hd
      have hg : s.selbergTerms d ≠ 0 := (s.selbergTerms_pos hdP).ne'
      have hmu : (μ d : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      rw [optimalWeight_transform s z d hdP]
      unfold optimalDiagonal
      split_ifs with he
      · rw [div_pow, mul_pow, hmu, one_mul]
        field_simp
      · simp
    _ = 1 / normalizer s z := by
      change normalizer s z / normalizer s z ^ 2 = _
      field_simp


theorem optimalWeight_eq_zero_of_lt (s : BoundingSieve) {z d : ℕ} (hzd : z < d) :
    optimalWeight s z d = 0 := by
  unfold optimalWeight
  split_ifs with hdP
  · suffices upperInverse s.prodPrimes (optimalDiagonal s z) d = 0 by rw [this, zero_div]
    unfold upperInverse
    apply Finset.sum_eq_zero
    intro x hx
    have hx2 : x.2 ∣ s.prodPrimes / d :=
      Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
    have hxP : x.2 ∣ s.prodPrimes := hx2.trans (Nat.div_dvd_of_dvd hdP)
    have hdx : d ∣ s.prodPrimes / x.2 := by
      apply (Nat.dvd_div_iff_mul_dvd hxP).2
      rw [Nat.mul_comm]
      exact (Nat.dvd_div_iff_mul_dvd hdP).1 hx2
    have hpos : 0 < s.prodPrimes / x.2 :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero s.prodPrimes_ne_zero) hxP)
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hxP))
    have hlong : z < s.prodPrimes / x.2 := hzd.trans_le (Nat.le_of_dvd hpos hdx)
    simp [optimalDiagonal, not_le.mpr hlong]
  · rfl


theorem upperInverse_eq_sum_multiples (P d : ℕ) (hP : P ≠ 0) (hd : d ∣ P)
    (y : ℕ → ℝ) :
    upperInverse P y d =
      ∑ e ∈ P.divisors, if d ∣ e then (μ (e / d) : ℝ) * y e else 0 := by
  unfold upperInverse
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => (μ a : ℝ) * y (P / b)),
    ← sum_multiples_complement P d hP hd
      (fun e => (μ ((P / d) / e) : ℝ) * y (P / e))]
  apply Finset.sum_congr rfl
  intro e he
  have heP := Nat.dvd_of_mem_divisors he
  rw [Nat.div_div_self heP hP]
  split_ifs with hde
  · have hPe : 0 < P / e := Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) heP)
      (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP heP))
    have hquot : (P / d) / (P / e) = e / d := by
      rw [← Nat.div_mul_div heP hde, Nat.mul_comm, Nat.mul_div_cancel _ hPe]
    rw [hquot]
  · rfl


theorem sum_multiples_eq (P d : ℕ) (hP : P ≠ 0) (hd : d ∣ P)
    (f : ℕ → ℝ) :
    (∑ e ∈ P.divisors, if d ∣ e then f e else 0) =
      ∑ t ∈ (P / d).divisors, f (d * t) := by
  calc
    _ = ∑ e ∈ P.divisors, if d ∣ e then f (P / (P / e)) else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors he) hP]
    _ = ∑ t ∈ (P / d).divisors, f (P / t) :=
      sum_multiples_complement P d hP hd (fun t => f (P / t))
    _ = ∑ t ∈ (P / d).divisors, f (d * t) := by
      rw [← Nat.sum_div_divisors (P / d) (fun t => f (P / t))]
      apply Finset.sum_congr rfl
      intro t ht
      have htQ := Nat.dvd_of_mem_divisors ht
      have hQpos : 0 < P / d := Nat.div_pos
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hd)
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hd))
      have hQt : 0 < (P / d) / t := Nat.div_pos (Nat.le_of_dvd hQpos htQ)
        (Nat.pos_of_mem_divisors ht)
      have hprod : ((P / d) / t) * (d * t) = P := by
        calc
          _ = d * (((P / d) / t) * t) := by ring
          _ = d * (P / d) := by rw [Nat.div_mul_cancel htQ]
          _ = P := Nat.mul_div_cancel' hd
      congr 1
      conv_lhs => arg 1; rw [← hprod]
      exact Nat.mul_div_cancel_left (d * t) hQt


theorem moebius_div_mul (e d : ℕ) (he : Squarefree e) (hd : d ∣ e) :
    (μ (e / d) : ℝ) * (μ e : ℝ) = (μ d : ℝ) := by
  have hm : d * (e / d) = e := Nat.mul_div_cancel' hd
  have hcop : d.Coprime (e / d) := Nat.coprime_of_squarefree_mul (hm.symm ▸ he)
  have hmu := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  rw [hm] at hmu
  have heq : (μ e : ℝ) = (μ d : ℝ) * (μ (e / d) : ℝ) := by exact_mod_cast hmu
  have hsquare : (μ (e / d) : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
      (he.squarefree_of_dvd (Nat.div_dvd_of_dvd hd))
  rw [heq]
  calc
    _ = (μ d : ℝ) * (μ (e / d) : ℝ) ^ 2 := by ring
    _ = _ := by rw [hsquare, mul_one]


def complementNormalizer (s : BoundingSieve) (z d : ℕ) : ℝ :=
  ∑ t ∈ (s.prodPrimes / d).divisors, if t ≤ z / d then s.selbergTerms t else 0



theorem optimalWeight_formula (s : BoundingSieve) (z d : ℕ)
    (hd : d ∣ s.prodPrimes) :
    optimalWeight s z d = (μ d : ℝ) * s.selbergTerms d / s.nu d *
      (complementNormalizer s z d / normalizer s z) := by
  rw [optimalWeight, ite_eq_left hd,
    upperInverse_eq_sum_multiples _ _ s.prodPrimes_ne_zero hd]
  have hdpos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd)
  have hsum :
      (∑ e ∈ s.prodPrimes.divisors,
        if d ∣ e then (μ (e / d) : ℝ) * optimalDiagonal s z e else 0) =
      (μ d : ℝ) / normalizer s z *
        (s.selbergTerms d * complementNormalizer s z d) := by
    calc
      _ = (μ d : ℝ) / normalizer s z *
          (∑ e ∈ s.prodPrimes.divisors,
            if d ∣ e then (if e ≤ z then s.selbergTerms e else 0) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        by_cases hde : d ∣ e
        · rw [ite_eq_left hde, ite_eq_left hde]
          unfold optimalDiagonal
          split_ifs with hez
          · rw [mul_div_assoc, ← mul_assoc,
              moebius_div_mul e d (s.squarefree_of_mem_divisors_prodPrimes he) hde]
            ring
          · simp
        · simp [hde]
      _ = (μ d : ℝ) / normalizer s z *
          (∑ t ∈ (s.prodPrimes / d).divisors,
            if d * t ≤ z then s.selbergTerms (d * t) else 0) := by
        rw [sum_multiples_eq _ _ s.prodPrimes_ne_zero hd]
      _ = _ := by
        congr 1
        unfold complementNormalizer
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        have htQ := Nat.dvd_of_mem_divisors ht
        have hdt : d * t ∣ s.prodPrimes := by
          simpa [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd hd).1 htQ
        have hcop : d.Coprime t := Nat.coprime_of_squarefree_mul
          (s.squarefree_of_dvd_prodPrimes hdt)
        have hiff : d * t ≤ z ↔ t ≤ z / d := by
          rw [Nat.le_div_iff_mul_le hdpos, Nat.mul_comm]
        simp only [hiff]
        split_ifs
        · exact s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop
        · simp
  rw [hsum]
  ring



theorem sum_coprime_divisors {a b : ℕ} (hab : a.Coprime b) (f : ℕ → ℝ) :
    (∑ d ∈ (a * b).divisors, f d) =
      ∑ e ∈ a.divisors, ∑ t ∈ b.divisors, f (e * t) := by
  rw [hab.divisors_mul]
  simp only [sum_map]
  exact (sum_attach (a.divisors ×ˢ b.divisors)
    (fun p : ℕ × ℕ => f (p.1 * p.2))).trans (sum_product _ _ _)


theorem coprime_complement (s : BoundingSieve) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    d.Coprime (s.prodPrimes / d) := by
  apply Nat.coprime_of_squarefree_mul
  simpa only [Nat.mul_div_cancel' hd] using s.prodPrimes_squarefree


theorem normalizer_decompose (s : BoundingSieve) (z : ℕ) {d : ℕ}
    (hd : d ∣ s.prodPrimes) :
    normalizer s z =
      ∑ e ∈ d.divisors, ∑ t ∈ (s.prodPrimes / d).divisors,
        if e * t ≤ z then s.selbergTerms e * s.selbergTerms t else 0 := by
  have hcop := coprime_complement s hd
  unfold normalizer
  conv_lhs => rw [← Nat.mul_div_cancel' hd]
  rw [sum_coprime_divisors hcop]
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro t ht
  rw [s.selbergTerms_isMultiplicative.map_mul_of_coprime
    (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors he) |>.coprime_dvd_right
      (Nat.dvd_of_mem_divisors ht))]

theorem sum_selbergTerms_divisors (s : BoundingSieve) {d : ℕ}
    (hd : d ∣ s.prodPrimes) :
    (∑ e ∈ d.divisors, s.selbergTerms e) = s.selbergTerms d / s.nu d := by
  have h := s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd
  rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hd] at h
  simpa only [div_eq_mul_inv] using h



theorem truncated_complement_sum_le_normalizer (s : BoundingSieve) (z : ℕ)
    {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (s.selbergTerms d / s.nu d) *
        (∑ t ∈ (s.prodPrimes / d).divisors,
          if d * t ≤ z then s.selbergTerms t else 0) ≤ normalizer s z := by
  rw [← sum_selbergTerms_divisors s hd, sum_mul,
    normalizer_decompose s z hd]
  apply sum_le_sum
  intro e he
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  have heP := (Nat.dvd_of_mem_divisors he).trans hd
  have htP := (Nat.dvd_of_mem_divisors ht).trans (Nat.div_dvd_of_dvd hd)
  have he0 := (s.selbergTerms_pos heP).le
  have ht0 := (s.selbergTerms_pos htP).le
  by_cases hdt : d * t ≤ z
  · have het : e * t ≤ z :=
      (Nat.mul_le_mul_right t (Nat.le_of_dvd
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd))
        (Nat.dvd_of_mem_divisors he))).trans hdt
    simp only [ite_eq_left hdt, ite_eq_left het, le_refl]
  · simp only [ite_eq_right hdt, mul_zero]
    split_ifs <;> positivity


theorem truncated_div_sum_le_normalizer (s : BoundingSieve) (z : ℕ)
    {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (s.selbergTerms d / s.nu d) *
        (∑ t ∈ (s.prodPrimes / d).divisors,
          if t ≤ z / d then s.selbergTerms t else 0) ≤ normalizer s z := by
  have hd0 : 0 < d :=
    Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd)
  simpa only [Nat.le_div_iff_mul_le hd0, Nat.mul_comm] using
    truncated_complement_sum_le_normalizer s z hd



theorem abs_normalized_complement_le_one (s : BoundingSieve) {z : ℕ}
    (hz : 1 ≤ z) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    |(μ d : ℝ) * (s.selbergTerms d / s.nu d) /
        normalizer s z *
        (∑ t ∈ (s.prodPrimes / d).divisors,
          if t ≤ z / d then s.selbergTerms t else 0)| ≤ 1 := by
  have hG := normalizer_pos s hz
  have hnu := s.nu_pos_of_dvd_prodPrimes hd
  have hg := s.selbergTerms_pos hd
  have hsum : 0 ≤ ∑ t ∈ (s.prodPrimes / d).divisors,
      if t ≤ z / d then s.selbergTerms t else 0 := by
    apply sum_nonneg
    intro t ht
    split_ifs
    · exact (s.selbergTerms_pos ((Nat.dvd_of_mem_divisors ht).trans
        (Nat.div_dvd_of_dvd hd))).le
    · exact le_rfl
  have hmu : |(μ d : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
      (s.squarefree_of_dvd_prodPrimes hd)
  rw [abs_mul, abs_div, abs_mul, hmu, one_mul,
    abs_of_pos (div_pos hg hnu), abs_of_pos hG, abs_of_nonneg hsum]
  rw [div_mul_eq_mul_div, div_le_one hG]
  exact truncated_div_sum_le_normalizer s z hd



theorem sum_lambdaSquared_mul (P : ℕ) (hP : P ≠ 0)
    (lam f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, BoundingSieve.lambdaSquared lam d * f d) =
      ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        lam a * lam b * f (Nat.lcm a b) := by
  have henlarge (g : ℕ → ℕ → ℕ → ℝ) :
      (∑ d ∈ P.divisors, ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        if d = Nat.lcm a b then g a b d else 0) =
      ∑ d ∈ P.divisors, ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        if d = Nat.lcm a b then g a b d else 0 := by
    congr! 1 with d hd
    rw [Nat.mem_divisors] at hd
    have heq : ∀ a b, (a ∣ d ∧ b ∣ d ∧ d = Nat.lcm a b) =
        (d = Nat.lcm a b) := by
      simp +contextual [← and_assoc, Nat.dvd_lcm_left, Nat.dvd_lcm_right]
    simp_rw [← Nat.divisors_filter_dvd_of_dvd hd.2 hd.1,
      sum_filter, ite_sum_zero, ← ite_and, heq]
  calc
    _ = ∑ d ∈ P.divisors, ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        if d = Nat.lcm a b then lam a * lam b * f d else 0 := by
      simp [BoundingSieve.lambdaSquared, sum_mul]
    _ = ∑ d ∈ P.divisors, ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        if d = Nat.lcm a b then lam a * lam b * f d else 0 := henlarge _
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      rw [sum_comm]
      apply sum_congr rfl
      intro b hb
      have hlcm : Nat.lcm a b ∈ P.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.lcm_dvd_iff.mpr
          ⟨Nat.dvd_of_mem_divisors ha, Nat.dvd_of_mem_divisors hb⟩, hP⟩
      rw [sum_ite_eq_of_mem' _ _ _ hlcm]

theorem abs_optimal_le_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) (d : ℕ) :
    |optimalWeight s z d| ≤ 1 := by
  by_cases hd : d ∣ s.prodPrimes
  · rw [optimalWeight_formula s z d hd]
    convert abs_normalized_complement_le_one s hz hd using 1
    unfold complementNormalizer
    congr 1
    ring
  · simp [optimalWeight, hd]

end
end SmoothPred.Optim

end


section
namespace SmoothPred
open Finset Optim

noncomputable section
namespace Sieve



def corr (m p : ℕ) : ℝ := if p ∣ m then (1 - (p : ℝ)⁻¹)⁻¹ else 1

theorem corr_one_le (m p : ℕ) (hp : p.Prime) : 1 ≤ corr m p := by
  unfold corr
  split
  · have h : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    rw [← one_div, le_div_iff₀ (by linarith)]
    linarith [inv_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ) ≤ _)]
  · exact le_rfl

theorem corr_prod (m y : ℕ) (hm : 0 < m) :
    (∏ p ∈ y.primesLE, corr m p) ≤ (m : ℝ) / m.totient := by
  have hr : (m : ℝ) / m.totient = ∏ p ∈ m.primeFactors, (1 - (p:ℝ)⁻¹)⁻¹ := by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [totient_cast_eq_mul_prod_primeFactors hm.ne', div_mul_eq_div_div,
      div_self hm'.ne', one_div, ← Finset.prod_inv_distrib]
    simp only [one_div]
  rw [hr]
  unfold corr
  rw [← Finset.prod_filter]
  have hsub : y.primesLE.filter (fun p => p ∣ m) ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hp, hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hp,hd,hm.ne'⟩
  apply Finset.prod_le_prod_of_subset_of_one_le₀ hsub
  · intro p hp
    have h := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
    exact inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀
      (by exact_mod_cast h.one_lt : (1 : ℝ) < p)).le)
  · intro p hp _
    simpa only [corr, ite_eq_left (Nat.dvd_of_mem_primeFactors hp)] using
      corr_one_le m p (Nat.prime_of_mem_primeFactors hp)

theorem local_factor (m p : ℕ) (hm : 2 ∣ m) (hp : p.Prime) :
    ((1 - (p:ℝ)⁻¹)⁻¹)^2 ≤ corr m p * (1 + wgt m p) := by
  have h0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hh : 0 < (p:ℝ) - 1 := by linarith
  unfold corr wgt rho
  rw [nu_prime m p hp]
  by_cases hd : p ∣ m
  · simp only [ite_eq_left hd]
    field_simp
    nlinarith
  · have h2 : (2 : ℝ) < p := by
      exact_mod_cast (show 2 < p by
        have := hp.two_le
        have hne : p ≠ 2 := fun h => hd (h.symm ▸ hm)
        omega)
    have hh2 : 0 < (p:ℝ) - 2 := by linarith
    simp only [ite_eq_right hd, one_mul]
    field_simp
    nlinarith

theorem euler_mass_totient (m y : ℕ) (hm : 2 ∣ m) (hmp : 0 < m) :
    (Real.log ((y:ℝ)+1))^2 ≤ ((m:ℝ) / m.totient) * mass m y := by
  have hpos : 0 ≤ mass m y := Finset.prod_nonneg (fun p hp => by
    linarith [wgt_pos m hm p (Nat.prime_of_mem_primesLE hp)])
  calc
    _ ≤ (∏ p ∈ y.primesLE, (1-(p:ℝ)⁻¹)⁻¹)^2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) y]))
        (harmonic_product y) _
    _ = ∏ p ∈ y.primesLE, ((1-(p:ℝ)⁻¹)⁻¹)^2 := (Finset.prod_pow ..).symm
    _ ≤ ∏ p ∈ y.primesLE, corr m p * (1+wgt m p) := Finset.prod_le_prod₀
      (fun _ _ => sq_nonneg _) (fun p hp => local_factor m p hm (Nat.prime_of_mem_primesLE hp))
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib]
      exact mul_le_mul_of_nonneg_right (corr_prod m y hmp) hpos



def problem (m P : ℕ) (he : 2 ∣ m) (hP : Squarefree P) : BoundingSieve where
  support := Icc 1 P
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := P
  nu := nu m
  nu_mult := nu_isMultiplicative m
  nu_pos_of_prime := fun p hp _ => nu_prime_pos m p hp
  nu_lt_one_of_prime := fun p hp _ => nu_prime_lt_one m p hp (fun _ => he)

theorem normalizer_eq (m P z : ℕ) (he : 2 ∣ m) (hP : Squarefree P) :
    normalizer (problem m P he hP) z = denominator m P z := by
  unfold normalizer denominator
  apply sum_congr rfl
  intro d hd
  rw [BoundingSieve.selbergTerms_apply]
  rfl

theorem form_eq (m P z : ℕ) (he : 2 ∣ m) (hP : Squarefree P) (hz : 1 ≤ z) :
    sieveForm m z (optimalWeight (problem m P he hP) z) = 1 / denominator m P z := by
  let s := problem m P he hP
  let w := optimalWeight s z
  have hw (d : ℕ) (_ : d ∈ Icc 1 z) (hd : d ∉ P.divisors) : w d = 0 := by
    have hn : ¬d ∣ s.prodPrimes := fun h => hd (Nat.mem_divisors.mpr ⟨h,hP.ne_zero⟩)
    exact ite_eq_right hn
  have ht (d : ℕ) (hd : d ∈ P.divisors) (h : d ∉ Icc 1 z) : w d = 0 := by
    exact optimalWeight_eq_zero_of_lt s (lt_of_not_ge fun hh =>
      h (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, hh⟩))
  have h := mainSum_optimalWeight s hz
  rw [show normalizer s z = denominator m P z from normalizer_eq m P z he hP,
    BoundingSieve.mainSum, sum_lambdaSquared_mul _ s.prodPrimes_ne_zero] at h
  change (∑ a ∈ P.divisors, ∑ b ∈ P.divisors, w a * w b * density m (Nat.lcm a b)) =
    1 / denominator m P z at h
  change sieveForm m z w = 1 / denominator m P z
  unfold sieveForm
  refine Eq.trans ?_ h
  apply Finset.sum_congr_of_eq_on_inter
  · intro a ha hh
    exact Finset.sum_eq_zero fun b _ => by rw [hw a ha hh, zero_mul, zero_mul]
  · intro a ha hh
    exact Finset.sum_eq_zero fun b _ => by rw [ht a ha hh, zero_mul, zero_mul]
  · intro a _ _
    apply Finset.sum_congr_of_eq_on_inter
    · intro b hb hh
      rw [hw b hb hh, mul_zero, zero_mul]
    · intro b hb hh
      rw [ht b hb hh, mul_zero, zero_mul]
    · intros
      rfl

set_option maxRecDepth 4096 in
theorem choose_scale (Y : ℕ) (hY : 2^64 ≤ Y) :
    ∃ y : ℕ, 2 ≤ y ∧ ((y^8 : ℕ) : ℝ) ≤ (Y:ℝ)^(1/8:ℝ) ∧
      Real.log (Y:ℝ) ≤ 64 * Real.log ((y:ℝ)+1) := by
  let u := (Y : ℝ) ^ (1 / 64 : ℝ)
  let y := ⌊u⌋₊
  have h0 : (0:ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hu : 0 ≤ u := Real.rpow_nonneg h0.le _
  have hu64 : u^64 = Y := by
    rw [show u^64 = (Y:ℝ)^((1/64:ℝ)*64) from (Real.rpow_mul_natCast h0.le _ _).symm]
    norm_num
  have hy2 : 2 ≤ y := by
    apply (Nat.le_floor_iff hu).mpr
    by_contra! h
    have hreal : u < (2 : ℝ) := by simpa using h
    have hh := pow_lt_pow_left₀ hreal hu (by decide : (64 : ℕ) ≠ 0)
    rw [hu64] at hh
    exact (not_lt_of_ge (show (2:ℝ)^64 ≤ Y by exact_mod_cast hY)) hh
  refine ⟨y,hy2,?_,?_⟩
  · rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg y) (Nat.floor_le hu) 8).trans_eq
    dsimp [u]
    rw [← Real.rpow_mul_natCast h0.le]
    norm_num
  · have hh := pow_le_pow_left₀ hu (Nat.lt_floor_add_one u).le 64
    rw [hu64] at hh
    simpa only [Real.log_pow, Nat.cast_ofNat, y] using Real.log_le_log h0 hh

end Sieve

open Sieve

theorem weightEstimate : WeightEstimate := by
  refine ⟨8192, by norm_num, fun η _ => ⟨2^64, ?_⟩⟩
  intro Y hY m hmem
  obtain ⟨y, hy, hcut, hlog⟩ := choose_scale Y hY
  obtain ⟨hi, he, _⟩ := mem_filter.mp hmem
  have hm : 0 < m := (mem_Icc.mp hi).1
  have he' := even_iff_two_dvd.mp he
  have hmp : (0:ℝ) < m := by exact_mod_cast hm
  have htp : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hL : 0 < Real.log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  let P := primorial y
  have hP : Squarefree P := squarefree_primorial y
  let s := problem m P he' hP
  have hz : 1 ≤ y^8 := Nat.one_le_pow _ _ (by omega)
  refine ⟨y^8, optimalWeight s (y^8), hz, hcut, optimalWeight_one s hz,
    fun d _ => abs_optimal_le_one s hz d, ?_⟩
  rw [form_eq m P (y^8) he' hP hz]
  have hD : 0 < denominator m P (y^8) := by
    rw [← normalizer_eq m P (y^8) he' hP]
    exact normalizer_pos _ hz
  have hlog2 := pow_le_pow_left₀ hL.le hlog 2
  have heul := euler_mass_totient m y he' hm
  have hmass : mass m y ≤ 2 * denominator m P (y^8) := retained m y he' hy
  have hh := mul_le_mul_of_nonneg_left hmass (div_nonneg hmp.le htp.le)
  have hbound : (Real.log Y)^2 ≤ 8192 * ((m:ℝ) / m.totient) * denominator m P (y^8) := by
    nlinarith only [hlog2, heul, hh]
  rw [div_le_div_iff₀ hD (by positivity)]
  field_simp at hbound
  linarith

end
end SmoothPred

end


section
namespace SmoothPred.Sieve

open Finset Optim



theorem survivors_card (N m y : ℕ) (hm : 2 ∣ m) (hy : 2 ≤ y)
    (S : Finset ℕ) (hS : S ⊆ Icc 1 N)
    (hsurv : ∀ n ∈ S, (n * (m * n + 1)).Coprime (primorial y)) :
    (S.card : ℝ) ≤ (N:ℝ) * (1 / denominator m (primorial y) (y^8)) +
      ((y^8 : ℕ) : ℝ)^4 := by
  let P := primorial y
  let s := problem m P hm (squarefree_primorial y)
  have hz : 1 ≤ y^8 := Nat.one_le_pow _ _ (by omega)
  let w := optimalWeight s (y^8)
  have hsupp (d : ℕ) (hnt : ¬d ∣ P) : w d = 0 := ite_eq_right hnt
  have h := selberg_survivors_bound m N P (y^8) hz w (optimalWeight_one s hz)
    (fun d _ => abs_optimal_le_one s hz d) hsupp S hS hsurv
  change (S.card : ℝ) ≤ (N:ℝ) * sieveForm m (y^8) w + ((y^8 : ℕ):ℝ)^4 at h
  exact h.trans_eq (by
    rw [show sieveForm m (y^8) w = 1 / denominator m P (y^8) from
      form_eq m P (y^8) hm (squarefree_primorial y) hz])

theorem scale_power_error {y N : ℕ} (h : ((y^8:ℕ):ℝ) ≤ (N:ℝ) ^ (1/8:ℝ)) :
    ((y^8:ℕ):ℝ)^4 ≤ Real.sqrt (N:ℝ) := by
  refine (pow_le_pow_left₀ (by positivity) h 4).trans_eq ?_
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N), Real.sqrt_eq_rpow]
  norm_num

theorem scale_lower {y N : ℕ} (hN : 1 ≤ N) (h : Real.log N ≤ 64 * Real.log ((y:ℝ)+1)) :
    (N:ℝ) ^ (1/64:ℝ) ≤ (y:ℝ) + 1 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow hN']
  linarith

theorem scale_upper {y N : ℕ} (hy : 2 ≤ y) (h : ((y^8:ℕ):ℝ) ≤ (N:ℝ) ^ (1/8:ℝ)) :
    (y:ℝ)^2 ≤ Real.sqrt (N:ℝ) := by
  refine le_trans ?_ (scale_power_error h)
  rw [Nat.cast_pow, ← pow_mul]
  exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ y by omega)) (by norm_num)

end SmoothPred.Sieve

end
