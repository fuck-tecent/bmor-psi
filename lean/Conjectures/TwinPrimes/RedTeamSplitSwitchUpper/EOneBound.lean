import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.EOneSmooth
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispScales

open Finset
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

def firstFrequencyLogFactor (Q N T L : ℕ) : ℝ :=
  (L : ℝ)^2 * (2 * Real.log ((4*T : ℕ) : ℝ) + 1) *
    totientHarmonicBound (3*Q) * (1 + Real.log ((2*N : ℕ) : ℝ))

lemma card_firstFrequencyIndices (H : ℕ) : (firstFrequencyIndices H).card = 2 * H := by
  have hset : firstFrequencyIndices H = (Icc (-(H : ℤ)) (H : ℤ)).erase 0 := by
    ext h; simp [firstFrequencyIndices, and_comm]
  have hzero : (0 : ℤ) ∈ Icc (-(H : ℤ)) (H : ℤ) := mem_Icc.mpr ⟨by omega, by omega⟩
  rw [hset, card_erase_of_mem hzero, Int.card_Icc]
  omega

lemma reciprocalBound_le_two (N n : ℕ) (hN : 1 ≤ N) (hn : 1 ≤ n) (hnN : n ≤ 2*N) :
    reciprocalBound n ≤ 24 * Real.sqrt (N : ℝ) * (1 + Real.log ((2*N : ℕ) : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt1 : 1 ≤ Real.sqrt (N : ℝ) := by
    simpa using Real.sqrt_le_sqrt hN1
  have hlog0 : 0 ≤ Real.log ((2*N : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega))
  have hlog : Real.log (n : ℝ) ≤ Real.log ((2*N : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hnN)
  have hsqrt : Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    calc _ ≤ Real.sqrt (4 * (N : ℝ)) := Real.sqrt_le_sqrt
          ((by exact_mod_cast hnN : (n : ℝ) ≤ ((2*N : ℕ) : ℝ)).trans
            (by push_cast; linarith))
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  unfold reciprocalBound
  calc
    _ ≤ 2 + 2 * (2 * Real.sqrt (N : ℝ)) * (1 + 2 * (Real.log ((2*N : ℕ) : ℝ) + 2)) := by
      have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
      gcongr
    _ ≤ _ := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hlog0]

lemma s1_harmonic_modulus_bounds (T : ℕ) (U : Finset ℕ) (β : ℕ → ℂ)
    (B : ℝ) (hT : 1 ≤ T) (hU : U ⊆ Icc T (4*T)) (hB : 0 ≤ B)
    (hβ : ∀ t ∈ U, ‖β t‖ ≤ B) :
    (∑ t ∈ U, ‖β t‖ / (t : ℝ)) ≤ 4 * B ∧
    (∑ t ∈ U, ‖β t‖ / (t.totient : ℝ)) ≤ 4 * B * (2 * Real.log ((4*T : ℕ) : ℝ) + 1) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hlog0 : 0 ≤ Real.log ((4*T : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4*T by omega))
  have hc : U.card ≤ 4*T := by
    refine (card_le_card hU).trans ?_
    rw [Nat.card_Icc]
    omega
  have hraw : (∑ t ∈ U, ‖β t‖ / (t : ℝ)) ≤ 4 * B := by
    calc
      _ ≤ ∑ _t ∈ U, B / (T : ℝ) := by
        apply sum_le_sum
        intro t ht
        have htt := (mem_Icc.mp (hU ht)).1
        exact (div_le_div_of_nonneg_right (hβ t ht) (Nat.cast_nonneg _)).trans
          (div_le_div_of_nonneg_left hB hT0 (by exact_mod_cast htt))
      _ = (U.card : ℝ) * (B / (T : ℝ)) := by simp
      _ ≤ ((4*T : ℕ) : ℝ) * (B / (T : ℝ)) := by gcongr
      _ = _ := by push_cast; field_simp
  refine ⟨hraw, ?_⟩
  have hPhi (t : ℕ) (ht : t ∈ U) :
      (t : ℝ) / t.totient ≤ 2 * Real.log ((4*T : ℕ) : ℝ) + 1 := by
    have ht0 : 0 < t := hT.trans (mem_Icc.mp (hU ht)).1
    refine (SwitchSqrt.div_totient_le_two_log_add_one t ht0).trans ?_
    linarith [Real.log_le_log (by exact_mod_cast ht0)
      (by exact_mod_cast (mem_Icc.mp (hU ht)).2 : (t : ℝ) ≤ ((4*T : ℕ) : ℝ))]
  calc
    _ ≤ ∑ t ∈ U, (‖β t‖ / (t : ℝ)) * (2 * Real.log ((4*T : ℕ) : ℝ) + 1) := by
      apply sum_le_sum
      intro t ht
      have ht0 : (t : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (hT.trans (mem_Icc.mp (hU ht)).1))
      calc
        _ = (‖β t‖ / (t : ℝ)) * ((t : ℝ) / t.totient) := by field_simp [ht0]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hPhi t ht) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hraw (by positivity)

set_option maxHeartbeats 1200000 in
/-- The first frequency error in the scale convention used by dispersion. -/
theorem norm_firstFrequency_scaled_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x margin Y B M₀ : ℝ) (M N Q R S L : ℕ)
        (I U : Finset ℕ) (β : ℕ → ℂ),
        ScaleBounds x margin Y M N Q R S →
        1 ≤ Y → 1 ≤ M → 1 ≤ Q → 1 ≤ R → 1 ≤ S → 0 ≤ B → |M₀| ≤ M →
        I ⊆ (Ioc N (2*N)).filter Nat.Prime → U ⊆ Icc (R*S) (4*(R*S)) →
        (∀ t ∈ U, ‖β t‖ ≤ B) →
        ‖firstFrequency I U β Q M (truncationOne Y M Q R S) L M₀‖ ≤
          ((N : ℝ)^2 / Q) *
            (C * B^2 * Y^2 * ((R*S : ℕ) : ℝ) * Real.sqrt (N : ℝ) / M *
              firstFrequencyLogFactor Q N (R*S) L) := by
  obtain ⟨C, hC, hSmooth⟩ := norm_firstFrequency_smooth_le
  refine ⟨3072*C, by positivity, ?_⟩
  intro x margin Y B M₀ M N Q R S L I U β hScale hY hM hQ hR hS hB hM₀ hI hU hβ
  let T := R*S
  let H := truncationOne Y M Q R S
  let K := 24 * Real.sqrt (N : ℝ) * (1 + Real.log ((2*N : ℕ) : ℝ))
  have hT : 1 ≤ T := Nat.mul_pos hR hS
  have hN : 1 ≤ N := by have := hScale.q_lt; omega
  have hK : 0 ≤ K := by
    have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega) : (1 : ℝ) ≤ ((2*N : ℕ) : ℝ))
    unfold K
    positivity
  have hI' : ∀ n ∈ I, n.Prime ∧ 3 * Q < n ∧ 2 < n ∧ 2 * H < n ∧ reciprocalBound n ≤ K := by
    intro n hn
    obtain ⟨hni, hnp⟩ := mem_filter.mp (hI hn)
    obtain ⟨hnL, hnU⟩ := mem_Ioc.mp hni
    have h1 := hScale.q_lt
    have h2 : 4 * H < N := hScale.hOne_lt
    exact ⟨hnp, h1.trans hnL, by omega, by omega, reciprocalBound_le_two N n hN (by omega) hnU⟩
  have hU' : ∀ r ∈ U, T ≤ r ∧ ∀ n ∈ I, r < n := by
    intro r hr
    refine ⟨(mem_Icc.mp (hU hr)).1, ?_⟩
    intro n hn
    exact ((mem_Icc.mp (hU hr)).2.trans_lt hScale.rs_lt).trans
      (mem_Ioc.mp (mem_filter.mp (hI hn)).1).1
  have hbound := hSmooth I U β Q T M H L M₀ K hQ hT hK hI' hU'
  have hCardI : I.card ≤ N := by
    have hh : I ⊆ Ioc N (2*N) := hI.trans (filter_subset _ _)
    refine (card_le_card hh).trans ?_
    rw [Nat.card_Ioc]
    omega
  have hF : ∑ f ∈ Icc 1 L, (f : ℝ) ≤ (L : ℝ)^2 := by
    calc
      _ ≤ ∑ _f ∈ Icc 1 L, (L : ℝ) := sum_le_sum (fun _ h => by exact_mod_cast (mem_Icc.mp h).2)
      _ = _ := by simp [Nat.card_Icc, pow_two]
  have hH : (H : ℝ) ≤ Y * Q * T / M := by unfold H truncationOne T; exact Nat.floor_le (by positivity)
  have hosc : firstFrequencyOscillation Q T M H M₀ ≤ 4*Y := by
    have hp0 : (0 : ℝ) < (Q : ℝ) * T := by positivity
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    unfold firstFrequencyOscillation
    calc
      _ ≤ 1 + (Y * Q * T / M) * ((M : ℝ) + (M : ℝ) + 1) / ((Q : ℝ) * T) := by
        gcongr
      _ = 1 + Y * ((M : ℝ) + M + 1) / M := by field_simp
      _ ≤ _ := by
        have hm1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
        have hR : ((M : ℝ) + M + 1) / M ≤ 3 := (div_le_iff₀ hM0).mpr (by linarith)
        have hYR := mul_le_mul_of_nonneg_left hR (show 0 ≤ Y by linarith)
        rw [← mul_div_assoc] at hYR
        linarith
  obtain ⟨hUr, hUs⟩ := s1_harmonic_modulus_bounds T U β B hT hU hB hβ
  have hHt : ((firstFrequencyIndices H).card : ℝ) ≤ 2 * (Y * Q * T / M) := by
    rw [card_firstFrequencyIndices, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hH (by norm_num)
  have hLog : 0 ≤ totientHarmonicBound (3*Q) := by
    unfold totientHarmonicBound
    have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3*Q by omega) : (1 : ℝ) ≤ ((3*Q : ℕ) : ℝ))
    positivity
  have hOsc0 : 0 ≤ firstFrequencyOscillation Q T M H M₀ := by
    unfold firstFrequencyOscillation
    positivity
  apply hbound.trans
  calc
    _ ≤ (L : ℝ)^2 * (N : ℝ)^2 * (4*B) * (4*B*(2*Real.log ((4*T : ℕ) : ℝ)+1)) *
        (2*(Y*Q*T/M)) * totientHarmonicBound (3*Q) * (C*(4*Y)/(Q : ℝ)^2) * K := by
      gcongr
    _ = _ := by
      unfold K firstFrequencyLogFactor
      change _ = ((N : ℝ)^2/Q) * ((3072*C)*B^2*Y^2*(T : ℝ)*Real.sqrt (N : ℝ)/M *
        ((L : ℝ)^2*(2*Real.log ((4*T : ℕ) : ℝ)+1)*totientHarmonicBound (3*Q)*
          (1+Real.log ((2*N : ℕ) : ℝ))))
      have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hQ)
      field_simp [hQ0]; ring

theorem scale_eOne_saving {x margin Y : ℝ} {M N Q R S : ℕ}
    (hx : 0 < x) (hN : 0 < N) (hM : 0 < M) (hNM : x/3 ≤ (N : ℝ)*M)
    (hScale : ScaleBounds x margin Y M N Q R S) :
    ((R*S : ℕ) : ℝ) * Real.sqrt (N : ℝ) / M ≤ 3 * x^(-(1/20) : ℝ) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hpow : (N : ℝ)^(3/2 : ℝ) = Real.sqrt (N : ℝ) * N := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ = (N : ℝ) ^ ((1/2 : ℝ) + 1) := by norm_num
      _ = (N : ℝ) ^ (1/2 : ℝ) * (N : ℝ) ^ (1 : ℝ) := Real.rpow_add hNR _ _
      _ = _ := by rw [Real.rpow_one]
  calc
    _ = ((R : ℝ)*S*(N : ℝ)^(3/2 : ℝ)) / ((N : ℝ)*M) := by
      rw [hpow, Nat.cast_mul]
      field_simp
    _ ≤ x^(1-1/20 : ℝ) / ((N : ℝ)*M) :=
      div_le_div_of_nonneg_right hScale.eOne (by positivity)
    _ ≤ x^(1-1/20 : ℝ) / (x/3) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) (by positivity) hNM
    _ = 3 * (x^(1-1/20 : ℝ) / x^(1 : ℝ)) := by rw [Real.rpow_one, div_div_eq_mul_div]; ring
    _ = _ := by rw [← Real.rpow_sub hx]; norm_num

end

end TwinSwitch.Disp
