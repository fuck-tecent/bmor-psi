import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.EncloseEta
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.FixedBasic

/-!
# Two dyadic ordinates for a single certified zero

Use a fine numerator at precision k and a nearby 512-bit numerator obtained
by truncating and adding the exact offset 2⁻⁵⁰. The truncation error is less
than 2⁻⁵¹², sufficient for a uniform bound on the distance to the second point.
-/

namespace CesOsc

open Fixed ZetaApprox

/-- A coarse sample displaced slightly upwards from the fine sample. -/
def lowHeight (k m : ℕ) : ℕ :=
  Nat.add (Nat.shiftRight m (Nat.sub k 512)) (2 ^ 462)

private theorem dyadic_quotient (x y : ℕ) :
    (2 : ℝ)^x / S (x + y) = 1 / (2 : ℝ)^y := by
  rw [div_eq_div_iff (cast_S_pos _).ne' (by positivity), one_mul,
    ← pow_add, S, Nat.cast_pow, Nat.cast_ofNat]

set_option maxRecDepth 4096 in
/-- Truncation is one-sided and costs strictly less than one coarse unit. -/
theorem lowHeight_gap {k : ℕ} (hk : 512 ≤ k) (m : ℕ) :
    1 / (2 : ℝ)^51 < (lowHeight k m : ℝ) / S 512 - (m : ℝ) / S k ∧
    (lowHeight k m : ℝ) / S 512 - (m : ℝ) / S k ≤ 1 / (2 : ℝ)^50 := by
  have hden : (S k : ℝ) = (S (k - 512) : ℝ) * S 512 := by
    unfold S
    rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hk]
  have hcast : (lowHeight k m : ℝ) =
      (Nat.shiftRight m (k - 512) : ℝ) + 2^462 := by
    change (((Nat.shiftRight m (k - 512) + 2^462 : ℕ)) : ℝ) = _
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  have hdiff : (lowHeight k m : ℝ) / S 512 - (m : ℝ) / S k =
      ((2 : ℝ)^462 - ((m : ℝ) / S (k - 512) - (Nat.shiftRight m (k - 512) : ℝ))) /
        S 512 := by
    rw [hden, div_mul_eq_div_div, ← sub_div, hcast]
    rw [sub_sub_eq_add_sub, add_comm]
  rw [hdiff]
  obtain ⟨hf, hf'⟩ := floor_bounds (k - 512) m
  constructor
  · calc
      _ = (2 : ℝ)^461 / S 512 := (dyadic_quotient 461 51).symm
      _ < ((2 : ℝ)^462 - 1) / S 512 := by
        apply div_lt_div_of_pos_right _ (cast_S_pos 512)
        rw [lt_sub_iff_add_lt, show 462 = 461 + 1 by rfl, pow_succ (2 : ℝ) 461, mul_two]
        exact add_lt_add_right (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by decide : 461 ≠ 0)) _
      _ ≤ _ := div_le_div_of_nonneg_right (sub_le_sub_left hf'.le _) (cast_S_pos 512).le
  · calc
      _ ≤ (2 : ℝ)^462 / S 512 :=
        div_le_div_of_nonneg_right (sub_le_self _ hf) (cast_S_pos 512).le
      _ = _ := dyadic_quotient 462 50

theorem lowHeight_bounds {k m : ℕ} (hk : 512 ≤ k)
    (hu : 11 ≤ (m : ℝ) / S k) (hu' : (m : ℝ) / S k ≤ 1599) :
    11 ≤ (lowHeight k m : ℝ) / S 512 ∧ (lowHeight k m : ℝ) / S 512 ≤ 1600 := by
  obtain ⟨h₁, h₂⟩ := lowHeight_gap hk m
  constructor <;> linarith

/-- The fine-scale enclosure fits inside the separation of the samples. -/
theorem close_pair_radius {k : ℕ} (hk : 512 ≤ k) :
    10^7 * ((2 : ℝ)^320 / S k) ≤ (2 : ℝ)^344 / S k ∧
    (2 : ℝ)^344 / S k ≤ 1 / (2 : ℝ)^51 := by
  constructor
  · rw [← mul_div_assoc, show 344 = 24 + 320 by rfl, pow_add]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (cast_S_pos k).le
  · rw [div_le_div_iff₀ (cast_S_pos k) (by positivity), one_mul, ← pow_add,
      S, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

set_option maxRecDepth 4096 in
/-- Convert the two dyadic eta certificates into a critical-line zero. -/
theorem close_pair (hRH : RiemannHypothesis) {k m : ℕ} (hk : 512 ≤ k)
    (hu : 11 ≤ (m : ℝ) / S k) (hu' : (m : ℝ) / S k ≤ 1599)
    (hs : ‖eta (rho ((m : ℝ) / S k))‖ ≤ (2 : ℝ)^320 / S k)
    (hl : 1 / (2 : ℝ)^65 ≤ ‖eta (rho ((lowHeight k m : ℝ) / S 512))‖) :
    ∃ w : ℝ, |w - (m : ℝ) / S k| ≤ (2 : ℝ)^344 / S k ∧ riemannZeta (rho w) = 0 := by
  obtain ⟨h₁, h₂⟩ := lowHeight_gap hk m
  obtain ⟨hr, hr'⟩ := close_pair_radius hk
  have he : 0 < (2 : ℝ)^320 / S k := div_pos (by positivity) (cast_S_pos k)
  have hd := hr.trans (hr'.trans h₁.le)
  have hu₀ : 10 ≤ (m : ℝ) / S k := le_trans (by norm_num) hu
  have hu₁ : (m : ℝ) / S k ≤ 1600 := hu'.trans (by norm_num)
  have hl' : 1e-5 * ((lowHeight k m : ℝ) / S 512 - (m : ℝ) / S k) ≤
      ‖eta (rho ((m : ℝ) / S k + ((lowHeight k m : ℝ) / S 512 - (m : ℝ) / S k)))‖ := by
    rw [add_sub_cancel]
    exact (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0 : ℝ) ≤ 1e-5)).trans
      (le_trans (by norm_num) hl)
  obtain ⟨w, hw, hz⟩ := enclose_zero_eta hRH hu₀ hu₁ he hd (h₂.trans (by norm_num)) hs hl'
  exact ⟨w, hw.trans hr, hz⟩

end CesOsc
