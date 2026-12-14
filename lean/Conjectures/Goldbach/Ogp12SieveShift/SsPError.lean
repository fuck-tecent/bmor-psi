import Conjectures.Goldbach.Ogp12SieveShift.SsPLower
import Mathlib.Analysis.PSeries

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open Finset
noncomputable section

/-- A fixed admissible loss in the logarithmic lower bound. -/
def ssDenomError : ℝ := ∑' n : ℕ, 8 * (n:ℝ)^(-(3/2:ℝ))

lemma ssDenomError_nonneg : 0 ≤ ssDenomError := by
  exact tsum_nonneg (fun n => by positivity)

namespace SComp

lemma square_log {p : ℕ} (hp : p.Prime) :
    4/(p:ℝ)^2 * Real.log p ≤ 8*(p:ℝ)^(-(3/2:ℝ)) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  calc
    _ ≤ 4/(p:ℝ)^2 * ((p:ℝ)^(1/2:ℝ)/(1/2:ℝ)) :=
      mul_le_mul_of_nonneg_left
        (Real.log_le_rpow_div hp'.le (by norm_num)) (by positivity)
    _ = _ := by
      rw [show -(3/2:ℝ) = 1/2-(2:ℕ) by norm_num, Real.rpow_sub hp',
        Real.rpow_natCast]
      ring

lemma square_log_sum {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    ∑ p ∈ S, 4/(p:ℝ)^2 * Real.log p ≤ ssDenomError := by
  have h : Summable (fun n : ℕ => 8 * (n:ℝ)^(-(3/2:ℝ))) :=
    (Real.summable_nat_rpow.mpr (show -(3/2:ℝ) < -1 by norm_num)).mul_left 8
  exact (sum_le_sum (fun p hp => square_log (hs p hp))).trans
    (h.sum_le_tsum S (fun n _ => by positivity))

lemma square_prob {p : ℕ} (hp : p.Prime) {g : ℝ} (hg : 0 ≤ g) :
    1/((p:ℝ)-1) + (1-1/((p:ℝ)-1))*g ≤
      1/(p:ℝ) + (1-1/(p:ℝ))*(g + 4/(p:ℝ)^2) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp' : (0:ℝ) < p := by linarith
  have hp1 : (0:ℝ) < (p:ℝ)-1 := by linarith
  have h : 1/((p:ℝ)-1) ≤ 1/(p:ℝ) + (1-1/(p:ℝ))*(4/(p:ℝ)^2) := by
    have he : (p:ℝ)^2 ≤ (2*((p:ℝ)-1))^2 :=
      pow_le_pow_left₀ hp'.le (by linarith) 2
    field_simp
    linarith only [he]
  have he := one_div_le_one_div_of_le hp1 (sub_le_self (p:ℝ) zero_le_one)
  linarith only [h,mul_le_mul_of_nonneg_right he hg]

end SComp

lemma ssDenomProb {p : ℕ} {χ g : ℝ} (hp : p.Prime) (hχ : χ ≤ 1) (hg : g ≤ 1) :
    1/((p:ℝ)-χ) + (1-1/((p:ℝ)-χ))*g ≤
    1/((p:ℝ)-1) + (1-1/((p:ℝ)-1))*g := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h : 1/((p:ℝ)-χ) ≤ 1/((p:ℝ)-1) :=
    one_div_le_one_div_of_le (sub_pos.mpr hp') (sub_le_sub_left hχ _)
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hg)]

theorem ssDenomShift {S : Finset ℕ} {U : ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (hu : ∀ p : ℕ, p.Prime → p ≤ U → p ∈ S)
    (H : ℕ → ℝ) (hh : ∀ p ∈ S, H p ∈ Set.Ico (0:ℝ) 1)
    (A : Finset ℕ) (ha : A ⊆ S) (hz : ∀ p ∈ S, p ∉ A → H p = 0)
    (g : ℕ → ℝ) (hg : ∀ p ∈ S, g p ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ p ∈ S, H p ≤ 1/((p:ℝ)-1) + (1-1/((p:ℝ)-1))*g p) :
    (Real.log ((U:ℝ)+1) - ∑ p ∈ S, g p*Real.log p - ssDenomError) *
      (∏ p ∈ S, (1-1/(p:ℝ))) ≤
      (∑ d ∈ (Nat.divisors (∏ p ∈ A,p)).filter (fun d => d ≤ U),
        ∏ p ∈ d.primeFactors, H p/(1-H p)) * ∏ p ∈ A, (1-H p) := by
  apply le_trans _ (ssDenom hs hu H hh A ha hz (fun p => g p + 4/(p:ℝ)^2)
    (fun p hp => add_nonneg (hg p hp).1 (by positivity))
    (fun p hp => (he p hp).trans (SComp.square_prob (hs p hp) (hg p hp).1)))
  apply mul_le_mul_of_nonneg_right _ (SComp.std_prod hs)
  simp only [add_mul,sum_add_distrib]
  linarith only [SComp.square_log_sum hs]

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
