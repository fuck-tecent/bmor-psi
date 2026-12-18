import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.Triangle
import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.Separator
import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.Criterion

namespace OriginSieve
open Finset
noncomputable section

def band (l u j : ℕ) := (Icc (max l (2^j)) (min u (2^(j+1)-1))).filter Nat.Prime

lemma mem_band {l u j p : ℕ} : p ∈ band l u j ↔ l ≤ p ∧ p ≤ u ∧ p.Prime ∧ Nat.log 2 p = j := by
  simp only [band,mem_filter,mem_Icc,max_le_iff,le_min_iff]
  by_cases hp : p.Prime
  · have hp' := hp.pos
    rw [Nat.log_eq_iff (Or.inr ⟨(by norm_num : 1 < (2:ℕ)), hp'.ne'⟩)]
    simp only [hp,true_and,and_true]
    omega
  · simp [hp]

def r (j : ℕ) : ℝ := Real.sqrt (↑(2^j : ℕ) : ℝ)

lemma rpos (j : ℕ) : 0 ≤ r j := Real.sqrt_nonneg _

lemma card_band (l u j : ℕ) : ((band l u j).card : ℝ) ≤ r j * r j := by
  unfold r
  rw [Real.mul_self_sqrt (by positivity)]
  apply Nat.cast_le.mpr
  refine (card_filter_le _ _).trans ?_
  rw [Nat.card_Icc,pow_succ]
  have : 0 < (2:ℕ)^j := by positivity
  omega

lemma tri_bound (l u j k : ℕ) (w : ℕ → ℂ) (C : ℝ) (hc : 1 ≤ C)
    (hw : ∀ p, ‖w p‖ ≤ 1)
    (hj : ‖∑ p ∈ band l u j, w p‖ ≤ C*r j)
    (hk : ‖∑ p ∈ band l u k, w p‖ ≤ C*r k) :
    ‖∑ b ∈ band l u j, ∑ c ∈ band l u k, if b ≤ c then w b*w c else 0‖ ≤
      C*r j*(C*r k) := by
  have hc' : 0 ≤ C := by linarith
  have hr := rpos j
  have hr' := rpos k
  rcases lt_trichotomy j k with h|rfl|h
  · have he (b : ℕ) (hb : b ∈ band l u j) (c : ℕ) (hc : c ∈ band l u k) : b ≤ c := by
      by_contra! hh
      have hl := Nat.log_mono_right (b := 2) hh.le
      rw [(mem_band.mp hb).2.2.2,(mem_band.mp hc).2.2.2] at hl
      omega
    have heq : (∑ b ∈ band l u j, ∑ c ∈ band l u k, if b ≤ c then w b*w c else 0) = ∑ b ∈ band l u j, ∑ c ∈ band l u k, w b*w c := sum_congr rfl fun b hb => sum_congr rfl fun c hc => ite_eq_left (he b hb c hc)
    rw [heq]
    simp only [← mul_sum,← sum_mul,norm_mul]
    exact mul_le_mul hj hk (norm_nonneg _) (by positivity)
  · have hd : ‖∑ b ∈ band l u j, w b*w b‖ ≤ C*r j*(C*r j) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _b ∈ band l u j, (1:ℝ) := by
          apply sum_le_sum
          intro b _
          rw [norm_mul]
          exact mul_le_one₀ (hw _) (norm_nonneg _) (hw _)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul,mul_one]
          exact (card_band l u j).trans (mul_self_le_mul_self hr (le_mul_of_one_le_left hr hc))
    have ht := norm_add_le ((∑ p ∈ band l u j, w p)*(∑ p ∈ band l u j, w p))
      (∑ b ∈ band l u j, w b*w b)
    rw [← tri_sum,norm_mul,norm_mul] at ht
    norm_num only [Complex.norm_ofNat] at ht
    linarith only [ht,hd,mul_self_le_mul_self (norm_nonneg _) hj]
  · have he (b : ℕ) (hb : b ∈ band l u j) (c : ℕ) (hc : c ∈ band l u k) : ¬ b ≤ c := by
      intro hh
      have hl := Nat.log_mono_right (b := 2) hh
      rw [(mem_band.mp hb).2.2.2,(mem_band.mp hc).2.2.2] at hl
      omega
    have hz : (∑ b ∈ band l u j, ∑ c ∈ band l u k, if b ≤ c then w b*w c else 0) = 0 :=
      sum_eq_zero fun b hb => sum_eq_zero fun c hc => ite_eq_right (he b hb c hc)
    rw [hz,norm_zero]
    positivity
end
end OriginSieve
