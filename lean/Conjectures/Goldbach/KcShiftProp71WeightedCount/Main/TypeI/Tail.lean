import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Esymm

/-!
# Truncated sums over the divisors of a squarefree number (Step 2 of Proposition I.8.3)

For `G` multiplicative on the divisors of a squarefree `g`,
`Σ_(e ∣ g) G e = ∏_(p ∣ g) (1 + G p)`, and the part with `ω(e) > R` is at most
`Σ_(k > R) S^k / k!` with `S = Σ_(p ∣ g) |G p|`.  If `e^2 S ≤ R + 1` this is at most
`2 exp (-(R + 1))`.  This gives the truncation of `V_a` and the bound for the remainder of
Brun's inequalities.
-/

namespace KcShiftP71.TypeI

open Finset

/-- `x^n / n! ≤ exp (-n)` when `e^2 x ≤ n`. -/
theorem pow_div_factorial_le_exp_neg {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n)
    (hxn : Real.exp 2 * x ≤ n) : x ^ n / (n.factorial : ℝ) ≤ Real.exp (-(n : ℝ)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h1 : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp n :=
    Real.pow_div_factorial_le_exp (n : ℝ) hnpos.le n
  have hxle : x ≤ Real.exp (-2) * n := by
    rw [Real.exp_neg]
    have he : 0 < Real.exp 2 := Real.exp_pos 2
    rw [inv_mul_eq_div, le_div_iff₀ he]
    linarith
  have h2 : x ^ n ≤ (Real.exp (-2)) ^ n * (n : ℝ) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hx hxle n
  calc x ^ n / (n.factorial : ℝ) ≤ (Real.exp (-2)) ^ n * (n : ℝ) ^ n / (n.factorial : ℝ) :=
        div_le_div_of_nonneg_right h2 hfac.le
    _ = (Real.exp (-2)) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)) := by ring
    _ ≤ (Real.exp (-2)) ^ n * Real.exp n :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg (Real.exp_pos _).le n)
    _ = Real.exp (-(n : ℝ)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring

/-- The tail `Σ_(R < k ≤ K) S^k / k!` is at most `2 exp (-(R + 1))` when `e^2 S ≤ R + 1`. -/
theorem tail_exp_le {S : ℝ} (hS : 0 ≤ S) (R K : ℕ) (hSR : Real.exp 2 * S ≤ (R : ℝ) + 1) :
    ∑ k ∈ Ioc R K, S ^ k / (k.factorial : ℝ) ≤ 2 * Real.exp (-((R : ℝ) + 1)) := by
  have hterm : ∀ k ∈ Ioc R K, S ^ k / (k.factorial : ℝ) ≤
      Real.exp (-((R : ℝ) + 1)) * (1 / 2 : ℝ) ^ (k - (R + 1)) := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    have hk1 : 1 ≤ k := by omega
    have hkR : ((R : ℝ) + 1) ≤ k := by exact_mod_cast hk.1
    have h1 := pow_div_factorial_le_exp_neg hS hk1 (le_trans hSR hkR)
    refine h1.trans ?_
    have hsplit : (k : ℝ) = ((R : ℝ) + 1) + ((k - (R + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hsplit, neg_add, Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hm : Real.exp (-((k - (R + 1) : ℕ) : ℝ)) = Real.exp (-1) ^ (k - (R + 1)) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [hm]
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    rw [Real.exp_neg, one_div]
    rw [inv_le_inv₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  calc ∑ k ∈ Ioc R K, S ^ k / (k.factorial : ℝ)
      ≤ ∑ k ∈ Ioc R K, Real.exp (-((R : ℝ) + 1)) * (1 / 2 : ℝ) ^ (k - (R + 1)) :=
        Finset.sum_le_sum hterm
    _ = Real.exp (-((R : ℝ) + 1)) * ∑ k ∈ Ioc R K, (1 / 2 : ℝ) ^ (k - (R + 1)) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-((R : ℝ) + 1)) * 2 := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        rcases le_or_gt K R with hKR | hKR
        · rw [Finset.Ioc_eq_empty (by omega)]
          simp
        · have : ∑ k ∈ Ioc R K, (1 / 2 : ℝ) ^ (k - (R + 1)) =
              ∑ i ∈ range (K - R), (1 / 2 : ℝ) ^ i := by
            apply Finset.sum_nbij' (fun k => k - (R + 1)) (fun i => i + (R + 1))
            · intro k hk
              simp only [Finset.mem_Ioc, Finset.mem_range] at hk ⊢
              omega
            · intro i hi
              simp only [Finset.mem_Ioc, Finset.mem_range] at hi ⊢
              omega
            · intro k hk
              simp only [Finset.mem_Ioc] at hk
              omega
            · intro i _
              simp
            · intro k _
              rfl
          rw [this]
          exact sum_geometric_two_le _
    _ = 2 * Real.exp (-((R : ℝ) + 1)) := by ring

/-- For `G` multiplicative on the divisors of a squarefree `g`, the full divisor sum is the
Euler product. -/
theorem sum_divisors_eq_prod {g : ℕ} (hg : Squarefree g) (G : ℕ → ℝ)
    (hG : ∀ s ⊆ g.primeFactors, G (∏ p ∈ s, p) = ∏ p ∈ s, G p) :
    ∑ e ∈ g.divisors, G e = ∏ p ∈ g.primeFactors, (1 + G p) := by
  rw [Finset.prod_one_add, sum_divisors_eq_sum_powerset hg]
  apply Finset.sum_congr rfl
  intro s hs
  exact hG s (Finset.mem_powerset.mp hs)

/-- The truncation error of the divisor sum. -/
theorem truncation_error_le {g : ℕ} (hg : Squarefree g) (G : ℕ → ℝ)
    (hG : ∀ s ⊆ g.primeFactors, G (∏ p ∈ s, p) = ∏ p ∈ s, G p) (R : ℕ) :
    |∑ e ∈ g.divisors.filter (fun e => e.primeFactors.card ≤ R), G e -
        ∏ p ∈ g.primeFactors, (1 + G p)| ≤
      ∑ k ∈ Ioc R g.primeFactors.card, (∑ p ∈ g.primeFactors, |G p|) ^ k / (k.factorial : ℝ) := by
  rw [← sum_divisors_eq_prod hg G hG]
  rw [← Finset.sum_filter_add_sum_filter_not g.divisors (fun e => e.primeFactors.card ≤ R) G]
  rw [sub_add_cancel_left, abs_neg]
  have hmaps : ∀ e ∈ g.divisors.filter (fun e => ¬ e.primeFactors.card ≤ R),
      e.primeFactors.card ∈ Ioc R g.primeFactors.card := by
    intro e he
    rw [Finset.mem_filter, Nat.mem_divisors] at he
    rw [Finset.mem_Ioc]
    exact ⟨by omega, Finset.card_le_card (Nat.primeFactors_mono he.1.1 he.1.2)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro k hk
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hfilt : (g.divisors.filter (fun e => ¬ e.primeFactors.card ≤ R)).filter
      (fun e => e.primeFactors.card = k) =
      g.divisors.filter (fun e => e.primeFactors.card = k) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hk ⊢
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
  rw [hfilt]
  apply sum_divisors_omega_le hg (fun e => |G e|)
  · intro s hs
    rw [hG s hs, Finset.abs_prod]
  · intro p _
    exact abs_nonneg _

end KcShiftP71.TypeI
