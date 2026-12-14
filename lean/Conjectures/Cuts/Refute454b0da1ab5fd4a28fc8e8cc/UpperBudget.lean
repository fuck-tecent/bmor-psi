import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.Base

open Finset Filter
open scoped Classical
namespace TFI
noncomputable section

def smallSet (K : ℕ) :=
  (Icc 1 (K^80)).filter fun N => Even N ∧ M N * (K:ℝ) < (N:ℝ)

def center (K q N : ℕ) : ℝ :=
  if q^2 ≤ N ∧ N ≤ K^80 ∧ Even N then mu N q else 0

def rowCost (K q : ℕ) [Fact q.Prime] (N : ℕ) : ℝ :=
  wt K N ^ 2 * row (q:=q) K N (center K q N)

def RowBounds (K q : ℕ) [Fact q.Prime] : Prop :=
  ∀ N, q^2 ≤ N → N ≤ K^80 → Even N →
    row (q:=q) K N (mu N q) ≤ (K:ℝ)^21*N ∧
      (K^63 ≤ N → (N:ℝ) ≤ M N * K → row (q:=q) K N (mu N q) ≤ (K:ℝ)^65)

def charge (K q N : ℕ) : ℝ :=
  (if N ∈ Icc 0 (q^2) then (K:ℝ)^102 else 0) +
  (if N ∈ Icc 0 (K^63) then (K:ℝ)^84 else 0) +
  (if N ∈ smallSet K then (K:ℝ)^101 else 0) + (K:ℝ)^65

private lemma charge_le (X T : Finset ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (∑ n ∈ X, if n ∈ T then c else 0) ≤ (T.card:ℝ) * c := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (by
    intro x hx
    exact (mem_filter.mp hx).2))) hc

theorem total_charge {K q : ℕ} (hK : 100 ≤ K) (hq : q ≤ 2*K^20)
    (hs : ((smallSet K).card:ℝ) ≤ (K:ℝ)^46) :
    ∑ N ∈ Icc 0 (2*K^80), charge K q N ≤ (K:ℝ)^149 := by
  let k := (K:ℝ)
  have hk : 100 ≤ k := by dsimp [k]; exact_mod_cast hK
  have hk1 : 1 ≤ k := by linarith
  have hpow (n : ℕ) : 1 ≤ k^n := one_le_pow₀ hk1
  let X := Icc 0 (2*K^80)
  have h0 (t : ℕ) : ((Icc 0 t).card:ℝ) = (t:ℝ)+1 := by
    rw [Nat.card_Icc, Nat.sub_zero]; push_cast; rfl
  have h1 : ((Icc 0 (q^2)).card:ℝ) ≤ 5*k^40 := by
    rw [h0, Nat.cast_pow]
    have hq' : (q:ℝ) ≤ 2*k^20 := by dsimp [k]; exact_mod_cast hq
    have ht := pow_le_pow_left₀ (Nat.cast_nonneg _) hq' 2
    linarith only [ht,hpow 40]
  have h2 : ((Icc 0 (K^63)).card:ℝ) ≤ 2*k^63 := by
    rw [h0, Nat.cast_pow]
    linarith only [hpow 63]
  have h3 : (X.card:ℝ) ≤ 3*k^80 := by
    dsimp [X]; rw [h0]; push_cast
    linarith only [hpow 80]
  have hk0 : 0 < k := by linarith
  simp only [charge, sum_add_distrib]
  refine le_trans (add_le_add (add_le_add (add_le_add (charge_le X _ _ (by positivity))
    (charge_le X _ _ (by positivity))) (charge_le X _ _ (by positivity))) (le_refl _)) ?_
  rw [sum_const, nsmul_eq_mul]
  calc
    _ ≤ 5*k^40*k^102 + 2*k^63*k^84 + k^46*k^101 + 3*k^80*k^65 := by
      gcongr
    _ = 5*k^142 + 2*k^147 + k^147 + 3*k^145 := by ring
    _ ≤ 5*k^147 + 2*k^147 + k^147 + 3*k^147 := by
      have g (n : ℕ) (w : n ≤ 147) : k^n ≤ k^147 := pow_le_pow_right₀ hk1 w
      exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
        (g 142 (by decide)) (by norm_num)) le_rfl) le_rfl)
        (mul_le_mul_of_nonneg_left (g 145 (by decide)) (by norm_num))
    _ = k^147*11 := by ring
    _ ≤ k^147*k^2 := mul_le_mul_of_nonneg_left (by nlinarith only [hk]) (pow_nonneg hk0.le _)
    _ = _ := by dsimp [k]; ring

end
end TFI
