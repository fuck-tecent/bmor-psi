import Mathlib

open Finset Real

private noncomputable def weight (b x : ℕ) :=
  ∑ _k ∈ (Icc 1 x).filter (fun k => b^k ≤ x), log b

private lemma weightFacts (b x : ℕ) (hb : 1 < b) (hx : 2 ≤ x) :
    (if b ≤ x then log b else 0) ≤ weight b x ∧ weight b x ≤ log x ∧
    (x < b^2 → weight b x = if b ≤ x then log b else 0) := by
  let s := (Icc 1 x).filter (fun k => b^k ≤ x)
  have h : s ⊆ Icc 1 (Nat.log b x) := by
    intro i hi
    obtain ⟨ha,hb'⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨(mem_Icc.mp ha).1,Nat.le_log_of_pow_le hb hb'⟩
  have bp : (1:ℝ) < b := by exact_mod_cast hb
  have hp := log_pos bp
  have he : 1 ∈ s ↔ b ≤ x := by simp [s,show 1 ≤ x by omega]
  change (if b ≤ x then log b else 0) ≤ ∑ _ ∈ s, log b ∧ _
  constructor
  · split
    next ht => exact single_le_sum (f := fun _ => log b) (fun _ _ => hp.le) (he.mpr ht)
    next => exact sum_nonneg fun _ _ => hp.le
  constructor
  · apply (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => hp.le)).trans
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← log_pow]
    apply log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self b (by omega : x ≠ 0)
  · intro hlt
    have hz (k) (hk : k ∈ s) : k = 1 := by
      have hu := mem_filter.mp hk
      have hlow := (mem_Icc.mp hu.1).1
      by_contra h'
      exact (not_le.mpr hlt) ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ k)).trans hu.2)
    split
    next h₁ =>
      exact sum_eq_single_of_mem 1 (he.mpr h₁) (fun k hk hh => (hh (hz k hk)).elim)
    next h₁ =>
      exact sum_eq_zero fun k hk => (h₁ (he.mp (hz k hk ▸ hk))).elim

private lemma primeError (p x : ℕ) (hp : 2 < p) (hx : 2 ≤ x) :
    |weight p x + weight (p+1) x - ((if p ≤ x then log p else 0) +
      (if p ≤ x-1 then log p else 0))| ≤
    (if (p:ℝ) ≤ √(√(x:ℝ)) then 8 * √(√(x:ℝ)) else 0) +
    (if (p:ℝ) ≤ √(x:ℝ) then 8 * log p else 0) +
    (if p ≤ x then 1 / √(x:ℝ) else 0) := by
  obtain ⟨hl,hu,he⟩ := weightFacts p x (by omega) hx
  obtain ⟨hl',hu',he'⟩ := weightFacts (p+1) x (by omega) hx
  have hpn : (2:ℝ) < p := by exact_mod_cast hp
  have pp : 0 < (p:ℝ) := by linarith
  have xp : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have lp : 0 ≤ log p := log_nonneg (by linarith)
  have hh : (if p ≤ x-1 then log p else 0) ≤ (if p+1 ≤ x then log ((p+1:ℕ):ℝ) else 0) := by
    split
    next h =>
      rw [ite_eq_left (show p+1 ≤ x by omega)]
      exact log_le_log pp (by push_cast; linarith)
    next h => rw [ite_eq_right (show ¬ p+1 ≤ x by omega)]
  rw [abs_of_nonneg (sub_nonneg.mpr (add_le_add hl (hh.trans hl')))]
  by_cases h : (p:ℝ) ≤ √(x:ℝ)
  · rw [ite_eq_left h]
    have h1 : 0 ≤ (if p ≤ x then log p else 0) := by split <;> first | assumption | exact le_rfl
    have h2 : 0 ≤ (if p ≤ x-1 then log p else 0) := by split <;> simp [lp]
    have ht : 0 ≤ (if p ≤ x then 1 / √(x:ℝ) else 0) := by split <;> positivity
    have hlog : log x = 4 * log (√(√(x:ℝ))) := by
      have hv := Real.log_sqrt xp.le
      have hw := Real.log_sqrt (sqrt_nonneg (x:ℝ))
      linarith
    by_cases h' : (p:ℝ) ≤ √(√(x:ℝ))
    · rw [ite_eq_left h']
      linarith [log_le_self (sqrt_nonneg (√(x:ℝ)))]
    · rw [ite_eq_right h']
      have hl := log_le_log (by positivity : 0 < √(√(x:ℝ))) (not_le.mp h').le
      linarith
  · have hq : x < p^2 := by
      have h' := not_le.mp h
      have ht := pow_lt_pow_left₀ h' (sqrt_nonneg (x:ℝ)) (by decide : 2 ≠ 0)
      rw [sq_sqrt xp.le] at ht
      exact_mod_cast ht
    rw [he hq, he' (by nlinarith),ite_eq_right h,add_zero]
    have hz : 0 ≤ (if (p:ℝ) ≤ √(√(x:ℝ)) then 8*√(√(x:ℝ)) else 0) := by
      split <;> positivity
    by_cases hv : p+1 ≤ x
    · rw [ite_eq_left hv,ite_eq_left (show p ≤ x-1 by omega),ite_eq_left (show p ≤ x by omega), ite_eq_left (show p ≤ x by omega)]
      push_cast
      have hlog := log_le_sub_one_of_pos (by positivity : 0 < ((p:ℝ)+1)/p)
      rw [log_div (by positivity) pp.ne', add_div,div_self pp.ne'] at hlog
      linarith [div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < √(x:ℝ)) (not_le.mp h).le]
    · rw [ite_eq_right hv, ite_eq_right (show ¬ p ≤ x-1 by omega)]
      have ht : 0 ≤ (if p ≤ x then 1 / √(x:ℝ) else 0) := by split <;> positivity
      linarith

theorem Conjectures.TriangleLogSaving.P042 : (∃ C : ℝ, 0 < C ∧
  ∀ (U : Finset ℕ) (x : ℕ),
    2 ≤ x →
    (∀ p ∈ U, Nat.Prime p ∧ 2 < p) →
    let A : ℝ :=
      (∑ p ∈ U, ∑ _k ∈ (Finset.Icc 1 x).filter (fun k : ℕ => p ^ k ≤ x), Real.log (p : ℝ)) +
      (∑ p ∈ U, ∑ _k ∈ (Finset.Icc 1 x).filter (fun k : ℕ => (p + 1) ^ k ≤ x),
        Real.log ((p + 1 : ℕ) : ℝ))
    let θU : ℕ → ℝ := fun y => ∑ p ∈ U.filter (fun p : ℕ => p ≤ y), Real.log (p : ℝ)
    |A - (θU x + θU (x - 1))| ≤ C * Real.sqrt (x : ℝ)) := by

  refine ⟨41,by norm_num,?_⟩
  intro U x hx hp A θ
  have xp : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hcount (s : Finset ℕ) (y : ℝ) (hy : 0 ≤ y) (hs : s ⊆ U) (hle : ∀ p ∈ s, (p:ℝ) ≤ y) :
      (s.card:ℝ) ≤ y := by
    have ht : s ⊆ Icc 1 ⌊y⌋₊ := fun p h => mem_Icc.mpr
      ⟨(hp p (hs h)).1.one_le, Nat.le_floor (hle p h)⟩
    have hc := card_le_card ht
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hy)
  have h1 : (∑ p ∈ U, if (p:ℝ) ≤ √(√(x:ℝ)) then 8*√(√(x:ℝ)) else 0) ≤ 8*√(x:ℝ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have ht := hcount (U.filter (fun p : ℕ => (p:ℝ) ≤ √(√(x:ℝ)))) (√(√(x:ℝ))) (by positivity) (filter_subset _ U)
      (fun _ h => (mem_filter.mp h).2)
    apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 8*√(√(x:ℝ)))).trans
    nlinarith [sq_sqrt (sqrt_nonneg (x:ℝ))]
  have h2 : (∑ p ∈ U, if (p:ℝ) ≤ √(x:ℝ) then 8*log p else 0) ≤ 32*√(x:ℝ) := by
    rw [← sum_filter,← mul_sum]
    have hθ := Chebyshev.theta_le_log4_mul_x (sqrt_nonneg (x:ℝ))
    rw [Chebyshev.theta_eq_sum_primesLE] at hθ
    have hs : U.filter (fun p : ℕ => (p:ℝ) ≤ √(x:ℝ)) ⊆ ⌊√(x:ℝ)⌋₊.primesLE := by
      intro p h
      obtain ⟨h,h'⟩ := mem_filter.mp h
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor h',(hp p h).1⟩
    have ht := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => log p) hs (fun p hp _ =>
      log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le))
    linarith [mul_le_mul_of_nonneg_right (log_le_self (by norm_num : (0:ℝ) ≤ 4)) (sqrt_nonneg (x:ℝ))]
  have h3 : (∑ p ∈ U, if p ≤ x then 1/√(x:ℝ) else 0) ≤ √(x:ℝ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have ht := hcount (U.filter (fun p => p ≤ x)) x xp.le (filter_subset _ U)
      (fun _ h => Nat.cast_le.mpr (mem_filter.mp h).2)
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_self_sqrt xp.le,mul_one]
    exact ht
  change |(∑ p ∈ U, weight p x) + (∑ p ∈ U, weight (p+1) x) - (θ x + θ (x-1))| ≤ _
  unfold θ
  rw [sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := U) (fun p h => primeError p x (hp p h).2 hx)).trans
  rw [sum_add_distrib,sum_add_distrib]
  linarith only [h1,h2,h3]