import Mathlib

namespace LargeLoss

open Finset

theorem count (s : Finset ℕ) (Y : ℕ)
    (h : ∀ p ∈ s, p.Prime ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ Y ∧ p ∣ 5^m-1) :
    (s.card : ℝ) ≤ 3 * (Y : ℝ)^2 := by
  let A : ℕ := ∏ m ∈ Icc 1 Y, (5^m - 1 : ℕ)
  have hA : 0 < A := by
    apply prod_pos
    intro m hm
    exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by have := (mem_Icc.mp hm).1; omega))
  have hdiv : (∏ p ∈ s, p) ∣ A := by
    apply prod_primes_dvd _ (fun p hp => (h p hp).1.prime)
    intro p hp
    obtain ⟨m, hm, hmY, hpm⟩ := (h p hp).2
    exact hpm.trans (dvd_prod_of_mem (fun i : ℕ => (5^i-1 : ℕ)) (mem_Icc.mpr ⟨hm, hmY⟩))
  have hcard : s.card ≤ 3 * Y^2 := by
    apply (pow_le_pow_iff_right₀ (show 1 < (2 : ℕ) by decide)).mp
    calc
      2^s.card = ∏ _p ∈ s, (2 : ℕ) := by rw [prod_const]
      _ ≤ ∏ p ∈ s, p := prod_le_prod (fun p hp => (h p hp).1.two_le)
      _ ≤ A := Nat.le_of_dvd hA hdiv
      _ ≤ ∏ _m ∈ Icc 1 Y, (5^Y : ℕ) := by
        refine prod_le_prod ?_
        intro m hm
        exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (mem_Icc.mp hm).2)
      _ = 5^(Y^2) := by rw [prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul, sq]
      _ ≤ (2^3)^(Y^2) := Nat.pow_le_pow_left (by decide) _
      _ = 2^(3*Y^2) := (pow_mul _ _ _).symm
  exact_mod_cast hcard

end LargeLoss

namespace LargeLoss

theorem bound (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ X : ℕ, N ≤ X → 2 ≤ X ∧
    3 * (Real.sqrt (X : ℝ) / Real.log X)^2 ≤
      ε * (((Finset.Icc 2 X).filter Nat.Prime).card : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp (3 / (ε * Real.log 2)))
  refine ⟨max 4 M, fun X hX => ⟨by omega, ?_⟩⟩
  have hX4 : 4 ≤ X := by omega
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlarge : 3 ≤ Real.log X * (ε * Real.log 2) := by
    apply (div_le_iff₀ (mul_pos hε h₂)).mp
    apply Real.exp_le_exp.mp
    rw [Real.exp_log (by positivity : 0 < (X : ℝ))]
    exact hM.le.trans (by exact_mod_cast (show M ≤ X by omega))
  rw [← Nat.primesLE_eq_filter_Icc_two, Nat.primesLE_card_eq_primeCounting]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Chebyshev.pi_ge_of_four_le hX4) hε.le)
  rw [div_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (Real.log X * (ε * Real.log 2)) * ((X : ℝ) / Real.log X ^ 2) :=
      mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = _ := by field_simp

end LargeLoss

theorem Conjectures.Erdos.Beal55LargeLoss : (by
  classical
  exact
    let primes := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
    let ok := fun p : ℕ => p % 3 = 2 ∧ (p % 5 = 2 ∨ p % 5 = 3)
    let bad := fun (p r : ℕ) => r.Prime ∧ 7 ≤ r ∧ r ∣ p-1 ∧
      (5 : ZMod p) ^ ((p-1)/r) = 1
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    (((primes X).filter (fun p => 7 ≤ p ∧ ok p ∧
      ∃ r : ℕ, bad p r ∧ Real.sqrt X * Real.log X < (r : ℝ))).card : ℝ) ≤
      ε * ((primes X).card : ℝ)) := by
  classical
  intro primes ok bad ε hε
  obtain ⟨N, hN⟩ := LargeLoss.bound ε hε
  refine ⟨N, fun X hX => ?_⟩
  obtain ⟨h2, hb⟩ := hN X hX
  have h1 : 1 < (X : ℝ) := by exact_mod_cast show 1 < X by omega
  have hl := Real.log_pos h1
  have hs := Real.sqrt_pos_of_pos (show (0 : ℝ) < X by linarith)
  let Y := ⌊Real.sqrt (X : ℝ) / Real.log X⌋₊
  refine le_trans (LargeLoss.count _ Y ?_) (le_trans ?_ hb)
  · intro p hp
    obtain ⟨hp', hp7, _, r, ⟨_, hr, hd, he⟩, hlarge⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi, hprime⟩ := Finset.mem_filter.mp hp'
    have hpX := (Finset.mem_Icc.mp hi).2
    let m := (p-1)/r
    have hm : m * r = p-1 := Nat.div_mul_cancel hd
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hm; omega
    refine ⟨hprime, m, hm0, Nat.le_floor ?_, ?_⟩
    · apply (le_div_iff₀ hl).mpr
      apply le_of_mul_le_mul_right _ hs
      calc
        (m:ℝ) * Real.log X * Real.sqrt X = m * (Real.sqrt X * Real.log X) := by ring
        _ ≤ (m:ℝ) * r := mul_le_mul_of_nonneg_left hlarge.le (by positivity)
        _ = ((p-1 : ℕ):ℝ) := by exact_mod_cast hm
        _ ≤ X := by exact_mod_cast show p-1 ≤ X by omega
        _ = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt (by positivity)).symm
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (show 1 ≤ 5^m by exact Nat.one_le_pow _ _ (by decide)),
        Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero]
      exact he
  · have hf : (Y:ℝ) ≤ Real.sqrt X / Real.log X := Nat.floor_le (by positivity)
    gcongr
