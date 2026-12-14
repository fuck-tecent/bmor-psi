import Mathlib
import Conjectures.Goldbach.BwBinaryMod3Equidist.Induction
import Conjectures.Goldbach.BwBinaryMod3Equidist.Separation
import Conjectures.Goldbach.BwBinaryMod3Equidist.Residues

namespace BW
open Finset

private lemma first_shift (a M₀ : ℤ) (d : ℕ) (u : ℕ → ℤ) (A : Finset ℕ) :
    e ((a : ℝ) * ((M₀ + ∑ j ∈ A, u j * (2 : ℤ) ^ j : ℤ) : ℝ) / (d : ℝ)) =
      e ((a : ℝ) * M₀ / d) * ∏ j ∈ A, term a d u j := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [sum_insert hi, prod_insert hi, ← add_assoc, add_comm M₀, add_assoc,
      Int.cast_add, mul_add, add_div, e_add, ih, term]
    ring

private lemma first_log (d : ℕ) (hd : 0 < d) :
    ((Nat.log 2 d + 4 : ℕ) : ℝ) ≤ 10 * Real.log (2 * (d:ℝ)) := by
  have htwo : 1/2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h
    linarith only [h]
  have hpow : (2:ℝ) ^ Nat.log 2 d ≤ d := by
    exact_mod_cast Nat.pow_log_le_self 2 hd.ne'
  have hlo := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlo
  have hn := mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) (Nat.log 2 d))
  rw [Real.log_mul (by norm_num) (by positivity)]
  push_cast
  linarith only [hlo, hn, htwo, Nat.cast_nonneg (α := ℝ) (Nat.log 2 d)]

private lemma first_exp (q r : ℝ) (hq : q < 1) (hr : 0 ≤ r) (d : ℕ) (hd : 0 < d) :
    Real.exp (-(1-q) * r / (32 * ((Nat.log 2 d + 4 : ℕ) : ℝ))) ≤
      Real.exp (-((1-q)/320) * r / Real.log (2 * (d : ℝ))) := by
  have hD : 0 < ((Nat.log 2 d + 4 : ℕ) : ℝ) := by positivity
  have hl : 0 < Real.log (2 * (d:ℝ)) := by linarith only [first_log d hd, hD]
  rw [Real.exp_le_exp, div_le_div_iff₀ (by positivity) hl]
  have hh := mul_le_mul_of_nonneg_left (first_log d hd) (mul_nonneg (sub_nonneg.mpr hq.le) hr)
  linarith only [hh]

theorem first_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (h k : ℕ) (M₀ : ℤ) (u : ℕ → ℤ) (d : ℕ) (a : ℤ),
    k ≤ h → 1 ≤ min k (h - k) →
    (∀ j ∈ Finset.Icc 1 h, u j = 1 ∨ u j = -1) →
    Odd d →
    (3 < d ∨ (d = 3 ∧ ((∀ j ∈ Finset.Icc 1 h, u j = 1) ∨ (∀ j ∈ Finset.Icc 1 h, u j = -1)))) →
    Nat.Coprime a.natAbs d →
    ‖((Nat.choose h k : ℂ)⁻¹) * ∑ A ∈ (Finset.Icc 1 h).powersetCard k,
      e ((a : ℝ) * ((M₀ + ∑ j ∈ A, u j * (2 : ℤ) ^ j : ℤ) : ℝ) / (d : ℝ))‖ ≤
      C * Real.exp (-c * (min k (h - k) : ℝ) / Real.log (2 * (d : ℝ))) := by
  obtain ⟨q,hq,hq',hs⟩ := separated
  refine ⟨Real.exp 1, (1-q)/320, Real.exp_pos _, div_pos (sub_pos.mpr hq') (by norm_num), ?_⟩
  intro h k M₀ u d a hk hp hu ho hd hc
  have hd' : 0 < d := by rcases hd with hh | ⟨hh,_⟩ <;> omega
  have hb := block_bound q hq hq' (term a d u) h k (Nat.log 2 d + 4) hk hp (by omega)
    (fun i => e_norm _) (hs d a u h hu ho hd hc)
  have hbin : 0 < (Nat.choose h k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hr : 0 ≤ (min k (h-k) : ℝ) := by
    have hdiff : 0 ≤ (h:ℝ)-k := sub_nonneg.mpr (by exact_mod_cast hk)
    positivity
  simp_rw [first_shift]
  rw [← mul_sum, norm_mul, norm_inv, Complex.norm_natCast, norm_mul, e_norm, one_mul]
  apply (inv_mul_le_iff₀ hbin).mpr
  exact hb.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (first_exp q _ hq' hr d hd') (Real.exp_pos _).le) hbin.le)

end BW

theorem Conjectures.Goldbach.BwBinaryMod3Equidist : (by
  classical
  exact let e : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (h k : ℕ) (M₀ : ℤ) (u : ℕ → ℤ) (d : ℕ) (a : ℤ),
    k ≤ h → 1 ≤ min k (h - k) →
    (∀ j ∈ Finset.Icc 1 h, u j = 1 ∨ u j = -1) →
    Odd d →
    (3 < d ∨ (d = 3 ∧ ((∀ j ∈ Finset.Icc 1 h, u j = 1) ∨ (∀ j ∈ Finset.Icc 1 h, u j = -1)))) →
    Nat.Coprime a.natAbs d →
    ‖((Nat.choose h k : ℂ)⁻¹) * ∑ A ∈ (Finset.Icc 1 h).powersetCard k,
      e ((a : ℝ) * ((M₀ + ∑ j ∈ A, u j * (2 : ℤ) ^ j : ℤ) : ℝ) / (d : ℝ))‖ ≤
      C * Real.exp (-c * (min k (h - k) : ℝ) / Real.log (2 * (d : ℝ)))) ∧
  (∀ d : ℕ, 1 ≤ d → Nat.Coprime d 6 → ∃ C_d c_d : ℝ, 0 < C_d ∧ 0 < c_d ∧
    ∀ (h k : ℕ) (M₀ : ℤ) (u : ℕ → ℤ) (v w : ℤ), k ≤ h → 1 ≤ min k (h - k) →
      (∀ j ∈ Finset.Icc 1 h, u j = 1 ∨ u j = -1) →
      let S := (Finset.Icc 1 h).powersetCard k
      let M : Finset ℕ → ℤ := fun A => M₀ + ∑ j ∈ A, u j * (2 : ℤ) ^ j
      |((S.filter (fun A => (d : ℤ) ∣ (M A - v) ∧ (3 : ℤ) ∣ (M A - w))).card : ℝ) /
          (Nat.choose h k : ℝ) -
        (((S.filter (fun A => (3 : ℤ) ∣ (M A - w))).card : ℝ) / (Nat.choose h k : ℝ)) / (d : ℝ)| ≤
        C_d * Real.exp (-c_d * (min k (h - k) : ℝ)))) := by
  exact ⟨BW.first_bound, BW.fiber BW.first_bound⟩
