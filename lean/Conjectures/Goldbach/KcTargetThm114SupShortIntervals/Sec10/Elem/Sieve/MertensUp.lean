import Mathlib
import Conjectures.Goldbach.KcOmegaMertensSmooth.MertensB

/-! Block (d), KTd: the upper bound `∏_{p ≤ z} (1 - 1/p) ≪ 1 / log z` (Mertens), from
`Mertens.prod_one_minus_div_prime_eq` and `Mertens.E₃.abs_le` of
Conjectures.Goldbach.KcOmegaMertensSmooth.MertensB (on main), and its consequence
`∏_{p ≤ z} g(p) ≪ 1 / log² z` for the two-class sieve density `g(2) = 1/2`,
`g(p) = 1 - 2/p`. -/

namespace KcSec10.SieveMertens

open Finset

/-- The primes up to `z`, in the form used by the fundamental sieve. -/
noncomputable def primesUpTo (z : ℝ) : Finset ℕ :=
  (Finset.range (Nat.floor z + 1)).filter Nat.Prime

lemma primesUpTo_eq (z : ℝ) :
    primesUpTo z = (Finset.Ioc 0 (Nat.floor z)).filter Nat.Prime := by
  ext p
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h2.pos, by omega⟩, h2⟩
  · rintro ⟨⟨_, h1⟩, h2⟩
    exact ⟨by omega, h2⟩

lemma mertens_upper : ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 2 ≤ z →
    ∏ p ∈ primesUpTo z, (1 - (1 : ℝ) / p) ≤ C / Real.log z := by
  obtain ⟨C, hC⟩ := Mertens.E₃.abs_le
  refine ⟨Real.exp (-Real.eulerMascheroniConstant) * Real.exp (|C| / Real.log 2),
    by positivity, ?_⟩
  intro z hz
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [primesUpTo_eq, Mertens.prod_one_minus_div_prime_eq (by linarith)]
  apply div_le_div_of_nonneg_right _ hlz.le
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  have h1 := hC z hz
  have h2 : C / Real.log z ≤ |C| / Real.log 2 := by
    calc C / Real.log z ≤ |C| / Real.log z :=
          div_le_div_of_nonneg_right (le_abs_self C) hlz.le
      _ ≤ |C| / Real.log 2 :=
          div_le_div_of_nonneg_left (abs_nonneg C) hl2 (Real.log_le_log (by norm_num) hz)
  linarith [le_abs_self (Mertens.E₃ z)]

/-- The two-class sieve density. -/
noncomputable def gTwo (p : ℕ) : ℝ := if p = 2 then 1 / 2 else 1 - 2 / (p : ℝ)

lemma gTwo_le (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : gTwo p ≤ (1 - (1 : ℝ) / p) ^ 2 := by
  simp only [gTwo, hp2, if_false]
  have : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h : (1 - (1 : ℝ) / p) ^ 2 = 1 - 2 / p + 1 / (p : ℝ) ^ 2 := by field_simp; ring
  rw [h]
  have : 0 ≤ 1 / (p : ℝ) ^ 2 := by positivity
  linarith

lemma gTwo_nonneg (p : ℕ) (hp : p.Prime) : 0 ≤ gTwo p := by
  unfold gTwo
  split_ifs with h
  · norm_num
  · have h3 : (3 : ℝ) ≤ p := by
      have := hp.two_le
      have : 3 ≤ p := by omega
      exact_mod_cast this
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith

/-- `∏_{p ≤ z} g(p) ≤ C / log² z`. -/
lemma mertens_two_upper : ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 2 ≤ z →
    ∏ p ∈ primesUpTo z, gTwo p ≤ C / Real.log z ^ 2 := by
  obtain ⟨C, hC, hM⟩ := mertens_upper
  refine ⟨2 * C ^ 2, by positivity, ?_⟩
  intro z hz
  have h2mem : 2 ∈ primesUpTo z := by
    simp only [primesUpTo, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, Nat.prime_two⟩
    have : 2 ≤ Nat.floor z := Nat.le_floor (by exact_mod_cast hz)
    omega
  have hsplit := Finset.mul_prod_erase (primesUpTo z) gTwo h2mem
  have hsplit' := Finset.mul_prod_erase (primesUpTo z) (fun p => (1 - (1 : ℝ) / p) ^ 2) h2mem
  have hrest : ∏ p ∈ (primesUpTo z).erase 2, gTwo p ≤
      ∏ p ∈ (primesUpTo z).erase 2, (1 - (1 : ℝ) / p) ^ 2 := by
    apply Finset.prod_le_prod₀
    · intro p hp
      exact gTwo_nonneg p (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2
    · intro p hp
      exact gTwo_le p (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2
        (Finset.ne_of_mem_erase hp)
  have hprod_sq : ∏ p ∈ primesUpTo z, (1 - (1 : ℝ) / p) ^ 2 =
      (∏ p ∈ primesUpTo z, (1 - (1 : ℝ) / p)) ^ 2 := Finset.prod_pow _ _ _
  have hP0 : 0 ≤ ∏ p ∈ primesUpTo z, (1 - (1 : ℝ) / p) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp'.one_lt.le
    rw [sub_nonneg, div_le_one (by linarith)]
    exact this
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hM' := hM z hz
  have hsq : (∏ p ∈ primesUpTo z, (1 - (1 : ℝ) / p)) ^ 2 ≤ (C / Real.log z) ^ 2 :=
    pow_le_pow_left₀ hP0 hM' 2
  have hrest0 : 0 ≤ ∏ p ∈ (primesUpTo z).erase 2, (1 - (1 : ℝ) / p) ^ 2 :=
    Finset.prod_nonneg (fun p _ => sq_nonneg _)
  have hg2 : gTwo 2 = 1 / 2 := by simp [gTwo]
  have e2 : ((1 : ℝ) - 1 / ((2 : ℕ) : ℝ)) ^ 2 = 1 / 4 := by norm_num
  rw [← hsplit, hg2]
  rw [← hsplit', e2] at hprod_sq
  calc 1 / 2 * ∏ p ∈ (primesUpTo z).erase 2, gTwo p
      ≤ 1 / 2 * ∏ p ∈ (primesUpTo z).erase 2, (1 - (1 : ℝ) / p) ^ 2 := by linarith
    _ = 2 * (1 / 4 * ∏ p ∈ (primesUpTo z).erase 2, (1 - (1 : ℝ) / p) ^ 2) := by ring
    _ ≤ 2 * (C / Real.log z) ^ 2 := by rw [hprod_sq]; linarith
    _ = 2 * C ^ 2 / Real.log z ^ 2 := by ring

end KcSec10.SieveMertens
