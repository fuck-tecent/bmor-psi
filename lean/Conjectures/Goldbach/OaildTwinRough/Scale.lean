import Mathlib

namespace Conjectures.Goldbach.OaildTwinRough_aux

open Finset Filter Topology
open scoped Classical
noncomputable section

/- A power of two permits the arithmetic of an odd-prime sieve to be
   read off directly from the existing fifth-power primorial. -/
def cut (N : ℕ) : ℕ := 2 ^ (Nat.log 2 (2*N+2) / 4 + 1)
def level (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (501/1000 : ℝ)⌋₊

lemma even_cut (N : ℕ) : Even (cut N) := by
  rw [even_iff_two_dvd, cut, pow_succ]
  exact dvd_mul_left _ _

lemma cut_ge (N : ℕ) : 2 ≤ cut N := by
  unfold cut
  exact le_self_pow₀ (by decide) (by omega)

lemma cut_lower (N : ℕ) : 2*N+2 < cut N ^ 4 := by
  unfold cut
  rw [← pow_mul]
  refine (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le ?_
  apply Nat.pow_le_pow_right (by decide)
  omega

lemma cut_upper {N : ℕ} (hN : 1 ≤ N) : cut N ^ 4 ≤ 64*N := by
  unfold cut
  rw [pow_succ (2:ℕ), mul_pow, ← pow_mul]
  have h := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show Nat.log 2 (2*N+2) / 4 * 4 ≤ Nat.log 2 (2*N+2) by omega)
  have h' := h.trans (Nat.pow_log_le_self 2 (by omega))
  omega

lemma level_tends : Tendsto level atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 501/1000)).comp tendsto_natCast_atTop_atTop)

lemma level_upper (N : ℕ) : (level N : ℝ) ≤ (N:ℝ) ^ (501/1000 : ℝ) :=
  Nat.floor_le (by positivity)

lemma level_lower :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^(5009/10000:ℝ) < (level N:ℝ) := by
  have hgap := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10000)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [hgap.eventually_ge_atTop (3:ℝ), eventually_ge_atTop (1:ℕ)] with N h hn
  change 3 ≤ (N : ℝ)^(1/10000:ℝ) at h
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hNpos : (0:ℝ) < N := by linarith
  have hbig := Real.one_le_rpow hN (by norm_num : (0:ℝ) ≤ 5009/10000)
  have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (N:ℝ)^(5009/10000:ℝ))
  have hf := Nat.lt_floor_add_one ((N:ℝ)^(501/1000:ℝ))
  change (N:ℝ)^(501/1000:ℝ) < (level N:ℝ)+1 at hf
  rw [show (501/1000:ℝ) = 5009/10000 + 1/10000 by norm_num, Real.rpow_add hNpos] at hf
  linarith

lemma cut_asymptotic :
    ∀ᶠ N : ℕ in atTop, (cut N:ℝ) ≤ (N:ℝ)^(2501/10000:ℝ) := by
  have hgap := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2500)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [hgap.eventually_ge_atTop (64:ℝ), eventually_ge_atTop (1:ℕ)] with N h hn
  change 64 ≤ (N : ℝ)^(1/2500:ℝ) at h
  have hNpos : (0:ℝ) < N := by exact_mod_cast hn
  have hh : (cut N:ℝ) ^ (4:ℝ) ≤ (N:ℝ)^(2501/2500:ℝ) := by
    rw [show (2501/2500:ℝ) = 1/2500 + 1 by norm_num, Real.rpow_add hNpos, Real.rpow_one]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h hNpos.le)
    norm_cast
    exact cut_upper hn
  have h' := Real.rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul hNpos.le] at h'
  norm_num at h' ⊢
  exact h'

lemma cut_estimates :
    ∀ᶠ N : ℕ in atTop, cut N < ⌈(level N:ℝ)^(1/(2001/1000:ℝ))⌉₊ ∧
      cut N < level N ∧ (cut N : ℝ) ≤ (N:ℝ)^(26/100:ℝ) ∧
      ((cut N ^ 5 : ℕ) : ℝ) ≤ (N:ℝ)^2 := by
  filter_upwards [cut_asymptotic, level_lower, eventually_ge_atTop (1:ℕ)] with N hy hd hn
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hn' : (0:ℝ) ≤ N := Nat.cast_nonneg _
  refine ⟨Nat.lt_ceil.mpr (hy.trans_lt ?_), Nat.cast_lt (α := ℝ) |>.mp
    (lt_of_le_of_lt (hy.trans ?_) hd), hy.trans ?_, ?_⟩
  · refine lt_of_le_of_lt ?_ (Real.rpow_lt_rpow (by positivity) hd (by norm_num : (0:ℝ) < 1/(2001/1000)))
    rw [← Real.rpow_mul hn']
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  · exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  · exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  · rw [Nat.cast_pow]
    refine le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hy 5) ?_
    rw [← Real.rpow_mul_natCast hn', ← Real.rpow_natCast (N:ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)

end
end Conjectures.Goldbach.OaildTwinRough_aux
