import Conjectures.Goldbach.GmxRoughFifthMass.SquarefreeRows
import Conjectures.Goldbach.GmxRoughFifthMass.ExpEnclosure

/-!
A uniform logarithmic cost. The five exceptional primes are paid for
once per support. Above them the ratio p/(p-2) decreases, and the power
comparison at 17 suffices. The stronger slope 21/20 leaves room for
rounding in the medium computation.
-/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Rows
open Finset hiding val
open Real Conjectures.Goldbach.GmxRoughFifthMass.Directed

private def allowance (p : ℕ) : ℕ :=
  (if p = 3 then 2200 else if p = 5 then 912 else if p = 7 then 514
   else if p = 11 then 182 else if p = 13 then 96 else 0) * 10^22

private theorem short_check :
    (List.range 17).all (fun p => decide (3 ≤ p → p.Prime →
      p^20 * Q ≤ (expPos (allowance p)).lo * (p-2)^21)) = true := by
  decide +kernel

private theorem short_log {p : ℕ} (h3 : 3 ≤ p) (hp : p.Prime) (hl : p < 17) :
    20 * log (p : ℝ) - 21 * log ((p : ℝ)-2) ≤ val (allowance p) := by
  have ha := of_decide_eq_true (List.all_eq_true.mp short_check p (List.mem_range.mpr hl)) h3 hp
  have h3' : (3 : ℝ) ≤ p := by exact_mod_cast h3
  have hp' : 0 < (p : ℝ)-2 := by linarith
  have h : (p : ℝ)^20 ≤ val (expPos (allowance p)).lo * ((p : ℝ)-2)^21 := by
    have hcast : (p : ℝ)^20 * Q ≤ ((expPos (allowance p)).lo : ℝ) *
        ((↑(p-2 : ℕ) : ℝ))^21 := by exact_mod_cast ha
    rw [Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_ofNat] at hcast
    rw [val, div_mul_eq_mul_div, le_div_iff₀ Q_pos_real]
    exact hcast
  have he := h.trans (mul_le_mul_of_nonneg_right (expPos_enclosed _).1
    (pow_nonneg hp'.le 21))
  have hlog := Real.log_le_log (by positivity) he
  rw [Real.log_mul (exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  linarith

private theorem long_log {p : ℕ} (hp : 17 ≤ p) :
    20 * log (p : ℝ) - 21 * log ((p : ℝ)-2) ≤ 0 := by
  have hp' : (17 : ℝ) ≤ p := by exact_mod_cast hp
  have h : 0 < (p : ℝ)-2 := by linarith
  have hrat : (p : ℝ) / (p-2) ≤ 17/15 := (div_le_iff₀ h).mpr (by linarith)
  have hk : ((p : ℝ) / (p-2))^20 ≤ (p : ℝ)-2 :=
    (pow_le_pow_left₀ (by positivity) hrat 20).trans
      ((by norm_num : (17/15 : ℝ)^20 ≤ 15).trans (by linarith))
  have hl := Real.log_le_log (by positivity) hk
  rw [Real.log_pow, Real.log_div (by positivity) h.ne'] at hl
  norm_num at hl
  linarith

private theorem allowance_sum (s : Finset ℕ) : (∑ p ∈ s, val (allowance p)) ≤ 40 := by
  have he : (∑ p ∈ s, val (allowance p)) = ∑ p ∈ s with p < 17, val (allowance p) := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro p hp h
    have hl : ¬ p < 17 := fun hl => h (mem_filter.mpr ⟨hp, hl⟩)
    simp [allowance, show p ≠ 3 by omega, show p ≠ 5 by omega, show p ≠ 7 by omega,
      show p ≠ 11 by omega, show p ≠ 13 by omega]
  rw [he]
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (show s.filter (· < 17) ⊆ range 17 from fun _ hp => mem_range.mpr (mem_filter.mp hp).2)
    (fun _ _ _ => val_nonneg _)) ?_
  norm_num [sum_range_succ, allowance, val, Q]

variable {q : ℕ} {s : Finset ℕ} {L : ℝ}

theorem log_d_sharp (hs : s ∈ supports q) :
    log (d s : ℝ) ≤ 21/20 * log (c s) + 2 := by
  have h : (∑ p ∈ s, (20 * log (p : ℝ) - 21 * log ((p : ℝ)-2))) ≤ 40 := by
    refine le_trans (sum_le_sum ?_) (allowance_sum s)
    intro p hp
    rcases lt_or_ge p 17 with hl|hl
    · exact short_log (three_le_of_mem hs hp) (prime_of_mem hs hp) hl
    · exact (long_log hl).trans (val_nonneg _)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← log_d hs, ← log_c hs] at h
  linarith

theorem log_d_le (hs : s ∈ supports q) :
    log (d s : ℝ) ≤ 11/10 * log (c s) + 2 := by
  linarith [log_d_sharp hs, Real.log_nonneg (one_le_c hs)]

theorem log_qd_budget (hq : 0 < q) (hs : s ∈ supports q)
    (hk : log (c s) ≤ L/4 - log (q : ℝ)/2) :
    log ((q : ℝ) * (d s : ℝ)^2) ≤ 21/40 * L + 4 := by
  rw [log_qd_sq hq hs]
  linarith [log_d_sharp hs, Real.log_natCast_nonneg q]

theorem log_qd_le (hq : 0 < q) (hs : s ∈ supports q)
    (hk : log (c s) ≤ L/4 - log (q : ℝ)/2) :
    log ((q : ℝ) * (d s : ℝ)^2) ≤ 55/100 * L + 4 := by
  rw [log_qd_sq hq hs]
  linarith [log_d_le hs, Real.log_natCast_nonneg q]

end Conjectures.Goldbach.GmxRoughFifthMass.Rows
