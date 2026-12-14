import Mathlib

namespace TijdemanApproximation
open Real

structure ShiftData where
  p : ℕ
  q : ℕ
  x : ℕ
  y : ℕ
  r : ℕ
  s : ℕ
  hp : 3 ≤ p
  hq : 3 ≤ q
  hx : 2 ≤ x
  hy : 2 ≤ y
  hr : p ≤ r
  hs : q ≤ s
  hpow : x^p = y^q + 1
  hleft : p*(x-1) = r^q
  hright : q*(y+1) = s^p

namespace ShiftData

theorem logs (d : ShiftData) :
    ∃ T : ℝ, 1 ≤ 4*T ∧ log d.x = d.q*T ∧
      d.p*T ≤ log (d.y+1 : ℝ) ∧ log (d.y+1 : ℝ) ≤ d.p*T+1 ∧
      log d.r ≤ 2*T ∧ log d.s ≤ 10*T := by
  obtain ⟨p,q,x,y,r,s,hp,hq,hx,hy,hr,hs,he,hl,hright⟩ := d
  dsimp only
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hqr : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hyr : (2 : ℝ) ≤ y := by exact_mod_cast hy
  have hrr : (p : ℝ) ≤ r := by exact_mod_cast hr
  have hss : (q : ℝ) ≤ s := by exact_mod_cast hs
  have hp₀ : (0 : ℝ) < p := by linarith
  have hq₀ : (0 : ℝ) < q := by linarith
  have hx₀ : (0 : ℝ) < x := by linarith
  have hy₀ : (0 : ℝ) < y := by linarith
  have hr₀ : (0 : ℝ) < r := hp₀.trans_le hrr
  have hs₀ : (0 : ℝ) < s := hq₀.trans_le hss
  have hpLog : 1/2 ≤ log (p:ℝ) := by
    have h := log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : (2:ℝ) ≤ p)
    linarith [log_two_gt_d9]
  have hrLog := log_le_log hp₀ hrr
  have hsLog := log_le_log hq₀ hss
  have hLreal : (p:ℝ) * ((x:ℝ)-1) = (r:ℝ)^q := by
    have hh := congrArg (Nat.cast (R := ℝ)) hl
    push_cast [Nat.cast_sub (by omega : 1 ≤ x)] at hh
    exact hh
  have hRreal : (q:ℝ) * ((y:ℝ)+1) = (s:ℝ)^p := by exact_mod_cast hright
  have hL := congrArg log hLreal
  rw [log_mul hp₀.ne' (by linarith), log_pow] at hL
  have hR := congrArg log hRreal
  rw [log_mul hq₀.ne' (by linarith), log_pow] at hR
  have hlx := log_le_log (by linarith : 0 < (x:ℝ)-1) (by linarith : (x:ℝ)-1 ≤ x)
  have hdy := log_le_log (by linarith : 0 < (y:ℝ)+1) (by linarith : (y:ℝ)+1 ≤ 2*y)
  rw [log_mul (by norm_num) hy₀.ne'] at hdy
  have hU : x^p ≤ (y+1)^q := by
    rw [he]; exact Nat.pow_lt_pow_left (Nat.lt_succ_self y) (by omega)
  have hV : y^q ≤ x^p := by omega
  have hU' := log_le_log (pow_pos hx₀ p) (show (x:ℝ)^p ≤ ((y:ℝ)+1)^q by exact_mod_cast hU)
  have hV' := log_le_log (pow_pos hy₀ q) (show (y:ℝ)^q ≤ (x:ℝ)^p by exact_mod_cast hV)
  rw [log_pow,log_pow] at hU' hV'
  let T := log (x:ℝ)/(q:ℝ)
  have hT : log (x:ℝ) = q*T := by dsimp [T]; field_simp
  have hLow : (p:ℝ)*T ≤ log ((y:ℝ)+1) := by
    apply (mul_le_mul_iff_right₀ hq₀).mp
    rw [hT] at hU'; linarith only [hU']
  have hHigh : log ((y:ℝ)+1) ≤ p*T+1 := by
    apply (mul_le_mul_iff_right₀ hq₀).mp
    have hh := mul_le_mul_of_nonneg_left hdy hq₀.le
    have hh' := mul_le_mul_of_nonneg_left (le_of_lt log_two_lt_d9) hq₀.le
    rw [hT] at hV'
    linarith only [hh,hh',hV',hq₀]
  have ht : 1 ≤ 4*T := by
    apply (mul_le_mul_iff_right₀ hq₀).mp
    have hab := mul_le_mul_of_nonneg_left (hpLog.trans hrLog)
      (show (0:ℝ) ≤ (q:ℝ)-1 by linarith)
    rw [hT] at hlx
    nlinarith only [hab,hlx,hL,hrLog,hqr]
  have hrBound : log (r:ℝ) ≤ 2*T := by
    by_contra! h
    have hb := mul_lt_mul_of_pos_left h (show (0:ℝ) < (q:ℝ)-1 by linarith)
    have hqT := mul_nonneg (by linarith : (0:ℝ) ≤ (q:ℝ)-2) (by linarith : 0 ≤ T)
    rw [hT] at hlx
    nlinarith only [hb,hqT,hlx,hL,hrLog]
  have hsBound : log (s:ℝ) ≤ 10*T := by
    by_contra! h
    have hb := mul_lt_mul_of_pos_left h (show (0:ℝ) < (p:ℝ)-1 by linarith)
    have hpT := mul_nonneg (by linarith : (0:ℝ) ≤ (p:ℝ)-2) (by linarith : 0 ≤ T)
    nlinarith only [hb,hpT,hR,hsLog,hHigh,ht]
  exact ⟨T,ht,hT,hLow,hHigh,hrBound,hsBound⟩

end ShiftData
end TijdemanApproximation
