import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log

namespace Fermat519.Analytic
open Real

def low2 : ℚ := 6931471803/10000000000
def high2 : ℚ := 6931471808/10000000000
abbrev tail : ℚ := 1/6000
def log3 {R : Type*} [Field R] (z : R) : R := 2*z+(2/3)*z^3+(2/5)*z^5
def argQ (n : ℕ) : ℚ := (n-(2^n.log2:ℕ))/(n+(2^n.log2:ℕ))
def logLo (n : ℕ) : ℚ := (n.log2:ℚ)*low2+log3 (argQ n)
def logHi (n : ℕ) : ℚ := (n.log2:ℚ)*high2+log3 (argQ n)+tail

private theorem tail_le {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/3) :
    ∑' k : ℕ, (2:ℝ)*(1/(2*((k+3:ℕ):ℝ)+1))*z^(2*(k+3)+1) ≤ (1:ℝ)/6000 := by
  have t : z^2 < 1 := by nlinarith
  have hG := hasSum_geometric_of_lt_one (sq_nonneg z) t
  let C : ℝ := 2*z^7/7
  have hsG := (hG.mul_left C).summable
  have hp (k : ℕ) : 0 ≤ (2:ℝ)*(1/(2*((k+3:ℕ):ℝ)+1))*z^(2*(k+3)+1) := by positivity
  have hle (k : ℕ) : (2:ℝ)*(1/(2*((k+3:ℕ):ℝ)+1))*z^(2*(k+3)+1) ≤
      C * (z^2)^k := by
    have hk : (7:ℝ) ≤ 2*((k+3:ℕ):ℝ)+1 := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]
    have he : z^(2*(k+3)+1) = z^7*(z^2)^k := by rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [he]
    unfold C
    have hh : (1:ℝ)/(2*((k+3:ℕ):ℝ)+1) ≤ 1/7 := one_div_le_one_div_of_le (by norm_num) hk
    nlinarith [mul_le_mul_of_nonneg_right hh
      (show 0 ≤ 2*(z^7*(z^2)^k) by positivity)]
  have hs : Summable (fun k : ℕ => (2:ℝ)*(1/(2*((k+3:ℕ):ℝ)+1))*z^(2*(k+3)+1)) :=
    Summable.of_nonneg_of_le hp hle hsG
  apply (hs.tsum_le_tsum hle hsG).trans
  rw [(hG.mul_left C).tsum_eq]
  have hP : z^7 ≤ (1/3:ℝ)^7 := pow_le_pow_left₀ hz hz' _
  have hQ : z^2 ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ hz hz' _
  unfold C
  rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
  norm_num at hP hQ ⊢
  linarith

private theorem log_between {u : ℝ} (hu : 1 ≤ u) (hu' : u ≤ 2) :
    log3 ((u-1)/(u+1)) ≤ Real.log u ∧
      Real.log u ≤ log3 ((u-1)/(u+1)) + (1:ℝ)/6000 := by
  let z := (u-1)/(u+1)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hu) (by linarith)
  have hz' : z ≤ 1/3 := (div_le_iff₀ (by linarith : 0 < u+1)).mpr (by linarith)
  have h := Real.hasSum_log_one_add (a:=u-1) (sub_nonneg.mpr hu)
  rw [show 1+(u-1)=u by ring, show (u-1)+2=u+1 by ring] at h
  change HasSum (fun k : ℕ => (2:ℝ)*(1/(2*k+1))*z^(2*k+1)) (Real.log u) at h
  let f : ℕ → ℝ := fun k => (2:ℝ)*(1/(2*k+1))*z^(2*k+1)
  have he : (∑ k ∈ Finset.range 3, f k) = log3 z := by
    simp [f, log3, Finset.sum_range_succ]; ring
  have ht := h.summable.sum_add_tsum_nat_add 3
  rw [h.tsum_eq, he] at ht
  have hn : 0 ≤ ∑' k : ℕ, f (k+3) := tsum_nonneg (fun k => by dsimp [f]; positivity)
  have hb := tail_le hz hz'
  change (∑' k : ℕ, f (k+3)) ≤ 1/6000 at hb
  change log3 z ≤ Real.log u ∧ Real.log u ≤ log3 z + 1/6000
  constructor <;> linarith

theorem log_interval {n : ℕ} (hn : 0 < n) :
    0 ≤ (logLo n:ℝ) ∧ (logLo n:ℝ) ≤ log (n:ℝ) ∧ log (n:ℝ) ≤ (logHi n:ℝ) := by
  let a : ℕ := 2^n.log2
  have ha : 0 < (a:ℝ) := by dsimp [a]; positivity
  have hl : a ≤ n := Nat.log2_self_le hn.ne'
  have hh : n < 2*a := by
    have h := Nat.lt_log2_self (n:=n)
    simpa [a, pow_succ, mul_comm] using h
  have h1 : 1 ≤ (n:ℝ)/(a:ℝ) := (le_div_iff₀ ha).mpr (by exact_mod_cast (one_mul a).symm ▸ hl)
  have h2 : (n:ℝ)/(a:ℝ) ≤ 2 := (div_le_iff₀ ha).mpr (by exact_mod_cast hh.le)
  have ha' : (argQ n:ℝ) = ((n:ℝ)/(a:ℝ)-1)/((n:ℝ)/(a:ℝ)+1) := by
    unfold argQ
    push_cast
    have eqA : (a:ℝ) = 2^n.log2 := by simp [a]
    rw [← eqA]
    change ((n:ℝ)-(a:ℝ))/((n:ℝ)+(a:ℝ)) = _
    field_simp
  have hz : 0 ≤ (argQ n:ℝ) := by rw [ha']; exact div_nonneg (sub_nonneg.mpr h1) (by linarith)
  have hb := log_between h1 h2
  rw [← ha'] at hb
  have hlog : log (n:ℝ) = (n.log2:ℝ)*log 2+log ((n:ℝ)/(a:ℝ)) := by
    rw [Real.log_div (by exact_mod_cast hn.ne') ha.ne']
    have e : Real.log (a:ℝ) = (n.log2:ℝ)*Real.log 2 := by
      simp [a, Nat.cast_pow, Real.log_pow]
    linarith
  have eL : (logLo n:ℝ) = (n.log2:ℝ)*low2+log3 (argQ n:ℝ) := by unfold logLo log3; push_cast; rfl
  have eH : (logHi n:ℝ) = (n.log2:ℝ)*high2+log3 (argQ n:ℝ)+1/6000 := by
    unfold logHi log3 tail; push_cast; rfl
  have hz3 : 0 ≤ log3 (argQ n:ℝ) := by unfold log3; positivity
  rw [eL,eH,hlog]
  have hd1 : (low2:ℝ) ≤ Real.log 2 := by norm_num [low2] at *; linarith [Real.log_two_gt_d9]
  have hd2 : Real.log 2 ≤ (high2:ℝ) := by norm_num [high2] at *; linarith [Real.log_two_lt_d9]
  have hn' : 0 ≤ (n.log2:ℝ) := by positivity
  constructor
  · exact add_nonneg (mul_nonneg hn' (by norm_num [low2])) hz3
  constructor
  · exact add_le_add (mul_le_mul_of_nonneg_left hd1 hn') hb.1
  · linarith [mul_le_mul_of_nonneg_left hd2 hn',hb.2]

end Fermat519.Analytic
