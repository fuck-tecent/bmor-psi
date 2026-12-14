import Mathlib
namespace KcShift95
noncomputable def auxHeight (x : ℝ) : ℕ := 2 ^ Nat.log 2 ⌊x⌋₊

/-- Use a power-of-two height comparable to x, not the exponentially oversized old carrier. -/
lemma auxHeight_bounds {x : ℝ} (hx : 2 ≤ x) :
    1 ≤ auxHeight x ∧ (auxHeight x : ℝ) ≤ x ∧ x < 4 * (auxHeight x : ℝ) := by
  have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hpow := Nat.pow_log_le_self 2 (by omega : ⌊x⌋₊ ≠ 0)
  have hsucc := Nat.lt_pow_succ_log_self (by norm_num : 1 < (2:ℕ)) ⌊x⌋₊
  rw [pow_succ] at hsucc
  have hH : 1 ≤ auxHeight x := Nat.one_le_pow _ _ (by norm_num)
  have hHn : auxHeight x ≤ ⌊x⌋₊ := hpow
  have hnH : (⌊x⌋₊:ℝ) < 2*(auxHeight x:ℝ) := by
    have ht : ⌊x⌋₊ < 2*auxHeight x := by dsimp [auxHeight]; omega
    exact_mod_cast ht
  have hfloor := Nat.lt_floor_add_one x
  have hHr : (1:ℝ) ≤ auxHeight x := by exact_mod_cast hH
  have hHrX : (auxHeight x : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hHn
  refine ⟨hH,hHrX.trans (Nat.floor_le (by linarith)),?_⟩
  linarith

lemma odd_prime_not_dvd_auxHeight (x : ℝ) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ¬ p ∣ auxHeight x := by
  intro hd
  have h2 : p ∣ 2 := hp.dvd_of_dvd_pow hd
  have h := Nat.le_of_dvd (by norm_num : 0 < (2:ℕ)) h2
  omega

lemma auxHeight_log_bounds {x : ℝ} (hx : 2 ≤ x) :
    Real.log x-Real.log 4 < Real.log (auxHeight x:ℝ) ∧
    Real.log (auxHeight x:ℝ) ≤ Real.log x := by
  obtain ⟨hH,hHx,hxH⟩ := auxHeight_bounds hx
  have hH0 : (0:ℝ) < auxHeight x := by exact_mod_cast (by omega : 0 < auxHeight x)
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_lt_log hx0 hxH
  rw [Real.log_mul (by norm_num) hH0.ne'] at hlog
  exact ⟨by linarith,Real.log_le_log hH0 hHx⟩

lemma auxHeight_tendsto : Filter.Tendsto auxHeight Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro n
  filter_upwards [Filter.eventually_ge_atTop (max 2 (4*(n:ℝ)))] with x hx
  have h2 : 2 ≤ x := (le_max_left _ _).trans hx
  have h4 : 4*(n:ℝ) ≤ x := (le_max_right _ _).trans hx
  have hH := (auxHeight_bounds h2).2.2
  have : (n:ℝ) ≤ (auxHeight x:ℝ) := by linarith
  exact_mod_cast this

/-- Mark lower bounds transfer without losing B since the carrier lies below x. -/
lemma lower_mark_transfer {x B ell : ℝ} (hx : 4 ≤ x) (hB : 0 ≤ B)
    (hell : B*Real.log (Real.log x) ≤ ell) :
    B*Real.log (Real.log (auxHeight x:ℝ)) ≤ ell := by
  have hfloor : 4 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hlog2 : 2 ≤ Nat.log 2 ⌊x⌋₊ := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hfloor
  have hH4 : 4 ≤ auxHeight x := by
    dsimp [auxHeight]
    calc 4 = 2^2 := by norm_num
         _ ≤ 2^(Nat.log 2 ⌊x⌋₊) := Nat.pow_le_pow_right (by norm_num) hlog2
  have hH1 : (1:ℝ) < auxHeight x := by exact_mod_cast (by omega : 1 < auxHeight x)
  have hl0 : 0 < Real.log (auxHeight x:ℝ) := Real.log_pos hH1
  have hl := (auxHeight_log_bounds (by linarith : 2 ≤ x)).2
  exact (mul_le_mul_of_nonneg_left (Real.log_le_log hl0 hl) hB).trans hell
end KcShift95
