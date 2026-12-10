import Conjectures.Cuts.Task847f14d53a396a2f89b41671

private theorem log_budget (x : ℝ) (hx : (10:ℝ)^12 ≤ x) :
    151200 * (Real.log x)^2 ≤ x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  let s := Real.sqrt x
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = x := Real.sq_sqrt hx0.le
  have hslarge : (1000000:ℝ) ≤ s := by nlinarith only [hs2, hx, hs]
  have hpos : 0 < s/10000 := by linarith only [hslarge]
  have log10 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)
  have l10000 : Real.log 10000 ≤ 36 := by
    calc
      _ = Real.log ((10:ℝ)^4) := by norm_num
      _ = 4*Real.log 10 := by rw [Real.log_pow]; norm_num
      _ ≤ 36 := by linarith only [log10]
  have ly := Real.log_le_sub_one_of_pos hpos
  have ls : Real.log x = 2*(Real.log 10000 + Real.log (s/10000)) := by
    calc
      _ = Real.log (s^2) := by rw [hs2]
      _ = 2*Real.log s := by rw [Real.log_pow]; norm_num
      _ = _ := by rw [← Real.log_mul (by norm_num : (10000:ℝ) ≠ 0) hpos.ne']; congr 2; ring
  have logpos := Real.log_nonneg (show 1 ≤ x by linarith only [hx])
  have bound : Real.log x ≤ s/1000 := by linarith only [ls,l10000,ly,hslarge]
  have sq := pow_le_pow_left₀ logpos bound 2
  nlinarith only [sq, hs2, sq_nonneg (Real.log x)]

theorem Conjectures.Cuts.Taskce5a87307131e600322e7ba4 : ∀ (x1 : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x1 → |∑ x3 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x3 - ↑x1| ≤ ↑x1 / ((8400 : ℝ) * Real.log ↑x1) - (3 : ℝ) * Real.log ↑x1 := by
  intro n hn
  have hx : (10:ℝ)^12 ≤ (n:ℝ) := by exact_mod_cast hn
  have logpos : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith only [hx])
  have B := Conjectures.Cuts.Task847f14d53a396a2f89b41671 n hn
  have budget := log_budget (n:ℝ) hx
  apply B.trans
  apply le_sub_iff_add_le.mpr
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (5/6:ℝ)*(n:ℝ) + 25200*(Real.log (n:ℝ))^2 := by field_simp; ring
    _ ≤ _ := by linarith only [budget]
