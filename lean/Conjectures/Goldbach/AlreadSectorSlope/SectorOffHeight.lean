import Conjectures.Goldbach.AlreadSectorSlope.SectorDiagonal
import Mathlib.Tactic.FieldSimp

/-!
# 非对角项迫使纵坐标具有多项式上界

若低阶行出现严格高于行号的纵向幂，第 i 阶导数的下界和横向偏导估计可消去
一切共同因子。最后把误差指数选得足够小，就能从该上界中消除右侧的高度因子。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton
variable {P : Poly} {a b : ℝ} {m d : ℕ} {c : ℕ → ℕ → ℝ}

/-- 求导并消去纵坐标的 i 次幂，给出只依赖导数界的多项式上界。 -/
theorem ShiftExpansion.off_height (h : ShiftExpansion P a b m d c)
    (off : ∃ i j, i < j ∧ c i j ≠ 0) (hd : 1 ≤ d) (A K : ℝ) (ha : 0 < A) (hk : 1 ≤ K) :
    ∃ B V : ℝ, 0 < B ∧ 1 ≤ V ∧ ∀ s v T : ℝ, V ≤ v → 1 ≤ T →
      |s| * v ≤ K*T → HorizontalBound P d (s+a*v+b) v A T → v ≤ B*T^d := by
  -- 取最后一个含有超过对角线的非零项的行号 i，使该行有下界而更高行可统一估计。
  obtain ⟨i,hi,⟨j,hij,hij'⟩,hz⟩ := h.last_row off
  obtain ⟨E,V,hE,hV,he⟩ := h.lower hij hij'
  obtain ⟨C,hC,hc⟩ := diagonal_tail d i c hz
  let r := (i.descFactorial i:ℝ)
  have hr : 0 < r := by unfold r; rw [Nat.descFactorial_self]; positivity
  have hk' := zero_lt_one.trans_le hk
  refine ⟨(A+C*K^d)/(r*E),V,by positivity,hV,?_⟩
  intro s v T hv ht hs hh
  have hv' := hV.trans hv
  have hp := zero_lt_one.trans_le hv'
  have ht' := zero_lt_one.trans_le ht
  -- 对第 i 阶偏导分离首行，原来的偏导界和尾部界分别控制两部分。
  have h₁ := h.bounded_tail hh i hi
  rw [shiftTail_step d c i i s v hi] at h₁
  have h₂ := hc s v (K*T) hv' (one_le_mul_of_one_le_of_one_le hk ht) hs
  -- 由三角不等式，首行的绝对值不超过完整偏导与余下尾部的绝对值之和。
  have h₃ : r*(E*v^(i+1)) ≤ A*T*v^i+C*(K*T)^d*v^i := by
    refine (mul_le_mul_of_nonneg_left (he v hv) hr.le).trans ?_
    rw [← abs_of_pos hr,← abs_mul]
    have hl := abs_sub_le (r*shiftRow d c i v+s*shiftTail d c i (i+1) s v) 0
      (s*shiftTail d c i (i+1) s v)
    rw [add_sub_cancel_right,sub_zero,zero_sub,abs_neg] at hl
    exact hl.trans (add_le_add h₁ h₂)
  have h₄ : T ≤ T^d := by simpa using pow_le_pow_right₀ ht hd
  -- 约去两边的 v 的 i 次幂，首行下界多出的一次幂正好给出纵坐标上界。
  apply le_of_mul_le_mul_left _ (show 0 < r*E*v^i by positivity)
  calc
    _ = r*(E*v^(i+1)) := by rw [pow_succ]; ring
    _ ≤ _ := h₃
    _ ≤ A*T^d*v^i+C*(K*T)^d*v^i := by gcongr
    _ = _ := by rw [mul_pow]; field_simp

/-- 在固定高度的正幂与 N 之间建立一致比较，用于后面的无理数间距。 -/
theorem box_power_saving (d : ℕ) (hd : 1 ≤ d) (η Y N B : ℝ)
    (hex : (12*η+η)*d ≤ 1) (hy : 1 ≤ Y) (hn : 1 ≤ N) (hb : 0 < B)
    (h : Y ≤ B*(N*Y^η)^d) : Y^(12*η) ≤ (B+1)*N := by
  have hp := zero_lt_one.trans_le hy
  have hN := zero_lt_one.trans_le hn
  have h₁ : B ≤ (B+1)^d := by
    have hB : 1 ≤ B+1 := by linarith
    exact (lt_add_one B).le.trans (by simpa using pow_le_pow_right₀ hB hd)
  -- 先保留 Y 的 η 次幂，把两边同升至 d 次，左侧由指数条件控制在 Y 以内。
  have h₂ : (Y^(12*η)*Y^η)^d ≤ ((B+1)*N*Y^η)^d := by
    rw [← Real.rpow_add hp,← Real.rpow_mul_natCast hp.le,mul_assoc (B+1),mul_pow (B+1)]
    have h₀ := Real.rpow_le_rpow_of_exponent_le hy hex
    rw [Real.rpow_one] at h₀
    exact h₀.trans (h.trans (mul_le_mul_of_nonneg_right h₁ (by positivity)))
  -- 利用非负数上正整数次幂的单调性，再约去两边共有的正因子。
  exact le_of_mul_le_mul_right
    ((pow_le_pow_iff_left₀ (by positivity) (by positivity) (show d ≠ 0 by omega)).mp h₂)
    (Real.rpow_pos_of_pos hp η)

end Conjectures.Goldbach.SectorPacking.Newton
