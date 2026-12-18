import Conjectures.Goldbach.AlreadSectorSlope.SectorDominance

/-!
# 从可比单项式到归一化比值

在两个坐标都超过比较倍数 C 的区域，若某项的两个指数都不小于另一项，
且至少一个严格更大，则它们不可能可比。因此两个可比项的指数次序必相反。
约去共同因子后，剩下 u^k 与 v^n 的比较，由此可将比值 u/v^(n/k) 限制在正紧区间内。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

variable {z : Pt} {e f : Exponent} {C : ℝ} {n k : ℕ}

/-- 调换两个单项式不改变可比关系。 -/
theorem Comparable.symm (h : Comparable z C e f) : Comparable z C f e := ⟨h.2,h.1⟩

/-- 横指数严格增长且纵指数不减时，较大项严格超过较小项的 C 倍。 -/
private theorem step_u (hx : C < z.1) (hy : C < z.2) (hc : 1 ≤ C)
    (hu : e 0 < f 0) (hv : e 1 ≤ f 1) : C*mass z e < mass z f := by
  have hx' : 1 ≤ (z.1:ℝ) := hc.trans hx.le
  have hy' : 1 ≤ (z.2:ℝ) := hc.trans hy.le
  have pos : 0 < mass z e := by
    have ax := zero_lt_one.trans_le hx'
    have ay := zero_lt_one.trans_le hy'
    unfold mass
    positivity
  -- 横坐标本身已经超过比较倍数，增大一个横指数即可得到严格下界。
  refine (mul_lt_mul_of_pos_right hx pos).trans_le ?_
  unfold mass
  rw [← mul_assoc,← pow_succ']
  exact mul_le_mul (pow_le_pow_right₀ hx' hu) (pow_le_pow_right₀ hy' hv)
    (pow_nonneg (zero_le_one.trans hy') _) (pow_nonneg (zero_le_one.trans hx') _)

/-- 纵指数严格增长且横指数不减时，同样得到严格倍数差。 -/
private theorem step_v (hx : C < z.1) (hy : C < z.2) (hc : 1 ≤ C)
    (hu : e 0 ≤ f 0) (hv : e 1 < f 1) : C*mass z e < mass z f := by
  have hx' : 1 ≤ (z.1:ℝ) := hc.trans hx.le
  have hy' : 1 ≤ (z.2:ℝ) := hc.trans hy.le
  have pos : 0 < mass z e := by
    have ax := zero_lt_one.trans_le hx'
    have ay := zero_lt_one.trans_le hy'
    unfold mass
    positivity
  -- 同理，用纵坐标提供一个严格的乘法因子。
  refine (mul_lt_mul_of_pos_right hy pos).trans_le ?_
  unfold mass
  rw [mul_left_comm,← pow_succ']
  exact mul_le_mul (pow_le_pow_right₀ hx' hu) (pow_le_pow_right₀ hy' hv)
    (pow_nonneg (zero_le_one.trans hy') _) (pow_nonneg (zero_le_one.trans hx') _)

/-- 不同的可比单项式在两轴上的指数必按相反次序排列。 -/
theorem Comparable.cross (h : Comparable z C e f)
    (hx : C < z.1) (hy : C < z.2) (hc : 1 ≤ C) (hne : e ≠ f) :
    (e 0 < f 0 ∧ f 1 < e 1) ∨ (f 0 < e 0 ∧ e 1 < f 1) := by
  -- 先比较横指数，再逐一排除纵指数顺序不合的情形。
  rcases lt_trichotomy (e 0) (f 0) with hu|hu|hu
  · exact Or.inl ⟨hu,lt_of_not_ge (fun hv => (step_u hx hy hc hu hv).not_ge h.2)⟩
  · rcases lt_trichotomy (e 1) (f 1) with hv|hv|hv
    · exact ((step_v hx hy hc hu.le hv).not_ge h.2).elim
    -- 若两个指数坐标都相同，按函数外延性两支撑指数相等。
    · apply (hne _).elim
      ext i
      fin_cases i
      · exact hu
      · exact hv
    · exact ((step_v hx hy hc hu.ge hv).not_ge h.1).elim
  · exact Or.inr ⟨hu,lt_of_not_ge (fun hv => (step_u hx hy hc hu hv).not_ge h.1)⟩

/-- 约去共同幂因子，将两项的比较化为两个坐标纯幂的比较。 -/
theorem Comparable.powers (h : Comparable z C e f)
    (hx : 0 < z.1) (hy : 0 < z.2) (hu : e 0 < f 0) (hv : f 1 < e 1) :
    (z.2:ℝ)^(e 1-f 1) ≤ C*(z.1:ℝ)^(f 0-e 0) ∧
    (z.1:ℝ)^(f 0-e 0) ≤ C*(z.2:ℝ)^(e 1-f 1) := by
  -- 按两个坐标分别取较低幂次，构成严格为正的公共因子 W。
  let W := (z.1:ℝ)^(e 0)*(z.2:ℝ)^(f 1)
  have hp : 0 < W := by unfold W; positivity
  have he : mass z e = W*(z.2:ℝ)^(e 1-f 1) := by
    unfold W mass
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le hv.le]
  have hf : mass z f = W*(z.1:ℝ)^(f 0-e 0) := by
    unfold W mass
    rw [mul_right_comm,← pow_add,Nat.add_sub_of_le hu.le]
  -- 两边分别提出 W，再用正性消去它。
  obtain ⟨h₁,h₂⟩ := h
  rw [he,hf,mul_left_comm C] at h₁ h₂
  exact ⟨le_of_mul_le_mul_left h₁ hp,le_of_mul_le_mul_left h₂ hp⟩

/-- 两个纯幂可比时，横纵归一化比值位于 [1/C,C] 中。 -/
theorem ratio_bounds (hk : 0 < k) (hc : 1 ≤ C)
    (hx : 0 < z.1) (hy : 0 < z.2)
    (h₁ : (z.2:ℝ)^n ≤ C*(z.1:ℝ)^k) (h₂ : (z.1:ℝ)^k ≤ C*(z.2:ℝ)^n) :
    (z.1:ℝ)/(z.2:ℝ)^((n:ℝ)/k) ∈ Set.Icc (1/C) C := by
  have hc' : 0 < C := zero_lt_one.trans_le hc
  -- 比值中纵向因子提升到 k 次幂后恰为 v^n。
  have exp : ((z.2:ℝ)^((n:ℝ)/k))^k = (z.2:ℝ)^n := by
    rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity),
      Real.rpow_natCast]
  -- 用 C ≤ C^k 放宽两侧常数，从而不必在端点引入根式。
  have hcK := le_self_pow₀ hc hk.ne'
  constructor
  · apply (div_le_div_iff₀ hc' (by positivity)).mpr
    rw [one_mul]
    apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
    rw [exp,mul_pow,mul_comm]
    exact h₁.trans (mul_le_mul_of_nonneg_right hcK (by positivity))
  · apply (div_le_iff₀ (by positivity)).mpr
    apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
    rw [mul_pow,exp]
    exact h₂.trans (mul_le_mul_of_nonneg_right hcK (by positivity))

/-- 把正整数之比约成既约分数，分子和分母各自不增，实数比值保持不变。 -/
theorem fraction_reduce (hn : 0 < n) (hk : 0 < k) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ Nat.Coprime p q ∧ p ≤ n ∧ q ≤ k ∧
      (n:ℝ)/k = (p:ℝ)/q := by
  -- 先提出最大公因数，再同时消去分子分母中的公共因子。
  obtain ⟨p,q,hcp,hp,hq⟩ := Nat.exists_coprime n k
  have hg := Nat.gcd_pos_of_pos_left k hn
  have pp : 0 < p := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at hp; omega)
  have pq : 0 < q := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at hq; omega)
  refine ⟨p,q,pp,pq,hcp,hp.symm ▸ ?_,hq.symm ▸ ?_,?_⟩
  · exact Nat.le_mul_of_pos_right p hg
  · exact Nat.le_mul_of_pos_right q hg
  · have hp' : (n:ℝ) = p*(n.gcd k:ℝ) := by exact_mod_cast hp
    have hq' : (k:ℝ) = q*(n.gcd k:ℝ) := by exact_mod_cast hq
    rw [hp',hq',mul_div_mul_right _ _ (by positivity)]

end Conjectures.Goldbach.SectorPacking.Newton
