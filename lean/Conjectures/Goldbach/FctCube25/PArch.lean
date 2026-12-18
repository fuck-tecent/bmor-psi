import Conjectures.Goldbach.FctCube25.PData

/-!
# 四次覆盖在复嵌入处的统一界

对齐次坐标的模取三分之二次幂，记为 A、B。
所需的是 (A+B)^12 ≤ 2^13 M。按 A 与 B、8B 的关系分段，
分别利用四次式、单项式和两因子乘积，整个证明不需要除以坐标。
-/

noncomputable section

namespace CubeTwentyFive.Price

open OAI.NumberTheory.Beal.Cyclic Real

/-- 高度 H 对应的阿基米德处开销。 -/
def archCost (H : ℝ) : ℝ := H / 12 + log 2 / 12 + log 2

/-- 第一个坐标较小时，四次式中第三个单项的模主导其余两项。 -/
private lemma archSmall {A B M X : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hab : A ≤ B)
    (hx : 27 * B^6 - (A^6 + 18 * A^3 * B^3) ≤ X) (hm : X^2 ≤ 128 * M) :
    (A+B)^12 ≤ 8192 * M := by
  have h₁ : A^3 * B^3 ≤ B^3 * B^3 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA hab 3) (by positivity)
  have h₂ : 8 * B^6 ≤ X := by linarith only [hx, h₁, pow_le_pow_left₀ hA hab 6]
  -- 先取平方，把 X 换成已知的整数高度。
  have h₃ := (pow_le_pow_left₀ (by positivity) h₂ 2).trans hm
  have h₄ := pow_le_pow_left₀ (add_nonneg hA hB) (show A+B ≤ 2*B by linarith) 12
  linarith only [h₃,h₄]

/-- 中间区间的四次不等式因式分解后，各因子非负。 -/
private lemma archMiddle {A B M : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : B ≤ A) (h₂ : A ≤ 8*B) (hc : A^9 * B^3 ≤ M) :
    (A+B)^12 ≤ 8192 * M := by
  have t : 0 ≤ (A-B) * ((11*B-A)*A^2 + 5*A*B^2 + B^3) := by
    have : 0 ≤ 11*B-A := by linarith
    have : 0 ≤ A-B := sub_nonneg.mpr h₁
    positivity
  have q : (A+B)^4 ≤ 16*A^3*B := by linarith only [t]
  have h := pow_le_pow_left₀ (by positivity) q 3
  have m : 0 ≤ M := (show 0 ≤ A^9*B^3 by positivity).trans hc
  linarith only [h,hc,m]

/-- 第一个坐标较大时，两个差因子的模都至少是 A³ 的一半。 -/
private lemma archLarge {A B M U V : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hab : 8*B ≤ A) (hu : A^3 - B^3 ≤ U) (hv : A^3 - 9*B^3 ≤ V)
    (ha : U * V^3 ≤ 64*M) : (A+B)^12 ≤ 8192 * M := by
  have r := pow_le_pow_left₀ (by positivity) hab 3
  have b : 0 ≤ B^3 := by positivity
  have u : A^3/2 ≤ U := by linarith only [r,b,hu]
  have v : A^3/2 ≤ V := by linarith only [r,b,hv]
  have l : 0 ≤ A^3/2 := by positivity
  have cmp := (mul_le_mul u (pow_le_pow_left₀ l v 3) (pow_nonneg l 3)
    (l.trans u)).trans ha
  -- 只需宽松的常数，九分之八的逆次幂仍能被总预算吸收。
  have s := pow_le_pow_left₀ (add_nonneg hA hB) (show A+B ≤ 9/8*A by linarith) 12
  linarith only [cmp,s,pow_nonneg hA 12]

/-- 复数模的三分之二次幂经立方恰为模的平方。 -/
private lemma cubeRootNorm (a : ℂ) : (‖a‖ ^ ((2:ℝ)/3))^3 = ‖a‖^2 := by
  rw [← rpow_mul_natCast (norm_nonneg a)]
  norm_num

/-- 三个代数方程的模长上界蕴含阿基米德处的统一估计，包含重根和零坐标。 -/
theorem arch {a b : ℂ} {M : ℝ} (hm : 1 ≤ M) (hc : ‖a^6*b^2‖ ≤ M)
    (ha : ‖(a^2-b^2)*(a^2-9*b^2)^3‖ ≤ 64*M)
    (hx : ‖(a^4+18*a^2*b^2-27*b^4)^2‖ ≤ 128*M) :
    log (‖a‖^((2:ℝ)/Shape.hex.n) + ‖b‖^((2:ℝ)/Shape.hex.n)) ≤ archCost (log M) := by
  let A := ‖a‖ ^ ((2:ℝ)/3)
  let B := ‖b‖ ^ ((2:ℝ)/3)
  have hA : 0 ≤ A := Real.rpow_nonneg (norm_nonneg _) _
  have hB : 0 ≤ B := Real.rpow_nonneg (norm_nonneg _) _
  have a3 : A^3 = ‖a‖^2 := cubeRootNorm a
  have b3 : B^3 = ‖b‖^2 := cubeRootNorm b
  have h : (A+B)^12 ≤ 8192 * M := by
    -- 模长比不超过一时，使用四次式的反三角不等式。
    rcases le_total A B with hab | hab
    · rw [norm_pow] at hx
      apply archSmall hA hB hab _ hx
      have r := norm_sub_norm_le (27*b^4) (a^4+18*a^2*b^2)
      rw [norm_sub_rev] at r
      have q := norm_add_le (a^4) (18*a^2*b^2)
      simp only [norm_mul, norm_pow, Complex.norm_ofNat] at r q
      rw [show (6:ℕ) = 3*2 by rfl, pow_mul B, pow_mul A, a3, b3]
      linarith only [r,q]
    rcases le_total A (8*B) with hi | hi
    · apply archMiddle hA hB hab hi
      rw [show (9:ℕ) = 3*3 by rfl, pow_mul A, a3, b3, ← pow_mul]
      simpa only [norm_mul,norm_pow] using hc
    · rw [norm_mul, norm_pow] at ha
      apply archLarge hA hB hi _ _ ha
      · rw [a3,b3]
        rw [← norm_pow a, ← norm_pow b]
        exact norm_sub_norm_le _ _
      · rw [a3,b3]
        rw [← norm_pow a, ← norm_pow b, ← Complex.norm_ofNat 9, ← norm_mul]
        exact norm_sub_norm_le _ _
  -- 最后统一取对数。零坐标同时出现时，实对数按定义为零。
  norm_num only [Shape.n, Nat.cast_ofNat]
  change log (A+B) ≤ archCost (log M)
  rcases (add_nonneg hA hB).eq_or_lt with e | ht
  · rw [← e,log_zero,archCost]
    linarith only [log_nonneg hm, log_two_gt_d9]
  have r := log_le_log (pow_pos ht 12) h
  rw [log_pow, log_mul (by norm_num) (by linarith : M ≠ 0),
    show (8192:ℝ) = 2^13 by norm_num, log_pow] at r
  norm_num only [Nat.cast_ofNat] at r
  unfold archCost
  linarith only [r,log_two_gt_d9]

/-- 进入谱估计的高度范围后，开销足以覆盖固定的起始项。 -/
theorem archCap {H : ℝ} (h : 110 ≤ H) : 9 + log 2 / 2 ≤ archCost H := by
  unfold archCost
  linarith only [h,log_two_gt_d9]

/-- 对至多十六个点的谱开销求上界，同时处理空点集的对数。 -/
private lemma budgetCap {r : ℕ} (hr : r ≤ 16) :
    max 0 (log ((Shape.hex.n:ℝ)*r/2) + budget 4) ≤ 2.621 := by
  have b : log ((Shape.hex.n:ℝ)*r/2) ≤ log 24 := by
    by_cases hz : r = 0
    · simpa [hz] using (log_nonneg (show (1:ℝ) ≤ 24 by norm_num))
    norm_num only [Shape.n, Nat.cast_ofNat]
    have h : (r:ℝ) ≤ 16 := by exact_mod_cast hr
    apply log_le_log (by positivity)
    linarith only [h]
  have l : log 24 = log 3 + 3 * log 2 := by
    rw [show (24:ℝ) = 3*2^3 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have d : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
  refine max_le (by norm_num) ?_
  unfold budget
  rw [l] at b
  rw [show (4:ℝ)-1 = 3 by norm_num,d]
  linarith only [b,log_two_lt_d9,log_three_gt_d9]

/-- 将积分高度下界和谱上界合并，给出整数参数化所需的高度截断。 -/
theorem closeCost {H : ℝ} {r : ℕ} (hr : r ≤ 16)
    (h : (H-log 2)/10 - 2*log 2 - (8/3)*log 3 ≤
      archCost H + Shape.hex.delta + max 0 (log ((Shape.hex.n:ℝ)*r/2) + budget 4)) :
    H ≤ 734 * log 2 := by
  have d : Shape.hex.delta = log 3 / 2 := by
    norm_num [Shape.delta,Shape.e,Real.log_sqrt]
  have sum := h.trans (add_le_add_right (budgetCap hr) _)
  rw [d,archCost] at sum
  linarith only [sum,log_two_gt_d9,log_three_lt_d9]

end CubeTwentyFive.Price
