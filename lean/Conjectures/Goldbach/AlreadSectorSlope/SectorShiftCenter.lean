import Conjectures.Goldbach.AlreadSectorSlope.SectorShiftMain

/-!
# 用一阶主项估计约束移位后的偏差

在小角宽及充分大高度下，尾部首项的非零性给出统一下界。
将第 m−1 阶横导数写成常数项加 s 乘此尾部，再约去纵坐标的公共幂。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton
open MvPolynomial

/-- 各阶横导数共同的点态界。T 包含允许的函数值大小和一个小的高度因子。 -/
def HorizontalBound (P : Poly) (d : ℕ) (x v A T : ℝ) : Prop :=
  ∀ k : ℕ, k ≤ d → |aeval ![x,v] ((pderiv 0)^[k] P)| ≤ A*T*v^k

variable {P : Poly} {a b : ℝ} {m d : ℕ} {c : ℕ → ℕ → ℝ}

/-- 若相对偏差与纵坐标倒数都小，则主项能控制误差。 -/
theorem ShiftExpansion.tail_lower (h : ShiftExpansion P a b m d c) (hd : m < d)
    (k : ℕ) (hk : k ≤ m) :
    ∃ δ V L : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ V ∧ 0 < L ∧
      ∀ s v : ℝ, V ≤ v → |s| ≤ δ*v →
        L*v^(d-m) ≤ |shiftTail d c k m s v| := by
  obtain ⟨C,hC,he⟩ := h.tail_main hd k
  let A := |shiftHead d m k c|
  have hA : 0 < A := abs_pos.mpr (h.head_ne k hk)
  -- 取足够窄的邻域，使常数误差与偏移误差各自至多占主项的四分之一。
  let δ := min 1 (A/(4*C))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := min_le_left _ _
  refine ⟨δ,max 1 δ⁻¹,A/2,hδ,hδ',le_max_left _ _,half_pos hA,?_⟩
  intro s v hv hs
  have hv' := (le_max_left _ _).trans hv
  have hp : 0 < v := zero_lt_one.trans_le hv'
  have hs' : |s| ≤ v := hs.trans (mul_le_of_le_one_left hp.le hδ')
  -- 纵坐标至少为半径参数的倒数，因此常数项也可由 δv 吸收。
  have h₀ : 1 ≤ δ*v := by
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ hδ).mp ((le_max_right _ _).trans hv)
  have h₁ : δ*(4*C) ≤ A := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h₂ : C*(1+|s|) ≤ A/2*v := by
    calc
      _ ≤ C*(δ*v+δ*v) := mul_le_mul_of_nonneg_left (add_le_add h₀ hs) hC.le
      _ = (δ*(4*C))/2*v := by ring
      _ ≤ _ := by gcongr
  have h₃ := (he s v hv' hs').trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
  rw [mul_assoc (A/2),← pow_succ',show d-m-1+1=d-m by omega] at h₃
  -- 用反三角不等式从主项绝对值中扣除误差，仍保留一半下界。
  have h₄ := abs_sub_abs_le_abs_sub (shiftHead d m k c*v^(d-m)) (shiftTail d c k m s v)
  rw [abs_sub_comm,abs_mul,abs_of_nonneg (pow_nonneg hp.le _)] at h₄
  unfold A at *
  linarith

/-- 在移位展开中直接套用横向导数界。 -/
theorem ShiftExpansion.bounded_tail (h : ShiftExpansion P a b m d c)
    {s v A T : ℝ} (bound : HorizontalBound P d (s+a*v+b) v A T) (k : ℕ) (hk : k ≤ d) :
    |shiftTail d c k k s v| ≤ A*T*v^k := by
  -- 把尾和还原成原多项式的横向偏导，直接套用给定的偏导界。
  rw [← h.as_tail]
  exact bound k hk

/-- 对奇偶两个临界情形统一估计 |s|。 -/
theorem ShiftExpansion.center_estimate (h : ShiftExpansion P a b m d c)
    (hm : 1 ≤ m) (hmd : 2*m ≤ d) (A : ℝ) (ha : 0 < A) :
    ∃ δ V C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ V ∧ 0 < C ∧
      ∀ s v T : ℝ, V ≤ v → |s| ≤ δ*v → 1 ≤ T →
      HorizontalBound P d (s+a*v+b) v A T →
      |s| * v^(d-2*m+1) ≤ C*(T+v^(d-2*m)) := by
  -- 选择 m−1 阶偏导，使第 m 行前恰有一个偏移因子 s。
  obtain ⟨δ,V,L,hδ,hδ',hv,hL,hl⟩ := h.tail_lower (by omega) (m-1) (by omega)
  obtain ⟨B,hB,hb⟩ := h.center_bound hm (by omega)
  let r : ℝ := (m-1).descFactorial (m-1)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  refine ⟨δ,V,(A+r*B)/L,hδ,hδ',hv,by positivity,?_⟩
  intro s v T hv' hs ht hh
  have h₁ := hv.trans hv'
  have hp := zero_lt_one.trans_le h₁
  have ht' := zero_lt_one.trans_le ht
  have hd := h.bounded_tail hh (m-1) (by omega)
  rw [shiftTail_step d c (m-1) (m-1) s v (by omega),Nat.sub_add_cancel hm] at hd
  have hb' : |r * shiftRow d c (m-1) v| ≤ r*(B*v^(d-m-1)) := by
    rw [abs_mul,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (hb v h₁) hr
  -- 用完整偏导和第 m−1 行的上界控制其差，再对差中的尾和使用下界。
  have hi : |s| * (L*v^(d-m)) ≤ A*T*v^(m-1) + r*(B*v^(d-m-1)) := by
    refine (mul_le_mul_of_nonneg_left (hl s v hv' hs) (abs_nonneg _)).trans ?_
    rw [← abs_mul]
    have hu := abs_sub_le (r*shiftRow d c (m-1) v + s*shiftTail d c (m-1) m s v) 0
      (r*shiftRow d c (m-1) v)
    rw [add_sub_cancel_left,sub_zero,zero_sub,abs_neg] at hu
    exact hu.trans (add_le_add hd hb')
  -- 约去公共正因子 L 乘 v 的 m−1 次幂，显出奇偶两种次数共用的指数。
  apply le_of_mul_le_mul_left _ (show 0 < L*v^(m-1) by positivity)
  calc
    _ = |s| * (L*v^(d-m)) := by
      rw [show d-m = (m-1)+(d-2*m+1) by omega,pow_add]
      ring
    _ ≤ _ := hi
    _ ≤ (A+r*B)*(T+v^(d-2*m))*v^(m-1) := by
      rw [show d-m-1 = (d-2*m)+(m-1) by omega,pow_add]
      have h₀ : 0 ≤ r*B*T*v^(m-1) := by positivity
      have h₂ : 0 ≤ A*v^(d-2*m)*v^(m-1) := by positivity
      linarith
    _ = _ := by field_simp

end Conjectures.Goldbach.SectorPacking.Newton
