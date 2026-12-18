import Conjectures.Goldbach.AlreadSectorSlope.SectorSquareErrors

/-!
# 第 m−2 阶横向导数的精确拆分

把依赖纵坐标的常数行记作 A(v)。主行与两个误差项给出的结果是
|(sv)² + A(v)| 至多为常数乘 T(1+|s|)²。A 是固定多项式除以单项式，
已有同一尺度上的变化估计。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

variable {P : Poly} {a b : ℝ} {m : ℕ} {c : ℕ → ℕ → ℝ}

/-- 二阶分离的纯代数恒等式。 -/
theorem split_square (m : ℕ) (c : ℕ → ℕ → ℝ) (s v : ℝ) (hm : 2 ≤ m) (hp : 0 < v)
    (hh : shiftHead (2*m) m (m-2) c ≠ 0) :
    let k := m-2
    let H := shiftHead (2*m) m k c
    let r := (k.descFactorial k:ℝ)/H
    let J := ((m-1).descFactorial k:ℝ)*shiftRow (2*m) c (m-1) v
    let R := shiftTail (2*m) c k m s v-H*v^m
    H*v^k*((s*v)^2+rowRatio (2*m) c k k r v) =
      shiftTail (2*m) c k k s v - s*J - s^2*R := by
  dsimp only
  -- 连续抽出第 m−2 行和第 m−1 行，后续尾部自然带有 s 的平方因子。
  rw [shiftTail_step (2*m) c (m-2) (m-2) s v (by omega),show m-2+1=m-1 by omega,
      shiftTail_step (2*m) c (m-2) (m-1) s v (by omega),show m-1+1=m by omega]
  -- 把 v 的 m 次幂拆出 v²，与 s² 合成平方主项。
  have he : v^m = v^(m-2)*v^2 := by rw [← pow_add,Nat.sub_add_cancel hm]
  rw [he]
  unfold rowRatio
  field_simp
  ring

/-- 平方偏差由 T 与小量 s 控制。 -/
theorem ShiftExpansion.square_bound (h : ShiftExpansion P a b m (2*m) c)
    (hm : 2 ≤ m) (A K : ℝ) (hA : 0 < A) (hK : 0 < K) :
    ∃ C r : ℝ, 0 < C ∧ ∀ s v T : ℝ, 1 ≤ v → 1 ≤ T → |s| ≤ v → |s| * v ≤ K*T →
      HorizontalBound P (2*m) (s+a*v+b) v A T →
      |(s*v)^2+rowRatio (2*m) c (m-2) (m-2) r v| ≤ C*T*(1+|s|)^2 := by
  let k := m-2
  let H := shiftHead (2*m) m k c
  let r := (k.descFactorial k:ℝ)/H
  -- 取 m−2 阶偏导，使第 m 行恰好贡献平方项，其首系数 H 非零。
  have hH : H ≠ 0 := h.head_ne _ (by unfold k; omega)
  obtain ⟨B,hB,hb⟩ := h.center_bound (by omega) (by omega)
  obtain ⟨D,hD,hd⟩ := h.tail_main (by omega) k
  let t : ℝ := (m-1).descFactorial k
  have ht : 0 ≤ t := Nat.cast_nonneg _
  refine ⟨(A+t*B*K+D*K)/|H|,r,by positivity,?_⟩
  intro s v T hv hT hs hst hbound
  have hp := zero_lt_one.trans_le hv
  have h₁ := hb v hv
  have h₂ := hd s v hv hs
  rw [show 2*m-m=m by omega] at h₁ h₂
  -- 分别记下线性项的系数及从尾部减去最高项后的余量。
  let J := t*shiftRow (2*m) c (m-1) v
  let R := shiftTail (2*m) c k m s v-H*v^m
  have hj : |J| ≤ t*B*v^(m-1) := by
    unfold J
    rw [abs_mul,abs_of_nonneg ht,mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ ht
  have hh := zero_lt_one.trans_le hT
  -- 先将两项误差化到同一尺度，再与完整偏导界一起代入平方恒等式。
  obtain ⟨ej,er⟩ := square_errors m s v T K (t*B) D J R hm hp hh hK
    (mul_nonneg ht hB.le) hD hst hj h₂
  exact square_combine v A (t*B) D K T s _ J R H _ k hp hh hA hH
    (h.bounded_tail hbound k (by unfold k; omega)) ej er (split_square m c s v hm hp hH)

end Conjectures.Goldbach.SectorPacking.Newton
