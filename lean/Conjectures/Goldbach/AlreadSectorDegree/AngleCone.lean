import Conjectures.Goldbach.AlreadSectorDegree.AngleBasic

/-!
# 以两个行列式刻画小角扇区

对角宽严格介于零和 π 之间的闭扇区，格点属于扇区当且仅当相对于两条边界射线
分别满足相反方向的半平面条件。反向证明对方向参数使用介值定理，再由两端点的符号
确定半径非负。这样不必选取辐角主值，扇区跨越通常的辐角切口时也适用。
-/

namespace Conjectures.Goldbach.SectorPacking.Angle

open Newton Real

/-- 与角 θ 对应的单位向量和给定实向量组成的有向面积。 -/
noncomputable def turn (θ x y : ℝ) : ℝ := cos θ * y - sin θ * x

/-- 在整数格点上计算有向面积，保留两条边界。 -/
noncomputable def cut (θ : ℝ) (z : Pt) : ℝ := turn θ z.1 z.2

/-- 把极坐标代入有向面积，所得值由半径与角差的正弦决定。 -/
theorem cut_polar {z : Pt} {r θ : ℝ}
    (he : ((z.1:ℝ),(z.2:ℝ)) = (r*cos θ,r*sin θ)) (b : ℝ) :
    cut b z = r * sin (θ-b) := by
  obtain ⟨hx,hy⟩ := Prod.mk.inj he
  rw [cut,turn,hx,hy,sin_sub]
  ring

/-- 行列式为零时，点位于对应直线上，有符号半径由正交投影给出。 -/
theorem cut_zero {z : Pt} {θ : ℝ} (hz : cut θ z = 0) :
    ∃ r : ℝ, ((z.1:ℝ),(z.2:ℝ)) = (r*cos θ,r*sin θ) := by
  refine ⟨cos θ * z.1 + sin θ * z.2,?_⟩
  unfold cut turn at hz
  -- 两坐标分别用单位向量的平方和以及横向分量为零的条件化简。
  apply Prod.ext
  · dsimp
    linear_combination -(z.1:ℝ) * cos_sq_add_sin_sq θ - sin θ * hz
  · dsimp
    linear_combination -(z.2:ℝ) * cos_sq_add_sin_sq θ + cos θ * hz

/-- 在宽度小于 π 的闭区间上，两个半平面恰好切出给定角扇区。 -/
theorem slice_small {s t : ℝ} (hst : s < t) (hπ : t-s < π) (z : Pt) :
    z ∈ slice s t ↔ 0 ≤ cut s z ∧ cut t z ≤ 0 := by
  constructor
  · rintro ⟨r,θ,hr,hs,ht,he⟩
    rw [cut_polar he,cut_polar he,← neg_sub t θ,sin_neg]
    exact ⟨mul_nonneg hr (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)),
      mul_nonpos_of_nonneg_of_nonpos hr
        (neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))⟩
  · rintro ⟨hs,ht⟩
    -- 有向面积由非负变为非正，介值定理给出与点共线的区间内方向。
    have hc : Continuous (fun θ => cut θ z) := by unfold cut turn; fun_prop
    obtain ⟨θ,⟨hl,hu⟩,hz⟩ := intermediate_value_Icc' hst.le hc.continuousOn
      (show (0:ℝ) ∈ Set.Icc (cut t z) (cut s z) from ⟨ht,hs⟩)
    obtain ⟨r,he⟩ := cut_zero hz
    refine ⟨r,θ,?_,hl,hu,he⟩
    -- 若方向在左端点，使用右端点的严格角差。其余情形用左端点即可。
    rcases hl.eq_or_lt with rfl|lt
    · rw [cut_polar he,← neg_sub t s,sin_neg,mul_neg,neg_nonpos] at ht
      exact nonneg_of_mul_nonneg_left ht (sin_pos_of_pos_of_lt_pi (by linarith) hπ)
    · rw [cut_polar he] at hs
      exact nonneg_of_mul_nonneg_left hs (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

end Conjectures.Goldbach.SectorPacking.Angle
