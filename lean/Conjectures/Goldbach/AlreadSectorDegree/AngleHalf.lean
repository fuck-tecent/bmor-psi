import Conjectures.Goldbach.AlreadSectorDegree.AngleInterior

/-!
# 由内侧整格射线和外侧实射线确定一个标准块

在整格基中取内部向量 w 为第一列。第二列的方向选为使正纵坐标朝向待处理的一侧。
通过从第二列减去 w 的适当整数倍，可使第二列严格越过外侧边界。
该变换不改变行列式，而外侧的半平面约束在新坐标中恰为 y ≤ ax，其中 a 为正实数。
-/

namespace Conjectures.Goldbach.SectorPacking.Angle

open Newton

/-- 给出两列整数向量所组成的矩阵。 -/
def columns (w u : Pt) : Frame := ⟨w.1,u.1,w.2,u.2⟩

/-- 外侧边界的带符号有向面积，取符号使其在内侧射线上为正。 -/
noncomputable def boundary (θ : ℝ) (τ : ℤ) (z : Pt) : ℝ := (τ:ℝ)*cut θ z

/-- 由外侧半平面和整向量 w 所在直线的一侧共同截出的闭区域。 -/
def half (θ : ℝ) (τ : ℤ) (w : Pt) : Set Pt :=
  {z | 0 ≤ boundary θ τ z ∧ 0 ≤ -τ*area w z}

variable {w u : Pt} {θ : ℝ} {τ : ℤ}

/-- 按列构造矩阵时，矩阵的行列式就是两列的有向面积。 -/
theorem columns_det (w u : Pt) : (columns w u).det = area w u := by
  simp only [columns,Frame.det,area]
  ring

/-- 边界函数是线性的，在新坐标中的系数可直接由两列上的值读出。 -/
theorem boundary_act (θ : ℝ) (τ : ℤ) (w u z : Pt) :
    boundary θ τ ((columns w u).act z) =
      boundary θ τ w * z.1 + boundary θ τ u * z.2 := by
  simp only [boundary,cut,turn,columns,Frame.act,Int.cast_add,Int.cast_mul]
  ring

/-- 将有向面积写成行列式乘纵坐标，第一列方向的贡献自动抵消。 -/
theorem area_act (w u z : Pt) :
    area w ((columns w u).act z) = area w u * z.2 := by
  simp only [area,columns,Frame.act]
  ring

/-- 保留第一列，选择新的第二列，使行列式为 −τ 且外侧边界函数值严格为负。 -/
theorem second_column (hu : area w u = 1) (hw : 0 < boundary θ τ w) :
    ∃ v : Pt, area w v = -τ ∧ boundary θ τ v < 0 := by
  -- 预先选定方向，再使沿 w 的负向平移超过第二列与边界之间的距离。
  obtain ⟨N,hN⟩ := exists_int_gt (-(τ:ℝ)*boundary θ τ u / boundary θ τ w)
  let v := (columns w u).act (-N,-τ)
  refine ⟨v,?_,?_⟩
  · unfold v
    rw [area_act,hu,one_mul]
  · have h := (div_lt_iff₀ hw).mp hN
    unfold v
    rw [boundary_act]
    simp only [Int.cast_neg]
    linarith

/-- 横向系数为正、纵向系数为负的半平面，与 y ≥ 0 联立即得到标准扇区。 -/
theorem coordinates_inside {p q : ℝ} (hp : 0 < p) (hq : q < 0) (z : Pt) :
    (0 ≤ p*z.1 + q*z.2 ∧ 0 ≤ z.2) ↔ Inside (p/(-q)) z.1 z.2 := by
  have hn : 0 < -q := neg_pos.mpr hq
  unfold Inside
  rw [div_mul_eq_mul_div,le_div_iff₀ hn]
  constructor
  · rintro ⟨hs,hy⟩
    -- 非负的纵坐标只会降低边界函数值，故横坐标也必为非负。
    have hy' : (0:ℝ) ≤ z.2 := by exact_mod_cast hy
    have hx : 0 ≤ p*z.1 := by linarith [mul_nonpos_of_nonpos_of_nonneg hq.le hy']
    refine ⟨?_,hy,by linarith⟩
    exact_mod_cast nonneg_of_mul_nonneg_right hx hp
  · rintro ⟨_,hy,h⟩
    exact ⟨by linarith,hy⟩

/-- 若两列的边界函数值异号，且行列式方向匹配，则矩阵作用前后的区域条件等价。 -/
theorem half_act (ht : τ^2 = 1) (hu : area w u = -τ)
    (hw : 0 < boundary θ τ w) (hv : boundary θ τ u < 0) (z : Pt) :
    (columns w u).act z ∈ half θ τ w ↔
      Inside (boundary θ τ w / (-boundary θ τ u)) z.1 z.2 := by
  change (0 ≤ boundary θ τ ((columns w u).act z) ∧
    0 ≤ -τ*area w ((columns w u).act z)) ↔ _
  rw [boundary_act,area_act,hu,← mul_assoc,neg_mul_neg,← pow_two,ht,one_mul]
  exact coordinates_inside hw hv z

/-- 每个由内侧整格射线切出的半扇区都恰好是某个标准块的整格像。 -/
theorem half_piece (ht : τ = 1 ∨ τ = -1) (hu : area w u = 1)
    (hw : 0 < boundary θ τ w) :
    ∃ (A : Frame) (a : ℝ), A.unit ∧ 0 < a ∧ half θ τ w = piece A a := by
  obtain ⟨v,hv,hn⟩ := second_column hu hw
  let A := columns w v
  let a := boundary θ τ w / (-boundary θ τ v)
  have hA : A.unit := by
    unfold A Frame.unit
    rw [columns_det,hv]
    omega
  have ht' : τ^2 = 1 := by rcases ht with rfl|rfl <;> norm_num
  refine ⟨A,a,hA,div_pos hw (neg_pos.mpr hn),?_⟩
  ext z
  constructor
  · intro hz
    -- 单位行列式保证反解仍是格点，因而实半平面论证没有漏掉任何整数点。
    refine ⟨A.inv.act z,?_,A.right hA z⟩
    apply (half_act ht' hv hw hn _).mp
    exact (A.right hA z).symm ▸ hz
  · rintro ⟨p,hp,rfl⟩
    exact (half_act ht' hv hw hn p).mpr hp

end Conjectures.Goldbach.SectorPacking.Angle
