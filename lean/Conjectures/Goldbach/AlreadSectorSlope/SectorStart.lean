import Conjectures.Goldbach.AlreadSectorSlope.SectorStartSide
import Conjectures.Goldbach.AlreadSectorSlope.SectorCountEquiv

/-!
# 从初始方向覆盖到高次计数定理

最高齐次层的方向参数属于闭区间 [0,s]。有理方向用两侧线性换元，
无理根按局部分类处理，非根附近直接使用函数值的最高次下界。
对闭区间取有限子覆盖，再把两条坐标轴并入例外曲线。
最后交换回原坐标，得到整数双射问题所需的曲线外计数结论。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

variable {P : Poly} {s a : ℝ} {K : ℕ}

/-- 初始非根方向上，函数值至少按纵坐标三次增长，可直接应用双曲线估计。 -/
theorem Initial.nonroot (h : Initial P s) (ha : 0 < a)
    (hr : ¬ (asReal (face P 1 1 P.totalDegree 0)).IsRoot a) :
    Near P (start s) 1 a := by
  -- 非根处的重数为零，零阶偏导下界即函数值的下界。
  obtain ⟨δ,V,c,hd,hv,hc,low⟩ := h.top.lower_v one_pos one_pos ha.ne'
    (Polynomial.rootMultiplicity_eq_zero hr).symm
  simp only [Nat.cast_one,div_one,Nat.cast_zero,sub_zero,Function.iterate_zero_apply,
    Real.rpow_one,Real.rpow_natCast] at low
  refine ⟨δ,V,hd,hv,hyper_sparse _ _ ⟨(a+δ)^6/c^5,by positivity,?_⟩⟩
  rintro z ⟨_,hx,hy,hi⟩
  have hY := hv.trans hy
  have hY' := zero_lt_one.trans_le hY
  have hy' : 0 < z.2 := by exact_mod_cast hY'
  rw [Real.rpow_one] at hi
  have lb := low (z.1:ℝ) z.2 hy hi
  rw [real_value_pair] at lb
  -- 方向宽度给出 u ≤ (a+δ)v，总次数至少三则给出 v³ 的控制。
  have le : (z.1:ℝ) ≤ (a+δ)*z.2 := (div_le_iff₀ hY').mp (by linarith [(abs_lt.mp hi).2])
  have lb' : (z.2:ℝ)^3 ≤ |(value P z:ℝ)|/c := by
    rw [le_div_iff₀ hc,mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY h.degree) hc.le).trans lb
  refine ⟨hx,hy',?_⟩
  -- 将乘积六次幂先控制在常数乘 v^12 以下，再用 v^12 ≤ v^15。
  calc
    ((z.1:ℝ)*z.2)^6 ≤ ((a+δ)*z.2*z.2)^6 := by gcongr
    _ = (a+δ)^6 * (z.2:ℝ)^12 := by ring
    _ ≤ (a+δ)^6 * ((z.2:ℝ)^3)^5 := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY (by decide)) (by positivity)
    _ ≤ (a+δ)^6 * (|(value P z:ℝ)|/c)^5 := by gcongr
    _ = _ := by rw [div_pow,div_mul_eq_mul_div,mul_div_assoc]

/-- 在闭方向区间内，分别处理有理方向、无理根与无理非根。 -/
theorem Initial.near (h : Initial P s) (B : Branches) (ha : 0 ≤ a) (hs : a ≤ s) :
    Near P (start s) 1 a := by
  by_cases irr : Irrational a
  -- 无理方向在区间内必严格为正，可区分是否为最高齐次层的根。
  · have ha' : 0 < a := lt_of_le_of_ne ha irr.ne_zero.symm
    by_cases hr : (asReal (face P 1 1 P.totalDegree 0)).IsRoot a
    · have near := B.classify h.rich h.top one_pos one_pos le_rfl (by decide) ha' hr
        (fun _ => by simpa using irr) rfl (Or.inr ⟨rfl,rfl,h.degree⟩)
      rw [Nat.cast_one,div_one] at near
      exact near.mono (Set.subset_univ _)
    · exact h.nonroot ha' hr
  · exact h.rational B ha hs irr

/-- 合并方向参数区间上的有限覆盖和两条坐标轴，获得整个初始扇区的曲线外上界。 -/
theorem Initial.sparse (h : Initial P s) (B : Branches) : OffSparse P (start s) := by
  -- 先去掉纵坐标为零的点，便于应用按比值组织的紧区间覆盖。
  let U : Set Pt := {z ∈ start s | 0 < z.2}
  have all (a : ℝ) (ha : a ∈ Set.Icc 0 s) : Near P U 1 a :=
    (h.near B ha.1 ha.2).mono (fun _ hu => hu.1)
  -- 两轴各由一个非零线性多项式处理。
  have sides := (axis_line P 0 0).union (axis_line P 1 0)
  have hs := slice_sparse 1 0 s (S := U) (fun _ hu => hu.2) all
  refine (sides.union hs).mono ?_
  intro z hz
  obtain ⟨hx,hy,hxy⟩ := hz
  rcases hx.eq_or_lt with he|hx
  · exact Or.inl (Or.inl he.symm)
  rcases hy.eq_or_lt with he|hy
  · exact Or.inl (Or.inr he.symm)
  -- 正象限内比值 u/v 自动属于 [0,s]。
  refine Or.inr ⟨⟨⟨hx.le,hy.le,hxy⟩,hy⟩,hx,?_⟩
  rw [Real.rpow_one]
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr hxy⟩

/-- 将原始整数双射交换坐标，非负性、单射性、整倍数值域及总次数条件给出初始数据。 -/
theorem initial_of_packing (hK : 0 < K) (h : IntegralPacking s P K)
    (hd : 3 ≤ P.totalDegree) : Initial (swapP P) s := by
  -- 总次数至少三使支撑非空，交换两轴不改变最高层的单位权重。
  obtain ⟨e,he,_⟩ := total_attained hd
  obtain ⟨M,ht⟩ := top_exists (P := P) ⟨e,he⟩ 1 1
  have top := ht.swap one_pos one_pos
  have sw (z : Pt) : value (swapP P) z = value P z.swap := by simpa using swap_value P z.swap
  have inside (z : Pt) (hz : z ∈ start s) : Inside s z.swap.1 z.swap.2 :=
    ⟨hz.2.1,hz.1,hz.2.2⟩
  refine ⟨⟨one_pos,?_,?_⟩,?_,?_,?_⟩
  -- 双射的值域是非负整数倍数，因此子格非负性成立。
  · intro z hz _
    obtain ⟨n,hn⟩ := h.mapsTo (x := z.swap) (inside z hz)
    change (K:ℤ)*n = value P z.swap at hn
    rw [sw,← hn]
    positivity
  -- 比较等值点时先交换回原坐标，再使用原双射的单射性。
  · intro z hz _ w hw _ eq
    rw [sw,sw] at eq
    exact Prod.swap_injective (h.injOn (x₁ := z.swap) (x₂ := w.swap)
      (inside z hz) (inside w hw) eq)
  -- 满射性提供全部非负整倍数，换轴不改变值域。
  · apply Rich.swap
    refine ⟨K,hK,fun n => ?_⟩
    obtain ⟨z,_,hz⟩ := h.surjOn (Set.mem_range_self n)
    exact ⟨z,hz⟩
  · rw [top.total,← ht.total]
    exact hd
  · rw [top.total]
    exact top

/-- 只要四个局部计数估计成立，即可推出高次整数模型的完整计数命题。 -/
theorem Branches.count (B : Branches) : HighDegreeCounting := by
  intro s P K _ hK h hd
  have hs := (initial_of_packing hK h hd).sparse B
  -- 在交换后的扇区使用初始覆盖，再用保持点值的换轴映射拉回。
  refine swap_chart.transfer ?_ (A := 1) one_pos (fun z => by simp [swap_value]) hs
  intro z hz
  exact ⟨hz.2.1,hz.1,hz.2.2⟩

end Conjectures.Goldbach.SectorPacking.Newton
