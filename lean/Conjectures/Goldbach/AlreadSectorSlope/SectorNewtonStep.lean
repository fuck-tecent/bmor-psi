import Conjectures.Goldbach.AlreadSectorSlope.SectorBroad

/-!
# 牛顿方向归纳中的完整信息

每一步保留子格上的非负性与单射性、值域中的整倍数列、总次数下界、
当前最高权重层及有效扇带。对指数大于一的情形，还要保存全斜率和水平尾部两类条件。
本文件把代数上的秩下降与几何上的区域变换合并。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

/-- 多项式在整格上的值域包含某个正整数的全部非负整倍数。 -/
def Rich (P : Poly) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, ∃ z : Pt, value P z = (K:ℤ)*(n:ℤ)

/-- 归纳结点所需的几何、代数和格点条件。 -/
structure Panel (P : Poly) (S : Set Pt) (r M : ℕ) : Prop where
  /-- 在某个正步长子格内保留非负性和单射性。 -/
  packed : ∃ m : ℤ, Packed P S m
  /-- 整格值域包含完整的非负整倍数列。 -/
  rich : Rich P
  /-- 总次数至少为三。 -/
  degree : 3 ≤ P.totalDegree
  /-- 扇带指数为正。 -/
  pos : 0 < r
  /-- 当前边界斜率上的最高层权重为 M。 -/
  top : TopLayer P r 1 M
  /-- 区域包含当前指数对应的正扇带。 -/
  wedge : Wedge S r
  /-- 指数大于一时保留全斜率和单侧水平尾部。 -/
  wide : 1 < r → AllSlopes S ∧ Side S

variable {P Q : Poly} {f : Pt → Pt} {S : Set Pt} {r R n k M d A : ℕ} {c σ : ℤ}

/-- 清分母后的函数值整体乘正整数，因此整倍数列性质保持。 -/
theorem Rich.move (h : Rich P) (ha : 0 < A) (he : ∀ z, value Q (f z) = (A:ℤ)*value P z) :
    Rich Q := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨A*K,Nat.mul_pos ha hK,fun n => ?_⟩
  obtain ⟨z,hz⟩ := h n
  exact ⟨f z,by rw [he,hz,Nat.cast_mul,mul_assoc]⟩

/-- 归纳结点包含每个固定正横坐标上的竖直尾部。 -/
theorem Panel.up (h : Panel P S r R) : Upward S := h.wedge.up h.pos

/-- 每个结点的纵向次数至少为二。 -/
theorem Panel.degree_v (h : Panel P S r R) : 2 ≤ P.degreeOf 1 := by
  obtain ⟨_,hp⟩ := h.packed
  exact hp.degree_v h.up

/-- 扇带指数大于一时横向次数也至少为二。 -/
theorem Panel.degree_u (h : Panel P S r R) (hr : 1 < r) : 2 ≤ P.degreeOf 0 := by
  obtain ⟨_,hp⟩ := h.packed
  exact hp.degree_u h.up (h.wide hr).2.across

/-- 较小的正整数次有理平移产生合法的新结点，秩严格下降。 -/
theorem Panel.integral (h : Panel P S r R) (hn : 0 < n) (hl : n < r)
    (hi : TopLayer P n 1 M) (hd : 0 < d) (hc : 0 < c) (hσ : σ^2 = 1) :
    ∃ (Q : Poly) (A : ℕ), 0 < A ∧
      (∀ z, value Q (shear d c σ n z) = (A:ℤ)*value P z) ∧
      Panel Q (region (shear d c σ n) S) n M ∧ Earlier (rank Q n M) (rank P r R) := by
  have hs : σ ≠ 0 := by rintro rfl; norm_num at hσ
  -- 使用整格换元构造新多项式及放大倍数。
  have hf := shear_chart hd c hσ hn
  obtain ⟨Q,A,ha,he⟩ := hf.lift P
  obtain ⟨_,hp⟩ := h.packed
  obtain ⟨m,hq⟩ := hp.move hf ha he
  -- 把面上的秩下降与中心扇带、水平尾部的变换合并。
  obtain ⟨top,small⟩ := smaller_integral hn hl h.top hi hd ha hs he
  have central := h.wedge.integral hl hd hc hσ
  have side := (h.wide (by omega)).2.integral hd hσ c n
  refine ⟨Q,A,ha,he,⟨⟨m,hq⟩,h.rich.move ha he,?_,hn,top,central.wedge,
    fun hn' => ⟨central.all hn',side⟩⟩,small⟩
  -- 指数一时总次数由顶层直接保留。指数更大时用宽扇带排除二次式。
  rcases (show n = 1 ∨ 1 < n by omega) with rfl|hn'
  · rw [top.total,← hi.total]
    exact h.degree
  · exact hq.broad_degree (central.wedge.up hn) side (central.all hn')

/-- 在正的倒数幂方向交换坐标并平移，得到指数为 k、秩严格下降的新结点。 -/
theorem Panel.reciprocal (h : Panel P S r R) (hk : 1 < k)
    (hi : TopLayer P 1 k M) (hp : 0 < (rank P r R).1)
    (hd : 0 < d) (hc : 0 < c) (hσ : σ^2 = 1) :
    ∃ (Q : Poly) (A : ℕ), 0 < A ∧
      (∀ z : Pt, value Q (shear d c σ k z.swap) = (A:ℤ)*value P z) ∧
      Panel Q (region (fun z : Pt => shear d c σ k z.swap) S) k M ∧
      Earlier (rank Q k M) (rank P r R) := by
  have hk' : 0 < k := by omega
  have hs : σ ≠ 0 := by rintro rfl; norm_num at hσ
  -- 倒数幂换元的横坐标取自旧纵坐标。
  have hf := reciprocal_chart hd c hσ hk'
  obtain ⟨Q,A,ha,he⟩ := hf.lift P
  obtain ⟨_,hp'⟩ := h.packed
  obtain ⟨m,hq⟩ := hp'.move hf ha he
  -- 新带指数大于一，故可直接应用宽扇带次数下界。
  obtain ⟨top,small⟩ := smaller_reciprocal hk h.pos h.top hi hp hd ha hs hc.ne' he
  have central := h.wedge.reciprocal h.pos hk hd hc hσ
  have side := h.up.reciprocal hd hσ c k
  have wide := central.all hk
  exact ⟨Q,A,ha,he,⟨⟨m,hq⟩,h.rich.move ha he,hq.broad_degree (central.wedge.up hk') side wide,
    hk',top,central.wedge,fun _ => ⟨wide,side⟩⟩,small⟩

end Conjectures.Goldbach.SectorPacking.Newton
