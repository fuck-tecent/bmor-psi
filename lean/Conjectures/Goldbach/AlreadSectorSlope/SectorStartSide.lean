import Conjectures.Goldbach.AlreadSectorSlope.SectorClassification

/-!
# 初始扇区在有理方向两侧的换元

将初始扇区写成 0 ≤ u ≤ sv、v ≥ 0。对 a=c/d 位于 [0,s] 的方向，
正侧使用 du−cv，负侧使用 cv−du。位于端点时，朝扇区外的一侧不存在正横坐标。
只要该侧在扇区内，就构造完整的一次扇带，并调用已经建立的归纳结论。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Filter

/-- 交换坐标后以 v 为主尺度的初始整数扇区。 -/
def start (s : ℝ) : Set Pt :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ (z.1:ℝ) ≤ s*z.2}

/-- 初始扇区中的格点条件、整倍数值域条件、总次数下界及最高齐次层。 -/
structure Initial (P : Poly) (s : ℝ) : Prop where
  /-- 在初始扇区全体整数点上非负且单射。 -/
  packed : Packed P (start s) 1
  /-- 整格值域包含某个正整数的全部非负整倍数。 -/
  rich : Rich P
  /-- 保留高次反设下的总次数下界。 -/
  degree : 3 ≤ P.totalDegree
  /-- 单位权重的最高层就是总次数层。 -/
  top : TopLayer P 1 1 P.totalDegree

variable {P : Poly} {s a : ℝ} {d : ℕ} {c σ : ℤ}

/-- 当 c/d < s 时，正侧换元后的像域包含一条正扇带。 -/
theorem start_forward (hd : 0 < d) (hc : 0 ≤ c) (hs : (c:ℝ) < s*d) :
    Wedge (region (shear d c 1 1) (start s)) 1 := by
  -- 选取正整数 N，使 1/N 小于右侧剩余宽度 sd−c。
  have hs' : 0 < s*d-c := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(s*d-c))
  have hn : (0:ℝ) < N := lt_trans (by positivity) hN
  have hnd := (div_lt_iff₀ hs').mp hN
  refine ⟨N,by exact_mod_cast hn,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℤ)] with v hv x hx hl
  rintro ⟨u,w⟩ e
  simp only [shear,pow_one,one_mul,Prod.mk.injEq] at e
  obtain ⟨eq,ew⟩ := e
  subst w
  rw [pow_one] at hl
  -- 由 du = x+cv 得原横坐标非负。
  have hdu : (0:ℤ) < d*u := by linarith [mul_nonneg hc hv]
  have hd' : (0:ℤ) < d := by exact_mod_cast hd
  have hu := pos_of_mul_pos_right hdu hd'.le
  refine ⟨hu.le,hv,?_⟩
  -- 将 Nx ≤ v 转入实数，得到 x ≤ (sd−c)v，所以 u ≤ sv。
  have eq' : (d:ℝ)*u-c*v = x := by exact_mod_cast eq
  have hl' : (N:ℝ)*x ≤ v := by exact_mod_cast hl
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have low : (x:ℝ) ≤ (s*d-c)*v :=
    (by nlinarith : (x:ℝ) ≤ (s*d-c)*(N*x)).trans
      (mul_le_mul_of_nonneg_left hl' hs'.le)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < d)
  linarith

/-- 当 c/d > 0 时，负侧换元后的像域包含一条正扇带。 -/
theorem start_backward (hd : 0 < d) (hc : 0 < c) (hs : (c:ℝ) ≤ s*d) :
    Wedge (region (shear d c (-1) 1) (start s)) 1 := by
  -- 这里 c 是正整数，取 x ≤ v 即足以保证原横坐标非负。
  refine ⟨1,one_pos,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℤ)] with v hv x hx hl
  rintro ⟨u,w⟩ e
  simp only [shear,pow_one,neg_one_mul,Prod.mk.injEq] at e
  obtain ⟨eq,ew⟩ := e
  subst w
  rw [one_mul,pow_one] at hl
  -- 原像关系 du = cv−x 给出左边界。
  have hdu : (0:ℤ) ≤ d*u := by linarith [le_mul_of_one_le_left hv (show 1 ≤ c by omega)]
  have hd' : (0:ℤ) < d := by exact_mod_cast hd
  have hu := nonneg_of_mul_nonneg_right hdu hd'
  refine ⟨hu,hv,?_⟩
  -- 利用 c ≤ sd 和 x > 0 检查右边界。
  have eq' : -((d:ℝ)*u-c*v) = x := by exact_mod_cast eq
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hi := mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ v)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < d)
  linarith

/-- 对每个符号，或者新像域含一次扇带，或者新横坐标在原扇区上处处非正。 -/
theorem start_sides (hd : 0 < d) (hc : 0 ≤ c) (hs : (c:ℝ) ≤ s*d) (hσ : σ^2 = 1) :
    Wedge (region (shear d c σ 1) (start s)) 1 ∨
      ∀ z ∈ start s, (shear d c σ 1 z).1 ≤ 0 := by
  have e : σ = 1 ∨ σ = -1 := by
    have h : (σ-1)*(σ+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h with h|h <;> omega
  -- 把符号分为正一和负一。
  rcases e with rfl|rfl
  · rcases hs.eq_or_lt with eq|lt
    -- 在方向 s 的正侧，原扇区条件恰好意味着新横坐标非正。
    · right
      rintro z ⟨_,_,h⟩
      simp only [shear,one_mul,pow_one,sub_nonpos]
      have hl := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ d)
      have hr : (d:ℝ)*z.1 ≤ c*z.2 := by rw [eq]; linarith
      exact_mod_cast hr
    · exact Or.inl (start_forward hd hc lt)
  · rcases hc.eq_or_lt with eq|lt
    -- 在方向零的负侧，同样没有新横坐标为正的原像。
    · subst c
      right
      rintro z ⟨hx,_,_⟩
      simpa [shear] using (mul_nonneg (Int.natCast_nonneg d) hx)
    · exact Or.inl (start_backward hd lt hs)

/-- 向内的一侧用次数保持的线性换元进入归纳，空侧则直接取得上界。 -/
theorem Initial.side (h : Initial P s) (B : Branches) (hd : 0 < d) (hc : 0 ≤ c)
    (hs : (c:ℝ) ≤ s*d) (hσ : σ^2 = 1) : Along P (start s) (shear d c σ 1) 1 := by
  rcases start_sides hd hc hs hσ with hw|empty
  -- 非空的一侧用线性换元保留最高齐次层及总次数。
  · have hf := shear_chart hd c hσ (show 0 < (1:ℕ) by decide)
    obtain ⟨Q,A,hA,eq⟩ := hf.lift P
    have hs' : σ ≠ 0 := by rintro rfl; norm_num at hσ
    have ht := shift_top one_pos one_pos h.top hd hA hs' one_pos one_pos (integral_shift eq)
    have hp := h.packed.move hf hA eq
    have deg : 3 ≤ Q.totalDegree := by rw [ht.total]; exact h.degree
    have hq : Panel Q (region (shear d c σ 1) (start s)) 1 P.totalDegree :=
      ⟨hp,h.rich.move hA eq,deg,one_pos,ht,hw,fun bad => (lt_irrefl _ bad).elim⟩
    exact (B.thin hq).along _ hf hA eq
  · exact Along.empty empty

/-- 有理方向两侧的局部结论连同中轴的例外曲线，给出整个方向邻域的上界。 -/
theorem Initial.rational (h : Initial P s) (B : Branches) (ha : 0 ≤ a) (hs : a ≤ s)
    (hir : ¬ Irrational a) : Near P (start s) 1 a := by
  have ex : ∃ (c : ℤ) (d : ℕ), 0 ≤ c ∧ 0 < d ∧ a = (c:ℝ)/d := by
    -- 零方向显式取分母一，正有理方向则取通常的整数分子、分母。
    rcases ha.eq_or_lt with rfl|lt
    · exact ⟨0,1,le_rfl,one_pos,by simp⟩
    obtain ⟨c,d,hc,hd,eq⟩ := rational_positive lt hir
    exact ⟨c,d,hc.le,hd,eq⟩
  obtain ⟨c,d,hc,hd,eq⟩ := ex
  rw [eq] at hs
  have hbound := (div_le_iff₀ (by positivity : (0:ℝ) < d)).mp hs
  simpa only [Nat.cast_one] using
    Near.integral hd (show 0 < (1:ℕ) by decide) eq (fun _ hσ => h.side B hd hc hbound hσ)

end Conjectures.Goldbach.SectorPacking.Newton
