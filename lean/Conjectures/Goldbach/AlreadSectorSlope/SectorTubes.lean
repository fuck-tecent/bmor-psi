import Conjectures.Goldbach.AlreadSectorSlope.SectorFaceDescent

/-!
# 坐标变换后的区域

归纳要求区域包含一条足够窄的竖直扇带。平移到一个正方向后，像域包含左右对称的内带。
当新指数大于一时，这个内带覆盖任意固定斜率的远端。
另行保存单侧水平尾部，以便排除横向次数退化。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Filter

/-- 存在正整数 B，纵坐标充分大时，凡 0 < u 且 Bu ≤ v^r 的点都在区域中。 -/
def Wedge (S : Set Pt) (r : ℕ) : Prop :=
  ∃ B : ℤ, 0 < B ∧ ∀ᶠ v : ℤ in atTop, ∀ u : ℤ, 0 < u → B*u ≤ v^r → (u,v) ∈ S

/-- 纵坐标充分大时，满足 2|u| ≤ v^r 的整个中心带都属于区域。 -/
def Central (S : Set Pt) (r : ℕ) : Prop :=
  ∀ᶠ v : ℤ in atTop, ∀ u : ℤ, 2*|u| ≤ v^r → (u,v) ∈ S

/-- 对每个正整数 B，线性带 |u| ≤ Bv 的高处均在区域内。 -/
def AllSlopes (S : Set Pt) : Prop :=
  ∀ B : ℤ, 0 < B → ∀ᶠ v : ℤ in atTop, ∀ u : ℤ, |u| ≤ B*v → (u,v) ∈ S

/-- 存在固定符号，使充分高的各条水平线在此方向上都含完整尾部。 -/
def Side (S : Set Pt) : Prop :=
  ∃ σ : ℤ, σ^2 = 1 ∧ ∀ᶠ v : ℤ in atTop, ∀ᶠ x : ℤ in atTop, (σ*x,v) ∈ S

variable {S : Set Pt} {r n d : ℕ} {c σ : ℤ}

/-- 符号平方为一，故它本身可用作非零水平步长。 -/
theorem Side.across (h : Side S) : Across S := by
  obtain ⟨τ,ht,h⟩ := h
  refine ⟨τ,?_,h⟩
  rintro rfl
  norm_num at ht

/-- 正指数扇带包含每个固定正横坐标对应的竖直尾部。 -/
theorem Wedge.up (h : Wedge S r) (hr : 0 < r) : Upward S := by
  obtain ⟨B,hB,h⟩ := h
  intro u hu
  filter_upwards [h,eventually_ge_atTop (B*u),eventually_ge_atTop (1:ℤ)] with v hs hv hv'
  exact hs _ hu (hv.trans (le_self_pow₀ hv' hr.ne'))

/-- 取 B = 2，中心带的右半边含有所需扇带。 -/
theorem Central.wedge (h : Central S r) : Wedge S r := by
  refine ⟨2,by decide,?_⟩
  filter_upwards [h] with v hs u hu hle
  exact hs _ (by rwa [abs_of_pos hu])

/-- 当底数至少为一、指数大于一时，其幂不小于平方。 -/
private theorem square_le {x : ℤ} (hx : 1 ≤ x) (hn : 1 < n) : x*x ≤ x^n := by
  rw [← pow_two]
  exact pow_le_pow_right₀ hx hn

/-- 指数大于一的中心带在充分高处覆盖任意给定的线性带。 -/
theorem Central.all (h : Central S r) (hr : 1 < r) : AllSlopes S := by
  intro B hB
  filter_upwards [h,eventually_ge_atTop (2*B)] with v hs hv u hu
  have one : (1:ℤ) ≤ v := by omega
  apply hs
  calc
    2*|u| ≤ 2*B*v := by linarith
    _ ≤ v*v := mul_le_mul_of_nonneg_right hv (by omega)
    _ ≤ v^r := square_le one hr

/-- 乘以正负一不会改变绝对值。 -/
private theorem sign_abs (hσ : σ^2 = 1) (x : ℤ) : |σ*x| = |x| := by
  have : σ = 1 ∨ σ = -1 := by
    have z : (σ-1)*(σ+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp z with e|e <;> omega
  rcases this with rfl|rfl <;> simp

/-- 在低于旧指数的整数次正方向作平移，新像域包含中心带。 -/
theorem Wedge.integral (h : Wedge S r) (hl : n < r)
    (hd : 0 < d) (hc : 0 < c) (hσ : σ ^ 2 = 1) :
    Central (region (shear d c σ n) S) n := by
  have hd' : (0:ℤ) < d := by exact_mod_cast hd
  obtain ⟨B,hB,h⟩ := h
  -- 高度同时超过旧带的起始高度与系数常数，便可利用多出的一次幂。
  filter_upwards [h,eventually_ge_atTop (B*(c+1)),eventually_ge_atTop (1:ℤ)]
    with v hs hv hv' x hx
  rintro ⟨u,w⟩ e
  simp only [shear,Prod.mk.injEq] at e
  obtain ⟨ex,ew⟩ := e
  subst w
  subst x
  -- 去掉符号参数。由误差不超过 v^n 的一半，原横坐标必为正。
  rw [sign_abs hσ] at hx
  have pos := pow_pos (show 0 < v by omega) n
  have lower := neg_le_abs ((d:ℤ)*u-c*v^n)
  have upper := le_abs_self ((d:ℤ)*u-c*v^n)
  have hu : 0 < u := by
    by_contra! bad
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hd'.le bad,
      mul_le_mul_of_nonneg_right (show 1 ≤ c by omega) pos.le]
  -- 控制原横坐标的上界，再用 n+1 ≤ r 把它放回旧带。
  have bound : u ≤ (c+1)*v^n := by
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (d:ℤ) by omega) hu.le]
  apply hs _ hu
  calc
    B*u ≤ B*((c+1)*v^n) := mul_le_mul_of_nonneg_left bound hB.le
    _ = B*(c+1)*v^n := (mul_assoc _ _ _).symm
    _ ≤ v*v^n := mul_le_mul_of_nonneg_right hv pos.le
    _ = v^(n+1) := (pow_succ' _ _).symm
    _ ≤ v^r := pow_le_pow_right₀ hv' hl

/-- 交换坐标后作 k 次正方向平移，k 大于一时新像域包含中心带。 -/
theorem Wedge.reciprocal (h : Wedge S r) (hr : 0 < r) (hn : 1 < n)
    (hd : 0 < d) (hc : 0 < c) (hσ : σ^2 = 1) :
    Central (region (fun z : Pt => shear d c σ n z.swap) S) n := by
  have hd' : (0:ℤ) < d := by exact_mod_cast hd
  obtain ⟨B,hB,h⟩ := h
  obtain ⟨V,hV⟩ := eventually_atTop.mp h
  -- 同时吸收旧扇带宽度参数和旧高度阈值。
  let A := B+|V|+1
  have hA : B ≤ A := by dsimp [A]; linarith [abs_nonneg V]
  have hV' : V ≤ A := by dsimp [A]; linarith [le_abs_self V]
  filter_upwards [eventually_ge_atTop (2*(d:ℤ)*A),eventually_ge_atTop (1:ℤ)]
    with u hug hu x hx
  rintro ⟨w,v⟩ e
  simp only [Prod.swap_prod_mk,shear,Prod.mk.injEq] at e
  obtain ⟨ex,ew⟩ := e
  subst w
  subst x
  -- 中心带约束给出旧纵坐标 v 至少为 u^n/(2d)。
  rw [sign_abs hσ] at hx
  have pos := pow_pos (show 0 < u by omega) n
  have sq := square_le hu hn
  have lower := neg_le_abs ((d:ℤ)*v-c*u^n)
  have upper : u^n ≤ 2*(d:ℤ)*v := by
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ c by omega) pos.le]
  -- 利用 n ≥ 2 和足够大的 u，把上一步变为 v ≥ Au。
  have hbound : A*u ≤ v := by
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < 2*d by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hug (show 0 ≤ u by omega)]
  have hv : A ≤ v := by
    nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ A by omega)]
  -- 现在 v 达到旧高度阈值，并满足原扇带条件。
  apply hV _ (hV'.trans hv) _ (by omega)
  exact (mul_le_mul_of_nonneg_right hA (by omega : 0 ≤ u)).trans
    (hbound.trans (le_self_pow₀ (by omega : 1 ≤ v) hr.ne'))

/-- 固定高度后，平移和有符号伸缩把旧水平尾部送入新水平尾部。 -/
theorem Side.integral (h : Side S) (hd : 0 < d) (hσ : σ^2 = 1)
    (c : ℤ) (n : ℕ) : Side (region (shear d c σ n) S) := by
  obtain ⟨τ,hτ,h⟩ := h
  have hd' : (0:ℤ) < d := by exact_mod_cast hd
  have hs : σ ≠ 0 := by rintro rfl; norm_num at hσ
  -- 新水平尾部选用两个符号的乘积。
  refine ⟨σ*τ, by rw [mul_pow,hσ,hτ,one_mul],?_⟩
  filter_upwards [h] with v hv
  obtain ⟨X,hX⟩ := eventually_atTop.mp hv
  filter_upwards [eventually_ge_atTop ((d:ℤ)*X-τ*(c*v^n))] with x hx
  rintro ⟨u,w⟩ e
  simp only [shear,Prod.mk.injEq] at e
  obtain ⟨he,ew⟩ := e
  subst w
  rw [mul_assoc] at he
  -- 固定 v 后，只需让新横坐标抵消平移量并超过旧尾部起点。
  have eq := mul_left_cancel₀ hs he
  have ee : τ*(τ*x)=x := by rw [← mul_assoc,← pow_two,hτ,one_mul]
  have heq : X ≤ τ*u := by
    apply le_of_mul_le_mul_left _ hd'
    rw [← eq] at ee
    linarith
  have hu := hX _ heq
  rwa [← mul_assoc,← pow_two,hτ,one_mul] at hu

/-- 交换两轴后，旧竖直尾部给出新水平尾部的一个固定方向。 -/
theorem Upward.reciprocal (h : Upward S) (hd : 0 < d) (hσ : σ^2 = 1)
    (c : ℤ) (n : ℕ) : Side (region (fun z : Pt => shear d c σ n z.swap) S) := by
  have hd' : (0:ℤ) < d := by exact_mod_cast hd
  have hs : σ ≠ 0 := by rintro rfl; norm_num at hσ
  refine ⟨σ,hσ,?_⟩
  -- 新高度为正时，原横坐标为正，故可调用旧竖直尾部条件。
  filter_upwards [eventually_gt_atTop (0:ℤ)] with u hu
  obtain ⟨V,hV⟩ := eventually_atTop.mp (h u hu)
  filter_upwards [eventually_ge_atTop ((d:ℤ)*V-c*u^n)] with x hx
  rintro ⟨w,v⟩ e
  simp only [Prod.swap_prod_mk,shear,Prod.mk.injEq] at e
  obtain ⟨he,ew⟩ := e
  subst w
  apply hV
  apply le_of_mul_le_mul_left _ hd'
  linarith [mul_left_cancel₀ hs he]

end Conjectures.Goldbach.SectorPacking.Newton
