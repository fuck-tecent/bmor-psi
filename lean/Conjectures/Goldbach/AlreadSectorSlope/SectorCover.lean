import Conjectures.Goldbach.AlreadSectorSlope.SectorCross
import Conjectures.Goldbach.AlreadSectorSlope.SectorSlice

/-!
# 单个扇带的有限方向覆盖

只需在宽度参数 B 大于单项式比较倍数时证明扇带上界。
坐标有界部分由有限条直线吸收，函数值足以控制全部单项式时使用双曲线估计。
其余点给出两个可比单项式，指数差之比确定一个低于当前边界指数的既约斜率。
指数差不超过总次数，故只需合并有限多个方向的上界。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open MvPolynomial

/-- 枚举分子分母不超过总次数且严格低于当前指数的正既约斜率。 -/
noncomputable def slopes (P : Poly) (r : ℕ) : Finset (ℕ × ℕ) :=
  let u := Finset.range (P.totalDegree+1)
  (u ×ˢ u).filter fun p => 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧ p.1 < p.2*r

/-- 给定斜率下，把归一化比值限制在由系数决定的正闭区间内。 -/
def window (P : Poly) (r : ℕ) (p : ℕ × ℕ) : Set Pt :=
  {z ∈ strip r 1 | 0 < z.1 ∧
    (z.1:ℝ)/(z.2:ℝ)^((p.1:ℝ)/p.2) ∈ Set.Icc (1/factor P) (factor P)}

variable {P : Poly} {S : Set Pt} {r R p q : ℕ} {B : ℤ} {z : Pt} {e f : Exponent}

/-- 正整数 B 对应的扇带包含于宽度参数取一的扇带。 -/
theorem strip_one (hb : 0 < B) (hz : z ∈ strip r B) : z ∈ strip r 1 := by
  obtain ⟨hx,hy,hw⟩ := hz
  exact ⟨hx,hy,(mul_le_mul_of_nonneg_right (by omega : 1 ≤ B) hx.le).trans hw⟩

/-- 窄带中若归一化比值有固定正下界，斜率一定严格小于边界指数。 -/
theorem strip_slope (hb : factor P < B) (hz : z ∈ strip r B) (hq : 0 < q)
    (hr : 1/factor P ≤ (z.1:ℝ)/(z.2:ℝ)^((p:ℝ)/q)) : p < q*r := by
  have hf := factor_ge P
  have hf' := zero_lt_one.trans_le hf
  have hx : 0 < (z.1:ℝ) := by exact_mod_cast hz.1
  have hy := int_one hz.2.1
  have hy' := zero_lt_one.trans_le hy
  by_contra! bad
  -- 若斜率至少为 r，则 v^(p/q) ≥ v^r。
  have hl : (r:ℝ) ≤ (p:ℝ)/q := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < q),mul_comm]
    exact_mod_cast bad
  -- 归一化比值下界与扇带条件给出矛盾的乘法常数次序。
  rw [div_le_div_iff₀ hf' (by positivity),one_mul,mul_comm] at hr
  have h := Real.rpow_le_rpow_of_exponent_le hy hl
  rw [Real.rpow_natCast] at h
  have hw : (B:ℝ)*z.1 ≤ (z.2:ℝ)^r := by exact_mod_cast hz.2.2
  exact (mul_lt_mul_of_pos_right hb hx).not_ge (hw.trans (h.trans hr))

/-- 将一对指数次序相反的可比单项式送入某个既约斜率的比值区间。 -/
theorem window_of_pair (hb : factor P < B) (hz : z ∈ strip r B)
    (he : e ∈ P.support) (hf : f ∈ P.support)
    (hu : e 0 < f 0) (hv : f 1 < e 1) (h : Comparable z (factor P) e f) :
    ∃ p ∈ slopes P r, z ∈ window P r p := by
  -- 分别取正的纵指数差和横指数差。
  have hn := Nat.sub_pos_of_lt hv
  have hk := Nat.sub_pos_of_lt hu
  obtain ⟨h₁,h₂⟩ := h.powers hz.1 hz.2.1 hu hv
  have bounds := ratio_bounds hk (factor_ge P) hz.1 hz.2.1 h₁ h₂
  -- 约分保持比值，且所得分子、分母不超过各自指数差。
  obtain ⟨p,q,hp,hq,cp,hpn,hqn,eq⟩ := fraction_reduce hn hk
  rw [eq] at bounds
  have hl := strip_slope hb hz hq bounds.1
  have hb' : 0 < B := by
    exact_mod_cast (zero_lt_one.trans_le (factor_ge P)).trans hb
  refine ⟨(p,q),Finset.mem_filter.mpr ⟨?_,hp,hq,cp,hl⟩,strip_one hb' hz,hz.1,bounds⟩
  -- 支撑指数受总次数控制，故所得斜率在有限表内。
  have he' := weight_one_le he
  have hf' := weight_one_le hf
  simp only [weight,one_mul] at he' hf'
  exact Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (show p < P.totalDegree+1 by omega),
     Finset.mem_range.mpr (show q < P.totalDegree+1 by omega)⟩

/-- 在两个坐标均充分大时，只可能出现单项式控制或某个有限方向区间。 -/
theorem strip_cover (h : Panel P S r R) (hb : factor P < B) (hz : z ∈ strip r B)
    (hx : factor P < z.1) (hy : factor P < z.2) :
    Regular P 2 z ∨ ∃ p ∈ slopes P r, z ∈ window P r p := by
  rcases regular_or_pair h.support hz.1 hz.2.1 with norm|⟨e,he,f,hf,ne,comp⟩
  · exact Or.inl norm
  right
  rcases comp.cross hx hy (factor_ge P) ne with ⟨hu,hv⟩|⟨hu,hv⟩
  · exact window_of_pair hb hz he hf hu hv comp
  · exact window_of_pair hb hz hf he hu hv comp.symm

/-- 合并轴附近、受控制区域及全部方向区间，得到一条足够窄扇带上的幂次节省。 -/
theorem Panel.cover (h : Panel P S r R) (all : Directions P r) : Thin P r := by
  -- 同一个整数 N 同时控制扇带宽度和需要剔除的有限行列。
  obtain ⟨N,hN⟩ := exists_nat_gt (factor P)
  have hb : factor P < ((N:ℤ):ℝ) := by simpa using hN
  have hf := zero_lt_one.trans_le (factor_ge P)
  have hb' : 0 < (N:ℤ) := by exact_mod_cast hf.trans hb
  -- 对每个候选斜率用紧区间覆盖，再对全部斜率取有限并。
  have spans : OffSparse P (⋃ p ∈ slopes P r, window P r p) := by
    apply finite_sparse
    intro p hp
    obtain ⟨hn,hk,cp,hl⟩ := (Finset.mem_filter.mp hp).2
    exact h.slice all hn hk cp hl (1/factor P) (factor P) (by positivity)
  have axes := (axis_interval P 0 N).union (axis_interval P 1 N)
  refine ⟨N,hb',((axes.union (h.regular (by norm_num : (0:ℝ) < 2))).union spans).mono ?_⟩
  intro z hz
  -- 任一坐标未超过比较倍数时，格点落在已处理的有限行列中。
  by_cases hx : (z.1:ℝ) ≤ factor P
  · exact Or.inl (Or.inl (Or.inl ⟨hz.1.le,show z.1 ≤ (N:ℤ) by exact_mod_cast hx.trans hb.le⟩))
  by_cases hy : (z.2:ℝ) ≤ factor P
  · exact Or.inl (Or.inl (Or.inr ⟨hz.2.1.le,show z.2 ≤ (N:ℤ) by exact_mod_cast hy.trans hb.le⟩))
  -- 其余格点用单项式控制或可比项对的二分结论。
  rcases strip_cover h hb hz (lt_of_not_ge hx) (lt_of_not_ge hy) with reg|hw
  · have hw' := (strip_one hb' hz).2.2
    rw [one_mul] at hw'
    exact Or.inl (Or.inr ⟨hz.1,hz.2.1,hw',reg⟩)
  · obtain ⟨p,hp,hz⟩ := hw
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨p,hp,hz⟩)

/-- 把每层有限覆盖代入字典序归纳后，仅留下不能经有理换元处理的方向。 -/
theorem Panel.thin
    (nonrat : ∀ (P : Poly) (S : Set Pt) (r R : ℕ), Panel P S r R → Remaining P r)
    (h : Panel P S r R) : Thin P r :=
  by_panels (fun _ _ _ _ hp => hp.cover) nonrat h

end Conjectures.Goldbach.SectorPacking.Newton
