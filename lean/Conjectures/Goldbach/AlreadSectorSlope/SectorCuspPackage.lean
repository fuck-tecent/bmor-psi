import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Conjectures.Goldbach.AlreadSectorSlope.SectorScaledFace
import Mathlib.Tactic.FunProp

/-!
# 权 (2,3) 的临界重根分支

设整系数二元多项式 P 的最高权为 12，面多项式在 a>0 有二重根。
本模块证明临界带中竖直偏导绝对值不超过 Y^(3/2) 的整数点至多
有 C·Y^(7/12) 个，其中纵坐标在 [Y,2Y) 内。最终定理为 Cusp.dyadic_count。

证明按纵坐标的十二次方根 w 重标定。在固定小矩形内，以宽度 w 的
小窗观察三个可能的点。两端连弦后的精确二阶差商排除共线，配合
竖直方向中值定理又把整数行列式压到一以下，造成矛盾。
曲率的非零性来自加权欧拉等式，整个论证不使用二元泰勒余项估计。

原问题出自 Alpöge、匿名合作者与 Claude 的 project-07（MIT 核验）。
本模块为独立编写的证明，依赖当前本地牛顿面缩放模块和 Mathlib。
-/

/-!
## 临界牛顿面附近的弦与二阶差商

对三个整数点取首末两点连成的直线，将待估函数限制在这条直线上。
若限制函数的二阶导数在两端之间有非零下界和上界，则中间横坐标处
的弦上函数值与两端的小值有定量间隔，同时其大小也受控。
证明减去一个二次插值式，再应用两次罗尔定理。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton.Cusp

open Set

/-- 由三个零点获得开区间内的二阶导数零点。 -/
theorem three_zeros (f g h : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t)
    {x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : f x = 0) (hy : f y = 0) (hz : f z = 0) :
    ∃ t ∈ Ioo x z, h t = 0 := by
  have step {a b : ℝ} (hab : a < b) (he : f a = f b) :
      ∃ t ∈ Ioo a b, g t = 0 :=
    exists_hasDerivAt_eq_zero hab (fun t _ => (hf t).continuousAt.continuousWithinAt)
      he (fun t _ => hf t)
  -- 在两个互不相交的开区间各找一个一阶导数的零点，再对一阶导数用一次罗尔定理。
  obtain ⟨u,hu,hu'⟩ := step hxy (hx.trans hy.symm)
  obtain ⟨v,hv,hv'⟩ := step hyz (hy.trans hz.symm)
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_zero (f := g) (f' := h) (hu.2.trans hv.1)
    (fun t _ => (hg t).continuousAt.continuousWithinAt) (hu'.trans hv'.symm) (fun t _ => hg t)
  exact ⟨t,⟨hu.1.trans ht.1,ht.2.trans hv.2⟩,ht'⟩

/-- 二阶差商的中值公式。提前清除全部分母，避免后续不等式变形。 -/
theorem divided_difference (f g h : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t)
    {x y z : ℝ} (hxy : x < y) (hyz : y < z) :
    ∃ t ∈ Ioo x z, (z-x)*(2*f y + (y-x)*(z-y)*h t) = 2*((z-y)*f x+(y-x)*f z) := by
  let L := (y-x)*(z-y)
  let A := L*(z-x)
  let B := (z-y)*f x+(y-x)*f z-(z-x)*f y
  let C := L*(f z-f x)
  -- 减去两端的线性插值，再减去一个使中间值也为零的二次项。
  let F := fun t => A*(f t-f x)-C*(t-x)-B*((t-x)*(t-z))
  let G := fun t => A*g t-C-B*((t-z)+(t-x))
  let H := fun t => A*h t-B*2
  have hF (t : ℝ) : HasDerivAt F (G t) t := by
    have hx := (hasDerivAt_id' t).sub_const x
    have hz := (hasDerivAt_id' t).sub_const z
    simpa only [F,G,one_mul,mul_one] using!
      ((((hf t).sub_const (f x)).const_mul A).sub (hx.const_mul C)).sub ((hx.mul hz).const_mul B)
  have hG (t : ℝ) : HasDerivAt G (H t) t := by
    have hx := (hasDerivAt_id' t).sub_const x
    have hz := (hasDerivAt_id' t).sub_const z
    simpa only [G,H,one_add_one_eq_two] using!
      (((hg t).const_mul A).sub_const C).sub ((hz.add hx).const_mul B)
  -- 三点处的零值由插值系数保证。二阶零值恰好等价于清分母后的差商公式。
  have h₁ : F x = 0 := by simp [F]
  have h₂ : F y = 0 := by unfold F A B C L; ring
  have h₃ : F z = 0 := by unfold F A B C L; ring
  obtain ⟨t,ht,he⟩ := three_zeros F G H hF hG hxy hyz h₁ h₂ h₃
  refine ⟨t,ht,?_⟩
  unfold H A B L at he
  linear_combination he

/-- 两端值至多为 M 时，中间值加上二阶修正项也至多为 M。 -/
theorem middle_bound (f g h : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t)
    {x y z M : ℝ} (hxy : x < y) (hyz : y < z) (hx : |f x| ≤ M) (hz : |f z| ≤ M) :
    ∃ t ∈ Ioo x z, |2*f y + (y-x)*(z-y)*h t| ≤ 2*M := by
  obtain ⟨t,ht,he⟩ := divided_difference f g h hf hg hxy hyz
  have hx' := sub_pos.mpr hxy
  have hz' := sub_pos.mpr hyz
  have h₀ := sub_pos.mpr (hxy.trans hyz)
  refine ⟨t,ht,?_⟩
  -- 乘回正的总跨度后，剩下的是两端函数值的非负加权和。
  apply (mul_le_mul_iff_right₀ h₀).mp
  rw [← abs_of_pos h₀,← abs_mul,abs_of_pos h₀,he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ : |(z-y)*f x+(y-x)*f z| ≤ (z-y)*M+(y-x)*M := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos hz',abs_of_pos hx']
    exact add_le_add (mul_le_mul_of_nonneg_left hx hz'.le) (mul_le_mul_of_nonneg_left hz hx'.le)
  linarith

/-- 三点横坐标相距至少一且不超过 W 时，若二阶导数下界超过 4M，
中间值必超过 M，又有依赖二阶导数上界的定量控制。 -/
theorem middle_gap (f g h : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t)
    {x y z M W K : ℝ} (hxy : 1 ≤ y-x) (hyz : 1 ≤ z-y) (hw : z-x ≤ W)
    (hx : |f x| ≤ M) (hz : |f z| ≤ M) (hc : ∀ t ∈ Icc x z, 4*M < |h t| ∧ |h t| ≤ K) :
    M < |f y| ∧ 2*|f y| ≤ 2*M+W^2*K := by
  obtain ⟨t,ht,hm⟩ := middle_bound f g h hf hg (by linarith : x < y) (by linarith : y < z) hx hz
  obtain ⟨hbig,hsmall⟩ := hc t (Ioo_subset_Icc_self ht)
  let E := (y-x)*(z-y)*h t
  -- 中间修正项的绝对值夹在导数下界和 W² 倍导数上界之间。
  have hE : 4*M < |E| ∧ |E| ≤ W^2*K := by
    rw [show E = _ from rfl,abs_mul,abs_mul,abs_of_pos (by linarith : 0 < y-x),
      abs_of_pos (by linarith : 0 < z-y)]
    constructor
    · have h₁ : 1 ≤ (y-x)*(z-y) := one_le_mul_of_one_le_of_one_le hxy hyz
      exact hbig.trans_le (le_mul_of_one_le_left (abs_nonneg _) h₁)
    · rw [sq]
      have hx' : 0 ≤ y-x := by linarith
      have hz' : 0 ≤ z-y := by linarith
      exact mul_le_mul (mul_le_mul (by linarith) (by linarith) hz' (by linarith)) hsmall
        (abs_nonneg _) (mul_self_nonneg _)
  -- 分别对修正项、两倍中间值应用三角不等式，得到所需的一对严格与非严格界。
  change |2*f y + E| ≤ 2*M at hm
  have h₁ : |E| ≤ |2*f y + E| + |2*f y| := by
    simpa using abs_sub (2*f y + E) (2*f y)
  have h₂ : |2*f y| ≤ |2*f y + E| + |E| := by
    simpa using abs_sub (2*f y + E) E
  rw [abs_mul 2 (f y),abs_of_pos (by norm_num : (0:ℝ)<2)] at h₁ h₂
  constructor <;> linarith [hE.1,hE.2]

end Conjectures.Goldbach.SectorPacking.Newton.Cusp

/-!
## 小窗里的整数行列式排斥

在一个矩形内，要求竖直导数绝对值至少为 L。两端函数值都小的弦，
在某一点有小的一阶方向导数。若同样方向在矩形内的二阶方向导数
绝对值介于 4M 与 K 之间，则宽度 W 的窗口内至多有两个整数小值点。
关键不等式是 W(4M+W²K)<2L，用于排除非零整数行列式。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton.Cusp

open Set

/-- 过点 (a,b) 且斜率为 q 的直线在横坐标 t 处的纵坐标。 -/
noncomputable def line (a b q t : ℝ) : ℝ := b+q*(t-a)

/-- 目标函数和它在两个坐标方向的一、二阶导数。 -/
structure Jet where
  val : ℝ → ℝ → ℝ
  dx : ℝ → ℝ → ℝ
  dy : ℝ → ℝ → ℝ
  dxx : ℝ → ℝ → ℝ
  dxy : ℝ → ℝ → ℝ
  dyy : ℝ → ℝ → ℝ

/-- 斜率为 q 的方向上的一阶导数。 -/
noncomputable def Jet.first (J : Jet) (q x y : ℝ) : ℝ := J.dx x y + q*J.dy x y

/-- 斜率为 q 的方向上的二阶导数。 -/
noncomputable def Jet.second (J : Jet) (q x y : ℝ) : ℝ :=
  J.dxx x y + 2*q*J.dxy x y + q^2*J.dyy x y

/-- 只需沿线的一元求导等式，包括竖直方向。 -/
structure Smooth (J : Jet) : Prop where
  vertical : ∀ x y, HasDerivAt (J.val x) (J.dy x y) y
  first : ∀ a b q t, HasDerivAt (fun s => J.val s (line a b q s))
    (J.first q t (line a b q t)) t
  second : ∀ a b q t, HasDerivAt (fun s => J.first q s (line a b q s))
    (J.second q t (line a b q t)) t

/-- 用闭矩形保证整条弦及各竖直线段都可以使用导数界。 -/
structure Box where
  xmin : ℝ
  xmax : ℝ
  ymin : ℝ
  ymax : ℝ

/-- 点落在指定矩形中的条件。 -/
def Box.Has (B : Box) (x y : ℝ) : Prop :=
  x ∈ Icc B.xmin B.xmax ∧ y ∈ Icc B.ymin B.ymax

/-- 矩形内绝对值至多 M 的整数点。 -/
def Small (B : Box) (J : Jet) (M : ℝ) (z : ℤ × ℤ) : Prop :=
  B.Has z.1 z.2 ∧ |J.val z.1 z.2| ≤ M

/-- 小窗排斥所需的局部导数条件。二阶条件仅在接近切线的方向上要求。 -/
structure Estimates (B : Box) (J : Jet) (M W L K : ℝ) : Prop where
  pos : 0 ≤ M
  width : 0 < W
  high : 2*M < L
  thin : W*(4*M+W^2*K) < 2*L
  vertical : ∀ x y, B.Has x y → L ≤ |J.dy x y|
  curvature : ∀ a b q, B.Has a b → |J.first q a b| ≤ 2*M →
    ∀ x y, B.Has x y → 4*M < |J.second q x y| ∧ |J.second q x y| ≤ K

variable {B : Box} {J : Jet} {M W L K : ℝ}

/-- 两端都在矩形中的弦，整条弦也在矩形中。 -/
theorem chord_mem {a b c d q t : ℝ} (ha : B.Has a b) (hc : B.Has c d)
    (he : line a b q c = d) (ht : t ∈ Icc a c) : B.Has t (line a b q t) := by
  refine ⟨⟨ha.1.1.trans ht.1,ht.2.trans hc.1.2⟩,?_⟩
  rw [← he] at hc
  unfold line at hc ⊢
  rcases le_total 0 q with h|h
  · exact ⟨ha.2.1.trans (le_add_of_nonneg_right (mul_nonneg h (sub_nonneg.mpr ht.1))),
      (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 (le_refl a)) h) b).trans hc.2.2⟩
  · exact ⟨hc.2.1.trans (add_le_add_right
      (mul_le_mul_of_nonpos_left (sub_le_sub ht.2 (le_refl a)) h) b),
      (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr ht.1))).trans ha.2.2⟩

/-- 竖直方向的导数下界给出同一横坐标下两点的函数值间隔。 -/
theorem vertical_sep (hj : Smooth J) (hb : Estimates B J M W L K)
    {x y z : ℝ} (hy : B.Has x y) (hz : B.Has x z) :
    L*|y-z| ≤ |J.val x y - J.val x z| := by
  -- 先以严格有序的两个纵坐标为端点应用一次中值定理，随后再处理相等和逆序。
  have step (a b : ℝ) (ha : B.Has x a) (hb' : B.Has x b) (hlt : a < b) :
      L*|b-a| ≤ |J.val x b - J.val x a| := by
    obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (J.val x) (J.dy x) hlt
      (fun t _ => (hj.vertical x t).continuousAt.continuousWithinAt) (fun t _ => hj.vertical x t)
    have hu' : B.Has x u := ⟨ha.1,ha.2.1.trans hu.1.le,hu.2.le.trans hb'.2.2⟩
    have hv := hb.vertical x u hu'
    rw [he,abs_div] at hv
    exact (le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hlt.ne'))).mp hv
  rcases lt_trichotomy z y with h|h|h
  · exact step _ _ hz hy h
  · simp [h]
  · rw [abs_sub_comm y z,abs_sub_comm (J.val x y)]
    exact step _ _ hy hz h

/-- 在同一竖线上两个小值整数点的纵坐标必须相等。 -/
theorem unique_vertical (hj : Smooth J) (hb : Estimates B J M W L K)
    {z w : ℤ × ℤ} (hz : Small B J M z) (hw : Small B J M w) (he : z.1 = w.1) : z = w := by
  apply Prod.ext he
  have hw₁ : B.Has z.1 w.2 := by rw [he]; exact hw.1
  have hw₂ : |J.val z.1 w.2| ≤ M := by rw [he]; exact hw.2
  by_contra hne
  have hsep : 1 ≤ |(z.2:ℝ)-w.2| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  have hl : 0 ≤ L := by linarith [hb.high,hb.pos]
  have h₀ := le_mul_of_one_le_right hl hsep
  have h₁ := vertical_sep hj hb hz.1 hw₁
  have h₂ := (abs_sub _ _).trans (add_le_add hz.2 hw₂)
  linarith [hb.high]

/-- 三个整数点不共线时，第三点到弦的竖直距离乘以弦的横向跨度至少为一。
该乘积正是一个非零整数行列式的绝对值。 -/
theorem integer_area (a b c d x y : ℤ) (q : ℝ) (hac : a < c)
    (he : line a b q c = d) (hne : line a b q x ≠ (y:ℝ)) :
    1 ≤ ((c:ℝ)-a)*|line a b q x - y| := by
  -- 先在整数环内定义有向面积，避免从斜率的实数表达式判断整性。
  let Z := (c-a)*(b-y)+(d-b)*(x-a)
  have h : (0:ℝ) < c-(a:ℝ) := sub_pos.mpr (by exact_mod_cast hac)
  have hZ : (Z:ℝ) = ((c:ℝ)-a)*(line a b q x - y) := by
    unfold Z
    push_cast
    rw [← he]
    unfold line
    ring
  -- 横向跨度为正，竖直偏差非零，因此面积的绝对值至少为一。
  have hn : Z ≠ 0 := by
    intro hz
    have hn' := mul_ne_zero h.ne' (sub_ne_zero.mpr hne)
    exact hn' (by rw [← hZ,hz,Int.cast_zero])
  have h₀ : (1:ℝ) ≤ |(Z:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rwa [hZ,abs_mul,abs_of_pos h] at h₀

end Conjectures.Goldbach.SectorPacking.Newton.Cusp

/-!
## 临界带中三点的排除

在两端点相连的直线上用一次中值定理，找到切向导数小的一点。
再用二阶差商控制中间横坐标处的弦上函数值。
由此得到与竖直方向积分间隔及非零整数行列式不相容的不等式。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton.Cusp

open Set

variable {B : Box} {J : Jet} {M W L K : ℝ}

/-- 对连接两个小值点的弦，在同一矩形内得到二阶方向导数的上下界。 -/
theorem chord_curvature (hj : Smooth J) (hb : Estimates B J M W L K)
    {a b c d q : ℝ} (ha : B.Has a b) (hc : B.Has c d)
    (ha' : |J.val a b| ≤ M) (hc' : |J.val c d| ≤ M)
    (hsep : 1 ≤ c-a) (he : line a b q c = d) :
    ∀ x y, B.Has x y → 4*M < |J.second q x y| ∧ |J.second q x y| ≤ K := by
  have hlt : a < c := by linarith
  obtain ⟨t,ht,hs⟩ := exists_hasDerivAt_eq_slope (fun s => J.val s (line a b q s))
    (fun s => J.first q s (line a b q s)) hlt
    (fun t _ => (hj.first a b q t).continuousAt.continuousWithinAt) (fun t _ => hj.first a b q t)
  apply hb.curvature t (line a b q t) q (chord_mem ha hc he (Ioo_subset_Icc_self ht))
  rw [hs,he,show line a b q a = b by simp [line],abs_div,abs_of_pos (sub_pos.mpr hlt)]
  apply (div_le_iff₀ (sub_pos.mpr hlt)).mpr
  have h₁ := (abs_sub _ _).trans (add_le_add hc' ha')
  have h₂ := le_mul_of_one_le_right (show 0 ≤ 2*M by linarith [hb.pos]) hsep
  linarith

/-- 当弦上中点与实际整数点不同且竖直导数有下界时，
整数行列式必给出与小窗宽度相冲突的下界。 -/
theorem area_contradiction (hb : Estimates B J M W L K)
    {s d v : ℝ} (hd : 0 ≤ d) (harea : 1 ≤ s*d) (hs : s ≤ W)
    (hv : L*d ≤ v) (hv' : 2*v ≤ 4*M+W^2*K) : False := by
  have hl : 0 ≤ L := by linarith [hb.pos,hb.high]
  have hs' := harea.trans (mul_le_mul_of_nonneg_right hs hd)
  have hlo := le_mul_of_one_le_right (show 0 ≤ 2*L by linarith) hs'
  have hhi := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hv (show (0:ℝ)≤2 by norm_num)).trans hv')
    hb.width.le
  linarith only [hlo,hhi,hb.thin]

/-- 在小窗中，横坐标严格递增的三个整数小值点不可能同时存在。 -/
theorem no_three (hj : Smooth J) (hb : Estimates B J M W L K)
    {A X C : ℤ × ℤ} (hA : Small B J M A) (hX : Small B J M X) (hC : Small B J M C)
    (hAX : A.1 < X.1) (hXC : X.1 < C.1) (hw : (C.1:ℝ)-A.1 ≤ W) : False := by
  let a := (A.1:ℝ)
  let b := (A.2:ℝ)
  let c := (C.1:ℝ)
  let d := (C.2:ℝ)
  let x := (X.1:ℝ)
  let y := (X.2:ℝ)
  -- 横坐标为三个严格递增的整数，两个相邻间距都至少为一。
  have h₁ : 1 ≤ x-a := by
    unfold x a
    exact_mod_cast (show (1:ℤ) ≤ X.1-A.1 by omega)
  have h₂ : 1 ≤ c-x := by
    unfold c x
    exact_mod_cast (show (1:ℤ) ≤ C.1-X.1 by omega)
  have h₃ : 1 ≤ c-a := by linarith
  let q := (d-b)/(c-a)
  have he : line a b q c = d := by
    rw [line,show q = _ from rfl,div_mul_cancel₀ _ (by linarith : c-a ≠ 0),add_sub_cancel]
  -- 二阶下界排除中间点在弦上，二阶上界控制弦与中间点的距离。
  have hcurv := chord_curvature hj hb hA.1 hC.1 hA.2 hC.2 h₃ he
  have hcm (t : ℝ) (ht : t ∈ Icc a c) : B.Has t (line a b q t) :=
    chord_mem hA.1 hC.1 he ht
  let f := fun t => J.val t (line a b q t)
  have hfa : |f a| ≤ M := by simpa [f,line] using hA.2
  have hfc : |f c| ≤ M := by unfold f; rw [he]; exact hC.2
  obtain ⟨hbig,hsml⟩ := middle_gap f _ _ (hj.first a b q) (hj.second a b q)
    h₁ h₂ hw hfa hfc (fun t ht => hcurv _ _ (hcm t ht))
  have hne : line a b q x ≠ y := by
    intro h
    have hx : |f x| ≤ M := by unfold f; rw [h]; exact hX.2
    exact hbig.not_ge hx
  -- 非零行列式的绝对值至少一，而竖直导数与小窗宽度使它严格小于一。
  have hdet := integer_area A.1 A.2 C.1 C.2 X.1 X.2 q (hAX.trans hXC) he hne
  have hsep := vertical_sep hj hb (hcm x ⟨by linarith,by linarith⟩) hX.1
  have hv : |f x - J.val x y| ≤ |f x| + M :=
    (abs_sub _ _).trans (add_le_add le_rfl hX.2)
  exact area_contradiction hb (abs_nonneg _) hdet hw hsep (by
    change 2*|f x - J.val x y| ≤ _
    linarith only [hsml,hv])

/-- 具有指定宽度的任一窗口内，整数小值点至多有两个。 -/
theorem window_count (hj : Smooth J) (hb : Estimates B J M W L K) (T : Finset (ℤ × ℤ))
    (ht : ∀ z ∈ T, Small B J M z) (hw : ∀ z ∈ T, ∀ w ∈ T, (z.1:ℝ)-w.1 ≤ W) : T.card ≤ 2 := by
  have hinj : Set.InjOn Prod.fst ↑T :=
    fun z hz w hw' he => unique_vertical hj hb (ht z hz) (ht w hw') he
  let S := T.image Prod.fst
  have hs : S.card = T.card := Finset.card_image_of_injOn hinj
  by_contra! h
  -- 按横坐标排序，选出三个严格递增的坐标及其原像。
  let e := S.orderEmbOfFin hs
  let i : Fin T.card := ⟨0,by omega⟩
  let j : Fin T.card := ⟨1,by omega⟩
  let k : Fin T.card := ⟨2,h⟩
  obtain ⟨A,hA,ha⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hs i)
  obtain ⟨X,hX,hx⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hs j)
  obtain ⟨C,hC,hc⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hs k)
  refine no_three hj hb (ht A hA) (ht X hX) (ht C hC) ?_ ?_ (hw C hC A hA)
  · rw [ha,hx]
    exact e.strictMono (show i < j from Nat.zero_lt_succ _)
  · rw [hx,hc]
    exact e.strictMono (show j < k from Nat.lt_succ_self _)

/-- 按横坐标划分为等长窗口，得到整个矩形内的计数。 -/
theorem box_count (hj : Smooth J) (hb : Estimates B J M W L K) (hx : B.xmin ≤ B.xmax)
    (T : Finset (ℤ × ℤ)) (ht : ∀ z ∈ T, Small B J M z) :
    (T.card:ℝ) ≤ 2*((B.xmax-B.xmin)/W+1) := by
  -- 从矩形左边界起算窗口编号。最右端落在整倍宽度上时也给它预留一个编号。
  let u := fun z : ℤ × ℤ => ((z.1:ℝ)-B.xmin)/W
  let i := fun z : ℤ × ℤ => ⌊u z⌋₊
  let n := ⌊(B.xmax-B.xmin)/W⌋₊ + 1
  have hle (z : ℤ × ℤ) (hz : z ∈ T) : 0 ≤ u z :=
    div_nonneg (sub_nonneg.mpr (ht z hz).1.1.1) hb.width.le
  have hmem (z : ℤ × ℤ) (hz : z ∈ T) : i z ∈ Finset.range n := by
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right
      (sub_le_sub (ht z hz).1.1.2 le_rfl) hb.width.le))
  -- 若总点数大于两倍的窗口数，则某个窗口至少容纳三个点。
  have hcard : T.card ≤ n*2 := by
    by_contra! h
    obtain ⟨j,_,hj'⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := i) hmem (n := 2) (by simpa using h)
    apply hj'.not_ge
    refine window_count hj hb _ (fun z hz => ht z (Finset.mem_filter.mp hz).1) ?_
    intro z hz w hw
    -- 同一编号的向下取整约束保证任意两横坐标之差至多为 W。
    have hz' : u z < (i z:ℝ)+1 := Nat.lt_floor_add_one _
    have hw' : (i w:ℝ) ≤ u w := Nat.floor_le (hle w (Finset.mem_filter.mp hw).1)
    rw [(Finset.mem_filter.mp hz).2] at hz'
    rw [(Finset.mem_filter.mp hw).2] at hw'
    have h₀ : u z - u w ≤ 1 := by linarith
    rw [show u z - u w = ((z.1:ℝ)-w.1)/W by unfold u; rw [← sub_div,sub_sub_sub_cancel_right]] at h₀
    simpa using (div_le_iff₀ hb.width).mp h₀
  -- 最后对窗口数量去掉向下取整，换成矩形总宽度与窗口宽度之比。
  have hn : (n:ℝ) ≤ (B.xmax-B.xmin)/W+1 := by
    unfold n
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx) hb.width.le)) le_rfl
  have hcard' : (T.card:ℝ) ≤ (n:ℝ)*2 := by exact_mod_cast hcard
  linarith

end Conjectures.Goldbach.SectorPacking.Newton.Cusp

/-!
## 将几何排斥的导数条件落实为整系数多项式的偏导

对任意双变量整系数多项式及可微参数曲线证明求导公式。
把公式应用于竖直线和一般非竖直直线，即可构造前述抽象导数数据。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton.Cusp

open Set

open MvPolynomial

/-- 沿可微参数曲线对二元整系数多项式求导。 -/
theorem param_deriv (P : Poly) (x y : ℝ → ℝ) {u v t : ℝ}
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => aeval ![x s,y s] P)
      (u * aeval ![x t,y t] (pderiv 0 P) + v * aeval ![x t,y t] (pderiv 1 P)) t := by
  -- 按常数、加法和乘以坐标三个构造归纳，保持求值后的导数公式。
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [pderiv_C,map_zero,mul_zero,add_zero,aeval_C]
    exact hasDerivAt_const _ _
  | add P Q hp hq =>
    simp only [map_add]
    convert hp.add hq using 1
    ring
  | mul_X P i hp =>
    -- 对两个变量逐一使用乘法法则，并代入相应的坐标导数。
    fin_cases i
    · simp [pderiv_X]
      convert hp.mul hx using 1
      ring
    · simp [pderiv_X]
      convert hp.mul hy using 1
      ring

/-- 由整系数多项式构造函数值和一、二阶偏导数组。 -/
noncomputable def polyJet (P : Poly) : Jet where
  val x y := aeval ![x,y] P
  dx x y := aeval ![x,y] (pderiv 0 P)
  dy x y := aeval ![x,y] (pderiv 1 P)
  dxx x y := aeval ![x,y] (pderiv 0 (pderiv 0 P))
  dxy x y := aeval ![x,y] (pderiv 0 (pderiv 1 P))
  dyy x y := aeval ![x,y] (pderiv 1 (pderiv 1 P))

/-- 直线上的一阶求导等式。 -/
theorem line_deriv (P : Poly) (a b q t : ℝ) :
    HasDerivAt (fun s => (polyJet P).val s (line a b q s))
      ((polyJet P).first q t (line a b q t)) t := by
  have hl : HasDerivAt (line a b q) q t := by
    simpa only [line,mul_one] using! (((hasDerivAt_id' t).sub_const a).const_mul q).const_add b
  simpa only [polyJet,Jet.first,one_mul] using!
    param_deriv P (fun s => s) (line a b q) (hasDerivAt_id' t) hl

/-- 一阶公式再用一次，并交换混合偏导的次序，得到所需的二阶公式。 -/
theorem poly_smooth (P : Poly) : Smooth (polyJet P) := by
  -- 竖直线的两个坐标导数为零和一。一般直线的一阶情形已有专用公式。
  refine ⟨?_,line_deriv P,?_⟩
  · intro x y
    simpa only [polyJet,zero_mul,one_mul,zero_add] using!
      param_deriv P (fun _ => x) (fun t => t) (hasDerivAt_const y x) (hasDerivAt_id' y)
  · intro a b q t
    -- 再沿同一直线求导一次，用混合偏导交换合并两个交叉项。
    have hd := (line_deriv (pderiv 0 P) a b q t).add
      ((line_deriv (pderiv 1 P) a b q t).const_mul q)
    convert hd using 1
    · rfl
    simp only [Jet.second,Jet.first,polyJet]
    rw [pderiv_comm 1 0 P]
    ring

end Conjectures.Goldbach.SectorPacking.Newton.Cusp

/-!
## 归一化曲率在临界方向附近的稳定性

令 u,v 为归一化的一阶偏导，A,B,C 为归一化的三个二阶偏导。
若 v 非零且切向斜率 −u/v 的二阶方向导数非零，则附近所有使
一阶方向导数足够小的斜率都享有统一的二阶导数上下界。
一阶与二阶偏导允许在两个不同的邻近点取值。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton.Cusp

open Set

/-- 斜率 q 对应的二阶方向导数。 -/
noncomputable def bend (A B C q : ℝ) : ℝ := A + 2*q*B + q^2*C

/-- 对非零 v 解出斜率 q=(e−u)/v，再以六个实变量的连续性同时控制各误差。 -/
theorem stable_curvature (u v A B C : ℝ) (hv : v ≠ 0) (hb : bend A B C (-u/v) ≠ 0) :
    ∃ δ l k : ℝ, 0 < δ ∧ 0 < l ∧ 0 < k ∧ ∀ u' v' A' B' C' : ℝ,
      |u'-u| < δ → |v'-v| < δ → |A'-A| < δ → |B'-B| < δ → |C'-C| < δ →
      l ≤ |v'| ∧ ∀ q : ℝ, |u'+q*v'| < δ → l ≤ |bend A' B' C' q| ∧ |bend A' B' C' q| ≤ k := by
  -- 把斜率写成（方向导数减横偏导）除以纵偏导。分母在中心处非零。
  let F := fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
    bend z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 ((z.2.2.2.2.2-z.1) / z.2.1)
  have hc : ContinuousAt F (u,v,A,B,C,0) := by
    unfold F bend
    fun_prop (disch := exact hv)
  let d := bend A B C (-u/v)
  have hd : 0 < |d| := abs_pos.mpr hb
  have hv' : 0 < |v| := abs_pos.mpr hv
  -- 连续性使曲率变化小于中心绝对值的一半，同时单独保证纵偏导远离零。
  obtain ⟨η,hη,hh⟩ := Metric.continuousAt_iff.mp hc (|d|/2) (half_pos hd)
  let δ := min η (|v|/2)
  let l := min (|d|/2) (|v|/2)
  refine ⟨δ,l,2*|d|,lt_min hη (half_pos hv'),lt_min (half_pos hd) (half_pos hv'),
    by positivity,?_⟩
  intro a b x y z ha hb' hx hy hz
  have h₁ : |v|/2 ≤ |b| := by
    have h := abs_sub_abs_le_abs_sub v b
    rw [abs_sub_comm] at h
    linarith [hb'.trans_le (min_le_right _ _)]
  have hne : b ≠ 0 := abs_pos.mp ((half_pos hv').trans_le h₁)
  refine ⟨(min_le_right _ _).trans h₁,?_⟩
  intro q hq
  -- 在第六个坐标代入一阶方向导数，恢复恰好指定的斜率。
  have hclose : dist (a,b,x,y,z,a+q*b) (u,v,A,B,C,0) < η := by
    have up {w : ℝ} (h : w < δ) : w < η := h.trans_le (min_le_left _ _)
    simp only [Prod.dist_eq,Real.dist_eq,max_lt_iff,sub_zero]
    exact ⟨up ha,up hb',up hx,up hy,up hz,up hq⟩
  -- 用两次反三角不等式分别控制曲率绝对值的下界和上界。
  have h := hh hclose
  change dist (bend x y z ((a+q*b-a)/b)) (bend A B C ((0-u)/v)) < |d|/2 at h
  rw [add_sub_cancel_left,mul_div_cancel_right₀ _ hne,zero_sub,Real.dist_eq] at h
  change |bend x y z q - d| < |d|/2 at h
  have h₂ := abs_sub_abs_le_abs_sub d (bend x y z q)
  rw [abs_sub_comm] at h₂
  have h₃ := abs_sub_abs_le_abs_sub (bend x y z q) d
  exact ⟨(min_le_left _ _).trans (by linarith),by linarith⟩

end Conjectures.Goldbach.SectorPacking.Newton.Cusp

/-!
## 权 (2,3) 的十二次主面在二重根处的几何量

记主面为 G，令 D=∂ᵥG。对正二重根 (a,1)，加权欧拉等式给出
D=0，Dᵥ 非零，切向斜率为 3/(2a)。沿该方向的二阶导数乘以
4a² 恰好是 −3Dᵥ。这样无需先把主面显式写成二项式的平方。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton.Cusp

open Set

open Polynomial Filter Topology

/-- 在给定缩放点的一组偏导数。 -/
noncomputable def profile (P : Poly) (t x y : ℝ) (i j : ℕ) : ℝ :=
  rescale P 2 3 12 i j t x y

/-- 对 D=∂ᵥG，证明临界点处的竖直导数与切向二阶导数同时非零。 -/
theorem center {P : Poly} (ht : TopLayer P 2 3 12) {a : ℝ} (ha : 0 < a)
    (hm : 2 = (asReal (face P 2 3 12 0)).rootMultiplicity a) :
    let r := profile P 0 a 1
    r 0 2 ≠ 0 ∧ bend (r 2 1) (r 1 2) (r 0 3) (-(r 1 1)/r 0 2) ≠ 0 := by
  intro r
  -- 二重性使一阶偏导为零而二阶纵偏导非零。这正是隐式切线可以解出的条件。
  have hv : r 0 2 ≠ 0 := (ht.leading_partials (by decide) (by decide) ha.ne' hm).2
  have hz : r 0 1 = 0 := by
    have e := ht.mixed (by decide) 0 1 a (by omega)
    have hlt : 0+1 < (asReal (face P 2 3 12 0)).rootMultiplicity a := by omega
    rw [show (derivative^[0+1] (asReal (face P 2 3 12 0))).eval a = 0 from
      isRoot_iterate_derivative_of_lt_rootMultiplicity hlt,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (by positivity)
  -- 欧拉恒等式用于 D、Dᵤ、Dᵥ。
  have h₁ : 3*r 0 2 = -(2*a*r 1 1) := by
    have e := ht.euler 0 1 a 1
    change rescale P 2 3 12 0 1 0 a 1 = 0 at hz
    rw [hz] at e
    norm_num at e
    exact e
  have h₂ : 3*r 1 2 = 7*r 1 1-2*a*r 2 1 := by
    have e := ht.euler 1 1 a 1
    norm_num at e
    exact e
  have h₃ : 3*r 0 3 = 6*r 0 2-2*a*r 1 2 := by
    have e := ht.euler 0 2 a 1
    norm_num at e
    exact e
  -- 消去三个欧拉式里的混合偏导，切线方向上的二阶导数只剩非零纵偏导的倍数。
  have hs : -(r 1 1)/r 0 2 = 3/(2*a) := by
    apply (div_eq_div_iff hv (by positivity)).mpr
    linear_combination -h₁
  have he : 4*a^2*bend (r 2 1) (r 1 2) (r 0 3) (-(r 1 1)/r 0 2) = -3*r 0 2 := by
    rw [hs,bend]
    calc
      _ = 4*a^2*r 2 1 + 12*a*r 1 2 + 9*r 0 3 := by field_simp; ring
      _ = _ := by linear_combination 7*h₁ + 2*a*h₂ + 3*h₃
  refine ⟨hv,?_⟩
  intro hzero
  rw [hzero,mul_zero] at he
  exact mul_ne_zero (by norm_num : (-3:ℝ) ≠ 0) hv he.symm

/-- 对所需的有限个偏导统一选择一个邻域半径。 -/
theorem profile_close (P : Poly) (a : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t x y : ℝ, |t| < δ → |x-a| < δ → |y-1| < δ →
      ∀ i : ℕ, i ≤ 2 → ∀ j : ℕ, j ≤ 3 →
        |profile P t x y i j - profile P 0 a 1 i j| < η := by
  -- 对每一阶偏导选择可用半径，再在包含所有所需阶数的有限矩形中取最小值。
  have near (i j : ℕ) := rescale_box P 2 3 12 i j a 1 hη
  choose r hr hclose using near
  let T := Finset.range 3 ×ˢ Finset.range 4
  let f := fun ij : ℕ × ℕ => r ij.1 ij.2
  have hne : T.Nonempty := ⟨(0,0),by simp [T]⟩
  obtain ⟨m,_,hmin⟩ := Finset.exists_min_image T f hne
  refine ⟨f m,hr _ _,?_⟩
  intro t x y ht hx hy i hi j hj
  have hle : f m ≤ r i j := hmin (i,j) (by simp [T]; omega)
  exact hclose i j t x y (ht.trans_le hle) (hx.trans_le hle) (hy.trans_le hle)

end Conjectures.Goldbach.SectorPacking.Newton.Cusp

/-!
## 临界带中的尺度选择

引入 w>1，把横向、纵向的自然尺度分别写成 w⁸ 与 w¹²。
函数值取上界 w¹⁸，小窗长度取 w。归一化的一阶、二阶偏导数在
非零极限附近受控，因而下列严格幂次比较保证窗口估计有效。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton.Cusp

open Set

open Filter

/-- 高次数正首项最终严格超过任意指定的低次数单项式。 -/
theorem power_separation (c d : ℝ) (hd : 0 < d) (m n : ℕ) (hmn : m < n) :
    ∀ᶠ w : ℝ in atTop, c*w^m < d*w^n := by
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_gt_atTop (c/d)] with w hw h
  have h₁ := (div_lt_iff₀ hd).mp h
  have h₂ : 0 < w := by linarith
  calc
    c*w^m < w*d*w^m := mul_lt_mul_of_pos_right h₁ (pow_pos h₂ _)
    _ = d*w^(m+1) := by ring
    _ ≤ d*w^n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw.le hmn) hd.le

/-- 取尺度参数充分大，使全部几何约束与根邻域约束同时满足。 -/
theorem scale_threshold {δ η l : ℝ} (k : ℝ) (hδ : 0 < δ) (hη : 0 < η) (hl : 0 < l) :
    ∀ᶠ w : ℝ in atTop, 1 < w ∧ |(w^4)⁻¹| < δ ∧ 2*w^18 < w^28*η ∧
      2*w^18 < w^24*l ∧ 4*w^18 < w^20*l ∧
      w*(4*w^18+w^2*(w^20*k)) < 2*(w^24*l) := by
  -- 面积不等式左侧的两个幂次为 19 和 23，均严格小于右侧的 24。
  filter_upwards [eventually_gt_atTop (1:ℝ),
    power_separation 1 δ hδ 0 4 (by decide),
    power_separation 2 η hη 18 28 (by decide),
    power_separation 2 l hl 18 24 (by decide),
    power_separation 4 l hl 18 20 (by decide),
    power_separation 4 l hl 19 24 (by decide),
    power_separation k l hl 23 24 (by decide)] with w hw h₁ h₂ h₃ h₄ h₅ h₆
  have hw' : 0 < w := by linarith
  -- 令两项分别小于 l·w²⁴，合并后即得窗口所要求的严格面积界。
  refine ⟨hw,?_,by rwa [mul_comm (w^28)],by rwa [mul_comm (w^24)],
    by rwa [mul_comm (w^20)],?_⟩
  · rw [abs_of_pos (by positivity),← one_div,div_lt_iff₀ (by positivity)]
    simpa using h₁
  · linarith only [h₅,h₆]

end Conjectures.Goldbach.SectorPacking.Newton.Cusp

/-!
## 将临界盒上的导数转化为归一化数据

采用 w⁸ 与 w¹² 的坐标尺度。待估多项式是 P 的纵向偏导。
相应的竖直导数、沿斜率 q 的一阶与二阶方向导数的尺度分别为
w²⁴、w²⁸ 与 w²⁰，归一化后的斜率为 q/w⁴。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton.Cusp

open Set

open MvPolynomial Filter

/-- 矩形中心附近的归一化变量。 -/
noncomputable def data (P : Poly) (w x y : ℝ) : ℕ → ℕ → ℝ :=
  profile P (w^4)⁻¹ (x/w^8) (y/w^12)

/-- 从通用缩放等式中消去导数项左边的正幂。 -/
theorem scale_eq {P : Poly} (ht : TopLayer P 2 3 12) {w : ℝ} (hw : 0 < w)
    (x y : ℝ) (i j d : ℕ) (hd : 2*i+3*j+d=12) :
    aeval ![x,y] ((pderiv 0)^[i] ((pderiv 1)^[j] P)) = w^(4*d)*data P w x y i j := by
  have h := ht.scale i j (w^4) (x/w^8) (y/w^12) (by positivity)
  rw [show (w^4)^2 = w^8 by ring,show (w^4)^3 = w^12 by ring,
    mul_div_cancel₀ _ (by positivity),mul_div_cancel₀ _ (by positivity)] at h
  apply mul_left_cancel₀ (show (w^4)^(2*i+3*j) ≠ 0 by positivity)
  rw [h,← mul_assoc,pow_mul,← pow_add,hd]
  rfl

/-- 竖直导数的归一化等式。 -/
theorem scale_dy {P : Poly} (ht : TopLayer P 2 3 12) {w : ℝ} (hw : 0 < w) (x y : ℝ) :
    (polyJet (pderiv 1 P)).dy x y = w^24*data P w x y 0 2 :=
  scale_eq ht hw x y 0 2 6 rfl

/-- 归一化后，斜率 q 与纵向导数的乘积只贡献 q/w⁴ 倍的归一化纵向导数。 -/
theorem scale_first {P : Poly} (ht : TopLayer P 2 3 12) {w : ℝ} (hw : 0 < w)
    (x y q : ℝ) :
    (polyJet (pderiv 1 P)).first q x y =
      w^28*(data P w x y 1 1 + (q/w^4)*data P w x y 0 2) := by
  have hx : (polyJet (pderiv 1 P)).dx x y = w^28*data P w x y 1 1 :=
    scale_eq ht hw x y 1 1 7 rfl
  rw [Jet.first,hx,scale_dy ht hw]
  field_simp

/-- 二阶方向导数三个分量的归一化等式。 -/
theorem scale_second {P : Poly} (ht : TopLayer P 2 3 12) {w : ℝ} (hw : 0 < w)
    (x y q : ℝ) :
    (polyJet (pderiv 1 P)).second q x y =
      w^20*bend (data P w x y 2 1) (data P w x y 1 2) (data P w x y 0 3) (q/w^4) := by
  have hxx : (polyJet (pderiv 1 P)).dxx x y = w^20*data P w x y 2 1 :=
    scale_eq ht hw x y 2 1 5 rfl
  have hxy : (polyJet (pderiv 1 P)).dxy x y = w^16*data P w x y 1 2 :=
    scale_eq ht hw x y 1 2 4 rfl
  have hyy : (polyJet (pderiv 1 P)).dyy x y = w^12*data P w x y 0 3 :=
    scale_eq ht hw x y 0 3 3 rfl
  rw [Jet.second,hxx,hxy,hyy,bend]
  field_simp

/-- 用归一化坐标的误差半径定义实矩形。 -/
noncomputable def localBox (a ρ w : ℝ) : Box :=
  ⟨(a-ρ)*w^8,(a+ρ)*w^8,(1-ρ)*w^12,(1+ρ)*w^12⟩

/-- 在正尺度下，归一化坐标的绝对误差界等价于落入实矩形。 -/
theorem localBox_iff (a ρ x y : ℝ) {w : ℝ} (hw : 0 < w) :
    (localBox a ρ w).Has x y ↔ |x/w^8-a| ≤ ρ ∧ |y/w^12-1| ≤ ρ := by
  simp only [localBox,Box.Has,Set.mem_Icc,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,
    le_div_iff₀ (show 0 < w^8 by positivity),div_le_iff₀ (show 0 < w^8 by positivity),
    le_div_iff₀ (show 0 < w^12 by positivity),div_le_iff₀ (show 0 < w^12 by positivity)]
  rw [neg_add_eq_sub,neg_add_eq_sub,add_comm ρ a,add_comm ρ (1:ℝ)]

end Conjectures.Goldbach.SectorPacking.Newton.Cusp

/-!
## 二重临界方向的局部整数点数上界

以 w⁸,w¹² 为坐标尺度，分别在归一化中心 (a,1) 的一个固定小矩形内取点。
纵向偏导绝对值至多 w¹⁸ 时，按长度为 w 的小窗划分，每窗至多两个点。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton.Cusp

open Set

open Filter MvPolynomial

/-- 在正二重根附近选定一个固定宽度，使大尺度的矩形满足小窗排斥条件。 -/
theorem eventual_estimates {P : Poly} (ht : TopLayer P 2 3 12) {a : ℝ} (ha : 0 < a)
    (hm : 2 = (asReal (face P 2 3 12 0)).rootMultiplicity a) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ w : ℝ in atTop, ∃ L K : ℝ,
      Estimates (localBox a ρ w) (polyJet (pderiv 1 P)) (w^18) w L K := by
  -- 先在归一化中心验证非退化，再把中心的稳定半径转成对实坐标的统一限制。
  let r := profile P 0 a 1
  obtain ⟨hv,hb⟩ := center ht ha hm
  obtain ⟨η,l,k,hη,hl,_,hstable⟩ :=
    stable_curvature (r 1 1) (r 0 2) (r 2 1) (r 1 2) (r 0 3) hv hb
  obtain ⟨δ,hδ,hn⟩ := profile_close P a hη
  let ρ := δ/2
  refine ⟨ρ,half_pos hδ,?_⟩
  filter_upwards [scale_threshold k hδ hη hl] with w hw
  obtain ⟨hw₁,hw₂,hq,hh,hL,hK⟩ := hw
  have hw : 0 < w := by linarith
  -- 在整个固定矩形中同时控制所需的五个偏导。允许两点不同。
  let B := localBox a ρ w
  have hdata (x y : ℝ) (hxy : B.Has x y) (i j : ℕ) (hi : i ≤ 2) (hj : j ≤ 3) :
      |data P w x y i j - r i j| < η := by
    obtain ⟨hx,hy⟩ := (localBox_iff _ _ _ _ hw).mp hxy
    have hρ : ρ < δ := half_lt_self hδ
    exact hn _ _ _ hw₂ (hx.trans_lt hρ) (hy.trans_lt hρ) i hi j hj
  have hboth (x y X Y : ℝ) (hxy : B.Has x y) (hXY : B.Has X Y) :=
    hstable _ _ _ _ _ (hdata x y hxy 1 1 (by decide) (by decide))
      (hdata x y hxy 0 2 (by decide) (by decide))
      (hdata X Y hXY 2 1 (by decide) (by decide))
      (hdata X Y hXY 1 2 (by decide) (by decide))
      (hdata X Y hXY 0 3 (by decide) (by decide))
  -- 把小的一阶方向导数除以 w²⁸，在另一点得到二阶界后再乘回 w²⁰。
  refine ⟨w^24*l,w^20*k,by positivity,hw,hh,hK,?_,?_⟩
  · intro x y hxy
    rw [scale_dy ht hw,abs_mul,abs_of_pos (by positivity : 0 < w^24)]
    exact mul_le_mul_of_nonneg_left (hboth x y x y hxy hxy).1 (by positivity)
  · intro x y q hxy hsmall X Y hXY
    -- 一阶小量归一化后小于 η，故可使用切向曲率的稳定性。
    rw [scale_first ht hw,abs_mul,abs_of_pos (by positivity : 0 < w^28)] at hsmall
    have hs := (mul_lt_mul_iff_right₀ (show 0 < w^28 by positivity)).mp (hsmall.trans_lt hq)
    obtain ⟨h₁,h₂⟩ := (hboth x y X Y hxy hXY).2 (q/w^4) hs
    rw [scale_second ht hw,abs_mul,abs_of_pos (by positivity : 0 < w^20)]
    exact ⟨hL.trans_le (mul_le_mul_of_nonneg_left h₁ (by positivity)),
      mul_le_mul_of_nonneg_left h₂ (by positivity)⟩

/-- 临界点附近的矩形整数点数为 O(w⁷)。其中 w¹² 对应原纵坐标的量级。 -/
theorem local_count {P : Poly} (ht : TopLayer P 2 3 12) {a : ℝ} (ha : 0 < a)
    (hm : 2 = (asReal (face P 2 3 12 0)).rootMultiplicity a) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ᶠ w : ℝ in atTop, ∀ T : Finset Pt,
      (∀ z ∈ T, |(z.1:ℝ)/w^8-a| ≤ ρ ∧ |(z.2:ℝ)/w^12-1| ≤ ρ ∧
        |aeval ![(z.1:ℝ),(z.2:ℝ)] (pderiv 1 P)| ≤ w^18) →
      (T.card:ℝ) ≤ C*w^7 := by
  -- 取能够同时保证导数控制和窗口面积限制的统一起点。
  obtain ⟨ρ,hρ,h⟩ := eventual_estimates ht ha hm
  refine ⟨ρ,4*ρ+2,hρ,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with w h hw T hT
  obtain ⟨L,K,hB⟩ := h
  have hw' : 0 < w := by linarith
  have hwidth : (localBox a ρ w).xmin ≤ (localBox a ρ w).xmax :=
    mul_le_mul_of_nonneg_right (by linarith : a-ρ ≤ a+ρ) (by positivity)
  -- 在横向总宽度 2ρ·w⁸ 的矩形中，以 w 为窗口宽度调用整数点计数。
  have hc := box_count (poly_smooth _) hB hwidth T (by
    intro z hz
    obtain ⟨hx,hy,hM⟩ := hT z hz
    exact ⟨(localBox_iff _ _ _ _ hw').mpr ⟨hx,hy⟩,hM⟩)
  -- 窗口个数至多为 2ρ·w⁷+1，常数项可由 w≥1 吸收。
  have hratio : ((localBox a ρ w).xmax-(localBox a ρ w).xmin)/w = 2*ρ*w^7 := by
    simp only [localBox]
    field_simp
    ring
  rw [hratio] at hc
  linarith only [hc,one_le_pow₀ hw.le (n := 7)]

end Conjectures.Goldbach.SectorPacking.Newton.Cusp

/-!
## 从临界中心的矩形计数转入纵向倍增带

把 w 从 r 到 2r 的区间覆盖为有限个相对长度很短的区间。
以每个区间的右端 W 作为基准尺度，点值上界 w¹⁸ 自动满足 W¹⁸ 的上界。
坐标的变化只涉及 (w/W)⁸ 和 (w/W)¹²，故每块都可放入已处理的局部矩形。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton.Cusp

open Set

open Filter MvPolynomial

/-- 用与 r 无关的有限个相对短区间覆盖 [r,2r]。 -/
theorem tile_cover {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ ∀ r : ℝ, 0 < r → ∃ W : ℕ → ℝ,
      (∀ j < d, r ≤ W j ∧ W j ≤ 3*r) ∧
      ∀ w ∈ Icc r (2*r), ∃ j < d, w ≤ W j ∧ |w/W j-1| < ε := by
  -- 取 n 使 1/n<ε，随后按步长 r/n 划分区间，额外保留最右端点的编号。
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity : (0:ℝ)<1/ε) hn
  have hεn : 1 < (n:ℝ)*ε := (div_lt_iff₀ hε).mp hn
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from by exact_mod_cast hn')
  let W := fun (r : ℝ) (j : ℕ) => (((n:ℝ)+j+1)*r)/(n:ℝ)
  refine ⟨n+1,Nat.succ_pos _,?_⟩
  intro r hr
  have bounds (j : ℕ) (hj : j < n+1) : r ≤ W r j ∧ W r j ≤ 3*r := by
    have hj' : (j:ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ hj)
    unfold W
    rw [le_div_iff₀ hn',div_le_iff₀ hn']
    constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hr.le]
  refine ⟨W r,bounds,?_⟩
  intro w hw
  -- 按相对于左端点的距离选取编号，落在分界线上时归入右侧窗口。
  let t := (n:ℝ)*(w-r)/r
  let j := ⌊t⌋₊
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hn'.le (sub_nonneg.mpr hw.1)) hr.le
  have hu : t ≤ n := (div_le_iff₀ hr).mpr (mul_le_mul_of_nonneg_left (by linarith [hw.2]) hn'.le)
  have hj : j < n+1 := Nat.lt_succ_of_le (by exact_mod_cast (Nat.floor_le ht).trans hu)
  have h₁ := (le_div_iff₀ hr).mp (show (j:ℝ) ≤ (n:ℝ)*(w-r)/r from Nat.floor_le ht)
  have h₂ := (div_lt_iff₀ hr).mp (show (n:ℝ)*(w-r)/r < (j:ℝ)+1 from Nat.lt_floor_add_one _)
  have hw' : w ≤ W r j := (le_div_iff₀ hn').mpr (by linarith only [h₂])
  have hW : 0 < W r j := hr.trans_le (bounds j hj).1
  have he : W r j * n = ((n:ℝ)+j+1)*r := div_mul_cancel₀ _ hn'.ne'
  -- 取右端点，偏移至多 r/n，严格小于 ε 倍的该端点。
  have hsmall : W r j - w < ε*W r j := by
    apply (mul_lt_mul_iff_left₀ hn').mp
    have h₃ := mul_lt_mul_of_pos_right hεn hW
    linarith only [he,h₁,h₃,(bounds j hj).1]
  refine ⟨j,hj,hw',?_⟩
  rw [abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ hW,div_lt_iff₀ hW]
  constructor <;> linarith [mul_pos hε hW]

/-- 相对缩放接近一时，原临界带的点保持在指定的局部矩形内。 -/
theorem close_ratio (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x t : ℝ, |x-a| < ε → |t-1| < ε →
      |x*t^8-a| ≤ ρ ∧ |t^12-1| ≤ ρ := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => (p.1*p.2^8,p.2^12)) (a,1) := by fun_prop
  obtain ⟨ε,hε,h⟩ := Metric.continuousAt_iff.mp hc ρ hρ
  refine ⟨ε,hε,?_⟩
  intro x t hx ht
  have he := h (x := (x,t)) (by simpa [Prod.dist_eq,Real.dist_eq] using And.intro hx ht)
  simpa [Prod.dist_eq,Real.dist_eq] using he.le

/-- 实数形式的纤维计数，允许同一个全局上界作用于所有纤维。 -/
theorem tile_sum (T : Finset Pt) (d : ℕ) (i : Pt → ℕ) (B : ℝ) (hi : ∀ z ∈ T, i z < d)
    (hb : ∀ j < d, ((T.filter (fun z => i z = j)).card:ℝ) ≤ B) :
    (T.card:ℝ) ≤ d*B := by
  have hmap : ∀ z ∈ T, i z ∈ Finset.range d := fun z hz => Finset.mem_range.mpr (hi z hz)
  -- 每点归入唯一编号，先将总和写成逐个编号的纤维计数，再代入统一上界。
  have hs := Finset.sum_fiberwise_of_maps_to hmap (fun _ => (1:ℝ))
  calc
    _ = ∑ j ∈ Finset.range d, ((T.filter (fun z => i z = j)).card:ℝ) := by simpa using hs.symm
    _ ≤ ∑ _j ∈ Finset.range d, B := Finset.sum_le_sum (fun j hj => hb j (Finset.mem_range.mp hj))
    _ = d*B := by simp

end Conjectures.Goldbach.SectorPacking.Newton.Cusp

/-!
## 临界带的十二分之七次幂估计

令 w 为纵坐标的十二次方根。斜率为 2/3 的归一化恰好将横坐标除以 w⁸。
在 Y≤v<2Y 的倍增带中，Y^(1/12)≤w≤2Y^(1/12)。
由有限相对覆盖将所有点转入已处理的矩形，求和得到 O(Y^(7/12)) 的计数。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton.Cusp

open Set

open Filter MvPolynomial

/-- 在纵坐标的十二次方根从 r 到 2r 的范围内使用固定个局部矩形。 -/
theorem root_count {P : Poly} (ht : TopLayer P 2 3 12) {a : ℝ} (ha : 0 < a)
    (hm : 2 = (asReal (face P 2 3 12 0)).rootMultiplicity a) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ (T : Finset Pt) (w : Pt → ℝ),
      (∀ z ∈ T, w z ∈ Icc r (2*r) ∧ (z.2:ℝ) = (w z)^12 ∧ |(z.1:ℝ)/(w z)^8-a| < ε ∧
        |aeval ![(z.1:ℝ),(z.2:ℝ)] (pderiv 1 P)| ≤ (w z)^18) →
      (T.card:ℝ) ≤ C*r^7 := by
  -- 局部矩形的容许半径先决定归一化误差，再决定相对短区间的个数。
  obtain ⟨ρ,C,hρ,hC,h⟩ := local_count ht ha hm
  obtain ⟨ε,hε,hclose⟩ := close_ratio a hρ
  obtain ⟨d,hd,hcov⟩ := tile_cover hε
  obtain ⟨W₀,h₀⟩ := eventually_atTop.mp h
  refine ⟨ε,(d:ℝ)*C*3^7,hε,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop W₀] with r hr h₀' T w hw
  obtain ⟨W,hW,hsel⟩ := hcov r hr
  -- 每个点选择一个覆盖它的右端点，使所有点被分到互不相交的编号中。
  choose! i hi using fun z hz => hsel (w z) (hw z hz).1
  have hcard : (T.card:ℝ) ≤ d*(C*(3*r)^7) := by
    refine tile_sum T d i _ (fun z hz => (hi z hz).1) ?_
    intro j hj
    have hw₁ := (hW j hj).1
    have hw₂ := (hW j hj).2
    -- 对固定编号调用局部计数，并用所有右端点都不超过 3r 消除编号依赖。
    refine (h₀ (W j) (h₀'.trans hw₁) _ ?_).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr.le.trans hw₁) hw₂ _) hC.le)
    intro z hz
    obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hz
    obtain ⟨hu,hv,hx,he⟩ := hw z hz
    obtain ⟨_,hs,ht'⟩ := hi z hz
    rw [hz'] at hs ht'
    -- W 是所在小区间的右端点，纵坐标为 w¹²，因此两次缩放只差幂比值。
    have hpos := hr.trans_le hu.1
    obtain ⟨h₁,h₂⟩ := hclose _ _ hx ht'
    have hrat : (z.1:ℝ)/(w z)^8*(w z/W j)^8 = (z.1:ℝ)/(W j)^8 := by
      rw [div_pow,← mul_div_assoc,div_mul_cancel₀ _ (by positivity)]
    rw [hrat] at h₁
    rw [div_pow,← hv] at h₂
    exact ⟨h₁,h₂,he.trans (pow_le_pow_left₀ hpos.le hs _)⟩
  exact hcard.trans_eq (by ring)

/-- 纵坐标位于 [Y,2Y) 时，其十二次方根位于 [r,2r]，r=Y^(1/12)。 -/
theorem root_interval {Y v : ℝ} (hY : 0 < Y) (hlo : Y ≤ v) (hhi : v < 2*Y) :
    v^((1:ℝ)/12) ∈ Icc (Y^((1:ℝ)/12)) (2*Y^((1:ℝ)/12)) := by
  have hv := hY.trans_le hlo
  refine ⟨Real.rpow_le_rpow hY.le hlo (by norm_num),?_⟩
  by_contra! h
  have hlt := pow_lt_pow_left₀ h (by positivity) (show (12:ℕ) ≠ 0 by decide)
  rw [mul_pow,← Real.rpow_mul_natCast hY.le,← Real.rpow_mul_natCast hv.le] at hlt
  norm_num at hlt
  linarith

/-- 斜率 2/3、权 4、重数 2 的临界带。纵向偏导足够小的整数点
在每一个充分大的纵向倍增带中至多为常数乘以 Y^(7/12)。 -/
theorem dyadic_count {P : Poly} (ht : TopLayer P 2 3 12) {a : ℝ} (ha : 0 < a)
    (hm : 2 = (asReal (face P 2 3 12 0)).rootMultiplicity a) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ Y : ℝ in atTop, ∀ T : Finset Pt,
      (∀ z ∈ T, Y ≤ (z.2:ℝ) ∧ (z.2:ℝ) < 2*Y ∧
        |(z.1:ℝ)/(z.2:ℝ)^((2:ℝ)/3)-a| < δ ∧
        |aeval ![(z.1:ℝ),(z.2:ℝ)] (pderiv 1 P)| ≤ Y^((3:ℝ)/2)) →
      (T.card:ℝ) ≤ C*Y^((7:ℝ)/12) := by
  obtain ⟨δ,C,hδ,hC,h⟩ := root_count ht ha hm
  -- Y 趋于无穷时其十二次方根也趋于无穷，因此可直接转移尺度起点。
  have hpow : Tendsto (fun Y : ℝ => Y^((1:ℝ)/12)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  refine ⟨δ,C,hδ,hC,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),hpow.eventually h] with Y hY hr T hT
  have h₇ : (Y^((1:ℝ)/12))^7 = Y^((7:ℝ)/12) := by
    rw [← Real.rpow_mul_natCast hY.le]
    norm_num
  rw [← h₇]
  -- 逐点取真实纵坐标的十二次方根，三个自然幂次分别恢复纵坐标、角度和偏导阈值。
  apply hr T (fun z => (z.2:ℝ)^((1:ℝ)/12))
  intro z hz
  obtain ⟨hlo,hhi,hx,he⟩ := hT z hz
  have hv := hY.trans_le hlo
  refine ⟨root_interval hY hlo hhi,?_,?_,?_⟩
  · rw [← Real.rpow_mul_natCast hv.le]
    norm_num
  · rw [← Real.rpow_mul_natCast hv.le]
    norm_num
    exact hx
  · rw [← Real.rpow_mul_natCast hv.le]
    norm_num
    exact he.trans (Real.rpow_le_rpow hY.le hlo (by norm_num))

end Conjectures.Goldbach.SectorPacking.Newton.Cusp
