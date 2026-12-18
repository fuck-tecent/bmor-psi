import Mathlib
import Conjectures.Goldbach.FfsumOdd.Rectangle

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternStrip in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/



section PatternSpline

/-!
# 窄条带的三次样条截断

设 x = 100s。用八个正部三次幂组合出所需过渡，x ≤ 32 及 x ≥ 44 时为零，
35 ≤ x ≤ 41 时恰为 1/2−s。二阶导数是分段线性函数，其 Lipschitz 界直接
来自正部函数。这样三阶差分不需要在各个结点处存在三阶导数。
-/

namespace OddGoldbach.Pattern.Spline

open Set

noncomputable section

/-- 正部的幂，在零点右侧是通常幂。 -/
def cut (n : ℕ) (x : ℝ) : ℝ := (max x 0)^n

/-- 低端四个节点的权重。 -/
def rise (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  16*f (x-32) - 49*f (x-33) + 50*f (x-34) - 17*f (x-35)

/-- 高端四个节点的权重。 -/
def fall (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  7*f (x-41) - 22*f (x-42) + 23*f (x-43) - 8*f (x-44)

/-- 将两组四个节点相减。 -/
def blend (f : ℝ → ℝ) (s : ℝ) : ℝ := rise f (100*s) - fall f (100*s)

/-- 窄条带对侧的平滑测试。 -/
def g (s : ℝ) : ℝ := blend (cut 3) s / 600

/-- 样条的一阶导数。 -/
def g₁ (s : ℝ) : ℝ := blend (cut 2) s / 2

/-- 样条的二阶导数。 -/
def g₂ (s : ℝ) : ℝ := 100 * blend (cut 1) s

/-- 非正点处正部的正次幂为零。 -/
theorem cut_zero {x : ℝ} (h : x ≤ 0) {n : ℕ} (hn : n ≠ 0) : cut n x = 0 := by
  rw [cut,max_eq_right h,zero_pow hn]

/-- 非负点处无需截断。 -/
theorem cut_pow {x : ℝ} (h : 0 ≤ x) (n : ℕ) : cut n x = x^n := by
  rw [cut,max_eq_left h]

/-- 二次及更高正部幂在零点可微。 -/
theorem cut_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (cut (n+2)) ((↑(n+2 : ℕ) : ℝ) * cut (n+1) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [cut_zero hx.le (Nat.succ_ne_zero _),mul_zero]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hx] with y hy using cut_zero hy.le (Nat.succ_ne_zero _)
  · rw [cut_zero le_rfl (Nat.succ_ne_zero _),mul_zero]
    -- 在结点拼接左右导数。两个导数均为零。
    have hl : HasDerivWithinAt (cut (n+2)) 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const 0 _ (0:ℝ)).congr_of_mem
        (fun _ h => cut_zero h (Nat.succ_ne_zero _)) self_mem_Iic
    have hr : HasDerivWithinAt (cut (n+2)) 0 (Ici 0) 0 := by
      have hp : HasDerivAt (fun y : ℝ => y^(n+2)) 0 0 := by
        simpa only [show n+2-1 = n+1 by omega,zero_pow (Nat.succ_ne_zero _),mul_zero]
          using hasDerivAt_pow (n+2) (0:ℝ)
      exact hp.hasDerivWithinAt.congr_of_mem (fun _ h => cut_pow h _) self_mem_Ici
    simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using hl.union hr
  · rw [cut_pow hx.le]
    refine (hasDerivAt_pow (n+2) x).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hx] with y hy using cut_pow hy.le _

/-- 平移并放大一百倍后对八项同时求导。 -/
private theorem blend_deriv (f f' : ℝ → ℝ) (c : ℝ)
    (hf : ∀ x, HasDerivAt f (c*f' x) x) (s : ℝ) :
    HasDerivAt (blend f) (100*c*blend f' s) s := by
  have hh (a : ℝ) : HasDerivAt (fun t : ℝ => f (100*t-a))
      ((c*f' (100*s-a))*100) s := by
    have ht : HasDerivAt (fun t : ℝ => 100*t-a) 100 s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).const_mul 100).sub_const a
    exact (hf _).comp s ht
  have h₁ := ((((hh 32).const_mul 16).sub ((hh 33).const_mul 49)).add
    ((hh 34).const_mul 50)).sub ((hh 35).const_mul 17)
  have h₂ := ((((hh 41).const_mul 7).sub ((hh 42).const_mul 22)).add
    ((hh 43).const_mul 23)).sub ((hh 44).const_mul 8)
  convert! h₁.sub h₂ using 1
  unfold blend rise fall
  ring

/-- 平滑函数的导数公式。 -/
theorem g_deriv (s : ℝ) : HasDerivAt g (g₁ s) s := by
  have hf (x : ℝ) : HasDerivAt (cut 3) (3*cut 2 x) x := by
    have hh := cut_deriv 1 x
    norm_num at hh
    exact hh
  convert! (blend_deriv _ _ _ hf s).div_const 600 using 1
  unfold g₁
  ring

/-- 平滑函数的一阶导数再次可微。 -/
theorem g₁_deriv (s : ℝ) : HasDerivAt g₁ (g₂ s) s := by
  have hf (x : ℝ) : HasDerivAt (cut 2) (2*cut 1 x) x := by
    have hh := cut_deriv 0 x
    norm_num at hh
    exact hh
  convert! (blend_deriv _ _ _ hf s).div_const 2 using 1
  unfold g₂
  ring

/-- 二阶导数的全局 Lipschitz 界。各节点系数绝对值之和为 192。 -/
theorem g₂_lipschitz (s t : ℝ) : |g₂ s - g₂ t| ≤ 1920000 * |s-t| := by
  have hh (k : ℝ) :
      |cut 1 (100*s-k) - cut 1 (100*t-k)| ≤ 100 * |s-t| := by
    simp only [cut,pow_one]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 100)]
  unfold g₂ blend rise fall
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp (hh 32),abs_le.mp (hh 33),abs_le.mp (hh 34),
    abs_le.mp (hh 35),abs_le.mp (hh 41),abs_le.mp (hh 42),abs_le.mp (hh 43),abs_le.mp (hh 44)]

end

end OddGoldbach.Pattern.Spline

end PatternSpline

section PatternSplineBounds

/-!
# 样条的区间恒等式与前三个全局界

在两个长度 0.03 的过渡区内，四个正部的上界分别为 3、2、1、0。
将正负系数分开估计即可得到需要的常数。过渡区之外则直接展开多项式。
-/

namespace OddGoldbach.Pattern.Spline

noncomputable section

/-- 正部幂在给定的非负上界内。 -/
private theorem cut_box (n : ℕ) {x b : ℝ} (hx : x ≤ b) (hb : 0 ≤ b) :
    0 ≤ cut n x ∧ cut n x ≤ b^n := by
  have hm : 0 ≤ max x 0 := le_max_right _ _
  exact ⟨pow_nonneg hm _,pow_le_pow_left₀ hm (max_le hx hb) _⟩

/-- 在低端过渡之前，第一组全部为零。 -/
theorem rise_zero {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : x ≤ 32) : rise (cut n) x = 0 := by
  unfold rise
  rw [cut_zero (by linarith : x-32 ≤ 0) hn,cut_zero (by linarith : x-33 ≤ 0) hn,
      cut_zero (by linarith : x-34 ≤ 0) hn,cut_zero (by linarith : x-35 ≤ 0) hn]
  ring

/-- 在高端过渡之前，第二组全部为零。 -/
theorem fall_zero {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : x ≤ 41) : fall (cut n) x = 0 := by
  unfold fall
  rw [cut_zero (by linarith : x-41 ≤ 0) hn,cut_zero (by linarith : x-42 ≤ 0) hn,
      cut_zero (by linarith : x-43 ≤ 0) hn,cut_zero (by linarith : x-44 ≤ 0) hn]
  ring

/-- 低端过渡中的正负分组估计。 -/
private theorem rise_box {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : x ≤ 35) :
    -49*2^n ≤ rise (cut n) x ∧ rise (cut n) x ≤ 16*3^n + 50 := by
  have h₀ := cut_box n (show x-32 ≤ 3 by linarith) (by norm_num)
  have h₁ := cut_box n (show x-33 ≤ 2 by linarith) (by norm_num)
  have h₂ := cut_box n (show x-34 ≤ 1 by linarith) (by norm_num)
  rw [one_pow] at h₂
  rw [rise,cut_zero (by linarith : x-35 ≤ 0) hn]
  constructor <;> linarith

/-- 高端过渡中的正负分组估计。 -/
private theorem fall_box {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : x ≤ 44) :
    -22*2^n ≤ fall (cut n) x ∧ fall (cut n) x ≤ 7*3^n + 23 := by
  have h₀ := cut_box n (show x-41 ≤ 3 by linarith) (by norm_num)
  have h₁ := cut_box n (show x-42 ≤ 2 by linarith) (by norm_num)
  have h₂ := cut_box n (show x-43 ≤ 1 by linarith) (by norm_num)
  rw [one_pow] at h₂
  rw [fall,cut_zero (by linarith : x-44 ≤ 0) hn]
  constructor <;> linarith

/-- 低端四项全部进入多项式区后只剩一次式与其导数。 -/
theorem rise_full {x : ℝ} (hx : 35 ≤ x) :
    rise (cut 3) x = 300-6*x ∧ rise (cut 2) x = -2 ∧ rise (cut 1) x = 0 := by
  simp only [rise,cut_pow (by linarith : 0 ≤ x-32),cut_pow (by linarith : 0 ≤ x-33),
    cut_pow (by linarith : 0 ≤ x-34),cut_pow (by linarith : 0 ≤ x-35)]
  constructor
  · ring
  constructor <;> ring

/-- 高端四项全部进入多项式区后与低端完全相同。 -/
theorem fall_full {x : ℝ} (hx : 44 ≤ x) :
    fall (cut 3) x = 300-6*x ∧ fall (cut 2) x = -2 ∧ fall (cut 1) x = 0 := by
  simp only [fall,cut_pow (by linarith : 0 ≤ x-41),cut_pow (by linarith : 0 ≤ x-42),
    cut_pow (by linarith : 0 ≤ x-43),cut_pow (by linarith : 0 ≤ x-44)]
  constructor
  · ring
  constructor <;> ring

/-- 样条在左端零区。 -/
theorem g_left {s : ℝ} (h : s ≤ 32/100) : g s = 0 := by
  rw [g,blend,rise_zero (by decide) (by linarith),fall_zero (by decide) (by linarith)]
  ring

/-- 样条在右端零区。 -/
theorem g_right {s : ℝ} (h : 44/100 ≤ s) : g s = 0 := by
  rw [g,blend,(rise_full (show 35 ≤ 100*s by linarith)).1,
    (fall_full (show 44 ≤ 100*s by linarith)).1]
  ring

/-- 两个过渡区之间精确等于原权重。 -/
theorem g_middle {s : ℝ} (h : 35/100 ≤ s) (h' : s ≤ 41/100) : g s = 1/2 - s := by
  rw [g,blend,(rise_full (show 35 ≤ 100*s by linarith)).1,fall_zero (by decide) (by linarith)]
  ring

/-- 三个实值函数在整条实线上分别由 1、100、10000 控制。 -/
theorem bounds (s : ℝ) : |g s| ≤ 1 ∧ |g₁ s| ≤ 100 ∧ |g₂ s| ≤ 10000 := by
  simp only [g,g₁,g₂,blend,abs_le]
  rcases le_or_gt (100*s) 35 with h | h
  · -- 第一组只需用正部幂的箱形界，第二组尚未开始。
    have h₃ := rise_box (n := 3) (by decide) h
    have h₂ := rise_box (n := 2) (by decide) h
    have h₁ := rise_box (n := 1) (by decide) h
    have hz : 100*s ≤ 41 := by linarith
    rw [fall_zero (by decide) hz,fall_zero (by decide) hz,fall_zero (by decide) hz]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
  obtain ⟨ha,hb,hc⟩ := rise_full h.le
  rw [ha,hb,hc]
  rcases le_or_gt (100*s) 41 with k | k
  · -- 中间段完全是线性函数。
    rw [fall_zero (by decide) k,fall_zero (by decide) k,fall_zero (by decide) k]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
  rcases le_or_gt (100*s) 44 with t | t
  · -- 第二组处在过渡区。
    have h₃ := fall_box (n := 3) (by decide) t
    have h₂ := fall_box (n := 2) (by decide) t
    have h₁ := fall_box (n := 1) (by decide) t
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
  obtain ⟨hd,he,hf⟩ := fall_full t.le
  rw [hd,he,hf]
  norm_num

end

end OddGoldbach.Pattern.Spline

end PatternSplineBounds

section PatternDifference

/-!
# 三阶有限差分

先在指定的一组小因子 A 上求带符号标记和，这正是以各个质量为步长的差分。
每移去一个因子，用一次中值估计取得相应的质量。最后一阶只用二阶导数的
Lipschitz 界。全程不需要质量互异，重复步长由标号区分。
-/

namespace OddGoldbach.Pattern

open Finset

noncomputable section

variable {α : Type*}

/-- 从 s 开始按 A 的各质量取差分，单步约定为当前值减去平移后的值。 -/
def diff (w : α → ℝ) (A : Finset α) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑ S ∈ A.powerset, sign S * f (s+mass w S)

/-- 对空集取差分就是原函数。 -/
theorem diff_empty (w : α → ℝ) (f : ℝ → ℝ) (s : ℝ) :
    diff w ∅ f s = f s := by simp [diff,sign,mass]

/-- 加入一个因子恰好再作一次差分。 -/
theorem diff_insert [DecidableEq α] (w : α → ℝ) (f : ℝ → ℝ) (s : ℝ)
    {x : α} {A : Finset α} (hx : x ∉ A) :
    diff w (insert x A) f s = diff w A f s - diff w A f (s+w x) := by
  unfold diff
  rw [sum_powerset_insert hx,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun S hs => ?_
  have h := notMem_mono (mem_powerset.mp hs) hx
  simp only [sign_insert h,mass,sum_insert h,add_assoc,neg_mul]

/-- 差分和求导可交换。 -/
theorem diff_deriv (w : α → ℝ) (A : Finset α) {f f' : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (f' s) s) (s : ℝ) :
    HasDerivAt (diff w A f) (diff w A f' s) s := by
  unfold diff
  exact HasDerivAt.fun_sum (A := fun S t => sign S * f (t+mass w S)) (u := A.powerset)
    fun S _ => ((hf _).comp_add_const s (mass w S)).const_mul (sign S)

/-- k 个因子时，对差分的统一乘积界。 -/
def DiffBound (α : Type*) (f : ℝ → ℝ) (k : ℕ) (C : ℝ) : Prop :=
  ∀ (w : α → ℝ) (A : Finset α), Large w 0 A → A.card = k →
    ∀ s : ℝ, |diff w A f s| ≤ C * ∏ i ∈ A, w i

/-- 零阶只用逐点上界。 -/
theorem diff_zero {f : ℝ → ℝ} {C : ℝ} (hf : ∀ s, |f s| ≤ C) :
    DiffBound α f 0 C := by
  intro w A _ ha s
  rw [card_eq_zero.mp ha,diff_empty,prod_empty,mul_one]
  exact hf s

/-- 一阶只用全局 Lipschitz 界。 -/
theorem diff_one {f : ℝ → ℝ} {C : ℝ} (hf : ∀ s t, |f s - f t| ≤ C * |s-t|) :
    DiffBound α f 1 C := by
  classical
  intro w A hw ha s
  obtain ⟨x,rfl⟩ := card_eq_one.mp ha
  have hx := hw x (mem_singleton_self _)
  rw [prod_singleton]
  change |diff w (insert x ∅) f s| ≤ _
  rw [diff_insert w f s (notMem_empty x),diff_empty,diff_empty]
  simpa only [show s-(s+w x) = -w x by ring,abs_neg,abs_of_nonneg hx] using hf s (s+w x)

/-- 从导数的 k 阶差分界上升到原函数的 k+1 阶差分界。 -/
theorem diff_next {f f' : ℝ → ℝ} {k : ℕ} {C : ℝ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (h : DiffBound α f' k C) : DiffBound α f (k+1) C := by
  classical
  intro w A hw ha s
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  have hk : (A.erase x).card = k := by rw [card_erase_of_mem hx,ha,Nat.add_sub_cancel]
  have hw' := hw.subset (erase_subset x A)
  have hs : s ≤ s+w x := le_add_of_nonneg_right (hw x hx)
  -- 取一条长度 w x 的线段，对其余因子的差分用中值估计。
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := s) (b := s+w x) (f := diff w (A.erase x) f) (f' := diff w (A.erase x) f')
    (C := C * ∏ i ∈ A.erase x, w i)
    (fun t _ => (diff_deriv w _ hf t).hasDerivWithinAt)
    (fun t _ => by rw [Real.norm_eq_abs]; exact h w _ hw' hk t)
    (s+w x) (Set.right_mem_Icc.mpr hs)
  rw [Real.norm_eq_abs,add_sub_cancel_left,abs_sub_comm] at he
  rw [← insert_erase hx,diff_insert w f s (notMem_erase x A),prod_insert (notMem_erase x A)]
  exact he.trans_eq (by ring)

/-- 样条各阶差分常数，超过三阶的值不使用。 -/
def diffCost : ℕ → ℝ
  | 0 => 1
  | 1 => 100
  | 2 => 10000
  | _ => 1920000

/-- 样条在前四阶的显式乘积界。 -/
theorem spline_diff {w : α → ℝ} {A : Finset α} (hw : Large w 0 A) (ha : A.card ≤ 3)
    (s : ℝ) : |diff w A Spline.g s| ≤ diffCost A.card * ∏ i ∈ A, w i := by
  rcases show A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3 by omega with h | h | h | h
  · rw [h]
    exact diff_zero (fun t => (Spline.bounds t).1) w A hw h s
  · rw [h]
    exact diff_next Spline.g_deriv (diff_zero (fun t => (Spline.bounds t).2.1)) w A hw h s
  · rw [h]
    exact diff_next Spline.g_deriv (diff_next Spline.g₁_deriv
      (diff_zero (fun t => (Spline.bounds t).2.2))) w A hw h s
  · rw [h]
    exact diff_next Spline.g_deriv (diff_next Spline.g₁_deriv
      (diff_one Spline.g₂_lipschitz)) w A hw h s

end

end OddGoldbach.Pattern

end PatternDifference

section PatternSelection

/-!
# 取出至多三个最小因子

在二进尺度 t 上考虑所有质量小于 t 的因子。如果最大尺度 0.01 中不足三个，
把它们全部取出。否则在相邻的两个尺度间找到计数第一次降到三个以下的位置。
取出三个，其中包括所有小于半尺度的因子。此论证允许质量相同的因子并列。
-/

namespace OddGoldbach.Pattern

open Finset

noncomputable section

variable {α : Type*}

/-- 由 0.01 开始反复二分。 -/
def scale (n : ℕ) : ℝ := (1/100)/2^n

/-- 各尺度严格正。 -/
theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

/-- 相邻尺度相差一倍。 -/
theorem scale_succ (n : ℕ) : scale (n+1) = scale n / 2 := by
  rw [scale,scale,pow_succ]
  ring

/-- 所有尺度不超过 0.01。 -/
theorem scale_le (n : ℕ) : scale n ≤ 1/100 := by
  unfold scale
  exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

/-- 二进尺度的前缀和不超过 0.02。 -/
theorem sum_scale (n : ℕ) : ∑ i ∈ range n, scale i ≤ 1/50 := by
  have he : (∑ i ∈ range n, scale i) + 2*scale n = 1/50 := by
    induction n with
    | zero => norm_num [scale]
    | succ n ih =>
      rw [sum_range_succ,scale_succ]
      linarith
  linarith [scale_pos n]

/-- 给定尺度以下的全部因子。 -/
def below (w : α → ℝ) (X : Finset α) (t : ℝ) : Finset α := X.filter fun i => w i < t

/-- 从计数跨越阈值的有限序列中找出相邻的两个尺度。 -/
private theorem adjacent (f : ℕ → ℕ) (n : ℕ) (h₀ : 3 ≤ f 0) (hn : f (n+1) < 3) :
    ∃ k ≤ n, 3 ≤ f k ∧ f (k+1) < 3 := by
  induction n with
  | zero => exact ⟨0,le_rfl,h₀,hn⟩
  | succ n ih =>
    by_cases h : 3 ≤ f (n+1)
    · exact ⟨n+1,le_rfl,h,hn⟩
    obtain ⟨k,hk,h₁,h₂⟩ := ih (lt_of_not_ge h)
    exact ⟨k,by omega,h₁,h₂⟩

variable [DecidableEq α]

/-- 已选因子的质量上界与未选部分的质量下界。 -/
structure Picked (w : α → ℝ) (X A : Finset α) (t : ℝ) : Prop where
  subset : A ⊆ X
  card : A.card ≤ 3
  small : ∀ i ∈ A, w i < t
  rest : Large w (t/2) (X \ A)

/-- 选出小因子。只有恰好三个时才需要多个尺度。 -/
theorem select_small {w : α → ℝ} {X : Finset α} {N : ℕ}
    (h : Large w (scale (N+1)) X) :
    ∃ k ≤ N, ∃ A : Finset α, Picked w X A (scale k) ∧ (A.card = 3 ∨ k = 0) := by
  let B := fun n => below w X (scale n)
  have ht (k : ℕ) (x : α) : x ∈ B k ↔ x ∈ X ∧ w x < scale k := mem_filter
  have hb (k : ℕ) : B k ⊆ X := filter_subset _ _
  by_cases h₀ : (B 0).card < 3
  · -- 不足三个时直接取出全部小因子。
    refine ⟨0,Nat.zero_le _,B 0,⟨hb 0,h₀.le,fun i hi => ((ht 0 i).mp hi).2,?_⟩,Or.inr rfl⟩
    intro i hi
    obtain ⟨hiX,hiA⟩ := mem_sdiff.mp hi
    have hi' : scale 0 ≤ w i := le_of_not_gt fun he => hiA ((ht 0 i).mpr ⟨hiX,he⟩)
    linarith [scale_pos 0]
  have he : B (N+1) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hiX,hi'⟩ := (ht _ _).mp hi
    exact (h _ hiX).not_gt hi'
  obtain ⟨k,hk,hl,hu⟩ := adjacent (fun n => (B n).card) N (le_of_not_gt h₀) (by rw [he]; simp)
  have hs : B (k+1) ⊆ B k := by
    intro i hi
    obtain ⟨hiX,hi'⟩ := (ht _ _).mp hi
    rw [scale_succ] at hi'
    exact (ht _ _).mpr ⟨hiX,by linarith [scale_pos k]⟩
  -- 较小尺度的全部因子都必须选中，剩余名额从较大尺度任取。
  obtain ⟨A,hA,hB,hc⟩ := exists_subsuperset_card_eq hs hu.le hl
  refine ⟨k,hk,A,⟨hB.trans (hb k),hc.le,fun i hi => ((ht _ _).mp (hB hi)).2,?_⟩,Or.inl hc⟩
  intro i hi
  obtain ⟨hiX,hiA⟩ := mem_sdiff.mp hi
  rw [← scale_succ]
  exact le_of_not_gt fun hi' => hiA (hA ((ht _ _).mpr ⟨hiX,hi'⟩))

/-- 从完整标记中先选余部的标记，再对提取出的 A 作有限差分。 -/
theorem unsigned_diff (w : α → ℝ) (f : ℝ → ℝ) {A X : Finset α} (h : A ⊆ X) :
    unsigned (scalar w f) X =
      ∑ U ∈ (X \ A).powerset, sign U * diff w A f (mass w U) := by
  -- 每一个标记可唯一分解为它在两侧的交。
  let B := X \ A
  have h₁ : Disjoint B A := disjoint_sdiff.symm
  have he : B ∪ A = X := sdiff_union_of_subset h
  calc
    _ = ∑ p ∈ B.powerset ×ˢ A.powerset, scalar w f (p.1 ∪ p.2) := by
      symm
      refine sum_bij' (fun p _ => p.1 ∪ p.2) (fun S _ => (S ∩ B,S ∩ A)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hB,hA⟩ := mem_product.mp hp
        exact mem_powerset.mpr ((union_subset_union (mem_powerset.mp hB) (mem_powerset.mp hA)).trans he.le)
      · intro S _
        exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
      · rintro ⟨U,V⟩ hp
        obtain ⟨hu,hv⟩ := mem_product.mp hp
        have hu' : U ⊆ B := mem_powerset.mp hu
        have hv' : V ⊆ A := mem_powerset.mp hv
        have hd := disjoint_left.mp h₁
        apply Prod.ext <;> ext x <;> simp only [mem_inter,mem_union] <;> grind
      · intro S hs
        have ht : S ⊆ B ∪ A := (mem_powerset.mp hs).trans he.ge
        ext x
        simp only [mem_inter,mem_union]
        grind
      · intros
        rfl
    _ = _ := by
      rw [sum_product]
      refine sum_congr rfl fun U hu => ?_
      rw [diff,mul_sum]
      refine sum_congr rfl fun V hv => ?_
      have hd := h₁.mono (mem_powerset.mp hu) (mem_powerset.mp hv)
      rw [scalar,mass_union hd,sign,card_union_of_disjoint hd,pow_add,sign,sign,mul_assoc]

end

end OddGoldbach.Pattern

end PatternSelection

section PatternScreen

/-!
# 单层无符号主控量

若已取出一组小因子 A，剩余标记 U 的质量上界是 0.44。只在 A ∪ U 的补集里
插入半径 t/4 的平方。任何合格的 A 对应的这一项都有平方恒为一；放宽到
所有 A 后新增项仍非负。收集并标记后，质量不超过 0.03+0.44+0.005。
-/

namespace OddGoldbach.Pattern

open Finset
open scoped Classical

noncomputable section

variable {α : Type*}

/-- 选中 k 个指定小因子的权重。每个质量因子来自一次差分。 -/
def pickedWeight (w : α → ℝ) (k : ℕ) (t : ℝ) (A : Finset α) : ℝ :=
  if A.card = k ∧ ∀ i ∈ A, w i < t then diffCost k * ∏ i ∈ A, w i else 0

/-- 在余部中选择质量小于 0.44、且各部分不小于半尺度的标记。 -/
def outerWeight (w : α → ℝ) (t : ℝ) (U : Finset α) : ℝ :=
  if Large w (t/2) U ∧ mass w U < 44/100 then 1 else 0

/-- 用于窄条带的带符号平滑测试。 -/
def smoothTest (w : α → ℝ) (X : Finset α) : ℝ := -signed (scalar w Spline.g) X

/-- 差分常数非负。 -/
theorem diffCost_nonneg (k : ℕ) : 0 ≤ diffCost k := by
  unfold diffCost
  split <;> norm_num

/-- 选中小因子的权重非负。 -/
theorem pickedWeight_nonneg {w : α → ℝ} {A : Finset α} (hw : Large w 0 A)
    (k : ℕ) (t : ℝ) : 0 ≤ pickedWeight w k t A := by
  unfold pickedWeight
  split
  · exact mul_nonneg (diffCost_nonneg _) (prod_nonneg hw)
  · exact le_rfl

/-- 余部标记的权重非负。 -/
theorem outerWeight_nonneg (w : α → ℝ) (t : ℝ) (U : Finset α) :
    0 ≤ outerWeight w t U := by unfold outerWeight; split <;> norm_num

/-- 已选标记总质量达到 0.44 后，加入任意非负质量的因子仍在样条零区。 -/
theorem diff_right {w : α → ℝ} {A : Finset α} {s : ℝ} (hw : Large w 0 A)
    (hs : 44/100 ≤ s) : diff w A Spline.g s = 0 := by
  refine sum_eq_zero fun S hS => ?_
  have hm := mass_nonneg hw (mem_powerset.mp hS)
  rw [Spline.g_right (hs.trans (le_add_of_nonneg_right hm)),mul_zero]

variable [DecidableEq α]

/-- 针对固定的小因子数和尺度的一层无符号标记系数。 -/
def layer (w : α → ℝ) (k : ℕ) (t : ℝ) : Finset α → ℝ :=
  separate (pickedWeight w k t) (expand w (t/4) (outerWeight w t))

/-- 单层的未展开形式，适用于模型密度计算。 -/
theorem layer_eq (w : α → ℝ) (k : ℕ) (t : ℝ) (X : Finset α) :
    unsigned (layer w k t) X =
      ∑ A ∈ X.powerset, pickedWeight w k t A *
        ∑ U ∈ (X \ A).powerset, outerWeight w t U * sieve w (t/4) ((X \ A) \ U) := by
  rw [layer,unsigned_separate]
  simp only [unsigned_expand]

/-- 单层未展开形式中每个 A 项非负。 -/
private theorem contribution_nonneg {w : α → ℝ} {X A : Finset α} {k : ℕ} {t : ℝ}
    (hw : Large w 0 X) (hA : A ⊆ X) :
    0 ≤ pickedWeight w k t A *
        ∑ U ∈ (X \ A).powerset, outerWeight w t U * sieve w (t/4) ((X \ A) \ U) :=
  mul_nonneg (pickedWeight_nonneg (hw.subset hA) _ _)
    (sum_nonneg fun U _ => mul_nonneg (outerWeight_nonneg _ _ U) (sieve_nonneg _ _ _))

/-- 整体单层测试值非负，尽管收集后的各并标记系数可以有符号。 -/
theorem layer_nonneg {w : α → ℝ} {X : Finset α} (hw : Large w 0 X) (k : ℕ) (t : ℝ) :
    0 ≤ unsigned (layer w k t) X := by
  rw [layer_eq]
  exact sum_nonneg fun _ hA => contribution_nonneg hw (mem_powerset.mp hA)

/-- 对任何合格的一组选中因子，单层预算支配原平滑测试。 -/
theorem Picked.bound {w : α → ℝ} {X A : Finset α} {t : ℝ} (h : Picked w X A t)
    (hw : Large w 0 X) (ht : 0 < t) :
    |smoothTest w X| ≤ unsigned (layer w A.card t) X := by
  have hA := hw.subset h.subset
  rw [smoothTest,abs_neg,abs_signed,unsigned_diff w _ h.subset,layer_eq]
  -- 右端只保留选中 A 的那一项，其他项均非负。
  refine le_trans ?_ (single_le_sum (fun B hB => contribution_nonneg
    (k := A.card) (t := t) hw (mem_powerset.mp hB)) (mem_powerset.mpr h.subset))
  rw [pickedWeight,ite_eq_left (And.intro rfl h.small),mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun U hu => ?_)
  have hu' := h.rest.subset (mem_powerset.mp hu)
  have hs := (h.rest.mono (show t/4 ≤ t/2 by linarith)).subset
    (show ((X \ A) \ U) ⊆ (X \ A) from sdiff_subset)
  rw [sieve_eq_one (by linarith : 0 < t/4) hs,mul_one,abs_mul,
    show |sign U| = 1 by simp [sign,abs_pow],one_mul,outerWeight]
  by_cases hm : mass w U < 44/100
  · rw [ite_eq_left (And.intro hu' hm),mul_one]
    exact spline_diff hA h.card _
  · rw [ite_eq_right (fun ht' => hm ht'.2),mul_zero,diff_right hA (le_of_not_gt hm),abs_zero]

/-- 单层系数的支撑。三组标记合并，但不会超出无符号测试的有效范围。 -/
theorem layer_support {w : α → ℝ} {k : ℕ} {t : ℝ} {U : Finset α} (hk : k ≤ 3)
    (ht : 0 < t) (ht' : t ≤ 1/100) (hw : Large w 0 U) (h : layer w k t U ≠ 0) :
    mass w U < 475/1000 := by
  obtain ⟨A,B,rfl,hd,ha,hb⟩ := separate_ne h
  have he : A.card = k ∧ ∀ i ∈ A, w i < t := by
    by_contra hn
    exact ha (ite_eq_right hn)
  have hA : mass w A ≤ 3*t := by
    calc
      _ ≤ ∑ _i ∈ A, t := sum_le_sum fun i hi => (he.2 i hi).le
      _ = (k:ℝ)*t := by rw [sum_const,nsmul_eq_mul,he.1]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ht.le
  -- 第二部分为扩大的余部标记，其质量小于 0.44 + 2(t/4)。
  have hwB := hw.subset (show B ⊆ A ∪ B from subset_union_right)
  have hB := expand_support (l := 0) (e := 44/100) (H := t/4)
    (by positivity) hwB (fun S hs hn => by
      refine ⟨mass_nonneg hwB hs,?_⟩
      by_contra hh
      exact hn (ite_eq_right (fun h' => hh h'.2))) hb
  rw [mass_union hd]
  linarith [hB.2]

end

end OddGoldbach.Pattern

end PatternScreen

section PatternEnvelope

/-!
# 叠合各尺度与有限总价

小于三个因子只取最大尺度。恰取三个时逐层加入，三次差分得到的三个质量
因子抵去模型中两个倒尺度因子并余下一次尺度，故几何级数有统一上界。
-/

namespace OddGoldbach.Pattern

open Finset

noncomputable section

variable {α : Type*}

/-- 对初始系数作有限求和可以交换无符号测试。 -/
theorem unsigned_sum {ι : Type*} (s : Finset ι) (f : ι → Test α) (X : Finset α) :
    unsigned (∑ i ∈ s, f i) X = ∑ i ∈ s, unsigned (f i) X := by
  simp only [unsigned,Finset.sum_apply]
  exact sum_comm

/-- 对初始系数作加法可以交换无符号测试。 -/
theorem unsigned_add (f g : Test α) (X : Finset α) :
    unsigned (f + g) X = unsigned f X + unsigned g X := by
  simp only [unsigned,Pi.add_apply,sum_add_distrib]

/-- 一个尺度的模型预算，两个倒尺度来自余部标记与未标记平方。 -/
def layerPrice (k : ℕ) (t : ℝ) : ℝ := 540 * diffCost k * (t^k/t^2)

/-- 三个指定因子时，预算正比于尺度。 -/
theorem layerPrice_three (n : ℕ) : layerPrice 3 (scale n) = 1036800000 * scale n := by
  have ht := scale_pos n
  rw [layerPrice,show diffCost 3 = 1920000 from rfl]
  field_simp
  ring

/-- 最大尺度上，零、一、二个指定因子的固定总价。 -/
theorem layerPrice_first :
    ∑ k ∈ range 3, layerPrice k (scale 0) = 16200000 := by
  norm_num [sum_range_succ,layerPrice,scale,diffCost]

/-- 所有尺度的数值预算。 -/
theorem layerPrice_total (N : ℕ) :
    (∑ k ∈ range 3, layerPrice k (scale 0)) +
    (∑ n ∈ range (N+1), layerPrice 3 (scale n)) ≤ 36936000 := by
  simp only [layerPrice_first,layerPrice_three,← mul_sum]
  linarith [sum_scale (N+1)]

/-- 即使给模型留出额外误差，窄条带的两份主控量仍在预留预算内。 -/
theorem strip_budget : 2 * (32 * Grid.η^2 * 40000000) ≤ (1:ℝ)/250 := by
  norm_num [Grid.η]

variable [DecidableEq α]

/-- 叠合全部层的标记系数。 -/
def envelope (w : α → ℝ) (N : ℕ) : Test α :=
  (∑ k ∈ range 3, layer w k (scale 0)) +
  (∑ n ∈ range (N+1), layer w 3 (scale n))

/-- 叠合之后的无符号测试值。 -/
def majorSmooth (w : α → ℝ) (N : ℕ) : Test α := unsigned (envelope w N)

/-- 主控量在求值前可写成测试函数的有限和。 -/
theorem majorSmooth_eq (w : α → ℝ) (N : ℕ) :
    majorSmooth w N = (∑ k ∈ range 3, unsigned (layer w k (scale 0))) +
      (∑ n ∈ range (N+1), unsigned (layer w 3 (scale n))) := by
  funext X
  simp only [majorSmooth,envelope,unsigned_add,unsigned_sum,Pi.add_apply,Finset.sum_apply]

/-- 全部层的非负性。 -/
theorem majorSmooth_nonneg {w : α → ℝ} {X : Finset α} (hw : Large w 0 X) (N : ℕ) :
    0 ≤ majorSmooth w N X := by
  rw [majorSmooth_eq,Pi.add_apply,Finset.sum_apply,Finset.sum_apply]
  exact add_nonneg (sum_nonneg fun _ _ => layer_nonneg hw _ _)
    (sum_nonneg fun _ _ => layer_nonneg hw _ _)

/-- 任意符合最小尺度的模式均可取出小因子，故平滑测试受主控量支配。 -/
theorem smoothTest_bound {w : α → ℝ} {X : Finset α} {N : ℕ}
    (hw : Large w (scale (N+1)) X) : |smoothTest w X| ≤ majorSmooth w N X := by
  have h₀ := hw.mono (scale_pos (N+1)).le
  obtain ⟨k,hk,A,hA,hk'⟩ := select_small hw
  refine (hA.bound h₀ (scale_pos k)).trans ?_
  rw [majorSmooth_eq,Pi.add_apply,Finset.sum_apply,Finset.sum_apply]
  by_cases hr : A.card = 3
  · -- 三个因子的贡献收进可变尺度和。
    rw [hr]
    refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => layer_nonneg h₀ _ _) ?_
    exact single_le_sum (f := fun n => unsigned (layer w 3 (scale n)) X)
      (fun _ _ => layer_nonneg h₀ _ _) (mem_range.mpr (Nat.lt_succ_of_le hk))
  · have hc : A.card < 3 := lt_of_le_of_ne hA.card hr
    rw [hk'.resolve_left hr]
    refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => layer_nonneg h₀ _ _)
    exact single_le_sum (f := fun j => unsigned (layer w j (scale 0)) X)
      (fun _ _ => layer_nonneg h₀ _ _) (mem_range.mpr hc)

/-- 在最小尺度以下直接置零，得到无需有效模式假设的逐点比较。 -/
theorem smoothRetain_bound {w : α → ℝ} {X : Finset α} (hw : Large w 0 X) (N : ℕ) :
    |retain w (scale (N+1)) (smoothTest w) X| ≤ majorSmooth w N X := by
  by_cases hd : Large w (scale (N+1)) X
  · rw [retain_eq hd]
    exact smoothTest_bound hd
  · rw [retain,ite_eq_right hd,abs_zero]
    exact majorSmooth_nonneg hw N

/-- 主控量叠加后的系数支撑仍然严格小于 0.475。 -/
theorem envelope_support {w : α → ℝ} {U : Finset α} {N : ℕ}
    (hw : Large w 0 U) (h : envelope w N U ≠ 0) : mass w U < 475/1000 := by
  by_contra hm
  have he (k n : ℕ) (hk : k ≤ 3) : layer w k (scale n) U = 0 := by
    by_contra hn
    exact hm (layer_support hk (scale_pos n) (scale_le n) hw hn)
  apply h
  rw [envelope,Pi.add_apply,Finset.sum_apply,Finset.sum_apply]
  rw [sum_eq_zero (fun k hk => he k 0 (mem_range.mp hk).le),
      sum_eq_zero (fun n _ => he 3 n le_rfl),add_zero]

/-- 对任意线性模型，已知逐层预算和总的逼近误差即可界定完整主控量。 -/
theorem model_majorSmooth (m : Test α →ₗ[ℝ] ℝ) (w : α → ℝ) (N : ℕ)
    (errFirst errThree : ℕ → ℝ)
    (h₀ : ∀ k < 3, m (unsigned (layer w k (scale 0))) ≤ layerPrice k (scale 0) + errFirst k)
    (h₁ : ∀ n ≤ N, m (unsigned (layer w 3 (scale n))) ≤ layerPrice 3 (scale n) + errThree n)
    (he : (∑ k ∈ range 3, errFirst k) + (∑ n ∈ range (N+1), errThree n) ≤ 3064000) :
    m (majorSmooth w N) ≤ 40000000 := by
  rw [majorSmooth_eq,map_add,map_sum,map_sum]
  have hx := sum_le_sum (s := range 3) (fun k hk => h₀ k (mem_range.mp hk))
  have hy := sum_le_sum (s := range (N+1)) (fun n hn => h₁ n (Nat.le_of_lt_succ (mem_range.mp hn)))
  rw [sum_add_distrib] at hx hy
  linarith only [layerPrice_total N,he,hx,hy]

end

end OddGoldbach.Pattern

end PatternEnvelope

section PatternTransition

/-!
# 窄条带的平滑权替换

在 [0.36,0.44) 上原权为 1/2−s。样条与之不同的两段为 [0.32,0.36)
和 [0.41,0.44)。前者先把对侧奇偶因子改为 1−μ，再删除小于 0.26 的因子。
后者直接在边缘带内。0.119 的第二次删除则用于整个样条支撑。
-/

namespace OddGoldbach.Pattern

open Finset Grid

noncomputable section

variable {α β : Type*}

/-- 窄条带左端点。 -/
def start : ℝ := 1/2-η

/-- 平滑权在低端多出的部分。 -/
def extraLow : ℝ → ℝ := (Set.Ico (32/100) (36/100)).indicator Spline.g

/-- 平滑权在高端与原权之差。 -/
def extraHigh : ℝ → ℝ :=
  (Set.Ico (41/100) (44/100)).indicator (fun s => Spline.g s - ramp (1/2) s)

/-- 对标量系数做含端点负号的有符号测试。 -/
def scalarTest (w : α → ℝ) (f : ℝ → ℝ) : Test α := -signed (scalar w f)

/-- 低端补正。 -/
def patchLow (w : α → ℝ) : Test α := scalarTest w extraLow

/-- 高端补正。 -/
def patchHigh (w : α → ℝ) : Test α := scalarTest w extraHigh

/-- 有符号测试的加法性。 -/
theorem scalarTest_add (w : α → ℝ) (f g : ℝ → ℝ) :
    scalarTest w (f+g) = scalarTest w f + scalarTest w g := by
  funext X
  simp only [scalarTest,Pi.add_apply,Pi.neg_apply,signed,unsigned,scalar,mul_add,sum_add_distrib,neg_add]

/-- 逐点平滑替换，不遗漏任何半开区间的端点。 -/
theorem extra_eq : Spline.g =
    (Set.Ico (36/100) (44/100)).indicator (ramp (1/2)) + extraLow + extraHigh := by
  funext s
  simp only [Pi.add_apply,extraLow,extraHigh]
  rcases lt_or_ge s (32/100) with h | h
  · rw [Spline.g_left h.le]
    simp [Set.indicator,show ¬ (36:ℝ)/100 ≤ s by linarith,h.not_ge,
      show ¬ (41:ℝ)/100 ≤ s by linarith]
  rcases lt_or_ge s (36/100) with k | k
  · simp [Set.indicator,h,k,k.not_ge,show ¬ (41:ℝ)/100 ≤ s by linarith]
  rcases lt_or_ge s (41/100) with t | t
  · have hs : Spline.g s = ramp (1/2) s := by
      rw [Spline.g_middle (by linarith) t.le,ramp_half_lt (by linarith)]
    simp [Set.indicator,k,k.not_gt,t.not_ge,show s < 44/100 by linarith,hs]
  rcases lt_or_ge s (44/100) with u | u
  · simp [Set.indicator,k,k.not_gt,t,u]
  · rw [Spline.g_right u]
    simp [Set.indicator,k.not_gt,u.not_gt]

/-- 原小标记加两侧补正等于平滑测试。 -/
theorem smooth_parts (w : α → ℝ) :
    smoothTest w = near w + patchLow w + patchHigh w := by
  change scalarTest w Spline.g = _
  rw [extra_eq,scalarTest_add,scalarTest_add]
  rfl

/-- 窄条带与高端补正处在边缘消去带。 -/
theorem strip_edge : 6 < 8*start + 5*(41/100) := by norm_num [start,η]

/-- 两次删除测试所需的严格裕量。 -/
theorem strip_margins :
    (26/100:ℝ) + 2*(36/100) < 1 ∧ (119/1000:ℝ) + 2*(44/100) < 1 ∧
    (26/100:ℝ) < 32/100 ∧ (119/1000:ℝ) < 32/100 := by norm_num

/-- 对侧所有因子至少为 0.26 时，落在窄条带的标记必有且仅有一个因子，
它的余集也必有且仅有一个因子。 -/
theorem strip_card {w : α → ℝ} {S X : Finset α} (hx : Good w X)
    (hd : Large w (26/100) X) (hs : S ⊆ X) (hm : mass w S ∈ Set.Ico start (1/2)) :
    X.card = 2 := by
  classical
  have hs₁ : 48/100 < mass w S := lt_of_lt_of_le (by norm_num [start,η]) hm.1
  have hs₂ := hm.2
  have hb := mass_lower hd hs
  have hu := mass_lower hd (show (X \ S) ⊆ X from sdiff_subset)
  rw [mass_sdiff w hs,hx.2] at hu
  have h₁ : S.card ≤ 1 := by
    by_contra! h
    have h' : (2:ℝ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by omega)
    linarith
  have h₂ : (X \ S).card ≤ 1 := by
    by_contra! h
    have h' : (2:ℝ) ≤ (X \ S).card := by exact_mod_cast (show 2 ≤ (X \ S).card by omega)
    linarith
  have hn : S.card ≠ 0 := by
    intro h
    have hz : mass w S = 0 := by simp [card_eq_zero.mp h,mass]
    linarith
  have hr : (X \ S).card ≠ 0 := by
    intro h
    have hz : mass w (X \ S) = 0 := by simp [card_eq_zero.mp h,mass]
    rw [mass_sdiff w hs,hx.2] at hz
    linarith
  have ht := card_sdiff_add_card_eq_card hs
  omega

/-- 两个因子导致 1−μ(X) 为零，因此低端补正配对时没有保留项。 -/
theorem strip_adjusted_zero {w : α → ℝ} {X : Finset α} (hx : Good w X)
    (hd : Large w (26/100) X) : adjusted w start (1/2) X = 0 := by
  rw [adjusted_eq]
  by_cases hc : X.card = 2
  · norm_num [sign,hc]
  · apply mul_eq_zero_of_right
    refine sum_eq_zero fun S hs => ?_
    by_contra hn
    exact hc (strip_card hx hd (mem_powerset.mp hs) (coeff_mem hn))

/-- 有效支撑上，低端补正配对所见到的调整项就是其删除项。 -/
theorem strip_deleted {w : α → ℝ} {X : Finset α} (hx : Good w X) :
    adjusted w start (1/2) X = deleted w (26/100) (adjusted w start (1/2)) X := by
  by_cases hd : Large w (26/100) X
  · rw [deleted,ite_eq_left hd,strip_adjusted_zero hx hd]
  · rw [deleted,ite_eq_right hd]

end

end OddGoldbach.Pattern

end PatternTransition

section PatternStrip

/-!
# 窄条带的测试归约

先消去平滑替换的两个补正，再在实际与模型两端同时取绝对值。
取绝对值之后只剩支撑小于 0.475 的无符号主控量，所以可以把实测值也转到
模型上。给每项误差分配 ε/7，其中模型中的正主项在比较中用了两次。
-/

namespace OddGoldbach.Pattern

open Finset Grid

noncomputable section

variable {α β ι : Type*}

/-- 第二端点有统一粗糙度下界。 -/
def Guarded (v : β → ℝ) (d : ℝ) (Γ : Pairing α β) : Prop :=
  ∀ (f : Test α) (g : Test β), Γ f g = Γ f (retain v d g)

/-- 非零样本在第二端点都充分粗糙时的模型。 -/
theorem sample_guarded {A : Finset ι} {b : ι → ℝ} {Y : ι → Finset β}
    (X : ι → Finset α) {v : β → ℝ} {d : ℝ} (h : ∀ i ∈ A, b i ≠ 0 → Large v d (Y i)) :
    Guarded v d (sample A b X Y) := by
  intro f g
  rw [sample_apply,sample_apply]
  refine sum_congr rfl fun i hi => ?_
  by_cases hb : b i = 0
  · rw [hb,zero_mul,zero_mul]
  · rw [retain_eq (h i hi hb)]

/-- 两个带相同下界的模型相减保持该性质。 -/
theorem Guarded.sub {v : β → ℝ} {d : ℝ} {Γ Γ' : Pairing α β}
    (h : Guarded v d Γ) (h' : Guarded v d Γ') : Guarded v d (Γ-Γ') := by
  intro f g
  simp only [LinearMap.sub_apply]
  rw [← h f g,← h' f g]

/-- 大标记端的未调整无符号项。 -/
def stripUnsigned (w : α → ℝ) : Test α := unsigned (coeff w start (1/2))

/-- 大标记端调整奇偶因子后的保留项。 -/
def stripActive (w : α → ℝ) : Test α := active w start (1/2) (119/1000)

/-- 大标记端的非负主控量。 -/
def stripMajor (w : α → ℝ) : Test α := majorX w start (1/2) (119/1000)

/-- 指定阈值以下的待删除项。 -/
def stripDeleted (w : α → ℝ) (d : ℝ) : Test α := deleted w d (adjusted w start (1/2))

variable {w : α → ℝ} {v : β → ℝ} {Δ actual model : Pairing α β} {ε : ℝ}

/-- 窄条带上四个变换误差的精确线性恒等式。 -/
theorem strip_identity (hs : Supported w v Δ) :
    Δ (strip w) (near v) =
      Δ (stripActive w) (smoothTest v) +
      Δ (stripDeleted w (119/1000)) (smoothTest v) -
      Δ (stripUnsigned w) (smoothTest v - patchLow v) -
      Δ (stripDeleted w (26/100)) (patchLow v) -
      Δ (strip w) (patchHigh v) := by
  -- 低端补正只看到删除项。主测试先补回无符号项，再作第二次删除。
  have hx : Δ (adjusted w start (1/2)) (smoothTest v) =
      Δ (stripActive w) (smoothTest v) + Δ (stripDeleted w (119/1000)) (smoothTest v) := by
    conv_lhs => rw [adjusted_parts w start (1/2) (119/1000),map_add,LinearMap.add_apply]
    rfl
  have hy : Δ (adjusted w start (1/2)) (patchLow v) =
      Δ (stripDeleted w (26/100)) (patchLow v) :=
    hs.left (fun _ h => strip_deleted h) (patchLow v)
  have he : adjusted w start (1/2) = strip w + stripUnsigned w := rfl
  rw [he,map_add,LinearMap.add_apply] at hx hy
  have hz := congrArg (Δ (strip w)) (smooth_parts v)
  rw [map_add,map_add] at hz
  rw [map_sub]
  linarith only [hx,hy,hz]

variable [DecidableEq β]

/-- 窄条带的解析输入。四个变化、一个无符号比较以及两次正模型主项。 -/
structure StripTests (w : α → ℝ) (v : β → ℝ) (actual model : Pairing α β)
    (N : ℕ) (ε : ℝ) : Prop where
  dropSmall : |(actual-model) (stripDeleted w (26/100)) (patchLow v)| ≤ ε/7
  edge : |(actual-model) (strip w) (patchHigh v)| ≤ ε/7
  unsignedX : |(actual-model) (stripUnsigned w) (smoothTest v - patchLow v)| ≤ ε/7
  dropMain : |(actual-model) (stripDeleted w (119/1000)) (smoothTest v)| ≤ ε/7
  unsignedY : |(actual-model) (stripMajor w) (majorSmooth v N)| ≤ ε/7
  positiveModel : model (stripMajor w) (majorSmooth v N) ≤ 32*η^2*40000000 + ε/7

variable {N : ℕ}

/-- 仅在两次删除之后才同时对实际样本与模型取绝对值。 -/
theorem StripTests.adjusted_bound (h : StripTests w v actual model N ε)
    (hp : Dominates actual) (hm : Dominates model) (hv : ∀ i, 0 ≤ v i)
    (hg : Guarded v (scale (N+1)) (actual-model)) :
    |(actual-model) (stripActive w) (smoothTest v)| ≤ 1/250 + 3*(ε/7) := by
  have hx : ∀ X, |stripActive w X| ≤ stripMajor w X := active_abs w start _ _
  have hy : ∀ Y, |retain v (scale (N+1)) (smoothTest v) Y| ≤ majorSmooth v N Y :=
    fun _ => smoothRetain_bound (fun i _ => hv i) N
  have h₁ := hp hx hy
  have h₂ := hm hx hy
  have h₃ := (abs_le.mp h.unsignedY).2
  rw [hg]
  simp only [LinearMap.sub_apply] at h₃ ⊢
  refine (abs_sub _ _).trans ?_
  linarith only [h₁,h₂,h₃,h.positiveModel,strip_budget]

/-- 窄条带的完整预算，结论直接对接 GridSide.narrow。 -/
theorem StripTests.bound (h : StripTests w v actual model N ε)
    (hs : Supported w v (actual-model)) (hp : Dominates actual) (hm : Dominates model)
    (hv : ∀ i, 0 ≤ v i) (hg : Guarded v (scale (N+1)) (actual-model)) :
    |(actual-model) (strip w) (near v)| ≤ 1/250 + ε := by
  rw [strip_identity hs]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp (h.adjusted_bound hp hm hv hg),
    abs_le.mp h.dropSmall,abs_le.mp h.edge,abs_le.mp h.unsignedX,abs_le.mp h.dropMain]

end

end OddGoldbach.Pattern

end PatternStrip
