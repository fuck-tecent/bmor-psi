import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Choose
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Conjectures.Goldbach.AlreadSectorSlope.SectorSeparable
import Conjectures.Goldbach.AlreadSectorSlope.SectorFoundation
import Conjectures.Goldbach.AlreadSectorSlope.SectorBranchEscape

/-!
# 任意代数曲线以外的正比例下界

本模块独立证明扇区整数双射的一项性质。给定任意非零整系数二元多项式 H，
存在正整数 C，使任意大的某些 N 满足下述结论。
值域 [0,N] 的反演点中至少 N/C 个点位于曲线 H=0 之外。

证明用到两个外部引理。SectorSeparable 的 eliminate_coordinate 在 H 上给出带导数整除
条件的消元方程。扇区内的 branch_escape 排除了固定一对有理多项式给出的无限反演支。
下文以整系数模幂提升和有限节点插值连接这两者。模数可以是合数。

这条证明独立于原题工程中的例外集估计，没有移植原工程的代码或引理。
题源为 Alpöge、匿名合作者与 Claude 的 project-07（MIT 核验）。
原题索引 https://math.mit.edu/~drew/alpoge-anon-claude/project-07/index.html 。
本模块给出的曲线外下界用于和曲线外的幂次节省矛盾。
-/

namespace Conjectures.Goldbach.SectorPacking.Curve
open Polynomial
noncomputable section

open Filter

/-!
## 局部近似与截断

写 P(T,U) 为外层变量 U 的一元多项式，其系数是参数 T 的整系数多项式。
给定整数根 U=x，仅记录 x 模 m 的剩余类和偏导数的一个模逆。
从该剩余类的常数多项式出发，以固定模逆修正误差。
每次提升一阶之后，在等差参数 T=b+h·j 上作截断，得到固定次数的模幂近似。
-/

/-- 外层变量是待求坐标，内层变量是已知的多项式值。 -/
abbrev Equation := Polynomial (Polynomial ℤ)

/-- 将内层变量固定为 t，再把外层变量取为 x。 -/
noncomputable def atPoint (P : Equation) (t x : ℤ) : ℤ :=
  (P.map (evalRingHom t)).eval x

/-- 用一元多项式代入外层变量可以逐点计算。 -/
theorem compose_at (P : Equation) (q : ℤ[X]) (t : ℤ) :
    (P.eval q).eval t = atPoint P t (q.eval t) :=
  (eval_map_apply (p := P) (evalRingHom t) q).symm

/-- 将外层常数代入形式换为逐点形式。 -/
theorem atPoint_eq (P : Equation) (t x : ℤ) :
    atPoint P t x = (P.eval (C x)).eval t := by
  rw [compose_at, eval_C]

/-- 按模数 m 固定根的剩余类 z 和导数逆元 u。
一次修正把所有这类根的逼近精度提高至少一阶。 -/
theorem lift (P : Equation) (m u z : ℤ) (r : ℕ) :
    ∃ q : ℤ[X], ∀ t x : ℤ, m ∣ x-z → m ∣ 1-u*atPoint (derivative P) t x →
      atPoint P t x = 0 → m^(r+1) ∣ x-q.eval t := by
  -- 归纳对象是精度的指数。精度一时取常数 z。
  induction r with
  | zero =>
    refine ⟨C z, ?_⟩
    intro t x hx _ _
    simpa using hx
  | succ r ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨q - C u * P.eval q, ?_⟩
    intro t x hx hd h
    have hq' := hq t x hx hd h
    have hq₁ : m ∣ x-q.eval t := (dvd_pow_self m (Nat.succ_ne_zero r)).trans hq'
    -- 在真实根 x 处展开外层多项式。二次及以上项统一记为 c 倍误差平方。
    obtain ⟨c,hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add
      (P.map (evalRingHom t)) x (q.eval t - x)
    rw [add_sub_cancel,derivative_map] at hc
    change c * (q.eval t - x)^2 + atPoint (derivative P) t x * (q.eval t - x) +
      atPoint P t x = atPoint P t (q.eval t) at hc
    rw [h,add_zero] at hc
    rw [eval_sub,eval_mul,eval_C,compose_at,← hc,pow_succ]
    -- 修正后的误差仍有原误差这个因子，第二个因子因模逆条件再贡献一个 m。
    have e : x - (q.eval t - u*(c*(q.eval t-x)^2 + atPoint (derivative P) t x * (q.eval t-x))) =
        (x-q.eval t)*((1-u*atPoint (derivative P) t x)+u*c*(x-q.eval t)) := by ring
    rw [e]
    exact mul_dvd_mul hq' (dvd_add hd (dvd_mul_of_dvd_right hq₁ _))

/-- 在等差点 b+h·j 上，将整系数多项式按 h 的幂截断到 D 次。
截断余项被 h^(D+1) 整除。 -/
theorem cut (q : ℤ[X]) (b h : ℤ) (D : ℕ) :
    ∃ u : ℤ[X], u.natDegree ≤ D ∧
      ∀ j : ℤ, h^(D+1) ∣ q.eval (b+h*j)-u.eval j := by
  -- 以 b 为中心的泰勒多项式对 X^(D+1) 取余，故只保留低次项。
  let v := taylor b q
  let w := v %ₘ X^(D+1)
  refine ⟨w.comp (C h * X), ?_, ?_⟩
  · have hd : (X^(D+1) : ℤ[X]) ≠ 1 := by
      intro he
      have := congrArg natDegree he
      simp at this
    have hw : w.natDegree < D+1 := by
      simpa only [natDegree_X_pow] using natDegree_modByMonic_lt v (monic_X_pow _) hd
    -- 把余式的变量替换为 hX。即使 h 为零，这个代换的次数也至多为一。
    refine natDegree_comp_le.trans ?_
    have hx : (C h * X).natDegree ≤ 1 := (natDegree_C_mul_le h _).trans_eq natDegree_X
    exact (Nat.mul_le_mul (Nat.le_of_lt_succ hw) hx).trans_eq (Nat.mul_one D)
  · intro j
    -- 把余式同余式代入 h·j，得到所需的 h^(D+1) 整除。
    have hv : (evalRingHom (h*j)) (X^(D+1)) ∣ (evalRingHom (h*j)) (w-v) := by
      obtain ⟨l,hl⟩ := dvd_modByMonic_sub v (X^(D+1))
      refine ⟨(evalRingHom (h*j)) l,?_⟩
      exact (congrArg (evalRingHom (h*j)) hl).trans (map_mul _ _ _)
    change eval (h*j) (X^(D+1)) ∣ eval (h*j) (w-v) at hv
    rw [eval_pow,eval_X,eval_sub,show v = taylor b q from rfl,taylor_eval,mul_pow] at hv
    rw [eval_comp,eval_mul,eval_C,eval_X,add_comm b,dvd_sub_comm]
    exact (dvd_mul_right _ _).trans hv

/-- 令 h=m^(r+1)。固定模 m 的根及导数逆元后，同一条等差数列上
的根全部与某个次数不超过 D 的整系数多项式相合，模数是 h^(D+1)。 -/
theorem local_approximation (P : Equation) (m u z b : ℤ) (r D : ℕ) :
    let h := m^(r+1)
    ∃ w : ℤ[X], w.natDegree ≤ D ∧ ∀ j x : ℤ, m ∣ x-z →
      m ∣ 1-u*atPoint (derivative P) (b+h*j) x →
      atPoint P (b+h*j) x = 0 → h^(D+1) ∣ x-w.eval j := by
  intro h
  -- 先提升到足以被 h^(D+1) 整除的精度，再将近似多项式截断。
  obtain ⟨q,hq⟩ := lift P m u z ((r+1)*(D+1))
  obtain ⟨w,hw,hw'⟩ := cut q b h D
  refine ⟨w,hw,?_⟩
  intro j x hx hd he
  -- 两种余差均被 h^(D+1) 整除，故把提升误差与截断误差相加即可。
  have h' : h^(D+1) ∣ x-q.eval (b+h*j) := by
    rw [show h = m^(r+1) from rfl,← pow_mul]
    exact (pow_dvd_pow m (Nat.le_succ _)).trans (hq _ _ hx hd he)
  simpa only [sub_add_sub_cancel] using dvd_add h' (hw' j)

/-!
## 整数根的统一增长界

这里需要的指数只取决于消元多项式。
在 |t|≤|A|h 的范围内，非退化根的绝对值至多是常数乘以 h 的固定次幂。
证明利用非零整数根整除某个非零整数系数，避免了实根模长估计。
-/

/-- 整数非零根整除一项非零系数。若常数项是零，先约去外层变量。 -/
theorem root_divides_coeff (q : ℤ[X]) (hq : q ≠ 0) (x : ℤ) (hx : x ≠ 0)
    (hr : q.eval x = 0) : ∃ j : ℕ, q.coeff j ≠ 0 ∧ x ∣ q.coeff j := by
  by_cases h : q.coeff 0 = 0
  -- 常数项为零时除去一个 X，非零根不变，次数严格降低。
  · have he : q.divX * X = q := by simpa [h] using divX_mul_X_add q
    have hd : q.divX ≠ 0 := by
      intro hz
      exact hq (by rw [← he,hz,zero_mul])
    have hdeg : q.natDegree ≠ 0 := by
      intro hz
      exact hq ((eq_C_of_natDegree_eq_zero hz).trans (by rw [h,map_zero]))
    have hr' : q.divX.eval x = 0 := by
      rw [← he,eval_mul,eval_X] at hr
      exact (mul_eq_zero.mp hr).resolve_right hx
    obtain ⟨j,hj,hj'⟩ := root_divides_coeff q.divX hd x hx hr'
    rw [coeff_divX] at hj hj'
    exact ⟨j+1,hj,hj'⟩
  -- 否则用 q(x)−q(0) 被 x 整除。
  · refine ⟨0,h,?_⟩
    have hd := sub_dvd_eval_sub x 0 q
    simpa [hr,coeff_zero_eq_eval_zero] using hd
termination_by q.natDegree
decreasing_by rw [natDegree_divX_eq_natDegree_tsub_one]; omega

/-- 内层系数的次数上界。 -/
def weight (P : Equation) : ℕ :=
  P.support.sup fun i => (P.coeff i).natDegree

/-- 统一控制放缩区间上多项式的值。 -/
def mass (q : ℤ[X]) (A : ℤ) : ℤ := ∑ j ∈ q.support, |q.coeff j| * |A|^j

/-- 所有项均非负，故放缩后各项绝对值之和也非负。 -/
theorem mass_nonneg (q : ℤ[X]) (A : ℤ) : 0 ≤ mass q A := by
  unfold mass
  exact Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))

/-- 若 |t|≤|A|h，逐项估计后把 h 的各次幂统一提高到 D 次。 -/
theorem eval_bound (q : ℤ[X]) (A h t : ℤ) (D : ℕ) (hd : q.natDegree ≤ D)
    (hh : 1 ≤ h) (ht : |t| ≤ |A| * h) : |q.eval t| ≤ mass q A * h^D := by
  rw [eval_eq_sum,sum_def,mass,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum ?_
  intro j hj
  rw [abs_mul, abs_pow,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (pow_le_pow_left₀ (abs_nonneg _) ht j).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hh ((le_natDegree_of_mem_supp j hj).trans hd)) (pow_nonneg (abs_nonneg _) _)

/-- 非退化整数根在 t 的放缩区间上至多按固定次数增长。 -/
theorem root_bound (P : Equation) (A : ℤ) (D : ℕ) (hD : weight P ≤ D) :
    ∃ B : ℤ, 0 ≤ B ∧ ∀ h t x : ℤ, 1 ≤ h → |t| ≤ |A| * h →
    atPoint P t x = 0 → atPoint (derivative P) t x ≠ 0 → |x| ≤ B*h^D := by
  -- 把所有内层多项式在给定放缩下的系数绝对值总和作为统一常数。
  let B := ∑ j ∈ P.support, mass (P.coeff j) A
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => mass_nonneg _ _
  refine ⟨B,hB,?_⟩
  intro h t x hh ht hr hd
  have hh' : 0 ≤ h^D := pow_nonneg (by omega) _
  by_cases hx : x = 0
  · rw [hx,abs_zero]
    exact mul_nonneg hB hh'
  -- 导数非零排除了专门化后成为零多项式的情形。
  have hp : P.map (evalRingHom t) ≠ 0 := by
    intro he
    apply hd
    rw [atPoint,← derivative_map,he,derivative_zero,eval_zero]
  -- 用专门化后任选的一项非零倍数控制根，再对原方程支撑集求和。
  obtain ⟨j,hj,hj'⟩ := root_divides_coeff _ hp x hx hr
  rw [coeff_map,coe_evalRingHom] at hj hj'
  have hmem : j ∈ P.support := mem_support_iff.mpr (by
    intro he
    exact hj (by rw [he,eval_zero]))
  -- 所选系数的次数至多为 D，故其求值的增长可由相同的 h^D 控制。
  have hjD : (P.coeff j).natDegree ≤ D := (Finset.le_sup
    (f := fun i => (P.coeff i).natDegree) hmem).trans hD
  have hle : |x| ≤ |(P.coeff j).eval t| :=
    Int.le_of_dvd (abs_pos.mpr hj) (by simpa using hj')
  refine hle.trans ((eval_bound _ A h t D hjD hh ht).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun i => mass (P.coeff i) A) (fun _ _ => mass_nonneg _ _) hmem) hh'

/-!
## 固定有理线性关系的刚性

同余的提升只依赖两个量，一是候选整数的大小，二是模数。
若前者至多按 h^D 增长，后者达到 h^(D+1)，
则任何固定的线性关系都能从同余提升为等式。
这里先把线性关系的有理系数化为整数。
-/

/-- 有限组有理数的正整数公分母。 -/
theorem clear_finite (T : Finset ℕ) (c : ℕ → ℚ) :
    ∃ (M : ℕ) (a : ℕ → ℤ), 0 < M ∧ ∀ i ∈ T, (M:ℚ)*c i = a i := by
  -- 用分母的乘积，因而每个分母都整除 M。
  let M := ∏ i ∈ T, (c i).den
  have hp : 0 < M := Finset.prod_pos fun i _ => Nat.pos_of_ne_zero (c i).den_ne_zero
  have h (i : ℕ) : ∃ z : ℤ, i ∈ T → (M:ℚ)*c i = z := by
    by_cases hi : i ∈ T
    · obtain ⟨b,hb⟩ : (c i).den ∣ M := Finset.dvd_prod_of_mem (fun j => (c j).den) hi
      refine ⟨b*(c i).num, fun _ => ?_⟩
      rw [hb,mul_comm]
      push_cast
      rw [← mul_assoc,Rat.mul_den_eq_num,mul_comm]
    · exact ⟨0,fun hi' => (hi hi').elim⟩
  choose a ha using h
  exact ⟨M,a,hp,ha⟩

/-- 固定的整线性关系，若在模 h^(D+1) 下成立，而每个分量至多
长到 B·h^D，则 h 足够大时关系在整数中也成立。 -/
theorem rigid_linear (T : Finset ℕ) (a : ℕ → ℤ) (i D : ℕ) (M B : ℤ) :
    ∀ᶠ h : ℤ in atTop, ∀ x : ℕ → ℤ, |x i| ≤ B*h^D →
    (∀ j ∈ T, |x j| ≤ B*h^D) →
    h^(D+1) ∣ M*x i - ∑ j ∈ T, a j*x j →
    M*x i = ∑ j ∈ T, a j*x j := by
  filter_upwards [eventually_gt_atTop (0 : ℤ),
    eventually_gt_atTop ((|M| + ∑ j ∈ T, |a j|)*B)] with h hh hB x hi hx hd
  by_contra he
  -- 非零差被模数整除，给出模长下界。
  have h₁ : h^(D+1) ≤ |M*x i - ∑ j ∈ T, a j*x j| :=
    Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr he)) (by simpa using hd)
  -- 逐项三角不等式给出严格小于模数的上界。
  have h₂ : |∑ j ∈ T, a j*x j| ≤ (∑ j ∈ T, |a j|)*(B*h^D) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hx j hj) (abs_nonneg _)
  apply (not_lt_of_ge h₁)
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hi (abs_nonneg M)) h₂).trans_lt ?_
  rw [← add_mul,← mul_assoc,pow_succ']
  exact mul_lt_mul_of_pos_right hB (pow_pos hh _)

/-- 固定的有理线性关系在模高幂下也有同样刚性。
先对系数取公分母，避免要求该分母与模数互素。 -/
theorem rigid_rat (T : Finset ℕ) (c : ℕ → ℚ) (i D : ℕ) (B : ℤ) :
    ∀ᶠ h : ℤ in atTop, ∀ x y : ℕ → ℤ, |x i| ≤ B*h^D →
    (∀ j ∈ T, |x j| ≤ B*h^D) →
    h^(D+1) ∣ x i - y i → (∀ j ∈ T, h^(D+1) ∣ x j - y j) →
    (y i:ℚ) = ∑ j ∈ T, (y j:ℚ)*c j →
    (x i:ℚ) = ∑ j ∈ T, (x j:ℚ)*c j := by
  obtain ⟨M,a,hM,ha⟩ := clear_finite T c
  -- 乘以非零公分母，得到等价的整线性等式。
  have hc (z : ℕ → ℤ) : ((z i:ℚ) = ∑ j ∈ T, (z j:ℚ)*c j) ↔
      (M:ℤ)*z i = ∑ j ∈ T, a j*z j := by
    rw [← mul_right_inj' (show (M:ℚ) ≠ 0 from by exact_mod_cast hM.ne'),Finset.mul_sum]
    have hs : (∑ j ∈ T, (M:ℚ)*((z j:ℚ)*c j)) = ∑ j ∈ T, (a j:ℚ)*(z j:ℚ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← ha j hj]
      ring
    rw [hs]
    norm_cast
  filter_upwards [rigid_linear T a i D M B] with h hr x y hi hx hd hd' he
  apply (hc x).mpr
  apply hr x hi hx
  -- 对每个分量的差使用模幂整除，再减去原本成立的整线性关系。
  have hsum := Finset.dvd_sum (s := T) (f := fun j => a j * (x j - y j))
    (fun j hj => dvd_mul_of_dvd_right (hd' j hj) (a j))
  simp only [mul_sub,Finset.sum_sub_distrib,← (hc y).mp he] at hsum
  have ht := dvd_sub (dvd_mul_of_dvd_right hd (M:ℤ)) hsum
  rwa [mul_sub,sub_sub_sub_cancel_right] at ht

/-!
## 等差点上的精确插值

把每个额外节点的函数值写成 D+1 个基本节点上的值的有理线性组合。
这些关系不依赖步长和起点，故上一节的刚性结论可以同时用于所有节点。
最后将插值的自变量从固定节点换回原始参数。
-/

/-- 仿射自变量上的有理插值多项式仍可转回原坐标，次数不增加。 -/
theorem unscale (r : ℚ[X]) (b h : ℤ) (hh : 0 < h) :
    ∃ q : ℚ[X], q.natDegree ≤ r.natDegree ∧
      ∀ t : ℤ, q.eval ((b+h*t:ℤ):ℚ) = r.eval (t:ℚ) := by
  -- 自变量代换 U=(T−b)/h 是一次的，不改变上界。
  let u : ℚ[X] := C (h:ℚ)⁻¹ * (X - C (b:ℚ))
  refine ⟨r.comp u, ?_, ?_⟩
  · have hu : u.natDegree ≤ 1 := by
      apply (natDegree_C_mul_le _ _).trans
      apply (natDegree_sub_le _ _).trans
      simp
    exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hu).trans_eq (Nat.mul_one _))
  · intro t
    -- 在原参数 b+ht 处代入后，正步长保证逆元可消去，回到原采样节点。
    rw [eval_comp,show u = C (h:ℚ)⁻¹ * (X - C (b:ℚ)) from rfl,
      eval_mul,eval_C,eval_sub,eval_X,eval_C]
    push_cast
    rw [add_sub_cancel_left,inv_mul_cancel_left₀ (by exact_mod_cast hh.ne')]

/-- 少量固定节点的模幂插值必提升为有理多项式的精确插值。
取 D+1 个节点，逐一检查剩余节点和这组节点之间的固定线性关系。 -/
theorem rigid_samples (S : Finset ℕ) (v : ℕ → ℤ) (hv : Function.Injective v)
    (D : ℕ) (hS : D < S.card) (B : ℤ) :
    ∀ᶠ h : ℤ in atTop, ∀ (b : ℤ) (x : ℕ → ℤ) (w : ℤ[X]), w.natDegree ≤ D →
    (∀ j ∈ S, |x j| ≤ B*h^D) → (∀ j ∈ S, h^(D+1) ∣ x j - w.eval (v j)) →
    ∃ q : ℚ[X], q.natDegree ≤ D ∧ ∀ j ∈ S, q.eval ((b+h*v j:ℤ):ℚ) = x j := by
  -- 先选出 D+1 个基本节点。其余节点需要成立的线性关系只依赖这些节点。
  obtain ⟨T,hTS,hT⟩ := Finset.exists_subset_card_eq hS
  let u := fun j => (v j:ℚ)
  have hu : Set.InjOn u (T:Set ℕ) := by
    intro i _ j _ he
    exact hv (Int.cast_injective he)
  -- c(i,j) 是第 j 个拉格朗日基多项式在节点 i 的值。
  let c := fun i j => (Lagrange.basis T u j).eval (u i)
  have heval (z : ℕ → ℚ) (i : ℕ) :
      ((Lagrange.interpolate T u) z).eval (u i) = ∑ j ∈ T, z j * c i j := by
    rw [Lagrange.interpolate_apply,← coe_evalRingHom,map_sum]
    simp only [coe_evalRingHom,eval_mul,eval_C,c]
  -- S 有限，故全部节点可以共用一个步长阈值。
  have hr := (eventually_all_finset S).mpr (fun i _ => rigid_rat T (c i) i D B)
  filter_upwards [hr,eventually_gt_atTop (0:ℤ)] with h hrig hh b x w hw hx hd
  -- 模幂近似多项式本身次数受控，精确满足插值关系。
  let p := w.map (Int.castRingHom ℚ)
  let y := fun i => w.eval (v i)
  have hp (i : ℕ) : p.eval (u i) = y i :=
    eval_intCast_map (Int.castRingHom ℚ) w (v i)
  have hp' : p.degree < T.card := by
    refine degree_le_natDegree.trans_lt ?_
    have hlt : p.natDegree < T.card := by
      rw [hT]
      exact Nat.lt_succ_of_le (natDegree_map_le.trans hw)
    exact_mod_cast hlt
  -- 对近似样本使用低次多项式的拉格朗日插值恒等式。
  have hy (i : ℕ) : (y i:ℚ) = ∑ j ∈ T, (y j:ℚ)*c i j := by
    have he := congrArg (eval (u i)) (Lagrange.eq_interpolate hu hp')
    rw [heval] at he
    simpa only [hp] using he
  -- 用真实样本插值。基本节点外的每一点由刚性引理保证同样满足等式。
  let r := (Lagrange.interpolate T u) (fun j => (x j:ℚ))
  have hrD : r.natDegree ≤ D := by
    by_cases hz : r = 0
    · simp [hz]
    have hrlt : r.degree < T.card := Lagrange.degree_interpolate_lt _ hu
    rw [hT] at hrlt
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr hrlt)
  -- 将通过真实基本样本的插值多项式换回原坐标，并逐点核对全部样本。
  obtain ⟨q,hq,hq'⟩ := unscale r b h hh
  refine ⟨q,hq.trans hrD,?_⟩
  intro i hi
  rw [hq']
  change r.eval (u i) = (x i:ℚ)
  exact (heval _ i).trans (hrig i hi x y (hx i hi) (fun j hj => hx j (hTS hj))
    (hd i hi) (fun j hj => hd j (hTS hj)) (hy i)).symm

/-!
## 从有限样本恢复全局多项式支

将坐标写成参数的有理多项式后，代回消元方程得到普通的一元多项式。
样本数超过其次数上界时，代回结果恒为零。
所以候选支本身属于一个固定非零多项式在整环 ℚ[T] 中的有限根集。
-/

/-- 把整系数消元方程看成以有理多项式为系数的一元方程。 -/
def ratEquation (P : Equation) : Polynomial (Polynomial ℚ) :=
  P.map (mapRingHom (Int.castRingHom ℚ))

/-- 对非零消元方程，可能的全局有理多项式支只有有限个。 -/
def branches (P : Equation) : Finset ℚ[X] :=
  (ratEquation P).roots.toFinset

/-- 整数嵌入有理数是单射，逐层提升到多项式环仍是单射。 -/
theorem ratEquation_ne_zero (P : Equation) (hp : P ≠ 0) : ratEquation P ≠ 0 := by
  let f := Int.castRingHom ℚ
  have h : Function.Injective (mapRingHom f) := map_injective f Int.cast_injective
  intro he
  apply hp
  exact map_injective _ h (he.trans (Polynomial.map_zero _).symm)

/-- 由整数点上的等式，推出代入有理支得到的多项式在相应参数处为零。 -/
theorem eval_branch_eq_zero (P : Equation) (q : ℚ[X]) (t x : ℤ)
    (hx : q.eval (t:ℚ) = x) (hr : atPoint P t x = 0) :
    ((ratEquation P).eval q).eval (t:ℚ) = 0 := by
  -- 在参数 t 上，支 q 可换成常数多项式 x，再交换两层求值次序。
  let f := Int.castRingHom ℚ
  have he : q.eval (t:ℚ) = ((mapRingHom f) (C x)).eval (t:ℚ) := by
    change q.eval (t:ℚ) = ((C x).map f).eval (t:ℚ)
    rw [eval_intCast_map,eval_C]
    exact hx
  change (evalRingHom (t:ℚ)) ((ratEquation P).eval q) = 0
  rw [← eval_map_apply (evalRingHom (t:ℚ)) q]
  change eval (q.eval (t:ℚ)) _ = 0
  rw [he,show eval (t:ℚ) ((mapRingHom f) (C x)) =
    (evalRingHom (t:ℚ)) ((mapRingHom f) (C x)) from rfl,eval_map_apply]
  change (((P.map (mapRingHom f)).eval ((mapRingHom f) (C x))).eval (t:ℚ)) = 0
  rw [eval_map_apply]
  change ((P.eval (C x)).map f).eval (t:ℚ) = 0
  rw [eval_intCast_map f _ t,← atPoint_eq,Int.cast_id,hr,map_zero]

/-- 支的次数有界时，代入后所得多项式的次数也有统一上界。 -/
theorem substitution_degree (A : Polynomial (Polynomial ℚ)) (D : ℕ) :
    ∃ E : ℕ, ∀ q : ℚ[X], q.natDegree ≤ D → (A.eval q).natDegree ≤ E := by
  -- 对和取最大次数。对单项式 a·U^n 使用 deg(a)+nD。
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d,hd⟩ := hp
    obtain ⟨e,he⟩ := hq
    refine ⟨max d e, fun r hr => ?_⟩
    rw [eval_add]
    exact (natDegree_add_le _ _).trans (max_le_max (hd r hr) (he r hr))
  | monomial n a =>
    refine ⟨a.natDegree + n*D, fun q hq => ?_⟩
    rw [eval_monomial]
    exact natDegree_mul_le.trans (Nat.add_le_add_left
      (natDegree_pow_le.trans (Nat.mul_le_mul_left n hq)) _)

/-- 若许多点共享同一剩余类且导数有共同模逆，这些点必属于
消元方程的某条全局有理多项式支。固定有限采样模式使阈值一致。 -/
theorem recover_branch (P : Equation) (hp : P ≠ 0) (v : ℕ → ℤ)
    (hv : Function.Injective v) (D E : ℕ) (S : Finset ℕ)
    (hD : D < S.card) (hE : E < S.card)
    (hsub : ∀ q : ℚ[X], q.natDegree ≤ D → ((ratEquation P).eval q).natDegree ≤ E)
    (B : ℤ) :
    ∀ᶠ h : ℤ in atTop, ∀ (m b z u : ℤ) (r : ℕ) (x : ℕ → ℤ), h = m^(r+1) →
    (∀ j ∈ S, |x j| ≤ B*h^D) →
    (∀ j ∈ S, m ∣ x j-z) →
    (∀ j ∈ S, m ∣ 1-u*atPoint (derivative P) (b+h*v j) (x j)) →
    (∀ j ∈ S, atPoint P (b+h*v j) (x j) = 0) →
    ∃ q ∈ branches P, ∀ j ∈ S, q.eval ((b+h*v j:ℤ):ℚ) = x j := by
  filter_upwards [rigid_samples S v hv D hD B,eventually_gt_atTop (0:ℤ)] with
    h hr hh m b z u r x he hx hz hu hP
  -- 先求模幂近似，再用根的大小把近似提升为有理多项式等式。
  obtain ⟨w,hw,hw'⟩ := local_approximation P m u z b r D
  rw [← he] at hw'
  obtain ⟨q,hq,hq'⟩ := hr b x w hw hx (fun i hi => hw' (v i) (x i) (hz i hi) (hu i hi)
    (hP i hi))
  refine ⟨q,?_,hq'⟩
  rw [branches,Multiset.mem_toFinset,mem_roots (ratEquation_ne_zero P hp),IsRoot.def]
  -- 采样点参数互异，且个数超过代回后的次数上界，故代回为零多项式。
  let t := fun i => ((b+h*v i:ℤ):ℚ)
  have ht : Set.InjOn t (S:Set ℕ) := by
    intro i _ j _ hij
    exact hv (mul_left_cancel₀ hh.ne' (add_left_cancel (Int.cast_injective hij)))
  refine eq_zero_of_degree_lt_of_eval_index_eq_zero S ht ?_
    (fun i hi => eval_branch_eq_zero P q _ _ (hq' i hi) (hP i hi))
  exact degree_le_natDegree.trans_lt (by exact_mod_cast (hsub q hq).trans_lt hE)

/-!
## 模数的选择与有限分类

在一处取两个非零控制多项式的值的乘积 a≠0，令 m=a²+1。
相同模类下两个控制多项式的值以及它们各自的因子都模 m 可逆。
每个点由四个剩余类编码，分别记录两个坐标和相应的导数逆元。
-/

/-- 在 K 的非负倍数序列中总可取一点使任意给定非零多项式不消失。 -/
theorem sample (A : ℤ[X]) (ha : A ≠ 0) (K : ℕ) (hk : 0 < K) :
    ∃ c : ℕ, A.eval ((K:ℤ)*c) ≠ 0 := by
  by_contra! h
  apply ha
  -- 在 K 的前 deg(A)+1 个互异非负倍数上，不可能处处都是 A 的零点。
  let S := Finset.range (A.natDegree+1)
  have hk' : (K:ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  have hi : Set.InjOn (fun i : ℕ => (K:ℤ)*i) (S:Set ℕ) :=
    fun _ _ _ _ he => Nat.cast_injective (mul_left_cancel₀ hk' he)
  refine eq_zero_of_degree_lt_of_eval_index_eq_zero S hi ?_ (fun i _ => h i)
  apply degree_le_natDegree.trans_lt
  rw [show S = Finset.range _ from rfl,Finset.card_range]
  exact_mod_cast Nat.lt_succ_self A.natDegree

/-- 选定一条等差数列，使两份判别式的任意因子在固定模数下均有逆元。
取模数为基点处乘积的平方加一即可，不需要选素数。 -/
theorem good_modulus (D E : ℤ[X]) (hD : D ≠ 0) (hE : E ≠ 0) (K : ℕ) (hK : 0 < K) :
    ∃ c m : ℕ, 1 < m ∧ ∀ t d : ℤ, (m:ℤ) ∣ t - (K:ℤ)*c →
      (d ∣ D.eval t ∨ d ∣ E.eval t) → ∃ u : ℤ, (m:ℤ) ∣ 1 - u*d := by
  -- 先保证 D 与 E 在同一处都非零，从而 m 大于一。
  let A := D*E
  obtain ⟨c,hc⟩ := sample A (mul_ne_zero hD hE) K hK
  let a := A.eval ((K:ℤ)*c)
  let m := a.natAbs^2+1
  have hm : (m:ℤ) = a^2+1 := by
    rw [show m = a.natAbs^2+1 from rfl,Nat.cast_add,Nat.cast_pow,
      Int.natCast_natAbs,Nat.cast_one,sq_abs]
  have hp : 1 < m := by
    have ha : 0 < a.natAbs^2 := pow_pos (Int.natAbs_pos.mpr hc) _
    exact Nat.succ_lt_succ ha
  refine ⟨c,m,hp,?_⟩
  intro t d ht hd
  have h : d ∣ A.eval t := by
    rw [show A = D*E from rfl,eval_mul]
    exact hd.elim (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
  -- 若乘积在 t 处写作 d·g，模 m 有 d·g≡a，从而 d·(−ag)≡1。
  obtain ⟨g,hg⟩ := h
  have hv : (m:ℤ) ∣ A.eval t - a := ht.trans (sub_dvd_eval_sub _ _ _)
  refine ⟨-a*g,?_⟩
  rw [show 1 - -a*g*d = (m:ℤ) + a*(A.eval t-a) from by rw [hm,hg]; ring]
  exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right hv _)

/-- 模数大于一时，有模逆的整数非零。 -/
theorem unit_ne_zero (m : ℕ) (hm : 1 < m) (d u : ℤ) (hu : (m:ℤ) ∣ 1-u*d) : d ≠ 0 := by
  intro hd
  rw [hd,mul_zero,sub_zero] at hu
  have h := Int.le_of_dvd (by decide : (0:ℤ)<1) hu
  exact hm.not_ge (by exact_mod_cast h)

/-- 把一个带模逆的坐标编码为两个有限剩余类。 -/
theorem code (m : ℕ) (hm : 1 < m) (x d : ℤ) (h : ∃ u : ℤ, (m:ℤ) ∣ 1-u*d) :
    ∃ c : Fin m × Fin m, (m:ℤ) ∣ x - (c.1.val:ℤ) ∧ (m:ℤ) ∣ 1 - (c.2.val:ℤ)*d := by
  have hp : (0:ℤ)<m := by omega
  -- 坐标和逆元都取欧几里得余数，允许原整数为负。
  have residue (a : ℤ) : ∃ z : Fin m, (m:ℤ) ∣ a - (z.val:ℤ) := by
    have h₀ := Int.emod_nonneg a hp.ne'
    have h₁ := Int.emod_lt_of_pos a hp
    refine ⟨⟨(HMod.hMod a (m:ℤ)).toNat,by omega⟩,?_⟩
    simp only [Int.toNat_of_nonneg h₀]
    rw [Int.dvd_iff_emod_eq_zero,← Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.emod_emod]
  obtain ⟨u,hu⟩ := h
  obtain ⟨z,hz⟩ := residue x
  obtain ⟨v,hv⟩ := residue u
  refine ⟨(z,v),hz,?_⟩
  change (m:ℤ) ∣ 1 - (v.val:ℤ)*d
  rw [show 1 - (v.val:ℤ)*d = (1-u*d)+(u-(v.val:ℤ))*d from by ring]
  exact dvd_add hu (dvd_mul_of_dvd_left hv _)

/-- 同时为两个坐标分类，记录根与导数逆元的剩余类。 -/
abbrev Palette (m : ℕ) := (Fin m × Fin m) × (Fin m × Fin m)

/-- 两组带逆元的坐标中，总有许多指标共享同一种颜色。 -/
theorem same_color (m : ℕ) (hm : 1 < m) (L N : ℕ) (hL : Fintype.card (Palette m)*N < L)
    (x y d e : ℕ → ℤ)
    (hd : ∀ i, ∃ u : ℤ, (m:ℤ) ∣ 1-u*d i)
    (he : ∀ i, ∃ u : ℤ, (m:ℤ) ∣ 1-u*e i) :
    ∃ S ∈ (Finset.range L).powerset, N < S.card ∧ ∃ z u w v : ℤ, ∀ i ∈ S,
      (m:ℤ) ∣ x i-z ∧ (m:ℤ) ∣ 1-u*d i ∧ (m:ℤ) ∣ y i-w ∧ (m:ℤ) ∣ 1-v*e i := by
  -- 先将每个坐标的余类与相应导数的模逆配对，作为该坐标的有限编码。
  choose a ha using fun i => code m hm (x i) (d i) (hd i)
  choose b hb using fun i => code m hm (y i) (e i) (he i)
  -- 把两个编码配对，由抽屉原理取出一个大颜色类。
  let f : ℕ → Palette m := fun i => (a i,b i)
  obtain ⟨c,_,hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := Finset.range L) (t := Finset.univ) (f := f) (n := N)
    (fun i _ => Finset.mem_univ _) (by simpa using hL)
  refine ⟨_,Finset.mem_powerset.mpr (Finset.filter_subset _ _),hc,
    c.1.1.val,c.1.2.val,c.2.1.val,c.2.2.val,?_⟩
  -- 固定颜色的所有样本共享两组起始余类与逆元，从而能共用两份提升多项式。
  intro i hi
  rw [← (Finset.mem_filter.mp hi).2]
  exact ⟨(ha i).1,(ha i).2,(hb i).1,(hb i).2⟩

/-!
## 同步恢复两个坐标

消元多项式确定了样本数阈值。对一个有限采样模式，所有子集也只有有限多个，
因此可同时选择使增长估计与精确插值成立的步长阈值。
取样长度超过颜色数乘以两个坐标所需的最大样本数，即可找到共享两条支的一组点。
-/

/-- 固定消元方程后，样本数阈值只依赖于该方程。随后任取有限采样模式，
在足够大的步长上，达到阈值的每个同色子集都落在一条全局支上。 -/
theorem uniform_recovery (P : Equation) (hp : P ≠ 0) :
    ∃ N : ℕ, ∀ (L : ℕ) (v : ℕ → ℤ), Function.Injective v → ∀ A : ℤ,
      ∀ᶠ h : ℤ in atTop, ∀ S ∈ (Finset.range L).powerset, N < S.card →
      ∀ (m : ℕ) (b z u : ℤ) (r : ℕ) (x : ℕ → ℤ), 1 < m → h = (m:ℤ)^(r+1) →
      (∀ j ∈ S, |b+h*v j| ≤ |A| * h) →
      (∀ j ∈ S, (m:ℤ) ∣ x j-z) →
      (∀ j ∈ S, (m:ℤ) ∣ 1-u*atPoint (derivative P) (b+h*v j) (x j)) →
      (∀ j ∈ S, atPoint P (b+h*v j) (x j) = 0) →
      ∃ q ∈ branches P, ∀ j ∈ S, q.eval ((b+h*v j:ℤ):ℚ) = x j := by
  -- 整数根的增长次数 D 与代回方程后的次数 E 均与采样模式无关。
  let D := weight P
  obtain ⟨E,hE⟩ := substitution_degree (ratEquation P) D
  refine ⟨max D E,?_⟩
  intro L v hv A
  obtain ⟨B,_,hB⟩ := root_bound P A D le_rfl
  -- 对有限幂集逐一应用单个分支恢复，所有步长阈值可同时满足。
  apply (eventually_all_finset _).mpr
  intro S _
  by_cases hs : max D E < S.card
  · obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hs
    filter_upwards [recover_branch P hp v hv D E S h₁ h₂ hE B,
      eventually_ge_atTop (1:ℤ)] with h hr hh _ m b z u r x hm he ht hz hu hP
    refine hr m b z u r x he ?_ hz hu hP
    intro j hj
    exact hB _ _ _ hh (ht j hj) (hP j hj) (unit_ne_zero m hm _ u (hu j hj))
  · exact Eventually.of_forall (fun _ h => (hs h).elim)

/-- 允许仅在所考察的有限指标集上给出导数逆元。 -/
theorem same_color_on (m : ℕ) (hm : 1 < m) (L N : ℕ) (hL : Fintype.card (Palette m)*N < L)
    (x y d e : ℕ → ℤ)
    (hd : ∀ i < L, ∃ u : ℤ, (m:ℤ) ∣ 1-u*d i)
    (he : ∀ i < L, ∃ u : ℤ, (m:ℤ) ∣ 1-u*e i) :
    ∃ S ∈ (Finset.range L).powerset, N < S.card ∧ ∃ z u w v : ℤ, ∀ i ∈ S,
      (m:ℤ) ∣ x i-z ∧ (m:ℤ) ∣ 1-u*d i ∧ (m:ℤ) ∣ y i-w ∧ (m:ℤ) ∣ 1-v*e i := by
  -- 对范围以外的指标任取单位导数 1，不影响范围内的分类。
  let extend := fun (f : ℕ → ℤ) i => if i<L then f i else 1
  have h (f : ℕ → ℤ) (hf : ∀ i < L, ∃ u : ℤ, (m:ℤ) ∣ 1-u*f i) :
      ∀ i, ∃ u : ℤ, (m:ℤ) ∣ 1-u*extend f i := by
    intro i
    by_cases hi : i < L
    · simpa [extend,hi] using hf i hi
    · exact ⟨1,by simp [extend,hi]⟩
  -- 应用全指标版本后，所选颜色类仍在原范围内。还原两个真实的导数值。
  obtain ⟨S,hS,hs,z,u,w,v,hc⟩ := same_color m hm L N hL x y _ _ (h d hd) (h e he)
  refine ⟨S,hS,hs,z,u,w,v,?_⟩
  intro i hi
  have h' := Finset.mem_range.mp (Finset.mem_powerset.mp hS hi)
  simpa [extend,h'] using hc i hi

/-- 两坐标的消元方程一起处理。取样长度 L 与步长、起始参数无关。
若每一点都有模逆且坐标参数都在指定范围内，就至少有一个点同时落在两条支上。 -/
theorem pair_recovery (P Q : Equation) (hp : P ≠ 0) (hq : Q ≠ 0)
    (m : ℕ) (hm : 1 < m) (v : ℕ → ℤ) (hv : Function.Injective v) :
    ∃ L : ℕ, 0 < L ∧ ∀ A : ℤ, ∀ᶠ h : ℤ in atTop,
      ∀ (b : ℤ) (r : ℕ) (x y : ℕ → ℤ), h = (m:ℤ)^(r+1) →
      (∀ j < L, |b+h*v j| ≤ |A| * h) →
      (∀ j < L, atPoint P (b+h*v j) (x j) = 0) →
      (∀ j < L, atPoint Q (b+h*v j) (y j) = 0) →
      (∀ j < L, ∃ u : ℤ, (m:ℤ) ∣ 1-u*atPoint (derivative P) (b+h*v j) (x j)) →
      (∀ j < L, ∃ u : ℤ, (m:ℤ) ∣ 1-u*atPoint (derivative Q) (b+h*v j) (y j)) →
      ∃ p ∈ branches P, ∃ q ∈ branches Q, ∃ j < L,
        p.eval ((b+h*v j:ℤ):ℚ) = x j ∧ q.eval ((b+h*v j:ℤ):ℚ) = y j := by
  obtain ⟨N,hN⟩ := uniform_recovery P hp
  obtain ⟨M,hM⟩ := uniform_recovery Q hq
  -- 采样长度 L 预先选好，之后才决定参数允许的放缩范围 A。
  let L := Fintype.card (Palette m)*max N M+1
  refine ⟨L,Nat.succ_pos _,?_⟩
  intro A
  filter_upwards [hN L v hv A,hM L v hv A] with h hn hk b r x y he ht hP hQ hd hd'
  obtain ⟨S,hS,hs,z,u,w,a,hc⟩ := same_color_on m hm L (max N M) (Nat.lt_succ_self _)
    x y (fun j => atPoint (derivative P) (b+h*v j) (x j))
    (fun j => atPoint (derivative Q) (b+h*v j) (y j)) hd hd'
  have hl (j : ℕ) (hj : j ∈ S) : j < L := Finset.mem_range.mp (Finset.mem_powerset.mp hS hj)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hs
  -- 同一指标集 S 同时超过两个阈值，故可分别恢复两条支。
  obtain ⟨p,hp',hpx⟩ := hn S hS h₁ m b z u r x hm he
    (fun j hj => ht j (hl j hj)) (fun j hj => (hc j hj).1)
    (fun j hj => (hc j hj).2.1) (fun j hj => hP j (hl j hj))
  obtain ⟨q,hq',hqy⟩ := hk S hS h₂ m b w a r y hm he
    (fun j hj => ht j (hl j hj)) (fun j hj => (hc j hj).2.2.1)
    (fun j hj => (hc j hj).2.2.2) (fun j hj => hQ j (hl j hj))
  -- 取同一指标集合中的任意一点，保证两个坐标的分支在同一参数处命中。
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hs)
  exact ⟨p,hp',q,hq',j,hl j hj,hpx j hj,hqy j hj⟩

/-!
## 每一列中必有缺口

把满足两个坐标消元方程且满足导数整除条件的指标标为例外。
若任意固定的两条全局支只能命中有限多个例外点，则对充分大的一列采样点，
全列例外将导致有限候选支中的某一对再次命中，产生矛盾。
-/

/-- 固定长度的短等差数列全体落在统一的放缩区间内。 -/
theorem progression_le {b h j L : ℕ} (hb : b ≤ 3*h) (hj : j < L) :
    b+h*j ≤ (3+L)*h := by
  rw [add_mul,mul_comm L]
  exact Nat.add_le_add hb (Nat.mul_le_mul_left h hj.le)

/-- 例外点同时满足的整系数方程与导数整除条件。 -/
def controls (K : ℕ) (P : Equation) (D : ℤ[X]) (x : ℕ → ℤ) (hit : ℕ → Prop) : Prop :=
  ∀ n : ℕ, hit n → atPoint P ((K:ℤ)*n) (x n) = 0 ∧
    atPoint (derivative P) ((K:ℤ)*n) (x n) ∣ D.eval ((K:ℤ)*n)

/-- 若每一对全局有理支均只贡献有限个例外点，则在固定模类中，
步长 h=m^(r+1) 充分大时每列的前 L 项至少有一项不例外。 -/
theorem block_gap (P Q : Equation) (D E : ℤ[X]) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hd : D ≠ 0) (he : E ≠ 0) (K : ℕ) (hK : 0 < K) (x y : ℕ → ℤ) (hit : ℕ → Prop)
    (hP : controls K P D x hit) (hQ : controls K Q E y hit)
    (hfin : ∀ p ∈ branches P, ∀ q ∈ branches Q, ∀ᶠ n : ℕ in atTop, hit n →
      p.eval ((K:ℚ)*n) = x n → q.eval ((K:ℚ)*n) = y n → False) :
    ∃ c m L : ℕ, 1 < m ∧ 0 < L ∧ ∀ᶠ h : ℕ in atTop, ∀ r : ℕ, h = m^(r+1) →
      ∀ b : ℕ, h ≤ b → b ≤ 3*h → (m:ℤ) ∣ (b:ℤ)-c → ∃ j < L, ¬ hit (b+h*j) := by
  obtain ⟨c,m,hm,hmod⟩ := good_modulus D E hd he K hK
  -- 参数是 K·n，采样点因此使用固定节点 v(j)=K·j。
  let v := fun j : ℕ => (K:ℤ)*j
  have hv : Function.Injective v :=
    fun _ _ h => Nat.cast_injective (mul_left_cancel₀ (by exact_mod_cast hK.ne' : (K:ℤ) ≠ 0) h)
  obtain ⟨L,hL,hr⟩ := pair_recovery P Q hp hq m hm v hv
  let A : ℤ := (K:ℤ)*(3+L)
  have hrec := (tendsto_natCast_atTop_atTop (R := ℤ)).eventually (hr A)
  -- 全局支只有有限多对，所以可以共同避开它们的最后一个例外点。
  have ht := (eventually_all_finset (branches P)).mpr (fun p h =>
    (eventually_all_finset (branches Q)).mpr (hfin p h))
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp ht
  refine ⟨c,m,L,hm,hL,?_⟩
  filter_upwards [hrec,eventually_ge_atTop n₀] with h hR h₀ r hr' b hb hb' hc
  -- 假设某列全为例外，列中每个点都适用两份消元方程。
  by_contra! hall
  let n := fun j : ℕ => b+h*j
  let t := fun j : ℕ => (K:ℤ)*b + (h:ℤ)*v j
  have hstep : (h:ℤ) = (m:ℤ)^(r+1) := by exact_mod_cast hr'
  have ht' (j : ℕ) : t j = (K:ℤ)*n j := by
    unfold t n v
    push_cast
    ring
  -- 步长被 m 整除，因此整个列的控制多项式值都有模逆。
  have hcong (j : ℕ) : (m:ℤ) ∣ t j - (K:ℤ)*c := by
    have hm' : (m:ℤ) ∣ (h:ℤ) := by rw [hstep]; exact dvd_pow_self _ (Nat.succ_ne_zero _)
    rw [show t j - (K:ℤ)*c = (K:ℤ)*((b:ℤ)-c)+(h:ℤ)*v j from by unfold t; ring]
    exact dvd_add (dvd_mul_of_dvd_right hc _) (dvd_mul_of_dvd_left hm' _)
  -- 列长已经固定，起点不超过三倍步长。全部参数绝对值因而不超过 A 倍步长。
  have hbound (j : ℕ) (hj : j < L) : |t j| ≤ |A| * (h:ℤ) := by
    rw [ht']
    have ha : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) (by omega)
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),abs_of_nonneg ha]
    unfold A n
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact_mod_cast progression_le hb' hj
  -- 用全列命中例外集的假设，将两份消元等式和导数整除同时限制到采样节点。
  have pinfo (j : ℕ) (hj : j < L) :
      atPoint P (t j) (x (n j)) = 0 ∧ atPoint (derivative P) (t j) (x (n j)) ∣ D.eval (t j) := by
    rw [ht']
    exact hP _ (hall j hj)
  have qinfo (j : ℕ) (hj : j < L) :
      atPoint Q (t j) (y (n j)) = 0 ∧ atPoint (derivative Q) (t j) (y (n j)) ∣ E.eval (t j) := by
    rw [ht']
    exact hQ _ (hall j hj)
  -- 恢复出的支在列中某处同时命中，与共同的尾部排除矛盾。
  obtain ⟨p,hin,q,hjn,j,hj,hx,hy⟩ := hR ((K:ℤ)*b) r (fun j => x (n j)) (fun j => y (n j))
    hstep hbound (fun j hj => (pinfo j hj).1) (fun j hj => (qinfo j hj).1)
    (fun j hj => hmod _ _ (hcong j) (.inl (pinfo j hj).2))
    (fun j hj => hmod _ _ (hcong j) (.inr (qinfo j hj).2))
  have hnj : n₀ ≤ n j := h₀.trans (hb.trans (Nat.le_add_right _ _))
  apply hn₀ (n j) hnj p hin q hjn (hall j hj)
  · change p.eval ((t j:ℤ):ℚ) = (x (n j):ℚ) at hx
    rw [ht'] at hx
    push_cast at hx
    exact hx
  · change q.eval ((t j:ℤ):ℚ) = (y (n j):ℚ) at hy
    rw [ht'] at hy
    push_cast at hy
    exact hy

/-!
## 用互不相交的等差列计数

固定步长 h=m^(r+1)。在 [h,3h] 内取 m^r 个起点，使它们模 m 相同而模 h 互异。
于是每一列中的一个非例外指标，共给出 m^r 个不同的非例外指标，
而它们的上界仅为 h 的固定倍数。
-/

/-- 把允许的起点按步长的同余类分开。每一列选一个不例外的指标后，
不同列的指标必不同。 -/
theorem disjoint_blocks (c m L r : ℕ) (hm : 1 < m) (hit : ℕ → Prop)
    (hc : c ≤ m^(r+1))
    (hgap : ∀ b : ℕ, m^(r+1) ≤ b → b ≤ 3*m^(r+1) → (m:ℤ) ∣ (b:ℤ)-c →
      ∃ j < L, ¬ hit (b+m^(r+1)*j)) :
    ∃ T : Finset ℕ, T.card = m^r ∧ ∀ n ∈ T, ¬ hit n ∧ n ≤ (3+L)*m^(r+1) := by
  let h := m^(r+1)
  -- 起点 b(i)=c+h+m·i 在允许范围内，且全部与 c 模 m 同余。
  let b := fun i => c+h+m*i
  have hmul : h = m*m^r := pow_succ' _ _
  have hbase (i : ℕ) : h ≤ b i := Nat.le_add_right_of_le (Nat.le_add_left _ _)
  have hupper (i : ℕ) (hi : i < m^r) : b i ≤ 3*h := by
    have hmi := (Nat.mul_le_mul_left m hi.le).trans_eq hmul.symm
    change c ≤ h at hc
    unfold b
    omega
  have hcong (i : ℕ) : (m:ℤ) ∣ (b i:ℤ)-c := by
    refine ⟨(m:ℤ)^r+i,?_⟩
    unfold b
    rw [hmul]
    push_cast
    ring
  -- 逐列选择一个没有命中例外曲线的节点，各列选中的节点编号允许不同。
  choose! j hj using fun i hi => hgap (b i) (hbase i) (hupper i hi) (hcong i)
  -- 设各列选中的指标相等，先减去 c+h，再消去 m，对 m^r 取余即可恢复 i。
  let f := fun i => b i + h*j i
  have hinj : Set.InjOn f (Finset.range (m^r):Set ℕ) := by
    intro i hi k hk he
    have heq (a : ℕ) : f a = c+h + m*(a + m^r*j a) := by
      unfold f b
      rw [mul_add,← mul_assoc m (m^r),← hmul,add_assoc]
    rw [heq,heq] at he
    have h := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (Nat.add_left_cancel he)
    have h' := congrArg (fun n => n % m^r) h
    have hi' := Finset.mem_range.mp hi
    have hk' := Finset.mem_range.mp hk
    simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi',Nat.mod_eq_of_lt hk'] using h'
  -- 把每列选出的指标收集为有限集合。单射保证基数不变，列长给出统一上界。
  refine ⟨(Finset.range (m^r)).image f,?_,?_⟩
  · rw [Finset.card_image_of_injOn hinj,Finset.card_range]
  · intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    have hi' := Finset.mem_range.mp hi
    exact ⟨(hj i hi').2,progression_le (hupper i hi') (hj i hi').1⟩

/-- 每列至多需要 L 项便出现一个不例外的指标，由此得到沿无穷子列
的正比例下界。系数 K 是整系数化时的固定放缩因子。 -/
theorem count_gaps (K : ℕ) (hK : 0 < K) (hit : ℕ → Prop)
    (hg : ∃ c m L : ℕ, 1 < m ∧ 0 < L ∧ ∀ᶠ h : ℕ in atTop, ∀ r : ℕ, h = m^(r+1) →
      ∀ b : ℕ, h ≤ b → b ≤ 3*h → (m:ℤ) ∣ (b:ℤ)-c → ∃ j < L, ¬ hit (b+h*j)) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∃ᶠ N : ℕ in atTop, ∃ T : Finset ℕ, 0 < N ∧
      (∀ n ∈ T, ¬ hit n ∧ K*n ≤ N) ∧ N ≤ C₀*T.card := by
  obtain ⟨c,m,L,hm,hL,hg'⟩ := hg
  obtain ⟨h₀,hgap⟩ := eventually_atTop.mp hg'
  refine ⟨K*(3+L)*m,Nat.mul_pos (Nat.mul_pos hK (by omega)) (by omega),?_⟩
  rw [frequently_atTop]
  intro N₀
  -- 同时超过任意给定下界、固定基点和前述步长阈值。
  let r := N₀+c+h₀
  let h := m^(r+1)
  have hr : r < h := (Nat.lt_succ_self _).trans (Nat.lt_pow_self hm)
  have hc : c ≤ h := by unfold r at hr; omega
  have hh : h₀ ≤ h := by unfold r at hr; omega
  have hn : N₀ ≤ h := by unfold r at hr; omega
  obtain ⟨T,hT,ht⟩ := disjoint_blocks c m L r hm hit hc (hgap h hh r rfl)
  -- 样本数 m^r 与数值上界 K·(3+L)·m^(r+1) 仅差一个固定因子。
  have h₀' : 0 < K*(3+L) := Nat.mul_pos hK (by omega)
  have h₁ : h ≤ K*(3+L)*h := Nat.le_mul_of_pos_left _ h₀'
  refine ⟨K*(3+L)*h,hn.trans h₁,T,(Nat.zero_le _).trans_lt (hr.trans_le h₁),?_,?_⟩
  · intro n hn'
    refine ⟨(ht n hn').1,?_⟩
    rw [mul_assoc]
    exact Nat.mul_le_mul_left K (ht n hn').2
  · rw [hT,show h = m^(r+1) from rfl,pow_succ',mul_assoc (K*(3+L)) m (m^r)]

/-!
## 扇区整数双射中的例外曲线

对每个整数值 K·n 选取扇区内的反演点。将落在 H=0 上的点标为例外。
消元给每个坐标提供一个控制多项式，全局有理支的排除给出每对支的有限性。
最后按反演点把指标集的线性下界转为曲线外点集的线性下界。
-/

/-- 在例外曲线上，反函数的每个坐标都由某一非零多项式控制。 -/
theorem coordinate_control (F H : MvPolynomial (Fin 2) ℤ) (hH : H ≠ 0)
    (K : ℕ) (z : ℕ → ℤ × ℤ)
    (hz : ∀ n : ℕ, MvPolynomial.eval ![(z n).1,(z n).2] F = (K:ℤ)*n)
    (i : Fin 2) :
    ∃ (P : Equation) (D : ℤ[X]), P ≠ 0 ∧ D ≠ 0 ∧
      controls K P D (fun n => ![(z n).1,(z n).2] i)
        (fun n => MvPolynomial.eval ![(z n).1,(z n).2] H = 0) := by
  -- 在给定坐标方向上消元，并将内层参数换成 K·n。
  obtain ⟨P,D,hP,hD,hr,hd⟩ := eliminate_coordinate F H hH i
  refine ⟨P,D,hP,hD,?_⟩
  intro n hn
  have he := hr ![(z n).1,(z n).2] hn
  rw [hz] at he
  rw [atPoint_eq,atPoint_eq]
  exact ⟨he,hd _ _ he⟩

/-- 若每一对有理支至多同时命中有限多个反演点，则任意固定代数曲线
都遗漏正比例的扇区整数点，按放缩后的函数值计数。 -/
theorem dense_of_escape (s : ℝ) (F H : MvPolynomial (Fin 2) ℤ) (hH : H ≠ 0)
    (K : ℕ) (hK : 0 < K)
    (hf : Set.BijOn (fun z : ℤ × ℤ => MvPolynomial.eval ![z.1,z.2] F)
      {z | Inside s z.1 z.2} (Set.range (fun n : ℕ => (K:ℤ)*n)))
    (hescape : ∀ p q : ℚ[X], ∀ᶠ n : ℕ in atTop, ∀ x y : ℤ, Inside s x y →
      MvPolynomial.eval ![x,y] F = (K:ℤ)*n → MvPolynomial.eval ![x,y] H = 0 →
      p.eval ((K:ℚ)*n) = x → q.eval ((K:ℚ)*n) = y → False) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∃ᶠ N : ℕ in atTop, ∃ T : Finset (ℤ × ℤ), 0 < N ∧
      (∀ z ∈ T, Inside s z.1 z.2 ∧ MvPolynomial.eval ![z.1,z.2] H ≠ 0 ∧
        |(MvPolynomial.eval ![z.1,z.2] F : ℝ)| ≤ (N : ℝ)) ∧ N ≤ C₀*T.card := by
  -- 满射性为每个值提供原像，不同整数值对应的原像必异。
  have hi (n : ℕ) : ∃ z : ℤ × ℤ, Inside s z.1 z.2 ∧
      MvPolynomial.eval ![z.1,z.2] F = (K:ℤ)*n := hf.surjOn (Set.mem_range_self n)
  choose z hz he using hi
  have hinj : Function.Injective z := by
    intro a b h
    have ha := he a
    rw [h,he] at ha
    have hk : (K:ℤ) ≠ 0 := by exact_mod_cast hK.ne'
    exact Nat.cast_injective (mul_left_cancel₀ hk ha.symm)
  -- 两个坐标共用同一个例外条件，逐一获得方程与导数整除。
  let hit := fun n => MvPolynomial.eval ![(z n).1,(z n).2] H = 0
  obtain ⟨P,D,hP,hD,hp⟩ := coordinate_control F H hH K z he 0
  obtain ⟨Q,E,hQ,hE,hq⟩ := coordinate_control F H hH K z he 1
  -- 全局支对只有有限多个，每一对最终都不能给出被选原像，故每个长列都有缺口。
  have hg := block_gap P Q D E hP hQ hD hE K hK (fun n => (z n).1) (fun n => (z n).2)
    hit hp hq (by
      intro p _ q _
      filter_upwards [hescape p q] with n hn
      exact hn _ _ (hz n) (he n))
  -- 由每列的缺口得到正比例指标，再用原像映射保持基数。
  obtain ⟨C₀,hC,hcount⟩ := count_gaps K hK hit hg
  refine ⟨C₀,hC,hcount.mono ?_⟩
  rintro N ⟨T,hN,hT,hcard⟩
  refine ⟨T.image z,hN,?_,?_⟩
  · intro w hw
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hw
    refine ⟨hz n,(hT n hn).1,?_⟩
    -- 在所选原像处函数值正好是 K·n，非负性使实数绝对值上界直接来自指标上界。
    rw [he]
    push_cast
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    exact_mod_cast (hT n hn).2
  · rwa [Finset.card_image_of_injective T hinj]

/-- 任意固定非零多项式定义的曲线，在足够多的值域截断上，
都至少遗漏一固定正比例的扇区反演点。常数 C₀ 可以依赖双射与曲线。 -/
theorem dense (s : ℝ) (hs : 0 < s) (F H : MvPolynomial (Fin 2) ℤ) (hH : H ≠ 0)
    (K : ℕ) (hK : 0 < K)
    (hf : Set.BijOn (fun z : ℤ × ℤ => MvPolynomial.eval ![z.1,z.2] F)
      {z | Inside s z.1 z.2} (Set.range (fun n : ℕ => (K:ℤ)*n))) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∃ᶠ N : ℕ in atTop, ∃ T : Finset (ℤ × ℤ), 0 < N ∧
      (∀ z ∈ T, Inside s z.1 z.2 ∧ MvPolynomial.eval ![z.1,z.2] H ≠ 0 ∧
        |(MvPolynomial.eval ![z.1,z.2] F : ℝ)| ≤ (N : ℝ)) ∧ N ≤ C₀*T.card :=
  dense_of_escape s F H hH K hK hf (branch_escape s hs F H hH K hK hf)

end
end Conjectures.Goldbach.SectorPacking.Curve
