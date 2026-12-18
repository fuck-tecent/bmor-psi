import Conjectures.Goldbach.FfsumOdd.PatternMoments
import Conjectures.Goldbach.FfsumOdd.RoughTools
import Conjectures.Goldbach.FfsumOdd.UnitWindows
import Conjectures.Goldbach.FfsumOdd.Profile
import Conjectures.Goldbach.FfsumOdd.Rectangle
import Conjectures.Goldbach.FfsumOdd.FieldAndSieve

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternBad in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternEuler

/-!
# 粗糙模型中的分块筛

无标记余因子的密度不是独立事件乘积。只对总次数不超过余因子长度的
联合测试取值，就可以由分块容斥同时得到精确上界和下界。单个联合测试的计数
来自首一多项式的同余类，不含素多项式分布误差。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

/-- 已核验分块筛使用的显式相对误差。 -/
def sieveRate (k : ℕ) : ℝ := SuperPolyChar2.Part52JointBinBound.rate 2 k

/-- 分块筛相对误差非负。 -/
theorem rate_nonneg (k : ℕ) : 0 ≤ sieveRate k := by
  unfold sieveRate SuperPolyChar2.Part52JointBinBound.rate
  dsimp
  positivity

/-- 首一多项式的被整除概率不超过非零单位同余类中的上界。 -/
theorem recip_ap {P : Poly} (hm : P.Monic) (hi : Irreducible P) :
    normRecip P ≤ apProb 1 P := by
  have hp := prime_norm (prime_deg_pos hm hi)
  rw [normRecip,apProb,ite_eq_right (fun h => hi.not_isUnit (isUnit_of_dvd_one h))]
  exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)

/-- 联合整除测试恰好是各列概率乘积。 -/
theorem monic_joint {y d : ℕ} {D : Finset Poly} (hd : D ⊆ primeSet y)
    (ht : (∑ P ∈ D, P.natDegree) ≤ d) :
    Sieve.joint (monics d) (fun _ => 1) (fun X => smallFactors y X) D =
      (𝓺:ℝ)^d * ∏ P ∈ D, normRecip P := by
  have hm (P : Poly) (hp : P ∈ D) : P.Monic := (mem_primeSet.mp (hd hp)).1
  have he := natDegree_prod_of_monic D (fun P => P) hm
  have hc : ((monics d).filter ((∏ P ∈ D, P) ∣ ·)).card = 𝓺^(d-(∏ P ∈ D, P).natDegree) := by
    simpa only [AdjoinRoot.mk_eq_zero] using
      residue_count (monic_prod_of_monic _ _ hm) (he.le.trans ht) 0
  rw [count_joint y (monics d) (fun X => X) hd]
  simp only [hc,he,Nat.cast_pow,normRecip,prod_div_distrib,
    Finset.prod_const_one,prod_pow_eq_pow_sum]
  rw [← mul_div_assoc,mul_one,eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel ht]

/-- 余因子次数覆盖联合测试预算时，粗糙正密度与有限 Euler 乘积的双向估计。 -/
theorem rough_euler {y k d : ℕ} (hy : 1 ≤ y) (hd : budget y k ≤ d) :
    |R y d - euler y| ≤ euler y * sieveRate k := by
  have hb (j : ℕ) (hj : j ∈ range (y+2)) (P : Poly) (hp : P ∈ blocks y j) :
      normRecip P ≤ apProb 1 P := by
    have hs : P ∈ (range (y+2)).biUnion (blocks y) := mem_biUnion.mpr ⟨j,hj,hp⟩
    rw [blocks_all hy] at hs
    obtain ⟨hm,hi,_⟩ := mem_primeSet.mp hs
    exact recip_ap hm hi
  have hs := Sieve.exact_sieve (range (y+2)) (blocks y) (fun _ _ _ _ hn => block_disjoint y hn)
    k normRecip (fun P => (recip_pos P).le)
    (fun j hj P hp => (hb j hj P hp).trans (block_half y j 1 P hp))
    (by norm_num : (0:ℝ) ≤ 2)
    (fun j hj => (sum_le_sum (hb j hj)).trans (block_mass y j 1))
    (monics d) (fun _ => 1) (fun X => smallFactors y X)
    (by positivity : (0:ℝ) ≤ (𝓺:ℝ)^d) (fun _ _ => zero_le_one)
  rw [blocks_all hy] at hs
  have he := hs (fun _ hD hA => monic_joint hD ((test_budget hD hA).trans hd))
  rw [total_rough y (monics d) (fun X => X)] at he
  change |(((monics d).filter (rough y)).card:ℝ) - (𝓺:ℝ)^d * euler y| ≤
    (𝓺:ℝ)^d * euler y * sieveRate k at he
  have hp : (0:ℝ) < (𝓺:ℝ)^d := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,mul_sub,abs_of_pos hp,R,density,mul_div_cancel₀ _ hp.ne',
    ← mul_assoc]
  exact he

end

end OddGoldbach.Pattern.Degree

end PatternEuler

section PatternRamp

/-!
# 线性标记的有限网格总重

区间端点总是向上取整，故当等号落在右端点时恰好不计该项。
直接计算一次差分的原函数，离散质量至多比连续三角形面积多一个网格步长。
-/

namespace OddGoldbach.Pattern.Degree

open Finset
open scoped Classical

noncomputable section

/-- 半开区间中的线性标记权。 -/
def lin (a b s : ℝ) : ℝ := (Set.Ico a b).indicator (fun t => 1/2-t) s

/-- 整个支撑在左半区间时标记权非负。 -/
theorem lin_nonneg {a b : ℝ} (hb : b ≤ 1/2) (s : ℝ) : 0 ≤ lin a b s := by
  by_cases h : s ∈ Set.Ico a b
  · rw [lin,Set.indicator_of_mem h]
    exact sub_nonneg.mpr (h.2.le.trans hb)
  · rw [lin,Set.indicator_of_notMem h]

/-- 左半区间的总权重。 -/
theorem lin_sum {a b : ℝ} {n : ℕ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2)
    (hn : 0 < n) :
    (∑ i ∈ range (n+1), lin a b (i/n)) / n ≤ Grid.J a b + 1/n := by
  have hd : (0:ℝ) < n := by positivity
  let A : ℕ := ⌈a*n⌉₊
  let B : ℕ := ⌈b*n⌉₊
  have hAB : A ≤ B := Nat.ceil_mono (mul_le_mul_of_nonneg_right hab hd.le)
  have hB : B ≤ n := Nat.ceil_le.mpr (by nlinarith)
  -- 两个取整端点恰好编码左闭右开区间。
  have hs : (range (n+1)).filter (fun i : ℕ => (i:ℝ)/n ∈ Set.Ico a b) = Ico A B := by
    ext i
    have hi : ((i:ℝ)/n ∈ Set.Ico a b) ↔ A ≤ i ∧ i < B := by
      rw [Set.mem_Ico,le_div_iff₀ hd,div_lt_iff₀ hd,← Nat.ceil_le,← Nat.lt_ceil]
    rw [mem_filter,hi,mem_range,mem_Ico]
    omega
  let V (i : ℕ) := (i:ℝ)/n * (1 - (i:ℝ)/n + 1/n)/2
  have hv (i : ℕ) : (1/2 - (i:ℝ)/n)/n = V (i+1) - V i := by
    unfold V
    push_cast
    ring
  calc
    _ = (∑ i ∈ Ico A B, (1/2 - (i:ℝ)/n)/n) := by
      rw [← hs,sum_filter,Finset.sum_div]
      refine sum_congr rfl fun i _ => ?_
      simp only [lin,Set.indicator_apply,ite_div,zero_div]
    _ = V B - V A := by
      simp_rw [hv]
      rw [sum_Ico_eq_sum_range]
      have ht := sum_range_sub (fun i => V (A+i)) (B-A)
      simpa only [Nat.add_sub_of_le hAB,add_zero,Nat.add_assoc] using ht
    _ ≤ _ := by
      have h₁ : a ≤ (A:ℝ)/n := (le_div_iff₀ hd).mpr (Nat.le_ceil _)
      have h₂ : b ≤ (B:ℝ)/n := (le_div_iff₀ hd).mpr (Nat.le_ceil _)
      have h₃ : (B:ℝ)/n ≤ b + 1/n := by
        rw [div_le_iff₀ hd,add_mul,div_mul_cancel₀ _ hd.ne']
        exact (Nat.ceil_lt_add_one (mul_nonneg (ha.trans hab) hd.le)).le
      have h₄ : 0 ≤ (B:ℝ)/n - (A:ℝ)/n := sub_nonneg.mpr
        (div_le_div_of_nonneg_right (by exact_mod_cast hAB) hd.le)
      have h₅ : (B:ℝ)/n - (A:ℝ)/n ≤ b-a + 1/n := by linarith
      have h₆ : 1 - (B:ℝ)/n - (A:ℝ)/n + 1/n ≤ 1-a-b+1/n := by linarith
      have h₇ : 1/n ≤ (1:ℝ) := (div_le_one hd).mpr (by exact_mod_cast hn)
      have hu := mul_le_mul_of_nonneg_left h₆ h₄
      have hu' := mul_le_mul_of_nonneg_right h₅ (show 0 ≤ 1-a-b+1/n by
        linarith [show (0:ℝ) ≤ 1/n by positivity])
      unfold V Grid.J
      nlinarith [mul_nonneg ha (show (0:ℝ) ≤ 1/n by positivity),
        mul_nonneg (sub_nonneg.mpr h₇) (show (0:ℝ) ≤ 1/n by positivity)]

/-- 对分层逐次应用同一常数的密度上界，再汇总回完整模型。 -/
theorem model_lin_le {y n : ℕ} {a b C : ℝ} {f : Finset Poly → Finset Poly → ℝ}
    (hn : 0 < n) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) (hc : 0 ≤ C)
    (he : ∀ i ≤ n, (n:ℝ)^2 * paired y i (n-i) f ≤ lin a b (i/n) * C) :
    model y n (splitTest f) ≤ (Grid.J a b + 1/n) * C := by
  rw [model_split]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (lin_sum ha hab hb hn) hc)
  have hd : (0:ℝ) < n := by positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ hd,sum_mul,mul_right_comm,← sq,mul_sum]
  exact sum_le_sum fun i hi => he i (Nat.le_of_lt_succ (mem_range.mp hi))

end

end OddGoldbach.Pattern.Degree

end PatternRamp

section PatternCosts

/-!
# 单格两端按标记次数估价

大标记端保留余因子符号，交换两个独立求和后得到两项有符号密度之积。
另一端保留整个未标记平方。只有在此时去掉不交限制，才能继续使用带符号
密度的单侧估计及平方平均的常数。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

/-- 大标记端分层的双变量系数。 -/
def xMark (d a b u : ℝ) (S T : Finset Poly) : ℝ :=
  if Large (normDeg d) u S ∧ Large (normDeg d) u T then
    |coeff (normDeg d) a b S| * (1-sign S * sign T) else 0

/-- 小标记端分层的双变量系数。 -/
def yMark (d a b u H : ℝ) (S T : Finset Poly) : ℝ :=
  |retain (normDeg d) u (coeff (normDeg d) a b) S| * sieve (normDeg d) H T

/-- 原始大标记的主控量恰为双变量求和。 -/
theorem majorX_split (d a b u : ℝ) :
    majorX (normDeg d) a b u = splitTest (xMark d a b u) := by
  funext X
  have hl (S : Finset Poly) (hs : S ⊆ X) :
      Large (normDeg d) u S ∧ Large (normDeg d) u (X \ S) ↔ Large (normDeg d) u X := by
    constructor
    · rintro ⟨h₁,h₂⟩ P hp
      by_cases h : P ∈ S
      · exact h₁ P h
      · exact h₂ P (mem_sdiff.mpr ⟨hp,h⟩)
    · exact fun h => ⟨fun P hp => h P (hs hp),fun P hp => h P (mem_sdiff.mp hp).1⟩
  by_cases hx : Large (normDeg d) u X
  · rw [majorX,retain_eq hx,unsigned,splitTest,mul_sum]
    refine sum_congr rfl fun S hs => ?_
    have he := mem_powerset.mp hs
    rw [xMark,ite_eq_left ((hl S he).mpr hx),sign_sdiff he,mul_left_comm (sign S),
      sign_sq,mul_one,mul_comm]
  · rw [majorX,retain,ite_eq_right hx,splitTest]
    exact (sum_eq_zero fun S hs => ite_eq_right (mt (hl S (mem_powerset.mp hs)).mp hx)).symm

/-- 原始小标记的主控量恰为双变量求和。 -/
theorem majorY_split (d a b u r : ℝ) :
    majorY (normDeg d) a b u r = splitTest (yMark d a b u (r/2)) :=
  funext (majorY_eq _ _ _ _ _)

/-- 两个归一化符号密度的乘积在展开后保留正确符号。 -/
theorem signed_product (z i j : ℕ) (c : ℝ) :
    (∑ A ∈ (monics i).filter (rough z), ∑ B ∈ (monics j).filter (rough z),
      c * (1-μ A*μ B)) / ((𝓺:ℝ)^i*(𝓺:ℝ)^j) =
      c * (R z i * R z j - signedR z i * signedR z j) := by
  unfold R density signedR
  simp only [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_mul]
  ring

/-- 非负扩展不要求互素性或无平方性。 -/
theorem parity_nonneg (A B : Poly) : 0 ≤ 1 - μ A * μ B := by
  refine sub_nonneg.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul]
  simpa using mul_le_mul (μ_le A) (μ_le B) (abs_nonneg _) zero_le_one

/-- 大标记端的分层上界。 -/
theorem paired_x {y i j z : ℕ} {d a b u : ℝ}
    (hd : 0 < d) (hb : b ≤ 1/2) (hz : z < u*d) :
    paired y i j (xMark d a b u) ≤
      lin a b (i/d) * (R z i * R z j - signedR z i * signedR z j) := by
  rw [← signed_product]
  have hn (A B : Poly) : 0 ≤ lin a b (i/d) * (1 - μ A * μ B) :=
    mul_nonneg (lin_nonneg hb _) (parity_nonneg A B)
  refine paired_le (F := fun A B => lin a b (i/d) * (1-μ A*μ B)) hn ?_
  intro A ha B hh
  unfold xMark
  split
  · rename_i hl
    have hr := And.intro (forced_rough hd hz ha hl.1) (forced_rough hd hz hh hl.2)
    rw [ite_eq_left hr,coeff_abs _ _ _ hb,mass_sample d ha,
      factors_sign (mem_modelSet.mp ha).2.2.2,factors_sign (mem_modelSet.mp hh).2.2.2,lin]
  · split
    · exact hn _ _
    · exact le_rfl

/-- 未标记余因子的平方均值。 -/
def squareAvg (y j : ℕ) (d H : ℝ) : ℝ :=
  avg y j (fun B => sieve (normDeg d) H (factors B))

/-- 平方均值非负。 -/
theorem squareAvg_nonneg (y j : ℕ) (d H : ℝ) : 0 ≤ squareAvg y j d H :=
  div_nonneg (sum_nonneg fun _ _ => sieve_nonneg _ _ _) (by positivity)

/-- 小标记端的分层上界。 -/
theorem paired_y {y i j z : ℕ} {d a b u H : ℝ}
    (hd : 0 < d) (hb : b ≤ 1/2) (hz : z < u*d) :
    paired y i j (yMark d a b u H) ≤
      lin a b (i/d) * R z i * squareAvg y j d H := by
  have hs : lin a b (i/d) * R z i = avg z i (fun _ => lin a b (i/d)) := by
    rw [avg,sum_const,nsmul_eq_mul,R,density]
    ring
  rw [hs,squareAvg]
  refine paired_product (fun _ => lin_nonneg hb _) (fun _ => sieve_nonneg _ _ _) ?_
  intro A ha B hh
  by_cases hl : Large (normDeg d) u (factors A)
  · have hr := And.intro (forced_rough hd hz ha hl) (mem_modelSet.mp hh).2.2.1
    rw [ite_eq_left hr,yMark,retain_eq hl,coeff_abs _ _ _ hb,mass_sample d ha,lin]
  · rw [yMark,retain,ite_eq_right hl,abs_zero,zero_mul]
    split
    · exact mul_nonneg (lin_nonneg hb _) (sieve_nonneg _ _ _)
    · exact le_rfl

end

end OddGoldbach.Pattern.Degree

end PatternCosts

section PatternReserve

/-!
# 所有矩形共用的次数余量

先选相对误差 δ，再取较小粗糙门槛 y，最后使总次数 n 充分大。
这里的全部条件都是显式的有限不等式。一旦满足这些条件，取整损失可吸收到
密度的相对误差，且所有未标记平方共用 n/8 这一长余因子尺度。
-/

namespace OddGoldbach.Pattern.Degree

open Finset

noncomputable section

/-- δ 和 y 相对于总次数的余量。 -/
structure Reserve (y n : ℕ) (δ : ℝ) : Prop where
  wide : Wide y ((n:ℝ)/8)
  min_y : 4 ≤ y
  pos : 0 < δ
  one : δ ≤ 1
  step : 1 ≤ δ*y
  length : 512*y ≤ δ*n

variable {y n i j z : ℕ} {δ d u t H : ℝ}

/-- 总次数非零。 -/
theorem Reserve.n_pos (h : Reserve y n δ) : 0 < n := by
  have hs := h.wide.D_pos
  exact_mod_cast (show (0:ℝ) < n by linarith)

/-- 实数域中的正性。 -/
theorem Reserve.pos_n (h : Reserve y n δ) : (0:ℝ) < n := by exact_mod_cast h.n_pos

/-- 实数域中的最小阈值。 -/
theorem Reserve.y_four (h : Reserve y n δ) : (4:ℝ) ≤ y := by exact_mod_cast h.min_y

/-- 粗糙度占比足够小。 -/
theorem Reserve.short (h : Reserve y n δ) : 512*y ≤ (n:ℝ) := by
  exact h.length.trans (mul_le_of_le_one_left h.pos_n.le h.one)

/-- 总次数的单步损失不超过 δ。 -/
theorem Reserve.mesh (h : Reserve y n δ) : 1/(n:ℝ) ≤ δ :=
  (div_le_iff₀ h.pos_n).mpr (by linarith [h.length,h.y_four])

/-- 平方平均可统一取实半径 nH 的向下整数部分。 -/
theorem Reserve.window (h : Reserve y n δ) (hp : 0 < H) (hh : H ≤ 1/8)
    (hj : (n:ℝ)/4 + 4*(n*H) ≤ j) :
    Window y j ⌊n*H⌋₊ ((n:ℝ)/8) (n*H) := by
  have hd := h.pos_n
  exact ⟨h.wide,h.min_y,mul_pos hd hp,by nlinarith,
    Nat.floor_le (by positivity),(Nat.lt_floor_add_one _).le,by linarith [h.short,h.y_four]⟩

/-- 在实际测试强制的阈值 u 以下取最大的整数，保持与连续阈值的相对误差。 -/
theorem Reserve.cut (h : Reserve y n δ) (hu : 2*y ≤ u*n) :
    ∃ z : ℕ, (z:ℝ) < u*n ∧ u*n ≤ (1+δ)*z ∧ err z ≤ δ := by
  let z := ⌈u*n⌉₊ - 1
  have ht : 0 < u*n := by linarith [h.y_four]
  have hn := Nat.ceil_pos.mpr ht
  have he : ⌈u*n⌉₊ = z+1 := by unfold z; omega
  have hz : (z:ℝ) < u*n := Nat.lt_ceil.mp (by omega)
  have hq := Nat.le_ceil (u*n)
  rw [he,Nat.cast_succ] at hq
  have hy : (y:ℝ) ≤ z := by linarith [h.y_four]
  have hs := h.step.trans (mul_le_mul_of_nonneg_left hy h.pos.le)
  refine ⟨z,hz,by linarith,?_⟩
  have hzy : err z ≤ err y := by
    unfold err
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by exact_mod_cast hy)) (by norm_num)
  refine hzy.trans (h.wide.err_D.trans ((div_le_iff₀ h.wide.D_pos).mpr ?_))
  exact h.step.trans (mul_le_mul_of_nonneg_left h.wide.cover h.pos.le)

/-- 密度常数为正。 -/
theorem density_pos (ht : 0 < t) (u : ℝ) : 0 < Grid.density t u :=
  lt_of_lt_of_le (by positivity : (0:ℝ) < 1/t) (le_max_left _ _)

/-- 固定阈值的粗糙密度估计，允许向下取整。 -/
theorem scaled_R (hd : 0 < d) (ht : 0 < t) (hu : 0 < u) (hδ : 0 < δ)
    (hi : t*d ≤ i) (hz : u*d ≤ (1+δ)*z) :
    d * R z i ≤ (1+δ)*Grid.density t u := by
  have hp : 0 < 1+δ := by positivity
  have hz' : u * (d/(1+δ)) ≤ z := by
    rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm (z:ℝ)]
    exact hz
  have hi' := mul_le_mul_of_nonneg_left
    (div_le_self hd.le (by linarith : 1 ≤ 1+δ)) ht.le
  have he := R_density (div_pos hd hp) ht hu (hi'.trans hi) hz'
  rw [div_mul_eq_mul_div,div_le_iff₀ hp,mul_comm _ (1+δ)] at he
  exact he

/-- Möbius 密度的正部分只有真素幂误差。 -/
theorem scaled_signed (hd : 0 < d) (ht : 0 < t) (u : ℝ) (hδ : 0 < δ)
    (hi : t*d ≤ i) (hz : err z ≤ δ) :
    d*signedR z i ≤ δ*Grid.density t u := by
  have hp := density_pos ht u
  have hi' : (0:ℝ) < i := (mul_pos ht hd).trans_le hi
  by_cases hs : 0 ≤ signedR z i
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) hδ.le)
    rw [← mul_div_assoc,mul_one,le_div_iff₀ ht,mul_comm _ t,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hi hs).trans
      ((signed_upper (by exact_mod_cast hi')).trans hz)
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hd.le (not_le.mp hs).le)
      (mul_nonneg hδ.le hp.le)

/-- 未标记平方满足几何余量时的缩放形式。 -/
theorem Reserve.square_fixed (h : Reserve y n δ) (hp : 0 < H) (hh : H ≤ 1/8)
    (hj : (n:ℝ)/4 + 4*(n*H) ≤ j) (hy : 5*y ≤ δ*(n*H)) :
    n * squareAvg y j n H ≤ (1+3*δ)/H := by
  have hw := h.window hp hh hj
  have h₁ := (div_le_iff₀ hw.L_pos).mpr hy
  have h₂ := (div_le_iff₀ hw.wide.D_pos).mpr
    (show (64:ℝ)*y ≤ δ*(n/8) by linarith only [h.length])
  have he := (hw.sieve h.pos_n hp)
  have ht : (1+5*y/((n:ℝ)*H))*(1+64*y/((n:ℝ)/8)) ≤ 1+3*δ := by
    have ha := h.pos
    refine (mul_le_mul (add_le_add_right h₁ 1) (add_le_add_right h₂ 1)
      (by positivity) (by positivity)).trans ?_
    nlinarith [h.one]
  have hd := h.pos_n
  refine (mul_le_mul_of_nonneg_left (he.trans
    (div_le_div_of_nonneg_right ht hw.L_pos.le)) hd.le).trans_eq ?_
  field_simp

/-- 三次差分的细尺度上只要求半径不小于粗糙度的四分之一。 -/
theorem Reserve.square_dynamic (h : Reserve y n δ) (hp : 0 < H) (hh : H ≤ 1/8)
    (hj : (n:ℝ)/4 + 4*(n*H) ≤ j) (hy : (y:ℝ) ≤ 4*(n*H)) :
    n * squareAvg y j n H ≤ 42/H := by
  have hw := h.window hp hh hj
  have he := hw.sieve h.pos_n hp
  have h₁ := (div_le_iff₀ hw.L_pos).mpr (show (5:ℝ)*y ≤ 20*(n*H) by linarith)
  have h₂ := (div_le_iff₀ hw.wide.D_pos).mpr
    (show (64:ℝ)*y ≤ 1*(n/8) by linarith only [h.short])
  have ht : (1+5*y/((n:ℝ)*H))*(1+64*y/((n:ℝ)/8)) ≤ 42 := by
    refine (mul_le_mul (add_le_add_right h₁ 1) (add_le_add_right h₂ 1)
      (by positivity) (by norm_num)).trans_eq ?_
    norm_num
  have hd := h.pos_n
  refine (mul_le_mul_of_nonneg_left (he.trans
    (div_le_div_of_nonneg_right ht hw.L_pos.le)) hd.le).trans_eq ?_
  field_simp

end

end OddGoldbach.Pattern.Degree

end PatternReserve

section PatternScale

/-!
# 单端点模型的固定矩形预算

每个正密度允许一个 1+δ 的相对损失。大标记端当两个带符号密度异号时，
正的那个只有真素幂产生的贡献。连同标记区间求和的一步误差，大标记端共用
四个 1+δ 因子，小标记端共用五个。
-/

namespace OddGoldbach.Pattern.Degree

open Finset

noncomputable section

variable {a b d u H δ : ℝ} {y n i j z : ℕ}

/-- 两个符号相反时，只需使用正方向的精细界。 -/
theorem parity_price {x y p q A B δ : ℝ} (hδ : 0 < δ) (ha : 0 < A) (hb : 0 < B)
    (hx : x ≤ (1+δ)*A) (hy : y ≤ (1+δ)*B) (hp : |p| ≤ x) (hq : |q| ≤ y)
    (h₁ : p ≤ δ*A) (h₂ : q ≤ δ*B) :
    x*y - p*q ≤ (1+δ)^3 * A * B := by
  have hxy := mul_le_mul hx hy ((abs_nonneg _).trans hq) (by positivity)
  have hep : -(p*q) ≤ δ*(1+δ)*A*B := by
    rcases le_total 0 p with h|h
    · rw [← mul_neg]
      exact (mul_le_mul_of_nonneg_left ((neg_le.mpr (abs_le.mp hq).1).trans hy) h).trans
        ((mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (1+δ)*B)).trans_eq (by ring))
    rcases le_total 0 q with k|k
    · rw [← neg_mul]
      exact (mul_le_mul_of_nonneg_right ((neg_le.mpr (abs_le.mp hp).1).trans hx) k).trans
        ((mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (1+δ)*A)).trans_eq (by ring))
    exact le_trans (neg_nonpos.mpr (mul_nonneg_of_nonpos_of_nonpos h k)) (by positivity)
  calc
    _ ≤ (1+δ)*A*((1+δ)*B)+δ*(1+δ)*A*B := by linarith only [hxy,hep]
    _ ≤ _ := by
      have ht : 0 ≤ δ^2*(1+δ)*A*B := by positivity
      linarith only [ht]

/-- 允许区间端点恰为半质量，覆盖最后的窄条带。 -/
theorem costX_raw (hd : 0 < d) (ha : 0 < a) (hb : b ≤ 1/2)
    (hu : 0 < u) (hδ : 0 < δ) (hs : (z:ℝ) < u*d) (hz : u*d ≤ (1+δ)*z)
    (he : err z ≤ δ) (hj : (j:ℝ) = d-i) :
    d^2 * paired y i j (xMark d a b u) ≤
      lin a b (i/d) * ((1+δ)^3 * Grid.density a u * Grid.density (1-b) u) := by
  refine (mul_le_mul_of_nonneg_left (paired_x hd hb hs) (sq_nonneg d)).trans ?_
  rw [mul_left_comm]
  by_cases h : (i:ℝ)/d ∈ Set.Ico a b
  · have ht : 0 < 1-b := by linarith
    have hi := (le_div_iff₀ hd).mp h.1
    have hj' : (1-b)*d ≤ j := by linarith only [(div_lt_iff₀ hd).mp h.2,hj]
    have hx (k : ℕ) : |d * signedR z k| ≤ d * R z k := by
      rw [abs_mul,abs_of_pos hd]
      exact mul_le_mul_of_nonneg_left (signedR_le _ _) hd.le
    apply mul_le_mul_of_nonneg_left _ (lin_nonneg hb _)
    refine le_trans (le_of_eq ?_) (parity_price hδ (density_pos ha u) (density_pos ht u)
      (scaled_R hd ha hu hδ hi hz) (scaled_R hd ht hu hδ hj' hz) (hx i) (hx j)
      (scaled_signed hd ha u hδ hi he) (scaled_signed hd ht u hδ hj' he))
    ring
  · rw [lin,Set.indicator_of_notMem h,zero_mul,zero_mul]

/-- 小标记端先约束标记次数，再把剩余次数送入平方窗口。 -/
theorem Reserve.costY_raw (h : Reserve y n δ) (hi : i ≤ n) (ha : 0 < a) (hb : b ≤ 1/2)
    (hu : 0 < u) (hs : (z:ℝ) < u*n) (hz : u*n ≤ (1+δ)*z)
    (hp : 0 < H) (hh : H ≤ 1/8) (hr : b+4*H ≤ 3/4) (hy : 5*y ≤ δ*(n*H)) :
    (n:ℝ)^2 * paired y i (n-i) (yMark n a b u H) ≤
      lin a b (i/n) * ((1+δ)^4 * Grid.density a u / H) := by
  have hd := h.pos_n
  refine (mul_le_mul_of_nonneg_left (paired_y hd hb hs) (sq_nonneg (n:ℝ))).trans ?_
  rw [mul_assoc (lin _ _ _),mul_left_comm]
  by_cases ht : (i:ℝ)/n ∈ Set.Ico a b
  · have hi' := (le_div_iff₀ hd).mp ht.1
    have hj : (n:ℝ)/4 + 4*(n*H) ≤ ((n-i:ℕ):ℝ) := by
      rw [Nat.cast_sub hi]
      linarith only [(div_lt_iff₀ hd).mp ht.2,mul_le_mul_of_nonneg_right hr hd.le]
    have hd' := density_pos ha u
    have hδ := h.pos
    have he := mul_le_mul (scaled_R hd ha hu hδ hi' hz) (h.square_fixed hp hh hj hy)
      (mul_nonneg hd.le (squareAvg_nonneg _ _ _ _)) (by positivity)
    apply mul_le_mul_of_nonneg_left _ (lin_nonneg hb _)
    refine le_trans (le_of_eq ?_) (he.trans ?_)
    · ring
    · field_simp
      nlinarith [sq_nonneg δ,show 0 ≤ δ^3 by positivity]
  · rw [lin,Set.indicator_of_notMem ht,zero_mul,zero_mul]

/-- 把区间取整损失吸收到一个 1+δ 因子。 -/
theorem lin_relative (h : Reserve y n δ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1/2)
    (hmesh : 1/(n:ℝ) ≤ δ * Grid.J a b) {f : Finset Poly → Finset Poly → ℝ}
    {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ i ≤ n, (n:ℝ)^2 * paired y i (n-i) f ≤ lin a b (i/n) * C) :
    model y n (splitTest f) ≤ (1+δ)*Grid.J a b*C := by
  apply (model_lin_le h.n_pos ha.le hab.le hb hc he).trans
  exact mul_le_mul_of_nonneg_right (by linarith only [hmesh]) hc

/-- 大标记端完整的单端点上界。 -/
theorem Reserve.majorX_bound (h : Reserve y n δ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1/2)
    (hu : 0 < u) (hcut : 2*y ≤ u*n) (hmesh : 1/(n:ℝ) ≤ δ * Grid.J a b) :
    model y n (majorX (normDeg n) a b u) ≤ (1+δ)^4 * priceX a b u := by
  obtain ⟨z,hs,hz,he⟩ := h.cut hcut
  have hd := density_pos ha u
  have ht := density_pos (show 0 < 1-b by linarith) u
  have hδ := h.pos
  rw [majorX_split]
  refine (lin_relative h ha hab hb hmesh
    (C := (1+δ)^3 * Grid.density a u * Grid.density (1-b) u)
    (by positivity) (fun i hi => costX_raw h.pos_n ha hb hu hδ hs hz he (Nat.cast_sub hi))).trans_eq ?_
  unfold priceX
  ring

/-- 小标记端完整的单端点上界。 -/
theorem Reserve.majorY_bound (h : Reserve y n δ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1/2)
    (hu : 0 < u) (hcut : 2*y ≤ u*n) (hmesh : 1/(n:ℝ) ≤ δ * Grid.J a b)
    {r : ℝ} (hp : 0 < r) (hh : r/2 ≤ 1/8) (hr : b+4*(r/2) ≤ 3/4)
    (hy : 5*y ≤ δ*(n*(r/2))) :
    model y n (majorY (normDeg n) a b u r) ≤ (1+δ)^5 * priceY a b u r := by
  obtain ⟨z,hs,hz,_⟩ := h.cut hcut
  have hd := density_pos ha u
  have hδ := h.pos
  rw [majorY_split]
  refine (lin_relative h ha hab hb hmesh
    (C := (1+δ)^4 * Grid.density a u / (r/2)) (by positivity)
    (fun _ hi => h.costY_raw hi ha hb hu hs hz (half_pos hp) hh hr hy)).trans_eq ?_
  unfold priceY
  ring

end

end OddGoldbach.Pattern.Degree

end PatternScale

section PatternParameters

/-!
# 最终模型参数

各固定网格按 δ=10⁻⁸ 分配相对误差。粗糙度 y 可以是总次数 n 除以一个充分大
的固定整数再向下取整。要求的十六次方界只作用在随 y 几何衰减的真素幂尾和上。
-/

namespace OddGoldbach.Pattern.Degree

open Finset

noncomputable section

/-- 固定网格上的统一相对误差。 -/
def tolerance : ℝ := 1/100000000

/-- 比较模型的显式有限假设。 -/
structure Ready (y n : ℕ) : Prop where
  y_min : (10:ℝ)^20 ≤ y
  span : (10:ℝ)^24*y ≤ n
  tail : err y ≤ 1/(n:ℝ)^16

variable {y n i j : ℕ} {t : ℝ}

/-- y 至少为十。 -/
theorem Ready.ten (h : Ready y n) : (10:ℝ) ≤ y := by linarith [h.y_min]

/-- 两个次数都超过粗糙门槛。 -/
theorem Ready.lt (h : Ready y n) : y < n := by
  exact_mod_cast (show (y:ℝ) < n by linarith [h.span,h.ten])

/-- 正粗糙度。 -/
theorem Ready.y_pos (h : Ready y n) : 0 < y := by
  exact_mod_cast (show (0:ℝ) < y by linarith [h.ten])

/-- 总次数非零。 -/
theorem Ready.n_pos (h : Ready y n) : 0 < n := h.y_pos.trans h.lt

/-- 固定矩形与变尺度平方均可使用上述公共余量。 -/
theorem Ready.reserve (h : Ready y n) : Reserve y n tolerance := by
  have hn : 1 ≤ (n:ℝ) := by linarith [h.span,h.ten]
  have hx : (n:ℝ)^2 ≤ (n:ℝ)^16 := pow_le_pow_right₀ hn (by decide)
  have hs : (n:ℝ)/8 > 0 := by linarith
  refine ⟨⟨h.y_pos,by linarith [h.span,h.ten],
    h.tail.trans (one_div_le_one_div_of_le (by positivity) ?_)⟩,
    by exact_mod_cast (show (4:ℝ) ≤ y by linarith [h.ten]),by norm_num [tolerance],
    by norm_num [tolerance],?_,?_⟩
  · nlinarith only [hx,sq_nonneg (n:ℝ)]
  · unfold tolerance
    linarith [h.y_min]
  · unfold tolerance
    linarith [h.span,h.ten]

/-- 所有网格中的正量不小于分母的倒数，因而足以吸收固定门槛损失。 -/
theorem Ready.cut (h : Ready y n) (ht : Grid.q 1 ≤ t) : 2*y ≤ t*n := by
  have he := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) n)
  norm_num [Grid.q,Grid.D] at he
  linarith [h.span,h.ten]

/-- 未标记平方的相对误差也小于固定容许值。 -/
theorem Ready.radius (h : Ready y n) (ht : Grid.q 1 ≤ t) :
    5*y ≤ tolerance*(n*(t/2)) := by
  have he := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) n)
  norm_num [Grid.q,Grid.D] at he
  unfold tolerance
  linarith [h.span,h.ten]

/-- 一次权的积分至少为区间长度平方的一半。 -/
theorem Ready.mesh (h : Ready y n) {a b : ℝ} (hb : b ≤ 1/2)
    (ht : Grid.q 1 ≤ b-a) : 1/(n:ℝ) ≤ tolerance * Grid.J a b := by
  have hd := Grid.q_pos (show 0 < 1 by decide)
  have hs : Grid.q 1 ^ 2 / 2 ≤ Grid.J a b := by
    rw [Grid.J,sq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul ht (by linarith) hd.le (hd.trans_le ht).le) (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by norm_num [tolerance]))
  rw [div_le_iff₀ h.reserve.pos_n]
  norm_num [Grid.q,Grid.D,tolerance]
  linarith [h.span,h.y_min]

/-- 严格递增的两个网格点至少相差一个单位。 -/
theorem grid_gap {i j : ℕ} (h : i < j) : Grid.q 1 ≤ Grid.q j - Grid.q i := by
  rw [le_sub_iff_add_le',← Grid.q_add]
  exact Grid.q_le (by omega)

/-- 大标记端无符号主控量非负。 -/
theorem model_majorX_nonneg (y n : ℕ) (a b u : ℝ) :
    0 ≤ model y n (majorX (normDeg n) a b u) :=
  (abs_nonneg _).trans (model_abs (fun _ _ => active_abs _ _ _ _ _))

/-- 小标记端无符号主控量非负。 -/
theorem model_majorY_nonneg (y n : ℕ) (a b u r : ℝ) :
    0 ≤ model y n (majorY (normDeg n) a b u r) :=
  (abs_nonneg _).trans (model_abs (fun _ _ => smoothed_abs _ _ _ _ _ _))

/-- 窄条带只需一个端点的正估计。 -/
theorem Ready.strip (h : Ready y n) :
    model y n (stripMajor (normDeg n)) ≤ 32*Grid.η^2 := by
  have hc : Grid.q 1 ≤ 119/1000 := by norm_num [Grid.q,Grid.D]
  have he : Grid.q 1 ≤ 1/2-start := by norm_num [Grid.q,Grid.D,start,Grid.η]
  refine (h.reserve.majorX_bound (show 0 < start by norm_num [start,Grid.η])
    (b := 1/2) (by norm_num [start,Grid.η]) le_rfl (by norm_num : (0:ℝ) < 119/1000)
    (h.cut hc) (h.mesh le_rfl he)).trans ?_
  norm_num [tolerance,priceX,start,Grid.η,Grid.J,Grid.density,max_def]

end

end OddGoldbach.Pattern.Degree

end PatternParameters

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternBad in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternDecay

/-!
# 半次数以上的 Möbius 余项

长余因子的带符号密度等于光滑密度的一阶差分。每次使用光滑递推只需
后退 y 步，且获得至多 8y/n 的因子。十次迭代可抵消八种颜色的标记质量。
-/

namespace OddGoldbach.Pattern.Degree

open Finset

noncomputable section

variable {y n j k : ℕ}

/-- 每次后退一步的损失因子。 -/
def ratio (y n : ℕ) : ℝ := 8*y/(n:ℝ)

/-- 损失因子非负。 -/
theorem ratio_nonneg (y n : ℕ) : 0 ≤ ratio y n := by
  unfold ratio
  positivity

/-- 十六次幂以内，真素幂尾和均可被损失因子的对应幂吸收。 -/
theorem Ready.tail_power (h : Ready y n) (hk : k ≤ 16) :
    err y ≤ ratio y n ^ k := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h.n_pos
  have hd := h.reserve.pos_n
  refine h.tail.trans ((one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ hn hk)).trans ?_)
  rw [← one_pow k (M := ℝ),← div_pow]
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (by linarith [h.ten]) hd.le) _

/-- 一步光滑递推只涉及最后 y 个次数和真素幂尾和。 -/
theorem smooth_step {B : ℝ} (hj : y ≤ j)
    (hB : ∀ i, j-y ≤ i → i < j → S y i ≤ B) :
    (j:ℝ) * S y j ≤ y*B + err y := by
  rw [S_main]
  refine add_le_add ?_ (E_bound y j (smooth y)).2
  have hs := sum_range_add (S y) (j-y) y
  rw [Nat.sub_add_cancel hj] at hs
  rw [hs,add_sub_cancel_left]
  exact (sum_le_sum (s := range y) (fun i hi => hB _ (Nat.le_add_right (j-y) i)
    (by rw [mem_range] at hi; omega))).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

/-- 在远离原点的区间上，重复迭代光滑递推。 -/
theorem Ready.smooth_power (h : Ready y n) (hk : k ≤ 10)
    (hj : (n:ℝ)/4 + k*y ≤ j) : S y j ≤ ratio y n ^ k := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero]
    exact (density_bounds _ _).2
  | succ k ih =>
    have hd := h.reserve.pos_n
    rw [Nat.cast_succ,add_mul,one_mul] at hj
    have hky : 0 ≤ (k:ℝ)*y := by positivity
    have hy : y ≤ j := by exact_mod_cast (show (y:ℝ) ≤ j by linarith)
    have hu := smooth_step (B := ratio y n ^ k) hy (fun i hi _ => by
      have hi' : ((j-y:ℕ):ℝ) ≤ i := by exact_mod_cast hi
      rw [Nat.cast_sub hy] at hi'
      exact ih (by omega) (by linarith))
    have hp : 0 ≤ ratio y n ^ k := pow_nonneg (ratio_nonneg _ _) _
    have he : err y ≤ y * ratio y n ^ k :=
      (h.tail_power (by omega : k ≤ 16)).trans
        (le_mul_of_one_le_left hp (by linarith [h.ten]))
    have hw : 2*(y:ℝ) ≤ j*ratio y n := by
      rw [ratio,← mul_div_assoc,le_div_iff₀ hd]
      have hm := mul_le_mul_of_nonneg_right (show (n:ℝ)/4 ≤ j by linarith)
        (Nat.cast_nonneg (α := ℝ) y)
      linarith only [hm]
    apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ) by linarith)
    rw [pow_succ',← mul_assoc]
    linarith only [hu,he,mul_le_mul_of_nonneg_right hw hp]

/-- 带符号系数在半次数以上有十次方节省，且保留 1/n 的自然尺度。 -/
theorem Ready.signed_long (h : Ready y n) (hj : (n:ℝ)/2 ≤ j) :
    n * |signedR y j| ≤ 4*ratio y n^10 := by
  have hd := h.reserve.pos_n
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (show j ≠ 0 by exact (Nat.ne_of_gt (by exact_mod_cast
      (show (0:ℝ) < j by linarith))))
  rw [Nat.cast_succ] at hj
  have hy : y ≤ i := by exact_mod_cast (show (y:ℝ) ≤ i by linarith [h.span,h.ten])
  have he := h.smooth_power (j := i-y) (le_refl 10) (by
    rw [Nat.cast_sub hy,Nat.cast_ofNat]
    linarith [h.span,h.ten])
  have hs := signed_abs hy
  linarith only [he,hs,h.tail_power (by decide : 10 ≤ 16),
    mul_le_mul_of_nonneg_right hj (abs_nonneg (signedR y (i+1)))]

/-- 互素条件的粗界也可吸收到十次幂。 -/
theorem Ready.gcd_tail (h : Ready y n) :
    (n:ℝ)^2 * (1/3)^y ≤ ratio y n^10 := by
  have hd := h.reserve.pos_n
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h.n_pos
  have he : (1/3:ℝ)^y ≤ err y := by
    refine (pow_le_pow_left₀ (by norm_num) (by norm_num : (1/3:ℝ) ≤ 2/3) y).trans ?_
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  refine (mul_le_mul_of_nonneg_left (he.trans h.tail) (sq_nonneg _)).trans ?_
  calc
    _ = 1/(n:ℝ)^14 := by field_simp
    _ ≤ 1/(n:ℝ)^10 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hn (by decide))
    _ ≤ _ := by
      rw [← one_pow 10 (M := ℝ),← div_pow]
      exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (by linarith [h.ten]) hd.le) _

/-- 粗糙比值足够小时，八次方标记质量与十次方余项相乘后的数值预算。 -/
theorem Ready.signed_price (h : Ready y n) :
    5 * ratio y n^10 * (1 + n/(y:ℝ))^8 ≤ 1/(10:ℝ)^26 := by
  have hd := h.reserve.pos_n
  have hy : (0:ℝ) < y := by exact_mod_cast h.y_pos
  have hs : 1 + n/(y:ℝ) ≤ 2*n/y := by
    field_simp
    linarith [show (y:ℝ) ≤ n by exact_mod_cast h.lt.le]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 8)
    (by positivity : 0 ≤ 5*ratio y n^10)).trans ?_
  have hr : (y:ℝ)/n ≤ 1/(10:ℝ)^24 := by
    field_simp
    linarith only [h.span]
  calc
    _ = (5*8^10*2^8) * ((y:ℝ)/n)^2 := by unfold ratio; field_simp
    _ ≤ (5*8^10*2^8) * (1/(10:ℝ)^24)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2) (by norm_num)
    _ ≤ _ := by norm_num

end

end OddGoldbach.Pattern.Degree

end PatternDecay

section PatternAvoid

/-!
# 余因子与标记的互素限制

固定标记多项式 A。去掉互素限制只会增加含有某个 P∣A 的余因子，绝对值代价
由并集界控制。粗糙性使每个此类 P 的代价不超过 3⁻ʸ。无平方限制则可直接
用 Möbius 系数自动消去。因此余因子项在完整模型上保留十次幂节省。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

noncomputable section

variable {A P : Poly} {y n i j : ℕ}

/-- 固定一个标记多项式后，排除与它有公共素因子的余因子。 -/
def avoid (y j : ℕ) (A : Poly) : ℝ :=
  (∑ B ∈ (modelSet y j).filter (fun B => Disjoint (factors A) (factors B)), μ B) / (𝓺:ℝ)^j

/-- 一个无平方多项式的因子个数不超过次数。 -/
theorem factors_le {A : Poly} (ha : A ∈ modelSet y i) :
    (factors A).card ≤ i := by
  have hm := (mem_modelSet.mp ha).1
  have hs : Large (normDeg 1) 1 (factors A) := by
    intro P hp
    obtain ⟨hp,hi,_⟩ := (mem_factors hm.ne_zero).mp hp
    rw [normDeg,div_one]
    exact_mod_cast prime_deg_pos hp hi
  have he := mass_lower hs (Subset.refl _)
  rw [mass_sample 1 ha,mul_one,div_one] at he
  exact_mod_cast he

/-- 固定的素因子在余因子中的出现频率。 -/
theorem common_rate (ha : A ∈ modelSet y i) (hp : P ∈ factors A) (j : ℕ) :
    ((((monics j).filter (rough y)).filter (fun B => P ∣ B)).card:ℝ) / (𝓺:ℝ)^j ≤ (1/(𝓺:ℝ))^y := by
  obtain ⟨hm,_,hr,_⟩ := mem_modelSet.mp ha
  obtain ⟨hp',_,hpa⟩ := (mem_factors hm.ne_zero).mp hp
  have hs := (rough_iff hm y).mp hr P (Multiset.mem_toFinset.mp hp)
  by_cases he : P.natDegree ≤ j
  · have hq := (mem_roughBox.mp (divisor_box (mem_filter.mp ha).1 hp' hpa)).2.2
    have hu : P ∈ (monics P.natDegree).filter (rough y) :=
      mem_filter.mpr ⟨mem_monics.mpr ⟨hp',rfl⟩,hq⟩
    rw [multiple_count (A := rough y) (y := y)
      (fun D G hd => by simp only [rough_mult,hd,true_and]) he hu]
    have hc := (card_le_card (filter_subset (rough y) (monics (j-P.natDegree)))).trans_eq
      (card_monics _)
    calc
      _ ≤ (𝓺:ℝ)^(j-P.natDegree) / (𝓺:ℝ)^j :=
        div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = (1/𝓺:ℝ)^P.natDegree := by
        rw [div_pow,one_pow,div_eq_div_iff (by positivity) (by positivity),one_mul,
          ← pow_add,Nat.sub_add_cancel he]
      _ ≤ _ := pow_le_pow_of_le_one (by positivity) (one_div_le_one_div_of_le (by norm_num) order_ge_real |>.trans (by norm_num)) hs.le
  · have hx : ((monics j).filter (rough y)).filter (fun B => P ∣ B) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B hb
      obtain ⟨hb,hd⟩ := mem_filter.mp hb
      obtain ⟨hB,heB⟩ := mem_monics.mp (mem_filter.mp hb).1
      exact he ((natDegree_le_of_dvd hd hB.ne_zero).trans_eq heB)
    rw [hx,card_empty,Nat.cast_zero,zero_div]
    positivity

/-- 并集上界，无需对不同素因子作独立性假设。 -/
theorem overlap_rate (ha : A ∈ modelSet y i) (j : ℕ) :
    (((modelSet y j).filter (fun B => ¬Disjoint (factors A) (factors B))).card:ℝ) / (𝓺:ℝ)^j ≤
      i * (1/(𝓺:ℝ))^y := by
  let bad (P : Poly) := ((monics j).filter (rough y)).filter (fun B => P ∣ B)
  have hs : (modelSet y j).filter (fun B => ¬Disjoint (factors A) (factors B)) ⊆
      (factors A).biUnion bad := by
    intro B hb
    obtain ⟨hb,hd⟩ := mem_filter.mp hb
    obtain ⟨P,hP,hPB⟩ := Finset.not_disjoint_iff.mp hd
    exact mem_biUnion.mpr ⟨P,hP,mem_filter.mpr ⟨(mem_filter.mp hb).1,
      ((mem_factors (mem_modelSet.mp hb).1.ne_zero).mp hPB).2.2⟩⟩
  have hc := (card_le_card hs).trans (card_biUnion_le)
  refine le_trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr hc) (by positivity : (0:ℝ) ≤ (𝓺:ℝ)^j)) ?_
  rw [Nat.cast_sum,sum_div]
  refine (sum_le_sum fun P hp => common_rate ha hp j).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast factors_le ha) (by positivity)

/-- 带符号密度在无平方模型上恰好等于原粗糙和。 -/
theorem signedR_model (y j : ℕ) : signedR y j = (∑ B ∈ modelSet y j, μ B) / (𝓺:ℝ)^j := by
  unfold signedR
  congr 1
  symm
  refine sum_subset (filter_subset _ _) fun B hb hn => ?_
  have he : ¬(normalizedFactors B).Nodup := fun h => hn (mem_filter.mpr ⟨hb,h⟩)
  exact ite_eq_right he

/-- 去掉互素限制的带符号误差。 -/
theorem avoid_error (ha : A ∈ modelSet y i) (j : ℕ) :
    |signedR y j - avoid y j A| ≤ i * (1/3)^y := by
  let p (B : Poly) := Disjoint (factors A) (factors B)
  rw [signedR_model,avoid,← sub_div,
    ← sum_filter_add_sum_filter_not (modelSet y j) p μ,add_sub_cancel_left,abs_div,
    abs_of_pos (by positivity : (0:ℝ) < (𝓺:ℝ)^j)]
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) ((overlap_rate ha j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) order_ge_real) _) (by positivity)))
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun B _ => μ_le B).trans_eq
    (by rw [sum_const,nsmul_eq_mul,mul_one]))

/-- 在长余因子估计中吸收全部公共素因子。 -/
theorem Ready.avoid_long (h : Ready y n) (ha : A ∈ modelSet y i) (hi : i ≤ n)
    (hj : (n:ℝ)/2 ≤ j) : n * |avoid y j A| ≤ 5*ratio y n^10 := by
  have hd := h.reserve.pos_n
  have he : |avoid y j A| ≤ |signedR y j| + i*(1/3)^y := by
    have hs := abs_sub (signedR y j) (signedR y j - avoid y j A)
    rw [sub_sub_cancel] at hs
    exact hs.trans (add_le_add_right (avoid_error ha j) _)
  have hi' : (i:ℝ)*(1/3)^y ≤ n*(1/3)^y :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left (he.trans (add_le_add_right hi' _)) hd.le,
    h.signed_long hj,h.gcd_tail]

end

end OddGoldbach.Pattern.Degree

end PatternAvoid

section PatternSieveTail

/-!
# 模数单位因子和奇异乘积的误差

均匀估计两个方向。降低奇异截断会移去非整除素点的亏损，也会移去目标的
大素因子的增益。前者按次数分层，后者至多有 n 个。对标记 E 的单位数，
无平方条件把精确公式化为同一个有限乘积下界。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

variable {E P F : Poly} {n y e : ℕ}

/-- 每次使用大素点并集估计付出的单点代价。 -/
def tail (y : ℕ) : ℝ := 1/(𝓺:ℝ)^y

/-- 单点代价严格为正。 -/
theorem tail_pos (y : ℕ) : 0 < tail y := by unfold tail; positivity

/-- 次数越大，代价越小。 -/
theorem tail_le {i j : ℕ} (h : i ≤ j) : tail j ≤ tail i :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ order_gt_one_real.le h)

/-- 对概率的补事件取乘积，只使用一次并集界。 -/
theorem product_complement {α : Type*} (T : Finset α) (p : α → ℝ)
    (h : ∀ P ∈ T, 0 ≤ p P ∧ p P ≤ 1) :
    1 - ∑ P ∈ T, p P ≤ ∏ P ∈ T, (1-p P) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert P T hp ih =>
    have ha := h P (mem_insert_self _ _)
    have hb := fun Q hq => h Q (mem_insert_of_mem hq)
    rw [sum_insert hp,prod_insert hp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hb) (sub_nonneg.mpr ha.2))
    linarith only [mul_nonneg ha.1 (sum_nonneg (s := T) fun Q hq => (hb Q hq).1)]

/-- 粗糙标记的单位比例损失。 -/
theorem phi_lower (hE : E ∈ modelSet y e) :
    1 - e*tail y ≤ (phi E:ℝ)/(𝓺:ℝ)^e := by
  obtain ⟨hm,hd,hr,hc⟩ := mem_modelSet.mp hE
  have hf : primeFamily (factors E) := by
    intro P hp
    obtain ⟨hp,hi,_⟩ := (mem_factors hm.ne_zero).mp hp
    exact ⟨hp,hi⟩
  have ht (P : Poly) (hp : P ∈ factors E) : normRecip P ≤ tail y :=
    tail_le ((rough_iff hm y).mp hr P (Multiset.mem_toFinset.mp hp)).le
  have hs : ∑ P ∈ factors E, normRecip P ≤ e*tail y := by
    refine (sum_le_sum ht).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast factors_le hE) (tail_pos _).le
  have hz : ∀ P ∈ factors E, 0 ≤ normRecip P ∧ normRecip P ≤ 1 := fun P hp =>
    ⟨(recip_pos _).le,(sub_pos.mp (one_minus_recip_pos (prime_deg_pos (hf P hp).1 (hf P hp).2))).le⟩
  refine (sub_le_sub_left hs _).trans ((product_complement _ _ hz).trans_eq ?_)
  have he : ∏ P ∈ factors E, P = E := by
    simpa only [prod_val,id_eq] using factors_prod hm hc
  have hp := phi_family_real (factors E) hf
  rw [he] at hp
  have hd' := natDegree_prod_of_monic (factors E) (fun P => P) (fun P h => (hf P h).1)
  rw [he,hd] at hd'
  rw [hp,hd',← prod_pow_eq_pow_sum,← prod_div_distrib]
  exact prod_congr rfl fun _ _ => by rw [normRecip,sub_div,div_self (by positivity)]

/-- 正比例的倒数损失由原来的两倍控制。 -/
theorem phi_quotient (hE : E ∈ modelSet y e) (ht : e*tail y ≤ 1/2) :
    1 ≤ (𝓺:ℝ)^e / phi E ∧ (𝓺:ℝ)^e / phi E ≤ 1+2*e*tail y := by
  obtain ⟨hm,he,_⟩ := mem_modelSet.mp hE
  have hp : 0 < (phi E:ℝ) := by exact_mod_cast phi_pos hm
  refine ⟨(one_le_div hp).mpr ?_,?_⟩
  · exact_mod_cast (phi_le hm).trans_eq (by rw [he])
  have hs := phi_lower hE
  have hq : 1 ≤ (1+2*e*tail y)*(1-e*tail y) := by
    linarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) e) (tail_pos y).le)
      (sub_nonneg.mpr ht)]
  have hr := hq.trans (mul_le_mul_of_nonneg_left hs
    (by have := tail_pos y; positivity : 0 ≤ 1+2*e*tail y))
  rw [← mul_div_assoc,one_le_div (by positivity)] at hr
  exact (div_le_iff₀ hp).mpr hr

/-- 所有被删去的非整除素点亏损，按完整次数层计算。 -/
theorem loss_remainder (y n : ℕ) :
    ∑ P ∈ primeSet n \ primeSet y, loss P ≤ ((n:ℝ)+1)*(9/4)*tail y := by
  let T := primeSet n \ primeSet y
  have hm (P : Poly) (hp : P ∈ T) : P.natDegree ∈ range (n+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (extra_primes hp).2.2.2)
  rw [← sum_fiberwise_of_maps_to (g := fun P : Poly => P.natDegree) hm]
  have hb (i : ℕ) :
      ∑ P ∈ T.filter (fun P => P.natDegree = i), loss P ≤ (9/4)*tail y := by
    have ht (P : Poly) (hp : P ∈ T.filter (fun P => P.natDegree = i)) :
        P.Monic ∧ P.natDegree = i :=
      ⟨(extra_primes (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
    by_cases hi : y ≤ i
    · rw [sum_congr rfl (g := fun _ => (9/4:ℝ)/((𝓺:ℝ)^i)^2)
        (fun P hp => by rw [loss,(ht P hp).2]),sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (layer_card ht) (by positivity)).trans
        (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (tail_le hi) (by norm_num)))
      unfold tail
      field_simp
    · rw [sum_eq_zero]
      · exact mul_nonneg (by norm_num) (tail_pos _).le
      · intro P hp
        exact (hi ((extra_primes (mem_filter.mp hp).1).2.2.1.le.trans_eq (ht P hp).2)).elim
  exact (sum_le_sum (fun i _ => hb i)).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,mul_assoc])

end

end OddGoldbach.Pattern.Degree

end PatternSieveTail

section PatternTailBounds

/-!
# 两次截断之间的奇异主项比较

所有符号均用同一完整目标 F。非整除素点只会降低乘积，整除素点只会提高乘积。
对后二者改取倒数求并集上界，就不需要对整个奇异乘积寻找绝对上界。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

variable {F E : Poly} {n y e : ℕ}

/-- 局部因子的倒数在整除素点上恰是 1 减范数倒数，在其余素点上至少为一。 -/
theorem reciprocal_adjusted (F P : Poly) (hp : 0 < P.natDegree) :
    1 - (if P ∣ F then normRecip P else 0) ≤ (adjustedWeight F P)⁻¹ := by
  by_cases hd : P ∣ F
  · rw [ite_eq_left hd,adjustedWeight_eq F P hp,ite_eq_left hd,normRecip]
    have ht := prime_norm hp
    have hn : (0:ℝ) < (𝓺:ℝ)^P.natDegree-1 := by linarith
    have hs : (0:ℝ) < 1 + 1/((𝓺:ℝ)^P.natDegree-1) := by positivity
    rw [← one_div,le_div_iff₀ hs]
    field_simp
    linarith
  · rw [ite_eq_right hd,sub_zero,← one_div,one_le_div (adjustedWeight_pos F hp),
      adjustedWeight_eq _ _ hp,ite_eq_right hd]
    exact sub_le_self _ (by positivity)

/-- 目标多项式本身只有有限个不同素因子。 -/
theorem factors_size_monic (hm : F.Monic) : (factors F).card ≤ F.natDegree :=
  (Multiset.toFinset_card_le _).trans (factors_size hm.ne_zero)

/-- 降低截断时，来自整除目标的素点的损失至多为 n 倍单点代价。 -/
theorem singular_ratio_lower (hF : monicAt n F) (hy : y ≤ n) :
    1 - n*tail y ≤ singular y F / singular n F := by
  let T := primeSet n \ primeSet y
  let p (P : Poly) := if P ∣ F then normRecip P else 0
  have he (P : Poly) (hp : P ∈ T) : 0 < P.natDegree :=
    prime_deg_pos (extra_primes hp).1 (extra_primes hp).2.1
  have ht (P : Poly) (hp : P ∈ T) : 0 ≤ p P ∧ p P ≤ 1 := by
    unfold p
    split
    · exact ⟨(recip_pos _).le,(sub_pos.mp (one_minus_recip_pos (he P hp))).le⟩
    · exact ⟨le_rfl,zero_le_one⟩
  have hs : ∑ P ∈ T, p P ≤ n*tail y := by
    have hc : T.filter (fun P => P ∣ F) ⊆ factors F := by
      intro P hP
      obtain ⟨hp,hd⟩ := mem_filter.mp hP
      exact (mem_factors hF.1.ne_zero).mpr
        ⟨(extra_primes hp).1,(extra_primes hp).2.1,hd⟩
    unfold p
    rw [← sum_filter]
    refine (sum_le_sum (g := fun _ => tail y) (fun P hP =>
      tail_le (extra_primes (mem_filter.mp hP).1).2.2.1.le)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hh := (card_le_card hc).trans ((factors_size_monic hF.1).trans_eq hF.2)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (tail_pos _).le
  refine (sub_le_sub_left hs _).trans ((product_complement T p ht).trans ?_)
  refine (prod_le_prod₀ (fun P hp => sub_nonneg.mpr (ht P hp).2)
    (fun P hp => reciprocal_adjusted F P (he P hp))).trans_eq ?_
  rw [prod_inv_distrib,eq_div_iff (singular_pos n F).ne']
  have ha : (∏ P ∈ T, adjustedWeight F P) * singular y F = singular n F :=
    prod_sdiff (primeSet_mono hy)
  have hb := prod_pos (s := T) (f := adjustedWeight F) (fun P hp => adjustedWeight_pos F (he _ hp))
  rw [← ha,inv_mul_cancel_left₀ hb.ne']

/-- 降低截断时，移去非整除素点的亏损只改变一个小的相对量。 -/
theorem singular_ratio_upper (F : Poly) (hy : 1 ≤ y) (hn : y ≤ n) :
    singular y F / singular n F ≤ 1 + 4*((n:ℝ)+1)*tail y := by
  let T := primeSet n \ primeSet y
  have he (P : Poly) (hp : P ∈ T) : 0 < P.natDegree :=
    prime_deg_pos (extra_primes hp).1 (extra_primes hp).2.1
  have hl : 1 - ((n:ℝ)+1)*(9/4)*tail y ≤ ∏ P ∈ T, adjustedWeight F P := by
    refine (sub_le_sub_left (loss_remainder y n) _).trans ((loss_product T he).trans ?_)
    exact prod_le_prod₀ (fun P hp => by linarith [loss_le (he P hp)])
      (fun P hp => adjustedWeight_ge _ _ (he P hp))
  have ha : (∏ P ∈ T, adjustedWeight F P) * singular y F = singular n F :=
    prod_sdiff (primeSet_mono hn)
  have hs := (mul_le_mul_of_nonneg_right hl (singular_pos y F).le).trans_eq ha
  have ht := tail_pos y
  rw [div_le_iff₀ (singular_pos n F)]
  have hcut : 9/4 * singular y F ≤ 4 * singular n F := by
    linarith only [singular_tail_lower hy hn F,singular_pos y F]
  linarith only [hs,mul_le_mul_of_nonneg_left hcut
    (by positivity : 0 ≤ ((n:ℝ)+1)*tail y)]

/-- 两个模数修正同时放入一个相对误差。 -/
theorem unit_ratio (hF : monicAt n F) (hy : 1 ≤ y) (hn : y ≤ n) (hE : E ∈ modelSet y e)
    (he : e ≤ n) (ht : ((n:ℝ)+1)*tail y ≤ 1/8) :
    |singular y F / singular n F * ((𝓺:ℝ)^e / phi E) - 1| ≤ 8*((n:ℝ)+1)*tail y := by
  have hp := tail_pos y
  have hx := mul_le_mul_of_nonneg_right
    (show (e:ℝ) ≤ n+1 by linarith [show (e:ℝ) ≤ n by exact_mod_cast he]) hp.le
  have hq := phi_quotient hE (by linarith only [hx,ht])
  have hs := singular_ratio_lower hF hn
  have hu := singular_ratio_upper F hy hn
  have hb := mul_le_mul hu hq.2 (zero_le_one.trans hq.1) (by positivity)
  have hg := le_mul_of_one_le_right
    (div_nonneg (singular_pos y F).le (singular_pos n F).le) hq.1
  have hf := mul_le_mul_of_nonneg_left hx
    (by positivity : (0:ℝ) ≤ 1+4*((n:ℝ)+1)*tail y)
  have hw := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ((n:ℝ)+1)*tail y)
  apply abs_le.mpr
  constructor <;> linarith only [hs,hg,hb,hx,hf,hw,hp,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp.le]

end

end OddGoldbach.Pattern.Degree

end PatternTailBounds

section PatternBad

/-!
# 重因子和公共因子的一致上界

对粗糙多项式，重复素因子的次数严格大于 y，每个次数层只损失一次 3⁻ʸ。
与给定多项式的公共因子则至多有该多项式的次数那么多种。两个估计均保留
首一多项式的绝对计数，适用于求和和交换标记之后的任意权重。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

noncomputable section

variable {P F X : Poly} {y n d i : ℕ}

/-- 包括重复因子的粗糙首一多项式。 -/
abbrev rawSet (y d : ℕ) : Finset Poly := (monics d).filter (rough y)

/-- 全部粗糙首一多项式数的平凡上界。 -/
theorem raw_le (y d : ℕ) : ((rawSet y d).card:ℝ) ≤ (𝓺:ℝ)^d := by
  exact_mod_cast (card_le_card (filter_subset (rough y) (monics d))).trans_eq (card_monics d)

/-- 指定首一因子在一个次数层中出现的比例。 -/
theorem multiple_le (hp : P.Monic) (d : ℕ) :
    (((monics d).filter (P ∣ ·)).card:ℝ) ≤ (𝓺:ℝ)^d * tail P.natDegree := by
  by_cases hd : P.natDegree ≤ d
  · have he : ((monics d).filter (P ∣ ·)).card = 𝓺^(d-P.natDegree) := by
      simpa only [AdjoinRoot.mk_eq_zero] using residue_count hp hd 0
    rw [he,Nat.cast_pow,tail,← mul_div_assoc,mul_one,
      le_div_iff₀ (by positivity),← pow_add,Nat.sub_add_cancel hd]
  · have h₀ : (monics d).filter (P ∣ ·) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun G hg => ?_
      obtain ⟨hg,hp⟩ := mem_filter.mp hg
      obtain ⟨hm,he⟩ := mem_monics.mp hg
      exact hd ((natDegree_le_of_dvd hp hm.ne_zero).trans_eq he)
    rw [h₀,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (tail_pos _).le

/-- 允许目标本身含小因子；被计数者粗糙，就只能共享大素因子。 -/
theorem shared_bound (hf : monicAt n F) {T : Finset Poly} (ht : T ⊆ rawSet y d) :
    ((T.filter (fun X => ¬IsCoprime F X)).card:ℝ) ≤ n*(𝓺:ℝ)^d*tail y := by
  let big := (factors F).filter fun P => y < P.natDegree
  let multiples (P : Poly) := (monics d).filter (P ∣ ·)
  have hs : T.filter (fun X => ¬IsCoprime F X) ⊆ big.biUnion multiples := by
    intro X hx
    obtain ⟨hx,hbad⟩ := mem_filter.mp hx
    obtain ⟨P,hP,hd⟩ := shared_factor hf.1 hbad
    obtain ⟨hm,hi,_⟩ := (mem_factors hf.1.ne_zero).mp hP
    obtain ⟨hX,hr⟩ := mem_filter.mp (ht hx)
    have hu := lt_of_not_ge fun h => hr P (mem_primeSet.mpr ⟨hm,hi,h⟩) hd
    exact mem_biUnion.mpr ⟨P,mem_filter.mpr ⟨hP,hu⟩,mem_filter.mpr ⟨hX,hd⟩⟩
  have hc := (card_le_card hs).trans card_biUnion_le
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_sum]
  have hp (P : Poly) (hp : P ∈ big) : ((multiples P).card:ℝ) ≤ (𝓺:ℝ)^d * tail y := by
    obtain ⟨hP,he⟩ := mem_filter.mp hp
    exact (multiple_le ((mem_factors hf.1.ne_zero).mp hP).1 d).trans
      (mul_le_mul_of_nonneg_left (tail_le he.le) (by positivity))
  refine (sum_le_sum hp).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_assoc (n:ℝ)]
  have hq := (card_le_card (show big ⊆ factors F from filter_subset _ _)).trans
    ((factors_size_monic hf.1).trans_eq hf.2)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq)
    (mul_nonneg (by positivity) (tail_pos _).le)

/-- 含重复素因子的第 i 层倍数并集。 -/
def squares (d i : ℕ) : Finset Poly :=
  (monics i).biUnion fun P => (monics d).filter (P*P ∣ ·)

/-- 单层重复素因子的代价。 -/
theorem squares_bound (d i : ℕ) : ((squares d i).card:ℝ) ≤ (𝓺:ℝ)^d * tail i := by
  unfold squares
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (g := fun _ => (𝓺:ℝ)^d * tail (i+i)) ?_).trans_eq ?_
  · intro P hp
    obtain ⟨hm,he⟩ := mem_monics.mp hp
    have ht := multiple_le (hm.mul hm) d
    rw [natDegree_mul hm.ne_zero hm.ne_zero,he] at ht
    exact ht
  · rw [sum_const,nsmul_eq_mul,card_monics,Nat.cast_pow,tail,tail,pow_add]
    field_simp

/-- 每个有重复因子的粗糙多项式都落在某个大次数的平方倍数集中。 -/
theorem has_square (hx : X ∈ rawSet y d \ modelSet y d) :
    ∃ i ∈ range (d+1), y < i ∧ X ∈ squares d i := by
  obtain ⟨hX,hb⟩ := mem_sdiff.mp hx
  obtain ⟨hM,hr⟩ := mem_filter.mp hX
  obtain ⟨hm,he⟩ := mem_monics.mp hM
  have h : ¬Squarefree X := fun hs =>
    hb (mem_filter.mpr ⟨hX,(squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs⟩)
  unfold Squarefree at h
  push Not at h
  obtain ⟨B,hB,hb'⟩ := h
  obtain ⟨P,hp,hi,hpB⟩ := exists_monic_irreducible_factor B hb'
  have hs : P*P ∣ X := (mul_dvd_mul hpB hpB).trans hB
  have hd := (dvd_mul_right P P).trans hs
  have hu := (natDegree_le_of_dvd hd hm.ne_zero).trans_eq he
  have ht := lt_of_not_ge fun h => hr P (mem_primeSet.mpr ⟨hp,hi,h⟩) hd
  exact ⟨P.natDegree,mem_range.mpr (Nat.lt_succ_of_le hu),ht,
    mem_biUnion.mpr ⟨P,mem_monics.mpr ⟨hp,rfl⟩,mem_filter.mpr ⟨hM,hs⟩⟩⟩

/-- 所有重复因子合并后的统一上界。 -/
theorem repeats_bound (y d : ℕ) :
    ((rawSet y d \ modelSet y d).card:ℝ) ≤ ((d:ℝ)+1)*(𝓺:ℝ)^d*tail y := by
  let I := (range (d+1)).filter (fun i => y < i)
  have hs : rawSet y d \ modelSet y d ⊆ I.biUnion (squares d) := by
    intro X hx
    obtain ⟨i,hI,hi,hX⟩ := has_square hx
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hI,hi⟩,hX⟩
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (g := fun _ => (𝓺:ℝ)^d * tail y) (fun i hi => (squares_bound d i).trans
    (mul_le_mul_of_nonneg_left (tail_le (mem_filter.mp hi).2.le) (by positivity)))).trans ?_
  have ht := (card_le_card (show I ⊆ range (d+1) from filter_subset _ _)).trans_eq (card_range _)
  rw [sum_const,nsmul_eq_mul,mul_assoc ((d:ℝ)+1)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht)
    (mul_nonneg (by positivity) (tail_pos _).le)

end

end OddGoldbach.Pattern.Degree

end PatternBad

end
