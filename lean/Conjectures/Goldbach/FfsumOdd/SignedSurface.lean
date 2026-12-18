import Conjectures.Goldbach.FfsumOdd.HalfShift
import Conjectures.Goldbach.FfsumOdd.FieldAndSieve
import Conjectures.Goldbach.FfsumOdd.RoughTools
import Conjectures.Goldbach.FfsumOdd.PatternRows

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternSignedBridge in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternHalfWindow

/-!
# 临界条带中的稀疏标记

删去含固定小因子的样本后，标记和未标记余部都避开次数不超过 d/200 的素点。
这使每层的独立模型密度不超过 (400/d)²。
条带中至多有 1+d/A⁴ 个整数次数，故总价至多 320000/A⁴。
-/

namespace OddGoldbach.Pattern.Degree

open Finset
open scoped Classical

noncomputable section

variable {A d y i : ℕ} {a : Test Poly}

/-- 只对所有因子都达到百分之一质量的模式计算标记。 -/
def guardedMark (w : Poly → ℝ) (a : Test Poly) (S T : Finset Poly) : ℝ :=
  if Large w (1/100) S ∧ Large w (1/100) T then a S else 0

/-- 总体截断可以分别施加在已标记和未标记的两侧。 -/
theorem guarded_split (w : Poly → ℝ) (a : Test Poly) :
    retain w (1/100) (unsigned a) = splitTest (guardedMark w a) := by
  funext X
  have he (S : Finset Poly) (hs : S ∈ X.powerset) :
      Large w (1/100) S ∧ Large w (1/100) (X \ S) ↔ Large w (1/100) X := by
    constructor
    · rintro ⟨hu,hv⟩ P hp
      exact if h : P ∈ S then hu P h else hv P (mem_sdiff.mpr ⟨hp,h⟩)
    · exact fun h => ⟨fun P hp => h P (mem_powerset.mp hs hp),fun P hp => h P (mem_sdiff.mp hp).1⟩
  by_cases hx : Large w (1/100) X
  · rw [retain_eq hx,unsigned,splitTest]
    exact sum_congr rfl fun S hS => (ite_eq_left ((he S hS).mpr hx)).symm
  rw [retain,ite_eq_right hx,splitTest]
  exact (sum_eq_zero fun S hS => ite_eq_right (mt (he S hS).mp hx)).symm

/-- 分层估价所需的整数粗糙度。 -/
theorem coarse_level (hd : 400 ≤ d) :
    0 < d/200 ∧ ((d/200:ℕ):ℝ) < 1/100*(d:ℝ) ∧ (d:ℝ) ≤ 400*((d/200:ℕ):ℝ) := by
  have hu : 100*((d/200:ℕ):ℝ) < d := by exact_mod_cast (show 100*(d/200) < d by omega)
  exact ⟨by omega,by linarith,by exact_mod_cast (show d ≤ 400*(d/200) by omega)⟩

/-- 对任意正次数的粗糙余部使用统一密度界。 -/
theorem coarse_density (hd : 400 ≤ d) (hi : 0 < i) :
    R (d/200) i ≤ 400/(d:ℝ) := by
  obtain ⟨hz,_,he⟩ := coarse_level hd
  refine (R_crude hz hi).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- 条带内各个整数次数。左开右闭，恰好包括半长平局。 -/
def middle (A d : ℕ) : Finset ℕ :=
  Ioc ⌊inside A*d⌋₊ ⌊(1/2:ℝ)*d⌋₊

/-- 条带至多多算一个整数次数。 -/
theorem middle_card (ha : 40 ≤ A) (d : ℕ) :
    ((middle A d).card:ℝ) ≤ 1 + edgeWidth A*d := by
  have hs : inside A ≤ 1/2 := by unfold inside; linarith [(width_bound ha).1]
  have hl : ⌊inside A*d⌋₊ ≤ ⌊(1/2:ℝ)*d⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))
  have hb := Nat.floor_le (show 0 ≤ (1/2:ℝ)*d by positivity)
  have hu := Nat.lt_floor_add_one (inside A*d)
  rw [middle,Nat.card_Ioc,Nat.cast_sub hl]
  unfold inside at hu ⊢
  linarith only [hb,hu]

/-- 单层标记若不在条带中，其系数为零。 -/
theorem middle_ne (ha : 40 ≤ A) (hd : 400 ≤ d)
    (hs : ∀ S, a S ≠ 0 → mass (normDeg d) S ∈ Set.Ioc (inside A) (1/2))
    (h : paired y i (d-i) (guardedMark (normDeg d) a) ≠ 0) :
    i ∈ middle A d := by
  have hn : (0:ℝ) < d := by positivity
  by_contra hx
  apply h
  rw [paired,sum_eq_zero,zero_div]
  intro E hE
  refine sum_eq_zero fun T _ => ?_
  rw [guardedMark]
  split
  · by_contra he
    have ht := hs _ he
    rw [mass_sample d hE,Set.mem_Ioc,lt_div_iff₀ hn,div_le_iff₀ hn] at ht
    apply hx
    have h₀ : 0 ≤ inside A := by unfold inside; linarith [(width_bound ha).2]
    exact mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr ht.1,Nat.le_floor ht.2⟩
  · rfl

/-- 条带内的标记和补标记具有正次数。 -/
theorem middle_pos (hd : 400 ≤ d) (hi : i ∈ middle A d) :
    0 < i ∧ 0 < d-i := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  have hh := (Nat.le_floor_iff (by positivity : 0 ≤ (1/2:ℝ)*d)).mp hu
  have ht : i < d := by exact_mod_cast (show (i:ℝ) < d by
    linarith [show (0:ℝ) < d by positivity])
  exact ⟨by omega,by omega⟩

/-- 单层以两份粗糙密度的乘积估价。 -/
theorem middle_layer (hd : 400 ≤ d) (hi : i ∈ middle A d)
    (hu : ∀ S, |a S| ≤ 1) (y : ℕ) :
    paired y i (d-i) (guardedMark (normDeg d) a) ≤ (400/(d:ℝ))^2 := by
  have ht (i : ℕ) : avg (d/200) i (fun _ => 1) = R (d/200) i := by
    rw [avg,sum_const,nsmul_eq_mul,mul_one,R,density]
  obtain ⟨hp,hq⟩ := middle_pos hd hi
  have hz := (coarse_level hd).2.1
  have hx := mul_le_mul (coarse_density hd hp) (coarse_density hd hq)
    (density_bounds _ _).1 (by positivity)
  rw [← ht,← ht,← sq] at hx
  refine le_trans (paired_product (fun _ => zero_le_one) (fun _ => zero_le_one) ?_) hx
  intro E hE T hT
  rw [guardedMark]
  split
  · rename_i h
    rw [ite_eq_left (And.intro (forced_rough (by positivity) hz hE h.1)
      (forced_rough (by positivity) hz hT h.2)),mul_one]
    exact (le_abs_self _).trans (hu _)
  · split <;> norm_num

end

end OddGoldbach.Pattern.Degree

end PatternHalfWindow

section PatternWidthCost

/-!
# 半长条带的双端独立模型预算

主端点每个可用层有 (400/d)² 的密度界。
另一端点任意单位标记的子集和由二色矩控制。
两项相乘后仍保留 A⁻² 的节省。
-/

namespace OddGoldbach.Pattern.Degree

open Finset

noncomputable section

variable {A n d j y : ℕ} {a b : Test Poly}

/-- 对临界条带求和，吸收端点取整误差。 -/
theorem thin_mark_model (ha : 40 ≤ A) (hd : 400 ≤ d) (hm : 1/(d:ℝ) ≤ edgeWidth A)
    (hu : ∀ S, |a S| ≤ 1)
    (hs : ∀ S, a S ≠ 0 → mass (normDeg d) S ∈ Set.Ioc (inside A) (1/2))
    (y : ℕ) :
    model y d (retain (normDeg d) (1/100) (unsigned a)) ≤ 320000*edgeWidth A := by
  have hd' : (0:ℝ) < d := by positivity
  have hsub : middle A d ⊆ range (d+1) := by
    intro i hi
    obtain ⟨_,hp⟩ := middle_pos hd hi
    exact mem_range.mpr (by omega)
  rw [guarded_split,model_split]
  have he := sum_subset hsub (f := fun i => paired y i (d-i) (guardedMark (normDeg d) a))
    (fun _ _ hn => Classical.byContradiction fun hg => hn (middle_ne ha hd hs hg))
  rw [← he]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun _ hi => middle_layer hd hi hu y))
    hd'.le).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (middle_card ha d) (sq_nonneg _)) hd'.le).trans ?_
  calc
    _ = 160000*(1/(d:ℝ) + edgeWidth A) := by field_simp; ring
    _ ≤ _ := by linarith only [hm]

/-- 另一端的无符号单位标记至多产生二次多项式损失。 -/
theorem double_model (ha : 1 ≤ A) (hy : 1 ≤ n/A) (hj : j ≤ n)
    (hu : ∀ S, |b S| ≤ 1) :
    model (n/A) j (unsigned b) ≤ 18*(A:ℝ)^2 := by
  have hx := growth_model hy ((unit_growth hu).unsigned le_rfl zero_le_one) zero_le_one j
  have hq := quotient_ratio ha hy hj
  have hp : (1:ℝ) ≤ A := by exact_mod_cast ha
  have he := (le_abs_self _).trans ((model_abs
    (f := unsigned b) (g := fun S => |unsigned b S|) (fun _ _ => le_rfl)).trans hx)
  refine he.trans ?_
  norm_num
  have hs : (1 + j/((n/A:ℕ):ℝ))^2 ≤ (3*(A:ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  linarith only [hs]

/-- 非负测试给非负模型均值。 -/
theorem nonnegative_model (y d : ℕ) (hu : ∀ S, 0 ≤ a S) : 0 ≤ model y d a := by
  rw [model_mean]
  exact mul_nonneg (Nat.cast_nonneg _) (mean_nonneg _ hu _)

/-- 两个方向的统一临界条带误差。 -/
theorem window_product (ha : 100000000 ≤ A) (hd : 400 ≤ d)
    (hm : 1/(d:ℝ) ≤ edgeWidth A) (hy : 1 ≤ n/A) (hj : j ≤ n)
    (hu : ∀ S, |a S| ≤ 1) (hv : ∀ S, |b S| ≤ 1) (hb : ∀ S, 0 ≤ b S)
    (hs : ∀ S, a S ≠ 0 → mass (normDeg d) S ∈ Set.Ioc (inside A) (1/2)) :
    productModel (n/A) d j (retain (normDeg d) (1/100) (unsigned a)) (unsigned b) ≤ rowError := by
  have ht := thin_mark_model (by omega : 40 ≤ A) hd hm hu hs (n/A)
  have hp := (width_bound (by omega : 40 ≤ A)).1
  have hnb : ∀ S, 0 ≤ unsigned b S := fun _ => sum_nonneg fun _ _ => hb _
  rw [product_apply]
  refine (mul_le_mul ht (double_model (by omega) hy hj hv)
    (nonnegative_model _ _ hnb) (by positivity)).trans ?_
  have hn : (100000000:ℝ) ≤ A := by exact_mod_cast ha
  have h₀ : (0:ℝ) < A := by linarith
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100000000) hn 2
  rw [edgeWidth,rowError,epsilon]
  field_simp
  linarith only [hh]

end

end OddGoldbach.Pattern.Degree

end PatternWidthCost

section PatternHalfOpen

/-!
# 补齐无符号半长端点

临界条带宽度为 A⁻⁴。保留的端点先删除小因子，再用反向的无符号测试控制
实测绝对值。临界条带包含恰好一半的平局，所有估计都允许在该处任意赋权。
-/

namespace OddGoldbach.Pattern.Degree

open Finset
open scoped Classical

noncomputable section

variable {A n : ℕ} {F : Poly} {a b : Test Poly}

/-- 把删除后的半长条带支配为反向无符号测试，比较独立主项。 -/
theorem Corridor.retained (h : Corridor A n F) (o : Bool)
    (ha : ByDegree a) (hu : ∀ S, |a S| ≤ 1) (hv : ∀ S, |b S| ≤ 1)
    (hs : ∀ S, a S ≠ 0 → mass (leftMass o n) S ∈ Set.Ioc (inside A) (1/2))
    (ht : ∀ S, b S ≠ 0 → mass (rightMass o n) S ≤ 45/100) :
    |oriented o A n F (retain (leftMass o n) (1/100) (unsigned a)) (signed b)| ≤
      3*rowError := by
  have hj : rightDegree o n ≤ n := by unfold rightDegree; split <;> omega
  have he (S : Finset Poly) : |a S| ≠ 0 → mass (leftMass o n) S ∈ Set.Ioc (inside A) (1/2) :=
    fun hn => hs S (abs_ne_zero.mp hn)
  have hm := window_product h.size (h.degree o) (h.mesh o) h.coarse hj
    (a := fun S => |a S|) (b := fun S => |b S|)
    (fun S => by rw [abs_abs]; exact hu S) (fun S => by rw [abs_abs]; exact hv S)
    (fun _ => abs_nonneg _) he
  refine absolute_control (retain_plain_le _ _ a) (signed_plain_le b) ?_ hm
  refine h.reverse o
    (h.toWorking.grows (((unit_growth hu).abs.unsigned le_rfl zero_le_one).retain _ _)
      (by decide) zero_le_one (by norm_num))
    (h.toWorking.unit (fun S => by rw [abs_abs]; exact hv S))
    (ha.abs.plain.keep _ _) ?_
  exact fun S hn => (ht S (abs_ne_zero.mp hn)).trans
    ((by norm_num : (45:ℝ)/100 ≤ 475/1000).trans inner_bound.1)

/-- 删除小因子的部分由带符号规则直接消去，故完整临界条带只需四份行误差。 -/
theorem Corridor.upper (h : Corridor A n F) (o : Bool)
    (ha : ByDegree a) (hb : ByDegree b) (hu : ∀ S, |a S| ≤ 1) (hv : ∀ S, |b S| ≤ 1)
    (hs : ∀ S, a S ≠ 0 → mass (leftMass o n) S ∈ Set.Ioc (inside A) (1/2))
    (ht : ∀ S, b S ≠ 0 → mass (rightMass o n) S ≤ 45/100) :
    |oriented o A n F (unsigned a) (signed b)| ≤ 4*rowError := by
  have hr := h.retained o ha hu hv hs ht
  have hd := (h.signedRows o).erase (1/100) _ _ (by norm_num) ha.plain hb
    (((unit_growth hu).unsigned le_rfl zero_le_one).enlarge zero_le_one (by decide) (by norm_num))
    ((unit_growth hv).enlarge zero_le_one (by decide) le_rfl)
    (fun T hn => by
      have hh : 0 ≤ mass (rightMass o n) T := sum_nonneg fun _ _ => right_nonneg _ _ _
      constructor <;> linarith only [hh,ht T hn,margin_bound.2])
  rw [← retain_deleted (leftMass o n) (1/100) (unsigned a),map_add,LinearMap.add_apply]
  exact (abs_add_le _ _).trans ((add_le_add hr hd).trans_eq (by ring))

/-- 将无符号标记拆成严格内段和半闭临界条带。 -/
theorem Corridor.half (h : Corridor A n F) (o : Bool) : ThroughHalf o A n F := by
  intro a b ha hb hu hv hs ht
  let low : Test Poly := fun S => if mass (leftMass o n) S ≤ inside A then a S else 0
  let high : Test Poly := fun S => if mass (leftMass o n) S ≤ inside A then 0 else a S
  have hlo : ByDegree low := ha.truncate _ _
  have hhi : ByDegree high := by
    have he : high = a-low := by funext S; rw [Pi.sub_apply]; unfold low high; split <;> simp
    rw [he]
    exact ha.sub hlo
  have h₁ := h.lower o hlo hb (fun S => by unfold low; split; exact hu _; simp) hv
    (fun S hh => Classical.byContradiction fun hn => hh (ite_eq_right hn)) ht
  have h₂ := h.upper o hhi hb (fun S => by unfold high; split; simp; exact hu _) hv
    (fun S hh => by
      have hh' : ¬mass (leftMass o n) S ≤ inside A := fun hn => hh (ite_eq_left hn)
      exact ⟨not_le.mp hh',hs S (fun he => hh (by unfold high; rw [he,ite_self]))⟩) ht
  have he : unsigned a = unsigned low + unsigned high := by
    funext X
    rw [Pi.add_apply,unsigned,unsigned,unsigned,← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    unfold low high
    split <;> simp
  rw [he,map_add,LinearMap.add_apply]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- 末段的全部接口已经具备。 -/
theorem Corridor.finished (h : Corridor A n F) : Finished A n F :=
  ⟨h.toWorking,fun o => h.half o⟩

end

end OddGoldbach.Pattern.Degree

end PatternHalfOpen

section PatternBandRules

/-!
# 带符号区间规则

区间测试可以把两个全局负号消掉。直接带在较小质量侧取下端、较大质量侧取
上端。边缘带只需区间左端的线性组合，因为给大质量较大系数只会增大它。
-/

namespace OddGoldbach.Pattern.Degree

open Finset
open scoped Classical

noncomputable section

variable {o : Bool} {A n : ℕ} {F : Poly} {a b l e t : ℝ} {G c : Test Poly}

/-- 带符号系数以负号进入 Z。 -/
theorem Z_eq_neg (w : Poly → ℝ) (a b : ℝ) :
    Z w a b = -signed (coeff w a b) := rfl

/-- 大小次序未知时，给较大的质量以较大的权重。 -/
theorem edge_weight (s t : ℝ) : 8*s + 5*t ≤ 8*max s t + 5*min s t := by
  rcases le_total s t with h | h
  · rw [max_eq_right h,min_eq_left h]
    linarith
  · rw [max_eq_left h,min_eq_right h]

/-- 两个 Z 测试落在直接带时，使用一般次数型行估计。 -/
theorem Direct.Zpair (h : Direct o A n F) (h₁ : 4*b+margin ≤ 1+l)
    (h₂ : 4*e+margin ≤ 1+a) :
    |oriented o A n F (Z (leftMass o n) a b) (Z (rightMass o n) l e)| ≤ rowError := by
  rw [Z_eq_neg,Z_eq_neg,map_neg,map_neg,LinearMap.neg_apply,neg_neg]
  refine h _ _ (coeff_degree _ _ _) (coeff_degree _ _ _) (coeff_unit (left_nonneg _ _) _ _)
    (coeff_unit (right_nonneg _ _) _ _) ?_
  intro S T hs ht
  have hu := coeff_mem hs
  have hv := coeff_mem ht
  constructor <;> linarith only [h₁,h₂,hu.1,hu.2,hv.1,hv.2]

/-- 标量区间权在有效质量上的绝对值界。 -/
theorem edge_ramp (a b : ℝ) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |(Set.Ico a b).indicator (ramp (1/2)) s| ≤ 2 := by
  rw [Set.indicator_apply]
  split
  · exact (ramp_unit hs.1).trans (by norm_num)
  · norm_num

/-- 两个 Z 测试落在边缘带时，以区间下界检验不等式。 -/
theorem Edge.Zpair (h : Edge o A n F) (h₁ : 6+margin ≤ 8*a+5*l)
    (h₂ : b ≤ 1/2) (h₃ : e ≤ 1/2) :
    |oriented o A n F (Z (leftMass o n) a b) (Z (rightMass o n) l e)| ≤ rowError := by
  rw [Z_eq_neg,Z_eq_neg,map_neg,map_neg,LinearMap.neg_apply,neg_neg,coeff,coeff]
  refine h _ _ (edge_ramp _ _) (edge_ramp _ _) ?_
  intro s _ t _ hs ht
  have hu := Set.mem_of_indicator_ne_zero hs
  have hv := Set.mem_of_indicator_ne_zero ht
  have hx := max_le (hu.2.le.trans h₂) (hv.2.le.trans h₃)
  exact ⟨(show 6+margin ≤ 8*s+5*t by linarith [hu.1,hv.1]).trans (edge_weight _ _),
    hx.trans (by norm_num),Or.inl hx⟩

/-- 删除规则用负带符号测试的形式表述。 -/
theorem Erase.neg (h : Erase o A n F) (ht : 0 < t) (hg : ByDegree G)
    (hc : ByDegree c) (hG : Growth 16 16 G) (hC : Growth 8 1 c)
    (hs : ∀ T, c T ≠ 0 →
      4*t + margin ≤ 1 + mass (rightMass o n) T ∧
      t + 2*mass (rightMass o n) T + margin ≤ 1) :
    |oriented o A n F (deleted (leftMass o n) t G) (-signed c)| ≤ rowError := by
  rw [map_neg,abs_neg]
  exact h _ _ _ ht hg hc hG hC hs

/-- 区间测试中两个删除条件分别由标记的下界和上界决定。 -/
theorem Erase.Z (h : Erase o A n F) (ht : 0 < t) (hg : ByDegree G)
    (hG : Growth 16 16 G) (h₁ : 4*t + margin ≤ 1 + a) (h₂ : t + 2*b + margin ≤ 1) :
    |oriented o A n F (deleted (leftMass o n) t G) (Pattern.Z (rightMass o n) a b)| ≤
      rowError := by
  rw [Z_eq_neg]
  refine h.neg ht hg (coeff_degree _ _ _) hG
    ((unit_growth (coeff_unit (right_nonneg _ _) _ _)).enlarge zero_le_one (by decide) le_rfl) ?_
  intro S hs
  have he := coeff_mem hs
  constructor <;> linarith only [h₁,h₂,he.1,he.2]

/-- 在另一端删小因子的区间测试。 -/
theorem Working.erase_reverse (h : Working A n F) (o : Bool) (ht : 0 < t) (hg : ByDegree G)
    (hG : Growth 16 16 G) (h₁ : 4*t + margin ≤ 1 + a) (h₂ : t + 2*b + margin ≤ 1) :
    |oriented o A n F (Z (leftMass o n) a b) (deleted (rightMass o n) t G)| ≤
      rowError := by
  have he := (h.signedRows (!o)).erase.Z ht hg hG h₁ h₂
  rw [oriented_not,leftMass_not,rightMass_not] at he
  exact he

end

end OddGoldbach.Pattern.Degree

end PatternBandRules

section PatternGridRows

/-!
# 中区整数网格的实际差值估计

每个严格几何条件都来自整数网格，故保有一单位的余量。
保留格先删 Y 的小因子，再插入 Y 的光滑平方；反向删 X 时，
Y 的标记上界变成原上界加两倍平方半径，仍满足同一余量。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Grid
open scoped Classical

noncomputable section

variable {o : Bool} {A n : ℕ} {F : Poly} {i j : ℕ} {p : Grid.Cell}

/-- 两个整数网格点严格不等，归一化后至少相差一单位。 -/
theorem unit_gap {i j : ℕ} (h : i < j) : q i + margin ≤ q j := by
  apply le_trans (add_le_add_right margin_le_unit _)
  rw [← q_add]
  exact q_le h

/-- 网格坐标中的严格上界转成带一单位的弱上界。 -/
theorem unit_gap_of_lt {i j : ℕ} (h : q i < q j) : q i + margin ≤ q j :=
  unit_gap (lt_of_not_ge fun he => h.not_ge (q_le he))

/-- 把保留格的四个差值估计同时代入。 -/
theorem Working.cell (h : Working A n F) (o : Bool) (hv : Valid p) :
    CellInput (leftMass o n) (rightMass o n) (oriented o A n F)
      (q p.a) (q p.b) (q p.l) (q p.e) (q p.dx) (q p.dy) (q p.r) := by
  have g := geometry hv
  have hm : rowError ≤ epsilon/6 := by norm_num [rowError,epsilon]
  have he : q p.e ≤ 1/2 := by linarith only [g.support,g.r_pos]
  have hw := left_nonneg o n
  have hu := right_nonneg o n
  obtain ⟨_,_,_,hl,_,_,_,hyb,hya,_,_,_,_,_,_,hxe,_,_,_⟩ := hv
  constructor
  · refine le_trans (h.erase_reverse o g.dy_pos
      ((Z_degree _ _ _).sub (smoothed_degree _ _ _ _ _))
      (residual_growth hu _ _ g.r_pos he) ?_ ?_) hm
    · simpa only [q_mul,q_add,q_D,Nat.cast_ofNat] using unit_gap hya
    · simpa only [q_mul,q_add,q_D,Nat.cast_ofNat] using unit_gap hyb
  · refine le_trans (h.control o (h.unit (coeff_unit hw _ _))
      (h.grows (smoothed_growth hu _ _ _ g.r_pos he) le_rfl zero_le_one (by norm_num))
      (smoothed_degree _ _ _ _ _) ?_) hm
    exact fun _ hs => (coeff_mem hs).2.le.trans (q_inner g.b_half)
  · rw [smoothed]
    refine le_trans ((h.signedRows o).erase.neg g.dx_pos (adjusted_degree _ _ _)
      (lifted_degree _ _ _ _ _) (adjusted_growth hw _ _)
      (lifted_growth hu _ _ _ g.r_pos he).1 ?_) hm
    intro S hs
    have ht := liftedY_mem g.r_pos rfl (fun P _ => hu P) hs
    have hl' : margin ≤ q p.l := margin_le_unit.trans (q_le hl)
    have hx : q p.dx + 2*(q p.e+q p.r) + margin ≤ 1 := by
      simpa only [q_mul,q_add,q_D,Nat.cast_ofNat] using unit_gap hxe
    constructor
    · linarith only [ht.1,g.dx_a,g.ab,g.b_half,hl',g.dx_l,g.l_pos,margin_bound.2]
    · linarith only [ht.2,hx]
  · rw [majorY]
    refine le_trans (h.reverse o
      (h.grows (majorX_growth hw _ _ _) (by decide) (by norm_num) (by norm_num))
      (h.grows (lifted_growth hu _ _ _ g.r_pos he).2 (by decide) zero_le_one (by norm_num))
      (majorX_degree _ _ _ _) ?_) hm
    intro S hs
    have ht := liftedY_mem g.r_pos abs_zero (fun P _ => hu P) hs
    have hr := g.support
    rw [← q_add] at hr
    exact ht.2.le.trans (by rw [← q_add]; exact q_inner hr)

end

end OddGoldbach.Pattern.Degree

end PatternGridRows

section PatternLowRows

/-!
# 低区行估计的代入

第一组标记直到 0.33，第二组直到 0.36。第二组中间带单因子的最大质量为
0.441，最不利的直接带差仍有 0.007。常数测试用空标记实现。
-/

namespace OddGoldbach.Pattern.Degree

open Finset
open scoped Classical

noncomputable section

variable {o : Bool} {A n : ℕ} {F : Poly} {a b : ℝ} {g : Test Poly}

/-- 只在空集赋权一。 -/
def emptyMark (S : Finset Poly) : ℝ := if S.card = 0 then 1 else 0

/-- 空标记只读次数。 -/
theorem empty_degree : ByDegree emptyMark := by
  intro k x z _ S
  rw [emptyMark,emptyMark,card_map,card_map]

/-- 空标记为单位权。 -/
theorem empty_unit (S : Finset Poly) : |emptyMark S| ≤ 1 := by
  unfold emptyMark
  split <;> simp

/-- 空标记的无符号和是常数。 -/
theorem empty_plain : unsigned emptyMark = (1 : Test Poly) := by
  funext X
  simp [unsigned,emptyMark]

/-- 空标记的带符号和是整体符号。 -/
theorem empty_signed : signed emptyMark = (sign : Test Poly) := by
  funext X
  simp [signed,empty_plain]

/-- 空标记的质量为零。 -/
theorem empty_mass (w : Poly → ℝ) {S : Finset Poly} (h : emptyMark S ≠ 0) : mass w S = 0 := by
  have hx : S.card = 0 := Classical.byContradiction fun hn => h (ite_eq_right hn)
  simp [card_eq_zero.mp hx,mass]

/-- 位于半长左侧的单因子标记在端点取半权。 -/
theorem oneHalf_mem (w : Poly → ℝ) {S : Finset Poly} (h : oneHalf w S ≠ 0) :
    mass w S ≤ 1/2 := by
  by_contra! hu
  apply h
  rw [oneHalf,half,ite_eq_right hu.not_gt,ite_eq_right hu.ne',ite_self]

/-- 中间带单因子标记的精确闭区间支撑。 -/
theorem oneBand_mem (w : Poly → ℝ) {S : Finset Poly} (h : oneBand w S ≠ 0) :
    mass w S ∈ Set.Icc (559/2000:ℝ) (441/1000) := by
  by_contra hn
  exact h (ite_eq_right (fun ht => hn ht.2))

/-- 与低区 Z 配对时，任意半长标记可以使用混合估计。 -/
theorem ThroughHalf.Z (h : ThroughHalf o A n F) (hb : b ≤ 45/100)
    (hg : ByDegree g) (hu : ∀ S, |g S| ≤ 1)
    (hm : ∀ S, g S ≠ 0 → mass (leftMass o n) S ≤ 1/2) :
    |oriented o A n F (unsigned g) (Pattern.Z (rightMass o n) a b)| ≤ 6*rowError := by
  rw [Z_eq_neg,map_neg,abs_neg]
  exact (h hg (coeff_degree _ _ _) hu (coeff_unit (right_nonneg _ _) _ _) hm
    (fun _ hs => (coeff_mem hs).2.le.trans hb))

end

end OddGoldbach.Pattern.Degree

end PatternLowRows

section PatternStripRows

/-!
# 半质量旁的窄条带

光滑样条和低端修正分别使用一次半长混合测试。
其余三条带符号误差由删除或边缘规则给出。光滑包络的无符号误差可用
统一的固定半长间隔估计，无需随 A 改小这一间隔。
-/

namespace OddGoldbach.Pattern.Degree

open Finset
open scoped Classical

noncomputable section

variable {o : Bool} {A n : ℕ} {F : Poly} {w : Poly → ℝ} {f : ℝ → ℝ}

/-- 单位标量函数给出单位标记。 -/
theorem scalar_unit (w : Poly → ℝ) (h : ∀ s, |f s| ≤ 1) (S : Finset Poly) :
    |scalar w f S| ≤ 1 := by
  rw [scalar,abs_mul,show |sign S| = 1 by simp [sign,abs_pow],one_mul]
  exact h _

/-- 低端修正的统一绝对值界。 -/
theorem extra_unit (s : ℝ) : |extraLow s| ≤ 1 := by
  rw [extraLow,Set.indicator_apply]
  split
  · exact (Spline.bounds _).1
  · norm_num

/-- 低端修正的支撑。 -/
theorem extra_mem {S : Finset Poly} (hs : scalar w extraLow S ≠ 0) :
    mass w S ∈ Set.Ico (32/100:ℝ) (36/100) :=
  Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul hs)

/-- 样条在支撑以外为零。 -/
theorem spline_mem {S : Finset Poly} (hs : scalar w Spline.g S ≠ 0) :
    mass w S ∈ Set.Ioo (32/100:ℝ) (44/100) := by
  have hh : Spline.g (mass w S) ≠ 0 := right_ne_zero_of_mul hs
  exact ⟨lt_of_not_ge fun h => hh (Spline.g_left h),lt_of_not_ge fun h => hh (Spline.g_right h)⟩

/-- 高端修正在边缘带内。 -/
theorem Edge.patch (h : Edge o A n F) :
    |oriented o A n F (strip (leftMass o n)) (patchHigh (rightMass o n))| ≤ rowError := by
  change |oriented o A n F (Z (leftMass o n) start (1/2))
    (-signed (scalar (rightMass o n) extraHigh))| ≤ _
  rw [Z_eq_neg,map_neg,map_neg,LinearMap.neg_apply,neg_neg,coeff]
  refine h _ _ (edge_ramp _ _) ?_ ?_
  · intro t ht
    rw [extraHigh,Set.indicator_apply]
    split
    · exact (abs_sub _ _).trans ((add_le_add (Spline.bounds _).1 (ramp_unit ht.1)).trans
        (by norm_num))
    · norm_num
  · intro s _ t _ h₁ h₂
    have hx := Set.mem_of_indicator_ne_zero h₁
    have hy : t ∈ Set.Ico (41/100:ℝ) (44/100) := Set.mem_of_indicator_ne_zero h₂
    have he := max_le hx.2.le (hy.2.le.trans (by norm_num : (44:ℝ)/100 ≤ 1/2))
    have hp : 6+margin ≤ 8*start+5*(41/100) := by norm_num [start,Grid.η,margin,Grid.q,Grid.D]
    exact ⟨(show 6+margin ≤ 8*s+5*t by linarith only [hp,hx.1,hy.1]).trans
      (edge_weight _ _),he.trans (by norm_num),Or.inl he⟩

/-- 窄条带标记同任一单位标量测试的混合估计。 -/
theorem ThroughHalf.strip (h : ThroughHalf o A n F)
    (hu : ∀ s, |f s| ≤ 1)
    (hs : ∀ S, scalar (rightMass o n) f S ≠ 0 → mass (rightMass o n) S ≤ 45/100) :
    |oriented o A n F (stripUnsigned (leftMass o n)) (-signed (scalar (rightMass o n) f))| ≤
      6*rowError := by
  rw [map_neg,abs_neg,stripUnsigned]
  exact h (coeff_degree _ _ _) (scalar_degree _ _) (coeff_unit (left_nonneg _ _) _ _)
    (scalar_unit _ hu) (fun _ h => (coeff_mem h).2.le) hs

/-- 窄条带的全部误差。 -/
theorem Finished.strip (h : Finished A n F) (o : Bool) :
    StripInput (leftMass o n) (rightMass o n) (oriented o A n F) (depth A) := by
  have he := (h.signedRows o).erase
  have hm : rowError ≤ epsilon/7 := by norm_num [rowError,epsilon]
  have ht := margin_bound.2
  have hw := left_nonneg o n
  have hv := right_nonneg o n
  constructor
  · rw [stripDeleted,patchLow,scalarTest]
    refine le_trans (he.neg (by norm_num) (adjusted_degree _ _ _) (scalar_degree _ _)
      (adjusted_growth hw _ _) ((unit_growth (scalar_unit _ extra_unit)).enlarge
        zero_le_one (by decide) le_rfl) ?_) hm
    intro S hs
    have hx := extra_mem hs
    constructor <;> linarith only [ht,hx.1,hx.2]
  · exact (h.signedRows o).edge.patch.trans hm
  · have h₁ := ThroughHalf.strip (h.half o) (f := Spline.g) (fun s => (Spline.bounds s).1)
      (fun _ hs => (spline_mem hs).2.le.trans (by norm_num))
    have h₂ := ThroughHalf.strip (h.half o) extra_unit
      (fun _ hs => (extra_mem hs).2.le.trans (by norm_num))
    rw [map_sub]
    exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans (by norm_num [rowError,epsilon]))
  · change |oriented o A n F (stripDeleted (leftMass o n) (119/1000))
      (-signed (scalar (rightMass o n) Spline.g))| ≤ _
    rw [stripDeleted]
    refine le_trans (he.neg (by norm_num) (adjusted_degree _ _ _) (scalar_degree _ _)
      (adjusted_growth hw _ _) ((unit_growth (scalar_unit _ (fun s => (Spline.bounds s).1))).enlarge
        zero_le_one (by decide) le_rfl) ?_) hm
    intro S hs
    have hx := spline_mem hs
    constructor <;> linarith only [ht,hx.1,hx.2]
  · rw [majorSmooth,stripMajor]
    exact (h.reverse o (h.toWorking.grows (majorX_growth hw _ _ _) (by decide)
      (by norm_num) (by norm_num)) (envelope_growth hv (by have := h.size; omega))
      (majorX_degree _ _ _ _) (fun _ hs =>
        (envelope_support (fun P _ => hv P) hs).le.trans inner_bound.1)).trans hm

end

end OddGoldbach.Pattern.Degree

end PatternStripRows

section PatternReflect

/-!
# 半质量标记的取补换向

把 U 的标记在 inner 处切开。下部满足固定间隔的无符号比较；
上部取补以后，整个端点的奇偶符号成为带符号行所需的符号，
新标记质量位于 [1/2,1/2+margin]。若另一侧标记不少于 0.45，
就可使用扩展后的边缘规则。
-/

namespace OddGoldbach.Pattern.Degree

open Finset
open scoped Classical

noncomputable section

variable {o : Bool} {A n : ℕ} {F : Poly} {w : Poly → ℝ} {g : Test Poly}

/-- 取补前的上部无符号标记。 -/
def endMark (w : Poly → ℝ) : Test Poly := unsigned (coeff w inner (1/2))

/-- 取补后作为带符号行的标量权。 -/
def reflected (s : ℝ) : ℝ := (Set.Ico inner (1/2)).indicator (ramp (1/2)) (1-s)

/-- U 恰为这两条无符号标记之和。 -/
theorem U_two (hw : ∀ P, 0 ≤ w P) :
    U w = unsigned (coeff w 0 inner) + endMark w := by
  funext X
  rw [U,Pi.add_apply,endMark,unsigned,unsigned,unsigned,← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [coeff,coeff,scalar,scalar,scalar,← mul_add]
  have hs : 0 ≤ mass w S := sum_nonneg fun _ _ => hw _
  by_cases hu : mass w S < inner
  · rw [Set.indicator_of_mem (show mass w S ∈ Set.Ico (0:ℝ) inner from ⟨hs,hu⟩),
      Set.indicator_of_notMem (show mass w S ∉ Set.Ico inner (1/2) from fun h => hu.not_ge h.1), add_zero]
  rw [Set.indicator_of_notMem (show mass w S ∉ Set.Ico (0:ℝ) inner from fun h => hu h.2),
    zero_add]
  by_cases hh : mass w S < 1/2
  · rw [Set.indicator_of_mem (show mass w S ∈ Set.Ico inner (1/2) from ⟨not_lt.mp hu,hh⟩)]
  · rw [Set.indicator_of_notMem (show mass w S ∉ Set.Ico inner (1/2) from fun h => hh h.2),
      ramp_half_zero (not_lt.mp hh)]

/-- 取补变换精确恢复整体符号。 -/
theorem endMark_signed {X : Finset Poly} (hx : Good w X) :
    endMark w X = signed (scalar w reflected) X := by
  rw [endMark,unsigned_compl,signed,unsigned,mul_sum]
  refine sum_congr rfl fun S hs => ?_
  have ht := mem_powerset.mp hs
  rw [coeff,scalar,scalar,sign_sdiff ht,mass_sdiff w ht,hx.2,reflected,mul_assoc]

/-- 取补后的标量仍受二倍常数支配。 -/
theorem reflected_bound (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : |reflected s| ≤ 2 :=
  edge_ramp _ _ _ ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩

/-- 取补后的支撑至多到 0.501。 -/
theorem reflected_mem {s : ℝ} (hs : reflected s ≠ 0) :
    1/2 ≤ s ∧ s ≤ 501/1000 := by
  have hh : 1-s ∈ Set.Ico inner (1/2) := Set.mem_of_indicator_ne_zero hs
  have hu := hh.1
  unfold inner at hu
  constructor <;> linarith only [hu,hh.2,margin_bound.2]

/-- 边缘带的统一检验，一侧已经取补，另一侧至少为 0.45。 -/
theorem reflected_edge {s t : ℝ} (hs : reflected s ≠ 0)
    (ht : 45/100 ≤ t ∧ t ≤ 501/1000) :
    6 + margin ≤ 8*max s t + 5*min s t ∧
      max s t ≤ 501/1000 ∧ (max s t ≤ 1/2 ∨ 45/100 ≤ min s t) := by
  obtain ⟨hx,hy⟩ := reflected_mem hs
  exact ⟨(show 6+margin ≤ 8*s+5*t by linarith only [margin_bound.2,hx,ht.1]).trans
    (edge_weight _ _),max_le hy ht.2,Or.inr (le_min ((by norm_num : (45:ℝ)/100 ≤ 1/2).trans hx)
      ht.1)⟩

/-- 两个无符号上部标记均改成带符号边缘行。 -/
theorem Working.reflected_pair (h : Working A n F) (o : Bool) :
    |oriented o A n F (endMark (leftMass o n)) (endMark (rightMass o n))| ≤ rowError := by
  rw [h.supported o (fun _ => endMark_signed) (fun _ => endMark_signed)]
  refine (h.signedRows o).edge _ _ reflected_bound reflected_bound ?_
  intro s _ t _ hs ht
  exact reflected_edge hs ⟨(by norm_num : (45:ℝ)/100 ≤ 1/2).trans
    (reflected_mem ht).1,(reflected_mem ht).2⟩

/-- 只在第一侧取补，另一侧直接取大标记。 -/
theorem Working.reflected_far (h : Working A n F) (o : Bool) :
    |oriented o A n F (endMark (leftMass o n)) (Z (rightMass o n) (45/100) (1/2))| ≤ rowError := by
  rw [Supported.left (h.supported o) (fun _ => endMark_signed),Z_eq_neg,map_neg,abs_neg,coeff]
  refine (h.signedRows o).edge _ _ reflected_bound (edge_ramp _ _) ?_
  intro s _ t _ hs ht
  have hu := Set.mem_of_indicator_ne_zero ht
  exact reflected_edge hs ⟨hu.1,hu.2.le.trans (by norm_num)⟩

/-- U 的固定间隔部分无需任何带符号输入。 -/
theorem Working.short_mark (h : Working A n F) (o : Bool)
    (hg : Growth 16 (amplitude A) g) (hd : ByDegree g) :
    |oriented o A n F (unsigned (coeff (leftMass o n) 0 inner)) g| ≤ rowError :=
  h.control o (h.unit (coeff_unit (left_nonneg _ _) _ _)) hg hd
    (fun _ hs => (coeff_mem hs).2.le)

/-- U 的标量权为单位标记，包含半长端点。 -/
theorem ramp_scalar_unit (hw : ∀ P, 0 ≤ w P) (S : Finset Poly) :
    |scalar w (ramp (1/2)) S| ≤ 1 := by
  rw [scalar,abs_mul,show |sign S| = 1 by simp [sign,abs_pow],one_mul]
  exact ramp_unit (sum_nonneg fun _ _ => hw _)

/-- 双无符号 U 项。 -/
theorem Working.pure (h : Working A n F) (o : Bool) :
    |oriented o A n F (U (leftMass o n)) (U (rightMass o n))| ≤ epsilon := by
  have h₁ := h.short_mark o
    (h.grows ((unit_growth (ramp_scalar_unit (right_nonneg o n))).unsigned le_rfl zero_le_one)
      (by decide) zero_le_one (by norm_num)) (scalar_degree _ _).plain
  have h₂ := h.reverse o
    (h.grows ((unit_growth (coeff_unit (left_nonneg o n) inner (1/2))).unsigned le_rfl
      zero_le_one) (by decide) zero_le_one (by norm_num))
    (h.unit (coeff_unit (right_nonneg o n) 0 inner)) (coeff_degree _ _ _).plain
    (fun _ hs => (coeff_mem hs).2.le)
  rw [U_two (left_nonneg o n),map_add,LinearMap.add_apply]
  refine (abs_add_le _ _).trans ((add_le_add h₁ ?_).trans (by
    norm_num [rowError,epsilon] : rowError+(rowError+rowError) ≤ epsilon))
  rw [U_two (right_nonneg o n),map_add]
  exact (abs_add_le _ _).trans (add_le_add h₂ (h.reflected_pair o))

/-- U 对 H。先分开低于 0.45 的一段，再对其余部分按是否取补分组。 -/
theorem Finished.mixed (h : Finished A n F) (o : Bool) :
    |oriented o A n F (U (leftMass o n)) (H (rightMass o n))| ≤ epsilon := by
  have h₁ := h.half o (scalar_degree _ (ramp (1/2))) (coeff_degree _ (2471/10000) (45/100))
    (ramp_scalar_unit (left_nonneg o n)) (coeff_unit (right_nonneg o n) _ _)
    (fun S hs => le_of_not_gt fun hh =>
      hs (by rw [leftMass] at hh; rw [scalar,ramp_half_zero hh.le,mul_zero])) (fun _ hs => (coeff_mem hs).2.le)
  have h₂ := h.short_mark o (h.toWorking.grows (Z_growth (right_nonneg o n) (45/100) (1/2))
    (by decide) zero_le_one (by norm_num)) (Z_degree _ _ _)
  rw [H,Z_split _ (u := 45/100) (by norm_num) (by norm_num),map_add,Z_eq_neg,map_neg]
  refine (abs_add_le _ _).trans ((add_le_add ?_ ?_).trans (by
    norm_num [rowError,epsilon] : 6*rowError+(rowError+rowError) ≤ epsilon))
  · rw [abs_neg]
    exact h₁
  · rw [U_two (left_nonneg o n),map_add,LinearMap.add_apply]
    exact (abs_add_le _ _).trans (add_le_add h₂ (h.reflected_far o))

end

end OddGoldbach.Pattern.Degree

end PatternReflect

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternSignedBridge in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


open Finset
open scoped Classical
namespace OddGoldbach.Pattern.Degree
open OddGoldbach.Pattern.Grid
noncomputable section

variable {o : Bool} {A n : ℕ} {F : Poly} {a b l e t : ℝ}
    {i j : ℕ} {w : Poly → ℝ} {S R : Finset Poly}

theorem small_mark_zero (hw : Large w e R) (hl : 0 < l) :
    Z w l e R = 0 := by
  rw [Z_eq_neg,Pi.neg_apply,signed]
  suffices unsigned (coeff w l e) R = 0 by rw [this,mul_zero,neg_zero]
  apply sum_eq_zero
  intro S hs
  by_contra hn
  have ht := coeff_mem hn
  have hb := mass_lower hw (mem_powerset.mp hs)
  have h₀ : S.card ≠ 0 := by
    intro hh
    have h₁ := ht.1
    rw [card_eq_zero.mp hh] at h₁
    simp only [mass,sum_empty] at h₁
    linarith
  have h₁ : (1:ℝ) ≤ S.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h₀
  nlinarith [ht.1,ht.2]

theorem large_mark_zero (hx : Good w R) (hd : Large w t R) (ht : 1/4 < t)
    (ha : 0 < a) (hb : b ≤ 1/2) (he : 1 < a+2*t) : adjusted w a b R = 0 := by
  rw [adjusted_eq]
  by_cases hc : R.card = 2
  · norm_num [sign,hc]
  apply mul_eq_zero_of_right
  refine sum_eq_zero fun S hs => ?_
  by_contra hn
  have hs' := mem_powerset.mp hs
  have hh := coeff_mem hn
  have h₁ := mass_lower hd hs'
  have h₂ := mass_lower hd (show R \ S ⊆ R from sdiff_subset)
  rw [mass_sdiff w hs',hx.2] at h₂
  have hu : (S.card:ℝ) < 2 := by
    by_contra! h
    nlinarith [hh.2]
  have hv : ((R \ S).card:ℝ) < 2 := by
    by_contra! h
    nlinarith [hh.1]
  have hu' : S.card ≠ 0 := by
    intro h
    have hz : mass w S = 0 := by simp [card_eq_zero.mp h,mass]
    linarith [hh.1]
  have hv' : (R \ S).card ≠ 0 := by
    intro h
    have hz : mass w (R \ S) = 0 := by simp [card_eq_zero.mp h,mass]
    rw [mass_sdiff w hs',hx.2] at hz
    linarith [hh.2]
  have hp := card_sdiff_add_card_eq_card hs'
  norm_cast at hu hv
  omega

theorem Finished.zero_high (h : Finished A n F) (o : Bool)
    (ht : 1/4 < t) (ha : 0 < a) (hb : b ≤ 1/2) (hz : 1 < a+2*t)
    (hs : 4*t+margin ≤ 1+l) (hu : t+2*e+margin ≤ 1) :
    |oriented o A n F (Z (leftMass o n) a b) (Z (rightMass o n) l e)| ≤ epsilon := by
  have hm : e ≤ 45/100 := by linarith [margin_bound.1]
  have he := (h.signedRows o).erase.Z (G:=adjusted (leftMass o n) a b) (by linarith : 0 < t)
    (adjusted_degree _ a b) (adjusted_growth (left_nonneg o n) _ _) hs hu
  have hh : oriented o A n F (adjusted (leftMass o n) a b) (Z (rightMass o n) l e) =
      oriented o A n F (deleted (leftMass o n) t (adjusted (leftMass o n) a b))
        (Z (rightMass o n) l e) := by
    refine Supported.left (h.supported o) (fun R hx => ?_) _
    by_cases hd : Large (leftMass o n) t R
    · rw [deleted,ite_eq_left hd,large_mark_zero hx hd ht ha hb hz]
    · rw [deleted,ite_eq_right hd]
  have hp := ThroughHalf.Z (h.half o) (g:=coeff (leftMass o n) a b) (a:=l) hm (coeff_degree _ a b)
    (coeff_unit (left_nonneg o n) a b) (fun _ hx => (coeff_mem hx).2.le.trans hb)
  rw [← hh,adjusted,map_add,LinearMap.add_apply] at he
  have hh' : rowError+6*rowError ≤ epsilon := by norm_num [rowError,epsilon]
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp hp,abs_le.mp he,hh'])

theorem Working.zero_low (h : Working A n F) (o : Bool)
    (hl : 0 < l) (he : l < e) (h₁ : 4*e+margin ≤ 1+a) (h₂ : e+2*b+margin ≤ 1) :
    |oriented o A n F (Z (leftMass o n) a b) (Z (rightMass o n) l e)| ≤ epsilon := by
  have hz : oriented o A n F (Z (leftMass o n) a b) (Z (rightMass o n) l e) =
      oriented o A n F (Z (leftMass o n) a b) (deleted (rightMass o n) e (Z (rightMass o n) l e)) := by
    refine Supported.right (h.supported o) _ (fun R _ => ?_)
    by_cases hd : Large (rightMass o n) e R
    · rw [deleted,ite_eq_left hd,small_mark_zero hd hl]
    · rw [deleted,ite_eq_right hd]
  rw [hz]
  exact (h.erase_reverse o (hl.trans he) (Z_degree _ _ _)
    ((Z_growth (right_nonneg _ _) _ _).enlarge zero_le_one (by decide) (by norm_num)) h₁ h₂).trans
    (by norm_num [rowError,epsilon])

theorem Finished.discard (h : Finished A n F) (o : Bool) (hi : i < 95) (hj : j < 95)
    (ho : x j ≤ x i) (hs : Skip (cell i j)) :
    |oriented o A n F (row (leftMass o n) i) (col (rightMass o n) j)| ≤ epsilon := by
  have g : Geom i j := geometry (valid hi hj)
  have he : rowError ≤ epsilon := by norm_num [rowError,epsilon]
  have ht : Y (j+1) ≤ 1/2 := by linarith only [g.support,g.r_pos]
  unfold row col
  rcases hs with hr | ⟨h₁,h₂⟩ | h₃ | ⟨h₄,h₅⟩ | ⟨h₆,h₇,h₈⟩
  · exact (ho.not_gt hr).elim
  · refine ((h.signedRows o).direct.Zpair ?_ ?_).trans he
    · simpa only [cell,q_mul,q_add,q_D,Nat.cast_ofNat,X,Y] using unit_gap h₁
    · simpa only [cell,q_mul,q_add,q_D,Nat.cast_ofNat,X,Y] using unit_gap h₂
  · refine ((h.signedRows o).edge.Zpair ?_ g.b_half.le ht).trans he
    simpa only [cell,q_mul,q_add,q_D,Nat.cast_ofNat,X,Y,mul_one] using unit_gap h₃
  · refine h.zero_low o g.l_pos g.le_lt ?_ ?_
    · simpa only [cell,q_mul,q_add,q_D,Nat.cast_ofNat,X,Y] using unit_gap h₄
    · simpa only [cell,q_mul,q_add,q_D,Nat.cast_ofNat,X,Y] using unit_gap h₅
  · have hu : 100*margin ≤ q 1 := by norm_num [margin,q,Grid.D]
    have u₆ := grid_gap h₆
    have u₇ := grid_gap h₇
    have u₈ := grid_gap h₈
    simp only [cell,q_mul,q_add,q_D,Nat.cast_ofNat,mul_one] at u₆ u₇ u₈
    let t := min ((1+Y j)/4) (1-2*Y (j+1))-margin
    refine h.zero_high o (t:=t) ?_ g.a_pos g.b_half.le ?_ ?_ ?_
    all_goals
      have hv : 0 < q (y j) := g.l_pos
      have he' : q (y j) + q 1 ≤ q (y (j+1)) := by
        rw [← q_add]
        exact q_le (valid hi hj).2.2.2.2.1
      have h₀ : q 1 ≤ q (y j) := q_le (valid hi hj).2.2.2.1
      simp only [t,X,Y]
      rw [min_def]
      split <;> rename_i hm <;> linarith only [hm,u₆,u₇,u₈,hu,h₀,he',margin_bound.1]

/-- The same two samples in either order. -/
def observed (o : Bool) (A n : ℕ) (F : Poly) :=
  if o then actual (n/A) n F else (actual (n/A) n F).flip

structure Samples (o : Bool) (A n : ℕ) (F : Poly) : Prop where
  left : Ready (n/A) (leftDegree o n)
  right : Ready (n/A) (rightDegree o n)
  major : Dominates (observed o A n F)
  split : oriented o A n F = observed o A n F -
    productModel (n/A) (leftDegree o n) (rightDegree o n)
  guard : Guarded (rightMass o n) (scale (depth A+1)) (oriented o A n F)

theorem samples_of (h : Ready (n/A) n) (h' : Ready (n/A) (n-1)) (ha : 0 < A)
    (o : Bool) (F : Poly) : Samples o A n F := by
  have ht := depth_bound (n:=n) ha
  have ht' := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le n 1))
    (scale_pos (depth A+1)).le).trans ht
  cases o
  · refine ⟨h',h,Dominates.flip (actual_dominates (n/A) n F),discrepancy_flip _ _ _,?_⟩
    change Guarded _ _ (discrepancy (n/A) n F).flip
    rw [discrepancy_flip]
    exact Guarded.sub (actual_guarded_flip h F ht) (product_guarded h.n_pos ht)
  · exact ⟨h,h',actual_dominates _ _ _,rfl,
      Guarded.sub (actual_guarded h' F ht') (product_guarded h'.n_pos ht')⟩

theorem Finished.paid (h : Finished A n F) (u : Samples o A n F)
    (hi : i < 95) (hj : j < 95) (hk : ¬Skip (cell i j)) :
    |oriented o A n F (row (leftMass o n) i) (col (rightMass o n) j)| ≤
      Grid.budget (cell i j) + epsilon := by
  have g : Geom i j := geometry (valid hi hj)
  have hs := @h.supported o
  have hh := h.cell o (valid hi hj)
  rw [u.split] at hh hs ⊢
  have hr : Rectangle (leftMass o n) (rightMass o n) (observed o A n F)
      (productModel (n/A) (leftDegree o n) (rightDegree o n))
      (X i) (X (i+1)) (Y j) (Y (j+1)) (q (cell i j).dx) (q (cell i j).dy)
      (q (cell i j).r) epsilon :=
    ⟨hh.eraseY,hh.unsignedX,hh.eraseX,signed_cell u.left u.right hi hj g,
      hh.unsignedY,positive_cell u.left u.right hi hj hk g⟩
  exact (hr.bound hs u.major g).trans (add_le_add_left (cost_le (valid hi hj) hk) _)

theorem Finished.row_budget (h : Finished A n F) (u : Samples o A n F)
    (hi : i < 95) (hj : j < 95) (ho : x j ≤ x i) :
    |oriented o A n F (row (leftMass o n) i) (col (rightMass o n) j)| ≤
      Grid.budget (cell i j) + epsilon := by
  by_cases hk : Skip (cell i j)
  · exact (h.discard o hi hj ho hk).trans (le_add_of_nonneg_left (budget_nonneg _ _))
  exact h.paid u hi hj hk

theorem Finished.mid (h : Finished A n F) (u : ∀ o, Samples o A n F) (o : Bool) :
    |oriented o A n F (mainBand (leftMass o n)) (mainBand (rightMass o n))| ≤ 88/100 := by
  have hh (i : ℕ) (hi : i ∈ range 95) (j : ℕ) (hj : j ∈ range 95) :
      |oriented o A n F (row (leftMass o n) i) (row (rightMass o n) j)| ≤
        Grid.budget (cell i j) + Grid.budget (cell j i) + epsilon := by
    rcases le_total (x j) (x i) with he | he
    · exact (h.row_budget (u o) (mem_range.mp hi) (mem_range.mp hj) he).trans
        (add_le_add_left (le_add_of_nonneg_right (budget_nonneg _ _)) _)
    · have hh := h.row_budget (u (!o)) (mem_range.mp hj) (mem_range.mp hi) he
      rw [oriented_not,leftMass_not,rightMass_not] at hh
      exact hh.trans (add_le_add_left (le_add_of_nonneg_left (budget_nonneg _ _)) _)
  rw [mainBand_parts,map_sum,LinearMap.sum_apply,mainBand_parts]
  simp only [map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i hi =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum (hh i hi)))).trans ?_)
  have he : ∑ i ∈ range 95, ∑ j ∈ range 95, Grid.budget (cell j i) =
      43069411/100000000 := by rw [sum_comm,budget_total]
  simp only [sum_add_distrib,budget_total,he,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
  norm_num [epsilon]

theorem Finished.narrow (h : Finished A n F) (u : Samples o A n F) :
    |oriented o A n F (Pattern.strip (leftMass o n)) (near (rightMass o n))| ≤
      1/250 + 1/10000 := by
  have hs := @h.supported o
  have hh := h.strip o
  have hg := u.guard
  rw [u.split] at hh hs hg ⊢
  have he : epsilon/7 ≤ (1:ℝ)/10000/7 := by norm_num [epsilon]
  have ht : StripTests (leftMass o n) (rightMass o n) (observed o A n F)
      (productModel (n/A) (leftDegree o n) (rightDegree o n)) (depth A) (1/10000) :=
    ⟨hh.dropSmall.trans he,hh.edge.trans he,hh.unsignedX.trans he,hh.dropMain.trans he,
      hh.unsignedY.trans he,positive_strip u.left u.right _⟩
  exact ht.bound hs u.major (product_dominates _ _ _) (right_nonneg _ _) hg

theorem Finished.thin (h : Finished A n F) (u : Samples o A n F)
    (hb : 44/100 ≤ b) (hb' : b ≤ 1/2) :
    |oriented o A n F (Pattern.strip (leftMass o n)) (Z (rightMass o n) (2471/10000) b)| ≤
      1/200 := by
  have h₁ := h.zero_high o (t:=27/100) (a:=start) (b:=1/2) (e:=36/100) (l:=2471/10000)
    (by norm_num) (by norm_num [start,η]) le_rfl (by norm_num [start,η])
    (by linarith [margin_bound.2]) (by linarith [margin_bound.2])
  have h₂ := h.narrow u
  have h₃ := (h.signedRows o).edge.Zpair (a:=start) (l:=44/100) (b:=1/2)
    (by unfold start η; linarith [margin_bound.2]) le_rfl hb'
  change |oriented o A n F (Z (leftMass o n) start (1/2)) (Z (rightMass o n) (2471/10000) b)| ≤ _
  rw [Z_split _ (u:=36/100) (by norm_num : (2471:ℝ)/10000 ≤ 36/100) (by linarith),
    Z_split _ (u:=44/100) (by norm_num : (36:ℝ)/100 ≤ 44/100) hb,map_add,map_add]
  change |oriented o A n F (Z (leftMass o n) start (1/2)) (Z (rightMass o n) (36/100) (44/100))| ≤ _ at h₂
  refine (abs_add_le _ _).trans ((add_le_add h₁ ((abs_add_le _ _).trans (add_le_add h₂ h₃))).trans ?_)
  norm_num [epsilon,rowError]

theorem Finished.high (h : Finished A n F) (u : ∀ o, Samples o A n F) (o : Bool) :
    |oriented o A n F (H (leftMass o n)) (H (rightMass o n))| ≤ 89/100 := by
  have h₁ := h.mid u o
  have h₂ := h.thin (u o) (b:=1/2) (by norm_num) le_rfl
  have h₃ := h.thin (u (!o)) (b:=1/2-η) (by norm_num [η]) (by norm_num [η])
  rw [oriented_not,leftMass_not,rightMass_not] at h₃
  change |oriented o A n F (mainBand (leftMass o n)) (Pattern.strip (rightMass o n))| ≤ _ at h₃
  change |oriented o A n F (far (leftMass o n)) (far (rightMass o n))| ≤ _
  rw [far_parts,map_add,LinearMap.add_apply]
  refine (abs_add_le _ _).trans ((add_le_add ?_ h₂).trans (by norm_num :
    (88/100+1/200:ℝ)+1/200 ≤ 89/100))
  rw [far_parts,map_add]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₃)

end
end OddGoldbach.Pattern.Degree

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternSignedBridge in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


open Finset
open scoped Classical
namespace OddGoldbach.Pattern.Degree
open OddGoldbach.Pattern.Grid
noncomputable section

variable {o : Bool} {A n y d : ℕ} {F : Poly} {w : Poly → ℝ} {S R : Finset Poly}

-- A four-part exception can only occur next to a half-mass pair.
def quarterCut : ℝ := 1/4-1/10^21
def four (w : Poly → ℝ) : Test Poly := retain w quarterCut (fun X => if X.card=4 then 1 else 0)
def halfCount (w : Poly → ℝ) : Test Poly := fun X => half (mass w X)

theorem four_nonneg (w : Poly → ℝ) (R : Finset Poly) : 0 ≤ four w R ∧ four w R ≤ 1 := by
  simp only [four,retain]
  split_ifs <;> norm_num

theorem four_unit (w : Poly → ℝ) (R : Finset Poly) : |four w R| ≤ 1 := by
  rw [abs_of_nonneg (four_nonneg _ _).1]
  exact (four_nonneg _ _).2

theorem four_degree (d : ℝ) : ByDegree (four (normDeg d)) := by
  apply ByDegree.keep
  intro k x z h S
  simp only [card_map]

theorem halfCount_degree (d : ℝ) : ByDegree (halfCount (normDeg d)) := by
  intro k x z h S
  rw [halfCount,halfCount,relabel_mass d h]

theorem halfCount_unit (w : Poly → ℝ) (R : Finset Poly) : |halfCount w R| ≤ 1 := by
  unfold halfCount half
  split_ifs <;> norm_num

theorem halfCount_mem (w : Poly → ℝ) {R : Finset Poly} (h : halfCount w R ≠ 0) :
    mass w R ≤ 1/2 := by
  by_contra! he
  exact h (by rw [halfCount,half,ite_eq_right he.not_gt,ite_eq_right he.ne'])

def substitute (w : Poly → ℝ) : Test Poly :=
  1 - (1/3:ℝ) • (sign + unsigned (halfCount w)) + (2:ℝ) • four w

theorem substitute_eq (hx : Good w R) (hc : Large w quarterCut R) :
    single R = substitute w R := by
  have hh : 2 * unsigned (halfCount w) R = (2:ℝ)^R.card := unsigned_half hx.2
  have hpos := card_pos.mpr (nonempty_of_mass hx.2)
  have hle : R.card < 5 := by
    have ht := mass_lower hc (Subset.refl R)
    rw [hx.2] at ht
    unfold quarterCut at ht
    exact_mod_cast (show (R.card:ℝ) < 5 by linarith)
  simp only [substitute,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,
    four,retain_eq hc,single,sign]
  interval_cases h : R.card <;> norm_num [h] at hh ⊢ <;> linarith

theorem substitute_degree (d : ℝ) : ByDegree (single - substitute (normDeg d)) := by
  intro k x z h S
  simp only [Pi.sub_apply,single,substitute,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,
    card_map,sign,(halfCount_degree d).plain k x z h,four_degree d k x z h]

theorem substitute_growth (w : Poly → ℝ) : Growth 16 16 (single - substitute w) := by
  intro R
  have hh := ((unit_growth (halfCount_unit w)).unsigned le_rfl zero_le_one).enlarge
    zero_le_one (show 2 ≤ 16 by decide) (le_refl _) R
  have hv : |single R| ≤ 1 := by unfold single; split <;> norm_num
  have hs : |sign R| ≤ 1 := by simp [sign,abs_pow]
  simp only [Pi.sub_apply,substitute,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply]
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp hh,abs_le.mp hs,abs_le.mp hv,abs_le.mp (four_unit w R),color_one (by decide : 1 ≤ 16) R])

def pairWindow (w : Poly → ℝ) : Test Poly :=
  fun U => if mass w U ∈ Set.Ioc (inside 100000) (1/2) then 1 else 0

theorem four_price (hx : Good w R) :
    |four w R| ≤ retain w (1/100) (unsigned (pairWindow w)) R := by
  have hp : ∀ U, 0 ≤ pairWindow w U := fun U => by unfold pairWindow; split <;> norm_num
  have hn : 0 ≤ retain w (1/100) (unsigned (pairWindow w)) R := by
    rw [retain]
    split
    · exact sum_nonneg fun U _ => hp U
    · exact le_rfl
  by_cases hd : Large w quarterCut R ∧ R.card=4
  case neg =>
    suffices four w R = 0 by simpa only [this,abs_zero] using hn
    simp only [four,retain]
    split_ifs <;> tauto
  obtain ⟨hr,hc⟩ := hd
  have hh : Large w (1/100) R := hr.mono (by norm_num [quarterCut])
  rw [retain_eq hh,unsigned]
  have hx' (U : Finset Poly) (hu : U ⊆ R) (h₂ : U.card=2) (ht : mass w U ≤ 1/2) :
      |four w R| ≤ ∑ S ∈ R.powerset, pairWindow w S := by
    refine le_trans ?_ (single_le_sum (fun S _ => hp S) (mem_powerset.mpr hu))
    have ht' := mass_lower hr hu
    rw [h₂] at ht'
    have hm : mass w U ∈ Set.Ioc (inside 100000) (1/2) := by
      refine ⟨?_,ht⟩
      norm_num [quarterCut,inside,edgeWidth] at ht' ⊢
      linarith
    rw [pairWindow,ite_eq_left hm]
    exact four_unit _ _
  obtain ⟨S,hs,hS⟩ := exists_subset_card_eq (show 2 ≤ R.card by omega)
  rcases le_total (mass w S) (1/2) with he | he
  · exact hx' S hs hS he
  · exact hx' (R \ S) sdiff_subset (by rw [card_sdiff_of_subset hs]; omega)
      (by rw [mass_sdiff w hs,hx.2]; linarith)

theorem Ready.four_model (h : Ready y n) : |model y n (four (normDeg n))| ≤ 320000*edgeWidth 100000 := by
  have hn : (10:ℝ)^20 ≤ n := h.y_min.trans (Nat.cast_le.mpr h.lt.le)
  have hd : 400 ≤ n := by exact_mod_cast (show (400:ℝ) ≤ n by linarith)
  refine le_trans (model_abs (g:=retain (normDeg n) (1/100) (unsigned (pairWindow (normDeg n))))
    (fun _ hf => four_price (model_good h.n_pos hf))) ?_
  exact thin_mark_model (by decide) hd (one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) hn))
    (by intro S; unfold pairWindow; split <;> norm_num)
    (by intro S hs; exact Classical.byContradiction fun hn => hs (ite_eq_right hn)) y

def slide (s : ℝ) := Spline.g (3/8 + s/4)
def slid (w : Poly → ℝ) : Test Poly := -signed (scalar w slide)

theorem diff_slide (hw : Large w 0 S) (ha : S.card ≤ 3) (s : ℝ) :
    |diff w S slide s| ≤ diffCost S.card * ∏ i ∈ S, w i := by
  let v := fun i => w i/4
  have hv : Large v 0 S := fun i hi => div_nonneg (hw _ hi) (by norm_num)
  have he : diff w S slide s = diff v S Spline.g (3/8+s/4) := by
    refine sum_congr rfl fun T _ => ?_
    have hh : mass v T = mass w T / 4 := by rw [mass,mass,sum_div]
    rw [hh,slide,add_div s (mass w T),← add_assoc]
  rw [he]
  refine (spline_diff hv ha _).trans (mul_le_mul_of_nonneg_left ?_ (diffCost_nonneg _))
  exact prod_le_prod₀ (fun _ h => hv _ h) (fun i hi => div_le_self (hw i hi) (by norm_num))

theorem slide_right (hw : Large w 0 S) {s : ℝ} (hs : 44/100 ≤ s) :
    diff w S slide s = 0 := by
  refine sum_eq_zero fun T hT => ?_
  have hm := mass_nonneg hw (mem_powerset.mp hT)
  rw [slide,Spline.g_right (by linarith),mul_zero]

private theorem contribution_slide {w : Poly → ℝ} {X A : Finset Poly} {k : ℕ} {t : ℝ}
    (hw : Large w 0 X) (hA : A ⊆ X) :
    0 ≤ pickedWeight w k t A *
        ∑ U ∈ (X \ A).powerset, outerWeight w t U * sieve w (t/4) ((X \ A) \ U) :=
  mul_nonneg (pickedWeight_nonneg (hw.subset hA) _ _)
    (sum_nonneg fun U _ => mul_nonneg (outerWeight_nonneg _ _ U) (sieve_nonneg _ _ _))

theorem slide_picked {w : Poly → ℝ} {X A : Finset Poly} {t : ℝ} (h : Picked w X A t)
    (hw : Large w 0 X) (ht : 0 < t) :
    |slid w X| ≤ unsigned (layer w A.card t) X := by
  have hA := hw.subset h.subset
  rw [slid,Pi.neg_apply,abs_neg,abs_signed,unsigned_diff w _ h.subset,layer_eq]
  -- 右端只保留选中 A 的那一项，其他项均非负。
  refine le_trans ?_ (single_le_sum (fun B hB => contribution_slide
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
    exact diff_slide hA h.card _
  · rw [ite_eq_right (fun ht' => hm ht'.2),mul_zero,slide_right hA (le_of_not_gt hm),abs_zero]


theorem slid_bound {w : Poly → ℝ} {X : Finset Poly} {N : ℕ}
    (hw : Large w (scale (N+1)) X) : |slid w X| ≤ majorSmooth w N X := by
  have h₀ := hw.mono (scale_pos (N+1)).le
  obtain ⟨k,hk,A,hA,hk'⟩ := select_small hw
  refine (slide_picked hA h₀ (scale_pos k)).trans ?_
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
theorem slide_retain {w : Poly → ℝ} {X : Finset Poly} (hw : Large w 0 X) (N : ℕ) :
    |retain w (scale (N+1)) (slid w) X| ≤ majorSmooth w N X := by
  by_cases hd : Large w (scale (N+1)) X
  · rw [retain_eq hd]
    exact slid_bound hd
  · rw [retain,ite_eq_right hd,abs_zero]
    exact majorSmooth_nonneg hw N


def variation (s : ℝ) := (Set.Ico (0:ℝ) (2471/10000)).indicator (ramp (1/2)) s - 4*slide s

theorem variation_mem {s : ℝ} (hs : 0 ≤ s) (h : variation s ≠ 0) :
    1/100 ≤ s ∧ s < 27/100 := by
  constructor
  · by_contra! hu
    apply h
    rw [variation,Set.indicator_of_mem (show s ∈ Set.Ico (0:ℝ) (2471/10000) from
      ⟨hs,by linarith⟩),ramp_half_lt (by linarith),slide,Spline.g_middle (by linarith) (by linarith)]
    ring
  · by_contra! hu
    apply h
    rw [variation,Set.indicator_of_notMem (show s ∉ Set.Ico (0:ℝ) (2471/10000) from
      fun h => by linarith [h.2]),slide,Spline.g_right (by linarith)]
    ring

theorem variation_support (hw : ∀ i, 0 ≤ w i) (h : scalar w variation S ≠ 0) :
    1/100 ≤ mass w S ∧ mass w S < 27/100 :=
  variation_mem (sum_nonneg fun _ _ => hw _) (right_ne_zero_of_mul h)

theorem variation_growth (hw : ∀ i, 0 ≤ w i) : Growth 8 1 (scalar w variation) := by
  intro S
  rw [one_mul]
  by_cases h : scalar w variation S = 0
  · rw [h,abs_zero]
    exact le_trans zero_le_one (color_one (by decide) _)
  have hi := variation_support hw h
  have hc : 1 ≤ S.card := by
    by_contra! he
    have hm : mass w S = 0 := by simp [mass,card_eq_zero.mp (show S.card = 0 by omega)]
    linarith
  have hb : (8:ℝ) ≤ colors 8 S := by
    simpa only [colors,Nat.cast_ofNat,pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) hc
  have hm : mass w S ∈ Set.Icc (0:ℝ) 1 := by constructor <;> linarith
  rw [scalar,abs_mul,show |sign S| = 1 by simp [sign,abs_pow],one_mul,variation,slide]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [edge_ramp 0 (2471/10000) _ hm,(Spline.bounds (3/8 + mass w S/4)).1,hb]

theorem var_identity (w : Poly → ℝ) :
    L w = -signed (scalar w variation) + (4:ℝ) • slid w := by
  funext R
  simp only [L,Z,markedOn,Pi.neg_apply,Pi.smul_apply,Pi.add_apply,slid,signed,
    smul_eq_mul,unsigned,scalar,variation,mul_sub,sum_sub_distrib,
    show ∀ (S : Finset Poly), sign S * (4*slide (mass w S)) = 4*(sign S * slide (mass w S)) from
      fun S => by ring, ← mul_sum]
  ring

theorem four_deleted (hx : Good w R) : four w R = deleted w (251/1000) (four w) R := by
  by_cases hd : Large w (251/1000) R
  · have he : R.card ≠ 4 := by
      intro hc
      have ht := mass_lower hd (Subset.refl R)
      rw [hx.2,hc] at ht
      norm_num at ht
    rw [deleted,ite_eq_left hd]
    simp [four,retain,he]
  rw [deleted,ite_eq_right hd]

theorem Finished.error_term (h : Finished A n F) (o : Bool) :
    |oriented o A n F (four (leftMass o n)) (-signed (scalar (rightMass o n) variation))| ≤
      rowError := by
  rw [Supported.left (h.supported o) (fun _ => four_deleted)]
  refine (h.signedRows o).erase.neg (by norm_num) (four_degree _) (scalar_degree _ _)
    ((unit_growth (four_unit _)).enlarge zero_le_one (by decide) (by norm_num))
    (variation_growth (right_nonneg o n)) ?_
  intro S hs
  have hh := variation_support (right_nonneg o n) hs
  constructor <;> linarith [margin_bound.2]

theorem Finished.window (h : Finished A n F) (u : Samples o A n F) :
    |oriented o A n F (four (leftMass o n)) (slid (rightMass o n))| ≤ 1/100000 := by
  let w := leftMass o n
  let v := rightMass o n
  let prodM := productModel (n/A) (leftDegree o n) (rightDegree o n)
  let g := retain v (scale (depth A+1)) (slid v)
  let G := majorSmooth v (depth A)
  have hp (R : Finset Poly) : |four w R| ≤ four w R :=
    le_of_eq (abs_of_nonneg (four_nonneg _ _).1)
  have hv := right_nonneg o n
  have hg (R : Finset Poly) : |g R| ≤ G R :=
    slide_retain (fun P _ => hv P) _
  have hm : prodM (four w) G ≤ 320000 * edgeWidth 100000 * 40000000 := by
    rw [show prodM = productModel _ _ _ from rfl,product_apply]
    have hn : 0 ≤ model (n/A) (rightDegree o n) G := by
      rw [model_mean]
      exact mul_nonneg (by positivity) (mean_nonneg _ (fun S =>
        majorSmooth_nonneg (fun P _ => hv P) (depth A)) _)
    exact mul_le_mul ((le_abs_self _).trans u.left.four_model) (u.right.smooth _)
      hn (by norm_num [edgeWidth])
  have hu : |oriented o A n F (four w) G| ≤ rowError :=
    h.reverse o (h.unit (four_unit w)) (envelope_growth hv (by have := h.size; omega))
      (four_degree _) (fun _ hs =>
        (envelope_support (fun P _ => hv P) hs).le.trans inner_bound.1)
  have h₁ : |observed o A n F (four w) g| ≤ observed o A n F (four w) G :=
    u.major hp hg
  have h₂ : |prodM (four w) g| ≤ prodM (four w) G := product_dominates _ _ _ hp hg
  rw [u.guard]
  change |oriented o A n F (four w) g| ≤ _
  rw [u.split] at hu ⊢
  simp only [LinearMap.sub_apply] at hu ⊢
  refine (abs_sub _ _).trans ?_
  have hc : rowError + 2*(320000 * edgeWidth 100000 * 40000000) ≤ 1/100000 := by
    norm_num [rowError,epsilon,edgeWidth]
  unfold prodM at hm h₂
  linarith only [h₁,h₂,hm,(abs_le.mp hu).2,hc]

theorem Finished.four_low (h : Finished A n F) (u : Samples o A n F) :
    |oriented o A n F (four (leftMass o n)) (L (rightMass o n))| ≤ 1/10000 := by
  rw [var_identity,map_add,map_smul,smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact (add_le_add (h.error_term o)
    (mul_le_mul_of_nonneg_left (h.window u) (by norm_num))).trans (by norm_num [rowError,epsilon])

theorem Finished.single_low (h : Finished A n F) (u : Samples o A n F) :
    |oriented o A n F single (L (rightMass o n))| ≤ 1/1000 := by
  let w := leftMass o n
  let v := rightMass o n
  have hh : |oriented o A n F (deleted w quarterCut (single-substitute w)) (L v)| ≤ rowError :=
    (h.signedRows o).erase.Z (by norm_num [quarterCut]) (substitute_degree _) (substitute_growth w)
      (by norm_num [quarterCut,margin,q,Grid.D]) (by norm_num [quarterCut,margin,q,Grid.D])
  have h₀ : |oriented o A n F (1 : Test Poly) (L v)| ≤ 6*rowError := by
    rw [← empty_plain]
    exact ThroughHalf.Z (h.half o) (by norm_num) empty_degree empty_unit
      (fun S hs => by rw [empty_mass _ hs]; norm_num)
  have h₁ : |oriented o A n F sign (L v)| ≤ rowError := by
    rw [← empty_signed,L,Z_eq_neg,map_neg,abs_neg]
    refine (h.signedRows o).direct _ _ empty_degree (coeff_degree _ _ _)
      empty_unit (coeff_unit (right_nonneg _ _) _ _) ?_
    intro S T hs ht
    have hx := empty_mass w hs
    have hy := coeff_mem ht
    unfold w at hx
    constructor <;> linarith only [hx,hy.1,hy.2,margin_bound.2]
  have h₂ : |oriented o A n F (unsigned (halfCount w)) (L v)| ≤ 6*rowError :=
    ThroughHalf.Z (h.half o) (by norm_num) (halfCount_degree _) (halfCount_unit w)
      (fun _ => halfCount_mem w)
  have h₃ := h.four_low u
  change |oriented o A n F (four w) (L v)| ≤ _ at h₃
  rw [Supported.replace (h.supported o) (f:=single) (f':=substitute w) (d:=quarterCut)
    (fun _ hx hd => substitute_eq hx hd)]
  change |oriented o A n F (substitute w) (L v) +
    oriented o A n F (deleted w quarterCut (single-substitute w)) (L v)| ≤ _
  simp only [substitute,map_add,LinearMap.add_apply,map_sub,LinearMap.sub_apply,map_smul,
    LinearMap.smul_apply,smul_eq_mul]
  unfold substitute at hh
  have hu : 10*rowError + 2/10000 ≤ 1/1000 := by norm_num [rowError,epsilon]
  exact abs_le.mpr (by constructor <;>
    linarith only [abs_le.mp hh,abs_le.mp h₀,abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃,hu])

end
end OddGoldbach.Pattern.Degree

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternSignedBridge in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

section PatternEndgame

/-!
# 从有限差值输入到相邻次数的素数对下界

一旦确认某个固定粗糙比例下的有限测试对所有充分大次数和任意首一目标成立，
正模型与模式组合的余量同时生效。这里用完整的有限奇异乘积作归一化，
因此直接给出 UniformLower，再由基础模块的换算得到 Mass 与其两个关联命题。
-/

namespace OddGoldbach.Pattern.Degree

open Filter

noncomputable section

theorem Finished.discrepancy_bound {A n : ℕ} {F : Poly} (u : Finished A n F)
    (us : ∀ o, Samples o A n F) (o : Bool) :
    |oriented o A n F single single| ≤ 9/10 := by
  have hh := single_pair_eq (u.supported o)
  have l₁ := u.single_low (us o)
  have l₂ := u.single_low (us (!o))
  have ll : |oriented o A n F (L (leftMass o n)) (L (rightMass o n))| ≤ rowError := by
    unfold L
    exact (u.signedRows o).direct.Zpair (by linarith [margin_bound.2])
      (by linarith [margin_bound.2])
  have m₁ := u.mixed o
  have m₂ := u.mixed (!o)
  have hu := u.pure o
  have hi := u.high us o
  rw [oriented_not,rightMass_not,LinearMap.flip_apply] at l₂
  rw [oriented_not,leftMass_not,rightMass_not,LinearMap.flip_apply] at m₂
  norm_num [rowError,epsilon] at m₁ m₂ hu ll
  exact abs_le.mpr (by constructor <;>
    linarith only [hh,abs_le.mp l₁,abs_le.mp l₂,abs_le.mp ll,abs_le.mp m₁,abs_le.mp m₂,abs_le.mp hu,abs_le.mp hi])

theorem normalized_lower {A n : ℕ} {F : Poly} (h : Ready (n/A) n) (h' : Ready (n/A) (n-1))
    (hF : monicAt n F) (u : Finished A n F) : 1/20 ≤ normalized n F := by
  have us := fun o => samples_of h h' (show 0 < A by have := u.size; omega) o F
  have hh : |discrepancy (n/A) n F single single| ≤ 9/10 := u.discrepancy_bound us true
  rw [discrepancy,LinearMap.sub_apply,LinearMap.sub_apply] at hh
  rw [← actual_single h h' hF]
  linarith only [product_lower h h',(abs_le.mp hh).1]


/-- 目标 F 和次数 n 所需的全部有限测试，A 是粗糙比例的分母。 -/
def Check (A n : ℕ) (F : Poly) : Prop :=
  Finished A n F

/-- 所有解析估计最终只需在同一个足够大的固定 A 下成立。 -/
def Analytic : Prop :=
  ∃ A : ℕ, 2*10^24 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ F, monicAt n F → Check A n F

/-- 从任意充分大的固定比例选出一个可以同时使用的比例。 -/
theorem analytic_of_eventual
    (h : ∀ᶠ A : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ F, monicAt n F → Check A n F) :
    Analytic := by
  obtain ⟨A,ha,hA⟩ := ((eventually_ge_atTop (2*10^24:ℕ)).and h).exists
  exact ⟨A,ha,hA⟩

/-- 在邻接次数约定下直接得到 1/20 的归一化下界。 -/
theorem uniform_of_analytic (h : Analytic) : UniformLower (1/20) := by
  obtain ⟨A,ha,hA⟩ := h
  filter_upwards [ready_eventually ha,hA] with n hn htest
  intro F hF
  exact normalized_lower hn.1 hn.2 hF (htest F hF)

/-- 冻结命题所需的全体目标统一下界。 -/
theorem mass_of_analytic (h : Analytic) : Mass :=
  mass_of_normalized (by norm_num) (uniform_of_analytic h)

/-- A positive lower bound supplies adjacent monic witnesses. -/
theorem consequences (h : Analytic) : Witnesses := pairs_of_mass (mass_of_analytic h)

end

end OddGoldbach.Pattern.Degree

end PatternEndgame
section PatternSignedBridge

/-!
# 从四类带符号行估计到归一化下界

在两个尺度上同时应用无符号比较。对固定的大分母 A，先等次数大到覆盖
细网格，再对所有首一目标统一使用带符号行估计。最后只需选出一个 A。
-/

namespace OddGoldbach.Pattern.Degree

open Filter

noncomputable section

/-- 共同的充分大范围同时满足各类估计、支撑和整格精度要求。 -/
theorem corridor_of_signed (hs : SignedAnalytic) :
    ∀ᶠ A : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ F : Poly, monicAt n F → Corridor A n F := by
  have hu := unsigned_fixed (by decide : 1 ≤ 16) (show 0 ≤ inner by linarith [inner_bound.1])
    inner_bound.2 (show 0 < rowError by norm_num [rowError,epsilon])
  filter_upwards [eventually_ge_atTop (2*10^24:ℕ),hs,hu,fine_control] with A ha hr hu hf
  filter_upwards [hr,hu,hf,ready_eventually ha,eventually_ge_atTop (A^4+401)]
    with n hr hu hf hn hm F hF
  have hsup : Supported (normDeg n) (normDeg (n-1:ℕ)) (discrepancy (n/A) n F) := Supported.sub (actual_supported hn.1 hn.2 F)
    (product_supported (n/A) hn.1.n_pos hn.2.n_pos)
  refine Corridor.mk ⟨by omega,hr F hF,?_,?_⟩ (by omega) hn.1.y_pos ?_ ?_ (hf F hF)
  · intro o
    cases o
    · exact (hu F hF).2
    · exact (hu F hF).1
  · intro o
    cases o
    · exact hsup.flip
    · exact hsup
  · intro o
    unfold leftDegree
    split <;> omega
  · intro o
    have hh : A^4 ≤ leftDegree o n := by unfold leftDegree; split <;> omega
    exact one_div_le_one_div_of_le (by positivity : 0 < (A:ℝ)^4) (by exact_mod_cast hh)

/-- 带符号行估计推出全部组合条件。 -/
theorem analytic_of_signed (hs : SignedAnalytic) : Analytic := by
  apply analytic_of_eventual
  filter_upwards [corridor_of_signed hs] with A hA
  filter_upwards [hA] with n h F hF
  exact (h F hF).finished

/-- 带符号行估计推出所需的正比例下界。 -/
theorem mass_of_signed (hs : SignedAnalytic) : Mass :=
  mass_of_analytic (analytic_of_signed hs)

/-- 给出逐个目标的表示。 -/
theorem consequences_of_signed (hs : SignedAnalytic) : Witnesses :=
  consequences (analytic_of_signed hs)

end

end OddGoldbach.Pattern.Degree

end PatternSignedBridge

end
