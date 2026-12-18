import Conjectures.Goldbach.FfsumMass.PatternHalfShift
import Conjectures.Goldbach.FfsumMass.FFScreenError
import Conjectures.Goldbach.FfsumMass.FFRoughTools
import Conjectures.Goldbach.FfsumFloor
import Conjectures.Goldbach.FfsumMass.PatternSignedRows

section PatternHalfWindow

/-!
# 临界条带中的稀疏标记

删去含固定小因子的样本后，标记和未标记余部都避开次数不超过 d/200 的素点。
这使每层的独立模型密度不超过 (400/d)²。
条带中至多有 1+d/A⁴ 个整数次数，故总价至多 320000/A⁴。
-/

namespace FFSum.Pattern.Degree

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

end FFSum.Pattern.Degree

end PatternHalfWindow

section PatternWidthCost

/-!
# 半长条带的双端独立模型预算

主端点每个可用层有 (400/d)² 的密度界。
另一端点任意单位标记的子集和由二色矩控制。
两项相乘后仍保留 A⁻² 的节省。
-/

namespace FFSum.Pattern.Degree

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
theorem window_product (ha : 10000000 ≤ A) (hd : 400 ≤ d)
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
  have hn : (10000000:ℝ) ≤ A := by exact_mod_cast ha
  have h₀ : (0:ℝ) < A := by linarith
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10000000) hn 2
  rw [edgeWidth,rowError,epsilon]
  field_simp
  linarith only [hh]

end

end FFSum.Pattern.Degree

end PatternWidthCost

section PatternHalfOpen

/-!
# 补齐无符号半长端点

临界条带宽度为 A⁻⁴。保留的端点先删除小因子，再用反向的无符号测试控制
实测绝对值。临界条带包含恰好一半的平局，所有估计都允许在该处任意赋权。
-/

namespace FFSum.Pattern.Degree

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

end FFSum.Pattern.Degree

end PatternHalfOpen

section PatternBandRules

/-!
# 带符号区间规则

区间测试可以把两个全局负号消掉。直接带在较小质量侧取下端、较大质量侧取
上端。边缘带只需区间左端的线性组合，因为给大质量较大系数只会增大它。
-/

namespace FFSum.Pattern.Degree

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
theorem Direct.Zpair (h : Direct o A n F) (h₁ : 3*b+margin ≤ 1+l)
    (h₂ : 3*e+margin ≤ 1+a) :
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
      3*t + margin ≤ 1 + mass (rightMass o n) T ∧
      t + 2*mass (rightMass o n) T + margin ≤ 1) :
    |oriented o A n F (deleted (leftMass o n) t G) (-signed c)| ≤ rowError := by
  rw [map_neg,abs_neg]
  exact h _ _ _ ht hg hc hG hC hs

/-- 区间测试中两个删除条件分别由标记的下界和上界决定。 -/
theorem Erase.Z (h : Erase o A n F) (ht : 0 < t) (hg : ByDegree G)
    (hG : Growth 16 16 G) (h₁ : 3*t + margin ≤ 1 + a) (h₂ : t + 2*b + margin ≤ 1) :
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
    (hG : Growth 16 16 G) (h₁ : 3*t + margin ≤ 1 + a) (h₂ : t + 2*b + margin ≤ 1) :
    |oriented o A n F (Z (leftMass o n) a b) (deleted (rightMass o n) t G)| ≤
      rowError := by
  have he := (h.signedRows (!o)).erase.Z ht hg hG h₁ h₂
  rw [oriented_not,leftMass_not,rightMass_not] at he
  exact he

end

end FFSum.Pattern.Degree

end PatternBandRules

section PatternGridRows

/-!
# 中区整数网格的实际差值估计

每个严格几何条件都来自整数网格，故保有一单位的余量。
保留格先删 Y 的小因子，再插入 Y 的光滑平方；反向删 X 时，
Y 的标记上界变成原上界加两倍平方半径，仍满足同一余量。
-/

namespace FFSum.Pattern.Degree

open Finset Grid
open scoped Classical

noncomputable section

variable {o : Bool} {A n : ℕ} {F : Poly} {i j : ℕ} {p : Grid.Cell}

/-- 两个整数网格点严格不等，归一化后至少相差一单位。 -/
theorem unit_gap {i j : ℕ} (h : i < j) : q i + margin ≤ q j := by
  unfold margin
  rw [← q_add]
  exact q_le h

/-- 网格坐标中的严格上界转成带一单位的弱上界。 -/
theorem unit_gap_of_lt {i j : ℕ} (h : q i < q j) : q i + margin ≤ q j :=
  unit_gap (lt_of_not_ge fun he => h.not_ge (q_le he))

/-- 有向矩形的舍弃条件覆盖两种直接带。 -/
theorem Working.discard (h : Working A n F) (o : Bool) (hi : i < 22) (hj : j < 16)
    (hs : 3*X (i+1) < 1+Y j ∨ 6 < 8*X i+5*Y j) :
    |oriented o A n F (row (leftMass o n) i) (col (rightMass o n) j)| ≤ epsilon := by
  have g : Geom i j := by
    exact geometry (valid hi hj)
  have he : rowError ≤ epsilon := by norm_num [rowError,epsilon]
  unfold row col
  rcases hs with hs | hs
  · refine le_trans ((h.signedRows o).direct.Zpair ?_ ?_) he
    · have hh : q (3*x (i+1)) < q (Grid.D + y j) := by
        simpa only [q_mul,q_add,Nat.cast_ofNat,q_D,X,Y] using hs
      simpa only [q_mul,q_add,Nat.cast_ofNat,q_D,X,Y] using unit_gap_of_lt hh
    · have hh : q (3*y (j+1)) < q (Grid.D+x i) := by
        rw [q_mul,q_add,q_D,Nat.cast_ofNat]
        change 3*Y (j+1) < 1+X i
        linarith only [g.ea,g.ab,g.b_half]
      simpa only [q_mul,q_add,Nat.cast_ofNat,q_D,X,Y] using unit_gap_of_lt hh
  · refine le_trans ((h.signedRows o).edge.Zpair ?_ g.b_half.le
      (g.ea.le.trans (g.ab.le.trans g.b_half.le))) he
    have hh : q (6*Grid.D) < q (8*x i+5*y j) := by
      simpa only [q_mul,q_add,Nat.cast_ofNat,q_D,mul_one,X,Y] using hs
    simpa only [q_mul,q_add,Nat.cast_ofNat,q_D,mul_one,X,Y] using unit_gap_of_lt hh

/-- 把保留格的四个差值估计同时代入。 -/
theorem Working.cell (h : Working A n F) (o : Bool) (hv : Valid p) :
    CellInput (leftMass o n) (rightMass o n) (oriented o A n F)
      (q p.a) (q p.b) (q p.l) (q p.e) (q p.dx) (q p.dy) (q p.r) := by
  have g := geometry hv
  have hm : rowError ≤ epsilon/6 := by norm_num [rowError,epsilon]
  have he := g.ea.le.trans (g.ab.le.trans g.b_half.le)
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
    have hl' : margin ≤ q p.l := q_le hl
    have hx : q p.dx + 2*(q p.e+q p.r) + margin ≤ 1 := by
      simpa only [q_mul,q_add,q_D,Nat.cast_ofNat] using unit_gap hxe
    constructor
    · linarith only [ht.1,g.dx_a,g.ab,g.b_half,hl']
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

end FFSum.Pattern.Degree

end PatternGridRows

section PatternLowRows

/-!
# 低区行估计的代入

第一组标记直到 0.33，第二组直到 0.36。第二组中间带单因子的最大质量为
0.441，最不利的直接带差仍有 0.007。常数测试用空标记实现。
-/

namespace FFSum.Pattern.Degree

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
    |oriented o A n F (unsigned g) (Pattern.Z (rightMass o n) a b)| ≤ epsilon := by
  rw [Z_eq_neg,map_neg,abs_neg]
  exact (h hg (coeff_degree _ _ _) hu (coeff_unit (right_nonneg _ _) _ _) hm
    (fun _ hs => (coeff_mem hs).2.le.trans hb)).trans (by norm_num [rowError,epsilon])

/-- 空标记的带符号测试与第一段处在直接带。 -/
theorem Direct.empty_first (h : Direct o A n F) :
    |oriented o A n F sign (first (rightMass o n))| ≤ epsilon := by
  rw [← empty_signed,first,Z_eq_neg,map_neg,abs_neg]
  refine le_trans (h _ _ empty_degree (coeff_degree _ _ _) empty_unit
    (coeff_unit (right_nonneg _ _) _ _) ?_) (by norm_num [rowError,epsilon])
  intro S T hs ht
  have hx := empty_mass (leftMass o n) hs
  have hy := coeff_mem ht
  constructor <;> linarith only [hx,hy.1,hy.2,margin_bound.2]

/-- 更窄的单因子带与第二段仍处在直接带。 -/
theorem Direct.band_second (h : Direct o A n F) :
    |oriented o A n F (signed (oneBand (leftMass o n))) (second (rightMass o n))| ≤ epsilon := by
  rw [second,Z_eq_neg,map_neg,abs_neg]
  refine le_trans (h _ _ (oneBand_degree _) (coeff_degree _ _ _) (oneBand_unit _)
    (coeff_unit (right_nonneg _ _) _ _) ?_) (by norm_num [rowError,epsilon])
  intro S T hs ht
  have hx := oneBand_mem _ hs
  have hy := coeff_mem ht
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,margin_bound.2]

/-- 一个方向的全部低区替换和直接带。 -/
theorem Finished.low (h : Finished A n F) (o : Bool) :
    LowSide (leftMass o n) (rightMass o n) (oriented o A n F) epsilon := by
  have he := (h.signedRows o).erase
  have hd := (h.signedRows o).direct
  have hx : rowError ≤ epsilon := by norm_num [rowError,epsilon]
  have ht := margin_bound.2
  obtain ⟨h₀,h₁,h₂⟩ := low_growth (left_nonneg o n)
  refine ⟨?_,?_,hd.empty_first,?_,?_,?_,?_,?_,hd.band_second,?_,?_⟩
  · exact (he.Z (by norm_num) (first_degree _) h₀ (by linarith) (by linarith)).trans hx
  · rw [← empty_plain,first]
    exact ThroughHalf.Z (h.half o) (by norm_num) empty_degree empty_unit
      (fun S hs => by rw [empty_mass _ hs]; norm_num)
  · exact ThroughHalf.Z (h.half o) (by norm_num) (oneHalf_degree _) (oneHalf_unit _)
      (fun _ => oneHalf_mem _)
  · exact (he.Z (by norm_num) (second_degree _) h₁ (by linarith) (by linarith)).trans hx
  · rw [← empty_plain,second]
    exact ThroughHalf.Z (h.half o) (by norm_num) empty_degree empty_unit
      (fun S hs => by rw [empty_mass _ hs]; norm_num)
  · exact ThroughHalf.Z (h.half o) (by norm_num) (oneHalf_degree _) (oneHalf_unit _)
      (fun _ => oneHalf_mem _)
  · exact ThroughHalf.Z (h.half o) (by norm_num) (oneBand_degree _) (oneBand_unit _)
      (fun _ hs => (oneBand_mem _ hs).2.trans (by norm_num))
  · exact (he.Z (by norm_num) (tiny_degree _) h₂ (by linarith) (by linarith)).trans hx
  · exact (hd.Zpair (by linarith) (by linarith)).trans hx

end

end FFSum.Pattern.Degree

end PatternLowRows

section PatternStripRows

/-!
# 半质量旁的窄条带

光滑样条和低端修正分别使用一次半长混合测试。
其余三条带符号误差由删除或边缘规则给出。光滑包络的无符号误差可用
统一的固定半长间隔估计，无需随 A 改小这一间隔。
-/

namespace FFSum.Pattern.Degree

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
      (by norm_num) (by norm_num)) (envelope_growth hv h.size)
      (majorX_degree _ _ _ _) (fun _ hs =>
        (envelope_support (fun P _ => hv P) hs).le.trans inner_bound.1)).trans hm

end

end FFSum.Pattern.Degree

end PatternStripRows

section PatternReflect

/-!
# 半质量标记的取补换向

把 U 的标记在 inner 处切开。下部满足固定间隔的无符号比较；
上部取补以后，整个端点的奇偶符号成为带符号行所需的符号，
新标记质量位于 [1/2,1/2+margin]。若另一侧标记不少于 0.45，
就可使用扩展后的边缘规则。
-/

namespace FFSum.Pattern.Degree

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
    |oriented o A n F (endMark (leftMass o n)) (far (rightMass o n))| ≤ rowError := by
  rw [Supported.left (h.supported o) (fun _ => endMark_signed),far,Z_eq_neg,map_neg,abs_neg,coeff]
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
  have h₁ := h.half o (scalar_degree _ (ramp (1/2))) (coeff_degree _ (36/100) (45/100))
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

end FFSum.Pattern.Degree

end PatternReflect

section FFSurvival

/-!
Bridge between the adjacent degree normalization, the two unequal
sieve depths, and the uniform lower bound for the number of pairs.
-/

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

open Filter

def trial (n : ℕ) : Set Poly := {P | ∃ i ≤ n/2, monicAt i P ∧ Irreducible P}

def trialWeight (n : ℕ) (F P : Poly) : ℝ :=
  1 - (if P ∣ F ∨ P ∉ trial (n-1) then 1 else 2 : ℝ) / 3^P.natDegree

def predicted (n : ℕ) (F : Poly) : ℝ :=
  ∏ P ∈ (polyBox n).filter (fun P => P ∈ trial n), trialWeight n F P

def publicWeight : ℕ → Poly → ℝ := by
  classical
  exact
    let M := fun (j : ℕ) (P : Polynomial (ZMod 3)) => P.Monic ∧ P.natDegree = j
    let R := fun (n : ℕ) (H : Polynomial (ZMod 3)) =>
      {Q | M (n-1) Q ∧ Irreducible Q ∧ Irreducible (H-Q)}
    let D := fun (j : ℕ) => {P | ∃ i ≤ j / 2, M i P ∧ Irreducible P}
    let W := fun (n : ℕ) (H : Polynomial (ZMod 3)) =>
      ∏ P ∈ (((Finset.univ : Finset (Fin (n+1) → ZMod 3)).image (fun a => ∑ i : Fin (n+1), Polynomial.monomial i.val (a i))).filter (fun P => P ∈ D n)), (1 - (if P ∣ H ∨ P ∉ D (n-1) then 1 else 2 : ℝ) / 3^P.natDegree)
    W

theorem filter_irrel {α : Type} (p : α → Prop) (h k : DecidablePred p) :
    @Finset.filter α p h = @Finset.filter α p k := by rw [Subsingleton.elim h k]

theorem test_irrel (p : Prop) (h k : Decidable p) :
    @ite ℝ p h = @ite ℝ p k := by rw [Subsingleton.elim h k]

theorem publicWeight_eq : publicWeight = predicted := by
  funext n F
  dsimp only [publicWeight, predicted, polyBox, trialWeight, trial, monicAt]
  congr!
  · exact filter_irrel _ _ _
  · exact test_irrel _ _ _

def Survival : Prop := (by
  classical
  exact
    let M := fun (j : ℕ) (P : Polynomial (ZMod 3)) => P.Monic ∧ P.natDegree = j
    let R := fun (n : ℕ) (H : Polynomial (ZMod 3)) =>
      {Q | M (n-1) Q ∧ Irreducible Q ∧ Irreducible (H-Q)}
    let D := fun (j : ℕ) => {P | ∃ i ≤ j / 2, M i P ∧ Irreducible P}
    let W := fun (n : ℕ) (H : Polynomial (ZMod 3)) =>
      ∏ P ∈ (((Finset.univ : Finset (Fin (n+1) → ZMod 3)).image (fun a => ∑ i : Fin (n+1), Polynomial.monomial i.val (a i))).filter (fun P => P ∈ D n)), (1 - (if P ∣ H ∨ P ∉ D (n-1) then 1 else 2 : ℝ) / 3^P.natDegree)
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ H, M n H →
    δ * 3^(n-1) * W n H ≤ ((R n H).ncard : ℝ))

def Ternary : Prop := (by
  classical
  exact
    let M := fun (j : ℕ) (P : Polynomial (ZMod 3)) => P.Monic ∧ P.natDegree = j
    ∃ N : ℕ, ∀ n ≥ N, ∀ H, M n H →
    ∃ P Q, M n P ∧ M (n-1) Q ∧ Irreducible P ∧ Irreducible Q ∧ H = P + Q)

theorem mem_trial {n : ℕ} {P : Poly} : P ∈ trial n ↔ P ∈ primeSet (n/2) := by
  rw [mem_primeSet]
  constructor
  · rintro ⟨i,h,⟨hm,hd⟩,hi⟩
    exact ⟨hm,hi,hd.le.trans h⟩
  · rintro ⟨hm,hi,hd⟩
    exact ⟨_,hd,⟨hm,rfl⟩,hi⟩

theorem trial_filter (n : ℕ) :
    (polyBox n).filter (fun P => P ∈ trial n) = primeSet (n/2) := by
  ext P
  rw [mem_filter,mem_polyBox,mem_trial]
  exact ⟨And.right,fun h => ⟨(mem_primeSet.mp h).2.2.trans (Nat.div_le_self _ _),h⟩⟩

theorem trialWeight_bounds (n : ℕ) (F P : Poly) (hp : 0 < P.natDegree) :
    0 < trialWeight n F P ∧ trialWeight n F P ≤ 1 := by
  unfold trialWeight
  have h := prime_norm hp
  refine ⟨?_,sub_le_self _ (by split <;> positivity)⟩
  rw [sub_pos, div_lt_iff₀ (by positivity), one_mul]
  split <;> linarith

theorem predicted_pos (n : ℕ) (F : Poly) : 0 < predicted n F := by
  rw [predicted,trial_filter]
  apply prod_pos
  intro P hP
  obtain ⟨hm,hi,_⟩ := mem_primeSet.mp hP
  exact (trialWeight_bounds n F P (prime_deg_pos hm hi)).1

theorem predicted_upper (n : ℕ) (F : Poly) : predicted n F ≤ avoid ((n-1)/2) F := by
  let s := primeSet ((n-1)/2)
  let t := primeSet (n/2)
  have hmono : s ⊆ t := primeSet_mono (by omega)
  have hsame : (∏ P ∈ s, trialWeight n F P) = avoid ((n-1)/2) F := by
    refine prod_congr rfl fun P hP => ?_
    have ht : P ∈ trial (n-1) := mem_trial.mpr hP
    simp [trialWeight,localWeight,ht]
  have hP (P : Poly) (h : P ∈ t \ s) :
      0 < trialWeight n F P ∧ trialWeight n F P ≤ 1 := by
    obtain ⟨hm,hi,_⟩ := mem_primeSet.mp (mem_sdiff.mp h).1
    exact trialWeight_bounds _ _ _ (prime_deg_pos hm hi)
  have hle := prod_le_one₀ (fun P h => (hP P h).1.le) (fun P h => (hP P h).2)
  have hpos : 0 ≤ avoid ((n-1)/2) F := by
    apply prod_nonneg
    intro P h
    obtain ⟨hm,hi,_⟩ := mem_primeSet.mp h
    exact (localWeight_pos _ _ (prime_deg_pos hm hi)).le
  rw [predicted,trial_filter,← prod_sdiff (f := trialWeight n F) hmono,hsame]
  exact mul_le_of_le_one_left hpos hle

theorem predicted_scaled (n : ℕ) (hn : 3 ≤ n) (F : Poly) :
    (n:ℝ)^2 * predicted n F ≤ 32/5 * singular n F := by
  let d := (n-1)/2
  have hd : 1 ≤ d := by unfold d; omega
  have hdn : d ≤ n := by unfold d; omega
  have hdim : (n:ℝ) ≤ 2*((d:ℝ)+1) := by exact_mod_cast (show n ≤ 2*(d+1) by unfold d; omega)
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hdim 2
  have hpos := predicted_pos n F
  calc
    _ ≤ (2*((d:ℝ)+1))^2 * avoid d F :=
      mul_le_mul hsq (predicted_upper n F) hpos.le (by positivity)
    _ = 4 * (avoid d F * ((d:ℝ)+1)^2) := by ring
    _ ≤ 4 * singular d F := mul_le_mul_of_nonneg_left (avoid_upper d F) (by norm_num)
    _ ≤ _ := by linarith only [singular_tail_lower hd hdn F]

theorem survival_of_uniform {c : ℝ} (hc : 0 < c) (h : UniformLower c) : Survival := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨5*c/32,by positivity,max 3 N,fun n hn F hm => ?_⟩
  have hn₃ := (le_max_left 3 N).trans hn
  have hn₀ : 0 < n := by omega
  have hu := (normalized_le_iff _ _ _).mp (hN n ((le_max_right ..).trans hn) F hm)
  change 5*c/32 * (3:ℝ)^(n-1) * publicWeight n F ≤
    (Set.ncard {A | monicAt (n-1) A ∧ Irreducible A ∧ Irreducible (F-A)} : ℝ)
  rw [← count_eq_ncard,publicWeight_eq]
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2 by positivity)
  calc
    _ = 5*c/32 * (3:ℝ)^(n-1) * ((n:ℝ)^2 * predicted n F) := by ring
    _ ≤ 5*c/32 * (3:ℝ)^(n-1) * (32/5 * singular n F) :=
      mul_le_mul_of_nonneg_left (predicted_scaled n hn₃ F) (by positivity)
    _ = c * ((3:ℝ)^(n-1)*singular n F) := by ring
    _ ≤ _ := hu
    _ ≤ _ := by
      rw [pow_two]
      have ht : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)

theorem mass_of_survival (h : Survival) : Mass := by
  obtain ⟨δ,hδ,N,hN⟩ := h
  obtain ⟨c,hc,hF⟩ := Conjectures.Goldbach.FfsumFloor
  refine ⟨δ*c, mul_pos hδ hc,max 3 N,fun n hn F hm => ?_⟩
  have h0 : c ≤ (n:ℝ)^2 * predicted n F := by
    rw [← publicWeight_eq]
    exact hF n ((le_max_left _ _).trans hn) F hm
  have h1 : δ*3^(n-1) * predicted n F ≤ (primePairCount n F : ℝ) := by
    rw [count_eq_ncard, ← publicWeight_eq]
    exact hN n ((le_max_right ..).trans hn) F hm
  have h2 := mul_le_mul_of_nonneg_right h0 (show 0 ≤ δ*3^(n-1) by positivity)
  have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (n:ℝ))
  rw [count_eq_ncard] at h3
  exact (show δ*c*3^(n-1) ≤ _ from (by linarith only [h2] : δ*c*3^(n-1) ≤
    (n:ℝ)^2 * (δ*3^(n-1) * predicted n F))).trans h3

theorem three_goals (h : 0 < liminf minRatio atTop) : Survival ∧ Mass ∧ Ternary := by
  obtain ⟨c,hc,hh⟩ := exists_between h
  have hs := survival_of_uniform (by positivity) (limit_to_normalized hc.le hh)
  have hm := mass_of_survival hs
  exact ⟨hs,hm,pairs_of_mass hm⟩


end
end FFSum

end FFSurvival

section PatternEndgame

/-!
# 从有限差值输入到相邻次数的素数对下界

一旦确认某个固定粗糙比例下的有限测试对所有充分大次数和任意首一目标成立，
正模型与模式组合的余量同时生效。这里用完整的有限奇异乘积作归一化，
因此直接给出 UniformLower，再由基础模块的换算得到 Mass 与其两个关联命题。
-/

namespace FFSum.Pattern.Degree

open Filter

noncomputable section

/-- 目标 F 和次数 n 所需的全部有限测试，A 是粗糙比例的分母。 -/
def Check (A n : ℕ) (F : Poly) : Prop :=
  Inputs (normDeg n) (normDeg (n-1:ℕ)) (discrepancy (n/A) n F) (depth A)

/-- 所有解析估计最终只需在同一个足够大的固定 A 下成立。 -/
def Analytic : Prop :=
  ∃ A : ℕ, 2*10^24 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ F, monicAt n F → Check A n F

/-- 从任意充分大的固定比例选出一个可以同时使用的比例。 -/
theorem analytic_of_eventual
    (h : ∀ᶠ A : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ F, monicAt n F → Check A n F) :
    Analytic := by
  obtain ⟨A,ha,hA⟩ := ((eventually_ge_atTop (2*10^24:ℕ)).and h).exists
  exact ⟨A,ha,hA⟩

/-- 在邻接次数约定下直接得到 1/6 的归一化下界。 -/
theorem uniform_of_analytic (h : Analytic) : UniformLower (1/6) := by
  obtain ⟨A,ha,hA⟩ := h
  filter_upwards [ready_eventually ha,hA] with n hn htest
  intro F hF
  exact normalized_lower hn.1 hn.2 hF (htest F hF) (depth_bound (by omega : 0 < A))

/-- 冻结命题所需的全体目标统一下界。 -/
theorem mass_of_analytic (h : Analytic) : Mass :=
  mass_of_normalized (by norm_num) (uniform_of_analytic h)

/-- 同一份解析输入也同时推出局部权下界与每个目标的表示。 -/
theorem consequences (h : Analytic) : Survival ∧ Mass ∧ Ternary := by
  have hm := mass_of_analytic h
  exact ⟨survival_of_uniform (by norm_num) (uniform_of_analytic h),hm,pairs_of_mass hm⟩

end

end FFSum.Pattern.Degree

end PatternEndgame

section PatternFinishInputs

/-!
# 用带符号行和半长测试补全最终组合输入

两端的方向要独立验证，尤其上部相邻两段相交时要把更大的质量放在
边缘规则的第一端。全部误差只需带符号规则给出的统一预算。
-/

namespace FFSum.Pattern.Degree

open Grid

noncomputable section

variable {A n : ℕ} {F : Poly}

/-- 单向的全部有限输入。 -/
theorem Finished.side (h : Finished A n F) (o : Bool) :
    SideInput (leftMass o n) (rightMass o n) (oriented o A n F) (depth A) := by
  have hm : rowError ≤ epsilon := by norm_num [rowError,epsilon]
  have ht := margin_bound.2
  refine ⟨h.low o,fun _ hi _ hj hs => h.discard o hi hj hs,
    fun _ hi _ hj _ _ => h.cell o (valid hi hj),h.strip o,?_,?_,h.mixed o⟩
  · unfold near gap
    exact ((h.signedRows o).direct.Zpair (by linarith) (by linarith)).trans hm
  · have he := (h.signedRows (!o)).edge.Zpair
      (a := 479/1000) (b := 1/2) (l := 44/100) (e := 479/1000)
      (by linarith) le_rfl (by norm_num)
    rw [oriented_not,leftMass_not,rightMass_not] at he
    exact he.trans hm

/-- 两个方向的替换和剩余对角项给出完整 Check。 -/
theorem Finished.check (h : Finished A n F) : Check A n F := by
  have hm : rowError ≤ epsilon := by norm_num [rowError,epsilon]
  have ht := margin_bound.2
  have hd := (h.signedRows true).direct
  refine ⟨h.side true,h.side false,?_,?_,?_,?_,?_,h.pure true⟩
  · exact (hd.Zpair (a := 0) (b := 33/100) (l := 0) (e := 33/100)
      (by linarith) (by linarith)).trans hm
  · exact (hd.Zpair (a := 33/100) (b := 36/100) (l := 33/100) (e := 36/100)
      (by linarith) (by linarith)).trans hm
  · exact (hd.Zpair (a := 36/100) (b := 44/100) (l := 36/100) (e := 44/100)
      (by linarith) (by linarith)).trans hm
  · exact (hd.Zpair (a := 44/100) (b := 479/1000) (l := 44/100) (e := 479/1000)
      (by linarith) (by linarith)).trans hm
  · exact ((h.signedRows true).edge.Zpair (a := 479/1000) (b := 1/2)
      (l := 479/1000) (e := 1/2) (by linarith) le_rfl le_rfl).trans hm

end

end FFSum.Pattern.Degree

end PatternFinishInputs

section PatternSignedBridge

/-!
# 从四类带符号行估计到归一化下界

在两个尺度上同时应用无符号比较。对固定的大分母 A，先等次数大到覆盖
细网格，再对所有首一目标统一使用带符号行估计。最后只需选出一个 A。
-/

namespace FFSum.Pattern.Degree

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
  exact (h F hF).finished.check

/-- 带符号行估计推出所需的正比例下界。 -/
theorem mass_of_signed (hs : SignedAnalytic) : Mass :=
  mass_of_analytic (analytic_of_signed hs)

/-- 同时给出质量存活、极限下界和逐个目标的表示。 -/
theorem consequences_of_signed (hs : SignedAnalytic) : Survival ∧ Mass ∧ Ternary :=
  consequences (analytic_of_signed hs)

end

end FFSum.Pattern.Degree

end PatternSignedBridge
