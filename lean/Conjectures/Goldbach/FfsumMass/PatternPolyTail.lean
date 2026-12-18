import Conjectures.Goldbach.FfsumMass.PatternBad
import Conjectures.Goldbach.FfsumMass.PatternProfile
import Conjectures.Goldbach.FfsumMass.FFBoxMeasure
import Conjectures.Goldbach.FfsumMass.PatternSignedRows
import Conjectures.Goldbach.FfsumMass.FFRoughTools

section PatternMarks

/-!
# 合并所有次数的无平方标记

总次数恰好等于标记次数和剩余次数之和。先在完整的标记盒中计算，
再利用标记系数的支撑限制筛预算。这样处理空标记和零次余因子无需例外。
-/

namespace FFSum.Pattern.Degree

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

noncomputable section

variable {y n d j i u A C : ℕ} {F X E : Poly} {L : ℝ} {a : Test Poly}

/-- 全部次数不超过 d 的粗糙无平方标记。 -/
def marks (y d : ℕ) : Finset Poly :=
  (roughBox y d).filter fun E => (normalizedFactors E).Nodup

/-- 标记盒中的精确条件。 -/
theorem mem_marks : E ∈ marks y d ↔ E.natDegree ≤ d ∧ E ∈ modelSet y E.natDegree := by
  rw [marks,mem_filter,mem_roughBox,mem_modelSet]
  tauto

/-- 标记次数分层。 -/
theorem marks_grade (y d : ℕ) (f : Poly → ℝ) :
    ∑ E ∈ marks y d, f E = ∑ i ∈ range (d+1), ∑ E ∈ modelSet y i, f E := by
  rw [marks,sum_filter,roughBox_grade]
  simp only [modelSet,sum_filter]

/-- 保留与目标多项式互素的全部标记。 -/
def kept (y d : ℕ) (F : Poly) : Finset Poly :=
  (marks y d).filter fun E => IsCoprime F E

/-- 只对非零标记施加次数上界。 -/
def Cutoff (y u : ℕ) (a : Test Poly) : Prop :=
  ∀ E ∈ modelSet y E.natDegree, a (factors E) ≠ 0 → E.natDegree ≤ u

/-- 从按质量给出的实际限制取整到标记的次数上界。 -/
theorem cutoff_of_mass {b : ℝ} (hd : 0 < d)
    (h : ∀ S, a S ≠ 0 → mass (normDeg d) S ≤ b) (y : ℕ) :
    Cutoff y ⌊b*d⌋₊ a := by
  intro E hE hn
  have ht := h _ hn
  rw [mass_sample d hE,div_le_iff₀ (by positivity)] at ht
  exact Nat.le_floor ht

/-- 无平方多项式的标记系数在粗糙盒中满足指数上界。 -/
theorem growth_monic (hg : Growth C L a) (hl : 0 ≤ L) (hc : 1 ≤ C)
    (ha : d/(y+1) ≤ A) (hE : E ∈ modelSet y d) :
    |a (factors E)| ≤ L*(C:ℝ)^A := by
  refine (hg _).trans (mul_le_mul_of_nonneg_left ?_ hl)
  exact pow_le_pow_right₀ (by exact_mod_cast hc : (1:ℝ) ≤ C)
    ((factor_cap (mem_filter.mp hE).1).trans ha)

/-- 标记盒内的统一指数上界。 -/
theorem growth_box (hg : Growth C L a) (hl : 0 ≤ L) (hc : 1 ≤ C)
    (ha : d/(y+1) ≤ A) (hE : E ∈ marks y d) :
    |a (factors E)| ≤ L*(C:ℝ)^A := by
  have ht := mem_marks.mp hE
  exact growth_monic hg hl hc ((Nat.div_le_div_right ht.1).trans ha) ht.2

/-- 在模型样本上取所有子集等价于在完整标记盒中取因子。 -/
theorem marks_divisors (hX : X ∈ modelSet y d) (a : Test Poly) :
    unsigned a (factors X) =
      ∑ E ∈ (marks y d).filter (· ∣ X), a (factors E) := by
  refine sum_bij' (fun S _ => S.val.prod) (fun E _ => factors E) ?_ ?_ ?_ ?_ ?_
  · intro S hs
    have ht := mem_powerset.mp hs
    have he := choice_product hX ht
    have hd : S.val.prod ∣ X := ⟨_,he.symm⟩
    have hb := divisor_box (mem_filter.mp hX).1 (factor_choice_monic ht) hd
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨hb,?_⟩,hd⟩
    rw [factor_choice ht]
    exact S.nodup
  · intro E h
    obtain ⟨hE,hd⟩ := mem_filter.mp h
    have hm := (mem_modelSet.mp (mem_marks.mp hE).2).1
    have hX' := (mem_modelSet.mp hX).1
    apply mem_powerset.mpr
    intro P hP
    obtain ⟨hp,hi,hpe⟩ := (mem_factors hm.ne_zero).mp hP
    exact (mem_factors hX'.ne_zero).mpr ⟨hp,hi,hpe.trans hd⟩
  · exact fun _ h => factors_choice (mem_powerset.mp h)
  · intro E h
    obtain ⟨hm,_,_,hc⟩ := mem_modelSet.mp (mem_marks.mp (mem_filter.mp h).1).2
    exact factors_prod hm hc
  · exact fun _ h => (congrArg a (factors_choice (mem_powerset.mp h))).symm

/-- 用目标代替一侧不改变端点互素性。 -/
theorem endpoint_coprime (F X : Poly) :
    IsCoprime (F-X) X ↔ IsCoprime F (F-X) := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨b,a-b,by linear_combination h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨a+b,a,by linear_combination h⟩

/-- 在实际样本中，与目标不互素的标记不可能出现。 -/
theorem kept_divisors (hX : X ∈ modelSet y d) (hc : IsCoprime F X) (a : Test Poly) :
    unsigned a (factors X) =
      ∑ E ∈ (kept y d F).filter (· ∣ X), a (factors E) := by
  rw [marks_divisors hX,kept,filter_filter]
  refine sum_congr (filter_congr fun E _ => ?_) fun _ _ => rfl
  exact ⟨fun h => ⟨hc.of_isCoprime_of_dvd_right h,h⟩,And.right⟩

/-- 即使实际样本有重复因子，所有可用标记的总数仍至多是二的 A 次幂。 -/
theorem kept_card (hX : monicAt d X) (ha : d/(y+1) ≤ A) (F : Poly) :
    ((kept y d F).filter (· ∣ X)).card ≤ 2^A := by
  refine (rough_divisors (a := y) hX.1.ne_zero ?_).trans
    (Nat.pow_le_pow_right (by omega) (by rw [hX.2]; exact ha))
  intro E h
  obtain ⟨hE,hx⟩ := mem_filter.mp h
  obtain ⟨hm,_,hr,_⟩ := mem_modelSet.mp (mem_marks.mp (mem_filter.mp hE).1).2
  exact ⟨hm,hx,hr⟩

end

end FFSum.Pattern.Degree

end PatternMarks

section PatternGrouped

/-!
# 槽位线性组合与插值权

给定次数型测试 g，构造粗糙多项式上的延拓。无平方样本上精确等于 g，
其余样本上仅需固定 A 后关于总次数的多项式界。每个有序长度的 k! 除数
在延拓及主项中完全相同，因而不会引入阶乘损失。
-/

namespace FFSum.Pattern.Degree

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

noncomputable section

/-- 每种长度允许一张任意实值次数列表。 -/
abbrev Column := ∀ k : ℕ, (Fin k → ℕ) → ℝ

/-- 按长度、次数列并除以长度阶乘求和。 -/
def group (y j A : ℕ) (f : Column) : ℝ :=
  ∑ k ∈ range (A+1), (∑ D ∈ lists y j k, f k D) / (k.factorial:ℝ)

variable {A y j k C : ℕ} {f g : Column} {D : Fin k → ℕ} {L : ℝ}

/-- 逐列相等得到合并后相等。 -/
theorem group_congr (h : ∀ k ≤ A, ∀ D ∈ lists y j k, f k D = g k D) :
    group y j A f = group y j A g :=
  sum_congr rfl fun k hk =>
    congrArg (· / (k.factorial:ℝ)) (sum_congr rfl (h k (Nat.le_of_lt_succ (mem_range.mp hk))))

/-- 正权重合并保序。 -/
theorem group_le (h : ∀ k ≤ A, ∀ D ∈ lists y j k, f k D ≤ g k D) :
    group y j A f ≤ group y j A g :=
  sum_le_sum fun _ hk =>
    div_le_div_of_nonneg_right (sum_le_sum (h _ (Nat.le_of_lt_succ (mem_range.mp hk)))) (by positivity)

/-- 合并后取绝对值可以逐列控制。 -/
theorem group_abs (f : Column) (y j A : ℕ) :
    |group y j A f| ≤ group y j A (fun k D => |f k D|) := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<k.factorial)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

/-- 合并保持加法。 -/
theorem group_add (f g : Column) (y j A : ℕ) :
    group y j A (fun k D => f k D + g k D) = group y j A f + group y j A g := by
  simp only [group,sum_add_distrib,add_div]

/-- 合并保持减法。 -/
theorem group_sub (f g : Column) (y j A : ℕ) :
    group y j A (fun k D => f k D - g k D) = group y j A f - group y j A g := by
  simp only [group,sum_sub_distrib,sub_div]

/-- 常数权重可以移出合并。 -/
theorem group_mul (c : ℝ) (f : Column) (y j A : ℕ) :
    group y j A (fun k D => c * f k D) = c * group y j A f := by
  simp only [group,← mul_sum,mul_div_assoc]

/-- 所有次数列及长度的总个数上界。 -/
theorem group_uniform (hL : 0 ≤ L) (h : ∀ k ≤ A, ∀ D ∈ lists y j k, f k D ≤ L) :
    group y j A f ≤ ((A:ℝ)+1) * ((j:ℝ)+1)^A * L := by
  have hp (k : ℕ) (hk : k ∈ range (A+1)) :
      (∑ D ∈ lists y j k, f k D)/(k.factorial:ℝ) ≤ ((j:ℝ)+1)^A * L := by
    have ha := Nat.le_of_lt_succ (mem_range.mp hk)
    have ht : ((lists y j k).card:ℝ) ≤ ((j:ℝ)+1)^A :=
      by exact_mod_cast (lists_card y j k).trans (Nat.pow_le_pow_right (by omega) ha)
    refine (div_le_div_of_nonneg_right (sum_le_sum (h k ha)) (by positivity)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (div_le_self (by positivity)
      (by exact_mod_cast Nat.factorial_pos k : 1 ≤ (k.factorial:ℝ))).trans
      (mul_le_mul_of_nonneg_right ht hL)
  refine (sum_le_sum hp).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,mul_assoc]

/-- 每列在固定乘积上的槽位数。 -/
def fiber (D : Fin k → ℕ) (Y : Poly) : ℕ :=
  ((slots D).filter (fun x => slotProduct x = Y)).card

/-- 用有序次数列给粗糙样本定义的延拓权。 -/
def packed (y j A : ℕ) (g : Test Poly) (Y : Poly) : ℝ :=
  group y j A (fun _ D => profile g D * (fiber D Y:ℝ))

/-- 延拓权的全部求和公式。 -/
theorem packed_sum (y j A : ℕ) (g : Test Poly) (w : Poly → ℝ) :
    (∑ Y ∈ (monics j).filter (rough y), packed y j A g Y * w Y) =
    group y j A (fun _ D => profile g D * ∑ x ∈ slots D, w (slotProduct x)) := by
  unfold packed group
  simp only [sum_mul,div_mul_eq_mul_div]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_div]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun D hd => ?_
  have hm (x : Fin k → Poly) (hx : x ∈ slots D) := slot_sample hd hx
  rw [← sum_fiberwise_of_maps_to (g := slotProduct) hm,mul_sum]
  refine sum_congr rfl fun Y _ => ?_
  rw [sum_congr rfl (g := fun _ => w Y) (fun _ h => congrArg w (mem_filter.mp h).2),
    sum_const,nsmul_eq_mul,fiber,mul_assoc]

/-- 延拓在无平方样本上精确地恢复原始次数型测试。 -/
theorem packed_model {g : Test Poly} (hg : ByDegree g) (ha : j/(y+1) ≤ A)
    {Y : Poly} (hY : Y ∈ modelSet y j) : packed y j A g Y = g (factors Y) := by
  let w (P : Poly) := if Y = P then (1:ℝ) else 0
  have hp : Y ∈ (monics j).filter (rough y) := (mem_filter.mp hY).1
  have hs (P : Poly) (he : w P ≠ 0) : P = Y := by
    exact (Classical.byContradiction fun h => he (ite_eq_right (Ne.symm h)))
  calc
    _ = ∑ P ∈ (monics j).filter (rough y), packed y j A g P * w P := by
      simp [w,hp]
    _ = _ := by
      rw [packed_sum]
      have he : (∑ P ∈ modelSet y j, g (factors P) * w P) = g (factors Y) := by simp [w,hY]
      rw [← he,← ordered_total ha]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_ordered]
      congr 1
      refine sum_congr rfl fun D hd => ?_
      dsimp only
      rw [mul_sum,sum_filter]
      refine sum_congr rfl fun x hx => ?_
      by_cases h : w (slotProduct x) = 0
      · simp [h]
      have hp' : slotProduct x ∈ modelSet y j := (hs _ h).symm ▸ hY
      have hi := injective_of_model hx hp'
      have ho : x ∈ ordered y j k :=
        mem_filter.mpr ⟨mem_biUnion.mpr ⟨D,hd,hx⟩,hi⟩
      rw [ite_eq_left hi,profile_eq hg hx hi,(ordered_info ho).2.1]

/-- 每个槽位均在该乘积的素因子支撑中。 -/
theorem fiber_bound {Y : Poly} (hy : Y ∈ (monics j).filter (rough y)) (D : Fin k → ℕ) :
    fiber D Y ≤ (j+1)^k := by
  have hs : (slots D).filter (fun x => slotProduct x = Y) ⊆
      Fintype.piFinset (fun _ : Fin k => factors Y) := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    apply Fintype.mem_piFinset.mpr
    intro i
    rw [← he,factors,slot_normalized hx]
    exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨i,by simp,rfl⟩)
  refine (card_le_card hs).trans ?_
  rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
  exact Nat.pow_le_pow_left ((factor_cap hy).trans
    ((Nat.div_le_self _ _).trans (Nat.le_succ _))) _

/-- 延拓权在包含重复因子的整个支撑上只需粗略的多项式上界。 -/
theorem packed_bound {g : Test Poly} (hg : Growth C L g) (hl : 0 ≤ L) (hc : 1 ≤ C)
    {Y : Poly} (hY : Y ∈ (monics j).filter (rough y)) (A : ℕ) :
    |packed y j A g Y| ≤ ((A:ℝ)+1)*((j:ℝ)+1)^A * (L*(C:ℝ)^A*((j:ℝ)+1)^A) := by
  refine (group_abs _ y j A).trans (group_uniform (by positivity) ?_)
  intro k hk D _
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (fiber D Y))]
  have he := (profile_bound hg hl D).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast hc : (1:ℝ) ≤ C) hk) hl)
  have hx := (fiber_bound hY D).trans (Nat.pow_le_pow_right (by omega) hk)
  exact mul_le_mul he (by exact_mod_cast hx) (by positivity) (by positivity)

end

end FFSum.Pattern.Degree

end PatternGrouped

section PatternAdjacent

/-!
# 长短端的统一槽位约束

把任意一侧当成带标记的端点 X，另一侧 Y 由完整素因子组给出。
若 Y 较长，两个首项自动相消，只需限制 Y 的次首项系数；
若 Y 较短，X 自动具有指定的首项与次数。
-/

namespace FFSum.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

/-- 总次数 n，带标记端次数 d，完整槽位端次数 j，额外首位数 l。 -/
def Adjacent (n d j l : ℕ) : Prop :=
  (d = n ∧ j = n-1 ∧ l = 0) ∨ (d = n-1 ∧ j = n ∧ l = 1)

variable {F X Y E : Poly} {n d j l k y : ℕ}

/-- 相同首项次数的两个多项式相减时，次首项给出唯一的额外条件。 -/
theorem next_iff (hn : 0 < n) (hf : monicAt n F) (hy : monicAt n Y) :
    monicAt (n-1) (F-Y) ↔ Y.nextCoeff = F.nextCoeff - 1 := by
  have hd := IsMonicOfDegree.natDegree_sub_lt hn.ne'
    (show IsMonicOfDegree F n from ⟨hf.2,hf.1⟩)
    (show IsMonicOfDegree Y n from ⟨hy.2,hy.1⟩)
  have he : monicAt (n-1) (F-Y) ↔ IsMonicOfDegree (F-Y) (n-1) :=
    ⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.2,h.1⟩⟩
  rw [he,isMonicOfDegree_iff,and_iff_right (by omega),coeff_sub,
    nextCoeff_of_natDegree_pos (show 0 < Y.natDegree by rw [hy.2]; exact hn),
    nextCoeff_of_natDegree_pos (show 0 < F.natDegree by rw [hf.2]; exact hn),hy.2,hf.2]
  constructor <;> intro h <;> linear_combination -h

/-- 统一说法，直接用于指定槽位的筛法。 -/
theorem Adjacent.monic_iff (h : Adjacent n d j l) (hn : 0 < n) (hf : monicAt n F)
    (hy : monicAt j Y) : monicAt d (F-Y) ↔ l = 0 ∨ Y.nextCoeff = F.nextCoeff - 1 := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact iff_of_true (other_degree hn hf hy) (Or.inl rfl)
  · simpa only [one_ne_zero,false_or] using next_iff hn hf hy

/-- 两个次数在 n−1 至 n 之间。 -/
theorem Adjacent.range (h : Adjacent n d j l) :
    n-1 ≤ d ∧ d ≤ n ∧ n-1 ≤ j ∧ j ≤ n ∧ l ≤ 1 := by
  unfold Adjacent at h
  omega

/-- 筛法使用的额外因子 3ˡ 恰好抵消两种方向的分母差异。 -/
theorem Adjacent.shift (h : Adjacent n d j l) (hn : 0 < n) :
    n-1+l = j := by unfold Adjacent at h; omega

/-- 归一化的次数乘积不依赖标记的是哪一端。 -/
theorem Adjacent.total (h : Adjacent n d j l) : (n:ℝ) * (n-1:ℕ) = d * (j:ℝ) := by
  rcases h with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  · rfl
  · exact mul_comm _ _

/-- 以完整端多项式为下标的实际支撑。 -/
def sampleSet (y d j : ℕ) (F : Poly) : Finset Poly :=
  (modelSet y j).filter fun Y => F-Y ∈ modelSet y d ∧ IsCoprime (F-Y) Y

/-- 以完整端多项式为下标的实际加权和。 -/
def sampleValue (y n d j : ℕ) (F : Poly) (f g : Test Poly) : ℝ :=
  unitWeight n F * ∑ Y ∈ sampleSet y d j F, f (factors (F-Y)) * g (factors Y)

/-- 长端标记时，与原定义相同。 -/
theorem sample_long (y n : ℕ) (F : Poly) (f g : Test Poly) :
    sampleValue y n n (n-1) F f g = actual y n F f g := (actual_apply _ _ _ _ _).symm

/-- 短端标记时，用减法对合换元。 -/
theorem sample_short (y n : ℕ) (F : Poly) (f g : Test Poly) :
    sampleValue y n (n-1) n F f g = actual y n F g f := by
  rw [sampleValue,actual_apply]
  refine congrArg (_ * ·) (sum_bij' (fun Y _ => F-Y) (fun Q _ => F-Q) ?_ ?_
    (fun _ _ => sub_sub_cancel _ _) (fun _ _ => sub_sub_cancel _ _) ?_)
  · intro Y hY
    obtain ⟨hy,hq,hc⟩ := mem_filter.mp hY
    rw [mem_actual,sub_sub_cancel]
    exact ⟨hq,hy,hc.symm⟩
  · intro Q hQ
    obtain ⟨hq,hy,hc⟩ := mem_actual.mp hQ
    rw [sampleSet,mem_filter,sub_sub_cancel]
    exact ⟨hy,hq,hc.symm⟩
  · intro Y _
    rw [sub_sub_cancel,mul_comm]

/-- 指定带标记端的粗糙同余条件，暂不排除重因子与公共因子。 -/
def rowEvent (y d : ℕ) (F E Y : Poly) : Prop :=
  monicAt d (F-Y) ∧ rough y (F-Y) ∧ E ∣ F-Y

/-- 实际同余条件与已有分块槽位筛法完全一致。 -/
theorem Adjacent.sifted (h : Adjacent n d j l) (hn : 0 < n) (hf : monicAt n F)
    {D : Fin k → ℕ} (hd : (∑ i, D i) = j) (y : ℕ) (E : Poly) :
    (slots D).filter (fun x => rowEvent y d F E (slotProduct x)) =
      siftedSlots D E F l (F.nextCoeff-1) y := by
  rw [siftedSlots,specified,filter_filter]
  refine filter_congr fun x hx => ?_
  have ht := slot_degree hx
  rw [hd] at ht
  rw [rowEvent,h.monic_iff hn hf ht]
  tauto

end

end FFSum.Pattern.Degree

end PatternAdjacent

section PatternSlotTransfer

/-!
# 指定标记的无符号比较

标记 E 固定后，在互素类全体和局部同余类上分别用次数列延拓权。
主项里的相对误差只对延拓权的绝对值版本计费。非主特征项保留
平方根因子，允许多项式损失。
-/

namespace FFSum.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

variable {y n d j l A C k e : ℕ} {F E : Poly} {L : ℝ} {g : Test Poly}

/-- 主特征的系数。 -/
def mainCoeff (y l : ℕ) (F E : Poly) : ℝ :=
  singular y F * euler y / ((phi E:ℝ)*3^l)

/-- 带标记的粗糙端点对，按完整端点延拓权求和。 -/
def sift (y d j A : ℕ) (F E : Poly) (g : Test Poly) : ℝ :=
  ∑ Y ∈ (rawSet y j).filter (rowEvent y d F E), packed y j A g Y

/-- 完整端点与标记互素时的参考和。 -/
def units (y j A : ℕ) (E : Poly) (g : Test Poly) : ℝ :=
  ∑ Y ∈ (rawSet y j).filter (fun Y => IsCoprime E Y), packed y j A g Y

/-- 将粗糙端点的任意筛选重新写为有序槽位积分。 -/
theorem packed_count (y j A : ℕ) (g : Test Poly) (p : Poly → Prop) :
    (∑ Y ∈ (rawSet y j).filter p, packed y j A g Y) =
      group y j A (fun _ D => profile g D *
        (((slots D).filter fun x => p (slotProduct x)).card:ℝ)) := by
  have h := packed_sum y j A g (fun Y => if p Y then 1 else 0)
  simpa only [mul_ite,mul_one,mul_zero,← sum_filter,sum_const,nsmul_eq_mul,rawSet] using h

/-- 把参考和写成单位槽位积分。 -/
theorem units_eq (y j A : ℕ) (E : Poly) (g : Test Poly) :
    units y j A E g =
      group y j A (fun _ D => profile g D * ((unitSlots D E).card:ℝ)) := by
  rw [units,packed_count]
  refine group_congr fun _ _ D _ => ?_
  rw [unitSlots,filter_congr (fun x (_ : x ∈ slots D) =>
    (isCoprime_comm : IsCoprime E (slotProduct x) ↔ _))]

/-- 以带局部约束的槽位积分表示筛选和。 -/
theorem sift_eq (h : Adjacent n d j l) (hn : 0 < n) (hf : monicAt n F)
    (y A : ℕ) (E : Poly) (g : Test Poly) :
    sift y d j A F E g = group y j A (fun _ D => profile g D *
      ((siftedSlots D E F l (F.nextCoeff-1) y).card:ℝ)) := by
  rw [sift,packed_count]
  refine group_congr fun _ _ D hd => ?_
  rw [h.sifted hn hf (mem_lists.mp hd).2]

/-- 非主项中允许损失的固定次数多项式。 -/
def slotLoss (A C n : ℕ) (L : ℝ) : ℝ :=
  ((A:ℝ)+1)*((n:ℝ)+1)^A * (L*(C:ℝ)^A * ((1+((n:ℝ)+2)*2) * (3*n+10)^A))

/-- 单个槽位列的筛法估计，主项相对误差留在列内。 -/
theorem column_transfer (h : Adjacent n d j l)
    (hy : 1 ≤ y) (hm : E.Monic) (he : rough y E) (hc : IsCoprime F E)
    (g : Test Poly) {t : ℕ} {D : Fin t → ℕ} (hd : D ∈ lists y j t) (k : ℕ) :
    |profile g D * ((siftedSlots D E F l (F.nextCoeff-1) y).card:ℝ) -
      mainCoeff y l F E * (profile g D * (unitSlots D E).card)| ≤
    (mainCoeff y l F E * sieveRate k) *
      (profile (fun S => |g S|) D * (unitSlots D E).card) +
      |profile g D| * ((1+((y:ℝ)+2)*2) * 3^(budget y k+1) * uniformSlotError D E l y k) := by
  have ht := sifted_slots_bound hm hc hy he h.range.2.2.2.2
    (F.nextCoeff-1) D (mem_lists.mp hd).1 k
  rw [mul_left_comm (mainCoeff y l F E),← mul_sub,abs_mul,← profile_abs]
  unfold mainCoeff slotMain sieveRate at *
  rw [sieveError] at ht
  convert mul_le_mul_of_nonneg_left ht (abs_nonneg (profile g D)) using 1 <;>
    congr 2 <;> ring

/-- 统一压低单列特征误差时，允许长度等于 A。 -/
theorem column_loss (h : Adjacent n d j l) (hn : y ≤ n)
    (he : E.natDegree ≤ n) (hb : budget y k ≤ n)
    (hg : Growth C L g) (hl : 0 ≤ L) (hc : 1 ≤ C)
    {t : ℕ} (ht : t ≤ A) {D : Fin t → ℕ} (hd : D ∈ lists y j t) :
    |profile g D| * ((1+((y:ℝ)+2)*2) * 3^(budget y k+1) * uniformSlotError D E l y k) ≤
      L*(C:ℝ)^A * ((1+((n:ℝ)+2)*2) * (3*n+10)^A) *
        (3^(budget y k+1) * Real.sqrt (3^j)) := by
  have hp := (profile_bound hg hl D).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast hc : (1:ℝ) ≤ C) ht) hl)
  have hx : (E.natDegree:ℝ)+budget y k+l+2 ≤ 3*n+10 := by
    exact_mod_cast (show E.natDegree + budget y k + l + 2 ≤ 3*n+10 from
      by have := h.range; omega)
  rw [uniformSlotError,Fintype.card_fin,(mem_lists.mp hd).2]
  calc
    _ ≤ L*(C:ℝ)^A * ((1+((n:ℝ)+2)*2) * 3^(budget y k+1) *
        ((3*(n:ℝ)+10)^A * Real.sqrt (3^j))) := by
      have ht' := (pow_le_pow_left₀ (by positivity) hx t).trans
        (pow_le_pow_right₀ (by linarith) ht)
      gcongr
    _ = _ := by ring

/-- 合并所有次数列后的筛法估计。相对误差与绝对误差分别入账。 -/
theorem grouped_transfer (h : Adjacent n d j l) (hf : monicAt n F)
    (hy : 1 ≤ y) (hn : y ≤ n) (hm : E.Monic) (he : rough y E) (hc : IsCoprime F E)
    (hz : E.natDegree ≤ n) (hb : budget y k ≤ n)
    (hg : Growth C L g) (hl : 0 ≤ L) (hC : 1 ≤ C) (A : ℕ) :
    |sift y d j A F E g - mainCoeff y l F E * units y j A E g| ≤
      (mainCoeff y l F E * sieveRate k) * units y j A E (fun S => |g S|) +
      slotLoss A C n L * (3^(budget y k+1) * Real.sqrt (3^j)) := by
  rw [sift_eq h (hy.trans hn) hf,units_eq,units_eq,← group_mul,← group_sub,← group_mul]
  let err : Column := fun _ D => |profile g D| *
    ((1+((y:ℝ)+2)*2) * 3^(budget y k+1) * uniformSlotError D E l y k)
  refine (group_abs _ y j A).trans (le_trans ?_ (add_le_add_right
    (show group y j A err ≤ slotLoss A C n L * (3^(budget y k+1) * Real.sqrt (3^j))
      from ?_) _))
  · rw [← group_add]
    exact group_le fun _ _ _ hd => column_transfer h hy hm he hc g hd k
  · refine (group_uniform (by positivity) (fun _ ht _ hd =>
      column_loss h hn hz hb hg hl hC ht hd)).trans ?_
    rw [slotLoss,mul_assoc (((A:ℝ)+1)*((n:ℝ)+1)^A)]
    have hj := h.range.2.2.2.1
    gcongr

end

end FFSum.Pattern.Degree

end PatternSlotTransfer

section PatternUnits

/-!
# 单位槽位和与完整独立样本

在所有粗糙多项式上计算延拓权。去掉非互素多项式或去掉含平方因子的多项式，
都只损失一个大素点代价，余下是固定 A 后对次数的多项式。
-/

namespace FFSum.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

variable {y n j A C e : ℕ} {E : Poly} {L : ℝ} {g : Test Poly}

/-- 延拓权的统一多项式界。 -/
def packLoss (A C n : ℕ) (L : ℝ) : ℝ :=
  ((A:ℝ)+1)*((n:ℝ)+1)^A * (L*(C:ℝ)^A*((n:ℝ)+1)^A)

/-- 去掉非单位项或非无平方项的标准化损失。 -/
def dropLoss (A C n : ℕ) (L : ℝ) : ℝ :=
  n*(2*(n:ℝ)+1)*packLoss A C n L

/-- 非负增长参数给出非负的损失。 -/
theorem packLoss_nonneg (A C n : ℕ) (hl : 0 ≤ L) : 0 ≤ packLoss A C n L := by
  unfold packLoss
  positivity

/-- 去掉非单位项或非无平方项的标准化损失非负。 -/
theorem dropLoss_nonneg (A C n : ℕ) (hl : 0 ≤ L) : 0 ≤ dropLoss A C n L := by
  unfold dropLoss
  exact mul_nonneg (by positivity) (packLoss_nonneg _ _ _ hl)

/-- 延拓权在任意较低次数的统一界。 -/
theorem packed_le (hg : Growth C L g) (hl : 0 ≤ L) (hc : 1 ≤ C)
    (hj : j ≤ n) (A : ℕ) {Y : Poly} (hY : Y ∈ rawSet y j) :
    |packed y j A g Y| ≤ packLoss A C n L := by
  refine (packed_bound hg hl hc hY A).trans ?_
  unfold packLoss
  gcongr

/-- 有限和去掉任意一部分，损失不超过删去的项数乘以统一界。 -/
theorem dropped {α : Type*} [DecidableEq α] {S T : Finset α} (hs : S ⊆ T)
    {f : α → ℝ} {B : ℝ} (hf : ∀ x ∈ T, |f x| ≤ B) :
    |(∑ x ∈ T, f x) - ∑ x ∈ S, f x| ≤ ((T \ S).card:ℝ) * B := by
  rw [← sum_sdiff_eq_sub hs]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => B)
    (fun _ hx => hf _ (mem_sdiff.mp hx).1)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]

/-- 延拓权恢复独立模型的总和。 -/
theorem model_packed (hg : ByDegree g) (ha : j/(y+1) ≤ A) :
    model y j g = (j:ℝ)/3^j * ∑ Y ∈ modelSet y j, packed y j A g Y := by
  rw [model_apply]
  congr 1
  exact sum_congr rfl fun _ h => (packed_model hg ha h).symm

/-- 粗糙集合中互素条件的补。 -/
theorem not_unit (E : Poly) (T : Finset Poly) :
    T \ T.filter (fun Y => IsCoprime E Y) = T.filter (fun Y => ¬IsCoprime E Y) := by
  ext Y
  simp only [mem_sdiff,mem_filter]
  tauto

/-- 标准化的单位槽位和等于完整模型，容许两种异常集合的误差。 -/
theorem units_model (hg : Growth C L g) (hdeg : ByDegree g)
    (hl : 0 ≤ L) (hc : 1 ≤ C) (hj : j ≤ n) (ha : j/(y+1) ≤ A)
    (hE : monicAt e E) (he : e ≤ n) :
    |(j:ℝ)/3^j * units y j A E g - model y j g| ≤ dropLoss A C n L * tail y := by
  have hp := packLoss_nonneg A C n hl
  have ht := (tail_pos y).le
  have hP (Y : Poly) (hY : Y ∈ rawSet y j) := packed_le hg hl hc hj A hY
  have hu := dropped (filter_subset (fun Y => IsCoprime E Y) (rawSet y j)) hP
  rw [not_unit,abs_sub_comm] at hu
  have hm := dropped (show modelSet y j ⊆ rawSet y j from filter_subset _ _) hP
  rw [model_packed hdeg ha,← mul_sub,abs_mul,abs_of_nonneg
    (by positivity : (0:ℝ) ≤ j/3^j)]
  unfold units
  have h₁ := hu.trans (mul_le_mul_of_nonneg_right (shared_bound hE (Subset.refl _)) hp)
  have h₂ := hm.trans (mul_le_mul_of_nonneg_right (repeats_bound y j) hp)
  refine (mul_le_mul_of_nonneg_left ((abs_sub_le _ _ _).trans
    (add_le_add h₁ h₂)) (by positivity : (0:ℝ) ≤ j/3^j)).trans ?_
  calc
    _ = (j:ℝ)*(e+j+1)*packLoss A C n L*tail y := by field_simp; ring
    _ ≤ (n:ℝ)*(n+n+1)*packLoss A C n L*tail y := by gcongr
    _ = _ := by unfold dropLoss; ring

/-- 绝对值版本仍是次数型测试。 -/
theorem ByDegree.abs (h : ByDegree g) : ByDegree (fun S => |g S|) :=
  fun k x z hx S => congrArg (fun v : ℝ => |v|) (h k x z hx S)

/-- 绝对值版本仍满足原来的增长界。 -/
theorem Growth.abs (h : Growth C L g) : Growth C L (fun S => |g S|) :=
  fun S => by rw [abs_abs]; exact h S

end

end FFSum.Pattern.Degree

end PatternUnits

section PatternWeights

/-!
# 标准样本权重的平方根节省

任意方向上，实际权重至多为十二倍的两个次数之积除以完整端点的样本总数。
若标记次数、筛预算及一份粗糙截断均可放入完整端点的前半段，
平方根误差在标准化后就至少节省一个大素因子。
-/

namespace FFSum.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

variable {n d j l e y k : ℕ}

/-- 标准化样本权重的统一上界。 -/
theorem Adjacent.weight (h : Adjacent n d j l) (F : Poly) :
    unitWeight n F ≤ 12*(n:ℝ)^2/3^j := by
  have hh : (3:ℝ)^j ≤ 3^((n-1)+1) := pow_le_pow_right₀ (by norm_num)
    (by have := h.range; omega)
  have hp := singular_pos n F
  rw [pow_succ] at hh
  rw [unitWeight,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (n:ℝ)*n*(3^(n-1)*3) := by
      gcongr
      exact Nat.sub_le _ _
    _ = 12*(n:ℝ)^2*(3^(n-1)*(1/4)) := by ring
    _ ≤ _ := by gcongr; exact singular_lower _ _

/-- 相邻端点中任意一端至多比完整端点多一位。 -/
theorem Adjacent.scale (h : Adjacent n d j l) :
    (3:ℝ)^d ≤ 3 * 3^j := by
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by have := h.range; omega)

/-- 半长度条件保留一份大素点代价。 -/
theorem root_saving (h : 2*(e+k+1+y) ≤ j) :
    (3:ℝ)^(k+1) * Real.sqrt (3^j) / 3^j ≤ tail e * tail y := by
  have hx : (3:ℝ)^e * 3^(k+1) * 3^y ≤ Real.sqrt (3^j) := by
    rw [← pow_add,← pow_add,Real.le_sqrt (by positivity) (by positivity),← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hm := mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg (3^j))
  rw [Real.mul_self_sqrt (by positivity : 0 ≤ (3:ℝ)^j)] at hm
  rw [tail,tail]
  field_simp
  linarith only [hm]

/-- 带任意非负损失系数的平方根误差。 -/
theorem Adjacent.weight_error (h : Adjacent n d j l) (F : Poly)
    (hs : 2*(e+k+1+y) ≤ j) {B : ℝ} (hb : 0 ≤ B) :
    unitWeight n F * (B * (3^(k+1) * Real.sqrt (3^j))) ≤
      tail e * (12*(n:ℝ)^2 * B * tail y) := by
  refine (mul_le_mul_of_nonneg_right (h.weight F) (by positivity)).trans ?_
  calc
    _ = 12*(n:ℝ)^2 * B * ((3:ℝ)^(k+1) * Real.sqrt (3^j) / 3^j) := by ring
    _ ≤ 12*(n:ℝ)^2 * B * (tail e * tail y) :=
      mul_le_mul_of_nonneg_left (root_saving hs) (by positivity)
    _ = _ := by ring

end

end FFSum.Pattern.Degree

end PatternWeights

section PatternPairsRaw

/-!
# 端点对中坏样本的计数

先允许重复因子、公共因子，再将这些样本从实际主和中去掉。
完整端点自身的坏集按 j 次计数。另一端使用减法的单射性，改按 d 次计数。
-/

namespace FFSum.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

variable {y n d j l A C : ℕ} {F Y : Poly} {a g : Test Poly} {L : ℝ}

/-- 只施加粗糙性和两个首项要求的实际样本。 -/
def rawPairs (y d j : ℕ) (F : Poly) : Finset Poly :=
  (rawSet y j).filter fun Y => F-Y ∈ rawSet y d

/-- 真实样本是宽松样本的子集。 -/
theorem sample_subset (y d j : ℕ) (F : Poly) :
    sampleSet y d j F ⊆ rawPairs y d j F := by
  intro Y hY
  obtain ⟨hY,hX,_⟩ := mem_filter.mp hY
  exact mem_filter.mpr ⟨(mem_filter.mp hY).1,(mem_filter.mp hX).1⟩

/-- 宽松样本中的坏集合由完整端重复、标记端重复和公共因子三种事件覆盖。 -/
theorem sample_bad (hf : monicAt n F) (y d j : ℕ) :
    ((rawPairs y d j F \ sampleSet y d j F).card:ℝ) ≤
      ((j:ℝ)+1)*3^j*tail y + (((d:ℝ)+1)*3^d*tail y + n*3^d*tail y) := by
  let S := rawSet y j \ modelSet y j
  let T := rawSet y d \ modelSet y d
  let U := (rawSet y d).filter (fun X => ¬IsCoprime F X)
  have hs : rawPairs y d j F \ sampleSet y d j F ⊆ S ∪ (T ∪ U).image (F-·) := by
    intro Y hY
    obtain ⟨hY,hn⟩ := mem_sdiff.mp hY
    obtain ⟨hY,hX⟩ := mem_filter.mp hY
    by_cases hy : Y ∈ modelSet y j
    · refine mem_union_right _ (mem_image.mpr ⟨F-Y,?_,sub_sub_cancel _ _⟩)
      by_cases hx : F-Y ∈ modelSet y d
      · exact mem_union_right _ (mem_filter.mpr ⟨hX,fun hc =>
          hn (mem_filter.mpr ⟨hy,hx,(endpoint_coprime F Y).mpr hc⟩)⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hX,hx⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hY,hy⟩)
  have hc := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans (card_union_le T U)) S.card))
  rw [← Nat.cast_le (α := ℝ),Nat.cast_add,Nat.cast_add] at hc
  exact hc.trans (add_le_add (repeats_bound y j) (add_le_add (repeats_bound y d)
    (shared_bound hf (Subset.refl _))))

/-- 统一换到完整端的样本数，只多至多三倍的尺度因子。 -/
theorem Adjacent.sample_bad (h : Adjacent n d j l) (hf : monicAt n F) (y : ℕ) :
    ((rawPairs y d j F \ sampleSet y d j F).card:ℝ) ≤
      7*((n:ℝ)+1)*3^j*tail y := by
  have ht := tail_pos y
  have hh := h.scale
  have hj := h.range.2.2.2.1
  have hd := h.range.2.1
  refine (FFSum.Pattern.Degree.sample_bad hf y d j).trans ?_
  calc
    _ ≤ ((n:ℝ)+1)*3^j*tail y + (((n:ℝ)+1)*(3*3^j)*tail y +
        ((n:ℝ)+1)*(3*3^j)*tail y) := by
      gcongr
      linarith
    _ = _ := by ring

/-- 保留的因子标记和，不要求 X 无平方。 -/
def expandedMark (y d : ℕ) (F : Poly) (a : Test Poly) (X : Poly) : ℝ :=
  ∑ E ∈ (kept y d F).filter (· ∣ X), a (factors E)

/-- 宽松样本上延拓后的权重。 -/
def expandedPair (y d j A : ℕ) (F : Poly) (a g : Test Poly) (Y : Poly) : ℝ :=
  expandedMark y d F a (F-Y) * packed y j A g Y

/-- 延拓权在真实样本上与原权相等。 -/
theorem expanded_eq (hy : Y ∈ sampleSet y d j F) (hg : ByDegree g)
    (hc : j/(y+1) ≤ A) (a : Test Poly) :
    expandedPair y d j A F a g Y = unsigned a (factors (F-Y)) * g (factors Y) := by
  obtain ⟨hY,hX,hh⟩ := mem_filter.mp hy
  rw [expandedPair,expandedMark,packed_model hg hc hY,
    kept_divisors hX ((endpoint_coprime F Y).mp hh)]

/-- 每个宽松样本的标记和不超过标记总数乘以单项上界。 -/
theorem expanded_le (hy : Y ∈ rawPairs y d j F) (ha : Growth C L a)
    (hl : 0 ≤ L) (hc : 1 ≤ C) (hd : d/(y+1) ≤ A) :
    |expandedMark y d F a (F-Y)| ≤ (2:ℝ)^A * (L*(C:ℝ)^A) := by
  have hx : monicAt d (F-Y) := mem_monics.mp (mem_filter.mp (mem_filter.mp hy).2).1
  refine (abs_sum_le_sum_abs _ _).trans (le_trans
    (sum_le_sum (g := fun _ => L*(C:ℝ)^A) fun _ h =>
      growth_box ha hl hc hd (mem_filter.mp (mem_filter.mp h).1).1) ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast kept_card hx hd F) (by positivity)

end

end FFSum.Pattern.Degree

end PatternPairsRaw

section PatternExpandedRows

/-!
# 宽松样本与标记行的交换

统一按未标记端点求和后，用有限 Fubini 交换到逐标记行。
去掉异常样本之前权重允许重复素因子，交换本身完全精确。
-/

namespace FFSum.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

variable {y n d j l A C : ℕ} {F E : Poly} {a g : Test Poly} {L : ℝ}

/-- 将多项式首项和粗糙性条件移回完整的宽松样本。 -/
theorem sift_raw (y d j A : ℕ) (F E : Poly) (g : Test Poly) :
    sift y d j A F E g =
      ∑ Y ∈ (rawPairs y d j F).filter (fun Y => E ∣ F-Y), packed y j A g Y := by
  rw [sift,rawPairs,filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext Y
  simp only [rowEvent,rawSet,mem_filter,mem_monics,monicAt,and_assoc]

/-- 宽松样本的总贡献正是逐标记筛选和。 -/
theorem expanded_rows (y d j A : ℕ) (F : Poly) (a g : Test Poly) :
    (∑ Y ∈ rawPairs y d j F, expandedPair y d j A F a g Y) =
      ∑ E ∈ kept y d F, a (factors E) * sift y d j A F E g := by
  simp only [expandedPair,expandedMark,sift_raw,sum_filter,sum_mul,mul_sum,ite_mul,
    mul_ite,mul_zero,zero_mul]
  rw [sum_comm]

/-- 实际样本剔除全部坏点的损失系数。 -/
def pairLoss (A C n : ℕ) (L : ℝ) : ℝ :=
  12*(n:ℝ)^2 * (7*(n+1)) * ((2:ℝ)^A * (L*(C:ℝ)^A) * packLoss A C n L)

/-- 由宽松样本恢复真实样本时，所有损失均有一份指数节省。 -/
theorem actual_to_rows (h : Adjacent n d j l) (hf : monicAt n F)
    (ha : Growth C L a) (hg : Growth C L g) (hdeg : ByDegree g)
    (hl : 0 ≤ L) (hc : 1 ≤ C) (hd : d/(y+1) ≤ A) (hj : j/(y+1) ≤ A) :
    |sampleValue y n d j F (unsigned a) g -
      ∑ E ∈ kept y d F, a (factors E) * (unitWeight n F * sift y d j A F E g)| ≤
      pairLoss A C n L * tail y := by
  have ht := tail_pos y
  have hp := packLoss_nonneg A C n hl
  have he (Y : Poly) (hY : Y ∈ rawPairs y d j F) :
      |expandedPair y d j A F a g Y| ≤ (2:ℝ)^A*(L*(C:ℝ)^A)*packLoss A C n L := by
    rw [expandedPair,abs_mul]
    exact mul_le_mul (expanded_le hY ha hl hc hd)
      (packed_le hg hl hc h.range.2.2.2.1 A (mem_filter.mp hY).1)
      (abs_nonneg _) (by positivity)
  have hu := (dropped (sample_subset y d j F) he).trans
    (mul_le_mul_of_nonneg_right (h.sample_bad hf y) (by positivity))
  rw [expanded_rows,sum_congr (s₁ := sampleSet y d j F) rfl
    (fun _ hY => expanded_eq hY hdeg hj a),abs_sub_comm] at hu
  have hu' := mul_le_mul (h.weight F) hu (abs_nonneg _) (by positivity)
  rw [← abs_of_nonneg (unit_nonneg n F),← abs_mul,mul_sub,← sampleValue,
    mul_sum] at hu'
  refine le_trans (le_of_eq ?_) (hu'.trans_eq ?_)
  · simp only [mul_left_comm (unitWeight n F)]
  · unfold pairLoss
    field_simp

end

end FFSum.Pattern.Degree

end PatternExpandedRows

section PatternRowNormalization

/-!
# 单行归一化和误差分离

先把有序槽位的主项化成两个模型权的乘积，余下的修正正是单位模数和
奇异乘积之比。随后用一个纯实数不等式隔离两类误差。
-/

namespace FFSum.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

variable {n d j l e y k A C : ℕ} {F E : Poly} {g : Test Poly} {L : ℝ}

/-- 主项的标准化修正。 -/
def correction (y n e : ℕ) (F E : Poly) : ℝ :=
  singular y F / singular n F * ((3:ℝ)^e / phi E)

/-- 修正系数非负。 -/
theorem correction_nonneg (y n e : ℕ) (F E : Poly) : 0 ≤ correction y n e F E :=
  mul_nonneg (div_nonneg (singular_pos y F).le (singular_pos n F).le) (by positivity)

/-- 归一化的主项系数精确分解。 -/
theorem Adjacent.normalize_main (h : Adjacent n d j l) (hn : 0 < n) (y e : ℕ)
    (F E : Poly) :
    unitWeight n F * mainCoeff y l F E =
    tail e * (d * euler y) * correction y n e F E * (j/3^j) := by
  rw [unitWeight,h.total,mainCoeff,tail,correction]
  have he := congrArg (fun t : ℕ => (3:ℝ)^t) (h.shift hn)
  rw [pow_add] at he
  rw [← he]
  have hp : (3:ℝ)^e ≠ 0 := by positivity
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp
/-- 单列特征损失为非负量。 -/
theorem slotLoss_nonneg (A C n : ℕ) (hl : 0 ≤ L) : 0 ≤ slotLoss A C n L := by
  unfold slotLoss
  positivity

/-- 固定一行时，标准化的特征误差已有大素点代价。 -/
theorem scale_transfer (h : Adjacent n d j l) (hf : monicAt n F)
    (hy : 1 ≤ y) (hn : y ≤ n) (hE : E ∈ modelSet y e) (hc : IsCoprime F E)
    (hs : 2*(e+budget y k+1+y) ≤ j)
    (hg : Growth C L g) (hl : 0 ≤ L) (hC : 1 ≤ C) (A : ℕ) :
    |unitWeight n F * sift y d j A F E g -
      tail e * (d * euler y) * correction y n e F E * (j/3^j * units y j A E g)| ≤
      tail e * (d * euler y) * correction y n e F E * sieveRate k *
        (j/3^j * units y j A E (fun S => |g S|)) +
      tail e * (12*(n:ℝ)^2 * slotLoss A C n L * tail y) := by
  obtain ⟨hm,hz,hr,_⟩ := mem_modelSet.mp hE
  have hj := h.range.2.2.2.1
  have hw := unit_nonneg n F
  have hloss := h.weight_error F hs (slotLoss_nonneg A C n hl)
  have ht := mul_le_mul_of_nonneg_left
    (grouped_transfer h hf hy hn hm hr hc (by omega) (by omega : budget y k ≤ n) hg hl hC A) hw
  rw [← abs_of_nonneg hw,← abs_mul,mul_sub,← mul_assoc,abs_of_nonneg hw,
    mul_add,← mul_assoc,← mul_assoc,h.normalize_main (hy.trans hn) y e] at ht
  refine le_trans (le_of_eq ?_) (ht.trans (add_le_add ?_ hloss))
  · rw [mul_assoc (_ * correction y n e F E)]
  · exact le_of_eq (by ring)

/-- 纯实数形式的单行误差传播。主项的规模和参考系数同时用 J 控制，
其余的损失均已有指数节省。 -/
theorem row_algebra {X t p q R U V m J D Q r B : ℝ}
    (ht : 0 ≤ t) (hp : 0 ≤ p) (hp' : p ≤ J) (hq : 0 ≤ q)
    (hq' : |q-1| ≤ Q*r) (hsmall : Q*r ≤ 1) (hr : 0 ≤ r)
    (hR : 0 ≤ R) (hR' : R ≤ 1) (hD : 0 ≤ D) (hQ : 0 ≤ Q)
    (hm : |m| ≤ J) (hU : |U-m| ≤ D*r) (hV : V ≤ J+D*r)
    (hX : |X - t*p*q*U| ≤ t*p*q*R*V + t*(B*r)) :
    |X - t*p*m| ≤ t * (2*J^2*R + (B + J*(4*D + Q*J))*r) := by
  have hJ := hp.trans hp'
  have hq₂ : q ≤ 2 := by linarith only [(abs_le.mp hq').2,hsmall]
  have h₁ : q*R*V ≤ 2*R*J+2*D*r := by
    calc
      _ ≤ 2*R*(J+D*r) := mul_le_mul_of_nonneg_left hV (by positivity) |>.trans
        (by gcongr)
      _ = 2*R*J+2*D*r*R := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hR')
  have h₂ : |q*U-m| ≤ 2*D*r+Q*r*J := by
    rw [show q*U-m=q*(U-m)+(q-1)*m by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hq,mul_assoc (2:ℝ)]
    gcongr
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : 0 ≤ t*p)
  have h₄ := mul_le_mul_of_nonneg_left hp'
    (by positivity : 0 ≤ t*(2*R*J+2*D*r+(2*D*r+Q*r*J)))
  refine (abs_sub_le X (t*p*q*U) (t*p*m)).trans ?_
  rw [mul_assoc (t*p),← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ t*p)]
  rw [mul_assoc (t*p)] at hX
  linarith only [hX,h₃,h₄]

end

end FFSum.Pattern.Degree

end PatternRowNormalization

section PatternSingleRow

/-!
# 与给定多项式互素的单个标记

无论标记在哪一端，消去全体有序槽位后的主项均为相同的欧拉因子，
其后乘以完整端点模型。这里只要求该模型的绝对均值至多为 J。
-/

namespace FFSum.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

variable {n d j l e y k A C : ℕ} {F E : Poly} {g : Test Poly} {L J : ℝ}

/-- 单个标记的特征与坏点误差多项式。 -/
def rowLoss (A C n : ℕ) (L J : ℝ) : ℝ :=
  12*(n:ℝ)^2 * slotLoss A C n L + J*(4*dropLoss A C n L + 8*((n:ℝ)+1)*J)

/-- 标记两侧共同采用的主项。 -/
def rowMain (y d j : ℕ) (E : Poly) (g : Test Poly) : ℝ :=
  tail E.natDegree * (d * euler y) * model y j g

/-- 固定互素标记后，归一化实际值与共同主项之差。 -/
theorem row_transfer (h : Adjacent n d j l) (hf : monicAt n F)
    (hy : 1 ≤ y) (hn : y ≤ n) (hE : E ∈ modelSet y e) (hc : IsCoprime F E)
    (hs : 2*(e+budget y k+1+y) ≤ j) (ha : j/(y+1) ≤ A)
    (hg : Growth C L g) (hdeg : ByDegree g) (hl : 0 ≤ L) (hC : 1 ≤ C)
    (ht : ((n:ℝ)+1)*tail y ≤ 1/8) (hk : sieveRate k ≤ 1)
    (hp : d * euler y ≤ J) (hm : model y j (fun S => |g S|) ≤ J) :
    |unitWeight n F * sift y d j A F E g - rowMain y d j E g| ≤
      tail e * (2*J^2*sieveRate k + rowLoss A C n L J * tail y) := by
  obtain ⟨hmE,hz,_⟩ := mem_modelSet.mp hE
  have hj := h.range.2.2.2.1
  have he : e ≤ n := by omega
  have hme : monicAt e E := ⟨hmE,hz⟩
  have hU := units_model hg hdeg hl hC hj ha hme he
  have hV := units_model hg.abs hdeg.abs hl hC hj ha hme he
  have hu := unit_ratio hf hy hn hE he ht
  have hmodel : |model y j g| ≤ J :=
    (model_abs (g := fun S => |g S|) (fun _ _ => le_rfl)).trans hm
  rw [rowMain,hz,rowLoss]
  have hq : 8*((n:ℝ)+1)*tail y ≤ 1 := by linarith only [ht]
  have hv : (j:ℝ)/3^j * units y j A E (fun S => |g S|) ≤ J + dropLoss A C n L * tail y :=
    (sub_le_iff_le_add'.mp (abs_le.mp hV).2).trans (add_le_add hm le_rfl)
  exact row_algebra (X := unitWeight n F * sift y d j A F E g)
    (t := tail e) (p := d * euler y) (q := correction y n e F E) (R := sieveRate k)
    (U := (j:ℝ)/3^j * units y j A E g) (V := (j:ℝ)/3^j * units y j A E (fun S => |g S|))
    (m := model y j g) (J := J) (D := dropLoss A C n L) (Q := 8*((n:ℝ)+1))
    (r := tail y) (B := 12*(n:ℝ)^2 * slotLoss A C n L)
    (tail_pos e).le (mul_nonneg (by positivity) (euler_pos y).le)
    hp (correction_nonneg y n e F E) hu hq (tail_pos y).le
    (rate_nonneg k) hk (dropLoss_nonneg _ _ _ hl) (by positivity)
    hmodel hU hv
    (scale_transfer h hf hy hn hE hc hs hg hl hC A)

end

end FFSum.Pattern.Degree

end PatternSingleRow

section PatternComplement

/-!
# 独立模型中的正余因子密度

与有符号和不同，正的余因子密度需要另减去含平方因子的样本。
这部分与标记因子相交的样本都按一次大素因子损失收费。
-/

namespace FFSum.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

variable {y d e k : ℕ} {E : Poly}

/-- 余因子在粗糙无平方集合中避开标记的密度。 -/
def remainder (y d : ℕ) (E : Poly) : ℝ :=
  (((modelSet y d).filter fun X => Disjoint (factors E) (factors X)).card:ℝ)/3^d

/-- 余因子密度非负且至多为一。 -/
theorem remainder_mem (y d : ℕ) (E : Poly) : remainder y d E ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨by unfold remainder; positivity,(div_le_one (by positivity)).mpr ?_⟩
  refine le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) ?_
  exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (raw_le y d)

/-- 相对于全部粗糙多项式，余因子密度只差两个坏集合。 -/
theorem remainder_gap (hE : E ∈ modelSet y e) (d : ℕ) :
    |remainder y d E - R y d| ≤ (e+d+1:ℝ)*tail y := by
  let p (X : Poly) := Disjoint (factors E) (factors X)
  have hc : ((modelSet y d).filter p).card + ((modelSet y d).filter (fun X => ¬p X)).card =
      (modelSet y d).card := card_filter_add_card_filter_not p
  have hs : modelSet y d ⊆ rawSet y d := filter_subset _ _
  have he : (rawSet y d).card =
      ((modelSet y d).filter p).card + ((modelSet y d).filter (fun X => ¬p X)).card +
      (rawSet y d \ modelSet y d).card := by
    rw [hc,card_sdiff_of_subset hs,Nat.add_sub_of_le (card_le_card hs)]
  have hg : R y d = remainder y d E +
      (((modelSet y d).filter (fun X => ¬p X)).card:ℝ)/3^d +
      ((rawSet y d \ modelSet y d).card:ℝ)/3^d := by
    change ((rawSet y d).card:ℝ)/3^d = _
    rw [he,Nat.cast_add,Nat.cast_add,add_div,add_div]
    rfl
  have hr := (div_le_iff₀ (by positivity : (0:ℝ)<3^d)).mpr
    (show ((rawSet y d \ modelSet y d).card:ℝ) ≤ ((d:ℝ)+1)*tail y*3^d from
      (repeats_bound y d).trans_eq (by ring))
  have ht := overlap_rate hE d
  rw [one_div,inv_pow,← one_div,← tail] at ht
  rw [hg,abs_sub_comm,show ∀ a b c : ℝ, a+b+c-a=b+c by intros; ring,abs_of_nonneg
    (by positivity : (0:ℝ) ≤ (((modelSet y d).filter (fun X => ¬p X)).card:ℝ)/3^d +
      ((rawSet y d \ modelSet y d).card:ℝ)/3^d)]
  exact (add_le_add ht hr).trans_eq (by ring)

/-- 余因子足够长时换成局部欧拉积，精确保留相对筛误差。 -/
theorem remainder_euler (hE : E ∈ modelSet y e) (hy : 1 ≤ y)
    (he : e ≤ d) (hb : budget y k ≤ d-e) :
    |remainder y (d-e) E - euler y| ≤ euler y*sieveRate k + ((d:ℝ)+1)*tail y := by
  refine (abs_sub_le _ (R y (d-e)) _).trans ?_
  have hx := remainder_gap hE (d-e)
  rw [Nat.cast_sub he] at hx
  linarith only [hx,rough_euler hy hb]

end

end FFSum.Pattern.Degree

end PatternComplement

section PatternMarkMean

/-!
# 标记系数和参考主项的加总

主项相对误差沿标记系数的绝对均值求和，因而只损失粗糙比的固定次多项式。
与目标不互素的标记是例外项，已有 3⁻ʸ 的损失，可以用较大的指数权上界。
-/

namespace FFSum.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

variable {y n d j A C : ℕ} {F E : Poly} {a g : Test Poly} {L J : ℝ}

/-- 标记系数绝对均值，空标记也计入。 -/
def markMean (y d : ℕ) (a : Test Poly) : ℝ :=
  ∑ E ∈ marks y d, |a (factors E)| * tail E.natDegree

/-- 标记均值就是非负系数的次数前缀和。 -/
theorem markMean_eq (y d : ℕ) (a : Test Poly) :
    markMean y d a = pref (mean y (fun S => |a S|)) d := by
  rw [markMean,marks_grade,pref]
  refine sum_congr rfl fun i _ => ?_
  rw [mean,sum_div]
  refine sum_congr rfl fun E hE => ?_
  rw [(mem_modelSet.mp hE).2.1,tail,mul_one_div]

/-- 用固定颜色数控制标记总量。 -/
theorem markMean_le (hy : 0 < y) (ha : Growth C L a) (hl : 0 ≤ L) (d : ℕ) :
    markMean y d a ≤ L * (1 + d/(y:ℝ))^C := by
  rw [markMean_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (colors_bound hy C d) hl)
  rw [pref,pref,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mean,mean,← mul_div_assoc,mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => ha _) (by positivity)

/-- 逐标记的误差合并定理。允许只对非零标记假设局部估计。 -/
theorem sum_mark_error {S : Finset Poly} (hs : S ⊆ marks y d) (hm : markMean y d a ≤ J)
    {f g : Poly → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (he : ∀ E ∈ S, a (factors E) ≠ 0 → |f E-g E| ≤ tail E.natDegree * B) :
    |(∑ E ∈ S, a (factors E)*f E) - ∑ E ∈ S, a (factors E)*g E| ≤ J*B := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hm hb))
  have hu := sum_le_sum_of_subset_of_nonneg (f := fun E => |a (factors E)| * tail E.natDegree)
    hs (fun E _ _ => mul_nonneg (abs_nonneg _) (tail_pos _).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu hb)
  rw [sum_mul]
  refine sum_le_sum fun E hE => ?_
  by_cases hn : a (factors E) = 0
  · simp only [hn,zero_mul,sub_zero,abs_zero,le_refl]
  rw [← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (he E hE hn) (abs_nonneg _)

/-- 不互素标记的总预算系数。 -/
def markLoss (A C n : ℕ) (L J : ℝ) : ℝ :=
  ((n:ℝ)+1)*n*(L*(C:ℝ)^A)*J^2

/-- 不互素标记的总质量按次数分层后至多损失两个次数因子。 -/
theorem rejected_mean (hf : monicAt n F) (hd : d ≤ n) (ha : Growth C L a)
    (hl : 0 ≤ L) (hc : 1 ≤ C) (hA : d/(y+1) ≤ A) :
    (∑ E ∈ (marks y d).filter (fun E => ¬IsCoprime F E), |a (factors E)| * tail E.natDegree) ≤
      ((n:ℝ)+1)*n*(L*(C:ℝ)^A)*tail y := by
  have ht := tail_pos y
  rw [sum_filter,marks_grade]
  have hi (i : ℕ) (h : i ∈ range (d+1)) :
      (∑ E ∈ modelSet y i, if ¬IsCoprime F E then |a (factors E)| * tail E.natDegree else 0) ≤
        n*(L*(C:ℝ)^A)*tail y := by
    have hcap := (Nat.div_le_div_right (Nat.le_of_lt_succ (mem_range.mp h))).trans hA
    have hs := shared_bound hf (show modelSet y i ⊆ rawSet y i from filter_subset _ _)
    rw [← sum_filter]
    refine (sum_le_sum (g := fun _ => L*(C:ℝ)^A*tail i) (fun E hE => ?_)).trans ?_
    · have hm := (mem_filter.mp hE).1
      rw [(mem_modelSet.mp hm).2.1]
      exact mul_le_mul_of_nonneg_right (growth_monic ha hl hc hcap hm) (tail_pos _).le
    · rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hs (mul_nonneg (by positivity) (tail_pos _).le)).trans_eq ?_
      unfold tail
      field_simp
  refine (sum_le_sum hi).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hd :
    (d:ℝ)+1 ≤ n+1) (by positivity)).trans_eq (by ring)

/-- 独立模型中去掉不互素标记时的主项代价。 -/
theorem keep_main (hf : monicAt n F) (hd : d ≤ n) (ha : Growth C L a)
    (hl : 0 ≤ L) (hc : 1 ≤ C) (hA : d/(y+1) ≤ A)
    (hp : d * euler y ≤ J) (hm : |model y j g| ≤ J) :
    |(∑ E ∈ marks y d, a (factors E) * rowMain y d j E g) -
      ∑ E ∈ kept y d F, a (factors E) * rowMain y d j E g| ≤ markLoss A C n L J * tail y := by
  rw [kept,← sum_filter_add_sum_filter_not (marks y d) (fun E => IsCoprime F E)
    (fun E => a (factors E)*rowMain y d j E g),add_sub_cancel_left]
  have he := mul_le_mul_of_nonneg_right (rejected_mean hf hd ha hl hc hA) (sq_nonneg J)
  rw [sum_mul] at he
  refine (abs_sum_le_sum_abs _ _).trans ((le_trans ?_ he).trans_eq (by unfold markLoss; ring))
  refine sum_le_sum fun E _ => ?_
  have h₁ : 0 ≤ (d:ℝ) * euler y := mul_nonneg (by positivity) (euler_pos _).le
  rw [rowMain,abs_mul,abs_mul,abs_mul,abs_of_pos (tail_pos E.natDegree),
    abs_of_nonneg h₁,← mul_assoc,← mul_assoc,mul_assoc (_ * tail _),sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hp hm (abs_nonneg _) (h₁.trans hp))
    (mul_nonneg (abs_nonneg _) (tail_pos _).le)

end

end FFSum.Pattern.Degree

end PatternMarkMean

section PatternRowsModel

/-!
# 完整模型的逐标记比较

把标记端的取子集求和改写为标记和余因子两层，精确保留余因子无平方且
与标记不交的条件。无符号测试只在标记不超过半长的情形非零，余因子上的
分块筛因而有效。
-/

namespace FFSum.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

variable {y n d j k u : ℕ} {E : Poly} {a g : Test Poly} {J : ℝ}

/-- 独立模型中一个固定标记的完整贡献，不含标记系数。 -/
def rowModel (y d j : ℕ) (E : Poly) (g : Test Poly) : ℝ :=
  tail E.natDegree * (d * remainder y (d-E.natDegree) E) * model y j g

/-- 逐标记合并独立模型。 -/
theorem rows_model (y d j : ℕ) (a g : Test Poly) :
    model y d (unsigned a) * model y j g =
      ∑ E ∈ marks y d, a (factors E) * rowModel y d j E g := by
  have hu : unsigned a = splitTest (fun S _ => a S) := rfl
  rw [hu,model_split,marks_grade,mul_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [paired,sum_div,mul_sum,sum_mul]
  refine sum_congr rfl fun E hE => ?_
  rw [sum_const,nsmul_eq_mul,rowModel,(mem_modelSet.mp hE).2.1,remainder,tail]
  ring

/-- 替换余因子密度带来的坏点代价。 -/
def modelLoss (n : ℕ) (J : ℝ) : ℝ := n*((n:ℝ)+1)*J

/-- 当余因子足够长时，一个模型标记与共同主项只差筛损失及异常集合。 -/
theorem row_comparison (hy : 1 ≤ y) (hd : d ≤ n) (hE : E ∈ marks y d)
    (hb : budget y k ≤ d-E.natDegree)
    (hp : d * euler y ≤ J) (hm : |model y j g| ≤ J) :
    |rowModel y d j E g - rowMain y d j E g| ≤
      tail E.natDegree * (J^2*sieveRate k + modelLoss n J*tail y) := by
  have hj := (abs_nonneg _).trans hm
  have hr := rate_nonneg k
  have ht := tail_pos y
  have he := mem_marks.mp hE
  have h := remainder_euler he.2 hy he.1 hb
  rw [rowModel,rowMain,← sub_mul,← mul_sub,← mul_sub,abs_mul,abs_mul,abs_mul,
    abs_of_pos (tail_pos E.natDegree),abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (Nat.cast_nonneg _)) (tail_pos _).le) hm (abs_nonneg _)
      (mul_nonneg (tail_pos _).le (mul_nonneg (Nat.cast_nonneg _)
        ((abs_nonneg _).trans h)))).trans ?_
  rw [mul_assoc (tail _),mul_add (d:ℝ),add_mul,← mul_assoc (d:ℝ),← mul_assoc (d:ℝ)]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (tail_pos _).le
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hr) hj).trans_eq (by ring)
  · refine le_trans ?_ (le_of_eq (show (n:ℝ)*(n+1)*tail y*J = modelLoss n J*tail y from
      by unfold modelLoss; ring))
    gcongr

/-- 全部模型标记与共同主项的差。 -/
theorem model_comparison (hy : 1 ≤ y) (hd : d ≤ n) (ha : Cutoff y u a)
    (hb : budget y k ≤ d-u) (hmark : markMean y d a ≤ J)
    (hp : d * euler y ≤ J) (hm : |model y j g| ≤ J) :
    |model y d (unsigned a) * model y j g -
      ∑ E ∈ marks y d, a (factors E) * rowMain y d j E g| ≤
      J * (J^2*sieveRate k + modelLoss n J*tail y) := by
  have hj := (abs_nonneg _).trans hm
  have hr := rate_nonneg k
  have ht := tail_pos y
  rw [rows_model]
  refine sum_mark_error (Subset.refl _) hmark (by unfold modelLoss; positivity) ?_
  intro E hE hn
  have hi := ha _ (mem_marks.mp hE).2 hn
  exact row_comparison hy hd hE (by omega) hp hm

end

end FFSum.Pattern.Degree

end PatternRowsModel

section PatternComparison

/-!
# 有限无符号比较定理

固定标记的最大次数，假设半长度内能容纳标记、筛预算及一次大素因子节省。
归一化误差由两类显式项给出。分块筛的相对误差只带三个参考均值，
其余多项式损失都乘以 3⁻ʸ。
-/

namespace FFSum.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

variable {y n d j l A C k u : ℕ} {F : Poly} {a g : Test Poly} {L J : ℝ}

/-- 有限比较所需的预算。 -/
structure Fit (n y d j A k u : ℕ) : Prop where
  hy : 1 ≤ y
  hn : y ≤ n
  hd : d/(y+1) ≤ A
  hj : j/(y+1) ≤ A
  half : 2*(u+budget y k+1+y) ≤ j
  room : budget y k ≤ d-u
  small : ((n:ℝ)+1)*tail y ≤ 1/8
  rate : sieveRate k ≤ 1

/-- 逐行相对误差的显式合计。 -/
theorem kept_comparison (h : Adjacent n d j l) (hf : monicAt n F)
    (fit : Fit n y d j A k u) (hu : Cutoff y u a)
    (hg : Growth C L g) (hdeg : ByDegree g) (hl : 0 ≤ L) (hc : 1 ≤ C)
    (hmark : markMean y d a ≤ J) (hp : d * euler y ≤ J)
    (hm : model y j (fun S => |g S|) ≤ J) :
    |(∑ E ∈ kept y d F, a (factors E) * (unitWeight n F * sift y d j A F E g)) -
      ∑ E ∈ kept y d F, a (factors E) * rowMain y d j E g| ≤
      J * (2*J^2*sieveRate k + rowLoss A C n L J*tail y) := by
  have hj := (mul_nonneg (Nat.cast_nonneg _) (euler_pos _).le).trans hp
  have hr := rate_nonneg k
  have ht := tail_pos y
  have hd := dropLoss_nonneg A C n hl
  have hs := slotLoss_nonneg A C n hl
  refine sum_mark_error (show kept y d F ⊆ marks y d from filter_subset _ _)
    hmark (by unfold rowLoss; positivity) ?_
  intro E hE hne
  obtain ⟨hE,hcE⟩ := mem_filter.mp hE
  have hmE := (mem_marks.mp hE).2
  have hs' : 2*(E.natDegree+budget y k+1+y) ≤ j := by
    have := fit.half
    have := hu _ hmE hne
    omega
  exact row_transfer h hf fit.hy fit.hn hmE hcE hs' fit.hj hg hdeg hl hc
    fit.small fit.rate hp hm

/-- 所有已经附带大素点节省的代价因子。 -/
def comparisonLoss (A C n : ℕ) (L J : ℝ) : ℝ :=
  pairLoss A C n L + J*rowLoss A C n L J + markLoss A C n L J + J*modelLoss n J

/-- 双方向共用的显式无符号比较。 -/
theorem finite_comparison (h : Adjacent n d j l) (hf : monicAt n F)
    (fit : Fit n y d j A k u) (hu : Cutoff y u a)
    (ha : Growth C L a) (hg : Growth C L g) (hdeg : ByDegree g) (hl : 0 ≤ L) (hc : 1 ≤ C)
    (hmark : markMean y d a ≤ J) (hp : d * euler y ≤ J)
    (hm : model y j (fun S => |g S|) ≤ J) :
    |sampleValue y n d j F (unsigned a) g - model y d (unsigned a)*model y j g| ≤
      3*J^3*sieveRate k + comparisonLoss A C n L J*tail y := by
  have hm' : |model y j g| ≤ J :=
    (model_abs (g := fun S => |g S|) (fun _ _ => le_rfl)).trans hm
  have h₁ := actual_to_rows h hf ha hg hdeg hl hc fit.hd fit.hj
  have h₂ := kept_comparison h hf fit hu hg hdeg hl hc hmark hp hm
  have h₃ := keep_main hf h.range.2.1 ha hl hc fit.hd hp hm'
  have h₄ := model_comparison fit.hy h.range.2.1 hu fit.room hmark hp hm'
  rw [abs_sub_comm] at h₃ h₄
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁
    ((abs_sub_le _ _ _).trans (add_le_add h₂
      ((abs_sub_le _ _ _).trans (add_le_add h₃ h₄))))).trans_eq ?_)
  unfold comparisonLoss
  ring

end

end FFSum.Pattern.Degree

end PatternComparison

section PatternPolyTail

/-!
# 固定次数损失与指数衰减

用常数乘单项式控制所有非主项的损失系数。总次数除以固定正整数的下取整
仍然线性增长，故这一控制对于筛法相对误差和大素点尾和都适用。
-/

namespace FFSum.Pattern.Degree

open Filter
open scoped Topology

noncomputable section

/-- 一个实值序列的绝对值在正整数上有多项式上界。 -/
def PolyBound (f : ℕ → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∃ k : ℕ, ∀ n : ℕ, 1 ≤ n → |f n| ≤ M*n^k

variable {f g : ℕ → ℝ} {A : ℕ} {b ε : ℝ}

/-- 常数序列具有多项式上界。 -/
theorem PolyBound.const (a : ℝ) : PolyBound (fun _ => a) :=
  ⟨|a|,abs_nonneg _,0,fun _ _ => by simp⟩

/-- 自变量具有多项式上界。 -/
theorem PolyBound.arg : PolyBound (fun n => (n:ℝ)) :=
  ⟨1,zero_le_one,1,fun _ _ => by simp⟩

/-- 多项式上界对加法封闭。 -/
theorem PolyBound.add (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n + g n) := by
  obtain ⟨M,hm,p,hf⟩ := hf
  obtain ⟨N,hn,q,hg⟩ := hg
  refine ⟨M+N,by positivity,p+q,fun n h => ?_⟩
  rw [add_mul]
  have ht : (1:ℝ) ≤ n := by exact_mod_cast h
  exact (abs_add_le _ _).trans (add_le_add
    ((hf n h).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) hm))
    ((hg n h).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) hn)))

/-- 多项式上界对乘法封闭。 -/
theorem PolyBound.mul (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n * g n) := by
  obtain ⟨M,hm,p,hf⟩ := hf
  obtain ⟨N,hn,q,hg⟩ := hg
  refine ⟨M*N,by positivity,p+q,fun n h => ?_⟩
  rw [abs_mul,pow_add,mul_mul_mul_comm M]
  exact mul_le_mul (hf n h) (hg n h) (abs_nonneg _) (by positivity)

/-- 固定自然次幂仍有多项式上界。 -/
theorem PolyBound.pow (hf : PolyBound f) (q : ℕ) : PolyBound (fun n => (f n)^q) := by
  obtain ⟨M,hm,p,hf⟩ := hf
  refine ⟨M^q,by positivity,p*q,fun n h => ?_⟩
  rw [abs_pow,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hf n h) _

/-- 取整仍保持一个线性下界。 -/
theorem quotient_range (hA : 0 < A) {n : ℕ} (hn : 1 ≤ n/A) :
    n ≤ 2*A*(n/A) := by
  have hu := Nat.lt_mul_div_succ n hA
  have hm := Nat.mul_le_mul_left A (show n/A+1 ≤ 2*(n/A) by omega)
  exact hu.le.trans (hm.trans_eq (by ring))

/-- 固定除数下取整后的参数趋于无穷。 -/
theorem quotient_atTop (hA : 0 < A) :
    Tendsto (fun n : ℕ => n/A) atTop atTop := by
  refine tendsto_atTop.mpr fun m => ?_
  exact (eventually_ge_atTop (m*A)).mono (fun _ h => (Nat.le_div_iff_mul_le hA).mpr h)

/-- 固定多项式损失乘线性指数衰减，最终小于任一正容差。 -/
theorem PolyBound.decay (hf : PolyBound f) (hA : 0 < A)
    (hb : 0 ≤ b) (hb' : b < 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |f n| * b^(n/A) ≤ ε := by
  obtain ⟨M,hm,p,hf⟩ := hf
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one p hb hb').const_mul (M*(2*A:ℝ)^p)
  rw [mul_zero] at ht
  filter_upwards [(quotient_atTop hA).eventually (ht.eventually (gt_mem_nhds he)),
    (quotient_atTop hA).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with n h hn hn'
  have hx : (n:ℝ) ≤ 2*A*((n/A:ℕ):ℝ) := by exact_mod_cast quotient_range hA hn
  have hh := (hf _ hn').trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Nat.cast_nonneg _) hx p) hm)
  refine (mul_le_mul_of_nonneg_right hh (pow_nonneg hb _)).trans (le_trans ?_ h.le)
  rw [mul_pow]
  exact le_of_eq (by ring)

/-- 非主项的全部多项式代价已经封闭在上述类中。 -/
theorem comparison_poly (A C : ℕ) (L J : ℝ) :
    PolyBound (fun n => comparisonLoss A C n L J) := by
  have h := PolyBound.arg
  have hs := h.add (PolyBound.const 1)
  have hp : PolyBound (fun n => packLoss A C n L) :=
    ((PolyBound.const (A+1)).mul (hs.pow A)).mul
      ((PolyBound.const (L*(C:ℝ)^A)).mul (hs.pow A))
  have hd : PolyBound (fun n => dropLoss A C n L) :=
    (h.mul (((PolyBound.const 2).mul h).add (PolyBound.const 1))).mul hp
  have ht : PolyBound (fun n => slotLoss A C n L) :=
    ((PolyBound.const (A+1)).mul (hs.pow A)).mul
      ((PolyBound.const (L*(C:ℝ)^A)).mul (((PolyBound.const 1).add
        ((h.add (PolyBound.const 2)).mul (PolyBound.const 2))).mul
        ((((PolyBound.const 3).mul h).add (PolyBound.const 10)).pow A)))
  have hw := (PolyBound.const 12).mul (h.pow 2)
  have hJ := PolyBound.const J
  have hp' : PolyBound (fun n => pairLoss A C n L) :=
    (hw.mul ((PolyBound.const 7).mul hs)).mul
      ((PolyBound.const ((2:ℝ)^A*(L*(C:ℝ)^A))).mul hp)
  have hr : PolyBound (fun n => rowLoss A C n L J) :=
    (hw.mul ht).add (hJ.mul (((PolyBound.const 4).mul hd).add
      (((PolyBound.const 8).mul hs).mul hJ)))
  have hm : PolyBound (fun n => markLoss A C n L J) :=
    (((hs.mul h).mul (PolyBound.const (L*(C:ℝ)^A))).mul (hJ.pow 2))
  have hx : PolyBound (fun n => modelLoss n J) := (h.mul hs).mul hJ
  exact ((hp'.add (hJ.mul hr)).add hm).add (hJ.mul hx)

end

end FFSum.Pattern.Degree

end PatternPolyTail
