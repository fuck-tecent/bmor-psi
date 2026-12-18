import Conjectures.Goldbach.FfsumOdd.PatternRows

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternPolyTail in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternPairsRaw

/-!
# 端点对中坏样本的计数

先允许重复因子、公共因子，再将这些样本从实际主和中去掉。
完整端点自身的坏集按 j 次计数。另一端使用减法的单射性，改按 d 次计数。
-/

namespace OddGoldbach.Pattern.Degree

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
      ((j:ℝ)+1)*(𝓺:ℝ)^j*tail y + (((d:ℝ)+1)*(𝓺:ℝ)^d*tail y + n*(𝓺:ℝ)^d*tail y) := by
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
      (1+2*(𝓺:ℝ))*((n:ℝ)+1)*(𝓺:ℝ)^j*tail y := by
  have ht := tail_pos y
  have hh := h.scale
  have hj := h.range.2.2.2.1
  have hd := h.range.2.1
  refine (OddGoldbach.Pattern.Degree.sample_bad hf y d j).trans ?_
  calc
    _ ≤ ((n:ℝ)+1)*(𝓺:ℝ)^j*tail y + (((n:ℝ)+1)*((𝓺:ℝ)*(𝓺:ℝ)^j)*tail y +
        ((n:ℝ)+1)*((𝓺:ℝ)*(𝓺:ℝ)^j)*tail y) := by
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

end OddGoldbach.Pattern.Degree

end PatternPairsRaw

section PatternExpandedRows

/-!
# 宽松样本与标记行的交换

统一按未标记端点求和后，用有限 Fubini 交换到逐标记行。
去掉异常样本之前权重允许重复素因子，交换本身完全精确。
-/

namespace OddGoldbach.Pattern.Degree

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
  (4*(𝓺:ℝ))*(n:ℝ)^2 * ((1+2*(𝓺:ℝ))*(n+1)) * ((2:ℝ)^A * (L*(C:ℝ)^A) * packLoss A C n L)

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

end OddGoldbach.Pattern.Degree

end PatternExpandedRows

section PatternRowNormalization

/-!
# 单行归一化和误差分离

先把有序槽位的主项化成两个模型权的乘积，余下的修正正是单位模数和
奇异乘积之比。随后用一个纯实数不等式隔离两类误差。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

variable {n d j l e y k A C : ℕ} {F E : Poly} {g : Test Poly} {L : ℝ}

/-- 主项的标准化修正。 -/
def correction (y n e : ℕ) (F E : Poly) : ℝ :=
  singular y F / singular n F * ((𝓺:ℝ)^e / phi E)

/-- 修正系数非负。 -/
theorem correction_nonneg (y n e : ℕ) (F E : Poly) : 0 ≤ correction y n e F E :=
  mul_nonneg (div_nonneg (singular_pos y F).le (singular_pos n F).le) (by positivity)

/-- 归一化的主项系数精确分解。 -/
theorem Adjacent.normalize_main (h : Adjacent n d j l) (hn : 0 < n) (y e : ℕ)
    (F E : Poly) :
    unitWeight n F * mainCoeff y l F E =
    tail e * (d * euler y) * correction y n e F E * (j/(𝓺:ℝ)^j) := by
  rw [unitWeight,h.total,mainCoeff,tail,correction]
  have he := congrArg (fun t : ℕ => (𝓺:ℝ)^t) (h.shift hn)
  rw [pow_add] at he
  rw [← he]
  have hp : (𝓺:ℝ)^e ≠ 0 := by positivity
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
      tail e * (d * euler y) * correction y n e F E * (j/(𝓺:ℝ)^j * units y j A E g)| ≤
      tail e * (d * euler y) * correction y n e F E * sieveRate k *
        (j/(𝓺:ℝ)^j * units y j A E (fun S => |g S|)) +
      tail e * ((4*(𝓺:ℝ))*(n:ℝ)^2 * slotLoss A C n L * tail y) := by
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

end OddGoldbach.Pattern.Degree

end PatternRowNormalization

section PatternSingleRow

/-!
# 与给定多项式互素的单个标记

无论标记在哪一端，消去全体有序槽位后的主项均为相同的欧拉因子，
其后乘以完整端点模型。这里只要求该模型的绝对均值至多为 J。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

variable {n d j l e y k A C : ℕ} {F E : Poly} {g : Test Poly} {L J : ℝ}

/-- 单个标记的特征与坏点误差多项式。 -/
def rowLoss (A C n : ℕ) (L J : ℝ) : ℝ :=
  (4*(𝓺:ℝ))*(n:ℝ)^2 * slotLoss A C n L + J*(4*dropLoss A C n L + 8*((n:ℝ)+1)*J)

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
  have hv : (j:ℝ)/(𝓺:ℝ)^j * units y j A E (fun S => |g S|) ≤ J + dropLoss A C n L * tail y :=
    (sub_le_iff_le_add'.mp (abs_le.mp hV).2).trans (add_le_add hm le_rfl)
  exact row_algebra (X := unitWeight n F * sift y d j A F E g)
    (t := tail e) (p := d * euler y) (q := correction y n e F E) (R := sieveRate k)
    (U := (j:ℝ)/(𝓺:ℝ)^j * units y j A E g) (V := (j:ℝ)/(𝓺:ℝ)^j * units y j A E (fun S => |g S|))
    (m := model y j g) (J := J) (D := dropLoss A C n L) (Q := 8*((n:ℝ)+1))
    (r := tail y) (B := (4*(𝓺:ℝ))*(n:ℝ)^2 * slotLoss A C n L)
    (tail_pos e).le (mul_nonneg (by positivity) (euler_pos y).le)
    hp (correction_nonneg y n e F E) hu hq (tail_pos y).le
    (rate_nonneg k) hk (dropLoss_nonneg _ _ _ hl) (by positivity)
    hmodel hU hv
    (scale_transfer h hf hy hn hE hc hs hg hl hC A)

end

end OddGoldbach.Pattern.Degree

end PatternSingleRow

section PatternComplement

/-!
# 独立模型中的正余因子密度

与有符号和不同，正的余因子密度需要另减去含平方因子的样本。
这部分与标记因子相交的样本都按一次大素因子损失收费。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

variable {y d e k : ℕ} {E : Poly}

/-- 余因子在粗糙无平方集合中避开标记的密度。 -/
def remainder (y d : ℕ) (E : Poly) : ℝ :=
  (((modelSet y d).filter fun X => Disjoint (factors E) (factors X)).card:ℝ)/(𝓺:ℝ)^d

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
      (((modelSet y d).filter (fun X => ¬p X)).card:ℝ)/(𝓺:ℝ)^d +
      ((rawSet y d \ modelSet y d).card:ℝ)/(𝓺:ℝ)^d := by
    change ((rawSet y d).card:ℝ)/(𝓺:ℝ)^d = _
    rw [he,Nat.cast_add,Nat.cast_add,add_div,add_div]
    rfl
  have hr := (div_le_iff₀ (by positivity : (0:ℝ)<(𝓺:ℝ)^d)).mpr
    (show ((rawSet y d \ modelSet y d).card:ℝ) ≤ ((d:ℝ)+1)*tail y*(𝓺:ℝ)^d from
      (repeats_bound y d).trans_eq (by ring))
  have ht := overlap_rate hE d
  rw [one_div,inv_pow,← one_div,← tail] at ht
  rw [hg,abs_sub_comm,show ∀ a b c : ℝ, a+b+c-a=b+c by intros; ring,abs_of_nonneg
    (by positivity : (0:ℝ) ≤ (((modelSet y d).filter (fun X => ¬p X)).card:ℝ)/(𝓺:ℝ)^d +
      ((rawSet y d \ modelSet y d).card:ℝ)/(𝓺:ℝ)^d)]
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

end OddGoldbach.Pattern.Degree

end PatternComplement

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternPolyTail in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternMarkMean

/-!
# 标记系数和参考主项的加总

主项相对误差沿标记系数的绝对均值求和，因而只损失粗糙比的固定次多项式。
与目标不互素的标记是例外项，已有 3⁻ʸ 的损失，可以用较大的指数权上界。
-/

namespace OddGoldbach.Pattern.Degree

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

end OddGoldbach.Pattern.Degree

end PatternMarkMean

section PatternRowsModel

/-!
# 完整模型的逐标记比较

把标记端的取子集求和改写为标记和余因子两层，精确保留余因子无平方且
与标记不交的条件。无符号测试只在标记不超过半长的情形非零，余因子上的
分块筛因而有效。
-/

namespace OddGoldbach.Pattern.Degree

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

end OddGoldbach.Pattern.Degree

end PatternRowsModel

section PatternComparison

/-!
# 有限无符号比较定理

固定标记的最大次数，假设半长度内能容纳标记、筛预算及一次大素因子节省。
归一化误差由两类显式项给出。分块筛的相对误差只带三个参考均值，
其余多项式损失都乘以 3⁻ʸ。
-/

namespace OddGoldbach.Pattern.Degree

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

end OddGoldbach.Pattern.Degree

end PatternComparison

section PatternPolyTail

/-!
# 固定次数损失与指数衰减

用常数乘单项式控制所有非主项的损失系数。总次数除以固定正整数的下取整
仍然线性增长，故这一控制对于筛法相对误差和大素点尾和都适用。
-/

namespace OddGoldbach.Pattern.Degree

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
  have hw := (PolyBound.const (4*(𝓺:ℝ))).mul (h.pow 2)
  have hJ := PolyBound.const J
  have hp' : PolyBound (fun n => pairLoss A C n L) :=
    (hw.mul ((PolyBound.const (1+2*(𝓺:ℝ))).mul hs)).mul
      ((PolyBound.const ((2:ℝ)^A*(L*(C:ℝ)^A))).mul hp)
  have hr : PolyBound (fun n => rowLoss A C n L J) :=
    (hw.mul ht).add (hJ.mul (((PolyBound.const 4).mul hd).add
      (((PolyBound.const 8).mul hs).mul hJ)))
  have hm : PolyBound (fun n => markLoss A C n L J) :=
    (((hs.mul h).mul (PolyBound.const (L*(C:ℝ)^A))).mul (hJ.pow 2))
  have hx : PolyBound (fun n => modelLoss n J) := (h.mul hs).mul hJ
  exact ((hp'.add (hJ.mul hr)).add hm).add (hJ.mul hx)

end

end OddGoldbach.Pattern.Degree

end PatternPolyTail

end
