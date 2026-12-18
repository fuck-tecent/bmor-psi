import Mathlib
import Conjectures.Goldbach.FfsumOdd.Rectangle
import Conjectures.Goldbach.FfsumOdd.PatternMoments
import Conjectures.Goldbach.FfsumOdd.Strip
import Conjectures.Goldbach.FfsumOdd.RoughTools

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternProfile in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternShift

/-!
# 未标记平方的多重集换元

M 是完整素因子多重集。原来的三重标记为 T、A、B，其中 A、B 无重且
T+A+B ≤ M。把已经在 T 中用尽的每一种素因子各抽出一次，组成 C，
再把标记变为 (T−C,A+C,B+C)。两个含公共部分的标记保持原状，
两侧 Möbius 符号同时变化，乘积保持原状。

换元后公共部分 U 只须满足 U+M.dedup ≤ M，其余两个标记各自独立地
取 M.dedup 的任意子集。即使 M 有重，这仍然是一一对应。
-/

namespace OddGoldbach.Pattern.Transfer

noncomputable section

/-- 一个素因子是否至少出现一次。 -/
private def bit (m : ℕ) := min m 1

/-- 在公共部分已用尽的种类要抽出一次。 -/
private def shiftCount (m t : ℕ) := bit m - bit (m-t)

/-- 换元后从两标记共同出现的种类中辨认抽出部分。 -/
private def backCount (m u a b : ℕ) := min a b - bit (m-u-bit m)

/-- 单个素因子上的正向约束及逆向恢复。 -/
private theorem forward_nat (m t a b : ℕ) (ha : a ≤ bit m) (hb : b ≤ bit m)
    (ht : t+a+b ≤ m) :
    let c := shiftCount m t
    c ≤ t ∧ a+c ≤ bit m ∧ b+c ≤ bit m ∧ t-c+bit m ≤ m ∧
      backCount m (t-c) (a+c) (b+c) = c := by
  unfold shiftCount backCount bit at *
  dsimp only
  omega

/-- 单个素因子上的逆向约束及正向恢复。 -/
private theorem backward_nat (m u a b : ℕ) (ha : a ≤ bit m) (hb : b ≤ bit m)
    (hu : u+bit m ≤ m) :
    let c := backCount m u a b
    c ≤ a ∧ c ≤ b ∧ u+c+(a-c)+(b-c) ≤ m ∧ shiftCount m (u+c) = c := by
  unfold shiftCount backCount bit at *
  dsimp only
  omega

variable {α : Type*} [DecidableEq α]

/-- 公共标记与左右两个标记。 -/
abbrev Triple (α : Type*) := Multiset α × Multiset α × Multiset α

/-- 提取已在公共标记中耗尽的种类。 -/
def shift (M T : Multiset α) : Multiset α := M.dedup - (M-T).dedup

/-- 从正向映像恢复抽出的种类。 -/
def back (M U A B : Multiset α) : Multiset α :=
  (A ∩ B) - (M-U-M.dedup).dedup

/-- 原三重标记所满足的限制。 -/
def Raw (M : Multiset α) (p : Triple α) : Prop :=
  p.2.1 ≤ M.dedup ∧ p.2.2 ≤ M.dedup ∧ p.1+p.2.1+p.2.2 ≤ M

/-- 换元后的独立标记所满足的限制。 -/
def Free (M : Multiset α) (p : Triple α) : Prop :=
  p.2.1 ≤ M.dedup ∧ p.2.2 ≤ M.dedup ∧ p.1+M.dedup ≤ M

/-- 正向换元。 -/
def forward (M : Multiset α) (p : Triple α) : Triple α :=
  let c := shift M p.1
  (p.1-c,p.2.1+c,p.2.2+c)

/-- 反向换元。 -/
def backward (M : Multiset α) (p : Triple α) : Triple α :=
  let c := back M p.1 p.2.1 p.2.2
  (p.1+c,p.2.1-c,p.2.2-c)

/-- 每类素因子的计数对去重取最小值。 -/
private theorem count_bit (x : α) (M : Multiset α) :
    M.dedup.count x = bit (M.count x) := by
  rw [Multiset.count_dedup,bit]
  split_ifs with h
  · have hh := Multiset.count_pos.mpr h
    omega
  · rw [Multiset.count_eq_zero_of_notMem h,zero_min]

/-- 正向换元的逐项计数。 -/
private theorem count_shift (x : α) (M T : Multiset α) :
    (shift M T).count x = shiftCount (M.count x) (T.count x) := by
  simp only [shift,shiftCount,Multiset.count_sub,count_bit]

/-- 反向换元的逐项计数。 -/
private theorem count_back (x : α) (M U A B : Multiset α) :
    (back M U A B).count x = backCount (M.count x) (U.count x) (A.count x) (B.count x) := by
  simp only [back,backCount,Multiset.count_sub,Multiset.count_inter,count_bit]

/-- 正向换元满足约束，且反向抽取集合精确恢复。 -/
theorem forward_data {M T A B : Multiset α} (h : Raw M (T,A,B)) :
    shift M T ≤ T ∧ Free M (forward M (T,A,B)) ∧
    back M (T-shift M T) (A+shift M T) (B+shift M T) = shift M T := by
  have hh (x : α) := forward_nat (M.count x) (T.count x) (A.count x) (B.count x)
    ((Multiset.count_le_of_le x h.1).trans_eq (count_bit _ _))
    ((Multiset.count_le_of_le x h.2.1).trans_eq (count_bit _ _))
    (by simpa only [Multiset.count_add] using Multiset.count_le_of_le x h.2.2)
  simp only [Free,forward,Multiset.le_iff_count,Multiset.ext,Multiset.count_add,
    Multiset.count_sub,count_shift,count_back,count_bit]
  exact ⟨fun x => (hh x).1,⟨fun x => (hh x).2.1,fun x => (hh x).2.2.1,
    fun x => (hh x).2.2.2.1⟩,fun x => (hh x).2.2.2.2⟩

/-- 反向换元满足约束，且正向抽取集合精确恢复。 -/
theorem backward_data {M U A B : Multiset α} (h : Free M (U,A,B)) :
    back M U A B ≤ A ∧ back M U A B ≤ B ∧ Raw M (backward M (U,A,B)) ∧
    shift M (U+back M U A B) = back M U A B := by
  have hh (x : α) := backward_nat (M.count x) (U.count x) (A.count x) (B.count x)
    ((Multiset.count_le_of_le x h.1).trans_eq (count_bit _ _))
    ((Multiset.count_le_of_le x h.2.1).trans_eq (count_bit _ _))
    (by simpa only [Multiset.count_add,count_bit] using Multiset.count_le_of_le x h.2.2)
  have ha := (Multiset.sub_le_self A (back M U A B)).trans h.1
  have hb := (Multiset.sub_le_self B (back M U A B)).trans h.2.1
  refine ⟨?_,?_,⟨ha,hb,?_⟩,?_⟩ <;>
    simp only [backward,Multiset.le_iff_count,Multiset.ext,Multiset.count_add,
      Multiset.count_sub,count_shift,count_back]
  · exact fun x => (hh x).1
  · exact fun x => (hh x).2.1
  · exact fun x => (hh x).2.2.1
  · exact fun x => (hh x).2.2.2

/-- 正向后反向为恒等。 -/
theorem backward_forward {M : Multiset α} {p : Triple α} (h : Raw M p) :
    backward M (forward M p) = p := by
  obtain ⟨T,A,B⟩ := p
  obtain ⟨hc,_,he⟩ := forward_data h
  simp only [backward,forward,he,Multiset.sub_add_cancel hc,Multiset.add_sub_cancel_right]

/-- 反向后正向为恒等。 -/
theorem forward_backward {M : Multiset α} {p : Triple α} (h : Free M p) :
    forward M (backward M p) = p := by
  obtain ⟨U,A,B⟩ := p
  obtain ⟨ha,hb,_,he⟩ := backward_data h
  simp only [backward,forward,he,Multiset.sub_add_cancel ha,Multiset.sub_add_cancel hb,
    Multiset.add_sub_cancel_right]

end

end OddGoldbach.Pattern.Transfer

end PatternShift

section PatternPositive

/-!
# 重复因子上的平方扩张正性

经由前一模块的双射，允许任意重数的四元卷积在每个固定完整因子多重集上
都是一串平方的和。保留公共基点为空的平方即得所需原平方。这个逐点不等式
省去了对交叠及非无平方样本作事后误差估计的步骤。
-/

namespace OddGoldbach.Pattern.Transfer

open Finset

noncomputable section

variable {α : Type*}

/-- 多重集按总重数取奇偶符号。 -/
def parity (A : Multiset α) : ℝ := (-1:ℝ)^A.card

/-- 三重标记的贡献，测试函数 f 可以依赖整个标记。 -/
def weight (f : Multiset α → ℝ) (p : Triple α) : ℝ :=
  (parity p.2.1 * f (p.1+p.2.1)) * (parity p.2.2 * f (p.1+p.2.2))

/-- 多重集和的符号为两个符号之积。 -/
theorem parity_add (A B : Multiset α) : parity (A+B) = parity A * parity B := by
  rw [parity,Multiset.card_add,pow_add]
  rfl

/-- 符号的平方为一。 -/
theorem parity_sq (A : Multiset α) : parity A * parity A = 1 := by
  rw [parity,← mul_pow,neg_one_mul,neg_neg,one_pow]

variable [DecidableEq α]

/-- 所有子多重集，每个只列一次。 -/
def sublists (M : Multiset α) : Finset (Multiset α) := M.powerset.toFinset

/-- 可选原始三重标记。 -/
def rawSet (M : Multiset α) : Finset (Triple α) :=
  (sublists M ×ˢ (sublists M.dedup ×ˢ sublists M.dedup)).filter
    fun p => p.1+p.2.1+p.2.2 ≤ M

/-- 换元后公共部分的独立取值集合。 -/
def bases (M : Multiset α) : Finset (Multiset α) :=
  (sublists M).filter fun U => U+M.dedup ≤ M

/-- 换元后的三重标记集是直接积。 -/
def freeSet (M : Multiset α) : Finset (Triple α) :=
  bases M ×ˢ (sublists M.dedup ×ˢ sublists M.dedup)

/-- 子多重集判据。 -/
theorem mem_sublists {M A : Multiset α} : A ∈ sublists M ↔ A ≤ M := by
  rw [sublists,Multiset.mem_toFinset,Multiset.mem_powerset]

/-- 原三重标记的集合成员判据。 -/
theorem mem_rawSet {M : Multiset α} {p : Triple α} : p ∈ rawSet M ↔ Raw M p := by
  simp only [rawSet,mem_filter,mem_product,mem_sublists,Raw]
  exact ⟨fun h => ⟨h.1.2.1,h.1.2.2,h.2⟩,
    fun h => ⟨⟨(le_add_right (le_add_right le_rfl)).trans h.2.2,h.1,h.2.1⟩,h.2.2⟩⟩

/-- 独立三重标记的集合成员判据。 -/
theorem mem_freeSet {M : Multiset α} {p : Triple α} : p ∈ freeSet M ↔ Free M p := by
  simp only [freeSet,bases,mem_filter,mem_product,mem_sublists,Free]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.2⟩,
    fun h => ⟨⟨(le_add_right le_rfl).trans h.2.2,h.2.2⟩,h.1,h.2.1⟩⟩

/-- 换元保持两个完整标记及符号乘积。 -/
theorem forward_weight (f : Multiset α → ℝ) {M : Multiset α} {p : Triple α}
    (h : Raw M p) : weight f (forward M p) = weight f p := by
  obtain ⟨T,A,B⟩ := p
  have hc := (forward_data h).1
  have he (U : Multiset α) : T-shift M T + (U+shift M T) = T+U := by
    rw [add_comm U,← add_assoc,Multiset.sub_add_cancel hc]
  simp only [weight,forward,he,parity_add]
  calc
    _ = (parity (shift M T) * parity (shift M T)) *
        (parity A * f (T+A) * (parity B * f (T+B))) := by ring
    _ = _ := by rw [parity_sq,one_mul]

/-- 固定完整因子多重集上的四元卷积是若干平方的和。 -/
theorem sum_squares (M : Multiset α) (f : Multiset α → ℝ) :
    (∑ p ∈ rawSet M, weight f p) =
      ∑ U ∈ bases M, (∑ A ∈ sublists M.dedup, parity A * f (U+A))^2 := by
  calc
    _ = ∑ p ∈ freeSet M, weight f p := by
      refine sum_bij' (fun p _ => forward M p) (fun p _ => backward M p) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨T,A,B⟩ hp
        exact mem_freeSet.mpr (forward_data (mem_rawSet.mp hp)).2.1
      · rintro ⟨U,A,B⟩ hp
        exact mem_rawSet.mpr (backward_data (mem_freeSet.mp hp)).2.2.1
      · exact fun _ hp => backward_forward (mem_rawSet.mp hp)
      · exact fun _ hp => forward_backward (mem_freeSet.mp hp)
      · exact fun _ hp => (forward_weight f (mem_rawSet.mp hp)).symm
    _ = _ := by
      rw [freeSet,sum_product]
      refine sum_congr rfl fun U _ => ?_
      rw [sum_product,sq,sum_mul]
      refine sum_congr rfl fun A _ => ?_
      rw [mul_sum]
      rfl

/-- 在去重多重集上选择子多重集，等价于在支撑的幂集上选择子集。 -/
theorem support_sum (M : Multiset α) (f : Multiset α → ℝ) :
    (∑ S ∈ M.toFinset.powerset, sign S * f S.val) =
      ∑ A ∈ sublists M.dedup, parity A * f A := by
  refine sum_bij (fun S _ => S.val) ?_ ?_ ?_ ?_
  · intro S hs
    rw [mem_sublists,← Multiset.toFinset_val M,val_le_iff]
    exact mem_powerset.mp hs
  · exact fun _ _ _ _ h => Finset.val_injective h
  · intro A ha
    have h := mem_sublists.mp ha
    have hA := Multiset.nodup_of_le h (Multiset.nodup_dedup M)
    refine ⟨⟨A,hA⟩,mem_powerset.mpr (val_le_iff.mp ?_),rfl⟩
    rw [Multiset.toFinset_val]
    exact h
  · intros
    rfl

/-- 只保留基点为空的平方。对有重复因子的完整多项式同样有效。 -/
theorem support_square_le (M : Multiset α) (f : Multiset α → ℝ) :
    (∑ S ∈ M.toFinset.powerset, sign S * f S.val)^2 ≤ ∑ p ∈ rawSet M, weight f p := by
  have h₀ : (0 : Multiset α) ∈ bases M := by
    rw [bases,mem_filter,mem_sublists,zero_add]
    exact ⟨Multiset.zero_le _,Multiset.dedup_le _⟩
  rw [sum_squares,support_sum]
  simpa only [zero_add] using single_le_sum
    (f := fun U : Multiset α => (∑ A ∈ sublists M.dedup, parity A * f (U+A))^2)
    (fun _ _ => sq_nonneg _) h₀

end

end OddGoldbach.Pattern.Transfer

end PatternPositive

section PatternTriple

/-!
# 将多重集的正性结论传给首一多项式

初始三元组 (T,A,B) 表示公共因子以及两个单独的因子。乘积整除 F 即可，
没有两两互素的限制。A、B 的非无平方项被 Möbius 权自动抹去。
-/

namespace OddGoldbach.Pattern.Transfer

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

noncomputable section

/-- 三个首一除子。 -/
abbrev Triad := Poly × Poly × Poly

/-- 三元组的乘积。 -/
def prod3 (p : Triad) : Poly := p.1*p.2.1*p.2.2

/-- 满足全部首一及整除条件的多项式三元组。 -/
def Valid (F : Poly) (p : Triad) : Prop :=
  p.1.Monic ∧ p.2.1.Monic ∧ p.2.2.Monic ∧ prod3 p ∣ F

/-- 两个带 Möbius 权的单独部分无重。 -/
def Clean (p : Triad) : Prop :=
  (normalizedFactors p.2.1).Nodup ∧ (normalizedFactors p.2.2).Nodup

/-- 先取规范分解。 -/
def decompose (p : Triad) : Triple Poly :=
  (normalizedFactors p.1,normalizedFactors p.2.1,normalizedFactors p.2.2)

/-- 反过来取各自的多重集乘积。 -/
def assemble (p : Triple Poly) : Triad := (p.1.prod,p.2.1.prod,p.2.2.prod)

/-- 多项式三元组的权重，测试函数只输入完整的两侧标记。 -/
def polyWeight (f : Poly → ℝ) (p : Triad) : ℝ :=
  (μ p.2.1 * f (p.1*p.2.1)) * (μ p.2.2 * f (p.1*p.2.2))

/-- 对任一子多重集重构出的乘积仍首一，且重新分解恢复它。 -/
theorem subproduct {F : Poly} {A : Multiset Poly} (h : A ≤ normalizedFactors F) :
    A.prod.Monic ∧ normalizedFactors A.prod = A := by
  have hm (P : Poly) (hp : P ∈ A) := factor_monic (A := F) (Multiset.mem_of_le h hp)
  have hi (P : Poly) (hp : P ∈ A) := irreducible_of_normalized_factor P (Multiset.mem_of_le h hp)
  constructor
  · simpa only [Multiset.map_id'] using monic_multiset_prod_of_monic A (fun P => P) hm
  · rw [normalizedFactors_prod_eq A hi]
    exact (Multiset.map_congr (f := normalize) (g := fun x => x) rfl
      (fun P hp => (hm P hp).normalize_eq_self)).trans (Multiset.map_id' _)

/-- 原始因子三重标记可直接重构成合格的多项式标记。 -/
theorem assemble_raw {F : Poly} (hf : F.Monic) {p : Triple Poly}
    (h : Raw (normalizedFactors F) p) :
    Valid F (assemble p) ∧ Clean (assemble p) ∧ decompose (assemble p) = p := by
  obtain ⟨T,A,B⟩ := p
  change A ≤ _ ∧ B ≤ _ ∧ T+A+B ≤ _ at h
  have ht : T ≤ normalizedFactors F := (le_add_right (le_add_right le_rfl)).trans h.2.2
  obtain ⟨mt,et⟩ := subproduct ht
  obtain ⟨ma,ea⟩ := subproduct (h.1.trans (Multiset.dedup_le _))
  obtain ⟨mb,eb⟩ := subproduct (h.2.1.trans (Multiset.dedup_le _))
  have hd := (Multiset.prod_dvd_prod_of_le h.2.2).trans (monic_factorization hf).dvd
  simp only [Multiset.prod_add] at hd
  refine ⟨⟨mt,ma,mb,hd⟩,?_,?_⟩
  · simp only [Clean,assemble,ea,eb]
    exact ⟨Multiset.nodup_of_le h.1 (Multiset.nodup_dedup _),
      Multiset.nodup_of_le h.2.1 (Multiset.nodup_dedup _)⟩
  · simp only [decompose,assemble,et,ea,eb]

/-- 规范分解把合格且两个单独部分无重的标记送回原始三重标记。 -/
theorem decompose_valid {F : Poly} (hf : F.Monic) {p : Triad} (h : Valid F p) (hc : Clean p) :
    Raw (normalizedFactors F) (decompose p) ∧ assemble (decompose p) = p := by
  obtain ⟨T,A,B⟩ := p
  obtain ⟨mt,ma,mb,hd⟩ := h
  have ht : T.Monic := mt
  have ha : A.Monic := ma
  have hb : B.Monic := mb
  have hu := (dvd_iff_normalizedFactors_le_normalizedFactors
    ((ht.mul ha).mul hb).ne_zero hf.ne_zero).mp hd
  rw [normalizedFactors_mul (ht.mul ha).ne_zero hb.ne_zero,
    normalizedFactors_mul ht.ne_zero ha.ne_zero] at hu
  have hx : normalizedFactors A ≤ normalizedFactors F :=
    (le_add_right (le_add_left le_rfl)).trans hu
  have hy : normalizedFactors B ≤ normalizedFactors F := (le_add_left le_rfl).trans hu
  refine ⟨⟨hc.1.le_dedup_iff_le.mpr hx,hc.2.le_dedup_iff_le.mpr hy,hu⟩,?_⟩
  simp only [assemble,decompose,monic_factorization ht,monic_factorization ha,monic_factorization hb]

/-- 重构后两侧标记的测试值和符号均保持不变。 -/
theorem assemble_weight (f : Poly → ℝ) {F : Poly} (hf : F.Monic) {p : Triple Poly}
    (h : Raw (normalizedFactors F) p) :
    weight (fun A => f A.prod) p = polyWeight f (assemble p) := by
  obtain ⟨_,hc,he⟩ := assemble_raw hf h
  have ha : normalizedFactors (assemble p).2.1 = p.2.1 := congrArg (fun z => z.2.1) he
  have hb : normalizedFactors (assemble p).2.2 = p.2.2 := congrArg (fun z => z.2.2) he
  rw [polyWeight,μ,μ,ite_eq_left hc.1,ite_eq_left hc.2,ha,hb]
  simp only [weight,parity,Multiset.prod_add,assemble]

/-- 对固定 F 的所有合格三元组求和，非无平方项可无条件补回。 -/
theorem raw_transfer (f : Poly → ℝ) {F : Poly} (hf : F.Monic)
    {V : Finset Triad} (hv : ∀ p, p ∈ V ↔ Valid F p) :
    (∑ p ∈ rawSet (normalizedFactors F), weight (fun A => f A.prod) p) =
      ∑ p ∈ V, polyWeight f p := by
  calc
    _ = ∑ p ∈ V.filter Clean, polyWeight f p := by
      refine sum_bij' (fun p _ => assemble p) (fun p _ => decompose p) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨h,hc,_⟩ := assemble_raw hf (mem_rawSet.mp hp)
        exact mem_filter.mpr ⟨(hv _).mpr h,hc⟩
      · intro p hp
        obtain ⟨hh,hc⟩ := mem_filter.mp hp
        exact mem_rawSet.mpr (decompose_valid hf ((hv _).mp hh) hc).1
      · exact fun _ hp => (assemble_raw hf (mem_rawSet.mp hp)).2.2
      · intro p hp
        obtain ⟨hh,hc⟩ := mem_filter.mp hp
        exact (decompose_valid hf ((hv _).mp hh) hc).2
      · exact fun _ hp => assemble_weight f hf (mem_rawSet.mp hp)
    _ = _ := by
      refine sum_subset (filter_subset _ _) fun p hp hn => ?_
      by_cases ha : (normalizedFactors p.2.1).Nodup
      · have hb : ¬(normalizedFactors p.2.2).Nodup :=
          fun h => hn (mem_filter.mpr ⟨hp,ha,h⟩)
        simp [polyWeight,μ,hb]
      · simp [polyWeight,μ,ha]

/-- 任意首一 F 的原始标记平方由未加互素限制的三元组和控制。 -/
theorem polynomial_square_le (f : Poly → ℝ) {F : Poly} (hf : F.Monic)
    {V : Finset Triad} (hv : ∀ p, p ∈ V ↔ Valid F p) :
    (∑ A ∈ (factors F).powerset, sign A * f A.val.prod)^2 ≤
      ∑ p ∈ V, polyWeight f p := by
  rw [← raw_transfer f hf hv]
  exact support_square_le _ (fun A => f A.prod)

end

end OddGoldbach.Pattern.Transfer

end PatternTriple

section PatternCube

/-!
# 从标记平方到次数盒中的三重和

按端点次数 d 归一化，半径为 H，次数尺度即 L=dH。把测试权的分母提出后，
只需在三重标记盒中保留各自次数不超过 K 的部分，其中 L ≤ K+1。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial Transfer
open scoped Classical

noncomputable section

/-- 按原始端点次数归一化的素因子质量。 -/
def normDeg (d : ℝ) (P : Poly) : ℝ := P.natDegree/d

/-- 多项式截断权，此处尚未除以 dH。 -/
def polyLine (L : ℝ) (P : Poly) : ℝ := line L P.natDegree

/-- 三个粗糙首一多项式，各自次数均不超过 K。 -/
def cube (y K : ℕ) : Finset Triad :=
  roughBox y K ×ˢ (roughBox y K ×ˢ roughBox y K)

/-- 三重盒的成员条件。 -/
theorem mem_cube {p : Triad} {y K : ℕ} :
    p ∈ cube y K ↔ p.1 ∈ roughBox y K ∧ p.2.1 ∈ roughBox y K ∧ p.2.2 ∈ roughBox y K := by
  rw [cube,mem_product,mem_product]

/-- 盒随次数界单调。 -/
theorem cube_mono {y K n : ℕ} (h : K ≤ n) : cube y K ⊆ cube y n := by
  have hm : roughBox y K ⊆ roughBox y n := by
    intro D hd
    obtain ⟨he,hf⟩ := mem_roughBox.mp hd
    exact mem_roughBox.mpr ⟨he.trans h,hf⟩
  intro p hp
  obtain ⟨ht,ha,hb⟩ := mem_cube.mp hp
  exact mem_cube.mpr ⟨hm ht,hm ha,hm hb⟩

/-- 任一首一除子继承原多项式的次数上界与粗糙性。 -/
theorem divisor_box {y n : ℕ} {F D : Poly} (hf : F ∈ (monics n).filter (rough y))
    (hm : D.Monic) (hd : D ∣ F) : D ∈ roughBox y n := by
  obtain ⟨hf,hr⟩ := mem_filter.mp hf
  obtain ⟨hu,he⟩ := mem_monics.mp hf
  exact mem_roughBox.mpr ⟨(natDegree_le_of_dvd hd hu.ne_zero).trans he.le,hm,
    fun P hp h => hr P hp (h.trans hd)⟩

/-- 次数 n 的原始盒恰好覆盖某个有效 F 的所有合格三元组。 -/
theorem valid_cube {y n : ℕ} {F : Poly} (hf : F ∈ (monics n).filter (rough y)) (p : Triad) :
    p ∈ (cube y n).filter (fun q => prod3 q ∣ F) ↔ Valid F p := by
  rw [mem_filter,mem_cube]
  constructor
  · rintro ⟨⟨ht,ha,hb⟩,hd⟩
    exact ⟨(mem_roughBox.mp ht).2.1,(mem_roughBox.mp ha).2.1,(mem_roughBox.mp hb).2.1,hd⟩
  · rintro ⟨ht,ha,hb,hd⟩
    have hta : p.1*p.2.1 ∣ F := (dvd_mul_right _ p.2.2).trans hd
    exact ⟨⟨divisor_box hf ht ((dvd_mul_right _ _).trans hta),
      divisor_box hf ha ((dvd_mul_left _ _).trans hta),
      divisor_box hf hb ((dvd_mul_left _ _).trans hd)⟩,hd⟩

/-- 一个标记的质量等于其素因子乘积次数除以端点尺度。 -/
theorem mass_normDeg (d : ℝ) {F : Poly} {A : Finset Poly} (h : A ⊆ factors F) :
    mass (normDeg d) A = (A.val.prod.natDegree:ℝ)/d := by
  have he : A.val.prod.natDegree = ∑ P ∈ A, P.natDegree := by
    rw [prod_val]
    exact natDegree_prod_of_monic (s := A) (f := fun P => P) (fun P hp => factor_monic (A := F) (Multiset.mem_toFinset.mp (h hp)))
  rw [he,Nat.cast_sum,sum_div]
  rfl

/-- 线性截断的归一化。 -/
theorem line_taper {d H : ℝ} (hd : 0 < d) (hh : 0 < H) (m : ℕ) :
    line (d*H) m = d*H*taper H (m/d) := by
  have he : d*H*(1-((m:ℝ)/d)/H) = d*H-m := by field_simp
  rw [taper,mul_max_of_nonneg _ _ (mul_pos hd hh).le,mul_zero,he,line]

/-- 已在三重次数盒外的项至少有一个线性截断为零。 -/
theorem outside_cube {y n K : ℕ} {p : Triad} {L : ℝ}
    (hL : L ≤ (K:ℝ)+1) (hp : p ∈ cube y n) (hn : p ∉ cube y K) :
    polyWeight (polyLine L) p = 0 := by
  obtain ⟨ht,ha,hb⟩ := mem_cube.mp hp
  obtain ⟨_,mt,rt⟩ := mem_roughBox.mp ht
  obtain ⟨_,ma,ra⟩ := mem_roughBox.mp ha
  obtain ⟨_,mb,rb⟩ := mem_roughBox.mp hb
  have hz {m : ℕ} (he : K < m) : line L m = 0 := by
    apply line_zero
    exact hL.trans (by exact_mod_cast he)
  rw [polyWeight,polyLine,polyLine,natDegree_mul mt.ne_zero ma.ne_zero,
    natDegree_mul mt.ne_zero mb.ne_zero]
  by_cases h : K < p.1.natDegree + p.2.1.natDegree
  · rw [hz h,mul_zero,zero_mul]
  have h' : K < p.1.natDegree + p.2.2.natDegree := by
    by_contra! h'
    exact hn (mem_cube.mpr ⟨mem_roughBox.mpr ⟨by omega,mt,rt⟩,mem_roughBox.mpr ⟨by omega,ma,ra⟩,
      mem_roughBox.mpr ⟨by omega,mb,rb⟩⟩)
  rw [hz h',mul_zero,mul_zero]

/-- 对每个粗糙首一多项式作逐点非负扩张，再把所有零系数移出次数盒。 -/
theorem sieve_cube {y n K : ℕ} {F : Poly} {d H : ℝ}
    (hd : 0 < d) (hh : 0 < H) (hL : d*H ≤ (K:ℝ)+1) (hk : K ≤ n)
    (hf : F ∈ (monics n).filter (rough y)) :
    (d*H)^2 * sieve (normDeg d) H (factors F) ≤
      ∑ p ∈ (cube y K).filter (fun q => prod3 q ∣ F), polyWeight (polyLine (d*H)) p := by
  have hm := (mem_monics.mp (mem_filter.mp hf).1).1
  have he : d*H * unsigned (scalar (normDeg d) (taper H)) (factors F) =
      ∑ A ∈ (factors F).powerset, sign A * polyLine (d*H) A.val.prod := by
    rw [unsigned,mul_sum]
    refine sum_congr rfl fun A ha => ?_
    rw [scalar,mass_normDeg d (mem_powerset.mp ha),polyLine,line_taper hd hh]
    ring
  rw [sieve,← mul_pow,he]
  refine (polynomial_square_le _ hm (valid_cube hf)).trans_eq ?_
  symm
  refine sum_subset (filter_subset_filter _ (cube_mono hk)) ?_
  intro p hp hn
  obtain ⟨ht,hdiv⟩ := mem_filter.mp hp
  exact outside_cube hL ht (fun h => hn (mem_filter.mpr ⟨h,hdiv⟩))

end

end OddGoldbach.Pattern.Degree

end PatternCube

section PatternCubeSum

/-!
# 三重标记按次数分层

对固定的粗糙三元组计算全部首一倍数的个数，余因子仍只要求粗糙。
三组独立因子的次数分层分别给出 R、signedR、signedR，余因子计数给出末尾
的 R。因而正性扩张恰好对接此前的四元卷积，未另加任何交叠误差。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial Transfer
open scoped Classical

noncomputable section

/-- 粗糙首一多项式的次数分层，带 Möbius 权。 -/
theorem grade_signed (y K : ℕ) (f : ℕ → ℝ) :
    (∑ A ∈ roughBox y K, μ A / (𝓺:ℝ)^A.natDegree * f A.natDegree) =
      ∑ i ∈ range (K+1), signedR y i * f i := by
  rw [roughBox_grade]
  refine sum_congr rfl fun i _ => ?_
  rw [signedR,sum_div,sum_mul]
  refine sum_congr rfl fun A hA => ?_
  rw [(mem_monics.mp (mem_filter.mp hA).1).2]

/-- 粗糙首一多项式的次数分层，使用正权。 -/
theorem grade_positive (y K : ℕ) (f : ℕ → ℝ) :
    (∑ A ∈ roughBox y K, (1:ℝ) / (𝓺:ℝ)^A.natDegree * f A.natDegree) =
      ∑ i ∈ range (K+1), R y i * f i := by
  rw [roughBox_grade]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_congr rfl (g := fun _ => (1:ℝ)/(𝓺:ℝ)^i * f i)
    (fun A hA => by rw [(mem_monics.mp (mem_filter.mp hA).1).2])]
  rw [sum_const,nsmul_eq_mul,R,density]
  ring

/-- 固定三元组时，按三个外部次数分别归一化所得的实数项。 -/
def component (y n : ℕ) (L : ℝ) (p : Triad) : ℝ :=
  (1:ℝ)/(𝓺:ℝ)^p.1.natDegree * (μ p.2.1 / (𝓺:ℝ)^p.2.1.natDegree *
    (μ p.2.2 / (𝓺:ℝ)^p.2.2.natDegree * kernel y n L p.1.natDegree p.2.1.natDegree p.2.2.natDegree))

/-- 三层独立分组，恢复数值卷积的主和。 -/
theorem component_sum (y n K : ℕ) (L : ℝ) :
    (∑ p ∈ cube y K, component y n L p) = ∑ t ∈ range (K+1), R y t * box y n K L t := by
  rw [cube,sum_product,← grade_positive y K (box y n K L)]
  refine sum_congr rfl fun T _ => ?_
  rw [sum_product,box,← grade_signed y K (fun i =>
    ∑ j ∈ range (K+1), signedR y j * kernel y n L T.natDegree i j),mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [← grade_signed y K (kernel y n L T.natDegree A.natDegree),mul_sum,mul_sum]
  rfl

/-- 计算所有合格倍数对固定三元组的贡献。 -/
theorem component_count {y n K : ℕ} {p : Triad} (L : ℝ) (hk : 3*K ≤ n)
    (hp : p ∈ cube y K) :
    (∑ F ∈ (monics n).filter (rough y), if prod3 p ∣ F then polyWeight (polyLine L) p else 0) /
      (𝓺:ℝ)^n = component y n L p := by
  obtain ⟨ht,ha,hb⟩ := mem_cube.mp hp
  obtain ⟨hkt,mt,rt⟩ := mem_roughBox.mp ht
  obtain ⟨hka,ma,ra⟩ := mem_roughBox.mp ha
  obtain ⟨hkb,mb,rb⟩ := mem_roughBox.mp hb
  have hle : p.1.natDegree+p.2.1.natDegree+p.2.2.natDegree ≤ n := by omega
  have hd : prod3 p ∈ (monics (p.1.natDegree+p.2.1.natDegree+p.2.2.natDegree)).filter
      (rough y) := by
    rw [mem_filter,mem_monics,prod3,rough_mult,rough_mult,
      natDegree_mul (mt.mul ma).ne_zero mb.ne_zero,natDegree_mul mt.ne_zero ma.ne_zero]
    exact ⟨⟨(mt.mul ma).mul mb,rfl⟩,⟨rt,ra⟩,rb⟩
  have hh (D G : Poly) (h : rough y D) : rough y (D*G) ↔ rough y G :=
    rough_mult.trans (and_iff_right h)
  rw [← sum_filter,sum_const,nsmul_eq_mul,multiple_count hh hle hd]
  -- 三个外部次数加余次数恰好为 n。
  have he : (𝓺:ℝ)^n = (𝓺:ℝ)^p.1.natDegree * (𝓺:ℝ)^p.2.1.natDegree * (𝓺:ℝ)^p.2.2.natDegree *
      (𝓺:ℝ)^(n-p.1.natDegree-p.2.1.natDegree-p.2.2.natDegree) := by
    rw [← pow_add,← pow_add,← pow_add]
    congr 1
    omega
  rw [polyWeight,polyLine,polyLine,natDegree_mul mt.ne_zero ma.ne_zero,natDegree_mul mt.ne_zero mb.ne_zero,
    component,kernel,R,density,← Nat.sub_sub,← Nat.sub_sub,he]
  field_simp

/-- 对所有粗糙首一多项式取平均，允许非无平方项。 -/
theorem sieve_average {y n K : ℕ} {d H : ℝ}
    (hd : 0 < d) (hh : 0 < H) (hL : d*H ≤ (K:ℝ)+1) (hk : 3*K ≤ n) :
    (∑ F ∈ (monics n).filter (rough y), sieve (normDeg d) H (factors F)) / (𝓺:ℝ)^n ≤
      squarePrice y n K (d*H) := by
  have he := sum_le_sum (s := (monics n).filter (rough y))
    (fun F hf => sieve_cube hd hh hL (show K ≤ n by omega) hf)
  rw [← mul_sum] at he
  have hsum :
      (∑ F ∈ (monics n).filter (rough y),
        ∑ p ∈ (cube y K).filter (fun q => prod3 q ∣ F), polyWeight (polyLine (d*H)) p) /
        (𝓺:ℝ)^n = ∑ t ∈ range (K+1), R y t * box y n K (d*H) t := by
    have ht (F : Poly) :
        (∑ p ∈ (cube y K).filter (fun q => prod3 q ∣ F), polyWeight (polyLine (d*H)) p) =
          ∑ p ∈ cube y K, if prod3 p ∣ F then polyWeight (polyLine (d*H)) p else 0 := by
      rw [sum_filter]
    simp only [ht]
    rw [sum_comm,sum_div,← component_sum]
    refine sum_congr rfl fun p hp => ?_
    exact component_count (d*H) hk hp
  rw [squarePrice,← hsum]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right he (by positivity)) (sq_nonneg _))
  apply le_of_eq
  field_simp

/-- 代入实际几何条件后的统一上界。 -/
theorem Window.sieve {y n K : ℕ} {d D H : ℝ} (h : Window y n K D (d*H))
    (hd : 0 < d) (hh : 0 < H) :
    (∑ F ∈ (monics n).filter (rough y), Pattern.sieve (normDeg d) H (factors F)) / (𝓺:ℝ)^n ≤
      (1+5*y/(d*H))*(1+64*y/D)/(d*H) := by
  have hk : 3*K ≤ n := by
    have he : (3:ℝ)*K ≤ n := by
      linarith only [h.room,h.wide.D_pos,h.K_le,h.L_pos,Nat.cast_nonneg (α := ℝ) y]
    exact_mod_cast he
  exact (sieve_average hd hh h.L_cut hk).trans h.bound

end

end OddGoldbach.Pattern.Degree

end PatternCubeSum

section PatternModel

/-!
# 单端点和双端点的比较模型

比较模型直接遍历所有粗糙、无平方因子的首一多项式，单端点质量是 n/(𝓺:ℝ)^n，
双端点独立取积。因子标号使用多项式本身，因而相同次数仍可被独立选取。
有效支撑、正性与最小质量传递到抽象模式测试所需的接口。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

noncomputable section

/-- 允许进入单端点模型的多项式。 -/
def modelSet (y n : ℕ) : Finset Poly :=
  ((monics n).filter (rough y)).filter fun F => (normalizedFactors F).Nodup

/-- 模型集的完整成员条件。 -/
theorem mem_modelSet {F : Poly} {y n : ℕ} :
    F ∈ modelSet y n ↔ F.Monic ∧ F.natDegree = n ∧ rough y F ∧ (normalizedFactors F).Nodup := by
  rw [modelSet,mem_filter,mem_filter,mem_monics]
  tauto

/-- 对单个端点，使用 n/(𝓺:ℝ)^n 的均匀样本权重。 -/
def model (y n : ℕ) : Test Poly →ₗ[ℝ] ℝ where
  toFun f := (n:ℝ)/(𝓺:ℝ)^n * ∑ F ∈ modelSet y n, f (factors F)
  map_add' := by intros; simp only [Pi.add_apply,sum_add_distrib,mul_add]
  map_smul' := by
    intros
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,RingHom.id_apply]
    ring

/-- 两端独立的模型。 -/
def tensor {α β : Type*} (a : Test α →ₗ[ℝ] ℝ) (b : Test β →ₗ[ℝ] ℝ) : Pairing α β where
  toFun f := (a f) • b
  map_add' := by intros; rw [map_add,add_smul]
  map_smul' := by intros; rw [map_smul,smul_eq_mul,mul_smul,RingHom.id_apply]

/-- 独立粗糙模型的乘积。 -/
def productModel (y n m : ℕ) : Pairing Poly Poly := tensor (model y n) (model y m)

/-- 单端点求值。 -/
theorem model_apply (y n : ℕ) (f : Test Poly) :
    model y n f = (n:ℝ)/(𝓺:ℝ)^n * ∑ F ∈ modelSet y n, f (factors F) := rfl

/-- 双端点求值恰好分解。 -/
theorem product_apply (y n m : ℕ) (f g : Test Poly) :
    productModel y n m f g = model y n f * model y m g := rfl

/-- 交换次数可交换两端。 -/
theorem product_flip (y n m : ℕ) : (productModel y n m).flip = productModel y m n := by
  ext f g
  exact mul_comm _ _

/-- 规范分解无重时，支撑乘积就是原多项式。 -/
theorem factors_prod {F : Poly} (hm : F.Monic) (hc : (normalizedFactors F).Nodup) :
    (factors F).val.prod = F := by
  rw [factors,Multiset.toFinset_val,hc.dedup,monic_factorization hm]

/-- 规范分解无重时，整体符号等于多项式 Möbius 函数。 -/
theorem factors_sign {F : Poly} (hc : (normalizedFactors F).Nodup) :
    sign (factors F) = μ F := by
  rw [sign,μ,ite_eq_left hc,factors,Finset.card_def,Multiset.toFinset_val,hc.dedup]

/-- 正次数上的合法样本形成有效模式。 -/
theorem model_good {y n : ℕ} {F : Poly} (hn : 0 < n) (hf : F ∈ modelSet y n) :
    Good (normDeg n) (factors F) := by
  obtain ⟨hm,hd,_,hc⟩ := mem_modelSet.mp hf
  constructor
  · intro P hp
    obtain ⟨hP,hi,_⟩ := (mem_factors hm.ne_zero).mp hp
    exact div_pos (by exact_mod_cast prime_deg_pos hP hi) (by positivity)
  · rw [mass_normDeg n (Subset.refl (factors F)),factors_prod hm hc,hd,div_self (by positivity)]

/-- 粗糙门槛给出逐因子的统一归一化下界。 -/
theorem model_large {y n : ℕ} {F : Poly} {z : ℝ} (hn : 0 < n)
    (hz : z*n ≤ (y:ℝ)+1) (hf : F ∈ modelSet y n) : Large (normDeg n) z (factors F) := by
  obtain ⟨hm,_,hr,_⟩ := mem_modelSet.mp hf
  intro P hp
  have he := (rough_iff hm y).mp hr P (Multiset.mem_toFinset.mp hp)
  exact (le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr (hz.trans (by exact_mod_cast he))

/-- 单侧比较测度在有效支撑上可替换测试函数。 -/
theorem model_congr {y n : ℕ} {f g : Test Poly} (hn : 0 < n)
    (he : ∀ X, Good (normDeg n) X → f X = g X) : model y n f = model y n g := by
  rw [model_apply,model_apply]
  exact congrArg (_ * ·) (sum_congr rfl fun _ hf => he _ (model_good hn hf))

/-- 双侧比较测度支撑在有效模式上。 -/
theorem product_supported (y : ℕ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Supported (normDeg n) (normDeg m) (productModel y n m) := by
  intro f f' g g' hf hg
  rw [product_apply,product_apply,model_congr hn hf,model_congr hm hg]

/-- 单侧的逐点绝对值比较可在全部样本上进行。 -/
theorem model_abs {y n : ℕ} {f g : Test Poly}
    (he : ∀ F ∈ modelSet y n, |f (factors F)| ≤ g (factors F)) :
    |model y n f| ≤ model y n g := by
  rw [model_apply,model_apply,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)/(𝓺:ℝ)^n)]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum he)) (by positivity)

/-- 双侧独立模型保持正性。 -/
theorem product_dominates (y n m : ℕ) : Dominates (productModel y n m) := by
  intro f F g G hf hg
  rw [product_apply,product_apply,abs_mul]
  have hx : |model y n f| ≤ model y n F := model_abs fun _ _ => hf _
  have hy : |model y m g| ≤ model y m G := model_abs fun _ _ => hg _
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- 双侧独立模型中，第二个端点在粗糙阈值以下没有贡献。 -/
theorem product_guarded {y n m : ℕ} {z : ℝ} (hm : 0 < m) (hz : z*m ≤ (y:ℝ)+1) :
    Guarded (normDeg m) z (productModel y n m) := by
  intro f g
  rw [product_apply,product_apply]
  have he : model y m g = model y m (retain (normDeg m) z g) := by
    rw [model_apply,model_apply]
    exact congrArg (_ * ·) (sum_congr rfl fun _ hf => (retain_eq (model_large hm hz hf) _).symm)
  rw [← he]

/-- 首一无平方多项式的单因子判据。 -/
theorem factors_one {F : Poly} (hm : F.Monic) (hc : (normalizedFactors F).Nodup) :
    (factors F).card = 1 ↔ Irreducible F := by
  constructor
  · intro h
    obtain ⟨P,hP⟩ := card_eq_one.mp h
    have he := factors_prod hm hc
    rw [hP,singleton_val,Multiset.prod_singleton] at he
    exact he ▸ (mem_factors hm.ne_zero).mp (show P ∈ factors F by rw [hP]; simp) |>.2.1
  · intro hi
    simp [factors,normalizedFactors_irreducible hi,hm.normalize_eq_self]

/-- 次数高于粗糙门槛的不可约多项式必在模型里。 -/
theorem prime_mem {y n : ℕ} (h : y < n) : primes n ⊆ modelSet y n := by
  intro P hp
  obtain ⟨hm,hi,hd⟩ := mem_primes.mp hp
  rw [mem_modelSet,rough_iff hm,normalizedFactors_irreducible hi,hm.normalize_eq_self]
  exact ⟨hm,hd,fun Q hQ => by rw [Multiset.mem_singleton.mp hQ,hd]; exact h,
    Multiset.nodup_singleton _⟩

/-- 单因子主项等于实际的首一不可约数乘标准归一化。 -/
theorem model_single {y n : ℕ} (h : y < n) :
    model y n single = (n:ℝ)/(𝓺:ℝ)^n * (primes n).card := by
  have he : (modelSet y n).filter (fun F => (factors F).card = 1) = primes n := by
    ext F
    rw [mem_filter]
    constructor
    · rintro ⟨hf,hc⟩
      obtain ⟨hm,hd,_,hu⟩ := mem_modelSet.mp hf
      exact mem_primes.mpr ⟨hm,(factors_one hm hu).mp hc,hd⟩
    · intro hf
      have hh := prime_mem h hf
      obtain ⟨hm,_,_,hu⟩ := mem_modelSet.mp hh
      exact ⟨hh,(factors_one hm hu).mpr (mem_primes.mp hf).2.1⟩
  rw [model_apply]
  simp only [single,← sum_filter,he,sum_const,nsmul_eq_mul,mul_one]

end

end OddGoldbach.Pattern.Degree

end PatternModel

section PatternSplit

/-!
# 模型中一次标记的精确分解

对模型中的每个因子子集，分别把标记部分与未标记部分相乘得到两个多项式。
两者无平方、粗糙且没有公共素因子。按第一个乘积的次数分层之后，只有一个
不交条件耦合两侧。非负上界可直接去掉不交条件，有符号表达式则保留它。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

noncomputable section

/-- 不交多项式的条件等价于两个规范因子多重集不交。 -/
theorem separate_factors (A B : Poly) :
    Disjoint (factors A) (factors B) ↔ Disjoint (normalizedFactors A) (normalizedFactors B) := by
  simp only [factors,Finset.disjoint_left,Multiset.disjoint_left,Multiset.mem_toFinset]

/-- 非零乘积的素因子支撑为两个支撑的并。 -/
theorem factors_mul {A B : Poly} (ha : A.Monic) (hb : B.Monic) :
    factors (A*B) = factors A ∪ factors B := by
  ext P
  simp only [factors,normalizedFactors_mul ha.ne_zero hb.ne_zero,Multiset.mem_toFinset,
    Multiset.mem_add,mem_union]

/-- 首一子乘积重新取支撑得到原标记本身。 -/
theorem factors_choice {F : Poly} {S : Finset Poly} (h : S ⊆ factors F) :
    factors S.val.prod = S := by
  rw [factors,factor_choice h]
  exact Finset.val_toFinset S

/-- 已选因子与其补集各自相乘，恢复原始乘积。 -/
theorem choice_product {F : Poly} {y n : ℕ} {S : Finset Poly}
    (hf : F ∈ modelSet y n) (hs : S ⊆ factors F) :
    S.val.prod * (factors F \ S).val.prod = F := by
  obtain ⟨hm,_,_,hc⟩ := mem_modelSet.mp hf
  rw [prod_val,prod_val,mul_comm,prod_sdiff hs,← prod_val,factors_prod hm hc]

/-- 固定总次数的合法标记对。 -/
def pairs (y n : ℕ) : Finset (Poly × Poly) :=
  (roughBox y n ×ˢ roughBox y n).filter fun p => p.1 * p.2 ∈ modelSet y n

/-- 合法标记对的成员判据。 -/
theorem mem_pairs {y n : ℕ} {A B : Poly} :
    (A,B) ∈ pairs y n ↔ A.Monic ∧ B.Monic ∧ A*B ∈ modelSet y n := by
  rw [pairs,mem_filter,mem_product]
  constructor
  · rintro ⟨⟨ha,hb⟩,hf⟩
    exact ⟨(mem_roughBox.mp ha).2.1,(mem_roughBox.mp hb).2.1,hf⟩
  · rintro ⟨ha,hb,hf⟩
    have hp := (mem_filter.mp hf).1
    exact ⟨⟨divisor_box hp ha (dvd_mul_right A B),divisor_box hp hb (dvd_mul_left B A)⟩,hf⟩

/-- 两侧的次数、粗糙、无平方条件与唯一的不交条件。 -/
theorem pair_info {y n : ℕ} {A B : Poly} (h : (A,B) ∈ pairs y n) :
    A.natDegree+B.natDegree = n ∧
    A ∈ modelSet y A.natDegree ∧ B ∈ modelSet y B.natDegree ∧
    Disjoint (factors A) (factors B) := by
  obtain ⟨ha,hb,hf⟩ := mem_pairs.mp h
  rw [mem_modelSet,natDegree_mul ha.ne_zero hb.ne_zero,rough_mult,
    normalizedFactors_mul ha.ne_zero hb.ne_zero,Multiset.nodup_add] at hf
  obtain ⟨_,hd,⟨ra,rb⟩,na,nb,hs⟩ := hf
  exact ⟨hd,mem_modelSet.mpr ⟨ha,rfl,ra,na⟩,mem_modelSet.mpr ⟨hb,rfl,rb,nb⟩,
    (separate_factors A B).mpr hs⟩

/-- 合法标记对以第一分量次数分层后的直积形式。 -/
theorem pairs_grade (y : ℕ) {i n : ℕ} (hi : i ≤ n) :
    (pairs y n).filter (fun p => p.1.natDegree = i) =
      (modelSet y i ×ˢ modelSet y (n-i)).filter
        (fun p => Disjoint (factors p.1) (factors p.2)) := by
  ext ⟨A,B⟩
  simp only [mem_filter,mem_product]
  constructor
  · rintro ⟨hp,he⟩
    obtain ⟨hd,ha,hb,hs⟩ := pair_info hp
    rw [he] at ha
    rw [show B.natDegree = n-i by omega] at hb
    exact ⟨⟨ha,hb⟩,hs⟩
  · rintro ⟨⟨ha,hb⟩,hs⟩
    obtain ⟨ma,da,ra,na⟩ := mem_modelSet.mp ha
    obtain ⟨mb,db,rb,nb⟩ := mem_modelSet.mp hb
    refine ⟨mem_pairs.mpr ⟨ma,mb,?_⟩,da⟩
    rw [mem_modelSet,natDegree_mul ma.ne_zero mb.ne_zero,rough_mult,
      normalizedFactors_mul ma.ne_zero mb.ne_zero,Multiset.nodup_add]
    exact ⟨ma.mul mb,by omega,⟨ra,rb⟩,na,nb,(separate_factors _ _).mp hs⟩

/-- 由支撑互补可以恢复分解出的第二分量。 -/
private theorem pair_compl {y n : ℕ} {A B F : Poly} (h : (A,B) ∈ pairs y n) (he : A*B = F) :
    factors F \ factors A = factors B := by
  have hs := (pair_info h).2.2.2
  have ⟨ha,hb,_⟩ := mem_pairs.mp h
  rw [← he,factors_mul ha hb,union_sdiff_left,sdiff_eq_self_of_disjoint hs.symm]

/-- 固定完整乘积，分别向两个方向构造标记双射。 -/
private theorem split_fiber {y n : ℕ} {F : Poly} (hf : F ∈ modelSet y n)
    (f : Finset Poly → Finset Poly → ℝ) :
    (∑ S ∈ (factors F).powerset, f S (factors F \ S)) =
      ∑ p ∈ (pairs y n).filter (fun p => p.1*p.2 = F), f (factors p.1) (factors p.2) := by
  refine sum_bij' (fun S _ => (S.val.prod,(factors F \ S).val.prod))
    (fun p _ => factors p.1) ?_ ?_ ?_ ?_ ?_
  · intro S hs
    have ht := mem_powerset.mp hs
    have he := choice_product hf ht
    exact mem_filter.mpr ⟨mem_pairs.mpr ⟨factor_choice_monic ht,
      factor_choice_monic (show factors F \ S ⊆ factors F from sdiff_subset),he.symm ▸ hf⟩,he⟩
  · rintro ⟨A,B⟩ hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have ⟨ha,hb,_⟩ := mem_pairs.mp hp
    change A*B = F at he
    rw [← he,factors_mul ha hb]
    exact mem_powerset.mpr subset_union_left
  · exact fun _ hs => factors_choice (mem_powerset.mp hs)
  · rintro ⟨A,B⟩ hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨_,ha,hb,_⟩ := pair_info hp
    obtain ⟨ma,_,_,na⟩ := mem_modelSet.mp ha
    obtain ⟨mb,_,_,nb⟩ := mem_modelSet.mp hb
    change ((factors A).val.prod,(factors F \ factors A).val.prod) = (A,B)
    rw [pair_compl hp he,factors_prod ma na,factors_prod mb nb]
  · intro S hs
    have ht := mem_powerset.mp hs
    simp only [factors_choice ht,factors_choice (show factors F \ S ⊆ factors F from sdiff_subset)]

/-- 完整模型的一次标记分解，右侧按标记次数分层。 -/
theorem split_model (y n : ℕ) (f : Finset Poly → Finset Poly → ℝ) :
    (∑ F ∈ modelSet y n, ∑ S ∈ (factors F).powerset, f S (factors F \ S)) =
      ∑ i ∈ range (n+1), ∑ A ∈ modelSet y i,
        ∑ B ∈ (modelSet y (n-i)).filter (fun B => Disjoint (factors A) (factors B)),
          f (factors A) (factors B) := by
  have hp (p : Poly × Poly) (h : p ∈ pairs y n) : p.1*p.2 ∈ modelSet y n :=
    (mem_filter.mp h).2
  have hd (p : Poly × Poly) (h : p ∈ pairs y n) : p.1.natDegree ∈ range (n+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (mem_roughBox.mp (mem_product.mp (mem_filter.mp h).1).1).1)
  calc
    _ = ∑ p ∈ pairs y n, f (factors p.1) (factors p.2) := by
      rw [← sum_fiberwise_of_maps_to (g := fun p : Poly × Poly => p.1*p.2) hp]
      exact sum_congr rfl fun _ hf => split_fiber hf f
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to (g := fun p : Poly × Poly => p.1.natDegree) hd]
      refine sum_congr rfl fun i hi => ?_
      rw [pairs_grade y (Nat.le_of_lt_succ (mem_range.mp hi)),sum_filter,sum_product]
      exact sum_congr rfl fun _ _ => (sum_filter _ _).symm

end

end OddGoldbach.Pattern.Degree

end PatternSplit

section PatternMeans

/-!
# 标记次数的归一化分层

固定两个次数以后，归一化权的分母是两个首一多项式族大小的乘积。
因子不交、无平方与额外粗糙条件都可以通过零延拓去掉。
以下不要求原始双变量测试非负，只要求用于扩展的上界非负。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

noncomputable section

/-- 按第一组素因子作一次标记。 -/
def splitTest (f : Finset Poly → Finset Poly → ℝ) : Test Poly :=
  fun X => ∑ S ∈ X.powerset, f S (X \ S)

/-- 标记次数为 i、其余次数为 j 的精确贡献。 -/
def paired (y i j : ℕ) (f : Finset Poly → Finset Poly → ℝ) : ℝ :=
  (∑ A ∈ modelSet y i,
    ∑ B ∈ (modelSet y j).filter (fun B => Disjoint (factors A) (factors B)),
      f (factors A) (factors B)) / ((𝓺:ℝ)^i * (𝓺:ℝ)^j)

/-- 完整的模型权等于总次数乘归一化分层之和。 -/
theorem model_split (y n : ℕ) (f : Finset Poly → Finset Poly → ℝ) :
    model y n (splitTest f) = n * ∑ i ∈ range (n+1), paired y i (n-i) f := by
  rw [model_apply]
  unfold splitTest
  rw [split_model,div_mul_eq_mul_div,mul_div_assoc,Finset.sum_div]
  congr 1
  exact sum_congr rfl fun i hi => by
    rw [paired,← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]

/-- 任一粗糙次数层上的样本平均，允许重复素因子。 -/
def avg (z i : ℕ) (F : Poly → ℝ) : ℝ :=
  (∑ A ∈ (monics i).filter (rough z), F A) / (𝓺:ℝ)^i

/-- 零延拓时，外层和内层各使用一次的比较原理。 -/
theorem sum_on_rough {y z i : ℕ} {f F : Poly → ℝ} {U : Finset Poly}
    (hu : U ⊆ modelSet y i) (hn : ∀ A, 0 ≤ F A)
    (he : ∀ A ∈ U, f A ≤ if rough z A then F A else 0) :
    ∑ A ∈ U, f A ≤ ∑ A ∈ (monics i).filter (rough z), F A := by
  apply (sum_le_sum he).trans
  rw [← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun A _ _ => hn A
  intro A h
  obtain ⟨ha,hr⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (hu ha)).1).1,hr⟩

/-- 两侧分别去掉无平方与不交条件，并把阈值换为实际测试强制的阈值。 -/
theorem paired_le {y z w i j : ℕ} {f : Finset Poly → Finset Poly → ℝ}
    {F : Poly → Poly → ℝ} (hn : ∀ A B, 0 ≤ F A B)
    (he : ∀ A ∈ modelSet y i, ∀ B ∈ modelSet y j,
      f (factors A) (factors B) ≤ if rough z A ∧ rough w B then F A B else 0) :
    paired y i j f ≤
      (∑ A ∈ (monics i).filter (rough z), ∑ B ∈ (monics j).filter (rough w), F A B) /
        ((𝓺:ℝ)^i * (𝓺:ℝ)^j) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_on_rough (Subset.refl _) (fun A => sum_nonneg fun B _ => hn A B) ?_
  intro A ha
  by_cases hr : rough z A
  · rw [ite_eq_left hr]
    refine sum_on_rough (filter_subset _ _) (hn A) ?_
    intro B hb
    simpa only [hr,true_and] using he A ha B (mem_filter.mp hb).1
  · rw [ite_eq_right hr]
    exact sum_nonpos fun B hb => by
      simpa only [hr,false_and,ite_false] using he A ha B (mem_filter.mp hb).1

/-- 两端主控因子可分别求和。 -/
theorem paired_product {y z w i j : ℕ} {f : Finset Poly → Finset Poly → ℝ}
    {F G : Poly → ℝ} (hf : ∀ A, 0 ≤ F A) (hg : ∀ B, 0 ≤ G B)
    (he : ∀ A ∈ modelSet y i, ∀ B ∈ modelSet y j,
      f (factors A) (factors B) ≤ if rough z A ∧ rough w B then F A * G B else 0) :
    paired y i j f ≤ avg z i F * avg w j G := by
  unfold avg
  rw [div_mul_div_comm,sum_mul]
  simp only [mul_sum]
  exact paired_le (F := fun A B => F A * G B) (fun A B => mul_nonneg (hf A) (hg B)) he

/-- 整体多项式在分层后按总次数 d 归一化。 -/
theorem mass_sample {y i : ℕ} {F : Poly} (d : ℝ) (h : F ∈ modelSet y i) :
    mass (normDeg d) (factors F) = i / d := by
  obtain ⟨hm,hd,_,hc⟩ := mem_modelSet.mp h
  rw [mass_normDeg d (Subset.refl _),factors_prod hm hc,hd]

/-- 保留大因子的模式中，每个素因子次数都严格大于 z。 -/
theorem forced_rough {y z i : ℕ} {F : Poly} {d u : ℝ} (hd : 0 < d)
    (hz : z < u*d) (h : F ∈ modelSet y i) (hl : Large (normDeg d) u (factors F)) :
    rough z F := by
  obtain ⟨hm,_,_,_⟩ := mem_modelSet.mp h
  refine (rough_iff hm _).mpr fun P hp => ?_
  have he := (le_div_iff₀ hd).mp (hl P (Multiset.mem_toFinset.mpr hp))
  exact_mod_cast hz.trans_le he

/-- 任意多项式的 Möbius 系数绝对值不超过一。 -/
theorem μ_le (A : Poly) : |μ A| ≤ 1 := by
  unfold μ
  split <;> simp [abs_pow]

/-- 带符号密度由正密度控制。 -/
theorem signedR_le (z i : ℕ) : |signedR z i| ≤ R z i := by
  rw [signedR,abs_div,abs_of_pos (by positivity : (0:ℝ)<(𝓺:ℝ)^i)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun A _ => μ_le A)).trans_eq
    (by rw [sum_const,nsmul_eq_mul,mul_one]))

end

end OddGoldbach.Pattern.Degree

end PatternMeans

section PatternFactorMean

/-!
# 标记分解的系数卷积

把均值定义为每个首一多项式带权 3⁻ⁿ。忽略两个余因子之间的不交限制，
两个非负测试的卷积给出完整上界。迭代此式既可估价若干个提取的小因子，
也可估计带符号测试中单个合并标记的平均系数，不需引入无限 Euler 乘积。
-/

namespace OddGoldbach.Pattern.Degree

open Finset

noncomputable section

/-- 去掉总次数前因子的无平方模型系数。 -/
def mean (y : ℕ) (f : Test Poly) (n : ℕ) : ℝ :=
  (∑ F ∈ modelSet y n, f (factors F))/(𝓺:ℝ)^n

/-- 恢复总次数前因子。 -/
theorem model_mean (y n : ℕ) (f : Test Poly) : model y n f = n * mean y f n := by
  rw [model_apply,mean,div_mul_eq_mul_div,mul_div_assoc]

/-- 任意非负测试的模型系数非负。 -/
theorem mean_nonneg {f : Test Poly} (y : ℕ) (hf : ∀ X, 0 ≤ f X) (n : ℕ) :
    0 ≤ mean y f n := div_nonneg (sum_nonneg fun _ _ => hf _) (by positivity)

/-- 每个系数按支撑上的逐点序比较。 -/
theorem mean_le {y n : ℕ} {f g : Test Poly}
    (h : ∀ F ∈ modelSet y n, f (factors F) ≤ g (factors F)) :
    mean y f n ≤ mean y g n := div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

/-- 没有总次数前因子时，零次项也可直接分层。 -/
theorem mean_split (y n : ℕ) (f : Finset Poly → Finset Poly → ℝ) :
    mean y (splitTest f) n = ∑ i ∈ range (n+1), paired y i (n-i) f := by
  rw [mean]
  unfold splitTest
  rw [split_model,sum_div]
  exact sum_congr rfl fun i hi => by
    rw [paired,← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]

/-- 非负测试在两侧独立求和的上界。 -/
theorem paired_mean_le {f g : Test Poly} (y i j : ℕ) (hf : ∀ X, 0 ≤ f X) (hg : ∀ X, 0 ≤ g X) :
    paired y i j (fun S T => f S * g T) ≤ mean y f i * mean y g j := by
  rw [mean,mean,div_mul_div_comm,sum_mul]
  refine div_le_div_of_nonneg_right (sum_le_sum fun A _ => ?_) (by positivity)
  rw [mul_sum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => mul_nonneg (hf _) (hg _))

/-- 非负双变量测试可用两列系数的卷积估计。 -/
theorem mean_conv {f g : Test Poly} (y n : ℕ) (hf : ∀ X, 0 ≤ f X) (hg : ∀ X, 0 ≤ g X) :
    mean y (splitTest fun S T => f S * g T) n ≤ conv (mean y f) (mean y g) n := by
  rw [mean_split]
  exact sum_le_sum fun _ _ => paired_mean_le _ _ _ hf hg

/-- 只要某个测试由非负标记卷积支配，其前缀质量就由两个前缀之积控制。 -/
theorem mean_prefix {f g u : Test Poly} (y n : ℕ) (hf : ∀ X, 0 ≤ f X) (hg : ∀ X, 0 ≤ g X)
    (he : ∀ X, u X ≤ splitTest (fun S T => f S * g T) X) :
    pref (mean y u) n ≤ pref (mean y f) n * pref (mean y g) n := by
  refine le_trans ?_ (prefix_conv_le (mean_nonneg y hf) (mean_nonneg y hg) n)
  exact sum_le_sum fun _ _ => (mean_le (fun _ _ => he _)).trans (mean_conv y _ hf hg)

/-- 常数测试的系数至多为粗糙密度。 -/
theorem mean_const (y n : ℕ) : mean y (fun _ => 1) n ≤ R y n := by
  rw [mean,sum_const,nsmul_eq_mul,mul_one,R,density]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset _ _))
    (by positivity)

/-- 只支撑在空模式且系数至多为一时，所有次数前缀均至多为一。 -/
theorem mean_empty {f : Test Poly} (y n : ℕ) (hf : ∀ X, X.Nonempty → f X = 0)
    (he : f ∅ ≤ 1) : pref (mean y f) n ≤ 1 := by
  rw [pref,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos n))]
  · refine (mean_le ?_).trans ((mean_const y 0).trans (density_bounds _ _).2)
    intro F _
    by_cases h : factors F = ∅
    · rwa [h]
    · rw [hf _ (nonempty_iff_ne_empty.mpr h)]
      exact zero_le_one
  · intro i _ hi
    rw [mean,sum_eq_zero (fun _ h => hf _ (nonempty_of_mass
      (model_good (Nat.pos_of_ne_zero hi) h).2)),zero_div]

/-- 把每个素因子标成 k 种颜色的权。 -/
def colors (k : ℕ) (X : Finset Poly) : ℝ := (k:ℝ)^X.card

/-- 增加一种颜色等价于选出仍使用旧颜色的任意子集。 -/
theorem colors_succ (k : ℕ) (X : Finset Poly) :
    colors (k+1) X = splitTest (fun S _ => colors k S * 1) X := by
  change ((k+1:ℕ):ℝ)^X.card = _
  rw [Nat.cast_add,Nat.cast_one,← prod_const,prod_add]
  simp only [colors,prod_const,one_pow,mul_one,splitTest]

/-- 固定 k 时，平均标记数只产生 k 次多项式损失。 -/
theorem colors_bound {y : ℕ} (hy : 0 < y) (k n : ℕ) :
    pref (mean y (colors k)) n ≤ (1+n/(y:ℝ))^k := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact mean_empty y n (fun X hx => by simp [colors,card_pos.mpr hx |>.ne']) (by simp [colors])
  | succ k ih =>
    have he := mean_prefix (u := colors (k+1)) (f := colors k) (g := fun _ => 1)
      y n (fun X => by unfold colors; positivity) (fun _ => zero_le_one)
      (fun X => (colors_succ k X).le)
    have hh : pref (mean y (fun _ => 1)) n ≤ 1+n/(y:ℝ) :=
      (sum_le_sum fun _ _ => mean_const y _).trans (short_prefix_RS hy _)
    rw [pow_succ]
    exact he.trans (mul_le_mul ih hh (prefix_nonneg
      (mean_nonneg y (fun _ => zero_le_one)) n) (by positivity))

end

end OddGoldbach.Pattern.Degree

end PatternFactorMean

section PatternSlots

/-!
# 按全体有序次数列重建模型

对固定因子数 k 枚举所有有序次数列，再枚举相应的素多项式槽位。
保留不同素因子之后，每个无平方多项式在所有次数列合并后恰好出现 k! 次，
即使若干个次数相同也不例外。这就避免了对次数重数再做一次分类。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

noncomputable section

/-- 长度 k、总次数 j、每项大于 y 的有序次数列。 -/
def lists (y j k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k => range (j+1)).filter
    fun D => (∀ i, y < D i) ∧ (∑ i, D i) = j

/-- 先合并所有次数列，再排除重复素因子。 -/
def ordered (y j k : ℕ) : Finset (Fin k → Poly) :=
  ((lists y j k).biUnion slots).filter Function.Injective

variable {y j k : ℕ} {D : Fin k → ℕ} {x : Fin k → Poly} {Y : Poly}

/-- 正确的总次数自动限制每个槽位，不需再单独检查上界。 -/
theorem mem_lists :
    D ∈ lists y j k ↔ (∀ i, y < D i) ∧ (∑ i, D i) = j := by
  rw [lists,mem_filter]
  refine and_iff_right_of_imp fun h => Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_
  exact Nat.lt_succ_of_le ((single_le_sum (f := D) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans_eq h.2)

/-- 所有可用次数列的个数至多是 j 的固定次幂。 -/
theorem lists_card (y j k : ℕ) : (lists y j k).card ≤ (j+1)^k := by
  apply (card_filter_le _ _).trans_eq
  rw [Fintype.card_piFinset]
  simp

/-- 同一有序素因子组所属的次数列唯一。 -/
theorem lists_disjoint (y j k : ℕ) :
    (lists y j k : Set (Fin k → ℕ)).PairwiseDisjoint slots := by
  intro D _ E _ hne
  rw [Function.onFun,disjoint_left]
  intro x hx hy
  exact hne (funext fun i => (mem_slots.mp hx i).2.2.symm.trans (mem_slots.mp hy i).2.2)

/-- 对有序因子组作求和，等价于对每列槽位只取互异组。 -/
theorem sum_ordered (y j k : ℕ) (f : (Fin k → Poly) → ℝ) :
    ∑ x ∈ ordered y j k, f x =
      ∑ D ∈ lists y j k, ∑ x ∈ (slots D).filter Function.Injective, f x := by
  rw [ordered,sum_filter,sum_biUnion (lists_disjoint y j k)]
  exact sum_congr rfl fun _ _ => (sum_filter _ _).symm

/-- 有序素因子组的支撑。 -/
def rangeSet (x : Fin k → Poly) : Finset Poly := univ.image x

/-- 若没有重复因子，槽位乘积等于支撑中全部元素的乘积。 -/
theorem prod_range (hx : Function.Injective x) :
    (rangeSet x).val.prod = slotProduct x := by
  rw [prod_val,rangeSet,prod_image (Set.injOn_of_injective hx)]
  rfl

/-- 合法槽位组的乘积属于无平方粗糙模型，且支撑和因子数均精确。 -/
theorem ordered_info (hx : x ∈ ordered y j k) :
    slotProduct x ∈ modelSet y j ∧ factors (slotProduct x) = rangeSet x ∧
      (factors (slotProduct x)).card = k := by
  obtain ⟨hx',hi⟩ := mem_filter.mp hx
  obtain ⟨D,hd,hdx⟩ := mem_biUnion.mp hx'
  obtain ⟨hr,hj⟩ := mem_lists.mp hd
  have hm := slot_degree hdx
  have hs : primeFamily (rangeSet x) := by
    intro P hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact ⟨(mem_slots.mp hdx i).1,(mem_slots.mp hdx i).2.1⟩
  have hf : normalizedFactors (slotProduct x) = (rangeSet x).val := by
    rw [← prod_range hi,prod_val]
    exact product_factors hs
  have he : factors (slotProduct x) = rangeSet x := by rw [factors,hf,Finset.val_toFinset]
  refine ⟨mem_modelSet.mpr ⟨hm.1,hm.2.trans hj,slot_rough hr hdx,
    by rw [hf]; exact (rangeSet x).nodup⟩,he,?_⟩
  rw [he,rangeSet,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

/-- 给定一个模型多项式，枚举其支撑的任一双射都给出合法的有序素因子组。 -/
theorem ordered_of_range (hY : Y ∈ modelSet y j) (hi : Function.Injective x)
    (hr : rangeSet x = factors Y) : x ∈ ordered y j k ∧ slotProduct x = Y := by
  obtain ⟨hm,hd,hy,hc⟩ := mem_modelSet.mp hY
  have he : slotProduct x = Y := by rw [← prod_range hi,hr,factors_prod hm hc]
  let d (i : Fin k) := (x i).natDegree
  have hp (i : Fin k) : x i ∈ factors Y := by
    rw [← hr]
    exact mem_image_of_mem x (mem_univ i)
  have hs : x ∈ slots d := by
    refine mem_slots.mpr fun i => ?_
    obtain ⟨h₁,h₂,_⟩ := (mem_factors hm.ne_zero).mp (hp i)
    exact ⟨h₁,h₂,rfl⟩
  have hj := (slot_degree hs).2
  rw [he,hd] at hj
  refine ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨d,mem_lists.mpr ⟨?_,hj.symm⟩,hs⟩,hi⟩,he⟩
  exact fun i => (rough_iff hm y).mp hy _ (Multiset.mem_toFinset.mp (hp i))

/-- 固定乘积的有序槽位组等于全部支撑双射的像。 -/
theorem ordered_fiber (hY : Y ∈ modelSet y j) (k : ℕ) :
    (ordered y j k).filter (fun x => slotProduct x = Y) =
      univ.image (fun e : Fin k ≃ ↥(factors Y) => fun i => (e i).val) := by
  ext x
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨hx,he⟩
    have hi := (mem_filter.mp hx).2
    have hr : rangeSet x = factors Y := (ordered_info hx).2.1.symm.trans (congrArg factors he)
    let f (i : Fin k) : ↥(factors Y) := ⟨x i,by rw [← hr]; exact mem_image_of_mem x (mem_univ i)⟩
    have hb : Function.Bijective f := by
      refine ⟨fun i j hij => hi (congrArg Subtype.val hij),?_⟩
      rintro ⟨P,hP⟩
      rw [← hr] at hP
      obtain ⟨i,_,he'⟩ := mem_image.mp hP
      exact ⟨i,Subtype.ext he'⟩
    exact ⟨Equiv.ofBijective f hb,mem_univ _,rfl⟩
  · rintro ⟨e,_,rfl⟩
    refine ordered_of_range hY (fun i k h => e.injective (Subtype.ext h)) ?_
    ext P
    rw [rangeSet,mem_image]
    exact ⟨by rintro ⟨i,_,rfl⟩; exact (e i).property,
      fun hp => ⟨e.symm ⟨P,hp⟩,mem_univ _,congrArg Subtype.val (e.apply_symm_apply _)⟩⟩

/-- 对无平方乘积，所有次数列合并后的精确重数。 -/
theorem ordered_count (hY : Y ∈ modelSet y j) (k : ℕ) :
    ((ordered y j k).filter (fun x => slotProduct x = Y)).card =
      if (factors Y).card = k then k.factorial else 0 := by
  by_cases hc : (factors Y).card = k
  · rw [ite_eq_left hc,ordered_fiber hY,card_image_of_injective,card_univ]
    · have he : Fin k ≃ ↥(factors Y) :=
        Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hc])
      rw [Fintype.card_equiv he,Fintype.card_fin]
    · exact fun e f h => Equiv.ext fun i => Subtype.ext (congrFun h i)
  · rw [ite_eq_right hc,card_eq_zero,eq_empty_iff_forall_notMem]
    intro x hx
    have hi := mem_filter.mp hx
    exact hc ((congrArg (fun W => (factors W).card) hi.2.symm).trans (ordered_info hi.1).2.2)

end

end OddGoldbach.Pattern.Degree

end PatternSlots

section PatternProfile

/-!
# 次数型权重和互异槽位

权重只需在互异槽位上依赖各个次数。在有重复素因子的槽位组上，
仍沿用同一次数列的值，以便字符和分解；这些项在粗糙度固定后统一付费。
不存在互异实现的次数列可以直接赋权零。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

noncomputable section

/-- 测试值只依赖素因子各自的次数。用任意有限指标子集表达，
使其在继续选子集、取补或合并时仍可直接使用。 -/
def ByDegree (g : Test Poly) : Prop :=
  ∀ (k : ℕ) (x z : Fin k ↪ Poly), (∀ i, (x i).natDegree = (z i).natDegree) →
    ∀ S : Finset (Fin k), g (S.map x) = g (S.map z)

/-- 可容许的系数大小。C 为固定颜色数，L 可随粗糙比例作多项式增长。 -/
def Growth (C : ℕ) (L : ℝ) (g : Test Poly) : Prop :=
  ∀ S, |g S| ≤ L * colors C S

/-- 选取任意互异实现定义次数列权重。 -/
def profile (g : Test Poly) {k : ℕ} (D : Fin k → ℕ) : ℝ :=
  if h : ∃ x ∈ slots D, Function.Injective x then g (rangeSet h.choose) else 0

variable {A y n j k C : ℕ} {D : Fin k → ℕ} {x : Fin k → Poly} {g : Test Poly} {L : ℝ}

/-- 绝对值可以直接移入次数列权。 -/
theorem profile_abs (g : Test Poly) (D : Fin k → ℕ) :
    |profile g D| = profile (fun S => |g S|) D := by
  unfold profile
  split <;> simp

/-- 互异槽位的次数列权恰好是其支撑的原权。 -/
theorem profile_eq (hg : ByDegree g) (hx : x ∈ slots D) (hi : Function.Injective x) :
    profile g D = g (rangeSet x) := by
  have h : ∃ x ∈ slots D, Function.Injective x := ⟨x,hx,hi⟩
  rw [profile,dite_eq_left h]
  have he := hg k ⟨h.choose,h.choose_spec.2⟩ ⟨x,hi⟩
    (fun i => (mem_slots.mp h.choose_spec.1 i).2.2.trans (mem_slots.mp hx i).2.2.symm) univ
  simpa only [map_eq_image,rangeSet,Function.Embedding.coeFn_mk] using he

/-- 任意次数列权满足相同的指数上界，即使并无互异槽位组。 -/
theorem profile_bound (hg : Growth C L g) (hl : 0 ≤ L) (D : Fin k → ℕ) :
    |profile g D| ≤ L * (C:ℝ)^k := by
  unfold profile
  split
  · rename_i h
    have he := hg (rangeSet h.choose)
    rw [colors,rangeSet,card_image_of_injective _ h.choose_spec.2,card_univ,Fintype.card_fin] at he
    exact he
  · rw [abs_zero]
    positivity

/-- 任意有序粗糙槽位组的乘积都是给定次数的粗糙首一多项式。 -/
theorem slot_sample (hd : D ∈ lists y j k) (hx : x ∈ slots D) :
    slotProduct x ∈ (monics j).filter (rough y) := by
  obtain ⟨hr,hj⟩ := mem_lists.mp hd
  have hm := slot_degree hx
  exact mem_filter.mpr ⟨mem_monics.mpr ⟨hm.1,hm.2.trans hj⟩,slot_rough hr hx⟩

/-- 即使有重复，槽位积的全体规范因子仍逐槽位保留。 -/
theorem slot_normalized (hx : x ∈ slots D) :
    normalizedFactors (slotProduct x) = (univ : Finset (Fin k)).val.map x := by
  change normalizedFactors ((univ : Finset (Fin k)).val.map x).prod = _
  rw [normalizedFactors_prod_eq]
  · exact Multiset.map_congr (f := normalize) (g := fun P => P) rfl (fun P hp => by
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hp
      exact (mem_slots.mp hx i).1.normalize_eq_self) |>.trans
        (Multiset.map_id' _)
  · intro P hp
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hp
    exact (mem_slots.mp hx i).2.1

/-- 无平方条件足以推出所有槽位互异。 -/
theorem injective_of_model (hx : x ∈ slots D) (hf : slotProduct x ∈ modelSet y j) :
    Function.Injective x := by
  have h := (mem_modelSet.mp hf).2.2.2
  rw [slot_normalized hx] at h
  exact fun i l he => Multiset.inj_on_of_nodup_map h i (by simp) l (by simp) he

/-- 正次数且粗糙的乘积，因子总数受截断比控制。 -/
theorem factor_cap {Y : Poly} (hy : Y ∈ (monics j).filter (rough y)) :
    (factors Y).card ≤ j/(y+1) := by
  obtain ⟨hY,hr⟩ := mem_filter.mp hy
  obtain ⟨hm,hd⟩ := mem_monics.mp hY
  have he : largePart y Y = normalizedFactors Y := by
    exact Multiset.filter_eq_self.mpr ((rough_iff hm y).mp hr)
  have ht := large_size y hm.ne_zero
  rw [he,hd] at ht
  exact (Multiset.toFinset_card_le _).trans ht

/-- 固定一列长度，对所有互异槽位按乘积重新分组。 -/
theorem ordered_sum (g : Poly → ℝ) (y j k : ℕ) :
    (∑ x ∈ ordered y j k, g (slotProduct x)) =
      ∑ Y ∈ modelSet y j, if (factors Y).card = k then (k.factorial:ℝ) * g Y else 0 := by
  have hm (x : Fin k → Poly) (hx : x ∈ ordered y j k) : slotProduct x ∈ modelSet y j :=
    (ordered_info hx).1
  rw [← sum_fiberwise_of_maps_to (g := slotProduct) hm]
  refine sum_congr rfl fun Y hY => ?_
  rw [sum_congr rfl (g := fun _ => g Y) (fun _ h => congrArg g (mem_filter.mp h).2),
    sum_const,nsmul_eq_mul,ordered_count hY]
  split <;> simp

/-- 每列长度按 k! 除回重数后，所有次数列恰好还原无平方模型。 -/
theorem ordered_total (ha : j/(y+1) ≤ A) (g : Poly → ℝ) :
    (∑ k ∈ range (A+1), (∑ x ∈ ordered y j k, g (slotProduct x)) / (k.factorial:ℝ)) =
      ∑ Y ∈ modelSet y j, g Y := by
  simp_rw [ordered_sum,Finset.sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun Y hY => ?_
  have hcap := (factor_cap (mem_filter.mp hY).1).trans ha
  rw [sum_eq_single_of_mem (factors Y).card (mem_range.mpr (Nat.lt_succ_of_le hcap)),
    ite_eq_left rfl,mul_div_cancel_left₀ _ (by positivity)]
  exact fun k _ hk => by rw [ite_eq_right (Ne.symm hk),zero_div]

end

end OddGoldbach.Pattern.Degree

end PatternProfile
