import Conjectures.Goldbach.FfsumOdd.CriticalEnergy
import Conjectures.Goldbach.FfsumOdd.UnitWindows
import Conjectures.Goldbach.FfsumOdd.RegularData
import Conjectures.Goldbach.FfsumOdd.RoughTools
import Conjectures.Goldbach.FfsumOdd.FieldAndSieve

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalDirectionMean in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalSlotRank

/-!
# 一个素数槽的异常次数

固定其余各槽后，导致秩降低超过一半的素数至多有一个。
把坏样本的这个槽替换成任一素数，仍可从新样本恢复原来的坏样本，
所以坏样本数乘以素数总数至多为全部样本数。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
  {i : ι} {S : Finset ι} {s c : ℕ}

/-- 某坐标由其余各坐标惟一决定的样本数上界。 -/
theorem unique_slot (T : Finset (ι → Poly)) (hT : T ⊆ slots D) (i : ι)
    (hu : ∀ x ∈ T, ∀ y ∈ T, (∀ j, j ≠ i → x j = y j) → x i = y i) :
    T.card * (primes (D i)).card ≤ (slots D).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun p => Function.update p.1 i p.2)
  · rintro ⟨x,P⟩ hp
    obtain ⟨hx,hP⟩ := mem_product.mp hp
    change Function.update x i P ∈ slots D
    apply mem_slots.mpr
    intro j
    by_cases h : j = i
    · subst j
      rw [Function.update_self]
      exact mem_primes.mp hP
    · rw [Function.update_of_ne h]
      exact mem_slots.mp (hT hx) _
  · rintro ⟨x,P⟩ hx ⟨y,R⟩ hy he
    change Function.update x i P = Function.update y i R at he
    have hxy (j : ι) (hj : j ≠ i) : x j = y j := by
      simpa only [Function.update_of_ne hj] using congrFun he j
    have hi := hu x (mem_product.mp hx).1 y (mem_product.mp hy).1 hxy
    exact Prod.ext (funext fun j => by
      by_cases hj : j = i
      · exact hj ▸ hi
      · exact hxy _ hj) (by simpa only [Function.update_self] using congrFun he i)

theorem direction_exceptional_rank {e l : ℕ} (f : Frequency) (Q : Poly) (c : ℕ)
    (T : Finset Poly) (ht : ∀ P ∈ T, monicAt e P)
    (hc : ∀ P ∈ T, ∀ R ∈ T, P ≠ R → IsCoprime P R) (he : (𝓹-1)*e ≤ l) :
    (T.filter fun P => 2 * probeRank f (Q*P^(𝓹-1)) l c < probeRank f Q (l+(𝓹-1)*e) c).card ≤ 1 := by
  have hm (P) (hp : P ∈ T) : monicAt ((𝓹-1)*e) (P^(𝓹-1)) :=
    ⟨(ht _ hp).1.pow (𝓹-1),by rw [natDegree_pow,(ht _ hp).2]⟩
  apply card_le_one.mpr
  intro P hp R hr
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨hr,hr'⟩ := mem_filter.mp hr
  by_contra hne
  have h := probeRank_two f Q c (hm _ hp) (hm _ hr) (hc _ hp _ hr hne).pow he
  omega


/-- 只把指定集合中的素数特征减一次幂乘到已知因子上。 -/
def multiplier (S : Finset ι) (x : ι → Poly) : Poly := ∏ i ∈ S, (x i)^(𝓹-1)

/-- 留给其余因子的自由长度。 -/
def tailLength (s : ℕ) (D : ι → ℕ) (S : Finset ι) : ℕ :=
  s + (𝓹-1)*((∑ i, D i) - ∑ i ∈ S, D i)

/-- 每增加一个槽，剩余长度减少恰好特征减一倍的新增次数。 -/
theorem tail_insert (s : ℕ) (D : ι → ℕ) (hi : i ∉ S) :
    tailLength s D S = tailLength s D (insert i S) + (𝓹-1)*D i := by
  have hh : (∑ j ∈ insert i S, D j) ≤ ∑ j, D j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert hi] at hh
  unfold tailLength
  rw [sum_insert hi]
  have he : (∑ i, D i) - ∑ j ∈ S, D j = ((∑ i, D i) - (D i + ∑ j ∈ S, D j)) + D i := by omega
  rw [he,mul_add,add_assoc]

/-- 装入一组槽后的当前秩。 -/
def slotRank (f : Frequency) (s c : ℕ) (D : ι → ℕ) (S : Finset ι) (x : ι → Poly) : ℕ :=
  probeRank f (multiplier S x) (tailLength s D S) c

/-- 从 S 新加入 i 时的异常槽。 -/
def dropSet (f : Frequency) (s c : ℕ) (D : ι → ℕ) (S : Finset ι) (i : ι) :
    Finset (ι → Poly) :=
  (slots D).filter fun x => 2*slotRank f s c D (insert i S) x < slotRank f s c D S x

/-- 异常槽至多贡献该次数素数总数的倒数。 -/
theorem drop_count (f : Frequency) (c : ℕ) (hi : i ∉ S) (hd : (𝓹-1)*D i ≤ s) :
    (dropSet f s c D S i).card * (primes (D i)).card ≤ (slots D).card := by
  apply unique_slot _ (filter_subset _ _)
  intro x hx y hy hxy
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  let L := tailLength s D (insert i S)
  have hL : (𝓹-1)*D i ≤ L := hd.trans (Nat.le_add_right _ _)
  have hp := direction_exceptional_rank f (multiplier S x) c (primes (D i))
    (fun P hp => ⟨(mem_primes.mp hp).1,(mem_primes.mp hp).2.2⟩)
    (fun P hp R hr hne => by
      obtain ⟨hm,hi,_⟩ := mem_primes.mp hp
      obtain ⟨hm',hi',_⟩ := mem_primes.mp hr
      exact hi.coprime_iff_not_dvd.mpr fun h =>
        hne (eq_of_monic_of_associated hm hm' (hi.associated_of_dvd hi' h))) hL
  have hm : multiplier S y = multiplier S x := by
    apply prod_congr rfl
    intro j hj
    rw [hxy j (by rintro rfl; contradiction)]
  have he (a : ι → Poly) : multiplier (insert i S) a = multiplier S a * (a i)^(𝓹-1) := by
    rw [multiplier,prod_insert hi,mul_comm]
    rfl
  unfold slotRank at hx' hy'
  rw [tail_insert s D hi,he] at hx'
  rw [tail_insert s D hi,he,hm] at hy'
  exact card_le_one.mp hp (x i) (mem_filter.mpr ⟨mem_primes.mpr (mem_slots.mp hx i),hx'⟩)
    (y i) (mem_filter.mpr ⟨mem_primes.mpr (mem_slots.mp hy i),hy'⟩)

end
end OddGoldbach.Critical

end CriticalSlotRank

section CriticalSlotLoss

/-!
# 全部槽依次装入后的秩下界

一组已装入的槽若仍未发生异常，当前秩乘以二的槽数次幂
至少为初始秩。对每一槽的异常上界直接相加即可。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {s c u : ℕ}

/-- 以较短的公共长度控制单个素数的概率。 -/
theorem rare_fraction {d X Y : ℕ} (hd : 0 < d) (hu : u ≤ d)
    (h : X * (primes d).card ≤ Y) :
    (X:ℝ) ≤ 3*(3/4:ℝ)^u * Y := by
  have ha : X * 3^d ≤ 3 * 2^d * Y := by
    calc
      _ ≤ X * (3*d*(primes d).card) := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left order_ge _).trans (primes_floor _ hd))
      _ = 3*d*(X*(primes d).card) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (show d < 2^d from Nat.lt_two_pow_self).le) h
  have hb : (X:ℝ) * 3^d ≤ 3 * 2^d * Y := by exact_mod_cast ha
  have hc : (2/3:ℝ)^d ≤ (3/4:ℝ)^u :=
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num : (2/3:ℝ) ≤ 3/4) d).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hu)
  calc
    _ ≤ 3*(2/3:ℝ)^d*Y := by
      rw [div_pow,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact hb
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num))
      (Nat.cast_nonneg _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
  {i : ι} {S : Finset ι}

/-- 当前各槽合并后的失败样本。 -/
def deficient (f : Frequency) (s c : ℕ) (D : ι → ℕ) (S : Finset ι) :
    Finset (ι → Poly) :=
  (slots D).filter fun x => 2^S.card*slotRank f s c D S x <
      probeRank f 1 (s+(𝓹-1)*∑ i, D i) c

/-- 一个新增失败必定是此前已失败，或这一步出现异常。 -/
theorem deficient_step (f : Frequency) (s c : ℕ) (D : ι → ℕ) (hi : i ∉ S) :
    deficient f s c D (insert i S) ⊆ deficient f s c D S ∪ dropSet f s c D S i := by
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  rw [card_insert_of_notMem hi,pow_succ,mul_assoc] at he
  by_cases h : 2*slotRank f s c D (insert i S) x < slotRank f s c D S x
  · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨hx,
      (Nat.mul_le_mul_left _ (le_of_not_gt h)).trans_lt he⟩)

/-- 每个槽只付出公共的一个素数概率代价。 -/
theorem deficient_bound (f : Frequency) (c : ℕ)
    (hd : ∀ i, 0 < D i ∧ (𝓹-1)*D i ≤ s) (hu : ∀ i, u ≤ D i) (S : Finset ι) :
    ((deficient f s c D S).card:ℝ) ≤ S.card * (3*(3/4:ℝ)^u * (slots D).card) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [deficient,slotRank,multiplier,tailLength]
  | @insert i S hi ih =>
    have hb := rare_fraction (hd i).1 (hu i) (drop_count f c hi (hd i).2)
    have ha := (card_le_card (deficient_step f s c D hi)).trans (card_union_le _ _)
    have he : ((deficient f s c D (insert i S)).card:ℝ) ≤
        (deficient f s c D S).card + ((dropSet f s c D S i).card:ℝ) := by exact_mod_cast ha
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact he.trans (add_le_add ih hb)

omit [DecidableEq ι] in
/-- 所有槽都已装入时，仅余次数为 s 的自由素数。 -/
theorem slotRank_all (f : Frequency) (s c : ℕ) (D : ι → ℕ) (x : ι → Poly) :
    slotRank f s c D univ x = probeRank f ((slotProduct x)^(𝓹-1)) s c := by
  simp only [slotRank,multiplier,tailLength,slotProduct,prod_pow,
    Nat.sub_self,Nat.mul_zero,add_zero]

end
end OddGoldbach.Critical

end CriticalSlotLoss

section CriticalAffineRange

/-!
# 条件映射在同余核上的秩

对一组素因子 D，先把多项式窗口限制到各处均为零的子空间，
再取线性条件映射的像。当 D 与 E 的合并次数不超过窗口宽度时，
中国剩余定理把公共部分的核写成两个核的和。
这一等式将局部投影失效的次数归结为有限维秩的严格递减。
-/

open Polynomial Finset Module
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {s : ℕ} {D E : Finset Poly} {V : Type*} [AddCommGroup V] [Module (𝓚) V]

/-- 在一族素因子上余数全为零的窗口。 -/
def zeroResidues (D : Finset Poly) (s : ℕ) : Submodule (𝓚) (Window s) :=
  { carrier := {x | ∀ P ∈ D, residue P s x = 0}
    zero_mem' _ _ := map_zero _, add_mem' ha hb P hP := by rw [map_add,ha P hP,hb P hP,zero_add]
    smul_mem' a _ h P hP := by rw [map_smul,h P hP,smul_zero] }

/-- 线性条件在剩余类核上的像。 -/
def residueRange (L : Window s →ₗ[𝓚] V) (D : Finset Poly) : Submodule (𝓚) V :=
  (zeroResidues D s).map L

variable {L : Window s →ₗ[𝓚] V}

/-- 对空集不作任何限制。 -/
theorem residueRange_empty (L : Window s →ₗ[𝓚] V) :
    residueRange L ∅ = LinearMap.range L := by
  have he : zeroResidues ∅ s = ⊤ :=
    eq_top_iff.mpr (fun _ _ _ hP => False.elim (notMem_empty _ hP))
  rw [residueRange,he,Submodule.map_top]

/-- 同余条件越多，条件像越小。 -/
theorem residueRange_anti (L : Window s →ₗ[𝓚] V) (h : D ⊆ E) :
    residueRange L E ≤ residueRange L D :=
  Submodule.map_mono (fun _ hx P hP => hx P (h hP))

/-- 同余条件像总包含于完整值域。 -/
theorem residueRange_le (L : Window s →ₗ[𝓚] V) (D : Finset Poly) :
    residueRange L D ≤ LinearMap.range L :=
  (residueRange_anti L (empty_subset D)).trans_eq (residueRange_empty L)

/-- 从多项式余数定理得到窗口中任意一组指定的余数。 -/
theorem window_interpolate (hp : ∀ P ∈ D, P.Monic ∧ Irreducible P)
    (hd : (∑ P ∈ D, P.natDegree) ≤ s) (b : ∀ P : Poly, AdjoinRoot P) :
    ∃ x : Window s, ∀ P ∈ D, residue P s x = b P := by
  obtain ⟨x,hx⟩ := (vectorCrt s D hp hd).surjective (0,fun P => b P.val)
  refine ⟨⟨x.val,mem_degreeLT.mpr (mem_vectors.mp x.property)⟩,fun P hP => ?_⟩
  change AdjoinRoot.mk P x.val = b P
  exact (vectorCrt_apply s D hp hd x ⟨P,hP⟩).symm.trans
    (congrArg (fun a => a.2 ⟨P,hP⟩) hx)

/-- 同余核的和对应该两组素因子的交集。 -/
theorem residueRange_sup (L : Window s →ₗ[𝓚] V)
    (hp : ∀ P ∈ D ∪ E, P.Monic ∧ Irreducible P)
    (hd : (∑ P ∈ D ∪ E, P.natDegree) ≤ s) :
    residueRange L D ⊔ residueRange L E = residueRange L (D ∩ E) := by
  refine le_antisymm (sup_le (residueRange_anti _ inter_subset_left)
    (residueRange_anti _ inter_subset_right)) ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy⟩ := window_interpolate hp hd (fun P => if P ∈ D then 0 else residue P s x)
  have hd' : y ∈ zeroResidues D s :=
    fun P hP => (hy P (mem_union_left E hP)).trans (ite_eq_left hP)
  have he' : x-y ∈ zeroResidues E s := by
    intro P hP
    rw [map_sub,hy P (mem_union_right D hP)]
    by_cases h : P ∈ D
    · rw [ite_eq_left h,hx P (mem_inter.mpr ⟨h,hP⟩),sub_zero]
    · rw [ite_eq_right h,sub_self]
  exact Submodule.mem_sup.mpr ⟨_,⟨y,hd',rfl⟩,_,⟨x-y,he',rfl⟩,
    by rw [map_sub,add_sub_cancel]⟩

/-- 合并两个测试族的次数开销至多为二者之和。 -/
theorem union_cost (D E : Finset Poly) :
    (∑ P ∈ D ∪ E, P.natDegree) ≤ (∑ P ∈ D, P.natDegree) + ∑ P ∈ E, P.natDegree := by
  rw [← sum_union_inter]
  exact Nat.le_add_right _ _

/-- 若交集仍有满秩，一组测试的严格秩降会传给第二组测试的像。 -/
theorem residueRange_drop [Module.Finite (𝓚) V] (hp : ∀ P ∈ D ∪ E, P.Monic ∧ Irreducible P)
    (hd : (∑ P ∈ D ∪ E, P.natDegree) ≤ s)
    (hl : residueRange L D ≠ LinearMap.range L)
    (he : residueRange L (D ∩ E) = LinearMap.range L) :
    finrank (𝓚) (residueRange L (D ∪ E)) < finrank (𝓚) (residueRange L E) := by
  have hle : residueRange L (D ∪ E) ≤ residueRange L E :=
    residueRange_anti _ subset_union_right
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge hle (fun h => hl ?_)
  have ha : residueRange L E ≤ residueRange L D :=
    h.trans (residueRange_anti _ subset_union_left)
  rw [← he,← residueRange_sup L hp hd,sup_eq_left.mpr ha]

end
end OddGoldbach.Critical

end CriticalAffineRange

section CriticalAffineDiscard

/-!
# 以有限个素因子阻断所有失秩测试

选取一个按包含关系极小的坏测试 D，删去其中任意一个素因子。
以后选出的测试并集 E 都不含此素因子，故 D 与 E 的交集仍为好测试。
这样每次合并测试并集，前一模块给出的秩都严格下降。
因此至多删去线性条件映射的秩那么多个素因子就足够。
-/

open Polynomial Finset Module
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {s H k : ℕ} {S : Finset Poly} {V : Type*} [AddCommGroup V] [Module (𝓚) V]
  {L : Window s →ₗ[𝓚] V}

/-- 如果有失秩的短测试，则有一组去掉任一素因子后都恢复满秩的测试。 -/
theorem minimal_loss
    (hb : ∃ D ⊆ S, (∑ P ∈ D, P.natDegree) ≤ H ∧ residueRange L D ≠ LinearMap.range L) :
    ∃ D ⊆ S, (∑ P ∈ D, P.natDegree) ≤ H ∧ residueRange L D ≠ LinearMap.range L ∧
      ∃ P ∈ D, ∀ E ⊆ D, P ∉ E → residueRange L E = LinearMap.range L := by
  let T := S.powerset.filter fun D =>
    (∑ P ∈ D, P.natDegree) ≤ H ∧ residueRange L D ≠ LinearMap.range L
  have hT : T.Nonempty := by
    obtain ⟨D,hD,hh⟩ := hb
    exact ⟨D,mem_filter.mpr ⟨mem_powerset.mpr hD,hh⟩⟩
  obtain ⟨D,hD,hmin⟩ := T.exists_min_image Finset.card hT
  obtain ⟨hs,hh,hne⟩ := mem_filter.mp hD
  have hsub := mem_powerset.mp hs
  obtain ⟨P,hP⟩ := nonempty_iff_ne_empty.mpr
    (show D ≠ ∅ from fun he => hne (he ▸ residueRange_empty _))
  refine ⟨D,hsub,hh,hne,P,hP,?_⟩
  intro E hE he
  by_contra hbad
  have ht : E ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (hE.trans hsub),
    (sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => Nat.zero_le _)).trans hh,hbad⟩
  exact (card_lt_card (show E ⊂ D from ⟨hE,fun h => he (h hP)⟩)).not_ge (hmin E ht)

/-- 任意删去不足 k 个素因子后仍有坏测试。 -/
def PersistentLoss (L : Window s →ₗ[𝓚] V) (S : Finset Poly) (H k : ℕ) : Prop :=
  ∀ R ⊆ S, R.card < k →
    ∃ D ⊆ S \ R, (∑ P ∈ D, P.natDegree) ≤ H ∧ residueRange L D ≠ LinearMap.range L

/-- 选取一个要删去的素因子后，继续挑选的次数减一。 -/
theorem PersistentLoss.erase (hb : PersistentLoss L S H (k+1)) {P : Poly} (hp : P ∈ S) :
    PersistentLoss L (S.erase P) H k := by
  intro R hr hcard
  have hs : insert P R ⊆ S := insert_subset hp (hr.trans (erase_subset _ _))
  obtain ⟨D,hd,hD⟩ := hb _ hs ((card_insert_le P R).trans_lt (Nat.succ_lt_succ hcard))
  refine ⟨D,?_,hD⟩
  intro Q hQ
  obtain ⟨hq,hne⟩ := mem_sdiff.mp (hd hQ)
  exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun he => hne (mem_insert.mpr (Or.inl he)),hq⟩,
    fun h => hne (mem_insert_of_mem h)⟩

variable [Module.Finite (𝓚) V]

/-- 递归合并全部坏测试，得到至少 k 个独立秩降。 -/
theorem PersistentLoss.drop (hb : PersistentLoss L S H k)
    (hp : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hs : k*H ≤ s) :
    ∃ E ⊆ S, (∑ P ∈ E, P.natDegree) ≤ k*H ∧
      finrank (𝓚) (residueRange L E) + k ≤ finrank (𝓚) (LinearMap.range L) := by
  induction k generalizing S with
  | zero => exact ⟨∅,empty_subset _,by simp,Submodule.finrank_mono (residueRange_le L _)⟩
  | succ k ih =>
    have hh := hb ∅ (empty_subset _) (by simp)
    rw [sdiff_empty] at hh
    obtain ⟨D,hD,hd,hne,P,hP,hmin⟩ := minimal_loss hh
    rw [Nat.succ_mul] at hs
    obtain ⟨E,hE,he,hr⟩ := ih (hb.erase (hD hP))
      (fun Q hQ => hp Q (mem_erase.mp hQ).2) (by omega)
    have hU : D ∪ E ⊆ S := union_subset hD (hE.trans (erase_subset _ _))
    have hu : (∑ P ∈ D ∪ E, P.natDegree) ≤ (k+1)*H := by
      rw [Nat.succ_mul]
      exact (union_cost D E).trans (by omega)
    have hmin' : residueRange L (D ∩ E) = LinearMap.range L :=
      hmin _ inter_subset_left (fun h => (mem_erase.mp (hE (mem_inter.mp h).2)).1 rfl)
    have hlt := residueRange_drop (fun Q hQ => hp Q (hU hQ))
      (hu.trans (by rw [Nat.succ_mul]; exact hs)) hne hmin'
    exact ⟨_,hU,hu,by omega⟩

/-- 只需剔除至多秩个素因子，即可对每个剩余短测试保证完整值域。 -/
theorem discard_primes (L : Window s →ₗ[𝓚] V)
    (hp : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hs : (finrank (𝓚) (LinearMap.range L)+1)*H ≤ s) :
    ∃ R ⊆ S, R.card ≤ finrank (𝓚) (LinearMap.range L) ∧
      ∀ D ⊆ S \ R, (∑ P ∈ D, P.natDegree) ≤ H → residueRange L D = LinearMap.range L := by
  by_contra! hb
  have hf : PersistentLoss L S H (finrank (𝓚) (LinearMap.range L)+1) :=
    fun R hR hcard => hb R hR (Nat.le_of_lt_succ hcard)
  obtain ⟨_,_,_,hle⟩ := hf.drop hp hs
  omega

end
end OddGoldbach.Critical

end CriticalAffineDiscard

section CriticalAffineUniform

/-!
# 仿射窗口的短模均匀性

若同余核不降低线性条件的秩，则每个窗口平移都能调整为
条件核中的平移，并在各个测试素因子上保持同一余数。
先沿这些平移取平均，再交换两个窗口的求和次序，
可把任一周期事件在仿射空间中的概率转成完整窗口上的概率。
-/

open Polynomial Finset Module
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {s : ℕ} {D : Finset Poly} {V : Type*} [AddCommGroup V] [Module (𝓚) V]

/-- 将多项式线性条件限制到给定窗口。 -/
def restrictLine (s : ℕ) (G : Poly →ₗ[𝓚] V) : Window s →ₗ[𝓚] V :=
  G.comp (degreeLT (𝓚) s).subtype

/-- 线性条件的有效个数。 -/
def lineRank (s : ℕ) (G : Poly →ₗ[𝓚] V) : ℕ :=
  finrank (𝓚) (LinearMap.range (restrictLine s G))

/-- 各线性条件的指定纤维。 -/
def affineFiber (s : ℕ) (G : Poly →ₗ[𝓚] V) (b : V) : Finset Poly :=
  (vectors s).filter fun x => G x = b

variable {G : Poly →ₗ[𝓚] V} {b : V}

/-- 线性条件数不超过窗口长度。 -/
theorem lineRank_le (s : ℕ) (G : Poly →ₗ[𝓚] V) : lineRank s G ≤ s :=
  (restrictLine s G).finrank_range_le.trans_eq (window_finrank _)

/-- 允许空纤维，非空时只用它嵌入零纤维。 -/
theorem affineFiber_card (s : ℕ) (G : Poly →ₗ[𝓚] V) (b : V) :
    (affineFiber s G b).card ≤ 𝓺^(s-lineRank s G) := by
  let T := affineFiber s G b
  let K := LinearMap.ker (restrictLine s G)
  let : Finite K := Module.finite_of_finite (𝓚)
  rcases T.eq_empty_or_nonempty with he | ⟨a,ha⟩
  · rw [show affineFiber _ _ _ = ∅ from he,card_empty]
    exact Nat.zero_le _
  obtain ⟨ha,hGa⟩ := mem_filter.mp ha
  have hzero (x : T) : G (x.val-a) = 0 := by
    rw [map_sub,(mem_filter.mp x.property).2,hGa,sub_self]
  let f : T → K := fun x => ⟨⟨x.val-a,mem_degreeLT.mpr (mem_vectors.mp
    (vector_sub (mem_filter.mp x.property).1 ha))⟩,hzero x⟩
  have hf : Function.Injective f := by
    intro x y he
    have h : x.val-a = y.val-a := congrArg (fun x : K => (x.val : Poly)) he
    exact Subtype.ext (sub_left_inj.mp h)
  have hn := Nat.card_le_card_of_injective f hf
  have h := (restrictLine s G).finrank_range_add_finrank_ker
  rw [window_finrank] at h
  have hk : finrank (𝓚) K = s-lineRank s G := by
    unfold K lineRank
    omega
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,Module.natCard_eq_pow_finrank (K := 𝓚),
    hk,Nat.card_eq_fintype_card,order_card] at hn
  exact hn

/-- 满秩性把任意平移在各测试点上的余数转到条件核中。 -/
theorem lift_period
    (he : residueRange (restrictLine s G) D = LinearMap.range (restrictLine s G))
    {y : Poly} (hy : y ∈ vectors s) :
    ∃ u ∈ vectors s, G u = 0 ∧ ∀ P ∈ D, AdjoinRoot.mk P u = AdjoinRoot.mk P y := by
  let x : Window s := ⟨y,mem_degreeLT.mpr (mem_vectors.mp hy)⟩
  have hx : G y ∈ residueRange (restrictLine s G) D := by
    rw [he]
    exact ⟨x,rfl⟩
  obtain ⟨z,hz,hz'⟩ := hx
  change G z.val = G y at hz'
  refine ⟨y-z.val,vector_sub hy (mem_vectors.mpr (mem_degreeLT.mp z.property)),
    by rw [map_sub,hz',sub_self],?_⟩
  intro P hP
  have hz₀ : AdjoinRoot.mk P z.val = 0 := hz P hP
  rw [map_sub,hz₀,sub_zero]

/-- 条件核的平移置换仿射纤维。 -/
theorem affine_shift {u : Poly} (hu : u ∈ vectors s) (hG : G u = 0)
    (b : V) (H : Poly → ℝ) :
    ∑ x ∈ affineFiber s G b, H (x+u) = ∑ x ∈ affineFiber s G b, H x := by
  refine sum_bij (fun x _ => x+u) ?_ (fun _ _ _ _ h => add_right_cancel h) ?_ (fun _ _ => rfl)
  · intro x hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨vector_add hx hu,by rw [map_add,hG,hb,add_zero]⟩
  · intro x hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    exact ⟨x-u,mem_filter.mpr ⟨vector_sub hx hu,by rw [map_sub,hG,hb,sub_zero]⟩,
      sub_add_cancel _ _⟩

/-- 双重平移平均使整窗概率与仿射条件内的概率完全相等。 -/
theorem affine_periodic
    (he : residueRange (restrictLine s G) D = LinearMap.range (restrictLine s G))
    (b : V) (H : Poly → ℝ)
    (hH : ∀ x y, (∀ P ∈ D, AdjoinRoot.mk P x = AdjoinRoot.mk P y) → H x = H y) :
    (𝓺:ℝ)^s * (∑ x ∈ affineFiber s G b, H x) =
      (affineFiber s G b).card * ∑ x ∈ vectors s, H x := by
  let T := affineFiber s G b
  have h₁ (y : Poly) (hy : y ∈ vectors s) : ∑ x ∈ T, H (x+y) = ∑ x ∈ T, H x := by
    obtain ⟨u,hu,hG,hD⟩ := lift_period he hy
    refine Eq.trans ?_ (affine_shift hu hG b H)
    exact sum_congr rfl fun x _ => hH _ _ fun P hP => by rw [map_add,map_add,hD _ hP]
  have h₂ (x : Poly) (hx : x ∈ T) : ∑ y ∈ vectors s, H (x+y) = ∑ y ∈ vectors s, H y := by
    simp_rw [add_comm x]
    exact sum_shift (mem_filter.mp hx).1 H
  calc
    _ = ∑ y ∈ vectors s, ∑ x ∈ T, H (x+y) := by
      rw [sum_congr rfl h₁,sum_const,nsmul_eq_mul,card_vectors]
      push_cast
      rfl
    _ = _ := by rw [sum_comm,sum_congr rfl h₂,sum_const,nsmul_eq_mul]

end
end OddGoldbach.Critical

end CriticalAffineUniform

section CriticalAffineSieve

/-!
# 固定次数的首一素多项式与仿射空间

写首一多项式为 Xˢ+x。对每个较短素因子，只需排除一个余数。
先在保留素因子上验证分块筛的全部精确联合矩；
再把次数为 s 的素多项式嵌入筛后集合。
-/

open Polynomial Finset Module
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Sieve SuperPolyChar2.Part52JointBinBound

variable {s z H : ℕ} {S D : Finset Poly} {V : Type*} [AddCommGroup V] [Module (𝓚) V]
  {G : Poly →ₗ[𝓚] V}

/-- 素数落在仿射纤维中的集合。 -/
def affinePrimes (s : ℕ) (G : Poly →ₗ[𝓚] V) (b : V) : Finset Poly :=
  (primes s).filter fun P => G P = b

/-- 每个素因子只排除一个类，即平移后等于零的余数。 -/
def primeTest (s : ℕ) : Tests := fun P => {-AdjoinRoot.mk P (X^s)}

/-- 单个筛事件的局部概率恰是范数倒数。 -/
theorem primeTest_freq (s : ℕ) (P : Poly) : freq P (primeTest s P) = normRecip P := by
  simp [freq,primeTest,normRecip]

/-- 余数均匀性转成联合矩恒等式。 -/
theorem affine_joint (b : V) (hs : D ⊆ S)
    (hp : ∀ P ∈ D, P.Monic ∧ Irreducible P) (hd : (∑ P ∈ D, P.natDegree) ≤ s)
    (he : residueRange (restrictLine s G) D = LinearMap.range (restrictLine s G)) :
    joint (affineFiber s G b) (fun _ => 1) (failures (primeTest s) S) D =
      (affineFiber s G b).card * ∏ P ∈ D, normRecip P := by
  let R (x : Poly) := D ⊆ failures (primeTest s) S x
  let W (x : Poly) : ℝ := if R x then 1 else 0
  have hh (x : Poly) : R x ↔ ∀ P ∈ D, AdjoinRoot.mk P x ∈ primeTest s P :=
    ⟨fun h P hP => (mem_filter.mp (h hP)).2,fun h _ hP =>
      mem_filter.mpr ⟨hs hP,h _ hP⟩⟩
  have hw (x y : Poly) (h : ∀ P ∈ D, AdjoinRoot.mk P x = AdjoinRoot.mk P y) :
      W x = W y := by
    have hr : R x ↔ R y := by
      rw [hh,hh]
      exact forall_congr' fun P => forall_congr' fun hp => by rw [h P hp]
    simp only [W,hr]
  have ht : ∑ x ∈ vectors s, W x = (𝓺:ℝ)^s * ∏ P ∈ D, normRecip P := by
    have hc : ((vectors s).filter R) = selected s D (primeTest s) := by
      ext x
      rw [mem_filter,selected,mem_filter,hh]
    unfold W
    rw [sum_boole,hc,crt_freq _ _ hp hd,prod_congr rfl (fun P _ => primeTest_freq s P)]
  have hT : joint (affineFiber s G b) (fun _ => 1) (failures (primeTest s) S) D =
      ∑ x ∈ affineFiber s G b, W x := by
    rw [joint,sum_filter]
    exact sum_congr rfl fun x _ => by simp only [W,R]; split_ifs <;> rfl
  rw [hT]
  apply mul_left_cancel₀ (by positivity : (𝓺:ℝ)^s ≠ 0)
  rw [affine_periodic he b W hw,ht]
  ring

/-- 次数不足 s 的素因子不会整除目标素数。 -/
theorem affine_survivors (G : Poly →ₗ[𝓚] V) (b : V) (hs : S ⊆ primeSet z)
    (hz : z < s) :
    ((affinePrimes s G b).card:ℝ) ≤
      total S (affineFiber s G (b-G (X^s))) (fun _ => 1) (failures (primeTest s) S) := by
  let T := affineFiber s G (b-G (X^s))
  let B := T.filter (survives (primeTest s) S)
  have hi : (affinePrimes s G b).card ≤ B.card := by
    apply card_le_card_of_injOn (fun P : Poly => P-X^s)
    · intro P hP
      obtain ⟨hp,he⟩ := mem_filter.mp hP
      obtain ⟨hm,hir,hd⟩ := mem_primes.mp hp
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_vectors.mpr (diff_degree ⟨hm,hd⟩
        ⟨monic_X_pow _,natDegree_X_pow _⟩),by rw [map_sub,he]⟩,?_⟩
      intro Q hQ ht
      obtain ⟨hq,hq',hq''⟩ := mem_primeSet.mp (hs hQ)
      have he : AdjoinRoot.mk Q (P-X^s) = -AdjoinRoot.mk Q (X^s) := ht
      have hdiv : Q ∣ P := by
        rw [map_sub] at he
        rw [← AdjoinRoot.mk_eq_zero]
        exact sub_left_inj.mp (he.trans (zero_sub _).symm)
      have heq := eq_of_monic_of_associated hq hm (hq'.associated_of_dvd hir hdiv)
      rw [heq,hd] at hq''
      exact hz.not_ge hq''
    · exact fun _ _ _ _ he => sub_left_inj.mp he
  have he : total S T (fun _ => 1) (failures (primeTest s) S) = (B.card:ℝ) := by
    unfold B
    rw [← sum_boole]
    exact sum_congr rfl fun x _ => by simp only [clean,one_mul,← survives_iff]
  rw [he]
  exact_mod_cast hi

/-- 分块筛给出带保留局部乘积的上界。 -/
theorem affine_sift (k : ℕ) (b : V) (hs : S ⊆ larger z) (hz : z < s)
    (he : ∀ D ⊆ S, (∑ P ∈ D, P.natDegree) ≤ 3+4*(k+2)*z →
      residueRange (restrictLine s G) D = LinearMap.range (restrictLine s G) ∧
        (∑ P ∈ D, P.natDegree) ≤ s) :
    ((affinePrimes s G b).card:ℝ) ≤
      (affineFiber s G (b-G (X^s))).card * (model S normRecip * (1+rate 2 k)) := by
  apply (affine_survivors G b (hs.trans sdiff_subset) hz).trans
  apply sub_sieve_upper k 0 hs _ _ _ _ (Nat.cast_nonneg _) (by intros; simp)
  · intro P _
    exact ⟨(recip_pos _).le,by simp [normRecip,badProb]⟩
  · intro D hd hD
    obtain ⟨hr,hdeg⟩ := he D hd hD
    exact affine_joint _ hd (fun P hP => ⟨(extra_primes (hs (hd hP))).1,
      (extra_primes (hs (hd hP))).2.1⟩) hdeg hr

end
end OddGoldbach.Critical

end CriticalAffineSieve

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalDirectionMean in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalAffineModel

/-!
# 剔除少量素因子的筛积损失

每个被删去的素因子至多使本地生存概率放大三分之二的倒数。
这个粗估计把三元域中的条件节省 3⁻ʳ 变成 2⁻ʳ，
仍足够给出关于秩的一致指数衰减。
-/

open Polynomial Finset Module
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Sieve SuperPolyChar2.Part52JointBinBound

variable {s z r : ℕ} {S R : Finset Poly}

/-- 以全体范数倒数作失败概率时的模型非负。 -/
theorem norm_model_nonneg (hs : S ⊆ larger z) : 0 ≤ model S normRecip := by
  apply prod_nonneg
  intro P hP
  obtain ⟨hm,hi,_⟩ := extra_primes (hs hP)
  exact (one_minus_recip_pos (prime_deg_pos hm hi)).le

/-- 删去至多 r 个测试的代价采用统一几何上界。 -/
theorem removed_model (hs : R ⊆ larger z) (hr : R.card ≤ r) :
    (2/3:ℝ)^r ≤ model R normRecip := by
  calc
    _ ≤ (2/3:ℝ)^R.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
    _ = ∏ _P ∈ R, (2/3:ℝ) := (prod_const _).symm
    _ ≤ _ := by
      refine prod_le_prod₀ (fun _ _ => by norm_num) fun P hP => ?_
      obtain ⟨hm,hi,_⟩ := extra_primes (hs hP)
      have h := prime_norm (prime_deg_pos hm hi)
      have he : normRecip P ≤ 1/3 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) h
      linarith only [he]

/-- 只使用欧拉积的平凡上界。 -/
theorem euler_le_one (d : ℕ) : euler d ≤ 1 :=
  (le_mul_of_one_le_right (euler_pos d).le
    (le_add_of_nonneg_left (Nat.cast_nonneg d))).trans (euler_upper d)

set_option maxHeartbeats 700000 in
/-- 截止次数为零时也保留一致形式。 -/
theorem larger_model (z : ℕ) :
    model (larger z) normRecip * (euler tinyCut * ((z:ℝ)+1)) ≤ 1 := by
  by_cases h : 1 ≤ z
  · rw [← mul_assoc]
    have he : model (larger z) normRecip * euler tinyCut = euler z := by
      unfold model euler larger
      rw [mul_comm,← prod_union sdiff_disjoint.symm,union_sdiff_of_subset (tiny_subset h)]
    rw [he]
    exact euler_upper z
  have h0 : z = 0 := by omega
  subst z
  have he : larger 0 = ∅ := sdiff_eq_empty_iff_subset.mpr (primeSet_mono (Nat.zero_le _))
  rw [he,model,prod_empty,one_mul,Nat.cast_zero,zero_add,mul_one]
  exact euler_le_one tinyCut

/-- 剔除 r 个测试后仍可除以截止次数加一。 -/
theorem retained_model_aux (hs : R ⊆ larger z) (hr : R.card ≤ r)
    {M : ℝ} (h₀ : 0 ≤ M) (hM : model (larger z) normRecip * M ≤ 1) :
    model (larger z \ R) normRecip * (2/3:ℝ)^r * M ≤ 1 := by
  have he : model (larger z \ R) normRecip * model R normRecip = model (larger z) normRecip := by
    unfold model
    rw [mul_comm,← prod_union sdiff_disjoint.symm,union_sdiff_of_subset hs]
  have h₁ : 0 ≤ model (larger z \ R) normRecip := norm_model_nonneg sdiff_subset
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (removed_model hs hr) h₁)
    h₀).trans (by rw [he]; exact hM)

/-- 加权欧拉积非负。 -/
theorem euler_nonneg_mul (d z : ℕ) : 0 ≤ euler d * ((z:ℝ)+1) :=
  mul_nonneg (euler_pos d).le (add_nonneg (Nat.cast_nonneg _) zero_le_one)

/-- 代入保留线性因子的上界。 -/
theorem retained_model (hs : R ⊆ larger z) (hr : R.card ≤ r) :
    model (larger z \ R) normRecip * (2/3:ℝ)^r * (euler tinyCut * ((z:ℝ)+1)) ≤ 1 :=
  retained_model_aux hs hr (euler_nonneg_mul _ _) (larger_model _)

/-- 由素多项式计数公式直接得到所有正次数上的统一下界。 -/
theorem prime_count_lower (hs : 0 < s) : (𝓺:ℝ)^s ≤ 3*(s:ℝ)*(primes s).card := by
  exact_mod_cast primes_floor s hs

/-- 固定筛深度八，对应任意非空测试层总次数至多为 43z。 -/
def affineCut (s r : ℕ) := s / (r+1) / 43

/-- 使用有界长度的中国剩余式时，最末一个测试也在预算内。 -/
theorem affineCut_room (hs : 0 < s) (r : ℕ) : affineCut s r < s ∧
    (s:ℝ) ≤ 43*(r+1:ℝ)*(affineCut s r+1:ℝ) := by
  have hh : affineCut s r < s := by
    unfold affineCut
    have := Nat.div_le_self s (r+1)
    omega
  refine ⟨hh,?_⟩
  have hn : s < 43*(r+1)*(affineCut s r+1) := by
    rw [mul_right_comm 43,← Nat.div_lt_iff_lt_mul (Nat.succ_pos r)]
    change s/(r+1) < 43*(s/(r+1)/43+1)
    omega
  exact_mod_cast hn.le

end
end OddGoldbach.Critical

end CriticalAffineModel

section CriticalAffineHit

/-!
# 首一素多项式的仿射命中概率

若线性条件秩为 r，则直接得到 (r+1)2⁻ʳ 型上界。
再以几何级数吸收线性因子，变成 (3/4)ʳ 型，
便于与逐槽至多减半的秩估计衔接。
-/

open Polynomial Finset Module
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Sieve SuperPolyChar2.Part52JointBinBound

variable {s z r : ℕ} {V : Type*} [AddCommGroup V] [Module (𝓚) V]

/-- 把各个非负量的估计合并，暂时保留关于秩的线性因子。 -/
theorem affine_bounds {M X Y Z P E R : ℝ} (hr : r ≤ s)
    (hM : 0 ≤ M) (hE : 0 < E) (hR : 0 ≤ R) (hP : 0 ≤ P)
    (hx : X ≤ Y * (M * R)) (hy : Y ≤ (𝓺:ℝ)^(s-r)) (hz : Z = (z:ℝ)+1)
    (hm : M * (2/3:ℝ)^r * (E*Z) ≤ 1)
    (hp : (𝓺:ℝ)^s ≤ 3*(s:ℝ)*P) (hs : (s:ℝ) ≤ 43*(r+1:ℝ)*Z) :
    X * 2^r ≤ (129*R/E) * ((r:ℝ)+1) * P := by
  have ht := hx.trans (mul_le_mul_of_nonneg_right hy (mul_nonneg hM hR))
  have he : (𝓺:ℝ)^(s-r) * 2^r ≤ (𝓺:ℝ)^s * (2/3:ℝ)^r := by
    have hq : (2:ℝ)/𝓺 ≤ 2/3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) order_ge_real
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq r) (by positivity))
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),mul_right_comm,← pow_add,
      Nat.sub_add_cancel hr]
  have hZ : 0 < Z := by rw [hz]; positivity
  apply le_of_mul_le_mul_right _ (mul_pos hE hZ)
  calc
    _ ≤ ((𝓺:ℝ)^(s-r) * (M*R)) * (2:ℝ)^r * (E*Z) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity))
        (mul_pos hE hZ).le
    _ ≤ (𝓺:ℝ)^s * R * (M*(2/3:ℝ)^r*(E*Z)) := by
      rw [show ((𝓺:ℝ)^(s-r)*(M*R))*(2:ℝ)^r*(E*Z) = ((𝓺:ℝ)^(s-r)*2^r)*(M*R)*(E*Z) by ring]
      exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right he (mul_nonneg hM hR)) (mul_pos hE hZ).le) (by apply le_of_eq; ring)
    _ ≤ (𝓺:ℝ)^s * R := mul_le_of_le_one_right (by positivity) hm
    _ ≤ (3*(43*((r:ℝ)+1)*Z)*P) * R :=
      mul_le_mul_of_nonneg_right (hp.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs (by norm_num)) hP)) hR
    _ = _ := by field_simp; ring

/-- 把线性因子吸收到指数。 -/
theorem affine_decay {X P C : ℝ} (hP : 0 ≤ P) (hC : 0 ≤ C)
    (h : X * 2^r ≤ C * ((r:ℝ)+1) * P) :
    X ≤ 2*C * (3/4:ℝ)^r * P := by
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^r by positivity)
  have hb := one_add_mul_le_pow (show -(2:ℝ) ≤ 1/2 by norm_num) r
  have hh : (r:ℝ)+1 ≤ 2*((3/4:ℝ)*2)^r := by
    rw [show (3/4:ℝ)*2 = 1+1/2 by norm_num]
    linarith only [hb]
  refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC) hP).trans_eq ?_)
  rw [mul_pow]
  ring

/-- 结合筛积、素数计数及参数窗口。 -/
theorem affine_combine {M X Y P E R : ℝ} (hr : r ≤ s)
    (hM : 0 ≤ M) (hE : 0 < E) (hR : 0 ≤ R) (hP : 0 ≤ P)
    (hx : X ≤ Y * (M * R)) (hy : Y ≤ (𝓺:ℝ)^(s-r))
    (hm : M * (2/3:ℝ)^r * (E*((z:ℝ)+1)) ≤ 1)
    (hp : (𝓺:ℝ)^s ≤ 3*(s:ℝ)*P) (hs : (s:ℝ) ≤ 43*(r+1:ℝ)*((z:ℝ)+1)) :
    X ≤ 2 * (129 * R / E) * (3/4:ℝ)^r * P := by
  have h := affine_bounds (z := z) (Z := (z:ℝ)+1) hr hM hE hR hP hx hy rfl hm hp hs
  exact affine_decay hP (div_nonneg (mul_nonneg (by norm_num) hR) hE.le) h

/-- 筛深度八给出的绝对常数。 -/
def hitFactor : ℝ := 2 * (129 * (1+rate 2 8) / euler tinyCut)

/-- 固定常数为正。 -/
theorem hitFactor_pos : 0 < hitFactor :=
  mul_pos (by norm_num) (div_pos (mul_pos (by norm_num) (add_pos zero_lt_one (positive_rate _)))
    (euler_pos _))

variable [Module.Finite (𝓚) V]

/-- 为每组仿射条件选取实际使用的筛素因子。 -/
theorem affine_selection (s : ℕ) (hs : 0 < s) (G : Poly →ₗ[𝓚] V) (b : V) :
    let z := affineCut s (lineRank s G)
    ∃ R ⊆ larger z, R.card ≤ lineRank s G ∧
      ((affinePrimes s G b).card:ℝ) ≤
        (affineFiber s G (b-G (X^s))).card * (model (larger z \ R) normRecip * (1+rate 2 8)) := by
  let r := lineRank s G
  let z := affineCut s r
  let L := restrictLine s G
  have hp (P : Poly) (hP : P ∈ larger z) : P.Monic ∧ Irreducible P :=
    ⟨(extra_primes hP).1,(extra_primes hP).2.1⟩
  obtain ⟨R,hR,hr,hgood⟩ := discard_primes L hp (Nat.mul_div_le s (r+1))
  have hv : ∀ D ⊆ larger z \ R, (∑ P ∈ D, P.natDegree) ≤ 3+4*(8+2)*z →
      residueRange L D = LinearMap.range L ∧ (∑ P ∈ D, P.natDegree) ≤ s := by
    intro D hD hdeg
    have he : (∑ P ∈ D, P.natDegree) ≤ s/(r+1) := by
      by_cases h₀ : z = 0
      · have ht : larger z = ∅ := by
          rw [h₀]
          exact sdiff_eq_empty_iff_subset.mpr (primeSet_mono (Nat.zero_le _))
        have hd : D = ∅ := by
          have hsub : D ⊆ larger z := hD.trans sdiff_subset
          rw [ht] at hsub
          exact Subset.antisymm hsub (empty_subset _)
        rw [hd,sum_empty]
        exact Nat.zero_le _
      · change (∑ P ∈ D, P.natDegree) ≤ 3+4*(8+2)*(s/(r+1)/43) at hdeg
        change s/(r+1)/43 ≠ 0 at h₀
        omega
    exact ⟨hgood D hD he,he.trans (Nat.div_le_self _ _)⟩
  exact ⟨R,hR,hr,affine_sift 8 b sdiff_subset (affineCut_room hs r).1 hv⟩

/-- 任何次数的首一素多项式满足一个仿射条件的比例按秩指数衰减。 -/
theorem affine_hit (s : ℕ) (hs : 0 < s) (G : Poly →ₗ[𝓚] V) (b : V) :
    ((affinePrimes s G b).card:ℝ) ≤
      hitFactor * (3/4:ℝ)^(lineRank s G) * (primes s).card := by
  let r := lineRank s G
  let z := affineCut s r
  obtain ⟨R,hR,hr,ha⟩ := affine_selection s hs G b
  have hh : 0 ≤ 1+rate 2 8 := (add_pos zero_lt_one (positive_rate _)).le
  have hy : ((affineFiber s G (b-G (X^s))).card:ℝ) ≤ (𝓺:ℝ)^(s-r) := by
    exact_mod_cast affineFiber_card s G (b-G (X^s))
  have hM : 0 ≤ model (larger z \ R) normRecip :=
    norm_model_nonneg (z := z) sdiff_subset
  rw [hitFactor]
  have hr' : R.card ≤ r := hr
  have hz' : R ⊆ larger z := hR
  have hm := retained_model (z := z) (r := r) hz' hr'
  have half : ∀ n : ℕ, n = tinyCut →
      ((affinePrimes s G b).card:ℝ) ≤
      2*(129*(1+rate 2 8)/euler n)*(3/4:ℝ)^r*(primes s).card := by
    intro n hn
    have hm' : model (larger z \ R) normRecip * (2/3:ℝ)^r * (euler n * ((z:ℝ)+1)) ≤ 1 :=
      by rw [hn]; exact hm
    have h₁ := affine_combine (z := z) (r := r) (s := s)
      (M := model (larger z \ R) normRecip)
      (X := (affinePrimes s G b).card)
      (Y := (affineFiber s G (b-G (X^s))).card)
      (P := (primes s).card) (E := euler n) (R := 1+rate 2 8)
    exact h₁ (lineRank_le s G) hM (euler_pos n) hh (Nat.cast_nonneg _) ha hy
      hm' (prime_count_lower hs) (affineCut_room hs r).2
  exact half tinyCut rfl

end
end OddGoldbach.Critical

end CriticalAffineHit

section CriticalDirections

/-!
# 非线性平移族的有效比例

先按特征减一次幂因子的有序素数槽分纤维。除去总比例指数小的异常槽后，
最后一个自由素数满足秩足够高的线性条件，因而仍有指数节省。
两个节省取公共指数即可，次数不必事先彼此互异。
-/

open Polynomial Finset Module
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ} {s c u : ℕ}

/-- 自由素数和组成特征减一次幂因子的素数槽。 -/
def directions (s : ℕ) (D : ι → ℕ) : Finset (Poly × (ι → Poly)) :=
  (primes s) ×ˢ slots D

/-- 特征次幂平移前固定的乘数。 -/
def direction (v : Poly × (ι → Poly)) : Poly := v.1 * (slotProduct v.2)^(𝓹-1)

/-- 将行探测映射的多项式输入域扩大到整个环。 -/
def fullProbe (f : Frequency) (Q : Poly) (c : ℕ) :
    Poly →ₗ[𝓚] Module.Dual (𝓚) (Window c) where
  toFun g := (f.comp (LinearMap.mul (𝓚) Poly (Q*g))).comp (cubeLine c)
  map_add' g h := by
    apply LinearMap.ext
    intro z
    change f (Q*(g+h)*cubeLine c z) =
      f (Q*g*cubeLine c z) + f (Q*h*cubeLine c z)
    rw [mul_add,add_mul,map_add]
  map_smul' a g := by
    apply LinearMap.ext
    intro z
    change f (Q*(a • g)*cubeLine c z) = a • f (Q*g*cubeLine c z)
    rw [mul_smul_comm,smul_mul_assoc,map_smul]

/-- 限制回窗口时，秩的两个定义完全一致。 -/
theorem fullProbe_rank (f : Frequency) (Q : Poly) (s c : ℕ) :
    lineRank s (fullProbe f Q c) = probeRank f Q s c := rfl

omit [DecidableEq ι] in
/-- 有效方向的首个素因子属于指定的线性纤维。 -/
theorem direction_probe {x : Poly × (ι → Poly)} {f : Frequency}
    (h : compatible direction c f x) :
    fullProbe f ((slotProduct x.2)^(𝓹-1)) c x.1 = 0 := by
  apply LinearMap.ext
  intro z
  change f ((slotProduct x.2)^(𝓹-1)*x.1*cubeLine c z) = 0
  rw [cubeLine_apply,mul_comm _ x.1]
  exact h (untwist z.val) (untwist_mem (mem_vectors.mpr (mem_degreeLT.mp z.property)))

/-- 固定全部特征减一次幂槽时，有效方向嵌入该仿射纤维。 -/
theorem live_slice (s c : ℕ) (D : ι → ℕ) (f : Frequency) (x : ι → Poly) :
    ((live (directions s D) direction c f).filter fun a => a.2 = x).card ≤
      (affinePrimes s (fullProbe f ((slotProduct x)^(𝓹-1)) c) 0).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro a ha
    obtain ⟨hh,he⟩ := mem_filter.mp ha
    obtain ⟨hp,hc⟩ := mem_filter.mp hh
    rw [← he]
    exact mem_filter.mpr ⟨(mem_product.mp hp).1,direction_probe hc⟩
  · intro a ha b hb he
    exact Prod.ext he ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

/-- 好槽的秩达到所需阈值，异常槽直接使用平凡上界。 -/
theorem direction_slice (hs : 0 < s) (D : ι → ℕ) (f : Frequency) (x : ι → Poly)
    (hx : x ∈ slots D)
    (hu : 2^Fintype.card ι * u ≤ probeRank f 1 (s+(𝓹-1)*∑ i, D i) c) :
    (((live (directions s D) direction c f).filter fun a => a.2 = x).card:ℝ) ≤
      (if x ∈ deficient f s c D univ then ((primes s).card:ℝ) else 0) +
        hitFactor * (3/4:ℝ)^u * (primes s).card := by
  apply le_trans (Nat.cast_le.mpr (live_slice s c D f x))
  by_cases h : x ∈ deficient f s c D univ
  · rw [ite_eq_left h]
    exact le_add_of_le_of_nonneg (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
      (mul_nonneg (mul_nonneg hitFactor_pos.le (by positivity)) (Nat.cast_nonneg _))
  rw [ite_eq_right h,zero_add]
  have ht : probeRank f 1 (s+(𝓹-1)*∑ i, D i) c ≤
      2^Fintype.card ι * probeRank f ((slotProduct x)^(𝓹-1)) s c := by
    rw [← card_univ,← slotRank_all f s c D]
    exact le_of_not_gt (fun h' => h (mem_filter.mpr ⟨hx,h'⟩))
  have hr := Nat.le_of_mul_le_mul_left (hu.trans ht) (by positivity)
  apply (affine_hit s hs _ _).trans
  rw [fullProbe_rank]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr) hitFactor_pos.le)
    (Nat.cast_nonneg _)

/-- 特征减一次幂槽的损失和最后一个素因子的损失相加。 -/
theorem direction_bound (f : Frequency) (hs : 0 < s)
    (hd : ∀ i, 0 < D i ∧ (𝓹-1)*D i ≤ s) (ht : ∀ i, u ≤ D i)
    (hu : 2^Fintype.card ι * u ≤ probeRank f 1 (s+(𝓹-1)*∑ i, D i) c) :
    ((live (directions s D) direction c f).card:ℝ) ≤
      (3*Fintype.card ι + hitFactor) * (3/4:ℝ)^u * (directions s D).card := by
  let T := live (directions s D) direction c f
  let E := deficient f s c D univ
  have hT (a) (ha : a ∈ T) : a.2 ∈ slots D := (mem_product.mp (mem_filter.mp ha).1).2
  have h₁ : (T.card:ℝ) ≤ (E.card:ℝ)*(primes s).card +
      (slots D).card * (hitFactor * (3/4:ℝ)^u * (primes s).card) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) hT,Nat.cast_sum]
    apply (sum_le_sum (fun x hx => direction_slice hs D f x hx hu)).trans_eq
    rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul]
    have he : ((slots D).filter (· ∈ E)) = E := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp fun h => (mem_filter.mp h).1)
    rw [he]
  have h₂ := deficient_bound f c hd ht univ
  rw [card_univ] at h₂
  apply h₁.trans
  apply (add_le_add_left (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (primes s).card)) _).trans_eq
  rw [directions,card_product,Nat.cast_mul]
  ring

end
end OddGoldbach.Critical

end CriticalDirections

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalDirectionMean in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalWaveSieve

/-!
# 频率能量作为样本权重的分块筛

在有限频率集上给定任意系数。若频率的秩有界，
且筛中只测试高于二倍秩的素因子，则筛涉及的全部低阶联合矩
都精确分解为空间总能量乘各局部概率。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Sieve SuperPolyChar2.Part52JointBinBound

variable {S D : Finset Poly} {z k m l c j : ℕ} {T : Finset Frequency}

/-- 多个失败事件同时发生，等价于相应的各个剩余类落入指定集合。 -/
theorem joint_filter_eq (U : Tests) (hd : D ⊆ S) (m : ℕ) :
    ((vectors m).filter fun x => D ⊆ failures U S x) = selected m D U := by
  ext x
  rw [mem_filter,selected,mem_filter]
  exact and_congr_right fun _ =>
    ⟨fun he P hP => (mem_filter.mp (he hP)).2,fun he _ hP =>
      mem_filter.mpr ⟨hd hP,he _ hP⟩⟩

/-- 筛模数的整除确保每个局部测试值不变。 -/
theorem joint_congr (U : Tests) (D : Finset Poly) {x y : Poly}
    (hd : (∏ P ∈ D, P) ∣ x-y) :
    (∀ P ∈ D, AdjoinRoot.mk P x ∈ U P) ↔ ∀ P ∈ D, AdjoinRoot.mk P y ∈ U P := by
  apply forall_congr'
  intro P
  apply forall_congr'
  intro hP
  have he : P ∣ x-y := (dvd_prod_of_mem (fun P => P) hP).trans hd
  rw [← AdjoinRoot.mk_eq_zero,map_sub,sub_eq_zero] at he
  rw [he]

/-- 对任意一组短筛测试直接使用正交公式和余数均匀分布。 -/
theorem joint_wave (ht : T ⊆ modes m)
    (hr : ∀ f ∈ T, probeRank f 1 l c ≤ j)
    (hc : 2*j < c) (hm : l+𝓹*(2*j) ≤ m)
    (hd : D ⊆ S) (hp : ∀ P ∈ D, P.Monic ∧ Irreducible P ∧ 2*j < P.natDegree)
    (hx : (∑ P ∈ D, P.natDegree) ≤ l) (U : Tests) (b : Frequency → ℂ) :
    joint (vectors m) (fun x => ‖wave T b x‖^2) (failures U S) D =
      ((𝓺:ℝ)^m * ∑ f ∈ T, ‖b f‖^2) * ∏ P ∈ D, freq P (U P) := by
  let R (x : Poly) := ∀ P ∈ D, AdjoinRoot.mk P x ∈ U P
  let H (x : Poly) : ℝ := if R x then 1 else 0
  have hsep : Separated m T (fun x => H x) := by
    apply separated_periodic ht hr hc hm (S := D) (fun P hP => (hp P hP).2)
    · rw [natDegree_prod_of_monic _ _ (fun P hP => (hp P hP).1)]
      exact hx
    · intro x _ y _ hxy
      have he : R x ↔ R y := joint_congr U D hxy
      simp only [H,he]
  have hH : ∑ x ∈ vectors m, H x = ((selected m D U).card:ℝ) := by
    unfold H
    rw [sum_boole]
    rfl
  rw [joint,sum_filter]
  calc
    _ = ∑ x ∈ vectors m, H x * ‖wave T b x‖^2 :=
      sum_congr rfl fun x _ => by
        have he : D ⊆ failures U S x ↔ R x :=
          ⟨fun h P hP => (mem_filter.mp (h hP)).2,fun h _ hP =>
            mem_filter.mpr ⟨hd hP,h _ hP⟩⟩
        simp only [H,he,ite_mul,one_mul,zero_mul]
    _ = _ := by
      rw [energy hsep,hH,crt_freq m D (fun P hP => ⟨(hp P hP).1,(hp P hP).2.1⟩)
        (hx.trans (by omega)) U]
      ring

/-- 以全部筛后点或其中任意子集为目标，允许额外剔除点。 -/
theorem wave_sieve (k : ℕ) (F : Poly) (ht : T ⊆ modes m)
    (hr : ∀ f ∈ T, probeRank f 1 l c ≤ j)
    (hc : 2*j < c) (hm : l+𝓹*(2*j) ≤ m) (hb : 3+4*(k+2)*z ≤ l)
    (hs : S ⊆ larger z) (hd : ∀ P ∈ S, 2*j < P.natDegree)
    (U : Tests) (hU : ∀ P ∈ S, freq P (U P) = badProb F P)
    (B : Finset Poly) (hB : B ⊆ vectors m) (hR : ∀ x ∈ B, survives U S x)
    (b : Frequency → ℂ) :
    ∑ x ∈ B, ‖wave T b x‖^2 ≤
      ((𝓺:ℝ)^m * ∑ f ∈ T, ‖b f‖^2) * (model S (badProb F) * (1+rate 2 k)) := by
  let w (x : Poly) := ‖wave T b x‖^2
  let A := failures U S
  have hw (x : Poly) : 0 ≤ w x := sq_nonneg _
  have hle : ∑ x ∈ B, ‖wave T b x‖^2 ≤ total S (vectors m) w A := by
    have he : ∑ x ∈ B, ‖wave T b x‖^2 = ∑ x ∈ B, w x * clean S (A x) := by
      refine sum_congr rfl fun x hx => ?_
      rw [clean,ite_eq_left ((survives_iff U S x).mp (hR _ hx)),mul_one]
    rw [he]
    exact sum_le_sum_of_subset_of_nonneg hB fun x _ _ => mul_nonneg (hw _) (by
      unfold clean
      split <;> norm_num)
  apply hle.trans
  apply sub_sieve_upper k F hs _ w A _ (by positivity) (fun _ _ => hw _)
    (fun P _ => ⟨badProb_nonneg F P,le_rfl⟩)
  intro D hD hdeg
  rw [joint_wave ht hr hc hm hD _ (hdeg.trans hb) U b]
  · rw [prod_congr rfl (fun P hP => hU P (hD hP))]
  · intro P hP
    obtain ⟨hP₁,hP₂,_⟩ := extra_primes (hs (hD hP))
    exact ⟨hP₁,hP₂,hd P (hD hP)⟩

end
end OddGoldbach.Critical

end CriticalWaveSieve

section FFAffine

/-!
Local tests for the two summands G and F-G in a progression.
An invertible step B permutes the residue classes, so precisely
one or two are forbidden according as the prime divides F or not.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open OddGoldbach.Crt

def affineTests (F A B : Poly) : Tests :=
  fun P => (fun y => AdjoinRoot.mk P A + AdjoinRoot.mk P B * y) ⁻¹'
    ({AdjoinRoot.mk P F,0} : Set (AdjoinRoot P))

theorem tests_iff (F A B P x : Poly) :
    AdjoinRoot.mk P x ∉ affineTests F A B P ↔
      ¬P ∣ (A+B*x) ∧ ¬P ∣ (F-(A+B*x)) := by
  simp only [affineTests,Set.mem_preimage,Set.mem_insert_iff,Set.mem_singleton_iff,
    not_or,← AdjoinRoot.mk_eq_zero,map_sub,map_add,map_mul,sub_eq_zero]
  grind

theorem affineTests_card (F A B P : Poly) (hi : Irreducible P) (hb : ¬P ∣ B) :
    (affineTests F A B P).ncard = if P ∣ F then 1 else 2 := by
  let _ : Fact (Irreducible P) := ⟨hi⟩
  let e := (Equiv.mulLeft₀ (AdjoinRoot.mk P B) (mt AdjoinRoot.mk_eq_zero.mp hb)).trans
    (Equiv.addLeft (AdjoinRoot.mk P A))
  change (e ⁻¹' ({AdjoinRoot.mk P F,0} : Set (AdjoinRoot P))).ncard = _
  rw [← e.image_symm_eq_preimage,Set.ncard_image_of_injective _ e.symm.injective]
  by_cases h : P ∣ F
  · simp [AdjoinRoot.mk_eq_zero.mpr h,h]
  · exact (Set.ncard_pair (mt AdjoinRoot.mk_eq_zero.mp h)).trans (ite_eq_right h).symm

theorem affineTests_freq (F A B P : Poly) (hi : Irreducible P) (hb : ¬P ∣ B) :
    freq P (affineTests F A B P) = badProb F P := by
  rw [freq,affineTests_card F A B P hi hb,badProb]
  push_cast
  rfl

theorem affineTests_compl (F A B P : Poly) (hm : P.Monic) (hi : Irreducible P) (hb : ¬P ∣ B) :
    freq P (affineTests F A B P)ᶜ = localWeight F P := by
  have h : (affineTests F A B P).Finite := Set.finite_of_ncard_pos (by
    rw [affineTests_card F A B P hi hb]
    split <;> decide)
  have hc : (affineTests F A B P).ncard ≤ 𝓺^P.natDegree := by
    rw [affineTests_card F A B P hi hb]
    have h3 : 3 ≤ 𝓺^P.natDegree := by exact_mod_cast prime_norm (prime_deg_pos hm hi)
    split <;> omega
  rw [freq,Set.ncard_compl _ h,rc hm,Nat.cast_sub hc,Nat.cast_pow,sub_div,
    div_self (by positivity)]
  exact congrArg (fun b => 1-b) (affineTests_freq F A B P hi hb)

def sifted (m z : ℕ) (F A B : Poly) : Finset Poly :=
  (vectors m).filter fun x => rough z (A+B*x) ∧ rough z (F-(A+B*x))

theorem sifted_eq (m z : ℕ) (F A B : Poly) :
    sifted m z F A B = selected m (primeSet z) (fun P => (affineTests F A B P)ᶜ) := by
  ext x
  simp only [sifted,selected,mem_filter,rough,Set.mem_compl_iff,tests_iff]
  grind

end
end OddGoldbach

end FFAffine

section FFRoughRow

/-!
Uniform roughness count on an exterior row, in characteristic three.
The estimate is valid whichever exterior divisor has the larger degree.
One needs no coprimality condition on the target F.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open SuperPolyChar2.Part52JointBinBound

theorem sifted_count (m z k : ℕ) (F A B : Poly) (hz : 1 ≤ z)
    (hd : 3 + 4*(k+2)*z ≤ m) (hB : rough z B) :
    |((sifted m z F A B).card:ℝ) - (𝓺:ℝ)^m * avoid z F| ≤ (𝓺:ℝ)^m * avoid z F * rate 2 k := by
  rw [sifted_eq]
  apply sieve_vectors m z k F _ hz hd
  · intro P hp
    obtain ⟨hm,hi,_⟩ := mem_primeSet.mp hp
    exact affineTests_compl F A B P hm hi (hB P (tiny_subset hz hp))
  · intro P hp
    obtain ⟨_,hi,_,_⟩ := extra_primes hp
    exact affineTests_freq F A B P hi (hB P (mem_sdiff.mp hp).1)

theorem rough_mul {z : ℕ} {E J : Poly} : rough z (E*J) ↔ rough z E ∧ rough z J := by
  constructor
  · intro h
    exact ⟨fun P hp hP => h P hp (dvd_mul_of_dvd_left hP _),
      fun P hp hP => h P hp (dvd_mul_of_dvd_right hP _)⟩
  · rintro ⟨he,hj⟩ P hp h
    exact ((mem_primeSet.mp hp).2.1.prime.dvd_or_dvd h).elim (he P hp) (hj P hp)

def roughRow (N z : ℕ) (F E J : Poly) : Finset Poly :=
  (rowPts N F E J).filter fun G => rough z G ∧ rough z (F-G)

theorem roughRow_card {N : ℕ} (z : ℕ) {F E J A C : Poly} (hE : E.Monic) (hJ : J.Monic)
    (hc : IsCoprime E J) (hd : (E*J).natDegree ≤ N) (he : E*A+J*C=F)
    (hm : monicAt N (E*A)) :
    (roughRow N z F E J).card =
      (sifted (N-(E*J).natDegree) z F (E*A) (E*J)).card := by
  rw [roughRow,row_image hE hJ hc hd he hm,filter_image,
    card_image_of_injective _ (affine_injective hE hJ A)]
  apply congrArg Finset.card
  ext x
  simp only [mem_filter,sifted,mul_add,← mul_assoc]

theorem roughRow_estimate {N z k : ℕ} (F : Poly) {E J : Poly} (hE : E.Monic) (hJ : J.Monic)
    (hc : IsCoprime E J) (hz : 1 ≤ z) (he : rough z E) (hj : rough z J)
    (hd : 3 + 4*(k+2)*z ≤ N-E.natDegree-J.natDegree) :
    let m := N-E.natDegree-J.natDegree
    |((roughRow N z F E J).card:ℝ) - (𝓺:ℝ)^m * avoid z F| ≤ (𝓺:ℝ)^m * avoid z F * rate 2 k := by
  have hdeg : (E*J).natDegree = E.natDegree+J.natDegree := natDegree_mul hE.ne_zero hJ.ne_zero
  have hlt : (E*J).natDegree ≤ N := by omega
  obtain ⟨A,C,heq,hm⟩ := affine_origin F hE hJ hc hlt
  rw [roughRow_card z hE hJ hc hlt heq hm,hdeg,← Nat.sub_sub]
  exact sifted_count _ z k F (E*A) (E*J) hz hd (rough_mul.mpr ⟨he,hj⟩)

end
end OddGoldbach

end FFRoughRow

section CriticalBandEnergy

/-!
# 单个频带在粗糙行上的能量

秩至多 j 时只筛次数大于 2j 的素因子，并总是舍去一次素因子。
若可用筛层为空，直接用普通帕塞瓦尔公式。两种情形合并后，
平方能量额外付出的代价至多为常数乘 (2j+1)²。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Sieve SuperPolyChar2.Part52JointBinBound

variable {m z l c k j : ℕ} {T : Finset Frequency} {F A B : Poly}

/-- 统一记录参数对空间域、筛测试和频率列数的要求。 -/
structure Room (m z l c k : ℕ) : Prop where
  positive : 1 ≤ z
  budget : 3 + 4*(k+2)*z ≤ l
  columns : z ≤ c
  length : l+𝓹*z ≤ m

/-- 在参数允许的范围内，粗糙行的总点数上界。 -/
theorem Room.card_le (h : Room m z l c k) (F A : Poly) (hB : rough z B) :
    ((sifted m z F A B).card:ℝ) ≤ (𝓺:ℝ)^m * avoid z F * (1+rate 2 k) := by
  have h₁ := (abs_le.mp (sifted_count m z k F A B h.positive
    (h.budget.trans ((Nat.le_add_right _ _).trans h.length)) hB)).2
  rw [mul_add,mul_one]
  linarith only [h₁]

/-- 局部失败集由指定仿射行给出，点数筛和能量筛用相同的局部概率。 -/
theorem partial_layer (h : Room m z l c k) (F A : Poly) (hB : rough z B)
    (ht : T ⊆ modes m) (hr : ∀ f ∈ T, probeRank f 1 l c ≤ j)
    (b : Frequency → ℂ) :
    ∑ x ∈ sifted m z F A B, ‖wave T b x‖^2 ≤
      ((𝓺:ℝ)^m * ∑ f ∈ T, ‖b f‖^2) *
      (model (primeSet z \ primeSet (min z (2*j+1))) (badProb F) * (1+rate 2 k)) := by
  have hsub : sifted m z F A B ⊆ vectors m := filter_subset _ _
  by_cases hz : z ≤ 2*j+1
  · -- 此时没有可用的大素因子层。
    rw [min_eq_left hz,sdiff_self,show (⊥ : Finset Poly) = ∅ from rfl,model,prod_empty,one_mul,← energy_wave ht]
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
      (le_mul_of_one_le_right (sum_nonneg fun _ _ => sq_nonneg _)
        (le_add_of_nonneg_right (positive_rate k).le))
  rw [min_eq_right (le_of_not_ge hz)]
  have hc : 2*j < c := lt_of_lt_of_le (by omega) h.columns
  have hm : l+𝓹*(2*j) ≤ m := le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 𝓹 (by omega)) _) h.length
  have hs : primeSet z \ primeSet (2*j+1) ⊆ larger z :=
    sdiff_subset_sdiff (Subset.refl _) (tiny_subset (by omega))
  apply wave_sieve k F ht hr hc hm h.budget hs _ (affineTests F A B) _ _ hsub _ b
  · intro P hP
    exact lt_trans (Nat.lt_succ_self _) (extra_primes hP).2.2.1
  · intro P hP
    exact affineTests_freq _ _ _ _ (extra_primes hP).2.1 (hB P (mem_sdiff.mp hP).1)
  · intro x hx P hP
    rw [tests_iff]
    have hp := (mem_sdiff.mp hP).1
    exact ⟨(mem_filter.mp hx).2.1 P hp,(mem_filter.mp hx).2.2 P hp⟩

/-- 对低秩频率集，取完整筛密度为统一单位后的平方能量界。 -/
theorem band_energy (h : Room m z l c k) (F A : Poly) (hB : rough z B)
    (ht : T ⊆ modes m) (hr : ∀ f ∈ T, probeRank f 1 l c ≤ j)
    (b : Frequency → ℂ) :
    ∑ x ∈ sifted m z F A B, ‖wave T b x‖^2 ≤
      ((𝓺:ℝ)^m * ∑ f ∈ T, ‖b f‖^2) *
      (avoid z F * (2*(j:ℝ)+1)^2 * sieveFactor k) := by
  apply (partial_layer h F A hB ht hr b).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hd : 1 ≤ min z (2*j+1) := le_min h.positive (by omega)
  apply (layer_model hd (min_le_left _ _) F k).trans
  have hd' : ((min z (2*j+1) : ℕ):ℝ) ≤ 2*(j:ℝ)+1 := by exact_mod_cast (min_le_right z (2*j+1))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd' _) (avoid_positive _ _).le)
    (sieveFactor_pos _).le

end
end OddGoldbach.Critical

end CriticalBandEnergy

section CriticalConcentration

/-!
# 从方向比例到临界类投影误差

不必把频率划成对数层，直接按每一个秩求和。只要在秩 t 上
有效方向比例不超过 δ(t)²，投影误差便由 (2t+1)δ(t) 的尾和控制。
频率估计和空间估计各施用一次柯西不等式，故没有额外窗口损失。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open SuperPolyChar2.Part52JointBinBound

variable {m z l c k j : ℕ} {T : Finset Frequency} {F A B I : Poly}
  {ι : Type*} {U : Finset ι} {Q : ι → Poly} {G : ι → Poly → ℂ}

/-- 筛点数和频带筛权取几何平均。 -/
def bandFactor (k : ℕ) : ℝ := Real.sqrt ((1+rate 2 k) * sieveFactor k)

/-- 两次筛估计合并后所需的代数形式。 -/
theorem band_cs {X Y Z r s t w d N : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : 0 ≤ w)
    (hd : 0 ≤ d) (hn : 0 ≤ N)
    (hy : 0 ≤ Y) (hz : 0 ≤ Z) (hc : X^2 ≤ Y*Z)
    (ha : Y ≤ r*s*t) (hb : Z ≤ (r*(d^2*N^2))*(s*w^2*sieveFactor k)) :
    X ≤ r*s*N*Real.sqrt (t*sieveFactor k)*(w*d) := by
  have hh := (mul_le_mul ha hb hz (hy.trans ha))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg ht (sieveFactor_pos k).le)]
  exact (hc.trans hh).trans_eq (by ring)

/-- 单个频带的筛后绝对值总和。 -/
theorem band_sum {d : ℝ} (hd : 0 ≤ d)
    (h : Room m z l c k) (F A : Poly) (hB : rough z B)
    (ht : T ⊆ modes m) (hr : ∀ f ∈ T, probeRank f 1 l c ≤ j)
    (hg : ∀ a ∈ U, ∀ x ∈ vectors m, ‖G a x‖ ≤ 1)
    (hs : Stable m c U Q G) (hl : ∀ f ∈ T, ((live U Q c f).card:ℝ) ≤ d^2 * U.card) :
    ∑ x ∈ sifted m z F A B, ‖wave T (combined m U G) x‖ ≤
      (𝓺:ℝ)^m * avoid z F * U.card * bandFactor k * ((2*(j:ℝ)+1)*d) := by
  let b := combined m U G
  let R := sifted m z F A B
  have he : ∑ f ∈ T, ‖b f‖^2 ≤ d^2 * (U.card:ℝ)^2 :=
    combined_energy (sq_nonneg _) ht hg hs hl
  have hz : ∑ x ∈ R, ‖wave T b x‖^2 ≤
      ((𝓺:ℝ)^m*(d^2 * (U.card:ℝ)^2)) * (avoid z F * (2*(j:ℝ)+1)^2 * sieveFactor k) := by
    apply (band_energy h F A hB ht hr b).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
      (mul_nonneg (mul_nonneg (avoid_positive _ _).le (sq_nonneg _)) (sieveFactor_pos _).le)
  exact band_cs (by positivity) (avoid_positive _ _).le
    (add_nonneg zero_le_one (positive_rate k).le) (by positivity) hd (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _) sq_sum_le_card_mul_sum_sq
    (h.card_le F A hB) hz

/-- 任意已保留子集之外恰好是差波。 -/
theorem difference_wave (m n : ℕ) (I : Poly) (b : Frequency → ℂ) (x : Poly) :
    wave (modes m) b x - wave (keptModes m I n) b x =
      wave (modes m \ keptModes m I n) b x := by
  exact (sum_sdiff_eq_sub (show keptModes m I n ⊆ modes m from filter_subset _ _)).symm

/-- 三元临界类投影的显式有限尾界。 -/
theorem concentrated (h : Room m z l c k) (F A : Poly) (hB : rough z B)
    (hc : j < c) (hi : Universal I j) (hl : I.natDegree+𝓹 ≤ l) (hm : m ≤ l+𝓹*c)
    (hg : ∀ a ∈ U, ∀ x ∈ vectors m, ‖G a x‖ ≤ 1)
    (hs : Stable m c U Q G) (δ : ℕ → ℝ) (hδ : ∀ t, 0 ≤ δ t)
    (hu : ∀ f ∈ modes m, j < probeRank f 1 l c →
      ((live U Q c f).card:ℝ) ≤ (δ (probeRank f 1 l c))^2 * U.card) :
    ∑ x ∈ sifted m z F A B, ‖(∑ a ∈ U, G a x) -
      wave (keptModes m I (m-𝓹*(j+1))) (combined m U G) x‖ ≤
      (𝓺:ℝ)^m * avoid z F * U.card * bandFactor k * ∑ t ∈ Ioc j c, (2*(t:ℝ)+1)*δ t := by
  let T := modes m \ keptModes m I (m-𝓹*(j+1))
  let b := combined m U G
  let R := sifted m z F A B
  let r (f : Frequency) := probeRank f 1 l c
  have ht (f : Frequency) (hf : f ∈ T) : r f ∈ Ioc j c := by
    obtain ⟨hf,hne⟩ := mem_sdiff.mp hf
    exact mem_Ioc.mpr ⟨lt_of_not_ge (fun hr => hne (low_keptModes hf hr hc hi hl hm)),
      (probeRank_le _ _ _ _).2⟩
  calc
    _ = ∑ x ∈ R, ‖wave T b x‖ := by
      refine sum_congr rfl fun x hx => ?_
      rw [← combined_total U G (mem_filter.mp hx).1,difference_wave]
    _ ≤ ∑ x ∈ R, ∑ t ∈ Ioc j c, ‖wave (T.filter fun f => r f = t) b x‖ := by
      refine sum_le_sum fun x _ => ?_
      unfold wave
      rw [← sum_fiberwise_of_maps_to ht]
      exact norm_sum_le _ _
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro t ht'
      refine band_sum (hδ t) h F A hB ?_ ?_ hg hs ?_
      · exact (filter_subset _ _).trans sdiff_subset
      · exact fun _ hf => ((mem_filter.mp hf).2 : r _ = t).le
      · intro f hf
        obtain ⟨hf,he⟩ := mem_filter.mp hf
        have hj := (mem_Ioc.mp (ht f hf)).1
        exact (show ((live U Q c f).card:ℝ) ≤ (δ (r f))^2 * U.card from
          hu f (mem_sdiff.mp hf).1 hj).trans_eq (by rw [he])

end
end OddGoldbach.Critical

end CriticalConcentration

section CriticalGeometric

/-!
# 秩尾和的统一小量

令 b 同时控制秩的最坏缩减倍数以及窗口长度与素因子次数的比。
每经过 2b 个整数秩，标准差至少多出一个四分之三的因子。
以伯努利不等式改写为一个普通几何级数，便可一次选定截断秩，
而不依赖各行的实际长度。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {b : ℕ}

/-- 使用一个不含实数幂的公比。 -/
def rankBase (b : ℕ) : ℝ := 1 - 1/(8*(b:ℝ))

/-- 公比为正且严格小于一。 -/
theorem rankBase_bounds (hb : 0 < b) : 0 < rankBase b ∧ rankBase b < 1 := by
  have h : (1:ℝ) ≤ b := by exact_mod_cast hb
  unfold rankBase
  constructor
  · rw [sub_pos,div_lt_iff₀ (by positivity)]
    linarith only [h]
  · exact sub_lt_self _ (by positivity)

/-- 一整个秩块的代价。 -/
theorem rankBase_block (hb : 0 < b) : (3/4:ℝ) ≤ rankBase b ^ (2*b) := by
  have h : -(2:ℝ) ≤ -(1/(8*(b:ℝ))) := by
    have hh := (rankBase_bounds hb).1
    unfold rankBase at hh
    linarith only [hh]
  unfold rankBase
  rw [sub_eq_add_neg]
  refine le_trans ?_ (one_add_mul_le_pow h (2*b))
  push_cast
  have h' : (b:ℝ) ≠ 0 := by positivity
  exact le_of_eq (by field_simp; ring)

/-- 离散块计数可控制为等比数列。 -/
theorem rankBase_bound (hb : 0 < b) (t : ℕ) :
    (3/4:ℝ)^(t/(2*b)) ≤ 4/3 * rankBase b ^ t := by
  have hv := rankBase_bounds hb
  have ht : t < (t/(2*b)+1)*(2*b) :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2*b)).mp (Nat.lt_succ_self _)
  calc
    _ = 4/3 * (3/4:ℝ)^(t/(2*b)+1) := by rw [pow_succ]; ring
    _ ≤ 4/3 * (rankBase b ^ (2*b))^(t/(2*b)+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (rankBase_block hb) _)
        (by norm_num)
    _ ≤ _ := by
      rw [← pow_mul,mul_comm (2*b)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hv.1.le hv.2.le ht.le)
        (by norm_num)

/-- 几何级数乘以一次因子仍可和。 -/
theorem rank_summable (hb : 0 < b) (C : ℝ) :
    Summable fun t : ℕ => (2*(t:ℝ)+1)*(C*rankBase b ^ t) := by
  have hv := rankBase_bounds hb
  have h : ‖rankBase b‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos hv.1]; exact hv.2
  have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1 h
  have h₂ := summable_geometric_of_lt_one hv.1.le hv.2
  apply ((h₁.mul_left (2*C)).add (h₂.mul_left C)).congr
  intro t
  simp only [pow_one]
  ring

/-- 选择一个不依赖实际列数的秩截断点。 -/
theorem rank_tail (hb : 0 < b) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ c > j,
      (∑ t ∈ Ioc j c, (2*(t:ℝ)+1)*(C*rankBase b ^ t)) < ε := by
  let g (t : ℕ) := (2*(t:ℝ)+1)*(C*rankBase b ^ t)
  have hs : Summable g := rank_summable hb C
  obtain ⟨J,hJ⟩ := Metric.cauchySeq_iff.mp hs.hasSum.tendsto_sum_nat.cauchySeq ε hε
  refine ⟨J,fun j hj c hc => ?_⟩
  have h := hJ (c+1) (by omega) (j+1) (by omega)
  have he : Ioc j c = Ico (j+1) (c+1) := by ext t; rw [mem_Ioc,mem_Ico]; omega
  rw [Real.dist_eq,← sum_range_add_sum_Ico g (show j+1 ≤ c+1 by omega),add_sub_cancel_left] at h
  rw [he]
  exact (le_abs_self _).trans_lt h

end
end OddGoldbach.Critical

end CriticalGeometric

section CriticalDirectionMean

/-!
# 平方乘数方向的平均值集中

将总槽数和各槽的最小长度合并成两个固定参数 a 与 b。
对任意一组有界且具有立方平移不变性的函数，
其方向平均值与固定高位和模数的条件平均只差一个任意小量，
小量以粗糙条件的预期生存概率为单位。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
  {m z s c k a b j : ℕ} {A B I F : Poly}

/-- 平移族在标准差尺度的常数。 -/
def directionFactor (a : ℕ) : ℝ := Real.sqrt (3*(a:ℝ)+hitFactor) * (4/3)

/-- 方向常数非负。 -/
theorem directionFactor_nonneg (a : ℕ) : 0 ≤ directionFactor a :=
  mul_nonneg (Real.sqrt_nonneg _) (by norm_num)

/-- 给方向族各个槽的长度留出统一下界。 -/
structure DirectionSize (s c a b : ℕ) (D : ι → ℕ) : Prop where
  positive : 0 < s
  slots : Fintype.card ι ≤ a
  power : 2^a ≤ b
  degrees : ∀ i, 0 < D i ∧ (𝓹-1)*D i ≤ s
  large : ∀ i, c ≤ b * D i

omit [DecidableEq ι] in
/-- 公共尺度必为正。 -/
theorem DirectionSize.pos (h : DirectionSize s c a b D) : 0 < b :=
  lt_of_lt_of_le (by positivity) h.power

/-- 任意频率的有效方向数上界，以普通几何幂表示。 -/
theorem direction_rate (h : DirectionSize s c a b D) (f : Frequency) :
    ((live (directions s D) direction c f).card:ℝ) ≤
      (directionFactor a * rankBase b ^ (probeRank f 1 (s+(𝓹-1)*∑ i, D i) c))^2 *
      (directions s D).card := by
  let t := probeRank f 1 (s+(𝓹-1)*∑ i, D i) c
  let q := t/(2*b)
  have hb : b*(2*q) ≤ t := by
    rw [← mul_assoc,mul_comm b]
    exact Nat.mul_div_le _ _
  have hc : t ≤ c := (probeRank_le _ _ _ _).2
  have hr : 2^Fintype.card ι * (2*q) ≤ t :=
    (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide : 0 < 2) h.slots).trans h.power)).trans hb
  have hd (i : ι) : 2*q ≤ D i :=
    Nat.le_of_mul_le_mul_left (hb.trans (hc.trans (h.large i))) h.pos
  apply (direction_bound f h.positive h.degrees hd hr).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have hs : 0 ≤ 3*(a:ℝ)+hitFactor := add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hitFactor_pos.le
  rw [directionFactor,mul_assoc (Real.sqrt _),mul_pow,Real.sq_sqrt hs,mul_comm 2 q,pow_mul]
  exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.slots)
    (show (0:ℝ) ≤ 3 by norm_num)) le_rfl) (pow_le_pow_left₀ (by positivity) (rankBase_bound h.pos t) _)
    (sq_nonneg _) hs

/-- 一次确定截断秩，之后所有同尺寸自由倍数都满足相同的筛后集中界。 -/
theorem direction_mean (a b k : ℕ) (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
      {m z s c j : ℕ} {I F A B : Poly} {G : Poly × (ι → Poly) → Poly → ℂ},
    DirectionSize s c a b D → Room m z (s+(𝓹-1)*∑ i, D i) c k → rough z B →
    J ≤ j → j < c → Universal I j → I.natDegree+𝓹 ≤ s+(𝓹-1)*∑ i, D i →
    m ≤ s+(𝓹-1)*(∑ i, D i)+𝓹*c →
    (∀ v ∈ directions s D, ∀ x ∈ vectors m, ‖G v x‖ ≤ 1) →
    Stable m c (directions s D) direction G →
    ∑ x ∈ sifted m z F A B,
      ‖(∑ v ∈ directions s D, G v x) -
        wave (keptModes m I (m-𝓹*(j+1))) (combined m (directions s D) G) x‖ ≤
      (𝓺:ℝ)^m * avoid z F * (directions s D).card * ε := by
  have hk : 0 < bandFactor k :=
    Real.sqrt_pos.mpr (mul_pos (add_pos zero_lt_one (positive_rate _)) (sieveFactor_pos _))
  obtain ⟨J,hJ⟩ := rank_tail hb (directionFactor a) (div_pos hε hk)
  refine ⟨J,?_⟩
  intro ι inst inst' D m z s c j I F A B G hd h hB hj hc hi hl hm hg hs
  apply (concentrated h F A hB hc hi hl hm hg hs
    (fun t => directionFactor a * rankBase b ^ t)
    (fun t => mul_nonneg (directionFactor_nonneg _) (pow_nonneg (rankBase_bounds hb).1.le _))
    (fun f _ _ => direction_rate hd f)).trans
  rw [mul_assoc (_ * _ * _) (bandFactor _)]
  exact mul_le_mul_of_nonneg_left
    (by rw [mul_comm]; exact ((lt_div_iff₀ hk).mp (hJ j hj c hc)).le)
    (mul_nonneg (mul_nonneg (by positivity) (avoid_positive _ _).le) (Nat.cast_nonneg _))

end
end OddGoldbach.Critical

end CriticalDirectionMean

end
