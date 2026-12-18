import Conjectures.Goldbach.FfsumOdd.Profile
import Conjectures.Goldbach.FfsumOdd.DoubleRows
import Conjectures.Goldbach.FfsumOdd.DirectionMean
import Conjectures.Goldbach.FfsumOdd.Inserted
import Conjectures.Goldbach.FfsumOdd.PatternMoments
import Conjectures.Goldbach.FfsumOdd.RoughTools
import Conjectures.Goldbach.FfsumOdd.FieldAndSieve
import Conjectures.Goldbach.FfsumOdd.DoubleExceptions
import Conjectures.Goldbach.FfsumOdd.WindowSupply

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalSliceTail in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalDuoSlice

/-!
# 半长度双行的一端按素因子分层

第一端分解为 EX，E 为次数 v 的素因子，X 的系数只取决于 X。
第二端分解为 JY，J 为次数 u 的无平方因子标记，Y 携带莫比乌斯权。
对固定的 E 与 J 均排除目标多项式的素因子。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 外部次数固定时的有符号双行切片。 -/
def duoSlice (y v u e h : ℕ) (F : Poly) (f a : Poly → ℝ) : ℝ :=
  ∑ E ∈ (primes v).filter (fun E => IsCoprime E F),
    ∑ J ∈ (Pattern.Degree.modelSet y u).filter (fun J => IsCoprime J F),
      ∑ X ∈ monics e, ∑ Y ∈ monics h,
        if E*X+J*Y=F ∧ rough y (E*X) ∧ rough y (J*Y) then
          f X * (a J * μ Y) else 0

end
end OddGoldbach.Critical

end CriticalDuoSlice

section CriticalSliceData

/-!
# 共同坐标上的双行权重

先固定共同坐标 X，分开两个端点的粗糙条件。
第二个分子由行方程唯一确定，因此带符号行权的绝对值至多为一。
两个外部因子均排除目标的素因子。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical.Slice

noncomputable section

open Pattern.Degree

/-- 允许的第一个素因子。 -/
def outer (v : ℕ) (F : Poly) := (primes v).filter fun E => IsCoprime E F

/-- 第二个端点的允许标记。 -/
def marks (y u : ℕ) (F : Poly) := (modelSet y u).filter fun M => IsCoprime M F

/-- 共同余因子的取值集合。 -/
def support (y e : ℕ) := (monics e).filter (rough y)

/-- 指定余因子和外部参数后的单行符号。 -/
def sign (y h : ℕ) (F E J X : Poly) : ℝ :=
  ∑ Y ∈ monics h, if E*X+J*Y=F ∧ rough y Y then μ Y else 0

/-- 从给定次数的全部行读取 X 处的权重。 -/
def strand (y v u h : ℕ) (F : Poly) (a : Poly → ℝ) (X : Poly) : ℝ :=
  ∑ E ∈ outer v F, ∑ J ∈ marks y u F, a J * sign y h F E J X

/-- 同一次数的共同坐标给出的实内积。 -/
def pair (y v w u e j : ℕ) (F : Poly) (a : Poly → ℝ) : ℝ :=
  ∑ X ∈ support y e, strand y v w (j-w) F a X * strand y v u (j-u) F a X

variable {F E J X Y : Poly} {v u w h e y j : ℕ}

/-- 取第一个外因子的首一性与次数。 -/
theorem outer_monic (he : E ∈ outer v F) : monicAt v E :=
  mem_monics.mp (mem_filter.mp (mem_filter.mp he).1).1

/-- 标记的首一性与次数。 -/
theorem marks_monic (hj : J ∈ marks y u F) : monicAt u J :=
  let t := mem_modelSet.mp (mem_filter.mp hj).1
  ⟨t.1,t.2.1⟩

/-- 标记一定粗糙。 -/
theorem marks_rough (hj : J ∈ marks y u F) : rough y J :=
  (mem_modelSet.mp (mem_filter.mp hj).1).2.2.1

/-- 共同坐标的个数由粗糙密度递推控制。 -/
theorem support_size (hy : 0 < y) (he : 0 < e) :
    ((support y e).card : ℝ) ≤ (𝓺:ℝ)^e/(y:ℝ) := by
  have h := R_crude hy he
  change ((support y e).card:ℝ)/(𝓺:ℝ)^e ≤ _ at h
  rw [div_le_iff₀ (by positivity),one_div,inv_mul_eq_div] at h
  exact h

/-- 标记集合小于完整粗糙集合。 -/
theorem marks_size (F : Poly) (hy : 0 < y) (hu : 0 < u) :
    ((marks y u F).card : ℝ) ≤ (𝓺:ℝ)^u/(y:ℝ) :=
  (Nat.cast_le.mpr (card_le_card fun _ hj =>
    mem_filter.mpr ⟨mem_monics.mpr (marks_monic hj),marks_rough hj⟩)).trans (support_size hy hu)

/-- 在已知解处精确计算行权。 -/
theorem sign_eq (hj : J ≠ 0) (hY : monicAt h Y) (he : E*X+J*Y=F) (y : ℕ) :
    sign y h F E J X = if rough y Y then μ Y else 0 := by
  rw [sign,sum_eq_single_of_mem Y (mem_monics.mpr hY)]
  · simp [he]
  · intro Z _ hn
    exact ite_eq_right fun hz => hn (mul_left_cancel₀ hj
      (add_left_cancel (hz.1.trans he.symm)))

/-- 非零行权提供一个具体的粗糙解。 -/
theorem sign_witness (hn : sign y h F E J X ≠ 0) :
    ∃ Y, monicAt h Y ∧ E*X+J*Y=F ∧ rough y Y := by
  by_contra! he
  exact hn (sum_eq_zero fun Y hY => ite_eq_right fun h => he Y (mem_monics.mp hY) h.1 h.2)

/-- 单行权有界。 -/
theorem sign_bound (y h : ℕ) (F E X : Poly) (hj : J ≠ 0) : |sign y h F E J X| ≤ 1 := by
  by_cases hn : sign y h F E J X = 0
  · simp [hn]
  obtain ⟨Y,hY,he,hr⟩ := sign_witness hn
  rw [sign_eq hj hY he,ite_eq_left hr]
  exact mu_le Y

/-- 交换两个外部标记只会交换乘法顺序。 -/
theorem pair_swap (y v w u e j : ℕ) (F : Poly) (a : Poly → ℝ) :
    pair y v w u e j F a = pair y v u w e j F a :=
  sum_congr rfl fun _ _ => mul_comm _ _

end
end OddGoldbach.Critical.Slice

end CriticalSliceData

section CriticalSliceRows

/-!
# 外部参数的乘积与均方展开

把两个有序的单行拆为第一端两枚素因子与第二端两枚标记。
这样异常行可以先固定素因子对，正常行可以直接利用双行消去定理。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical.Slice

noncomputable section

/-- 将两个有序因子对放入双行参数。 -/
def pack : (Poly × Poly) × (Poly × Poly) ↪ Duo where
  toFun z := ⟨z.1.2,z.2.1,z.1.1,z.2.2⟩
  inj' := by
    rintro ⟨⟨E,D⟩,J,M⟩ ⟨⟨E',D'⟩,J',M'⟩ h
    simp_all

/-- 所有双行的外部参数集合。 -/
def rows (y v w u : ℕ) (F : Poly) :=
  ((outer v F ×ˢ outer v F) ×ˢ (marks y w F ×ˢ marks y u F)).map pack

/-- 共同坐标 X 上两行符号的乘积。 -/
def factor (y h₁ h₂ : ℕ) (F : Poly) (q : Duo) (X : Poly) : ℝ :=
  sign y h₁ F q.E q.J X * sign y h₂ F q.D q.M X

/-- 一对行上相关的绝对值。 -/
def line (y h₁ h₂ e : ℕ) (F : Poly) (q : Duo) : ℝ :=
  |∑ X ∈ support y e, factor y h₁ h₂ F q X|

variable {y v w u e h₁ h₂ j : ℕ} {F : Poly} {q : Duo} {a : Poly → ℝ}

/-- 行和的绝对值非负。 -/
theorem line_nonneg : 0 ≤ line y h₁ h₂ e F q := abs_nonneg _

/-- 行集合的四个独立约束。 -/
theorem mem_rows :
    q ∈ rows y v w u F ↔
      q.E ∈ outer v F ∧ q.D ∈ outer v F ∧ q.J ∈ marks y w F ∧ q.M ∈ marks y u F := by
  constructor
  · intro h
    obtain ⟨⟨⟨E,D⟩,J,M⟩,hh,rfl⟩ := mem_map.mp h
    simp only [mem_product] at hh
    exact ⟨hh.1.1,hh.1.2,hh.2.1,hh.2.2⟩
  · rintro ⟨hE,hD,hJ,hM⟩
    exact mem_map.mpr ⟨((q.E,q.D),q.J,q.M),
      mem_product.mpr ⟨mem_product.mpr ⟨hE,hD⟩,mem_product.mpr ⟨hJ,hM⟩⟩,rfl⟩

/-- 依次展开四个外部因子。 -/
theorem sum_rows (y v w u : ℕ) (F : Poly) (f : Duo → ℝ) :
    ∑ q ∈ rows y v w u F, f q =
      ∑ E ∈ outer v F, ∑ D ∈ outer v F, ∑ J ∈ marks y w F, ∑ M ∈ marks y u F,
        f ⟨D,J,E,M⟩ := by
  rw [rows,sum_map,sum_product]
  simp only [sum_product]
  rfl

/-- 固定共同坐标后展开两行的乘积。 -/
theorem pair_expand (y v w u e j : ℕ) (F : Poly) (a : Poly → ℝ) :
    pair y v w u e j F a = ∑ q ∈ rows y v w u F, (a q.J * a q.M) *
      ∑ X ∈ support y e, factor y (j-w) (j-u) F q X := by
  simp_rw [mul_sum]
  rw [sum_comm]
  unfold pair
  refine sum_congr rfl fun X _ => ?_
  rw [sum_rows,strand,strand]
  simp_rw [sum_mul,mul_sum]
  refine sum_congr rfl fun E _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun D _ => sum_congr rfl fun J _ => sum_congr rfl fun M _ =>
    by dsimp only [factor]; ring

/-- 对有界的外部系数，内积不超过未加权的所有双行绝对值和。 -/
theorem pair_bound (y v w u e j : ℕ) (F : Poly) (ha : ∀ P, |a P| ≤ 1) :
    |pair y v w u e j F a| ≤ ∑ q ∈ rows y v w u F, line y (j-w) (j-u) e F q := by
  rw [pair_expand]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
  rw [abs_mul,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_mul
    (ha _) (ha _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))

end
end OddGoldbach.Critical.Slice

end CriticalSliceRows

section CriticalDuoNumeric

/-!
# 双行禁类修正的平均估计所需数值界

把每个线性模数带来的节省保留为四分之三的幂。
一方面每个不可约因子的单位类数至少为二的次数次幂，
另一方面非主角色的平方根误差也足以支付这一较弱衰减。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 多项式因子与几何误差的统一常数。 -/
theorem duo_geometric (v : ℕ) : (v:ℝ)*(v+2)*(4/5)^v ≤ 1000 := by
  induction v with
  | zero => norm_num
  | succ v ih =>
    push_cast
    by_cases h : 10 ≤ v
    · have hv : (10:ℝ) ≤ v := by exact_mod_cast h
      have he : ((v:ℝ)+1)*(v+1+2)*(4/5) ≤ v*(v+2) := by
        nlinarith only [hv,sq_nonneg ((v:ℝ)-10)]
      rw [pow_succ,mul_comm ((4/5:ℝ)^v),← mul_assoc]
      exact (mul_le_mul_of_nonneg_right he (by positivity)).trans ih
    · have hv : (v:ℝ) ≤ 10 := by exact_mod_cast (le_of_not_ge h)
      refine (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_
      exact (mul_le_mul (show (v:ℝ)+1 ≤ 11 by linarith)
        (show (v:ℝ)+1+2 ≤ 13 by linarith) (by positivity) (by norm_num)).trans (by norm_num)

/-- 用有理上界替代域阶的平方根。 -/
theorem duo_sqrt (v : ℕ) : Real.sqrt ((𝓺:ℝ)^v) ≤ ((𝓺:ℝ)*(3/5))^v := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [order_ge_real]) _

/-- 在全部真子次数上，平方根误差都具有和模数单位主项相同的指数节省。 -/
theorem duo_slot_error {d v : ℕ} (hd : d ≤ v) (hv : 0 < v) :
    ((d:ℝ)+2)*Real.sqrt ((𝓺:ℝ)^v) ≤
      1000 * ((𝓺:ℝ)^v/(v:ℝ)) * (3/4)^d := by
  have hp : (0:ℝ) < v := by exact_mod_cast hv
  have hh : ((d:ℝ)+2) ≤ v+2 := by exact_mod_cast Nat.add_le_add_right hd 2
  refine (mul_le_mul hh (duo_sqrt v) (Real.sqrt_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd) (by positivity))
  have he := mul_le_mul_of_nonneg_right (duo_geometric v)
    (show (0:ℝ) ≤ ((𝓺:ℝ)*(3/4))^v by positivity)
  rw [mul_assoc,← mul_pow,show (4/5:ℝ)*((𝓺:ℝ)*(3/4))=𝓺*(3/5) by ring,mul_pow] at he
  rw [mul_pow (𝓺:ℝ) (3/4)] at he
  rw [← mul_div_assoc 1000,mul_pow (𝓺:ℝ) (3/5),div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [he]

/-- 每个非平凡素模的单位数至少为二的次数次幂。 -/
theorem prime_phi_lower {d : ℕ} (hd : 0 < d) : (2:ℝ)^d ≤ (𝓺:ℝ)^d-1 := by
  have h : 2^d < 𝓺^d := Nat.pow_lt_pow_left order_ge hd.ne'
  rw [le_sub_iff_add_le]
  exact_mod_cast h

/-- 对平方自由模按素因子逐项相乘。 -/
theorem family_phi_lower (S : Finset Poly) (hs : primeFamily S) :
    (2:ℝ)^(∏ P ∈ S, P).natDegree ≤ phi (∏ P ∈ S, P) := by
  rw [phi_family_real S hs,natDegree_prod_of_monic _ _ (fun P hp => (hs P hp).1),
    ← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun P _ => by positivity)
    (fun P hp => prime_phi_lower (prime_deg_pos (hs P hp).1 (hs P hp).2))

end
end OddGoldbach.Critical

end CriticalDuoNumeric

section CriticalDuoProgression

/-!
# 同次数素因子在规定余数类中的计数

在一个素因子的槽上应用 Hayes 估计，模数是不同低次素因子的乘积。
若模数次数达到素因子的次数，则同余直接迫使这两个素因子相等，
在这里考虑的非对角部分不再有贡献。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {E g : Poly} {v : ℕ}

/-- 素因子数的首项上界。 -/
theorem duo_primes (hv : 0 < v) : ((primes v).card:ℝ) ≤ (𝓺:ℝ)^v/(v:ℝ) := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast (prime_formula v hv).1

/-- 单槽估计直接给出某个可逆余数类中的素因子总数。 -/
theorem duo_residue (hv : 0 < v) (hg : g.Monic) (he : IsCoprime E g) :
    (((primes v).filter (fun D => g ∣ E-D)).card:ℝ) ≤
      (primes v).card / (phi g:ℝ) + ((g.natDegree:ℝ)+2)*Real.sqrt ((𝓺:ℝ)^v) := by
  let D := fun (_ : Unit) => v
  have hi : ((primes v).filter (fun P => g ∣ E-P)).card ≤
      (specified D g E 0 0).card := by
    apply card_le_card_of_injOn (fun P : Poly => fun _ : Unit => P)
    · intro P hp
      obtain ⟨hm,hd⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_slots.mpr (fun _ => mem_primes.mp hm),
        by simpa [slotProduct] using hd⟩
    · intro P _ R _ h
      exact congrFun h ()
  have hu : (unitSlots D g).card ≤ (primes v).card := by
    apply card_le_card_of_injOn (fun x : Unit → Poly => x ())
    · intro x hx
      exact mem_primes.mpr (mem_slots.mp (mem_filter.mp hx).1 ())
    · intro x _ w _ he
      exact funext fun i => by cases i; exact he
  have h := (le_abs_self _).trans
    (specified_bound hg he (show 0 ≤ 1 by decide) 0 D (fun _ => hv))
  simp [slotError,D] at h
  rw [add_comm (((g.natDegree:ℝ)+2)*Real.sqrt ((𝓺:ℝ)^v))] at h
  exact (Nat.cast_le.mpr hi).trans (h.trans
    (add_le_add (div_le_div_of_nonneg_right (Nat.cast_le.mpr hu) (Nat.cast_nonneg _)) le_rfl))

set_option maxHeartbeats 450000 in
/-- 任意平方自由模，统一以四分之三的次数次幂为概率因子。 -/
theorem duo_progression (he : E ∈ primes v) (S : Finset Poly) (hs : primeFamily S) :
    ((((primes v).erase E).filter (fun D => (∏ P ∈ S, P) ∣ E-D)).card:ℝ) ≤
      1001 * ((𝓺:ℝ)^v/(v:ℝ)) * (3/4)^(∏ P ∈ S, P).natDegree := by
  let g := ∏ P ∈ S, P
  have hg : g.Monic := monic_prod_of_monic _ _ (fun P hp => (hs P hp).1)
  obtain ⟨hm,hi,hd⟩ := mem_primes.mp he
  have hv := (prime_deg_pos hm hi).trans_eq hd
  by_cases hl : g.natDegree < v
  · have hu : IsCoprime E g := hi.coprime_iff_not_dvd.mpr fun h =>
      hl.not_ge (hd.symm.trans_le (natDegree_le_of_dvd h hg.ne_zero))
    have h := duo_residue hv hg hu
    have hp : (2:ℝ)^g.natDegree ≤ phi g := family_phi_lower S hs
    have hq : ((𝓺:ℝ)^v/(v:ℝ))/2^g.natDegree ≤ (𝓺:ℝ)^v/(v:ℝ)*(3/4)^g.natDegree := by
      rw [div_eq_mul_inv _ ((2:ℝ)^_),← inv_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
        (by positivity)
    have ht : (primes v).card / (phi g:ℝ) ≤ ((𝓺:ℝ)^v/(v:ℝ))/2^g.natDegree :=
      (div_le_div_of_nonneg_right (duo_primes hv) (Nat.cast_nonneg (phi g))).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hp)
    refine le_trans (Nat.cast_le.mpr (card_le_card
      (filter_subset_filter _ (erase_subset E (primes v))))) ?_
    exact h.trans ((add_le_add (ht.trans hq) (duo_slot_error hl.le hv)).trans_eq (by ring))
  · have hh : (((primes v).erase E).filter (fun D => g ∣ E-D)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro D hD
      obtain ⟨hD,ht⟩ := mem_filter.mp hD
      obtain ⟨hne,hm'⟩ := mem_erase.mp hD
      have hz : E-D ≠ 0 := sub_ne_zero.mpr hne.symm
      have ha := diff_degree (N := v) ⟨hm,hd⟩ (mem_monics.mp (mem_filter.mp hm').1)
      rw [degree_eq_natDegree hz] at ha
      exact hl ((natDegree_le_of_dvd ht hz).trans_lt (by exact_mod_cast ha))
    rw [hh,card_empty,Nat.cast_zero]
    positivity

end
end OddGoldbach.Critical

end CriticalDuoProgression

section CriticalDuoEuler

/-!
# 双行局部重合修正的展开

仅当素因子整除 E−D 时，额外乘上 1+3/范数。
展开为同余条件后，余类上界中的四分之三次幂
足以使所有素因子的总费用不超过固定常数。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 三个局部禁类中后两项重合带来的额外代价。 -/
def duoExtra (y : ℕ) (E D : Poly) : ℝ :=
  ∏ P ∈ primeSet y, if P ∣ E-D then 1+3/(𝓺:ℝ)^P.natDegree else 1

/-- 每个外部参数对的修正因子均非负。 -/
theorem duoExtra_nonneg (y : ℕ) (E D : Poly) : 0 ≤ duoExtra y E D :=
  prod_nonneg fun P _ => by split <;> positivity

/-- 将额外因子按其素因子子集展开。 -/
theorem duo_extra_expand (y : ℕ) (E D : Poly) :
    duoExtra y E D = ∑ S ∈ (primeSet y).powerset,
      if (∏ P ∈ S, P) ∣ E-D then ∏ P ∈ S, 3/(𝓺:ℝ)^P.natDegree else 0 := by
  let f (P : Poly) : ℝ := if P ∣ E-D then 3/(𝓺:ℝ)^P.natDegree else 0
  have he : duoExtra y E D = ∏ P ∈ primeSet y, (1+f P) := by
    apply prod_congr rfl
    intro P _
    by_cases h : P ∣ E-D <;> simp [f,h]
  rw [he,prod_one_add]
  refine sum_congr rfl fun S hS => ?_
  have hs := mem_powerset.mp hS
  rw [← contains_small hs]
  by_cases h : S ⊆ smallFactors y (E-D)
  · rw [ite_eq_left h]
    exact prod_congr rfl fun P hp => ite_eq_left (mem_filter.mp (h hp)).2
  · obtain ⟨P,hp,hn⟩ := not_subset.mp h
    have hx : ¬P ∣ E-D := fun he => hn (mem_filter.mpr ⟨hs hp,he⟩)
    rw [ite_eq_right h]
    exact prod_eq_zero hp (ite_eq_right hx)

/-- 按次数逐层求和，用全部首一多项式的数目代替素因子数。 -/
theorem duo_euler_sum (y : ℕ) :
    ∑ P ∈ primeSet y, (3/(𝓺:ℝ)^P.natDegree)*(3/4)^P.natDegree ≤ 9 := by
  have hr (P : Poly) (hp : P ∈ primeSet y) : P.natDegree ∈ Ico 1 (y+1) := by
    obtain ⟨hm,hi,hd⟩ := mem_primeSet.mp hp
    exact mem_Ico.mpr ⟨prime_deg_pos hm hi,Nat.lt_succ_of_le hd⟩
  rw [← sum_fiberwise_of_maps_to (g := fun P : Poly => P.natDegree) hr]
  refine le_trans (b := ∑ i ∈ Ico 1 (y+1), 3*(3/4:ℝ)^i) ?_ ?_
  · apply sum_le_sum
    intro i _
    let S := (primeSet y).filter fun P => P.natDegree = i
    have hd : (S.card:ℝ) ≤ (𝓺:ℝ)^i := layer_card fun P hp =>
      ⟨(mem_primeSet.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
    change ∑ P ∈ S, (3/(𝓺:ℝ)^P.natDegree)*(3/4)^P.natDegree ≤ _
    rw [sum_congr rfl (g := fun _ => (3/(𝓺:ℝ)^i)*(3/4)^i) (fun _ hp =>
      by rw [(mem_filter.mp hp).2]),sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq (by field_simp)
  · rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left
      (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)) (by norm_num)).trans
        (by norm_num)

/-- 修正项与余类概率上界的全部子集卷积至多为固定常量。 -/
theorem duo_euler (y : ℕ) :
    ∑ S ∈ (primeSet y).powerset,
      (∏ P ∈ S, 3/(𝓺:ℝ)^P.natDegree)*(3/4)^(∏ P ∈ S, P).natDegree ≤ Real.exp 9 := by
  let f (P : Poly) := (3/(𝓺:ℝ)^P.natDegree)*(3/4)^P.natDegree
  have he := Real.prod_one_add_le_exp_sum (f := f) (primeSet y) (fun _ => by unfold f;positivity)
  refine le_trans ?_ (he.trans (Real.exp_le_exp.mpr (duo_euler_sum y)))
  rw [prod_one_add]
  apply le_of_eq
  refine sum_congr rfl fun S hS => ?_
  have hm (P : Poly) (hp : P ∈ S) := (mem_primeSet.mp (mem_powerset.mp hS hp)).1
  unfold f
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,natDegree_prod_of_monic _ _ hm]

end
end OddGoldbach.Critical

end CriticalDuoEuler

section CriticalDuoAverage

/-!
# 外部素因子间重合代价的平均上界

固定第一枚素因子，展开修正项，再对每个平方自由模分别估计
另一枚素因子的个数。模数次数的指数衰减保证总和绝对有界。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 固定第一枚素因子的平均上界。 -/
theorem duo_extra_fixed (y : ℕ) {v : ℕ} {E : Poly} (he : E ∈ primes v) :
    ∑ D ∈ (primes v).erase E, duoExtra y E D ≤
      1001 * ((𝓺:ℝ)^v/(v:ℝ)) * Real.exp 9 := by
  simp_rw [duo_extra_expand]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (duo_euler y) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun S hS => ?_
  have hs : primeFamily S := fun P hp =>
    let t := mem_primeSet.mp (mem_powerset.mp hS hp)
    ⟨t.1,t.2.1⟩
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (duo_progression he S hs)
    (prod_nonneg fun P _ => by positivity)).trans_eq (by ring)

/-- 对所有非对角有序素因子对的绝对上界。 -/
theorem duo_extra_sum (y v : ℕ) (hv : 0 < v) :
    ∑ E ∈ primes v, ∑ D ∈ (primes v).erase E, duoExtra y E D ≤
      1001 * Real.exp 9 * ((𝓺:ℝ)^v/(v:ℝ))^2 := by
  refine (sum_le_sum fun _ he => duo_extra_fixed y he).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (duo_primes hv) (by positivity)).trans_eq (by ring)

end
end OddGoldbach.Critical

end CriticalDuoAverage

section CriticalDuoLocal

/-!
# 双行局部概率的三次主因子

设素因子的范数倒数为 t，则局部主因子为 (1−t)³ 乘奇异乘积因子的平方。
一般位置有三枚不同的禁类。若两枚分子禁类重合，
多付一个 1+3t 即可。若该素因子整除目标，则禁类只需计一次。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 约去奇异乘积因子的公共分母。 -/
theorem duo_local_identity (t u : ℝ) (ht : t < 1) :
    (1-t)^3 * (u/(1-t)^2)^2 = u^2 / (1-t) := by
  have hh : 0 < 1-t := sub_pos.mpr ht
  field_simp

/-- 两枚禁类重合时的局部比较。 -/
theorem duo_local_double (t : ℝ) (ht : 0 ≤ t) (hl : t ≤ 1/3) :
    1-2*t ≤ ((1-2*t)^2/(1-t))*(1+3*t) := by
  have hh : 0 < 1-t := by linarith
  rw [div_mul_eq_mul_div,le_div_iff₀ hh,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)

/-- 通常位置的局部比较。 -/
theorem duo_local_triple (t : ℝ) (hl : t ≤ 1/3) :
    1-3*t ≤ (1-2*t)^2/(1-t) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg t]

/-- 将禁类数下界转化为生存率上界。 -/
theorem duo_local {P F E D : Poly} (hp : 0 < P.natDegree) {k : ℕ}
    (hk : (if P ∣ F then 1 else if P ∣ E-D then 2 else 3) ≤ k) :
    1-(k:ℝ)/(𝓺:ℝ)^P.natDegree ≤
      (1-normRecip P)^3 * (adjustedWeight F P)^2 *
        (if P ∣ E-D then 1+3/(𝓺:ℝ)^P.natDegree else 1) := by
  let t := normRecip P
  have ht : 0 ≤ t := (recip_pos _).le
  have hl : t ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (prime_norm hp)
  have ht' : t < 1 := by linarith
  have he (a : ℝ) : a/(𝓺:ℝ)^P.natDegree = a*t := by
    unfold t normRecip
    ring
  rw [he,adjustedWeight]
  change 1-(k:ℝ)*t ≤ (1-t)^3 * (localWeight F P / (1-t)^2)^2 * _
  rw [duo_local_identity _ _ ht',localWeight,he]
  by_cases hf : P ∣ F
  · rw [ite_eq_left hf] at hk ⊢
    have hm : (1:ℝ) ≤ k := by exact_mod_cast hk
    rw [one_mul,sq,mul_div_cancel_right₀ _ (sub_pos.mpr ht').ne']
    refine le_trans (b := 1-t) (sub_le_sub_left (le_mul_of_one_le_left ht hm) _) ?_
    exact le_mul_of_one_le_right (sub_pos.mpr ht').le (by split <;> simp; positivity)
  rw [ite_eq_right hf] at hk ⊢
  by_cases hd : P ∣ E-D
  · rw [ite_eq_left hd] at hk ⊢
    rw [he 3]
    have hm : (2:ℝ) ≤ k := by exact_mod_cast hk
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hm ht) _).trans
      (duo_local_double t ht hl)
  · rw [ite_eq_right hd] at hk ⊢
    rw [mul_one]
    have hm : (3:ℝ) ≤ k := by exact_mod_cast hk
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hm ht) _).trans
      (duo_local_triple t hl)

end
end OddGoldbach.Critical

end CriticalDuoLocal

section CriticalDuoRoots

/-!
# 双行的三个禁类

各斜率在素模处均非零，所以每个禁类都有代表。
前两个或首尾两个禁类重合时，素模整除目标；
后两个重合时，素模整除目标与两个外部素因子之差的乘积。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Pick

variable {p : Duo} {F X Y Z P : Poly} {v u w h₁ h₂ y : ℕ}

/-- 给出三个局部禁类，并记录其可能重合的充要估计中所需的方向。 -/
theorem Duo.Valid.roots (h : p.Valid F X Y Z v u w h₁ h₂ y y)
    (hp : P ∈ primeSet y) :
    ∃ a b c : AdjoinRoot P, a ∈ p.tests y X Y Z P ∧ b ∈ p.tests y X Y Z P ∧
      c ∈ p.tests y X Y Z P ∧ (a=b → P ∣ F) ∧ (a=c → P ∣ F) ∧
      (b=c → P ∣ F*(p.E-p.D)) := by
  obtain ⟨_,hi,hd⟩ := mem_primeSet.mp hp
  let _ : Fact (Irreducible P) := ⟨hi⟩
  let r := AdjoinRoot.mk P
  have hr (B : Poly) (hb : rough y B) : r B ≠ 0 :=
    fun hz => hb P hp (AdjoinRoot.mk_eq_zero.mp hz)
  let a := -r X / r (p.J*p.M)
  let b := r Y / r p.A
  let c := r Z / r p.B
  have ha : r X + r (p.J*p.M)*a = 0 := by
    unfold a
    rw [mul_div_cancel₀ _ (hr _ h.outer),add_neg_cancel]
  have hb : r Y - r p.A*b = 0 := by
    unfold b
    rw [mul_div_cancel₀ _ (hr _ h.other),sub_self]
  have hc : r Z - r p.B*c = 0 := by
    unfold c
    rw [mul_div_cancel₀ _ (hr _ h.base),sub_self]
  refine ⟨a,b,c,.inl ⟨hd,ha⟩,.inr (.inl hb),.inr (.inr hc),?_,?_,?_⟩
  · intro hab
    rw [← hab,A,map_mul] at hb
    rw [map_mul] at ha
    rw [← h.first,← AdjoinRoot.mk_eq_zero]
    change r _ = 0
    rw [map_add,map_mul,map_mul]
    linear_combination (r p.E)*ha + (r p.J)*hb
  · intro hac
    rw [← hac,B,map_mul] at hc
    rw [map_mul] at ha
    rw [← h.second,← AdjoinRoot.mk_eq_zero]
    change r _ = 0
    rw [map_add,map_mul,map_mul]
    linear_combination (r p.D)*ha + (r p.M)*hc
  · intro hbc
    rw [← hbc] at hc
    change P ∣ p.target F
    rw [← h.combined,← AdjoinRoot.mk_eq_zero]
    change r _ = 0
    rw [map_add,map_mul,map_mul,map_neg]
    linear_combination -(r p.B)*hb + (r p.A)*hc

/-- 三侧局部禁类数的下界，完全覆盖情形也允许取等。 -/
theorem Duo.Valid.root_lower (h : p.Valid F X Y Z v u w h₁ h₂ y y)
    (hp : P ∈ primeSet y) :
    (if P ∣ F then 1 else if P ∣ p.E-p.D then 2 else 3) ≤
      (p.tests y X Y Z P).ncard := by
  have hm := (mem_primeSet.mp hp).1
  let : Module.Finite (𝓚) (AdjoinRoot P) := hm.finite_adjoinRoot
  let : Finite (AdjoinRoot P) := Module.finite_of_finite (𝓚)
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := h.roots hp
  by_cases hf : P ∣ F
  · rw [ite_eq_left hf]
    rw [← Set.ncard_singleton a]
    exact Set.ncard_le_ncard (Set.singleton_subset_iff.mpr ha)
  rw [ite_eq_right hf]
  have hne : a ≠ b := mt hab hf
  by_cases hd : P ∣ p.E-p.D
  · rw [ite_eq_left hd,← Set.ncard_pair hne]
    exact Set.ncard_le_ncard (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb))
  have hne' : a ≠ c := mt hac hf
  have hn : b ≠ c := fun he =>
    hd ((((mem_primeSet.mp hp).2.1.prime).dvd_or_dvd (hbc he)).resolve_left hf)
  have hs : ({a,b,c} : Set (AdjoinRoot P)) ⊆ p.tests y X Y Z P :=
    Set.insert_subset ha (Set.insert_subset hb (Set.singleton_subset_iff.mpr hc))
  have hm : a ∉ ({b,c} : Set (AdjoinRoot P)) := by simp [hne,hne']
  rw [ite_eq_right hd]
  refine le_trans ?_ (Set.ncard_le_ncard hs)
  rw [Set.ncard_insert_of_notMem hm,Set.ncard_pair hn]

end
end OddGoldbach.Critical

end CriticalDuoRoots

section CriticalDuoMass

/-!
# 三侧生存率的逐点上界

全部局部主因子相乘，得到粗糙度三次衰减与奇异乘积平方。
通过奇异乘积尾部的统一下界，允许把奇异乘积延长到目标次数。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open OddGoldbach.Crt

variable {p : Duo} {F X Y Z : Poly} {v u w h₁ h₂ y n : ℕ}

/-- 对所有素因子应用局部禁类数下界，包括没有生存点的行。 -/
theorem Duo.Valid.tri_product (h : p.Valid F X Y Z v u w h₁ h₂ y y) :
    triMass y (p.tests y X Y Z) ≤ euler y ^ 3 * singular y F ^ 2 * duoExtra y p.E p.D := by
  unfold triMass euler singular duoExtra
  rw [← prod_pow,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_le_prod₀ (fun P hp => ?_) (fun P hp => duo_local
    (prime_deg_pos (mem_primeSet.mp hp).1 (mem_primeSet.mp hp).2.1) (h.root_lower hp))
  have hm := (mem_primeSet.mp hp).1
  let : Module.Finite (𝓚) (AdjoinRoot P) := hm.finite_adjoinRoot
  let : Finite (AdjoinRoot P) := Module.finite_of_finite (𝓚)
  rw [sub_nonneg,freq,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (Set.ncard_le_card _).trans_eq (rc hm)

/-- 在任意后续次数截断奇异乘积的逐行上界。 -/
theorem Duo.Valid.tri_upper (h : p.Valid F X Y Z v u w h₁ h₂ y y)
    (hy : 1 ≤ y) (hn : y ≤ n) :
    triMass y (p.tests y X Y Z) ≤
      4*(singular n F)^2 / ((y:ℝ)+1)^3 * duoExtra y p.E p.D := by
  have he : euler y ≤ 1/((y:ℝ)+1) :=
    (le_div_iff₀ (by positivity)).mpr (euler_upper y)
  have hs : singular y F ≤ 2*singular n F :=
    by linarith only [singular_tail_lower hy hn F,singular_pos n F]
  refine h.tri_product.trans (mul_le_mul_of_nonneg_right ?_ (duoExtra_nonneg _ _ _))
  refine (mul_le_mul (pow_le_pow_left₀ (euler_pos y).le he 3)
    (pow_le_pow_left₀ (singular_pos y F).le hs 2) (sq_nonneg _) (by positivity)).trans_eq ?_
  rw [div_pow,one_pow]
  ring

end
end OddGoldbach.Critical

end CriticalDuoMass

section CriticalSliceExtra

/-!
# 双行三侧生存率对全部外部因子的合计

剔除对角后，可将素因子对补全至所有有序对。
两枚标记分别用粗糙计数，另外两枚素因子用余类平均；
合起来得到关于粗糙门槛的四次衰减。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical.Slice

noncomputable section

/-- 外部素因子重合时省去整行。 -/
def correction (y : ℕ) (q : Duo) :=
  if q.D=q.E then 0 else duoExtra y q.E q.D

/-- 补全求和集合时使用的非负性。 -/
theorem correction_nonneg (y : ℕ) (q : Duo) : 0 ≤ correction y q := by
  unfold correction
  split
  · exact le_rfl
  · exact duoExtra_nonneg _ _ _

variable {v u w m h₁ h₂ n y : ℕ} {F : Poly} {X Y Z : Duo → Poly} {S : Finset Duo}

/-- 去掉素因子和目标互素的限制只会放大总和。 -/
theorem outer_extra (F : Poly) (y : ℕ) (hv : 0 < v) :
    (∑ E ∈ outer v F, ∑ D ∈ outer v F,
      if D=E then 0 else duoExtra y E D) ≤
      1001*Real.exp 9*((𝓺:ℝ)^v/(v:ℝ))^2 := by
  have hs : outer v F ⊆ primes v := filter_subset _ _
  refine le_trans ?_ (duo_extra_sum y v hv)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun E _ _ =>
    sum_nonneg fun _ _ => duoExtra_nonneg _ _ _))
  refine sum_le_sum fun E _ => ?_
  have ht : (∑ D ∈ outer v F, if D=E then 0 else duoExtra y E D) =
      ∑ D ∈ (outer v F).filter (fun D => D ≠ E), duoExtra y E D := by
    rw [sum_filter]
    exact sum_congr rfl fun D _ => by by_cases h : D=E <;> simp [h]
  rw [ht]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun D _ _ => duoExtra_nonneg _ _ _)
  intro D hd
  exact mem_erase.mpr ⟨(mem_filter.mp hd).2,hs (mem_filter.mp hd).1⟩

/-- 先求两个标记的总和，再应用素因子对上的一致上界。 -/
theorem rows_extra (F : Poly) (hy : 0 < y) (hv : y < v) (hw : 0 < w) (hu : 0 < u) :
    ∑ q ∈ rows y v w u F, correction y q ≤
      (𝓺:ℝ)^(2*v+u+w) * (1001 * Real.exp 9) / (y:ℝ)^4 := by
  have he : ∑ q ∈ rows y v w u F, correction y q =
      (marks y w F).card * ((marks y u F).card *
        (∑ E ∈ outer v F, ∑ D ∈ outer v F, if D=E then 0 else duoExtra y E D)) := by
    rw [sum_rows]
    simp only [correction,sum_const,nsmul_eq_mul,mul_sum]
  have hh := (outer_extra F y (hy.trans hv)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by positivity) (by positivity : (0:ℝ)<y)
        (by exact_mod_cast hv.le : (y:ℝ) ≤ v)) 2) (by positivity))
  have hp : 0 ≤ ∑ E ∈ outer v F, ∑ D ∈ outer v F,
      if D=E then 0 else duoExtra y E D :=
    sum_nonneg fun E _ => sum_nonneg fun D _ =>
      by split; exact le_rfl; exact duoExtra_nonneg _ _ _
  rw [he]
  refine (mul_le_mul (marks_size F hy hw)
    (mul_le_mul (marks_size F hy hu) hh hp (by positivity))
    (mul_nonneg (Nat.cast_nonneg _) hp) (by positivity)).trans_eq ?_
  rw [two_mul,pow_add,pow_add,pow_add]
  ring

end
end OddGoldbach.Critical.Slice

end CriticalSliceExtra

section CriticalSliceWindow

/-!
# 自由坐标的准确长度

有效双行上的任意两组解之差，第一端必被两个标记的积整除。
若第一端的次数较长，长度限制来自第二端的首项相消。
这样两种端点顺序都能用同一个自由窗口。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical.Slice

noncomputable section

/-- 给出允许平移的下界，并要求至少有一端精确固定窗口。 -/
structure Size (v w u e h₁ h₂ m : ℕ) : Prop where
  first : w+u+m ≤ e
  left : v+u+m ≤ h₁
  right : v+w+m ≤ h₂
  tight : w+u+m = e ∨ v+u+m = h₁

variable {q : Duo} {F X Y Z X' Y' Z' t : Poly} {y v w u e h₁ h₂ m : ℕ}

/-- 第一端的平移步长是两个标记的积。 -/
theorem step_degree (h : q.Clean F v u w) : monicAt (w+u) (q.J*q.M) :=
  monicAt_mul (mem_monics.mp h.long) (mem_monics.mp h.short)

/-- 两组解的第一端之差被相应标记整除。 -/
theorem shift_divides {E J : Poly} (hu : IsCoprime J E)
    (h₁ : E*X+J*Y=F) (h₂ : E*X'+J*Y'=F) : J ∣ X'-X := by
  apply hu.dvd_of_dvd_mul_left
  exact ⟨Y-Y',by linear_combination h₂-h₁⟩

/-- 若两个同次数首一多项式之差为 B 的倍数，则商的次数严格受限。 -/
theorem diff_small {B : Poly} {a : ℕ} (hx : monicAt e X) (hx' : monicAt e X')
    (hb : monicAt a B) (he : a+m=e) (ht : X'-X=B*t) : t ∈ vectors m := by
  have hl := diff_degree hx' hx
  rw [ht,← he,← hb.2] at hl
  exact (vector_mul hb.1.ne_zero).mp (mem_vectors.mpr hl)

/-- 共同坐标上的有效条目全部来自窗口内的某个平移。 -/
theorem in_window (g : Size v w u e h₁ h₂ m)
    (h : q.Valid F X Y Z v u w h₁ h₂ y y) (hx : monicAt e X)
    (hx' : monicAt e X') (hn : factor y h₁ h₂ F q X' ≠ 0) :
    X' ∈ (vectors m).image (fun t => X+(q.J*q.M)*t) := by
  obtain ⟨Y',hy',h₁',_⟩ := sign_witness (left_ne_zero_of_mul hn)
  obtain ⟨Z',_,h₂',_⟩ := sign_witness (right_ne_zero_of_mul hn)
  obtain ⟨hd,hj⟩ := IsCoprime.mul_left_iff.mp h.clean.pair
  have hme := (IsCoprime.mul_right_iff.mp hd).2
  obtain ⟨hje,hjm⟩ := IsCoprime.mul_right_iff.mp hj
  obtain ⟨t,ht⟩ := hjm.mul_dvd (shift_divides hje h.first h₁')
    (shift_divides hme.symm h.second h₂')
  refine mem_image.mpr ⟨t,?_,by rw [← ht];ring⟩
  rcases g.tight with h₀|h₀
  · exact diff_small hx hx' (step_degree h.clean) h₀ ht
  · apply diff_small hy' h.left h.clean.other h₀
    apply mul_left_cancel₀ (mem_monics.mp h.clean.long).1.ne_zero
    unfold Duo.A
    linear_combination h.first-h₁'+q.E*ht

/-- 自由窗口内的平移保持第一端的首一性和次数。 -/
theorem window_monic (g : Size v w u e h₁ h₂ m) (h : q.Clean F v u w)
    (hx : monicAt e X) (ht : t ∈ vectors m) : monicAt e (X+(q.J*q.M)*t) := by
  have hh := (vector_mul (step_degree h).1.ne_zero).mpr ht
  rw [(step_degree h).2] at hh
  exact monicAt_add hx (mem_vectors.mp (vector_raise hh g.first))

end
end OddGoldbach.Critical.Slice

end CriticalSliceWindow

section CriticalSliceLine

/-!
# 把双行内积化为共同方向上的相关和

第一端的坐标沿两个标记的积平移。像集以外的项全为零；
像集上两个分子由方程唯一给出，三侧粗糙条件恰好对应三侧筛。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical.Slice

noncomputable section

variable {q : Duo} {F X Y Z t : Poly} {y v w u e h₁ h₂ m : ℕ}

/-- 固定起点后，内积可完全限制在自由窗口上。 -/
theorem window_sum (g : Size v w u e h₁ h₂ m)
    (h : q.Valid F X Y Z v u w h₁ h₂ y y) (hx : monicAt e X) :
    ∑ R ∈ support y e, factor y h₁ h₂ F q R =
    ∑ t ∈ vectors m, if rough y (X+q.J*q.M*t) then
        factor y h₁ h₂ F q (X+q.J*q.M*t) else 0 := by
  let A (t : Poly) := X+q.J*q.M*t
  have hi : Function.Injective A :=
    fun r s he => mul_left_cancel₀ (step_degree h.clean).1.ne_zero (add_left_cancel he)
  have hs : (vectors m).image A ⊆ monics e := by
    intro R hR
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hR
    exact mem_monics.mpr (window_monic g h.clean hx ht)
  rw [support,sum_filter]
  symm
  refine Eq.trans (sum_image (f := fun R => if rough y R then factor y h₁ h₂ F q R else 0)
    hi.injOn).symm ?_
  refine sum_subset hs fun R hr hn => ?_
  have hz : factor y h₁ h₂ F q R = 0 :=
    Classical.byContradiction fun he => hn (in_window g h hx (mem_monics.mp hr) he)
  simp [hz]

/-- 在自由坐标的一个点上辨认两个符号及三个粗糙度条件。 -/
theorem window_factor (g : Size v w u e h₁ h₂ m)
    (h : q.Valid F X Y Z v u w h₁ h₂ y y) (ht : t ∈ vectors m) :
    ((if rough y (X+q.J*q.M*t) then factor y h₁ h₂ F q (X+q.J*q.M*t) else 0 : ℝ):ℂ) =
      let p := q.frame X Y Z t
      if rough y p.a ∧ rough y p.c₁ ∧ rough y p.c₂ then
        (μ p.c₁:ℂ)*(μ p.c₂:ℂ)*phase 0 t else 0 := by
  let p := q.frame X Y Z t
  have h₁' := sign_eq (mem_monics.mp h.clean.long).1.ne_zero
    (h.frame_left g.left ht) (h.shift_first t) y
  have h₂' := sign_eq (mem_monics.mp h.clean.short).1.ne_zero
    (h.frame_right g.right ht) (h.shift_second t) y
  have hz : phase 0 t = 1 := phase_one _ _ rfl
  change ((if rough y p.a then factor y h₁ h₂ F q p.a else 0 : ℝ):ℂ) = _
  rw [factor,h₁',h₂',hz]
  by_cases ha : rough y p.a <;> by_cases hb : rough y p.c₁ <;>
    by_cases hc : rough y p.c₂ <;> simp only [p] at * <;> simp [*]

/-- 一条有效双行的绝对内积就是零相位的相关和。 -/
theorem line_eq (g : Size v w u e h₁ h₂ m)
    (h : q.Valid F X Y Z v u w h₁ h₂ y y) (hx : monicAt e X) :
    line y h₁ h₂ e F q = duoRow q X Y Z m y y 0 := by
  rw [line,window_sum g h hx,← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sum,duoRow]
  exact congrArg norm (sum_congr rfl fun _ ht => window_factor g h ht)

end
end OddGoldbach.Critical.Slice

end CriticalSliceLine

section CriticalSliceMask

/-!
# 异常双行的一个统一判据

对固定的两枚素因子 E、D，令 H=E D F(E−D)。
若两侧余式 F−EX、F−DX 都与 H 互素，则它们彼此互素。
所有要求的有效性条件都能从这里恢复，因此无须另计重叠标记的次数。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical.Slice

noncomputable section

open UniqueFactorizationMonoid

/-- 存在满足有效性条件的共同起点。 -/
def usable (y v w u e h₁ h₂ : ℕ) (F : Poly) (q : Duo) :=
  ∃ X Y Z, monicAt e X ∧ q.Valid F X Y Z v u w h₁ h₂ y y

/-- 控制所有重合例外的固定多项式。 -/
def mask (F E D : Poly) := (E*D)*(F*(E-D))

/-- 对指定 X，两侧的余式同时与例外多项式互素。 -/
def clearAt (F E D X : Poly) :=
  IsCoprime (F-E*X) (mask F E D) ∧ IsCoprime (F-D*X) (mask F E D)

variable {y v w u e h₁ h₂ : ℕ} {F E D J M X Y Z : Poly} {q : Duo}

/-- 两个仿射余式的交叉乘积是固定目标，所以互素性可以逐项检查。 -/
theorem clearAt.separate (h : clearAt F E D X) : IsCoprime (F-E*X) (F-D*X) := by
  obtain ⟨a,b,hc⟩ := (IsCoprime.mul_right_iff.mp h.1).2
  refine ⟨a-b*D,b*E,?_⟩
  linear_combination hc

/-- 不同的两枚同次数素因子与彼此的差均互素。 -/
theorem outer_coprime (he : E ∈ outer v F) (hd : D ∈ outer v F) (hne : E ≠ D) :
    IsCoprime E D ∧ IsCoprime E (F*(E-D)) ∧ IsCoprime D (F*(E-D)) := by
  obtain ⟨hm,hi,_⟩ := mem_primes.mp (mem_filter.mp he).1
  obtain ⟨hn,hk,_⟩ := mem_primes.mp (mem_filter.mp hd).1
  have hu : IsCoprime E D := hi.coprime_iff_not_dvd.mpr fun h =>
    hne (eq_of_monic_of_associated hm hn (hi.associated_of_dvd hk h))
  refine ⟨hu,(mem_filter.mp he).2.mul_right ?_,(mem_filter.mp hd).2.mul_right ?_⟩
  · obtain ⟨a,b,h⟩ := hu
    exact ⟨a+b,-b,by linear_combination h⟩
  · obtain ⟨a,b,h⟩ := hu
    exact ⟨a+b,a,by linear_combination h⟩

/-- 余式互素时，由任意一组解恢复有效双行。 -/
theorem make_valid (hq : q ∈ rows y v w u F) (hv : y < v) (hne : q.E ≠ q.D)
    (ht : clearAt F q.E q.D X)
    (hy : monicAt h₁ Y) (hz : monicAt h₂ Z)
    (hl : q.E*X+q.J*Y=F) (hr : q.D*X+q.M*Z=F) :
    q.Valid F X Y Z v u w h₁ h₂ y y := by
  obtain ⟨he,hd,hj,hm⟩ := mem_rows.mp hq
  obtain ⟨hu,_,hdz⟩ := outer_coprime he hd hne
  have h₁ : F-q.E*X = q.J*Y := by linear_combination -hl
  have h₂ : F-q.D*X = q.M*Z := by linear_combination -hr
  have ht' := ht.separate
  rw [h₁,h₂] at ht'
  have hjm : IsCoprime q.J q.M := (IsCoprime.mul_right_iff.mp
    (IsCoprime.mul_left_iff.mp ht').1).1
  have hmy : IsCoprime Y q.M := (IsCoprime.mul_right_iff.mp
    (IsCoprime.mul_left_iff.mp ht').2).1
  obtain ⟨hl',hr'⟩ := ht
  rw [h₁,mask] at hl'
  rw [h₂,mask] at hr'
  obtain ⟨hj',hy'⟩ := IsCoprime.mul_left_iff.mp hl'
  have hm' := (IsCoprime.mul_left_iff.mp hr').1
  obtain ⟨hj'',hjF⟩ := IsCoprime.mul_right_iff.mp hj'
  obtain ⟨hje,hjd⟩ := IsCoprime.mul_right_iff.mp hj''
  have hye := (IsCoprime.mul_right_iff.mp (IsCoprime.mul_right_iff.mp hy').1).1
  have hmd := (IsCoprime.mul_right_iff.mp (IsCoprime.mul_right_iff.mp hm').1).2
  have hs : Squarefree q.J := (squarefree_iff_nodup_normalizedFactors
    (marks_monic hj).1.ne_zero).mpr (Pattern.Degree.mem_modelSet.mp
      (mem_filter.mp hj).1).2.2.2
  have hdp := (mem_filter.mp hd).1
  have hep := (mem_filter.mp he).1
  exact ⟨⟨hdp,hep,mem_monics.mpr (marks_monic hm),mem_monics.mpr (marks_monic hj),hne,
    (hu.symm.mul_right hmd.symm).mul_left (hje.mul_right hjm),hdz.mul_left hjF⟩,
    hl,hr,hy,hz,
    squarefree_mul_iff.mpr ⟨hjd.symm.isRelPrime,(mem_primes.mp hdp).2.1.squarefree,hs⟩,
    (Pick.prime_rough hdp hv).mul (marks_rough hj),
    (Pick.prime_rough hep hv).mul (marks_rough hm),
    (marks_rough hj).mul (marks_rough hm),(hye.mul_right hmy).symm⟩

/-- 非零的内积条目只可能来自可用行或异常坐标。 -/
theorem usable_of_factor (hq : q ∈ rows y v w u F) (hv : y < v) (hne : q.E ≠ q.D)
    (hx : X ∈ support y e) (ht : clearAt F q.E q.D X)
    (hg : factor y h₁ h₂ F q X ≠ 0) :
    usable y v w u e h₁ h₂ F q := by
  obtain ⟨Y,hy,hl,_⟩ := sign_witness (left_ne_zero_of_mul hg)
  obtain ⟨Z,hz,hr,_⟩ := sign_witness (right_ne_zero_of_mul hg)
  exact ⟨X,Y,Z,mem_monics.mp (mem_filter.mp hx).1,make_valid hq hv hne ht hy hz hl hr⟩

end
end OddGoldbach.Critical.Slice

end CriticalSliceMask

section CriticalSliceCharges

/-!
# 有效双行的总误差

三侧生存率的三次衰减与外部平均的四次衰减相乘。
将绝对误差保持为独立项，便于在最终次数区域求和时选取任意负幂。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical.Slice

noncomputable section

/-- 包含奇异乘积的统一主项系数。 -/
def price (y n : ℕ) (F : Poly) := (4004*Real.exp 9)*(singular n F)^2/(y:ℝ)^7

/-- 主项系数非负。 -/
theorem price_nonneg (y n : ℕ) (F : Poly) : 0 ≤ price y n F := by
  unfold price
  positivity

variable {v u w m e h₁ h₂ n y : ℕ} {F : Poly} {X Y Z : Duo → Poly} {S : Finset Duo}
    {η τ : ℝ}

/-- 对有效行的任意子集，三个局部生存率与四个外部因子的总费用。 -/
theorem mass_total (hy : 1 ≤ y) (hv : y < v) (hw : 0 < w) (hu : 0 < u) (hn : y ≤ n)
    (hs : S ⊆ rows y v w u F)
    (h : ∀ q ∈ S, q.Valid F (X q) (Y q) (Z q) v u w h₁ h₂ y y) :
    ∑ q ∈ S, triMass y (q.tests y (X q) (Y q) (Z q)) ≤
      (𝓺:ℝ)^(2*v+u+w)*price y n F := by
  let C := 4*(singular n F)^2 / (y:ℝ)^3
  have he (q) (hq : q ∈ S) :
      triMass y (q.tests y (X q) (Y q) (Z q)) ≤ C * correction y q := by
    rw [correction,ite_eq_right (h q hq).clean.distinct.symm]
    exact ((h q hq).tri_upper hy hn).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _))
      (duoExtra_nonneg _ _ _))
  refine (sum_le_sum he).trans ?_
  rw [← mul_sum]
  have hb := (sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => correction_nonneg y q)).trans
    (rows_extra F hy hv hw hu)
  exact (mul_le_mul_of_nonneg_left hb (by unfold C;positivity)).trans_eq
    (by unfold C price; ring)

/-- 把共同坐标上的内积换成零相位的双行消去，再使用生存率合计。 -/
theorem retained_total (g : Size v w u e h₁ h₂ m)
    (hy : 1 ≤ y) (hv : y < v) (hw : 0 < w) (hu : 0 < u) (hn : y ≤ n)
    (estimate : DuoEstimate v u w m h₁ h₂ y y η τ) (hη : 0 ≤ η) (F : Poly) :
    ∑ q ∈ (rows y v w u F).filter (usable y v w u e h₁ h₂ F), line y h₁ h₂ e F q ≤
      (𝓺:ℝ)^(m+2*v+u+w)*(price y n F * η + τ) := by
  let T := (rows y v w u F).filter (usable y v w u e h₁ h₂ F)
  have ht (q) (hq : q ∈ T) := (mem_filter.mp hq).2
  unfold usable at ht
  choose! X Y Z h using ht
  have hh (q) (hq : q ∈ T) := (h q hq).2
  have hb := estimate hh (fun _ => 0)
  rw [sum_congr rfl (fun q hq => (line_eq g (hh q hq) (h q hq).1).symm)] at hb
  have hw' := mass_total hy hv hw hu hn (filter_subset _ _) hh
  refine hb.trans ((add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw' (by positivity)) hη) le_rfl).trans_eq ?_)
  rw [show m+2*v+u+w=m+(2*v+u+w) by omega,pow_add]
  ring

end
end OddGoldbach.Critical.Slice

end CriticalSliceCharges

section CriticalSliceTail

/-!
# 异常项与绝对误差的吸收

在固定粗糙参数 Q 后，标记重数上界与主次数无关，
因而大素因子例外被线性指数完全吸收。
奇异乘积有正的绝对下界，所以主次数的十次负幂也可并入主误差。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical.Slice

noncomputable section

open Filter

/-- 所有标记次数对共同需要的异常点预算。 -/
def RareBudget (n y Q : ℕ) :=
  (𝓺:ℝ)*(1+8*(n:ℝ))*((2:ℝ)^Q)^2*(n:ℝ)^10 ≤ (𝓺:ℝ)^y

variable {n y e v Q B : ℕ}

/-- 主次数不超过粗糙截断的两倍 Q 倍。 -/
theorem coarse_bound (hq : 0 < Q) (hy : 1 ≤ n/Q) : n ≤ 2*Q*(n/Q) := by
  have hn := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self (n/Q))
  exact hn.le.trans ((Nat.mul_le_mul_right Q (show n/Q+1 ≤ 2*(n/Q) by omega)).trans_eq
    (by ring))

/-- 每个多项式的粗糙标记重数至多是二的 Q 次幂。 -/
theorem order_bound (hq : 0 < Q) (n : ℕ) : n/(n/Q+1) ≤ Q := by
  have hn := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self (n/Q))
  have ht := (Nat.div_lt_iff_lt_mul (Nat.succ_pos (n/Q))).mpr
    (hn.trans_eq (Nat.mul_comm _ _))
  exact ht.le

/-- 固定 Q 后有统一的异常坐标预算。 -/
theorem rare_eventually (hq : 0 < Q) :
    ∀ᶠ n : ℕ in atTop, RareBudget n (n/Q) Q := by
  filter_upwards [(div_to_top Q hq).eventually (exp_uniform (2*Q) ((𝓺*9)*(2^Q)^2) 11),
    (div_to_top Q hq).eventually (eventually_ge_atTop 1),eventually_ge_atTop 1]
    with n h hy hn
  have hh : ((𝓺*9)*(2^Q)^2)*n^11 ≤ 𝓺^(n/Q) := h n (coarse_bound hq hy)
  unfold RareBudget
  have hc : (1:ℝ)+8*n ≤ 9*n := by exact_mod_cast (show 1+8*n ≤ 9*n by omega)
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg 𝓺))
    (sq_nonneg ((2:ℝ)^Q))) (pow_nonneg (Nat.cast_nonneg n) 10)) ?_
  exact le_trans (le_of_eq (show ((𝓺:ℝ)*(9*(n:ℝ))*(2^Q)^2*n^10) =
    (((𝓺:ℝ)*9)*(2^Q)^2)*n^11 by ring)) (by exact_mod_cast hh)

/-- 将异常坐标的总费用归一到双行计数尺度。 -/
theorem RareBudget.pay (h : RareBudget n y Q) (hn : 1 ≤ n) (he : y ≤ e)
    (hl : 2*v+e ≤ n+v) :
    (1+8*(n:ℝ))*(𝓺:ℝ)^(2*v+e-y)*((2:ℝ)^Q)^2 ≤
      (𝓺:ℝ)^(n-1+v)*(1/(n:ℝ)^10) := by
  have h₁ : (𝓺:ℝ)^(2*v+e-y)*(𝓺:ℝ)^y ≤ (𝓺:ℝ)^(n-1+v)*(𝓺:ℝ) := by
    rw [← pow_add,← pow_succ]
    exact pow_le_pow_right₀ order_gt_one_real.le (by omega)
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have h₂ := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (𝓺:ℝ)^(2*v+e-y))
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 𝓺 by positivity)
  linarith only [h₂,h₁]

/-- 绝对负十次幂误差可以转为统一主项误差。 -/
theorem absorb_error (F : Poly) (hn : 1 ≤ n) (hy : 1 ≤ y) (hl : y ≤ n)
    (hq : 0 < Q) (hb : Q^B ≤ n) :
    1/(n:ℝ)^10 ≤ price y n F * (1/(Q:ℝ)^B) := by
  have h₁ : (y:ℝ)^7*Q^B ≤ n^10 := by
    have h := (Nat.mul_le_mul (Nat.pow_le_pow_left hl 7) hb).trans
      (show n^7*n ≤ n^10 by rw [← pow_succ];exact Nat.pow_le_pow_right hn (by decide))
    exact_mod_cast h
  have h₂ : (1:ℝ) ≤ (4004*Real.exp 9)*(singular n F)^2 := by
    have ht := pow_le_pow_left₀ (by norm_num) (singular_lower n F) 2
    exact le_trans (by norm_num : (1:ℝ) ≤ 4004*1*(1/4)^2)
      (mul_le_mul (mul_le_mul_of_nonneg_left (Real.one_le_exp (by norm_num)) (by norm_num))
        ht (by norm_num) (by positivity))
  rw [price,div_mul_div_comm,mul_one]
  exact (one_div_le_one_div_of_le (by positivity) h₁).trans
    (div_le_div_of_nonneg_right h₂ (by positivity))

end
end OddGoldbach.Critical.Slice

end CriticalSliceTail
