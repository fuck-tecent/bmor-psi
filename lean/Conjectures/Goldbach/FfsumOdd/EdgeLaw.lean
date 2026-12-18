import Conjectures.Goldbach.FfsumOdd.EdgeArcs
import Conjectures.Goldbach.FfsumOdd.PatternRows
import Conjectures.Goldbach.FfsumOdd.PatternMoments
import Conjectures.Goldbach.FfsumOdd.DirectionMean
import Conjectures.Goldbach.FfsumOdd.RoughTools

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternEdgeLaw in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternEdgePairSum

/-!
# 二重除子和与莫比乌斯反演

二重除子和在两个权之间对称，也可以按它们的乘积重组。
当一个权为莫比乌斯函数时，余因子的除子和把另一个权精确地提取出来。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical

noncomputable section

variable {A T P Q H : Poly} {U V : Poly → ℂ} {d b h k n r N L s t : ℕ}
  {C D : ℝ} {S : Finset Poly}

/-- 复数形式的莫比乌斯函数。 -/
def imu (A : Poly) : ℂ := μ A

/-- 复化不改变绝对值。 -/
theorem imu_norm (A : Poly) : ‖imu A‖ ≤ 1 := by simpa [imu] using mu_le A

/-- 在首一多项式上无权求和的复系数。 -/
def flat (_ : Poly) : ℂ := 1

/-- 两个带权因子的乘积整除给定多项式，余因子不带权。 -/
def pairSum (U V : Poly → ℂ) (A : Poly) :=
  ∑ P ∈ divs A, ∑ Q ∈ divs A, if P*Q ∣ A then U P * V Q else 0

/-- 交换两个带权因子。 -/
theorem pair_comm (A : Poly) (U V : Poly → ℂ) : pairSum U V A = pairSum V U A := by
  unfold pairSum
  rw [sum_comm]
  refine sum_congr rfl fun Q _ => sum_congr rfl fun P _ => ?_
  rw [mul_comm P,mul_comm (U P)]

/-- 先将第二因子和自由因子合并。 -/
theorem pair_right (hm : A.Monic) (U V : Poly → ℂ) :
    pairSum U V A = mix U (mix V flat) A := by
  unfold pairSum
  rw [mix]
  refine sum_congr rfl fun P hP => ?_
  obtain ⟨hp,hq,he⟩ := relation hm hP
  have hd : (divs A).filter (fun Q => P*Q ∣ A) = divs (A /ₘ P) := by
    ext Q
    rw [mem_filter,mem_divs hm,mem_divs hq]
    have equiv : P*Q ∣ A ↔ Q ∣ A /ₘ P :=
      (show P*Q ∣ A ↔ P*Q ∣ P*(A /ₘ P) by rw [he]).trans (mul_dvd_mul_iff_left hp.ne_zero)
    exact ⟨fun h => ⟨h.1.1,equiv.mp h.2⟩, fun h =>
      ⟨⟨h.1,(dvd_mul_left Q P).trans (equiv.mpr h.2)⟩,equiv.mpr h.2⟩⟩
  rw [← sum_filter,hd,mix,mul_sum]
  simp only [flat,mul_one]

/-- 也可以先将两个带权因子合并。 -/
theorem pair_left (hm : A.Monic) (U V : Poly → ℂ) :
    pairSum U V A = mix (mix U V) flat A := by
  have key (Z : Poly) (hZ : Z ∈ divs A) : mix U V Z * flat (A /ₘ Z) =
      ∑ P ∈ divs A, if P ∣ Z then U P * V (Z /ₘ P) else 0 := by
    obtain ⟨hz,hzA⟩ := (mem_divs hm).mp hZ
    rw [flat,mul_one,mix,← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext P
    rw [mem_filter,mem_divs hm,mem_divs hz]
    exact ⟨fun h => ⟨⟨h.1,h.2.trans hzA⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [pair_right hm,mix]
  conv_rhs =>
    rw [mix,sum_congr rfl key,sum_comm]
  refine sum_congr rfl fun P hP => ?_
  obtain ⟨hp,hq,he⟩ := relation hm hP
  rw [mix,mul_sum,← sum_filter]
  refine sum_bij (fun Q _ => P*Q) ?_ (fun _ _ _ _ h => mul_left_cancel₀ hp.ne_zero h) ?_ ?_
  · intro Q hQ
    obtain ⟨hh,hz⟩ := (mem_divs hq).mp hQ
    have hd : P*Q ∣ P*(A /ₘ P) := mul_dvd_mul_left P hz
    rw [he] at hd
    exact mem_filter.mpr ⟨(mem_divs hm).mpr ⟨hp.mul hh,hd⟩,dvd_mul_right _ _⟩
  · intro Z hZ
    obtain ⟨hZ,Q,rfl⟩ := mem_filter.mp hZ
    obtain ⟨hh,hz⟩ := (mem_divs hm).mp hZ
    refine ⟨Q,(mem_divs hq).mpr ⟨hp.of_mul_monic_left hh,?_⟩,rfl⟩
    exact (mul_dvd_mul_iff_left hp.ne_zero).mp (by rw [he]; exact hz)
  · intro Q _
    rw [flat,mul_one,mul_divByMonic_cancel_left _ hp]

/-- 二重和的一个权为莫比乌斯函数时，剩下恰为另一个权。 -/
theorem pair_invert (hm : A.Monic) (U : Poly → ℂ) : pairSum U imu A = U A := by
  rw [pair_right hm,mix]
  have step (P : Poly) (hP : P ∈ divs A) :
      U P * mix imu flat (A /ₘ P) = if P = A then U A else 0 := by
    obtain ⟨hp,hq,he⟩ := relation hm hP
    have hf : A /ₘ P = 1 ↔ P = A := by
      constructor
      · intro h
        rwa [h,mul_one] at he
      · intro h
        exact mul_left_cancel₀ hp.ne_zero (by rw [he,mul_one,h])
    have hsum := moebius_divisors hq (divs (A /ₘ P)) (fun _ => mem_divs hq)
    simp only [mix,flat,imu,mul_one,← Complex.ofReal_sum,hsum,hf]
    split
    · rename_i h
      simp [h]
    · simp
  rw [sum_congr rfl step,sum_ite_eq',ite_eq_left ((mem_divs hm).mpr ⟨hm,dvd_refl _⟩)]

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgePairSum

section PatternEdgeVaughan

/-!
# 三分点处的莫比乌斯分解

用次数的三分之一截断莫比乌斯函数。长长项保留一侧长变量，短短项先把
两个短变量相乘。这样后续只需处理两类双线性和，截断边界的整数舍入
完全由三倍次数的不等式决定。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical

noncomputable section

variable {A T P Q H : Poly} {U V : Poly → ℂ} {d b h k n r N L s t : ℕ}
  {C D : ℝ} {S : Finset Poly}

/-- 第一个三分点以内的短权。 -/
def brief (n : ℕ) (X : Poly) : ℂ := if 3*X.natDegree ≤ n then imu X else 0

/-- 第一个三分点以外的长权。 -/
def deep (n : ℕ) (X : Poly) : ℂ := if 3*X.natDegree ≤ n then 0 else imu X

/-- 截断后的短权绝对值不增。 -/
theorem brief_norm (n : ℕ) (X : Poly) : ‖brief n X‖ ≤ 1 := by
  unfold brief
  split
  · exact imu_norm _
  · simp

/-- 截断后的长权绝对值不增。 -/
theorem deep_norm (n : ℕ) (X : Poly) : ‖deep n X‖ ≤ 1 := by
  unfold deep
  split
  · simp
  · exact imu_norm _

/-- 两类权互补。 -/
theorem deep_iff (n : ℕ) (X : Poly) : deep n X = imu X - brief n X := by
  unfold brief deep
  split <;> simp

/-- 长长项减去短短项后，交叉项只需要一次普通反演。 -/
theorem pair_diff (n : ℕ) (A : Poly) :
    pairSum (deep n) (deep n) A - pairSum (brief n) (brief n) A =
      pairSum imu imu A - pairSum (brief n) imu A - pairSum imu (brief n) A := by
  unfold pairSum
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun P _ => sum_congr rfl fun Q _ => ?_
  split
  · rw [deep_iff,deep_iff]
    ring
  · ring

/-- 在正次数层上，短权在完整乘积上的取值必为零。 -/
theorem vaughan (ha : monicAt n A) (hn : 0 < n) :
    imu A = mix (deep n) (mix (deep n) flat) A - mix (mix (brief n) (brief n)) flat A := by
  obtain ⟨hm,he⟩ := ha
  rw [← pair_right hm,← pair_left hm,pair_diff,pair_comm A imu (brief n),
    pair_invert hm,pair_invert hm,brief,he,ite_eq_right (by omega),sub_zero,sub_zero]

/-- 至多为三分之一次数的乘积不可能含长因子。 -/
theorem deep_vanish (ha : monicAt b A) (hb : 3*b ≤ n) :
    mix (deep n) flat A = 0 := by
  obtain ⟨hm,he⟩ := ha
  refine sum_eq_zero fun P hp => ?_
  have hd := natDegree_le_of_dvd ((mem_divs hm).mp hp).2 hm.ne_zero
  rw [deep,ite_eq_left (by omega),zero_mul]

/-- 两个短因子合成的次数至多为三分之二。 -/
theorem brief_vanish (ha : monicAt b A) (hb : 2*n < 3*b) :
    mix (brief n) (brief n) A = 0 := by
  obtain ⟨hm,he⟩ := ha
  refine sum_eq_zero fun P hp => ?_
  obtain ⟨hp,hq,hr⟩ := relation hm hp
  have hd := natDegree_mul hp.ne_zero hq.ne_zero
  rw [hr] at hd
  unfold brief
  split
  · rw [ite_eq_right (by omega),mul_zero]
  · rw [zero_mul]

namespace Phase

variable (p : Phase T)

/-- 乘积卷积的频率总和等于按两因子次数分层的双线性和。 -/
theorem spectrum_mix (A : Poly) (h n : ℕ) (U V : Poly → ℂ) :
    p.spectrum A h n (mix U V) =
      ∑ d ∈ range (n+1), p.twin A h d (n-d) U V := by
  unfold spectrum twin
  rw [sum_comm (s:=range (n+1))]
  exact sum_congr rfl fun H _ => grade_mix U V (p.term A H) n

/-- 原始莫比乌斯和只剩两种有限双线性和。 -/
theorem spectrum_vaughan (A : Poly) (h : ℕ) (hn : 0 < n) :
    p.spectrum A h n imu =
      (∑ d ∈ range (n+1), p.twin A h d (n-d) (deep n) (mix (deep n) flat)) -
      ∑ d ∈ range (n+1), p.twin A h d (n-d) (mix (brief n) (brief n)) flat := by
  rw [← p.spectrum_mix,← p.spectrum_mix]
  unfold spectrum
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun H _ => sum_congr rfl fun Y hY => ?_
  rw [vaughan (mem_monics.mp hY) hn,sub_mul]

end Phase

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeVaughan

section PatternEdgeLayer

/-!
# 三分截断后逐层节省

两种合并的权都至多损失一个除子函数。在有支撑的次数层上，长长项
总能调用中间区间的估计。短短项合成一个变量后，由它的次数决定是调用
同一估计还是长因子完成。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical

noncomputable section

variable {A T P Q H : Poly} {U V : Poly → ℂ} {d b h k n r N L s t : ℕ}
  {C D : ℝ} {S : Finset Poly}

/-- 每次分层所消耗的统一上界。 -/
def expense (T : Poly) (L r n s : ℕ) : ℝ :=
  (𝓺:ℝ)^(1+T.natDegree) * ((L:ℝ)^4 * (𝓺:ℝ)^(r+n-s))

/-- 该上界总是非负。 -/
theorem expense_nonneg (T : Poly) (L r n s : ℕ) : 0 ≤ expense T L r n s := by
  unfold expense
  positivity

namespace Phase

variable {p : Phase T}

/-- 全零第一权的和为零。 -/
theorem zero_first (p : Phase T) (A : Poly) (h b : ℕ) (V : Poly → ℂ)
    (hU : ∀ X ∈ monics d, U X = 0) : p.twin A h d b U V = 0 := by
  refine sum_eq_zero fun H _ => sum_eq_zero fun X hX => sum_eq_zero fun Y _ => ?_
  rw [hU X hX,zero_mul,zero_mul]

/-- 在中间区间内任意一层，合并一侧的费用不超过 L。 -/
theorem mid_layer (m : Mission T S N L r n h s) (hp : p.Usable S)
    (hh : 0 < h) (hd : 3*d+2 ≥ n) (hk : 3*b+2 ≥ n) (he : d+b=n)
    (hU : ∀ X ∈ monics d, ‖U X‖ ≤ L) (hV : ∀ X ∈ monics b, ‖V X‖ ≤ 1) :
    (∑ A ∈ S, ‖p.twin A h d b U V‖) ≤ expense T L r n s := by
  refine (middle m.monic m.subset hp (by positivity) zero_le_one m.bound m.loss
    hh m.arc hd hk he hU hV).trans_eq ?_
  unfold expense
  ring

/-- 长长项的一层。若其中一端过短，则整层恰为零。 -/
theorem deep_layer (m : Mission T S N L r n h s) (hp : p.Usable S)
    (hh : 0 < h) (he : d+b=n) :
    (∑ A ∈ S, ‖p.twin A h d b (deep n) (mix (deep n) flat)‖) ≤ expense T L r n s := by
  have h₁ := m.arc.extent
  by_cases hd : 3*d ≤ n
  · have hz (X : Poly) (hx : X ∈ monics d) : deep n X = 0 := by
      rw [deep,(mem_monics.mp hx).2,ite_eq_left hd]
    simp only [zero_first p _ h b _ hz,norm_zero,sum_const_zero]
    exact expense_nonneg _ _ _ _ _
  simp only [p.twin_swap (h:=h) (d:=d) (b:=b) (U:=deep n) (V:=mix (deep n) flat)]
  by_cases hb : 3*b ≤ n
  · have hz (X : Poly) (hx : X ∈ monics b) : mix (deep n) flat X = 0 :=
      deep_vanish (mem_monics.mp hx) hb
    simp only [zero_first p _ h d _ hz,norm_zero,sum_const_zero]
    exact expense_nonneg _ _ _ _ _
  refine mid_layer m hp hh (by omega) (by omega) (by omega) ?_ (fun X _ => deep_norm n X)
  intro X hx
  obtain ⟨hm,hx⟩ := mem_monics.mp hx
  exact mix_bound hm (by omega) m.bound (deep_norm n) (by simp [flat])

/-- 有自由变量时，给定支撑上界即可统一处理中间区间和长变量区间。 -/
theorem free_layer (m : Mission T S N L r n h s) (hp : p.Usable S)
    (hh : 0 < h) (hd : 3*d ≤ 2*n) (he : d+b=n) (hU : ∀ X ∈ monics d, ‖U X‖ ≤ L) :
    (∑ A ∈ S, ‖p.twin A h d b U flat‖) ≤ expense T L r n s := by
  by_cases hu : 3*d ≤ n+2
  · refine (long m hp (Nat.cast_nonneg _) hu he hU).trans_eq ?_
    unfold expense
    ring
  exact mid_layer m hp hh (by omega) (by omega) he hU (by simp [flat])

/-- 短短项的一层。合并两个短变量后仍至多占总长度的三分之二。 -/
theorem brief_layer (m : Mission T S N L r n h s) (hp : p.Usable S)
    (hh : 0 < h) (he : d+b=n) :
    (∑ A ∈ S, ‖p.twin A h d b (mix (brief n) (brief n)) flat‖) ≤ expense T L r n s := by
  have h₁ := m.arc.extent
  by_cases hd : 2*n < 3*d
  · have hz (X : Poly) (hx : X ∈ monics d) : mix (brief n) (brief n) X = 0 :=
      brief_vanish (mem_monics.mp hx) hd
    simp only [zero_first p _ h b _ hz,norm_zero,sum_const_zero]
    exact expense_nonneg _ _ _ _ _
  refine free_layer m hp hh (by omega) he ?_
  intro X hx
  obtain ⟨hm,hx⟩ := mem_monics.mp hx
  exact mix_bound hm (by omega) m.bound (brief_norm n) (brief_norm n)

end Phase

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeLayer

section PatternEdgeSpectrum

/-!
# 莫比乌斯和与平权和的统一估计

为了以后使用非负筛权，允许每个模数选取独立实系数，取一加该系数
乘莫比乌斯函数。系数绝对值不超过一，故单独控制两种频谱后相加即可。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical

noncomputable section

variable {A T P Q H : Poly} {U V : Poly → ℂ} {d b h k n r N L s t : ℕ}
  {C D : ℝ} {S : Finset Poly}

/-- 支持逐行选取符号的非负权。 -/
def signedWeight (c : ℝ) (Y : Poly) : ℝ := 1 + c*μ Y

/-- 每个系数绝对值至多一时，权非负。 -/
theorem signedWeight_pos {c : ℝ} (hc : |c| ≤ 1) (Y : Poly) : 0 ≤ signedWeight c Y := by
  have ha : |c*μ Y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (mu_le _)
  unfold signedWeight
  linarith only [(abs_le.mp ha).1]

/-- 宽度为零的非零频率窗为空。 -/
theorem live_zero : live 0 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro H hH
  obtain ⟨hn,hv⟩ := mem_live.mp hH
  exact (Nat.not_lt_zero _) (short_degree hv hn)

namespace Phase

variable {p : Phase T}

/-- 单个首一次数零因子只能为一。 -/
theorem spectrum_flat (p : Phase T) (A : Poly) (h n : ℕ) :
    p.spectrum A h n flat = p.twin A h 0 n flat flat := by
  have he : monics 0 = {1} := by
    ext X
    rw [mem_monics,mem_singleton]
    exact ⟨fun hx => eq_one_of_monic_natDegree_zero hx.1 hx.2,
      by rintro rfl; exact ⟨monic_one,natDegree_one⟩⟩
  simp only [spectrum,twin,he,sum_singleton,flat,one_mul]

/-- 平权频谱只需一次长变量估计。 -/
theorem flat_bound (m : Mission T S N L r n h s) (hp : p.Usable S) (hh : 0 < h) :
    (∑ A ∈ S, ‖p.spectrum A h n flat‖) ≤ expense T L r n s := by
  simp only [spectrum_flat]
  refine free_layer m hp hh (by omega) (by omega) ?_
  intro X _
  have h₁ := m.loss
  rw [flat,norm_one]
  exact_mod_cast (show 1 ≤ L by omega)

/-- 莫比乌斯加权频谱由两组三分分层估计控制。 -/
theorem imu_bound (m : Mission T S N L r n h s) (hp : p.Usable S) (hh : 0 < h) :
    (∑ A ∈ S, ‖p.spectrum A h n imu‖) ≤ 2*((n:ℝ)+1) * expense T L r n s := by
  have hn : 0 < n := by have := m.arc.long; omega
  simp only [p.spectrum_vaughan _ h hn]
  refine (sum_le_sum fun A _ => (norm_sub_le _ _).trans
    (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))).trans ?_
  rw [sum_add_distrib,sum_comm,sum_comm (f:=fun A d =>
    ‖p.twin A h d (n-d) (mix (brief n) (brief n)) flat‖)]
  have hd (d : ℕ) (hd : d ∈ range (n+1)) : d+(n-d)=n :=
    Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hd))
  refine (add_le_add (sum_le_sum fun d h => deep_layer m hp hh (hd d h))
    (sum_le_sum fun d h => brief_layer m hp hh (hd d h))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
  ring

/-- 任意一组行符号下的非零频谱总质量。 -/
theorem spectrum_bound (m : Mission T S N L r n h s) (hp : p.Usable S)
    (c : Poly → ℝ) (hc : ∀ A ∈ S, |c A| ≤ 1) :
    (∑ A ∈ S, ‖p.spectrum A h n (fun Y => signedWeight (c A) Y)‖) ≤
      (2*(n:ℝ)+3) * expense T L r n s := by
  rcases Nat.eq_zero_or_pos h with rfl|hh
  · simp only [spectrum,live_zero,sum_empty,norm_zero,sum_const_zero]
    exact mul_nonneg (by positivity) (expense_nonneg _ _ _ _ _)
  have he (A : Poly) :
      p.spectrum A h n (fun Y => signedWeight (c A) Y) =
        p.spectrum A h n flat + (c A:ℂ)*p.spectrum A h n imu := by
    simp only [spectrum,signedWeight,flat,imu,Complex.ofReal_add,Complex.ofReal_one,
      Complex.ofReal_mul,add_mul,sum_add_distrib,mul_sum,mul_assoc]
  refine le_trans (b:=∑ A ∈ S, (‖p.spectrum A h n flat‖+‖p.spectrum A h n imu‖))
    (sum_le_sum fun A hA => ?_) ?_
  · rw [he]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc A hA)
  · rw [sum_add_distrib]
    refine (add_le_add (flat_bound m hp hh) (imu_bound m hp hh)).trans_eq ?_
    ring

end Phase

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeSpectrum

section PatternEdgeApi

/-!
# 边缘带的固定次数接口

在 E X + J Y = F 中，E、J 的次数分别为 v、u，X、Y 的次数分别为 e、h。
该行先对 J 和 Y 求和，只留下 Y 的符号。X 取绝对值后再在首一、粗糙、
无平方且与 F 互素的模数上汇总。
-/

open Finset Polynomial Filter
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

noncomputable section

/-- 固定 X 的三元分解行。商的次数和首一条件包括短端点的首位限制。 -/
def factorRow (F X : Poly) (y u v h : ℕ) : ℝ :=
  ∑ J ∈ monics u, ∑ Y ∈ monics h,
    if X ∣ F-J*Y ∧ monicAt v ((F-J*Y) /ₘ X) ∧ rough y (J*Y) ∧ rough y (F-J*Y)
    then μ Y else 0

/-- 边缘带所需的实测行估计。允许次数差一产生的有界舍入误差。 -/
def EdgeEstimate (K : ℕ) : Prop :=
  ∀ᶠ A : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ F : Poly, monicAt n F →
    ∀ u v e h : ℕ, ((v+e=n ∧ u+h=n-1) ∨ (v+e=n-1 ∧ u+h=n)) →
    (u:ℝ) ≤ v+1 → (6+Degree.margin)*n ≤ 8*(v:ℝ)+5*(u:ℝ)+13 →
    (v:ℝ) ≤ 501/1000*n → ((v:ℝ) ≤ 1/2*n ∨ 45/100*n ≤ (u:ℝ)+1) →
    ∀ B : Finset Poly,
      (∀ X ∈ B, monicAt e X ∧ rough (n/A) X ∧ Squarefree X ∧ IsCoprime X F) →
      (∑ X ∈ B, |factorRow F X (n/A) u v h|) ≤
        (𝓺:ℝ)^(n-1)*singular n F / (n:ℝ)^4 / (A:ℝ)^K

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeApi

section PatternEdgeTop

/-!
# 次数配对与首位条件

当 JY 为短端时，F−JY 的次数和首一性自动成立。当它为长端时，
要求 F−JY 首一且次数低一，等同于 JY 与 F−X^(n−1) 的次高位相同。
这两个情形分别使用零位及一位高部标签。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical FqMonicThree.Jet

noncomputable section

variable {A T P Q H J Y F W : Poly} {d b h k n u v r i j N L s t : ℕ}
  {C D : ℝ} {S : Finset Poly}

/-- 两端中恰有一端次数为 n。指标 i 记录 JY 是否为长端。 -/
def Side (n u v r d i : ℕ) : Prop :=
  (i=0 ∧ v+r=n ∧ u+d=n-1) ∨ (i=1 ∧ v+r=n-1 ∧ u+d=n)

/-- 实际的行限制。 -/
def fits (F A : Poly) (v : ℕ) (J Y : Poly) : Prop :=
  A ∣ F-J*Y ∧ monicAt v ((F-J*Y) /ₘ A)

/-- 两个首一乘积的次数相加。 -/
theorem at_mul (hp : monicAt u P) (hq : monicAt d Q) : monicAt (u+d) (P*Q) :=
  ⟨hp.1.mul hq.1,by rw [natDegree_mul hp.1.ne_zero hq.1.ne_zero,hp.2,hq.2]⟩

/-- 给定除法整除时，商的次数条件等同于被除式的次数条件。 -/
theorem fits_iff (ha : monicAt r A) :
    fits F A v J Y ↔ A ∣ F-J*Y ∧ monicAt (v+r) (F-J*Y) := by
  rw [fits]
  refine and_congr_right fun h => ?_
  obtain ⟨Z,hz⟩ := h
  rw [hz,mul_divByMonic_cancel_left _ ha.1,add_comm v r]
  refine ⟨at_mul ha, fun h => ?_⟩
  obtain ⟨hh,he⟩ := h
  have hm := ha.1.of_mul_monic_left hh
  rw [natDegree_mul ha.1.ne_zero hm.ne_zero,ha.2] at he
  exact ⟨hm,Nat.add_left_cancel he⟩

/-- 目标高位的模板多项式。 -/
def topTarget (F : Poly) (n i : ℕ) : Poly :=
  if i=0 then X^(n-1) else F-X^(n-1)

/-- 先决定乘积的高位，不必拆开 J 和 Y。 -/
theorem top_product (hf : monicAt n F) (hn : 0 < n) (he : Side n u v r d i)
    (hw : monicAt (u+d) W) :
    monicAt (v+r) (F-W) ↔ high i W = high i (topTarget F n i) := by
  have hx : monicAt (n-1) ((X:Poly)^(n-1)) := ⟨monic_X_pow _,natDegree_X_pow _⟩
  have hl : (↑(n-1:ℕ) : WithBot ℕ) < n := by exact_mod_cast (show n-1 < n by omega)
  rcases he with ⟨rfl,hv,hu⟩|⟨rfl,hv,hu⟩
  · rw [hv,topTarget,ite_eq_left rfl,high_eq hw (hu.symm ▸ hx) (Nat.zero_le _),
      Nat.sub_zero,mem_vectors]
    rw [hu] at hw ⊢
    refine iff_of_true ?_ (diff_degree hw hx)
    rw [sub_eq_add_neg]
    exact monicAt_add hf (by rw [degree_neg,monicAt_degree hw]; exact hl)
  · rw [hu] at hw
    have hy : monicAt n (F-X^(n-1)) := by
      rw [sub_eq_add_neg]
      exact monicAt_add hf (by rw [degree_neg,monicAt_degree hx]; exact hl)
    rw [hv,topTarget,ite_eq_right one_ne_zero,high_eq hw hy hn,mem_vectors,
      show W-(F-X^(n-1)) = -((F-W)-X^(n-1)) by abel,degree_neg]
    refine ⟨fun h => diff_degree h hx,fun h => ?_⟩
    have hp := monicAt_add hx h
    rwa [show (X:Poly)^(n-1)+((F-W)-X^(n-1))=F-W by abel] at hp

/-- 固定 Y 时所需的 J 的标签。 -/
def topLabel (F : Poly) (n i : ℕ) (Y : Poly) : unitsAt (𝓚) i :=
  high i (topTarget F n i) * (high i Y)⁻¹

/-- 次数和整除条件分成一个低位同余和至多一个高位标签。 -/
theorem fits_top (hf : monicAt n F) (hn : 0 < n) (he : Side n u v r d i)
    (ha : monicAt r A) (hj : monicAt u J) (hy : monicAt d Y) :
    fits F A v J Y ↔ A ∣ F-J*Y ∧ high i J = topLabel F n i Y := by
  rw [fits_iff ha,top_product hf hn he (at_mul hj hy),high_mul i hj.1 hy.1,
    topLabel,eq_mul_inv_iff_mul_eq]

/-- 一位联合标签已经决定两种情形的目标高位。 -/
theorem topLabel_eq (hi : i ≤ 1) (hd : 1 ≤ d) (hy : monicAt d Y) (hw : monicAt d W)
    (he : digits T 1 Y = digits T 1 W) : topLabel F n i Y = topLabel F n i W := by
  have hh := (high_eq hy hw hd).mp (congrArg Prod.snd he)
  have hi' : high i Y = high i W := (high_eq hy hw (by omega)).mpr
    (mem_vectors.mpr ((mem_vectors.mp hh).trans_le (by exact_mod_cast
      (show d-1 ≤ d-i by omega))))
  rw [topLabel,topLabel,hi']

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeTop

section PatternEdgeScheme

/-!
# 固定乘积余类的频谱

一次局部测试可以按 JY 在小模数 T 上的单位余类 z 分类。
给定 Y 后，J 在 T 上的余类为 z/Y，并且它的首位已知。
只剩下模 A 下的整除约束，化为对一个仿射窗口的单个余类计数。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical FqMonicThree.Jet

noncomputable section

variable {A T P Q H J Y F W : Poly} {d b h k n u v r i j N L s t : ℕ}
  {C D : ℝ} {S : Finset Poly}

/-- 行的算术、次数和双线性完成假设。 -/
structure Scheme (F T : Poly) (S : Finset Poly) (N L n u v r d i s : ℕ) : Prop where
  full : monicAt n F
  pos : 0 < n
  side : Side n u v r d i
  ready : Mission T S N L r d (r-(u-i-T.natDegree)) s
  unit : ∀ A ∈ S, IsCoprime A F
  boxJ : i+T.natDegree ≤ u
  boxY : 1+T.natDegree ≤ d

/-- 模 A 意义下需要命中的值。 -/
def hit (F A T J Y : Poly) : AdjoinRoot A :=
  Ring.inverse (AdjoinRoot.mk A T) *
    (AdjoinRoot.mk A F * Ring.inverse (AdjoinRoot.mk A Y) - AdjoinRoot.mk A J)

/-- 把整除条件化成一个余类方程。 -/
theorem hit_iff (ht : IsCoprime T A) (hy : IsUnit (AdjoinRoot.mk A Y)) :
    A ∣ F-(J+T*W)*Y ↔ AdjoinRoot.mk A W = hit F A T J Y := by
  have hu := residue_isUnit _ _ _ ht
  rw [← AdjoinRoot.mk_eq_mk,map_mul,map_add,map_mul,hit,eq_comm (a:=AdjoinRoot.mk A W),
    Ring.inverse_mul_eq_iff_eq_mul _ _ _ hu,sub_eq_iff_eq_add',eq_comm (a:=_ * Ring.inverse _),
    Ring.eq_mul_inverse_iff_mul_eq _ _ _ hy,eq_comm]

/-- 整除和乘积单位余类一起迫使 Y 在两个模数下均为单位。 -/
theorem two_units {z : AdjoinRoot T} (hf : IsCoprime A F) (hz : IsUnit z)
    (hd : A ∣ F-J*Y) (he : AdjoinRoot.mk T (J*Y) = z) :
    IsUnit (AdjoinRoot.mk A Y) ∧ IsUnit (AdjoinRoot.mk T Y) := by
  have h₁ := residue_isUnit _ _ _ hf.symm
  rw [AdjoinRoot.mk_eq_mk.mpr hd,map_mul,IsUnit.mul_iff] at h₁
  rw [← he,map_mul,IsUnit.mul_iff] at hz
  exact ⟨h₁.2,hz.2⟩

namespace Scheme

variable (m : Scheme F T S N L n u v r d i s)

/-- 高位和低位限制合并为一个标签。 -/
def target (z : AdjoinRoot T) (q : BoxData T 1) : BoxData T i :=
  (z * Ring.inverse q.1, topLabel F n i (anchor m.ready.monic m.boxY q))

/-- 目标标签的小盒中心。 -/
def origin (z : AdjoinRoot T) (q : BoxData T 1) : Poly :=
  anchor m.ready.monic m.boxJ (m.target z q)

/-- 乘积标签给出的行限制可以直接读成盒子条件。 -/
theorem boxed {z : AdjoinRoot T} (hA : A ∈ S) (hy : monicAt d Y)
    (ht : IsUnit (AdjoinRoot.mk T Y)) (hj : monicAt u J) :
    fits F A v J Y ∧ AdjoinRoot.mk T (J*Y) = z ↔
      J ∈ box u (m.target z (digits T 1 Y)) ∧ A ∣ F-J*Y := by
  obtain ⟨hw,he⟩ := anchor_spec m.ready.monic m.boxY (digits T 1 Y)
  have hi : i ≤ 1 := by rcases m.side with h|h <;> omega
  have hh := topLabel_eq (F:=F) (n:=n) hi (by have := m.boxY; omega) hw hy he
  rw [fits_top m.full m.pos m.side (m.ready.proper A hA).1 hj hy,
    mem_box,and_iff_right hj,target,hh,map_mul]
  simp only [digits,Prod.mk.injEq,Ring.eq_mul_inverse_iff_mul_eq _ _ _ ht]
  tauto

/-- 供非零频率估计的相位。非单位的 Y 在辅助模数下权重为零。 -/
def phase (z : AdjoinRoot T) : Phase T where
  base A := Ring.inverse (AdjoinRoot.mk A T) * AdjoinRoot.mk A F
  weight A H q := if IsUnit q.1 then
      charAt A ((-(Ring.inverse (AdjoinRoot.mk A T) * AdjoinRoot.mk A (m.origin z q))) *
        AdjoinRoot.mk A H)
    else 0

/-- 所有选中的模数上，相位的主系数可逆，盒子系数的模不超过一。 -/
theorem usable (z : AdjoinRoot T) : (m.phase z).Usable S := by
  constructor
  · intro A hA
    exact (residue_isUnit _ _ _ (m.ready.proper A hA).2.2).ringInverse.mul
      (residue_isUnit _ _ _ (m.unit A hA).symm)
  · intro A hA H q
    let _ := residues (m.ready.proper A hA).1.1
    simp only [phase]
    split
    · exact le_of_eq (AddChar.norm_apply _ _)
    · simp

end Scheme

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeScheme

section PatternEdgeResidue

/-!
# 单个乘积余类的精确计数

从满足乘积余类的 J 中选出整除条件成立的那些。窗口的 Fourier 展开
同时处理长短两种长度。零频率只检查 Y 的可逆性，所有非零频率
恰为之前估计的盒子相位。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical FqMonicThree.Jet

noncomputable section

variable {A T P Q H J Y F W : Poly} {d b h k n u v r i j N L s t : ℕ}
  {C D : ℝ} {S : Finset Poly}

/-- 固定 Y 和 JY 的剩余类时允许的 J 的数目。 -/
def matchesAt (F A : Poly) (u v : ℕ) (z : AdjoinRoot T) (Y : Poly) : ℕ :=
  ((monics u).filter fun J => fits F A v J Y ∧ AdjoinRoot.mk T (J*Y) = z).card

/-- Y 同时可逆的条件。 -/
theorem unit_both : IsCoprime (A*T) Y ↔
    IsUnit (AdjoinRoot.mk A Y) ∧ IsUnit (AdjoinRoot.mk T Y) := by
  rw [IsCoprime.mul_left_iff,GoldbachDesk.Hayes.coprimeIffResidueUnit,
    GoldbachDesk.Hayes.coprimeIffResidueUnit]

/-- 统一长短窗口的分母，显式分离常数项。 -/
theorem normalized_fiber (hm : A.Monic) (j : ℕ) (z : AdjoinRoot A) :
    (((vectors j).filter (fun x => AdjoinRoot.mk A x = z)).card : ℂ) * (𝓺:ℂ)^A.natDegree =
      (𝓺:ℂ)^j * (1 + ∑ H ∈ live (A.natDegree-j), standard hm (z * AdjoinRoot.mk A H)) := by
  have hz : (0:Poly) ∈ vectors (A.natDegree-j) :=
    mem_vectors.mpr (by rw [degree_zero]; exact WithBot.bot_lt_coe _)
  have he := fiber_fourier hm j z
  rw [← add_sum_erase _ _ hz,map_zero,mul_zero,AddChar.map_zero_eq_one] at he
  have h := congrArg (fun w : ℂ => w*(𝓺:ℂ)^(min j A.natDegree)) he
  rw [mul_assoc,← pow_add,show A.natDegree-j+min j A.natDegree=A.natDegree by omega,
    mul_right_comm ((𝓺:ℂ)^(j-A.natDegree)),← pow_add,
    show j-A.natDegree+min j A.natDegree=j by omega] at h
  exact h

namespace Scheme

variable (m : Scheme F T S N L n u v r d i s)

/-- 可逆时，计数等于某个余类在一整块仿射窗口中的原像数。 -/
theorem matchesAt_unit (z : AdjoinRoot T) (hA : A ∈ S) (hy : monicAt d Y)
    (ha : IsUnit (AdjoinRoot.mk A Y)) (ht : IsUnit (AdjoinRoot.mk T Y)) :
    matchesAt F A u v z Y = ((vectors (u-i-T.natDegree)).filter fun W =>
      AdjoinRoot.mk A W = hit F A T (m.origin z (digits T 1 Y)) Y).card := by
  have e : ((monics u).filter fun J => fits F A v J Y ∧ AdjoinRoot.mk T (J*Y) = z) =
      (box u (m.target z (digits T 1 Y))).filter fun J => A ∣ F-J*Y := by
    ext J
    rw [mem_filter,mem_filter,mem_monics]
    exact ⟨fun h => (m.boxed hA hy ht h.1).mp h.2,fun h =>
      ⟨(mem_box.mp h.1).1,(m.boxed hA hy ht (mem_box.mp h.1).1).mpr h⟩⟩
  apply Nat.cast_injective (R:=ℝ)
  rw [matchesAt,e,← sum_boole,box_sum m.ready.monic m.boxJ,← sum_boole]
  refine sum_congr rfl fun W _ => ?_
  rw [hit_iff (m.ready.proper A hA).2.2 ha]
  rfl

/-- 将固定项平移后的特征值分离为小盒系数与倒数特征值。 -/
theorem term_eq (z : AdjoinRoot T) (hA : A ∈ S) (ha : IsUnit (AdjoinRoot.mk A Y))
    (ht : IsUnit (AdjoinRoot.mk T Y)) (H : Poly) :
    (m.phase z).term A H Y =
      standard (m.ready.proper A hA).1.1
        (hit F A T (m.origin z (digits T 1 Y)) Y * AdjoinRoot.mk A H) := by
  simp only [Phase.term,Phase.inverse,phase,wave,ite_eq_left ha,show (digits T 1 Y).1 =
    AdjoinRoot.mk T Y from rfl,ite_eq_left ht,AddChar.mulShift_apply,← AddChar.map_add_eq_mul,
    charAt,dite_eq_left (m.ready.proper A hA).1.1,hit]
  congr 1
  ring

/-- 包括不可逆时的零贡献在内，得到完整频率分解。 -/
theorem matchesAt_fourier {z : AdjoinRoot T} (hz : IsUnit z) (hA : A ∈ S)
    (hy : monicAt d Y) :
    (matchesAt F A u v z Y : ℂ) * (𝓺:ℂ)^r =
      (𝓺:ℂ)^(u-i-T.natDegree) * ((if IsCoprime (A*T) Y then (1:ℂ) else 0) +
        ∑ H ∈ live (r-(u-i-T.natDegree)), (m.phase z).term A H Y) := by
  by_cases hu : IsCoprime (A*T) Y
  · obtain ⟨ha,ht⟩ := unit_both.mp hu
    obtain ⟨hm,hd⟩ := (m.ready.proper A hA).1
    rw [ite_eq_left hu,m.matchesAt_unit z hA hy ha ht]
    simp only [m.term_eq z hA ha ht]
    simpa only [hd] using normalized_fiber hm (u-i-T.natDegree)
      (hit F A T (m.origin z (digits T 1 Y)) Y)
  have hzero : matchesAt F A u v z Y = 0 := by
    rw [matchesAt,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro J hJ
    obtain ⟨_,hh,he⟩ := mem_filter.mp hJ
    exact hu (unit_both.mpr (two_units (m.unit A hA) hz hh.1 he))
  have hz' (H : Poly) : (m.phase z).term A H Y = 0 := by
    rw [Phase.term,Phase.inverse,wave]
    by_cases ha : IsUnit (AdjoinRoot.mk A Y)
    · have ht : ¬IsUnit (digits T 1 Y).1 := fun h => hu (unit_both.mpr ⟨ha,h⟩)
      simp only [phase,ite_eq_right ht,zero_mul]
    · rw [ite_eq_right ha,mul_zero]
  simp only [hzero,Nat.cast_zero,zero_mul,ite_eq_right hu,hz',sum_const_zero,add_zero,mul_zero]

end Scheme

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeResidue

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternEdgeLaw in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternEdgeExclusion

/-!
# 常数项中逐个排除素因子

只需处理一次固定次数的首一多项式求和。排除额外的素因子 P 后，
被删去部分写作 P 乘自由余因子，带符号情形中该余因子还须与 P 互素。
这个额外条件由莫比乌斯函数本身的无平方支撑产生。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical FqMonicThree.Jet

noncomputable section

variable {A T P Q H J Y F W : Poly} {d b h k n u v r i j N L s t : ℕ}
  {C D : ℝ} {S : Finset Poly}

/-- 固定次数的互素限制和。 -/
def restricted (A : Poly) (d : ℕ) (w : Poly → ℝ) : ℝ :=
  ∑ Y ∈ monics d, if IsCoprime A Y then w Y else 0

/-- 首一素因子乘上首一多项式的莫比乌斯函数。 -/
theorem mu_prime_mul (hp : P.Monic) (hi : Irreducible P) (hy : Y.Monic) :
    μ (P*Y) = if IsCoprime P Y then -μ Y else 0 := by
  have he : P ∈ normalizedFactors Y ↔ P ∣ Y := by
    rw [Degree.normalized_mem hy,and_iff_right hp,and_iff_right hi]
  simp only [μ,normalizedFactors_mul hp.ne_zero hy.ne_zero,normalizedFactors_irreducible hi,
    hp.normalize_eq_self,Multiset.singleton_add,Multiset.nodup_cons,he,Multiset.card_cons,
    hi.coprime_iff_not_dvd]
  by_cases hd : P ∣ Y
  · simp [hd]
  · simp only [hd,not_false_eq_true,true_and,ite_true,pow_succ]
    split <;> ring

/-- 逐个删去一个素数倍数时的精确递推。 -/
theorem restrict_insert (hp : P.Monic) (hi : Irreducible P) (hc : IsCoprime P A)
    (d : ℕ) (w : Poly → ℝ) :
    restricted (P*A) d w = restricted A d w -
      if P.natDegree ≤ d then restricted A (d-P.natDegree) (fun Y => w (P*Y)) else 0 := by
  let f (Y : Poly) := if IsCoprime A Y then w Y else 0
  have hs : restricted (P*A) d w = restricted A d w -
      ∑ Y ∈ (monics d).filter (fun Y => P ∣ Y), f Y := by
    rw [restricted,restricted,sum_filter,← sum_sub_distrib]
    refine sum_congr rfl fun Y _ => ?_
    rw [IsCoprime.mul_left_iff,hi.coprime_iff_not_dvd]
    by_cases h : P ∣ Y <;> simp [h,f]
  rw [hs]
  split
  · rename_i hd
    rw [multiples ⟨hp,rfl⟩ hd]
    simp only [f,IsCoprime.mul_right_iff,and_iff_right hc.symm,restricted]
  · rename_i hd
    have he : (monics d).filter (fun Y => P ∣ Y) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro Y hy
      obtain ⟨hy,hh⟩ := mem_filter.mp hy
      exact hd ((natDegree_le_of_dvd hh (mem_monics.mp hy).1.ne_zero).trans (mem_monics.mp hy).2.le)
    rw [he,sum_empty]

/-- 带符号递推的余因子项具有同一个模数，次数严格更小。 -/
theorem restrict_mu (hp : P.Monic) (hi : Irreducible P) (hc : IsCoprime P A)
    (d : ℕ) :
    restricted (P*A) d μ = restricted A d μ +
      if P.natDegree ≤ d then restricted (P*A) (d-P.natDegree) μ else 0 := by
  rw [restrict_insert hp hi hc]
  split
  · rw [sub_eq_add_neg]
    congr 1
    rw [restricted,restricted,← sum_neg_distrib]
    refine sum_congr rfl fun Y hy => ?_
    rw [mu_prime_mul hp hi (mem_monics.mp hy).1,IsCoprime.mul_left_iff]
    by_cases h : IsCoprime P Y <;> by_cases hy : IsCoprime A Y <;> simp [h,hy]
  · simp

/-- 无局部条件的完整莫比乌斯和在次数至少二时为零。 -/
theorem mu_full_zero (hd : 2 ≤ d) : (∑ Y ∈ monics d, μ Y) = 0 := by
  have hr (Y : Poly) : rough 0 Y := by
    intro P hp _
    obtain ⟨hm,hi,he⟩ := mem_primeSet.mp hp
    exact he.not_gt (prime_deg_pos hm hi)
  have hs (j : ℕ) (hj : 0 < j) : Degree.S 0 j = 0 := by
    have he : (monics j).filter (Degree.smooth 0) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro Y hy
      obtain ⟨hy,hg⟩ := mem_filter.mp hy
      exact hj.ne' ((mem_monics.mp hy).2.symm.trans (Degree.rough_smooth_degree (hr Y) hg))
    simp [Degree.S,Degree.density,he]
  have he := Degree.signed_succ 0 (d-1)
  rw [Nat.sub_add_cancel (by omega),hs d (by omega),hs (d-1) (by omega),sub_zero,
    Degree.signedR,filter_true_of_mem (fun Y _ => hr Y)] at he
  exact (div_eq_zero_iff.mp he).resolve_right (by positivity)

/-- 初始莫比乌斯和的统一大小，低次数的两个例外只损失常数。 -/
theorem mu_full (d : ℕ) : |restricted 1 d μ| ≤ (𝓺:ℝ) * 2^d := by
  simp only [restricted,isCoprime_one_left,ite_true]
  by_cases hd : 2 ≤ d
  · rw [mu_full_zero hd,abs_zero]
    positivity
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun Y _ => mu_le Y).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one,card_monics,Nat.cast_pow]
  interval_cases d <;> norm_num <;> have := order_ge <;> have := order_ge_real <;> linarith

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeExclusion

section PatternEdgeRows

/-!
# 将频率展开汇总到一行

先对 Y 乘以行权，再交换 Y 与非零频率。零频率在不同的可逆乘积
余类之间完全相同，非零频率对固定模数保留复数形式，取绝对值后才
对模数求和。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical FqMonicThree.Jet

noncomputable section

variable {A T P Q H J Y F W : Poly} {d b h k n u v r i j N L s t : ℕ}
  {C D : ℝ} {S : Finset Poly}

/-- 固定一个乘积余类时的实数加权计数。 -/
def pointMass (F A : Poly) (u v d : ℕ) (z : AdjoinRoot T) (c : ℝ) : ℝ :=
  ∑ Y ∈ monics d, signedWeight c Y * matchesAt F A u v z Y

/-- 固定小模数时，所有允许的乘积余类共用相同常数项。 -/
def pointMain (A T : Poly) (u i r d : ℕ) (c : ℝ) : ℝ :=
  (𝓺:ℝ)^(u-i-T.natDegree) / (𝓺:ℝ)^r * restricted (A*T) d (signedWeight c)

namespace Scheme

variable (m : Scheme F T S N L n u v r d i s)

/-- 一行的偏差恰为非零频谱乘以自由变量与模数的规范化因子。 -/
theorem point_error {z : AdjoinRoot T} (hz : IsUnit z) (hA : A ∈ S) (c : ℝ) :
    ((pointMass F A u v d z c - pointMain A T u i r d c : ℝ) : ℂ) =
      ((𝓺:ℂ)^(u-i-T.natDegree) / (𝓺:ℂ)^r) *
        (m.phase z).spectrum A (r-(u-i-T.natDegree)) d (fun Y => signedWeight c Y) := by
  let j := u-i-T.natDegree
  have he (Y : Poly) (hY : Y ∈ monics d) :
      (signedWeight c Y:ℂ) * matchesAt F A u v z Y = (𝓺:ℂ)^j / (𝓺:ℂ)^r *
       (((if IsCoprime (A*T) Y then signedWeight c Y else 0 : ℝ) : ℂ) +
        ∑ H ∈ live (r-j), (signedWeight c Y:ℂ) * (m.phase z).term A H Y) := by
    rw [div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ (by exact_mod_cast order_pos.ne' : (𝓺:ℂ) ≠ 0)),mul_assoc,
      m.matchesAt_fourier hz hA (mem_monics.mp hY),← mul_sum,mul_left_comm]
    unfold j
    split <;> simp [mul_add]
  rw [Complex.ofReal_sub,sub_eq_iff_eq_add,pointMass,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [sum_congr rfl he,← mul_sum,sum_add_distrib,sum_comm (s:=monics d) (t:=live (r-j)),
    mul_add,add_comm]
  simp only [pointMain,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
    restricted,Complex.ofReal_sum,Phase.spectrum,j]

include m in
/-- 固定单位余类时，在全部模数上累加每行的绝对偏差。 -/
theorem point_total {z : AdjoinRoot T} (hz : IsUnit z) (c : Poly → ℝ)
    (hc : ∀ A ∈ S, |c A| ≤ 1) :
    (∑ A ∈ S, |pointMass F A u v d z (c A) - pointMain A T u i r d (c A)|) ≤
      (𝓺:ℝ)^(u-i-T.natDegree) / (𝓺:ℝ)^r * ((2*(d:ℝ)+3) * expense T L r d s) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Phase.spectrum_bound m.ready (m.usable z) c hc) (by positivity))
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun A hA => ?_)
  rw [← Real.norm_eq_abs,← Complex.norm_real,m.point_error hz hA,norm_mul,
    norm_div,norm_pow,norm_pow,Complex.norm_natCast]

end Scheme

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeRows

section PatternEdgeProduct

/-!
# 同时通过一组局部条件的乘积余类

乘积 JY 和互补项 F−JY 都避开每个给定素因子，等同于 JY 及其互补
在乘积模数下均可逆。用完整余类窗口的中国剩余定理精确计数。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical FqMonicThree.Jet

noncomputable section

variable {A T P Q H J Y F W : Poly} {d b h k n u v r i j N L s t : ℕ}
  {C D : ℝ} {S : Finset Poly}

/-- 取一组局部条件的平方自由模数。 -/
def modulus (B : Finset Poly) := ∏ P ∈ B, P

/-- 合法素因子族的乘积是首一多项式。 -/
theorem modulus_monic {B : Finset Poly} (hb : primeFamily B) : (modulus B).Monic :=
  monic_prod_of_monic _ _ fun P hp => (hb P hp).1

/-- 模数次数等于筛选代价。 -/
theorem modulus_degree {B : Finset Poly} (hb : primeFamily B) :
    (modulus B).natDegree = ∑ P ∈ B, P.natDegree :=
  natDegree_prod_of_monic _ _ fun P hp => (hb P hp).1

/-- 各个局部条件同时成立。 -/
def passed (B : Finset Poly) (F W : Poly) : Prop :=
  ∀ P ∈ B, ¬ P ∣ W ∧ ¬ P ∣ (F-W)

/-- 满足两个单位条件的所有余类。 -/
def goods (F T : Poly) [Fintype (AdjoinRoot T)] : Finset (AdjoinRoot T) :=
  univ.filter fun z => IsUnit z ∧ IsUnit (AdjoinRoot.mk T F-z)

/-- 用中国剩余定理把所有局部条件放在同一个商环中。 -/
theorem pass_unit {B : Finset Poly} (hb : primeFamily B) :
    passed B F W ↔ IsUnit (AdjoinRoot.mk (modulus B) W) ∧
      IsUnit (AdjoinRoot.mk (modulus B) F - AdjoinRoot.mk (modulus B) W) := by
  rw [← map_sub,← GoldbachDesk.Hayes.coprimeIffResidueUnit,
    ← GoldbachDesk.Hayes.coprimeIffResidueUnit,modulus,
    IsCoprime.prod_left_iff,IsCoprime.prod_left_iff]
  exact ⟨fun h => ⟨fun P hp => (hb P hp).2.coprime_iff_not_dvd.mpr (h P hp).1,
    fun P hp => (hb P hp).2.coprime_iff_not_dvd.mpr (h P hp).2⟩,
    fun h P hp => ⟨(hb P hp).2.coprime_iff_not_dvd.mp (h.1 P hp),
      (hb P hp).2.coprime_iff_not_dvd.mp (h.2 P hp)⟩⟩

/-- 有效余类个数由每个素数排除一或两个值的局部概率给出。 -/
theorem goods_card {B : Finset Poly} (hb : primeFamily B) [Fintype (AdjoinRoot (modulus B))]
    (F : Poly) :
    ((goods F (modulus B)).card:ℝ) = (𝓺:ℝ)^(modulus B).natDegree * ∏ P ∈ B, localWeight F P := by
  let T := modulus B
  let f (z : AdjoinRoot T) := if IsUnit z ∧ IsUnit (AdjoinRoot.mk T F-z) then (1:ℝ) else 0
  let U : OddGoldbach.Tests := fun P => (affineTests F 0 1 P)ᶜ
  have he' := expand_long (modulus_monic hb) (le_refl T.natDegree) (fun z => (f z:ℂ))
  rw [Nat.sub_self,pow_zero,one_mul,← Complex.ofReal_sum,← Complex.ofReal_sum] at he'
  have he := Complex.ofReal_injective he'
  have hu : ∑ z, f z = ((goods F T).card:ℝ) := by rw [goods,← sum_boole]
  have hh : ∑ W ∈ vectors T.natDegree, f (AdjoinRoot.mk T W) =
      ((selected T.natDegree B U).card:ℝ) := by
    rw [selected,← sum_boole]
    refine sum_congr rfl fun W _ => ?_
    have hw : (∀ P ∈ B, AdjoinRoot.mk P W ∈ U P) ↔ passed B F W := by
      simp only [U,Set.mem_compl_iff,tests_iff,zero_add,one_mul,passed]
    simp only [f,hw,pass_unit hb,T]
  have hp (P : Poly) (hP : P ∈ B) : freq P (U P) = localWeight F P :=
    affineTests_compl _ _ _ _ (hb P hP).1 (hb P hP).2
      fun hd => (hb P hP).2.not_isUnit (isUnit_of_dvd_one hd)
  rw [hu,hh,crt_freq _ _ hb (modulus_degree hb).ge,prod_congr rfl hp] at he
  exact he.symm

/-- 固定一行，同时要求局部通过与外层整除。 -/
def tested (F A : Poly) (u v d : ℕ) (B : Finset Poly) (c : ℝ) : ℝ :=
  ∑ Y ∈ monics d, ∑ J ∈ monics u, if fits F A v J Y ∧ passed B F (J*Y)
    then signedWeight c Y else 0

/-- 通过条件的计数是对各单位余类计数的不交求和。 -/
theorem tested_goods {B : Finset Poly} (hb : primeFamily B)
    [Fintype (AdjoinRoot (modulus B))] (F A : Poly) (u v d : ℕ) (c : ℝ) :
    tested F A u v d B c =
      ∑ z ∈ goods F (modulus B), pointMass F A u v d z c := by
  unfold tested pointMass
  rw [sum_comm (s:=goods F (modulus B))]
  refine sum_congr rfl fun Y _ => ?_
  simp only [matchesAt,← sum_boole,mul_sum]
  rw [sum_comm (s:=goods F (modulus B))]
  refine sum_congr rfl fun J _ => ?_
  by_cases h : fits F A v J Y
  · simp only [h,true_and,mul_ite,mul_one,mul_zero,sum_ite_eq,goods,mem_filter,
      mem_univ,pass_unit hb]
  · simp [h]

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeProduct

section PatternEdgeZero

/-!
# 常数频率的统一误差

加入一个素因子时，平权计数的误差至多翻倍。对带符号计数多使用一次
关于次数的归纳，被删去的余因子少掉至少一个次数，因此损失的另一半
由几何级数的收敛吸收。两个估计只需依赖不同素因子的数目。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical FqMonicThree.Jet

noncomputable section

variable {A T P Q H J Y F W : Poly} {d b h k n u v r i j N L s t : ℕ}
  {C D : ℝ} {S : Finset Poly}

/-- 模数的单位密度，按素因子记账。 -/
def fraction (S : Finset Poly) : ℝ := ∏ P ∈ S, (1 - normRecip P)

/-- 单位密度介于零与一之间。 -/
theorem fraction_bounds (hf : primeFamily S) : 0 ≤ fraction S ∧ fraction S ≤ 1 := by
  have hp (P : Poly) (hP : P ∈ S) : 0 ≤ 1-normRecip P :=
    (one_minus_recip_pos (prime_deg_pos (hf P hP).1 (hf P hP).2)).le
  exact ⟨prod_nonneg hp,prod_le_one₀ hp (fun P _ => sub_le_self _ (recip_pos _).le)⟩

/-- 束缚任意有限个素数后的莫比乌斯和。 -/
theorem restrict_mu_bound (hf : primeFamily S) (d : ℕ) :
    |restricted (∏ P ∈ S, P) d μ| ≤ (𝓺:ℝ) * 2^S.card * 2^d := by
  induction S using Finset.induction_on generalizing d with
  | empty => simpa using mu_full d
  | @insert P S hn ih =>
    obtain ⟨hm,hi⟩ := hf P (mem_insert_self _ _)
    have hs : primeFamily S := fun Q hQ => hf Q (mem_insert_of_mem hQ)
    have hc := family_coprime hs hm hi hn
    rw [prod_insert hn,card_insert_of_notMem hn]
    induction d using Nat.strong_induction_on with
    | ind d rec =>
      rw [restrict_mu hm hi hc]
      refine (abs_add_le _ _).trans ((add_le_add (ih hs d)
        (show _ ≤ (𝓺:ℝ) * (2:ℝ)^S.card * 2^d from ?_)).trans_eq ?_)
      · split
        · rename_i hd
          have ht := prime_deg_pos hm hi
          have hq := rec (d-P.natDegree) (by omega)
          refine hq.trans ?_
          rw [pow_succ,show (𝓺:ℝ)*((2:ℝ)^S.card*2)*2^(d-P.natDegree) =
            (𝓺:ℝ)*2^S.card*2^(d-P.natDegree+1) by rw [pow_succ]; ring]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
        · rw [abs_zero]
          positivity
      · rw [pow_succ]
        ring

/-- 平权计数与单位密度的差。 -/
theorem restrict_flat_bound (hf : primeFamily S) (d : ℕ) :
    |restricted (∏ P ∈ S, P) d (fun _ => 1) - (𝓺:ℝ)^d * fraction S| ≤ 2^S.card := by
  induction S using Finset.induction_on generalizing d with
  | empty =>
    simp [restricted,isCoprime_one_left,fraction,card_monics]
  | @insert P S hn ih =>
    obtain ⟨hm,hi⟩ := hf P (mem_insert_self _ _)
    have hs : primeFamily S := fun Q hQ => hf Q (mem_insert_of_mem hQ)
    have hc := family_coprime hs hm hi hn
    have he : fraction (insert P S) = (1-normRecip P)*fraction S := prod_insert hn
    rw [prod_insert hn,card_insert_of_notMem hn,pow_succ,restrict_insert hm hi hc,he]
    let B := ∏ P ∈ S, P
    have hu : |(if P.natDegree ≤ d then restricted B (d-P.natDegree) (fun _ => 1) else 0) -
        (𝓺:ℝ)^d * normRecip P * fraction S| ≤ 2^S.card := by
      split
      · rename_i hd
        rw [normRecip,one_div,← pow_sub₀ (𝓺:ℝ) order_pos_real.ne' hd]
        exact ih hs _
      · rename_i hd
        obtain ⟨hs₁,hs₂⟩ := fraction_bounds hs
        have hl : (𝓺:ℝ)^d * normRecip P ≤ 1 := by
          rw [normRecip,← div_eq_mul_one_div,div_le_one (by positivity)]
          exact pow_le_pow_right₀ order_gt_one_real.le (by omega)
        have hp := (recip_pos P).le
        rw [zero_sub,abs_neg,abs_of_nonneg (by positivity)]
        exact ((mul_le_of_le_one_right (by positivity) hs₂).trans hl).trans
          (one_le_pow₀ (by norm_num))
    refine le_trans (le_of_eq ?_) ((abs_sub _ _).trans
      ((add_le_add (ih hs d) hu).trans_eq (by ring)))
    congr 1
    unfold B
    ring

/-- 合成平权和与行符号。 -/
theorem restrict_main (hf : primeFamily S) (d : ℕ) {c : ℝ} (hc : |c| ≤ 1) :
    |restricted (∏ P ∈ S, P) d (signedWeight c) - (𝓺:ℝ)^d * fraction S| ≤
      (4*(𝓺:ℝ)) * 2^S.card * 2^d := by
  let B := ∏ P ∈ S, P
  have he : restricted B d (signedWeight c) =
      restricted B d (fun _ => 1) + c*restricted B d μ := by
    unfold restricted
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun Y _ => ?_
    split <;> simp [signedWeight]
  rw [he,add_sub_right_comm]
  refine (abs_add_le _ _).trans ((add_le_add (restrict_flat_bound hf d)
    (show _ ≤ (𝓺:ℝ) * (2:ℝ)^S.card * 2^d from ?_)).trans ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (restrict_mu_bound hf d)
  · have h₁ := mul_le_mul_of_nonneg_left
      (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=d)) (show 0 ≤ (2:ℝ)^S.card by positivity)
    have h₂ := mul_le_mul_of_nonneg_right order_gt_one_real.le (show 0 ≤ (2:ℝ)^S.card * 2^d by positivity)
    nlinarith only [h₁,h₂,show 0 ≤ (2:ℝ)^S.card by positivity]

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeZero

section PatternEdgeCenter

/-!
# 统一中心项

把模数 A 和小模数 T 的素因子合并。它们互素，因而合并后的单位密度
精确地分为两项。带符号的扰动只留下指数小误差；每个联合素因子子集
都给出一个不同的首一除子，故误差中的支撑个数仍由同一除数界吸收。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical FqMonicThree.Jet

noncomputable section

variable {A T P Q H J Y F W : Poly} {d b h k n u v r i j N L s t : ℕ}
  {C D : ℝ} {S : Finset Poly}

/-- 首一多项式的规范支撑是一组首一素数。 -/
theorem factor_family (ha : A.Monic) : primeFamily (factors A) := by
  intro P hp
  obtain ⟨hm,hi,_⟩ := (mem_factors ha.ne_zero).mp hp
  exact ⟨hm,hi⟩

/-- 主模数与辅助模数上的互素密度合并。 -/
theorem restrict_combined {B : Finset Poly} (hb : primeFamily B)
    (ha : A.Monic) (hs : (normalizedFactors A).Nodup) (hc : IsCoprime (modulus B) A)
    (hn : (A*modulus B).natDegree ≤ N) (hl : DivisorBound N L) (d : ℕ)
    {c : ℝ} (hw : |c| ≤ 1) :
    |restricted (A*modulus B) d (signedWeight c) - (𝓺:ℝ)^d * (fraction (factors A)*fraction B)| ≤
      (4*(𝓺:ℝ)) * (L:ℝ) * 2^d := by
  have hd : Disjoint (factors A) B := by
    rw [modulus,IsCoprime.prod_left_iff] at hc
    refine disjoint_left.mpr fun P hp hP => ?_
    exact (hb P hP).2.coprime_iff_not_dvd.mp (hc P hP) ((mem_factors ha.ne_zero).mp hp).2.2
  have hu : primeFamily (factors A ∪ B) := by
    intro P hp
    exact (mem_union.mp hp).elim (factor_family ha P) (hb P)
  have he : (∏ P ∈ factors A ∪ B, P) = A*modulus B := by
    rw [prod_union hd,show (∏ P ∈ factors A, P) = A by
      simpa only [prod_val,id_eq] using Degree.factors_prod ha hs]
    rfl
  have hq : factors (A*modulus B) = factors A ∪ B := by
    rw [← he,factors,product_factors hu,Finset.val_toFinset]
  have he' := restrict_main hu d hw
  have hb' := support_bound (ha.mul (modulus_monic hb)) hn hl
  rw [hq] at hb'
  rw [he,fraction,prod_union hd] at he'
  refine he'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
  exact_mod_cast hb'

/-- 每三个次数至少节省一个域阶因子。 -/
theorem two_power_bound (hd : 3*s ≤ d) : (2:ℝ)^d ≤ (𝓺:ℝ)^(d-s) := by
  let b := d-3*s
  have h₁ : d = 3*s+b := by unfold b; omega
  have h₂ : d-s = 2*s+b := by omega
  calc
    (2:ℝ)^d = (2^3)^s*2^b := by rw [← pow_mul,← pow_add,h₁.symm]
    _ ≤ ((𝓺:ℝ)^2)^s*(𝓺:ℝ)^b := mul_le_mul (pow_le_pow_left₀ (by norm_num) ((by norm_num : (2:ℝ)^3 ≤ 3^2).trans (pow_le_pow_left₀ (by norm_num) order_ge_real 2)) _)
      (pow_le_pow_left₀ (by norm_num) ((by norm_num : (2:ℝ) ≤ 3).trans order_ge_real) _) (by positivity) (by positivity)
    _ = (𝓺:ℝ)^(d-s) := by rw [← pow_mul,← pow_add,h₂.symm]

/-- 对所有可逆余类都使用这个中心项。 -/
def center (A T : Poly) (B : Finset Poly) (u i r d : ℕ) : ℝ :=
  (𝓺:ℝ)^(u-i-T.natDegree) / (𝓺:ℝ)^r * ((𝓺:ℝ)^d * (fraction (factors A)*fraction B))

namespace Scheme

variable {B : Finset Poly} (m : Scheme F (modulus B) S N L n u v r d i s)

include m in
/-- 每行的中心偏差，已将 Möbius 递推的底数二改写成三的幂。 -/
theorem center_one (hb : primeFamily B) (hA : A ∈ S) {c : ℝ} (hc : |c| ≤ 1) :
    |pointMain A (modulus B) u i r d c - center A (modulus B) B u i r d| ≤
      (𝓺:ℝ)^(u-i-(modulus B).natDegree)/(𝓺:ℝ)^r * ((4*(𝓺:ℝ)) * (L:ℝ) * (𝓺:ℝ)^(d-s)) := by
  obtain ⟨⟨ha,he⟩,hs,hu⟩ := m.ready.proper A hA
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := m.ready.arc
  have h₆ := m.ready.short
  have hn : (A*modulus B).natDegree ≤ N := by
    rw [natDegree_mul ha.ne_zero (modulus_monic hb).ne_zero]
    omega
  rw [pointMain,center,← mul_sub,abs_mul,abs_of_nonneg
    (show 0 ≤ (𝓺:ℝ)^(u-i-(modulus B).natDegree)/(𝓺:ℝ)^r by positivity)]
  exact mul_le_mul_of_nonneg_left ((restrict_combined hb ha hs hu hn m.ready.bound d hc).trans
    (mul_le_mul_of_nonneg_left (two_power_bound (by omega)) (by positivity))) (by positivity)

end Scheme

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeCenter

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternEdgeLaw in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternEdgeChargeAll

/-!
# 汇总偏差并抵消窗口因子

常数项的每行误差带一个模数范数的倒数，在累加全部模数时正好抵消。
全体乘积余类再付辅助模数的范数，这个因子也由 J 的自由窗口支出。
剩下的费用只含一份联合标签数和除数界的固定幂。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical FqMonicThree.Jet

noncomputable section

variable {A T P Q H J Y F W : Poly} {d b h k n u v r i j N L s t : ℕ}
  {C D : ℝ} {S : Finset Poly}

/-- 筛项的总预算，可随辅助模数的允许次数 t 单调放大。 -/
def testLoss (n L s t : ℕ) : ℝ :=
  (2*(n:ℝ)+7) * (L:ℝ)^4 * (𝓺:ℝ)^(1+t) * (𝓺:ℝ)^(n-1-s)

/-- 预算为非负。 -/
theorem testLoss_nonneg (n L s t : ℕ) : 0 ≤ testLoss n L s t := by
  unfold testLoss
  positivity

namespace Scheme

variable {B : Finset Poly} (m : Scheme F (modulus B) S N L n u v r d i s)

include m

/-- 全部模数的零频率偏差之和。 -/
theorem center_total (hb : primeFamily B) (c : Poly → ℝ) (hc : ∀ A ∈ S, |c A| ≤ 1) :
    (∑ A ∈ S, |pointMain A (modulus B) u i r d (c A) - center A (modulus B) B u i r d|) ≤
      (𝓺:ℝ)^(u-i-(modulus B).natDegree)/(𝓺:ℝ)^r * (4 * expense (modulus B) L r d s) := by
  refine (sum_le_sum fun A hA => m.center_one hb hA (hc A hA)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcard : (S.card:ℝ) ≤ (𝓺:ℝ)^r := by
    exact_mod_cast (card_le_card m.ready.subset).trans_eq (card_monics r)
  have hf : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by have := m.ready.loss; omega)
  have hl : (L:ℝ) ≤ (L:ℝ)^4 := le_self_pow₀ hf (by decide)
  have hd : s ≤ d := by have := m.ready.arc.long; omega
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
  calc
    _ = (4*(𝓺:ℝ)) * ((L:ℝ) * (𝓺:ℝ)^(r+d-s)) := by rw [show r+d-s=r+(d-s) by omega,pow_add]; ring
    _ ≤ 4 * expense (modulus B) L r d s := by
      rw [mul_assoc 4]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold expense
      have hg : (𝓺:ℝ) ≤ (𝓺:ℝ)^(1+(modulus B).natDegree) := by
        simpa only [pow_one] using pow_le_pow_right₀ order_gt_one_real.le
          (Nat.le_add_right 1 (modulus B).natDegree)
      exact mul_le_mul hg (mul_le_mul_of_nonneg_right hl (by positivity)) (by positivity) (by positivity)

/-- 固定乘积余类的总偏差上界。 -/
theorem single_total (hb : primeFamily B) {z : AdjoinRoot (modulus B)} (hz : IsUnit z)
    (c : Poly → ℝ) (hc : ∀ A ∈ S, |c A| ≤ 1) :
    |(∑ A ∈ S, pointMass F A u v d z (c A)) -
        ∑ A ∈ S, center A (modulus B) B u i r d| ≤
      (𝓺:ℝ)^(u-i-(modulus B).natDegree)/(𝓺:ℝ)^r *
        ((2*(d:ℝ)+7) * expense (modulus B) L r d s) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun A _ =>
    abs_sub_le _ (pointMain A (modulus B) u i r d (c A)) _).trans ?_)
  rw [sum_add_distrib]
  exact (add_le_add (m.point_total hz c hc) (m.center_total hb c hc)).trans_eq (by ring)

/-- 主模数、辅助模数与两端自由窗口中的幂次抵消。 -/
theorem total_loss (ht : (modulus B).natDegree ≤ t) :
    (𝓺:ℝ)^(modulus B).natDegree * ((𝓺:ℝ)^(u-i-(modulus B).natDegree)/(𝓺:ℝ)^r *
        ((2*(d:ℝ)+7) * expense (modulus B) L r d s)) ≤ testLoss n L s t := by
  have hd : s ≤ d := by have := m.ready.arc.long; omega
  have h₁ := m.boxJ
  have h₂ := m.pos
  have he : (modulus B).natDegree+(u-i-(modulus B).natDegree)+(d-s)=n-1-s := by
    rcases m.side with h|h <;> omega
  have hn : d ≤ n := by rcases m.side with h|h <;> omega
  calc
    _ = (2*(d:ℝ)+7) * (L:ℝ)^4 * (𝓺:ℝ)^(1+(modulus B).natDegree) * (𝓺:ℝ)^(n-1-s) := by
      rw [expense,show r+d-s=r+(d-s) by omega,pow_add (𝓺:ℝ) r,← he,pow_add _ (_+_) (d-s),
        pow_add _ (modulus B).natDegree]
      field_simp
    _ ≤ testLoss n L s t := by
      unfold testLoss
      gcongr
      exact order_gt_one_real.le

end Scheme

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeChargeAll

section PatternEdgePass

/-!
# 单组通过条件的主项与误差

将固定余类的中心偏差推广到全部可接受的乘积余类。主项精确因子化为
主模数的平均单位密度，乘以每个局部素数上 Y 可逆和 JY 避开两个值
的概率。选择行符号不改变主项。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical FqMonicThree.Jet

noncomputable section

variable {A T P Q H J Y F W : Poly} {d b h k n u v r i j N L s t : ℕ}
  {C D : ℝ} {S : Finset Poly}

/-- 全体主模数的未筛基准质量。 -/
def initial (S : Finset Poly) (n r : ℕ) : ℝ :=
  (𝓺:ℝ)^(n-1) / (𝓺:ℝ)^r * ∑ A ∈ S, fraction (factors A)

/-- 对单个素数同时通过局部测试的概率。 -/
def chance (F P : Poly) : ℝ := (1-normRecip P) * localWeight F P

/-- 任意素数集合的通过概率。 -/
def likelihood (F : Poly) (B : Finset Poly) : ℝ := ∏ P ∈ B, chance F P

namespace Scheme

variable {B : Finset Poly} (m : Scheme F (modulus B) S N L n u v r d i s)

include m

/-- 全部可接受乘积余类的中心值总和。 -/
theorem combined_main (hb : primeFamily B) [Fintype (AdjoinRoot (modulus B))] :
    (∑ _ ∈ goods F (modulus B), ∑ A ∈ S, center A (modulus B) B u i r d) =
      initial S n r * likelihood F B := by
  have h₁ := m.boxJ
  have h₂ := m.pos
  have he : (modulus B).natDegree+(u-i-(modulus B).natDegree)+d=n-1 := by
    rcases m.side with h|h <;> omega
  rw [sum_const,nsmul_eq_mul,goods_card hb,initial,likelihood]
  simp only [center,chance,prod_mul_distrib,← mul_sum,← sum_mul,fraction]
  rw [← he,pow_add _ (_+_) d,pow_add _ (modulus B).natDegree]
  ring

/-- 任何给定局部通过条件的偏差。模数集合只受次数预算限制。 -/
theorem tested_error (hb : primeFamily B) (ht : (modulus B).natDegree ≤ t)
    (c : Poly → ℝ) (hc : ∀ A ∈ S, |c A| ≤ 1) :
    |(∑ A ∈ S, tested F A u v d B (c A)) - initial S n r * likelihood F B| ≤
      testLoss n L s t := by
  let _ := residues (modulus_monic hb)
  rw [← m.combined_main hb]
  simp only [tested_goods hb]
  rw [sum_comm,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z hz =>
    m.single_total hb (mem_filter.mp hz).2.1 c hc).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine le_trans ?_ (m.total_loss ht)
  have hcard : ((goods F (modulus B)).card:ℝ) ≤ (𝓺:ℝ)^(modulus B).natDegree := by
    have h := card_le_univ (goods F (modulus B))
    rw [← Nat.card_eq_fintype_card,OddGoldbach.Crt.rc (modulus_monic hb)] at h
    exact_mod_cast h
  exact mul_le_mul_of_nonneg_right hcard
    (mul_nonneg (by positivity) (mul_nonneg (by positivity) (expense_nonneg _ _ _ _ _)))

end Scheme

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgePass

section PatternEdgeJoint

/-!
# 从局部通过条件到联合失败事件

筛的输入要求一组素数全部失败，而算术估计针对一组素数全部通过。
每次从失败集合取出一个素数，写成未指定减去指定通过，作有限归纳。
误差每次至多倍增，所有质量的主项仍保持乘积形式。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical SuperPolyChar2.Part52DyadicModel SuperPolyChar2.Part52JointBinBound

noncomputable section

variable {A T P Q H J Y F W : Poly} {d b h k n u v r i j N L s t : ℕ}
  {C E : ℝ} {S B D G R : Finset Poly} {z : ℕ}

/-- 行、Y 和 J 的有序三元组。 -/
abbrev Triple := Poly × Poly × Poly

/-- 全部待筛选的三元组。 -/
def universeAt (S : Finset Poly) (u d : ℕ) : Finset Triple := S ×ˢ (monics d ×ˢ monics u)

/-- 初始保留 G 上的通过条件，其他素数留待分块筛处理。 -/
def ticket (F : Poly) (v : ℕ) (c : Poly → ℝ) (G : Finset Poly) (x : Triple) : ℝ :=
  if fits F x.1 v x.2.2 x.2.1 ∧ passed G F (x.2.2*x.2.1) then signedWeight (c x.1) x.2.1
  else 0

/-- 较大素数中的失败清单。 -/
def reject (F : Poly) (R : Finset Poly) (x : Triple) : Finset Poly :=
  R.filter fun P => ¬(¬ P ∣ (x.2.2*x.2.1) ∧ ¬ P ∣ (F-x.2.2*x.2.1))

/-- 失败概率。 -/
def rejection (F P : Poly) := 1 - chance F P

/-- 通过条件中插入一个额外的素数。 -/
theorem pass_insert (P F W : Poly) (G : Finset Poly) :
    passed (insert P G) F W ↔ (¬ P ∣ W ∧ ¬ P ∣ (F-W)) ∧ passed G F W := by
  simp only [passed,forall_mem_insert]

/-- 把一个失败事件改写成两个通过事件之差。 -/
theorem joint_insert (T : Finset Triple) (F : Poly) (v : ℕ) (c : Poly → ℝ)
    (G D : Finset Poly) (hp : P ∈ R) :
    Sieve.joint T (ticket F v c G) (reject F R) (insert P D) =
      Sieve.joint T (ticket F v c G) (reject F R) D -
      Sieve.joint T (ticket F v c (insert P G)) (reject F R) D := by
  simp only [Sieve.joint,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [insert_subset_iff]
  have he : P ∈ reject F R x ↔ ¬(¬ P ∣ (x.2.2*x.2.1) ∧ ¬ P ∣ (F-x.2.2*x.2.1)) :=
    mem_filter.trans (and_iff_right hp)
  by_cases hg : ¬ P ∣ (x.2.2*x.2.1) ∧ ¬ P ∣ (F-x.2.2*x.2.1)
  · simp [he,hg,ticket,pass_insert]
  · simp [he,hg,ticket,pass_insert]

/-- 失败集合为空时，正是已经完成的通过条件测试。 -/
theorem joint_empty (S R G : Finset Poly) (F : Poly) (u v d : ℕ) (c : Poly → ℝ) :
    Sieve.joint (universeAt S u d) (ticket F v c G) (reject F R) ∅ =
      ∑ A ∈ S, tested F A u v d G (c A) := by
  simp only [Sieve.joint,empty_subset,filter_true,universeAt,sum_product,ticket,tested]

/-- 摊开失败项所需的代价按失败数指数增长，不按整个筛区间增长。 -/
theorem joint_switch (S R : Finset Poly) (F : Poly) (u v d n r : ℕ) (c : Poly → ℝ)
    (hd : D ⊆ R) (hg : Disjoint G D)
    (hp : ∀ B ⊆ G ∪ D, |(∑ A ∈ S, tested F A u v d B (c A)) -
      initial S n r * likelihood F B| ≤ E) :
    |Sieve.joint (universeAt S u d) (ticket F v c G) (reject F R) D -
       initial S n r * likelihood F G * ∏ P ∈ D, rejection F P| ≤ 2^D.card * E := by
  induction D using Finset.induction_on generalizing G with
  | empty =>
    rw [joint_empty,prod_empty,mul_one,card_empty,pow_zero,one_mul]
    exact hp G subset_union_left
  | @insert P D hn ih =>
    have hP := hd (mem_insert_self _ _)
    have hd' : D ⊆ R := fun _ h => hd (mem_insert_of_mem h)
    have hg' := hg.mono_right (subset_insert P D)
    have hg'' : Disjoint (insert P G) D := disjoint_insert_left.mpr ⟨hn,hg'⟩
    have hn' : P ∉ G := fun h => disjoint_left.mp hg h (mem_insert_self _ _)
    have a := ih hd' hg' (fun B hb => hp B (hb.trans (union_subset_union_right
      (subset_insert P D))))
    have b := ih hd' hg'' (fun B hb => hp B (by simpa only [insert_union,union_insert] using hb))
    have he : likelihood F (insert P G) = chance F P * likelihood F G := prod_insert hn'
    rw [joint_insert _ _ _ _ _ _ hP,prod_insert hn,card_insert_of_notMem hn,pow_succ]
    refine le_trans (le_of_eq ?_) ((abs_sub _ _).trans ((add_le_add a b).trans_eq (by ring)))
    rw [he,rejection]
    congr 1
    ring

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeJoint

section PatternEdgeLaw

/-!
# 分块筛中局部概率的范围

次数大于一时，每个素数的失败概率至多为原先两个禁值事件概率的两倍，
因此分块总质量至多为四。三个线性素数事先要求通过，避免它们超过
二分之一的单个概率。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical SuperPolyChar2.Part52DyadicModel SuperPolyChar2.Part52JointBinBound

noncomputable section

variable {A T P Q H J Y F W : Poly} {d b h k n u v r i j N L s t : ℕ}
  {C E : ℝ} {S B D G R : Finset Poly} {z : ℕ}

/-- 局部失败概率分成 Y 不可逆和 Y 可逆时的两项。 -/
theorem rejection_eq (F P : Poly) :
    rejection F P = normRecip P + (1-normRecip P) * badProb F P := by
  change 1 - (1-normRecip P)*(1-badProb F P) = _
  ring

/-- 对所有输入，局部失败概率都非负。 -/
theorem rejection_nonneg (F P : Poly) : 0 ≤ rejection F P := by
  rw [rejection_eq]
  have h : normRecip P ≤ 1 := by
    rw [normRecip,div_le_one (by positivity)]
    exact one_le_pow₀ order_gt_one_real.le
  exact add_nonneg (recip_pos _).le (mul_nonneg (sub_nonneg.mpr h) (badProb_nonneg _ _))

/-- 多加一个禁值只损失至多两倍概率。 -/
theorem rejection_le (F P : Poly) : rejection F P ≤ 2 * badProb F P := by
  have h : normRecip P ≤ badProb F P := by
    unfold normRecip badProb
    exact div_le_div_of_nonneg_right (by split <;> norm_num) (by positivity)
  rw [rejection_eq,two_mul]
  exact add_le_add h (mul_le_of_le_one_left (badProb_nonneg _ _)
    (sub_le_self _ (recip_pos _).le))

/-- 大范数单个概率上界。 -/
theorem rejection_half (F : Poly) (hp : P ∈ bin tinyProduct z j) :
    rejection F P ≤ 1/2 := by
  have hl := norm_of_extra_real (band_info hp).2.2.1
  refine (rejection_le _ _).trans ?_
  have h := (badProb_le F P).trans (div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) hl)
  linarith only [h]

/-- 每个二分块中，全部概率之和至多为四。 -/
theorem rejection_bin (F : Poly) (z j : ℕ) :
    ∑ P ∈ bin tinyProduct z j, rejection F P ≤ 4 := by
  refine (sum_le_sum fun P _ => rejection_le F P).trans ?_
  rw [← mul_sum]
  linarith only [band_prob F z j]

/-- 通过概率的积非负。 -/
theorem likelihood_nonneg (F : Poly) (hb : primeFamily B) : 0 ≤ likelihood F B := by
  refine prod_nonneg fun P hp => ?_
  have hd := prime_deg_pos (hb P hp).1 (hb P hp).2
  exact mul_nonneg (one_minus_recip_pos hd).le (localWeight_pos _ _ hd).le

/-- 不交的两组局部通过概率相乘。 -/
theorem likelihood_join (F : Poly) (hg : Disjoint G D) :
    likelihood F G * Sieve.model D (rejection F) = likelihood F (G ∪ D) := by
  simp only [likelihood,Sieve.model,rejection,sub_sub_cancel,prod_union hg]

/-- 任意素数集合的大小至多是次数代价。 -/
theorem size_cost (hb : primeFamily B) : B.card ≤ ∑ P ∈ B, P.natDegree := by
  convert (sum_le_sum fun P hp => (show (1:ℕ) ≤ P.natDegree from
    prime_deg_pos (hb P hp).1 (hb P hp).2)) using 1
  simp

/-- 初始基准质量非负。 -/
theorem initial_nonneg (hs : S ⊆ monics r) (n : ℕ) : 0 ≤ initial S n r :=
  mul_nonneg (by positivity) (sum_nonneg fun _ ha => (fraction_bounds
    (factor_family (mem_monics.mp (hs ha)).1)).1)

/-- 一组小素数必构成首一素数族。 -/
theorem monic_family (hb : B ⊆ primeSet z) : primeFamily B := by
  intro P hp
  obtain ⟨hm,hi,_⟩ := mem_primeSet.mp (hb hp)
  exact ⟨hm,hi⟩

/-- 一次分块筛的所有局部测试可用。 -/
structure Prepared (F : Poly) (S : Finset Poly) (N L n u v r d i s z t : ℕ) : Prop where
  pos : 1 ≤ z
  moduli : S ⊆ monics r
  trial : ∀ B ⊆ primeSet z, (modulus B).natDegree ≤ t →
    Scheme F (modulus B) S N L n u v r d i s

namespace Prepared

variable (m : Prepared F S N L n u v r d i s z t)

include m in
/-- 在给定次数预算以内，一切混合联合矩都可控制。 -/
theorem joint_bound (c : Poly → ℝ) (hc : ∀ A ∈ S, |c A| ≤ 1)
    (hd : D ⊆ larger z) (ht : ∑ P ∈ primeSet tinyCut ∪ D, P.natDegree ≤ t) :
    |Sieve.joint (universeAt S u d) (ticket F v c (primeSet tinyCut)) (reject F (larger z)) D -
      initial S n r * likelihood F (primeSet tinyCut) * ∏ P ∈ D, rejection F P| ≤
        2^t * testLoss n L s t := by
  have hD : D ⊆ primeSet z := hd.trans sdiff_subset
  have hu := union_subset (tiny_subset m.pos) hD
  have hx : D.card ≤ t := (size_cost (monic_family hD)).trans
    ((sum_le_sum_of_subset subset_union_right).trans ht)
  refine le_trans (joint_switch S (larger z) F u v d n r c hd
    (sdiff_disjoint.symm.mono_right hd) ?_) (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hx) (testLoss_nonneg _ _ _ _))
  intro B hb
  have hs := hb.trans hu
  have hj : (modulus B).natDegree ≤ t := (modulus_degree (monic_family hs)).trans_le
    ((sum_le_sum_of_subset hb).trans ht)
  exact (m.trial B hs hj).tested_error (monic_family hs) hj c hc

end Prepared

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeLaw

end
