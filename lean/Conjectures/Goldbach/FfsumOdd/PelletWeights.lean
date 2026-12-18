import Conjectures.Goldbach.FfsumOdd.CriticalSpaces
import Conjectures.Goldbach.FfsumOdd.RoughTools
import Conjectures.TwinPrimes.FqtPelletDerivativeFiber
import Conjectures.Goldbach.FfsumOdd.CriticalEnergy

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalWeightedUnion in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalPellet

/-!
# 三元域上的佩莱公式接口

使用已核验的导数纤维公式。先核对两个素因子支撑定义，
再将实值莫比乌斯函数化为整数符号。最后只保留局部二次特征的
周期性和模长界，具体的商环实例仅在需要完全和时引入。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open UniqueFactorizationMonoid

variable {P A D : Poly}

/-- 两个库的素因子支撑完全相同。 -/
theorem pellet_primes (hd : D ≠ 0) :
    FqtBezoutUnitsAndProgressionAvgAux.primes D = factors D := by
  ext P
  exact (FqtBezoutUnitsAndProgressionAvgAux.mem_primes_iff hd).trans (mem_factors hd).symm

/-- 莫比乌斯符号从整数到实数的相容性。 -/
theorem pellet_mu (hd : D ≠ 0) : μ D = (FqtPellet.mu D : ℝ) := by
  have hh := squarefree_iff_nodup_normalizedFactors hd
  by_cases hs : Squarefree D
  · have he := hh.mp hs
    simp only [μ,FqtPellet.mu,ite_eq_left he,ite_eq_left hs,pellet_primes hd,factors,
      Multiset.toFinset_card_of_nodup he,Int.cast_pow,Int.cast_neg,Int.cast_one]
  · simp only [μ,FqtPellet.mu,ite_eq_right (hh.not.mp hs),ite_eq_right hs,Int.cast_zero]

/-- 取掉乘数的公共因子后，剩余的测试素因子集合。 -/
theorem mem_pellet_avoid (hd : D ≠ 0) :
    P ∈ FqtPellet.avoid D A ↔ P ∈ factors D ∧ ¬P ∣ A := by
  rw [FqtPellet.avoid,pellet_primes hd,FqtBezoutUnitsAndProgressionAvgAux.mem_sel]

/-- 任意局部二次特征取值不超过一，即使它在零处为零。 -/
theorem eta_bound (P g : Poly) : ‖(FqtPellet.eta P g : ℂ)‖ ≤ 1 := by
  unfold FqtPellet.eta quadraticCharFun
  split_ifs <;> simp

/-- 局部值只依赖剩余类。 -/
theorem eta_periodic {x y : Poly} (h : P ∣ x-y) :
    FqtPellet.eta P x = FqtPellet.eta P y := by
  rw [← AdjoinRoot.mk_eq_zero,map_sub,sub_eq_zero] at h
  unfold FqtPellet.eta
  exact congrArg _ h

/-- 将商环上的定义写成余域中的二次特征。 -/
theorem eta_character (P g : Poly) [Fact (Irreducible P)]
    [Fintype (AdjoinRoot P)] [DecidableEq (AdjoinRoot P)] :
    FqtPellet.eta P g = quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P g) := by
  rw [quadraticChar_apply]
  unfold FqtPellet.eta quadraticCharFun
  congr 2

/-- 原域中的二次特征也作同一复数值解释。 -/
theorem base_character_bound (x : 𝓚) : ‖(quadraticChar (𝓚) x : ℂ)‖ ≤ 1 := by
  rw [quadraticChar_apply]
  unfold quadraticCharFun
  split_ifs <;> simp

/-- 基域的元素个数是奇数。 -/
theorem card_odd : Odd (Fintype.card 𝓚) := order_odd

end
end OddGoldbach.Critical

end CriticalPellet

section CriticalPelletShift

/-!
# 特征次幂平移中的符号分解

在特征三中特征次幂平移不改变朗斯基行列式。
固定首一性和次数后，行列式的首项及分母结式都不再变化；
因此除了一个模长至多一的常数，莫比乌斯符号等于若干局部周期因子的乘积。
-/

open Polynomial hiding wronskian
open Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {A C D R z P : Poly}

/-- 平移所固定的临界多项式。 -/
theorem wronskian_shift (A C z : Poly) :
    wronskian A (C-A*z^𝓹) = wronskian A C := by
  rw [show C-A*z^𝓹=C+A*(-(z^𝓹)) by ring,wronskian_translate,map_neg,
    derivative_flat,neg_zero,mul_zero,add_zero]

theorem char_pred_ne : 𝓹-1 ≠ 0 := by have := char_ge; omega

theorem char_penult_ne : 𝓹-2 ≠ 0 := by have := char_ge; omega

theorem pow_pred (R : Poly) : R^(𝓹-1)*R = R^𝓹 := by rw [← pow_succ,char_pred]

/-- The multiplier of exponent p−1 introduces a polar factor. -/
theorem wronskian_multiplier (A R C : Poly) :
    wronskian (A*R^(𝓹-1)) C = polar R*wronskian A (C*R) := by
  unfold wronskian Polynomial.wronskian
  rw [derivative_mul,derivative_pow,char_pred_c,map_neg,map_one,
    show 𝓹-1-1 = 𝓹-2 by omega,derivative_mul,← polar_mul]
  unfold polar
  ring

theorem wronskian_inner_shift (A R C z : Poly) :
    wronskian A ((C-A*R^(𝓹-1)*z^𝓹)*R) = wronskian A (C*R) := by
  rw [show (C-A*R^(𝓹-1)*z^𝓹)*R=C*R-A*(R*z)^𝓹 by
    rw [mul_pow,← pow_pred R]; ring,wronskian_shift]

/-- 佩莱公式中与平移无关的整数因子。 -/
def pelletSign (A C D : Poly) : ℤ :=
  let m := C.natDegree
  (-1)^m * quadraticChar (𝓚)
    (((-1 : 𝓚) ^ (m*(m-1)/2+m*D.natDegree) * D.leadingCoeff^m) / C.resultant A) *
    (∏ P ∈ FqtBezoutUnitsAndProgressionAvgAux.primes D,
      FqtPellet.eta P (FqtPellet.base A C P) ^ FqtPellet.ord P D)

/-- 不变因子的模长界。 -/
theorem pelletSign_bound (A C D : Poly) : ‖(pelletSign A C D : ℂ)‖ ≤ 1 := by
  simp only [pelletSign,Int.cast_mul,Int.cast_pow,Int.cast_prod,Int.cast_neg,Int.cast_one,
    norm_mul,norm_prod,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  apply (mul_le_of_le_one_left (by positivity) (base_character_bound _)).trans
  apply prod_le_one₀ (fun _ _ => by positivity)
  exact fun P _ => pow_le_one₀ (norm_nonneg _) (eta_bound _ _)

/-- 剩余类上的带重数二次特征。 -/
def pelletPart (D : Poly) (c : Poly → Poly) (P z : Poly) : ℂ :=
  (FqtPellet.eta P (-z+c P) : ℂ)^FqtPellet.ord P D

/-- 每个局部因子模长至多为一。 -/
theorem pelletPart_bound (D : Poly) (c : Poly → Poly) (P z : Poly) :
    ‖pelletPart D c P z‖ ≤ 1 := by
  rw [pelletPart,norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (eta_bound _ _)

/-- 每个局部因子只依赖一个模素数余数。 -/
theorem pelletPart_periodic (D : Poly) (c : Poly → Poly) {x y : Poly} (h : P ∣ x-y) :
    pelletPart D c P x = pelletPart D c P y := by
  have he : P ∣ (-x+c P)-(-y+c P) := by
    rw [show (-x+c P)-(-y+c P) = -(x-y) by ring]
    exact dvd_neg.mpr h
  rw [pelletPart,pelletPart,eta_periodic he]

/-- 固定余域上的根选择后，逐点展开佩莱公式。 -/
theorem pellet_translate (hm : A.Monic) (hc : IsCoprime C A)
    (hz : monicAt C.natDegree (C-A*z^𝓹)) (hd : wronskian A C ≠ 0)
    (c : Poly → Poly) (hg : FqtPellet.good (wronskian A C) A 0 C c) :
    (μ (C-A*z^𝓹) : ℂ) = (pelletSign A C (wronskian A C):ℂ) *
      ∏ P ∈ FqtPellet.avoid (wronskian A C) A, pelletPart (wronskian A C) c P z := by
  have h := FqtPellet.deriv_nonzero card_odd (r := 0) (s := -z) hm hc
  have h₁ : C + A * (0 + (-z)^ringChar (𝓚)) = C-A*z^𝓹 := by
    rw [show ringChar 𝓚 = 𝓹 from rfl, char_odd.neg_pow]
    ring
  have h₂ : A*derivative (C-A*z^𝓹)-derivative A*(C-A*z^𝓹) = wronskian A C :=
    wronskian_shift A C z
  simp only [h₁,h₂,hz.2,mul_zero,add_zero] at h
  have hf := h hz.1 trivial hd c hg
  rw [show C+A*0=C by ring] at hf
  rw [pellet_mu hz.1.ne_zero,Complex.ofReal_intCast,hf]
  simp only [pelletSign,pelletPart,Int.cast_mul,Int.cast_prod,Int.cast_pow]

end
end OddGoldbach.Critical

end CriticalPelletShift

section CriticalDifference

/-!
# 多项式子群上的一次差分

将关于 M 周期的因子单独留下，在其余因子中插入 M 乘一个短窗口。
柯西不等式消去这个周期因子，平方和中成对的平移可用一个差值代替。
全程使用未归一化和，故差分步的尺度是显式的特征次幂。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {n m : ℕ} {P M h : Poly} {F G : Poly → ℂ}

/-- 乘法权在所有多项式上模长至多一。 -/
def Bounded (F : Poly → ℂ) : Prop := ∀ x, ‖F x‖ ≤ 1

/-- 乘法权仅依赖模 P 的余数。 -/
def Period (P : Poly) (F : Poly → ℂ) : Prop := ∀ x y, P ∣ x-y → F x = F y

/-- 一次乘法差分。 -/
def corr (h : Poly) (F : Poly → ℂ) (x : Poly) : ℂ :=
  F (x+h) * starRingEnd ℂ (F x)

/-- 差分与两个乘法权的乘积相容。 -/
theorem corr_mul (h : Poly) (F G : Poly → ℂ) (x : Poly) :
    corr h (fun x => F x * G x) x = corr h F x * corr h G x := by
  rw [corr,corr,corr,map_mul]
  ring

/-- 差分仍是有界权。 -/
theorem Bounded.corr_bound (hF : Bounded F) (h : Poly) : Bounded (corr h F) := by
  intro x
  rw [corr,norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hF _)).trans (hF _)

/-- 差分仍保留原周期。 -/
theorem Period.corr_period (hF : Period P F) (h : Poly) : Period P (corr h F) := by
  intro x y hxy
  rw [corr,corr,hF x y hxy,hF (x+h) (y+h) (by rwa [add_sub_add_right_eq_sub])]

/-- 在 M 的倍数上求和。 -/
def along (m : ℕ) (M : Poly) (G : Poly → ℂ) (x : Poly) : ℂ :=
  ∑ h ∈ vectors m, G (x+M*h)

/-- 子群和在同一子群内平移不变。 -/
theorem along_shift (G : Poly → ℂ) (M : Poly) (x : Poly) (hh : h ∈ vectors m) :
    along m M G (x+M*h) = along m M G x := by
  refine Eq.trans ?_ (sum_shift hh (fun y => G (x+M*y)))
  exact sum_congr rfl fun y _ => by rw [mul_add]; ring_nf

/-- 引入平移不会改变原和，只多出域阶的 m 次方。 -/
theorem insert_shift (hF : Period M F) (G : Poly → ℂ)
    (ha : ∀ h ∈ vectors m, M*h ∈ vectors n) :
    ∑ x ∈ vectors n, F x * along m M G x =
      (𝓺:ℂ)^m * ∑ x ∈ vectors n, F x * G x := by
  have he (h : Poly) (hh : h ∈ vectors m) :
      ∑ x ∈ vectors n, F x * G (x+M*h) = ∑ x ∈ vectors n, F x * G x := by
    refine Eq.trans ?_ (sum_shift (ha h hh) (fun x => F x * G x))
    exact sum_congr rfl fun x _ => by
      rw [hF (x+M*h) x (by rw [add_sub_cancel_left]; exact dvd_mul_right _ _)]
  simp only [along,mul_sum]
  rw [sum_comm,sum_congr rfl he,sum_const,nsmul_eq_mul,card_vectors]
  push_cast
  rw [mul_sum]

/-- 平移和的自相关展开，把两个独立增量化为一个增量。 -/
theorem along_square (G : Poly → ℂ) (ha : ∀ h ∈ vectors m, M*h ∈ vectors n) :
    ((∑ x ∈ vectors n, ‖along m M G x‖^2 : ℝ):ℂ) =
      (𝓺:ℂ)^m * ∑ h ∈ vectors m, ∑ x ∈ vectors n, corr (M*h) G x := by
  let H := along m M G
  have he (h : Poly) (hh : h ∈ vectors m) :
      ∑ x ∈ vectors n, H x * starRingEnd ℂ (G (x+M*h)) =
        ∑ x ∈ vectors n, H x * starRingEnd ℂ (G x) := by
    refine Eq.trans ?_ (sum_shift (ha h hh) (fun x => H x * starRingEnd ℂ (G x)))
    exact sum_congr rfl fun x _ => by rw [show H (x+M*h) = H x from along_shift G M x hh]
  have h₁ (x : Poly) :
      ((‖H x‖^2:ℝ):ℂ) = ∑ h ∈ vectors m, H x * starRingEnd ℂ (G (x+M*h)) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← mul_sum,← map_sum]
    rfl
  change ((∑ x ∈ vectors n, ‖H x‖^2 : ℝ):ℂ) = _
  rw [Complex.ofReal_sum,sum_congr rfl (fun x _ => h₁ x),sum_comm,sum_congr rfl he,
    sum_const,nsmul_eq_mul,card_vectors]
  push_cast
  congr 1
  simp only [H,along,sum_mul,corr]
  rw [sum_comm]

/-- 用相关和的绝对值之和控制子群平方和。 -/
theorem along_square_le (G : Poly → ℂ) (ha : ∀ h ∈ vectors m, M*h ∈ vectors n) :
    ∑ x ∈ vectors n, ‖along m M G x‖^2 ≤
      (𝓺:ℝ)^m * ∑ h ∈ vectors m, ‖∑ x ∈ vectors n, corr (M*h) G x‖ := by
  have he := congrArg (fun z : ℂ => ‖z‖) (along_square G ha)
  rw [Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _),
    norm_mul,norm_pow,Complex.norm_natCast] at he
  exact he.trans_le (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity))

/-- 周期因子移除时付出的单个平方根。 -/
theorem difference_bound {B : ℝ} (hB : 0 ≤ B)
    (hp : Period M F) (hf : Bounded F) (G : Poly → ℂ)
    (ha : ∀ h ∈ vectors m, M*h ∈ vectors n)
    (hc : ∑ h ∈ vectors m, ‖∑ x ∈ vectors n, corr (M*h) G x‖ ≤ (𝓺:ℝ)^m * ((𝓺:ℝ)^n * B^2)) :
    ‖∑ x ∈ vectors n, F x * G x‖ ≤ (𝓺:ℝ)^n * B := by
  have hs := mass_le (Subset.refl (vectors n))
    (show ((vectors n).card:ℝ) ≤ (𝓺:ℝ)^n by rw [card_vectors]; norm_cast)
    (fun x => F x * along m M G x) (fun _ h hh => (hh h).elim)
  rw [insert_shift hp G ha,norm_mul,norm_pow,Complex.norm_natCast] at hs
  have ht : ∑ x ∈ vectors n, ‖F x * along m M G x‖^2 ≤
      ∑ x ∈ vectors n, ‖along m M G x‖^2 := by
    apply sum_le_sum
    intro x _
    rw [norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hf _)) _
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (𝓺:ℝ)^m by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  apply hs.trans
  apply (mul_le_mul_of_nonneg_left (ht.trans (along_square_le G ha)) (by positivity)).trans
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity))
    (by positivity)).trans_eq (by ring)

end
end OddGoldbach.Critical

end CriticalDifference

section CriticalUniformShift

/-!
# 完整剩余域上的平移均匀性

只要求窗口在加法映射下满射。平移两次求和，
得到所有剩余域元素拥有相同纤维数。
这既可把末端字符和改写成完全和，也可精确计算坏增量的比例。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {K : Type*} [AddCommGroup K] {n : ℕ} {φ : Poly →+ K}

/-- 窗口覆盖整个目标加法群。 -/
def FullWindow (φ : Poly →+ K) (n : ℕ) : Prop := ∀ y, ∃ x ∈ vectors n, φ x = y

/-- 乘上模数多项式之后的加法映射。 -/
def shiftMap (φ : Poly →+ K) (M : Poly) : Poly →+ K :=
  φ.comp (AddMonoidHom.mulLeft M)

/-- 增量窗口映射的点值。 -/
theorem shiftMap_apply (φ : Poly →+ K) (M u : Poly) :
    shiftMap φ M u = φ (M*u) := rfl

variable [Fintype K]

/-- 目标有限群的无权平均等于原窗口上的平均。 -/
theorem FullWindow.average (h : FullWindow φ n)
    {R : Type*} [CommSemiring R] (G : K → R) :
    (Fintype.card K : R) * ∑ x ∈ vectors n, G (φ x) =
      (𝓺:R)^n * ∑ y : K, G y := by
  have h₁ (y : K) : ∑ x ∈ vectors n, G (φ x+y) = ∑ x ∈ vectors n, G (φ x) := by
    obtain ⟨t,ht,rfl⟩ := h y
    simp_rw [← map_add]
    exact sum_shift ht (fun x => G (φ x))
  have h₂ (x : Poly) : ∑ y : K, G (φ x+y) = ∑ y : K, G y :=
    Equiv.sum_comp (Equiv.addLeft (φ x)) G
  calc
    _ = ∑ y : K, ∑ x ∈ vectors n, G (φ x+y) := by
      rw [sum_congr rfl (fun y _ => h₁ y),sum_const,nsmul_eq_mul,card_univ]
    _ = _ := by
      rw [sum_comm,sum_congr rfl (fun x _ => h₂ x),sum_const,nsmul_eq_mul,card_vectors,
        Nat.cast_pow]

variable [DecidableEq K]

/-- 取值落入指定集合的增量总数。 -/
theorem FullWindow.hits (h : FullWindow φ n) (S : Finset K) :
    ((Fintype.card K):ℝ) * (((vectors n).filter fun x => φ x ∈ S).card:ℝ) =
      (𝓺:ℝ)^n * S.card := by
  have he := h.average (fun y => if y ∈ S then (1:ℝ) else 0)
  rw [sum_boole,sum_boole,filter_mem_eq_inter,univ_inter] at he
  exact he

/-- 任一小集合的频率上界。 -/
theorem FullWindow.hits_le (h : FullWindow φ n) {S : Finset K} {d : ℕ}
    (hd : S.card ≤ d) :
    (((vectors n).filter fun x => φ x ∈ S).card:ℝ) ≤
      (𝓺:ℝ)^n * ((d:ℝ)/Fintype.card K) := by
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm,h.hits]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by positivity)

end
end OddGoldbach.Critical

end CriticalUniformShift

section CriticalLayers

/-!
# 周期乘积的差分层数

一个乘法权若能写成有界常数乘若干个短周期因子，
逐层记录各个周期的倍数在保留的剩余域上满射。
一次差分保持层数，两个乘积相乘时只需把两列周期首尾相接。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {K : Type*} [AddCommGroup K] {φ : Poly →+ K} {n k l : ℕ}
  {M : Poly} {F G : Poly → ℂ}

/-- 移动子群在窗口中并覆盖整个保留的剩余域。 -/
def Usable (φ : Poly →+ K) (n : ℕ) (M : Poly) : Prop :=
  ∃ m, (∀ h ∈ vectors m, M*h ∈ vectors n) ∧ FullWindow (shiftMap φ M) m

/-- 整个窗口作为移动子群，对应周期一。 -/
theorem FullWindow.unit (h : FullWindow φ n) : Usable φ n 1 :=
  ⟨n,fun x hx => by rwa [one_mul],fun a => by
    obtain ⟨x,hx,he⟩ := h a
    exact ⟨x,hx,by rw [shiftMap_apply,one_mul,he]⟩⟩

/-- 乘积保持模长一的上界。 -/
theorem Bounded.mul (hf : Bounded F) (hg : Bounded G) : Bounded (fun x => F x * G x) := by
  intro x
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hg _)

/-- 有界权总和的平凡估计。 -/
theorem Bounded.sum_le (hf : Bounded F) (n : ℕ) : ‖∑ x ∈ vectors n, F x‖ ≤ (𝓺:ℝ)^n := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun x _ => hf x)).trans_eq
  simp [card_vectors]

/-- 以可用短周期表示的乘法权。 -/
inductive Layers (φ : Poly →+ K) (n : ℕ) : ℕ → (Poly → ℂ) → Prop
  | scalar (a : ℂ) (ha : ‖a‖ ≤ 1) : Layers φ n 0 (fun _ => a)
  | add {k : ℕ} {M : Poly} {F G : Poly → ℂ} (hm : Usable φ n M)
      (hp : Period M F) (hf : Bounded F) (hg : Layers φ n k G) :
      Layers φ n (k+1) (fun x => F x * G x)

/-- 各层的乘积仍有界。 -/
theorem Layers.bounded (h : Layers φ n k F) : Bounded F := by
  induction h with
  | scalar _ ha => exact fun _ => ha
  | add _ _ hf _ ih => exact hf.mul ih

/-- 周期权自身可表示为一层。 -/
theorem Usable.layer (hm : Usable φ n M) (hp : Period M F) (hf : Bounded F) :
    Layers φ n 1 F := by
  simpa only [mul_one] using Layers.add hm hp hf (Layers.scalar 1 (by simp))

/-- 常数可以乘在最后一层上。 -/
theorem Layers.scale (h : Layers φ n k F) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    Layers φ n k (fun x => a*F x) := by
  induction h with
  | scalar c hc =>
    exact .scalar _ (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hc)
  | @add k M F G hm hp hf hg ih =>
    have he : (fun x => a*(F x * G x)) = (fun x => F x * (a*G x)) :=
      funext fun _ => mul_left_comm _ _ _
    rw [he]
    exact .add hm hp hf ih

/-- 两个周期乘积可以合并。 -/
theorem Layers.mul (hf : Layers φ n k F) (hg : Layers φ n l G) :
    Layers φ n (k+l) (fun x => F x * G x) := by
  induction hf with
  | scalar a ha => rw [zero_add]; exact hg.scale ha
  | @add k M F H hm hp hh hu ih =>
    rw [Nat.succ_add,show (fun x => F x * H x * G x) = (fun x => F x * (H x*G x)) from
      funext fun _ => mul_assoc _ _ _]
    exact .add hm hp hh ih

/-- 相关差分保留相同的周期数量。 -/
theorem Layers.corr_layers (h : Layers φ n k F) (t : Poly) : Layers φ n k (corr t F) := by
  induction h with
  | scalar a ha => exact .scalar _ ((show Bounded (fun _ => a) from fun _ => ha).corr_bound t 0)
  | @add k M F G hm hp hf hg ih =>
    rw [show corr t (fun x => F x * G x) = (fun x => corr t F x * corr t G x) from
      funext (corr_mul t F G)]
    exact .add hm (hp.corr_period t) (hf.corr_bound t) ih

/-- 线性相位的差分化为与主变量无关的常数。 -/
theorem corr_phase (f : Frequency) (t x : Poly) : corr t (phase f) x = phase f t := by
  rw [corr,← phase_diff,add_sub_cancel_left]

/-- 线性相位与周期乘积相乘，差分后仍只有原周期。 -/
theorem Layers.corr_phase_layers (h : Layers φ n k F) (f : Frequency) (t : Poly) :
    Layers φ n k (corr t (fun x => phase f x * F x)) := by
  have he : corr t (fun x => phase f x * F x) = (fun x => phase f t * corr t F x) :=
    funext fun x => by rw [corr_mul,corr_phase]
  rw [he]
  exact (h.corr_layers t).scale (phase_norm _ _).le

end
end OddGoldbach.Critical

end CriticalLayers

section CriticalGroup

/-!
# 把剩余素因子分成有界个短周期

每个因子的次数不超过 d，而总次数不超过 k d。
选择次数和首次达到 d 的极小子集，它的次数和必定不超过 2d。
从而只用 k 个短周期就能覆盖全部因子，空组可由常数一补齐。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {P M : Poly} {D S : Finset Poly} {n d k : ℕ}

/-- 取出一组后总次数预算减少一个 d。 -/
theorem cut_group (hd : 0 < d) (hs : ∀ P ∈ S, P.natDegree ≤ d)
    (ht : (∑ P ∈ S, P.natDegree) ≤ (k+1)*d) :
    ∃ D ⊆ S, (∑ P ∈ D, P.natDegree) ≤ 2*d ∧
      (∑ P ∈ S \ D, P.natDegree) ≤ k*d := by
  by_cases h : (∑ P ∈ S, P.natDegree) ≤ 2*d
  · exact ⟨S,Subset.refl _,h,by simp⟩
  let T := S.powerset.filter fun U => d ≤ ∑ P ∈ U, P.natDegree
  have hT : T.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),by omega⟩⟩
  obtain ⟨D,hD,hmin⟩ := T.exists_min_image Finset.card hT
  obtain ⟨hu,hl⟩ := mem_filter.mp hD
  have hsub := mem_powerset.mp hu
  have hne : D.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    rintro rfl
    rw [sum_empty] at hl
    omega
  obtain ⟨P,hP⟩ := hne
  have he : (∑ Q ∈ D.erase P, Q.natDegree) < d := by
    by_contra! hh
    have hm : D.erase P ∈ T := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans hsub),hh⟩
    exact (card_erase_lt_of_mem hP).not_ge (hmin _ hm)
  refine ⟨D,hsub,?_,?_⟩
  · have hp := hs P (hsub hP)
    rw [← sum_erase_add _ _ hP]
    omega
  · rw [← sum_sdiff hsub,add_mul,one_mul] at ht
    omega

/-- 固定保留的素因子，将多项式投到它的剩余域。 -/
def atPrime (P : Poly) : Poly →+ AdjoinRoot P := (AdjoinRoot.mk P).toAddMonoidHom

/-- 剩余域映射的窗口满射性。 -/
theorem full_atPrime (hp : P ≠ 0) (hn : P.natDegree ≤ n) : FullWindow (atPrime P) n := by
  intro y
  obtain ⟨x,he⟩ := residue_onto hp hn y
  exact ⟨x.val,mem_vectors.mpr (mem_degreeLT.mp x.property),he⟩

/-- 若周期与 P 互素，长度容纳两者的次数和时，完整余数仍能作为差分增量。 -/
theorem usable_coprime (hp : P ≠ 0) (hm : M ≠ 0) (hc : IsCoprime M P)
    (hn : M.natDegree+P.natDegree ≤ n) : Usable (atPrime P) n M := by
  refine ⟨P.natDegree,?_,?_⟩
  · intro h hh
    exact mem_vectors.mpr ((mem_vectors.mp ((vector_mul hm).mpr hh)).trans_le
      (by exact_mod_cast hn))
  obtain ⟨u,v,he⟩ := hc
  intro y
  obtain ⟨x,hx,hxy⟩ := full_atPrime hp le_rfl (AdjoinRoot.mk P u * y)
  have hi : AdjoinRoot.mk P M * AdjoinRoot.mk P u = 1 := by
    have ht := congrArg (AdjoinRoot.mk P) he
    rw [map_add,map_mul,map_mul,AdjoinRoot.mk_self,mul_zero,add_zero,map_one,mul_comm] at ht
    exact ht
  refine ⟨x,hx,?_⟩
  change AdjoinRoot.mk P x = _ at hxy
  change AdjoinRoot.mk P (M*x) = _
  rw [map_mul,hxy,← mul_assoc,hi,one_mul]

/-- 逐因子相乘所得的周期为各模数的乘积。 -/
theorem product_period (g : Poly → Poly → ℂ) (hp : ∀ Q ∈ D, Period Q (g Q)) :
    Period (∏ Q ∈ D, Q) (fun x => ∏ Q ∈ D, g Q x) :=
  fun x y h => prod_congr rfl fun Q hQ => hp Q hQ x y
    ((dvd_prod_of_mem (fun Q => Q) hQ).trans h)

/-- 逐因子相乘保持模长一的上界。 -/
theorem product_bounded (g : Poly → Poly → ℂ) (hb : ∀ Q ∈ D, Bounded (g Q)) :
    Bounded (fun x => ∏ Q ∈ D, g Q x) := by
  intro x
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun Q hQ => hb Q hQ x)

/-- 将所有剩余因子合并成 k 个可用短周期。 -/
theorem grouped_layers (hp : P ≠ 0) (hd : 0 < d) (hn : 2*d+P.natDegree ≤ n)
    (hs : ∀ Q ∈ S, Q.Monic ∧ Irreducible Q ∧ IsCoprime Q P ∧ Q.natDegree ≤ d)
    (ht : (∑ Q ∈ S, Q.natDegree) ≤ k*d)
    (g : Poly → Poly → ℂ) (hg : ∀ Q ∈ S, Bounded (g Q) ∧ Period Q (g Q)) :
    Layers (atPrime P) n k (fun x => ∏ Q ∈ S, g Q x) := by
  induction k generalizing S with
  | zero =>
    have he : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro Q hQ
      have hl := prime_deg_pos (hs Q hQ).1 (hs Q hQ).2.1
      have hu := single_le_sum (f := fun Q : Poly => Q.natDegree) (fun _ _ => Nat.zero_le _) hQ
      rw [zero_mul] at ht
      omega
    subst S
    simp only [prod_empty]
    exact .scalar 1 (by simp)
  | succ k ih =>
    obtain ⟨D,hD,hlo,hhi⟩ := cut_group hd (fun Q hQ => (hs Q hQ).2.2.2) ht
    have hs' : S \ D ⊆ S := sdiff_subset
    have hrest := ih (fun Q hQ => hs _ (hs' hQ)) hhi (fun Q hQ => hg _ (hs' hQ))
    have hm (Q : Poly) (hQ : Q ∈ D) := (hs Q (hD hQ)).1
    have hu : Usable (atPrime P) n (∏ Q ∈ D, Q) :=
      usable_coprime hp (monic_prod_of_monic _ _ hm).ne_zero
        (IsCoprime.prod_left fun Q hQ => (hs Q (hD hQ)).2.2.1)
        (by rw [natDegree_prod_of_monic _ _ hm]; omega)
    have he (x : Poly) : (∏ Q ∈ S, g Q x) =
        (∏ Q ∈ D, g Q x) * (∏ Q ∈ S \ D, g Q x) := by
      rw [← prod_union sdiff_disjoint.symm,union_sdiff_of_subset hD]
    simp_rw [he]
    exact .add hu (product_period g (fun Q hQ => (hg _ (hD hQ)).2))
      (product_bounded g (fun Q hQ => (hg _ (hD hQ)).1)) hrest

end
end OddGoldbach.Critical

end CriticalGroup

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalWeightedUnion in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalRoots

/-!
# 一次剩余域差分中的根集

对选定的剩余域保留全部互异根。一次差分使每个根附带一个平移副本。
只有增量等于旧根的某个差时，两个根集才可能相交。
这样逐层剔除坏增量，无需预先展开全部子集和。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {S : Finset K}
  {φ : Poly →+ K} {h : Poly} {δ : K} {n : ℕ}

/-- 平移后的根集。 -/
def rootShift (S : Finset K) (δ : K) := S.image fun a => a-δ

/-- 两个副本合并为根集。 -/
def doubled (S : Finset K) (δ : K) := S ∪ rootShift S δ

/-- 导致相撞的候选增量。 -/
def collisions (S : Finset K) := (S ×ˢ S).image fun p => p.1-p.2

omit [Fintype K] in
/-- 坏增量数至多为根数的平方。 -/
theorem collisions_card (S : Finset K) : (collisions S).card ≤ S.card^2 :=
  card_image_le.trans_eq (by rw [card_product,sq])

omit [Fintype K] in
/-- 避开差集便没有重根。 -/
theorem rootShift_disjoint (hd : δ ∉ collisions S) : Disjoint S (rootShift S δ) := by
  rw [disjoint_left]
  intro a ha hh
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hh
  exact hd (mem_image.mpr ⟨(b,b-δ),mem_product.mpr ⟨hb,ha⟩,sub_sub_cancel _ _⟩)

omit [Fintype K] in
/-- 好增量将根数恰好加倍。 -/
theorem doubled_card (hd : δ ∉ collisions S) : (doubled S δ).card = 2*S.card := by
  rw [doubled,card_union_of_disjoint (rootShift_disjoint hd),rootShift,
    card_image_of_injective _ (fun _ _ he => sub_left_inj.mp he),two_mul]

omit [Fintype K] in
/-- 非空根集在每次差分后仍非空。 -/
theorem doubled_nonempty (hs : S.Nonempty) (δ : K) : (doubled S δ).Nonempty :=
  hs.mono subset_union_left

/-- 若干一次因子乘积的二次特征。 -/
def rootChar (S : Finset K) (x : K) : ℂ :=
  (quadraticChar K (∏ a ∈ S, (x-a)) : ℂ)

/-- 即便在根上也有一致的模长界。 -/
theorem rootChar_bound (S : Finset K) (x : K) : ‖rootChar S x‖ ≤ 1 := by
  rw [rootChar,quadraticChar_apply]
  unfold quadraticCharFun
  split_ifs <;> simp

/-- 好增量下合并后的二次特征。 -/
theorem rootChar_product (hd : δ ∉ collisions S) (x : K) :
    rootChar S (x+δ) * starRingEnd ℂ (rootChar S x) = rootChar (doubled S δ) x := by
  have he : (∏ a ∈ rootShift S δ, (x-a)) = ∏ a ∈ S, (x+δ-a) := by
    rw [rootShift,prod_image (fun _ _ _ _ h => sub_left_inj.mp h)]
    exact prod_congr rfl fun _ _ => by ring
  rw [rootChar,rootChar,rootChar,doubled,prod_union (rootShift_disjoint hd),he,map_mul,
    Int.cast_mul,map_intCast,mul_comm]

/-- 多项式增量在剩余域上对应根集更新。 -/
theorem rootChar_corr (hd : φ h ∉ collisions S) (x : Poly) :
    corr h (fun y => rootChar S (φ y)) x = rootChar (doubled S (φ h)) (φ x) := by
  rw [corr,map_add,rootChar_product hd]

variable [CharP K 𝓹]

/-- 末端窗口含完整剩余域，可直接应用互异根的韦伊完全和界。 -/
theorem rootChar_sum (hs : S.Nonempty) (hφ : FullWindow φ n) :
    ‖∑ x ∈ vectors n, rootChar S (φ x)‖ ≤
      (𝓺:ℝ)^n * ((S.card:ℝ)/Real.sqrt (Fintype.card K)) := by
  have he := congrArg (fun z : ℂ => ‖z‖) (hφ.average (rootChar S))
  rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow,Complex.norm_natCast] at he
  have hb : ‖∑ y : K, rootChar S y‖ ≤ S.card * Real.sqrt (Fintype.card K) :=
    (weil_linear (by rw [ringChar.eq K 𝓹]; exact char_ne_two) S hs).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le _ _)) (Real.sqrt_nonneg _))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card K by positivity)
  rw [he]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ (𝓺:ℝ)^n)).trans_eq ?_
  have hq : 0 < Real.sqrt (Fintype.card K) := by positivity
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]

end
end OddGoldbach.Critical

end CriticalRoots

section CriticalCorrelations

/-!
# 一次差分后的主项和相撞误差

固定保留的剩余域。坏增量仅有根数平方乘以一个纤维的大小，
在这些增量上用平凡上界。在其余增量上，根集无重叠，
从而可以调用层数更少、根数加倍的估计。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {φ : Poly →+ K}
  {S : Finset K} {n m : ℕ} {M : Poly} {F G : Poly → ℂ} {q E : ℝ}

/-- 相撞概率以剩余域大小的任一下界 q 表示。 -/
theorem collision_bound (hφ : FullWindow φ m) (S : Finset K) (hq : 0 < q)
    (hc : q ≤ Fintype.card K) :
    (((vectors m).filter fun h => φ h ∈ collisions S).card:ℝ) ≤
      (𝓺:ℝ)^m * ((S.card:ℝ)^2/q) := by
  apply (hφ.hits_le (collisions_card S)).trans
  rw [Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (sq_nonneg _) hq hc) (by positivity)

/-- 给定所有好增量上的一个共同估计，计算全部相关和的代价。 -/
theorem corr_mass (hf : Bounded G) (hφ : FullWindow (shiftMap φ M) m)
    (hq : 0 < q) (hc : q ≤ Fintype.card K) (he : 0 ≤ E)
    (hgood : ∀ t : Poly, φ t ∉ collisions S →
      ‖∑ x ∈ vectors n, corr t G x * rootChar (doubled S (φ t)) (φ x)‖ ≤ (𝓺:ℝ)^n*E) :
    ∑ h ∈ vectors m,
      ‖∑ x ∈ vectors n, corr (M*h) (fun x => G x * rootChar S (φ x)) x‖ ≤
      (𝓺:ℝ)^m * ((𝓺:ℝ)^n * (E+(S.card:ℝ)^2/q)) := by
  let H (x : Poly) := rootChar S (φ x)
  have hb : Bounded (fun x => G x * H x) := hf.mul (fun _ => rootChar_bound _ _)
  let T := collisions S
  let ψ := shiftMap φ M
  calc
    _ ≤ ∑ h ∈ vectors m, ((𝓺:ℝ)^n*E + if ψ h ∈ T then (𝓺:ℝ)^n else 0) := by
      apply sum_le_sum
      intro h _
      by_cases hbad : φ (M*h) ∈ collisions S
      · rw [ite_eq_left (show ψ h ∈ T from hbad)]
        exact ((hb.corr_bound (M*h)).sum_le n).trans
          (le_add_of_nonneg_left (by positivity))
      · rw [ite_eq_right (show ψ h ∉ T from hbad),add_zero]
        simp_rw [corr_mul,rootChar_corr hbad]
        exact hgood _ hbad
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_vectors,← sum_filter,
        sum_const,nsmul_eq_mul,Nat.cast_pow]
      have h₁ := collision_bound hφ S hq hc
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₁
        (show 0 ≤ (𝓺:ℝ)^n by positivity))).trans_eq ?_
      ring

/-- 消去一层周期因子时把好增量估计和相撞概率相加，再开平方根。 -/
theorem root_difference (hm : Usable φ n M) (hp : Period M F)
    (hf : Bounded F) (hg : Bounded G)
    (hq : 0 < q) (hc : q ≤ Fintype.card K) (he : 0 ≤ E)
    (hgood : ∀ t : Poly, φ t ∉ collisions S →
      ‖∑ x ∈ vectors n, corr t G x * rootChar (doubled S (φ t)) (φ x)‖ ≤ (𝓺:ℝ)^n*E) :
    ‖∑ x ∈ vectors n, F x * (G x * rootChar S (φ x))‖ ≤
      (𝓺:ℝ)^n * Real.sqrt (E+(S.card:ℝ)^2/q) := by
  obtain ⟨m,ha,hφ⟩ := hm
  apply difference_bound (Real.sqrt_nonneg _) hp hf _ ha
  rw [Real.sq_sqrt (by positivity : 0 ≤ E+(S.card:ℝ)^2/q)]
  exact corr_mass hg hφ hq hc he hgood

end
end OddGoldbach.Critical

end CriticalCorrelations

section CriticalVdc

/-!
# 对全部短周期进行子群差分

若保留剩余域大小不少于 B 的二的 k+1 次幂次方，
则移除 k 层周期后，字符和的归一化模长至多为 3r/B，
其中 r 是保留的互异根数。在每次递归时把 B 换成 B²，
因此不需要嵌套根式的渐近估计。乘上加性特征只需一次额外的差分。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {B q : ℝ} {k n : ℕ}

/-- 初始预算足够时，每步都允许把节省的尺度平方。 -/
theorem room_square (hb : 1 ≤ B) (hq : B^(2^(k+1) : ℕ) ≤ q) : B^2 ≤ q :=
  (pow_le_pow_right₀ hb (show (2:ℕ) ≤ 2^(k+1) from
    (show (2:ℕ) = 2^1 by norm_num).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega)))).trans hq

/-- 相关和中根数加倍和相撞误差的总损失在开平方后仍受 3r 控制。 -/
theorem gain_square {r : ℝ} (hr : 1 ≤ r) (hb : 0 < B) (hq : B^2 ≤ q) :
    Real.sqrt (3*(2*r)/B^2+r^2/q) ≤ 3*r/B := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  rw [div_pow]
  have hh := div_le_div_of_nonneg_left (sq_nonneg r) (sq_pos_of_pos hb) hq
  apply (add_le_add le_rfl hh).trans
  rw [← add_div]
  have hh' := mul_nonneg (show 0 ≤ r by linarith) (show 0 ≤ r-1 by linarith)
  exact div_le_div_of_nonneg_right (by nlinarith only [hr,hh']) (sq_nonneg _)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {φ : Poly →+ K}
  {S : Finset K} {M : Poly} {F G : Poly → ℂ}

/-- 一步归纳，主因子可为常数或一个周期，余下因子只要求差分后的估计。 -/
theorem root_step (hm : Usable φ n M) (hp : Period M F) (hf : Bounded F)
    (hg : Bounded G) (hs : S.Nonempty) (hb : 0 < B)
    (hq : B^2 ≤ (Fintype.card K:ℝ))
    (hgood : ∀ t : Poly, φ t ∉ collisions S →
      ‖∑ x ∈ vectors n, corr t G x * rootChar (doubled S (φ t)) (φ x)‖ ≤
        (𝓺:ℝ)^n * (3*((doubled S (φ t)).card:ℝ)/B^2)) :
    ‖∑ x ∈ vectors n, F x * (G x * rootChar S (φ x))‖ ≤ (𝓺:ℝ)^n * (3*(S.card:ℝ)/B) := by
  have hu : (1:ℝ) ≤ S.card := by exact_mod_cast card_pos.mpr hs
  have he : 0 ≤ 3*(2*(S.card:ℝ))/B^2 := by positivity
  refine (root_difference hm hp hf hg (show 0 < (Fintype.card K : ℝ) by positivity)
    le_rfl he ?_).trans (mul_le_mul_of_nonneg_left (gain_square hu hb hq) (by positivity))
  intro t ht
  simpa only [doubled_card ht,Nat.cast_mul,Nat.cast_ofNat] using hgood t ht

variable [CharP K 𝓹]

/-- k 层短周期情形。 -/
theorem Layers.cancel (hf : Layers φ n k F) (hφ : FullWindow φ n)
    (hs : S.Nonempty) (hb : 1 ≤ B) (hq : B^(2^(k+1) : ℕ) ≤ (Fintype.card K:ℝ)) :
    ‖∑ x ∈ vectors n, F x * rootChar S (φ x)‖ ≤ (𝓺:ℝ)^n * (3*(S.card:ℝ)/B) := by
  induction k generalizing F S B with
  | zero =>
    cases hf with
    | scalar c hc =>
      have hr := room_square hb hq
      have hb' : 0 < B := zero_lt_one.trans_le hb
      have hl : B ≤ Real.sqrt (Fintype.card K) :=
        (Real.le_sqrt hb'.le (Nat.cast_nonneg _)).mpr hr
      rw [← mul_sum,norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) hc).trans
      apply (rootChar_sum hs hφ).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hb' hl).trans
        (div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)) hb'.le)
  | succ k ih =>
    cases hf with
    | add hm hp hf hg =>
      simp_rw [mul_assoc]
      apply root_step hm hp hf hg.bounded hs (zero_lt_one.trans_le hb) (room_square hb hq)
      intro t ht
      have hq' : (B^2)^(2^(k+1) : ℕ) ≤ (Fintype.card K:ℝ) := by
        rw [← pow_mul,← pow_succ']
        exact hq
      exact ih (hg.corr_layers t) (doubled_nonempty hs _) (one_le_pow₀ hb) hq'

/-- 有加性相位时，用整个窗口差分一次即除去它。 -/
theorem Layers.cancel_phase (hf : Layers φ n k F) (hφ : FullWindow φ n)
    (hs : S.Nonempty) (f : Frequency)
    (hb : 1 ≤ B) (hq : B^(2^(k+2) : ℕ) ≤ (Fintype.card K:ℝ)) :
    ‖∑ x ∈ vectors n, phase f x * F x * rootChar S (φ x)‖ ≤
      (𝓺:ℝ)^n * (3*(S.card:ℝ)/B) := by
  have ht : Bounded (fun x => phase f x) := fun _ => (phase_norm _ _).le
  have ho : Bounded (fun _ : Poly => (1:ℂ)) := fun _ => by simp
  have hp : Period 1 (fun _ : Poly => (1:ℂ)) := fun _ _ _ => rfl
  have hh := root_step hφ.unit hp ho (ht.mul hf.bounded) hs
    (zero_lt_one.trans_le hb) (room_square (k := k+1) hb hq)
  simp only [one_mul] at hh
  apply hh
  intro t ht
  have hq' : (B^2)^(2^(k+1) : ℕ) ≤ (Fintype.card K:ℝ) := by
    rw [← pow_mul,← pow_succ']
    exact hq
  exact (hf.corr_phase_layers f t).cancel hφ (doubled_nonempty hs _) (one_le_pow₀ hb) hq'

end
end OddGoldbach.Critical

end CriticalVdc

section CriticalPrimeCharacter

/-!
# 从佩莱因子中保留一个简单素因子

一个仅出现一次且不整除平移步长的素因子，给出剩余域中
一个非零斜率的一次二次特征。它的斜率因子可以并入常数。
其余因子只需周期性，因而允许任意重数和零值。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {P Q D A L : Poly} {S : Finset Poly}

/-- 避开乘数的素因子仍是首一不可约多项式，且整除临界多项式。 -/
theorem avoid_info (hd : D ≠ 0) (hp : P ∈ FqtPellet.avoid D A) :
    P.Monic ∧ Irreducible P ∧ P ∣ D ∧ ¬P ∣ A := by
  obtain ⟨hP,hA⟩ := (mem_pellet_avoid hd).mp hp
  obtain ⟨hm,hi,hd⟩ := (mem_factors hd).mp hP
  exact ⟨hm,hi,hd,hA⟩

/-- 简单因子在整数重数记号中恰好为一。 -/
theorem pellet_simple (hd : D ≠ 0) (hp : P ∈ FqtPellet.avoid D A) (hs : ¬P^2 ∣ D) :
    FqtPellet.ord P D = 1 := by
  obtain ⟨hm,hi,hP,_⟩ := avoid_info hd hp
  have h := FqtPellet.ord_vp hd
    ((FqtBezoutUnitsAndProgressionAvgAux.mem_primes_iff hd).mpr ⟨hm,hi,hP⟩)
  have hh := FqtBezoutUnitsAndProgressionAvgAux.pow_dvd_iff_le_vp hm hi hd
  have h₁ := (hh 1).mp (by rwa [pow_one])
  have h₂ := (hh 2).not.mp hs
  omega

/-- 互异首一素因子两两互素。 -/
theorem primes_coprime (hp : P.Monic ∧ Irreducible P) (hq : Q.Monic ∧ Irreducible Q)
    (hne : P ≠ Q) : IsCoprime P Q :=
  hp.2.coprime_iff_not_dvd.mpr fun h => hne
    (eq_of_monic_of_associated hp.1 hq.1 (hp.2.associated_of_dvd hq.2 h))

/-- 一族互异素因子的次数总和不超过其倍式次数。 -/
theorem support_degree (hd : D ≠ 0)
    (hs : ∀ Q ∈ S, Q.Monic ∧ Irreducible Q ∧ Q ∣ D) :
    (∑ Q ∈ S, Q.natDegree) ≤ D.natDegree := by
  have hp (Q) (hQ : Q ∈ S) := (hs Q hQ).1
  have hdiv : (∏ Q ∈ S, Q) ∣ D := by
    refine prod_dvd_of_coprime ?_ (fun Q hQ => (hs Q hQ).2.2)
    intro P hP Q hQ hne
    exact primes_coprime ⟨hp P hP,(hs P hP).2.1⟩ ⟨hp Q hQ,(hs Q hQ).2.1⟩ hne
  rw [← natDegree_prod_of_monic S (fun Q => Q) hp]
  exact natDegree_le_of_dvd hdiv hd

/-- 在任意仿射剩余类上，原有周期仍然足够。 -/
theorem pelletPart_line (D : Poly) (c : Poly → Poly) (P z L : Poly) :
    Bounded (fun x => pelletPart D c P (z+L*x)) ∧
    Period P (fun x => pelletPart D c P (z+L*x)) := by
  refine ⟨fun _ => pelletPart_bound _ _ _ _,?_⟩
  intro x y hxy
  apply pelletPart_periodic
  rw [add_sub_add_left_eq_sub,← mul_sub]
  exact dvd_mul_of_dvd_right hxy _

/-- 二次特征提取一次函数的首项系数。 -/
theorem affine_root {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (u v x : K) (hu : u ≠ 0) :
    (quadraticChar K (-u*x+v) : ℂ) =
      (quadraticChar K (-u) : ℂ) * rootChar {v/u} x := by
  rw [rootChar,prod_singleton,← Int.cast_mul,← map_mul]
  have he : -u*x+v = -u*(x-v/u) := by field_simp; ring
  rw [he]

/-- 保留的简单因子化为一个剩余域根，其余非零斜率贡献常数。 -/
theorem one_root [Fact (Irreducible P)] [Fintype (AdjoinRoot P)] [DecidableEq (AdjoinRoot P)]
    (c : Poly → Poly) (z : Poly) (hs : FqtPellet.ord P D = 1) (hl : ¬P ∣ L) :
    ∃ (a : AdjoinRoot P) (u : ℂ), ‖u‖ ≤ 1 ∧
      ∀ x, pelletPart D c P (z+L*x) = u * rootChar {a} (atPrime P x) := by
  let π := AdjoinRoot.mk P
  have hL : π L ≠ 0 := fun h => hl (AdjoinRoot.mk_eq_zero.mp h)
  refine ⟨(π (c P)-π z)/π L,quadraticChar _ (-π L),?_,?_⟩
  · rw [quadraticChar_apply]
    unfold quadraticCharFun
    split_ifs <;> simp
  · intro x
    rw [pelletPart,hs,pow_one,eta_character,map_add (AdjoinRoot.mk P),
      map_neg (AdjoinRoot.mk P),map_add (AdjoinRoot.mk P),map_mul (AdjoinRoot.mk P)]
    change (quadraticChar _ (-(π z+π L*π x)+π (c P)) : ℂ) = _
    rw [show -(π z+π L*π x)+π (c P) = -π L*π x+(π (c P)-π z) by ring]
    exact affine_root _ _ _ hL

end
end OddGoldbach.Critical

end CriticalPrimeCharacter

section CriticalPelletLine

/-!
# 仿射剩余类上的行符号

固定同余类 z+Lx。若保留素因子 P 出现一次，就在第一条行中
只保留一个根，对其他素因子按次数分组。另一条行在 P 处没有贡献时，
整条行都可放入短周期乘积。
-/

open Polynomial hiding wronskian
open Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 一条固定乘数行在给定仿射剩余类上需要的条件。 -/
structure PelletLine (A C D z L : Poly) (n d k : ℕ) : Prop where
  monic : A.Monic
  coprime : IsCoprime C A
  critical : wronskian A C = D
  nonzero : D ≠ 0
  degree : ∀ x ∈ vectors n, monicAt C.natDegree (C-A*(z+L*x)^𝓹)
  short : ∀ Q ∈ FqtPellet.avoid D A, Q.natDegree ≤ d
  total : (∑ Q ∈ FqtPellet.avoid D A, Q.natDegree) ≤ k*d

variable {P A C D z L : Poly} {n d k : ℕ} {S : Finset Poly}

/-- 固定条件下的行符号。 -/
def rowSign (A C z L x : Poly) : ℂ := μ (C-A*(z+L*x)^𝓹)

/-- 逐点展开常数和局部因子，所有 x 共用同一个局部根选择。 -/
theorem PelletLine.expand (h : PelletLine A C D z L n d k) :
    ∃ c : Poly → Poly, ∀ x ∈ vectors n,
      rowSign A C z L x = (pelletSign A C D:ℂ) *
        ∏ Q ∈ FqtPellet.avoid D A, pelletPart D c Q (z+L*x) := by
  obtain ⟨c,hc⟩ := FqtPellet.good_exists h.nonzero A 0 C
  have hd := h.critical
  subst D
  exact ⟨c,fun x hx => pellet_translate h.monic h.coprime (h.degree _ hx) h.nonzero c hc⟩

/-- 只要不含保留素因子，任意局部子乘积都能分成 k 层。 -/
theorem PelletLine.layers (h : PelletLine A C D z L n d k)
    (hp : P.Monic ∧ Irreducible P) (hd : 0 < d) (hn : 2*d+P.natDegree ≤ n)
    (hs : S ⊆ FqtPellet.avoid D A) (hx : P ∉ S) (c : Poly → Poly) :
    Layers (atPrime P) n k (fun x => ∏ Q ∈ S, pelletPart D c Q (z+L*x)) := by
  apply grouped_layers hp.1.ne_zero hd hn _
    ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)).trans h.total)
    (fun Q x => pelletPart D c Q (z+L*x)) (fun Q _ => pelletPart_line _ _ _ _ _)
  intro Q hQ
  obtain ⟨hm,hi,_⟩ := avoid_info h.nonzero (hs hQ)
  exact ⟨hm,hi,primes_coprime ⟨hm,hi⟩ hp (by rintro rfl; contradiction),h.short _ (hs hQ)⟩

/-- 在 P 无贡献的那条行全部化为周期权。 -/
theorem PelletLine.other (h : PelletLine A C D z L n d k)
    (hp : P.Monic ∧ Irreducible P) (hd : 0 < d) (hn : 2*d+P.natDegree ≤ n)
    (hx : P ∉ FqtPellet.avoid D A) :
    ∃ G : Poly → ℂ, Layers (atPrime P) n k G ∧
      ∀ x ∈ vectors n, rowSign A C z L x = G x := by
  obtain ⟨c,hc⟩ := h.expand
  exact ⟨_,(h.layers hp hd hn (Subset.refl _) hx c).scale (pelletSign_bound A C D),hc⟩

/-- 在第一条行中保留 P 的简单根。 -/
theorem PelletLine.first [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    [DecidableEq (AdjoinRoot P)] (h : PelletLine A C D z L n d k)
    (hd : 0 < d) (hn : 2*d+P.natDegree ≤ n)
    (hp : P ∈ FqtPellet.avoid D A) (hs : ¬P^2 ∣ D) (hl : ¬P ∣ L) :
    ∃ (a : AdjoinRoot P) (G : Poly → ℂ), Layers (atPrime P) n k G ∧
      ∀ x ∈ vectors n, rowSign A C z L x = G x * rootChar {a} (atPrime P x) := by
  obtain ⟨hm,hi,_⟩ := avoid_info h.nonzero hp
  obtain ⟨c,hc⟩ := h.expand
  obtain ⟨a,u,hu,hline⟩ := one_root c z (pellet_simple h.nonzero hp hs) hl
  let T := FqtPellet.avoid D A
  have hG := h.layers ⟨hm,hi⟩ hd hn (erase_subset P T) (notMem_erase P T) c
  refine ⟨a,_,(hG.scale hu).scale (pelletSign_bound A C D),?_⟩
  intro x hx
  rw [hc x hx,← mul_prod_erase _ _ hp,hline]
  unfold T
  ring

end
end OddGoldbach.Critical

end CriticalPelletLine

section CriticalPairCancel

/-!
# 双行符号在单个剩余类上的消去

两条行中若有一个足够大的简单素因子仅出现在第一条行，
并且不整除平移步长，就可在对应的剩余域上保留一个根。
其余各项只有短周期。每条行所需的周期数分别计入参数 k 与 l。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {P A C D A' C' D' z L : Poly} {n d k l : ℕ} {B : ℝ}

/-- 含任意线性相位的双行莫比乌斯和。 -/
theorem pellet_cancel (h : PelletLine A C D z L n d k) (h' : PelletLine A' C' D' z L n d l)
    (hd : 0 < d) (hn : 2*d+P.natDegree ≤ n)
    (hp : P ∈ FqtPellet.avoid D A) (hs : ¬P^2 ∣ D) (hl : ¬P ∣ L)
    (hp' : P ∉ FqtPellet.avoid D' A') (f : Frequency)
    (hb : 1 ≤ B) (hq : B^(2^(k+l+2) : ℕ) ≤ (𝓺:ℝ)^P.natDegree) :
    ‖∑ x ∈ vectors n, phase f x * rowSign A C z L x * rowSign A' C' z L x‖ ≤
      (𝓺:ℝ)^n * (3/B) := by
  obtain ⟨hm,hi,_⟩ := avoid_info h.nonzero hp
  let : Fact (Irreducible P) := ⟨hi⟩
  let : Module.Finite (𝓚) (AdjoinRoot P) := hm.finite_adjoinRoot
  let : Finite (AdjoinRoot P) := Module.finite_of_finite (𝓚)
  let : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  let : CharP (AdjoinRoot P) 𝓹 :=
    ((algebraMap (𝓚) (AdjoinRoot P)).charP_iff_charP 𝓹).mp inferInstance
  obtain ⟨a,G,hG,hg⟩ := h.first hd hn hp hs hl
  obtain ⟨H,hH,hh⟩ := h'.other ⟨hm,hi⟩ hd hn hp'
  have hc : ((Fintype.card (AdjoinRoot P)):ℝ) = (𝓺:ℝ)^P.natDegree := by
    rw [← Nat.card_eq_fintype_card,OddGoldbach.Crt.rc hm,Nat.cast_pow]
  have hφ := full_atPrime hm.ne_zero (show P.natDegree ≤ n by omega)
  have h₁ := (hG.mul hH).cancel_phase hφ (singleton_nonempty a) f hb (hq.trans_eq hc.symm)
  rw [card_singleton,Nat.cast_one,mul_one] at h₁
  refine le_trans (le_of_eq (congrArg (fun w : ℂ => ‖w‖) ?_)) h₁
  apply sum_congr rfl
  intro x hx
  rw [hg x hx,hh x hx]
  ring

/-- 用整数长度 b 表示得到的指数节省。 -/
theorem pellet_cancel_pow (h : PelletLine A C D z L n d k) (h' : PelletLine A' C' D' z L n d l)
    (hd : 0 < d) (hn : 2*d+P.natDegree ≤ n)
    (hp : P ∈ FqtPellet.avoid D A) (hs : ¬P^2 ∣ D) (hl : ¬P ∣ L)
    (hp' : P ∉ FqtPellet.avoid D' A') (f : Frequency)
    {b : ℕ} (hq : b * 2^(k+l+2) ≤ P.natDegree) :
    ‖∑ x ∈ vectors n, phase f x * rowSign A C z L x * rowSign A' C' z L x‖ ≤
      (𝓺:ℝ)^n * (3/(𝓺:ℝ)^b) := by
  apply pellet_cancel h h' hd hn hp hs hl hp' f (one_le_pow₀ order_gt_one_real.le)
  rw [← pow_mul]
  exact pow_le_pow_right₀ order_gt_one_real.le hq

end
end OddGoldbach.Critical

end CriticalPairCancel

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalWeightedUnion in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalSmoothLine

/-!
# 平滑临界多项式所给的符号行

令 B 为行的分母，R 为移到分子中的新乘数。取平移步长 B R²。
平方自由性保证 W(B,CR) 在 B 和 R 的素因子处都是单位。
据此，佩莱公式中所有非常数的素因子正好来自 W(B,CR)，
无需把 R 的次数计入差分的周期预算。
-/

open Polynomial hiding wronskian
open Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {P B R C K B' R' C' K' z L : Poly} {c n d k l b : ℕ}

/-- 分母没有重根，且分子和分母互素时，临界多项式与分母互素。 -/
theorem critical_unit_left (hs : Squarefree B) (hc : IsCoprime B C) :
    IsCoprime B (wronskian B C) := by
  have h : IsCoprime B (derivative B) := PerfectField.separable_iff_squarefree.mpr hs
  rw [show wronskian B C = -(derivative B * C)+derivative C * B by
    unfold wronskian Polynomial.wronskian; ring]
  exact (h.mul_right hc).neg_right.add_mul_right_right _

/-- 分子中的因子 R 没有重根，且与其余两项互素时的相同结论。 -/
theorem critical_unit_right (hs : Squarefree R) (hb : IsCoprime R B) (hc : IsCoprime R C) :
    IsCoprime R (wronskian B (C*R)) := by
  have h : IsCoprime R (derivative R) := PerfectField.separable_iff_squarefree.mpr hs
  rw [show wronskian B (C*R) = B*C*derivative R + wronskian B C * R by
    unfold wronskian Polynomial.wronskian; rw [derivative_mul]; ring]
  exact ((hb.mul_right hc).mul_right h).add_mul_right_right _

/-- 在长度 c 的平移窗口中，所有平移后的分子保持首一与次数。 -/
theorem translate_monic {A z : Poly} (ha : A.Monic) (hc : C.Monic)
    (hd : A.natDegree+𝓹*c ≤ C.natDegree+(𝓹-1)) (hz : z ∈ vectors c) :
    monicAt C.natDegree (C-A*z^𝓹) := by
  rw [sub_eq_add_neg]
  apply monicAt_add ⟨hc,rfl⟩
  rw [degree_neg]
  by_cases h : z = 0
  · rw [h,zero_pow (char_pos.ne'),mul_zero,degree_zero]
    exact WithBot.bot_lt_coe _
  have he := short_degree hz h
  rw [degree_eq_natDegree (mul_ne_zero ha.ne_zero (pow_ne_zero _ h)),
    natDegree_mul ha.ne_zero (pow_ne_zero _ h),natDegree_pow]
  exact_mod_cast (show A.natDegree+𝓹*z.natDegree < C.natDegree by have hh := Nat.mul_le_mul_left 𝓹 (show z.natDegree+1 ≤ c from he); rw [mul_add,mul_one] at hh; have := char_pos; omega)

/-- 固定分母 B、乘数 R 与分子 C 的一条选定行的条件。 -/
structure SmoothLine (B R C K : Poly) (c d k : ℕ) : Prop where
  base : B.Monic
  mult : R.Monic
  num : C.Monic
  sqBase : Squarefree B
  sqMult : Squarefree R
  disjoint : IsCoprime B R
  coprime : IsCoprime C B
  separate : IsCoprime C R
  critical : wronskian B (C*R) = K
  nonzero : K ≠ 0
  smooth : smoothAt d K
  budget : K.natDegree ≤ k*d
  room : (B*R^(𝓹-1)).natDegree+𝓹*c ≤ C.natDegree+(𝓹-1)

/-- 平滑行的临界多项式与整个步长互素。 -/
theorem SmoothLine.unit (h : SmoothLine B R C K c d k) : IsCoprime K (B*R^(𝓹-1)) := by
  rw [← h.critical]
  exact ((critical_unit_left h.sqBase (h.coprime.symm.mul_right h.disjoint)).mul_left
    (critical_unit_right h.sqMult h.disjoint.symm h.separate.symm).pow_left).symm

/-- 佩莱公式中需要的素因子集恰为原始临界多项式的素支集。 -/
theorem SmoothLine.avoid (h : SmoothLine B R C K c d k) :
    FqtPellet.avoid (polar R*K) (B*R^(𝓹-1)) = factors K := by
  ext P
  unfold polar
  rw [mem_pellet_avoid (mul_ne_zero (pow_ne_zero (𝓹-2) h.mult.ne_zero) h.nonzero),
    mem_factors (mul_ne_zero (pow_ne_zero (𝓹-2) h.mult.ne_zero) h.nonzero),mem_factors h.nonzero]
  constructor
  · rintro ⟨⟨hm,hi,hp⟩,hn⟩
    refine ⟨hm,hi,(hi.prime.dvd_or_dvd hp).resolve_left fun he => hn ?_⟩
    exact dvd_mul_of_dvd_right (dvd_pow (hi.prime.dvd_of_dvd_pow he) char_pred_ne) _
  · rintro ⟨hm,hi,hp⟩
    exact ⟨⟨hm,hi,dvd_mul_of_dvd_right hp _⟩,
      hi.coprime_iff_not_dvd.mp (h.unit.of_isCoprime_of_dvd_left hp)⟩

/-- 在任意合法同余类上建立完整的佩莱行条件。 -/
theorem SmoothLine.line (h : SmoothLine B R C K c d k) (hz : z ∈ vectors c)
    (hl : L ≠ 0) (hn : L.natDegree+n ≤ c) :
    PelletLine (B*R^(𝓹-1)) C (polar R*K) z L n d k := by
  have hm := h.base.mul (h.mult.pow (𝓹-1))
  refine ⟨hm,h.coprime.mul_right h.separate.pow_right,
    by rw [wronskian_multiplier,h.critical],mul_ne_zero (pow_ne_zero (𝓹-2) h.mult.ne_zero) h.nonzero,?_,?_,?_⟩
  · intro x hx
    apply translate_monic hm h.num h.room
    exact vector_add hz (mem_vectors.mpr ((mem_vectors.mp ((vector_mul hl).mpr hx)).trans_le
      (by exact_mod_cast hn)))
  · rw [h.avoid]
    intro Q hQ
    obtain ⟨hm,hi,hp⟩ := (mem_factors h.nonzero).mp hQ
    exact h.smooth _ hm hi hp
  · rw [h.avoid]
    exact (support_degree h.nonzero fun _ hQ => (mem_factors h.nonzero).mp hQ).trans h.budget

/-- 一枚简单且不共享的大素因子即可消去两条平滑行的符号。 -/
theorem SmoothLine.cancel (h : SmoothLine B R C K c d k)
    (h' : SmoothLine B' R' C' K' c d l)
    (hz : z ∈ vectors c) (hl : L ≠ 0) (hn : L.natDegree+n ≤ c)
    (hd : 0 < d) (hw : 3*d ≤ n)
    (hp : P ∈ factors K) (hs : ¬P^2 ∣ K) (hut : ¬P ∣ L) (hp' : ¬P ∣ K')
    (hq : b * 2^(k+l+2) ≤ P.natDegree) (f : Frequency) :
    ‖∑ x ∈ vectors n, phase f x * rowSign (B*R^(𝓹-1)) C z L x *
      rowSign (B'*R'^(𝓹-1)) C' z L x‖ ≤ (𝓺:ℝ)^n * (3/(𝓺:ℝ)^b) := by
  obtain ⟨hm,hi,hpk⟩ := (mem_factors h.nonzero).mp hp
  have hdeg := h.smooth _ hm hi hpk
  apply pellet_cancel_pow (h.line hz hl hn) (h'.line hz hl hn) hd (by omega)
    _ _ hut _ f hq
  · rwa [h.avoid]
  · have hc : IsCoprime P R := (h.unit.of_isCoprime_of_dvd_left hpk).of_isCoprime_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_pow_self _ char_pred_ne) _)
    exact fun he => hs ((hc.pow_left.pow_right : IsCoprime (P^2) (polar R)).dvd_of_dvd_mul_left he)
  · rw [h'.avoid,mem_factors h'.nonzero]
    exact fun he => hp' he.2.2

end
end OddGoldbach.Critical

end CriticalSmoothLine

section CriticalPrimeBudget

/-!
# 度数预算中保留一枚简单素因子

把每个重数 e 至少为二的素因子按 ⌊e/2⌋ 计入最大平方因子的平方根。
不等式 e ≤ 3⌊e/2⌋ 表明这些重数消耗的总次数不超过平方根次数的三倍。
除去小素因子、与第二条行共享的素因子以及同余模数的素因子后，
若仍有剩余次数，就能在双行符号和中保留一枚独占的简单素因子。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {P K K' L B R C B' R' C' z : Poly} {t T b k l c d n : ℕ}

/-- 只按不同素因子计数的次数预算。 -/
def degreeMass (K : Poly) (U : Poly → Prop) : ℕ :=
  ∑ P ∈ (factors K).filter U, P.natDegree

/-- 次数不超过 t 的素因子占用的次数。 -/
def smallMass (K : Poly) (t : ℕ) : ℕ := degreeMass K (fun P => P.natDegree ≤ t)

/-- 与另一个多项式共享的素因子占用的次数。 -/
def commonMass (K L : Poly) : ℕ := degreeMass K (fun P => P ∣ L)

/-- 所有平方因子的平方根都不超过指定次数。 -/
def SquareBudget (K : Poly) (T : ℕ) : Prop :=
  ∀ Y : Poly, Y.Monic → Y^2 ∣ K → Y.natDegree ≤ T

/-- 与模数共享的次数不超过模数本身的次数。 -/
theorem commonMass_le (h : K ≠ 0) (hl : L ≠ 0) : commonMass K L ≤ L.natDegree := by
  apply support_degree hl
  intro P hp
  obtain ⟨hp,hl⟩ := mem_filter.mp hp
  obtain ⟨hm,hi,_⟩ := (mem_factors h).mp hp
  exact ⟨hm,hi,hl⟩

/-- 佩莱重数恰是整除幂次的上界。 -/
theorem order_dvd (h : K ≠ 0) (hp : P ∈ factors K) (e : ℕ) :
    P^e ∣ K ↔ e ≤ FqtPellet.ord P K := by
  obtain ⟨hm,hi,_⟩ := (mem_factors h).mp hp
  rw [FqtPellet.ord_vp h (by rwa [pellet_primes h])]
  exact FqtBezoutUnitsAndProgressionAvgAux.pow_dvd_iff_le_vp hm hi h e

/-- 多项式的次数按照素因子重数展开。 -/
theorem order_sum (h : K ≠ 0) :
    K.natDegree = ∑ P ∈ factors K, FqtPellet.ord P K * P.natDegree := by
  have he := congrArg Polynomial.natDegree (FqtPellet.factor_general h)
  rw [pellet_primes h,natDegree_C_mul (leadingCoeff_ne_zero.mpr h),
    natDegree_prod_of_monic _ _ (fun P hp => ((mem_factors h).mp hp).1.pow _)] at he
  simpa only [natDegree_pow] using he

/-- 取出所有素因子重数的一半，所得乘积的平方整除 K。 -/
theorem SquareBudget.half (ht : SquareBudget K T) (h : K ≠ 0) :
    (∑ P ∈ factors K, (FqtPellet.ord P K / 2)*P.natDegree) ≤ T := by
  let Y := fun P => P^(FqtPellet.ord P K / 2)
  have hm (P) (hp : P ∈ factors K) : (Y P).Monic := ((mem_factors h).mp hp).1.pow _
  have hd : (∏ P ∈ factors K, Y P)^2 ∣ K := by
    rw [← prod_pow]
    have he := FqtPellet.factor_general h
    rw [pellet_primes h] at he
    refine dvd_trans (prod_dvd_prod_of_dvd _ (fun P => P^FqtPellet.ord P K) ?_)
      (dvd_trans (dvd_mul_left _ _) (dvd_of_eq he.symm))
    intro P _
    rw [show (Y P)^2=P^(FqtPellet.ord P K / 2 * 2) by rw [pow_mul]]
    exact pow_dvd_pow _ (Nat.div_mul_le_self _ _)
  have hdeg := ht _ (monic_prod_of_monic _ _ hm) hd
  rw [natDegree_prod_of_monic _ _ hm] at hdeg
  simpa only [Y,natDegree_pow] using hdeg

/-- 当剩余次数为正时，取出一个不共享、不整除 L、重数为一的大素因子。 -/
theorem simple_prime (h : K ≠ 0) (hl : L ≠ 0) (ht : SquareBudget K T)
    (hb : 3*T+smallMass K t+commonMass K K'+L.natDegree < K.natDegree) :
    ∃ P ∈ factors K, ¬P^2 ∣ K ∧ ¬P ∣ L ∧ ¬P ∣ K' ∧ t < P.natDegree := by
  by_contra! hn
  apply (not_le_of_gt hb)
  calc
    K.natDegree ≤ 3*(∑ P ∈ factors K, (FqtPellet.ord P K / 2)*P.natDegree)+
        smallMass K t+commonMass K K'+commonMass K L := by
      rw [order_sum h,smallMass,commonMass,commonMass,degreeMass,degreeMass,degreeMass,
        sum_filter,sum_filter,sum_filter,mul_sum,← sum_add_distrib,← sum_add_distrib,
        ← sum_add_distrib]
      apply sum_le_sum
      intro P hp
      by_cases h₂ : P^2 ∣ K
      · have he := (order_dvd h hp 2).mp h₂
        have hw : FqtPellet.ord P K ≤ 3*(FqtPellet.ord P K/2) := by omega
        have he' := Nat.mul_le_mul_right P.natDegree hw
        rw [mul_assoc] at he'
        omega
      · have he := (order_dvd h hp 2).not.mp h₂
        have h₁ := (order_dvd h hp 1).mp (by rw [pow_one]; exact ((mem_factors h).mp hp).2.2)
        have hh := hn _ hp h₂
        rw [show FqtPellet.ord P K = 1 by omega,one_mul]
        split_ifs <;> first | omega | tauto
    _ ≤ _ := by
      have hh := ht.half h
      have he := commonMass_le h hl
      omega

/-- 封装次数条件后，双行消去不再需要指定保留的素因子。 -/
theorem SmoothLine.cancel_budget (h : SmoothLine B R C K c d k)
    (h' : SmoothLine B' R' C' K' c d l)
    (hz : z ∈ vectors c) (hl : L ≠ 0) (hn : L.natDegree+n ≤ c)
    (hd : 0 < d) (hw : 3*d ≤ n) (ht : SquareBudget K T)
    (hb : 3*T+smallMass K t+commonMass K K'+L.natDegree < K.natDegree)
    (hq : b * 2^(k+l+2) ≤ t) (f : Frequency) :
    ‖∑ x ∈ vectors n, phase f x * rowSign (B*R^(𝓹-1)) C z L x *
      rowSign (B'*R'^(𝓹-1)) C' z L x‖ ≤ (𝓺:ℝ)^n * (3/(𝓺:ℝ)^b) := by
  obtain ⟨P,hp,hs,hu,hp',ht'⟩ := simple_prime h.nonzero hl ht hb
  exact h.cancel h' hz hl hn hd hw hp hs hu hp' (hq.trans ht'.le) f

end
end OddGoldbach.Critical

end CriticalPrimeBudget

section CriticalWeightedUnion

/-!
# 用素因子的乘积权估计例外集

从每个例外样本抽取一组素因子。若这组素因子的权积至少为 a，
把样本按所取的组分类，再放大到所有子集，代价就是一个有限欧拉积。
这种论证只要求所抽取的小组有联合概率上界，无需全族独立。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 带乘积权和任意筛选条件的并集上界。 -/
theorem weighted_union {α ι : Type*} {S : Finset ι} {E : Finset α}
    {good : Finset ι → Prop} (hits : Finset ι → Finset α) (w ρ : ι → ℝ)
    {a b : ℝ} (hb : 0 ≤ b) (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ ρ i)
    (hbound : ∀ T ⊆ S, good T → ((hits T).card:ℝ) ≤ b*∏ i ∈ T, ρ i)
    (hex : ∀ x ∈ E, ∃ T ⊆ S, good T ∧ x ∈ hits T ∧ a ≤ ∏ i ∈ T, w i) :
    a * E.card ≤ b * ∏ i ∈ S, (1+w i*ρ i) := by
  let Z := S.powerset.filter good
  choose! t ht hg hh ha using hex
  have hz (x) (hx : x ∈ E) : t x ∈ Z := mem_filter.mpr ⟨mem_powerset.mpr (ht x hx),hg x hx⟩
  have hs (T : Finset ι) : (E.filter fun x => t x=T) ⊆ hits T := by
    intro x hx
    obtain ⟨hx',he⟩ := mem_filter.mp hx
    rw [← he]
    exact hh x hx'
  calc
    _ = ∑ _ ∈ E, a := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ x ∈ E, ∏ i ∈ t x, w i := sum_le_sum ha
    _ ≤ ∑ T ∈ Z, b * ∏ i ∈ T, w i*ρ i := by
      rw [← sum_fiberwise_of_maps_to (g := t) hz]
      apply sum_le_sum
      intro T hT
      obtain ⟨hT,hgT⟩ := mem_filter.mp hT
      have he := (Nat.cast_le (α := ℝ)).mpr (card_le_card (hs T))
      have hu := he.trans (hbound T (mem_powerset.mp hT) hgT)
      rw [sum_congr rfl (g := fun _ => ∏ i ∈ T, w i) (fun _ hx => by
        rw [(mem_filter.mp hx).2]),sum_const,nsmul_eq_mul,prod_mul_distrib,
        mul_left_comm b,mul_comm _ (∏ i ∈ T, w i)]
      exact mul_le_mul_of_nonneg_left hu (prod_nonneg fun i _ => hw i)
    _ ≤ _ := by
      rw [prod_one_add,mul_sum]
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      exact fun _ _ _ => mul_nonneg hb (prod_nonneg fun i _ => mul_nonneg (hw i) (hr i))

variable {S T : Finset Poly} {B K F : Poly} {n : ℕ}

/-- 素因子集合的公共性质。 -/
def PrimeFamily (S : Finset Poly) := ∀ P ∈ S, P.Monic ∧ Irreducible P

/-- 素因子集合的子集仍满足公共性质。 -/
theorem PrimeFamily.subset (hs : PrimeFamily S) (ht : T ⊆ S) : PrimeFamily T :=
  fun _ hp => hs _ (ht hp)

/-- 非零多项式的素因子支集。 -/
theorem factor_family (h : K ≠ 0) : PrimeFamily (factors K) := by
  intro P hp
  obtain ⟨hm,hi,_⟩ := (mem_factors h).mp hp
  exact ⟨hm,hi⟩

/-- 把所有低次素因子视为一个素因子族。 -/
theorem bounded_family (n : ℕ) : PrimeFamily (primeSet n) := by
  intro P hp
  obtain ⟨hm,hi,_⟩ := mem_primeSet.mp hp
  exact ⟨hm,hi⟩

/-- 互异素因子相乘的次数是各次数之和。 -/
theorem PrimeFamily.degree (hs : PrimeFamily S) :
    (∏ P ∈ S, P).natDegree = ∑ P ∈ S, P.natDegree :=
  natDegree_prod_of_monic _ _ (fun P hp => (hs P hp).1)

/-- 互异素因子的乘积无平方因子。 -/
theorem PrimeFamily.squarefree (hs : PrimeFamily S) : Squarefree (∏ P ∈ S, P) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert P S hn ih =>
    have hp := hs P (mem_insert_self P S)
    have ht := hs.subset (subset_insert _ _)
    have hc : IsCoprime P (∏ Q ∈ S, Q) := by
      exact IsCoprime.prod_right fun Q hQ =>
        primes_coprime hp (ht _ hQ) (fun he => hn (he.symm ▸ hQ))
    rw [prod_insert hn,squarefree_mul_iff]
    exact ⟨hc.isRelPrime,hp.2.squarefree,ih ht⟩

/-- 逐个整除给出乘积整除。 -/
theorem PrimeFamily.dvd (hs : PrimeFamily S) (hd : ∀ P ∈ S, P ∣ K) : (∏ P ∈ S, P) ∣ K := by
  apply prod_dvd_of_coprime _ hd
  intro P hP Q hQ hne
  exact primes_coprime (hs P hP) (hs Q hQ) hne

/-- 将模数范数的倒数写成逐素因子的权积。 -/
theorem PrimeFamily.recip (hs : PrimeFamily S) :
    (∏ P ∈ S, normRecip P) = 1 / (𝓺:ℝ)^(∏ P ∈ S, P).natDegree := by
  rw [hs.degree]
  simp only [normRecip,prod_div_distrib,prod_const_one,prod_pow_eq_pow_sum]

end
end OddGoldbach.Critical

end CriticalWeightedUnion

end
