import Conjectures.Goldbach.FfsumOdd.FieldAndSieve
import Conjectures.Goldbach.FfsumOdd.PelletWeights
import Conjectures.Goldbach.FfsumOdd.RegularData
import Conjectures.Goldbach.FfsumOdd.CriticalEnergy

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalTriPair in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalTriTest

/-!
# 三侧筛的统一接口

第一侧 X 允许使用较低的截断，另外两侧 Y、Z 检验所有低次素因子。
同一个素因子处若几个条件重叠，视为一个失败事件。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 三项同时要求粗糙时的截断筛多项式。 -/
def triWeight (y L : ℕ) (w : Finset Poly → ℝ) (A : Poly → Prop) (X Y Z : Poly) : ℝ :=
  ∑ T ∈ (primeSet y).powerset.filter (fun T => (∑ P ∈ T, P.natDegree) ≤ L),
    if (∀ P ∈ T, (A P ∧ P ∣ X) ∨ P ∣ Y ∨ P ∣ Z) then w T else 0

/-- 任意局部失败集合的生存概率乘积。 -/
def triMass (y : ℕ) (U : Tests) : ℝ := ∏ P ∈ primeSet y, (1-freq P (U P))

/-- 不含完全覆盖剩余域的素因子的三侧行。 -/
def TriLive (y : ℕ) (U : Tests) : Prop :=
  ∀ P ∈ primeSet y, (U P).ncard ≤ 3 ∧ (U P).ncard < 𝓺^P.natDegree

/-- 三侧行上的生存样本。 -/
def triSift (m y : ℕ) (U : Tests) :=
  (vectors m).filter (survives U (primeSet y))

end
end OddGoldbach.Critical

end CriticalTriTest

section CriticalCoset

/-!
# 有限同余类分解及消去接口

将每个窗口点唯一写成 z + Mx，其中 z 为低于模数次数的代表。
若某个筛条件由代表决定，则只需统计合格代表数，
再在每个同余类内分别使用带相位的消去上界。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {M : Poly} {c L : ℕ} {G : Poly → ℂ} {B : ℝ}

/-- 按一个非零模数的剩余类精确拆分窗口和。 -/
theorem split_classes (hm : M ≠ 0) (hd : M.natDegree ≤ c) (G : Poly → ℂ) :
    ∑ z ∈ vectors c, G z =
      ∑ z ∈ vectors M.natDegree, ∑ x ∈ vectors (c-M.natDegree), G (z+M*x) := by
  have he (x : Poly) : M*x ∈ vectors c ↔ x ∈ vectors (c-M.natDegree) := by
    rw [mem_vectors,mem_vectors,small_mul_iff hm hd]
  rw [← sum_product']
  symm
  apply sum_bij (fun t _ => t.1+M*t.2)
  · intro t ht
    obtain ⟨hz,hx⟩ := mem_product.mp ht
    exact vector_add (vector_raise hz hd) ((he _).mpr hx)
  · intro t ht u hu h
    have hdv : M ∣ t.1-u.1 := ⟨u.2-t.2,by linear_combination h⟩
    have h₁ := short_dvd_eq (mem_product.mp ht).1 (mem_product.mp hu).1 le_rfl hdv
    rw [h₁,add_right_inj] at h
    exact Prod.ext h₁ (mul_left_cancel₀ hm h)
  · intro y hy
    have hz := mem_vectors.mpr ((degree_mod_lt y hm).trans_le (degree_eq_natDegree hm).le)
    have hx : M*(y/M) ∈ vectors c := by
      rw [show M*(y/M)=y-y % M by linear_combination EuclideanDomain.mod_add_div y M]
      exact vector_sub hy (vector_raise hz hd)
    exact ⟨(y % M,y/M),mem_product.mpr ⟨hz,(he _).mp hx⟩,EuclideanDomain.mod_add_div y M⟩
  · exact fun _ _ => rfl

/-- 同余类和的归一化上界。 -/
def ClassBound (c L : ℕ) (G : Poly → ℂ) (B : ℝ) : Prop :=
  ∀ M : Poly, M ≠ 0 → M.natDegree ≤ L → ∀ z ∈ vectors M.natDegree,
    ‖∑ x ∈ vectors (c-M.natDegree), G (z+M*x)‖ ≤ (𝓺:ℝ)^(c-M.natDegree) * B

/-- 平凡模长估计在每个同余类上都可使用。 -/
theorem class_trivial (h : ∀ z, ‖G z‖ ≤ 1) (c L : ℕ) : ClassBound c L G 1 := by
  intro M _ _ z _
  refine (norm_sum_le _ _).trans ((sum_le_sum fun x _ => h (z+M*x)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_vectors,Nat.cast_pow]

/-- 对一个在同余类内固定的条件，所得上界只与合格的代表个数有关。 -/
theorem ClassBound.gate (h : ClassBound c L G B) (hm : M ≠ 0)
    (hd : M.natDegree ≤ L) (hc : L ≤ c) (P : Poly → Prop) [DecidablePred P]
    (hp : ∀ z x, P (z+M*x) ↔ P z) :
    ‖∑ z ∈ vectors c, if P z then G z else 0‖ ≤
      (((vectors M.natDegree).filter P).card:ℝ) * ((𝓺:ℝ)^(c-M.natDegree)*B) := by
  have he : (∑ z ∈ vectors c, if P z then G z else 0) =
      ∑ z ∈ (vectors M.natDegree).filter P, ∑ x ∈ vectors (c-M.natDegree), G (z+M*x) := by
    rw [split_classes hm (hd.trans hc),sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases hz : P z
    · simp only [hp,hz,ite_true]
    · simp only [hp,hz,ite_false,sum_const_zero]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  exact (sum_le_sum (fun z hz => h M hm hd z (mem_filter.mp hz).1)).trans_eq
    (by rw [sum_const,nsmul_eq_mul])

end
end OddGoldbach.Critical

end CriticalCoset

section CriticalTwoClasses

/-!
# 二次条件下的剩余类计数

一个二次式若线性项和二次项并非同时模素因子为零，
则任意三组解中有两组同余。对互异素因子同时实施这个条件时，
先固定一组可行解，再把各解编码为与固定解同余的素因子集合。
编码相同的两组解模全部素因子同余，从而在短窗口内完全相同。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {P A D U x y z : Poly} {S T : Finset Poly} {n : ℕ}

/-- 非恒定的二次式在素数模下至多有两组互不同余的解。 -/
theorem quadratic_three (hi : Irreducible P) (ha : ¬P ∣ A ∨ ¬P ∣ D)
    (hx : P ∣ U+D*x-A*x^2) (hy : P ∣ U+D*y-A*y^2) (hz : P ∣ U+D*z-A*z^2) :
    P ∣ x-y ∨ P ∣ x-z ∨ P ∣ y-z := by
  by_cases h₁ : P ∣ x-y
  · exact Or.inl h₁
  by_cases h₂ : P ∣ x-z
  · exact Or.inr (Or.inl h₂)
  right
  right
  have hxy : P ∣ D-A*(x+y) := by
    apply (Or.resolve_left _ h₁)
    apply hi.prime.dvd_or_dvd
    rw [show (x-y)*(D-A*(x+y))=U+D*x-A*x^2-(U+D*y-A*y^2) by ring]
    exact dvd_sub hx hy
  have hxz : P ∣ D-A*(x+z) := by
    apply (Or.resolve_left _ h₂)
    apply hi.prime.dvd_or_dvd
    rw [show (x-z)*(D-A*(x+z))=U+D*x-A*x^2-(U+D*z-A*z^2) by ring]
    exact dvd_sub hx hz
  have hn : ¬P ∣ A := by
    intro h
    exact (ha.resolve_left (not_not_intro h)) ((dvd_sub_left (dvd_mul_of_dvd_left h _)).mp hxy)
  apply (hi.prime.dvd_or_dvd _).resolve_left hn
  rw [show A*(y-z)=D-A*(x+z)-(D-A*(x+y)) by ring]
  exact dvd_sub hxz hxy

/-- 将每个解编码为与某个固定解同余的素因子集合。 -/
theorem two_classes (hs : PrimeFamily S) (ht : T ⊆ vectors n)
    (hn : n ≤ ∑ P ∈ S, P.natDegree)
    (h : ∀ P ∈ S, ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, P ∣ x-y ∨ P ∣ x-z ∨ P ∣ y-z) :
    T.card ≤ 2^S.card := by
  by_cases he : T.Nonempty
  · obtain ⟨x,hx⟩ := he
    rw [← card_powerset]
    apply card_le_card_of_injOn (fun y => S.filter fun P => P ∣ x-y)
    · exact fun _ _ => mem_powerset.mpr (filter_subset _ _)
    intro y hy z hz he
    apply short_dvd_eq (ht hy) (ht hz) (hn.trans_eq hs.degree.symm)
    apply hs.dvd
    intro P hp
    have hh : P ∣ x-y ↔ P ∣ x-z := by
      have iffMem := Finset.ext_iff.mp he P
      simpa only [mem_filter,hp,true_and] using iffMem
    rcases h P hp x hx y hy z hz with h₁|h₂|h₃
    · simpa only [sub_sub_sub_cancel_left] using dvd_sub (hh.mp h₁) h₁
    · simpa only [sub_sub_sub_cancel_left] using dvd_sub h₂ (hh.mpr h₂)
    · exact h₃
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    exact Nat.zero_le _

/-- 一枚大素因子上，特征次幂同余即可恢复短窗口中的相等。 -/
theorem two_cube_classes (hi : Irreducible P) (ht : T ⊆ vectors n)
    (hn : n ≤ P.natDegree)
    (h : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, P ∣ x^𝓹-y^𝓹 ∨ P ∣ x^𝓹-z^𝓹 ∨ P ∣ y^𝓹-z^𝓹) :
    T.card ≤ 2 := by
  by_cases he : T.Nonempty
  · obtain ⟨x,hx⟩ := he
    by_cases h₂ : ∃ y ∈ T, y ≠ x
    · obtain ⟨y,hy,hne⟩ := h₂
      have hsub : T ⊆ {x,y} := by
        intro z hz
        have hc (a b : Poly) (ha : a ∈ T) (hb : b ∈ T) (hd : P ∣ a^𝓹-b^𝓹) : a=b := by
          rw [← sub_pow_char] at hd
          exact short_dvd_eq (ht ha) (ht hb) hn (hi.prime.dvd_of_dvd_pow hd)
        rcases h x hx y hy z hz with h₁|h₂|h₃
        · exact (hne (hc x y hx hy h₁).symm).elim
        · rw [hc x z hx hz h₂]; simp
        · rw [hc y z hy hz h₃]; simp
      exact (card_le_card hsub).trans card_le_two
    push Not at h₂
    exact (card_le_one.mpr fun y hy z hz => (h₂ y hy).trans (h₂ z hz).symm).trans (by decide)
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    exact Nat.zero_le _

end
end OddGoldbach.Critical

end CriticalTwoClasses

section CriticalScreen

/-!
# 带符号的一侧筛权及双筛的代价

平移后第一项为 E(A+J D R² z³)，另一项为 J(C−E D R² z³)。
此处只把第一个值及总目标传给截断权，后者自动用差取出第二项。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 截断权与需要消去的第二项莫比乌斯符号。 -/
def screened (y L : ℕ) (w : Finset Poly → ℝ) (A B : Poly → Prop)
    (F E J D R X C z : Poly) : ℝ :=
  testWeight y L w A B F (E*(X+J*D*R^(𝓹-1)*z^𝓹)) * μ (C-E*D*R^(𝓹-1)*z^𝓹)

/-- 双筛展开需要的多项式损失。 -/
def screenCost (y : ℕ) : ℝ := ((y:ℝ)/euler 1)^8

/-- 双筛代价非负。 -/
theorem screenCost_nonneg (y : ℕ) : 0 ≤ screenCost y := by
  unfold screenCost
  exact Even.pow_nonneg (by decide : Even 8) _

/-- 有限欧拉积受双筛代价控制。 -/
theorem screenCost_bound {y : ℕ} (hy : 1 ≤ y) :
    (∏ P ∈ primeSet y, (1+8*normRecip P)) ≤ screenCost y := by
  simpa only [Nat.cast_ofNat,screenCost] using prime_charge_poly hy 8

end
end OddGoldbach.Critical

end CriticalScreen

section CriticalGates

/-!
# 两组筛条件在特征次幂平移上的余数个数

在一个素因子处，第一项 Y 要么为零要么等于 F。
把它们同时写成 Y(F−Y)=0，可直接利用二次式的三点结论。
行的斜率为单位且特征次幂同余可开特征次幂，故余数个数至多为二。
两组条件重叠的素因子仍然只需保留其中一组条件来计数。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {P Q F U E E' X X' z x y : Poly} {S T : Finset Poly} {A B : Poly → Prop}
  {a c L : ℕ} {G : Poly → ℂ} {r : ℝ}

/-- 单枚素因子上的左右二选一条件。 -/
def localGate (A B : Poly → Prop) (F Y P : Poly) : Prop :=
  (A P ∧ P ∣ Y) ∨ (B P ∧ P ∣ F-Y)

/-- 一个筛项中全部素因子的联合条件。 -/
def rowGate (A B : Poly → Prop) (F E X U : Poly) (T : Finset Poly) (z : Poly) : Prop :=
  ∀ P ∈ T, localGate A B F (E*(X+U*z^𝓹)) P

/-- 两项的公共条件。 -/
def bothGates (A B : Poly → Prop) (F E E' X X' U : Poly) (S T : Finset Poly)
    (z : Poly) : Prop :=
  rowGate A B F E X U S z ∧ rowGate A B F E' X' U T z

/-- 筛项只依赖局部剩余类。 -/
theorem localGate_congr {Y Y' : Poly} (hd : P ∣ Y-Y') :
    localGate A B F Y P ↔ localGate A B F Y' P := by
  have he {x y : Poly} (h : P ∣ x-y) : P ∣ x ↔ P ∣ y :=
    ⟨fun hx => (dvd_sub_right hx).mp h,fun hy => (dvd_sub_left hy).mp h⟩
  have hh : P ∣ F-Y'-(F-Y) := by rwa [sub_sub_sub_cancel_left]
  rw [localGate,localGate,he hd,he hh]

/-- 参数同余给出特征次幂平移后第一项的同余。 -/
theorem test_difference (E X U x y : Poly) :
    E*(X+U*x^𝓹)-E*(X+U*y^𝓹) = E*U*(x-y)^𝓹 := by
  rw [sub_pow_char]
  ring

/-- 两个筛项的并集乘积是公共周期。 -/
theorem rowGate_period (hs : ∀ P ∈ S, P ∣ Q) (A B : Poly → Prop) (F E X U z x : Poly) :
    rowGate A B F E X U S (z+Q*x) ↔ rowGate A B F E X U S z := by
  have hd (P) (hp : P ∈ S) : P ∣ E*(X+U*(z+Q*x)^𝓹)-E*(X+U*z^𝓹) := by
    rw [test_difference,add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_of_dvd_left (hs _ hp) _) char_pos.ne') _
  exact ⟨fun h P hp => (localGate_congr (hd P hp)).mp (h _ hp),
    fun h P hp => (localGate_congr (hd P hp)).mpr (h _ hp)⟩

/-- 通过单枚素因子检验的值都是 Y(F−Y) 的根。 -/
theorem localGate_quad {Y : Poly} (h : localGate A B F Y P) :
    P ∣ (0:Poly)+F*Y-1*Y^2 := by
  rw [show (0:Poly)+F*Y-1*Y^2=(F-Y)*Y by ring]
  exact h.elim (fun h => dvd_mul_of_dvd_right h.2 _) (fun h => dvd_mul_of_dvd_left h.2 _)

/-- 任意三个合格参数中有两个模该素因子同余。 -/
theorem localGate_three (hi : Irreducible P) (hc : IsCoprime P (E*U))
    (hx : localGate A B F (E*(X+U*x^𝓹)) P)
    (hy : localGate A B F (E*(X+U*y^𝓹)) P)
    (hz : localGate A B F (E*(X+U*z^𝓹)) P) :
    P ∣ x-y ∨ P ∣ x-z ∨ P ∣ y-z := by
  have he (a b : Poly) (h : P ∣ E*(X+U*a^𝓹)-E*(X+U*b^𝓹)) : P ∣ a-b := by
    rw [test_difference] at h
    exact hi.prime.dvd_of_dvd_pow (hc.dvd_of_dvd_mul_left h)
  have hh := quadratic_three hi (Or.inl (show ¬P ∣ 1 from fun h => hi.not_isUnit
    (isUnit_of_dvd_one h))) (localGate_quad hx) (localGate_quad hy) (localGate_quad hz)
  exact hh.imp (he _ _) (Or.imp (he _ _) (he _ _))

/-- 两个筛项同时通过的低次剩余类个数。 -/
theorem gates_card (hs : S ∪ T ⊆ primeSet a)
    (he : rough a (E*U)) (he' : rough a (E'*U)) (A B : Poly → Prop) (F X X' : Poly) :
    ((vectors (∏ P ∈ S ∪ T, P).natDegree).filter
      (bothGates A B F E E' X X' U S T)).card ≤ 2^(S ∪ T).card := by
  have hpr := (bounded_family a).subset hs
  apply two_classes hpr (filter_subset _ _) hpr.degree.le
  intro P hp x hx y hy z hz
  have hi := (hpr _ hp).2
  obtain ⟨_,hx₁,hx₂⟩ := mem_filter.mp hx
  obtain ⟨_,hy₁,hy₂⟩ := mem_filter.mp hy
  obtain ⟨_,hz₁,hz₂⟩ := mem_filter.mp hz
  have ha := hs hp
  rcases mem_union.mp hp with hp|hp
  · exact localGate_three hi (hi.coprime_iff_not_dvd.mpr (he P ha))
      (hx₁ _ hp) (hy₁ _ hp) (hz₁ _ hp)
  · exact localGate_three hi (hi.coprime_iff_not_dvd.mpr (he' P ha))
      (hx₂ _ hp) (hy₂ _ hp) (hz₂ _ hp)

end
end OddGoldbach.Critical

end CriticalGates

section CriticalTrio

/-!
# 三侧余数标签

同一行上的三个多项式是 A+ux、C₁−b₁x、C₂−b₂x。
第一方向 u 在筛素因子处是单位。另两方向即使不为单位，
由于分子分母互素也不能使整条行在某枚筛素因子处消失。
每个通过三侧失败检验的参数只需记录它落在三个根中的哪一个。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 记录第二次分组后的三条仿射函数。 -/
structure Trio where
  a : Poly
  c₁ : Poly
  c₂ : Poly
  u : Poly
  b₁ : Poly
  b₂ : Poly

/-- 三条仿射函数的准入条件。 -/
def Trio.ready (q : Trio) (y : ℕ) : Prop :=
  rough y q.u ∧ IsCoprime q.b₁ q.c₁ ∧ IsCoprime q.b₂ q.c₂

/-- 三侧失败检验的局部析取式。 -/
def Trio.localTest (q : Trio) (A : Poly → Prop) (P x : Poly) : Prop :=
  (A P ∧ P ∣ q.a+q.u*x) ∨ P ∣ q.c₁-q.b₁*x ∨ P ∣ q.c₂-q.b₂*x

/-- 给定索引集合时，三侧筛项的筛条件。 -/
def Trio.gate (q : Trio) (A : Poly → Prop) (M : Poly) (S : Finset Poly) (z : Poly) : Prop :=
  ∀ P ∈ S, q.localTest A P (M*z^𝓹)

/-- 在多个条件重合时，选择最左侧满足条件的标签。 -/
def Trio.tag (q : Trio) (P x : Poly) : Fin 3 :=
  if P ∣ q.a+q.u*x then 0 else if P ∣ q.c₁-q.b₁*x then 1 else 2

variable {P B C M x y : Poly} {a : ℕ} {q : Trio} {A : Poly → Prop}

/-- 第一方向的单位斜率给出唯一余数。 -/
theorem affine_same (hc : IsCoprime P B) (hx : P ∣ C+B*x) (hy : P ∣ C+B*y) :
    P ∣ x-y := by
  have hh := dvd_sub hx hy
  rw [add_sub_add_left_eq_sub,← mul_sub] at hh
  exact hc.dvd_of_dvd_mul_left hh

/-- 另外两个方向可由分子分母互素推出相同的唯一性。 -/
theorem affine_same_sub (hi : Irreducible P) (hc : IsCoprime B C)
    (hx : P ∣ C-B*x) (hy : P ∣ C-B*y) : P ∣ x-y := by
  have hu : IsCoprime P B := hi.coprime_iff_not_dvd.mpr fun hp =>
    hi.coprime_iff_not_dvd.mp (hc.of_isCoprime_of_dvd_left hp)
      ((dvd_sub_left (dvd_mul_of_dvd_left hp _)).mp hx)
  have hh := dvd_sub hy hx
  rw [sub_sub_sub_cancel_left,← mul_sub] at hh
  exact hu.dvd_of_dvd_mul_left hh

/-- 标签相同且都通过失败检验时，两点必同余。 -/
theorem Trio.same_tag (hq : q.ready a) (hp : P ∈ primeSet a)
    (hx : q.localTest A P x) (hy : q.localTest A P y)
    (he : q.tag P x = q.tag P y) : P ∣ x-y := by
  have hi := (mem_primeSet.mp hp).2.1
  unfold tag at he
  unfold localTest at hx hy
  by_cases h₁ : P ∣ q.a+q.u*x
  · have h₂ : P ∣ q.a+q.u*y := by
      by_contra hn
      simp only [h₁,hn,ite_true,ite_false] at he
      split at he <;> contradiction
    exact affine_same (hi.coprime_iff_not_dvd.mpr (hq.1 P hp)) h₁ h₂
  have h₂ : ¬P ∣ q.a+q.u*y := by
    intro hn
    simp only [h₁,hn,ite_true,ite_false] at he
    split at he <;> contradiction
  simp only [h₁,h₂,ite_false] at he
  by_cases h₃ : P ∣ q.c₁-q.b₁*x
  · have h₄ : P ∣ q.c₁-q.b₁*y := by
      by_contra hn
      simp only [h₃,hn,ite_true,ite_false] at he
      contradiction
    exact affine_same_sub hi hq.2.1 h₃ h₄
  have h₄ : ¬P ∣ q.c₁-q.b₁*y := by
    intro hn
    simp only [h₃,hn,ite_true,ite_false] at he
    contradiction
  simp only [h₁,h₂,h₃,h₄,and_false,false_or] at hx hy
  exact affine_same_sub hi hq.2.2 hx hy

/-- 乘数为单位时，可以从特征次幂平移的同余恢复参数的同余。 -/
theorem Trio.same_cube_tag (hq : q.ready a) (hm : rough a M) (hp : P ∈ primeSet a)
    (hx : q.localTest A P (M*x^𝓹)) (hy : q.localTest A P (M*y^𝓹))
    (he : q.tag P (M*x^𝓹) = q.tag P (M*y^𝓹)) : P ∣ x-y := by
  have hi := (mem_primeSet.mp hp).2.1
  have hh := same_tag hq hp hx hy he
  rw [← mul_sub,← sub_pow_char] at hh
  exact hi.prime.dvd_of_dvd_pow ((hi.coprime_iff_not_dvd.mpr (hm P hp)).dvd_of_dvd_mul_left hh)

/-- 参数同余时，三个局部整除条件均不变。 -/
theorem Trio.local_congr (q : Trio) (A : Poly → Prop) (hd : P ∣ x-y) :
    q.localTest A P x ↔ q.localTest A P y := by
  have ha (B C : Poly) : P ∣ C+B*x ↔ P ∣ C+B*y := by
    have hh : P ∣ C+B*x-(C+B*y) := by
      rw [add_sub_add_left_eq_sub,← mul_sub]
      exact dvd_mul_of_dvd_right hd _
    exact ⟨fun h => (dvd_sub_right h).mp hh,fun h => (dvd_sub_left h).mp hh⟩
  have hs (B C : Poly) : P ∣ C-B*x ↔ P ∣ C-B*y := by
    simpa only [neg_mul,sub_eq_add_neg] using ha (-B) C
  rw [localTest,localTest,ha,hs,hs]

/-- 取筛模数倍数作平移时的周期。 -/
theorem Trio.period (q : Trio) (A : Poly → Prop) (M : Poly)
    {S : Finset Poly} {Q : Poly} (hs : ∀ P ∈ S, P ∣ Q) (z x : Poly) :
    q.gate A M S (z+Q*x) ↔ q.gate A M S z := by
  have hd (P) (hp : P ∈ S) : P ∣ M*(z+Q*x)^𝓹-M*z^𝓹 := by
    rw [← mul_sub,← sub_pow_char,add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_of_dvd_left (hs _ hp) _) char_pos.ne') _
  exact ⟨fun h P hp => (q.local_congr A (hd P hp)).mp (h _ hp),
    fun h P hp => (q.local_congr A (hd P hp)).mpr (h _ hp)⟩

end
end OddGoldbach.Critical

end CriticalTrio

section CriticalScreenMass

/-!
# 两个截断筛项的总质量

按两组素因子的并集归类。并集每枚素因子容许至多两组余数。
对于给定并集，逐个筛项只需取其任意子集，合计至多四的并集基数次方。
因此总质量由局部权重八倍的欧拉积控制。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {y L : ℕ} {S T : Finset Poly}

/-- 单个截断筛项的全部索引。 -/
def screenRange (y L : ℕ) :=
  (primeSet y).powerset.filter (fun T => (∑ P ∈ T, P.natDegree) ≤ L)

/-- 两个筛项的并集仍只含低次素因子。 -/
theorem screenRange_union (hs : S ∈ screenRange y L) (ht : T ∈ screenRange y L) :
    S ∪ T ⊆ primeSet y :=
  union_subset (mem_powerset.mp (mem_filter.mp hs).1) (mem_powerset.mp (mem_filter.mp ht).1)

/-- 并集模数的次数不超过两倍截断。 -/
theorem screenRange_degree (hs : S ∈ screenRange y L) (ht : T ∈ screenRange y L) :
    (∏ P ∈ S ∪ T, P).natDegree ≤ 2*L := by
  rw [((bounded_family y).subset (screenRange_union hs ht)).degree,two_mul]
  apply le_trans _ (Nat.add_le_add (mem_filter.mp hs).2 (mem_filter.mp ht).2)
  rw [← sum_union_inter]
  exact Nat.le_add_right _ _

/-- 同一个并集下的索引对至多有四的集合大小次方个。 -/
theorem union_pairs (Z : Finset (Finset Poly)) (T : Finset Poly) :
    ((Z ×ˢ Z).filter fun p => p.1 ∪ p.2 = T).card ≤ 4^T.card := by
  have he : ((Z ×ˢ Z).filter fun p => p.1 ∪ p.2 = T) ⊆ T.powerset ×ˢ T.powerset := by
    intro p hp
    have hh := (mem_filter.mp hp).2
    rw [← hh]
    exact mem_product.mpr ⟨mem_powerset.mpr subset_union_left,mem_powerset.mpr subset_union_right⟩
  refine (card_le_card he).trans_eq ?_
  rw [card_product,card_powerset,← mul_pow,show 2*2 = (4:ℕ) by norm_num]

/-- 两侧联合筛的归一化总质量。 -/
theorem screen_mass (hy : 1 ≤ y) (L : ℕ) :
    (∑ S ∈ screenRange y L, ∑ T ∈ screenRange y L, ∏ P ∈ S ∪ T, 2*normRecip P) ≤
      screenCost y := by
  let Z := screenRange y L
  let f (p : Finset Poly × Finset Poly) := p.1 ∪ p.2
  have hm (p) (hp : p ∈ Z ×ˢ Z) : f p ∈ (primeSet y).powerset :=
    mem_powerset.mpr (screenRange_union (mem_product.mp hp).1 (mem_product.mp hp).2)
  refine le_trans ?_ (screenCost_bound hy)
  rw [prod_one_add,← sum_product',← sum_fiberwise_of_maps_to (g := f) hm]
  apply sum_le_sum
  intro T _
  have he (p) (hp : p ∈ (Z ×ˢ Z).filter fun p => f p = T) :
      (∏ P ∈ p.1 ∪ p.2, 2*normRecip P) = ∏ P ∈ T, 2*normRecip P := by
    rw [← (mem_filter.mp hp).2]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  have hc : ((((Z ×ˢ Z).filter fun p => f p = T).card):ℝ) ≤ (4:ℝ)^T.card := by
    exact_mod_cast union_pairs Z T
  refine (mul_le_mul_of_nonneg_right hc (prod_nonneg fun P _ => by
    have := recip_pos P; positivity)).trans_eq ?_
  rw [← prod_const (s := T),← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => by ring

end
end OddGoldbach.Critical

end CriticalScreenMass

section CriticalScreenGate

/-!
# 单对筛项的同余类上界

两个筛项在并集模数的每个同余类上均为常数。
由允许的余数个数和类内和上界，可把筛条件的损失恰写为逐素因子的权积。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {F U E E' X X' : Poly} {S T : Finset Poly} {A B : Poly → Prop}
  {y c L : ℕ} {G : Poly → ℂ} {r : ℝ}

/-- 联合筛条件以并集模数为周期。 -/
theorem both_period (A B : Poly → Prop) (F E E' X X' U : Poly) (S T : Finset Poly)
    (z x : Poly) :
    bothGates A B F E E' X X' U S T (z+(∏ P ∈ S ∪ T, P)*x) ↔
      bothGates A B F E E' X X' U S T z := by
  apply and_congr
  · exact rowGate_period (fun _ hp => dvd_prod_of_mem _ (mem_union_left _ hp)) _ _ _ _ _ _ _ _
  · exact rowGate_period (fun _ hp => dvd_prod_of_mem _ (mem_union_right _ hp)) _ _ _ _ _ _ _ _

/-- 固定两组素因子后带筛条件的上界。 -/
theorem ClassBound.gates (h : ClassBound c (2*L) G r) (hr : 0 ≤ r)
    (hc : 2*L ≤ c) (he : rough y (E*U)) (he' : rough y (E'*U))
    (hs : S ∈ screenRange y L) (ht : T ∈ screenRange y L)
    (A B : Poly → Prop) (F X X' : Poly) :
    ‖∑ z ∈ vectors c, if bothGates A B F E E' X X' U S T z then G z else 0‖ ≤
      ((𝓺:ℝ)^c*r) * ∏ P ∈ S ∪ T, 2*normRecip P := by
  let M := ∏ P ∈ S ∪ T, P
  have hpr := (bounded_family y).subset (screenRange_union hs ht)
  have hm : M ≠ 0 := hpr.squarefree.ne_zero
  have hd : M.natDegree ≤ 2*L := screenRange_degree hs ht
  have hcard : (((vectors M.natDegree).filter
      (bothGates A B F E E' X X' U S T)).card:ℝ) ≤ (2:ℝ)^(S ∪ T).card := by
    exact_mod_cast gates_card (screenRange_union hs ht) he he' A B F X X'
  refine (h.gate hm hd hc _ (both_period A B F E E' X X' U S T)).trans
    ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_)
  rw [prod_mul_distrib,prod_const,hpr.recip]
  have hw : (𝓺:ℝ)^(c-M.natDegree)*(𝓺:ℝ)^M.natDegree=(𝓺:ℝ)^c := by
    rw [← pow_add,Nat.sub_add_cancel (hd.trans hc)]
  change _ = _ * ((2:ℝ)^(S ∪ T).card * (1 / (𝓺:ℝ)^M.natDegree))
  rw [mul_one_div,← mul_div_assoc,eq_div_iff (by positivity)]
  linear_combination (2:ℝ)^(S ∪ T).card*r*hw

/-- 截断的整除权直接展开为全部筛项。 -/
theorem screen_expand (w : Finset Poly → ℝ) (A B : Poly → Prop)
    (F E X U z : Poly) (y L : ℕ) :
    (testWeight y L w A B F (E*(X+U*z^𝓹)):ℂ) =
      ∑ S ∈ screenRange y L, if rowGate A B F E X U S z then (w S:ℂ) else 0 := by
  unfold testWeight screenRange rowGate localGate
  simp only [Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_zero]
  apply sum_congr rfl
  intro S _
  congr!

/-- 两个单项系数的模长均不超一，故可从带筛上界中去掉。 -/
theorem gate_scale (G : Poly → ℂ) (P Q R : Poly → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred R] (heq : ∀ z, R z ↔ P z ∧ Q z)
    (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (c : ℕ) :
    ‖∑ z ∈ vectors c, G z * (if P z then (a:ℂ) else 0) * (if Q z then (b:ℂ) else 0)‖ ≤
      ‖∑ z ∈ vectors c, if R z then G z else 0‖ := by
  have he (z) : G z * (if P z then (a:ℂ) else 0) * (if Q z then (b:ℂ) else 0) =
      (if R z then G z else 0)*((a:ℂ)*b) := by
    by_cases hp : P z <;> by_cases hq : Q z <;> simp [heq,hp,hq,mul_assoc]
  rw [sum_congr rfl (fun z _ => he z),← sum_mul,norm_mul,norm_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _)
    ((mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul _))

end
end OddGoldbach.Critical

end CriticalScreenGate

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalTriPair in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalTriGates

/-!
# 两个三侧筛项的余数个数与总和

每个素因子上，在含它的两项中任选一项记录标签。
标签向量相同就意味着模并集乘积同余，故低次代表相等。
每枚素因子有三个标签，两个筛项交叠时仍然只需三个。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {q q' : Trio} {S T : Finset Poly} {M : Poly}
  {y c L : ℕ} {G : Poly → ℂ} {r : ℝ}

/-- 对两条行同时施加筛项。 -/
def jointGate (q q' : Trio) (A : Poly → Prop) (M : Poly) (S T : Finset Poly) (z : Poly) :=
  q.gate A M S z ∧ q'.gate A M T z

/-- 每枚素因子只记录第一条含有该素因子的行的标签。 -/
def jointTag (q q' : Trio) (M : Poly) (S T : Finset Poly) (z : Poly) :
    (P : ↥(S ∪ T)) → Fin 3 :=
  fun P => if P.val ∈ S then q.tag P.val (M*z^𝓹) else q'.tag P.val (M*z^𝓹)

/-- 合格的并集余数代表最多有三的并集大小次方个。 -/
theorem jointGate_card (hq : q.ready y) (hq' : q'.ready y) (hm : rough y M)
    (hs : S ∪ T ⊆ primeSet y) (A : Poly → Prop) :
    ((vectors (∏ P ∈ S ∪ T, P).natDegree).filter
      (jointGate q q' A M S T)).card ≤ 3^(S ∪ T).card := by
  have hf := (bounded_family y).subset hs
  have hu : (univ : Finset (↥(S ∪ T) → Fin 3)).card = 3^(S ∪ T).card := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  rw [← hu]
  apply card_le_card_of_injOn (jointTag q q' M S T) (fun _ _ => mem_univ _)
  intro x hx z hz he
  obtain ⟨hx,hx₁,hx₂⟩ := mem_filter.mp hx
  obtain ⟨hz,hz₁,hz₂⟩ := mem_filter.mp hz
  apply short_dvd_eq hx hz le_rfl
  apply hf.dvd
  intro P hp
  have hh := congrFun he ⟨P,hp⟩
  dsimp only [jointTag] at hh
  by_cases hP : P ∈ S
  · rw [ite_eq_left hP,ite_eq_left hP] at hh
    exact Trio.same_cube_tag hq hm (hs hp) (hx₁ _ hP) (hz₁ _ hP) hh
  · rw [ite_eq_right hP,ite_eq_right hP] at hh
    have ht := (mem_union.mp hp).resolve_left hP
    exact Trio.same_cube_tag hq' hm (hs hp) (hx₂ _ ht) (hz₂ _ ht) hh

/-- 乘上两个三侧筛项的总和。 -/
theorem ClassBound.tri_gates (h : ClassBound c (2*L) G r) (hr : 0 ≤ r)
    (hc : 2*L ≤ c) (hq : q.ready y) (hq' : q'.ready y) (hm : rough y M)
    (hs : S ∈ screenRange y L) (ht : T ∈ screenRange y L) (A : Poly → Prop) :
    ‖∑ z ∈ vectors c, if jointGate q q' A M S T z then G z else 0‖ ≤
      ((𝓺:ℝ)^c*r) * ∏ P ∈ S ∪ T, 3*normRecip P := by
  let D := ∏ P ∈ S ∪ T, P
  have hpr := (bounded_family y).subset (screenRange_union hs ht)
  have hd : D.natDegree ≤ 2*L := screenRange_degree hs ht
  have hcard : (((vectors D.natDegree).filter
      (jointGate q q' A M S T)).card:ℝ) ≤ (3:ℝ)^(S ∪ T).card := by
    exact_mod_cast jointGate_card hq hq' hm (screenRange_union hs ht) A
  have hp (z x) : jointGate q q' A M S T (z+D*x) ↔ jointGate q q' A M S T z :=
    and_congr (q.period A M (fun _ hp => dvd_prod_of_mem _ (mem_union_left _ hp)) z x)
      (q'.period A M (fun _ hp => dvd_prod_of_mem _ (mem_union_right _ hp)) z x)
  refine (h.gate hpr.squarefree.ne_zero hd hc _ hp).trans
    ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_)
  rw [prod_mul_distrib,prod_const,hpr.recip]
  have hw : (𝓺:ℝ)^(c-D.natDegree)*(𝓺:ℝ)^D.natDegree=(𝓺:ℝ)^c := by
    rw [← pow_add,Nat.sub_add_cancel (hd.trans hc)]
  change _ = _ * ((3:ℝ)^(S ∪ T).card * (1 / (𝓺:ℝ)^D.natDegree))
  rw [mul_one_div,← mul_div_assoc,eq_div_iff (by positivity)]
  linear_combination (3:ℝ)^(S ∪ T).card*r*hw

/-- 完整的三侧权重在特征次幂平移上展开。 -/
theorem tri_expand (q : Trio) (w : Finset Poly → ℝ) (A : Poly → Prop)
    (M z : Poly) (y L : ℕ) :
    (triWeight y L w A (q.a+q.u*(M*z^𝓹)) (q.c₁-q.b₁*(M*z^𝓹)) (q.c₂-q.b₂*(M*z^𝓹)):ℂ) =
      ∑ S ∈ screenRange y L, if q.gate A M S z then (w S:ℂ) else 0 := by
  unfold triWeight screenRange Trio.gate Trio.localTest
  simp only [Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_zero]
  apply sum_congr rfl
  intro S _
  congr!

end
end OddGoldbach.Critical

end CriticalTriGates

section CriticalScreenWeight

/-!
# 一般带同余类上界的和乘上双筛

先展开两个有限筛和，再对每对指标使用同余类估计与系数模长上界。
绝对值版本将所有筛权代以一，再利用同一估计的平凡情形。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {F U E E' X X' : Poly} {w : Finset Poly → ℝ} {A B : Poly → Prop}
  {y c L : ℕ} {G : Poly → ℂ} {r : ℝ}

/-- 同余类上界乘以双截断筛权，只付出多项式代价。 -/
theorem ClassBound.screens (h : ClassBound c (2*L) G r) (hr : 0 ≤ r)
    (hy : 1 ≤ y) (hc : 2*L ≤ c) (he : rough y (E*U)) (he' : rough y (E'*U))
    (hw : ∀ T, |w T| ≤ 1) (A B : Poly → Prop) (F X X' : Poly) :
    ‖∑ z ∈ vectors c, G z * (testWeight y L w A B F (E*(X+U*z^𝓹)):ℂ) *
      (testWeight y L w A B F (E'*(X'+U*z^𝓹)):ℂ)‖ ≤ (𝓺:ℝ)^c * screenCost y * r := by
  have h₀ (z : Poly) :
      G z * (testWeight y L w A B F (E*(X+U*z^𝓹)):ℂ) *
        (testWeight y L w A B F (E'*(X'+U*z^𝓹)):ℂ) =
      ∑ S ∈ screenRange y L, ∑ T ∈ screenRange y L,
        G z * (if rowGate A B F E X U S z then (w S:ℂ) else 0) *
          (if rowGate A B F E' X' U T z then (w T:ℂ) else 0) := by
    rw [screen_expand,screen_expand,mul_sum (a := G z),sum_mul]
    simp_rw [mul_sum]
  rw [sum_congr rfl (fun z _ => h₀ z),sum_comm,mul_right_comm]
  simp_rw [sum_comm (s := vectors c) (t := screenRange y L)]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (screen_mass hy L) (by positivity)))
  rw [mul_sum]
  apply sum_le_sum
  intro S hs
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro T ht
  refine le_trans ?_ (h.gates hr hc he he' hs ht A B F X X')
  exact gate_scale G (rowGate A B F E X U S) (rowGate A B F E' X' U T)
    (bothGates A B F E E' X X' U S T) (fun _ => Iff.rfl) _ _ (hw S) (hw T) c

/-- 将每个权替换成一，逐点控制截断筛权的绝对值。 -/
theorem screen_majorant (y L : ℕ) (hw : ∀ T, |w T| ≤ 1)
    (A B : Poly → Prop) (F X : Poly) :
    |testWeight y L w A B F X| ≤ testWeight y L (fun _ => 1) A B F X := by
  unfold testWeight
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro T _
  split <;> simp [hw]

/-- 两个筛权绝对值乘积的总质量。 -/
theorem screen_absolute (hy : 1 ≤ y) (hc : 2*L ≤ c)
    (he : rough y (E*U)) (he' : rough y (E'*U))
    (hw : ∀ T, |w T| ≤ 1) (A B : Poly → Prop) (F X X' : Poly) :
    ∑ z ∈ vectors c, |testWeight y L w A B F (E*(X+U*z^𝓹))| *
      |testWeight y L w A B F (E'*(X'+U*z^𝓹))| ≤ (𝓺:ℝ)^c * screenCost y := by
  have h := (class_trivial (G := fun _ => 1) (by simp) c (2*L)).screens zero_le_one
    hy hc he he' (w := fun _ => 1) (by simp) A B F X X'
  simp only [one_mul,mul_one,← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.norm_real,
    Real.norm_eq_abs] at h
  apply le_trans _ ((le_abs_self _).trans h)
  apply sum_le_sum
  intro z _
  have ha := screen_majorant y L hw A B F (E*(X+U*z^𝓹))
  have hb := screen_majorant y L hw A B F (E'*(X'+U*z^𝓹))
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

end
end OddGoldbach.Critical

end CriticalScreenWeight

section CriticalTriWeight

/-!
# 三侧筛乘积的代价

对两份三侧筛分组。每枚素因子属于至多四种选取状态，
局部标签有三种，故可使用十二倍的范数倒数欧拉积。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {q q' : Trio} {M : Poly} {y c L : ℕ} {G : Poly → ℂ}
  {r : ℝ} {w : Finset Poly → ℝ}

/-- 两份三侧筛的多项式代价。 -/
def triCost (y : ℕ) : ℝ := ((y:ℝ)/euler 1)^12

/-- 三侧筛的代价非负。 -/
theorem triCost_nonneg (y : ℕ) : 0 ≤ triCost y :=
  Even.pow_nonneg (by decide : Even 12) _

/-- 给定并集的指标对至多四的并集大小次方个。 -/
theorem tri_screen_mass (hy : 1 ≤ y) (L : ℕ) :
    (∑ S ∈ screenRange y L, ∑ T ∈ screenRange y L, ∏ P ∈ S ∪ T, 3*normRecip P) ≤
      triCost y := by
  let Z := screenRange y L
  let f (p : Finset Poly × Finset Poly) := p.1 ∪ p.2
  have hm (p) (hp : p ∈ Z ×ˢ Z) : f p ∈ (primeSet y).powerset :=
    mem_powerset.mpr (screenRange_union (mem_product.mp hp).1 (mem_product.mp hp).2)
  have hcharge := prime_charge_poly hy 12
  rw [Nat.cast_ofNat] at hcharge
  refine le_trans ?_ hcharge
  rw [prod_one_add,← sum_product',← sum_fiberwise_of_maps_to (g := f) hm]
  apply sum_le_sum
  intro T _
  have he (p) (hp : p ∈ (Z ×ˢ Z).filter fun p => f p = T) :
      (∏ P ∈ p.1 ∪ p.2, 3*normRecip P) = ∏ P ∈ T, 3*normRecip P := by
    rw [← (mem_filter.mp hp).2]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  have hc : ((((Z ×ˢ Z).filter fun p => f p = T).card):ℝ) ≤ (4:ℝ)^T.card := by
    exact_mod_cast union_pairs Z T
  refine (mul_le_mul_of_nonneg_right hc (prod_nonneg fun P _ => by
    have := recip_pos P; positivity)).trans_eq ?_
  rw [← prod_const (s := T),← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => by ring


/-- 按特征次幂平移取值的三侧筛权。 -/
def Trio.weight (q : Trio) (y L : ℕ) (w : Finset Poly → ℝ) (A : Poly → Prop)
    (M z : Poly) :=
  triWeight y L w A (q.a+q.u*(M*z^𝓹)) (q.c₁-q.b₁*(M*z^𝓹)) (q.c₂-q.b₂*(M*z^𝓹))

/-- 带有一般类内上界的函数乘上两份三侧筛后的总界。 -/
theorem ClassBound.tri_screens (h : ClassBound c (2*L) G r) (hr : 0 ≤ r)
    (hy : 1 ≤ y) (hc : 2*L ≤ c) (hq : q.ready y) (hq' : q'.ready y) (hm : rough y M)
    (hw : ∀ T, |w T| ≤ 1) (A : Poly → Prop) :
    ‖∑ z ∈ vectors c, G z * (q.weight y L w A M z:ℂ) *
      (q'.weight y L w A M z:ℂ)‖ ≤ (𝓺:ℝ)^c * triCost y * r := by
  have h₀ (z : Poly) :
      G z * (q.weight y L w A M z:ℂ) * (q'.weight y L w A M z:ℂ) =
      ∑ S ∈ screenRange y L, ∑ T ∈ screenRange y L,
        G z * (if q.gate A M S z then (w S:ℂ) else 0) *
          (if q'.gate A M T z then (w T:ℂ) else 0) := by
    rw [Trio.weight,Trio.weight,tri_expand,tri_expand,mul_sum (a := G z),sum_mul]
    simp_rw [mul_sum]
  rw [sum_congr rfl (fun z _ => h₀ z),sum_comm,mul_right_comm]
  simp_rw [sum_comm (s := vectors c) (t := screenRange y L)]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (tri_screen_mass hy L) (by positivity)))
  rw [mul_sum]
  apply sum_le_sum
  intro S hs
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro T ht
  refine le_trans ?_ (h.tri_gates hr hc hq hq' hm hs ht A)
  exact gate_scale G (q.gate A M S) (q'.gate A M T)
    (jointGate q q' A M S T) (fun _ => Iff.rfl) _ _ (hw S) (hw T) c

/-- 任意一条三侧筛权的绝对和上界。 -/
theorem Trio.weight_absolute (hy : 1 ≤ y) (hc : 2*L ≤ c)
    (hq : q.ready y) (hm : rough y M) (hw : ∀ T, |w T| ≤ 1) (A : Poly → Prop) :
    ∑ z ∈ vectors c, |q.weight y L w A M z| ≤ (𝓺:ℝ)^c * (1+triCost y) := by
  have h := (class_trivial (G := fun _ => 1) (by simp) c (2*L)).tri_screens
    zero_le_one hy hc hq hq hm hw A
  simp only [one_mul,mul_one,← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.norm_real,
    Real.norm_eq_abs] at h
  have hs : (∑ _ ∈ vectors c, (1:ℝ)) = (𝓺:ℝ)^c := by
    rw [sum_const,nsmul_eq_mul,card_vectors,Nat.cast_pow,mul_one]
  rw [mul_add,mul_one]
  refine le_trans ?_ (add_le_add hs.le ((le_abs_self _).trans h))
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  generalize q.weight y L w A M z = x
  rw [← sq,← sq_abs]
  nlinarith [sq_nonneg (|x|-1)]

end
end OddGoldbach.Critical

end CriticalTriWeight

section CriticalRegular

/-!
# 两侧临界多项式的正则性总误差

各自舍去平方因子超标、小素因子超标、目标与第二侧共享次数超标的样本。
估计施加在完整行上，最后的条件允许只选取两个临界值都是相应单位的部分。
-/

open Polynomial hiding wronskian
open Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {F E J D R : Poly} {m T v b t : ℕ}

/-- 三项例外事件取并时可直接相加。 -/
theorem triple_count {α : Type*} [DecidableEq α] {S X Y Z : Finset α}
    {p q r a : ℝ} (ha : 0 ≤ a) (hx : a*X.card ≤ p) (hy : a*Y.card ≤ q)
    (hz : a*Z.card ≤ r) (hs : S ⊆ X ∪ Y ∪ Z) :
    a*S.card ≤ p+q+r := by
  have hu := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have hv : (S.card:ℝ) ≤ (X.card:ℝ)+Y.card+Z.card := by exact_mod_cast hu
  exact (mul_le_mul_of_nonneg_left hv ha).trans (by
    rw [mul_add,mul_add]
    exact add_le_add (add_le_add hx hy) hz)

/-- 将整数样本上界嵌入实数。 -/
theorem real_count {S : Finset Poly} {k : ℕ} (h : 𝓺^b*S.card ≤ 𝓺^m*k) :
    (𝓺:ℝ)^b*S.card ≤ (𝓺:ℝ)^m*(k:ℝ) := by exact_mod_cast h

/-- 以分母 E、J 和两个乘数 D、R 参数化的行正则性估计。 -/
theorem regular_count (he : E ≠ 0) (hj : J ≠ 0) (hd : D ≠ 0) (hr : R ≠ 0)
    (hf : F ≠ 0) (hv : 0 < v) (hfv : F.natDegree ≤ v^4)
    (hn : 5*(b+42*v) ≤ T) (ht : 1 ≤ t) (hm : 6*T ≤ m)
    (hw : D.natDegree+(𝓹-1)*R.natDegree+𝓹*T ≤ m) (hs : 2*(b*t) ≤ m) (A C : Poly) :
    (𝓺:ℝ)^b * ((vectors m).filter fun x =>
      let K := wronskian (E*D) ((C-E*x)*R)
      let H := wronskian (J*D) ((A+J*x)*R)
      K ≠ 0 ∧ IsCoprime K (E*D*R) ∧ IsCoprime H (J*D*R) ∧ ¬regular F K H T b t).card ≤
      (𝓺:ℝ)^m * regularCost F E D R C m T t := by
  have h₁ := (neg_crit_window he hd hr hw).square_budget (by omega) hm
    (neg_crit_degree E D R C)
  have h₂ := smallFailure_count (E*D) (C*R) (-(E*R)) ht hs
  have h₃ := (pos_crit_window hj hd hr hw).common_budget hf (by omega) hv hfv hn (A*R)
  have h₁' := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (order_pos)
    (show b ≤ T/3 by omega))).trans h₁
  rw [regularCost,mul_add,mul_add]
  refine triple_count (by positivity) (real_count h₁') h₂ (real_count h₃) ?_
  intro x hx
  obtain ⟨hx,hk,hc,hc',he'⟩ := mem_filter.mp hx
  rw [neg_crit] at hk hc
  rw [pos_crit] at hc'
  rw [neg_crit,pos_crit,regular] at he'
  push Not at he'
  have hf₁ := neg_crit_clean hc
  by_cases hsq : SquareBudget (linearCrit (E*D) (C*R) (-(E*R)) x) T
  · by_cases hsm : smallMass (linearCrit (E*D) (C*R) (-(E*R)) x) t ≤ b*t
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,pos_crit_clean hc',he' hsq hsm⟩)
    have hunit := hf₁.of_isCoprime_of_dvd_right
      (show E*D*(-(E*R)) ∣ E*D*R*(-(E*R)) from ⟨R,by ring⟩)
    exact mem_union_left _ (mem_union_right _
      (mem_filter.mpr ⟨hx,hk,hunit,lt_of_not_ge hsm⟩))
  exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,hf₁,hsq⟩))

end
end OddGoldbach.Critical

end CriticalRegular

section CriticalSignedClass

/-!
# 带相位的双行符号的类内上界

写 z=z₀+M x。原相位分成模长一的常数与 x 上的新线性相位。
只需第一行满足正则条件，且两行的公共临界次数不超过两倍截断。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {F B R C K B' R' C' K' H : Poly} {c L T d t b k l : ℕ}

/-- 限制在同余类内的平移相位。 -/
theorem phase_affine (f : Frequency) (z M x : Poly) :
    phase f (z+M*x) = phase f z * phase (f.comp (LinearMap.mul (𝓚) Poly M)) x :=
  phase_add _ _ _

/-- 双行符号乘积和一个线性相位。 -/
def signPair (A A' C C' : Poly) (f : Frequency) (z : Poly) : ℂ :=
  phase f z * (μ (C-A*z^𝓹):ℂ) * (μ (C'-A'*z^𝓹):ℂ)

/-- 正则条件及共享次数上界蕴含全部同余类内的符号和上界。 -/
theorem SmoothLine.class_bound (h : SmoothLine B R C K c d k)
    (h' : SmoothLine B' R' C' K' c d l)
    (hd : 0 < d) (hc : 3*d+2*L ≤ c) (hr : regular F K H T b t)
    (hp : commonMass K K' ≤ 2*T) (hk : 5*T+b*t+2*L < K.natDegree)
    (ht : b*2^(k+l+2) ≤ t) (f : Frequency) :
    ClassBound c (2*L) (signPair (B*R^(𝓹-1)) (B'*R'^(𝓹-1)) C C' f) (3/(𝓺:ℝ)^b) := by
  intro M hm hM z hz
  have hw : M.natDegree+(c-M.natDegree) ≤ c := by omega
  have h₁ : 3*T+smallMass K t+commonMass K K'+M.natDegree < K.natDegree := by
    have he := hr.2.1
    omega
  have he := h.cancel_budget h' (vector_raise hz (by omega)) hm hw hd (by omega)
    hr.1 h₁ ht (f.comp (LinearMap.mul (𝓚) Poly M))
  unfold rowSign at he
  simp only [signPair,phase_affine,mul_assoc]
  rw [← mul_sum,norm_mul,phase_norm,one_mul]
  simpa only [mul_assoc] using he

end
end OddGoldbach.Critical

end CriticalSignedClass

section CriticalRatio

/-!
# 两条有理函数的比值不可能是特征次幂

第二次分组中，两个分母的素因子都是大素因子且没有重数。
若比值的导数为零，那么交叉分子乘交叉分母的平方有零导数，
因而等于一个特征次幂。只整除一侧分母的大素因子由此必须在另一行
的分子上出现至少两次，违反起点处的排除条件。
-/

open Polynomial hiding wronskian
open Finset UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {P B C B' C' X Y : Poly} {t : ℕ}

/-- 只排除大素因子平方，不限制较小素因子的重数。 -/
def NoDouble (C : Poly) (t : ℕ) : Prop :=
  ∀ P : Poly, P.Monic → Irreducible P → t ≤ P.natDegree → ¬P^2 ∣ C

/-- 用于比较两条行的交叉朗斯基行列式。 -/
def comparison (B C B' C' : Poly) := wronskian (B*C') (B'*C)

/-- 若比值的导数为零，则在多项式环中清去分母后是一个完整特征次幂。 -/
theorem cube_ratio (he : wronskian X Y = 0) : ∃ Z : Poly, X*Y^(𝓹-1)=Z^𝓹 := by
  have hh : derivative (X*Y^(𝓹-1)) = 0 := by
    have ha : wronskian Y X = -wronskian X Y := by
      unfold wronskian Polynomial.wronskian
      ring
    rw [mul_comm,← polar_wronskian,ha,he,neg_zero,mul_zero]
  exact ⟨_,(root_contract hh).symm⟩

/-- 分母没有重数时，特征次整除至少在另一因子上留下二次整除。 -/
theorem cube_to_square (hi : Irreducible P) (hb : Squarefree B)
    (hp : P ∣ B) (hd : P^3 ∣ B*C') : P^2 ∣ C' := by
  obtain ⟨b,rfl⟩ := hp
  have hpb : ¬P ∣ b := by
    intro h
    exact hi.not_isUnit (hb _ (mul_dvd_mul_left P h))
  have hc : IsCoprime (P^2) b := (hi.coprime_iff_not_dvd.mpr hpb).pow_left
  rw [pow_succ',mul_assoc,mul_dvd_mul_iff_left hi.ne_zero] at hd
  exact hc.dvd_of_dvd_mul_left hd

/-- 比值导数为零迫使第一分母的每枚大素因子整除第二分母。 -/
theorem comparison_factor (hb : Squarefree B) (hc : IsCoprime B C)
    (hfree : NoDouble C' t) (he : comparison B C B' C' = 0)
    (hm : P.Monic) (hi : Irreducible P) (ht : t ≤ P.natDegree) (hp : P ∣ B) : P ∣ B' := by
  by_contra hn
  have hcop := ((hi.coprime_iff_not_dvd.mpr hn).mul_right
    (hc.of_isCoprime_of_dvd_left hp))
  obtain ⟨Z,hz⟩ := cube_ratio he
  have hpz : P ∣ Z := by
    apply hi.prime.dvd_of_dvd_pow (n := 𝓹)
    rw [← hz]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp _) _
  have hd : P^𝓹 ∣ B*C' := by
    apply (hcop.pow : IsCoprime (P^𝓹) ((B'*C)^(𝓹-1))).dvd_of_dvd_mul_right
    rw [hz]
    exact pow_dvd_pow_of_dvd hpz _
  exact hfree _ hm hi ht (cube_to_square hi hb hp ((pow_dvd_pow P char_ge).trans hd))

/-- 平方自由首一多项式等于互异素因子的乘积。 -/
theorem squarefree_product (hm : B.Monic) (hs : Squarefree B) :
    (∏ P ∈ factors B, P) = B := by
  have hn := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
  change (factors B).prod id = B
  rw [← prod_val,factors,Multiset.toFinset_val,hn.dedup,monic_factorization hm]

/-- 比值导数为零时的分母整除。 -/
theorem comparison_dvd (hm : B.Monic) (hs : Squarefree B) (hc : IsCoprime B C)
    (hb : rough t B) (hfree : NoDouble C' t) (he : comparison B C B' C' = 0) :
    B ∣ B' := by
  rw [← squarefree_product hm hs]
  apply (factor_family hm.ne_zero).dvd
  intro P hp
  obtain ⟨hm,hi,hd⟩ := (mem_factors hm.ne_zero).mp hp
  have ht : t < P.natDegree := lt_of_not_ge fun h => hb _ (mem_primeSet.mpr ⟨hm,hi,h⟩) hd
  exact comparison_factor hs hc hfree he hm hi ht.le hd

/-- 两条起点合格且分母不同的行给出非零比较多项式。 -/
theorem comparison_ne (hm : B.Monic) (hm' : B'.Monic) (hs : Squarefree B) (hs' : Squarefree B')
    (hc : IsCoprime B C) (hc' : IsCoprime B' C') (hb : rough t B) (hb' : rough t B')
    (hfree : NoDouble C t) (hfree' : NoDouble C' t) (hne : B ≠ B') :
    comparison B C B' C' ≠ 0 := by
  intro he
  have he' : comparison B' C' B C = 0 := by
    unfold comparison wronskian Polynomial.wronskian at *
    linear_combination -he
  exact hne (eq_of_monic_of_associated hm hm' (associated_of_dvd_dvd
    (comparison_dvd hm hs hc hb hfree' he) (comparison_dvd hm' hs' hc' hb' hfree he')))

end
end OddGoldbach.Critical

end CriticalRatio

section CriticalCandidate

/-!
# 共享大素因子的固定候选列表

乘数 D、R 仍然变化时，两条行的临界多项式也会变化。
但把每条行的临界多项式乘以另一行的分子分母之积后相减，
包含乘数导数的项全部消去，剩余比较多项式不依赖 D 或 R。
-/

open Polynomial hiding wronskian
open Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {P B C B' C' D R : Poly} {t : ℕ}

/-- 两个临界多项式中消去公共乘数的导数。 -/
theorem compare_identity (B C B' C' D R : Poly) :
    wronskian (B*D) (C*R) * (B'*C') - wronskian (B'*D) (C'*R) * (B*C) =
      D*R*comparison B C B' C' := by
  unfold comparison wronskian Polynomial.wronskian
  simp only [derivative_mul]
  ring

/-- 每枚共享素因子都在固定的候选列表中。 -/
theorem compare_divides (hc : IsCoprime (wronskian (B*D) (C*R)) (B*D*R))
    (hp : P ∣ wronskian (B*D) (C*R)) (hp' : P ∣ wronskian (B'*D) (C'*R)) :
    P ∣ comparison B C B' C' := by
  have hu := (hc.of_isCoprime_of_dvd_left hp).of_isCoprime_of_dvd_right
    (show D*R ∣ B*D*R from ⟨B,by ring⟩)
  apply hu.dvd_of_dvd_mul_left
  rw [← compare_identity]
  exact dvd_sub (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_left hp' _)

/-- 若临界值与分母互素，则整除分子的临界素因子也整除分子导数。 -/
theorem critical_dvd_derivative {U V : Poly} (hc : IsCoprime P U)
    (hp : P ∣ wronskian U V) (hv : P ∣ V) : P ∣ derivative V := by
  apply hc.dvd_of_dvd_mul_left
  exact (dvd_sub_left (dvd_mul_of_dvd_right hv _)).mp hp

/-- 排除起点的大平方后，临界多项式的大素因子不能整除起点分子。 -/
theorem critical_large_unit (hf : NoDouble C t) (hm : P.Monic) (hi : Irreducible P)
    (ht : t ≤ P.natDegree) (hc : IsCoprime (wronskian (B*D) (C*R)) (B*D*R))
    (hp : P ∣ wronskian (B*D) (C*R)) : IsCoprime P (B*(C*R)) := by
  have hu := hc.of_isCoprime_of_dvd_left hp
  have hbd := hu.of_isCoprime_of_dvd_right (dvd_mul_right (B*D) R)
  have hr := hu.of_isCoprime_of_dvd_right (dvd_mul_left R (B*D))
  have hcp : IsCoprime P C := by
    apply hi.coprime_iff_not_dvd.mpr
    intro hd
    have he := critical_dvd_derivative hbd hp (dvd_mul_of_dvd_left hd R)
    rw [derivative_mul] at he
    have hd' := hr.dvd_of_dvd_mul_right
      ((dvd_add_left (dvd_mul_of_dvd_left hd (derivative R))).mp he)
    exact hf P hm hi ht (square_dvd_of_dvd_derivative hi.squarefree hd hd')
  exact (hbd.of_isCoprime_of_dvd_right (dvd_mul_right B D)).mul_right (hcp.mul_right hr)

/-- 比较多项式的次数至多为两组分子分母的次数和。 -/
theorem comparison_degree (B C B' C' : Poly) :
    (comparison B C B' C').natDegree ≤ B.natDegree+C.natDegree+B'.natDegree+C'.natDegree := by
  have h₁ := natDegree_mul_le (p := B) (q := C')
  have h₂ := natDegree_mul_le (p := B') (q := C)
  have h₃ := natDegree_derivative_le (B*C')
  have h₄ := natDegree_derivative_le (B'*C)
  have h₅ := natDegree_mul_le (p := B*C') (q := derivative (B'*C))
  have h₆ := natDegree_mul_le (p := derivative (B*C')) (q := B'*C)
  unfold comparison wronskian Polynomial.wronskian
  exact (natDegree_sub_le _ _).trans (by omega)

end
end OddGoldbach.Critical

end CriticalCandidate

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalTriPair in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalDraw

/-!
# 逐个候选素因子控制乘数的选择数目

固定 R，令首一乘数 D 在一个次数层变化。
大素因子若不整除 BC R，则可取 Y³ 或 X Y³ 平移 D，
使 W(BD,CR) 至多在一个平移参数上被该素因子整除。
再对固定比较多项式的素因子求并。
-/

open Polynomial hiding wronskian
open Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {P B C B' C' D R : Poly} {t s : ℕ}

/-- 两个方向中至少一个有非零线性系数。 -/
theorem draw_live (hi : Irreducible P) (hc : IsCoprime P (B*(C*R))) :
    ∃ i : ℕ, i ≤ 1 ∧ IsCoprime P (wronskian (B*X^i) (C*R)) := by
  by_cases h : P ∣ wronskian B (C*R)
  · refine ⟨1,le_rfl,hi.coprime_iff_not_dvd.mpr ?_⟩
    rw [pow_one,show wronskian (B*X) (C*R)=X*wronskian B (C*R)-B*(C*R) by
      unfold wronskian Polynomial.wronskian
      rw [derivative_mul (f := B),derivative_X]
      ring]
    exact (dvd_sub_right (dvd_mul_of_dvd_right h _)).not.mpr (hi.coprime_iff_not_dvd.mp hc)
  exact ⟨0,by decide,by rw [pow_zero,mul_one]; exact hi.coprime_iff_not_dvd.mpr h⟩

/-- 关于分母乘数的特征次幂方向变化恰为线性。 -/
theorem draw_shift (B C R D V y : Poly) :
    wronskian (B*(D+V*y^𝓹)) (C*R) =
      wronskian (B*D) (C*R) + wronskian (B*V) (C*R)*y^𝓹 := by
  unfold wronskian Polynomial.wronskian
  simp only [map_add,derivative_mul,derivative_flat]
  ring

/-- 对给定大素因子，至多有三的 s 减 t 次方个可用乘数。 -/
theorem draw_count (hi : Irreducible P) (hc : IsCoprime P (B*(C*R)))
    (ht : t ≤ P.natDegree) (hs : 𝓹*t ≤ s) :
    𝓺^t * ((monics s).filter fun D => P ∣ wronskian (B*D) (C*R)).card ≤ 𝓺^s := by
  obtain ⟨i,hi',hiu⟩ := draw_live hi hc
  let gate := fun x => P ∣ wronskian (B*(X^s+x)) (C*R)
  have hsub : ((monics s).filter fun D => P ∣ wronskian (B*D) (C*R)).card ≤
      ((vectors s).filter gate).card := by
    apply card_le_card_of_injOn (fun D => D-X^s)
    · intro D hD
      obtain ⟨hd,hp⟩ := mem_filter.mp hD
      refine mem_filter.mpr ⟨mem_vectors.mpr (diff_degree (mem_monics.mp hd)
        ⟨monic_X_pow _,natDegree_X_pow _⟩),?_⟩
      unfold gate
      rwa [show (X:Poly)^s+(D-X^s)=D by abel]
    · exact fun _ _ _ _ he => sub_left_inj.mp he
  apply (Nat.mul_le_mul_left _ hsub).trans
  apply shift_unique _ (fun y => X^i*y^𝓹)
  · intro y hy
    simpa only [one_mul] using cube_step (V := 1) hy (show i ≤ 2 by omega)
      (by rw [natDegree_one]; omega : (1:Poly).natDegree+𝓹*t ≤ s)
  intro x _ y hy z hz hp hq
  unfold gate at hp hq
  rw [← add_assoc,draw_shift] at hp hq
  have he := dvd_sub hp hq
  rw [add_sub_add_left_eq_sub,← mul_sub,← sub_pow_char] at he
  exact short_dvd_eq hy hz ht (hi.prime.dvd_of_dvd_pow (hiu.dvd_of_dvd_mul_left he))

/-- 定义两条行在某枚大素因子处相交的事件。 -/
def largeMeet (K K' : Poly) (t : ℕ) : Prop :=
  ∃ P ∈ factors K, t ≤ P.natDegree ∧ P ∣ K'

/-- 对非退化行对，具有大共享素因子的乘数个数。 -/
theorem largeMeet_count (he : comparison B C B' C' ≠ 0) (hf : NoDouble C t)
    (hs : 𝓹*t ≤ s) (R : Poly) :
    𝓺^t * ((monics s).filter fun D =>
      let K := wronskian (B*D) (C*R)
      K ≠ 0 ∧ IsCoprime K (B*D*R) ∧ largeMeet K (wronskian (B'*D) (C'*R)) t).card ≤
      𝓺^s * (B.natDegree+C.natDegree+B'.natDegree+C'.natDegree) := by
  let S := (factors (comparison B C B' C')).filter fun P =>
    t ≤ P.natDegree ∧ IsCoprime P (B*(C*R))
  let A := fun P : Poly => (monics s).filter fun D => P ∣ wronskian (B*D) (C*R)
  have h₁ : S.card ≤ B.natDegree+C.natDegree+B'.natDegree+C'.natDegree :=
    (card_filter_le _ _).trans ((factors_card he).trans (comparison_degree _ _ _ _))
  refine le_trans (Nat.mul_le_mul_left _ (le_trans (card_le_card ?_) card_biUnion_le))
    (b := 𝓺^t * ∑ P ∈ S, (A P).card) ?_
  · intro D hD
    obtain ⟨hD,hk,hc,P,hp,ht,hp'⟩ := mem_filter.mp hD
    obtain ⟨hm,hi,hpk⟩ := (mem_factors hk).mp hp
    have hpf := compare_divides hc hpk hp'
    have hu := critical_large_unit hf hm hi ht hc hpk
    exact mem_biUnion.mpr ⟨P,mem_filter.mpr ⟨(mem_factors he).mpr ⟨hm,hi,hpf⟩,ht,hu⟩,
      mem_filter.mpr ⟨hD,hpk⟩⟩
  · rw [mul_sum]
    refine le_trans (b := ∑ _ ∈ S, 𝓺^s) (sum_le_sum ?_) ?_
    · intro P hp
      obtain ⟨hp,ht,hc⟩ := mem_filter.mp hp
      exact draw_count (factor_family he _ hp).2 hc ht hs
    · rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ h₁

end
end OddGoldbach.Critical

end CriticalDraw

section CriticalSingle

/-!
# 两条新行分组时所需的单侧正则条件

这里只在第二条分子上取临界多项式，故无须另一侧与目标的公共次数限制。
对固定两行，若没有共享大素因子，则全部公共次数已包含在小素因子预算中。
-/

open Polynomial hiding wronskian
open Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {E D R K K' C B B' C' : Poly} {m T b t c L d k l : ℕ}

/-- 单侧临界值的两项正则性。 -/
def regularOne (K : Poly) (T b t : ℕ) := SquareBudget K T ∧ smallMass K t ≤ b*t

/-- 单侧正则性损失。 -/
def singleCost (E D R C : Poly) (m T t : ℕ) : ℝ :=
  ((sentinelCap E D R C m+1+(T+1) : ℕ):ℝ) + ((t:ℝ)/euler 1)^𝓺

/-- 单侧正则性的整行计数。 -/
theorem regularOne_count (he : E ≠ 0) (hd : D ≠ 0) (hr : R ≠ 0)
    (hT : 0 < T) (hn : 3*b ≤ T) (ht : 1 ≤ t) (hm : 6*T ≤ m)
    (hw : D.natDegree+(𝓹-1)*R.natDegree+𝓹*T ≤ m) (hs : 2*(b*t) ≤ m) (C : Poly) :
    (𝓺:ℝ)^b * ((vectors m).filter fun x =>
      let K := wronskian (E*D) ((C-E*x)*R)
      K ≠ 0 ∧ IsCoprime K (E*D*R) ∧ ¬regularOne K T b t).card ≤
      (𝓺:ℝ)^m * singleCost E D R C m T t := by
  have h₁ := (neg_crit_window he hd hr hw).square_budget hT hm (neg_crit_degree E D R C)
  have h₂ := smallFailure_count (E*D) (C*R) (-(E*R)) ht hs
  have h₁' := real_count ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (order_pos)
    (show b ≤ T/3 by omega))).trans h₁)
  rw [singleCost,mul_add]
  refine le_trans ?_ (add_le_add h₁' h₂)
  rw [← mul_add,← Nat.cast_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Nat.cast_le.mpr
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  obtain ⟨hx,hk,hc,he'⟩ := mem_filter.mp hx
  rw [neg_crit] at hk hc
  rw [neg_crit,regularOne] at he'
  have hf₁ := neg_crit_clean hc
  by_cases hsq : SquareBudget (linearCrit (E*D) (C*R) (-(E*R)) x) T
  · have hunit := hf₁.of_isCoprime_of_dvd_right
      (show E*D*(-(E*R)) ∣ E*D*R*(-(E*R)) from ⟨R,by ring⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,hk,hunit,lt_of_not_ge fun h => he' ⟨hsq,h⟩⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨hx,hf₁,hsq⟩)

/-- 两行没有大公共素因子时，小素因子预算足以控制全部共享次数。 -/
theorem common_small (hp : ¬largeMeet K K' t) : commonMass K K' ≤ smallMass K t := by
  rw [commonMass,smallMass,degreeMass_eq,degreeMass_eq]
  apply sum_le_sum_of_subset
  intro P hP
  obtain ⟨hp',hd⟩ := mem_filter.mp hP
  exact mem_filter.mpr ⟨hp',le_of_not_ge fun h => hp ⟨P,hp',h,hd⟩⟩

/-- 只有第二侧符号留在双和内时的类内估计。 -/
theorem SmoothLine.single_class (h : SmoothLine B R C K c d k)
    (h' : SmoothLine B' R C' K' c d l)
    (hd : 0 < d) (hc : 3*d+2*L ≤ c) (hr : regularOne K T b t)
    (hp : ¬largeMeet K K' t) (hk : 3*T+2*(b*t)+2*L < K.natDegree)
    (ht : b*2^(k+l+2) ≤ t) (f : Frequency) :
    ClassBound c (2*L) (signPair (B*R^(𝓹-1)) (B'*R^(𝓹-1)) C C' f) (3/(𝓺:ℝ)^b) := by
  intro M hm hM z hz
  have hw : M.natDegree+(c-M.natDegree) ≤ c := by omega
  have h₁ : 3*T+smallMass K t+commonMass K K'+M.natDegree < K.natDegree := by
    have he := hr.2
    have hh := common_small hp
    omega
  have he := h.cancel_budget h' (vector_raise hz (by omega)) hm hw hd (by omega)
    hr.1 h₁ ht (f.comp (LinearMap.mul (𝓚) Poly M))
  unfold rowSign at he
  simp only [signPair,phase_affine,mul_assoc]
  rw [← mul_sum,norm_mul,phase_norm,one_mul]
  simpa only [mul_assoc] using he

end
end OddGoldbach.Critical

end CriticalSingle

section FFGroupEnergy

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical

variable {ι : Type*} {S : Finset ι} {E C : ι → Poly}
    {F J P R A : Poly} {v u Δ : ℕ}

variable {c : ℕ}

def powerPair (c : ℕ) (G H : Poly → ℝ) (f : Frequency) : ℝ :=
  ‖∑ z ∈ vectors c, phase f z * (G z:ℂ) * (H z:ℂ)‖

def packet (S : Finset ι) (u : ι → ℂ) (f : ι → Frequency) (G : ι → Poly → ℝ)
    (z : Poly) : ℂ := ∑ i ∈ S, u i * phase (f i) z * (G i z:ℂ)

theorem packet_energy {u : ι → ℂ} (hu : ∀ i ∈ S, ‖u i‖ ≤ 1) (f : ι → Frequency)
    (G : ι → Poly → ℝ) (c : ℕ) :
    ∑ z ∈ vectors c, ‖packet S u f G z‖^2 ≤
      ∑ i ∈ S, ∑ j ∈ S, powerPair c (G i) (G j) (f i-f j) := by
  let H := fun i j z => phase (f i-f j) z * (G i z:ℂ) * (G j z:ℂ)
  have he (z : Poly) : ((‖packet S u f G z‖^2 : ℝ):ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, u i * starRingEnd ℂ (u j) * H i j z := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    unfold packet
    rw [map_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [map_mul,Complex.conj_ofReal,H,phase_sub]
    ring
  have heq : ((∑ z ∈ vectors c, ‖packet S u f G z‖^2 : ℝ):ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, u i * starRingEnd ℂ (u j) * ∑ z ∈ vectors c, H i j z := by
    rw [Complex.ofReal_sum,sum_congr rfl (fun z _ => he z),sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm
  rw [← Real.norm_of_nonneg (show 0 ≤ ∑ z ∈ vectors c, ‖packet S u f G z‖^2 from
    sum_nonneg fun _ _ => sq_nonneg _),← Complex.norm_real,heq]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => (norm_sum_le _ _).trans
    (sum_le_sum fun j hj => ?_))
  rw [norm_mul,norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) (hu i hi)).trans (hu j hj))

theorem packet_cs {u : ι → ℂ} (hu : ∀ i ∈ S, ‖u i‖ ≤ 1)
    (f : ι → Frequency) (G : ι → Poly → ℝ) {W : Poly → ℂ}
    (hw : ∀ z ∈ vectors c, ‖W z‖ ≤ 1) :
    ‖∑ z ∈ vectors c, W z * packet S u f G z‖^2 ≤
      (𝓺:ℝ)^c * ∑ i ∈ S, ∑ j ∈ S, powerPair c (G i) (G j) (f i-f j) := by
  have h : ‖∑ z ∈ vectors c, W z * packet S u f G z‖ ≤ ∑ z ∈ vectors c, ‖packet S u f G z‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun z hz => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw z hz)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (sq_sum_le_card_mul_sum_sq.trans ?_)
  rw [card_vectors,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left (packet_energy hu f G c) (by positivity)


end Pick

end
end OddGoldbach

end FFGroupEnergy

section CriticalTriPair

/-!
# 三侧筛乘第二个分子的符号

在第二次分组中，第一个分子的符号对整组相同，
由柯西不等式消去后，每一行只剩第二个分子的莫比乌斯符号。
此处给出该双行内积在普通情形与例外情形的两种上界。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Pick

variable {q q' : Trio} {D R K K' : Poly} {w : Finset Poly → ℝ}
  {y L c d k l T b t : ℕ}

/-- 第二侧符号与完整三侧截断筛权的乘积。 -/
def Trio.signed (q : Trio) (y L : ℕ) (w : Finset Poly → ℝ) (A : Poly → Prop)
    (D R z : Poly) : ℝ :=
  q.weight y L w A (D*R^(𝓹-1)) z * μ (q.c₂-q.b₂*D*R^(𝓹-1)*z^𝓹)

/-- 乘数不含筛素因子时，特征次幂平移方向也不含筛素因子。 -/
theorem tri_rough (hd : rough y D) (hr : rough y R) : rough y (D*R^(𝓹-1)) := by
  exact hd.mul fun P hp h => hr P hp ((mem_primeSet.mp hp).2.1.prime.dvd_of_dvd_pow h)

/-- 两个带符号三侧筛项的内积，改写成适用于类内上界的形式。 -/
theorem Trio.inner (q q' : Trio) (D R : Poly) (y L c : ℕ)
    (w : Finset Poly → ℝ) (A : Poly → Prop) (f : Frequency) :
    powerPair c (q.signed y L w A D R) (q'.signed y L w A D R) f =
      ‖∑ z ∈ vectors c, signPair (q.b₂*D*R^(𝓹-1)) (q'.b₂*D*R^(𝓹-1)) q.c₂ q'.c₂ f z *
        (q.weight y L w A (D*R^(𝓹-1)) z:ℂ) * (q'.weight y L w A (D*R^(𝓹-1)) z:ℂ)‖ := by
  unfold powerPair
  apply congrArg (fun x : ℂ => ‖x‖)
  apply sum_congr rfl
  intro z _
  rw [signed,signed,signPair,Complex.ofReal_mul,Complex.ofReal_mul]
  ring

/-- 任何行对均满足的内积界。 -/
theorem tri_trivial (hy : 1 ≤ y) (hc : 2*L ≤ c)
    (hq : q.ready y) (hq' : q'.ready y) (hD : rough y D) (hR : rough y R)
    (hw : ∀ S, |w S| ≤ 1) (A : Poly → Prop) (f : Frequency) :
    powerPair c (q.signed y L w A D R) (q'.signed y L w A D R) f ≤ (𝓺:ℝ)^c * triCost y := by
  have hh (z : Poly) : ‖signPair (q.b₂*D*R^(𝓹-1)) (q'.b₂*D*R^(𝓹-1)) q.c₂ q'.c₂ f z‖ ≤ 1 := by
    simp only [signPair,norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (mu_le _) (mu_le _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [Trio.inner]
  simpa only [mul_one] using (class_trivial hh c (2*L)).tri_screens zero_le_one
    hy hc hq hq' (tri_rough hD hR) hw A

/-- 一般行对的筛后消去，无大共享根时给出指数节省。 -/
theorem tri_cancel (h : SmoothLine (q.b₂*D) R q.c₂ K c d k)
    (h' : SmoothLine (q'.b₂*D) R q'.c₂ K' c d l)
    (hd : 0 < d) (hc : 3*d+2*L ≤ c) (hr : regularOne K T b t)
    (hp : ¬largeMeet K K' t) (hk : 3*T+2*(b*t)+2*L < K.natDegree)
    (ht : b*2^(k+l+2) ≤ t) (hy : 1 ≤ y)
    (hq : q.ready y) (hq' : q'.ready y) (hD : rough y D) (hR : rough y R)
    (hw : ∀ S, |w S| ≤ 1) (A : Poly → Prop) (f : Frequency) :
    powerPair c (q.signed y L w A D R) (q'.signed y L w A D R) f ≤
      (𝓺:ℝ)^c * triCost y * (3/(𝓺:ℝ)^b) := by
  rw [Trio.inner]
  apply (h.single_class h' hd hc hr hp hk ht f).tri_screens
    (by positivity) hy (by omega) hq hq' (tri_rough hD hR) hw

end
end OddGoldbach.Critical

end CriticalTriPair

end
