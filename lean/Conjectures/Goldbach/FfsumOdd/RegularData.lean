import Conjectures.Goldbach.FfsumOdd.CriticalEnergy
import Conjectures.Goldbach.FfsumOdd.PelletWeights
import Conjectures.Goldbach.FfsumOdd.FieldAndSieve
import Conjectures.Goldbach.FfsumOdd.RoughTools

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalRegularData in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalPerturb

/-!
# 用窗口内的平移计数低概率事件

对每个样本点引入辅助参数 y，令平移后事件成立。固定 y 时，
整个窗口在平移下不变。固定样本点时，若成立的 y 很少，
交换两次求和就得到所需的小概率界。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {m n d h : ℕ} {L x y : Poly}

/-- 长窗口包含短窗口。 -/
theorem vector_raise (hx : x ∈ vectors n) (h : n ≤ m) : x ∈ vectors m :=
  mem_vectors.mpr ((mem_vectors.mp hx).trans_le (by exact_mod_cast h))

/-- 一个短倍数只能是零。 -/
theorem short_dvd_zero (hx : x ∈ vectors n) (h : n ≤ L.natDegree) (hd : L ∣ x) : x = 0 := by
  by_contra hn
  exact (short_degree hx hn).not_ge (h.trans (natDegree_le_of_dvd hd hn))

/-- 低于模数的两个代表若同余则相等。 -/
theorem short_dvd_eq (hx : x ∈ vectors n) (hy : y ∈ vectors n)
    (h : n ≤ L.natDegree) (hd : L ∣ x-y) : x = y :=
  sub_eq_zero.mp (short_dvd_zero (vector_sub hx hy) h hd)

/-- 固定点逐个计数平移参数的通用公式。 -/
theorem shifted_count {ι : Type*} (S : Finset ι) (U : Poly → Prop) [DecidablePred U]
    (g : ι → Poly) (hg : ∀ y ∈ S, g y ∈ vectors m)
    (hu : ∀ x ∈ vectors m, (S.filter fun y => U (x+g y)).card ≤ d) :
    S.card * ((vectors m).filter U).card ≤ 𝓺^m * d := by
  have he (y) (hy : y ∈ S) :
      (∑ x ∈ vectors m, if U (x+g y) then 1 else 0 : ℕ) = ((vectors m).filter U).card := by
    simpa only [sum_boole,Nat.cast_id] using sum_shift (hg y hy) (fun x => if U x then 1 else (0 : ℕ))
  calc
    _ = ∑ y ∈ S, ∑ x ∈ vectors m, if U (x+g y) then 1 else 0 := by
      rw [sum_congr rfl he,sum_const,smul_eq_mul]
    _ ≤ ∑ _ ∈ vectors m, d := by
      rw [sum_comm]
      apply sum_le_sum
      intro x hx
      rw [sum_boole]
      exact hu _ hx
    _ = _ := by rw [sum_const,card_vectors,smul_eq_mul]

/-- 用一个独立长度 n 的窗口作为平移参数。 -/
theorem shift_count (U : Poly → Prop) [DecidablePred U] (g : Poly → Poly) (hg : ∀ y ∈ vectors n, g y ∈ vectors m)
    (hu : ∀ x ∈ vectors m, ((vectors n).filter fun y => U (x+g y)).card ≤ d) :
    𝓺^n * ((vectors m).filter U).card ≤ 𝓺^m * d := by
  simpa only [card_vectors] using shifted_count (vectors n) U g hg hu

/-- 若所有允许的参数的导数一致，则其集合落在一个特征次幂的陪集中。 -/
theorem derivative_fiber {S : Finset Poly} (hs : S ⊆ vectors n)
    (he : ∀ y ∈ S, ∀ z ∈ S, derivative y = derivative z) :
    S.card ≤ 𝓺^((n+2)/3) := by
  by_cases ht : S.Nonempty
  · obtain ⟨z,hz⟩ := ht
    have hi : S ⊆ (vectors ((n+2)/3)).image (fun q => z+q^𝓹) := by
      intro y hy
      have hc := root_contract (show derivative (y-z)=0 by rw [map_sub,he y hy z hz,sub_self])
      refine mem_image.mpr ⟨flatRoot (y-z),?_,by rw [hc]; ring⟩
      by_cases hn : flatRoot (y-z) = 0
      · rw [hn,mem_vectors,degree_zero]
        exact WithBot.bot_lt_coe _
      have hdeg := vector_sub (hs hy) (hs hz)
      rw [← hc] at hdeg
      have hw := short_degree hdeg (pow_ne_zero _ hn)
      rw [natDegree_pow] at hw
      rw [mem_vectors,degree_eq_natDegree hn]
      exact_mod_cast (show (flatRoot (y-z)).natDegree < (n+2)/3 by have := Nat.mul_le_mul_right (flatRoot (y-z)).natDegree char_ge; omega)
    exact (card_le_card hi).trans (card_image_le.trans (card_vectors _).le)
  · rw [not_nonempty_iff_eq_empty.mp ht,card_empty]
    exact Nat.zero_le _

/-- 只有一个候选平移参数时，事件比例至多为 3 的负 n 次方。 -/
theorem shift_unique (U : Poly → Prop) [DecidablePred U] (g : Poly → Poly) (hg : ∀ y ∈ vectors n, g y ∈ vectors m)
    (hu : ∀ x ∈ vectors m, ∀ y ∈ vectors n, ∀ z ∈ vectors n, U (x+g y) → U (x+g z) → y=z) :
    𝓺^n * ((vectors m).filter U).card ≤ 𝓺^m := by
  rw [← mul_one (𝓺^m : ℕ)]
  apply shift_count U g hg
  intro x hx
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨hy,huy⟩ := mem_filter.mp hy
  obtain ⟨hz,huz⟩ := mem_filter.mp hz
  exact hu _ hx _ hy _ hz huy huz

end
end OddGoldbach.Critical

end CriticalPerturb

section CriticalLinearJet

/-!
# 临界多项式的局部整除概率

对 W(B,C+Ux) 固定 B、C、U，在低次窗口内平移 x。
若模数 L 无重因子，平移 L y 使临界值模 L 均匀。
对于 L² 的整除事件则可允许 L 有重因子。用模 L³ 的剩余代表
实现分子按 B y 平移，这使临界值增加 B² y′。
导数纤维在三元域上的大小给出 3 的负 ⌊4 deg L/3⌋ 次方的上界。
-/

open Polynomial hiding wronskian
open Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {L B C U x y z : Poly} {m : ℕ}

/-- 统一表示正负两个方向上的临界多项式，正负号置于 U 中。 -/
def linearCrit (B C U x : Poly) := wronskian B (C+U*x)

/-- 在所有分子上增加含 L 的一项，取模 L 只留下一阶导数。 -/
theorem linearCrit_shift (B C U L x y : Poly) :
    L ∣ linearCrit B C U (x+L*y)-linearCrit B C U x-(B*U*derivative L)*y := by
  refine ⟨wronskian B (U*y),?_⟩
  unfold linearCrit wronskian Polynomial.wronskian
  simp only [map_add,derivative_mul]
  ring

/-- 非重模数的整除事件概率至多为模数范数的倒数。 -/
theorem linearCrit_squarefree (hs : Squarefree L) (hb : IsCoprime L B) (hu : IsCoprime L U)
    (hm : 2*L.natDegree ≤ m) :
    𝓺^L.natDegree * ((vectors m).filter fun x => L ∣ linearCrit B C U x).card ≤ 𝓺^m := by
  have hl : IsCoprime L (derivative L) := PerfectField.separable_iff_squarefree.mpr hs
  have hc := (hb.mul_right hu).mul_right hl
  apply shift_unique _ (fun y => L*y)
  · intro y hy
    exact vector_raise ((vector_mul hs.ne_zero).mpr hy) (by omega)
  intro x _ y hy z hz h₁ h₂
  apply short_dvd_eq hy hz le_rfl
  apply hc.dvd_of_dvd_mul_left
  have he := dvd_sub (dvd_sub h₁ h₂)
    (dvd_sub (linearCrit_shift B C U L x y) (linearCrit_shift B C U L x z))
  convert he using 1
  ring

/-- 三次幂模数中的单位乘法可逆，因此归一化平移总有窗口内代表。 -/
theorem cubic_lift (hl : L ≠ 0) (hu : IsCoprime L U) (hm : 3*L.natDegree ≤ m) (B y : Poly) :
    ∃ z ∈ vectors m, L^3 ∣ U*z-B*y := by
  obtain ⟨a,b,he⟩ := (hu.pow_left : IsCoprime (L^3) U)
  let V := b*B*y
  refine ⟨V % L^3,?_, -(a*B*y) - U*(V/L^3),?_⟩
  · apply mem_vectors.mpr
    apply (degree_mod_lt V (pow_ne_zero 3 hl)).trans_le
    rw [degree_eq_natDegree (pow_ne_zero 3 hl),natDegree_pow]
    exact_mod_cast hm
  · have hh := EuclideanDomain.mod_add_div V (L^3)
    unfold V at *
    linear_combination B*y*he + U*hh

/-- 临界值的平移在模 L³ 意义下完全由辅助方向的导数给出。 -/
theorem cubic_jet (h : L^3 ∣ U*z-B*y) (C x : Poly) :
    L^2 ∣ linearCrit B C U (x+z)-linearCrit B C U x-B^2*derivative y := by
  obtain ⟨q,hq⟩ := h
  have he : C+U*(x+z) = C+U*x+B*y+L^3*q := by linear_combination hq
  refine ⟨L*wronskian B q + 3*B*derivative L*q,?_⟩
  rw [linearCrit,he]
  unfold linearCrit wronskian Polynomial.wronskian
  rw [show L^3=L*L*L by ring]
  simp only [map_add,derivative_mul]
  ring

/-- 任意平方模数的整除事件。这里不需要素因子的互异性。 -/
theorem linearCrit_square (hl : L ≠ 0) (hb : IsCoprime L B) (hu : IsCoprime L U)
    (hm : 3*L.natDegree ≤ m) :
    𝓺^(4*L.natDegree/3) * ((vectors m).filter fun x => L^2 ∣ linearCrit B C U x).card ≤
      𝓺^m := by
  choose g hg hjet using cubic_lift hl hu hm B
  have h (x) (_ : x ∈ vectors m) :
      ((vectors (2*L.natDegree)).filter fun y => L^2 ∣ linearCrit B C U (x+g y)).card ≤
        𝓺^((2*L.natDegree+2)/3) := by
    apply derivative_fiber (filter_subset _ _)
    intro y hy z hz
    obtain ⟨hy,h₁⟩ := mem_filter.mp hy
    obtain ⟨hz,h₂⟩ := mem_filter.mp hz
    have hc : IsCoprime (L^2) (B^2) := hb.pow_left.pow_right
    apply short_dvd_eq (mem_vectors.mpr (degree_derivative_le.trans_lt (mem_vectors.mp hy)))
      (mem_vectors.mpr (degree_derivative_le.trans_lt (mem_vectors.mp hz)))
      (natDegree_pow L 2).ge
    apply hc.dvd_of_dvd_mul_left
    have he := dvd_sub (dvd_sub h₁ h₂)
      (dvd_sub (cubic_jet (hjet y) C x) (cubic_jet (hjet z) C x))
    convert he using 1
    ring
  have he := shift_count (fun x => L^2 ∣ linearCrit B C U x) g (fun y _ => hg y) h
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℕ) < 𝓺^((2*L.natDegree+2)/3))).mp
  rw [mul_right_comm,← pow_add,show 4*L.natDegree/3+(2*L.natDegree+2)/3=2*L.natDegree by omega]
  exact he

end
end OddGoldbach.Critical

end CriticalLinearJet

section CriticalCubicWindow

/-!
# 临界多项式在大素因子处的两个独立方向

若 U V = B Rᵖ，那么用 V X yᵖ 平移行变量，极化后的 K 恰增加一个特征次幂；
用 V X² yᵖ 平移，极化后的 K 的导数增加两倍特征次幂。第一次平移不改变该导数，
故可先固定这个多项式的所有素因子，再分别检验它们是否也是 K 的素因子。
-/

open Polynomial hiding wronskian
open Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {P B U R V C F : Poly} {n m i d : ℕ}

/-- 平移方向的长度适配。次数为一或二的额外单项式均包含在预算内。 -/
theorem cube_step {y : Poly} (hy : y ∈ vectors n) (hi : i ≤ 2)
    (hm : V.natDegree+𝓹*n ≤ m) : V*(X^i*y^𝓹) ∈ vectors m := by
  by_cases h : y = 0
  · simp [h,mem_vectors,char_pos.ne']
  by_cases hv : V = 0
  · simp [hv,mem_vectors]
  have hd := short_degree hy h
  have hx := pow_ne_zero i (X_ne_zero : (X : Poly) ≠ 0)
  rw [mem_vectors,degree_eq_natDegree (mul_ne_zero hv (mul_ne_zero hx (pow_ne_zero _ h))),
    natDegree_mul hv (mul_ne_zero hx (pow_ne_zero _ h)),natDegree_mul hx (pow_ne_zero _ h),
    natDegree_X_pow,natDegree_pow]
  exact_mod_cast (show V.natDegree+(i+𝓹*y.natDegree) < m by
    have hh := Nat.mul_le_mul_left 𝓹 (show y.natDegree+1 ≤ n from hd)
    rw [mul_add,mul_one] at hh
    have := char_ge
    omega)

/-- 给定两个方向可用所需的代数和长度条件。 -/
structure CubicWindow (B U R V : Poly) (m n : ℕ) : Prop where
  base : B ≠ 0
  mult : R ≠ 0
  relation : U*V=B*R^𝓹
  room : V.natDegree+𝓹*n ≤ m

/-- 一次方向使 极化后的 K 增加完整特征次幂。 -/
theorem CubicWindow.first (h : CubicWindow B U R V m n) (C x y : Poly) :
    polar B*linearCrit B C U (x+V*(X^1*y^𝓹)) =
      polar B*linearCrit B C U x + (B*R*y)^𝓹 := by
  have he : C+U*(x+V*(X^1*y^𝓹)) = C+U*x+B*(R^𝓹*(X*y^𝓹)) := by
    linear_combination X*y^𝓹*h.relation
  rw [linearCrit,he,wronskian_translate,linearCrit]
  rw [mul_add,← mul_assoc (polar B) (B^2),polar_square]
  simp only [derivative_mul,derivative_flat,derivative_X,mul_pow]
  ring

/-- 记下可能同时整除 K 与 K′ 的大素因子的候选多项式。 -/
def sentinel (B C U x : Poly) := derivative (polar B*linearCrit B C U x)

/-- 第一个方向不改变候选多项式。 -/
theorem CubicWindow.fixed (h : CubicWindow B U R V m n) (C x y : Poly) :
    sentinel B C U (x+V*(X^1*y^𝓹)) = sentinel B C U x := by
  rw [sentinel,h.first,map_add,derivative_flat,add_zero,sentinel]

/-- 二次方向使候选多项式增加两倍特征次幂。 -/
theorem CubicWindow.second (h : CubicWindow B U R V m n) (C x y : Poly) :
    sentinel B C U (x+V*(X^2*y^𝓹)) = sentinel B C U x + 2*(B*R*y)^𝓹 := by
  have he : C+U*(x+V*(X^2*y^𝓹)) = C+U*x+B*(R^𝓹*(X^2*y^𝓹)) := by
    linear_combination X^2*y^𝓹*h.relation
  have hf : polar B*linearCrit B C U (x+V*(X^2*y^𝓹)) =
      polar B*linearCrit B C U x + X*2*(B*R*y)^𝓹 := by
    rw [linearCrit,he,wronskian_translate,linearCrit]
    rw [mul_add,← mul_assoc (polar B) (B^2),polar_square,show (X:Poly)^2 = X*X by ring]
    simp only [derivative_mul,derivative_flat,derivative_X,mul_pow]
    ring
  rw [sentinel,hf,map_add,derivative_mul (f := (X:Poly)*2),derivative_flat,derivative_mul (f := (X:Poly)),derivative_X,
    derivative_ofNat,sentinel]
  ring

/-- 候选多项式恒等于零只在很少的行参数上发生。 -/
theorem CubicWindow.sentinel_zero (h : CubicWindow B U R V m n) (C : Poly) :
    𝓺^n * ((vectors m).filter fun x => sentinel B C U x = 0).card ≤ 𝓺^m := by
  apply shift_unique _ (fun y => V*(X^2*y^𝓹)) (fun _ hy => cube_step hy le_rfl h.room)
  intro x _ y _ z _ hy hz
  rw [h.second] at hy hz
  apply mul_left_cancel₀ (mul_ne_zero h.base h.mult)
  apply frobenius_inj Poly 𝓹
  have h2 : (2:Poly) ≠ 0 := by
    have he : ¬ 𝓹 ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by have := char_ge; omega)
    simpa using (CharP.cast_eq_zero_iff Poly 𝓹 2).not.mpr he
  exact mul_left_cancel₀ h2 (add_left_cancel (hy.trans hz.symm))

/-- 短特征次幂参数在大素数模意义下的唯一性。 -/
theorem short_cube_eq {a y z : Poly} (hi : Irreducible P) (hn : n ≤ P.natDegree)
    (hc : IsCoprime P a) (hy : y ∈ vectors n) (hz : z ∈ vectors n)
    (he : P ∣ (a*y)^𝓹-(a*z)^𝓹) : y=z := by
  rw [← sub_pow_char,← mul_sub] at he
  exact short_dvd_eq hy hz hn (hc.dvd_of_dvd_mul_left (hi.prime.dvd_of_dvd_pow he))

/-- 固定一枚大素因子后，整除条件至多容许一个一次方向参数。 -/
theorem CubicWindow.unique (h : CubicWindow B U R V m n) {x y z : Poly}
    (hi : Irreducible P) (hn : n ≤ P.natDegree) (hc : IsCoprime P (B*R))
    (hy : y ∈ vectors n) (hz : z ∈ vectors n)
    (hy' : P ∣ linearCrit B C U (x+V*(X^1*y^𝓹)))
    (hz' : P ∣ linearCrit B C U (x+V*(X^1*z^𝓹))) : y=z := by
  apply short_cube_eq hi hn hc hy hz
  have hh := dvd_sub (dvd_mul_of_dvd_right hy' (polar B)) (dvd_mul_of_dvd_right hz' (polar B))
  rwa [h.first,h.first,add_sub_add_left_eq_sub] at hh

/-- 不同首一素因子的个数至多是次数。 -/
theorem factors_card (hf : F ≠ 0) : (factors F).card ≤ F.natDegree := by
  have hp (P) (hP : P ∈ factors F) := (mem_factors hf).mp hP
  refine le_trans ?_ (support_degree hf hp)
  simpa only [sum_const,smul_eq_mul,mul_one] using sum_le_sum
    (s := factors F) (f := fun _ => 1) (g := fun P => P.natDegree)
    (fun P hP => prime_deg_pos (hp P hP).1 (hp P hP).2.1)

end
end OddGoldbach.Critical

end CriticalCubicWindow

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalRegularData in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalDivisorCharge

/-!
# 固定多项式的素因子集合上的加权积

令 r 为域阶的正十五次方根。取权重 r^(3 deg P)，衰减量 r^(-4 deg P)。
权重乘以范数倒数等于衰减量的三次方。四次方的逐层总和由公比至多 243/256
的几何级数控制。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {F : Poly} {v n : ℕ}

/-- Split the field order into fifteen equal real powers. This lets the same
fourth-moment and degree cutoffs work uniformly in the field order. -/
def divisorBase : ℝ := (𝓺:ℝ) ^ (1/15:ℝ)

theorem divisorBase_pos : 0 < divisorBase := Real.rpow_pos_of_pos order_pos_real _

theorem divisorBase_pow : divisorBase^15 = (𝓺:ℝ) := by
  rw [divisorBase, ← Real.rpow_mul_natCast order_pos_real.le]
  norm_num

theorem divisorBase_lower : 256/243 ≤ divisorBase := by
  apply le_of_pow_le_pow_left₀ (n := 15) (by decide) divisorBase_pos.le
  rw [divisorBase_pow]
  exact le_trans (by norm_num) order_ge_real

def divisorWeight (P : Poly) := (divisorBase^3)^P.natDegree

def damping (P : Poly) := (1/divisorBase^4)^P.natDegree

theorem divisorWeight_lower (S : Finset Poly) (h : 5*n ≤ ∑ P ∈ S, P.natDegree) :
    (𝓺:ℝ)^n ≤ ∏ P ∈ S, divisorWeight P := by
  unfold divisorWeight
  rw [prod_pow_eq_pow_sum, ← divisorBase_pow, ← pow_mul, ← pow_mul]
  apply pow_le_pow_right₀ (le_trans (by norm_num) divisorBase_lower)
  omega

theorem damping_ratio : (𝓺:ℝ) * (1/divisorBase^4)^4 ≤ 243/256 := by
  have hh := divisorBase_pos
  rw [← divisorBase_pow, show divisorBase^15 * (1/divisorBase^4)^4 = 1/divisorBase by
    field_simp]
  exact (div_le_iff₀ hh).mpr (by linarith only [divisorBase_lower])

/-- 四次幂按次数求和时，每增加一级的最坏比值不超过 243/256。 -/
theorem damping_fourth (hf : F ≠ 0) : ∑ P ∈ factors F, damping P ^ 4 ≤ 20 := by
  have hr (P : Poly) (hp : P ∈ factors F) : P.natDegree ∈ Ico 0 (F.natDegree+1) := by
    have hd := ((mem_factors hf).mp hp).2.2
    exact mem_Ico.mpr ⟨Nat.zero_le _,Nat.lt_succ_of_le (natDegree_le_of_dvd hd hf)⟩
  rw [← sum_fiberwise_of_maps_to (g := fun P : Poly => P.natDegree) hr]
  refine le_trans (b := ∑ i ∈ Ico 0 (F.natDegree+1), (243/256:ℝ)^i) ?_
    ((geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans (by norm_num))
  apply sum_le_sum
  intro i _
  let S := (factors F).filter fun P => P.natDegree = i
  have hs : S ⊆ monics i := by
    intro P hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    exact mem_monics.mpr ⟨((mem_factors hf).mp hp).1,he⟩
  have hd : (S.card:ℝ) ≤ (𝓺:ℝ)^i :=
    by exact_mod_cast (card_le_card hs).trans_eq (card_monics i)
  change ∑ P ∈ S, damping P ^ 4 ≤ _
  rw [sum_congr rfl (g := fun _ => ((1/divisorBase^4)^i)^4) (fun _ hp => by
    rw [damping,(mem_filter.mp hp).2]),sum_const,nsmul_eq_mul]
  have := divisorBase_pos
  refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_
  rw [← pow_mul,mul_comm i, pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) damping_ratio _

/-- 根据 u 是否超过 1/v 逐点比较。 -/
theorem damping_split {u w : ℝ} (hu : 0 ≤ u) (hw : 0 < w) :
    u^3 ≤ w*u^4 + 1/w^3 := by
  by_cases h : 1 ≤ w*u
  · have hh := mul_le_mul_of_nonneg_right h (pow_nonneg hu 3)
    have hp : 0 ≤ 1/w^3 := by positivity
    nlinarith only [hh,hp]
  apply le_add_of_nonneg_of_le (by positivity)
  rw [le_div_iff₀ (by positivity),← mul_pow,mul_comm]
  exact pow_le_one₀ (by positivity) (le_of_not_ge h)

/-- 联合事件的局部概率容许每枚素因子有两种选择。 -/
theorem divisor_charge_sum (hf : F ≠ 0) (hv : 0 < v) (hd : F.natDegree ≤ v^4) :
    ∑ P ∈ factors F, divisorWeight P * (2*normRecip P) ≤ (42:ℝ)*v := by
  have hu (P : Poly) : divisorWeight P * (2*normRecip P) = 2*damping P^3 := by
    rw [divisorWeight,normRecip,damping,mul_left_comm,← pow_mul _ P.natDegree 3,mul_comm P.natDegree,
      pow_mul,mul_one_div,← div_pow]
    rw [← divisorBase_pow]
    have := divisorBase_pos
    congr 2
    field_simp
  have hc : ((factors F).card:ℝ) ≤ (v:ℝ)^4 :=
    by exact_mod_cast (factors_card hf).trans hd
  have hterm : ((factors F).card:ℝ) * (1/(v:ℝ)^3) ≤ v := by
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    exact hc.trans_eq (by ring)
  rw [sum_congr rfl (fun P _ => hu P),← mul_sum]
  have := divisorBase_pos
  have hh := sum_le_sum (s := factors F) (fun P _ => damping_split
    (show 0 ≤ damping P by unfold damping; positivity) (show (0:ℝ) < v by positivity))
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hh
  linarith only [hh,hterm,mul_le_mul_of_nonneg_left (damping_fourth hf) (Nat.cast_nonneg v)]

/-- 乘积总损失不超过域阶的 42v 次方。 -/
theorem divisor_charge (hf : F ≠ 0) (hv : 0 < v) (hd : F.natDegree ≤ v^4) :
    (∏ P ∈ factors F, (1+divisorWeight P * (2*normRecip P))) ≤ (𝓺:ℝ)^(42*v) := by
  have h := Real.prod_one_add_le_exp_sum (f := fun P => divisorWeight P*(2*normRecip P))
    (factors F) (fun P => by have := recip_pos P; have := divisorBase_pos; unfold divisorWeight; positivity)
  refine h.trans ((Real.exp_le_exp.mpr (divisor_charge_sum hf hv hd)).trans ?_)
  rw [show (42:ℝ)*v = ((42*v:ℕ):ℝ)*1 by push_cast; ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_three.le.trans order_ge_real) _

end
end OddGoldbach.Critical

end CriticalDivisorCharge

section CriticalCollision

/-!
# 从联合余数上界到大公因子尾界

固定非零多项式 F 及可测试素因子集合。在次数和不超过 2n 的素因子组上，
要求联合整除概率至多为局部权重二倍的乘积。对次数至少 n 的单个素因子，
只要求概率不超过 2·3⁻ⁿ。两种检验合并即可排除公共次数和超过 n 的事件。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {F : Poly} {v n m b : ℕ} {S : Finset Poly}

/-- 从有限集收集一组总次数介于 n 和 2n 之间的素因子。 -/
theorem collect_degree (hn : 0 < n) (hs : ∀ P ∈ S, P.natDegree ≤ n)
    (ht : n ≤ ∑ P ∈ S, P.natDegree) :
    ∃ T ⊆ S, n ≤ (∑ P ∈ T, P.natDegree) ∧ (∑ P ∈ T, P.natDegree) ≤ 2*n := by
  let Z := S.powerset.filter fun T => n ≤ ∑ P ∈ T, P.natDegree
  have hz : Z.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ht⟩⟩
  obtain ⟨T,hT,hmin⟩ := Z.exists_min_image Finset.card hz
  obtain ⟨hs',ht'⟩ := mem_filter.mp hT
  have hsub := mem_powerset.mp hs'
  have hne : T.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    rintro rfl
    rw [sum_empty] at ht'
    omega
  obtain ⟨P,hp⟩ := hne
  have he : (∑ Q ∈ T.erase P, Q.natDegree) < n := by
    by_contra! hh
    have hm : T.erase P ∈ Z := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans hsub),hh⟩
    exact (card_erase_lt_of_mem hp).not_ge (hmin _ hm)
  refine ⟨T,hsub,ht',?_⟩
  have hd := hs _ (hsub hp)
  rw [← sum_erase_add _ _ hp]
  omega

/-- 一组素因子同时整除可变多项式的样本。 -/
def groupHit (K : Poly → Poly) (m : ℕ) (T : Finset Poly) :=
  (vectors m).filter fun x => ∀ P ∈ T, P ∣ K x

/-- 固定 F 后，对给定可测试条件所需的两种整除界。 -/
structure Collision (F : Poly) (ok : Poly → Prop) (K : Poly → Poly) (m n : ℕ) : Prop where
  small : ∀ T ⊆ factors F, (∀ P ∈ T, ok P) → (∑ P ∈ T, P.natDegree) ≤ 2*n →
    ((groupHit K m T).card:ℝ) ≤ (𝓺:ℝ)^m * ∏ P ∈ T, 2*normRecip P
  large : ∀ P ∈ factors F, ok P → n ≤ P.natDegree →
    𝓺^n * ((vectors m).filter fun x => P ∣ K x).card ≤ 𝓺^m * 2

variable {ok : Poly → Prop} {K : Poly → Poly}

/-- 能够在小素因子范围内收集足够次数的样本集合。 -/
def mediumHit (F : Poly) (ok : Poly → Prop) (K : Poly → Poly) (m n : ℕ) :=
  (vectors m).filter fun x => ∃ T ⊆ factors F,
    (∀ P ∈ T, ok P) ∧ (∀ P ∈ T, P ∣ K x) ∧
    n ≤ (∑ P ∈ T, P.natDegree) ∧ (∑ P ∈ T, P.natDegree) ≤ 2*n

/-- 中等总次数的公共素因子样本经加权后节省 b 位。 -/
theorem Collision.medium (h : Collision F ok K m n) (hf : F ≠ 0)
    (hv : 0 < v) (hd : F.natDegree ≤ v^4) (hn : 5*(b+42*v) ≤ n) :
    𝓺^b * (mediumHit F ok K m n).card ≤ 𝓺^m := by
  let good := fun T : Finset Poly => (∀ P ∈ T, ok P) ∧ (∑ P ∈ T, P.natDegree) ≤ 2*n
  have he : (𝓺:ℝ)^(b+42*v) * (mediumHit F ok K m n).card ≤ (𝓺:ℝ)^m * (𝓺:ℝ)^(42*v) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (divisor_charge hf hv hd) (by positivity))
    apply weighted_union (good := good) (groupHit K m) divisorWeight (fun P => 2*normRecip P)
      (by positivity) (fun P => by have := divisorBase_pos; unfold divisorWeight; positivity)
      (fun P => by have := recip_pos P; positivity)
    · exact fun T ht hg => h.small T ht hg.1 hg.2
    · intro x hx
      obtain ⟨hx,T,ht,hg,hx',hl,hu⟩ := mem_filter.mp hx
      exact ⟨T,ht,⟨hg,hu⟩,mem_filter.mpr ⟨hx,hx'⟩,divisorWeight_lower T (hn.trans hl)⟩
  rw [pow_add,mul_right_comm] at he
  exact_mod_cast (mul_le_mul_iff_left₀ (by positivity : (0:ℝ)<(𝓺:ℝ)^(42*v))).mp he

/-- 单枚大素因子的样本并集。 -/
def largeHit (F : Poly) (ok : Poly → Prop) (K : Poly → Poly) (m n : ℕ) :=
  ((factors F).filter fun P => ok P ∧ n ≤ P.natDegree).biUnion fun P =>
    (vectors m).filter fun x => P ∣ K x

/-- 对单枚大素因子，只需用候选多项式的次数控制并集。 -/
theorem Collision.large_total (h : Collision F ok K m n) (hf : F ≠ 0) :
    𝓺^n * (largeHit F ok K m n).card ≤ 𝓺^m * (2*F.natDegree) := by
  let S := (factors F).filter fun P => ok P ∧ n ≤ P.natDegree
  let T := fun P : Poly => (vectors m).filter fun x => P ∣ K x
  calc
    _ ≤ ∑ P ∈ S, 𝓺^n * (T P).card := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ ∑ _ ∈ S, 𝓺^m*2 := by
      apply sum_le_sum
      intro P hp
      obtain ⟨hp,ho,hd⟩ := mem_filter.mp hp
      exact h.large P hp ho hd
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,mul_comm S.card,mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        ((card_filter_le _ _).trans (factors_card hf)))

/-- 同时整除 F 与另一个多项式的可测试素因子。 -/
def overlap (F : Poly) (ok : Poly → Prop) (H : Poly) :=
  (factors F).filter fun P => ok P ∧ P ∣ H

/-- 可测试的公共素因子次数过大的异常事件。 -/
def sharedFailure (F : Poly) (ok : Poly → Prop) (K : Poly → Poly) (m n : ℕ) :=
  (vectors m).filter fun x => n < ∑ P ∈ overlap F ok (K x), P.natDegree

/-- 排除异常公共因子的总损失。 -/
theorem Collision.total (h : Collision F ok K m n) (hf : F ≠ 0)
    (hv : 0 < v) (hd : F.natDegree ≤ v^4) (hn : 5*(b+42*v) ≤ n) :
    𝓺^b * (sharedFailure F ok K m n).card ≤ 𝓺^m * (1+2*F.natDegree) := by
  have h₁ := h.medium hf hv hd hn
  have h₂ := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (order_pos)
    (show b ≤ n by omega))).trans (h.large_total hf)
  rw [mul_add,mul_one]
  refine le_trans ?_ (Nat.add_le_add h₁ h₂)
  rw [← mul_add]
  apply Nat.mul_le_mul_left
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  obtain ⟨hx,ht⟩ := mem_filter.mp hx
  by_cases hs : ∀ P ∈ overlap F ok (K x), P.natDegree ≤ n
  · obtain ⟨T,hs',hl,hu⟩ := collect_degree (by omega) hs ht.le
    exact mem_union_left _ (mem_filter.mpr ⟨hx,T,hs'.trans (filter_subset _ _),
      fun _ hp => (mem_filter.mp (hs' hp)).2.1,fun _ hp => (mem_filter.mp (hs' hp)).2.2,hl,hu⟩)
  push Not at hs
  obtain ⟨P,hp,hd⟩ := hs
  obtain ⟨hp,ho,hp'⟩ := mem_filter.mp hp
  exact mem_union_right _ (mem_biUnion.mpr ⟨P,mem_filter.mpr ⟨hp,ho,hd.le⟩,
    mem_filter.mpr ⟨hx,hp'⟩⟩)

end
end OddGoldbach.Critical

end CriticalCollision

section CriticalLargeJet

/-!
# 大素因子的例外样本数

对固定的第一方向，候选多项式 F 可以随行参数 x 变化，只要求
在该方向上不变。由此同时控制 F 的大素因子与临界值相交的事件，
以及临界值含大素因子平方的事件。
-/

open Polynomial hiding wronskian
open Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {B U R V C : Poly} {n m d : ℕ}

/-- 至少一个可用的大素因子同时整除两个多项式。 -/
def LargeCommon (B R F K : Poly) (n : ℕ) : Prop :=
  ∃ P : Poly, P.Monic ∧ Irreducible P ∧ n ≤ P.natDegree ∧ IsCoprime P (B*R) ∧ P ∣ F ∧ P ∣ K

/-- 至少一个可用的大素因子的平方整除临界多项式。 -/
def LargeSquare (B R K : Poly) (n : ℕ) : Prop :=
  ∃ P : Poly, P.Monic ∧ Irreducible P ∧ n ≤ P.natDegree ∧ IsCoprime P (B*R) ∧ P^2 ∣ K

/-- 任意在第一方向不变的非零候选多项式，每枚素因子只排除一项。 -/
theorem CubicWindow.large (h : CubicWindow B U R V m n)
    (F : Poly → Poly) (hfix : ∀ x y, F (x+V*(X^1*y^𝓹))=F x)
    (hd : ∀ x ∈ vectors m, (F x).natDegree ≤ d) (C : Poly) :
    𝓺^n * ((vectors m).filter fun x =>
       F x ≠ 0 ∧ LargeCommon B R (F x) (linearCrit B C U x) n).card ≤ 𝓺^m*d := by
  apply shift_count _ (fun y => V*(X^1*y^𝓹)) (fun _ hy => cube_step hy (by decide) h.room)
  intro x hx
  by_cases hF : F x = 0
  · simp only [hfix,hF]
    simp
  let S (P : Poly) := (vectors n).filter fun y =>
    n ≤ P.natDegree ∧ IsCoprime P (B*R) ∧ P ∣ linearCrit B C U (x+V*(X^1*y^𝓹))
  have hs (P) (hp : P ∈ factors (F x)) : (S P).card ≤ 1 := by
    have hi := ((mem_factors hF).mp hp).2.1
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨hy,hn,hc,hy'⟩ := mem_filter.mp hy
    obtain ⟨hz,_,_,hz'⟩ := mem_filter.mp hz
    exact h.unique hi hn hc hy hz hy' hz'
  refine (card_le_card ?_).trans ((card_biUnion_le_card_mul (factors (F x)) S 1 hs).trans
    (by rw [mul_one]; exact (factors_card hF).trans (hd _ hx)))
  intro y hy
  obtain ⟨hy,_,P,hm,hi,hn,hc,hp,hy'⟩ := mem_filter.mp hy
  rw [hfix] at hp
  exact mem_biUnion.mpr ⟨P,(mem_factors hF).mpr ⟨hm,hi,hp⟩,mem_filter.mpr ⟨hy,hn,hc,hy'⟩⟩

/-- 固定候选多项式时，只需其非零。 -/
theorem CubicWindow.large_fixed (h : CubicWindow B U R V m n) {F : Poly} (hf : F ≠ 0)
    (C : Poly) :
    𝓺^n * ((vectors m).filter fun x =>
      LargeCommon B R F (linearCrit B C U x) n).card ≤ 𝓺^m*F.natDegree := by
  simpa only [hf,ne_eq,not_false_eq_true,true_and] using
    h.large (d := F.natDegree) (fun _ => F) (fun _ _ => rfl) (fun _ _ => le_rfl) C

/-- 任一平方因子的底数整除乘上分母后的导数。 -/
theorem square_sentinel {P x : Poly} (hd : P^2 ∣ linearCrit B C U x) :
    P ∣ sentinel B C U x ∧ P ∣ linearCrit B C U x := by
  obtain ⟨q,hq⟩ := hd
  rw [sentinel,hq]
  refine ⟨⟨derivative (polar B) * P*q + polar B*(2*derivative P*q+P*derivative q),?_⟩,
    ⟨P*q,by ring⟩⟩
  simp only [sq,derivative_mul]
  ring

/-- 大素因子平方例外至多占 (d+1)·3⁻ⁿ。 -/
theorem CubicWindow.large_square (h : CubicWindow B U R V m n)
    (hd : ∀ x ∈ vectors m, (sentinel B C U x).natDegree ≤ d) :
    𝓺^n * ((vectors m).filter fun x =>
       LargeSquare B R (linearCrit B C U x) n).card ≤ 𝓺^m*(d+1) := by
  have ha := h.large (sentinel B C U) (h.fixed C) hd C
  have hb := h.sentinel_zero C
  rw [mul_add,mul_one]
  refine le_trans ?_ (Nat.add_le_add ha hb)
  rw [← mul_add]
  apply Nat.mul_le_mul_left
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  obtain ⟨hx,P,hm,hi,hn,hc,hp⟩ := mem_filter.mp hx
  by_cases he : sentinel B C U x = 0
  · exact mem_union_right _ (mem_filter.mpr ⟨hx,he⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨hx,he,P,hm,hi,hn,hc,square_sentinel hp⟩)

end
end OddGoldbach.Critical

end CriticalLargeJet

section CriticalSquareBudget

/-!
# 平方因子次数过大的行参数

若一个平方根的次数大于 n，要么含次数至少 n 的素因子，
要么能从中收集一个次数在 n 与 2n 之间的因子。
前者已由两个立方平移方向控制，后者按次数逐层枚举首一因子，
利用模平方的整除概率，得到指数为 n/3 的节省。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {B C U V R K Y : Poly} {m n d e : ℕ}

/-- 从一个光滑多项式中收集次数介于 n 与 2n 之间的因子，允许有重数。 -/
theorem medium_divisor (hy : Y.Monic) (hs : smoothAt n Y) (hn : 0 < n)
    (hd : n ≤ Y.natDegree) :
    ∃ L : Poly, L.Monic ∧ L ∣ Y ∧ n ≤ L.natDegree ∧ L.natDegree ≤ 2*n := by
  induction Y using WellFounded.induction (measure Polynomial.natDegree).wf with
  | h Y ih =>
    have ht : (factors Y).Nonempty := by
      by_contra! he
      rw [order_sum hy.ne_zero,he,sum_empty] at hd
      omega
    obtain ⟨P,hp⟩ := ht
    obtain ⟨hm,hi,hp⟩ := (mem_factors hy.ne_zero).mp hp
    have he := hs P hm hi hp
    have hpos := prime_deg_pos hm hi
    obtain ⟨Z,rfl⟩ := hp
    have hz := hm.of_mul_monic_left hy
    have hdg := hm.natDegree_mul hz
    by_cases h : Z.natDegree < n
    · exact ⟨P*Z,hy,dvd_refl _,hd,by omega⟩
    have hs' : smoothAt n Z := fun Q hq hqi hdq => hs Q hq hqi (dvd_mul_of_dvd_right hdq _)
    obtain ⟨L,ml,dl,h₁,h₂⟩ := ih Z (show Z.natDegree < (P*Z).natDegree by omega)
      hz hs' (by omega)
    exact ⟨L,ml,dvd_mul_of_dvd_right dl _,h₁,h₂⟩

/-- 在给定底数次数 e 上，枚举所有可用首一平方因子得到的例外集。 -/
def squareLevel (B C U : Poly) (m e : ℕ) : Finset Poly :=
  ((monics e).filter fun L => IsCoprime L B ∧ IsCoprime L U).biUnion fun L =>
    (vectors m).filter fun x => L^2 ∣ linearCrit B C U x

/-- 固定次数中每个平方的节省，足以支付枚举全部多项式的成本。 -/
theorem squareLevel_count (B C U : Poly) (he : n ≤ e) (hm : 3*e ≤ m) :
    𝓺^(n/3) * (squareLevel B C U m e).card ≤ 𝓺^m := by
  let S := (monics e).filter fun L => IsCoprime L B ∧ IsCoprime L U
  let T := fun L : Poly => (vectors m).filter fun x => L^2 ∣ linearCrit B C U x
  have hc : S.card ≤ 𝓺^e := (card_filter_le _ _).trans_eq (card_monics e)
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℕ) < 𝓺^e)).mp
  rw [← mul_assoc,← pow_add]
  calc
    _ ≤ ∑ L ∈ S, 𝓺^(e+n/3)*(T L).card := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ ∑ _ ∈ S, 𝓺^m := by
      apply sum_le_sum
      intro L hL
      obtain ⟨hl,hb,hu⟩ := mem_filter.mp hL
      obtain ⟨hl,hd⟩ := mem_monics.mp hl
      refine le_trans ?_ (linearCrit_square (C := C) hl.ne_zero hb hu (by omega))
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right order_pos (by omega))
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hc

/-- 所有中等次数的并。 -/
def mediumSquares (B C U : Poly) (m n : ℕ) :=
  (Icc n (2*n)).biUnion (squareLevel B C U m)

/-- 中等平方因子事件的总样本数。 -/
theorem mediumSquares_count (B C U : Poly) (hm : 6*n ≤ m) :
    𝓺^(n/3) * (mediumSquares B C U m n).card ≤ 𝓺^m * (n+1) := by
  calc
    _ ≤ ∑ e ∈ Icc n (2*n), 𝓺^(n/3)*(squareLevel B C U m e).card := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ ∑ _ ∈ Icc n (2*n), 𝓺^m := by
      apply sum_le_sum
      intro e he
      obtain ⟨hn,he⟩ := mem_Icc.mp he
      exact squareLevel_count B C U hn (by omega)
    _ = _ := by rw [sum_const,smul_eq_mul,Nat.card_Icc,mul_comm]; congr 1; omega

/-- 在分母、乘数和方向都为单位的支撑上，平方因子总预算很少失效。 -/
theorem CubicWindow.square_budget (h : CubicWindow B U R V m n)
    (hn : 0 < n) (hm : 6*n ≤ m)
    (hd : ∀ x ∈ vectors m, (sentinel B C U x).natDegree ≤ d) :
    𝓺^(n/3) * ((vectors m).filter fun x =>
      IsCoprime (linearCrit B C U x) (B*R*U) ∧ ¬SquareBudget (linearCrit B C U x) n).card ≤
      𝓺^m * ((d+1)+(n+1)) := by
  rw [mul_add]
  have h₁ := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (order_pos)
    (Nat.div_le_self n 3))).trans (h.large_square hd)
  refine le_trans ?_ (Nat.add_le_add h₁ (mediumSquares_count B C U hm))
  rw [← mul_add]
  apply Nat.mul_le_mul_left
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  obtain ⟨hx,hc,he⟩ := mem_filter.mp hx
  unfold SquareBudget at he
  push Not at he
  obtain ⟨Y,hy,hdv,hdg⟩ := he
  have hyk : Y ∣ linearCrit B C U x := (dvd_pow_self _ (by decide)).trans hdv
  have hcy := hc.of_isCoprime_of_dvd_left hyk
  by_cases hs : smoothAt n Y
  · obtain ⟨L,hl,hlY,hl₁,hl₂⟩ := medium_divisor hy hs hn hdg.le
    have hcl := hcy.of_isCoprime_of_dvd_left hlY
    have hb := hcl.of_isCoprime_of_dvd_right
      (show B ∣ B*R*U from dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have hu := hcl.of_isCoprime_of_dvd_right (dvd_mul_left U (B*R))
    exact mem_union_right _ (mem_biUnion.mpr ⟨L.natDegree,mem_Icc.mpr ⟨hl₁,hl₂⟩,
      mem_biUnion.mpr ⟨L,mem_filter.mpr ⟨mem_monics.mpr ⟨hl,rfl⟩,hb,hu⟩,
        mem_filter.mpr ⟨hx,(pow_dvd_pow_of_dvd hlY 2).trans hdv⟩⟩⟩)
  unfold smoothAt at hs
  push Not at hs
  obtain ⟨P,hp,hi,hdP,hnP⟩ := hs
  exact mem_union_left _ (mem_filter.mpr ⟨hx,P,hp,hi,hnP.le,
    (hcy.of_isCoprime_of_dvd_left hdP).of_isCoprime_of_dvd_right (dvd_mul_right _ _),
    (pow_dvd_pow_of_dvd hdP 2).trans hdv⟩)

end
end OddGoldbach.Critical

end CriticalSquareBudget

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalRegularData in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalProbeProjection

/-!
# 频率截取等于临界类平均

以余数和高位固定的类为平移子群的陪集。对任意频率，
它在该子群上的相位和要么等于子群大小，要么为零。
于是可精确计算投影后的频率个数，且全部低秩频率均被保留。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {I x t : Poly} {m n l c j : ℕ} {f : Frequency}

/-- 窗口内的模数倍数组成允许的平移子群。 -/
def shifts (I : Poly) (n : ℕ) : Finset Poly :=
  (vectors n).filter (I ∣ ·)

/-- 该子群必定包含零。 -/
theorem zero_shift (I : Poly) (n : ℕ) : 0 ∈ shifts I n :=
  mem_filter.mpr ⟨mem_vectors.mpr (by rw [degree_zero]; exact WithBot.bot_lt_coe _),
    dvd_zero _⟩

/-- 相应的有限频率子集。 -/
def keptModes (m : ℕ) (I : Poly) (n : ℕ) : Finset Frequency :=
  (modes m).filter (Through n I)

/-- 已知模数非零时，子群大小由模数次数决定。 -/
theorem shifts_card (hi : I ≠ 0) (hn : I.natDegree ≤ n) :
    (shifts I n).card = 𝓺^(n-I.natDegree) := by
  rw [← card_vectors]
  symm
  have he (y : Poly) : I*y ∈ vectors n ↔ y ∈ vectors (n-I.natDegree) := by
    rw [mem_vectors,mem_vectors,small_mul_iff hi hn]
  apply card_bij (fun y _ => I*y)
  · exact fun y hy => mem_filter.mpr ⟨(he y).mpr hy,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ => mul_left_cancel₀ hi
  · intro g hg
    obtain ⟨hg,y,rfl⟩ := mem_filter.mp hg
    exact ⟨y,(he y).mp hg,rfl⟩

/-- 平移不影响子群上的总和。 -/
theorem shifts_sum {R : Type*} [AddCommMonoid R] (ht : t ∈ shifts I n) (F : Poly → R) :
    (∑ x ∈ shifts I n, F (x+t)) = ∑ x ∈ shifts I n, F x := by
  obtain ⟨ht,hd⟩ := mem_filter.mp ht
  refine sum_bij (fun x _ => x+t) ?_ (fun _ _ _ _ h => add_right_cancel h) ?_ (fun _ _ => rfl)
  · intro x hx
    obtain ⟨hx,hh⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨vector_add hx ht,dvd_add hh hd⟩
  · intro x hx
    obtain ⟨hx,hh⟩ := mem_filter.mp hx
    exact ⟨x-t,mem_filter.mpr ⟨vector_sub hx ht,dvd_sub hh hd⟩,sub_add_cancel _ _⟩

/-- 平移子群上的精确正交性。 -/
theorem shifts_phase (f : Frequency) (I : Poly) (n : ℕ) :
    (∑ t ∈ shifts I n, phase f t) =
      if Through n I f then ((shifts I n).card:ℂ) else 0 := by
  by_cases h : Through n I f
  · have he (t : Poly) (ht : t ∈ shifts I n) : phase f t = 1 :=
      phase_one _ _ (h _ (mem_filter.mp ht).1 (mem_filter.mp ht).2)
    rw [ite_eq_left h,sum_congr rfl he]
    simp
  rw [ite_eq_right h]
  unfold Through at h
  push Not at h
  obtain ⟨t,ht,hd,hf⟩ := h
  obtain ⟨b,hb⟩ := phase_scale f hf
  apply fixed_phase_zero hb
  rw [mul_sum]
  refine Eq.trans ?_ (shifts_sum (I := I) (mem_filter.mpr ⟨vector_scale ht b,scale_dvd hd b⟩) (phase f))
  exact sum_congr rfl fun _ _ => by rw [phase_add,mul_comm]

/-- 从频率和与子群和的交换次序读出保留频率数目。 -/
theorem keptModes_card_mul (I : Poly) (hn : n ≤ m) :
    (keptModes m I n).card * (shifts I n).card = 𝓺^m := by
  have he : (∑ f ∈ modes m, ∑ t ∈ shifts I n, phase f t) = (𝓺:ℂ)^m := by
    rw [sum_comm,sum_eq_single_of_mem 0 (zero_shift _ _)]
    · rw [sum_modes (mem_filter.mp (zero_shift I m)).1,ite_eq_left rfl]
    · intro t ht hne
      have ht' : t ∈ vectors m :=
        mem_vectors.mpr ((mem_vectors.mp (mem_filter.mp ht).1).trans_le (by exact_mod_cast hn))
      rw [sum_modes ht',ite_eq_right hne]
  simp_rw [shifts_phase] at he
  rw [← sum_filter,sum_const,nsmul_eq_mul] at he
  exact_mod_cast he

/-- 当前投影的空间侧公式，保留未归一化和以免在空类上除零。 -/
theorem shifts_wave (b : Frequency → ℂ) (m n : ℕ) (x I : Poly) :
    (∑ t ∈ shifts I n, wave (modes m) b (x+t)) =
      (shifts I n).card * wave (keptModes m I n) b x := by
  simp only [wave,phase_add,← mul_assoc]
  rw [sum_comm,keptModes,mul_sum,sum_filter]
  exact sum_congr rfl fun f _ => by
    rw [← mul_sum,shifts_phase]
    split <;> ring

/-- 任意原函数族的类平均等于截取后的频率和。 -/
theorem probe_projection {ι : Type*} (A : Finset ι) (G : ι → Poly → ℂ)
    (hx : x ∈ vectors m) (hn : n ≤ m) (I : Poly) :
    (∑ t ∈ shifts I n, ∑ a ∈ A, G a (x+t)) =
      (shifts I n).card * wave (keptModes m I n) (combined m A G) x := by
  rw [← shifts_wave]
  apply sum_congr rfl
  intro t ht
  have ht' : t ∈ vectors m :=
    mem_vectors.mpr ((mem_vectors.mp (mem_filter.mp ht).1).trans_le (by exact_mod_cast hn))
  exact (combined_total A G (vector_add hx ht')).symm

/-- 低秩频率在临界类上恒定，故在投影误差中不会出现。 -/
theorem low_keptModes (hf : f ∈ modes m) (hr : probeRank f 1 l c ≤ j)
    (hc : j < c) (hi : Universal I j) (hl : I.natDegree+𝓹 ≤ l) (hm : m ≤ l+𝓹*c) :
    f ∈ keptModes m I (m-𝓹*(j+1)) := by
  exact mem_filter.mpr ⟨hf,fun _ hg hd => low_rank_digits hr hc hi hl hm hd hg⟩

end
end OddGoldbach.Critical

end CriticalProbeProjection

section CriticalSubSieve

/-!
# 只使用指定素因子的加权上界筛

为使筛估计同时适用于傅里叶能量和仿射空间，
允许样本为任意有限集、权为任意非负函数。
次数至少二的各层保留一个任意子集，余下事件直接赋予零概率。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open SuperPolyChar2.Part52JointBinBound
open Sieve SuperPolyChar2.Part52DyadicModel

variable {Ω : Type*} {S D : Finset Poly} {z k d : ℕ}

/-- 不在保留集中者永远不触发，保留集中的联合矩原样传递。 -/
theorem masked_joint (S : Finset Poly) (T : Finset Ω) (w : Ω → ℝ)
    (A : Ω → Finset Poly) (p : Poly → ℝ) {Z : ℝ} (D : Finset Poly)
    (h : D ⊆ S → joint T w A D = Z * ∏ P ∈ D, p P) :
    joint T w (fun x => A x ∩ S) D =
      Z * ∏ P ∈ D, if P ∈ S then p P else 0 := by
  by_cases hs : D ⊆ S
  · have he (x) : D ⊆ A x ∩ S ↔ D ⊆ A x :=
      ⟨fun h => h.trans inter_subset_left,fun h => subset_inter h hs⟩
    rw [prod_congr rfl (fun P hp => ite_eq_left (hs hp)),← h hs]
    unfold joint
    congr 1
    exact Finset.ext fun x => by simp only [mem_filter,he]
  · obtain ⟨P,hP,hne⟩ := not_subset.mp hs
    have he (x) : ¬ D ⊆ A x ∩ S := fun h => hne (mem_inter.mp (h hP)).2
    rw [prod_eq_zero hP (ite_eq_right hne),mul_zero]
    simp only [joint,he,filter_false,sum_empty]

/-- 剔除任意多素因子之后的精确筛界。代价只取决于测试模数的次数和。 -/
theorem sub_sieve (k : ℕ) (F : Poly) (hs : S ⊆ larger z)
    (T : Finset Ω) (w : Ω → ℝ) (A : Ω → Finset Poly) (p : Poly → ℝ)
    {Z : ℝ} (hZ : 0 ≤ Z) (hw : ∀ x ∈ T, 0 ≤ w x)
    (hp : ∀ P ∈ S, 0 ≤ p P ∧ p P ≤ badProb F P)
    (hex : ∀ D ⊆ S, (∑ P ∈ D, P.natDegree) ≤ 3+4*(k+2)*z →
      joint T w A D = Z * ∏ P ∈ D, p P) :
    |total S T w A - Z * model S p| ≤ Z * model S p * rate 2 k := by
  let q (P : Poly) : ℝ := if P ∈ S then p P else 0
  have h0 (P : Poly) : 0 ≤ q P := by
    unfold q
    split
    · exact (hp _ ‹_›).1
    · exact le_rfl
  have h₁ (P : Poly) : q P ≤ badProb F P := by
    unfold q
    split
    · exact (hp _ ‹_›).2
    · exact badProb_nonneg F P
  have ht : total (larger z) T w (fun x => A x ∩ S) = total S T w A := by
    refine sum_congr rfl fun x _ => congrArg (w x * ·) ?_
    have he : Disjoint (A x ∩ S) (larger z) ↔ Disjoint (A x) S := by
      rw [disjoint_left,disjoint_left]
      exact ⟨fun h _ h₁ h₂ => h (mem_inter.mpr ⟨h₁,h₂⟩) (hs h₂),
        fun h _ h₁ _ => h (mem_inter.mp h₁).1 (mem_inter.mp h₁).2⟩
    simp only [clean,he]
    split_ifs <;> rfl
  have hm : model (larger z) q = model S p := by
    unfold model
    rw [← prod_subset hs (f := fun P => 1-q P)
      (by intro P _ hne; simp only [q,ite_eq_right hne,sub_zero])]
    exact prod_congr rfl fun P hP => by simp only [q,ite_eq_left hP]
  -- 使用整组二进分块，截去的事件在每个块上仅会降低概率质量。
  have h := exact_sieve (range (z+1)) (bin tinyProduct z)
    (fun _ _ _ _ h => bins_disjoint _ _ h) k q h0
    (fun _ _ P hP => (h₁ P).trans (badProb_half F hP)) (by norm_num : (0:ℝ) ≤ 2)
    (fun j _ => (sum_le_sum (fun P _ => h₁ P)).trans (band_prob F z j))
    T w (fun x => A x ∩ S) hZ hw
  rw [part_all,ht,hm] at h
  apply h
  intro D hD hc
  apply masked_joint
  intro he
  exact hex D he (cost_large z k D hD hc)

/-- 只需上界时舍去另一侧。 -/
theorem sub_sieve_upper (k : ℕ) (F : Poly) (hs : S ⊆ larger z)
    (T : Finset Ω) (w : Ω → ℝ) (A : Ω → Finset Poly) (p : Poly → ℝ)
    {Z : ℝ} (hZ : 0 ≤ Z) (hw : ∀ x ∈ T, 0 ≤ w x)
    (hp : ∀ P ∈ S, 0 ≤ p P ∧ p P ≤ badProb F P)
    (hex : ∀ D ⊆ S, (∑ P ∈ D, P.natDegree) ≤ 3+4*(k+2)*z →
      joint T w A D = Z * ∏ P ∈ D, p P) :
    total S T w A ≤ Z * (model S p * (1+rate 2 k)) := by
  have hh := (abs_le.mp (sub_sieve k F hs T w A p hZ hw hp hex)).2
  linarith only [hh]

end
end OddGoldbach.Critical

end CriticalSubSieve

section CriticalEulerFloor

/-!
# 去掉小素因子所需的初等欧拉积下界

次数为 d 的素因子至多有 3ᵈ/d 个。用伯努利不等式逐层相乘，
欧拉积乘以截止次数单调不减。配合奇异乘积的一致下界，
去掉至多 d 次的所有筛条件只造成二次多项式损失。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Sieve SuperPolyChar2.Part52JointBinBound

/-- 添加下一层素因子后，乘以次数的欧拉积不减。 -/
theorem euler_step (d : ℕ) : (d:ℝ) * euler d ≤ (d+1:ℝ) * euler (d+1) := by
  let S := primeSet (d+1) \ primeSet d
  have hp (P : Poly) (hP : P ∈ S) :
      P.Monic ∧ Irreducible P ∧ P.natDegree = d+1 := by
    obtain ⟨hm,hi,ha,hb⟩ := extra_primes hP
    exact ⟨hm,hi,by omega⟩
  have hs : (S.card:ℝ)*((d:ℝ)+1) ≤ (𝓺:ℝ)^(d+1) := by
    exact_mod_cast OddGoldbach.Floor.count S (d+1) (Nat.succ_pos _) hp
  have he : euler (d+1) = euler d * (1 + -(1/(𝓺:ℝ)^(d+1)))^S.card := by
    unfold euler
    rw [← prod_const (s := S)]
    have he' (P : Poly) (hP : P ∈ S) :
        1 + -(1/(𝓺:ℝ)^(d+1)) = 1 - normRecip P := by
      rw [normRecip,(hp _ hP).2.2,sub_eq_add_neg]
    rw [prod_congr rfl he',← prod_union sdiff_disjoint.symm,
      union_sdiff_of_subset (primeSet_mono (Nat.le_succ _))]
  -- 伯努利下界此处正好留下 d/(d+1)。
  have hq : -2 ≤ -(1/(𝓺:ℝ)^(d+1)) := by
    have : 1/(𝓺:ℝ)^(d+1) ≤ 1 :=
      (div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact one_le_pow₀ order_gt_one_real.le)
    linarith
  have hb := one_add_mul_le_pow hq S.card
  have hl : (d:ℝ) ≤ ((d:ℝ)+1)*(1 + (S.card:ℝ) * -(1/(𝓺:ℝ)^(d+1))) := by
    field_simp
    nlinarith only [hs]
  rw [he,← mul_assoc,mul_right_comm (d+1:ℝ)]
  exact mul_le_mul_of_nonneg_right (hl.trans (mul_le_mul_of_nonneg_left hb (by positivity)))
    (euler_pos d).le

/-- 显式欧拉积下界，只留下固定正数作为常数。 -/
theorem euler_floor {d : ℕ} (hd : 1 ≤ d) : euler 1 ≤ (d:ℝ) * euler d := by
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ d _ ih => simpa only [Nat.cast_add,Nat.cast_one] using ih.trans (euler_step d)

/-- 截止次数 d 时，双剩余类模型的生存概率至少为常数除以 d²。 -/
theorem avoid_floor (F : Poly) {d : ℕ} (hd : 1 ≤ d) :
    (euler 1)^2 / 4 ≤ (d:ℝ)^2 * avoid d F := by
  rw [avoid_eq]
  calc
    _ = (1/4:ℝ) * (euler 1)^2 := by ring
    _ ≤ singular d F * ((d:ℝ)*euler d)^2 := by
      exact mul_le_mul (singular_lower d F)
        (pow_le_pow_left₀ (euler_pos _).le (euler_floor hd) _) (sq_nonneg _) (singular_pos _ _).le
    _ = _ := by ring

/-- 以完整筛积为单位所需的常数。 -/
def sieveFactor (k : ℕ) : ℝ := 4 / (euler 1)^2 * (1+rate 2 k)

/-- 分块筛的相对误差界为正。 -/
theorem positive_rate (k : ℕ) : 0 < rate 2 k := by
  unfold rate
  dsimp
  positivity

/-- 筛常数为正。 -/
theorem sieveFactor_pos (k : ℕ) : 0 < sieveFactor k := by
  exact mul_pos (div_pos (by norm_num) (sq_pos_of_pos (euler_pos _)))
    (add_pos zero_lt_one (positive_rate k))

/-- 正数平方下界改写为倒数损失。 -/
theorem inverse_floor {u v : ℝ} (hu : 0 < u) (h : u^2 / 4 ≤ v) :
    1 ≤ v * (4/u^2) := by
  rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hu)]
  linarith only [h]

/-- 去掉小素数的精确代价。 -/
theorem layer_model {d z : ℕ} (hd : 1 ≤ d) (hz : d ≤ z) (F : Poly) (k : ℕ) :
    model (primeSet z \ primeSet d) (badProb F) * (1+rate 2 k) ≤
      avoid z F * d^2 * sieveFactor k := by
  let M := model (primeSet z \ primeSet d) (badProb F)
  have hm : 0 ≤ M := by
    apply prod_nonneg
    intro P hP
    obtain ⟨hm,hi,_⟩ := mem_primeSet.mp (mem_sdiff.mp hP).1
    exact (localWeight_pos F P (prime_deg_pos hm hi)).le
  have he : avoid z F = avoid d F * M := by
    change avoid z F = (∏ P ∈ primeSet d, localWeight F P) *
      ∏ P ∈ primeSet z \ primeSet d, localWeight F P
    rw [← prod_union sdiff_disjoint.symm,union_sdiff_of_subset (primeSet_mono hz)]
    rfl
  have hr : 0 ≤ 1 + rate 2 k := (add_pos zero_lt_one (positive_rate k)).le
  have hq : 1 ≤ (d:ℝ)^2 * avoid d F * (4 / (euler 1)^2) :=
    inverse_floor (euler_pos _) (avoid_floor F hd)
  rw [he,sieveFactor]
  calc
    _ ≤ M * (1+rate 2 k) * ((d:ℝ)^2 * avoid d F * (4/(euler 1)^2)) :=
      le_mul_of_one_le_right (mul_nonneg hm hr) hq
    _ = _ := by ring

end
end OddGoldbach.Critical

end CriticalEulerFloor

section CriticalSmallBudget

/-!
# 小素因子总次数的尾界

若次数至多 t 的素因子总次数超过 n t，则至少有 n 枚不同素因子。
任取其中 n 枚，赋予每枚权重三。只要 2 n t 不超过窗口长度，
这些联合整除事件都有精确的局部上界。把三的 n 次方提到外面，
剩下的积由三次幂的筛积倒数控制。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {B C U K : Poly} {m t n : ℕ} {T : Finset Poly}

/-- 首一素因子族所对应的联合整除事件。 -/
def jointRoots (B C U : Poly) (m : ℕ) (T : Finset Poly) :=
  (vectors m).filter fun x => (∏ P ∈ T, P) ∣ linearCrit B C U x

/-- 联合整除的概率用逐个素因子的范数倒数表示。 -/
theorem jointRoots_count (hs : PrimeFamily T) (hb : IsCoprime (∏ P ∈ T, P) B)
    (hu : IsCoprime (∏ P ∈ T, P) U) (hm : 2*(∏ P ∈ T, P).natDegree ≤ m) (C : Poly) :
    ((jointRoots B C U m T).card:ℝ) ≤ (𝓺:ℝ)^m * ∏ P ∈ T, normRecip P := by
  rw [hs.recip,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
  unfold jointRoots
  exact_mod_cast linearCrit_squarefree (C := C) hs.squarefree hb hu hm

/-- 欧拉积的倒数足以支付固定倍数的局部权重。 -/
theorem prime_charge (k : ℕ) :
    (∏ P ∈ primeSet t, (1+(k:ℝ)*normRecip P)) * euler t ^ k ≤ 1 := by
  rw [euler,← prod_pow,← prod_mul_distrib]
  apply prod_le_one₀
  · intro P hp
    obtain ⟨hm,hi,_⟩ := mem_primeSet.mp hp
    have h₁ := one_minus_recip_pos (prime_deg_pos hm hi)
    have h₂ := recip_pos P
    positivity
  intro P hp
  obtain ⟨hm,hi,_⟩ := mem_primeSet.mp hp
  have h₁ := one_minus_recip_pos (prime_deg_pos hm hi)
  have h₂ := recip_pos P
  have hh := one_add_mul_le_pow (by linarith only [h₂] : -2 ≤ normRecip P) k
  apply (mul_le_mul_of_nonneg_right hh (pow_nonneg h₁.le k)).trans
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by positivity) h₁.le) (by nlinarith [sq_nonneg (normRecip P)])

/-- 权重为 k 的乘积至多损失 k 次多项式。 -/
theorem prime_charge_poly (ht : 1 ≤ t) (k : ℕ) :
    (∏ P ∈ primeSet t, (1+(k:ℝ)*normRecip P)) ≤ ((t:ℝ)/euler 1)^k := by
  have h₀ := euler_floor ht
  generalize hu : euler 1 = u at *
  have h₁ : 0 < u := by rw [← hu]; exact euler_pos _
  have h₂ := euler_pos t
  have hh : 1 / euler t ≤ (t:ℝ)/u := by
    rw [div_le_div_iff₀ h₂ h₁,one_mul]
    exact h₀
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hh k)
  rw [div_pow,one_pow,le_div_iff₀ (pow_pos h₂ k)]
  exact prime_charge k

/-- 将次数权转为筛选后的有限和，允许任意可判定性实例。 -/
theorem degreeMass_eq (K : Poly) (U : Poly → Prop) [DecidablePred U] :
    degreeMass K U = ∑ P ∈ (factors K).filter U, P.natDegree := by
  unfold degreeMass
  have he : (fun x => Classical.propDecidable (U x)) = (inferInstance : DecidablePred U) :=
    Subsingleton.elim _ _
  rw [he]

/-- 从次数总和过高的样本中抽取恰好 n 个互异的小素因子。 -/
theorem small_extract (hk : K ≠ 0) (he : n*t < smallMass K t) :
    ∃ T ⊆ primeSet t, T.card = n ∧ (∏ P ∈ T, P) ∣ K := by
  let S := (factors K).filter (fun P => P.natDegree ≤ t)
  have hs : PrimeFamily S := (factor_family hk).subset (filter_subset _ _)
  have hh : smallMass K t ≤ S.card * t := by
    have h : (∑ P ∈ S, P.natDegree) ≤ ∑ _ ∈ S, t :=
      sum_le_sum fun _ hp => (mem_filter.mp hp).2
    rw [smallMass,degreeMass_eq]
    rwa [sum_const,smul_eq_mul] at h
  have hn : n ≤ S.card := by
    by_contra! h
    exact he.not_ge (hh.trans (Nat.mul_le_mul_right _ h.le))
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hn
  refine ⟨T,?_,hc,(hs.subset ht).dvd fun P hp => ?_⟩
  · intro P hp
    exact mem_primeSet.mpr ⟨(hs _ (ht hp)).1,(hs _ (ht hp)).2,(mem_filter.mp (ht hp)).2⟩
  · exact ((mem_factors hk).mp (mem_filter.mp (ht hp)).1).2.2

/-- 小素因子总次数过大的行样本。 -/
def smallFailure (B C U : Poly) (m n t : ℕ) :=
  (vectors m).filter fun x =>
    linearCrit B C U x ≠ 0 ∧ IsCoprime (linearCrit B C U x) (B*U) ∧
    n*t < smallMass (linearCrit B C U x) t

/-- 小素因子例外总计只损失与域阶同次的多项式。 -/
theorem smallFailure_count (B C U : Poly) (ht : 1 ≤ t) (hm : 2*(n*t) ≤ m) :
    (𝓺:ℝ)^n * (smallFailure B C U m n t).card ≤ (𝓺:ℝ)^m * ((t:ℝ)/euler 1)^𝓺 := by
  have hcharge := prime_charge_poly ht 𝓺
  let good := fun T : Finset Poly => T.card=n ∧ IsCoprime (∏ P ∈ T, P) (B*U)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcharge (by positivity))
  apply weighted_union (good := good) (jointRoots B C U m) (fun _ => (𝓺:ℝ)) normRecip
    (by positivity) (fun _ => Nat.cast_nonneg _) (fun P => (recip_pos P).le)
  · intro T hT hg
    have hs := (bounded_family t).subset hT
    have hb := hg.2.of_isCoprime_of_dvd_right (dvd_mul_right B U)
    have hu := hg.2.of_isCoprime_of_dvd_right (dvd_mul_left U B)
    apply jointRoots_count hs hb hu
    rw [hs.degree]
    have hh : (∑ P ∈ T, P.natDegree) ≤ ∑ _ ∈ T, t :=
      sum_le_sum fun _ hp => (mem_primeSet.mp (hT hp)).2.2
    rw [sum_const,smul_eq_mul,hg.1] at hh
    omega
  · intro x hx
    obtain ⟨hx,hk,hc,he⟩ := mem_filter.mp hx
    obtain ⟨T,hT,ht',hd⟩ := small_extract hk he
    exact ⟨T,hT,⟨ht',hc.of_isCoprime_of_dvd_left hd⟩,mem_filter.mpr ⟨hx,hd⟩,
      by rw [prod_const,ht']⟩

end
end OddGoldbach.Critical

end CriticalSmallBudget

section CriticalFixedTarget

/-!
# 固定目标与行临界多项式的公共素因子

给定目标 F 时，真正需要排除的是 F 的素因子同时整除行的另一侧临界值。
在与分母和方向互素的支撑上，联合整除由短模数的一阶试验控制。
单个大素因子则用立方平移给出更短的唯一性试验。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {F B U R V C K : Poly} {m n v b : ℕ}

/-- 固定目标的一阶临界族满足两种交叠估计。 -/
theorem CubicWindow.collision (h : CubicWindow B U R V m n) (hf : F ≠ 0)
    (hm : 4*n ≤ m) (C : Poly) :
    Collision F (fun P => IsCoprime P (B*R*U)) (linearCrit B C U) m n := by
  constructor
  · intro T ht hc hd
    have hs := (factor_family hf).subset ht
    have hb : IsCoprime (∏ P ∈ T, P) B := IsCoprime.prod_left fun P hp =>
      (hc _ hp).of_isCoprime_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have hu : IsCoprime (∏ P ∈ T, P) U := IsCoprime.prod_left fun P hp =>
      (hc _ hp).of_isCoprime_of_dvd_right (dvd_mul_left _ _)
    have he : groupHit (linearCrit B C U) m T ⊆ jointRoots B C U m T := by
      intro x hx
      obtain ⟨hx,hd⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,hs.dvd hd⟩
    refine (Nat.cast_le.mpr (card_le_card he)).trans
      ((jointRoots_count hs hb hu (by rw [hs.degree]; omega) C).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply prod_le_prod₀ (fun P _ => (recip_pos P).le)
    intro P _
    exact le_mul_of_one_le_left (recip_pos P).le (by norm_num)
  · intro P hp hc hn
    have hi := ((mem_factors hf).mp hp).2.1
    have hbr := hc.of_isCoprime_of_dvd_right (dvd_mul_right (B*R) U)
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by decide : 0 < 2))
    apply shift_unique _ (fun y => V*(X^1*y^𝓹)) (fun y hy => cube_step hy (by decide) h.room)
    intro x _ y hy z hz hy' hz'
    exact h.unique hi hn hbr hy hz hy' hz'

/-- 在临界值与指定乘积互素时，所有共享素因子都是可检验的。 -/
theorem overlap_clean (hc : IsCoprime K B) :
    (∑ P ∈ overlap F (fun P => IsCoprime P B) K, P.natDegree) = commonMass F K := by
  rw [commonMass,degreeMass_eq]
  apply sum_congr _ (fun _ _ => rfl)
  ext P
  rw [overlap,mem_filter,mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hc.of_isCoprime_of_dvd_left h.2,h.2⟩⟩

/-- 共享次数的例外样本上界。F 可以含重因子，临界多项式也允许为零。 -/
theorem CubicWindow.common_budget (h : CubicWindow B U R V m n)
    (hf : F ≠ 0) (hm : 4*n ≤ m) (hv : 0 < v) (hd : F.natDegree ≤ v^4)
    (hn : 5*(b+42*v) ≤ n) (C : Poly) :
    𝓺^b * ((vectors m).filter fun x => IsCoprime (linearCrit B C U x) (B*R*U) ∧
      n < commonMass F (linearCrit B C U x)).card ≤ 𝓺^m*(1+2*F.natDegree) := by
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    ((h.collision hf hm C).total hf hv hd hn)
  intro x hx
  obtain ⟨hx,hc,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,by rwa [overlap_clean hc]⟩

end
end OddGoldbach.Critical

end CriticalFixedTarget

section CriticalUnits

/-!
# 行的互素条件与临界单位条件之间的转换

两个临界值分别在相应的分母和公共乘数处取单位。
反过来，已知临界值与分母互素时，原分子也与分母互素。
-/

open Polynomial hiding wronskian
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {B R C K : Poly} {c d k : ℕ}

/-- 平方自由且与乘数互素的分母，对应的临界值与整个乘积互素。 -/
theorem critical_unit (hb : Squarefree B) (hr : Squarefree R) (hbr : IsCoprime B R)
    (hc : IsCoprime C (B*R)) :
    IsCoprime (wronskian B (C*R)) (B*R) := by
  have h₁ := hc.of_isCoprime_of_dvd_right (dvd_mul_right B R)
  have h₂ := hc.of_isCoprime_of_dvd_right (dvd_mul_left R B)
  exact ((critical_unit_left hb (h₁.symm.mul_right hbr)).mul_left
    (critical_unit_right hr hbr.symm h₂.symm)).symm

/-- 已知临界值模分母为单位时，分子与分母也互素。 -/
theorem numerator_unit (hc : IsCoprime B (wronskian B C)) : IsCoprime C B := by
  have hh := hc.add_mul_right_right (-(derivative C))
  rw [show wronskian B C + -(derivative C)*B = C*(-(derivative B)) by
    unfold wronskian Polynomial.wronskian; ring] at hh
  exact (hh.of_isCoprime_of_dvd_right (dvd_mul_right _ _)).symm

/-- 选取阶段只要求模 B 为单位，额外排除 C 与 R 的公共素因子即可。 -/
theorem selected_unit (hr : Squarefree R) (hbr : IsCoprime B R) (hc : IsCoprime C R)
    (hk : IsCoprime B (wronskian B (C*R))) :
    IsCoprime (wronskian B (C*R)) (B*R) :=
  (hk.mul_left (critical_unit_right hr hbr.symm hc.symm)).symm

/-- 由选取条件建立平滑行。 -/
theorem selected_line (hb : B.Monic) (hr : R.Monic) (hc : C.Monic)
    (sb : Squarefree B) (sr : Squarefree R) (hbr : IsCoprime B R) (hcr : IsCoprime C R)
    (hk : wronskian B (C*R) = K) (hn : K ≠ 0) (hu : IsCoprime B K)
    (hs : smoothAt d K) (hd : K.natDegree ≤ k*d)
    (hm : (B*R^(𝓹-1)).natDegree+𝓹*c ≤ C.natDegree+(𝓹-1)) : SmoothLine B R C K c d k := by
  rw [← hk] at hu
  exact ⟨hb,hr,hc,sb,sr,hbr,(numerator_unit hu).of_isCoprime_of_dvd_left (dvd_mul_right _ _),
    hcr,hk,hn,hs,hd,hm⟩

end
end OddGoldbach.Critical

end CriticalUnits

section CriticalRegularData

/-!
# 行上正则性检验的参数

把左右两侧临界多项式都写成线性变化的分子。
平移长度足够时，两者都具备大素因子所需的两个特征次幂方向。
同时给出候选导数的统一次数上界，之后只需要输入行的各固定次数。
-/

open Polynomial hiding wronskian
open Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {E D R J K : Poly} {m T : ℕ}

/-- 行的正则性。 -/
def regular (F K H : Poly) (T b t : ℕ) : Prop :=
  SquareBudget K T ∧ smallMass K t ≤ b*t ∧ commonMass F H ≤ T

/-- 沿负向变化的分子对应第一个临界多项式。 -/
theorem neg_crit (E D R C x : Poly) :
    wronskian (E*D) ((C-E*x)*R) = linearCrit (E*D) (C*R) (-(E*R)) x := by
  rw [linearCrit,show C*R + -(E*R)*x=(C-E*x)*R by ring]

/-- 沿正向变化的分子对应第二个临界多项式。 -/
theorem pos_crit (J D R A x : Poly) :
    wronskian (J*D) ((A+J*x)*R) = linearCrit (J*D) (A*R) (J*R) x := by
  rw [linearCrit,show A*R+J*R*x=(A+J*x)*R by ring]

/-- 与分母和乘数互素时自动与正向的系数互素。 -/
theorem pos_crit_clean (hc : IsCoprime K (J*D*R)) :
    IsCoprime K (J*D*R*(J*R)) :=
  hc.mul_right (hc.of_isCoprime_of_dvd_right ⟨D,by ring⟩)

/-- 与分母和乘数互素时自动与负向的系数互素。 -/
theorem neg_crit_clean (hc : IsCoprime K (E*D*R)) :
    IsCoprime K (E*D*R*(-(E*R))) :=
  hc.mul_right (hc.of_isCoprime_of_dvd_right ⟨-D,by ring⟩)

/-- 第一个临界多项式所需的平移条件。 -/
theorem neg_crit_window (he : E ≠ 0) (hd : D ≠ 0) (hr : R ≠ 0)
    (hm : D.natDegree+(𝓹-1)*R.natDegree+𝓹*T ≤ m) :
    CubicWindow (E*D) (-(E*R)) R (-(D*R^(𝓹-1))) m T := by
  refine ⟨mul_ne_zero he hd,hr,by rw [← pow_pred R]; ring,?_⟩
  rwa [natDegree_neg,natDegree_mul hd (pow_ne_zero _ hr),natDegree_pow]

/-- 第二个临界多项式所需的平移条件。 -/
theorem pos_crit_window (hj : J ≠ 0) (hd : D ≠ 0) (hr : R ≠ 0)
    (hm : D.natDegree+(𝓹-1)*R.natDegree+𝓹*T ≤ m) :
    CubicWindow (J*D) (J*R) R (D*R^(𝓹-1)) m T := by
  refine ⟨mul_ne_zero hj hd,hr,by rw [← pow_pred R]; ring,?_⟩
  rwa [natDegree_mul hd (pow_ne_zero _ hr),natDegree_pow]

/-- 候选导数的次数不超过分母次数的特征减一倍与分子次数之和。 -/
theorem sentinel_degree (B U C x : Poly) :
    (sentinel B C U x).natDegree ≤ (𝓹-1)*B.natDegree+(C+U*x).natDegree := by
  unfold sentinel linearCrit wronskian Polynomial.wronskian
  generalize C+U*x = A
  have hh (Y : Poly) : (derivative Y).natDegree ≤ Y.natDegree :=
    (natDegree_derivative_le Y).trans (Nat.sub_le _ _)
  apply (hh _).trans
  apply natDegree_mul_le.trans
  have h₁ := natDegree_mul_le (p := B) (q := derivative A)
  have h₂ := natDegree_mul_le (p := derivative B) (q := A)
  have h₃ := natDegree_sub_le (B*derivative A) (derivative B*A)
  rw [polar,natDegree_pow,show 𝓹-1=𝓹-2+1 by have := char_ge; omega,add_mul,one_mul]
  have ha := hh A
  have hb := hh B
  omega

/-- 以输入多项式的次数写出的候选总数上界。 -/
def sentinelCap (E D R C : Poly) (m : ℕ) :=
  𝓹*E.natDegree + (𝓹-1)*D.natDegree + C.natDegree + R.natDegree + m

/-- 统一的候选次数界。 -/
theorem neg_crit_degree (E D R C : Poly) (x : Poly) (hx : x ∈ vectors m) :
    (sentinel (E*D) (C*R) (-(E*R)) x).natDegree ≤ sentinelCap E D R C m := by
  apply (sentinel_degree _ _ _ _).trans
  unfold sentinelCap
  have h₀ : x.natDegree ≤ m := (mem_polyBox.mp (mem_filter.mp hx).1)
  have h₁ := natDegree_mul_le (p := E) (q := D)
  have h₂ := natDegree_mul_le (p := C) (q := R)
  have h₃ := natDegree_mul_le (p := E) (q := R)
  have h₄ := natDegree_mul_le (p := -(E*R)) (q := x)
  rw [natDegree_neg] at h₄
  have h₅ := natDegree_add_le (C*R) (-(E*R)*x)
  have hh := Nat.mul_le_mul_left (𝓹-1) h₁
  rw [mul_add] at hh
  have ha := congrArg (· * E.natDegree) char_pred
  rw [add_mul,one_mul] at ha
  omega

/-- 剔除不正则行所付出的多项式因子。 -/
def regularCost (F E D R C : Poly) (m T t : ℕ) : ℝ :=
  ((sentinelCap E D R C m+1+(T+1) : ℕ):ℝ) + ((t:ℝ)/euler 1)^𝓺 +
    ((1+2*F.natDegree : ℕ):ℝ)

end
end OddGoldbach.Critical

end CriticalRegularData

end
