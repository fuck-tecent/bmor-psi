import Mathlib
import Conjectures.Goldbach.FfsumMass.FFScreenError

section CriticalJets

/-!
# 临界多项式及其模平方的提升

在行方程 E A + J C = F 上，分子、分母的朗斯基行列式记录商的导数。
这里验证 S. Chen《Critical polynomials and factorization patterns》第 11.1 节
的代数恒等式。所有同余条件均写成交叉相乘后的整除式，因此无需挑选逆元。
-/

open Polynomial hiding wronskian

namespace FFSum

noncomputable section

variable {K : Type} [Field K]

/-- 商 C/B 的导数的分子，因子次序与行方程相配。 -/
abbrev wronskian (B C : K[X]) : K[X] := Polynomial.wronskian B C

/-- 求导时两项的一阶乘积正好相消。 -/
theorem wronskian_derivative (B C : K[X]) :
    derivative (wronskian B C) =
      B * derivative (derivative C) - derivative (derivative B) * C := by
  unfold wronskian Polynomial.wronskian
  rw [map_sub, derivative_mul, derivative_mul]
  ring

/-- 平移中出现的增量是 B² 乘平移参数的导数。 -/
theorem wronskian_translate (B C z : K[X]) :
    wronskian B (C + B * z) = wronskian B C + B ^ 2 * derivative z := by
  unfold wronskian Polynomial.wronskian
  rw [map_add, derivative_mul]
  ring

/-- 在三特征中，任意三次幂都在求导的核里。 -/
theorem derivative_cube [CharP K 3] (z : K[X]) : derivative (z ^ 3) = 0 := by
  rw [derivative_pow, CharP.cast_eq_zero K 3, map_zero, zero_mul, zero_mul]

/-- 行参数沿 D z³ 平移，两个临界多项式不变。 -/
theorem wronskian_row_translate [CharP K 3] (E J A C D z : K[X]) :
    wronskian (E * D) (C - E * (D * z ^ 3)) = wronskian (E * D) C ∧
    wronskian (J * D) (A + J * (D * z ^ 3)) = wronskian (J * D) A := by
  rw [show C - E * (D * z ^ 3) = C + E * D * (-(z ^ 3)) by ring,
    ← mul_assoc J D, wronskian_translate, wronskian_translate,
    map_neg, derivative_cube]
  simp

/-- 模 B 时导数与原值的线性关系。消去 C 后保留 B 乘一个整式。 -/
theorem wronskian_jet (B C : K[X]) :
    B ∣ derivative B * derivative (wronskian B C) -
      derivative (derivative B) * wronskian B C := by
  refine ⟨derivative B * derivative (derivative C) -
      derivative (derivative B) * derivative C, ?_⟩
  rw [wronskian_derivative]
  unfold wronskian Polynomial.wronskian
  ring

/-- 行方程直接规定临界多项式模 E 的余数。 -/
theorem wronskian_row_residue (E J A C D F : K[X]) (h : E * A + J * C = F) :
    E ∣ J * wronskian (E * D) C + derivative E * D * F := by
  refine ⟨J * D * derivative C - J * derivative D * C + derivative E * D * A, ?_⟩
  rw [← h]
  unfold wronskian Polynomial.wronskian
  rw [derivative_mul]
  ring

/-- 无平方因子时，值与导数都同余于零等价于模平方为零。 -/
theorem square_dvd_of_dvd_derivative [PerfectField K] {E f : K[X]}
    (hs : Squarefree E) (hf : E ∣ f) (hd : E ∣ derivative f) :
    E ^ 2 ∣ f := by
  -- 写成 E 乘一个整式后，模 E 的导数只留下 E' 乘这个商。
  obtain ⟨u,rfl⟩ := hf
  have hc : IsCoprime E (derivative E) := PerfectField.separable_iff_squarefree.mpr hs
  have hu : E ∣ u := by
    apply hc.dvd_of_dvd_mul_left
    rw [derivative_mul] at hd
    exact (dvd_add_left (dvd_mul_right E (derivative u))).mp hd
  rw [sq]
  exact mul_dvd_mul_left E hu

/-- 只要两个多项式满足相同的一阶关系，模 E 的一致性就自动提升至模 E²。 -/
theorem critical_jet_lift [PerfectField K] {B E U V : K[X]}
    (hs : Squarefree B) (hE : E ∣ B)
    (hu : B ∣ derivative B * derivative U - derivative (derivative B) * U)
    (hv : B ∣ derivative B * derivative V - derivative (derivative B) * V)
    (h : E ∣ U - V) : E ^ 2 ∣ U - V := by
  apply square_dvd_of_dvd_derivative (hs.squarefree_of_dvd hE) h
  -- 先减去两条关系，再用 B' 模 E 可逆，得到两导数的同余。
  have hc : IsCoprime B (derivative B) := PerfectField.separable_iff_squarefree.mpr hs
  apply (hc.of_isCoprime_of_dvd_left hE).dvd_of_dvd_mul_left
  rw [map_sub, show derivative B * (derivative U - derivative V) =
    ((derivative B * derivative U - derivative (derivative B) * U) -
      (derivative B * derivative V - derivative (derivative B) * V)) +
        derivative (derivative B) * (U - V) by ring]
  exact dvd_add (hE.trans (dvd_sub hu hv)) (dvd_mul_of_dvd_right h _)

/-- 固定 E、J、D 和目标 F 的一行上，所有 C 给出相同的模 E² 临界类。 -/
theorem wronskian_row_lift [PerfectField K] {E J D F A A' C C' : K[X]}
    (hs : Squarefree (E * D)) (hc : IsCoprime E J)
    (h : E * A + J * C = F) (h' : E * A' + J * C' = F) :
    E ^ 2 ∣ wronskian (E * D) C - wronskian (E * D) C' := by
  apply critical_jet_lift hs (dvd_mul_right E D) (wronskian_jet _ _) (wronskian_jet _ _)
  apply hc.dvd_of_dvd_mul_left
  rw [mul_sub]
  have hd := dvd_sub (wronskian_row_residue E J A C D F h)
    (wronskian_row_residue E J A' C' D F h')
  rwa [add_sub_add_right_eq_sub] at hd

end

end FFSum

end CriticalJets

section CriticalCartier

/-!
# 特征三下的 Cartier 分量

将 Laurent 分量的运算转为普通多项式运算。在三元域中，负二阶导数
正好是次数模三余二的分量的立方。由于 B³ 是立方，分式 K/B² 的
Cartier 分量为零可直接写作 cartier (B*K) = 0。
-/

open Polynomial hiding wronskian

namespace FFSum

noncomputable section

/-- 任意三个相邻整数中有一个被三整除，故三阶形式导数恒零。 -/
theorem derivative_third (f : Poly) :
    derivative (derivative (derivative f)) = 0 := by
  ext n
  have h : ∀ x : ZMod 3, (x + 1 + 1 + 1) * (x + 1 + 1) * (x + 1) = 0 := by decide
  simp only [coeff_derivative, coeff_zero, Nat.cast_add, Nat.cast_one]
  rw [mul_assoc, mul_assoc, ← mul_assoc (_ + 1 + 1 + 1), h, mul_zero]

/-- 三元域上的 Frobenius 在系数上为恒等，故变量代换就是立方。 -/
theorem expand_three (f : Poly) : expand (ZMod 3) 3 f = f ^ 3 := by
  have he := map_frobenius_expand 3 f
  rwa [ZMod.frobenius_zmod, Polynomial.map_id] at he

/-- 导数为零时通过每三位取一个系数开立方。 -/
theorem cube_contract {f : Poly} (h : derivative f = 0) :
    contract 3 f ^ 3 = f := by
  rw [← expand_three, expand_contract 3 h (by decide)]

/-- 取出次数模三余二的所有项，舍去余二并将指数除以三。 -/
def cartier (f : Poly) : Poly := contract 3 (-(derivative (derivative f)))

/-- Cartier 分量的系数公式。 -/
theorem coeff_cartier (f : Poly) (n : ℕ) :
    (cartier f).coeff n = f.coeff (n * 3 + 2) := by
  have h : (3 : ZMod 3) = 0 := by decide
  have e : (1 : ZMod 3) + 1 = -1 := by decide
  rw [cartier, coeff_contract (by decide : 3 ≠ 0)]
  simp only [coeff_neg, coeff_derivative, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat, h, mul_zero, zero_add, e, mul_one, mul_neg, neg_neg]

/-- 在多项式环中得到精确的负二阶导数，无需分式微分。 -/
theorem cartier_cube (f : Poly) :
    cartier f ^ 3 = -derivative (derivative f) := by
  apply cube_contract
  rw [map_neg, derivative_third, neg_zero]

/-- Cartier 的核可以用二阶导数刻画。 -/
theorem cartier_eq_zero (f : Poly) :
    cartier f = 0 ↔ derivative (derivative f) = 0 := by
  rw [← pow_eq_zero_iff (by decide : 3 ≠ 0), cartier_cube, neg_eq_zero]

/-- 分量提取保持加法。 -/
theorem cartier_add (f g : Poly) : cartier (f + g) = cartier f + cartier g := by
  ext n
  simp only [coeff_cartier, coeff_add]

/-- 分量提取保持减法。 -/
theorem cartier_sub (f g : Poly) : cartier (f - g) = cartier f - cartier g := by
  ext n
  simp only [coeff_cartier, coeff_sub]

/-- 分量提取将立方因子变为一次因子。 -/
theorem cartier_mul_cube (f g : Poly) : cartier (f * g ^ 3) = cartier f * g := by
  apply frobenius_inj Poly 3
  simp only [frobenius_def, mul_pow, cartier_cube, derivative_mul, derivative_cube,
    mul_zero, add_zero, neg_mul]

/-- 分量提取可逐项通过任意有限和。 -/
theorem cartier_sum {ι : Type*} (I : Finset ι) (f : ι → Poly) :
    cartier (∑ i ∈ I, f i) = ∑ i ∈ I, cartier (f i) := by
  ext n
  simp only [coeff_cartier, finsetSum_coeff]

/-- W(B,C)/B² 是商 C/B 的导数。乘以 B³ 后可直接验证核条件。 -/
theorem cartier_wronskian (B C : Poly) : cartier (B * wronskian B C) = 0 := by
  have hc : (3 : Poly) = 0 := by
    simpa using CharP.cast_eq_zero Poly 3
  have hw : B * wronskian B C = derivative (B * B * C) := by
    unfold wronskian Polynomial.wronskian
    rw [derivative_mul, derivative_mul]
    linear_combination -(B * derivative B * C) * hc
  rw [hw, cartier_eq_zero, derivative_third]

/-- 分量非零时，其最高次数由原多项式的次数控制。 -/
theorem cartier_degree {f : Poly} (hf : cartier f ≠ 0) :
    (cartier f).natDegree * 3 + 2 ≤ f.natDegree := by
  apply le_of_not_gt
  intro h
  have ht := coeff_eq_zero_of_natDegree_lt h
  rw [← coeff_cartier, coeff_natDegree] at ht
  exact (leadingCoeff_ne_zero.mpr hf) ht

/-- 首一且次数模三余二时，最高项正好保留，次数界取等。 -/
theorem cartier_top {f : Poly} (hm : f.Monic) (hr : f.natDegree % 3 = 2) :
    (cartier f).Monic ∧ (cartier f).natDegree * 3 + 2 = f.natDegree := by
  let k := f.natDegree / 3
  have hk : k * 3 + 2 = f.natDegree := by unfold k; omega
  have hcoeff : (cartier f).coeff k = 1 := by
    rw [coeff_cartier, hk, hm.coeff_natDegree]
  have hne : cartier f ≠ 0 := by
    intro he
    rw [he, coeff_zero] at hcoeff
    exact zero_ne_one hcoeff
  have hle : (cartier f).natDegree ≤ k := by
    have := cartier_degree hne
    omega
  have he := natDegree_eq_of_le_of_coeff_ne_zero hle (hcoeff.trans_ne one_ne_zero)
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one k hle hcoeff, by rw [he, hk]⟩

end
end FFSum

end CriticalCartier

section CriticalPair

/-!
# 临界格的整值配对

本节特化 S. Chen 第 11.4 节到三元域。记两个对偶条件的参数为 u,v。
由于二阶导数是负立方，模 B 的条件可由无平方性直接提升为整值性。
全程保留分母 B，将配对表示成 cartier (B*(f*g))。
-/

open Polynomial
open scoped Classical

namespace FFSum.Critical

noncomputable section

/-- 规定模 B 的一阶导数等于自身乘 u。 -/
def jet (B u f : Poly) : Prop := B ∣ derivative f - u * f

/-- 对偶两边的一阶数据之和与分母相容。 -/
def dual (B u v : Poly) : Prop :=
  B ∣ derivative (derivative B) - derivative B * (u + v)

variable {B u v f g : Poly}

/-- 无平方性保证 B' 模 B 可逆，可为任意 u 找到互补参数 v。 -/
theorem dual_exists (hs : Squarefree B) (u : Poly) : ∃ v, dual B u v := by
  have hc : IsCoprime B (derivative B) := PerfectField.separable_iff_squarefree.mpr hs
  obtain ⟨a,b,h⟩ := hc
  refine ⟨b * derivative (derivative B) - u, a * derivative (derivative B), ?_⟩
  linear_combination -(derivative (derivative B)) * h

/-- 临界格含零。 -/
theorem jet_zero (B u : Poly) : jet B u 0 := by simp [jet]

/-- 临界格对加法封闭。 -/
theorem jet.add (hf : jet B u f) (hg : jet B u g) : jet B u (f + g) := by
  unfold jet
  rw [map_add, mul_add, add_sub_add_comm]
  exact dvd_add hf hg

/-- 临界格对减法封闭。 -/
theorem jet.sub (hf : jet B u f) (hg : jet B u g) : jet B u (f - g) := by
  unfold jet
  rw [map_sub, mul_sub, sub_sub_sub_comm]
  exact dvd_sub hf hg

/-- 乘积的参数为两个参数之和。 -/
theorem jet.mul (hf : jet B u f) (hg : jet B v g) : jet B (u + v) (f * g) := by
  have ha : B ∣ (derivative f - u * f) * g := dvd_mul_of_dvd_left hf _
  have hb : B ∣ f * (derivative g - v * g) := dvd_mul_of_dvd_right hg _
  unfold jet
  rw [derivative_mul, show derivative f * g + f * derivative g - (u + v) * (f * g) =
    (derivative f - u * f) * g + f * (derivative g - v * g) by ring]
  exact dvd_add ha hb

/-- 导数为零的多项式可以作为格上的标量。 -/
theorem jet.mul_flat (hf : jet B u f) (hg : derivative g = 0) : jet B u (f * g) := by
  have h : jet B 0 g := by simp [jet, hg]
  simpa only [add_zero] using hf.mul h

/-- 乘以任意立方仍在格中。 -/
theorem jet.mul_cube (hf : jet B u f) (g : Poly) : jet B u (f * g ^ 3) :=
  hf.mul_flat (derivative_cube g)

/-- 有限和保持同一模条件。 -/
theorem jet.sum {ι : Type*} (I : Finset ι) {F : ι → Poly}
    (h : ∀ i ∈ I, jet B u (F i)) : jet B u (∑ i ∈ I, F i) := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact jet_zero _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

/-- 所有 B³ 的倍数都满足模条件。 -/
theorem jet_cube_multiple (B u f : Poly) : jet B u (B ^ 3 * f) := by
  unfold jet
  rw [derivative_mul, derivative_cube, zero_mul, zero_add]
  have hd : B ∣ B ^ 3 := dvd_pow_self B (by decide : 3 ≠ 0)
  exact dvd_sub (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _)

/-- 两个互补条件消去 (Bfg)'' 中不含 B 的项。 -/
theorem dvd_derivative₂ (hd : dual B u v) (hf : jet B u f) (hg : jet B v g) :
    B ∣ derivative (derivative (B * (f * g))) := by
  obtain ⟨r,hr⟩ := hd
  obtain ⟨s,hs⟩ := hf.mul hg
  refine ⟨derivative (derivative (f*g)) + 2 * derivative B * s + r * (f*g), ?_⟩
  -- B'' 与两项 B' 各贡献一次 (u+v)B'fg。特征三使总和为零。
  have h3 : (3 : Poly) = 0 := by simpa using CharP.cast_eq_zero Poly 3
  rw [derivative_mul (f := B), map_add, derivative_mul (f := derivative B),
    derivative_mul (f := B)]
  linear_combination f*g * hr + 2 * derivative B * hs +
    derivative B * (u+v) * f * g * h3

/-- 整值性。上面的二阶导数恰为负的立方，无平方性允许去掉三次幂。 -/
theorem dvd_cartier (hs : Squarefree B) (hd : dual B u v)
    (hf : jet B u f) (hg : jet B v g) :
    B ∣ cartier (B * (f * g)) := by
  rw [← hs.dvd_pow_iff_dvd (by decide : 3 ≠ 0), cartier_cube, dvd_neg]
  exact dvd_derivative₂ hd hf hg

/-- 有非零配对时，两个多项式的次数之和有统一下界。 -/
theorem pair_degree (hs : Squarefree B) (hd : dual B u v)
    (hf : jet B u f) (hg : jet B v g) (hne : cartier (B * (f * g)) ≠ 0) :
    2 * B.natDegree + 2 ≤ f.natDegree + g.natDegree := by
  have h₁ := natDegree_le_of_dvd (dvd_cartier hs hd hf hg) hne
  have h₂ := cartier_degree hne
  have h₃ := natDegree_mul_le (p := B) (q := f*g)
  have h₄ := natDegree_mul_le (p := f) (q := g)
  omega

/-- 当模三的次数匹配时，两端最高项的乘积保留在 Cartier 分量中。 -/
theorem pair_top_degree (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hf : jet B u f) (hg : jet B v g) (mf : f.Monic) (mg : g.Monic)
    (hr : (B.natDegree + (f.natDegree + g.natDegree)) % 3 = 2) :
    2 * B.natDegree + 2 ≤ f.natDegree + g.natDegree := by
  have h := hm.mul (mf.mul mg)
  have hn := hm.natDegree_mul (mf.mul mg)
  rw [mf.natDegree_mul mg] at hn
  apply pair_degree hs hd hf hg
  exact (cartier_top h (hn.symm ▸ hr)).1.ne_zero

/-- 互补次数正好达到下界时，配对的分子等于首一分母。 -/
theorem pair_top (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hf : jet B u f) (hg : jet B v g) (mf : f.Monic) (mg : g.Monic)
    (he : f.natDegree + g.natDegree = 2 * B.natDegree + 2) :
    cartier (B * (f * g)) = B := by
  have hm' := hm.mul (mf.mul mg)
  have hn := hm.natDegree_mul (mf.mul mg)
  rw [mf.natDegree_mul mg, he] at hn
  have hr : (B * (f*g)).natDegree % 3 = 2 := by omega
  obtain ⟨hm₁,hn₁⟩ := cartier_top hm' hr
  exact eq_of_monic_of_dvd_of_natDegree_le hm hm₁ (dvd_cartier hs hd hf hg)
    (by omega)

end
end FFSum.Critical

end CriticalPair

section CriticalMinimal

/-!
# 一阶同余格中的最低次数和指标

三次幂标量不改变次数模三的余类。每个余类挑出一个最低次数的首一元。
低于这三条起点的系数位置能自由编码到模 B 的余类环，因为若两个编码
相同，它们的差将给出一个次数更小的一阶同余解。这给出指标的上界。
-/

open Polynomial Finset
open scoped Classical

namespace FFSum.Critical

noncomputable section

/-- 三个按次数余类排列的最低首一元，以及其极小性。 -/
structure Minimal (B u : Poly) (U : Fin 3 → Poly) : Prop where
  monic : ∀ i, (U i).Monic
  congr : ∀ i, jet B u (U i)
  residue : ∀ i, (U i).natDegree % 3 = i.val
  least : ∀ i f, jet B u f → f ≠ 0 → f.natDegree % 3 = i.val →
    (U i).natDegree ≤ f.natDegree

variable {B u v : Poly} {U V : Fin 3 → Poly}

/-- 在每个次数余类取最低的首一解。B³ 乘 X 的小次幂保证可取。 -/
theorem minimal_exists (hm : B.Monic) (u : Poly) : ∃ U, Minimal B u U := by
  let P := fun (i : Fin 3) (n : ℕ) =>
    ∃ f : Poly, f.Monic ∧ jet B u f ∧ f.natDegree = n ∧ n % 3 = i.val
  have ex (i : Fin 3) : ∃ n, P i n := by
    refine ⟨3 * B.natDegree + i.val, B ^ 3 * X ^ i.val, (hm.pow _).mul (monic_X_pow _),
      jet_cube_multiple _ _ _, ?_, by omega⟩
    rw [Monic.natDegree_mul (hm.pow 3) (monic_X_pow _), natDegree_pow, natDegree_X_pow]
  choose U hU hj hn hr using fun i => Nat.find_spec (ex i)
  refine ⟨U, hU, hj, fun i => (congrArg (fun n => n % 3) (hn i)).trans (hr i), ?_⟩
  intro i f hf hz hmod
  rw [hn]
  apply Nat.find_min' (ex i)
  -- 任意非零解都能除以首系数而保持次数和同余。
  refine ⟨f * C f.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hz, hf.mul_flat derivative_C,
    natDegree_mul_leadingCoeff_self_inv _, hmod⟩

/-- 每个余类中尚未出现的次数，按该余类内的序号编码。 -/
abbrev Missing (U : Fin 3 → Poly) :=
  Σ i : Fin 3, Fin ((U i).natDegree / 3)

/-- 缺失次数的具体整数值。 -/
def gapIndex (i : Missing U) : ℕ := 3 * i.2.val + i.1.val

/-- 同余类及其序号可从次数唯一恢复。 -/
theorem gapIndex_injective (U : Fin 3 → Poly) : Function.Injective (gapIndex (U := U)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  change 3 * a.val + i.val = 3 * b.val + j.val at h
  have hij : i = j := Fin.ext (by omega)
  subst j
  have hab : a = b := Fin.ext (by omega)
  subst b
  rfl

/-- 只在缺失次数填入给定系数。 -/
def sparse (x : Missing U → ZMod 3) : Poly :=
  ∑ i, monomial (gapIndex i) (x i)

/-- 由次数互异可读回每个系数。 -/
theorem sparse_coeff (x : Missing U → ZMod 3) (i : Missing U) :
    (sparse x).coeff (gapIndex i) = x i := by
  rw [sparse, finsetSum_coeff, sum_eq_single_of_mem i (mem_univ i)]
  · rw [coeff_monomial, Finsupp.single_apply, ite_eq_left rfl]
  · intro j _ hji
    rw [coeff_monomial, Finsupp.single_apply, ite_eq_right ((gapIndex_injective U).ne hji)]

/-- 不在缺失次数集合里的系数恒为零。 -/
theorem sparse_outside (x : Missing U → ZMod 3) (n : ℕ)
    (h : ∀ i : Missing U, gapIndex i ≠ n) : (sparse x).coeff n = 0 := by
  rw [sparse, finsetSum_coeff]
  exact sum_eq_zero fun i _ => by rw [coeff_monomial, Finsupp.single_apply, ite_eq_right (h i)]

/-- 两个编码的差只要属于格，就已经相同。 -/
theorem Minimal.separate (hU : Minimal B u U) (x y : Missing U → ZMod 3)
    (h : jet B u (sparse x - sparse y)) : x = y := by
  have he : sparse x - sparse y = 0 := by
    by_contra hne
    let n := (sparse x - sparse y).natDegree
    have hi : ∃ i : Missing U, gapIndex i = n := by
      by_contra! hb
      have hh : (sparse x - sparse y).coeff n ≠ 0 := leadingCoeff_ne_zero.mpr hne
      rw [coeff_sub, sparse_outside x n hb, sparse_outside y n hb, sub_zero] at hh
      exact hh rfl
    obtain ⟨⟨i,j⟩,hi⟩ := hi
    change 3 * j.val + i.val = n at hi
    have hn : n % 3 = i.val := by omega
    have hl : (U i).natDegree ≤ n := hU.least i _ h hne hn
    have hj := j.isLt
    omega
  funext i
  rw [← sparse_coeff x i, ← sparse_coeff y i, sub_eq_zero.mp he]

/-- 模 B 的导数差编码缺失次数，给出缺失次数总数至多 deg B。 -/
theorem Minimal.missing_le (hU : Minimal B u U) (hm : B.Monic) :
    ∑ i, (U i).natDegree / 3 ≤ B.natDegree := by
  -- 幂基把余类环具体化为 deg B 个三元系数。
  let e := (AdjoinRoot.powerBasis hm.ne_zero).basis.equivFun
  let code : (Missing U → ZMod 3) → (Fin B.natDegree → ZMod 3) :=
    fun x => e (AdjoinRoot.mk B (derivative (sparse x) - u * sparse x))
  have hc : Function.Injective code := by
    intro x y he
    apply hU.separate
    have he' := e.injective he
    unfold jet
    rw [← AdjoinRoot.mk_eq_zero, derivative_sub, mul_sub, sub_sub_sub_comm, map_sub, sub_eq_zero]
    exact he'
  have hcard := Fintype.card_le_of_injective code hc
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_sigma] at hcard
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (3 : ℕ))).mp hcard

/-- 每个余类的最低次数之和至多 3deg B 加上余数之和。 -/
theorem Minimal.degree_total (hU : Minimal B u U) (hm : B.Monic) :
    ∑ i, (U i).natDegree ≤ 3 * B.natDegree + 3 := by
  have ht := hU.missing_le hm
  have hr (i : Fin 3) := hU.residue i
  have h₀ := hr 0
  have h₁ := hr 1
  have h₂ := hr 2
  simp only [Fin.sum_univ_three] at ht ⊢
  omega

end
end FFSum.Critical

end CriticalMinimal

section CriticalDual

/-!
# 三元域上的互补次数与正交基

模三互补的三个配对必有非零最高项。逐项下界与两边格的指标上界
恰好相等，故这些配对均为一。此时按右边的次数归纳即可消去其余配对。
此论证直接使用特征三的二阶导数恒等式，无需计算纯不可分扩张的范数。
-/

open Polynomial Finset
open scoped Classical

namespace FFSum.Critical

noncomputable section

variable {B u v : Poly} {U V : Fin 3 → Poly}

/-- 模三余数的互补置换，使左、右两边次数之和与 2 deg B + 2 同余。 -/
def complement (B : Poly) : Fin 3 ≃ Fin 3 where
  toFun i := ⟨(2 * B.natDegree + 2 - i.val) % 3, by omega⟩
  invFun i := ⟨(2 * B.natDegree + 2 - i.val) % 3, by omega⟩
  left_inv i := by apply Fin.ext; simp only; omega
  right_inv i := by apply Fin.ext; simp only; omega

/-- 匹配余数后每个次数下界都取等。 -/
theorem complementary_degree (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hU : Minimal B u U) (hV : Minimal B v V) (i : Fin 3) :
    (U i).natDegree + (V (complement B i)).natDegree = 2 * B.natDegree + 2 := by
  have hlo (j : Fin 3) : 2 * B.natDegree + 2 ≤
      (U j).natDegree + (V (complement B j)).natDegree := by
    apply pair_top_degree hm hs hd (hU.congr j) (hV.congr _) (hU.monic j) (hV.monic _)
    have hx := hU.residue j
    have hy := hV.residue (complement B j)
    change _ = (2 * B.natDegree + 2 - j.val) % 3 at hy
    omega
  -- 两个指标上界相加恰为三个下界之和，故无一项可以严格偏大。
  have hu := hU.degree_total hm
  have hv : ∑ j, (V (complement B j)).natDegree ≤ 3 * B.natDegree + 3 := by
    rw [Equiv.sum_comp (complement B) (fun k => (V k).natDegree)]
    exact hV.degree_total hm
  rw [Fin.sum_univ_three] at hu hv
  have h₀ := hlo 0
  have h₁ := hlo 1
  have h₂ := hlo 2
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> omega

/-- 按互补次序将两个三元组排列，暂不要求非对角配对为零。 -/
structure Matched (B u v : Poly) (U V : Fin 3 → Poly) : Prop where
  left : Minimal B u U
  rightMonic : ∀ i, (V i).Monic
  rightJet : ∀ i, jet B v (V i)
  degrees : ∀ i, (U i).natDegree + (V i).natDegree = 2 * B.natDegree + 2

/-- 先构造满足互补次数条件的两个三元组。 -/
theorem matched_exists (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v) :
    ∃ U V, Matched B u v U V := by
  obtain ⟨U,hU⟩ := minimal_exists hm u
  obtain ⟨V,hV⟩ := minimal_exists hm v
  exact ⟨U, fun i => V (complement B i), hU, fun _ => hV.monic _, fun _ => hV.congr _,
    complementary_degree hm hs hd hU hV⟩

/-- 右边的三个次数在模三意义下也互异。 -/
theorem Matched.distinct (h : Matched B u v U V) {i j : Fin 3}
    (he : (V i).natDegree % 3 = (V j).natDegree % 3) : i = j := by
  have hi := h.degrees i
  have hj := h.degrees j
  have h₁ := h.left.residue i
  have h₂ := h.left.residue j
  exact Fin.ext (by omega)

/-- 对于严格较小的右次数，校正系数的立方也不会改动待消元的首项。 -/
theorem correction_degree (hm : B.Monic) (h : Matched B u v U V) {i j : Fin 3}
    (hlt : (V j).natDegree < (V i).natDegree)
    {Z c : Poly} (hz : Z.natDegree = (V j).natDegree)
    (hc : cartier (B * (U j * V i)) = B * c) :
    (Z * c ^ 3).natDegree < (V i).natDegree := by
  by_cases hc0 : c = 0
  · rw [hc0, zero_pow (by decide : 3 ≠ 0), mul_zero, natDegree_zero]
    omega
  have hne : cartier (B * (U j * V i)) ≠ 0 := by
    rw [hc]; exact mul_ne_zero hm.ne_zero hc0
  have hk := cartier_degree hne
  rw [hc, natDegree_mul hm.ne_zero hc0, hm.natDegree_mul ((h.left.monic j).mul
    (h.rightMonic i)), (h.left.monic j).natDegree_mul (h.rightMonic i)] at hk
  have hle := natDegree_mul_le (p := Z) (q := c^3)
  rw [natDegree_pow, hz] at hle
  have he := h.degrees j
  have hneq : (V j).natDegree % 3 ≠ (V i).natDegree % 3 := by
    intro hmod
    have := h.distinct hmod
    subst j
    exact lt_irrefl _ hlt
  omega

/-- 若每一项次数低于一个首一多项式，则它们的和仍然严格低于该多项式。 -/
theorem degree_sum_below {ι : Type*} {g : Poly} (hg : g.Monic)
    (I : Finset ι) (f : ι → Poly) (hf : ∀ i ∈ I, (f i).natDegree < g.natDegree) :
    (∑ i ∈ I, f i).degree < g.degree := by
  induction I using Finset.induction_on with
  | empty =>
    rw [sum_empty, degree_zero]
    exact bot_lt_iff_ne_bot.mpr (mt degree_eq_bot.mp hg.ne_zero)
  | @insert i I hi ih =>
    rw [sum_insert hi]
    exact lt_of_le_of_lt (degree_add_le _ _) (max_lt
      (degree_lt_degree (hf i (mem_insert_self _ _)))
      (ih fun j hj => hf j (mem_insert_of_mem hj)))

/-- 一列已经对偶化，保持原来的次数和一阶约束。 -/
def DualColumn (B v : Poly) (U V : Fin 3 → Poly) (i : Fin 3) (z : Poly) : Prop :=
  z.Monic ∧ jet B v z ∧ z.natDegree = (V i).natDegree ∧
    ∀ j, cartier (B * (U j * z)) = if j = i then B else 0

/-- 有限消元所需的配对和。每个已处理的列只改动一个坐标。 -/
theorem correction_pair (J : Finset (Fin 3)) {Z : Fin 3 → Poly}
    (hZ : ∀ j ∈ J, DualColumn B v U V j (Z j)) (c : Fin 3 → Poly) (k : Fin 3) :
    cartier (B * (U k * (∑ j ∈ J, Z j * c j ^ 3))) =
      if k ∈ J then B * c k else 0 := by
  rw [mul_sum, mul_sum, cartier_sum]
  have he (j : Fin 3) (hj : j ∈ J) : cartier (B * (U k * (Z j * c j ^ 3))) =
      if k = j then B * c j else 0 := by
    rw [← mul_assoc (U k), ← mul_assoc B, cartier_mul_cube, (hZ j hj).2.2.2 k]
    split <;> simp
  rw [sum_congr rfl he, sum_ite_eq]

/-- 按右次数由小到大消去三角矩阵。 -/
theorem dual_column_exists (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (h : Matched B u v U V) (i : Fin 3) : ∃ z, DualColumn B v U V i z := by
  generalize hn : (V i).natDegree = n
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    let J := univ.filter fun j => (V j).natDegree < (V i).natDegree
    have hJ (j) : j ∈ J ↔ (V j).natDegree < (V i).natDegree := by simp [J]
    have hex (j) (hj : j ∈ J) : ∃ z, DualColumn B v U V j z := by
      exact ih (V j).natDegree (by rw [← hn]; exact (hJ j).mp hj) j rfl
    choose! Z hZ using hex
    -- 每个配对都整除以 B，所得商作为校正系数。
    choose c hc using fun j => dvd_cartier hs hd (h.left.congr j) (h.rightJet i)
    let R := ∑ j ∈ J, Z j * c j ^ 3
    have hr : R.degree < (V i).degree := by
      apply degree_sum_below (h.rightMonic i) J (fun j => Z j * c j ^ 3)
      intro j hj
      exact correction_degree hm h ((hJ j).mp hj) (hZ j hj).2.2.1 (hc j)
    have hrj : jet B v R :=
      jet.sum J fun j hj => (hZ j hj).2.1.mul_cube (c j)
    refine ⟨V i - R, (h.rightMonic i).sub_of_left hr, (h.rightJet i).sub hrj,
      natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hr), ?_⟩
    intro k
    rw [mul_sub, mul_sub, cartier_sub, correction_pair J hZ c k]
    by_cases hk : k ∈ J
    · have hki : k ≠ i := by
        intro he
        subst k
        exact lt_irrefl _ ((hJ i).mp hk)
      rw [ite_eq_left hk, hc k, sub_self, ite_eq_right hki]
    rw [ite_eq_right hk, sub_zero]
    by_cases he : k = i
    · subst k
      rw [ite_eq_left rfl]
      exact pair_top hm hs hd (h.left.congr _) (h.rightJet _)
        (h.left.monic _) (h.rightMonic _) (h.degrees _)
    -- 余下的非对角项次数不足，故本来就是零。
    rw [ite_eq_right he]
    by_contra hne
    have hh := pair_degree hs hd (h.left.congr k) (h.rightJet i) hne
    have hle := le_of_not_gt (mt (hJ k).mpr hk)
    have hdeg := h.degrees k
    exact he (h.distinct (by omega))

/-- 两个互补的三元组可以选成对偶的首一基。 -/
theorem dual_bases (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v) :
    ∃ U V, Matched B u v U V ∧
      ∀ i j, cartier (B * (U i * V j)) = if i = j then B else 0 := by
  obtain ⟨U,V,h⟩ := matched_exists hm hs hd
  choose Z hZ using dual_column_exists hm hs hd h
  refine ⟨U,Z,⟨h.left, fun i => (hZ i).1, fun i => (hZ i).2.1, ?_⟩,
    fun i j => (hZ j).2.2.2 i⟩
  intro i
  rw [(hZ i).2.2.1, h.degrees]

end
end FFSum.Critical

end CriticalDual

section CriticalCoordinates

/-!
# 三元临界格的坐标与点积

对偶关系直接读出每个坐标。为了验证展开完备，只须说明一个非零多项式
与某个互补基元相乘后在 Cartier 分量中保留最高项。这样的论证也给出
每个坐标的次数界，并把原始乘积上的 Cartier 条件化为普通三元点积。
-/

open Polynomial Finset
open scoped Classical

namespace FFSum.Critical

noncomputable section

variable {B u v : Poly} {U V : Fin 3 → Poly}

/-- 以立方为格上的标量组合三个基元。 -/
def synth (U x : Fin 3 → Poly) : Poly := ∑ i, U i * x i ^ 3

/-- 一阶同余条件对上述组合封闭。 -/
theorem synth_jet (hU : ∀ i, jet B u (U i)) (x : Fin 3 → Poly) :
    jet B u (synth U x) :=
  jet.sum univ fun i _ => (hU i).mul_cube _

/-- 配对为单位阵，此处把共同分母 B 留在右端。 -/
def paired (B : Poly) (U V : Fin 3 → Poly) : Prop :=
  ∀ i j, cartier (B * (U i * V j)) = if i = j then B else 0

/-- 对偶关系在互换两组基以后仍然成立。 -/
theorem paired.symm (h : paired B U V) : paired B V U := by
  intro i j
  rw [mul_comm (V i), h j i]
  simp only [eq_comm]

/-- 以一个基元测试另一个格的组合即可读出相应坐标。 -/
theorem paired.observe (h : paired B U V) (x : Fin 3 → Poly) (i : Fin 3) :
    cartier (B * (U i * synth V x)) = B * x i := by
  rw [synth, mul_sum, mul_sum, cartier_sum]
  have he (j : Fin 3) : cartier (B * (U i * (V j * x j ^ 3))) =
      if i = j then B * x j else 0 := by
    rw [← mul_assoc (U i), ← mul_assoc B, cartier_mul_cube, h i j]
    split <;> simp
  rw [sum_congr rfl (fun j _ => he j), sum_ite_eq, ite_eq_left (mem_univ i)]

/-- 一个三次幂线性展开至多有一种。 -/
theorem paired.injective (h : paired B U V) (hb : B ≠ 0) :
    Function.Injective (synth V) := by
  intro x y he
  funext i
  apply mul_left_cancel₀ hb
  rw [← h.observe x i, ← h.observe y i, he]

/-- 选取三个不同次数余类作为检测元时，没有非零元能逃过全部配对。 -/
theorem detect_zero (hm : B.Monic) (hv : ∀ i, (V i).Monic)
    (hr : ∀ r : Fin 3, ∃ i, (V i).natDegree % 3 = r.val)
    (f : Poly) (h : ∀ i, cartier (B * (V i * f)) = 0) : f = 0 := by
  by_contra hf
  -- 使总次数同余于二，最高系数便能在 Cartier 分量中读到。
  let r : Fin 3 := ⟨2 - (B.natDegree + f.natDegree) % 3, by omega⟩
  obtain ⟨i,hi⟩ := hr r
  let P := B * (V i * f)
  have hn : P ≠ 0 := mul_ne_zero hm.ne_zero (mul_ne_zero (hv i).ne_zero hf)
  have hdeg : P.natDegree / 3 * 3 + 2 = P.natDegree := by
    have hp : P.natDegree = B.natDegree + ((V i).natDegree + f.natDegree) := by
      rw [show P = B * (V i * f) from rfl,
        natDegree_mul hm.ne_zero (mul_ne_zero (hv i).ne_zero hf),
        natDegree_mul (hv i).ne_zero hf]
    change _ = 2 - (B.natDegree + f.natDegree) % 3 at hi
    omega
  have hz : cartier P = 0 := h i
  have hc := coeff_cartier P (P.natDegree / 3)
  rw [hz, coeff_zero, hdeg, coeff_natDegree] at hc
  exact (leadingCoeff_ne_zero.mpr hn) hc.symm

/-- 余类互异的三元组自动覆盖三个余数。 -/
theorem complete_residues (h : Function.Injective
    (fun i => (⟨(U i).natDegree % 3, by omega⟩ : Fin 3))) :
    ∀ r : Fin 3, ∃ i, (U i).natDegree % 3 = r.val := by
  intro r
  obtain ⟨i,hi⟩ := (Finite.surjective_of_injective h) r
  exact ⟨i, congrArg Fin.val hi⟩

/-- 在互补次数排列下，任何左格元素都有展开。 -/
theorem Matched.exists_left (h : Matched B u v U V) (hp : paired B U V)
    (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v) {f : Poly} (hf : jet B u f) :
    ∃ x, synth U x = f := by
  -- 逐个除去分母，得到实际的多项式坐标。
  choose x hx using fun i => dvd_cartier hs hd hf (h.rightJet i)
  refine ⟨x, sub_eq_zero.mp ?_⟩
  apply detect_zero hm h.rightMonic
    (complete_residues (fun _ _ he => h.distinct (congrArg Fin.val he)))
  intro i
  rw [mul_sub, mul_sub, cartier_sub, hp.symm.observe, mul_comm (V i) f, hx i, sub_self]

/-- 右格展开使用同一整值性和左格的已知余数。 -/
theorem Matched.exists_right (h : Matched B u v U V) (hp : paired B U V)
    (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v) {f : Poly} (hf : jet B v f) :
    ∃ y, synth V y = f := by
  choose y hy using fun i => dvd_cartier hs hd (h.left.congr i) hf
  refine ⟨y, sub_eq_zero.mp ?_⟩
  apply detect_zero hm h.left.monic (fun i => ⟨i, h.left.residue i⟩)
  intro i
  rw [mul_sub, mul_sub, cartier_sub, hp.observe, hy i, sub_self]

/-- 两个组合之间的配对分子是 B 乘通常的点积。 -/
theorem paired.dot (h : paired B U V) (x y : Fin 3 → Poly) :
    cartier (B * (synth U x * synth V y)) = B * ∑ i, x i * y i := by
  rw [show synth U x = ∑ i, U i * x i ^ 3 from rfl,
    sum_mul, mul_sum, cartier_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [show B * (U i * x i ^ 3 * synth V y) =
      (B * (U i * synth V y)) * x i ^ 3 by ring,
    cartier_mul_cube, h.observe]
  ring

/-- 去掉非零分母即得到原始临界条件的等价式。 -/
theorem paired.zero_iff (h : paired B U V) (hb : B ≠ 0) (x y : Fin 3 → Poly) :
    cartier (B * (synth U x * synth V y)) = 0 ↔ ∑ i, x i * y i = 0 := by
  rw [h.dot, mul_eq_zero, or_iff_right hb]

/-- 任一非零坐标的次数贡献都不会超过原多项式的次数。 -/
theorem paired.degree_contribution (h : paired B U V) (hb : B ≠ 0)
    (hd : ∀ i, (U i).natDegree + (V i).natDegree = 2 * B.natDegree + 2)
    (y : Fin 3 → Poly) (i : Fin 3) (hy : y i ≠ 0) :
    (V i).natDegree + 3 * (y i).natDegree ≤ (synth V y).natDegree := by
  have hn : cartier (B * (U i * synth V y)) ≠ 0 := by
    rw [h.observe]; exact mul_ne_zero hb hy
  have h₁ := cartier_degree hn
  rw [h.observe, natDegree_mul hb hy] at h₁
  have h₂ := natDegree_mul_le (p := B) (q := U i * synth V y)
  have h₃ := natDegree_mul_le (p := U i) (q := synth V y)
  have h₄ := hd i
  omega

/-- 坐标按模 M 固定时，合成所得原多项式按模 M³ 固定。反向在 M 与 B 互素时也成立。 -/
theorem paired.mod_iff (h : paired B U V) (x y : Fin 3 → Poly) {M : Poly}
    (hc : IsCoprime M B) : M ^ 3 ∣ synth V x - synth V y ↔ ∀ i, M ∣ x i - y i := by
  constructor
  · rintro ⟨Q,hQ⟩ i
    apply hc.dvd_of_dvd_mul_left
    rw [mul_sub, ← h.observe, ← h.observe, ← cartier_sub,
      ← mul_sub, ← mul_sub, hQ]
    rw [show B * (U i * (M ^ 3 * Q)) = B * (U i * Q) * M ^ 3 by ring, cartier_mul_cube]
    exact dvd_mul_left _ _
  · intro hd
    rw [synth, synth, ← sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [← mul_sub, ← sub_pow_char]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hd i) 3) _

/-- 平方自由的组合不允许三个坐标有公共非常数因子。 -/
theorem primitive_of_squarefree (U x : Fin 3 → Poly) (hs : Squarefree (synth U x))
    {D : Poly} (hd : ∀ i, D ∣ x i) : IsUnit D := by
  apply hs
  apply Finset.dvd_sum
  intro i _
  have hp := pow_dvd_pow_of_dvd (hd i) 3
  exact dvd_mul_of_dvd_right ((show D * D ∣ D ^ 3 by
    rw [pow_succ, sq]
    exact dvd_mul_right _ _).trans hp) _

end
end FFSum.Critical

end CriticalCoordinates

section CriticalSpan

/-!
# 固定首一坐标后的满射性判据

设首一坐标为 P，另两个坐标为 A、B。先只看模 P 的像。
若短窗口不能覆盖余类环，存在非零线性泛函消去该像。
若这个泛函又消去某个非零短多项式的所有倍数，可将任意测试多项式
除以该短多项式，得到泛函对 A 和 B 的所有倍数都为零。
这与三个坐标无公因子矛盾。故每个坏泛函给出完整的 k 个线性约束。
-/

open Polynomial
open scoped Classical

namespace FFSum.Critical

noncomputable section

/-- 长度 k 的自由多项式窗口，即次数严格小于 k。 -/
abbrev Window (k : ℕ) := ↥(degreeLT (ZMod 3) k)

/-- 余类环上的三元线性泛函。 -/
abbrev Test (P : Poly) := Module.Dual (ZMod 3) (AdjoinRoot P)

/-- 三个坐标共同的因子只能是单位。 -/
def primitive (P A B : Poly) : Prop :=
  ∀ D, D ∣ P → D ∣ A → D ∣ B → IsUnit D

/-- 平方自由的左多项式自动给出所需的本原三元组。 -/
theorem primitive_synth (U x : Fin 3 → Poly) (hs : Squarefree (synth U x)) :
    primitive (x 0) (x 1) (x 2) := by
  intro D h₀ h₁ h₂
  apply primitive_of_squarefree U x hs
  intro i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> assumption

/-- 无公因子等价于存在一个线性组合等于一，这里只取所需方向。 -/
theorem primitive.bezout {P A B : Poly} (h : primitive P A B) :
    ∃ x y z, P * x + A * y + B * z = 1 := by
  let d := EuclideanDomain.gcd P A
  let e := EuclideanDomain.gcd d B
  have hed : e ∣ d := EuclideanDomain.gcd_dvd_left _ _
  have he : IsUnit e := h e
    (hed.trans (EuclideanDomain.gcd_dvd_left _ _))
    (hed.trans (EuclideanDomain.gcd_dvd_right _ _))
    (EuclideanDomain.gcd_dvd_right _ _)
  obtain ⟨c,hc⟩ := (he.dvd : e ∣ (1 : Poly))
  refine ⟨EuclideanDomain.gcdA P A * EuclideanDomain.gcdA d B * c,
    EuclideanDomain.gcdB P A * EuclideanDomain.gcdA d B * c, EuclideanDomain.gcdB d B * c, ?_⟩
  have hd : d = _ := EuclideanDomain.gcd_eq_gcd_ab P A
  have heq : e = _ := EuclideanDomain.gcd_eq_gcd_ab d B
  calc
    _ = (d * EuclideanDomain.gcdA d B + B * EuclideanDomain.gcdB d B) * c := by
      linear_combination -(EuclideanDomain.gcdA d B * c) * hd
    _ = 1 := by rw [← heq, ← hc]

/-- 多项式窗口投影到模 P 的余类环。 -/
def residue (P : Poly) (k : ℕ) : Window k →ₗ[ZMod 3] AdjoinRoot P :=
  (AdjoinRoot.mkₐ P).toLinearMap.comp (degreeLT (ZMod 3) k).subtype

/-- 两个自由坐标的线性组合，暂只记录模 P 的值。 -/
def pairMap (P A B : Poly) (k : ℕ) :
    Window k × Window k →ₗ[ZMod 3] AdjoinRoot P :=
  ((LinearMap.mul (ZMod 3) (AdjoinRoot P) (AdjoinRoot.mk P A)).comp (residue P k)).coprod
    ((LinearMap.mul (ZMod 3) (AdjoinRoot P) (AdjoinRoot.mk P B)).comp (residue P k))

/-- 泛函对应的双线性型，第一项限制在短窗口内。 -/
def moment {P : Poly} (k : ℕ) (η : Test P) :
    Window k →ₗ[ZMod 3] Test P where
  toFun f := η.comp (LinearMap.mul (ZMod 3) (AdjoinRoot P) (residue P k f))
  map_add' f g := by
    ext y
    change η (residue P k (f+g) * y) = η (residue P k f * y) + η (residue P k g * y)
    rw [map_add, add_mul, map_add]
  map_smul' c f := by
    ext y
    change η (residue P k (c • f) * y) = c • η (residue P k f * y)
    rw [map_smul, smul_mul_assoc, map_smul]

variable {P A B : Poly} {k : ℕ} {η : Test P}

/-- 非满射时，从对偶映射的非平凡核取出消去泛函。 -/
theorem missing_test (h : ¬ Function.Surjective (pairMap P A B k)) :
    ∃ η : Test P, η ≠ 0 ∧
      (moment k η).flip (AdjoinRoot.mk P A) = 0 ∧
      (moment k η).flip (AdjoinRoot.mk P B) = 0 := by
  have hni : ¬ Function.Injective (pairMap P A B k).dualMap :=
    mt LinearMap.dualMap_injective_iff.mp h
  unfold Function.Injective at hni
  push Not at hni
  obtain ⟨u,v,hu,hne⟩ := hni
  let η := u - v
  have ht : (pairMap P A B k).dualMap η = 0 := by
    rw [show η = u - v from rfl, map_sub, hu, sub_self]
  refine ⟨η, sub_ne_zero.mpr hne, ?_, ?_⟩
  · ext f
    have hh := LinearMap.congr_fun ht (f,0)
    change η (AdjoinRoot.mk P A * residue P k f + AdjoinRoot.mk P B * residue P k 0) = 0 at hh
    change η (residue P k f * AdjoinRoot.mk P A) = 0
    rwa [map_zero, mul_zero, add_zero, mul_comm] at hh
  · ext f
    have hh := LinearMap.congr_fun ht (0,f)
    change η (AdjoinRoot.mk P A * residue P k 0 + AdjoinRoot.mk P B * residue P k f) = 0 at hh
    change η (residue P k f * AdjoinRoot.mk P B) = 0
    rwa [map_zero, mul_zero, zero_add, mul_comm] at hh

/-- 若双线性型有非零左核，将测试多项式除以核中的元素，
短窗口上的零自动推广到任意倍数上的零。 -/
theorem extend_annihilation {f : Window k} (hf : f ≠ 0)
    (hker : moment k η f = 0) (hA : (moment k η).flip (AdjoinRoot.mk P A) = 0)
    (g : Poly) : η (AdjoinRoot.mk P (A * g)) = 0 := by
  have hf' : (f : Poly) ≠ 0 := fun h => hf (Subtype.ext h)
  let r : Window k := ⟨g % (f : Poly), mem_degreeLT.mpr
    ((degree_mod_lt g hf').trans (mem_degreeLT.mp f.2))⟩
  have h₁ := LinearMap.congr_fun hA r
  change η (AdjoinRoot.mk P (g % (f : Poly)) * AdjoinRoot.mk P A) = 0 at h₁
  have h₂ := LinearMap.congr_fun hker (AdjoinRoot.mk P (A * (g / (f : Poly))))
  change η (AdjoinRoot.mk P (f : Poly) * AdjoinRoot.mk P (A * (g / (f : Poly)))) = 0 at h₂
  have he : A * g = g % (f : Poly) * A + (f : Poly) * (A * (g / (f : Poly))) := by
    linear_combination -A * EuclideanDomain.mod_add_div g (f : Poly)
  rw [he, map_add, map_mul, map_mul (AdjoinRoot.mk P) (f : Poly), map_add, h₁, h₂, add_zero]

/-- 对本原三元组，每个非零消去泛函都在短窗口产生 k 个独立条件。 -/
theorem moment_injective (h : primitive P A B) (hne : η ≠ 0)
    (ha : (moment k η).flip (AdjoinRoot.mk P A) = 0)
    (hb : (moment k η).flip (AdjoinRoot.mk P B) = 0) :
    Function.Injective (moment k η) := by
  intro f g he
  by_contra hfg
  have hz : moment k η (f-g) = 0 := by rw [map_sub, he, sub_self]
  have hf := sub_ne_zero.mpr hfg
  obtain ⟨x,y,z,hxyz⟩ := h.bezout
  apply hne
  ext t
  obtain ⟨p,rfl⟩ := (AdjoinRoot.mk_surjective (g := P)) t
  have hp : p = P * (x*p) + A * (y*p) + B * (z*p) := by
    linear_combination -p * hxyz
  change η (AdjoinRoot.mk P p) = 0
  rw [hp, map_add (AdjoinRoot.mk P), map_add (AdjoinRoot.mk P), map_mul (AdjoinRoot.mk P) P, AdjoinRoot.mk_self,
    zero_mul, zero_add, map_add, extend_annihilation hf hz ha, extend_annihilation hf hz hb, add_zero]

end
end FFSum.Critical

end CriticalSpan

section CriticalCount

/-!
# 三个坐标不能覆盖目标窗口的坏集上界

固定首坐标 P。每个坏点贡献一个非零泛函，且这个泛函在每个其余坐标上
恰好给出 k 个独立条件。整个余类环只有 3^(deg P) 个泛函，直接
用并集上界便得到 3^(deg P + 2(L-k))。这里 L 是另两坐标可以放入的
公共窗口长度。这个版本不要求 P 不可约，也允许 P 为常数。
-/

open Polynomial Finset Module
open scoped Classical

namespace FFSum.Critical

noncomputable section

variable {P : Poly} {k L : ℕ} {η : Test P}

/-- 只要窗口容纳完整余数，投影就满射。 -/
theorem residue_onto (hp : P ≠ 0) (hl : P.natDegree ≤ L) :
    Function.Surjective (residue P L) := by
  intro z
  obtain ⟨f,rfl⟩ := (AdjoinRoot.mk_surjective (g := P)) z
  have hf : (f % P).degree < L := by
    apply lt_of_lt_of_le (degree_mod_lt f hp)
    rw [degree_eq_natDegree hp]
    exact_mod_cast hl
  refine ⟨⟨f % P, mem_degreeLT.mpr hf⟩, ?_⟩
  have he := congrArg (AdjoinRoot.mk P) (EuclideanDomain.mod_add_div f P)
  rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at he
  exact he

/-- 将固定泛函沿短乘数变化所得的所有条件合并成一个线性映射。 -/
def tests (L k : ℕ) (η : Test P) : Window L →ₗ[ZMod 3] Module.Dual (ZMod 3) (Window k) :=
  (moment k η).flip.comp (residue P L)

/-- 矩映射单射时，其转置的像覆盖整个短窗口对偶空间。 -/
theorem tests_onto (hp : P ≠ 0) (hl : P.natDegree ≤ L)
    (hinj : Function.Injective (moment k η)) : Function.Surjective (tests L k η) := by
  let : Module.Finite (ZMod 3) (AdjoinRoot P) := (AdjoinRoot.powerBasis hp).finite
  intro t
  obtain ⟨φ,hφ⟩ := (LinearMap.dualMap_surjective_iff.mpr hinj) t
  -- 泛函空间的对偶由余类环本身实现。
  obtain ⟨z,rfl⟩ := (Module.bijective_dual_eval (ZMod 3) (AdjoinRoot P)).2 φ
  obtain ⟨x,rfl⟩ := residue_onto hp hl z
  exact ⟨x,hφ⟩

/-- 多项式窗口有 k 个独立系数。 -/
theorem window_finrank (k : ℕ) : finrank (ZMod 3) (Window k) = k := by
  rw [(degreeLTEquiv (ZMod 3) k).finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- 固定一个消去泛函后，每个坐标最多剩下 L−k 个自由系数。 -/
theorem tests_kernel_card (hp : P ≠ 0) (hl : P.natDegree ≤ L)
    (hinj : Function.Injective (moment k η)) :
    Nat.card (LinearMap.ker (tests L k η)) = 3 ^ (L-k) := by
  have he := (tests L k η).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (tests_onto hp hl hinj), finrank_top, Subspace.dual_finrank_eq,
    window_finrank, window_finrank] at he
  have hr : finrank (ZMod 3) (LinearMap.ker (tests L k η)) = L-k := by omega
  rw [Module.natCard_eq_pow_finrank (K := ZMod 3), hr, Nat.card_eq_fintype_card, ZMod.card]

/-- 余类环的对偶空间与余类环等势。 -/
theorem test_card (hp : P ≠ 0) : Nat.card (Test P) = 3 ^ P.natDegree := by
  let : Module.Finite (ZMod 3) (AdjoinRoot P) := (AdjoinRoot.powerBasis hp).finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod 3), Subspace.dual_finrank_eq,
    Module.finrank_eq_card_basis (AdjoinRoot.powerBasis hp).basis, Fintype.card_fin,
    AdjoinRoot.powerBasis_dim, Nat.card_eq_fintype_card, ZMod.card]

/-- 对每个固定消去泛函，坏点嵌入两个核的积。 -/
theorem count_annihilated (hp : P ≠ 0) (hl : P.natDegree ≤ L)
    (hinj : Function.Injective (moment k η)) (T : Finset (Poly × Poly))
    (hc : ∀ t ∈ T, t.1.degree < L ∧ t.2.degree < L)
    (ht : ∀ t ∈ T, (moment k η).flip (AdjoinRoot.mk P t.1) = 0 ∧
      (moment k η).flip (AdjoinRoot.mk P t.2) = 0) :
    T.card ≤ 3 ^ (2 * (L-k)) := by
  let K := LinearMap.ker (tests L k η)
  let : Finite K := Module.finite_of_finite (ZMod 3)
  let e : ↥T → K × K := fun t =>
    (⟨⟨t.val.1, mem_degreeLT.mpr (hc t.val t.property).1⟩, (ht t.val t.property).1⟩,
      ⟨⟨t.val.2, mem_degreeLT.mpr (hc t.val t.property).2⟩, (ht t.val t.property).2⟩)
  have he : Function.Injective e := by
    intro a b h
    exact Subtype.ext (Prod.ext
      (congrArg (fun x : K × K => (x.1.val : Poly)) h)
      (congrArg (fun x : K × K => (x.2.val : Poly)) h))
  have hle := Nat.card_le_card_of_injective e he
  have hh : Nat.card K = 3 ^ (L-k) := tests_kernel_card hp hl hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_prod, hh, ← pow_add,
    ← two_mul] at hle
  exact hle

/-- 本原三元组中，固定首坐标后，另两坐标无法通过短乘数覆盖余类环的数量上界。
若 2k 大于首坐标次数，就比完整两坐标盒获得指数节省。 -/
theorem count_failed (hp : P ≠ 0) (hl : P.natDegree ≤ L) (T : Finset (Poly × Poly))
    (hc : ∀ t ∈ T, t.1.degree < L ∧ t.2.degree < L)
    (hb : ∀ t ∈ T, primitive P t.1 t.2 ∧ ¬Function.Surjective (pairMap P t.1 t.2 k)) :
    T.card ≤ 3 ^ (P.natDegree + 2 * (L-k)) := by
  let : Module.Finite (ZMod 3) (AdjoinRoot P) := (AdjoinRoot.powerBasis hp).finite
  let : Finite (Test P) := Module.finite_of_finite (ZMod 3)
  let : Fintype (Test P) := Fintype.ofFinite _
  let Ω := univ.filter fun η : Test P => Function.Injective (moment k η)
  let block := fun η : Test P => T.filter fun t =>
    (moment k η).flip (AdjoinRoot.mk P t.1) = 0 ∧
    (moment k η).flip (AdjoinRoot.mk P t.2) = 0
  have hsub : T ⊆ Ω.biUnion block := by
    intro t ht
    obtain ⟨hpr,hfail⟩ := hb t ht
    obtain ⟨η,hne,ha,hb'⟩ := missing_test hfail
    exact mem_biUnion.mpr ⟨η, mem_filter.mpr ⟨mem_univ _, moment_injective hpr hne ha hb'⟩,
      mem_filter.mpr ⟨ht, ha, hb'⟩⟩
  have hblock (η : Test P) (hη : η ∈ Ω) : (block η).card ≤ 3 ^ (2 * (L-k)) := by
    apply count_annihilated hp hl (mem_filter.mp hη).2
    · exact fun t ht => hc t (mem_filter.mp ht).1
    · exact fun _ ht => (mem_filter.mp ht).2
  have hΩ : Ω.card ≤ 3 ^ P.natDegree := by
    rw [← test_card hp, Nat.card_eq_fintype_card]
    exact card_le_univ _
  rw [pow_add]
  exact (card_le_card hsub).trans ((card_biUnion_le_card_mul Ω block _ hblock).trans
    (Nat.mul_le_mul_right _ hΩ))

end
end FFSum.Critical

end CriticalCount

section CriticalCover

/-!
# 补齐临界乘积的高位

先用两个自由坐标在首坐标模数下配出目标余数。最高项所在的坐标
恰好可以承受长除法的商，因而剩余误差逐项补齐。这里保留输入和
输出窗口的实际整数长度，固定的高位与模条件造成的损失可直接扣除。
-/

open Polynomial Finset
open scoped Classical

namespace FFSum.Critical

noncomputable section

/-- 右格低于 h 次的元素能达到所有低于 a 次的目标。 -/
def Covers (B v f : Poly) (h a : ℕ) : Prop :=
  ∀ t : Poly, t.degree < a → ∃ g : Poly,
    jet B v g ∧ g.degree < h ∧ cartier (B * (f * g)) = B * t

/-- 记录合成多项式最高项来自哪个坐标。 -/
def pivot (U x : Fin 3 → Poly) (l : ℕ) (i : Fin 3) : Prop :=
  x i ≠ 0 ∧ (U i).natDegree + 3 * (x i).natDegree = l

variable {B u v : Poly} {U V x : Fin 3 → Poly} {l h a k L : ℕ}

/-- 贡献次数的左坐标形式。 -/
theorem left_degree (hm : B.Monic) (hd : Matched B u v U V) (hp : paired B U V)
    (x : Fin 3 → Poly) (i : Fin 3) (hx : x i ≠ 0) :
    (U i).natDegree + 3 * (x i).natDegree ≤ (synth U x).natDegree :=
  hp.symm.degree_contribution hm.ne_zero
    (fun j => (add_comm _ _).trans (hd.degrees j)) x i hx

/-- 找到最高项所在的坐标。 -/
theorem pivot_exists (hm : B.Monic) (hd : Matched B u v U V) (hp : paired B U V)
    (hx : monicAt l (synth U x)) : ∃ i, pivot U x l i := by
  have he : (∑ i, (U i * x i ^ 3).coeff l) = 1 := by
    rw [← finsetSum_coeff, ← synth, ← hx.2, hx.1.coeff_natDegree]
  by_contra hn
  have hz (i : Fin 3) (_ : i ∈ univ) : (U i * x i ^ 3).coeff l = 0 := by
    by_cases hi : x i = 0
    · simp [hi]
    have hlt : (U i).natDegree + 3 * (x i).natDegree < l := by
      apply lt_of_le_of_ne ((left_degree hm hd hp x i hi).trans hx.2.le)
      exact fun heq => hn ⟨i, hi, heq⟩
    apply coeff_eq_zero_of_natDegree_lt
    exact lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_pow]; exact hlt)
  rw [sum_eq_zero hz] at he
  exact zero_ne_one he

/-- 各左坐标都可嵌入长度 L 的公共窗口。 -/
theorem left_window (hm : B.Monic) (hd : Matched B u v U V) (hp : paired B U V)
    (hx : monicAt l (synth U x)) (hl : ∀ j, l < (U j).natDegree + 3 * L)
    (i : Fin 3) : (x i).degree < L := by
  by_cases hi : x i = 0
  · simp [hi]
  rw [degree_eq_natDegree hi]
  have h₁ := left_degree hm hd hp x i hi
  have h₂ := hl i
  rw [hx.2] at h₁
  exact_mod_cast (show (x i).natDegree < L by omega)

/-- 右边的共同短窗口经立方与基元乘法后仍在所需次数内。 -/
theorem short_term {F y : Poly} (hy : y.degree < k)
    (hk : F.natDegree + 3 * k ≤ h + 2) : (F * y ^ 3).degree < h := by
  by_cases hy0 : y = 0
  · simp [hy0]
  by_cases hf : F = 0
  · simp [hf]
  rw [degree_eq_natDegree hy0] at hy
  have hyn : y.natDegree < k := by exact_mod_cast hy
  rw [degree_eq_natDegree (mul_ne_zero hf (pow_ne_zero 3 hy0)),
    natDegree_mul hf (pow_ne_zero 3 hy0), natDegree_pow]
  exact_mod_cast (show F.natDegree + 3 * y.natDegree < h by omega)

/-- 临界配对消除公共分母后，单个坐标乘积都落在输出盒中。 -/
theorem output_term (hm : B.Monic) (hd : Matched B u v U V) (hp : paired B U V)
    (hx : monicAt l (synth U x)) (ha : l + h ≤ 2 * B.natDegree + 3 * a + 2)
    (j : Fin 3) {y : Poly} (hy : (V j * y ^ 3).degree < h) :
    (x j * y).degree < a := by
  by_cases hj : x j = 0
  · simp [hj]
  by_cases hy0 : y = 0
  · simp [hy0]
  have ht := left_degree hm hd hp x j hj
  rw [hx.2] at ht
  have hjd := hd.degrees j
  rw [degree_eq_natDegree (mul_ne_zero (hd.rightMonic j).ne_zero (pow_ne_zero 3 hy0)),
    natDegree_mul (hd.rightMonic j).ne_zero (pow_ne_zero 3 hy0), natDegree_pow] at hy
  have hny : (V j).natDegree + 3 * y.natDegree < h := by exact_mod_cast hy
  rw [degree_eq_natDegree (mul_ne_zero hj hy0), natDegree_mul hj hy0]
  exact_mod_cast (show (x j).natDegree + y.natDegree < a by omega)

/-- 在首坐标上做长除法。次数限制恰好使校正项仍然可用。 -/
theorem pivot_term (hd : Matched B u v U V) {i : Fin 3}
    (hi : pivot U x l i) (ha : 2 * B.natDegree + 3 * a ≤ l + h)
    {q : Poly} (hq : (x i * q).degree < a) : (V i * q ^ 3).degree < h := by
  by_cases hq0 : q = 0
  · simp [hq0]
  rw [degree_eq_natDegree (mul_ne_zero hi.1 hq0), natDegree_mul hi.1 hq0] at hq
  have hn : (x i).natDegree + q.natDegree < a := by exact_mod_cast hq
  have hl := hi.2
  have hv := hd.degrees i
  rw [degree_eq_natDegree (mul_ne_zero (hd.rightMonic i).ne_zero (pow_ne_zero 3 hq0)),
    natDegree_mul (hd.rightMonic i).ne_zero (pow_ne_zero 3 hq0), natDegree_pow]
  exact_mod_cast (show (V i).natDegree + 3 * q.natDegree < h by omega)

/-- 用右基元的单项校正，配对分子给出相应左坐标的倍数。 -/
theorem pair_component (hp : paired B U V) (x : Fin 3 → Poly) (i : Fin 3) (q : Poly) :
    cartier (B * (synth U x * (V i * q ^ 3))) = B * (x i * q) := by
  rw [← mul_assoc (synth U x), ← mul_assoc B, cartier_mul_cube,
    mul_comm (synth U x), hp.symm.observe, mul_assoc]

/-- 两个短坐标模首坐标满射时，三个坐标给出完整的临界窗口。 -/
theorem covers_of_pairMap (hm : B.Monic) (hd : Matched B u v U V) (hp : paired B U V)
    (hx : monicAt l (synth U x)) {i j r : Fin 3} (hi : pivot U x l i)
    (ha : 2 * B.natDegree + 3 * a ≤ l + h)
    (ha' : l + h ≤ 2 * B.natDegree + 3 * a + 2)
    (hk : ∀ d, (V d).natDegree + 3 * k ≤ h + 2)
    (hmap : Function.Surjective (pairMap (x i) (x j) (x r) k)) :
    Covers B v (synth U x) h a := by
  intro t ht
  -- 先从另外两个坐标中选出目标的余类。
  obtain ⟨⟨y,z⟩,hyz⟩ := hmap (AdjoinRoot.mk (x i) t)
  have hmz : x i ∣ t - (x j * y.val + x r * z.val) := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_add, map_mul, map_mul, sub_eq_zero]
    exact hyz.symm
  obtain ⟨q,hq⟩ := hmz
  have hy := short_term (mem_degreeLT.mp y.property) (hk j)
  have hz := short_term (mem_degreeLT.mp z.property) (hk r)
  -- 差低于输出次数 a，故商 q 在首坐标可容纳的范围内。
  have hres : (x i * q).degree < a := by
    rw [← hq]
    exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt ht
      (lt_of_le_of_lt (degree_add_le _ _) (max_lt
        (output_term hm hd hp hx ha' j hy) (output_term hm hd hp hx ha' r hz))))
  have hqv := pivot_term hd hi ha hres
  refine ⟨V i * q ^ 3 + (V j * y.val ^ 3 + V r * z.val ^ 3),
    ((hd.rightJet i).mul_cube _).add
      (((hd.rightJet j).mul_cube _).add ((hd.rightJet r).mul_cube _)),
    lt_of_le_of_lt (degree_add_le _ _) (max_lt hqv
      (lt_of_le_of_lt (degree_add_le _ _) (max_lt hy hz))), ?_⟩
  rw [mul_add (synth U x), mul_add (synth U x), mul_add B, mul_add B, cartier_add,
    cartier_add, pair_component hp, pair_component hp, pair_component hp]
  linear_combination -B * hq

end
end FFSum.Critical

end CriticalCover

section CriticalBad

/-!
# 不能覆盖临界输出盒的平方自由因子数

把左格的首一元素按最高项的来源和对应的坐标 P 分类。
其余两坐标在公共短盒上若能覆盖模 P 的余数，就能覆盖整个输出盒。
对每个 P 应用双线性消去泛函的计数，再把各层相加。
-/

open Polynomial Finset
open scoped Classical

namespace FFSum.Critical

noncomputable section

variable {B u v : Poly} {U V : Fin 3 → Poly} {l h a k L : ℕ}

/-- 从任一个坐标开始的三项循环枚举全部指标。 -/
theorem fin_three_cycle (i j : Fin 3) : j = i ∨ j = i+1 ∨ j = i+2 := by
  exact (by decide : ∀ i j : Fin 3, j = i ∨ j = i+1 ∨ j = i+2) i j

/-- 平方自由性可在任意循环次序下用来排除公共因子。 -/
theorem primitive_cycle (U x : Fin 3 → Poly) (hs : Squarefree (synth U x))
    (i : Fin 3) : primitive (x i) (x (i+1)) (x (i+2)) := by
  intro D h₀ h₁ h₂
  apply primitive_of_squarefree U x hs
  intro j
  rcases fin_three_cycle i j with rfl | rfl | rfl <;> assumption

/-- 一旦最高项所在的坐标固定，其余两坐标唯一确定原多项式。 -/
theorem remaining_injective (T : Finset Poly) (x : Poly → Fin 3 → Poly)
    (hx : ∀ f ∈ T, synth U (x f) = f) (i : Fin 3) (P : Poly)
    (hfix : ∀ f ∈ T, x f i = P) :
    Set.InjOn (fun f => (x f (i+1),x f (i+2))) ↑T := by
  intro f hf g hg he
  have he' : x f = x g := by
    funext j
    rcases fin_three_cycle i j with rfl | rfl | rfl
    · exact (hfix _ hf).trans (hfix _ hg).symm
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  exact (hx f hf).symm.trans ((congrArg (synth U) he').trans (hx g hg))

/-- 固定一个最高坐标后的坏点界。 -/
theorem bad_slice (hm : B.Monic) (hd : Matched B u v U V) (hp : paired B U V)
    (ha : 2 * B.natDegree + 3 * a ≤ l + h)
    (ha' : l + h ≤ 2 * B.natDegree + 3 * a + 2)
    (hl : ∀ d, l < (U d).natDegree + 3 * L)
    (hk : ∀ d, (V d).natDegree + 3 * k ≤ h + 2)
    (T : Finset Poly) (x : Poly → Fin 3 → Poly)
    (hx : ∀ f ∈ T, synth U (x f) = f)
    (hb : ∀ f ∈ T, monicAt l f ∧ Squarefree f ∧ ¬Covers B v f h a)
    (i : Fin 3) (P : Poly) (hfix : ∀ f ∈ T, x f i = P)
    (hi : ∀ f ∈ T, pivot U (x f) l i) :
    T.card ≤ 3 ^ (L + 2 * (L - k)) := by
  by_cases ht : T.Nonempty
  · obtain ⟨f,hf⟩ := ht
    have hP : P ≠ 0 := (hfix f hf) ▸ (hi f hf).1
    have hm' (g) (hg : g ∈ T) : monicAt l (synth U (x g)) := by
      rw [hx g hg]
      exact (hb g hg).1
    have hL : P.natDegree ≤ L := by
      have hh := left_window hm hd hp (hm' f hf) hl i
      rw [hfix f hf, degree_eq_natDegree hP] at hh
      exact (show P.natDegree < L by exact_mod_cast hh).le
    let r := fun g => (x g (i+1),x g (i+2))
    let S := T.image r
    have hsize : S.card = T.card :=
      card_image_iff.mpr (remaining_injective T x hx i P hfix)
    have hc : ∀ t ∈ S, t.1.degree < L ∧ t.2.degree < L := by
      intro t ht
      obtain ⟨g,hg,rfl⟩ := mem_image.mp ht
      exact ⟨left_window hm hd hp (hm' g hg) hl _, left_window hm hd hp (hm' g hg) hl _⟩
    have hfail : ∀ t ∈ S, primitive P t.1 t.2 ∧
        ¬Function.Surjective (pairMap P t.1 t.2 k) := by
      intro t ht
      obtain ⟨g,hg,rfl⟩ := mem_image.mp ht
      rw [← hfix g hg]
      have hs : Squarefree (synth U (x g)) := by rw [hx g hg]; exact (hb g hg).2.1
      refine ⟨primitive_cycle U _ hs i, ?_⟩
      intro hy
      apply (hb g hg).2.2
      rw [← hx g hg]
      exact covers_of_pairMap hm hd hp (hm' g hg) (j := i+1) (r := i+2)
        (hi g hg) ha ha' hk hy
    rw [← hsize]
    exact (count_failed hP hL S hc hfail).trans
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hL _))
  · rw [not_nonempty_iff_eq_empty.mp ht, card_empty]
    exact Nat.zero_le _

/-- 对任意一对互补格给出有限参数的坏点计数，不使用渐近记号。 -/
theorem bad_count (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hv : Matched B u v U V) (hp : paired B U V)
    (ha : 2 * B.natDegree + 3 * a ≤ l + h)
    (ha' : l + h ≤ 2 * B.natDegree + 3 * a + 2)
    (hl : ∀ d, l < (U d).natDegree + 3 * L)
    (hk : ∀ d, (V d).natDegree + 3 * k ≤ h + 2)
    (T : Finset Poly)
    (hb : ∀ f ∈ T, jet B u f ∧ monicAt l f ∧ Squarefree f ∧ ¬Covers B v f h a) :
    T.card ≤ 3 ^ (1 + L + (L + 2 * (L - k))) := by
  -- 对每个坏点取其三元坐标。最高项给出某个指标和一个非零多项式 P。
  choose! x hx using fun f hf => hv.exists_left hp hm hs hd (hb f hf).1
  let I := (univ : Finset (Fin 3)) ×ˢ vectors L
  let S := fun j : Fin 3 × Poly =>
    T.filter fun g => x g j.1 = j.2 ∧ pivot U (x g) l j.1
  have hsub : T ⊆ I.biUnion S := by
    intro f hf
    have hm' : monicAt l (synth U (x f)) := by rw [hx f hf]; exact (hb f hf).2.1
    obtain ⟨i,hi⟩ := pivot_exists hm hv hp hm'
    refine mem_biUnion.mpr ⟨(i,x f i), mem_product.mpr ⟨mem_univ _, ?_⟩,
      mem_filter.mpr ⟨hf, rfl, hi⟩⟩
    exact mem_vectors.mpr (left_window hm hv hp hm' hl i)
  have hbound (j : Fin 3 × Poly) (_ : j ∈ I) : (S j).card ≤ 3 ^ (L + 2 * (L-k)) := by
    apply bad_slice hm hv hp ha ha' hl hk (S j) x
      (fun g hg => hx g (mem_filter.mp hg).1)
      (fun g hg => (hb g (mem_filter.mp hg).1).2) j.1 j.2
    · exact fun _ hg => (mem_filter.mp hg).2.1
    · exact fun _ hg => (mem_filter.mp hg).2.2
  have hcard : I.card = 3 ^ (1 + L) := by
    unfold I
    rw [card_product, card_univ, Fintype.card_fin,
      card_vectors, pow_add, pow_one]
  rw [pow_add, ← hcard]
  exact (card_le_card hsub).trans (card_biUnion_le_card_mul I S _ hbound)

/-- 平衡格版本。只须对左格非零元素给出次数下界。
令三倍指数为单位，总损失至多 6e+19，主节省为 2z−w。 -/
theorem balanced_bad_count {w z e : ℕ} (hm : B.Monic) (hs : Squarefree B)
    (hd : dual B u v)
    (hbal : ∀ f : Poly, jet B u f → f ≠ 0 → B.natDegree ≤ f.natDegree + e)
    (he : e ≤ z) (hz : z ≤ w) (T : Finset Poly)
    (ht : ∀ f ∈ T, jet B u f ∧ monicAt (B.natDegree + w) f ∧ Squarefree f ∧
      ¬Covers B v f (B.natDegree + z) ((w + z) / 3)) :
    T.card ^ 3 * 3 ^ (2*z) ≤ 3 ^ (4*w + 6*e + 19) := by
  obtain ⟨U,V,hv,hp⟩ := dual_bases hm hs hd
  let L := (w + e) / 3 + 1
  let k := (z - e) / 3
  have hl (i) : B.natDegree + w < (U i).natDegree + 3 * L := by
    have h := hbal _ (hv.left.congr i) (hv.left.monic i).ne_zero
    unfold L
    omega
  have hk (i) : (V i).natDegree + 3 * k ≤ B.natDegree + z + 2 := by
    have h := hbal _ (hv.left.congr i) (hv.left.monic i).ne_zero
    have hi := hv.degrees i
    unfold k
    omega
  have hc := bad_count hm hs hd hv hp (a := (w+z)/3) (h := B.natDegree + z)
    (l := B.natDegree + w) (by omega) (by omega) hl hk T ht
  have hpow := Nat.mul_le_mul_right (3 ^ (2*z)) (Nat.pow_le_pow_left hc 3)
  rw [← pow_mul, ← pow_add] at hpow
  exact hpow.trans (Nat.pow_le_pow_right (by decide) (by unfold k L; omega))

end
end FFSum.Critical

end CriticalBad
