import Conjectures.Goldbach.FfsumOdd.FieldAndSieve

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalBad in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalJets

/-!
# 临界多项式及其模平方的提升

在行方程 E A + J C = F 上，分子、分母的朗斯基行列式记录商的导数。
这里验证 S. Chen《Critical polynomials and factorization patterns》第 11.1 节
的代数恒等式。所有同余条件均写成交叉相乘后的整除式，因此无需挑选逆元。
-/

open Polynomial hiding wronskian

namespace OddGoldbach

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

/-- The Frobenius powers have zero derivative. -/
theorem derivative_flat (z : Poly) : derivative (z ^ 𝓹) = 0 := by
  rw [derivative_pow, CharP.cast_eq_zero 𝓚 𝓹, map_zero, zero_mul, zero_mul]

theorem wronskian_row_translate (E J A C D z : Poly) :
    wronskian (E * D) (C - E * (D * z ^ 𝓹)) = wronskian (E * D) C ∧
    wronskian (J * D) (A + J * (D * z ^ 𝓹)) = wronskian (J * D) A := by
  rw [show C - E * (D * z ^ 𝓹) = C + E * D * (-(z ^ 𝓹)) by ring,
    ← mul_assoc J D, wronskian_translate, wronskian_translate,
    map_neg, derivative_flat]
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

end OddGoldbach

end CriticalJets

namespace OddCarrier

instance charFact : Fact (Nat.Prime 𝓹) := ⟨char_prime⟩
instance charNZ : NeZero 𝓹 := ⟨char_pos.ne'⟩

theorem char_pred : 𝓹 - 1 + 1 = 𝓹 := Nat.sub_add_cancel char_pos
theorem char_step : 𝓹 - 2 + 1 = 𝓹 - 1 := by have := char_ge; omega
theorem char_pred_lt : 𝓹 - 1 < 𝓹 := by have := char_ge; omega
theorem char_pred_c : (↑(𝓹 - 1) : 𝓚) = -1 := by
  rw [Nat.cast_sub char_pos, CharP.cast_eq_zero 𝓚 𝓹, Nat.cast_one, zero_sub]

end OddCarrier

open Polynomial hiding wronskian
namespace OddGoldbach
noncomputable section

/-- The inverse Frobenius on coefficients is needed over extension fields. -/
def flatRoot (f : Poly) : Poly :=
  (contract 𝓹 f).map ((frobeniusEquiv 𝓚 𝓹).symm : 𝓚 →+* 𝓚)

theorem root_contract {f : Poly} (h : derivative f = 0) :
    flatRoot f ^ 𝓹 = f := by
  rw [flatRoot, ← map_frobenius_expand, ← map_expand,
    Polynomial.map_map, frobenius_comp_frobeniusEquiv_symm, Polynomial.map_id,
    expand_contract 𝓹 h char_pos.ne']

theorem flatRoot_mul (f g : Poly) : flatRoot (f * g ^ 𝓹) = flatRoot f * g := by
  rw [flatRoot, ← map_frobenius_expand, map_expand, contract_mul_expand char_pos.ne',
    Polynomial.map_mul, Polynomial.map_map, frobeniusEquiv_symm_comp_frobenius,
    Polynomial.map_id]
  rfl

/-- Extract the coefficients at positions p*n+p-1 and take their p-th roots. -/
def cartier (f : Poly) : Poly := (flatRoot (f * X)).divX

theorem coeff_cartier (f : Poly) (n : ℕ) :
    (cartier f).coeff n = (frobeniusEquiv 𝓚 𝓹).symm (f.coeff (n * 𝓹 + (𝓹 - 1))) := by
  rw [cartier, coeff_divX, flatRoot, coeff_map, coeff_contract char_pos.ne', add_mul,
    one_mul, show n*𝓹+𝓹=n*𝓹+(𝓹-1)+1 by rw [add_assoc,char_pred], coeff_mul_X]
  rfl

theorem cartier_mul_X (f : Poly) : cartier f * X = flatRoot (f * X) := by
  have h : (flatRoot (f * X)).coeff 0 = 0 := by
    rw [flatRoot, coeff_map, coeff_contract char_pos.ne', zero_mul, coeff_mul_X_zero, map_zero]
  rw [← add_zero (cartier f * X), ← C_0, ← h]
  exact divX_mul_X_add (flatRoot (f * X))

theorem cartier_add (f g : Poly) : cartier (f + g) = cartier f + cartier g := by
  ext n
  simp only [coeff_cartier, coeff_add, map_add]

theorem cartier_sub (f g : Poly) : cartier (f - g) = cartier f - cartier g := by
  ext n
  simp only [coeff_cartier, coeff_sub, map_sub]

theorem cartier_zero : cartier 0 = 0 := by
  ext n
  simp only [coeff_cartier, coeff_zero, map_zero]

theorem cartier_mul_flat (f g : Poly) : cartier (f * g ^ 𝓹) = cartier f * g := by
  apply mul_right_cancel₀ (X_ne_zero : (X : Poly) ≠ 0)
  rw [cartier_mul_X,mul_right_comm f,flatRoot_mul,mul_right_comm (cartier f),cartier_mul_X]

theorem cartier_sum {ι : Type*} (I : Finset ι) (f : ι → Poly) :
    cartier (∑ i ∈ I, f i) = ∑ i ∈ I, cartier (f i) := by
  ext n
  simp only [coeff_cartier, finsetSum_coeff, map_sum]

theorem cartier_derivative (f : Poly) : cartier (derivative f) = 0 := by
  ext n
  simp only [coeff_cartier,coeff_derivative,Nat.cast_add,Nat.cast_mul,
    CharP.cast_eq_zero 𝓚 𝓹,char_pred_c,mul_zero,zero_add,neg_add_cancel,map_zero,coeff_zero]

theorem derivative_of_cartier {f : Poly} (hf : cartier f = 0) :
    ∃ H : Poly, derivative H = f := by
  refine ⟨∑ i ∈ Finset.range (f.natDegree+1),
    monomial (i+1) (f.coeff i / (↑(i+1:ℕ) : 𝓚)), ?_⟩
  rw [map_sum]
  refine Eq.trans ?_ (f.as_sum_range' _ (Nat.lt_succ_self _)).symm
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_monomial, Nat.add_sub_cancel]
  by_cases h : (↑(i+1:ℕ) : 𝓚) = 0
  · obtain ⟨m,he⟩ := (CharP.cast_eq_zero_iff 𝓚 𝓹 (i+1)).mp h
    cases m with
    | zero => simp at he
    | succ m =>
      rw [mul_comm,add_mul,one_mul] at he
      have hk : i = m * 𝓹 + (𝓹-1) := by have := char_pos; omega
      have hz := congrArg (fun g : Poly => g.coeff m) hf
      change (cartier f).coeff m = (0:Poly).coeff m at hz
      rw [coeff_cartier,coeff_zero, map_eq_zero_iff _ (RingEquiv.injective _)] at hz
      rw [hk,hz,zero_div,zero_mul]
  · rw [div_mul_cancel₀ _ h]

/-- Multiplication by the polar factor clears the denominator B² in the Cartier map. -/
def polar (B : Poly) : Poly := B ^ (𝓹 - 2)

theorem polar_mul (B : Poly) : polar B * B = B ^ (𝓹 - 1) := by
  rw [polar,← pow_succ,char_step]

theorem polar_square (B : Poly) : polar B * B^2 = B^𝓹 := by
  rw [sq,← mul_assoc,polar_mul,← pow_succ,char_pred]

theorem polar_degree (B : Poly) :
    (polar B).natDegree + 2 * B.natDegree = B.natDegree * 𝓹 := by
  rw [polar,natDegree_pow,← add_mul, Nat.sub_add_cancel char_prime.two_le, mul_comm]

theorem polar_wronskian (B C : Poly) :
    polar B * wronskian B C = derivative (B ^ (𝓹 - 1) * C) := by
  rw [derivative_mul, derivative_pow, char_pred_c, map_neg,map_one,
    show 𝓹 - 1 - 1 = 𝓹 - 2 by omega, ← polar_mul]
  unfold wronskian Polynomial.wronskian polar
  ring

theorem cartier_wronskian (B C : Poly) : cartier (polar B * wronskian B C) = 0 := by
  rw [polar_wronskian,cartier_derivative]

theorem cartier_degree {f : Poly} (hf : cartier f ≠ 0) :
    (cartier f).natDegree * 𝓹 + (𝓹 - 1) ≤ f.natDegree := by
  apply le_of_not_gt
  intro h
  have ht := coeff_cartier f (cartier f).natDegree
  rw [coeff_natDegree,coeff_eq_zero_of_natDegree_lt h,map_zero] at ht
  exact (leadingCoeff_ne_zero.mpr hf) ht

theorem cartier_top {f : Poly} (hm : f.Monic) (hr : f.natDegree % 𝓹 = 𝓹 - 1) :
    (cartier f).Monic ∧ (cartier f).natDegree * 𝓹 + (𝓹 - 1) = f.natDegree := by
  let k := f.natDegree / 𝓹
  have hk : k * 𝓹 + (𝓹 - 1) = f.natDegree := by
    rw [mul_comm, ← hr]
    exact Nat.div_add_mod _ _
  have hcoeff : (cartier f).coeff k = 1 := by
    rw [coeff_cartier, hk, hm.coeff_natDegree, map_one]
  have hne : cartier f ≠ 0 := by
    intro he
    rw [he, coeff_zero] at hcoeff
    exact zero_ne_one hcoeff
  have hle : (cartier f).natDegree ≤ k := by
    apply (Nat.mul_le_mul_right_iff char_pos).mp
    have := cartier_degree hne
    omega
  have he := natDegree_eq_of_le_of_coeff_ne_zero hle (hcoeff.trans_ne one_ne_zero)
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one k hle hcoeff, by rw [he, hk]⟩

end
end OddGoldbach

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalBad in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


open Polynomial
open scoped Classical

namespace OddGoldbach.Critical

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

/-- 乘以任意特征次幂仍在格中。 -/
theorem jet.mul_frob (hf : jet B u f) (g : Poly) : jet B u (f * g ^ 𝓹) :=
  hf.mul_flat (derivative_flat g)

/-- 有限和保持同一模条件。 -/
theorem jet.sum {ι : Type*} (I : Finset ι) {F : ι → Poly}
    (h : ∀ i ∈ I, jet B u (F i)) : jet B u (∑ i ∈ I, F i) := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact jet_zero _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

/-- 所有 B 的特征次幂 的倍数都满足模条件。 -/
theorem jet_power_multiple (B u f : Poly) : jet B u (B ^ 𝓹 * f) := by
  unfold jet
  rw [derivative_mul, derivative_flat, zero_mul, zero_add]
  have hd : B ∣ B ^ 𝓹 := dvd_pow_self B char_pos.ne'
  exact dvd_sub (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _)

/-- The product has the same first order data as a Wronskian.
Matching its value modulo B therefore matches it modulo B². -/
theorem jet_decompose (hs : Squarefree B) (hd : dual B u v)
    (hf : jet B u f) (hg : jet B v g) :
    ∃ H R : Poly, f * g = OddGoldbach.wronskian B H + B^2 * R := by
  have hc : IsCoprime B (derivative B) := PerfectField.separable_iff_squarefree.mpr hs
  obtain ⟨a,b,he⟩ := hc
  let H := -(b*(f*g))
  have hval : B ∣ f*g - OddGoldbach.wronskian B H := by
    refine ⟨a*(f*g) - derivative H, ?_⟩
    unfold OddGoldbach.wronskian Polynomial.wronskian H
    linear_combination -(f*g) * he
  have hjet : B ∣ derivative B * derivative (f*g) - derivative (derivative B) * (f*g) := by
    obtain ⟨r,hr⟩ := hd
    obtain ⟨s,hj⟩ := hf.mul hg
    refine ⟨derivative B * s - r*(f*g), ?_⟩
    linear_combination derivative B * hj - (f*g) * hr
  obtain ⟨R,hR⟩ := critical_jet_lift hs (dvd_refl B) hjet (wronskian_jet B H) hval
  exact ⟨H,R,by linear_combination hR⟩

theorem dvd_cartier (hs : Squarefree B) (hd : dual B u v)
    (hf : jet B u f) (hg : jet B v g) :
    B ∣ cartier (polar B * (f * g)) := by
  obtain ⟨H,R,hR⟩ := jet_decompose hs hd hf hg
  rw [hR,mul_add,cartier_add,cartier_wronskian,zero_add,← mul_assoc,polar_square,
    mul_comm,cartier_mul_flat]
  exact dvd_mul_left _ _

/-- Frobenius on a finite reduced quotient is surjective. -/
theorem root_mod_squarefree (hm : B.Monic) (hs : Squarefree B) (H : Poly) :
    ∃ Z : Poly, B ∣ H - Z ^ 𝓹 := by
  let e := (AdjoinRoot.powerBasis hm.ne_zero).basis.equivFun
  let : Finite (AdjoinRoot B) := Finite.of_injective e e.injective
  let F : AdjoinRoot B → AdjoinRoot B := fun x => x ^ 𝓹
  have hi : Function.Injective F := by
    intro x y h
    obtain ⟨X,rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨Y,rfl⟩ := AdjoinRoot.mk_surjective y
    have hd : B ∣ (X-Y) ^ 𝓹 := by
      rw [← AdjoinRoot.mk_eq_zero, ← frobenius_def, map_sub,
        frobenius_def, frobenius_def, map_sub, map_pow, map_pow, sub_eq_zero]
      exact h
    rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
    exact (hs.dvd_pow_iff_dvd char_pos.ne').mp hd
  obtain ⟨x,hx⟩ := Finite.injective_iff_surjective.mp hi (AdjoinRoot.mk B H)
  obtain ⟨Z,rfl⟩ := AdjoinRoot.mk_surjective x
  refine ⟨Z,?_⟩
  rw [← AdjoinRoot.mk_eq_zero,map_sub,map_pow,sub_eq_zero]
  exact hx.symm

/-- Below the characteristic, each extra derivative condition raises
the multiplicity by one. -/
theorem lift_power (hm : B.Monic) (hs : Squarefree B)
    {G : Poly} (hv : B ∣ G) {k : ℕ} (hk : k < 𝓹)
    (hd : B^k ∣ derivative G) : B^(k+1) ∣ G := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    have h := ih (by omega) ((pow_dvd_pow B (Nat.le_succ _)).trans hd)
    obtain ⟨T,hT⟩ := h
    rw [hT, derivative_mul, derivative_pow] at hd
    have ht : B^(k+1) ∣ C (↑(k+1:ℕ) : 𝓚) * B^k * derivative B * T := by
      simpa using (dvd_add_left (dvd_mul_right (B^(k+1)) (derivative T))).mp hd
    rw [pow_succ,show C (↑(k+1:ℕ) : 𝓚) * B^k * derivative B * T =
      B^k * (C (↑(k+1:ℕ) : 𝓚) * (derivative B * T)) by ring,
      mul_dvd_mul_iff_left (pow_ne_zero k hm.ne_zero)] at ht
    have hc : IsUnit (C (↑(k+1:ℕ) : 𝓚)) := by
      rw [isUnit_C,isUnit_iff_ne_zero]
      exact fun he => (Nat.le_of_dvd (Nat.succ_pos k)
        ((CharP.cast_eq_zero_iff 𝓚 𝓹 _).mp he)).not_gt hk
    have hcop : IsCoprime B (derivative B) := PerfectField.separable_iff_squarefree.mpr hs
    rw [hT,pow_succ B (k+1)]
    exact mul_dvd_mul_left _ (hcop.dvd_of_dvd_mul_left (hc.dvd_mul_left.mp ht))

theorem wronskian_of_cartier (hm : B.Monic) (hs : Squarefree B)
    (hg : cartier (polar B * g) = 0) : ∃ H, g = OddGoldbach.wronskian B H := by
  obtain ⟨F,hF⟩ := derivative_of_cartier hg
  obtain ⟨Z,hZ⟩ := root_mod_squarefree hm hs F
  have hh : derivative (F-Z^𝓹) = polar B * g := by rw [map_sub,hF,derivative_flat,sub_zero]
  have hl := lift_power hm hs hZ (k := 𝓹-2) (by have := char_ge; omega)
    (by rw [hh]; exact dvd_mul_right _ _)
  rw [char_step] at hl
  obtain ⟨H,hH⟩ := hl
  refine ⟨H,?_⟩
  apply mul_left_cancel₀ (show polar B ≠ 0 from pow_ne_zero _ hm.ne_zero)
  rw [polar_wronskian,← hH,hh]

theorem jet_of_cartier (hm : B.Monic) (hs : Squarefree B) (hd : dual B 0 v)
    (hg : cartier (polar B * g) = 0) : jet B v g := by
  obtain ⟨H,rfl⟩ := wronskian_of_cartier hm hs hg
  have hc : IsCoprime B (derivative B) := PerfectField.separable_iff_squarefree.mpr hs
  apply hc.dvd_of_dvd_mul_left
  obtain ⟨s,he⟩ := wronskian_jet B H
  obtain ⟨r,hr⟩ := hd
  refine ⟨s+r*OddGoldbach.wronskian B H,?_⟩
  linear_combination he + OddGoldbach.wronskian B H * hr

/-- The numerator of a nonzero pairing has degree at least that of B. -/
theorem pair_degree (hs : Squarefree B) (hd : dual B u v)
    (hf : jet B u f) (hg : jet B v g) (hne : cartier (polar B * (f * g)) ≠ 0) :
    2 * B.natDegree + (𝓹-1) ≤ f.natDegree + g.natDegree := by
  have h₁ := Nat.mul_le_mul_right 𝓹 (natDegree_le_of_dvd (dvd_cartier hs hd hf hg) hne)
  have h₂ := cartier_degree hne
  have h₃ := natDegree_mul_le (p := polar B) (q := f*g)
  have h₄ := natDegree_mul_le (p := f) (q := g)
  have h₅ := polar_degree B
  omega

theorem pair_top_degree (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hf : jet B u f) (hg : jet B v g) (mf : f.Monic) (mg : g.Monic)
    (hr : ((polar B).natDegree + (f.natDegree + g.natDegree)) % 𝓹 = 𝓹-1) :
    2 * B.natDegree + (𝓹-1) ≤ f.natDegree + g.natDegree := by
  have hb : (polar B).Monic := hm.pow _
  have h := hb.mul (mf.mul mg)
  have hn := hb.natDegree_mul (mf.mul mg)
  rw [mf.natDegree_mul mg] at hn
  apply pair_degree hs hd hf hg
  exact (cartier_top h (hn.symm ▸ hr)).1.ne_zero

theorem pair_top (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hf : jet B u f) (hg : jet B v g) (mf : f.Monic) (mg : g.Monic)
    (he : f.natDegree + g.natDegree = 2 * B.natDegree + (𝓹-1)) :
    cartier (polar B * (f * g)) = B := by
  have hb : (polar B).Monic := hm.pow _
  have hm' := hb.mul (mf.mul mg)
  have hn := hb.natDegree_mul (mf.mul mg)
  rw [mf.natDegree_mul mg, he, ← add_assoc, polar_degree] at hn
  have hr : (polar B * (f*g)).natDegree % 𝓹 = 𝓹-1 := by
    rw [hn,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt char_pred_lt]
  obtain ⟨hm₁,hn₁⟩ := cartier_top hm' hr
  apply eq_of_monic_of_dvd_of_natDegree_le hm hm₁ (dvd_cartier hs hd hf hg)
  apply (Nat.mul_le_mul_right_iff char_pos).mp
  omega

end
end OddGoldbach.Critical

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalBad in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]



open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 按次数余类排列的最低首一元，以及其极小性。 -/
structure Minimal (B u : Poly) (U : Fin 𝓹 → Poly) : Prop where
  monic : ∀ i, (U i).Monic
  congr : ∀ i, jet B u (U i)
  residue : ∀ i, (U i).natDegree % 𝓹 = i.val
  least : ∀ i f, jet B u f → f ≠ 0 → f.natDegree % 𝓹 = i.val →
    (U i).natDegree ≤ f.natDegree

variable {B u v : Poly} {U V : Fin 𝓹 → Poly}

/-- 在每个次数余类取最低的首一解。B 的特征次幂乘 X 的小次幂保证可取。 -/
theorem minimal_exists (hm : B.Monic) (u : Poly) : ∃ U, Minimal B u U := by
  let P := fun (i : Fin 𝓹) (n : ℕ) =>
    ∃ f : Poly, f.Monic ∧ jet B u f ∧ f.natDegree = n ∧ n % 𝓹 = i.val
  have ex (i : Fin 𝓹) : ∃ n, P i n := by
    refine ⟨𝓹 * B.natDegree + i.val, B ^ 𝓹 * X ^ i.val, (hm.pow _).mul (monic_X_pow _),
      jet_power_multiple _ _ _, ?_, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]⟩
    rw [Monic.natDegree_mul (hm.pow 𝓹) (monic_X_pow _), natDegree_pow, natDegree_X_pow]
  choose U hU hj hn hr using fun i => Nat.find_spec (ex i)
  refine ⟨U, hU, hj, fun i => (congrArg (fun n => n % 𝓹) (hn i)).trans (hr i), ?_⟩
  intro i f hf hz hmod
  rw [hn]
  apply Nat.find_min' (ex i)
  -- 任意非零解都能除以首系数而保持次数和同余。
  refine ⟨f * C f.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hz, hf.mul_flat derivative_C,
    natDegree_mul_leadingCoeff_self_inv _, hmod⟩

/-- 每个余类中尚未出现的次数，按该余类内的序号编码。 -/
abbrev Missing (U : Fin 𝓹 → Poly) :=
  Σ i : Fin 𝓹, Fin ((U i).natDegree / 𝓹)

/-- 缺失次数的具体整数值。 -/
def gapIndex (i : Missing U) : ℕ := 𝓹 * i.2.val + i.1.val

/-- 同余类及其序号可从次数唯一恢复。 -/
theorem gapIndex_injective (U : Fin 𝓹 → Poly) : Function.Injective (gapIndex (U := U)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  change 𝓹 * a.val + i.val = 𝓹 * b.val + j.val at h
  have he := congrArg (fun n => n % 𝓹) h
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at he
  have hij : i = j := Fin.ext he
  subst j
  have hab : a = b := Fin.ext (Nat.mul_left_cancel char_pos (Nat.add_right_cancel h))
  subst b
  rfl

/-- 只在缺失次数填入给定系数。 -/
def sparse (x : Missing U → 𝓚) : Poly :=
  ∑ i, monomial (gapIndex i) (x i)

/-- 由次数互异可读回每个系数。 -/
theorem sparse_coeff (x : Missing U → 𝓚) (i : Missing U) :
    (sparse x).coeff (gapIndex i) = x i := by
  rw [sparse, finsetSum_coeff, sum_eq_single_of_mem i (mem_univ i)]
  · rw [coeff_monomial, Finsupp.single_apply, ite_eq_left rfl]
  · intro j _ hji
    rw [coeff_monomial, Finsupp.single_apply, ite_eq_right ((gapIndex_injective U).ne hji)]

/-- 不在缺失次数集合里的系数恒为零。 -/
theorem sparse_outside (x : Missing U → 𝓚) (n : ℕ)
    (h : ∀ i : Missing U, gapIndex i ≠ n) : (sparse x).coeff n = 0 := by
  rw [sparse, finsetSum_coeff]
  exact sum_eq_zero fun i _ => by rw [coeff_monomial, Finsupp.single_apply, ite_eq_right (h i)]

/-- 两个编码的差只要属于格，就已经相同。 -/
theorem Minimal.separate (hU : Minimal B u U) (x y : Missing U → 𝓚)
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
    change 𝓹 * j.val + i.val = n at hi
    have hn : n % 𝓹 = i.val := by rw [← hi,Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt]
    have hl : (U i).natDegree ≤ n := hU.least i _ h hne hn
    have hj := Nat.mul_lt_mul_of_pos_left j.isLt char_pos
    have he := Nat.div_add_mod (U i).natDegree 𝓹
    rw [hU.residue] at he
    omega
  funext i
  rw [← sparse_coeff x i, ← sparse_coeff y i, sub_eq_zero.mp he]

/-- 模 B 的导数差编码缺失次数，给出缺失次数总数至多 deg B。 -/
theorem Minimal.missing_le (hU : Minimal B u U) (hm : B.Monic) :
    ∑ i, (U i).natDegree / 𝓹 ≤ B.natDegree := by
  -- 幂基把余类环具体化为 deg B 个域中系数。
  let e := (AdjoinRoot.powerBasis hm.ne_zero).basis.equivFun
  let code : (Missing U → 𝓚) → (Fin B.natDegree → 𝓚) :=
    fun x => e (AdjoinRoot.mk B (derivative (sparse x) - u * sparse x))
  have hc : Function.Injective code := by
    intro x y he
    apply hU.separate
    have he' := e.injective he
    unfold jet
    rw [← AdjoinRoot.mk_eq_zero, derivative_sub, mul_sub, sub_sub_sub_comm, map_sub, sub_eq_zero]
    exact he'
  have hcard := Fintype.card_le_of_injective code hc
  simp only [Fintype.card_fun, order_card, Fintype.card_fin, Fintype.card_sigma] at hcard
  exact (pow_le_pow_iff_right₀ order_gt_one).mp hcard


/-- The sum of the minimal degrees is bounded by the index contribution
and the sum of the distinct remainders. -/
theorem Minimal.degree_total (hU : Minimal B u U) (hm : B.Monic) :
    ∑ i, (U i).natDegree ≤ 𝓹 * B.natDegree + ∑ i : Fin 𝓹, i.val := by
  have h (i : Fin 𝓹) : (U i).natDegree = 𝓹 * ((U i).natDegree / 𝓹) + i.val := by
    have he := Nat.div_add_mod (U i).natDegree 𝓹
    rw [hU.residue] at he
    exact he.symm
  rw [sum_congr rfl (fun i _ => h i),sum_add_distrib,← mul_sum]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 𝓹 (hU.missing_le hm)) _

def reflected (B : Poly) (i : Fin 𝓹) : Fin 𝓹 :=
  ⟨(2 * B.natDegree + (𝓹-1) - i.val) % 𝓹, Nat.mod_lt _ char_pos⟩

theorem reflected_involutive (B : Poly) : Function.Involutive (reflected B) := by
  intro i
  let N := 2 * B.natDegree + (𝓹-1)
  have hi : i.val ≤ N := by unfold N; omega
  have hj : (N - i.val) % 𝓹 ≤ N := (Nat.mod_le ..).trans (Nat.sub_le ..)
  have h := Nat.ModEq.sub hj (Nat.sub_le N i.val) (Nat.ModEq.refl N) (Nat.mod_modEq (N-i.val) 𝓹)
  rw [Nat.sub_sub_self hi] at h
  exact Fin.ext (Eq.trans h (Nat.mod_eq_of_lt i.isLt))

def complement (B : Poly) : Fin 𝓹 ≃ Fin 𝓹 :=
  ⟨reflected B,reflected B,reflected_involutive B,reflected_involutive B⟩

theorem complementary_degree (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hU : Minimal B u U) (hV : Minimal B v V) (i : Fin 𝓹) :
    (U i).natDegree + (V (complement B i)).natDegree = 2 * B.natDegree + (𝓹-1) := by
  have hlo (j : Fin 𝓹) : 2 * B.natDegree + (𝓹-1) ≤
      (U j).natDegree + (V (complement B j)).natDegree := by
    apply pair_top_degree hm hs hd (hU.congr j) (hV.congr _) (hU.monic j) (hV.monic _)
    have hx := hU.residue j
    have hy := hV.residue (complement B j)
    change _ = (2 * B.natDegree + (𝓹-1) - j.val) % 𝓹 at hy
    have hmod : (U j).natDegree ≡ j.val [MOD 𝓹] := hx.trans (Nat.mod_eq_of_lt j.isLt).symm
    have he := Nat.ModEq.add_left (polar B).natDegree (hmod.add
      (show (V (complement B j)).natDegree ≡ 2 * B.natDegree + (𝓹-1) - j.val [MOD 𝓹] from hy))
    rw [Nat.add_sub_of_le (by omega : j.val ≤ 2 * B.natDegree + (𝓹-1)),← add_assoc _ (2 * B.natDegree),polar_degree] at he
    refine Eq.trans he ?_
    rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt char_pred_lt]
  have hu := hU.degree_total hm
  have hv : ∑ j, (V (complement B j)).natDegree ≤ 𝓹 * B.natDegree + ∑ j : Fin 𝓹, j.val := by
    rw [Equiv.sum_comp (complement B) (fun k => (V k).natDegree)]
    exact hV.degree_total hm
  have hr : (∑ j : Fin 𝓹, j.val) * 2 = 𝓹 * (𝓹-1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) 𝓹, sum_range_id_mul_two]
  apply le_antisymm _ (hlo i)
  by_contra! h
  have he := sum_lt_sum (s := univ) (fun j _ => hlo j) ⟨i,mem_univ i,h⟩
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_add_distrib] at he
  nlinarith only [hu,hv,hr,he]

/-- 按互补次序将两个基元组排列，暂不要求非对角配对为零。 -/
structure Matched (B u v : Poly) (U V : Fin 𝓹 → Poly) : Prop where
  left : Minimal B u U
  rightMonic : ∀ i, (V i).Monic
  rightJet : ∀ i, jet B v (V i)
  degrees : ∀ i, (U i).natDegree + (V i).natDegree = 2 * B.natDegree + (𝓹-1)

/-- 先构造满足互补次数条件的两个基元组。 -/
theorem matched_exists (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v) :
    ∃ U V, Matched B u v U V := by
  obtain ⟨U,hU⟩ := minimal_exists hm u
  obtain ⟨V,hV⟩ := minimal_exists hm v
  exact ⟨U, fun i => V (complement B i), hU, fun _ => hV.monic _, fun _ => hV.congr _,
    complementary_degree hm hs hd hU hV⟩

/-- 右边的次数在模特征意义下也互异。 -/
theorem Matched.distinct (h : Matched B u v U V) {i j : Fin 𝓹}
    (he : (V i).natDegree % 𝓹 = (V j).natDegree % 𝓹) : i = j := by
  have hi := h.degrees i
  have hj := h.degrees j
  have h₁ := h.left.residue i
  have h₂ := h.left.residue j
  have hmod : (U i).natDegree ≡ (U j).natDegree [MOD 𝓹] :=
    Nat.ModEq.add_right_cancel (show (V i).natDegree ≡ (V j).natDegree [MOD 𝓹] from he)
      (by rw [hi,hj])
  exact Fin.ext (h₁.symm.trans (Eq.trans hmod h₂))

/-- 对于严格较小的右次数，校正系数的特征次幂也不会改动待消元的首项。 -/
theorem correction_degree (hm : B.Monic) (h : Matched B u v U V) {i j : Fin 𝓹}
    (hlt : (V j).natDegree < (V i).natDegree)
    {Z c : Poly} (hz : Z.natDegree = (V j).natDegree)
    (hc : cartier (polar B * (U j * V i)) = B * c) :
    (Z * c ^ 𝓹).natDegree < (V i).natDegree := by
  by_cases hc0 : c = 0
  · rw [hc0, zero_pow char_pos.ne', mul_zero, natDegree_zero]
    omega
  have hne : cartier (polar B * (U j * V i)) ≠ 0 := by
    rw [hc]; exact mul_ne_zero hm.ne_zero hc0
  have hk := cartier_degree hne
  rw [hc, natDegree_mul hm.ne_zero hc0, (show (polar B).Monic from hm.pow _).natDegree_mul ((h.left.monic j).mul
    (h.rightMonic i)), (h.left.monic j).natDegree_mul (h.rightMonic i)] at hk
  have hle := natDegree_mul_le (p := Z) (q := c^𝓹)
  rw [natDegree_pow, hz] at hle
  have he := h.degrees j
  have hneq : (V j).natDegree % 𝓹 ≠ (V i).natDegree % 𝓹 := by
    intro hmod
    have := h.distinct hmod
    subst j
    exact lt_irrefl _ hlt
  rw [add_mul, mul_comm c.natDegree] at hk
  have hb := polar_degree B
  have hh : (V j).natDegree + 𝓹*c.natDegree ≤ (V i).natDegree := by omega
  have hlt' : (V j).natDegree + 𝓹*c.natDegree < (V i).natDegree := by
    apply lt_of_le_of_ne hh
    intro eq
    apply hneq
    rw [← eq,Nat.add_mul_mod_self_left]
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
def DualColumn (B v : Poly) (U V : Fin 𝓹 → Poly) (i : Fin 𝓹) (z : Poly) : Prop :=
  z.Monic ∧ jet B v z ∧ z.natDegree = (V i).natDegree ∧
    ∀ j, cartier (polar B * (U j * z)) = if j = i then B else 0

/-- 有限消元所需的配对和。每个已处理的列只改动一个坐标。 -/
theorem correction_pair (J : Finset (Fin 𝓹)) {Z : Fin 𝓹 → Poly}
    (hZ : ∀ j ∈ J, DualColumn B v U V j (Z j)) (c : Fin 𝓹 → Poly) (k : Fin 𝓹) :
    cartier (polar B * (U k * (∑ j ∈ J, Z j * c j ^ 𝓹))) =
      if k ∈ J then B * c k else 0 := by
  rw [mul_sum, mul_sum, cartier_sum]
  have he (j : Fin 𝓹) (hj : j ∈ J) : cartier (polar B * (U k * (Z j * c j ^ 𝓹))) =
      if k = j then B * c j else 0 := by
    rw [← mul_assoc (U k), ← mul_assoc (polar B), cartier_mul_flat, (hZ j hj).2.2.2 k]
    split <;> simp
  rw [sum_congr rfl he, sum_ite_eq]

/-- 按右次数由小到大消去三角矩阵。 -/
theorem dual_column_exists (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (h : Matched B u v U V) (i : Fin 𝓹) : ∃ z, DualColumn B v U V i z := by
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
    let R := ∑ j ∈ J, Z j * c j ^ 𝓹
    have hr : R.degree < (V i).degree := by
      apply degree_sum_below (h.rightMonic i) J (fun j => Z j * c j ^ 𝓹)
      intro j hj
      exact correction_degree hm h ((hJ j).mp hj) (hZ j hj).2.2.1 (hc j)
    have hrj : jet B v R :=
      jet.sum J fun j hj => (hZ j hj).2.1.mul_frob (c j)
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
    exact he (h.distinct (by rw [show (V k).natDegree = (V i).natDegree by omega]))

/-- 两个互补的基元组可以选成对偶的首一基。 -/
theorem dual_bases (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v) :
    ∃ U V, Matched B u v U V ∧
      ∀ i j, cartier (polar B * (U i * V j)) = if i = j then B else 0 := by
  obtain ⟨U,V,h⟩ := matched_exists hm hs hd
  choose Z hZ using dual_column_exists hm hs hd h
  refine ⟨U,Z,⟨h.left, fun i => (hZ i).1, fun i => (hZ i).2.1, ?_⟩,
    fun i j => (hZ j).2.2.2 i⟩
  intro i
  rw [(hZ i).2.2.1, h.degrees]

end
end OddGoldbach.Critical

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalBad in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {B u v : Poly} {U V : Fin 𝓹 → Poly}

/-- 以特征次幂为格上的标量组合全部基元。 -/
def synth (U x : Fin 𝓹 → Poly) : Poly := ∑ i, U i * x i ^ 𝓹

/-- 一阶同余条件对上述组合封闭。 -/
theorem synth_jet (hU : ∀ i, jet B u (U i)) (x : Fin 𝓹 → Poly) :
    jet B u (synth U x) :=
  jet.sum univ fun i _ => (hU i).mul_frob _

/-- 配对为单位阵，此处把共同分母 B 留在右端。 -/
def paired (B : Poly) (U V : Fin 𝓹 → Poly) : Prop :=
  ∀ i j, cartier (polar B * (U i * V j)) = if i = j then B else 0

/-- 对偶关系在互换两组基以后仍然成立。 -/
theorem paired.symm (h : paired B U V) : paired B V U := by
  intro i j
  rw [mul_comm (V i), h j i]
  simp only [eq_comm]

/-- 以一个基元测试另一个格的组合即可读出相应坐标。 -/
theorem paired.observe (h : paired B U V) (x : Fin 𝓹 → Poly) (i : Fin 𝓹) :
    cartier (polar B * (U i * synth V x)) = B * x i := by
  rw [synth, mul_sum, mul_sum, cartier_sum]
  have he (j : Fin 𝓹) : cartier (polar B * (U i * (V j * x j ^ 𝓹))) =
      if i = j then B * x j else 0 := by
    rw [← mul_assoc (U i), ← mul_assoc (polar B), cartier_mul_flat, h i j]
    split <;> simp
  rw [sum_congr rfl (fun j _ => he j), sum_ite_eq, ite_eq_left (mem_univ i)]

/-- 一个特征次幂线性展开至多有一种。 -/
theorem paired.injective (h : paired B U V) (hb : B ≠ 0) :
    Function.Injective (synth V) := by
  intro x y he
  funext i
  apply mul_left_cancel₀ hb
  rw [← h.observe x i, ← h.observe y i, he]

/-- 选取全部不同次数余类作为检测元时，没有非零元能逃过全部配对。 -/
theorem detect_zero (hm : B.Monic) (hv : ∀ i, (V i).Monic)
    (hr : ∀ r : Fin 𝓹, ∃ i, (V i).natDegree % 𝓹 = r.val)
    (f : Poly) (h : ∀ i, cartier (polar B * (V i * f)) = 0) : f = 0 := by
  by_contra hf
  let d := (polar B).natDegree + f.natDegree
  have hd := Nat.mod_lt d char_pos
  let r : Fin 𝓹 := ⟨𝓹 - 1 - d % 𝓹, by omega⟩
  obtain ⟨i,hi⟩ := hr r
  let P := polar B * (V i * f)
  have hb : (polar B).Monic := hm.pow _
  have hn : P ≠ 0 := mul_ne_zero hb.ne_zero (mul_ne_zero (hv i).ne_zero hf)
  have hp : P.natDegree = d + (V i).natDegree := by
    rw [show P = polar B * (V i * f) from rfl,
      natDegree_mul hb.ne_zero (mul_ne_zero (hv i).ne_zero hf),
      natDegree_mul (hv i).ne_zero hf,add_comm (V i).natDegree,← add_assoc]
  have hmod : P.natDegree % 𝓹 = 𝓹 - 1 := by
    change _ = 𝓹 - 1 - d % 𝓹 at hi
    rw [hp,Nat.add_mod,hi,Nat.add_sub_of_le (by omega),Nat.mod_eq_of_lt char_pred_lt]
  have hdeg : P.natDegree / 𝓹 * 𝓹 + (𝓹 - 1) = P.natDegree := by
    rw [mul_comm,← hmod,Nat.div_add_mod]
  have hz : cartier P = 0 := h i
  have hc := coeff_cartier P (P.natDegree / 𝓹)
  rw [hz, coeff_zero, hdeg, coeff_natDegree] at hc
  exact (leadingCoeff_ne_zero.mpr hn)
    ((map_eq_zero_iff _ (RingEquiv.injective _)).mp hc.symm)

/-- 余类互异的基元组自动覆盖所有余数。 -/
theorem complete_residues (h : Function.Injective
    (fun i => (⟨(U i).natDegree % 𝓹, Nat.mod_lt _ char_pos⟩ : Fin 𝓹))) :
    ∀ r : Fin 𝓹, ∃ i, (U i).natDegree % 𝓹 = r.val := by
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
theorem paired.dot (h : paired B U V) (x y : Fin 𝓹 → Poly) :
    cartier (polar B * (synth U x * synth V y)) = B * ∑ i, x i * y i := by
  rw [show synth U x = ∑ i, U i * x i ^ 𝓹 from rfl,
    sum_mul, mul_sum, cartier_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [show polar B * (U i * x i ^ 𝓹 * synth V y) =
      (polar B * (U i * synth V y)) * x i ^ 𝓹 by ring,
    cartier_mul_flat, h.observe]
  ring

/-- 去掉非零分母即得到原始临界条件的等价式。 -/
theorem paired.zero_iff (h : paired B U V) (hb : B ≠ 0) (x y : Fin 𝓹 → Poly) :
    cartier (polar B * (synth U x * synth V y)) = 0 ↔ ∑ i, x i * y i = 0 := by
  rw [h.dot, mul_eq_zero, or_iff_right hb]

/-- 任一非零坐标的次数贡献都不会超过原多项式的次数。 -/
theorem paired.degree_contribution (h : paired B U V) (hb : B ≠ 0)
    (hd : ∀ i, (U i).natDegree + (V i).natDegree = 2 * B.natDegree + (𝓹-1))
    (y : Fin 𝓹 → Poly) (i : Fin 𝓹) (hy : y i ≠ 0) :
    (V i).natDegree + 𝓹 * (y i).natDegree ≤ (synth V y).natDegree := by
  have hn : cartier (polar B * (U i * synth V y)) ≠ 0 := by
    rw [h.observe]; exact mul_ne_zero hb hy
  have h₁ := cartier_degree hn
  rw [h.observe, natDegree_mul hb hy] at h₁
  rw [add_mul,mul_comm (y i).natDegree] at h₁
  have := polar_degree B
  have h₂ := natDegree_mul_le (p := polar B) (q := U i * synth V y)
  have h₃ := natDegree_mul_le (p := U i) (q := synth V y)
  have h₄ := hd i
  omega

/-- 坐标按模 M 固定时，合成所得原多项式按模 M 的特征次幂 固定。反向在 M 与 B 互素时也成立。 -/
theorem paired.mod_iff (h : paired B U V) (x y : Fin 𝓹 → Poly) {M : Poly}
    (hc : IsCoprime M B) : M ^ 𝓹 ∣ synth V x - synth V y ↔ ∀ i, M ∣ x i - y i := by
  constructor
  · rintro ⟨Q,hQ⟩ i
    apply hc.dvd_of_dvd_mul_left
    rw [mul_sub, ← h.observe, ← h.observe, ← cartier_sub,
      ← mul_sub, ← mul_sub, hQ]
    rw [show polar B * (U i * (M ^ 𝓹 * Q)) = polar B * (U i * Q) * M ^ 𝓹 by ring, cartier_mul_flat]
    exact dvd_mul_left _ _
  · intro hd
    rw [synth, synth, ← sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [← mul_sub, ← sub_pow_char]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hd i) 𝓹) _

/-- 平方自由的组合不允许所有坐标有公共非常数因子。 -/
theorem primitive_of_squarefree (U x : Fin 𝓹 → Poly) (hs : Squarefree (synth U x))
    {D : Poly} (hd : ∀ i, D ∣ x i) : IsUnit D := by
  apply hs
  apply Finset.dvd_sum
  intro i _
  have hp := pow_dvd_pow_of_dvd (hd i) 𝓹
  exact dvd_mul_of_dvd_right ((show D * D ∣ D ^ 𝓹 by
    rw [← sq]; exact pow_dvd_pow D char_prime.two_le).trans hp) _

end
end OddGoldbach.Critical

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalBad in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


open Polynomial
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 长度 k 的自由多项式窗口，即次数严格小于 k。 -/
abbrev Window (k : ℕ) := ↥(degreeLT (𝓚) k)

/-- 余类环上的线性泛函。 -/
abbrev Test (P : Poly) := Module.Dual (𝓚) (AdjoinRoot P)

/-- 三个坐标共同的因子只能是单位。 -/
def primitive (P A B : Poly) : Prop :=
  ∀ D, D ∣ P → D ∣ A → D ∣ B → IsUnit D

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
def residue (P : Poly) (k : ℕ) : Window k →ₗ[𝓚] AdjoinRoot P :=
  (AdjoinRoot.mkₐ P).toLinearMap.comp (degreeLT (𝓚) k).subtype

/-- 两个自由坐标的线性组合，暂只记录模 P 的值。 -/
def pairMap (P A B : Poly) (k : ℕ) :
    Window k × Window k →ₗ[𝓚] AdjoinRoot P :=
  ((LinearMap.mul (𝓚) (AdjoinRoot P) (AdjoinRoot.mk P A)).comp (residue P k)).coprod
    ((LinearMap.mul (𝓚) (AdjoinRoot P) (AdjoinRoot.mk P B)).comp (residue P k))

/-- 泛函对应的双线性型，第一项限制在短窗口内。 -/
def moment {P : Poly} (k : ℕ) (η : Test P) :
    Window k →ₗ[𝓚] Test P where
  toFun f := η.comp (LinearMap.mul (𝓚) (AdjoinRoot P) (residue P k f))
  map_add' f g := by
    ext y
    change η (residue P k (f+g) * y) = η (residue P k f * y) + η (residue P k g * y)
    rw [map_add, add_mul, map_add]
  map_smul' c f := by
    ext y
    change η (residue P k (c • f) * y) = c • η (residue P k f * y)
    rw [map_smul, smul_mul_assoc, map_smul]

variable {P A B : Poly} {k : ℕ} {η : Test P}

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

/-- Reduction of the full coordinate product modulo the pivot. -/
def coordMap (P : Poly) (x : Fin 𝓹 → Poly) (k : ℕ) :
    (Fin 𝓹 → Window k) →ₗ[𝓚] AdjoinRoot P where
  toFun y := ∑ j, AdjoinRoot.mk P (x j) * residue P k (y j)
  map_add' a b := by simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by simp only [Pi.smul_apply,map_smul,mul_smul_comm,Finset.smul_sum,
    RingHom.id_apply]

theorem coordMap_apply (x : Fin 𝓹 → Poly) (y : Fin 𝓹 → Window k) :
    coordMap P x k y = AdjoinRoot.mk P (∑ j, x j * (y j).val) := by
  rw [map_sum]
  simp_rw [map_mul]
  rfl

theorem coord_single (P : Poly) (x : Fin 𝓹 → Poly) (j : Fin 𝓹) (f : Window k) :
    coordMap P x k (Pi.single j f) = residue P k f * AdjoinRoot.mk P (x j) := by
  rw [coordMap_apply]
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same,map_mul,mul_comm]
    rfl
  · intro i _ hne
    rw [Pi.single_eq_of_ne hne]
    exact mul_zero _
  · simp

theorem missed_dual {R S : Type} [AddCommGroup R] [AddCommGroup S] [Module 𝓚 R]
    [Module 𝓚 S] (L : R →ₗ[𝓚] S) (h : ¬Function.Surjective L) :
    ∃ η : Module.Dual 𝓚 S, η ≠ 0 ∧ ∀ y, η (L y) = 0 := by
  have hni : ¬Function.Injective L.dualMap := mt LinearMap.dualMap_injective_iff.mp h
  unfold Function.Injective at hni
  push Not at hni
  obtain ⟨u,v,hu,hne⟩ := hni
  refine ⟨u-v,sub_ne_zero.mpr hne,?_⟩
  intro y
  exact sub_eq_zero.mpr (LinearMap.congr_fun hu y)

/-- The obstruction functional kills the short multiples of every coordinate. -/
theorem missing_test {x : Fin 𝓹 → Poly} (h : ¬Function.Surjective (coordMap P x k)) :
    ∃ η : Test P, η ≠ 0 ∧ ∀ j, (moment k η).flip (AdjoinRoot.mk P (x j)) = 0 := by
  obtain ⟨η,hne,ht⟩ := missed_dual (coordMap P x k) h
  refine ⟨η,hne,?_⟩
  intro j
  apply LinearMap.ext
  intro f
  have hh := ht (Pi.single j f)
  rw [coord_single] at hh
  exact hh

theorem moment_injective {x : Fin 𝓹 → Poly}
    (h : ∀ D : Poly, (∀ i, D ∣ x i) → IsUnit D) (hne : η ≠ 0)
    (ha : ∀ j, (moment k η).flip (AdjoinRoot.mk P (x j)) = 0) :
    Function.Injective (moment k η) := by
  intro f g he
  by_contra hfg
  have hz : moment k η (f-g) = 0 := by rw [map_sub, he, sub_self]
  have hf := sub_ne_zero.mpr hfg
  let I := Ideal.span (Set.range x)
  have hd := h (Submodule.IsPrincipal.generator I)
    (fun i => (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp
      (Ideal.subset_span (Set.mem_range_self i)))
  apply hne
  ext t
  obtain ⟨p,rfl⟩ := (AdjoinRoot.mk_surjective (g := P)) t
  have hp : p ∈ I := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mpr hd.dvd
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
  change η (AdjoinRoot.mk P p) = 0
  rw [← hc, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [mul_comm]
  exact extend_annihilation hf hz (ha i) _

variable {L : ℕ}

open Finset Module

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
def tests (L k : ℕ) (η : Test P) : Window L →ₗ[𝓚] Module.Dual (𝓚) (Window k) :=
  (moment k η).flip.comp (residue P L)

/-- 矩映射单射时，其转置的像覆盖整个短窗口对偶空间。 -/
theorem tests_onto (hp : P ≠ 0) (hl : P.natDegree ≤ L)
    (hinj : Function.Injective (moment k η)) : Function.Surjective (tests L k η) := by
  let : Module.Finite (𝓚) (AdjoinRoot P) := (AdjoinRoot.powerBasis hp).finite
  intro t
  obtain ⟨φ,hφ⟩ := (LinearMap.dualMap_surjective_iff.mpr hinj) t
  -- 泛函空间的对偶由余类环本身实现。
  obtain ⟨z,rfl⟩ := (Module.bijective_dual_eval (𝓚) (AdjoinRoot P)).2 φ
  obtain ⟨x,rfl⟩ := residue_onto hp hl z
  exact ⟨x,hφ⟩

/-- 多项式窗口有 k 个独立系数。 -/
theorem window_finrank (k : ℕ) : finrank (𝓚) (Window k) = k := by
  rw [(degreeLTEquiv (𝓚) k).finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- 固定一个消去泛函后，每个坐标最多剩下 L−k 个自由系数。 -/
theorem tests_kernel_card (hp : P ≠ 0) (hl : P.natDegree ≤ L)
    (hinj : Function.Injective (moment k η)) :
    Nat.card (LinearMap.ker (tests L k η)) = 𝓺 ^ (L-k) := by
  have he := (tests L k η).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (tests_onto hp hl hinj), finrank_top, Subspace.dual_finrank_eq,
    window_finrank, window_finrank] at he
  have hr : finrank (𝓚) (LinearMap.ker (tests L k η)) = L-k := by omega
  rw [Module.natCard_eq_pow_finrank (K := 𝓚), hr, Nat.card_eq_fintype_card, order_card]

/-- 余类环的对偶空间与余类环等势。 -/
theorem test_card (hp : P ≠ 0) : Nat.card (Test P) = 𝓺 ^ P.natDegree := by
  let : Module.Finite (𝓚) (AdjoinRoot P) := (AdjoinRoot.powerBasis hp).finite
  rw [Module.natCard_eq_pow_finrank (K := 𝓚), Subspace.dual_finrank_eq,
    Module.finrank_eq_card_basis (AdjoinRoot.powerBasis hp).basis, Fintype.card_fin,
    AdjoinRoot.powerBasis_dim, Nat.card_eq_fintype_card, order_card]

/-- Fix the pivot. Every other coordinate lies in the same kernel,
so its dimension is counted exactly p-1 times. -/
theorem count_annihilated (hp : P ≠ 0) (hl : P.natDegree ≤ L)
    (hinj : Function.Injective (moment k η)) (T : Finset (Fin 𝓹 → Poly)) (i : Fin 𝓹)
    (hc : ∀ x ∈ T, ∀ j, (x j).degree < L) (hf : ∀ x ∈ T, x i = P)
    (ht : ∀ x ∈ T, ∀ j, (moment k η).flip (AdjoinRoot.mk P (x j)) = 0) :
    T.card ≤ 𝓺 ^ ((𝓹-1) * (L-k)) := by
  let K := LinearMap.ker (tests L k η)
  let : Finite K := Module.finite_of_finite 𝓚
  let J := {j : Fin 𝓹 // j ≠ i}
  let e : ↥T → J → K := fun t j =>
    ⟨⟨t.val j.val, mem_degreeLT.mpr (hc t.val t.property j.val)⟩, ht t.val t.property j.val⟩
  have he : Function.Injective e := by
    intro a b h
    apply Subtype.ext
    funext j
    by_cases hj : j = i
    · rw [hj,hf _ a.property,hf _ b.property]
    · exact congrArg (fun u : K => (u.val : Poly)) (congrFun h ⟨j,hj⟩)
  have hle := Nat.card_le_card_of_injective e he
  have hh : Nat.card K = 𝓺 ^ (L-k) := tests_kernel_card hp hl hinj
  have hj : Nat.card J = 𝓹-1 := by
    unfold J
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl (fun j => j = i)]
    simp
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_fun, hh,hj,← pow_mul,
    mul_comm (L-k)] at hle
  exact hle

theorem count_failed (hp : P ≠ 0) (hl : P.natDegree ≤ L) (T : Finset (Fin 𝓹 → Poly))
    (i : Fin 𝓹) (hc : ∀ x ∈ T, ∀ j, (x j).degree < L) (hf : ∀ x ∈ T, x i = P)
    (hb : ∀ x ∈ T, (∀ D : Poly, (∀ j, D ∣ x j) → IsUnit D) ∧
      ¬Function.Surjective (coordMap P x k)) :
    T.card ≤ 𝓺 ^ (P.natDegree + (𝓹-1) * (L-k)) := by
  let : Module.Finite 𝓚 (AdjoinRoot P) := (AdjoinRoot.powerBasis hp).finite
  let : Finite (Test P) := Module.finite_of_finite 𝓚
  let : Fintype (Test P) := Fintype.ofFinite _
  let Ω := univ.filter fun η : Test P => Function.Injective (moment k η)
  let block := fun η : Test P => T.filter fun x =>
    ∀ j, (moment k η).flip (AdjoinRoot.mk P (x j)) = 0
  have hsub : T ⊆ Ω.biUnion block := by
    intro x hx
    obtain ⟨η,hne,ha⟩ := missing_test (hb x hx).2
    exact mem_biUnion.mpr ⟨η,mem_filter.mpr ⟨mem_univ _,moment_injective (hb x hx).1 hne ha⟩,
      mem_filter.mpr ⟨hx,ha⟩⟩
  have hblock (η : Test P) (hη : η ∈ Ω) : (block η).card ≤ 𝓺 ^ ((𝓹-1) * (L-k)) :=
    count_annihilated hp hl (mem_filter.mp hη).2 _ i
      (fun x hx => hc x (mem_filter.mp hx).1) (fun x hx => hf x (mem_filter.mp hx).1)
      (fun _ hx => (mem_filter.mp hx).2)
  have hΩ : Ω.card ≤ 𝓺 ^ P.natDegree := by
    rw [← test_card hp, Nat.card_eq_fintype_card]
    exact card_le_univ _
  rw [pow_add]
  exact (card_le_card hsub).trans ((card_biUnion_le_card_mul Ω block _ hblock).trans
    (Nat.mul_le_mul_right _ hΩ))

end
end OddGoldbach.Critical

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalBad in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 右格低于 h 次的元素能达到所有低于 a 次的目标。 -/
def Covers (B v f : Poly) (h a : ℕ) : Prop :=
  ∀ t : Poly, t.degree < a → ∃ g : Poly,
    jet B v g ∧ g.degree < h ∧ cartier (polar B * (f * g)) = B * t

/-- 记录合成多项式最高项来自哪个坐标。 -/
def pivot (U x : Fin 𝓹 → Poly) (l : ℕ) (i : Fin 𝓹) : Prop :=
  x i ≠ 0 ∧ (U i).natDegree + 𝓹 * (x i).natDegree = l

variable {B u v : Poly} {U V x : Fin 𝓹 → Poly} {l h a k L : ℕ}

/-- 贡献次数的左坐标形式。 -/
theorem left_degree (hm : B.Monic) (hd : Matched B u v U V) (hp : paired B U V)
    (x : Fin 𝓹 → Poly) (i : Fin 𝓹) (hx : x i ≠ 0) :
    (U i).natDegree + 𝓹 * (x i).natDegree ≤ (synth U x).natDegree :=
  hp.symm.degree_contribution hm.ne_zero
    (fun j => (add_comm _ _).trans (hd.degrees j)) x i hx

/-- 找到最高项所在的坐标。 -/
theorem pivot_exists (hm : B.Monic) (hd : Matched B u v U V) (hp : paired B U V)
    (hx : monicAt l (synth U x)) : ∃ i, pivot U x l i := by
  have he : (∑ i, (U i * x i ^ 𝓹).coeff l) = 1 := by
    rw [← finsetSum_coeff, ← synth, ← hx.2, hx.1.coeff_natDegree]
  by_contra hn
  have hz (i : Fin 𝓹) (_ : i ∈ univ) : (U i * x i ^ 𝓹).coeff l = 0 := by
    by_cases hi : x i = 0
    · simp [hi,char_pos.ne']
    have hlt : (U i).natDegree + 𝓹 * (x i).natDegree < l := by
      apply lt_of_le_of_ne ((left_degree hm hd hp x i hi).trans hx.2.le)
      exact fun heq => hn ⟨i, hi, heq⟩
    apply coeff_eq_zero_of_natDegree_lt
    exact lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_pow]; exact hlt)
  rw [sum_eq_zero hz] at he
  exact zero_ne_one he

/-- 各左坐标都可嵌入长度 L 的公共窗口。 -/
theorem left_window (hm : B.Monic) (hd : Matched B u v U V) (hp : paired B U V)
    (hx : monicAt l (synth U x)) (hl : ∀ j, l < (U j).natDegree + 𝓹 * L)
    (i : Fin 𝓹) : (x i).degree < L := by
  by_cases hi : x i = 0
  · simp [hi]
  rw [degree_eq_natDegree hi]
  have h₁ := left_degree hm hd hp x i hi
  have h₂ := hl i
  rw [hx.2] at h₁
  have hlt : 𝓹 * (x i).natDegree < 𝓹 * L := by omega
  exact_mod_cast (Nat.lt_of_mul_lt_mul_left hlt)

/-- 右边的共同短窗口经特征次幂与基元乘法后仍在所需次数内。 -/
theorem short_term {F y : Poly} (hy : y.degree < k)
    (hk : F.natDegree + 𝓹 * k ≤ h + (𝓹-1)) : (F * y ^ 𝓹).degree < h := by
  by_cases hy0 : y = 0
  · simp [hy0,char_pos.ne']
  by_cases hf : F = 0
  · simp [hf]
  rw [degree_eq_natDegree hy0] at hy
  have hyn : y.natDegree < k := by exact_mod_cast hy
  rw [degree_eq_natDegree (mul_ne_zero hf (pow_ne_zero 𝓹 hy0)),
    natDegree_mul hf (pow_ne_zero 𝓹 hy0), natDegree_pow]
  have hs := Nat.mul_le_mul_left 𝓹 (show y.natDegree+1 ≤ k from hyn)
  rw [mul_add,mul_one] at hs
  have := char_pos
  exact_mod_cast (show F.natDegree + 𝓹 * y.natDegree < h by omega)

/-- 临界配对消除公共分母后，单个坐标乘积都落在输出盒中。 -/
theorem output_term (hm : B.Monic) (hd : Matched B u v U V) (hp : paired B U V)
    (hx : monicAt l (synth U x)) (ha : l + h ≤ 2 * B.natDegree + 𝓹 * a + (𝓹-1))
    (j : Fin 𝓹) {y : Poly} (hy : (V j * y ^ 𝓹).degree < h) :
    (x j * y).degree < a := by
  by_cases hj : x j = 0
  · simp [hj]
  by_cases hy0 : y = 0
  · simp [hy0]
  have ht := left_degree hm hd hp x j hj
  rw [hx.2] at ht
  have hjd := hd.degrees j
  rw [degree_eq_natDegree (mul_ne_zero (hd.rightMonic j).ne_zero (pow_ne_zero 𝓹 hy0)),
    natDegree_mul (hd.rightMonic j).ne_zero (pow_ne_zero 𝓹 hy0), natDegree_pow] at hy
  have hny : (V j).natDegree + 𝓹 * y.natDegree < h := by exact_mod_cast hy
  rw [degree_eq_natDegree (mul_ne_zero hj hy0), natDegree_mul hj hy0]
  have hlt : 𝓹 * ((x j).natDegree + y.natDegree) < 𝓹 * a := by rw [mul_add]; omega
  exact_mod_cast (Nat.lt_of_mul_lt_mul_left hlt)

/-- 在首坐标上做长除法。次数限制恰好使校正项仍然可用。 -/
theorem pivot_term (hd : Matched B u v U V) {i : Fin 𝓹}
    (hi : pivot U x l i) (ha : 2 * B.natDegree + 𝓹 * a ≤ l + h)
    {q : Poly} (hq : (x i * q).degree < a) : (V i * q ^ 𝓹).degree < h := by
  by_cases hq0 : q = 0
  · simp [hq0,char_pos.ne']
  rw [degree_eq_natDegree (mul_ne_zero hi.1 hq0), natDegree_mul hi.1 hq0] at hq
  have hn : (x i).natDegree + q.natDegree < a := by exact_mod_cast hq
  have hl := hi.2
  have hv := hd.degrees i
  rw [degree_eq_natDegree (mul_ne_zero (hd.rightMonic i).ne_zero (pow_ne_zero 𝓹 hq0)),
    natDegree_mul (hd.rightMonic i).ne_zero (pow_ne_zero 𝓹 hq0), natDegree_pow]
  have hs := Nat.mul_le_mul_left 𝓹 (show (x i).natDegree + q.natDegree + 1 ≤ a from hn)
  rw [mul_add,mul_add,mul_one] at hs
  have := char_pos
  exact_mod_cast (show (V i).natDegree + 𝓹 * q.natDegree < h by omega)

/-- 用右基元的单项校正，配对分子给出相应左坐标的倍数。 -/
theorem pair_component (hp : paired B U V) (x : Fin 𝓹 → Poly) (i : Fin 𝓹) (q : Poly) :
    cartier (polar B * (synth U x * (V i * q ^ 𝓹))) = B * (x i * q) := by
  rw [← mul_assoc (synth U x), ← mul_assoc (polar B), cartier_mul_flat,
    mul_comm (synth U x), hp.symm.observe, mul_assoc]


theorem covers_of_map (hm : B.Monic) (hd : Matched B u v U V) (hp : paired B U V)
    (hx : monicAt l (synth U x)) {i : Fin 𝓹} (hi : pivot U x l i)
    (ha : 2 * B.natDegree + 𝓹 * a ≤ l + h)
    (ha' : l + h ≤ 2 * B.natDegree + 𝓹 * a + (𝓹-1))
    (hk : ∀ d, (V d).natDegree + 𝓹 * k ≤ h + (𝓹-1))
    (hmap : Function.Surjective (coordMap (x i) x k)) :
    Covers B v (synth U x) h a := by
  intro t ht
  obtain ⟨y,hy⟩ := hmap (AdjoinRoot.mk (x i) t)
  rw [coordMap_apply] at hy
  let Y := fun j => (y j).val
  have hmz : x i ∣ t - ∑ j, x j * Y j := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, sub_eq_zero]
    exact hy.symm
  obtain ⟨q,hq⟩ := hmz
  have hyj (j) : (V j * Y j ^ 𝓹).degree < h :=
    short_term (mem_degreeLT.mp (y j).property) (hk j)
  have hres : (x i * q).degree < a := by
    rw [← hq]
    apply lt_of_le_of_lt (degree_sub_le _ _) (max_lt ht ?_)
    apply mem_degreeLT.mp
    exact Submodule.sum_mem _ (fun j _ => mem_degreeLT.mpr
      (output_term hm hd hp hx ha' j (hyj j)))
  have hqv := pivot_term hd hi ha hres
  refine ⟨V i * q ^ 𝓹 + synth V Y,
    ((hd.rightJet i).mul_frob _).add (synth_jet hd.rightJet Y),
    lt_of_le_of_lt (degree_add_le _ _) (max_lt hqv ?_),?_⟩
  · apply mem_degreeLT.mp
    exact Submodule.sum_mem _ (fun j _ => mem_degreeLT.mpr (hyj j))
  · rw [mul_add (synth U x), mul_add (polar B), cartier_add, pair_component hp, hp.dot]
    linear_combination -B * hq

theorem bad_slice (hm : B.Monic) (hd : Matched B u v U V) (hp : paired B U V)
    (ha : 2 * B.natDegree + 𝓹 * a ≤ l + h)
    (ha' : l + h ≤ 2 * B.natDegree + 𝓹 * a + (𝓹-1))
    (hl : ∀ d, l < (U d).natDegree + 𝓹 * L)
    (hk : ∀ d, (V d).natDegree + 𝓹 * k ≤ h + (𝓹-1))
    (T : Finset Poly) (x : Poly → Fin 𝓹 → Poly)
    (hx : ∀ f ∈ T, synth U (x f) = f)
    (hb : ∀ f ∈ T, monicAt l f ∧ Squarefree f ∧ ¬Covers B v f h a)
    (i : Fin 𝓹) (P : Poly) (hfix : ∀ f ∈ T, x f i = P)
    (hi : ∀ f ∈ T, pivot U (x f) l i) :
    T.card ≤ 𝓺 ^ (L + (𝓹-1) * (L - k)) := by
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
    have hinj : Set.InjOn x ↑T := fun r hr s hs he =>
      (hx r hr).symm.trans ((congrArg (synth U) he).trans (hx s hs))
    rw [← card_image_iff.mpr hinj]
    apply le_trans _ (Nat.pow_le_pow_right order_pos (Nat.add_le_add_right hL _))
    apply count_failed (k := k) hP hL _ i
    · intro t ht
      obtain ⟨g,hg,rfl⟩ := mem_image.mp ht
      exact left_window hm hd hp (hm' g hg) hl
    · intro t ht
      obtain ⟨g,hg,rfl⟩ := mem_image.mp ht
      exact hfix g hg
    · intro t ht
      obtain ⟨g,hg,rfl⟩ := mem_image.mp ht
      rw [← hfix g hg]
      have hs : Squarefree (synth U (x g)) := by rw [hx g hg]; exact (hb g hg).2.1
      refine ⟨fun _ => primitive_of_squarefree U _ hs, ?_⟩
      intro hy
      apply (hb g hg).2.2
      rw [← hx g hg]
      exact covers_of_map hm hd hp (hm' g hg) (hi g hg) ha ha' hk hy
  · rw [not_nonempty_iff_eq_empty.mp ht, card_empty]
    exact Nat.zero_le _

/-- 对任意一对互补格给出有限参数的坏点计数，不使用渐近记号。 -/
theorem bad_count (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hv : Matched B u v U V) (hp : paired B U V)
    (ha : 2 * B.natDegree + 𝓹 * a ≤ l + h)
    (ha' : l + h ≤ 2 * B.natDegree + 𝓹 * a + (𝓹-1))
    (hl : ∀ d, l < (U d).natDegree + 𝓹 * L)
    (hk : ∀ d, (V d).natDegree + 𝓹 * k ≤ h + (𝓹-1))
    (T : Finset Poly)
    (hb : ∀ f ∈ T, jet B u f ∧ monicAt l f ∧ Squarefree f ∧ ¬Covers B v f h a) :
    T.card ≤ 𝓺 ^ (1 + L + (L + (𝓹-1) * (L - k))) := by
  -- 对每个坏点取其坐标。最高项给出某个指标和一个非零多项式 P。
  choose! x hx using fun f hf => hv.exists_left hp hm hs hd (hb f hf).1
  let I := (univ : Finset (Fin 𝓹)) ×ˢ vectors L
  let S := fun j : Fin 𝓹 × Poly =>
    T.filter fun g => x g j.1 = j.2 ∧ pivot U (x g) l j.1
  have hsub : T ⊆ I.biUnion S := by
    intro f hf
    have hm' : monicAt l (synth U (x f)) := by rw [hx f hf]; exact (hb f hf).2.1
    obtain ⟨i,hi⟩ := pivot_exists hm hv hp hm'
    refine mem_biUnion.mpr ⟨(i,x f i), mem_product.mpr ⟨mem_univ _, ?_⟩,
      mem_filter.mpr ⟨hf, rfl, hi⟩⟩
    exact mem_vectors.mpr (left_window hm hv hp hm' hl i)
  have hbound (j : Fin 𝓹 × Poly) (_ : j ∈ I) : (S j).card ≤ 𝓺 ^ (L + (𝓹-1) * (L-k)) := by
    apply bad_slice hm hv hp ha ha' hl hk (S j) x
      (fun g hg => hx g (mem_filter.mp hg).1)
      (fun g hg => (hb g (mem_filter.mp hg).1).2) j.1 j.2
    · exact fun _ hg => (mem_filter.mp hg).2.1
    · exact fun _ hg => (mem_filter.mp hg).2.2
  have hcard : I.card ≤ 𝓺 ^ (1 + L) := by
    unfold I
    rw [card_product, card_univ, Fintype.card_fin,
      card_vectors, pow_add, pow_one]
    exact Nat.mul_le_mul_right _ char_le_order
  rw [pow_add]
  exact (card_le_card hsub).trans ((card_biUnion_le_card_mul I S _ hbound).trans
    (Nat.mul_le_mul_right _ hcard))

theorem char_div (d : ℕ) : 𝓹 * (d / 𝓹) ≤ d ∧ d < 𝓹 * (d / 𝓹) + 𝓹 := by
  have := Nat.div_add_mod d 𝓹
  have := Nat.mod_lt d char_pos
  omega

theorem char_floor {n d : ℕ} (h : 𝓹*n ≤ d) : n ≤ d/𝓹 :=
  (Nat.le_div_iff_mul_le char_pos).mpr (by rwa [mul_comm])

theorem char_ceil {n d : ℕ} (h : d < 𝓹*n) : d/𝓹 < n :=
  (Nat.div_lt_iff_lt_mul char_pos).mpr (by rwa [mul_comm])

/-- Counting exceptional squarefree factors uniformly in the characteristic. -/
theorem balanced_bad_count {w z e : ℕ} (hm : B.Monic) (hs : Squarefree B)
    (hd : dual B u v)
    (hbal : ∀ f : Poly, jet B u f → f ≠ 0 → B.natDegree ≤ f.natDegree + e)
    (he : e ≤ z) (hz : z ≤ w) (T : Finset Poly)
    (ht : ∀ f ∈ T, jet B u f ∧ monicAt (B.natDegree + w) f ∧ Squarefree f ∧
      ¬Covers B v f (B.natDegree + z) ((w + z) / 𝓹)) :
    T.card * 𝓺 ^ z ≤ 𝓺 ^ (w + (w+z)/𝓹 + 2*e + 2*𝓹 + 2) := by
  obtain ⟨U,V,hv,hp⟩ := dual_bases hm hs hd
  let L := (w + e) / 𝓹 + 1
  let k := (z - e) / 𝓹
  have hL : w + e < 𝓹*L ∧ 𝓹*L ≤ w+e+𝓹 := by
    unfold L
    rw [mul_add,mul_one]
    have := char_div (w+e)
    omega
  have hK : 𝓹*k ≤ z-e ∧ z-e < 𝓹*k + 𝓹 := char_div _
  have hl (i) : B.natDegree + w < (U i).natDegree + 𝓹 * L := by
    have h := hbal _ (hv.left.congr i) (hv.left.monic i).ne_zero
    omega
  have hk (i) : (V i).natDegree + 𝓹 * k ≤ B.natDegree + z + (𝓹-1) := by
    have h := hbal _ (hv.left.congr i) (hv.left.monic i).ne_zero
    have hi := hv.degrees i
    omega
  have ha := char_div (w+z)
  have hc := bad_count hm hs hd hv hp (a := (w+z)/𝓹) (h := B.natDegree + z)
    (l := B.natDegree + w) (by omega) (by omega) hl hk T ht
  apply le_trans (Nat.mul_le_mul_right (𝓺 ^ z) hc)
  rw [← pow_add]
  apply Nat.pow_le_pow_right order_pos
  have hkl : k ≤ L := by
    apply (Nat.mul_le_mul_left_iff char_pos).mp
    omega
  have hsum : L + k ≤ (w+z)/𝓹 + 1 := by
    have ht : (w+e)/𝓹 + k ≤ (w+z)/𝓹 := by
      apply char_floor
      rw [mul_add]
      have := char_div (w+e)
      omega
    unfold L
    omega
  have hsub : (𝓹-1)*(L-k)+(L-k) = 𝓹*L-𝓹*k := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,char_pred,Nat.mul_sub]
  omega

end
end OddGoldbach.Critical

end
