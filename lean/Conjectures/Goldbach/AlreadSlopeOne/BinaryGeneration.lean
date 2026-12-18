import Conjectures.Goldbach.AlreadSlopeOne.LocalWittReduction
import Conjectures.Goldbach.AlreadSlopeOne.WittWeights

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 把三条直线上的消失条件转为二元齐次多项式的生成条件。对每个大素数，验证该多项式属于所需子空间的乘积。 -/

section -- P.M21775
noncomputable section
namespace Arithmetic.Flat.One
open APF APF.PPM.WCP MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms
open Arithmetic.BinaryForms.AlgA (supportFilter)

namespace FactorExtraction

/-- 对所有变量采用相同的截断长度 m+1。 -/
abbrev uniformTruncationLength (ι : Type) (m : ℕ) : ι → ℕ := fun _ => m + 1

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

/-- 先按一次型换元再代入三个维特向量，等于直接代入 L 与 θL+Y^e U。 -/
theorem evalLinearShift (θ : WittVector p K) (e : ℕ) (y : ι) (L U : WittVector p (psIdl K (uniformTruncationLength ι m)))
    (Q : psIdl K (depA 2 (m + 1))) :
    ev K (depA 3 (m + 1)) ![L, aevalId p (uniformTruncationLength ι m) K y, U] (ev K (depA 2 (m + 1)) (finrankEqDep p K m θ e) Q) =
      ev K (depA 2 (m + 1)) ![L, WittVector.map C θ * L + aevalId p (uniformTruncationLength ι m) K y ^ e * U] Q := by
  set φ := ev K (depA 3 (m + 1)) ![L, aevalId p (uniformTruncationLength ι m) K y, U]
  have h : ∀ l, WittVector.truncate (m + 1) (WittVector.map (φ : psIdl K (depA 3 (m + 1)) →+* psIdl K (uniformTruncationLength ι m))
      (aevalId p (depA 3 (m + 1)) K l)) = WittVector.truncate (m + 1) (![L, aevalId p (uniformTruncationLength ι m) K y, U] l) :=
    fun l => wittVecE2 (dep := depA 3 (m + 1)) _ l
  have hC : WittVector.map (φ : psIdl K (depA 3 (m + 1)) →+* psIdl K (uniformTruncationLength ι m)) (WittVector.map C θ) =
      WittVector.map C θ := by
    ext j
    simp [WittVector.map_coeff, φ, ev]
  rw [sfE]
  refine DFunLike.congr_fun (evalId5L fun l => ?_) Q
  fin_cases l
  · exact h 0
  · have h0 : WittVector.truncate (m + 1) (WittVector.map (φ : psIdl K (depA 3 (m + 1)) →+* psIdl K (uniformTruncationLength ι m))
        (aevalId p (depA 3 (m + 1)) K 0)) = WittVector.truncate (m + 1) L := h 0
    have h1 : WittVector.truncate (m + 1) (WittVector.map (φ : psIdl K (depA 3 (m + 1)) →+* psIdl K (uniformTruncationLength ι m))
        (aevalId p (depA 3 (m + 1)) K 1)) = WittVector.truncate (m + 1) (aevalId p (uniformTruncationLength ι m) K y) := h 1
    have h2 : WittVector.truncate (m + 1) (WittVector.map (φ : psIdl K (depA 3 (m + 1)) →+* psIdl K (uniformTruncationLength ι m))
        (aevalId p (depA 3 (m + 1)) K 2)) = WittVector.truncate (m + 1) U := h 2
    show WittVector.truncate (m + 1) (WittVector.map (φ : psIdl K (depA 3 (m + 1)) →+* psIdl K (uniformTruncationLength ι m))
        (WittVector.map C θ * aevalId p (depA 3 (m + 1)) K 0 +
          aevalId p (depA 3 (m + 1)) K 1 ^ e * aevalId p (depA 3 (m + 1)) K 2)) =
      WittVector.truncate (m + 1) (WittVector.map C θ * L + aevalId p (uniformTruncationLength ι m) K y ^ e * U)
    simp only [map_add, map_mul, map_pow, hC, h0, h1, h2]

/-- 支撑上每一项都含有足够高的零层幂次，因此求值后可提出该变量的 N 次幂。 -/
theorem zeroLayerPowDvdEval (y : ι) (L U : WittVector p (psIdl K (uniformTruncationLength ι m))) {N : ℕ} {s : ℝ}
    {Q : psIdl K (depA 3 (m + 1))} (hQ : Q ∈ sm101 p K m s) (hs : (N : ℝ) ≤ s) :
    grpOver p (uniformTruncationLength ι m) K (X y) ^ N ∣ ev K (depA 3 (m + 1)) ![L, aevalId p (uniformTruncationLength ι m) K y, U] Q := by
  have hb : grpOver p (uniformTruncationLength ι m) K (X y) ^ N = (aevalId p (uniformTruncationLength ι m) K y).coeff 0 ^ (p ^ m * N) := by
    rw [grpOver, aeval_X, pow_mul]
    rfl
  rw [hb, ← Q.support_sum_monomial_coeff, map_sum]
  refine Finset.dvd_sum fun a ha => ?_
  have hN : p ^ m * N ≤ a (succPos m) := by
    have h : s ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := (mem_restrictSupport_iff K).1 hQ ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have h' : (N : ℝ) * (p : ℝ) ^ m ≤ a (succPos m) := (le_div_iff₀ hp).1 (hs.trans h)
    rw [mul_comm]
    exact_mod_cast h'
  rw [ev, aeval_monomial]
  refine Dvd.dvd.mul_left ((pow_dvd_pow _ hN).trans ?_) _
  by_cases h0 : a (succPos m) = 0
  · simp [h0]
  · exact Finset.dvd_prod_of_mem (fun v => ((![L, aevalId p (uniformTruncationLength ι m) K y, U] v.1.1).coeff v.1.2) ^ a v)
      (Finsupp.mem_support_iff.2 h0)

/-- 求导损失至多为 e+m+1 时，逐项提取同一个因子，再合并为整个低权部分的整除式。 -/
theorem zeroLayerPowDvdLowWeightPart (θ : WittVector p K) (e : ℕ) (g : ℝ) (P : psIdl K (depA 2 (m + 1))) (y : ι)
    (L U : WittVector p (psIdl K (uniformTruncationLength ι m))) (E' : Pt p (Fin 2) (psIdl K (uniformTruncationLength ι m))) (N : ℕ)
    (hP : P ∈ submodAux_85 p K m θ e g) (hN : (N : ℝ) ≤ g - (e + m + 1)) :
    ∃ R, supportFilter p K m P ![L, WittVector.map C θ * L + aevalId p (uniformTruncationLength ι m) K y ^ e * U] E' =
      grpOver p (uniformTruncationLength ι m) K (X y) ^ N * R := by
  have key : ∀ I ∈ (isRelBind p (depA 2 (m + 1)) K P).support.filter (fun I => idlEqP p 1 I < 1),
      ∃ R : psIdl K (uniformTruncationLength ι m), ev K (depA 2 (m + 1))
        ![L, WittVector.map C θ * L + aevalId p (uniformTruncationLength ι m) K y ^ e * U] (D p K I P) =
          grpOver p (uniformTruncationLength ι m) K (X y) ^ N * R := by
    intro I hI
    have hlt := (Finset.mem_filter.1 hI).2
    have h0 : 0 ≤ idlEqP p 1 I := degNonneg (p := p) (fun _ => zero_le_one) I
    have hQ : ev K _ (finrankEqDep p K m θ e) (D p K I P) ∈ sm101 p K m (g - (e + m + 1) * idlEqP p 1 I) :=
      (Submodule.mem_iInf _).1 hP I
    have hN' : (N : ℝ) ≤ g - (e + m + 1) * idlEqP p 1 I := by
      have : ((e : ℝ) + m + 1) * idlEqP p 1 I ≤ (e + m + 1) := by
        have : (0 : ℝ) ≤ e + m + 1 := by positivity
        nlinarith
      linarith
    obtain ⟨R, hR⟩ := zeroLayerPowDvdEval y L U hQ hN'
    exact ⟨R, by rw [← evalLinearShift, hR]⟩
  choose R hR using key
  classical
  refine ⟨∑ I ∈ (isRelBind p (depA 2 (m + 1)) K P).support.filter (fun I => idlEqP p 1 I < 1),
    (if hI : I ∈ (isRelBind p (depA 2 (m + 1)) K P).support.filter (fun I => idlEqP p 1 I < 1) then R I hI else 0) *
      ev K (depA 2 (m + 1)) E' (monomial I 1), ?_⟩
  rw [supportFilter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [hI, ↓reduceDIte]
  rw [hR I hI, mul_assoc]

end FactorExtraction
end Arithmetic.Flat.One
end
end

section -- P.M64811
noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.BinaryForms

namespace PrimeMvPolyCond_4

section dep18
variable {σ K : Type} [CommRing K]

/-- 将固定权的齐次多项式按整数分次，乘积的权相加。 -/
def weightedGrading (w : σ → ℕ) : WVD.MulSubgroups (MvPolynomial σ K) where
  F γ :=
    { carrier := {b | ∀ d ∈ b.support, (Finsupp.weight w d : ℤ) = γ}
      zero_mem' := by simp
    , add_mem' := fun {a b} ha hb d hd => by
        classical
        exact (Finset.mem_union.1 (support_add hd)).elim (ha d) (hb d)
      neg_mem' := fun {a} ha d hd => ha d (by rwa [support_neg] at hd) }
  one := by
    intro d hd
    rw [← C_1, C_apply] at hd
    rw [Finset.mem_singleton.1 (support_monomial_subset hd)]; simp
  mul := by
    classical
    intro x y a b ha hb d hd
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.1 (support_mul a b hd)
    rw [map_add, Nat.cast_add, ha d₁ hd₁, hb d₂ hd₂]

end dep18

/-- 对幂次归纳，n 次幂所在的分次为原分次的 n 倍。 -/
theorem powMemGradedPiece {S : Type} [CommRing S] (Φ : WVD.MulSubgroups S) {a : S} {γ : ℤ} (ha : a ∈ Φ.F γ) (n : ℕ) :
    a ^ n ∈ Φ.F (n * γ) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℤ) * γ = n * γ + γ := by push_cast; ring
    rw [pow_succ, h]; exact Φ.mul ih ha

/-- 有限乘积所在的分次等于各因子分次之和。 -/
theorem prodMemGradedPiece {S τ : Type} [CommRing S] (Φ : WVD.MulSubgroups S) (s : Finset τ) (f : τ → S) (g : τ → ℤ)
    (h : ∀ t ∈ s, f t ∈ Φ.F (g t)) : ∏ t ∈ s, f t ∈ Φ.F (∑ t ∈ s, g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact Φ.mul (h t (Finset.mem_insert_self t s)) (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

section degrees
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {natural37 : κ → ℕ} {K : Type} [CommRing K]

/-- 常数一的加权次数为零。 -/
theorem depMembership_2 (ω : ι → ℝ) : (1 : psIdl K dep) ∈ smDep p dep K ω 0 := by
  intro _ ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  change idlEqP p ω (0 : ProjH dep) ≤ 0
  simp [idlEqP]

/-- 增加加权次数上界，子模随之扩大。 -/
theorem depBound {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : psIdl K dep} (h : Q ∈ smDep p dep K ω γ) :
    Q ∈ smDep p dep K ω γ' :=
  fun _ ha => le_trans (h ha) hγ

variable [Fact p.Prime]

/-- 有限乘积的加权次数至多为各因子次数界之和。 -/
theorem prodMemWeightBound {τ : Type} {ω : ι → ℝ} (s : Finset τ) (f : τ → psIdl K dep) (γ : τ → ℝ)
    (h : ∀ t ∈ s, f t ∈ smDep p dep K ω (γ t)) : ∏ t ∈ s, f t ∈ smDep p dep K ω (∑ t ∈ s, γ t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_2 ω
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact mulDep (h t (Finset.mem_insert_self t s)) (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

/-- 把归一化权展开成各指数乘以 p^j/p^m 的和。 -/
theorem supp6 {m : ℕ} (hDepPos_3 : ∀ l, dep l = m + 1) (a : ProjH dep) :
    idlEqP p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [natBd, hDepPos_3, pow_succ, pow_succ]
  rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]

/-- 代入坐标幂的乘积，按对应的指数求和得到单项式的权界。 -/
theorem depMemSubmodDep_13 {m : ℕ} (hDepPos_3 : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ : ℝ} (x : Pt p ι (psIdl K natural37))
    (hx : ∀ v : inrE dep, (x v.1.1).coeff v.1.2 ∈ smDep p natural37 K ω' (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    (a : ProjH dep) : ev K dep x (monomial a 1) ∈ smDep p natural37 K ω' (Λ * idlEqP p 1 a) := by
  have h : ev K dep x (monomial a 1) = ∏ v ∈ a.support, (x v.1.1).coeff v.1.2 ^ a v := by
    rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  rw [h, supp6 hDepPos_3, Finset.mul_sum]
  refine prodMemWeightBound _ _ _ fun v _ => ?_
  convert powDep (hx v) (a v) using 2
  ring

/-- 将上式用于支撑中的每个单项式，得到代入整个多项式后的权界。 -/
theorem depMemDep {m : ℕ} (hDepPos_3 : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ γ : ℝ} (hΛ : 0 ≤ Λ) (x : Pt p ι (psIdl K natural37))
    (hx : ∀ v : inrE dep, (x v.1.1).coeff v.1.2 ∈ smDep p natural37 K ω' (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K 1 γ) : ev K dep x Q ∈ smDep p natural37 K ω' (Λ * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _ (depBound (mul_le_mul_of_nonneg_left (hQ ha) hΛ) (depMemSubmodDep_13 hDepPos_3 x hx a))

end degrees

section existsMvPolyAeval_3
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

/-- 用不交并区分五个关系式的分量和额外乘子的分量。 -/
abbrev RelationMultiplierIndex : Type := inrE (fun _ : Fin 5 => m + 1) ⊕ Fin (m + 1)

/-- 只给关系式一侧的坐标按层号赋权。 -/
def relationWeight : RelationMultiplierIndex m → ℕ := Sum.elim (fun v => p ^ v.1.2) fun _ => 0

/-- 只给额外乘子一侧的坐标按层号赋权。 -/
def multiplierWeight : RelationMultiplierIndex m → ℕ := Sum.elim (fun _ => 0) fun j => p ^ (j : ℕ)

/-- 构造编号为 j₀ 的关系式对应的通用向量。 -/
def universalRelationVector (j₀ : Fin 5) : WittVector p (MvPolynomial (RelationMultiplierIndex m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inl ⟨(j₀, j), h⟩) else 0

/-- 构造额外乘子的通用向量，并在第 m 层之后补零。 -/
def universalMultiplierVector : WittVector p (MvPolynomial (RelationMultiplierIndex m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inr ⟨j, h⟩) else 0

/-- 把常量、通用关系式和额外乘子相乘，作为二元增量的第二坐标。 -/
def universalIncrement (c' : WittVector p K) (j₀ : Fin 5) : Pt p (Fin 2) (MvPolynomial (RelationMultiplierIndex m) K) :=
  ![0, WittVector.map C c' * universalRelationVector p K m j₀ * universalMultiplierVector p K m]

/-- 用五个实际关系式和乘子 w 的各层系数进行特化。 -/
def specializeIncrement (r : ℕ) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) (w : WittVector p (psIdl K (arithmeticAux_2 r m))) :
    MvPolynomial (RelationMultiplierIndex m) K →ₐ[K] psIdl K (arithmeticAux_2 r m) :=
  aeval (Sum.elim (fun v => (aevalAevalEq p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

variable {p K m}

/-- 常数属于零次齐次分量。 -/
theorem constantMemZeroGrade {σ : Type} (w : σ → ℕ) (c : K) : C c ∈ (weightedGrading (K := K) w).F 0 := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]
  simp

/-- 变量属于其自身权指定的齐次分量。 -/
theorem variableMemWeightGrade {σ : Type} (w : σ → ℕ) (s : σ) : X s ∈ (weightedGrading (K := K) w).F (w s) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single s 1) (1 : K)).support := hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd'), Finsupp.weight_single, smul_eq_mul, one_mul]

/-- 在两种权下分别验证通用增量各层的齐次性。 -/
theorem universalIncrementHomogeneous {w : RelationMultiplierIndex m → ℕ} (a b : ℤ) (hab : a + b = 1)
    (hrel : ∀ (j₀ : Fin 5) (j : ℕ) (h : j < m + 1), (w (Sum.inl ⟨(j₀, j), h⟩) : ℤ) = a * (p : ℤ) ^ j)
    (hValuedStrictBound : ∀ (j : ℕ) (h : j < m + 1), (w (Sum.inr ⟨j, h⟩) : ℤ) = b * (p : ℤ) ^ j)
    (c' : WittVector p K) (j₀ : Fin 5) (l : Fin 2) : WVD.AnalyticAtH (weightedGrading w) 1 m (universalIncrement p K m c' j₀ l) := by
  have hc : WVD.AnalyticAtH (weightedGrading (K := K) w) 0 m (WittVector.map C c') := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]; exact constantMemZeroGrade w _
  have hr : WVD.AnalyticAtH (weightedGrading (K := K) w) a m (universalRelationVector p K m j₀) := fun j hj => by
    simp only [universalRelationVector, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hrel j₀ j]
    exact variableMemWeightGrade w _
  have hw : WVD.AnalyticAtH (weightedGrading (K := K) w) b m (universalMultiplierVector p K m) := fun j hj => by
    simp only [universalMultiplierVector, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hValuedStrictBound j]
    exact variableMemWeightGrade w _
  fin_cases l
  · exact WVD.AnalyticAtH.aevalIff
  · exact ((hc.mul hr).mul hw).ofeqA (by rw [zero_add, hab])

end existsMvPolyAeval_3

section specializeIncrement
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)}
  {w : WittVector p (psIdl K (arithmeticAux_2 r m))} {c' : WittVector p K} {j₀ : Fin 5}

/-- 特化后截断到 m+1 层，通用向量与预定的增量一致。 -/
theorem specializeIncrementTruncate (l : Fin 2) :
    WittVector.truncate (m + 1)
        (Pt.map (specializeIncrement p K m r ρ w : MvPolynomial (RelationMultiplierIndex m) K →+* psIdl K (arithmeticAux_2 r m)) (universalIncrement p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w] : Pt p (Fin 2) (psIdl K (arithmeticAux_2 r m))) l) := by
  fin_cases l
  · simp [Pt.map, universalIncrement]
  · show WittVector.truncate (m + 1) (WittVector.map _ (WittVector.map C c' * universalRelationVector p K m j₀ * universalMultiplierVector p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine WVD.wittIffCoeff.2 fun j hj => ?_
    · simp [specializeIncrement]
    · simp only [universalRelationVector, specializeIncrement, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [universalMultiplierVector, specializeIncrement, hj]

/-- 利用求值与特化相容，将增量单项式写为通用表达式的特化。 -/
theorem evalIncrementMonomial (I : ProjH (depA 2 (m + 1))) :
    ev K (depA 2 (m + 1)) (![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w] : Pt p (Fin 2) (psIdl K (arithmeticAux_2 r m)))
        (monomial I 1) =
      specializeIncrement p K m r ρ w (ev K (depA 2 (m + 1)) (universalIncrement p K m c' j₀) (monomial I 1)) := by
  rw [sfE, evalId5L (fun l => (specializeIncrementTruncate l).symm)]

/-- 用逐个因子的齐次性计算代入增量后的单项式的权。 -/
theorem incrementMonomialHomogeneous {w' : RelationMultiplierIndex m → ℕ} (hMvPEqK : ∀ l, WVD.AnalyticAtH (weightedGrading (K := K) w') 1 m (universalIncrement p K m c' j₀ l))
    (I : ProjH (depA 2 (m + 1))) :
    ev K (depA 2 (m + 1)) (universalIncrement p K m c' j₀) (monomial I 1) ∈
      (weightedGrading w').F (∑ v ∈ I.support, (I v : ℤ) * (1 * (p : ℤ) ^ v.1.2)) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact prodMemGradedPiece _ _ _ _ fun v _ => powMemGradedPiece _ (hMvPEqK v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (I v)

/-- 支撑项的权除以 p^m 恰好等于原增量指标的归一化权。 -/
theorem weightEqPowP79 {w' : RelationMultiplierIndex m → ℕ} (hMvPEqK : ∀ l, WVD.AnalyticAtH (weightedGrading (K := K) w') 1 m (universalIncrement p K m c' j₀ l))
    (I : ProjH (depA 2 (m + 1))) {d : RelationMultiplierIndex m →₀ ℕ}
    (hd : d ∈ (ev K (depA 2 (m + 1)) (universalIncrement p K m c' j₀) (monomial I 1)).support) :
    (Finsupp.weight w' d : ℝ) / (p : ℝ) ^ m = idlEqP p 1 I := by
  have h := congrArg (Int.cast : ℤ → ℝ) (incrementMonomialHomogeneous hMvPEqK I d hd)
  push_cast at h
  rw [h, supp6 (fun _ => rfl), Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end specializeIncrement

section algMapIff
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)}
  {w : WittVector p (psIdl K (arithmeticAux_2 r m))} {c' : WittVector p K} {j₀ : Fin 5}

/-- 把指数向量限制到关系式一侧的变量。 -/
def relationExponents (d : RelationMultiplierIndex m →₀ ℕ) : ProjH (fun _ : Fin 5 => m + 1) := Finsupp.equivFunOnFinite.symm fun v => d (Sum.inl v)

/-- 特化一个单项式时，分离出关系式的代入和 w 各分量的幂乘积。 -/
theorem specializeMonomialFactors (d : RelationMultiplierIndex m →₀ ℕ) :
    specializeIncrement p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (aevalAevalEq p K r m ρ) (monomial (relationExponents d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [specializeIncrement, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [relationExponents]

/-- 限制到关系式坐标再归一化，相当于只对第一组权求和再除以 p^m。 -/
theorem normalizedRelationWeight (d : RelationMultiplierIndex m →₀ ℕ) :
    idlEqP p 1 (relationExponents d) = (Finsupp.weight (relationWeight p m) d : ℝ) / (p : ℝ) ^ m := by
  rw [supp6 (fun _ => rfl), Finset.sum_subset (Finset.subset_univ _)
    (fun v _ hvAux => by rw [Finsupp.notMem_support_iff.1 hvAux, Nat.cast_zero, zero_mul]),
    Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [relationExponents, relationWeight, Finset.sum_div, mul_div_assoc]

/-- 利用 w 各层的界，以第二组权估计余因子的次数。 -/
theorem multiplierProductWeightBound {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ smDep p (arithmeticAux_2 r m) K 1 (Γ * p ^ j / p ^ m))
    (d : RelationMultiplierIndex m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      smDep p (arithmeticAux_2 r m) K 1 (Γ * ((Finsupp.weight (multiplierWeight p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine depBound (le_of_eq ?_)
    (prodMemWeightBound Finset.univ _ _ fun j _ => powDep (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [multiplierWeight, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end algMapIff

section sumNeClosedBall
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m k : ℕ}
  {ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)} {w : WittVector p (psIdl K (arithmeticAux_2 r m))} {c' : WittVector p K}
  {j₀ : Fin 5}

/-- 若关系式部分的权介于一与 k 之间，其求值就属于关系子模。 -/
theorem evalMonomialMemRelations {d : RelationMultiplierIndex m →₀ ℕ} (h1 : 1 ≤ idlEqP p 1 (relationExponents d)) (hk : idlEqP p 1 (relationExponents d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (aevalAevalEq p K r m ρ) (monomial (relationExponents d) 1) ∈ submodAux_76 p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk

/-- 把关系式部分与余因子相乘，得到高权单项式在乘积子模中的表示。 -/
theorem wittMemAdd {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ smDep p (arithmeticAux_2 r m) K 1 (Γ * p ^ j / p ^ m)) (I : ProjH (depA 2 (m + 1)))
    (h1 : 1 ≤ idlEqP p 1 I) (hID : idlEqP p 1 I ≤ D') (hD' : D' ≤ k) {Q : psIdl K (arithmeticAux_2 r m)}
    (hQ : Q ∈ smDep p (arithmeticAux_2 r m) K 1 (Λ * (D' - idlEqP p 1 I))) :
    Q * ev K (depA 2 (m + 1))
        (![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w] : Pt p (Fin 2) (psIdl K (arithmeticAux_2 r m))) (monomial I 1) ∈
      submodAux_76 p K r m k ρ * smDep p (arithmeticAux_2 r m) K 1 ((Λ + Γ) * D') := by
  have hrel := universalIncrementHomogeneous (K := K) (w := relationWeight p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j) (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have hValuedStrictBound := universalIncrementHomogeneous (K := K) (w := multiplierWeight p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero) (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [evalIncrementMonomial, (ev K (depA 2 (m + 1)) (universalIncrement p K m c' j₀) (monomial I 1)).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (depA 2 (m + 1)) (universalIncrement p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (depA 2 (m + 1)) (universalIncrement p K m c' j₀) (monomial I 1)).coeff d • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have hdegAux : idlEqP p 1 (relationExponents d) = idlEqP p 1 I := by rw [normalizedRelationWeight, weightEqPowP79 hrel I hd]
  have hWittVector_5 := multiplierProductWeightBound hw d
  rw [weightEqPowP79 hValuedStrictBound I hd] at hWittVector_5
  rw [hm, map_smul, specializeMonomialFactors, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (aevalAevalEq p K r m ρ) (monomial (relationExponents d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (aevalAevalEq p K r m ρ) (monomial (relationExponents d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul (evalMonomialMemRelations (hdegAux ▸ h1) (hdegAux ▸ hID.trans hD'))
    (depBound ?_ (mulDep hWittVector_5 hQ)))
  nlinarith [degNonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end sumNeClosedBall

end PrimeMvPolyCond_4

open PrimeMvPolyCond_4 in
/-- 对高权项求和，得到完整求值与低权展开之差的子模归属。 -/
theorem highWeightRemainderMemProduct : PrimeMvPolyCond_4 := by
  intro p _ K _ r m k ρ j₀ c' P x w D' Λ Γ hP hD' hΛ hΓ hx hw
  rw [eval10 x _ P (subset_refl _), supportFilter,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => idlEqP p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ idlEqP p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : idlEqP p 1 I ≤ D'
  · exact wittMemAdd hΛ hΓ hw I h1 hID hD'
      (depMemDep (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (depMem I hP))
  · have hzeroA : D p K I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : idlEqP p 1 a ≤ D' - idlEqP p 1 I := depMem I hP ha
      rw [not_le] at hID
      linarith [degNonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [hzeroA, map_zero, zero_mul]
    exact zero_mem _

end Arithmetic.BinaryForms.AlgA
end
end

section -- P.M47033
noncomputable section
namespace Arithmetic.Flat.One
open APF APF.PPM.WCP MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms
open Arithmetic.BinaryForms.AlgA (supportFilter)
open Arithmetic.BinaryForms.AlgA.PrimeMvPolyCond_4 (RelationMultiplierIndex relationWeight multiplierWeight universalRelationVector universalMultiplierVector universalIncrement relationExponents universalIncrementHomogeneous
  weightEqPowP79 normalizedRelationWeight depBound prodMemWeightBound depMemDep)
open APF.ResGeo (PFC)

namespace FactorExtraction

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {m k : ℕ} {y w : WittVector p (psIdl K (uniformTruncationLength ι m))}

/-- 把两组形式变量分别代入给定的维特向量坐标。 -/
private def specializeIncrement (y w : WittVector p (psIdl K (uniformTruncationLength ι m))) : MvPolynomial (RelationMultiplierIndex m) K →ₐ[K] psIdl K (uniformTruncationLength ι m) :=
  aeval (Sum.elim (fun v => y.coeff v.1.2) fun j => w.coeff j)

/-- 先作通用乘法再特化，得到单项式在 (0,yw) 上的求值。 -/
private theorem evalIncrementMonomial (I : ProjH (depA 2 (m + 1))) :
    ev K (depA 2 (m + 1)) (![0, y * w] : Pt p (Fin 2) (psIdl K (uniformTruncationLength ι m))) (monomial I 1) =
      specializeIncrement y w (ev K (depA 2 (m + 1)) (universalIncrement p K m 1 0) (monomial I 1)) := by
  rw [sfE]
  refine DFunLike.congr_fun (evalId5L fun l => ?_) _
  fin_cases l
  · simp [Pt.map, universalIncrement]
  · show WittVector.truncate (m + 1) (y * w) =
      WittVector.truncate (m + 1) (WittVector.map _ (WittVector.map C 1 * universalRelationVector p K m 0 * universalMultiplierVector p K m))
    rw [map_one, one_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) ?_ ?_ <;> refine (WVD.wittIffCoeff.2 fun j hj => ?_).symm
    · simp only [universalRelationVector, specializeIncrement, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [universalMultiplierVector, specializeIncrement, hj]

/-- 将特化后的单项式分解为来自 y 的因子和来自 w 的坐标幂乘积。 -/
private theorem specializeMonomialFactors (d : RelationMultiplierIndex m →₀ ℕ) :
    specializeIncrement y w (monomial d 1) = ev K (fun _ : Fin 5 => m + 1) (fun _ => y) (monomial (relationExponents d) 1) *
      ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [specializeIncrement, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [relationExponents]

/-- 由 w 的分量权界逐项估计坐标幂的乘积。 -/
private theorem multiplierProductWeightBound {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ smDep p (uniformTruncationLength ι m) K 1 (Γ * p ^ j / p ^ m))
    (d : RelationMultiplierIndex m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      smDep p (uniformTruncationLength ι m) K 1 (Γ * ((Finsupp.weight (multiplierWeight p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine depBound (le_of_eq ?_)
    (prodMemWeightBound Finset.univ _ _ fun j _ => powDep (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [multiplierWeight, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- 当单项式的权介于一与 k 之间时，将所有变量代入同一关系式即可得到关系子模的元素。 -/
private theorem depMemFinsupp (ρ : Pt p κ (psIdl K (uniformTruncationLength ι m))) (i₀ : κ) {a : ProjH fun _ : Fin 5 => m + 1}
    (h1 : 1 ≤ idlEqP p 1 a) (hk : idlEqP p 1 a ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (fun _ => ρ i₀) (monomial a 1) ∈ sm15 p K (m + 1) k ρ := by
  let f : inrE (fun _ : Fin 5 => m + 1) → inrE fun _ : κ => m + 1 := fun v => ⟨(i₀, v.1.2), v.2⟩
  have hdegAux : idlEqP p 1 (a.mapDomain f) = idlEqP p 1 a := by
    rw [idlEqP, idlEqP, Finsupp.weight_apply, Finsupp.weight_apply]
    exact Finsupp.sum_mapDomain_index (h := fun v c => c • ((1 : κ → ℝ) v.1.1 * natBd p v)) (fun _ => zero_smul _ _)
      fun _ _ _ => add_smul _ _ _
  refine ⟨monomial (a.mapDomain f) 1, Submodule.mem_inf.2 ⟨fun b hb => ?_, fun b hb => ?_⟩, ?_⟩
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact h1.trans hdegAux.ge
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact hdegAux.le.trans hk
  · rw [AlgHom.toLinearMap_apply, ← rename_monomial, ev, ev, aeval_rename]
    rfl

/-- 把含有关系式的因子放进关系子模，其余乘子用 (Λ+Γ)D 控制加权次数。 -/
private theorem wittMemAdd (ρ : Pt p κ (psIdl K (uniformTruncationLength ι m))) (i₀ : κ) {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ smDep p (uniformTruncationLength ι m) K 1 (Γ * p ^ j / p ^ m)) (I : ProjH (depA 2 (m + 1)))
    (h1 : 1 ≤ idlEqP p 1 I) (hID : idlEqP p 1 I ≤ D') (hD' : D' ≤ k) {Q : psIdl K (uniformTruncationLength ι m)}
    (hQ : Q ∈ smDep p (uniformTruncationLength ι m) K 1 (Λ * (D' - idlEqP p 1 I))) :
    Q * ev K (depA 2 (m + 1)) (![0, ρ i₀ * w] : Pt p (Fin 2) (psIdl K (uniformTruncationLength ι m))) (monomial I 1) ∈
      sm15 p K (m + 1) k ρ * smDep p (uniformTruncationLength ι m) K 1 ((Λ + Γ) * D') := by
  have hrel := universalIncrementHomogeneous (K := K) (w := relationWeight p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j) (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero)
    (1 : WittVector p K) 0
  have hValuedStrictBound := universalIncrementHomogeneous (K := K) (w := multiplierWeight p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero) (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j)
    (1 : WittVector p K) 0
  rw [evalIncrementMonomial, (ev K (depA 2 (m + 1)) (universalIncrement p K m 1 0) (monomial I 1)).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (depA 2 (m + 1)) (universalIncrement p K m 1 0) (monomial I 1)).coeff d) =
      (ev K (depA 2 (m + 1)) (universalIncrement p K m 1 0) (monomial I 1)).coeff d • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have hdegAux : idlEqP p 1 (relationExponents d) = idlEqP p 1 I := by rw [normalizedRelationWeight, weightEqPowP79 hrel I hd]
  have hWittVector_5 := multiplierProductWeightBound hw d
  rw [weightEqPowP79 hValuedStrictBound I hd] at hWittVector_5
  rw [hm, map_smul, specializeMonomialFactors, mul_smul_comm, mul_comm Q, mul_assoc]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul
    (depMemFinsupp ρ i₀ (hdegAux ▸ h1) (hdegAux ▸ hID.trans hD')) (depBound ?_ (mulDep hWittVector_5 hQ)))
  nlinarith [degNonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end

/-- 从移位后的多项式求值中减去低权部分，将剩余的每个高权单项式归入关系子模与有界次数子模的乘积。 -/
theorem shiftRemainderMemProduct {p : ℕ} [Fact p.Prime] {ι κ : Type} {m k : ℕ} (ρ : κ → MvPolynomial ι ℤ) (i₀ : κ)
    (P : psIdl (PFC p) (depA 2 (m + 1))) (x : Pt p (Fin 2) (ExpSr p (m + 1) ι)) (w : WittVector p (ExpSr p (m + 1) ι))
    (D' Λ Γ : ℝ) (hP : P ∈ smDep p _ (PFC p) 1 D') (hD' : D' ≤ k) (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ smDep p (uniformTruncationLength ι m) (PFC p) 1 (Λ * p ^ j / p ^ m))
    (hw : ∀ j ≤ m, w.coeff j ∈ smDep p (uniformTruncationLength ι m) (PFC p) 1 (Γ * p ^ j / p ^ m)) :
    ev (PFC p) _ (x + ![0, Flat.symbol p (m + 1) (ρ i₀) * w]) P -
        supportFilter p (PFC p) m P x ![0, Flat.symbol p (m + 1) (ρ i₀) * w] ∈
      sm15 p (PFC p) (m + 1) k (fun i => Flat.symbol p (m + 1) (ρ i)) * smDep p (uniformTruncationLength ι m) (PFC p) 1 ((Λ + Γ) * D') := by
  rw [eval10 x _ P (subset_refl _), supportFilter,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => idlEqP p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ idlEqP p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : idlEqP p 1 I ≤ D'
  · exact wittMemAdd (fun i => Flat.symbol p (m + 1) (ρ i)) i₀ hΛ hΓ hw I h1 hID hD'
      (depMemDep (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (depMem I hP))
  · have hzeroA : D p (PFC p) I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : idlEqP p 1 a ≤ D' - idlEqP p 1 I := depMem I hP ha
      rw [not_le] at hID
      linarith [degNonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [hzeroA, map_zero, zero_mul]
    exact zero_mem _

end FactorExtraction
end Arithmetic.Flat.One
end
end

section -- P.M85772
noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial

namespace WittTruncatedMultiplierExists

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ)

/-- 以 γλ/p^m 为第 γ 层的权界，构造乘法相容的加法子群族。 -/
def scaledWeightFiltration (m : ℕ) (ω : ι → ℝ) (lam : ℝ) : WVD.MulSubgroups (psIdl K dep) where
  F γ := (smDep p dep K ω (γ * lam / p ^ m)).toAddSubgroup
  one := by
    have h := powDep (p := p) (dep := dep) (K := K) (ω := ω) (Q := 0) (zero_mem (smDep p dep K ω 0)) 0
    simpa using h
  mul := fun {x y a b} ha hb => by
    have h := mulDep (p := p) ha hb
    show a * b ∈ smDep p dep K ω (((x + y : ℤ) : ℝ) * lam / p ^ m)
    convert h using 2
    push_cast
    ring

/-- 取所有不含指定变量 u 的多项式，得到对乘法封闭的常值滤过。 -/
def variableFreeFiltration (u : inrE dep) : WVD.MulSubgroups (psIdl K dep) where
  F _ :=
    { carrier := {P | u ∉ P.vars}
    , add_mem' := fun {a b} ha hb h => by
        classical
        exact (Finset.mem_union.1 (vars_add_subset a b h)).elim ha hb
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa [vars_neg] using ha }
  one := by simp
  mul := fun {_ _ a b} ha hb h => by
    classical
    exact (Finset.mem_union.1 (vars_mul a b h)).elim ha hb

end WittTruncatedMultiplierExists

/-- 将截断几何和的估计分别应用于两种滤过，得到清除分母时的权界和变量限制。 -/
theorem geometricSumWeightAndSupport : WittTruncatedMultiplierExists := by
  intro p _ K _ _ ι dep m y
  refine ⟨Arithmetic.submoduleMatrix.ConstSaturation.teichmullerGeometricSum (m + 1) y, ?_, ?_, ?_⟩
  · rw [Arithmetic.submoduleMatrix.ConstSaturation.truncateMulTeichmullerGeometricSum]
    exact congrArg _ (map_pow _ _ _).symm
  · intro ω lam _ _ hy j hj
    have hI : WVD.AnalyticAtH (WittTruncatedMultiplierExists.scaledWeightFiltration p K dep m ω lam) 1 m y := fun i hi => by
      show y.coeff i ∈ smDep p dep K ω _
      convert hy i hi using 2
      push_cast
      ring
    have h := Arithmetic.submoduleMatrix.ConstSaturation.teichmullerGeometricSumGraded (m + 1) hI j hj
    change _ ∈ smDep p dep K ω _ at h
    convert h using 2
    push_cast
    ring
  · intro u hu j hj
    exact Arithmetic.submoduleMatrix.ConstSaturation.teichmullerGeometricSumGraded (Φ := WittTruncatedMultiplierExists.variableFreeFiltration K dep u) (m + 1) (D := y) (fun i hi => hu i hi) j hj

end Arithmetic.BinaryForms.AlgA
end
end

section -- P.M09450
noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial

namespace WittWeightRules

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

/-- 由支撑上的逐项比较得到加权次数子模关于界的单调性。 -/
theorem depBound {γ γ' : ℝ} (h : γ ≤ γ') {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω γ) : Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h

/-- 常系数多项式的加权次数为零。 -/
theorem constantMemWeightZero (c : K) : (C c : psIdl K dep) ∈ smDep p dep K ω 0 := by
  classical
  refine depIffSupp.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]
    exact (map_zero (Finsupp.weight fun v : inrE dep => ω v.1.1 * natBd p v)).le
  · exact absurd rfl ha

/-- 有限个幂相乘时，各因子的权界按指数加权后求和。 -/
theorem prodPowersMemWeightBound {σ : Type} (s : Finset σ) (f : σ → psIdl K dep) (e : σ → ℕ) (c : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ smDep p dep K ω (c v)) : ∏ v ∈ s, f v ^ e v ∈ smDep p dep K ω (∑ v ∈ s, (e v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constantMemWeightZero (p := p) (dep := dep) (ω := ω) (1 : K)
  | insert v s hvAux ih =>
    rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
    exact mulDep (powDep (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

/-- 将整系数多项式按支撑展开，利用每个变量代入值的权界逐项估计。 -/
theorem aevalMemDep {σ : Type} (P : MvPolynomial σ ℤ) (f : σ → psIdl K dep) (c : σ → ℝ) (γ : ℝ)
    (hf : ∀ v ∈ P.vars, f v ∈ smDep p dep K ω (c v))
    (hP : ∀ a ∈ P.support, ∑ v ∈ a.support, (a v : ℝ) * c v ≤ γ) : aeval f P ∈ smDep p dep K ω γ := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem (depBound (hP a ha) (prodPowersMemWeightBound _ _ _ _ fun v hvAux => hf v ?_)) _
  exact (mem_vars_iff_mem_support v).2 ⟨a, ha, hvAux⟩

/-- 将自然数权转到实数上，写成支撑上的有限和。 -/
theorem finsupp2 {σ : Type} (w : σ → ℕ) (a : σ →₀ ℕ) :
    (Finsupp.weight w a : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  push_cast
  simp [smul_eq_mul]

/-- 只用到前 j 层的通用运算多项式可直接代入两组维特坐标的权界。 -/
theorem wittOperationWeightBound (m j : ℕ) (hj : j ≤ m) (φ : MvPolynomial (Fin 2 × ℕ) ℤ)
    (hφ : φ.vars ⊆ Finset.univ ×ˢ Finset.range (j + 1)) (x y : WittVector p (psIdl K dep)) (lam mu γ : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ smDep p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ smDep p dep K ω (mu * p ^ i / p ^ m))
    (hγ : ∀ a ∈ φ.support,
      ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤ γ) :
    WittVector.peval φ ![x.coeff, y.coeff] ∈ smDep p dep K ω γ := by
  refine aevalMemDep φ _ _ γ (fun v hvAux => ?_) hγ
  obtain ⟨b, i⟩ := v
  have hi : i ≤ m := (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 (hφ hvAux)).2)).trans hj
  fin_cases b
  · simpa using hx i hi
  · simpa using hy i hi

omit [Fact p.Prime] in
/-- 把两组坐标的层号权与各自的倍数合成为一个整数权函数。 -/
theorem pairedCoordinateWeight (δ ε : ℕ) (a : Fin 2 × ℕ →₀ ℕ) :
    ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then δ else ε : ℕ) : ℝ) * (p : ℝ) ^ v.2) =
      (Finsupp.weight (Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.arithmeticAllDegreesForm_10 p δ ε) a : ℝ) := by
  rw [finsupp2]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.arithmeticAllDegreesForm_10]
  push_cast
  ring

/-- 维特减法的第 n 个分量在两组变量的共同层号权下齐次，权为 p^n。 -/
theorem wittSubHomogeneous (n : ℕ) :
    IsWeightedHomogeneous (Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.arithmeticAllDegreesForm_10 p 1 1) (WittVector.wittSub p n) (1 * p ^ n) := by
  refine Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.weightedHomogeneousOfGhostComponents p (Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.arithmeticAllDegreesForm_10 p 1 1) 1
    (WittVector.wittSub p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) - rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 - X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_sub, bind₁_X_right, bind₁_X_right]
  · have h0 := Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.wittPolynomialBlockHomogeneous p 1 1 0 n
    have h1 := Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.wittPolynomialBlockHomogeneous p 1 1 1 n
    rw [ite_self] at h0 h1
    exact (mem_weightedHomogeneousSubmodule ℤ _ _ _).1 (Submodule.sub_mem _
      ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h0) ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h1))

omit [Fact p.Prime] in
/-- 将两组权的尺度都放大到较大者，得到共同的单项式权界。 -/
theorem pairedWeightLeMax (m j : ℕ) (a : Fin 2 × ℕ →₀ ℕ)
    (h : Finsupp.weight (Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.arithmeticAllDegreesForm_10 p 1 1) a = 1 * p ^ j) (lam mu : ℝ) :
    ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤
      max lam mu * p ^ j / p ^ m := by
  have e := pairedCoordinateWeight (p := p) 1 1 a
  rw [h] at e
  calc ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m)
      ≤ ∑ v ∈ a.support, (a v : ℝ) * (max lam mu / p ^ m *
          (((if v.1 = 0 then 1 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2)) := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hq : (0 : ℝ) ≤ (p : ℝ) ^ v.2 / (p : ℝ) ^ m := by positivity
        rw [ite_self, Nat.cast_one, one_mul, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
        split_ifs
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hq
        · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hq
    _ = max lam mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 1 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = max lam mu * p ^ j / p ^ m := by
        rw [e]
        push_cast
        ring

/-- 维特乘积的第 j 个分量使用两个尺度之和。 -/
theorem wittMulCoeffWeightBound (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (psIdl K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ smDep p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ smDep p dep K ω (mu * p ^ i / p ^ m)) :
    (x * y).coeff j ∈ smDep p dep K ω ((lam + mu) * p ^ j / p ^ m) := by
  rw [WittVector.mul_coeff]
  refine wittOperationWeightBound m j hj _ (WittVector.wittMul_vars p j) x y lam mu _ hx hy fun a ha => le_of_eq ?_
  have e0 := pairedCoordinateWeight (p := p) 1 0 a
  have e1 := pairedCoordinateWeight (p := p) 0 1 a
  rw [Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.wittMultiplicationHomogeneous p 1 0 j (mem_support_iff.1 ha)] at e0
  rw [Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.wittMultiplicationHomogeneous p 0 1 j (mem_support_iff.1 ha)] at e1
  have hsplit : ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) =
      lam / p ^ m * ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then 1 else 0 : ℕ) : ℝ) * (p : ℝ) ^ v.2) +
      mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then 0 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> push_cast <;> ring
  rw [hsplit, e0, e1]
  push_cast
  ring

/-- 维特和的第 j 个分量使用两个尺度的最大值。 -/
theorem wittAddCoeffWeightBound (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (psIdl K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ smDep p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ smDep p dep K ω (mu * p ^ i / p ^ m)) :
    (x + y).coeff j ∈ smDep p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.add_coeff]
  exact wittOperationWeightBound m j hj _ (WittVector.wittAdd_vars p j) x y lam mu _ hx hy fun a ha =>
    pairedWeightLeMax m j a (Arithmetic.submoduleMatrix.ExplicitInequalities.Loc.wittAdditionHomogeneous p 1 j (mem_support_iff.1 ha)) lam mu

/-- 维特差与维特和满足相同的分量权界。 -/
theorem wittSubCoeffWeightBound (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (psIdl K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ smDep p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ smDep p dep K ω (mu * p ^ i / p ^ m)) :
    (x - y).coeff j ∈ smDep p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.sub_coeff]
  exact wittOperationWeightBound m j hj _ (WittVector.wittSub_vars p j) x y lam mu _ hx hy fun a ha =>
    pairedWeightLeMax m j a (wittSubHomogeneous j (mem_support_iff.1 ha)) lam mu

/-- 泰希米勒代表元只有零层可能非零，因此零层的界即可控制各层。 -/
theorem teichmullerWeightBound (m : ℕ) (c : psIdl K dep) (lam : ℝ) (hc : c ∈ smDep p dep K ω (lam / p ^ m)) (j : ℕ) :
    (WittVector.teichmuller p c).coeff j ∈ smDep p dep K ω (lam * p ^ j / p ^ m) := by
  cases j with
  | zero => simpa using hc
  | succ j =>
    rw [WittVector.teichmuller_coeff_pos p c (j + 1) (Nat.succ_pos j)]
    exact Submodule.zero_mem _

/-- 维特常量的每个分量都是常系数多项式。 -/
theorem constantWittWeightBound (c : WittVector p K) (j : ℕ) :
    (WittVector.map (C : K →+* psIdl K dep) c).coeff j ∈ smDep p dep K ω 0 := by
  rw [WittVector.map_coeff]
  exact constantMemWeightZero _

/-- 单个变量的权等于它的基础权乘以对应层的归一化因子。 -/
theorem variableMemNormalizedWeight (v : inrE dep) : (X v : psIdl K dep) ∈ smDep p dep K ω (ω v.1.1 * natBd p v) := by
  classical
  refine depIffSupp.2 fun a ha => le_of_eq ?_
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  swap
  · exact absurd rfl ha
  subst h
  simp [idlEqP, Finsupp.weight_apply]

/-- 当截断长度为 m+1 时，第 j 个通用分量的权为 ω(l)p^j/p^m。 -/
theorem universalWittCoeffBound (m : ℕ) (l : ι) (hl : dep l = m + 1) (j : ℕ) (hj : j ≤ m) :
    (aevalId p dep K l).coeff j ∈ smDep p dep K ω (ω l * p ^ j / p ^ m) := by
  have hjl : j < dep l := by omega
  have hcoeff : (aevalId p dep K l).coeff j = (X ⟨(l, j), hjl⟩ : psIdl K dep) := by
    simp only [aevalId, WittVector.coeff_mk, hjl, ↓reduceDIte]
  rw [hcoeff]
  refine depBound (le_of_eq ?_) (variableMemNormalizedWeight _)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  change ω l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l) = _
  rw [hl, pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

end WittWeightRules

open WittWeightRules in
/-- 汇集加法、减法、乘法、泰希米勒代表元、常量和变量的分量估计。 -/
theorem wittWeightEstimates : WittWeightRules := by
  intro p _ K _ ι dep m ω _
  exact ⟨fun x y lam mu _ _ hx hy j hj =>
      ⟨wittMulCoeffWeightBound m j hj x y lam mu hx hy, wittAddCoeffWeightBound m j hj x y lam mu hx hy,
        wittSubCoeffWeightBound m j hj x y lam mu hx hy⟩,
    fun c lam _ hc j _ => teichmullerWeightBound m c lam hc j,
    fun c j => constantWittWeightBound c j,
    fun l hl j hj => universalWittCoeffBound m l hl j hj⟩

end Arithmetic.BinaryForms.AlgA
end
end

section -- P.M09025
noncomputable section
namespace Arithmetic.Flat.One
open APF APF.PPM.WCP MvPolynomial modularCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms.AlgA (WittTruncatedMultiplierExists WittWeightRules)

namespace FactorExtraction

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

variable (p K ι m) in
/-- 用一个尺度 λ 同时规定零到 m 层的权界，第 j 层取 λp^j/p^m。 -/
def CoeffSubmodDepCond (ω : ι → ℝ) (lam : ℝ) (x : WittVector p (psIdl K (uniformTruncationLength ι m))) : Prop :=
  ∀ j ≤ m, x.coeff j ∈ smDep p (uniformTruncationLength ι m) K ω (lam * p ^ j / p ^ m)

/-- 放宽单项式的权界得到子模的包含关系。 -/
theorem depBound {ω : ι → ℝ} {γ γ' : ℝ} {Q : psIdl K (uniformTruncationLength ι m)} (h : Q ∈ smDep p (uniformTruncationLength ι m) K ω γ)
    (hγ : γ ≤ γ') : Q ∈ smDep p (uniformTruncationLength ι m) K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans hγ

/-- 逐层放宽尺度得到分量条件的单调性。 -/
theorem CoeffSubmodDepCond.mono {ω : ι → ℝ} {lam mvPolyAux_1020 : ℝ} {x : WittVector p (psIdl K (uniformTruncationLength ι m))}
    (h : CoeffSubmodDepCond p K ι m ω lam x) (hle : lam ≤ mvPolyAux_1020) : CoeffSubmodDepCond p K ι m ω mvPolyAux_1020 x := fun j hj =>
  depBound (h j hj) (by gcongr)

variable {ω : ι → ℝ}

/-- 维特乘积可用两个尺度之和控制。 -/
theorem CoeffSubmodDepCond.mul (hW : WittWeightRules) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (psIdl K (uniformTruncationLength ι m))}
    (hlam : 0 ≤ lam) (hmuImpl : 0 ≤ mu) (hx : CoeffSubmodDepCond p K ι m ω lam x) (hy : CoeffSubmodDepCond p K ι m ω mu y) :
    CoeffSubmodDepCond p K ι m ω (lam + mu) (x * y) := fun j hj =>
  ((hW p K (uniformTruncationLength ι m) m ω hω).1 x y lam mu hlam hmuImpl hx hy j hj).1

/-- 维特和可用两个尺度的最大值控制。 -/
theorem CoeffSubmodDepCond.add (hW : WittWeightRules) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (psIdl K (uniformTruncationLength ι m))}
    (hlam : 0 ≤ lam) (hmuImpl : 0 ≤ mu) (hx : CoeffSubmodDepCond p K ι m ω lam x) (hy : CoeffSubmodDepCond p K ι m ω mu y) :
    CoeffSubmodDepCond p K ι m ω (max lam mu) (x + y) := fun j hj =>
  ((hW p K (uniformTruncationLength ι m) m ω hω).1 x y lam mu hlam hmuImpl hx hy j hj).2.1

/-- 维特差也可用两个尺度的最大值控制。 -/
theorem CoeffSubmodDepCond.midFldGt (hW : WittWeightRules) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (psIdl K (uniformTruncationLength ι m))}
    (hlam : 0 ≤ lam) (hmuImpl : 0 ≤ mu) (hx : CoeffSubmodDepCond p K ι m ω lam x) (hy : CoeffSubmodDepCond p K ι m ω mu y) :
    CoeffSubmodDepCond p K ι m ω (max lam mu) (x - y) := fun j hj =>
  ((hW p K (uniformTruncationLength ι m) m ω hω).1 x y lam mu hlam hmuImpl hx hy j hj).2.2

/-- 常量的每个维特分量均有零权。 -/
theorem CoeffSubmodDepCond.const (hW : WittWeightRules) (hω : ∀ l, 0 ≤ ω l) (c : WittVector p K) :
    CoeffSubmodDepCond p K ι m ω 0 (WittVector.map C c) := fun j _ => by
  simpa using (hW p K (uniformTruncationLength ι m) m ω hω).2.2.1 c j

/-- 通用坐标沿用原变量的基础权。 -/
theorem CoeffSubmodDepCond.aevalId (hW : WittWeightRules) (hω : ∀ l, 0 ≤ ω l) (l : ι) :
    CoeffSubmodDepCond p K ι m ω (ω l) (aevalId p (uniformTruncationLength ι m) K l) :=
  (hW p K (uniformTruncationLength ι m) m ω hω).2.2.2 l rfl

/-- 从零层的权界得到泰希米勒代表元的所有分量界。 -/
theorem CoeffSubmodDepCond.lamVec (hW : WittWeightRules) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hlam : 0 ≤ lam) {c : psIdl K (uniformTruncationLength ι m)}
    (hc : c ∈ smDep p (uniformTruncationLength ι m) K ω (lam / p ^ m)) : CoeffSubmodDepCond p K ι m ω lam (WittVector.teichmuller p c) :=
  (hW p K (uniformTruncationLength ι m) m ω hω).2.1 c lam hlam hc

omit [Fact p.Prime] in
/-- 取 j=0，得到首个系数的权界 λ/p^m。 -/
theorem CoeffSubmodDepCond.hahnEqPS {lam : ℝ} {x : WittVector p (psIdl K (uniformTruncationLength ι m))} (h : CoeffSubmodDepCond p K ι m ω lam x) :
    x.coeff 0 ∈ smDep p (uniformTruncationLength ι m) K ω (lam / p ^ m) := by
  simpa using h 0 (Nat.zero_le m)

/-- 用乘积估计归纳得到 n 次幂对应的尺度 nλ。 -/
theorem CoeffSubmodDepCond.pow (hW : WittWeightRules) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hlam : 0 ≤ lam)
    {x : WittVector p (psIdl K (uniformTruncationLength ι m))} (hx : CoeffSubmodDepCond p K ι m ω lam x) (n : ℕ) :
    CoeffSubmodDepCond p K ι m ω (n * lam) (x ^ n) := by
  induction n with
  | zero =>
    have h1 := CoeffSubmodDepCond.const (ι := ι) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact ih.mul hW hω (by positivity) hlam hx

/-- 有限乘积中各因子共同的尺度乘以因子数，给出总尺度。 -/
theorem CoeffSubmodDepCond.inlMemInr (hW : WittWeightRules) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hlam : 0 ≤ lam) {τ' : Type}
    (s : Finset τ') (f : τ' → WittVector p (psIdl K (uniformTruncationLength ι m))) (hf : ∀ i ∈ s, CoeffSubmodDepCond p K ι m ω lam (f i)) :
    CoeffSubmodDepCond p K ι m ω (s.card * lam) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := CoeffSubmodDepCond.const (ι := ι) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_one_mul, add_comm]
    exact (hf a (Finset.mem_insert_self a s)).mul hW hω hlam (by positivity)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Degrees

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

/-- 选取维特向量 w，使 yw 在截断后等于 y 的零层幂次的泰希米勒代表元。 -/
theorem exWittTruncate [CharP K p] (hInv : WittTruncatedMultiplierExists) (y : WittVector p (psIdl K (uniformTruncationLength ι m))) :
    ∃ w : WittVector p (psIdl K (uniformTruncationLength ι m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      ∀ (ω : ι → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) → CoeffSubmodDepCond p K ι m ω lam y →
        CoeffSubmodDepCond p K ι m ω (m * lam) w := by
  classical
  obtain ⟨w, h1, h2, -⟩ := hInv p K (uniformTruncationLength ι m) m y
  exact ⟨w, h1, fun ω lam hlam hω hy j hj => h2 ω lam hlam hω hy j hj⟩

end Algebra

section inverseAux_5
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

variable (ι m) in
/-- 给出变量 y 的零层指标。 -/
abbrev bottomA (y : ι) : inrE (uniformTruncationLength ι m) := ⟨(y, 0), Nat.succ_pos m⟩

/-- 将变量像的 N 次幂写成具有单一支撑的单项式。 -/
theorem variableImagePowEqMonomial (y : ι) (N : ℕ) :
    grpOver p (uniformTruncationLength ι m) K (X y) ^ N =
      monomial (Finsupp.single (bottomA ι m y) (p ^ m * N)) 1 := by
  have h : grpOver p (uniformTruncationLength ι m) K (X y) = X (bottomA ι m y) ^ p ^ m := by
    simp [grpOver, aevalId, uniformTruncationLength, bottomA]
  rw [h, ← pow_mul, X_pow_eq_monomial]

omit [Fact p.Prime] in
/-- 指数 p^m N 与零层权相乘，得到 Nω(y)。 -/
theorem finsuppEqMul_2 [Fact p.Prime] (y : ι) (N : ℕ) (ω : ι → ℝ) :
    idlEqP p ω (Finsupp.single (bottomA ι m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [idlEqP, Finsupp.weight_single, nsmul_eq_mul]
  simp only [natBd, uniformTruncationLength, bottomA]
  push_cast
  field_simp
  ring

/-- 取 N=1 恢复单个变量像的权界。 -/
theorem variableImageWeightBound (ω : ι → ℝ) (y : ι) : grpOver p (uniformTruncationLength ι m) K (X y) ∈ smDep p (uniformTruncationLength ι m) K ω (ω y) := by
  have h := variableImagePowEqMonomial (p := p) (K := K) (m := m) y 1
  rw [pow_one] at h
  rw [h]
  refine depIffSupp.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsuppEqMul_2]
  simp

/-- 若 Q 是变量像的 N 次幂乘以 R，则从 Q 的界减去 Nω(y) 即得 R 的界。 -/
theorem quotientWeightBound (y : ι) (N : ℕ) {Q R : psIdl K (uniformTruncationLength ι m)} (ω : ι → ℝ) (γ : ℝ)
    (hQ : Q = grpOver p (uniformTruncationLength ι m) K (X y) ^ N * R) (hmem : Q ∈ smDep p (uniformTruncationLength ι m) K ω γ) :
    R ∈ smDep p (uniformTruncationLength ι m) K ω (γ - N * ω y) := by
  rw [smDep, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (bottomA ι m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, variableImagePowEqMonomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have hdegAux : idlEqP p ω (Finsupp.single (bottomA ι m y) (p ^ m * N) + a) ≤ γ := hmem (Finset.mem_coe.mpr hs)
  rw [mLeAdd, finsuppEqMul_2] at hdegAux
  show idlEqP p ω a ≤ γ - N * ω y
  linarith

end inverseAux_5

end FactorExtraction
end Arithmetic.Flat.One
end
end

section -- P.M88851
noncomputable section
namespace Arithmetic.Flat.One
open APF APF.PPM.WCP MvPolynomial modularCard Arithmetic.AllDegreesForm
open APF.ResGeo (PFC)

namespace FactorExtraction

variable {p : ℕ} [Fact p.Prime] {r m : ℕ}

/-- 展开维特向量上的求值同态，得到分解关系 T₂L−T₀^e T₁ 对应的表达式。 -/
theorem evalFactorizationRelation (f : FactorIndex r) :
    Flat.symbol p (m + 1) f.factorizationRelation =
      aevalId p (uniformTruncationLength (CoverVariable r) m) (PFC p) (.inr (f, 2)) *
              (aevalId p (uniformTruncationLength (CoverVariable r) m) (PFC p) (.inl 1) -
                (down f.1 : WittVector p (ExpSr p (m + 1) (CoverVariable r))) * aevalId p (uniformTruncationLength (CoverVariable r) m) (PFC p) (.inl 0)) -
        aevalId p (uniformTruncationLength (CoverVariable r) m) (PFC p) (.inr (f, 0)) ^ f.e * aevalId p (uniformTruncationLength (CoverVariable r) m) (PFC p) (.inr (f, 1)) := by
  rw [Flat.symbol, ← coe_eval₂Hom]
  simp only [FactorIndex.factorizationRelation, linearFormValue, map_sub, map_mul, map_pow, map_intCast, eval₂Hom_X']

/-- 分别代入有限位和无穷位的权，验证 e 倍的第一权加第二权等于第三权加一。 -/
theorem factorizationWeightsAgree (f : FactorIndex r) : f.e * f.heightWeight 0 + f.heightWeight 1 = f.heightWeight 2 + 1 := by
  obtain ⟨j, _ | i⟩ := f
  · show r * 1 + 2 = r + 1 + 1
    omega
  · show (i + 1 : ℕ) * 4 + (8 * (i + 1 : ℕ) + 9) = 12 * (i + 1 : ℕ) + 8 + 1
    omega

/-- 将分解等式乘以 w，利用 T₂w 的截断与泰希米勒代表元相等，改写含 b 的项。 -/
theorem truncateFactorizationProduct (f : FactorIndex r) (w : WittVector p (ExpSr p (m + 1) (CoverVariable r)))
    (hw : WittVector.truncate (m + 1) (aevalId p (uniformTruncationLength (CoverVariable r) m) (PFC p) (.inr (f, 2)) * w) =
      WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((aevalId p (uniformTruncationLength (CoverVariable r) m) (PFC p) (.inr (f, 2))).coeff 0 ^ (m + 1)))) :
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((aevalId p (uniformTruncationLength (CoverVariable r) m) (PFC p) (.inr (f, 2))).coeff 0 ^ (m + 1)) *
          aevalId p (uniformTruncationLength (CoverVariable r) m) (PFC p) (.inl 1)) =
      WittVector.truncate (m + 1)
        (WittVector.map C (down f.1 : WittVector p (PFC p)) *
            (WittVector.teichmuller p ((aevalId p (uniformTruncationLength (CoverVariable r) m) (PFC p) (.inr (f, 2))).coeff 0 ^ (m + 1)) *
              aevalId p (uniformTruncationLength (CoverVariable r) m) (PFC p) (.inl 0)) +
          aevalId p (uniformTruncationLength (CoverVariable r) m) (PFC p) (.inr (f, 0)) ^ f.e *
            (aevalId p (uniformTruncationLength (CoverVariable r) m) (PFC p) (.inr (f, 1)) * w) +
          Flat.symbol p (m + 1) f.factorizationRelation * w) := by
  rw [evalFactorizationRelation, map_intCast]
  simp only [map_add, map_mul, map_sub, map_pow] at hw ⊢
  rw [← hw]
  ring

end FactorExtraction
end Arithmetic.Flat.One
end
end

section -- P.M42694
noncomputable section
namespace Arithmetic.Flat.One
open APF APF.PPM.WCP MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms
open Arithmetic.BinaryForms.AlgA (supportFilter depAux_2)
open APF.ResGeo (PFC)

namespace FactorExtraction

section NumHt

/-- 若扣除损失后仍有正幂次，则自然数减法没有截断，可直接按实数式估计。 -/
theorem subBound_2 {r : ℕ} (f : FactorIndex r) (s l m : ℕ) (hg : 0 < f.extractedPower s l m) :
    (f.extractedPower s l m : ℝ) ≤ (sm26 m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e) - (f.e + m + 1) := by
  unfold FactorIndex.extractedPower at hg ⊢
  have h1 : f.e + m + 1 ≤ sm26 m * ((f.e - 1) * l - s * f.e) := by omega
  have h2 : s * f.e ≤ (f.e - 1) * l := by
    by_contra h
    rw [Nat.sub_eq_zero_of_le (by omega), mul_zero] at h1
    omega
  have he : 1 ≤ f.e := by
    by_contra h
    rw [show f.e = 0 by omega] at h2 h1
    simp at h1
  rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub h2, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub he]
  push_cast
  linarith

/-- 按有限位与无穷位的定义核对指数在一和 r² 之间。 -/
theorem factorizationExponentBounds {r : ℕ} (hr : 1 ≤ r) (f : FactorIndex r) : 1 ≤ f.e ∧ f.e ≤ r ^ 2 := by
  rcases f with ⟨j, _ | i⟩
  · simp only [FactorIndex.e, Option.elim]
    exact ⟨hr, by nlinarith⟩
  · simp only [FactorIndex.e, Option.elim]
    exact ⟨by omega, i.2⟩

end NumHt

section Ring
variable {p : ℕ} [Fact p.Prime] {ι : Type} {m : ℕ}

/-- 把多项式 H 的权界加到关系子模的乘子界上。 -/
theorem mulMemDep_2 {I : Submodule (PFC p) (psIdl (PFC p) (uniformTruncationLength ι m))} {a b : ℝ} {x H : psIdl (PFC p) (uniformTruncationLength ι m)}
    (hx : x ∈ I * smDep p (uniformTruncationLength ι m) (PFC p) 1 a) (hH : H ∈ smDep p (uniformTruncationLength ι m) (PFC p) 1 b) :
    H * x ∈ I * smDep p (uniformTruncationLength ι m) (PFC p) 1 (a + b) := by
  refine Submodule.mul_induction_on hx (fun i hi n hn => ?_) (fun x y hx hy => ?_)
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [add_comm]; exact mulDep hH hn)
  · rw [mul_add]
    exact add_mem hx hy

/-- 变量幂的像等于变量像的相应幂。 -/
theorem variablePowImage (y : ι) (C : ℕ) :
    mvPolySubfield p (m + 1) (X y ^ C : MvPolynomial ι ℤ) = grpOver p (uniformTruncationLength ι m) (PFC p) (X y) ^ C := by
  simp [mvPolySubfield, map_pow]

/-- 将变量像改写成通用维特向量零层系数的 p^m 次幂。 -/
theorem depEq_4 (y : ι) :
    grpOver p (uniformTruncationLength ι m) (PFC p) (X y) = (aevalId p (uniformTruncationLength ι m) (PFC p) y).coeff 0 ^ p ^ m := by
  simp [grpOver, uniformTruncationLength]

end Ring

section Part
variable {p : ℕ} [Fact p.Prime] {r s l m k : ℕ}

/-- 补足 p^mD−N₀ 的幂次后，归一化权恰为 D。 -/
theorem paddedPowerWeight {N₀ D : ℕ} (hN : N₀ ≤ p ^ m * D) :
    ((p ^ m * D - N₀ : ℕ) : ℝ) / p ^ m + (N₀ : ℝ) / p ^ m = D := by
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [Nat.cast_sub hN, ← add_div]
  push_cast
  field_simp
  ring

/-- 用 T₂ 的截断逆清除分母，低权部分提出 T₀ 的指定幂，高权部分由分解关系生成。再扣除所提因子的权，得到商的次数界。 -/
theorem factorHomogeneousComponent (hr : 1 ≤ r) (f : FactorIndex r) (hk : 4 * (r ^ 2 + 2) * submodMaxBeta_4 s l m + 1 ≤ k)
    (P : psIdl (PFC p) (depA 2 (m + 1))) (N₀ : ℕ)
    (hP : P ∈ submodAux_78 p (PFC p) m (fun j => (down j : WittVectorSubfieldCarrier p)) (r ^ 2) l (sm26 m) s)
    (hhom : P.IsWeightedHomogeneous (depAux_2 p (depA 2 (m + 1))) N₀) :
    InfinitePlaceFinitePlaceCond p (m + 1) k FactorIndex.factorizationRelation (heightWeight r) (X (.inr (f, 2)) ^ submodMaxBeta_4 s l m)
      (fun _ : Unit => X (.inr (f, 0)) ^ f.extractedPower s l m) (fun _ => f.extractedPower s l m * f.heightWeight 0) Finset.univ
      (totalDegreeNatDegree s l m + submodMaxBeta_4 s l m * f.heightWeight 2)
      (ev (PFC p) (depA 2 (m + 1)) (fun i => aevalId p (fun _ : CoverVariable r => m + 1) (PFC p) (.inl i)) P) := by
  classical
  haveI : CharP (PFC p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  obtain ⟨he1, torsionPoints_2⟩ := factorizationExponentBounds hr f
  -- 按条件 hP0 是否成立分支。
  by_cases hP0 : P = 0
  · subst hP0
    rw [InfinitePlaceFinitePlaceCond, map_zero, mul_zero]
    exact zero_mem _
  have hPdeg : P ∈ smDep p _ (PFC p) 1 (totalDegreeNatDegree s l m : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * ((sm26 m : ℝ) * ((l : ℝ) + s))) = (totalDegreeNatDegree s l m : ℝ) := by
      unfold totalDegreeNatDegree
      push_cast
      ring
    rwa [he] at h
  have hframe : P ∈ submodAux_85 p (PFC p) m (down f.1 : WittVectorSubfieldCarrier p) f.e
      ((sm26 m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e)) := by
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h f.1 f.e he1 torsionPoints_2
  obtain ⟨hMvPolyEqZero_2, hdAux⟩ := Arithmetic.AllDegreesForm.FpDual.AlgA.PrimeCharPCond_22.homogeneousWeightComparison hhom
  have hN : N₀ ≤ p ^ m * totalDegreeNatDegree s l m := hdAux _ hP0 hPdeg
  have hW := Arithmetic.BinaryForms.AlgA.wittWeightEstimates
  obtain ⟨w, hw1, hw2Aux⟩ := exWittTruncate (K := PFC p) (ι := CoverVariable r) (m := m) Arithmetic.BinaryForms.AlgA.geometricSumWeightAndSupport
    (aevalId p (uniformTruncationLength (CoverVariable r) m) (PFC p) (.inr (f, 2)))
  set c := (aevalId p (uniformTruncationLength (CoverVariable r) m) (PFC p) (.inr (f, 2))).coeff 0 ^ (m + 1) with hCEqAdd
  set θ : WittVector p (PFC p) := (down f.1 : WittVectorSubfieldCarrier p) with hθ
  set L := WittVector.teichmuller p c * aevalId p (uniformTruncationLength (CoverVariable r) m) (PFC p) (.inl 0) with hLdef
  set U := aevalId p (uniformTruncationLength (CoverVariable r) m) (PFC p) (.inr (f, 1)) * w with hUdef
  set x : Pt p (Fin 2) (ExpSr p (m + 1) (CoverVariable r)) :=
    ![L, WittVector.map C θ * L + aevalId p (uniformTruncationLength (CoverVariable r) m) (PFC p) (.inr (f, 0)) ^ f.e * U] with hxdef
  set e : Pt p (Fin 2) (ExpSr p (m + 1) (CoverVariable r)) := ![0, Flat.symbol p (m + 1) f.factorizationRelation * w] with hedef
  have evalEqNatDegree : c ^ N₀ * ev (PFC p) (depA 2 (m + 1)) (fun i => aevalId p (fun _ : CoverVariable r => m + 1) (PFC p) (.inl i)) P =
      ev (PFC p) (depA 2 (m + 1)) (x + e) P := by
    rw [← Arithmetic.BinaryForms.AlgA.wittHomogeneousScaling p (PFC p) (depA 2 (m + 1)) _
      (fun i => aevalId p (fun _ : CoverVariable r => m + 1) (PFC p) (.inl i)) c N₀ P hhom]
    refine congrArg (fun g => g P) (evalId5L (K := PFC p) (dep := depA 2 (m + 1))
      (z := fun i => WittVector.teichmuller p c * aevalId p (fun _ : CoverVariable r => m + 1) (PFC p) (.inl i))
      (z' := x + e) ?_)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, L, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := truncateFactorizationProduct (p := p) (m := m) f w hw1
      simp only [x, e, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show depA 2 (m + 1) 1 = m + 1 from rfl]
      refine hs.trans (congrArg (WittVector.truncate (m + 1)) ?_)
      simp only [L, U, θ]
      ring
  have hpowA : mvPolySubfield p (m + 1) (X (.inr (f, 2)) ^ submodMaxBeta_4 s l m : MvPolynomial (CoverVariable r) ℤ) =
      c ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * c ^ N₀ := by
    rw [variablePowImage, depEq_4, ← pow_add, Nat.sub_add_cancel hN, hCEqAdd, ← pow_mul, ← pow_mul]
    congr 1
    unfold submodMaxBeta_4
    ring
  have hptAux : ∀ (ω : CoverVariable r → ℝ), (∀ l, 0 ≤ ω l) → ∀ Λ : ℝ,
      (m + 1) * ω (.inr (f, 2)) + ω (.inl 0) ≤ Λ →
      f.e * ω (.inr (f, 0)) + ω (.inr (f, 1)) + m * ω (.inr (f, 2)) ≤ Λ →
      ω (.inr (f, 2)) + max (ω (.inl 1)) (ω (.inl 0)) + m * ω (.inr (f, 2)) ≤ Λ →
      c ∈ smDep p (uniformTruncationLength (CoverVariable r) m) (PFC p) ω ((m + 1) * ω (.inr (f, 2)) / p ^ m) ∧
      CoeffSubmodDepCond p (PFC p) (CoverVariable r) m ω Λ L ∧ CoeffSubmodDepCond p (PFC p) (CoverVariable r) m ω Λ (x 1) ∧
      CoeffSubmodDepCond p (PFC p) (CoverVariable r) m ω Λ (e 1) := by
    intro ω hω Λ hL hY hZImpl
    have hn := CoeffSubmodDepCond.aevalId (p := p) (K := PFC p) (m := m) hW hω (.inr (f, 2))
    have hPart := hw2Aux ω _ (hω _) hω hn
    have hc : c ∈ smDep p (uniformTruncationLength (CoverVariable r) m) (PFC p) ω ((m + 1) * ω (.inr (f, 2)) / p ^ m) := by
      have := powDep hn.hahnEqPS (m + 1)
      rw [mul_div_assoc]
      push_cast at this
      exact this
    have h0 := hω (.inr (f, 2))
    have hm0 : 0 ≤ (m : ℝ) * ω (.inr (f, 2)) := mul_nonneg (Nat.cast_nonneg _) h0
    have hc1 : 0 ≤ ((m : ℝ) + 1) * ω (.inr (f, 2)) := by positivity
    have hLc := (CoeffSubmodDepCond.lamVec hW hω hc1 hc).mul hW hω hc1 (hω _) (CoeffSubmodDepCond.aevalId hW hω (.inl 0))
    have hSubLeMul := (CoeffSubmodDepCond.aevalId (p := p) (K := PFC p) (m := m) hW hω (.inr (f, 0))).pow hW hω (hω _) f.e
    have hUc := (CoeffSubmodDepCond.aevalId (p := p) (K := PFC p) (m := m) hW hω (.inr (f, 1))).mul hW hω (hω _) hm0 hPart
    have hIdealEq_6 : 0 ≤ (f.e : ℝ) * ω (.inr (f, 0)) := mul_nonneg (Nat.cast_nonneg _) (hω _)
    have hY' := hSubLeMul.mul hW hω hIdealEq_6 (add_nonneg (hω _) hm0) hUc
    have hIsIntegralEq_4 := (CoeffSubmodDepCond.const (ι := CoverVariable r) (m := m) hW hω θ).mul hW hω le_rfl (add_nonneg hc1 (hω _)) hLc
    have hx1 := hIsIntegralEq_4.add hW hω (add_nonneg le_rfl (add_nonneg hc1 (hω _))) (add_nonneg hIdealEq_6 (add_nonneg (hω _) hm0)) hY'
    have resAux_20 := (CoeffSubmodDepCond.const (ι := CoverVariable r) (m := m) hW hω θ).mul hW hω le_rfl (hω _)
      (CoeffSubmodDepCond.aevalId hW hω (.inl 0))
    have hlinAux := (CoeffSubmodDepCond.aevalId (p := p) (K := PFC p) (m := m) hW hω (.inl 1)).midFldGt hW hω (hω _) (add_nonneg le_rfl (hω _)) resAux_20
    have hnl := hn.mul hW hω (hω _) (le_max_of_le_left (hω _)) hlinAux
    have hYE := hSubLeMul.mul hW hω hIdealEq_6 (hω _) (CoeffSubmodDepCond.aevalId hW hω (.inr (f, 1)))
    have hZ' := (hnl.midFldGt hW hω (add_nonneg (hω _) (le_max_of_le_left (hω _))) (add_nonneg hIdealEq_6 (hω _)) hYE).mul hW hω
      (le_max_of_le_right (add_nonneg hIdealEq_6 (hω _))) hm0 hPart
    simp only [zero_add] at hx1 hZ'
    refine ⟨hc, hLc.mono (by linarith), hx1.mono (max_le (by linarith) (by linarith)), ?_⟩
    have hZImpl_2 : CoeffSubmodDepCond p (PFC p) (CoverVariable r) m ω Λ (Flat.symbol p (m + 1) f.factorizationRelation * w) := by
      rw [evalFactorizationRelation, ← map_intCast (WittVector.map (p := p) (C : PFC p →+* ExpSr p (m + 1) (CoverVariable r))) (down f.1)]
      refine hZ'.mono ?_
      have h1 : max (ω (.inr (f, 2)) + max (ω (.inl 1)) (ω (.inl 0)))
          ((f.e : ℝ) * ω (.inr (f, 0)) + ω (.inr (f, 1))) ≤ Λ - m * ω (.inr (f, 2)) :=
        max_le (by linarith) (by linarith)
      linarith
    exact hZImpl_2
  have hX := paddedPowerWeight (p := p) (m := m) hN
  have hSquareNonneg : 0 ≤ ((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) / p ^ m := by positivity
  have hY0Aux : 0 ≤ (N₀ : ℝ) / p ^ m := by positivity
  have hA1 : f.e + 2 * m + 2 ≤ 4 * (r ^ 2 + 2) * (m + 1) := by nlinarith [torsionPoints_2]
  have hk1Aux : ((f.e + 2 * m + 2 : ℕ) : ℝ) * totalDegreeNatDegree s l m ≤ k := by
    have h := Nat.mul_le_mul_right (totalDegreeNatDegree s l m) hA1
    have h' : 4 * (r ^ 2 + 2) * (m + 1) * totalDegreeNatDegree s l m = 4 * (r ^ 2 + 2) * submodMaxBeta_4 s l m := by
      unfold submodMaxBeta_4
      ring
    exact_mod_cast (show (f.e + 2 * m + 2) * totalDegreeNatDegree s l m ≤ k by omega)
  push_cast at hk1Aux
  have hD0 : (0 : ℝ) ≤ totalDegreeNatDegree s l m := Nat.cast_nonneg _
  have honeA : ∀ l : CoverVariable r, (0 : ℝ) ≤ (1 : CoverVariable r → ℝ) l := fun _ => zero_le_one
  obtain ⟨hc1, hL1Aux, hPowEqLeTrans_31, hZ1⟩ := hptAux 1 honeA (f.e + m + 2)
    (by simp only [Pi.one_apply, mul_one]; linarith) (by simp only [Pi.one_apply, mul_one]; linarith)
    (by simp only [Pi.one_apply, mul_one, max_self]; linarith)
  have hrel : (f.e : ℝ) * f.heightWeight 0 + f.heightWeight 1 = f.heightWeight 2 + 1 := by exact_mod_cast factorizationWeightsAgree f
  have hwt : ∀ l : CoverVariable r, (0 : ℝ) ≤ (heightWeight r l : ℝ) := fun _ => Nat.cast_nonneg _
  obtain ⟨algebraMapAux_149, primeFactorsAux_7, hHouse_8, hPointEq⟩ := hptAux (fun l => (heightWeight r l : ℝ)) hwt ((m + 1) * f.heightWeight 2 + 1)
    (by simp only [heightWeight, Sum.elim_inl, Sum.elim_inr]; push_cast; linarith)
    (by simp only [heightWeight, Sum.elim_inl, Sum.elim_inr]; linarith)
    (by simp only [heightWeight, Sum.elim_inl, Sum.elim_inr, max_self]; push_cast; linarith)
  have hDegreeEqWithBot : ∀ (ω : CoverVariable r → ℝ), (∀ l, 0 ≤ ω l) → ∀ Λ : ℝ, 0 ≤ Λ →
      c ∈ smDep p (uniformTruncationLength (CoverVariable r) m) (PFC p) ω ((m + 1) * ω (.inr (f, 2)) / p ^ m) →
      CoeffSubmodDepCond p (PFC p) (CoverVariable r) m ω Λ L → CoeffSubmodDepCond p (PFC p) (CoverVariable r) m ω Λ (x 1) →
      CoeffSubmodDepCond p (PFC p) (CoverVariable r) m ω Λ (e 1) →
      c ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * supportFilter p (PFC p) m P x e ∈ smDep p (uniformTruncationLength (CoverVariable r) m) (PFC p) ω
        ((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) * ((m + 1) * ω (.inr (f, 2)) / p ^ m) + Λ * ((N₀ : ℝ) / p ^ m)) := by
    intro ω hω Λ hΛ hc hL hx1 he1
    have hlowAux := Arithmetic.BinaryForms.AlgA.lowWeightExpansionBound p (PFC p) (uniformTruncationLength (CoverVariable r) m) m ω P x e Λ _ hΛ hω ?_ hMvPolyEqZero_2
    · exact mulDep (powDep hc _) hlowAux
    · intro i j hj
      fin_cases i
      · refine ⟨hL j hj, ?_⟩
        show (e 0).coeff j ∈ _
        rw [show e 0 = 0 from rfl, WittVector.zero_coeff]
        exact zero_mem _
      · exact ⟨hx1 j hj, he1 j hj⟩
  obtain ⟨R, hR⟩ : ∃ R, supportFilter p (PFC p) m P x e =
      grpOver p (uniformTruncationLength (CoverVariable r) m) (PFC p) (X (.inr (f, 0))) ^ f.extractedPower s l m * R := by
    by_cases hg : 0 < f.extractedPower s l m
    · have h := zeroLayerPowDvdLowWeightPart (K := PFC p) (ι := CoverVariable r) (m := m) θ f.e
        ((sm26 m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e)) P (.inr (f, 0)) L U e (f.extractedPower s l m) hframe
        (subBound_2 f s l m hg)
      rw [hxdef]
      exact h
    · exact ⟨supportFilter p (PFC p) m P x e, by rw [show f.extractedPower s l m = 0 by omega, pow_zero, one_mul]⟩
  have hQeq : c ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * supportFilter p (PFC p) m P x e =
      grpOver p (uniformTruncationLength (CoverVariable r) m) (PFC p) (X (.inr (f, 0))) ^ f.extractedPower s l m *
        (c ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * R) := by
    rw [hR]
    ring
  have hR1 : c ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * R ∈ smDep p (uniformTruncationLength (CoverVariable r) m) (PFC p) 1 (k : ℝ) := by
    have hq0Aux := hDegreeEqWithBot 1 honeA ((f.e : ℝ) + m + 2) (by positivity) hc1
    have hq1Aux := hq0Aux hL1Aux
    have hq2Aux := hq1Aux hPowEqLeTrans_31
    have hq3 := hq2Aux hZ1
    have h := quotientWeightBound (K := PFC p) (ι := CoverVariable r) (m := m) (.inr (f, 0)) (f.extractedPower s l m) 1 _ hQeq hq3
    refine depBound h ?_
    simp only [Pi.one_apply, mul_one]
    have hg0 : (0 : ℝ) ≤ f.extractedPower s l m := Nat.cast_nonneg _
    have hsplit : ((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) * ((m + 1) / p ^ m) =
        (m + 1) * (((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) / p ^ m) := by ring
    rw [hsplit]
    have key : ((m : ℝ) + 1) * (((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) / p ^ m) +
        ((f.e : ℝ) + m + 2) * ((N₀ : ℝ) / p ^ m) ≤ k := by
      have h1 : ((m : ℝ) + 1) * (((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) / p ^ m) +
          ((f.e : ℝ) + m + 2) * ((N₀ : ℝ) / p ^ m) ≤ ((f.e : ℝ) + 2 * m + 2) *
            ((((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) / p ^ m) + (N₀ : ℝ) / p ^ m) := by
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (f.e : ℝ) + m + 1) hSquareNonneg,
          mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hY0Aux]
      rw [hX] at h1
      linarith
    linarith
  have hIsGtOne : c ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * R ∈ smDep p (uniformTruncationLength (CoverVariable r) m) (PFC p)
      (fun l => (heightWeight r l : ℝ)) (((totalDegreeNatDegree s l m + submodMaxBeta_4 s l m * f.heightWeight 2 : ℕ) : ℝ) -
        ((f.extractedPower s l m * f.heightWeight 0 : ℕ) : ℝ)) := by
    have h := quotientWeightBound (K := PFC p) (ι := CoverVariable r) (m := m) (.inr (f, 0)) (f.extractedPower s l m) (fun l => (heightWeight r l : ℝ)) _ hQeq
      (hDegreeEqWithBot _ hwt (((m : ℝ) + 1) * f.heightWeight 2 + 1) (by positivity) algebraMapAux_149 primeFactorsAux_7 hHouse_8 hPointEq)
    refine depBound h ?_
    simp only [heightWeight, Sum.elim_inr]
    have hsplit : ((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) * ((m + 1) * (f.heightWeight 2 : ℝ) / p ^ m) =
        (m + 1) * f.heightWeight 2 * (((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) / p ^ m) := by ring
    rw [hsplit]
    unfold submodMaxBeta_4
    push_cast
    have hw2Impl_2 : (0 : ℝ) ≤ f.heightWeight 2 := Nat.cast_nonneg _
    have key : ((m : ℝ) + 1) * f.heightWeight 2 * (((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) / p ^ m) +
        (((m : ℝ) + 1) * f.heightWeight 2 + 1) * ((N₀ : ℝ) / p ^ m) ≤
          totalDegreeNatDegree s l m + (m + 1) * totalDegreeNatDegree s l m * f.heightWeight 2 := by
      have h1 : ((m : ℝ) + 1) * f.heightWeight 2 * (((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) / p ^ m) +
          (((m : ℝ) + 1) * f.heightWeight 2 + 1) * ((N₀ : ℝ) / p ^ m) =
            ((m : ℝ) + 1) * f.heightWeight 2 * ((((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) / p ^ m) +
              (N₀ : ℝ) / p ^ m) + (N₀ : ℝ) / p ^ m := by ring
      rw [h1, hX]
      nlinarith
    linarith
  have hValueEqZero_19 : ((N₀ : ℝ) / p ^ m) ≤ k := by
    have h1 : (totalDegreeNatDegree s l m : ℝ) ≤ ((f.e : ℝ) + 2 * m + 2) * totalDegreeNatDegree s l m := by nlinarith
    linarith
  have hw1Impl : ∀ j ≤ m, w.coeff j ∈ smDep p (uniformTruncationLength (CoverVariable r) m) (PFC p) 1 ((m : ℝ) * p ^ j / p ^ m) := by
    have h := hw2Aux 1 1 zero_le_one honeA
      (by simpa using CoeffSubmodDepCond.aevalId (p := p) (K := PFC p) (m := m) hW honeA (.inr (f, 2)))
    intro j hj
    simpa using h j hj
  have hCoeffBound_3 : ∀ i, ∀ j ≤ m, (x i).coeff j ∈
      smDep p (uniformTruncationLength (CoverVariable r) m) (PFC p) 1 (((f.e : ℝ) + m + 2) * p ^ j / p ^ m) := by
    intro i
    fin_cases i
    · exact hL1Aux
    · exact hPowEqLeTrans_31
  have hH := shiftRemainderMemProduct (p := p) (ι := CoverVariable r) (κ := FactorIndex r) (m := m) (k := k) FactorIndex.factorizationRelation f P x w
    ((N₀ : ℝ) / p ^ m) ((f.e : ℝ) + m + 2) (m : ℝ) hMvPolyEqZero_2 hValueEqZero_19 (by positivity) (by positivity) hCoeffBound_3 hw1Impl
  have hPart_4 : c ^ (p ^ m * totalDegreeNatDegree s l m - N₀) *
      (ev (PFC p) (depA 2 (m + 1)) (x + e) P - supportFilter p (PFC p) m P x e) ∈
        submodAux_57 p (m + 1) k FactorIndex.factorizationRelation := by
    have h := mulMemDep_2 hH (powDep hc1 (p ^ m * totalDegreeNatDegree s l m - N₀))
    refine IsConcreteLE.le_iff.1 (mul_le_mul' le_rfl fun z hz => depBound hz ?_) h
    simp only [Pi.one_apply, mul_one]
    have hsplit : ((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) * ((m + 1) / p ^ m) =
        (m + 1) * (((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) / p ^ m) := by ring
    rw [hsplit]
    have h1 : (((f.e : ℝ) + m + 2) + m) * ((N₀ : ℝ) / p ^ m) +
        ((m : ℝ) + 1) * (((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) / p ^ m) ≤ ((f.e : ℝ) + 2 * m + 2) *
          ((((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) / p ^ m) + (N₀ : ℝ) / p ^ m) := by
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (f.e : ℝ) + m + 1) hSquareNonneg]
    rw [hX] at h1
    linarith
  unfold InfinitePlaceFinitePlaceCond
  rw [hpowA, mul_assoc, evalEqNatDegree]
  have hsplit2 : c ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * ev (PFC p) (depA 2 (m + 1)) (x + e) P =
      c ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * (ev (PFC p) (depA 2 (m + 1)) (x + e) P - supportFilter p (PFC p) m P x e) +
        grpOver p (uniformTruncationLength (CoverVariable r) m) (PFC p) (X (.inr (f, 0))) ^ f.extractedPower s l m *
          (c ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * R) := by
    rw [← hQeq]
    ring
  rw [hsplit2]
  refine add_mem ?_ ?_
  · exact Submodule.mem_sup_right hPart_4
  · refine Submodule.mem_sup_left ?_
    have hspanA : grpOver p (uniformTruncationLength (CoverVariable r) m) (PFC p) (X (.inr (f, 0))) ^ f.extractedPower s l m ∈
        Submodule.span (PFC p) {mvPolySubfield p (m + 1) (X (.inr (f, 0)) ^ f.extractedPower s l m : MvPolynomial (CoverVariable r) ℤ)} := by
      rw [variablePowImage]
      exact Submodule.mem_span_singleton_self _
    have hmem := Submodule.mul_mem_mul hspanA (Submodule.mem_inf.2 ⟨hR1, hIsGtOne⟩)
    exact Submodule.mem_iSup_of_mem () (Submodule.mem_iSup_of_mem (Finset.mem_univ ()) hmem)

end Part

end FactorExtraction

end Arithmetic.Flat.One
end
end

section -- P.M51963
noncomputable section
namespace Arithmetic.Flat.One
open APF APF.PPM.WCP MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms
open Arithmetic.BinaryForms.AlgA (depAux_2)
open APF.ResGeo (PFC)

open FactorExtraction in
/-- 在支撑中出现的有限多个权上求和，恢复原多项式。对每个分量单独应用分解引理，再由子模对加法封闭得到结论。 -/
theorem factorByWeightDecomposition : FactorExtraction := by
  intro p _ r s l m k f P hr hk hP
  have hsum : ∑ N ∈ P.support.image (Finsupp.weight (depAux_2 p (depA 2 (m + 1)))),
      weightedHomogeneousComponent (depAux_2 p (depA 2 (m + 1))) N P = P := by
    conv_rhs => rw [← finsum_weightedHomogeneousComponent (depAux_2 p (depA 2 (m + 1))) P]
    refine (finsum_eq_sum_of_support_subset _ fun N hN => ?_).symm
    by_contra hNS
    exact hN (weightedHomogeneousComponent_eq_zero_of_notMem _ P N hNS)
  rw [← hsum, InfinitePlaceFinitePlaceCond, map_sum, Finset.mul_sum]
  exact Submodule.sum_mem _ fun N _ => factorHomogeneousComponent hr f hk _ N (AlgA.supportNonemptyWeightedHomog _ _ _ _ _ _ _ _ _ _ N hP)
    (weightedHomogeneousComponent_isWeightedHomogeneous N P)

end Arithmetic.Flat.One
end
end
