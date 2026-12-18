import Conjectures.Goldbach.AlreadFieldsGeneral.CharPElimination
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives2
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry2
import Conjectures.Goldbach.AlreadFieldsGeneral.WittAuxiliaryPolynomials4

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M38878 -/
/- 研究数域上的高度与对数根基之间的关系。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]
/-- 定义inlInr_3的取值规则。 -/
def inlInr_3 (n k : ℕ) (τ : ι → ℝ) : ArithCarrier ι φ s → ℝ
  | Sum.inl l => zilberHeights n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0
/-- 取tendstoAtTop为⟨(evalIff5, 0), hn⟩。 -/
def tendstoAtTop (n : ℕ) (hn : 0 < n) : inrE (fun _ : ArithCarrier ι φ s => n) := ⟨(evalIff5, 0), hn⟩
/-- 定义inlInr_14的取值规则。 -/
def inlInr_14 (n k : ℕ) (τ : ι → ℝ) : ArithCarrier ι φ s → ℕ
  | Sum.inl l => zilberHeights n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0
/-- 逐点定义dep3。 -/
def dep3 (n k : ℕ) (τ : ι → ℝ) (a : ProjH (fun _ : ArithCarrier ι φ s => n)) : ℕ :=
  Finsupp.weight (fun v : inrE (fun _ : ArithCarrier ι φ s => n) => inlInr_14 n k τ v.1.1 * p ^ v.1.2) a
/-- 以求和定义BinFm。 -/
def BinFm (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ) (F : psIdl K (fun _ : ArithCarrier ι φ s => n)) :
    psIdl K (fun _ : ArithCarrier ι φ s => n) :=
  ∑ a ∈ F.support, monomial (a + Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ a)) (F.coeff a)
/-- 用幂运算定义supportMonomial_2。 -/
def supportMonomial_2 (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (F : psIdl K (fun _ : ArithCarrier ι φ s => n)) :
    psIdl K (fun _ : ArithCarrier ι φ s => n) :=
  BinFm p K n k hn τ (p ^ (n - 1) * E) F
/-- 按条件分段定义wittVector_26。 -/
def wittVector_26 (n : ℕ) : WittVector p (psIdl K (fun _ : ArithCarrier ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(evalIff5, j), h.2⟩ else 0
/-- 以求和定义wittVector_5。 -/
def wittVector_5 (n kkA : ℕ) : WittVector p (psIdl K (fun _ : ArithCarrier ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((kkA + i - 1).choose i : ℤ) : ℤ) : WittVector p _) * wittVector_26
      (ι := ι) (φ := φ) (s := s) p K n ^ i
/-- 逐点定义aevalEqInl_3。 -/
def aevalEqInl_3 (n k : ℕ) (τ : ι → ℝ) : psIdl K (fun _ : ι => n) →ₐ[K] psIdl K (fun _ : ArithCarrier ι φ s => n) :=
  ev K (fun _ : ι => n) (fun l => aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l) * wittVector_5 p K n
      (zilberHeights n k τ l))
/-- 由mvPolySupport构造arithAux_15。 -/
def arithAux_15 (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(mvPolySupport n k : ℝ) * γ j⌉₊ + n * k
/-- 逐点定义subfieldAux_33。 -/
def subfieldAux_33 (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) : ℕ → φ → psIdl (ResGeo.PFC p) fun _ :
    ι => n :=
  fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f
/-- 逐点定义subfieldAux_16。 -/
def subfieldAux_16 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    Pt p (ArithCarrier_3 κ φ s) (psIdl (ResGeo.PFC p) fun _ : ArithCarrier ι φ s => n) :=
  fun i => aeval (aevalId p (fun _ : ArithCarrier ι φ s => n) (ResGeo.PFC p)) (mvPolyAux_53 n k τ ρ u i)
/-- 逐点定义subfieldAux_30。 -/
def subfieldAux_30 (n : ℕ) (g : ℕ → φ → ℕ) : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ArithCarrier ι φ s => n :=
  fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (X (inrAevalIff s j f))) ^ g j f
end
end Arithmetic.E.IsPoslyHomog
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
/-- 由restrictSupport构造submAux_141。 -/
def submAux_141 (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (psIdl K (fun _ : ArithCarrier ι φ s => n)) :=
  restrictSupport K {a | dep3 p n k τ a ≤ N}
/-- 由restrictSupport构造submAux_111。 -/
def submAux_111 (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (psIdl K (fun _ : ArithCarrier ι φ s => n)) :=
  restrictSupport K {a | dep3 p n k τ a = N}
open Classical in
/-- 按条件分段定义pNeTotalDegree。 -/
def pNeTotalDegree (n : ℕ) (hn : 0 < n) : psIdl K (fun _ : ArithCarrier ι φ s => n) →ₐ[K] psIdl K (fun _ : ArithCarrier ι φ s => n) :=
  aeval fun v => if v = tendstoAtTop n hn then 1 else X v
/-- 定义algebraicIndependent_2的取值规则。 -/
def algebraicIndependent_2 : ArithCarrier ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0
/-- 用幂运算定义inrInl_9。 -/
def inrInl_9 (n : ℕ) (hn : 0 < n) : psIdl K (fun _ : ArithCarrier ι φ s => n) := X (tendstoAtTop n hn) ^ p ^ (n - 1)
/-- 定义inrInl_8的取值规则。 -/
def inrInl_8 (n : ℕ) : Pt p (ArithCarrier ι φ s) (psIdl K (fun _ : ArithCarrier ι φ s => n))
  | Sum.inr (Sum.inl u) => 1 + wittVector_26 p K n
  | l => aevalId p (fun _ : ArithCarrier ι φ s => n) K l
end
/-- 取arithAux_29为3 * mvPolySupport n k * k ^ 3。 -/
def arithAux_29 (n k : ℕ) : ℕ := 3 * mvPolySupport n k * k ^ 3
/-- 要求submAux_141等条件同时成立。 -/
def PrimeSubmCond : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
    (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (N N' : ℕ) (F G : psIdl K (fun _ : ArithCarrier ι φ s => n)),
  (F ∈ submAux_141 p K n k τ N → G ∈ submAux_141 p K n k τ N' → BinFm p K n k hn τ (N + N') (F * G) =
      BinFm p K n k hn τ N F * BinFm p K n k hn τ N' G) ∧
  BinFm (ι := ι) (φ := φ) (s := s) p K n k hn τ N' 1 = X (tendstoAtTop n hn) ^ N' ∧
  BinFm p K n k hn τ N (F + G) = BinFm p K n k hn τ N F + BinFm p K n k hn τ N G ∧
  (∀ c : K, BinFm p K n k hn τ N (c • F) = c • BinFm p K n k hn τ N F) ∧
  (F ∈ submAux_141 p K n k τ N → BinFm p K n k hn τ N F ∈ submAux_111 p K n k τ N) ∧
  (∀ d : ℝ, F ∈ smDep p _ K 1 d → BinFm p K n k hn τ N F ∈ smDep p _ K 1 (d + N / (p : ℝ) ^ (n - 1))) ∧
  (∀ d : ℝ, F ∈ smDep p _ K (algebraicIndependent_2 (ι := ι) (φ := φ) (s := s)) d →
      BinFm p K n k hn τ N F ∈ smDep p _ K algebraicIndependent_2 d) ∧
  (∀ E : ℕ, F ∈ smDep p _ K (inlInr_3 n k τ) E ↔ F ∈ submAux_141 p K n k τ (p ^ (n - 1) * E)) ∧
  (G ∈ submAux_111 p K n k τ N → BinFm p K n k hn τ N (pNeTotalDegree K n hn G) = G)
/-- 要求属于restrictSupport。 -/
def PrimeRestrictSupportCond : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
    (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (P : psIdl K (fun _ : ι => n)),
  aevalEqInl_3 (s := s) (φ := φ) p K n k τ P ∈ restrictSupport K {a | a (tendstoAtTop n hn) = 0} ∧
  aevalEqInl_3 (s := s) (φ := φ) p K n k τ P ∈ smDep p _ K algebraicIndependent_2 0 ∧
  (∀ d e : ℝ, P ∈ smDep p _ K 1 d → P ∈ smDep p _ K (fun l => (zilberHeights n k τ l : ℝ)) e →
    aevalEqInl_3 (s := s) (φ := φ) p K n k τ P ∈ smDep p _ K (inlInr_3 n k τ) (e + (n - 1) * d) ∧
    aevalEqInl_3 (s := s) (φ := φ) p K n k τ P ∈ smDep p _ K 1 (n * d)) ∧
  ∀ U : MvPolynomial ι ℤ, aevalEqInl_3 (s := s) (φ := φ) p K n k τ
      (grpOver p _ K (MvPolynomial.map (Int.castRingHom K) U)) =
    grpOver p _ K (MvPolynomial.map (Int.castRingHom K) (rename (Sum.inl : ι → ArithCarrier ι φ s) U))
/-- 要求属于submAux_141。 -/
def PrimeWittVectorCond_5 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ) (p : ℕ)
    [Fact p.Prime]
  (K : Type) [Field K] (kkA : ℕ), ∀ j < n,
  (wittVector_5 (ι := ι) (φ := φ) (s := s) p K n kkA).coeff j ∈ submAux_141 p K n k τ ((n - 1) * p ^ j) ⊓
    restrictSupport K {a : ProjH (fun _ : ArithCarrier ι φ s => n) | ∀ v, a v ≠ 0 → v.1.1 = evalIff5 ∧ 0 < v.1.2}
/-- 要求Finset.range等条件同时成立。 -/
def PrimeWittVectorCond_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : ℕ), ∀ a ∈ (WittVector.wittMul p j).support,
    ∀ b : Fin 2,
  (∑ i ∈ Finset.range (j + 1), a (b, i) * p ^ i = p ^ j) ∧ ∀ i, j < i → a (b, i) = 0
/-- 要求属于smDep。 -/
def NumberFieldGermCond : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (p : ℕ)
      [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, ∀ f, (u j f).totalDegree ≤ k → g j f ≤ k → ∀ A ∈ smDep p _ (ResGeo.PFC p) 1 k,
    aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ (subfieldAux_33 p n u g j f * A) ∈
      smDep p _ (ResGeo.PFC p) (inlInr_3 n k τ) (arithAux_29 n k) ∧
    supportMonomial_2 p (ResGeo.PFC p) n k hn τ (arithAux_29 n k)
        (aevalEqInl_3 (s := s) p (ResGeo.PFC p) n k τ (subfieldAux_33 p n u g j f * A)) ∈
      (Submodule.span _ {subfieldAux_30 (s := s) p n g j f} ⊔ sm15 p (ResGeo.PFC p) n (trEqMul k)
          (subfieldAux_16 (s := s) p n k τ ρ u)) *
        smDep p _ (ResGeo.PFC p) 1 (2 * (arithAux_29 n k : ℝ))
/-- 要求所需的α存在。 -/
def MvPolyPrimeCond_4 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (hn : 0 < n)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
  (j : Fin s) (f : φ)
  (a G : ℕ), ∃ α β γ : psIdl (ResGeo.PFC p) (fun _ : ArithCarrier ι φ s => n),
    α ∈ smDep p _ _ 1 (2 * (a + G)) ∧ β ∈ smDep p _ _ 1 (2 * (a + G)) ∧ γ ∈ smDep p _ _ 1 (2 * (a + G)) ∧
    1 = inrInl_9 p _ n hn ^ a * α + grpOver p _ _ (X (inrAux j f 0)) ^ G * β +
      ((subfieldAux_16 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) * γ
/-- 要求系数恒等式。 -/
def MvPolyPrimeCond_5 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
    0 < n → 1 ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (i : ArithCarrier_3 κ φ s),
  ((subfieldAux_16 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      grpOver p _ (ResGeo.PFC p) (MvPolynomial.map (Int.castRingHom _) (mvPolyAux_53 n k τ ρ u i)) ∧
    ((subfieldAux_16 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈ sm15 p (ResGeo.PFC p) n (trEqMul k)
        (subfieldAux_16 (s := s) p n k τ ρ u)
/-- 要求NumberFieldGermCond。 -/
def LangCond_2 : Prop := PrimeSubmCond → PrimeRestrictSupportCond → MvPolyPrimeCond_5 → NumberFieldGermCond
end Arithmetic.E.IsPoslyHomog
end
end
noncomputable section
namespace Arithmetic.E.IsPoslyHomog
section surjectiveEqCoeff
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
/-- 验证系数恒等式。 -/
theorem wittVectorEqZero_2 (x : WittVector p R) :
    ∀ {i j : ℕ}, j < i → ((⇑(WittVector.verschiebung (p := p) (R := R)))^[i] x).coeff j = 0
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | i + 1, 0, _ => by
      rw [Function.iterate_succ_apply']
      exact WittVector.verschiebung_coeff_zero _
  | i + 1, j + 1, h => by
      rw [Function.iterate_succ_apply', WittVector.verschiebung_coeff_succ]
      exact wittVectorEqZero_2 x (by omega)
/-- 改写后证明所需的y存在。 -/
theorem wittVectorEq_69 [CharP R p] (x : WittVector p R) :
    ∀ m : ℕ, ∃ y : WittVector p R,
      WittVector.verschiebung x ^ m = (⇑(WittVector.verschiebung (p := p) (R := R)))^[m] y
  | 0 => ⟨1, by simp⟩
  | m + 1 => by
      obtain ⟨y, hy⟩ := wittVectorEq_69 x m
      refine ⟨WittVector.frobenius y * (⇑(WittVector.frobenius (p := p) (R := R)))^[m] x, ?_⟩
      have h := WittVector.iterate_verschiebung_mul y x m 1
      simp only [Function.iterate_one] at h
      rw [pow_succ, hy, h]
/-- 用外延性验证幂为零。 -/
theorem wittVectorEqZero_3 [CharP R p] (n : ℕ) (x : WittVector p R) :
    WittVector.truncate n (WittVector.verschiebung x ^ n) = 0 := by
  obtain ⟨y, hy⟩ := wittVectorEq_69 x n
  refine TruncatedWittVector.ext fun i => ?_
  rw [hy, WittVector.coeff_truncate, wittVectorEqZero_2 y i.2]
  simp
end surjectiveEqCoeff
section binomial
variable {A : Type*} [CommRing A]
/-- 用归纳法证明属于Finset.range。 -/
theorem rangeEqOne {m : A} {n : ℕ} (hm : m ^ n = 0) (k : ℕ) :
    (1 + m) ^ k * ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((k + i - 1).choose i : ℤ) : ℤ) : A) *
        m ^ i = 1 := by
  obtain _ | n := n
  · have h10Aux : (1 : A) = 0 := by simpa using hm
    haveI := subsingleton_of_zero_eq_one h10Aux.symm
    exact Subsingleton.elim _ _
  let a : ℕ → ℕ → A := fun k i => (((-1 : ℤ) ^ i * ((k + i - 1).choose i : ℤ) : ℤ) : A)
  have ha0 : ∀ k, a k 0 = 1 := fun k => by simp [a]
  have hAddEq_117 : ∀ k i, a (k + 1) (i + 1) + a (k + 1) i = a k (i + 1) := by
    intro k i
    simp only [a]
    rw [show k + 1 + (i + 1) - 1 = (k + i) + 1 by omega, show k + 1 + i - 1 = k + i by omega,
      show k + (i + 1) - 1 = k + i by omega, Nat.choose_succ_succ]
    push_cast
    ring
  have hz : ∀ i, a 0 (i + 1) = 0 := by
    intro i
    simp only [a]
    rw [show 0 + (i + 1) - 1 = i by omega, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i)]
    simp
  have hsplit : ∀ k, ∑ i ∈ Finset.range (n + 1), a k i * m ^ i =
      ∑ i ∈ Finset.range n, a k (i + 1) * m ^ (i + 1) + 1 := by
    intro k
    rw [Finset.sum_range_succ', ha0, pow_zero, mul_one]
  have hstepA : ∀ k, (1 + m) * ∑ i ∈ Finset.range (n + 1), a (k + 1) i * m ^ i =
      ∑ i ∈ Finset.range (n + 1), a k i * m ^ i := by
    intro k
    have hshift : m * ∑ i ∈ Finset.range (n + 1), a (k + 1) i * m ^ i =
        ∑ i ∈ Finset.range n, a (k + 1) i * m ^ (i + 1) := by
      rw [Finset.mul_sum, Finset.sum_range_succ]
      have hlast : m * (a (k + 1) n * m ^ n) = 0 := by rw [mul_left_comm, ← pow_succ', hm, mul_zero]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [add_mul, one_mul, hshift, hsplit, hsplit, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hAddEq_117 k i]
    ring
  change (1 + m) ^ k * ∑ i ∈ Finset.range (n + 1), a k i * m ^ i = 1
  induction k with
  | zero =>
    rw [hsplit, pow_zero, one_mul]
    simp [hz]
  | succ k ih =>
    rw [pow_succ, mul_assoc, hstepA, ih]
end binomial
end Arithmetic.E.IsPoslyHomog
end
noncomputable section
namespace Arithmetic.E.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
variable {p : ℕ} [Fact p.Prime]
section projectiveVarieties_2
/-- 逐点验证ev恒等式。 -/
theorem coeffTruncatedWittVectorGt {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] {n : ℕ}
    {z w : Pt p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : psIdl K (fun _ : ι => n)) : ev K (fun _ : ι => n) z P = ev K (fun _ : ι => n) w P := by
  have hc : (fun v : inrE (fun _ : ι => n) => (z v.1.1).coeff v.1.2) = fun v =>
      (w v.1.1).coeff v.1.2 := by
    funext v
    have := congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)
    simpa [WittVector.coeff_truncate] using this
  unfold ev
  rw [hc]
/-- 改写后证明ev恒等式。 -/
theorem depEq_18 {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {natural37 : ι' → ℕ} (z : Pt p ι' K)
    (R : Pt p ι (psIdl K natural37)) (P : psIdl K dep) :
    ev K natural37 z (ev K dep R P) = ev K dep (Pt.map (ev K natural37 z).toRingHom R) P := by
  change (ev K natural37 z).comp (aeval fun v : inrE dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, Pt.map, WittVector.map_coeff]
  rfl
end projectiveVarieties_2
section scale
variable {ι φ : Type} {s : ℕ} {K : Type} [Field K]
/-- 分情形证明和式恒等式。 -/
theorem wittVectorGtToRingHom_2 [CharP K p] {n : ℕ} (x : Pt p (ArithCarrier ι φ s) K) (hx : (x evalIff5).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (ev K (fun _ : ArithCarrier ι φ s => n) x).toRingHom
        (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x evalIff5) ∧
      WittVector.truncate n (WittVector.map (ev K (fun _ : ArithCarrier ι φ s => n) x).toRingHom
        (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K := WittVector.mk p fun j =>
      if j + 1 < n then (x evalIff5).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (ev K (fun _ : ArithCarrier ι φ s => n) x).toRingHom
      (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext j
    rw [WittVector.map_coeff]
    rcases j with _ | j
    · simp [wittVector_26, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [wittVector_26, hy, WittVector.coeff_mk,
            dif_pos (show 0 < j + 1 ∧ j + 1 < n from ⟨Nat.succ_pos j, h⟩),
          if_pos h]
        simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact aeval_X _ _
      · simp [wittVector_26, hy, h]
  refine ⟨?_, ?_⟩
  · rw [hV, ← map_one (WittVector.truncate n), ← map_add]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
    · rcases i with ⟨_ | i, hi⟩
      · simp [WittVector.verschiebung_coeff_zero, hx]
      · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
    · intro j
      rcases j with _ | j
      · exact Or.inr (WittVector.verschiebung_coeff_zero _)
      · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))
  · rw [hV, ← map_pow, wittVectorEqZero_3]
/-- 用外延性验证所需的b存在。 -/
theorem wittVectorGtToRingHom [CharP K p] {n : ℕ} (k : ℕ) (τ : ι → ℝ) (x : Pt p (ArithCarrier ι φ s) K)
    (hx : (x evalIff5).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K (fun _ : ArithCarrier ι φ s => n) x).toRingHom
        (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l) * wittVector_5 (ι := ι) (φ := φ) (s := s) p K n
            (zilberHeights n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧
          WittVector.truncate n (x evalIff5) ^ zilberHeights n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := wittVectorGtToRingHom_2 (n := n) x hx
  refine ⟨∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((zilberHeights n k τ l + i - 1).choose i : ℤ) : ℤ) :
      TruncatedWittVector p n K) * WittVector.truncate n
          (WittVector.map (ev K (fun _ : ArithCarrier ι φ s => n) x).toRingHom
        (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n)) ^ i, ?_, ?_⟩
  · rw [map_mul, map_mul]
    congr 1
    · refine TruncatedWittVector.ext fun i => ?_
      simp only [WittVector.coeff_truncate, WittVector.map_coeff, aevalId, WittVector.coeff_mk,
          dif_pos i.2]
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      erw [aeval_X]
    · simp only [wittVector_5, map_sum, map_mul, map_intCast, map_pow]
  · rw [← h1]
    exact rangeEqOne hmn _
end scale
end Arithmetic.E.IsPoslyHomog
end
noncomputable section
namespace Arithmetic.E.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
/-- 用归纳法证明null的上界。 -/
theorem nullBound {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : Pt p κ (psIdl K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → psIdl K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih =>
    exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)
end Arithmetic.E.IsPoslyHomog
end
noncomputable section
namespace Arithmetic.E.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
/-- 化简后证明系数恒等式。 -/
theorem aevalEqGrpOver {σ : Type} [Fintype σ] (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p]
    (n : ℕ) (P : MvPolynomial σ ℤ) :
    ((aeval (aevalId p (fun _ : σ => n) K) P).coeff 0) ^ p ^ (n - 1) =
      grpOver p (fun _ : σ => n) K (map (Int.castRingHom K) P) := by
  classical
  haveI : CharP (psIdl K (fun _ : σ => n)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (psIdl K (fun _ : σ => n)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (grpOver p (fun _ : σ => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (psIdl K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp
            (aeval (aevalId p (fun _ : σ => n) K)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((grpOver p (fun _ : σ => n) K).toRingHom.comp
        (map (Int.castRingHom K))).comp C)
            (((iterateFrobenius (psIdl K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp
            (aeval (aevalId p (fun _ : σ => n) K)).toRingHom)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, grpOver]
      rfl
  have := RingHom.congr_fun h P
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this.symm
/-- 清分母后证明幂为一。 -/
theorem finsuppEqOne_2 {σ : Type} (p : ℕ) [Fact p.Prime] (m : ℕ)
    (v : inrE (fun _ : σ => m + 1))
    (hvAux : v.1.2 = 0) : idlEqP p (1 : σ → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [natBd, hvAux, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp
/-- 由整数约束推出MvPolyPrimeCond_5。 -/
theorem haveICharP_2 : MvPolyPrimeCond_5 := by
  intro ι κ φ _ _ _ n s k hn hk τ ρ u p _ i
  haveI : CharP (ResGeo.PFC p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResGeo.PFC p)).injective p
  have hEq34 := aevalEqGrpOver p (ResGeo.PFC p) n (mvPolyAux_53 (s := s) n k τ ρ u i)
  refine ⟨hEq34, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hkH : 1 ≤ trEqMul k := by
    have h8Aux := Nat.one_le_pow 8 k hk
    unfold trEqMul
    omega
  let v : inrE (fun _ : ArithCarrier_3 κ φ s => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : psIdl (ResGeo.PFC p) (fun _ : ArithCarrier_3 κ φ s => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hdegAux := finsuppEqOne_2 (σ := ArithCarrier_3 κ φ s) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (depIffSupp3 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hdegAux.ge
  · refine (depIffSupp (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hdegAux]
    exact_mod_cast hkH
  · simp only [AlgHom.toLinearMap_apply, map_pow, depEqCoeff, Nat.add_sub_cancel]
    rfl
end Arithmetic.E.IsPoslyHomog
end
end

/- P.M04260 -/
/- 研究数域上的高度与对数根基之间的关系。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
/-- 用归纳法证明Finsupp.weight恒等式。 -/
private theorem finsupp6 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain g a) = Finsupp.weight (fun v => w (g v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single u k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]
/-- 用归纳法证明乘积恒等式。 -/
private theorem finsuppEq_19 {σ : Type} (c : ℕ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * w v) a = c * Finsupp.weight w a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, mul_add]
  | single u k => rw [Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul]; ring
/-- 用归纳法证明Finsupp.weight恒等式。 -/
private theorem finsupp9 {σ τ : Type} (f : σ → τ) (e : σ → ℕ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (FinsuppWt.up f e a) = Finsupp.weight (fun v => e v * w (f v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single u k => rw [FinsuppWt.finsupp26, Finsupp.weight_single, Finsupp.weight_single,
                    smul_eq_mul, smul_eq_mul]; ring
/-- 用归纳法证明Finsupp.weight的上界。 -/
private theorem finsuppBound_3 {σ : Type} {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (a : σ →₀ ℕ) :
    Finsupp.weight w a ≤ Finsupp.weight w' a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add]; exact add_le_add ha hb
  | single u k => rw [Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul]; exact
                    Nat.mul_le_mul_left _ (h u)
/-- 改写后证明属于restrictSupport。 -/
private theorem monomialMemRestrictSupport {σ K : Type} [CommRing K] {S : Set (σ →₀ ℕ)}
    {m : σ →₀ ℕ} (hm : m ∈ S) (c : K) :
    monomial m c ∈ restrictSupport K S :=
  (mem_restrictSupport_iff _).2 fun x hx => by
    rw [Finset.mem_coe] at hx
    rwa [Finset.mem_singleton.1 (support_monomial_subset hx)]
section grpOver
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n)
/-- 逐点定义depAux_78。 -/
private abbrev depAux_78 : (ArithCarrier ι φ s →₀ ℕ) →+ ProjH (fun _ : ArithCarrier ι φ s => n) :=
  FinsuppWt.up (FinsuppWt.numEqOne (dep := fun _ : ArithCarrier ι φ s => n) fun _ => hn) fun _ => p ^ (n - 1)
/-- 改写后证明grpOver恒等式。 -/
private theorem depEq_4 (K : Type) [Field K] (l : ArithCarrier ι φ s) :
    grpOver p (fun _ : ArithCarrier ι φ s => n) K (X l) =
      X (FinsuppWt.numEqOne (dep := fun _ : ArithCarrier ι φ s => n) (fun _ => hn) l) ^ p ^ (n - 1) := by
  rw [grpOver, aeval_X]
  simp only [aevalId, WittVector.coeff_mk, dif_pos hn]
  rfl
/-- 由monomial2推出grpOver恒等式。 -/
private theorem monomialEq_28 (K : Type) [Field K] (b : ArithCarrier ι φ s →₀ ℕ) (c : K) :
    grpOver p (fun _ : ArithCarrier ι φ s => n) K (monomial b c) = monomial (depAux_78 p hn b) c :=
  FinsuppWt.monomial2 (depEq_4 p hn K) b c
/-- 改写后证明和式恒等式。 -/
private theorem castRingHomEqMonomial (K : Type) [Field K] {α : Type} (S : Finset α) (m : α → ArithCarrier ι φ s →₀ ℕ)
    (c : α → ℤ) :
    grpOver p (fun _ : ArithCarrier ι φ s => n) K (map (Int.castRingHom K) (∑ a ∈ S, monomial (m a) (c a))) =
      ∑ a ∈ S, monomial (depAux_78 p hn (m a)) (Int.castRingHom K (c a)) := by
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_monomial, monomialEq_28]
/-- 改写后证明rename恒等式。 -/
private theorem renameInl (U : MvPolynomial ι ℤ) :
    rename (Sum.inl : ι → ArithCarrier ι φ s) U =
      ∑ a ∈ U.support, monomial (Finsupp.mapDomain (Sum.inl : ι → ArithCarrier ι φ s) a) (U.coeff a) := by
  conv_lhs => rw [U.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => rename_monomial _ _ _
/-- 逐点验证dep3恒等式。 -/
private theorem depAux_93 (k : ℕ) (τ : ι → ℝ) (a : ι →₀ ℕ) :
    dep3 p n k τ (depAux_78 (s := s) (φ := φ) p hn (Finsupp.mapDomain Sum.inl a)) =
      p ^ (n - 1) * Finsupp.weight (zilberHeights n k τ) a := by
  rw [dep3, finsupp9, finsupp6, ← finsuppEq_19]
  refine congrArg (fun w => Finsupp.weight w a) (funext fun v => ?_)
  simp only [FinsuppWt.numEqOne, pow_zero, mul_one]
  rfl
end grpOver
section bGt
variable {ι φ : Type} [Fintype ι] [Fintype φ] {n s k : ℕ} (hn : 0 < n) (τ : ι → ℝ) {p : ℕ}
  [Fact p.Prime]
  {K : Type} [Field K]
/-- 由hHL推出乘积恒等式。 -/
private theorem PrimeSubmCond.supportMonomialEq_4 (hHL : PrimeSubmCond) {N N' : ℕ} {F G : psIdl K (fun _ : ArithCarrier ι φ s => n)}
    (hF : F ∈ submAux_141 p K n k τ N) (hG : G ∈ submAux_141 p K n k τ N') :
    BinFm p K n k hn τ (N + N') (F * G) = BinFm p K n k hn τ N F * BinFm p K n k hn τ N' G :=
  (hHL ι φ n s k hn τ p K N N' F G).1 hF hG
/-- 由hHL推出BinFm恒等式。 -/
private theorem PrimeSubmCond.supportMonomial_21 (hHL : PrimeSubmCond) (N : ℕ) :
    BinFm (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (tendstoAtTop n hn) ^ N :=
  (hHL ι φ n s k hn τ p K 0 N 0 0).2.1
/-- 由hHL推出和式恒等式。 -/
private theorem PrimeSubmCond.supportMonomialEq_2 (hHL : PrimeSubmCond) (N : ℕ) (F G : psIdl K (fun _ : ArithCarrier ι φ s => n)) :
    BinFm p K n k hn τ N (F + G) = BinFm p K n k hn τ N F + BinFm p K n k hn τ N G :=
  (hHL ι φ n s k hn τ p K N N F G).2.2.1
/-- 由hHL推出属于smDep。 -/
private theorem PrimeSubmCond.supportMonomialMemSubmDep (hHL : PrimeSubmCond) (N : ℕ)
    {F : psIdl K (fun _ : ArithCarrier ι φ s => n)} {d : ℝ}
    (hF : F ∈ smDep p _ K 1 d) : BinFm p K n k hn τ N F ∈ smDep p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) :=
  (hHL ι φ n s k hn τ p K N N F F).2.2.2.2.2.1 d hF
include hn in
/-- 由hHL推出属于smDep。 -/
private theorem PrimeSubmCond.submDepIffSubm (hHL : PrimeSubmCond) (E : ℕ) (F : psIdl K (fun _ : ArithCarrier ι φ s => n)) :
    F ∈ smDep p _ K (inlInr_3 n k τ) E ↔ F ∈ submAux_141 p K n k τ (p ^ (n - 1) * E) :=
  (hHL ι φ n s k hn τ p K 0 0 F F).2.2.2.2.2.2.2.1 E
/-- 分情形证明BinFm恒等式。 -/
private theorem monomialScalingEq (N : ℕ) (m : ProjH (fun _ : ArithCarrier ι φ s => n)) (c : K) :
    BinFm p K n k hn τ N (monomial m c) = monomial
        (m + Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ m)) c := by
  classical
  by_cases hc : c = 0
  · simp [BinFm, hc]
  · rw [BinFm, support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]
/-- 用归纳法证明和式恒等式。 -/
private theorem PrimeSubmCond.sumEq_147 (hHL : PrimeSubmCond) (N : ℕ) {α : Type} (S : Finset α)
    (F : α → psIdl K (fun _ : ArithCarrier ι φ s => n)) :
    BinFm p K n k hn τ N (∑ a ∈ S, F a) = ∑ a ∈ S, BinFm p K n k hn τ N (F a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [BinFm]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hHL.supportMonomialEq_2 hn τ, ih]
/-- 用归纳法证明幂恒等式。 -/
private theorem PrimeSubmCond.powEq_349 (hHL : PrimeSubmCond) {B : psIdl K (fun _ : ArithCarrier ι φ s => n)} {E : ℕ}
    (hB : B ∈ smDep p _ K (inlInr_3 n k τ) E) (m : ℕ) :
    BinFm p K n k hn τ (p ^ (n - 1) * (m * E)) (B ^ m) = BinFm p K n k hn τ (p ^ (n - 1) * E) B ^ m := by
  induction m with
  | zero => rw [zero_mul, mul_zero, pow_zero, pow_zero, hHL.supportMonomial_21 hn τ, pow_zero]
  | succ m ih =>
    have hMatrixBound_2 : B ^ m ∈ submAux_141 p K n k τ (p ^ (n - 1) * (m * E)) := by
      have h := powDep hB m
      rw [← Nat.cast_mul] at h
      exact (hHL.submDepIffSubm hn τ _ _).1 h
    have hLogBound_49 : B ∈ submAux_141 p K n k τ (p ^ (n - 1) * E) := (hHL.submDepIffSubm hn τ _ _).1 hB
    rw [pow_succ, pow_succ, ← ih, ← hHL.supportMonomialEq_4 hn τ hMatrixBound_2 hLogBound_49]
    congr 1
    ring
end bGt
section hom
variable {ι φ : Type} [Fintype ι] [Fintype φ] {n s k : ℕ} (hn : 0 < n) (τ : ι → ℝ) (p : ℕ)
  [Fact p.Prime]
/-- 改写后证明幂恒等式。 -/
private theorem PrimeSubmCond.castRingHomEq_14 (hHL : PrimeSubmCond) (U : MvPolynomial ι ℤ) :
    BinFm p (ResGeo.PFC p) n k hn τ (p ^ (n - 1) * supportSup (zilberHeights n k τ) U)
        (grpOver p _ (ResGeo.PFC p) (map (Int.castRingHom _) (rename (Sum.inl : ι → ArithCarrier ι φ s) U))) =
      grpOver p _ (ResGeo.PFC p) (map (Int.castRingHom _)
              (hom (s := s) (φ := φ) (zilberHeights n k τ) (supportSup (zilberHeights n k τ) U) U)) := by
  rw [renameInl, hom, castRingHomEqMonomial p hn, castRingHomEqMonomial p hn, hHL.sumEq_147 hn τ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [monomialScalingEq, depAux_93, map_add, FinsuppWt.finsupp26, ← mul_tsub]
  rfl
include hn in
/-- 改写后证明属于submAux_141。 -/
private theorem powMembership_27 (U : MvPolynomial ι ℤ) :
    grpOver p _ (ResGeo.PFC p) (map (Int.castRingHom _) (rename (Sum.inl : ι → ArithCarrier ι φ s) U)) ∈
      submAux_141 p (ResGeo.PFC p) n k τ (p ^ (n - 1) * supportSup (zilberHeights n k τ) U) := by
  rw [renameInl, castRingHomEqMonomial p hn]
  refine Submodule.sum_mem _ fun a ha => monomialMemRestrictSupport ?_ _
  show dep3 p n k τ _ ≤ _
  rw [depAux_93]
  exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun a => Finsupp.weight (zilberHeights n k τ) a) ha)
include hn in
/-- 改写后证明属于smDep。 -/
private theorem castRingHomRename {d : ℕ} (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    grpOver p _ (ResGeo.PFC p) (map (Int.castRingHom _) (rename (Sum.inl : ι → ArithCarrier ι φ s) U)) ∈
      smDep p (fun _ : ArithCarrier ι φ s => n) (ResGeo.PFC p) 1 d := by
  rw [renameInl, castRingHomEqMonomial p hn]
  refine Submodule.sum_mem _ fun a ha => monomialMemRestrictSupport ?_ _
  show idlEqP p 1 _ ≤ (d : ℝ)
  rw [FinsuppWt.depFinsupp (fun _ => hn), finsupp6]
  have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ d := by
    rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
    exact (le_totalDegree ha).trans hU
  exact_mod_cast h1
end hom
/-- 由整数约束推出乘积的上界。 -/
private theorem addBound_255 {n k G c0 supportSup : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) (hG : G ≤ k)
    (hc0 : c0 = (n + 1) * k ^ 2)
    (hSupportSupLeMul : supportSup ≤ c0 * k) :
    G * supportSup + c0 * k + n * k ≤ arithAux_29 n k ∧ G * k + 2 * G + n * k ≤ arithAux_29 n k := by
  have hE : arithAux_29 n k = 12 * (c0 * k ^ 3) := by rw [arithAux_29, mvPolySupport, hc0]; ring
  have hk3 : k ≤ k ^ 3 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  have hk2Aux : k ^ 2 ≤ c0 := by rw [hc0]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have hkkCore : k ≤ k ^ 2 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 2 := Nat.pow_le_pow_right hk (by norm_num)
  have e1 : G * supportSup ≤ c0 * k ^ 3 :=
    calc G * supportSup ≤ k * (c0 * k) := Nat.mul_le_mul hG hSupportSupLeMul
      _ = c0 * k ^ 2 := by ring
      _ ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by norm_num))
  have e2 : c0 * k ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ hk3
  have e3A : k ^ 2 ≤ c0 * k ^ 3 :=
    calc k ^ 2 ≤ c0 := hk2Aux
      _ = c0 * 1 := (mul_one c0).symm
      _ ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hk)
  have e4 : n * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hnk
  have e5 : G * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hG
  constructor <;> omega
/-- 由线性关系推出LangCond_2。 -/
theorem transLeCeilLe : LangCond_2 := by
  intro hHL hPL hBC ι κ φ _ _ _ n s k hn hnk τ ρ u g p _ hτ j hj f hdegAux hg A hA
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = (n + 1) * k ^ 2 := ⟨_, rfl⟩
  have realAux_51 : ∀ l, zilberHeights n k τ l ≤ c0 := fun l => by
    rw [zilberHeights, Nat.ceil_le, hc0, mvPolySupport]
    push_cast
    have h := mul_le_mul_of_nonneg_left (hτ l).2
        (by positivity : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2)
    linarith
  have hSupportSupLeMul : supportSup (zilberHeights n k τ) (u j f) ≤ c0 * k := by
    unfold supportSup
    refine Finset.sup_le fun a ha => ?_
    have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ k := by
      rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
      exact (le_totalDegree ha).trans hdegAux
    calc Finsupp.weight (zilberHeights n k τ) a ≤ Finsupp.weight (fun _ => c0 * 1) a :=
          finsuppBound_3 (fun l => by rw [mul_one]; exact realAux_51 l) a
      _ = c0 * Finsupp.weight (fun _ : ι => (1 : ℕ)) a := finsuppEq_19 c0 (fun _ => 1) a
      _ ≤ c0 * k := Nat.mul_le_mul_left _ h1
  obtain ⟨hNumEq, hCardEqBy_25⟩ := addBound_255 hk hnk hg hc0 hSupportSupLeMul
  have hGE : g j f * supportSup (zilberHeights n k τ) (u j f) ≤ arithAux_29 n k := by omega
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨-, -, hdimLe, modularGroup⟩ := hPL ι φ n s k hn τ p (ResGeo.PFC p) A
  have hSubmDepEqBy : A ∈ smDep p _ (ResGeo.PFC p) (fun l => (zilberHeights n k τ l : ℝ)) ((c0 : ℝ) * k) := by
    refine SuppWt.qMemDep2 (ω' := fun _ => (c0 : ℝ))
        (fun l => by exact_mod_cast realAux_51 l) le_rfl ?_
    refine depIffSupp.2 fun a ha => ?_
    rw [SuppWt.mul103]
    exact mul_le_mul_of_nonneg_left (depIffSupp.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨hφA, hHdimLe⟩ := hdimLe k ((c0 : ℝ) * k) hA hSubmDepEqBy
  have hφ : aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ (subfieldAux_33 p n u g j f * A) =
      grpOver p _ (ResGeo.PFC p) (map (Int.castRingHom _)
              (rename (Sum.inl : ι → ArithCarrier ι φ s) (u j f))) ^ g j f *
        aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ A := by
    rw [map_mul, show subfieldAux_33 p n u g j f =
        grpOver p _ _ (map (Int.castRingHom _) (u j f)) ^ g j f from rfl, map_pow, modularGroup]
  have hLogBound_49 := powMembership_27 (φ := φ) (s := s) (k := k) hn τ p (u j f)
  have hWeightSingle := (hHL.submDepIffSubm hn τ _ _).2 hLogBound_49
  refine ⟨?_, ?_⟩
  · rw [hφ]
    refine SuppWt.qMemDep2 (fun _ => le_rfl) ?_ (mulDep (powDep hWeightSingle (g j f)) hφA)
    have h := (Nat.cast_le (α := ℝ)).2 hNumEq
    push_cast at h
    linarith
  have hA2 : aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ A ∈
      smDep p _ (ResGeo.PFC p) (inlInr_3 n k τ)
              ((arithAux_29 n k - g j f * supportSup (zilberHeights n k τ) (u j f) : ℕ) : ℝ) := by
    refine SuppWt.qMemDep2 (fun _ => le_rfl) ?_ hφA
    have h := (Nat.cast_le (α := ℝ)).2 hNumEq
    rw [Nat.cast_sub hGE]
    push_cast at h ⊢
    linarith
  have hMem_22 := (hHL.submDepIffSubm hn τ _ _).1 hA2
  have hPowMembership_2 : grpOver p _ (ResGeo.PFC p) (map (Int.castRingHom _)
      (rename (Sum.inl : ι → ArithCarrier ι φ s) (u j f))) ^ g j f ∈
      submAux_141 p (ResGeo.PFC p) n k τ (p ^ (n - 1) * (g j f * supportSup (zilberHeights n k τ) (u j f))) := by
    have h := powDep hWeightSingle (g j f)
    rw [← Nat.cast_mul] at h
    exact (hHL.submDepIffSubm hn τ _ _).1 h
  have hsplit := hHL.supportMonomialEq_4 hn τ hPowMembership_2 hMem_22
  rw [← mul_add, Nat.add_sub_cancel' hGE] at hsplit
  rw [hφ, show supportMonomial_2 p (ResGeo.PFC p) n k hn τ (arithAux_29 n k) =
      BinFm p (ResGeo.PFC p) n k hn τ (p ^ (n - 1) * arithAux_29 n k) from rfl,
    hsplit, hHL.powEq_349 hn τ hWeightSingle, hHL.castRingHomEq_14 hn τ p]
  have hp0 : ((p : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _
      (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hdivAux : ∀ m : ℕ, ((p ^ (n - 1) * m : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) = m := fun m => by
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp0]
  have hH := hHL.supportMonomialMemSubmDep (k := k) hn τ
      (p ^ (n - 1) * (arithAux_29 n k - g j f * supportSup (zilberHeights n k τ) (u j f))) hHdimLe
  rw [hdivAux] at hH
  have hHahnSeriesEq := hHL.supportMonomialMemSubmDep (k := k) hn τ (p ^ (n - 1) * supportSup (zilberHeights n k τ) (u j f))
    (castRingHomRename (φ := φ) (s := s) hn p (u j f) hdegAux)
  rw [hdivAux, hHL.castRingHomEq_14 hn τ p] at hHahnSeriesEq
  have hX1 : ∀ l : ArithCarrier ι φ s, grpOver p (fun _ : ArithCarrier ι φ s => n) (ResGeo.PFC p) (X l) ∈
      smDep p (fun _ : ArithCarrier ι φ s => n) (ResGeo.PFC p) 1 1 := fun l => by
    have h := grpDep (p := p) (dep := fun _ : ArithCarrier ι φ s => n) (fun _ => hn)
        (isHomogeneous_X (ResGeo.PFC p) l)
    rw [Nat.cast_one] at h
    exact SuppWt.qDep h
  obtain ⟨hbc1, hbc2⟩ := hBC ι κ φ n s k hn hk τ ρ u p (Sum.inr ((⟨j, hj⟩, f), 0))
  have hInrEq_3 : mvPolyAux_53 n k τ ρ u (Sum.inr ((⟨j, hj⟩, f), (0 : Fin 2))) =
      hom (s := s) (φ := φ) (zilberHeights n k τ) (supportSup (zilberHeights n k τ) (u j f)) (u j f) - X (inrAux ⟨j, hj⟩ f 0) * X
          (inrAux ⟨j, hj⟩ f 1) := rfl
  rw [hbc1, hInrEq_3] at hbc2
  simp only [map_sub, map_mul, map_X] at hbc2
  have hSubfieldEqGrpOver_2 : subfieldAux_30 (s := s) p n g j f =
      grpOver p _ (ResGeo.PFC p) (X (inrAux (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) ^ g j f := by
    simp only [subfieldAux_30, inrAevalIff, dif_pos hj, map_X]
  rw [hSubfieldEqGrpOver_2]
  generalize grpOver p _ (ResGeo.PFC p) (map (Int.castRingHom _)
    (hom (s := s) (φ := φ) (zilberHeights n k τ) (supportSup (zilberHeights n k τ) (u j f)) (u j f))) = Y at hHahnSeriesEq hbc2 ⊢
  generalize BinFm p (ResGeo.PFC p) n k hn τ
      (p ^ (n - 1) * (arithAux_29 n k - g j f * supportSup (zilberHeights n k τ) (u j f)))
    (aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ A) = H at hH ⊢
  have hv1 := hX1 (inrAux ⟨j, hj⟩ f 0)
  have he1 := hX1 (inrAux ⟨j, hj⟩ f 1)
  generalize grpOver p _ (ResGeo.PFC p) (X (inrAux (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) = bv at hv1 hbc2 ⊢
  generalize grpOver p _ (ResGeo.PFC p) (X (inrAux (φ := φ) (ι := ι) ⟨j, hj⟩ f 1)) = powInj at he1 hbc2 ⊢
  have hD0 : (0 : ℝ) ≤ k + supportSup (zilberHeights n k τ) (u j f) + 2 := by positivity
  have hYEqMul := SuppWt.qMemDep2 (fun _ => le_rfl) (by linarith) hHahnSeriesEq
      (γ' := k + supportSup (zilberHeights n k τ) (u j f) + 2)
  have hxD := SuppWt.qMemDep2 (fun _ => le_rfl)
    (by linarith [Nat.cast_nonneg (α := ℝ) (supportSup (zilberHeights n k τ) (u j f))]) (mulDep hv1 he1)
    (γ' := k + supportSup (zilberHeights n k τ) (u j f) + 2)
  have hQ : (∑ i ∈ Finset.range (g j f), Y ^ i * (bv * powInj) ^ (g j f - 1 - i)) ∈
      smDep p _ (ResGeo.PFC p) 1 (g j f * (k + supportSup (zilberHeights n k τ) (u j f) + 2)) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i + (g j f - 1 - i) ≤ g j f := by have := Finset.mem_range.1 hi; omega
    refine SuppWt.qMemDep2 (fun _ => le_rfl) ?_ (mulDep (powDep hYEqMul i) (powDep hxD _))
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi') hD0
  have hgeom := geom_sum₂_mul Y (bv * powInj) (g j f)
  have heq : Y ^ g j f * H = bv ^ g j f * (powInj ^ g j f * H) +
      (Y - bv * powInj) * ((∑ i ∈ Finset.range (g j f), Y ^ i * (bv * powInj) ^ (g j f - 1 - i)) * H) := by
    linear_combination (-H) * hgeom
  have hcs : ((arithAux_29 n k - g j f * supportSup (zilberHeights n k τ) (u j f) : ℕ) : ℝ) =
      arithAux_29 n k - (g j f : ℝ) * supportSup (zilberHeights n k τ) (u j f) := by rw [Nat.cast_sub hGE, Nat.cast_mul]
  have h2 := (Nat.cast_le (α := ℝ)).2 hCardEqBy_25
  push_cast at h2
  have hgk : (0 : ℝ) ≤ (g j f : ℝ) * k := by positivity
  have hgECore : (0 : ℝ) ≤ (g j f : ℝ) * supportSup (zilberHeights n k τ) (u j f) := by positivity
  rw [heq]
  refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _)) ?_)
    (Submodule.mul_mem_mul (Submodule.mem_sup_right hbc2) ?_)
  · refine SuppWt.qMemDep2 (fun _ => le_rfl) ?_ (mulDep (powDep he1 _) hH)
    rw [hcs]
    linarith [Nat.cast_nonneg (α := ℝ) (g j f)]
  · refine SuppWt.qMemDep2 (fun _ => le_rfl) ?_ (mulDep hQ hH)
    rw [hcs]
    linarith
end Arithmetic.E.IsPoslyHomog
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
/-- 由整数约束推出幂恒等式。 -/
theorem powEq_307 (k i : ℕ) :
    (-1 : ℤ) ^ (i + 1) * ((k + 1 + (i + 1) - 1).choose (i + 1) : ℤ) + (-1) ^ i *
        ((k + 1 + i - 1).choose i : ℤ) =
      (-1) ^ (i + 1) * ((k + (i + 1) - 1).choose (i + 1) : ℤ) := by
  have h1 : k + 1 + (i + 1) - 1 = (k + i) + 1 := by omega
  have h2 : k + 1 + i - 1 = k + i := by omega
  have h3 : k + (i + 1) - 1 = k + i := by omega
  rw [h1, h2, h3, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring
/-- 整理多项式得和式恒等式。 -/
theorem rangeEq_84 {R : Type*} [CommRing R] (x : R) (m : ℕ) (hx : x ^ (m + 1) = 0)
    (a b : ℕ → ℤ) (h0 : a 0 = b 0) (h : ∀ i, a (i + 1) + a i = b (i + 1)) :
    (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * (1 + x) =
      ∑ i ∈ Finset.range (m + 1), (b i : R) * x ^ i := by
  have e1 : (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * x =
      ∑ i ∈ Finset.range m, (a i : R) * x ^ (i + 1) := by
    rw [Finset.sum_mul, Finset.sum_range_succ, mul_assoc, ← pow_succ, hx, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  rw [mul_add, mul_one, e1, Finset.sum_range_succ' (fun i => (a i : R) * x ^ i),
    Finset.sum_range_succ' (fun i => (b i : R) * x ^ i), ← h0]
  simp only [← h, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring
/-- 用归纳法证明系数为零。 -/
theorem coeffEqZero_17 {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p]
    (x : WittVector p S)
    (hx : x.coeff 0 = 0) (m : ℕ) : ∀ j < m, (x ^ m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    set y := x ^ m with hy
    have e1 := WittVector.eq_iterate_verschiebung ih
    have e2 : x = (⇑(WittVector.verschiebung (p := p) (R := S)))^[1] (x.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hx
    rw [pow_succ, ← hy, e1, e2, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj
section
variable {ι φ : Type} {s : ℕ}
/-- 由定义得inrInl_8恒等式。 -/
theorem inrInl_22 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (l : ι) :
    inrInl_8 (ι := ι) (φ := φ) (s := s) p K n (Sum.inl l) =
        aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l) := rfl
/-- 由定义得inrInl_8恒等式。 -/
theorem inrInl_23 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) :
    inrInl_8 (ι := ι) (φ := φ) (s := s) p K n evalIff5 = 1 + wittVector_26 p K n := rfl
/-- 由定义得inrInl_8恒等式。 -/
theorem inrInl_25 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (q : (Fin s × φ) × Fin 4) :
    inrInl_8 (ι := ι) (φ := φ) (s := s) p K n (Sum.inr (Sum.inr q)) =
      aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inr (Sum.inr q)) := rfl
/-- 改写后证明pNeTotalDegree为一。 -/
theorem aevalXIfPos (K : Type) [Field K] (n : ℕ) (hn : 0 < n) :
    pNeTotalDegree (ι := ι) (φ := φ) (s := s) K n hn (X (tendstoAtTop n hn)) = 1 := by
  rw [pNeTotalDegree]
  refine (aeval_X _ _).trans ?_
  exact if_pos rfl
/-- 改写后证明pNeTotalDegree恒等式。 -/
theorem aevalXIfNegEq (K : Type) [Field K] (n : ℕ) (hn : 0 < n) (v : inrE (fun _ : ArithCarrier ι φ s => n))
    (hvAux : v ≠ tendstoAtTop n hn) : pNeTotalDegree K n hn (X v) = X v := by
  rw [pNeTotalDegree]
  refine (aeval_X _ _).trans ?_
  exact if_neg hvAux
/-- 化简后证明系数为零。 -/
theorem wittVector_58 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n : ℕ) :
    (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [wittVector_26]
/-- 用归纳法证明幂为一。 -/
theorem wittVectorTruncate_2 (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (kkA : ℕ) :
    WittVector.truncate n (wittVector_5 (ι := ι) (φ := φ) (s := s) p (ResGeo.PFC p) n kkA) *
      WittVector.truncate n (1 + wittVector_26 (ι := ι) (φ := φ) (s := s) p (ResGeo.PFC p) n) ^ kkA = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set N := WittVector.truncate (m + 1) (wittVector_26 (ι := ι) (φ := φ) (s := s) p (ResGeo.PFC p)
      (m + 1)) with hXEq_2
  have hN : N ^ (m + 1) = 0 := by
    rw [hXEq_2, ← map_pow]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, coeffEqZero_17 _ (wittVector_58 p _ _) (m + 1) i i.isLt]
    simp
  have hB : ∀ kkA, WittVector.truncate (m + 1)
      (wittVector_5 (ι := ι) (φ := φ) (s := s) p (ResGeo.PFC p) (m + 1) kkA) =
      ∑ i ∈ Finset.range (m + 1), ((((-1 : ℤ) ^ i * ((kkA + i - 1).choose i : ℤ) : ℤ)) :
        TruncatedWittVector p (m + 1) _) * N ^ i := by
    intro kkA
    simp only [wittVector_5, map_sum, map_mul, map_intCast, map_pow, hXEq_2]
  rw [map_add, map_one, ← hXEq_2]
  induction kkA with
  | zero =>
    rw [hB, pow_zero, mul_one, Finset.sum_range_succ']
    simp
  | succ kkA ih =>
    rw [hB] at ih ⊢
    have step := rangeEq_84 N m hN
        (fun i => (-1 : ℤ) ^ i * ((kkA + 1 + i - 1).choose i : ℤ))
      (fun i => (-1 : ℤ) ^ i * ((kkA + i - 1).choose i : ℤ)) (by simp) (fun i => powEq_307 kkA i)
    beta_reduce at step
    rw [pow_succ, mul_comm ((1 + N) ^ kkA), ← mul_assoc, step, ih]
end
end Arithmetic.E.IsPoslyHomog
end
end
end

/- P.M64377 -/
/- 研究数域上的高度与对数根基之间的关系。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
section specIdentity
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
/-- 由depIffSupp.2推出属于smDep。 -/
private theorem qMemDep {Q : psIdl K dep} {γ γ' : ℝ} (h : Q ∈ smDep p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ smDep p dep K 1 γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans hγ
/-- 化简后证明属于smDep。 -/
private theorem depMembership_8 : (1 : psIdl K dep) ∈ smDep p dep K 1 0 := by
  simpa using powDep (p := p) (ω := 1) (γ := 0) (Q := (0 : psIdl K dep)) (zero_mem _) 0
/-- 用归纳法证明所需的α存在。 -/
private theorem depEqPow_2 {S T C V : psIdl K dep} (hS : S ∈ smDep p dep K 1 1)
    (hT : T ∈ smDep p dep K 1 1)
    (hC : C ∈ smDep p dep K 1 1) (hV : V ∈ smDep p dep K 1 1) :
    ∀ a G : ℕ, ∃ α β : psIdl K dep, α ∈ smDep p dep K 1 (2 * ((a : ℝ) + G)) ∧
        β ∈ smDep p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ smDep p dep K 1 2 := qMemDep (mulDep hS hT) (by norm_num)
  have hCV : C * V ∈ smDep p dep K 1 2 := qMemDep (mulDep hC hV) (by norm_num)
  have hx : S * T + C * V ∈ smDep p dep K 1 2 := Submodule.add_mem _ hST hCV
  intro a
  induction a with
  | zero =>
    intro G
    refine ⟨(S * T + C * V) ^ G, 0, qMemDep (powDep hx G) (by push_cast; linarith),
        zero_mem _, by simp⟩
  | succ a iha =>
    intro G
    induction G with
    | zero =>
      refine ⟨0, (S * T + C * V) ^ (a + 1), zero_mem _,
        qMemDep (powDep hx (a + 1)) (by push_cast; linarith), by simp⟩
    | succ G hQuot =>
      obtain ⟨α₁, β₁, hα₁, hβ₁, e₁⟩ := iha (G + 1)
      obtain ⟨α₂, β₂, hα₂, hOneBound_49, e₂⟩ := hQuot
      refine ⟨S * α₁ + C * V * α₂, S * T * β₁ + C * β₂, ?_, ?_, ?_⟩
      · refine Submodule.add_mem _ (qMemDep (mulDep hS hα₁) ?_)
            (qMemDep (mulDep hCV hα₂) ?_) <;>
          push_cast <;> linarith
      · refine Submodule.add_mem _ (qMemDep (mulDep hST hβ₁) ?_)
            (qMemDep (mulDep hC hOneBound_49) ?_) <;>
          push_cast <;> linarith
      · have h₁ : a + (G + 1) = a + G + 1 := by omega
        have h₂ : a + 1 + G = a + G + 1 := by omega
        have h₃ : a + 1 + (G + 1) = a + G + 1 + 1 := by omega
        rw [h₁] at e₁
        rw [h₂] at e₂
        rw [h₃]
        linear_combination (S * T) * e₁ + (C * V) * e₂
/-- 用归纳法证明所需的γ存在。 -/
private theorem submDepEqAdd {B : psIdl K dep} (hB : B ∈ smDep p dep K 1 2) (N : ℕ) :
    ∃ γ : psIdl K dep, γ ∈ smDep p dep K 1 (2 * (N : ℝ)) ∧ (1 + B) ^ N = 1 + B * γ := by
  have h1B : 1 + B ∈ smDep p dep K 1 2 :=
    Submodule.add_mem _ (qMemDep depMembership_8 (by norm_num)) hB
  induction N with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨γ, hγ, e⟩ := ih
    refine ⟨γ + (1 + B) ^ N, Submodule.add_mem _ (qMemDep hγ (by push_cast; linarith))
      (qMemDep (powDep h1B N) (by push_cast; linarith)), ?_⟩
    linear_combination e
/-- 由线性关系推出所需的α存在。 -/
private theorem submDepEqPow {S T C V B : psIdl K dep} (hS : S ∈ smDep p dep K 1 1)
    (hT : T ∈ smDep p dep K 1 1)
    (hC : C ∈ smDep p dep K 1 1) (hV : V ∈ smDep p dep K 1 1) (hB : B = S * T + C * V - 1) (a G : ℕ) :
    ∃ α β γ : psIdl K dep, α ∈ smDep p dep K 1 (2 * ((a : ℝ) + G)) ∧
        β ∈ smDep p dep K 1 (2 * ((a : ℝ) + G)) ∧
      γ ∈ smDep p dep K 1 (2 * ((a : ℝ) + G)) ∧ 1 = T ^ a * α + V ^ G * β + B * γ := by
  have hx : S * T + C * V ∈ smDep p dep K 1 2 :=
    Submodule.add_mem _ (qMemDep (mulDep hS hT) (by norm_num))
        (qMemDep (mulDep hC hV) (by norm_num))
  have hB' : B ∈ smDep p dep K 1 2 := by
    rw [hB]
    exact Submodule.sub_mem _ hx (qMemDep depMembership_8 (by norm_num))
  obtain ⟨α, β, hα, hβ, e₁⟩ := depEqPow_2 hS hT hC hV a G
  obtain ⟨γ, hγ, e₂⟩ := submDepEqAdd hB' (a + G)
  refine ⟨α, β, -γ, hα, hβ, Submodule.neg_mem _ (qMemDep hγ (by push_cast; linarith)), ?_⟩
  have e₃ : S * T + C * V = 1 + B := by rw [hB]; ring
  rw [e₃] at e₁
  linear_combination e₁ - e₂
/-- 改写后证明属于smDep。 -/
private theorem depMemSubmDep_20 (v : inrE dep) (k : ℕ) (hk : (k : ℝ) * natBd p v ≤ 1) :
    (X v ^ k : psIdl K dep) ∈ smDep p dep K 1 1 := by
  classical
  refine depIffSupp.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  unfold idlEqP
  rw [Finsupp.weight_single, nsmul_eq_mul]
  simpa using hk
end specIdentity
section place
variable {ι φ : Type} {s n : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
/-- 化简后证明系数恒等式。 -/
private theorem aevalEqEqElimInr_7 (hn : 0 < n) (l : ArithCarrier ι φ s) :
    (aevalId p (fun _ : ArithCarrier ι φ s => n) K l).coeff 0 =
        X (⟨(l, 0), hn⟩ : inrE fun _ : ArithCarrier ι φ s => n) := by
  simp only [aevalId, WittVector.coeff_mk]
  exact dif_pos hn
/-- 清分母后证明属于smDep。 -/
private theorem elimInrMemSubmDep (hn : 0 < n) (l : ArithCarrier ι φ s) :
    (X (⟨(l, 0), hn⟩ : inrE fun _ : ArithCarrier ι φ s => n) ^ p ^ (n - 1) : psIdl K fun _ : ArithCarrier ι φ s => n) ∈
      smDep p (fun _ : ArithCarrier ι φ s => n) K 1 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine depMemSubmDep_20 _ _ (le_of_eq ?_)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show ((p ^ (m + 1 - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) = 1
  rw [Nat.add_sub_cancel, zero_add, pow_one, pow_succ]
  push_cast
  field_simp
end place
/-- 改写后证明MvPolyPrimeCond_4。 -/
theorem haveICharP_3 : MvPolyPrimeCond_4 := by
  intro ι κ φ _ _ _ n s k hn τ ρ u p _ j f a G
  haveI : CharP (ResGeo.PFC p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResGeo.PFC p)).injective p
  haveI : CharP (psIdl (ResGeo.PFC p) fun _ : ArithCarrier ι φ s => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ (ResGeo.PFC p)) p
  haveI : ExpChar (psIdl (ResGeo.PFC p) fun _ : ArithCarrier ι φ s => n) p :=
      ExpChar.prime (Fact.out : p.Prime)
  let x : ArithCarrier ι φ s → psIdl (ResGeo.PFC p) fun _ : ArithCarrier ι φ s => n :=
    fun l => X (⟨(l, 0), hn⟩ : inrE fun _ : ArithCarrier ι φ s => n)
  have hEq34 : grpOver p _ (ResGeo.PFC p) (X (inrAux j f 0)) = x (inrAux j f 0) ^ p ^ (n - 1) := by
    rw [grpOver, aeval_X, aevalEqEqElimInr_7 p (ResGeo.PFC p) hn]
    rfl
  have hInrInlEqAevalIff : inrInl_9 p (ResGeo.PFC p) n hn = x evalIff5 ^ p ^ (n - 1) := rfl
  have hInrEq_3 : mvPolyAux_53 (s := s) n k τ ρ u (Sum.inr ((j, f), 1)) =
      X (inrAux j f 2) * X evalIff5 + X (inrAux j f 3) * X (inrAux j f 0) - 1 := rfl
  have hcoeff : (subfieldAux_16 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
      x (inrAux j f 2) * x evalIff5 + x (inrAux j f 3) * x (inrAux j f 0) - 1 := by
    have e : (subfieldAux_16 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
        WittVector.constantCoeff (aeval (aevalId p (fun _ : ArithCarrier ι φ s => n) (ResGeo.PFC p))
          (X (inrAux j f 2) * X evalIff5 + X (inrAux j f 3) * X (inrAux j f 0) - 1 :
              MvPolynomial (ArithCarrier ι φ s) ℤ)) := by
      rw [subfieldAux_16, hInrEq_3]
      rfl
    rw [e]
    simp only [map_sub, map_add, map_mul, map_one, aeval_X]
    have hc : ∀ l, WittVector.constantCoeff
        (aevalId p (fun _ : ArithCarrier ι φ s => n) (ResGeo.PFC p) l) = x l :=
      fun l => aevalEqEqElimInr_7 p (ResGeo.PFC p) hn l
    rw [hc, hc, hc, hc]
  have hB : ((subfieldAux_16 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (inrAux j f 2) ^ p ^ (n - 1) * inrInl_9 p (ResGeo.PFC p) n hn +
        x (inrAux j f 3) ^ p ^ (n - 1) * grpOver p _ (ResGeo.PFC p) (X (inrAux j f 0)) - 1 := by
    rw [hcoeff, hEq34, hInrInlEqAevalIff, sub_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, one_pow]
  have hx : ∀ l, x l ^ p ^ (n - 1) ∈ smDep p (fun _ : ArithCarrier ι φ s => n) (ResGeo.PFC p) 1 1 :=
    fun l => elimInrMemSubmDep p (ResGeo.PFC p) hn l
  have hT : inrInl_9 p (ResGeo.PFC p) n hn ∈ smDep p (fun _ : ArithCarrier ι φ s => n)
      (ResGeo.PFC p) 1 1 := hx evalIff5
  have hV : grpOver p _ (ResGeo.PFC p) (X (inrAux j f 0)) ∈ smDep p (fun _ : ArithCarrier ι φ s => n)
      (ResGeo.PFC p) 1 1 := by
    rw [hEq34]
    exact hx _
  exact submDepEqPow (hx _) hT (hx _) hV hB a G
end Arithmetic.E.IsPoslyHomog
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (hn : 0 < n)
  (τ : ι → ℝ) (N : ℕ)
/-- 改写后证明dep3恒等式。 -/
theorem depAux_84 (m : ℕ) :
    dep3 (φ := φ) (s := s) p n k τ (Finsupp.single (tendstoAtTop n hn) m) = m := by
  unfold dep3
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp [tendstoAtTop, evalIff5, inlInr_14]
/-- 由dep3推出和式恒等式。 -/
theorem depEq_64 (a b : ProjH (fun _ : ArithCarrier ι φ s => n)) :
    dep3 p n k τ (a + b) = dep3 p n k τ a + dep3 p n k τ b := by
  unfold dep3
  exact map_add _ a b
/-- 改写后证明BinFm恒等式。 -/
theorem supportMonomialEqMonomial (F : psIdl K (fun _ : ArithCarrier ι φ s => n))
    (S : Finset (ProjH (fun _ : ArithCarrier ι φ s => n)))
    (hS : F.support ⊆ S) :
    BinFm p K n k hn τ N F = ∑ a ∈ S, monomial (a + Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ a))
        (F.coeff a) := by
  unfold BinFm
  refine Finset.sum_subset hS fun a _ ha => ?_
  rw [notMem_support_iff.mp ha, monomial_zero]
/-- 用反证法证明和式恒等式。 -/
theorem supportMonomialEq_2 (F G : psIdl K (fun _ : ArithCarrier ι φ s => n)) :
    BinFm p K n k hn τ N (F + G) = BinFm p K n k hn τ N F + BinFm p K n k hn τ N G := by
  classical
  have hS : (F + G).support ⊆ F.support ∪ G.support := by
    intro a ha
    rw [Finset.mem_union]
    by_contra h
    push_neg at h
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, notMem_support_iff.mp h.1,
        notMem_support_iff.mp h.2, add_zero] at ha
    exact ha rfl
  rw [supportMonomialEqMonomial p K n k hn τ N (F + G) (F.support ∪ G.support) hS,
    supportMonomialEqMonomial p K n k hn τ N F (F.support ∪ G.support) Finset.subset_union_left,
    supportMonomialEqMonomial p K n k hn τ N G (F.support ∪ G.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_add, map_add]
/-- 改写后证明BinFm恒等式。 -/
theorem supportMonomialEq_10 (c : K) (F : psIdl K (fun _ : ArithCarrier ι φ s => n)) :
    BinFm p K n k hn τ N (c • F) = c • BinFm p K n k hn τ N F := by
  rw [supportMonomialEqMonomial p K n k hn τ N (c • F) F.support support_smul, BinFm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_smul, smul_monomial]
/-- 由BinFm构造toFunSupportMonomial。 -/
def BinFm.toFunSupportMonomial : psIdl K (fun _ : ArithCarrier ι φ s => n) →ₗ[K] psIdl K (fun _ : ArithCarrier ι φ s => n) where
  toFun := BinFm p K n k hn τ N
  map_add' := supportMonomialEq_2 p K n k hn τ N
  map_smul' := supportMonomialEq_10 p K n k hn τ N
/-- 由map_sum推出和式恒等式。 -/
theorem sumEq_147 {α : Type*} (S : Finset α) (f : α → psIdl K (fun _ : ArithCarrier ι φ s => n)) :
    BinFm p K n k hn τ N (∑ i ∈ S, f i) = ∑ i ∈ S, BinFm p K n k hn τ N (f i) :=
  map_sum (BinFm.toFunSupportMonomial p K n k hn τ N) f S
/-- 改写后证明BinFm恒等式。 -/
theorem monomialEq_3 (b : ProjH (fun _ : ArithCarrier ι φ s => n)) (c : K) :
    BinFm p K n k hn τ N (monomial b c) = monomial
        (b + Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ b)) c := by
  classical
  rw [supportMonomialEqMonomial p K n k hn τ N _ {b} support_monomial_subset, Finset.sum_singleton,
      MvPolynomial.coeff_monomial,
    if_pos rfl]
/-- 改写后证明属于restrictSupport。 -/
theorem supportMonomialMemRestrictSupport (F : psIdl K (fun _ : ArithCarrier ι φ s => n))
    (S : Set (ProjH (fun _ : ArithCarrier ι φ s => n)))
    (h : ∀ a ∈ F.support, a + Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ a) ∈ S) :
    BinFm p K n k hn τ N F ∈ restrictSupport K S := by
  unfold BinFm
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mem_restrictSupport_iff]
  intro x hx
  have hx' := support_monomial_subset (Finset.mem_coe.mp hx)
  rw [Finset.mem_singleton] at hx'
  rw [hx']
  exact h a ha
/-- 由submAux_141推出dep3的上界。 -/
theorem depLeN {F : psIdl K (fun _ : ArithCarrier ι φ s => n)} (hF : F ∈ submAux_141 p K n k τ N)
    {a : ProjH (fun _ : ArithCarrier ι φ s => n)} (ha : a ∈ F.support) : dep3 p n k τ a ≤ N := by
  unfold submAux_141 at hF
  exact ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
/-- 由整数约束推出乘积恒等式。 -/
theorem supportMonomialEq_4 (N' : ℕ) {F G : psIdl K (fun _ : ArithCarrier ι φ s => n)} (hF : F ∈ submAux_141 p K n k τ N)
    (hG : G ∈ submAux_141 p K n k τ N') :
    BinFm p K n k hn τ (N + N') (F * G) = BinFm p K n k hn τ N F * BinFm p K n k hn τ N' G := by
  have hFG : F * G = ∑ a ∈ F.support, ∑ b ∈ G.support,
      monomial (a + b) (F.coeff a * G.coeff b) := by
    conv_lhs => rw [as_sum F, as_sum G]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [hFG, supportMonomialEqMonomial p K n k hn τ N F F.support subset_rfl,
    supportMonomialEqMonomial p K n k hn τ N' G G.support subset_rfl, Finset.sum_mul_sum]
  simp only [sumEq_147, monomialEq_3]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have h1 := depLeN p K n k τ N hF ha
  have h2 := depLeN p K n k τ N' hG hb
  rw [monomial_mul, depEq_64,
    show N + N' - (dep3 p n k τ a + dep3 p n k τ b) =
        (N - dep3 p n k τ a) + (N' - dep3 p n k τ b) by omega,
    Finsupp.single_add]
  congr 1
  abel
/-- 改写后证明BinFm恒等式。 -/
theorem supportMonomial_21 : BinFm (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (tendstoAtTop n hn) ^ N := by
  rw [← C_1, C_apply, monomialEq_3, X_pow_eq_monomial]
  congr 1
  simp [dep3]
/-- 由整数约束推出属于submAux_111。 -/
theorem subfieldMembership_2 {F : psIdl K (fun _ : ArithCarrier ι φ s => n)} (hF : F ∈ submAux_141 p K n k τ N) :
    BinFm p K n k hn τ N F ∈ submAux_111 p K n k τ N := by
  unfold submAux_111
  refine supportMonomialMemRestrictSupport p K n k hn τ N F _ fun a ha => ?_
  show dep3 p n k τ (a + Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ a)) = N
  rw [depEq_64, depAux_84]
  have := depLeN p K n k τ N hF ha
  omega
/-- 改写后证明和式恒等式。 -/
theorem finsuppEqAevalIff (ω : ArithCarrier ι φ s → ℝ) (a : ProjH (fun _ : ArithCarrier ι φ s => n)) (m : ℕ) :
    idlEqP p ω (a + Finsupp.single (tendstoAtTop n hn) m) =
            idlEqP p ω a + m * (ω evalIff5 * natBd p (tendstoAtTop (ι := ι) (φ := φ) (s := s) n hn)) := by
  unfold idlEqP
  rw [map_add]
  congr 1
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), nsmul_eq_mul]
  rfl
/-- 清分母后证明natBd恒等式。 -/
theorem outPrime_32 : natBd p (tendstoAtTop (ι := ι) (φ := φ) (s := s) n hn) = 1 / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [natBd, tendstoAtTop, zero_add, pow_one]
  rw [hpn]
  field_simp
/-- 由线性关系推出属于smDep。 -/
theorem supportMonomialMemSubmDep {F : psIdl K (fun _ : ArithCarrier ι φ s => n)} (d : ℝ) (hF : F ∈ smDep p _ K 1 d) :
    BinFm p K n k hn τ N F ∈ smDep p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) := by
  unfold smDep at hF ⊢
  refine supportMonomialMemRestrictSupport p K n k hn τ N F _ fun a ha => ?_
  have h1 : idlEqP p 1 a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show idlEqP p 1 (a + Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ a)) ≤ d + N / (p : ℝ) ^ (n - 1)
  rw [finsuppEqAevalIff, outPrime_32 p n hn, Pi.one_apply, one_mul, mul_one_div]
  have h2 : ((N - dep3 p n k τ a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  have h3 : ((N - dep3 p n k τ a : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ N / (p : ℝ) ^ (n - 1) := by gcongr
  linarith
/-- 改写后证明属于smDep。 -/
theorem supportMonomialSubmDep {F : psIdl K (fun _ : ArithCarrier ι φ s => n)} (d : ℝ)
    (hF : F ∈ smDep p _ K (algebraicIndependent_2 (ι := ι) (φ := φ) (s := s)) d) :
    BinFm p K n k hn τ N F ∈ smDep p _ K (algebraicIndependent_2 (ι := ι) (φ := φ) (s := s)) d := by
  unfold smDep at hF ⊢
  refine supportMonomialMemRestrictSupport p K n k hn τ N F _ fun a ha => ?_
  have h1 : idlEqP p algebraicIndependent_2 a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show idlEqP p algebraicIndependent_2 (a + Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ a)) ≤ d
  have h0 : algebraicIndependent_2 (ι := ι) (φ := φ) (s := s) evalIff5 = 0 := rfl
  rw [finsuppEqAevalIff, h0, zero_mul, mul_zero, add_zero]
  exact h1
include hn in
/-- 清分母后证明idlEqP恒等式。 -/
theorem inlInrEqDep (a : ProjH (fun _ : ArithCarrier ι φ s => n)) :
    idlEqP p (inlInr_3 n k τ) a = (dep3 p n k τ a : ℝ) / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [idlEqP, dep3, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hom : inlInr_3 n k τ l = (inlInr_14 n k τ l : ℝ) := by rcases l with l | u | q <;> simp [inlInr_3, inlInr_14]
  simp only [natBd, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, hom]
  rw [hpn, pow_succ]
  field_simp
include hn in
/-- 用外延性验证属于smDep。 -/
theorem submDepIffSubm (F : psIdl K (fun _ : ArithCarrier ι φ s => n)) (E : ℕ) :
    F ∈ smDep p _ K (inlInr_3 n k τ) E ↔ F ∈ submAux_141 p K n k τ (p ^ (n - 1) * E) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have hsetAux : {a : ProjH (fun _ : ArithCarrier ι φ s => n) | idlEqP p (inlInr_3 n k τ) a ≤ (E : ℝ)} =
      {a | dep3 p n k τ a ≤ p ^ (n - 1) * E} := by
    ext a
    simp only [Set.mem_setOf_eq, inlInrEqDep p n k hn τ a]
    rw [div_le_iff₀ hp, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, mul_comm]
  unfold smDep submAux_141
  rw [hsetAux]
/-- 改写后证明和式恒等式。 -/
theorem monomialEq_19 (e : ProjH (fun _ : ArithCarrier ι φ s => n)) (he : e (tendstoAtTop n hn) = 0) (m : ℕ)
    (c : K) :
    pNeTotalDegree K n hn (monomial (e + Finsupp.single (tendstoAtTop n hn) m) c) = monomial e c := by
  have h1 : pNeTotalDegree K n hn (X (tendstoAtTop (ι := ι) (φ := φ) (s := s) n hn)) = 1 := by simp [pNeTotalDegree]
  rw [monomial_add_single, map_mul, map_pow, h1, one_pow, mul_one]
  unfold pNeTotalDegree
  rw [aeval_monomial, monomial_eq, algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun v hvAux => ?_
  have hv' : v ≠ tendstoAtTop n hn := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp hvAux) he
  simp [hv']
/-- 由整数约束推出BinFm恒等式。 -/
theorem supportMonomialEqG {G : psIdl K (fun _ : ArithCarrier ι φ s => n)} (hG : G ∈ submAux_111 p K n k τ N) :
    BinFm p K n k hn τ N (pNeTotalDegree K n hn G) = G := by
  classical
  have hw : ∀ b ∈ G.support, dep3 p n k τ b = N := fun b hb => by
    unfold submAux_111 at hG
    exact ((mem_restrictSupport_iff K).mp hG) (Finset.mem_coe.mpr hb)
  conv_lhs => rw [as_sum G]
  conv_rhs => rw [as_sum G]
  rw [map_sum, sumEq_147]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hwb := depEq_64 p n k τ (b.erase (tendstoAtTop n hn)) (Finsupp.single (tendstoAtTop n hn) (b (tendstoAtTop n hn)))
  rw [Finsupp.erase_add_single, depAux_84, hw b hb] at hwb
  rw [show monomial b (G.coeff b) =
      monomial (b.erase (tendstoAtTop n hn) + Finsupp.single (tendstoAtTop n hn) (b (tendstoAtTop n hn))) (G.coeff b) by
    rw [Finsupp.erase_add_single]]
  rw [monomialEq_19 K n hn _ Finsupp.erase_same, monomialEq_3,
    show N - dep3 p n k τ (b.erase (tendstoAtTop n hn)) = b (tendstoAtTop n hn) by omega]
end
/-- 由hn推出PrimeSubmCond。 -/
theorem exa : PrimeSubmCond := by
  intro ι φ _ _ n s k hn τ p _ K _ N N' F G
  refine ⟨fun hF hG => ?_, ?_, ?_, fun c => ?_, fun hF => ?_, fun d hF => ?_, fun d hF => ?_,
      fun E => ?_,
    fun hG => ?_⟩
  · exact supportMonomialEq_4 p K n k hn τ N N' hF hG
  · exact supportMonomial_21 p K n k hn τ N'
  · exact supportMonomialEq_2 p K n k hn τ N F G
  · exact supportMonomialEq_10 p K n k hn τ N c F
  · exact subfieldMembership_2 p K n k hn τ N hF
  · exact supportMonomialMemSubmDep p K n k hn τ N d hF
  · exact supportMonomialSubmDep p K n k hn τ N d hF
  · exact submDepIffSubm p K n k hn τ F E
  · exact supportMonomialEqG p K n k hn τ N hG
end Arithmetic.E.IsPoslyHomog
end
end
end

/- P.M34259 -/
/- 研究数域上的高度与对数根基之间的关系。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial ConstTuple ConstTuple.ContainsSpecialLinearNumberField
namespace OneMonomialZero
variable {ι κ φ : Type} {m s k : ℕ} {τ : ι → ℝ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 清分母后证明幂恒等式。 -/
theorem mulEqEval {L : Type} (v : inrE fun _ : L => m + 1) : natBd p v * (p : ℝ) ^ m =
    (p : ℝ) ^ v.1.2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [natBd]
  field_simp
  ring
/-- 用归纳法证明幂恒等式。 -/
theorem inlInrEqDep_2 (a : ProjH fun _ : ArithCarrier ι φ s => m + 1) :
    idlEqP p (inlInr_3 (m + 1) k τ) a * (p : ℝ) ^ m = dep3 p (m + 1) k τ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [idlEqP, dep3]
  | add a b ha hb => rw [mLeAdd, add_mul, ha, hb, dep3, dep3, dep3, map_add, Nat.cast_add]
  | single v c =>
    have e : inlInr_3 (m + 1) k τ v.1.1 = inlInr_14 (m + 1) k τ v.1.1 := by
      rcases v.1.1 with l | l | l <;> simp [inlInr_3, inlInr_14]
    rw [SigDep.finsuppEqMul, dep3, Finsupp.weight_single, mul_assoc, mul_assoc, mulEqEval, e,
        smul_eq_mul]
    push_cast
    rfl
/-- 改写后证明属于submAux_141。 -/
theorem addIffInlInr {N : ℕ} {F : psIdl K fun _ : ArithCarrier ι φ s => m + 1} :
    F ∈ submAux_141 p K (m + 1) k τ N ↔ F ∈ smDep p _ K (inlInr_3 (m + 1) k τ) (N / (p : ℝ) ^ m) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine forall₂_congr fun a _ => ?_
  show dep3 p (m + 1) k τ a ≤ N ↔ idlEqP p _ a ≤ _
  rw [le_div_iff₀ hp, inlInrEqDep_2, Nat.cast_le]
/-- 改写后证明属于submAux_141。 -/
theorem succPosMemAdd {N : ℕ} {T : psIdl K fun _ : ArithCarrier ι φ s => m + 1} (h : T ∈ submAux_111 p K (m + 1) k τ N) :
    pNeTotalDegree K (m + 1) m.succ_pos T ∈ submAux_141 p K (m + 1) k τ N := by
  classical
  have key := (WVD.mvP14 K fun v : inrE (fun _ : ArithCarrier ι φ s => m + 1) =>
      ((inlInr_14 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).mvPEqMap2 (WVD.mvPMem _)
    (fun v => ((inlInr_14 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
    (fun v => pNeTotalDegree K (m + 1) m.succ_pos (X v)) N T (fun v _ => by
      rw [pNeTotalDegree, aeval_X]
      split_ifs
      · exact WVD.monotoneMvP _ (Int.natCast_nonneg _) (WVD.MulSubgroups.one _)
      · exact WVD.mvPMem2 _ v)
    fun a ha => by rw [WVD.finsupp2]; exact congrArg _ (h ha)
  intro a ha
  have e : aeval (fun v => pNeTotalDegree K (m + 1) m.succ_pos (X v)) T = pNeTotalDegree K (m + 1) m.succ_pos T :=
    DFunLike.congr_fun (algHom_ext fun v => aeval_X _ v) T
  have := WVD.mvPIffSupp.1 (e ▸ key) a ha
  rw [WVD.finsupp2] at this
  exact Int.ofNat_le.1 this
variable [Fintype κ] [DecidableEq κ]
/-- 由Finset.univ.map构造detNeZMod。 -/
def detNeZMod (κ : Type) [Fintype κ] : Finset (κ ⊕ κ) := Finset.univ.map Function.Embedding.inr
/-- 改写后证明属于smDep3。 -/
theorem aevalEqMemMul {x : ℝ} {B : psIdl K fun _ : κ => m + 1} (h : B ∈ smDep3 p _ K 1 1 ⊓ smDep p _ K 1 x) :
    ev K _ (fun i => aevalId p (fun _ : κ ⊕ κ => m + 1) K (.inl i) * aevalId p (fun _ : κ ⊕ κ => m + 1) K
        (.inr i)) B ∈
      smDep3 p _ K (valLtOne2 (detNeZMod κ)) 1 ⊓ smDep p _ K 1 ((2 : ℕ) * x) := by
  refine ⟨ContainsSpecialLinearNumberField.tensorProductMemAdjoin _ fun a ha => ?_, SigDep.depMemDep (fun _ => le_rfl) (fun i => ?_) h.2⟩
  · have hi : ∀ y : κ ⊕ κ, WVD.AnalyticAtH (dep10 (fun _ : κ ⊕ κ => m + 1) K (m + 1) (detNeZMod κ)
        (0 : Pt p _ K))
        (if y ∈ detNeZMod κ then -1 else 0) m (aevalId p (fun _ : κ ⊕ κ => m + 1) K y) := fun y => by
      have := depMem9 (dep := fun _ : κ ⊕ κ => m + 1) (K := K) (n := m + 1) (detNeZMod κ)
          (0 : Pt p _ K) y
        (Nat.lt_succ_self m)
      simpa [Pt.map] using this
    have h1 := SigDep.depMemSubmDep_5 (dep := fun _ : κ ⊕ κ => m + 1) (fun _ => le_rfl)
      (fun i => ((hi (.inl i)).mul (hi (.inr i))).ofeqA (by simp [detNeZMod])) a
    rw [depEqHom, AlgHom.id_apply] at h1
    exact depIffSupp3.2 fun b hb => (depIffSupp3.1 h.1 a ha).trans (depIffSupp3.1 h1 b hb)
  · exact ((depMem3 (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inl i) m).mul
      (depMem3 (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inr i) m)).ofeqA
          (by simp)
/-- 用归纳法证明所需的N存在。 -/
theorem evalEqEval {b : Pt p κ (psIdl K fun _ : ArithCarrier ι φ s => m + 1)}
    {r : Pt p (ArithCarrier_3 κ φ s) (psIdl K fun _ : ArithCarrier ι φ s => m + 1)} {e : κ → ℕ} {c : ℕ} (he : ∀ i, e i ≤ c)
    (hb : ∀ i, ∀ j < m + 1, (b i).coeff j ∈ submAux_141 p K (m + 1) k τ (m * p ^ j) ⊓
      restrictSupport K {a : ProjH (fun _ : ArithCarrier ι φ s => m + 1) | ∀ v, a v ≠ 0 → v.1.1 = evalIff5 ∧
          0 < v.1.2})
    (hr : ∀ i, ∀ j < m + 1, (r (.inl i)).coeff j ∈ submAux_111 p K (m + 1) k τ (e i * p ^ j))
    (a : ProjH fun _ : κ ⊕ κ => m + 1) :
    ∃ (N : ℕ) (β : psIdl K fun _ : ArithCarrier ι φ s => m + 1) (a' : ProjH fun _ : ArithCarrier_3 κ φ s => m + 1),
      ev K _ (Sum.elim b fun i => WittVector.map (pNeTotalDegree K (m + 1) m.succ_pos).toRingHom
          (r (.inl i))) (monomial a 1) =
        pNeTotalDegree K (m + 1) m.succ_pos (ev K _ r (monomial a' 1)) * β ∧
      ev K _ r (monomial a' 1) ∈ submAux_111 p K (m + 1) k τ N ∧ idlEqP p 1 a' = idlEqP p (valLtOne2 (detNeZMod κ)) a ∧
      (N : ℝ) ≤ c * idlEqP p 1 a * (p : ℝ) ^ m ∧
      β ∈ smDep p _ K (inlInr_3 (m + 1) k τ) (m * idlEqP p 1 a) ∧ β ∈ smDep p _ K 1 (m * idlEqP p 1 a) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have one : ∀ (ω : ArithCarrier ι φ s → ℝ) {x : ℝ}, 0 ≤ x →
      (1 : psIdl K fun _ : ArithCarrier ι φ s => m + 1) ∈ smDep p _ K ω x :=
    fun ω x hx => depBound_3 hx (by simpa using powDep (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0)
  have one' : ev K (fun _ : ArithCarrier_3 κ φ s => m + 1) r (monomial 0 1) ∈ submAux_111 p K (m + 1) k τ 0 :=
      fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1 : K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm : a ∈ AddSubmonoid.closure (Set.range fun v =>
      (Finsupp.single v 1 : ProjH fun _ : κ ⊕ κ => m + 1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [idlEqP], by simp [idlEqP], one _ (by simp [idlEqP]),
              one _ (by simp [idlEqP])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, e3A, e4, e5, e6⟩ := hx
    obtain ⟨N', β', a'', f1, f2, f3A, f4, f5, pairEq_2⟩ := hy
    have sp : ∀ {σ : Type} (u v : σ →₀ ℕ), (monomial (u + v) 1 : MvPolynomial σ K) =
        monomial u 1 * monomial v 1 :=
      fun u v => by rw [MvPolynomial.monomial_mul_monomial, one_mul]
    refine ⟨N + N', β * β', a' + a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp, sp, map_mul, map_mul, map_mul, e1, f1]
      ring
    · rw [sp, map_mul]
      intro z hz
      obtain ⟨u, hu, v, hvAux, rfl⟩ := suppEqAdd hz
      exact (map_add _ u v).trans (congrArg₂ (· + ·) (e2 hu) (f2 hvAux))
    · rw [mLeAdd, mLeAdd, e3A, f3A]
    · rw [mLeAdd, Nat.cast_add]
      linarith
    · rw [mLeAdd, mul_add]
      exact mulDep e5 f5
    · rw [mLeAdd, mul_add]
      exact mulDep e6 pairEq_2
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hd := mulEqEval (p := p) v
    have h0 := (valPos16 (p := p) v).le
    simp only [SigDep.finsuppEqMul v, Nat.cast_one, one_mul, Pi.one_apply]
    rw [show (monomial (Finsupp.single v 1) 1 : psIdl K fun _ : κ ⊕ κ => m + 1) = X v from rfl, depEqCoeff]
    generalize hvAux : natBd p v = d at hd h0
    obtain ⟨⟨i | i, j⟩, hj⟩ := v
    · have h1 := addIffInlInr.1 (hb i j hj).1
      rw [Nat.cast_mul, Nat.cast_pow, ← hd, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at h1
      refine ⟨0, (b i).coeff j, 0, by simp, one', by simp [idlEqP, valLtOne2, detNeZMod],
        by rw [Nat.cast_zero]; positivity, h1,
        depIffSupp.2 fun z hz => le_trans (le_of_eq ?_) (depIffSupp.1 h1 z hz)⟩
      simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [((hb i j hj).2 hz w (Finsupp.mem_support_iff.1 hw)).1]
      rfl
    · obtain ⟨w, hw⟩ : ∃ w : inrE fun _ : ArithCarrier_3 κ φ s => m + 1, w.1 = (.inl i, j) :=
          ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have vAddRingChar : ev K (fun _ : ArithCarrier_3 κ φ s => m + 1) r (monomial (Finsupp.single w 1) 1) =
          (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1 : psIdl K fun _ : ArithCarrier_3 κ φ s => m + 1) = X w from rfl,
            depEqCoeff, hw]
      refine ⟨e i * p ^ j, 1, Finsupp.single w 1, by rw [vAddRingChar, mul_one]; rfl, vAddRingChar ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [SigDep.finsuppEqMul, ← hvAux]
        simp [valLtOne2, detNeZMod, natBd, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)
end OneMonomialZero
open OneMonomialZero
end Arithmetic.E.IsPoslyHomog
end
end
noncomputable section
namespace Arithmetic.E.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial WVD
section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n k : ℕ) (τ : ι → ℝ)
/-- 由dep3构造depAevalIff。 -/
def depAevalIff (N : ℤ) : Set (ProjH (fun _ : ArithCarrier ι φ s => n)) :=
  {a | (dep3 p n k τ a : ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = evalIff5 ∧ 0 < v.1.2}
/-- 逐点定义该量。 -/
def restrictSupportToAddSubgroup : WVD.MulSubgroups (psIdl K (fun _ : ArithCarrier ι φ s => n)) where
  F N := (restrictSupport K (depAevalIff (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    classical
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
    intro a ha
    have h0 : a = 0 := by
      by_contra h
      exact (mem_support_iff.1 ha) (by rw [coeff_one, if_neg (Ne.symm h)])
    subst h0
    refine ⟨by simp [dep3], fun v hvAux => absurd rfl hvAux⟩
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff] at ha hb ⊢
    intro c hc
    obtain ⟨d, hd, e, he, rfl⟩ := suppEqAdd hc
    obtain ⟨hd1Core, hd2Core⟩ := ha hd
    obtain ⟨he1, he2Core⟩ := hb he
    refine ⟨?_, fun v hvAux => ?_⟩
    · have : dep3 p n k τ (d + e) = dep3 p n k τ d + dep3 p n k τ e := by
        unfold dep3; exact map_add _ d e
      rw [this]; push_cast; exact add_le_add hd1Core he1
    · rw [Finsupp.add_apply] at hvAux
      by_cases h : d v = 0
      · exact he2Core v (by rw [h, zero_add] at hvAux; exact hvAux)
      · exact hd2Core v h
variable {p K n k τ}
/-- 改写后证明属于x.support。 -/
theorem supportIff_6 {N : ℤ} {x : psIdl K (fun _ : ArithCarrier ι φ s => n)} :
    x ∈ (restrictSupportToAddSubgroup p K n k τ).F N ↔ ∀ a ∈ x.support,
        a ∈ depAevalIff (ι := ι) (φ := φ) (s := s) p n k τ N := by
  show x ∈ (restrictSupport K _).toAddSubgroup ↔ _
  rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
  exact ⟨fun h a ha => h ha, fun h a ha => h a ha⟩
/-- 改写后证明Monotone。 -/
theorem monotoneAux_49 : Monotone (restrictSupportToAddSubgroup (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy z hz
  rw [supportIff_6] at hz ⊢
  intro a ha
  exact ⟨(hz a ha).1.trans hxy, (hz a ha).2⟩
/-- 用反证法证明AnalyticAtH。 -/
theorem wittVectorMapIntCast (m : ℕ) (c : ℤ) :
    AnalyticAtH (restrictSupportToAddSubgroup (ι := ι) (φ := φ) (s := s) p K n k τ) 0 m
            (c : WittVector p (psIdl K (fun _ : ArithCarrier ι φ s => n))) := by
  have e : (c : WittVector p (psIdl K (fun _ : ArithCarrier ι φ s => n))) = coeffEqSupp p ℤ _ (c : WittVector p ℤ) := by
    rw [WVD.coeffEqSupp, map_intCast]
  classical
  rw [e]
  refine AnalyticAtH.coeffEqSupp (fun d => ?_) _
  rw [supportIff_6]
  intro a ha
  have hC : algebraMap ℤ (psIdl K (fun _ : ArithCarrier ι φ s => n)) d = C (d : K) := by
    rw [eq_intCast, ← map_intCast (C : K →+* psIdl K (fun _ : ArithCarrier ι φ s => n)) d]
  rw [hC] at ha
  have h0 : a = 0 := by
    by_contra h
    exact (mem_support_iff.1 ha) (by rw [coeff_C, if_neg (Ne.symm h)])
  subst h0
  exact ⟨by simp [dep3], fun v hvAux => absurd rfl hvAux⟩
/-- 用反证法证明AnalyticAtH。 -/
theorem wittVectorWittVector_3 (m : ℕ) : AnalyticAtH (restrictSupportToAddSubgroup (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m
    (wittVector_26 p K n) := by
  classical
  intro j _
  rw [wittVector_26, WittVector.coeff_mk]
  split_ifs with h
  · rw [supportIff_6]
    intro a ha
    have ha' : Finsupp.single (⟨(evalIff5, j), h.2⟩ : inrE (fun _ : ArithCarrier ι φ s => n)) 1 = a := by
      by_contra hNeA
      exact (mem_support_iff.1 ha) (by erw [coeff_X', if_neg hNeA])
    subst ha'
    refine ⟨?_, fun v hvAux => ?_⟩
    · unfold dep3
      erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [inlInr_14, evalIff5]
    · erw [Finsupp.single_apply] at hvAux
      split_ifs at hvAux with hv'
      · subst hv'; exact ⟨rfl, h.1⟩
      · exact absurd rfl hvAux
  · exact zero_mem _
/-- 由整数约束推出AnalyticAtH。 -/
theorem wittVectorUnfold_2 (m kkA : ℕ) :
    AnalyticAtH (restrictSupportToAddSubgroup (ι := ι) (φ := φ) (s := s) p K n k τ) ((n - 1 : ℕ) : ℤ) m (wittVector_5 p K n kkA) := by
  unfold wittVector_5
  refine AnalyticAtH.mprA fun i hi => ?_
  have hi' : (i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
    have := Finset.mem_range.1 hi; omega
  have hpowA := ((wittVectorWittVector_3 (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k)
      (τ := τ) m).pow i).mono
    monotoneAux_49 (δ := ((n - 1 : ℕ) : ℤ)) (by simpa using hi')
  exact ((wittVectorMapIntCast m _).mul hpowA).ofeqA (zero_add _)
end
/-- 改写后证明该结论。 -/
theorem leRflSupportIff : PrimeWittVectorCond_5 := by
  intro ι φ _ _ n s k τ p _ K _ kkA j hj
  have h := wittVectorUnfold_2 (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k)
      (τ := τ) j kkA j le_rfl
  rw [supportIff_6] at h
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · unfold submAux_141
    rw [mem_restrictSupport_iff]
    intro a ha
    have h1 := (h a ha).1
    show dep3 p n k τ a ≤ (n - 1) * p ^ j
    exact_mod_cast h1
  · rw [mem_restrictSupport_iff]
    intro a ha
    exact (h a ha).2
end Arithmetic.E.IsPoslyHomog
end
noncomputable section
namespace Arithmetic.E.IsPoslyHomog
open MvPolynomial
section
variable (p : ℕ) [Fact p.Prime]
/-- 按条件分段定义arithAux_79。 -/
def arithAux_79 (b : Fin 2) : Fin 2 × ℕ → ℕ := fun x => if x.1 = b then p ^ x.2 else 0
/-- 改写后证明该结论。 -/
theorem isWeightedHomogeneous_11 {σ : Type} (w : σ → ℕ) (f : MvPolynomial σ ℤ) (e i n : ℕ)
    (hi : i ≤ n)
    (hf : IsWeightedHomogeneous w f (e * p ^ i)) :
    IsWeightedHomogeneous w (C ((p : ℤ) ^ i) * f ^ p ^ (n - i)) (e * p ^ n) := by
  have h := (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul (hf.pow (p ^ (n - i)))
  convert h using 1
  rw [smul_eq_mul, zero_add, ← mul_assoc, mul_comm (p ^ (n - i)) e, mul_assoc, ← pow_add,
      Nat.sub_add_cancel hi]
/-- 由sum推出Finset.range。 -/
theorem isWeightedHomogeneousMemRange {σ : Type} (w : σ → ℕ) (f : ℕ → MvPolynomial σ ℤ) (e n : ℕ)
    (hf : ∀ i ≤ n, IsWeightedHomogeneous w (f i) (e * p ^ i)) :
    IsWeightedHomogeneous w (∑ i ∈ Finset.range (n + 1), C ((p : ℤ) ^ i) * f i ^ p ^ (n - i))
        (e * p ^ n) := by
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact isWeightedHomogeneous_11 p w (f i) e i n hi' (hf i hi')
/-- 化简后证明arithAux_79。 -/
theorem isWeightedHomogeneousEqPow (b c : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (arithAux_79 p b) (rename (Prod.mk c) (wittPolynomial p ℤ n))
      ((if c = b then 1 else 0) * p ^ n) := by
  have h := isWeightedHomogeneousMemRange p (arithAux_79 p b) (fun i => X (c, i))
      (if c = b then 1 else 0) n
    (fun i _ => by
      convert isWeightedHomogeneous_X ℤ (arithAux_79 p b) (c, i) using 1
      simp only [arithAux_79]
      split_ifs <;> simp)
  convert h using 1
  simp [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_mul, map_pow]
/-- 用归纳法证明arithAux_79。 -/
theorem isWeightedHomogeneousWittVector (b : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (arithAux_79 p b) (WittVector.wittMul p n) (p ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hprop : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      bind₁ (fun c => rename (Prod.mk c) (wittPolynomial p ℤ n))
          (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) :=
    wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) n
  have hL : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      ∑ i ∈ Finset.range (n + 1), C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i) := by
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, bind₁_C_right, map_pow (bind₁ _), bind₁_X_right]
  have hR : bind₁ (fun c => rename (Prod.mk c) (wittPolynomial p ℤ n))
      (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) =
      rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n) := by
    rw [map_mul, bind₁_X_right, bind₁_X_right]
  rw [hL, hR, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at hprop
  have hA := isWeightedHomogeneousEqPow p b 0 n
  have hB := isWeightedHomogeneousEqPow p b 1 n
  have hAB : IsWeightedHomogeneous (arithAux_79 p b)
      (rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n))
          (p ^ n) := by
    convert hA.mul hB using 1
    fin_cases b <;> simp
  have hS : IsWeightedHomogeneous (arithAux_79 p b)
      (∑ i ∈ Finset.range n, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i)) (p ^ n) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have := isWeightedHomogeneous_11 p (arithAux_79 p b) (WittVector.wittMul p i) 1 i n hi'.le
      (by rw [one_mul]; exact ih i hi')
    rwa [one_mul] at this
  have hT : IsWeightedHomogeneous (arithAux_79 p b) (C ((p : ℤ) ^ n) * WittVector.wittMul p n)
      (p ^ n) := by
    have heq : C ((p : ℤ) ^ n) * WittVector.wittMul p n =
        rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n) -
          ∑ i ∈ Finset.range n, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i) := by
      rw [← hprop]
      abel
    rw [heq, ← mem_weightedHomogeneousSubmodule] at *
    exact Submodule.sub_mem _ hAB hS
  intro m hm
  apply hT
  rw [coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hm
end
/-- 用反证法证明该结论。 -/
theorem hsuppWittVector_2 : PrimeWittVectorCond_7 := by
  intro p _ j a ha b
  have hsupp : ∀ x, a x ≠ 0 → x.2 < j + 1 := by
    intro x hx
    have hvAux : x ∈ (WittVector.wittMul p j).vars :=
      (mem_vars_iff_mem_support x).mpr ⟨a, ha, Finsupp.mem_support_iff.mpr hx⟩
    have := wittStructureInt_vars p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) j hvAux
    exact Finset.mem_range.mp (Finset.mem_product.mp this).2
  refine ⟨?_, fun i hi => ?_⟩
  · have hw := isWeightedHomogeneousWittVector p b j (mem_support_iff.mp ha)
    have hsub : a.support ⊆ Finset.univ ×ˢ Finset.range (j + 1) := fun x hx =>
      Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_range.mpr (hsupp x (Finsupp.mem_support_iff.mp hx))⟩
    rw [← hw, Finsupp.weight_apply,
      Finsupp.sum_of_support_subset a hsub (fun x c => c • arithAux_79 p b x)
          (fun _ _ => zero_smul _ _),
      Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases b <;> simp [arithAux_79, Fin.sum_univ_two]
  · by_contra h
    have := hsupp (b, i) h
    omega
end Arithmetic.E.IsPoslyHomog
end
end

/- P.M78305 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.HomogSquarefreeCond (submAux_78 submMaxBeta submAux_99 submAux_77 submMaxBeta_2 totalDegreeNatDegree cardAux submMaxBeta_4 submMaxBeta_3
  submAux_85 InjectiveMvPolyCond_2)
open Arithmetic.HomogSquarefreeCond.AlgA (PrimeCharPCond_14 PrimeDepCond PrimeDepCond_3 PrimeDepCond_9 depAux_2 cardAux_10
  supportFilter residualPow
  depSubm depAsSum)
open APF.PPM.RadicalEqProdPrimeFactorsRadical (ex mulMemBall)
namespace PrimeCharPCond_37
open RootSubPowCharPow PrimeCharPCond_22
section Free
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
variable (p K r m) in
/-- 由WittVector.map构造subringWittVector。 -/
def subringWittVector (u : inrE (arithAux_2 r m)) : Subring (WittVector p (psIdl K (arithAux_2 r m))) :=
  (WittVector.map (supported K {v : inrE (arithAux_2 r m) | v ≠ u}).val.toRingHom).range
/-- 用外延性验证属于subringWittVector。 -/
theorem coeffIff_15 {u : inrE (arithAux_2 r m)} {x : WittVector p (psIdl K (arithAux_2 r m))} :
    x ∈ subringWittVector p K r m u ↔ ∀ j, x.coeff j ∈ supported K {v : inrE (arithAux_2 r m) | v ≠ u} := by
  constructor
  · rintro ⟨x', rfl⟩ j
    rw [WittVector.map_coeff]
    exact (x'.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, ?_⟩
    ext j
    simp [WittVector.map_coeff]
/-- 由定义得不属于x.coeff。 -/
theorem uNotMemCoeff {u : inrE (arithAux_2 r m)} {x : WittVector p (psIdl K (arithAux_2 r m))}
    (hx : x ∈ subringWittVector p K r m u) (j : ℕ) : u ∉ (x.coeff j).vars := fun h => by
  have := mem_supported.1 (coeffIff_15.1 hx j) (Finset.mem_coe.2 h)
  exact this rfl
/-- 改写后证明属于subringWittVector。 -/
theorem wittVectorMembership_3 (u : inrE (arithAux_2 r m)) (c : WittVector p K) :
    WittVector.map (C : K →+* psIdl K (arithAux_2 r m)) c ∈ subringWittVector p K r m u :=
  coeffIff_15.2 fun j => by
    rw [WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _
/-- 改写后证明属于subringWittVector。 -/
theorem aevalEqMembership_11 {u : inrE (arithAux_2 r m)} {l : IhCases r} (hl : l ≠ u.1.1) :
    aevalId p (arithAux_2 r m) K l ∈ subringWittVector p K r m u :=
  coeffIff_15.2 fun j => by
    simp only [aevalId, WittVector.coeff_mk]
    split_ifs with h
    · exact (X_mem_supported (R := K)).2 fun he => hl (by rw [← he])
    · exact zero_mem _
/-- 改写后证明属于subringWittVector。 -/
theorem wittVectorMembership_4 {u : inrE (arithAux_2 r m)} {c : psIdl K (arithAux_2 r m)}
    (hc : c ∈ supported K {v : inrE (arithAux_2 r m) | v ≠ u}) :
        WittVector.teichmuller p c ∈ subringWittVector p K r m u :=
  ⟨WittVector.teichmuller p ⟨c, hc⟩, by rw [WittVector.map_teichmuller]; rfl⟩
/-- 用外延性验证所需的w存在。 -/
theorem wMembership_11 [CharP K p] (hInv : PrimeCharPCond_14) (y : WittVector p (psIdl K (arithAux_2 r m))) :
    ∃ w : WittVector p (psIdl K (arithAux_2 r m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      (∀ lam : ℝ, 0 ≤ lam → CoeffSubmDepCond p K r m 1 lam y → CoeffSubmDepCond p K r m 1 (m * lam) w) ∧
      ∀ u, y ∈ subringWittVector p K r m u → w ∈ subringWittVector p K r m u := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := hInv p K (arithAux_2 r m) m y
  refine ⟨WittVector.mk p fun j => if j ≤ m then w.coeff j else 0, ?_, ?_, ?_⟩
  · have ht : WittVector.truncate (m + 1)
        (WittVector.mk p fun j => if j ≤ m then w.coeff j else 0) =
        WittVector.truncate (m + 1) w := by
      ext i
      simp [WittVector.coeff_truncate, Nat.lt_succ_iff.mp i.2]
    rw [map_mul, ht, ← map_mul, h1]
  · intro lam hlam hy j hj
    simp only [WittVector.coeff_mk, hj, ↓reduceIte]
    exact h2 1 lam hlam (fun _ => zero_le_one) hy j hj
  · intro u hy
    refine coeffIff_15.2 fun j => ?_
    simp only [WittVector.coeff_mk]
    split_ifs with hj
    · refine mem_supported.2 fun v hvAux => ?_
      intro he
      exact h3 u (fun i _ => uNotMemCoeff hy i) j hj (he ▸ hvAux)
    · exact zero_mem _
end Free
section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
/-- 改写后证明属于smDep。 -/
theorem depMemSubmDep_3 (c : K) : (C c : psIdl K (arithAux_2 r m)) ∈ smDep p (arithAux_2 r m) K 1 0 := by
  classical
  refine depIffSupp.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]
    exact (map_zero (Finsupp.weight fun v : inrE (arithAux_2 r m) =>
        (1 : IhCases r → ℝ) v.1.1 * natBd p v)).le
  · exact absurd rfl ha
/-- 改写后证明aevalAevalEq恒等式。 -/
theorem wittVectorEq_67 {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    aevalAevalEq p K r m (mvPolyWittVector_4 p K r K' g₀ θ s₀ n₀ M) 1 =
      WittVector.map C n₀ * wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) -
        (∏ j, aevalId p (arithAux_2 r m) K (IhCases.zRange j) ^ ex r j) * aevalId p
            (arithAux_2 r m) K IhCases.sumSm2 := by
  rw [prodEqWittVector]
  simp [aevalAevalEq, mvPolyWittVector_4, mvPolyAux_33, eval₂_prod]
omit [Fact p.Prime] in
/-- 改写后证明幂恒等式。 -/
theorem grpOverEq_21 (G : ℕ) :
    grpOver p (arithAux_2 r m) K (mvPolyAux_93 K r) ^ G = ∏ j,
            grpOver_2 p K r m (IhCases.zRange j) ^ ((ex r j - 1) * G) := by
  rw [mvPolyAux_93, map_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, ← pow_mul]
  rfl
/-- 化简后证明grpOver恒等式。 -/
theorem grpOverEq_19 [CharP K p] {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    grpOver p (arithAux_2 r m) K (map (residualPow p K m) (mvPolyWittVector_4 p K r K' g₀ θ s₀ n₀ M 4)) =
      grpOver_2 p K r m IhCases.inlInr_9 * grpOver_2 p K r m IhCases.polynomialMvPoly_4 +
        grpOver_2 p K r m IhCases.inlInr_12 * grpOver_2 p K r m IhCases.valuationEqSubring - C (residualPow p K m M) := by
  simp [mvPolyWittVector_4, mvPolyAux_33, grpOver_2, MvPolynomial.algebraMap_eq]
/-- 改写后证明属于smDep。 -/
theorem grpOverMemSubmDep_13 {h : MvPolynomial (Fin 2) K} {n : ℕ} (hh : h.IsHomogeneous n) :
    grpOver p (arithAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) ∈ smDep p
            (arithAux_2 r m) K 1 n := by
  rw [h.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hw : d 0 + d 1 = n := by
    have := hh (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [aeval_monomial, map_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    AlgHom.commutes, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  refine depBound (mulDep (powDep (powOneMemSingletonMem 1 IhCases.polynomialMvPoly_4) (d 0))
    (powDep (powOneMemSingletonMem 1 IhCases.valuationEqSubring) (d 1))) ?_
  rw [← hw]
  simp
/-- 用归纳法证明属于smDep。 -/
theorem rMemSubmDep_2 {n : ℕ} (y : Fin n → IhCases r) (N : Fin n → ℕ) (S : Finset (Fin n))
    {γ : ℝ} :
    ∀ {Q R : psIdl K (arithAux_2 r m)}, Q ∈ smDep p (arithAux_2 r m) K 1 γ →
      Q = (∏ j ∈ S, grpOver_2 p K r m (y j) ^ N j) * R → R ∈ smDep p (arithAux_2 r m) K 1 γ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro Q R hQ h
    rw [Finset.prod_empty, one_mul] at h
    rwa [← h]
  | insert a S ha ih =>
    intro Q R hQ h
    rw [Finset.prod_insert ha, mul_assoc] at h
    have h' := primeCond_2 p K r m (y a) (N a) Q _ 1 γ h hQ
    refine ih (depBound h' ?_) rfl
    simp only [Pi.one_apply, mul_one]
    linarith [(Nat.cast_nonneg (N a) : (0 : ℝ) ≤ N a)]
end Algebra
/-- 由多项式不等式推出乘积的上界。 -/
theorem submLePow_10 {s l m e : ℕ} (he : 2 ≤ e) (hl : 5 * s + 2 ≤ l) :
    (((e - 1) * submAux_77 s l m : ℕ) : ℝ) ≤
      ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((e : ℝ) - 1) * l - s * e) - (e + m + 1) := by
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
  unfold submAux_77 submAux_26
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 * s + 1 ≤ l), show e + 2 - 1 =
      e + 1 by omega]
  push_cast
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_nonneg (mul_nonneg hs he0) (sq_nonneg ((m : ℝ) + 1)),
      mul_nonneg he0 (sq_nonneg (m : ℝ)),
    mul_nonneg he0 hm, sq_nonneg (m : ℝ)]
/-- 由多项式不等式推出幂的上界。 -/
theorem powBd218 {q r s l m κ : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * submMaxBeta q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * submMaxBeta_4 s l m ≤
        cardAux_10 q r s l m κ := by
  unfold cardAux_10
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  unfold cardAux
  have exp148 : 16 ≤ r ^ 4 := by
    have := Nat.pow_le_pow_left hr 4
    simpa using this
  have hr2Aux : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hq4 : q * 16 ≤ q * r ^ 4 := Nat.mul_le_mul_left q exp148
  have hr4 : r ^ 4 ≤ q * r ^ 4 := Nat.le_mul_of_pos_left _ hq
  have hA : 32 ≤ 100 * q * r ^ 4 := by nlinarith
  have hB : 16 * (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) ≤ 100 * q * r ^ 4 := by nlinarith
  have hle : submMaxBeta_4 s l m + submMaxBeta q s l m ≤
      submMaxBeta_2 q m + submMaxBeta_4 s l m + submMaxBeta q s l m + submMaxBeta_3 1 q s l m κ (1 + 1) := by omega
  calc (2 * submMaxBeta q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * submMaxBeta_4 s l m) * 16
      = 32 * submMaxBeta q s l m + 16 * (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * submMaxBeta_4 s l m := by ring
    _ ≤ 100 * q * r ^ 4 * submMaxBeta q s l m + 100 * q * r ^ 4 * submMaxBeta_4 s l m :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ hB)
    _ = 100 * q * r ^ 4 * (submMaxBeta_4 s l m + submMaxBeta q s l m) := by ring
    _ ≤ 100 * q * r ^ 4 * (submMaxBeta_2 q m + submMaxBeta_4 s l m + submMaxBeta q s l m + submMaxBeta_3 1 q s l m κ
        (1 + 1)) :=
        Nat.mul_le_mul_left _ hle
    _ = 100 * 1 * q * r ^ 4 * (submMaxBeta_2 q m + submMaxBeta_4 s l m + submMaxBeta q s l m + submMaxBeta_3 1 q s l m κ
        (1 + 1)) := by
        ring
/-- 用幂运算定义hcoeffHnorm。 -/
def hcoeffHnorm (q r m : ℕ) : ℝ := (m + 1) * q + q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1 + m * q
end PrimeCharPCond_37
open PrimeCharPCond_37 PrimeCharPCond_22 RootSubPowCharPow in
/-- 分情形证明PrimeCharPCond_37。 -/
theorem hRootZeroLeOne : PrimeCharPCond_37 := by
  intro hInv hW hRoot finrankLog_3 clsAux_10 overAux_24 q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀
      hn₀ hM P N₀
    hP hhom
  classical
  by_cases hP0 : P = 0
  · simp [hP0]
  have hω : ∀ l : IhCases r, (0 : ℝ) ≤ (1 : IhCases r → ℝ) l := fun _ => zero_le_one
  have hU : ∀ l : IhCases r, CoeffSubmDepCond p K r m 1 1 (aevalId p (arithAux_2 r m) K l) :=
      fun l => CoeffSubmDepCond.aevalId hW hω l
  have hPdeg : P ∈ smDep p _ K 1 ((totalDegreeNatDegree s l m : ℕ) : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + s))) = ((totalDegreeNatDegree s l m : ℕ) : ℝ) := by
      unfold totalDegreeNatDegree submAux_26
      push_cast
      ring
    rwa [he] at h
  have hframe : ∀ v (e : ℕ), 1 ≤ e → e ≤ r ^ 2 →
      P ∈ submAux_85 p K m (θ v) e (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((e : ℝ) - 1) * l - s * e)) := by
    intro v e h1 h2
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h v e h1 h2
  have hN : N₀ ≤ p ^ m * totalDegreeNatDegree s l m := (powBoundAux_138 hhom).2 _ hP0 hPdeg
  have hKBoundEq := kBound hq hr hk
  have hValueEqZero_19 : (totalDegreeNatDegree s l m : ℝ) ≤ k := by exact_mod_cast hKBoundEq
  have hD1 : 1 ≤ totalDegreeNatDegree s l m := by
    unfold totalDegreeNatDegree submAux_26
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by positivity)) (by omega)
  have hk1Aux : 1 ≤ k := hD1.trans hKBoundEq
  have hq0Aux : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hD0 : (0 : ℝ) ≤ totalDegreeNatDegree s l m := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ ((r : ℝ) ^ 2 + 1) * r ^ 2 := by positivity
  have hValueNonneg_23 : 0 ≤ hcoeffHnorm q r m := by unfold hcoeffHnorm; positivity
  obtain ⟨c', hc'⟩ : ∃ c' : WittVector p K, c' * n₀ = 1 := ⟨↑hn₀.unit⁻¹, IsUnit.val_inv_mul hn₀⟩
  obtain ⟨PpCore, hPp⟩ : ∃ PpCore : WittVector p (psIdl K (arithAux_2 r m)),
      PpCore = ∏ j, aevalId p (arithAux_2 r m) K (IhCases.zRange j) ^ ex r j := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : WittVector p (psIdl K (arithAux_2 r m)),
      Y = WittVector.map C c' * PpCore * aevalId p (arithAux_2 r m) K IhCases.sumSm2 := ⟨_, rfl⟩
  have hsplit : wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C c' * aevalAevalEq p K r m
          (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M) 1 + Y := by
    have h1 : WittVector.map (C : K →+* psIdl K (arithAux_2 r m)) c' * WittVector.map C n₀ = 1 := by
      rw [← map_mul, hc', map_one]
    rw [wittVectorEq_67, hY, hPp]
    linear_combination (-wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) * h1
  have hlinAux : ∀ t : WittVector p K, CoeffSubmDepCond p K r m 1 1
      (aevalId p (arithAux_2 r m) K IhCases.valuationEqSubring - WittVector.map C t * aevalId p
          (arithAux_2 r m) K IhCases.polynomialMvPoly_4) := fun t => by
    have h := (hU IhCases.valuationEqSubring).midFldGt hW hω zero_le_one (by norm_num)
      ((CoeffSubmDepCond.const hW hω t).mul hW hω le_rfl zero_le_one (hU IhCases.polynomialMvPoly_4))
    exact h.mono (by norm_num)
  have hy : ∀ v, CoeffSubmDepCond p K r m 1 q (wittVector_14 p K r m g₀ θ v) := fun v => by
    have h := (CoeffSubmDepCond.const (r := r) (m := m) hW hω g₀).mul hW hω le_rfl
      (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
      (CoeffSubmDepCond.inlMemInr hW hω zero_le_one (Finset.univ.erase v)
          (fun w => aevalId p (arithAux_2 r m) K IhCases.valuationEqSubring -
        WittVector.map C (θ w) * aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4) fun w _ => hlinAux (θ w))
    unfold wittVector_14
    refine h.mono ?_
    rw [zero_add, mul_one, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
        Fintype.card_fin]
    exact_mod_cast Nat.sub_le q 1
  have hfW : CoeffSubmDepCond p K r m 1 q (wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) := by
    rw [prodEqWittVector]
    refine ((CoeffSubmDepCond.const hW hω g₀).mul hW hω le_rfl (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
      (CoeffSubmDepCond.inlMemInr hW hω zero_le_one Finset.univ (fun u => aevalId p (arithAux_2 r m) K IhCases.valuationEqSubring -
        WittVector.map C (θ u) * aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4) fun u _ =>
            hlinAux (θ u))).mono (le_of_eq ?_)
    simp
  have hPowEqBy_118 : CoeffSubmDepCond p K r m 1 (((r : ℝ) ^ 2 + 1) * r ^ 2) PpCore := by
    rw [hPp]
    have h := CoeffSubmDepCond.inlMemInr (p := p) (K := K) (r := r) (m := m) hW hω
        (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 2)
      Finset.univ (fun j => aevalId p (arithAux_2 r m) K (IhCases.zRange j) ^ ex r j) fun j _ =>
        ((hU _).pow hW hω zero_le_one (ex r j)).mono (by
          rw [mul_one]
          exact_mod_cast (mulMemBall (by omega) j).2)
    refine h.mono (le_of_eq ?_)
    simp
  have hLocGt : CoeffSubmDepCond p K r m 1 (((r : ℝ) ^ 2 + 1) * r ^ 2 + 1) Y := by
    rw [hY]
    refine (((CoeffSubmDepCond.const hW hω c').mul hW hω le_rfl hS0 hPowEqBy_118).mul hW hω
        (by positivity) zero_le_one
      (hU IhCases.sumSm2)).mono (le_of_eq ?_)
    ring
  have hrel : CoeffSubmDepCond p K r m 1 (q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1)
      (aevalAevalEq p K r m (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M) 1) := by
    rw [wittVectorEq_67, ← hPp]
    refine (((CoeffSubmDepCond.const hW hω n₀).mul hW hω le_rfl hq0Aux hfW).midFldGt hW hω (by positivity)
        (by positivity)
      (hPowEqBy_118.mul hW hω hS0 zero_le_one (hU IhCases.sumSm2))).mono ?_
    exact max_le (by linarith) (by linarith)
  choose w hw1 hw2Core hPowEq_11 using fun v => wMembership_11 (r := r) (m := m) hInv
      (wittVector_14 p K r m g₀ θ v)
  have hWittVectorEq_5 : ∀ v j, wittVector_14 p K r m g₀ θ v ∈ subringWittVector p K r m
      (PrimeCond_4.bottomCore r m (IhCases.zRange j)) :=
    fun v j => Subring.mul_mem _ (wittVectorMembership_3 _ g₀)
        (Subring.prod_mem _ fun u _ => Subring.sub_mem _
      (aevalEqMembership_11 (by intro h; cases h))
          (Subring.mul_mem _ (wittVectorMembership_3 _ _) (aevalEqMembership_11 (by intro h; cases h))))
  have oneLeExpExp : ∀ v, ∃ R, R ∈ smDep p (arithAux_2 r m) K 1
      ((((m : ℝ) + 1) * q + hcoeffHnorm q r m) * totalDegreeNatDegree s l m) ∧
      (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m)) * ev K _
          (aevalEq_29 p K r m) P -
          grpOver p (arithAux_2 r m) K (mvPolyAux_93 K r) ^ submAux_77 s l m * R ∈
        submAux_76 p K r m k (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M) *
          smDep p (arithAux_2 r m) K 1 ((hcoeffHnorm q r m + m * q + (m + 1) * q) * totalDegreeNatDegree s l m) := by
    intro v
    have hLamNonneg_2 : (0 : ℝ) ≤ ((m : ℝ) + 1) * q := by positivity
    have hc : (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        smDep p (arithAux_2 r m) K 1 (((m : ℝ) + 1) * q / p ^ m) := by
      have := powDep (hy v).hahnEqPS (m + 1)
      rw [mul_div_assoc]
      push_cast at this
      exact this
    have hL := ((CoeffSubmDepCond.lamVec hW hω hLamNonneg_2 hc).mul hW hω hLamNonneg_2 zero_le_one (hU IhCases.polynomialMvPoly_4)).mono
      (show ((m : ℝ) + 1) * q + 1 ≤ hcoeffHnorm q r m by unfold hcoeffHnorm; nlinarith)
    have hwc : CoeffSubmDepCond p K r m 1 (m * q) (w v) := hw2Core v q hq0Aux (hy v)
    have hMulEqAevalEq := hLocGt.mul hW hω (by positivity) (by positivity) hwc
    have hX2 := (((CoeffSubmDepCond.const hW hω (θ v)).mul hW hω le_rfl hValueNonneg_23 hL).add hW hω (by linarith)
        (by positivity)
      hMulEqAevalEq).mono (max_le (by linarith) (by unfold hcoeffHnorm; nlinarith))
    have hE2Core := (((CoeffSubmDepCond.const hW hω c').mul hW hω le_rfl (by positivity) hrel).mul hW hω
        (by positivity)
      (by positivity) hwc).mono (show 0 + (q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1) + m * q ≤
          hcoeffHnorm q r m by
        unfold hcoeffHnorm; nlinarith)
    have h1 := hRoot p K r m k q g₀ θ v (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M) 1 c' Y
        (w v) P N₀
      (totalDegreeNatDegree s l m) (hcoeffHnorm q r m) (m * q) (hw1 v) hsplit hhom hN hValueEqZero_19 hValueNonneg_23
          (by positivity) hL hX2 hwc
    have hcF : ∀ j, (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        supported K {x : inrE (arithAux_2 r m) | x ≠ PrimeCond_4.bottomCore r m (IhCases.zRange j)} := fun j =>
      Subalgebra.pow_mem _ (coeffIff_15.1 (hWittVectorEq_5 v j) 0) _
    have hLF : ∀ j, WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4 ∈ subringWittVector p K r m
                (PrimeCond_4.bottomCore r m (IhCases.zRange j)) := fun j =>
      Subring.mul_mem _ (wittVectorMembership_4 (hcF j)) (aevalEqMembership_11 (by intro h; cases h))
    generalize WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
      aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4 = L at h1 hL hX2 hLF
    generalize WittVector.map C c' * aevalAevalEq p K r m
        (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M) 1 *
      w v = E at h1 hE2Core
    have hlowAux := depSubm p K (arithAux_2 r m) m 1 P
        ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E]
      (hcoeffHnorm q r m) (totalDegreeNatDegree s l m) hValueNonneg_23 hω (fun i j hj => by
        fin_cases i
        · exact ⟨hL j hj, by simp⟩
        · exact ⟨hX2 j hj, hE2Core j hj⟩) hPdeg
    have hdivAux : ∀ j, ∃ R, supportFilter p K m P ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E] =
        grpOver_2 p K r m (IhCases.zRange j) ^ ((ex r j - 1) * submAux_77 s l m) * R := by
      intro j
      by_cases he : ex r j ≤ 1
      · exact ⟨_, by rw [Nat.sub_eq_zero_of_le he, zero_mul, pow_zero, one_mul]⟩
      replace he : 2 ≤ ex r j := by omega
      have hMulEqAevalEq_2 : Y * w v = aevalId p (arithAux_2 r m) K (IhCases.zRange j) ^ ex r j *
          (WittVector.map C c' * (∏ j' ∈ Finset.univ.erase j,
              aevalId p (arithAux_2 r m) K (IhCases.zRange j') ^ ex r j') *
            aevalId p (arithAux_2 r m) K IhCases.sumSm2 * w v) := by
        rw [hY, hPp, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        ring
      rw [hMulEqAevalEq_2]
      have independentAux_3 : WittVector.map C c' * (∏ j' ∈ Finset.univ.erase j,
          aevalId p (arithAux_2 r m) K (IhCases.zRange j') ^ ex r j') *
          aevalId p (arithAux_2 r m) K IhCases.sumSm2 * w v ∈ subringWittVector p K r m
                  (PrimeCond_4.bottomCore r m (IhCases.zRange j)) :=
        Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (wittVectorMembership_3 _ c')
        (Subring.prod_mem _ fun j' hj' => Subring.pow_mem _ (aevalEqMembership_11 (by
          intro h
          exact Finset.ne_of_mem_erase hj' (Sum.inr_injective h))) _))
        (aevalEqMembership_11 (by intro h; cases h))) (hPowEq_11 v _ (hWittVectorEq_5 v j))
      exact finrankLog_3 p K r m (θ v) (ex r j) _ P (IhCases.zRange j) _ _ _ _
        (hframe v (ex r j) (mulMemBall (by omega) j).1 (mulMemBall (by omega) j).2) (submLePow_10 he hl)
        fun i _ => ⟨uNotMemCoeff (hLF j) i, uNotMemCoeff independentAux_3 i⟩
    generalize supportFilter p K m P ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E] = Q at h1 hlowAux hdivAux
    obtain ⟨R', hR'⟩ := clsAux_10 p K r m (r ^ 2 + 1) (fun j => IhCases.zRange j)
        (fun j => (ex r j - 1) * submAux_77 s l m)
      Q (fun a b h => Sum.inr_injective h) hdivAux
    have hUnivEq_3 := rMemSubmDep_2 _ _ Finset.univ hlowAux hR'
    refine ⟨((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * R',
      depBound (mulDep (powDep hc _) hUnivEq_3) ?_, ?_⟩
    · have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
      have hE : ((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * totalDegreeNatDegree s l m := by
        exact_mod_cast Nat.sub_le _ _
      have h2 : ((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) * (((m : ℝ) + 1) * q / p ^ m) ≤
          ((m : ℝ) + 1) * q * totalDegreeNatDegree s l m :=
        calc _ ≤ ((p : ℝ) ^ m * totalDegreeNatDegree s l m) * (((m : ℝ) + 1) * q / p ^ m) :=
              mul_le_mul_of_nonneg_right hE (by positivity)
          _ = ((m : ℝ) + 1) * q * totalDegreeNatDegree s l m := by field_simp
      nlinarith
    · rw [show grpOver p (arithAux_2 r m) K (mvPolyAux_93 K r) ^ submAux_77 s l m *
          (((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * R') =
          ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * Q by
        rw [hR', grpOverEq_21]
        ring]
      exact h1
  choose R hDegreeLeMul hNsmulMemEq using oneLeExpExp
  have hg' : residualPow p K m g₀ ≠ 0 := (hg₀.map (residualPow p K m)).ne_zero
  have hIcoMem : Function.Injective fun v => residualPow p K m (θ v) :=
      fun a b h => hθ (iterateFrobenius_inj K p m h)
  have hLinearIndependent : 2 * (submMaxBeta q s l m : ℝ) + 2 * (hcoeffHnorm q r m + (m + 1) * q) * totalDegreeNatDegree s l m ≤
      cardAux_10 q r s l m κ := by
    have h : ((2 * submMaxBeta q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * submMaxBeta_4 s l m : ℕ) : ℝ) ≤
        cardAux_10 q r s l m κ := by exact_mod_cast powBd218 (s := s) (l := l) (m := m) (κ := κ) hq hr
    have hC : (submMaxBeta_4 s l m : ℝ) = (m + 1) * totalDegreeNatDegree s l m := by
      unfold submMaxBeta_4
      push_cast
      ring
    push_cast at h
    rw [hC] at h
    unfold hcoeffHnorm
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith [mul_nonneg (mul_nonneg hq0Aux (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)) hD0,
      mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ) ^ 4 + 2 * r ^ 2 + 2) hm0) hD0]
  have realAux_47 : 1 ≤ hcoeffHnorm q r m := by
    unfold hcoeffHnorm
    nlinarith [mul_nonneg hm0 hq0Aux]
  have hK0 : (0 : ℝ) ≤ submMaxBeta q s l m := Nat.cast_nonneg _
  set Z := (Submodule.span K {grpOver p (arithAux_2 r m) K (mvPolyAux_93 K r) ^ submAux_77 s l m} ⊔
    submAux_76 p K r m k (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M)) *
      smDep p (arithAux_2 r m) K 1 (cardAux_10 q r s l m κ : ℝ) with hZImpl
  have hIZ : ∀ {x : psIdl K (arithAux_2 r m)} {γ : ℝ}, γ ≤ cardAux_10 q r s l m κ →
      x ∈ submAux_76 p K r m k (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M) * smDep p
          (arithAux_2 r m) K 1 γ →
        x ∈ Z := fun hγ hx =>
    SetLike.le_def.1 (mul_le_mul' le_sup_right fun y hy => depBound hy hγ) hx
  have hXMemSubmDep_2 : ∀ {x : psIdl K (arithAux_2 r m)} {γ : ℝ}, γ ≤ cardAux_10 q r s l m κ →
      x ∈ smDep p (arithAux_2 r m) K 1 γ →
      grpOver p (arithAux_2 r m) K (mvPolyAux_93 K r) ^ submAux_77 s l m * x ∈ Z := fun hγ hx =>
    Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
        (depBound hx hγ)
  have hSphereMembership_4 : ev K _ (aevalEq_29 p K r m) P ∈ smDep p (arithAux_2 r m) K 1 (totalDegreeNatDegree s l m) := by
    have h := depAsSum p K (arithAux_2 r m) m 1 2 (aevalEq_29 p K r m) 1
        (totalDegreeNatDegree s l m) P zero_le_one hω
      (fun i j hj => by
        fin_cases i
        · simpa [aevalEq_29] using hU IhCases.polynomialMvPoly_4 j hj
        · simpa [aevalEq_29] using hU IhCases.valuationEqSubring j hj) hPdeg
    rwa [one_mul] at h
  have hmono : ∀ i ≤ submMaxBeta q s l m, (grpOver_2 p K r m IhCases.inlInr_9 ^ i *
      grpOver_2 p K r m IhCases.inlInr_12 ^ (submMaxBeta q s l m - i)) *
        (grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ i * grpOver_2 p K r m IhCases.valuationEqSubring ^ (submMaxBeta q s l m - i)) *
          ev K _ (aevalEq_29 p K r m) P ∈ Z := by
    intro i hi
    obtain ⟨hh, permAux_12, hsum⟩ := overAux_24 K q (submMaxBeta_4 s l m) (submMaxBeta q s l m) (residualPow p K m g₀)
      (fun v => residualPow p K m (θ v)) hq hg' hIcoMem (mulBoundAux_58 hl)
          (X 0 ^ i * X 1 ^ (submMaxBeta q s l m - i)) (by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul
            (isHomogeneous_X_pow (1 : Fin 2) (submMaxBeta q s l m - i))
        rwa [Nat.add_sub_cancel' hi] at this)
    have hEq34 : grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ i * grpOver_2 p K r m IhCases.valuationEqSubring ^ (submMaxBeta q s l m - i) =
        ∑ v, grpOver p (arithAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) *
          (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m)) := by
      have h := congrArg (fun f => grpOver p (arithAux_2 r m) K
          (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] f)) hsum
      simp only [map_pow, map_sum, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          grpOverEqWittVector] at h
      rw [grpOver_2, grpOver_2, h]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← pow_mul, submMaxBeta_4]
    have hμ : grpOver_2 p K r m IhCases.inlInr_9 ^ i * grpOver_2 p K r m
        IhCases.inlInr_12 ^ (submMaxBeta q s l m - i) ∈
        smDep p (arithAux_2 r m) K 1 (submMaxBeta q s l m) := by
      refine depBound (mulDep (powDep (powOneMemSingletonMem 1 IhCases.inlInr_9) i)
        (powDep (powOneMemSingletonMem 1 IhCases.inlInr_12) _)) (le_of_eq ?_)
      simp [Nat.cast_sub hi]
    rw [hEq34, Finset.mul_sum, Finset.sum_mul]
    refine Z.sum_mem fun v _ => ?_
    have hhv := grpOverMemSubmDep_13 (p := p) (r := r) (m := m) (permAux_12 v)
    have hGrpOverMembership : grpOver p (arithAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) ∈
        smDep p (arithAux_2 r m) K 1 (submMaxBeta q s l m) :=
      depBound hhv (by exact_mod_cast Nat.sub_le _ _)
    rw [show (grpOver_2 p K r m IhCases.inlInr_9 ^ i * grpOver_2 p K r m
        IhCases.inlInr_12 ^ (submMaxBeta q s l m - i)) *
        (grpOver p (arithAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) *
          (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m))) *
            ev K _ (aevalEq_29 p K r m) P =
        grpOver p (arithAux_2 r m) K (mvPolyAux_93 K r) ^ submAux_77 s l m *
          ((grpOver_2 p K r m IhCases.inlInr_9 ^ i * grpOver_2 p K r m
              IhCases.inlInr_12 ^ (submMaxBeta q s l m - i)) *
            grpOver p (arithAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) * R v) +
        (grpOver p (arithAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) *
          (grpOver_2 p K r m IhCases.inlInr_9 ^ i * grpOver_2 p K r m
              IhCases.inlInr_12 ^ (submMaxBeta q s l m - i))) *
          ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m)) *
              ev K _ (aevalEq_29 p K r m) P -
            grpOver p (arithAux_2 r m) K (mvPolyAux_93 K r) ^ submAux_77 s l m * R v) by ring]
    refine Z.add_mem (hXMemSubmDep_2 ?_ (mulDep (mulDep hμ hGrpOverMembership) (hDegreeLeMul v)))
        (hIZ ?_ (mulMemAdd_5 (hNsmulMemEq v) (mulDep hGrpOverMembership hμ)))
    · nlinarith [mul_nonneg (add_nonneg hValueNonneg_23 (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * q)) hD0]
    · nlinarith [mul_nonneg (add_nonneg hValueNonneg_23 (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * q)) hD0,
        mul_nonneg (by unfold hcoeffHnorm; nlinarith : (0 : ℝ) ≤
                         hcoeffHnorm q r m + q - m * q + (m + 1) * q) hD0]
  obtain ⟨FrameH, hLbCore⟩ : ∃ FrameH : psIdl K (arithAux_2 r m), FrameH =
      grpOver_2 p K r m IhCases.inlInr_9 * grpOver_2 p K r m IhCases.polynomialMvPoly_4 +
      grpOver_2 p K r m IhCases.inlInr_12 * grpOver_2 p K r m IhCases.valuationEqSubring := ⟨_, rfl⟩
  have hLK : FrameH ^ submMaxBeta q s l m * ev K _ (aevalEq_29 p K r m) P ∈ Z := by
    rw [hLbCore, add_pow, Finset.sum_mul]
    refine Z.sum_mem fun i hi => ?_
    have hi' : i ≤ submMaxBeta q s l m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show (grpOver_2 p K r m IhCases.inlInr_9 * grpOver_2 p K r m IhCases.polynomialMvPoly_4) ^ i *
        (grpOver_2 p K r m IhCases.inlInr_12 * grpOver_2 p K r m IhCases.valuationEqSubring) ^ (submMaxBeta q s l m - i) *
          ((submMaxBeta q s l m).choose i : psIdl K (arithAux_2 r m)) * ev K _ (aevalEq_29 p K r m) P =
        (submMaxBeta q s l m).choose i • ((grpOver_2 p K r m IhCases.inlInr_9 ^ i *
          grpOver_2 p K r m IhCases.inlInr_12 ^ (submMaxBeta q s l m - i)) *
            (grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ i * grpOver_2 p K r m IhCases.valuationEqSubring ^ (submMaxBeta q s l m - i)) *
              ev K _ (aevalEq_29 p K r m) P) by rw [nsmul_eq_mul]; ring]
    exact nsmul_mem (hmono i hi') _
  have h4 : FrameH - C (residualPow p K m M) ∈ submAux_76 p K r m k
      (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M) := by
    rw [hLbCore, ← grpOverEq_19]
    exact haveICharP p K r m k _ 4 hk1Aux
  have hSubmDepEqBy_7 : FrameH ∈ smDep p (arithAux_2 r m) K 1 2 := by
    rw [hLbCore]
    refine add_mem (depBound (mulDep (powOneMemSingletonMem 1 _) (powOneMemSingletonMem 1 _)) ?_)
      (depBound (mulDep (powOneMemSingletonMem 1 _) (powOneMemSingletonMem 1 _)) ?_) <;> norm_num
  have hgeom : (∑ i ∈ Finset.range (submMaxBeta q s l m),
      FrameH ^ i * C (residualPow p K m M) ^ (submMaxBeta q s l m - 1 - i)) ∈
      smDep p (arithAux_2 r m) K 1 (2 * submMaxBeta q s l m) := by
    refine Submodule.sum_mem _ fun i hi =>
        depBound (mulDep (powDep hSubmDepEqBy_7 i) (powDep (depMemSubmDep_3 _) _)) ?_
    have : (i : ℝ) ≤ submMaxBeta q s l m := by exact_mod_cast (Finset.mem_range.1 hi).le
    rw [mul_zero, add_zero]
    linarith
  have hCt : C (residualPow p K m M) ^ submMaxBeta q s l m * ev K _ (aevalEq_29 p K r m) P ∈ Z := by
    rw [show C (residualPow p K m M) ^ submMaxBeta q s l m * ev K _ (aevalEq_29 p K r m) P =
        FrameH ^ submMaxBeta q s l m * ev K _ (aevalEq_29 p K r m) P - (FrameH - C (residualPow p K m M)) *
          ((∑ i ∈ Finset.range (submMaxBeta q s l m),
              FrameH ^ i * C (residualPow p K m M) ^ (submMaxBeta q s l m - 1 - i)) *
            ev K _ (aevalEq_29 p K r m) P) by
      linear_combination (ev K _ (aevalEq_29 p K r m) P) *
          (geom_sum₂_mul FrameH (C (residualPow p K m M)) (submMaxBeta q s l m))]
    refine Z.sub_mem hLK (hIZ ?_ (Submodule.mul_mem_mul h4 (mulDep hgeom hSphereMembership_4)))
    nlinarith [mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ 2 * (hcoeffHnorm q r m + (m + 1) * q) by nlinarith) hD0]
  have htMCore : residualPow p K m M ^ submMaxBeta q s l m ≠ 0 := pow_ne_zero _ (hM.map (residualPow p K m)).ne_zero
  rw [show ev K _ (aevalEq_29 p K r m) P = (residualPow p K m M ^ submMaxBeta q s l m)⁻¹ •
      (C (residualPow p K m M) ^ submMaxBeta q s l m * ev K _ (aevalEq_29 p K r m) P) by
    rw [← C_pow, C_mul', inv_smul_smul₀ htMCore]]
  exact Z.smul_mem _ hCt
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
end

/- P.M03998 -/
/- 处理正特征下消元的系数界。 -/
section
namespace Arithmetic.V
open Arithmetic.submoduleMatrix.ConstSaturation in
/-- 由denNum推出该结论。 -/
theorem arithSubmMatrix : Arithmetic.submoduleMatrix.RationalPointAux.BallEtaleSizedIteratesData :=
  denNum (primeCharP_10 arithSubmMatrix_11 castPosOut_2 systemAux hjDep
      denNum_5
    arithSubmMatrix_12 denNum_6 denNum_3 denNum_4 denNum_7) primeCharP_9
        primeCharP_8
    primeCharP_2 clear
end Arithmetic.V
end
