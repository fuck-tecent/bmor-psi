import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.SuccessiveDistances
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.GaussianLimits4
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldVanishing
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.LatticeRules

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：依据第十三项目的原证明和可读版重排依赖，迁移至 4.36.0 并补充中文说明。
-/

/-! 通过积分基和加权齐次化，把二元型的估计推广到任意次数的数域。 在闵可夫斯基空间中控制分母，并把数域次数和判别式的贡献分开估计。 由二元齐次型各系数的共轭绝对值控制取值的大小与理想范数。 -/

/- P.M38878 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]

def inlInr_3 (n k : ℕ) (τ : ι → ℝ) : ArithCarrier ι φ s → ℝ
  | Sum.inl l => zilberHeights n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def tendstoAtTop (n : ℕ) (hn : 0 < n) : inrE (fun _ : ArithCarrier ι φ s => n) := ⟨(evalIff5, 0), hn⟩

def inlInr_14 (n k : ℕ) (τ : ι → ℝ) : ArithCarrier ι φ s → ℕ
  | Sum.inl l => zilberHeights n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def dep3 (n k : ℕ) (τ : ι → ℝ) (a : ProjH (fun _ : ArithCarrier ι φ s => n)) : ℕ :=
  Finsupp.weight (fun v : inrE (fun _ : ArithCarrier ι φ s => n) => inlInr_14 n k τ v.1.1 * p ^ v.1.2) a

def BinFm (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ) (F : psIdl K (fun _ : ArithCarrier ι φ s => n)) :
    psIdl K (fun _ : ArithCarrier ι φ s => n) :=
  ∑ a ∈ F.support, monomial (a + Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ a)) (F.coeff a)

def supportMonom_2 (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (F : psIdl K (fun _ : ArithCarrier ι φ s => n)) :
    psIdl K (fun _ : ArithCarrier ι φ s => n) :=
  BinFm p K n k hn τ (p ^ (n - 1) * E) F

def wittVector_26 (n : ℕ) : WittVector p (psIdl K (fun _ : ArithCarrier ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(evalIff5, j), h.2⟩ else 0

def wittVector_5 (n kkA : ℕ) : WittVector p (psIdl K (fun _ : ArithCarrier ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((kkA + i - 1).choose i : ℤ) : ℤ) : WittVector p _) * wittVector_26
      (ι := ι) (φ := φ) (s := s) p K n ^ i

def aevalEqInl_3 (n k : ℕ) (τ : ι → ℝ) : psIdl K (fun _ : ι => n) →ₐ[K] psIdl K (fun _ : ArithCarrier ι φ s => n) :=
  ev K (fun _ : ι => n) (fun l => aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l) * wittVector_5 p K n
      (zilberHeights n k τ l))

def arithmeticAux_15 (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(mvPolySupport n k : ℝ) * γ j⌉₊ + n * k

def subfieldAux_33 (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) : ℕ → φ → psIdl (ResGeo.PFC p) fun _ :
    ι => n :=
  fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f
def subfieldAux_16 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    Pt p (ArithCarrier_3 κ φ s) (psIdl (ResGeo.PFC p) fun _ : ArithCarrier ι φ s => n) :=
  fun i => aeval (aevalId p (fun _ : ArithCarrier ι φ s => n) (ResGeo.PFC p)) (mvPolyAux_53 n k τ ρ u i)
def subfieldAux_30 (n : ℕ) (g : ℕ → φ → ℕ) : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ArithCarrier ι φ s => n :=
  fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (X (inrAevalIff s j f))) ^ g j f
end

end Arithmetic.E.ConstStmt

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
def submodAux_141 (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (psIdl K (fun _ : ArithCarrier ι φ s => n)) :=
  restrictSupport K {a | dep3 p n k τ a ≤ N}
def submodAux_111 (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (psIdl K (fun _ : ArithCarrier ι φ s => n)) :=
  restrictSupport K {a | dep3 p n k τ a = N}
open Classical in
def pNeTotalDegree (n : ℕ) (hn : 0 < n) : psIdl K (fun _ : ArithCarrier ι φ s => n) →ₐ[K] psIdl K (fun _ : ArithCarrier ι φ s => n) :=
  aeval fun v => if v = tendstoAtTop n hn then 1 else X v
def algebraicIndependent_2 : ArithCarrier ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0
def inrInl_9 (n : ℕ) (hn : 0 < n) : psIdl K (fun _ : ArithCarrier ι φ s => n) := X (tendstoAtTop n hn) ^ p ^ (n - 1)
def inrInl_8 (n : ℕ) : Pt p (ArithCarrier ι φ s) (psIdl K (fun _ : ArithCarrier ι φ s => n))
  | Sum.inr (Sum.inl _) => 1 + wittVector_26 p K n
  | l => aevalId p (fun _ : ArithCarrier ι φ s => n) K l
end

def arithmeticAux_29 (n k : ℕ) : ℕ := 3 * mvPolySupport n k * k ^ 3

def PrimeSubmodCond : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
    (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (N N' : ℕ) (F G : psIdl K (fun _ : ArithCarrier ι φ s => n)),
  (F ∈ submodAux_141 p K n k τ N → G ∈ submodAux_141 p K n k τ N' → BinFm p K n k hn τ (N + N') (F * G) =
      BinFm p K n k hn τ N F * BinFm p K n k hn τ N' G) ∧
  BinFm (ι := ι) (φ := φ) (s := s) p K n k hn τ N' 1 = X (tendstoAtTop n hn) ^ N' ∧
  BinFm p K n k hn τ N (F + G) = BinFm p K n k hn τ N F + BinFm p K n k hn τ N G ∧
  (∀ c : K, BinFm p K n k hn τ N (c • F) = c • BinFm p K n k hn τ N F) ∧
  (F ∈ submodAux_141 p K n k τ N → BinFm p K n k hn τ N F ∈ submodAux_111 p K n k τ N) ∧
  (∀ d : ℝ, F ∈ smDep p _ K 1 d → BinFm p K n k hn τ N F ∈ smDep p _ K 1 (d + N / (p : ℝ) ^ (n - 1))) ∧
  (∀ d : ℝ, F ∈ smDep p _ K (algebraicIndependent_2 (ι := ι) (φ := φ) (s := s)) d →
      BinFm p K n k hn τ N F ∈ smDep p _ K algebraicIndependent_2 d) ∧
  (∀ E : ℕ, F ∈ smDep p _ K (inlInr_3 n k τ) E ↔ F ∈ submodAux_141 p K n k τ (p ^ (n - 1) * E)) ∧
  (G ∈ submodAux_111 p K n k τ N → BinFm p K n k hn τ N (pNeTotalDegree K n hn G) = G)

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

def PrimeWittVectorCond_5 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ) (p : ℕ)
    [Fact p.Prime]
  (K : Type) [Field K] (kkA : ℕ), ∀ j < n,
  (wittVector_5 (ι := ι) (φ := φ) (s := s) p K n kkA).coeff j ∈ submodAux_141 p K n k τ ((n - 1) * p ^ j) ⊓
    restrictSupport K {a : ProjH (fun _ : ArithCarrier ι φ s => n) | ∀ v, a v ≠ 0 → v.1.1 = evalIff5 ∧ 0 < v.1.2}

def PrimeWittVectorCond_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : ℕ), ∀ a ∈ (WittVector.wittMul p j).support,
    ∀ b : Fin 2,
  (∑ i ∈ Finset.range (j + 1), a (b, i) * p ^ i = p ^ j) ∧ ∀ i, j < i → a (b, i) = 0

def NumFieldGermCond : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (p : ℕ)
      [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, ∀ f, (u j f).totalDegree ≤ k → g j f ≤ k → ∀ A ∈ smDep p _ (ResGeo.PFC p) 1 k,
    aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ (subfieldAux_33 p n u g j f * A) ∈
      smDep p _ (ResGeo.PFC p) (inlInr_3 n k τ) (arithmeticAux_29 n k) ∧
    supportMonom_2 p (ResGeo.PFC p) n k hn τ (arithmeticAux_29 n k)
        (aevalEqInl_3 (s := s) p (ResGeo.PFC p) n k τ (subfieldAux_33 p n u g j f * A)) ∈
      (Submodule.span _ {subfieldAux_30 (s := s) p n g j f} ⊔ sm15 p (ResGeo.PFC p) n (trEqMul k)
          (subfieldAux_16 (s := s) p n k τ ρ u)) *
        smDep p _ (ResGeo.PFC p) 1 (2 * (arithmeticAux_29 n k : ℝ))

def MvPolyPrimeCond_4 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (hn : 0 < n)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
  (j : Fin s) (f : φ)
  (a G : ℕ), ∃ α β γ : psIdl (ResGeo.PFC p) (fun _ : ArithCarrier ι φ s => n),
    α ∈ smDep p _ _ 1 (2 * (a + G)) ∧ β ∈ smDep p _ _ 1 (2 * (a + G)) ∧ γ ∈ smDep p _ _ 1 (2 * (a + G)) ∧
    1 = inrInl_9 p _ n hn ^ a * α + grpOver p _ _ (X (inrA j f 0)) ^ G * β +
      ((subfieldAux_16 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) * γ

def MvPolyPrimeCond_5 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
    0 < n → 1 ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (i : ArithCarrier_3 κ φ s),
  ((subfieldAux_16 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      grpOver p _ (ResGeo.PFC p) (MvPolynomial.map (Int.castRingHom _) (mvPolyAux_53 n k τ ρ u i)) ∧
    ((subfieldAux_16 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈ sm15 p (ResGeo.PFC p) n (trEqMul k)
        (subfieldAux_16 (s := s) p n k τ ρ u)

def LangCond_2 : Prop := PrimeSubmodCond → PrimeRestrictSupportCond → MvPolyPrimeCond_5 → NumFieldGermCond

end Arithmetic.E.ConstStmt

end

end

noncomputable section
namespace Arithmetic.E.ConstStmt

section surjectiveEqCoeff
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

theorem wittVectorEqZero_2 (x : WittVector p R) :
    ∀ {i j : ℕ}, j < i → ((⇑(WittVector.verschiebung (p := p) (R := R)))^[i] x).coeff j = 0
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | i + 1, 0, _ => by
      rw [Function.iterate_succ_apply']
      exact WittVector.verschiebung_coeff_zero _
  | i + 1, j + 1, h => by
      rw [Function.iterate_succ_apply', WittVector.verschiebung_coeff_succ]
      exact wittVectorEqZero_2 x (by omega)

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

theorem wittVectorEqZero_3 [CharP R p] (n : ℕ) (x : WittVector p R) :
    WittVector.truncate n (WittVector.verschiebung x ^ n) = 0 := by
  obtain ⟨y, hy⟩ := wittVectorEq_69 x n
  refine TruncatedWittVector.ext fun i => ?_
  rw [hy, WittVector.coeff_truncate, wittVectorEqZero_2 y i.2]
  simp

end surjectiveEqCoeff

section binomial
variable {A : Type*} [CommRing A]

/-- 用归纳法证明和式的归属条件。 -/
theorem rangeEqOne {m : A} {n : ℕ} (hm : m ^ n = 0) (k : ℕ) :
    (1 + m) ^ k * ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((k + i - 1).choose i : ℤ) : ℤ) : A) *
        m ^ i = 1 := by
  obtain _ | n := n
  · have h10Aux : (1 : A) = 0 := by simpa using hm
    have := subsingleton_of_zero_eq_one h10Aux.symm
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
  -- 对 k 作归纳，分别处理初始情形与归纳步骤。
  induction k with
  | zero =>
    rw [hsplit, pow_zero, one_mul]
    simp [hz]
  | succ k ih =>
    rw [pow_succ, mul_assoc, hstepA, ih]

end binomial

end Arithmetic.E.ConstStmt

end

noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial

variable {p : ℕ} [Fact p.Prime]

section general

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

theorem depEq_18 {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {natural37 : ι' → ℕ} (z : Pt p ι' K)
    (R : Pt p ι (psIdl K natural37)) (P : psIdl K dep) :
    ev K natural37 z (ev K dep R P) = ev K dep (Pt.map (ev K natural37 z).toRingHom R) P := by
  change (ev K natural37 z).comp (aeval fun v : inrE dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, Pt.map, WittVector.map_coeff]
  rfl

end general

section scale
variable {ι φ : Type} {s : ℕ} {K : Type} [Field K]

/-- 分情况证明维特向量的等式。 -/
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
            dite_eq_left (show 0 < j + 1 ∧ j + 1 < n from ⟨Nat.succ_pos j, h⟩),
          ite_eq_left h]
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

/-- 利用外延性证明与维特向量有关的存在性结论。 -/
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
      simp only [WittVector.coeff_truncate, WittVector.map_coeff, aevalId,
          dite_eq_left i.2]
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      erw [aeval_X]
    · simp only [wittVector_5, map_sum, map_mul, map_intCast, map_pow]
  · rw [← h1]
    exact rangeEqOne hmn _

end scale

end Arithmetic.E.ConstStmt

end

noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial

theorem nullBound {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : Pt p κ (psIdl K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → psIdl K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih =>
    exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

end Arithmetic.E.ConstStmt

end

noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial

/-- 化简后得到代入值的等式。 -/
theorem aevalEqGrpOver {σ : Type} [Fintype σ] (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p]
    (n : ℕ) (P : MvPolynomial σ ℤ) :
    ((aeval (aevalId p (fun _ : σ => n) K) P).coeff 0) ^ p ^ (n - 1) =
      grpOver p (fun _ : σ => n) K (map (Int.castRingHom K) P) := by
  classical
  have : CharP (psIdl K (fun _ : σ => n)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (psIdl K (fun _ : σ => n)) p := ExpChar.prime (Fact.out : p.Prime)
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

theorem finsuppEqOne_2 {σ : Type} (p : ℕ) [Fact p.Prime] (m : ℕ)
    (v : inrE (fun _ : σ => m + 1))
    (hvAux : v.1.2 = 0) : idlEqP p (1 : σ → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [natBd, hvAux, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

/-- 借助整数运算证明条件 MvPolyPrimeCond_5。 -/
theorem haveICharP_2 : MvPolyPrimeCond_5 := by
  intro ι κ φ _ _ _ n s k hn hk τ ρ u p _ i
  have : CharP (ResGeo.PFC p) p :=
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

end Arithmetic.E.ConstStmt

end
end

/- P.M04260 -/
section
section

open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial

private theorem finsupp6 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain g a) = Finsupp.weight (fun v => w (g v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single u k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]

private theorem finsuppEq_19 {σ : Type} (c : ℕ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * w v) a = c * Finsupp.weight w a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, mul_add]
  | single u k => rw [Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul]; ring

private theorem finsupp9 {σ τ : Type} (f : σ → τ) (e : σ → ℕ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (FinsuppWt.up f e a) = Finsupp.weight (fun v => e v * w (f v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single u k => rw [FinsuppWt.finsupp26, Finsupp.weight_single, Finsupp.weight_single,
                    smul_eq_mul, smul_eq_mul]; ring

private theorem finsuppBound_3 {σ : Type} {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (a : σ →₀ ℕ) :
    Finsupp.weight w a ≤ Finsupp.weight w' a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add]; exact add_le_add ha hb
  | single u k => rw [Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul]; exact
                    Nat.mul_le_mul_left _ (h u)

private theorem monomialMemRestrictSupport {σ K : Type} [CommRing K] {S : Set (σ →₀ ℕ)}
    {m : σ →₀ ℕ} (hm : m ∈ S) (c : K) :
    monomial m c ∈ restrictSupport K S :=
  (mem_restrictSupport_iff _).2 fun x hx => by
    rw [Finset.mem_coe] at hx
    rwa [Finset.mem_singleton.1 (support_monomial_subset hx)]

section grpOver
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n)

private abbrev depAux_78 : (ArithCarrier ι φ s →₀ ℕ) →+ ProjH (fun _ : ArithCarrier ι φ s => n) :=
  FinsuppWt.up (FinsuppWt.numEqOne (dep := fun _ : ArithCarrier ι φ s => n) fun _ => hn) fun _ => p ^ (n - 1)

omit [Fact p.Prime] in
private theorem depEq_4 (K : Type) [Field K] (l : ArithCarrier ι φ s) :
    grpOver p (fun _ : ArithCarrier ι φ s => n) K (X l) =
      X (FinsuppWt.numEqOne (dep := fun _ : ArithCarrier ι φ s => n) (fun _ => hn) l) ^ p ^ (n - 1) := by
  rw [grpOver, aeval_X]
  simp only [aevalId, WittVector.coeff_mk, dite_eq_left hn]
  rfl

omit [Fact p.Prime] in
private theorem monomialEq_28 (K : Type) [Field K] (b : ArithCarrier ι φ s →₀ ℕ) (c : K) :
    grpOver p (fun _ : ArithCarrier ι φ s => n) K (monomial b c) = monomial (depAux_78 p hn b) c :=
  FinsuppWt.monomial2 (depEq_4 p hn K) b c

omit [Fact p.Prime] in
private theorem castRingHomEqMonom (K : Type) [Field K] {α : Type} (S : Finset α) (m : α → ArithCarrier ι φ s →₀ ℕ)
    (c : α → ℤ) :
    grpOver p (fun _ : ArithCarrier ι φ s => n) K (map (Int.castRingHom K) (∑ a ∈ S, monomial (m a) (c a))) =
      ∑ a ∈ S, monomial (depAux_78 p hn (m a)) (Int.castRingHom K (c a)) := by
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_monomial, monomialEq_28]

private theorem renameInl (U : MvPolynomial ι ℤ) :
    rename (Sum.inl : ι → ArithCarrier ι φ s) U =
      ∑ a ∈ U.support, monomial (Finsupp.mapDomain (Sum.inl : ι → ArithCarrier ι φ s) a) (U.coeff a) := by
  conv_lhs => rw [U.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => rename_monomial _ _ _

omit [Fact p.Prime] in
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

private theorem PrimeSubmodCond.supportMonomEq_4 (hHL : PrimeSubmodCond) {N N' : ℕ} {F G : psIdl K (fun _ : ArithCarrier ι φ s => n)}
    (hF : F ∈ submodAux_141 p K n k τ N) (hG : G ∈ submodAux_141 p K n k τ N') :
    BinFm p K n k hn τ (N + N') (F * G) = BinFm p K n k hn τ N F * BinFm p K n k hn τ N' G :=
  (hHL ι φ n s k hn τ p K N N' F G).1 hF hG

private theorem PrimeSubmodCond.supportMonom_21 (hHL : PrimeSubmodCond) (N : ℕ) :
    BinFm (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (tendstoAtTop n hn) ^ N :=
  (hHL ι φ n s k hn τ p K 0 N 0 0).2.1

private theorem PrimeSubmodCond.supportMonomEq_2 (hHL : PrimeSubmodCond) (N : ℕ) (F G : psIdl K (fun _ : ArithCarrier ι φ s => n)) :
    BinFm p K n k hn τ N (F + G) = BinFm p K n k hn τ N F + BinFm p K n k hn τ N G :=
  (hHL ι φ n s k hn τ p K N N F G).2.2.1

private theorem PrimeSubmodCond.supportMonomMemSubmodDep (hHL : PrimeSubmodCond) (N : ℕ)
    {F : psIdl K (fun _ : ArithCarrier ι φ s => n)} {d : ℝ}
    (hF : F ∈ smDep p _ K 1 d) : BinFm p K n k hn τ N F ∈ smDep p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) :=
  (hHL ι φ n s k hn τ p K N N F F).2.2.2.2.2.1 d hF

include hn in
private theorem PrimeSubmodCond.submodDepIffSubmod (hHL : PrimeSubmodCond) (E : ℕ) (F : psIdl K (fun _ : ArithCarrier ι φ s => n)) :
    F ∈ smDep p _ K (inlInr_3 n k τ) E ↔ F ∈ submodAux_141 p K n k τ (p ^ (n - 1) * E) :=
  (hHL ι φ n s k hn τ p K 0 0 F F).2.2.2.2.2.2.2.1 E

omit [Fintype ι] [Fintype φ] [Fact p.Prime] in
private theorem monomialShiftDegree (N : ℕ) (m : ProjH (fun _ : ArithCarrier ι φ s => n)) (c : K) :
    BinFm p K n k hn τ N (monomial m c) = monomial
        (m + Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ m)) c := by
  classical
  by_cases hc : c = 0
  · simp [BinFm, hc]
  · rw [BinFm, support_monomial, ite_eq_right hc, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

private theorem PrimeSubmodCond.sumEq_147 (hHL : PrimeSubmodCond) (N : ℕ) {α : Type} (S : Finset α)
    (F : α → psIdl K (fun _ : ArithCarrier ι φ s => n)) :
    BinFm p K n k hn τ N (∑ a ∈ S, F a) = ∑ a ∈ S, BinFm p K n k hn τ N (F a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [BinFm]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hHL.supportMonomEq_2 hn τ, ih]

/-- 用归纳法证明左端表达式等于 BinFm p K n k hn τ (p ^ (n - 1) * E) B ^ m。 -/
private theorem PrimeSubmodCond.powEq_349 (hHL : PrimeSubmodCond) {B : psIdl K (fun _ : ArithCarrier ι φ s => n)} {E : ℕ}
    (hB : B ∈ smDep p _ K (inlInr_3 n k τ) E) (m : ℕ) :
    BinFm p K n k hn τ (p ^ (n - 1) * (m * E)) (B ^ m) = BinFm p K n k hn τ (p ^ (n - 1) * E) B ^ m := by
  induction m with
  | zero => rw [zero_mul, mul_zero, pow_zero, pow_zero, hHL.supportMonom_21 hn τ, pow_zero]
  | succ m ih =>
    have hMatrixBound_2 : B ^ m ∈ submodAux_141 p K n k τ (p ^ (n - 1) * (m * E)) := by
      have h := powDep hB m
      rw [← Nat.cast_mul] at h
      exact (hHL.submodDepIffSubmod hn τ _ _).1 h
    have hLogBd49 : B ∈ submodAux_141 p K n k τ (p ^ (n - 1) * E) := (hHL.submodDepIffSubmod hn τ _ _).1 hB
    rw [pow_succ, pow_succ, ← ih, ← hHL.supportMonomEq_4 hn τ hMatrixBound_2 hLogBd49]
    congr 1
    ring

end bGt

section hom
variable {ι φ : Type} [Fintype ι] [Fintype φ] {n s k : ℕ} (hn : 0 < n) (τ : ι → ℝ) (p : ℕ)
  [Fact p.Prime]

private theorem PrimeSubmodCond.castRingHomEq_14 (hHL : PrimeSubmodCond) (U : MvPolynomial ι ℤ) :
    BinFm p (ResGeo.PFC p) n k hn τ (p ^ (n - 1) * supportSup (zilberHeights n k τ) U)
        (grpOver p _ (ResGeo.PFC p) (map (Int.castRingHom _) (rename (Sum.inl : ι → ArithCarrier ι φ s) U))) =
      grpOver p _ (ResGeo.PFC p) (map (Int.castRingHom _)
              (hom (s := s) (φ := φ) (zilberHeights n k τ) (supportSup (zilberHeights n k τ) U) U)) := by
  rw [renameInl, hom, castRingHomEqMonom p hn, castRingHomEqMonom p hn, hHL.sumEq_147 hn τ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [monomialShiftDegree, depAux_93, map_add, FinsuppWt.finsupp26, ← mul_tsub]
  rfl

include hn in
omit [Fintype ι] [Fintype φ] in
private theorem powMembership_27 (U : MvPolynomial ι ℤ) :
    grpOver p _ (ResGeo.PFC p) (map (Int.castRingHom _) (rename (Sum.inl : ι → ArithCarrier ι φ s) U)) ∈
      submodAux_141 p (ResGeo.PFC p) n k τ (p ^ (n - 1) * supportSup (zilberHeights n k τ) U) := by
  rw [renameInl, castRingHomEqMonom p hn]
  refine Submodule.sum_mem _ fun a ha => monomialMemRestrictSupport ?_ _
  show dep3 p n k τ _ ≤ _
  rw [depAux_93]
  exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun a => Finsupp.weight (zilberHeights n k τ) a) ha)

include hn in
omit [Fintype ι] [Fintype φ] in
private theorem castRingHomRename {d : ℕ} (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    grpOver p _ (ResGeo.PFC p) (map (Int.castRingHom _) (rename (Sum.inl : ι → ArithCarrier ι φ s) U)) ∈
      smDep p (fun _ : ArithCarrier ι φ s => n) (ResGeo.PFC p) 1 d := by
  rw [renameInl, castRingHomEqMonom p hn]
  refine Submodule.sum_mem _ fun a ha => monomialMemRestrictSupport ?_ _
  show idlEqP p 1 _ ≤ (d : ℝ)
  rw [FinsuppWt.depFinsupp (fun _ => hn), finsupp6]
  have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ d := by
    rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
    exact (le_totalDegree ha).trans hU
  exact_mod_cast h1

end hom

/-- 逐步推得支撑的比较关系。 -/
private theorem addBound_255 {n k G c0 supportSup : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) (hG : G ≤ k)
    (hc0 : c0 = (n + 1) * k ^ 2)
    (hSupportSupLeMul : supportSup ≤ c0 * k) :
    G * supportSup + c0 * k + n * k ≤ arithmeticAux_29 n k ∧ G * k + 2 * G + n * k ≤ arithmeticAux_29 n k := by
  have hE : arithmeticAux_29 n k = 12 * (c0 * k ^ 3) := by rw [arithmeticAux_29, mvPolySupport, hc0]; ring
  have hk3 : k ≤ k ^ 3 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  have hk2Aux : k ^ 2 ≤ c0 := by rw [hc0]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have hkkImpl : k ≤ k ^ 2 := by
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

/-- 逐步推得条件 LangCond_2。 -/
theorem transLeCeilLe : LangCond_2 := by
  intro hHL hPL hBC ι κ φ _ _ _ n s k hn hnk τ ρ u g p _ hτ j hj f hdegAux hg A hA
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = (n + 1) * k ^ 2 := ⟨_, rfl⟩
  have real51 : ∀ l, zilberHeights n k τ l ≤ c0 := fun l => by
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
          finsuppBound_3 (fun l => by rw [mul_one]; exact real51 l) a
      _ = c0 * Finsupp.weight (fun _ : ι => (1 : ℕ)) a := finsuppEq_19 c0 (fun _ => 1) a
      _ ≤ c0 * k := Nat.mul_le_mul_left _ h1
  obtain ⟨hNumEq, hCardEqBy_25⟩ := addBound_255 hk hnk hg hc0 hSupportSupLeMul
  have hGE : g j f * supportSup (zilberHeights n k τ) (u j f) ≤ arithmeticAux_29 n k := by omega
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨-, -, hdimLe, modularGroup⟩ := hPL ι φ n s k hn τ p (ResGeo.PFC p) A
  have hSubmodDepEqBy : A ∈ smDep p _ (ResGeo.PFC p) (fun l => (zilberHeights n k τ l : ℝ)) ((c0 : ℝ) * k) := by
    refine SuppWt.qMemDep2 (ω' := fun _ => (c0 : ℝ))
        (fun l => by exact_mod_cast real51 l) le_rfl ?_
    refine depIffSupp.2 fun a ha => ?_
    rw [SuppWt.mul103]
    exact mul_le_mul_of_nonneg_left (depIffSupp.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨hφA, hHdimLe⟩ := hdimLe k ((c0 : ℝ) * k) hA hSubmodDepEqBy
  have hφ : aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ (subfieldAux_33 p n u g j f * A) =
      grpOver p _ (ResGeo.PFC p) (map (Int.castRingHom _)
              (rename (Sum.inl : ι → ArithCarrier ι φ s) (u j f))) ^ g j f *
        aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ A := by
    rw [map_mul, show subfieldAux_33 p n u g j f =
        grpOver p _ _ (map (Int.castRingHom _) (u j f)) ^ g j f from rfl, map_pow, modularGroup]
  have hLogBd49 := powMembership_27 (φ := φ) (s := s) (k := k) hn τ p (u j f)
  have hWeightSingle := (hHL.submodDepIffSubmod hn τ _ _).2 hLogBd49
  refine ⟨?_, ?_⟩
  · rw [hφ]
    refine SuppWt.qMemDep2 (fun _ => le_rfl) ?_ (mulDep (powDep hWeightSingle (g j f)) hφA)
    have h := (Nat.cast_le (α := ℝ)).2 hNumEq
    push_cast at h
    linarith
  have hA2 : aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ A ∈
      smDep p _ (ResGeo.PFC p) (inlInr_3 n k τ)
              ((arithmeticAux_29 n k - g j f * supportSup (zilberHeights n k τ) (u j f) : ℕ) : ℝ) := by
    refine SuppWt.qMemDep2 (fun _ => le_rfl) ?_ hφA
    have h := (Nat.cast_le (α := ℝ)).2 hNumEq
    rw [Nat.cast_sub hGE]
    push_cast at h ⊢
    linarith
  have hMem_22 := (hHL.submodDepIffSubmod hn τ _ _).1 hA2
  have hPowMembership_2 : grpOver p _ (ResGeo.PFC p) (map (Int.castRingHom _)
      (rename (Sum.inl : ι → ArithCarrier ι φ s) (u j f))) ^ g j f ∈
      submodAux_141 p (ResGeo.PFC p) n k τ (p ^ (n - 1) * (g j f * supportSup (zilberHeights n k τ) (u j f))) := by
    have h := powDep hWeightSingle (g j f)
    rw [← Nat.cast_mul] at h
    exact (hHL.submodDepIffSubmod hn τ _ _).1 h
  have hsplit := hHL.supportMonomEq_4 hn τ hPowMembership_2 hMem_22
  rw [← mul_add, Nat.add_sub_cancel' hGE] at hsplit
  rw [hφ, show supportMonom_2 p (ResGeo.PFC p) n k hn τ (arithmeticAux_29 n k) =
      BinFm p (ResGeo.PFC p) n k hn τ (p ^ (n - 1) * arithmeticAux_29 n k) from rfl,
    hsplit, hHL.powEq_349 hn τ hWeightSingle, hHL.castRingHomEq_14 hn τ p]
  have hp0 : ((p : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _
      (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hdivAux : ∀ m : ℕ, ((p ^ (n - 1) * m : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) = m := fun m => by
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp0]
  have hH := hHL.supportMonomMemSubmodDep (k := k) hn τ
      (p ^ (n - 1) * (arithmeticAux_29 n k - g j f * supportSup (zilberHeights n k τ) (u j f))) hHdimLe
  rw [hdivAux] at hH
  have hHahnSeriesEq := hHL.supportMonomMemSubmodDep (k := k) hn τ (p ^ (n - 1) * supportSup (zilberHeights n k τ) (u j f))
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
      hom (s := s) (φ := φ) (zilberHeights n k τ) (supportSup (zilberHeights n k τ) (u j f)) (u j f) - X (inrA ⟨j, hj⟩ f 0) * X
          (inrA ⟨j, hj⟩ f 1) := rfl
  rw [hbc1, hInrEq_3] at hbc2
  simp only [map_sub, map_mul, map_X] at hbc2
  have hSubfieldEqGrpOver_2 : subfieldAux_30 (s := s) p n g j f =
      grpOver p _ (ResGeo.PFC p) (X (inrA (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) ^ g j f := by
    simp only [subfieldAux_30, inrAevalIff, dite_eq_left hj, map_X]
  rw [hSubfieldEqGrpOver_2]
  generalize grpOver p _ (ResGeo.PFC p) (map (Int.castRingHom _)
    (hom (s := s) (φ := φ) (zilberHeights n k τ) (supportSup (zilberHeights n k τ) (u j f)) (u j f))) = Y at hHahnSeriesEq hbc2 ⊢
  generalize BinFm p (ResGeo.PFC p) n k hn τ
      (p ^ (n - 1) * (arithmeticAux_29 n k - g j f * supportSup (zilberHeights n k τ) (u j f)))
    (aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ A) = H at hH ⊢
  have hv1 := hX1 (inrA ⟨j, hj⟩ f 0)
  have he1 := hX1 (inrA ⟨j, hj⟩ f 1)
  -- 用 bv 代表上式，随后只需处理这个新变量。
  generalize grpOver p _ (ResGeo.PFC p) (X (inrA (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) = bv at hv1 hbc2 ⊢
  generalize grpOver p _ (ResGeo.PFC p) (X (inrA (φ := φ) (ι := ι) ⟨j, hj⟩ f 1)) = powInj at he1 hbc2 ⊢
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
  have hcs : ((arithmeticAux_29 n k - g j f * supportSup (zilberHeights n k τ) (u j f) : ℕ) : ℝ) =
      arithmeticAux_29 n k - (g j f : ℝ) * supportSup (zilberHeights n k τ) (u j f) := by rw [Nat.cast_sub hGE, Nat.cast_mul]
  have h2 := (Nat.cast_le (α := ℝ)).2 hCardEqBy_25
  push_cast at h2
  have hgk : (0 : ℝ) ≤ (g j f : ℝ) * k := by positivity
  have hgEImpl : (0 : ℝ) ≤ (g j f : ℝ) * supportSup (zilberHeights n k τ) (u j f) := by positivity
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

end Arithmetic.E.ConstStmt

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial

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

theorem inrInl_22 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (l : ι) :
    inrInl_8 (ι := ι) (φ := φ) (s := s) p K n (Sum.inl l) =
        aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l) := rfl

theorem inrInl_23 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) :
    inrInl_8 (ι := ι) (φ := φ) (s := s) p K n evalIff5 = 1 + wittVector_26 p K n := rfl

theorem inrInl_25 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (q : (Fin s × φ) × Fin 4) :
    inrInl_8 (ι := ι) (φ := φ) (s := s) p K n (Sum.inr (Sum.inr q)) =
      aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inr (Sum.inr q)) := rfl

theorem aevalXIfPos (K : Type) [Field K] (n : ℕ) (hn : 0 < n) :
    pNeTotalDegree (ι := ι) (φ := φ) (s := s) K n hn (X (tendstoAtTop n hn)) = 1 := by
  rw [pNeTotalDegree]
  refine (aeval_X _ _).trans ?_
  exact ite_eq_left rfl

theorem aevalXIfNegEq (K : Type) [Field K] (n : ℕ) (hn : 0 < n) (v : inrE (fun _ : ArithCarrier ι φ s => n))
    (hvAux : v ≠ tendstoAtTop n hn) : pNeTotalDegree K n hn (X v) = X v := by
  rw [pNeTotalDegree]
  refine (aeval_X _ _).trans ?_
  exact ite_eq_right hvAux

theorem wittVector_58 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n : ℕ) :
    (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [wittVector_26]

/-- 用归纳法证明维特向量的等式。 -/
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

end Arithmetic.E.ConstStmt

end

end
end

/- P.M64377 -/
section
section

open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial

section specIdentity
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
private theorem qMemDep {Q : psIdl K dep} {γ γ' : ℝ} (h : Q ∈ smDep p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ smDep p dep K 1 γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans hγ

omit [Fact p.Prime] in
private theorem depMembership_8 : (1 : psIdl K dep) ∈ smDep p dep K 1 0 := by
  simpa using powDep (p := p) (ω := 1) (γ := 0) (Q := (0 : psIdl K dep)) (zero_mem _) 0

omit [Fact p.Prime] in
/-- 构造满足乘方条件的 α、β。 -/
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
  -- 对 a 作归纳，分别处理初始情形与归纳步骤。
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
      obtain ⟨α₂, β₂, hα₂, hOneBd49, e₂⟩ := hQuot
      refine ⟨S * α₁ + C * V * α₂, S * T * β₁ + C * β₂, ?_, ?_, ?_⟩
      · refine Submodule.add_mem _ (qMemDep (mulDep hS hα₁) ?_)
            (qMemDep (mulDep hCV hα₂) ?_) <;>
          push_cast <;> linarith
      · refine Submodule.add_mem _ (qMemDep (mulDep hST hβ₁) ?_)
            (qMemDep (mulDep hC hOneBd49) ?_) <;>
          push_cast <;> linarith
      · have h₁ : a + (G + 1) = a + G + 1 := by omega
        have h₂ : a + 1 + G = a + G + 1 := by omega
        have h₃ : a + 1 + (G + 1) = a + G + 1 + 1 := by omega
        rw [h₁] at e₁
        rw [h₂] at e₂
        rw [h₃]
        linear_combination (S * T) * e₁ + (C * V) * e₂

omit [Fact p.Prime] in
private theorem submodDepEqAdd {B : psIdl K dep} (hB : B ∈ smDep p dep K 1 2) (N : ℕ) :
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

omit [Fact p.Prime] in
private theorem submodDepEqPow {S T C V B : psIdl K dep} (hS : S ∈ smDep p dep K 1 1)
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
  obtain ⟨γ, hγ, e₂⟩ := submodDepEqAdd hB' (a + G)
  refine ⟨α, β, -γ, hα, hβ, Submodule.neg_mem _ (qMemDep hγ (by push_cast; linarith)), ?_⟩
  have e₃ : S * T + C * V = 1 + B := by rw [hB]; ring
  rw [e₃] at e₁
  linear_combination e₁ - e₂

omit [Fact p.Prime] in
private theorem depMemSubmodDep_20 (v : inrE dep) (k : ℕ) (hk : (k : ℝ) * natBd p v ≤ 1) :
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

omit [Fact p.Prime] in
private theorem aevalEqEqElimInr_7 (hn : 0 < n) (l : ArithCarrier ι φ s) :
    (aevalId p (fun _ : ArithCarrier ι φ s => n) K l).coeff 0 =
        X (⟨(l, 0), hn⟩ : inrE fun _ : ArithCarrier ι φ s => n) := by
  simp only [aevalId, WittVector.coeff_mk]
  exact dite_eq_left hn

private theorem elimInrMemSubmodDep (hn : 0 < n) (l : ArithCarrier ι φ s) :
    (X (⟨(l, 0), hn⟩ : inrE fun _ : ArithCarrier ι φ s => n) ^ p ^ (n - 1) : psIdl K fun _ : ArithCarrier ι φ s => n) ∈
      smDep p (fun _ : ArithCarrier ι φ s => n) K 1 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine depMemSubmodDep_20 _ _ (le_of_eq ?_)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show ((p ^ (m + 1 - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) = 1
  rw [Nat.add_sub_cancel, zero_add, pow_one, pow_succ]
  push_cast
  field_simp

end place

/-- 改写后证明条件 MvPolyPrimeCond_4。 -/
theorem haveICharP_3 : MvPolyPrimeCond_4 := by
  intro ι κ φ _ _ _ n s k hn τ ρ u p _ j f a G
  have : CharP (ResGeo.PFC p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResGeo.PFC p)).injective p
  have : CharP (psIdl (ResGeo.PFC p) fun _ : ArithCarrier ι φ s => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ (ResGeo.PFC p)) p
  have : ExpChar (psIdl (ResGeo.PFC p) fun _ : ArithCarrier ι φ s => n) p :=
      ExpChar.prime (Fact.out : p.Prime)
  let x : ArithCarrier ι φ s → psIdl (ResGeo.PFC p) fun _ : ArithCarrier ι φ s => n :=
    fun l => X (⟨(l, 0), hn⟩ : inrE fun _ : ArithCarrier ι φ s => n)
  have hEq34 : grpOver p _ (ResGeo.PFC p) (X (inrA j f 0)) = x (inrA j f 0) ^ p ^ (n - 1) := by
    rw [grpOver, aeval_X, aevalEqEqElimInr_7 p (ResGeo.PFC p) hn]
    rfl
  have hInrInlEqAevalIff : inrInl_9 p (ResGeo.PFC p) n hn = x evalIff5 ^ p ^ (n - 1) := rfl
  have hInrEq_3 : mvPolyAux_53 (s := s) n k τ ρ u (Sum.inr ((j, f), 1)) =
      X (inrA j f 2) * X evalIff5 + X (inrA j f 3) * X (inrA j f 0) - 1 := rfl
  have hcoeff : (subfieldAux_16 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
      x (inrA j f 2) * x evalIff5 + x (inrA j f 3) * x (inrA j f 0) - 1 := by
    have e : (subfieldAux_16 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
        WittVector.constantCoeff (aeval (aevalId p (fun _ : ArithCarrier ι φ s => n) (ResGeo.PFC p))
          (X (inrA j f 2) * X evalIff5 + X (inrA j f 3) * X (inrA j f 0) - 1 :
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
      x (inrA j f 2) ^ p ^ (n - 1) * inrInl_9 p (ResGeo.PFC p) n hn +
        x (inrA j f 3) ^ p ^ (n - 1) * grpOver p _ (ResGeo.PFC p) (X (inrA j f 0)) - 1 := by
    rw [hcoeff, hEq34, hInrInlEqAevalIff, sub_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, one_pow]
  have hx : ∀ l, x l ^ p ^ (n - 1) ∈ smDep p (fun _ : ArithCarrier ι φ s => n) (ResGeo.PFC p) 1 1 :=
    fun l => elimInrMemSubmodDep p (ResGeo.PFC p) hn l
  have hT : inrInl_9 p (ResGeo.PFC p) n hn ∈ smDep p (fun _ : ArithCarrier ι φ s => n)
      (ResGeo.PFC p) 1 1 := hx evalIff5
  have hV : grpOver p _ (ResGeo.PFC p) (X (inrA j f 0)) ∈ smDep p (fun _ : ArithCarrier ι φ s => n)
      (ResGeo.PFC p) 1 1 := by
    rw [hEq34]
    exact hx _
  exact submodDepEqPow (hx _) hT (hx _) hV hB a G

end Arithmetic.E.ConstStmt

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (hn : 0 < n)
  (τ : ι → ℝ) (N : ℕ)

omit [Fact p.Prime] in
theorem depAux_84 (m : ℕ) :
    dep3 (φ := φ) (s := s) p n k τ (Finsupp.single (tendstoAtTop n hn) m) = m := by
  unfold dep3
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp [tendstoAtTop, evalIff5, inlInr_14]

omit [Fact p.Prime] in
theorem depEq_64 (a b : ProjH (fun _ : ArithCarrier ι φ s => n)) :
    dep3 p n k τ (a + b) = dep3 p n k τ a + dep3 p n k τ b := by
  unfold dep3
  exact map_add _ a b

omit [Fact p.Prime] in
theorem supportMonomEqMonom (F : psIdl K (fun _ : ArithCarrier ι φ s => n))
    (S : Finset (ProjH (fun _ : ArithCarrier ι φ s => n)))
    (hS : F.support ⊆ S) :
    BinFm p K n k hn τ N F = ∑ a ∈ S, monomial (a + Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ a))
        (F.coeff a) := by
  unfold BinFm
  refine Finset.sum_subset hS fun a _ ha => ?_
  rw [notMem_support_iff.mp ha, monomial_zero]

theorem supportMonomEq_2 (F G : psIdl K (fun _ : ArithCarrier ι φ s => n)) :
    BinFm p K n k hn τ N (F + G) = BinFm p K n k hn τ N F + BinFm p K n k hn τ N G := by
  classical
  have coeffSum (a) : (F + G).coeff a = F.coeff a + G.coeff a := by simp
  have hS : (F + G).support ⊆ F.support ∪ G.support := by
    intro a ha
    rw [Finset.mem_union]
    by_contra h
    push Not at h
    rw [MvPolynomial.mem_support_iff, coeffSum, notMem_support_iff.mp h.1,
        notMem_support_iff.mp h.2, add_zero] at ha
    exact ha rfl
  rw [supportMonomEqMonom p K n k hn τ N (F + G) (F.support ∪ G.support) hS,
    supportMonomEqMonom p K n k hn τ N F (F.support ∪ G.support) Finset.subset_union_left,
    supportMonomEqMonom p K n k hn τ N G (F.support ∪ G.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coeffSum, map_add]

omit [Fact p.Prime] in
theorem supportMonomEq_10 (c : K) (F : psIdl K (fun _ : ArithCarrier ι φ s => n)) :
    BinFm p K n k hn τ N (c • F) = c • BinFm p K n k hn τ N F := by
  rw [supportMonomEqMonom p K n k hn τ N (c • F) F.support support_smul, BinFm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_smul, smul_monomial]

def BinFm.toFunSupportMonom : psIdl K (fun _ : ArithCarrier ι φ s => n) →ₗ[K] psIdl K (fun _ : ArithCarrier ι φ s => n) where
  toFun := BinFm p K n k hn τ N
  map_add' := supportMonomEq_2 p K n k hn τ N
  map_smul' := supportMonomEq_10 p K n k hn τ N

theorem sumEq_147 {α : Type*} (S : Finset α) (f : α → psIdl K (fun _ : ArithCarrier ι φ s => n)) :
    BinFm p K n k hn τ N (∑ i ∈ S, f i) = ∑ i ∈ S, BinFm p K n k hn τ N (f i) :=
  map_sum (BinFm.toFunSupportMonom p K n k hn τ N) f S

omit [Fact p.Prime] in
theorem monomialEq_3 (b : ProjH (fun _ : ArithCarrier ι φ s => n)) (c : K) :
    BinFm p K n k hn τ N (monomial b c) = monomial
        (b + Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ b)) c := by
  classical
  rw [supportMonomEqMonom p K n k hn τ N _ {b} support_monomial_subset, Finset.sum_singleton,
      MvPolynomial.coeff_monomial,
    ite_eq_left rfl]

omit [Fact p.Prime] in
theorem supportMonomMemRestrictSupport (F : psIdl K (fun _ : ArithCarrier ι φ s => n))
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

omit [Fact p.Prime] in
theorem depLeN {F : psIdl K (fun _ : ArithCarrier ι φ s => n)} (hF : F ∈ submodAux_141 p K n k τ N)
    {a : ProjH (fun _ : ArithCarrier ι φ s => n)} (ha : a ∈ F.support) : dep3 p n k τ a ≤ N := by
  unfold submodAux_141 at hF
  exact ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)

/-- 求出 BinFm p K n k hn τ (N + N') (F * G) 的等价表达式。 -/
theorem supportMonomEq_4 (N' : ℕ) {F G : psIdl K (fun _ : ArithCarrier ι φ s => n)} (hF : F ∈ submodAux_141 p K n k τ N)
    (hG : G ∈ submodAux_141 p K n k τ N') :
    BinFm p K n k hn τ (N + N') (F * G) = BinFm p K n k hn τ N F * BinFm p K n k hn τ N' G := by
  have hFG : F * G = ∑ a ∈ F.support, ∑ b ∈ G.support,
      monomial (a + b) (F.coeff a * G.coeff b) := by
    conv_lhs => rw [as_sum F, as_sum G]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  rw [hFG, supportMonomEqMonom p K n k hn τ N F F.support subset_rfl,
    supportMonomEqMonom p K n k hn τ N' G G.support subset_rfl, Finset.sum_mul_sum]
  simp only [sumEq_147, monomialEq_3]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have h1 := depLeN p K n k τ N hF ha
  have h2 := depLeN p K n k τ N' hG hb
  rw [monomial_mul_monomial, depEq_64,
    show N + N' - (dep3 p n k τ a + dep3 p n k τ b) =
        (N - dep3 p n k τ a) + (N' - dep3 p n k τ b) by omega,
    Finsupp.single_add]
  congr 1
  abel

omit [Fact p.Prime] in
theorem supportMonom_21 : BinFm (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (tendstoAtTop n hn) ^ N := by
  rw [← C_1, C_apply, monomialEq_3, X_pow_eq_monomial]
  congr 1
  simp [dep3]

omit [Fact p.Prime] in
theorem subfieldMembership_2 {F : psIdl K (fun _ : ArithCarrier ι φ s => n)} (hF : F ∈ submodAux_141 p K n k τ N) :
    BinFm p K n k hn τ N F ∈ submodAux_111 p K n k τ N := by
  unfold submodAux_111
  refine supportMonomMemRestrictSupport p K n k hn τ N F _ fun a ha => ?_
  show dep3 p n k τ (a + Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ a)) = N
  rw [depEq_64, depAux_84]
  have := depLeN p K n k τ N hF ha
  omega

omit [Fact p.Prime] in
theorem finsuppEqAevalIff (ω : ArithCarrier ι φ s → ℝ) (a : ProjH (fun _ : ArithCarrier ι φ s => n)) (m : ℕ) :
    idlEqP p ω (a + Finsupp.single (tendstoAtTop n hn) m) =
            idlEqP p ω a + m * (ω evalIff5 * natBd p (tendstoAtTop (ι := ι) (φ := φ) (s := s) n hn)) := by
  unfold idlEqP
  rw [map_add]
  congr 1
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), nsmul_eq_mul]
  rfl

theorem outPrime_32 : natBd p (tendstoAtTop (ι := ι) (φ := φ) (s := s) n hn) = 1 / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [natBd, tendstoAtTop, zero_add, pow_one]
  rw [hpn]
  field_simp

theorem supportMonomMemSubmodDep {F : psIdl K (fun _ : ArithCarrier ι φ s => n)} (d : ℝ) (hF : F ∈ smDep p _ K 1 d) :
    BinFm p K n k hn τ N F ∈ smDep p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) := by
  unfold smDep at hF ⊢
  refine supportMonomMemRestrictSupport p K n k hn τ N F _ fun a ha => ?_
  have h1 : idlEqP p 1 a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show idlEqP p 1 (a + Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ a)) ≤ d + N / (p : ℝ) ^ (n - 1)
  rw [finsuppEqAevalIff, outPrime_32 p n hn, Pi.one_apply, one_mul, mul_one_div]
  have h2 : ((N - dep3 p n k τ a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  have h3 : ((N - dep3 p n k τ a : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ N / (p : ℝ) ^ (n - 1) := by gcongr
  linarith

omit [Fact p.Prime] in
theorem supportMonomSubmodDep {F : psIdl K (fun _ : ArithCarrier ι φ s => n)} (d : ℝ)
    (hF : F ∈ smDep p _ K (algebraicIndependent_2 (ι := ι) (φ := φ) (s := s)) d) :
    BinFm p K n k hn τ N F ∈ smDep p _ K (algebraicIndependent_2 (ι := ι) (φ := φ) (s := s)) d := by
  unfold smDep at hF ⊢
  refine supportMonomMemRestrictSupport p K n k hn τ N F _ fun a ha => ?_
  have h1 : idlEqP p algebraicIndependent_2 a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show idlEqP p algebraicIndependent_2 (a + Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ a)) ≤ d
  have h0 : algebraicIndependent_2 (ι := ι) (φ := φ) (s := s) evalIff5 = 0 := rfl
  rw [finsuppEqAevalIff, h0, zero_mul, mul_zero, add_zero]
  exact h1

include hn in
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
theorem submodDepIffSubmod (F : psIdl K (fun _ : ArithCarrier ι φ s => n)) (E : ℕ) :
    F ∈ smDep p _ K (inlInr_3 n k τ) E ↔ F ∈ submodAux_141 p K n k τ (p ^ (n - 1) * E) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have hsetAux : {a : ProjH (fun _ : ArithCarrier ι φ s => n) | idlEqP p (inlInr_3 n k τ) a ≤ (E : ℝ)} =
      {a | dep3 p n k τ a ≤ p ^ (n - 1) * E} := by
    ext a
    simp only [Set.mem_ofPred_eq, inlInrEqDep p n k hn τ a]
    rw [div_le_iff₀ hp, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, mul_comm]
  unfold smDep submodAux_141
  rw [hsetAux]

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

theorem supportMonomEqG {G : psIdl K (fun _ : ArithCarrier ι φ s => n)} (hG : G ∈ submodAux_111 p K n k τ N) :
    BinFm p K n k hn τ N (pNeTotalDegree K n hn G) = G := by
  classical
  have hw : ∀ b ∈ G.support, dep3 p n k τ b = N := fun b hb => by
    unfold submodAux_111 at hG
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

theorem exa : PrimeSubmodCond := by
  intro ι φ _ _ n s k hn τ p _ K _ N N' F G
  refine ⟨fun hF hG => ?_, ?_, ?_, fun c => ?_, fun hF => ?_, fun d hF => ?_, fun d hF => ?_,
      fun E => ?_,
    fun hG => ?_⟩
  · exact supportMonomEq_4 p K n k hn τ N N' hF hG
  · exact supportMonom_21 p K n k hn τ N'
  · exact supportMonomEq_2 p K n k hn τ N F G
  · exact supportMonomEq_10 p K n k hn τ N c F
  · exact subfieldMembership_2 p K n k hn τ N hF
  · exact supportMonomMemSubmodDep p K n k hn τ N d hF
  · exact supportMonomSubmodDep p K n k hn τ N d hF
  · exact submodDepIffSubmod p K n k hn τ F E
  · exact supportMonomEqG p K n k hn τ N hG

end Arithmetic.E.ConstStmt

end

end
end

/- P.M39091 -/
section
section

open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem powEqFinsupp_2 {σ : Type} (c : σ → ℕ) (a : ProjH (fun _ : σ => n)) :
    idlEqP p (fun l => (c l : ℝ)) a * (p : ℝ) ^ n =
      (Finsupp.weight (fun v : inrE (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℝ) * p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb =>
    simp only [idlEqP, map_add, Nat.cast_add] at ha hb ⊢
    linear_combination ha + hb
  | single v k =>
    simp only [idlEqP, Finsupp.weight_single, natBd, nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

theorem qMemSubmodDep_14 {σ : Type} (c : σ → ℕ) {x : ℤ} {Q : psIdl K (fun _ : σ => n)}
    (h : Q ∈ (WVD.mvP14 K fun v : inrE (fun _ : σ => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).F x) :
    Q ∈ smDep p _ K (fun l => (c l : ℝ)) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine depIffSupp.2 fun a ha => ?_
  have h1 := WVD.mvPIffSupp.1 h a ha
  rw [WVD.finsupp2] at h1
  have h2 : ((Finsupp.weight (fun v : inrE (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℕ) :
      ℝ) ≤ x := by
    exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), powEqFinsupp_2]
  exact mul_le_mul_of_nonneg_right h2 hp.le

theorem finsuppEq_44 {σ : Type} (f g : σ → ℤ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => f v + c * g v) a = Finsupp.weight f a + c * Finsupp.weight g a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; ring
  | single v k => simp only [Finsupp.weight_single, nsmul_eq_mul]; ring

theorem finsuppEqZero_4 {σ : Type} (a : σ →₀ ℕ) :
    Finsupp.weight (fun _ : σ => (0 : ℤ)) a = 0 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | single v k => simp [Finsupp.weight_single]

theorem finsuppEq_61 {σ : Type} [DecidableEq σ] (w : σ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => if v = w then (1 : ℤ) else 0) a = a w := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, Finsupp.add_apply, Nat.cast_add]
  | single v k =>
    rw [Finsupp.weight_single, Finsupp.single_apply]
    split_ifs <;> simp

variable {ι φ : Type} {s : ℕ}

def inrAux_21 : ArithCarrier ι φ s → ℕ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

theorem wittVectorCastRingHom (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ) (m : ℕ) (c : ℤ) :
    WVD.AnalyticAtH (p := p) (WVD.mvP14 K u) 0 m (c : WittVector p (psIdl K (fun _ : ArithCarrier ι φ s => n))) :=
        fun j _ => by
  have e : (c : WittVector p (psIdl K (fun _ : ArithCarrier ι φ s => n))) =
      WittVector.map (Int.castRingHom _) (c : WittVector p ℤ) := (map_intCast _ c).symm
  rw [e, WittVector.map_coeff, zero_mul, eq_intCast,
      ← map_intCast (C : K →+* psIdl K (fun _ : ArithCarrier ι φ s => n))]
  exact WVD.mvPMem u _

omit [Fact p.Prime] in
theorem aevalEqGtInl (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ) (γ : ℤ) (l : ι)
    (h : ∀ j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    WVD.AnalyticAtH (WVD.mvP14 K u) γ m (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l)) := fun j _ => by
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs with hj
  · exact WVD.monotoneMvP u (h j hj) (WVD.mvPMem2 u _)
  · exact zero_mem _

omit [Fact p.Prime] in
theorem wittVector_89 (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ) (γ : ℤ)
    (h : ∀ j (hj : 0 < j ∧ j < n), u ⟨(evalIff5, j), hj.2⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    WVD.AnalyticAtH (WVD.mvP14 K u) γ m (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n) := fun j _ => by
  simp only [wittVector_26, WittVector.coeff_mk]
  split_ifs with hj
  · exact WVD.monotoneMvP u (h j hj) (WVD.mvPMem2 u _)
  · exact zero_mem _

theorem wittVectorUnfold (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ) {γ : ℤ} (hγ : 0 ≤ γ) (kkA m : ℕ)
    (hν : WVD.AnalyticAtH (WVD.mvP14 K u) γ m (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n)) :
    WVD.AnalyticAtH (WVD.mvP14 K u) (((n : ℤ) - 1) * γ) m (wittVector_5 (ι := ι) (φ := φ) (s := s) p K n kkA) := by
  unfold wittVector_5
  refine WVD.AnalyticAtH.mprA fun i hi => ?_
  have hi' : (i : ℤ) ≤ (n : ℤ) - 1 := by have := Finset.mem_range.1 hi; omega
  exact (((wittVectorCastRingHom u m _).mul (hν.pow i)).ofeqA (zero_add _)).mono (WVD.monotoneMvP u)
    (mul_le_mul_of_nonneg_right hi' hγ)

theorem aevalEqInl_8 (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ) (integerAux_31 : ℤ) {γ : ℤ}
    (hγ : 0 ≤ γ) (l : ι)
    (kkA j : ℕ) (hx : WVD.AnalyticAtH (WVD.mvP14 K u) integerAux_31 j (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l)))
    (hν : WVD.AnalyticAtH (WVD.mvP14 K u) γ j (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n)) :
    (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l) * wittVector_5 p K n kkA).coeff j ∈
      (WVD.mvP14 K u).F ((integerAux_31 + ((n : ℤ) - 1) * γ) * (p : ℤ) ^ j) :=
  (hx.mul (wittVectorUnfold u hγ kkA j hν)) j le_rfl

theorem aevalElimInr_2 (k : ℕ) (τ : ι → ℝ) :
    aevalEqInl_3 (s := s) (φ := φ) p K n k τ = aeval fun v : inrE (fun _ : ι => n) =>
      (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl v.1.1) * wittVector_5 p K n (zilberHeights n k τ v.1.1)).coeff
          v.1.2 := rfl

theorem elimInrAevalEq (k : ℕ) (τ : ι → ℝ) (l : ι) (j : ℕ) (hj : j < n) :
    aevalEqInl_3 (s := s) (φ := φ) p K n k τ (X (⟨(l, j), hj⟩ : inrE (fun _ : ι => n))) =
      (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l) * wittVector_5 p K n (zilberHeights n k τ l)).coeff j :=
  aeval_X _ _

theorem monomialFinsupp (k : ℕ) (τ : ι → ℝ) (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ)
    (G : inrE (fun _ : ι => n) → ℤ)
    (hG : ∀ v : inrE (fun _ : ι => n), (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl v.1.1) *
      wittVector_5 p K n (zilberHeights n k τ v.1.1)).coeff v.1.2 ∈ (WVD.mvP14 K u).F (G v))
    (a : ProjH (fun _ : ι => n)) (c : K) :
    aevalEqInl_3 (s := s) (φ := φ) p K n k τ (monomial a c) ∈ (WVD.mvP14 K u).F (Finsupp.weight G a) := by
  rw [aevalElimInr_2]
  have hC : ∀ c : K, algebraMap K (psIdl K (fun _ : ArithCarrier ι φ s => n)) c ∈ (WVD.mvP14 K u).F 0 :=
      fun c => by
    rw [MvPolynomial.algebraMap_eq]
    exact WVD.mvPMem u c
  exact WVD.MulSubgroups.mvPLeSupp (WVD.mvP14 K u) (WVD.monotoneMvP u) hC G _ _ _ (fun v _ => hG v)
    fun b hb => le_of_eq (by rw [Finset.mem_singleton.1 (support_monomial_subset hb)])

theorem asSumMapSum_2 (k : ℕ) (τ : ι → ℝ) (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ)
    (hx : ∀ l j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ 0)
    (hν : ∀ j (hj : 0 < j ∧ j < n), u ⟨(evalIff5, j), hj.2⟩ ≤ 0) (P : psIdl K (fun _ : ι => n)) :
    aevalEqInl_3 (s := s) (φ := φ) p K n k τ P ∈ (WVD.mvP14 K u).F 0 := by
  rw [P.as_sum, map_sum]
  refine sum_mem fun a _ => ?_
  have hG : ∀ v : inrE (fun _ : ι => n), (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl v.1.1) *
      wittVector_5 p K n (zilberHeights n k τ v.1.1)).coeff v.1.2 ∈ (WVD.mvP14 K u).F ((fun _ => 0) v) := fun v =>
    WVD.monotoneMvP u (le_of_eq (by simp))
      (aevalEqInl_8 u 0 le_rfl v.1.1 _ v.1.2
        (aevalEqGtInl u 0 v.1.1 (fun j hj => (hx _ j hj).trans (by simp)) _)
        (wittVector_89 u 0 (fun j hj => (hν j hj).trans (by simp)) _))
  have h := monomialFinsupp k τ u _ hG a (P.coeff a)
  rwa [finsuppEqZero_4] at h

/-- 逐步推得和的归属条件。 -/
theorem monomialSubmodDep (k : ℕ) (τ : ι → ℝ) (padicIntDistinct : ArithCarrier ι φ s → ℕ) (c : ι → ℕ) (g : ℕ)
    (hc : ∀ l, padicIntDistinct (Sum.inl l) ≤ c l) (hg : padicIntDistinct evalIff5 ≤ g) (a : ProjH (fun _ : ι => n)) (c₀ : K) :
    aevalEqInl_3 (s := s) (φ := φ) p K n k τ (monomial a c₀) ∈ smDep p _ K (fun l => (padicIntDistinct l : ℝ))
      (idlEqP p (fun l => (c l : ℝ)) a + ((n : ℝ) - 1) * idlEqP p (fun _ => (g : ℝ)) a) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ := fun v => ((padicIntDistinct v.1.1 * p ^ v.1.2 : ℕ) : ℤ) with hu
  have hG : ∀ v : inrE (fun _ : ι => n), (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl v.1.1) *
      wittVector_5 p K n (zilberHeights n k τ v.1.1)).coeff v.1.2 ∈ (WVD.mvP14 K u).F
        ((fun v : inrE (fun _ : ι => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ) +
          ((n : ℤ) - 1) * ((g * p ^ v.1.2 : ℕ) : ℤ)) v) := fun v =>
    WVD.monotoneMvP u (le_of_eq (by push_cast; ring))
      (aevalEqInl_8 u (c v.1.1) (Nat.cast_nonneg g) v.1.1 _ v.1.2
        (aevalEqGtInl u _ v.1.1 (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc v.1.1) (by positivity)) _)
        (wittVector_89 u _ (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)) _))
  have h := qMemSubmodDep_14 padicIntDistinct (monomialFinsupp k τ u _ hG a c₀)
  rw [finsuppEq_44, WVD.finsupp2, WVD.finsupp2] at h
  refine depIffSupp.2 fun b hb => (depIffSupp.1 h b hb).trans (le_of_eq ?_)
  have subalgebraAux_29 := powEqFinsupp_2 (p := p) c a
  have Eval6 := powEqFinsupp_2 (p := p) (fun _ : ι => g) a
  rw [div_eq_iff (pow_pos hp n).ne']
  push_cast
  linear_combination -subalgebraAux_29 - ((n : ℝ) - 1) * Eval6

theorem wittVector_79 (hn : 0 < n) (kkA : ℕ) :
    (wittVector_5 (ι := ι) (φ := φ) (s := s) p K n kkA).coeff 0 = 1 := by
  let c₀ : WittVector p (psIdl K (fun _ : ArithCarrier ι φ s => n)) →+* psIdl K (fun _ : ArithCarrier ι φ s => n) :=
    { toFun := fun x => x.coeff 0
      map_one' := by simp
      map_mul' := fun x y => WittVector.mul_coeff_zero x y
      map_zero' := by simp
      map_add' := fun x y => WittVector.add_coeff_zero x y }
  have hν : c₀ (wittVector_26 p K n) = 0 := by simp [c₀, wittVector_26]
  have e : (wittVector_5 (ι := ι) (φ := φ) (s := s) p K n kkA).coeff 0 = c₀ (wittVector_5 p K n kkA) := rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [e, wittVector_5, map_sum, Finset.sum_range_succ']
  simp [hν]

omit [Fact p.Prime] in
theorem aevalEqEqElimInr_6 {σ : Type} (hn : 0 < n) (l : σ) :
    (aevalId p (fun _ : σ => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : inrE (fun _ : σ => n)) := by
  simp only [aevalId, WittVector.coeff_mk]
  exact dite_eq_left hn

theorem grpOverRename_2 (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) :
    (aevalEqInl_3 (s := s) (φ := φ) p K n k τ).comp (grpOver p (fun _ : ι => n) K) =
      (grpOver p (fun _ : ArithCarrier ι φ s => n) K).comp (rename Sum.inl) := by
  refine MvPolynomial.algHom_ext fun l => ?_
  have e : aevalEqInl_3 (s := s) (φ := φ) p K n k τ ((aevalId p (fun _ : ι => n) K l).coeff 0) =
      (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l)).coeff 0 :=
    ((congrArg _ (aevalEqEqElimInr_6 hn l)).trans (elimInrAevalEq k τ l 0 hn)).trans
      (by rw [WittVector.mul_coeff_zero, wittVector_79 hn, mul_one])
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, grpOver, grpOver, aeval_X, aeval_X, map_pow, e]

end

open Classical in
/-- 逐步推得条件 PrimeRestrictSupportCond。 -/
theorem castPosOut : PrimeRestrictSupportCond := by
  intro ι φ _ _ n s k hn τ p _ K _ P
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine ⟨?_, ?_, fun d e hd he => ⟨?_, ?_⟩, fun U => ?_⟩
  ·
    have h := asSumMapSum_2 (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => if v = tendstoAtTop n hn then (1 : ℤ) else 0)
      (fun l j hj => (ite_eq_right fun e => Sum.inl_ne_inr (congrArg (fun v => v.1.1) e)).le)
      (fun j hj => (ite_eq_right fun e => hj.1.ne' (congrArg (fun v => v.1.2) e)).le) P
    rw [mem_restrictSupport_iff]
    intro b hb
    have h1 := WVD.mvPIffSupp.1 h b hb
    rw [finsuppEq_61] at h1
    show b (tendstoAtTop n hn) = 0
    omega
  ·
    have h := asSumMapSum_2 (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => ((inrAux_21 (ι := ι) (φ := φ) (s := s) v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
          (fun l j hj => by simp [inrAux_21])
      (fun j hj => by simp [inrAux_21, evalIff5]) P
    have h' := qMemSubmodDep_14 inrAux_21 h
    have hω : ∀ l, algebraicIndependent_2 (ι := ι) (φ := φ) (s := s) l ≤ (inrAux_21 l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [algebraicIndependent_2, inrAux_21]
    refine depIffSupp.2 fun b hb => (suppLeSumLe hω b).trans
        ((depIffSupp.1 h' b hb).trans (le_of_eq (by simp)))
  ·
    have hω : ∀ l, inlInr_3 (ι := ι) (φ := φ) (s := s) n k τ l ≤ (inlInr_14 n k τ l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [inlInr_3, inlInr_14]
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : aevalEqInl_3 (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ smDep p _ K
        (fun l => (inlInr_14 n k τ l : ℝ))
        (idlEqP p (fun l => (zilberHeights n k τ l : ℝ)) a + ((n : ℝ) - 1) * idlEqP p 1 a) := by
      have := monomialSubmodDep (s := s) (φ := φ) (p := p) (K := K) k τ (inlInr_14 n k τ)
          (zilberHeights n k τ) 1
        (fun l => le_rfl) (by simp [inlInr_14, evalIff5]) a (P.coeff a)
      rw [Nat.cast_one] at this
      exact this
    refine depIffSupp.2 fun b hb => (suppLeSumLe hω b).trans ((depIffSupp.1 h b hb).trans ?_)
    exact add_le_add (depIffSupp.1 he a ha) (mul_le_mul_of_nonneg_left (depIffSupp.1 hd a ha) hn1)
  ·
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : aevalEqInl_3 (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ smDep p _ K 1
        (idlEqP p 1 a + ((n : ℝ) - 1) * idlEqP p 1 a) := by
      have := monomialSubmodDep (s := s) (φ := φ) (p := p) (K := K) k τ (fun _ => 1)
          (fun _ => 1) 1
        (fun l => le_rfl) le_rfl a (P.coeff a)
      simp only [Nat.cast_one] at this
      exact this
    refine depIffSupp.2 fun b hb => (depIffSupp.1 h b hb).trans ?_
    calc idlEqP p 1 a + ((n : ℝ) - 1) * idlEqP p 1 a = n * idlEqP p 1 a := by ring
      _ ≤ n * d := mul_le_mul_of_nonneg_left (depIffSupp.1 hd a ha) (Nat.cast_nonneg n)
  ·
    rw [map_rename]
    exact AlgHom.congr_fun (grpOverRename_2 hn k τ) _

end Arithmetic.E.ConstStmt

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial

namespace IsWeightedHomogOneWeightedTheory

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)

def inlInr_46 (v : inrE (fun _ : ArithCarrier ι φ s => n)) : ℤ := ((inlInr_14 n k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)

def dep18 : WVD.MulSubgroups (psIdl K (fun _ : ArithCarrier ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K
      (inlInr_46 (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := by
    change (1 : psIdl K _) ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_one _ _
  mul := by
    intro x y a b ha hb
    change _ ∈ weightedHomogeneousSubmodule K _ _ at ha hb ⊢
    rw [mem_weightedHomogeneousSubmodule] at ha hb ⊢
    exact ha.mul hb

omit [Fact p.Prime] in
theorem finsuppEqDep_3 (a : ProjH (fun _ : ArithCarrier ι φ s => n)) :
    Finsupp.weight (inlInr_46 p n k τ) a = (dep3 p n k τ a : ℤ) := by
  rw [dep3, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [inlInr_46]

omit [Fact p.Prime] in
theorem fMemSubmod {F : psIdl K (fun _ : ArithCarrier ι φ s => n)} {N : ℕ}
    (h : F ∈ (dep18 p K n k τ).F N) : F ∈ submodAux_111 p K n k τ N := by
  change F ∈ weightedHomogeneousSubmodule K _ _ at h
  rw [mem_weightedHomogeneousSubmodule] at h
  rw [submodAux_111, mem_restrictSupport_iff]
  intro a ha
  have h' := h (mem_support_iff.1 ha)
  rw [finsuppEqDep_3] at h'
  exact_mod_cast h'

omit [Fact p.Prime] in
theorem depAevalEq (l : ArithCarrier ι φ s) (m : ℕ) :
    WVD.AnalyticAtH (dep18 p K n k τ) (inlInr_14 n k τ l) m (aevalId p (fun _ : ArithCarrier ι φ s => n) K l) := by
  intro j _
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs with h
  · change _ ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    convert isWeightedHomogeneous_X K (inlInr_46 p n k τ) (⟨(l, j), h⟩ : inrE (fun _ : ArithCarrier ι φ s =>
      n)) using 1
    simp [inlInr_46]
  · exact zero_mem _

theorem finsuppWeight_9 (E : ℕ) (a : ι →₀ ℕ) (h : Finsupp.weight (zilberHeights n k τ) a ≤ E) :
    Finsupp.weight (inlInr_14 (φ := φ) (s := s) n k τ)
      (Finsupp.mapDomain Sum.inl a + Finsupp.single (evalIff5 : ArithCarrier ι φ s)
          (E - Finsupp.weight (zilberHeights n k τ) a)) = E := by
  rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul]),
        Finsupp.sum_single_index (by simp)]
  change (a.sum fun l c => c • zilberHeights n k τ l) + (E - Finsupp.weight (zilberHeights n k τ) a) • 1 = E
  rw [← Finsupp.weight_apply, smul_eq_mul, mul_one]
  omega

theorem supportEqFinsupp_2 (S : ArithCarrier ι φ s →₀ ℕ) :
    ∑ v ∈ S.support, (S v : ℤ) * (inlInr_14 n k τ v : ℤ) = (Finsupp.weight (inlInr_14 n k τ) S : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp
end

section
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ}

theorem finsuppGtPow {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ t, WVD.AnalyticAtH Φ (γ v) m (f v)) :
    WVD.AnalyticAtH Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact WVD.AnalyticAtH.ackMem
  | insert v t hvAux ih =>
    rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
end

end IsWeightedHomogOneWeightedTheory

end Arithmetic.E.ConstStmt

end

end
end

/- P.M22463 -/
section
section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial NumberField
open Arithmetic.E.ConstStmt (ArithCarrier ArithCarrier_3 evalIff5 inrA mvPolySupport zilberHeights trEqMul mvPolySupport_2 subgroupAux_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPoly)

section
variable {ι κ : Type} {s : ℕ}

def mvPolyAux_138 (u : ℕ → ι) : ℕ → Unit → MvPolynomial ι ℤ := fun j _ => X (u j)

def mvPolyAux_70 (n k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) : ArithCarrier ι Unit s → ℝ := inlSubgroup n k τ (mvPolyAux_138 u)

def arithmeticAllDegreesForm_6 (s : ℕ) (j : ℕ) : ArithCarrier ι Unit s := inrAevalIff s j ()

def mvPolyAux_76 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    MvPolynomial (ArithCarrier ι Unit s) R :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (evalIff5 : ArithCarrier ι Unit s)
      (E - Finsupp.weight w a))
    (U.coeff a)

def relativeLogHeight {R : Type} [CommRing R] (n k : ℕ) (τ : ι → ℝ) (E : κ → ℕ) (ρ : κ → MvPolynomial ι R)
    (u : ℕ → ι) :
    ArithCarrier_3 κ Unit s → MvPolynomial (ArithCarrier ι Unit s) R
  | Sum.inl i => mvPolyAux_76 (zilberHeights n k τ) (E i) (ρ i)
  | Sum.inr ((j, f), a) => (![X (Sum.inl (u j)) - X (inrA j f 0) * X (inrA j f 1),
      X (inrA j f 2) * X evalIff5 + X (inrA j f 3) * X (inrA j f 0) - 1] : Fin 2 →
          MvPolynomial (ArithCarrier ι Unit s) R) a
end

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

def eeA (q : ℕ) (x : 𝓞 F) : ℕ := Nat.log q ⌊house (x : F)⌋₊

def arithmeticAllDegreesForm_3 (s : ℕ) (z : ι → 𝓞 F) (u : ℕ → ι) (M : 𝓞 F) : 𝓞 F := M * ∏ j : Fin s, z (u j)

def inlInr_19 (n k q : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) : ArithCarrier ι Unit s → 𝓞 F
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, _), a)) => (![z (u j), (q : 𝓞 F) ^ eeA q (z (u j)),
      (q : 𝓞 F) ^ (logMvPoly n k q J + eeA q (z (u j)) + 1) - c j * z (u j), c j] : Fin 4 → 𝓞 F) a

def inlInr_20 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) : ArithCarrier ι Unit s → ℕ
  | Sum.inl l => logMvPoly n k q J * zilberHeights n k τ l
  | Sum.inr (Sum.inl _) => logMvPoly n k q J
  | Sum.inr (Sum.inr ((j, _), a)) => (![eeA q (z (u j)), logMvPoly n k q J * zilberHeights n k τ (u j),
                                       eeA q (z (u j)) + 1,
      logMvPoly n k q J + 1] : Fin 4 → ℕ) a

def supportSup_2 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (i : κ) : ℕ :=
  (ρ i).support.sup fun a => Finsupp.weight (zilberHeights n k τ) a
end Field

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial NumberField
open Arithmetic.modularCard (varLocalHeight)
open Arithmetic.E.ConstStmt (ArithCarrier ArithCarrier_3 evalIff5 inrA mvPolySupport zilberHeights trEqMul mvPolySupport_2 subgroupAux_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPoly)

def rkExp2 (F : Type) [Field F] [NumberField F] : ℝ :=
  2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F)

def NumFieldInfinitePlaceCond_31 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 →
    ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ rkExp2 F * w (u : F)

def CardMvPolyCond_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (z (u j)) / J)) →
    M ≠ 0 → logNorm M ≤ k * J →
  (∀ l, 0 ≤ τ l) ∧ (∀ l, 0 ≤ mvPolyAux_70 (s := s) n k τ u l ∧ mvPolyAux_70 (s := s) n k τ u l ≤ 1 / 4) ∧
  (∀ j < s, g j ≤ trEqMul k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ arithmeticAllDegreesForm_3 s z u M ∧ logNorm (z (u j)) ≤ mvPolySupport_2 k * J / 4 ∧
    0 ≤ inrAevalIff_2 k γ j ∧ inrAevalIff_2 k γ j + 1 / (trEqMul k : ℝ) ≤ g j * (logNorm (z (u j)) / (mvPolySupport_2 k * J)) ∧ γ j ≤
        (k : ℝ) ^ 2 / 4) ∧
  arithmeticAllDegreesForm_3 s z u M ≠ 0 ∧ logNorm (arithmeticAllDegreesForm_3 s z u M) ≤ trEqMul k * (mvPolySupport_2 k * J)

def NumFieldCardCond_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (AevalEqSubmodSystem Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ)
    (c : ℕ → 𝓞 F), 0 < J → Q' + 1 ≤ AevalEqSubmodSystem → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ i, TotalDegreeCoeffCond k AevalEqSubmodSystem J (ρ i) ∧ eval z (ρ i) = 0) → q.Prime →
  (∀ i : ArithCarrier_3 κ Unit s, TotalDegreeCoeffCond (trEqMul k) Q' (mvPolySupport_2 k * J) (relativeLogHeight n k τ (supportSup_2 n k τ ρ) ρ u i) ∧
    aeval (fun l => (inlInr_19 n k q J z u c l : F) / (q : F) ^ inlInr_20 n k q J τ z u l)
        (relativeLogHeight n k τ (supportSup_2 n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, inlInr_19 n k q J z u c (arithmeticAllDegreesForm_6 (ι := ι) s j) = z (u j)

/-- 规定多元多项式所需满足的全称条件。 -/
def NumFieldMvPolyCond_33 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
    (n s k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ i : ArithCarrier_3 κ Unit s, MvPolynomial.map σ (relativeLogHeight n k τ (supportSup_2 n k τ ρ) ρ u i) =
      relativeLogHeight n k τ (supportSup_2 n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u i) ∧
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (zilberHeights n k τ) a ≤ supportSup_2 n k τ ρ i) ∧
    supportSup_2 n k τ ρ i ≤ (n + 1) * k ^ 3

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.E.ConstStmt (ArithCarrier ArithCarrier_3 evalIff5 inrA mvPolySupport zilberHeights trEqMul mvPolySupport_2 subgroupAux_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPoly)

def CardMvPolyCond_4 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
      (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
        (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (zilberHeights n k τ) a ≤ E i) ∧
      E i ≤ (n + 1) * k ^ 3) →
  ∀ (m : WittVectorSubfieldCarrier p) (z' : ArithCarrier ι Unit s → WittVectorSubfieldCarrier p), m * z' evalIff5 = 1 →
    SubmodSubfieldSubfieldCond p n s (trEqMul k) z' (relativeLogHeight n k τ E ρ u) (arithmeticAllDegreesForm_6 s) g (mvPolyAux_70 n k τ u) (inrAevalIff_2 k γ) →
    SubmodSubfieldSubfieldCond p n s k (fun l => m ^ zilberHeights n k τ l * z' (Sum.inl l)) ρ u g τ γ

def PrimeCoprimeCond_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (q : ℕ), q.Coprime p → IsUnit ((q : ℕ) : WittVectorSubfieldCarrier p)

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial NumberField
open Arithmetic.modularCard (varLocalHeight)
open Arithmetic.E.ConstStmt (ArithCarrier ArithCarrier_3 evalIff5 inrA mvPolySupport zilberHeights trEqMul mvPolySupport_2 subgroupAux_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPoly)

theorem arithmeticAllDegreesForm_29 (h : NumFieldInfinitePlaceCond) : NumFieldInfinitePlaceCond_31 :=
  fun F _ _ a u hu => h F a u hu

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

end
end

/- P.M85750 -/
section
section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial NumberField
open Arithmetic.modularCard (varLocalHeight)
open Arithmetic.E.ConstStmt (ArithCarrier ArithCarrier_3 evalIff5 inrA mvPolySupport mvPolySupport_3 zilberHeights trEqMul mvPolySupport_2 subgroupAux_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPoly)

def NumFieldMaxCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  (x ≠ 0 → 1 ≤ house (x : F)) ∧ (∀ w : InfinitePlace F, w (x : F) ≤ house (x : F)) ∧
  (∃ w : InfinitePlace F, house (x : F) = w (x : F)) ∧
  0 ≤ logNorm x ∧ logNorm x ≤ varLocalHeight x ∧ logNorm (x * y) ≤ logNorm x + logNorm y

def MvPolyCond_3 : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι), 0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l, (mvPolySupport n k : ℝ) * τ l ≤ zilberHeights n k τ l ∧ zilberHeights n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ l : ArithCarrier ι Unit s, 0 ≤ mvPolyAux_70 (s := s) n k τ u l ∧ mvPolyAux_70 (s := s) n k τ u l ≤ 1 / 4) ∧
  ∀ j : Fin s, mvPolyAux_70 (s := s) n k τ u (inrA j () 1) = zilberHeights n k τ (u j) * subgroupAux_14 n k

def NumFieldCond_30 : Prop := NumFieldMaxCond → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (z (u j)) / J)) →
    M ≠ 0 → logNorm M ≤ k * J →
  (∀ j < s, g j ≤ trEqMul k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ arithmeticAllDegreesForm_3 s z u M ∧ logNorm (z (u j)) ≤ mvPolySupport_2 k * J / 4 ∧
    0 ≤ inrAevalIff_2 k γ j ∧ inrAevalIff_2 k γ j + 1 / (trEqMul k : ℝ) ≤ g j * (logNorm (z (u j)) / (mvPolySupport_2 k * J)) ∧ γ j ≤
        (k : ℝ) ^ 2 / 4) ∧
  arithmeticAllDegreesForm_3 s z u M ≠ 0 ∧ logNorm (arithmeticAllDegreesForm_3 s z u M) ≤ trEqMul k * (mvPolySupport_2 k * J)

def NumFieldPrimeCond_11 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ mvPolySupport_3 k * J → (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l : ι, inlInr_20 (s := s) n k q J τ z u (Sum.inl l) * Real.log q ≤
      mvPolyAux_70 (s := s) n k τ u (Sum.inl l) * (mvPolySupport_2 k * J) ∧
    Q' * (varLocalHeight (inlInr_19 (s := s) n k q J z u c (Sum.inl l)) - inlInr_20 (s := s) n k q J τ z u
        (Sum.inl l) * Real.log q) ≤
      mvPolySupport_2 k * J) ∧
  inlInr_20 (s := s) n k q J τ z u evalIff5 * Real.log q ≤ mvPolyAux_70 (s := s) n k τ u evalIff5 * (mvPolySupport_2 k * J) ∧
    Q' * (varLocalHeight (inlInr_19 (s := s) n k q J z u c evalIff5) - inlInr_20 (s := s) n k q J τ z u evalIff5 * Real.log q) ≤
        mvPolySupport_2 k * J

def NumFieldPrimeCond_14 : Prop := NumFieldMaxCond → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ mvPolySupport_3 k * J → Q' * Real.log q ≤ mvPolySupport_2 k * J →
        (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 0 ∨ a = 1 →
    inlInr_20 (s := s) n k q J τ z u (inrA j () a) * Real.log q ≤
        mvPolyAux_70 (s := s) n k τ u (inrA j () a) * (mvPolySupport_2 k * J) ∧
    Q' * (varLocalHeight (inlInr_19 (s := s) n k q J z u c (inrA j () a)) - inlInr_20 (s := s) n k q J τ z u
        (inrA j () a) * Real.log q) ≤
      mvPolySupport_2 k * J

def NumFieldPrimeCond_10 : Prop := NumFieldMaxCond → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ mvPolySupport_3 k * J → Q' * Real.log q ≤ mvPolySupport_2 k * J → Q' * Real.log (3 + rkExp2 F) ≤
        mvPolySupport_2 k * J →
    (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    (∀ j : Fin s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (logMvPoly n k q J + eeA q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤
          rkExp2 F * w (z (u j) : F)) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 2 ∨ a = 3 →
    inlInr_20 (s := s) n k q J τ z u (inrA j () a) * Real.log q ≤
        mvPolyAux_70 (s := s) n k τ u (inrA j () a) * (mvPolySupport_2 k * J) ∧
    Q' * (varLocalHeight (inlInr_19 (s := s) n k q J z u c (inrA j () a)) - inlInr_20 (s := s) n k q J τ z u
        (inrA j () a) * Real.log q) ≤
      mvPolySupport_2 k * J

def NumFieldMvPolyCond_73 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (AevalEqSubmodSystem Q' : ℕ) (J : ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ), 0 < J →
      Q' + 1 ≤ AevalEqSubmodSystem →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, TotalDegreeCoeffCond k AevalEqSubmodSystem J (ρ i)) →
  ∀ i : ArithCarrier_3 κ Unit s, TotalDegreeCoeffCond (trEqMul k) Q' (mvPolySupport_2 k * J) (relativeLogHeight n k τ (supportSup_2 n k τ ρ) ρ u i)

def NumFieldMvPolyCond_50 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ)
  (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ)
  (c : ℕ → 𝓞 F), q.Prime →
    (∀ i, eval z (ρ i) = 0) →
  (∀ i : ArithCarrier_3 κ Unit s,
    aeval (fun l => (inlInr_19 n k q J z u c l : F) / (q : F) ^ inlInr_20 n k q J τ z u l)
        (relativeLogHeight n k τ (supportSup_2 n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, inlInr_19 n k q J z u c (arithmeticAllDegreesForm_6 (ι := ι) s j) = z (u j)

def MvPolyCond_24 : Prop := ∀ (ι : Type) (s : ℕ) (R R' : Type) [CommRing R] [CommRing R'] (σ : R →+* R')
    (w : ι → ℕ) (E : ℕ)
  (U : MvPolynomial ι R), MvPolynomial.map σ (mvPolyAux_76 (s := s) w E U) =
      mvPolyAux_76 (s := s) w E (MvPolynomial.map σ U)

/-- 规定多元多项式所需满足的全称条件。 -/
def NumFieldMvPolyCond_70 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (zilberHeights n k τ) a ≤ supportSup_2 n k τ ρ i) ∧
    supportSup_2 n k τ ρ i ≤ (n + 1) * k ^ 3

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial NumberField
open Arithmetic.modularCard (varLocalHeight)
open Arithmetic.E.ConstStmt (ArithCarrier ArithCarrier_3 evalIff5 inrA mvPolySupport mvPolySupport_3 zilberHeights trEqMul mvPolySupport_2 subgroupAux_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPoly)

private theorem logNonneg5 {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (hJA : 0 < J)
    (h : varLocalHeight x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ varLocalHeight x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 hJA
  linarith

theorem logNonneg_27 (hH : NumFieldMaxCond) (hW : MvPolyCond_3) (hP : NumFieldCond_30) : CardMvPolyCond_3 := by
  intro F _ _ ι _ n s k _ hn hnk hs J z u g τ γ M hJA hz hu hM hMJ
  have inl57 : ∀ l, 0 ≤ τ l := fun l => logNonneg5 hJA (hz l).1
  exact ⟨inl57, (hW ι n s k τ u hn hnk fun l => ⟨inl57 l, (hz l).2⟩).2.1,
    hP hH F ι n s k hn hnk hs J z u g τ γ M hJA hz hu hM hMJ⟩

theorem arithmeticAllDegreesForm_28 (hS : NumFieldMvPolyCond_73) (hV : NumFieldMvPolyCond_50) : NumFieldCardCond_6 := by
  intro F _ _ ι κ _ _ n s k _ _ hn hnk _ AevalEqSubmodSystem Q' J z ρ u τ q c hJA hQ hτ hρ hq
  obtain ⟨hvan, hplAux⟩ := hV F ι κ n s k J z ρ u τ q c hq fun i => (hρ i).2
  exact ⟨fun i => ⟨hS F ι κ n s k hn hnk AevalEqSubmodSystem Q' J ρ u τ hJA hQ hτ (fun i => (hρ i).1) i, hvan i⟩, hplAux⟩

theorem supportSupFinCases (hM : MvPolyCond_24) (hW : NumFieldMvPolyCond_70) : NumFieldMvPolyCond_33 := by
  intro F _ _ ι κ _ _ n s k τ ρ u R _ σ hτ hρ
  refine ⟨?_, hW F ι κ n k τ ρ R σ hτ hρ⟩
  rintro (i | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hM ι s (𝓞 F) R σ (zilberHeights n k τ) (supportSup_2 n k τ ρ i) (ρ i)
  · fin_cases a <;> simp [relativeLogHeight]

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open NumberField

namespace OneLeHouseOfIsIntegralNormNormLeTheory

theorem valNonneg15 (a : ℤ) : 0 ≤ intHt a := Real.log_nonneg (le_max_left _ _)

theorem arithmeticBound (a b : ℤ) : intHt (a * b) ≤ intHt a + intHt b := by
  unfold intHt
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  refine max_le (one_le_mul_of_one_le_of_one_le ha hb) ?_
  rw [Int.cast_mul, abs_mul]
  exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem normHouse {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty (F →+* ℂ))
  have h := norm_norm_le_norm_mul_house_pow (x : F) σ
  have hcast : ((Algebra.norm ℤ x : ℤ) : ℝ) = ((Algebra.norm ℚ (x : F) : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]; push_cast; rfl
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  rw [hcast, ← Real.norm_eq_abs]
  calc ‖((Algebra.norm ℚ (x : F) : ℚ) : ℝ)‖ = ‖Algebra.norm ℚ (x : F)‖ := Rat.norm_cast_real _
    _ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) := h
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) := by
        exact mul_le_mul_of_nonneg_right (norm_embedding_le_house (x : F) σ)
          (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

end OneLeHouseOfIsIntegralNormNormLeTheory

open OneLeHouseOfIsIntegralNormNormLeTheory in
/-- 逐步推得条件 NumFieldMaxCond。 -/
theorem finrankFinrankPos : NumFieldMaxCond := by
  intro F _ _ x y
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine ⟨fun hx => one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe x)
      (RingOfIntegers.coe_ne_zero_iff.mpr hx), fun w => ?_, ?_, ?_, ?_, ?_⟩
  · rw [← w.norm_embedding_eq]
    exact norm_embedding_le_house _ _
  · obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun φ : F →+* ℂ => ‖φ (x : F)‖₊)
    refine ⟨InfinitePlace.mk φ, ?_⟩
    rw [InfinitePlace.apply, house_eq_sup', hφ, coe_nnNorm]
  · exact div_nonneg (valNonneg15 _) hd.le
  · unfold logNorm Arithmetic.modularCard.varLocalHeight intHt
    rw [div_le_iff₀ hd, mul_comm, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    refine max_le (one_le_pow₀ (le_max_left _ _)) ((normHouse x).trans ?_)
    exact pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _
  · unfold logNorm
    rw [map_mul, ← add_div]
    exact div_le_div_of_nonneg_right (arithmeticBound _ _) hd.le

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open MvPolynomial
open Arithmetic.E.ConstStmt (inrA mvPolySupport mvPolySupport_3 zilberHeights mvPolySupport_2 subgroupAux_14 inlSubgroup supportSup)

namespace SupportXCeilLeTheory

theorem powEq_111 (n k : ℕ) : (mvPolySupport n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [mvPolySupport]

theorem powLeRightLeTransLe {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) :
    zilberHeights n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold zilberHeights
  rw [Nat.ceil_le, powEq_111]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem valuePos_74 (k : ℕ) (hk : 1 ≤ k) : 0 < mvPolySupport_3 k ∧ mvPolySupport_3 k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h6Aux : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold mvPolySupport_3
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem valuePos_87 (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (mvPolySupport n k : ℝ) ∧ 1 / (mvPolySupport n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h8Aux : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [powEq_111]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) h8Aux⟩

theorem castMulCastOfNatLe (k : ℕ) (hk : 1 ≤ k) : (4 : ℝ) ≤ mvPolySupport_2 k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [mvPolySupport_2, Nat.cast_mul, Nat.cast_ofNat]
  linarith

theorem valueNonneg_253 (k : ℕ) (hk : 1 ≤ k) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    0 ≤ a / mvPolySupport_2 k ∧ a / mvPolySupport_2 k ≤ 1 / 4 := by
  have h4 := castMulCastOfNatLe k hk
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem subgroupNonneg_2 (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ subgroupAux_14 n k ∧ subgroupAux_14 n k ≤ 1 / 4 := by
  have := valuePos_74 k hk
  have := valuePos_87 n k hk
  exact valueNonneg_253 k hk (by linarith) (by linarith)

theorem subgroupLeMul (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * subgroupAux_14 n k ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have extAux_14 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * subgroupAux_14 n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold subgroupAux_14 mvPolySupport_3 mvPolySupport_2
    rw [powEq_111]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e]
  have := valueNonneg_253 k hk (a := 1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) (by positivity)
      (by linarith)
  simpa [mvPolySupport_2] using this.2

theorem subgroupNonneg {ι : Type} (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) (τ : ι → ℝ) (l : ι)
    (h : τ l ≤ 1 / 4) : 0 ≤ (zilberHeights n k τ l : ℝ) * subgroupAux_14 n k ∧ (zilberHeights n k τ l : ℝ) * subgroupAux_14 n k ≤
        1 / 4 := by
  have ht := subgroupNonneg_2 n k hk
  have hκ : (zilberHeights n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by exact_mod_cast powLeRightLeTransLe n k τ l h
  refine ⟨mul_nonneg (Nat.cast_nonneg _) ht.1, ?_⟩
  calc (zilberHeights n k τ l : ℝ) * subgroupAux_14 n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * subgroupAux_14 n k :=
        mul_le_mul_of_nonneg_right hκ ht.1
    _ ≤ 1 / 4 := subgroupLeMul n k hk hnk

theorem supportSupEq {ι : Type} (w : ι → ℕ) (i : ι) : supportSup w (X i : MvPolynomial ι ℤ) = w i := by
  simp [supportSup, support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

end SupportXCeilLeTheory

open SupportXCeilLeTheory in
/-- 用线性估计证明条件 MvPolyCond_3。 -/
theorem subgroupNonnegValuePos : MvPolyCond_3 := by
  intro ι n s k τ u hn hnk hτ
  have hk : 1 ≤ k := by omega
  have ht := subgroupNonneg_2 n k hk
  have he := valuePos_74 k hk
  have hr := valuePos_87 n k hk
  refine ⟨fun l => ⟨Nat.le_ceil _, powLeRightLeTransLe n k τ l (hτ l).2⟩, ?_, fun j => ?_⟩
  · intro l
    rcases l with l | (_ | ⟨⟨j, f⟩, a⟩)
    · exact subgroupNonneg n k hk hnk τ l (hτ l).2
    · exact ht
    · fin_cases a <;> simp only [mvPolyAux_70, inlSubgroup, mvPolyAux_138, supportSupEq] <;> simp
      · exact inv_le_one_of_one_le₀ (by linarith [castMulCastOfNatLe k hk])
      · simpa [one_div] using subgroupNonneg n k hk hnk τ (u j) (hτ (u j)).2
      · simpa [one_div] using valueNonneg_253 k hk (a := 1 / 4 + mvPolySupport_3 k) (by linarith) (by linarith)
      · simpa [one_div] using valueNonneg_253 k hk (a := 1 / (mvPolySupport n k : ℝ) + 2 * mvPolySupport_3 k) (by linarith)
            (by linarith)
  · simp [mvPolyAux_70, inlSubgroup, inrA, mvPolyAux_138, supportSupEq]

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open NumberField
open Arithmetic.modularCard (varLocalHeight)
open Arithmetic.E.ConstStmt (trEqMul mvPolySupport_2 inrAevalIff_2)

namespace ProdUnivEqProdRangeProdRangeSuccTheory

variable {F : Type} [Field F] [NumberField F]

theorem normFinrankEqZero (hH : NumFieldMaxCond) : logNorm (0 : 𝓞 F) = 0 := by
  obtain ⟨-, -, -, h0, h1, -⟩ := hH F 0 0
  have : varLocalHeight (0 : 𝓞 F) = 0 := by simp [Arithmetic.modularCard.varLocalHeight, NumberField.house]
  linarith

theorem normFinrankBound_3 (hH : NumFieldMaxCond) (M : 𝓞 F) (f : ℕ → 𝓞 F) (t : ℕ) :
    logNorm (M * ∏ i ∈ Finset.range t, f i) ≤ logNorm M + ∑ i ∈ Finset.range t, logNorm (f i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← mul_assoc]
    have := (hH F (M * ∏ i ∈ Finset.range t, f i) (f t)).2.2.2.2.2
    linarith

end ProdUnivEqProdRangeProdRangeSuccTheory

open ProdUnivEqProdRangeProdRangeSuccTheory in
/-- 清除分母后证明条件 NumFieldCond_30。 -/
theorem ltOfLtOfLeOneDivPos : NumFieldCond_30 := by
  intro hH F _ _ ι n s k hn hnk hsk J z u g τ γ M hJA hz hg hM hMJ
  have hk0Aux : 0 < k := lt_of_lt_of_le hn hnk
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk0Aux
  have hkAux : (0 : ℝ) < k := by linarith
  have hKNeIdeal : (k : ℝ) ≠ 0 := ne_of_gt hkAux
  have hinv : (0 : ℝ) < 1 / k := one_div_pos.mpr hkAux
  have hL : ∀ j, 0 ≤ logNorm (z (u j)) ∧ logNorm (z (u j)) ≤ J / 4 := by
    intro j
    obtain ⟨-, -, -, h0, h1, -⟩ := hH F (z (u j)) 1
    obtain ⟨h2, h3⟩ := hz (u j)
    exact ⟨h0, by nlinarith⟩
  have hNeA : ∀ j < s, z (u j) ≠ 0 := by
    intro j hj h0
    obtain ⟨-, hγ, hγ'⟩ := hg j hj
    rw [h0, normFinrankEqZero hH, zero_div, mul_zero] at hγ'
    linarith
  have hB : arithmeticAllDegreesForm_3 s z u M ≠ 0 := by
    unfold arithmeticAllDegreesForm_3
    refine mul_ne_zero hM ?_
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact hNeA j j.isLt
  have hscAux : ((mvPolySupport_2 k : ℕ) : ℝ) = 4 * k := by simp [mvPolySupport_2]
  have hkH : ((trEqMul k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [trEqMul]
  refine ⟨fun j hj => ?_, hB, ?_⟩
  · obtain ⟨hgjAux, hValueNonneg_24, hγ'⟩ := hg j hj
    have hMulEq_113 : (0 : ℝ) < 4 * k := by linarith
    have e1 : inrAevalIff_2 k γ j = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) := by simp [inrAevalIff_2, hscAux]
    refine ⟨?_, hNeA j hj, ?_, ?_, ?_, ?_, ?_⟩
    · show g j ≤ 1000 * k ^ 8
      exact le_trans hgjAux (le_trans (Nat.le_self_pow (by norm_num) k)
          (Nat.le_mul_of_pos_left _ (by norm_num)))
    · unfold arithmeticAllDegreesForm_3
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun i : Fin s => z (u i))
          (Finset.mem_univ ⟨j, hj⟩)) M
    · rw [hscAux]
      nlinarith [(hL j).2]
    · rw [e1]
      have : (0 : ℝ) < 1 / (2 * (k : ℝ)) := one_div_pos.mpr (by linarith)
      exact div_nonneg (by linarith) hMulEq_113.le
    · have e2 : (g j : ℝ) * (logNorm (z (u j)) / ((mvPolySupport_2 k : ℕ) * J)) =
          (g j * (logNorm (z (u j)) / J)) / (4 * k) := by
        rw [hscAux]; field_simp
      rw [e1, e2, hkH]
      have hmid : (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (8 * (k : ℝ) ^ 2) =
          (γ j + 1 / k) / (4 * k) := by
        field_simp; ring
      have hk2Aux : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk (by norm_num)
      have finsuppSingle_53 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (8 * (k : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have hdivAux : (γ j + 1 / k) / (4 * k) ≤ (g j * (logNorm (z (u j)) / J)) / (4 * k) := by gcongr
      linarith
    · have fieldRangeAux_3 : logNorm (z (u j)) / J ≤ 1 / 4 := by
        rw [div_le_iff₀ hJA]; linarith [(hL j).2]
      have hNormFinrankEqDivNonneg : 0 ≤ logNorm (z (u j)) / J := div_nonneg (hL j).1 hJA.le
      have hgk : (g j : ℝ) ≤ k := by exact_mod_cast hgjAux
      have := mul_le_mul hgk fieldRangeAux_3 hNormFinrankEqDivNonneg (by linarith)
      nlinarith
  · have hAlgMap8 : logNorm (arithmeticAllDegreesForm_3 s z u M) ≤ (k : ℝ) * J + k * (J / 4) := by
      unfold arithmeticAllDegreesForm_3
      rw [Fin.prod_univ_eq_prod_range (fun j => z (u j)) s]
      refine (normFinrankBound_3 hH M _ s).trans ?_
      have hsum : ∑ i ∈ Finset.range s, logNorm (z (u i)) ≤ ∑ _i ∈ Finset.range s, J / 4 :=
        Finset.sum_le_sum fun i _ => (hL i).2
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hs : (s : ℝ) ≤ k := by exact_mod_cast hsk
      have := mul_le_mul_of_nonneg_right hs (by linarith : (0 : ℝ) ≤ J / 4)
      linarith
    rw [hkH, hscAux]
    have hKBound_2 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk
    have := mul_le_mul_of_nonneg_right hKBound_2 (by positivity : (0 : ℝ) ≤ k * J)
    nlinarith

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open MvPolynomial

theorem tagA : MvPolyCond_24 := by
  intro ι s R R' _ _ σ w E U
  unfold mvPolyAux_76
  rw [map_sum]
  simp only [map_monomial, coeff_map]
  symm
  refine Finset.sum_subset (MvPolynomial.support_map_subset σ U) ?_
  intro a _ hna
  rw [mem_support_iff, coeff_map, not_not] at hna
  rw [hna, monomial_zero]

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

end
end

/- P.M99866 -/
section
noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Module Arithmetic.modularCard Arithmetic.F

def NumFieldFinrankCond_40 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), y ≠ 0 →
  (finrank ℚ F : ℝ) * AbcStatement.ht ((x : F) / y) + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) =
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (x : F)) (w (y : F)))

def NumFieldMvPolyCond_26 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)),
  G ≠ 0 → G.IsHomogeneous q → ∀ (x y : 𝓞 F) (H : ℝ),
      (∀ w : InfinitePlace F, H ≤ Real.log (max (w (x : F)) (w (y : F)))) →
    ∃ j : ℕ, j ≤ finrank ℚ F + q ∧ rangeCoeff G (-(j : 𝓞 F)) 1 ≠ 0 ∧
      ∀ w : InfinitePlace F, H - Real.log (2 * (finrank ℚ F + q + 1)) ≤
          Real.log (w ((x : F) + j * y))

def MvPolyIsHomogCond_17 : Prop := ∀ (R : Type) [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R),
  (∀ q, G.IsHomogeneous q → (mvPDvdEval j G).IsHomogeneous q) ∧
  (∀ x y : R, rangeCoeff (mvPDvdEval j G) (x + j * y) y = rangeCoeff G x y) ∧
  rangeCoeff (mvPDvdEval j G) 0 1 = rangeCoeff G (-j) 1 ∧
  (∀ (S : Type) [CommRing S] (f : R →+* S), map f (mvPDvdEval j G) = mvPDvdEval (f j) (map f G)) ∧
  mvPDvdEval (-j) (mvPDvdEval j G) = G

def MvPolySquarefreeCond : Prop := ∀ (K : Type) [Field K] (j : K) (G : MvPolynomial (Fin 2) K),
  Squarefree G → Squarefree (mvPDvdEval j G)

def NumFieldMvPolyCond_27 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (j : ℕ), G.IsHomogeneous q → 0 ≤ B → (∀ i, varLocalHeight (G.coeff i) ≤ B) →
    ∀ i, varLocalHeight ((mvPDvdEval (j : 𝓞 F) G).coeff i) ≤ B + q * Real.log (2 * (j + 1)) + Real.log (q + 1)

def MvPolyIsHomogCond_21 : Prop := ∀ (R : Type) [CommRing R] (q : ℕ) (G : MvPolynomial (Fin 2) R),
    G.IsHomogeneous q →
  (∀ i, (polynomialAux_7 G).coeff i =
    if i ≤ q then G.coeff (Finsupp.single 0 (q - i) + Finsupp.single 1 i) else 0) ∧
  ∀ (S : Type) [CommRing S] (f : R →+* S), polynomialAux_7 (map f G) = (polynomialAux_7 G).map f

def CharZeroMvPolyCond_23 : Prop := ∀ (K : Type) [Field K] [CharZero K] (q : ℕ)
    (G : MvPolynomial (Fin 2) K),
  G.IsHomogeneous q → Squarefree G → rangeCoeff G 0 1 ≠ 0 →
    (polynomialAux_7 G).natDegree = q ∧ (polynomialAux_7 G).Separable

def NumFieldPolyCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (f : Polynomial (𝓞 F))
    (B' : ℝ),
  1 ≤ q → f.natDegree = q → (f.map (algebraMap (𝓞 F) F)).Separable → 0 ≤ B' →
      (∀ i, varLocalHeight (f.coeff i) ≤ B') →
    ∃ (wittVectorSubfield_16 : 𝓞 F) (u w : Polynomial (𝓞 F)), wittVectorSubfield_16 ≠ 0 ∧ u * f + w * Polynomial.derivative f =
        Polynomial.C wittVectorSubfield_16 ∧
      varLocalHeight wittVectorSubfield_16 ≤ 8 * q ^ 2 * (B' + 1)

def NumFieldMvPolyCond_23 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (x y : 𝓞 F), y ≠ 0 → rangeCoeff G x y ≠ 0 →
    uniqueFactorMonoidAux (Ideal.span {rangeCoeff G x y}) ≤
      finrank ℚ F * heightOneSpectrumIntVal q G x y + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ)

def NumFieldMvPolyCond_19 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (a b a₁ μ : 𝓞 F), G.IsHomogeneous q → b ≠ 0 → μ ≠ 0 → a₁ * b = μ * a →
    heightOneSpectrumIntVal q G a₁ μ = heightOneSpectrumIntVal q G a b

def NumFieldMvPolyCond_28 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (j : ℕ) (x y : 𝓞 F), heightOneSpectrumIntVal q (mvPDvdEval (j : 𝓞 F) G) (x + j * y) y =
      heightOneSpectrumIntVal q G x y

def NumFieldMvPolyCond_17 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (x y : 𝓞 F), G.IsHomogeneous q → 0 ≤ B → (∀ i, varLocalHeight (G.coeff i) ≤ B) →
    varLocalHeight (rangeCoeff G x y) ≤ B + Real.log (q + 1) + q * max (varLocalHeight x) (varLocalHeight y)

def ArithCond_86 : Prop := NumFieldFinrankCond_62 → NumFieldFinrankCond_40
def ArithCond_184 : Prop := MvPolyIsHomogCond_17 → MvPolySquarefreeCond
def ArithCond_166 : Prop := MvPolyIsHomogCond_17 → NumFieldMvPolyCond_28

end Arithmetic.BinaryForms
end
end

/- P.M98974 -/
section
open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.MonicCond
open APF.PPM.WCP

def ArithMonicCondCond_4 (n q c m l : ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → ∀ T : ℕ, (m + 1) * (m + 2) * p ^ m ≤ T → ∃ x : ℝ≥0∞, 0 < x ∧ x < 1 ∧
    (q : ℝ≥0∞) * (∑ i : Fin n, WVD.eNNRealLeMetric (m := m) x (WVD.wittVector_10 p)
        (fun a => WVD.ProjH.wt (WVD.wittVector_8 p i) a < l * T)
      + ∑ i : Fin n, WVD.eNNRealLeMetric (m := m) x (WVD.wittVector_10 p)
          (fun a => (l + c) * T < WVD.ProjH.wt (WVD.wittVector_8 p i) a)
      + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, WVD.eNNRealLeMetric (m := m) x (WVD.wittVector_18 p)
          (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i,
              e i < WVD.ProjH.wt (WVD.wyA p i0) a))
    < WVD.eNNRealLeMetric (n := n) (m := m) x (WVD.wittVector_10 p) (fun _ => True)

def ArithMonicCondCond_6 (n q b c' : ℕ) : Prop :=
  8 * q * n ≤ 2 ^ b → 8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) ≤ 2 ^ c' →
    ∀ l : ℕ, ArithMonicCondCond_4 n q (b + 1 + 2 * c') (mBImpl b l) l
def LiftCountCond : Prop := ∀ n q b c' : ℕ, ArithMonicCondCond_6 n q b c'

def PrimeCharPCond_189 (n q c m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : ℕ), (m + 1) * (m + 2) * p ^ m ≤ T →
      ∀ (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)), ∃ P,
        WVD.elim2 B' m (l * T) ((l + c) * T) T P

def ArithMonicCondCond_3 : Prop := ∀ n q c m l : ℕ, ArithMonicCondCond_4 n (q + 1) c m l → PrimeCharPCond_189 n q c m l

def PrimeInfiniteCond_3 (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r T : ℕ), r < p →
    (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ sm14 p K m r l T s

def ArithMonicCondCond_2 : Prop := ∀ c m l : ℕ, PrimeCharPCond_189 2 3 c m l → PrimeInfiniteCond_3 (c + 2) m l

end Arithmetic.E.MonicCond
end
end

/- P.M05060 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
open APF.PPM (sig)
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex mulMemBall)

namespace SigCoeffMonomMulTheory

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

variable {r m : ℕ}

variable (p K r m) in
def algMap : Pt p (Fin 2) (psIdl K (arithmeticAux_2 r m)) :=
  ![aevalId p (arithmeticAux_2 r m) K LtA.coeffGt ^ r * aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_269 r),
    aevalId p (arithmeticAux_2 r m) K LtA.equivPerm_2 ^ r * aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_246 r)]

end SigCoeffMonomMulTheory
open SigCoeffMonomMulTheory

end Arithmetic.A
end
end

/- P.M18430 -/
section
namespace Arithmetic.WittVan

def factorialAux_119 (s m l : ℕ) : ℕ := fac5 2 m (2 * (8 * (m + 1) ^ 2 * (l + s)))

def factorialAux_7 (l : ℕ) : ℕ := factorialAux_119 (E.MonicCond.isAdicIdeal2 + 2) (E.MonicCond.inlAux_6 l) l

end Arithmetic.WittVan

open MvPolynomial
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP

def PrimeInfiniteCond (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p →
    ∃ P, P ≠ 0 ∧ P ∈ sm14 p K m r l (8 * (m + 1) ^ 2 : ℕ) s

def FactorialCond : Prop := ∀ s m l : ℕ, 0 < s → PrimeInfiniteCond s m l →
    modularCard.IsDomIsUnit (s + 1) l m (factorialAux_119 s m l)

end Arithmetic.WittVan
end
end

/- P.M00775 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP

def FactorialReduction : Prop := MvPIsHom → FactorialCond
def MonicReduction : Prop := FactorialCond → MvPMonic E.MonicCond.submodAux_50 E.MonicCond.inlAux_6 factorialAux_7

end Arithmetic.WittVan
end
end

/- P.M26972 -/
namespace Arithmetic.WittVan

theorem monicEliminationBounds : PrP64 ∧ FacMonic ∧ FacMonic5 ∧ FacMonic2 :=
  ⟨elimInrPoly, hGGHspan, evalGtLow, algebraicP⟩

end Arithmetic.WittVan

/- P.M81542 -/
namespace Arithmetic.WittVan

theorem polynomialSupportBounds : PrSupported ∧ PrMvP13 ∧ Ar84 :=
  ⟨suppSubalg, coeffZero, hdropHstart⟩

end Arithmetic.WittVan
