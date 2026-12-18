import Conjectures.Goldbach.AlreadFieldsFixed.WittEliminationDegree

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 借助平方零扩张及对偶数描述一阶提升，比较行列式与绝对值。 -/

/- P.M57360 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.One
open MvPolynomial NumberField Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.NumberFieldSide
/-- 要求所需的c存在。 -/
def IdealAbsNormCond {ι : Type} (q : ℕ) (x v : ι → ℚ) : Prop :=
  ∃ c : ℚ, 0 ≤ padicValRat q (q * c) ∧ ∀ l, 0 ≤ padicValRat q (v l / x l - c * padicValRat q (x l))
/-- 要求所需的S存在。 -/
def FinitePlaceInfinitePlaceCond {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → ℚ) (V : Matrix σ ι ℚ)
    (G : ℝ) : Prop :=
  ∃ (S : Finset Nat.Primes) (o : Nat.Primes → ℝ) (o' : ℝ), (∀ q ∉ S, o q = 0) ∧
    G ≤ ∑ q ∈ S, o q * Real.log (q : ℕ) + o' ∧ ∀ C : Matrix σ σ ℚ, C.det ≠ 0 →
      (∀ q : Nat.Primes, (∀ a, IdealAbsNormCond q x ((C * V) a)) → o q ≤ padicValRat q C.det) ∧
      ((∀ a l, |(C * V) a l / x l| ≤ 1) → o' ≤ -Real.log |(C.det : ℝ)|)
/-- 用幂运算定义arithmeticOne_2。 -/
def arithmeticOne_2 (K k L : ℕ) : ℕ := 10 ^ 12 * (K + 1) ^ 3 * k * (L + 1)
/-- 要求所需的γ存在。 -/
def PowerSeriesCoeffCond_3 {σ ι : Type} [Fintype σ] {d : ℕ} (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → ℚ)
    (v : Matrix σ (Fin d) ℚ) :
    Prop :=
  ∀ c : σ → ℚ, ∃ γ : Fin d → PowerSeries ℚ, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, aeval a (ξ i) = 0 → aeval γ (ξ i) = 0
/-- 取factorialAux_3为(d + 3).factorial ^ 6。 -/
def factorialAux_3 (d : ℕ) : ℕ := (d + 3).factorial ^ 6
/-- 要求所需的N存在。 -/
def SymbolBound : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ factorialAux_3 d ∧
  (∀ i, MatDer 2 (factorialAux_3 d) (ξ i)) ∧ ∀ (F : Type) [Field F] [NumberField F] (x₀ : F) (s : ℕ)
    (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
        LinearIndependent ℚ v.row →
    PowerSeriesCoeffCond_3 ξ (lmulCharpoly d x₀) v →
    FinitePlaceInfinitePlaceCond (fun i : {i // aeval (lmulCharpoly d x₀) (ξ i) ≠ 0} => aeval (lmulCharpoly d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, aeval (lmulCharpoly d x₀) (pderiv l (ξ i)) * v b l)
      (s * (AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d) - factorialAux_3 d)
end Arithmetic.One
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.One
open MvPolynomial NumberField Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.NumberFieldSide
/-- 要求所需的η存在。 -/
def PolyPowerSeriesCond : Prop := ∀ (L : Type) [Field L] (G : Polynomial (PowerSeries L)) (y : L),
  (G.map PowerSeries.constantCoeff).eval y = 0 →
      (G.map PowerSeries.constantCoeff).derivative.eval y ≠ 0 →
    ∃ η : PowerSeries L, G.eval η = 0 ∧ PowerSeries.constantCoeff η = y
/-- 用幂运算定义factorialAux_18。 -/
def factorialAux_18 (d n L : ℕ) : ℕ := arithmeticOne_2 (factorialAux_3 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3))
/-- 要求ValSMon。 -/
def MatIsSymmCases : Prop := ∀ (d n L m X s r : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (S : MvPIsLeft X (2 ^ 2 ^ L) s r (lmulCharpoly d x₀)), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 → s + r =
      d → 0 < s → 2 ≤ X →
  d + n + 2 ≤ L → AbcStatement.ht x₀ / (n + 2) ≤
      AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d →
  ((m + 2) ^ 2 ^ 2 ^ factorialAux_18 d n L : ℕ) * Real.log X ≤ AbcStatement.ht x₀ →
  ValSMon (2 ^ 2 ^ factorialAux_18 d n L) m (AbcStatement.ht x₀) S.imEqLm
end Arithmetic.One
end
end
section
noncomputable section
namespace Arithmetic.One
open Polynomial Arithmetic.submoduleMatrix.NumberFieldSide
section Symbols
variable {R : Type} [CommRing R] [Algebra ℚ R]
/-- 按条件分段定义matrixNatDegree。 -/
def matrixNatDegree (n : ℕ) (g : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if j.1 + 1 = n then -g.coeff i else if i.1 = j.1 + 1 then 1 else 0
/-- 由derivative构造derivativeAux。 -/
def derivativeAux (n : ℕ) (g : R[X]) : R[X] := ((n + 1 : ℚ)⁻¹) • derivative g
/-- 由aeval构造aevalDerivative。 -/
def aevalDerivative (n k : ℕ) (g : R[X]) : R[X] :=
  (aeval (matrixNatDegree n (derivativeAux n g)) (hasseDeriv k g)).charpoly
/-- 定义rangeCoeff_2的取值规则。 -/
def rangeCoeff_2 : ℕ → R[X] → List R
  | 0, _ => []
  | n + 1, g => (List.range (n + 1)).map g.coeff ++ rangeCoeff_2 n (derivativeAux n g) ++
      (List.range (n + 1)).flatMap fun k => rangeCoeff_2 n (aevalDerivative n k g)
/-- 以求和定义arithmeticOne_3。 -/
def arithmeticOne_3 {d : ℕ} (t : Fin d → R) : R[X] := X ^ d + ∑ i, C (t i) * X ^ (i : ℕ)
/-- 用幂运算定义rangeCoeffSymbols。 -/
def rangeCoeffSymbols {d : ℕ} (t : Fin d → R) : List R :=
  rangeCoeff_2 d (arithmeticOne_3 t) ++ rangeCoeff_2 d ((-1) ^ d * (arithmeticOne_3 t).comp (1 - X))
end Symbols
/-- 要求CommRing等条件同时成立。 -/
def MvPolyFactorialCond : Prop := (∀ (R S : Type) [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (d : ℕ)
    (t : Fin d → R), rangeCoeffSymbols (φ ∘ t) = (rangeCoeffSymbols t).map φ) ∧
  ∀ d : ℕ, let 𝒮 := rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
    𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, MatDer 2 (factorialAux_3 d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f
/-- 要求系数的上界。 -/
def CharZeroIsAlgClosedCond_12 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (G : L[X]) (n k : ℕ),
  G.natDegree ≤ n → G.eval 1 = 0 → (∀ b, (derivative G).eval b = 0 → 1 ≤ w (b - 1)) →
    w (G.coeff k) ≤ 4 ^ n * max 1 (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1) ∧
      (IsNonarchimedean w → w (G.coeff k) ≤ (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1))
/-- 由比值定义powerSeriesCoeff。 -/
def powerSeriesCoeff {L : Type} [Field L] (y : PowerSeries L) : L :=
  PowerSeries.coeff 1 y / PowerSeries.coeff 0 y
/-- 要求乘积恒等式。 -/
def IsDomainAevalCond : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R] (n : ℕ)
    (a : Fin n → R) (h : R[X]),
  (aeval (matrixNatDegree n (∏ i, (X - C (a i)))) h).charpoly = ∏ i, (X - C (h.eval (a i)))
/-- 要求所需的a存在。 -/
def CharZeroIsAlgClosedCond_24 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (n : ℕ)
    (g : (PowerSeries L)[X]),
  g.Monic → g.natDegree = n → (∀ s ∈ rangeCoeff_2 n g, PowerSeries.coeff 0 s = 0 → s = 0) →
    ∃ a : Fin n → PowerSeries L, g = ∏ i, (X - C (a i)) ∧
        (∀ i, PowerSeries.coeff 0 (a i) = 0 → a i = 0) ∧
      ∀ i j, PowerSeries.coeff 0 (a i) = PowerSeries.coeff 0 (a j) → a i = a j
/-- 要求powerSeriesCoeff的上界。 -/
def CharZeroIsAlgClosedCond_19 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x =
      0 → x ≠ 0 →
  (∀ s ∈ rangeCoeff_2 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (powerSeriesCoeff s) ≤ 1) →
    w (powerSeriesCoeff x) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n ∧
    ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w q = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      (∀ s ∈ rangeCoeff_2 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧
          w (powerSeriesCoeff s - ρ * e) < 1) →
      ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = (q : ℝ) ^ (-(e : ℝ)) ∧
          w (powerSeriesCoeff x - ρ * e) < 1
/-- 要求powerSeriesCoeff至多为一。 -/
def CharZeroIsAlgClosedCond_18 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x = 0 →
  IsNonarchimedean w → w (d.factorial : L) = 1 →
  (∀ s ∈ rangeCoeff_2 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (powerSeriesCoeff s) ≤ 1) → w (powerSeriesCoeff x) ≤ 1
/-- 要求该结论。 -/
def ArithOneCond : Prop := PolyPowerSeriesCond → IsDomainAevalCond → CharZeroIsAlgClosedCond_24
/-- 要求两项条件等条件同时成立。 -/
def ArithOneCond_2 : Prop := IsDomainAevalCond → CharZeroIsAlgClosedCond_24 → CharZeroIsAlgClosedCond_12 → CharZeroIsAlgClosedCond_19 ∧
    CharZeroIsAlgClosedCond_18
end Arithmetic.One
end
end
end

/- P.M31033 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.One
open Polynomial
namespace ArithOneCond
variable {L : Type} [Field L] [CharZero L]
/-- 要求所需的a存在。 -/
def PowerSeriesCoeffCond_5 (n : ℕ) (g : (PowerSeries L)[X]) : Prop :=
  ∃ a : Fin n → PowerSeries L, g = ∏ i, (X - C (a i)) ∧
      (∀ i, PowerSeries.coeff 0 (a i) = 0 → a i = 0) ∧
    ∀ i j, PowerSeries.coeff 0 (a i) = PowerSeries.coeff 0 (a j) → a i = a j
omit [CharZero L] in
/-- 改写后证明两项为零。 -/
theorem rEqZero_2 {n : ℕ} {g : (PowerSeries L)[X]} (hg : PowerSeriesCoeffCond_5 n g)
    {r : PowerSeries L}
    (hr : g.eval r = 0) (h0 : PowerSeries.constantCoeff r = 0) : r = 0 := by
  obtain ⟨a, rfl, ha, -⟩ := hg
  rw [eval_prod, Finset.prod_eq_zero_iff] at hr
  obtain ⟨i, -, hi⟩ := hr
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
  rw [hi] at h0 ⊢
  exact ha i (by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply])
/-- 改写后证明乘积恒等式。 -/
theorem derivativeEq_5 {R : Type} [CommRing R] [Algebra ℚ R] (n : ℕ) (g : R[X]) :
    C ((n : R) + 1) * derivativeAux n g = derivative g := by
  have h : C ((n : R) + 1) = algebraMap ℚ R[X] ((n : ℚ) + 1) := by
    rw [Polynomial.algebraMap_apply]; simp
  rw [h, ← Algebra.smul_def, derivativeAux, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
/-- 改写后证明系数恒等式。 -/
theorem derivativeEqCoeff_4 {R : Type} [CommRing R] [Algebra ℚ R] (n m : ℕ) (g : R[X]) :
    (derivativeAux n g).coeff m = ((n + 1 : ℚ)⁻¹ * (m + 1)) • g.coeff (m + 1) := by
  rw [derivativeAux, Polynomial.coeff_smul, coeff_derivative, mul_smul]
  congr 1
  rw [Algebra.smul_def, mul_comm]
  simp
/-- 改写后证明derivativeAux等条件同时成立。 -/
theorem derivativeEqN {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] {n : ℕ}
    {g : R[X]}
    (hg : g.Monic) (hd : g.natDegree = n + 1) :
    (derivativeAux n g).Monic ∧ (derivativeAux n g).natDegree = n := by
  have hle : (derivativeAux n g).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [derivativeEqCoeff_4, coeff_eq_zero_of_natDegree_lt
        (by rw [hd]; exact_mod_cast Nat.succ_lt_succ hm),
      smul_zero]
  have hn : (derivativeAux n g).coeff n = 1 := by
    rw [derivativeEqCoeff_4, ← hd, hg.coeff_natDegree, inv_mul_cancel₀ (by positivity), one_smul]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hle hn,
      natDegree_eq_of_le_of_coeff_ne_zero hle (by simp [hn])⟩
/-- 改写后证明aevalDerivative等条件同时成立。 -/
theorem aevalDerivativeEqN {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] (n k : ℕ)
    (g : R[X]) :
    (aevalDerivative n k g).Monic ∧ (aevalDerivative n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [aevalDerivative, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
/-- 改写后证明求值为零。 -/
theorem hasseDerivEqZero {p : L[X]} {α : L} {m : ℕ} (hm : m < rootMultiplicity α p) :
    (hasseDeriv m p).eval α = 0 := by
  have h := isRoot_iterate_derivative_of_lt_rootMultiplicity hm
  rw [IsRoot.def, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast m.factorial_ne_zero)
/-- 改写后证明所需的j存在。 -/
theorem powerSeriesEq_14 {n : ℕ} {g : (PowerSeries L)[X]} {b : Fin n → PowerSeries L}
    (hb : derivativeAux n g = ∏ j, (X - C (b j))) {α : L}
    (hα : (derivative (g.map PowerSeries.constantCoeff)).IsRoot α) :
    ∃ j, PowerSeries.constantCoeff (b j) = α := by
  rw [derivative_map, ← derivativeEq_5, hb, IsRoot.def, eval_map, eval₂_mul,
      eval₂_finsetProd,
    mul_eq_zero, Finset.prod_eq_zero_iff] at hα
  rcases hα with h | ⟨j, -, hj⟩
  · have h' : (n : L) + 1 = 0 := by simpa using h
    exact absurd h' (Nat.cast_add_one_ne_zero n)
  · rw [eval₂_sub, eval₂_X, eval₂_C, sub_eq_zero] at hj
    exact ⟨j, hj.symm⟩
/-- 改写后证明求值为零。 -/
theorem aevalDerivativeEqZero (hC : IsDomainAevalCond) {n : ℕ} (k : ℕ) {g : (PowerSeries L)[X]}
    {b : Fin n → PowerSeries L} (hb : derivativeAux n g = ∏ j, (X - C (b j))) (j : Fin n) :
    (aevalDerivative n k g).eval ((hasseDeriv k g).eval (b j)) = 0 := by
  rw [aevalDerivative, hb, hC (PowerSeries L) n b (hasseDeriv k g), eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
/-- 由整数约束推出PowerSeries.coeff等条件同时成立。 -/
theorem sEqZero_2 (n : ℕ) (g : (PowerSeries L)[X])
    (hs : ∀ s ∈ rangeCoeff_2 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) :
    (∀ i ≤ n, PowerSeries.coeff 0 (g.coeff i) = 0 → g.coeff i = 0) ∧
      (∀ s ∈ rangeCoeff_2 n (derivativeAux n g), PowerSeries.coeff 0 s = 0 → s = 0) ∧
      ∀ k ≤ n, ∀ s ∈ rangeCoeff_2 n (aevalDerivative n k g), PowerSeries.coeff 0 s = 0 → s = 0 := by
  rw [rangeCoeff_2] at hs
  refine ⟨fun i hi => hs _ ?_, fun s h => hs s ?_, fun k hk s h => hs s ?_⟩
  · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ h)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), h⟩)
/-- 分情形证明所需的β存在。 -/
theorem exliftA (hS : PolyPowerSeriesCond) (hC : IsDomainAevalCond) {n : ℕ}
    (ih : ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n →
      (∀ s ∈ rangeCoeff_2 n g, PowerSeries.coeff 0 s = 0 → s = 0) → PowerSeriesCoeffCond_5 n g)
    {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1)
    (hs : ∀ s ∈ rangeCoeff_2 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) {α : L}
    (hα : (g.map PowerSeries.constantCoeff).IsRoot α) :
    ∃ β, PowerSeries.constantCoeff β = α ∧
      (X - C β) ^ rootMultiplicity α (g.map PowerSeries.constantCoeff) ∣ g := by
  obtain ⟨-, hsdImpl, hscAux⟩ := sEqZero_2 n g hs
  have hNeA : g.map PowerSeries.constantCoeff ≠ 0 := (hg.map _).ne_zero
  by_cases hderAux : (derivative (g.map PowerSeries.constantCoeff)).IsRoot α
  · obtain ⟨hm, hmdImpl⟩ := derivativeEqN hg hd
    obtain ⟨b, hb, -, -⟩ := ih _ hm hmdImpl hsdImpl
    obtain ⟨j, hj⟩ := powerSeriesEq_14 hb hderAux
    refine ⟨b j, hj, (le_rootMultiplicity_iff hg.ne_zero).mp ?_⟩
    have hμ : rootMultiplicity α (g.map PowerSeries.constantCoeff) ≤ n + 1 := by
      classical
      rw [← count_roots, ← hd, ← hg.natDegree_map PowerSeries.constantCoeff]
      exact (Multiset.count_le_card _ _).trans (card_roots' _)
    obtain ⟨m, hm'⟩ : ∃ m, rootMultiplicity α (g.map PowerSeries.constantCoeff) = m + 1 :=
      ⟨_ - 1, (Nat.succ_pred_eq_of_pos ((rootMultiplicity_pos hNeA).mpr hα)).symm⟩
    rw [hm', Nat.succ_le_iff]
    refine lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors hg.ne_zero
        (fun i hi => ?_)
      (mem_nonZeroDivisors_of_ne_zero ?_)
    · have hc : (hasseDeriv i g).eval (b j) = 0 := by
        obtain ⟨hcmImpl, hcd⟩ := aevalDerivativeEqN n i g
        refine rEqZero_2 (ih _ hcmImpl hcd (hscAux i (by omega)))
            (aevalDerivativeEqZero hC i hb j) ?_
        rw [← eval₂_hom, ← eval_map, ← hasseDeriv_map, hj]
        exact hasseDerivEqZero (by omega)
      rw [IsRoot.def, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, hc, smul_zero]
    · intro h
      have h' := congrArg PowerSeries.constantCoeff h
      rw [map_natCast, map_zero] at h'
      exact m.factorial_ne_zero (by exact_mod_cast h')
  · obtain ⟨η, hη, hUnivEqInf'Le⟩ := hS L g α hα hderAux
    refine ⟨η, hUnivEqInf'Le, (pow_dvd_pow _ ?_).trans (by rw [pow_one]; exact dvd_iff_isRoot.mpr hη)⟩
    exact not_lt.mp fun h => hderAux ((one_lt_rootMultiplicity_iff_isRoot hNeA).mp h).2
omit [CharZero L] in
/-- 改写后证明差恒等式。 -/
theorem gEqPowerSeries [IsAlgClosed L] [DecidableEq L] {g : (PowerSeries L)[X]} (hg : g.Monic)
    (β : L → PowerSeries L)
    (hβ : ∀ α ∈ (g.map PowerSeries.constantCoeff).roots, PowerSeries.constantCoeff (β α) = α ∧
      (X - C (β α)) ^ (g.map PowerSeries.constantCoeff).roots.count α ∣ g) :
    g = (((g.map PowerSeries.constantCoeff).roots.map β).map fun r => X - C r).prod := by
  refine eq_of_monic_of_dvd_of_natDegree_le
      (monic_multiset_prod_of_monic _ _ fun r _ => monic_X_sub_C r) hg ?_ ?_
  · rw [Multiset.map_map, Finset.prod_multiset_map_count]
    refine Finset.prod_dvd_of_coprime (fun α hα α' hα' hNeA => ?_)
      fun α hα => (hβ α (Multiset.mem_toFinset.mp hα)).2
    simp only [Function.onFun, Function.comp_apply]
    refine IsCoprime.pow (isCoprime_X_sub_C_of_isUnit_sub ?_)
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, (hβ α (Multiset.mem_toFinset.mp hα)).1,
      (hβ α' (Multiset.mem_toFinset.mp hα')).1]
    exact (sub_ne_zero.mpr hNeA).isUnit
  · rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map,
        IsAlgClosed.card_roots_eq_natDegree,
      hg.natDegree_map]
omit [CharZero L] in
/-- 改写后证明所需的a存在。 -/
theorem subE9 (M : Multiset (PowerSeries L)) {m : ℕ} (hm : M.card = m) :
    ∃ a : Fin m → PowerSeries L, (M.map fun r => X - C r).prod = ∏ i, (X - C (a i)) ∧ ∀ i,
        a i ∈ M := by
  obtain ⟨l, rfl⟩ : ∃ l : List (PowerSeries L), (l : Multiset (PowerSeries L)) = M :=
    ⟨M.toList, Multiset.coe_toList M⟩
  have hl : l.length = m := by simpa using hm
  subst hl
  refine ⟨fun i => l[i], ?_, fun i => Multiset.mem_coe.mpr (List.getElem_mem _)⟩
  rw [Multiset.map_coe, Multiset.prod_coe]
  exact (Fin.prod_univ_fun_getElem l fun r => X - C r).symm
/-- 改写后证明该结论。 -/
theorem powerSeriesConstantCoeff [IsAlgClosed L] (hS : PolyPowerSeriesCond) (hC : IsDomainAevalCond) {n : ℕ}
    (ih : ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n →
      (∀ s ∈ rangeCoeff_2 n g, PowerSeries.coeff 0 s = 0 → s = 0) → PowerSeriesCoeffCond_5 n g)
    {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1)
    (hs : ∀ s ∈ rangeCoeff_2 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) : PowerSeriesCoeffCond_5 (n + 1) g := by
  classical
  have hNeA : g.map PowerSeries.constantCoeff ≠ 0 := (hg.map _).ne_zero
  have hlift : ∀ α ∈ (g.map PowerSeries.constantCoeff).roots, ∃ β, PowerSeries.constantCoeff β = α ∧
      (X - C β) ^ (g.map PowerSeries.constantCoeff).roots.count α ∣ g := fun α hα => by
    rw [count_roots]
    exact exliftA hS hC ih hg hd hs ((mem_roots hNeA).mp hα)
  choose! β hβ using hlift
  have hprodA := gEqPowerSeries hg β hβ
  have hcard : ((g.map PowerSeries.constantCoeff).roots.map β).card = n + 1 := by
    rw [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, hg.natDegree_map, hd]
  obtain ⟨a, ha, hmem⟩ := subE9 _ hcard
  have oneLeExpExp : ∀ i, ∃ α ∈ (g.map PowerSeries.constantCoeff).roots,
      β α = a i ∧ PowerSeries.constantCoeff (a i) = α := fun i => by
    obtain ⟨α, hα, h⟩ := Multiset.mem_map.mp (hmem i)
    exact ⟨α, hα, h, h ▸ (hβ α hα).1⟩
  refine ⟨a, hprodA.trans ha, fun i h0 => ?_, fun i j hij => ?_⟩
  · obtain ⟨α, hα, hβα, hα0⟩ := oneLeExpExp i
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hα0] at h0
    subst h0
    have hc0 : g.coeff 0 = 0 := by
      refine (sEqZero_2 n g hs).1 0 (Nat.zero_le n) ?_
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ← coeff_map, coeff_zero_eq_eval_zero]
      exact (mem_roots hNeA).mp hα
    have hg0 : g.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, hc0]
    rw [hprodA, eval_multiset_prod, Multiset.prod_eq_zero_iff] at hg0
    simp only [Multiset.map_map, Function.comp_apply, eval_sub, eval_X, eval_C, zero_sub,
        neg_eq_zero,
      Multiset.mem_map] at hg0
    obtain ⟨α', hα', h'⟩ := hg0
    have h0Aux : α' = 0 := by rw [← (hβ α' hα').1, h', map_zero]
    rw [← hβα, ← h0Aux, h']
  · obtain ⟨α, -, hβα, hα⟩ := oneLeExpExp i
    obtain ⟨α', -, hPowerSeries_12, hα'⟩ := oneLeExpExp j
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hα,
      hα'] at hij
    rw [← hβα, ← hPowerSeries_12, hij]
/-- 用归纳法证明该结论。 -/
theorem powerSeriesMonic [IsAlgClosed L] (hS : PolyPowerSeriesCond) (hC : IsDomainAevalCond) (n : ℕ) :
    ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n →
      (∀ s ∈ rangeCoeff_2 n g, PowerSeries.coeff 0 s = 0 → s = 0) → PowerSeriesCoeffCond_5 n g := by
  induction n with
  | zero =>
    intro g hg hd _
    refine ⟨Fin.elim0, ?_, fun i => i.elim0, fun i => i.elim0⟩
    rw [eq_one_of_monic_natDegree_zero hg hd, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih => exact fun g hg hd hs => powerSeriesConstantCoeff hS hC ih hg hd hs
end ArithOneCond
/-- 由hS推出ArithOneCond。 -/
theorem powerSeries_10 : ArithOneCond := fun hS hC _ _ _ _ n g hg hd hs =>
  ArithOneCond.powerSeriesMonic hS hC n g hg hd hs
end Arithmetic.One
end
end
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.SymbolBound
open Polynomial Arithmetic.One
section Defs
variable {L : Type} [Field L] [CharZero L]
/-- 要求PowerSeries.coeff等条件同时成立。 -/
def PowerSeriesCoeffCond_2 (w : AbsoluteValue L ℝ) (n : ℕ) (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ rangeCoeff_2 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (powerSeriesCoeff s) ≤ 1
/-- 要求所需的e存在。 -/
def PowerSeriesCoeffCond_4 (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ)
    (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ rangeCoeff_2 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧
      w (powerSeriesCoeff s - ρ * e) < 1
/-- 要求powerSeriesCoeff的上界。 -/
def PowerSeriesMonicCond_4 (w : AbsoluteValue L ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → PowerSeriesCoeffCond_2 w n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → w (powerSeriesCoeff x) ≤ B
/-- 要求所需的e存在。 -/
def PowerSeriesMonicCond_3 (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → PowerSeriesCoeffCond_2 w n g →
      PowerSeriesCoeffCond_4 w q ρ n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) =
        (q : ℝ) ^ (-(e : ℝ)) ∧
      w (powerSeriesCoeff x - ρ * e) < 1
end Defs
/-- 要求Finset.range等条件同时成立。 -/
def PowerSeriesEvalCond : Prop := ∀ (L : Type) [Field L] (g : (PowerSeries L)[X]) (a y : PowerSeries L),
  g.eval (a + y) = 0 → PowerSeries.coeff 0 y ≠ 0 →
  (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) →
  (∑ k ∈ Finset.range (g.natDegree + 1),
      PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k = 0) ∧
    (∑ k ∈ Finset.range (g.natDegree + 1),
        (k : L) * (PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)) *
            powerSeriesCoeff y +
      ∑ k ∈ Finset.range (g.natDegree + 1),
        PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k * powerSeriesCoeff
            ((hasseDeriv k g).eval a) = 0
/-- 要求系数非零。 -/
def PowerSeriesMonicCond : Prop := ∀ (L : Type) [Field L] (P : (PowerSeries L)[X]) (y : PowerSeries L),
    P.Monic →
  (∀ k, PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0) → P.eval y = 0 → y ≠ 0 →
      PowerSeries.coeff 0 y ≠ 0
/-- 要求求值恒等式。 -/
def AbsValEvalCond : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (g : L[X]) (x a : L),
  g.eval x = 0 → a ≠ x → (∀ b, (derivative g).eval b = 0 → w (x - a) ≤ w (x - b)) →
  (g.comp (C a + C (x - a) * X)).eval 1 = 0 ∧
    (derivative (g.comp (C a + C (x - a) * X))).eval 1 = (x - a) * (derivative g).eval x ∧
    (derivative g).eval x ≠ 0 ∧ (∀ b, (derivative (g.comp (C a + C (x - a) * X))).eval b = 0 → 1 ≤
        w (b - 1)) ∧
    ∀ k, (g.comp (C a + C (x - a) * X)).coeff k = (hasseDeriv k g).eval a * (x - a) ^ k
/-- 要求所需的a存在。 -/
def CharZeroIsAlgClosedCond_50 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), g.Monic → g.natDegree = n + 1 →
  (∀ s ∈ rangeCoeff_2 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) → g.eval x = 0 →
  ∃ a : PowerSeries L, (a = 0 ∨ (derivativeAux n g).eval a = 0) ∧
    (x - a = 0 ∨ PowerSeries.coeff 0 (x - a) ≠ 0) ∧
    w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x) ∧
    (∀ b, (derivative (g.map PowerSeries.constantCoeff)).eval b = 0 →
      w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x - b)) ∧
    (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) ∧
    (a ≠ 0 → ∀ k ≤ n, (aevalDerivative n k g).eval ((hasseDeriv k g).eval a) = 0)
/-- 要求max的上界。 -/
def CharZeroAbsValCond_4 : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ)
    (m d : ℕ), m ≤ d →
  max 1 (w (m.factorial : L))⁻¹ ≤ max 1 (w (d.factorial : L))⁻¹
/-- 要求所需的f存在。 -/
def AbsValPrimeCond_2 : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q N : ℕ) (c : ℕ → L)
    (e : ℕ → ℚ) (y : L),
  q.Prime → N < q → IsNonarchimedean w → y ≠ 0 → c N ≠ 0 → ∑ k ∈ Finset.range (N + 1),
      c k * y ^ k = 0 →
  (∀ k ≤ N, c k ≠ 0 → ¬ q ∣ (e k).den ∧ w (c k) = (q : ℝ) ^ (-(e k : ℝ))) →
  ∃ f : ℚ, ¬ q ∣ f.den ∧ w y = (q : ℝ) ^ (-(f : ℝ))
/-- 要求乘积小于一。 -/
def CharZeroAbsValCond_2 : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ) (q N : ℕ)
    (ρ j : L) (z padicAlgCl_2 : ℕ → L)
  (e : ℕ → ℚ) (f : ℚ), q.Prime → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      ¬ q ∣ f.den →
  ∑ i ∈ Finset.range (N + 1), z i = 0 → ∑ i ∈ Finset.range (N + 1), (i : L) * z i ≠ 0 →
  (∀ k ≤ N, w (z k) ≤ w (∑ i ∈ Finset.range (N + 1), (i : L) * z i)) →
  (∀ k ≤ N, z k ≠ 0 → ¬ q ∣ (e k).den ∧ w (z k) = (q : ℝ) ^ (-((e k + k * f : ℚ) : ℝ)) ∧
    w (padicAlgCl_2 k - ρ * (e k : L)) < 1) →
  (∑ i ∈ Finset.range (N + 1), (i : L) * z i) * j + ∑ i ∈ Finset.range (N + 1), z i * padicAlgCl_2 i = 0 →
  w (j - ρ * (f : L)) < 1
/-- 要求max。 -/
def CharZeroIsAlgClosedCond_68 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
    (d n : ℕ),
  n + 1 ≤ d → PowerSeriesMonicCond_4 w n ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n) →
    PowerSeriesMonicCond_4 w (n + 1) ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ (n + 1))
/-- 要求该结论。 -/
def CharZeroIsAlgClosedCond_67 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
    (d n : ℕ),
  n + 1 ≤ d → IsNonarchimedean w → w (d.factorial : L) = 1 → PowerSeriesMonicCond_4 w n 1 →
      PowerSeriesMonicCond_4 w (n + 1) 1
/-- 要求该结论。 -/
def CharZeroIsAlgClosedCond_66 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
    (q n : ℕ) (ρ : L),
  q.Prime → n + 1 < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
    PowerSeriesMonicCond_3 w q ρ n → PowerSeriesMonicCond_3 w q ρ (n + 1)
/-- 要求该结论。 -/
def ArithVariantsCond_5 : Prop := CharZeroIsAlgClosedCond_24 → IsDomainAevalCond → PowerSeriesMonicCond → CharZeroIsAlgClosedCond_50
/-- 要求该结论。 -/
def ArithVariantsCond_12 : Prop := CharZeroIsAlgClosedCond_12 → PowerSeriesMonicCond → PowerSeriesEvalCond → AbsValEvalCond → CharZeroIsAlgClosedCond_50 →
    CharZeroAbsValCond_4 → CharZeroIsAlgClosedCond_68
/-- 要求该结论。 -/
def ArithVariantsCond_11 : Prop := CharZeroIsAlgClosedCond_12 → PowerSeriesMonicCond → PowerSeriesEvalCond → AbsValEvalCond → CharZeroIsAlgClosedCond_50 →
    CharZeroIsAlgClosedCond_67
/-- 要求该结论。 -/
def ArithVariantsCond_4 : Prop :=
  CharZeroIsAlgClosedCond_12 → PowerSeriesMonicCond → PowerSeriesEvalCond → AbsValEvalCond → CharZeroIsAlgClosedCond_50 → AbsValPrimeCond_2 → CharZeroAbsValCond_2 →
      CharZeroIsAlgClosedCond_66
section MaxCandidateOrderCond
variable {L : Type} [Field L] [CharZero L]
/-- 改写后证明该结论。 -/
private theorem polynomialEqOneOfMonicNatDegree_2 (w : AbsoluteValue L ℝ) (B : ℝ) : PowerSeriesMonicCond_4 w 0 B := by
  intro g hg hd _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero
/-- 改写后证明该结论。 -/
private theorem polynomialEqOneOfMonicNatDegree (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) :
    PowerSeriesMonicCond_3 w q ρ 0 := by
  intro g hg hd _ _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero
end MaxCandidateOrderCond
/-- 用归纳法证明ArithOneCond_2。 -/
theorem boundMax (h₁ : PowerSeriesEvalCond) (h₂ : PowerSeriesMonicCond) (h₃ : AbsValEvalCond)
    (h₄ : ArithVariantsCond_5)
    (h₅ : CharZeroAbsValCond_4) (h₆ : AbsValPrimeCond_2) (h₇ : CharZeroAbsValCond_2) (h₈ : ArithVariantsCond_12) (h₉ : ArithVariantsCond_11)
    (h₁₀ : ArithVariantsCond_4) :
    ArithOneCond_2 := by
  intro hC hS hB
  have cp := h₄ hS hC h₂
  have bs := h₈ hB h₂ h₁ h₃ cp h₅
  have existsSubalgebraIsAlgebraic := h₉ hB h₂ h₁ h₃ cp
  have cs := h₁₀ hB h₂ h₁ h₃ cp h₆ h₇
  refine ⟨?_, ?_⟩
  · intro L _ _ _ w d n g x hn hg hdegAux hx hx0 hsym
    have bound : ∀ m ≤ d, PowerSeriesMonicCond_4 w m
        ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ m) := by
      intro m
      induction m with
      | zero => intro _; exact polynomialEqOneOfMonicNatDegree_2 w _
      | succ m ih => intro hm; exact bs L w d m hm (ih (by omega))
    have idealEq_2 : ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ →
        w ρ ≤ 1 →
        ∀ m ≤ d, PowerSeriesMonicCond_3 w q ρ m := by
      intro q ρ hq hDLtQ hna hwq hρ m
      induction m with
      | zero => intro _; exact polynomialEqOneOfMonicNatDegree w q ρ
      | succ m ih => intro hm; exact cs L w q m ρ hq (by omega) hna hwq hρ (ih (by omega))
    refine ⟨bound n hn g hg hdegAux hsym x hx hx0, ?_⟩
    intro q ρ hq hDLtQ hna hwq hρ hcong
    exact idealEq_2 q ρ hq hDLtQ hna hwq hρ n hn g hg hdegAux hsym hcong x hx hx0
  · intro L _ _ _ w d n g x hn hg hdegAux hx hna hd hsym
    have powDvdIdeal : ∀ m ≤ d, PowerSeriesMonicCond_4 w m 1 := by
      intro m
      induction m with
      | zero => intro _; exact polynomialEqOneOfMonicNatDegree_2 w _
      | succ m ih => intro hm; exact existsSubalgebraIsAlgebraic L w d m hm hna hd (ih (by omega))
    by_cases hx0 : x = 0
    · subst hx0; simp [powerSeriesCoeff]
    · exact powDvdIdeal n hn g hg hdegAux hsym x hx hx0
end Arithmetic.Variants.PrAxioms.SymbolBound
end
end
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.SymbolBound
open Polynomial NumberField IsDedekindDomain Arithmetic.One Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.NumberFieldSide
/-- 要求范数的上界。 -/
def MatrixDetCond_10 : Prop := ∀ (s : ℕ) (N : Matrix (Fin s) (Fin s) ℂ) (K : ℝ) (m : Fin s → ℝ), 0 ≤ K →
  (∀ a a', ‖N a a'‖ ≤ K * m a') → ‖N.det‖ ≤ s.factorial * K ^ s * ∏ a', m a'
end Arithmetic.Variants.PrAxioms.SymbolBound
end
end
end

/- P.M34000 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.RelativeForm
open Polynomial Arithmetic.One Arithmetic.Variants.PrAxioms.SymbolBound
section Defs
variable {L : Type} [Field L] [CharZero L]
/-- 要求所需的e存在。 -/
def RangeCoeffPowerSeriesCond (w : AbsoluteValue L ℝ) (N : ℝ) (ρ : L) (n : ℕ)
    (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ rangeCoeff_2 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = N ^ (-e) ∧
      w (powerSeriesCoeff s - ρ * e) < 1
/-- 要求所需的e存在。 -/
def PowerSeriesMonicCond_2 (w : AbsoluteValue L ℝ) (q : ℕ) (N : ℝ) (ρ : L) (n : ℕ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → PowerSeriesCoeffCond_2 w n g →
      RangeCoeffPowerSeriesCond w N ρ n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = N ^ (-(e : ℝ)) ∧
      w (powerSeriesCoeff x - ρ * e) < 1
end Defs
/-- 要求两项为一。 -/
def AbsValPrimeCond : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q m : ℕ), q.Prime →
    IsNonarchimedean w →
  w (q : L) < 1 → ¬ q ∣ m → w (m : L) = 1
/-- 要求所需的f存在。 -/
def AbsValPrimeCond_3 : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q m : ℕ) (N : ℝ)
    (c : ℕ → L) (e : ℕ → ℚ)
  (y : L), q.Prime → m < q → IsNonarchimedean w → 1 < N → y ≠ 0 → c m ≠ 0 →
  ∑ k ∈ Finset.range (m + 1), c k * y ^ k = 0 →
  (∀ k ≤ m, c k ≠ 0 → ¬ q ∣ (e k).den ∧ w (c k) = N ^ (-(e k : ℝ))) →
  ∃ f : ℚ, ¬ q ∣ f.den ∧ w y = N ^ (-(f : ℝ))
/-- 要求乘积小于一。 -/
def CharZeroAbsValCond_5 : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ) (q m : ℕ)
    (N : ℝ) (ρ j : L)
  (z padicAlgCl_2 : ℕ → L) (e : ℕ → ℚ) (f : ℚ), q.Prime → IsNonarchimedean w → w (q : L) < 1 → 1 < N →
      w ρ ≤ 1 →
  ¬ q ∣ f.den → ∑ i ∈ Finset.range (m + 1), z i = 0 → ∑ i ∈ Finset.range (m + 1),
      (i : L) * z i ≠ 0 →
  (∀ k ≤ m, w (z k) ≤ w (∑ i ∈ Finset.range (m + 1), (i : L) * z i)) →
  (∀ k ≤ m, z k ≠ 0 → ¬ q ∣ (e k).den ∧ w (z k) = N ^ (-((e k + k * f : ℚ) : ℝ)) ∧
    w (padicAlgCl_2 k - ρ * (e k : L)) < 1) →
  (∑ i ∈ Finset.range (m + 1), (i : L) * z i) * j + ∑ i ∈ Finset.range (m + 1), z i * padicAlgCl_2 i = 0 →
  w (j - ρ * (f : L)) < 1
/-- 要求该结论。 -/
def CharZeroIsAlgClosedCond_75 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
    (q n : ℕ)
  (N : ℝ) (ρ : L), q.Prime → n + 1 < q → IsNonarchimedean w → w (q : L) < 1 → 1 < N → w ρ ≤ 1 →
    PowerSeriesMonicCond_2 w q N ρ n → PowerSeriesMonicCond_2 w q N ρ (n + 1)
/-- 要求该结论。 -/
def ArithRelativeFormCond_14 : Prop := AbsValPrimeCond → CharZeroIsAlgClosedCond_12 → PowerSeriesMonicCond → PowerSeriesEvalCond → AbsValEvalCond →
    CharZeroIsAlgClosedCond_50 →
  AbsValPrimeCond_3 → CharZeroAbsValCond_5 → CharZeroIsAlgClosedCond_75
end Arithmetic.RelativeForm
end
end
end

/- P.M97238 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.One
open Polynomial
namespace MapFlatMapLengthFlatMapTheory
variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
/-- 用外延性验证derivativeAux恒等式。 -/
theorem polynomialCoeffSmulEq (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    derivativeAux n (g.map (φ : R →+* S)) = (derivativeAux n g).map (φ : R →+* S) := by
  ext i
  simp [derivativeAux, Polynomial.coeff_smul, coeff_derivative, coeff_map, map_mul]
/-- 用外延性验证matrixNatDegree恒等式。 -/
theorem matrixOfApplyEq_3 (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    matrixNatDegree n (g.map (φ : R →+* S)) = (matrixNatDegree n g).map φ := by
  ext i j
  simp only [matrixNatDegree, Matrix.of_apply, Matrix.map_apply, coeff_map]
  split_ifs <;> simp
set_option maxHeartbeats 1300000 in
omit [Algebra ℚ R] [Algebra ℚ S] in
/-- 用外延性验证求值恒等式。 -/
theorem aevalEq_231 (φ : R →+* S) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    aeval (M.map φ) (p.map φ) = (aeval M p).map φ := by
  have hc : (algebraMap S (Matrix (Fin n) (Fin n) S)).comp φ =
      φ.mapMatrix.comp (algebraMap R (Matrix (Fin n) (Fin n) R)) := by
    ext r i j
    simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.algebraMap_eq_diagonal,
        Matrix.map_apply,
      Matrix.diagonal_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    split_ifs <;> simp
  rw [aeval_def, aeval_def, eval₂_map, hc, ← RingHom.mapMatrix_apply]
  exact (hom_eval₂ p _ φ.mapMatrix M).symm
/-- 改写后证明aevalDerivative恒等式。 -/
theorem hasseDerivMapMatrixEq (φ : R →ₐ[ℚ] S) (n k : ℕ) (g : R[X]) :
    aevalDerivative n k (g.map (φ : R →+* S)) = (aevalDerivative n k g).map (φ : R →+* S) := by
  rw [aevalDerivative, aevalDerivative, polynomialCoeffSmulEq, matrixOfApplyEq_3, hasseDeriv_map,
    ← Matrix.charpoly_map]
  congr 1
  exact aevalEq_231 (φ : R →+* S) _ _
/-- 用归纳法证明rangeCoeff_2恒等式。 -/
theorem succMapAppendEq (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    rangeCoeff_2 n (g.map (φ : R →+* S)) = (rangeCoeff_2 n g).map φ := by
  induction n generalizing g with
  | zero => simp [rangeCoeff_2]
  | succ n ih =>
    simp only [rangeCoeff_2, List.map_append, List.map_map, List.map_flatMap, polynomialCoeffSmulEq, ih,
      hasseDerivMapMatrixEq]
    have hc : (g.map (φ : R →+* S)).coeff = φ ∘ g.coeff := funext fun i => coeff_map _ _
    rw [hc]
/-- 用归纳法证明和式恒等式。 -/
theorem addEqFactorial (n : ℕ) (g : R[X]) : (rangeCoeff_2 n g).length + 1 = (n + 1).factorial := by
  induction n generalizing g with
  | zero => simp [rangeCoeff_2]
  | succ n ih =>
    obtain ⟨m, hm⟩ : ∃ m, (n + 1).factorial = m + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (Nat.factorial_pos _)).symm⟩
    have h : ∀ q : R[X], (rangeCoeff_2 n q).length = m := fun q => by have := ih q; omega
    simp only [rangeCoeff_2, List.length_append, List.length_map, List.length_range,
        List.length_flatMap, h,
      List.map_const', List.sum_replicate, smul_eq_mul]
    rw [Nat.factorial_succ (n + 1), hm]
    ring
/-- 化简后证明arithmeticOne_3恒等式。 -/
theorem polynomialMapAddEq (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    arithmeticOne_3 (φ ∘ t) = (arithmeticOne_3 t).map (φ : R →+* S) := by
  simp [arithmeticOne_3, Polynomial.map_add, Polynomial.map_sum]
/-- 改写后证明rangeCoeffSymbols恒等式。 -/
theorem polynomialMapMulEq (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    rangeCoeffSymbols (φ ∘ t) = (rangeCoeffSymbols t).map φ := by
  have h2 : (-1) ^ d * (arithmeticOne_3 (φ ∘ t)).comp (1 - X) =
      ((-1) ^ d * (arithmeticOne_3 t).comp (1 - X)).map (φ : R →+* S) := by
    simp [polynomialMapAddEq, Polynomial.map_mul, Polynomial.map_comp]
  rw [rangeCoeffSymbols, rangeCoeffSymbols, h2, polynomialMapAddEq, succMapAppendEq, succMapAppendEq, List.map_append]
/-- 由整数约束推出rangeCoeffSymbols的上界。 -/
theorem factorialBound_9 {d : ℕ} (t : Fin d → R) : (rangeCoeffSymbols t).length ≤
    2 * (d + 1).factorial := by
  have h1 := addEqFactorial d (arithmeticOne_3 t)
  have h2 := addEqFactorial d ((-1) ^ d * (arithmeticOne_3 t).comp (1 - X))
  rw [rangeCoeffSymbols, List.length_append]
  omega
end MapFlatMapLengthFlatMapTheory
end Arithmetic.One
end
end
section
noncomputable section
namespace Arithmetic.One
open Polynomial
namespace XPowCompNatDegreeHasseDerivLeTheory
variable {σ : Type}
/-- 要求系数的上界。 -/
def CoeffTotalDegreeCond (e : ℕ) (p : (MvPolynomial σ ℚ)[X]) : Prop := ∀ i, (p.coeff i).totalDegree ≤ e
/-- 由trans推出CoeffTotalDegreeCond。 -/
theorem CoeffTotalDegreeCond.mono {e e' : ℕ} {p : (MvPolynomial σ ℚ)[X]} (h : CoeffTotalDegreeCond e p) (he : e ≤ e') :
    CoeffTotalDegreeCond e' p := fun i => (h i).trans he
/-- 改写后证明CoeffTotalDegreeCond。 -/
theorem coeffC {e : ℕ} {a : MvPolynomial σ ℚ} (ha : a.totalDegree ≤ e) : CoeffTotalDegreeCond e (C a) := by
  intro i
  rw [coeff_C]
  split_ifs
  · exact ha
  · simp
/-- 改写后证明CoeffTotalDegreeCond。 -/
theorem mvPolyAux_427 (k : ℕ) : CoeffTotalDegreeCond 0 ((X : (MvPolynomial σ ℚ)[X]) ^ k) := by
  intro i
  rw [coeff_X_pow]
  split_ifs <;> simp
/-- 改写后证明CoeffTotalDegreeCond。 -/
theorem CoeffTotalDegreeCond.add {e : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : CoeffTotalDegreeCond e p) (hq : CoeffTotalDegreeCond e q) :
    CoeffTotalDegreeCond e (p + q) := fun i => by
  rw [coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hp i) (hq i))
/-- 改写后证明CoeffTotalDegreeCond。 -/
theorem CoeffTotalDegreeCond.exAlgClos {e : ℕ} {p : (MvPolynomial σ ℚ)[X]} (hp : CoeffTotalDegreeCond e p) : CoeffTotalDegreeCond e (-p) :=
  fun i => by rw [coeff_neg, MvPolynomial.totalDegree_neg]; exact hp i
/-- 改写后证明CoeffTotalDegreeCond。 -/
theorem CoeffTotalDegreeCond.midFldGt {e : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : CoeffTotalDegreeCond e p) (hq : CoeffTotalDegreeCond e q) :
    CoeffTotalDegreeCond e (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.exAlgClos
/-- 改写后证明CoeffTotalDegreeCond。 -/
theorem CoeffTotalDegreeCond.mul {e f : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : CoeffTotalDegreeCond e p)
    (hq : CoeffTotalDegreeCond f q) :
    CoeffTotalDegreeCond (e + f) (p * q) := fun i => by
  rw [coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp _) (hq _))
/-- 改写后证明CoeffTotalDegreeCond。 -/
theorem sumMembership_29 {ι : Type} (s : Finset ι) {e : ℕ} (f : ι → (MvPolynomial σ ℚ)[X])
    (h : ∀ i ∈ s, CoeffTotalDegreeCond e (f i)) : CoeffTotalDegreeCond e (∑ i ∈ s, f i) := fun k => by
  rw [finsetSum_coeff]
  exact (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => h i hi k)
/-- 用归纳法证明CoeffTotalDegreeCond。 -/
theorem cardMembership_12 {ι : Type} (s : Finset ι) {e : ℕ} (f : ι → (MvPolynomial σ ℚ)[X])
    (h : ∀ i ∈ s, CoeffTotalDegreeCond e (f i)) : CoeffTotalDegreeCond (s.card * e) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffC (σ := σ) (a := 1) (by simp)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 化简后证明CoeffTotalDegreeCond。 -/
theorem CoeffTotalDegreeCond.pow {e : ℕ} {p : (MvPolynomial σ ℚ)[X]} (hp : CoeffTotalDegreeCond e p) (k : ℕ) :
    CoeffTotalDegreeCond (k * e) (p ^ k) := by
  simpa using cardMembership_12 (Finset.range k) (fun _ => p) (fun _ _ => hp)
/-- 改写后证明乘积的上界。 -/
theorem totalDegreeLeAdd {n : ℕ} {e f : ℕ} (A B : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) (hB : ∀ i j, (B i j).totalDegree ≤ f) (i j : Fin n) :
    ((A * B) i j).totalDegree ≤ e + f := by
  rw [Matrix.mul_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hA i l) (hB l j))
/-- 用归纳法证明幂的上界。 -/
theorem totalDegreeLeMul_2 {n : ℕ} {e : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) (m : ℕ) (i j : Fin n) : ((A ^ m) i j).totalDegree ≤
        m * e := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact totalDegreeLeAdd _ _ ih hA i j
/-- 改写后证明CoeffTotalDegreeCond。 -/
theorem charpolyAux {n : ℕ} {e : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) : CoeffTotalDegreeCond (n * e) A.charpoly := by
  have hNormLeX : ∀ i j, CoeffTotalDegreeCond e (A.charmatrix i j) := fun i j => by
    rw [Matrix.charmatrix_apply]
    refine CoeffTotalDegreeCond.midFldGt ?_ (coeffC (hA i j))
    rw [Matrix.diagonal_apply]
    split_ifs
    · have h1 := (mvPolyAux_427 (σ := σ) 1).mono (Nat.zero_le e)
      rwa [pow_one] at h1
    · exact fun i => by simp
  rw [Matrix.charpoly, Matrix.det_apply]
  refine sumMembership_29 _ _ fun p _ => ?_
  have hp : CoeffTotalDegreeCond (n * e) (∏ i, A.charmatrix (p i) i) := by
    simpa using cardMembership_12 Finset.univ _ fun i _ => hNormLeX (p i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> rw [h]
  · simpa using hp
  · simpa using hp.exAlgClos
/-- 改写后证明A.charpoly.natDegree的上界。 -/
theorem charpolyLeN {n : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ)) :
    A.charpoly.natDegree ≤ n := by
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
/-- 由整数约束推出derivativeAux的上界。 -/
theorem natDegreeBound_10 {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1)
    (hc : CoeffTotalDegreeCond δ g) : (derivativeAux n g).natDegree ≤ n ∧
        CoeffTotalDegreeCond δ (derivativeAux n g) := by
  refine ⟨(natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans (by omega)), fun i => ?_⟩
  rw [derivativeAux, Polynomial.coeff_smul, coeff_derivative]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((↑i + 1 : MvPolynomial σ ℚ)).totalDegree = 0 := by
    rw [show (↑i + 1 : MvPolynomial σ ℚ) = MvPolynomial.C ((i : ℚ) + 1) by simp]
    exact MvPolynomial.totalDegree_C _
  rw [h1, Nat.add_zero]
  exact hc _
/-- 改写后证明matrixNatDegree的上界。 -/
theorem totalDegreeBound_11 {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hc : CoeffTotalDegreeCond δ g)
    (i j : Fin n) :
    (matrixNatDegree n g i j).totalDegree ≤ δ := by
  simp only [matrixNatDegree, Matrix.of_apply]
  split_ifs
  · rw [MvPolynomial.totalDegree_neg]; exact hc _
  · simp
  · simp
/-- 改写后证明CoeffTotalDegreeCond。 -/
theorem hasseDerivAux {δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hc : CoeffTotalDegreeCond δ g) (k : ℕ) :
    CoeffTotalDegreeCond δ (hasseDeriv k g) := fun i => by
  rw [hasseDeriv_coeff]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((((i + k).choose k : ℕ) : MvPolynomial σ ℚ)).totalDegree = 0 := by
    rw [← map_natCast (MvPolynomial.C (σ := σ) (R := ℚ))]
    exact MvPolynomial.totalDegree_C _
  rw [h1, Nat.zero_add]
  exact hc _
/-- 由整数约束推出aevalDerivative的上界。 -/
theorem natDegreeLeAdd_3 {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1)
    (hc : CoeffTotalDegreeCond δ g) (k : ℕ) :
    (aevalDerivative n k g).natDegree ≤ n ∧ CoeffTotalDegreeCond (n * ((n + 2) * δ)) (aevalDerivative n k g) := by
  refine ⟨charpolyLeN _, charpolyAux _ fun i j => ?_⟩
  set M := matrixNatDegree n (derivativeAux n g)
  have hM : ∀ i j, (M i j).totalDegree ≤ δ :=
    totalDegreeBound_11 (natDegreeBound_10 hg hc).2
  have hh := hasseDerivAux hc k
  have hdegAux : (hasseDeriv k g).natDegree ≤ n + 1 := (natDegree_hasseDeriv_le g k).trans (by omega)
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [Matrix.smul_apply, smul_eq_mul]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hm' : m ≤ n + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hdegAux
  have := totalDegreeLeMul_2 M hM m i j
  calc _ ≤ δ + m * δ := Nat.add_le_add (hh m) this
    _ ≤ δ + (n + 1) * δ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hm') _
    _ = (n + 2) * δ := by ring
/-- 用归纳法证明s.totalDegree的上界。 -/
theorem totalDegreeLeFactorial (n δ : ℕ) (g : (MvPolynomial σ ℚ)[X]) (hg : g.natDegree ≤ n)
    (hc : ∀ i, (g.coeff i).totalDegree ≤ δ) : ∀ s ∈ rangeCoeff_2 n g, s.totalDegree ≤
        n.factorial ^ 2 * δ := by
  induction n generalizing δ g with
  | zero => simp [rangeCoeff_2]
  | succ n ih =>
    intro s hs
    simp only [rangeCoeff_2, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hs
    have hf : n.factorial ^ 2 ≤ (n + 1).factorial ^ 2 :=
      Nat.pow_le_pow_left (Nat.factorial_le (Nat.le_succ n)) 2
    rcases hs with (⟨i, -, rfl⟩ | hs) | ⟨k, -, hs⟩
    · exact (hc i).trans (Nat.le_mul_of_pos_left _ (pow_pos (Nat.factorial_pos _) _))
    · obtain ⟨h1, h2⟩ := natDegreeBound_10 hg hc
      exact (ih δ _ h1 h2 s hs).trans (Nat.mul_le_mul_right _ hf)
    · obtain ⟨h1, h2⟩ := natDegreeLeAdd_3 hg hc k
      refine (ih _ _ h1 h2 s hs).trans ?_
      rw [Nat.factorial_succ]
      have hn : n * (n + 2) ≤ (n + 1) ^ 2 := by nlinarith
      calc n.factorial ^ 2 * (n * ((n + 2) * δ)) = n.factorial ^ 2 * δ * (n * (n + 2)) := by ring
        _ ≤ n.factorial ^ 2 * δ * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hn
        _ = ((n + 1) * n.factorial) ^ 2 * δ := by ring
/-- 化简后证明arithmeticOne_3的上界。 -/
theorem mvPolyNatDegree (d : ℕ) :
    (arithmeticOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).natDegree ≤ d ∧
      CoeffTotalDegreeCond 1 (arithmeticOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)) := by
  refine ⟨natDegree_add_le_of_degree_le (natDegree_X_pow_le d)
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans i.2.le), ?_⟩
  refine ((mvPolyAux_427 d).mono (Nat.zero_le 1)).add (sumMembership_29 _ _ fun i _ => ?_)
  simpa using (coeffC (MvPolynomial.totalDegree_X (R := ℚ) i).le).mul
      (mvPolyAux_427 (σ := Fin d) i)
/-- 逐步推得幂的上界。 -/
theorem mvPolyNatDegree_2 (d : ℕ) :
    ((-1) ^ d * (arithmeticOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
        (1 - X)).natDegree ≤ d ∧
      CoeffTotalDegreeCond 1 ((-1) ^ d * (arithmeticOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
          (1 - X)) := by
  have hX : CoeffTotalDegreeCond 0 (1 - X : (MvPolynomial (Fin d) ℚ)[X]) := by
    have h0 := mvPolyAux_427 (σ := Fin d) 0
    have h1 := mvPolyAux_427 (σ := Fin d) 1
    rw [pow_zero] at h0
    rw [pow_one] at h1
    exact h0.midFldGt h1
  have hs : CoeffTotalDegreeCond 0 ((-1) ^ d : (MvPolynomial (Fin d) ℚ)[X]) := by
    have h0 := mvPolyAux_427 (σ := Fin d) 0
    rw [pow_zero] at h0
    simpa using h0.exAlgClos.pow d
  have hAddNeZero_4 : (1 - X : (MvPolynomial (Fin d) ℚ)[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  refine ⟨(natDegree_mul_le).trans ?_, ?_⟩
  · have ha : ((-1) ^ d : (MvPolynomial (Fin d) ℚ)[X]).natDegree = 0 := by
      rw [← C_1, ← C_neg, ← C_pow, natDegree_C]
    rw [ha, Nat.zero_add]
    refine (natDegree_comp_le).trans ?_
    calc _ ≤ d * 1 := Nat.mul_le_mul (mvPolyNatDegree d).1 hAddNeZero_4
      _ = d := Nat.mul_one d
  · rw [show (1 : ℕ) = 0 + 1 from rfl]
    refine hs.mul ?_
    rw [arithmeticOne_3, add_comp, sum_comp, X_pow_comp]
    refine ((hX.pow d).mono (Nat.zero_le 1)).add (sumMembership_29 _ _ fun i _ => ?_)
    rw [mul_comp, C_comp, X_pow_comp]
    simpa using (coeffC (MvPolynomial.totalDegree_X (R := ℚ) i).le).mul (hX.pow i)
/-- 改写后证明f.totalDegree的上界。 -/
theorem mvPolyLeFactorial (d : ℕ) :
    ∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), f.totalDegree ≤
        d.factorial ^ 2 := by
  intro f hf
  rw [rangeCoeffSymbols, List.mem_append] at hf
  rw [← Nat.mul_one (d.factorial ^ 2)]
  rcases hf with hf | hf
  · exact totalDegreeLeFactorial d 1 _ (mvPolyNatDegree d).1 (mvPolyNatDegree d).2 f hf
  · exact totalDegreeLeFactorial d 1 _ (mvPolyNatDegree_2 d).1 (mvPolyNatDegree_2 d).2 f hf
end XPowCompNatDegreeHasseDerivLeTheory
end Arithmetic.One
end
end
end

/- P.M27457 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.One
namespace CoeCompRingHomApplyNatDegreeHasseTheory
open Polynomial hiding smul_pow
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond
variable {σ : Type}
/-- 要求所需的F存在。 -/
def MvPolyCastRingHomCond_2 (D x s : ℕ) (q : MvPolynomial σ ℚ) : Prop :=
  ∃ F : MvPolynomial σ ℤ, F.map (Int.castRingHom ℚ) = MvPolynomial.C ((D : ℚ) ^ x) * q ∧
      Arithmetic.V.EffectiveForm.BddDegA s F
/-- 改写后证明幂的上界。 -/
theorem powBoundAux_329 (D y : ℕ) : D ^ y ≤ 2 ^ (D * y) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le y
/-- 改写后证明BddDegA。 -/
theorem arithmeticEffectiveForm_10 {D y g : ℕ} (h : D * y ≤ g) :
    Arithmetic.V.EffectiveForm.BddDegA g (MvPolynomial.C ((D : ℤ) ^ y) : MvPolynomial σ ℤ) :=
  boundedDegreeMvPoly_4 (by
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (powBoundAux_329 D y).trans (Nat.pow_le_pow_right (by norm_num) h))
/-- 由hF推出s'。 -/
theorem MvPolyCastRingHomCond_2.mono {D x s s' : ℕ} {q : MvPolynomial σ ℚ} (h : MvPolyCastRingHomCond_2 D x s q)
    (hs : s ≤ s') :
    MvPolyCastRingHomCond_2 D x s' q := by
  obtain ⟨F, hF, hb⟩ := h
  exact ⟨F, hF, boundedDegree hs hb⟩
/-- 化简后证明MvPolynomial。 -/
theorem mvPolyAux_415 (D x s : ℕ) : MvPolyCastRingHomCond_2 D x s (0 : MvPolynomial σ ℚ) :=
  ⟨0, by simp, boundedDegreeMvPoly_3 s⟩
/-- 改写后证明该结论。 -/
theorem MvPolyCastRingHomCond_2.totalDeg {D x s : ℕ} {q : MvPolynomial σ ℚ} (h : MvPolyCastRingHomCond_2 D x s q) (y : ℕ) :
    MvPolyCastRingHomCond_2 D (x + y) (D * y + s) q := by
  obtain ⟨F, hF, hb⟩ := h
  refine ⟨MvPolynomial.C ((D : ℤ) ^ y) * F, ?_, boundedDegree_3 (arithmeticEffectiveForm_10 le_rfl) hb⟩
  rw [map_mul, hF, MvPolynomial.map_C, ← mul_assoc, ← map_mul]
  simp [pow_add, mul_comm]
/-- 改写后证明BddDegA。 -/
theorem boundedDegreeCard_6 {n g h : ℕ} {A B : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, Arithmetic.V.EffectiveForm.BddDegA g (A i j)) (hB : ∀ i j, Arithmetic.V.EffectiveForm.BddDegA h (B i j))
    (i j : Fin n) :
    Arithmetic.V.EffectiveForm.BddDegA (g + h + n) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  simpa using boundedDegreeMembership_2 Finset.univ _ fun l _ => boundedDegree_3 (hA i l) (hB l j)
/-- 用归纳法证明BddDegA。 -/
theorem boundedDegreeCard_8 {n g : ℕ} {A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, Arithmetic.V.EffectiveForm.BddDegA g (A i j)) (m : ℕ) (i j : Fin n) :
    Arithmetic.V.EffectiveForm.BddDegA (m * (g + n)) ((A ^ m) i j) := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · rw [zero_mul, ← MvPolynomial.C_1]; exact boundedDegreeMvPoly_4 (by simp)
    · exact boundedDegreeMvPoly_3 _
  | succ m ih =>
    rw [pow_succ]
    exact boundedDegree (le_of_eq (by ring)) (boundedDegreeCard_6 (fun i j => ih i j) hA i j)
/-- 用归纳法证明optionEquivLeft恒等式。 -/
theorem mvPolyEqPoly_2 (P : MvPolynomial σ ℤ) :
    MvPolynomial.optionEquivLeft ℤ σ (MvPolynomial.rename some P) = Polynomial.C P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.optionEquivLeft_X_some]
/-- 分情形证明BddDegA。 -/
theorem arithmeticEffectiveForm_17 {n s : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (hA : ∀ i j, Arithmetic.V.EffectiveForm.BddDegA s (A i j)) (k : ℕ) :
    Arithmetic.V.EffectiveForm.BddDegA (n * (s + 2 + n)) (A.charpoly.coeff k) := by
  classical
  let B : Matrix (Fin n) (Fin n) (MvPolynomial (Option σ) ℤ) := fun i j =>
    (if i = j then MvPolynomial.X none else 0) - MvPolynomial.rename some (A i j)
  have hB : ∀ i j, Arithmetic.V.EffectiveForm.BddDegA (s + 2) (B i j) := by
    intro i j
    simp only [B, sub_eq_add_neg]
    split_ifs
    · exact boundedDegree_6 (boundedDegree (by omega) (boundedDegreeMvPoly _))
        (boundedDegree (by omega) (boundedDegree_5 (boundedDegreeRename (hA i j) _)))
    · rw [zero_add]; exact boundedDegree (by omega) (boundedDegree_5 (boundedDegreeRename (hA i j) _))
  have hdetAux := boundedDegreeCard B hB
  have hmapAux : MvPolynomial.optionEquivLeft ℤ σ B.det = A.charpoly := by
    rw [AlgEquiv.map_det, Matrix.charpoly]
    congr 1
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      change MvPolynomial.optionEquivLeft ℤ σ (B i i) = _
      simp [B, Matrix.charmatrix_apply, mvPolyEqPoly_2,
          MvPolynomial.optionEquivLeft_X_none]
    · change MvPolynomial.optionEquivLeft ℤ σ (B i j) = _
      simp [B, Matrix.charmatrix_apply, hij, mvPolyEqPoly_2]
  have h := (optionEquivLeftAux hdetAux).2 k
  rw [hmapAux] at h
  simpa using h
/-- 改写后证明系数恒等式。 -/
theorem coeffEq_29 {R : Type} [CommRing R] (c : R) (p : R[X]) (i : ℕ) :
    (p.comp (C c * X)).coeff i = c ^ i * p.coeff i := by
  rw [comp, eval₂_eq_sum, Polynomial.sum_def, finsetSum_coeff]
  simp_rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro b _ hb; simp [Ne.symm hb]
  · intro hi; simp [notMem_support_iff.mp hi]
/-- 分情形证明乘积恒等式。 -/
theorem charpolyEqCard {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (c : R)
    (A : Matrix n n R) :
    (c • A).charpoly.comp (C c * X) = C (c ^ Fintype.card n) * A.charpoly := by
  have h := RingHom.map_det (Polynomial.compRingHom (C c * X)) (c • A).charmatrix
  rw [Matrix.charpoly, ← coe_compRingHom_apply, h, Matrix.charpoly, C_pow, ← Matrix.det_smul]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.smul_apply, mul_sub, C_mul]
  · simp [Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, C_mul]
/-- 分情形证明A.charpoly.coeff。 -/
theorem charpolyCoeff {n D y s : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (matrixAux_960 : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (mvPolyCastRingHom_6 : matrixAux_960.map (MvPolynomial.map (Int.castRingHom ℚ)) =
        (MvPolynomial.C ((D : ℚ) ^ y) : MvPolynomial σ ℚ) • A)
    (hs : ∀ i j, Arithmetic.V.EffectiveForm.BddDegA s (matrixAux_960 i j)) (k : ℕ) :
    MvPolyCastRingHomCond_2 D (n * y) (D * y * n + n * (s + 2 + n)) (A.charpoly.coeff k) := by
  by_cases hk : n < k
  · rw [coeff_eq_zero_of_natDegree_lt ((XPowCompNatDegreeHasseDerivLeTheory.charpolyLeN A).trans_lt hk)]
    exact mvPolyAux_415 _ _ _
  push Not at hk
  refine ⟨MvPolynomial.C ((D : ℤ) ^ (y * k)) * matrixAux_960.charpoly.coeff k, ?_,
    boundedDegree_3 (arithmeticEffectiveForm_10 (by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hk))
      (arithmeticEffectiveForm_17 matrixAux_960 hs k)⟩
  have h1 := congrArg (fun p => p.coeff k)
      (charpolyEqCard (MvPolynomial.C ((D : ℚ) ^ y) : MvPolynomial σ ℚ) A)
  simp only [coeffEq_29, coeff_C_mul, Fintype.card_fin] at h1
  rw [← mvPolyCastRingHom_6, Matrix.charpoly_map, coeff_map] at h1
  rw [map_mul, MvPolynomial.map_C]
  simp only [← map_pow, ← pow_mul] at h1
  simpa [mul_comm] using h1
/-- 分情形证明derivativeAux。 -/
theorem coeffAux_22 {n D x s : ℕ} (hD : (n + 1) ∣ D) {g : (MvPolynomial σ ℚ)[X]}
    (hg : g.natDegree ≤ n + 1) (hc : ∀ i, MvPolyCastRingHomCond_2 D x s (g.coeff i)) (i : ℕ) :
    MvPolyCastRingHomCond_2 D (x + 1) (D + s) ((derivativeAux n g).coeff i) := by
  by_cases hi : n + 1 < i + 1
  · rw [derivativeAux, Polynomial.coeff_smul, coeff_derivative,
        coeff_eq_zero_of_natDegree_lt (hg.trans_lt hi)]
    simpa using mvPolyAux_415 (σ := σ) D (x + 1) (D + s)
  push Not at hi
  obtain ⟨e, rfl⟩ := hD
  obtain ⟨F, hF, hb⟩ := hc (i + 1)
  refine ⟨MvPolynomial.C ((e * (i + 1) : ℕ) : ℤ) * F, ?_, boundedDegree_3 (boundedDegreeMvPoly_4 ?_) hb⟩
  · rw [map_mul, hF, MvPolynomial.map_C, derivativeAux, Polynomial.coeff_smul, coeff_derivative,
      MvPolynomial.smul_eq_C_mul]
    have h1 : ((i : MvPolynomial σ ℚ) + 1) = MvPolynomial.C ((i : ℚ) + 1) := by simp
    rw [h1]
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    have key : (Int.castRingHom ℚ) ((e * (i + 1) : ℕ) : ℤ) * (((n + 1) * e : ℕ) : ℚ) ^ x =
        (((n + 1) * e : ℕ) : ℚ) ^ (x + 1) * (((n : ℚ) + 1)⁻¹ * ((i : ℚ) + 1)) := by
      simp only [eq_intCast]
      push_cast
      field_simp
      ring
    calc MvPolynomial.C ((Int.castRingHom ℚ) ((e * (i + 1) : ℕ) : ℤ)) *
          (MvPolynomial.C ((((n + 1) * e : ℕ) : ℚ) ^ x) * g.coeff (i + 1))
        = MvPolynomial.C ((((n + 1) * e : ℕ) : ℚ) ^ (x + 1) * (((n : ℚ) + 1)⁻¹ * ((i : ℚ) + 1))) *
            g.coeff (i + 1) := by rw [← key, map_mul, mul_assoc]
      _ = _ := by simp only [map_mul]; ring
  · rw [Int.natAbs_natCast]
    calc e * (i + 1) ≤ (n + 1) * e := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hi
      _ ≤ 2 ^ ((n + 1) * e) := Nat.lt_two_pow_self.le
/-- 由整数约束推出乘积恒等式。 -/
theorem finsuppEq_25 {n m x : ℕ} (hm : m ≤ n + 1) :
    x + (n + 1) * (x + 1) = (n + 1 - m) * (x + 1) + x + (x + 1) * m := by
  obtain ⟨r, hr⟩ : ∃ r, n + 1 = m + r := ⟨n + 1 - m, by omega⟩
  rw [hr, show m + r - m = r by omega]
  ring
/-- 用外延性验证aevalDerivative。 -/
theorem coeffAux_17 {n D x s k : ℕ} (hD : (n + 1) ∣ D) (hk : k ≤ n)
    {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1) (hc : ∀ i, MvPolyCastRingHomCond_2 D x s (g.coeff i))
    (hxs : D * x ≤ s) (i : ℕ) :
    MvPolyCastRingHomCond_2 D (n * (x + (n + 1) * (x + 1)))
      (D * (x + (n + 1) * (x + 1)) * n +
        n * ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 + n))
      ((aevalDerivative n k g).coeff i) := by
  set ι := MvPolynomial.map (σ := σ) (Int.castRingHom ℚ)
  have hh := coeffAux_22 hD hg hc
  choose H hH boundedDegree_138 using hh
  choose G hG hBaseMembership using hc
  let ElimZero : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ) := Matrix.of fun i j =>
    if j.1 + 1 = n then -H i else if i.1 = j.1 + 1 then MvPolynomial.C ((D : ℤ) ^ (x + 1)) else 0
  have hCz : ElimZero.map ι = (MvPolynomial.C ((D : ℚ) ^ (x + 1)) : MvPolynomial σ ℚ) •
      matrixNatDegree n (derivativeAux n g) := by
    refine Matrix.ext fun i j => ?_
    simp only [ElimZero, matrixNatDegree, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · rw [map_neg, hH, mul_neg]
    · simp [ι]
    · simp
  have sizes6 : ∀ i j, Arithmetic.V.EffectiveForm.BddDegA (D + s) (ElimZero i j) := by
    intro i j
    simp only [ElimZero, Matrix.of_apply]
    split_ifs
    · exact boundedDegree_5 (boundedDegree_138 i)
    · exact arithmeticEffectiveForm_10 (by rw [mul_add, mul_one, add_comm]; exact Nat.add_le_add_left hxs D)
    · exact boundedDegreeMvPoly_3 _
  have hpowA : ∀ m, (ElimZero ^ m).map ι = (MvPolynomial.C ((D : ℚ) ^ (x + 1)) : MvPolynomial σ ℚ) ^ m •
      matrixNatDegree n (derivativeAux n g) ^ m := fun m => by
    rw [Matrix.map_pow, hCz, smul_pow]
  let matrixAux_960 : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ) := ∑ m ∈ Finset.range (n + 2),
    (MvPolynomial.C ((D : ℤ) ^ ((n + 1 - m) * (x + 1)) * ((m + k).choose k : ℤ)) * G
        (m + k)) • ElimZero ^ m
  have hlt : (hasseDeriv k g).natDegree < n + 2 :=
    (natDegree_hasseDeriv_le _ _).trans_lt (by omega)
  have mvPolyCastRingHom_6 : matrixAux_960.map ι = (MvPolynomial.C ((D : ℚ) ^ (x + (n + 1) * (x + 1))) : MvPolynomial σ ℚ) •
      aeval (matrixNatDegree n (derivativeAux n g)) (hasseDeriv k g) := by
    refine Matrix.ext fun i j => ?_
    simp only [matrixAux_960]
    rw [Matrix.map_apply, Matrix.smul_apply, aeval_eq_sum_range' hlt, Matrix.sum_apply,
        Matrix.sum_apply,
      map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hpmAux := congrFun (congrFun (hpowA m) i) j
    rw [Matrix.map_apply] at hpmAux
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, hpmAux, map_mul, hG,
      hasseDeriv_coeff, Matrix.smul_apply, smul_eq_mul, finsuppEq_25 hm', pow_add, pow_add,
          pow_mul]
    simp only [ι, map_mul, map_pow, eq_intCast, Int.cast_natCast, map_natCast]
    ring
  have hAb : ∀ i j, Arithmetic.V.EffectiveForm.BddDegA
      (D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) (matrixAux_960 i j) := by
    intro i j
    simp only [matrixAux_960, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have := boundedDegreeMembership_2 (Finset.range (n + 2)) _ fun m hm => boundedDegree (g' :=
      D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n)) ?_
      (boundedDegree_3 (boundedDegree_3 (boundedDegree_3
          (arithmeticEffectiveForm_10 (D := D) (y := (n + 1 - m) * (x + 1)) le_rfl)
        (boundedDegreeMvPoly_4 (g := 2 * n + 1) (m := ((m + k).choose k : ℤ)) ?_)) (hBaseMembership (m + k)))
        (boundedDegreeCard_8 sizes6 m i j))
    · simpa [map_mul, mul_assoc] using this
    · have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have h1 : D * ((n + 1 - m) * (x + 1)) ≤ D * ((n + 1) * (x + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      have h2 : m * (D + s + n) ≤ (n + 1) * (D + s + n) := Nat.mul_le_mul_right _ hm'
      omega
    · have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [Int.natAbs_natCast]
      exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have := charpolyCoeff _ matrixAux_960 mvPolyCastRingHom_6 hAb i
  simpa [aevalDerivative] using this
/-- 由多项式不等式推出aevalDerivative。 -/
theorem coeffAux_21 {n D x s k : ℕ} (hD0 : 0 < D) (hD : (n + 1) ∣ D) (hk : k ≤ n)
    {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1) (hc : ∀ i, MvPolyCastRingHomCond_2 D x s (g.coeff i))
    (hxs : D * x ≤ s) (i : ℕ) :
    MvPolyCastRingHomCond_2 D (n * (x + (n + 1) * (x + 1))) (12 * n * (n + 1) * (s + D))
        ((aevalDerivative n k g).coeff i) := by
  refine (coeffAux_17 hD hk hg hc hxs i).mono ?_
  have hnDImpl : n + 1 ≤ D := Nat.le_of_dvd hD0 hD
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h3 : (n + 1) * (D * x) ≤ (n + 1) * s := Nat.mul_le_mul_left _ hxs
  have key : D * (x + (n + 1) * (x + 1)) +
      ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 + n) ≤
      12 * (n + 1) * (s + D) := by nlinarith
  calc _ = n * (D * (x + (n + 1) * (x + 1)) +
        ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 +
            n)) := by ring
    _ ≤ n * (12 * (n + 1) * (s + D)) := Nat.mul_le_mul_left _ key
    _ = _ := by ring
/-- 由多项式不等式推出所需的x'存在。 -/
theorem coeffLeFactorial {D : ℕ} (hD0 : 0 < D) : ∀ (n x s : ℕ) (g : (MvPolynomial σ ℚ)[X]),
    n.factorial ∣ D → g.natDegree ≤ n → D * x ≤ s → (∀ i, MvPolyCastRingHomCond_2 D x s (g.coeff i)) →
    ∀ q ∈ rangeCoeff_2 n g, ∃ x', x' + 1 ≤ n.factorial ^ 2 * (x + 1) ∧
      MvPolyCastRingHomCond_2 D x' (13 ^ n * n.factorial ^ 2 * (s + D)) q
  | 0, _, _, _, _, _, _, _, q, hq => by simp [rangeCoeff_2] at hq
  | n + 1, x, s, g, hfac, hg, hxs, hc, q, hq => by
    simp only [rangeCoeff_2, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hq
    have hdvd : (n + 1) ∣ D := (Nat.dvd_factorial (by omega) le_rfl).trans hfac
    have hMvPolyEval_2 : n.factorial ∣ D := (Nat.factorial_dvd_factorial (by omega)).trans hfac
    have hF : 0 < n.factorial := Nat.factorial_pos n
    have hP : 0 < 13 ^ n := by positivity
    rw [Nat.factorial_succ, pow_succ 13 n]
    rcases hq with (⟨i, -, rfl⟩ | hq) | ⟨k, hk, hq⟩
    · refine ⟨x, ?_, (hc i).mono ?_⟩
      · have : 1 ≤ ((n + 1) * n.factorial) ^ 2 := Nat.one_le_pow _ _ (by positivity)
        nlinarith
      · have : 1 ≤ 13 ^ n * 13 * ((n + 1) * n.factorial) ^ 2 :=
            Nat.one_le_iff_ne_zero.mpr (by positivity)
        calc s ≤ 1 * (s + D) := by omega
          _ ≤ _ := Nat.mul_le_mul_right _ this
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [rangeCoeff_2] at hq
      obtain ⟨x', hx', h'⟩ := coeffLeFactorial hD0 n (x + 1) (D + s) (derivativeAux n g) hMvPolyEval_2
        ((natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans (by omega)))
        (by rw [mul_add, mul_one, add_comm]; exact Nat.add_le_add_left hxs D)
        (coeffAux_22 hdvd hg hc) q hq
      refine ⟨x', ?_, h'.mono ?_⟩
      · have h5 : 2 ≤ (n + 1) ^ 2 := by nlinarith
        have h4 : x + 1 + 1 ≤ (n + 1) ^ 2 * (x + 1) := by
          nlinarith [Nat.mul_le_mul_right (x + 1) h5]
        calc x' + 1 ≤ n.factorial ^ 2 * (x + 1 + 1) := hx'
          _ ≤ n.factorial ^ 2 * ((n + 1) ^ 2 * (x + 1)) := Nat.mul_le_mul_left _ h4
          _ = ((n + 1) * n.factorial) ^ 2 * (x + 1) := by ring
      · calc 13 ^ n * n.factorial ^ 2 * (D + s + D) ≤
              13 ^ n * n.factorial ^ 2 * (13 * (n + 1) ^ 2 * (s + D)) :=
            Nat.mul_le_mul_left _ (by
              have h5 : 2 ≤ 13 * (n + 1) ^ 2 := by nlinarith
              nlinarith [Nat.mul_le_mul_right (s + D) h5])
          _ = _ := by ring
    · have hk' : k ≤ n := Nat.lt_succ_iff.mp hk
      have hnDImpl : n + 1 ≤ D := Nat.le_of_dvd hD0 hdvd
      obtain ⟨x', hx', h'⟩ := coeffLeFactorial hD0 n (n * (x + (n + 1) * (x + 1)))
        (12 * n * (n + 1) * (s + D)) (aevalDerivative n k g) hMvPolyEval_2
            (XPowCompNatDegreeHasseDerivLeTheory.charpolyLeN _)
        (by
          have h3 : (n + 1) * (D * x) ≤ (n + 1) * s := Nat.mul_le_mul_left _ hxs
          have key : D * (x + (n + 1) * (x + 1)) ≤ 12 * (n + 1) * (s + D) := by nlinarith
          calc D * (n * (x + (n + 1) * (x + 1))) = n * (D * (x + (n + 1) * (x + 1))) := by ring
            _ ≤ n * (12 * (n + 1) * (s + D)) := Nat.mul_le_mul_left _ key
            _ = _ := by ring)
        (coeffAux_21 hD0 hdvd hk' hg hc hxs) q hq
      refine ⟨x', ?_, h'.mono ?_⟩
      · have h4 : n * (x + (n + 1) * (x + 1)) + 1 ≤ (n + 1) ^ 2 * (x + 1) := by nlinarith
        calc x' + 1 ≤ n.factorial ^ 2 * (n * (x + (n + 1) * (x + 1)) + 1) := hx'
          _ ≤ n.factorial ^ 2 * ((n + 1) ^ 2 * (x + 1)) := Nat.mul_le_mul_left _ h4
          _ = ((n + 1) * n.factorial) ^ 2 * (x + 1) := by ring
      · calc 13 ^ n * n.factorial ^ 2 * (12 * n * (n + 1) * (s + D) + D) ≤
              13 ^ n * n.factorial ^ 2 * (13 * (n + 1) ^ 2 * (s + D)) :=
            Nat.mul_le_mul_left _ (by nlinarith)
          _ = _ := by ring
end CoeCompRingHomApplyNatDegreeHasseTheory
end Arithmetic.One
end
end
end

/- P.M30064 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.One
namespace MvPolyFactorialCond
open Polynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond CoeCompRingHomApplyNatDegreeHasseTheory
/-- 由整数约束推出arithmeticOne_3。 -/
theorem mvPolyCoeff_4 (D d : ℕ) (i : ℕ) :
    MvPolyCastRingHomCond_2 D 0 (3 * d + 2) ((arithmeticOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).coeff
        i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ :=
    MvPolynomial.X none ^ d + ∑ j : Fin d, MvPolynomial.X (some j) * MvPolynomial.X none ^ (j : ℕ)
  have hQ : Arithmetic.V.EffectiveForm.BddDegA (3 * d + 2) Q := by
    refine boundedDegree (g := 2 * d + 1) (by omega) (boundedDegree_6 (g := 2 * d)
      (boundedDegree (g := d * 1) (by omega) ?_)
      (boundedDegree (g := d + (Finset.univ : Finset (Fin d)).card) (by simp; omega)
        (boundedDegreeMembership_2 _ _ fun j _ => ?_)))
    · exact boundedDegree_4 (boundedDegreeMvPoly (σ := Option (Fin d)) none) d
    · exact boundedDegree (g := 1 + (j : ℕ) * 1) (by have := j.2; omega)
        (boundedDegree_3 (boundedDegreeMvPoly _) (boundedDegree_4 (boundedDegreeMvPoly _) _))
  have hmapAux : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
      arithmeticOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) := by
    simp [Q, arithmeticOne_3, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
        Polynomial.map_sum]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (optionEquivLeftAux hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← hmapAux, coeff_map]
/-- 由整数约束推出arithmeticOne_3。 -/
theorem mvPolyCoeff_5 (D d : ℕ) (i : ℕ) :
    MvPolyCastRingHomCond_2 D 0 (3 * d + 2) (((-1) ^ d *
        (arithmeticOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
      (1 - X)).coeff i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ := MvPolynomial.C ((-1 : ℤ) ^ d) *
    ((1 - MvPolynomial.X none) ^ d + ∑ j : Fin d,
        MvPolynomial.X (some j) * (1 - MvPolynomial.X none) ^ (j : ℕ))
  have h1 : Arithmetic.V.EffectiveForm.BddDegA 2 (1 - MvPolynomial.X none : MvPolynomial (Option (Fin d)) ℤ) := by
    rw [sub_eq_add_neg, ← MvPolynomial.C_1]
    exact boundedDegree_6 (boundedDegreeMvPoly_4 (by norm_num)) (boundedDegree_5 (boundedDegreeMvPoly _))
  have hQ : Arithmetic.V.EffectiveForm.BddDegA (3 * d + 2) Q := by
    refine boundedDegree (g := 0 + (3 * d + 2)) (by omega)
        (boundedDegree_3 (g := 0) (boundedDegreeMvPoly_4 (by simp)) ?_)
    refine boundedDegree_6 (g := 3 * d + 1) (boundedDegree (g := d * 2) (by omega) ?_)
      (boundedDegree (g := 2 * d + 1 + (Finset.univ : Finset (Fin d)).card) (by simp; omega)
        (boundedDegreeMembership_2 _ _ fun j _ => ?_))
    · exact boundedDegree_4 h1 d
    · exact boundedDegree (g := 1 + (j : ℕ) * 2) (by have := j.2; omega)
        (boundedDegree_3 (boundedDegreeMvPoly _) (boundedDegree_4 h1 _))
  have hmapAux : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
      (-1) ^ d * (arithmeticOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X) := by
    simp [Q, arithmeticOne_3, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
      Polynomial.map_sum, Polynomial.sum_comp]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (optionEquivLeftAux hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← hmapAux, coeff_map]
/-- 验证MatDer。 -/
theorem totalDegreeEqDerivation {σ : Type} {b : ℕ} {F : MvPolynomial σ ℤ} (h : Arithmetic.V.EffectiveForm.BddDegA b F) :
    Arithmetic.submoduleMatrix.NumberFieldSide.MatDer 2 b F := h
/-- 用归纳法证明幂的上界。 -/
theorem powLeFactorial (d : ℕ) : 13 ^ d ≤ (d + 3).factorial ^ 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show d + 1 + 3 = (d + 3) + 1 by ring, Nat.factorial_succ, mul_pow, pow_succ, mul_comm]
    exact Nat.mul_le_mul (le_trans (by norm_num)
        (Nat.pow_le_pow_left (show 4 ≤ d + 3 + 1 by omega) 2)) ih
/-- 由多项式不等式推出幂的上界。 -/
theorem factorialBound_24 (d x' : ℕ) :
    d.factorial * ((d + 1).factorial ^ 2 - x') + 13 ^ d * d.factorial ^ 2 *
        (3 * d + 2 + d.factorial) ≤
      factorialAux_3 d := by
  set G := (d + 3).factorial
  have h1 : d.factorial ≤ G := Nat.factorial_le (by omega)
  have h2 : (d + 1).factorial ≤ G := Nat.factorial_le (by omega)
  have h6Aux : 6 ≤ G := by
    have h := Nat.factorial_le (show 3 ≤ d + 3 by omega)
    have h3 : Nat.factorial 3 = 6 := rfl
    omega
  have h3 : 3 * d + 2 ≤ G := by
    have hf : d + 2 ≤ (d + 2).factorial := Nat.self_le_factorial _
    have hG : G = (d + 3) * (d + 2).factorial := Nat.factorial_succ (d + 2)
    nlinarith
  have hA : d.factorial * ((d + 1).factorial ^ 2 - x') ≤ G * G ^ 2 :=
    Nat.mul_le_mul h1 ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left h2 2))
  have hB : 13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial) ≤ G ^ 2 * G ^ 2 * (G + G) :=
    Nat.mul_le_mul (Nat.mul_le_mul (powLeFactorial d) (Nat.pow_le_pow_left h1 2))
        (Nat.add_le_add h3 h1)
  have hG : G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) ≤ G ^ 6 := by
    have h5 : G ^ 3 ≤ G ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    calc G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) = G ^ 3 + 2 * G ^ 5 := by ring
      _ ≤ 3 * G ^ 5 := by omega
      _ ≤ G * G ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ = G ^ 6 := by ring
  exact (Nat.add_le_add hA hB).trans hG
end MvPolyFactorialCond
open MvPolyFactorialCond CoeCompRingHomApplyNatDegreeHasseTheory Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond in
/-- 由整数约束推出MvPolyFactorialCond。 -/
theorem factorialBoundFactorial : MvPolyFactorialCond := by
  refine ⟨fun R S _ _ _ _ φ d t => MapFlatMapLengthFlatMapTheory.polynomialMapMulEq φ t, fun d => ?_⟩
  intro 𝒮
  refine ⟨MapFlatMapLengthFlatMapTheory.factorialBound_9 _, fun f hf =>
    ⟨XPowCompNatDegreeHasseDerivLeTheory.mvPolyLeFactorial d f hf, ?_⟩⟩
  have hD0 : 0 < d.factorial := Nat.factorial_pos d
  have key : ∃ x', x' + 1 ≤ d.factorial ^ 2 * (0 + 1) ∧
      MvPolyCastRingHomCond_2 d.factorial x' (13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial)) f := by
    simp only [𝒮, rangeCoeffSymbols, List.mem_append] at hf
    rcases hf with hf | hf
    · exact coeffLeFactorial hD0 d 0 _ _ dvd_rfl (XPowCompNatDegreeHasseDerivLeTheory.mvPolyNatDegree d).1 (by simp)
        (mvPolyCoeff_4 _ d) f hf
    · exact coeffLeFactorial hD0 d 0 _ _ dvd_rfl (XPowCompNatDegreeHasseDerivLeTheory.mvPolyNatDegree_2 d).1 (by simp)
        (mvPolyCoeff_5 _ d) f hf
  obtain ⟨x', hx', hs⟩ := key
  have hE : x' ≤ (d + 1).factorial ^ 2 := by
    have := Nat.pow_le_pow_left (Nat.factorial_le (show d ≤ d + 1 by omega)) 2
    omega
  obtain ⟨F, hF, hb⟩ := hs.totalDeg ((d + 1).factorial ^ 2 - x')
  rw [Nat.add_sub_cancel' hE] at hF
  refine ⟨F, totalDegreeEqDerivation (boundedDegree (factorialBound_24 d x') hb), ?_⟩
  rw [hF, MvPolynomial.smul_eq_C_mul]
end Arithmetic.One
end
end
section
noncomputable section
namespace Arithmetic.One
open Polynomial
variable {R : Type} [CommRing R]
/-- 按条件分段定义arithmeticOne_6。 -/
private def arithmeticOne_6 {n : ℕ} (a : Fin n → R) (i : ℕ) : R := if h : i < n then a ⟨i, h⟩ else 0
/-- 以乘积定义rangeAux_56。 -/
private def rangeAux_56 {n : ℕ} (a : Fin n → R) (k : ℕ) : R[X] :=
  ∏ i ∈ Finset.range k, (X - C (arithmeticOne_6 a i))
/-- 由prod_range_succ推出和式恒等式。 -/
private theorem rangeEq_75 {n : ℕ} (a : Fin n → R) (k : ℕ) :
    rangeAux_56 a (k + 1) = rangeAux_56 a k * (X - C (arithmeticOne_6 a k)) :=
  Finset.prod_range_succ _ _
/-- 由monic_X_sub_C推出rangeAux_56。 -/
private theorem rangeMonic {n : ℕ} (a : Fin n → R) (k : ℕ) : (rangeAux_56 a k).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
/-- 改写后证明rangeAux_56恒等式。 -/
private theorem rangeEqK [Nontrivial R] {n : ℕ} (a : Fin n → R) (k : ℕ) :
    (rangeAux_56 a k).natDegree = k := by
  rw [rangeAux_56, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp
/-- 改写后证明rangeAux_56恒等式。 -/
private theorem rangeEqProd {n : ℕ} (a : Fin n → R) : rangeAux_56 a n = ∏ i,
    (X - C (a i)) := by
  rw [rangeAux_56, ← Fin.prod_univ_eq_prod_range]
  simp [arithmeticOne_6]
/-- 逐点定义matrixAux_430。 -/
private def matrixAux_430 {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i k => (rangeAux_56 a k).coeff i
/-- 按条件分段定义matrixAux_458。 -/
private def matrixAux_458 {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j k => if j = k then a k else if (j : ℕ) = k + 1 then 1 else 0
/-- 改写后证明IsUnit。 -/
private theorem isUnitMatrix_5 [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    IsUnit (matrixAux_430 a) := by
  have ht := Matrix.matrixOfPolynomials_isUpperTriangular (fun k : Fin n => rangeAux_56 a k)
    fun k => (rangeEqK a k).le
  rw [Matrix.isUnit_iff_isUnit_det, matrixAux_430, Matrix.det_of_isUpperTriangular ht]
  have hd : ∀ k : Fin n, (rangeAux_56 a k).coeff k = 1 := fun k => by
    have := (rangeMonic a k).coeff_natDegree
    rwa [rangeEqK] at this
  simp [hd]
/-- 用归纳法证明和式恒等式。 -/
private theorem coeffEq_93 {n : ℕ} (g p : R[X]) (i : Fin n) :
    ∑ j, matrixNatDegree n g i j * p.coeff j = (X * p).coeff i - g.coeff i * p.coeff (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [Fin.sum_univ_castSucc]
  simp only [matrixNatDegree, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, add_tsub_cancel_right]
  have hNeA : ∀ j : Fin m, ¬ (j : ℕ) + 1 = m + 1 := fun j => by have := j.isLt; omega
  simp only [hNeA, ite_false, ite_true, ite_mul, one_mul, zero_mul]
  induction i using Fin.cases with
  | zero => simp
  | succ i =>
    rw [Finset.sum_eq_single i]
    · simp [coeff_X_mul]; ring
    · intro j _ hj
      have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
      simp [this]
    · simp
/-- 分情形证明乘积恒等式。 -/
private theorem matrixEq_506 [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    matrixNatDegree n (∏ i, (X - C (a i))) * matrixAux_430 a = matrixAux_430 a * matrixAux_458 a := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [matrixAux_430, Matrix.of_apply]
  rw [coeffEq_93]
  have hsplit : ∀ j : Fin n, (rangeAux_56 a j).coeff i * matrixAux_458 a j k =
      (if j = k then (rangeAux_56 a k).coeff i * a k else 0) +
        (if (j : ℕ) = k + 1 then (rangeAux_56 a j).coeff i else 0) := fun j => by
    simp only [matrixAux_458, Matrix.of_apply]
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hk : arithmeticOne_6 a k = a k := by simp [arithmeticOne_6]
  have hsucc := congrArg (fun p => p.coeff (i : ℕ)) (rangeEq_75 a k)
  simp only [hk, mul_sub, coeff_sub, coeff_mul_C] at hsucc
  rw [← rangeEqProd, mul_comm (rangeAux_56 a k) X] at *
  by_cases hlt : (k : ℕ) + 1 < n
  · rw [Finset.sum_eq_single ⟨k + 1, hlt⟩]
    · have h0 : (rangeAux_56 a k).coeff (n - 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [rangeEqK]; omega)
      simp only [ite_true, h0, mul_zero, sub_zero]
      rw [hsucc]; ring
    · intro j _ hj
      have : ¬ (j : ℕ) = k + 1 := fun h => hj (Fin.ext h)
      simp [this]
    · simp
  · have hn : n = (k : ℕ) + 1 := by have := k.isLt; omega
    have h1 : (rangeAux_56 a k).coeff    (n - 1) = 1 := by
      have := (rangeMonic a k).coeff_natDegree
      rw [rangeEqK] at this
      rwa [show n - 1 = (k : ℕ) by omega]
    have hz : ∀ j : Fin n, ¬ (j : ℕ) = k + 1 := fun j => by have := j.isLt; omega
    simp only [hz, ite_false, Finset.sum_const_zero, add_zero, h1, mul_one]
    rw [congrArg (rangeAux_56 a) hn, hsucc]; ring
/-- 改写后证明乘积恒等式。 -/
private theorem mulEq_439 {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular)
    (hB : B.IsLowerTriangular) (i : Fin n) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hB (show OrderDual.toDual i < OrderDual.toDual j from h), mul_zero]
    · rw [hA (show OrderDual.toDual j < OrderDual.toDual i from h), zero_mul]
  · simp
/-- 用归纳法证明aeval等条件同时成立。 -/
private theorem aevalEqEval_19 {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular)
    (h : R[X]) : (aeval A h).IsLowerTriangular ∧ ∀ i, aeval A h i i = h.eval (A i i) := by
  induction h using Polynomial.induction_on with
  | C c =>
    rw [aeval_C, Matrix.algebraMap_eq_diagonal]
    exact ⟨Matrix.blockTriangular_diagonal _, fun i => by simp⟩
  | add p q hp hq =>
    rw [map_add]
    exact ⟨hp.1.add hq.1, fun i => by simp [hp.2, hq.2]⟩
  | monomial k c ih =>
    have he : aeval A (C c * X ^ (k + 1)) = aeval A (C c * X ^ k) * A := by
      simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he]
    exact ⟨ih.1.mul hA, fun i => by
      rw [mulEq_439 ih.1 hA, ih.2]; simp [pow_succ, mul_assoc]⟩
/-- 用归纳法证明求值恒等式。 -/
private theorem aevalEq_186 {n : ℕ} {M P L : Matrix (Fin n) (Fin n) R} (hML : M * P = P * L)
    (h : R[X]) : aeval M h * P = P * aeval L h := by
  induction h using Polynomial.induction_on with
  | C c => simp [Algebra.commutes]
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial k c ih =>
    have he : ∀ A : Matrix (Fin n) (Fin n) R, aeval A (C c * X ^ (k + 1)) =
        aeval A (C c * X ^ k) * A := by
      intro A; simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he, he, mul_assoc, hML, ← mul_assoc, ih, mul_assoc]
/-- 由整数约束推出IsDomainAevalCond。 -/
theorem matrixIsLowerTriangular : IsDomainAevalCond := by
  intro R _ _ _ n a h
  obtain ⟨U, hU⟩ := isUnitMatrix_5 a
  have hL : (matrixAux_458 a).IsLowerTriangular :=
      fun j k (hjk : OrderDual.toDual k < OrderDual.toDual j) => by
    have hEquivEqBy_2 : j < k := hjk
    have h1 : j ≠ k := hEquivEqBy_2.ne
    have h2 : ¬ (j : ℕ) = k + 1 := by have : (j : ℕ) < k := hEquivEqBy_2; omega
    simp [matrixAux_458, h1, h2]
  have hconj : aeval (matrixNatDegree n (∏ i, (X - C (a i)))) h =
      (U : Matrix (Fin n) (Fin n) R) * aeval (matrixAux_458 a) h * (U : Matrix (Fin n) (Fin n) R)⁻¹ := by
    rw [hU, ← aevalEq_186 (matrixEq_506 a) h, ← hU, ← Matrix.coe_units_inv,
        mul_assoc,
      Units.mul_inv, mul_one]
  rw [hconj, Matrix.charpoly_units_conj, ← Matrix.charpoly_transpose]
  have hT : (aeval (matrixAux_458 a) h).transpose.IsUpperTriangular := fun i j (hij : j < i) =>
    (aevalEqEval_19 hL h).1 (show OrderDual.toDual i < OrderDual.toDual j from hij)
  refine (Matrix.charpoly_of_isUpperTriangular _ hT).trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [Matrix.transpose_apply, (aevalEqEval_19 hL h).2]
  simp [matrixAux_458]
end Arithmetic.One
end
end
section
noncomputable section
namespace Arithmetic.One
open Polynomial Arithmetic.submoduleMatrix.NumberFieldSide
namespace ArithRelativeFormCond_4
/-- 改写后证明arithmeticOne_3等条件同时成立。 -/
theorem monicEqD {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] {d : ℕ} (t : Fin d → R) :
    (arithmeticOne_3 t).Monic ∧ (arithmeticOne_3 t).natDegree = d := by
  have h := degree_sum_fin_lt t
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [arithmeticOne_3, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
/-- 化简后证明arithmeticOne_3恒等式。 -/
theorem polynomialMapSumGt_2 {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (f : R →+* S)
    {d : ℕ} (t : Fin d → R) : (arithmeticOne_3 t).map f = arithmeticOne_3 (fun l => f (t l)) := by
  simp [arithmeticOne_3, Polynomial.map_sum]
/-- 用外延性验证乘积恒等式。 -/
theorem matrixEq_170 {F L : Type} [Field F] [NumberField F] [Field L]
    [CharZero L] {d : ℕ}
    (σ : Fin d → (F →ₐ[ℚ] L)) (e : Module.Basis (Fin d) ℚ F) (x : F) :
    (Matrix.of fun i j => σ i (e j)) * (Algebra.leftMulMatrix e x).map (algebraMap ℚ L) =
      Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j) := by
  ext i j
  have h : σ i (x * e j) = ∑ k, σ i (e k) * algebraMap ℚ L (e.repr (x * e j) k) := by
    conv_lhs => rw [← e.sum_repr (x * e j)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm]
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.of_apply, ← map_mul, h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  rfl
/-- 用外延性验证Matrix.of非零。 -/
theorem matrixNeZero_9 {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L]
    [IsAlgClosed L]
    {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (e : Module.Basis (Fin d) ℚ F) :
    (Matrix.of fun i j => σ i (e j)).det ≠ 0 := by
  have hT : (Matrix.of fun i j => σ i (e j)) =
      (Algebra.embeddingsMatrixReindex ℚ L e σ).transpose := by
    ext i j
    rfl
  rw [hT, Matrix.det_transpose]
  intro h0
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ L e σ
  rw [h0, zero_pow two_ne_zero, ← map_zero (algebraMap ℚ L)] at h
  exact Algebra.discr_not_zero_of_basis ℚ e ((algebraMap ℚ L).injective h)
/-- 改写后证明Algebra.lmul恒等式。 -/
theorem lmulEqProd {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L]
    [IsAlgClosed L]
    {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x : F) (hd : Module.finrank ℚ F = d) :
    (Algebra.lmul ℚ F x).charpoly.map (algebraMap ℚ L) = ∏ i, (X - C (σ i x)) := by
  let e : Module.Basis (Fin d) ℚ F := Module.finBasisOfFinrankEq ℚ F hd
  have hQ : IsUnit (Matrix.of fun i j => σ i (e j)).det := (matrixNeZero_9 σ e).isUnit
  have hM : (Algebra.leftMulMatrix e x).map (algebraMap ℚ L) =
      (Matrix.of fun i j => σ i (e j))⁻¹ *
        (Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j)) := by
    rw [← matrixEq_170 (fun i => σ i) e x, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul ℚ F x) e, ← Algebra.leftMulMatrix_apply,
    ← Matrix.charpoly_map, hM, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hQ,
    Matrix.mul_one, Matrix.charpoly_diagonal]
/-- 由Multiset.map推出乘积恒等式。 -/
theorem rootsEqMultiset {R : Type} [CommRing R] [IsDomain R] {d : ℕ} (v : Fin d → R) :
    (∏ i, (X - C (v i))).roots = Multiset.map v Finset.univ.val := by
  have h := roots_multiset_prod_X_sub_C (Multiset.map v Finset.univ.val)
  rwa [Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod] at h
/-- 改写后证明基数恒等式。 -/
theorem univEqMultiset {α : Type} [DecidableEq α] {d : ℕ} (f : Fin d → α) (c : α) :
    (Finset.univ.filter fun j => f j = c).card =
        Multiset.count c (Multiset.map f Finset.univ.val) := by
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ => eq_comm
/-- 改写后证明所需的e存在。 -/
theorem existsCardCardSubtype {α : Type} [DecidableEq α] {d : ℕ} (f g : Fin d → α)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∃ e : Fin d ≃ Fin d, ∀ i, g (e i) = f i := by
  have hc : ∀ c, Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := fun c => by
    rw [Fintype.card_subtype, Fintype.card_subtype, univEqMultiset, univEqMultiset, h]
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), Equiv.ofFiberEquiv_map _⟩
/-- 由TrivSqZeroExt.inl构造powerSeriesDualNumber。 -/
def powerSeriesDualNumber (L : Type) [CommRing L] : PowerSeries L →+* DualNumber L where
  toFun f := TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr (PowerSeries.coeff 1 f)
  map_one' := by ext <;> simp [PowerSeries.coeff_one]
  map_mul' f g := by
    ext
    · simp
    · simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp
/-- 由定义得系数恒等式。 -/
theorem trivSqZeroExtEq {L : Type} [CommRing L] (f : PowerSeries L) :
    powerSeriesDualNumber L f = TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr
        (PowerSeries.coeff 1 f) :=
  rfl
/-- 整理多项式得求值恒等式。 -/
theorem evalEqDerivative_4 {L : Type} [CommRing L] (P U : L[X]) (y b : L) :
    (eval (TrivSqZeroExt.inl y + TrivSqZeroExt.inr b)
      (P.map (TrivSqZeroExt.inlHom L L) + C DualNumber.eps * U.map
          (TrivSqZeroExt.inlHom L L))).snd =
      (derivative P).eval y * b + U.eval y := by
  have hsq : (TrivSqZeroExt.inr b : DualNumber L) ^ 2 = 0 := by
    rw [sq, TrivSqZeroExt.inr_mul_inr]
  have hinl : ∀ Q : L[X], eval (TrivSqZeroExt.inl y) (Q.map (TrivSqZeroExt.inlHom L L)) =
      TrivSqZeroExt.inl (Q.eval y) := fun Q => eval_map_apply (TrivSqZeroExt.inlHom L L) y
  rw [eval_add_of_sq_eq_zero _ _ _ hsq]
  simp [derivative_map, hinl]
  ring
/-- 用外延性验证TrivSqZeroExt.inr恒等式。 -/
theorem trivSqZeroExtEqDualNumber {L : Type} [CommRing L] (b : L) :
    (TrivSqZeroExt.inr b : DualNumber L) = DualNumber.eps * TrivSqZeroExt.inl b := by
  ext <;> simp
end ArithRelativeFormCond_4
end Arithmetic.One
end
end
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.SymbolBound
open Polynomial NumberField Arithmetic.One Arithmetic.submoduleMatrix.NumberFieldSide
/-- 要求所需的L存在。 -/
def NumFieldAbsValCond_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ),
    IsNonarchimedean w →
  ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L)
      (w' : AbsoluteValue L ℝ),
    IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z
end Arithmetic.Variants.PrAxioms.SymbolBound
end
end
end

/- P.M52047 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.One
open PowerSeries in
/-- 整理多项式得z₁。 -/
private lemma powDvdEval_2 {L : Type} [Field L] (P : Polynomial (PowerSeries L))
    {z₁ z₂ : PowerSeries L} {n : ℕ} (h₁ : X ∣ z₁) (h₂ : X ∣ z₂) (h : X ^ n ∣ z₁ - z₂) :
    X ^ (n + 1) ∣ z₁ ^ 2 * P.eval z₁ - z₂ ^ 2 * P.eval z₂ := by
  have e : z₁ ^ 2 * P.eval z₁ - z₂ ^ 2 * P.eval z₂ =
      (z₁ - z₂) * ((z₁ + z₂) * P.eval z₁) + z₂ ^ 2 * (P.eval z₁ - P.eval z₂) := by ring
  rw [e]
  refine dvd_add ?_ ?_
  · rw [pow_succ]
    exact mul_dvd_mul h (dvd_mul_of_dvd_left (dvd_add h₁ h₂) _)
  · rw [pow_succ']
    exact mul_dvd_mul (dvd_pow h₂ two_ne_zero) (h.trans (Polynomial.sub_dvd_eval_sub z₁ z₂ P))
open PowerSeries in
/-- 用外延性验证两项为零。 -/
private lemma valueEqZero_278 {L : Type} [Field L] {φ : PowerSeries L}
    (h : ∀ n, X ^ (n + 1) ∣ φ) : φ = 0 := by
  ext n
  simpa using X_pow_dvd_iff.mp (h n) n (Nat.lt_succ_self n)
open PowerSeries in
/-- 用归纳法证明PolyPowerSeriesCond。 -/
theorem hyPowerSeries : PolyPowerSeriesCond := by
  intro L _ G y hy hy'
  set a : PowerSeries L := C y
  set Q := Polynomial.taylor a G
  set u := G.derivative.eval a
  have hQa : constantCoeff (Q.coeff 0) = 0 := by
    rw [Polynomial.taylor_coeff_zero, ← Polynomial.eval_map_apply, constantCoeff_C]; exact hy
  have hu : constantCoeff u ≠ 0 := by
    rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map, constantCoeff_C]; exact hy'
  set v := u⁻¹
  have hvAux : v * u = 1 := PowerSeries.inv_mul_cancel u hu
  set K := Q - Polynomial.C (Q.coeff 0) - Polynomial.C (Q.coeff 1) * Polynomial.X
  have hK : Polynomial.X ^ 2 ∣ K := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    interval_cases d <;> simp [K, Polynomial.coeff_C, Polynomial.coeff_X]
  obtain ⟨P, hP⟩ := hK
  have hQ : ∀ z, Q.eval z = Q.coeff 0 + u * z + z ^ 2 * P.eval z := by
    intro z
    have e : Q = K + Polynomial.C (Q.coeff 0) + Polynomial.C (Q.coeff 1) * Polynomial.X := by
      simp only [K]; ring
    rw [e, hP]
    simp [Q, u, Polynomial.taylor_coeff_one]
    ring
  set S : PowerSeries L → PowerSeries L := fun z => -(v * (Q.coeff 0 + z ^ 2 * P.eval z))
  have hClBallMem : X ∣ Q.coeff 0 := X_dvd_iff.mpr hQa
  have hPowerSeries : ∀ z, X ∣ z → X ∣ S z := fun z hz =>
    dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_add hClBallMem
        (dvd_mul_of_dvd_left (dvd_pow hz two_ne_zero) _)) _)
  have hSd : ∀ z₁ z₂ n, X ∣ z₁ → X ∣ z₂ → X ^ n ∣ z₁ - z₂ → X ^ (n + 1) ∣ S z₁ - S z₂ := by
    intro z₁ z₂ n h₁ h₂ h
    have e : S z₁ - S z₂ = -(v * (z₁ ^ 2 * P.eval z₁ - z₂ ^ 2 * P.eval z₂)) := by
      simp only [S]; ring
    rw [e]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (powDvdEval_2 P h₁ h₂ h) _)
  set z : ℕ → PowerSeries L := fun n => S^[n] 0
  have hzs : ∀ n, z (n + 1) = S (z n) := fun n => Function.iterate_succ_apply' S n 0
  have hz : ∀ n, X ∣ z n := by
    intro n
    induction n with
    | zero => exact dvd_zero _
    | succ n ih => rw [hzs]; exact hPowerSeries _ ih
  have hstepA : ∀ n, X ^ n ∣ z (n + 1) - z n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hSd _ _ _ (hz (n + 1)) (hz n) ih
      rwa [← hzs (n + 1), ← hzs n] at h
  have auxAux : ∀ n m, n ≤ m → X ^ n ∣ z m - z n := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hnm ih =>
      have e : z (m + 1) - z n = (z (m + 1) - z m) + (z m - z n) := by ring
      rw [e]
      exact dvd_add ((pow_dvd_pow X hnm).trans (hstepA m)) ih
  set ζ : PowerSeries L := mk fun j => coeff j (z (j + 1))
  have hlim : ∀ n, X ^ n ∣ ζ - z n := by
    intro n
    rw [X_pow_dvd_iff]
    intro m hm
    have h := X_pow_dvd_iff.mp (auxAux (m + 1) n hm) m (Nat.lt_succ_self m)
    rw [map_sub, sub_eq_zero] at h
    rw [map_sub, coeff_mk, h, sub_self]
  have hζ : X ∣ ζ := by
    have e : ζ = (ζ - z 1) + z 1 := by ring
    rw [e]
    exact dvd_add (by simpa using hlim 1) (hz 1)
  have hfix : S ζ = ζ := by
    rw [← sub_eq_zero]
    refine valueEqZero_278 fun n => ?_
    have e : S ζ - ζ = (S ζ - S (z n)) - (ζ - z (n + 1)) := by rw [hzs]; ring
    rw [e]
    exact dvd_sub (hSd _ _ _ hζ (hz n) (hlim n)) (hlim (n + 1))
  refine ⟨ζ + a, ?_, ?_⟩
  · rw [← Polynomial.taylor_eval, hQ]
    have h : -(v * (Q.coeff 0 + ζ ^ 2 * P.eval ζ)) = ζ := hfix
    linear_combination (-u) * h - (Q.coeff 0 + ζ ^ 2 * P.eval ζ) * hvAux
  · rw [map_add, X_dvd_iff.mp hζ, constantCoeff_C, zero_add]
end Arithmetic.One
end
end
end

/- P.M87814 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.SymbolBound
open Polynomial Arithmetic.One
namespace ArithVariantsCond_4
section Values
variable {L : Type} [Field L] (w : AbsoluteValue L ℝ) {q : ℕ}
/-- 逐步推得两项为一。 -/
theorem oneEq_24 (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) = (q : ℝ)⁻¹) {m : ℕ}
    (hm : ¬ q ∣ m) : w (m : L) = 1 := by
  have hint : ∀ k : ℤ, w (k : L) ≤ 1 := fun k =>
    hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)
  refine le_antisymm (hw.apply_natCast_le_one (by simp) (by simp)) (le_of_not_gt fun hlt => ?_)
  have hcop : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr hm).symm
  have hb := Nat.gcd_eq_gcd_ab m q
  rw [Nat.Coprime.gcd_eq_one hcop] at hb
  have h1 : (1 : L) = (m : L) * (m.gcdA q : L) + (q : L) * (m.gcdB q : L) := by
    have h := congrArg (Int.cast : ℤ → L) hb
    push_cast at h
    exact h
  have hq1Aux : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)
  have hmax := hw ((m : L) * (m.gcdA q : L)) ((q : L) * (m.gcdB q : L))
  rw [← h1, map_one, map_mul, map_mul, hwq] at hmax
  have ha : w (m : L) * w (m.gcdA q : L) < 1 :=
    calc _ ≤ w (m : L) * 1 := mul_le_mul_of_nonneg_left (hint _) (w.nonneg _)
      _ < 1 := by rw [mul_one]; exact hlt
  have hb' : (q : ℝ)⁻¹ * w (m.gcdB q : L) < 1 :=
    calc _ ≤ (q : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (hint _) (by positivity)
      _ < 1 := by rw [mul_one]; exact hq1Aux
  exact absurd hmax (not_le.mpr (max_lt ha hb'))
/-- 改写后证明至多为一。 -/
theorem oneBound_23 [CharZero L] (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) = (q : ℝ)⁻¹)
    {r : ℚ} (hr : ¬ q ∣ r.den) : w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀, oneEq_24 w hw hq hwq hr, div_one]
  exact hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)
/-- 由整数约束推出m.factorial为一。 -/
theorem factorialEqOne (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) = (q : ℝ)⁻¹) {m : ℕ}
    (hm : m < q) : w (m.factorial : L) = 1 :=
  oneEq_24 w hw hq hwq fun h => absurd (hq.dvd_factorial.mp h) (by omega)
end Values
section Symbols
variable {R : Type} [CommRing R] [Algebra ℚ R]
/-- 由整数约束推出属于rangeCoeff_2。 -/
theorem coeffMemAdd_4 {n k : ℕ} (g : R[X]) (hk : k ≤ n) : g.coeff k ∈ rangeCoeff_2 (n + 1) g := by
  rw [rangeCoeff_2]
  exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩))
/-- 改写后证明属于rangeCoeff_2。 -/
theorem sMemAdd_2 {n : ℕ} {g : R[X]} {s : R}
    (hs : s ∈ rangeCoeff_2 n (derivativeAux n g)) :
    s ∈ rangeCoeff_2 (n + 1) g := by
  rw [rangeCoeff_2]
  exact List.mem_append_left _ (List.mem_append_right _ hs)
/-- 由整数约束推出属于rangeCoeff_2。 -/
theorem sMemAdd {n k : ℕ} {g : R[X]} (hk : k ≤ n) {s : R}
    (hs : s ∈ rangeCoeff_2 n (aevalDerivative n k g)) : s ∈ rangeCoeff_2 (n + 1) g := by
  rw [rangeCoeff_2]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), hs⟩)
/-- 改写后证明derivativeAux等条件同时成立。 -/
theorem monicEqN [Nontrivial R] {n : ℕ} {g : R[X]} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (derivativeAux n g).Monic ∧ (derivativeAux n g).natDegree = n := by
  have hcoeff : ∀ m, (derivativeAux n g).coeff m =
      ((n + 1 : ℚ)⁻¹) • (g.coeff (m + 1) * (m + 1)) := fun m => by
    rw [derivativeAux, Polynomial.coeff_smul, coeff_derivative]
  have htop : (derivativeAux n g).coeff n = 1 := by
    rw [hcoeff, ← hd, hg.coeff_natDegree, one_mul, Algebra.smul_def,
      show ((n : R) + 1) = algebraMap ℚ R (n + 1) by
        simp, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  have hle : (derivativeAux n g).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [hcoeff, coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact_mod_cast Nat.succ_lt_succ hm),
        zero_mul, smul_zero]
  have hdegAux : (derivativeAux n g).natDegree = n :=
    le_antisymm hle (le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero))
  exact ⟨by rw [Monic, leadingCoeff, hdegAux, htop], hdegAux⟩
/-- 改写后证明aevalDerivative等条件同时成立。 -/
theorem monicEqN_2 [Nontrivial R] (n k : ℕ) (g : R[X]) :
    (aevalDerivative n k g).Monic ∧ (aevalDerivative n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [aevalDerivative, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
end Symbols
section Hasse
variable {R : Type} [CommRing R]
/-- 用外延性验证和式为一。 -/
theorem hasseDerivEqOne {n : ℕ} {g : R[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    hasseDeriv (n + 1) g = 1 := by
  ext m
  rw [hasseDeriv_coeff, coeff_one]
  rcases m with _ | m
  · simp [← hd, hg.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
/-- 改写后证明求值恒等式。 -/
theorem hasseDerivEqCoeff (k : ℕ) (g : R[X]) : (hasseDeriv k g).eval 0 = g.coeff k := by
  rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
  simp
end Hasse
section IdealEqRangeBoundCond
variable {L : Type} [Field L] (w : AbsoluteValue L ℝ) {q : ℕ}
/-- 逐步推得乘积小于一。 -/
theorem valuationLtOne_22 {u v : L} (hu : w u ≤ 1) (hvAux : w v < 1) : w (u * v) < 1 := by
  rw [map_mul]
  calc w u * w v ≤ 1 * w v := mul_le_mul_of_nonneg_right hu (w.nonneg _)
    _ < 1 := by rw [one_mul]; exact hvAux
/-- 由整数约束推出求值恒等式。 -/
theorem derivativeEqRange {G : L[X]} {N : ℕ} (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ i ∈ Finset.range (N + 1), (i : L) * G.coeff i := by
  rw [derivative_eval, sum_over_range' G (fun _ => by simp) (N + 1) (by omega)]
  exact Finset.sum_congr rfl fun i _ => by simp only [one_pow, mul_one]; ring
/-- 清分母后证明所需的e存在。 -/
theorem denEqPow [CharZero L] (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) = (q : ℝ)⁻¹) {ρ : L}
    (hρ : w ρ ≤ 1) {a₀ y₀ a₁ y₁ : L} {singleIdentity f : ℚ} (hSingleEqDivisibility : ¬ q ∣ singleIdentity.den) (hf : ¬ q ∣ f.den)
    (hyx : w y₀ ≤ w (a₀ + y₀)) (ha : w a₀ = (q : ℝ) ^ (-(singleIdentity : ℝ)))
    (hy : w y₀ = (q : ℝ) ^ (-(f : ℝ)))
    (hjaImpl : w (a₁ / a₀ - ρ * singleIdentity) < 1) (hjy : w (y₁ / y₀ - ρ * f) < 1) :
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (a₀ + y₀) = (q : ℝ) ^ (-(e : ℝ)) ∧
        w ((a₁ + y₁) / (a₀ + y₀) - ρ * e) < 1 := by
  have hq0Aux : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hq1Aux : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have ha0 : a₀ ≠ 0 := fun h => by
    rw [h, map_zero] at ha; exact (Real.rpow_pos_of_pos hq0Aux _).ne' ha.symm
  have hy0 : y₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hy; exact (Real.rpow_pos_of_pos hq0Aux _).ne' hy.symm
  have hx0 : a₀ + y₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hyx; exact (w.pos hy0).not_ge hyx
  have hax : w a₀ ≤ w (a₀ + y₀) := by
    have h := hw (a₀ + y₀) (-y₀)
    rw [add_neg_cancel_right, w.map_neg] at h
    exact h.trans (max_le le_rfl hyx)
  have key : ∀ e : L, (a₁ + y₁) / (a₀ + y₀) - ρ * e =
      a₀ / (a₀ + y₀) * (a₁ / a₀ - ρ * singleIdentity) + y₀ / (a₀ + y₀) * (y₁ / y₀ - ρ * f) +
        ρ * (a₀ / (a₀ + y₀) * (singleIdentity - e) + y₀ / (a₀ + y₀) * (f - e)) := by
    intro e
    field_simp
    ring
  have hu : w (a₀ / (a₀ + y₀)) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ hax (w.nonneg _)
  have hvAux : w (y₀ / (a₀ + y₀)) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ hyx (w.nonneg _)
  have hdiff : ∀ r s : ℚ, ¬ q ∣ r.den → ¬ q ∣ s.den → w ((r : L) - s) ≤ 1 := fun r s hr hs => by
    rw [sub_eq_add_neg]
    exact (hw _ _).trans (max_le (oneBound_23 w hw hq hwq hr)
        (by rw [w.map_neg]; exact oneBound_23 w hw hq hwq hs))
  have three : ∀ s t u : L, w s < 1 → w t < 1 → w u < 1 → w (s + t + u) < 1 := fun s t u hs ht hu =>
    (hw _ _).trans_lt (max_lt ((hw _ _).trans_lt (max_lt hs ht)) hu)
  rcases hax.lt_or_eq with hlt | heq
  · have hyeq : w y₀ = w (a₀ + y₀) := le_antisymm hyx (by
      rcases le_max_iff.mp (hw a₀ y₀) with h | h
      exacts [absurd h hlt.not_ge, h])
    have hu' : w (a₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hlt
    refine ⟨f, hf, by rw [← hyeq]; exact hy, ?_⟩
    rw [key, sub_self, mul_zero, add_zero]
    refine three _ _ _ (valuationLtOne_22 w hu hjaImpl) (valuationLtOne_22 w hvAux hjy) (valuationLtOne_22 w hρ ?_)
    rw [mul_comm]
    exact valuationLtOne_22 w (hdiff singleIdentity f hSingleEqDivisibility hf) hu'
  · refine ⟨singleIdentity, hSingleEqDivisibility, by rw [← heq]; exact ha, ?_⟩
    rw [key, sub_self, mul_zero, zero_add]
    refine three _ _ _ (valuationLtOne_22 w hu hjaImpl) (valuationLtOne_22 w hvAux hjy) (valuationLtOne_22 w hρ ?_)
    rcases hyx.lt_or_eq with hylt | hyeq
    · have hv' : w (y₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hylt
      rw [mul_comm]
      exact valuationLtOne_22 w (hdiff f singleIdentity hf hSingleEqDivisibility) hv'
    · have hfe : (q : ℝ) ^ (-(f : ℝ)) = (q : ℝ) ^ (-(singleIdentity : ℝ)) := by rw [← hy, ← ha, hyeq, heq]
      have h := congrArg (Real.logb q) hfe
      rw [Real.logb_rpow hq0Aux hq1Aux.ne', Real.logb_rpow hq0Aux hq1Aux.ne', neg_inj] at h
      have h' : f = singleIdentity := by exact_mod_cast h
      rw [h', sub_self, mul_zero, map_zero]
      exact one_pos
end IdealEqRangeBoundCond
end ArithVariantsCond_4
open ArithVariantsCond_4 in
/-- 分情形证明ArithVariantsCond_4。 -/
theorem posPowerSeries : ArithVariantsCond_4 := by
  intro hB hU hT hN hP h2 hJA L _ _ _ w q n ρ hq hnq hw hwq hρ ih g hg hd hsbAux hscAux x hx hx0
  have hq0Aux : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have htLeRk : ∀ s ∈ rangeCoeff_2 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 := fun s hs => (hsbAux s hs).1
  obtain ⟨a, ha, hy, hyx, hyb, hcz, hcvImpl⟩ := hP L w n g x hg hd htLeRk hx
  have charZeroSubEqZero := monicEqN hg hd
  have hA : a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 a) = (q : ℝ) ^ (-(e : ℝ)) ∧
      w (powerSeriesCoeff a - ρ * e) < 1 := fun ha0 =>
    ih _ charZeroSubEqZero.1 charZeroSubEqZero.2 (fun s hs => hsbAux s (sMemAdd_2 hs))
      (fun s hs => hscAux s (sMemAdd_2 hs)) a (ha.resolve_left ha0) ha0
  have hC : ∀ k ≤ n + 1, (hasseDeriv k g).eval a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = (q : ℝ) ^ (-(e : ℝ)) ∧
      w (powerSeriesCoeff ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k hk hc0
    rcases hk.lt_or_eq with hk | rfl
    · by_cases ha0 : a = 0
      · rw [ha0, hasseDerivEqCoeff] at hc0 ⊢
        obtain ⟨e, he1, he2Impl⟩ := hscAux _ (coeffMemAdd_4 g (by omega)) hc0
        refine ⟨e, by simpa using hq.ne_one, ?_, by simpa using he2Impl⟩
        rw [he1, ← Real.rpow_intCast]
        push_cast
        rfl
      · have hmcImpl := monicEqN_2 n k g
        exact ih _ hmcImpl.1 hmcImpl.2 (fun s hs => hsbAux s (sMemAdd (by omega) hs))
          (fun s hs => hscAux s (sMemAdd (by omega) hs)) _
              (hcvImpl ha0 k (by omega)) hc0
    · refine ⟨0, by simpa using hq.ne_one, ?_, ?_⟩ <;> simp [hasseDerivEqOne hg hd, powerSeriesCoeff]
  rcases hy with hy0 | hy1
  · rw [sub_eq_zero.mp hy0] at hx0 ⊢
    exact hA hx0
  set y := x - a with hydef
  have hXEqHydef : x = a + y := by rw [hydef]; ring
  obtain ⟨hsum, mat954⟩ := hT L g a y (by rw [← hXEqHydef]; exact hx) hy1 hcz
  rw [hd] at hsum mat954
  have htRank : ∀ (p : (PowerSeries L)[X]) (b : PowerSeries L),
      (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 b) =
          PowerSeries.coeff 0 (p.eval b) := by
    intro p b
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, eval_map,
      eval₂_at_apply]
  have hy₀ : PowerSeries.coeff 0 y = PowerSeries.coeff 0 x - PowerSeries.coeff 0 a := map_sub _ _ _
  obtain ⟨hG1Aux, differentiableAt33, hgx, hfarAux, hCoeffMemSubring⟩ := hN L w (g.map PowerSeries.constantCoeff)
      (PowerSeries.coeff 0 x)
    (PowerSeries.coeff 0 a) (by rw [htRank, hx, map_zero]) (fun h => hy1 (by rw [hy₀, h, sub_self]))
    (fun b hb => by rw [← hy₀]; exact hyb b hb)
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X) with hG
  have hRenameEq : G.natDegree ≤ n + 1 := by
    refine natDegree_comp_le.trans ?_
    have h1 : (g.map PowerSeries.constantCoeff).natDegree ≤ n + 1 := natDegree_map_le.trans hd.le
    have h2 : (C (PowerSeries.coeff 0 a) + C
        (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X).natDegree ≤ 1 := by
      compute_degree
    simpa using Nat.mul_le_mul h1 h2
  have hCoeffEqPowerSeries : ∀ k, G.coeff k = PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k := by
    intro k
    rw [hCoeffMemSubring k, hasseDeriv_map, htRank, hy₀]
  have hG' : (derivative G).eval 1 = ∑ i ∈ Finset.range (n + 1 + 1),
      (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i) := by
    rw [derivativeEqRange hRenameEq]
    simp_rw [hCoeffEqPowerSeries]
  have hSumMemRange_3 : ∑ i ∈ Finset.range (n + 1 + 1),
      (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0
          y ^ i) ≠ 0 := by
    rw [← hG', differentiableAt33]
    exact mul_ne_zero (fun h => hy1 (by rw [hy₀, h])) hgx
  have hPowerSeriesBound : ∀ k ≤ n + 1, w (PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) ≤
      w (∑ i ∈ Finset.range (n + 1 + 1),
        (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i)) := by
    intro k _
    have h := (hB L w G (n + 1) k hRenameEq hG1Aux hfarAux).2 hw
    rwa [factorialEqOne w hw hq hwq hnq, inv_one, one_mul, hCoeffEqPowerSeries, hG'] at h
  have hE : ∀ k, ∃ e : ℚ, k ≤ n + 1 → PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0 →
      ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = (q : ℝ) ^ (-(e : ℝ)) ∧
      w (powerSeriesCoeff ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k
    by_cases h : k ≤ n + 1 ∧ PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0
    · obtain ⟨e, he⟩ := hC k h.1 (fun h0 => h.2 (by rw [h0, map_zero]))
      exact ⟨e, fun _ _ => he⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose e he using hE
  have htop : PowerSeries.coeff 0 ((hasseDeriv (n + 1) g).eval a) = 1 := by
    simp [hasseDerivEqOne hg hd]
  obtain ⟨f, hf1, hf2⟩ := h2 L w q (n + 1)
      (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) e
    (PowerSeries.coeff 0 y) hq hnq hw hy1 (by rw [htop]; exact one_ne_zero) hsum
    (fun k hk hk0Aux => ⟨(he k hk hk0Aux).1, (he k hk hk0Aux).2.1⟩)
  have hPowerSeriesDistinct_5 : ∀ k ≤ n + 1, PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k ≠ 0 →
      ¬ q ∣ (e k).den ∧ w (PowerSeries.coeff 0
          ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) =
        (q : ℝ) ^ (-((e k + k * f : ℚ) : ℝ)) ∧
            w (powerSeriesCoeff ((hasseDeriv k g).eval a) - ρ * (e k : L)) < 1 := by
    intro k hk hz0Aux
    obtain ⟨h1, h2, h3⟩ := he k hk (left_ne_zero_of_mul hz0Aux)
    refine ⟨h1, ?_, h3⟩
    rw [map_mul, map_pow, h2, hf2, ← Real.rpow_natCast, ← Real.rpow_mul hq0Aux.le, ← Real.rpow_add hq0Aux]
    congr 1
    push_cast
    ring
  have hjy := hJA L w q (n + 1) ρ (powerSeriesCoeff y)
    (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)
    (fun k => powerSeriesCoeff ((hasseDeriv k g).eval a)) e f hq hw hwq hρ hf1 hsum hSumMemRange_3 hPowerSeriesBound hPowerSeriesDistinct_5 mat954
  by_cases ha0 : a = 0
  · rw [hXEqHydef, ha0, zero_add]
    exact ⟨f, hf1, hf2, hjy⟩
  obtain ⟨singleIdentity, hSingleEq_17, hAddEqBy_11, hSingleEq_19⟩ := hA ha0
  have hyx' : w (PowerSeries.coeff 0 y) ≤ w (PowerSeries.coeff 0 a + PowerSeries.coeff 0 y) := by
    rw [← map_add, ← hXEqHydef]; exact hyx
  obtain ⟨ex, h1, h2, h3⟩ := denEqPow w hw hq hwq hρ (a₁ := PowerSeries.coeff 1 a)
    (y₁ := PowerSeries.coeff 1 y) hSingleEq_17 hf1 hyx' hAddEqBy_11 hf2 hSingleEq_19 hjy
  refine ⟨ex, h1, by rw [hXEqHydef, map_add]; exact h2, ?_⟩
  rw [powerSeriesCoeff, hXEqHydef, map_add, map_add]
  exact h3
end Arithmetic.Variants.PrAxioms.SymbolBound
end
end
end

/- P.M33876 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.SymbolBound
namespace MatrixDetCond_10
/-- 化简后证明范数恒等式。 -/
private lemma equivEqNorm {s : ℕ} (σ : Equiv.Perm (Fin s)) (x : ℂ) :
    ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * x‖ = ‖x‖ := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
end MatrixDetCond_10
/-- 逐步推得MatrixDetCond_10。 -/
theorem htermEquiv : MatrixDetCond_10 := by
  intro s N K m hK hN
  have htermA : ∀ σ : Equiv.Perm (Fin s),
      ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, N (σ i) i‖ ≤ ∏ i, K * m i := by
    intro σ
    rw [MatrixDetCond_10.equivEqNorm, norm_prod]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hN (σ i) i)
  calc ‖N.det‖ = ‖∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, N (σ i) i‖ := by
        rw [Matrix.det_apply']
    _ ≤ ∑ σ : Equiv.Perm (Fin s), ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, N (σ i) i‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin s), ∏ i, K * m i := Finset.sum_le_sum fun σ _ => htermA σ
    _ = s.factorial * K ^ s * ∏ a', m a' := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
end Arithmetic.Variants.PrAxioms.SymbolBound
end
end
end
