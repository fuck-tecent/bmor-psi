import Mathlib
import Conjectures.Goldbach.AlreadRationalRadical.ModularDegreeReduction
import Conjectures.Goldbach.AlreadRationalRadical.EliminationParameterBounds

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

/-! 通过积分基和加权齐次化，把二元型的估计推广到任意次数的数域。 借助阿廷–哈塞指数的整性，在截断维特向量上处理加法与乘法的转换。 定义数域上的绝对对数高度和对数根基，并区分相对 abc 不等式中常数的不同依赖关系。 -/

section -- P.M19226
namespace APF.PPM.WCP.VarPderivCTheory
open Polynomial
section saturation
variable {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M]
/-- 用和定义 inrBd。 -/ def inrBd (W : Submodule A M) : Submodule A M :=
  { carrier := {x | ∃ a : A, a ≠ 0 ∧ a • x ∈ W}
    zero_mem' := ⟨1, one_ne_zero, by simp⟩
  , add_mem' := by
      rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
      refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
      have : (a * b) • (x + y) = b • a • x + a • b • y := by
        rw [smul_add, smul_smul, smul_smul, mul_comm b a]
      rw [this]
      exact W.add_mem (W.smul_mem _ hx) (W.smul_mem _ hy)
    smul_mem' := by
      rintro c x ⟨a, ha, hx⟩
      exact ⟨a, ha, by rw [smul_comm]; exact W.smul_mem _ hx⟩ }
/-- 化简后得到 W ≤ inrBd W。 -/ theorem iLeInrBound (W : Submodule A M) : W ≤ inrBd W := fun x hx => ⟨1, one_ne_zero, by simpa using hx⟩
/-- 改写后证明 x ∈ inrBd W。 -/ theorem xMemInrBound {W : Submodule A M} {a : A} {x : M} (ha : a ≠ 0) (h : a • x ∈ inrBd W) : x ∈ inrBd W := by
  obtain ⟨b, hb, hx⟩ := h
  exact ⟨b * a, mul_ne_zero hb ha, by rwa [mul_smul]⟩
/-- 构造满足子模条件的 m。 -/ theorem inrBoundMembership {n : ℕ} (v : ℕ → M) (h : ¬ LinearIndependent A fun i : Fin n => v i) :
    ∃ m < n, v m ∈ inrBd (Submodule.span A (Set.range fun i : Fin m => v i)) := by
  induction n with
  | zero => exact absurd linearIndependent_empty_type h
  | succ n ih =>
    by_cases hn : LinearIndependent A fun i : Fin n => v i
    · refine ⟨n, n.lt_succ_self, ?_⟩
      by_contra hvAux
      refine h ?_
      have hs : (fun i : Fin (n + 1) => v i) = Fin.snoc (fun i : Fin n => v i) (v n) := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      rw [hs]
      refine hn.finSnoc' _ _ fun c x hx hc => ?_
      by_contra hc0
      refine hvAux ⟨c, hc0, ?_⟩
      rw [eq_neg_of_add_eq_zero_left hc]
      exact Submodule.neg_mem _ hx
    · obtain ⟨m, hm, hvAux⟩ := ih hn
      exact ⟨m, hm.trans n.lt_succ_self, hvAux⟩
/-- 用归纳法证明子模的归属条件。 -/ theorem powMemInrBound (T : M →+ M) (hT : ∀ a : A, ∃ b : A, ∀ x, T (a • x) = a • T x + b • x) {x : M} {m : ℕ}
    (hm : T^[m] x ∈ inrBd (Submodule.span A (Set.range fun i : Fin m => T^[i] x))) (k : ℕ) : T^[k] x ∈ inrBd (Submodule.span A (Set.range fun i : Fin m => T^[i] x)) := by
  set W := Submodule.span A (Set.range fun i : Fin m => T^[i] x) with hW
  have hle : ∀ i ≤ m, T^[i] x ∈ inrBd W := fun i hi => by
    rcases hi.lt_or_eq with hi | rfl
    · exact iLeInrBound W (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · exact hm
  have hspanA : ∀ z ∈ W, T z ∈ inrBd W := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      have := hle (i + 1) i.2
      rwa [Function.iterate_succ_apply'] at this
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact (inrBd W).add_mem hy hz
    | smul a z hz' hz =>
      obtain ⟨b, hb⟩ := hT a
      rw [hb]
      exact (inrBd W).add_mem ((inrBd W).smul_mem _ hz) ((inrBd W).smul_mem _ (iLeInrBound W hz'))
  have hsatAux : ∀ z ∈ inrBd W, T z ∈ inrBd W := fun z hz => by
    obtain ⟨a, ha, hHouseEqBy⟩ := id hz
    obtain ⟨b, hb⟩ := hT a
    have h1 := hspanA _ hHouseEqBy
    rw [hb] at h1
    exact xMemInrBound ha ((Submodule.add_mem_iff_left _ ((inrBd W).smul_mem b hz)).1 h1)
  induction k with
  | zero => exact hle 0 m.zero_le
  | succ k ih => rw [Function.iterate_succ_apply']; exact hsatAux _ ih
/-- 逐步推得 n ≤ m。 -/ theorem nLeM {m n : ℕ} {v : Fin m → M} {w : Fin n → M} (hw : LinearIndependent A w)
    (h : ∀ i, w i ∈ inrBd (Submodule.span A (Set.range v))) : n ≤ m := by
  classical
  choose a ha haw using h
  have hli : LinearIndependent A fun i => a i • w i := by
    rw [Fintype.linearIndependent_iff] at hw ⊢
    intro g hg i
    have := hw (fun i => g i * a i) (by simpa [mul_smul] using hg) i
    exact (mul_eq_zero.1 this).resolve_right (ha i)
  have h1 := linearIndependent_le_span_aux' _ hli (Set.range v) (by rintro _ ⟨i, rfl⟩; exact haw i)
  have h2 := Fintype.card_range_le v
  simp only [Fintype.card_fin] at h1 h2
  exact h1.trans (by convert h2)
end saturation
section polynomial
variable {A : Type*} [CommRing A]
/-- 将 mul、const 等组织成一组数据。 -/ structure ConstSaturation (T : A[X] →+ A[X]) : Prop where
  mul : ∀ f g, T (f * g) = f * T g + g * T f
  const : ∀ a, ∃ b, T (C a) = C b
  var : ∃ c, T X = C c
variable {T : A[X] →+ A[X]}
/-- 选取 b 使 T (a • f) = a • T f + b • f。 -/ theorem ConstSaturation.smul (h : ConstSaturation T) (a : A) : ∃ b : A, ∀ f, T (a • f) = a • T f + b • f := by
  obtain ⟨b, hb⟩ := h.const a
  exact ⟨b, fun f => by rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, h.mul, hb, mul_comm f]⟩
/-- 用归纳法证明 (T (X ^ k)).natDegree ≤ k。 -/ theorem ConstSaturation.natDegreeLeK (h : ConstSaturation T) (k : ℕ) : (T (X ^ k)).natDegree ≤ k := by
  induction k with
  | zero =>
    obtain ⟨b, hb⟩ := h.const 1
    rw [pow_zero, ← C_1, hb, natDegree_C]
  | succ k ih =>
    obtain ⟨c, hc⟩ := h.var
    rw [pow_succ, h.mul, hc]
    refine natDegree_add_le_of_degree_le ?_ ?_
    · exact (natDegree_mul_C_le _ _).trans ((natDegree_X_pow_le k).trans k.le_succ)
    · refine natDegree_mul_le.trans ?_
      have := natDegree_X_le (R := A)
      omega
/-- 逐步推得 (T f).natDegree ≤ f.natDegree。 -/ theorem ConstSaturation.minpolyBd (h : ConstSaturation T) (f : A[X]) : (T f).natDegree ≤ f.natDegree := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' : k ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  obtain ⟨b, hb⟩ := h.smul (f.coeff k)
  rw [← smul_eq_C_mul, hb]
  refine natDegree_add_le_of_degree_le ?_ ?_
  · exact (natDegree_smul_le _ _).trans ((h.natDegreeLeK k).trans hk')
  · exact (natDegree_smul_le _ _).trans ((natDegree_X_pow_le k).trans hk')
/-- 用归纳法证明 (T^[i] f).natDegree ≤ f.natDegree。 -/
theorem ConstSaturation.natDegreeBound_6 (h : ConstSaturation T) (f : A[X]) (i : ℕ) : (T^[i] f).natDegree ≤ f.natDegree := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact (h.minpolyBd _).trans ih
/-- 求出 ∑ i, g i • v i 的等价表达式。 -/ theorem sumEqMonom {d : ℕ} {v : Fin (d + 1) → A[X]} (hvAux : ∀ i, (v i).natDegree ≤ d) (g : Fin (d + 1) → A) :
    ∑ i, g i • v i = ∑ k : Fin (d + 1), monomial k (Matrix.vecMul g (Matrix.of fun i k : Fin (d + 1) => (v i).coeff k) k) := by
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [(v i).as_sum_range' (d + 1) (Nat.lt_succ_of_le (hvAux i)), Finset.sum_range, Finset.smul_sum]
  simp [smul_monomial]
/-- 改写后证明左端表达式等于 ∑ i, g i • v i。 -/ theorem matrixEqSum_11 {d : ℕ} {v : Fin (d + 1) → A[X]} (hvAux : ∀ i, (v i).natDegree ≤ d) :
    ∃ g : Fin (d + 1) → A, C (Matrix.of fun i k : Fin (d + 1) => (v i).coeff k).det = ∑ i, g i • v i := by
  set M : Matrix (Fin (d + 1)) (Fin (d + 1)) A := Matrix.of fun i k : Fin (d + 1) => (v i).coeff k with hM
  refine ⟨M.adjugate 0, ?_⟩
  rw [sumEqMonom hvAux, ← hM]
  have h (k : Fin (d + 1)) : Matrix.vecMul (M.adjugate 0) M k = if 0 = k then M.det else 0 := by
    have := congrFun (congrFun (Matrix.adjugate_mul M) 0) k
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    exact this
  simp only [h]
  rw [Fin.sum_univ_succ]
  simp [(Fin.succ_ne_zero _).symm]
variable [IsDomain A] {p : ℕ} [Fact p.Prime] [CharP A p]
/-- 用归纳法证明多项式次数的等式。 -/ theorem linearIndependentGtDerivative {f : A[X]} (hf : f ≠ 0) (hp : f.natDegree < p) :
    LinearIndependent A fun i : Fin (f.natDegree + 1) => derivative^[i] f := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  induction i using Fin.strong_induction_on with
  | _ i ih =>
  have hi : (i : ℕ) ≤ f.natDegree := Nat.lt_succ_iff.1 i.2
  have h := congrArg (fun q : A[X] => q.coeff (f.natDegree - i)) hg
  simp only [finsetSum_coeff, Polynomial.coeff_smul, coeff_zero, coeff_iterate_derivative] at h
  rw [Finset.sum_eq_single i] at h
  · rw [Nat.sub_add_cancel hi, smul_eq_mul, nsmul_eq_mul, mul_eq_zero, mul_eq_zero] at h
    rcases h with h | h | h
    · exact h
    · rw [CharP.cast_eq_zero_iff A p] at h
      have hd := h.trans (Dvd.intro_left _ (Nat.factorial_mul_descFactorial hi))
      exact absurd (((Fact.out : p.Prime).dvd_factorial).1 hd) (not_le.2 hp)
    · exact absurd h (mt leadingCoeff_eq_zero.1 hf)
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · rw [ih j hj, zero_smul]
    · have hj' : (i : ℕ) < j := hj
      rw [coeff_eq_zero_of_natDegree_lt (by omega), smul_zero, smul_zero]
  · simp
/-- 用反证法证明多项式次数的等式。 -/ theorem ConstSaturation.linearIndependentGtPow (h : ConstSaturation T) (hT : ∀ f, T^[p] f = derivative f) {f : A[X]} (hf : f ≠ 0)
    (hp : f.natDegree < p) : LinearIndependent A fun i : Fin (f.natDegree + 1) => T^[i] f := by
  by_contra hDepPos_3
  obtain ⟨m, hm, hvAux⟩ := inrBoundMembership (fun i => T^[i] f) hDepPos_3
  have hd : (T^[p] : A[X] → A[X]) = derivative := funext hT
  refine absurd (nLeM (v := fun i : Fin m => T^[i] f) (linearIndependentGtDerivative hf hp) fun i => ?_)
    (not_le.2 hm)
  rw [← hd, ← Function.iterate_mul]
  exact powMemInrBound T h.smul hvAux _
/-- 逐点验证矩阵的不等关系。 -/ theorem ConstSaturation.matNeZero4 (h : ConstSaturation T) (hT : ∀ f, T^[p] f = derivative f) {f : A[X]} (hf : f ≠ 0)
    (hp : f.natDegree < p) : (Matrix.of fun i k : Fin (f.natDegree + 1) => (T^[i] f).coeff k).det ≠ 0 := by
  intro h0
  obtain ⟨g, hg, hGLeM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hg (funext (Fintype.linearIndependent_iff.1 (h.linearIndependentGtPow hT hf hp) g ?_))
  rw [sumEqMonom fun i => h.natDegreeBound_6 f i, hGLeM]
  simp
end polynomial
end APF.PPM.WCP.VarPderivCTheory
end

section -- P.M07174
open UniqueFactorizationMonoid
namespace APF
/-- 要求存在满足乘方条件的 K。 -/ def RationalAbcWithUnspecifiedConstant : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b → (c : ℝ) ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε)
end APF
end

section -- P.M71087
namespace AbcStatement
open NumberField Height IsDedekindDomain Real Module
/-- 自然数形式的 abc 猜想允许常数 K 随正实数 ε 变化。 -/ def QualitativeNaturalAbc : Prop := ∀ ε > 0, ∃ K, NaturalInequalityAt ε K
/-- 取 ε 为 1/(n+1)，要求自然数形式中的常数可由 n 算出。 -/ def ComputableNaturalAbc : Prop := ∃ K : ℕ → ℕ, Computable K ∧ ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (K n)
variable {F : Type} [Field F] [NumberField F]
/-- 把所有位处的对数高度之和除以域次数，得到绝对对数高度。 -/ noncomputable def ht (x : F) : ℝ := logHeight₁ x / finrank ℚ F
/-- 当 x 或 x−1 在某素位的赋值不为一时，计入该素理想的对数范数，最后除以域次数。 -/ noncomputable def logarithmicRadical (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1), log (Ideal.absNorm v.asIdeal)) / finrank ℚ F
/-- 固定次数 d 和系数 1+ε，允许误差随绝对判别式的对数线性增长。 -/ def RelativeAt (d : ℕ) (ε A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ (1 + ε) * logarithmicRadical x + A * (1 + log |(discr F : ℝ)|)
/-- 固定 ε，每个次数 d 选一个常数 A，统一控制该次数的所有数域。 -/ def RelativeInequalityAllDegreesAt (ε : ℝ) : Prop := ∀ d, ∃ A, RelativeAt d ε A
/-- 要求每个正实数 ε 都给出逐次数的相对 abc 不等式。 -/ def Uniform : Prop := ∀ ε > 0, RelativeInequalityAllDegreesAt ε
/-- 令 ε 为 1/(n+1)，要求误差系数可由次数 d 和参数 n 共同算出。 -/ def ComputableRelativeAbc : Prop := ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ d n : ℕ, RelativeAt d (1 / (n + 1)) (A d n)
/-- 选定一个与次数无关的 ε，要求误差系数可由次数 d 算出。 -/ def ComputableRelativeAbcFixedExponent : Prop := ∃ (ε : ℝ) (A : ℕ → ℕ), Computable A ∧ ∀ d, RelativeAt d ε (A d)
end AbcStatement
end

section -- P.M26075
namespace AbcStatement
/-- 规定乘方所需满足的全称条件。 -/ def NaturalAbcWithCoarseTower : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 10 (2 ^ 15 * (n + 2)) : ℕ)
/-- 规定乘方所需满足的全称条件。 -/ def RelativeAbcWithCoarseTower : Prop := ∀ d n : ℕ, RelativeAt d (1 / (n + 1)) (tower 9 (2 ^ (d + 14) * (n + 2)) : ℕ)
end AbcStatement
end

section -- P.M57941
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField IsDedekindDomain Module
/-- 以域次数除绝对判别式的对数，得到根判别式的对数。 -/ def logRootDiscr (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F
/-- 用同一个参数控制对数次数项的指数和总系数。 -/ def sizeMvPoly (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  B * ((1 + Real.log (finrank ℚ F)) ^ B + logRootDiscr F)
/-- 要求同一个常数函数对每个域次数都给出相对不等式。 -/ def HeightBound (ε : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 → AbcStatement.ht x ≤ (1 + ε) * AbcStatement.logarithmicRadical x + sizeMvPoly B F
/-- 在二元型取值的整赋值低于坐标阈值的素位求对数范数和，再按域次数归一化。 -/ def ArithAllDegreesFormCond_87 (B : ℕ → ℕ) : Prop := ∀ n : ℕ, HeightBound (1 / (n + 1)) (B n)
/-- 规定商所需满足的全称条件。 -/ def AbcStatementRelativeInequalityAt_4 (A : ℕ → ℕ) : Prop := ∀ n d : ℕ, AbcStatement.RelativeAt d (1 / (n + 1)) (A n)
/-- 要求存在 A 使 AbcStatement.RelativeAt d ε A。 -/ def AllDegrees : Prop := ∀ ε > 0, ∃ A : ℝ, ∀ d : ℕ, AbcStatement.RelativeAt d ε A
/-- 要求 ℕ, Computable A 等条件。 -/ def ComputableCond_135 : Prop := ∃ A : ℕ → ℕ, Computable A ∧ AbcStatementRelativeInequalityAt_4 A
/-- 用绝对范数定义 heightOneSpectrumIntVal_2。 -/ def heightOneSpectrumIntVal_2 {F : Type} [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : v.intValuation (MvPolynomial.eval ![a, b] G) < max (v.intValuation a) (v.intValuation b) ^ q), Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F
/-- 要求以 heightOneSpectrumIntVal_2 q G a b 为上界。 -/ def NumFieldMvPolyCond_15 (q : ℕ) (δ : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ), G.IsHomogeneous q → Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) G) → 0 ≤ H →
    (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → ∀ a b : 𝓞 F, b ≠ 0 → MvPolynomial.eval ![a, b] G ≠ 0 → B * H + sizeMvPoly B F ≤ AbcStatement.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * AbcStatement.ht ((a : F) / b) ≤ heightOneSpectrumIntVal_2 q G a b
/-- 规定商所需满足的全称条件。 -/ def ArithAllDegreesFormCond_94 (B : ℕ → ℕ → ℕ) : Prop := ∀ q n : ℕ, 3 ≤ q → NumFieldMvPolyCond_15 q (1 / (n + 1)) (B q n)
/-- 要求满足 HeightBound (1 / (n + 1)) B。 -/
def ArithAllDegreesFormCond_92 : Prop := ∀ n B : ℕ, NumFieldMvPolyCond_15 3 (1 / ((n + 1 : ℕ) + 1)) B → HeightBound (1 / (n + 1)) B
/-- 限制 sizeMvPoly B F 的上界。 -/ def NumFieldFactorialCond_2 : Prop := ∀ (B : ℕ) (F : Type) [Field F] [NumberField F],
  sizeMvPoly B F ≤ (9 * B * B.factorial : ℕ) * (1 + Real.log |(discr F : ℝ)|)
/-- 要求 0 ≤ logRootDiscr F 等条件。 -/ def NumFieldLogCond : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ logRootDiscr F ∧
  (∀ B B' : ℕ, B ≤ B' → sizeMvPoly B F ≤ sizeMvPoly B' F) ∧ (∀ B : ℕ, (B : ℝ) ≤ sizeMvPoly B F) ∧
  (∀ B c : ℕ, c ≤ B → B * ((1 + Real.log (finrank ℚ F)) ^ c + logRootDiscr F) ≤ sizeMvPoly B F) ∧ ∀ B c : ℕ, c * sizeMvPoly B F ≤ sizeMvPoly (c * B) F
/-- 用线性估计证明积的等式。 -/ theorem factorialGt_7 (h : NumFieldFactorialCond_2) {B : ℕ → ℕ} (hB : ArithAllDegreesFormCond_87 B) :
    AbcStatementRelativeInequalityAt_4 fun n => 9 * B n * (B n).factorial := by
  intro n d F _ _ _ x h0 h1
  have h2 := hB n F x h0 h1
  have h3 := h (B n) F
  linarith
end Arithmetic.AllDegreesForm
end
end

section -- P.M83699
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
open scoped nonZeroDivisors InnerProductSpace
/-- 要求存在 m 使 ⟪y, x⟫_ℝ = m。 -/ def ArithAllDegreesFormCond_5 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : Submodule ℤ E) (y : E) : Prop :=
  ∀ x ∈ L, ∃ m : ℤ, ⟪y, x⟫_ℝ = m
/-- 要求存在 x 使 x ≠ 0。 -/ def NormedAddCommGroupInnerProduct_8 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), 0 < d → LinearIndependent ℝ b →
    ∃ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 ∧ ‖x‖ ^ d ≤ √d ^ d * ∏ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖
/-- 限制 ‖InnerProductSpace.gramSchmidt ℝ b i‖ 的上界。 -/ def SubmodSpanCond_26 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ} (b : Fin d → E) : Prop :=
  ∀ i, ∀ x ∈ Submodule.span ℤ (Set.range b), x ∉ Submodule.span ℝ (b '' Set.Iio i) →
    ∀ y ∈ Submodule.span ℝ (b '' Set.Iio i), ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ ‖x - y‖
/-- 要求 E, LinearIndependent ℝ b' 等条件。 -/ def NormedAddCommGroupInnerProduct_11 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), LinearIndependent ℝ b →
    ∃ b' : Fin d → E, LinearIndependent ℝ b' ∧ Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b) ∧ SubmodSpanCond_26 b'
/-- 限制 ‖InnerProductSpace.gramSchmidt ℝ b i‖ 的上界。 -/ def NormedAddCommGroupInnerProduct_12 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E) (ρ : ℝ), LinearIndependent ℝ b →
    SubmodSpanCond_26 b → (∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 → ArithAllDegreesFormCond_5 (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖) →
    ∀ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ d * ρ
/-- 限制 ‖InnerProductSpace.gramSchmidt ℝ b i‖ 的上界。 -/ def NormedAddCommGroupInnerProduct_10 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), LinearIndependent ℝ b →
    SubmodSpanCond_26 b → ∀ i j, i ≤ j → ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ Real.exp (Real.log d * (1 + Real.log d / 2)) * ‖InnerProductSpace.gramSchmidt ℝ b j‖
/-- 要求存在满足范数条件的 x。 -/ def NormedAddCommGroupInnerProduct_17 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), LinearIndependent ℝ b →
    ∀ y ∈ Submodule.span ℝ (Set.range b), ∃ x ∈ Submodule.span ℤ (Set.range b), ‖y - x‖ ^ 2 ≤ (∑ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ^ 2) / 4
/-- 要求 (∀ i, N i i = 1) 等条件。 -/ def ArithAllDegreesFormCond_18 {R : Type} [Zero R] [One R] {d : ℕ} (N : Matrix (Fin d) (Fin d) R) : Prop :=
  (∀ i, N i i = 1) ∧ ∀ i j, i < j → N i j = 0
/-- 要求存在 U 使 ArithAllDegreesFormCond_18 U。 -/ def MatrixCastCond_3 : Prop :=
  ∀ (d : ℕ) (N : Matrix (Fin d) (Fin d) ℝ), ArithAllDegreesFormCond_18 N → ∃ U : Matrix (Fin d) (Fin d) ℤ, ArithAllDegreesFormCond_18 U ∧
    ∀ i j, |(U.map (Int.cast : ℤ → ℝ) * N) i j| ≤ (d : ℝ) ^ Nat.clog 2 d ∧
      |(U.map (Int.cast : ℤ → ℝ) * N)⁻¹ i j| ≤ (d : ℝ) ^ Nat.clog 2 d
section Field
variable (F : Type) [Field F] [NumberField F]
/-- 用维数定义 finrankExp。 -/ def finrankExp : ℝ := 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F)
/-- 用维数定义 expLog。 -/ def expLog : ℝ := Real.exp (4 * (1 + Real.log (finrank ℚ F)) ^ 2)
/-- 将 normLeHeight、hReprLeExpLog组织成一组数据。 -/ structure BasisFinrankHouseGramSchmidtData (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) : Prop where
  normLeHeight : ∀ j, house ((ω j : 𝓞 F) : F) ≤ expLog F * Real.exp (logRootDiscr F)
  hReprLeExpLog : ∀ (a : 𝓞 F) i, |(ω.repr a i : ℝ)| ≤ expLog F * house (a : F)
end Field
/-- 要求存在满足维数条件的 u。 -/ def NumFieldFractionalIdealCond_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ), I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult → ∀ x : mixedEmbedding.mixedSpace F, ∃ u ∈ I,
      ∀ w, mixedEmbedding.normAtPlace w (x - mixedEmbedding F u) ≤ finrankExp F * N w
/-- 要求存在 u 使 finrankExp F * N w ≤ w u。 -/ def NumFieldFractionalIdealCond : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ), I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult → ∃ u ∈ I, ∀ w : InfinitePlace F, finrankExp F * N w ≤ w u ∧ w u ≤ 3 * finrankExp F * N w
/-- 要求存在满足维数条件的 c。 -/ def NumFieldInfinitePlaceCond : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 → ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ finrankExp F * w (u : F)
/-- 要求存在 ω 使 BasisFinrankHouseGramSchmidtData F ω。 -/ def NumFieldCond_13 : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ ω, BasisFinrankHouseGramSchmidtData F ω
/-- 根据条件分段定义 phaseAux。 -/ def phaseAux {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (I J : Finset (Fin r)) : R :=
  if I ⊆ J then ∏ i ∈ J \ I, s i else 0
/-- 用基数定义 CardCarrier_2。 -/ abbrev CardCarrier_2 (n r : ℕ) : Type := {I : Finset (Fin r) // 1 ≤ I.card ∧ I.card < n}
/-- 将 r、r_le 等组织成一组数据。 -/ structure ComputableMatrixCond_4 (F : Type) [Field F] [NumberField F] (n K : ℕ) (H : ℝ) where
  r : ℕ
  r_le : (r : ℝ) ≤ 20 * n ^ 2 * (1 + Real.log (finrank ℚ F))
  s : Fin r → 𝓞 F
  normLeHeight : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp H
  off : ∀ i (w : InfinitePlace F), 2 * (K : ℝ) + 4 ≤ w (s i)
  rel : CardCarrier_2 n r → Finset (Fin r) → ℤ
  relLeLab : ∀ A J, |(rel A J : ℝ)| ≤ Real.exp H
  relEqZero_3 : ∀ A, ∑ J, (rel A J : 𝓞 F) * phaseAux s ∅ J = 0
  matrixNeZero_11 : (Matrix.of fun I A : CardCarrier_2 n r => ∑ J, (rel A J : 𝓞 F) * phaseAux s I.1 J).det ≠ 0
  hCEq : ∀ (Λ : Type) [Fintype Λ] (z : Λ → 𝓞 F), ∃ (m : 𝓞 F) (c : Λ → Finset (Fin r) → ℤ), m ≠ 0 ∧ house (m : F) ≤ Real.exp ((Fintype.card Λ + 1) * H) ∧
    ∀ l, m * z l = ∑ J, (c l J : 𝓞 F) * phaseAux s ∅ J ∧ (z l = 0 → c l = 0) ∧ ∀ J, |(c l J : ℝ)| ≤ Real.exp ((Fintype.card Λ + 1) * H) * max 1 (house ((z l : 𝓞 F) : F))
/-- 用维数定义 logFinrank_11。 -/ def logFinrank_11 (F : Type) [Field F] [NumberField F] (n K : ℕ) : ℝ :=
  400 * n ^ 4 * (1 + Real.log (finrank ℚ F)) ^ 3 * (1 + logRootDiscr F + Real.log (K + 1))
/-- 用存在条件刻画与基数有关的性质。 -/ def PairwiseSymmDiffCond : Prop := ∀ n r d : ℕ, d * (r + 1) ^ (2 * n - 2) ≤ 2 ^ r →
  ∃ v : Fin d → Finset (Fin r), Pairwise fun a b => 2 * n - 1 ≤ (symmDiff (v a) (v b)).card
/-- 规定基数所需满足的全称条件。 -/ def PairwiseSymmDiffCond_2 : Prop := ∀ (n r d : ℕ) (v : Fin d → Finset (Fin r)),
  (Pairwise fun a b => 2 * n - 1 ≤ (symmDiff (v a) (v b)).card) → LinearIndependent ℂ fun (x : Fin d × {I : Finset (Fin r) // I.card < n}) (J : Finset (Fin r)) =>
    phaseAux (fun i => if i ∈ v x.1 then (1 : ℂ) else 0) x.2.1 J
/-- 要求左端表达式等于 y I。 -/ def CardPhaseCond {F : Type} [Field F] [NumberField F] (n : ℕ) {r : ℕ} (s : Fin r → 𝓞 F) : Prop :=
  ∀ y : {I : Finset (Fin r) // I.card < n} → F, ∃ c : Finset (Fin r) → ℚ, ∀ I, ∑ J, (c J : F) * ((phaseAux s I.1 J : 𝓞 F) : F) = y I
/-- 要求 𝓞 F, CardPhaseCond n s 等条件。 -/ def NumFieldBasisCond_16 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n r : ℕ) (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)),
    finrank ℚ F * (r + 1) ^ (2 * n - 2) ≤ 2 ^ r → ∃ s : Fin r → 𝓞 F, CardPhaseCond n s ∧ ∀ i j, |ω.repr (s i) j| ≤ (finrank ℚ F * (r + 1) ^ n : ℕ)
/-- 规定和所需满足的全称条件。 -/ def NumFieldCond_61 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n r : ℕ) (s : Fin r → 𝓞 F) (c : ℤ), CardPhaseCond n s → CardPhaseCond n fun i => s i + (c : 𝓞 F)
/-- 规定矩阵所需满足的全称条件。 -/ def NumFieldLogFinrankCond_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n K : ℕ), 0 < n → Nonempty (ComputableMatrixCond_4 F n K (logFinrank_11 F n K))
end Arithmetic.AllDegreesForm
end
end

section -- P.M28987
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial Module IsDedekindDomain
/-- 要求存在满足多元多项式条件的 P。 -/ def RedBaseCond {R : Type} [CommRing R] (m : ℕ) (z : R) : Prop :=
  ∀ (r : ℕ) (s : Fin r → R), Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P) → ∃ P : MvPolynomial (Fin r) ℤ, ∀ μ : Fin r →₀ ℕ, μ.degree < m →
      (aeval (fun i => (C (s i) + X i : MvPolynomial (Fin r) R)) P).coeff μ = (C z : MvPolynomial (Fin r) R).coeff μ
/-- 用维数定义 logFinrank_4。 -/ def logFinrank_4 (m : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  40 * m ^ 3 * ((1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscr F)
/-- 用积定义 idealAux_15。 -/ def idealAux_15 (F : Type) [Field F] [NumberField F] : Ideal (𝓞 F) :=
  differentIdeal ℤ (𝓞 F) * (differentIdeal ℤ (𝓞 F)).radical
/-- 要求 (∀ c : ℤ, RedBaseCond m (c : R)) 等条件。 -/ def ArithAllDegreesFormCond_7 : Prop := ∀ (R : Type) [CommRing R] (m : ℕ), (∀ c : ℤ, RedBaseCond m (c : R)) ∧
  (∀ x y : R, RedBaseCond m x → RedBaseCond m y → RedBaseCond m (x + y) ∧ RedBaseCond m (x - y) ∧ RedBaseCond m (x * y)) ∧
  ∀ (m' : ℕ) (x : R), m' ≤ m → RedBaseCond m x → RedBaseCond m' x
/-- 规定 δ • KaehlerDifferential.D ℤ (𝓞 F) x 的等价表达式。 -/
def NumFieldDifferentIdealCond_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ x : 𝓞 F), δ ∈ differentIdeal ℤ (𝓞 F) → δ • KaehlerDifferential.D ℤ (𝓞 F) x = 0
/-- 要求满足 RedBaseCond m (δ ^ m ^ 3 * x)。 -/
def NumFieldDifferentIdealCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (δ x : 𝓞 F), δ ∈ differentIdeal ℤ (𝓞 F) → RedBaseCond m (δ ^ m ^ 3 * x)
/-- 要求满足 RedBaseCond 2 x。 -/ def KaehlerDifferentialCond : Prop := ∀ (R : Type) [CommRing R] (x : R), KaehlerDifferential.D ℤ R x = 0 → RedBaseCond 2 x
/-- 要求 KaehlerDifferential.D ℤ (𝓞 F) x = 0。 -/ def NumFieldHeightOneSpectrum_11 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F),
  (∀ (v : HeightOneSpectrum (𝓞 F)) (e : ℕ), v.asIdeal ^ e ∣ idealAux_15 F → ¬ v.asIdeal ^ (e + 1) ∣ idealAux_15 F →
    ∃ (y : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ (e - 1) ∧ 0 < N ∧ x - y ^ N ∈ v.asIdeal ^ e) → KaehlerDifferential.D ℤ (𝓞 F) x = 0
end Arithmetic.AllDegreesForm
end
end

section -- P.M23327
namespace Arithmetic.AllDegreesForm
open MeasureTheory
open Submodule
/-- 选取 x 使 x ≠ 0。 -/ theorem xNeMatrix (d : ℕ) (hd : 0 < d) (v : Fin d → Fin d → ℝ) (hvAux : LinearIndependent ℝ v) :
    ∃ x ∈ span ℤ (Set.range v), x ≠ 0 ∧ ∀ i, |x i| ^ d ≤ |(Matrix.of v).det| := by
  classical
  have : NeZero d := ⟨hd.ne'⟩
  set b : Module.Basis (Fin d) ℝ (Fin d → ℝ) := basisOfLinearIndependentOfCardEqFinrank hvAux (by simp)
  have hb : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank hvAux _
  set D : ℝ := |(Matrix.of v).det| with hD
  set c : ℝ := D ^ (1 / (d : ℝ)) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg (abs_nonneg _) _
  have hcd : c ^ d = D := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one]
  have : Countable (span ℤ (Set.range b)).toAddSubgroup := inferInstanceAs (Countable (span ℤ (Set.range b)))
  have impIndicator := ZSpan.isAddFundamentalDomain' b (volume : MeasureTheory.Measure (Fin d → ℝ))
  have hvol : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin d → ℝ) ≤ volume (Metric.closedBall (0 : Fin d → ℝ) c) := by
    rw [ZSpan.volume_fundamentalDomain, Real.volume_pi_closedBall _ hc0, Module.finrank_fin_fun,
      Fintype.card_fin, hb, ← hD, mul_pow, hcd, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, mul_comm]
  obtain ⟨x, hx0, hxs⟩ := MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    impIndicator (fun y hy => by simpa using hy) (convex_closedBall _ _) (isCompact_closedBall _ _) hvol
  refine ⟨x, ?_, ?_, fun i => ?_⟩
  · rw [← hb]
    exact x.2
  · exact fun h => hx0 (Subtype.ext h)
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hc0] at hxs
    rw [← hcd]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hxs i) d
end Arithmetic.AllDegreesForm
end

section -- P.M54985
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- 求出 ⟪gramSchmidt ℝ b i, b i⟫_ℝ 的等价表达式。 -/ private lemma gramSchmidtEq_3 {d : ℕ} (b : Fin d → E) (i : Fin d) :
    ⟪gramSchmidt ℝ b i, b i⟫_ℝ = ‖gramSchmidt ℝ b i‖ ^ 2 := by
  conv_lhs => rw [gramSchmidt_def'' ℝ b i]
  rw [inner_add_right, inner_sum, real_inner_self_eq_norm_sq, add_eq_left]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [real_inner_smul_right, gramSchmidt_orthogonal ℝ b (Finset.mem_Iio.mp hk).ne', mul_zero]
/-- 求出 ⟪gramSchmidtNormed ℝ b i, b i⟫_ℝ 的等价表达式。 -/ private lemma gramSchmidtNormedEqGramSchmidt {d : ℕ} (b : Fin d → E) (i : Fin d) :
    ⟪gramSchmidtNormed ℝ b i, b i⟫_ℝ = ‖gramSchmidt ℝ b i‖ := by
  rw [gramSchmidtNormed, real_inner_smul_left, gramSchmidtEq_3]
  rcases eq_or_ne ‖gramSchmidt ℝ b i‖ 0 with h | h
  · simp [h]
  · simp only [RCLike.ofReal_real_eq_id, id]
    field_simp
/-- 改写后证明左端表达式等于 ∏ i, ‖gramSchmidt ℝ b i‖。 -/ theorem matrixGramSchmidtNormed {d : ℕ} (b : Fin d → E) :
    |(Matrix.of fun j i => ⟪gramSchmidtNormed ℝ b i, b j⟫_ℝ).det| = ∏ i, ‖gramSchmidt ℝ b i‖ := by
  have hlowAux : (Matrix.of fun j i => ⟪gramSchmidtNormed ℝ b i, b j⟫_ℝ).IsLowerTriangular := by
    intro j i hji
    have hlt : j < i := hji
    simp only [Matrix.of_apply, gramSchmidtNormed, real_inner_smul_left, gramSchmidt_inv_triangular ℝ b hlt, mul_zero]
  rw [Matrix.det_of_isLowerTriangular _ hlowAux]
  simp only [Matrix.of_apply, gramSchmidtNormedEqGramSchmidt]
  exact abs_of_nonneg (Finset.prod_nonneg fun i _ => norm_nonneg _)
end Arithmetic.AllDegreesForm
end

section -- P.M24986
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- 用归纳法证明 ⟪x, v⟫_ℝ = 0。 -/ private lemma valueEqZero_685 {s : Set E} {v x : E} (hx : x ∈ span ℝ s)
    (h : ∀ y ∈ s, ⟪y, v⟫_ℝ = 0) : ⟪x, v⟫_ℝ = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
  | smul a y _ hy => rw [real_inner_smul_left, hy, mul_zero]
/-- 改写后证明左端元素属于 span ℝ (f '' Set.Iio n)。 -/ private lemma gramSchmidtMemSpan {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    [WellFoundedLT ι] (f : ι → E) (n : ι) : f n - gramSchmidt ℝ f n ∈ span ℝ (f '' Set.Iio n) := by
  rw [← span_gramSchmidt_Iio ℝ f n]
  nth_rw 1 [gramSchmidt_def'' ℝ f n]
  rw [add_sub_cancel_left]
  exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
    (subset_span (Set.mem_image_of_mem _ (Finset.mem_Iio.1 hk)))
/-- 改写后证明 gramSchmidt ℝ f n = v。 -/ private lemma gramSchmidtEqV {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    [WellFoundedLT ι] (f : ι → E) (n : ι) (v : E) (h₁ : f n - v ∈ span ℝ (f '' Set.Iio n))
    (h₂ : ∀ x ∈ f '' Set.Iio n, ⟪x, v⟫_ℝ = 0) : gramSchmidt ℝ f n = v := by
  have hg : ∀ x ∈ f '' Set.Iio n, ⟪x, gramSchmidt ℝ f n⟫_ℝ = 0 := by
    rintro _ ⟨k, hk, rfl⟩
    rw [real_inner_comm]
    exact gramSchmidt_inv_triangular ℝ f hk
  have hd : gramSchmidt ℝ f n - v ∈ span ℝ (f '' Set.Iio n) := by
    convert sub_mem h₁ (gramSchmidtMemSpan f n) using 1
    abel
  have h0 : ⟪gramSchmidt ℝ f n - v, gramSchmidt ℝ f n - v⟫_ℝ = 0 := by
    rw [inner_sub_right, valueEqZero_685 hd hg, valueEqZero_685 hd h₂, sub_zero]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)
/-- 求出 gramSchmidt ℝ b i.succ 的等价表达式。 -/ theorem gramSchmidtEq {d : ℕ} (b : Fin (d + 1) → E) (i : Fin d) :
    gramSchmidt ℝ b i.succ = gramSchmidt ℝ (fun j : Fin d => b j.succ - (⟪b 0, b j.succ⟫_ℝ / ‖b 0‖ ^ 2) • b 0) i := by
  set c : Fin d → E := fun j => b j.succ - (⟪b 0, b j.succ⟫_ℝ / ‖b 0‖ ^ 2) • b 0 with hc
  have hc0 : ∀ j, ⟪b 0, c j⟫_ℝ = 0 := by
    intro j
    by_cases h : b 0 = 0
    · simp [hc, h]
    · have hn : ‖b 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h)
      simp only [hc, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      rw [div_mul_cancel₀ _ hn, sub_self]
  have hb : ∀ k : Fin d, b k.succ = c k + (⟪b 0, b k.succ⟫_ℝ / ‖b 0‖ ^ 2) • b 0 := by
    intro k
    simp [hc]
  have h0 : b 0 ∈ span ℝ (b '' Set.Iio i.succ) := subset_span ⟨0, Fin.succ_pos i, rfl⟩
  have hg0 : ⟪b 0, gramSchmidt ℝ c i⟫_ℝ = 0 := by
    rw [real_inner_comm]
    refine valueEqZero_685 (gramSchmidt_mem_span ℝ c le_rfl) ?_
    rintro _ ⟨j, -, rfl⟩
    rw [real_inner_comm]
    exact hc0 j
  apply gramSchmidtEqV
  · have hK : span ℝ (c '' Set.Iio i) ≤ span ℝ (b '' Set.Iio i.succ) := by
      rw [span_le]
      rintro _ ⟨k, hk, rfl⟩
      exact sub_mem (subset_span ⟨k.succ, Fin.succ_lt_succ_iff.2 hk, rfl⟩) (smul_mem _ _ h0)
    have h2 : b i.succ - c i ∈ span ℝ (b '' Set.Iio i.succ) := by
      rw [hb i, add_sub_cancel_left]
      exact smul_mem _ _ h0
    convert add_mem h2 (hK (gramSchmidtMemSpan c i)) using 1
    abel
  · rintro _ ⟨k, hk, rfl⟩
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
    · exact hg0
    · rw [hb k, inner_add_left, real_inner_smul_left, hg0, mul_zero, add_zero, real_inner_comm]
      exact gramSchmidt_inv_triangular ℝ c (Fin.succ_lt_succ_iff.1 hk)
end Arithmetic.AllDegreesForm
end

section -- P.M11927
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule
/-- 求出 ‖x‖ ^ 2 的等价表达式。 -/ private theorem normEqGramSchmidtNormed {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b) {x : E} (hx : x ∈ span ℝ (Set.range b)) : ‖x‖ ^ 2 = ∑ i, ⟪gramSchmidtNormed ℝ b i, x⟫_ℝ ^ 2 := by
  have he := gramSchmidtNormed_orthonormal hb
  rw [← span_gramSchmidt ℝ b, ← span_gramSchmidtNormed_range] at hx
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℝ).1 hx
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [real_inner_smul_left, he.inner_right_fintype, pow_two]
/-- 逐点验证条件 NormedAddCommGroupInnerProduct_8。 -/ theorem gramSchmidtNormedGramSchmidt : NormedAddCommGroupInnerProduct_8 := by
  intro E _ _ d b hd hb
  set e := gramSchmidtNormed ℝ b
  set v : Fin d → Fin d → ℝ := fun j i => ⟪e i, b j⟫_ℝ with gramSchmidtNormedAux_2
  set P := ∏ i, ‖gramSchmidt ℝ b i‖
  have hdetAux : |(Matrix.of v).det| = P := matrixGramSchmidtNormed b
  have hpos : 0 < P := Finset.prod_pos fun i _ => norm_pos_iff.2 (gramSchmidt_ne_zero i hb)
  have hMatrixDistinct_8 : (Matrix.of v).det ≠ 0 := by
    intro h
    rw [h, abs_zero] at hdetAux
    exact hpos.ne' hdetAux.symm
  have hLinearIndependentEqMatrix : LinearIndependent ℝ v := Matrix.linearIndependent_rows_of_det_ne_zero hMatrixDistinct_8
  obtain ⟨y, hy, hy0, hMaxBound_3⟩ := xNeMatrix d hd v hLinearIndependentEqMatrix
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).1 hy
  set x := ∑ j, c j • b j with gramSchmidtNormedAux
  have hcoord : ∀ i, ⟪e i, x⟫_ℝ = (∑ j, c j • v j) i := by
    intro i
    simp only [gramSchmidtNormedAux, gramSchmidtNormedAux_2, inner_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right]
  have hxR : x ∈ span ℝ (Set.range b) := sum_mem fun j _ => zsmul_mem (subset_span (Set.mem_range_self j)) _
  refine ⟨x, sum_mem fun j _ => zsmul_mem (subset_span (Set.mem_range_self j)) _, ?_, ?_⟩
  · intro h0
    apply hy0
    funext i
    rw [← hcoord i, h0, inner_zero_right, Pi.zero_apply]
  set y := ∑ j, c j • v j with cardAux_146
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |y i|)
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hd⟩⟩)
  have hsq : ‖x‖ ^ 2 ≤ (√d * |y i₀|) ^ 2 := by
    rw [normEqGramSchmidtNormed b hb hxR, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i, ⟪gramSchmidtNormed ℝ b i, x⟫_ℝ ^ 2 = ∑ i, |y i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq_abs, ← hcoord i]
      _ ≤ ∑ _i : Fin d, |y i₀| ^ 2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hi₀ i (Finset.mem_univ _)) 2
      _ = d * |y i₀| ^ 2 := by simp
  have hle : ‖x‖ ≤ √d * |y i₀| := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ‖x‖ ^ d ≤ (√d * |y i₀|) ^ d := pow_le_pow_left₀ (norm_nonneg _) hle d
    _ = √d ^ d * |y i₀| ^ d := mul_pow _ _ _
    _ ≤ √d ^ d * P := by
        rw [← hdetAux]
        exact mul_le_mul_of_nonneg_left (hMaxBound_3 i₀) (by positivity)
end Arithmetic.AllDegreesForm
end

section -- P.M46389
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- 分情况证明 E, LinearIndependent ℝ b' 等条件。 -/ theorem linearIndependentEqSpan_2 {d : ℕ} (b : Fin (d + 1) → E) (hb : LinearIndependent ℝ b) (v : E)
    (hvAux : v ∈ span ℤ (Set.range b)) (hprim : ∀ t : ℝ, t • v ∈ span ℤ (Set.range b) → ∃ m : ℤ, t = m) :
    ∃ b' : Fin (d + 1) → E, LinearIndependent ℝ b' ∧ span ℤ (Set.range b') = span ℤ (Set.range b) ∧ b' 0 = v := by
  classical
  have hKMemSpan : LinearIndependent ℤ b := hb.restrict_scalars' ℤ
  have hv0Aux : v ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hprim (1 / 2) (by simp)
    have h2 : (2 : ℝ) * m = 1 := by rw [← hm]; norm_num
    have h2' : (2 : ℤ) * m = 1 := by exact_mod_cast h2
    omega
  let w : span ℤ (Set.range b) := ⟨v, hvAux⟩
  obtain ⟨n, bM, bN, f, a, snf⟩ := (span ℤ {w}).smithNormalForm (Basis.span hKMemSpan)
  have hn : n = 1 := by
    have hli : LinearIndependent ℤ (fun _ : Fin 1 => w) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      fin_cases i
      rw [Fin.sum_univ_one] at hg
      have hg' := congrArg Subtype.val hg
      rw [Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ, ZeroMemClass.coe_zero] at hg'
      exact_mod_cast (smul_eq_zero.mp hg').resolve_right hv0Aux
    have h1 := finrank_span_eq_card hli
    rw [Set.range_const, Fintype.card_fin] at h1
    rw [← h1, finrank_eq_card_basis bN, Fintype.card_fin]
  subst hn
  set c := bN.repr ⟨w, mem_span_singleton_self w⟩ 0
  set j := f 0
  set u := c * a 0
  have hwu : w = u • bM j := by
    have hs := bN.sum_repr ⟨w, mem_span_singleton_self w⟩
    rw [Fin.sum_univ_one] at hs
    have hs' := congrArg Subtype.val hs
    rw [Submodule.coe_smul, snf, smul_smul] at hs'
    exact hs'.symm
  have hvu : v = (u : ℝ) • (bM j : E) := by
    have := congrArg Subtype.val hwu
    rw [Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ] at this
    exact this
  have hu0 : (u : ℝ) ≠ 0 := by
    rintro h
    exact hv0Aux (by rw [hvu, h, zero_smul])
  have hunit : IsUnit u := by
    obtain ⟨m, hm⟩ := hprim (u : ℝ)⁻¹ (by rw [hvu, smul_smul, inv_mul_cancel₀ hu0, one_smul]; exact (bM j).2)
    have h1 : (u : ℝ) * m = 1 := by rw [← hm, mul_inv_cancel₀ hu0]
    have h1Impl : u * m = 1 := by exact_mod_cast h1
    exact ⟨⟨u, m, h1Impl, by rw [mul_comm]; exact h1Impl⟩, rfl⟩
  let b'' := (bM.reindex (Equiv.swap 0 j)).isUnitSMul (w := fun i => if i = 0 then u else 1)
    (fun i => by by_cases h : i = 0 <;> simp [h, hunit])
  have hspanA : span ℤ (Set.range fun i => (b'' i : E)) = span ℤ (Set.range b) := by
    rw [Set.range_comp' Subtype.val b'', show Subtype.val '' Set.range b'' = (span ℤ (Set.range b)).subtype '' Set.range b'' from rfl,
      Submodule.span_image, b''.span_eq, Submodule.map_top, Submodule.range_subtype]
  refine ⟨fun i => (b'' i : E), ?_, ?_, ?_⟩
  · rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← span_span_of_tower ℤ, hspanA, span_span_of_tower, finrank_span_eq_card hb]
  · exact hspanA
  · simp only [b'', Basis.isUnitSMul_apply, Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left, ↓reduceIte]
    rw [hvu, Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ]
end Arithmetic.AllDegreesForm
end

section -- P.M03237
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped nonZeroDivisors Classical InnerProductSpace ComplexConjugate
variable (F : Type) [Field F] [NumberField F]
/-- 给出 euclideanMixedSpace 的逐点定义。 -/ def euclideanMixedSpace (N : InfinitePlace F → ℝ) : F →+ euclidean.mixedSpace F :=
  ((euclidean.toMixed F).symm.toLinearEquiv.toAddMonoidHom).comp
    ((AddMonoidHom.mulLeft ((fun w => (N w.1)⁻¹, fun w => ((N w.1)⁻¹ : ℂ)) : mixedSpace F)).comp
      (mixedEmbedding F).toAddMonoidHom)
/-- 求出 ‖z‖ ^ 2 的等价表达式。 -/ private theorem normEqInfinitePlace_4 (z : euclidean.mixedSpace F) :
    ‖z‖ ^ 2 = ∑ w : {w : InfinitePlace F // w.IsReal}, (euclidean.toMixed F z).1 w ^ 2 +
      ∑ w : {w : InfinitePlace F // w.IsComplex}, ‖(euclidean.toMixed F z).2 w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [euclidean.toMixed]
/-- 化简后得到积的等式。 -/ private theorem euclideanEqMixedSpace (N : InfinitePlace F → ℝ) (x : F) :
    euclidean.toMixed F (euclideanMixedSpace F N x) = ((fun w => (N w.1)⁻¹, fun w => ((N w.1)⁻¹ : ℂ)) : mixedSpace F) * mixedEmbedding F x := by
  simp [euclideanMixedSpace]
/-- 求出 ((Algebra.trace ℚ F x : ℚ) : ℝ) 的等价表达式。 -/ private theorem traceEqInfinitePlace (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ w : InfinitePlace F, (w.mult : ℝ) * (w.embedding x).re := by
  have h : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ φ : F →+* ℂ, φ x := by
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ => φ x) (fun σ => σ x) fun _ => rfl]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F)
  have h' : ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ φ : F →+* ℂ, (φ x).re := by
    rw [← Complex.re_sum, ← h, Complex.ratCast_re]
  rw [h', ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (w.embedding x).re), Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro φ hφ
  rw [← (Finset.mem_filter.mp hφ).2]
  rcases InfinitePlace.embedding_mk_eq φ with h | h <;> simp [h, ComplexEmbedding.conjugate_coe_eq]
/-- 求出 ‖euclideanMixedSpace F N x‖ ^ 2 的等价表达式。 -/ theorem normEqInfinitePlace_3 (N : InfinitePlace F → ℝ) (x : F) :
    ‖euclideanMixedSpace F N x‖ ^ 2 = ∑ w : InfinitePlace F, (w x / N w) ^ 2 := by
  rw [normEqInfinitePlace_4, euclideanEqMixedSpace, InfinitePlace.sum_eq_sum_add_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
  · rw [Prod.fst_mul, Pi.mul_apply, mixedEmbedding_apply_isReal, ← InfinitePlace.norm_embedding_of_isReal w.2, Real.norm_eq_abs, div_pow, sq_abs]
    ring
  · rw [Prod.snd_mul, Pi.mul_apply, mixedEmbedding_apply_isComplex, norm_mul,
      InfinitePlace.norm_embedding_eq, norm_inv, Complex.norm_real, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs]
    ring
/-- 逐点验证LinearIndependent的等式。 -/ theorem linearIndependentGt (N : InfinitePlace F → ℝ) (hN : ∀ w, N w ≠ 0) {ι : Type} (v : ι → F)
    (hvAux : LinearIndependent ℚ v) : LinearIndependent ℝ fun i => euclideanMixedSpace F N (v i) := by
  set b := integralBasis F
  set c : ι → Free.ChooseBasisIndex ℤ (𝓞 F) → ℚ := fun i => b.equivFun (v i)
  have hc : LinearIndependent ℚ c := hvAux.map' b.equivFun.toLinearMap b.equivFun.ker
  have hc' : LinearIndependent ℝ fun i => algebraMap ℚ ℝ ∘ c i := linearIndependent_algebraMap_comp_iff.mpr hc
  set u : mixedSpace F := (fun w => (N w.1)⁻¹, fun w => ((N w.1)⁻¹ : ℂ))
  have hu : IsUnit u := isUnit_iff_exists_inv.mpr
    ⟨(fun w => N w.1, fun w => (N w.1 : ℂ)), Prod.ext (funext fun w => by simp [u, hN])
      (funext fun w => by simp [u, hN])⟩
  let f : (Free.ChooseBasisIndex ℤ (𝓞 F) → ℝ) →ₗ[ℝ] euclidean.mixedSpace F := (euclidean.toMixed F).symm.toLinearEquiv.toLinearMap ∘ₗ LinearMap.mulLeft ℝ u ∘ₗ
      (latticeBasis F).equivFun.symm.toLinearMap
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr <|
    (euclidean.toMixed F).symm.injective.comp (hu.mul_right_injective.comp (latticeBasis F).equivFun.symm.injective)
  convert hc'.map' f hf using 1
  ext1 i
  have he : mixedEmbedding F (v i) = ∑ j, ((c i j : ℚ) : ℝ) • mixedEmbedding F (b j) := by
    conv_lhs => rw [← b.sum_equivFun (v i)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_rat_smul, Rat.cast_smul_eq_qsmul]
  simp [f, euclideanMixedSpace, he, Basis.equivFun_symm_apply, latticeBasis_apply, u, Finset.mul_sum, b]
/-- 以 ‖y‖ 为上界。 -/ theorem finrankLeNorm (I : FractionalIdeal (𝓞 F)⁰ F) (hI : I ≠ 0) (N : InfinitePlace F → ℝ)
    (hN : ∀ w, 0 < N w) (y : euclidean.mixedSpace F) (hy : y ≠ 0)
    (hSpanGtWithLp : ArithAllDegreesFormCond_5 (Submodule.span ℤ (euclideanMixedSpace F N '' (I : Set F))) y) :
    √(finrank ℚ F : ℝ) * ((∏ w, N w ^ w.mult) / (((FractionalIdeal.absNorm I : ℚ) : ℝ) * |(discr F : ℝ)|)) ^ (finrank ℚ F : ℝ)⁻¹ ≤ ‖y‖ := by
  have inlInr : ∀ w, N w ≠ 0 := fun w => (hN w).ne'
  set d := finrank ℚ F
  set s := euclideanMixedSpace F N
  set b := basisOfFractionalIdeal F (Units.mk0 I hI)
  have hbIImpl : ∀ i, b i ∈ I := fun i => by
    rw [basisOfFractionalIdeal_apply]; exact (fractionalIdealBasis F _ i).2
  have hmem : ∀ a ∈ I, s a ∈ Submodule.span ℤ (s '' (I : Set F)) := fun a ha =>
    Submodule.subset_span ⟨a, ha, rfl⟩
  choose m hm using fun i => hSpanGtWithLp _ (hmem _ (hbIImpl i))
  have hnd := traceForm_nondegenerate ℚ F
  set β : F := ∑ i, (m i : ℚ) • (Algebra.traceForm ℚ F).dualBasis hnd b i
  have hβ : ∀ j, Algebra.trace ℚ F (β * b j) = m j := by
    intro j
    rw [← Algebra.traceForm_apply, map_sum, LinearMap.sum_apply]
    simp_rw [map_smul, LinearMap.smul_apply, LinearMap.BilinForm.apply_dualBasis_left]
    rw [Finset.sum_eq_single j (fun x _ hx => by rw [ite_eq_right (Ne.symm hx), smul_zero])
      (fun h => absurd (Finset.mem_univ j) h), ite_eq_left rfl, smul_eq_mul, mul_one]
  let T : euclidean.mixedSpace F →ₗ[ℝ] ℝ := (∑ w : {w : InfinitePlace F // w.IsReal}, (N w * (w.1.embedding β).re) •
      (LinearMap.proj w ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ (euclidean.toMixed F).toLinearEquiv.toLinearMap)) + ∑ w : {w : InfinitePlace F // w.IsComplex}, (2 * N w) •
      (Complex.reLm ∘ₗ LinearMap.mulLeft ℝ (w.1.embedding β) ∘ₗ LinearMap.proj w ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ
        (euclidean.toMixed F).toLinearEquiv.toLinearMap)
  have hT : ∀ z, T z = ∑ w : {w : InfinitePlace F // w.IsReal}, N w * (w.1.embedding β).re * (euclidean.toMixed F z).1 w +
      ∑ w : {w : InfinitePlace F // w.IsComplex}, 2 * N w * (w.1.embedding β * (euclidean.toMixed F z).2 w).re := by
    intro z
    simp [T]
  have hTs : ∀ α, T (s α) = (Algebra.trace ℚ F (β * α) : ℝ) := by
    intro α
    rw [hT, traceEqInfinitePlace, InfinitePlace.sum_eq_sum_add_sum, euclideanEqMixedSpace]
    congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
    · rw [InfinitePlace.mult_isReal, Prod.fst_mul, Pi.mul_apply, mixedEmbedding_apply_isReal, map_mul,
        ← InfinitePlace.embedding_of_isReal_apply w.2 α, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      field_simp [inlInr w]
      ring
    · rw [InfinitePlace.mult_isComplex, Prod.snd_mul, Pi.mul_apply, mixedEmbedding_apply_isComplex, map_mul]
      dsimp only
      rw [mul_left_comm, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
      field_simp [inlInr w]
      push_cast
      ring
  have hli := linearIndependentGt F N inlInr b b.linearIndependent
  have := b.index_nonempty
  let evalIdentity := basisOfLinearIndependentOfCardEqFinrank hli
    (by rw [euclidean.finrank, finrank_eq_card_basis b])
  have hyT : ∀ z, ⟪y, z⟫_ℝ = T z := by
    have h : innerₛₗ ℝ y = T := evalIdentity.ext fun i => by
      rw [coe_basisOfLinearIndependentOfCardEqFinrank, innerₛₗ_apply_apply]
      have h := hTs (b i)
      rw [hβ] at h
      push_cast at h
      exact (hm i).trans h.symm
    intro z
    rw [← h, innerₛₗ_apply_apply]
  have hWeightNotMem : β ∈ FractionalIdeal.dual ℤ ℚ I := by
    rw [FractionalIdeal.mem_dual hI]
    intro a ha
    obtain ⟨n, hn⟩ := hSpanGtWithLp _ (hmem a ha)
    rw [hyT, hTs] at hn
    exact ⟨n, by rw [Algebra.traceForm_apply]; exact_mod_cast hn.symm⟩
  have filter54 : β ≠ 0 := by
    rintro h
    apply hy
    have := hyT y
    simp [hT, h] at this
    exact this
  set Q := ∑ w : InfinitePlace F, (w.mult : ℝ) * (N w * w β) ^ 2
  set z : euclidean.mixedSpace F := (euclidean.toMixed F).symm
    (fun w => N w * InfinitePlace.embedding_of_isReal w.2 β, fun w => (N w : ℂ) * conj (w.1.embedding β))
  have submodMatrix_216 : T z = Q := by
    simp only [Q]
    rw [hT, InfinitePlace.sum_eq_sum_add_sum]
    simp only [z, ContinuousLinearEquiv.apply_symm_apply]
    congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
    · rw [InfinitePlace.mult_isReal, ← InfinitePlace.embedding_of_isReal_apply w.2, Complex.ofReal_re,
        ← InfinitePlace.norm_embedding_of_isReal w.2 β, Real.norm_eq_abs, mul_pow, sq_abs]
      push_cast
      ring
    · rw [InfinitePlace.mult_isComplex, mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        InfinitePlace.norm_embedding_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
      push_cast
      ring
  have hz : ‖z‖ ^ 2 ≤ Q := by
    simp only [Q]
    rw [normEqInfinitePlace_4, InfinitePlace.sum_eq_sum_add_sum]
    simp only [z, ContinuousLinearEquiv.apply_symm_apply]
    refine add_le_add (le_of_eq (Finset.sum_congr rfl fun w _ => ?_)) (Finset.sum_le_sum fun w _ => ?_)
    · rw [InfinitePlace.mult_isReal, ← InfinitePlace.norm_embedding_of_isReal w.2 β, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
      push_cast
      ring
    · rw [InfinitePlace.mult_isComplex, norm_mul, Complex.norm_conj, InfinitePlace.norm_embedding_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hN w)]
      push_cast
      nlinarith [sq_nonneg (N w.1 * w.1 β)]
  have hAevalGtElim : 0 ≤ Q := by positivity
  have hQ : Q ≤ ‖y‖ ^ 2 := by
    have h1 : Q ≤ ‖y‖ * ‖z‖ := by rw [← submodMatrix_216, ← hyT]; exact real_inner_le_norm y z
    rcases hAevalGtElim.eq_or_lt with h | h
    · rw [← h]; positivity
    · have h2 : Q * Q ≤ ‖y‖ ^ 2 * Q := calc
        Q * Q ≤ (‖y‖ * ‖z‖) ^ 2 := by rw [← sq]; exact pow_le_pow_left₀ hAevalGtElim h1 2
        _ = ‖y‖ ^ 2 * ‖z‖ ^ 2 := mul_pow _ _ _
        _ ≤ ‖y‖ ^ 2 * Q := by gcongr
      exact le_of_mul_le_mul_right h2 h
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr finrank_pos
  set P := ∏ w : InfinitePlace F, (N w * w β) ^ w.mult
  have hGeomMeanLeArithMeanWeighted : (d : ℝ) * (P ^ (d : ℝ)⁻¹) ^ 2 ≤ Q := by
    have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun w => (w.mult : ℝ) / d)
      (fun w => (N w * w β) ^ 2) (fun w _ => by positivity)
      (by rw [← Finset.sum_div, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]; exact div_self hd.ne')
      (fun w _ => by positivity)
    have hl : ∏ w, ((N w * w β) ^ 2) ^ ((w.mult : ℝ) / d) = (P ^ (d : ℝ)⁻¹) ^ 2 := by
      rw [← Real.finsetProd_rpow _ _ (fun w _ => by have := hN w; positivity), ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun w _ => ?_
      have ha : 0 ≤ N w * w β := by have := hN w; positivity
      rw [← Real.rpow_natCast (N w * w β) 2, ← Real.rpow_natCast (N w * w β) w.mult, ← Real.rpow_mul ha,
        ← Real.rpow_mul ha, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul ha]
      congr 1
      push_cast
      ring
    have hr : ∑ w, (w.mult : ℝ) / d * (N w * w β) ^ 2 = Q / d := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [hl, hr, le_div_iff₀ hd] at h
    linarith
  have hnorm : (1 : ℚ) ≤ |Algebra.norm ℚ β| * FractionalIdeal.absNorm I * |(discr F : ℚ)| := by
    set D : FractionalIdeal (𝓞 F)⁰ F := ↑(differentIdeal ℤ (𝓞 F))
    have hD : D = (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ := coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)
    have hd1Aux : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
    have hX : FractionalIdeal.spanSingleton (𝓞 F)⁰ β * I * D ≤ 1 := by
      have h := FractionalIdeal.spanSingleton_le_iff_mem.mpr hWeightNotMem
      rw [FractionalIdeal.dual_eq_mul_inv] at h
      calc _ ≤ FractionalIdeal.dual ℤ ℚ 1 * I⁻¹ * I * D := mul_le_mul' (mul_le_mul' h le_rfl) le_rfl
        _ = 1 := by
          rw [hD, mul_assoc (FractionalIdeal.dual ℤ ℚ 1), inv_mul_cancel₀ hI, mul_one, mul_inv_cancel₀ hd1Aux]
    have hD0 : D ≠ 0 := by
      rw [hD]; exact inv_ne_zero hd1Aux
    have hClBallMem : FractionalIdeal.spanSingleton (𝓞 F)⁰ β * I * D ≠ 0 := mul_ne_zero (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr filter54) hI) hD0
    obtain ⟨K, hK⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hX
    have hK0 : K ≠ ⊥ := by
      rintro rfl
      exact hClBallMem (by rw [← hK]; simp)
    have h1 : (1 : ℚ) ≤ Ideal.absNorm K := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hK0)
    rw [← FractionalIdeal.coeIdeal_absNorm (K := F), hK, map_mul, map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm,
      absNorm_differentIdeal F (𝓞 F)] at h1
    simpa [Nat.cast_natAbs] using h1
  have hP : P = (∏ w, N w ^ w.mult) * |Algebra.norm ℚ β| := by
    rw [← InfinitePlace.prod_eq_abs_norm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => mul_pow _ _ _
  have hA : 0 < ∏ w, N w ^ w.mult := Finset.prod_pos fun w _ => pow_pos (hN w) _
  have hB : 0 < ((FractionalIdeal.absNorm I : ℚ) : ℝ) * |(discr F : ℝ)| := by
    have : (0 : ℝ) < |((Algebra.norm ℚ β : ℚ) : ℝ)| * ((FractionalIdeal.absNorm I : ℚ) : ℝ) * |(discr F : ℝ)| := by
      exact_mod_cast one_pos.trans_le hnorm
    rw [mul_assoc] at this
    exact pos_of_mul_pos_right this (abs_nonneg _)
  have hle : (∏ w, N w ^ w.mult) / (((FractionalIdeal.absNorm I : ℚ) : ℝ) * |(discr F : ℝ)|) ≤ P := by
    rw [hP, div_le_iff₀ hB, mul_assoc]
    have : (1 : ℝ) ≤ |((Algebra.norm ℚ β : ℚ) : ℝ)| * (((FractionalIdeal.absNorm I : ℚ) : ℝ) * |(discr F : ℝ)|) := by
      rw [← mul_assoc]; exact_mod_cast hnorm
    push_cast at this ⊢
    nlinarith
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun w _ => pow_nonneg (mul_nonneg (hN w).le (apply_nonneg _ _)) _
  have key : √(d : ℝ) * P ^ (d : ℝ)⁻¹ ≤ ‖y‖ := by
    rw [← pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hP0 _)) (norm_nonneg _)
      two_ne_zero, mul_pow, Real.sq_sqrt hd.le]
    linarith
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc _ ≤ √(d : ℝ) * P ^ (d : ℝ)⁻¹ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg hA.le hB.le) hle (inv_nonneg.mpr hd.le)) (Real.sqrt_nonneg _)
    _ ≤ ‖y‖ := key
end Arithmetic.AllDegreesForm
end
end

section -- P.M24346
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- 选取 v 使 v ≠ 0。 -/ theorem normBoundAux_52 {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b) (hd : 0 < d) :
    ∃ v ∈ span ℤ (Set.range b), v ≠ 0 ∧ ∀ x ∈ span ℤ (Set.range b), x ≠ 0 → ‖v‖ ≤ ‖x‖ := by
  classical
  set f := Fintype.linearCombination ℝ b with eNNReal_17
  have hinj : Function.Injective f := hb.fintypeLinearCombination_injective
  obtain ⟨K, -, hK⟩ := (LinearMap.injective_iff_antilipschitz f).mp hinj
  have hmem : ∀ x, x ∈ span ℤ (Set.range b) ↔ ∃ c : Fin d → ℤ, f (fun i => (c i : ℝ)) = x := by
    intro x
    rw [Submodule.mem_span_range_iff_exists_fun]
    simp [eNNReal_17, Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]
  set R := ‖b ⟨0, hd⟩‖
  set N : ℕ := ⌈(K : ℝ) * R⌉₊
  set box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N with prodMulDistribHprod
  set T : Set E := {x | x ∈ span ℤ (Set.range b) ∧ x ≠ 0 ∧ ‖x‖ ≤ R}
  have hT : T.Finite := by
    refine ((box : Set (Fin d → ℤ)).toFinite.image (fun c => f (fun i => (c i : ℝ)))).subset ?_
    rintro x ⟨hx, -, hxR⟩
    obtain ⟨c, rfl⟩ := (hmem x).1 hx
    refine ⟨c, ?_, rfl⟩
    rw [Finset.mem_coe, prodMulDistribHprod, Fintype.mem_piFinset]
    intro i
    have h1 : ‖(fun i => (c i : ℝ))‖ ≤ K * ‖f (fun i => (c i : ℝ))‖ := ZeroHomClass.bound_of_antilipschitz f hK _
    have h2 : |(c i : ℝ)| ≤ N := by
      calc |(c i : ℝ)| = ‖(fun i => (c i : ℝ)) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fun i => (c i : ℝ)‖ := norm_le_pi_norm (fun i => (c i : ℝ)) i
        _ ≤ K * R := h1.trans (by gcongr)
        _ ≤ N := Nat.le_ceil _
    have h3 : |c i| ≤ (N : ℤ) := by exact_mod_cast h2
    exact Finset.mem_Icc.mpr (abs_le.mp h3)
  have hNeA : T.Nonempty := ⟨b ⟨0, hd⟩, subset_span ⟨_, rfl⟩, hb.ne_zero _, le_rfl⟩
  obtain ⟨v, ⟨hvAux, hv0Aux, aevalPderiv_4⟩, hminAux⟩ := Set.exists_min_image T (fun x => ‖x‖) hT hNeA
  refine ⟨v, hvAux, hv0Aux, fun x hx hx0 => ?_⟩
  -- 按条件 hxR 是否成立分支。
  by_cases hxR : ‖x‖ ≤ R
  · exact hminAux x ⟨hx, hx0, hxR⟩
  · exact aevalPderiv_4.trans (le_of_not_ge hxR)
end Arithmetic.AllDegreesForm
end

section -- P.M27055
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- 改写后证明左端元素属于 span ℝ (f '' Set.Iio n)。 -/ private theorem gramSchmidtMemEarlierSpan {ι : Type} [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι]
    (f : ι → E) (n : ι) : f n - gramSchmidt ℝ f n ∈ span ℝ (f '' Set.Iio n) := by
  rw [← span_gramSchmidt_Iio ℝ f n, gramSchmidt_def ℝ f n, sub_sub_cancel]
  refine Submodule.sum_mem _ fun l hl => ?_
  have hmem : gramSchmidt ℝ f l ∈ span ℝ (gramSchmidt ℝ f '' Set.Iio n) := subset_span (Set.mem_image_of_mem _ (Finset.mem_Iio.1 hl))
  exact (span_singleton_le_iff_mem _ _).2 hmem (starProjection_apply_mem _ _)
/-- 改写后证明 gramSchmidt ℝ f n = v。 -/ private theorem gramSchmidtEqOrthogonal {ι : Type} [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι]
    (f : ι → E) (n : ι) (v : E) (hvAux : f n - v ∈ span ℝ (f '' Set.Iio n)) (ho : ∀ l < n, ⟪f l, v⟫_ℝ = 0) : gramSchmidt ℝ f n = v := by
  have hw : gramSchmidt ℝ f n - v ∈ span ℝ (f '' Set.Iio n) := by
    have h := (span ℝ (f '' Set.Iio n)).sub_mem hvAux (gramSchmidtMemEarlierSpan f n)
    rwa [sub_sub_sub_cancel_left] at h
  have hK : span ℝ (f '' Set.Iio n) ≤ (ℝ ∙ (gramSchmidt ℝ f n - v))ᗮ := by
    rw [span_le]
    rintro _ ⟨l, hl, rfl⟩
    rw [SetLike.mem_coe, mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ), inner_sub_left, gramSchmidt_inv_triangular ℝ f hl, real_inner_comm, ho l hl, sub_self]
  have h := (mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)).1 (hK hw)
  rwa [inner_self_eq_zero, sub_eq_zero] at h
/-- 分情况证明范数的比较关系。 -/ theorem gramSchmidtLeIcc {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b) (hLogLeZ_2 : SubmodSpanCond_26 b)
    (i j : Fin d) (hij : i ≤ j) : ‖gramSchmidt ℝ b i‖ ^ ((j : ℕ) - i + 1) ≤ √((j : ℕ) - i + 1 : ℕ) ^ ((j : ℕ) - i + 1) * ∏ k ∈ Finset.Icc i j, ‖gramSchmidt ℝ b k‖ := by
  classical
  set m := (j : ℕ) - i + 1 with hm
  have hij' : (i : ℕ) ≤ j := hij
  have hjd : (j : ℕ) < d := j.2
  let s : Fin m → Fin d := fun k => ⟨i + k, by have := k.2; omega⟩
  have hsvImpl : ∀ k, (s k : ℕ) = i + k := fun _ => rfl
  have hs : StrictMono s := fun a b h => by
    rw [Fin.lt_def, hsvImpl, hsvImpl]
    have : (a : ℕ) < b := h
    omega
  set K := span ℝ (b '' Set.Iio i) with hK
  have : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio i).image b)
  let c : Fin m → E := fun k => Kᗮ.starProjection (b (s k))
  have evalEq_74 : ∀ k, c k = b (s k) - K.starProjection (b (s k)) := fun k => starProjection_orthogonal_val _
  have hP : ∀ v, ((Kᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ) v = v - K.starProjection v :=
    fun v => by rw [LinearMap.restrictScalars_apply, ContinuousLinearMap.coe_coe, starProjection_orthogonal_val]
  have hSpanEq_2 : ∀ n : Fin d, ∀ w ∈ span ℝ (b '' Set.Iio n), ⟪w, gramSchmidt ℝ b n⟫_ℝ = 0 := by
    intro n w hw
    have hle : span ℝ (b '' Set.Iio n) ≤ (ℝ ∙ gramSchmidt ℝ b n)ᗮ := by
      rw [span_le]
      rintro _ ⟨l, hl, rfl⟩
      exact (mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)).2 (gramSchmidt_inv_triangular ℝ b hl)
    rw [real_inner_comm]
    exact (mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)).1 (hle hw)
  have hKle : ∀ k, K ≤ span ℝ (b '' Set.Iio (s k)) := fun k =>
    span_mono (Set.image_mono (Set.Iio_subset_Iio (by rw [Fin.le_def, hsvImpl]; omega)))
  have hgs : ∀ k, gramSchmidt ℝ c k = gramSchmidt ℝ b (s k) := by
    intro k
    apply gramSchmidtEqOrthogonal
    · have hfix : Kᗮ.starProjection (gramSchmidt ℝ b (s k)) = gramSchmidt ℝ b (s k) :=
        starProjection_eq_self_iff.2 ((mem_orthogonal _ _).2 fun u hu => hSpanEq_2 _ u (hKle k hu))
      have hle : span ℝ (b '' Set.Iio (s k)) ≤ (span ℝ (c '' Set.Iio k)).comap (Kᗮ.starProjection : E →ₗ[ℝ] E) := by
        rw [span_le]
        rintro _ ⟨l, hl, rfl⟩
        rw [SetLike.mem_coe, mem_comap, ContinuousLinearMap.coe_coe]
        by_cases hli : l < i
        · rw [starProjection_orthogonal_val, starProjection_eq_self_iff (K := K).2 (subset_span (Set.mem_image_of_mem b hli)), sub_self]
          exact zero_mem _
        · have hl' : (l : ℕ) < s k := hl
          have linearIndependentAux_54 : (i : ℕ) ≤ l := not_lt.1 (fun h => hli (Fin.lt_def.2 h))
          rw [hsvImpl] at hl'
          refine subset_span ⟨⟨l - i, by have := k.2; omega⟩, ?_, ?_⟩
          · show (l : ℕ) - i < k
            omega
          · show Kᗮ.starProjection (b (s _)) = _
            congr 2
            exact Fin.ext (by rw [hsvImpl]; show (i : ℕ) + (l - i) = l; omega)
      have h := hle (gramSchmidtMemEarlierSpan b (s k))
      rwa [mem_comap, ContinuousLinearMap.coe_coe, map_sub, hfix] at h
    · intro l hl
      rw [evalEq_74, inner_sub_left, hSpanEq_2 (s k) _ (subset_span ⟨s l, hs hl, rfl⟩), hSpanEq_2 (s k) _ (hKle k (K.starProjection_apply_mem _)), sub_zero]
  have hc : LinearIndependent ℝ c := by
    refine (hb.comp s hs.injective).map (f := (Kᗮ.starProjection : E →ₗ[ℝ] E)) ?_
    rw [Submodule.disjoint_def]
    intro v hvAux hv0Aux
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, starProjection_orthogonal_val, sub_eq_zero] at hv0Aux
    have hValueEqZero_23 : v ∈ K := by rw [hv0Aux]; exact K.starProjection_apply_mem v
    have hdis := hb.disjoint_span_image (s := Set.range s) (t := Set.Iio i) (by
      rw [Set.disjoint_left]
      rintro _ ⟨k, rfl⟩ (h : s k < i)
      rw [Fin.lt_def, hsvImpl] at h
      omega)
    rw [Set.range_comp] at hvAux
    exact Submodule.disjoint_def.1 hdis v hvAux hValueEqZero_23
  have hprodA : ∏ k, ‖gramSchmidt ℝ c k‖ = ∏ k ∈ Finset.Icc i j, ‖gramSchmidt ℝ b k‖ := by
    simp_rw [hgs]
    refine Finset.prod_nbij s (fun a _ => ?_) (fun a _ a' _ h => hs.injective h) (fun l hl => ?_) fun _ _ => rfl
    · rw [Finset.mem_Icc, Fin.le_def, Fin.le_def, hsvImpl]
      have := a.2
      omega
    · rw [Finset.mem_coe, Finset.mem_Icc, Fin.le_def, Fin.le_def] at hl
      exact ⟨⟨l - i, by omega⟩, Finset.mem_coe.2 (Finset.mem_univ _), Fin.ext (by rw [hsvImpl]; show (i : ℕ) + (l - i) = l; omega)⟩
  obtain ⟨x, hx, hx0, hLamEq_2⟩ := gramSchmidtNormedGramSchmidt E m c (by omega) hc
  have hspanA : span ℤ (Set.range c) = (span ℤ (Set.range (b ∘ s))).map ((Kᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ) := by
    rw [map_span, ← Set.range_comp]
    rfl
  rw [hspanA] at hx
  obtain ⟨x', hx', rfl⟩ := Submodule.mem_map.1 hx
  rw [hP] at hx0 hLamEq_2
  have hSpanEqSpanMono : x' ∈ span ℤ (Set.range b) := span_mono (Set.range_comp_subset_range s b) hx'
  have hMulMemEq_2 : x' ∉ K := fun h => hx0 (by rw [starProjection_eq_self_iff.2 h, sub_self])
  have hle := hLogLeZ_2 i x' hSpanEqSpanMono hMulMemEq_2 (K.starProjection x') (K.starProjection_apply_mem x')
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ‖gramSchmidt ℝ b i‖ ^ m ≤ ‖x' - K.starProjection x'‖ ^ m := pow_le_pow_left₀ (norm_nonneg _) hle m
    _ ≤ √(m : ℝ) ^ m * ∏ k, ‖gramSchmidt ℝ c k‖ := hLamEq_2
    _ = _ := by rw [hprodA]
end Arithmetic.AllDegreesForm
end

section -- P.M46989
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- 用范数定义 toFunMapAdd_15。 -/ private noncomputable def toFunMapAdd_15 (v : E) : E →ₗ[ℝ] E where
  toFun x := x - (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v
  map_add' x y := by simp only [inner_add_right, add_div, add_smul]; abel
  map_smul' r x := by simp only [inner_smul_right, mul_div_assoc, mul_smul, smul_sub, RingHom.id_apply]
/-- 求出 toFunMapAdd_15 v x 的等价表达式。 -/ private theorem normEq_54 (v x : E) : toFunMapAdd_15 v x = x - (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v := rfl
/-- 改写后证明 ⟪v, toFunMapAdd_15 v x⟫_ℝ = 0。 -/ private theorem valueEqZero_644 {v : E} (hvAux : v ≠ 0) (x : E) : ⟪v, toFunMapAdd_15 v x⟫_ℝ = 0 := by
  have : ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [normEq_54, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ this, sub_self]
/-- 改写后证明 toFunMapAdd_15 v v = 0。 -/ private theorem valueEqZero_783 {v : E} (hvAux : v ≠ 0) : toFunMapAdd_15 v v = 0 := by
  have : ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [normEq_54, real_inner_self_eq_norm_sq, div_self this, one_smul, sub_self]
/-- 改写后证明 x - toFunMapAdd_15 v x ∈ ℝ ∙ v。 -/ private theorem subMembership_32 (v x : E) : x - toFunMapAdd_15 v x ∈ ℝ ∙ v := by
  rw [normEq_54, sub_sub_cancel]
  exact mem_span_singleton.2 ⟨_, rfl⟩
/-- 用多项式估计证明 ‖toFunMapAdd_15 v x‖ ≤ ‖x‖。 -/ private theorem normBoundAux_60 {v : E} (hvAux : v ≠ 0) (x : E) : ‖toFunMapAdd_15 v x‖ ≤ ‖x‖ := by
  have h0 : ⟪toFunMapAdd_15 v x, (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v⟫_ℝ = 0 := by
    rw [inner_smul_right, real_inner_comm v (toFunMapAdd_15 v x), valueEqZero_644 hvAux, mul_zero]
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  rw [normEq_54, sub_add_cancel, ← normEq_54] at h2
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, pow_two, pow_two]
  nlinarith [mul_self_nonneg ‖(⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v‖]
/-- 用归纳法证明条件 NormedAddCommGroupInnerProduct_11。 -/ theorem succNormBound : NormedAddCommGroupInnerProduct_11 := by
  intro E _ _ d
  -- 对 d 作归纳，分别处理初始情形与归纳步骤。
  induction d with
  | zero => intro b hb; exact ⟨b, hb, rfl, fun i => i.elim0⟩
  | succ d ih =>
    intro b hb
    obtain ⟨v, algebraMapAux_161, hv0Aux, hTrivSqZeroExt_5⟩ := normBoundAux_52 b hb d.succ_pos
    have hprim : ∀ t : ℝ, t • v ∈ span ℤ (Set.range b) → ∃ m : ℤ, t = m := by
      intro t ht
      refine ⟨round t, ?_⟩
      have hw : (t - round t) • v ∈ span ℤ (Set.range b) := by
        rw [sub_smul, Int.cast_smul_eq_zsmul]
        exact sub_mem ht (smul_mem _ _ algebraMapAux_161)
      by_contra hNeA
      have h1 := hTrivSqZeroExt_5 _ hw (smul_ne_zero (sub_ne_zero.2 hNeA) hv0Aux)
      rw [norm_smul, Real.norm_eq_abs] at h1
      have h2 := abs_sub_round t
      have h3 : 0 < ‖v‖ := norm_pos_iff.2 hv0Aux
      nlinarith
    obtain ⟨b', hb', hspanA, hMaxEqLeMaxRight⟩ := linearIndependentEqSpan_2 b hb v algebraMapAux_161 hprim
    rw [← hspanA] at algebraMapAux_161 hTrivSqZeroExt_5 hprim
    have hLinearIndependentEqBy_6 : LinearIndependent ℝ fun j : Fin d => toFunMapAdd_15 v (b' j.succ) := by
      rw [Fintype.linearIndependent_iff] at hb' ⊢
      intro g hg
      have key := hb' (Fin.cons (-∑ j, g j * (⟪v, b' j.succ⟫_ℝ / ‖v‖ ^ 2)) g : Fin (d + 1) → ℝ) ?_
      · intro j; simpa using key j.succ
      rw [Fin.sum_univ_succ, ← hg]
      simp only [Fin.cons_zero, Fin.cons_succ, hMaxEqLeMaxRight, normEq_54, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, mul_smul, neg_smul]
      abel
    obtain ⟨c', hGramSchmidt_3, hGramSchmidt, hGramSchmidt_2⟩ := ih _ hLinearIndependentEqBy_6
    have hSpanEqBy : ∀ x ∈ span ℤ (Set.range b'), toFunMapAdd_15 v x ∈ span ℤ (Set.range c') := by
      intro x hx
      rw [hGramSchmidt]
      induction hx using span_induction with
      | mem y hy =>
        obtain ⟨k, rfl⟩ := hy
        cases k using Fin.cases with
        | zero => rw [hMaxEqLeMaxRight, valueEqZero_783 hv0Aux]; exact zero_mem _
        | succ j => exact subset_span ⟨j, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul n y _ hy => rw [map_zsmul]; exact smul_mem _ n hy
    have hlift : ∀ y ∈ span ℤ (Set.range fun j : Fin d => toFunMapAdd_15 v (b' j.succ)), ∃ l ∈ span ℤ (Set.range b'), toFunMapAdd_15 v l = y := by
      intro y hy
      induction hy using span_induction with
      | mem y hy => obtain ⟨k, rfl⟩ := hy; exact ⟨b' k.succ, subset_span ⟨k.succ, rfl⟩, rfl⟩
      | zero => exact ⟨0, zero_mem _, map_zero _⟩
      | add y z _ _ hy hz =>
        obtain ⟨l, hl, rfl⟩ := hy
        obtain ⟨m, hm, rfl⟩ := hz
        exact ⟨l + m, add_mem hl hm, map_add _ _ _⟩
      | smul n y _ hy =>
        obtain ⟨l, hl, rfl⟩ := hy
        exact ⟨n • l, smul_mem _ n hl, map_zsmul _ _ _⟩
    choose l hAlgebraMapEqLL hliftSubsetSpan using fun j => hlift (c' j) (hGramSchmidt ▸ subset_span ⟨j, rfl⟩)
    obtain ⟨B, hB0, hBs⟩ : ∃ B : Fin (d + 1) → E, B 0 = v ∧ ∀ j, B j.succ = l j :=
      ⟨Fin.cons v l, rfl, fun j => rfl⟩
    have hLaurentSeriesGt : span ℤ (Set.range B) = span ℤ (Set.range b') := by
      apply le_antisymm
      · rw [span_le]
        rintro _ ⟨k, rfl⟩
        cases k using Fin.cases with
        | zero => rw [hB0]; exact algebraMapAux_161
        | succ j => rw [hBs]; exact hAlgebraMapEqLL j
      · intro x hx
        obtain ⟨n, hn⟩ := (mem_span_range_iff_exists_fun ℤ).1 (hSpanEqBy x hx)
        have hy : x - ∑ j, n j • l j ∈ span ℤ (Set.range b') := sub_mem hx (sum_mem fun j _ => smul_mem _ _ (hAlgebraMapEqLL j))
        have hy0 : toFunMapAdd_15 v (x - ∑ j, n j • l j) = 0 := by
          simp only [map_sub, map_sum, map_zsmul, hliftSubsetSpan, hn, sub_self]
        have hyv : x - ∑ j, n j • l j = (⟪v, x - ∑ j, n j • l j⟫_ℝ / ‖v‖ ^ 2) • v := sub_eq_zero.1 (by rw [← normEq_54]; exact hy0)
        obtain ⟨m, hm⟩ := hprim _ (hyv ▸ hy)
        have hx' : x = (m : ℝ) • B 0 + ∑ j, n j • B j.succ := by
          simp only [hBs]
          rw [hB0, ← hm, ← hyv, sub_add_cancel]
        rw [hx', Int.cast_smul_eq_zsmul]
        exact add_mem (smul_mem _ _ (subset_span ⟨0, rfl⟩))
          (sum_mem fun j _ => smul_mem _ _ (subset_span ⟨j.succ, rfl⟩))
    have hLinearIndependentEqBy : LinearIndependent ℝ B := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hproj := congrArg (toFunMapAdd_15 v) hg
      rw [map_sum, Fin.sum_univ_succ, map_zero] at hproj
      simp only [map_smul, hB0, hBs, valueEqZero_783 hv0Aux, hliftSubsetSpan, smul_zero, zero_add] at hproj
      have hs := Fintype.linearIndependent_iff.1 hGramSchmidt_3 _ hproj
      rw [Fin.sum_univ_succ] at hg
      simp only [hB0, hs, zero_smul, Finset.sum_const_zero, add_zero] at hg
      intro k
      cases k using Fin.cases with
      | zero => exact (smul_eq_zero.1 hg).resolve_right hv0Aux
      | succ j => exact hs j
    have hGramSchmidtEqGramSchmidtBot : gramSchmidt ℝ B 0 = v := by rw [← hB0]; exact gramSchmidt_bot ℝ B
    have hGramSchmidtEq : ∀ j, gramSchmidt ℝ B j.succ = gramSchmidt ℝ c' j := by
      intro j
      rw [gramSchmidtEq]
      congr 1
      funext k
      rw [hB0, hBs, ← normEq_54, hliftSubsetSpan]
    refine ⟨B, hLinearIndependentEqBy, hLaurentSeriesGt.trans hspanA, fun i x hx hxS y hy => ?_⟩
    rw [hLaurentSeriesGt] at hx
    cases i using Fin.cases with
    | zero =>
      have hS : B '' Set.Iio 0 = ∅ := by
        ext z
        simp only [Set.mem_image, Set.mem_Iio, Set.mem_empty_iff_false, iff_false]
        rintro ⟨k, hk, _⟩
        exact absurd hk (by simp)
      rw [hS, span_empty, mem_bot] at hxS hy
      rw [hGramSchmidtEqGramSchmidtBot, hy, sub_zero]
      exact hTrivSqZeroExt_5 x hx hxS
    | succ j =>
      rw [hGramSchmidtEq]
      have hvSImpl : ℝ ∙ v ≤ span ℝ (B '' Set.Iio j.succ) := (span_singleton_le_iff_mem _ _).2 (subset_span ⟨0, Fin.succ_pos j, hB0⟩)
      have hmapS : ∀ z ∈ span ℝ (B '' Set.Iio j.succ), toFunMapAdd_15 v z ∈ span ℝ (c' '' Set.Iio j) := by
        intro z hz
        have hz' := mem_map_of_mem (f := toFunMapAdd_15 v) hz
        rw [map_span] at hz'
        refine (span_le.2 ?_) hz'
        rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        cases k using Fin.cases with
        | zero => rw [hB0, valueEqZero_783 hv0Aux]; exact zero_mem _
        | succ k => rw [hBs, hliftSubsetSpan]; exact subset_span ⟨k, Fin.succ_lt_succ_iff.1 hk, rfl⟩
      have hpre : ∀ z, toFunMapAdd_15 v z ∈ span ℝ (c' '' Set.Iio j) → z ∈ span ℝ (B '' Set.Iio j.succ) := by
        intro z hz
        have hT : span ℝ (c' '' Set.Iio j) ≤ (span ℝ (B '' Set.Iio j.succ)).map (toFunMapAdd_15 v) := by
          rw [span_le]
          rintro _ ⟨k, hk, rfl⟩
          exact ⟨B k.succ, subset_span ⟨k.succ, Fin.succ_lt_succ_iff.2 hk, rfl⟩, by rw [hBs, hliftSubsetSpan]⟩
        obtain ⟨s, hs, htLeRk⟩ := hT hz
        have hz' : z = s - (s - toFunMapAdd_15 v s) + (z - toFunMapAdd_15 v z) := by rw [htLeRk]; abel
        rw [hz']
        exact add_mem (sub_mem hs (hvSImpl (subMembership_32 v s))) (hvSImpl (subMembership_32 v z))
      calc ‖gramSchmidt ℝ c' j‖ ≤ ‖toFunMapAdd_15 v x - toFunMapAdd_15 v y‖ := hGramSchmidt_2 j _ (hSpanEqBy x hx) (fun h => hxS (hpre x h)) _ (hmapS y hy)
        _ = ‖toFunMapAdd_15 v (x - y)‖ := by rw [map_sub]
        _ ≤ ‖x - y‖ := normBoundAux_60 hv0Aux _
end Arithmetic.AllDegreesForm
end

section -- P.M57109
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- 求出 ⟪gramSchmidt ℝ b n, b n⟫_ℝ 的等价表达式。 -/ private lemma gramSchmidtEq_2 {d : ℕ} (b : Fin d → E) (n : Fin d) :
    ⟪gramSchmidt ℝ b n, b n⟫_ℝ = ‖gramSchmidt ℝ b n‖ ^ 2 := by
  conv_lhs => rw [gramSchmidt_def'' ℝ b n]
  rw [inner_add_right, inner_sum, Finset.sum_eq_zero, add_zero, real_inner_self_eq_norm_sq]
  intro k hk
  rw [inner_smul_right, gramSchmidt_orthogonal ℝ b (Finset.mem_Iio.1 hk).ne', mul_zero]
/-- 改写后证明 ⟪gramSchmidtNormed ℝ b n, b j⟫_ℝ = 0。 -/ private lemma gramSchmidtNormedEqZero {d : ℕ} (b : Fin d → E) {j n : Fin d} (h : j < n) :
    ⟪gramSchmidtNormed ℝ b n, b j⟫_ℝ = 0 := by
  rw [gramSchmidtNormed, real_inner_smul_left, gramSchmidt_inv_triangular ℝ b h, mul_zero]
/-- 求出 ⟪gramSchmidtNormed ℝ b n, b n⟫_ℝ 的等价表达式。 -/ private lemma gramSchmidtNormedEqGramSchmidt_2 {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b) (n : Fin d) :
    ⟪gramSchmidtNormed ℝ b n, b n⟫_ℝ = ‖gramSchmidt ℝ b n‖ := by
  have h : ‖gramSchmidt ℝ b n‖ ≠ 0 := norm_ne_zero_iff.2 (gramSchmidt_ne_zero n hb)
  rw [gramSchmidtNormed, real_inner_smul_left, gramSchmidtEq_2, RCLike.ofReal_real_eq_id, id]
  field_simp
/-- 选取 y 使 y ≠ 0。 -/ theorem yNeSpan {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b) (i : Fin d) :
    ∃ y ∈ span ℝ (Set.range b), y ≠ 0 ∧ ArithAllDegreesFormCond_5 (span ℤ (Set.range b)) y ∧
      ‖y‖ ^ (d - i : ℕ) * ∏ k ∈ Finset.Ici i, ‖gramSchmidt ℝ b k‖ ≤ √(d - i : ℕ) ^ (d - i : ℕ) := by
  classical
  set m : ℕ := d - (i : ℕ) with hm
  have hm0 : 0 < m := by omega
  let emb : Fin m → Fin d := fun k => ⟨i + k, by omega⟩
  have hembAux : Function.Injective emb := fun a c h => by
    simp only [emb, Fin.mk.injEq] at h; exact Fin.ext (by omega)
  let e : Fin m → E := fun k => gramSchmidtNormed ℝ b (emb k)
  have hon : Orthonormal ℝ e := (gramSchmidtNormed_orthonormal hb).comp emb hembAux
  let P : ℝ := ∏ k, ‖gramSchmidt ℝ b (emb k)‖
  have hP : 0 < P := Finset.prod_pos fun k _ => norm_pos_iff.2 (gramSchmidt_ne_zero _ hb)
  have hprodA : ∏ k ∈ Finset.Ici i, ‖gramSchmidt ℝ b k‖ = P := by
    have hI : Finset.Ici i = Finset.univ.image emb := by
      ext k
      simp only [Finset.mem_Ici, Finset.mem_image, Finset.mem_univ, true_and, emb, Fin.ext_iff, Fin.le_def]
      constructor
      · intro h; exact ⟨⟨k - i, by omega⟩, by simp only; omega⟩
      · rintro ⟨a, ha⟩; omega
    rw [hI, Finset.prod_image fun a _ c _ h => hembAux h]
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j l => ⟪e l, b (emb j)⟫_ℝ
  have hdetA : A.det = P := by
    rw [Matrix.det_of_isLowerTriangular]
    · exact Finset.prod_congr rfl fun k _ => gramSchmidtNormedEqGramSchmidt_2 b hb (emb k)
    · intro j l hjl
      exact gramSchmidtNormedEqZero b (show emb j < emb l from by
        have : j < l := hjl
        simp only [emb, Fin.lt_def] at this ⊢; omega)
  have hMulNonneg_2 : IsUnit A.transpose.det := by rw [Matrix.det_transpose, hdetA]; exact hP.ne'.isUnit
  let W : Matrix (Fin m) (Fin m) ℝ := (A.transpose)⁻¹
  have hAMembership : W * A.transpose = 1 := Matrix.nonsing_inv_mul _ hMulNonneg_2
  have hMatrixGt_4 : |W.det| = P⁻¹ := by
    have h := congrArg Matrix.det hAMembership
    rw [Matrix.det_mul, Matrix.det_transpose, hdetA, Matrix.det_one] at h
    rw [eq_inv_of_mul_eq_one_left h, abs_of_pos (inv_pos.2 hP)]
  have hW : IsUnit W := (Matrix.isUnit_iff_isUnit_det W).2 (isUnit_iff_ne_zero.2 fun h0 => by
    rw [h0, abs_zero] at hMatrixGt_4; exact (inv_pos.2 hP).ne' hMatrixGt_4.symm)
  let v : Fin m → Fin m → ℝ := fun k l => W k l
  have hvAux : LinearIndependent ℝ v := Matrix.linearIndependent_rows_of_isUnit hW
  obtain ⟨x, hx, hx0, hLamEq_2⟩ := xNeMatrix m hm0 v hvAux
  have hvW : Matrix.of v = W := rfl
  rw [hvW, hMatrixGt_4] at hLamEq_2
  obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
  have hxn : ∀ l, x l = ∑ k, (n k : ℝ) * W k l := fun l => by
    rw [← hn, Finset.sum_apply]; simp [v, zsmul_eq_mul]
  refine ⟨∑ l, x l • e l, ?_, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    exact Submodule.smul_mem _ _ (span_mono (Set.image_subset_range _ _) (gramSchmidt_mem_span ℝ b le_rfl))
  · intro hy
    exact hx0 (funext fun l => by simpa using Fintype.linearIndependent_iff.1 hon.linearIndependent x hy l)
  · intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      by_cases hij : (i : ℕ) ≤ j
      · let j' : Fin m := ⟨j - i, by omega⟩
        have hj : emb j' = j := Fin.ext (by simp only [emb, j']; omega)
        refine ⟨n j', ?_⟩
        have hc : ∀ k, ∑ l, W k l * A j' l = if k = j' then 1 else 0 := fun k => by
          have := congrFun (congrFun hAMembership k) j'
          rw [Matrix.mul_apply, Matrix.one_apply] at this
          simpa [Matrix.transpose_apply] using this
        rw [sum_inner]
        simp_rw [real_inner_smul_left, hxn, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp_rw [mul_assoc, ← Finset.mul_sum]
        have hA : ∀ l, ⟪e l, b j⟫_ℝ = A j' l := fun l => by rw [← hj]; rfl
        simp_rw [hA, hc]
        simp
      · refine ⟨0, ?_⟩
        rw [sum_inner, Int.cast_zero]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [real_inner_smul_left, gramSchmidtNormedEqZero b (show j < emb l from by
          simp only [emb, Fin.lt_def]; omega), mul_zero]
    | zero => exact ⟨0, by simp⟩
    | add z w _ _ hz hw =>
      obtain ⟨a, ha⟩ := hz; obtain ⟨c, hc⟩ := hw
      exact ⟨a + c, by rw [inner_add_right, ha, hc]; push_cast; ring⟩
    | smul a z _ hz =>
      obtain ⟨c, hc⟩ := hz
      exact ⟨a * c, by rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hc]; push_cast; ring⟩
  · obtain ⟨l₀, -, hl₀⟩ := Finset.exists_max_image Finset.univ (fun l => |x l|)
      ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
    have hsq : ‖∑ l, x l • e l‖ ^ 2 ≤ (√m * |x l₀|) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hon.inner_sum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ l, (starRingEnd ℝ) (x l) * x l ≤ ∑ _l : Fin m, |x l₀| ^ 2 := Finset.sum_le_sum fun l _ => by
            rw [starRingEnd_apply, star_trivial, ← sq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hl₀ l (Finset.mem_univ _)) 2
        _ = m * |x l₀| ^ 2 := by simp
    have hle : ‖∑ l, x l • e l‖ ≤ √m * |x l₀| := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
    rw [hprodA]
    calc ‖∑ l, x l • e l‖ ^ m * P ≤ (√m * |x l₀|) ^ m * P := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle m) hP.le
      _ = √m ^ m * (|x l₀| ^ m * P) := by ring
      _ ≤ √m ^ m * (P⁻¹ * P) := by gcongr; exact hLamEq_2 l₀
      _ = √m ^ m := by rw [inv_mul_cancel₀ hP.ne', mul_one]
end Arithmetic.AllDegreesForm
end

section -- P.M88305
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule
section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- 改写后证明 ⟪gramSchmidt ℝ b i, z⟫_ℝ = 0。 -/ private lemma gramSchmidtEqZero {d : ℕ} (b : Fin d → E) (i : Fin d) {z : E}
    (hz : z ∈ span ℝ (b '' Set.Iio i)) : ⟪gramSchmidt ℝ b i, z⟫_ℝ = 0 := by
  rw [← span_gramSchmidt_Iio] at hz
  have hle : span ℝ (gramSchmidt ℝ b '' Set.Iio i) ≤ (ℝ ∙ gramSchmidt ℝ b i)ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2
      (gramSchmidt_orthogonal ℝ b (ne_of_gt hj))
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hz)
/-- 改写后证明左端元素属于 span ℝ (b '' Set.Iio i)。 -/ private lemma gramSchmidtFinMemSpan {d : ℕ} (b : Fin d → E) (i : Fin d) :
    b i - gramSchmidt ℝ b i ∈ span ℝ (b '' Set.Iio i) := by
  rw [← span_gramSchmidt_Iio, sub_eq_of_eq_add' (gramSchmidt_def'' ℝ b i)]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (subset_span ⟨j, ?_, rfl⟩)
  simpa using hj
/-- 构造满足范数条件的 x。 -/ private lemma spanLeUniv {d : ℕ} (b : Fin d → E) (k : ℕ) :
    ∀ y ∈ span ℝ (b '' {j : Fin d | (j : ℕ) < k}), ∃ x ∈ span ℤ (b '' {j : Fin d | (j : ℕ) < k}), ‖y - x‖ ^ 2 ≤ (∑ j ∈ Finset.univ.filter (fun j : Fin d => (j : ℕ) < k),
        ‖gramSchmidt ℝ b j‖ ^ 2) / 4 := by
  -- 对 k 作归纳，分别处理初始情形与归纳步骤。
  induction k with
  | zero =>
    intro y hy
    have hy0 : y = 0 := by simpa using hy
    exact ⟨0, zero_mem _, by simp [hy0]⟩
  | succ k ih =>
    by_cases hk : k < d
    · obtain ⟨i, hi⟩ : ∃ i : Fin d, (i : ℕ) = k := ⟨⟨k, hk⟩, rfl⟩
      have hsetAux : {j : Fin d | (j : ℕ) < k + 1} = insert i {j : Fin d | (j : ℕ) < k} := by
        ext j; simp [Fin.ext_iff, hi]; omega
      have hIioEq_2 : {j : Fin d | (j : ℕ) < k} = Set.Iio i := by
        ext j; simp [Fin.lt_def, hi]
      have hfin : Finset.univ.filter (fun j : Fin d => (j : ℕ) < k + 1) = insert i (Finset.univ.filter (fun j : Fin d => (j : ℕ) < k)) := by
        ext j; simp [Fin.ext_iff, hi]; omega
      have hnot : i ∉ Finset.univ.filter (fun j : Fin d => (j : ℕ) < k) := by simp [hi]
      intro y hy
      rw [hsetAux, Set.image_insert_eq, Submodule.mem_span_insert] at hy
      obtain ⟨a, w, hw, rfl⟩ := hy
      set v := gramSchmidt ℝ b i with hvAux
      set m := round a with hm
      have hbv : b i - v ∈ span ℝ (b '' {j : Fin d | (j : ℕ) < k}) := hIioEq_2 ▸ gramSchmidtFinMemSpan b i
      have hu : w + (a - m) • (b i - v) ∈ span ℝ (b '' {j : Fin d | (j : ℕ) < k}) := (add_mem) hw (smul_mem _ _ hbv)
      obtain ⟨x, hx, hle⟩ := ih _ hu
      refine ⟨m • b i + x, ?_, ?_⟩
      · rw [hsetAux, Set.image_insert_eq, Submodule.mem_span_insert]
        exact ⟨m, x, hx, rfl⟩
      · have hxR : x ∈ span ℝ (b '' {j : Fin d | (j : ℕ) < k}) := Submodule.span_le_restrictScalars ℤ ℝ _ hx
        have hYEq_2 : ⟪w + (a - m) • (b i - v) - x, (a - m) • v⟫_ℝ = 0 := by
          rw [real_inner_comm, real_inner_smul_left, hvAux, gramSchmidtEqZero b i (hIioEq_2 ▸ sub_mem hu hxR), mul_zero]
        have heq : a • b i + w - (m • b i + x) = (w + (a - m) • (b i - v) - x) + (a - m) • v := by
          rw [← Int.cast_smul_eq_zsmul ℝ m (b i)]
          module
        have ha : (a - m) ^ 2 ≤ 1 / 4 := by
          have h1 := abs_sub_round a
          rw [← hm] at h1
          nlinarith [abs_nonneg (a - m), sq_abs (a - m)]
        have hsq : |a - m| * ‖v‖ * (|a - m| * ‖v‖) = (a - m) ^ 2 * ‖v‖ ^ 2 := by
          rw [← sq_abs (a - m)]; ring
        rw [heq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_real hYEq_2, hfin, Finset.sum_insert hnot, norm_smul, Real.norm_eq_abs, hsq]
        nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg ‖v‖)]
    · have hsetAux : {j : Fin d | (j : ℕ) < k + 1} = {j : Fin d | (j : ℕ) < k} := by
        ext j; have := j.isLt; simp; omega
      have hfin : Finset.univ.filter (fun j : Fin d => (j : ℕ) < k + 1) = Finset.univ.filter (fun j : Fin d => (j : ℕ) < k) := by
        ext j; have := j.isLt; simp; omega
      rw [hsetAux, hfin]
      exact ih
end
/-- 利用外延性证明条件 NormedAddCommGroupInnerProduct_17。 -/ theorem univFilter_37 : NormedAddCommGroupInnerProduct_17 := by
  intro E _ _ d b _ y hy
  have hS : {j : Fin d | (j : ℕ) < d} = Set.univ := by ext j; simp
  have hF : Finset.univ.filter (fun j : Fin d => (j : ℕ) < d) = Finset.univ := by
    ext j; simp
  have h := spanLeUniv b d y (by rwa [hS, Set.image_univ])
  rwa [hS, Set.image_univ, hF] at h
end Arithmetic.AllDegreesForm
end

section -- P.M62473
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule
/-- 用反证法证明条件 NormedAddCommGroupInnerProduct_12。 -/ theorem isLtLeDef : NormedAddCommGroupInnerProduct_12 := by
  intro E _ _ d b ρ hb hLogLeZ_2 hρ i
  have hi : (i : ℕ) < d := i.isLt
  obtain ⟨j, hj⟩ : ∃ j : Fin d, (j : ℕ) = d - 1 := ⟨⟨d - 1, by omega⟩, rfl⟩
  have hij : i ≤ j := by rw [Fin.le_def]; omega
  have hm : (j : ℕ) - i + 1 = d - i := by omega
  have hIccEqIco : Finset.Icc i j = Finset.Ici i := by
    ext k
    have := k.isLt
    simp only [Finset.mem_Icc, Finset.mem_Ici, Fin.le_def]
    omega
  have icc_28 := gramSchmidtLeIcc b hb hLogLeZ_2 i j hij
  rw [hm, hIccEqIco] at icc_28
  obtain ⟨y, hyspan, hy0, hHyspan, hMaxBound_3⟩ := yNeSpan b hb i
  set m := d - (i : ℕ)
  set A := ‖gramSchmidt ℝ b i‖
  set P := ∏ k ∈ Finset.Ici i, ‖gramSchmidt ℝ b k‖
  have hmpos : 0 < m := by omega
  have hA : 0 ≤ A := norm_nonneg _
  have hY : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have key : (‖y‖ * A) ^ m ≤ (m : ℝ) ^ m := by
    calc (‖y‖ * A) ^ m = ‖y‖ ^ m * A ^ m := mul_pow _ _ _
      _ ≤ ‖y‖ ^ m * (√(m : ℝ) ^ m * P) := by gcongr
      _ = √(m : ℝ) ^ m * (‖y‖ ^ m * P) := by ring
      _ ≤ √(m : ℝ) ^ m * √(m : ℝ) ^ m := by gcongr
      _ = (m : ℝ) ^ m := by rw [← mul_pow, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hyA : ‖y‖ * A ≤ m := (pow_le_pow_iff_left₀ (by positivity) (by positivity) hmpos.ne').mp key
  have h1 := hρ y hyspan hy0 hHyspan
  have hDominantModulusEqLtOfLeOfNe : 0 < ρ := by
    by_contra h
    have := not_lt.mp h
    nlinarith
  have hmdImpl : (m : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d i
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc A ≤ A * (ρ * ‖y‖) := le_mul_of_one_le_right hA h1
    _ = ρ * (‖y‖ * A) := by ring
    _ ≤ ρ * m := by gcongr
    _ ≤ d * ρ := by nlinarith
end Arithmetic.AllDegreesForm
end

section -- P.M93240
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- 选取 u 使 ‖x - u‖ ≤ d * √d * ρ / 2。 -/ theorem spanLeMul {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b) (ρ : ℝ)
    (hρ : ∀ y ∈ span ℝ (Set.range b), y ≠ 0 → ArithAllDegreesFormCond_5 (span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖) :
    ∀ x ∈ span ℝ (Set.range b), ∃ u ∈ span ℤ (Set.range b), ‖x - u‖ ≤ d * √d * ρ / 2 := by
  intro x hx
  obtain ⟨b', hb', hSubmodEqLinearMap, hSubgroupBound⟩ := succNormBound E d b hb
  have hSpanEq_4 : span ℝ (Set.range b') = span ℝ (Set.range b) := by
    rw [← Submodule.span_span_of_tower ℤ ℝ (Set.range b'), hSubmodEqLinearMap, Submodule.span_span_of_tower]
  have hLamBd4 : ∀ y ∈ span ℝ (Set.range b'), y ≠ 0 → ArithAllDegreesFormCond_5 (span ℤ (Set.range b')) y → 1 ≤ ρ * ‖y‖ := by
    rw [hSpanEq_4, hSubmodEqLinearMap]
    exact hρ
  have hgs := isLtLeDef E d b' ρ hb' hSubgroupBound hLamBd4
  obtain ⟨u, hu, hxu⟩ := univFilter_37 E d b' hb' x (by rw [hSpanEq_4]; exact hx)
  refine ⟨u, by rw [← hSubmodEqLinearMap]; exact hu, ?_⟩
  have hc : 0 ≤ (d : ℝ) * ρ := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact (norm_nonneg _).trans (hgs ⟨0, hd⟩)
  have hsum : ∑ i, ‖gramSchmidt ℝ b' i‖ ^ 2 ≤ d * ((d : ℝ) * ρ) ^ 2 := by
    calc ∑ i, ‖gramSchmidt ℝ b' i‖ ^ 2 ≤ ∑ _i : Fin d, ((d : ℝ) * ρ) ^ 2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hgs i) 2
      _ = d * ((d : ℝ) * ρ) ^ 2 := by simp
  have hR : 0 ≤ (d : ℝ) * √d * ρ / 2 := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hc]
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero]
  have hsq : (√(d : ℝ)) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  calc ‖x - u‖ ^ 2 ≤ (∑ i, ‖gramSchmidt ℝ b' i‖ ^ 2) / 4 := hxu
    _ ≤ d * ((d : ℝ) * ρ) ^ 2 / 4 := by gcongr
    _ = ((d : ℝ) * √d * ρ / 2) ^ 2 := by rw [div_pow, mul_pow, mul_pow, mul_pow, hsq]; ring
end Arithmetic.AllDegreesForm
end

section -- P.M55605
namespace Arithmetic.AllDegreesForm
open Matrix
/-- 给出 |(P * Q) i j| 的上界。 -/ private lemma mulBoundAux_27 {m n o : Type} [Fintype n] {P : Matrix m n ℝ} {Q : Matrix n o ℝ} {c₁ c₂ : ℝ}
    (hP : ∀ i l, |P i l| ≤ c₁) (hQ : ∀ l j, |Q l j| ≤ c₂) (i : m) (j : o) :
    |(P * Q) i j| ≤ Fintype.card n * (c₁ * c₂) := by
  rw [Matrix.mul_apply]
  calc |∑ l, P i l * Q l j| ≤ ∑ l, |P i l * Q l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : n, c₁ * c₂ := by
        gcongr with l
        rw [abs_mul]
        exact mul_le_mul (hP i l) (hQ l j) (abs_nonneg _) ((abs_nonneg _).trans (hP i l))
    _ = Fintype.card n * (c₁ * c₂) := by simp
/-- 改写后证明 N.det = 1。 -/ private lemma detEqOne_4 {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ} (h : ArithAllDegreesFormCond_18 N) :
    N.det = 1 := by
  rw [det_of_isLowerTriangular N (fun i j hij => h.2 i j (by simpa using hij))]
  simp [h.1]
/-- 化简后得到关于U.map的断言。 -/ private lemma castAux_37 {d : ℕ} {U : Matrix (Fin d) (Fin d) ℤ} (h : ArithAllDegreesFormCond_18 U) :
    ArithAllDegreesFormCond_18 (U.map (Int.cast : ℤ → ℝ)) := ⟨fun i => by simp [h.1 i], fun i j hij => by simp [h.2 i j hij]⟩
/-- 证明关于矩阵的断言。 -/ private lemma matrixAux_611 {d : ℕ} : ArithAllDegreesFormCond_18 (1 : Matrix (Fin d) (Fin d) ℤ) :=
  ⟨fun i => one_apply_eq i, fun _ _ hij => one_apply_ne hij.ne⟩
/-- 选取 U 使 ArithAllDegreesFormCond_18 U。 -/ private lemma mulLePow_50 (k : ℕ) : ∀ d : ℕ, d ≤ 2 ^ k →
    ∀ N : Matrix (Fin d) (Fin d) ℝ, ArithAllDegreesFormCond_18 N → ∃ U : Matrix (Fin d) (Fin d) ℤ, ArithAllDegreesFormCond_18 U ∧
      ∀ i j, |(U.map (Int.cast : ℤ → ℝ) * N) i j| ≤ (d : ℝ) ^ k ∧
        |(U.map (Int.cast : ℤ → ℝ) * N)⁻¹ i j| ≤ (d : ℝ) ^ k := by
  -- 对 k 作归纳，分别处理初始情形与归纳步骤。
  induction k with
  | zero =>
    intro d hd N hN
    rcases Nat.eq_zero_or_pos d with rfl | hd0Aux
    · exact ⟨1, matrixAux_611, fun i => i.elim0⟩
    obtain rfl : d = 1 := by simp at hd; omega
    have hN1 : N = 1 := by
      ext i j
      rw [Subsingleton.elim i j, hN.1 j, one_apply_eq]
    subst hN1
    refine ⟨1, matrixAux_611, fun i j => ?_⟩
    rw [Subsingleton.elim i j]
    simp
  | succ k ih =>
    intro d hd N hN
    rcases Nat.eq_zero_or_pos d with rfl | hd0Aux
    · exact ⟨1, matrixAux_611, fun i => i.elim0⟩
    obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, d = a + b ∧ a ≤ 2 ^ k ∧ b ≤ 2 ^ k := by
      rw [pow_succ] at hd
      exact ⟨(d + 1) / 2, d / 2, by omega, by omega, by omega⟩
    obtain ⟨A, hAEqAdd⟩ : ∃ A : Matrix (Fin a) (Fin a) ℝ, A = N.submatrix (Fin.castAdd b) (Fin.castAdd b) := ⟨_, rfl⟩
    obtain ⟨B, hBdefA⟩ : ∃ B : Matrix (Fin b) (Fin b) ℝ, B = N.submatrix (Fin.natAdd a) (Fin.natAdd a) := ⟨_, rfl⟩
    obtain ⟨C, hCdef⟩ : ∃ C : Matrix (Fin b) (Fin a) ℝ, C = N.submatrix (Fin.natAdd a) (Fin.castAdd b) := ⟨_, rfl⟩
    have hA : ArithAllDegreesFormCond_18 A := by
      subst hAEqAdd
      exact ⟨fun i => hN.1 _, fun i j hij => hN.2 _ _ (by rw [Fin.lt_def] at hij ⊢; simpa using hij)⟩
    have hB : ArithAllDegreesFormCond_18 B := by
      subst hBdefA
      exact ⟨fun i => hN.1 _, fun i j hij => hN.2 _ _ (by rw [Fin.lt_def] at hij ⊢; simpa using hij)⟩
    have hNEqFromBlocks : N = (fromBlocks A 0 C B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      have h : fromBlocks A 0 C B = N.submatrix finSumFinEquiv finSumFinEquiv := by
        ext (p | p) (q | q)
        · simp [hAEqAdd]
        · have := p.isLt
          simp only [fromBlocks_apply₁₂, Matrix.zero_apply, submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
          exact (hN.2 _ _ (by rw [Fin.lt_def]; simp; omega)).symm
        · simp [hCdef]
        · simp [hBdefA]
      rw [h, submatrix_submatrix]
      simp
    obtain ⟨U₁, hU₁, hT₁⟩ := ih a ha A hA
    obtain ⟨U₂, hU₂, hT₂⟩ := ih b hb B hB
    obtain ⟨T₁, hCast_4⟩ : ∃ T, T = U₁.map (Int.cast : ℤ → ℝ) * A := ⟨_, rfl⟩
    obtain ⟨T₂, hCast_5⟩ : ∃ T, T = U₂.map (Int.cast : ℤ → ℝ) * B := ⟨_, rfl⟩
    rw [← hCast_4] at hT₁
    rw [← hCast_5] at hT₂
    have schemeAt_5 : IsUnit T₁.det := by
      rw [hCast_4, det_mul, detEqOne_4 (castAux_37 hU₁), detEqOne_4 hA]
      simp
    have schemeAt_6 : IsUnit T₂.det := by
      rw [hCast_5, det_mul, detEqOne_4 (castAux_37 hU₂), detEqOne_4 hB]
      simp
    obtain ⟨Y, hAlgebraMapEqAeval⟩ : ∃ Y, Y = U₂.map (Int.cast : ℤ → ℝ) * C * T₁⁻¹ := ⟨_, rfl⟩
    obtain ⟨W, hWdef⟩ : ∃ W : Matrix (Fin b) (Fin a) ℤ, W = Matrix.of fun i j => round (-Y i j) := ⟨_, rfl⟩
    obtain ⟨Z, space38⟩ : ∃ Z, Z = W.map (Int.cast : ℤ → ℝ) + Y := ⟨_, rfl⟩
    have hZImpl : ∀ i j, |Z i j| ≤ 1 := by
      intro i j
      have h := abs_sub_round (-Y i j)
      rw [abs_sub_comm] at h
      have h' : Z i j = (round (-Y i j) : ℝ) - -Y i j := by
        simp [space38, hWdef]
      rw [h']
      linarith
    obtain ⟨V, hVdef⟩ : ∃ V : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℤ, V = fromBlocks U₁ 0 (W * U₁) U₂ :=
      ⟨_, rfl⟩
    have hWU : (W * U₁).map (Int.cast : ℤ → ℝ) = W.map (Int.cast : ℤ → ℝ) * U₁.map (Int.cast : ℤ → ℝ) := by
      ext i j
      simp [Matrix.mul_apply]
    have hEvalLeSingle : W.map (Int.cast : ℤ → ℝ) * U₁.map (Int.cast : ℤ → ℝ) * A + U₂.map (Int.cast : ℤ → ℝ) * C = Z * T₁ := by
      rw [space38, Matrix.add_mul, hAlgebraMapEqAeval, Matrix.mul_assoc (U₂.map Int.cast * C), nonsing_inv_mul _ schemeAt_5, Matrix.mul_one, hCast_4, Matrix.mul_assoc]
    have hT : V.map (Int.cast : ℤ → ℝ) * fromBlocks A 0 C B = fromBlocks T₁ 0 (Z * T₁) T₂ := by
      rw [hVdef, fromBlocks_map, hWU, fromBlocks_multiply, hEvalLeSingle, hCast_4, hCast_5]
      simp
    obtain ⟨X, hAlgEqEval⟩ : ∃ X, X = fromBlocks T₁⁻¹ 0 (-(T₂⁻¹ * Z)) T₂⁻¹ := ⟨_, rfl⟩
    have hX : X * fromBlocks T₁ 0 (Z * T₁) T₂ = 1 := by
      rw [hAlgEqEval, fromBlocks_multiply, nonsing_inv_mul _ schemeAt_5, nonsing_inv_mul _ schemeAt_6, Matrix.neg_mul, Matrix.mul_assoc]
      simp
    have hd1Aux : (1 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast hd0Aux
    have hle : ∀ c : ℕ, c ≤ a + b → ((c : ℝ) ^ k ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) ∧ (Fintype.card (Fin c) : ℝ) * ((c : ℝ) ^ k * 1) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) ∧
        (Fintype.card (Fin c) : ℝ) * (1 * (c : ℝ) ^ k) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1)) := by
      intro c hc
      have hc' : (c : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast hc
      have hpowA : (c : ℝ) ^ (k + 1) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) := pow_le_pow_left₀ (by positivity) hc' _
      refine ⟨(pow_le_pow_left₀ (by positivity) hc' k).trans (pow_le_pow_right₀ hd1Aux (Nat.le_succ k)), ?_, ?_⟩
      · rw [Fintype.card_fin, mul_one, ← pow_succ']
        exact hpowA
      · rw [Fintype.card_fin, one_mul, ← pow_succ']
        exact hpowA
    obtain ⟨hla, hProdMemLa, hLeAddRight⟩ := hle a (Nat.le_add_right a b)
    obtain ⟨hlb, hLeAddLeft_2, hLeAddLeft⟩ := hle b (Nat.le_add_left b a)
    have hbound : ∀ x y, |fromBlocks T₁ 0 (Z * T₁) T₂ x y| ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) ∧
        |X x y| ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) := by
      rintro (p | p) (q | q)
      · exact ⟨(hT₁ p q).1.trans hla, by simpa [hAlgEqEval] using (hT₁ p q).2.trans hla⟩
      · simpa [hAlgEqEval] using (by positivity : (0 : ℝ) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1))
      · refine ⟨(mulBoundAux_27 hZImpl (fun l j => (hT₁ l j).1) p q).trans hLeAddRight, ?_⟩
        simp only [hAlgEqEval, fromBlocks_apply₂₁, Matrix.neg_apply, abs_neg]
        exact (mulBoundAux_27 (fun i l => (hT₂ i l).2) hZImpl p q).trans hLeAddLeft_2
      · exact ⟨(hT₂ p q).1.trans hlb, by simpa [hAlgEqEval] using (hT₂ p q).2.trans hlb⟩
    refine ⟨V.submatrix finSumFinEquiv.symm finSumFinEquiv.symm, ?_, fun i j => ?_⟩
    · have hdiag : ∀ x, V x x = 1 := by
        rintro (p | p)
        · simp [hVdef, hU₁.1 p]
        · simp [hVdef, hU₂.1 p]
      have hLogBd50 : ∀ x y, finSumFinEquiv x < finSumFinEquiv y → V x y = 0 := by
        rintro (p | p) (q | q) h <;> simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at h
        · simp [hVdef, hU₁.2 p q (Fin.lt_def.mpr h)]
        · simp [hVdef]
        · have := q.isLt
          omega
        · simp [hVdef, hU₂.2 p q (Fin.lt_def.mpr (by omega))]
      refine ⟨fun i => hdiag _, fun i j hij => hLogBd50 _ _ (by simpa using hij)⟩
    · rw [← submatrix_map, hNEqFromBlocks, submatrix_mul_equiv, hT, inv_submatrix_equiv, inv_eq_left_inv hX]
      exact hbound _ _
/-- 由 d 推出 MatrixCastCond_3。 -/ theorem clogLePowClog : MatrixCastCond_3 := fun d N hN =>
  mulLePow_50 (Nat.clog 2 d) d (Nat.le_pow_clog (by norm_num) d) N hN
end Arithmetic.AllDegreesForm
end

section -- P.M60595
namespace Arithmetic.AllDegreesForm
open InnerProductSpace Matrix
open scoped InnerProductSpace
/-- 改写后证明 N.det = 1。 -/ private lemma detEqOne_8 {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ} (h : ArithAllDegreesFormCond_18 N) :
    N.det = 1 := by
  rw [det_of_isLowerTriangular N (fun i j hij => h.2 i j (by simpa using hij))]
  simp [h.1]
/-- 选取 U 使 ArithAllDegreesFormCond_18 U。 -/ theorem clogBound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ} (b : Fin d → E)
    {G g : ℝ} (hg : 0 < g) (hG : ∀ k, ‖gramSchmidt ℝ b k‖ ≤ G)
    (hg' : ∀ k, g ≤ ‖gramSchmidt ℝ b k‖) : ∃ U : Matrix (Fin d) (Fin d) ℤ, ArithAllDegreesFormCond_18 U ∧
      (∀ i, ‖∑ j, (U i j : ℝ) • b j‖ ≤ d * (d : ℝ) ^ Nat.clog 2 d * G) ∧
      ∀ (c : Fin d → ℝ) i, |c i| ≤ d * (d : ℝ) ^ Nat.clog 2 d * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b j‖ / g := by
  classical
  have hexpAux := gramSchmidt_def'' ℝ b
  have hYEq_2 : ∀ k l : Fin d, k ≠ l → ⟪gramSchmidt ℝ b k, gramSchmidt ℝ b l⟫_ℝ = 0 := fun k l h => gramSchmidt_orthogonal ℝ b h
  obtain ⟨e, he⟩ : ∃ e, e = gramSchmidt ℝ b := ⟨_, rfl⟩
  simp only [← he] at hexpAux hYEq_2 hG hg'
  have hEPos : ∀ k, 0 < ‖e k‖ := fun k => hg.trans_le (hg' k)
  obtain ⟨N, hXEq_2⟩ : ∃ N : Matrix (Fin d) (Fin d) ℝ, N = Matrix.of fun i k =>
      if k = i then 1 else if k < i then ⟪e k, b i⟫_ℝ / ‖e k‖ ^ 2 else 0 := ⟨_, rfl⟩
  have hN : ArithAllDegreesFormCond_18 N := ⟨fun i => by simp [hXEq_2], fun i k hik => by simp [hXEq_2, hik.ne', not_lt.mpr hik.le]⟩
  have isIntAdj72 : ∀ i, b i = ∑ k, N i k • e k := by
    intro i
    have hsplit : ∀ k, N i k • e k = (if k = i then e k else 0) + (if k < i then (⟪e k, b i⟫_ℝ / ‖e k‖ ^ 2) • e k else 0) := by
      intro k
      rcases lt_trichotomy k i with h | rfl | h
      · simp [hXEq_2, h, h.ne]
      · simp [hXEq_2]
      · simp [hXEq_2, h.ne', not_lt.mpr h.le]
    conv_lhs => rw [hexpAux i]
    rw [Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.sum_filter]
    simp only [Finset.mem_univ, ite_true, RCLike.ofReal_real_eq_id, id]
    congr 2
    ext k
    simp
  obtain ⟨U, hU, hUbImpl⟩ := clogLePowClog d N hN
  obtain ⟨M, hMdefA⟩ : ∃ M, M = U.map (Int.cast : ℤ → ℝ) * N := ⟨_, rfl⟩
  rw [← hMdefA] at hUbImpl
  have hIsUnitEqIsUnitIffNeZero : IsUnit M.det := by
    rw [hMdefA, det_mul, detEqOne_8 hN, detEqOne_8 (⟨fun i => by simp [hU.1 i], fun i j hij => by simp [hU.2 i j hij]⟩ :
        ArithAllDegreesFormCond_18 (U.map (Int.cast : ℤ → ℝ)))]
    simp
  have mulLeAdd : ∀ i, ∑ j, (U i j : ℝ) • b j = ∑ k, M i k • e k := by
    intro i
    simp only [isIntAdj72, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul, hMdefA, Matrix.mul_apply]
    simp
  refine ⟨U, hU, fun i => ?_, fun c i => ?_⟩
  · rw [mulLeAdd i]
    calc ‖∑ k, M i k • e k‖ ≤ ∑ k, ‖M i k • e k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin d, (d : ℝ) ^ Nat.clog 2 d * G := by
        gcongr with k
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hUbImpl i k).1 (hG k) (norm_nonneg _) (by positivity)
      _ = d * (d : ℝ) ^ Nat.clog 2 d * G := by simp [mul_assoc]
  · simp only [mulLeAdd]
    obtain ⟨x, hxdef⟩ : ∃ x, x = ∑ k, c k • ∑ l, M k l • e l := ⟨_, rfl⟩
    rw [← hxdef]
    obtain ⟨t, htdef⟩ : ∃ t, t = c ᵥ* M := ⟨_, rfl⟩
    have hx : x = ∑ l, t l • e l := by
      rw [hxdef]
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_smul, htdef]
      simp [Matrix.vecMul, dotProduct]
    have ht : ∀ l, |t l| ≤ ‖x‖ / g := by
      intro l
      have hinner : ⟪e l, x⟫_ℝ = t l * ‖e l‖ ^ 2 := by
        rw [hx, inner_sum, Finset.sum_eq_single l]
        · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        · intro m _ hml
          rw [real_inner_smul_right, hYEq_2 l m (Ne.symm hml), mul_zero]
        · simp
      have h1 := abs_real_inner_le_norm (e l) x
      rw [hinner, abs_mul, abs_of_nonneg (sq_nonneg ‖e l‖)] at h1
      have h2 : |t l| * ‖e l‖ ≤ ‖x‖ := by
        have h3 : |t l| * ‖e l‖ * ‖e l‖ ≤ ‖x‖ * ‖e l‖ := by nlinarith
        exact le_of_mul_le_mul_right h3 (hEPos l)
      rw [le_div_iff₀ hg]
      exact (mul_le_mul_of_nonneg_left (hg' l) (abs_nonneg _)).trans h2
    have hc : c = t ᵥ* M⁻¹ := by
      rw [htdef, vecMul_vecMul, mul_nonsing_inv _ hIsUnitEqIsUnitIffNeZero, vecMul_one]
    rw [show c i = (t ᵥ* M⁻¹) i from congrFun hc i]
    calc |(t ᵥ* M⁻¹) i| ≤ ∑ l, |t l * M⁻¹ l i| := by
          simp only [Matrix.vecMul, dotProduct]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin d, ‖x‖ / g * (d : ℝ) ^ Nat.clog 2 d := by
        gcongr with l
        rw [abs_mul]
        exact mul_le_mul (ht l) (hUbImpl l i).2 (abs_nonneg _) (div_nonneg (norm_nonneg _) hg.le)
      _ = d * (d : ℝ) ^ Nat.clog 2 d * ‖x‖ / g := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
end Arithmetic.AllDegreesForm
end

section -- P.M57934
namespace Arithmetic.AllDegreesForm
open Module Submodule
/-- 改写后证明 U.det = 1。 -/ private theorem detEqOneOfIntegralBasis {d : ℕ} {U : Matrix (Fin d) (Fin d) ℤ} (hU : ArithAllDegreesFormCond_18 U) :
    U.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular U fun i j hij => hU.2 i j (OrderDual.toDual_lt_toDual.mp hij)]
  simp [hU.1]
/-- 由双向不等式得到左端表达式等于 span ℤ (Set.range b)。 -/ private theorem spanEq_119 {E : Type} [AddCommGroup E] [Module ℝ E] {d : ℕ} (b : Fin d → E)
    {U : Matrix (Fin d) (Fin d) ℤ} (hU : ArithAllDegreesFormCond_18 U) : span ℤ (Set.range fun i => ∑ j, (U i j : ℝ) • b j) = span ℤ (Set.range b) := by
  have mulLeAdd : ∀ i, ∑ j, (U i j : ℝ) • b j = ∑ j, U i j • b j := fun i => by
    simp only [Int.cast_smul_eq_zsmul]
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe]
    beta_reduce
    rw [mulLeAdd]
    exact sum_mem fun j _ => zsmul_mem (subset_span (Set.mem_range_self j)) _
  · rw [span_le]
    rintro _ ⟨k, rfl⟩
    have hV : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U (by rw [detEqOneOfIntegralBasis hU]; exact isUnit_one)
    have hk : b k = ∑ i, U⁻¹ k i • ∑ j, (U i j : ℝ) • b j := by
      simp_rw [mulLeAdd, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, hV, Matrix.one_apply, ite_smul, one_smul, zero_smul]
      simp
    rw [hk]
    exact sum_mem fun i _ => zsmul_mem (subset_span (Set.mem_range_self i)) _
/-- 选取 ω 使 ψ (ω i) = ∑ j, (U i j : ℝ) • b j。 -/ theorem sumEq_54 {M E ι : Type} [AddCommGroup M] [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (ψ : M →+ E) (hψ : Function.Injective ψ) (v : Module.Basis ι ℤ M) (b : Fin d → E) (hb : LinearIndependent ℝ b)
    (hspanA : Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range (ψ ∘ v)))
    (U : Matrix (Fin d) (Fin d) ℤ) (hU : ArithAllDegreesFormCond_18 U) : ∃ ω : Module.Basis (Fin d) ℤ M, ∀ i, ψ (ω i) = ∑ j, (U i j : ℝ) • b j := by
  set r : Fin d → E := fun i => ∑ j, (U i j : ℝ) • b j
  have hsr : span ℤ (Set.range r) = span ℤ (Set.range b) := spanEq_119 b hU
  have hrR : LinearIndependent ℝ r := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    have h1 : span ℝ (Set.range r) = span ℝ (Set.range b) := by
      rw [← span_span_of_tower ℤ ℝ (Set.range r), hsr, span_span_of_tower]
    rw [Set.finrank, h1]
    exact (finrank_span_eq_card hb).symm
  have realAux_42 : LinearIndependent ℤ r := hrR.restrict_scalars' ℤ
  let f : M →ₗ[ℤ] E := ψ.toIntLinearMap
  have hrange : LinearMap.range f = span ℤ (Set.range r) := by
    rw [hsr, hspanA, LinearMap.range_eq_map, ← v.span_eq, Submodule.map_span, ← Set.range_comp]
    rfl
  let e : M ≃ₗ[ℤ] span ℤ (Set.range r) := (LinearEquiv.ofInjective f hψ).trans (LinearEquiv.ofEq _ _ hrange)
  refine ⟨(Basis.span realAux_42).map e.symm, fun i => ?_⟩
  have key : ∀ y, ((e y : span ℤ (Set.range r)) : E) = ψ y := fun y => rfl
  rw [Basis.map_apply, ← key, e.apply_symm_apply, Basis.coe_span_apply]
end Arithmetic.AllDegreesForm
end

section -- P.M46991
namespace Arithmetic.AllDegreesForm.BoundedDegree
open NumberField Module AbcStatement
/-- 对数根基的系数为 1+1/(t+1)。二层幂塔乘以根判别式对数与次数对数幂之和，给出余项。 -/ def InequalityFixedDegree : Prop := ∀ (t : ℕ) (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  ht x ≤ (1 + 1 / ((t : ℝ) + 1)) * logarithmicRadical x + (tower 2 (2 ^ 16 * (t + 2)) : ℕ) *
    (Real.log |(discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ 2 ^ (2 ^ 13 * (t + 2)))
end Arithmetic.AllDegreesForm.BoundedDegree
end

section -- P.M51186
namespace Arithmetic.Flat
open NumberField Module
/-- 高度由三项控制。A 乘以对数根基，B 乘以对数根判别式，次数项为 C 乘以 1+log d 的 E 次幂，其中 d 为域次数。 -/
def AllFieldsAt (A B : ℝ) (C E : ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  AbcStatement.ht x ≤ A * AbcStatement.logarithmicRadical x + B * (Real.log |(discr F : ℝ)| / finrank ℚ F) + C * (1 + Real.log (finrank ℚ F)) ^ E
/-- 对每个自然数 t，前两项取共同系数 2+1/(t+1)。次数项的系数可依赖 t，指数固定。 -/ def SlopeTwoWith (C : ℕ → ℕ) (E : ℕ) : Prop := ∀ t : ℕ, AllFieldsAt (2 + 1 / (t + 1)) (2 + 1 / (t + 1)) (C t) E
/-- 斜率趋于一时，判别式系数和次数项的两个参数均可随 t 变化。 -/ def SlopeOneWith (B C E : ℕ → ℕ) : Prop := ∀ t : ℕ, AllFieldsAt (1 + 1 / (t + 1)) (B t) (C t) (E t)
end Arithmetic.Flat
end

section -- P.M90145
namespace Arithmetic.Flat
/-- 斜率二的次数项取系数 2^((4096(t+1))^864)，指数 2^60。两者均与所选数域及其元素无关。 -/ def SlopeTwoExplicit : Prop := SlopeTwoWith (fun t => 2 ^ (4096 * (t + 1)) ^ 864) (2 ^ 60)
/-- 记录同一原始陈述中斜率趋于一的另一分支及其独立常数。 -/ def SlopeOneExplicit : Prop :=
  SlopeOneWith (fun t => 2 ^ (2 ^ 13 * (t + 2))) (fun t => 2 ^ 2 ^ (2 ^ 16 * (t + 2))) fun t => 2 ^ (2 ^ 13 * (t + 2))
end Arithmetic.Flat
end
