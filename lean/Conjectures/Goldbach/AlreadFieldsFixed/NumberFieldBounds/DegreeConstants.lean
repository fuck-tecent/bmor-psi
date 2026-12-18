import Mathlib
import Conjectures.Goldbach.AlreadRationalRadical.ModularDegreeReduction
import Conjectures.Goldbach.AlreadRationalRadical.EliminationParameterBounds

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

/-! 在闵可夫斯基空间中控制分母，并把数域次数和判别式的贡献分开估计。 借助阿廷–哈塞指数的整性，在截断维特向量上处理加法与乘法的转换。 分解整数环中的三元组，用局部高度和范数比较根基与高度。 -/

/- P.M19226 -/
section
namespace APF.PPM.WCP.VarPderivCTheory
open Polynomial

section saturation
variable {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M]

def inrBd (W : Submodule A M) : Submodule A M :=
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

theorem iLeInrBound (W : Submodule A M) : W ≤ inrBd W := fun x hx => ⟨1, one_ne_zero, by simpa using hx⟩

theorem xMemInrBound {W : Submodule A M} {a : A} {x : M} (ha : a ≠ 0) (h : a • x ∈ inrBd W) : x ∈ inrBd W := by
  obtain ⟨b, hb, hx⟩ := h
  exact ⟨b * a, mul_ne_zero hb ha, by rwa [mul_smul]⟩

/-- 构造满足子模条件的 m。 -/
theorem inrBoundMembership {n : ℕ} (v : ℕ → M) (h : ¬ LinearIndependent A fun i : Fin n => v i) :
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

/-- 用归纳法证明子模的归属条件。 -/
theorem powMemInrBound (T : M →+ M) (hT : ∀ a : A, ∃ b : A, ∀ x, T (a • x) = a • T x + b • x) {x : M} {m : ℕ}
    (hm : T^[m] x ∈ inrBd (Submodule.span A (Set.range fun i : Fin m => T^[i] x))) (k : ℕ) :
    T^[k] x ∈ inrBd (Submodule.span A (Set.range fun i : Fin m => T^[i] x)) := by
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

theorem nLeM {m n : ℕ} {v : Fin m → M} {w : Fin n → M} (hw : LinearIndependent A w)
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

structure ConstSaturation (T : A[X] →+ A[X]) : Prop where
  mul : ∀ f g, T (f * g) = f * T g + g * T f
  const : ∀ a, ∃ b, T (C a) = C b
  var : ∃ c, T X = C c

variable {T : A[X] →+ A[X]}

theorem ConstSaturation.smul (h : ConstSaturation T) (a : A) : ∃ b : A, ∀ f, T (a • f) = a • T f + b • f := by
  obtain ⟨b, hb⟩ := h.const a
  exact ⟨b, fun f => by rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, h.mul, hb, mul_comm f]⟩

theorem ConstSaturation.natDegreeLeK (h : ConstSaturation T) (k : ℕ) : (T (X ^ k)).natDegree ≤ k := by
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

theorem ConstSaturation.minpolyBd (h : ConstSaturation T) (f : A[X]) : (T f).natDegree ≤ f.natDegree := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' : k ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  obtain ⟨b, hb⟩ := h.smul (f.coeff k)
  rw [← smul_eq_C_mul, hb]
  refine natDegree_add_le_of_degree_le ?_ ?_
  · exact (natDegree_smul_le _ _).trans ((h.natDegreeLeK k).trans hk')
  · exact (natDegree_smul_le _ _).trans ((natDegree_X_pow_le k).trans hk')

theorem ConstSaturation.natDegreeBound_6 (h : ConstSaturation T) (f : A[X]) (i : ℕ) : (T^[i] f).natDegree ≤ f.natDegree := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact (h.minpolyBd _).trans ih

theorem sumEqMonom {d : ℕ} {v : Fin (d + 1) → A[X]} (hvAux : ∀ i, (v i).natDegree ≤ d) (g : Fin (d + 1) → A) :
    ∑ i, g i • v i =
      ∑ k : Fin (d + 1), monomial k (Matrix.vecMul g (Matrix.of fun i k : Fin (d + 1) => (v i).coeff k) k) := by
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [(v i).as_sum_range' (d + 1) (Nat.lt_succ_of_le (hvAux i)), Finset.sum_range, Finset.smul_sum]
  simp [smul_monomial]

theorem matrixEqSum_11 {d : ℕ} {v : Fin (d + 1) → A[X]} (hvAux : ∀ i, (v i).natDegree ≤ d) :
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

/-- 用归纳法证明多项式次数的等式。 -/
theorem linearIndependentGtDerivative {f : A[X]} (hf : f ≠ 0) (hp : f.natDegree < p) :
    LinearIndependent A fun i : Fin (f.natDegree + 1) => derivative^[i] f := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  induction i using Fin.strong_induction_on with
  | _ i ih =>
  have hi : (i : ℕ) ≤ f.natDegree := Nat.lt_succ_iff.1 i.2
  have h := congrArg (fun q : A[X] => q.coeff (f.natDegree - i)) hg
  simp only [finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, coeff_zero, coeff_iterate_derivative] at h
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

theorem ConstSaturation.linearIndependentGtPow (h : ConstSaturation T) (hT : ∀ f, T^[p] f = derivative f) {f : A[X]} (hf : f ≠ 0)
    (hp : f.natDegree < p) : LinearIndependent A fun i : Fin (f.natDegree + 1) => T^[i] f := by
  by_contra hDepPos_3
  obtain ⟨m, hm, hvAux⟩ := inrBoundMembership (fun i => T^[i] f) hDepPos_3
  have hd : (T^[p] : A[X] → A[X]) = derivative := funext hT
  refine absurd (nLeM (v := fun i : Fin m => T^[i] f) (linearIndependentGtDerivative hf hp) fun i => ?_)
    (not_le.2 hm)
  rw [← hd, ← Function.iterate_mul]
  exact powMemInrBound T h.smul hvAux _

theorem ConstSaturation.matNeZero4 (h : ConstSaturation T) (hT : ∀ f, T^[p] f = derivative f) {f : A[X]} (hf : f ≠ 0)
    (hp : f.natDegree < p) :
    (Matrix.of fun i k : Fin (f.natDegree + 1) => (T^[i] f).coeff k).det ≠ 0 := by
  intro h0
  obtain ⟨g, hg, hGLeM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hg (funext (Fintype.linearIndependent_iff.1 (h.linearIndependentGtPow hT hf hp) g ?_))
  rw [sumEqMonom fun i => h.natDegreeBound_6 f i, hGLeM]
  simp
end polynomial

end APF.PPM.WCP.VarPderivCTheory
end

/- P.M07174 -/
section
open UniqueFactorizationMonoid

namespace APF

def RationalAbcWithUnspecifiedConstant : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε)

end APF
end

/- P.M71087 -/
section
section

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

/-- 自然数形式的 abc 猜想允许常数 K 随正实数 ε 变化。 -/
def QualitativeNaturalAbc : Prop := ∀ ε > 0, ∃ K, NaturalInequalityAt ε K

/-- 取 ε 为 1/(n+1)，要求自然数形式中的常数可由 n 算出。 -/
def ComputableNaturalAbc : Prop := ∃ K : ℕ → ℕ, Computable K ∧ ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (K n)

variable {F : Type} [Field F] [NumberField F]

/-- 把所有位处的对数高度之和除以域次数，得到绝对对数高度。 -/
noncomputable def ht (x : F) : ℝ := logHeight₁ x / finrank ℚ F

/-- 当 x 或 x−1 在某素位的赋值不为一时，计入该素理想的对数范数，最后除以域次数。 -/
noncomputable def logarithmicRadical (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

/-- 固定次数 d 和系数 1+ε，允许误差随绝对判别式的对数线性增长。 -/
def RelativeAt (d : ℕ) (ε A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * logarithmicRadical x + A * (1 + log |(discr F : ℝ)|)

/-- 固定 ε，每个次数 d 选一个常数 A，统一控制该次数的所有数域。 -/
def RelativeInequalityAllDegreesAt (ε : ℝ) : Prop := ∀ d, ∃ A, RelativeAt d ε A

/-- 要求每个正实数 ε 都给出逐次数的相对 abc 不等式。 -/
def Uniform : Prop := ∀ ε > 0, RelativeInequalityAllDegreesAt ε

/-- 令 ε 为 1/(n+1)，要求误差系数可由次数 d 和参数 n 共同算出。 -/
def ComputableRelativeAbc : Prop := ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ d n : ℕ, RelativeAt d (1 / (n + 1)) (A d n)

/-- 选定一个与次数无关的 ε，要求误差系数可由次数 d 算出。 -/
def ComputableRelativeAbcFixedExponent : Prop := ∃ (ε : ℝ) (A : ℕ → ℕ), Computable A ∧ ∀ d, RelativeAt d ε (A d)

end AbcStatement
end
end

/- P.M24050 -/
section
section

namespace AbcStatement

open NumberField Real Module

def SharpInequalityAt (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * (logarithmicRadical x + log |(discr F : ℝ)| / d) + C

def SharpInequalityAtCond : Prop := ∀ ε > 0, ∀ d, ∃ C, SharpInequalityAt d ε C

def ComputableSharpInequalityAtCond : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ d n : ℕ,
    SharpInequalityAt d (1 / (n + 1)) (C d n)

end AbcStatement
end
end

/- P.M26075 -/
section
section

namespace AbcStatement

def NaturalAbcWithCoarseTower : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 10 (2 ^ 15 * (n + 2)) : ℕ)

def RelativeAbcWithCoarseTower : Prop := ∀ d n : ℕ, RelativeAt d (1 / (n + 1)) (tower 9 (2 ^ (d + 14) * (n + 2)) : ℕ)

end AbcStatement
end
end

/- P.M43372 -/
section
namespace Arithmetic.AllDegreesForm.BoundedDegree
open NumberField Module AbcStatement

/-- 把所有数域上的高度界写成具有三层幂塔系数的形式。 -/
def NumFieldLogarithmicRadical_3 : Prop := ∀ (t : ℕ) (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  ht x ≤ (1 + 1 / ((t : ℝ) + 1)) * logarithmicRadical x + (tower 3 (2 ^ 13 * (t + 2)) : ℕ) *
    (Real.log |(discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ tower 2 (2 ^ 11 * (t + 2)))

end Arithmetic.AllDegreesForm.BoundedDegree
end

/- P.M57941 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField IsDedekindDomain Module

/-- 以域次数除绝对判别式的对数，得到根判别式的对数。 -/
def logRootDiscr (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

/-- 用同一个参数控制对数次数项的指数和总系数。 -/
def sizeMvPoly (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  B * ((1 + Real.log (finrank ℚ F)) ^ B + logRootDiscr F)

/-- 要求同一个常数函数对每个域次数都给出相对不等式。 -/
def AbcStatementRelativeInequalityAt_4 (A : ℕ → ℕ) : Prop := ∀ n d : ℕ, AbcStatement.RelativeAt d (1 / (n + 1)) (A n)

/-- 在二元型取值的整赋值低于坐标阈值的素位求对数范数和，再按域次数归一化。 -/
def heightOneSpectrumIntVal_2 {F : Type} [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : v.intValuation (MvPolynomial.eval ![a, b] G) < max (v.intValuation a)
        (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end Arithmetic.AllDegreesForm
end
end

/- P.M83699 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
open scoped nonZeroDivisors InnerProductSpace

def ArithAllDegreesFormCond_5 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : Submodule ℤ E)
    (y : E) : Prop :=
  ∀ x ∈ L, ∃ m : ℤ, ⟪y, x⟫_ℝ = m

def NormedAddCommGroupInnerProduct_8 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), 0 < d →
      LinearIndependent ℝ b →
    ∃ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 ∧ ‖x‖ ^ d ≤ √d ^ d * ∏ i,
        ‖InnerProductSpace.gramSchmidt ℝ b i‖

def SubmodSpanCond_26 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}
    (b : Fin d → E) : Prop :=
  ∀ i, ∀ x ∈ Submodule.span ℤ (Set.range b), x ∉ Submodule.span ℝ (b '' Set.Iio i) →
    ∀ y ∈ Submodule.span ℝ (b '' Set.Iio i), ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ ‖x - y‖

def NormedAddCommGroupInnerProduct_11 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E),
      LinearIndependent ℝ b →
    ∃ b' : Fin d → E, LinearIndependent ℝ b' ∧ Submodule.span ℤ (Set.range b') =
        Submodule.span ℤ (Set.range b) ∧
      SubmodSpanCond_26 b'

def NormedAddCommGroupInnerProduct_12 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E) (ρ : ℝ),
      LinearIndependent ℝ b →
    SubmodSpanCond_26 b → (∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 →
      ArithAllDegreesFormCond_5 (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖) →
    ∀ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ d * ρ

def NormedAddCommGroupInnerProduct_10 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E),
      LinearIndependent ℝ b →
    SubmodSpanCond_26 b → ∀ i j, i ≤ j → ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤
      Real.exp (Real.log d * (1 + Real.log d / 2)) * ‖InnerProductSpace.gramSchmidt ℝ b j‖

def NormedAddCommGroupInnerProduct_17 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E),
      LinearIndependent ℝ b →
    ∀ y ∈ Submodule.span ℝ (Set.range b), ∃ x ∈ Submodule.span ℤ (Set.range b),
      ‖y - x‖ ^ 2 ≤ (∑ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ^ 2) / 4

def ArithAllDegreesFormCond_18 {R : Type} [Zero R] [One R] {d : ℕ} (N : Matrix (Fin d) (Fin d) R) : Prop :=
  (∀ i, N i i = 1) ∧ ∀ i j, i < j → N i j = 0

def MatrixCastCond_3 : Prop :=
  ∀ (d : ℕ) (N : Matrix (Fin d) (Fin d) ℝ), ArithAllDegreesFormCond_18 N → ∃ U : Matrix (Fin d) (Fin d) ℤ,
      ArithAllDegreesFormCond_18 U ∧
    ∀ i j, |(U.map (Int.cast : ℤ → ℝ) * N) i j| ≤ (d : ℝ) ^ Nat.clog 2 d ∧
      |(U.map (Int.cast : ℤ → ℝ) * N)⁻¹ i j| ≤ (d : ℝ) ^ Nat.clog 2 d

section Field
variable (F : Type) [Field F] [NumberField F]

def finrankExp : ℝ := 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F)

def expLog : ℝ := Real.exp (4 * (1 + Real.log (finrank ℚ F)) ^ 2)

structure BasisFinrankHouseGramSchmidtData (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) : Prop where
  normLeHeight : ∀ j, house ((ω j : 𝓞 F) : F) ≤ expLog F * Real.exp (logRootDiscr F)
  hReprLeExpLog : ∀ (a : 𝓞 F) i, |(ω.repr a i : ℝ)| ≤ expLog F * house (a : F)
end Field

def NumFieldFractionalIdealCond_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ),
      I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult → ∀ x : mixedEmbedding.mixedSpace F,
        ∃ u ∈ I,
      ∀ w, mixedEmbedding.normAtPlace w (x - mixedEmbedding F u) ≤ finrankExp F * N w

def NumFieldFractionalIdealCond : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ),
      I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, finrankExp F * N w ≤ w u ∧ w u ≤ 3 * finrankExp F * N w

def NumFieldInfinitePlaceCond : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 →
    ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ finrankExp F * w (u : F)

def NumFieldCond_13 : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ ω, BasisFinrankHouseGramSchmidtData F ω

def phaseAux {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (I J : Finset (Fin r)) : R :=
  if I ⊆ J then ∏ i ∈ J \ I, s i else 0

abbrev CardCarrier_2 (n r : ℕ) : Type := {I : Finset (Fin r) // 1 ≤ I.card ∧ I.card < n}

end Arithmetic.AllDegreesForm
end
end

/- P.M51471 -/
section
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma valueEqZero_685 {s : Set E} {v x : E} (hx : x ∈ span ℝ s)
    (h : ∀ y ∈ s, ⟪y, v⟫_ℝ = 0) : ⟪x, v⟫_ℝ = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
  | smul a y _ hy => rw [real_inner_smul_left, hy, mul_zero]

private lemma gramSchmidtMemSpan {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    [WellFoundedLT ι] (f : ι → E) (n : ι) :
    f n - gramSchmidt ℝ f n ∈ span ℝ (f '' Set.Iio n) := by
  rw [← span_gramSchmidt_Iio ℝ f n]
  nth_rw 1 [gramSchmidt_def'' ℝ f n]
  rw [add_sub_cancel_left]
  exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
    (subset_span (Set.mem_image_of_mem _ (Finset.mem_Iio.1 hk)))

private lemma gramSchmidtEqV {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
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
    rw [inner_sub_right, valueEqZero_685 hd hg, valueEqZero_685 hd h₂,
      sub_zero]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

/-- 求出 gramSchmidt ℝ b i.succ 的等价表达式。 -/
theorem gramSchmidtEq {d : ℕ} (b : Fin (d + 1) → E) (i : Fin d) :
    gramSchmidt ℝ b i.succ = gramSchmidt ℝ
        (fun j : Fin d => b j.succ - (⟪b 0, b j.succ⟫_ℝ / ‖b 0‖ ^ 2) • b 0) i := by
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

namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 选取 v 使 v ≠ 0。 -/
theorem normBoundAux_52 {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b)
    (hd : 0 < d) :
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
    have h1 : ‖(fun i => (c i : ℝ))‖ ≤ K * ‖f (fun i => (c i : ℝ))‖ :=
      ZeroHomClass.bound_of_antilipschitz f hK _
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

namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 分情况证明 E, LinearIndependent ℝ b' 等条件。 -/
theorem linearIndependentEqSpan_2 {d : ℕ} (b : Fin (d + 1) → E) (hb : LinearIndependent ℝ b) (v : E)
    (hvAux : v ∈ span ℤ (Set.range b)) (hprim : ∀ t : ℝ, t • v ∈ span ℤ (Set.range b) → ∃ m : ℤ,
             t = m) :
    ∃ b' : Fin (d + 1) → E, LinearIndependent ℝ b' ∧ span ℤ (Set.range b') = span ℤ (Set.range b) ∧
        b' 0 = v := by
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
    obtain ⟨m, hm⟩ := hprim (u : ℝ)⁻¹ (by
        rw [hvu, smul_smul, inv_mul_cancel₀ hu0, one_smul]; exact (bM j).2)
    have h1 : (u : ℝ) * m = 1 := by rw [← hm, mul_inv_cancel₀ hu0]
    have h1Impl : u * m = 1 := by exact_mod_cast h1
    exact ⟨⟨u, m, h1Impl, by rw [mul_comm]; exact h1Impl⟩, rfl⟩
  let b'' := (bM.reindex (Equiv.swap 0 j)).isUnitSMul (w := fun i => if i = 0 then u else 1)
    (fun i => by by_cases h : i = 0 <;> simp [h, hunit])
  have hspanA : span ℤ (Set.range fun i => (b'' i : E)) = span ℤ (Set.range b) := by
    rw [Set.range_comp' Subtype.val b'',
      show Subtype.val '' Set.range b'' = (span ℤ (Set.range b)).subtype '' Set.range b'' from rfl,
      Submodule.span_image, b''.span_eq, Submodule.map_top, Submodule.range_subtype]
  refine ⟨fun i => (b'' i : E), ?_, ?_, ?_⟩
  · rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← span_span_of_tower ℤ, hspanA,
      span_span_of_tower, finrank_span_eq_card hb]
  · exact hspanA
  · simp only [b'', Basis.isUnitSMul_apply, Basis.reindex_apply, Equiv.symm_swap,
        Equiv.swap_apply_left,
      ↓reduceIte]
    rw [hvu, Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ]

end Arithmetic.AllDegreesForm

namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def toFunMapAdd_15 (v : E) : E →ₗ[ℝ] E where
  toFun x := x - (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v
  map_add' x y := by simp only [inner_add_right, add_div, add_smul]; abel
  map_smul' r x := by simp only [inner_smul_right, mul_div_assoc, mul_smul, smul_sub,
                        RingHom.id_apply]

private theorem normEq_54 (v x : E) : toFunMapAdd_15 v x = x - (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v := rfl

private theorem valueEqZero_644 {v : E} (hvAux : v ≠ 0) (x : E) : ⟪v, toFunMapAdd_15 v x⟫_ℝ = 0 := by
  have : ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [normEq_54, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ this, sub_self]

private theorem valueEqZero_783 {v : E} (hvAux : v ≠ 0) : toFunMapAdd_15 v v = 0 := by
  have : ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [normEq_54, real_inner_self_eq_norm_sq, div_self this, one_smul, sub_self]

private theorem subMembership_32 (v x : E) : x - toFunMapAdd_15 v x ∈ ℝ ∙ v := by
  rw [normEq_54, sub_sub_cancel]
  exact mem_span_singleton.2 ⟨_, rfl⟩

private theorem normBoundAux_60 {v : E} (hvAux : v ≠ 0) (x : E) : ‖toFunMapAdd_15 v x‖ ≤ ‖x‖ := by
  have h0 : ⟪toFunMapAdd_15 v x, (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v⟫_ℝ = 0 := by
    rw [inner_smul_right, real_inner_comm v (toFunMapAdd_15 v x), valueEqZero_644 hvAux, mul_zero]
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  rw [normEq_54, sub_add_cancel, ← normEq_54] at h2
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, pow_two, pow_two]
  nlinarith [mul_self_nonneg ‖(⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v‖]

/-- 用归纳法证明条件 NormedAddCommGroupInnerProduct_11。 -/
theorem succNormBound : NormedAddCommGroupInnerProduct_11 := by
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
      simp only [Fin.cons_zero, Fin.cons_succ, hMaxEqLeMaxRight, normEq_54, smul_sub,
          Finset.sum_sub_distrib,
        Finset.sum_smul, mul_smul, neg_smul]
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
    have hlift : ∀ y ∈ span ℤ (Set.range fun j : Fin d => toFunMapAdd_15 v (b' j.succ)),
        ∃ l ∈ span ℤ (Set.range b'), toFunMapAdd_15 v l = y := by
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
        have hy : x - ∑ j, n j • l j ∈ span ℤ (Set.range b') :=
          sub_mem hx (sum_mem fun j _ => smul_mem _ _ (hAlgebraMapEqLL j))
        have hy0 : toFunMapAdd_15 v (x - ∑ j, n j • l j) = 0 := by
          simp only [map_sub, map_sum, map_zsmul, hliftSubsetSpan, hn, sub_self]
        have hyv : x - ∑ j, n j • l j = (⟪v, x - ∑ j, n j • l j⟫_ℝ / ‖v‖ ^ 2) • v :=
          sub_eq_zero.1 (by rw [← normEq_54]; exact hy0)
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
      have hvSImpl : ℝ ∙ v ≤ span ℝ (B '' Set.Iio j.succ) :=
        (span_singleton_le_iff_mem _ _).2 (subset_span ⟨0, Fin.succ_pos j, hB0⟩)
      have hmapS : ∀ z ∈ span ℝ (B '' Set.Iio j.succ), toFunMapAdd_15 v z ∈ span ℝ (c' '' Set.Iio j) := by
        intro z hz
        have hz' := mem_map_of_mem (f := toFunMapAdd_15 v) hz
        rw [map_span] at hz'
        refine (span_le.2 ?_) hz'
        rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        cases k using Fin.cases with
        | zero => rw [hB0, valueEqZero_783 hv0Aux]; exact zero_mem _
        | succ k => rw [hBs, hliftSubsetSpan]; exact subset_span ⟨k, Fin.succ_lt_succ_iff.1 hk, rfl⟩
      have hpre : ∀ z, toFunMapAdd_15 v z ∈ span ℝ (c' '' Set.Iio j) →
          z ∈ span ℝ (B '' Set.Iio j.succ) := by
        intro z hz
        have hT : span ℝ (c' '' Set.Iio j) ≤ (span ℝ (B '' Set.Iio j.succ)).map (toFunMapAdd_15 v) := by
          rw [span_le]
          rintro _ ⟨k, hk, rfl⟩
          exact ⟨B k.succ, subset_span ⟨k.succ, Fin.succ_lt_succ_iff.2 hk, rfl⟩, by rw [hBs, hliftSubsetSpan]⟩
        obtain ⟨s, hs, htLeRk⟩ := hT hz
        have hz' : z = s - (s - toFunMapAdd_15 v s) + (z - toFunMapAdd_15 v z) := by rw [htLeRk]; abel
        rw [hz']
        exact add_mem (sub_mem hs (hvSImpl (subMembership_32 v s))) (hvSImpl (subMembership_32 v z))
      calc ‖gramSchmidt ℝ c' j‖ ≤ ‖toFunMapAdd_15 v x - toFunMapAdd_15 v y‖ :=
            hGramSchmidt_2 j _ (hSpanEqBy x hx) (fun h => hxS (hpre x h)) _ (hmapS y hy)
        _ = ‖toFunMapAdd_15 v (x - y)‖ := by rw [map_sub]
        _ ≤ ‖x - y‖ := normBoundAux_60 hv0Aux _

end Arithmetic.AllDegreesForm

namespace Arithmetic.AllDegreesForm
open MeasureTheory
open Submodule

/-- 选取 x 使 x ≠ 0。 -/
theorem xNeMatrix (d : ℕ) (hd : 0 < d) (v : Fin d → Fin d → ℝ)
    (hvAux : LinearIndependent ℝ v) :
    ∃ x ∈ span ℤ (Set.range v), x ≠ 0 ∧ ∀ i, |x i| ^ d ≤ |(Matrix.of v).det| := by
  classical
  have : NeZero d := ⟨hd.ne'⟩
  set b : Module.Basis (Fin d) ℝ (Fin d → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hvAux (by simp)
  have hb : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank hvAux _
  set D : ℝ := |(Matrix.of v).det| with hD
  set c : ℝ := D ^ (1 / (d : ℝ)) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg (abs_nonneg _) _
  have hcd : c ^ d = D := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), one_div,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one]
  have : Countable (span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (span ℤ (Set.range b)))
  have impIndicator := ZSpan.isAddFundamentalDomain' b (volume : MeasureTheory.Measure (Fin d → ℝ))
  have hvol : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin d → ℝ) ≤
      volume (Metric.closedBall (0 : Fin d → ℝ) c) := by
    rw [ZSpan.volume_fundamentalDomain, Real.volume_pi_closedBall _ hc0, Module.finrank_fin_fun,
      Fintype.card_fin, hb, ← hD, mul_pow, hcd, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, mul_comm]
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

namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma gramSchmidtEq_3 {d : ℕ} (b : Fin d → E) (i : Fin d) :
    ⟪gramSchmidt ℝ b i, b i⟫_ℝ = ‖gramSchmidt ℝ b i‖ ^ 2 := by
  conv_lhs => rw [gramSchmidt_def'' ℝ b i]
  rw [inner_add_right, inner_sum, real_inner_self_eq_norm_sq, add_eq_left]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [real_inner_smul_right, gramSchmidt_orthogonal ℝ b (Finset.mem_Iio.mp hk).ne', mul_zero]

private lemma gramSchmidtNormedEqGramSchmidt {d : ℕ} (b : Fin d → E) (i : Fin d) :
    ⟪gramSchmidtNormed ℝ b i, b i⟫_ℝ = ‖gramSchmidt ℝ b i‖ := by
  rw [gramSchmidtNormed, real_inner_smul_left, gramSchmidtEq_3]
  rcases eq_or_ne ‖gramSchmidt ℝ b i‖ 0 with h | h
  · simp [h]
  · simp only [RCLike.ofReal_real_eq_id, id]
    field_simp

theorem matrixGramSchmidtNormed {d : ℕ} (b : Fin d → E) :
    |(Matrix.of fun j i => ⟪gramSchmidtNormed ℝ b i, b j⟫_ℝ).det| = ∏ i, ‖gramSchmidt ℝ b i‖ := by
  have hlowAux : (Matrix.of fun j i => ⟪gramSchmidtNormed ℝ b i, b j⟫_ℝ).IsLowerTriangular := by
    intro j i hji
    have hlt : j < i := hji
    simp only [Matrix.of_apply, gramSchmidtNormed, real_inner_smul_left,
      gramSchmidt_inv_triangular ℝ b hlt, mul_zero]
  rw [Matrix.det_of_isLowerTriangular _ hlowAux]
  simp only [Matrix.of_apply, gramSchmidtNormedEqGramSchmidt]
  exact abs_of_nonneg (Finset.prod_nonneg fun i _ => norm_nonneg _)

end Arithmetic.AllDegreesForm
end

/- P.M64966 -/
section
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule
private theorem normEqGramSchmidtNormed {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b) {x : E} (hx : x ∈ span ℝ (Set.range b)) :
    ‖x‖ ^ 2 = ∑ i, ⟪gramSchmidtNormed ℝ b i, x⟫_ℝ ^ 2 := by
  have he := gramSchmidtNormed_orthonormal hb
  rw [← span_gramSchmidt ℝ b, ← span_gramSchmidtNormed_range] at hx
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℝ).1 hx
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [real_inner_smul_left, he.inner_right_fintype, pow_two]

/-- 逐点验证条件 NormedAddCommGroupInnerProduct_8。 -/
theorem gramSchmidtNormedGramSchmidt : NormedAddCommGroupInnerProduct_8 := by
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
    simp only [gramSchmidtNormedAux, gramSchmidtNormedAux_2, inner_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right]
  have hxR : x ∈ span ℝ (Set.range b) :=
      sum_mem fun j _ => zsmul_mem (subset_span (Set.mem_range_self j)) _
  refine ⟨x, sum_mem fun j _ => zsmul_mem (subset_span (Set.mem_range_self j)) _, ?_, ?_⟩
  · intro h0
    apply hy0
    funext i
    rw [← hcoord i, h0, inner_zero_right, Pi.zero_apply]
  set y := ∑ j, c j • v j with cardAux_146
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |y i|)
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hd⟩⟩)
  have hsq : ‖x‖ ^ 2 ≤ (√d * |y i₀|) ^ 2 := by
    rw [normEqGramSchmidtNormed b hb hxR, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i, ⟪gramSchmidtNormed ℝ b i, x⟫_ℝ ^ 2 = ∑ i, |y i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq_abs, ← hcoord i]
      _ ≤ ∑ _i : Fin d, |y i₀| ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hi₀ i (Finset.mem_univ _)) 2
      _ = d * |y i₀| ^ 2 := by simp
  have hle : ‖x‖ ≤ √d * |y i₀| :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ‖x‖ ^ d ≤ (√d * |y i₀|) ^ d := pow_le_pow_left₀ (norm_nonneg _) hle d
    _ = √d ^ d * |y i₀| ^ d := mul_pow _ _ _
    _ ≤ √d ^ d * P := by
        rw [← hdetAux]
        exact mul_le_mul_of_nonneg_left (hMaxBound_3 i₀) (by positivity)

end Arithmetic.AllDegreesForm

namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem gramSchmidtMemSpanLocal64966 {ι : Type} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    [WellFoundedLT ι]
    (f : ι → E) (n : ι) : f n - gramSchmidt ℝ f n ∈ span ℝ (f '' Set.Iio n) := by
  rw [← span_gramSchmidt_Iio ℝ f n, gramSchmidt_def ℝ f n, sub_sub_cancel]
  refine Submodule.sum_mem _ fun l hl => ?_
  have hmem : gramSchmidt ℝ f l ∈ span ℝ (gramSchmidt ℝ f '' Set.Iio n) :=
    subset_span (Set.mem_image_of_mem _ (Finset.mem_Iio.1 hl))
  exact (span_singleton_le_iff_mem _ _).2 hmem (starProjection_apply_mem _ _)

private theorem gramSchmidtEqVLocal64966 {ι : Type} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    [WellFoundedLT ι]
    (f : ι → E) (n : ι) (v : E) (hvAux : f n - v ∈ span ℝ (f '' Set.Iio n))
    (ho : ∀ l < n, ⟪f l, v⟫_ℝ = 0) :
    gramSchmidt ℝ f n = v := by
  have hw : gramSchmidt ℝ f n - v ∈ span ℝ (f '' Set.Iio n) := by
    have h := (span ℝ (f '' Set.Iio n)).sub_mem hvAux (gramSchmidtMemSpanLocal64966 f n)
    rwa [sub_sub_sub_cancel_left] at h
  have hK : span ℝ (f '' Set.Iio n) ≤ (ℝ ∙ (gramSchmidt ℝ f n - v))ᗮ := by
    rw [span_le]
    rintro _ ⟨l, hl, rfl⟩
    rw [SetLike.mem_coe, mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ), inner_sub_left,
      gramSchmidt_inv_triangular ℝ f hl, real_inner_comm, ho l hl, sub_self]
  have h := (mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)).1 (hK hw)
  rwa [inner_self_eq_zero, sub_eq_zero] at h

/-- 分情况证明范数的比较关系。 -/
theorem gramSchmidtLeIcc {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b)
    (hLogLeZ_2 : SubmodSpanCond_26 b)
    (i j : Fin d) (hij : i ≤ j) :
    ‖gramSchmidt ℝ b i‖ ^ ((j : ℕ) - i + 1) ≤
      √((j : ℕ) - i + 1 : ℕ) ^ ((j : ℕ) - i + 1) * ∏ k ∈ Finset.Icc i j, ‖gramSchmidt ℝ b k‖ := by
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
  have evalEq_74 : ∀ k, c k = b (s k) - K.starProjection (b (s k)) :=
      fun k => starProjection_orthogonal_val _
  have hP : ∀ v, ((Kᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ) v = v - K.starProjection v :=
    fun v => by rw [LinearMap.restrictScalars_apply, ContinuousLinearMap.coe_coe,
                  starProjection_orthogonal_val]
  have hSpanEq_2 : ∀ n : Fin d, ∀ w ∈ span ℝ (b '' Set.Iio n), ⟪w, gramSchmidt ℝ b n⟫_ℝ = 0 := by
    intro n w hw
    have hle : span ℝ (b '' Set.Iio n) ≤ (ℝ ∙ gramSchmidt ℝ b n)ᗮ := by
      rw [span_le]
      rintro _ ⟨l, hl, rfl⟩
      exact (mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)).2
          (gramSchmidt_inv_triangular ℝ b hl)
    rw [real_inner_comm]
    exact (mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)).1 (hle hw)
  have hKle : ∀ k, K ≤ span ℝ (b '' Set.Iio (s k)) := fun k =>
    span_mono (Set.image_mono (Set.Iio_subset_Iio (by rw [Fin.le_def, hsvImpl]; omega)))
  have hgs : ∀ k, gramSchmidt ℝ c k = gramSchmidt ℝ b (s k) := by
    intro k
    apply gramSchmidtEqVLocal64966
    · have hfix : Kᗮ.starProjection (gramSchmidt ℝ b (s k)) = gramSchmidt ℝ b (s k) :=
        starProjection_eq_self_iff.2 ((mem_orthogonal _ _).2 fun u hu => hSpanEq_2 _ u (hKle k hu))
      have hle : span ℝ (b '' Set.Iio (s k)) ≤
          (span ℝ (c '' Set.Iio k)).comap (Kᗮ.starProjection : E →ₗ[ℝ] E) := by
        rw [span_le]
        rintro _ ⟨l, hl, rfl⟩
        rw [SetLike.mem_coe, mem_comap, ContinuousLinearMap.coe_coe]
        by_cases hli : l < i
        · rw [starProjection_orthogonal_val, starProjection_eq_self_iff (K := K).2
              (subset_span (Set.mem_image_of_mem b hli)), sub_self]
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
      have h := hle (gramSchmidtMemSpanLocal64966 b (s k))
      rwa [mem_comap, ContinuousLinearMap.coe_coe, map_sub, hfix] at h
    · intro l hl
      rw [evalEq_74, inner_sub_left, hSpanEq_2 (s k) _ (subset_span ⟨s l, hs hl, rfl⟩),
        hSpanEq_2 (s k) _ (hKle k (K.starProjection_apply_mem _)), sub_zero]
  have hc : LinearIndependent ℝ c := by
    refine (hb.comp s hs.injective).map (f := (Kᗮ.starProjection : E →ₗ[ℝ] E)) ?_
    rw [Submodule.disjoint_def]
    intro v hvAux hv0Aux
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, starProjection_orthogonal_val,
        sub_eq_zero] at hv0Aux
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
    refine Finset.prod_nbij s (fun a _ => ?_) (fun a _ a' _ h => hs.injective h)
        (fun l hl => ?_) fun _ _ => rfl
    · rw [Finset.mem_Icc, Fin.le_def, Fin.le_def, hsvImpl]
      have := a.2
      omega
    · rw [Finset.mem_coe, Finset.mem_Icc, Fin.le_def, Fin.le_def] at hl
      exact ⟨⟨l - i, by omega⟩, Finset.mem_coe.2 (Finset.mem_univ _),
        Fin.ext (by rw [hsvImpl]; show (i : ℕ) + (l - i) = l; omega)⟩
  obtain ⟨x, hx, hx0, hLamEq_2⟩ := gramSchmidtNormedGramSchmidt E m c (by omega) hc
  have hspanA : span ℤ (Set.range c) =
      (span ℤ (Set.range (b ∘ s))).map ((Kᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ) := by
    rw [map_span, ← Set.range_comp]
    rfl
  rw [hspanA] at hx
  obtain ⟨x', hx', rfl⟩ := Submodule.mem_map.1 hx
  rw [hP] at hx0 hLamEq_2
  have hSpanEqSpanMono : x' ∈ span ℤ (Set.range b) := span_mono (Set.range_comp_subset_range s b) hx'
  have hMulMemEq_2 : x' ∉ K := fun h => hx0 (by rw [starProjection_eq_self_iff.2 h, sub_self])
  have hle := hLogLeZ_2 i x' hSpanEqSpanMono hMulMemEq_2 (K.starProjection x') (K.starProjection_apply_mem x')
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ‖gramSchmidt ℝ b i‖ ^ m ≤ ‖x' - K.starProjection x'‖ ^ m :=
        pow_le_pow_left₀ (norm_nonneg _) hle m
    _ ≤ √(m : ℝ) ^ m * ∏ k, ‖gramSchmidt ℝ c k‖ := hLamEq_2
    _ = _ := by rw [hprodA]

end Arithmetic.AllDegreesForm

namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma gramSchmidtEq_2 {d : ℕ} (b : Fin d → E) (n : Fin d) :
    ⟪gramSchmidt ℝ b n, b n⟫_ℝ = ‖gramSchmidt ℝ b n‖ ^ 2 := by
  conv_lhs => rw [gramSchmidt_def'' ℝ b n]
  rw [inner_add_right, inner_sum, Finset.sum_eq_zero, add_zero, real_inner_self_eq_norm_sq]
  intro k hk
  rw [inner_smul_right, gramSchmidt_orthogonal ℝ b (Finset.mem_Iio.1 hk).ne', mul_zero]

private lemma gramSchmidtNormedEqZero {d : ℕ} (b : Fin d → E) {j n : Fin d} (h : j < n) :
    ⟪gramSchmidtNormed ℝ b n, b j⟫_ℝ = 0 := by
  rw [gramSchmidtNormed, real_inner_smul_left, gramSchmidt_inv_triangular ℝ b h, mul_zero]

private lemma gramSchmidtNormedEqGramSchmidt_2 {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b)
    (n : Fin d) :
    ⟪gramSchmidtNormed ℝ b n, b n⟫_ℝ = ‖gramSchmidt ℝ b n‖ := by
  have h : ‖gramSchmidt ℝ b n‖ ≠ 0 := norm_ne_zero_iff.2 (gramSchmidt_ne_zero n hb)
  rw [gramSchmidtNormed, real_inner_smul_left, gramSchmidtEq_2,
      RCLike.ofReal_real_eq_id, id]
  field_simp

/-- 选取 y 使 y ≠ 0。 -/
theorem yNeSpan {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b)
    (i : Fin d) :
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
      simp only [Finset.mem_Ici, Finset.mem_image, Finset.mem_univ, true_and, emb, Fin.ext_iff,
          Fin.le_def]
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
    exact Submodule.smul_mem _ _ (span_mono (Set.image_subset_range _ _)
        (gramSchmidt_mem_span ℝ b le_rfl))
  · intro hy
    exact hx0 (funext fun l => by simpa using Fintype.linearIndependent_iff.1
                                    hon.linearIndependent x hy l)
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
      calc ∑ l, (starRingEnd ℝ) (x l) * x l ≤ ∑ _l : Fin m, |x l₀| ^ 2 :=
            Finset.sum_le_sum fun l _ => by
            rw [starRingEnd_apply, star_trivial, ← sq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hl₀ l (Finset.mem_univ _)) 2
        _ = m * |x l₀| ^ 2 := by simp
    have hle : ‖∑ l, x l • e l‖ ≤ √m * |x l₀| :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
    rw [hprodA]
    calc ‖∑ l, x l • e l‖ ^ m * P ≤ (√m * |x l₀|) ^ m * P :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle m) hP.le
      _ = √m ^ m * (|x l₀| ^ m * P) := by ring
      _ ≤ √m ^ m * (P⁻¹ * P) := by gcongr; exact hLamEq_2 l₀
      _ = √m ^ m := by rw [inv_mul_cancel₀ hP.ne', mul_one]

end Arithmetic.AllDegreesForm

namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule

/-- 用反证法证明条件 NormedAddCommGroupInnerProduct_12。 -/
theorem isLtLeDef : NormedAddCommGroupInnerProduct_12 := by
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
  have hyA : ‖y‖ * A ≤ m :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) hmpos.ne').mp key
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

namespace Arithmetic.AllDegreesForm

open Module Submodule

private theorem detEqOne_4 {d : ℕ} {U : Matrix (Fin d) (Fin d) ℤ}
    (hU : ArithAllDegreesFormCond_18 U) :
    U.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular U fun i j hij => hU.2 i j (OrderDual.toDual_lt_toDual.mp hij)]
  simp [hU.1]

/-- 由双向不等式得到左端表达式等于 span ℤ (Set.range b)。 -/
private theorem spanEq_119 {E : Type} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (b : Fin d → E)
    {U : Matrix (Fin d) (Fin d) ℤ} (hU : ArithAllDegreesFormCond_18 U) :
    span ℤ (Set.range fun i => ∑ j, (U i j : ℝ) • b j) = span ℤ (Set.range b) := by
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
    have hV : U⁻¹ * U = 1 :=
      Matrix.nonsing_inv_mul U (by rw [detEqOne_4 hU]; exact isUnit_one)
    have hk : b k = ∑ i, U⁻¹ k i • ∑ j, (U i j : ℝ) • b j := by
      simp_rw [mulLeAdd, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, hV, Matrix.one_apply, ite_smul, one_smul,
          zero_smul]
      simp
    rw [hk]
    exact sum_mem fun i _ => zsmul_mem (subset_span (Set.mem_range_self i)) _

/-- 选取 ω 使 ψ (ω i) = ∑ j, (U i j : ℝ) • b j。 -/
theorem sumEq_54 {M E ι : Type} [AddCommGroup M] [AddCommGroup E]
    [Module ℝ E] {d : ℕ}
    (ψ : M →+ E) (hψ : Function.Injective ψ) (v : Module.Basis ι ℤ M) (b : Fin d → E)
    (hb : LinearIndependent ℝ b)
    (hspanA : Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range (ψ ∘ v)))
    (U : Matrix (Fin d) (Fin d) ℤ) (hU : ArithAllDegreesFormCond_18 U) :
    ∃ ω : Module.Basis (Fin d) ℤ M, ∀ i, ψ (ω i) = ∑ j, (U i j : ℝ) • b j := by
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
  let e : M ≃ₗ[ℤ] span ℤ (Set.range r) :=
    (LinearEquiv.ofInjective f hψ).trans (LinearEquiv.ofEq _ _ hrange)
  refine ⟨(Basis.span realAux_42).map e.symm, fun i => ?_⟩
  have key : ∀ y, ((e y : span ℤ (Set.range r)) : E) = ψ y := fun y => rfl
  rw [Basis.map_apply, ← key, e.apply_symm_apply, Basis.coe_span_apply]

end Arithmetic.AllDegreesForm
end

/- P.M17899 -/
section
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule

/-- 给出 ∑ l ∈ Finset.range (m + 1), w l 的上界。 -/
private lemma rangeLeHarmonic (g : ℝ) (w : ℕ → ℝ) (n : ℕ) (h0 : w 0 ≤ 0)
    (hrec : ∀ m, m < n → ((m : ℝ) + 1) * w m ≤
        ((m : ℝ) + 1) * g + ∑ l ∈ Finset.range (m + 1), w l) :
    ∀ m, m < n → ∑ l ∈ Finset.range (m + 1), w l ≤ g * ((m : ℝ) + 1) * harmonic m := by
  intro m
  induction m with
  | zero => intro _; simpa [harmonic_zero] using h0
  | succ m ih =>
    intro hm
    have hS := ih (by omega)
    have hr := hrec (m + 1) hm
    rw [Finset.sum_range_succ] at hr ⊢
    rw [harmonic_succ]
    push_cast at hr ⊢
    have ha : (0 : ℝ) < m + 1 := by positivity
    have e : ((m : ℝ) + 1) * (g * ((m : ℝ) + 1 + 1) * ((harmonic m : ℝ) + ((m : ℝ) + 1)⁻¹)) =
        ((m : ℝ) + 1 + 1) * (g * ((m : ℝ) + 1) * harmonic m + g) := by
      field_simp
    have hm2Aux : (0 : ℝ) ≤ (m : ℝ) + 1 + 1 := by positivity
    have key := mul_le_mul_of_nonneg_left hS hm2Aux
    refine le_of_mul_le_mul_left ?_ ha
    rw [e]
    nlinarith

/-- 清除分母后证明 w m ≤ g * (1 + harmonic m)。 -/
private lemma harmonicBound (g : ℝ) (hg : 0 ≤ g) (w : ℕ → ℝ) (n : ℕ) (h0 : w 0 ≤ 0)
    (hrec : ∀ m, m < n → ((m : ℝ) + 1) * w m ≤
        ((m : ℝ) + 1) * g + ∑ l ∈ Finset.range (m + 1), w l) :
    ∀ m, m < n → w m ≤ g * (1 + harmonic m) := by
  intro m hm
  cases m with
  | zero => simpa [harmonic_zero] using h0.trans hg
  | succ m =>
    have hS := rangeLeHarmonic g w n h0 hrec m (by omega)
    have hr := hrec (m + 1) hm
    rw [Finset.sum_range_succ] at hr
    rw [harmonic_succ]
    push_cast at hr ⊢
    have ha : (0 : ℝ) < m + 1 := by positivity
    have e : ((m : ℝ) + 1) * (g * (1 + ((harmonic m : ℝ) + ((m : ℝ) + 1)⁻¹))) =
        ((m : ℝ) + 1 + 1) * g + g * ((m : ℝ) + 1) * harmonic m := by
      field_simp
      ring
    refine le_of_mul_le_mul_left ?_ ha
    rw [e]
    nlinarith

/-- 逐步推得条件 NormedAddCommGroupInnerProduct_10。 -/
theorem logGramSchmidt : NormedAddCommGroupInnerProduct_10 := by
  intro E _ _ d b hb hLogLeZ_2 i j hij
  set x : ℕ → ℝ := fun k => if h : k < d then Real.log ‖gramSchmidt ℝ b ⟨k, h⟩‖ else 0 with hx
  have hpos : ∀ k, 0 < ‖gramSchmidt ℝ b k‖ := fun k => norm_pos_iff.2 (gramSchmidt_ne_zero k hb)
  have hxk : ∀ k : Fin d, x k = Real.log ‖gramSchmidt ℝ b k‖ := fun k => by simp [hx, k.isLt]
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
  set g := Real.log d / 2 with hg
  have hg0 : 0 ≤ g := by have := Real.log_nonneg hd; positivity
  have icc_28 : ∀ k : Fin d, k ≤ j → ((((j : ℕ) - k + 1 : ℕ) : ℝ)) * x k ≤
      (((j : ℕ) - k + 1 : ℕ) : ℝ) * g + ∑ l ∈ Finset.Icc (k : ℕ) j, x l := by
    intro k hk
    have h := gramSchmidtLeIcc b hb hLogLeZ_2 k j hk
    have hM : (0 : ℝ) < (((j : ℕ) - k + 1 : ℕ) : ℝ) := by positivity
    have hl := Real.log_le_log (pow_pos (hpos k) _) h
    rw [Real.log_mul (pow_pos (Real.sqrt_pos.2 hM) _).ne' (Finset.prod_pos fun l _ => hpos l).ne',
      Real.log_pow, Real.log_pow, Real.log_sqrt hM.le,
      Real.log_prod fun l _ => (hpos l).ne'] at hl
    have hsum : ∑ l ∈ Finset.Icc k j, Real.log ‖gramSchmidt ℝ b l‖ = ∑ l ∈ Finset.Icc (k : ℕ) j,
        x l := by
      rw [← Fin.map_valEmbedding_Icc, Finset.sum_map]
      simp [hxk]
    have hMdImpl : Real.log (((j : ℕ) - k + 1 : ℕ) : ℝ) / 2 ≤ g := by
      have : (((j : ℕ) - k + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast (by omega : (j : ℕ) - k + 1 ≤ d)
      have := Real.log_le_log hM this
      rw [hg]; linarith
    rw [hsum] at hl
    rw [hxk k]
    push_cast at hl hMdImpl ⊢
    nlinarith [mul_le_mul_of_nonneg_left hMdImpl hM.le]
  set w : ℕ → ℝ := fun m => x ((j : ℕ) - m) - x j with hw
  have hrec : ∀ m, m < (j : ℕ) + 1 → ((m : ℝ) + 1) * w m ≤
      ((m : ℝ) + 1) * g + ∑ l ∈ Finset.range (m + 1), w l := by
    intro m hm
    have hk := icc_28 ⟨(j : ℕ) - m, by omega⟩ (by rw [Fin.le_def]; simp)
    have e1 : (j : ℕ) - ((j : ℕ) - m) + 1 = m + 1 := by omega
    simp only [e1] at hk
    have e2 : ∑ l ∈ Finset.range (m + 1), x ((j : ℕ) - l) = ∑ l ∈ Finset.Icc ((j : ℕ) - m) j,
        x l := by
      refine Finset.sum_nbij' (fun l => (j : ℕ) - l) (fun k => (j : ℕ) - k) ?_ ?_ ?_ ?_ ?_
      · intro l hl; simp only [Finset.mem_range, Finset.mem_Icc] at hl ⊢; omega
      · intro l hl; simp only [Finset.mem_range, Finset.mem_Icc] at hl ⊢; omega
      · intro l hl; simp only [Finset.mem_range] at hl; omega
      · intro l hl; simp only [Finset.mem_Icc] at hl; omega
      · intro l _; rfl
    have e3A : ∑ l ∈ Finset.range (m + 1), w l = ∑ l ∈ Finset.range (m + 1),
        x ((j : ℕ) - l) - (m + 1) * x j := by
      simp [hw, Finset.sum_sub_distrib]
    have e4 : w m = x ((j : ℕ) - m) - x j := rfl
    rw [e3A, e2, e4]
    push_cast at hk
    nlinarith
  have h0 : w 0 ≤ 0 := by simp [hw]
  have hij' : (j : ℕ) - ((j : ℕ) - i) = i := by have := Fin.le_def.1 hij; omega
  have hmainA := harmonicBound g hg0 w ((j : ℕ) + 1) h0 hrec ((j : ℕ) - i) (by omega)
  have hH := harmonic_le_one_add_log ((j : ℕ) - i)
  have diffExp : Real.log (((j : ℕ) - i : ℕ) : ℝ) ≤ Real.log d := by
    rcases Nat.eq_zero_or_pos ((j : ℕ) - i) with h | h
    · rw [h]; simpa using Real.log_nonneg hd
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast (by omega : (j : ℕ) - i ≤ d))
  have hLogEqBy_122 : x i - x j ≤ Real.log d * (1 + Real.log d / 2) := by
    have e : w ((j : ℕ) - i) = x i - x j := by simp [hw, hij']
    rw [← e]
    calc w ((j : ℕ) - i) ≤ g * (1 + harmonic ((j : ℕ) - i)) := hmainA
      _ ≤ g * (2 + Real.log d) := by
        apply mul_le_mul_of_nonneg_left _ hg0; linarith
      _ = Real.log d * (1 + Real.log d / 2) := by rw [hg]; ring
  rw [hxk i, hxk j] at hLogEqBy_122
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ‖gramSchmidt ℝ b i‖ = Real.exp (Real.log ‖gramSchmidt ℝ b i‖) := (Real.exp_log (hpos i)).symm
    _ ≤ Real.exp (Real.log d * (1 + Real.log d / 2) + Real.log ‖gramSchmidt ℝ b j‖) :=
        Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (Real.log d * (1 + Real.log d / 2)) * ‖gramSchmidt ℝ b j‖ := by
        rw [Real.exp_add, Real.exp_log (hpos j)]

end Arithmetic.AllDegreesForm

namespace Arithmetic.AllDegreesForm
open Matrix

private lemma mulBoundAux_27 {m n o : Type} [Fintype n] {P : Matrix m n ℝ} {Q : Matrix n o ℝ}
    {c₁ c₂ : ℝ}
    (hP : ∀ i l, |P i l| ≤ c₁) (hQ : ∀ l j, |Q l j| ≤ c₂) (i : m) (j : o) :
    |(P * Q) i j| ≤ Fintype.card n * (c₁ * c₂) := by
  rw [Matrix.mul_apply]
  calc |∑ l, P i l * Q l j| ≤ ∑ l, |P i l * Q l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : n, c₁ * c₂ := by
        gcongr with l
        rw [abs_mul]
        exact mul_le_mul (hP i l) (hQ l j) (abs_nonneg _) ((abs_nonneg _).trans (hP i l))
    _ = Fintype.card n * (c₁ * c₂) := by simp

private lemma detEqOne_4Local17899 {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ}
    (h : ArithAllDegreesFormCond_18 N) :
    N.det = 1 := by
  rw [det_of_isLowerTriangular N (fun i j hij => h.2 i j (by simpa using hij))]
  simp [h.1]

private lemma castAux_37 {d : ℕ} {U : Matrix (Fin d) (Fin d) ℤ}
    (h : ArithAllDegreesFormCond_18 U) :
    ArithAllDegreesFormCond_18 (U.map (Int.cast : ℤ → ℝ)) :=
  ⟨fun i => by simp [h.1 i], fun i j hij => by simp [h.2 i j hij]⟩

private lemma matrixAux_611 {d : ℕ} : ArithAllDegreesFormCond_18 (1 : Matrix (Fin d) (Fin d) ℤ) :=
  ⟨fun i => one_apply_eq i, fun _ _ hij => one_apply_ne hij.ne⟩

/-- 选取 U 使 ArithAllDegreesFormCond_18 U。 -/
private lemma mulLePow_50 (k : ℕ) : ∀ d : ℕ, d ≤ 2 ^ k →
    ∀ N : Matrix (Fin d) (Fin d) ℝ, ArithAllDegreesFormCond_18 N → ∃ U : Matrix (Fin d) (Fin d) ℤ,
        ArithAllDegreesFormCond_18 U ∧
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
    obtain ⟨A, hAEqAdd⟩ : ∃ A : Matrix (Fin a) (Fin a) ℝ, A =
        N.submatrix (Fin.castAdd b) (Fin.castAdd b) := ⟨_, rfl⟩
    obtain ⟨B, hBdefA⟩ : ∃ B : Matrix (Fin b) (Fin b) ℝ, B =
        N.submatrix (Fin.natAdd a) (Fin.natAdd a) := ⟨_, rfl⟩
    obtain ⟨C, hCdef⟩ : ∃ C : Matrix (Fin b) (Fin a) ℝ, C =
        N.submatrix (Fin.natAdd a) (Fin.castAdd b) := ⟨_, rfl⟩
    have hA : ArithAllDegreesFormCond_18 A := by
      subst hAEqAdd
      exact ⟨fun i => hN.1 _, fun i j hij =>
          hN.2 _ _ (by rw [Fin.lt_def] at hij ⊢; simpa using hij)⟩
    have hB : ArithAllDegreesFormCond_18 B := by
      subst hBdefA
      exact ⟨fun i => hN.1 _, fun i j hij =>
          hN.2 _ _ (by rw [Fin.lt_def] at hij ⊢; simpa using hij)⟩
    have hNEqFromBlocks : N = (fromBlocks A 0 C B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      have h : fromBlocks A 0 C B = N.submatrix finSumFinEquiv finSumFinEquiv := by
        ext (p | p) (q | q)
        · simp [hAEqAdd]
        · have := p.isLt
          simp only [fromBlocks_apply₁₂, Matrix.zero_apply, submatrix_apply,
              finSumFinEquiv_apply_left,
            finSumFinEquiv_apply_right]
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
      rw [hCast_4, det_mul, detEqOne_4Local17899 (castAux_37 hU₁),
        detEqOne_4Local17899 hA]
      simp
    have schemeAt_6 : IsUnit T₂.det := by
      rw [hCast_5, det_mul, detEqOne_4Local17899 (castAux_37 hU₂),
        detEqOne_4Local17899 hB]
      simp
    obtain ⟨Y, hAlgebraMapEqAeval⟩ : ∃ Y, Y = U₂.map (Int.cast : ℤ → ℝ) * C * T₁⁻¹ := ⟨_, rfl⟩
    obtain ⟨W, hWdef⟩ : ∃ W : Matrix (Fin b) (Fin a) ℤ, W = Matrix.of fun i j => round (-Y i j) :=
        ⟨_, rfl⟩
    obtain ⟨Z, space38⟩ : ∃ Z, Z = W.map (Int.cast : ℤ → ℝ) + Y := ⟨_, rfl⟩
    have hZImpl : ∀ i j, |Z i j| ≤ 1 := by
      intro i j
      have h := abs_sub_round (-Y i j)
      rw [abs_sub_comm] at h
      have h' : Z i j = (round (-Y i j) : ℝ) - -Y i j := by
        simp [space38, hWdef]
      rw [h']
      linarith
    obtain ⟨V, hVdef⟩ : ∃ V : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℤ, V =
        fromBlocks U₁ 0 (W * U₁) U₂ :=
      ⟨_, rfl⟩
    have hWU : (W * U₁).map (Int.cast : ℤ → ℝ) =
        W.map (Int.cast : ℤ → ℝ) * U₁.map (Int.cast : ℤ → ℝ) := by
      ext i j
      simp [Matrix.mul_apply]
    have hEvalLeSingle : W.map (Int.cast : ℤ → ℝ) * U₁.map (Int.cast : ℤ → ℝ) * A + U₂.map
        (Int.cast : ℤ → ℝ) * C = Z * T₁ := by
      rw [space38, Matrix.add_mul, hAlgebraMapEqAeval, Matrix.mul_assoc (U₂.map Int.cast * C),
          nonsing_inv_mul _ schemeAt_5,
        Matrix.mul_one, hCast_4, Matrix.mul_assoc]
    have hT : V.map (Int.cast : ℤ → ℝ) * fromBlocks A 0 C B = fromBlocks T₁ 0 (Z * T₁) T₂ := by
      rw [hVdef, fromBlocks_map, hWU, fromBlocks_multiply, hEvalLeSingle, hCast_4, hCast_5]
      simp
    obtain ⟨X, hAlgEqEval⟩ : ∃ X, X = fromBlocks T₁⁻¹ 0 (-(T₂⁻¹ * Z)) T₂⁻¹ := ⟨_, rfl⟩
    have hX : X * fromBlocks T₁ 0 (Z * T₁) T₂ = 1 := by
      rw [hAlgEqEval, fromBlocks_multiply, nonsing_inv_mul _ schemeAt_5, nonsing_inv_mul _ schemeAt_6,
          Matrix.neg_mul,
        Matrix.mul_assoc]
      simp
    have hd1Aux : (1 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast hd0Aux
    have hle : ∀ c : ℕ, c ≤ a + b → ((c : ℝ) ^ k ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) ∧
        (Fintype.card (Fin c) : ℝ) * ((c : ℝ) ^ k * 1) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) ∧
        (Fintype.card (Fin c) : ℝ) * (1 * (c : ℝ) ^ k) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1)) := by
      intro c hc
      have hc' : (c : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast hc
      have hpowA : (c : ℝ) ^ (k + 1) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) :=
          pow_le_pow_left₀ (by positivity) hc' _
      refine ⟨(pow_le_pow_left₀ (by positivity) hc' k).trans
          (pow_le_pow_right₀ hd1Aux (Nat.le_succ k)), ?_, ?_⟩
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
        rintro (p | p) (q | q) h <;> simp only [finSumFinEquiv_apply_left,
            finSumFinEquiv_apply_right,
          Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at h
        · simp [hVdef, hU₁.2 p q (Fin.lt_def.mpr h)]
        · simp [hVdef]
        · have := q.isLt
          omega
        · simp [hVdef, hU₂.2 p q (Fin.lt_def.mpr (by omega))]
      refine ⟨fun i => hdiag _, fun i j hij => hLogBd50 _ _ (by simpa using hij)⟩
    · rw [← submatrix_map, hNEqFromBlocks, submatrix_mul_equiv, hT, inv_submatrix_equiv,
          inv_eq_left_inv hX]
      exact hbound _ _

theorem clogLePowClog : MatrixCastCond_3 := fun d N hN =>
  mulLePow_50 (Nat.clog 2 d) d (Nat.le_pow_clog (by norm_num) d) N hN

end Arithmetic.AllDegreesForm

namespace Arithmetic.AllDegreesForm
open InnerProductSpace Matrix
open scoped InnerProductSpace

private lemma detEqOne_8 {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ}
    (h : ArithAllDegreesFormCond_18 N) :
    N.det = 1 := by
  rw [det_of_isLowerTriangular N (fun i j hij => h.2 i j (by simpa using hij))]
  simp [h.1]

/-- 选取 U 使 ArithAllDegreesFormCond_18 U。 -/
theorem clogBound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (b : Fin d → E)
    {G g : ℝ} (hg : 0 < g) (hG : ∀ k, ‖gramSchmidt ℝ b k‖ ≤ G)
    (hg' : ∀ k, g ≤ ‖gramSchmidt ℝ b k‖) : ∃ U : Matrix (Fin d) (Fin d) ℤ, ArithAllDegreesFormCond_18 U ∧
      (∀ i, ‖∑ j, (U i j : ℝ) • b j‖ ≤ d * (d : ℝ) ^ Nat.clog 2 d * G) ∧
      ∀ (c : Fin d → ℝ) i, |c i| ≤ d * (d : ℝ) ^ Nat.clog 2 d * ‖∑ k, c k • ∑ j,
          (U k j : ℝ) • b j‖ / g := by
  classical
  have hexpAux := gramSchmidt_def'' ℝ b
  have hYEq_2 : ∀ k l : Fin d, k ≠ l → ⟪gramSchmidt ℝ b k, gramSchmidt ℝ b l⟫_ℝ = 0 :=
    fun k l h => gramSchmidt_orthogonal ℝ b h
  obtain ⟨e, he⟩ : ∃ e, e = gramSchmidt ℝ b := ⟨_, rfl⟩
  simp only [← he] at hexpAux hYEq_2 hG hg'
  have hEPos : ∀ k, 0 < ‖e k‖ := fun k => hg.trans_le (hg' k)
  obtain ⟨N, hXEq_2⟩ : ∃ N : Matrix (Fin d) (Fin d) ℝ, N = Matrix.of fun i k =>
      if k = i then 1 else if k < i then ⟪e k, b i⟫_ℝ / ‖e k‖ ^ 2 else 0 := ⟨_, rfl⟩
  have hN : ArithAllDegreesFormCond_18 N :=
    ⟨fun i => by simp [hXEq_2], fun i k hik => by simp [hXEq_2, hik.ne', not_lt.mpr hik.le]⟩
  have isIntAdj72 : ∀ i, b i = ∑ k, N i k • e k := by
    intro i
    have hsplit : ∀ k, N i k • e k =
        (if k = i then e k else 0) + (if k < i then (⟪e k, b i⟫_ℝ / ‖e k‖ ^ 2) • e k else 0) := by
      intro k
      rcases lt_trichotomy k i with h | rfl | h
      · simp [hXEq_2, h, h.ne]
      · simp [hXEq_2]
      · simp [hXEq_2, h.ne', not_lt.mpr h.le]
    conv_lhs => rw [hexpAux i]
    rw [Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ← Finset.sum_filter]
    simp only [Finset.mem_univ, ite_true, RCLike.ofReal_real_eq_id, id]
    congr 2
    ext k
    simp
  obtain ⟨U, hU, hUbImpl⟩ := clogLePowClog d N hN
  obtain ⟨M, hMdefA⟩ : ∃ M, M = U.map (Int.cast : ℤ → ℝ) * N := ⟨_, rfl⟩
  rw [← hMdefA] at hUbImpl
  have hIsUnitEqIsUnitIffNeZero : IsUnit M.det := by
    rw [hMdefA, det_mul, detEqOne_8 hN,
      detEqOne_8 (⟨fun i => by simp [hU.1 i],
          fun i j hij => by simp [hU.2 i j hij]⟩ :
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

/- P.M00913 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped nonZeroDivisors Classical InnerProductSpace ComplexConjugate

variable (F : Type) [Field F] [NumberField F]

def euclideanMixedSpace (N : InfinitePlace F → ℝ) : F →+ euclidean.mixedSpace F :=
  ((euclidean.toMixed F).symm.toLinearEquiv.toAddMonoidHom).comp
    ((AddMonoidHom.mulLeft ((fun w => (N w.1)⁻¹, fun w => ((N w.1)⁻¹ : ℂ)) : mixedSpace F)).comp
      (mixedEmbedding F).toAddMonoidHom)

private theorem normEqInfinitePlace_4 (z : euclidean.mixedSpace F) :
    ‖z‖ ^ 2 = ∑ w : {w : InfinitePlace F // w.IsReal}, (euclidean.toMixed F z).1 w ^ 2 +
      ∑ w : {w : InfinitePlace F // w.IsComplex}, ‖(euclidean.toMixed F z).2 w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [euclidean.toMixed]

private theorem euclideanEqMixedSpace (N : InfinitePlace F → ℝ) (x : F) :
    euclidean.toMixed F (euclideanMixedSpace F N x) =
      ((fun w => (N w.1)⁻¹, fun w => ((N w.1)⁻¹ : ℂ)) : mixedSpace F) * mixedEmbedding F x := by
  simp [euclideanMixedSpace]

private theorem traceEqInfinitePlace (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ w : InfinitePlace F, (w.mult : ℝ) * (w.embedding x).re := by
  have h : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ φ : F →+* ℂ, φ x := by
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ => φ x) (fun σ => σ x) fun _ => rfl]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F)
  have h' : ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ φ : F →+* ℂ, (φ x).re := by
    rw [← Complex.re_sum, ← h, Complex.ratCast_re]
  rw [h', ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (w.embedding x).re), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro φ hφ
  rw [← (Finset.mem_filter.mp hφ).2]
  rcases InfinitePlace.embedding_mk_eq φ with h | h <;> simp [h, ComplexEmbedding.conjugate_coe_eq]

theorem normEqInfinitePlace_3 (N : InfinitePlace F → ℝ) (x : F) :
    ‖euclideanMixedSpace F N x‖ ^ 2 = ∑ w : InfinitePlace F, (w x / N w) ^ 2 := by
  rw [normEqInfinitePlace_4, euclideanEqMixedSpace, InfinitePlace.sum_eq_sum_add_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
  · rw [Prod.fst_mul, Pi.mul_apply, mixedEmbedding_apply_isReal,
      ← InfinitePlace.norm_embedding_of_isReal w.2, Real.norm_eq_abs, div_pow, sq_abs]
    ring
  · rw [Prod.snd_mul, Pi.mul_apply, mixedEmbedding_apply_isComplex, norm_mul,
      InfinitePlace.norm_embedding_eq, norm_inv, Complex.norm_real, Real.norm_eq_abs, mul_pow,
          inv_pow, sq_abs]
    ring

/-- 逐点验证LinearIndependent的等式。 -/
theorem linearIndependentGt (N : InfinitePlace F → ℝ) (hN : ∀ w, N w ≠ 0) {ι : Type}
    (v : ι → F)
    (hvAux : LinearIndependent ℚ v) : LinearIndependent ℝ fun i => euclideanMixedSpace F N (v i) := by
  set b := integralBasis F
  set c : ι → Free.ChooseBasisIndex ℤ (𝓞 F) → ℚ := fun i => b.equivFun (v i)
  have hc : LinearIndependent ℚ c := hvAux.map' b.equivFun.toLinearMap b.equivFun.ker
  have hc' : LinearIndependent ℝ fun i => algebraMap ℚ ℝ ∘ c i :=
    linearIndependent_algebraMap_comp_iff.mpr hc
  set u : mixedSpace F := (fun w => (N w.1)⁻¹, fun w => ((N w.1)⁻¹ : ℂ))
  have hu : IsUnit u := isUnit_iff_exists_inv.mpr
    ⟨(fun w => N w.1, fun w => (N w.1 : ℂ)), Prod.ext (funext fun w => by simp [u, hN])
      (funext fun w => by simp [u, hN])⟩
  let f : (Free.ChooseBasisIndex ℤ (𝓞 F) → ℝ) →ₗ[ℝ] euclidean.mixedSpace F :=
    (euclidean.toMixed F).symm.toLinearEquiv.toLinearMap ∘ₗ LinearMap.mulLeft ℝ u ∘ₗ
      (latticeBasis F).equivFun.symm.toLinearMap
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr <|
    (euclidean.toMixed F).symm.injective.comp
        (hu.mul_right_injective.comp (latticeBasis F).equivFun.symm.injective)
  convert hc'.map' f hf using 1
  ext1 i
  have he : mixedEmbedding F (v i) = ∑ j, ((c i j : ℚ) : ℝ) • mixedEmbedding F (b j) := by
    conv_lhs => rw [← b.sum_equivFun (v i)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_rat_smul, Rat.cast_smul_eq_qsmul]
  simp [f, euclideanMixedSpace, he, Basis.equivFun_symm_apply, latticeBasis_apply, u, Finset.mul_sum, b]

/-- 以 ‖y‖ 为上界。 -/
theorem finrankLeNorm (I : FractionalIdeal (𝓞 F)⁰ F) (hI : I ≠ 0)
    (N : InfinitePlace F → ℝ)
    (hN : ∀ w, 0 < N w) (y : euclidean.mixedSpace F) (hy : y ≠ 0)
    (hSpanGtWithLp : ArithAllDegreesFormCond_5 (Submodule.span ℤ (euclideanMixedSpace F N '' (I : Set F))) y) :
    √(finrank ℚ F : ℝ) * ((∏ w, N w ^ w.mult) /
        (((FractionalIdeal.absNorm I : ℚ) : ℝ) * |(discr F : ℝ)|)) ^
      (finrank ℚ F : ℝ)⁻¹ ≤ ‖y‖ := by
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
  let T : euclidean.mixedSpace F →ₗ[ℝ] ℝ :=
    (∑ w : {w : InfinitePlace F // w.IsReal}, (N w * (w.1.embedding β).re) •
      (LinearMap.proj w ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ
          (euclidean.toMixed F).toLinearEquiv.toLinearMap)) +
    ∑ w : {w : InfinitePlace F // w.IsComplex}, (2 * N w) •
      (Complex.reLm ∘ₗ LinearMap.mulLeft ℝ
          (w.1.embedding β) ∘ₗ LinearMap.proj w ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ
        (euclidean.toMixed F).toLinearEquiv.toLinearMap)
  have hT : ∀ z, T z = ∑ w : {w : InfinitePlace F // w.IsReal},
      N w * (w.1.embedding β).re * (euclidean.toMixed F z).1 w +
      ∑ w : {w : InfinitePlace F // w.IsComplex},
          2 * N w * (w.1.embedding β * (euclidean.toMixed F z).2 w).re := by
    intro z
    simp [T]
  have hTs : ∀ α, T (s α) = (Algebra.trace ℚ F (β * α) : ℝ) := by
    intro α
    rw [hT, traceEqInfinitePlace, InfinitePlace.sum_eq_sum_add_sum, euclideanEqMixedSpace]
    congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
    · rw [InfinitePlace.mult_isReal, Prod.fst_mul, Pi.mul_apply, mixedEmbedding_apply_isReal,
          map_mul,
        ← InfinitePlace.embedding_of_isReal_apply w.2 α, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im]
      field_simp [inlInr w]
      ring
    · rw [InfinitePlace.mult_isComplex, Prod.snd_mul, Pi.mul_apply, mixedEmbedding_apply_isComplex,
          map_mul]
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
    (fun w => N w * InfinitePlace.embedding_of_isReal w.2 β, fun w =>
        (N w : ℂ) * conj (w.1.embedding β))
  have submodMatrix_216 : T z = Q := by
    simp only [Q]
    rw [hT, InfinitePlace.sum_eq_sum_add_sum]
    simp only [z, ContinuousLinearEquiv.apply_symm_apply]
    congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
    · rw [InfinitePlace.mult_isReal, ← InfinitePlace.embedding_of_isReal_apply w.2,
          Complex.ofReal_re,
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
    refine add_le_add (le_of_eq (Finset.sum_congr rfl fun w _ => ?_))
        (Finset.sum_le_sum fun w _ => ?_)
    · rw [InfinitePlace.mult_isReal, ← InfinitePlace.norm_embedding_of_isReal w.2 β,
          Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs]
      push_cast
      ring
    · rw [InfinitePlace.mult_isComplex, norm_mul, Complex.norm_conj,
          InfinitePlace.norm_embedding_eq,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hN w)]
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
      rw [← Real.rpow_natCast (N w * w β) 2, ← Real.rpow_natCast (N w * w β) w.mult,
          ← Real.rpow_mul ha,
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
    have hD : D = (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ :=
      coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)
    have hd1Aux : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
      FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
    have hX : FractionalIdeal.spanSingleton (𝓞 F)⁰ β * I * D ≤ 1 := by
      have h := FractionalIdeal.spanSingleton_le_iff_mem.mpr hWeightNotMem
      rw [FractionalIdeal.dual_eq_mul_inv] at h
      calc _ ≤ FractionalIdeal.dual ℤ ℚ 1 * I⁻¹ * I * D := mul_le_mul' (mul_le_mul' h le_rfl) le_rfl
        _ = 1 := by
          rw [hD, mul_assoc (FractionalIdeal.dual ℤ ℚ 1), inv_mul_cancel₀ hI, mul_one,
              mul_inv_cancel₀ hd1Aux]
    have hD0 : D ≠ 0 := by
      rw [hD]; exact inv_ne_zero hd1Aux
    have hClBallMem : FractionalIdeal.spanSingleton (𝓞 F)⁰ β * I * D ≠ 0 :=
      mul_ne_zero (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr filter54) hI) hD0
    obtain ⟨K, hK⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hX
    have hK0 : K ≠ ⊥ := by
      rintro rfl
      exact hClBallMem (by rw [← hK]; simp)
    have h1 : (1 : ℚ) ≤ Ideal.absNorm K := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hK0)
    rw [← FractionalIdeal.coeIdeal_absNorm (K := F), hK, map_mul, map_mul,
      FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm,
      absNorm_differentIdeal F (𝓞 F)] at h1
    simpa [Nat.cast_natAbs] using h1
  have hP : P = (∏ w, N w ^ w.mult) * |Algebra.norm ℚ β| := by
    rw [← InfinitePlace.prod_eq_abs_norm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => mul_pow _ _ _
  have hA : 0 < ∏ w, N w ^ w.mult := Finset.prod_pos fun w _ => pow_pos (hN w) _
  have hB : 0 < ((FractionalIdeal.absNorm I : ℚ) : ℝ) * |(discr F : ℝ)| := by
    have : (0 : ℝ) < |((Algebra.norm ℚ β : ℚ) : ℝ)| *
        ((FractionalIdeal.absNorm I : ℚ) : ℝ) * |(discr F : ℝ)| := by
      exact_mod_cast one_pos.trans_le hnorm
    rw [mul_assoc] at this
    exact pos_of_mul_pos_right this (abs_nonneg _)
  have hle : (∏ w, N w ^ w.mult) / (((FractionalIdeal.absNorm I : ℚ) : ℝ) * |(discr F :
      ℝ)|) ≤ P := by
    rw [hP, div_le_iff₀ hB, mul_assoc]
    have : (1 : ℝ) ≤ |((Algebra.norm ℚ β : ℚ) : ℝ)| *
        (((FractionalIdeal.absNorm I : ℚ) : ℝ) * |(discr F : ℝ)|) := by
      rw [← mul_assoc]; exact_mod_cast hnorm
    push_cast at this ⊢
    nlinarith
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun w _ =>
      pow_nonneg (mul_nonneg (hN w).le (apply_nonneg _ _)) _
  have key : √(d : ℝ) * P ^ (d : ℝ)⁻¹ ≤ ‖y‖ := by
    rw [← pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hP0 _))
        (norm_nonneg _)
      two_ne_zero, mul_pow,
      Real.sq_sqrt hd.le]
    linarith
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc _ ≤ √(d : ℝ) * P ^ (d : ℝ)⁻¹ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg hA.le hB.le) hle (inv_nonneg.mpr hd.le)) (Real.sqrt_nonneg _)
    _ ≤ ‖y‖ := key

end Arithmetic.AllDegreesForm
end
end

/- P.M43222 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module

section PairComm
variable (F : Type) [Field F] [NumberField F]
def indicator2 : ℕ := Nat.clog 2 (finrank ℚ F) + 2
def logAux_4 : ℝ := Real.log (3 * finrankExp F) + logRootDiscr F
end PairComm

def valueAux {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (c : Finset (Fin r) → ℤ) : R :=
  ∑ J, (c J : R) * phaseAux s ∅ J

structure NumFieldLiftValueHouseData {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) (Λ : ℝ) :
    Prop where
  lift : ∀ x : 𝓞 F, ∃ c, valueAux s c = x ∧ ∀ J, |(c J : ℝ)| ≤ Real.exp Λ * (1 + house (x : F))
  opTgt : ∀ x : Finset (Fin r) → ℝ, (∀ φ : F →+* ℂ, ∑ J,
      (x J : ℂ) * phaseAux (fun i => φ (s i)) ∅ J = 0) →
    ∃ c, valueAux s c = 0 ∧ ∀ J, |x J - c J| ≤ Real.exp Λ

def NumFieldIndicatorEq_3 : Prop := ∀ (F : Type) [Field F] [NumberField F],
    ∃ (r : ℕ) (s : Fin r → 𝓞 F), r ≤ 7 * indicator2 F ∧
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp (200 * indicator2 F * logAux_4 F)) ∧
  NumFieldLiftValueHouseData s (10 ^ 5 * indicator2 F ^ 2 * logAux_4 F)

def phaseAux_6 {R : Type} [CommRing R] {r m : ℕ} (s : Fin r → R)
    (g : Matrix (CardCarrier_2 m r) (CardCarrier_2 m r) R) (I : CardCarrier_2 m r)
    (c : Finset (Fin r) → ℤ) : R := ∑ I', g I I' * ∑ J, (c J : R) * phaseAux s I'.1 J

def ExpCard {r : ℕ} (ℓ : ℝ) (c : Finset (Fin r) → ℤ) (B : ℝ) : Prop :=
  ∀ J, |(c J : ℝ)| * Real.exp (ℓ * J.card) ≤ B

structure NumFieldMatrixUnitHouseData {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) (m : ℕ)
    (ℓ H E : ℝ) where
  g : Matrix (CardCarrier_2 m r) (CardCarrier_2 m r) (𝓞 F)
  unit : IsUnit g.det
  adapted : ∀ I I', g I I' ≠ 0 → I'.1.card ≤ I.1.card
  rank : CardCarrier_2 m r → ℕ
  rank_inj : Function.Injective rank
  step : CardCarrier_2 m r → 𝓞 F
  finsuppDistinct : ∀ I, step I ≠ 0 ∧ house ((step I : 𝓞 F) : F) ≤ Real.exp H
  wt : CardCarrier_2 m r → ℝ
  eNNRealLeMul : ∀ I, |wt I| ≤ H
  shift : ∀ I (N : ℤ), ∃ c, valueAux s c = 0 ∧ phaseAux_6 s g I c = N * step I ∧
      (∀ I', rank I < rank I' → phaseAux_6 s g I' c = 0) ∧
    ExpCard ℓ c (|(N : ℝ)| * Real.exp (wt I) + Real.exp H)
  total : ∑ I, ((m : ℝ) - I.1.card) * (wt I - ℓ * I.1.card) ≤ E

structure NumFieldRLeIndicatorEqData (F : Type) [Field F] [NumberField F] (n K : ℕ) (H T : ℝ) where
  r : ℕ
  r_le : r ≤ 40 * n * indicator2 F
  s : Fin r → 𝓞 F
  ℓ : ℝ
  normLeHeight : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  weight : 0 ≤ ℓ ∧ ℓ * r ≤ H
  off : ∀ i (v : ℤ), |v| ≤ K → s i ≠ v
  lift : ∀ x : 𝓞 F, ∃ c, valueAux s c = x ∧ ExpCard ℓ c (Real.exp T * house (x : F) + Real.exp H)
  flag : ∀ m, m ≤ n → NumFieldMatrixUnitHouseData s m ℓ H (n ^ 5 * logAux_4 F + T)

def indicatorEqLog (F : Type) [Field F] [NumberField F] (n K : ℕ) : ℝ :=
  10 ^ 12 * n ^ 6 * indicator2 F ^ 2 * (logAux_4 F + Real.log (K + 1))
def indicatorEq_3 (F : Type) [Field F] [NumberField F] (n : ℕ) : ℝ := (100 * n * indicator2 F) ^ (n + 3)

def NumFieldIndicatorEq : Prop := ∀ (F : Type) [Field F] [NumberField F] (n K : ℕ), 0 < n →
  Nonempty (NumFieldRLeIndicatorEqData F n K (indicatorEqLog F n K) (indicatorEq_3 F n))

end Arithmetic.AllDegreesForm
end
end

/- P.M42151 -/
section
namespace Arithmetic.AllDegreesForm
open NumberField Module

/-- 对闵可夫斯基判别式下界取对数，得到域次数的线性上界。 -/
theorem finrankLeLog_2 (F : Type) [Field F] [NumberField F] :
    (finrank ℚ F : ℝ) ≤ 2 * (1 + Real.log |(discr F : ℝ)|) := by
  set d := finrank ℚ F
  have hD1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have hLogNonneg : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD1
  rcases Nat.lt_or_ge 1 d with hd | hd
  · have hM : (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ d ≤ |(discr F : ℝ)| := by
      have h := abs_discr_ge hd
      rwa [Int.cast_abs] at h
    have hpos : 0 < (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ d := by positivity
    have hl := Real.log_le_log hpos hM
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
    have h1 : -1 ≤ Real.log (4 / 9 : ℝ) := by
      have e1 : Real.log (4 / 9 : ℝ) = 2 * Real.log (2 / 3) := by
        rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.log_pow]
        norm_num
      have e2 : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2) := by
        rw [← Real.log_inv]
        norm_num
      have h32 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
      linarith
    have h2 : 1 / 2 ≤ Real.log (3 * Real.pi / 4) := by
      have hx : 0 < 4 / (3 * Real.pi) := by positivity
      have hle := Real.log_le_sub_one_of_pos hx
      have e : Real.log (4 / (3 * Real.pi)) = -Real.log (3 * Real.pi / 4) := by
        rw [← Real.log_inv, inv_div]
      have finsuppSingle_53 : 4 / (3 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_gt_three]
      linarith
    have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hmul : (d : ℝ) * (1 / 2) ≤ d * Real.log (3 * Real.pi / 4) :=
      mul_le_mul_of_nonneg_left h2 hd0Aux
    linarith
  · have h : (d : ℝ) ≤ 1 := by exact_mod_cast hd
    linarith

end Arithmetic.AllDegreesForm

namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial IsDedekindDomain

/-- 各素理想的绝对范数为正整数，故对数根基非负。 -/
theorem abcStatementNonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.logarithmicRadical x := by
  unfold AbcStatement.logarithmicRadical
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

/-- 把 x 和 x−1 的赋值化为分子、分母及其差的整赋值之商。 -/
private lemma valuationEqIntVal {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F))
    (a b : 𝓞 F) (hb : b ≠ 0) :
    v.valuation F ((a : F) / b) = v.intValuation a / v.intValuation b ∧
      v.valuation F ((a : F) / b - 1) = v.intValuation (a - b) / v.intValuation b := by
  have hb' : (b : F) ≠ 0 := by exact_mod_cast hb
  have hsub : (a : F) / b - 1 = ((a - b : 𝓞 F) : F) / b := by
    push_cast
    field_simp
  rw [hsub, map_div₀, map_div₀]
  simp only [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, and_self]

/-- 非零主理想只有有限多个素因子，因而相关的素位集有限。 -/
private lemma heightOneSpectrumStrictBound_3 {F : Type} [Field F] [NumberField F] (r : 𝓞 F)
    (hr : r ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.intValuation r < 1}.Finite := by
  simp_rw [HeightOneSpectrum.intValuation_lt_one_iff_dvd]
  exact Ideal.finite_factors (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])

/-- 在三次型的计数中出现的素位都对对数根基有贡献。由有限和单调性得界。 -/
theorem mulLeAbcStatement {F : Type} [Field F] [NumberField F] (a b : 𝓞 F) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) :
    heightOneSpectrumIntVal_2 3 (X 0 * X 1 * (X 0 - X 1)) a b ≤ AbcStatement.logarithmicRadical ((a : F) / b) := by
  unfold heightOneSpectrumIntVal_2 AbcStatement.logarithmicRadical
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have heval : MvPolynomial.eval ![a, b] (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)) =
      a * b * (a - b) := by simp
  simp only [heval]
  have hr : a * b * (a - b) ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.mpr hab)
  have indepAux_39 : {v : HeightOneSpectrum (𝓞 F) |
      v.intValuation (a * b * (a - b)) < max (v.intValuation a) (v.intValuation b) ^ 3} ⊆
      {v | v.valuation F ((a : F) / b) ≠ 1 ∨ v.valuation F ((a : F) / b - 1) ≠ 1} := by
    intro v hvAux
    simp only [Set.mem_ofPred_eq] at hvAux ⊢
    by_contra! h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨e1, e2⟩ := valuationEqIntVal v a b hb
    have hbv : v.intValuation b ≠ 0 := v.intValuation_ne_zero b hb
    rw [e1, div_eq_one_iff_eq hbv] at h1
    rw [e2, div_eq_one_iff_eq hbv] at h2
    rw [map_mul, map_mul, h1, h2, max_self, pow_three, mul_assoc] at hvAux
    exact lt_irrefl _ hvAux
  have hRS : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F ((a : F) / b) ≠ 1 ∨ v.valuation F ((a : F) / b - 1) ≠ 1} ⊆
      {v | v.intValuation (a * b * (a - b)) < 1} := by
    intro v hvAux
    simp only [Set.mem_ofPred_eq] at hvAux ⊢
    by_contra h
    rw [HeightOneSpectrum.intValuation_lt_one_iff_mem] at h
    have h3 : a - b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_left _ _ h')
    have h2 : b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h'))
    have h1 : a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h'))
    obtain ⟨e1, e2⟩ := valuationEqIntVal v a b hb
    rw [← HeightOneSpectrum.intValuation_eq_one_iff] at h1 h2 h3
    rw [e1, e2, h1, h2, h3, div_one] at hvAux
    simp at hvAux
  have hS := heightOneSpectrumStrictBound_3 (a * b * (a - b)) hr
  change ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
      v.intValuation (a * b * (a - b)) < max (v.intValuation a) (v.intValuation b) ^ 3},
      Real.log (Ideal.absNorm v.asIdeal) ≤
    ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F ((a : F) / b) ≠ 1 ∨ v.valuation F ((a : F) / b - 1) ≠ 1},
      Real.log (Ideal.absNorm v.asIdeal)
  rw [finsum_mem_eq_finite_toFinset_sum _ (hS.subset (indepAux_39.trans hRS)),
    finsum_mem_eq_finite_toFinset_sum _ (hS.subset hRS)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by simpa using indepAux_39)
    fun _ _ _ => Real.log_natCast_nonneg _

end Arithmetic.AllDegreesForm

namespace Arithmetic.AllDegreesForm
open MvPolynomial

/-- 用总次数为一且存在单位系数证明 X−Y 不可约。 -/
private theorem irreducibleMvPoly (K : Type) [Field K] :
    Irreducible (X 0 - X 1 : MvPolynomial (Fin 2) K) := by
  have hc : (X 0 - X 1 : MvPolynomial (Fin 2) K).coeff (Finsupp.single 0 1) = 1 := by
    have hNeA : (Finsupp.single (1 : Fin 2) 1) ≠ Finsupp.single 0 1 := by
      rw [Ne, Finsupp.single_left_inj one_ne_zero]; decide
    simp [coeff_X, hNeA]
  refine irreducible_of_totalDegree_eq_one (le_antisymm ?_ ?_) fun x hx => ?_
  · exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  · have h := le_totalDegree (mem_support_iff.mpr (by rw [hc]; exact one_ne_zero))
    rwa [Finsupp.sum_single_index rfl] at h
  · exact isUnit_of_dvd_one (hc ▸ hx _)

/-- 在一个多项式为零而另一个非零的点代入，排除整除关系。 -/
private theorem qDivisibility_2 {K : Type} [Field K] {p q : MvPolynomial (Fin 2) K}
    (f : Fin 2 → K) (hp : eval f p = 0) (hq : eval f q ≠ 0) : ¬ p ∣ q := fun h =>
  hq (zero_dvd_iff.mp (hp ▸ map_dvd (eval f) h))

/-- 三个不可约一次因子两两互素，故其乘积没有平方因子。 -/
theorem squarefreeMvPoly_2 (K : Type) [Field K] :
    Squarefree (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) K) := by
  have h0 : Irreducible (X 0 : MvPolynomial (Fin 2) K) := X_prime.irreducible
  have h1 : Irreducible (X 1 : MvPolynomial (Fin 2) K) := X_prime.irreducible
  have h01Aux : IsRelPrime (X 0 : MvPolynomial (Fin 2) K) (X 1) :=
    h0.isRelPrime_iff_not_dvd.mpr (qDivisibility_2 ![0, 1] (by simp) (by simp))
  have h0d : IsRelPrime (X 0 : MvPolynomial (Fin 2) K) (X 0 - X 1) :=
    h0.isRelPrime_iff_not_dvd.mpr (qDivisibility_2 ![0, 1] (by simp) (by simp))
  have lamAux_83 : IsRelPrime (X 1 : MvPolynomial (Fin 2) K) (X 0 - X 1) :=
    h1.isRelPrime_iff_not_dvd.mpr (qDivisibility_2 ![1, 0] (by simp) (by simp))
  exact squarefree_mul_iff.mpr ⟨h0d.mul_left lamAux_83,
    squarefree_mul_iff.mpr ⟨h01Aux, h0.squarefree, h1.squarefree⟩,
    (irreducibleMvPoly K).squarefree⟩

end Arithmetic.AllDegreesForm
end

/- P.M92255 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

/-- 选取 e 使 ψ (e j) = b' j。 -/
theorem existsBasis_2 {M E : Type} [AddCommGroup M] [AddCommGroup E]
    [Module ℝ E] {n : ℕ}
    (ψ : M →+ E) (hψ : Function.Injective ψ) (v : Basis (Fin n) ℤ M)
    (hvAux : LinearIndependent ℝ (ψ ∘ v))
    (b' : Fin n → E) (hspanA : Submodule.span ℤ (Set.range b') =
        Submodule.span ℤ (Set.range (ψ ∘ v))) :
    ∃ e : Basis (Fin n) ℤ M, ∀ j, ψ (e j) = b' j := by
  have hR : Submodule.span ℝ (Set.range b') = Submodule.span ℝ (Set.range (ψ ∘ v)) := by
    rw [← Submodule.span_span_of_tower ℤ ℝ (Set.range b'), hspanA, Submodule.span_span_of_tower]
  have hb : LinearIndependent ℝ b' := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hR, ← Set.finrank]
    exact (linearIndependent_iff_card_eq_finrank_span.1 hvAux)
  have hU : ArithAllDegreesFormCond_18 (1 : Matrix (Fin n) (Fin n) ℤ) :=
    ⟨fun i => Matrix.one_apply_eq i, fun i j hij => Matrix.one_apply_ne hij.ne⟩
  obtain ⟨e, he⟩ := sumEq_54 ψ hψ v b' hb hspanA 1 hU
  refine ⟨e, fun j => ?_⟩
  rw [he j]
  simp [Matrix.one_apply]

end Arithmetic.AllDegreesForm
end
end

/- P.M46991 -/
section
namespace Arithmetic.AllDegreesForm.BoundedDegree
open NumberField Module AbcStatement

/-- 对数根基的系数为 1+1/(t+1)。二层幂塔乘以根判别式对数与次数对数幂之和，给出余项。 -/
def InequalityFixedDegree : Prop := ∀ (t : ℕ) (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  ht x ≤ (1 + 1 / ((t : ℝ) + 1)) * logarithmicRadical x + (tower 2 (2 ^ 16 * (t + 2)) : ℕ) *
    (Real.log |(discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ 2 ^ (2 ^ 13 * (t + 2)))

end Arithmetic.AllDegreesForm.BoundedDegree
end

/- P.M48689 -/
section
open UniqueFactorizationMonoid

namespace APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory
variable {r m : ℕ}

def idlInc (r v : ℕ) : Fin (r ^ 2 + 1) := if h : v ≤ r ^ 2 then ⟨v, Nat.lt_succ_of_le h⟩ else 0
def down (r v : ℕ) : ℕ := if v ≤ r ^ 2 then 1 else v / r
def ex (r : ℕ) (j : Fin (r ^ 2 + 1)) : ℕ := if j = 0 then r else j
def zRange (r m : ℕ) (j : Fin (r ^ 2 + 1)) : ℕ :=
  ∏ l ∈ m.primeFactors with idlInc r (m.factorization l) = j, l ^ down r (m.factorization l)

theorem mulMemBall (hr : 1 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j ∧ ex r j ≤ r ^ 2 := by
  unfold ex
  split_ifs with h
  · exact ⟨hr, Nat.le_self_pow two_ne_zero r⟩
  · exact ⟨Nat.pos_of_ne_zero fun e => h (Fin.ext e), Nat.le_of_lt_succ j.2⟩

private theorem idealInclusionEq_17 {v : ℕ} (hvAux : 0 < v) (h : v ≤ r ^ 2) : ex r (idlInc r v) = v ∧ down r v = 1 := by
  have : (⟨v, Nat.lt_succ_of_le h⟩ : Fin (r ^ 2 + 1)) ≠ 0 := fun e => hvAux.ne' (congrArg Fin.val e)
  simp only [ex, idlInc, down, h, ↓reduceDIte, ↓reduceIte, this, and_self]

private theorem idealInclusionEq_14 {v : ℕ} (h : r ^ 2 < v) : ex r (idlInc r v) = r ∧ down r v = v / r := by
  simp only [ex, idlInc, down, h.not_ge, ↓reduceDIte, ↓reduceIte, and_self]

private theorem idealInclusionLeV {v : ℕ} (hvAux : 0 < v) : ex r (idlInc r v) * down r v ≤ v := by
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(idealInclusionEq_17 hvAux h).2, (idealInclusionEq_17 hvAux h).1, mul_one]
  · rw [(idealInclusionEq_14 h).2, (idealInclusionEq_14 h).1]
    exact Nat.mul_div_le v r

private theorem mulLeIdealInclusion (hr : 1 ≤ r) {v : ℕ} (hvAux : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (idlInc r v) : ℝ) - 1) * down r v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(idealInclusionEq_17 hvAux h).2, (idealInclusionEq_17 hvAux h).1, Nat.cast_one, mul_one]
    exact sub_le_self _ (by positivity)
  · rw [(idealInclusionEq_14 h).2, (idealInclusionEq_14 h).1]
    have h₁ : (v : ℝ) ≤ r * (v / r : ℕ) + r := by exact_mod_cast (Nat.lt_mul_div_succ v hr).le
    have h₂ : ((v / r : ℕ) : ℝ) ≤ v / r := Nat.cast_div_le
    have h₃ : (r : ℝ) ≤ v / r := by
      rw [le_div_iff₀ hr', ← sq]
      exact_mod_cast h.le
    have h₄ : 2 / (r : ℝ) * v = 2 * (v / r) := by ring
    linarith

theorem clsPos (j : Fin (r ^ 2 + 1)) : 0 < zRange r m j :=
  Finset.prod_pos fun _ hl => pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hl).1) _

private theorem factorizationPos {l : ℕ} (hl : l ∈ m.primeFactors) : 0 < m.factorization l :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hl)

theorem powDvdM (hm : m ≠ 0) (j : Fin (r ^ 2 + 1)) : zRange r m j ^ ex r j ∣ m := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [zRange, ← Finset.prod_pow]
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ (fun l => l ^ m.factorization l) fun l hl => ?_)
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  obtain ⟨hl', e⟩ := Finset.mem_filter.1 hl
  rw [← pow_mul, mul_comm, ← e]
  exact pow_dvd_pow _ (idealInclusionLeV (factorizationPos hl'))

theorem clsDvdNatAbs (hr : 1 ≤ r) (hm : m ≠ 0) (j : Fin (r ^ 2 + 1)) : zRange r m j ∣ m :=
  (dvd_pow_self _ (Nat.ne_of_gt (mulMemBall hr j).1)).trans (powDvdM hm j)

theorem coprimeAux_4 {j j' : Fin (r ^ 2 + 1)} (h : j ≠ j') : Nat.Coprime (zRange r m j) (zRange r m j') := by
  refine Nat.Coprime.prod_left fun l hl => Nat.Coprime.prod_right fun l' hl' => ?_
  obtain ⟨hl, e⟩ := Finset.mem_filter.1 hl
  obtain ⟨hl', e'⟩ := Finset.mem_filter.1 hl'
  refine Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hl) (Nat.prime_of_mem_primeFactors hl') ?_
  rintro rfl
  exact h (e.symm.trans e')

private theorem logEqPrimeFactors_3 (g : Fin (r ^ 2 + 1) → ℝ) : ∑ j, Real.log (zRange r m j) * g j =
    ∑ l ∈ m.primeFactors, g (idlInc r (m.factorization l)) * down r (m.factorization l) * Real.log l := by
  rw [← Finset.sum_fiberwise m.primeFactors fun l => idlInc r (m.factorization l)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zRange, Nat.cast_prod, Real.log_prod fun l hl => ?_, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [(Finset.mem_filter.1 hl).2, Nat.cast_pow, Real.log_pow]
    ring
  · exact Nat.cast_ne_zero.2 (pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hl).1) _).ne'

private theorem logEqPrimeFactors (m : ℕ) : Real.log m = ∑ l ∈ m.primeFactors, m.factorization l * Real.log l :=
  Real.log_nat_eq_sum_factorization m

private theorem logEqPrimeFactors_2 (m : ℕ) : Real.log (radical m : ℕ) = ∑ l ∈ m.primeFactors, Real.log l := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod,
    Real.log_prod fun l hl => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors hl).ne']

theorem logBound_66 : ∑ j, Real.log (zRange r m j) * ex r j ≤ Real.log m := by
  rw [logEqPrimeFactors_3, logEqPrimeFactors]
  refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg l)
  exact_mod_cast idealInclusionLeV (factorizationPos hl)

theorem logBound_234 (hr : 1 ≤ r) : Real.log m - Real.log (radical m : ℕ) - 2 / r * Real.log m ≤
    ∑ j, Real.log (zRange r m j) * ((ex r j : ℝ) - 1) := by
  rw [logEqPrimeFactors_3, logEqPrimeFactors_2, logEqPrimeFactors, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun l hl => ?_
  have := mul_le_mul_of_nonneg_right (mulLeIdealInclusion hr (factorizationPos hl)) (Real.log_natCast_nonneg l)
  linarith

theorem logEq_55 {m n : ℕ} (h : Nat.Coprime m n) :
    Real.log (radical (m * n) : ℕ) = Real.log (radical m : ℕ) + Real.log (radical n : ℕ) := by
  rw [radical_mul (Nat.coprime_iff_isRelPrime.1 h), Nat.cast_mul,
    Real.log_mul (Nat.cast_pos.2 (Nat.radical_pos m)).ne' (Nat.cast_pos.2 (Nat.radical_pos n)).ne']

end APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory
end

/- P.M79885 -/
section
section

open Polynomial

namespace Arithmetic.submoduleMatrix.ExplicitInequalities.Loc

section Weights

open MvPolynomial

variable (p : ℕ) [Fact p.Prime]

/-- 用归纳法证明关于乘方的断言。 -/
theorem isWeightedHomog_4 {σ : Type} (w : σ → ℕ) (e : ℕ)
    (F R : ℕ → MvPolynomial σ ℤ) (hF : ∀ n, bind₁ F (wittPolynomial p ℤ n) = R n)
    (hR : ∀ n, IsWeightedHomogeneous w (R n) (e * p ^ n)) (n : ℕ) :
    IsWeightedHomogeneous w (F n) (e * p ^ n) := by
  -- 对 n 作归纳，分别处理初始情形与归纳步骤。
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hsum : bind₁ F (wittPolynomial p ℤ n) =
      ∑ i ∈ Finset.range (n + 1), MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i) := by
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, bind₁_C_right, map_pow (bind₁ F), bind₁_X_right]
  rw [hF, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at hsum
  have hlowAux : IsWeightedHomogeneous w (∑ i ∈ Finset.range n,
      MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i)) (e * p ^ n) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h := (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul ((ih i hi').pow (p ^ (n - i)))
    convert h using 1
    rw [zero_add, smul_eq_mul, mul_left_comm, ← pow_add, Nat.sub_add_cancel hi'.le]
  have heq : MvPolynomial.C ((p : ℤ) ^ n) * F n = R n - ∑ i ∈ Finset.range n,
      MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i) := by
    rw [hsum]
    ring
  have htop : MvPolynomial.C ((p : ℤ) ^ n) * F n ∈ weightedHomogeneousSubmodule ℤ w
      (e * p ^ n) := by
    rw [heq]
    exact Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule ℤ w _ _).mpr (hR n))
      ((mem_weightedHomogeneousSubmodule ℤ w _ _).mpr hlowAux)
  intro m hm
  apply (mem_weightedHomogeneousSubmodule ℤ w _ _).mp htop
  rw [MvPolynomial.coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hm

def arithmeticAllDegreesForm_10 (δ ε : ℕ) : Fin 2 × ℕ → ℕ := fun x => (if x.1 = 0 then δ else ε) * p ^ x.2

omit [Fact p.Prime] in
theorem isWeightedHomogEqPow (δ ε : ℕ) (b : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (arithmeticAllDegreesForm_10 p δ ε) (rename (Prod.mk b) (wittPolynomial p ℤ n))
      ((if b = 0 then δ else ε) * p ^ n) := by
  rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul, rename_C, map_pow (rename (Prod.mk b)), rename_X]
  have h := (isWeightedHomogeneous_C (arithmeticAllDegreesForm_10 p δ ε) ((p : ℤ) ^ i)).mul
    ((isWeightedHomogeneous_X ℤ (arithmeticAllDegreesForm_10 p δ ε) (b, i)).pow (p ^ (n - i)))
  convert h using 1
  simp only [arithmeticAllDegreesForm_10]
  rw [zero_add, smul_eq_mul, mul_left_comm, ← pow_add, Nat.sub_add_cancel hi']

theorem isWeightedHomogWittVector_2 (δ n : ℕ) :
    IsWeightedHomogeneous (arithmeticAllDegreesForm_10 p δ δ) (WittVector.wittAdd p n) (δ * p ^ n) := by
  refine isWeightedHomog_4 p (arithmeticAllDegreesForm_10 p δ δ) δ (WittVector.wittAdd p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) + rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 + X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_add, bind₁_X_right, bind₁_X_right]
  · have h0 := isWeightedHomogEqPow p δ δ 0 n
    have h1 := isWeightedHomogEqPow p δ δ 1 n
    rw [ite_self] at h0 h1
    exact h0.add h1

/-- 改写后证明关于维特向量的断言。 -/
theorem isWeightedHomogWittVector (δ ε n : ℕ) :
    IsWeightedHomogeneous (arithmeticAllDegreesForm_10 p δ ε) (WittVector.wittMul p n) ((δ + ε) * p ^ n) := by
  refine isWeightedHomog_4 p (arithmeticAllDegreesForm_10 p δ ε) (δ + ε)
      (WittVector.wittMul p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 * X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_mul, bind₁_X_right, bind₁_X_right]
  · have h0 := isWeightedHomogEqPow p δ ε 0 n
    have h1 := isWeightedHomogEqPow p δ ε 1 n
    rw [ite_eq_left rfl] at h0
    rw [ite_eq_right (by decide)] at h1
    rw [add_mul]
    exact h0.mul h1

variable {p} {σ k : Type} [CommRing k]

end Weights

end Arithmetic.submoduleMatrix.ExplicitInequalities.Loc
end
end
