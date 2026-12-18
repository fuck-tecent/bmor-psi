import Conjectures.Goldbach.AlreadRationalInjection.Foundation.WittPolynomials

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：复用有理数根基界及数域判别式估计的移植成果，重排依赖，适配 4.36.0，补充中文说明。
每节编号对应 Arithmetic/project-13/src 中同名原文件，供第三项目的有理数单射证明使用。
-/

/-! 维特向量的指数运算与整性。 -/

/- P.M19226 -/
section
namespace APF.PPM.WCP.VarPderivCTheory
open Polynomial
section saturation
variable {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M]
/-- 用和定义 inrBd。 -/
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
/-- 化简后得到 W ≤ inrBd W。 -/
theorem iLeInrBound (W : Submodule A M) : W ≤ inrBd W := fun x hx => ⟨1, one_ne_zero, by simpa using hx⟩
/-- 改写后证明 x ∈ inrBd W。 -/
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
/-- 逐步推得 n ≤ m。 -/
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
/-- 将 mul、const 等组织成一组数据。 -/
structure ConstSaturation (T : A[X] →+ A[X]) : Prop where
  mul : ∀ f g, T (f * g) = f * T g + g * T f
  const : ∀ a, ∃ b, T (C a) = C b
  var : ∃ c, T X = C c
variable {T : A[X] →+ A[X]}
/-- 选取 b 使 T (a • f) = a • T f + b • f。 -/
theorem ConstSaturation.smul (h : ConstSaturation T) (a : A) : ∃ b : A, ∀ f, T (a • f) = a • T f + b • f := by
  obtain ⟨b, hb⟩ := h.const a
  exact ⟨b, fun f => by rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, h.mul, hb, mul_comm f]⟩
/-- 用归纳法证明 (T (X ^ k)).natDegree ≤ k。 -/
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
/-- 逐步推得 (T f).natDegree ≤ f.natDegree。 -/
theorem ConstSaturation.minpolyBd (h : ConstSaturation T) (f : A[X]) : (T f).natDegree ≤ f.natDegree := by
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
/-- 求出 ∑ i, g i • v i 的等价表达式。 -/
theorem sumEqMonom {d : ℕ} {v : Fin (d + 1) → A[X]} (hvAux : ∀ i, (v i).natDegree ≤ d) (g : Fin (d + 1) → A) :
    ∑ i, g i • v i =
      ∑ k : Fin (d + 1), monomial k (Matrix.vecMul g (Matrix.of fun i k : Fin (d + 1) => (v i).coeff k) k) := by
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [(v i).as_sum_range' (d + 1) (Nat.lt_succ_of_le (hvAux i)), Finset.sum_range, Finset.smul_sum]
  simp [smul_monomial]
/-- 改写后证明左端表达式等于 ∑ i, g i • v i。 -/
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
/-- 用反证法证明多项式次数的等式。 -/
theorem ConstSaturation.linearIndependentGtPow (h : ConstSaturation T) (hT : ∀ f, T^[p] f = derivative f) {f : A[X]} (hf : f ≠ 0)
    (hp : f.natDegree < p) : LinearIndependent A fun i : Fin (f.natDegree + 1) => T^[i] f := by
  by_contra hDepPos_3
  obtain ⟨m, hm, hvAux⟩ := inrBoundMembership (fun i => T^[i] f) hDepPos_3
  have hd : (T^[p] : A[X] → A[X]) = derivative := funext hT
  refine absurd (nLeM (v := fun i : Fin m => T^[i] f) (linearIndependentGtDerivative hf hp) fun i => ?_)
    (not_le.2 hm)
  rw [← hd, ← Function.iterate_mul]
  exact powMemInrBound T h.smul hvAux _
/-- 逐点验证矩阵的不等关系。 -/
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

/- P.M21827 -/
section
noncomputable section
namespace APF.PPM.WCP.FinsuppWt
open MvPolynomial
variable {σ τ : Type} {f : σ → τ} {e : σ → ℕ}
variable (f e) in
/-- 利用外延性证明 (up f e) 的单射性。 -/
theorem inj8 (hf : Function.Injective f) (he : ∀ v, e v ≠ 0) : Function.Injective (up f e) := by
  intro a b h
  ext v
  have := DFunLike.congr_fun h (f v)
  rw [mul229 hf, mul229 hf] at this
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (he v)) this
variable {K : Type} [CommRing K]
end APF.PPM.WCP.FinsuppWt
end
end

/- P.M07174 -/
section
open UniqueFactorizationMonoid
namespace APF
/-- 要求存在满足乘方条件的 K。 -/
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
/-- 限制 ht x 的上界。 -/
def SharpInequalityAt (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * (logarithmicRadical x + log |(discr F : ℝ)| / d) + C
/-- 要求存在 C 使 SharpInequalityAt d ε C。 -/
def SharpInequalityAtCond : Prop := ∀ ε > 0, ∀ d, ∃ C, SharpInequalityAt d ε C
/-- 要求 ℕ, Computable₂ C 等条件。 -/
def ComputableSharpInequalityAtCond : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ d n : ℕ,
    SharpInequalityAt d (1 / (n + 1)) (C d n)
end AbcStatement
end
end

/- P.M26075 -/
section
section
namespace AbcStatement
/-- 规定乘方所需满足的全称条件。 -/
def NaturalAbcWithCoarseTower : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 10 (2 ^ 15 * (n + 2)) : ℕ)
/-- 规定乘方所需满足的全称条件。 -/
def RelativeAbcWithCoarseTower : Prop := ∀ d n : ℕ, RelativeAt d (1 / (n + 1)) (tower 9 (2 ^ (d + 14) * (n + 2)) : ℕ)
end AbcStatement
end
end

/- P.M48689 -/
section
open UniqueFactorizationMonoid
namespace APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory
variable {r m : ℕ}
/-- 根据条件分段定义 idlInc。 -/
def idlInc (r v : ℕ) : Fin (r ^ 2 + 1) := if h : v ≤ r ^ 2 then ⟨v, Nat.lt_succ_of_le h⟩ else 0
/-- 以 if v ≤ r ^ 2 then 1 else v / r 定义此量。 -/
def down (r v : ℕ) : ℕ := if v ≤ r ^ 2 then 1 else v / r
/-- 以 if j = 0 then r else j 定义此量。 -/
def ex (r : ℕ) (j : Fin (r ^ 2 + 1)) : ℕ := if j = 0 then r else j
/-- 用素因子集定义 zRange。 -/
def zRange (r m : ℕ) (j : Fin (r ^ 2 + 1)) : ℕ :=
  ∏ l ∈ m.primeFactors with idlInc r (m.factorization l) = j, l ^ down r (m.factorization l)
/-- 分情况证明 1 ≤ ex r j 等条件。 -/
theorem mulMemBall (hr : 1 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j ∧ ex r j ≤ r ^ 2 := by
  unfold ex
  split_ifs with h
  · exact ⟨hr, Nat.le_self_pow two_ne_zero r⟩
  · exact ⟨Nat.pos_of_ne_zero fun e => h (Fin.ext e), Nat.le_of_lt_succ j.2⟩
/-- 化简后得到 ex r (idlInc r v) = v 等条件。 -/
private theorem idealInclusionEq_17 {v : ℕ} (hvAux : 0 < v) (h : v ≤ r ^ 2) : ex r (idlInc r v) = v ∧ down r v = 1 := by
  have : (⟨v, Nat.lt_succ_of_le h⟩ : Fin (r ^ 2 + 1)) ≠ 0 := fun e => hvAux.ne' (congrArg Fin.val e)
  simp only [ex, idlInc, down, h, ↓reduceDIte, ↓reduceIte, this, and_self]
/-- 化简后得到 ex r (idlInc r v) = r 等条件。 -/
private theorem idealInclusionEq_14 {v : ℕ} (h : r ^ 2 < v) : ex r (idlInc r v) = r ∧ down r v = v / r := by
  simp only [ex, idlInc, down, h.not_ge, ↓reduceDIte, ↓reduceIte, and_self]
/-- 改写后证明 ex r (idlInc r v) * down r v ≤ v。 -/
private theorem idealInclusionLeV {v : ℕ} (hvAux : 0 < v) : ex r (idlInc r v) * down r v ≤ v := by
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(idealInclusionEq_17 hvAux h).2, (idealInclusionEq_17 hvAux h).1, mul_one]
  · rw [(idealInclusionEq_14 h).2, (idealInclusionEq_14 h).1]
    exact Nat.mul_div_le v r
/-- 给出 (v : ℝ) - 1 - 2 / r * v 的上界。 -/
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
/-- 证明 zRange r m j 为正。 -/
theorem clsPos (j : Fin (r ^ 2 + 1)) : 0 < zRange r m j :=
  Finset.prod_pos fun _ hl => pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hl).1) _
/-- 证明 m.factorization l 为正。 -/
private theorem factorizationPos {l : ℕ} (hl : l ∈ m.primeFactors) : 0 < m.factorization l :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hl)
/-- 改写后证明 zRange r m j ^ ex r j ∣ m。 -/
theorem powDvdM (hm : m ≠ 0) (j : Fin (r ^ 2 + 1)) : zRange r m j ^ ex r j ∣ m := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [zRange, ← Finset.prod_pow]
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ (fun l => l ^ m.factorization l) fun l hl => ?_)
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  obtain ⟨hl', e⟩ := Finset.mem_filter.1 hl
  rw [← pow_mul, mul_comm, ← e]
  exact pow_dvd_pow _ (idealInclusionLeV (factorizationPos hl'))
/-- 逐步推得 zRange r m j ∣ m。 -/
theorem clsDvdNatAbs (hr : 1 ≤ r) (hm : m ≠ 0) (j : Fin (r ^ 2 + 1)) : zRange r m j ∣ m :=
  (dvd_pow_self _ (Nat.ne_of_gt (mulMemBall hr j).1)).trans (powDvdM hm j)
/-- 逐步推得关于Nat.Coprime的断言。 -/
theorem coprimeAux_4 {j j' : Fin (r ^ 2 + 1)} (h : j ≠ j') : Nat.Coprime (zRange r m j) (zRange r m j') := by
  refine Nat.Coprime.prod_left fun l hl => Nat.Coprime.prod_right fun l' hl' => ?_
  obtain ⟨hl, e⟩ := Finset.mem_filter.1 hl
  obtain ⟨hl', e'⟩ := Finset.mem_filter.1 hl'
  refine Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hl) (Nat.prime_of_mem_primeFactors hl') ?_
  rintro rfl
  exact h (e.symm.trans e')
/-- 求出 ∑ j, Real.log (zRange r m j) * g j 的等价表达式。 -/
private theorem logEqPrimeFactors_3 (g : Fin (r ^ 2 + 1) → ℝ) : ∑ j, Real.log (zRange r m j) * g j =
    ∑ l ∈ m.primeFactors, g (idlInc r (m.factorization l)) * down r (m.factorization l) * Real.log l := by
  rw [← Finset.sum_fiberwise m.primeFactors fun l => idlInc r (m.factorization l)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zRange, Nat.cast_prod, Real.log_prod fun l hl => ?_, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [(Finset.mem_filter.1 hl).2, Nat.cast_pow, Real.log_pow]
    ring
  · exact Nat.cast_ne_zero.2 (pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hl).1) _).ne'
/-- 求出 Real.log m 的等价表达式。 -/
private theorem logEqPrimeFactors (m : ℕ) : Real.log m = ∑ l ∈ m.primeFactors, m.factorization l * Real.log l :=
  Real.log_nat_eq_sum_factorization m
/-- 求出 Real.log (radical m : ℕ) 的等价表达式。 -/
private theorem logEqPrimeFactors_2 (m : ℕ) : Real.log (radical m : ℕ) = ∑ l ∈ m.primeFactors, Real.log l := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod,
    Real.log_prod fun l hl => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors hl).ne']
/-- 给出 ∑ j, Real.log (zRange r m j) * ex r j 的上界。 -/
theorem logBound_66 : ∑ j, Real.log (zRange r m j) * ex r j ≤ Real.log m := by
  rw [logEqPrimeFactors_3, logEqPrimeFactors]
  refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg l)
  exact_mod_cast idealInclusionLeV (factorizationPos hl)
/-- 用线性估计证明对数的比较关系。 -/
theorem logBound_234 (hr : 1 ≤ r) : Real.log m - Real.log (radical m : ℕ) - 2 / r * Real.log m ≤
    ∑ j, Real.log (zRange r m j) * ((ex r j : ℝ) - 1) := by
  rw [logEqPrimeFactors_3, logEqPrimeFactors_2, logEqPrimeFactors, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun l hl => ?_
  have := mul_le_mul_of_nonneg_right (mulLeIdealInclusion hr (factorizationPos hl)) (Real.log_natCast_nonneg l)
  linarith
/-- 求出 Real.log (radical (m * n) : ℕ) 的等价表达式。 -/
theorem logEq_55 {m n : ℕ} (h : Nat.Coprime m n) :
    Real.log (radical (m * n) : ℕ) = Real.log (radical m : ℕ) + Real.log (radical n : ℕ) := by
  rw [radical_mul (Nat.coprime_iff_isRelPrime.1 h), Nat.cast_mul,
    Real.log_mul (Nat.cast_pos.2 (Nat.radical_pos m)).ne' (Nat.cast_pos.2 (Nat.radical_pos n)).ne']
end APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory
end

/- P.M66337 -/
section
noncomputable section
namespace APF.PPM.WCP.BinDeg3
variable {σ : Type} {w : σ → ℝ}
/-- 改写后证明 Finsupp.weight w a 非负。 -/
theorem logNonneg5 (hw : ∀ v, 0 < w v) (a : σ →₀ ℕ) : 0 ≤ Finsupp.weight w a := by
  rw [Finsupp.weight_apply]
  exact Finset.sum_nonneg fun u _ => nsmul_nonneg (hw u).le _
variable [Finite σ]
/-- 以 (T + ∑ v ∈ s, w v) ^ s.card 为上界。 -/
theorem weightedPointsUpperBound (hw : ∀ v, 0 < w v) (s : Finset σ) : ∀ T : ℝ, 0 ≤ T →
    (s.card.factorial * ∏ v ∈ s, w v) * (pts w s (· ≤ T)).ncard ≤ (T + ∑ v ∈ s, w v) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => intro T hT; simp [pts4 (w := w) (P := (· ≤ T)) hT]
  | insert v s hvAux ih =>
    have hv0Aux := hw v
    have hS : 0 ≤ ∑ u ∈ s, w u := Finset.sum_nonneg fun u _ => (hw u).le
    rw [Finset.card_insert_of_notMem hvAux, Finset.prod_insert hvAux, Finset.sum_insert hvAux, Nat.factorial_succ]
    refine submFgIffFinDim hv0Aux fun T hrec hT => ?_
    rw [pts5 hw hvAux (T := T) fun _ hx => hx]
    simp only [← le_sub_iff_add_le]
    have h₁ := mul_le_mul_of_nonneg_left (ih T hT) (show (0 : ℝ) ≤ (s.card + 1) * w v by positivity)
    have h₂ : (((s.card + 1) * s.card.factorial : ℕ) * (w v * ∏ u ∈ s, w u)) *
        (pts w (insert v s) (· ≤ T - w v)).ncard ≤ (T + ∑ u ∈ s, w u) ^ (s.card + 1) := by
      rcases le_or_gt 0 (T - w v) with h | h
      · exact (hrec h h).trans_eq (by congr 1; ring)
      · have : pts w (insert v s) (· ≤ T - w v) = ∅ :=
          Set.eq_empty_of_forall_notMem fun a ha => absurd ((logNonneg5 hw a).trans ha.2) h.not_ge
        rw [this, Set.ncard_empty, Nat.cast_zero, mul_zero]
        positivity
    have h₃ := pow_add_mul_le_add_pow (add_nonneg hT hS) (b := w v) (by positivity) (s.card + 1)
    rw [Nat.add_sub_cancel, add_assoc, add_comm _ (w v)] at h₃
    push_cast at h₂ h₃ ⊢
    linarith
end APF.PPM.WCP.BinDeg3
end
end

/- P.M72677 -/
section
open scoped BigOperators
noncomputable section
namespace APF.PPM.WittGeo.RPosPiUnivIccTheory
/-- 用多项式估计证明乘方的比较关系。 -/
theorem sizeBound_8 {x : ℝ} (hx : 0 ≤ x) : ∀ n : ℕ, 2 * n * x ≤ 1 → (1 + x) ^ n ≤ 1 + 2 * n * x
  | 0, _ => by simp
  | n + 1, h => by
    push_cast at h ⊢
    have hn : 2 * n * x ≤ 1 := by linarith
    have ih := mul_le_mul_of_nonneg_right (sizeBound_8 hx n hn) (by linarith : 0 ≤ 1 + x)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hn hx]
/-- 逐步推得 (Δ + s) ^ n ≤ (1 + 2 * n * ε) * Δ ^ n。 -/
theorem powBoundAux_126 {Δ s ε : ℝ} {n : ℕ} (hΔ : 0 ≤ Δ) (hs : 0 ≤ s) (hε : 0 ≤ ε) (h : s ≤ ε * Δ) (hn : 2 * n * ε ≤ 1) :
    (Δ + s) ^ n ≤ (1 + 2 * n * ε) * Δ ^ n :=
  calc (Δ + s) ^ n ≤ ((1 + ε) * Δ) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    _ = (1 + ε) ^ n * Δ ^ n := mul_pow _ _ _
    _ ≤ (1 + 2 * n * ε) * Δ ^ n := mul_le_mul_of_nonneg_right (sizeBound_8 hε n hn) (pow_nonneg hΔ n)
/-- 逐步推得 (1 - n * ε) * Δ ^ n ≤ (Δ - s) ^ n。 -/
theorem powBoundAux_143 {Δ s ε : ℝ} (n : ℕ) (hΔ : 0 ≤ Δ) (hε : ε ≤ 1) (h : s ≤ ε * Δ) :
    (1 - n * ε) * Δ ^ n ≤ (Δ - s) ^ n :=
  calc (1 - n * ε) * Δ ^ n ≤ (1 - ε) ^ n * Δ ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hΔ n)
        simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -ε) (by linarith) n
    _ = ((1 - ε) * Δ) ^ n := (mul_pow _ _ _).symm
    _ ≤ (Δ - s) ^ n := pow_le_pow_left₀ (mul_nonneg (by linarith) hΔ) (by linarith) n
section Cells
variable {B : Type} [Fintype B] [DecidableEq B]
/-- 给出 framePre 的逐点定义。 -/
def framePre (q : B → ℝ) (a Δ : ℝ) : Finset (B → ℕ) :=
  Fintype.piFinset fun β => Finset.Ico ⌈a * q β⌉₊ ⌈(a + Δ) * q β⌉₊
variable {q : B → ℝ} {a Δ : ℝ}
/-- 改写后证明商的等价条件。 -/
theorem frameIffMul (hq : ∀ β, 1 ≤ q β) {t : B → ℕ} :
    t ∈ framePre q a Δ ↔ ∀ β, a ≤ t β / q β ∧ t β / q β < a + Δ := by
  rw [framePre, Fintype.mem_piFinset]
  refine forall_congr' fun β => ?_
  have pos : 0 < q β := one_pos.trans_le (hq β)
  rw [Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil, le_div_iff₀ pos, div_lt_iff₀ pos]
/-- 以 1 为上界。 -/
theorem icoCard {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |((Finset.Ico ⌈x⌉₊ ⌈x + y⌉₊).card : ℝ) - y| ≤ 1 := by
  rw [Nat.card_Ico, Nat.cast_sub (Nat.ceil_mono (le_add_of_nonneg_right hy)), abs_le]
  have h₁ := Nat.le_ceil x
  have h₂ := Nat.ceil_lt_add_one hx
  have h₃ := Nat.le_ceil (x + y)
  have h₄ := Nat.ceil_lt_add_one (add_nonneg hx hy)
  constructor <;> linarith
/-- 给出 ((framePre q a Δ).card : ℝ) 的上界。 -/
theorem insertLeSubfield (hq : ∀ β, 1 ≤ q β) (ha : 0 ≤ a) (hΔ : 0 ≤ Δ) :
    ((framePre q a Δ).card : ℝ) ≤ (∏ β, q β) * (Δ + 1) ^ Fintype.card B := by
  rw [framePre, Fintype.card_piFinset, Nat.cast_prod, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun β _ => Nat.cast_nonneg _) fun β _ => ?_
  have pos : 0 ≤ q β := zero_le_one.trans (hq β)
  have h := (abs_le.1 (icoCard (mul_nonneg ha pos) (mul_nonneg hΔ pos))).2
  rw [add_mul]
  linarith [hq β]
/-- 给出 (∏ β, q β) * (Δ - 1) ^ Fintype.card B 的上界。 -/
theorem cardLeFramePre (hq : ∀ β, 1 ≤ q β) (ha : 0 ≤ a) (hΔ : 1 ≤ Δ) :
    (∏ β, q β) * (Δ - 1) ^ Fintype.card B ≤ ((framePre q a Δ).card : ℝ) := by
  rw [framePre, Fintype.card_piFinset, Nat.cast_prod, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  have pos : ∀ β, 0 ≤ q β := fun β => zero_le_one.trans (hq β)
  refine Finset.prod_le_prod₀ (fun β _ => mul_nonneg (pos β) (sub_nonneg.2 hΔ)) fun β _ => ?_
  have h := (abs_le.1 (icoCard (mul_nonneg ha (pos β)) (mul_nonneg (zero_le_one.trans hΔ) (pos β)))).1
  rw [add_mul]
  linarith [hq β]
end Cells
section CastMatrixCond
variable {α : Type} {T : Finset α} {f : α → ℝ} {V c : ℝ}
/-- 选取 t 使 f t ≤ c。 -/
theorem sumBd12 (hV : 0 < V) (hT : V ≤ T.card) (hc : 0 ≤ c) (h : ∑ t ∈ T, f t ≤ V * c) : ∃ t ∈ T, f t ≤ c := by
  have ne : T.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 (hV.trans_le hT))
  refine Finset.exists_le_of_sum_le ne (h.trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hT hc
/-- 选取 t 使 c ≤ f t。 -/
theorem cBound_31 (ne : T.Nonempty) (hT : T.card ≤ V) (hc : 0 ≤ c) (h : V * c ≤ ∑ t ∈ T, f t) :
    ∃ t ∈ T, c ≤ f t := by
  refine Finset.exists_le_of_sum_le ne (le_trans ?_ h)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hT hc
end CastMatrixCond
/-- 选取 t 使 |m t - r| ≤ 5 * η * r。 -/
theorem jLeRk {α : Type} {T₁ T₂ : Finset α} {m k : α → ℝ} {V r η ε : ℝ} (hV : 0 < V) (hr : 0 < r)
    (hη : 0 ≤ η) (existsCongr : η ≤ 1 / 3) (hε : 0 < ε) (hε' : ε ≤ 1 / 15) (hk : ∀ t, 0 ≤ k t)
    (ne : T₁.Nonempty) (hCardLeExp_2 : T₁.card ≤ (1 + η) * V) (cellsAux_28 : (1 - η) * V ≤ T₂.card)
    (cells27 : (1 - η) * (V * r) ≤ ∑ t ∈ T₁, m t) (hSumLeAdd : ∑ t ∈ T₂, m t ≤ (1 + η) * (V * r))
    (hSumLeMul_2 : ∑ t ∈ T₁, k t ≤ η * ε * (V * r)) (step : ∀ t ∈ T₁, ∀ t' ∈ T₂, m t - k t ≤ m t') :
    ∃ t ∈ T₁, |m t - r| ≤ 5 * η * r ∧ k t ≤ 5 * η * r := by
  have hVr : 0 < V * r := mul_pos hV hr
  obtain ⟨t', ht', up⟩ : ∃ t' ∈ T₂, m t' ≤ (1 + 4 * η) * r := by
    refine sumBd12 (mul_pos (by linarith) hV) cellsAux_28 (by positivity) (hSumLeAdd.trans ?_)
    have : 1 + η ≤ (1 - η) * (1 + 4 * η) := by nlinarith
    nlinarith
  obtain ⟨t, ht, low⟩ : ∃ t ∈ T₁, ε * ((1 - 3 * η) * r) ≤ ε * m t - k t := by
    refine cBound_31 ne hCardLeExp_2 (mul_nonneg hε.le (mul_nonneg (by linarith) hr.le)) ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h₁ := mul_le_mul_of_nonneg_left cells27 hε.le
    have h₂ : 0 ≤ η ^ 2 * (ε * (V * r)) := by positivity
    nlinarith
  have mid := (step t ht t' ht').trans up
  have hMulEqMulNonneg_4 : 0 ≤ η * r := mul_nonneg hη hr.le
  have small : k t ≤ η * r := by
    have h₁ := mul_le_mul_of_nonneg_left mid hε.le
    have h₂ := mul_le_mul_of_nonneg_right hε' (hk t)
    have h₃ := mul_le_mul_of_nonneg_right hε' hMulEqMulNonneg_4
    nlinarith
  have facBd : (1 - 3 * η) * r ≤ m t := le_of_mul_le_mul_left (by linarith [hk t]) hε
  exact ⟨t, ht, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
end APF.PPM.WittGeo.RPosPiUnivIccTheory
end
end

/- P.M28137 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
/-- 证明 (0 : ℝ) < p。 -/
private theorem castPosOutLt : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
omit [Fact p.Prime] in
/-- 求出 idlEqP p ω a 的等价表达式。 -/
private theorem supp6 (ω : ι → ℝ) (a : ProjH dep) :
    idlEqP p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * natBd p v) := by
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
omit [Fact p.Prime] in
/-- 求出 idlEqP p (fun l => ω₁ l + ω₂ l) a 的等价表达式。 -/
private theorem addEq_111 (ω₁ ω₂ : ι → ℝ) (a : ProjH dep) :
    idlEqP p (fun l => ω₁ l + ω₂ l) a = idlEqP p ω₁ a + idlEqP p ω₂ a := by
  simp only [supp6, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring
/-- 改写后证明 natBd p v ≤ 1。 -/
theorem natBd_le_one (v : inrE dep) : natBd p v ≤ 1 := by
  rw [natBd, div_le_one (pow_pos castPosOutLt _)]
  exact pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) v.2
section ring
variable {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} {Q R : psIdl K dep}
/-- 证明 Q * R ∈ smDep6 p dep K ω (γ + γ')。 -/
theorem smDep_mul_smDepLt (h : Q ∈ smDep p dep K ω γ) (h' : R ∈ smDep6 p dep K ω γ') : Q * R ∈ smDep6 p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := suppEqAdd ha
  exact (mLeAdd ω b c).trans_lt (add_lt_add_of_le_of_lt (depIffSupp.1 h b hb) (depIffSupp4.1 h' c hc))
variable [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι] in
/-- 证明Q的等价条件。 -/
private theorem depIff7 {y : Pt p ι K} : Q ∈ smDep4 dep K y ω γ ↔ algIndepEqZero dep K y Q ∈ smDep7 p dep K ω γ := Iff.rfl
/-- 用线性估计证明 Q ∈ smDep4 dep K y ω₁ γ。 -/
theorem qMemDep_10 {y : Pt p ι K} {ω₁ ω₂ : ι → ℝ} (h₂ : ∀ l, 0 ≤ ω₂ l) (hω : ∀ l, ω l ≤ ω₁ l + ω₂ l)
    (h : Q ∈ smDep4 dep K y ω (γ + γ')) (h' : Q ∈ smDep6 p dep K ω₂ γ') : Q ∈ smDep4 dep K y ω₁ γ := by
  refine depIff7.2 (depIffSupp5.2 fun a ha => ?_)
  have h1 : γ + γ' < idlEqP p ω a := depIffSupp5.1 (depIff7.1 h) a ha
  have h2 : idlEqP p ω₂ a < γ' := depIffSupp4.1 (depMem16 h₂ y h') a ha
  have h3 : idlEqP p ω a ≤ idlEqP p ω₁ a + idlEqP p ω₂ a := (suppLeSumLe hω a).trans_eq (addEq_111 ω₁ ω₂ a)
  linarith
end ring
section field
variable {K : Type} [Field K] [Finite ι] {N : ℝ}
variable (p dep K) in
/-- 用零化子定义 mvPolyIffAeval。 -/
def mvPolyIffAeval (N : ℝ) (b : Submodule K (DualCarrier p dep K N)) : Submodule K (psIdl K dep) :=
  b.dualCoannihilator.map (smDep5 p dep K N).subtype
/-- 改写后证明左端表达式等于 M ⊓ smDep5 p dep K N。 -/
theorem depEq_12 (M : Submodule K (psIdl K dep)) : mvPolyIffAeval p dep K N (natEqPoly p dep K N M) = M ⊓ smDep5 p dep K N := by
  rw [mvPolyIffAeval, natEqPoly, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.map_comap_subtype, inf_comm]
/-- 求出 mvPolyIffAeval p dep K N (a ⊔ b) 的等价表达式。 -/
theorem depEq_34 (a b : Submodule K (DualCarrier p dep K N)) : mvPolyIffAeval p dep K N (a ⊔ b) = mvPolyIffAeval p dep K N a ⊓ mvPolyIffAeval p dep K N b := by
  rw [mvPolyIffAeval, Submodule.dualCoannihilator_sup_eq, Submodule.map_inf _ (smDep5 p dep K N).injective_subtype]
  rfl
/-- 求出 (a ⊓ b).dualCoannihilator 的等价表达式。 -/
private theorem dualCoannihilatorEq {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (a b : Submodule K (Module.Dual K V)) :
    (a ⊓ b).dualCoannihilator = a.dualCoannihilator ⊔ b.dualCoannihilator := by
  rw [← Subspace.dualAnnihilator_inj, Submodule.dualAnnihilator_sup_eq]
  simp only [Subspace.dualCoannihilator_dualAnnihilator_eq]
/-- 求出 mvPolyIffAeval p dep K N (a ⊓ b) 的等价表达式。 -/
theorem depEq_53 (a b : Submodule K (DualCarrier p dep K N)) : mvPolyIffAeval p dep K N (a ⊓ b) = mvPolyIffAeval p dep K N a ⊔ mvPolyIffAeval p dep K N b := by
  rw [mvPolyIffAeval, dualCoannihilatorEq, Submodule.map_sup]
  rfl
/-- 改写后证明a的等价条件。 -/
theorem depIff {a b : Submodule K (DualCarrier p dep K N)} : a ≤ b ↔ mvPolyIffAeval p dep K N b ≤ mvPolyIffAeval p dep K N a := by
  rw [mvPolyIffAeval, mvPolyIffAeval, Submodule.map_le_map_iff_of_injective (smDep5 p dep K N).injective_subtype,
    ← Subspace.dualAnnihilator_le_dualAnnihilator_iff (W := a.dualCoannihilator), Subspace.dualCoannihilator_dualAnnihilator_eq,
    Subspace.dualCoannihilator_dualAnnihilator_eq]
/-- 证明 K (mvPolyIffAeval p dep K N b) 的有限性。 -/
private theorem depAux_87 (b : Submodule K (DualCarrier p dep K N)) : Module.Finite K (mvPolyIffAeval p dep K N b) :=
  Module.Finite.map _ _
/-- 改写后证明左端表达式等于 Module.finrank K (smDep5 p dep K N)。 -/
private theorem finrankEq_60 (b : Submodule K (DualCarrier p dep K N)) :
    Module.finrank K b + Module.finrank K (mvPolyIffAeval p dep K N b) = Module.finrank K (smDep5 p dep K N) := by
  rw [mvPolyIffAeval, Submodule.finrank_map_subtype_eq, Subspace.finrank_add_finrank_dualCoannihilator_eq]
/-- 给出 Module.finrank K M + Module.finrank K b 的上界。 -/
theorem finrankBound_25 {a b : Submodule K (DualCarrier p dep K N)} {M : Submodule K (psIdl K dep)} (hb : M ≤ mvPolyIffAeval p dep K N b)
    (ha : Disjoint M (mvPolyIffAeval p dep K N a)) :
    Module.finrank K M + Module.finrank K b ≤ Module.finrank K ↥(a ⊔ b) := by
  have := depAux_87 b
  have := depAux_87 (a ⊔ b)
  have : Module.Finite K M := Submodule.finiteDimensional_of_le hb
  have hle : M ⊔ mvPolyIffAeval p dep K N (a ⊔ b) ≤ mvPolyIffAeval p dep K N b := sup_le hb (depIff.1 le_sup_right)
  have hdis : M ⊓ mvPolyIffAeval p dep K N (a ⊔ b) = ⊥ := (ha.mono_right (depIff.1 le_sup_left)).eq_bot
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq M (mvPolyIffAeval p dep K N (a ⊔ b))
  rw [hdis, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_mono hle
  have h3 := finrankEq_60 b
  have h4 := finrankEq_60 (a ⊔ b)
  omega
/-- 逐点验证w的等价条件。 -/
private theorem depIff_6 [DecidableEq ι] (γ : ℝ) : ∃ (w : inrE dep → ℕ) (s : ℕ),
    ∀ Q : psIdl K dep, Q ∈ smDep7 p dep K 1 γ ↔ WVD.SuppFinsupp w s Q := by
  have := Fintype.ofFinite ι
  let n := Finset.univ.sup dep
  have hn : ∀ l, dep l ≤ n := fun l => Finset.le_sup (Finset.mem_univ l)
  have honeA : valLtOne2 (Finset.univ : Finset ι) = 1 := funext fun l => ite_eq_left (Finset.mem_univ l)
  refine ⟨dep3 p n Finset.univ, (⌊γ * (p : ℝ) ^ n / p⌋ + 1).toNat, fun Q => ?_⟩
  refine forall₂_congr fun a _ => ?_
  have hw := finsuppEqPow (p := p) hn Finset.univ a
  rw [honeA] at hw
  rw [Int.toNat_le, Int.add_one_le_iff, Int.floor_lt, Int.cast_natCast, div_lt_iff₀ castPosOutLt, hw,
    mul_lt_mul_iff_left₀ (pow_pos castPosOutLt n)]
  rfl
/-- 改写后证明 Q ∈ smDep4 dep K y 1 γ。 -/
theorem qMemDep_7 [DecidableEq ι] {y : Pt p ι K} {F Q : psIdl K dep} {γ : ℝ} (hF : ev K dep y F ≠ 0)
    (h : F * Q ∈ smDep4 dep K y 1 γ) : Q ∈ smDep4 dep K y 1 γ := by
  obtain ⟨w, s, hw⟩ := depIff_6 (p := p) (dep := dep) (K := K) γ
  rw [depIff7, hw] at h ⊢
  rw [map_mul] at h
  refine h.aAux ?_
  have hc : constantCoeff (algIndepEqZero dep K y F) = ev K dep y F := by
    rw [constantCoeff_eq, dep14, depEqOne, one_apply_eq_self]
  rwa [hc]
end field
end APF.PPM.WCP
end
end

/- P.M62172 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
section comm
variable {A : Type} [CommRing A] {T : psIdl A dep}
end comm
variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E] {t : ProjH dep →₀ E}
/-- 用归纳法证明与子模有关的存在性结论。 -/
theorem powMemSubmod_3 (I : ProjH dep) (k : ℕ) :
    D p K I ^ k ∈ Submodule.span K {x | ∃ J : ProjH dep, domDeg p J = k • domDeg p I ∧ x = D p K J} := by
  induction k with
  | zero => exact Submodule.subset_span ⟨0, by funext l; simp [domDeg], by rw [pow_zero, depEqOne]⟩
  | succ k ih =>
    rw [pow_succ]
    refine EndFunc.monoSm (s' := {D p K I}) ?_ ih (Submodule.subset_span rfl)
    rintro _ ⟨J, hJA, rfl⟩ _ rfl
    rw [mulEqDep]
    refine Submodule.sum_mem _ fun L hL => Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, ?_, rfl⟩)
    rw [succ_nsmul, ← hJA]
    simpa using hL
end APF.PPM.WCP
end
end

/- P.M64897 -/
section
noncomputable section
namespace APF.PPM.WCP.VarPderivCTheory
open MvPolynomial
section theta
variable {σ K : Type} [DecidableEq σ] [CommRing K]
variable (K) in
/-- 以 supported K {u | u ≠ y} 定义此量。 -/
abbrev saMvP (y : σ) : Subalgebra K (MvPolynomial σ K) := supported K {u | u ≠ y}
omit [DecidableEq σ] in
/-- 证明 (X u : MvPolynomial σ K) ∈ saMvP K y。 -/
theorem mvPolyMembership_33 {y u : σ} (h : u ≠ y) : (X u : MvPolynomial σ K) ∈ saMvP K y :=
  Algebra.subset_adjoin ⟨u, h, rfl⟩
variable (K) in
/-- 根据条件分段定义 θ。 -/
def θ (y : σ) : MvPolynomial σ K →ₐ[K] Polynomial (saMvP K y) :=
  aeval fun u => if h : u = y then Polynomial.X else Polynomial.C ⟨X u, mvPolyMembership_33 h⟩
variable (K) in
/-- 以 Polynomial.aeval (X y) 定义此量。 -/
def ε (y : σ) : Polynomial (saMvP K y) →ₐ[saMvP K y] MvPolynomial σ K := Polynomial.aeval (X y)
variable {y : σ}
/-- 化简后得到 θ K y (X y) = Polynomial.X。 -/
theorem polynomialEq_63 : θ K y (X y) = Polynomial.X := by simp [θ]
/-- 求出 θ K y (X u) 的等价表达式。 -/
theorem polynomialEq_86 {u : σ} (h : u ≠ y) : θ K y (X u) = Polynomial.C ⟨X u, mvPolyMembership_33 h⟩ := by simp [θ, h]
/-- 用归纳法证明 θ K y a = Polynomial.C a。 -/
theorem polynomialEq_34 (a : saMvP K y) : θ K y a = Polynomial.C a := by
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, hu, rfl⟩ := ha; exact polynomialEq_86 hu
  | algebraMap c => rw [AlgHom.commutes]; rfl
  | add a b ha hb iha ihb => rw [map_add, iha, ihb, ← map_add]; rfl
  | mul a b ha hb iha ihb => rw [map_mul, iha, ihb, ← map_mul]; rfl
omit [DecidableEq σ] in
/-- 证明 ε K y Polynomial.X = X y。 -/
theorem polynomialEq_31 : ε K y Polynomial.X = X y := Polynomial.aeval_X _
omit [DecidableEq σ] in
/-- 证明 ε K y (Polynomial.C a) = a。 -/
theorem polynomialEqA (a : saMvP K y) : ε K y (Polynomial.C a) = a := Polynomial.aeval_C _ _
/-- 用归纳法证明 ε K y (θ K y Q) = Q。 -/
theorem qEq_3 (Q : MvPolynomial σ K) : ε K y (θ K y Q) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => exact (congrArg (ε K y) (polynomialEq_34 (algebraMap K (saMvP K y) c))).trans (polynomialEqA _)
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]
  | mul_X P u hP =>
    rw [map_mul, map_mul, hP]
    by_cases h : u = y
    · rw [h, polynomialEq_63, polynomialEq_31]
    · rw [polynomialEq_86 h, polynomialEqA]
/-- 用归纳法证明 θ K y (ε K y f) = f。 -/
theorem fEq_8 (f : Polynomial (saMvP K y)) : θ K y (ε K y f) = f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, polynomialEqA, polynomialEq_31, polynomialEq_34, polynomialEq_63]
/-- 求出 θ K y (pderiv y Q) 的等价表达式。 -/
theorem pderivEqPoly_4 (Q : MvPolynomial σ K) : θ K y (pderiv y Q) = Polynomial.derivative (θ K y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have : θ K y (C c) = Polynomial.C (algebraMap K (saMvP K y) c) := polynomialEq_34 (algebraMap K (saMvP K y) c)
    rw [pderiv_C, map_zero, this, Polynomial.derivative_C]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P u hP =>
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, hP, Polynomial.derivative_mul]
    by_cases h : u = y
    · rw [h, polynomialEq_63, pderiv_X_self, map_one, Polynomial.derivative_X]
    · rw [polynomialEq_86 h, pderiv_X_of_ne h, map_zero, Polynomial.derivative_C]
/-- 改写后证明 monomial (a.erase y) c ∈ saMvP K y。 -/
theorem monomialMembership_2 (a : σ →₀ ℕ) (c : K) : monomial (a.erase y) c ∈ saMvP K y := by
  rw [monomial_eq]
  refine mul_mem (Subalgebra.algebraMap_mem _ c) (prod_mem fun u hu => pow_mem (mvPolyMembership_33 ?_) _)
  rw [Finsupp.support_erase] at hu
  exact (Finset.mem_erase.1 hu).1
/-- 求出 θ K y (monomial a c) 的等价表达式。 -/
theorem monomialEqPoly_2 (a : σ →₀ ℕ) (c : K) :
    θ K y (monomial a c) = Polynomial.monomial (a y) ⟨monomial (a.erase y) c, monomialMembership_2 a c⟩ := by
  have : monomial a c = monomial (a.erase y) c * X y ^ a y := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
  rw [this, map_mul, map_pow, polynomialEq_63, ← Polynomial.C_mul_X_pow_eq_monomial]
  congr 1
  exact polynomialEq_34 ⟨_, monomialMembership_2 a c⟩
end theta
section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
omit [Fact p.Prime] [DecidableEq ι] in
/-- 求出 idlEqP p ω (Finsupp.single v k) 的等价表达式。 -/
theorem finsuppEqMul (v : inrE dep) (k : ℕ) : idlEqP p ω (Finsupp.single v k) = k * (ω v.1.1 * natBd p v) := by
  rw [idlEqP, Finsupp.weight_single, nsmul_eq_mul]
omit [DecidableEq ι] in
/-- 改写后证明 monomial a c ∈ smDep2 p dep K ω γ。 -/
theorem monomialDep3 {a : ProjH dep} {γ : ℝ} (h : idlEqP p ω a = γ) (c : K) : monomial a c ∈ smDep2 p dep K ω γ := by
  classical
  refine depIffSupp2.2 fun b hb => ?_
  rwa [Finset.mem_singleton.1 (support_monomial_subset hb)]
omit [DecidableEq ι] in
/-- 用归纳法证明左端元素属于 smDep2 p dep K ω (∑ i ∈ s, g i)。 -/
theorem prodMemSubmodDep_5 {κ : Type} (s : Finset κ) {f : κ → psIdl K dep} {g : κ → ℝ}
    (h : ∀ i ∈ s, f i ∈ smDep2 p dep K ω (g i)) : ∏ i ∈ s, f i ∈ smDep2 p dep K ω (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact monomialDep3 (a := 0) (map_zero _) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulDep3 (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
omit [DecidableEq ι] in
/-- 改写后证明左端元素属于 smDep2 p dep K ω (∑ i, (r i - c i))。 -/
theorem detMemSubmodDep {n : ℕ} {M : Matrix (Fin n) (Fin n) (psIdl K dep)} {r c : Fin n → ℝ}
    (h : ∀ i k, M i k ∈ smDep2 p dep K ω (r i - c k)) : M.det ∈ smDep2 p dep K ω (∑ i, (r i - c i)) := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun s _ => ?_
  have hs : ∑ i, (r i - c i) = ∑ i, (r (s i) - c i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp s r]
  rw [hs, Units.smul_def]
  exact zsmul_mem (prodMemSubmodDep_5 _ fun i _ => h (s i) i) _
/-- 分情况证明系数的归属条件。 -/
theorem coeffMemSubmodDep_3 {y : inrE dep} {Q : psIdl K dep} {γ : ℝ} (h : Q ∈ smDep2 p dep K ω γ) (k : ℕ) :
    ((θ K y Q).coeff k : psIdl K dep) ∈ smDep2 p dep K ω (γ - k * (ω y.1.1 * natBd p y)) := by
  rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [monomialEqPoly_2, Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs with hk
  · refine monomialDep3 ?_ _
    rw [← depIffSupp2.1 h a ha, ← hk, ← finsuppEqMul, eq_sub_iff_add_eq, ← mLeAdd, Finsupp.erase_add_single]
  · exact zero_mem _
end degree
end APF.PPM.WCP.VarPderivCTheory
end
end

/- P.M53441 -/
section
noncomputable section
namespace APF.PPM.WCP.VarPderivCTheory
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
section ring
variable {K : Type} [CommRing K] {y : inrE dep}
/-- 求出 D p K (Finsupp.single x 1) (Q * R) 的等价表达式。 -/
theorem finsupp35 (x : inrE dep) (Q R : psIdl K dep) :
    D p K (Finsupp.single x 1) (Q * R) = Q * D p K (Finsupp.single x 1) R + R * D p K (Finsupp.single x 1) Q := by
  rw [finsuppEqInr x (Q * R), finsuppEqInr x Q, finsuppEqInr x R, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [pderiv_mul]
  ring
omit [Fintype ι] in
/-- 借助整数运算证明左端元素属于 saMvP K y。 -/
theorem finsuppMembership_2 (hy : y.1.2 + 1 = dep y.1.1) (x u : inrE dep) :
    D p K (Finsupp.single x 1) (X u) ∈ saMvP K y := by
  refine supported_mono ?_ (finsupp18 x u).2.2
  rintro t ⟨h1, h2⟩ rfl
  have := u.2
  rw [← h1] at this
  omega
/-- 用归纳法证明 D p K (Finsupp.single x 1) a ∈ saMvP K y。 -/
theorem finsuppMembership_4 (hy : y.1.2 + 1 = dep y.1.1) (x : inrE dep) {a : psIdl K dep} (ha : a ∈ saMvP K y) :
    D p K (Finsupp.single x 1) a ∈ saMvP K y := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, -, rfl⟩ := ha; exact finsuppMembership_2 hy x u
  | algebraMap c =>
    rw [finsuppEqInr]
    exact sum_mem fun u _ => by rw [algebraMap_eq, pderiv_C, mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb => rw [finsupp35]; exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)
/-- 用反证法证明 D p K (Finsupp.single y 1) Q = pderiv y Q。 -/
theorem finsuppEqPderiv (hy : y.1.2 + 1 = dep y.1.1) (Q : psIdl K dep) : D p K (Finsupp.single y 1) Q = pderiv y Q := by
  rw [finsuppEqInr, Finset.sum_eq_single y, (finsupp18 y y).1 rfl, one_mul]
  · intro u _ hu
    rw [(finsupp18 y u).2.1, zero_mul]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    have h1 : u.1.1 = y.1.1 := not_not.1 h1
    have := u.2
    rw [h1] at this
    exact hu (Subtype.ext (Prod.ext h1 (by omega)))
  · simp
variable (K y) in
/-- 给出 conj 的逐点定义。 -/
def conj (E : Module.End K (psIdl K dep)) : Polynomial (saMvP K y) →+ Polynomial (saMvP K y) :=
  AddMonoidHom.mk' (fun f => θ K y (E (ε K y f))) fun f g => by rw [map_add, map_add, map_add]
omit [Fintype ι] in
/-- 由定义直接得到 conj K y E f = θ K y (E (ε K y f))。 -/
theorem conjEq_3 (E : Module.End K (psIdl K dep)) (f : Polynomial (saMvP K y)) :
    conj K y E f = θ K y (E (ε K y f)) := rfl
omit [Fintype ι] in
/-- 求出 (conj K y E)^[i] (θ K y Q) 的等价表达式。 -/
theorem conjEqPow (E : Module.End K (psIdl K dep)) (i : ℕ) (Q : psIdl K dep) :
    (conj K y E)^[i] (θ K y Q) = θ K y ((E ^ i) Q) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, conjEq_3, qEq_3, pow_succ', mul_apply_eq_comp]
/-- 改写后证明关于ConstSaturation的断言。 -/
theorem conjFinsupp (hy : y.1.2 + 1 = dep y.1.1) (x : inrE dep) : ConstSaturation (conj K y (D p K (Finsupp.single x 1))) where
  mul f g := by
    rw [conjEq_3, conjEq_3, conjEq_3, map_mul, finsupp35, map_add, map_mul, map_mul, fEq_8, fEq_8]
  const a := ⟨⟨_, finsuppMembership_4 hy x a.2⟩, by rw [conjEq_3, polynomialEqA]; exact polynomialEq_34 ⟨_, finsuppMembership_4 hy x a.2⟩⟩
  var := ⟨⟨_, finsuppMembership_2 hy x y⟩, by rw [conjEq_3, polynomialEq_31]; exact polynomialEq_34 ⟨_, finsuppMembership_2 hy x y⟩⟩
/-- 用归纳法证明左端元素属于 smDep2 p dep K ω (γ - i * idlEqP p ω I)。 -/
theorem powMemSubmodDep_4 {ω : ι → ℝ} {γ : ℝ} {Q : psIdl K dep} (h : Q ∈ smDep2 p dep K ω γ) (I : ProjH dep) (i : ℕ) :
    (D p K I ^ i) Q ∈ smDep2 p dep K ω (γ - i * idlEqP p ω I) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact depMem10 I ih
omit [Fintype ι] [DecidableEq ι] in
/-- 改写后证明 natBd p y = 1。 -/
theorem oneEq_80 (hy : y.1.2 + 1 = dep y.1.1) : natBd p y = 1 := by
  rw [natBd, hy, div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
/-- 改写后证明 idlEqP p ω J = k * idlEqP p ω I。 -/
theorem mulEq_569 {ω : ι → ℝ} {I J : ProjH dep} {k : ℕ} (h : domDeg p J = k • domDeg p I) :
    idlEqP p ω J = k * idlEqP p ω I := by
  rw [depE, depE, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
  ring
end ring
variable {K : Type} [Field K] [Infinite K]
/-- 用归纳法证明与理想有关的存在性结论。 -/
theorem powMemIdeal_4 (I : ProjH dep) (i : ℕ) {c : ℝ} (h : i * idlEqP p 1 I ≤ c) (Q : psIdl K dep) :
    (D p K I ^ i) Q ∈ Ideal.span {x | ∃ J : ProjH dep, idlEqP p 1 J ≤ c ∧ x = D p K J Q} := by
  have hE := powMemSubmod_3 (p := p) (K := K) I i
  generalize D p K I ^ i = E at hE
  induction hE using Submodule.span_induction with
  | mem E hE =>
    obtain ⟨J, hJA, rfl⟩ := hE
    exact Ideal.subset_span ⟨J, (mulEq_569 hJA).trans_le h, rfl⟩
  | zero => exact zero_mem _
  | add E E' _ _ hE hEImpl => exact add_mem hE hEImpl
  | smul a E _ hE =>
    rw [LinearMap.smul_apply, smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ hE
/-- 选取 x 使 natBd p x * p = 1。 -/
theorem sEq_4 [CharP K p] {y : inrE dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0) :
    ∃ x : inrE dep, natBd p x * p = 1 ∧ ∀ Q : psIdl K dep, (D p K (Finsupp.single x 1) ^ p) Q = pderiv y Q := by
  obtain ⟨⟨l, j⟩, hj⟩ := y
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy0
  refine ⟨⟨(l, j), by dsimp only at hj ⊢; omega⟩, ?_, fun Q => ?_⟩
  · have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have hy' : j + 1 + 1 = dep l := hy
    change (p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l * p = 1
    rw [← hy', div_mul_eq_mul_div, ← pow_succ, div_self (pow_ne_zero _ hp)]
  · rw [finsupp21 l j 1 hj]
    exact finsuppEqPderiv hy Q
end APF.PPM.WCP.VarPderivCTheory
end
end

/- P.M28689 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
/-- 构造满足支撑条件的 Q₁、γ₁。 -/
theorem depDistinct [CharP K p] [Infinite K] {y : inrE dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : psIdl K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ smDep2 p dep K 1 γ) (hp : γ < p) :
    ∃ Q₁ γ₁, Q₁ ≠ 0 ∧ Q₁ ∈ smDep2 p dep K 1 γ₁ ∧ γ₁ ≤ (γ + 1) * γ ∧ Q₁ ∈ idealDep p 1 Q ∧
      Q₁ ∈ supported K {u : inrE dep | u ≠ y} := by
  obtain ⟨x, hx, hxp⟩ := VarPderivCTheory.sEq_4 (p := p) (K := K) hy hy0
  set E := D p K (Finsupp.single x 1) with hE
  set f := VarPderivCTheory.θ K y Q with hf
  have rEqZero : f ≠ 0 := fun h => hQ (by rw [← VarPderivCTheory.qEq_3 (y := y) Q, ← hf, h, map_zero])
  have hdy : (1 : ι → ℝ) y.1.1 * natBd p y = 1 := by rw [VarPderivCTheory.oneEq_80 hy, Pi.one_apply, one_mul]
  have hdx : idlEqP p 1 (Finsupp.single x 1) = natBd p x := by
    rw [VarPderivCTheory.finsuppEqMul, Pi.one_apply, Nat.cast_one, one_mul, one_mul]
  have hd : (f.natDegree : ℝ) ≤ γ := by
    have h0 : (f.coeff f.natDegree : psIdl K dep) ≠ 0 := fun h =>
      rEqZero (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext h))
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have h1 := depIffSupp2.1 (VarPderivCTheory.coeffMemSubmodDep_3 hγ f.natDegree) a ha
    have h2 := degNonneg (p := p) (ω := 1) (fun _ => zero_le_one) a
    rw [h1, hdy] at h2
    linarith
  have hdpImpl : f.natDegree < p := by exact_mod_cast hd.trans_lt hp
  have : CharP (VarPderivCTheory.saMvP K y) p := charP_of_injective_algebraMap (algebraMap K (VarPderivCTheory.saMvP K y)).injective p
  have htriAux : VarPderivCTheory.ConstSaturation (VarPderivCTheory.conj K y E) := VarPderivCTheory.conjFinsupp hy x
  have oneLeExpExp (g : Polynomial (VarPderivCTheory.saMvP K y)) : (VarPderivCTheory.conj K y E)^[p] g = Polynomial.derivative g := by
    rw [← VarPderivCTheory.fEq_8 g, VarPderivCTheory.conjEqPow, hxp, VarPderivCTheory.pderivEqPoly_4]
  set M := Matrix.of fun i k : Fin (f.natDegree + 1) => ((VarPderivCTheory.conj K y E)^[i] f).coeff k with hM
  refine ⟨(M.det : VarPderivCTheory.saMvP K y), ∑ i : Fin (f.natDegree + 1), (γ - i * natBd p x - i), ?_, ?_, ?_, ?_, M.det.2⟩
  · exact fun h => htriAux.matNeZero4 oneLeExpExp rEqZero hdpImpl (Subtype.ext h)
  · have hdetAux : ((M.det : VarPderivCTheory.saMvP K y) : psIdl K dep) = ((VarPderivCTheory.saMvP K y).val.mapMatrix M).det :=
      AlgHom.map_det (VarPderivCTheory.saMvP K y).val M
    rw [hdetAux]
    refine VarPderivCTheory.detMemSubmodDep (c := fun k => (k : ℝ)) fun i k => ?_
    have := VarPderivCTheory.coeffMemSubmodDep_3 (y := y) (VarPderivCTheory.powMemSubmodDep_4 hγ (Finsupp.single x 1) i) k
    rwa [hdy, hdx, mul_one, ← VarPderivCTheory.conjEqPow] at this
  · have hValueNonneg_24 : 0 ≤ γ := (Nat.cast_nonneg _).trans hd
    calc ∑ i : Fin (f.natDegree + 1), (γ - i * natBd p x - i) ≤ ∑ _i : Fin (f.natDegree + 1), γ :=
          Finset.sum_le_sum fun i _ => by
            have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
            have h2 := mul_nonneg h1 (valPos16 (p := p) x).le
            linarith
      _ = (f.natDegree + 1) * γ := by simp
      _ ≤ (γ + 1) * γ := by gcongr
  · obtain ⟨g, hg⟩ := VarPderivCTheory.matrixEqSum_11 fun i : Fin (f.natDegree + 1) => htriAux.natDegreeBound_6 f i
    rw [← VarPderivCTheory.polynomialEqA, hM, hg, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, VarPderivCTheory.conjEqPow, VarPderivCTheory.qEq_3]
    refine Ideal.mul_mem_left _ _ (VarPderivCTheory.powMemIdeal_4 _ _ ?_ Q)
    have hi : ((i : ℕ) : ℝ) ≤ p := Nat.cast_le.2 (Nat.lt_succ_iff.1 i.2 |>.trans hdpImpl.le)
    rw [hdx, ← hx, mul_comm]
    exact mul_le_mul_of_nonneg_left hi (valPos16 x).le
end APF.PPM.WCP
end
end

/- P.M29515 -/
section
noncomputable section
namespace APF.PPM.WCP.FinsuppWt
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
omit [Fintype ι] [DecidableEq ι] in
/-- 改写后证明 Q ∈ idealDep p c Q。 -/
theorem qMemIdealDep {c : ℝ} (h : 0 ≤ c) (Q : psIdl K dep) : Q ∈ idealDep p c Q := by
  have h0 : D p K (0 : ProjH dep) Q ∈ idealDep p c Q := suppMem3 (by rw [depEqZero3]; exact h) Q
  rwa [depEqOne] at h0
/-- 用归纳法证明左端元素属于 idealDep p (k * idlEqP p 1 I) Q。 -/
theorem powMemIdealDep (I : ProjH dep) (k : ℕ) (Q : psIdl K dep) : (D p K I ^ k) Q ∈ idealDep p (k * idlEqP p 1 I) Q := by
  induction k with
  | zero => simpa using qMemIdealDep le_rfl Q
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, Nat.cast_succ, add_mul, one_mul]
    exact idealDepMem ih I
/-- 用归纳法证明左端元素属于 smDep2 p dep K 1 (γ - k * idlEqP p 1 I)。 -/
theorem powMemDep_7 (I : ProjH dep) (k : ℕ) {Q : psIdl K dep} {γ : ℝ} (h : Q ∈ smDep2 p dep K 1 γ) :
    (D p K I ^ k) Q ∈ smDep2 p dep K 1 (γ - k * idlEqP p 1 I) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact depMem10 I ih
section smE
end smE
end APF.PPM.WCP.FinsuppWt
end
end

/- P.M08473 -/
section
noncomputable section
namespace APF.PPM.WCP.FinsuppWt
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep natural37 : ι → ℕ} {K : Type} [Field K]
/-- 以 ⟨v.1, lt_of_lt_of_le v.2 (h _)⟩ 定义此量。 -/
def mvPId12 (h : ∀ l, natural37 l ≤ dep l) (v : inrE natural37) : inrE dep := ⟨v.1, lt_of_lt_of_le v.2 (h _)⟩
/-- 利用外延性证明 (mvPId12 h) 的单射性。 -/
theorem injectiveAux_68 (h : ∀ l, natural37 l ≤ dep l) : Function.Injective (mvPId12 h) :=
  fun _ _ huv => Subtype.ext (congrArg (fun w : inrE dep => w.1) huv)
variable (p) in
/-- 给出 depAux_51 的逐点定义。 -/
def depAux_51 (h : ∀ l, natural37 l ≤ dep l) : ProjH natural37 →+ ProjH dep :=
  up (mvPId12 h) fun v => p ^ (dep v.1.1 - natural37 v.1.1)
/-- 证明 (depAux_51 p h) 的单射性。 -/
theorem injectiveDep_3 (h : ∀ l, natural37 l ≤ dep l) : Function.Injective (depAux_51 p h) :=
  inj8 _ _ (injectiveAux_68 h) fun _ => pow_ne_zero _ (Fact.out : p.Prime).ne_zero
/-- 清除分母后证明 idlEqP p 1 (depAux_51 p h a) = idlEqP p 1 a。 -/
theorem depEq_77 (h : ∀ l, natural37 l ≤ dep l) (a : ProjH natural37) : idlEqP p 1 (depAux_51 p h a) = idlEqP p 1 a := by
  refine finsupp9 (fun v => ?_) a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : (p : ℝ) ^ dep v.1.1 = (p : ℝ) ^ (dep v.1.1 - natural37 v.1.1) * (p : ℝ) ^ natural37 v.1.1 := by
    rw [← pow_add, Nat.sub_add_cancel (h _)]
  simp only [Pi.one_apply, one_mul, natBd, mvPId12, Nat.cast_pow]
  rw [hd]
  field_simp
omit [Fact p.Prime] in
/-- 分情况证明和式的比较关系。 -/
theorem updateLeS [Fintype ι] [DecidableEq ι] (h0 : ∀ l, 1 ≤ dep l) {l : ι} (hl : 2 ≤ dep l) {S : ℕ}
    (hS : ∑ k, (dep k - 1) ≤ S + 1) :
    (∀ k, Function.update dep l (dep l - 1) k ≤ dep k) ∧ (∀ k, 1 ≤ Function.update dep l (dep l - 1) k) ∧
      ∑ k, (Function.update dep l (dep l - 1) k - 1) ≤ S := by
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · by_cases hk : k = l
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]
  · by_cases hk : k = l
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]; exact h0 k
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hS ⊢
    rw [Function.update_self,
      Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
    omega
/-- 求出 Pt.valBd3 i (x + y) 的等价表达式。 -/
theorem add135 {S : Type} [CommRing S] (i : ι → ℕ) (x y : Pt p ι S) :
    Pt.valBd3 i (x + y) = Pt.valBd3 i x + Pt.valBd3 i y := by
  funext l
  exact iterate_map_add (WittVector.frobenius (p := p) (R := S)) (i l) (x l) (y l)
variable {h : ∀ l, natural37 l ≤ dep l} {φ : psIdl K natural37 →ₐ[K] psIdl K dep}
/-- 求出 ev K dep z (φ Q) 的等价表达式。 -/
theorem aevalEq_11 (hφ : ∀ v, φ (X v) = X (mvPId12 h v) ^ p ^ (dep v.1.1 - natural37 v.1.1))
    {S : Type} [CommRing S] [Algebra K S] [CharP S p] (z : Pt p ι S) (Q : psIdl K natural37) :
    ev K dep z (φ Q) = ev K natural37 (Pt.valBd3 (fun l => dep l - natural37 l) z) Q := by
  have : (ev K dep z).comp φ = ev K natural37 (Pt.valBd3 (fun l => dep l - natural37 l) z) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, hφ, map_pow, depEqCoeff, depEqCoeff, Pt.valBd3, WittVector.iterate_frobenius_coeff]
    rfl
  exact DFunLike.congr_fun this Q
/-- 改写后证明左端表达式等于 C R。 -/
theorem depEq_71 (R : psIdl K dep) :
    ev K dep (Pt.map (C : psIdl K dep →+* psIdl (psIdl K dep) dep) (aevalId p dep K)) R = C R := by
  have := sfE (IsScalarTower.toAlgHom K (psIdl K dep) (psIdl (psIdl K dep) dep)) (aevalId p dep K) R
  rw [depEqQ] at this
  exact this.symm
/-- 求出 isRelBind p dep K (φ Q) 的等价表达式。 -/
theorem depEqMonom_2 [CharP K p] (hφ : ∀ v, φ (X v) = X (mvPId12 h v) ^ p ^ (dep v.1.1 - natural37 v.1.1)) (Q : psIdl K natural37)
    {s : Finset (ProjH natural37)} (hs : (isRelBind p natural37 K Q).support ⊆ s) :
    isRelBind p dep K (φ Q) = ∑ I ∈ s, monomial (depAux_51 p h I) (φ (D p K I Q)) := by
  rw [isRelBind, aevalEq_11 hφ, add135, eval10 _ _ Q hs]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hm : ev K natural37 (Pt.valBd3 (fun l => dep l - natural37 l) (aevalId p dep (psIdl K dep))) (monomial I 1) =
      monomial (depAux_51 p h I) 1 := by
    refine monomial6 (fun v => ?_) I
    rw [depEqCoeff, Pt.valBd3, WittVector.iterate_frobenius_coeff, ← aevalIdEqZero (p := p) (mvPId12 h v)]
    rfl
  rw [hm, ← aevalEq_11 hφ, depEq_71, C_mul_monomial, mul_one]
/-- 求出 φ (D p K I Q) 的等价表达式。 -/
theorem algebraMapEq_80 [CharP K p] (hφ : ∀ v, φ (X v) = X (mvPId12 h v) ^ p ^ (dep v.1.1 - natural37 v.1.1)) (I : ProjH natural37)
    (Q : psIdl K natural37) : φ (D p K I Q) = D p K (depAux_51 p h I) (φ Q) := by
  classical
  rw [pderiv2 (depAux_51 p h I), depEqMonom_2 hφ Q (Finset.subset_insert I _), coeff_sum,
    Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _), coeff_monomial, ite_eq_left rfl]
  intro J _ hJA
  rw [coeff_monomial, ite_eq_right ((injectiveDep_3 h).ne hJA)]
/-- 改写后证明 φ R ∈ idealDep p c (φ Q)。 -/
theorem comapIdealMem [CharP K p] (hφ : ∀ v, φ (X v) = X (mvPId12 h v) ^ p ^ (dep v.1.1 - natural37 v.1.1)) {c : ℝ}
    {Q R : psIdl K natural37} (hR : R ∈ idealDep p c Q) : φ R ∈ idealDep p c (φ Q) := by
  have hle : idealDep p c Q ≤ (idealDep p c (φ Q)).comap φ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, algebraMapEq_80 hφ]
    exact suppMem3 (by rwa [depEq_77]) _
  exact hle hR
/-- 选取 Q 使 φ Q = R。 -/
theorem existsBaseChangeToAffine [Finite ι] (hφ : ∀ v, φ (X v) = X (mvPId12 h v) ^ p ^ (dep v.1.1 - natural37 v.1.1))
    {R : psIdl K dep} {γ : ℝ} (hγ : R ∈ smDep2 p dep K 1 γ)
    (h0 : ∀ b ∈ R.support, ∀ w : inrE dep, natural37 w.1.1 ≤ w.1.2 → b w = 0)
    (hd : ∀ b ∈ R.support, ∀ w : inrE dep, p ^ (dep w.1.1 - natural37 w.1.1) ∣ b w) :
    ∃ Q ∈ smDep2 p natural37 K 1 γ, φ Q = R := by
  obtain ⟨Q, hQ, hs⟩ := supp3 hφ (R := R) fun b hb =>
    neZeroLeLog (injectiveAux_68 h)
      (fun w hw => h0 b hb w (not_lt.1 fun hlt => hw ⟨⟨w.1, hlt⟩, rfl⟩)) fun v => hd b hb (mvPId12 h v)
  refine ⟨Q, depIffSupp2.2 fun a ha => ?_, hQ⟩
  rw [← depEq_77 h]
  exact depIffSupp2.1 hγ _ (hs a ha)
end APF.PPM.WCP.FinsuppWt
end
end

/- P.M82888 -/
section
noncomputable section
namespace APF.PPM.WCP.FinsuppWt
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
section supported
variable {σ : Type} {y : σ} {Q : MvPolynomial σ K}
/-- 用反证法证明支撑的等价条件。 -/
theorem supportedIffSupport : Q ∈ supported K {u | u ≠ y} ↔ ∀ a ∈ Q.support, a y = 0 := by
  rw [mem_supported]
  constructor
  · intro h a ha
    by_contra h0
    exact h (Finset.mem_coe.2 ((mem_vars_iff_mem_support y).2 ⟨a, ha, Finsupp.mem_support_iff.2 h0⟩)) rfl
  · intro h u hu
    obtain ⟨a, ha, hu⟩ := (mem_vars_iff_mem_support u).1 (Finset.mem_coe.1 hu)
    rintro rfl
    exact Finsupp.mem_support_iff.1 hu (h a ha)
/-- 借助整数运算证明 pderiv u Q ∈ supported K {u | u ≠ y}。 -/
theorem pderivMemSupported_2 (h : Q ∈ supported K {u | u ≠ y}) (u : σ) :
    pderiv u Q ∈ supported K {u | u ≠ y} := by
  rw [supportedIffSupport] at h ⊢
  intro a ha
  rw [mem_support_iff, coeff_pderiv] at ha
  have := h _ (mem_support_iff.2 (left_ne_zero_of_mul ha))
  rw [Finsupp.add_apply] at this
  omega
/-- 证明 pderiv y Q = 0。 -/
theorem pderivEqZero_12 (h : Q ∈ supported K {u | u ≠ y}) : pderiv y Q = 0 :=
  pderiv_eq_zero_of_notMem_vars fun hy => mem_supported.1 h (Finset.mem_coe.2 hy) rfl
end supported
variable {y : inrE dep} {Q : psIdl K dep}
/-- 借助整数运算证明左端元素属于 supported K {u | u ≠ y}。 -/
theorem finsuppMemSupported (hy : y.1.2 + 1 = dep y.1.1) (v : inrE dep) (h : Q ∈ supported K {u | u ≠ y}) :
    D p K (Finsupp.single v 1) Q ∈ supported K {u | u ≠ y} := by
  rw [finsuppEqInr]
  refine Subalgebra.sum_mem _ fun u _ => Subalgebra.mul_mem _ ?_ (pderivMemSupported_2 h u)
  refine supported_mono ?_ (finsupp18 v u).2.2
  rintro t ⟨ht, ht'⟩ rfl
  have := u.2
  rw [← ht] at this
  omega
/-- 用反证法证明 D p K (Finsupp.single y 1) Q = 0。 -/
theorem finsuppEqZero_7 (hy : y.1.2 + 1 = dep y.1.1) (h : Q ∈ supported K {u | u ≠ y}) :
    D p K (Finsupp.single y 1) Q = 0 := by
  rw [finsuppEqInr]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : u = y
  · rw [hu, pderivEqZero_12 h, mul_zero]
  · rw [(finsupp18 y u).2.1, zero_mul]
    by_contra hc
    rw [not_or, not_not, not_lt] at hc
    have := u.2
    rw [hc.1] at this
    exact hu (Subtype.ext (Prod.ext hc.1 (by omega)))
/-- 选取 i 使 (T ^ i) x ≠ 0。 -/
theorem powDistinct_7 {V : Type} [AddCommGroup V] [Module K V] {T : Module.End K V} {x : V} (hx : x ≠ 0) {n : ℕ}
    (hn : (T ^ n) x = 0) : ∃ i < n, (T ^ i) x ≠ 0 ∧ T ((T ^ i) x) = 0 := by
  induction n with
  | zero => exact absurd hn hx
  | succ n ih =>
    by_cases h : (T ^ n) x = 0
    · obtain ⟨i, hi, h'⟩ := ih h
      exact ⟨i, by omega, h'⟩
    · exact ⟨n, by omega, h, by rwa [pow_succ', mul_apply_eq_comp] at hn⟩
/-- 选取 R 使 R ≠ 0。 -/
theorem pderivEqZero_8 [CharP K p] [Infinite K] (hy : y.1.2 + 1 = dep y.1.1) {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ smDep2 p dep K 1 γ) (hs : Q ∈ supported K {u | u ≠ y}) :
    ∃ (R : psIdl K dep) (γ' : ℝ), R ≠ 0 ∧ R ∈ smDep2 p dep K 1 γ' ∧ γ' ≤ γ ∧ R ∈ idealDep p 1 Q ∧
      R ∈ supported K {u | u ≠ y} ∧ ∀ v : inrE dep, v.1.1 = y.1.1 → pderiv v R = 0 := by
  have h0 : 0 < dep y.1.1 := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set I : ProjH dep := Finsupp.single (⟨(y.1.1, 0), h0⟩ : inrE dep) 1 with hI
  have htop : (D p K I ^ p ^ y.1.2) Q = 0 := by
    rw [hI, finsupp34 y.1.1 h0 y.1.2 y.2]
    exact finsuppEqZero_7 hy hs
  obtain ⟨i, hi, hNeA, hz⟩ := powDistinct_7 hQ htop
  have hdegAux : idlEqP p 1 I = 1 / (p : ℝ) ^ y.1.2 := by
    refine (finsuppEqMul _ 1).trans ?_
    change ((1 : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep y.1.1) = _
    rw [← hy, zero_add, pow_one, pow_succ, Nat.cast_one]
    field_simp
  have hi1 : i * idlEqP p 1 I ≤ 1 := by
    rw [hdegAux, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast hi.le
  refine ⟨(D p K I ^ i) Q, γ - i * idlEqP p 1 I, hNeA, powMemDep_7 I i hγ, ?_, idealBd hi1 Q (powMemIdealDep I i Q), ?_, ?_⟩
  · exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg i) (valNonneg32 I))
  · clear hi hNeA hz hi1
    induction i with
    | zero => exact hs
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact finsuppMemSupported hy _ ih
  · refine pderivEqZero5 (p := p) fun v hvAux => ?_
    obtain ⟨⟨l, j⟩, hj⟩ := v
    obtain rfl : l = y.1.1 := hvAux
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    rw [← finsupp34 y.1.1 h0 j hj, ← hI, hk, pow_succ, mul_apply_eq_comp, hz, map_zero]
end APF.PPM.WCP.FinsuppWt
end
end

/- P.M58801 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep natural37 : ι → ℕ} {K : Type} [Field K]
variable (p K dep natural37) in
/-- 给出 depAux_49 的逐点定义。 -/
def depAux_49 : psIdl K natural37 →ₐ[K] psIdl K dep := ev K natural37 (Pt.valBd3 (fun l => dep l - natural37 l) (aevalId p dep K))
/-- 用线性估计证明 idealDep p c' R ≤ idealDep p (c + c') Q。 -/
theorem idealDepBound_2 {c c' : ℝ} {Q R : psIdl K dep} (h : R ∈ idealDep p c Q) : idealDep p c' R ≤ idealDep p (c + c') Q := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨I, hI, rfl⟩
  exact FinsuppWt.idealBd (by linarith) Q (idealDepMem2 h I)
omit [Fintype ι] [DecidableEq ι] in
/-- 求出 depAux_49 p dep natural37 K (X v) 的等价表达式。 -/
private theorem depEq_82 [CharP K p] (h : ∀ l, natural37 l ≤ dep l) (v : inrE natural37) :
    depAux_49 p dep natural37 K (X v) = X (FinsuppWt.mvPId12 h v) ^ p ^ (dep v.1.1 - natural37 v.1.1) := by
  rw [depAux_49, depEqCoeff, Pt.valBd3, WittVector.iterate_frobenius_coeff, ← FinsuppWt.aevalIdEqZero (p := p) (FinsuppWt.mvPId12 h v)]
  rfl
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
/-- 求出 grpOver p dep K (X l) 的等价表达式。 -/
private theorem grpEqDep (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    grpOver p dep K (X l) = X (FinsuppWt.numEqOne h0 l) ^ p ^ (dep l - 1) := by
  rw [grpOver, aeval_X, ← FinsuppWt.aevalIdEqZero (p := p) (FinsuppWt.numEqOne h0 l)]
  rfl
/-- 证明左端元素属于 idealDep p c (depAux_49 p dep natural37 K Q)。 -/
theorem depLiftMem [CharP K p] (h : ∀ l, natural37 l ≤ dep l) {c : ℝ} {Q R : psIdl K natural37} (hR : R ∈ idealDep p c Q) :
    depAux_49 p dep natural37 K R ∈ idealDep p c (depAux_49 p dep natural37 K Q) :=
  FinsuppWt.comapIdealMem (depEq_82 h) hR
/-- 逐步推得左端表达式等于 grpOver p dep K f。 -/
theorem depEqGrpOver [CharP K p] (h : ∀ l, natural37 l ≤ dep l) (h0 : ∀ l, 1 ≤ natural37 l) (f : MvPolynomial ι K) :
    depAux_49 p dep natural37 K (grpOver p natural37 K f) = grpOver p dep K f := by
  have : (depAux_49 p dep natural37 K).comp (grpOver p natural37 K) = grpOver p dep K := by
    refine algHom_ext fun l => ?_
    have he : dep l - natural37 l + (natural37 l - 1) = dep l - 1 := by
      have := h l
      have := h0 l
      omega
    rw [AlgHom.comp_apply, grpEqDep h0, map_pow, depEq_82 h, grpEqDep fun l => (h0 l).trans (h l), ← pow_mul, ← pow_add]
    exact congrArg (fun k => X _ ^ p ^ k) he
  exact DFunLike.congr_fun this f
/-- 选取 Q' 使 Q' ≠ 0。 -/
theorem submodDepDistinct [CharP K p] [Infinite K] {y : inrE dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : psIdl K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ smDep2 p dep K 1 γ) (hs : Q ∈ supported K {u : inrE dep | u ≠ y}) :
    ∃ (Q' : psIdl K (Function.update dep y.1.1 y.1.2)) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ smDep2 p _ K 1 γ' ∧ γ' ≤ γ ∧
      depAux_49 p dep _ K Q' ∈ idealDep p 1 Q := by
  obtain ⟨R, γ', hR, hSpanGtCone, hγ', ext16, hRs, hR0Aux⟩ := FinsuppWt.pderivEqZero_8 hy hQ hγ hs
  have hle : ∀ l, Function.update dep y.1.1 y.1.2 l ≤ dep l := fun l => by
    by_cases hl : l = y.1.1
    · rw [hl, Function.update_self]; omega
    · rw [Function.update_of_ne hl]
  obtain ⟨Q', hQ', hQR⟩ := FinsuppWt.existsBaseChangeToAffine (depEq_82 hle) hSpanGtCone
    (fun b hb w hw => by
      have hw2Aux := w.2
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self] at hw
        rw [hl] at hw2Aux
        obtain rfl : w = y := Subtype.ext (Prod.ext hl (by omega))
        exact FinsuppWt.supportedIffSupport.1 hRs b hb
      · rw [Function.update_of_ne hl] at hw
        omega)
    (fun b hb w => by
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self, ← hy, Nat.add_sub_cancel_left, pow_one]
        exact FinsuppWt.pDvd (hR0Aux w hl) hb
      · rw [Function.update_of_ne hl, Nat.sub_self, pow_zero]
        exact one_dvd _)
  refine ⟨Q', γ', ?_, hQ', hγ', hQR ▸ ext16⟩
  rintro rfl
  exact hR (by rw [← hQR, map_zero])
omit [DecidableEq ι] in
/-- 选取 h 使 h ≠ 0。 -/
private theorem hNeIsHomog_2 (h1 : ∀ l, dep l = 1) {Q : psIdl K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ smDep2 p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ grpOver p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := FinsuppWt.supp3 (grpEqDep (p := p) h0) (R := Q) fun b _ =>
    FinsuppWt.neZeroLeLog (fun l l' hl => congrArg (fun w : inrE dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have hNeA : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have hdegAux : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← FinsuppWt.depFinsupp (p := p) h0]
    exact depIffSupp2.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 hNeA
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, hNeA, fun b hb => ?_, hdegAux a ha, hh⟩
  exact_mod_cast (hdegAux b (mem_support_iff.2 hb)).trans (hdegAux a ha).symm
/-- 选取 Q' 使 Q' ≠ 0。 -/
private theorem elimEq_18 [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : psIdl K dep} {γ : ℝ} {N₁ : ℕ}
    (hQ : Q ≠ 0) (hγ : Q ∈ smDep2 p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
    ∃ (Q' : psIdl K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ smDep2 p _ K 1 γ' ∧
      γ' ≤ ((N₁ + 1) * N₁ : ℕ) ∧ depAux_49 p dep _ K Q' ∈ idealDep p 2 Q := by
  let y : inrE dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, hSymplecticGroupMembership, hle₁, hPowBd73, hs₁⟩ := depDistinct hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := submodDepDistinct hy hy0 hQ₁ hSymplecticGroupMembership hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := FinsuppWt.valNonneg67 hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact idealDepBound_2 hPowBd73 hD'
/-- 用归纳法证明与多元多项式有关的存在性结论。 -/
theorem mvPolyNeIsHomog_2 (S N₁ : ℕ) : ∃ κ : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : psIdl K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ smDep2 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ grpOver p dep K h ∈ idealDep p (2 * S) Q := by
  induction S generalizing N₁ with
  | zero =>
    refine ⟨N₁, fun p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := hNeIsHomog_2 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (hLe_74.trans_le hN), FinsuppWt.qMemIdealDep (by positivity) _⟩
  | succ S ih =>
    obtain ⟨κ, hκ⟩ := ih ((N₁ + 1) * N₁)
    refine ⟨max N₁ κ, fun p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := hNeIsHomog_2 h1 hQ hγ
      exact ⟨h, δ, hh, hδ, le_max_of_le_left (Nat.cast_le.1 (hLe_74.trans_le hN)), FinsuppWt.qMemIdealDep (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have hl2Aux : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := elimEq_18 hl2Aux hQ hγ hN ((le_max_left _ _).trans_lt hp)
    obtain ⟨hle, h0Aux, hS'⟩ := FinsuppWt.updateLeS h0 hl2Aux hS
    obtain ⟨h, δ, hh, hδ, hMulBound_30, hb⟩ := hκ p ((le_max_right _ _).trans_lt hp) K ι _ Q' γ' h0Aux hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, le_max_of_le_right hMulBound_30, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← depEqGrpOver hle h0Aux h, h2]
    exact idealDepBound_2 hD (depLiftMem hle hb)
end APF.PPM.WCP
end
end

/- P.M19582 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
section count
variable {σ : Type} [Fintype σ] {w : σ → ℝ}
/-- 改写后证明有限类型的基数的比较关系。 -/
theorem finsuppLeCard (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 ≤ T) :
    ({a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.ncard : ℝ) ≤
      (T + ∑ v, w v) ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) := by
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := BinDeg3.weightedPointsUpperBound hw Finset.univ T hT
  rw [BinDeg3.ptsEqFinsupp, Finset.card_univ] at h
  rwa [le_div_iff₀' (by positivity)]
end count
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
omit [Fintype ι] [DecidableEq ι] in
/-- 逐点验证a的等式。 -/
private theorem depE72 (ω ω' : ι → ℝ) (P : ℝ → ℝ → Prop) :
    {a : ProjH dep | P (idlEqP p ω a) (idlEqP p ω' a)}.ncard = {a : ProjH dep | P (finsuppWt p ω a) (finsuppWt p ω' a)}.ncard := by
  have hinv : ∀ a : ProjH dep, (a.mapDomain evalEqZero8).mapDomain evalEqZero8 = a := fun a => by
    rw [← Finsupp.mapDomain_comp, show (evalEqZero8 ∘ evalEqZero8 : inrE dep → inrE dep) = id from funext vE10, Finsupp.mapDomain_id]
  refine Set.ncard_congr (fun a _ => a.mapDomain evalEqZero8) (fun a ha => ?_) (fun a b _ _ h => ?_) fun b hb => ?_
  · simpa only [Set.mem_ofPred_eq, mapDom2] using ha
  · rw [← hinv a, h, hinv]
  · refine ⟨b.mapDomain evalEqZero8, ?_, hinv b⟩
    simpa only [Set.mem_ofPred_eq, ← mapDom2, hinv] using hb
/-- 求出 Module.finrank K (restrictSupport K s) 的等价表达式。 -/
private theorem rkEqNcard2 {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)
/-- 求出 restrictSupport K s ⊓ restrictSupport K t 的等价表达式。 -/
private theorem finsuppUnion {σ : Type} (s t : Set (σ →₀ ℕ)) :
    restrictSupport K s ⊓ restrictSupport K t = restrictSupport K (s ∩ t) :=
  Submodule.ext fun _ => Set.subset_inter_iff.symm
omit [DecidableEq ι] in
/-- 证明a的比较关系。 -/
private theorem depStrictBd (N : ℝ) : {a : ProjH dep | idlEqP p 1 a < N}.Finite :=
  (depBd4 (p := p) N).subset fun a (ha : idlEqP p 1 a < N) => ha.le
omit [DecidableEq ι] in
/-- 改写后证明左端表达式等于 Module.finrank K (smDep5 p dep K N)。 -/
private theorem finrankEq_43 (N : ℝ) (M : Submodule K (psIdl K dep)) :
    Module.finrank K ↥(smDep5 p dep K N ⊓ M) + Module.finrank K (natEqPoly p dep K N M) = Module.finrank K (smDep5 p dep K N) := by
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _
omit [DecidableEq ι] in
/-- 求出 Module.finrank K (natEqPoly p dep K N M) 的等价表达式。 -/
private theorem finrankEqDep_5 {N : ℝ} {M : Submodule K (psIdl K dep)} {s : Set (ProjH dep)}
    (h : Module.finrank K ↥(smDep5 p dep K N ⊓ M) = Module.finrank K ↥(smDep5 p dep K N ⊓ restrictSupport K s)) :
    Module.finrank K (natEqPoly p dep K N M) = ({a : ProjH dep | idlEqP p 1 a < N} \ s).ncard := by
  have h₁ := finrankEq_43 (p := p) N M
  have h₂ := Set.ncard_inter_add_ncard_sdiff_eq_ncard _ s (depStrictBd (p := p) (dep := dep) N)
  have h₃ : smDep5 p dep K N ⊓ restrictSupport K s = restrictSupport K ({a : ProjH dep | idlEqP p 1 a < N} ∩ s) :=
    finsuppUnion _ _
  have h₄ : Module.finrank K (smDep5 p dep K N) = {a : ProjH dep | idlEqP p 1 a < N}.ncard := rkEqNcard2 _
  rw [h, h₃, h₄, rkEqNcard2] at h₁
  omega
/-- 求出 Module.finrank K ↥(U ⊓ M.comap f) 的等价表达式。 -/
private theorem finrankEq_50 {V : Type} [AddCommGroup V] [Module K V] {f g : V →ₗ[K] V}
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) {U : Submodule K V} (hf : ∀ x ∈ U, f x ∈ U)
    (hg : ∀ x ∈ U, g x ∈ U) (M : Submodule K V) :
    Module.finrank K ↥(U ⊓ M.comap f) = Module.finrank K ↥(U ⊓ M) := by
  have h : (U ⊓ M.comap f).map f = U ⊓ M := by
    apply le_antisymm
    · rintro _ ⟨x, ⟨h₁, h₂⟩, rfl⟩
      exact ⟨hf x h₁, h₂⟩
    · rintro x ⟨h₁, h₂⟩
      exact ⟨g x, ⟨hg x h₁, show f (g x) ∈ M from (hfg x).symm ▸ h₂⟩, hfg x⟩
  rw [← h]
  exact (Submodule.equivMapOfInjective f (Function.LeftInverse.injective hgf) _).finrank_eq
/-- 改写后证明左端表达式等于 Module.finrank K ↥(smDep5 p dep K N ⊓ M)。 -/
private theorem finrankEq_35 (N : ℝ) (y : Pt p ι K) (M : Submodule K (psIdl K dep)) :
    Module.finrank K ↥(smDep5 p dep K N ⊓ M.comap (algIndepEqZero dep K y).toLinearMap) = Module.finrank K ↥(smDep5 p dep K N ⊓ M) := by
  have hinv : ∀ (z z' : Pt p ι K), z + z' = 0 → ∀ Q, algIndepEqZero dep K z (algIndepEqZero dep K z' Q) = Q := fun z z' h Q => by
    rw [← trdeg2, h, depEqHom, AlgHom.id_apply]
  exact finrankEq_50 (f := (algIndepEqZero dep K y).toLinearMap)
    (U := smDep5 p dep K N) (g := (algIndepEqZero dep K (-y)).toLinearMap) (hinv _ _ (add_neg_cancel y))
    (hinv _ _ (neg_add_cancel y)) (fun _ => depMem16 (ω := 1) (γ := N) (fun _ => zero_le_one) y)
    (fun _ => depMem16 (ω := 1) (γ := N) (fun _ => zero_le_one) (-y)) M
/-- 利用外延性证明维数的比较关系。 -/
theorem finrankEqDep (N : ℝ) (y : Pt p ι K) {ω : ι → ℝ} (θ : ℝ) :
    Module.finrank K (natEqPoly p dep K N (smDep4 dep K y ω θ)) =
      {a : ProjH dep | finsuppWt p 1 a < N ∧ finsuppWt p ω a ≤ θ}.ncard := by
  refine (finrankEqDep_5 (s := {a | θ < idlEqP p ω a}) (finrankEq_35 N y _)).trans ?_
  rw [← depE72 1 ω fun x x' => x < N ∧ x' ≤ θ]
  congr 1
  ext a
  simp
/-- 利用外延性证明维数的比较关系。 -/
theorem finrankEqDep_3 (N : ℝ) (τ : ι → ℝ) (γ : ℝ) :
    Module.finrank K (natEqPoly p dep K N (smDep6 p dep K τ γ)) =
      {a : ProjH dep | finsuppWt p 1 a < N ∧ γ ≤ finsuppWt p τ a}.ncard := by
  refine (finrankEqDep_5 (s := {a | idlEqP p τ a < γ}) rfl).trans ?_
  rw [← depE72 1 τ fun x x' => x < N ∧ γ ≤ x']
  congr 1
  ext a
  simp
/-- 以 Module.finrank K (smDep6 p dep K 1 (θ * N)) 为上界。 -/
theorem cardLeFinrank_2 {θ N : ℝ} (hθ : 0 < θ) (hN : 0 < N) (hb : (Fintype.card (inrE dep) : ℝ) ≤ N) :
    (θ / 2) ^ Fintype.card (inrE dep) * Module.finrank K (DualCarrier p dep K N) ≤
      Module.finrank K (smDep6 p dep K 1 (θ * N)) := by
  let w : inrE dep → ℝ := fun v => (1 : ι → ℝ) v.1.1 * natBd p v
  have hw : ∀ v, 0 < w v := fun v => mul_pos one_pos (valPos16 v)
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have hS : ∑ v, w v ≤ N := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_) (by simpa using hb)
    exact (one_mul _).trans_le (natBd_le_one v)
  have hS0 : 0 ≤ ∑ v, w v := Finset.sum_nonneg fun v _ => (hw v).le
  have up : ({a : ProjH dep | idlEqP p 1 a < N}.ncard : ℝ) ≤
      (2 * N) ^ Fintype.card (inrE dep) / ((Fintype.card (inrE dep)).factorial * ∏ v, w v) := by
    have h₁ : {a : ProjH dep | idlEqP p 1 a < N}.ncard ≤ {a : ProjH dep | Finsupp.weight w a ≤ N}.ncard :=
      Set.ncard_le_ncard (fun a (ha : idlEqP p 1 a < N) => ha.le) (finsuppBd2 hw N)
    refine (Nat.cast_le.mpr h₁).trans ((finsuppLeCard hw hN.le).trans ?_)
    gcongr
    linarith
  rw [Subspace.dual_finrank_eq, rkEqDep4, rkEqDep4]
  refine le_trans ?_ (cardLeFinsupp hw (mul_pos hθ hN))
  refine (mul_le_mul_of_nonneg_left up (by positivity)).trans_eq ?_
  rw [← mul_div_assoc, ← mul_pow]
  congr 2
  ring
end APF.PPM.WCP
end
end

/- P.M81211 -/
section
noncomputable section
namespace APF.PPM.WCP.SigDep
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {natural37 : κ → ℕ} {K : Type} [CommRing K]
variable {φ : κ → ι} (h : ∀ k, natural37 k = dep (φ k))
variable {ω : ι → ℝ} {γ γ' : ℝ} {Q : psIdl K dep}
/-- 用线性估计证明积的归属条件。 -/
theorem qMemSubmodDep_10 {v : inrE dep} {k : ℕ} (hQ : X v ^ k * Q ∈ smDep6 p dep K ω γ) :
    Q ∈ smDep6 p dep K ω (γ - k * (ω v.1.1 * natBd p v)) := by
  refine depIffSupp4.2 fun a ha => ?_
  have hm : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 ha
  have := depIffSupp4.1 hQ _ hm
  rw [mLeAdd, finsuppEqMul] at this
  linarith
variable [DecidableEq ι] {n : ℕ} {T : Finset ι}
/-- 证明 (dep10 dep K n T y).F 的单调性。 -/
theorem monotoneDep_2 (y : Pt p ι K) : Monotone (dep10 dep K n T y).F :=
  fun _ _ hx _ hQ => WVD.monotoneMvP (R := K) (fun v : inrE dep => -(dep3 p n T v : ℤ)) hx hQ
/-- 改写后证明左端元素属于 (dep10 dep K n T y).F 0。 -/
theorem algebraMapMemDep_2 (y : Pt p ι K) (c : K) : algebraMap K (psIdl K dep) c ∈ (dep10 dep K n T y).F 0 := by
  show algIndepEqZero dep K y (algebraMap K (psIdl K dep) c) ∈ (WVD.mvP14 K fun v : inrE dep => -(dep3 p n T v : ℤ)).F 0
  rw [AlgHom.commutes]
  exact WVD.mvPMem _ c
/-- 利用单调性证明乘方的归属条件。 -/
theorem depDep7 (hn : ∀ l, dep l ≤ n) {y : Pt p ι K} {s : ℕ} (hQ : Q ∈ (dep10 dep K n T y).F (-s)) :
    algIndepEqZero dep K y Q ∈ smDep3 p dep K (valLtOne2 T) (s * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine depIffSupp3.2 fun a ha => ?_
  have h1 : s ≤ Finsupp.weight (dep3 p n T) a := WVD.mvPolyIff_3.1 hQ a ha
  have h2 : (s : ℝ) ≤ (Finsupp.weight (dep3 p n T) a : ℕ) := by exact_mod_cast h1
  rw [div_le_iff₀ (by positivity), ← finsuppEqPow hn]
  gcongr
variable [Fintype ι] [Fintype κ] [DecidableEq κ] {m : ℕ}
omit [Fintype ι] in
/-- 改写后证明左端元素属于 smDep3 p dep K (valLtOne2 T) (idlEqP p 1 I)。 -/
theorem depMemSubmodDep_5 (hn : ∀ l, dep l ≤ m + 1) {y : Pt p ι K} {η : Pt p κ (psIdl K dep)}
    (hη : ∀ l, WVD.AnalyticAtH (dep10 dep K (m + 1) T y) (-1) m (η l)) (I : ProjH fun _ : κ => m + 1) :
    algIndepEqZero dep K y (ev K _ η (monomial I 1)) ∈ smDep3 p dep K (valLtOne2 T) (idlEqP p 1 I) := by
  classical
  rw [sum14]
  refine depDep7 hn (depMem7 _ (monotoneDep_2 y) (algebraMapMemDep_2 y) (g := fun _ => -1)
    (fun l j hj => hη l j (Nat.lt_succ_iff.1 hj)) fun a ha => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp
end APF.PPM.WCP.SigDep
end
end

/- P.M90144 -/
section
noncomputable section
namespace APF.PPM.WCP.XNeZeroWt
open MvPolynomial
open scoped Polynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}
omit [Fact p.Prime] [CharP K p] in
/-- 改写后证明左端表达式等于 ev K _ z Q。 -/
theorem mvPolyEq_32 {d : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : Pt p (Fin d) S)
    (Q : psIdl K (fun _ : Fin d => m + 1)) :
    WVD.ev K z (rename (fun v : inrE (fun _ : Fin d => m + 1) => v.1) Q) = ev K _ z Q := by
  rw [WVD.ev, aeval_rename]
  rfl
/-- 证明与和有关的存在性结论。 -/
theorem elimInrIffLab {d : ℕ} {P : MvPolynomial (WVD.V d) K} (hP : P ∈ supported K {v : WVD.V d | v.2 ≤ m}) :
    ∃ Q : psIdl K (fun _ : Fin d => m + 1), rename (fun v : inrE (fun _ : Fin d => m + 1) => v.1) Q = P := by
  refine exists_rename_eq_of_vars_subset_range P _ Subtype.val_injective fun v hvAux => ?_
  have hvm : v.2 ≤ m := mem_supported.1 hP hvAux
  exact ⟨⟨v, Nat.lt_succ_of_le hvm⟩, rfl⟩
variable {k : Type} [Field k] [Algebra K k] {β : Type} {B' : β → Matrix (Fin 2) (Fin 2) (WittVector p K)}
  {μ₁ μ₂ T : ℕ}
/-- 分情况证明关于多项式的断言。 -/
theorem polynomialDvdArithAction_2 {P : MvPolynomial (WVD.V 2) K} (hP : WVD.elim2 B' m μ₁ μ₂ T P) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) {ε : Fin 2 → WittVector p k[X]}
    (hε : ∀ i j, Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e)) ∣ WVD.ev K (WVD.arActA (B' b) ![u ^ e * u', l] + ε) P := by
  -- 按条件 hM 是否成立分支。
  by_cases hM : μ₂ + 2 * T * e ≤ μ₁ * e
  swap
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]; exact one_dvd _
  obtain ⟨Φ, hΦ, aevalEqEvalEval, hunit, hdvd⟩ := WVD.algebraMapMemPoly (0 : k)
  simp only [map_zero, sub_zero] at hΦ hdvd
  apply hdvd
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  have hk : ∀ x : K, algebraMap K (RatFunc k) x ∈ Φ.F 0 := fun x => by
    rw [IsScalarTower.algebraMap_apply K k[X] (RatFunc k)]; exact aevalEqEvalEval _
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k) with hφ
  set W : WittVector p k[X] →+* WittVector p (RatFunc k) := WittVector.map (φ : k[X] →+* RatFunc k) with hW
  have hWcImpl : ∀ a j, (W a).coeff j = algebraMap k[X] (RatFunc k) (a.coeff j) := fun a j => rfl
  have dependsOnAux_14 : ∀ a, WVD.AnalyticAtH Φ 0 m (W a) := fun a j _ => by rw [hWcImpl, zero_mul]; exact aevalEqEvalEval _
  have hsum : ∑ i, (![e, 0] : Fin 2 → ℕ) i = e := by simp
  have hptAux : (fun i => W ((WVD.arActA (B' b) ![u ^ e * u', l] + ε) i)) = WVD.arActA (B' b)
      (fun i => W u ^ (![e, 0] : Fin 2 → ℕ) i * ![W u', W l] i + WVD.arActA B (fun i => W (ε i)) i) := by
    rw [WVD.arAct5, WVD.arAct4, hB, WVD.arEqEval]
    funext i
    rw [Pi.add_apply, map_add, hW, WVD.wittEqAct]
    congr 2
    funext i
    fin_cases i <;> simp
  have key := WVD.MemSupportedPoleTheory.centerInv (Z := W u) (S := ![W u', W l]) (η := WVD.arActA B fun i => W (ε i)) hΦ hk hP b
    (e := ![e, 0]) (i0 := 0) he (E := e + m + 1) (fun i => by fin_cases i <;> simp) (dependsOnAux_14 u) (by rw [hWcImpl, hu])
    (fun i => by fin_cases i <;> exact dependsOnAux_14 _)
    (fun i => by
      fin_cases i
      · exact hunit _ hu'
      · exact hunit _ hl)
    (fun i => WVD.AnalyticAtH.arActA hk B (fun i j _ => ?_) i) (by rwa [hsum])
  · rw [hsum, ← hptAux] at key
    have := WVD.sfE φ (WVD.arActA (B' b) ![u ^ e * u', l] + ε) P
    rw [← this] at key
    exact key
  · obtain ⟨c, hc⟩ := hε i j
    rw [hWcImpl, hc, map_mul, map_pow]
    have h := Φ.mul (Φ.pow hΦ.mem ((e + m + 1) * p ^ j)) (aevalEqEvalEval c)
    convert h using 2
    push_cast; ring
/-- 分情况证明关于多项式的断言。 -/
theorem polynomialDvdArithAction [Infinite k] {Q : psIdl K (fun _ : Fin 2 => m + 1)}
    (hP : WVD.elim2 B' m μ₁ μ₂ T (rename (fun v : inrE (fun _ : Fin 2 => m + 1) => v.1) Q)) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) (I : ProjH (fun _ : Fin 2 => m + 1)) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I) ∣
      ev K _ (WVD.arActA (B' b) ![u ^ e * u', l]) (D p K I Q) := by
  set x : Pt p (Fin 2) k[X] := WVD.arActA (B' b) ![u ^ e * u', l] with hx
  set w : inrE (fun _ : Fin 2 => m + 1) → ℕ := fun v => (e + m + 1) * p ^ v.1.2 with hw
  have hwt : Finsupp.weight w I = (e + m + 1) * wt p I := by
    simp [hw, wt, Finsupp.weight_apply, Finsupp.mul_sum, mul_left_comm]
  rw [← hwt]
  have hG : ev K _ x (D p K I Q) =
      (MvPolynomial.map (ev K (fun _ : Fin 2 => m + 1) x).toRingHom (isRelBind p _ K Q)).coeff I := by
    rw [coeff_map, pderiv2]; rfl
  rw [hG]
  refine WVD.finsuppDvdCoeff w Polynomial.X_ne_zero _ _ (fun ξ => ?_) I
  set ε : Pt p (Fin 2) k[X] := fun i => WittVector.mk p fun j =>
    if h : j < m + 1 then Polynomial.X ^ ((e + m + 1) * p ^ j) * Polynomial.C (ξ ⟨(i, j), h⟩) else 0 with hε
  have hValEqValUnit : ∀ v : inrE (fun _ : Fin 2 => m + 1),
      (ε v.1.1).coeff v.1.2 = Polynomial.X ^ w v * Polynomial.C (ξ v) := fun v => by
    rw [hε, WittVector.coeff_mk, dite_eq_left v.2]
    rfl
  have hdvd := polynomialDvdArithAction_2 hP b hB he hu hu' hl (ε := ε) fun i j => by
    rw [hε, WittVector.coeff_mk]
    split_ifs
    · exact dvd_mul_right _ _
    · exact dvd_zero _
  rw [mvPolyEq_32, eval10 x ε Q (subset_refl _)] at hdvd
  rw [eval_map, eval₂_eq]
  convert hdvd using 2 with J _
  congr 1
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact Finset.prod_congr rfl fun v _ => by rw [hValEqValUnit]
end APF.PPM.WCP.XNeZeroWt
end
end
