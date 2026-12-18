import Conjectures.Goldbach.AlreadSumProduct.UltrafilterFrames2

set_option maxHeartbeats 2000000 in
section

/-
原证明由 Levent Alpöge、匿名合作者与 Claude 完成。
原版 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
原始项目 Arithmetic/project-03/src，节首 P.M 编号对应 P 目录内的原文件。
本版按证明依赖合并文件，重命名并适配 4.36.0，补充中文说明。
完整许可与声明见 AlreadSumProduct.lean。
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
-/

/-! 研究数域上的点及其各位的局部方程。合并有限位与无穷位的高度贡献。从局部环的表示检验函数的正则性。 -/

/- P.M12552 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open NumberField Module Arithmetic.V.EffectiveForm Arithmetic.IsComplete
/-- 规定所列情形至少成立一种。 -/ def NumFieldDimCond_2 (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g j : ℕ) (k : Type) [Field k] [NumberField k] (V : Variety k) (q s : ℕ) (𝒜 : V.Atlas q s) (K A : V.Divisor)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.CardAbs g →
    K.RegAtEqnCond (φ • Variety.dim4 𝒜.τ) → AlgOfSize g 𝒜.τ φ → (∀ i, 𝒜.GroundMvPolyMonicDownData g K i (κ i)) →
    A.AlgIndependentDimCond m σ → m ≤ g → (∀ l, AlgOfSize g 𝒜.τ (σ l)) → (∀ i, 𝒜.GroundMvPolyMonicDownData g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.PtA F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional (e g j (finrank ℚ F)) (P.valueAux ∘ 𝒜.τ) ∨
    ∀ (c : PlaceA F → Fin (q + 1)) (T : Finset (PlaceA F)) (D : T → V.Divisor) (h : T → V.K),
      (∀ w, 𝒜.IsMaxSet P w (c w)) → (∀ w, (D w).IsClosedPresheafCond ∧ 𝒜.GroundMvPolyMonicDownData g (D w) (c w) (h w)) →
      (∑ᶠ w : PlaceA F, -Real.log (w.norm (P.valueAux (κ (c w))))) +
          ∑ w : T, (-Real.log (w.1.norm (P.valueAux (h w))) - w.1.logNorm) ≤
        1 / (j + 1) * (∑ᶠ w : PlaceA F, -Real.log (w.norm (P.valueAux (a (c w))))) +
          err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|)
/-- 证明条件 NumFieldDimCond_4。 -/ theorem NumFieldDimCond_2.errGt {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (h : NumFieldDimCond_2 e err) :
    NumFieldDimCond_4 (fun g => e g g) fun g => err g g := fun g => h g g
/-- 用幂塔定义 threeFold。 -/ def threeFold (b j : ℕ) : ℕ := AbcStatement.tower 3 ((j + 2) ^ 2 ^ (2 * 10 ^ 15 * (b + 1) ^ 5))
/-- 规定 NumFieldDimCond_2 的适用条件。 -/ def ArithCond_32 : Prop := NumFieldDimCond_2 (fun g j d => threeFold (g + d) j) fun g j d L => L + threeFold (g + d) j
end Arithmetic.V.SharpForm
end
end

/- P.M10743 -/
section
noncomputable section
namespace Arithmetic.IsComplete.LiftLangCondCond
open AbcStatement NumberField Height Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HtTransferA
/-- 给出 ∑ᶠ x, f x 的等价表达式。 -/ private theorem sumEqInl_4 {α β : Type} (f : α ⊕ β → ℝ) (hf : f.support.Finite) :
    ∑ᶠ x, f x = ∑ᶠ a, f (.inl a) + ∑ᶠ b, f (.inr b) := by
  rw [← finsum_mem_univ, ← Set.range_inl_union_range_inr,
    finsum_mem_union' Set.isCompl_range_inl_range_inr.disjoint (hf.inter_of_right _) (hf.inter_of_right _),
    finsum_mem_range Sum.inl_injective, finsum_mem_range Sum.inr_injective]
/-- 估计 ∑ᶠ w, ℓ w 的上界。 -/ theorem sumLeInl (hPL : NumFieldPlaceCond) {F B ι : Type} [Field F] [NumberField F] [Finite B] [Finite ι]
    (j : B → F) (u : B → ι → F) (hj : ∀ β, j β ≠ 0) (hu : ∀ β i, u β i ≠ 0) (c : PlaceA F → B) (N : ℕ+)
    (ℓ : PlaceA F → ℝ) (hℓ : ℓ.support.Finite)
    (h : ∀ w, ℓ w ≤ Real.log (w.norm (j (c w))) - normNormFinrank w (u (c w)) + Real.log (w.bound N)) :
    ∑ᶠ w, ℓ w ≤ infinitePlaceMult j u (fun v => c (.inl v)) (fun v => c (.inr v)) + 2 * finrank ℚ F * Real.log (N : ℕ) := by
  classical
  obtain ⟨-, -, hfin, hsum, -⟩ := hPL F
  let A : PlaceA F → ℝ := fun w => Real.log (w.norm (j (c w))) - normNormFinrank w (u (c w))
  let Bd : PlaceA F → ℝ := fun w => Real.log (w.bound N)
  have hFinrankEq_6 : A.support.Finite := by
    refine (Set.finite_iUnion fun β : B => (hfin _ (hj β)).1.union
      (Set.finite_iUnion fun i : ι => (hfin _ (hu β i)).1)).subset ?_
    intro w hw
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨c w, ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    exact hw (by simp [A, normNormFinrank, h1, h2])
  have hN : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  have hCardinalEq : Bd.support.Finite := by
    refine (hfin _ hN).1.subset fun w hw => ?_
    simp only [Set.mem_ofPred_eq]
    intro h1
    exact hw (by simp [Bd, PlaceA.bound, h1])
  have hframe : ∑ᶠ w, A w = infinitePlaceMult j u (fun v => c (.inl v)) (fun v => c (.inr v)) := by
    rw [sumEqInl_4 A hFinrankEq_6, finsum_eq_sum_of_fintype]
    unfold infinitePlaceMult
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_
      have hc (x : ι → F) : normNormFinrank (.inl v : PlaceA F) x = 0 := by
        unfold normNormFinrank
        split <;> rfl
      simp [A, hc, PlaceA.norm, Real.log_pow]
  calc ∑ᶠ w, ℓ w ≤ ∑ᶠ w, (A w + Bd w) :=
        finsum_le_finsum hℓ ((hFinrankEq_6.union hCardinalEq).subset (Function.support_add A Bd)) fun w => h w
    _ = ∑ᶠ w, A w + ∑ᶠ w, Bd w := finsum_add_distrib hFinrankEq_6 hCardinalEq
    _ = _ := by rw [hframe, hsum N]
end Arithmetic.IsComplete.LiftLangCondCond
end
end

/- P.M79652 -/
section
noncomputable section
namespace Arithmetic.IsComplete
open NumberField Module TopologicalSpace Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Variety
/-- 规定 O.valuation f ≤ B ^ e。 -/ def ValSubringAlgebraMapCond_9 (k : Type) {K ι : Type} [Field k] [Field K] [Algebra k K] (b : ι → K) (e : ℕ) (f : K) : Prop :=
  ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → ∀ B, 1 ≤ B → (∀ i, O.valuation (b i) ≤ B) →
    O.valuation f ≤ B ^ e
/-- 要求存在 q 等，使所列约束同时成立。 -/ def IsTranscendenceBasisMvPoly : Prop := ∀ (k K ι : Type) [Field k] [Field K] [Algebra k K] [Finite ι] (n : ℕ) (τ : Fin n → K)
  (b : ι → K), IsTranscendenceBasis k τ → ∃ (q : MvPolynomial (Fin n) k) (c : ℕ), q ≠ 0 ∧
    ∀ i, ValSubringAlgebraMapCond_9 k τ c (MvPolynomial.aeval τ q * b i)
/-- 要求存在满足所列约束的 Q。 -/ def AlgIndependentMvPoly : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n e : ℕ) (τ : Fin n → K) (f : K),
  AlgebraicIndependent k τ → ValSubringAlgebraMapCond_9 k τ e f → ∃ Q : MvPolynomial (Fin n) k, (∀ i, Q.degreeOf i ≤ e) ∧
    (Algebra.trace (IntermediateField.adjoin k (Set.range τ)) K f : K) = MvPolynomial.aeval τ Q
/-- 要求存在满足条件的自然数 C。 -/ def CharZeroIsTranscendenceBasis_5 : Prop := ∀ (k K ι : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (τ : Fin n → K) (b : ι → K), IsTranscendenceBasis k τ → (⊤ : IntermediateField k K).FG → ∃ C : ℕ,
    ∀ (e N : ℕ) (f : Fin N → K), LinearIndependent k f → (∀ j, ValSubringAlgebraMapCond_9 k b e (f j)) → N ≤ C * (e + 1) ^ n
/-- 要求存在 q 等，使所列约束同时成立。 -/ def NumFieldEqnCondCond : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (ι : Type) [Finite ι]
  (D : ι → V.Divisor), ∃ (q s : ℕ) (𝒜 : V.Atlas q s), (∀ i, ∃ x, x ∈ (𝒜.U i).1) ∧
    ∀ a i, ∃ f, (D a).EqnCond_3 (𝒜.U i) f
/-- 要求存在 m 等，使所列约束同时成立。 -/ def NumFieldCond_9 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (A : V.Divisor), A.AtTopDimCond →
  ∃ m σ, A.AlgIndependentDimCond m σ
/-- 要求存在满足所列约束的 N'。 -/ def NumFieldAdjoinCond : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (ι : Type) (t : ι → V.K) (f : V.K),
  f ∈ Algebra.adjoin k (Set.range t) → ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.PtA F)
    (w : PlaceA F), (∀ j, RegAt P.pt (t j)) → (∀ j, w.norm (P.valueAux (t j)) ≤ w.bound N) →
      RegAt P.pt f ∧ w.norm (P.valueAux f) ≤ w.bound N'
/-- 要求存在 n 等，使所列约束同时成立。 -/ def AffineOpensOpensCond : Prop := ∀ (k : Type) [Field k] (V : Variety k) (U : V.X.affineOpens) (W : V.X → V.X.Opens),
  (∃ x, x ∈ U.1) → (∀ x, x ∈ W x) → ∃ (n : ℕ) (x : Fin n → V.X) (g c : Fin n → V.K),
    (∀ a, ∀ y ∈ U.1, RegAt y (g a) ∧ RegAt y (c a) ∧ (IsUnitAt y (g a) → y ∈ W (x a))) ∧
    ∑ a, c a * g a = 1 ∧ ∀ a f, (∀ y ∈ U.1, y ∈ W (x a) → RegAt y f) →
      ∃ e : ℕ, ∀ y ∈ U.1, RegAt y (g a ^ e * f)
/-- 要求存在满足所列约束的 N'。 -/ def NumFieldAffineOpensCond : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (D : V.Divisor) (l : V.LocalHeight)
  (U : V.X.affineOpens) (f : V.K) (s : ℕ) (t : Fin s → V.K), D.IsWeilFunction l → D.EqnCond_3 U f →
  IdealMvPolyAevalEqZeroLinear U t → ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.PtA F) (w : PlaceA F),
    P.pt ∈ U.1 → P.pt ∉ D.supportEq_2 → (∀ j, w.norm (P.valueAux (t j)) ≤ w.bound N) →
      |l F P w + Real.log (w.norm (P.valueAux f))| ≤ Real.log (w.bound N')
/-- 规定集合的有限性。 -/ def NumFieldPointCond_4 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (D : V.Divisor) (l : V.LocalHeight),
  D.IsWeilFunction l → ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.PtA F), P.pt ∉ D.supportEq_2 →
    (l F P).support.Finite
/-- 规定所列各项支撑条件。 -/ def ClosedsSupportEqCond : Prop := ∀ (k : Type) [Field k] (V : Variety k),
  (∀ Φ : Set V.K, Φ.Finite → 0 ∉ Φ → ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x ∉ Z, ∀ f ∈ Φ, IsUnitAt x f) ∧
  (∀ D : V.Divisor, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ D.supportEq_2 ⊆ Z) ∧
  ∀ (ι : Type) [Finite ι] (Z : ι → Closeds V.X), (∀ i, Z i ≠ ⊤) → ∃ Z' : Closeds V.X, Z' ≠ ⊤ ∧ ∀ i, Z i ≤ Z'
/-- 要求存在满足条件的实数 C。 -/ def NumFieldBelowCond : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (PlaceA k)), ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (T : Finset (PlaceA F)), (∀ w ∈ T, ∃ v ∈ S, w.LiesOver v) →
    ∑ w ∈ T, w.logNorm ≤ C * finrank k F
/-- 规定条件 CharZeroIsTranscendenceBasis_5。 -/ def ArithCond_82 : Prop := IsTranscendenceBasisMvPoly → AlgIndependentMvPoly → CharZeroIsTranscendenceBasis_5
/-- 规定条件 NumFieldEqnCondCond。 -/ def ArithCond_15 : Prop := NumFieldIntermediateField_5 → AffineOpensCond → IsDomainIsFractionRingCond → AffineOpensDimCond → NumFieldEqnCondCond
/-- 规定条件 NumFieldCond_9。 -/ def ArithCond_34 : Prop := CharZeroIsTranscendenceBasis_5 → NumFieldEqnCondCond → NumFieldDimCond → ValSubringAlgebraMapCond_7 → NumFieldCond_9
/-- 规定条件 NumFieldAdjoinCond。 -/ def ArithCond_175 : Prop := NumFieldPlaceCond → NumFieldAdjoinCond
/-- 规定条件 NumFieldAffineOpensCond。 -/ def ArithCond_33 : Prop := NumFieldPlaceCond → NumFieldAdjoinCond → AffineOpensOpensCond → NumFieldAffineOpensCond
/-- 规定条件 NumFieldPointCond_4。 -/ def ArithCond_147 : Prop := NumFieldPlaceCond → NumFieldPointCond_4
/-- 规定条件 NumFieldBelowCond。 -/ def ArithCond_307 : Prop := NumFieldPlaceCond → NumFieldBelowCond
/-- 规定关于 ArithCond_9 的条件。 -/ def ArithCond_9 : Prop := NumFieldPlaceCond → NumFieldEqnCondCond → NumFieldCond_9 → NumFieldDimCond → RankDimCond → NumFieldCharZeroCond →
  NumFieldAdjoinCond → NumFieldAffineOpensCond → ClosedsSupportEqCond → ∀ G₀, NumFieldPointCond G₀ → ∀ G,
    (NumFieldPointCond_2 G → NumFieldClosedsCond) ∧ (NumFieldPointCond_5 G → NumFieldClosedsCond_4)
/-- 规定关于 ArithCond_57 的条件。 -/ def ArithCond_57 : Prop := NumFieldPlaceCond → NumFieldPointCond_4 → ClosedsSupportEqCond → NumFieldBelowCond →
  (NumFieldClosedsCond → NumFieldClosedsCond_3 ∧ NumFieldClosedsCond_2) ∧ (NumFieldClosedsCond_4 → NumFieldClosedsCond_5)
end Arithmetic.IsComplete
end
end

/- P.M37285 -/
section
namespace Arithmetic.IsComplete.ArithCond_33
open Variety Arithmetic.V.SchemeSetting
variable {F : Type} [Field F] [NumberField F]
/-- 证明 w.norm 1 = 1。 -/ theorem normEqOne (hL : NumFieldPlaceCond) (w : PlaceA F) : w.norm 1 = 1 := by
  obtain ⟨hmul, -, -, hzeroA, -⟩ := (hL F).1 w 1 1
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (hzeroA.1 h)
  rw [mul_one] at hmul
  exact mul_left_cancel₀ h0 (hmul.symm.trans (mul_one _).symm)
/-- 归纳得 w.bound (N ^ e) = w.bound N ^ e。 -/ theorem boundEq (hL : NumFieldPlaceCond) (w : PlaceA F) (N : ℕ+) (e : ℕ) : w.bound (N ^ e) = w.bound N ^ e := by
  induction e with
  | zero => simp [PlaceA.bound, normEqOne hL w]
  | succ e ih => rw [pow_succ, pow_succ, ((hL F).2.1 w (N ^ e) N).2.1, ih]
/-- 证明 w.bound (N i) ≤ w.bound (∏ j, N j)。 -/ theorem boundBound_3 (hL : NumFieldPlaceCond) (w : PlaceA F) {ι : Type} [Fintype ι] (N : ι → ℕ+) (i : ι) :
    w.bound (N i) ≤ w.bound (∏ j, N j) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ N (Finset.mem_univ i), ((hL F).2.1 w _ _).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w (N i) 1).1) ((hL F).2.1 w _ 1).1
/-- 证明 w.norm (∑ a, x a) ≤ w.bound 2 ^ n * c。 -/ private theorem finsuppLeM (hL : NumFieldPlaceCond) (w : PlaceA F) : ∀ {n : ℕ} (x : Fin n → F) (c : ℝ), 0 ≤ c →
    (∀ a, w.norm (x a) ≤ c) → w.norm (∑ a, x a) ≤ w.bound 2 ^ n * c := by
  intro n
  induction n with
  | zero =>
    intro x c hc _
    have h0 : w.norm 0 = 0 := ((hL F).1 w 0 0).2.2.2.1.2 rfl
    simpa [h0] using hc
  | succ n ih =>
    intro x c hc hx
    have h2 : 1 ≤ w.bound 2 := ((hL F).2.1 w 2 1).1
    have hpowA : 1 ≤ w.bound 2 ^ n := one_le_pow₀ h2
    rw [Fin.sum_univ_succ]
    refine (((hL F).1 w (x 0) (∑ a : Fin n, x a.succ)).2.2.2.2).trans ?_
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left (max_le ?_ (ih _ c hc fun a => hx a.succ)) (zero_le_one.trans h2)
    exact (hx 0).trans (le_mul_of_one_le_left hc hpowA)
/-- 选取满足所列不等式的 a。 -/ theorem oneLeBound_4 (hL : NumFieldPlaceCond) (w : PlaceA F) {n : ℕ} (x : Fin n → F)
    (hx : ∑ a, x a = 1) : ∃ a, 1 ≤ w.bound (2 ^ n) * w.norm (x a) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hx
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun a => w.norm (x a)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨a, ?_⟩
  have h := finsuppLeM hL w x (w.norm (x a)) ((hL F).1 w (x a) 0).2.2.1 fun b => ha b (Finset.mem_univ b)
  rwa [hx, normEqOne hL w, ← boundEq hL w 2 n] at h
omit [NumberField F]
variable {k : Type} [Field k] {V : Variety k} [Algebra k F]
/-- 归纳得 P.valueAux (f ^ e) = P.valueAux f ^ e。 -/ theorem valueEq_5 (P : V.PtA F) {f : V.K} (hf : RegAt P.pt f) (e : ℕ) :
    P.valueAux (f ^ e) = P.valueAux f ^ e := by
  induction e with
  | zero => rw [pow_zero, pow_zero, ← map_one (algebraMap k V.K), P.schemeEq, map_one]
  | succ e ih => rw [pow_succ, pow_succ, P.mulDistinct ((localRing P.pt).pow_mem hf e) hf, ih]
/-- 给出 P.valueAux (∑ a, f a) 的等价表达式。 -/ theorem valueEq_4 (P : V.PtA F) {n : ℕ} (f : Fin n → V.K) (hf : ∀ a, RegAt P.pt (f a)) :
    P.valueAux (∑ a, f a) = ∑ a, P.valueAux (f a) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [← map_zero (algebraMap k V.K), P.schemeEq, map_zero]
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, P.valueEq_2 (hf 0) ((localRing P.pt).sum_mem fun a _ => hf a.succ),
      ih _ fun a => hf a.succ]
end Arithmetic.IsComplete.ArithCond_33
end

/- P.M51217 -/
section
namespace Arithmetic.IsComplete.ArithCond_33
open Variety Arithmetic.V.SchemeSetting
/-- 归纳得 w.norm (x ^ e) = w.norm x ^ e。 -/ private theorem normEqFn (hL : NumFieldPlaceCond) {F : Type} [Field F] [NumberField F] (w : PlaceA F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  induction e with
  | zero => rw [pow_zero, pow_zero, normEqOne hL]
  | succ n ih => rw [pow_succ, pow_succ, ((hL F).1 w _ _).1, ih]
/-- 选取满足所列约束的 N'。 -/ theorem oneLeBound_3 (hL : NumFieldPlaceCond) (hB : NumFieldAdjoinCond) {k : Type} [Field k] [NumberField k]
    {V : Variety k} {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht : IdealMvPolyAevalEqZeroLinear U t) {g h : V.K} {e : ℕ}
    (hg : ∀ y ∈ U.1, RegAt y g) (hgh : ∀ y ∈ U.1, RegAt y (g ^ e * h)) (N M : ℕ+) :
    ∃ N' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.PtA F) (w : PlaceA F), P.pt ∈ U.1 →
      RegAt P.pt h → (∀ j, w.norm (P.valueAux (t j)) ≤ w.bound N) → 1 ≤ w.bound M * w.norm (P.valueAux g) →
        w.norm (P.valueAux h) ≤ w.bound N' := by
  have hAdjoinEq_4 : g ^ e * h ∈ Algebra.adjoin k (Set.range t) := (ht _).1 hgh
  obtain ⟨N₁, hN₁⟩ := hB k V (Fin s) t (g ^ e * h) hAdjoinEq_4 N
  refine ⟨N₁ * M ^ e, fun F _ _ _ P w hP hh hNormEqLtOfLeOfLt hGLeM => ?_⟩
  have hreg : ∀ j, RegAt P.pt (t j) := fun j =>
    (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt hP
  have hle := (hN₁ F P w hreg hNormEqLtOfLeOfLt).2
  have hgPImpl : RegAt P.pt g := hg _ hP
  rw [P.mulDistinct ((localRing P.pt).pow_mem hgPImpl e) hh, valueEq_5 P hgPImpl] at hle
  have hnorm := (hL F).1 w
  have hbound := (hL F).2.1 w
  rw [(hnorm _ _).1, normEqFn hL] at hle
  rw [(hbound N₁ (M ^ e)).2.1, boundEq hL]
  have hM : 0 ≤ w.bound M := zero_le_one.trans (hbound M 1).1
  have honeA : 1 ≤ w.bound M ^ e * w.norm (P.valueAux g) ^ e := by
    rw [← mul_pow]
    exact one_le_pow₀ hGLeM
  calc w.norm (P.valueAux h) ≤ w.bound M ^ e * w.norm (P.valueAux g) ^ e * w.norm (P.valueAux h) :=
        le_mul_of_one_le_left (hnorm _ 0).2.2.1 honeA
    _ = w.bound M ^ e * (w.norm (P.valueAux g) ^ e * w.norm (P.valueAux h)) := mul_assoc _ _ _
    _ ≤ w.bound M ^ e * w.bound N₁ := mul_le_mul_of_nonneg_left hle (pow_nonneg hM e)
    _ = w.bound N₁ * w.bound M ^ e := mul_comm _ _
end Arithmetic.IsComplete.ArithCond_33
end

/- P.M15277 -/
section
namespace Arithmetic.IsComplete.ArithCond_33
open Variety Arithmetic.V.SchemeSetting
/-- 选取满足所列约束的 M。 -/ theorem oneLeBound_2 (hL : NumFieldPlaceCond) (hB : NumFieldAdjoinCond) {k : Type} [Field k] [NumberField k]
    {V : Variety k} {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht : IdealMvPolyAevalEqZeroLinear U t) {n : ℕ}
    (g c : Fin n → V.K) (hg : ∀ a, ∀ y ∈ U.1, RegAt y (g a)) (hc : ∀ a, ∀ y ∈ U.1, RegAt y (c a))
    (hgcImpl : ∑ a, c a * g a = 1) (N : ℕ+) :
    ∃ M : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.PtA F) (w : PlaceA F), P.pt ∈ U.1 →
      (∀ j, w.norm (P.valueAux (t j)) ≤ w.bound N) → ∃ a, 1 ≤ w.bound M * w.norm (P.valueAux (g a)) := by
  classical
  have hreg : ∀ y ∈ U.1, ∀ j, RegAt y (t j) := fun y hy j =>
    (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) y hy
  choose N' hN' using fun a => hB k V (Fin s) t (c a) ((ht (c a)).1 (hc a)) N
  refine ⟨2 ^ n * ∏ a, N' a, ?_⟩
  intro F _ _ _ P w hP hbdAux
  have hcg : ∀ a, RegAt P.pt (c a * g a) := fun a => (localRing P.pt).mul_mem (hc a _ hP) (hg a _ hP)
  have hsum : ∑ a, P.valueAux (c a) * P.valueAux (g a) = 1 := by
    have h1 : P.valueAux (∑ a, c a * g a) = 1 := by
      rw [hgcImpl, ← map_one (algebraMap k V.K), P.schemeEq, map_one]
    rw [valueEq_4 P _ hcg] at h1
    simpa only [P.mulDistinct (hc _ _ hP) (hg _ _ hP)] using h1
  obtain ⟨a, ha⟩ := oneLeBound_4 hL w _ hsum
  refine ⟨a, ?_⟩
  obtain ⟨hmul, -, -, -, -⟩ := (hL F).1 w (P.valueAux (c a)) (P.valueAux (g a))
  have hg0 : 0 ≤ w.norm (P.valueAux (g a)) := ((hL F).1 w (P.valueAux (g a)) 0).2.2.1
  have h2 : 1 ≤ w.bound (2 ^ n) := ((hL F).2.1 w (2 ^ n) 1).1
  have hc' : w.norm (P.valueAux (c a)) ≤ w.bound (∏ b, N' b) :=
    ((hN' a F P w (hreg _ hP) hbdAux).2).trans (boundBound_3 hL w N' a)
  rw [((hL F).2.1 w (2 ^ n) (∏ b, N' b)).2.1, mul_assoc]
  rw [hmul] at ha
  calc 1 ≤ w.bound (2 ^ n) * (w.norm (P.valueAux (c a)) * w.norm (P.valueAux (g a))) := ha
    _ ≤ w.bound (2 ^ n) * (w.bound (∏ b, N' b) * w.norm (P.valueAux (g a))) := by
      gcongr
end Arithmetic.IsComplete.ArithCond_33
end

/- P.M80057 -/
section
namespace Arithmetic.IsComplete
open Variety Arithmetic.V.SchemeSetting Arithmetic.IsComplete.ArithCond_33
variable {k : Type} [Field k] {V : Variety k}
/-- 证明条件 IsUnitAt x f。 -/ private theorem hDEqn {D : V.Divisor} {U : V.X.affineOpens} {f : V.K} (hf : D.EqnCond_3 U f)
    {x : V.X} (hx : x ∈ U.1) (hD : x ∉ D.supportEq_2) : IsUnitAt x f := by
  have hD' : IsUnitAt x (D.eqn x) := by
    by_contra h
    exact hD h
  have h := (hf x hx).mul hD'
  rwa [div_mul_cancel₀ f (D.eqnNeZero x)] at h
/-- 证明条件 IsUnitAt y (f / g)。 -/ private theorem algebraMapPresheaf_2 {D : V.Divisor} {y : V.X} {f g : V.K} (hf : IsUnitAt y (f / D.eqn y))
    (hg : IsUnitAt y (g / D.eqn y)) : IsUnitAt y (f / g) := by
  have h := hf.mul hg.fderivE
  rwa [inv_div, div_mul_div_cancel₀ (D.eqnNeZero y)] at h
/-- 给出 P.valueAux (u / v) 的等价表达式。 -/ private theorem valueEqAeval_3 {F : Type} [Field F] [Algebra k F] (P : V.PtA F) {u v : V.K} (hu : IsUnitAt P.pt u)
    (hvAux : IsUnitAt P.pt v) : P.valueAux (u / v) = P.valueAux u * (P.valueAux v)⁻¹ := by
  rw [div_eq_mul_inv, P.mulDistinct hu.2.1 hvAux.2.2, P.valueEq_6 hvAux]
/-- 估计 |l + Real.log (w.norm u)| 的上界。 -/ private theorem logNormAux_2 (hL : NumFieldPlaceCond) {F : Type} [Field F] [NumberField F] (w : PlaceA F) {l : ℝ}
    {u v : F} (hu : u ≠ 0) (hvAux : v ≠ 0) {A B C : ℕ+} (hA : |l + Real.log (w.norm v)| ≤ Real.log (w.bound A))
    (hB : w.norm (u * v⁻¹) ≤ w.bound B) (hC : w.norm (v * u⁻¹) ≤ w.bound C) :
    |l + Real.log (w.norm u)| ≤ Real.log (w.bound (A * B * C)) := by
  have hpos : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne ((hL F).1 w x x).2.2.1 (Ne.symm fun h => hx ((((hL F).1 w x x).2.2.2.1).1 h))
  have hquot : ∀ x y : F, x ≠ 0 → y ≠ 0 →
      Real.log (w.norm (x * y⁻¹)) = Real.log (w.norm x) - Real.log (w.norm y) := fun x y hx hy => by
    rw [((hL F).1 w x y⁻¹).1, ((hL F).1 w y y).2.1, Real.log_mul (hpos x hx).ne' (inv_pos.2 (hpos y hy)).ne',
      Real.log_inv, sub_eq_add_neg]
  have hbound : ∀ N : ℕ+, 1 ≤ w.bound N := fun N => ((hL F).2.1 w N N).1
  have hB' := Real.log_le_log (hpos _ (mul_ne_zero hu (inv_ne_zero hvAux))) hB
  have hC' := Real.log_le_log (hpos _ (mul_ne_zero hvAux (inv_ne_zero hu))) hC
  rw [hquot u v hu hvAux] at hB'
  rw [hquot v u hvAux hu] at hC'
  have hBallEqMemBallSelf := Real.log_nonneg (hbound B)
  have muAux := Real.log_nonneg (hbound C)
  have hNeA : ∀ N : ℕ+, w.bound N ≠ 0 := fun N => (one_pos.trans_le (hbound N)).ne'
  rw [((hL F).2.1 w (A * B) C).2.1, ((hL F).2.1 w A B).2.1, Real.log_mul (mul_ne_zero (hNeA A) (hNeA B)) (hNeA C),
    Real.log_mul (hNeA A) (hNeA B)]
  rw [abs_le] at hA ⊢
  constructor <;> linarith [hA.1, hA.2]
/-- 证明条件 ArithCond_33。 -/ theorem swapAbsurd : ArithCond_33 := by
  intro hL hB hC k _ _ V D l U f s t hW hf ht N
  by_cases hNeA : ∃ x, x ∈ U.1
  swap
  · exact ⟨1, fun F _ _ _ P w hP => absurd ⟨P.pt, hP⟩ hNeA⟩
  choose ExpSymMatrixCond_2 fx mvPBd2 matrixAddBoundGt hxU hfx htx isIntegralAux_183 using hW
  obtain ⟨n, xa, g, c, hreg, hsum, hpowA⟩ := hC k V U (fun x => (ExpSymMatrixCond_2 x).1) hNeA hxU
  obtain ⟨M, hM⟩ := oneLeBound_2 hL hB ht g c (fun a y hy => (hreg a y hy).1)
    (fun a y hy => (hreg a y hy).2.1) hsum N
  have hRegAtEqSubsetAdjoin : ∀ x (j : Fin (mvPBd2 x)), ∀ y ∈ (ExpSymMatrixCond_2 x).1, RegAt y (matrixAddBoundGt x j) := fun x j =>
    (htx x (matrixAddBoundGt x j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩)
  have hquot : ∀ x, ∀ y ∈ U.1, y ∈ (ExpSymMatrixCond_2 x).1 → IsUnitAt y (f / fx x) := fun x y hy hyx =>
    algebraMapPresheaf_2 (hf y hy) (hfx x y hyx)
  have hQuotOfSizeEqHquot : ∀ x, ∀ y ∈ U.1, y ∈ (ExpSymMatrixCond_2 x).1 → IsUnitAt y (fx x / f) := fun x y hy hyx => by
    rw [← inv_div]
    exact (hquot x y hy hyx).fderivE
  have iteratedPreimage : ∀ (a : Fin n) (h : V.K), (∀ y ∈ U.1, y ∈ (ExpSymMatrixCond_2 (xa a)).1 → RegAt y h) → ∃ N' : ℕ+,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.PtA F) (w : PlaceA F), P.pt ∈ U.1 →
        RegAt P.pt h → (∀ j, w.norm (P.valueAux (t j)) ≤ w.bound N) → 1 ≤ w.bound M * w.norm (P.valueAux (g a)) →
          w.norm (P.valueAux h) ≤ w.bound N' := by
    intro a h hh
    obtain ⟨e, he⟩ := hpowA a h hh
    exact oneLeBound_3 hL hB ht (fun y hy => (hreg a y hy).1) he N M
  choose NT cardAux_125 using fun a (j : Fin (mvPBd2 (xa a))) => iteratedPreimage a (matrixAddBoundGt (xa a) j) fun y _ hy => hRegAtEqSubsetAdjoin _ j y hy
  choose MvPolyAlgNumbers_2 idealAbsNorm_17 using fun a => iteratedPreimage a (f / fx (xa a)) fun y hy hyx => (hquot _ y hy hyx).2.1
  choose subringAux_45 real33 using fun a => iteratedPreimage a (fx (xa a) / f) fun y hy hyx => (hQuotOfSizeEqHquot _ y hy hyx).2.1
  choose sMon7 hNW using fun a => isIntegralAux_183 (xa a) (∏ j, NT a j)
  refine ⟨∏ a, sMon7 a * MvPolyAlgNumbers_2 a * subringAux_45 a, fun F _ _ _ P w hPU hdAux hEvalGtElim => ?_⟩
  obtain ⟨a, ha⟩ := hM F P w hPU hEvalGtElim
  have hga : IsUnitAt P.pt (g a) := by
    refine P.valueIff.1 fun h0 => ?_
    rw [h0, (((hL F).1 w 0 0).2.2.2.1).2 rfl, mul_zero] at ha
    exact absurd ha (by norm_num)
  have hPx : P.pt ∈ (ExpSymMatrixCond_2 (xa a)).1 := (hreg a P.pt hPU).2.2 hga
  have hfP : IsUnitAt P.pt f := hDEqn hf hPU hdAux
  have hHDEqnEq : IsUnitAt P.pt (fx (xa a)) := hDEqn (hfx _) hPx hdAux
  have hWa := hNW a F P w hPx hdAux fun j =>
    (cardAux_125 a j F P w hPU (hRegAtEqSubsetAdjoin _ j _ hPx) hEvalGtElim ha).trans (boundBound_3 hL w (NT a) j)
  have hQa := idealAbsNorm_17 a F P w hPU (hquot _ _ hPU hPx).2.1 hEvalGtElim ha
  have hRLeA := real33 a F P w hPU (hQuotOfSizeEqHquot _ _ hPU hPx).2.1 hEvalGtElim ha
  rw [valueEqAeval_3 P hfP hHDEqnEq] at hQa
  rw [valueEqAeval_3 P hHDEqnEq hfP] at hRLeA
  have honeA : 1 ≤ w.bound (sMon7 a * MvPolyAlgNumbers_2 a * subringAux_45 a) := ((hL F).2.1 w _ 1).1
  exact (logNormAux_2 hL w (P.valueIff.2 hfP) (P.valueIff.2 hHDEqnEq) hWa hQa hRLeA).trans
    (Real.log_le_log (one_pos.trans_le honeA) (boundBound_3 hL w (fun a => sMon7 a * MvPolyAlgNumbers_2 a * subringAux_45 a) a))
end Arithmetic.IsComplete
end

/- P.M53709 -/
section
noncomputable section
namespace Arithmetic.IsComplete.ArithCond_34
open Arithmetic.IsComplete Arithmetic.IsComplete.Variety Arithmetic.V Module
variable {k : Type} [Field k] {V : Variety k}
variable (A : V.Divisor)
/-- 证明条件 A.WittVectorMvPolyCond m 0。 -/ theorem zeroMulLocalRing (m : ℕ) : A.WittVectorMvPolyCond m 0 := fun x => by
  rw [zero_mul]
  exact (localRing x).zero_mem
/-- 证明条件 A.WittVectorMvPolyCond m (f + g)。 -/ theorem addMulLocalRing {m : ℕ} {f g : V.K} (hf : A.WittVectorMvPolyCond m f) (hg : A.WittVectorMvPolyCond m g) : A.WittVectorMvPolyCond m (f + g) := fun x => by
  rw [add_mul]
  exact (localRing x).add_mem (hf x) (hg x)
/-- 证明条件 A.WittVectorMvPolyCond m (c • f)。 -/ theorem smulDefMulAssoc {m : ℕ} (c : k) {f : V.K} (hf : A.WittVectorMvPolyCond m f) : A.WittVectorMvPolyCond m (c • f) := fun x => by
  rw [Algebra.smul_def, mul_assoc]
  exact (localRing x).mul_mem (regAtAlgebraMap x c) (hf x)
/-- 证明条件 A.WittVectorMvPolyCond (m + m') (f * g)。 -/ theorem powAddMulMulMulComm {m m' : ℕ} {f g : V.K} (hf : A.WittVectorMvPolyCond m f) (hg : A.WittVectorMvPolyCond m' g) :
    A.WittVectorMvPolyCond (m + m') (f * g) := fun x => by
  rw [pow_add, mul_mul_mul_comm]
  exact (localRing x).mul_mem (hf x) (hg x)
/-- 用维特向量定义 specialisesLeLogHeight。 -/ def specialisesLeLogHeight (m : ℕ) : Submodule k V.K :=
  { carrier := {f | A.WittVectorMvPolyCond m f}
  , add_mem' := addMulLocalRing A
    zero_mem' := zeroMulLocalRing A m
    smul_mem' c _ hf := smulDefMulAssoc A c hf }
/-- 化简左端为 specialisesLeLogHeight A m。 -/ theorem submodEq_155 (m : ℕ) : Submodule.span k {f | A.WittVectorMvPolyCond m f} = specialisesLeLogHeight A m :=
  Submodule.span_eq (specialisesLeLogHeight A m)
/-- 选取 m 使 0 < m。 -/ theorem existsAndEventuallyFilter (hA : A.AtTopDimCond) : ∃ m, 0 < m ∧ ∃ f, f ≠ 0 ∧ A.WittVectorMvPolyCond m f := by
  obtain ⟨c, hc, evalEq_510⟩ := hA
  obtain ⟨m, hm, hm1⟩ := (evalEq_510.and_eventually (Filter.eventually_ge_atTop 1)).exists
  have hpowA : (1 : ℝ) ≤ (m : ℝ) ^ V.dim := one_le_pow₀ (by exact_mod_cast hm1)
  have hpos : (0 : ℝ) < finrank k (Submodule.span k {f | A.WittVectorMvPolyCond m f}) :=
    lt_of_lt_of_le (mul_pos hc (lt_of_lt_of_le one_pos hpowA)) hm
  rw [submodEq_155] at hpos
  have hNeA : specialisesLeLogHeight A m ≠ ⊥ := fun h => by
    rw [h, finrank_bot, Nat.cast_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨f, hf, rEqZero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNeA
  exact ⟨m, hm1, f, rEqZero, hf⟩
/-- 用维特向量定义 intermediateFieldAux_29。 -/ def intermediateFieldAux_29 : IntermediateField k V.K :=
  IntermediateField.adjoin k {f | ∃ m, 0 < m ∧ ∃ s s', A.WittVectorMvPolyCond m s ∧ A.WittVectorMvPolyCond m s' ∧ s' ≠ 0 ∧ f = s / s'}
/-- 证明 s / s' ∈ intermediateFieldAux_29 A。 -/ theorem intermediateFieldMembership_4 {m : ℕ} (hm : 0 < m) {s s' : V.K} (hs : A.WittVectorMvPolyCond m s) (hs' : A.WittVectorMvPolyCond m s')
    (h0 : s' ≠ 0) : s / s' ∈ intermediateFieldAux_29 A :=
  IntermediateField.subset_adjoin _ _ ⟨m, hm, s, s', hs, hs', h0, rfl⟩
end Arithmetic.IsComplete.ArithCond_34
end
end

/- P.M31829 -/
section
noncomputable section
namespace Arithmetic.IsComplete.ArithCond_34
open Arithmetic.IsComplete Arithmetic.IsComplete.Variety Arithmetic.V Module
variable {k : Type} [Field k] {V : Variety k}
variable (A : V.Divisor)
/-- 证明向量族的线性无关性。 -/ theorem linearIndependentGtPow_5 {m N : ℕ} (hm : 0 < m) (f : Fin N → V.K) (hf : LinearIndependent k f)
    (hs : ∀ a, A.WittVectorMvPolyCond m (f a)) {y : V.K} (hy : Transcendental (intermediateFieldAux_29 A) y) :
    LinearIndependent k fun p : Fin (m + 1) × Fin N => y ^ (p.1 : ℕ) * f p.2 := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact linearIndependent_empty_type
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set s : Fin (m + 1) → V.K := fun j => ∑ a, c (j, a) • f a with hs_defImpl
  have hsecImpl : ∀ j, s j ∈ specialisesLeLogHeight A m := fun j =>
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hs a)
  have hsum : ∑ j : Fin (m + 1), y ^ (j : ℕ) * s j = 0 := by
    rw [← hc, Fintype.sum_prod_type]
    simp only [hs_defImpl, Finset.mul_sum, mul_smul_comm]
  have hs0 : ∀ j, s j = 0 := by
    by_contra h
    obtain ⟨j0A, hj0⟩ := not_forall.mp h
    have pairIdentity : f ⟨0, hN⟩ ≠ 0 := hf.ne_zero _
    let r : Fin (m + 1) → intermediateFieldAux_29 A := fun j =>
      ⟨s j / f ⟨0, hN⟩, intermediateFieldMembership_4 A hm (hsecImpl j) (hs _) pairIdentity⟩
    apply hy
    refine ⟨∑ j : Fin (m + 1), Polynomial.C (r j) * Polynomial.X ^ (j : ℕ), ?_, ?_⟩
    · intro hp
      have hc0 := congrArg (fun q : Polynomial (intermediateFieldAux_29 A) => q.coeff (j0A : ℕ)) hp
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Polynomial.coeff_zero] at hc0
      have hc1 := congrArg (fun x : intermediateFieldAux_29 A => (x : V.K)) hc0
      simp only [r, IntermediateField.coe_zero, div_eq_zero_iff, pairIdentity, or_false] at hc1
      exact hj0 hc1
    · simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        IntermediateField.algebraMap_apply, r]
      have hdivAux : ∑ j : Fin (m + 1), s j / f ⟨0, hN⟩ * y ^ (j : ℕ) =
          (∑ j : Fin (m + 1), y ^ (j : ℕ) * s j) / f ⟨0, hN⟩ := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hdivAux, hsum, zero_div]
  intro p
  exact Fintype.linearIndependent_iff.mp hf (fun a => c (p.1, a)) (hs0 p.1) p.2
end Arithmetic.IsComplete.ArithCond_34
end
end

/- P.M30170 -/
section
noncomputable section
namespace Arithmetic.IsComplete.ArithCond_34
open Arithmetic.IsComplete Arithmetic.IsComplete.Variety Arithmetic.V Module
variable {k : Type} [Field k] {V : Variety k}
variable [NumberField k]
/-- 证明条件 IsTranscendenceBasis k 𝒜.τ。 -/ theorem isTranscendenceBasisAux_13 (hD : NumFieldDimCond) {q s : ℕ} (𝒜 : V.Atlas q s) : IsTranscendenceBasis k 𝒜.τ := by
  have h1 : AlgebraicIndependent ℚ 𝒜.τ := 𝒜.independent
  have hQ : IsTranscendenceBasis ℚ 𝒜.τ := by
    refine h1.isTranscendenceBasis_iff_isAlgebraic.mpr ⟨fun f => ?_⟩
    by_contra hf
    have hind := (h1.option_iff_transcendental f).mpr hf
    obtain ⟨H, hH0, -, hH⟩ := ((hD k V 𝒜.τ h1).1 f).choose_spec
    apply hH0
    apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
    rw [map_zero]
    apply hind
    rw [map_zero, MvPolynomial.aeval_map_algebraMap]
    exact hH
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).mp hQ
/-- 证明条件 (⊤ : IntermediateField k V.K).FG。 -/ theorem intermediateFieldGen {q s : ℕ} (𝒜 : V.Atlas q s) : (⊤ : IntermediateField k V.K).FG := by
  have hle : IntermediateField.adjoin ℚ (Set.range (𝒜.t 0)) ≤
      (IntermediateField.adjoin k (Set.range (𝒜.t 0))).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin k _)
  have htop : IntermediateField.adjoin k (Set.range (𝒜.t 0)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin ℚ (Set.range (𝒜.t 0)) := by
      rw [show IntermediateField.adjoin ℚ (Set.range (𝒜.t 0)) = ⊤ from 𝒜.generates]
      trivial
    exact hle hx
  exact IntermediateField.fg_def.mpr ⟨_, Set.finite_range _, htop⟩
end Arithmetic.IsComplete.ArithCond_34
end
end

/- P.M72171 -/
section
noncomputable section
namespace Arithmetic.IsComplete.ArithCond_34
open Arithmetic.IsComplete Arithmetic.IsComplete.Variety Arithmetic.V Module
variable {k : Type} [Field k] {V : Variety k}
variable [NumberField k]
/-- 选取满足所列约束的 m。 -/ theorem algebraicIndependentGt_5 (hE : NumFieldEqnCondCond) (hD : NumFieldDimCond) (A : V.Divisor)
    (h : Algebra.IsAlgebraic (intermediateFieldAux_29 A) V.K) :
    ∃ (m : Fin V.dim → ℕ) (s s' : Fin V.dim → V.K),
      (∀ i, 0 < m i ∧ A.WittVectorMvPolyCond (m i) (s i) ∧ A.WittVectorMvPolyCond (m i) (s' i) ∧ s' i ≠ 0) ∧
        AlgebraicIndependent k fun i => s i / s' i := by
  obtain ⟨_, _, 𝒜, -, -⟩ := hE k V Empty Empty.elim
  have hτ := isTranscendenceBasisAux_13 hD 𝒜
  let S : Set V.K :=
    {f | ∃ m, 0 < m ∧ ∃ s s', A.WittVectorMvPolyCond m s ∧ A.WittVectorMvPolyCond m s' ∧ s' ≠ 0 ∧ f = s / s'}
  have hK : Algebra.IsAlgebraic (Algebra.adjoin k S) V.K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp h
  obtain ⟨u, hPMemS, hu⟩ := exists_isTranscendenceBasis_subset (R := k) S
  obtain ⟨e⟩ := Cardinal.eq.mp (hτ.cardinalMk_eq hu)
  choose m hm s s' hs hs' h0 he using fun i => hPMemS (e i).2
  refine ⟨m, s, s', fun i => ⟨hm i, hs i, hs' i, h0 i⟩, ?_⟩
  have hfunAux : (fun i => s i / s' i) = ((↑) : u → V.K) ∘ e := funext fun i => (he i).symm
  rw [hfunAux]
  exact hu.1.comp e e.injective
end Arithmetic.IsComplete.ArithCond_34
end
end

/- P.M33697 -/
section
noncomputable section
namespace Arithmetic.IsComplete.ArithCond_34
open Arithmetic.IsComplete Arithmetic.IsComplete.Variety Arithmetic.V Module
variable {k : Type} [Field k] {V : Variety k}
variable (A : V.Divisor)
/-- 证明条件 ValSubringAlgebraMapCond_9。 -/ theorem elimGtPow (hC : ValSubringAlgebraMapCond_7) {ι : Type} (U : ι → V.X.affineOpens) (hU : ∀ x, ∃ i, x ∈ (U i).1)
    (a : ι → V.K) (ha : ∀ i, A.EqnCond_3 (U i) (a i)) (y : V.K) {m j : ℕ} (hj : j ≤ m) {f : V.K}
    (hf : A.WittVectorMvPolyCond m f) :
    ValSubringAlgebraMapCond_9 k (Sum.elim (fun i => (a i)⁻¹) fun _ : Unit => y) (2 * m) (y ^ j * f) := by
  intro O hO B hB hb
  obtain ⟨x, hx⟩ := hC k V O hO
  obtain ⟨i, hi⟩ := hU x
  have hu := ha i x hi
  have hai : a i ≠ 0 := fun h => hu.1 (by rw [h, zero_div])
  have hreg : f * A.eqn x ^ m * (a i / A.eqn x) ^ m ∈ localRing x :=
    (localRing x).mul_mem (hf x) ((localRing x).pow_mem hu.2.1 m)
  have heq : f * A.eqn x ^ m * (a i / A.eqn x) ^ m = f * a i ^ m := by
    rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero m (A.eqnNeZero x))]
  rw [heq] at hreg
  have h1 : O.valuation (f * a i ^ m) ≤ 1 := (O.valuation_le_one_iff _).2 (hx _ hreg)
  have hPBound_8 : O.valuation (a i)⁻¹ ≤ B := hb (Sum.inl i)
  have hy : O.valuation y ≤ B := hb (Sum.inr ())
  have hfB : O.valuation f ≤ B ^ m := by
    have hf' : f = f * a i ^ m * ((a i)⁻¹) ^ m := by
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hai, one_pow, mul_one]
    rw [hf', map_mul, map_pow]
    calc O.valuation (f * a i ^ m) * O.valuation (a i)⁻¹ ^ m ≤ 1 * B ^ m :=
          mul_le_mul' h1 (pow_le_pow_left₀ zero_le hPBound_8 m)
      _ = B ^ m := one_mul _
  rw [map_mul, map_pow, two_mul, pow_add]
  exact mul_le_mul' ((pow_le_pow_left₀ zero_le hy j).trans (pow_le_pow_right₀ hB hj)) hfB
end Arithmetic.IsComplete.ArithCond_34
end
end

/- P.M57519 -/
section
noncomputable section
namespace Arithmetic.IsComplete.ArithCond_34
open Arithmetic.IsComplete Arithmetic.IsComplete.Variety Arithmetic.V Module
variable {k : Type} [Field k] {V : Variety k}
variable [NumberField k]
/-- 排除 A.AtTopDimCond。 -/ theorem notDimElim (hP : CharZeroIsTranscendenceBasis_5) (hE : NumFieldEqnCondCond) (hD : NumFieldDimCond) (hC : ValSubringAlgebraMapCond_7)
    (A : V.Divisor) {y : V.K} (hy : Transcendental (intermediateFieldAux_29 A) y) : ¬ A.AtTopDimCond := by
  rintro ⟨c, hc, evalEq_510⟩
  obtain ⟨q, s, 𝒜, -, hEqAux⟩ := hE k V Unit fun _ => A
  choose a ha using hEqAux ()
  obtain ⟨C, sizes6⟩ := hP k V.K (Fin (q + 1) ⊕ Unit) V.dim 𝒜.τ
    (Sum.elim (fun i => (a i)⁻¹) fun _ : Unit => y)
    (isTranscendenceBasisAux_13 hD 𝒜) (intermediateFieldGen 𝒜)
  set n := V.dim
  obtain ⟨m, house8, hmM⟩ :=
    (evalEq_510.and_eventually (Filter.eventually_ge_atTop (⌈(C : ℝ) * 3 ^ n / c⌉₊ + 1))).exists
  rw [submodEq_155] at house8
  have hm : 0 < m := by omega
  have hMultiplicityEqBy : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < c * (m : ℝ) ^ n := by positivity
  have hfin : 0 < finrank k (specialisesLeLogHeight A m) := by exact_mod_cast hpos.trans_le house8
  have := Module.finite_of_finrank_pos hfin
  set h := finrank k (specialisesLeLogHeight A m)
  let f : Fin h → V.K := fun i => (Module.finBasis k (specialisesLeLogHeight A m) i : V.K)
  have hf : LinearIndependent k f :=
    (Module.finBasis k (specialisesLeLogHeight A m)).linearIndependent.map' (specialisesLeLogHeight A m).subtype
      (Submodule.ker_subtype _)
  have hs : ∀ i, A.WittVectorMvPolyCond m (f i) := fun i => (Module.finBasis k (specialisesLeLogHeight A m) i).2
  have hind := linearIndependentGtPow_5 A hm f hf hs hy
  have hbound := sizes6 (2 * m) ((m + 1) * h)
    ((fun p : Fin (m + 1) × Fin h => y ^ (p.1 : ℕ) * f p.2) ∘ finProdFinEquiv.symm)
    (hind.comp _ finProdFinEquiv.symm.injective)
    fun j => elimGtPow A hC 𝒜.U 𝒜.covers a ha y
      (Nat.lt_succ_iff.mp (finProdFinEquiv.symm j).1.2) (hs _)
  have hPowEqHbound : ((m : ℝ) + 1) * h ≤ C * (2 * m + 1) ^ n := by exact_mod_cast hbound
  have h3 : ((2 : ℝ) * m + 1) ^ n ≤ 3 ^ n * (m : ℝ) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) n
  have hmn : (0 : ℝ) < (m : ℝ) ^ n := by positivity
  have key : c * ((m : ℝ) + 1) ≤ C * 3 ^ n := by
    have h1 : c * (m : ℝ) ^ n * ((m : ℝ) + 1) ≤ (C * 3 ^ n) * (m : ℝ) ^ n := by
      calc c * (m : ℝ) ^ n * ((m : ℝ) + 1) ≤ (h : ℝ) * ((m : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right house8 (by positivity)
        _ = ((m : ℝ) + 1) * h := mul_comm _ _
        _ ≤ C * (2 * m + 1) ^ n := hPowEqHbound
        _ ≤ C * (3 ^ n * (m : ℝ) ^ n) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (C * 3 ^ n) * (m : ℝ) ^ n := by ring
    nlinarith
  have hceil : (C : ℝ) * 3 ^ n / c < m := by
    have := Nat.le_ceil ((C : ℝ) * 3 ^ n / c)
    have hM : ((⌈(C : ℝ) * 3 ^ n / c⌉₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hmM
    push_cast at hM
    linarith
  rw [div_lt_iff₀ hc] at hceil
  nlinarith
end Arithmetic.IsComplete.ArithCond_34
end
end

/- P.M87209 -/
section
noncomputable section
namespace Arithmetic.IsComplete
open AlgebraicGeometry NumberField Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Variety
namespace ArithCond_15
/-- 证明代数无关性。 -/ private theorem cardLinearIndependent {k K : Type} [Field k] [CharZero k]
    [Field K] [CharZero K] [Algebra k K] {n : ℕ} (x : Fin n → K)
    (hx : LinearIndependent K fun l ↦ KaehlerDifferential.D k K (x l)) :
    AlgebraicIndependent ℚ x := by
  classical
  set v : Fin n → Ω[K⁄k] := fun l ↦ KaehlerDifferential.D k K (x l)
  have hs := hx.linearIndepOn_id
  let b := Basis.extend hs
  have hmem : ∀ l, v l ∈ hs.extend (Set.subset_univ _) := fun l ↦ Basis.subset_extend hs ⟨l, rfl⟩
  let E : Fin n → Derivation k K K := fun l ↦
    (b.coord ⟨v l, hmem l⟩).compDer (KaehlerDifferential.D k K)
  refine Arithmetic.V.MatrixLinearIndependentCondition.algebraicIndependent_5 x
    (fun l ↦ (E l).restrictScalars ℚ) fun j i ↦ ?_
  have hb : b ⟨v j, hmem j⟩ = v j := Basis.extend_apply_self hs _
  change b.coord ⟨v i, hmem i⟩ (v j) = _
  rw [← hb, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  simp only [Subtype.mk.injEq, hx.injective.eq_iff]
/-- 证明 f ∈ L。 -/ private theorem fMemO_2 {k K : Type} [Field k] [Field K] [CharZero K] [Algebra k K]
    (L : IntermediateField ℚ K) (hk : ∀ a : k, algebraMap k K a ∈ L) {S : Set K}
    (hS : S ⊆ L) {f : K} (hf : f ∈ Algebra.adjoin k S) : f ∈ L :=
  Algebra.adjoin_induction (fun _ h ↦ hS h) hk (fun _ _ _ _ ↦ L.add_mem)
    (fun _ _ _ _ ↦ L.mul_mem) hf
/-- 选取 U 使 x ∈ U.1。 -/ private theorem xMemEqnCond {k : Type} [Field k] (V : Variety k) {ι : Type} [Finite ι]
    (D : ι → V.Divisor) (x : V.X) :
    ∃ U : V.X.affineOpens, x ∈ U.1 ∧ ∀ a, (D a).EqnCond_3 U ((D a).eqn x) := by
  choose O hxO hO using fun a ↦ (D a).locally x
  have hopen : IsOpen (⋂ a, (O a : Set V.X)) := isOpen_iInter_of_finite fun a ↦ (O a).isOpen
  have hx : x ∈ ⋂ a, (O a : Set V.X) := Set.mem_iInter.2 hxO
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWO⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open hx hopen
  exact ⟨⟨W, hW⟩, hxW, fun a y hy ↦ hO a y (Set.mem_iInter.1 (hWO hy) a)⟩
end ArithCond_15
open ArithCond_15 in
/-- 证明条件 ArithCond_15。 -/ theorem hprimHcoord : ArithCond_15 := by
  intro hprim hcoord hValEq hbasis k _ _ V ι _ D
  classical
  obtain ⟨θ, hValuePos_26, hθ⟩ := hprim k
  have submodAux_683 : (θ : k) ≠ 0 := fun h ↦ hValuePos_26 (by exact_mod_cast h)
  set c : V.K := algebraMap k V.K (θ : k) with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact (map_ne_zero_iff _ (algebraMap k V.K).injective).2 submodAux_683
  choose W hxW hWeq using xMemEqnCond V D
  have : CompactSpace V.X := QuasiCompact.compactSpace_of_compactSpace V.toBase
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ ((W x).1 : Set V.X))
    (fun x ↦ (W x).1.isOpen) (fun x _ ↦ Set.mem_iUnion.2 ⟨x, hxW x⟩)
  set q := T.card
  let pt : Fin (q + 1) → V.X := Fin.cons (genericPoint V.X) fun i ↦ (T.equivFin.symm i : V.X)
  let U : Fin (q + 1) → V.X.affineOpens := fun i ↦ W (pt i)
  have hNeA : ∀ i, ∃ x, x ∈ (U i).1 := fun i ↦ ⟨pt i, hxW _⟩
  choose frameAux_97 addBoundGt indicatorAux_20 using fun i ↦ hcoord k V (U i) (hNeA i)
  set S := Finset.univ.sup frameAux_97
  have hsIImpl : ∀ i, frameAux_97 i ≤ S := fun i ↦ Finset.le_sup (Finset.mem_univ i)
  let t : Fin (q + 1) → Fin (S + 1) → V.K := fun i j ↦
    if h : (j : ℕ) < frameAux_97 i then (if addBoundGt i ⟨j, h⟩ = 0 then 1 else addBoundGt i ⟨j, h⟩) else c
  have hadj : ∀ i, Algebra.adjoin k (Set.range (t i)) = Algebra.adjoin k (Set.range (addBoundGt i)) := by
    intro i
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      simp only [t]
      split_ifs
      · exact one_mem _
      · exact Algebra.subset_adjoin ⟨_, rfl⟩
      · exact Subalgebra.algebraMap_mem _ _
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      by_cases h0 : addBoundGt i j = 0
      · rw [h0]
        exact zero_mem _
      · have hj : (j : ℕ) < S + 1 := Nat.lt_succ_of_le ((Nat.le_of_lt j.2).trans (hsIImpl i))
        refine Algebra.subset_adjoin ⟨⟨j, hj⟩, ?_⟩
        simp [t, j.2, h0]
  have hcoords : ∀ i, IdealMvPolyAevalEqZeroLinear (U i) (t i) := fun i f ↦ (indicatorAux_20 i f).trans (by rw [hadj])
  obtain ⟨I, hI, -⟩ := hbasis k V (U 0) (S + 1) (t 0) (pt 0) (hcoords 0) (hxW _)
  refine ⟨q, S + 1,
    { U := U, t := t, base := I, covers := ?_, coordinates := hcoords, ne_zero := ?_,
      generates := ?_, independent := cardLinearIndependent _ hI },
    hNeA, fun a i ↦ ⟨(D a).eqn (pt i), hWeq _ a⟩⟩
  · intro x
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ x))
    refine ⟨(T.equivFin ⟨y, hy⟩).succ, ?_⟩
    simpa [U, pt] using hxy
  · intro i j
    simp only [t]
    split_ifs with h1 h2
    · exact one_ne_zero
    · exact h2
    · exact hc0
  · set L := IntermediateField.adjoin ℚ (Set.range (t 0))
    have hAlgebraMapLeT : c ∈ L := by
      refine IntermediateField.subset_adjoin ℚ _ ⟨⟨S, Nat.lt_succ_self S⟩, ?_⟩
      have : ¬ S < frameAux_97 0 := not_lt.2 (hsIImpl 0)
      simp [t, this]
    have hKStrictBound : ∀ a : k, algebraMap k V.K a ∈ L := by
      let φ : k →ₐ[ℚ] V.K := IsScalarTower.toAlgHom ℚ k V.K
      have hle : IntermediateField.adjoin ℚ {(θ : k)} ≤ L.comap φ :=
        IntermediateField.adjoin_simple_le_iff.2 hAlgebraMapLeT
      intro a
      exact hle (hθ ▸ IntermediateField.mem_top)
    change L = ⊤
    refine eq_top_iff.2 fun f _ ↦ ?_
    obtain ⟨a, b, hab, hb, hbf⟩ := hValEq k V (U 0) (genericPoint V.X) f
      (genericPoint_mem (hxW (pt 0))) (regAtGenericPoint f)
    have hmem : ∀ g : V.K, (∀ y ∈ (U 0).1, RegAt y g) → g ∈ L := fun g hg ↦
      fMemO_2 L hKStrictBound
        (by rintro _ ⟨j, rfl⟩; exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)
        ((hcoords 0 g).1 hg)
    have hfab : f = a / b := eq_div_of_mul_eq hb.1 (by rw [mul_comm]; exact hbf)
    rw [hfab]
    exact L.div_mem (hmem a fun y hy ↦ (hab y hy).1) (hmem b fun y hy ↦ (hab y hy).2)
end Arithmetic.IsComplete
end
end

/- P.M97309 -/
section
namespace Arithmetic.IsComplete.ArithCond_82
/-- 证明 N ≤ d * (E + 1) ^ n。 -/ theorem nLePow_13 {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {n d N E : ℕ}
    {τ : Fin n → K}
    [FiniteDimensional (IntermediateField.adjoin k (Set.range τ)) K]
    (β : Module.Basis (Fin d) (IntermediateField.adjoin k (Set.range τ)) K) {s : K} (hs : s ≠ 0) {f : Fin N → K}
    (hf : LinearIndependent k f) (Q : Fin N → Fin d → MvPolynomial (Fin n) k) (hQ : ∀ j a i, (Q j a).degreeOf i ≤ E)
    (htrAux : ∀ j a, (Algebra.trace (IntermediateField.adjoin k (Set.range τ)) K (s * f j * β a) : K) =
      MvPolynomial.aeval τ (Q j a)) : N ≤ d * (E + 1) ^ n := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range τ)) K := inferInstance
  let g : Fin N → (Fin d × (Fin n → Fin (E + 1)) → k) := fun j p =>
    (Q j p.1).coeff (Finsupp.equivFunOnFinite.symm fun i => (p.2 i : ℕ))
  have hg : LinearIndependent k g := by
    rw [Fintype.linearIndependent_iff] at hf ⊢
    intro c hc
    have aevalEqEvalEval : ∀ a, ∑ j, c j • Q j a = 0 := by
      intro a
      ext m
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, AddMonoidAlgebra.coeff_zero]
      by_cases hm : ∀ i, m i ≤ E
      · have h := congrFun hc (a, fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩)
        simpa [g, Finset.sum_apply, Finsupp.equivFunOnFinite_symm_coe] using h
      · push Not at hm
        obtain ⟨i, hi⟩ := hm
        refine Finset.sum_eq_zero fun j _ => ?_
        have h0 : (Q j a).coeff m = 0 := by
          by_contra h
          have := MvPolynomial.monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr h)
          have := hQ j a i
          omega
        rw [h0, mul_zero]
    have hTraceIntermediateField : ∀ a, Algebra.trace (IntermediateField.adjoin k (Set.range τ)) K
        (s * (∑ j, c j • f j) * β a) = 0 := by
      intro a
      have h1 := congrArg (MvPolynomial.aeval τ) (aevalEqEvalEval a)
      rw [map_sum, map_zero] at h1
      simp only [map_smul, ← htrAux] at h1
      apply Subtype.val_injective
      rw [Finset.mul_sum, Finset.sum_mul, map_sum]
      simp only [mul_smul_comm, smul_mul_assoc, LinearMap.map_smul_of_tower]
      push_cast
      simpa using h1
    have hy : s * (∑ j, c j • f j) = 0 := by
      apply (traceForm_nondegenerate (IntermediateField.adjoin k (Set.range τ)) K).1
      intro z
      have hzeroA : Algebra.traceForm (IntermediateField.adjoin k (Set.range τ)) K (s * (∑ j, c j • f j)) = 0 :=
        β.ext fun a => by simpa [Algebra.traceForm_apply] using hTraceIntermediateField a
      rw [hzeroA]
      rfl
    exact hf c ((mul_eq_zero.mp hy).resolve_left hs)
  have hcard := hg.fintype_card_le_finrank
  simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fun] using hcard
end Arithmetic.IsComplete.ArithCond_82
end

/- P.M83082 -/
section
namespace Arithmetic.IsComplete.IsTranscendenceBasisMvPoly
variable {k K ι : Type} [Field k] [Field K] [Algebra k K]
/-- 证明条件 ValSubringAlgebraMapCond_9 k b e f。 -/ theorem notLeNatDegree {b : ι → K} {e : ℕ} {p : Polynomial K} (hp : p.Monic) {f : K} (hf : p.eval f = 0)
    (hc : ∀ j, ValSubringAlgebraMapCond_9 k b e (p.coeff j)) : ValSubringAlgebraMapCond_9 k b e f := by
  intro O hO B hB hb
  by_contra hlt
  rw [not_le] at hlt
  have hd : p.natDegree ≠ 0 := by
    intro h
    rw [hp.natDegree_eq_zero] at h
    simp [h] at hf
  have h1 : 1 < O.valuation f := lt_of_le_of_lt (one_le_pow₀ hB) hlt
  have hpos : 0 < O.valuation f := zero_lt_one.trans h1
  have key : f ^ p.natDegree + ∑ j ∈ Finset.range p.natDegree, p.coeff j * f ^ j = 0 := by
    rw [← hf, Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul, add_comm]
  have hsum : O.valuation (∑ j ∈ Finset.range p.natDegree, p.coeff j * f ^ j) < O.valuation f ^ p.natDegree := by
    refine Valuation.map_sum_lt _ (pow_ne_zero _ hpos.ne') fun j hj => ?_
    rw [Valuation.map_mul, Valuation.map_pow]
    calc O.valuation (p.coeff j) * O.valuation f ^ j ≤ B ^ e * O.valuation f ^ j :=
          by gcongr; exact hc j O hO B hB hb
      _ < O.valuation f * O.valuation f ^ j := mul_lt_mul_of_pos_right hlt (pow_pos hpos _)
      _ = O.valuation f ^ (j + 1) := (pow_succ' _ _).symm
      _ ≤ O.valuation f ^ p.natDegree := pow_le_pow_right₀ h1.le (Finset.mem_range.mp hj)
  have hneg : f ^ p.natDegree = -∑ j ∈ Finset.range p.natDegree, p.coeff j * f ^ j :=
    eq_neg_of_add_eq_zero_left key
  have := congrArg O.valuation hneg
  rw [Valuation.map_neg, Valuation.map_pow] at this
  exact (lt_irrefl _) (this ▸ hsum)
end Arithmetic.IsComplete.IsTranscendenceBasisMvPoly
end

/- P.M70984 -/
section
noncomputable section
namespace Arithmetic.IsComplete
open NumberField Module
namespace ArithCond_307
/-- 按构造子分别给出 placeAux_10 的值。 -/ private def placeAux_10 {k : Type} [Field k] [NumberField k] : PlaceA k → ℕ
  | .inl _ => 1
  | .inr v => Ideal.absNorm v.maximalIdeal.asIdeal
/-- 证明 placeAux_10 v 为正。 -/ private lemma placePos {k : Type} [Field k] [NumberField k] (v : PlaceA k) : 0 < placeAux_10 v := by
  cases v with
  | inl _ => exact one_pos
  | inr v => exact one_pos.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
/-- 证明 max a a⁻¹ ≠ 1。 -/ private lemma maxNeOne {a : ℝ} (ha : a < 1) : max a a⁻¹ ≠ 1 := by
  rcases le_or_gt a 0 with h | h
  · exact ne_of_lt (max_lt (by linarith) (by linarith [inv_nonpos.mpr h]))
  · exact ne_of_gt (lt_max_of_lt_right ((one_lt_inv₀ h).mpr ha))
/-- 证明 w (n : F) ≤ 1。 -/ private lemma oneBound_13 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℕ) :
    w (n : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 F) F) n]
  exact FinitePlace.norm_le_one F _ _
/-- 以 1 作为左端的上界。 -/ private lemma placeLtOne {k : Type} [Field k] [NumberField k] (S : Finset (PlaceA k)) (v : FinitePlace k)
    (hvAux : (.inr v : PlaceA k) ∈ S) : PlaceA.norm (.inr v) ((∏ u ∈ S, placeAux_10 u : ℕ) : k) < 1 := by
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem placeAux_10 hvAux
  change v _ < 1
  rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 k) k), FinitePlace.norm_lt_one_iff_mem, hm,
    Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
/-- 排除 PlaceA.LiesOver (.inr w) (.inl v)。 -/ private lemma notPlaceInr {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (w : FinitePlace F) (v : InfinitePlace k) : ¬ PlaceA.LiesOver (.inr w) (.inl v) := by
  intro h
  have hvAux : PlaceA.norm (.inl v) ((2 : ℕ) : k)⁻¹ < 1 := by
    change v _ ^ v.mult < 1
    rw [map_inv₀, InfinitePlace.map_natCast]
    exact pow_lt_one₀ (by positivity) (by norm_num) InfinitePlace.mult_ne_zero
  have hw := (h _).mpr hvAux
  change w _ < 1 at hw
  rw [map_inv₀, map_natCast, map_inv₀] at hw
  have h2 : 0 < w ((2 : ℕ) : F) := FinitePlace.pos_iff.mpr (by norm_num)
  have := oneBound_13 w 2
  rw [inv_lt_one₀ h2] at hw
  linarith
end ArithCond_307
open ArithCond_307 in
/-- 证明条件 ArithCond_307。 -/ theorem placeProdPos : ArithCond_307 := by
  classical
  intro hL k _ _ S
  let R : ℕ+ := ⟨∏ v ∈ S, placeAux_10 v, Finset.prod_pos fun v _ => placePos v⟩
  refine ⟨2 * finrank ℚ k * Real.log ((R : ℕ) : ℝ), fun F _ _ _ T hT => ?_⟩
  obtain ⟨-, hbdAux, hfin, hsum, -⟩ := hL F
  have houseNonneg : ∀ w : PlaceA F, 0 ≤ Real.log (w.bound R) := fun w => Real.log_nonneg (hbdAux w R R).1
  have htermA : ∀ w ∈ T, w.logNorm ≤ Real.log (w.bound R) := by
    intro w hw
    cases w with
    | inl w => exact houseNonneg _
    | inr w =>
      refine (hbdAux _ R R).2.2.2 ?_
      obtain ⟨v, hvSImpl, hvAux⟩ := hT _ hw
      cases v with
      | inl v => exact absurd hvAux (notPlaceInr w v)
      | inr v =>
        have hlt := (hvAux _).mpr (placeLtOne S v hvSImpl)
        rw [map_natCast] at hlt
        exact maxNeOne hlt
  have hR : ((R : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr R.ne_zero
  have hsupp : (fun w : PlaceA F => Real.log (w.bound R)).support ⊆ ↑((hfin _ hR).1.toFinset ∪ T) := by
    intro w hw
    refine Finset.mem_coe.mpr (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr ?_))
    intro h1
    apply hw
    simp [PlaceA.bound, h1]
  calc ∑ w ∈ T, w.logNorm ≤ ∑ w ∈ T, Real.log (w.bound R) := Finset.sum_le_sum htermA
    _ ≤ ∑ w ∈ (hfin _ hR).1.toFinset ∪ T, Real.log (w.bound R) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun w _ _ => houseNonneg w
    _ = ∑ᶠ w : PlaceA F, Real.log (w.bound R) := (finsum_eq_sum_of_support_subset _ hsupp).symm
    _ = 2 * finrank ℚ k * Real.log ((R : ℕ) : ℝ) * finrank k F := by
        rw [hsum, ← Module.finrank_mul_finrank ℚ k F]
        push_cast
        ring
end Arithmetic.IsComplete
end
end

/- P.M15453 -/
section
namespace Arithmetic.IsComplete.IsTranscendenceBasisMvPoly
variable {k K ι : Type} [Field k] [Field K] [Algebra k K]
/-- 证明条件 ValSubringAlgebraMapCond_9 k b e' f。 -/ theorem powLePowRight {b : ι → K} {e e' : ℕ} {f : K} (h : e ≤ e') (hf : ValSubringAlgebraMapCond_9 k b e f) :
    ValSubringAlgebraMapCond_9 k b e' f := by
  intro O hO B hB hb
  exact (hf O hO B hB hb).trans (pow_le_pow_right₀ hB h)
/-- 证明条件 ValSubringAlgebraMapCond_9。 -/ theorem totalDegreeMvPoly_2 (b : ι → K) (Q : MvPolynomial ι k) :
    ValSubringAlgebraMapCond_9 k b Q.totalDegree (MvPolynomial.aeval b Q) := by
  intro O hO B hB hb
  conv_lhs => rw [Q.as_sum, map_sum]
  refine Valuation.map_sum_le _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, Valuation.map_mul, Finsupp.prod, map_prod]
  calc O.valuation (algebraMap k K (Q.coeff m)) * ∏ i ∈ m.support, O.valuation (b i ^ m i)
      ≤ 1 * ∏ i ∈ m.support, B ^ m i := by
        refine mul_le_mul' ((O.valuation_le_one_iff _).2 (hO _)) (Finset.prod_le_prod fun i _ => ?_)
        rw [Valuation.map_pow]
        exact pow_le_pow_left' (hb i) _
    _ = B ^ (m.sum fun _ e => e) := by rw [one_mul, Finset.prod_pow_eq_pow_sum]; rfl
    _ ≤ B ^ Q.totalDegree := pow_le_pow_right₀ hB (MvPolynomial.le_totalDegree hm)
/-- 选取满足所列约束的 e。 -/ theorem existsAdjoinRangeEqRangeAevalTotal {b : ι → K} {f : K} (hf : f ∈ Algebra.adjoin k (Set.range b)) :
    ∃ e, ValSubringAlgebraMapCond_9 k b e f := by
  rw [Algebra.adjoin_range_eq_range_aeval] at hf
  obtain ⟨Q, rfl⟩ := hf
  exact ⟨Q.totalDegree, totalDegreeMvPoly_2 b Q⟩
end Arithmetic.IsComplete.IsTranscendenceBasisMvPoly
end

/- P.M53362 -/
section
namespace Arithmetic.IsComplete
/-- 选取满足所列约束的 e。 -/ private theorem existsAlgebraMapAdjoin {k K ι : Type} [Field k] [Field K] [Algebra k K] {b : ι → K}
    {f : K} (hf : IsIntegral (Algebra.adjoin k (Set.range b)) f) : ∃ e, ValSubringAlgebraMapCond_9 k b e f := by
  classical
  obtain ⟨p, hpmAux, hp⟩ := hf
  have hc : ∀ j, ∃ e, ValSubringAlgebraMapCond_9 k b e ((p.map (algebraMap (Algebra.adjoin k (Set.range b)) K)).coeff j) :=
    fun j => by
      rw [Polynomial.coeff_map]
      exact IsTranscendenceBasisMvPoly.existsAdjoinRangeEqRangeAevalTotal (p.coeff j).2
  choose e he using hc
  refine ⟨(Finset.range (p.natDegree + 1)).sup e,
    IsTranscendenceBasisMvPoly.notLeNatDegree (hpmAux.map (algebraMap _ K)) ?_ fun j => ?_⟩
  · rw [Polynomial.eval_map]
    exact hp
  · by_cases hj : j ≤ p.natDegree
    · exact IsTranscendenceBasisMvPoly.powLePowRight
        (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le hj))) (he j)
    · rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hj), map_zero]
      intro O _ B _ _
      simp
/-- 证明条件 IsTranscendenceBasisMvPoly。 -/ theorem ofFiniteIsAlg : IsTranscendenceBasisMvPoly := by
  intro k K ι _ _ _ _ n τ b hτ
  classical
  have := Fintype.ofFinite ι
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range τ)) K := hτ.isAlgebraic
  obtain ⟨y, hy0, hy⟩ :=
    Algebra.IsAlgebraic.exists_integral_multiples (Algebra.adjoin k (Set.range τ)) (Finset.univ.image b)
  have hint : ∀ i, ∃ e, ValSubringAlgebraMapCond_9 k τ e ((y : K) * b i) := fun i => by
    have h := hy (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i))
    rw [Algebra.smul_def] at h
    exact existsAlgebraMapAdjoin h
  choose e he using hint
  have hmem : (y : K) ∈ (MvPolynomial.aeval (R := k) τ).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval k τ]
    exact y.2
  obtain ⟨q, hq⟩ := hmem
  replace hq : MvPolynomial.aeval τ q = (y : K) := hq
  refine ⟨q, Finset.univ.sup e, ?_, fun i => ?_⟩
  · rintro rfl
    apply hy0
    ext
    simp [← hq]
  · rw [hq]
    exact IsTranscendenceBasisMvPoly.powLePowRight (Finset.le_sup (Finset.mem_univ i)) (he i)
end Arithmetic.IsComplete
end

/- P.M43492 -/
section
namespace Arithmetic.IsComplete.ArithCond_82
/-- 证明条件 ValSubringAlgebraMapCond_9。 -/ theorem elimGtPow {k K ι : Type} [Field k] [Field K] [Algebra k K] [Finite ι] {n : ℕ}
    {τ : Fin n → K} {b : ι → K} {c e : ℕ} {q f x : K} (hq : ValSubringAlgebraMapCond_9 k τ c q)
    (hqb : ∀ i, ValSubringAlgebraMapCond_9 k τ c (q * b i)) (evalDerivative_2 : ValSubringAlgebraMapCond_9 k τ c (q * x))
    (hf : ValSubringAlgebraMapCond_9 k b e f) : ValSubringAlgebraMapCond_9 k τ (c * (e + 1)) (q ^ (e + 1) * f * x) := by
  intro O hk B hB hτ
  have hq' := hq O hk B hB hτ
  have hVal_7 := evalDerivative_2 O hk B hB hτ
  obtain ⟨B', hSubringEq_14, hVal_18, hVal_19⟩ : ∃ B', 1 ≤ B' ∧ (∀ i, O.valuation (b i) ≤ B') ∧
      O.valuation q * B' ≤ B ^ c := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, le_rfl, fun i => isEmptyElim i, by rw [mul_one]; exact hq'⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (b i)
      refine ⟨max 1 (O.valuation (b i₀)), le_max_left _ _, fun i => (hi₀ i).trans (le_max_right _ _), ?_⟩
      rcases le_total 1 (O.valuation (b i₀)) with h | h
      · rw [max_eq_right h, ← map_mul]
        exact hqb i₀ O hk B hB hτ
      · rw [max_eq_left h, mul_one]
        exact hq'
  have hf' : O.valuation f ≤ B' ^ e := hf O hk B' hSubringEq_14 hVal_18
  calc O.valuation (q ^ (e + 1) * f * x)
      = O.valuation q ^ e * O.valuation f * O.valuation (q * x) := by
        rw [map_mul, map_mul, map_pow, map_mul, pow_succ]; ac_rfl
    _ ≤ O.valuation q ^ e * B' ^ e * B ^ c := by gcongr
    _ = (O.valuation q * B') ^ e * B ^ c := by rw [mul_pow]
    _ ≤ (B ^ c) ^ e * B ^ c := by gcongr
    _ = B ^ (c * (e + 1)) := by rw [← pow_mul, ← pow_add, Nat.mul_succ]
end Arithmetic.IsComplete.ArithCond_82
end

/- P.M68935 -/
section
noncomputable section
namespace Arithmetic.IsComplete.ArithCond_34
open Arithmetic.IsComplete Arithmetic.IsComplete.Variety Arithmetic.V Module
variable {k : Type} [Field k] {V : Variety k}
variable (A : V.Divisor)
/-- 归纳得条件 WittVectorMvPolyCond。 -/ private theorem finrankGtForm {ι : Type} (t : Finset ι) (m : ι → ℕ) (g : ι → V.K)
    (hg : ∀ j ∈ t, A.WittVectorMvPolyCond (m j) (g j)) : A.WittVectorMvPolyCond (∑ j ∈ t, m j) (∏ j ∈ t, g j) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro x
    simpa using regAtAlgebraMap x (1 : k)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact powAddMulMulMulComm A (hg a (Finset.mem_insert_self a t))
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))
/-- 选取 m 等，使所列约束同时成立。 -/ theorem existsHsMulNeZero (m : Fin V.dim → ℕ) (s s' : Fin V.dim → V.K)
    (h : ∀ i, A.WittVectorMvPolyCond (m i) (s i) ∧ A.WittVectorMvPolyCond (m i) (s' i) ∧ s' i ≠ 0)
    (hind : AlgebraicIndependent k fun i => s i / s' i) {m₀ : ℕ} (hm₀ : 0 < m₀) {f₀ : V.K} (hf₀ : f₀ ≠ 0)
    (hs₀ : A.WittVectorMvPolyCond m₀ f₀) : ∃ m σ, A.AlgIndependentDimCond m σ := by
  classical
  have hs' : ∀ j, s' j ≠ 0 := fun j => (h j).2.2
  have hValGt : f₀ * ∏ j, s' j ≠ 0 := mul_ne_zero hf₀ (Finset.prod_ne_zero_iff.mpr fun j _ => hs' j)
  refine ⟨m₀ + ∑ j, m j, Fin.cases (f₀ * ∏ j, s' j) (fun i => s i / s' i * (f₀ * ∏ j, s' j)),
    ?_, ?_, ?_, ?_⟩
  · exact Nat.add_pos_left hm₀ _
  · simpa using hValGt
  · intro l
    refine Fin.cases ?_ (fun i => ?_) l
    · simpa using powAddMulMulMulComm A hs₀ (finrankGtForm A Finset.univ m s' fun j _ => (h j).2.1)
    · have hi := Finset.mem_univ i
      have heq : s i / s' i * (f₀ * ∏ j, s' j) = f₀ * (s i * ∏ j ∈ Finset.univ.erase i, s' j) := by
        rw [← Finset.mul_prod_erase _ s' hi]
        field_simp [hs' i]
      have hdegAux : m₀ + (m i + ∑ j ∈ Finset.univ.erase i, m j) = m₀ + ∑ j, m j := by
        rw [Finset.add_sum_erase _ m hi]
      simp only [Fin.cases_succ]
      rw [heq, ← hdegAux]
      exact powAddMulMulMulComm A hs₀ (powAddMulMulMulComm A (h i).1
        (finrankGtForm A _ m s' fun j _ => (h j).2.1))
  · convert hind using 2 with l
    simp only [Fin.cases_succ, Fin.cases_zero]
    exact mul_div_cancel_right₀ _ hValGt
end Arithmetic.IsComplete.ArithCond_34
end
end

/- P.M00280 -/
section
namespace Arithmetic.IsComplete
open Variety
/-- 证明条件 ArithCond_34。 -/ theorem isAlgIsAlgDef : ArithCond_34 := by
  intro hP hE hD hC k _ _ V A hA
  by_cases h : Algebra.IsAlgebraic (ArithCond_34.intermediateFieldAux_29 A) V.K
  · obtain ⟨m, s, s', hs, hind⟩ := ArithCond_34.algebraicIndependentGt_5 hE hD A h
    obtain ⟨m₀, hm₀, f₀, hf₀, hs₀⟩ := ArithCond_34.existsAndEventuallyFilter A hA
    exact ArithCond_34.existsHsMulNeZero A m s s' (fun i => (hs i).2) hind hm₀ hf₀ hs₀
  · rw [Algebra.isAlgebraic_def] at h
    simp only [not_forall] at h
    obtain ⟨y, hy⟩ := h
    exact absurd hA (ArithCond_34.notDimElim hP hE hD hC A hy)
end Arithmetic.IsComplete
end

/- P.M78418 -/
section
namespace Arithmetic.IsComplete.ArithCond_82
/-- 证明条件 FiniteDimensional。 -/ theorem finiteDimensionalIntermediateField_5 {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    {τ : Fin n → K} (hτ : IsTranscendenceBasis k τ) (hfg : (⊤ : IntermediateField k K).FG) :
    FiniteDimensional (IntermediateField.adjoin k (Set.range τ)) K := by
  classical
  obtain ⟨S, hS⟩ := hfg
  set L := IntermediateField.adjoin k (Set.range τ)
  have : Algebra.IsAlgebraic L K := hτ.isAlgebraic_field
  have htop : IntermediateField.adjoin L (S : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hle : IntermediateField.adjoin k (S : Set K) ≤
        (IntermediateField.adjoin L (S : Set K)).restrictScalars k :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin L (S : Set K))
    have hx : x ∈ IntermediateField.adjoin k (S : Set K) := by
      rw [hS]; exact IntermediateField.mem_top
    exact hle hx
  have : FiniteDimensional L (IntermediateField.adjoin L (S : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  rw [htop] at this
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
end Arithmetic.IsComplete.ArithCond_82
end

/- P.M91988 -/
section
namespace Arithmetic.IsComplete
open ArithCond_82 in
/-- 证明条件 ArithCond_82。 -/ theorem finiteDimensionalIntermediateField : ArithCond_82 := by
  intro hden htrAux k K ι _ _ _ _ _ n τ b hτ hfg
  have : FiniteDimensional (IntermediateField.adjoin k (Set.range τ)) K :=
    finiteDimensionalIntermediateField_5 hτ hfg
  set d := Module.finrank (IntermediateField.adjoin k (Set.range τ)) K
  let β := Module.finBasis (IntermediateField.adjoin k (Set.range τ)) K
  let b' : ι ⊕ Fin d ⊕ Unit → K := Sum.elim b (Sum.elim (fun a => (β a : K)) fun _ => 1)
  obtain ⟨q, c, hq0Aux, hRenameInl_2⟩ := hden k K (ι ⊕ Fin d ⊕ Unit) n τ b' hτ
  have hq : ValSubringAlgebraMapCond_9 k τ c (MvPolynomial.aeval τ q) := by
    simpa [b'] using hRenameInl_2 (Sum.inr (Sum.inr ()))
  have hqb : ∀ i, ValSubringAlgebraMapCond_9 k τ c (MvPolynomial.aeval τ q * b i) := fun i => by
    simpa [b'] using hRenameInl_2 (Sum.inl i)
  have hMvPowerSeriesEq_2 : ∀ a, ValSubringAlgebraMapCond_9 k τ c (MvPolynomial.aeval τ q * β a) := fun a => by
    simpa [b'] using hRenameInl_2 (Sum.inr (Sum.inl a))
  have hs0 : MvPolynomial.aeval τ q ≠ 0 := fun h => hq0Aux (hτ.1.eq_zero_of_aeval_eq_zero q h)
  refine ⟨d * (c + 1) ^ n, fun e N f hf hfb => ?_⟩
  have fMembership : ∀ j a, ValSubringAlgebraMapCond_9 k τ (c * (e + 1))
      (MvPolynomial.aeval τ q ^ (e + 1) * f j * β a) := fun j a =>
    elimGtPow hq hqb (hMvPowerSeriesEq_2 a) (hfb j)
  choose Q hDegreeEqWithBot hTraceEqFinrank using fun j a => htrAux k K n (c * (e + 1)) τ _ hτ.1 (fMembership j a)
  have hN := nLePow_13 β (pow_ne_zero (e + 1) hs0) hf Q hDegreeEqWithBot hTraceEqFinrank
  calc N ≤ d * (c * (e + 1) + 1) ^ n := hN
    _ ≤ d * ((c + 1) * (e + 1)) ^ n := by
        gcongr
        nlinarith
    _ = d * (c + 1) ^ n * (e + 1) ^ n := by rw [mul_pow, mul_assoc]
end Arithmetic.IsComplete
end

/- P.M58586 -/
section
noncomputable section
namespace Arithmetic.IsComplete
open AlgebraicGeometry CategoryTheory Arithmetic.V.SchemeSetting Variety
namespace AffineOpensOpensCond
variable {k : Type} [Field k] {V : Variety k}
/-- 证明函数在给定点的正则性。 -/ private theorem regAtPresheaf {U : V.X.Opens} [Nonempty U] {y : V.X} (hy : y ∈ U)
    (s : Γ(V.X, U)) :
    RegAt y (V.X.germToFunctionField U s) :=
  ⟨V.X.presheaf.germ U y hy s, Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hy s⟩
/-- 证明 y ∈ V.X.basicOpen s。 -/ private theorem yMemBasicOpen {U : V.X.Opens} [Nonempty U] {y : V.X} (hy : y ∈ U)
    (s : Γ(V.X, U)) (h : IsUnitAt y (V.X.germToFunctionField U s)) : y ∈ V.X.basicOpen s := by
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hy s] at h
  exact (V.X.mem_basicOpen s y hy).2 (algebraMapIffIsUnit.1 h)
/-- 化简左端为 V.X.germToFunctionField U s。 -/ private theorem germToFunctionFieldEq_2 {U U' : V.X.Opens} [Nonempty U] [Nonempty U'] (i : U' ≤ U)
    (s : Γ(V.X, U)) :
    V.X.germToFunctionField U' (V.X.presheaf.map (homOfLE i).op s) = V.X.germToFunctionField U s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ s
/-- 选取满足条件的自然数 e。 -/ private theorem regAtMembership {U : V.X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (s : Γ(V.X, U)) [Nonempty (V.X.basicOpen s)] (f : V.K)
    (hf : ∀ y ∈ V.X.basicOpen s, RegAt y f) :
    ∃ e : ℕ, ∀ y ∈ U, RegAt y (V.X.germToFunctionField U s ^ e * f) := by
  obtain ⟨t, rfl⟩ := (rangeIffRegAt (hU.basicOpen s) f).2 hf
  have := hU.isLocalization_basicOpen s
  obtain ⟨e, a, ha⟩ := IsLocalization.Away.surj s t
  have h := congrArg (V.X.germToFunctionField (V.X.basicOpen s)) ha
  simp only [map_mul, map_pow, RingHom.algebraMap_toAlgebra] at h
  rw [germToFunctionFieldEq_2, germToFunctionFieldEq_2] at h
  refine ⟨e, fun y hy => ?_⟩
  rw [mul_comm, h]
  exact regAtPresheaf hy a
end AffineOpensOpensCond
open AffineOpensOpensCond in
/-- 证明条件 AffineOpensOpensCond。 -/ theorem basicOpenExistsBasicOpenLe : AffineOpensOpensCond := by
  intro k _ V U W ⟨x₀, hx₀⟩ hW
  have hU := U.2
  have : Nonempty U.1 := ⟨⟨x₀, hx₀⟩⟩
  have hex : ∀ x : U.1, ∃ s : Γ(V.X, U.1), V.X.basicOpen s ≤ W x ∧ (x : V.X) ∈ V.X.basicOpen s :=
    fun x => hU.exists_basicOpen_le (V := W x) ⟨x, hW x⟩ x.2
  choose σ hLocGt_2 hOneLeAlgebraMap using hex
  have hspanA : Ideal.span (Set.range σ) = ⊤ := by
    rw [← hU.self_le_iSup_basicOpen_iff]
    intro y hy
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨σ ⟨y, hy⟩, ⟨y, hy⟩, rfl⟩, hOneLeAlgebraMap ⟨y, hy⟩⟩
  obtain ⟨n, c, s, hcs⟩ := Submodule.mem_span_set'.1
    (hspanA ▸ Submodule.mem_top : (1 : Γ(V.X, U.1)) ∈ Ideal.span (Set.range σ))
  choose p hp using fun a => (s a).2
  refine ⟨n, fun a => (p a : V.X), fun a => V.X.germToFunctionField U.1 (σ (p a)),
    fun a => V.X.germToFunctionField U.1 (c a),
    fun a y hy => ⟨regAtPresheaf hy _, regAtPresheaf hy _,
      fun hu => hLocGt_2 _ (yMemBasicOpen hy _ hu)⟩, ?_, fun a f hf => ?_⟩
  · have h := congrArg (V.X.germToFunctionField U.1) hcs
    simpa [map_sum, hp, smul_eq_mul] using h
  · have : Nonempty (V.X.basicOpen (σ (p a))) := ⟨⟨_, hOneLeAlgebraMap (p a)⟩⟩
    exact regAtMembership hU _ f fun y hy => hf y (V.X.basicOpen_le _ hy) (hLocGt_2 _ hy)
end Arithmetic.IsComplete
end
end

/- P.M69610 -/
section
namespace Arithmetic.IsComplete
open AlgebraicGeometry TopologicalSpace Arithmetic.V.SchemeSetting Variety
namespace ClosedsSupportEqCond
variable {k : Type} [Field k] {V : Variety k}
/-- 证明两组条件等价。 -/ private theorem topIffGenericPoint (Z : Closeds V.X) : Z ≠ ⊤ ↔ genericPoint V.X ∉ Z := by
  constructor
  · intro hZImpl hη
    refine hZImpl (eq_top_iff.2 fun x _ => ?_)
    exact ((genericPoint_spec V.X).specializes (Set.mem_univ x)).mem_closed Z.isClosed hη
  · rintro hη rfl
    exact hη trivial
/-- 选取 U 使 genericPoint V.X ∈ U。 -/ private theorem existsOpensGenericPoint (f : V.K) :
    ∃ U : V.X.Opens, genericPoint V.X ∈ U ∧ (f ≠ 0 → ∀ y ∈ U, IsUnitAt y f) := by
  obtain ⟨U₁, h₁, hU₁⟩ := genericPointMemRegAt (regAtGenericPoint (X := V.X) f)
  obtain ⟨U₂, h₂, hU₂⟩ := genericPointMemRegAt (regAtGenericPoint (X := V.X) f⁻¹)
  exact ⟨U₁ ⊓ U₂, ⟨h₁, h₂⟩, fun hf y hy => ⟨hf, hU₁ y hy.1, hU₂ y hy.2⟩⟩
/-- 选取 Z 使 Z ≠ ⊤。 -/ private theorem unitHeightEstimate (Φ : Set V.K) (hΦ : Φ.Finite) (h0 : 0 ∉ Φ) :
    ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x ∉ Z, ∀ f ∈ Φ, IsUnitAt x f := by
  choose U hHCEqBy hU using existsOpensGenericPoint (V := V)
  refine ⟨⟨⋃ f ∈ Φ, ((U f : Set V.X))ᶜ,
    hΦ.isClosed_biUnion fun f _ => (U f).isOpen.isClosed_compl⟩, ?_, ?_⟩
  · refine (topIffGenericPoint _).2 fun hη => ?_
    obtain ⟨f, _, hf⟩ := Set.mem_iUnion₂.mp hη
    exact hf (hHCEqBy f)
  · intro x hx f hf
    refine hU f (fun h => h0 (h ▸ hf)) x ?_
    by_contra hn
    exact hx (Set.mem_iUnion₂.mpr ⟨f, hf, hn⟩)
/-- 选取 Z 使 Z ≠ ⊤。 -/ private theorem supportEq_2 (D : V.Divisor) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ D.supportEq_2 ⊆ Z := by
  obtain ⟨U, hHCEqBy, hU⟩ := D.locally (genericPoint V.X)
  obtain ⟨U', hHUEqn, hU'⟩ := existsOpensGenericPoint (D.eqn (genericPoint V.X))
  refine ⟨⟨((U ⊓ U' : V.X.Opens) : Set V.X)ᶜ, (U ⊓ U').isOpen.isClosed_compl⟩, ?_, ?_⟩
  · exact (topIffGenericPoint _).2 fun hη => hη ⟨hHCEqBy, hHUEqn⟩
  · intro y hy hyU
    apply hy
    have h₁ := hU y hyU.1
    have h₂ := hU' (D.eqnNeZero _) y hyU.2
    have hy0 := D.eqnNeZero y
    have hValueNonneg_21 := D.eqnNeZero (genericPoint V.X)
    have heq : D.eqn y = D.eqn (genericPoint V.X) * (D.eqn (genericPoint V.X) / D.eqn y)⁻¹ := by
      field_simp
    rw [heq]
    exact h₂.mul h₁.fderivE
/-- 选取 Z' 使 Z' ≠ ⊤。 -/ private theorem mvPNeEval2 (ι : Type) [Finite ι] (Z : ι → Closeds V.X) (hZImpl : ∀ i, Z i ≠ ⊤) :
    ∃ Z' : Closeds V.X, Z' ≠ ⊤ ∧ ∀ i, Z i ≤ Z' := by
  refine ⟨⟨⋃ i, (Z i : Set V.X), isClosed_iUnion_of_finite fun i => (Z i).isClosed⟩, ?_, ?_⟩
  · refine (topIffGenericPoint _).2 fun hη => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hη
    exact (topIffGenericPoint _).1 (hZImpl i) hi
  · intro i x hx
    exact Set.mem_iUnion.mpr ⟨i, hx⟩
end ClosedsSupportEqCond
open ClosedsSupportEqCond in
/-- 证明条件 ClosedsSupportEqCond。 -/ theorem supportEq_8 : ClosedsSupportEqCond := fun _ _ _ =>
  ⟨unitHeightEstimate, supportEq_2, mvPNeEval2⟩
end Arithmetic.IsComplete
end

/- P.M00905 -/
section
namespace Arithmetic.IsComplete
/-- 证明条件 AlgIndependentMvPoly。 -/ theorem valuationSubringVal_2 : AlgIndependentMvPoly := by
  intro k K _ _ _ n e τ f hτ hf
  classical
  have hinAux : ∀ (O : ValuationSubring K) (x : K), x ∈ O → O.valuation x ≤ 1 := fun O x hx =>
    (O.valuation_le_one_iff x).2 hx
  have h0 : ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → (∀ i, τ i ∈ O) → f ∈ O := by
    intro O hk hO
    have := hf O hk 1 le_rfl fun i => hinAux O _ (hO i)
    rw [one_pow] at this
    exact (O.valuation_le_one_iff f).1 this
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Fin n) k,
      MvPolynomial.aeval τ P = (Algebra.trace (IntermediateField.adjoin k (Set.range τ)) K f : K) := by
    have := AlgIndependentMvPoly.traceMemAdjoin hτ rfl h0
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨P, hP⟩ := this
    exact ⟨P, hP⟩
  refine ⟨P, fun i => ?_, hP.symm⟩
  have hNeA : τ i ≠ 0 := hτ.ne_zero i
  have hmem : (τ i)⁻¹ ^ e ∈ IntermediateField.adjoin k (Set.range τ) :=
    pow_mem (inv_mem (IntermediateField.subset_adjoin k _ (Set.mem_range_self i))) e
  have h1 : ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) →
      (∀ j, Function.update τ i (τ i)⁻¹ j ∈ O) → f * (τ i)⁻¹ ^ e ∈ O := by
    intro O hk hO
    have hi : O.valuation (τ i)⁻¹ ≤ 1 := hinAux O _ (by simpa using hO i)
    rw [map_inv₀] at hi
    have hpos : O.valuation (τ i) ≠ 0 := by simpa using hNeA
    have hB : 1 ≤ O.valuation (τ i) := (inv_le_one₀ (zero_lt_iff.2 hpos)).1 hi
    have hb : ∀ j, O.valuation (τ j) ≤ O.valuation (τ i) := by
      intro j
      by_cases hj : j = i
      · rw [hj]
      · exact (hinAux O _ (by simpa [Function.update_of_ne hj] using hO j)).trans hB
    have hf' := hf O hk _ hB hb
    rw [← O.valuation_le_one_iff, map_mul, map_pow, map_inv₀, inv_pow]
    exact mul_inv_le_one_of_le₀ hf' zero_le
  have h2 := AlgIndependentMvPoly.traceMemAdjoin (AlgIndependentMvPoly.algebraicIndependentUpdate hτ i)
    (AlgIndependentMvPoly.intermediateFieldEq_18 τ i).symm h1
  let c : IntermediateField.adjoin k (Set.range τ) := ⟨(τ i)⁻¹ ^ e, hmem⟩
  have hsmulA : f * (τ i)⁻¹ ^ e = c • f := by
    rw [mul_comm]; rfl
  rw [hsmulA, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, ← hP, mul_comm] at h2
  exact AlgIndependentMvPoly.degreeOfLeE hτ i e P h2
end Arithmetic.IsComplete
end

/- P.M83589 -/
section
namespace Arithmetic.IsComplete
open Variety
/-- 证明条件 ArithCond_175。 -/ theorem adjoinInductionMem : ArithCond_175 := by
  intro hL k _ _ V ι t f hf
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact fun N => ⟨N, fun F _ _ _ P w hreg hb => ⟨hreg j, hb j⟩⟩
  | algebraMap c =>
    intro N
    obtain ⟨N', hN'⟩ := ArithCond_175.numberFieldLeBound k c
    exact ⟨N', fun F _ _ _ P w _ _ => ⟨regAtAlgebraMap _ c, P.schemeEq c ▸ hN' F w⟩⟩
  | add x y _ _ hx hy =>
    intro N
    obtain ⟨N₁, h₁⟩ := hx N
    obtain ⟨N₂, h₂⟩ := hy N
    refine ⟨2 * (N₁ * N₂), fun F _ _ _ P w hreg hb => ?_⟩
    obtain ⟨r₁, b₁⟩ := h₁ F P w hreg hb
    obtain ⟨r₂, b₂⟩ := h₂ F P w hreg hb
    obtain ⟨-, -, -, -, haddAux⟩ := (hL F).1 w (P.valueAux x) (P.valueAux y)
    obtain ⟨h2, hWithTopEq_3, -, -⟩ := (hL F).2.1 w 2 (N₁ * N₂)
    obtain ⟨hCoeffEq_21, hHNAux_11, -, -⟩ := (hL F).2.1 w N₁ N₂
    have hCoeffEq_54 := ((hL F).2.1 w N₂ 1).1
    refine ⟨(localRing P.pt).add_mem r₁ r₂, ?_⟩
    rw [P.valueEq_2 r₁ r₂, hWithTopEq_3, hHNAux_11]
    refine haddAux.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans h2))
    exact max_le (b₁.trans (le_mul_of_one_le_right (zero_le_one.trans hCoeffEq_21) hCoeffEq_54))
      (b₂.trans (le_mul_of_one_le_left (zero_le_one.trans hCoeffEq_54) hCoeffEq_21))
  | mul x y _ _ hx hy =>
    intro N
    obtain ⟨N₁, h₁⟩ := hx N
    obtain ⟨N₂, h₂⟩ := hy N
    refine ⟨N₁ * N₂, fun F _ _ _ P w hreg hb => ?_⟩
    obtain ⟨r₁, b₁⟩ := h₁ F P w hreg hb
    obtain ⟨r₂, b₂⟩ := h₂ F P w hreg hb
    obtain ⟨hmul, -, hnn, -, -⟩ := (hL F).1 w (P.valueAux x) (P.valueAux y)
    obtain ⟨-, hHNAux_11, -, -⟩ := (hL F).2.1 w N₁ N₂
    have hCoeffEq_21 := ((hL F).2.1 w N₁ 1).1
    refine ⟨(localRing P.pt).mul_mem r₁ r₂, ?_⟩
    rw [P.mulDistinct r₁ r₂, hmul, hHNAux_11]
    exact mul_le_mul b₁ b₂ ((hL F).1 w (P.valueAux y) 0).2.2.1 (zero_le_one.trans hCoeffEq_21)
end Arithmetic.IsComplete
end

/- P.M86148 -/
section
namespace Arithmetic.IsComplete
/-- 证明条件 ArithCond_147。 -/ theorem valueHN : ArithCond_147 := by
  intro hL k _ _ V D l hl F _ _ _ P hP
  obtain ⟨U, f, s, t, hxU, hf, -, hb⟩ := hl P.pt
  obtain ⟨N, hN⟩ := ArithCond_147.placeLeBound fun j => P.valueAux (t j)
  obtain ⟨N', hN'⟩ := hb N
  have hD : Variety.IsUnitAt P.pt (D.eqn P.pt) := not_not.1 hP
  have hu : Variety.IsUnitAt P.pt f := by
    simpa [div_mul_cancel₀ _ (D.eqnNeZero P.pt)] using (hf P.pt hxU).mul hD
  have hvAux : P.valueAux f ≠ 0 := P.valueIff.2 hu
  have hValueNonneg_61 : ((N' : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N'.ne_zero
  refine (((hL F).2.2.1 _ hvAux).1.union ((hL F).2.2.1 _ hValueNonneg_61).1).subset fun w hw => ?_
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  have hB : w.bound N' = 1 := by simp [PlaceA.bound, hc.2]
  have h := hN' F P w hxU hP fun j => hN w j
  rw [hB, Real.log_one, hc.1, Real.log_one, add_zero] at h
  exact hw (abs_nonpos_iff.1 h)
end Arithmetic.IsComplete
end

/- P.M08817 -/
section
namespace Arithmetic.IsComplete
/-- 证明条件 NumFieldPlaceCond。 -/ theorem normEqNormNonneg : NumFieldPlaceCond := by
  intro F _ _
  exact ⟨fun w x y => ⟨NumFieldPlaceCond.norm13 w x y, NumFieldPlaceCond.normEq_38 w x, NumFieldPlaceCond.normNonneg w x,
      NumFieldPlaceCond.normIff4 w x, NumFieldPlaceCond.normLeBound w x y⟩,
    fun w N N' => ⟨NumFieldPlaceCond.oneLeBound w N, NumFieldPlaceCond.boundEq_2 w N N', NumFieldPlaceCond.logNonneg_3 w,
      NumFieldPlaceCond.logBound_332 w N⟩,
    fun _ hx => ⟨NumFieldPlaceCond.placeDistinct_5 hx, NumFieldPlaceCond.placeEqZero_2 hx⟩, NumFieldPlaceCond.placeEqFinrank,
    fun _ _ _ hx => NumFieldPlaceCond.heightEqPlace hx⟩
end Arithmetic.IsComplete
end

/- P.M57074 -/
section
namespace Arithmetic.IsComplete
/-- 证明条件 LiftCond_24。 -/ theorem dimAux_8 : LiftCond_24 := by
  intro hK ofSymmApply finrankAux_22 k _ _ V τ hτ
  obtain ⟨b⟩ := ofSymmApply k V.K V.dim (hK k V)
  obtain ⟨hT, evalEqPoly, hderAux⟩ := LiftCond_24.isTranscendenceBasisEq b finrankAux_22 τ hτ
  exact ⟨fun f => LiftCond_24.existsArithEffectiveForm hT f, evalEqPoly, hderAux⟩
end Arithmetic.IsComplete
end

/- P.M11705 -/
section
noncomputable section
namespace Arithmetic.IsComplete.ArithCond_9
open NumberField Module TopologicalSpace Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.IsComplete Variety
/-- 分类得 (H.coeff s).natAbs ≤ 2 ^ e。 -/ private theorem coeffLeSupport {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : BddDegA e H)
    (s : σ →₀ ℕ) : (H.coeff s).natAbs ≤ 2 ^ e := by
  classical
  by_cases hs : s ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs)
      (fun _ _ => Nat.zero_le _) hs).trans hH.2
  · rw [MvPolynomial.mem_support_iff, not_not] at hs
    simp [hs]
/-- 证明左端属于 Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)。 -/ private theorem coeffMemIcc {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : BddDegA e H)
    (s : σ →₀ ℕ) : H.coeff s ∈ Set.Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
  have h : ((H.coeff s).natAbs : ℤ) ≤ 2 ^ e := by exact_mod_cast coeffLeSupport hH s
  rw [Int.natCast_natAbs] at h
  exact abs_le.mp h
/-- 证明 s i ≤ e。 -/ private theorem logBound_6 {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : BddDegA e H)
    {s : σ →₀ ℕ} (hs : s ∈ H.support) (i : σ) : s i ≤ e :=
  (MvPolynomial.monomial_le_degreeOf i hs).trans ((MvPolynomial.degreeOf_le_totalDegree H i).trans hH.1)
/-- 证明集合的有限性。 -/ private theorem mvPolyBddDegree_3 (σ : Type) [Finite σ] (e : ℕ) :
    {H : MvPolynomial σ ℤ | BddDegA e H}.Finite := by
  classical
  have hT : (Set.univ.pi fun _ : σ → Fin (e + 1) => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine Set.Finite.of_finite_image (f := fun H : MvPolynomial σ ℤ => fun v : σ → Fin (e + 1) =>
    H.coeff (Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ))) (hT.subset ?_) ?_
  · rintro _ ⟨H, hH, rfl⟩ v -
    exact coeffMemIcc hH _
  · intro H hH H' hHAux hMulEqUnits_3
    ext s
    by_cases hs : s ∈ H.support ∨ s ∈ H'.support
    · have key : ∀ i, s i < e + 1 := fun i =>
        Nat.lt_succ_of_le (hs.elim (fun h => logBound_6 hH h i) fun h => logBound_6 hHAux h i)
      have h := congrFun hMulEqUnits_3 fun i => ⟨s i, key i⟩
      simpa only [Fin.val_mk, Finsupp.equivFunOnFinite_symm_coe] using h
    · rw [not_or, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_not, not_not] at hs
      rw [hs.1, hs.2]
/-- 归纳得 RegAt P.pt (MvPolynomial.aeval τ H) 等条件。 -/ private theorem regAtEqMvPoly {k : Type} [Field k] {V : Variety k} {F : Type} [Field F] [Algebra k F]
    (P : V.PtA F) {σ : Type} (τ : σ → V.K) (hτ : ∀ j, RegAt P.pt (τ j)) (H : MvPolynomial σ ℤ) :
    RegAt P.pt (MvPolynomial.aeval τ H) ∧
      P.valueAux (MvPolynomial.aeval τ H) = MvPolynomial.aeval (P.valueAux ∘ τ) H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have h : MvPolynomial.aeval τ (MvPolynomial.C a) = algebraMap k V.K (a : k) := by
      rw [MvPolynomial.aeval_C, eq_intCast, map_intCast]
    refine ⟨h ▸ regAtAlgebraMap _ _, ?_⟩
    rw [h, P.schemeEq]
    simp
  | add p r hp hr =>
    rw [map_add, map_add, P.valueEq_2 hp.1 hr.1, hp.2, hr.2]
    exact ⟨(localRing P.pt).add_mem hp.1 hr.1, rfl⟩
  | mul_X p j hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, P.mulDistinct hp.1 (hτ j), hp.2]
    exact ⟨(localRing P.pt).mul_mem hp.1 (hτ j), rfl⟩
/-- 由 U 构造 closedsAux。 -/ private def closedsAux {X : Type} [TopologicalSpace X] (U : Opens X) : Closeds X :=
  ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩
/-- 证明 closedsAux U ≠ ⊤。 -/ private theorem closedsNeTop {X : Type} [TopologicalSpace X] {U : Opens X} {x : X} (hx : x ∈ U) :
    closedsAux U ≠ ⊤ := by
  intro h
  have : x ∈ (closedsAux U : Set X) := by rw [h, Closeds.coe_top]; trivial
  exact this hx
/-- 选取 Z 使 Z ≠ ⊤。 -/ theorem exClosedsMvP (hU : ClosedsSupportEqCond) {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ}
    (𝒜 : V.Atlas q s) (h𝒜 : ∀ i, ∃ x, x ∈ (𝒜.U i).1) (E : Finset ℕ) (Φ : Finset V.K) (hΦ : 0 ∉ Φ) {ι : Type}
    [Finite ι] (D : ι → V.Divisor) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.PtA F), P.pt ∉ Z →
        (∀ i, P.pt ∈ (𝒜.U i).1) ∧ (∀ f ∈ Φ, IsUnitAt P.pt f) ∧ (∀ a, P.pt ∉ (D a).supportEq_2) ∧
          ∀ e ∈ E, ¬ Exceptional e (P.valueAux ∘ 𝒜.τ) := by
  obtain ⟨hunits, hsupp, hunion⟩ := hU k V
  set S : Set (MvPolynomial (Fin V.dim) ℤ) := {H | H ≠ 0 ∧ ∃ e ∈ E, BddDegA e H}
  have hSfinImpl : S.Finite := by
    refine (Set.Finite.biUnion E.finite_toSet fun e _ => mvPolyBddDegree_3 (Fin V.dim) e).subset ?_
    rintro H ⟨-, e, he, hH⟩
    exact Set.mem_biUnion he hH
  have hNeA : ∀ H ∈ S, MvPolynomial.aeval 𝒜.τ H ≠ 0 := by
    rintro H ⟨hH, -⟩ h
    have h' : MvPolynomial.aeval 𝒜.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
      rw [MvPolynomial.aeval_map_algebraMap, h]
    have h0 := (algebraicIndependent_iff.1 𝒜.independent) _ h'
    exact hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h0.trans (map_zero _).symm))
  set Ψ : Set V.K := (Φ : Set V.K) ∪ (fun H => MvPolynomial.aeval 𝒜.τ H) '' S
  have hFiniteToSetEq : Ψ.Finite := Φ.finite_toSet.union (hSfinImpl.image _)
  have hXEq_4 : (0 : V.K) ∉ Ψ := by
    rintro (h | ⟨H, hH, h⟩)
    · exact hΦ h
    · exact hNeA H hH h
  obtain ⟨Z₀, dependsOnAux_13, hHunits⟩ := hunits Ψ hFiniteToSetEq hXEq_4
  choose ZsImpl hZs hsuppAux_2 using fun a => hsupp (D a)
  let closedsElim : Unit ⊕ Fin (q + 1) ⊕ ι → Closeds V.X
    | .inl _ => Z₀
    | .inr (.inl i) => closedsAux (𝒜.U i).1
    | .inr (.inr a) => ZsImpl a
  have hallAux : ∀ j, closedsElim j ≠ ⊤ := by
    rintro (_ | i | a)
    · exact dependsOnAux_13
    · obtain ⟨x, hx⟩ := h𝒜 i
      exact closedsNeTop hx
    · exact hZs a
  obtain ⟨Z, hZImpl, hZLePow⟩ := hunion _ closedsElim hallAux
  refine ⟨Z, hZImpl, fun F _ _ _ P hP => ?_⟩
  have hoff : ∀ j, P.pt ∉ (closedsElim j : Set V.X) := fun j h => hP (hZLePow j h)
  have hU' : ∀ i, P.pt ∈ (𝒜.U i).1 := fun i => by
    by_contra h
    exact hoff (.inr (.inl i)) h
  have hMatrixEq_35 : ∀ f ∈ Ψ, IsUnitAt P.pt f := hHunits P.pt (hoff (.inl ()))
  refine ⟨hU', fun f hf => hMatrixEq_35 f (Or.inl hf), fun a h => hoff (.inr (.inr a)) (hsuppAux_2 a h), ?_⟩
  rintro e he ⟨H, hH0, boundedDegree_138, hzeroA⟩
  have hτ : ∀ l, RegAt P.pt (𝒜.τ l) := fun l =>
    ((𝒜.coordinates 0) _).2 (Algebra.subset_adjoin (R := k) (Set.mem_range_self (𝒜.base l))) P.pt (hU' 0)
  have hvalAux := (regAtEqMvPoly P 𝒜.τ hτ H).2
  have hunit := hMatrixEq_35 _ (Or.inr ⟨H, ⟨hH0, e, he, boundedDegree_138⟩, rfl⟩)
  exact (P.valueIff.2 hunit) (hvalAux.trans hzeroA)
end Arithmetic.IsComplete.ArithCond_9
end
end

/- P.M60101 -/
section
noncomputable section
namespace Arithmetic.IsComplete.ArithCond_9
open NumberField Module TopologicalSpace Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.IsComplete Variety
/-- 证明所列各项维数条件。 -/ private lemma placeEqFinrank_2 (hL : NumFieldPlaceCond) {F : Type} [Field F] [NumberField F] (N : ℕ+) :
    (∀ w : PlaceA F, 0 ≤ Real.log (w.bound N)) ∧ (Function.support fun w : PlaceA F => Real.log (w.bound N)).Finite ∧
      ∑ᶠ w : PlaceA F, Real.log (w.bound N) = 2 * finrank ℚ F * Real.log (N : ℕ) := by
  obtain ⟨-, h2, h3, h4, -⟩ := hL F
  refine ⟨fun w => Real.log_nonneg (h2 w N N).1, ?_, h4 N⟩
  have hN : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  refine (h3 _ hN).1.subset fun w hw => ?_
  simp only [Function.mem_support, Set.mem_ofPred_eq] at hw ⊢
  intro h1
  apply hw
  simp [PlaceA.bound, h1]
/-- 估计 ∑ w ∈ T, Real.log (w.bound N) 的上界。 -/ theorem logLeFinrank_9 (hL : NumFieldPlaceCond) {F : Type} [Field F] [NumberField F] (N : ℕ+) (T : Finset (PlaceA F)) :
    ∑ w ∈ T, Real.log (w.bound N) ≤ 2 * finrank ℚ F * Real.log (N : ℕ) := by
  classical
  obtain ⟨h0, hfin, hsum⟩ := placeEqFinrank_2 hL (F := F) N
  rw [← hsum, finsum_eq_sum_of_support_subset _ (s := T ∪ hfin.toFinset) (fun w hw => by
    rw [Finset.mem_coe, Finset.mem_union]; exact Or.inr (hfin.mem_toFinset.mpr hw))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun w _ _ => h0 w
/-- 证明 l.support.Finite 等条件。 -/ theorem supportLeFinrank (hL : NumFieldPlaceCond) {F : Type} [Field F] [NumberField F] (N : ℕ+) (l f : PlaceA F → ℝ)
    (hf : f.support.Finite) (h : ∀ w, |l w - f w| ≤ Real.log (w.bound N)) :
    l.support.Finite ∧ |∑ᶠ w, l w - ∑ᶠ w, f w| ≤ 2 * finrank ℚ F * Real.log (N : ℕ) := by
  classical
  obtain ⟨-, hfin, hsum⟩ := placeEqFinrank_2 hL (F := F) N
  have hS := hf.union hfin
  have hl : l.support ⊆ f.support ∪ Function.support fun w : PlaceA F => Real.log (w.bound N) := by
    intro w hw
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    have hw' := h w
    rw [hc.1, hc.2, sub_zero] at hw'
    exact hw (abs_nonpos_iff.mp hw')
  refine ⟨hS.subset hl, ?_⟩
  rw [← hsum, finsum_eq_sum_of_support_subset l (s := hS.toFinset) (by rw [Set.Finite.coe_toFinset]; exact hl),
    finsum_eq_sum_of_support_subset f (s := hS.toFinset) (by rw [Set.Finite.coe_toFinset]; exact Set.subset_union_left),
    finsum_eq_sum_of_support_subset _ (s := hS.toFinset) (by rw [Set.Finite.coe_toFinset]; exact Set.subset_union_right),
    ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => h w)
end Arithmetic.IsComplete.ArithCond_9
end
end

/- P.M40318 -/
section
noncomputable section
namespace Arithmetic.IsComplete.ArithCond_9
open NumberField Module TopologicalSpace Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.IsComplete Variety
/-- 估计有限支撑和的上界。 -/ theorem sumLeSubmodSubfield (hL : NumFieldPlaceCond) {F : Type} [Field F] [NumberField F] (N N'' : ℕ+) (hXEq_3 submoduleSubfield_3 submodZMod_8 specA logDiscr mvPLam : PlaceA F → ℝ)
    (T : Finset (PlaceA F)) (m g : ℕ) (ε E₀ : ℝ) (hm : 0 < m) (hε : 1 / ((g : ℝ) + 1) ≤ ε)
    (hfK : submodZMod_8.support.Finite) (hfA : specA.support.Finite) (hK : ∀ w, |hXEq_3 w - submodZMod_8 w| ≤ Real.log (w.bound N))
    (hA : ∀ w, |submoduleSubfield_3 w - specA w| ≤ Real.log (w.bound N)) (hD : ∀ w ∈ T, logDiscr w ≤ mvPLam w + Real.log (w.bound N))
    (hB : (∑ᶠ w, submodZMod_8 w) + ∑ w ∈ T, (mvPLam w - w.logNorm) ≤ 1 / ((g : ℝ) + 1) * ∑ᶠ w, specA w + E₀)
    (finrankLog_3 : -(2 * finrank ℚ F * Real.log (N'' : ℕ)) ≤ m * ∑ᶠ w, specA w) :
    (∑ᶠ w, hXEq_3 w) + ∑ w ∈ T, (logDiscr w - w.logNorm) ≤
      E₀ + ε * ∑ᶠ w, submoduleSubfield_3 w + 2 * finrank ℚ F * ((2 + ε) * Real.log (N : ℕ) + ε * Real.log (N'' : ℕ)) := by
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  set L : ℝ := Real.log (N : ℕ) with hLdef
  set L'' : ℝ := Real.log (N'' : ℕ) with lLog
  set S : ℝ := ∑ᶠ w, specA w with hS
  have hL0Aux : 0 ≤ L := Real.log_natCast_nonneg _
  have hLEqLogNatCastNonneg : 0 ≤ L'' := Real.log_natCast_nonneg _
  have hd0Aux : 0 ≤ d := Nat.cast_nonneg _
  have hg : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have hKs := (supportLeFinrank hL N hXEq_3 submodZMod_8 hfK hK).2
  have hAs := (supportLeFinrank hL N submoduleSubfield_3 specA hfA hA).2
  rw [abs_le] at hKs hAs
  have hT : ∑ w ∈ T, (logDiscr w - w.logNorm) ≤ ∑ w ∈ T, (mvPLam w - w.logNorm) + 2 * d * L := by
    have h1 : ∑ w ∈ T, (logDiscr w - w.logNorm) ≤ ∑ w ∈ T, ((mvPLam w - w.logNorm) + Real.log (w.bound N)) :=
      Finset.sum_le_sum fun w hw => by linarith [hD w hw]
    rw [Finset.sum_add_distrib] at h1
    linarith [logLeFinrank_9 hL N T]
  have hAddEq_10 : 1 / ((g : ℝ) + 1) * S ≤ ε * S + 2 * ε * d * L'' := by
    rcases le_or_gt 0 S with h0 | h0
    · have : 0 ≤ 2 * ε * d * L'' := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hε h0]
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hmSImpl : (m : ℝ) * S ≤ S := by nlinarith
      have hneg : 1 / ((g : ℝ) + 1) * S < 0 := mul_neg_of_pos_of_neg (by positivity) h0
      have : -(2 * d * L'') ≤ S := le_trans finrankLog_3 hmSImpl
      nlinarith [mul_le_mul_of_nonneg_left this hε0.le]
  have hMulLeOne_6 : ε * S ≤ ε * ∑ᶠ w, submoduleSubfield_3 w + 2 * ε * d * L := by
    nlinarith [mul_le_mul_of_nonneg_left (show S ≤ ∑ᶠ w, submoduleSubfield_3 w + 2 * d * L by linarith) hε0.le]
  nlinarith
end Arithmetic.IsComplete.ArithCond_9
end
end

/- P.M77788 -/
section
noncomputable section
namespace Arithmetic.IsComplete.ArithCond_9
open NumberField Module TopologicalSpace Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.IsComplete Variety
/-- 证明 w.bound (M i) ≤ w.bound (∏ j, M j)。 -/ private theorem boundBound_3 (hL : NumFieldPlaceCond) {F : Type} [Field F] [NumberField F] (w : PlaceA F) {ι : Type}
    [Fintype ι] [DecidableEq ι] (M : ι → ℕ+) (i : ι) : w.bound (M i) ≤ w.bound (∏ j, M j) := by
  have hB := (hL F).2.1 w
  rw [← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ i), (hB _ _).2.1]
  have h1 := (hB (M i) 1).1
  have h2 := (hB (∏ j ∈ Finset.univ.erase i, M j) 1).1
  nlinarith
/-- 选取满足所列约束的 N'。 -/ theorem normLeBound_2 (hL : NumFieldPlaceCond) (hW : NumFieldAffineOpensCond) {k : Type} [Field k] [NumberField k] {V : Variety k}
    {q s : ℕ} (𝒜 : V.Atlas q s) (D : V.Divisor) (l : V.LocalHeight) (f : Fin (q + 1) → V.K)
    (hl : D.IsWeilFunction l) (hf : ∀ i, D.EqnCond_3 (𝒜.U i) (f i)) (N : ℕ+) :
    ∃ N' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.PtA F) (w : PlaceA F) (i : Fin (q + 1)),
      P.pt ∈ (𝒜.U i).1 → P.pt ∉ D.supportEq_2 → (∀ j, w.norm (P.valueAux (𝒜.t i j)) ≤ w.bound N) →
        |l F P w + Real.log (w.norm (P.valueAux (f i)))| ≤ Real.log (w.bound N') := by
  classical
  choose M hM using fun i => hW k V D l (𝒜.U i) (f i) s (𝒜.t i) hl (hf i) (𝒜.coordinates i) N
  refine ⟨∏ i, M i, fun F _ _ _ P w i hU hD hb => ?_⟩
  refine (hM i F P w hU hD hb).trans (Real.log_le_log ?_ (boundBound_3 hL w M i))
  exact lt_of_lt_of_le one_pos ((hL F).2.1 w (M i) 1).1
end Arithmetic.IsComplete.ArithCond_9
end
end

end
