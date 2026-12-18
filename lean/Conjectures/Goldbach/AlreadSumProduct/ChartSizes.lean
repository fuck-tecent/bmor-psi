import Conjectures.Goldbach.AlreadSumProduct.EtaleCharts3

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

/-! 估计局部坐标变换的分子和分母。 -/

/- P.M49012 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.MatFld
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.One
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
namespace ArithVariantsCond
/-- 给出 derivationAux_2 c x P 的等价表达式。 -/ theorem derivationEqAeval {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationAux_2 c x P = aeval (Sum.elim c x) P := by
  rw [derivationAux_2, coe_eval₂Hom, aeval_def, algebraMap_int_eq]
/-- 给出 aeval x (subst c q) 的等价表达式。 -/ theorem aevalEq_15 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp
/-- 给出 pderiv l (subst c q) 的等价表达式。 -/ theorem pderivEqAeval_2 {γ ι : Type} (c : γ → ℚ) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]
/-- 给出 aeval x (pderiv l (subst c q)) 的等价表达式。 -/ theorem aevalEq_44 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (subst c q)) = aeval (Sum.elim c x) (pderiv (Sum.inr l) q) := by
  rw [pderivEqAeval_2, aevalEq_15]
/-- 证明分子分母的多项式规模界。 -/ theorem quotOfSize (hB : MvPolyBddDegreeCond) {g g' : ℕ} (h : g ≤ g') {τ : Type} {w : τ → ℚ} {y : ℚ}
    (hy : QuotOfSize g w y) : QuotOfSize g' w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨a, b, (hB τ τ g g' a a).1 h ha, (hB τ τ g g' b b).1 h hb, h0, hab⟩
/-- 证明 (0 : MvPolynomial τ ℤ) 满足规模界 g。 -/ theorem boundedDegreeMvPoly_3 (hB : MvPolyBddDegreeCond) {τ : Type} (g : ℕ) : BddDegA g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1
/-- 证明 (pderiv i P) 满足规模界 (2 * g)。 -/ theorem boundedDegreeMvPoly_5 (hB : MvPolyBddDegreeCond) {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ} (h : BddDegA g P) (i : τ) :
    BddDegA (2 * g) (pderiv i P) :=
  (hB τ τ g g P P).2.2.2.2.2.2.2.2.1 h i
/-- 证明 (rename f P) 满足规模界 g。 -/ theorem boundedDegreeRename (hB : MvPolyBddDegreeCond) {τ τ' : Type} {g : ℕ} {P : MvPolynomial τ ℤ} (h : BddDegA g P)
    (f : τ → τ') : BddDegA g (rename f P) :=
  (hB τ τ' g g P P).2.2.2.2.2.2.2.2.2.1 h f
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeMvPoly_17 (hB : MvPolyBddDegreeCond) {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    BddDegA g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  · exact boundedDegreeMvPoly_3 hB g
variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : IsAlgClosedCharZeroCond_2 σ r)
/-- 用矩阵定义 matrixMvPoly_16。 -/ def matrixMvPoly_16 : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim (fun j => if l = .inl j then 1 else 0) (fun i => pderiv (.inr l) (𝓛.ρ i)) a
/-- 用多元多项式定义 mvPolyAux_341。 -/ def mvPolyAux_341 (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0
/-- 用矩阵定义 matrixMvPoly_15。 -/ def matrixMvPoly_15 : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim
    (fun j => if j ∈ Finset.univ.map 𝓛.e then (if l = .inl j then 1 else 0) else
      Sum.elim (fun l' => rename (Sum.map id Sum.inl) (pderiv (.inr l') (𝓛.R j))) 0 l)
    (fun i => pderiv (.inr l) (𝓛.ρ i)) a
/-- 用多元多项式定义 mvPolyAux_366。 -/ def mvPolyAux_366 (k : Fin 𝓛.s) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if j = 𝓛.e k then 1 else 0) 0
/-- 证明 u = 0。 -/ theorem uEqZero_2 {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
    (isInt181 : 𝓛.RelativeAt x V A) (u : σ ⊕ Fin r → ℚ) (hσ : ∀ j, u (.inl j) = 0)
    (htan : ∀ i, ∑ l, aeval (Sum.elim 𝓛.c x) (pderiv (.inr l) (𝓛.ρ i)) * u l = 0) : u = 0 := by
  set J : Matrix (Fin r) (Fin r) ℚ :=
    Matrix.of fun i m => aeval (Sum.elim 𝓛.c x) (pderiv (.inr (.inr m)) (𝓛.ρ i)) with hJA
  have hdetAux : J.det ≠ 0 := by
    have h := isInt181.hAevalNeZero
    rw [matrixDependent, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [hJA, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.coe_toRingHom]
    rw [aevalEq_44]
  have hvAux : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := htan i
    rw [Fintype.sum_sum_type] at h
    simpa [hσ, hJA, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdetAux hvAux
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m
variable {𝓛} {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
omit [Fintype σ] in
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegree_41 (hB : MvPolyBddDegreeCond) {g : ℕ} (hS : 𝓛.CardAbs g) (a l : σ ⊕ Fin r) :
    BddDegA (2 * g) (matrixMvPoly_16 𝓛 a l) := by
  rcases a with j | i
  · simp only [matrixMvPoly_16, Matrix.of_apply, Sum.elim_inl]
    exact boundedDegreeMvPoly_17 hB _ _
  · exact boundedDegreeMvPoly_5 hB (hS.2.2 i) (.inr l)
omit [Fintype σ] in
/-- 证明 (mvPolyAux_341 𝓛 i a) 满足规模界 (2 * g)。 -/ theorem boundedDegreeMvPoly_27 (hB : MvPolyBddDegreeCond) (g : ℕ) (i : σ) (a : σ ⊕ Fin r) : BddDegA (2 * g) (mvPolyAux_341 𝓛 i a) := by
  rcases a with j | i'
  · exact boundedDegreeMvPoly_17 hB _ _
  · exact boundedDegreeMvPoly_3 hB _
omit [Fintype σ] in
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegree_37 (hB : MvPolyBddDegreeCond) {g : ℕ} (hS : 𝓛.CardAbs g) (a l : σ ⊕ Fin r) :
    BddDegA (2 * g) (matrixMvPoly_15 𝓛 a l) := by
  rcases a with j | i
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · simp only [matrixMvPoly_15, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      exact boundedDegreeMvPoly_17 hB _ _
    · simp only [matrixMvPoly_15, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      rcases l with l' | m
      · exact boundedDegreeRename hB (boundedDegreeMvPoly_5 hB (hS.2.1 j) (.inr l')) _
      · exact boundedDegreeMvPoly_3 hB _
  · exact boundedDegreeMvPoly_5 hB (hS.2.2 i) (.inr l)
omit [Fintype σ] in
/-- 证明 (mvPolyAux_366 𝓛 k a) 满足规模界 (2 * g)。 -/ theorem boundedDegreeMvPoly_30 (hB : MvPolyBddDegreeCond) (g : ℕ) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    BddDegA (2 * g) (mvPolyAux_366 𝓛 k a) := by
  rcases a with j | i'
  · exact boundedDegreeMvPoly_17 hB _ _
  · exact boundedDegreeMvPoly_3 hB _
/-- 将左端的有限和写成右端的代入值。 -/ theorem aevalEq_133 (isInt181 : 𝓛.RelativeAt x V A) (i : σ) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim 𝓛.c x) (matrixMvPoly_16 𝓛 a l) * V i l = aeval (Sum.elim 𝓛.c x) (mvPolyAux_341 𝓛 i a) := by
  rcases a with j | i'
  · simp [matrixMvPoly_16, mvPolyAux_341, apply_ite, isInt181.dual i j]
  · simpa [matrixMvPoly_16, mvPolyAux_341, derivationEqAeval] using isInt181.tangent i i'
/-- 证明 u = 0。 -/ theorem uEqZero_4 (isInt181 : 𝓛.RelativeAt x V A) (u : σ ⊕ Fin r → ℚ)
    (hu : ∀ a, ∑ l, aeval (Sum.elim 𝓛.c x) (matrixMvPoly_16 𝓛 a l) * u l = 0) : u = 0 := by
  refine uEqZero_2 𝓛 isInt181 u (fun j => ?_) (fun i => ?_)
  · simpa [matrixMvPoly_16, apply_ite] using hu (.inl j)
  · simpa only [matrixMvPoly_16, Matrix.of_apply, Sum.elim_inr] using hu (.inr i)
/-- 将左端的有限和写成右端的代入值。 -/ theorem aevalEq_126 (isInt181 : 𝓛.RelativeAt x V A) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim 𝓛.c x) (matrixMvPoly_15 𝓛 a l) * A k l = aeval (Sum.elim 𝓛.c x) (mvPolyAux_366 𝓛 k a) := by
  rcases a with j | i'
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
      simp [matrixMvPoly_15, mvPolyAux_366, apply_ite, isInt181.existsSubmodSpan k i, 𝓛.e.injective.eq_iff, eq_comm]
    · have hNeA : j ≠ 𝓛.e k := fun h => hj (h ▸ Finset.mem_map_of_mem _ (Finset.mem_univ k))
      have h := (isInt181.cAux k).2 j hj
      simp only [derivationEqAeval] at h
      simp only [matrixMvPoly_15, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      simp [mvPolyAux_366, hNeA, Fintype.sum_sum_type, aeval_rename, Sum.elim_comp_map, h]
  · simpa [matrixMvPoly_15, mvPolyAux_366, derivationEqAeval] using (isInt181.cAux k).1 i'
/-- 证明 u = 0。 -/ theorem uEqZero_5 (isInt181 : 𝓛.RelativeAt x V A) (u : σ ⊕ Fin r → ℚ)
    (hu : ∀ a, ∑ l, aeval (Sum.elim 𝓛.c x) (matrixMvPoly_15 𝓛 a l) * u l = 0) : u = 0 := by
  have hσ : u ∘ Sum.inl = 0 := by
    refine isInt181.etale.2 _ (fun l hl => ?_) (fun i hi => ?_)
    · have h := hu (.inl l)
      simp only [matrixMvPoly_15, Matrix.of_apply, Sum.elim_inl, hl, ↓reduceIte] at h
      simpa [apply_ite] using h
    · have h := hu (.inl i)
      simp only [matrixMvPoly_15, Matrix.of_apply, Sum.elim_inl, hi, ↓reduceIte, Fintype.sum_sum_type, Sum.elim_inr,
        Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero, aeval_rename, Sum.elim_comp_map] at h
      simp only [aevalEq_44, Function.comp_apply]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm]
      rfl
  exact uEqZero_2 𝓛 isInt181 u (fun j => congrFun hσ j)
    (fun i => by simpa only [matrixMvPoly_15, Matrix.of_apply, Sum.elim_inr] using hu (.inr i))
end ArithVariantsCond
open ArithVariantsCond in
/-- 证明条件 ArithVariantsCond。 -/ theorem hsizeCard : ArithVariantsCond := by
  intro hB hC σ _ _ r g 𝓛 x V A hS isInt181 l
  have hsize : (card (σ ⊕ Fin r) + 1) * (2 * g + card (σ ⊕ Fin r) + 1) ≤ arithmeticVariants_2 (card σ + r) g := by
    rw [Fintype.card_sum, Fintype.card_fin, arithmeticVariants_2]
    exact Nat.mul_le_mul le_rfl (by omega)
  refine ⟨fun i => ?_, fun k => ?_⟩
  · exact quotOfSize hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ ℚ (Sum.elim 𝓛.c x) (matrixMvPoly_16 𝓛) (mvPolyAux_341 𝓛 i)
      (V i) (boundedDegree_41 hB hS) (boundedDegreeMvPoly_27 hB g i) (uEqZero_4 isInt181) (aevalEq_133 isInt181 i) l)
  · exact quotOfSize hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ ℚ (Sum.elim 𝓛.c x) (matrixMvPoly_15 𝓛) (mvPolyAux_366 𝓛 k)
      (A k) (boundedDegree_37 hB hS) (boundedDegreeMvPoly_30 hB g k) (uEqZero_5 isInt181) (aevalEq_126 isInt181 k) l)
end Arithmetic.Variants.TowerComparisons.MatFld
end
end

/- P.M49336 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.MatFld
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.One
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
open ArithVariantsCond (derivationEqAeval aevalEq_44 quotOfSize boundedDegreeMvPoly_3 boundedDegreeMvPoly_5 boundedDegreeRename)
namespace MatrixCondCond_3
/-- 证明 (1 : MvPolynomial τ ℤ) 满足规模界 g。 -/ theorem boundedDegreeMvPoly_2 (hB : MvPolyBddDegreeCond) {τ : Type} (g : ℕ) : BddDegA g (1 : MvPolynomial τ ℤ) := by
  simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeMvPoly (hB : MvPolyBddDegreeCond) {τ : Type} (i : τ) : BddDegA 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ Empty 1 1 0 0).2.2.1 i
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeCard (hB : MvPolyBddDegreeCond) {τ ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ}
    (M : Matrix ι ι (MvPolynomial τ ℤ)) (h : ∀ i j, BddDegA g (M i j)) : BddDegA (card ι * (g + card ι)) M.det :=
  (hB τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h
/-- 证明所列各项积条件。 -/ theorem addBound_195 (N g W D l' : ℕ) :
    arithmeticVariants_2 N g + g + 1 ≤ arithmeticVariants_4 N g W D l' ∧ ∀ n ≤ N, n * (2 * g + n) ≤ arithmeticVariants_4 N g W D l' := by
  have h1 : arithmeticVariants_2 N g + g + 1 ≤ arithmeticVariants_4 N g W D l' := by
    unfold arithmeticVariants_4
    have := Nat.le_mul_of_pos_left (arithmeticVariants_2 N g + g + 2)
      (by positivity : 0 < 100 * (arithmeticAbelianHeights_6 N W D l' + arithmeticVariants_2 N g + 3) * (N + 1) ^ 2)
    omega
  refine ⟨h1, fun n hn => ?_⟩
  have h2 : n * (2 * g + n) ≤ arithmeticVariants_2 N g := by
    unfold arithmeticVariants_2
    exact Nat.mul_le_mul (by omega) (by omega)
  omega
/-- 证明分子分母的多项式规模界。 -/ theorem quotOfSizeAeval (hB : MvPolyBddDegreeCond) {τ : Type} {g : ℕ} (w : τ → ℚ) {P : MvPolynomial τ ℤ}
    (hP : BddDegA g P) : QuotOfSize g w (aeval w P) :=
  ⟨P, 1, hP, boundedDegreeMvPoly_2 hB g, by simp, by simp⟩
/-- 证明分子分母的多项式规模界。 -/ theorem quotOfSizeCard (hB : MvPolyBddDegreeCond) {τ τ' : Type} {g : ℕ} (w : τ' → ℚ) (f : τ → τ') {y : ℚ}
    (hy : QuotOfSize g (w ∘ f) y) : QuotOfSize g w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨rename f a, rename f b, boundedDegreeRename hB ha f, boundedDegreeRename hB hb f, by rwa [aeval_rename],
    by rw [aeval_rename, aeval_rename, hab]⟩
/-- 证明分子分母的多项式规模界。 -/ theorem quotOfSize_2 (hB : MvPolyBddDegreeCond) {τ : Type} {g : ℕ} {w : τ → ℚ} {y : ℚ} (hy : QuotOfSize g w y) (i : τ)
    (hi : w i ≠ 0) : QuotOfSize (g + 1) w (y / w i) := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  refine ⟨a, b * X i, (hB τ τ g (g + 1) a a).1 (by omega) ha,
    (hB τ τ g 1 b (X i)).2.2.2.2.2.2.1 hb ((hB τ τ 1 1 b b).2.2.1 i), ?_, ?_⟩
  · simp [h0, hi]
  · rw [map_mul, aeval_X, ← hab]
    field_simp
variable {σ γ' : Type} [Fintype σ] [DecidableEq σ] {s r r' g : ℕ} (𝓛 : IsAlgClosedCharZeroCond_2 σ r) (ε : Fin s ≃ σ) (c' : γ' → ℚ)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
/-- 证明分子分母的多项式规模界。 -/ theorem quotOfSizeCard_3 (hB : MvPolyBddDegreeCond) (hT : MatrixRelativeInequalityAtCond) (hS : 𝓛.CardAbs g) (isInt181 : 𝓛.RelativeAt x V A)
    (hν : ∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) (k : ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') :
    QuotOfSize (arithmeticVariants_2 (card σ + r) g + g + 1) (Sum.elim (Sum.elim 𝓛.c c') x)
      (evalEqUniv (arithmeticRelativeForm ε x V A ν) k) := by
  have hc : Sum.elim 𝓛.c x = Sum.elim (Sum.elim 𝓛.c c') x ∘ Sum.map Sum.inl id := by
    funext k; rcases k with k | l <;> rfl
  have hc' : Sum.elim c' x = Sum.elim (Sum.elim 𝓛.c c') x ∘ Sum.map Sum.inr id := by
    funext k; rcases k with k | l <;> rfl
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩
  · refine quotOfSize hB (g := 1) (by omega) ?_
    exact ⟨X (Sum.inr l), 1, (hB _ Empty 1 1 0 0).2.2.1 _, boundedDegreeMvPoly_2 hB 1, by simp, by simp [evalEqUniv, arithmeticRelativeForm]⟩
  · have h := (hT σ r g 𝓛 x V A hS isInt181 l).1 (ε a)
    rw [hc] at h
    exact quotOfSize hB (by omega) (quotOfSize_2 hB (quotOfSizeCard hB _ _ h) (Sum.inr l) (isInt181.ne_zero l))
  · have h := (hT σ r g 𝓛 x V A hS isInt181 l).2 a
    rw [hc] at h
    exact quotOfSize hB (by omega) (quotOfSize_2 hB (quotOfSizeCard hB _ _ h) (Sum.inr l) (isInt181.ne_zero l))
  · have h := hν a l
    rw [hc'] at h
    exact quotOfSize hB (by omega) (quotOfSize_2 hB (quotOfSizeCard hB _ _ h) (Sum.inr l) (isInt181.ne_zero l))
omit [DecidableEq σ] in
/-- 以 3 * (card σ + r + 1) ^ 2 作为基数的上界。 -/ theorem cardBound_33 (hs : s = card σ) (hs' : 𝓛.s ≤ card σ) (hr' : r' ≤ card σ) :
    card (ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') ≤ 3 * (card σ + r + 1) ^ 2 := by
  simp only [ArHyperbolicCarrier, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h1 := Nat.mul_le_mul_left (card σ + r) hs'
  have h2 := Nat.mul_le_mul_left (card σ + r) hr'
  subst hs
  nlinarith
omit [DecidableEq σ] in
/-- 估计 card (LeadCarrier (σ ⊕ Fin r) r' r) 的上界。 -/ theorem cardBound_49 (hr' : r' ≤ card σ) :
    card (LeadCarrier (σ ⊕ Fin r) r' r) ≤ (card σ + r) * (card σ + r) + 4 * (card σ + r) + 2 := by
  simp only [LeadCarrier, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  have := Nat.mul_le_mul_left (card σ + r + 1) (show r' + r ≤ card σ + r by omega)
  nlinarith
/-- 证明分子分母的多项式规模界。 -/ theorem quotOfSizeCard_5 (hB : MvPolyBddDegreeCond) (hT : MatrixRelativeInequalityAtCond) (hQ : MvPolyQuotOfSizeCond) (hS : 𝓛.CardAbs g)
    (isInt181 : 𝓛.RelativeAt x V A) (hν : ∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) (hr' : r' ≤ card σ) (W D l' b : ℕ)
    {y : ℚ} (P Q : MvPolynomial (ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') ℤ) (hP : BddDegA b P) (hQb : BddDegA b Q)
    (hb : b ≤ arithmeticAbelianHeights_6 (card σ + r) W D l' + arithmeticVariants_2 (card σ + r) g)
    (hyP : y = aeval (evalEqUniv (arithmeticRelativeForm ε x V A ν)) P / aeval (evalEqUniv (arithmeticRelativeForm ε x V A ν)) Q) (hy : y ≠ 0) :
    QuotOfSize (arithmeticVariants_4 (card σ + r) g W D l') (Sum.elim (Sum.elim 𝓛.c c') x) y := by
  subst hyP
  have h := hQ hB b (arithmeticVariants_2 (card σ + r) g + g + 1) _ (ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') ℚ
    (Sum.elim (Sum.elim 𝓛.c c') x) (evalEqUniv (arithmeticRelativeForm ε x V A ν)) (rename Sum.inr P) (rename Sum.inr Q)
    (quotOfSizeCard_3 𝓛 ε c' x V A ν hB hT hS isInt181 hν) (boundedDegreeRename hB hP _) (boundedDegreeRename hB hQb _)
    (by rw [aeval_rename, Sum.elim_comp_inr]; intro h0; exact hy (by rw [h0, div_zero]))
  rw [aeval_rename, aeval_rename, Sum.elim_comp_inr] at h
  refine quotOfSize hB ?_ h
  have hcard := cardBound_33 𝓛 (by simpa using Fintype.card_congr ε)
    (by simpa using Fintype.card_le_of_embedding 𝓛.e) hr'
  generalize card (ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') = m at hcard
  unfold arithmeticVariants_4
  generalize card σ + r = N at *
  generalize arithmeticAbelianHeights_6 N W D l' = C at *
  generalize arithmeticVariants_2 N g = t at *
  have hM : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : m * (t + g + 1) + 1 ≤ 4 * (N + 1) ^ 2 * (t + g + 2) := by
    have := Nat.mul_le_mul_right (t + g + 1) hcard
    nlinarith
  have h3 : 2 * (b + 1) ≤ 2 * (C + t + 3) := by omega
  calc 2 * (b + 1) * (m * (t + g + 1) + 1) ≤ 2 * (C + t + 3) * (4 * (N + 1) ^ 2 * (t + g + 2)) :=
        Nat.mul_le_mul h3 h2
    _ = 8 * ((C + t + 3) * (N + 1) ^ 2 * (t + g + 2)) := by ring
    _ ≤ 100 * ((C + t + 3) * (N + 1) ^ 2 * (t + g + 2)) := Nat.mul_le_mul_right _ (by omega)
    _ = 100 * (C + t + 3) * (N + 1) ^ 2 * (t + g + 2) := by ring
/-- 证明分子分母的多项式规模界。 -/ theorem quotOfSizeCard_4 (hB : MvPolyBddDegreeCond) (hT : MatrixRelativeInequalityAtCond) (hQ : MvPolyQuotOfSizeCond) (hN : EtaleCoordinatesEvalEq)
    (hC : EtaleCoordinatesCardCond_2) (hS : 𝓛.CardAbs g) (isInt181 : 𝓛.RelativeAt x V A) (hν : ∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l))
    (hr' : r' ≤ card σ) (D W l' : ℕ) (κ : EtaleCoord σ s 𝓛.s r) (hκ : κ.Regular (arithmeticRelativeForm ε x V A ν) W) {y : ℚ}
    (hy0 : y ≠ 0) (hy : y = κ.algMap (arithmeticRelativeForm ε x V A ν) ∨ (∃ i, y = κ.mvPolyAux_31 (arithmeticRelativeForm ε x V A ν) i) ∨
      y = (κ.mvP4 (arithmeticRelativeForm ε x V A ν) D W l').1 / (κ.mvP4 (arithmeticRelativeForm ε x V A ν) D W l').2.1 ∨
      ∃ i, y = (κ.evalE2 (arithmeticRelativeForm ε x V A ν) i).1 / (κ.evalE2 (arithmeticRelativeForm ε x V A ν) i).2.1) :
    QuotOfSize (arithmeticVariants_4 (card σ + r) g W D l') (Sum.elim (Sum.elim 𝓛.c c') x) y := by
  set z := arithmeticRelativeForm ε x V A ν
  set gen := mvPolyAux_83 (σ ⊕ Fin r) s 𝓛.s r'
  have hgen : gen.map (aeval (evalEqUniv z) : MvPolynomial _ ℤ →ₐ[ℤ] ℚ).toRingHom = z := by
    simp only [gen, PrimeSubfieldCond.map, mvPolyAux_83, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    rfl
  obtain ⟨h1, h2, h3, h4⟩ := hN σ s 𝓛.s r r' D W l' κ _ ℚ (aeval (evalEqUniv z)).toRingHom gen
  rw [hgen] at h1 h2 h3 h4
  obtain ⟨b1A, b2A, b3A, b4A, ptLePow⟩ :=
    hC hB σ s 𝓛.s r r' D W l' κ (by simpa using Fintype.card_le_of_embedding 𝓛.e) hκ.1
  have key := fun {y : ℚ} P Q hP hQb => quotOfSizeCard_5 𝓛 ε c' x V A ν hB hT hQ hS isInt181 hν hr' W D l' _ (y := y)
    P Q hP hQb (Nat.le_add_right _ _)
  rcases hy with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
  · exact key _ 1 b2A (boundedDegreeMvPoly_2 hB _) (by rw [map_one, div_one]; exact h2) hy0
  · exact key _ 1 (b1A i) (boundedDegreeMvPoly_2 hB _) (by rw [map_one, div_one]; exact h1 i) hy0
  · exact key _ _ b4A ptLePow (by rw [h4]; rfl) hy0
  · exact key _ _ (b3A i).1 (b3A i).2 (by rw [h3 i]; rfl) hy0
end MatrixCondCond_3
open MatrixCondCond_3 in
/-- 证明条件 MatrixCondCond_3。 -/ theorem spanHr : MatrixCondCond_3 := by
  intro hT hQ hN hC hL hB σ γ' _ _ _ s r r' g D W l' 𝓛 ε c' x V A ν span hS isInt181 hr' hν P
  have hs : s = card σ := by simpa using Fintype.card_congr ε
  have hs' : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  obtain ⟨hAddBoundCard, hAddBoundCard_2⟩ := addBound_195 (card σ + r) g W D l'
  set z := arithmeticRelativeForm ε x V A ν with hz
  set w := Sum.elim (Sum.elim 𝓛.c c') x with hw
  have hc : Sum.elim 𝓛.c x = w ∘ Sum.map Sum.inl id := by
    funext k; rcases k with k | l <;> rfl
  have hcR : Sum.elim 𝓛.c (x ∘ Sum.inl) = w ∘ Sum.map Sum.inl Sum.inl := by
    funext k; rcases k with k | l <;> rfl
  have poly : ∀ {n : ℕ} {y : ℚ} (sm12 : MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ), BddDegA n sm12 →
      n ≤ arithmeticVariants_4 (card σ + r) g W D l' → y = aeval w sm12 → QuotOfSize (arithmeticVariants_4 (card σ + r) g W D l') w y := by
    rintro n y sm12 hP hn rfl
    exact quotOfSize hB hn (quotOfSizeAeval hB w hP)
  obtain ⟨hfin, hcountA⟩ := hL σ s 𝓛.s r W
  let T : EtaleCoord σ s 𝓛.s r → Finset ℚ := fun κ => insert (κ.algMap z)
    (insert ((κ.mvP4 z D W l').1 / (κ.mvP4 z D W l').2.1)
      (Finset.univ.image (κ.mvPolyAux_31 z) ∪ Finset.univ.image fun i => (κ.evalE2 z i).1 / (κ.evalE2 z i).2.1))
  let F : Finset ℚ := (Finset.univ.image (evalEqUniv z) ∪ {aeval x (matrixDependent fun i => subst 𝓛.c (𝓛.ρ i)),
      (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
        else derivationAux_2 𝓛.c (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det,
      (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det}) ∪ hfin.toFinset.biUnion T
  have hsub : P ⊆ ↑F := by
    rintro y ⟨-, ⟨k, rfl⟩ | rfl | rfl | rfl | ⟨κ, hκ, hy⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨κ, hfin.mem_toFinset.2 hκ.1, ?_⟩)
      rcases hy with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => (κ.evalE2 z i).1 / (κ.evalE2 z i).2.1)
            (Finset.mem_univ i))))
  have isPreconnected12 : ∀ κ, (T κ).card ≤ card σ + r + 3 + card (LeadCarrier (σ ⊕ Fin r) r' r) := by
    intro κ
    refine (Finset.card_insert_le _ _).trans ((Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le))))).trans ?_)
    simp only [Finset.card_univ, Fintype.card_fin, hs]
    omega
  have hFc : F.card ≤ card (ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') + 3 +
      hfin.toFinset.card * (card σ + r + 3 + card (LeadCarrier (σ ⊕ Fin r) r' r)) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_le_three))
      (Finset.card_biUnion_le_card_mul _ _ _ fun κ _ => isPreconnected12 κ))
  refine ⟨F.finite_toSet.subset hsub, ?_, ?_⟩
  · refine (Set.ncard_le_ncard hsub F.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset]
    refine hFc.trans ?_
    have hK : hfin.toFinset.card ≤ arithmeticVariants_3 (card σ + r) 𝓛.s W := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcountA
    have h1 := cardBound_33 𝓛 hs hs' hr'
    have h2 := cardBound_49 (r := r) hr'
    have h3 : card σ + r + 3 + card (LeadCarrier (σ ⊕ Fin r) r' r) ≤ 8 * (card σ + r + 1) ^ 2 := by nlinarith
    have h4 := Nat.mul_le_mul hK h3
    unfold arithmeticVariants_5
    generalize (card σ + r + 1) ^ 2 = M at *
    generalize arithmeticVariants_3 (card σ + r) 𝓛.s W = K at *
    have h5 : 8 * M * (K + 1) = K * (8 * M) + 8 * M := by ring
    have h6Aux : 1 ≤ M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · simp [h] at h3
      · exact h
    omega
  · rintro y ⟨hy0, ⟨k, rfl⟩ | rfl | rfl | rfl | ⟨κ, hκ, hy⟩⟩
    · exact quotOfSize hB hAddBoundCard (quotOfSizeCard_3 𝓛 ε c' x V A ν hB hT hS isInt181 hν k)
    · refine poly (Matrix.of fun i j : Fin r =>
        rename (Sum.map Sum.inl id) (pderiv (Sum.inr (Sum.inr j)) (𝓛.ρ i))).det
        (boundedDegreeCard hB _ fun i j => boundedDegreeRename hB (boundedDegreeMvPoly_5 hB (hS.2.2 i) _) _)
        (by simpa using hAddBoundCard_2 r (by omega)) ?_
      rw [matrixDependent, AlgHom.map_det, AlgHom.map_det]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_rename, aevalEq_44, ← hc]
    · refine poly (Matrix.of fun i j : σ => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
        else rename (Sum.map Sum.inl Sum.inl) (pderiv (Sum.inr j) (𝓛.R i)) :
          Matrix σ σ (MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)).det
        (boundedDegreeCard hB _ fun i j => ?_) (hAddBoundCard_2 _ (by omega)) ?_
      · dsimp only [Matrix.of_apply]
        split_ifs
        · exact boundedDegreeMvPoly_2 hB _
        · exact boundedDegreeMvPoly_3 hB _
        · exact boundedDegreeRename hB (boundedDegreeMvPoly_5 hB (hS.2.1 i) _) _
      · rw [AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        split_ifs <;> simp [aeval_rename, derivationEqAeval, ← hcR]
    · refine quotOfSizeCard_5 𝓛 ε c' x V A ν hB hT hQ hS isInt181 hν hr' W D l' _
        (Matrix.of fun i j : σ => Sum.elim (fun a => X (Sum.inr (Sum.inr (Sum.inl (Sum.inl i, a)))))
          (fun b => X (Sum.inr (Sum.inr (Sum.inr (Sum.inl i, b))))) (span j) :
            Matrix σ σ (MvPolynomial (ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') ℤ)).det 1
        (boundedDegreeCard hB (g := 1) _ fun i j => ?_) (boundedDegreeMvPoly_2 hB _) ?_ ?_ hy0
      · dsimp only [Matrix.of_apply]
        cases span j <;> exact boundedDegreeMvPoly hB _
      · have := Nat.mul_le_mul (show card σ ≤ card σ + r + 1 by omega)
          (show 1 + card σ ≤ 2 * g + (card σ + r) + 2 by omega)
        unfold arithmeticVariants_2
        omega
      · rw [map_one, div_one, AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        cases span j <;> simp [evalEqUniv]
    · exact quotOfSizeCard_4 𝓛 ε c' x V A ν hB hT hQ hN hC hS isInt181 hν hr' D W l' κ hκ hy0 hy
end Arithmetic.Variants.TowerComparisons.MatFld
end
end

/- P.M85273 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.MatFld
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.One
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Arithmetic.V.MvPolyPolyRootClsData (evalEqZero_4)
open Fintype (card)
namespace ArithVariantsCond_2
/-- 证明 P 满足规模界 g'。 -/ private theorem boundedDegree {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : BddDegA g P) (hg : g ≤ g') :
    BddDegA g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
/-- 给出 derivationAux_2 c x P 的等价表达式。 -/ private theorem derivationEqAeval {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationAux_2 c x P = aeval (Sum.elim c x) P := by
  simp [derivationAux_2, aeval_def, algebraMap_int_eq]
/-- 证明 aeval x (subst c P) = derivationAux_2 c x P。 -/ private theorem aevalEq_15 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c P) = derivationAux_2 c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* ℚ) = derivationAux_2 c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [derivationAux_2]
    · rintro (k | l) <;> simp [derivationAux_2]
  exact RingHom.congr_fun h P
/-- 给出 pderiv l (subst c P) 的等价表达式。 -/ private theorem pderivEqAeval_2 {γ ι : Type} (c : γ → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) (l : ι) :
    pderiv l (subst c P) = subst c (pderiv (Sum.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq =>
    simp only [subst] at hp hq ⊢
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX : pderiv l (subst c (X i)) = subst c (pderiv (Sum.inr l) (X i : MvPolynomial (γ ⊕ ι) ℤ)) := by
      rcases i with k | m
      · simp [subst, pderiv_X]
      · by_cases h : m = l
        · subst h
          simp [subst, pderiv_X]
        · simp [subst, pderiv_X, h]
    simp only [subst] at hp hX ⊢
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, hX]
/-- 证明左端非零。 -/ private theorem matrixNeZero_20 {σ γ : Type} [Fintype σ] [DecidableEq σ] {s : ℕ} (c : γ → ℚ) (e : Fin s ↪ σ)
    (R : σ → MvPolynomial (γ ⊕ σ) ℤ) (y : σ → ℚ) (h : AevalPderivCond (Finset.univ.map e) (fun i => subst c (R i)) y) :
    (Matrix.of fun i j => if i ∈ Finset.univ.map e then (if i = j then (1 : ℚ) else 0)
      else derivationAux_2 c y (pderiv (.inr j) (R i))).det ≠ 0 := by
  intro h0
  obtain ⟨v, hvAux, hZAux⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hvAux
  apply h.2 v
  · intro l hl
    have hl' : ∃ a, e a = l := by simpa using hl
    have := congrFun hZAux l
    simpa [Matrix.mulVec, dotProduct, hl'] using this
  · intro i hi
    have := congrFun hZAux i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hi, ite_false, Pi.zero_apply] at this
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) this
    rw [pderivEqAeval_2, aevalEq_15, mul_comm]
/-- 证明左端非零。 -/ private theorem matrixNeZero_15 {σ ι : Type} [Fintype σ] [DecidableEq σ] {s s' r' : ℕ} (ε : Fin s → σ)
    (x : σ ⊕ ι → ℚ) (hx : ∀ l, x l ≠ 0) (V : Matrix σ (σ ⊕ ι) ℚ) (A : Matrix (Fin s') (σ ⊕ ι) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ ι) ℚ) (span : σ → Fin s' ⊕ Fin r')
    (h : (Matrix.of fun i j => Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j)).det ≠ 0) :
    (Matrix.of fun i j => Sum.elim ((arithmeticRelativeForm ε x V A ν).A (.inl i)) ((arithmeticRelativeForm ε x V A ν).ν (.inl i))
      (span j)).det ≠ 0 := by
  have hM : (Matrix.of fun i j => Sum.elim ((arithmeticRelativeForm ε x V A ν).A (.inl i)) ((arithmeticRelativeForm ε x V A ν).ν (.inl i))
      (span j)) = Matrix.of fun i j => (x (.inl i))⁻¹ *
        Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j) := by
    ext i j
    simp only [Matrix.of_apply]
    rcases span j with a | b <;> simp [arithmeticRelativeForm, div_eq_inv_mul]
  have hd := Matrix.det_mul_column (fun i => (x (.inl i))⁻¹)
    (Matrix.of fun i j => Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j))
  simp only [Matrix.of_apply] at hd
  rw [hM, hd]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)) h
/-- 证明 evalEqUniv (z.map f) k = f (evalEqUniv z k)。 -/ private theorem matrixCondEq {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : PrimeSubfieldCond ι s s' r' S)
    (k : ArHyperbolicCarrier ι s s' r') : evalEqUniv (z.map f) k = f (evalEqUniv z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl
/-- 证明 z.map f = z。 -/ private theorem zEq_20 {ι S : Type} {s s' r' : ℕ} (f : S → S) (z : PrimeSubfieldCond ι s s' r' S)
    (hf : ∀ k, f (evalEqUniv z k) = evalEqUniv z k) : z.map f = z := by
  cases z
  simp only [PrimeSubfieldCond.map, PrimeSubfieldCond.mk.injEq]
  exact ⟨funext fun l => hf (.inl l), funext fun l => funext fun a => hf (.inr (.inl (l, a))),
    funext fun l => funext fun a => hf (.inr (.inr (.inl (l, a)))),
    funext fun l => funext fun a => hf (.inr (.inr (.inr (l, a))))⟩
section EtaleCoord
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : EtaleCoord σ s s' r)
omit [Fintype σ] [DecidableEq σ] in
/-- 证明 κ.radial i = 0 ∨ κ.radial i = 1。 -/ private theorem polyEq (i : ℕ) : κ.radial i = 0 ∨ κ.radial i = 1 := by
  unfold EtaleCoord.radial
  split_ifs <;> simp
omit [Fintype σ] in
/-- 证明 (κ.evalE2 z i).2.1 非零。 -/ private theorem evalEqNeZero_5 {W : ℕ} (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' ℚ) (hx : ∀ l, z.x l ≠ 0)
    (hκ : κ.Regular z W) (i : LeadCarrier (σ ⊕ Fin r) r' r) : (κ.evalE2 z i).2.1 ≠ 0 := by
  obtain ⟨-, hb, hp⟩ := hκ
  rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j) <;>
    simp [EtaleCoord.evalE2, hx, hb.ne_zero, (hp _).ne_zero]
  split_ifs <;> simp [(hp _).ne_zero]
/-- 证明所列各项条件。 -/ private theorem prodNeZero_2 {D W l' : ℕ} (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' ℚ) (hx : ∀ l, z.x l ≠ 0)
    (hκ : κ.Regular z W) : (κ.mvP4 z D W l').1 ≠ 0 ∧ (κ.mvP4 z D W l').2.1 ≠ 0 := by
  obtain ⟨-, -, hp⟩ := hκ
  simp [EtaleCoord.mvP4, Finset.prod_ne_zero_iff, hx, (hp _).ne_zero]
omit [Fintype σ] in
/-- 以 W + 2 作为左端的上界。 -/ private theorem evalEqLeAdd {W : ℕ} {S : Type} [CommRing S] (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' S)
    (hL : κ.ShiftCond W) (i : LeadCarrier (σ ⊕ Fin r) r' r) :
    (κ.evalE2 z i).2.2.1.natAbs + (κ.evalE2 z i).2.2.2.natAbs ≤ W + 2 := by
  have he := hL.1
  rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j) <;> simp only [EtaleCoord.evalE2, EtaleCoord.radial] <;>
    (try have := he l) <;> (try split_ifs) <;> (try simp) <;> omega
/-- 证明给定的和界。 -/ private theorem mvPolyLeCard_3 {D W l' : ℕ} {S : Type} [CommRing S] (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' S)
    (hL : κ.ShiftCond W) (hD : D ≤ W) :
    (κ.mvP4 z D W l').2.2.1.natAbs + (κ.mvP4 z D W l').2.2.2.natAbs ≤ 4 * (W + 1) * (D + l' + (card σ + r) + 2) := by
  have hS : ∑ l, (κ.e l).natAbs ≤ (card σ + r) * W := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun l => (κ.e l).natAbs) W fun l _ => hL.1 l
    simpa [Fintype.card_sum] using this
  have valuationWithZero_4 : κ.valuationEqOne_2 D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs := by
    unfold EtaleCoord.valuationEqOne_2
    generalize κ.kind = k
    fin_cases k <;> simp; omega
  have hDW : (card σ + r) * D ≤ (card σ + r) * W := Nat.mul_le_mul_left _ hD
  have h1 : (κ.mvP4 z D W l').2.2.1.natAbs ≤ l' + κ.valuationEqOne_2 D W := by
    simp only [EtaleCoord.mvP4]
    rcases polyEq κ (s + r) with h | h <;> rcases polyEq κ s with h' | h' <;> simp [h, h'] <;> omega
  have h2 : (κ.mvP4 z D W l').2.2.2.natAbs = (card σ + r) * (D + 1) := by
    simp only [EtaleCoord.mvP4, Int.natAbs_neg, Int.natAbs_natCast, Fintype.card_sum, Fintype.card_fin]
  rw [h2]
  nlinarith
end EtaleCoord
/-- 估计 card (LeadCarrier (σ ⊕ Fin r) r' r) 的上界。 -/ private theorem cardBound_99 {σ : Type} [Fintype σ] {r r' : ℕ} (hr' : r' ≤ card σ) :
    card (LeadCarrier (σ ⊕ Fin r) r' r) ≤ 3 * (card σ + r + 1) ^ 2 := by
  simp only [LeadCarrier, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith
/-- 估计 (K : ℝ) * (h + S + Y) 的上界。 -/ private theorem addLePow5 {K K' g : ℕ} {h S Λ Y : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hY : 0 ≤ Y) (hS : S ≤ g * Λ)
    (hK : K * (g + 1) ≤ K') : (K : ℝ) * (h + S + Y) ≤ K' * (h + Λ + Y) := by
  have hK' : (K : ℝ) * (g + 1) ≤ K' := by exact_mod_cast hK
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : h + S + Y ≤ (g + 1) * (h + Λ + Y) := by nlinarith
  calc (K : ℝ) * (h + S + Y) ≤ K * ((g + 1) * (h + Λ + Y)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg K)
    _ = K * (g + 1) * (h + Λ + Y) := by ring
    _ ≤ K' * (h + Λ + Y) := mul_le_mul_of_nonneg_right hK' (by linarith)
/-- 证明 g₀ ≤ G' g 等条件。 -/ private theorem rankLePow (hF : MonotoneCondCond) {a : ℕ} {G G' : ℕ → ℕ} (hS : SubIffFam.MatIsSymmCases a G G') {g g₀ : ℕ}
    (h₀ : g₀ ≤ arithmeticAux a g) : g₀ ≤ G' g ∧ G g₀ ≤ G' g ∧ G g₀ * (g + 1) ≤ G' g := by
  obtain ⟨hcastAux, h9Aux⟩ := hS
  obtain ⟨-, -, hPowEqMatrix⟩ := hF a
  obtain ⟨hmono, -, hsum, -⟩ := hPowEqMatrix G hcastAux
  have h1 : g₀ ≤ G^[1] g := h₀.trans (hcastAux.2 g)
  have h2 : G g₀ ≤ G^[2] g := (hsum 1 g g₀ g₀ h1 h1).2
  have hg : g ≤ G^[2] g := hmono 0 2 g g (by norm_num) le_rfl
  have h3 := (hsum 2 g (G g₀) g h2 hg).1
  have hto : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi => (hmono i 9 g g hi le_rfl).trans (h9Aux g)
  refine ⟨h1.trans (hto 1 (by norm_num)), h2.trans (hto 2 (by norm_num)), ?_⟩
  refine le_trans ?_ (h3.trans (hto 3 (by norm_num)))
  nlinarith
/-- 证明条件 IsAdmissible g' 𝓜 I。 -/ private theorem isAdmissibleAux_4 {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : BinGauss γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : IsAdmissible g 𝓜 I) (hg : g ≤ g') : IsAdmissible g' 𝓜 I := by
  obtain ⟨h1, h2, hc, hdl, hW, hOneEq_13, hP⟩ := h
  exact ⟨h1, h2, hc.trans hg, boundedDegree hdl hg, ⟨hW.1.trans hg, fun k => boundedDegree (hW.2 k) hg⟩,
    fun f => ⟨(hOneEq_13 f).1.trans hg, fun k => boundedDegree ((hOneEq_13 f).2 k) hg⟩, fun β => boundedDegree (hP β) hg⟩
/-- 证明条件 MvPolyAevalCond_2 e' r' t。 -/ private theorem arithmeticOne {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (h : MvPolyAevalCond_2 e r t) (he : e ≤ e') (hr : r ≤ r') : MvPolyAevalCond_2 e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩
/-- 以 a.natAbs + c.natAbs 作为左端的上界。 -/ private theorem natAbsBound_8 (p q : Bool × Bool) (a c : ℤ) (j : Bool × Bool) :
    ((Pi.single p a + Pi.single q c : Bool × Bool → ℤ) j).natAbs ≤ a.natAbs + c.natAbs := by
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs <;> (try simp); omega
/-- 整理不等式得 W + 2 ≤ 4 * (W + 1) * (D + l' + N + 2)。 -/ private theorem addBound_183 (W D l' N : ℕ) : W + 2 ≤ 4 * (W + 1) * (D + l' + N + 2) := by
  nlinarith
end ArithVariantsCond_2
open ArithVariantsCond_2 in
/-- 证明条件 ArithVariantsCond_2。 -/ theorem hrHl : ArithVariantsCond_2 := by
  intro hC hMidE hSB loc62 hFLeM_2 branchAux_26 hB hF a G G' stepsA hM σ γ' _ _ _ s r r' δ g D W l' 𝓛 ε c' x V A ν Λ h0 hsr hr'
    hl' hD hW hsize hγ' hc' hdegAux isInt181 hN hν
  classical
  have hσ : card σ = s := by simpa using (Fintype.card_congr ε).symm
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  obtain ⟨hb1, hb2, coeffAux_53, realAux_35, hBernoulliEqBernoulli'EqZeroOfOdd, hVAddEqB⟩ := branchAux_26 a g (card σ + r) 𝓛.s W D l' (by omega) (by omega) hW hD hl'
  set g₀ := arithmeticVariants_6 a g
  obtain ⟨hg₀, hLeRflEq_5, hHgmem_4⟩ := rankLePow hF stepsA hVAddEqB
  have hΛ : 0 ≤ Λ := by
    obtain ⟨m₀, m₁, hm₀, hm₁, diffExp, -⟩ := hN.2.2
    refine le_trans (Real.log_nonneg ?_) diffExp
    have h₀ : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
    have h₁ : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
    have h₂ : (1 : ℝ) ≤ (m₀ : ℝ) * m₁ := one_le_mul_of_one_le_of_one_le h₀ h₁
    exact_mod_cast h₂
  have hRkE : ∀ y : ℚ, 0 ≤ AbcStatement.ht y := fun y =>
    div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)
  have carrier15 : 0 ≤ 𝓛.height := by
    unfold IsAlgClosedCharZeroCond_2.height
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hRkE (𝓛.c k)
    linarith
  have hsum : 1 + ∑ k, AbcStatement.ht (Sum.elim 𝓛.c c' k) = 𝓛.height + ∑ k, AbcStatement.ht (c' k) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, IsAlgClosedCharZeroCond_2.height]
    ring
  have hAbcStatementEq : ∑ k, AbcStatement.ht (c' k) ≤ g * Λ :=
    calc ∑ k, AbcStatement.ht (c' k) ≤ (Finset.univ : Finset γ').card • Λ :=
          Finset.sum_le_card_nsmul _ _ _ fun k _ => hc' k
      _ = card γ' * Λ := by rw [Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * Λ := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ') hΛ
  obtain ⟨span, hspanA⟩ := hSB σ 𝓛.s r' (fun a i => A a (.inl i)) (fun b i => ν b (.inl i)) fun w => by
    obtain ⟨y, y', h⟩ := hN.2.1 w
    exact ⟨y, y', funext h⟩
  obtain ⟨hFinitePlaceEq_5, hCardEqCardFilterLe, hHgmem_3⟩ :=
    hMidE hB σ γ' s r r' g D W l' 𝓛 ε c' x V A ν span hsize isInt181 (by omega) hν
  set P := aevalMatrixDependent 𝓛 ε W D l' x V A ν span
  let hEvalDistinctEqPull : Fintype P := hFinitePlaceEq_5.fintype
  have hCardEq_6 : card P ≤ arithmeticVariants_5 (card σ + r) 𝓛.s W := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    exact hCardEqCardFilterLe
  have hq : ∀ f : P, ∃ n d : MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ,
      BddDegA (arithmeticVariants_4 (card σ + r) g W D l') n ∧ BddDegA (arithmeticVariants_4 (card σ + r) g W D l') d ∧
        derivationAux_2 (Sum.elim 𝓛.c c') x d ≠ 0 ∧
          derivationAux_2 (Sum.elim 𝓛.c c') x d * f = derivationAux_2 (Sum.elim 𝓛.c c') x n := by
    intro f
    obtain ⟨n, d, hn, hd, hd0Aux, hnd⟩ := hHgmem_3 f.1 f.2
    exact ⟨n, d, hn, hd, by rwa [derivationEqAeval], by rw [derivationEqAeval, derivationEqAeval]; exact hnd⟩
  choose num den hnum hden hden0Impl hnd using hq
  have hNumNeRatFunc : ∀ f : P, derivationAux_2 (Sum.elim 𝓛.c c') x (num f) ≠ 0 := fun f => by
    rw [← hnd f]
    exact mul_ne_zero (hden0Impl f) f.2.1
  have hCombE := hC σ γ' r g 𝓛 c' x V A hsize isInt181
  have hMLeP := hM g₀ 𝓛.s ℚ (𝓛.γ ⊕ γ') (σ ⊕ Fin r) P (Sum.elim 𝓛.c c') (𝓛.e.trans Function.Embedding.inl)
    (mvPolyAux_104 𝓛 γ') num den x h0 (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (by have := hsize.1; simp only [Fintype.card_sum]; omega) (fun i => boundedDegree (hCombE.1 i) (by omega))
    hCombE.2 isInt181.ne_zero (fun f => ⟨boundedDegree (hnum f) hb2, boundedDegree (hden f) hb2, hNumNeRatFunc f, hden0Impl f⟩)
  rcases hMLeP with hrel | ⟨hSym_4, Φ, rootChainTop, hSubalgebraEqDen, 𝓜, countableMvPolynomial, hMMembership_2, ϑ, v, co, sym, hAddBound_21, hVal, hEvalGtElim, hcoAux, hSym_5, hallAux⟩
  · left
    refine ArithVariantsCond_2.arithmeticOne hrel hLeRflEq_5 ?_
    rw [hsum]
    simpa only [add_zero] using addLePow5 (K := G g₀) (K' := G' g) (Y := 0) carrier15 hΛ le_rfl hAbcStatementEq hHgmem_4
  right
  have hsatAux : AevalCond_2 (evalEqZero_4 countableMvPolynomial) countableMvPolynomial := fun p hp => RingHom.mem_ker.1 hp
  obtain ⟨-, hquot, -⟩ := hallAux ℚ countableMvPolynomial _ ϑ v hsatAux hEvalGtElim
  have hvAux : ∀ f : P, v (sym f) = f := by
    intro f
    have h := (hquot f).2
    rw [hAddBound_21.1, hcoAux] at h
    apply mul_left_cancel₀ (hden0Impl f)
    rw [mul_comm, h, hnd f]
  let z := arithmeticRelativeForm ε x V A ν
  have hx : ∀ l, z.x l ≠ 0 := isInt181.ne_zero
  let matA57 : ℚ → Option Φ := fun y => if h : y ∈ P then some (sym ⟨y, h⟩) else none
  have submoduleZMod_127 : ∀ k, (matA57 (evalEqUniv z k)).elim 0 v = evalEqUniv z k := by
    intro k
    by_cases hk : evalEqUniv z k ∈ P
    · simp only [matA57, dite_eq_left hk, Option.elim_some]
      exact hvAux ⟨_, hk⟩
    · simp only [matA57, dite_eq_right hk, Option.elim_none]
      by_contra hNeA
      exact hk ⟨Ne.symm hNeA, Or.inl ⟨k, rfl⟩⟩
  have hmem : ∀ κ : EtaleCoord σ s 𝓛.s r, κ.Regular z W → ∀ y : ℚ, y ≠ 0 →
      (y = κ.algMap z ∨ (∃ i, y = κ.mvPolyAux_31 z i) ∨ y = (κ.mvP4 z D W l').1 / (κ.mvP4 z D W l').2.1 ∨
        ∃ i, y = (κ.evalE2 z i).1 / (κ.evalE2 z i).2.1) → y ∈ P :=
    fun κ hκ y hy h => ⟨hy, Or.inr (Or.inr (Or.inr (Or.inr ⟨κ, hκ, h⟩)))⟩
  have hEtaleCoordinatesEq : {κ : EtaleCoord σ s 𝓛.s r | κ.Regular z W}.Finite :=
    (loc62 σ s 𝓛.s r W).1.subset fun κ hκ => hκ.1
  let ψ := ↥{κ : EtaleCoord σ s 𝓛.s r | κ.Regular z W}
  let hIsIntegralEqSubtype : Fintype ψ := hEtaleCoordinatesEq.fintype
  have hgmem : ∀ κ : ψ, (κ.1.mvP4 z D W l').1 / (κ.1.mvP4 z D W l').2.1 ∈ P := fun κ =>
    hmem κ.1 κ.2 _ (div_ne_zero (prodNeZero_2 (D := D) (l' := l') κ.1 z hx κ.2).1
      (prodNeZero_2 (D := D) (l' := l') κ.1 z hx κ.2).2) (Or.inr (Or.inr (Or.inl rfl)))
  have hSubmodEq_11 : ∀ (κ : ψ) i, (κ.1.evalE2 z i).1 ≠ 0 → (κ.1.evalE2 z i).1 / (κ.1.evalE2 z i).2.1 ∈ P :=
    fun κ i h => hmem κ.1 κ.2 _ (div_ne_zero h (evalEqNeZero_5 κ.1 z hx κ.2 i)) (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))
  let 𝒞 : WittVectorData Φ (Bool × Bool) ψ (LeadCarrier (σ ⊕ Fin r) r' r) :=
    ⟨fun κ => (sym ⟨_, hgmem κ⟩, Pi.single (false, κ.1.real) (κ.1.mvP4 z D W l').2.2.1 +
        Pi.single (true, κ.1.real) (κ.1.mvP4 z D W l').2.2.2),
      fun κ i => if h : (κ.1.evalE2 z i).1 = 0 then none else
        some (sym ⟨_, hSubmodEq_11 κ i h⟩, Pi.single (false, κ.1.real) (κ.1.evalE2 z i).2.2.1 +
          Pi.single (true, κ.1.real) (κ.1.evalE2 z i).2.2.2)⟩
  let 𝒩 : NameKind σ s 𝓛.s r r' Φ ψ := ⟨ε, z.map matA57, span, fun κ => κ.1, 𝒞⟩
  have hz : ∀ (κ : ψ) i, (κ.1.evalE2 z i).1 = 0 → 𝒩.classes.z κ i = none := fun κ i h => dite_eq_left h
  have hz' : ∀ (κ : ψ) i (h : (κ.1.evalE2 z i).1 ≠ 0), 𝒩.classes.z κ i =
      some (sym ⟨_, hSubmodEq_11 κ i h⟩, Pi.single (false, κ.1.real) (κ.1.evalE2 z i).2.2.1 +
        Pi.single (true, κ.1.real) (κ.1.evalE2 z i).2.2.2) := fun κ i h => dite_eq_right h
  have hCardEqStep : 𝒩.name.map (fun o => o.elim 0 v) = arithmeticRelativeForm ε x V A ν :=
    zEq_20 (fun y => (matA57 y).elim 0 v) z submoduleZMod_127
  have hElimEq_2 : MatrixClassesData 𝓛 𝒩 δ g W D l' x V A ν v (Sum.elim co sym) :=
    { size := hsize
      degree := hdegAux
      point := isInt181
      normal := hN.1
      names := hCardEqStep
      named := by
        intro k φ hk
        have hk' : matA57 (evalEqUniv z k) = some φ := (matrixCondEq matA57 z k).symm.trans hk
        by_cases h : evalEqUniv z k ∈ P
        · rw [show matA57 (evalEqUniv z k) = some (sym ⟨_, h⟩) from dite_eq_left h] at hk'
          obtain rfl := Option.some.inj hk'
          exact ⟨.inr _, rfl⟩
        · rw [show matA57 (evalEqUniv z k) = none from dite_eq_right h] at hk'
          cases hk'
      jacobian := ⟨.inr ⟨_, isInt181.hAevalNeZero, Or.inr (Or.inl rfl)⟩, hvAux _⟩
      etale := ⟨.inr ⟨_, matrixNeZero_20 𝓛.c 𝓛.e 𝓛.R _ isInt181.etale, Or.inr (Or.inr (Or.inl rfl))⟩, hvAux _⟩
      span := ⟨.inr ⟨_, matrixNeZero_15 ε x isInt181.ne_zero V A ν span hspanA,
        Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩, hvAux _⟩
      chartShiftCond := fun κ => κ.2.1
      matrixGt := fun κ => ⟨⟨.inr ⟨_, hmem κ.1 κ.2 _ κ.2.2.1.ne_zero (Or.inl rfl)⟩, hvAux _⟩,
        fun i => ⟨.inr ⟨_, hmem κ.1 κ.2 _ (κ.2.2.2 i).ne_zero (Or.inr (Or.inl ⟨i, rfl⟩))⟩, hvAux _⟩⟩
      classes := by
        intro κ
        refine ⟨⟨.inr _, rfl⟩, fun i μ hμ => ?_⟩
        by_cases h : (κ.1.evalE2 z i).1 = 0
        · rw [hz κ i h] at hμ
          cases hμ
        · rw [hz' κ i h] at hμ
          obtain rfl := Option.some.inj hμ
          exact ⟨.inr _, rfl⟩
      addSubgroupAux_4 := by
        intro κ
        have hg := prodNeZero_2 (D := D) (l' := l') κ.1 z hx κ.2
        refine ⟨⟨?_, rfl⟩, fun i => ?_⟩
        · change (κ.1.mvP4 z D W l').2.1 * v (sym ⟨_, hgmem κ⟩) = (κ.1.mvP4 z D W l').1
          rw [hvAux]
          exact mul_div_cancel₀ _ hg.2
        · by_cases h : (κ.1.evalE2 z i).1 = 0
          · rw [hz κ i h]
            exact h
          · rw [hz' κ i h]
            refine ⟨?_, rfl⟩
            change (κ.1.evalE2 z i).2.1 * v (sym ⟨_, hSubmodEq_11 κ i h⟩) = (κ.1.evalE2 z i).1
            rw [hvAux]
            exact mul_div_cancel₀ _ (evalEqNeZero_5 κ.1 z hx κ.2 i) }
  refine ⟨hSym_4, Φ, ψ, rootChainTop, hSubalgebraEqDen, hIsIntegralEqSubtype, 𝓜, evalEqZero_4 countableMvPolynomial, countableMvPolynomial, hMMembership_2 ∘ Sum.inl, 𝒩, ϑ, v, isAdmissibleAux_4 hVal hLeRflEq_5, ?_, hsatAux,
    ?_, ?_, hEvalGtElim, ?_, hCardEqStep, fun κ hκ => ⟨⟨κ, hκ⟩, rfl⟩⟩
  ·
    refine ⟨?_, fun κ j => ⟨?_, fun i μ hμ => ?_⟩⟩
    · have hψ : card ψ ≤ arithmeticVariants_3 (card σ + r) 𝓛.s W := by
        rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
        refine le_trans (Set.ncard_le_ncard ?_ (loc62 σ s 𝓛.s r W).1) (loc62 σ s 𝓛.s r W).2
        exact fun κ hκ => hκ.1
      have hE := cardBound_99 (σ := σ) (r := r) (r' := r') (by omega)
      simp only [Fintype.card_prod, Fintype.card_bool]
      linarith only [hψ, hE, realAux_35, hg₀]
    · exact (natAbsBound_8 _ _ _ _ j).trans ((mvPolyLeCard_3 κ.1 z κ.2.1 hD).trans (hBernoulliEqBernoulli'EqZeroOfOdd.trans hg₀))
    · by_cases h : (κ.1.evalE2 z i).1 = 0
      · rw [hz κ i h] at hμ
        cases hμ
      · rw [hz' κ i h] at hμ
        obtain rfl := Option.some.inj hμ
        exact (natAbsBound_8 _ _ _ _ j).trans ((evalEqLeAdd κ.1 z κ.2.1 i).trans
          ((addBound_183 W D l' (card σ + r)).trans (hBernoulliEqBernoulli'EqZeroOfOdd.trans hg₀)))
  ·
    intro k
    refine (hAddBound_21.2.2 k).trans ?_
    rw [hsum]
    simpa only [add_zero] using addLePow5 (K := G g₀) (K' := G' g) (Y := 0) carrier15 hΛ le_rfl hAbcStatementEq hHgmem_4
  ·
    intro S _ c'' T Θ v' hAevalCondEq hpt'
    obtain ⟨hT, hq', cardAux_136⟩ := hallAux S c'' T Θ v' hAevalCondEq hpt'
    have hbound : 2 * (arithmeticVariants (card σ + r) g W D l' + 1) * (card P * arithmeticVariants_4 (card σ + r) g W D l' + 1) ≤ g₀ :=
      le_trans (by gcongr) coeffAux_53
    exact hFLeM_2 σ γ' hSym_4 Φ ψ P s r r' δ g (arithmeticVariants_4 (card σ + r) g W D l') W D l' 𝓛 𝒩 𝓜 (evalEqZero_4 countableMvPolynomial) c' hMMembership_2 x V A ν
      v num den co sym hVal.1 hcoAux hElimEq_2 (fun f => ⟨hnum f, hden f, hden0Impl f, by rw [hvAux]; exact hnd f⟩)
      S c'' T Θ v' hAevalCondEq hpt' (fun i => congrFun hT i) hq' (fun h hh h0 => cardAux_136 h (boundedDegree hh hbound) h0)
  ·
    intro f
    refine (hSym_5 f).trans ?_
    rw [hsum]
    exact addLePow5 carrier15 hΛ (Finset.sum_nonneg fun l _ => hRkE (x l)) hAbcStatementEq hHgmem_4
end Arithmetic.Variants.TowerComparisons.MatFld
end
end

/- P.M75486 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.MatFld
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.One
open Fintype (card)
namespace EtaleCoordinatesCardCond_2
section Laws
variable {ι : Type} (hB : MvPolyBddDegreeCond)
include hB
/-- 证明 P 满足规模界 g'。 -/ theorem boundedDegree {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : BddDegA g P) (hg : g ≤ g') : BddDegA g' P :=
  (hB ι ι g g' P 0).1 hg h
/-- 证明 (0 : MvPolynomial ι ℤ) 满足规模界 g。 -/ theorem boundedDegreeMvPoly_3 (g : ℕ) : BddDegA g (0 : MvPolynomial ι ℤ) := (hB ι ι g g 0 0).2.1
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeMvPoly (i : ι) : BddDegA 1 (X i : MvPolynomial ι ℤ) := (hB ι ι 1 1 0 0).2.2.1 i
/-- 证明 (m : MvPolynomial ι ℤ) 满足规模界 g。 -/ theorem boundedDegreeMvPoly_19 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : BddDegA g (m : MvPolynomial ι ℤ) := by
  rw [← eq_intCast C m]
  exact (hB ι ι g g 0 0).2.2.2.1 m hm
/-- 证明 (1 : MvPolynomial ι ℤ) 满足规模界 g。 -/ theorem boundedDegreeMvPoly_2 (g : ℕ) : BddDegA g (1 : MvPolynomial ι ℤ) := by
  simpa using boundedDegreeMvPoly_19 hB (g := g) 1 (by simpa using Nat.one_le_two_pow)
/-- 证明 (-P) 满足规模界 g。 -/ theorem boundedDegree_5 {g : ℕ} {P : MvPolynomial ι ℤ} (h : BddDegA g P) : BddDegA g (-P) :=
  (hB ι ι g g P 0).2.2.2.2.1 h
/-- 证明 (P + Q) 满足规模界 (g + 1)。 -/ theorem boundedDegree_6 {g : ℕ} {P Q : MvPolynomial ι ℤ} (hP : BddDegA g P) (hQ : BddDegA g Q) :
    BddDegA (g + 1) (P + Q) :=
  (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ
/-- 证明 (P * Q) 满足规模界 (g + g')。 -/ theorem boundedDegree_3 {g g' : ℕ} {P Q : MvPolynomial ι ℤ} (hP : BddDegA g P) (hQ : BddDegA g' Q) :
    BddDegA (g + g') (P * Q) :=
  (hB ι ι g g' P Q).2.2.2.2.2.2.1 hP hQ
/-- 证明 (P ^ k) 满足规模界 (k * g)。 -/ theorem boundedDegree_4 {g : ℕ} {P : MvPolynomial ι ℤ} (h : BddDegA g P) (k : ℕ) : BddDegA (k * g) (P ^ k) :=
  (hB ι ι g g P 0).2.2.2.2.2.2.2.1 h k
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeLead_2 {κ : Type} {n g : ℕ} (M : Matrix κ (Fin n) (MvPolynomial ι ℤ)) (hM : ∀ l j, BddDegA g (M l j))
    (τ : Fin n → κ) (i : Fin (n + 1)) : BddDegA (n * (g + n)) (lead M τ i) := by
  have h := (hB ι (Fin i) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)) fun _ _ => hM _ _
  rw [Fintype.card_fin] at h
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.is_lt
  exact boundedDegree hB h (Nat.mul_le_mul hi (Nat.add_le_add_left hi g))
end Laws
variable {σ : Type} [DecidableEq σ] {s s' r r' W : ℕ} (hB : MvPolyBddDegreeCond)
include hB
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeForms (κ : EtaleCoord σ s s' r) (hL : κ.ShiftCond W) (l : σ ⊕ Fin r) (c : Fin (s + r)) :
    BddDegA (W + 2) (κ.fmA (mvPolyAux_83 (σ ⊕ Fin r) s s' r') l c) := by
  have hcol : ∀ l, BddDegA 1 (Fin.append ((mvPolyAux_83 (σ ⊕ Fin r) s s' r').V l)
      (fun j => if l = .inr j then (1 : MvPolynomial (ArHyperbolicCarrier (σ ⊕ Fin r) s s' r') ℤ) else 0) c) := by
    intro l
    induction c using Fin.addCases with
    | left a => rw [Fin.append_left]; exact boundedDegreeMvPoly hB _
    | right j =>
      rw [Fin.append_right]
      split_ifs
      · exact boundedDegreeMvPoly_2 hB 1
      · exact boundedDegreeMvPoly_3 hB 1
  have he : ∀ l, BddDegA W ((κ.e l : ℤ) : MvPolynomial (ArHyperbolicCarrier (σ ⊕ Fin r) s s' r') ℤ) := fun l =>
    boundedDegreeMvPoly_19 hB _ ((hL.1 l).trans Nat.lt_two_pow_self.le)
  simp only [EtaleCoord.fmA]
  split_ifs
  · rw [sub_eq_add_neg]
    exact boundedDegree_6 hB (boundedDegree_3 hB (he _) (hcol _)) (boundedDegree_5 hB (boundedDegree_3 hB (he _) (hcol _)))
  · exact boundedDegree hB (hcol l) (by omega)
/-- 逐一检验参数所需的条件。 -/ theorem boundedDegreeMvPoly_32 (κ : EtaleCoord σ s s' r) (hL : κ.ShiftCond W) :
    (∀ i, BddDegA ((s + r) * (W + 2 + (s + r))) (κ.mvPolyAux_31 (mvPolyAux_83 (σ ⊕ Fin r) s s' r') i)) ∧
    ∀ i l, BddDegA ((s + r) * (W + 2 + (s + r))) (adjugateEqPerm (κ.fmA (mvPolyAux_83 (σ ⊕ Fin r) s s' r')) κ.τ i l) :=
  ⟨fun i => boundedDegreeLead_2 hB _ (boundedDegreeForms hB κ hL) _ i,
    fun i _ => boundedDegreeLead_2 hB _ (boundedDegreeForms hB κ hL) _ i.succ⟩
omit [DecidableEq σ] in
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegree_48 (κ : EtaleCoord σ s s' r) :
    BddDegA (s' * (1 + s')) (κ.algMap (mvPolyAux_83 (σ ⊕ Fin r) s s' r')) := by
  have h := (hB (ArHyperbolicCarrier (σ ⊕ Fin r) s s' r') (Fin s') 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i j => (mvPolyAux_83 (σ ⊕ Fin r) s s' r').A (κ.B i) j) fun _ _ => boundedDegreeMvPoly hB _
  rwa [Fintype.card_fin] at h
omit [DecidableEq σ] in
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeGtSnoc (κ : EtaleCoord σ s s' r) (a : Fin r') (l : σ ⊕ Fin r) :
    BddDegA ((s' + 1) * (1 + (s' + 1))) (lead (Matrix.of fun l' => Fin.snoc (α := fun _ => MvPolynomial
      (ArHyperbolicCarrier (σ ⊕ Fin r) s s' r') ℤ) ((mvPolyAux_83 (σ ⊕ Fin r) s s' r').A l')
        ((mvPolyAux_83 (σ ⊕ Fin r) s s' r').ν l' a)) (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l) (Fin.last _)) := by
  refine boundedDegreeLead_2 hB _ (fun l' j => ?_) _ _
  induction j using Fin.lastCases with
  | last => simp only [Matrix.of_apply, Fin.snoc_last]; exact boundedDegreeMvPoly hB _
  | cast j => simp only [Matrix.of_apply, Fin.snoc_castSucc]; exact boundedDegreeMvPoly hB _
/-- 证明关于 sqrtBd 的条件。 -/ theorem sqrtBd [Fintype σ] (κ : EtaleCoord σ s s' r) (D l' : ℕ) (hs : s' ≤ s + r) (hN : card (σ ⊕ Fin r) = s + r)
    (hL : κ.ShiftCond W) :
    let z := mvPolyAux_83 (σ ⊕ Fin r) s s' r'
    let b := arithmeticAbelianHeights_6 (s + r) W D l'
    (∀ i, BddDegA b (κ.mvPolyAux_31 z i)) ∧ BddDegA b (κ.algMap z) ∧
      (∀ i, BddDegA b (κ.evalE2 z i).1 ∧ BddDegA b (κ.evalE2 z i).2.1) ∧
      BddDegA b (κ.mvP4 z D W l').1 ∧ BddDegA b (κ.mvP4 z D W l').2.1 := by
  intro z b
  set N := s + r with hXEq_2
  have hQ : (N + 2) * (W + N + 2) ≤ b := Nat.le_mul_of_pos_right _ (by omega)
  have hP : N * (W + 2 + N) ≤ b := le_trans (Nat.mul_le_mul (by omega) (by omega)) hQ
  have h1 : 1 ≤ b := le_trans (by nlinarith) hQ
  have hbase : s' * (1 + s') ≤ b := le_trans (Nat.mul_le_mul hs (by omega)) hP
  have hAddEqBy_10 : W + (s' + 1) * (1 + (s' + 1)) ≤ b := by
    have : (s' + 1) * (1 + (s' + 1)) ≤ (N + 2) * (N + 2) := Nat.mul_le_mul (by omega) (by omega)
    exact le_trans (by nlinarith) hQ
  have hRealEqTrue : N + N * (W + 2 + N) ≤ b := le_trans (by nlinarith) hQ
  have hSphereMem : D * (N * 1) + l' * (N * (W + 2 + N)) ≤ b := by
    have h2 : N * (W + 2 + N) ≤ (N + 2) * (W + N + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : N * 1 ≤ (N + 2) * (W + N + 2) := by nlinarith
    have hb : b = (N + 2) * (W + N + 2) * (D + l' + 2) := rfl
    rw [hb]
    nlinarith [Nat.mul_le_mul_left D h3, Nat.mul_le_mul_left l' h2]
  have hden : l' * (N * (W + 2 + N)) ≤ b := le_trans (by omega) hSphereMem
  obtain ⟨sumApply, hminAux⟩ := boundedDegreeMvPoly_32 (r' := r') hB κ hL
  have honeA : BddDegA b (1 : MvPolynomial (ArHyperbolicCarrier (σ ⊕ Fin r) s s' r') ℤ) := boundedDegreeMvPoly_2 hB b
  have hx : ∀ l, BddDegA b (z.x l) := fun l => boundedDegree hB (boundedDegreeMvPoly hB _) h1
  refine ⟨fun i => boundedDegree hB (sumApply i) hP, boundedDegree hB (boundedDegree_48 hB κ) hbase, fun i => ?_, ?_, ?_⟩
  · rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | _ | j
    · exact ⟨honeA, honeA⟩
    · exact ⟨hx l, honeA⟩
    · exact ⟨honeA, hx l⟩
    · exact ⟨boundedDegreeMvPoly_3 hB b, honeA⟩
    · refine ⟨?_, boundedDegree hB (sumApply _) hP⟩
      dsimp only [EtaleCoord.evalE2]
      split_ifs
      · exact boundedDegree hB (hminAux _ _) hP
      · exact boundedDegreeMvPoly_3 hB b
    · refine ⟨boundedDegree hB (boundedDegree_3 hB (g := W) ?_ (boundedDegreeGtSnoc hB κ a l)) hAddEqBy_10,
        boundedDegree hB (boundedDegree_48 hB κ) hbase⟩
      split_ifs
      · exact boundedDegreeMvPoly_19 hB _ ((hL.1 _).trans Nat.lt_two_pow_self.le)
      · exact boundedDegreeMvPoly_2 hB W
    · refine ⟨?_, boundedDegree hB (sumApply _) hP⟩
      dsimp only [EtaleCoord.evalE2]
      split_ifs
      · exact boundedDegreeMvPoly_3 hB b
      · exact boundedDegree hB (hminAux _ _) hP
    · exact ⟨honeA, honeA⟩
    · refine ⟨boundedDegree hB (sumApply _) hP, boundedDegree hB (boundedDegree_3 hB (g := N) ?_ (sumApply _)) hRealEqTrue⟩
      split_ifs
      · have h := boundedDegreeMvPoly_19 hB (ι := ArHyperbolicCarrier (σ ⊕ Fin r) s s' r') (g := N) (2 ^ N) (by simp)
        push_cast at h
        exact h
      · exact boundedDegreeMvPoly_2 hB N
  · have hprodA := ((hB (ArHyperbolicCarrier (σ ⊕ Fin r) s s' r') (σ ⊕ Fin r) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ (fun l => z.x l) fun l _ => boundedDegreeMvPoly hB _).2
    rw [Finset.card_univ, hN] at hprodA
    exact boundedDegree hB (boundedDegree_3 hB (boundedDegree_4 hB hprodA D) (boundedDegree_4 hB (sumApply _) l')) hSphereMem
  · exact boundedDegree hB (boundedDegree_4 hB (sumApply _) l') hden
end EtaleCoordinatesCardCond_2
/-- 证明条件 EtaleCoordinatesCardCond_2。 -/ theorem cardCardCongr : EtaleCoordinatesCardCond_2 := by
  intro hB σ _ _ s s' r r' D W l' κ hs hL
  have hN : card (σ ⊕ Fin r) = s + r := by
    simpa using (Fintype.card_congr κ.τ).symm
  have hN' : card σ + r = s + r := by simpa using hN
  rw [hN']
  exact EtaleCoordinatesCardCond_2.sqrtBd hB κ D l' (by omega) hN hL
end Arithmetic.Variants.TowerComparisons.MatFld
end
end

/- P.M28502 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.MatFld
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.One
open Fintype (card)
namespace MatrixCond_12
/-- 证明 P 满足规模界 g'。 -/ private theorem boundedDegree (hB : MvPolyBddDegreeCond) {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : g ≤ g')
    (hP : BddDegA g P) : BddDegA g' P :=
  (hB τ τ g g' P P).1 h hP
/-- 证明总次数与系数绝对值之和的界。 -/ private theorem boundedDegreeMvPoly (hB : MvPolyBddDegreeCond) {τ : Type} (i : τ) : BddDegA 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ τ 0 0 0 0).2.2.1 i
/-- 证明 (1 : MvPolynomial τ ℤ) 满足规模界 g。 -/ private theorem boundedDegreeMvPoly_2 (hB : MvPolyBddDegreeCond) {τ : Type} (g : ℕ) : BddDegA g (1 : MvPolynomial τ ℤ) := by
  have h := (hB τ τ g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  rwa [C_1] at h
/-- 证明 (0 : MvPolynomial τ ℤ) 满足规模界 g。 -/ private theorem boundedDegreeMvPoly_3 (hB : MvPolyBddDegreeCond) {τ : Type} (g : ℕ) : BddDegA g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1
/-- 证明 evalEqUniv (z.map f) k = f (evalEqUniv z k)。 -/ private theorem matrixCondEq {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : PrimeSubfieldCond ι s s' r' S)
    (k : ArHyperbolicCarrier ι s s' r') : evalEqUniv (z.map f) k = f (evalEqUniv z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl
/-- 化简左端为 z。 -/ private theorem aevalAux_14 {ι S : Type} [CommRing S] {s s' r' : ℕ} (z : PrimeSubfieldCond ι s s' r' S) :
    (mvPolyAux_83 ι s s' r').map (aeval (R := ℤ) (evalEqUniv z)).toRingHom = z := by
  cases z
  simp [PrimeSubfieldCond.map, mvPolyAux_83, evalEqUniv]
/-- 证明所列各项多项式取值条件。 -/ private theorem aevalEq_143 (hN : EtaleCoordinatesEvalEq) {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ}
    (κ : EtaleCoord σ s s' r) {R : Type} [CommRing R] (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' R) (D W l' : ℕ) :
    (∀ i, κ.mvPolyAux_31 z i = aeval (evalEqUniv z) (κ.mvPolyAux_31 (mvPolyAux_83 (σ ⊕ Fin r) s s' r') i)) ∧
      κ.algMap z = aeval (evalEqUniv z) (κ.algMap (mvPolyAux_83 (σ ⊕ Fin r) s s' r')) ∧
      (∀ i, κ.evalE2 z i = Prod.map (aeval (evalEqUniv z)) (Prod.map (aeval (evalEqUniv z)) id)
        (κ.evalE2 (mvPolyAux_83 (σ ⊕ Fin r) s s' r') i)) ∧
      κ.mvP4 z D W l' = Prod.map (aeval (evalEqUniv z)) (Prod.map (aeval (evalEqUniv z)) id)
        (κ.mvP4 (mvPolyAux_83 (σ ⊕ Fin r) s s' r') D W l') := by
  have h := hN σ s s' r r' D W l' κ _ R (aeval (R := ℤ) (evalEqUniv z)).toRingHom (mvPolyAux_83 (σ ⊕ Fin r) s s' r')
  rw [aevalAux_14] at h
  exact h
open scoped Classical in
/-- 区分条件成立与否，分段定义 mvPolyAux_338。 -/ def mvPolyAux_338 {ι Φ Ξ γ : Type} {s s' r' : ℕ} (name : PrimeSubfieldCond ι s s' r' (Option Φ)) (nm : Ξ → Φ)
    (k : ArHyperbolicCarrier ι s s' r') : MvPolynomial (γ ⊕ Ξ) ℤ :=
  if h : ∃ p, evalEqUniv name k = some (nm p) then X (.inr h.choose) else 0
/-- 证明总次数与系数绝对值之和的界。 -/ private theorem boundedDegreeMvPoly_29 (hB : MvPolyBddDegreeCond) {ι Φ Ξ γ : Type} {s s' r' : ℕ}
    (name : PrimeSubfieldCond ι s s' r' (Option Φ)) (nm : Ξ → Φ) (k : ArHyperbolicCarrier ι s s' r') :
    BddDegA 1 (mvPolyAux_338 (γ := γ) name nm k) := by
  unfold mvPolyAux_338
  split_ifs
  exacts [boundedDegreeMvPoly hB _, boundedDegreeMvPoly_3 hB 1]
/-- 给出代入值的等价表达式。 -/ private theorem aevalEqName {ι Φ Ξ γ R : Type} [CommRing R] {s s' r' : ℕ} (name : PrimeSubfieldCond ι s s' r' (Option Φ))
    (nm : Ξ → Φ) (hRangeMembership_2 : ∀ k φ, evalEqUniv name k = some φ → φ ∈ Set.range nm) (d : γ → R) (u : Φ → R)
    (k : ArHyperbolicCarrier ι s s' r') :
    aeval (Sum.elim d (u ∘ nm)) (mvPolyAux_338 name nm k) = evalEqUniv (name.map fun o => o.elim 0 u) k := by
  rw [matrixCondEq]
  unfold mvPolyAux_338
  split_ifs with h
  · rw [aeval_X]
    exact (congrArg (fun o => Option.elim o 0 u) h.choose_spec).symm
  · cases hk : evalEqUniv name k with
    | none => simp
    | some φ =>
      obtain ⟨p, rfl⟩ := hRangeMembership_2 k φ hk
      exact absurd ⟨p, hk⟩ h
variable {sm25 γ Ξ S : Type} [CommRing S]
/-- 证明 aeval y (aeval θ P) = aeval e P。 -/ private theorem aevalEq_15 {R : Type} [CommRing R] (θ : sm25 → MvPolynomial (γ ⊕ Ξ) ℤ) (y : γ ⊕ Ξ → R)
    (e : sm25 → R) (h : ∀ k, aeval y (θ k) = e k) (P : MvPolynomial sm25 ℤ) : aeval y (aeval θ P) = aeval e P := by
  rw [show aeval θ P = bind₁ θ P from rfl, aeval_bind₁]
  exact congrArg (aeval · P) (funext h)
/-- 化简左端为 aeval vAddRingChar P。 -/ private theorem transfer (hB : MvPolyBddDegreeCond) {b G : ℕ} (hG : 2 * b + 2 ≤ G) {θ : sm25 → MvPolynomial (γ ⊕ Ξ) ℤ}
    (hθ : ∀ k, BddDegA 1 (θ k)) {y : γ ⊕ Ξ → ℚ} {w : γ ⊕ Ξ → S} (cardAux_136 : MvPolyBddDegreeCond_3 G y w) {eyA : sm25 → ℚ}
    {vAddRingChar : sm25 → S} (hy : ∀ k, aeval y (θ k) = eyA k) (hw : ∀ k, aeval w (θ k) = vAddRingChar k) {P Q : MvPolynomial sm25 ℤ}
    (hP : BddDegA b P) (hQ : BddDegA b Q) (o : Option Ξ) (h : aeval eyA Q * o.elim 1 (y ∘ .inr) = aeval eyA P) :
    aeval vAddRingChar Q * o.elim 1 (w ∘ .inr) = aeval vAddRingChar P := by
  have hP' := (hB sm25 (γ ⊕ Ξ) b 1 P P).2.2.2.2.2.2.2.2.2.2.2.1 hP θ hθ
  have hQ' := (hB sm25 (γ ⊕ Ξ) b 1 Q Q).2.2.2.2.2.2.2.2.2.2.2.1 hQ θ hθ
  have ho : BddDegA 1 (o.elim 1 (X ∘ .inr) : MvPolynomial (γ ⊕ Ξ) ℤ) := by
    cases o
    exacts [boundedDegreeMvPoly_2 hB 1, boundedDegreeMvPoly hB _]
  have hE : BddDegA G (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) := by
    have hm := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ Q) (o.elim 1 (X ∘ .inr))).2.2.2.2.2.2.1 hQ' ho
    have hn := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ P) 0).2.2.2.2.1 hP'
    have hs := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1 + 1) 1 _ _).2.2.2.2.2.1 hm
      (boundedDegree hB (Nat.le_succ _) hn)
    exact boundedDegree hB (by omega) hs
  have htRank : ∀ {R : Type} [CommRing R] (u : γ ⊕ Ξ → R) (e : sm25 → R), (∀ k, aeval u (θ k) = e k) →
      aeval u (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) = aeval e Q * o.elim 1 (u ∘ .inr) - aeval e P := by
    intro R _ u e he
    rw [map_add, map_neg, map_mul, aevalEq_15 θ u e he, aevalEq_15 θ u e he, ← sub_eq_add_neg]
    cases o <;> simp
  have h0 := cardAux_136 _ hE (by rw [htRank y eyA hy, h, sub_self])
  rwa [htRank w vAddRingChar hw, sub_eq_zero] at h0
/-- 证明条件 IdealSpanCond。 -/ private theorem aevalAux_11 (hB : MvPolyBddDegreeCond) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : sm25 → MvPolynomial (γ ⊕ Ξ) ℤ} (hθ : ∀ k, BddDegA 1 (θ k)) {y : γ ⊕ Ξ → ℚ} {w : γ ⊕ Ξ → S}
    (cardAux_136 : MvPolyBddDegreeCond_3 G y w) {eyA : sm25 → ℚ} {vAddRingChar : sm25 → S} (hy : ∀ k, aeval y (θ k) = eyA k)
    (hw : ∀ k, aeval w (θ k) = vAddRingChar k) {Φ : Type} {q : Φ → ℚ} {v : Φ → S} {nm : Ξ → Φ}
    (hq : ∀ p, y (.inr p) = q (nm p)) (hvAux : ∀ p, w (.inr p) = v (nm p)) (optionLeft2 : Bool)
    (μ : Option (Φ × (Bool × Bool → ℤ))) (hμ : ∀ m, μ = some m → m.1 ∈ Set.range nm)
    (Y : MvPolynomial sm25 ℤ × MvPolynomial sm25 ℤ × ℤ × ℤ) (h₁ : BddDegA b Y.1) (h₂ : BddDegA b Y.2.1)
    (h : IdealSpanCond q optionLeft2 μ (Prod.map (aeval eyA) (Prod.map (aeval eyA) id) Y)) :
    IdealSpanCond v optionLeft2 μ (Prod.map (aeval vAddRingChar) (Prod.map (aeval vAddRingChar) id) Y) := by
  cases μ with
  | none =>
    have h' : aeval eyA Y.1 = 0 := h
    have := transfer hB hG hθ cardAux_136 hy hw h₁ (boundedDegreeMvPoly_3 hB b) none (by rw [map_zero, zero_mul, h'])
    show aeval vAddRingChar Y.1 = 0
    rw [← this, map_zero, zero_mul]
  | some m =>
    obtain ⟨p, hp⟩ := hμ m rfl
    obtain ⟨hd, he⟩ := h
    refine ⟨?_, he⟩
    have := transfer hB hG hθ cardAux_136 hy hw h₁ h₂ (some p)
      (by show aeval eyA Y.2.1 * y (.inr p) = _; rw [hq, hp]; exact hd)
    change aeval vAddRingChar Y.2.1 * w (.inr p) = aeval vAddRingChar Y.1 at this
    rwa [hvAux, hp] at this
end MatrixCond_12
open MatrixCond_12 in
/-- 证明条件 MatrixCond_12。 -/ theorem hunitCard : MatrixCond_12 := by
  intro hB hN σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 𝒩 x V A ν q nm c v elimSym_2 cardAux_136 hunit z f
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hl := elimSym_2.chartShiftCond f
  obtain ⟨sumApply, hbase, hNormLeX, hSphereMem⟩ := cardCardCongr hB σ s 𝓛.s r r' D W l' (𝒩.chartA f) hs hl
  have hG : 2 * arithmeticAbelianHeights_6 (card σ + r) W D l' + 2 ≤ arithmeticVariants (card σ + r) g W D l' := by
    unfold arithmeticVariants
    omega
  have hθ := boundedDegreeMvPoly_29 (γ := 𝓛.γ) hB 𝒩.name nm
  have hy := aevalEqName 𝒩.name nm elimSym_2.named 𝓛.c q
  rw [elimSym_2.names] at hy
  have hw := aevalEqName 𝒩.name nm elimSym_2.named c v
  obtain ⟨hAevalEqChart_5, hAevalEqChart_8, hAevalEqChart_7, hAevalEqChart_3⟩ := aevalEq_143 hN (𝒩.chartA f) (arithmeticRelativeForm 𝒩.ε x V A ν) D W l'
  obtain ⟨hAevalEqChart, hAevalEqChart_6, hAevalEqChart_4, hAevalEqChart_2⟩ := aevalEq_143 hN (𝒩.chartA f) z D W l'
  have unit : ∀ P, BddDegA (arithmeticAbelianHeights_6 (card σ + r) W D l') P → ∀ p,
      q (nm p) = aeval (evalEqUniv (arithmeticRelativeForm 𝒩.ε x V A ν)) P → IsUnit (aeval (evalEqUniv z) P) := by
    intro P hP p hp
    have := transfer hB hG hθ cardAux_136 hy hw hP (boundedDegreeMvPoly_2 hB _) (some p) (by rw [map_one, one_mul]; exact hp)
    rw [map_one, one_mul] at this
    rw [← this]
    exact hunit _
  refine ⟨⟨hl, ?_, fun i => ?_⟩, ?_, fun i => ?_⟩
  · obtain ⟨p, hp⟩ := (elimSym_2.matrixGt f).1
    rw [hAevalEqChart_6]
    exact unit _ hbase p (hp.trans hAevalEqChart_8)
  · obtain ⟨p, hp⟩ := (elimSym_2.matrixGt f).2 i
    rw [hAevalEqChart]
    exact unit _ (sumApply i) p (hp.trans (hAevalEqChart_5 i))
  · have h := (elimSym_2.addSubgroupAux_4 f).1
    rw [hAevalEqChart_3] at h
    rw [hAevalEqChart_2]
    exact aevalAux_11 hB hG hθ cardAux_136 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl) (fun _ => rfl) _ _
      (fun m hm => by cases hm; exact (elimSym_2.classes f).1) _ hSphereMem.1 hSphereMem.2 h
  · have h := (elimSym_2.addSubgroupAux_4 f).2 i
    rw [hAevalEqChart_7] at h
    rw [hAevalEqChart_4]
    exact aevalAux_11 hB hG hθ cardAux_136 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl) (fun _ => rfl) _ _
      ((elimSym_2.classes f).2 i) _ (hNormLeX i).1 (hNormLeX i).2 h
end Arithmetic.Variants.TowerComparisons.MatFld
end
end

/- P.M17395 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.MatFld
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.One
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
namespace MatrixCond_10
/-- 证明 P 满足规模界 g'。 -/ theorem boundedDegree (hB : MvPolyBddDegreeCond) {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : g ≤ g')
    (hP : BddDegA g P) : BddDegA g' P := (hB ι ι g g' P P).1 h hP
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeMvPoly (hB : MvPolyBddDegreeCond) {ι : Type} (i : ι) : BddDegA 1 (X i : MvPolynomial ι ℤ) :=
  (hB ι ι 0 0 0 0).2.2.1 i
/-- 证明 (0 : MvPolynomial ι ℤ) 满足规模界 g。 -/ theorem boundedDegreeMvPoly_3 (hB : MvPolyBddDegreeCond) {ι : Type} (g : ℕ) : BddDegA g (0 : MvPolynomial ι ℤ) :=
  (hB ι ι g g 0 0).2.1
/-- 证明 (1 : MvPolynomial ι ℤ) 满足规模界 g。 -/ theorem boundedDegreeMvPoly_2 (hB : MvPolyBddDegreeCond) {ι : Type} (g : ℕ) : BddDegA g (1 : MvPolynomial ι ℤ) := by
  simpa using (hB ι ι g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
/-- 证明 (-P) 满足规模界 g。 -/ theorem boundedDegree_5 (hB : MvPolyBddDegreeCond) {ι : Type} {g : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA g P) :
    BddDegA g (-P) := (hB ι ι g g P P).2.2.2.2.1 hP
/-- 证明 (P + Q) 满足规模界 (g + 1)。 -/ theorem boundedDegree_6 (hB : MvPolyBddDegreeCond) {ι : Type} {g : ℕ} {P Q : MvPolynomial ι ℤ} (hP : BddDegA g P)
    (hQ : BddDegA g Q) : BddDegA (g + 1) (P + Q) := (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ
/-- 证明 (pderiv i P) 满足规模界 (2 * g)。 -/ theorem boundedDegreeMvPoly_5 (hB : MvPolyBddDegreeCond) {ι : Type} [DecidableEq ι] {g : ℕ} {P : MvPolynomial ι ℤ}
    (hP : BddDegA g P) (i : ι) : BddDegA (2 * g) (pderiv i P) := by
  convert (hB ι ι g g P P).2.2.2.2.2.2.2.2.1 hP i
/-- 证明 (rename f P) 满足规模界 g。 -/ theorem boundedDegreeRename (hB : MvPolyBddDegreeCond) {ι τ : Type} {g : ℕ} {P : MvPolynomial ι ℤ} (f : ι → τ)
    (hP : BddDegA g P) : BddDegA g (rename f P) := (hB ι τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeCard (hB : MvPolyBddDegreeCond) {ι τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial ι ℤ)) (h : ∀ i j, BddDegA g (M i j)) :
    BddDegA (card τ * (g + card τ)) M.det := (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeSumAlgEquiv_2 (hB : MvPolyBddDegreeCond) {ι τ : Type} {g : ℕ} (R : MvPolynomial (ι ⊕ τ) ℤ) (hR : BddDegA g R)
    (a : ι →₀ ℕ) : BddDegA g ((sumAlgEquiv ℤ ι τ R).coeff a) := (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR a
/-- 证明 g ≤ arithmeticVariants N g W D l'。 -/ theorem addBound_62 {N g W D l' : ℕ} : g ≤ arithmeticVariants N g W D l' := by
  unfold arithmeticVariants arithmeticVariants_2
  have : g ≤ (N + 1) * (2 * g + N + 2) := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  omega
/-- 估计 a * (2 * g + a) + 2 的上界。 -/ theorem addBound_185 {N g W D l' a : ℕ} (ha : a ≤ N) : a * (2 * g + a) + 2 ≤ arithmeticVariants N g W D l' := by
  unfold arithmeticVariants arithmeticVariants_2
  have : a * (2 * g + a) ≤ (N + 1) * (2 * g + N + 2) := Nat.mul_le_mul (by omega) (by omega)
  omega
/-- 给出 derivationAux_2 c y P 的等价表达式。 -/ theorem derivationEqAeval {γ ι S : Type} [CommRing S] (c : γ → S) (y : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationAux_2 c y P = aeval (Sum.elim c y) P := by
  simp [derivationAux_2, aeval_def, algebraMap_int_eq]
/-- 化简左端为 derivationAux_2 a (b ∘ pt) P。 -/ theorem aevalElim_3 {γ ι Ξ S : Type} [CommRing S] (pt : ι → Ξ) (a : γ → S) (b : Ξ → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval (Sum.elim a b) (rename (Sum.map id pt) P) = derivationAux_2 a (b ∘ pt) P := by
  have h : Sum.elim a b ∘ Sum.map id pt = Sum.elim a (b ∘ pt) := by
    funext k
    cases k <;> rfl
  rw [aeval_rename, derivationEqAeval, h]
/-- 证明 derivationAux_2 c (v ∘ pt) P = 0。 -/ theorem transfer {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : MvPolyBddDegreeCond) {G : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S} (hI : MvPolyBddDegreeCond_3 G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : BddDegA G P) (h0 : derivationAux_2 c₀ (q ∘ pt) P = 0) :
    derivationAux_2 c (v ∘ pt) P = 0 := by
  rw [← aevalElim_3]
  exact hI _ (boundedDegreeRename hB _ hP) (by rw [aevalElim_3]; exact h0)
/-- 证明 derivationAux_2 c (v ∘ pt) P = v p。 -/ theorem derivationEq_19 {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : MvPolyBddDegreeCond) {G B : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S} (hI : MvPolyBddDegreeCond_3 G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : BddDegA B P) (hbasisApply : B + 2 ≤ G) (p : Ξ)
    (hp : q p = derivationAux_2 c₀ (q ∘ pt) P) : derivationAux_2 c (v ∘ pt) P = v p := by
  have hb : BddDegA (B + 1) (rename (Sum.map id pt) P) :=
    boundedDegreeRename hB _ (boundedDegree hB (by omega) hP)
  have hX : BddDegA (B + 1) (-X (Sum.inr p) : MvPolynomial (γ ⊕ Ξ) ℤ) :=
    boundedDegree_5 hB (boundedDegree hB (by omega) (boundedDegreeMvPoly hB _))
  have h := hI _ (boundedDegree hB hbasisApply (boundedDegree_6 hB hb hX)) (by
    rw [map_add, map_neg, aevalElim_3, aeval_X, Sum.elim_inr, ← hp, add_neg_cancel])
  rw [map_add, map_neg, aevalElim_3, aeval_X, Sum.elim_inr, add_neg_eq_zero] at h
  exact h
/-- 给出 subst c P 的等价表达式。 -/ theorem aevalEq_76 {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ) :
    subst c P = map (aeval c).toRingHom (sumAlgEquiv ℤ τ γ (rename Sum.swap P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
/-- 给出 (subst c P).coeff m 的等价表达式。 -/ theorem coeffEqAeval_2 {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ) (m : τ →₀ ℕ) :
    (subst c P).coeff m = aeval c ((sumAlgEquiv ℤ τ γ (rename Sum.swap P)).coeff m) := by
  rw [aevalEq_76, coeff_map]
  rfl
/-- 证明 eval y (subst c P) = derivationAux_2 c y P。 -/ theorem mvPolyEq_31 {γ τ S : Type} [CommRing S] (c : γ → S) (y : τ → S) (P : MvPolynomial (γ ⊕ τ) ℤ) :
    eval y (subst c P) = derivationAux_2 c y P := by
  rw [derivationEqAeval]
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp
/-- 给出 pderiv j (subst c P) 的等价表达式。 -/ theorem pderivEqAeval_2 {γ τ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq τ] (c : γ → S) (j : τ)
    (P : MvPolynomial (γ ⊕ τ) ℤ) : pderiv j (subst c P) = subst c (pderiv (Sum.inr j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul, pderiv_mul, map_add] at *
    rw [hp]
    rcases k with a | b
    · simp [pderiv_X]
    · by_cases hb : b = j
      · subst hb; simp [pderiv_X]
      · simp [pderiv_X, hb]
/-- 将左端的代入值写成右端的行列式。 -/ theorem evalEqDerivation_4 {γ σ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq σ] {r : ℕ} (c : γ → S)
    (ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ) (y : σ ⊕ Fin r → S) :
    eval y (matrixDependent fun i => subst c (ρ i)) =
      derivationAux_2 c y (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
  have h : (matrixDependent fun i => subst c (ρ i)) =
      subst c (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
    rw [matrixDependent, show subst c (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det =
      (aeval (Sum.elim (fun k => C (c k)) X) : MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ →ₐ[ℤ] MvPolynomial (σ ⊕ Fin r) S).toRingHom
        (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det from rfl, RingHom.map_det]
    congr 1
    funext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact pderivEqAeval_2 c (Sum.inr j) (ρ i)
  rw [h, mvPolyEq_31]
/-- 给出行列式的等价表达式。 -/ theorem derivationEqMatrix {γ σ S : Type} [CommRing S] [Fintype σ] [DecidableEq σ] [DecidableEq γ] (E : Finset σ)
    (R : σ → MvPolynomial (γ ⊕ σ) ℤ) (c : γ → S) (y : σ → S) :
    derivationAux_2 c y (Matrix.of fun i j => if i ∈ E then (if i = j then 1 else 0) else pderiv (Sum.inr j) (R i)).det =
      (Matrix.of fun i j => if i ∈ E then (if i = j then 1 else 0) else derivationAux_2 c y (pderiv (Sum.inr j) (R i))).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp
/-- 选取 p 使 𝒩.name.x l = some (nm p)。 -/ theorem nonempbin {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' δ g W D l' : ℕ} {𝓛 : IsAlgClosedCharZeroCond_2 σ r}
    {𝒩 : NameKind σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ} {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ} {q : Φ → ℚ} {nm : Ξ → Φ}
    (h : MatrixClassesData 𝓛 𝒩 δ g W D l' x V A ν q nm) (l : σ ⊕ Fin r) : ∃ p, 𝒩.name.x l = some (nm p) := by
  have hl : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg PrimeSubfieldCond.x h.names) l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hl
    exact absurd hl.symm (h.point.ne_zero l)
  | some φ =>
    obtain ⟨p, rfl⟩ := h.named (.inl l) φ hn
    exact ⟨p, rfl⟩
end MatrixCond_10
open MatrixCond_10 in
/-- 证明条件 MatrixCond_10。 -/ theorem nameEqName : MatrixCond_10 := by
  intro hB σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 𝒩 x V A ν q nm c T v h hI hvAux hT z
  classical
  choose pt hptAux using nonempbin h
  have hx : x = (q ∘ nm) ∘ pt := funext fun l => by
    have hl : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg PrimeSubfieldCond.x h.names) l
    rw [hptAux l] at hl
    exact hl.symm
  have hz : z.x = (v ∘ nm) ∘ pt := funext fun l => by
    show (𝒩.name.x l).elim 0 v = _
    rw [hptAux l]
    rfl
  have hG : g ≤ arithmeticVariants (card σ + r) g W D l' := addBound_62
  refine ⟨fun l => ?_, hT, fun i => ⟨?_, ?_⟩, ?_, fun i hi => ?_, ?_⟩
  · rw [hz]
    exact hvAux _
  · rw [hz]
    exact transfer hB hI pt _ (boundedDegree hB hG (h.size.2.2 i)) (by rw [← hx]; exact h.point.zero i)
  · apply Finset.sup_le
    intro m hm
    by_contra hlt
    have e₀ := coeffEqAeval_2 𝓛.c (𝓛.ρ i) m
    have e₁ := coeffEqAeval_2 c (𝓛.ρ i) m
    have h0 : aeval 𝓛.c ((sumAlgEquiv ℤ (σ ⊕ Fin r) 𝓛.γ (rename Sum.swap (𝓛.ρ i))).coeff m) = 0 := by
      rw [← e₀]
      by_contra hNeA
      exact hlt (le_trans (le_totalDegree (mem_support_iff.2 hNeA)) (h.degree i))
    have hQ := boundedDegreeSumAlgEquiv_2 hB _ (boundedDegreeRename hB Sum.swap (h.size.2.2 i)) m
    have h1 := hI (rename Sum.inl _) (boundedDegree hB hG (boundedDegreeRename hB Sum.inl hQ))
      (by rw [aeval_rename, Sum.elim_comp_inl]; exact h0)
    rw [aeval_rename, Sum.elim_comp_inl, ← e₁] at h1
    exact mem_support_iff.1 hm h1
  · obtain ⟨p, hp⟩ := h.jacobian
    have hJA := boundedDegreeCard hB (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (𝓛.ρ i))
      (fun i _ => boundedDegreeMvPoly_5 hB (h.size.2.2 i) _)
    rw [Fintype.card_fin] at hJA
    rw [evalEqDerivation_4, hz, derivationEq_19 hB hI pt _ hJA (addBound_185 (by omega)) p
      (by rw [← hx, ← evalEqDerivation_4, ← coe_aeval_eq_eval]; exact hp)]
    exact hvAux _
  · have h0 : eval (x ∘ Sum.inl) (subst 𝓛.c (𝓛.R i)) = 0 := by
      have h0 := h.point.etale.1 i hi
      rw [aeval_def, Subsingleton.elim (algebraMap ℚ ℚ) (RingHom.id ℚ)] at h0
      exact h0
    rw [mvPolyEq_31, hx] at h0
    rw [hz]
    exact transfer hB hI (pt ∘ Sum.inl) _ (boundedDegree hB hG (h.size.2.1 i)) h0
  · obtain ⟨p, hp⟩ := h.etale
    have hE := boundedDegreeCard hB (g := 2 * g) (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then
        (if i = j then (1 : MvPolynomial (𝓛.γ ⊕ σ) ℤ) else 0) else pderiv (Sum.inr j) (𝓛.R i))
      (fun i j => by
        simp only [Matrix.of_apply]
        split_ifs
        · exact boundedDegreeMvPoly_2 hB _
        · exact boundedDegreeMvPoly_3 hB _
        · exact boundedDegreeMvPoly_5 hB (h.size.2.1 i) _)
    rw [hx] at hp
    have e := derivationEq_19 hB hI (pt ∘ Sum.inl) _ hE (addBound_185 (by omega)) p
      (by rw [derivationEqMatrix]; exact hp)
    rw [hz, ← derivationEqMatrix]
    exact (congrArg IsUnit e).mpr (hvAux (nm p))
end Arithmetic.Variants.TowerComparisons.MatFld
end
end

/- P.M93215 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.MatFld
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.One Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond
open Fintype (card)
namespace MatrixCond_11
variable {σ Φ ψ Ξ : Type} {s r r' : ℕ} {𝓛 : IsAlgClosedCharZeroCond_2 σ r}
  {𝒩 : NameKind σ s 𝓛.s r r' Φ ψ} {nm : Ξ → Φ}
/-- 用γ定义 MatrixCondCarrier。 -/ abbrev MatrixCondCarrier (𝓛 : IsAlgClosedCharZeroCond_2 σ r) (s r' : ℕ) (Ξ : Type) : Type := 𝓛.γ ⊕ (ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r' ⊕ Ξ)
/-- 取值为 Sum.elim d (Sum.elim (evalEqUniv w) t)。 -/ def finrankEqLogHeight (𝓛 : IsAlgClosedCharZeroCond_2 σ r) {S : Type} (d : 𝓛.γ → S) (w : PrimeSubfieldCond (σ ⊕ Fin r) s 𝓛.s r' S) (t : Ξ → S) :
    MatrixCondCarrier 𝓛 s r' Ξ → S :=
  Sum.elim d (Sum.elim (evalEqUniv w) t)
open Classical in
/-- 用多元多项式定义 mvPolyAux_325。 -/ def mvPolyAux_325 (𝒩 : NameKind σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) (k : ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') :
    MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  (evalEqUniv 𝒩.name k).elim 0 fun φ => if h : φ ∈ Set.range nm then X (.inr h.choose) else 0
/-- 用矩阵定义 mvPolyAux_50。 -/ def mvPolyAux_50 (𝒩 : NameKind σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) : MatrixCondCarrier 𝓛 s r' Ξ → MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  Sum.elim (X ∘ .inl) (Sum.elim (mvPolyAux_325 𝒩 nm) (X ∘ .inr))
/-- 证明 evalEqUniv (z.map f) k = f (evalEqUniv z k)。 -/ theorem matrixCondEq {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : PrimeSubfieldCond ι s s' r' S) (k : ArHyperbolicCarrier ι s s' r') :
    evalEqUniv (z.map f) k = f (evalEqUniv z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl
/-- 证明 (mvPolyAux_325 𝒩 nm k) 满足规模界 1。 -/ theorem boundedDegreeMvPoly_24 (k : ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') : BddDegA 1 (mvPolyAux_325 𝒩 nm k) := by
  unfold mvPolyAux_325
  cases evalEqUniv 𝒩.name k with
  | none => exact boundedDegreeMvPoly_3 1
  | some φ =>
    dsimp only [Option.elim]
    split_ifs
    exacts [boundedDegreeMvPoly _, boundedDegreeMvPoly_3 1]
/-- 给出代入值的等价表达式。 -/ theorem aevalEqName_2 (hn : ∀ k φ, evalEqUniv 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type} [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (k : ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') :
    aeval (Sum.elim d (w ∘ nm)) (mvPolyAux_325 𝒩 nm k) = evalEqUniv (𝒩.name.map fun o => o.elim 0 w) k := by
  rw [matrixCondEq]
  unfold mvPolyAux_325
  cases hk : evalEqUniv 𝒩.name k with
  | none => simp
  | some φ =>
    have hφ := hn k φ hk
    simp only [Option.elim, hφ, ↓reduceDIte, aeval_X, Sum.elim_inr, Function.comp_apply, hφ.choose_spec]
/-- 证明两侧 aeval 的值相同。 -/ theorem aevalEq_158 (hn : ∀ k φ, evalEqUniv 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type} [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (H : MvPolynomial (MatrixCondCarrier 𝓛 s r' Ξ) ℤ) :
    aeval (Sum.elim d (w ∘ nm)) (aeval (mvPolyAux_50 𝒩 nm) H) =
      aeval (finrankEqLogHeight 𝓛 d (𝒩.name.map fun o => o.elim 0 w) (w ∘ nm)) H := by
  rw [aeval_eq_bind₁, aeval_bind₁]
  refine congrArg (fun f => aeval f H) (funext fun i => ?_)
  rcases i with k | k | p
  · simp [mvPolyAux_50, finrankEqLogHeight]
  · simp [mvPolyAux_50, finrankEqLogHeight, aevalEqName_2 hn]
  · simp [mvPolyAux_50, finrankEqLogHeight]
/-- 证明所列各项积条件。 -/ theorem addBound_62 (g W D l' : ℕ) {N n : ℕ} (hn : n ≤ N) :
    2 * (2 + 1) ≤ arithmeticVariants N g W D l' ∧ 2 * (2 * g + (1 + 1) + n + 1) ≤ arithmeticVariants N g W D l' ∧
      2 * (n * (1 + n) + 1 + 1) ≤ arithmeticVariants N g W D l' := by
  unfold arithmeticVariants arithmeticVariants_2
  have h1 : n * (1 + n) ≤ N * N + N := by nlinarith
  have h2 : 2 * g + N + 2 ≤ (N + 1) * (2 * g + N + 2) := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> omega
variable [Fintype σ] [DecidableEq σ] {δ g W D l' : ℕ} {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ} {q : Φ → ℚ} {S : Type} [CommRing S] {c : 𝓛.γ → S} {v : Φ → S}
/-- 证明两侧 aeval 的值相同。 -/ theorem transfer (h : MatrixClassesData 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : MvPolyBddDegreeCond_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {b : ℕ} {P Q : MvPolynomial (MatrixCondCarrier 𝓛 s r' Ξ) ℤ} (hP : BddDegA b P) (hQ : BddDegA b Q)
    (hb : 2 * (b + 1) ≤ arithmeticVariants (card σ + r) g W D l')
    (h0 : aeval (finrankEqLogHeight 𝓛 𝓛.c (arithmeticRelativeForm 𝒩.ε x V A ν) (q ∘ nm)) P =
      aeval (finrankEqLogHeight 𝓛 𝓛.c (arithmeticRelativeForm 𝒩.ε x V A ν) (q ∘ nm)) Q) :
    aeval (finrankEqLogHeight 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) P =
      aeval (finrankEqLogHeight 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) Q := by
  have hB : BddDegA (b + 1) (P - Q) := sub_eq_add_neg P Q ▸ boundedDegree_6 hP (boundedDegree_5 hQ)
  have hS := aevalLeSupportCoeff hB (mvPolyAux_50 𝒩 nm) fun i => by
    rcases i with k | k | p
    exacts [boundedDegreeMvPoly _, boundedDegreeMvPoly_24 k, boundedDegreeMvPoly _]
  have := hI _ (boundedDegree (by rw [mul_one]; omega) hS) (by
    rw [aevalEq_158 h.named, h.names, map_sub, h0, sub_self])
  rw [aevalEq_158 h.named, map_sub] at this
  exact sub_eq_zero.mp this
/-- 用矩阵定义 coordinates。 -/ def coordinates {κ : Type} (j : κ → σ ⊕ Fin r) : 𝓛.γ ⊕ κ → MatrixCondCarrier 𝓛 s r' Ξ :=
  Sum.map id fun l => .inl (.inl (j l))
omit [Fintype σ] [DecidableEq σ] in
/-- 化简左端为 derivationAux_2 d (w.x ∘ j) P。 -/ theorem aevalEqDerivation_2 {κ T : Type} [CommRing T] (j : κ → σ ⊕ Fin r) (d : 𝓛.γ → T)
    (w : PrimeSubfieldCond (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T) (P : MvPolynomial (𝓛.γ ⊕ κ) ℤ) :
    aeval (finrankEqLogHeight 𝓛 d w t) (rename (coordinates j) P) = derivationAux_2 d (w.x ∘ j) P := by
  rw [aeval_rename, aeval_def, algebraMap_int_eq]
  exact congrArg (fun f => eval₂ (Int.castRingHom T) f P) (funext fun i => by rcases i with k | l <;> rfl)
/-- 证明关于积的条件。 -/ theorem evalE3 (h : MatrixClassesData 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : MvPolyBddDegreeCond_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm))) (a b : Fin s) :
    (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝒩.ε b)) * (𝒩.name.map fun o => o.elim 0 v).V (.inl (𝒩.ε b)) a =
      if a = b then 1 else 0 := by
  have hC : BddDegA 2 (if a = b then 1 else 0 : MvPolynomial (MatrixCondCarrier 𝓛 s r' Ξ) ℤ) := by
    split_ifs
    exacts [by simpa using boundedDegreeMvPoly_4 (σ := MatrixCondCarrier 𝓛 s r' Ξ) (g := 2) (m := 1) (by norm_num), boundedDegreeMvPoly_3 2]
  have h1 := transfer h hI (P := X (.inr (.inl (.inl (.inl (𝒩.ε b))))) * X (.inr (.inl (.inr (.inl (.inl (𝒩.ε b), a))))))
    (boundedDegree_3 (boundedDegreeMvPoly _) (boundedDegreeMvPoly _)) hC (addBound_62 g W D l' (Nat.zero_le _)).1 (by
      have := h.point.ne_zero (.inl (𝒩.ε b))
      split_ifs with hab
      · simp [finrankEqLogHeight, evalEqUniv, arithmeticRelativeForm, h.point.dual, hab, this]
      · simp [finrankEqLogHeight, evalEqUniv, arithmeticRelativeForm, h.point.dual, hab])
  split_ifs at h1 ⊢ <;> simpa [finrankEqLogHeight, evalEqUniv] using h1
/-- 化简左端为 0。 -/ theorem tangent (h : MatrixClassesData 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : MvPolyBddDegreeCond_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {κ : Type} [Fintype κ] (j : κ → σ ⊕ Fin r) (hκ : card κ ≤ card σ + r) (R : MvPolynomial (𝓛.γ ⊕ κ) ℤ)
    (hR : BddDegA g R) (col : κ → ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') (u : κ → ℚ)
    (hu : ∑ l, derivationAux_2 𝓛.c (x ∘ j) (pderiv (.inr l) R) * u l = 0)
    (hcol : ∀ l, evalEqUniv (arithmeticRelativeForm 𝒩.ε x V A ν) (col l) = u l / x (j l)) :
    ∑ l, derivationAux_2 c ((𝒩.name.map fun o => o.elim 0 v).x ∘ j) (pderiv (.inr l) R) *
      ((𝒩.name.map fun o => o.elim 0 v).x (j l) * evalEqUniv (𝒩.name.map fun o => o.elim 0 v) (col l)) = 0 := by
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : PrimeSubfieldCond (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T),
      aeval (finrankEqLogHeight 𝓛 d w t) (∑ l, rename (coordinates (s := s) (r' := r') (Ξ := Ξ) j) (pderiv (.inr l) R) *
        (X (.inr (.inl (.inl (j l)))) * X (.inr (.inl (col l))))) =
      ∑ l, derivationAux_2 d (w.x ∘ j) (pderiv (.inr l) R) * (w.x (j l) * evalEqUniv w (col l)) := by
    intro T _ d w t
    simp only [map_sum, map_mul, aeval_X, aevalEqDerivation_2]
    rfl
  have hB := boundedDegreeMembership_2 Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
    boundedDegree_3 (boundedDegreeRename (boundedDegreeMvPoly_5 hR (.inr l)) (coordinates (s := s) (r' := r') (Ξ := Ξ) j))
      (boundedDegree_3 (boundedDegreeMvPoly (.inr (.inl (.inl (j l))) : MatrixCondCarrier 𝓛 s r' Ξ)) (boundedDegreeMvPoly (.inr (.inl (col l)) : MatrixCondCarrier 𝓛 s r' Ξ)))
  rw [Finset.card_univ] at hB
  have h1 := transfer h hI hB (boundedDegreeMvPoly_3 _) (addBound_62 g W D l' hκ).2.1 (by
    rw [key, map_zero]
    refine (Finset.sum_congr rfl fun l _ => ?_).trans hu
    have := h.point.ne_zero (j l)
    rw [hcol]
    change _ * (x (j l) * (u l / x (j l))) = _
    congr 1
    field_simp)
  rwa [key, map_zero] at h1
/-- 证明可逆性。 -/ theorem isUnitGtElim (h : MatrixClassesData 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : MvPolyBddDegreeCond_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (hvAux : ∀ φ, IsUnit (v φ)) :
    IsUnit (Matrix.of fun i j => Sum.elim ((𝒩.name.map fun o => o.elim 0 v).A (.inl i))
      ((𝒩.name.map fun o => o.elim 0 v).ν (.inl i)) (𝒩.span j)).det := by
  obtain ⟨p, hp⟩ := h.span
  let M : Matrix σ σ (MvPolynomial (MatrixCondCarrier 𝓛 s r' Ξ) ℤ) := Matrix.of fun i j =>
    X (.inr (.inl ((𝒩.span j).elim (fun a => .inr (.inr (.inl (.inl i, a)))) fun b => .inr (.inr (.inr (.inl i, b))))))
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : PrimeSubfieldCond (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T),
      aeval (finrankEqLogHeight 𝓛 d w t) M.det = (Matrix.of fun i j => Sum.elim (w.A (.inl i)) (w.ν (.inl i)) (𝒩.span j)).det := by
    intro T _ d w t
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
    cases 𝒩.span j <;> rfl
  have h1 := transfer h hI (P := X (.inr (.inr p))) (b := card σ * (1 + card σ) + 1)
    (boundedDegree (by omega) (boundedDegreeMvPoly _)) (boundedDegree (by omega) (boundedDegreeCard M fun _ _ => boundedDegreeMvPoly _))
    (addBound_62 g W D l' (Nat.le_add_right _ r)).2.2 (by rw [key, aeval_X]; exact hp)
  rw [key, aeval_X] at h1
  rw [← h1]
  exact hvAux (nm p)
end MatrixCond_11
/-- 证明条件 MatrixCond_11。 -/ theorem evalEqTangent : MatrixCond_11 := by
  intro _ σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 𝒩 x V A ν q nm c v h hI hvAux
  refine ⟨fun a b => MatrixCond_11.evalE3 h hI a b, fun a i => ?_, fun a i => ?_, fun a i => ?_, fun a i hi => ?_,
    MatrixCond_11.isUnitGtElim h hI hvAux⟩
  · exact MatrixCond_11.tangent h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i) (fun l => .inr (.inl (l, a))) (V (𝒩.ε a))
      (h.point.tangent _ i) fun _ => rfl
  · exact MatrixCond_11.tangent h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i) (fun l => .inr (.inr (.inl (l, a)))) (A a)
      ((h.point.cAux a).1 i) fun _ => rfl
  · exact MatrixCond_11.tangent h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i) (fun l => .inr (.inr (.inr (l, a)))) (ν a)
      (h.normal a i) fun _ => rfl
  · exact MatrixCond_11.tangent h hI Sum.inl (Nat.le_add_right _ r) (𝓛.R i) (h.size.2.1 i)
      (fun l => .inr (.inr (.inl (.inl l, a)))) (fun l => A a (.inl l)) ((h.point.cAux a).2 i hi) fun _ => rfl
end Arithmetic.Variants.TowerComparisons.MatFld
end
end

/- P.M73941 -/
section
namespace Arithmetic.Variants.TowerComparisons.MatFld
open Arithmetic.V.SubIffFam Arithmetic.One
namespace ArithVariantsCond_3
/-- 证明 B ^ m ≤ B ^ n。 -/ theorem spanBd2 {B m n : ℕ} (hB : 1 ≤ B) (h : m ≤ n) : B ^ m ≤ B ^ n :=
  Nat.pow_le_pow_right hB h
/-- 证明 c ≤ B ^ k。 -/ theorem xLePow_9 {B c : ℕ} (k : ℕ) (hB : 2 ≤ B) (hc : c ≤ 2 ^ k) : c ≤ B ^ k :=
  hc.trans (Nat.pow_le_pow_left hB k)
/-- 证明 B ≤ B ^ k。 -/ theorem powBoundAux_45 {B k : ℕ} (hB : 1 ≤ B) (hk : 1 ≤ k) : B ≤ B ^ k := by
  simpa using spanBd2 hB hk
/-- 证明 a ^ 3 + 12 * a + 8 ≤ B ^ 3。 -/ theorem cardLeAnalyticAt {a B : ℕ} (h : a + 2 ≤ B) : a ^ 3 + 12 * a + 8 ≤ B ^ 3 := by
  have h3 : (a + 2) ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left h 3
  have e3A : (a + 2) ^ 3 = a ^ 3 + 6 * a ^ 2 + 12 * a + 8 := by ring
  omega
/-- 证明 2 * a ^ 3 + 2 * a + 2 ≤ B ^ 4。 -/ theorem powBoundAux_377 {a B : ℕ} (h : a + 2 ≤ B) : 2 * a ^ 3 + 2 * a + 2 ≤ B ^ 4 := by
  have h3 := cardLeAnalyticAt h
  have e : B ^ 4 = B * B ^ 3 := by ring
  have h2 : 2 * B ^ 3 ≤ B * B ^ 3 := Nat.mul_le_mul_right _ (by omega)
  omega
/-- 估计 arithmeticVariants_3 N s' W 的上界。 -/ theorem powBoundAux_479 {a B N s' W : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hs : s' ≤ a) (hW : W ≤ a ^ 3) :
    arithmeticVariants_3 N s' W ≤ B ^ (6 * a + 4) := by
  unfold arithmeticVariants_3
  have hB1 : 1 ≤ B := by omega
  have hPowEqPowBound_12 : 2 * W + 1 ≤ B ^ 4 := by have := powBoundAux_377 hB; omega
  have h1 : (2 * W + 1) ^ N ≤ B ^ (4 * a) :=
    calc (2 * W + 1) ^ N ≤ (B ^ 4) ^ N := Nat.pow_le_pow_left hPowEqPowBound_12 N
      _ = B ^ (4 * N) := by rw [← pow_mul]
      _ ≤ B ^ (4 * a) := spanBd2 hB1 (by omega)
  have h2 : (N + 1) ^ (N + s' + 1) ≤ B ^ (2 * a + 1) :=
    calc (N + 1) ^ (N + s' + 1) ≤ B ^ (N + s' + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ B ^ (2 * a + 1) := spanBd2 hB1 (by omega)
  have h6Aux : 6 ≤ B ^ 3 := xLePow_9 3 (by omega) (by norm_num)
  calc 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) ≤ B ^ 3 * B ^ (4 * a) * B ^ (2 * a + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul h6Aux h1) h2
    _ = B ^ (6 * a + 4) := by rw [← pow_add, ← pow_add]; ring_nf
/-- 估计 arithmeticVariants_5 N s' W 的上界。 -/ theorem powBoundAux_491 {a B N s' W : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hs : s' ≤ a) (hW : W ≤ a ^ 3) :
    arithmeticVariants_5 N s' W ≤ B ^ (6 * a + 10) := by
  unfold arithmeticVariants_5
  have hc := powBoundAux_479 hB hN hs hW
  have h1 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : arithmeticVariants_3 N s' W + 1 ≤ 2 * B ^ (6 * a + 4) := by
    have := Nat.one_le_pow (6 * a + 4) B (by omega)
    omega
  have exp148 : 16 ≤ B ^ 4 := xLePow_9 4 (by omega) (by norm_num)
  calc 8 * (N + 1) ^ 2 * (arithmeticVariants_3 N s' W + 1) ≤ 8 * B ^ 2 * (2 * B ^ (6 * a + 4)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 h1) h2
    _ = 16 * (B ^ 2 * B ^ (6 * a + 4)) := by ring
    _ ≤ B ^ 4 * (B ^ 2 * B ^ (6 * a + 4)) := Nat.mul_le_mul_right _ exp148
    _ = B ^ (6 * a + 10) := by rw [← pow_add, ← pow_add]; ring_nf
/-- 估计 arithmeticAbelianHeights_6 N W D l' 的上界。 -/ theorem sizeLeTower_2 {a B N W D l' : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3) (hD : D ≤ W)
    (hl : l' ≤ D) : arithmeticAbelianHeights_6 N W D l' ≤ B ^ 8 := by
  unfold arithmeticAbelianHeights_6
  have h2 : W + N + 2 ≤ B ^ 3 := by have := cardLeAnalyticAt hB; omega
  have h3 : D + l' + 2 ≤ B ^ 4 := by have := powBoundAux_377 hB; omega
  calc (N + 2) * (W + N + 2) * (D + l' + 2) ≤ B * B ^ 3 * B ^ 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) h2) h3
    _ = B ^ 8 := by ring
/-- 证明 arithmeticVariants_2 N g ≤ B ^ 3。 -/ theorem powBoundAux_456 {a g B N : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) : arithmeticVariants_2 N g ≤ B ^ 3 := by
  unfold arithmeticVariants_2
  calc (N + 1) * (2 * g + N + 2) ≤ B * (2 * B) := Nat.mul_le_mul (by omega) (by omega)
    _ = 2 * B * B := by ring
    _ ≤ B * B * B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = B ^ 3 := by ring
/-- 证明 arithmeticVariants N g W D l' ≤ B ^ 12。 -/ theorem powBoundAux_366 {a g B N W D l' : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3) (hD : D ≤ W)
    (hl : l' ≤ D) : arithmeticVariants N g W D l' ≤ B ^ 12 := by
  unfold arithmeticVariants
  have hB1 : 1 ≤ B := by omega
  have hcs := sizeLeTower_2 (by omega : a + 2 ≤ B) hN hW hD hl
  have htsAux := powBoundAux_456 hB hN
  have hNN : N * N ≤ B ^ 2 := by
    calc N * N ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
      _ = B ^ 2 := by ring
  have coreCond_54 : B ^ 3 ≤ B ^ 8 := spanBd2 hB1 (by norm_num)
  have pointsAux_14 : B ^ 2 ≤ B ^ 8 := spanBd2 hB1 (by norm_num)
  have zMod_269 : 4 ≤ B ^ 8 := xLePow_9 8 (by omega) (by norm_num)
  have exp148 : 16 ≤ B ^ 4 := xLePow_9 4 (by omega) (by norm_num)
  calc 4 * (arithmeticAbelianHeights_6 N W D l' + arithmeticVariants_2 N g + N * N + 4) ≤ 16 * B ^ 8 := by omega
    _ ≤ B ^ 4 * B ^ 8 := Nat.mul_le_mul_right _ exp148
    _ = B ^ 12 := by ring
/-- 证明 arithmeticVariants_4 N g W D l' ≤ B ^ 23。 -/ theorem powBoundAux_486 {a g B N W D l' : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3) (hD : D ≤ W)
    (hl : l' ≤ D) : arithmeticVariants_4 N g W D l' ≤ B ^ 23 := by
  unfold arithmeticVariants_4
  have hB1 : 1 ≤ B := by omega
  have hcs := sizeLeTower_2 (by omega : a + 2 ≤ B) hN hW hD hl
  have htsAux := powBoundAux_456 hB hN
  have coreCond_54 : B ^ 3 ≤ B ^ 8 := spanBd2 hB1 (by norm_num)
  have zMod_269 : 3 ≤ B ^ 8 := xLePow_9 8 (by omega) (by norm_num)
  have h1 : arithmeticAbelianHeights_6 N W D l' + arithmeticVariants_2 N g + 3 ≤ 3 * B ^ 8 := by omega
  have h2 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h3 : arithmeticVariants_2 N g + g + 2 ≤ 2 * B ^ 3 := by
    have := powBoundAux_45 hB1 (by norm_num : 1 ≤ 3)
    omega
  have hPowEqPowLePowRight_10 : 600 ≤ B ^ 10 := xLePow_9 10 (by omega) (by norm_num)
  calc 100 * (arithmeticAbelianHeights_6 N W D l' + arithmeticVariants_2 N g + 3) * (N + 1) ^ 2 * (arithmeticVariants_2 N g + g + 2)
      ≤ 100 * (3 * B ^ 8) * B ^ 2 * (2 * B ^ 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 100 h1) h2) h3
    _ = 600 * B ^ 13 := by ring
    _ ≤ B ^ 10 * B ^ 13 := Nat.mul_le_mul_right _ hPowEqPowLePowRight_10
    _ = B ^ 23 := by ring
end ArithVariantsCond_3
open ArithVariantsCond_3 in
/-- 证明条件 ArithVariantsCond_3。 -/ theorem unfoldHBdef : ArithVariantsCond_3 := by
  intro a g N s' W D l' hN hs hW hD hl
  unfold arithmeticVariants_6 arithmeticAux
  obtain ⟨B, hBdefA⟩ : ∃ B, a + g + 2 = B := ⟨_, rfl⟩
  rw [hBdefA]
  have hB : a + g + 2 ≤ B := hBdefA.le
  have hALeB : a + 2 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have hB2 : 2 ≤ B := by omega
  have hvc := powBoundAux_491 hALeB hN hs hW
  have hvs := powBoundAux_486 hB hN hW hD hl
  have elimSym_2 := powBoundAux_366 hB hN hW hD hl
  have hcc := powBoundAux_479 hALeB hN hs hW
  have hpos : ∀ k, 1 ≤ B ^ k := fun k => Nat.one_le_pow k B (by omega)
  have h8Aux : 8 ≤ B ^ 3 := xLePow_9 3 hB2 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1 : B ^ (6 * a + 10) ≤ B ^ (6 * a + 49) := spanBd2 hB1 (by omega)
    have h2 : 2 * B ^ (6 * a + 49) ≤ B ^ (6 * a + 50) :=
      calc 2 * B ^ (6 * a + 49) ≤ B * B ^ (6 * a + 49) := Nat.mul_le_mul_right _ hB2
        _ = B ^ (6 * a + 50) := by rw [← pow_succ']
    have h3 : 2 * B ≤ B ^ (6 * a + 49) :=
      calc 2 * B ≤ B * B := Nat.mul_le_mul_right _ hB2
        _ = B ^ 2 := by ring
        _ ≤ B ^ (6 * a + 49) := spanBd2 hB1 (by omega)
    omega
  · exact hvs.trans (spanBd2 hB1 (by omega))
  ·
    have h1 : arithmeticVariants N g W D l' + 1 ≤ 2 * B ^ 12 := by have := hpos 12; omega
    have h2 : arithmeticVariants_5 N s' W * arithmeticVariants_4 N g W D l' + 1 ≤ 2 * (B ^ (6 * a + 10) * B ^ 23) := by
      have h := Nat.mul_le_mul hvc hvs
      have := Nat.mul_le_mul (hpos (6 * a + 10)) (hpos 23)
      omega
    calc 2 * (arithmeticVariants N g W D l' + 1) * (arithmeticVariants_5 N s' W * arithmeticVariants_4 N g W D l' + 1)
        ≤ 2 * (2 * B ^ 12) * (2 * (B ^ (6 * a + 10) * B ^ 23)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
      _ = 8 * (B ^ 12 * (B ^ (6 * a + 10) * B ^ 23)) := by ring
      _ ≤ B ^ 3 * (B ^ 12 * (B ^ (6 * a + 10) * B ^ 23)) := Nat.mul_le_mul_right _ h8Aux
      _ = B ^ (6 * a + 48) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
      _ ≤ B ^ (6 * a + 50) := spanBd2 hB1 (by omega)
  ·
    have h1 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : B ^ 2 ≤ B ^ (6 * a + 4) := spanBd2 hB1 (by omega)
    have := hpos 2
    calc arithmeticVariants_3 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ 8 * B ^ (6 * a + 4) := by omega
      _ ≤ B ^ 3 * B ^ (6 * a + 4) := Nat.mul_le_mul_right _ h8Aux
      _ = B ^ (6 * a + 7) := by rw [← pow_add]; ring_nf
      _ ≤ B ^ (6 * a + 50) := spanBd2 hB1 (by omega)
  ·
    have hc := cardLeAnalyticAt hALeB
    have ht := powBoundAux_377 hALeB
    have hW3 : W + 1 ≤ B ^ 3 := by omega
    have h1 : D + l' + N + 2 ≤ B ^ 4 := by omega
    have h4 : 4 ≤ B ^ 2 := xLePow_9 2 hB2 (by norm_num)
    calc 4 * (W + 1) * (D + l' + N + 2) ≤ B ^ 2 * B ^ 3 * B ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul h4 hW3) h1
      _ = B ^ 9 := by ring
      _ ≤ B ^ (6 * a + 50) := spanBd2 hB1 (by omega)
  ·
    exact spanBd2 hB1 (by nlinarith)
end Arithmetic.Variants.TowerComparisons.MatFld
end

end
