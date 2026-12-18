import Conjectures.Goldbach.AlreadRationalInjection.SubspaceAuxiliaryPolynomial
import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants3
import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants4
import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants5

/-!
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
从 Arithmetic/project-03/src 移植到 4.36.0，沿用可读版命名及已验证的基础结构。
每节编号给出原路径。重组依赖、更改名称与局部实例、展开记号并补充中文说明。
逐层估计辅助常数，累积各步骤的幂塔开销。
-/

/- P.M33463 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix Finset
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 定义indexInfinitePlace的取值规则。 -/
private def indexInfinitePlace : index K → InfinitePlace K
  | Sum.inl w => w.1
  | Sum.inr w => w.1.1
/-- 定义indexAux_6的取值规则。 -/
private def indexAux_6 : index K → ℂ →ₗ[ℝ] ℝ
  | Sum.inl _ => Complex.reLm
  | Sum.inr w => if w.2 = 0 then Complex.reLm else Complex.imLm
/-- 按条件分段定义indexAux_9。 -/
private def indexAux_9 (w : InfinitePlace K) (k : Fin n) : (index K × Fin n → ℝ) →ₗ[ℝ] ℂ :=
  if hw : w.IsReal then
    (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ) ∘ₗ LinearMap.proj (Sum.inl ⟨w, hw⟩, k)
  else
    (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ) ∘ₗ
        LinearMap.proj (Sum.inr (⟨w, not_isReal_iff_isComplex.1 hw⟩, 0), k) +
      LinearMap.mulRight ℝ Complex.I ∘ₗ (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ) ∘ₗ
        LinearMap.proj (Sum.inr (⟨w, not_isReal_iff_isComplex.1 hw⟩, 1), k)
/-- 化简后证明indexAux_9恒等式。 -/
private theorem indexEqEmbedding (w : InfinitePlace K) (k : Fin n) (z : Fin n → K) :
    indexAux_9 w k (mvPolyIdeal K n z) = w.embedding (z k) := by
  unfold indexAux_9
  split_ifs with hw
  · simp [mixedEmbeddingEq, mixedEmbedding_apply_isReal, embedding_of_isReal_apply]
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply, mixedEmbeddingEq,
      stdBasis_apply_isComplex_fst, stdBasis_apply_isComplex_snd, mixedEmbedding_apply_isComplex,
      LinearMap.mulRight_apply, ContinuousLinearMap.coe_coe, Complex.ofRealCLM_apply]
    exact Complex.re_add_im _
/-- 以求和定义indexAux_7。 -/
private def indexAux_7 (A : FCS K n) : (index K × Fin n → ℝ) →ₗ[ℝ] (index K × Fin n → ℝ) :=
  LinearMap.pi fun p => indexAux_6 p.1 ∘ₗ ∑ k,
    LinearMap.mulLeft ℝ ((indexInfinitePlace p.1).embedding (A.inf (indexInfinitePlace p.1) p.2 k)) ∘ₗ
      indexAux_9 (indexInfinitePlace p.1) k
/-- 化简后证明indexAux_7恒等式。 -/
private theorem indexEq_13 (A : FCS K n) (y : index K × Fin n → ℝ) (p : index K × Fin n) :
    indexAux_7 A y p = indexAux_6 p.1 (∑ k, (indexInfinitePlace p.1).embedding (A.inf (indexInfinitePlace p.1) p.2 k) *
      indexAux_9 (indexInfinitePlace p.1) k y) := by
  simp [indexAux_7, LinearMap.sum_apply]
/-- 改写后证明indexAux_7恒等式。 -/
private theorem indexEq_8 (A : FCS K n) (z : Fin n → K) (p : index K × Fin n) :
    indexAux_7 A (mvPolyIdeal K n z) p =
      indexAux_6 p.1 ((indexInfinitePlace p.1).embedding ((A.inf (indexInfinitePlace p.1) *ᵥ z) p.2)) := by
  rw [indexEq_13]
  congr 1
  simp only [indexEqEmbedding, Matrix.mulVec, dotProduct, map_sum, map_mul]
/-- 分情形证明Function.Injective。 -/
private theorem injectiveIndex (A : FCS K n) (hA : ∀ w, (A.inf w).det ≠ 0) :
    Function.Injective (indexAux_7 A) := by
  refine (injective_iff_map_eq_zero (indexAux_7 A)).2 fun y hy => ?_
  have hζ : ∀ w : InfinitePlace K, ∀ k, indexAux_9 w k y = 0 := by
    intro w
    set c : Matrix (Fin n) (Fin n) ℂ := (A.inf w).map w.embedding with hc
    have hDetDistinct_4 : c.det ≠ 0 := by
      rw [hc, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero _).2 (hA w)
    have hcz : c *ᵥ (fun k => indexAux_9 w k y) = 0 := by
      funext j
      by_cases hw : w.IsReal
      · have h1 := congrFun hy (Sum.inl ⟨w, hw⟩, j)
        rw [indexEq_13] at h1
        apply Complex.ext
        · simpa [c, Matrix.mulVec, dotProduct, indexInfinitePlace, indexAux_6] using h1
        · simp only [c, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum,
            Pi.zero_apply, Complex.zero_im]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [indexAux_9, dif_pos hw]
          simp only [LinearMap.comp_apply, LinearMap.proj_apply, ContinuousLinearMap.coe_coe,
            Complex.ofRealCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, zero_add, add_zero]
          rw [← embedding_of_isReal_apply hw, Complex.ofReal_im, zero_mul]
      · have hc' := not_isReal_iff_isComplex.1 hw
        have h0 := congrFun hy (Sum.inr (⟨w, hc'⟩, 0), j)
        have h1 := congrFun hy (Sum.inr (⟨w, hc'⟩, 1), j)
        rw [indexEq_13] at h0 h1
        apply Complex.ext
        · simpa [c, Matrix.mulVec, dotProduct, indexInfinitePlace, indexAux_6] using h0
        · simpa [c, Matrix.mulVec, dotProduct, indexInfinitePlace, indexAux_6] using h1
    have h := Matrix.eq_zero_of_mulVec_eq_zero hDetDistinct_4 hcz
    exact fun k => congrFun h k
  funext ⟨τ, k⟩
  rcases τ with w | ⟨w, i⟩
  · have h := hζ w.1 k
    rw [indexAux_9, dif_pos w.2] at h
    simpa using h
  · have h := hζ w.1 k
    rw [indexAux_9, dif_neg (not_isReal_iff_isComplex.2 w.2)] at h
    have hreImpl := congrArg Complex.re h
    have himAux := congrArg Complex.im h
    simp at hreImpl himAux
    fin_cases i <;> simp_all
/-- 由线性关系推出LinearMap.toMatrix'的上界。 -/
private theorem linearMapToMatrix_2 (A : FCS K n) {h₁ : ℝ}
    (hh : ∀ w i j, house (A.inf w i j) ≤ Real.exp h₁) (p q : index K × Fin n) :
    |LinearMap.toMatrix' (indexAux_7 A) p q| ≤ 2 * n * Real.exp h₁ := by
  rw [LinearMap.toMatrix'_apply, indexEq_13]
  set e : index K × Fin n → ℝ := Pi.single q 1 with he
  have nonnegativeLeMax : ∀ (τ : index K) (c : ℂ), |indexAux_6 τ c| ≤ ‖c‖ := by
    intro τ c
    rcases τ with w | ⟨w, i⟩
    · exact Complex.abs_re_le_norm c
    · simp only [indexAux_6]
      split_ifs
      · exact Complex.abs_re_le_norm c
      · exact Complex.abs_im_le_norm c
  have hy : ∀ r, |e r| ≤ 1 := by
    intro r
    rw [he, Pi.single_apply]
    split_ifs <;> simp
  have hζ : ∀ (w : InfinitePlace K) (k : Fin n), ‖indexAux_9 w k e‖ ≤ 2 := by
    intro w k
    unfold indexAux_9
    split_ifs with hw
    · simp only [LinearMap.comp_apply, LinearMap.proj_apply, ContinuousLinearMap.coe_coe,
        Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs]
      linarith [hy (Sum.inl ⟨w, hw⟩, k)]
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearMap.mulRight_apply, ContinuousLinearMap.coe_coe, Complex.ofRealCLM_apply]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [hy (Sum.inr (⟨w, not_isReal_iff_isComplex.1 hw⟩, 0), k),
        hy (Sum.inr (⟨w, not_isReal_iff_isComplex.1 hw⟩, 1), k)]
  refine (nonnegativeLeMax _ _).trans ((norm_sum_le _ _).trans ?_)
  calc ∑ k, ‖(indexInfinitePlace p.1).embedding (A.inf (indexInfinitePlace p.1) p.2 k) * indexAux_9 (indexInfinitePlace p.1) k e‖
      ≤ ∑ _k : Fin n, Real.exp h₁ * 2 := sum_le_sum fun k _ => by
        rw [norm_mul]
        exact mul_le_mul ((norm_embedding_le_house _ _).trans (hh _ _ _)) (hζ _ _)
          (norm_nonneg _) (Real.exp_pos _).le
    _ = 2 * n * Real.exp h₁ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
/-- 化简后证明LinearMap.toMatrix'非零。 -/
private theorem linearMapNeZero_2 (A : FCS K n) (hA : ∀ w, (A.inf w).det ≠ 0) :
    (LinearMap.toMatrix' (indexAux_7 A)).det ≠ 0 := by
  have hinj : Function.Injective (LinearMap.toMatrix' (indexAux_7 A)).mulVec := by
    intro y y' h
    apply injectiveIndex A hA
    simpa [LinearMap.toMatrix'_mulVec] using h
  exact ((isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp hinj)).ne_zero
/-- 化简后证明LinearMap.toMatrix'的上界。 -/
private theorem linearMapToMatrix (A : FCS K n) {h₁ : ℝ}
    (hh : ∀ w i j, house (A.inf w i j) ≤ Real.exp h₁) :
    |(LinearMap.toMatrix' (indexAux_7 A)).det| ≤
      (Fintype.card (index K × Fin n)).factorial *
        (2 * n * Real.exp h₁) ^ Fintype.card (index K × Fin n) := by
  have h := det_le (A := LinearMap.toMatrix' (indexAux_7 A)) (abv := AbsoluteValue.abs)
    (fun p q => linearMapToMatrix_2 A hh p q)
  simpa [nsmul_eq_mul] using h
/-- 改写后证明和式恒等式。 -/
private theorem indexEqInfinitePlace (f : InfinitePlace K → ℝ) :
    ∑ τ : index K, f (indexInfinitePlace τ) = ∑ w : InfinitePlace K, (w.mult : ℝ) * f w := by
  rw [InfinitePlace.sum_eq_sum_add_sum (fun w => (w.mult : ℝ) * f w)]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, indexInfinitePlace, mult_isReal,
    mult_isComplex, two_mul]
/-- 改写后证明基数恒等式。 -/
private theorem cardEqFinrank_4 : Fintype.card (index K) = Module.finrank ℚ K := by
  rw [← Module.finrank_eq_card_basis (mixedEmbedding.stdBasis K),
    NumberField.mixedEmbedding.finrank (K := K)]
/-- 用指数函数定义matrixPoly。 -/
private def matrixPoly (A : FCS K n) (b : InfinitePlace K → Fin n → ℝ) (w : InfinitePlace K) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (Real.exp (-b w i) : ℂ) * w.embedding (A.inf w i j)
/-- 改写后证明范数恒等式。 -/
private theorem matrixPolyEqExp (A : FCS K n) (b : InfinitePlace K → Fin n → ℝ)
    (w : InfinitePlace K) (z : Fin n → K) (j : Fin n) :
    ‖(matrixPoly A b w *ᵥ fun l => w.embedding (z l)) j‖ =
      Real.exp (-b w j) * w ((A.inf w *ᵥ z) j) := by
  have h : (matrixPoly A b w *ᵥ fun l => w.embedding (z l)) j =
      (Real.exp (-b w j) : ℂ) * w.embedding ((A.inf w *ᵥ z) j) := by
    simp only [matrixPoly, Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, map_mul,
      Finset.mul_sum, mul_assoc]
  rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    InfinitePlace.norm_embedding_eq]
/-- 逐点定义equivPerm_16。 -/
private def equivPerm_16 (hP : MatrixEquivCond) (A : FCS K n) (b : InfinitePlace K → Fin n → ℝ)
    (x : Fin n → Fin n → K) (w : InfinitePlace K) : Equiv.Perm (Fin n) :=
  Classical.choose (hP n (matrixPoly A b w) fun i j => w.embedding (x i j))
/-- 用反证法证明该结论。 -/
private theorem posOfNeZeroHaveI (hP : MatrixEquivCond) (A : FCS K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hS : LinearIndependentLamCond A a b x lam) (z : Fin n → K) (hz : z ∈ weierstrassPE A a) (hz0Aux : z ≠ 0)
    (prodMulDistribHprod : ∀ w i, Real.exp (-b w (equivPerm_16 hP A b x w i)) *
      w ((A.inf w *ᵥ z) (equivPerm_16 hP A b x w i)) < lam i / (n * 2 ^ n)) : False := by
  obtain ⟨hli, hk⟩ := hS
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    subst h
    exact hz0Aux (funext fun i => i.elim0)
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let powInj : Module.Basis (Fin n) K (Fin n → K) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hbx : ⇑powInj = x := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  set t := powInj.repr z with ht
  have ht0Aux : t ≠ 0 := fun h => hz0Aux (by
    have := powInj.sum_repr z
    rw [← ht, h] at this
    simpa using this.symm)
  have hsupp : t.support.Nonempty := Finsupp.support_nonempty_iff.2 ht0Aux
  set m := t.support.max' hsupp with hm
  have htm : t m ≠ 0 := Finsupp.mem_support_iff.1 (t.support.max'_mem hsupp)
  have hTargetEqMapSource : ∀ i, m < i → t i = 0 := fun i hi => by
    by_contra h
    exact absurd (t.support.le_max' i (Finsupp.mem_support_iff.2 h)) (not_le.2 hi)
  have hToBlocksEqSym : ∀ (y : Fin n → K) (k : ℕ),
      y ∈ maxIdealMem x k ↔ ↑(powInj.repr y).support ⊆ {j : Fin n | j.val < k} := by
    intro y k
    rw [maxIdealMem, ← hbx, Module.Basis.mem_span_image]
  have hSubmodEqBy_8 : z ∉ maxIdealMem x m.val := by
    rw [hToBlocksEqSym]
    intro h
    have h' : m.val < m.val := h (Finsupp.mem_support_iff.2 htm)
    exact lt_irrefl _ h'
  have hmono : ∀ i j : Fin n, i ≤ j → lam i ≤ lam j := by
    intro i j hij
    have hxj : x j ∉ maxIdealMem x i.val := by
      rw [hToBlocksEqSym, ← hbx, powInj.repr_self, Finsupp.support_single_ne_zero _ one_ne_zero]
      simpa using not_lt.2 hij
    calc lam i ≤ infinitePlaceExp A b (x j) := (hk i).2.2 (x j) (hk j).1 hxj
      _ = lam j := ((hk j).2.1).symm
  have hLamNonneg_2 : 0 ≤ lam m := by rw [(hk m).2.1]; exact valueNonneg_127 _ _ _
  have hc : (0 : ℝ) < n * 2 ^ n := by positivity
  have hc1 : (1 : ℝ) ≤ n * 2 ^ n :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (one_le_pow₀ (by norm_num))
  set r := lam m / (n * 2 ^ n) with hr
  have hnr : (n : ℝ) * 2 ^ n * r = lam m := by rw [hr]; field_simp
  have hzlImpl : ∀ l, z l = ∑ i, t i * x i l := by
    intro l
    have := congrFun (powInj.sum_repr z) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbx] at this
    rw [← ht] at this
    exact this.symm
  have hallAux : ∀ w j, Real.exp (-b w j) * w ((A.inf w *ᵥ z) j) < lam m := by
    intro w j
    set π := equivPerm_16 hP A b x w with hπ
    have hspec := Classical.choose_spec (hP n (matrixPoly A b w) fun i j => w.embedding (x i j))
    set U := matrixPoly A b w *ᵥ fun l => w.embedding (z l) with hU
    have hsum : (∑ i, w.embedding (t i) • fun l => w.embedding (x i l)) =
        fun l => w.embedding (z l) := by
      funext l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hzlImpl, map_sum, map_mul]
    have hP' := hspec (m.val + 1) (fun i => w.embedding (t i)) (fun i hi => by
      rw [hTargetEqMapSource i (Fin.lt_iff_val_lt_val.2 (by omega)), map_zero])
    rw [hsum] at hP'
    have hUle : ∀ i : Fin n, i ≤ m → ‖U (π i)‖ < r := by
      intro i hi
      rw [hU, matrixPolyEqExp]
      calc _ < lam i / (n * 2 ^ n) := prodMulDistribHprod w i
        _ ≤ r := div_le_div_of_nonneg_right (hmono i m hi) hc.le
    have hclosedAux : (∑ i : Fin n, if i.val < m.val + 1 then ‖U (π i)‖ else 0) < n * r := by
      calc (∑ i : Fin n, if i.val < m.val + 1 then ‖U (π i)‖ else 0) < ∑ _i : Fin n, r := by
            apply Finset.sum_lt_sum
            · intro i _
              split_ifs with h
              · exact (hUle i (Fin.le_iff_val_le_val.2 (by omega))).le
              · exact (lt_of_le_of_lt (norm_nonneg _) (hUle m le_rfl)).le
            · exact ⟨m, mem_univ _, by rw [if_pos (by omega)]; exact hUle m le_rfl⟩
        _ = n * r := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlt : ∀ j' : Fin n, ‖U (π j')‖ < lam m := by
      intro j'
      have hIsLtEq_2 := j'.isLt
      by_cases hj : m.val + 1 ≤ j'.val
      · calc ‖U (π j')‖ ≤ 2 ^ (j'.val - (m.val + 1)) *
              ∑ i : Fin n, (if i.val < m.val + 1 then ‖U (π i)‖ else 0) := hP' j' hj
          _ ≤ 2 ^ n * ∑ i : Fin n, (if i.val < m.val + 1 then ‖U (π i)‖ else 0) := by
              refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
                (sum_nonneg fun i _ => by split_ifs <;> simp)
          _ < 2 ^ n * (n * r) := mul_lt_mul_of_pos_left hclosedAux (by positivity)
          _ = lam m := by rw [← hnr]; ring
      · push Not at hj
        calc ‖U (π j')‖ < r := hUle j' (Fin.le_iff_val_le_val.2 (by omega))
          _ ≤ lam m := by rw [hr]; exact div_le_self hLamNonneg_2 hc1
    have h := hlt (π.symm j)
    rwa [Equiv.apply_symm_apply, hU, matrixPolyEqExp] at h
  have hbnImpl : infinitePlaceExp A b z < lam m := by
    unfold infinitePlaceExp
    obtain ⟨w₀, hw₀⟩ := exists_eq_ciSup_of_finite (f := fun w : InfinitePlace K =>
      ⨆ i : Fin n, Real.exp (-b w i) * w ((A.inf w *ᵥ z) i))
    rw [← hw₀]
    obtain ⟨j₀, hMulLeAdd⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin n =>
      Real.exp (-b w₀ i) * w₀ ((A.inf w₀ *ᵥ z) i))
    rw [← hMulLeAdd]
    exact hallAux w₀ j₀
  exact absurd ((hk m).2.2 z hz hSubmodEqBy_8) (not_le.2 hbnImpl)
/-- 用指数函数定义matrixIndex_2。 -/
private def matrixIndex_2 (A : FCS K n) (b : InfinitePlace K → Fin n → ℝ) :
    Matrix (index K × Fin n) (index K × Fin n) ℝ :=
  diagonal (fun p => Real.exp (-b (indexInfinitePlace p.1) p.2)) * LinearMap.toMatrix' (indexAux_7 A)
/-- 改写后证明matrixIndex_2恒等式。 -/
private theorem matrixIndexEqExp (A : FCS K n) (b : InfinitePlace K → Fin n → ℝ)
    (y : index K × Fin n → ℝ) (p : index K × Fin n) :
    (matrixIndex_2 A b *ᵥ y) p = Real.exp (-b (indexInfinitePlace p.1) p.2) * indexAux_7 A y p := by
  rw [matrixIndex_2, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, LinearMap.toMatrix'_mulVec]
/-- 改写后证明matrixIndex_2恒等式。 -/
private theorem matrixIndexDet_3 (A : FCS K n) (b : InfinitePlace K → Fin n → ℝ) :
    |(matrixIndex_2 A b).det| = Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, b w j) *
      |(LinearMap.toMatrix' (indexAux_7 A)).det| := by
  rw [matrixIndex_2, det_mul, det_diagonal, abs_mul, ← Real.exp_sum,
    abs_of_pos (Real.exp_pos _), Fintype.sum_prod_type]
  congr 2
  rw [← indexEqInfinitePlace (fun w => ∑ j, b w j)]
  simp only [sum_neg_distrib]
/-- 分情形证明指数的上界。 -/
private theorem expLtMul_2 (A : FCS K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K)
    (ρ : index K × Fin n → ℝ) (prodMulDistribHprod : ∀ p, |(matrixIndex_2 A b *ᵥ mvPolyIdeal K n z) p| < ρ p)
    (w : InfinitePlace K) (j : Fin n) (c : ℝ) (hc : ∀ τ, indexInfinitePlace τ = w → ρ (τ, j) ≤ c) :
    Real.exp (-b w j) * w ((A.inf w *ᵥ z) j) < 2 * c := by
  set s := w.embedding ((A.inf w *ᵥ z) j) with hs
  have hwn : w ((A.inf w *ᵥ z) j) = ‖s‖ := (InfinitePlace.norm_embedding_eq w _).symm
  have he := Real.exp_pos (-b w j)
  rw [hwn]
  by_cases hw : w.IsReal
  · have h := prodMulDistribHprod (Sum.inl ⟨w, hw⟩, j)
    rw [matrixIndexEqExp, indexEq_8] at h
    have hsre : ‖s‖ = |s.re| := by
      rw [hs, ← embedding_of_isReal_apply hw, Complex.norm_real, Real.norm_eq_abs,
        Complex.ofReal_re]
    have continuousAux_99 := hc (Sum.inl ⟨w, hw⟩) rfl
    simp only [indexInfinitePlace, indexAux_6, Complex.reLm_coe] at h
    rw [abs_mul, abs_of_pos he, ← hs] at h
    rw [hsre]
    have h0 : 0 ≤ Real.exp (-b w j) * |s.re| := mul_nonneg he.le (abs_nonneg _)
    linarith
  · have hcx := not_isReal_iff_isComplex.1 hw
    have h0 := prodMulDistribHprod (Sum.inr (⟨w, hcx⟩, 0), j)
    have h1 := prodMulDistribHprod (Sum.inr (⟨w, hcx⟩, 1), j)
    rw [matrixIndexEqExp, indexEq_8] at h0 h1
    simp only [indexInfinitePlace, indexAux_6, Complex.reLm_coe, Complex.imLm_coe] at h0 h1
    simp only [Fin.isValue, if_true, one_ne_zero, if_false, Complex.reLm_coe,
      Complex.imLm_coe] at h0 h1
    rw [abs_mul, abs_of_pos he, ← hs] at h0 h1
    have kAux := hc (Sum.inr (⟨w, hcx⟩, 0)) rfl
    have algMap148 := hc (Sum.inr (⟨w, hcx⟩, 1)) rfl
    have hn := Complex.norm_le_abs_re_add_abs_im s
    have := mul_le_mul_of_nonneg_left hn he.le
    linarith
/-- 改写后证明lam为正。 -/
theorem lamPos_3 (A : FCS K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hS : LinearIndependentLamCond A a b x lam) (hA : ∀ w, (A.inf w).det ≠ 0) (i : Fin n) : 0 < lam i := by
  obtain ⟨hli, hk⟩ := hS
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hx0 : x i ≠ 0 := hli.ne_zero i
  have hAevalEqZero : A.inf w *ᵥ x i ≠ 0 := fun h => hx0 (Matrix.eq_zero_of_mulVec_eq_zero (hA w) h)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hAevalEqZero
  have hpos : 0 < w ((A.inf w *ᵥ x i) j) := InfinitePlace.pos_iff.2 (by simpa using hj)
  rw [(hk i).2.1]
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hpos) (expBound_20 A b (x i) w j)
/-- 用反证法证明乘积的上界。 -/
theorem lamLeExp_2 (hP : MatrixEquivCond) (A : FCS K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hS : LinearIndependentLamCond A a b x lam) (hA : ∀ w, (A.inf w).det ≠ 0)
    (hT : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) {h₁ : ℝ}
    (hh : ∀ w i j, house (A.inf w i j) ≤ Real.exp h₁) (hn : 0 < n) :
    (∏ i, lam i / (2 * n * 2 ^ n)) ^ Module.finrank ℚ K ≤
      Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, b w j) *
        (((Module.finrank ℚ K * n).factorial : ℝ) *
          (2 * n * Real.exp h₁) ^ (Module.finrank ℚ K * n)) *
        ((∏ v ∈ A.T, ∏ i, idealAbsNorm_2 v ^ a v i) * Real.sqrt |(discr K : ℝ)| ^ n) := by
  obtain ⟨L, hd, hz, hStarProjectionApplyMemEq, hNotIsRealIffIsComplex⟩ := discreteTopologyLeSqrt A a hT
  have hlam := lamPos_3 A a b x lam hS hA
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  set π := equivPerm_16 hP A b x with hπ
  set c0 : ℝ := 2 * n * 2 ^ n with hc0
  have hCeilPosEq : 0 < c0 := by positivity
  set ρ : index K × Fin n → ℝ := fun p => lam ((π (indexInfinitePlace p.1)).symm p.2) / c0 with hρ
  have hDominantModulusEqLtOfLeOfNe : ∀ p, 0 < ρ p := fun p => div_pos (hlam _) hCeilPosEq
  have hG : (matrixIndex_2 A b).det ≠ 0 := by
    rw [matrixIndex_2, det_mul, det_diagonal]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun p _ => (Real.exp_pos _).ne')
      (linearMapNeZero_2 A hA)
  have hmainA := prodLeDet L (matrixIndex_2 A b) hG ρ hDominantModulusEqLtOfLeOfNe (fun y hy prodMulDistribHprod => by
    obtain ⟨z, hNotIsRealIffIsComplex_2, rfl⟩ := hStarProjectionApplyMemEq y hy
    by_contra hy0
    have hz0Aux : z ≠ 0 := fun h => hy0 (by rw [h, map_zero])
    refine posOfNeZeroHaveI hP A a b x lam hS z hNotIsRealIffIsComplex_2 hz0Aux fun w i => ?_
    have h := expLtMul_2 A b z ρ prodMulDistribHprod w (π w i) (lam i / c0) (fun τ hτ => by
      simp only [hρ, hτ, Equiv.symm_apply_apply, le_refl])
    calc _ < 2 * (lam i / c0) := h
      _ = lam i / (n * 2 ^ n) := by rw [hc0]; field_simp)
  have hL : ∏ p, ρ p = (∏ i, lam i / c0) ^ Module.finrank ℚ K := by
    rw [Fintype.prod_prod_type]
    have h1 : ∀ τ : index K, ∏ j, ρ (τ, j) = ∏ i, lam i / c0 := fun τ =>
      Equiv.prod_comp (π (indexInfinitePlace τ)).symm (fun i => lam i / c0)
    rw [prod_congr rfl fun τ _ => h1 τ, prod_const, card_univ, cardEqFinrank_4]
  have hdetAux := linearMapToMatrix A hh
  rw [Fintype.card_prod, cardEqFinrank_4, Fintype.card_fin] at hdetAux
  rw [hL, matrixIndexDet_3] at hmainA
  refine hmainA.trans (mul_le_mul (mul_le_mul_of_nonneg_left hdetAux (Real.exp_pos _).le) hNotIsRealIffIsComplex
    (ZLattice.covolume_pos L _).le (by positivity))
end Arithmetic.Roth.Subspace
end
end

/- P.M33021 -/
/- 先乘上各有限位的贡献，再取对数。正性条件保证每一次对数展开都有效。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Finset
/-- 由线性关系推出对数的上界。 -/
private theorem logBound_73 (m : ℕ) : Real.log m ≤ m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · have := Real.log_le_sub_one_of_pos (Nat.cast_pos.2 h : (0 : ℝ) < m)
    linarith
/-- 整理多项式得对数的上界。 -/
private theorem logBd38 (m : ℕ) : Real.log (m.factorial : ℝ) ≤ (m : ℝ) ^ 2 := by
  have h1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have h2 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos m) h1
  rw [Real.log_pow] at h2
  calc Real.log (m.factorial : ℝ) ≤ m * Real.log m := h2
    _ ≤ m * m := mul_le_mul_of_nonneg_left (logBound_73 m) (Nat.cast_nonneg _)
    _ = (m : ℝ) ^ 2 := by ring
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_850 (n R d : ℕ) :
    5 * d * n ^ 2 + d ^ 2 * n ^ 2 ≤ kappa34 n R d ∧ d * n ≤ kappa34 n R d ∧
      n ≤ kappa34 n R d ∧
      (d * d + d * R ^ n) * n ^ 2 + d * n ^ 2 ≤ kappa34 n R d ∧
      (d * d + d * R ^ n) * n ≤ kappa34 n R d := by
  set X := R ^ n with hX
  set Q := (n + 1) ^ 2 * (d + 1) ^ 2 * (X + d + 2) with hQ
  have hC : kappa34 n R d = 6 * Q := rfl
  have hn2 : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hn1 : n ≤ (n + 1) ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero (n + 1))
  have hd1Aux : d ≤ (d + 1) ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero (d + 1))
  have cardAux_132 : d * (d + X + 1) ≤ (d + 1) ^ 2 * (X + d + 2) := Nat.mul_le_mul hd1Aux (by omega)
  have hPowEqMulLeMul_9 : d * (d + X) ≤ (d + 1) ^ 2 * (X + d + 2) := Nat.mul_le_mul hd1Aux (by omega)
  have hPowEqHiter : d * (d + 5) ≤ 6 * (d + 1) ^ 2 := by
    calc d * (d + 5) ≤ (d + 1) * (6 * (d + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6 * (d + 1) ^ 2 := by ring
  have hd : d ≤ (d + 1) ^ 2 * (X + d + 2) :=
    le_trans hd1Aux (Nat.le_mul_of_pos_right _ (by omega))
  have hQ1Aux : (n + 1) ^ 2 * (d + 1) ^ 2 ≤ Q := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc 5 * d * n ^ 2 + d ^ 2 * n ^ 2 = (d * (d + 5)) * n ^ 2 := by ring
      _ ≤ (6 * (d + 1) ^ 2) * (n + 1) ^ 2 := Nat.mul_le_mul hPowEqHiter hn2
      _ = 6 * ((n + 1) ^ 2 * (d + 1) ^ 2) := by ring
      _ ≤ 6 * Q := Nat.mul_le_mul_left _ hQ1Aux
      _ = _ := hC.symm
  · calc d * n ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul hd hn1
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc n ≤ (n + 1) ^ 2 := hn1
      _ ≤ (n + 1) ^ 2 * ((d + 1) ^ 2 * (X + d + 2)) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc (d * d + d * X) * n ^ 2 + d * n ^ 2 = (d * (d + X + 1)) * n ^ 2 := by ring
      _ ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul cardAux_132 hn2
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc (d * d + d * X) * n = (d * (d + X)) * n := by ring
      _ ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul hPowEqMulLeMul_9 hn1
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
set_option maxHeartbeats 1500000 in
/-- 由线性关系推出kappa34。 -/
theorem lamLog (hP : MatrixEquivCond) : NumFieldFinrankCond_30 kappa34 := by
  intro n R d K _ _ hd L h₁ hL hh T infinitePlaceAux_42 submoduleZMod_2 hF a b x lam hS
  have hLogEq_31 : 0 ≤ Real.log |(discr K : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (NumberField.discr_ne_zero (K := K))
    exact_mod_cast this
  have hs1 : 1 ≤ logDiscr_5 K h₁ := by unfold logDiscr_5; linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hV : infinitePlaceMult_3 (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b = 0 := by simp [infinitePlaceMult_3]
    rw [hV]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Real.log_one, mul_zero, add_zero,
      abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hInfMatrixDistinct : ∀ w, ((FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2).inf w).det ≠ 0 := fun w =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_row_iff_isUnit
      (A := Matrix.of fun i j => L (infinitePlaceAux_42 w i) j)).mp (hF.1 w))).ne_zero
  have hlam := lamPos_3 _ a b x lam hS hInfMatrixDistinct
  have hPosOfMulPosRightEq : 0 < ∏ j, lam j := prod_pos fun j _ => hlam j
  have hNpos : ∀ v : FinitePlace K, 0 < idealAbsNorm_2 v := fun v => lt_trans one_pos (oneStrictBound_11 v)
  have hProdPosEq_2 : 0 < ∏ v ∈ T, ∏ i, idealAbsNorm_2 v ^ a v i :=
    prod_pos fun v _ => prod_pos fun i _ => pow_pos (hNpos v) _
  have hLogEq_147 : Real.log (∏ v ∈ T, ∏ i, idealAbsNorm_2 v ^ a v i) =
      ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (idealAbsNorm_2 v) := by
    rw [Real.log_prod fun v _ => (prod_pos fun i _ => pow_pos (hNpos v) _).ne']
    refine sum_congr rfl fun v _ => ?_
    rw [Real.log_prod fun i _ => (pow_pos (hNpos v) _).ne']
    exact sum_congr rfl fun i _ => Real.log_pow _ _
  have hV : infinitePlaceMult_3 (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b =
      (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
        Real.log (∏ v ∈ T, ∏ i, idealAbsNorm_2 v ^ a v i) := by
    rw [hLogEq_147]; rfl
  have hBaseEq_5 := infinitePlaceLeFactorial (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b x lam hS
  have hRangeOrderOf := oneLeFactorial_2 L h₁ hL hh T infinitePlaceAux_42 submoduleZMod_2 hF
  rw [hd] at hBaseEq_5 hRangeOrderOf
  have hF0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hProdBound : ∏ v ∈ T, ∏ i, idealAbsNorm_2 v ^ a v i ≤
      ((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
        ((n.factorial : ℝ) ^ d * Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) *
          (∏ j, lam j) ^ d) := by
    calc ∏ v ∈ T, ∏ i, idealAbsNorm_2 v ^ a v i ≤
          (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
            ((∏ w : InfinitePlace K, w ((FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2).inf w).det ^ w.mult) *
              ∏ v ∈ T, v ((FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2).fin v).det)) *
            ∏ v ∈ T, ∏ i, idealAbsNorm_2 v ^ a v i := le_mul_of_one_le_left hProdPosEq_2.le hRangeOrderOf
      _ = ((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
            ((∏ w : InfinitePlace K, w ((FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2).inf w).det ^ w.mult) *
              (∏ v ∈ T, v ((FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2).fin v).det) *
              ∏ v ∈ T, ∏ i, idealAbsNorm_2 v ^ a v i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hBaseEq_5
            (pow_nonneg (mul_nonneg hF0.le (Real.exp_pos _).le) _)
  have hByEq_46 := lamLeExp_2 hP (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b x lam hS hInfMatrixDistinct
    (fun v _ i j => (hL _ _).1) (fun w i j => (hL _ _).2) hn
  rw [hd] at hByEq_46
  set P := ∏ j, lam j with hPdef
  set NT := ∏ v ∈ T, ∏ i, idealAbsNorm_2 v ^ a v i with logMulAux
  set CoeffZero := ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i with hSb
  set MatrixPosDefCond := Real.log |(discr K : ℝ)| with hderivLift
  set F := (n.factorial : ℝ) with hArgEq
  set ValuationMatrixCondition := F * Real.exp (n * h₁) with hLogHeightEqLogHeightNonneg
  set c0 : ℝ := 2 * n * 2 ^ n with matroidAux_15
  set AddSubgroupDiffDifferentiableData := ((d * n).factorial : ℝ) with factorialAux_191
  set subgroupAux_4 := (2 * n * Real.exp h₁) ^ (d * n) with subgroupExp
  set sa3 := Real.sqrt |(discr K : ℝ)| ^ n with subalgebraSqrt
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hdn : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h2n : (0 : ℝ) < 2 * n := by have : (0 : ℝ) < n := Nat.cast_pos.2 hn; linarith
  have hc0 : 0 < c0 := mul_pos h2n (pow_pos two_pos n)
  have hFa : 0 < AddSubgroupDiffDifferentiableData := by rw [factorialAux_191]; exact_mod_cast Nat.factorial_pos _
  have inlAux_58 : 0 < subgroupAux_4 := pow_pos (mul_pos h2n (Real.exp_pos _)) _
  have hsq : 0 < Real.sqrt |(discr K : ℝ)| := Real.sqrt_pos.2 (abs_pos.2
    (by exact_mod_cast NumberField.discr_ne_zero (K := K)))
  have hSqImpl : 0 < sa3 := pow_pos hsq n
  have hMulPosEq_7 : 0 < ValuationMatrixCondition := mul_pos hF0 (Real.exp_pos _)
  have hupAux : P ^ d / (c0 ^ n) ^ d ≤ Real.exp (-CoeffZero) * (AddSubgroupDiffDifferentiableData * subgroupAux_4) * (NT * sa3) := by
    have h := hByEq_46
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, div_pow] at h
    exact h
  have hup2 : P ^ d ≤ (c0 ^ n) ^ d * (Real.exp (-CoeffZero) * (AddSubgroupDiffDifferentiableData * subgroupAux_4) * (NT * sa3)) := by
    rwa [div_le_iff₀ (pow_pos (pow_pos hc0 n) d), mul_comm] at hupAux
  have hR1 : 0 < Real.exp (-CoeffZero) * (AddSubgroupDiffDifferentiableData * subgroupAux_4) := mul_pos (Real.exp_pos _) (mul_pos hFa inlAux_58)
  have hR2Impl : 0 < NT * sa3 := mul_pos hProdPosEq_2 hSqImpl
  have hLogLePow_15 : Real.log ((c0 ^ n) ^ d * (Real.exp (-CoeffZero) * (AddSubgroupDiffDifferentiableData * subgroupAux_4) * (NT * sa3))) =
      Real.log ((c0 ^ n) ^ d) + -CoeffZero + Real.log AddSubgroupDiffDifferentiableData + Real.log subgroupAux_4 + Real.log NT + Real.log sa3 := by
    rw [Real.log_mul (pow_pos (pow_pos hc0 n) d).ne' (mul_pos hR1 hR2Impl).ne',
      Real.log_mul hR1.ne' hR2Impl.ne', Real.log_mul (Real.exp_pos _).ne' (mul_pos hFa inlAux_58).ne',
      Real.log_exp, Real.log_mul hFa.ne' inlAux_58.ne', Real.log_mul hProdPosEq_2.ne' hSqImpl.ne']
    ring
  have hLogEq_189 : Real.log ((c0 ^ n) ^ d) = ((n : ℝ) * d) * Real.log c0 := by
    rw [← pow_mul, Real.log_pow]
    push_cast
    ring
  have hLogEq_209 : Real.log subgroupAux_4 = ((d : ℝ) * n) * (Real.log (2 * n) + h₁) := by
    rw [subgroupExp, Real.log_pow, Real.log_mul h2n.ne' (Real.exp_pos _).ne', Real.log_exp]
    push_cast
    ring
  have hLogEqMul : Real.log sa3 = n * (MatrixPosDefCond / 2) := by
    rw [subalgebraSqrt, Real.log_pow, Real.log_sqrt (abs_nonneg _)]
  have hLogLeLogEq_2 := Real.log_le_log (pow_pos hPosOfMulPosRightEq d) hup2
  rw [Real.log_pow, hLogLePow_15, hLogEq_189, hLogEq_209, hLogEqMul] at hLogLeLogEq_2
  have hL1Aux : 0 < F ^ d * Real.exp CoeffZero := mul_pos (pow_pos hF0 d) (Real.exp_pos _)
  have hL2 : 0 < F ^ d * Real.exp CoeffZero * P ^ d := mul_pos hL1Aux (pow_pos hPosOfMulPosRightEq d)
  have hCoeffEq_30 := Real.log_le_log hProdPosEq_2 hProdBound
  rw [Real.log_mul (pow_pos hMulPosEq_7 _).ne' hL2.ne', Real.log_pow, Real.log_mul hL1Aux.ne'
      (pow_pos hPosOfMulPosRightEq d).ne', Real.log_mul (pow_pos hF0 d).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_pow, Real.log_pow, hLogHeightEqLogHeightNonneg, Real.log_mul hF0.ne' (Real.exp_pos _).ne',
    Real.log_exp] at hCoeffEq_30
  push_cast at hCoeffEq_30
  have hOutDistinct : Real.log F ≤ (n : ℝ) ^ 2 := logBd38 n
  have hLogEqBy_117 : Real.log AddSubgroupDiffDifferentiableData ≤ ((d : ℝ) * n) ^ 2 := by
    have := logBd38 (d * n)
    push_cast at this
    exact this
  have hLogEqBy_35 : Real.log (2 * n) ≤ 2 * n := by
    have := logBound_73 (2 * n)
    push_cast at this
    exact this
  have hl2Aux : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hLogEqLogNonneg_21 : Real.log c0 ≤ 3 * n := by
    rw [matroidAux_15, Real.log_mul h2n.ne' (pow_pos two_pos n).ne', Real.log_pow]
    have := mul_le_mul_of_nonneg_left hl2Aux hnn
    linarith
  obtain ⟨mat10, rNeEval, qc, fderivGt, ofRealEq_5⟩ := powBoundAux_850 n R d
  set addSubgroupAux_2 : ℝ := (kappa34 n R d : ℝ) with hCr
  have aevalMemSubmodule : (5 * d * n ^ 2 + d ^ 2 * n ^ 2 : ℝ) ≤ addSubgroupAux_2 := by rw [hCr]; exact_mod_cast mat10
  have normLeC : ((d : ℝ) * n) ≤ addSubgroupAux_2 := by rw [hCr]; exact_mod_cast rNeEval
  have rc : (n : ℝ) ≤ addSubgroupAux_2 := by rw [hCr]; exact_mod_cast qc
  have fractionMap : (((d : ℝ) * d + d * (R : ℝ) ^ n) * n ^ 2 + d * n ^ 2 : ℝ) ≤ addSubgroupAux_2 := by
    rw [hCr]; exact_mod_cast fderivGt
  have re : (((d : ℝ) * d + d * (R : ℝ) ^ n) * n : ℝ) ≤ addSubgroupAux_2 := by rw [hCr]; exact_mod_cast ofRealEq_5
  have hC0Aux : 0 ≤ addSubgroupAux_2 := Nat.cast_nonneg _
  have hCs : addSubgroupAux_2 * (1 + h₁ + MatrixPosDefCond) = addSubgroupAux_2 + addSubgroupAux_2 * h₁ + addSubgroupAux_2 * MatrixPosDefCond := by ring
  have hAddSubgroupEqMulNonneg : 0 ≤ addSubgroupAux_2 * MatrixPosDefCond := mul_nonneg hC0Aux hLogEq_31
  rw [hV]
  unfold logDiscr_5
  rw [← hderivLift, abs_le]
  constructor
  ·
    set PadEtaleLamMvPolyMvPowerData : ℝ := (d : ℝ) * d + d * (R : ℝ) ^ n with hMulEqJ
    have k1A : -(d * Real.log P + (CoeffZero - Real.log NT)) ≤
        PadEtaleLamMvPolyMvPowerData * (Real.log F + n * h₁) + d * Real.log F := by linarith
    have k2A : PadEtaleLamMvPolyMvPowerData * (Real.log F + n * h₁) + d * Real.log F ≤
        (PadEtaleLamMvPolyMvPowerData * n ^ 2 + d * n ^ 2) + (PadEtaleLamMvPolyMvPowerData * n) * h₁ := by
      have e1 : PadEtaleLamMvPolyMvPowerData * Real.log F ≤ PadEtaleLamMvPolyMvPowerData * n ^ 2 := mul_le_mul_of_nonneg_left hOutDistinct (by positivity)
      have e2 : (d : ℝ) * Real.log F ≤ d * n ^ 2 := mul_le_mul_of_nonneg_left hOutDistinct hdn
      have e3A : PadEtaleLamMvPolyMvPowerData * (Real.log F + n * h₁) = PadEtaleLamMvPolyMvPowerData * Real.log F + (PadEtaleLamMvPolyMvPowerData * n) * h₁ := by ring
      linarith
    have k3 : (PadEtaleLamMvPolyMvPowerData * n ^ 2 + d * n ^ 2) + (PadEtaleLamMvPolyMvPowerData * n) * h₁ ≤ addSubgroupAux_2 + addSubgroupAux_2 * h₁ := by
      have e4 : (PadEtaleLamMvPolyMvPowerData * n) * h₁ ≤ addSubgroupAux_2 * h₁ := mul_le_mul_of_nonneg_right re hh
      linarith
    linarith
  ·
    have k1A : (d : ℝ) * Real.log P + (CoeffZero - Real.log NT) ≤ ((n : ℝ) * d) * Real.log c0 +
        Real.log AddSubgroupDiffDifferentiableData + ((d : ℝ) * n) * (Real.log (2 * n) + h₁) + n * (MatrixPosDefCond / 2) := by linarith
    have e1 : ((n : ℝ) * d) * Real.log c0 ≤ ((n : ℝ) * d) * (3 * n) :=
      mul_le_mul_of_nonneg_left hLogEqLogNonneg_21 (mul_nonneg hnn hdn)
    have e2 : ((d : ℝ) * n) * (Real.log (2 * n) + h₁) ≤ ((d : ℝ) * n) * (2 * n + h₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hdn hnn)
    have e3A : ((n : ℝ) * d) * (3 * n) + ((d : ℝ) * n) ^ 2 + ((d : ℝ) * n) * (2 * n + h₁) =
        (5 * d * n ^ 2 + d ^ 2 * n ^ 2 : ℝ) + ((d : ℝ) * n) * h₁ := by ring
    have e4 : ((d : ℝ) * n) * h₁ ≤ addSubgroupAux_2 * h₁ := mul_le_mul_of_nonneg_right normLeC hh
    have e5 : (n : ℝ) * (MatrixPosDefCond / 2) ≤ addSubgroupAux_2 * MatrixPosDefCond := by
      have : (n : ℝ) * MatrixPosDefCond ≤ addSubgroupAux_2 * MatrixPosDefCond := mul_le_mul_of_nonneg_right rc hLogEq_31
      have : (0 : ℝ) ≤ n * MatrixPosDefCond := mul_nonneg hnn hLogEq_31
      linarith
    linarith
end Arithmetic.Roth.Subspace
end
end

/- P.M87411 -/
/- 在数域上按逐次极小值排列独立向量，显式估计局部权重与判别式对高度的贡献。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
open Matrix hiding zpow_neg
set_option maxHeartbeats 1600000 in
/-- 分情形证明ArithRothCond_15。 -/
theorem lamLogDiscr : ArithRothCond_15 := by
  intro IsUnitSubmonoidCond C₃ finitePlace_24 hH hM hE hCB hclosedAux_2 hDU argumentAux_12 n R d s u hn K _ _ hd L h₁ hL hh₁ T infinitePlaceAux_42 submoduleZMod_2 hLinearIndependentGt a b x lam
    hminAux h S₀ hCard4 hb hV k hk hk1Aux hMatBd hG
  classical
  set X := logDiscr_5 K h₁ + Real.log (idealAbsNorm T) + S₀ with hX
  set smCompletion : ℝ := (kappa37 IsUnitSubmonoidCond C₃ finitePlace_24 n R d s u : ℝ) with hOneLeMul_4
  set realAux_131 := IsUnitSubmonoidCond (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u with orderEmbOfFinAux
  have hd1Aux : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Module.finrank_pos.ne'
  have hd0Aux : (0 : ℝ) ≤ d := by linarith
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
    rw [← Int.cast_abs]
    exact_mod_cast this
  have hT0Aux : 0 ≤ Real.log (idealAbsNorm T) := by
    apply Real.log_nonneg
    unfold idealAbsNorm
    calc (1 : ℝ) = ∏ v ∈ T, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun v _ => by
        have : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
          rw [Ne, Ideal.absNorm_eq_zero_iff]
          exact v.maximalIdeal.ne_bot
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have hOneLeSz : 1 ≤ logDiscr_5 K h₁ := by simp only [logDiscr_5]; linarith
  have hLogDiscrEq_2 : h₁ ≤ X := by simp only [hX, logDiscr_5]; linarith
  have hLogDiscrEq : logDiscr_5 K h₁ ≤ X := by simp only [hX]; linarith
  have hOrderEmbOfFin_2 : S₀ ≤ X := by simp only [hX]; linarith
  have hX1 : 1 ≤ X := by linarith
  have hValuePos_31 : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have hCastNonnegEq_9 : (0 : ℝ) ≤ finitePlace_24 n R d := Nat.cast_nonneg _
  have hCastNonnegEq_13 : (0 : ℝ) ≤ realAux_131 := Nat.cast_nonneg _
  have hfac1 : (1 : ℝ) ≤ n.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hR0Aux : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hAppendEqBy : ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + realAux_131) ≤ smCompletion := by
    have hsum : (realAux_131 : ℝ) ≤ ∑ j ∈ Finset.range n,
        (IsUnitSubmonoidCond (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) :=
      Finset.single_le_sum
        (f := fun j => (IsUnitSubmonoidCond (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr hk)
    have e1 : ((n : ℝ) + 2) ^ 2 ≤ ((n : ℝ) + R + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + realAux_131)
        ≤ ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + R + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + ∑ j ∈ Finset.range n,
            (IsUnitSubmonoidCond (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ)) := by
          gcongr
      _ = smCompletion := by
          simp only [hOneLeMul_4, kappa37]
          push_cast
          ring
  have hAddEq_40 : (1 : ℝ) ≤ (C₃ n R d : ℝ) + finitePlace_24 n R d + 1 := by linarith
  have hP1 : 1 ≤ ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) := by
    have h2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hAddEq_40 h2) h3
  have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith
  have hP2 : 1 ≤ ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hP1 (by linarith)
  have hFactorialEqBy_3 : ((n.factorial : ℝ) + 1) * realAux_131 ≤ smCompletion := by
    refine le_trans ?_ hAppendEqBy
    have e2 : 1 ≤ ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
        ((s : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hP1 hs1
    calc ((n.factorial : ℝ) + 1) * realAux_131 ≤ ((n.factorial : ℝ) + 1) * (1 + realAux_131) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((s : ℝ) + 1)) *
          (((n.factorial : ℝ) + 1) * (1 + realAux_131)) := le_mul_of_one_le_left (by positivity) e2
      _ = _ := by ring
  have hOrderEmbOfFin : ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) ≤ smCompletion := by
    refine le_trans ?_ hAppendEqBy
    have e2 : 1 ≤ ((s : ℝ) + 1) * (1 + realAux_131) := one_le_mul_of_one_le_of_one_le hs1 (by linarith)
    calc ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1)
        ≤ (((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1)) * (((s : ℝ) + 1) * (1 + realAux_131)) :=
          le_mul_of_one_le_right (by linarith) e2
      _ = _ := by ring
  have hFactorialEqBy_4 : 2 * ((s : ℝ) + 1) * n.factorial * ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) ≤ smCompletion := by
    refine le_trans ?_ hAppendEqBy
    have t1 : 2 * (n.factorial : ℝ) ≤ ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((n.factorial : ℝ) + 1) *
        (1 + realAux_131) := by
      have a1 : (2 : ℝ) ≤ (d : ℝ) + 1 := by linarith
      have a2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
      have a3 : (n.factorial : ℝ) ≤ n.factorial + 1 := by linarith
      have a4A : (1 : ℝ) ≤ 1 + realAux_131 := by linarith
      calc 2 * (n.factorial : ℝ) = 1 * 2 * n.factorial * 1 := by ring
        _ ≤ _ := by gcongr
    calc 2 * ((s : ℝ) + 1) * n.factorial * ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1)
        = (((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((s : ℝ) + 1)) * (2 * n.factorial) := by ring
      _ ≤ (((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((s : ℝ) + 1)) * (((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * (1 + realAux_131)) := mul_le_mul_of_nonneg_left t1 (by positivity)
      _ = _ := by ring
  have hG1Aux : 1 ≤ smCompletion := le_trans hP2 hOrderEmbOfFin
  have hGX : smCompletion * X ≤ h := hG
  have hMvPolyEq_7 : X ≤ h := le_trans (le_mul_of_one_le_left (by linarith) hG1Aux) hGX
  have listHeightLog : 0 < h := by linarith
  have hn0Aux : 0 < n := by omega
  have hmono : Monotone lam := hminAux.monotoneLam
  have hx0 := (hminAux.2 ⟨0, hn0Aux⟩).1
  have hLamNonneg_2 := expLeInfMatrix hclosedAux_2 hL hh₁ T infinitePlaceAux_42 submoduleZMod_2 hLinearIndependentGt.1 b (h + S₀) hb (x ⟨0, hn0Aux⟩) hx0.1
    (hminAux.1.ne_zero _)
  rw [← (hminAux.2 ⟨0, hn0Aux⟩).2.1, hd] at hLamNonneg_2
  have hExpPos : 0 < Real.exp (-(h + S₀)) *
      (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d + 1))⁻¹ := by positivity
  have hLamEqLtOfLtOfLe_2 : 0 < lam ⟨0, hn0Aux⟩ := lt_of_lt_of_le hExpPos hLamNonneg_2
  have hLamEq_14 : ∀ i, 0 < lam i := fun i =>
    lt_of_lt_of_le hLamEqLtOfLtOfLe_2 (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  have hLogEqLogNonneg_49 : 0 ≤ Real.log n.factorial := Real.log_nonneg hfac1
  have hLogBound_70 : -(h + S₀) - ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤
      Real.log (lam ⟨0, hn0Aux⟩) := by
    have := Real.log_le_log hExpPos hLamNonneg_2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_inv, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
    push_cast at this
    linarith
  have hLogEq_79 : ∀ i, Real.log (lam ⟨0, hn0Aux⟩) ≤ Real.log (lam i) := fun i =>
    Real.log_le_log hLamEqLtOfLtOfLe_2 (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  set logLam_2 := ∑ i, Real.log (lam i) with hLEqLog
  have hMk := hM n R d K hd L h₁ hL hh₁ T infinitePlaceAux_42 submoduleZMod_2 hLinearIndependentGt a b x lam hminAux
  rw [Real.log_prod (s := Finset.univ) (f := lam) (fun i _ => (hLamEq_14 i).ne')] at hMk
  have hVMemL : (d : ℝ) * logLam_2 + infinitePlaceMult_3 (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b ≤ C₃ n R d * logDiscr_5 K h₁ :=
    (abs_le.mp hMk).2
  have hLogDiscrEqBy_2 : logLam_2 ≤ R * h + S₀ + C₃ n R d * logDiscr_5 K h₁ := by
    have h2 : (C₃ n R d : ℝ) * logDiscr_5 K h₁ ≤ d * (C₃ n R d * logDiscr_5 K h₁) :=
      le_mul_of_one_le_left (mul_nonneg hValuePos_31 (by linarith)) hd1Aux
    have : (d : ℝ) * logLam_2 ≤ d * (R * h + S₀ + C₃ n R d * logDiscr_5 K h₁) := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have hSubEq_9 : k - 1 < n := by omega
  set completionE := Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, hSubEq_9⟩) with completionEqLog
  have hMatrixBound_10 : h / ((s : ℝ) + 1) ≤ completionE := hMatBd
  have hCompletionEqPos : 0 ≤ completionE := le_trans (div_nonneg listHeightLog.le (by positivity)) hMatrixBound_10
  obtain ⟨g, π, hByEq_31, hSubmodZModLam, hMatrixPolyBound⟩ := hE n R d K hd L h₁ hL hh₁ T infinitePlaceAux_42 submoduleZMod_2 hLinearIndependentGt a b x lam hminAux
  have hSumEq_12 : ∀ j, ∃ t : Fin n → K, (∀ i, j ≤ i → t i = 0) ∧ g j = x j + ∑ i, t i • x i :=
    fun j => by
      obtain ⟨t, -, ht0Aux, hgjAux⟩ := hSubmodZModLam j
      exact ⟨t, ht0Aux, hgjAux⟩
  have hDimEqEq := dimEq_7 hSumEq_12 k hk.le
  obtain ⟨ξ, y, hValueNeZero_17, hOrderEmbOfFin_3, hOrderEmbOfFin_4, hGt_13, hyJImpl⟩ :=
    argumentAux_12 K n k hk g (linearIndependentAux_3 hminAux.1 hSumEq_12)
  have hp1 : 1 ≤ n - k := by omega
  have hkp : k + (n - k) = n := by omega
  have hgint : ∀ j i, IsIntegral ℤ (g j i) := fun j i => (hByEq_31 j).1 i
  have hIsIntegralEq_2 : ∀ c i, IsIntegral ℤ (y c i) := fun c i => by
    obtain ⟨J, hJA, -, hyc⟩ := hyJImpl c
    rw [hyc]
    exact isIntegralDet _ fun _ _ => hgint _ _
  let y' : Fin (n.choose (n - k) - 1) → Fin (n.choose (n - k)) → 𝓞 K :=
    fun c i => ⟨y c i, hIsIntegralEq_2 c i⟩
  have hIntervalIntegrableEqBy : ∀ r j, IsIntegral ℤ (L r j) := fun r j => (hL r j).1
  have hOnePointDistinct : ∀ w, (oneMod19 L (infinitePlaceAux_42 w)).det ≠ 0 := fun w => detNeZero_5 (hLinearIndependentGt.1 w)
  have hMatrixEq_5 : ∀ v ∈ T, (oneMod19 L (submoduleZMod_2 v)).det ≠ 0 :=
    fun v hvAux => detNeZero_5 (hLinearIndependentGt.2 v hvAux)
  let expSymElim : Finset (Fin n) :=
    Finset.univ.image fun a : Fin (n - k) => (⟨k + a.val, by have := a.isLt; omega⟩ : Fin n)
  let cond : InfinitePlace K → Fin (n.choose (n - k)) → Prop := fun w I =>
    Finset.univ.image (fun a => (π w).symm (cardFin n (n - k) I a)) = expSymElim
  let rat : ℝ := lam ⟨k - 1, hSubEq_9⟩ / lam ⟨k, hk⟩
  let F : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I => if cond w I then rat else 1
  let valLePow : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I =>
    (n - k).factorial * Real.exp (finitePlace_24 n R d * logDiscr_5 K h₁) ^ (n - k) *
      (∏ j, Real.exp (b w (cardFin n (n - k) I j))) *
      ((∏ j, lam ((π w).symm (cardFin n (n - k) I j))) * F w I)
  have hIsRatEq : 0 < rat := div_pos (hLamEq_14 _) (hLamEq_14 _)
  have hRatEqDivLeOne : rat ≤ 1 := (div_le_one (hLamEq_14 _)).mpr (hmono (Fin.mk_le_mk.mpr (Nat.sub_le k 1)))
  have hF0 : ∀ w I, 0 < F w I := fun w I => by
    simp only [F]
    split_ifs
    · exact hIsRatEq
    · exact one_pos
  have hbd0 : ∀ w I, 0 < valLePow w I := fun w I => by
    have hP : 0 < ∏ j, lam ((π w).symm (cardFin n (n - k) I j)) :=
      Finset.prod_pos fun _ _ => hLamEq_14 _
    exact mul_pos (mul_pos (by positivity) (Finset.prod_pos fun _ _ => Real.exp_pos _))
      (mul_pos hP (hF0 w I))
  have hinj : ∀ (w : InfinitePlace K) (I : Fin (n.choose (n - k))),
      Function.Injective fun a => (π w).symm (cardFin n (n - k) I a) :=
    fun w I => (π w).symm.injective.comp (injectiveAux_41 n (n - k) I)
  have hwy : ∀ w I c, w ((matrixAux_120 (n - k) (oneMod19 L (infinitePlaceAux_42 w)) *ᵥ y c) I) ≤ valLePow w I := by
    intro w I c
    obtain ⟨J, hJA, range117, hyc⟩ := hyJImpl c
    rw [hyc, ← (hCB K n (n - k) (oneMod19 L (infinitePlaceAux_42 w)) (oneMod19 L (infinitePlaceAux_42 w))).2.2]
    have hdetAux := hclosedAux_2 K w.1 (n - k)
      (Matrix.of fun a b' => (oneMod19 L (infinitePlaceAux_42 w) *ᵥ g (J.orderEmbOfFin hJA b')) (cardFin n (n - k) I a))
      (fun a => Real.exp (b w (cardFin n (n - k) I a)))
      (fun a => lam ((π w).symm (cardFin n (n - k) I a))) (fun b' => lam (J.orderEmbOfFin hJA b'))
      (Real.exp (finitePlace_24 n R d * logDiscr_5 K h₁))
      (Real.exp_pos _).le (fun _ => (Real.exp_pos _).le) (fun _ => (hLamEq_14 _).le)
      (fun _ => (hLamEq_14 _).le) (fun a b' => by
        have h1 := hMatrixPolyBound w ((π w).symm (cardFin n (n - k) I a)) (J.orderEmbOfFin hJA b')
        rw [Equiv.apply_symm_apply, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
        refine le_of_le_of_eq h1 ?_
        ring)
    have hMinLam : min (∏ a, lam ((π w).symm (cardFin n (n - k) I a)))
        (∏ b', lam (J.orderEmbOfFin hJA b')) ≤
        (∏ a, lam ((π w).symm (cardFin n (n - k) I a))) * F w I := by
      by_cases hc : cond w I
      · simp only [F, rat, hc, ↓reduceIte]
        have e1 : ∏ i ∈ Finset.univ.image (fun a => (π w).symm (cardFin n (n - k) I a)), lam i =
            ∏ a, lam ((π w).symm (cardFin n (n - k) I a)) :=
          Finset.prod_image fun a _ b' _ hab => hinj w I hab
        have e2 : ∏ i ∈ expSymElim, lam i = ∏ a : Fin (n - k), lam ⟨k + a.val, by have := a.isLt; omega⟩ :=
          Finset.prod_image fun a _ b' _ hab => Fin.ext (by simpa using hab)
        have hc' : Finset.univ.image (fun a => (π w).symm (cardFin n (n - k) I a)) = expSymElim := hc
        have key := orderEmbOfFinLeProd hkp hk1Aux hp1 lam (fun i => (hLamEq_14 i).le) hmono J hJA
          range117
        refine (min_le_right _ _).trans ?_
        rw [← e1, hc', e2, mul_div_assoc', le_div_iff₀ (hLamEq_14 _)]
        exact le_of_le_of_eq key (mul_comm _ _)
      · simp only [F, hc, ↓reduceIte, mul_one]
        exact min_le_left _ _
    calc w (dim4 (fun b' => oneMod19 L (infinitePlaceAux_42 w) *ᵥ g (J.orderEmbOfFin hJA b')) I)
        = w.1 (Matrix.of fun a b' =>
            (oneMod19 L (infinitePlaceAux_42 w) *ᵥ g (J.orderEmbOfFin hJA b')) (cardFin n (n - k) I a)).det := rfl
      _ ≤ _ := hdetAux
      _ ≤ valLePow w I := by
        simp only [valLePow]
        gcongr
  have hLogEq_52 : ∀ w I, Real.log (F w I) ≤ 0 := fun w I => by
    simp only [F]
    split_ifs
    · exact Real.log_nonpos hIsRatEq.le hRatEqDivLeOne
    · simp
  have hLogEq_91 : ∀ w I, Real.log (valLePow w I) = Real.log ((n - k).factorial) +
      ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁) + ∑ j, b w (cardFin n (n - k) I j) +
      ∑ j, Real.log (lam ((π w).symm (cardFin n (n - k) I j))) + Real.log (F w I) := fun w I => by
    have hf : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    have hEImpl : Real.exp (finitePlace_24 n R d * logDiscr_5 K h₁) ^ (n - k) ≠ 0 := by positivity
    have hP1 : ∏ j, Real.exp (b w (cardFin n (n - k) I j)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => Real.exp_pos _).ne'
    have hP2 : ∏ j, lam ((π w).symm (cardFin n (n - k) I j)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => hLamEq_14 _).ne'
    simp only [valLePow]
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero hf hEImpl) hP1) (mul_ne_zero hP2 (hF0 w I).ne'),
      Real.log_mul (mul_ne_zero hf hEImpl) hP1, Real.log_mul hf hEImpl, Real.log_mul hP2 (hF0 w I).ne',
      Real.log_pow, Real.log_exp,
      Real.log_prod (s := Finset.univ) (f := fun j => Real.exp (b w (cardFin n (n - k) I j)))
        (fun j _ => (Real.exp_pos _).ne'),
      Real.log_prod (s := Finset.univ) (f := fun j => lam ((π w).symm (cardFin n (n - k) I j)))
        (fun j _ => (hLamEq_14 _).ne')]
    simp only [Real.log_exp]
    ring
  have hMvPolyEval : ∀ w, ∑ I, Real.log (F w I) ≤ -completionE := fun w => by
    let S : Finset (Fin n) := expSymElim.map (π w).toEmbedding
    have hCardEqSub : expSymElim.card = n - k := by
      rw [Finset.card_image_of_injective _ (fun a b' hab => Fin.ext (by simpa using hab))]
      simp
    have hS : S.card = n - k := by simp only [S, Finset.card_map, hCardEqSub]
    have hr : cardFin n (n - k) (cardAux_11 n (n - k) ⟨S, hS⟩) = S.orderEmbOfFin hS := by
      simp [cardFin]
    have hc : cond w (cardAux_11 n (n - k) ⟨S, hS⟩) := by
      show Finset.univ.image
        (fun a => (π w).symm (cardFin n (n - k) (cardAux_11 n (n - k) ⟨S, hS⟩) a)) = expSymElim
      have e1 : (Finset.univ.image (S.orderEmbOfFin hS)).image (π w).symm =
          Finset.univ.image (fun a => (π w).symm (S.orderEmbOfFin hS a)) := by
        rw [Finset.image_image]
        rfl
      rw [hr, ← e1, Finset.image_orderEmbOfFin_univ]
      simp only [S]
      rw [Finset.map_eq_image, Finset.image_image]
      simp
    obtain ⟨I₀, hI₀⟩ : ∃ I₀, cond w I₀ := ⟨_, hc⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I₀)]
    have h1 : ∑ I ∈ Finset.univ.erase I₀, Real.log (F w I) ≤ 0 :=
      Finset.sum_nonpos fun I _ => hLogEq_52 w I
    have h2 : Real.log (F w I₀) = -completionE := by
      simp only [F, hI₀, ↓reduceIte, rat, completionEqLog]
      rw [← inv_div, Real.log_inv]
    linarith
  have hLogBound_40 : ∀ w I, ∑ j, Real.log (lam ((π w).symm (cardFin n (n - k) I j))) ≤
      logLam_2 - k * Real.log (lam ⟨0, hn0Aux⟩) := fun w I => by
    let S' := Finset.univ.image fun j => (π w).symm (cardFin n (n - k) I j)
    have h1 : ∑ j, Real.log (lam ((π w).symm (cardFin n (n - k) I j))) =
        ∑ i ∈ S', Real.log (lam i) :=
      (Finset.sum_image (s := Finset.univ) (f := fun i => Real.log (lam i))
        fun a _ b' _ hab => hinj w I hab).symm
    have hcard : S'.card = n - k := by
      have := Finset.card_image_of_injective (Finset.univ : Finset (Fin (n - k))) (hinj w I)
      simpa using this
    have h2 : ∑ i ∈ S', Real.log (lam i) + ∑ i ∈ S'ᶜ, Real.log (lam i) = logLam_2 :=
      Finset.sum_add_sum_compl _ _
    have hc : S'ᶜ.card = k := by rw [Finset.card_compl, hcard, Fintype.card_fin]; omega
    have h3 : (k : ℝ) * Real.log (lam ⟨0, hn0Aux⟩) ≤ ∑ i ∈ S'ᶜ, Real.log (lam i) := by
      calc (k : ℝ) * Real.log (lam ⟨0, hn0Aux⟩) = ∑ i ∈ S'ᶜ, Real.log (lam ⟨0, hn0Aux⟩) := by
            rw [Finset.sum_const, hc, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => hLogEq_79 i
    linarith
  have hcast : ((n - k : ℕ) : ℝ) = n - k := by rw [Nat.cast_sub hk.le]
  have hExpBound_13 : ∀ w I, ∑ j, b w (cardFin n (n - k) I j) ≤ ((n : ℝ) - k) * (h + S₀) := fun w I => by
    calc ∑ j, b w (cardFin n (n - k) I j) ≤ ∑ j : Fin (n - k), (h + S₀) :=
          Finset.sum_le_sum fun j _ => hb w _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast]
  have canonicalHeights_8 : Real.log n.factorial ≤ n.factorial := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n.factorial)
    linarith
  have hLogEq_78 : Real.log ((n - k).factorial) ≤ Real.log n.factorial :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.sub_le n k))
  have hknAux : (k : ℝ) ≤ n := by exact_mod_cast hk.le
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hCs : (0 : ℝ) ≤ finitePlace_24 n R d * logDiscr_5 K h₁ := mul_nonneg hCastNonnegEq_9 (by linarith)
  have hLogDiscrEqMulNonneg : (0 : ℝ) ≤ C₃ n R d * logDiscr_5 K h₁ := mul_nonneg hValuePos_31 (by linarith)
  have hLogFactorial_2 : ((n : ℝ) + 1) * S₀ + Real.log n.factorial + n * (finitePlace_24 n R d * logDiscr_5 K h₁) +
      C₃ n R d * logDiscr_5 K h₁ + k * ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤ h := by
    have r1 : (n : ℝ) * h₁ ≤ n * X := mul_le_mul_of_nonneg_left hLogDiscrEq_2 (Nat.cast_nonneg _)
    have q6 : (n.factorial : ℝ) ≤ n.factorial * X := le_mul_of_one_le_right (by positivity) hX1
    have q1A : Real.log n.factorial + n * h₁ ≤ (n.factorial + n) * X := by linarith
    have hA : 0 ≤ Real.log n.factorial + n * h₁ := by
      have := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hh₁
      linarith
    have hAddEq_48 : (k : ℝ) * ((d : ℝ) + 1) ≤ n * ((d : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hknAux (by linarith)
    have q2A : (k : ℝ) * ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤
        n * ((d : ℝ) + 1) * ((n.factorial + n) * X) :=
      le_trans (mul_le_mul_of_nonneg_right hAddEq_48 hA) (mul_le_mul_of_nonneg_left q1A (by positivity))
    have hZImpl := factorialBound_11 n d (C₃ n R d) (finitePlace_24 n R d) (by omega)
    have q3A : (n : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁) ≤ n * (finitePlace_24 n R d * X) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLogDiscrEq hCastNonnegEq_9) (Nat.cast_nonneg _)
    have q4A : (C₃ n R d : ℝ) * logDiscr_5 K h₁ ≤ C₃ n R d * X := mul_le_mul_of_nonneg_left hLogDiscrEq hValuePos_31
    have q5 : ((n : ℝ) + 1) * S₀ ≤ ((n : ℝ) + 1) * X := mul_le_mul_of_nonneg_left hOrderEmbOfFin_2 (by positivity)
    have setoidAux_19 : (((n : ℝ) + 1) + n.factorial + n * finitePlace_24 n R d + C₃ n R d +
        n * ((d : ℝ) + 1) * (n.factorial + n)) * X ≤ smCompletion * X :=
      mul_le_mul_of_nonneg_right (hZImpl.trans hOrderEmbOfFin) (by linarith)
    linarith
  have hIdealEqBy : 0 < ((n : ℝ) + R + 1) * h := mul_pos (by positivity) listHeightLog
  have hLogEq_72 : ∀ w I, Real.log (valLePow w I) ≤ ((n : ℝ) + R + 1) * h := fun w I => by
    rw [hLogEq_91]
    have e2 : ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁) ≤ n * (finitePlace_24 n R d * logDiscr_5 K h₁) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n k) hCs
    have e6 : (k : ℝ) * (-(Real.log (lam ⟨0, hn0Aux⟩))) ≤
        k * ((h + S₀) + ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁)) :=
      mul_le_mul_of_nonneg_left (by linarith) hk0Aux
    linarith [hExpBound_13 w I, hLogBound_40 w I, hLogEq_52 w I]
  set J : ℝ := ((n : ℝ) + R + 1) * h with hJA
  have hJne : J ≠ 0 := hIdealEqBy.ne'
  let c : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I => Real.log (valLePow w I) / J
  have hexpAux : ∀ w I, Real.exp (c w I * J) = valLePow w I := fun w I => by
    simp only [c]
    rw [div_mul_cancel₀ _ hJne, Real.exp_log (hbd0 w I)]
  have hc1 : ∀ w I, c w I ≤ 1 := fun w I => (div_le_one hIdealEqBy).mpr (hLogEq_72 w I)
  have hper : ∀ w, ∑ I, Real.log (valLePow w I) ≤
      (n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁)) +
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ r, b w r +
      ((n - 1).choose (n - k - 1) : ℝ) * logLam_2 - completionE := fun w => by
    rw [Finset.sum_congr rfl fun I _ => hLogEq_91 w I]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have s1 := sumEq_62 hp1 (b w)
    have e3A : ∑ r, Real.log (lam ((π w).symm r)) = logLam_2 :=
      Equiv.sum_comp (π w).symm fun i => Real.log (lam i)
    have s2 : ∑ I : Fin (n.choose (n - k)), ∑ j, Real.log (lam ((π w).symm (cardFin n (n - k) I j))) =
        ((n - 1).choose (n - k - 1) : ℝ) * logLam_2 := by
      rw [← e3A]
      exact sumEq_62 hp1 fun r => Real.log (lam ((π w).symm r))
    have := hMvPolyEval w
    linarith
  have hmult : ∑ w : InfinitePlace K, (w.mult : ℝ) = d := by
    rw [← hd]
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hm0 : (0 : ℝ) ≤ ((n - 1).choose (n - k - 1) : ℝ) := Nat.cast_nonneg _
  let a' : FinitePlace K → Fin (n.choose (n - k)) → ℕ := fun v I => ∑ j, a v (cardFin n (n - k) I j)
  have hLogEq_21 : ∑ v ∈ T, ∑ I, (a' v I : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (idealAbsNorm_2 v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hs : ∑ I : Fin (n.choose (n - k)), ∑ j, (a v (cardFin n (n - k) I j) : ℝ) =
        ((n - 1).choose (n - k - 1) : ℝ) * ∑ i, (a v i : ℝ) :=
      sumEq_62 hp1 fun r => (a v r : ℝ)
    simp only [a', Nat.cast_sum, ← Finset.sum_mul, idealAbsNorm_2]
    rw [hs]
    ring
  have hInfinitePlaceMult : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J =
      ∑ w, (w.mult : ℝ) * ∑ I, Real.log (valLePow w I) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [c]
    rw [mul_assoc, div_mul_cancel₀ _ hJne]
  have hExpBound_14 : ∑ w, (w.mult : ℝ) * ∑ I, Real.log (valLePow w I) ≤
      (d : ℝ) * ((n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁)) + ((n - 1).choose (n - k - 1) : ℝ) * logLam_2 - completionE) +
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ w, (w.mult : ℝ) * ∑ r, b w r := by
    have hC : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ I, Real.log (valLePow w I) ≤
        (w.mult : ℝ) * ((n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁)) + ((n - 1).choose (n - k - 1) : ℝ) * logLam_2 - completionE) +
        ((n - 1).choose (n - k - 1) : ℝ) * ((w.mult : ℝ) * ∑ r, b w r) := fun w => by
      have := mul_le_mul_of_nonneg_left (hper w) (Nat.cast_nonneg w.mult : (0 : ℝ) ≤ w.mult)
      linarith
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hC w
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hmult] at hsum
    linarith [hsum]
  have hInfMatrixEqMult : infinitePlaceMult_3 (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b = (∑ w, (w.mult : ℝ) * ∑ r, b w r) -
      ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (idealAbsNorm_2 v) := rfl
  have hLogFactorial : (n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
      ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁)) ≤ n.factorial * (1 + finitePlace_24 n R d * logDiscr_5 K h₁) := by
    have e1 : (n.choose (n - k) * (n - k).factorial : ℝ) ≤ n.factorial := by
      exact_mod_cast factorialBound_8 (Nat.sub_le n k)
    have e2 : Real.log ((n - k).factorial) ≤ (n - k).factorial := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n - k).factorial)
      linarith
    have e3A : ((n - k : ℕ) : ℝ) ≤ (n - k).factorial := by exact_mod_cast Nat.self_le_factorial _
    have inlInr : (0 : ℝ) ≤ (n.choose (n - k) : ℝ) := Nat.cast_nonneg _
    have e4 : (n.choose (n - k) : ℝ) * Real.log ((n - k).factorial) ≤ n.factorial :=
      le_trans (mul_le_mul_of_nonneg_left e2 inlInr) e1
    have e5 : (n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ) ≤ n.factorial :=
      le_trans (mul_le_mul_of_nonneg_left e3A inlInr) e1
    have e6 : (n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁) ≤
        n.factorial * (finitePlace_24 n R d * logDiscr_5 K h₁) := mul_le_mul_of_nonneg_right e5 hCs
    linarith
  have hmle : ((n - 1).choose (n - k - 1) : ℝ) ≤ n.factorial := by
    have e1 : (n - 1).choose (n - k - 1) * (n - k - 1).factorial ≤ (n - 1).factorial :=
      factorialBound_8 (by omega)
    have e2 : (n - 1).choose (n - k - 1) ≤ (n - 1).factorial :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)) e1
    have e3A : (n - 1).factorial ≤ n.factorial := Nat.factorial_le (Nat.sub_le n 1)
    exact_mod_cast e2.trans e3A
  have hW : 2 * ((s : ℝ) + 1) * ((d : ℝ) * ((n.choose (n - k) : ℝ) *
      (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁))) +
      ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * logDiscr_5 K h₁)) ≤ d * h := by
    have e1 : (d : ℝ) * ((n.choose (n - k) : ℝ) *
        (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁))) +
        ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * logDiscr_5 K h₁) ≤
        d * (n.factorial * (((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * X)) := by
      have f1 := mul_le_mul_of_nonneg_left hLogFactorial hd0Aux
      have f2 : ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * logDiscr_5 K h₁) ≤
          n.factorial * (C₃ n R d * logDiscr_5 K h₁) := mul_le_mul_of_nonneg_right hmle hLogDiscrEqMulNonneg
      have f3A : (n.factorial : ℝ) * (C₃ n R d * logDiscr_5 K h₁) ≤
          d * (n.factorial * (C₃ n R d * logDiscr_5 K h₁)) :=
        le_mul_of_one_le_left (mul_nonneg (by positivity) hLogDiscrEqMulNonneg) hd1Aux
      have f4 : 1 + finitePlace_24 n R d * logDiscr_5 K h₁ + C₃ n R d * logDiscr_5 K h₁ ≤
          ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * X := by
        linarith [mul_le_mul_of_nonneg_left hLogDiscrEq hCastNonnegEq_9, mul_le_mul_of_nonneg_left hLogDiscrEq hValuePos_31]
      have f5 : (d : ℝ) * (n.factorial * (1 + finitePlace_24 n R d * logDiscr_5 K h₁ + C₃ n R d * logDiscr_5 K h₁)) ≤
          d * (n.factorial * (((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * X)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f4 (by positivity)) hd0Aux
      linarith
    have e2 : 2 * ((s : ℝ) + 1) * (d * (n.factorial * (((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * X))) ≤
        d * (smCompletion * X) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFactorialEqBy_4 (by linarith : (0 : ℝ) ≤ X))
        hd0Aux
      linarith
    have e3A : (d : ℝ) * (smCompletion * X) ≤ d * h := mul_le_mul_of_nonneg_left hGX hd0Aux
    have e0 : 0 ≤ 2 * ((s : ℝ) + 1) := by positivity
    linarith [mul_le_mul_of_nonneg_left e1 e0]
  have hAddEq_39 : ((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * ((n : ℝ) + R + 1) * ((s : ℝ) + 1) := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    push_cast
    ring
  have hvol : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J -
      ∑ v ∈ T, ∑ I, (a' v I : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
      -((d : ℝ) * J / (((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1)) := by
    rw [hInfinitePlaceMult, hLogEq_21, hAddEq_39]
    have hJt : (d : ℝ) * J / (2 * ((n : ℝ) + R + 1) * ((s : ℝ) + 1)) =
        d * h / (2 * ((s : ℝ) + 1)) := by
      rw [hJA]
      have : ((n : ℝ) + R + 1) ≠ 0 := by positivity
      field_simp
    rw [hJt]
    have hs0Impl : (0 : ℝ) < 2 * ((s : ℝ) + 1) := by positivity
    have g1 : (d : ℝ) * ((n.choose (n - k) : ℝ) *
        (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁))) +
        ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * logDiscr_5 K h₁) ≤
        d * h / (2 * ((s : ℝ) + 1)) := by
      rw [le_div_iff₀ hs0Impl]
      linarith
    have g2 : (d : ℝ) * h / ((s : ℝ) + 1) ≤ d * completionE := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hMatrixBound_10 hd0Aux
    have contMap : (d : ℝ) * h / (2 * ((s : ℝ) + 1)) = (d : ℝ) * h / ((s : ℝ) + 1) / 2 := by
      field_simp
    have sgAux2 := mul_le_mul_of_nonneg_left hVMemL hm0
    rw [hInfMatrixEqMult] at sgAux2
    linarith [hExpBound_14, g1, g2, contMap, sgAux2]
  have hfin : ∀ v ∈ T, ∀ (I : Fin (n.choose (n - k))) (c' : Fin (n.choose (n - k) - 1)),
      v (arithmeticRoth_3 (matrixAux_302 L hIntervalIntegrableEqBy (n - k)) (finFunctionFinEquiv (submoduleZMod_2 v)) I
        fun j => ((y' c' j : 𝓞 K) : K)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v I)⁻¹ := by
    intro v hvAux I c'
    rw [matrixEq_186 hCB L hIntervalIntegrableEqBy (n - k) (submoduleZMod_2 v) (hMatrixEq_5 v hvAux)]
    obtain ⟨J, hJA, -, hyc⟩ := hyJImpl c'
    change v ((matrixAux_120 (n - k) (oneMod19 L (submoduleZMod_2 v)) *ᵥ y c') I) ≤ _
    rw [hyc, ← (hCB K n (n - k) (oneMod19 L (submoduleZMod_2 v)) (oneMod19 L (submoduleZMod_2 v))).2.2]
    have hdetAux := hDU K v.1 (fun p q => FinitePlace.add_le v p q) (n - k)
      (Matrix.of fun i b' => (oneMod19 L (submoduleZMod_2 v) *ᵥ g (J.orderEmbOfFin hJA b')) (cardFin n (n - k) I i))
      (fun i => idealAbsNorm_2 v ^ (-(a v (cardFin n (n - k) I i) : ℤ)))
      (fun i b' => (hByEq_31 (J.orderEmbOfFin hJA b')).2 v hvAux _)
    calc v (dim4 (fun b' => oneMod19 L (submoduleZMod_2 v) *ᵥ g (J.orderEmbOfFin hJA b')) I)
        = v.1 (Matrix.of fun i b' =>
            (oneMod19 L (submoduleZMod_2 v) *ᵥ g (J.orderEmbOfFin hJA b')) (cardFin n (n - k) I i)).det := rfl
      _ ≤ _ := hdetAux
      _ = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v I)⁻¹ := by
        simp only [idealAbsNorm_2, zpow_neg, zpow_natCast, a']
        rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  have hFieldTermLeMul : (IsUnitSubmonoidCond (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) *
      logDiscr_6 T (matrixAux_302 L hIntervalIntegrableEqBy (n - k)) ≤ J := by
    have hPowEq_120 : (IsUnitSubmonoidCond (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) = realAux_131 := by
      rw [Nat.choose_symm hk.le]
    rw [hPowEq_120]
    have hB : maxHouse (matrixAux_302 L hIntervalIntegrableEqBy (n - k)) ≤ (n - k).factorial * Real.exp ((n - k : ℕ) * h₁) :=
      maxHouseLeFactorial hL hh₁ (n - k)
    have hB1 : 1 ≤ maxHouse (matrixAux_302 L hIntervalIntegrableEqBy (n - k)) := le_max_left _ _
    have hLogBound_43 : Real.log (maxHouse (matrixAux_302 L hIntervalIntegrableEqBy (n - k))) ≤
        Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * h₁ := by
      have := Real.log_le_log (by linarith) hB
      rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
      exact this
    have hpn : ((n - k : ℕ) : ℝ) * h₁ ≤ n * X :=
      mul_le_mul (by exact_mod_cast Nat.sub_le n k) hLogDiscrEq_2 hh₁ (Nat.cast_nonneg _)
    have hnfImpl : (n : ℝ) ≤ n.factorial := by exact_mod_cast Nat.self_le_factorial n
    have permAux_12 : logDiscr_6 T (matrixAux_302 L hIntervalIntegrableEqBy (n - k)) ≤ 2 * ((n.factorial : ℝ) + 1) * X := by
      unfold logDiscr_6
      have q6 : (n.factorial : ℝ) ≤ n.factorial * X := le_mul_of_one_le_right (by positivity) hX1
      have hSubmodEq_4 : (n : ℝ) * X ≤ n.factorial * X := mul_le_mul_of_nonneg_right hnfImpl (by linarith)
      have matrixGt_5 : 1 + Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T) ≤ X := by
        simp only [hX, logDiscr_5]
        linarith
      linarith
    calc (realAux_131 : ℝ) * logDiscr_6 T (matrixAux_302 L hIntervalIntegrableEqBy (n - k)) ≤ realAux_131 * (2 * ((n.factorial : ℝ) + 1) * X) :=
          mul_le_mul_of_nonneg_left permAux_12 hCastNonnegEq_13
      _ = 2 * (((n.factorial : ℝ) + 1) * realAux_131) * X := by ring
      _ ≤ 2 * smCompletion * X := by
          have := mul_le_mul_of_nonneg_right hFactorialEqBy_3 (show (0 : ℝ) ≤ X by linarith)
          linarith
      _ ≤ 2 * h := by linarith
      _ ≤ J := by
          rw [hJA]
          have : (2 : ℝ) ≤ (n : ℝ) + R + 1 := by
            have : (2 : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          exact mul_le_mul_of_nonneg_right this listHeightLog.le
  have hres := hH (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u (subBound_16 hk hk1Aux)
    K hd (matrixAux_302 L hIntervalIntegrableEqBy (n - k)) (matrixNeZero_12 L hIntervalIntegrableEqBy (n - k)) T
    (fun w => finFunctionFinEquiv (infinitePlaceAux_42 w)) (fun v => finFunctionFinEquiv (submoduleZMod_2 v)) y' hOrderEmbOfFin_4 c a' J hc1
    (fun w I c' => by
      rw [hexpAux, matrixEq_186 hCB L hIntervalIntegrableEqBy (n - k) (infinitePlaceAux_42 w) (hOnePointDistinct w)]
      exact hwy w I c')
    hfin hvol hFieldTermLeMul ξ hValueNeZero_17 hGt_13
  rw [hOrderEmbOfFin_3, hDimEqEq] at hres
  exact hres
end Arithmetic.Roth.Subspace
end
end

/- P.M97289 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open MvPolynomial
/-- 化简后证明MvPolynomial至多为一。 -/
theorem mvPolyLeOne_2 {σ R : Type*} [CommSemiring R] (s : σ) :
    (X s : MvPolynomial σ R).totalDegree ≤ 1 :=
  (totalDegree_monomial_le _ _).trans (by simp)
/-- 改写后证明MvPolynomial为零。 -/
theorem mvPolyEqZero_10 {σ R : Type*} [CommRing R] (n : ℤ) :
    (n : MvPolynomial σ R).totalDegree = 0 := by
  rw [← map_intCast (C : R →+* MvPolynomial σ R) n, totalDegree_C]
section
variable {R : Type} [CommRing R] {N q d : ℕ}
/-- 改写后证明mvP107至多为一。 -/
theorem mvPolyAux_673 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (mvP107 (d := d) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact mvPolyLeOne_2 _)
/-- 逐步推得mvPolyAux_141的上界。 -/
theorem mvPolyAux_594 (j : Fin N) : (mvPolyAux_141 (q := q) (d := d) R j).totalDegree ≤ N - 1 := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((-1 : MvPolynomial (InrCarrier N q d) R) ^ (j : ℕ)).totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_neg, totalDegree_one, mul_zero]
  rw [h1, zero_add, Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
  rw [mvPolyEqZero_10, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (N - 1), 1 := Finset.sum_le_sum fun i _ => mvPolyLeOne_2 _
    _ = N - 1 := by simp
/-- 逐步推得mvP57的上界。 -/
theorem mvPolyAux_636 (f : Fin q) :
    (mvP57 (d := d) R f : MvPolynomial (InrCarrier N q d) R).totalDegree ≤ q * N := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _f' ∈ Finset.univ.erase f, N := Finset.sum_le_sum fun f' _ => (totalDegree_finsetProd _ _).trans
        ((Finset.sum_le_sum fun i _ => mvPolyLeOne_2 _).trans (by simp))
    _ ≤ ∑ _f' : Fin q, N := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    _ = q * N := by simp
/-- 由整数约束推出mvPolyAux_194的上界。 -/
theorem mvPolyLeAdd_10 (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ)
    (jjImpl : ℕ) (j₁ j₂ : Fin N) (e G r : ℕ) (x : InrCarrierCarrier_3 N q d) :
    (mvPolyAux_194 R B finIdx15 M M₀ jjImpl j₁ j₂ e G r x).totalDegree ≤ q * N * G + e + r + q * N + N + 2 := by
  have hX : ∀ l : InrCarrier N q d, (X l : MvPolynomial (InrCarrier N q d) R).totalDegree ≤ 1 := mvPolyLeOne_2
  have ec2 : ∀ l l' : InrCarrier N q d, (X l * X l' : MvPolynomial (InrCarrier N q d) R).totalDegree ≤ 2 := fun l l' =>
    (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (InrCarrier N q d) R).totalDegree = 0 := fun a => totalDegree_C a
  have hxi : ∀ j : Fin N, (mvPolyAux_141 (q := q) (d := d) R j).totalDegree ≤ N - 1 := mvPolyAux_594
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨f, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (InrCarrier.epImpl ρ); have := mvPolyAux_673 (d := d) B (finIdx15 ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ((ec2 _ _).trans (by omega)))
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hs : (∑ ρ : Fin d, (X (InrCarrier.epImpl ρ) : MvPolynomial (InrCarrier N q d) R)).totalDegree ≤ 1 :=
        totalDegree_finsetSum_le fun ρ _ => hX _
      have hp := (totalDegree_pow (∑ ρ : Fin d, (X (InrCarrier.epImpl ρ) : MvPolynomial (InrCarrier N q d) R)) e).trans
        (Nat.mul_le_mul_left e hs)
      have := hX InrCarrier.polyMvP
      omega
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hp : (∏ f : Fin q, ∏ i : Fin N, (X (InrCarrier.u f i) : MvPolynomial (InrCarrier N q d) R) ^ G).totalDegree ≤
          q * N * G := by
        refine (totalDegree_finsetProd _ _).trans ?_
        calc _ ≤ ∑ _f : Fin q, N * G := Finset.sum_le_sum fun f _ => (totalDegree_finsetProd _ _).trans
              ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
                (Nat.mul_le_mul_left G (hX _))).trans (by simp))
          _ = q * N * G := by simp [mul_assoc]
      have := hX InrCarrier.maxLeRange
      omega
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have hp := totalDegree_pow (C (M : R) : MvPolynomial (InrCarrier N q d) R) r
      rw [hC, mul_zero] at hp
      have := mvPolyAux_673 (d := d) B f i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (InrCarrier.u f i) : MvPolynomial (InrCarrier N q d) R) r).trans
        (Nat.mul_le_mul_left r (hX _))
      have := hX (InrCarrier.y' f i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hC]; omega))
      refine totalDegree_finsetSum_le fun f _ => (totalDegree_mul _ _).trans ?_
      have := hX (InrCarrier.A f); have := mvPolyAux_636 (R := R) (N := N) (d := d) f; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((ec2 _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((ec2 _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      rw [hC, zero_add]
      refine (totalDegree_add _ _).trans (max_le ((hxi j₂).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hC]; omega))
      exact (totalDegree_add _ _).trans (max_le ((ec2 _ _).trans (by omega)) ((ec2 _ _).trans (by omega)))
end
/-- 由整数约束推出Monotone。 -/
theorem monotoneLog (N q d t u : ℕ) : Monotone (logAux_71 N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [logAux_71]
  · show logAux_71 N q d t u (j + 1) ≤ logAux_71 N q d t u (j + 1) + logAux_53 N q d t +
      (d - 1) * (4 * (logAux_71 N q d t u (j + 1) + logAux_53 N q d t) + 2 + logAux_70 N q d t u)
    omega
/-- 由整数约束推出所需的S存在。 -/
theorem logEq_89 (N q d t u : ℕ) : ∃ S : ℕ, trEqMul N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤ S ∧
    log21 N q t ≤ S ∧ mvPolySupport N q t ≤ S ∧ log18 N q d t ≤ S ∧ log5 N q d t ≤ S ∧ toFunInvFun_3 N q t ≤ S ∧
    logAux_75 N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
/-- 由整数约束推出幂的上界。 -/
theorem xLePow_12 {x S : ℕ} (hS : 10 ≤ S) (hx : x ≤ 9 * S ^ 3) : x ≤ S ^ 8 :=
  calc x ≤ 9 * S ^ 3 := hx
    _ ≤ S * S ^ 3 := Nat.mul_le_mul_right _ (by omega)
    _ = S ^ 4 := by ring
    _ ≤ S ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
/-- 由整数约束推出CardMatrixCond_3。 -/
theorem logEqLeSelfPow : CardMatrixCond_3 := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hg⟩ := logEq_89 N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have hNatBd : q * N ≤ S ^ 3 := (Nat.mul_le_mul hq hN).trans h2
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have hPowEqMulLeMul_3 : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have hPowEqMulLeMul_8 : q * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hq hNN').trans (by rw [pow_three])
  rw [hk]
  refine ⟨xLePow_12 hS ?_, xLePow_12 hS ?_, xLePow_12 hS (by omega),
    xLePow_12 hS (by omega), fun j hj => xLePow_12 hS ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  · rcases j with _ | j
    · simp only [logAux_49]; omega
    · have hj' : logAux_71 N q d t u (j + 1) ≤ logAux_71 N q d t u d := monotoneLog N q d t u (by omega)
      have : logAux_49 N q d t u (j + 1) ≤ logAux_75 N q d t u (d + 1) := by
        simp only [logAux_49, logAux_75, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; omega
      omega
  · intro R _ B finIdx15 M M₀ jjImpl j₁ j₂ x
    refine (mvPolyLeAdd_10 B finIdx15 M M₀ jjImpl j₁ j₂ _ _ _ x).trans (xLePow_12 hS ?_)
    have hPowEq_246 : q * N * toFunInvFun_3 N q t ≤ S ^ 3 :=
      (Nat.mul_le_mul (Nat.mul_le_mul hq hN) hG).trans (by rw [pow_three, mul_assoc])
    omega
end Arithmetic.Roth.Subspace
end
end
