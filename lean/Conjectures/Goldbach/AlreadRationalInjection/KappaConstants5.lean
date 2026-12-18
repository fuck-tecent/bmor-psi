import Conjectures.Goldbach.AlreadRationalInjection.AbcStatementSettings
import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants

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

/- P.M47938 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix
/-- 要求Field等条件同时成立。 -/
def NumFieldAffineHeightCond_2 : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (μ : K), μ ≠ 0 →
      affHt (μ • x) = affHt x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)) (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R)
      (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) (x : Fin n → K) (μ : K), μ ≠ 0 →
      lhs L T infinitePlaceAux_42 submoduleZMod_2 (μ • x) = lhs L T infinitePlaceAux_42 submoduleZMod_2 x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 →
      0 < relativeLogHeight x ∧ 0 ≤ affHt x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (m n : ℕ) (x : Fin n → K) (e : Fin m ↪ Fin n),
      (fun i => x (e i)) ≠ 0 → affHt (fun i => x (e i)) ≤ affHt x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (h : ℝ), x ≠ 0 →
      (∀ j, IsIntegral ℤ (x j)) → (∀ j, house (x j) ≤ Real.exp h) → affHt x ≤ h) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (r : Fin R),
      L r ≠ 0 → affHt (L r) ≤ formHeight (L r) ∧ formHeight (L r) ≤ listHeight L) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)), 0 ≤ Real.log |(discr K : ℝ)| ∧ 0 ≤ Real.log (idealAbsNorm T) ∧
      0 ≤ listHeight L ∧ 1 ≤ prodMemF L T) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)) (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R)
      (submoduleZMod_2 : FinitePlace K → Fin n → Fin R), Frames L T infinitePlaceAux_42 submoduleZMod_2 →
      ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
        (x : Fin n → Fin n → K) (lam : Fin n → ℝ), LinearIndependentLamCond (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b x lam →
        (∀ k, 0 < lam k) ∧ Monotone lam)
end Arithmetic.Roth.Subspace
end
end

/- P.M32147 -/
/- 用各坐标在每一处的最大值表示相对高度，估计缩放和坐标变换造成的损失。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 由iSup_nonneg推出infiniteNorm非负。 -/
private theorem infiniteNormNonneg_2 (w : InfinitePlace K) (x : Fin n → K) : 0 ≤ infiniteNorm w x :=
  Real.iSup_nonneg fun i => apply_nonneg w (x i)
/-- 由iSup_nonneg推出finiteNorm非负。 -/
private theorem finiteNormNonneg_2 (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finiteNorm v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)
/-- 由le_ciSup推出infiniteNorm的上界。 -/
private theorem infiniteNormBound (w : InfinitePlace K) (x : Fin n → K) (i : Fin n) : w (x i) ≤ infiniteNorm w x :=
  le_ciSup (Finite.bddAbove_range fun i => w (x i)) i
/-- 由le_ciSup推出finiteNorm的上界。 -/
private theorem finiteNormBound_2 (v : FinitePlace K) (x : Fin n → K) (i : Fin n) : v (x i) ≤ finiteNorm v x :=
  le_ciSup (Finite.bddAbove_range fun i => v (x i)) i
/-- 改写后证明infiniteNorm恒等式。 -/
private theorem infiniteNormEq (w : InfinitePlace K) (x : Fin n → K) (μ : K) :
    infiniteNorm w (μ • x) = w μ * infiniteNorm w x := by
  unfold infiniteNorm
  rw [Real.mul_iSup_of_nonneg (apply_nonneg w μ)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
/-- 改写后证明finiteNorm恒等式。 -/
private theorem finiteNormEq (v : FinitePlace K) (x : Fin n → K) (μ : K) :
    finiteNorm v (μ • x) = v μ * finiteNorm v x := by
  unfold finiteNorm
  rw [Real.mul_iSup_of_nonneg (apply_nonneg v μ)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
/-- 由hi推出infiniteNorm为正。 -/
private theorem infiniteNormPos_4 (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) : 0 < infiniteNorm w x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hi) (infiniteNormBound w x i)
/-- 由hi推出finiteNorm为正。 -/
private theorem finiteNormPos_3 (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) : 0 < finiteNorm v x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hi) (finiteNormBound_2 v x i)
/-- 用反证法证明FinitePlace。 -/
private theorem mulSupportGtFiniteNorm {x : Fin n → K} (hx : x ≠ 0) :
    (fun v : FinitePlace K => finiteNorm v x).HasFiniteMulSupport := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hS : (⋃ i ∈ {i : Fin n | x i ≠ 0},
      Function.mulSupport fun v : FinitePlace K => v (x i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine hS.subset ?_
  intro v hvAux
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Function.mem_mulSupport, not_exists,
    not_not] at h
  apply hvAux
  refine le_antisymm (Real.iSup_le (fun i => ?_) zero_le_one) ((h i₀ hi₀).symm.le.trans
    (finiteNormBound_2 v x i₀))
  by_cases hi : x i = 0
  · simp [hi]
  · exact (h i hi).le
/-- 由mul_pos推出relativeLogHeight为正。 -/
private theorem relativeLogHeightPos {x : Fin n → K} (hx : x ≠ 0) : 0 < relativeLogHeight x := by
  unfold relativeLogHeight
  refine mul_pos (Finset.prod_pos fun w _ => pow_pos (infiniteNormPos_4 w hx) _) ?_
  exact finprod_induction (fun t : ℝ => 0 < t) zero_lt_one (fun _ _ => mul_pos)
    fun v => finiteNormPos_3 v hx
/-- 整理多项式得relativeLogHeight恒等式。 -/
private theorem relativeLogHeightEq_2 {x : Fin n → K} {μ : K} (hμ : μ ≠ 0) (hx : x ≠ 0) :
    relativeLogHeight (μ • x) = relativeLogHeight x := by
  have hI : ∀ w : InfinitePlace K, infiniteNorm w (μ • x) = w μ * infiniteNorm w x := fun w => infiniteNormEq w x μ
  have hF : ∀ v : FinitePlace K, finiteNorm v (μ • x) = v μ * finiteNorm v x := fun v => finiteNormEq v x μ
  unfold relativeLogHeight
  simp_rw [hI, hF, mul_pow, Finset.prod_mul_distrib]
  rw [finprod_mul_distrib (FinitePlace.hasFiniteMulSupport hμ) (mulSupportGtFiniteNorm hx)]
  have hP := prod_abs_eq_one hμ
  calc _ = ((∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ᶠ v : FinitePlace K, v μ) *
        ((∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm v x) := by ring
    _ = _ := by rw [hP, one_mul]
/-- 分情形证明affHt恒等式。 -/
private theorem affineHeightEq_11 (x : Fin n → K) {μ : K} (hμ : μ ≠ 0) : affHt (μ • x) = affHt x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  · unfold affHt
    rw [relativeLogHeightEq_2 hμ hx]
/-- 化简后证明relativeLogHeight至少为一。 -/
private theorem oneLeRelativeLogHeight (x : Fin n → K) (i₀ : Fin n) (h1 : x i₀ = 1) : 1 ≤ relativeLogHeight x := by
  unfold relativeLogHeight
  have hI : ∀ w : InfinitePlace K, 1 ≤ infiniteNorm w x := fun w => by
    simpa [h1] using infiniteNormBound w x i₀
  have hF : ∀ v : FinitePlace K, 1 ≤ finiteNorm v x := fun v => by
    simpa [h1] using finiteNormBound_2 v x i₀
  exact one_le_mul_of_one_le_of_one_le
    (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (hI w)) (one_le_finprod hF)
/-- 改写后证明affHt非负。 -/
private theorem affineHeightNonneg_2 {x : Fin n → K} (hx : x ≠ 0) : 0 ≤ affHt x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  rw [← affineHeightEq_11 x (inv_ne_zero hi₀)]
  unfold affHt
  refine div_nonneg (Real.log_nonneg (oneLeRelativeLogHeight _ i₀ ?_)) (Nat.cast_nonneg _)
  exact inv_mul_cancel₀ hi₀
/-- 由定义得affHt的上界。 -/
private theorem affineHeightBound_9 {m : ℕ} (x : Fin n → K) (e : Fin m ↪ Fin n)
    (hy : (fun i => x (e i)) ≠ 0) : affHt (fun i => x (e i)) ≤ affHt x := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hy rfl
  have hI : ∀ w : InfinitePlace K, infiniteNorm w (fun i => x (e i)) ≤ infiniteNorm w x := fun w =>
    Real.iSup_le (fun i => infiniteNormBound w x (e i)) (infiniteNormNonneg_2 w x)
  have hF : ∀ v : FinitePlace K, finiteNorm v (fun i => x (e i)) ≤ finiteNorm v x := fun v =>
    Real.iSup_le (fun i => finiteNormBound_2 v x (e i)) (finiteNormNonneg_2 v x)
  have hR : relativeLogHeight (fun i => x (e i)) ≤ relativeLogHeight x := by
    unfold relativeLogHeight
    refine mul_le_mul (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infiniteNormNonneg_2 w _) _)
      fun w _ => pow_le_pow_left₀ (infiniteNormNonneg_2 w _) (hI w) _) ?_
      (finprod_nonneg fun v => finiteNormNonneg_2 v _)
      (Finset.prod_nonneg fun w _ => pow_nonneg (infiniteNormNonneg_2 w x) _)
    exact finprod_le_finprod₀ (mulSupportGtFiniteNorm hy) (fun v => finiteNormNonneg_2 v _)
      (mulSupportGtFiniteNorm hx) hF
  unfold affHt
  exact div_le_div_of_nonneg_right (Real.log_le_log (relativeLogHeightPos hy) hR) (Nat.cast_nonneg _)
/-- 由线性关系推出affHt的上界。 -/
private theorem affineHeightLeH {x : Fin n → K} {h : ℝ} (hx : x ≠ 0)
    (hint : ∀ j, IsIntegral ℤ (x j)) (hh : ∀ j, house (x j) ≤ Real.exp h) : affHt x ≤ h := by
  have hI : ∀ w : InfinitePlace K, infiniteNorm w x ≤ Real.exp h := fun w =>
    Real.iSup_le (fun i => ((InfinitePlace.norm_embedding_eq w (x i)).symm.le.trans
      (norm_embedding_le_house (x i) w.embedding)).trans (hh i)) (Real.exp_pos h).le
  have hF : ∀ v : FinitePlace K, finiteNorm v x ≤ 1 := fun v => by
    refine Real.iSup_le (fun i => ?_) zero_le_one
    let a : 𝓞 K := ⟨x i, hint i⟩
    have ha : v (a : K) ≤ 1 := by
      rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one K v.maximalIdeal a
    exact ha
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hR : relativeLogHeight x ≤ Real.exp ((Module.finrank ℚ K : ℝ) * h) := by
    unfold relativeLogHeight
    have h1 : ∏ᶠ v : FinitePlace K, finiteNorm v x ≤ 1 :=
      (finprod_induction (fun t : ℝ => 0 ≤ t ∧ t ≤ 1) ⟨zero_le_one, le_rfl⟩
        (fun _ _ ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩)
        fun v => ⟨finiteNormNonneg_2 v x, hF v⟩).2
    have h2 : ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult ≤
        ∏ w : InfinitePlace K, Real.exp h ^ w.mult :=
      Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infiniteNormNonneg_2 w x) _)
        fun w _ => pow_le_pow_left₀ (infiniteNormNonneg_2 w x) (hI w) _
    have h3 : ∏ w : InfinitePlace K, Real.exp h ^ w.mult =
        Real.exp ((Module.finrank ℚ K : ℝ) * h) := by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, Real.exp_nat_mul]
    calc _ ≤ (∏ w : InfinitePlace K, Real.exp h ^ w.mult) * 1 :=
          mul_le_mul h2 h1 (finprod_nonneg fun v => finiteNormNonneg_2 v x)
            (Finset.prod_nonneg fun w _ => pow_nonneg (Real.exp_pos h).le _)
      _ = _ := by rw [mul_one, h3]
  unfold affHt
  rw [div_le_iff₀ hd]
  have := (Real.log_le_iff_le_exp (relativeLogHeightPos hx)).mpr hR
  linarith
/-- 改写后证明对数非负。 -/
private theorem logNonneg_15 : 0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero (K := K))
  rw [← Int.cast_abs]
  exact_mod_cast h
/-- 改写后证明idealAbsNorm至少为一。 -/
private theorem oneBound_232 (T : Finset (FinitePlace K)) : 1 ≤ idealAbsNorm T := by
  unfold idealAbsNorm
  refine Finset.prod_induction _ (fun t : ℝ => 1 ≤ t)
    (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl ?_
  intro v _
  have h : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
/-- 化简后证明formHeight非负。 -/
private theorem formHeightNonneg_2 (l : Fin n → K) : 0 ≤ formHeight l := by
  unfold formHeight
  refine affineHeightNonneg_2 fun h => ?_
  have h0 := congr_fun h 0
  simp at h0
/-- 由Nonempty推出infinitePlaceExp为正。 -/
private theorem infMatrixPos {R : ℕ} {L : Fin R → Fin n → K} {T : Finset (FinitePlace K)}
    {infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R} {submoduleZMod_2 : FinitePlace K → Fin n → Fin R}
    (hF : Frames L T infinitePlaceAux_42 submoduleZMod_2) (b : InfinitePlace K → Fin n → ℝ) {z : Fin n → K} (hz : z ≠ 0) :
    0 < infinitePlaceExp (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) b z := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hu : IsUnit (Matrix.of fun i j => L (infinitePlaceAux_42 w i) j) :=
    Matrix.linearIndependent_row_iff_isUnit.mp (hF.1 w)
  have hM : (Matrix.of fun i j => L (infinitePlaceAux_42 w i) j) *ᵥ z ≠ 0 := fun h =>
    hz (Matrix.mulVec_injective_iff_isUnit.mpr hu (h.trans (Matrix.mulVec_zero _).symm))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hM
  have hpos : 0 < Real.exp (-b w i) * w (((Matrix.of fun i j => L (infinitePlaceAux_42 w i) j) *ᵥ z) i) :=
    mul_pos (Real.exp_pos _) (InfinitePlace.pos_iff.mpr hi)
  unfold infinitePlaceExp
  refine lt_of_lt_of_le hpos ?_
  refine le_ciSup_of_le (Finite.bddAbove_range _) w ?_
  exact le_ciSup (Finite.bddAbove_range fun i =>
    Real.exp (-b w i) * w (((FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2).inf w *ᵥ z) i)) i
/-- 逐点验证该结论。 -/
theorem heightLogHeight_2 : NumFieldAffineHeightCond_2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ n x μ hμ
    exact affineHeightEq_11 x hμ
  · intro K _ _ n R L T infinitePlaceAux_42 submoduleZMod_2 x μ hμ
    have hI : ∀ (w : InfinitePlace K) (i : Fin n),
        w (L (infinitePlaceAux_42 w i) ⬝ᵥ (μ • x)) / infiniteNorm w (μ • x) = w (L (infinitePlaceAux_42 w i) ⬝ᵥ x) / infiniteNorm w x := by
      intro w i
      rw [infiniteNormEq, dotProduct_smul, smul_eq_mul, map_mul]
      exact mul_div_mul_left _ _ (InfinitePlace.pos_iff.mpr hμ).ne'
    have hF : ∀ (v : FinitePlace K) (i : Fin n),
        v (L (submoduleZMod_2 v i) ⬝ᵥ (μ • x)) / finiteNorm v (μ • x) = v (L (submoduleZMod_2 v i) ⬝ᵥ x) / finiteNorm v x := by
      intro v i
      rw [finiteNormEq, dotProduct_smul, smul_eq_mul, map_mul]
      exact mul_div_mul_left _ _ (FinitePlace.pos_iff.mpr hμ).ne'
    unfold lhs
    simp_rw [hI, hF]
  · intro K _ _ n x hx
    exact ⟨relativeLogHeightPos hx, affineHeightNonneg_2 hx⟩
  · intro K _ _ m n x e hy
    exact affineHeightBound_9 x e hy
  · intro K _ _ n x h hx hint hh
    exact affineHeightLeH hx hint hh
  · intro K _ _ n R L r hr
    refine ⟨?_, le_ciSup (Finite.bddAbove_range fun r => formHeight (L r)) r⟩
    have hc : (fun i => (Fin.cons 1 (L r) : Fin (n + 1) → K) (Fin.succEmb n i)) = L r := by
      funext i
      simp
    have := affineHeightBound_9 (Fin.cons 1 (L r) : Fin (n + 1) → K) (Fin.succEmb n)
      (by rw [hc]; exact hr)
    rw [hc] at this
    exact this
  · intro K _ _ n R L T
    have h1 : 0 ≤ Real.log |(discr K : ℝ)| := logNonneg_15
    have h2 : 0 ≤ Real.log (idealAbsNorm T) := Real.log_nonneg (oneBound_232 T)
    have h3 : 0 ≤ listHeight L := Real.iSup_nonneg fun r => formHeightNonneg_2 (L r)
    refine ⟨h1, h2, h3, ?_⟩
    unfold prodMemF
    linarith
  · intro K _ _ n R L T infinitePlaceAux_42 submoduleZMod_2 hF a b x lam hS
    obtain ⟨hli, hallAux⟩ := hS
    refine ⟨fun k => ?_, fun k k' hk => ?_⟩
    · rw [(hallAux k).2.1]
      exact infMatrixPos hF b (hli.ne_zero k)
    · rw [(hallAux k').2.1]
      refine (hallAux k).2.2 (x k') (hallAux k').1 ?_
      exact hli.notMem_span_image (s := {j : Fin n | j.val < k.val}) (Nat.not_lt.mpr hk)
end Arithmetic.Roth.Subspace
end
end

/- P.M42497 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix
namespace MulHeightSumElimZeroEqNontrivialTheory
variable {K : Type} [Field K] [NumberField K]
/-- 改写后证明两项恒等式。 -/
theorem infinitePlaceNormEmbeddingEqEq (w : InfinitePlace K) (k : ℤ) : w (k : K) = |(k : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]
/-- 改写后证明该量非负。 -/
theorem valueNonneg_70 (v : FinitePlace K) (a : K) : 0 ≤ v a := by
  rw [← FinitePlace.norm_embedding_eq]
  exact norm_nonneg _
/-- 改写后证明至多为一。 -/
theorem oneBound_52 (v : FinitePlace K) (k : ℤ) : v (k : K) ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (k : 𝓞 K)
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  simpa using h
/-- 化简后证明infiniteNorm恒等式。 -/
theorem infiniteNormEq_4 {n : ℕ} (w : InfinitePlace K) (x : Fin n → ℤ) :
    infiniteNorm w (fun i => (x i : K)) = arithmeticRoth_4 x := by
  unfold infiniteNorm arithmeticRoth_4
  simp only [infinitePlaceNormEmbeddingEqEq]
/-- 分情形证明乘积至多为一。 -/
theorem prodLeOne {α : Type} {g : α → ℝ} (h0 : ∀ a, 0 ≤ g a)
    (h1 : ∀ a, g a ≤ 1) : ∏ᶠ a, g a ≤ 1 := by
  by_cases hs : (Function.mulSupport g).Finite
  · rw [finprod_eq_prod g hs]
    exact Finset.prod_le_one₀ (fun a _ => h0 a) (fun a _ => h1 a)
  · rw [finprod_of_infinite_mulSupport hs]
/-- 改写后证明relativeLogHeight的上界。 -/
theorem relativeLogHeightLeFinrank {n : ℕ} (x : Fin n → ℤ) :
    relativeLogHeight (fun i => (x i : K)) ≤ arithmeticRoth_4 x ^ Module.finrank ℚ K := by
  have hS : 0 ≤ arithmeticRoth_4 x := Real.iSup_nonneg fun i => abs_nonneg _
  have hfin : ∏ᶠ v : FinitePlace K, finiteNorm v (fun i => (x i : K)) ≤ 1 :=
    prodLeOne (fun v => Real.iSup_nonneg fun i => valueNonneg_70 v _)
      fun v => Real.iSup_le (fun i => oneBound_52 v (x i)) zero_le_one
  have hinf : ∏ w : InfinitePlace K, infiniteNorm w (fun i => (x i : K)) ^ w.mult =
      arithmeticRoth_4 x ^ Module.finrank ℚ K := by
    simp only [infiniteNormEq_4]
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  unfold relativeLogHeight
  rw [hinf]
  exact mul_le_of_le_one_right (pow_nonneg hS _) hfin
/-- 改写后证明relativeLogHeight恒等式。 -/
theorem relativeLogHeightEqHeight {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    relativeLogHeight x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl
/-- 改写后证明Height.mulHeight恒等式。 -/
theorem heightEq_14 {ι : Type} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    Height.mulHeight (Sum.elim x (-x)) = Height.mulHeight x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i⟩
  have hx' : Sum.elim x (-x) ≠ 0 := Function.ne_iff.mpr ⟨.inl i, by simpa using hi⟩
  rw [Height.mulHeight_eq hx, Height.mulHeight_eq hx']
  have H (v : AbsoluteValue K ℝ) : ⨆ j, v (Sum.elim x (-x) j) = ⨆ i, v (x i) := by
    refine le_antisymm (ciSup_le fun j => ?_)
      (ciSup_le fun i => Finite.le_ciSup_of_le (Sum.inl i) le_rfl)
    cases j with
    | inl i => exact Finite.le_ciSup_of_le i le_rfl
    | inr i => simpa using Finite.le_ciSup_of_le (f := fun i => v (x i)) i le_rfl
  congr <;> ext1 v
  · exact H v
  · exact H v.val
/-- 用外延性验证所需的g存在。 -/
theorem existsInjectiveInjective (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (φ τ : M →+* ℂ) : ∃ g : M ≃ₐ[ℚ] M, ∀ a, φ (g a) = τ a := by
  let Φ : (M ≃ₐ[ℚ] M) → (M →+* ℂ) := fun g => φ.comp (g : M →+* M)
  have hinj : Function.Injective Φ := by
    intro g₁ g₂ h
    ext a
    exact φ.injective (by simpa [Φ] using RingHom.congr_fun h a)
  have hcard : Nat.card (M ≃ₐ[ℚ] M) = Nat.card (M →+* ℂ) := by
    rw [IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, NumberField.Embeddings.card]
  obtain ⟨g, hg⟩ := ((Nat.bijective_iff_injective_and_card Φ).mpr ⟨hinj, hcard⟩).2 τ
  exact ⟨g, fun a => by simpa [Φ] using RingHom.congr_fun hg a⟩
/-- 分情形证明所需的y存在。 -/
theorem affineHeightDistinct_2 {n : ℕ} (hn : 2 ≤ n) {x : Fin n → K} (hx : x ≠ 0) :
    ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affHt y ≤ affHt x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j₀, hMulLeAdd⟩ := exists_ne i₀
  let X : (Fin n ⊕ Fin n) ⊕ Unit → K := Sum.elim (Sum.elim x (-x)) 0
  let φ : Fin n → (Fin n ⊕ Fin n) ⊕ Unit := fun k =>
    if k = i₀ then .inl (.inl j₀) else if k = j₀ then .inl (.inr i₀) else .inr ()
  let u : Fin n → K := Pi.single i₀ (x j₀) - Pi.single j₀ (x i₀)
  have hu : u = X ∘ φ := by
    funext k
    simp only [u]
    by_cases h1 : k = i₀
    · rw [h1]
      have hφ : φ i₀ = .inl (.inl j₀) := by simp [φ]
      rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hMulLeAdd.symm, sub_zero]
      rfl
    · by_cases h2 : k = j₀
      · rw [h2]
        have hφ : φ j₀ = .inl (.inr i₀) := by simp [φ, hMulLeAdd]
        rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hMulLeAdd, zero_sub]
        rfl
      · have hφ : φ k = .inr () := by simp [φ, h1, h2]
        rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_of_ne h1,
          Pi.single_eq_of_ne h2, sub_zero]
        rfl
  have hu0 : u ≠ 0 := by
    intro h
    have h2 := congrFun h j₀
    simp [u, Pi.single_apply, hMulLeAdd] at h2
    exact hi₀ h2
  refine ⟨u, hu0, ?_, ?_⟩
  · simp only [u]
    rw [sub_dotProduct, single_dotProduct, single_dotProduct]
    ring
  · have hmul : Height.mulHeight u ≤ Height.mulHeight x := by
      rw [hu]
      calc Height.mulHeight (X ∘ φ) ≤ Height.mulHeight X := Height.mulHeight_comp_le φ X
        _ = Height.mulHeight (Sum.elim x (-x)) := Height.mulHeight_sumElim_zero_eq _
        _ = Height.mulHeight x := heightEq_14 hx
    unfold affHt
    rw [relativeLogHeightEqHeight hu0, relativeLogHeightEqHeight hx]
    exact div_le_div_of_nonneg_right (Real.log_le_log (Height.mulHeight_pos _) hmul)
      (Nat.cast_nonneg _)
/-- 由多项式不等式推出two的上界。 -/
theorem mvPolyLeAdjoinMembership (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (n R d t e : ℕ) (he : e ≤ d.factorial)
    {two hy hL' hL DifferentiableAtMatrixCond MatrixDetCond_4 : ℝ} (hz : two ≤ e * hy + Real.log e)
    (hyh : hy ≤ A n (R * e) e t * (1 + hL' + DifferentiableAtMatrixCond)) (hHLBound : hL' ≤ hL) (hHLNonneg : 0 ≤ hL')
    (hValueNonneg_123 : 0 ≤ DifferentiableAtMatrixCond) (hclosedAux_2 : DifferentiableAtMatrixCond ≤ C d * (1 + MatrixDetCond_4)) (hDF : 0 ≤ MatrixDetCond_4) :
    two ≤ adjoinMembership A C n R d t * (1 + hL + MatrixDetCond_4) := by
  have hL0Aux : 0 ≤ hL := hHLNonneg.trans hHLBound
  have hC0Aux : (0 : ℝ) ≤ C d := Nat.cast_nonneg _
  have hB1 : 1 ≤ 1 + hL + MatrixDetCond_4 := by linarith
  have hExpEqMulPos : 0 ≤ 1 + hL' + DifferentiableAtMatrixCond := by linarith
  have hHLEqBy : 1 + hL' + DifferentiableAtMatrixCond ≤ ((C d : ℝ) + 1) * (1 + hL + MatrixDetCond_4) := by
    nlinarith [mul_nonneg hC0Aux hL0Aux]
  have he1 : (e : ℝ) ≤ d.factorial := by exact_mod_cast he
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have hAle : (A n (R * e) e t : ℝ) ≤
      ∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ) :=
    Finset.single_le_sum (f := fun e' => (A n (R * e') e' t : ℝ)) (fun i _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le he))
  have hRangeEqSumNonneg : (0 : ℝ) ≤ ∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ) :=
    Finset.sum_nonneg fun i _ => by positivity
  have hLogEq_29 : (0 : ℝ) ≤ d.factorial := Nat.cast_nonneg _
  have hstepA : (e : ℝ) * hy ≤ (d.factorial : ℝ) *
      ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
        (((C d : ℝ) + 1) * (1 + hL + MatrixDetCond_4))) := by
    calc (e : ℝ) * hy ≤ (e : ℝ) * ((A n (R * e) e t : ℝ) * (1 + hL' + DifferentiableAtMatrixCond)) :=
          mul_le_mul_of_nonneg_left hyh he0
      _ ≤ _ := mul_le_mul he1 (mul_le_mul hAle hHLEqBy hExpEqMulPos hRangeEqSumNonneg)
          (mul_nonneg (by positivity) hExpEqMulPos) hLogEq_29
  have diffExp : Real.log e ≤ (d.factorial : ℝ) * (1 + hL + MatrixDetCond_4) := by
    calc Real.log e ≤ e := Real.log_le_self he0
      _ ≤ d.factorial := he1
      _ ≤ (d.factorial : ℝ) * (1 + hL + MatrixDetCond_4) := le_mul_of_one_le_right hLogEq_29 hB1
  have hq : ((adjoinMembership A C n R d t : ℕ) : ℝ) = (d.factorial : ℝ) * ((C d : ℝ) + 1) *
      (∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) + d.factorial + 1 := by
    unfold adjoinMembership
    push_cast
    ring
  rw [hq]
  calc two ≤ (e : ℝ) * hy + Real.log e := hz
    _ ≤ (d.factorial : ℝ) * ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
          (((C d : ℝ) + 1) * (1 + hL + MatrixDetCond_4))) + (d.factorial : ℝ) * (1 + hL + MatrixDetCond_4) :=
        (add_le_add) hstepA diffExp
    _ ≤ (d.factorial : ℝ) * ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
          (((C d : ℝ) + 1) * (1 + hL + MatrixDetCond_4))) + (d.factorial : ℝ) * (1 + hL + MatrixDetCond_4) +
          (1 + hL + MatrixDetCond_4) := le_add_of_nonneg_right (zero_le_one.trans hB1)
    _ = _ := by ring
end MulHeightSumElimZeroEqNontrivialTheory
open MulHeightSumElimZeroEqNontrivialTheory in
/-- 用反证法证明AdjoinMembershipCond。 -/
theorem hdiscFinrank : AdjoinMembershipCond := by
  intro A C hNF schemeAux_20 baseAux_25 mulHeightAux_3 hTr n R d t hn F _ _ hF σ L f coeFinsetProd_2 x hx hP _
  obtain ⟨M, _, _, _, ι, τ, hτ, hdegAux, hdisc⟩ := schemeAux_20 d F hF σ
  obtain ⟨e, he⟩ : ∃ e, Module.finrank ℚ M = e := ⟨_, rfl⟩
  rw [he] at hdegAux
  have hτ' : ∀ a, τ (ι a) = σ a := fun a => by rw [← hτ]; rfl
  have hOrderOfEqCard : Fintype.card (M ≃ₐ[ℚ] M) = e := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, he]
  let P : Fin R × (M ≃ₐ[ℚ] M) ≃ Fin (R * e) :=
    (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFinOfCardEq hOrderOfEqCard)).trans finProdFinEquiv
  let L' : Fin (R * e) → Fin n → M := fun k j => (P.symm k).2 (ι (L (P.symm k).1 j))
  have hL' : ∀ r g, L' (P (r, g)) = fun j => g (ι (L r j)) := by
    intro r g
    funext j
    simp [L']
  choose subA6 hEvalEqZero using fun w : InfinitePlace M => existsInjectiveInjective M w.embedding τ
  let infinitePlaceAux_42 : InfinitePlace M → Fin n → Fin (R * e) := fun w i => P (f i, subA6 w)
  let submoduleZMod_2 : FinitePlace M → Fin n → Fin (R * e) := fun _ i => P (f i, 1)
  let xM : Fin n → M := fun i => (x i : M)
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  have hAevalEqRange : xM ≠ 0 := fun h => hi₀ (by simpa [xM] using congrFun h i₀)
  have posLogAux_3 : Frames L' ∅ infinitePlaceAux_42 submoduleZMod_2 := by
    refine ⟨fun w => ?_, fun v hvAux => by simp at hvAux⟩
    have mulLeAdd : (fun i => L' (infinitePlaceAux_42 w i)) =
        (((subA6 w : M →+* M).comp ι).mapMatrix (Matrix.of fun i j => L (f i) j)).row := by
      funext i j
      simp [infinitePlaceAux_42, hL', Matrix.row]
    rw [mulLeAdd, Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      ← RingHom.map_det]
    apply IsUnit.map
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact Matrix.linearIndependent_row_iff_isUnit.mp coeFinsetProd_2
  have hvalAux : ∀ (w : InfinitePlace M) (i : Fin n),
      w (L' (infinitePlaceAux_42 w i) ⬝ᵥ xM) = ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ := by
    intro w i
    rw [← InfinitePlace.norm_embedding_eq, show infinitePlaceAux_42 w i = P (f i, subA6 w) from rfl, hL']
    simp only [dotProduct, xM, map_sum, map_mul, map_intCast, hEvalEqZero, hτ']
  have hnI : ∀ w : InfinitePlace M, infiniteNorm w xM = arithmeticRoth_4 x := fun w => infiniteNormEq_4 w x
  have hlhs : lhs L' ∅ infinitePlaceAux_42 submoduleZMod_2 xM =
      (∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / arithmeticRoth_4 x) ^ e := by
    unfold lhs
    rw [Finset.prod_empty, mul_one]
    simp only [hvalAux, hnI, Finset.prod_pow]
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, he]
  have hS1 : 1 ≤ arithmeticRoth_4 x := by
    have h1 : (1 : ℝ) ≤ |(x i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
    exact h1.trans (by unfold arithmeticRoth_4; exact Finite.le_ciSup_of_le i₀ le_rfl)
  have hSPos : 0 < arithmeticRoth_4 x := one_pos.trans_le hS1
  have hAevalGtElim : 0 ≤ ∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / arithmeticRoth_4 x :=
    Finset.prod_nonneg fun i _ => div_nonneg (norm_nonneg _) hSPos.le
  have hleAux : ∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / arithmeticRoth_4 x ≤
      arithmeticRoth_4 x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show -((n : ℝ) + 1 / ((t : ℝ) + 1)) = -(1 / ((t : ℝ) + 1)) + -(n : ℝ) by ring,
      Real.rpow_add hSPos, Real.rpow_neg hSPos.le (n : ℝ), Real.rpow_natCast, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hP (pow_nonneg hSPos.le n)
  have hrel : relativeLogHeight xM ≤ arithmeticRoth_4 x ^ e := by
    have h := relativeLogHeightLeFinrank (K := M) x
    rwa [he] at h
  obtain ⟨-, -, hpos, -, -, -, hbasic, -⟩ := heightLogHeight_2
  have hRelativeLogHeightEq : 0 < relativeLogHeight xM := (hpos M n xM hAevalEqRange).1
  have hz : -((n : ℝ) + 1 / ((t : ℝ) + 1)) ≤ 0 := by
    have : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hineq : lhs L' ∅ infinitePlaceAux_42 submoduleZMod_2 xM ≤ relativeLogHeight xM ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
    rw [hlhs]
    calc _ ≤ (arithmeticRoth_4 x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1)))) ^ e := pow_le_pow_left₀ hAevalGtElim hleAux e
      _ = (arithmeticRoth_4 x ^ e) ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
        rw [← Real.rpow_mul_natCast hSPos.le, ← Real.rpow_natCast_mul hSPos.le, mul_comm]
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hRelativeLogHeightEq hrel hz
  obtain ⟨y, hy0, hyx, hyh⟩ : ∃ y : Fin n → M, y ≠ 0 ∧ y ⬝ᵥ xM = 0 ∧
      affHt y ≤ (A n (R * e) e t : ℝ) * prodMemF L' ∅ := by
    by_cases hcaseA : (A n (R * e) e t : ℝ) * prodMemF L' ∅ < affHt xM
    · exact hNF n (R * e) e t hn M he L' ∅ infinitePlaceAux_42 submoduleZMod_2 posLogAux_3 xM hAevalEqRange hineq hcaseA
    · push Not at hcaseA
      obtain ⟨u, hu0, tendstoAtTop_26, hUpperRightHomEq⟩ := affineHeightDistinct_2 hn hAevalEqRange
      exact ⟨u, hu0, tendstoAtTop_26, hUpperRightHomEq.trans hcaseA⟩
  obtain ⟨z, hz0Aux, hzx, hMatrixDetEqProd⟩ := hTr M n x y hy0 hyx
  refine ⟨z, hz0Aux, hzx, ?_⟩
  rw [he] at hMatrixDetEqProd
  have hFormHeightEq_3 : ∀ k, formHeight (L' k) = formHeight (L (P.symm k).1) := by
    intro k
    unfold formHeight
    have hc : (Fin.cons 1 (L' k) : Fin (n + 1) → M) =
        fun i => (P.symm k).2.toRingEquiv (ι ((Fin.cons 1 (L (P.symm k).1) : Fin (n + 1) → F) i)) := by
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [L']
    rw [hc]
    exact (mulHeightAux_3 M (P.symm k).2.toRingEquiv (n + 1)
      fun i => ι ((Fin.cons 1 (L (P.symm k).1) : Fin (n + 1) → F) i)).trans
      (baseAux_25 F M ι (n + 1) (Fin.cons 1 (L (P.symm k).1)))
  have hHLBound : listHeight L' ≤ listHeight L := by
    have h0 := (hbasic F n R L ∅).2.2.1
    unfold listHeight at h0 ⊢
    exact Real.iSup_le (fun k => (hFormHeightEq_3 k).le.trans
      (Finite.le_ciSup_of_le (P.symm k).1 le_rfl)) h0
  have hHLNonneg : 0 ≤ listHeight L' := (hbasic M n (R * e) L' ∅).2.2.1
  have permAux_12 : prodMemF L' ∅ = 1 + listHeight L' + Real.log |(discr M : ℝ)| := by
    unfold prodMemF idealAbsNorm
    rw [Finset.prod_empty, Real.log_one, add_zero]
  rw [permAux_12] at hyh
  exact mvPolyLeAdjoinMembership A C n R d t e hdegAux hMatrixDetEqProd hyh hHLBound hHLNonneg (hbasic M n (R * e) L' ∅).1 hdisc
    (hbasic F n R L ∅).1
end Arithmetic.Roth.Subspace
end
end

/- P.M96169 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
namespace Arithmetic.Roth.Subspace
open Finset
/-- 由整数约束推出基数恒等式。 -/
theorem powersetCardEqSub {n p : ℕ} (hp : 1 ≤ p) (i : Fin n) :
    ((powersetCard p (univ : Finset (Fin n))).filter fun S => i ∈ S).card =
      (n - 1).choose (p - 1) := by
  classical
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hinsImpl : (univ : Finset (Fin n)) = insert i (univ.erase i) := (insert_erase (mem_univ i)).symm
  rw [hinsImpl, powersetCard_succ_insert (notMem_erase i univ), filter_union]
  have h1 : ((powersetCard (q + 1) (univ.erase i)).filter fun S => i ∈ S) = ∅ := by
    refine filter_eq_empty_iff.mpr fun S hS hiS => ?_
    exact notMem_erase i univ ((mem_powersetCard.mp hS).1 hiS)
  have h2 : (((powersetCard q (univ.erase i)).image (insert i)).filter fun S => i ∈ S) =
      (powersetCard q (univ.erase i)).image (insert i) :=
    filter_true_of_mem fun S hS => by
      obtain ⟨A, -, rfl⟩ := mem_image.mp hS
      exact mem_insert_self i A
  rw [h1, h2, empty_union, card_image_of_injOn, card_powersetCard, card_erase_of_mem (mem_univ i),
    card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  intro A hA B hB hAB
  have hIABound : i ∉ A := fun h => notMem_erase i univ ((mem_powersetCard.mp hA).1 h)
  have hiB : i ∉ B := fun h => notMem_erase i univ ((mem_powersetCard.mp hB).1 h)
  have := congrArg (fun S => S.erase i) hAB
  simpa [erase_insert hIABound, erase_insert hiB] using this
/-- 改写后证明和式恒等式。 -/
theorem cardEqSum_5 {n p : ℕ} (φ : Fin n → ℝ) (S : cardAux_27 n p) :
    ∑ a : Fin p, φ (cardFin n p (cardAux_11 n p S) a) = ∑ x ∈ S.1, φ x := by
  classical
  have hS : cardFin n p (cardAux_11 n p S) = S.1.orderEmbOfFin S.2 := by
    simp [cardFin]
  rw [hS]
  conv_rhs => rw [← image_orderEmbOfFin_univ S.1 S.2]
  rw [sum_image fun a _ b _ h => (S.1.orderEmbOfFin S.2).injective h]
/-- 改写后证明和式恒等式。 -/
theorem sumEq_62 {n p : ℕ} (hp : 1 ≤ p) (φ : Fin n → ℝ) :
    ∑ I : Fin (n.choose p), ∑ a : Fin p, φ (cardFin n p I a) =
      ((n - 1).choose (p - 1) : ℝ) * ∑ i, φ i := by
  classical
  rw [← (cardAux_11 n p).sum_comp]
  simp_rw [cardEqSum_5]
  rw [← sum_subtype (powersetCard p (univ : Finset (Fin n)))
    (fun S => by simp [mem_powersetCard]) (fun S => ∑ x ∈ S, φ x)]
  have : ∀ S : Finset (Fin n), ∑ x ∈ S, φ x = ∑ x, if x ∈ S then φ x else 0 := fun S => by
    rw [sum_ite_mem, univ_inter]
  simp_rw [this]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, powersetCardEqSub hp i, nsmul_eq_mul]
  simp only [mem_univ, if_true]
/-- 由整数约束推出和式的上界。 -/
theorem addBound_445 {p : ℕ} (f : Fin p → ℕ) (hf : StrictMono f) (a : Fin p) :
    ∀ j (hj : a.val + j < p), f a + j ≤ f ⟨a.val + j, hj⟩
  | 0, _ => le_of_eq (by simp)
  | j + 1, hj => by
    have ih := addBound_445 f hf a j (by omega)
    have : f ⟨a.val + j, by omega⟩ < f ⟨a.val + (j + 1), hj⟩ := hf (Fin.mk_lt_mk.mpr (by omega))
    omega
/-- 由整数约束推出和式的上界。 -/
theorem orderEmbOfFinLeAdd {n p : ℕ} (J : Finset (Fin n)) (hJA : J.card = p) (a : Fin p) :
    (J.orderEmbOfFin hJA a : ℕ) + p ≤ n + a := by
  have hmono : StrictMono fun b : Fin p => (J.orderEmbOfFin hJA b : ℕ) :=
    fun b c hbc => (J.orderEmbOfFin hJA).strictMono hbc
  have hb : a.val + (p - 1 - a.val) < p := by have := a.isLt; omega
  have h := addBound_445 _ hmono a (p - 1 - a.val) hb
  have hlt := (J.orderEmbOfFin hJA ⟨a.val + (p - 1 - a.val), hb⟩).isLt
  have := a.isLt
  omega
/-- 由整数约束推出乘积的上界。 -/
theorem orderEmbOfFinLeProd {n k p : ℕ} (hkp : k + p = n) (hk1Aux : 1 ≤ k) (hp : 1 ≤ p)
    (f : Fin n → ℝ) (rEqZero : ∀ i, 0 ≤ f i) (hmono : Monotone f) (J : Finset (Fin n))
    (hJA : J.card = p) (range117 : ∃ i ∈ J, i.val < k) :
    (∏ a : Fin p, f (J.orderEmbOfFin hJA a)) * f ⟨k, by omega⟩ ≤
      f ⟨k - 1, by omega⟩ * ∏ a : Fin p, f ⟨k + a.val, by have := a.isLt; omega⟩ := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h0 : f (J.orderEmbOfFin hJA 0) ≤ f ⟨k - 1, by omega⟩ := by
    apply hmono
    obtain ⟨i, hIMemRange, hik⟩ := range117
    have hz : J.orderEmbOfFin hJA 0 = J.min' ⟨i, hIMemRange⟩ :=
      orderEmbOfFin_zero hJA (Nat.succ_pos q)
    rw [hz, Fin.le_iff_val_le_val]
    have := J.min'_le i hIMemRange
    rw [Fin.le_iff_val_le_val] at this
    simp only
    omega
  have hs : ∏ a : Fin q, f (J.orderEmbOfFin hJA a.succ) ≤
      ∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by have := a.isLt; simp; omega⟩ := by
    refine Finset.prod_le_prod₀ (fun a _ => rEqZero _) fun a _ => hmono ?_
    rw [Fin.le_iff_val_le_val]
    have := orderEmbOfFinLeAdd J hJA a.succ
    simp only [Fin.val_succ] at this ⊢
    omega
  have hk : f ⟨k, by omega⟩ = f ⟨k + (0 : Fin (q + 1)).val, by simp; omega⟩ := by simp
  have hA : 0 ≤ ∏ a : Fin q, f (J.orderEmbOfFin hJA a.succ) := prod_nonneg fun a _ => rEqZero _
  rw [← hk]
  calc f (J.orderEmbOfFin hJA 0) * (∏ a : Fin q, f (J.orderEmbOfFin hJA a.succ)) * f ⟨k, by omega⟩
      ≤ f ⟨k - 1, by omega⟩ * (∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by
          have := a.isLt; simp; omega⟩) * f ⟨k, by omega⟩ := by
        gcongr
        · exact rEqZero _
        · exact rEqZero _
    _ = f ⟨k - 1, by omega⟩ * (f ⟨k, by omega⟩ * ∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by
          have := a.isLt; simp; omega⟩) := by ring
/-- 由cardFin推出Function.Injective。 -/
theorem injectiveAux_41 (n s : ℕ) (I : Fin (n.choose s)) : Function.Injective (cardFin n s I) := by
  unfold cardFin
  exact (Finset.orderEmbOfFin _ _).injective
/-- 由整数约束推出差的上界。 -/
theorem subBound_16 {n k : ℕ} (hk : k < n) (hk1Aux : 1 ≤ k) : 2 ≤ n.choose (n - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, m + 1 - k = q + 1 := ⟨m - k, by omega⟩
  rw [hq, Nat.choose_succ_succ']
  have h1 := Nat.choose_pos (show q ≤ m by omega)
  have h2 := Nat.choose_pos (show q + 1 ≤ m by omega)
  omega
/-- 逐步推得乘积的上界。 -/
theorem factorialBound_8 {n p : ℕ} (hp : p ≤ n) : n.choose p * p.factorial ≤ n.factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial hp
  calc n.choose p * p.factorial ≤ n.choose p * p.factorial * (n - p).factorial :=
        Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    _ = n.factorial := h
/-- 由多项式不等式推出乘积的上界。 -/
theorem factorialBound_11 (n d C₃ finitePlace_24 : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 1) + n.factorial + n * finitePlace_24 + C₃ + n * ((d : ℝ) + 1) * (n.factorial + n) ≤
      ((C₃ : ℝ) + finitePlace_24 + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((n.factorial : ℝ) + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (1 : ℝ) ≤ (C₃ : ℝ) + finitePlace_24 + 1 := by have := (Nat.cast_nonneg C₃ : (0 : ℝ) ≤ _); have := (Nat.cast_nonneg finitePlace_24 : (0 : ℝ) ≤ _); linarith
  have hb : (1 : ℝ) ≤ (d : ℝ) + 1 := by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ _); linarith
  have rEqZero : (0 : ℝ) ≤ n.factorial := Nat.cast_nonneg _
  have hf : (1 : ℝ) ≤ (n.factorial : ℝ) + 1 := by linarith
  set cc : ℝ := (C₃ : ℝ) + finitePlace_24 + 1
  set bbA : ℝ := (d : ℝ) + 1
  set rangeEq_3 : ℝ := (n.factorial : ℝ) + 1
  set Q := cc * bbA * rangeEq_3
  have hcb : 1 ≤ cc * bbA := one_le_mul_of_one_le_of_one_le hc hb
  have hbf : 1 ≤ bbA * rangeEq_3 := one_le_mul_of_one_le_of_one_le hb hf
  have hQ1Aux : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hcb hf
  have hQc : cc ≤ Q := by
    have : cc * 1 ≤ cc * (bbA * rangeEq_3) := mul_le_mul_of_nonneg_left hbf (by linarith)
    simp only [Q]; nlinarith
  have hQf : rangeEq_3 ≤ Q := by
    have : 1 * rangeEq_3 ≤ (cc * bbA) * rangeEq_3 := mul_le_mul_of_nonneg_right hcb (by linarith)
    simp only [Q]; linarith
  have hRangeEqEqBy : bbA * rangeEq_3 ≤ Q := by
    have : 1 * (bbA * rangeEq_3) ≤ cc * (bbA * rangeEq_3) := mul_le_mul_of_nonneg_right hc (by linarith)
    simp only [Q]; nlinarith
  have hQb : bbA ≤ Q := by
    have : bbA * 1 ≤ bbA * rangeEq_3 := mul_le_mul_of_nonneg_left hf (by linarith)
    linarith
  have hn0Aux : (0 : ℝ) ≤ n := by linarith
  have a1 : (n : ℝ) * cc ≤ n * Q := mul_le_mul_of_nonneg_left hQc hn0Aux
  have a2 : (n : ℝ) * (bbA * rangeEq_3) ≤ n * Q := mul_le_mul_of_nonneg_left hRangeEqEqBy hn0Aux
  have a3 : (n : ℝ) ^ 2 * bbA ≤ n ^ 2 * Q := mul_le_mul_of_nonneg_left hQb (by positivity)
  have a4A : ((n : ℝ) + 1) * 1 ≤ ((n : ℝ) + 1) * Q := mul_le_mul_of_nonneg_left hQ1Aux (by linarith)
  have ackBd2 : (C₃ : ℝ) ≤ n * C₃ := le_mul_of_one_le_left (Nat.cast_nonneg _) hn'
  have ackBd3 : (n : ℝ) * bbA * (n.factorial + n) = n * (bbA * rangeEq_3) - n * bbA + n ^ 2 * bbA := by
    simp only [rangeEq_3]; ring
  have a7 : (0 : ℝ) ≤ n * bbA := by positivity
  have ackBd5 : cc * (n + 2) ^ 2 * bbA * rangeEq_3 = Q * (n ^ 2 + 4 * n + 4) := by simp only [Q]; ring
  rw [ackBd5]
  nlinarith
end Arithmetic.Roth.Subspace
end

/- P.M94919 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 逐点验证dim4恒等式。 -/
theorem dimEq_17 {s : ℕ} (u : Fin s → Fin n → K) (c : Fin s → K) :
    dim4 (fun a => c a • u a) = (∏ a, c a) • dim4 u := by
  funext I
  simp only [dim4, Pi.smul_apply, smul_eq_mul]
  exact Matrix.det_mul_row c _
/-- 逐点验证和式恒等式。 -/
theorem dimEqDet_2 {s : ℕ} (u : Fin s → Fin n → K) (P : Matrix (Fin s) (Fin s) K) :
    dim4 (fun b => ∑ a, P a b • u a) = P.det • dim4 u := by
  funext I
  simp only [dim4, Pi.smul_apply, smul_eq_mul]
  have e : (Matrix.of fun a b => (∑ c, P c b • u c) (cardFin n s I a)) =
      (Matrix.of fun a b => u b (cardFin n s I a)) * P := by
    ext a b
    simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [e, Matrix.det_mul, mul_comm]
/-- 由dimEq_17推出dimAux_6恒等式。 -/
theorem dimEq_14 {R k : ℕ} (L : Fin R → Fin n → K) (m : Fin R → K) (J : Fin k → Fin R) :
    dimAux_6 (fun r => m r • L r) J = (∏ a, m (J a)) • dimAux_6 L J :=
  dimEq_17 (fun a => L (J a)) fun a => m (J a)
/-- 用外延性验证submodAux_107恒等式。 -/
theorem submodEq_42 {R k : ℕ} (L : Fin R → Fin n → K) {m : Fin R → K}
    (hm : ∀ r, m r ≠ 0) (om : Fin (n.choose k) → K) :
    submodAux_107 (fun r => m r • L r) om = submodAux_107 L om := by
  have hc : ∀ J : Fin k → Fin R, (∏ a, m (J a)) ≠ 0 := fun J =>
    Finset.prod_ne_zero_iff.mpr fun a _ => hm (J a)
  ext vMembership_5
  show (∀ J : Fin k → Fin R, dimAux_6 (fun r => m r • L r) J ⬝ᵥ om = 0 →
      dimAux_6 (fun r => m r • L r) J ⬝ᵥ vMembership_5 = 0) ↔
    ∀ J : Fin k → Fin R, dimAux_6 L J ⬝ᵥ om = 0 → dimAux_6 L J ⬝ᵥ vMembership_5 = 0
  simp only [dimEq_14, smul_dotProduct, smul_eq_mul, mul_eq_zero, hc, false_or]
/-- 用外延性验证submodAux_107恒等式。 -/
theorem submodEq_164 {R k : ℕ} (L : Fin R → Fin n → K) {c : K} (hc : c ≠ 0)
    (om : Fin (n.choose k) → K) : submodAux_107 L (c • om) = submodAux_107 L om := by
  ext vMembership_5
  show (∀ J : Fin k → Fin R, dimAux_6 L J ⬝ᵥ (c • om) = 0 → dimAux_6 L J ⬝ᵥ vMembership_5 = 0) ↔
    ∀ J : Fin k → Fin R, dimAux_6 L J ⬝ᵥ om = 0 → dimAux_6 L J ⬝ᵥ vMembership_5 = 0
  simp only [dotProduct_smul, smul_eq_mul, mul_eq_zero, hc, false_or]
/-- 逐点验证IsRigid。 -/
theorem linearIndependentOfComp {R s : ℕ} (L : Fin R → Fin n → K) {T : Submodule K (Fin n → K)}
    (hs : Module.finrank K T = s) {u : Fin s → Fin n → K} (hu : ∀ a, u a ∈ T)
    (hli : LinearIndependent K u) (hbot : T ≠ ⊥) (htop : T ≠ ⊤)
    (hE : submodAux_107 L (dim4 u) = Submodule.span K {dim4 u}) : IsRigid L T := by
  subst hs
  refine ⟨hbot, htop, ?_⟩
  have linearIndependentAux_54 : LinearIndependent K (fun a => (⟨u a, hu a⟩ : T)) :=
    LinearIndependent.of_comp T.subtype hli
  let e := basisOfLinearIndependentOfCardEqFinrank' _ linearIndependentAux_54 (Fintype.card_fin _)
  let e' := Module.finBasisOfFinrankEq K T rfl
  have he : ∀ i, ((e i : T) : Fin n → K) = u i := fun i => by
    simp [e]
  have hcol : finrankAux_2 T = fun j => ∑ i, e.toMatrix e' i j • u i := by
    funext j
    calc finrankAux_2 T j = ((e' j : T) : Fin n → K) := rfl
      _ = ((∑ i, e.toMatrix e' i j • e i : T) : Fin n → K) := by
          rw [e.sum_toMatrix_smul_self e' j]
      _ = ∑ i, e.toMatrix e' i j • u i := by
          simp only [Submodule.coe_sum, Submodule.coe_smul, he]
  have hdetAux : IsUnit (e.toMatrix e').det := by
    rw [← Module.Basis.det_apply]
    exact e.isUnit_det e'
  rw [hcol, dimEqDet_2, submodEq_164 L hdetAux.ne_zero, hE,
    Submodule.span_singleton_smul_eq hdetAux]
/-- 用外延性验证Submodule.span恒等式。 -/
theorem submodEq_174 (x : Fin n → Fin n → K) {k : ℕ} (hk : k ≤ n) :
    Submodule.span K (Set.range (castLEAux x k hk)) = maxIdealMem x k := by
  unfold maxIdealMem castLEAux
  congr 1
  ext z
  simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨Fin.castLE hk a, a.2, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, congrArg x (Fin.ext rfl)⟩
/-- 改写后证明维数恒等式。 -/
theorem finrankEqK_2 {x : Fin n → Fin n → K} (hli : LinearIndependent K x) {k : ℕ}
    (hk : k ≤ n) : Module.finrank K (maxIdealMem x k) = k := by
  have h := hli.comp _ (Fin.castLE_injective hk)
  rw [← submodEq_174 x hk, finrank_span_eq_card (b := castLEAux x k hk) h, Fintype.card_fin]
/-- 由span_mono推出maxIdealMem的上界。 -/
theorem submodSpanMonoLe (x : Fin n → Fin n → K) {k k' : ℕ} (h : k ≤ k') : maxIdealMem x k ≤ maxIdealMem x k' :=
  Submodule.span_mono (Set.image_mono fun j (hj : j.val < k) => lt_of_lt_of_le hj h)
/-- 化简后证明maxIdealMem恒等式。 -/
theorem botEq_13 (x : Fin n → Fin n → K) : maxIdealMem x 0 = ⊥ := by
  simp [maxIdealMem]
/-- 用外延性验证maxIdealMem恒等式。 -/
theorem topEq_15 {x : Fin n → Fin n → K} (hli : LinearIndependent K x) : maxIdealMem x n = ⊤ := by
  have e : x '' {j : Fin n | j.val < n} = Set.range x := by
    rw [← Set.image_univ]
    congr 1
    ext j
    simp [j.2]
  rw [maxIdealMem, e]
  exact hli.span_eq_top_of_card_eq_finrank' (by simp)
/-- 改写后证明属于maxIdealMem。 -/
theorem castLEMembership (x : Fin n → Fin n → K) {k : ℕ} (hk : k ≤ n) (a : Fin k) :
    castLEAux x k hk a ∈ maxIdealMem x k := by
  rw [← submodEq_174 x hk]
  exact Submodule.subset_span (Set.mem_range_self a)
/-- 由整数约束推出IsRigid。 -/
theorem castLEMembershipCastLEInjective {R : ℕ} (L : Fin R → Fin n → K) {x : Fin n → Fin n → K}
    (hli : LinearIndependent K x) {k : ℕ} (hk : k < n) (hk1Aux : 1 ≤ k)
    (hE : submodAux_107 L (dim4 (castLEAux x k hk.le)) =
      Submodule.span K {dim4 (castLEAux x k hk.le)}) : IsRigid L (maxIdealMem x k) := by
  have hfr := finrankEqK_2 hli hk.le
  refine linearIndependentOfComp L hfr (castLEMembership x hk.le)
    (hli.comp _ (Fin.castLE_injective hk.le)) ?_ ?_ hE
  · intro h0
    rw [h0, finrank_bot] at hfr
    omega
  · intro h0
    rw [h0, finrank_top, Module.finrank_fin_fun] at hfr
    omega
/-- 用归纳法证明对数的上界。 -/
theorem logLeMul_4 {n mvPA : ℕ} (lam : Fin n → ℝ) (hlpAux : ∀ j, 0 < lam j)
    (hlm : Monotone lam) (hOneLeMvPoly : 1 ≤ mvPA) (hMvPolyLeN : mvPA ≤ n) (hLamLeOne_2 : ∀ h : mvPA - 1 < n, lam ⟨mvPA - 1, h⟩ ≤ 1)
    {q : ℝ} (hq0Aux : 0 ≤ q)
    (hE : ∀ k (hk : k < n), mvPA ≤ k → Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < q) :
    ∑ j : Fin n, Real.log (lam j) ≤ q * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  have diffExp : ∀ j (hj : j < n), Real.log (lam ⟨j, hj⟩) ≤ (j : ℝ) * q := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 : lam ⟨0, hj⟩ ≤ 1 := (hlm (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans (hLamLeOne_2 (by omega))
      simpa using Real.log_nonpos (hlpAux _).le h1
    | succ j ih =>
      intro hj
      by_cases hjk : j + 1 < mvPA
      · have h1 : lam ⟨j + 1, hj⟩ ≤ 1 :=
          (hlm (Fin.mk_le_mk.mpr (by omega))).trans (hLamLeOne_2 (by omega))
        have h2 := Real.log_nonpos (hlpAux _).le h1
        have h3 : 0 ≤ ((j + 1 : ℕ) : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq0Aux
        linarith
      · push Not at hjk
        have h1 := hE (j + 1) hj hjk
        have h2 := ih (by omega)
        rw [Real.log_div (hlpAux _).ne' (hlpAux _).ne'] at h1
        have e : lam ⟨j + 1 - 1, by omega⟩ = lam ⟨j, by omega⟩ := rfl
        rw [e] at h1
        push_cast
        linarith
  have hSumBoundLePow : ∀ N : ℕ, (∑ i ∈ Finset.range N, (i : ℝ)) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast
      ring
  have h1 : ∑ j : Fin n, Real.log (lam j) ≤ ∑ j : Fin n, ((j : ℕ) : ℝ) * q :=
    Finset.sum_le_sum fun j _ => diffExp j.val j.isLt
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j => (j : ℝ)) n] at h1
  have h2 : ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    linarith [hSumBoundLePow n]
  rw [h2] at h1
  linarith
/-- 由线性关系推出幂非负。 -/
theorem powNonneg_3 (c₃ hComputableGt_3 hComputableGt_4 computableAux_143 n R d t g : ℕ) (hn : 1 ≤ n) (hR : 1 ≤ R) {M : ℝ}
    (hM : M = ((c₃ : ℝ) + hComputableGt_3 + computableAux_143 + 1) * ((hComputableGt_4 : ℝ) + 1) * ((n : ℝ) + R + 1) * ((d : ℝ) + 1) *
      ((R : ℝ) ^ n + 1)) :
    0 ≤ M ∧ (hComputableGt_4 : ℝ) + 1 + R * (n + hComputableGt_4 + computableAux_143) ≤ M ∧
      (g : ℝ) * M ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) ∧
      2 * (n : ℝ) ^ 2 * ((t : ℝ) + 1) * ((hComputableGt_3 : ℝ) * ((hComputableGt_4 : ℝ) + 1)) ≤
        8 * n ^ 2 * (t + 1) * M * (g + 1) ∧
      2 * ((t : ℝ) + 1) * ((n : ℝ) * (computableAux_143 + hComputableGt_4 + 1) + (c₃ : ℝ) * ((hComputableGt_4 : ℝ) + 1)) ≤
        8 * n ^ 2 * (t + 1) * M * (g + 1) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hCardLeR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have idealAbsNorm_16 : (R : ℝ) ≤ (R : ℝ) ^ n := le_self_pow₀ hCardLeR (by omega)
  have h3 : (0 : ℝ) ≤ c₃ := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ hComputableGt_3 := Nat.cast_nonneg _
  have hs : (0 : ℝ) ≤ hComputableGt_4 := Nat.cast_nonneg _
  have hp : (0 : ℝ) ≤ computableAux_143 := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hrestA : (1 : ℝ) ≤ ((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      (by linarith [pow_nonneg (Nat.cast_nonneg R : (0 : ℝ) ≤ R) n])
  have hMatrixDistinct : M = ((c₃ : ℝ) + hComputableGt_3 + computableAux_143 + 1) * ((hComputableGt_4 : ℝ) + 1) *
      (((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1)) := by
    rw [hM]
    ring
  have f : ∀ a : ℝ, 0 ≤ a → a ≤ (c₃ : ℝ) + hComputableGt_3 + computableAux_143 + 1 → a * ((hComputableGt_4 : ℝ) + 1) ≤ M := by
    intro a ha hab
    have e2 : a * ((hComputableGt_4 : ℝ) + 1) ≤ ((c₃ : ℝ) + hComputableGt_3 + computableAux_143 + 1) * ((hComputableGt_4 : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hab (by linarith)
    have e3A : ((c₃ : ℝ) + hComputableGt_3 + computableAux_143 + 1) * ((hComputableGt_4 : ℝ) + 1) ≤ M := by
      rw [hMatrixDistinct]
      exact le_mul_of_one_le_right (by positivity) hrestA
    linarith
  have hM0Aux : ((c₃ : ℝ) + computableAux_143 + 1) * ((hComputableGt_4 : ℝ) + 1) ≤ M := f _ (by positivity) (by linarith)
  have hPowEqPowLtPowLeft_2 : (hComputableGt_3 : ℝ) * ((hComputableGt_4 : ℝ) + 1) ≤ M := f _ h7 (by linarith)
  have hMPos : 0 ≤ M := le_trans (by positivity) hM0Aux
  have hAddEqBy_4 : (hComputableGt_4 : ℝ) + 1 + R * (n + hComputableGt_4 + computableAux_143) ≤ M := by
    have e1 : 0 ≤ ((hComputableGt_4 : ℝ) + 1) * ((computableAux_143 : ℝ) + 1) * ((n : ℝ) + R + 1) * ((R : ℝ) + 1) -
        ((hComputableGt_4 : ℝ) + 1 + R * (n + hComputableGt_4 + computableAux_143)) := by
      ring_nf
      positivity
    have g1 : ((computableAux_143 : ℝ) + 1) * ((hComputableGt_4 : ℝ) + 1) * ((n : ℝ) + R + 1) ≤
        ((c₃ : ℝ) + hComputableGt_3 + computableAux_143 + 1) * ((hComputableGt_4 : ℝ) + 1) * ((n : ℝ) + R + 1) := by
      have h1 : (0 : ℝ) ≤ ((hComputableGt_4 : ℝ) + 1) * ((n : ℝ) + R + 1) := by positivity
      have := mul_le_mul_of_nonneg_right (by linarith : (computableAux_143 : ℝ) + 1 ≤ (c₃ : ℝ) + hComputableGt_3 + computableAux_143 + 1) h1
      linarith
    have g2 : ((R : ℝ) + 1) ≤ ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) := by
      have : (0 : ℝ) ≤ (d : ℝ) * ((R : ℝ) ^ n + 1) := by positivity
      linarith
    have contMap := mul_le_mul g1 g2 (by positivity) (by positivity)
    rw [hM]
    linarith
  have h8Aux : (1 : ℝ) ≤ 8 * n ^ 2 * (t + 1) := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hnR) (by linarith)
    linarith
  have hMg : M * (g + 1) ≤ 8 * n ^ 2 * (t + 1) * (M * (g + 1)) :=
    le_mul_of_one_le_left (mul_nonneg hMPos (by linarith)) h8Aux
  have hP0 : 0 ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * M := by positivity
  have hP1 : 0 ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * M * g := by positivity
  refine ⟨hMPos, hAddEqBy_4, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (by linarith : (g : ℝ) ≤ g + 1) hMPos
    linarith
  · have e1 := mul_le_mul_of_nonneg_left hPowEqPowLtPowLeft_2
      (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 * ((t : ℝ) + 1))
    linarith
  · have i1A : (n : ℝ) * (computableAux_143 + hComputableGt_4 + 1) + (c₃ : ℝ) * ((hComputableGt_4 : ℝ) + 1) ≤
        ((n : ℝ) + 1) * (((c₃ : ℝ) + computableAux_143 + 1) * ((hComputableGt_4 : ℝ) + 1)) := by
      have : 0 ≤ ((n : ℝ) + 1) * (((c₃ : ℝ) + computableAux_143 + 1) * ((hComputableGt_4 : ℝ) + 1)) -
          ((n : ℝ) * (computableAux_143 + hComputableGt_4 + 1) + (c₃ : ℝ) * ((hComputableGt_4 : ℝ) + 1)) := by
        ring_nf
        positivity
      linarith
    have i2A := mul_le_mul_of_nonneg_left hM0Aux (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    have i3A : (n : ℝ) + 1 ≤ 4 * n ^ 2 := by
      have : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hnR two_ne_zero
      linarith
    have i4A := mul_le_mul_of_nonneg_right i3A hMPos
    have mulLePow6 := mul_le_mul_of_nonneg_left (i1A.trans (i2A.trans i4A))
      (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1)
    linarith
end Arithmetic.Roth.Subspace
end
end

/- P.M13294 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open Matrix MeasureTheory Finset
/-- 由线性关系推出volume恒等式。 -/
private theorem volumeEqENNReal_4 {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ)
    (hG : G.det ≠ 0) (ρ : ι → ℝ) (hρ : ∀ p, 0 < ρ p) :
    volume (Matrix.toLin' G ⁻¹' Set.pi Set.univ fun p => Set.Ioo (-ρ p) (ρ p)) =
      ENNReal.ofReal (|G.det|⁻¹ * ∏ p, (2 * ρ p)) := by
  have hdetAux : LinearMap.det (Matrix.toLin' G) = G.det := LinearMap.det_toLin' G
  rw [Measure.addHaar_preimage_linearMap _ (by rwa [hdetAux]), Real.volume_pi_Ioo, hdetAux]
  have h2 : ∀ p, ρ p - -ρ p = 2 * ρ p := fun p => by ring
  simp only [h2]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun p _ => by linarith [hρ p]),
    ← ENNReal.ofReal_mul (by positivity), abs_inv]
/-- 用反证法证明乘积的上界。 -/
theorem prodLeDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] (G : Matrix ι ι ℝ)
    (hG : G.det ≠ 0) (ρ : ι → ℝ) (hρ : ∀ p, 0 < ρ p)
    (h : ∀ y ∈ L, (∀ p, |(G *ᵥ y) p| < ρ p) → y = 0) :
    ∏ p, ρ p ≤ |G.det| * ZLattice.covolume L := by
  classical
  by_contra hlt
  push Not at hlt
  set s : Set (ι → ℝ) := Matrix.toLin' G ⁻¹' Set.pi Set.univ fun p => Set.Ioo (-ρ p) (ρ p)
    with hs
  have hdpImpl : 0 < |G.det| := abs_pos.mpr hG
  let b := Module.Free.chooseBasis ℤ L
  have hF := ZLattice.isAddFundamentalDomain b volume
  have hF' : IsAddFundamentalDomain L.toAddSubgroup
      (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) volume := hF
  have hcov := ZLattice.covolume_eq_measure_fundamentalDomain L volume hF
  have hVolumeNeTop : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have hVolumeEq : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) =
      ENNReal.ofReal (ZLattice.covolume L) := by
    rw [hcov, measureReal_def, ENNReal.ofReal_toReal hVolumeNeTop]
  have : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  have hsymm : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    simp only [hs, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
      map_neg, Pi.neg_apply] at hx ⊢
    intro i
    have := hx i
    constructor <;> linarith [this.1, this.2]
  have hconv : Convex ℝ s :=
    (convex_pi (fun i _ => convex_Ioo (-ρ i) (ρ i))).linear_preimage (Matrix.toLin' G)
  have hZLatticeEq := ZLattice.covolume_pos L volume
  have hlt2 : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) *
      2 ^ Module.finrank ℝ (ι → ℝ) < volume s := by
    rw [hs, volumeEqENNReal_4 G hG ρ hρ, hVolumeEq, Module.finrank_fintype_fun_eq_card,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul hZLatticeEq.le,
      ENNReal.ofReal_lt_ofReal_iff (mul_pos (inv_pos.2 hdpImpl) (prod_pos fun p _ => by linarith [hρ p])),
      prod_mul_distrib, prod_const, card_univ]
    have h2 : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
    have h3 : ZLattice.covolume L < |G.det|⁻¹ * ∏ p, ρ p := by
      rw [lt_inv_mul_iff₀ hdpImpl]
      exact hlt
    calc ZLattice.covolume L * 2 ^ Fintype.card ι < (|G.det|⁻¹ * ∏ p, ρ p) * 2 ^ Fintype.card ι :=
          mul_lt_mul_of_pos_right h3 h2
      _ = |G.det|⁻¹ * (2 ^ Fintype.card ι * ∏ p, ρ p) := by ring
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hF' hsymm hconv hlt2
  apply hx0
  have prodMulDistribHprod : ∀ p, |(G *ᵥ (x : ι → ℝ)) p| < ρ p := by
    intro p
    simp only [hs, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
      Matrix.toLin'_apply] at hxs
    exact abs_lt.mpr (hxs p)
  exact Subtype.ext (h (x : ι → ℝ) x.2 prodMulDistribHprod)
end Arithmetic.Roth.Subspace
end
end

/- P.M88079 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module
/-- 由多项式不等式推出幂的上界。 -/
theorem sqrtLeExp_2 {d : ℕ} (hd : 1 ≤ d) {D : ℝ} (hD : 1 ≤ D) :
    (d : ℝ) * (Real.sqrt D * 2 ^ d + 2) ^ d ≤ Real.exp (kappa32 d * (1 + Real.log D)) := by
  have hs : Real.sqrt D ≤ D := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h2Aux_3 : (2 : ℝ) ≤ 2 ^ d := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
  have hpos : (0 : ℝ) ≤ 2 ^ d := by positivity
  have hH : Real.sqrt D * 2 ^ d + 2 ≤ 2 ^ (d + 1) * D := by
    have h1 : Real.sqrt D * 2 ^ d ≤ 2 ^ d * D := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hs hpos
    have h2 : (2 : ℝ) ≤ 2 ^ d * D := h2Aux_3.trans (le_mul_of_one_le_right hpos hD)
    rw [pow_succ]; linarith
  have hX2 : (2 : ℝ) ≤ 2 ^ (d + 1) * D := by
    have : (2 : ℝ) ≤ 2 ^ (d + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact this.trans (le_mul_of_one_le_right (by positivity) hD)
  have cardAux_132 : (d : ℝ) ≤ (2 ^ (d + 1) * D) ^ d := by
    have hd2Impl : (d : ℝ) ≤ 2 ^ d := by
      have := @Nat.lt_two_pow_self d
      exact_mod_cast this.le
    exact hd2Impl.trans (pow_le_pow_left₀ (by norm_num) hX2 d)
  have hstepA : (d : ℝ) * (Real.sqrt D * 2 ^ d + 2) ^ d ≤ (2 ^ (d + 1) * D) ^ (2 * d) := by
    rw [two_mul, pow_add]
    exact mul_le_mul cardAux_132 (pow_le_pow_left₀ (by positivity) hH d) (by positivity) (by positivity)
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hXe : 2 ^ (d + 1) * D ≤ (Real.exp 1 * D) ^ (d + 1) := by
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) he _) (le_self_pow₀ hD (by omega))
      (by linarith) (by positivity)
  calc (d : ℝ) * (Real.sqrt D * 2 ^ d + 2) ^ d ≤ (2 ^ (d + 1) * D) ^ (2 * d) := hstepA
    _ ≤ ((Real.exp 1 * D) ^ (d + 1)) ^ (2 * d) := pow_le_pow_left₀ (by positivity) hXe _
    _ = Real.exp (kappa32 d * (1 + Real.log D)) := by
      rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log (by linarith), ← pow_mul]
      congr 1
      unfold kappa32
      ring
variable {K : Type} [Field K] [NumberField K]
/-- 由多项式不等式推出所需的θ存在。 -/
theorem minpolyEqFinrank_3 :
    ∃ θ : 𝓞 K, (minpoly ℚ (θ : K)).natDegree = finrank ℚ K ∧
      ∀ w : InfinitePlace K, w (θ : K) ≤ Real.sqrt |(discr K : ℝ)| * 2 ^ finrank ℚ K + 2 := by
  classical
  set B : NNReal := NNReal.sqrt ‖discr K‖₊ * 2 ^ finrank ℚ K + 1 with hBdefA
  have hbasisInr : (B : ℝ) = Real.sqrt |(discr K : ℝ)| * 2 ^ finrank ℚ K + 1 := by
    simp [hBdefA, Int.norm_eq_abs]
  have hB1 : (1 : ℝ) ≤ B := by
    rw [hbasisInr]
    exact le_add_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
  have hB1' : (1 : NNReal) ≤ B := by exact_mod_cast hB1
  have hmkImpl : minkowskiBound K ↑1 < (B : ENNReal) := by
    have h1 : minkowskiBound K ↑1 ≤
        ((NNReal.sqrt ‖discr K‖₊ * 2 ^ finrank ℚ K : NNReal) : ENNReal) := by
      rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis, Units.val_one,
        FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul,
        mixedEmbedding.finrank, volume_fundamentalDomain_latticeBasis, ENNReal.coe_mul,
        ENNReal.coe_pow, ENNReal.coe_ofNat]
      gcongr ?_ * _
      exact mul_le_of_le_one_left zero_le
        (pow_le_one₀ zero_le (ENNReal.inv_le_one.mpr one_le_two))
    refine lt_of_le_of_lt h1 (ENNReal.coe_lt_coe.mpr ?_)
    rw [hBdefA]
    exact lt_add_one _
  have hfac : ∀ c : NNReal, 1 ≤ c → minkowskiBound K ↑1 < ((c * B : NNReal) : ENNReal) :=
    fun c hc => lt_of_lt_of_le hmkImpl (ENNReal.coe_le_coe.mpr (le_mul_of_one_le_left zero_le hc))
  have hH : (B : ℝ) + 1 = Real.sqrt |(discr K : ℝ)| * 2 ^ finrank ℚ K + 2 := by
    rw [hbasisInr]; ring
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rcases w₀.isReal_or_isComplex with hw₀ | hw₀
  · obtain ⟨θ, hθ, hEmbeddingEqNormEmbeddingLeHouse⟩ :=
      exists_primitive_element_lt_of_isReal K hw₀ (hfac _ (one_le_convexBodyLTFactor K))
    refine ⟨θ, (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (θ : K)).mp hθ, fun w => ?_⟩
    rw [← hH]
    have h := hEmbeddingEqNormEmbeddingLeHouse w
    rw [max_eq_left hB1'] at h
    linarith
  · obtain ⟨θ, hθ, hEmbeddingEqNormEmbeddingLeHouse⟩ :=
      exists_primitive_element_lt_of_isComplex K hw₀ (hfac _ (one_le_convexBodyLT'Factor K))
    refine ⟨θ, (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (θ : K)).mp hθ, fun w => ?_⟩
    rw [← hH]
    have h := hEmbeddingEqNormEmbeddingLeHouse w
    push_cast at h
    have hsq : Real.sqrt (1 + (B : ℝ) ^ 2) ≤ B + 1 :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    linarith
/-- 由线性关系推出和式的上界。 -/
theorem normAtPlaceBound {ι : Type*} (w : InfinitePlace K) (s : Finset ι) (e : ι → ℝ)
    (v : ι → mixedSpace K) :
    normAtPlace w (∑ i ∈ s, e i • v i) ≤ ∑ i ∈ s, |e i| * normAtPlace w (v i) := by
  classical
  refine Finset.induction_on s (by simp) (fun j s hj ih => ?_)
  rw [Finset.sum_insert hj, Finset.sum_insert hj]
  exact (normAtPlace_add_le _ _ _).trans (by rw [normAtPlace_smul]; linarith)
/-- 用归纳法证明Submodule.span恒等式。 -/
theorem submodEqTop_17 {ι : Type*} (b : ι → K)
    (hb : Submodule.span ℚ (Set.range b) = ⊤) :
    Submodule.span ℝ (Set.range fun i => mixedEmbedding K (b i)) = ⊤ := by
  have hmem : ∀ x : K, mixedEmbedding K x ∈
      Submodule.span ℝ (Set.range fun i => mixedEmbedding K (b i)) := by
    intro x
    have hx : x ∈ Submodule.span ℚ (Set.range b) := by rw [hb]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul q y _ hy =>
      have hq : mixedEmbedding K (q • y) = (q : ℝ) • mixedEmbedding K y := by
        refine Prod.ext (funext fun w => ?_) (funext fun w => ?_) <;>
          simp [Rat.smul_def, map_mul, map_ratCast, Complex.real_smul, smul_eq_mul]
      rw [hq]
      exact Submodule.smul_mem _ _ hy
  rw [eq_top_iff, ← (latticeBasis K).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [latticeBasis_apply]
  exact hmem _
/-- 用外延性验证kappa32。 -/
theorem minpolyNatDegree : NumFieldFinrankCond_210 kappa32 := by
  intro d K _ _ hd ξ hξ
  subst hd
  classical
  obtain ⟨θ, hdegAux, hθ⟩ := minpolyEqFinrank_3 (K := K)
  set m := (minpoly ℚ (θ : K)).natDegree with hm
  have hspanQ : Submodule.span ℚ (Set.range fun i : Fin m => (θ : K) ^ (i : ℕ)) = ⊤ :=
    (linearIndependent_pow (K := ℚ) (S := K) (θ : K)).span_eq_top_of_card_eq_finrank'
      (by simpa using hdegAux)
  set v : Fin m → mixedSpace K := fun i => mixedEmbedding K ((θ : K) ^ (i : ℕ)) with hvdef
  have htop : Submodule.span ℝ (Set.range v) = ⊤ := submodEqTop_17 _ hspanQ
  let finIdx : mixedSpace K := (fun w => (ξ w.1).re, fun w => ξ w.1)
  have hAevalIffEval : finIdx ∈ Submodule.span ℝ (Set.range v) := by rw [htop]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hAevalIffEval
  set a : K := ∑ i, round (c i) • (θ : K) ^ (i : ℕ) with hAEqAdd_2
  have ha : IsIntegral ℤ a := by
    have hO : a = ((∑ i, round (c i) • θ ^ (i : ℕ) : 𝓞 K) : K) := by
      rw [hAEqAdd_2]; push_cast; rfl
    rw [hO]
    exact RingOfIntegers.isIntegral_coe _
  refine ⟨a, ha, fun w => ?_⟩
  have hφa : mixedEmbedding K a = ∑ i, ((round (c i) : ℤ) : ℝ) • v i := by
    rw [hAEqAdd_2, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, Int.cast_smul_eq_zsmul]
  have hErrBd : finIdx - mixedEmbedding K a = ∑ i, (c i - round (c i)) • v i := by
    rw [← hc, hφa, ← Finset.sum_sub_distrib]
    simp_rw [sub_smul]
  have hnorm : ‖ξ w - w.embedding a‖ = normAtPlace w (finIdx - mixedEmbedding K a) := by
    rcases w.isReal_or_isComplex with hw | hw
    · rw [normAtPlace_apply_of_isReal hw]
      have hreImpl : ξ w = ((ξ w).re : ℂ) := Complex.ext rfl (by simp [hξ w hw])
      rw [hreImpl, ← embedding_of_isReal_apply hw, ← Complex.ofReal_sub, Complex.norm_real]
      simp [finIdx]
    · rw [normAtPlace_apply_of_isComplex hw]
      simp [finIdx]
  have hvAux : ∀ i : Fin m, normAtPlace w (v i) = w (θ : K) ^ (i : ℕ) := fun i => by
    show normAtPlace w (mixedEmbedding K ((θ : K) ^ (i : ℕ))) = _
    rw [map_pow, map_pow, normAtPlace_apply]
  have hw0 : 0 ≤ w (θ : K) := by simpa using normAtPlace_nonneg w (mixedEmbedding K (θ : K))
  have hD : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  set H : ℝ := Real.sqrt |(discr K : ℝ)| * 2 ^ finrank ℚ K + 2 with hP3
  have exp149 : 1 ≤ H := by
    rw [hP3]
    have := mul_nonneg (Real.sqrt_nonneg |(discr K : ℝ)|) (pow_nonneg zero_le_two (finrank ℚ K))
    linarith
  rw [hnorm, hErrBd]
  calc normAtPlace w (∑ i, (c i - round (c i)) • v i)
      ≤ ∑ i, |c i - round (c i)| * normAtPlace w (v i) := normAtPlaceBound w _ _ _
    _ ≤ ∑ _i : Fin m, 1 * H ^ finrank ℚ K := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul ((abs_sub_round _).trans (by norm_num)) ?_
        (normAtPlace_nonneg _ _) zero_le_one
      rw [hvAux i]
      have hi : (i : ℕ) ≤ finrank ℚ K := by have := i.2; omega
      exact (pow_le_pow_left₀ hw0 (hθ w) _).trans (pow_le_pow_right₀ exp149 hi)
    _ = (finrank ℚ K : ℝ) * H ^ finrank ℚ K := by simp [hdegAux]
    _ ≤ Real.exp (kappa32 (finrank ℚ K) * (1 + Real.log |(discr K : ℝ)|)) :=
      sqrtLeExp_2 Module.finrank_pos hD
end Arithmetic.Roth.Subspace
end
end

/- P.M15129 -/
/- 从整基出发控制共轭元和判别式，用阶乘及域次数给出显式上界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Module Polynomial
open scoped IntermediateField
section Discr
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- 由多项式不等式推出判别式的上界。 -/
theorem discrBound_4 (b : Basis ι ℚ K) (hb : ∀ i, IsIntegral ℤ (b i)) :
    |(discr K : ℚ)| ≤ |Algebra.discr ℚ b| := by
  classical
  let b₁ := (integralBasis K).reindex ((integralBasis K).indexEquiv b)
  have hint : ∀ i j, IsIntegral ℤ (b₁.toMatrix b i j) := by
    intro i j
    obtain ⟨y, hy⟩ : ∃ y : 𝓞 K, algebraMap (𝓞 K) K y = b j := ⟨⟨b j, hb j⟩, rfl⟩
    rw [Basis.toMatrix_apply, ← hy, Basis.repr_reindex_apply, integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.det fun i j => hint i j)
  have heq : Algebra.discr ℚ b = (b₁.toMatrix b).det ^ 2 * (discr K : ℚ) := by
    conv_lhs => rw [← b₁.toMatrix_map_vecMul b]
    rw [Algebra.discr_of_matrix_vecMul, coe_discr, Basis.coe_reindex, Algebra.discr_reindex]
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply Algebra.discr_not_zero_of_basis ℚ b
    rw [heq, ← hr, map_zero]
    ring
  rw [heq, ← hr, abs_mul, abs_pow]
  have h1 : (1 : ℚ) ≤ |algebraMap ℤ ℚ r| ^ 2 := by
    rw [eq_intCast, ← Int.cast_abs]
    exact one_le_pow₀ (by exact_mod_cast Int.one_le_abs hr0)
  nlinarith [abs_nonneg (discr K : ℚ)]
/-- 借助单调性证明判别式的上界。 -/
theorem discrCard (b : Basis ι ℚ K) {X : ℝ}
    (hX : ∀ (φ : K →ₐ[ℚ] ℂ) (i : ι), ‖φ (b i)‖ ≤ X) :
    |(Algebra.discr ℚ b : ℝ)| ≤ ((Fintype.card ι).factorial * X ^ Fintype.card ι) ^ 2 := by
  classical
  have hcard : Fintype.card ι = Fintype.card (K →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card, finrank_eq_card_basis b]
  let e : ι ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
  let abv : AbsoluteValue ℂ ℝ := IsAbsoluteValue.toAbsoluteValue (fun z : ℂ => ‖z‖)
  have hdetAux : ‖(Algebra.embeddingsMatrixReindex ℚ ℂ b e).det‖ ≤
      (Fintype.card ι).factorial • X ^ Fintype.card ι :=
    Matrix.det_le (abv := abv) fun i j => hX _ _
  have h2 : |(Algebra.discr ℚ b : ℝ)| = ‖(Algebra.embeddingsMatrixReindex ℚ ℂ b e).det‖ ^ 2 := by
    rw [← norm_pow, ← h, eq_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real,
      Real.norm_eq_abs]
  rw [h2]
  rw [nsmul_eq_mul] at hdetAux
  gcongr
end Discr
/-- 以乘积定义arithmeticRoth_83。 -/
def arithmeticRoth_83 (R : Finset ℂ) (n : ℕ) : Set ℂ :=
  {x | ∃ e : ℂ → ℕ, (∀ r ∈ R, e r < n) ∧ ∏ r ∈ R, r ^ e r = x}
/-- 改写后证明属于Submodule.span。 -/
theorem natDegreeMemSubmod {p : ℚ[X]} (hp : p.Monic) {r : ℂ} (hr : aeval r p = 0) :
    r ^ p.natDegree ∈ Submodule.span ℚ (Set.range fun i : Fin p.natDegree => r ^ (i : ℕ)) := by
  rw [aeval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_smul,
    (add_eq_zero_iff_eq_neg')] at hr
  rw [hr]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, Finset.mem_range.1 hi⟩, rfl⟩))
/-- 用归纳法证明属于Submodule.span。 -/
theorem mulMemSubmod_27 {p : ℚ[X]} (hp : p.Monic) {R : Finset ℂ}
    (hR : ∀ r ∈ R, aeval r p = 0) {r : ℂ} (hr : r ∈ R) {v : ℂ}
    (hvAux : v ∈ Submodule.span ℚ (arithmeticRoth_83 R p.natDegree)) :
    r * v ∈ Submodule.span ℚ (arithmeticRoth_83 R p.natDegree) := by
  classical
  induction hvAux using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, he, rfl⟩ := hx
    have key : ∀ k < p.natDegree,
        r ^ k * ∏ s ∈ R.erase r, s ^ e s ∈ arithmeticRoth_83 R p.natDegree := by
      intro k hk
      refine ⟨Function.update e r k, fun s hs => ?_, ?_⟩
      · by_cases h : s = r
        · subst h
          simpa using hk
        · rw [Function.update_of_ne h]
          exact he s hs
      · rw [← Finset.mul_prod_erase R _ hr, Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun s hs => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    rw [← Finset.mul_prod_erase R _ hr, ← mul_assoc, ← pow_succ']
    rcases (Nat.succ_le_of_lt (he r hr)).lt_or_eq with h | h
    · exact Submodule.subset_span (key _ h)
    · rw [Nat.succ_eq_add_one] at h
      rw [h]
      have hmem := Submodule.mem_map_of_mem
        (f := LinearMap.mulRight ℚ (∏ s ∈ R.erase r, s ^ e s)) (natDegreeMemSubmod hp (hR r hr))
      rw [← Submodule.span_image] at hmem
      refine Submodule.span_mono ?_ hmem
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact key i i.2
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact add_mem hx hy
  | smul q x _ hx =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ q hx
/-- 用归纳法证明属于Submodule.span。 -/
theorem xMemSubmod_8 {p : ℚ[X]} (hp : p.Monic) {R : Finset ℂ}
    (hR : ∀ r ∈ R, aeval r p = 0) {x : ℂ} (hx : x ∈ Algebra.adjoin ℚ (R : Set ℂ)) :
    x ∈ Submodule.span ℚ (arithmeticRoth_83 R p.natDegree) := by
  have h1 : (1 : ℂ) ∈ Submodule.span ℚ (arithmeticRoth_83 R p.natDegree) := by
    refine Submodule.subset_span ⟨fun _ => 0, fun r hr => ?_, by simp⟩
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have := hR r hr
    rw [hp.natDegree_eq_zero.1 h0, map_one] at this
    exact one_ne_zero this
  suffices H : ∀ v ∈ Submodule.span ℚ (arithmeticRoth_83 R p.natDegree),
      x * v ∈ Submodule.span ℚ (arithmeticRoth_83 R p.natDegree) by
    simpa using H 1 h1
  induction hx using Algebra.adjoin_induction with
  | mem r hr => exact fun v hvAux => mulMemSubmod_27 hp hR hr hvAux
  | algebraMap q =>
    intro v hvAux
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ q hvAux
  | add x y _ _ hx hy =>
    intro v hvAux
    rw [add_mul]
    exact add_mem (hx v hvAux) (hy v hvAux)
  | mul x y _ _ hx hy =>
    intro v hvAux
    rw [mul_assoc]
    exact hx _ (hy v hvAux)
set_option maxHeartbeats 1500000 in
/-- 用外延性验证factorialAux_55。 -/
theorem factorialAux_110 : NumFieldFinrankCond_128 factorialAux_55 := by
  intro d F _ _ hd σ
  classical
  obtain ⟨a, hSubmodEq_13, hH⟩ := minpolyEqFinrank_3 (K := F)
  set H : ℝ := Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2 with hP3
  set p : ℚ[X] := minpoly ℚ (a : F) with hSpanEq
  have hpmAux : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have hpd : p.natDegree = d := hSubmodEq_13.trans hd
  have hp0 : p ≠ 0 := hpmAux.ne_zero
  have hsep : p.Separable := Algebra.IsSeparable.isSeparable ℚ (a : F)
  have hsplit : (p.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  set R : Finset ℂ := (p.aroots ℂ).toFinset with hSmEqMaxSm
  have hRootSetEqRootSetDef : p.rootSet ℂ = (R : Set ℂ) := by rw [rootSet_def]
  have hFinrankEqMemRange : ∀ z : ℂ, z ∈ R ↔ aeval z p = 0 := by
    intro z
    rw [← Finset.mem_coe, ← hRootSetEqRootSetDef, mem_rootSet]
    exact ⟨fun h => h.2, fun h => ⟨hp0, h⟩⟩
  have hAevalEq_82 : ∀ r ∈ R, aeval r p = 0 := fun r hr => (hFinrankEqMemRange r).1 hr
  have hconj : ∀ r ∈ R, ∃ φ : F →+* ℂ, φ a = r := by
    intro r hr
    have h : r ∈ p.rootSet ℂ := by rw [hRootSetEqRootSetDef]; exact hr
    rw [hSpanEq, ← NumberField.Embeddings.range_eval_eq_rootSet_minpoly] at h
    exact h
  have exp149 : (1 : ℝ) ≤ H := by
    have h0 : 0 ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F := by positivity
    linarith
  have fac189 : ∀ r ∈ R, ‖r‖ ≤ H := by
    intro r hr
    obtain ⟨φ, rfl⟩ := hconj r hr
    have h := hH (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at h
  have hIsIntegralEqAdjoinLeIntegral : ∀ r ∈ R, IsIntegral ℤ r := by
    intro r hr
    obtain ⟨φ, rfl⟩ := hconj r hr
    exact a.isIntegral_coe.map φ.toIntAlgHom
  have hCardEqBy_50 : R.card ≤ d := by
    rw [← hpd]
    exact (Multiset.toFinset_card_le _).trans
      ((card_roots' (p.map (algebraMap ℚ ℂ))).trans natDegree_map_le)
  let M : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (p.rootSet ℂ)
  have modMonomAux : IsSplittingField ℚ M p := IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : FiniteDimensional ℚ M := IsSplittingField.finiteDimensional M p
  have : NumberField M := NumberField.mk
  have : IsGalois ℚ M := IsGalois.of_separable_splitting_field hsep
  have primeCond_23 : ∀ r ∈ R, r ∈ M := fun r hr =>
    IntermediateField.subset_adjoin ℚ _ (by rw [hRootSetEqRootSetDef]; exact hr)
  have hσ : ∀ x : F, σ x ∈ M := by
    intro x
    have hx : x ∈ ℚ⟮(a : F)⟯ := by
      rw [(Field.primitive_element_iff_minpoly_natDegree_eq (F := ℚ) (a : F)).2 hSubmodEq_13]
      exact IntermediateField.mem_top
    have h2 : σ.toRatAlgHom x ∈ (ℚ⟮(a : F)⟯).map σ.toRatAlgHom :=
      (IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
    refine (IntermediateField.adjoin_simple_le_iff.2 ?_) h2
    apply IntermediateField.subset_adjoin
    rw [mem_rootSet]
    exact ⟨hp0, by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  have hdegAux : finrank ℚ M ≤ d.factorial := by
    have : Fact ((p.map (algebraMap ℚ ℂ)).Splits) := ⟨hsplit⟩
    rw [(IsSplittingField.algEquiv M p).toLinearEquiv.finrank_eq,
      ← Polynomial.Gal.card_of_separable hsep]
    calc Nat.card p.Gal ≤ Nat.card (Equiv.Perm (p.rootSet ℂ)) :=
          Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective p ℂ)
      _ = (Nat.card (p.rootSet ℂ)).factorial := Nat.card_perm
      _ ≤ d.factorial := Nat.factorial_le (by
          rw [hRootSetEqRootSetDef, Nat.card_coe_set_eq, Set.ncard_coe_finset]
          exact hCardEqBy_50)
  let ι : F →+* M := σ.codRestrict M hσ
  let τ : M →+* ℂ := (IntermediateField.val M).toRingHom
  refine ⟨M, inferInstance, inferInstance, inferInstance, ι, τ, ?_, hdegAux, ?_⟩
  · ext x
    rfl
  set S : Set M := {y | (y : ℂ) ∈ arithmeticRoth_83 R d} with hSdef
  have hProdEq_2 : ∀ x ∈ arithmeticRoth_83 R d, x ∈ M := by
    rintro _ ⟨e, -, rfl⟩
    exact prod_mem fun r hr => pow_mem (primeCond_23 r hr) _
  have hSubmodEqBy_26 : ∀ x : M, (x : ℂ) ∈ Submodule.span ℚ (arithmeticRoth_83 R d) := by
    intro x
    have hx : (x : ℂ) ∈ (IntermediateField.adjoin ℚ (p.rootSet ℂ)).toSubalgebra := x.2
    rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun r hr => ⟨p, hp0, (mem_rootSet.1 hr).2⟩), hRootSetEqRootSetDef] at hx
    have h := xMemSubmod_8 hpmAux hAevalEq_82 hx
    rwa [hpd] at h
  have himage : ((IntermediateField.val M).toLinearMap) '' S = arithmeticRoth_83 R d := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hy
      exact ⟨⟨y, hProdEq_2 y hy⟩, hy, rfl⟩
  have htop : Submodule.span ℚ S = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx := hSubmodEqBy_26 x
    rw [← himage, Submodule.span_image] at hx
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 hx
    rwa [show y = x from Subtype.ext hyx] at hy
  obtain ⟨T, hTS, hIdealEqTop_3, hLinearIndependentEq_3⟩ := exists_linearIndependent ℚ S
  have hTtop : ⊤ ≤ Submodule.span ℚ (Set.range ((↑) : T → M)) := by
    rw [Subtype.range_coe, hIdealEqTop_3, htop]
  let b := Basis.mk hLinearIndependentEq_3 hTtop
  have : Finite T := Module.Finite.finite_basis b
  let _ : Fintype T := Fintype.ofFinite T
  have hbSAux : ∀ i, ((b i : M) : ℂ) ∈ arithmeticRoth_83 R d := by
    intro i
    rw [Basis.mk_apply]
    exact hTS i.2
  have hdecompImpl : ∀ t : M, (t : ℂ) ∈ arithmeticRoth_83 R d → ∃ e : ℂ → ℕ, (∀ r ∈ R, e r < d) ∧
      t = ∏ r ∈ R.attach, (⟨r.1, primeCond_23 r.1 r.2⟩ : M) ^ e r.1 := by
    rintro t ⟨e, he, het⟩
    refine ⟨e, he, Subtype.val_injective ?_⟩
    change (t : ℂ) = (IntermediateField.val M) _
    rw [map_prod, ← het, ← Finset.prod_attach R]
    simp only [map_pow]
    rfl
  have hIsIntegralEq_30 : ∀ r (hr : r ∈ R), IsIntegral ℤ (⟨r, primeCond_23 r hr⟩ : M) := fun r hr =>
    (isIntegral_algHom_iff (x := (⟨r, primeCond_23 r hr⟩ : M)) ((IntermediateField.val M).restrictScalars ℤ)
      Subtype.val_injective).1 (hIsIntegralEqAdjoinLeIntegral r hr)
  have hByEq_238 : ∀ (φ : M →ₐ[ℚ] ℂ) (r : ℂ) (hr : r ∈ R), φ ⟨r, primeCond_23 r hr⟩ ∈ R := by
    intro φ r hr
    have h0 : aeval (⟨r, primeCond_23 r hr⟩ : M) p = 0 := by
      apply Subtype.val_injective
      change (IntermediateField.val M) (aeval _ p) = 0
      rw [← Polynomial.aeval_algHom_apply]
      exact hAevalEq_82 r hr
    rw [hFinrankEqMemRange, Polynomial.aeval_algHom_apply, h0, map_zero]
  have hIntegralClosureMvPoly : ∀ i, IsIntegral ℤ (b i) := by
    intro i
    obtain ⟨e, -, he⟩ := hdecompImpl _ (hbSAux i)
    rw [he]
    exact IsIntegral.prod _ fun r _ => (hIsIntegralEq_30 r.1 r.2).pow _
  have hPowEqLtTwoPowSelf : ∀ (φ : M →ₐ[ℚ] ℂ) (i : T), ‖φ (b i)‖ ≤ H ^ (d * d) := by
    intro φ i
    obtain ⟨e, he, hbe⟩ := hdecompImpl _ (hbSAux i)
    rw [hbe, map_prod, norm_prod]
    calc ∏ r ∈ R.attach, ‖φ ((⟨r.1, primeCond_23 r.1 r.2⟩ : M) ^ e r.1)‖ ≤ ∏ _r ∈ R.attach, H ^ d := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun r _ => ?_
          rw [map_pow, norm_pow]
          exact (pow_le_pow_left₀ (norm_nonneg _) (fac189 _ (hByEq_238 φ r.1 r.2)) _).trans
            (pow_le_pow_right₀ exp149 (he r.1 r.2).le)
      _ = H ^ (d * R.card) := by rw [Finset.prod_const, Finset.card_attach, ← pow_mul]
      _ ≤ H ^ (d * d) := pow_le_pow_right₀ exp149 (Nat.mul_le_mul_left d hCardEqBy_50)
  have hN : Fintype.card T ≤ d.factorial := by
    rw [← finrank_eq_card_basis b]
    exact hdegAux
  have hD : |(discr M : ℝ)| ≤
      ((Fintype.card T).factorial * (H ^ (d * d)) ^ Fintype.card T) ^ 2 := by
    have h1 : |(discr M : ℝ)| ≤ |(Algebra.discr ℚ b : ℝ)| := by
      have h := (Rat.cast_le (K := ℝ)).2 (discrBound_4 b hIntegralClosureMvPoly)
      simpa [Rat.cast_abs] using h
    exact h1.trans (discrCard b hPowEqLtTwoPowSelf)
  set N := Fintype.card T with hXEq_2
  set L := Real.log |(discr F : ℝ)| with hLdef
  have hDiscrEqBy : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hL : 0 ≤ L := Real.log_nonneg hDiscrEqBy
  have hDiscrEqBy_2 : 0 < |(discr M : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast discr_ne_zero M
  have log157 : Real.log H ≤ (d + 2) * (1 + L) := by
    have hs : 1 ≤ Real.sqrt |(discr F : ℝ)| := Real.one_le_sqrt.2 hDiscrEqBy
    have realAux_55 : H ≤ 2 ^ (d + 2) * Real.sqrt |(discr F : ℝ)| := by
      rw [hP3, hd, pow_add]
      have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ one_le_two
      nlinarith
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    calc Real.log H ≤ Real.log (2 ^ (d + 2) * Real.sqrt |(discr F : ℝ)|) :=
          Real.log_le_log (by linarith) realAux_55
      _ = (d + 2) * Real.log 2 + L / 2 := by
          rw [Real.log_mul (by positivity) (zero_lt_one.trans_le hs).ne', Real.log_pow,
            Real.log_sqrt (abs_nonneg _)]
          push_cast
          ring
      _ ≤ (d + 2) * (1 + L) := by nlinarith
  have hLogEqBy_147 : Real.log (N.factorial : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 : Real.log (N.factorial : ℝ) ≤ Real.log ((N : ℝ) ^ N) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow N)
    rw [Real.log_pow] at h1
    have h2 := Real.log_le_self (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hH0 : H ≠ 0 := (zero_lt_one.trans_le exp149).ne'
  have diffExp : Real.log |(discr M : ℝ)| ≤
      2 * Real.log (N.factorial : ℝ) + 2 * ((N : ℝ) * (d * d)) * Real.log H := by
    calc Real.log |(discr M : ℝ)| ≤ Real.log (((N.factorial : ℝ) * (H ^ (d * d)) ^ N) ^ 2) :=
          Real.log_le_log hDiscrEqBy_2 hD
      _ = _ := by
          rw [Real.log_pow, Real.log_mul (by positivity) (pow_ne_zero _ (pow_ne_zero _ hH0)),
            Real.log_pow, Real.log_pow]
          push_cast
          ring
  have hLogBound : (N : ℝ) ≤ d.factorial := by exact_mod_cast hN
  have hA : (N : ℝ) ^ 2 ≤ (d.factorial : ℝ) ^ 2 * (1 + L) := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hLogBound 2
    nlinarith [sq_nonneg (d.factorial : ℝ)]
  have hB : 2 * ((N : ℝ) * (d * d)) * Real.log H ≤
      2 * ((N : ℝ) * (d * d)) * ((d + 2) * (1 + L)) :=
    mul_le_mul_of_nonneg_left log157 (by positivity)
  have hC : (N : ℝ) * (d * d) * ((d + 2) * (1 + L)) ≤
      (d.factorial : ℝ) * (d * d) * ((d + 2) * (1 + L)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLogBound (by positivity))
      (mul_nonneg (by positivity) (by linarith))
  have hgoal : (factorialAux_55 d : ℝ) * (1 + L) =
      2 * (d.factorial : ℝ) ^ 2 * (1 + L) + 2 * ((d.factorial : ℝ) * (d * d) * ((d + 2) * (1 + L))) := by
    simp only [factorialAux_55]
    push_cast
    ring
  rw [hgoal]
  nlinarith
end Arithmetic.Roth.Subspace
end
end
