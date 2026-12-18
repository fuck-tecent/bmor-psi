import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants
import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants2
import Conjectures.Goldbach.AlreadRationalInjection.FormHeights2
import Conjectures.Goldbach.AlreadRationalInjection.FormHeights3
import Conjectures.Goldbach.AlreadRationalInjection.FormHeights4
import Conjectures.Goldbach.AlreadRationalInjection.AbcStatementSettings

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
逐层估计辅助常数，累积各步骤的幂塔开销。对齐次线性式的高度求界，并控制例外子空间。
-/

/- P.M43046 -/
/- 以互补的行指标记录余子式，并利用交替多线性映射比较互补子空间的高度。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix Function
namespace MapUpdateAddMapUpdateSmulTheory
variable {K : Type} [Field K] {n k m : ℕ}
/-- 由finSumFinEquiv.trans构造该量。 -/
def finSumFinEquivFinCongr_3 (h : k + m = n) : Fin k ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr h)
/-- 逐点定义elimAux_95。 -/
def elimAux_95 {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) : Fin n → X :=
  fun i => Sum.elim f g ((finSumFinEquivFinCongr_3 h).symm i)
/-- 化简后证明elimAux_95恒等式。 -/
theorem elimEq_49 {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) (a : Fin k) :
    elimAux_95 h f g (finSumFinEquivFinCongr_3 h (Sum.inl a)) = f a := by
  simp [elimAux_95]
/-- 化简后证明elimAux_95恒等式。 -/
theorem elimEq_59 {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) (a : Fin m) :
    elimAux_95 h f g (finSumFinEquivFinCongr_3 h (Sum.inr a)) = g a := by
  simp [elimAux_95]
/-- 分情形证明elimAux_95恒等式。 -/
theorem elimEqUpdate_2 {X : Type} [DecidableEq (Fin m)] (h : k + m = n) (f : Fin k → X)
    (g : Fin m → X) (j : Fin m) (x : X) :
    elimAux_95 h f (update g j x) = update (elimAux_95 h f g) (finSumFinEquivFinCongr_3 h (Sum.inr j)) x := by
  funext i
  obtain ⟨t, rfl⟩ := (finSumFinEquivFinCongr_3 h).surjective i
  rcases t with a | a
  · rw [elimEq_49, update_of_ne (by simp), elimEq_49]
  · rw [elimEq_59]
    by_cases ha : a = j
    · subst ha
      simp
    · rw [update_of_ne ha, update_of_ne (by simpa using ha), elimEq_59]
/-- 改写后证明Injective。 -/
theorem injectiveElim_2 {X : Type} (h : k + m = n) {f : Fin k → X} {g : Fin m → X}
    (hf : Injective f) (hg : Injective g) (hfg : ∀ a b, f a ≠ g b) : Injective (elimAux_95 h f g) := by
  intro i j hij
  obtain ⟨x, rfl⟩ := (finSumFinEquivFinCongr_3 h).surjective i
  obtain ⟨y, rfl⟩ := (finSumFinEquivFinCongr_3 h).surjective j
  congr 1
  rcases x with a | a <;> rcases y with b | b <;>
    simp only [elimEq_49, elimEq_59] at hij
  · rw [hf hij]
  · exact absurd hij (hfg a b)
  · exact absurd hij.symm (hfg b a)
  · rw [hg hij]
/-- 改写后证明Injective。 -/
theorem notInjectiveElim {X : Type} (h : k + m = n) {f : Fin k → X} {g : Fin m → X}
    (a : Fin k) (b : Fin m) (hab : f a = g b) : ¬ Injective (elimAux_95 h f g) := fun hinj =>
  Sum.inl_ne_inr ((finSumFinEquivFinCongr_3 h).injective (hinj (by rw [elimEq_49, elimEq_59, hab])))
/-- 用反证法证明Matrix.of为零。 -/
theorem matrixEqZero_90 (u : Fin n → Fin n → K) {γ : Fin n → Fin n} (hγ : ¬ Injective γ) :
    (Matrix.of (u ∘ γ)).det = 0 := by
  obtain ⟨i, j, hij, hNeA⟩ : ∃ i j, γ i = γ j ∧ i ≠ j := by
    by_contra hc
    push Not at hc
    exact hγ hc
  exact det_zero_of_row_eq hNeA (by funext l; simp [hij])
/-- 改写后证明Matrix.of非零。 -/
theorem matrixNeZero_37 {u : Fin n → Fin n → K} (hu : LinearIndependent K u) {γ : Fin n → Fin n}
    (hγ : Injective γ) : (Matrix.of (u ∘ γ)).det ≠ 0 := by
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective γ (Finite.injective_iff_bijective.mp hγ)
  have hM : Matrix.of (u ∘ γ) = (Matrix.of u).submatrix σ id := rfl
  have hunit : IsUnit (Matrix.of u) := Matrix.linearIndependent_row_iff_isUnit.mp hu
  rw [hM, det_permute]
  refine mul_ne_zero ?_ ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
/-- 由Matrix.of构造matrixElim_10。 -/
def matrixElim_10 (h : k + m = n) (w : Fin k → Fin n → K) (v : Fin m → Fin n → K) : K :=
  (Matrix.of (elimAux_95 h w v)).det
/-- 改写后证明matrixElim_10恒等式。 -/
theorem matrixElimEqUpdateRow [DecidableEq (Fin m)] (h : k + m = n) (w : Fin k → Fin n → K)
    (v : Fin m → Fin n → K) (j : Fin m) (x : Fin n → K) :
    matrixElim_10 h w (update v j x) =
      (updateRow (Matrix.of (elimAux_95 h w v)) (finSumFinEquivFinCongr_3 h (Sum.inr j)) x).det := by
  rw [matrixElim_10, elimEqUpdate_2]
  rfl
/-- 固定前 k 行时，行列式是其余 m 行的交替多线性形式。 -/
def toFunMatrixElim_2 (h : k + m = n) (w : Fin k → Fin n → K) : (Fin n → K) [⋀^Fin m]→ₗ[K] K where
  toFun v := matrixElim_10 h w v
  map_update_add' v j x y := by
    rw [matrixElimEqUpdateRow, matrixElimEqUpdateRow, matrixElimEqUpdateRow, det_updateRow_add]
  map_update_smul' v j c x := by
    rw [matrixElimEqUpdateRow, matrixElimEqUpdateRow, det_updateRow_smul, smul_eq_mul, RingHom.id_apply]
  map_eq_zero_of_eq' v i j hvAux hij := by
    refine det_zero_of_row_eq (i := finSumFinEquivFinCongr_3 h (Sum.inr i)) (j := finSumFinEquivFinCongr_3 h (Sum.inr j))
      (by simpa using hij) ?_
    show elimAux_95 h w v _ = elimAux_95 h w v _
    rw [elimEq_59, elimEq_59, hvAux]
/-- 用外延性验证matrixElim_10恒等式。 -/
theorem matrixElimEqMatrix (h : k + m = n) (u : Fin n → Fin n → K) (α : Fin k → Fin n)
    (β : Fin m → Fin n) :
    matrixElim_10 h (fun a => u (α a)) (fun b => u (β b)) = (Matrix.of (u ∘ elimAux_95 h α β)).det := by
  unfold matrixElim_10
  congr 1
  ext i j
  obtain ⟨t, rfl⟩ := (finSumFinEquivFinCongr_3 h).surjective i
  rcases t with a | a <;> simp [Matrix.of_apply, elimEq_49, elimEq_59]
/-- 改写后证明matrixElim_10为零。 -/
theorem matrixElimEqZero (h : k + m = n) (u : Fin n → Fin n → K) {α : Fin k → Fin n}
    {β : Fin m → Fin n} (a : Fin k) (b : Fin m) (hab : α a = β b) :
    matrixElim_10 h (fun a => u (α a)) (fun b => u (β b)) = 0 := by
  rw [matrixElimEqMatrix]
  exact matrixEqZero_90 u (notInjectiveElim h a b hab)
/-- 改写后证明matrixElim_10非零。 -/
theorem matrixElimNeZero (h : k + m = n) {u : Fin n → Fin n → K} (hu : LinearIndependent K u)
    {α : Fin k → Fin n} {β : Fin m → Fin n} (hα : Injective α) (hβ : Injective β)
    (hαβ : ∀ a b, α a ≠ β b) : matrixElim_10 h (fun a => u (α a)) (fun b => u (β b)) ≠ 0 := by
  rw [matrixElimEqMatrix]
  exact matrixNeZero_37 hu (injectiveElim_2 h hα hβ hαβ)
/-- 由cardFin推出Injective。 -/
theorem injectiveAux_58 {s : ℕ} (I : Fin (n.choose s)) : Injective (cardFin n s I) := by
  unfold cardFin
  exact (Finset.orderEmbOfFin _ _).injective
/-- 由cardFin推出Set.range恒等式。 -/
theorem rangeEqCard_2 {s : ℕ} (I : Fin (n.choose s)) :
    Set.range (cardFin n s I) = ↑((cardAux_11 n s).symm I).1 := by
  unfold cardFin
  exact Finset.range_orderEmbOfFin _ _
/-- 用外延性验证两项恒等式。 -/
theorem iEqJ_13 {s : ℕ} {I J : Fin (n.choose s)}
    (hIJ : ∀ c, cardFin n s I c ∈ Set.range (cardFin n s J)) : I = J := by
  have hsub : ((cardAux_11 n s).symm I).1 ⊆ ((cardAux_11 n s).symm J).1 := by
    intro x hx
    have hx' : x ∈ Set.range (cardFin n s I) := by
      rw [rangeEqCard_2]
      exact Finset.mem_coe.mpr hx
    obtain ⟨c, rfl⟩ := hx'
    have hc := hIJ c
    rw [rangeEqCard_2] at hc
    exact Finset.mem_coe.mp hc
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [((cardAux_11 n s).symm I).2, ((cardAux_11 n s).symm J).2])
  exact (cardAux_11 n s).symm.injective (Subtype.ext heq)
/-- 改写后证明所需的I存在。 -/
theorem existsEquivPerm_7 {b : Fin m → Fin n} (hb : Injective b) :
    ∃ (I : Fin (n.choose m)) (σ : Equiv.Perm (Fin m)), ∀ c, b c = cardFin n m I (σ c) := by
  classical
  let S : cardAux_27 n m := ⟨Finset.univ.image b, by
    rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin]⟩
  have hr : Set.range (cardFin n m (cardAux_11 n m S)) = Set.range b := by
    rw [rangeEqCard_2, Equiv.symm_apply_apply]
    simp [S]
  have hmem : ∀ c, ∃ d, cardFin n m (cardAux_11 n m S) d = b c := fun c => by
    have hc : b c ∈ Set.range (cardFin n m (cardAux_11 n m S)) := hr ▸ Set.mem_range_self c
    exact hc
  choose σ₀ hValGt using hmem
  have hinj : Injective σ₀ := fun c c' hcc => hb (by rw [← hValGt c, ← hValGt c', hcc])
  exact ⟨cardAux_11 n m S, Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hinj),
    fun c => (hValGt c).symm⟩
/-- 用反证法证明dim4恒等式。 -/
theorem singleEq_84 (I : Fin (n.choose m)) :
    dim4 (fun c => (Pi.single (cardFin n m I c) 1 : Fin n → K)) = Pi.single I 1 := by
  classical
  funext J
  by_cases hJA : J = I
  · subst hJA
    have h1 : (Matrix.of fun a b => (Pi.single (cardFin n m J b) (1 : K) : Fin n → K)
        (cardFin n m J a)) = 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp
      · simp [Pi.single_apply, (injectiveAux_58 J).eq_iff, hab]
    simp only [dim4, h1, det_one, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hJA]
    obtain ⟨c, hc⟩ : ∃ c, cardFin n m I c ∉ Set.range (cardFin n m J) := by
      by_contra hcon
      push Not at hcon
      exact hJA (iEqJ_13 hcon).symm
    exact det_eq_zero_of_column_eq_zero c fun a =>
      Pi.single_eq_of_ne (fun hac => hc ⟨a, hac⟩) _
/-- 逐点定义matrixElimSingle。 -/
def matrixElimSingle (h : k + m = n) (w : Fin k → Fin n → K) : Fin (n.choose m) → K :=
  fun J => matrixElim_10 h w fun a => Pi.single (cardFin n m J a) 1
/-- 用幂运算定义该量。 -/
def matrixDetRowAlternating_3 (I : Fin (n.choose m)) : (Fin n → K) [⋀^Fin m]→ₗ[K] K :=
  (Matrix.detRowAlternating : (Fin m → K) [⋀^Fin m]→ₗ[K] K).compLinearMap
    (LinearMap.funLeft K K (cardFin n m I))
/-- 改写后证明dim4恒等式。 -/
theorem dimEq_37 (I : Fin (n.choose m)) (v : Fin m → Fin n → K) :
    matrixDetRowAlternating_3 I v = dim4 v I := by
  rw [dim4, ← det_transpose]
  rfl
/-- 改写后证明和式恒等式。 -/
theorem sumEq_339 {ι : Type} (s : Finset ι) (f : ι → (Fin n → K) [⋀^Fin m]→ₗ[K] K)
    (v : Fin m → Fin n → K) : (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, AlternatingMap.add_apply, ih]
/-- 逐点验证matrixElimSingle恒等式。 -/
theorem dimEqMatrixElim (h : k + m = n) (w : Fin k → Fin n → K) (v : Fin m → Fin n → K) :
    matrixElimSingle h w ⬝ᵥ dim4 v = matrixElim_10 h w v := by
  classical
  have key : (∑ I, matrixElimSingle h w I • matrixDetRowAlternating_3 I) = toFunMatrixElim_2 h w := by
    refine (Pi.basisFun K (Fin n)).ext_alternating fun b hb => ?_
    simp only [Pi.basisFun_apply]
    obtain ⟨I, σ, hσ⟩ := existsEquivPerm_7 hb
    have hvAux : (fun c => (Pi.single (b c) (1 : K) : Fin n → K)) =
        (fun c => (Pi.single (cardFin n m I c) (1 : K) : Fin n → K)) ∘ σ := by
      funext c
      simp [hσ]
    rw [hvAux, AlternatingMap.map_perm, AlternatingMap.map_perm]
    congr 1
    rw [sumEq_339]
    simp only [AlternatingMap.smul_apply, dimEq_37, singleEq_84, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  have hvAux := congrArg (fun f : (Fin n → K) [⋀^Fin m]→ₗ[K] K => f v) key
  simp only [sumEq_339, AlternatingMap.smul_apply, dimEq_37, smul_eq_mul] at hvAux
  exact hvAux
/-- 组合各分量定义cardAux_72。 -/
def cardAux_72 (h : k + m = n) : cardAux_27 n m ≃ cardAux_27 n k where
  toFun S := ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega⟩
  invFun S := ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega⟩
  left_inv S := Subtype.ext (compl_compl _)
  right_inv S := Subtype.ext (compl_compl _)
/-- 由cardAux_11构造cardAux_83。 -/
def cardAux_83 (h : k + m = n) : Fin (n.choose m) ≃ Fin (n.choose k) :=
  (cardAux_11 n m).symm.trans ((cardAux_72 h).trans (cardAux_11 n k))
/-- 改写后证明Set.range恒等式。 -/
theorem rangeEq_122 (h : k + m = n) (J : Fin (n.choose m)) :
    Set.range (cardFin n k (cardAux_83 h J)) = (Set.range (cardFin n m J))ᶜ := by
  rw [rangeEqCard_2, rangeEqCard_2]
  simp [cardAux_83, cardAux_72]
/-- 分情形证明所需的ε存在。 -/
theorem dimEq_20 (h : k + m = n) (w : Fin k → Fin n → K) (J : Fin (n.choose m)) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ matrixElimSingle h w J = ε * dim4 w (cardAux_83 h J) := by
  classical
  have hdisj : ∀ a b, cardFin n k (cardAux_83 h J) a ≠ cardFin n m J b := by
    intro a b hab
    have h1 : cardFin n k (cardAux_83 h J) a ∈ (Set.range (cardFin n m J))ᶜ := by
      rw [← rangeEq_122 h]
      exact ⟨a, rfl⟩
    exact h1 ⟨b, hab.symm⟩
  have hinj : Injective (elimAux_95 h (cardFin n k (cardAux_83 h J)) (cardFin n m J)) :=
    injectiveElim_2 h (injectiveAux_58 _) (injectiveAux_58 _) hdisj
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  let M : Matrix (Fin n) (Fin n) K :=
    Matrix.of (elimAux_95 h w fun a => Pi.single (cardFin n m J a) 1)
  have hAddBound_18 : (M.submatrix id τ).submatrix (finSumFinEquivFinCongr_3 h) (finSumFinEquivFinCongr_3 h) =
      Matrix.fromBlocks (Matrix.of fun a b => w a (cardFin n k (cardAux_83 h J) b))
        (Matrix.of fun a b => w a (cardFin n m J b)) 0 1 := by
    ext (a | a) (b | b)
    · simp [M, τ, elimEq_49]
    · simp [M, τ, elimEq_49, elimEq_59]
    · simp [M, τ, elimEq_49, elimEq_59, Pi.single_apply, hdisj b a]
    · by_cases hab : a = b
      · subst hab
        simp [M, τ, elimEq_59]
      · simp [M, τ, elimEq_59, Pi.single_apply, (injectiveAux_58 J).eq_iff, hab,
          Ne.symm hab, Matrix.one_apply]
  have hdetAux : ((Equiv.Perm.sign τ : ℤ) : K) * M.det = dim4 w (cardAux_83 h J) := by
    rw [← det_permute', ← det_submatrix_equiv_self (finSumFinEquivFinCongr_3 h), hAddBound_18, det_fromBlocks_zero₂₁,
      det_one, mul_one, dim4, ← det_transpose]
    rfl
  have hsq : ((Equiv.Perm.sign τ : ℤ) : K) * ((Equiv.Perm.sign τ : ℤ) : K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  refine ⟨((Equiv.Perm.sign τ : ℤ) : K), ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
  · rw [← hdetAux, ← mul_assoc, hsq, one_mul]
    rfl
section Height
variable [NumberField K]
/-- 化简后证明乘积恒等式。 -/
theorem affineHeightEq_10 {a b : ℕ} (c : Fin a ≃ Fin b) (ε : Fin a → K)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (x : Fin b → K) :
    affHt (fun i => ε i * x (c i)) = affHt x := by
  have habs : ∀ (f : AbsoluteValue K ℝ) i, f (ε i * x (c i)) = f (x (c i)) := by
    intro f i
    rcases hε i with he | he <;> simp [he, AbsoluteValue.map_neg]
  have h1 : ∀ w : InfinitePlace K, infiniteNorm w (fun i => ε i * x (c i)) = infiniteNorm w x := by
    intro w
    unfold infiniteNorm
    simp only [InfinitePlace.coe_apply, habs]
    exact c.iSup_comp (g := fun j => w.1 (x j))
  have h2 : ∀ v : FinitePlace K, finiteNorm v (fun i => ε i * x (c i)) = finiteNorm v x := by
    intro v
    unfold finiteNorm
    simp only [FinitePlace.coe_apply, habs]
    exact c.iSup_comp (g := fun j => v.val (x j))
  simp only [affHt, relativeLogHeight, h1, h2]
end Height
/-- 用外延性验证基数恒等式。 -/
theorem univEqSub (n k : ℕ) :
    (Finset.univ.filter fun i : Fin n => k ≤ i.val).card = n - k := by
  have hmapAux : (Finset.univ.filter fun i : Fin n => k ≤ i.val).map Fin.valEmbedding =
      Finset.Ico k n := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, i.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← Finset.card_map, hmapAux, Nat.card_Ico]
/-- 用反证法证明LinearIndependent。 -/
theorem linearIndependentGtDim (h : k + m = n) {u : Fin n → Fin n → K}
    (hu : LinearIndependent K u) :
    LinearIndependent K (fun J : cardAux_27 n m => dim4 fun a => u (J.1.orderEmbOfFin J.2 a)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg S
  have hφ := congrArg (fun z => matrixElimSingle h (fun a => u ((cardAux_72 h S).1.orderEmbOfFin
    (cardAux_72 h S).2 a)) ⬝ᵥ z) hg
  simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero, dimEqMatrixElim,
    smul_eq_mul] at hφ
  have hcSImpl : ∀ x, x ∈ (cardAux_72 h S).1 ↔ x ∉ S.1 := fun x => Finset.mem_compl
  rw [Finset.sum_eq_single S] at hφ
  · refine (mul_eq_zero.mp hφ).resolve_right (matrixElimNeZero h hu
      (Finset.orderEmbOfFin _ _).injective (Finset.orderEmbOfFin _ _).injective fun a b hab => ?_)
    have ha := (hcSImpl _).mp
      (Finset.orderEmbOfFin_mem (cardAux_72 h S).1 (cardAux_72 h S).2 a)
    exact ha (by rw [hab]; exact Finset.orderEmbOfFin_mem S.1 S.2 b)
  · intro T _ hTS
    obtain ⟨t, htT, htS⟩ : ∃ t ∈ T.1, t ∉ S.1 := by
      by_contra hcon
      push Not at hcon
      exact hTS (Subtype.ext (Finset.eq_of_subset_of_card_le hcon (by rw [S.2, T.2])))
    have ht1Aux : t ∈ Set.range ((cardAux_72 h S).1.orderEmbOfFin (cardAux_72 h S).2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr ((hcSImpl t).mpr htS)
    have ht2Aux : t ∈ Set.range (T.1.orderEmbOfFin T.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr htT
    obtain ⟨a, ha⟩ := ht1Aux
    obtain ⟨b, hb⟩ := ht2Aux
    rw [matrixElimEqZero h u a b (ha.trans hb.symm), mul_zero]
  · intro hS
    exact absurd (Finset.mem_univ S) hS
end MapUpdateAddMapUpdateSmulTheory
open MapUpdateAddMapUpdateSmulTheory in
/-- 用反证法证明该结论。 -/
theorem cardUniv : NumFieldLinearIndependent_2 := by
  intro K _ _ n k hk u hu
  classical
  have h : k + (n - k) = n := by omega
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : cardAux_27 n (n - k),
      J₀.1 = Finset.univ.filter fun i : Fin n => k ≤ i.val :=
    ⟨⟨_, univEqSub n k⟩, rfl⟩
  let P : Finset (cardAux_27 n (n - k)) := Finset.univ.filter fun J => ∃ i ∈ J.1, i.val < k
  have hP : P = Finset.univ.erase J₀ := by
    ext J
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨i, hi, hik⟩ hJA
      rw [hJA, hJ₀, Finset.mem_filter] at hi
      omega
    · intro hNeA
      by_contra hcon
      push Not at hcon
      refine hNeA (Subtype.ext (Finset.eq_of_subset_of_card_le (fun i hi => ?_)
        (by rw [J.2, J₀.2])))
      rw [hJ₀, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hcon i hi⟩
  have hcard : P.card = n.choose (n - k) - 1 := by
    rw [hP, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_finset_len, Fintype.card_fin]
  let e : Fin (n.choose (n - k) - 1) ≃ P := (Finset.equivFinOfCardEq hcard).symm
  have range117 : ∀ c, ∃ i ∈ (e c).1.1, i.val < k := fun c => (Finset.mem_filter.mp (e c).2).2
  refine ⟨matrixElimSingle h (castLEAux u k hk.le),
    fun c => dim4 fun a => u ((e c).1.1.orderEmbOfFin (e c).1.2 a), ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro h0
    have hNeA := matrixElimNeZero h hu (α := Fin.castLE hk.le)
      (β := J₀.1.orderEmbOfFin J₀.2) (Fin.castLE_injective _) (Finset.orderEmbOfFin _ _).injective
      fun a b hab => by
        have hmem : ∀ x ∈ J₀.1, k ≤ x.val := fun x hx => by
          rw [hJ₀, Finset.mem_filter] at hx
          exact hx.2
        have hb := hmem _ (Finset.orderEmbOfFin_mem J₀.1 J₀.2 b)
        rw [← hab] at hb
        simp only [Fin.val_castLE] at hb
        omega
    apply hNeA
    have hd := dimEqMatrixElim h (castLEAux u k hk.le)
      (fun a => u (J₀.1.orderEmbOfFin J₀.2 a))
    rw [h0, zero_dotProduct] at hd
    exact hd.symm
  ·
    choose ε hε hξ using dimEq_20 h (castLEAux u k hk.le)
    rw [show matrixElimSingle h (castLEAux u k hk.le) =
      fun J => ε J * dim4 (castLEAux u k hk.le) (cardAux_83 h J) from funext hξ]
    exact affineHeightEq_10 (cardAux_83 h) ε hε _
  ·
    exact (linearIndependentGtDim h hu).comp (fun c => (e c).1)
      fun c c' hcc => e.injective (Subtype.ext hcc)
  ·
    intro c
    refine (dimEqMatrixElim h _ _).trans ?_
    obtain ⟨i, hIMemRange, hik⟩ := range117 c
    have hi : i ∈ Set.range ((e c).1.1.orderEmbOfFin (e c).1.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr hIMemRange
    obtain ⟨b, hb⟩ := hi
    exact matrixElimEqZero h u (α := Fin.castLE hk.le) ⟨i.val, hik⟩ b
      (by rw [hb]; exact Fin.ext rfl)
  · intro c
    exact ⟨(e c).1.1, (e c).1.2, range117 c, rfl⟩
end Arithmetic.Roth.Subspace
end
end

/- P.M38814 -/
/- 把非零元素的有限位绝对值表示成素理想范数的整数次幂，用各位的乘积构造公分母。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 由idealAbsNorm_2推出idealAbsNorm_2大于一。 -/
private theorem idealAbsNormGtOneForDenominators (v : FinitePlace K) : 1 < idealAbsNorm_2 v := by
  unfold idealAbsNorm_2
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
/-- 改写后证明所需的k存在。 -/
private theorem powEq_386 (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    ∃ k : ℤ, v x = idealAbsNorm_2 v ^ k := by
  have h0 : v.maximalIdeal.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨(WithZero.unzero h0).toAdd, ?_⟩
  rw [← FinitePlace.norm_embedding_eq v x, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ h0, NNReal.coe_zpow, WithZero.toAdd_unzero_eq_log h0]
  simp [idealAbsNorm_2]
/-- 由norm_le_one推出至多为一。 -/
private theorem oneBound_13 (v : FinitePlace K) (a : ℕ) : v (a : K) ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (a : 𝓞 K)
  rwa [map_natCast, FinitePlace.norm_embedding_eq] at h
/-- 由线性关系推出绝对范数至多为一。 -/
private theorem idealLeOne_5 (v : FinitePlace K) :
    v (Ideal.absNorm v.maximalIdeal.asIdeal : K) * idealAbsNorm_2 v ≤ 1 := by
  have hmem : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : 𝓞 K) ∈ v.maximalIdeal.asIdeal :=
    Ideal.absNorm_mem _
  have hlt := (FinitePlace.norm_lt_one_iff_mem K v.maximalIdeal _).2 hmem
  rw [map_natCast, FinitePlace.norm_embedding_eq] at hlt
  have hN := idealAbsNormGtOneForDenominators v
  have inlInr : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : K) ≠ 0 := by
    have h := NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    exact_mod_cast (lt_trans zero_lt_one h).ne'
  obtain ⟨k, hk⟩ := powEq_386 v inlInr
  rw [hk] at hlt ⊢
  have hk0Aux : k < 0 := (zpow_lt_one_iff_right₀ hN).1 hlt
  calc idealAbsNorm_2 v ^ k * idealAbsNorm_2 v = idealAbsNorm_2 v ^ (k + 1) := (zpow_add_one₀ (by linarith) k).symm
    _ ≤ 1 := zpow_le_one_of_nonpos₀ hN.le (by omega)
/-- 改写后证明IsIntegral。 -/
private theorem integralOfFinitePlaceBound {x : K} (h : ∀ v : FinitePlace K, v x ≤ 1) :
    IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 K) K x fun w => by
      have hw := h (FinitePlace.mk w)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at hw
      have hw' : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w)
          (w.valuation K x) ≤ 1 := by exact_mod_cast hw
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).1 hw'
  exact y.isIntegral_coe
/- 附加首坐标 1 以后，各处的范数至少为 1，直接沿用 P.M26198 的两个引理。 -/
/-- 由le_ciSup推出finiteNorm的上界。 -/
private theorem finiteNormBound (v : FinitePlace K) {m : ℕ} (x : Fin m → K) (i : Fin m) :
    v (x i) ≤ finiteNorm v x :=
  le_ciSup (f := fun i => v (x i)) (Set.finite_range _).bddAbove i
/-- 由线性关系推出所需的e存在。 -/
private theorem powEq_276 (v : FinitePlace K) (l : Fin n → K) :
    ∃ e : ℕ, finiteNorm v (Fin.cons 1 l : Fin (n + 1) → K) = idealAbsNorm_2 v ^ e := by
  obtain ⟨i, hi⟩ :=
    exists_eq_ciSup_of_finite (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
  have hi' : finiteNorm v (Fin.cons 1 l : Fin (n + 1) → K) = v ((Fin.cons 1 l : Fin (n + 1) → K) i) :=
    hi.symm
  have h1 := finiteNormCons v l
  have hyi : (Fin.cons 1 l : Fin (n + 1) → K) i ≠ 0 := by
    intro h0
    rw [hi', h0, map_zero] at h1
    linarith
  obtain ⟨k, hk⟩ := powEq_386 v hyi
  have hN := idealAbsNormGtOneForDenominators v
  have hk0Aux : 0 ≤ k := (one_le_zpow_iff_right₀ hN).1 (by rw [← hk, ← hi']; exact h1)
  refine ⟨k.toNat, ?_⟩
  rw [hi', hk, ← zpow_natCast, Int.toNat_of_nonneg hk0Aux]
/-- 分情形证明FinitePlace。 -/
private theorem finitePlaceStrictBound_3 (x : K) : {v : FinitePlace K | 1 < v x}.Finite := by
  by_cases hx : x = 0
  · refine Set.Finite.subset Set.finite_empty fun v hvAux => ?_
    simp [hx] at hvAux
    linarith
  · exact Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) fun v hvAux => ne_of_gt hvAux
/-- 用反证法证明所需的m存在。 -/
private theorem isIntegralPos (l : Fin n → K) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, IsIntegral ℤ ((m : K) * l j)) ∧
      (m : ℝ) = ∏ᶠ v : FinitePlace K, finiteNorm v (Fin.cons 1 l : Fin (n + 1) → K) := by
  classical
  choose e he using fun v : FinitePlace K => powEq_276 v l
  have hSfinImpl : (⋃ j, {v : FinitePlace K | 1 < v (l j)}).Finite :=
    Set.finite_iUnion fun j => finitePlaceStrictBound_3 (l j)
  have hlj : ∀ (v : FinitePlace K) (j : Fin n), v (l j) ≤ idealAbsNorm_2 v ^ e v := by
    intro v j
    rw [← he v]
    have h := finiteNormBound v (Fin.cons 1 l : Fin (n + 1) → K) j.succ
    rw [Fin.cons_succ] at h
    exact h
  have hsupp : Function.mulSupport
      (fun v : FinitePlace K => finiteNorm v (Fin.cons 1 l : Fin (n + 1) → K)) ⊆ hSfinImpl.toFinset := by
    intro v hvAux
    rw [Function.mem_mulSupport] at hvAux
    rw [Set.Finite.coe_toFinset]
    have hlt : 1 < finiteNorm v (Fin.cons 1 l : Fin (n + 1) → K) :=
      lt_of_le_of_ne (finiteNormCons v l) (Ne.symm hvAux)
    obtain ⟨i, hi⟩ :=
      exists_eq_ciSup_of_finite (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
    have hi' : 1 < v ((Fin.cons 1 l : Fin (n + 1) → K) i) := by rw [hi]; exact hlt
    cases i using Fin.cases with
    | zero => simp at hi'
    | succ j => exact Set.mem_iUnion.2 ⟨j, by simpa using hi'⟩
  refine ⟨∏ v ∈ hSfinImpl.toFinset, Ideal.absNorm v.maximalIdeal.asIdeal ^ e v, ?_, ?_, ?_⟩
  · exact Finset.prod_pos fun v _ =>
      pow_pos (lt_trans zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm _)) _
  · intro j
    apply integralOfFinitePlaceBound
    intro v
    rw [map_mul]
    by_cases hvAux : v ∈ hSfinImpl.toFinset
    · rw [← Finset.mul_prod_erase _ _ hvAux, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
      have ha := idealLeOne_5 v
      have ha0 : 0 ≤ v (Ideal.absNorm v.maximalIdeal.asIdeal : K) := apply_nonneg _ _
      have hrestA := oneBound_13 v
        (∏ u ∈ hSfinImpl.toFinset.erase v, Ideal.absNorm u.maximalIdeal.asIdeal ^ e u)
      have hN := idealAbsNormGtOneForDenominators v
      calc v (Ideal.absNorm v.maximalIdeal.asIdeal : K) ^ e v *
            v ((∏ u ∈ hSfinImpl.toFinset.erase v,
              Ideal.absNorm u.maximalIdeal.asIdeal ^ e u : ℕ) : K) *
            v (l j)
          ≤ v (Ideal.absNorm v.maximalIdeal.asIdeal : K) ^ e v * 1 * idealAbsNorm_2 v ^ e v :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrestA (pow_nonneg ha0 _)) (hlj v j)
              (apply_nonneg _ _) (by rw [mul_one]; exact pow_nonneg ha0 _)
        _ = (v (Ideal.absNorm v.maximalIdeal.asIdeal : K) * idealAbsNorm_2 v) ^ e v := by
            rw [mul_one, mul_pow]
        _ ≤ 1 := pow_le_one₀ (mul_nonneg ha0 (by linarith)) ha
    · have h1 : v (l j) ≤ 1 := by
        by_contra hc
        exact hvAux ((Set.Finite.mem_toFinset hSfinImpl).2 (Set.mem_iUnion.2 ⟨j, lt_of_not_ge hc⟩))
      exact mul_le_one₀ (oneBound_13 v _) (apply_nonneg _ _) h1
  · rw [finprod_eq_prod_of_mulSupport_subset _ hsupp]
    push_cast
    exact Finset.prod_congr rfl fun v _ => by rw [he v, idealAbsNorm_2]
/-- 逐步推得和式的上界。 -/
private theorem infiniteNormCons_3 (w : InfinitePlace K) (l : Fin n → K) :
    infiniteNorm w (Fin.cons 1 l : Fin (n + 1) → K) ≤
      ∏ u : InfinitePlace K, infiniteNorm u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
  have h1 : (1 : ℝ) ≤
      ∏ u ∈ Finset.univ.erase w, infiniteNorm u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult :=
    Finset.one_le_prod₀ fun u _ => one_le_pow₀ (infiniteNormCons u l)
  have h0 := infiniteNormCons w l
  calc infiniteNorm w (Fin.cons 1 l : Fin (n + 1) → K)
      ≤ infiniteNorm w (Fin.cons 1 l : Fin (n + 1) → K) ^ w.mult * 1 := by
        rw [mul_one]; exact le_self_pow₀ h0 InfinitePlace.mult_ne_zero
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (pow_nonneg (zero_le_one.trans h0) _)
/-- 由one_le_prod₀推出乘积至少为一。 -/
private theorem infinitePlaceInfiniteNorm (l : Fin n → K) :
    1 ≤ ∏ u : InfinitePlace K, infiniteNorm u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult :=
  Finset.one_le_prod₀ fun u _ => one_le_pow₀ (infiniteNormCons u l)
/-- 改写后证明共轭绝对值的上界。 -/
private theorem houseInfinitePlace (l : Fin n → K) (j : Fin n) :
    house (l j) ≤ ∏ u : InfinitePlace K, infiniteNorm u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  have h := le_ciSup (f := fun i => (InfinitePlace.mk φ) ((Fin.cons 1 l : Fin (n + 1) → K) i))
    (Set.finite_range _).bddAbove j.succ
  rw [InfinitePlace.apply] at h
  simp only [Fin.cons_succ] at h
  exact h.trans (infiniteNormCons_3 (InfinitePlace.mk φ) l)
/-- 清分母后证明该结论。 -/
theorem integralMultiples_natAbs_le : NumFieldFinrankCond_52 fun _ _ d => d := by
  intro n R d K _ _ hd L
  choose m hm0 existsNatLeMulHeight hMStrictBound_2 using fun r => isIntegralPos (L r)
  have key : ∀ r, (m r : ℝ) * ∏ u : InfinitePlace K,
        infiniteNorm u (Fin.cons 1 (L r) : Fin (n + 1) → K) ^ u.mult ≤ Real.exp (d * (1 + listHeight L)) ∧
      (m r : ℝ) ≤ Real.exp (d * (1 + listHeight L)) := by
    intro r
    have hQ := infinitePlaceInfiniteNorm (L r)
    have hm1 : (1 : ℝ) ≤ m r := by exact_mod_cast hm0 r
    have hrel : relativeLogHeight (Fin.cons 1 (L r) : Fin (n + 1) → K) = (m r : ℝ) * ∏ u : InfinitePlace K,
        infiniteNorm u (Fin.cons 1 (L r) : Fin (n + 1) → K) ^ u.mult := by
      rw [hMStrictBound_2 r, relativeLogHeight, mul_comm]
    have hpos : 0 < relativeLogHeight (Fin.cons 1 (L r) : Fin (n + 1) → K) := by
      rw [hrel]; exact mul_pos (by linarith) (by linarith)
    have hd0Aux : (d : ℝ) ≠ 0 := by
      rw [← hd]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
    have diffExp : Real.log (relativeLogHeight (Fin.cons 1 (L r) : Fin (n + 1) → K)) = d * formHeight (L r) := by
      rw [formHeight, affHt, hd]; field_simp
    have hh : formHeight (L r) ≤ listHeight L := le_ciSup (f := fun r => formHeight (L r))
      (Set.finite_range _).bddAbove r
    have hle : relativeLogHeight (Fin.cons 1 (L r) : Fin (n + 1) → K) ≤ Real.exp (d * (1 + listHeight L)) := by
      rw [← Real.exp_log hpos, diffExp]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d))
    refine ⟨hrel ▸ hle, le_trans ?_ (hrel ▸ hle)⟩
    exact le_mul_of_one_le_right (by linarith) hQ
  refine ⟨m, hm0, fun r j => ⟨existsNatLeMulHeight r j, ?_⟩, fun r => ?_⟩
  · show house ((m r : K) * L r j) ≤ Real.exp (d * (1 + listHeight L))
    rw [house_nat_mul]
    exact (mul_le_mul_of_nonneg_left (houseInfinitePlace (L r) j) (Nat.cast_nonneg _)).trans
      (key r).1
  · show Real.log (m r) ≤ d * (1 + listHeight L)
    have hm : (0 : ℝ) < m r := by exact_mod_cast hm0 r
    rw [Real.log_le_iff_le_exp hm]
    exact (key r).2
end Arithmetic.Roth.Subspace
end
end

/- P.M93799 -/
/- 先规范化向量的一个非零坐标，再用理想范数清除分母。对坐标取迹，得到高度可控的整数向量。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {M : Type} [Field M] [NumberField M]
/-- 改写后证明relativeLogHeight恒等式。 -/
private theorem relativeLogHeightEqHeight_3 {n : ℕ} {x : Fin n → M} (hx : x ≠ 0) :
    relativeLogHeight x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl
/-- 改写后证明所需的c存在。 -/
private theorem cNeIsIntegral {n : ℕ} (y : Fin n → M) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ i, IsIntegral ℤ ((c : M) * y i) := by
  have halAux : ∀ i, IsAlgebraic ℤ (y i) := fun i =>
    (IsFractionRing.isAlgebraic_iff ℤ ℚ M).mpr (.of_finite ℚ (y i))
  refine ⟨∏ i, Algebra.natDenominator (y i),
    Finset.prod_ne_zero_iff.mpr fun i _ => (halAux i).natDenominator_ne_zero, fun i => ?_⟩
  rw [← nsmul_eq_mul, ← Algebra.natDenominator_dvd_iff]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
omit [NumberField M] in
/-- 改写后证明两项恒等式。 -/
private theorem nEq_6 (w : InfinitePlace M) (c : ℕ) : w (c : M) = c := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
/-- 逐点验证所需的m存在。 -/
private theorem mNeIsIntegral {n : ℕ} (y : Fin n → M) (j : Fin n) (hj : y j = 1) :
    ∃ m : ℕ, m ≠ 0 ∧ (∀ i, IsIntegral ℤ ((m : M) * y i)) ∧
      relativeLogHeight y = (m : ℝ) * ∏ w : InfinitePlace M, infiniteNorm w y ^ w.mult := by
  obtain ⟨c, hc0, hc⟩ := cNeIsIntegral y
  have hcM : (c : M) ≠ 0 := Nat.cast_ne_zero.mpr hc0
  let a : Fin n → 𝓞 M := fun i => ⟨(c : M) * y i, hc i⟩
  have ha : ∀ i, algebraMap (𝓞 M) M (a i) = (c : M) * y i := fun i => rfl
  have haj : a j = (c : 𝓞 M) := RingOfIntegers.ext (by simp [a, hj])
  have hCEq_3 : Ideal.span {(c : 𝓞 M)} ≤ Ideal.span (Set.range a) :=
    (Ideal.span_singleton_le_iff_mem _).mpr (haj ▸ Ideal.subset_span ⟨j, rfl⟩)
  obtain ⟨B, hB⟩ := Ideal.dvd_iff_le.mpr hCEq_3
  have hB0 : Ideal.absNorm B ≠ 0 := by
    intro h
    rw [Ideal.absNorm_eq_zero_iff.mp h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hB
    exact hc0 (by exact_mod_cast hB)
  refine ⟨Ideal.absNorm B, hB0, fun i => ?_, ?_⟩
  · have hmem : a i * (Ideal.absNorm B : 𝓞 M) ∈ Ideal.span {(c : 𝓞 M)} :=
      by rw [hB]; exact Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (Ideal.absNorm_mem B)
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hmem
    have htMImpl : algebraMap (𝓞 M) M t * c = (c : M) * y i * (Ideal.absNorm B : ℕ) := by
      have := congrArg (algebraMap (𝓞 M) M) ht
      simpa only [map_mul, map_natCast, ha] using this
    have intermediateFieldAdjoin_54 : ((Ideal.absNorm B : ℕ) : M) * y i = algebraMap (𝓞 M) M t :=
      mul_right_cancel₀ hcM (by rw [htMImpl]; ring)
    rw [intermediateFieldAdjoin_54]
    exact RingOfIntegers.isIntegral_coe t
  · have hya : (fun i => algebraMap (𝓞 M) M (a i)) = (c : M) • y := funext fun i => ha i
    have hy0 : y ≠ 0 := fun h => one_ne_zero (hj ▸ congrFun h j)
    have hAlgebraMapDistinct_6 : (fun i => algebraMap (𝓞 M) M (a i)) ≠ 0 := by
      rw [hya]; exact smul_ne_zero hcM hy0
    have ha0 : a ≠ 0 := fun h => hAlgebraMapDistinct_6 (funext fun i => by simp [h])
    have hN := NumberField.absNorm_mul_finprod_finitePlace_eq_one ha0
    have hMatrixBound_9 : ((Ideal.absNorm (Ideal.span (Set.range a)) : ℕ) : ℝ) * (Ideal.absNorm B : ℕ) =
        (c : ℝ) ^ Module.finrank ℚ M := by
      rw [← Nat.cast_mul, ← map_mul Ideal.absNorm, ← hB, Ideal.absNorm_span_natCast,
        RingOfIntegers.rank, Nat.cast_pow]
    have h1 : relativeLogHeight y = relativeLogHeight (fun i => algebraMap (𝓞 M) M (a i)) := by
      rw [relativeLogHeightEqHeight_3 hy0, relativeLogHeightEqHeight_3 hAlgebraMapDistinct_6, hya,
        Height.mulHeight_smul_eq_mulHeight _ hcM]
    have h3 : ∏ w : InfinitePlace M, infiniteNorm w (fun i => algebraMap (𝓞 M) M (a i)) ^ w.mult =
        (c : ℝ) ^ Module.finrank ℚ M * ∏ w : InfinitePlace M, infiniteNorm w y ^ w.mult := by
      have hw : ∀ w : InfinitePlace M, infiniteNorm w (fun i => algebraMap (𝓞 M) M (a i)) = c * infiniteNorm w y := by
        intro w
        simp only [infiniteNorm, ha, map_mul, nEq_6]
        exact (Real.mul_iSup_of_nonneg (Nat.cast_nonneg c) _).symm
      simp only [hw, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        InfinitePlace.sum_mult_eq]
    have h2 : relativeLogHeight (fun i => algebraMap (𝓞 M) M (a i)) =
        (∏ w : InfinitePlace M, infiniteNorm w (fun i => algebraMap (𝓞 M) M (a i)) ^ w.mult) *
          ∏ᶠ v : FinitePlace M, ⨆ i, v (algebraMap (𝓞 M) M (a i)) := rfl
    rw [h1, h2, h3]
    linear_combination (∏ w : InfinitePlace M, infiniteNorm w y ^ w.mult) * ((Ideal.absNorm B : ℕ) : ℝ) * hN -
      (∏ w : InfinitePlace M, infiniteNorm w y ^ w.mult) *
        (∏ᶠ v : FinitePlace M, ⨆ i, v (algebraMap (𝓞 M) M (a i))) * hMatrixBound_9
/-- 借助单调性证明NumFieldLogCond_19。 -/
theorem neIffHy : NumFieldLogCond_19 := by
  intro M _ _ n x y hy hyx
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have hj0 : y j ≠ 0 := hj
  obtain ⟨y', hy'⟩ : ∃ y' : Fin n → M, y' = (y j)⁻¹ • y := ⟨_, rfl⟩
  have hHyEq_4 : y' j = 1 := by rw [hy']; simp [hj0]
  obtain ⟨m, hm0, hint, hH⟩ := mNeIsIntegral y' j hHyEq_4
  have hz : ∀ i, ∃ k : ℤ, (k : ℚ) = Algebra.trace ℚ M ((m : M) * y' i) := fun i => by
    obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) (F := M) (hint i))
    exact ⟨k, by simpa using hk⟩
  choose z hz using hz
  have hDPos : 0 < Module.finrank ℚ M := Module.finrank_pos
  have hzjImpl : (z j : ℚ) = (Module.finrank ℚ M : ℚ) * m := by
    rw [hz j, hHyEq_4, mul_one, ← map_natCast (algebraMap ℚ M) m, Algebra.trace_algebraMap,
      nsmul_eq_mul]
  have hMult_2 : z j ≠ 0 := by
    intro h
    have hpos : (0 : ℚ) < z j := by
      rw [hzjImpl]
      exact mul_pos (Nat.cast_pos.mpr hDPos) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0))
    rw [h, Int.cast_zero] at hpos
    exact lt_irrefl _ hpos
  have hsum : ∑ i, (x i : ℚ) • ((m : M) * y' i) = 0 := by
    have hs : ∑ i, (x i : ℚ) • ((m : M) * y' i) =
        (m : M) * (y j)⁻¹ * (y ⬝ᵥ fun i => (x i : M)) := by
      simp only [dotProduct, Finset.mul_sum, Rat.smul_def, Rat.cast_intCast, hy', Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, hyx, mul_zero]
  have hYEq_2 : z ⬝ᵥ x = 0 := by
    have h : ((z ⬝ᵥ x : ℤ) : ℚ) = 0 := by
      simp only [dotProduct, Int.cast_sum, Int.cast_mul, hz]
      calc ∑ i, Algebra.trace ℚ M ((m : M) * y' i) * (x i : ℚ)
          = Algebra.trace ℚ M (∑ i, (x i : ℚ) • ((m : M) * y' i)) := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
        _ = 0 := by rw [hsum, map_zero]
    exact_mod_cast h
  have hValDistinct : y' ≠ 0 := fun h => one_ne_zero (hHyEq_4 ▸ congrFun h j)
  have hrel : relativeLogHeight y' = relativeLogHeight y := by
    rw [relativeLogHeightEqHeight_3 hValDistinct, relativeLogHeightEqHeight_3 hy, hy',
      Height.mulHeight_smul_eq_mulHeight _ (inv_ne_zero hj0)]
  have honeA : ∀ w : InfinitePlace M, 1 ≤ infiniteNorm w y' := fun w => by
    have hle : w (y' j) ≤ infiniteNorm w y' := by
      unfold infiniteNorm
      exact le_ciSup (Finite.bddAbove_range fun i => w (y' i)) j
    rwa [hHyEq_4, map_one] at hle
  have hA : ∀ w : InfinitePlace M, infiniteNorm w y' ≤ ∏ u : InfinitePlace M, infiniteNorm u y' ^ u.mult :=
    fun w => by
      classical
      calc infiniteNorm w y' ≤ infiniteNorm w y' ^ w.mult := le_self_pow₀ (honeA w) w.mult_ne_zero
        _ ≤ ∏ u : InfinitePlace M, infiniteNorm u y' ^ u.mult := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
          exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans (honeA w)) _)
            (Finset.one_le_prod₀ fun u _ => one_le_pow₀ (honeA u))
  have hbound : ∀ i, |(z i : ℝ)| ≤ (Module.finrank ℚ M : ℝ) * relativeLogHeight y := fun i => by
    have hC : ((z i : ℤ) : ℂ) = ∑ σ : M →ₐ[ℚ] ℂ, σ ((m : M) * y' i) := by
      rw [← trace_eq_sum_embeddings (E := ℂ), ← hz i]
      simp
    have hσ : ∀ σ : M →ₐ[ℚ] ℂ,
        ‖σ ((m : M) * y' i)‖ ≤ (m : ℝ) * ∏ u : InfinitePlace M, infiniteNorm u y' ^ u.mult := fun σ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      gcongr
      calc ‖σ (y' i)‖ = (InfinitePlace.mk σ.toRingHom) (y' i) := rfl
        _ ≤ infiniteNorm (InfinitePlace.mk σ.toRingHom) y' := by
          unfold infiniteNorm
          exact le_ciSup (Finite.bddAbove_range fun k => (InfinitePlace.mk σ.toRingHom) (y' k)) i
        _ ≤ _ := hA _
    rw [← Complex.norm_intCast, hC]
    calc ‖∑ σ : M →ₐ[ℚ] ℂ, σ ((m : M) * y' i)‖ ≤ ∑ σ : M →ₐ[ℚ] ℂ, ‖σ ((m : M) * y' i)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _σ : M →ₐ[ℚ] ℂ, (m : ℝ) * ∏ u : InfinitePlace M, infiniteNorm u y' ^ u.mult :=
          Finset.sum_le_sum fun σ _ => hσ σ
      _ = (Module.finrank ℚ M : ℝ) * relativeLogHeight y := by
          rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul, ← hrel, hH]
  have hFinitePlace_8 : arithmeticRoth_4 z ≤ (Module.finrank ℚ M : ℝ) * relativeLogHeight y := by
    have : Nonempty (Fin n) := ⟨j⟩
    unfold arithmeticRoth_4
    exact ciSup_le hbound
  have hFinitePlace_5 : 0 < arithmeticRoth_4 z := by
    unfold arithmeticRoth_4
    exact lt_of_lt_of_le (abs_pos.mpr (Int.cast_ne_zero.mpr hMult_2)) (le_ciSup (Finite.bddAbove_range fun i => |(z i : ℝ)|) j)
  have hRelativeLogHeightEq : 0 < relativeLogHeight y := by
    rw [relativeLogHeightEqHeight_3 hy]
    exact Height.mulHeight_pos _
  have hd : (0 : ℝ) < Module.finrank ℚ M := Nat.cast_pos.mpr hDPos
  refine ⟨z, fun h => hMult_2 (congrFun h j), hYEq_2, ?_⟩
  calc Real.log (arithmeticRoth_4 z) ≤ Real.log ((Module.finrank ℚ M : ℝ) * relativeLogHeight y) :=
        Real.log_le_log hFinitePlace_5 hFinitePlace_8
    _ = (Module.finrank ℚ M : ℝ) * affHt y + Real.log (Module.finrank ℚ M) := by
        rw [Real.log_mul hd.ne' hRelativeLogHeightEq.ne', affHt, mul_div_cancel₀ _ hd.ne', add_comm]
end Arithmetic.Roth.Subspace
end
end

/- P.M31271 -/
/- 比较坐标的局部最大值以控制乘法高度，再从非零余子式构造正交于给定向量族的非零向量。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix Height
/-- 用反证法证明nonarchAbsVal。 -/
theorem admissibleAbsValuesNonarchAbsVal {K ι : Type} [Field K] [AdmissibleAbsValues K]
    [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    (fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  have hfin : ∀ i : {j // x j ≠ 0}, (Function.mulSupport fun v :
      AdmissibleAbsValues.nonarchAbsVal (K := K) ↦ v.val (x i)).Finite :=
    fun i => AdmissibleAbsValues.hasFiniteMulSupport i.2
  refine (Set.finite_iUnion hfin).subset fun v hvAux => ?_
  rw [Function.mem_mulSupport] at hvAux
  rw [Set.mem_iUnion]
  by_contra hNeA
  have h : ∀ i : {j // x j ≠ 0}, v.val (x i) = 1 := fun i => by
    by_contra h1
    exact hNeA ⟨i, h1⟩
  apply hvAux
  refine le_antisymm (ciSup_le fun j => ?_) (Finite.le_ciSup_of_le i₀ (h ⟨i₀, hi₀⟩).ge)
  rcases eq_or_ne (x j) 0 with hj | hj
  · rw [hj, v.val.map_zero]
    exact zero_le_one
  · exact (h ⟨j, hj⟩).le
/-- 借助单调性证明mulHeight的上界。 -/
theorem mulHeightBoundAux_2 {K ι ι' : Type} [Field K] [AdmissibleAbsValues K] [Finite ι]
    [Finite ι'] {x : ι' → K} {y : ι → K} (hy : y ≠ 0) (hx : x ≠ 0)
    (H : ∀ v : AbsoluteValue K ℝ, ⨆ i, v (y i) ≤ ⨆ j, v (x j)) : mulHeight y ≤ mulHeight x := by
  have : Nonempty ι := (Function.ne_iff.mp hy).nonempty
  rw [mulHeight_eq hy, mulHeight_eq hx]
  gcongr
  · exact finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _
  · exact Multiset.prod_map_nonneg fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _)
      fun v _ ↦ H v
  · exact finprod_le_finprod₀ (admissibleAbsValuesNonarchAbsVal hy)
      (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
      (admissibleAbsValuesNonarchAbsVal hx) fun v ↦ H v.val
/-- 改写后证明affHt恒等式。 -/
theorem affineHeightEqLog {K : Type} [Field K] [NumberField K] {n : ℕ} {x : Fin n → K}
    (hx : x ≠ 0) : affHt x = Real.log (mulHeight x) / (Module.finrank ℚ K : ℝ) := by
  rw [NumberField.mulHeight_eq hx]
  rfl
/-- 化简后证明dim4恒等式。 -/
theorem dimEqMatrix {K : Type} [Field K] {n k : ℕ} (u : Fin k → Fin n → K)
    (I : Finset (Fin n)) (hI : I.card = k) :
    dim4 u (cardAux_11 n k ⟨I, hI⟩) =
      (Matrix.of fun a b => u b (I.orderEmbOfFin hI a)).det := by
  simp only [dim4, cardFin, Equiv.symm_apply_apply]
/-- 逐点验证所需的I存在。 -/
theorem aevalNeZero_2 {K : Type} [Field K] {n k : ℕ} {u : Fin k → Fin n → K}
    (hu : LinearIndependent K u) :
    ∃ (I : Finset (Fin n)) (hI : I.card = k),
      (Matrix.of fun a b => u b (I.orderEmbOfFin hI a)).det ≠ 0 := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin k) K, M = Matrix.of fun i b => u b i := ⟨_, rfl⟩
  have hrk : M.rank = k := by
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row]
    have hT : Mᵀ.row = u := by
      subst hM
      rfl
    rw [hT, finrank_span_eq_card hu, Fintype.card_fin]
  obtain ⟨κ, a, ha, hspImpl, hli⟩ : ∃ (κ : Type) (a : κ → Fin n), Function.Injective a ∧
      Submodule.span K (Set.range (M.row ∘ a)) = Submodule.span K (Set.range M.row) ∧
      LinearIndependent K (M.row ∘ a) := exists_linearIndependent' K M.row
  have : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = k := by
    rw [← finrank_span_eq_card hli, hspImpl, ← Matrix.rank_eq_finrank_span_row, hrk]
  have hI : (Finset.univ.image a).card = k := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, hcard]
  refine ⟨Finset.univ.image a, hI, ?_⟩
  have hr : ∀ t, ∃ c, a c = (Finset.univ.image a).orderEmbOfFin hI t := fun t => by
    obtain ⟨c, -, hc⟩ := Finset.mem_image.mp ((Finset.univ.image a).orderEmbOfFin_mem hI t)
    exact ⟨c, hc⟩
  choose σ hσ using hr
  have hσi : Function.Injective σ := fun t t' h =>
    ((Finset.univ.image a).orderEmbOfFin hI).injective (by rw [← hσ t, ← hσ t', h])
  have hrows : LinearIndependent K
      (Matrix.of fun t b => u b ((Finset.univ.image a).orderEmbOfFin hI t)).row := by
    have h := hli.comp σ hσi
    convert h using 1
    funext t b
    subst hM
    show u b _ = u b (a (σ t))
    rw [hσ t]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hrows)).ne_zero
/-- 用反证法证明所需的y存在。 -/
theorem dimDistinct {K : Type} [Field K] {n k : ℕ}
    (u : Fin k → Fin n → K) (hu : LinearIndependent K u) (hk : k < n) :
    ∃ y : Fin n → K, y ≠ 0 ∧ (∀ b, y ⬝ᵥ u b = 0) ∧ dim4 u ≠ 0 ∧
      ∀ m, y m = 0 ∨ ∃ J, y m = dim4 u J ∨ y m = -dim4 u J := by
  classical
  obtain ⟨I, hI, hdetAux⟩ := aevalNeZero_2 hu
  obtain ⟨j, hj⟩ : ∃ j, j ∉ I := by
    by_contra! h
    have h' := congrArg Finset.card (Finset.eq_univ_of_forall h)
    rw [hI, Finset.card_univ, Fintype.card_fin] at h'
    omega
  have hI' : (insert j I).card = k + 1 := by rw [Finset.card_insert_of_notMem hj, hI]
  obtain ⟨e, he⟩ : ∃ e, e = (insert j I).orderEmbOfFin hI' := ⟨_, rfl⟩
  have hSubmodEq_11 : ∀ i, e i ∈ insert j I := fun i => by
    rw [he]
    exact Finset.orderEmbOfFin_mem _ _ _
  have hMatrixGt : ∀ (i : Fin (k + 1)) (S : Finset (Fin n)) (hS : S.card = k),
      (∀ a, e (i.succAbove a) ∈ S) →
      (Matrix.of fun a b => u b (e (i.succAbove a))) =
        Matrix.of fun a b => u b (S.orderEmbOfFin hS a) := by
    intro i S hS hmem
    have h := Finset.orderEmbOfFin_unique hS hmem (e.strictMono.comp (Fin.strictMono_succAbove i))
    ext a b
    simp only [Matrix.of_apply]
    rw [show e (i.succAbove a) = S.orderEmbOfFin hS a from congrFun h a]
  obtain ⟨c, hc⟩ : ∃ c : Fin (k + 1) → K, ∀ i,
      c i = (-1) ^ (i : ℕ) * (Matrix.of fun a b => u b (e (i.succAbove a))).det :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin n → K, y = fun m => ∑ i, if e i = m then c i else 0 :=
    ⟨_, rfl⟩
  have hyeImpl : ∀ i, y (e i) = c i := fun i => by
    rw [hy]
    simp [e.injective.eq_iff]
  have hy0 : ∀ m, m ∉ Set.range e → y m = 0 := fun m hm => by
    rw [hy]
    exact Finset.sum_eq_zero fun i _ => if_neg fun h => hm ⟨i, h⟩
  have hElim : ∀ z : Fin n → K, y ⬝ᵥ z = ∑ i, c i * z (e i) := fun z => by
    rw [hy]
    simp only [dotProduct, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i₀, hi₀⟩ : j ∈ Set.range e := by
      rw [he, Finset.range_orderEmbOfFin]
      exact Finset.mem_insert_self j I
    have hmem : ∀ a, e (i₀.succAbove a) ∈ I := fun a => by
      have h2 : e (i₀.succAbove a) ≠ j := by
        rw [← hi₀]
        exact fun h => Fin.succAbove_ne i₀ a (e.injective h)
      rcases Finset.mem_insert.mp (hSubmodEq_11 (i₀.succAbove a)) with h | h
      · exact absurd h h2
      · exact h
    have hNeA : y (e i₀) ≠ 0 := by
      rw [hyeImpl, hc, hMatrixGt i₀ I hI hmem]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hdetAux
    exact fun h => hNeA (by rw [h]; rfl)
  · intro b₀
    rw [hElim]
    obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin (k + 1)) (Fin (k + 1)) K,
        B = Matrix.of fun r col => (Fin.cons (u b₀) u : Fin (k + 1) → Fin n → K) col (e r) :=
      ⟨_, rfl⟩
    have hB0 : B.det = 0 :=
      Matrix.det_zero_of_column_eq (Fin.succ_ne_zero b₀).symm fun r => by simp [hB]
    rw [Matrix.det_succ_column_zero] at hB0
    rw [← hB0]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsub : B.submatrix i.succAbove Fin.succ =
        Matrix.of fun a b => u b (e (i.succAbove a)) := by
      ext a b
      simp [hB]
    rw [hsub, hc]
    simp only [hB, Matrix.of_apply, Fin.cons_zero]
    ring
  · intro h
    apply hdetAux
    rw [← dimEqMatrix u I hI, h]
    rfl
  · intro m
    by_cases hm : m ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hm
      right
      have hS : ((insert j I).erase (e i)).card = k := by
        rw [Finset.card_erase_of_mem (hSubmodEq_11 i), hI', Nat.add_sub_cancel]
      refine ⟨cardAux_11 n k ⟨_, hS⟩, ?_⟩
      have hmem : ∀ a, e (i.succAbove a) ∈ (insert j I).erase (e i) := fun a =>
        Finset.mem_erase.mpr ⟨fun h => Fin.succAbove_ne i a (e.injective h), hSubmodEq_11 _⟩
      rw [hyeImpl, hc, hMatrixGt i _ hS hmem, ← dimEqMatrix]
      rcases neg_one_pow_eq_or K (i : ℕ) with h | h <;> simp [h]
    · exact Or.inl (hy0 m hm)
/-- 由整数约束推出NumFieldSubmodCond_3。 -/
theorem finrankSubmod : NumFieldSubmodCond_3 := by
  intro n K _ _ T hT
  have hk : Module.finrank K T < n := by
    have h := Submodule.finrank_lt hT
    rwa [Module.finrank_fin_fun] at h
  have hu : LinearIndependent K (finrankAux_2 T) :=
    (Module.finBasisOfFinrankEq K T rfl).linearIndependent.map' T.subtype T.ker_subtype
  obtain ⟨y, hy, hYEq_2, hω, hcoord⟩ := dimDistinct (finrankAux_2 T) hu hk
  refine ⟨y, hy, fun z hz => ?_, ?_⟩
  · have hz' : z = ∑ i, ((Module.finBasisOfFinrankEq K T rfl).repr ⟨z, hz⟩ i) • finrankAux_2 T i := by
      have h := congrArg Subtype.val ((Module.finBasisOfFinrankEq K T rfl).sum_repr ⟨z, hz⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      exact h.symm
    rw [hz', dotProduct_sum]
    simp [dotProduct_smul, hYEq_2]
  · unfold affineHeightDim
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [affineHeightEqLog hy, affineHeightEqLog hω]
    refine div_le_div_of_nonneg_right (Real.log_le_log (mulHeight_pos _) ?_) (Nat.cast_nonneg _)
    refine mulHeightBoundAux_2 hy hω fun v => ciSup_le fun m => ?_
    rcases hcoord m with h | ⟨J, h | h⟩
    · rw [h, map_zero]
      exact Real.iSup_nonneg_of_nonnegHomClass v _
    · rw [h]
      exact Finite.le_ciSup_of_le J le_rfl
    · rw [h, v.map_neg]
      exact Finite.le_ciSup_of_le J le_rfl
end Arithmetic.Roth.Subspace
end
end

/- P.M40311 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open Finset Matrix
/-- 化简后证明和式恒等式。 -/
theorem sumEq_203 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ)
    (t : Fin n → ℂ) (r : Fin n) :
    (M *ᵥ ∑ i, t i • x i) r = ∑ i, t i * (M *ᵥ x i) r := by
  simp [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply]
/-- 分情形证明所需的p存在。 -/
theorem eraseEq_2 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∃ p ∈ S, ∀ t : Fin n → ℂ, (∀ i : Fin n, S.card - 1 ≤ i.val → t i = 0) →
      ‖(M *ᵥ ∑ i, t i • x i) p‖ ≤ ∑ r ∈ S.erase p, ‖(M *ᵥ ∑ i, t i • x i) r‖ := by
  classical
  have hjn : S.card - 1 < n := by
    have h1 := S.card_le_univ
    have h2 := hS.card_pos
    simp only [Fintype.card_fin] at h1
    omega
  let u : S → (Fin (S.card - 1) → ℂ) := fun r l => (M *ᵥ x (Fin.castLE hjn.le l)) r
  have hDepPos_3 : ¬ LinearIndependent ℂ u := by
    intro hli
    have h := hli.fintype_card_le_finrank
    simp only [Fintype.card_coe, Module.finrank_fin_fun] at h
    have h2 := hS.card_pos
    omega
  obtain ⟨c, hc, r₀, hr₀⟩ := Fintype.not_linearIndependent_iff.mp hDepPos_3
  haveI : Nonempty S := hS.to_subtype
  obtain ⟨p, hp⟩ := Finite.exists_max (fun r : S => ‖c r‖)
  let c' : Fin n → ℂ := fun r => if h : r ∈ S then c ⟨r, h⟩ else 0
  have hHnext : c' p = c p := by simp [c', p.2]
  have hcp : c p ≠ 0 := by
    intro h0
    have h := hp r₀
    rw [h0, norm_zero] at h
    exact hr₀ (norm_le_zero_iff.mp h)
  have hmax : ∀ r ∈ S, ‖c' r‖ ≤ ‖c' p‖ := by
    intro r hr
    have h := hp ⟨r, hr⟩
    simpa [c', hr, p.2] using h
  have hinner : ∀ i : Fin n, i.val < S.card - 1 → ∑ r ∈ S, c' r * (M *ᵥ x i) r = 0 := by
    intro i hi
    have h := congrFun hc ⟨i.val, hi⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, u] at h
    rw [← Finset.sum_coe_sort S]
    convert h using 2 with r
    simp [c', r.2]
  refine ⟨p, p.2, fun t ht => ?_⟩
  have hrel : ∑ r ∈ S, c' r * (M *ᵥ ∑ i, t i • x i) r = 0 := by
    simp_rw [sumEq_203, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i.val < S.card - 1
    · calc ∑ r ∈ S, c' r * (t i * (M *ᵥ x i) r) = t i * ∑ r ∈ S, c' r * (M *ᵥ x i) r := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
        _ = 0 := by rw [hinner i hi, mul_zero]
    · simp [ht i (by omega)]
  have hsplit := Finset.add_sum_erase S (fun r => c' r * (M *ᵥ ∑ i, t i • x i) r) p.2
  rw [hrel] at hsplit
  have hneg : c' p * (M *ᵥ ∑ i, t i • x i) p =
      -∑ r ∈ S.erase p, c' r * (M *ᵥ ∑ i, t i • x i) r := by
    linear_combination hsplit
  have key : ‖c' p‖ * ‖(M *ᵥ ∑ i, t i • x i) p‖ ≤
      ‖c' p‖ * ∑ r ∈ S.erase p, ‖(M *ᵥ ∑ i, t i • x i) r‖ := by
    rw [← norm_mul, hneg, norm_neg, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hmax r (Finset.mem_of_mem_erase hr)) (norm_nonneg _)
  exact le_of_mul_le_mul_left key (norm_pos_iff.mpr (by rwa [hHnext]))
/-- 用归纳法证明和式的上界。 -/
theorem sumBound_79 {n : ℕ} (A : Fin n → ℝ) (k : ℕ)
    (hA : ∀ j : Fin n, k ≤ j.val → A j ≤ ∑ i : Fin n, if i.val < j.val then A i else 0)
    (j : Fin n) (hkj : k ≤ j.val) :
    A j ≤ 2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then A i else 0 := by
  have hB : ∀ m, k ≤ m → m ≤ n → (∑ i : Fin n, if i.val < m then A i else 0) ≤
      2 ^ (m - k) * ∑ i : Fin n, if i.val < k then A i else 0 := by
    intro m injRingHom
    induction m, injRingHom using Nat.le_induction with
    | base => intro _; simp
    | succ m injRingHom ih =>
      intro hmn
      have hm : m < n := by omega
      have htermA : ∀ i : Fin n, (if i.val < m + 1 then A i else 0) =
          (if i.val < m then A i else 0) + (if i = ⟨m, hm⟩ then A i else 0) := by
        intro i
        by_cases h1 : i.val < m
        · have h2 : i ≠ ⟨m, hm⟩ := fun h => by subst h; simp at h1
          simp [h1, h2, show i.val < m + 1 by omega]
        · by_cases h3 : i.val = m
          · have h4 : i = ⟨m, hm⟩ := Fin.ext h3
            subst h4
            simp
          · have h2 : i ≠ ⟨m, hm⟩ := fun h => h3 (by rw [h])
            simp [h1, h2, show ¬ i.val < m + 1 by omega]
      have hsplit : (∑ i : Fin n, if i.val < m + 1 then A i else 0) =
          (∑ i : Fin n, if i.val < m then A i else 0) + A ⟨m, hm⟩ := by
        rw [Finset.sum_congr rfl (fun i _ => htermA i), Finset.sum_add_distrib]
        simp
      have h1 : A ⟨m, hm⟩ ≤ ∑ i : Fin n, if i.val < m then A i else 0 := hA ⟨m, hm⟩ injRingHom
      have h2 := ih (by omega)
      rw [hsplit, show m + 1 - k = m - k + 1 by omega, pow_succ]
      nlinarith [h1, h2]
  exact (hA j hkj).trans (hB j.val hkj j.isLt.le)
/-- 用归纳法证明MatrixEquivCond。 -/
theorem eqZeroOrPosEquiv : MatrixEquivCond := by
  intro n M x
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Equiv.refl _, fun _ _ _ j => j.elim0⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  classical
  have hstepA := fun S hS => eraseEq_2 M x S hS
  let f : Finset (Fin n) → Fin n := fun S => if hS : S.Nonempty then (hstepA S hS).choose else 0
  have hf : ∀ S : Finset (Fin n), S.Nonempty → f S ∈ S ∧ ∀ t : Fin n → ℂ,
      (∀ i : Fin n, S.card - 1 ≤ i.val → t i = 0) →
      ‖(M *ᵥ ∑ i, t i • x i) (f S)‖ ≤ ∑ r ∈ S.erase (f S), ‖(M *ᵥ ∑ i, t i • x i) r‖ := by
    intro S hS
    simp only [f, dif_pos hS]
    exact (hstepA S hS).choose_spec
  let g : ℕ → Finset (Fin n) := fun m =>
    Nat.rec (motive := fun _ => Finset (Fin n)) Finset.univ (fun _ T => T.erase (f T)) m
  have hgs : ∀ m, g (m + 1) = (g m).erase (f (g m)) := fun _ => rfl
  have hMultisetEqNatDegreeEqCardRoots : ∀ m, (g m).card = n - m := by
    intro m
    induction m with
    | zero => simp [g]
    | succ m ih =>
      rw [hgs]
      by_cases hNeA : (g m).Nonempty
      · rw [Finset.card_erase_of_mem (hf _ hNeA).1, ih]; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hNeA
        rw [hNeA] at ih ⊢
        simp only [Finset.erase_empty, Finset.card_empty] at ih ⊢
        omega
  have hAntitoneEqAntitoneNatOfSuccLe : Antitone g := antitone_nat_of_succ_le fun m => by
    rw [hgs]; exact Finset.erase_subset _ _
  let π₀ : Fin n → Fin n := fun j => f (g (n - 1 - j.val))
  have hNeA : ∀ j : Fin n, (g (n - 1 - j.val)).Nonempty := by
    intro j; rw [← Finset.card_pos, hMultisetEqNatDegreeEqCardRoots]; omega
  have hmem : ∀ j : Fin n, π₀ j ∈ g (n - 1 - j.val) := fun j => (hf _ (hNeA j)).1
  have hnext : ∀ j : Fin n, g (n - j.val) = (g (n - 1 - j.val)).erase (π₀ j) := by
    intro j
    rw [show n - j.val = (n - 1 - j.val) + 1 by omega]
  have hlt : ∀ i j : Fin n, i.val < j.val → π₀ i ∈ g (n - j.val) := fun i j h =>
    hAntitoneEqAntitoneNatOfSuccLe (show n - j.val ≤ n - 1 - i.val by omega) (hmem i)
  have hinj : Function.Injective π₀ := by
    intro i j hij
    by_contra hij'
    rcases Nat.lt_or_gt_of_ne (fun h => hij' (Fin.ext h)) with h | h
    · have h' := hlt i j h
      rw [hij, hnext j] at h'
      exact (Finset.mem_erase.mp h').1 rfl
    · have h' := hlt j i h
      rw [← hij, hnext i] at h'
      exact (Finset.mem_erase.mp h').1 rfl
  have himage : ∀ j : Fin n,
      (Finset.univ.filter (fun i : Fin n => i.val < j.val)).image π₀ = g (n - j.val) := by
    intro j
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      exact hlt i j (Finset.mem_filter.mp hi).2
    · rw [hMultisetEqNatDegreeEqCardRoots, Finset.card_image_of_injective _ hinj, Fin.card_filter_val_lt]
      omega
  have hsum : ∀ (a : Fin n → ℝ) (j : Fin n),
      ∑ r ∈ g (n - j.val), a r = ∑ i : Fin n, if i.val < j.val then a (π₀ i) else 0 := by
    intro a j
    rw [← himage j, Finset.sum_image hinj.injOn, Finset.sum_filter]
  have mulLeAdd : ∀ (j : Fin n) (t : Fin n → ℂ), (∀ i : Fin n, j.val ≤ i.val → t i = 0) →
      ‖(M *ᵥ ∑ i, t i • x i) (π₀ j)‖ ≤
        ∑ i : Fin n, if i.val < j.val then ‖(M *ᵥ ∑ l, t l • x l) (π₀ i)‖ else 0 := by
    intro j t ht
    have hc : (g (n - 1 - j.val)).card - 1 = j.val := by rw [hMultisetEqNatDegreeEqCardRoots]; omega
    have h : ‖(M *ᵥ ∑ i, t i • x i) (π₀ j)‖ ≤
        ∑ r ∈ (g (n - 1 - j.val)).erase (π₀ j), ‖(M *ᵥ ∑ i, t i • x i) r‖ :=
      (hf _ (hNeA j)).2 t (by rw [hc]; exact ht)
    rw [← hnext j, hsum (fun r => ‖(M *ᵥ ∑ l, t l • x l) r‖) j] at h
    exact h
  refine ⟨Equiv.ofBijective π₀ (Finite.injective_iff_bijective.mp hinj), ?_⟩
  intro k t ht j hkj
  exact sumBound_79 (fun i => ‖(M *ᵥ ∑ l, t l • x l) (π₀ i)‖) k
    (fun j' hj' => mulLeAdd j' t (fun i hi => ht i (by omega))) j hkj
end Arithmetic.Roth.Subspace
end
end

/- P.M29113 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic
/-- 清分母后证明ArithRothCond_11。 -/
theorem oneLeCastCastNonneg : ArithRothCond_11 := by
  intro d ι κ _ _ n s k J₀ Q hk h F _ _ hd J z ρ u g τ γ M hJA hD hz hρ hu hM hMJ
  have k1A : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hk0Aux : (k : ℝ) ≠ 0 := by positivity
  have hc : (0 : ℝ) < 5 * k := by positivity
  have J0A : 0 ≤ J := (Nat.cast_nonneg J₀).trans hJA
  have hkkImpl : k ≤ 5 * k ^ 2 := by nlinarith
  have hJJ : J ≤ 5 * k * J := by nlinarith
  obtain ⟨p, hp, σ, hPDvdM, hkp, hσ, hG⟩ := h F hd (5 * k * J) z ρ u g (fun l => τ l / (5 * k))
    (fun j => γ j / (5 * k)) M (hJA.trans hJJ) (hD.trans hJJ)
    (fun l => ⟨(hz l).1.trans_eq (by field_simp), by rw [div_le_iff₀ hc]; linarith [(hz l).2]⟩)
    (fun i => ⟨(hρ i).1.trans hkkImpl, fun a => ((hρ i).2.1 a).trans hJJ, (hρ i).2.2⟩)
    (fun j hj => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hu j hj
      refine ⟨h₁.trans hkkImpl, by linarith, div_nonneg h₃ hc.le, ?_⟩
      have e₁ : γ j / (5 * k) + 1 / ((5 * k ^ 2 : ℕ) : ℝ) = (γ j + 1 / k) / (5 * k) := by
        push_cast
        field_simp
      have e₂ : (g j : ℝ) * (intHt (Algebra.norm ℤ (z (u j))) / (5 * k * J)) =
          (g j : ℝ) * (intHt (Algebra.norm ℤ (z (u j))) / J) / (5 * k) := by
        rw [mul_comm (5 * (k : ℝ)) J, ← div_div, mul_div_assoc]
      rw [e₁, e₂]
      exact div_le_div_of_nonneg_right h₄ hc.le)
    hM (hMJ.trans (mul_le_mul (Nat.cast_le.2 hkkImpl) hJJ J0A (Nat.cast_nonneg _)))
  exact ⟨p, hp, σ, hPDvdM, hkkImpl.trans_lt hkp, hσ, fun G hG' =>
    hG G (submoduleMatrix.Core.nullBound_2 p _ n hkkImpl hc _ (fun q : ι × Fin d => τ q.1) γ _ s hG')⟩
end Arithmetic.Roth.Subspace
end
end

/- P.M09757 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Polynomial
/-- 用幂运算定义arithmeticRoth_76。 -/
def arithmeticRoth_76 (d : ℕ) : ℕ := d * (2 * 6 ^ d + 1) ^ (d + 1) + 1
/-- 取arithmeticRoth_27为2 * d * arithmeticRoth_76 d。 -/
def arithmeticRoth_27 (d : ℕ) : ℕ := 2 * d * arithmeticRoth_76 d
variable {K : Type} [Field K] [NumberField K]
/-- 改写后证明IsIntegral。 -/
private theorem isIntegralAux_45 (γ : K)
    (h : ∀ v : FinitePlace K, v γ ≤ 1) : IsIntegral ℤ γ := by
  have hvAux : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), v.valuation K γ ≤ 1 := by
    intro v
    have h1 := h (FinitePlace.mk v)
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at h1
    have h2 : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
        (v.valuation K γ) ≤ 1 := by exact_mod_cast h1
    exact (WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).mp h2
  obtain ⟨y, hy⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K γ hvAux
  rw [← hy, ← RingOfIntegers.coe_eq_algebraMap]
  exact RingOfIntegers.isIntegral_coe y
/-- 化简后证明和式的上界。 -/
private theorem finiteNormCons_6 (v : FinitePlace K) (γ : K) :
    v γ ≤ finiteNorm v (Fin.cons 1 ![γ] : Fin (1 + 1) → K) := by
  unfold finiteNorm
  exact le_ciSup_of_le (Set.finite_range _).bddAbove 1 (by simp)
/-- 改写后证明和式的上界。 -/
private theorem finiteNormCons_8 (v : FinitePlace K) (γ : K) :
    finiteNorm v (Fin.cons 1 ![γ] : Fin (1 + 1) → K) ≤ relativeLogHeight (Fin.cons 1 ![γ] : Fin (1 + 1) → K) := by
  classical
  have hs := finitePlaceFiniteNorm_3 (F := K) ![γ]
  have hfin : finiteNorm v (Fin.cons 1 ![γ] : Fin (1 + 1) → K) ≤
      ∏ᶠ u : FinitePlace K, finiteNorm u (Fin.cons 1 ![γ] : Fin (1 + 1) → K) := by
    rw [finprod_eq_prod_of_mulSupport_toFinset_subset _ hs (Finset.subset_insert v hs.toFinset),
      ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self v _)]
    exact le_mul_of_one_le_right (zero_le_one.trans (finiteNormCons v ![γ]))
      (Finset.one_le_prod₀ fun u _ => finiteNormCons u ![γ])
  have hinf : 1 ≤ ∏ w : InfinitePlace K, infiniteNorm w (Fin.cons 1 ![γ] : Fin (1 + 1) → K) ^ w.mult :=
    Finset.one_le_prod₀ fun w _ => one_le_pow₀ (infiniteNormCons w ![γ])
  unfold relativeLogHeight
  exact hfin.trans (le_mul_of_one_le_left
    (zero_le_one.trans ((finiteNormCons v ![γ]).trans hfin)) hinf)
/-- 以求和定义piFinsetIcc_12。 -/
private def piFinsetIcc_12 (d C : ℕ) : Finset ℤ[X] :=
  (Fintype.piFinset fun _ : Fin (d + 1) => Finset.Icc (-(C : ℤ)) C).image
    fun c => ∑ i : Fin (d + 1), monomial (i : ℕ) (c i)
/-- 由整数约束推出基数的上界。 -/
private theorem cardLePow_78 (d C : ℕ) :
    (piFinsetIcc_12 d C).card ≤ (2 * C + 1) ^ (d + 1) := by
  unfold piFinsetIcc_12
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega
/-- 由定义得p.natDegree的上界。 -/
private theorem natDegreeLeD_14 {d C : ℕ} {p : ℤ[X]} (hp : p ∈ piFinsetIcc_12 d C) :
    p.natDegree ≤ d := by
  unfold piFinsetIcc_12 at hp
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hp
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans ?_
  exact Nat.lt_succ_iff.mp i.isLt
/-- 改写后证明属于piFinsetIcc_12。 -/
private theorem pMembership_24 {d C : ℕ} (p : ℤ[X]) (hdegAux : p.natDegree ≤ d)
    (hc : ∀ i, |p.coeff i| ≤ C) : p ∈ piFinsetIcc_12 d C := by
  unfold piFinsetIcc_12
  refine Finset.mem_image.mpr ⟨fun i => p.coeff i, ?_, ?_⟩
  · simp only [Fintype.mem_piFinset, Finset.mem_Icc]
    exact fun i => abs_le.mp (hc i)
  · rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (p.coeff i)) (d + 1)]
    exact (p.as_sum_range' (d + 1) (Nat.lt_succ_of_le hdegAux)).symm
open scoped Classical in
/-- 逐点定义biUnionAlgebraMap。 -/
private def biUnionAlgebraMap (K : Type) [Field K] (d C : ℕ) : Finset K :=
  (piFinsetIcc_12 d C).biUnion fun p => (p.map (algebraMap ℤ K)).roots.toFinset
/-- 改写后证明基数的上界。 -/
private theorem cardLePow_80 (d C : ℕ) :
    (biUnionAlgebraMap K d C).card ≤ (2 * C + 1) ^ (d + 1) * d := by
  classical
  unfold biUnionAlgebraMap
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ d fun p hp => ?_).trans ?_)
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (natDegree_map_le.trans (natDegreeLeD_14 hp)))
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (cardLePow_78 d C)
/-- 借助单调性证明属于biUnionAlgebraMap。 -/
private theorem xMemFinrank {x : K} (hx : IsIntegral ℤ x) (hφ : ∀ φ : K →+* ℂ, ‖φ x‖ ≤ 3) :
    x ∈ biUnionAlgebraMap K (Module.finrank ℚ K) (6 ^ Module.finrank ℚ K) := by
  classical
  have hminAux := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx
  refine Finset.mem_biUnion.mpr ⟨minpoly ℤ x, pMembership_24 _ ?_ ?_, ?_⟩
  · rw [← (minpoly.monic hx).natDegree_map (algebraMap ℤ ℚ), ← hminAux]
    exact minpoly.natDegree_le x
  · intro i
    have hb := Embeddings.coeff_bdd_of_norm_le (A := ℂ) hφ i
    rw [hminAux, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs] at hb
    have h3 : max (3 : ℝ) 1 = 3 := by norm_num
    rw [h3] at hb
    have hch : (((Module.finrank ℚ K).choose (Module.finrank ℚ K / 2) : ℕ) : ℝ) ≤
        2 ^ Module.finrank ℚ K := by
      exact_mod_cast Nat.choose_le_two_pow _ _
    have hr : |((minpoly ℤ x).coeff i : ℝ)| ≤ ((6 ^ Module.finrank ℚ K : ℕ) : ℝ) := by
      calc |((minpoly ℤ x).coeff i : ℝ)|
          ≤ 3 ^ Module.finrank ℚ K * ((Module.finrank ℚ K).choose (Module.finrank ℚ K / 2) : ℝ) :=
            hb
        _ ≤ 3 ^ Module.finrank ℚ K * 2 ^ Module.finrank ℚ K := by gcongr
        _ = ((6 ^ Module.finrank ℚ K : ℕ) : ℝ) := by push_cast; rw [← mul_pow]; norm_num
    rw [← Int.cast_abs] at hr
    exact_mod_cast hr
  · rw [Multiset.mem_toFinset]
    refine (mem_roots ((minpoly.monic hx).map (algebraMap ℤ K)).ne_zero).mpr ?_
    rw [IsRoot.def, eval_map, ← aeval_def]
    exact minpoly.aeval ℤ x
/-- 改写后证明幂为一。 -/
private theorem powEqOne_30 {γ : K} (h0 : γ ≠ 0) {a b : ℕ} (hab : a < b)
    (h : γ ^ a = γ ^ b) : γ ^ (b - a) = 1 := by
  have h1 : γ ^ a * γ ^ (b - a) = γ ^ a * 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hab.le, mul_one, h]
  exact mul_left_cancel₀ (pow_ne_zero _ h0) h1
/-- 用反证法证明arithmeticRoth_27。 -/
theorem finrankCastPos_3 : NumFieldFinrankCond_65 arithmeticRoth_27 := by
  classical
  intro K _ _ d hd γ hValueNonneg_24 oneLeExpExp
  subst hd
  have hDPos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have listHeightLog : 0 ≤ formHeight ![γ] := formHeightNonneg _
  have hE : (Module.finrank ℚ K : ℝ) * formHeight ![γ] =
      Real.log (relativeLogHeight (Fin.cons 1 ![γ] : Fin (1 + 1) → K)) := by
    unfold formHeight affHt
    rw [mul_div_cancel₀ _ hDPos.ne']
  have hN1 : (1 : ℝ) ≤ (arithmeticRoth_76 (Module.finrank ℚ K) : ℝ) := by
    unfold arithmeticRoth_76; exact_mod_cast Nat.le_add_left 1 _
  have hC : (arithmeticRoth_27 (Module.finrank ℚ K) : ℝ) * formHeight ![γ] =
      2 * ((arithmeticRoth_76 (Module.finrank ℚ K) : ℝ) * ((Module.finrank ℚ K : ℝ) * formHeight ![γ])) := by
    unfold arithmeticRoth_27; push_cast; ring
  by_cases hint : ∀ v : FinitePlace K, v γ ≤ 1
  ·
    have hIsLtEq := isIntegralAux_45 γ hint
    by_contra hlt
    push Not at hlt
    have hFinrankEqMulNonneg_3 : 0 ≤ (Module.finrank ℚ K : ℝ) * formHeight ![γ] := mul_nonneg hDPos.le listHeightLog
    have finsuppSingle_53 : (arithmeticRoth_76 (Module.finrank ℚ K) : ℝ) * ((Module.finrank ℚ K : ℝ) * formHeight ![γ])
        ≤ 1 := by
      have := mul_nonneg (zero_le_one.trans hN1) hFinrankEqMulNonneg_3
      linarith
    have hpowA : ∀ k : Fin (arithmeticRoth_76 (Module.finrank ℚ K)), ∀ φ : K →+* ℂ,
        ‖φ (γ ^ ((k : ℕ) + 1))‖ ≤ 3 := by
      intro k φ
      have h1 := consFinrank K φ γ
      have hk : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ (arithmeticRoth_76 (Module.finrank ℚ K) : ℝ) := by
        exact_mod_cast k.isLt
      rw [map_pow, norm_pow]
      calc ‖φ γ‖ ^ ((k : ℕ) + 1)
          ≤ Real.exp ((Module.finrank ℚ K : ℝ) * formHeight ![γ]) ^ ((k : ℕ) + 1) :=
            pow_le_pow_left₀ (norm_nonneg _) ((le_max_right _ _).trans h1) _
        _ = Real.exp ((((k : ℕ) + 1 : ℕ) : ℝ) * ((Module.finrank ℚ K : ℝ) * formHeight ![γ])) := by
            rw [← Real.exp_nat_mul] <;> congr 1 <;> push_cast <;> ring
        _ ≤ Real.exp 1 := by
            refine Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hk hFinrankEqMulNonneg_3).trans finsuppSingle_53)
        _ ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hinj : Function.Injective
        fun k : Fin (arithmeticRoth_76 (Module.finrank ℚ K)) => γ ^ ((k : ℕ) + 1) := by
      intro a b hab
      simp only at hab
      by_contra hNeA
      have hne' : (a : ℕ) ≠ b := fun h => hNeA (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hab' | hab'
      · exact oneLeExpExp _ (by omega) (powEqOne_30 hValueNonneg_24 (by omega) hab)
      · exact oneLeExpExp _ (by omega) (powEqOne_30 hValueNonneg_24 (by omega) hab.symm)
    have hcard : arithmeticRoth_76 (Module.finrank ℚ K) ≤
        (biUnionAlgebraMap K (Module.finrank ℚ K) (6 ^ Module.finrank ℚ K)).card := by
      have := Finset.card_le_card_of_injOn (s := Finset.univ)
        (fun k : Fin (arithmeticRoth_76 (Module.finrank ℚ K)) => γ ^ ((k : ℕ) + 1))
        (fun k _ => xMemFinrank (hIsLtEq.pow _) (hpowA k)) hinj.injOn
      simpa using this
    have hle := cardLePow_80 (K := K) (Module.finrank ℚ K) (6 ^ Module.finrank ℚ K)
    unfold arithmeticRoth_76 at hcard
    rw [Nat.mul_comm] at hle
    omega
  ·
    push Not at hint
    obtain ⟨v, hvAux⟩ := hint
    have h2 : (2 : ℝ) ≤ v γ := by
      rw [← FinitePlace.norm_embedding_eq v γ] at hvAux ⊢
      exact FinitePlace.two_le_norm_of_one_lt_norm K _ hvAux
    have hR : (2 : ℝ) ≤ relativeLogHeight (Fin.cons 1 ![γ] : Fin (1 + 1) → K) :=
      h2.trans ((finiteNormCons_6 v γ).trans (finiteNormCons_8 v γ))
    have diffExp : Real.log 2 ≤ (Module.finrank ℚ K : ℝ) * formHeight ![γ] := by
      rw [hE]
      exact Real.log_le_log (by norm_num) hR
    have hFinrankEqMulNonneg_3 : 0 ≤ (Module.finrank ℚ K : ℝ) * formHeight ![γ] := mul_nonneg hDPos.le listHeightLog
    have hm := mul_le_mul_of_nonneg_right hN1 hFinrankEqMulNonneg_3
    rw [hC]
    linarith [Real.log_two_gt_d9]
end Arithmetic.Roth.Subspace
end
end

/- P.M22588 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 要求Computable。 -/
def ComputableCond_111 : Prop :=
  ∀ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => maxAux_31 (fun n R d t => A (n, R, d, t)) p.1 p.2.1 p.2.2
/-- 要求Computable。 -/
def ComputableCond_110 : Prop :=
  ∀ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => arithmeticRoth_47 (fun n R d t => A (n, R, d, t)) p.1 p.2.1 p.2.2
/-- 要求Computable。 -/
def ComputableCond_120 : Prop :=
  ∀ A : ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => arithmeticRoth_48 (fun n d t => A (n, d, t)) p.1 p.2.1 p.2.2
/-- 要求Computable。 -/
def ComputableCond_117 : Prop :=
  ∀ A : ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => kappa40 (fun n d t => A (n, d, t)) p.1 p.2.1 p.2.2
/-- 要求Computable等条件同时成立。 -/
def ComputableCond_112 : Prop :=
  ∀ A : ℕ × ℕ × ℕ → ℕ, Computable A →
    (Computable fun p : ℕ × ℕ => arithmeticRoth_46 (fun n d t => A (n, d, t)) p.1 p.2) ∧
      Computable fun n : ℕ => arithmeticRoth_49 (fun n d t => A (n, d, t)) n
/-- 要求Computable。 -/
def AlgebraMapComputableCond : Prop :=
  ∀ (A : ℕ × ℕ × ℕ → ℕ) (algMapA : ℕ → ℕ), Computable A → Computable algMapA →
    Computable fun p : ℕ × ℕ × ℕ => algebraMapAux_16 (fun n d t => A (n, d, t)) algMapA p.1 p.2.1 p.2.2
/-- 要求该结论。 -/
def ComputableCondCond_27 : Prop := ∀ A : ℕ → ℕ → ℕ → ℕ, ManyTermAbcWith A → NumFieldFinrankCond_163 A
end Arithmetic.Roth.Subspace
end
end

/- P.M11102 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Height
/-- 逐点验证和式的上界。 -/
theorem formHeightBound_10 {F : Type} [Field F] [NumberField F] {n : ℕ} (α : Fin n → F) :
    formHeight (Fin.cons 1 α : Fin (n + 1) → F) ≤ formHeight α := by
  set u : Fin (n + 1) → F := Fin.cons 1 α with hu
  set a : Fin (n + 1 + 1) → F := Fin.cons 1 u with ha
  have hcomp : a = u ∘ (Fin.cons 0 id : Fin (n + 1 + 1) → Fin (n + 1)) := by
    funext k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simp [ha, hu]
    · simp [ha]
  have hne1 : a ≠ 0 := fun h ↦ by simpa [ha] using congrFun h 0
  have hne2 : u ≠ 0 := fun h ↦ by simpa [hu] using congrFun h 0
  have e1 : relativeLogHeight a = mulHeight a := by
    rw [NumberField.mulHeight_eq hne1]
    rfl
  have e2 : relativeLogHeight u = mulHeight u := by
    rw [NumberField.mulHeight_eq hne2]
    rfl
  have hle : mulHeight a ≤ mulHeight u := by
    rw [hcomp]
    exact mulHeight_comp_le _ u
  show Real.log (relativeLogHeight a) / (Module.finrank ℚ F : ℝ) ≤ Real.log (relativeLogHeight u) / (Module.finrank ℚ F : ℝ)
  rw [e1, e2]
  exact div_le_div_of_nonneg_right (Real.log_le_log (mulHeight_pos a) hle) (Nat.cast_nonneg _)
/-- 逐点验证该结论。 -/
theorem consLinearIndependentIff : NumFieldLinearIndependent_4 := by
  intro F _ _ n α σ hα q hq y hy hyx
  set u : Fin (n + 1) → F := Fin.cons 1 α with hu
  set γ : F := ∑ j, u j * (y j : F) with hγ
  have hValueNonneg_24 : γ ≠ 0 := by
    intro h
    apply hy
    funext j
    have h0 := Fintype.linearIndependent_iff.mp hα (fun j ↦ (y j : ℚ)) ?_ j
    · simpa using h0
    · calc ∑ j, (y j : ℚ) • u j = γ :=
            Finset.sum_congr rfl fun j _ ↦ by rw [Rat.smul_def, Rat.cast_intCast, mul_comm]
        _ = 0 := h
  have e0 : consRound σ α q 0 = q := rfl
  have mvPolySubring : ∀ i : Fin n, consRound σ α q i.succ = round ((q : ℝ) * σ (α i)) := fun i ↦ rfl
  have hyx' : (y 0 : ℝ) * q + ∑ i : Fin n, (y i.succ : ℝ) * (round ((q : ℝ) * σ (α i)) : ℝ) = 0 := by
    have h := congrArg (Int.cast : ℤ → ℝ) hyx
    rw [dotProduct, Fin.sum_univ_succ, e0] at h
    simp only [mvPolySubring] at h
    push_cast at h
    exact h
  have hs : σ γ = (y 0 : ℝ) + ∑ i : Fin n, σ (α i) * (y i.succ : ℝ) := by
    rw [hγ, map_sum, Fin.sum_univ_succ]
    simp [hu]
  have hMulLeMulEq_4 : (q : ℝ) * σ γ =
      ∑ i : Fin n, (y i.succ : ℝ) * ((q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i))) := by
    have h1 : ∑ i : Fin n, (y i.succ : ℝ) * ((q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i))) =
        ∑ i : Fin n, (q : ℝ) * (σ (α i) * (y i.succ : ℝ)) -
          ∑ i : Fin n, (y i.succ : ℝ) * (round ((q : ℝ) * σ (α i)) : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hs, mul_add, Finset.mul_sum, h1]
    linear_combination hyx'
  have hyBAux : ∀ j, |(y j : ℝ)| ≤ arithmeticRoth_4 y := fun j ↦ Finite.le_ciSup_of_le j le_rfl
  have hS1 : 1 ≤ arithmeticRoth_4 y := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
    have h1 : (1 : ℝ) ≤ |(y j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    exact h1.trans (hyBAux j)
  have hbound : |(q : ℝ)| * |σ γ| ≤ ((n : ℝ) + 1) * arithmeticRoth_4 y := by
    rw [← abs_mul, hMulLeMulEq_4]
    calc |∑ i : Fin n, (y i.succ : ℝ) * ((q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i)))|
        ≤ ∑ i : Fin n, |(y i.succ : ℝ) * ((q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, arithmeticRoth_4 y * 1 := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (hyBAux _) ((abs_sub_round _).trans (by norm_num)) (abs_nonneg _)
            (by linarith)
      _ = (n : ℝ) * arithmeticRoth_4 y := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ ≤ ((n : ℝ) + 1) * arithmeticRoth_4 y := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hL := consInfinitePlace F (Complex.ofRealHom.comp σ) γ hValueNonneg_24
  have hnorm : ‖(Complex.ofRealHom.comp σ) γ‖ = |σ γ| := by
    rw [RingHom.comp_apply, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm] at hL
  have hH : formHeight ![γ] ≤ formHeight α + Real.log (((n : ℝ) + 1) * arithmeticRoth_4 y) := by
    have h1 := finrankCastPos_5 F (n + 1) u y hy
    have h2 := formHeightBound_10 α
    rw [← hγ] at h1
    rw [← hu] at h2
    push_cast at h1
    linarith
  have hd : (0 : ℝ) ≤ Module.finrank ℚ F := Nat.cast_nonneg _
  have hq1Aux : 0 < |(q : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hq)
  have hLtOfLtOfLeEq_11 : 0 < |σ γ| := lt_of_lt_of_le (Real.exp_pos _) hL
  have hLogEq_11 : -((Module.finrank ℚ F : ℝ) * formHeight ![γ]) ≤ Real.log |σ γ| := by
    have h := Real.log_le_log (Real.exp_pos _) hL
    rwa [Real.log_exp] at h
  have hLogBound_43 : Real.log |(q : ℝ)| + Real.log |σ γ| ≤ Real.log ((n : ℝ) + 1) + Real.log (arithmeticRoth_4 y) := by
    rw [← Real.log_mul hq1Aux.ne' hLtOfLtOfLeEq_11.ne', ← Real.log_mul (by positivity) (by linarith)]
    exact Real.log_le_log (mul_pos hq1Aux hLtOfLtOfLeEq_11) hbound
  have h := mul_le_mul_of_nonneg_left hH hd
  linarith
end Arithmetic.Roth.Subspace
end
end

/- P.M66946 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Height AdmissibleAbsValues
/-- 改写后证明乘积非零。 -/
theorem mulNeZero_12 {F : Type} [Field F] [CharZero F] {n : ℕ} {α : Fin n → F}
    (hα : LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F)) {q : ℤ} (hq : q ≠ 0) (p : ℤ)
    (i : Fin n) : (q : F) * α i - p ≠ 0 := by
  intro h
  have h2 := Fintype.linearIndependent_iff.mp hα
    (Fin.cons (-(p : ℚ)) (Pi.single i (q : ℚ))) ?_ i.succ
  · exact hq (by simpa using h2)
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Rat.smul_def, Rat.cast_neg, Rat.cast_intCast,
      mul_one]
    linear_combination h
/-- 由线性关系推出乘积的上界。 -/
theorem formHeightBound_6 {F : Type} [Field F] [NumberField F] {n : ℕ}
    (α : Fin n → F) (σ : F →+* ℝ) {q : ℤ} (hq : q ≠ 0) (i : Fin n) :
    formHeight ![(q : F) * α i - (consRound σ α q i.succ : F)] ≤
      formHeight α + Real.log (2 * arithmeticRoth_4 (consRound σ α q)) := by
  set x := consRound σ α q with hx
  set β : F := (q : F) * α i - (x i.succ : F) with hβ
  have hxB : ∀ j, |(x j : ℝ)| ≤ arithmeticRoth_4 x := fun j ↦ Finite.le_ciSup_of_le j le_rfl
  have hx0 : x 0 = q := rfl
  have hB : 1 ≤ arithmeticRoth_4 x := by
    have h1 : (1 : ℝ) ≤ |(x 0 : ℝ)| := by
      rw [hx0]
      exact_mod_cast Int.one_le_abs hq
    exact h1.trans (hxB 0)
  set u : Fin (n + 1) → F := Fin.cons 1 α with hu
  set a : Fin (1 + 1) → F := Fin.cons 1 ![β] with ha
  have hle : mulHeight a ≤ (2 * arithmeticRoth_4 x) ^ totalWeight F * mulHeight u := by
    refine mulHeightLeTotalWeight_5 u a ![1, -x i.succ] ![0, q] ![0, 0] ![0, i.succ] (arithmeticRoth_4 x) hB
      (fun k ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_)
    · fin_cases k
      · simpa using hB
      · simpa using hxB i.succ
    · fin_cases k
      · simpa using zero_le_one.trans hB
      · simpa [hx0] using hxB 0
    · fin_cases k
      · simp [ha, hu]
      · simp [ha, hu, hβ]
        try ring
  have hne1 : a ≠ 0 := fun h ↦ by simpa [ha] using congrFun h 0
  have hne2 : u ≠ 0 := fun h ↦ by simpa [hu] using congrFun h 0
  have e1 : relativeLogHeight a = mulHeight a := by
    rw [NumberField.mulHeight_eq hne1]
    rfl
  have e2 : relativeLogHeight u = mulHeight u := by
    rw [NumberField.mulHeight_eq hne2]
    rfl
  have hd : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  have htwAux : (totalWeight F : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h2B : (0 : ℝ) < 2 * arithmeticRoth_4 x := by linarith
  have diffExp : Real.log (mulHeight a) ≤
      (Module.finrank ℚ F : ℝ) * Real.log (2 * arithmeticRoth_4 x) + Real.log (mulHeight u) := by
    rw [← htwAux, ← Real.log_pow, ← Real.log_mul (pow_pos h2B _).ne' (mulHeight_pos u).ne']
    exact Real.log_le_log (mulHeight_pos a) hle
  show Real.log (relativeLogHeight a) / (Module.finrank ℚ F : ℝ) ≤
    Real.log (relativeLogHeight u) / (Module.finrank ℚ F : ℝ) + Real.log (2 * arithmeticRoth_4 x)
  rw [e1, e2, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith
/-- 由线性关系推出该结论。 -/
theorem consRoundSucc : NumFieldLinearIndependent_5 := by
  intro F _ _ n α σ hα q hq i
  have hβ := mulNeZero_12 hα hq (consRound σ α q i.succ) i
  have hL := consInfinitePlace F (Complex.ofRealHom.comp σ) _ hβ
  have hH := formHeightBound_6 α σ hq i
  have hRootDistinct : σ ((q : F) * α i - (consRound σ α q i.succ : F)) =
      (q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i)) := by
    simp [consRound]
  have hσ : ‖(Complex.ofRealHom.comp σ) ((q : F) * α i - (consRound σ α q i.succ : F))‖ =
      roundAux (q * σ (α i)) := by
    rw [roundAux, RingHom.comp_apply, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs,
      hRootDistinct]
  rw [hσ] at hL
  refine le_trans (Real.exp_le_exp.mpr ?_) hL
  have hd : (0 : ℝ) ≤ Module.finrank ℚ F := Nat.cast_nonneg _
  have h := mul_le_mul_of_nonneg_left hH hd
  linarith
end Arithmetic.Roth.Subspace
end
end
