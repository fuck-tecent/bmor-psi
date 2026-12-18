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

/- P.M37960 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace.CastNonneg
open Matrix
variable {A : Type} [Field A] {n : ℕ}
/-- 要求和式的上界。 -/
def NumFieldMatrixCond_12 (v : AbsoluteValue A ℝ) (κ : ℕ → ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : ι → A) (c : ℝ), 0 ≤ c → (∀ i, v (f i) ≤ c) →
    v (∑ i, f i) ≤ κ (Fintype.card ι) * c
/-- 逐步推得该结论。 -/
theorem absoluteValueSumLeGt (v : AbsoluteValue A ℝ) : NumFieldMatrixCond_12 v (fun m => (m : ℝ)) := by
  intro ι _ f c _ hf
  calc v (∑ i, f i) ≤ ∑ i, v (f i) := AbsoluteValue.sum_le v _ _
    _ ≤ ∑ _i : ι, c := Finset.sum_le_sum fun i _ => hf i
    _ = _ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
/-- 改写后证明该结论。 -/
theorem oneMulSumInductionGt (v : AbsoluteValue A ℝ) (hvAux : ∀ p q : A, v (p + q) ≤ max (v p) (v q)) :
    NumFieldMatrixCond_12 v (fun _ => 1) := by
  intro ι _ f c hc hf
  rw [one_mul]
  exact Finset.sum_induction f (fun x => v x ≤ c)
    (fun p q hp hq => (hvAux p q).trans (max_le hp hq)) (by simp [hc]) fun i _ => hf i
/-- 化简后证明乘积恒等式。 -/
theorem equivEq_22 (v : AbsoluteValue A ℝ) {s : ℕ} (σ : Equiv.Perm (Fin s)) (x : A) :
    v (((Equiv.Perm.sign σ : ℤ) : A) * x) = v x := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
/-- 逐步推得P.det的上界。 -/
theorem detLeFactorial {κ : ℕ → ℝ} {v : AbsoluteValue A ℝ} (hvAux : NumFieldMatrixCond_12 v κ) {s : ℕ}
    (P : Matrix (Fin s) (Fin s) A) (α β : Fin s → ℝ) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hP : ∀ i j, v (P i j) ≤ α i * β j) :
    v P.det ≤ κ s.factorial * ((∏ i, α i) * ∏ j, β j) := by
  rw [Matrix.det_apply']
  have h := hvAux (Equiv.Perm (Fin s))
    (fun σ => ((Equiv.Perm.sign σ : ℤ) : A) * ∏ i, P (σ i) i) ((∏ i, α i) * ∏ j, β j)
    (mul_nonneg (Finset.prod_nonneg fun i _ => hα i) (Finset.prod_nonneg fun j _ => hβ j))
    (fun σ => by
      rw [equivEq_22, map_prod]
      calc ∏ i, v (P (σ i) i) ≤ ∏ i, (α (σ i) * β i) :=
            Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => hP (σ i) i
        _ = (∏ i, α i) * ∏ j, β j := by
            rw [Finset.prod_mul_distrib, Equiv.prod_comp σ α])
  simpa [Fintype.card_perm, Fintype.card_fin] using h
/-- 清分母后证明adjugate的上界。 -/
theorem adjugateLeFactorial_2 {κ : ℕ → ℝ} {v : AbsoluteValue A ℝ} (hvAux : NumFieldMatrixCond_12 v κ) {s : ℕ}
    (G : Matrix (Fin s) (Fin s) A) (α β : Fin s → ℝ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hG : ∀ i j, v (G i j) ≤ α i * β j) (i j : Fin s) :
    v (adjugate G i j) ≤ (κ s.factorial * ((∏ r, α r) * ∏ c, β c)) * ((β i)⁻¹ * (α j)⁻¹) := by
  classical
  rw [adjugate_apply]
  have h := detLeFactorial hvAux (G.updateRow j (Pi.single i 1)) (Function.update α j (β i)⁻¹) β
    (fun r => by
      rcases eq_or_ne r j with rfl | hr
      · simp [(hβ i).le]
      · simp [hr, (hα r).le])
    (fun c => (hβ c).le) (fun r c => by
      rcases eq_or_ne r j with rfl | hr
      · rcases eq_or_ne c i with rfl | hc
        · simp [(hβ c).ne']
        · simp [hc]
          exact mul_nonneg (inv_nonneg.mpr (hβ i).le) (hβ c).le
      · simpa [hr] using hG r c)
  refine h.trans (le_of_eq ?_)
  rw [Finset.prod_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase,
    ← Finset.prod_erase_mul Finset.univ α (Finset.mem_univ j)]
  have hAEStronglyMeasurableEq := (hα j).ne'
  field_simp <;> ring
/-- 整理多项式得matrixAux_120的上界。 -/
theorem matrixLeFactorial_2 {κ : ℕ → ℝ} {v : AbsoluteValue A ℝ} (hvAux : NumFieldMatrixCond_12 v κ)
    (hκ : ∀ m, 0 ≤ κ m) (G : Matrix (Fin n) (Fin n) A) (α β : Fin n → ℝ) (hα : ∀ i, 0 < α i)
    (hβ : ∀ j, 0 < β j) (hG : ∀ i j, v (G i j) ≤ α i * β j) (k : ℕ) (I J : Fin (n.choose k)) :
    v (matrixAux_120 k (adjugate G) I J) ≤
      κ k.factorial * (κ n.factorial * ((∏ r, α r) * ∏ c, β c)) ^ k *
        ((∏ a, β (cardFin n k I a))⁻¹ * (∏ b, α (cardFin n k J b))⁻¹) := by
  have hE0 : 0 ≤ κ n.factorial * ((∏ r, α r) * ∏ c, β c) :=
    mul_nonneg (hκ _) (mul_nonneg (Finset.prod_nonneg fun r _ => (hα r).le)
      (Finset.prod_nonneg fun c _ => (hβ c).le))
  have h := detLeFactorial hvAux ((adjugate G).submatrix (cardFin n k I) (cardFin n k J))
    (fun a => (κ n.factorial * ((∏ r, α r) * ∏ c, β c)) * (β (cardFin n k I a))⁻¹)
    (fun b => (α (cardFin n k J b))⁻¹)
    (fun a => mul_nonneg hE0 (inv_nonneg.mpr (hβ _).le)) (fun b => inv_nonneg.mpr (hα _).le)
    (fun a b => by
      have := adjugateLeFactorial_2 hvAux G α β hα hβ hG (cardFin n k I a) (cardFin n k J b)
      simp only [submatrix_apply]
      exact this.trans (le_of_eq (by ring)))
  refine h.trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_inv_distrib, Finset.prod_inv_distrib]
  ring
/-- 用外延性验证matrixAux_120恒等式。 -/
theorem matrixEq_549 {R : Type} [CommRing R] (k : ℕ) (c : R) (M : Matrix (Fin n) (Fin n) R) :
    matrixAux_120 k (c • M) = c ^ k • matrixAux_120 k M := by
  ext I J
  simp [matrixAux_120, Matrix.submatrix_smul, Matrix.det_smul, Fintype.card_fin]
/-- 改写后证明幂恒等式。 -/
theorem detEqMatrix_5 (k : ℕ) (B X : Matrix (Fin n) (Fin n) A) :
    B.det ^ k • matrixAux_120 k (adjugate X) = matrixAux_120 k (adjugate (B * X)) * matrixAux_120 k B := by
  rw [← (matrixEq_99 A n k (adjugate (B * X)) B).1, adjugate_mul_distrib, Matrix.mul_assoc,
    adjugate_mul, Matrix.mul_smul, Matrix.mul_one, matrixEq_549]
/-- 改写后证明乘积恒等式。 -/
theorem matrixEqDet_6 (k : ℕ) (X : Matrix (Fin n) (Fin n) A) :
    matrixAux_120 k X * matrixAux_120 k (adjugate X) = X.det ^ k • (1 : Matrix _ _ A) := by
  rw [← (matrixEq_99 A n k X (adjugate X)).1, mul_adjugate, matrixEq_549,
    (matrixEq_99 A n k X X).2.1]
/-- 改写后证明乘积恒等式。 -/
theorem matrixEqDet_23 (k : ℕ) (X : Matrix (Fin n) (Fin n) A) :
    matrixAux_120 k (adjugate X) * matrixAux_120 k X = X.det ^ k • (1 : Matrix _ _ A) := by
  rw [← (matrixEq_99 A n k (adjugate X) X).1, adjugate_mul, matrixEq_549,
    (matrixEq_99 A n k X X).2.1]
/-- 化简后证明两项为零。 -/
theorem yEqZero_5 {k : ℕ} {X : Matrix (Fin n) (Fin n) A} (hX : X.det ≠ 0)
    {y : Fin (n.choose k) → A} (hy : matrixAux_120 k X *ᵥ y = 0) : y = 0 := by
  have h := congrArg (fun z => matrixAux_120 k (adjugate X) *ᵥ z) hy
  simp only [Matrix.mulVec_mulVec, matrixEqDet_23, Matrix.mulVec_zero,
    Matrix.smul_mulVec, Matrix.one_mulVec] at h
  exact (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ hX)
/-- 改写后证明matrixAux_120恒等式。 -/
theorem matrixEqDim {R : ℕ} (L : Fin R → Fin n → A) (f : Fin n → Fin R) (k : ℕ)
    (ω : Fin (n.choose k) → A) (J : Fin (n.choose k)) :
    (matrixAux_120 k (Matrix.of fun i j => L (f i) j) *ᵥ ω) J =
      dimAux_6 L (fun a => f (cardFin n k J a)) ⬝ᵥ ω := by
  simp only [mulVec, dotProduct, matrixAux_120, dimAux_6, dim4]
  refine Finset.sum_congr rfl fun I _ => ?_
  congr 1
  rw [← Matrix.det_transpose]
  rfl
/-- 由Finset.univ.map构造该量。 -/
def explicitConstantsForm_2 (n k : ℕ) (hk : k ≤ n) : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hk)
/-- 用外延性验证属于hk。 -/
theorem iffMemMapMemUniv {k : ℕ} {hk : k ≤ n} {i : Fin n} : i ∈ explicitConstantsForm_2 n k hk ↔ i.val < k := by
  simp only [explicitConstantsForm_2, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · intro h
    exact ⟨⟨i.val, h⟩, Fin.ext (by simp)⟩
/-- 化简后证明基数恒等式。 -/
theorem cardEqK_4 {k : ℕ} (hk : k ≤ n) : (explicitConstantsForm_2 n k hk).card = k := by
  simp [explicitConstantsForm_2]
/-- 组合各分量定义cardAux_38。 -/
def cardAux_38 (n k : ℕ) (hk : k ≤ n) : Fin (n.choose k) :=
  cardAux_11 n k ⟨explicitConstantsForm_2 n k hk, cardEqK_4 hk⟩
/-- 化简后证明cardFin恒等式。 -/
theorem cardEqOrderEmbOfFin {k : ℕ} (s : cardAux_27 n k) :
    cardFin n k (cardAux_11 n k s) = s.1.orderEmbOfFin s.2 := by
  simp [cardFin]
/-- 由orderEmbOfFin推出StrictMono。 -/
theorem strictMonoAux_2 {k : ℕ} (I : Fin (n.choose k)) : StrictMono (cardFin n k I) :=
  (Finset.orderEmbOfFin _ _).strictMono
/-- 改写后证明cardFin恒等式。 -/
theorem cardEqCastLE {k : ℕ} (hk : k ≤ n) : cardFin n k (cardAux_38 n k hk) = Fin.castLE hk := by
  rw [cardAux_38, cardEqOrderEmbOfFin]
  exact (Finset.orderEmbOfFin_unique _ (fun a => iffMemMapMemUniv.mpr (by simp))
    (Fin.strictMono_castLE hk)).symm
/-- 用外延性验证两项恒等式。 -/
theorem injectiveAux_58 {k : ℕ} {I J : Fin (n.choose k)} (h : cardFin n k I = cardFin n k J) :
    I = J := by
  have h1 : ((cardAux_11 n k).symm I).1 = ((cardAux_11 n k).symm J).1 := by
    have := congrArg Set.range h
    simp only [cardFin, Finset.range_orderEmbOfFin] at this
    exact_mod_cast this
  exact (cardAux_11 n k).symm.injective (Subtype.ext h1)
/-- 用归纳法证明b.val的上界。 -/
theorem zeroLeSuccLe {k m : ℕ} {f : Fin k → Fin m} (hf : StrictMono f) (b : Fin k) :
    b.val ≤ (f b).val := by
  obtain ⟨b, hb⟩ := b
  induction b with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 : f ⟨j, by omega⟩ < f ⟨j + 1, hb⟩ := hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
    rw [Fin.lt_def] at h2
    simp only at h1 ⊢
    omega
/-- 用反证法证明差的上界。 -/
theorem kLeSub {k : ℕ} (hk : k ≤ n) (hk1Aux : 1 ≤ k) {I : Fin (n.choose k)}
    (hI : I ≠ cardAux_38 n k hk) : k ≤ (cardFin n k I ⟨k - 1, by omega⟩).val := by
  by_contra hlt
  push Not at hlt
  apply hI
  apply injectiveAux_58
  have hallAux : ∀ a, cardFin n k I a ∈ explicitConstantsForm_2 n k hk := by
    intro a
    have hmono := (strictMonoAux_2 I).monotone (show a ≤ ⟨k - 1, by omega⟩ from
      Fin.le_def.mpr (by simp only; omega))
    rw [Fin.le_def] at hmono
    exact iffMemMapMemUniv.mpr (by omega)
  rw [Finset.orderEmbOfFin_unique (cardEqK_4 hk) hallAux (strictMonoAux_2 I), cardAux_38,
    cardEqOrderEmbOfFin]
/-- 分情形证明dim4恒等式。 -/
theorem singleEq_54 {k : ℕ} (hk : k ≤ n) :
    dim4 (fun b : Fin k => (Pi.single (Fin.castLE hk b) (1 : A) : Fin n → A)) =
      Pi.single (cardAux_38 n k hk) 1 := by
  funext I
  by_cases hI : I = cardAux_38 n k hk
  · subst hI
    simp only [dim4, cardEqCastLE, Pi.single_eq_same]
    have : (Matrix.of fun a b : Fin k => (Pi.single (Fin.castLE hk b) (1 : A) : Fin n → A)
        (Fin.castLE hk a)) = 1 := by
      ext a b
      simp [Matrix.one_apply, Pi.single_apply, (Fin.castLE_injective hk).eq_iff]
    rw [this, Matrix.det_one]
  · rw [Pi.single_eq_of_ne hI]
    rcases Nat.eq_zero_or_pos k with rfl | hk1Aux
    · exfalso
      apply hI
      apply Fin.ext
      have h1 := I.isLt
      have h2 := (cardAux_38 n 0 hk).isLt
      simp only [Nat.choose_zero_right] at h1 h2
      omega
    · refine Matrix.det_eq_zero_of_row_eq_zero ⟨k - 1, by omega⟩ fun b => ?_
      have hle := kLeSub hk hk1Aux hI
      have hNeA : cardFin n k I ⟨k - 1, by omega⟩ ≠ Fin.castLE hk b := by
        intro h
        rw [h] at hle
        simp at hle
        omega
      simp [Pi.single_apply, hNeA]
/-- 逐点定义mvPGtBit。 -/
def mvPGtBit {M : ℕ} (u : Fin M → Fin (M + 1) → A) : Fin (M + 1) → A :=
  fun c => (-1) ^ (c : ℕ) * (Matrix.of fun i j => u i (c.succAbove j)).det
/-- 用外延性验证mvPGtBit恒等式。 -/
theorem matrixCons_6 {M : ℕ} (u : Fin M → Fin (M + 1) → A) (y : Fin (M + 1) → A) :
    y ⬝ᵥ mvPGtBit u = (Matrix.of (Fin.cons y u : Fin (M + 1) → Fin (M + 1) → A)).det := by
  rw [Matrix.det_succ_row_zero, dotProduct]
  refine Finset.sum_congr rfl fun c _ => ?_
  have : (Matrix.of (Fin.cons y u : Fin (M + 1) → Fin (M + 1) → A)).submatrix Fin.succ
      c.succAbove = Matrix.of fun i j => u i (c.succAbove j) := by
    ext i j
    simp
  simp only [mvPGtBit, Matrix.of_apply, Fin.cons_zero, this]
  ring
/-- 用外延性验证mvPGtBit为零。 -/
theorem valueEqZero_774 {M : ℕ} (u : Fin M → Fin (M + 1) → A) (i : Fin M) :
    u i ⬝ᵥ mvPGtBit u = 0 := by
  rw [matrixCons_6]
  exact Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm (by ext j; simp)
/-- 改写后证明mvPGtBit非零。 -/
theorem valueNeZero_192 {M : ℕ} {u : Fin M → Fin (M + 1) → A} (hu : LinearIndependent A u) :
    mvPGtBit u ≠ 0 := by
  obtain ⟨y, hy⟩ := exists_linearIndependent_cons_of_lt_finrank hu (by simp)
  intro h0
  have hdetAux : (Matrix.of (Fin.cons y u : Fin (M + 1) → Fin (M + 1) → A)).det ≠ 0 := by
    have := (Matrix.linearIndependent_row_iff_isUnit
      (A := Matrix.of (Fin.cons y u : Fin (M + 1) → Fin (M + 1) → A))).mp hy
    exact ((Matrix.isUnit_iff_isUnit_det _).mp this).ne_zero
  exact hdetAux (by rw [← matrixCons_6, h0, dotProduct_zero])
/-- 改写后证明属于给定集合。 -/
theorem detMemS_2 (S : Subring A) {s : ℕ} (P : Matrix (Fin s) (Fin s) A)
    (hP : ∀ i j, P i j ∈ S) : P.det ∈ S := by
  rw [Matrix.det_apply']
  exact S.sum_mem fun σ _ => S.mul_mem (intCast_mem S _) (S.prod_mem fun i _ => hP _ _)
/-- 用归纳法证明所需的u存在。 -/
theorem singleMemSubmod_6 {M : ℕ} {ι : Type} [Fintype ι] (φ : ι → Fin (M + 1) → A)
    (hG : Submodule.span A (Set.range φ) ≠ ⊤) :
    ∃ u : Fin M → Fin (M + 1) → A, (∀ i, (∃ j, u i = φ j) ∨ ∃ c, u i = Pi.single c 1) ∧
      LinearIndependent A u ∧ ∀ j, φ j ∈ Submodule.span A (Set.range u) := by
  classical
  obtain ⟨κ, a, ha, hspanA, hli⟩ := exists_linearIndependent' A φ
  haveI : Finite κ := Finite.of_injective a ha
  haveI : Fintype κ := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  let u0 : Fin (Fintype.card κ) → Fin (M + 1) → A := (φ ∘ a) ∘ e.symm
  have hLinearIndependentEqEqv : LinearIndependent A u0 := hli.comp _ e.symm.injective
  have hrange0 : Set.range u0 = Set.range (φ ∘ a) := e.symm.surjective.range_comp _
  have hm0 : Fintype.card κ ≤ M := by
    have h1 : Module.finrank A (Submodule.span A (Set.range u0)) = Fintype.card κ := by
      simpa using finrank_span_eq_card hLinearIndependentEqEqv
    have h2 : Module.finrank A (Submodule.span A (Set.range u0)) < M + 1 := by
      rw [hrange0, hspanA]
      simpa using Submodule.finrank_lt hG
    omega
  have step : ∀ m, Fintype.card κ ≤ m → m ≤ M → ∃ u : Fin m → Fin (M + 1) → A,
      (∀ i, (∃ j, u i = φ j) ∨ ∃ c, u i = Pi.single c 1) ∧ LinearIndependent A u ∧
      ∀ j, φ j ∈ Submodule.span A (Set.range u) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      refine ⟨u0, fun i => Or.inl ⟨a (e.symm i), rfl⟩, hLinearIndependentEqEqv, fun j => ?_⟩
      rw [hrange0, hspanA]
      exact Submodule.subset_span ⟨j, rfl⟩
    | succ m _ ih =>
      intro hmM
      obtain ⟨u, hu1, hu2, hu3⟩ := ih (by omega)
      obtain ⟨y, hy⟩ : ∃ c : Fin (M + 1), Pi.single c (1 : A) ∉ Submodule.span A (Set.range u) := by
        by_contra! h
        have htop : Submodule.span A (Set.range u) = ⊤ := by
          rw [eq_top_iff, ← (Pi.basisFun A (Fin (M + 1))).span_eq, Submodule.span_le]
          rintro _ ⟨c, rfl⟩
          simpa using h c
        have h1 := finrank_span_eq_card hu2
        rw [htop, finrank_top] at h1
        simp at h1
        omega
      refine ⟨Fin.cons (Pi.single y 1) u, fun i => ?_, linearIndependent_finCons.mpr ⟨hu2, hy⟩,
        fun j => ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · exact Or.inr ⟨y, rfl⟩
        · simpa using hu1 i
      · rw [Fin.range_cons]
        exact Submodule.span_mono (Set.subset_insert _ _) (hu3 j)
  exact step M hm0 le_rfl
/-- 分情形证明所需的y存在。 -/
theorem factorialBound_16 {N : ℕ} (hN : 1 ≤ N) {ι : Type} [Fintype ι] (φ : ι → Fin N → A)
    (hG : Submodule.span A (Set.range φ) ≠ ⊤) :
    ∃ y : Fin N → A, y ≠ 0 ∧ (∀ j, φ j ⬝ᵥ y = 0) ∧
      (∀ S : Subring A, (∀ j l, φ j l ∈ S) → ∀ l, y l ∈ S) ∧
      (∀ (v : AbsoluteValue A ℝ) (κ : ℕ → ℝ), NumFieldMatrixCond_12 v κ → ∀ c : ℝ, 1 ≤ c →
        (∀ j l, v (φ j l) ≤ c) → ∀ l, v (y l) ≤ κ (N - 1).factorial * c ^ (N - 1)) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨u, hu1, hu2, hu3⟩ := singleMemSubmod_6 φ hG
  refine ⟨mvPGtBit u, valueNeZero_192 hu2, fun j => ?_, fun S hS l => ?_, fun v κ hvAux c hc hφ l => ?_⟩
  · refine Submodule.span_induction (p := fun z _ => z ⬝ᵥ mvPGtBit u = 0) ?_ ?_ ?_ ?_ (hu3 j)
    · rintro _ ⟨i, rfl⟩
      exact valueEqZero_774 u i
    · simp
    · intro a b _ _ ha hb
      rw [add_dotProduct, ha, hb, add_zero]
    · intro t a _ ha
      rw [smul_dotProduct, ha, smul_zero]
  · have mulLeAdd : ∀ i m, u i m ∈ S := by
      intro i m
      rcases hu1 i with ⟨j, hj⟩ | ⟨c, hc⟩
      · rw [hj]
        exact hS j m
      · rw [hc]
        by_cases h : m = c
        · subst h
          simp [S.one_mem]
        · simp [Pi.single_apply, h, S.zero_mem]
    exact S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _) (detMemS_2 S _ fun i j => mulLeAdd i _)
  · have mulLeAdd : ∀ i m, v (u i m) ≤ c * 1 := by
      intro i m
      rw [mul_one]
      rcases hu1 i with ⟨j, hj⟩ | ⟨c', hc'⟩
      · rw [hj]
        exact hφ j m
      · rw [hc']
        by_cases h : m = c'
        · subst h
          simp [hc]
        · simp only [Pi.single_apply, h, if_false, map_zero]
          linarith
    have h := detLeFactorial hvAux (Matrix.of fun i j => u i (l.succAbove j)) (fun _ => c)
      (fun _ => 1) (fun _ => by linarith) (fun _ => zero_le_one) (fun i j => mulLeAdd i _)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow, mul_one] at h
    simp only [mvPGtBit, map_mul, map_pow, AbsoluteValue.map_neg, map_one, one_pow, one_mul,
      Nat.add_sub_cancel]
    exact h
end Arithmetic.Roth.Subspace.CastNonneg
end
end

/- P.M28000 -/
/- 把有限处与无穷处的行列式估计合并为对数高度估计。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace.CastNonneg
open NumberField Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 由iSup_nonneg推出infiniteNorm非负。 -/
theorem infiniteNormNonneg (w : InfinitePlace K) (x : Fin n → K) : 0 ≤ infiniteNorm w x :=
  Real.iSup_nonneg fun i => apply_nonneg w (x i)
/-- 由iSup_nonneg推出finiteNorm非负。 -/
theorem finiteNormNonneg (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finiteNorm v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)
/-- 由le_ciSup推出infiniteNorm的上界。 -/
theorem infiniteNormCons_2 (w : InfinitePlace K) (x : Fin n → K) (i : Fin n) : w (x i) ≤ infiniteNorm w x :=
  le_ciSup (Finite.bddAbove_range fun i => w (x i)) i
/-- 由le_ciSup推出finiteNorm的上界。 -/
theorem finiteNormCons_2 (v : FinitePlace K) (x : Fin n → K) (i : Fin n) : v (x i) ≤ finiteNorm v x :=
  le_ciSup (Finite.bddAbove_range fun i => v (x i)) i
/-- 用反证法证明Function.mulSupport。 -/
theorem mulSupportGtFiniteNorm {x : Fin n → K} (hx : x ≠ 0) :
    (Function.mulSupport fun v : FinitePlace K => finiteNorm v x).Finite := by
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
    (finiteNormCons_2 v x i₀))
  by_cases hi : x i = 0
  · simp [hi]
  · exact (h i hi).le
/-- 改写后证明至多为一。 -/
theorem oneBound_9 (v : FinitePlace K) {x : K} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  let a : 𝓞 K := ⟨x, hx⟩
  have ha : v (a : K) ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal a
  exact ha
/-- 由symm.le.trans推出共轭绝对值的上界。 -/
theorem houseBound_2 (w : InfinitePlace K) (x : K) : w x ≤ house x :=
  (InfinitePlace.norm_embedding_eq w x).symm.le.trans (norm_embedding_le_house x w.embedding)
/-- 由Real.iSup_le推出finiteNorm至多为一。 -/
theorem finiteNormLeOne (v : FinitePlace K) {x : Fin n → K} (hx : ∀ i, IsIntegral ℤ (x i)) :
    finiteNorm v x ≤ 1 :=
  Real.iSup_le (fun i => oneBound_9 v (hx i)) zero_le_one
/-- 改写后证明属于w.mult。 -/
theorem multLeFinrank {c : ℝ} (hc : 1 ≤ c) (s : Finset (InfinitePlace K)) :
    ∏ w ∈ s, c ^ w.mult ≤ c ^ Module.finrank ℚ K := by
  rw [Finset.prod_pow_eq_pow_sum, ← InfinitePlace.sum_mult_eq]
  exact pow_le_pow_right₀ hc (Finset.sum_le_sum_of_subset (Finset.subset_univ s))
/-- 化简后证明所需的F存在。 -/
theorem finitePlaceEq_4 {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) {y : K} (hy : y ≠ 0)
    (B : Finset (FinitePlace K)) :
    ∃ F : Finset (FinitePlace K), B ⊆ F ∧ (∏ᶠ v : FinitePlace K, v y) = ∏ v ∈ F, v y ∧
      (∏ᶠ v : FinitePlace K, finiteNorm v x) = ∏ v ∈ F, finiteNorm v x := by
  classical
  have h1 : (Function.mulSupport fun v : FinitePlace K => v y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have h2 := mulSupportGtFiniteNorm hx
  refine ⟨B ∪ h1.toFinset ∪ h2.toFinset, fun v hvAux => by simp [hvAux], ?_, ?_⟩
  · exact finprod_eq_prod_of_mulSupport_subset _ fun v hvAux => by simp [hvAux]
  · exact finprod_eq_prod_of_mulSupport_subset _ fun v hvAux => by simp [hvAux]
open Classical in
/-- 整理多项式得属于finiteNorm。 -/
theorem infiniteNormLeMult {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) {y : K} (hy : y ≠ 0)
    {c : ℝ} (hc : 0 ≤ c) (hinf : ∀ w : InfinitePlace K, w y ≤ c * infiniteNorm w x)
    (hfin : ∀ v : FinitePlace K, v y ≤ finiteNorm v x) (A : Finset (InfinitePlace K))
    (B : Finset (FinitePlace K)) :
    (∏ w ∈ A, infiniteNorm w x ^ w.mult) * ∏ v ∈ B, finiteNorm v x ≤
      ((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
        ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * relativeLogHeight x) := by
  classical
  obtain ⟨F, uniformPoints_4, hMvPolyEqZero_3, hstalk⟩ := finitePlaceEq_4 hx hy B
  have hP := prod_abs_eq_one hy
  rw [hMvPolyEqZero_3, ← Finset.prod_sdiff uniformPoints_4, ← Finset.prod_sdiff (Finset.subset_univ A)] at hP
  have hR : relativeLogHeight x = ((∏ w ∈ Finset.univ \ A, infiniteNorm w x ^ w.mult) * ∏ w ∈ A, infiniteNorm w x ^ w.mult) *
      ((∏ v ∈ F \ B, finiteNorm v x) * ∏ v ∈ B, finiteNorm v x) := by
    rw [relativeLogHeight, hstalk, Finset.prod_sdiff uniformPoints_4, Finset.prod_sdiff (Finset.subset_univ A)]
  have ha2Aux : ∏ w ∈ Finset.univ \ A, w y ^ w.mult ≤
      (∏ w ∈ Finset.univ \ A, c ^ w.mult) * ∏ w ∈ Finset.univ \ A, infiniteNorm w x ^ w.mult := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w y) _)
      fun w _ => by rw [← mul_pow]; exact pow_le_pow_left₀ (apply_nonneg w y) (hinf w) _
  have hb2 : ∏ v ∈ F \ B, v y ≤ ∏ v ∈ F \ B, finiteNorm v x :=
    Finset.prod_le_prod₀ (fun v _ => apply_nonneg v y) fun v _ => hfin v
  have hX1 : 0 ≤ (∏ w ∈ A, infiniteNorm w x ^ w.mult) * ∏ v ∈ B, finiteNorm v x :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (infiniteNormNonneg w x) _)
      (Finset.prod_nonneg fun v _ => finiteNormNonneg v x)
  have ha1Aux : 0 ≤ ∏ w ∈ A, w y ^ w.mult := Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w y) _
  have hb1 : 0 ≤ ∏ v ∈ B, v y := Finset.prod_nonneg fun v _ => apply_nonneg v y
  have hc2Aux : 0 ≤ ∏ w ∈ Finset.univ \ A, c ^ w.mult := Finset.prod_nonneg fun w _ => pow_nonneg hc _
  have hX2 : 0 ≤ ∏ w ∈ Finset.univ \ A, infiniteNorm w x ^ w.mult :=
    Finset.prod_nonneg fun w _ => pow_nonneg (infiniteNormNonneg w x) _
  have h1 : (1 : ℝ) ≤ ((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
      ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ((∏ w ∈ Finset.univ \ A, infiniteNorm w x ^ w.mult) *
        ∏ v ∈ F \ B, finiteNorm v x)) := by
    calc (1 : ℝ) = ((∏ w ∈ Finset.univ \ A, w y ^ w.mult) * ∏ w ∈ A, w y ^ w.mult) *
          ((∏ v ∈ F \ B, v y) * ∏ v ∈ B, v y) := hP.symm
      _ ≤ (((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ∏ w ∈ Finset.univ \ A, infiniteNorm w x ^ w.mult) *
            ∏ w ∈ A, w y ^ w.mult) * ((∏ v ∈ F \ B, finiteNorm v x) * ∏ v ∈ B, v y) :=
          mul_le_mul (mul_le_mul_of_nonneg_right ha2Aux ha1Aux) (mul_le_mul_of_nonneg_right hb2 hb1)
            (mul_nonneg (Finset.prod_nonneg fun v _ => apply_nonneg v y) hb1)
            (mul_nonneg (mul_nonneg hc2Aux hX2) ha1Aux)
      _ = _ := by ring
  calc (∏ w ∈ A, infiniteNorm w x ^ w.mult) * ∏ v ∈ B, finiteNorm v x
      = ((∏ w ∈ A, infiniteNorm w x ^ w.mult) * ∏ v ∈ B, finiteNorm v x) * 1 := (mul_one _).symm
    _ ≤ ((∏ w ∈ A, infiniteNorm w x ^ w.mult) * ∏ v ∈ B, finiteNorm v x) *
        (((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
          ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ((∏ w ∈ Finset.univ \ A, infiniteNorm w x ^ w.mult) *
            ∏ v ∈ F \ B, finiteNorm v x))) := mul_le_mul_of_nonneg_left h1 hX1
    _ = _ := by rw [hR]; ring
/-- 化简后证明infiniteNorm为一。 -/
theorem infiniteNormEqOne (w : InfinitePlace K) : infiniteNorm w (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [infiniteNorm]
/-- 化简后证明finiteNorm为一。 -/
theorem finiteNormEqOne_2 (v : FinitePlace K) : finiteNorm v (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [finiteNorm]
/-- 化简后证明relativeLogHeight为一。 -/
theorem relativeLogHeightEqOne : relativeLogHeight (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [relativeLogHeight, infiniteNormEqOne, finiteNormEqOne_2]
open Classical in
/-- 改写后证明乘积至少为一。 -/
theorem oneLeMult {z : K} (hz : z ≠ 0) (hzi : IsIntegral ℤ z) {c : ℝ}
    (hc : 0 ≤ c) (hinf : ∀ w : InfinitePlace K, w z ≤ c) (A : Finset (InfinitePlace K))
    (B : Finset (FinitePlace K)) :
    1 ≤ ((∏ w ∈ A, w z ^ w.mult) * ∏ v ∈ B, v z) * ∏ w ∈ Finset.univ \ A, c ^ w.mult := by
  have h := infiniteNormLeMult (x := fun _ : Fin 1 => (1 : K)) (fun h => one_ne_zero (congrFun h 0)) hz hc
    (fun w => by rw [infiniteNormEqOne, mul_one]; exact hinf w)
    (fun v => by rw [finiteNormEqOne_2]; exact oneBound_9 v hzi) A B
  simpa [infiniteNormEqOne, finiteNormEqOne_2, relativeLogHeightEqOne] using h
/-- 逐步推得relativeLogHeight的上界。 -/
theorem relativeLogHeightLeInfiniteNorm {m : ℕ} {x : Fin m → K} (hx : x ≠ 0)
    (hxi : ∀ i, IsIntegral ℤ (x i)) (B : Finset (FinitePlace K)) :
    relativeLogHeight x ≤ (∏ w, infiniteNorm w x ^ w.mult) * ∏ v ∈ B, finiteNorm v x := by
  classical
  obtain ⟨F, uniformPoints_4, -, hstalk⟩ := finitePlaceEq_4 hx one_ne_zero B
  rw [relativeLogHeight, hstalk, ← Finset.prod_sdiff uniformPoints_4]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun w _ => pow_nonneg (infiniteNormNonneg w x) _)
  calc (∏ v ∈ F \ B, finiteNorm v x) * ∏ v ∈ B, finiteNorm v x ≤ 1 * ∏ v ∈ B, finiteNorm v x :=
        mul_le_mul_of_nonneg_right (Finset.prod_le_one₀ (fun v _ => finiteNormNonneg v x)
          fun v _ => finiteNormLeOne v hxi) (Finset.prod_nonneg fun v _ => finiteNormNonneg v x)
    _ = _ := one_mul _
set_option maxHeartbeats 1500000 in
/-- 用反证法证明所需的J存在。 -/
theorem dimNeMatrix {R : ℕ} {v : AbsoluteValue K ℝ} {κ : ℕ → ℝ} (hvAux : NumFieldMatrixCond_12 v κ)
    (hκ : ∀ m, 0 ≤ κ m) (L : Fin R → Fin n → K) (f : Fin n → Fin R)
    (hB : (Matrix.of fun i j => L (f i) j).det ≠ 0) (x : Fin n → Fin n → K) (α β : Fin n → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hG : ∀ i j, v (((Matrix.of fun i j => L (f i) j) *ᵥ x j) i) ≤ α i * β j)
    {c : ℝ} (hc : 0 ≤ c) (hL : ∀ r l, v (L r l) ≤ c) {k : ℕ} (hk : k ≤ n)
    (hω : dim4 (castLEAux x k hk) ≠ 0) (y : Fin (n.choose k) → K)
    (hy : ∀ J : Fin k → Fin R, dimAux_6 L J ⬝ᵥ dim4 (castLEAux x k hk) = 0 →
      dimAux_6 L J ⬝ᵥ y = 0) (I : Fin (n.choose k)) :
    ∃ J : Fin (n.choose k),
      dimAux_6 L (fun a => f (cardFin n k J a)) ⬝ᵥ dim4 (castLEAux x k hk) ≠ 0 ∧
      v (Matrix.of fun i j => L (f i) j).det ^ k *
          v ((matrixAux_120 k (adjugate (Matrix.of fun i j => x j i)) *ᵥ y) I) *
          v (dimAux_6 L (fun a => f (cardFin n k J a)) ⬝ᵥ dim4 (castLEAux x k hk)) ≤
        (κ (n.choose k) ^ 2 * κ k.factorial ^ 3 * κ n.factorial ^ k * c ^ k) *
          ((∏ i, α i) * ∏ j, β j) ^ k * (⨆ l, v (y l)) *
          ((∏ b : Fin k, β (Fin.castLE hk b)) * (∏ b, β (cardFin n k I b))⁻¹) := by
  classical
  set B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => L (f i) j with hBdefA
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with hAlgEqEval
  set ω := dim4 (castLEAux x k hk) with expAux_161
  set Y := ⨆ l, v (y l) with hAlgebraMapEqAeval
  have hY : 0 ≤ Y := Real.iSup_nonneg fun l => v.nonneg _
  have hYEqSingle : ∀ l, v (y l) ≤ Y := fun l => le_ciSup (Finite.bddAbove_range fun l => v (y l)) l
  have hBX : ∀ i j, v ((B * X) i j) ≤ α i * β j := by
    intro i j
    have : (B * X) i j = (B *ᵥ x j) i := by
      simp [hBdefA, hAlgEqEval, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [this]
    exact hG i j
  have hθ : ∀ J, dimAux_6 L (fun a => f (cardFin n k J a)) ⬝ᵥ ω = (matrixAux_120 k B *ᵥ ω) J :=
    fun J => (matrixEqDim L f k ω J).symm
  have hPα : ∀ J : Fin (n.choose k), 0 < ∏ b, α (cardFin n k J b) :=
    fun J => Finset.prod_pos fun b _ => hα _
  have hMaxEq_5 : ∀ J : Fin (n.choose k), 0 < ∏ b, β (cardFin n k J b) :=
    fun J => Finset.prod_pos fun b _ => hβ _
  have hNeA : (Finset.univ.filter fun J : Fin (n.choose k) => (matrixAux_120 k B *ᵥ ω) J ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hω (yEqZero_5 hB
      (funext fun J => by simpa using h (Finset.mem_univ J)))
  obtain ⟨J₀, hJ₀, hminAux⟩ := Finset.exists_min_image _ (fun J => ∏ b, α (cardFin n k J b)) hNeA
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ₀ hminAux
  refine ⟨J₀, by rw [hθ]; exact hJ₀, ?_⟩
  have hz : ∀ J, v ((matrixAux_120 k B *ᵥ y) J) ≤ κ (n.choose k) * (κ k.factorial * c ^ k) * Y := by
    intro J
    rw [matrixEqDim, dotProduct]
    have h := hvAux (Fin (n.choose k))
      (fun I' => dimAux_6 L (fun a => f (cardFin n k J a)) I' * y I') ((κ k.factorial * c ^ k) * Y)
      (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg hc _)) hY) (fun I' => by
        rw [map_mul]
        refine mul_le_mul ?_ (hYEqSingle I') (v.nonneg _) (mul_nonneg (hκ _) (pow_nonneg hc _))
        have := detLeFactorial hvAux
          (Matrix.of fun a b => L (f (cardFin n k J b)) (cardFin n k I' a)) (fun _ => c) (fun _ => 1)
          (fun _ => hc) (fun _ => zero_le_one) (fun a b => by simpa using hL _ _)
        simpa [dimAux_6, dim4] using this)
    simpa [Fintype.card_fin, mul_assoc] using h
  set E := κ n.factorial * ((∏ r, α r) * ∏ c, β c) with hE
  have hE0 : 0 ≤ E := mul_nonneg (hκ _) (mul_nonneg (Finset.prod_nonneg fun r _ => (hα r).le)
    (Finset.prod_nonneg fun c _ => (hβ c).le))
  set pSL := (κ k.factorial * E ^ k * ((∏ a, β (cardFin n k I a))⁻¹ * (∏ b, α (cardFin n k J₀ b))⁻¹)) *
    (κ (n.choose k) * (κ k.factorial * c ^ k) * Y) with hT0Aux
  have hAlgebraMapNeMapNeZero_2 : 0 ≤ pSL :=
    mul_nonneg (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg hE0 _))
      (mul_nonneg (inv_nonneg.mpr (hMaxEq_5 I).le) (inv_nonneg.mpr (hPα J₀).le)))
      (mul_nonneg (mul_nonneg (hκ _) (mul_nonneg (hκ _) (pow_nonneg hc _))) hY)
  have htermA : ∀ J, v (matrixAux_120 k (adjugate (B * X)) I J * (matrixAux_120 k B *ᵥ y) J) ≤ pSL := by
    intro J
    by_cases hJA : (matrixAux_120 k B *ᵥ ω) J = 0
    · have h0 : (matrixAux_120 k B *ᵥ y) J = 0 := by
        rw [matrixEqDim]
        exact hy _ (by rw [hθ]; exact hJA)
      rw [h0, mul_zero, map_zero]
      exact hAlgebraMapNeMapNeZero_2
    · rw [map_mul]
      refine mul_le_mul ?_ (hz J) (v.nonneg _)
        (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg hE0 _))
          (mul_nonneg (inv_nonneg.mpr (hMaxEq_5 I).le) (inv_nonneg.mpr (hPα J₀).le)))
      refine (matrixLeFactorial_2 hvAux hκ (B * X) α β hα hβ hBX k I J).trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
        (inv_nonneg.mpr (hMaxEq_5 I).le)) (mul_nonneg (hκ _) (pow_nonneg hE0 _))
      exact inv_anti₀ (hPα J₀) (hminAux J hJA)
  have hδ : B.det ^ k * (matrixAux_120 k (adjugate X) *ᵥ y) I =
      ∑ J, matrixAux_120 k (adjugate (B * X)) I J * (matrixAux_120 k B *ᵥ y) J := by
    have h := congrArg (fun M => (M *ᵥ y) I) (detEqMatrix_5 k B X)
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec] at h
    rw [h]
    simp [Matrix.mulVec, dotProduct]
  have hsum : v (B.det ^ k * (matrixAux_120 k (adjugate X) *ᵥ y) I) ≤ κ (n.choose k) * pSL := by
    rw [hδ]
    simpa [Fintype.card_fin] using hvAux (Fin (n.choose k)) _ pSL hAlgebraMapNeMapNeZero_2 htermA
  have hBStrictBound : v ((matrixAux_120 k B *ᵥ ω) J₀) ≤
      κ k.factorial * ((∏ a, α (cardFin n k J₀ a)) * ∏ b : Fin k, β (Fin.castLE hk b)) := by
    rw [expAux_161, ← (matrixEq_99 K n k B B).2.2 (castLEAux x k hk)]
    exact detLeFactorial hvAux _ (fun a => α (cardFin n k J₀ a)) (fun b => β (Fin.castLE hk b))
      (fun _ => (hα _).le) (fun _ => (hβ _).le) (fun a b => by simpa [castLEAux] using hG _ _)
  have hNeEq_4 := (hPα J₀).ne'
  have hWeightNotMem := (hMaxEq_5 I).ne'
  calc v B.det ^ k * v ((matrixAux_120 k (adjugate X) *ᵥ y) I) *
        v (dimAux_6 L (fun a => f (cardFin n k J₀ a)) ⬝ᵥ ω)
      = v (B.det ^ k * (matrixAux_120 k (adjugate X) *ᵥ y) I) * v ((matrixAux_120 k B *ᵥ ω) J₀) := by
        rw [hθ, map_mul, map_pow]
    _ ≤ (κ (n.choose k) * pSL) *
        (κ k.factorial * ((∏ a, α (cardFin n k J₀ a)) * ∏ b : Fin k, β (Fin.castLE hk b))) :=
        mul_le_mul hsum hBStrictBound (v.nonneg _) (mul_nonneg (hκ _) hAlgebraMapNeMapNeZero_2)
    _ = _ := by
        rw [hT0Aux, hE]
        field_simp
        ring
end Arithmetic.Roth.Subspace.CastNonneg
end
end

/- P.M82406 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace.CastNonneg
open NumberField Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 由定义得属于submodAux_107。 -/
theorem dimEqZero_2 {R k : ℕ} {L : Fin R → Fin n → K} {om vMembership_5 : Fin (n.choose k) → K} :
    vMembership_5 ∈ submodAux_107 L om ↔
      ∀ J : Fin k → Fin R, dimAux_6 L J ⬝ᵥ om = 0 → dimAux_6 L J ⬝ᵥ vMembership_5 = 0 := Iff.rfl
/-- 逐步推得属于lamSm。 -/
theorem multBound {G : Type} [Fintype G] [DecidableEq G]
    (infinitePlaceAux_43 : InfinitePlace K → G) (T : Finset (FinitePlace K)) (equivFinAux : FinitePlace K → G)
    (u₁ v₁ : InfinitePlace K → ℝ) (lamSm v₂ : FinitePlace K → ℝ) {q : ℝ}
    (h : ∀ γ : G, (∏ w ∈ Finset.univ.filter (fun w => infinitePlaceAux_43 w = γ), u₁ w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => equivFinAux v = γ), lamSm v ≤
      ((∏ w ∈ Finset.univ.filter (fun w => infinitePlaceAux_43 w = γ), v₁ w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => equivFinAux v = γ), v₂ v) * q)
    (hu₁ : ∀ w, 0 ≤ u₁ w) (hu₂ : ∀ v, 0 ≤ lamSm v) :
    (∏ w, u₁ w ^ w.mult) * ∏ v ∈ T, lamSm v ≤
      ((∏ w, v₁ w ^ w.mult) * ∏ v ∈ T, v₂ v) * q ^ Fintype.card G := by
  calc (∏ w, u₁ w ^ w.mult) * ∏ v ∈ T, lamSm v
      = ∏ γ : G, ((∏ w ∈ Finset.univ.filter (fun w => infinitePlaceAux_43 w = γ), u₁ w ^ w.mult) *
          ∏ v ∈ T.filter (fun v => equivFinAux v = γ), lamSm v) := by
        rw [Finset.prod_mul_distrib, Finset.prod_fiberwise, Finset.prod_fiberwise]
    _ ≤ ∏ γ : G, (((∏ w ∈ Finset.univ.filter (fun w => infinitePlaceAux_43 w = γ), v₁ w ^ w.mult) *
          ∏ v ∈ T.filter (fun v => equivFinAux v = γ), v₂ v) * q) :=
        Finset.prod_le_prod₀ (fun γ _ => mul_nonneg
          (Finset.prod_nonneg fun w _ => pow_nonneg (hu₁ w) _)
          (Finset.prod_nonneg fun v _ => hu₂ v)) fun γ _ => h γ
    _ = ((∏ w, v₁ w ^ w.mult) * ∏ v ∈ T, v₂ v) * q ^ Fintype.card G := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_fiberwise,
          Finset.prod_fiberwise, Finset.prod_const, Finset.card_univ]
/-- 用外延性验证乘积的上界。 -/
theorem lamBound_32 {k : ℕ} {lam : Fin n → ℝ} (hlam : ∀ j, 0 < lam j) (hmono : Monotone lam)
    (hk : k < n) (hk1Aux : 1 ≤ k) {I : Fin (n.choose k)} (hI : I ≠ cardAux_38 n k hk.le) :
    (∏ b : Fin k, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩ ≤
      (∏ b, lam (cardFin n k I b)) * lam ⟨k - 1, by omega⟩ := by
  set last : Fin k := ⟨k - 1, by omega⟩ with hlast
  rw [← Finset.mul_prod_erase _ (fun b => lam (Fin.castLE hk.le b)) (Finset.mem_univ last),
    ← Finset.mul_prod_erase _ (fun b => lam (cardFin n k I b)) (Finset.mem_univ last)]
  have h1 : ∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b) ≤
      ∏ b ∈ Finset.univ.erase last, lam (cardFin n k I b) :=
    Finset.prod_le_prod₀ (fun b _ => (hlam _).le) fun b _ =>
      hmono (Fin.le_def.mpr (by simpa using zeroLeSuccLe (strictMonoAux_2 I) b))
  have h2 : lam ⟨k, hk⟩ ≤ lam (cardFin n k I last) :=
    hmono (Fin.le_def.mpr (kLeSub hk.le hk1Aux hI))
  have h3 : Fin.castLE hk.le last = ⟨k - 1, by omega⟩ := Fin.ext rfl
  rw [h3]
  calc lam ⟨k - 1, by omega⟩ * (∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b)) *
        lam ⟨k, hk⟩
      = lam ⟨k - 1, by omega⟩ *
          ((∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩) := by ring
    _ ≤ lam ⟨k - 1, by omega⟩ *
          ((∏ b ∈ Finset.univ.erase last, lam (cardFin n k I b)) * lam (cardFin n k I last)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (hlam _).le
          (Finset.prod_nonneg fun b _ => (hlam _).le)) (hlam _).le
    _ = _ := by ring
/-- 由线性关系推出对数的上界。 -/
theorem logLeN_5 (n k : ℕ) : Real.log (n.choose k : ℝ) ≤ n := by
  rcases Nat.eq_zero_or_pos (n.choose k) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Nat.cast_nonneg n
  · calc Real.log (n.choose k : ℝ) ≤ Real.log ((2 : ℝ) ^ n) :=
          Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.choose_le_two_pow n k)
      _ = n * Real.log 2 := Real.log_pow _ _
      _ ≤ n * 1 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg n)
      _ = n := mul_one _
/-- 改写后证明对数的上界。 -/
theorem logBd38 (m : ℕ) : Real.log (m.factorial : ℝ) ≤ m * Real.log m := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos m)
    (by exact_mod_cast Nat.factorial_le_pow m)
/-- 改写后证明对数的上界。 -/
theorem logLePow_15 (m : ℕ) : Real.log (m.factorial : ℝ) ≤ (m : ℝ) ^ 2 :=
  (logBd38 m).trans (by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg m)) (Nat.cast_nonneg m))
/-- 整理多项式得乘积的上界。 -/
theorem multBound_3 {k : ℕ} (T : Finset (FinitePlace K))
    (p₁ p₂ p₃ P : InfinitePlace K → ℝ) (q₁ q₂ q₃ Q : FinitePlace K → ℝ)
    (hp₁ : ∀ w, 0 ≤ p₁ w) (hp₂ : ∀ w, 0 ≤ p₂ w) (hp₃ : ∀ w, 0 ≤ p₃ w)
    (hq₁ : ∀ v, 0 ≤ q₁ v) (hq₂ : ∀ v, 0 ≤ q₂ v) (hValueNonneg_42 : ∀ v, 0 ≤ q₃ v)
    (hP : ∀ w, p₁ w ^ k * p₂ w * p₃ w ≤ P w) (hQ : ∀ v ∈ T, q₁ v ^ k * q₂ v * q₃ v ≤ Q v) :
    ((∏ w, p₁ w ^ w.mult) * ∏ v ∈ T, q₁ v) ^ k * ((∏ w, p₂ w ^ w.mult) * ∏ v ∈ T, q₂ v) *
      ((∏ w, p₃ w ^ w.mult) * ∏ v ∈ T, q₃ v) ≤ (∏ w, P w ^ w.mult) * ∏ v ∈ T, Q v := by
  have hw : ∀ w, 0 ≤ p₁ w ^ k * p₂ w * p₃ w := fun w =>
    mul_nonneg (mul_nonneg (pow_nonneg (hp₁ w) _) (hp₂ w)) (hp₃ w)
  have hvAux : ∀ v, 0 ≤ q₁ v ^ k * q₂ v * q₃ v := fun v =>
    mul_nonneg (mul_nonneg (pow_nonneg (hq₁ v) _) (hq₂ v)) (hValueNonneg_42 v)
  have e : ((∏ w, p₁ w ^ w.mult) * ∏ v ∈ T, q₁ v) ^ k * ((∏ w, p₂ w ^ w.mult) * ∏ v ∈ T, q₂ v) *
      ((∏ w, p₃ w ^ w.mult) * ∏ v ∈ T, q₃ v) =
      (∏ w, (p₁ w ^ k * p₂ w * p₃ w) ^ w.mult) * ∏ v ∈ T, (q₁ v ^ k * q₂ v * q₃ v) := by
    simp only [mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow]
    have h : ∀ w : InfinitePlace K, (p₁ w ^ w.mult) ^ k = (p₁ w ^ k) ^ w.mult :=
      fun w => pow_right_comm _ _ _
    simp only [h]
    ring
  rw [e]
  exact mul_le_mul
    (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (hw w) _) fun w _ =>
      pow_le_pow_left₀ (hw w) (hP w) _)
    (Finset.prod_le_prod₀ (fun v _ => hvAux v) hQ) (Finset.prod_nonneg fun v _ => hvAux v)
    (Finset.prod_nonneg fun w _ => pow_nonneg ((hw w).trans (hP w)) _)
/-- 由线性关系推出对数的上界。 -/
theorem logBound_134 {k d R₁ R₂ : ℕ} {relativeLogHeight logBoundRelativeLogHeight Θ Δ D CastCharZeroIntegerData Bd ρ hSingleEq_10 M c₂ sa5 completionE : ℝ}
    (hrel0 : 0 < relativeLogHeight) (hCompletionEqPos : 0 < completionE) (hCwImpl : 0 < CastCharZeroIntegerData) (hBd : 0 < Bd) (kAux : 0 ≤ ρ)
    (hValueNonneg_68 : 0 ≤ hSingleEq_10) (hM0Aux : 0 < M) (hc₂ : 0 < c₂) (carrierAux_16 : 0 < sa5) (hFrame4 : 0 ≤ Θ) (hD0 : 0 ≤ D)
    (hrel : relativeLogHeight ≤ logBoundRelativeLogHeight) (hΘ : logBoundRelativeLogHeight ≤ Θ * (c₂ ^ d * relativeLogHeight) ^ R₁) (hΔ : 1 ≤ Δ)
    (hD : 1 ≤ D * (sa5 ^ d) ^ R₂) (hmainA : D ^ k * Δ * Θ ≤ CastCharZeroIntegerData ^ d * Bd ^ d * ρ ^ d * hSingleEq_10 ^ k)
    (hM : hSingleEq_10 ≤ M) (hρ : ρ * completionE ≤ 1) :
    Real.log relativeLogHeight + d * Real.log completionE ≤ d * Real.log CastCharZeroIntegerData + d * Real.log Bd + k * Real.log M +
      R₁ * (d * Real.log c₂ + Real.log relativeLogHeight) + k * (R₂ * (d * Real.log sa5)) := by
  have hq₁ : 0 < (c₂ ^ d * relativeLogHeight) ^ R₁ := by positivity
  have hq₂ : 0 < (sa5 ^ d) ^ R₂ := by positivity
  have h1 : relativeLogHeight ≤ (D ^ k * Δ * Θ) * (c₂ ^ d * relativeLogHeight) ^ R₁ * ((sa5 ^ d) ^ R₂) ^ k := by
    have honeA : (1 : ℝ) ≤ Δ * (D * (sa5 ^ d) ^ R₂) ^ k :=
      one_le_mul_of_one_le_of_one_le hΔ (one_le_pow₀ hD)
    calc relativeLogHeight ≤ Θ * (c₂ ^ d * relativeLogHeight) ^ R₁ := hrel.trans hΘ
      _ ≤ Θ * (c₂ ^ d * relativeLogHeight) ^ R₁ * (Δ * (D * (sa5 ^ d) ^ R₂) ^ k) :=
        le_mul_of_one_le_right (mul_nonneg hFrame4 hq₁.le) honeA
      _ = _ := by ring
  have h2 : relativeLogHeight ≤ (CastCharZeroIntegerData ^ d * Bd ^ d * ρ ^ d * M ^ k) * (c₂ ^ d * relativeLogHeight) ^ R₁ *
      ((sa5 ^ d) ^ R₂) ^ k := by
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hmainA.trans ?_) hq₁.le) (by positivity))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hValueNonneg_68 hM k) (by positivity)
  have h3 : relativeLogHeight * completionE ^ d ≤
      CastCharZeroIntegerData ^ d * Bd ^ d * M ^ k * (c₂ ^ d * relativeLogHeight) ^ R₁ * ((sa5 ^ d) ^ R₂) ^ k := by
    calc relativeLogHeight * completionE ^ d ≤ (CastCharZeroIntegerData ^ d * Bd ^ d * ρ ^ d * M ^ k) * (c₂ ^ d * relativeLogHeight) ^ R₁ *
          ((sa5 ^ d) ^ R₂) ^ k * completionE ^ d := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (CastCharZeroIntegerData ^ d * Bd ^ d * M ^ k * (c₂ ^ d * relativeLogHeight) ^ R₁ * ((sa5 ^ d) ^ R₂) ^ k) *
          (ρ * completionE) ^ d := by ring
      _ ≤ (CastCharZeroIntegerData ^ d * Bd ^ d * M ^ k * (c₂ ^ d * relativeLogHeight) ^ R₁ * ((sa5 ^ d) ^ R₂) ^ k) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (mul_nonneg kAux hCompletionEqPos.le) hρ) (by positivity)
      _ = _ := mul_one _
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_mul (by positivity : relativeLogHeight ≠ 0) (by positivity : completionE ^ d ≠ 0),
    Real.log_mul (by positivity : CastCharZeroIntegerData ^ d * Bd ^ d * M ^ k * (c₂ ^ d * relativeLogHeight) ^ R₁ ≠ 0)
      (by positivity : ((sa5 ^ d) ^ R₂) ^ k ≠ 0),
    Real.log_mul (by positivity : CastCharZeroIntegerData ^ d * Bd ^ d * M ^ k ≠ 0)
      (by positivity : (c₂ ^ d * relativeLogHeight) ^ R₁ ≠ 0),
    Real.log_mul (by positivity : CastCharZeroIntegerData ^ d * Bd ^ d ≠ 0) (by positivity : M ^ k ≠ 0),
    Real.log_mul (by positivity : CastCharZeroIntegerData ^ d ≠ 0) (by positivity : Bd ^ d ≠ 0)] at h4
  simp only [Real.log_pow] at h4
  rw [Real.log_mul (by positivity : c₂ ^ d ≠ 0) (by positivity : relativeLogHeight ≠ 0), Real.log_pow] at h4
  linarith
/-- 由多项式不等式推出对数的上界。 -/
theorem logLePow_18 {n k R : ℕ} (hk : k ≤ n) (hR : 1 ≤ R) {h₁ : ℝ} (hh₁ : 0 ≤ h₁) :
    Real.log ((n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
        Real.exp h₁ ^ k) +
      Real.log (((n.choose k - 1).factorial : ℝ) *
        ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1)) +
      (R : ℝ) ^ k * Real.log ((n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k)) +
      k * ((R : ℝ) ^ n * Real.log ((n.factorial : ℝ) * Real.exp h₁ ^ n)) ≤
    16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 * (1 + h₁) := by
  have hN : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hnfImpl : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hEvalEqNorm : (0 : ℝ) < (n.choose k - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have he : (0 : ℝ) < Real.exp h₁ := Real.exp_pos h₁
  have e1 : Real.log ((n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
      Real.exp h₁ ^ k) = 2 * Real.log (n.choose k) + 3 * Real.log k.factorial +
        k * Real.log n.factorial + k * h₁ := by
    rw [Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 *
        (n.factorial : ℝ) ^ k ≠ 0) (by positivity : Real.exp h₁ ^ k ≠ 0),
      Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 ≠ 0)
        (by positivity : (n.factorial : ℝ) ^ k ≠ 0),
      Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 ≠ 0)
        (by positivity : (k.factorial : ℝ) ^ 3 ≠ 0)]
    simp only [Real.log_pow, Real.log_exp, Nat.cast_ofNat]
  have e2 : Real.log (((n.choose k - 1).factorial : ℝ) *
      ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1)) =
      Real.log (n.choose k - 1).factorial +
        ((n.choose k - 1 : ℕ) : ℝ) * (Real.log k.factorial + k * h₁) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  have e3A : Real.log ((n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k)) =
      Real.log (n.choose k) + Real.log k.factorial + k * h₁ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
    ring
  have e4 : Real.log ((n.factorial : ℝ) * Real.exp h₁ ^ n) = Real.log n.factorial + n * h₁ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  rw [e1, e2, e3A, e4]
  have ha0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ht1Aux : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hr1 : (1 : ℝ) ≤ (R : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hR)
  have f1 : Real.log (n.choose k) ≤ n := logLeN_5 n k
  have hLogEqLogNatCastNonneg_3 : 0 ≤ Real.log (n.choose k) := Real.log_natCast_nonneg _
  have f3A : Real.log n.factorial ≤ (n : ℝ) ^ 2 := logLePow_15 n
  have hLogEqLogNatCastNonneg_8 : 0 ≤ Real.log n.factorial := Real.log_natCast_nonneg _
  have f2 : Real.log k.factorial ≤ (n : ℝ) ^ 2 :=
    (Real.log_le_log hkf (by exact_mod_cast Nat.factorial_le hk)).trans f3A
  have hLogEqLogNatCastNonneg_2 : 0 ≤ Real.log k.factorial := Real.log_natCast_nonneg _
  have f5 : ((n.choose k - 1 : ℕ) : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (Nat.sub_le _ _).trans (Nat.choose_le_two_pow n k)
  have log153 : Real.log ((n.choose k - 1 : ℕ) : ℝ) ≤ n := by
    rcases Nat.eq_zero_or_pos (n.choose k - 1) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact ha0
    · exact (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Nat.sub_le _ _)).trans f1
  have f4 : Real.log (n.choose k - 1).factorial ≤ 2 ^ n * n :=
    (logBd38 _).trans (mul_le_mul f5 log153 (Real.log_natCast_nonneg _) (by linarith))
  have pairEq_2 : (k : ℝ) ≤ n := by exact_mod_cast hk
  have valueEqZero_24 : (R : ℝ) ^ k ≤ (R : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hR) hk
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have b1A : (k : ℝ) * Real.log n.factorial ≤ n * (n : ℝ) ^ 2 := mul_le_mul pairEq_2 f3A hLogEqLogNatCastNonneg_8 ha0
  have b2A : (k : ℝ) * h₁ ≤ n * h₁ := mul_le_mul_of_nonneg_right pairEq_2 hh₁
  have b3A : ((n.choose k - 1 : ℕ) : ℝ) * (Real.log k.factorial + k * h₁) ≤
      2 ^ n * ((n : ℝ) ^ 2 + n * h₁) :=
    mul_le_mul f5 (add_le_add f2 b2A) (add_nonneg hLogEqLogNatCastNonneg_2 (mul_nonneg hk0Aux hh₁)) (by linarith)
  have b4A : (R : ℝ) ^ k * (Real.log (n.choose k) + Real.log k.factorial + k * h₁) ≤
      (R : ℝ) ^ n * (n + (n : ℝ) ^ 2 + n * h₁) :=
    mul_le_mul valueEqZero_24 (add_le_add (add_le_add f1 f2) b2A)
      (add_nonneg (add_nonneg hLogEqLogNatCastNonneg_3 hLogEqLogNatCastNonneg_2) (mul_nonneg hk0Aux hh₁)) (by linarith)
  have ptLePow : (k : ℝ) * ((R : ℝ) ^ n * (Real.log n.factorial + n * h₁)) ≤
      n * ((R : ℝ) ^ n * ((n : ℝ) ^ 2 + n * h₁)) :=
    mul_le_mul pairEq_2 (mul_le_mul_of_nonneg_left (add_le_add f3A le_rfl) (by linarith))
      (mul_nonneg (by linarith) (add_nonneg hLogEqLogNatCastNonneg_8 (mul_nonneg ha0 hh₁))) ha0
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 := ⟨_, rfl⟩
  have key : ∀ x y z : ℝ, 0 ≤ x → x ≤ (R : ℝ) ^ n + 1 → 0 ≤ y → y ≤ 2 ^ n → 0 ≤ z →
      z ≤ ((n : ℝ) + 1) ^ 3 → x * y * z ≤ P := fun x y z hx hxr hy hytImpl hz hza => by
    rw [hP]
    exact mul_le_mul (mul_le_mul hxr hytImpl hy (by linarith)) hza hz (by positivity)
  have z1A : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith
  have z2A : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith
  have powMemAddSubmonoid : (n : ℝ) ^ 3 ≤ ((n : ℝ) + 1) ^ 3 := pow_le_pow_left₀ ha0 (by linarith) 3
  have m1 := key 1 1 n zero_le_one (by linarith) zero_le_one ht1Aux ha0 z1A
  have prodEqMul := key 1 1 ((n : ℝ) ^ 2) zero_le_one (by linarith) zero_le_one ht1Aux (by positivity) z2A
  have maxLeMaxRightMap := key 1 1 ((n : ℝ) ^ 3) zero_le_one (by linarith) zero_le_one ht1Aux (by positivity) powMemAddSubmonoid
  have modelA := key 1 (2 ^ n) n zero_le_one (by linarith) (by linarith) le_rfl ha0 z1A
  have sizeAux := key 1 (2 ^ n) ((n : ℝ) ^ 2) zero_le_one (by linarith) (by linarith) le_rfl
    (by positivity) z2A
  have modelAux_3 := key ((R : ℝ) ^ n) 1 n (by linarith) (by linarith) zero_le_one ht1Aux ha0 z1A
  have lieAux_5 := key ((R : ℝ) ^ n) 1 ((n : ℝ) ^ 2) (by linarith) (by linarith) zero_le_one ht1Aux
    (by positivity) z2A
  have modelAux_4 := key ((R : ℝ) ^ n) 1 ((n : ℝ) ^ 3) (by linarith) (by linarith) zero_le_one ht1Aux
    (by positivity) powMemAddSubmonoid
  have hm1 := mul_le_mul_of_nonneg_right m1 hh₁
  have hltAux_2 := mul_le_mul_of_nonneg_right modelA hh₁
  have realAux_44 := mul_le_mul_of_nonneg_right modelAux_3 hh₁
  have hPowEqPowLtPowLeft := mul_le_mul_of_nonneg_right lieAux_5 hh₁
  have hgoal : 16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 * (1 + h₁) =
      16 * P * (1 + h₁) := by
    rw [hP]
    ring
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have houseAux_7 : 0 ≤ P * h₁ := mul_nonneg hP0 hh₁
  rw [hgoal]
  linarith [hP0, houseAux_7, hm1, hltAux_2, realAux_44, hPowEqPowLtPowLeft, m1, prodEqMul, maxLeMaxRightMap, modelA, sizeAux, modelAux_3, lieAux_5, modelAux_4, b1A, b2A, b3A, b4A, ptLePow, f4]
end Arithmetic.Roth.Subspace.CastNonneg
end
end

/- P.M89509 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix Filter Topology
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 由le_ciSup推出指数的上界。 -/
theorem expBound_20 (A : FCS K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K)
    (w : InfinitePlace K) (i : Fin n) :
    Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) ≤ infinitePlaceExp A b z :=
  le_trans (le_ciSup (f := fun i => Real.exp (-b w i) * w ((A.inf w *ᵥ z) i))
      (Set.finite_range _).bddAbove i)
    (le_ciSup (f := fun w => ⨆ i, Real.exp (-b w i) * w ((A.inf w *ᵥ z) i))
      (Set.finite_range _).bddAbove w)
/-- 改写后证明所需的c存在。 -/
theorem cNeSingle (A : FCS K n) (a : FinitePlace K → Fin n → ℕ) :
    ∃ c : K, c ≠ 0 ∧ ∀ j, Pi.single j c ∈ weierstrassPE A a := by
  classical
  set N : ℕ := ∏ u ∈ A.T, Ideal.absNorm u.maximalIdeal.asIdeal
  have inlInr : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ =>
    fun h => u.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have aevalAux_81 : ∀ v ∈ A.T, v (N : K) < 1 := by
    intro v hvAux
    have hmem : (N : 𝓞 K) ∈ v.maximalIdeal.asIdeal := by
      obtain ⟨c, hc⟩ : Ideal.absNorm v.maximalIdeal.asIdeal ∣ N := Finset.dvd_prod_of_mem _ hvAux
      rw [hc, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
    have h := (FinitePlace.norm_lt_one_iff_mem (K := K) (v := v.maximalIdeal) (N : 𝓞 K)).2 hmem
    rwa [FinitePlace.norm_embedding_eq, map_natCast] at h
  have hP : ∀ v : FinitePlace K, 0 < idealAbsNorm_2 v := fun v => by
    unfold idealAbsNorm_2
    exact_mod_cast Nat.pos_of_ne_zero fun h => v.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have htRank : ∀ᶠ e in atTop, ∀ v ∈ A.T, ∀ i j,
      v (A.fin v i j) * v (N : K) ^ e < idealAbsNorm_2 v ^ (-(a v i : ℤ)) := by
    rw [eventually_all_finset]
    intro v hvAux
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    have ht : Tendsto (fun e : ℕ => v (A.fin v i j) * v (N : K) ^ e) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (apply_nonneg v _) (aevalAux_81 v hvAux)).const_mul
        (v (A.fin v i j))
    exact ht.eventually (gt_mem_nhds (zpow_pos (hP v) _))
  obtain ⟨e, he⟩ := htRank.exists
  refine ⟨((N ^ e : ℕ) : K), Nat.cast_ne_zero.mpr (pow_ne_zero _ inlInr), fun j => ⟨?_, ?_⟩⟩
  · intro i
    rw [Pi.single_apply]
    split_ifs
    · exact isIntegral_natCast _
    · exact isIntegral_zero
  · intro v hvAux i
    have h1 : (A.fin v *ᵥ Pi.single j ((N ^ e : ℕ) : K)) i = A.fin v i j * (N : K) ^ e := by
      simp [Matrix.mulVec, dotProduct_single]
    rw [h1, map_mul, map_pow]
    exact (he v hvAux i j).le
/-- 用反证法证明所需的z存在。 -/
theorem zNotMemW_2 (A : FCS K n) (a : FinitePlace K → Fin n → ℕ)
    {W : Submodule K (Fin n → K)} (hW : W ≠ ⊤) : ∃ z ∈ weierstrassPE A a, z ∉ W := by
  classical
  obtain ⟨c, hc, hclAux⟩ := cNeSingle A a
  have hj : ∃ j : Fin n, (Pi.single j (1 : K) : Fin n → K) ∉ W := by
    by_contra h
    push Not at h
    apply hW
    rw [eq_top_iff, ← (Pi.basisFun K (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simpa using h j
  obtain ⟨j, hj⟩ := hj
  refine ⟨Pi.single j c, hclAux j, fun h => hj ?_⟩
  have h' : c • (Pi.single j (1 : K) : Fin n → K) ∈ W := by
    rwa [← Pi.single_smul, smul_eq_mul, mul_one]
  exact (Submodule.smul_mem_iff W hc).mp h'
/-- 逐步推得weierstrassPE。 -/
theorem maxLeMaxRightMem (A : FCS K n) (hA : ∀ w, IsUnit (A.inf w))
    (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ) (B : ℝ) :
    {z | z ∈ weierstrassPE A a ∧ infinitePlaceExp A b z ≤ B}.Finite := by
  set B' := max B 0
  have hB0 : 0 ≤ B' := le_max_right _ _
  set c : InfinitePlace K → Fin n → ℝ := fun w j =>
    ∑ i, w ((A.inf w)⁻¹ j i) * (Real.exp (b w i) * B')
  have hc0 : ∀ w j, 0 ≤ c w j := fun w j =>
    Finset.sum_nonneg fun i _ => mul_nonneg (apply_nonneg w _) (mul_nonneg (Real.exp_pos _).le hB0)
  set D : ℝ := ∑ w, ∑ j, c w j
  have hcoord : ∀ z, infinitePlaceExp A b z ≤ B → ∀ w j, w (z j) ≤ c w j := by
    intro z hz w j
    have hM : IsUnit (A.inf w).det := (Matrix.isUnit_iff_isUnit_det _).mp (hA w)
    have hz' : z = (A.inf w)⁻¹ *ᵥ (A.inf w *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
    have hi : ∀ i, w ((A.inf w *ᵥ z) i) ≤ Real.exp (b w i) * B' := by
      intro i
      have h1 := expBound_20 A b z w i
      have h2 : w ((A.inf w *ᵥ z) i) =
          Real.exp (b w i) * (Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [h2]
      exact mul_le_mul_of_nonneg_left (h1.trans (hz.trans (le_max_left _ _))) (Real.exp_pos _).le
    have hzjImpl : z j = ∑ i, (A.inf w)⁻¹ j i * (A.inf w *ᵥ z) i := by
      conv_lhs => rw [hz']
      rfl
    calc w (z j) = ‖w.embedding (∑ i, (A.inf w)⁻¹ j i * (A.inf w *ᵥ z) i)‖ := by
          rw [InfinitePlace.norm_embedding_eq, ← hzjImpl]
      _ ≤ ∑ i, ‖w.embedding ((A.inf w)⁻¹ j i * (A.inf w *ᵥ z) i)‖ := by
          rw [map_sum]
          exact norm_sum_le _ _
      _ = ∑ i, w ((A.inf w)⁻¹ j i) * w ((A.inf w *ᵥ z) i) := by
          simp only [map_mul, norm_mul, InfinitePlace.norm_embedding_eq]
      _ ≤ c w j := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hi i) (apply_nonneg w _)
  refine (Set.Finite.pi (t := fun _ : Fin n =>
      {x : K | IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ D})
      fun _ => Embeddings.finite_of_norm_le K ℂ D).subset ?_
  rintro z ⟨hzlImpl, hBBd8⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, forall_const]
  intro j
  refine ⟨hzlImpl.1 j, fun φ => ?_⟩
  rw [← InfinitePlace.apply]
  calc (InfinitePlace.mk φ) (z j) ≤ c (InfinitePlace.mk φ) j := hcoord z hBBd8 _ j
    _ ≤ ∑ j', c (InfinitePlace.mk φ) j' :=
        Finset.single_le_sum (fun j' _ => hc0 _ j') (Finset.mem_univ j)
    _ ≤ D := Finset.single_le_sum (f := fun w => ∑ j', c w j')
        (fun w _ => Finset.sum_nonneg fun j' _ => hc0 w j') (Finset.mem_univ _)
/-- 分情形证明所需的y存在。 -/
theorem existsSubsetExistsMinImage (A : FCS K n) (hA : ∀ w, IsUnit (A.inf w))
    (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
    {W : Submodule K (Fin n → K)} (hW : W ≠ ⊤) :
    ∃ y ∈ weierstrassPE A a, y ∉ W ∧ ∀ z ∈ weierstrassPE A a, z ∉ W → infinitePlaceExp A b y ≤ infinitePlaceExp A b z := by
  obtain ⟨z₀, hz₀, hFinitePlace_25⟩ := zNotMemW_2 A a hW
  have hfin : {z | (z ∈ weierstrassPE A a ∧ z ∉ W) ∧ infinitePlaceExp A b z ≤ infinitePlaceExp A b z₀}.Finite :=
    (maxLeMaxRightMem A hA a b (infinitePlaceExp A b z₀)).subset fun z hz => ⟨hz.1.1, hz.2⟩
  obtain ⟨y, ⟨⟨hy, hyWImpl⟩, hFinitePlace_24⟩, hminAux⟩ :=
    Set.exists_min_image _ (infinitePlaceExp A b) hfin ⟨z₀, ⟨hz₀, hFinitePlace_25⟩, le_rfl⟩
  refine ⟨y, hy, hyWImpl, fun z hz hzWImpl => ?_⟩
  by_cases h : infinitePlaceExp A b z ≤ infinitePlaceExp A b z₀
  · exact hminAux z ⟨⟨hz, hzWImpl⟩, h⟩
  · exact hFinitePlace_24.trans (not_le.mp h).le
/-- 定义submodAux_213的取值规则。 -/
def submodAux_213 (g : Submodule K (Fin n → K) → Fin n → K) : ℕ → Submodule K (Fin n → K)
  | 0 => ⊥
  | k + 1 => submodAux_213 g k ⊔ K ∙ g (submodAux_213 g k)
omit [NumberField K] in
/-- 由整数约束推出维数恒等式。 -/
theorem finrankEqK (g : Submodule K (Fin n → K) → Fin n → K)
    (hg : ∀ U : Submodule K (Fin n → K), U ≠ ⊤ → g U ∉ U) :
    ∀ k ≤ n, Module.finrank K (submodAux_213 g k) = k
  | 0, _ => finrank_bot K _
  | k + 1, hk => by
    have ih := finrankEqK g hg k (by omega)
    have hNeA : submodAux_213 g k ≠ ⊤ := by
      intro h
      rw [h, finrank_top, Module.finrank_fin_fun] at ih
      omega
    have hy := hg _ hNeA
    have hy0 : g (submodAux_213 g k) ≠ 0 := fun h => hy (h ▸ Submodule.zero_mem _)
    have hinf : submodAux_213 g k ⊓ K ∙ g (submodAux_213 g k) = ⊥ :=
      disjoint_iff.mp ((Submodule.disjoint_span_singleton' hy0).mpr hy)
    have h := Submodule.finrank_sup_add_finrank_inf_eq (submodAux_213 g k) (K ∙ g (submodAux_213 g k))
    rw [hinf, finrank_bot, add_zero, ih, finrank_span_singleton hy0] at h
    exact h
omit [NumberField K] in
/-- 用外延性验证maxIdealMem恒等式。 -/
theorem submodEq_53 (g : Submodule K (Fin n → K) → Fin n → K) :
    ∀ k ≤ n, maxIdealMem (fun i : Fin n => g (submodAux_213 g i.val)) k = submodAux_213 g k
  | 0, _ => by simp [maxIdealMem, submodAux_213]
  | k + 1, hk => by
    have ih := submodEq_53 g k (by omega)
    have hs : {j : Fin n | j.val < k + 1} = insert ⟨k, hk⟩ {j : Fin n | j.val < k} := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]
      omega
    unfold maxIdealMem at ih ⊢
    rw [hs, Set.image_insert_eq, Submodule.span_insert, ih, sup_comm]
    rfl
/-- 用外延性验证该结论。 -/
theorem infMatrixIsUnit : NumFieldFinitePlaceCond_7 := by
  intro n R K _ _ L T infinitePlaceAux_42 submoduleZMod_2 hF a b
  set A := FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2
  have hA : ∀ w, IsUnit (A.inf w) := fun w =>
    Matrix.linearIndependent_rows_iff_isUnit.mp (hF.1 w)
  have hex : ∀ U : Submodule K (Fin n → K), U ≠ ⊤ → ∃ y ∈ weierstrassPE A a, y ∉ U ∧
      ∀ z ∈ weierstrassPE A a, z ∉ U → infinitePlaceExp A b y ≤ infinitePlaceExp A b z :=
    fun U hU => existsSubsetExistsMinImage A hA a b hU
  choose! g hgl hgU finitePlace_25 using hex
  set x : Fin n → Fin n → K := fun i => g (submodAux_213 g i.val)
  have hrank := finrankEqK g hgU
  have hToBlocksEqSym := submodEq_53 g
  have hNeA : ∀ k < n, submodAux_213 g k ≠ ⊤ := by
    intro k hk h
    have := hrank k hk.le
    rw [h, finrank_top, Module.finrank_fin_fun] at this
    omega
  refine ⟨x, fun k => infinitePlaceExp A b (x k), ?_, fun k => ?_⟩
  · apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · have htop : submodAux_213 g n = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hrank n le_rfl, Module.finrank_fin_fun])
      have hr : Set.range x = x '' {j : Fin n | j.val < n} := by
        rw [← Set.image_univ]
        congr 1
        ext j
        simp
      rw [hr, ← htop, ← hToBlocksEqSym n le_rfl]
      rfl
    · simp
  · have hk := hNeA k.val k.isLt
    refine ⟨hgl _ hk, rfl, fun z hz hzf => ?_⟩
    rw [hToBlocksEqSym k.val k.isLt.le] at hzf
    exact finitePlace_25 _ hk z hz hzf
end Arithmetic.Roth.Subspace
end
end

/- P.M69344 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix Finset
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 逐步推得abv的上界。 -/
theorem abvLeFactorial_3 {A : Type*} [CommRing A] [Nontrivial A] (abv : AbsoluteValue A ℝ)
    (Y : Matrix (Fin n) (Fin n) A) (c l : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (hl : ∀ j, 0 ≤ l j)
    (hY : ∀ i j, abv (Y i j) ≤ c i * l j) :
    abv Y.det ≤ n.factorial * ((∏ i, c i) * ∏ j, l j) := by
  calc abv Y.det = abv (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, Y (σ i) i) :=
        congr_arg abv (det_apply _)
    _ ≤ ∑ σ : Equiv.Perm (Fin n), abv (Equiv.Perm.sign σ • ∏ i, Y (σ i) i) := abv.sum_le _ _
    _ = ∑ σ : Equiv.Perm (Fin n), ∏ i, abv (Y (σ i) i) :=
        sum_congr rfl fun σ _ => by rw [abv.map_units_int_smul, abv.map_prod]
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ∏ i, (c (σ i) * l i) :=
        sum_le_sum fun σ _ => prod_le_prod₀ (fun i _ => abv.nonneg _) fun i _ => hY _ _
    _ = ∑ _σ : Equiv.Perm (Fin n), (∏ i, c i) * ∏ j, l j := by
        refine sum_congr rfl fun σ _ => ?_
        rw [prod_mul_distrib, Equiv.prod_comp σ c]
    _ = n.factorial * ((∏ i, c i) * ∏ j, l j) := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
/-- 化简后证明和式的上界。 -/
private theorem sumLeM (v : FinitePlace K) {ι : Type*} (s : Finset ι) (f : ι → K) (M : ℝ)
    (hM : 0 ≤ M) (hf : ∀ i ∈ s, v (f i) ≤ M) : v (∑ i ∈ s, f i) ≤ M :=
  Finset.sum_induction f (fun y => v y ≤ M)
    (fun p q hp hq => (FinitePlace.add_le v p q).trans (max_le hp hq)) (by simpa using hM) hf
/-- 逐步推得Y.det的上界。 -/
private theorem detLeProd_2 (v : FinitePlace K) (Y : Matrix (Fin n) (Fin n) K) (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hY : ∀ i j, v (Y i j) ≤ c i) : v Y.det ≤ ∏ i, c i := by
  rw [det_apply]
  refine sumLeM v _ _ _ (prod_nonneg fun i _ => hc i) fun σ _ => ?_
  rw [FinitePlace.coe_apply, AbsoluteValue.map_units_int_smul, AbsoluteValue.map_prod]
  calc ∏ i, v.val (Y (σ i) i) ≤ ∏ i, c (σ i) :=
        prod_le_prod₀ (fun i _ => v.val.nonneg _) fun i _ => hY _ _
    _ = ∏ i, c i := Equiv.prod_comp σ c
/-- 改写后证明乘积的上界。 -/
theorem prodBound_18 {ι : Type*} (f : ι → ℝ) (hf : Function.HasFiniteMulSupport f)
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (T : Finset ι) : ∏ᶠ i, f i ≤ ∏ i ∈ T, f i := by
  classical
  have hsub : Function.mulSupport f ⊆ ↑(T ∪ Set.Finite.toFinset hf) := fun i hi =>
    Finset.mem_coe.2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset hf).2 hi))
  rw [finprod_eq_prod_of_mulSupport_subset f hsub,
    ← prod_sdiff (subset_union_left : T ⊆ T ∪ Set.Finite.toFinset hf)]
  exact mul_le_of_le_one_left (prod_nonneg fun i _ => h0 i)
    (prod_le_one₀ (fun i _ => h0 i) fun i _ => h1 i)
/-- 改写后证明至多为一。 -/
private theorem oneBound_9 (v : FinitePlace K) {α : K} (hα : IsIntegral ℤ α) : v α ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (⟨α, hα⟩ : 𝓞 K)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h
/-- 由idealAbsNorm_2推出idealAbsNorm_2大于一。 -/
theorem oneStrictBound_11 (v : FinitePlace K) : 1 < idealAbsNorm_2 v := by
  unfold idealAbsNorm_2
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
/-- 用外延性验证IsIntegral。 -/
theorem isIntegralDet_2 (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, IsIntegral ℤ (M i j)) :
    IsIntegral ℤ M.det := by
  let M' : Matrix (Fin n) (Fin n) (𝓞 K) := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hMulEqOne_2 : M = (algebraMap (𝓞 K) K).mapMatrix M' := by ext i j; rfl
  rw [hMulEqOne_2, ← RingHom.map_det]
  exact RingOfIntegers.isIntegral_coe _
/-- 改写后证明乘积至少为一。 -/
private theorem oneLeInfinitePlace_2 {α : K} (hα : IsIntegral ℤ α) (h0 : α ≠ 0) :
    1 ≤ ∏ w : InfinitePlace K, w α ^ w.mult := by
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hα)
  have hNeA : Algebra.norm ℚ α ≠ 0 := Algebra.norm_ne_zero_iff.mpr h0
  rw [InfinitePlace.prod_eq_abs_norm, ← hz]
  rw [← hz] at hNeA
  have hz0Aux : z ≠ 0 := by
    rintro rfl
    exact hNeA (map_zero _)
  have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz0Aux
  simp only [eq_intCast]
  exact_mod_cast h1
/-- 逐步推得维数至少为一。 -/
private theorem oneLeFinrank_8 {α : K} (hα : IsIntegral ℤ α) (h0 : α ≠ 0) {H : ℝ} (hH : 1 ≤ H)
    (hw : ∀ w : InfinitePlace K, w α ≤ H) (w₀ : InfinitePlace K) :
    1 ≤ H ^ Module.finrank ℚ K * w₀ α ^ w₀.mult := by
  classical
  have h1 := oneLeInfinitePlace_2 hα h0
  rw [← Finset.mul_prod_erase univ (fun w : InfinitePlace K => w α ^ w.mult) (mem_univ w₀)] at h1
  have h2 : ∏ w ∈ univ.erase w₀, w α ^ w.mult ≤ H ^ Module.finrank ℚ K := by
    calc ∏ w ∈ univ.erase w₀, w α ^ w.mult ≤ ∏ w ∈ univ.erase w₀, H ^ w.mult :=
          prod_le_prod₀ (fun w _ => pow_nonneg (w.1.nonneg _) _)
            fun w _ => pow_le_pow_left₀ (w.1.nonneg _) (hw w) _
      _ = H ^ ∑ w ∈ univ.erase w₀, w.mult := prod_pow_eq_pow_sum _ _ _
      _ ≤ H ^ ∑ w : InfinitePlace K, w.mult :=
          pow_le_pow_right₀ hH (sum_le_sum_of_subset (erase_subset _ _))
      _ = H ^ Module.finrank ℚ K := by rw [InfinitePlace.sum_mult_eq]
  calc (1 : ℝ) ≤ w₀ α ^ w₀.mult * ∏ w ∈ univ.erase w₀, w α ^ w.mult := h1
    _ ≤ w₀ α ^ w₀.mult * H ^ Module.finrank ℚ K :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (w₀.1.nonneg _) _)
    _ = H ^ Module.finrank ℚ K * w₀ α ^ w₀.mult := mul_comm _ _
/-- 改写后证明乘积恒等式。 -/
private theorem finitePlaceEqSpan {α : K} (h0 : α ≠ 0) :
    ∏ᶠ v : FinitePlace K, v α = (∏ w : InfinitePlace K, w α ^ w.mult)⁻¹ := by
  rw [FinitePlace.prod_eq_inv_abs_norm h0, InfinitePlace.prod_eq_abs_norm]
  push_cast
  rfl
/-- 由线性关系推出乘积至少为一。 -/
private theorem oneLeFinrank_6 {α : K} (hα : IsIntegral ℤ α) (h0 : α ≠ 0) {H : ℝ} (hH : 1 ≤ H)
    (hw : ∀ w : InfinitePlace K, w α ≤ H) (S : Finset (FinitePlace K)) :
    1 ≤ H ^ Module.finrank ℚ K * ∏ v ∈ S, v α := by
  have hF := prodBound_18 (fun v : FinitePlace K => v α)
    (FinitePlace.hasFiniteMulSupport h0) (fun v => v.val.nonneg _)
    (fun v => oneBound_9 v hα) S
  rw [finitePlaceEqSpan h0] at hF
  have hP : ∏ w : InfinitePlace K, w α ^ w.mult ≤ H ^ Module.finrank ℚ K := by
    calc ∏ w : InfinitePlace K, w α ^ w.mult ≤ ∏ w : InfinitePlace K, H ^ w.mult :=
          prod_le_prod₀ (fun w _ => pow_nonneg (w.1.nonneg _) _)
            fun w _ => pow_le_pow_left₀ (w.1.nonneg _) (hw w) _
      _ = H ^ Module.finrank ℚ K := by rw [prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hpos : 0 < ∏ w : InfinitePlace K, w α ^ w.mult :=
    lt_of_lt_of_le one_pos (oneLeInfinitePlace_2 hα h0)
  calc (1 : ℝ) = (∏ w : InfinitePlace K, w α ^ w.mult) * (∏ w : InfinitePlace K, w α ^ w.mult)⁻¹ :=
        (mul_inv_cancel₀ hpos.ne').symm
    _ ≤ H ^ Module.finrank ℚ K * ∏ v ∈ S, v α :=
        mul_le_mul hP hF (inv_nonneg.2 hpos.le) (pow_nonneg (by linarith) _)
/-- 由iSup_nonneg推出infinitePlaceExp非负。 -/
theorem valueNonneg_127 (A : FCS K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) :
    0 ≤ infinitePlaceExp A b z :=
  Real.iSup_nonneg fun w => Real.iSup_nonneg fun i =>
    mul_nonneg (Real.exp_pos _).le (w.1.nonneg _)
/-- 由expBound_20推出A.inf的上界。 -/
private theorem infLeExp (A : FCS K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K)
    (w : InfinitePlace K) (i : Fin n) :
    w ((A.inf w *ᵥ z) i) ≤ Real.exp (b w i) * infinitePlaceExp A b z := by
  have h := mul_le_mul_of_nonneg_left (expBound_20 A b z w i) (Real.exp_pos (b w i)).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h
/-- 整理多项式得属于A.T。 -/
theorem infinitePlaceLeFactorial (A : FCS K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hS : LinearIndependentLamCond A a b x lam) :
    (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * (∏ v ∈ A.T, v (A.fin v).det) *
        ∏ v ∈ A.T, ∏ i, idealAbsNorm_2 v ^ a v i ≤
      (n.factorial : ℝ) ^ Module.finrank ℚ K *
        Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) *
        (∏ j, lam j) ^ Module.finrank ℚ K := by
  classical
  obtain ⟨hli, hk⟩ := hS
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with hX
  have hXLeExp : IsUnit X := (linearIndependent_cols_iff_isUnit (A := X)).mp hli
  have hδ : X.det ≠ 0 := ((isUnit_iff_isUnit_det X).mp hXLeExp).ne_zero
  have hIsIntegralEq_20 : IsIntegral ℤ X.det := isIntegralDet_2 X fun i j => (hk j).1.1 i
  have hLamNonneg_2 : ∀ j, 0 ≤ lam j := fun j => by rw [(hk j).2.1]; exact valueNonneg_127 _ _ _
  have hmul : ∀ (M : Matrix (Fin n) (Fin n) K) i j, (M * X) i j = (M *ᵥ x j) i := by
    intro M i j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hX]
  have hinf : ∀ w : InfinitePlace K, w (A.inf w).det * w X.det ≤
      n.factorial * (Real.exp (∑ i, b w i) * ∏ j, lam j) := by
    intro w
    rw [← map_mul, ← det_mul]
    have h := abvLeFactorial_3 w.1 (A.inf w * X) (fun i => Real.exp (b w i)) lam
      (fun i => (Real.exp_pos _).le) hLamNonneg_2 fun i j => by
        rw [hmul, (hk j).2.1]
        exact infLeExp A b (x j) w i
    rwa [← Real.exp_sum] at h
  have hfin : ∀ v ∈ A.T, v (A.fin v).det * v X.det ≤ ∏ i, (idealAbsNorm_2 v ^ a v i)⁻¹ := by
    intro v hvAux
    rw [← map_mul, ← det_mul]
    refine detLeProd_2 v _ _ (fun i => inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg _) _))
      fun i j => ?_
    rw [hmul]
    have h := (hk j).1.2 v hvAux i
    rwa [show ∀ (x : ℝ) (j : ℤ), x ^ (-j) = (x ^ j)⁻¹ from fun x j => zpow_neg x j, zpow_natCast] at h
  set mvPolyAux_1033 := ∏ w : InfinitePlace K, w X.det ^ w.mult with hNatDegreeEq_4
  set detAux_26 := ∏ v ∈ A.T, v X.det with detAux_27
  set PT := ∏ v ∈ A.T, v (A.fin v).det with hPdimT
  set NT := ∏ v ∈ A.T, ∏ i, idealAbsNorm_2 v ^ a v i with cardAux_125
  have hLtOfLtOfLeEq_30 : 0 < mvPolyAux_1033 := lt_of_lt_of_le one_pos (oneLeInfinitePlace_2 hIsIntegralEq_20 hδ)
  have hF : mvPolyAux_1033⁻¹ ≤ detAux_26 := by
    have h := prodBound_18 (fun v : FinitePlace K => v X.det)
      (FinitePlace.hasFiniteMulSupport hδ) (fun v => v.val.nonneg _)
      (fun v => oneBound_9 v hIsIntegralEq_20) A.T
    rwa [finitePlaceEqSpan hδ] at h
  have hProdPosEq_2 : 0 < NT := prod_pos fun v _ => prod_pos fun i _ =>
    pow_pos (lt_trans one_pos (oneStrictBound_11 v)) _
  have hMvPolyDistinct_8 : 0 ≤ PT := prod_nonneg fun v _ => v.val.nonneg _
  have eReal_10 : PT * detAux_26 ≤ NT⁻¹ := by
    rw [hPdimT, detAux_27, ← prod_mul_distrib, cardAux_125, ← prod_inv_distrib]
    refine prod_le_prod₀ (fun v _ => mul_nonneg (v.val.nonneg _) (v.val.nonneg _)) fun v hvAux => ?_
    rw [← prod_inv_distrib]
    exact hfin v hvAux
  have hadmAux : PT * NT ≤ mvPolyAux_1033 := by
    have h1 : PT * NT * mvPolyAux_1033⁻¹ ≤ 1 := by
      calc PT * NT * mvPolyAux_1033⁻¹ ≤ PT * NT * detAux_26 :=
            mul_le_mul_of_nonneg_left hF (mul_nonneg hMvPolyDistinct_8 hProdPosEq_2.le)
        _ = (PT * detAux_26) * NT := by ring
        _ ≤ NT⁻¹ * NT := mul_le_mul_of_nonneg_right eReal_10 hProdPosEq_2.le
        _ = 1 := inv_mul_cancel₀ hProdPosEq_2.ne'
    have h2 := mul_le_mul_of_nonneg_right h1 hLtOfLtOfLeEq_30.le
    rwa [mul_assoc, inv_mul_cancel₀ hLtOfLtOfLeEq_30.ne', mul_one, one_mul] at h2
  have frobLim : (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * mvPolyAux_1033 ≤
      ∏ w : InfinitePlace K,
        ((n.factorial : ℝ) * (Real.exp (∑ i, b w i) * ∏ j, lam j)) ^ w.mult := by
    rw [hNatDegreeEq_4, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun w _ => mul_nonneg (pow_nonneg (w.1.nonneg _) _)
      (pow_nonneg (w.1.nonneg _) _)) fun w _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (w.1.nonneg _) (w.1.nonneg _)) (hinf w) _
  have hRHSImpl : ∏ w : InfinitePlace K,
        ((n.factorial : ℝ) * (Real.exp (∑ i, b w i) * ∏ j, lam j)) ^ w.mult =
      (n.factorial : ℝ) ^ Module.finrank ℚ K *
        Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) *
        (∏ j, lam j) ^ Module.finrank ℚ K := by
    simp_rw [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      ← Real.exp_nat_mul, ← Real.exp_sum]
    ring
  calc (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * PT * NT
      = (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * (PT * NT) := by ring
    _ ≤ (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * mvPolyAux_1033 :=
        mul_le_mul_of_nonneg_left hadmAux (prod_nonneg fun w _ => pow_nonneg (w.1.nonneg _) _)
    _ ≤ _ := frobLim
    _ = _ := hRHSImpl
/-- 逐步推得Matrix.of的上界。 -/
private theorem matrixLeFactorial_4 {R : ℕ} {L : Fin R → Fin n → K} {h₁ : ℝ} (hL : IsIntegralHouseCond L h₁)
    (J : Fin n → Fin R) (w : InfinitePlace K) :
    w (Matrix.of fun i j => L (J i) j).det ≤ n.factorial * Real.exp (n * h₁) := by
  have h := det_le (A := Matrix.of fun i j => L (J i) j) (abv := w.1) (x := Real.exp h₁)
    fun i j => by
      calc w.1 (L (J i) j) = ‖w.embedding (L (J i) j)‖ :=
            (InfinitePlace.norm_embedding_eq w _).symm
        _ ≤ house (L (J i) j) := norm_embedding_le_house _ _
        _ ≤ Real.exp h₁ := (hL (J i) j).2
  rw [Fintype.card_fin, nsmul_eq_mul, ← Real.exp_nat_mul] at h
  exact h
/-- 整理多项式得指数至少为一。 -/
theorem oneLeFactorial_2 {R : ℕ} (L : Fin R → Fin n → K) (h₁ : ℝ) (hL : IsIntegralHouseCond L h₁)
    (hh : 0 ≤ h₁) (T : Finset (FinitePlace K)) (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R)
    (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) (hF : Frames L T infinitePlaceAux_42 submoduleZMod_2) :
    1 ≤ ((n.factorial : ℝ) * Real.exp (n * h₁)) ^
        (Module.finrank ℚ K * Module.finrank ℚ K + Module.finrank ℚ K * R ^ n) *
      ((∏ w : InfinitePlace K, w ((FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2).inf w).det ^ w.mult) *
        ∏ v ∈ T, v ((FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2).fin v).det) := by
  classical
  set d := Module.finrank ℚ K with hd
  set H : ℝ := n.factorial * Real.exp (n * h₁) with hH
  have exp149 : 1 ≤ H := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n))
    (Real.one_le_exp (by positivity))
  have hdetAux : ∀ J : Fin n → Fin R, ((∃ w : InfinitePlace K, infinitePlaceAux_42 w = J) ∨ ∃ v ∈ T, submoduleZMod_2 v = J) →
      (Matrix.of fun i j => L (J i) j).det ≠ 0 := by
    rintro J (⟨w, rfl⟩ | ⟨v, hvAux, rfl⟩)
    · exact ((isUnit_iff_isUnit_det _).mp ((linearIndependent_rows_iff_isUnit
        (A := Matrix.of fun i j => L (infinitePlaceAux_42 w i) j)).mp (hF.1 w))).ne_zero
    · exact ((isUnit_iff_isUnit_det _).mp ((linearIndependent_rows_iff_isUnit
        (A := Matrix.of fun i j => L (submoduleZMod_2 v i) j)).mp (hF.2 v hvAux))).ne_zero
  have hint : ∀ J : Fin n → Fin R, IsIntegral ℤ (Matrix.of fun i j => L (J i) j).det :=
    fun J => isIntegralDet_2 _ fun i j => (hL (J i) j).1
  have hcard : Fintype.card (InfinitePlace K) ≤ d := by
    rw [hd, ← InfinitePlace.sum_mult_eq, Fintype.card_eq_sum_ones]
    exact sum_le_sum fun w _ => Nat.succ_le_of_lt InfinitePlace.mult_pos
  have hI : 1 ≤ H ^ (d * d) *
      ∏ w : InfinitePlace K, w ((FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2).inf w).det ^ w.mult := by
    have h1 : ∀ w : InfinitePlace K,
        1 ≤ H ^ d * w ((FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2).inf w).det ^ w.mult :=
      fun w => oneLeFinrank_8 (hint (infinitePlaceAux_42 w)) (hdetAux _ (Or.inl ⟨w, rfl⟩)) exp149
        (fun w' => matrixLeFactorial_4 hL (infinitePlaceAux_42 w) w') w
    have h2 : (1 : ℝ) ≤ ∏ w : InfinitePlace K,
        H ^ d * w ((FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2).inf w).det ^ w.mult := by
      exact one_le_prod₀ fun w _ => h1 w
    calc (1 : ℝ) ≤ ∏ w : InfinitePlace K,
          H ^ d * w ((FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2).inf w).det ^ w.mult := h2
      _ = (H ^ d) ^ Fintype.card (InfinitePlace K) *
          ∏ w : InfinitePlace K, w ((FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2).inf w).det ^ w.mult := by
          rw [prod_mul_distrib, prod_const, card_univ]
      _ ≤ H ^ (d * d) *
          ∏ w : InfinitePlace K, w ((FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2).inf w).det ^ w.mult := by
          refine mul_le_mul_of_nonneg_right ?_
            (prod_nonneg fun w _ => pow_nonneg (w.1.nonneg _) _)
          rw [← pow_mul]
          exact pow_le_pow_right₀ exp149 (Nat.mul_le_mul_left _ hcard)
  have hT : 1 ≤ H ^ (d * R ^ n) * ∏ v ∈ T, v ((FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2).fin v).det := by
    set α : (Fin n → Fin R) → K := fun J => (Matrix.of fun i j => L (J i) j).det with hα
    have hSLeUniv : ∏ v ∈ T, v ((FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2).fin v).det =
        ∏ J ∈ T.image submoduleZMod_2, ∏ v ∈ T with submoduleZMod_2 v = J, v (α J) := by
      rw [← prod_fiberwise_of_maps_to (g := submoduleZMod_2) (t := T.image submoduleZMod_2)
        (fun v hvAux => mem_image_of_mem submoduleZMod_2 hvAux)]
      refine prod_congr rfl fun J _ => prod_congr rfl fun v hvAux => ?_
      show v (Matrix.of fun i j => L (submoduleZMod_2 v i) j).det = v (α J)
      rw [(mem_filter.1 hvAux).2]
    have hJA : ∀ J ∈ T.image submoduleZMod_2, 1 ≤ H ^ d * ∏ v ∈ T with submoduleZMod_2 v = J, v (α J) := by
      intro J hJA
      obtain ⟨v, hvAux, rfl⟩ := mem_image.1 hJA
      exact oneLeFinrank_6 (hint (submoduleZMod_2 v)) (hdetAux _ (Or.inr ⟨v, hvAux, rfl⟩)) exp149
        (fun w => matrixLeFactorial_4 hL (submoduleZMod_2 v) w) _
    have h2 : (1 : ℝ) ≤ ∏ J ∈ T.image submoduleZMod_2, H ^ d * ∏ v ∈ T with submoduleZMod_2 v = J, v (α J) := by
      exact one_le_prod₀ hJA
    have hcardTImpl : (T.image submoduleZMod_2).card ≤ R ^ n := by
      calc (T.image submoduleZMod_2).card ≤ Fintype.card (Fin n → Fin R) := card_le_univ _
        _ = R ^ n := by simp [Fintype.card_fun, Fintype.card_fin]
    rw [hSLeUniv]
    calc (1 : ℝ) ≤ ∏ J ∈ T.image submoduleZMod_2, H ^ d * ∏ v ∈ T with submoduleZMod_2 v = J, v (α J) := h2
      _ = (H ^ d) ^ (T.image submoduleZMod_2).card *
          ∏ J ∈ T.image submoduleZMod_2, ∏ v ∈ T with submoduleZMod_2 v = J, v (α J) := by
          rw [prod_mul_distrib, prod_const]
      _ ≤ H ^ (d * R ^ n) * ∏ J ∈ T.image submoduleZMod_2, ∏ v ∈ T with submoduleZMod_2 v = J, v (α J) := by
          refine mul_le_mul_of_nonneg_right ?_
            (prod_nonneg fun J _ => prod_nonneg fun v _ => v.val.nonneg _)
          rw [← pow_mul]
          exact pow_le_pow_right₀ exp149 (Nat.mul_le_mul_left _ hcardTImpl)
  calc (1 : ℝ) ≤ (H ^ (d * d) *
        ∏ w : InfinitePlace K, w ((FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2).inf w).det ^ w.mult) *
        (H ^ (d * R ^ n) * ∏ v ∈ T, v ((FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2).fin v).det) :=
        one_le_mul_of_one_le_of_one_le hI hT
    _ = _ := by rw [pow_add]; ring
end Arithmetic.Roth.Subspace
end
end
