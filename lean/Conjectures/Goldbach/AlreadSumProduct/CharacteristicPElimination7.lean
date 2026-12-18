import Conjectures.Goldbach.AlreadSumProduct.SumProductEstimates10
import Conjectures.Goldbach.AlreadSumProduct.EtaleCoordinateSystems
import Conjectures.Goldbach.AlreadSumProduct.PlaceDeformations2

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

/-! 在正特征下利用权与次数逐步消元。研究正则参数化在代入和求导下的变化。估计增长函数的指数。 -/

/- P.M11140 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond
open AbcStatement MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)
namespace LiftCond_6
/-- 取值为 sumAlgEquiv ℤ ι π (rename Sum.swap Q)。 -/ def mvPolyAux_202 {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial π ℤ) :=
  sumAlgEquiv ℤ ι π (rename Sum.swap Q)
/-- 给出 subst p Q 的等价表达式。 -/ theorem aevalEq_76 {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ) :
    subst p Q = map (aeval p).toRingHom (mvPolyAux_202 Q) := by
  unfold subst mvPolyAux_202
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k hP =>
    simp only [map_mul, hP]
    congr 1
    rcases k with k | i <;> simp
/-- 给出 (subst p Q).coeff m 的等价表达式。 -/ theorem coeffEqAeval_2 {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ) (m : ι →₀ ℕ) :
    (subst p Q).coeff m = aeval p ((mvPolyAux_202 Q).coeff m) := by
  rw [aevalEq_76, coeff_map]
  rfl
/-- 化简左端为 V.coeff (Finsupp.sumElim β γ)。 -/ theorem sumAlgEquivEqCoeff {R S₁ S₂ : Type} [CommSemiring R] (V : MvPolynomial (S₁ ⊕ S₂) R)
    (β : S₁ →₀ ℕ) (γ : S₂ →₀ ℕ) :
    ((sumAlgEquiv R S₁ S₂ V).coeff β).coeff γ = V.coeff (Finsupp.sumElim β γ) := by
  simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]
/-- 给出 (Finsupp.sumElim β γ).degree 的等价表达式。 -/ theorem finsuppEqDegree_2 {S₁ S₂ : Type} (β : S₁ →₀ ℕ) (γ : S₂ →₀ ℕ) :
    (Finsupp.sumElim β γ).degree = β.degree + γ.degree := by
  have hsplit : Finsupp.sumElim β γ = β.mapDomain Sum.inl + γ.mapDomain Sum.inr := by
    ext (x | x) <;> simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]
  rw [hsplit, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain]
/-- 以 V.totalDegree 作为系数的上界。 -/ theorem sumAlgEquivLeTotalDegree {R S₁ S₂ : Type} [CommSemiring R] (V : MvPolynomial (S₁ ⊕ S₂) R)
    (β : S₁ →₀ ℕ) : ((sumAlgEquiv R S₁ S₂ V).coeff β).totalDegree ≤ V.totalDegree := by
  refine Finset.sup_le fun γ hγ => ?_
  rw [mem_support_iff, sumAlgEquivEqCoeff] at hγ
  have hle : (Finsupp.sumElim β γ).degree ≤ V.totalDegree := le_totalDegree (mem_support_iff.2 hγ)
  rw [finsuppEqDegree_2] at hle
  change γ.degree ≤ _
  omega
/-- 由外延性得 (mvPolyAux_202 Q).coeff m = 0。 -/ theorem mvPolyEqZero_11 {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) (m : ι →₀ ℕ) (i : ι)
    (hm : Q.totalDegree < m i) : (mvPolyAux_202 Q).coeff m = 0 := by
  ext γ
  have key : (rename Sum.swap Q).coeff (Finsupp.sumElim m γ) = 0 := by
    by_contra h
    have h1 : (Finsupp.sumElim m γ).degree ≤ (rename Sum.swap Q).totalDegree := le_totalDegree (mem_support_iff.2 h)
    have h2 := totalDegree_rename_le Sum.swap Q
    have h3 := Finsupp.le_degree (Sum.inl i) (Finsupp.sumElim m γ)
    simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h3
    omega
  simpa [mvPolyAux_202, MvPolyBddDegreeCond.sumAlgEquivEqCoeff] using key
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeMvPoly_12 {π ι : Type} {g : ℕ} {Q : MvPolynomial (π ⊕ ι) ℤ} (hQ : BddDegA g Q)
    (m : ι →₀ ℕ) : BddDegA g ((mvPolyAux_202 Q).coeff m) :=
  MvPolyBddDegreeCond.boundedDegreeSumAlgEquiv (MvPolyBddDegreeCond.boundedDegreeRename hQ _) m
/-- 用矩阵定义 matrixMvPoly_11。 -/ def matrixMvPoly_11 {ι F : Type} [CommRing F] (T : Finset ι) (q : ι → MvPolynomial ι F) :
    Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι F) :=
  Matrix.of fun i j => pderiv (j : ι) (q i)
/-- 证明 ∑ l, f l = ∑ j : {i // i ∉ T}, f j。 -/ theorem sumEq_39 {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] (T : Finset ι)
    (f : ι → F) (hf : ∀ l ∈ T, f l = 0) : ∑ l, f l = ∑ j : {i // i ∉ T}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f]
  simp [hf]
/-- 证明 aeval x (matrixMvPoly_11 T q).det 非零。 -/ theorem aevalNeZero_27 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (q : ι → MvPolynomial ι F) (x : ι → F) (hx : AevalPderivCond T q x) : aeval x (matrixMvPoly_11 T q).det ≠ 0 := by
  intro hdetAux
  set M := (matrixMvPoly_11 T q).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← hdetAux, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, hv0Aux, hvAux⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [sumEq_39 T _ fun l hl => by simp [w, hl]]
    have hviImpl := congrFun hvAux ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, matrixMvPoly_11, Matrix.of_apply,
      Pi.zero_apply] at hviImpl
    rw [← hviImpl]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine hv0Aux (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this
/-- 选取满足所列约束的 D。 -/ theorem derivationEqDet {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (q : ι → MvPolynomial ι F) : ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι F) (MvPolynomial ι F),
      ∀ k j : {i // i ∉ T}, D k (q j) = if k = j then (matrixMvPoly_11 T q).det else 0 := by
  refine ⟨fun k => ∑ l, (matrixMvPoly_11 T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ, fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (matrixMvPoly_11 T q)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (matrixMvPoly_11 T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ) (q j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  change (∑ l, (matrixMvPoly_11 T q).adjugate l k * matrixMvPoly_11 T q j l) = _
  rw [Finset.sum_congr rfl (fun l _ => mul_comm _ (matrixMvPoly_11 T q j l)), h]
  by_cases hkj : k = j
  · subst hkj
    simp
  · simp [hkj, Ne.symm hkj]
/-- 给出代入值的等价表达式。 -/ theorem evalEqAeval_2 {N R ι F : Type} [CommRing F] (z : N → MvPolynomial ι F) (e : R → ι)
    (W : MvPolynomial (N ⊕ R) F) :
    eval z (map (rename e).toRingHom (sumAlgEquiv F N R W)) = aeval (Sum.elim z fun r => X (e r)) W := by
  induction W using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P n hP =>
    simp only [map_mul, hP]
    congr 1
    rcases n with n | r <;> simp
/-- 由 symm 构造 stageMultiplicity。 -/ def stageMultiplicity {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} (β : κ → Fin (D + 1)) : κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (β j : ℕ)
/-- 证明单射性。 -/ theorem injectiveAux_65 {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} :
    Function.Injective (stageMultiplicity : (κ → Fin (D + 1)) → κ →₀ ℕ) := fun β β' h =>
  funext fun j => Fin.ext (by simpa [stageMultiplicity] using DFunLike.congr_fun h j)
/-- 用有限和定义 mvPolyAux_203。 -/ def mvPolyAux_203 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ} (a : (κ → Fin (D + 1)) → F) :
    MvPolynomial κ F :=
  ∑ β, monomial (stageMultiplicity β) (a β)
/-- 化简左端为 a β。 -/ theorem mvPolyEq_121 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ} (a : (κ → Fin (D + 1)) → F)
    (β : κ → Fin (D + 1)) : (mvPolyAux_203 a).coeff (stageMultiplicity β) = a β := by
  classical
  rw [mvPolyAux_203, coeff_sum, Finset.sum_eq_single β]
  · simp
  · intro β' _ hβ'
    rw [coeff_monomial]
    exact ite_eq_right_iff.2 fun h => absurd (injectiveAux_65 h) hβ'
  · simp
/-- 分类得所列情形至少成立一种。 -/ theorem mvPolyEq_285 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ} (a : (κ → Fin (D + 1)) → F)
    (α : κ →₀ ℕ) : (mvPolyAux_203 a).coeff α = 0 ∨ ∃ β, (mvPolyAux_203 a).coeff α = a β := by
  classical
  by_cases h : ∃ β : κ → Fin (D + 1), stageMultiplicity β = α
  · obtain ⟨β, rfl⟩ := h
    exact .inr ⟨β, mvPolyEq_121 a β⟩
  · refine .inl ?_
    rw [mvPolyAux_203, coeff_sum]
    exact Finset.sum_eq_zero fun β _ => by
      rw [coeff_monomial]
      exact ite_eq_right_iff.2 fun h' => (h ⟨β, h'⟩).elim
/-- 估计 (mvPolyAux_203 a).totalDegree 的上界。 -/ theorem mvPolyLeCard_7 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) : (mvPolyAux_203 a).totalDegree ≤ card κ * D := by
  classical
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun β _ => (totalDegree_monomial_le _ _).trans ?_)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ j, (stageMultiplicity β) j = ∑ j, (β j : ℕ) := by simp [stageMultiplicity]
    _ ≤ ∑ _j : κ, D := Finset.sum_le_sum fun j _ => Nat.lt_succ_iff.1 (β j).2
    _ = card κ * D := by simp
/-- 给出 aeval v (mvPolyAux_203 a) 的等价表达式。 -/ theorem aevalEqSum_2 {κ F A : Type} [Fintype κ] [DecidableEq κ] [CommRing F] [CommRing A] [Algebra F A] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) (v : κ → A) :
    aeval v (mvPolyAux_203 a) = ∑ β, a β • ∏ j, v j ^ (β j : ℕ) := by
  simp [mvPolyAux_203, aeval_monomial, Finsupp.prod_fintype, stageMultiplicity, Algebra.smul_def]
/-- 证明 mvPolyAux_203 a 非零。 -/ theorem mvPolyNeZero_9 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ} {a : (κ → Fin (D + 1)) → F}
    (ha : a ≠ 0) : mvPolyAux_203 a ≠ 0 := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 ha
  intro h
  have hc := mvPolyEq_121 a β
  rw [h] at hc
  exact hβ (by simpa using hc.symm)
/-- 按构造子分别给出 fieldEqRange 的值。 -/ def fieldEqRange {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr o => X (.inr (o.elim l Subtype.val))
/-- 取值为 ∏ j, fieldEqRange T ρ l j ^ (β j : ℕ)。 -/ def mvPolyAux_671 {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) : MvPolynomial (π ⊕ ι) ℤ :=
  ∏ j, fieldEqRange T ρ l j ^ (β j : ℕ)
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeNotMemMvPoly_2 {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {g D : ℕ} (hg : 1 ≤ g) (hρ : ∀ i, BddDegA g (ρ i))
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    BddDegA (card ({i // i ∉ T} ⊕ Option T) * (D * g)) (mvPolyAux_671 T ρ l β) := by
  have hgen : ∀ j, BddDegA g (fieldEqRange T ρ l j) := by
    rintro (i | o)
    · exact hρ i
    · exact MvPolyBddDegreeCond.boundedDegree hg (MvPolyBddDegreeCond.boundedDegreeMvPoly _)
  have := MvPolyBddDegreeCond.boundedDegreeMembership_3 Finset.univ (fun j => fieldEqRange T ρ l j ^ (β j : ℕ)) fun j _ =>
    MvPolyBddDegreeCond.boundedDegree (Nat.mul_le_mul_right g (Nat.lt_succ_iff.1 (β j).2))
      (MvPolyBddDegreeCond.boundedDegree_4 (hgen j) (β j : ℕ))
  simpa [mvPolyAux_671] using this
/-- 给出 subst p (mvPolyAux_671 T ρ l β) 的等价表达式。 -/ theorem mvPolyEqElim_2 {π ι F : Type} [Fintype ι] [DecidableEq ι] [CommRing F] (p : π → F) (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {D : ℕ} (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    subst p (mvPolyAux_671 T ρ l β) = ∏ j, Sum.elim (fun i : {i // i ∉ T} => subst p (ρ i))
      (fun o : Option T => X (o.elim l Subtype.val)) j ^ (β j : ℕ) := by
  simp only [subst, mvPolyAux_671, map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases j with i | o <;> simp [fieldEqRange]
/-- 选取 a 使 a ≠ 0。 -/ theorem actEqY {ι E F : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [Field F] (ε : E → MvPolynomial ι F)
    (n : ℕ) (hε : ∀ β (m : ι →₀ ℕ) i, n < m i → (ε β).coeff m = 0) (hcard : card (ι → Fin (n + 1)) < card E) :
    ∃ a : E → F, a ≠ 0 ∧ ∑ β, a β • ε β = 0 := by
  classical
  set M : Matrix (ι → Fin (n + 1)) E F := Matrix.of fun m β => (ε β).coeff (stageMultiplicity m)
  have hkerAux : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fintype_fun_eq_card] using hcard)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerAux
  refine ⟨a, ha0, ?_⟩
  ext m
  rw [coeff_sum]
  refine (?_ : _ = (0 : F)).trans (by simp)
  by_cases hm : ∀ i, m i ≤ n
  · have hme : m = stageMultiplicity fun i => (⟨m i, Nat.lt_succ_of_le (hm i)⟩ : Fin (n + 1)) := by
      ext i; simp [stageMultiplicity]
    have := congrFun (LinearMap.mem_ker.1 ha) fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
    rw [hme]
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using this
  · simp only [not_forall, not_le] at hm
    obtain ⟨i, hi⟩ := hm
    exact Finset.sum_eq_zero fun β _ => by rw [coeff_smul, hε β m i hi, smul_zero]
/-- 证明 ht y 非负。 -/ theorem valNonneg2 {F : Type} [Field F] [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)
/-- 证明 ht (0 : F) = 0。 -/ theorem valueEqZero_19 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht]
/-- 证明条件 MvPolyAevalCond_2。 -/ theorem cardGtElim_2 {π ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [NumberField F] (p : π → F)
    (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F) (l : ι) {D : ℕ}
    (a : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → F) (r : ℝ) (hx : AevalPderivCond T (fun i => subst p (ρ i)) x)
    (ha : a ≠ 0) (hr : ∀ β, ht (a β) ≤ r) (hr0 : 0 ≤ r)
    (hsum : ∑ β, a β • subst p (mvPolyAux_671 T ρ l β) = 0) :
    MvPolyAevalCond_2 (card ({i // i ∉ T} ⊕ Option T) * D) r fun o : Option T => o.elim (x l) fun t => x t := by
  set q : ι → MvPolynomial ι F := fun i => subst p (ρ i) with hq
  set e : Option T → ι := fun o => o.elim l Subtype.val with he
  set W := mvPolyAux_203 a with hWdef
  have hW : aeval (Sum.elim (fun j : {i // i ∉ T} => q j) fun o => X (e o)) W = 0 := by
    rw [hWdef, aevalEqSum_2, ← hsum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [mvPolyEqElim_2]
  set W' := sumAlgEquiv F {i // i ∉ T} (Option T) W with hW'
  have hNeA : W' ≠ 0 := fun h => mvPolyNeZero_9 ha ((sumAlgEquiv F _ _).injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ, hminAux⟩ := W'.support.exists_min_image Finsupp.degree (support_nonempty.2 hNeA)
  obtain ⟨KillKillData, hDr⟩ := derivationEqDet T q
  have key := Arithmetic.Variants.TupleHeightInequality.CardAbs.absurdMemSupportIff (MvPolynomial ι F) F {i // i ∉ T}
    (aeval x).toRingHom (fun j => q j) (matrixMvPoly_11 T q).det KillKillData (map (rename e).toRingHom W') β
    (fun j => hx.1 j j.2) (aevalNeZero_27 T q x hx) hDr
    (by rw [hW', evalEqAeval_2]; exact hW) (fun β' hβ' => hminAux β' (support_map_subset _ _ hβ'))
  refine ⟨W'.coeff β, mem_support_iff.1 hβ, ?_, fun α => ?_, ?_⟩
  · exact (sumAlgEquivLeTotalDegree W β).trans (mvPolyLeCard_7 a)
  · rw [hW', sumAlgEquivEqCoeff]
    rcases mvPolyEq_285 a (Finsupp.sumElim β α) with h | ⟨β', h⟩
    · rw [h, valueEqZero_19]; exact hr0
    · rw [h]; exact hr β'
  · rw [coeff_map] at key
    change aeval x (rename e (W'.coeff β)) = 0 at key
    rw [aeval_rename] at key
    have hptAux : (fun o : Option T => o.elim (x l) fun t => x t) = x ∘ e := by
      funext o
      cases o <;> rfl
    rw [← coe_aeval_eq_eval, hptAux]
    exact key
end LiftCond_6
open LiftCond_6 in
/-- 证明条件 LiftCond_6。 -/ theorem hcardCardPosIff_2 : LiftCond_6 := by
  classical
  intro G G' hL hK g F π ι _ _ _ _ p T ρ x hcard hρ hx l
  have hG := hL.1
  have hg1 : 1 ≤ g := (Fintype.card_pos_iff.2 ⟨l⟩).trans_le hcard
  have hJA : card ({i // i ∉ T} ⊕ Option T) = card ι + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
    have := T.card_le_univ
    omega
  set sr20 := card ({i // i ∉ T} ⊕ Option T) with hcJ
  set D := (sr20 * g + 1) ^ card ι with hD
  set n := sr20 * (D * g) with hn
  have hbdAux : ∀ β : {i // i ∉ T} ⊕ Option T → Fin (D + 1), BddDegA n (mvPolyAux_671 T ρ l β) :=
    fun β => boundedDegreeNotMemMvPoly_2 T ρ l hg1 hρ β
  set A : (ι →₀ ℕ) → ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → MvPolynomial π ℤ :=
    fun m β => (mvPolyAux_202 (mvPolyAux_671 T ρ l β)).coeff m with hA
  have hAevalEqMvPoly_3 : ∀ m β, aeval p (A m β) = (subst p (mvPolyAux_671 T ρ l β)).coeff m :=
    fun m β => (coeffEqAeval_2 _ _ _).symm
  have hcountA : card (ι → Fin (n + 1)) < card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hle : n + 1 ≤ (sr20 * g + 1) * (D + 1) := by
      calc n + 1 ≤ sr20 * (D * g) + (sr20 * g + D + 1) := by omega
        _ = (sr20 * g + 1) * (D + 1) := by ring
    calc (n + 1) ^ card ι ≤ ((sr20 * g + 1) * (D + 1)) ^ card ι := Nat.pow_le_pow_left hle _
      _ = D * (D + 1) ^ card ι := by rw [mul_pow]
      _ < (D + 1) * (D + 1) ^ card ι := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D) (by positivity)
      _ = (D + 1) ^ sr20 := by rw [hJA, pow_succ']
  obtain ⟨a₀, ha₀, hInfinitePlaceEqLog⟩ := actEqY (fun β => subst p (mvPolyAux_671 T ρ l β)) n
    (fun β m i hi => by rw [coeffEqAeval_2, mvPolyEqZero_11 _ m i ((hbdAux β).1.trans_lt hi), map_zero])
    hcountA
  have hex : ∃ a : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → F, a ≠ 0 ∧
      ∀ m, ∑ β, aeval p (A m β) * a β = 0 := by
    refine ⟨a₀, ha₀, fun m => ?_⟩
    have := congrArg (fun P : MvPolynomial ι F => P.coeff m) hInfinitePlaceEqLog
    rw [coeff_sum] at this
    have h0 : (0 : MvPolynomial ι F).coeff m = 0 := by simp
    rw [h0] at this
    rw [← this]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, hAevalEqMvPoly_3, mul_comm]
  set g₁ := (D + 1) ^ sr20 + n with hg₁
  obtain ⟨a, ha, hRkE, hEval6⟩ := hK g₁ F π (ι →₀ ℕ) _ p A
    (by simp only [Fintype.card_fun, Fintype.card_fin, hg₁]; convert Nat.le_add_right _ n using 2)
    (fun m β => MvPolyBddDegreeCond.boundedDegree (by omega) (boundedDegreeMvPoly_12 (hbdAux β) m)) hex
  have hsum : ∑ β, a β • subst p (mvPolyAux_671 T ρ l β) = 0 := by
    ext m
    rw [coeff_sum]
    refine (?_ : _ = (0 : F)).trans (by simp)
    rw [← hEval6 m]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, hAevalEqMvPoly_3, mul_comm]
  have hr0 : (0 : ℝ) ≤ 1 + ∑ k, ht (p k) :=
    (add_nonneg) zero_le_one (Finset.sum_nonneg fun k _ => valNonneg2 (p k))
  obtain ⟨H, hH0, coeffAux_60, hSumElim_2, hSumElim⟩ :=
    cardGtElim_2 p T ρ x l a _ hx ha hRkE (mul_nonneg (Nat.cast_nonneg _) hr0) hsum
  have hSubringEqBy_5 : sr20 ≤ G^[1] g := by
    rw [hJA]
    exact hG.addmem (i := 0) hcard hg1
  have h4 : D ≤ G^[4] g :=
    hG.derivle (hG.addmem (hG.mulLeMax hSubringEqBy_5 (hG.bLePow 1 g)) (hG.up (i := 0) hg1 (by norm_num)))
      (hG.up (i := 0) hcard (by norm_num))
  have h5 : D + 1 ≤ G^[5] g := hG.addmem h4 (hG.up (i := 0) hg1 (by norm_num))
  have h7 : g₁ ≤ G^[7] g :=
    hG.addmem (hG.derivle h5 (hG.up hSubringEqBy_5 (by norm_num)))
      (hG.mulLeMax (hG.up hSubringEqBy_5 (by norm_num)) (hG.mulLeMax h4 (hG.bLePow 4 g)))
  have hlev : G g₁ ≤ G' g := hL.le (hG.powBoundAux_4 h7) (by norm_num)
  have hdegAux : sr20 * D ≤ G' g := hL.le (hG.mulLeMax (hG.up hSubringEqBy_5 (by norm_num)) h4) (by norm_num)
  exact ⟨H, hH0, coeffAux_60.trans hdegAux,
    fun α => (hSumElim_2 α).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlev) hr0), hSumElim⟩
end Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond
end
end

/- P.M74472 -/
section
noncomputable section
namespace Arithmetic.V.WittTaylorExpansion
namespace PolyMonicCond_2
open Arithmetic.submoduleMatrix.Core (rowAux)
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]
/-- 证明两组条件等价。 -/ theorem addIffWittVector {n : ℕ} {a b : WittVector p A} :
    rowAux n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.isLt
  · intro h i hi
    have := congrArg (fun x => TruncatedWittVector.coeff ⟨i, hi⟩ x) h
    simpa only [WittVector.coeff_truncate] using this
/-- 证明条件 rowAux m (f.eval a) (f.eval b)。 -/ theorem evalAux_17 (f : Polynomial (WittVector p A)) {m : ℕ} {a b : WittVector p A} (h : rowAux m a b) :
    rowAux m (f.eval a) (f.eval b) := by
  rw [addIffWittVector] at h ⊢
  rw [← Polynomial.eval₂_hom, ← Polynomial.eval₂_hom, h]
/-- 归纳得含维特向量的等式。 -/ theorem wittVectorEq_16 (j : ℕ) (u w : WittVector p A) :
    (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (u + w) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] u +
        (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_add]
/-- 化简左端为 d.coeff 0 ^ p ^ j。 -/ theorem wittVectorEqCoeff_14 [CharP A p] (j : ℕ) (d : WittVector p A) :
    ((⇑(WittVector.frobenius (p := p) (R := A)))^[j] d).coeff 0 = d.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]
/-- 选取满足条件的维特向量 k。 -/ theorem existsWittVectorEval (g : Polynomial (WittVector p A)) (j : ℕ) (θ t : WittVector p A)
    (h0 : ∀ i < j, (g.eval θ).coeff i = 0) : ∃ k : WittVector p A,
    g.eval (θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] ((g.eval θ).shift j +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j] ((Polynomial.derivative g).eval θ) +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j]
          ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[j] k) := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion g θ ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t)
  refine ⟨k, ?_⟩
  rw [hk, wittVectorEq_16, wittVectorEq_16, ← WittVector.eq_iterate_verschiebung h0,
    ← WittVector.iterate_verschiebung_mul_left, ← WittVector.iterate_verschiebung_mul_left,
    ← WittVector.iterate_verschiebung_mul_left]
  ring
/-- 用维特向量定义 polyE2。 -/ def polyE2 (g : Polynomial (WittVector p A)) (j : ℕ) (θ : WittVector p A) : WittVector p A :=
  θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))
/-- 证明条件 rowAux。 -/ theorem evalPolyEq [CharP A p] (g : Polynomial (WittVector p A)) {j : ℕ} (hj : 0 < j) {θ : WittVector p A}
    (h0 : rowAux j (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) :
    rowAux (j + 1) (g.eval (polyE2 g j θ)) 0 ∧ rowAux j (polyE2 g j θ) θ := by
  have h0Aux : ∀ i < j, (g.eval θ).coeff i = 0 := fun i hi => (h0 i hi).trans (by simp)
  obtain ⟨k, hk⟩ := existsWittVectorEval g j θ (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j)) h0Aux
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [polyE2, hk, WittVector.zero_coeff]
    rcases Nat.lt_or_ge i j with hij | hij
    · exact WittVector.iterate_verschiebung_coeff_eq_zero _ hij
    · obtain rfl : i = j := by omega
      have hc := WittVector.iterate_verschiebung_coeff (p := p) (R := A) ((g.eval θ).shift i +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] ((Polynomial.derivative g).eval θ) +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i]
            ((⇑(WittVector.verschiebung (p := p) (R := A)))^[i] (WittVector.teichmuller p
              (-(g.eval θ).coeff i * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i))) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] k) i 0
      rw [zero_add] at hc
      rw [hc, WittVector.add_coeff_zero, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
        WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.shift_coeff, add_zero,
        WittVector.teichmuller_coeff_zero, wittVectorEqCoeff_14, wittVectorEqCoeff_14,
        WittVector.iterate_verschiebung_coeff_eq_zero _ hj, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
        mul_zero, zero_mul, add_zero, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow]
      ring
  · have hz : rowAux j ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
        (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))) 0 :=
      fun i hi => by rw [WittVector.iterate_verschiebung_coeff_eq_zero _ hi, WittVector.zero_coeff]
    rw [addIffWittVector] at hz ⊢
    rw [polyE2, map_add, hz, map_zero, add_zero]
/-- 按构造子分别给出 isHomEqMat 的值。 -/ def isHomEqMat (g : Polynomial (WittVector p A)) (n : ℕ) (θ : WittVector p A) : ℕ → WittVector p A
  | 0 => θ
  | k + 1 => polyE2 g (n + k) (isHomEqMat g n θ k)
/-- 归纳得所列各项系数条件。 -/ theorem evalEqPoly_2 [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n) {θ : WittVector p A}
    (h0 : rowAux n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) (k : ℕ) :
    rowAux (n + k) (g.eval (isHomEqMat g n θ k)) 0 ∧ rowAux n (isHomEqMat g n θ k) θ ∧
      ((Polynomial.derivative g).eval (isHomEqMat g n θ k)).coeff 0 = ((Polynomial.derivative g).eval θ).coeff 0 := by
  induction k with
  | zero => exact ⟨h0, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨s1, s2⟩ := evalPolyEq g (j := n + k) (by omega) ih1 (ih3 ▸ hu)
    refine ⟨by rw [← add_assoc]; exact s1, fun i hi => (s2 i (by omega)).trans (ih2 i hi), ?_⟩
    rw [← ih3]
    exact evalAux_17 (Polynomial.derivative g) (fun i hi => s2 i (by omega)) 0 Nat.one_pos
/-- 归纳得条件 rowAux。 -/ theorem leInductionBase [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n) {θ : WittVector p A}
    (h0 : rowAux n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) {k l : ℕ}
    (existsDenCast : k ≤ l) : rowAux (n + k) (isHomEqMat g n θ l) (isHomEqMat g n θ k) := by
  induction l, existsDenCast using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ l existsDenCast ih =>
    have s := (evalPolyEq g (j := n + l) (by omega) (evalEqPoly_2 g hn h0 hu l).1
      ((evalEqPoly_2 g hn h0 hu l).2.2 ▸ hu)).2
    exact fun i hi => (s i (by omega)).trans (ih i hi)
/-- 证明条件 PolyMonicCond_2。 -/ theorem natDegreeAux : Arithmetic.V.WittTaylorExpansion.PolyMonicCond_2 := by
  intro p _ A _ _ n g θ hn h0 hu
  refine ⟨WittVector.mk p fun i => (isHomEqMat g n θ (i + 1)).coeff i, ?_, fun i hi => ?_⟩
  · have hθ : ∀ m, rowAux (m + 1) (WittVector.mk p fun i => (isHomEqMat g n θ (i + 1)).coeff i) (isHomEqMat g n θ (m + 1)) :=
      fun m i hi => ((leInductionBase g hn h0 hu (k := i + 1) (l := m + 1) (by omega)) i (by omega)).symm
    refine WittVector.ext fun i => ?_
    rw [evalAux_17 g (hθ i) i (Nat.lt_succ_self i), (evalEqPoly_2 g hn h0 hu (i + 1)).1 i (by omega)]
  · exact (evalEqPoly_2 g hn h0 hu (i + 1)).2.1 i hi
end PolyMonicCond_2
end Arithmetic.V.WittTaylorExpansion
end
end

/- P.M86053 -/
section
noncomputable section
namespace Arithmetic.V.WittTaylorExpansion.ToAlgHomApplyCoeToAlgHomTheory
open APF.PPM.WCP MvPolynomial
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
section weights
/-- 取值为 (p : ℤ) ^ v.1.2。 -/ def depAux_2 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : inrE dep) : ℤ := (p : ℤ) ^ v.1.2
/-- 化简左端为 γ * Finsupp.weight w a。 -/ theorem finsuppEq_19 {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
variable {p : ℕ} [Fact p.Prime]
/-- 证明 Finsupp.weight (depAux_2 p) a 非负。 -/ theorem finsuppNonneg {ι : Type} {dep : ι → ℕ} (a : ProjH dep) :
    0 ≤ Finsupp.weight (depAux_2 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [depAux_2, nsmul_eq_mul]; positivity
/-- 证明 1 ≤ Finsupp.weight (depAux_2 p) a。 -/ theorem oneLeFinsupp {ι : Type} {dep : ι → ℕ} {a : ProjH dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (depAux_2 p) a := by
  obtain ⟨v, hmem⟩ := Finsupp.support_nonempty_iff.2 ha
  have hvAux := Finsupp.mem_support_iff.1 hmem
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hnn : ∀ w ∈ a.support, 0 ≤ a w • depAux_2 p w := fun w _ => by
    simp only [depAux_2, nsmul_eq_mul]; positivity
  refine le_trans ?_ (Finset.single_le_sum hnn hmem)
  simp only [depAux_2, nsmul_eq_mul]
  have h1 : (1 : ℤ) ≤ a v := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hvAux
  have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  nlinarith
/-- 给出 idlEqP p 1 a * (p : ℝ) ^ (n - 1) 的等价表达式。 -/ theorem powEqFinsupp {ι : Type} {n : ℕ} (hn : 0 < n) (a : ProjH fun _ : ι => n) :
    idlEqP p 1 a * (p : ℝ) ^ (n - 1) = (Finsupp.weight (depAux_2 p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  induction a using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb => rw [mLeAdd, add_mul, ha, hb, map_add, Int.cast_add]
  | single v k =>
    rw [idlEqP, Finsupp.weight_single, Finsupp.weight_single]
    simp only [Pi.one_apply, one_mul, natBd, depAux_2, nsmul_eq_mul]
    push_cast
    rw [hpn, pow_succ]
    field_simp
/-- 估计 Finsupp.weight (depAux_2 p) a 的上界。 -/ theorem finsuppLePow {ι : Type} {n : ℕ} (hn : 0 < n) {a : ProjH fun _ : ι => n} {c : ℕ}
    (h : idlEqP p 1 a ≤ c) : Finsupp.weight (depAux_2 p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  have h1 := powEqFinsupp (p := p) hn a
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (n - 1) := by positivity
  have h2 : (Finsupp.weight (depAux_2 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    rw [← h1]; exact mul_le_mul_of_nonneg_right h hp
  exact_mod_cast h2
/-- 证明 idlEqP p 1 a ≤ c。 -/ theorem cBound_3 {ι : Type} {n : ℕ} (hn : 0 < n) {a : ProjH fun _ : ι => n} {c : ℕ}
    (h : Finsupp.weight (depAux_2 p) a ≤ c * (p : ℤ) ^ (n - 1)) : idlEqP p 1 a ≤ c := by
  have h1 := powEqFinsupp (p := p) hn a
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by have := (Fact.out : p.Prime).pos; positivity
  have h2 : (Finsupp.weight (depAux_2 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by exact_mod_cast h
  rw [← h1] at h2
  exact le_of_mul_le_mul_right h2 hp
/-- 证明 f ∈ smDep p _ K 1 c。 -/ theorem fMemSubmodDep {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n) {f : MatCoeffCarrier K n ι} {x : ℤ}
    {c : ℕ} (hf : f ∈ (WVD.mvP14 K (depAux_2 p)).F x) (hx : x ≤ c * (p : ℤ) ^ (n - 1)) :
    f ∈ smDep p _ K 1 c :=
  depIffSupp.2 fun a ha => cBound_3 hn ((WVD.mvPIffSupp.1 hf a ha).trans hx)
end weights
section mvPolyAux_29
variable {σ τ : Type} (K : Type) [CommRing K] (wz : τ → ℤ) (ws : σ → ℤ)
/-- 用系数定义 mvPolyAux_29。 -/ def mvPolyAux_29 : WVD.MulSubgroups (MvPolynomial σ (MvPolynomial τ K)) where
  F x :=
    { carrier := {f | ∀ b, f.coeff b ∈ (WVD.mvP14 K wz).F (x - Finsupp.weight ws b)}
      zero_mem' := by
        intro b
        have h0 : (0 : MvPolynomial σ (MvPolynomial τ K)).coeff b = 0 := rfl
        rw [h0]
        exact zero_mem _
    , add_mem' := by
        intro f g hf hg b
        rw [MvPolynomial.coeff_add]
        exact add_mem (hf b) (hg b)
      neg_mem' := by
        intro f hf b
        rw [coeff_neg]
        exact neg_mem (hf b) }
  one := by
    intro b
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, map_zero, sub_zero]
      exact (WVD.mvP14 K wz).one
    · exact zero_mem _
  mul := by
    intro x y f g hf hg b
    classical
    rw [coeff_mul]
    refine sum_mem fun c hc => ?_
    have e : x + y - Finsupp.weight ws b = (x - Finsupp.weight ws c.1) + (y - Finsupp.weight ws c.2) := by
      have hb : c.1 + c.2 = b := Finset.HasAntidiagonal.mem_antidiagonal.1 hc
      rw [← hb, map_add]
      ring
    rw [e]
    exact (WVD.mvP14 K wz).mul (hf c.1) (hg c.2)
variable {K wz ws}
/-- 证明 (mvPolyAux_29 K wz ws).F 单调。 -/ theorem monotoneMvPoly_2 : Monotone (mvPolyAux_29 K wz ws).F := by
  intro x y hxy f hf b
  exact WVD.monotoneMvP wz (sub_le_sub_right hxy _) (hf b)
/-- 证明左端属于 (mvPolyAux_29 K wz ws).F x。 -/ theorem mvPolyMembership_4 {x : ℤ} {a : MvPolynomial τ K} (ha : a ∈ (WVD.mvP14 K wz).F x) :
    (C a : MvPolynomial σ (MvPolynomial τ K)) ∈ (mvPolyAux_29 K wz ws).F x := by
  intro b
  classical
  rw [coeff_C]
  split_ifs with h
  · rw [← h, map_zero, sub_zero]
    exact ha
  · exact zero_mem _
/-- 证明左端属于 (mvPolyAux_29 K wz ws).F (ws v)。 -/ theorem mvPolyMembership_3 (v : σ) : (X v : MvPolynomial σ (MvPolynomial τ K)) ∈ (mvPolyAux_29 K wz ws).F (ws v) := by
  intro b
  classical
  rw [coeff_X']
  split_ifs with h
  · rw [← h, Finsupp.weight_single, one_smul, sub_self]
    exact (WVD.mvP14 K wz).one
  · exact zero_mem _
end mvPolyAux_29
section taylor
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 化简左端为 C (ev K dep x R)。 -/ theorem depEq_5 {ι σ : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : Pt p ι B)
    (R : psIdl K dep) : ev K dep (Pt.map (C : B →+* MvPolynomial σ B) x) R = C (ev K dep x R) := by
  have h := sfE (IsScalarTower.toAlgHom K B (MvPolynomial σ B)) x R
  rw [IsScalarTower.coe_toAlgHom, algebraMap_eq, IsScalarTower.toAlgHom_apply, algebraMap_eq] at h
  exact h.symm
/-- 化简左端为 monomial I 1。 -/ theorem depEqMonom {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (I : ProjH dep) :
    ev K dep (aevalId p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := depEqQ (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h
/-- 化简左端为 ev K dep x (D p K I R)。 -/ theorem dep17 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : Pt p ι B)
    (R : psIdl K dep) (I : ProjH dep) :
    (ev K dep (Pt.map (C : B →+* psIdl B dep) x + aevalId p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [eval10 (Pt.map C x) (aevalId p dep B) R (s := insert I (isRelBind p dep K R).support) (Finset.subset_insert _ _),
    coeff_sum, Finset.sum_eq_single I]
  · rw [depEq_5, depEqMonom, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
  · intro J _ hJA
    rw [depEq_5, depEqMonom, coeff_C_mul, coeff_monomial, if_neg hJA, mul_zero]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h
/-- 证明维特分量所需的滤过条件。 -/ theorem univGt {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : WVD.MulSubgroups (psIdl R dep)) {γ : ℤ} (l : ι)
    (m : ℕ) (h : ∀ v : inrE dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    WVD.AnalyticAtH Φ γ m (aevalId p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · have hc : (aevalId p dep R l).coeff j = X ⟨(l, j), hj⟩ := by simp [aevalId, hj]
    rw [hc]
    exact h ⟨(l, j), hj⟩ rfl
  · have hc : (aevalId p dep R l).coeff j = 0 := by simp [aevalId, hj]
    rw [hc]
    exact zero_mem _
/-- 证明 ev K _ z (monomial a (1 : K)) 属于右端集合。 -/ theorem depMemFinsupp {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : WVD.MulSubgroups S) (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p ι S} {γ : ℤ} (hz : ∀ l, WVD.AnalyticAtH Φ γ (n - 1) (z l))
    (a : ProjH fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (depAux_2 p) a) := by
  unfold ev
  refine Φ.mvPLeSupp hm hK (fun v => γ * depAux_2 p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) ?_
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb), finsuppEq_19]
end taylor
end Arithmetic.V.WittTaylorExpansion.ToAlgHomApplyCoeToAlgHomTheory
end
end

/- P.M67862 -/
section
noncomputable section
namespace Arithmetic.V.WittTaylorExpansion.Affine
open APF.PPM.WCP MvPolynomial Arithmetic.V.WittTaylorExpansion.ToAlgHomApplyCoeToAlgHomTheory
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
section affine
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {s n : ℕ}
variable (p K s n) in
/-- 用多项式取值定义 elimAevalEq。 -/ def elimAevalEq : Pt p (Option (Fin s)) (MatCoeffCarrier K n (Fin s)) := fun o => o.elim 1 (aevalId p _ K)
variable (K s n) in
/-- 用系数定义 ArithTaylorExpansionCarrier。 -/ abbrev ArithTaylorExpansionCarrier : Type := psIdl (MatCoeffCarrier K n (Fin s)) fun _ : Option (Fin s) => n
variable (p K s n) in
/-- 由 mvP14 构造 depAux_76。 -/ abbrev depAux_76 : WVD.MulSubgroups (ArithTaylorExpansionCarrier K s n) := WVD.mvP14 _ fun v => -depAux_2 p v
variable (p K s n) in
/-- 由 mvPolyAux_29 构造 mvPolyDep_3。 -/ abbrev mvPolyDep_3 : WVD.MulSubgroups (ArithTaylorExpansionCarrier K s n) :=
  mvPolyAux_29 K (depAux_2 p) fun v : inrE (fun _ : Option (Fin s) => n) =>
    if v.1.1 = none then 0 else depAux_2 p v
variable (K s) in
/-- 用代入值定义 pNeTotalDegree。 -/ def pNeTotalDegree : MvPolynomial (Option (Fin s)) K →ₐ[K] MvPolynomial (Fin s) K := aeval fun o => o.elim 1 X
/-- 化简左端为 -Finsupp.weight (depAux_2 p) a。 -/ theorem finsuppEq_90 {ι : Type} {dep : ι → ℕ} (a : ProjH dep) :
    Finsupp.weight (fun v => -depAux_2 p v) a = -Finsupp.weight (depAux_2 p) a := by
  have h := finsuppEq_19 (-1) (depAux_2 p) a
  simp only [neg_one_mul] at h
  exact h
/-- 证明 f ∈ (depAux_76 p K s n).F 0。 -/ theorem fMemDep_2 (f : ArithTaylorExpansionCarrier K s n) : f ∈ (depAux_76 p K s n).F 0 := by
  refine WVD.mvPIffSupp.2 fun a _ => ?_
  rw [finsuppEq_90]
  linarith [finsuppNonneg (p := p) a]
/-- 证明 -x ≤ Finsupp.weight (depAux_2 p) a。 -/ theorem finsuppBound_13 {f : ArithTaylorExpansionCarrier K s n} {x : ℤ} (hf : f ∈ (depAux_76 p K s n).F x)
    {a : ProjH fun _ : Option (Fin s) => n} (ha : a ∈ f.support) : -x ≤ Finsupp.weight (depAux_2 p) a := by
  have h1 := WVD.mvPIffSupp.1 hf a ha
  rw [finsuppEq_90] at h1
  linarith
/-- 证明左端属于 (depAux_76 p K s n).F 0。 -/ theorem algebraMapMemDep_3 (c : K) : algebraMap K (ArithTaylorExpansionCarrier K s n) c ∈ (depAux_76 p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply]
  exact WVD.mvPMem _ _
/-- 证明左端属于 (mvPolyDep_3 p K s n).F 0。 -/ theorem algebraMapMembership_26 (c : K) : algebraMap K (ArithTaylorExpansionCarrier K s n) c ∈ (mvPolyDep_3 p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  exact mvPolyMembership_4 (WVD.mvPMem _ _)
/-- 证明维特分量所需的滤过条件。 -/ theorem depGt_6 (o : Option (Fin s)) (m : ℕ) :
    WVD.AnalyticAtH (depAux_76 p K s n) (-1) m (aevalId p (fun _ : Option (Fin s) => n) (MatCoeffCarrier K n (Fin s)) o) :=
  univGt _ o m fun v _ => by
    rw [neg_one_mul]
    exact WVD.mvPMem2 _ v
/-- 证明维特分量所需的滤过条件。 -/ theorem aevalEqGt_5 (m : ℕ) :
    WVD.AnalyticAtH (mvPolyDep_3 p K s n) 0 m (aevalId p (fun _ : Option (Fin s) => n) (MatCoeffCarrier K n (Fin s)) none) :=
  univGt _ none m fun v hvAux => by
    have h := mvPolyMembership_3 (K := K) (wz := depAux_2 (dep := fun _ : Fin s => n) p)
      (ws := fun v : inrE (fun _ : Option (Fin s) => n) => if v.1.1 = none then 0 else depAux_2 p v) v
    simp only [hvAux, if_true] at h
    rw [zero_mul]
    exact h
/-- 证明维特分量所需的滤过条件。 -/ theorem aevalEqGt_8 (l : Fin s) (m : ℕ) :
    WVD.AnalyticAtH (mvPolyDep_3 p K s n) 1 m (aevalId p (fun _ : Option (Fin s) => n) (MatCoeffCarrier K n (Fin s)) (some l)) :=
  univGt _ (some l) m fun v hvAux => by
    have h := mvPolyMembership_3 (K := K) (wz := depAux_2 (dep := fun _ : Fin s => n) p)
      (ws := fun v : inrE (fun _ : Option (Fin s) => n) => if v.1.1 = none then 0 else depAux_2 p v) v
    simp only [hvAux, reduceCtorEq, if_false] at h
    rw [one_mul]
    exact h
/-- 证明维特分量所需的滤过条件。 -/ theorem depWittVector_4 (w : WittVector p (MatCoeffCarrier K n (Fin s))) (m : ℕ) :
    WVD.AnalyticAtH (depAux_76 p K s n) 0 m (WittVector.map (C : MatCoeffCarrier K n (Fin s) →+* ArithTaylorExpansionCarrier K s n) w) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WVD.mvPMem _ _
/-- 证明维特分量所需的滤过条件。 -/ theorem wittVectorGt_9 (l : Fin s) (m : ℕ) :
    WVD.AnalyticAtH (mvPolyDep_3 p K s n) 1 m
      (WittVector.map (C : MatCoeffCarrier K n (Fin s) →+* ArithTaylorExpansionCarrier K s n) (aevalId p (fun _ : Fin s => n) K l)) := by
  intro j _
  rw [WittVector.map_coeff, one_mul]
  refine mvPolyMembership_4 ?_
  by_cases hj : j < n
  · have hc : (aevalId p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [aevalId, hj]
    rw [hc]
    exact WVD.mvPMem2 (depAux_2 p) _
  · have hc : (aevalId p (fun _ : Fin s => n) K l).coeff j = 0 := by simp [aevalId, hj]
    rw [hc]
    exact zero_mem _
/-- 证明左端属于 smDep p _ K 1 c。 -/ theorem submodDepMembership_5 (hn : 0 < n) {A : MatCoeffCarrier K n (Option (Fin s))} {c : ℕ} (hA : A ∈ smDep p _ K 1 c) :
    ev K _ (elimAevalEq p K s n) A ∈ smDep p _ K 1 c := by
  refine fMemSubmodDep hn ?_ le_rfl
  unfold ev
  refine WVD.MulSubgroups.mvPLeSupp _ (WVD.monotoneMvP _) (fun a => ?_) (depAux_2 p) _ _ A (fun v _ => ?_)
    fun a ha => finsuppLePow hn (depIffSupp.1 hA a ha)
  · rw [MvPolynomial.algebraMap_eq]
    exact WVD.mvPMem _ _
  · rcases v with ⟨⟨o, j⟩, hj⟩
    cases o with
    | none =>
      show (1 : WittVector p (MatCoeffCarrier K n (Fin s))).coeff j ∈ _
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [WittVector.one_coeff_zero]
        exact WVD.monotoneMvP _ (by simp [depAux_2]) (WVD.mvP14 K (depAux_2 p)).one
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    | some l =>
      show (aevalId p (fun _ : Fin s => n) K l).coeff j ∈ _
      have hc : (aevalId p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [aevalId, hj]
      rw [hc]
      exact WVD.mvPMem2 (depAux_2 p) _
/-- 给出代入值的等价表达式。 -/ theorem grpOverEq_9 (hn : 0 < n) (f : MvPolynomial (Option (Fin s)) K) :
    ev K _ (elimAevalEq p K s n) (grpOver p (fun _ : Option (Fin s) => n) K f) =
      grpOver p (fun _ : Fin s => n) K (pNeTotalDegree K s f) := by
  have h : (ev K _ (elimAevalEq p K s n)).comp (grpOver p (fun _ : Option (Fin s) => n) K) =
      (grpOver p (fun _ : Fin s => n) K).comp (pNeTotalDegree K s) := by
    refine algHom_ext fun o => ?_
    have hvAux : (aevalId p (fun _ : Option (Fin s) => n) K o).coeff 0 = X (FinsuppWt.numEqOne (fun _ => hn) o) := by
      rw [← FinsuppWt.aevalIdEqZero (p := p) (A := K) (FinsuppWt.numEqOne (fun _ => hn) o)]
      rfl
    rw [AlgHom.comp_apply, AlgHom.comp_apply, grpOver, aeval_X, map_pow, hvAux, depEqCoeff]
    cases o with
    | none => simp [FinsuppWt.numEqOne, elimAevalEq, pNeTotalDegree]
    | some l => simp [FinsuppWt.numEqOne, elimAevalEq, pNeTotalDegree, grpOver]
  exact DFunLike.congr_fun h f
/-- 给出 pNeTotalDegree K s f 的等价表达式。 -/ theorem polynomialEq_90 (f : MvPolynomial (Option (Fin s)) K) :
    pNeTotalDegree K s f = Polynomial.aeval (1 : MvPolynomial (Fin s) K) (optionEquivLeft K (Fin s) f) := by
  have h : pNeTotalDegree K s = ((Polynomial.aeval (R := MvPolynomial (Fin s) K) (1 : MvPolynomial (Fin s) K)).restrictScalars K).comp
      (optionEquivLeft K (Fin s)).toAlgHom := by
    refine algHom_ext fun o => ?_
    cases o <;> simp [pNeTotalDegree, optionEquivLeft_apply]
  rw [h, AlgHom.comp_apply]
  rfl
/-- 给出 (pNeTotalDegree K s f).coeff m 的等价表达式。 -/ theorem coeffEqOptionEquivLeft_2 (f : MvPolynomial (Option (Fin s)) K) (m : Fin s →₀ ℕ) :
    (pNeTotalDegree K s f).coeff m = ∑ i ∈ (optionEquivLeft K (Fin s) f).support, f.coeff (m.optionElim i) := by
  rw [polynomialEq_90, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [optionEquivLeft_coeff_coeff]
/-- 给出 Finsupp.weight 1 (d.optionElim i) 的等价表达式。 -/ theorem finsuppEq_48 (d : Fin s →₀ ℕ) (i : ℕ) :
    Finsupp.weight 1 (d.optionElim i) = i + Finsupp.weight 1 d := by
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option,
    Finsupp.optionElim_apply_none]
  simp only [Finsupp.optionElim_apply_some]
/-- 证明 pNeTotalDegree K s f 非零。 -/ theorem aevalNeZero_7 {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ} (hf : f.IsHomogeneous δ) (h0 : f ≠ 0) :
    pNeTotalDegree K s f ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero h0
  have hae : a.some.optionElim (a none) = a := Finsupp.optionElim_some a
  intro hz
  have hc : (pNeTotalDegree K s f).coeff a.some = 0 := by simp [hz]
  rw [coeffEqOptionEquivLeft_2] at hc
  rw [Finset.sum_eq_single (a none)] at hc
  · rw [hae] at hc
    exact ha hc
  · intro i _ hi
    by_contra hNeA
    have h1 := hf hNeA
    have h2 := hf ha
    rw [← hae, finsuppEq_48] at h2
    rw [finsuppEq_48] at h1
    omega
  · intro hnot
    have h3 : ((optionEquivLeft K (Fin s) f).coeff (a none)).coeff a.some =
        f.coeff (a.some.optionElim (a none)) := by simp [optionEquivLeft_coeff_coeff]
    rw [← h3, Polynomial.notMem_support_iff.1 hnot] <;> simp
/-- 证明 (pNeTotalDegree K s f).totalDegree ≤ δ。 -/ theorem totalDegreeBound_7 {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    (pNeTotalDegree K s f).totalDegree ≤ δ := by
  classical
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  have hc := mem_support_iff.1 hm
  rw [coeffEqOptionEquivLeft_2] at hc
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have h1 := hf hi
  rw [finsuppEq_48] at h1
  have h2 : (m.sum fun _ e => e) = Finsupp.weight 1 m := by simp [Finsupp.weight_apply]
  omega
/-- 选取 t 等，使所列约束同时成立。 -/ theorem finsuppBound_4 {k N : ℕ} (hN : 0 < N) {Q : MatCoeffCarrier K n (Fin s)} {Qs : MatCoeffCarrier K n (Option (Fin s))}
    (hclAux : ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : Pt p (Fin s) S),
      ev K _ (fun o : Option (Fin s) => o.elim 1 y * x) Qs = (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y Q)
    (I : ProjH fun _ : Option (Fin s) => n) (hI : Finsupp.weight (depAux_2 p) I < N) :
    ∃ (t : Finset (ProjH fun _ : Fin s => n)) (c : (ProjH fun _ : Fin s => n) → MatCoeffCarrier K n (Fin s)),
      ev K _ (elimAevalEq p K s n) (D p K I Qs) = ∑ J ∈ t, c J * D p K J Q ∧
      ∀ J, c J ≠ 0 → Finsupp.weight (depAux_2 p) J ≤ Finsupp.weight (depAux_2 p) I ∧
        c J ∈ (WVD.mvP14 K (depAux_2 p)).F (Finsupp.weight (depAux_2 p) J) := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨e, he⟩ : ∃ e : Pt p (Option (Fin s)) (ArithTaylorExpansionCarrier K s n), e = aevalId p _ _ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : Pt p (Fin s) (ArithTaylorExpansionCarrier K s n), z = Pt.map C (aevalId p _ K) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : WittVector p (ArithTaylorExpansionCarrier K s n), u = ∑ i ∈ Finset.range (M + 1), (-e none) ^ i :=
    ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : WittVector p (ArithTaylorExpansionCarrier K s n), x = 1 + e none := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Pt p (Fin s) (ArithTaylorExpansionCarrier K s n), y = fun j => (z j + e (some j)) * u := ⟨_, rfl⟩
  obtain ⟨pt, hptAux⟩ : ∃ pt : Pt p (Option (Fin s)) (ArithTaylorExpansionCarrier K s n), pt = fun o => o.elim 1 y * x := ⟨_, rfl⟩
  have m1 : Monotone (depAux_76 p K s n).F := WVD.monotoneMvP _
  have he1 : ∀ o, WVD.AnalyticAtH (depAux_76 p K s n) (-1) (n - 1) (e o) := fun o => by
    rw [he]; exact depGt_6 o _
  have hz0Aux : ∀ j, WVD.AnalyticAtH (depAux_76 p K s n) 0 (n - 1) (z j) := fun j => by
    rw [hz]; exact depWittVector_4 _ _
  have hSubEqBy_2 : WVD.AnalyticAtH (mvPolyDep_3 p K s n) 0 (n - 1) (e none) := by
    rw [he]; exact aevalEqGt_5 _
  have hSubEq_4 : ∀ j, WVD.AnalyticAtH (mvPolyDep_3 p K s n) 1 (n - 1) (e (some j)) := fun j => by
    rw [he]; exact aevalEqGt_8 j _
  have hzJ : ∀ j, WVD.AnalyticAtH (mvPolyDep_3 p K s n) 1 (n - 1) (z j) := fun j => by
    rw [hz]; exact wittVectorGt_9 j _
  have hu1 : WVD.AnalyticAtH (depAux_76 p K s n) (-1) (n - 1) (u - 1) := by
    rw [hu, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    refine WVD.AnalyticAtH.mprA fun i _ => WVD.AnalyticAtH.mono m1 ((he1 none).exAlgClos.pow (i + 1)) ?_
    have : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    push_cast
    linarith
  have hu0 : WVD.AnalyticAtH (depAux_76 p K s n) 0 (n - 1) u := by
    have h := (WVD.AnalyticAtH.ackMem (Φ := depAux_76 p K s n) (m := n - 1)).add (hu1.mono m1 (by norm_num))
    have h2 : (1 : WittVector p (ArithTaylorExpansionCarrier K s n)) + (u - 1) = u := by ring
    rwa [h2] at h
  have huJ : WVD.AnalyticAtH (mvPolyDep_3 p K s n) 0 (n - 1) u := by
    rw [hu]
    exact WVD.AnalyticAtH.mprA fun i _ => (hSubEqBy_2.exAlgClos.pow i).ofeqA (mul_zero _)
  have hxJ : WVD.AnalyticAtH (mvPolyDep_3 p K s n) 0 (n - 1) x := by
    rw [hx]
    exact (WVD.AnalyticAtH.ackMem (Φ := mvPolyDep_3 p K s n) (m := n - 1)).add hSubEqBy_2
  have hOneBd22 : ∀ j, WVD.AnalyticAtH (depAux_76 p K s n) (-1) (n - 1) ((y - z) j) := fun j => by
    have h : (y - z) j = z j * (u - 1) + e (some j) * u := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact (((hz0Aux j).mul hu1).ofeqA (by norm_num)).add (((he1 (some j)).mul hu0).ofeqA (by norm_num))
  have hSubEq_10 : ∀ j, WVD.AnalyticAtH (mvPolyDep_3 p K s n) 1 (n - 1) ((y - z) j) := fun j => by
    have h : (y - z) j = (z j + e (some j)) * u + -z j := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact ((((hzJ j).add (hSubEq_4 j)).mul huJ).ofeqA (add_zero _)).add (hzJ j).exAlgClos
  have hgeom : u * x = 1 - (-e none) ^ (M + 1) := by
    rw [hu, hx]
    have h := geom_sum_mul_neg (-e none) (M + 1)
    rwa [sub_neg_eq_add] at h
  obtain ⟨d, hd⟩ : ∃ d : Pt p (Option (Fin s)) (ArithTaylorExpansionCarrier K s n), d = Pt.map C (elimAevalEq p K s n) + e - pt :=
    ⟨_, rfl⟩
  have isIntegralAux_188 : ∀ o, WVD.AnalyticAtH (depAux_76 p K s n) (-((M + 1 : ℕ) : ℤ)) (n - 1) (d o) := by
    intro o
    cases o with
    | none =>
      have h0 : d none = 0 := by
        simp only [hd, hptAux, hx, Pi.sub_apply, Pi.add_apply, Option.elim_none, one_mul, Pt.map, elimAevalEq, map_one]
        ring
      rw [h0]
      exact WVD.AnalyticAtH.aevalIff
    | some j =>
      have hzjImpl : Pt.map C (elimAevalEq p K s n) (some j) = z j := by rw [hz]; rfl
      have h0 : d (some j) = (z j + e (some j)) * (-e none) ^ (M + 1) := by
        simp only [hd, hptAux, Pi.sub_apply, Pi.add_apply, Option.elim_some, hzjImpl, hy]
        linear_combination (-(z j + e (some j))) * hgeom
      rw [h0]
      exact (((hz0Aux j).add ((he1 (some j)).mono m1 (by norm_num))).mul ((he1 none).exAlgClos.pow (M + 1))).ofeqA
        (by push_cast; ring)
  have h1 : ev K _ (elimAevalEq p K s n) (D p K I Qs) = (ev K _ (pt + d) Qs).coeff I := by
    have hs : pt + d = Pt.map C (elimAevalEq p K s n) + e := by rw [hd]; abel
    rw [hs, he, dep17]
  have h2 : (ev K _ (pt + d) Qs).coeff I = (ev K _ pt Qs).coeff I := by
    have hs : (isRelBind p _ K Qs).support ⊆ insert 0 (isRelBind p _ K Qs).support := Finset.subset_insert _ _
    have h10Aux : ev K _ d (monomial (0 : ProjH fun _ : Option (Fin s) => n) (1 : K)) = 1 := by
      simp [ev, aeval_monomial]
    rw [eval10 pt d Qs hs, ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _), MvPolynomial.coeff_add, depEqOne,
      Module.End.one_apply, h10Aux, mul_one]
    have hmem : (∑ J ∈ (insert 0 (isRelBind p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)) ∈ (depAux_76 p K s n).F (-((M + 1 : ℕ) : ℤ)) := by
      refine sum_mem fun J hJA => ?_
      have hm := depMemFinsupp (depAux_76 p K s n) m1 algebraMapMemDep_3 isIntegralAux_188 J
      have hle : -((M + 1 : ℕ) : ℤ) * Finsupp.weight (depAux_2 p) J ≤ -((M + 1 : ℕ) : ℤ) := by
        have := oneLeFinsupp (p := p) (Finset.ne_of_mem_erase hJA)
        nlinarith
      have h := (depAux_76 p K s n).mul (fMemDep_2 (ev K _ pt (D p K J Qs))) (m1 hle hm)
      rwa [zero_add] at h
    have hz0Aux : (∑ J ∈ (insert 0 (isRelBind p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)).coeff I = 0 := by
      by_contra hNeA
      have := finsuppBound_13 hmem (mem_support_iff.2 hNeA)
      push_cast at this hI
      omega
    rw [hz0Aux, add_zero]
  have h4 : ev K _ y Q = ∑ J ∈ (isRelBind p _ K Q).support, C (D p K J Q) * ev K _ (y - z) (monomial J 1) := by
    have hyz : y = z + (y - z) := by abel
    conv_lhs => rw [hyz]
    rw [eval10 z (y - z) Q subset_rfl]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hz, depEq_5, depEqQ]
  refine ⟨(isRelBind p _ K Q).support,
    fun J => ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ (y - z) (monomial J 1)).coeff I, ?_, ?_⟩
  · rw [h1, h2, hptAux, hclAux, h4, Finset.mul_sum, coeff_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, coeff_C_mul, mul_comm]
  · intro J hc
    have hLogLeAbcStatement : (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) ∈ (mvPolyDep_3 p K s n).F 0 := by
      have h0 : x.coeff 0 ∈ (mvPolyDep_3 p K s n).F 0 := by
        have := hxJ 0 (Nat.zero_le _)
        rwa [zero_mul] at this
      have := WVD.MulSubgroups.pow _ (WVD.MulSubgroups.pow _ h0 (p ^ (n - 1))) (n * k)
      rwa [mul_zero, mul_zero] at this
    have hELeJ := depMemFinsupp (mvPolyDep_3 p K s n) monotoneMvPoly_2 algebraMapMembership_26 hSubEq_10 J
    have dependsOnAux_18 := depMemFinsupp (depAux_76 p K s n) m1 algebraMapMemDep_3 hOneBd22 J
    have hprodJ := (mvPolyDep_3 p K s n).mul hLogLeAbcStatement hELeJ
    have hDepEq_11 := (depAux_76 p K s n).mul (fMemDep_2 ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k))) dependsOnAux_18
    refine ⟨?_, ?_⟩
    · have := finsuppBound_13 hDepEq_11 (mem_support_iff.2 hc)
      linarith
    · have hc' := hprodJ I
      refine WVD.monotoneMvP _ ?_ hc'
      have : 0 ≤ Finsupp.weight (fun v : inrE (fun _ : Option (Fin s) => n) =>
          if v.1.1 = none then 0 else depAux_2 p v) I := by
        rw [Finsupp.weight_apply, Finsupp.sum]
        exact Finset.sum_nonneg fun v _ => by
          split_ifs <;> simp only [depAux_2, nsmul_eq_mul] <;> positivity
      linarith
end affine
end Arithmetic.V.WittTaylorExpansion.Affine
namespace Arithmetic.V.WittTaylorExpansion
open APF.PPM.WCP MvPolynomial Arithmetic.V.WittTaylorExpansion.ToAlgHomApplyCoeToAlgHomTheory Arithmetic.V.WittTaylorExpansion.Affine
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
/-- 证明条件 ArithTaylorExpansionCond_5。 -/ theorem clearAux : ArithTaylorExpansionCond_5 := by
  intro clear s n k hn
  obtain ⟨κ, hκ⟩ := mvPolyNeIsHomog_2 ((s + 1) * (n - 1)) (n * k)
  refine ⟨κ + 2 * (s + 1) * n, fun p _ hp K _ _ _ Q hAevalGtElim realAux_53 => ?_⟩
  classical
  obtain ⟨Qs, hClear, hclAux⟩ := clear p K (Fin s) n k Q hn realAux_53
  have algebraMapAux_167 : ev K _ (elimAevalEq p K s n) Qs = Q := by
    have h1 := hclAux (MatCoeffCarrier K n (Fin s)) 1 (aevalId p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, depEqQ] at h1
    exact h1
  have hQsNeMapZero : Qs ≠ 0 := fun h => hAevalGtElim (by rw [← algebraMapAux_167, h, map_zero])
  obtain ⟨h, δ, listHeightLog, hhom, hMulBound_30, valuationSubringAux_116⟩ := hκ p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K (Option (Fin s))
    (fun _ => n) Qs ((n * k : ℕ) : ℝ) (fun _ => hn) (by simp) hQsNeMapZero hClear le_rfl
  have hspanA := rMemSm hClear (grpDep (fun _ => hn) hhom) valuationSubringAux_116
  obtain ⟨G, hG⟩ : ∃ G : Set (MatCoeffCarrier K n (Fin s)), G = {x | ∃ J : ProjH fun _ : Fin s => n,
      idlEqP p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ smDep p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q} := ⟨_, rfl⟩
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    have := Nat.sub_le n 1
    nlinarith
  have key : ∀ I : ProjH fun _ : Option (Fin s) => n, idlEqP p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ) →
      ∀ A ∈ smDep p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ),
      ev K _ (elimAevalEq p K s n) (D p K I Qs * A) ∈ Submodule.span K G := by
    intro I hI A hA
    have hI' : idlEqP p 1 I ≤ ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := by exact_mod_cast hI
    have hw := finsuppLePow (p := p) hn hI'
    obtain ⟨t, c, hexpAux, hc⟩ := finsuppBound_4 (k := k) (N := 2 * ((s + 1) * (n - 1)) * p ^ (n - 1) + 1)
      (Nat.succ_pos _) hclAux I (by push_cast at hw ⊢; linarith)
    rw [map_mul, hexpAux, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases hcJ : c J = 0
    · rw [hcJ, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hc J hcJ
    have hA' : A ∈ smDep p _ K 1 (κ : ℝ) := depIffSupp.2 fun a ha => (depIffSupp.1 hA a ha).trans (by exact_mod_cast hMulBound_30)
    have h1 : c J ∈ smDep p _ K 1 ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := fMemSubmodDep hn hcF (hJI.trans hw)
    have h2 := mulDep h1 (submodDepMembership_5 hn hA')
    refine Submodule.subset_span ?_
    rw [hG]
    refine ⟨J, (cBound_3 hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      c J * ev K _ (elimAevalEq p K s n) A, depIffSupp.2 fun a ha => (depIffSupp.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : ev K _ (elimAevalEq p K s n) (grpOver p (fun _ : Option (Fin s) => n) K h) ∈ Submodule.span K G := by
    refine (Submodule.span_le
      (p := (Submodule.span K G).comap (ev K _ (elimAevalEq p K s n)).toLinearMap)).2 ?_ hspanA
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [grpOverEq_9 hn] at hσ
  subst hG
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : ProjH fun _ : Fin s => n, idlEqP p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ smDep p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ),
        (g i : MatCoeffCarrier K n (Fin s)) = A * D p K J Q := by
    intro i
    exact (g i).2
  choose J hJA A hA hgA using hg
  refine ⟨m, J, fun i => f i • A i, pNeTotalDegree K s h, aevalNeZero_7 hhom listHeightLog,
    (totalDegreeBound_7 hhom).trans (hMulBound_30.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨hJA i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm
end Arithmetic.V.WittTaylorExpansion
end
end

/- P.M20122 -/
section
noncomputable section
namespace Arithmetic.V.FinitePlaceCoreTheory
open APF APF.PPM.WCP NumberField Module AbcStatement Height
/-- 证明 Q ∈ smDep p dep K ω y。 -/ theorem qMemDep {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}
    {x y : ℝ} {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω x) (h : x ≤ y) : Q ∈ smDep p dep K ω y :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 证明集合的有限性。 -/ theorem supportGtLog_6 {F φ : Type} [Field F] [NumberField F] [Finite φ] (x : φ → F)
    (hx : ∀ f, x f ≠ 0) (b : FinitePlace F → φ) :
    (Function.support fun w : FinitePlace F => Real.log (w (x (b w)))).Finite := by
  refine (Set.finite_iUnion (f := fun f => Function.mulSupport fun w : FinitePlace F => w (x f))
    fun f => FinitePlace.hasFiniteMulSupport (hx f)).subset fun w hw => Set.mem_iUnion.2 ⟨b w, ?_⟩
  rw [Function.mem_support] at hw
  rw [Function.mem_mulSupport]
  intro h1
  exact hw (by rw [h1, Real.log_one])
/-- 给出 infinitePlaceMult_2 的计算公式。 -/ theorem powEqAdd_2 {F φ : Type} [Field F] [NumberField F] [Finite φ] (x y : φ → F) (hx : ∀ f, x f ≠ 0)
    (hy : ∀ f, y f ≠ 0) (m k : ℕ) (a : InfinitePlace F → φ) (b : FinitePlace F → φ) :
    infinitePlaceMult_2 (fun f => x f ^ m * y f ^ k) a b = m * infinitePlaceMult_2 x a b + k * infinitePlaceMult_2 y a b := by
  have key : ∀ r t : ℝ, r ≠ 0 → t ≠ 0 → Real.log (r ^ m * t ^ k) = m * Real.log r + k * Real.log t :=
    fun r t hr ht0Aux => by rw [Real.log_mul (pow_ne_zero _ hr) (pow_ne_zero _ ht0Aux), Real.log_pow, Real.log_pow]
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v) ^ m * y (a v) ^ k)) =
      m * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v))) +
        k * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (y (a v))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, map_pow, map_pow, key _ _ (InfinitePlace.pos_iff.2 (hx _)).ne' (InfinitePlace.pos_iff.2 (hy _)).ne']
    ring
  have hs : ∀ (z : φ → F) (c : ℝ), (∀ f, z f ≠ 0) →
      (Function.support fun w : FinitePlace F => c * Real.log (w (z (b w)))).Finite := fun z c hz =>
    (supportGtLog_6 z hz b).subset fun w hw => by
      rw [Function.mem_support] at hw ⊢
      exact right_ne_zero_of_mul hw
  have e2 : ∑ᶠ w : FinitePlace F, Real.log (w (x (b w) ^ m * y (b w) ^ k)) =
      m * ∑ᶠ w : FinitePlace F, Real.log (w (x (b w))) + k * ∑ᶠ w : FinitePlace F, Real.log (w (y (b w))) := by
    rw [mul_finsum, mul_finsum, ← finsum_add_distrib (hs x m hx) (hs y k hy)]
    refine finsum_congr fun w => ?_
    rw [map_mul, map_pow, map_pow, key _ _ (FinitePlace.pos_iff.2 (hx _)).ne' (FinitePlace.pos_iff.2 (hy _)).ne']
  simp only [infinitePlaceMult_2]
  rw [e1, e2]
  ring
/-- 以 ∑ g, logHeight₁ (v g) 作为有限和的上界。 -/ theorem infinitePlaceLeLogHeight_2 (sizes : NumFieldInfinitePlaceCond_4) {F Φ : Type} [Field F] [NumberField F] [Fintype Φ]
    (v : Φ → F) (hvAux : ∀ g, v g ≠ 0) (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (a w))) + ∑ᶠ w : FinitePlace F, Real.log (w (v (b w))) ≤
      ∑ g, logHeight₁ (v g) := by
  obtain ⟨hfin, hle⟩ := sizes F Φ v a b
  have hlpAux : ∀ r : ℝ, Real.log r ≤ Real.posLog r := fun r => show Real.log r ≤ max 0 (Real.log r) from le_max_right _ _
  refine le_trans (add_le_add ?_ ?_) hle
  · exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hlpAux _) (Nat.cast_nonneg _)
  · exact finsum_le_finsum (supportGtLog_6 v hvAux b) hfin fun w => hlpAux _
/-- 证明条件 TaylorExpansionCond_4。 -/ theorem familyCover : TaylorExpansionCond_4 := by
  intro family cover sizes product γ Φ B _ _ _ s 𝓜 I elimPos hcomp n k hn C
  obtain ⟨D', hD'⟩ := family γ Φ B s 𝓜 I elimPos hcomp n hn
  obtain ⟨e, he⟩ := hD' k (⌈(D' : ℝ) * Fintype.card Φ * max C 0⌉₊ + 1)
  set scale : ℕ := ⌈(D' : ℝ) * Fintype.card Φ * max C 0⌉₊ + 1 with cardMax_5
  refine ⟨e, fun 𝒞 l D p₀ d C' h𝒞 idealSpan_48 r hr => ?_⟩
  have : Fintype 𝒞 := h𝒞.fintype
  obtain ⟨𝒜, hEt, formHeight, hEvalGtElim⟩ :=
    cover γ Φ B s 𝓜 𝒞 (fun f => { f.1 with N := scale * f.1.N }) (scale * l) (scale * D + D')
  have unitAux_2 : 𝒜.AlgebraMapRedCond I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, inrAux_38, hLtOfLeOfLtLeMaxRight, hR₀⟩ := idealSpan_48 p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, hdegAux, hEq34, hA⟩ := he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ inrAux_38 hLtOfLeOfLtLeMaxRight
    have hR : ∀ (i : Fin m) (f : 𝒞), ∃ R, R ∈ smDep p _ _ 1 e ∧
        FrameTopSideSideData.FpDual 𝓜 { f.1 with N := scale * f.1.N } (scale * l) (scale * D + D') p n c (Q i) R := by
      intro i f
      obtain ⟨R₀, hSizes, hTriEq⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ hSizes hTriEq
    choose R hEvalGt hSubalgebraEndMembership using hR
    refine ⟨m, Q, A, R, h, hh, hdegAux, hEq34, fun i => ⟨qMemDep (hA i).1 ?_, fun f => ⟨qMemDep (hEvalGt i f) ?_,
      formHeight p n c f (Q i) (R i f) (hSubalgebraEndMembership i f)⟩⟩⟩ <;> exact Nat.cast_le.2 (le_max_left _ _)
  obtain ⟨ρ, hρ, hDenEq_3⟩ := product γ (Fin s) Bool (TowerConstsAux Φ s) 𝒞 𝒜 I n (max e p₀) e d trivial hn (hEt I elimPos) unitAux_2
    1 one_pos (max (max C C') 0) r hr
  refine ⟨ρ, hρ, ?_⟩
  intro F _ _ hd J c t ϑ v u a b hdisc hc hcg hValuePos_4 hvAux hu hdl hW hOneEq_13 ha hb horder
  have hJA : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    have h3 : 0 < ρ * J := by linarith
    exact (pos_of_mul_pos_right h3 hρ.le).le
  have hd0Aux : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  obtain ⟨-, hinv, oneLeExpExp, -, -⟩ := elimPos F c t ϑ v hc (isUnit_iff_ne_zero.2 hdl) hW hOneEq_13
  have hv0Aux : ∀ g, v g ≠ 0 := fun g h0 => by
    have h1 := hinv g
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hMvPolyNeMulNeZero : ∀ (κ : FrameTopSideSideData Φ B s) (l₀ D₀ : ℕ), κ.mvP4 𝓜 l₀ D₀ v u ≠ 0 := fun κ l₀ D₀ =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hv0Aux _)) (pow_ne_zero _ (hv0Aux _))) (Units.ne_zero _)
  obtain ⟨hD0, hPolyGtMap, hz, hβ⟩ := hEvalGtElim F c t ϑ v u hdl hW hOneEq_13
  have hle : ∀ x : ℝ, x ≤ max (max C C') 0 → x * J ≤ max (max C C') 0 * J := fun x hx =>
    mul_le_mul_of_nonneg_right hx hJA
  let a' : InfinitePlace F → 𝒞 := fun w => ⟨a w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w => ⟨b w, (hb w).1⟩
  have hfunAux : (fun f : 𝒞 => evalDerivation c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      derivationAux_2 c (Sum.elim t fun j => (u j : F)) 𝒜.D) =
      fun f : 𝒞 => f.1.mvP4 𝓜 l D v u ^ scale * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [FrameTopSideSideData.mvP4, Units.val_pow_eq_pow_val]
    ring
  have hsum := powEqAdd_2 (fun f : 𝒞 => f.1.mvP4 𝓜 l D v u) (fun f : 𝒞 => v f.1.top)
    (fun f => hMvPolyNeMulNeZero _ _ _) (fun f => hv0Aux _) scale D' a' b'
  have hS : infinitePlaceMult_2 (fun f : 𝒞 => f.1.mvP4 𝓜 l D v u) a' b' =
      infinitePlaceMult_2 (fun κ : FrameTopSideSideData Φ B s => κ.mvP4 𝓜 l D v u) a b := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ infinitePlaceMult_2 (fun f : 𝒞 => v f.1.top) a' b' := by
    have := infinitePlaceLeLogHeight_2 sizes v hv0Aux (fun w => (a w).top) (fun w => (b w).top)
    show -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (a w).top)) +
      ∑ᶠ w : FinitePlace F, Real.log (w (v (b w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ Fintype.card Φ * (d * (max C 0 * J)) := by
    have hg : ∀ g, logHeight₁ (v g) ≤ d * (max C 0 * J) := fun g => by
      have h1 := hvAux g
      rw [AbcStatement.ht, hd, div_le_iff₀ hd0Aux] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) hJA
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 hd0Aux.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) := Finset.sum_le_sum fun g _ => hg g
      _ = Fintype.card Φ * (d * (max C 0 * J)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hAevalEqPow : (D' : ℝ) * Fintype.card Φ * max C 0 + 1 ≤ scale := by
    rw [cardMax_5]; push_cast; linarith [Nat.le_ceil ((D' : ℝ) * Fintype.card Φ * max C 0)]
  have hordAux : 1 * J ≤ infinitePlaceMult_2 (fun f : 𝒞 => evalDerivation c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      derivationAux_2 c (Sum.elim t fun j => (u j : F)) 𝒜.D) a' b' := by
    rw [hfunAux, hsum, hS]
    have hDMemJ : 0 ≤ (d : ℝ) * J := mul_nonneg hd0Aux.le hJA
    have h1 : (scale : ℝ) * (d * J) ≤ scale * infinitePlaceMult_2 (fun κ : FrameTopSideSideData Φ B s => κ.mvP4 𝓜 l D v u) a b :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * infinitePlaceMult_2 (fun f : 𝒞 => v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (Fintype.card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * Fintype.card Φ * max C 0 + 1) * (d * J) ≤ scale * (d * J) :=
      mul_le_mul_of_nonneg_right hAevalEqPow hDMemJ
    have hdn : 0 < d := by exact_mod_cast hd0Aux
    have hd1Aux : (1 : ℝ) ≤ d := by exact_mod_cast hdn
    have h5 : J ≤ d * J := le_mul_of_one_le_left hJA hd1Aux
    linarith
  exact hDenEq_3 F hd J c (Sum.elim t fun j => (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i => match i with
      | .inl i => by
        show ht (t i) ≤ _
        rw [← oneLeExpExp i]
        exact (hvAux _).trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (hValuePos_4.trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))) hD0 hPolyGtMap
    (fun f h0 => hMvPolyNeMulNeZero _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i => by rw [hz (b' w) i]; exact (hb w).2 i) (fun w i => by rw [hz (a' w) i]; exact (ha w).2 i) hordAux
end Arithmetic.V.FinitePlaceCoreTheory
end
end

/- P.M73865 -/
section
noncomputable section
namespace Arithmetic.One
open Polynomial Arithmetic.submoduleMatrix.NumberFieldSide
namespace ArithRelativeFormCond_4
/-- 证明所列各项首一多项式条件。 -/ theorem monicEqD {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] {d : ℕ} (t : Fin d → R) :
    (arithmeticOne_3 t).Monic ∧ (arithmeticOne_3 t).natDegree = d := by
  have h := degree_sum_fin_lt t
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [arithmeticOne_3, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
/-- 给出 (arithmeticOne_3 t).map f 的等价表达式。 -/ theorem polynomialMapSumGt_2 {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (f : R →+* S)
    {d : ℕ} (t : Fin d → R) : (arithmeticOne_3 t).map f = arithmeticOne_3 (fun l => f (t l)) := by
  simp [arithmeticOne_3, Polynomial.map_sum]
/-- 给出 arithmeticOne_3 (lmulCharpoly d x₀) 的等价表达式。 -/ theorem lmulCharpolyEqLmul {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F)
    (hd : Module.finrank ℚ F = d) : arithmeticOne_3 (lmulCharpoly d x₀) = (Algebra.lmul ℚ F x₀).charpoly := by
  have hm := LinearMap.charpoly_monic (Algebra.lmul ℚ F x₀)
  have hn : (Algebra.lmul ℚ F x₀).charpoly.natDegree = d := by
    rw [LinearMap.charpoly_natDegree, hd]
  conv_rhs => rw [hm.as_sum, hn]
  rw [arithmeticOne_3, ← Fin.sum_univ_eq_sum_range (fun i => C ((Algebra.lmul ℚ F x₀).charpoly.coeff i) * X ^ i) d]
  rfl
/-- 由外延性得含结构映射的等式。 -/ theorem matrixEq_170 {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] {d : ℕ}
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
/-- 证明左端非零。 -/ theorem matrixNeZero_9 {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] [IsAlgClosed L]
    {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (e : Module.Basis (Fin d) ℚ F) :
    (Matrix.of fun i j => σ i (e j)).det ≠ 0 := by
  have hT : (Matrix.of fun i j => σ i (e j)) = (Algebra.embeddingsMatrixReindex ℚ L e σ).transpose := by
    ext i j
    rfl
  rw [hT, Matrix.det_transpose]
  intro h0
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ L e σ
  rw [h0, zero_pow two_ne_zero, ← map_zero (algebraMap ℚ L)] at h
  exact Algebra.discr_not_zero_of_basis ℚ e ((algebraMap ℚ L).injective h)
/-- 化简左端为 ∏ i, (X - C (σ i x))。 -/ theorem lmulEqProd {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] [IsAlgClosed L]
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
    ← Matrix.charpoly_map, hM, Matrix.charpoly_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ,
    Matrix.mul_one, Matrix.charpoly_diagonal]
/-- 给出 (∏ i, (X - C (v i))).roots 的等价表达式。 -/ theorem rootsEqMultiset {R : Type} [CommRing R] [IsDomain R] {d : ℕ} (v : Fin d → R) :
    (∏ i, (X - C (v i))).roots = Multiset.map v Finset.univ.val := by
  have h := roots_multiset_prod_X_sub_C (Multiset.map v Finset.univ.val)
  rwa [Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod] at h
/-- 给出基数的等价表达式。 -/ theorem univEqMultiset {α : Type} [DecidableEq α] {d : ℕ} (f : Fin d → α) (c : α) :
    (Finset.univ.filter fun j => f j = c).card = Multiset.count c (Multiset.map f Finset.univ.val) := by
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ => eq_comm
/-- 选取满足所列约束的 e。 -/ theorem existsCardCardSubtype {α : Type} [DecidableEq α] {d : ℕ} (f g : Fin d → α)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∃ e : Fin d ≃ Fin d, ∀ i, g (e i) = f i := by
  have hc : ∀ c, Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := fun c => by
    rw [Fintype.card_subtype, Fintype.card_subtype, univEqMultiset, univEqMultiset, h]
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), Equiv.ofFiberEquiv_map _⟩
/-- 用系数定义 powerSeriesDualNumber。 -/ def powerSeriesDualNumber (L : Type) [CommRing L] : PowerSeries L →+* DualNumber L where
  toFun f := TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr (PowerSeries.coeff 1 f)
  map_one' := by ext <;> simp [PowerSeries.coeff_one]
  map_mul' f g := by
    ext
    · simp
    · simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp
/-- 给出 powerSeriesDualNumber L f 的等价表达式。 -/ theorem trivSqZeroExtEq {L : Type} [CommRing L] (f : PowerSeries L) :
    powerSeriesDualNumber L f = TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr (PowerSeries.coeff 1 f) :=
  rfl
/-- 化简左端为 (derivative P).eval y * b + U.eval y。 -/ theorem evalEqDerivative_4 {L : Type} [CommRing L] (P U : L[X]) (y b : L) :
    (eval (TrivSqZeroExt.inl y + TrivSqZeroExt.inr b)
      (P.map (TrivSqZeroExt.inlHom L L) + C DualNumber.eps * U.map (TrivSqZeroExt.inlHom L L))).snd =
      (derivative P).eval y * b + U.eval y := by
  have hsq : (TrivSqZeroExt.inr b : DualNumber L) ^ 2 = 0 := by
    rw [sq, TrivSqZeroExt.inr_mul_inr]
  have hinl : ∀ Q : L[X], eval (TrivSqZeroExt.inl y) (Q.map (TrivSqZeroExt.inlHom L L)) =
      TrivSqZeroExt.inl (Q.eval y) := fun Q => eval_map_apply (TrivSqZeroExt.inlHom L L) y
  rw [eval_add_of_sq_eq_zero _ _ _ hsq]
  simp [derivative_map, hinl]
  ring
/-- 给出 (TrivSqZeroExt.inr b : DualNumber L) 的等价表达式。 -/ theorem trivSqZeroExtEqDualNumber {L : Type} [CommRing L] (b : L) :
    (TrivSqZeroExt.inr b : DualNumber L) = DualNumber.eps * TrivSqZeroExt.inl b := by
  ext <;> simp
end ArithRelativeFormCond_4
open ArithRelativeFormCond_4 in
/-- 证明条件 ArithRelativeFormCond_4。 -/ theorem lmulCharpolyPowerSeries : ArithRelativeFormCond_4 := by
  intro ext4 hRootAux_3 F L _ _ _ _ _ d x₀ σ u γ hd subgroupSubgroupEquiv_5
  classical
  set t := lmulCharpoly d x₀ with ht
  set U : ℚ[X] := ∑ l, C (u l) * X ^ (l : ℕ) with hU
  set G : (PowerSeries L)[X] := arithmeticOne_3 (fun l => PowerSeries.map (algebraMap ℚ L) (γ l)) with hG
  have hGLeSize : (arithmeticOne_3 t).map (algebraMap ℚ L) = ∏ i, (X - C (σ i x₀)) := by
    rw [ht, lmulCharpolyEqLmul x₀ hd, lmulEqProd σ x₀ hd]
  have hsym : ∀ s ∈ rangeCoeff_2 d G, PowerSeries.coeff 0 s = 0 → s = 0 := by
    intro s hs h0
    let φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries L := (PowerSeries.map (algebraMap ℚ L)).toRatAlgHom
    have hmem : s ∈ rangeCoeffSymbols (φ ∘ γ) := List.mem_append_left _ hs
    rw [ext4.1 _ _ φ d γ] at hmem
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hmem
    have rEqZero : PowerSeries.coeff 0 f = 0 := by
      apply (algebraMap ℚ L).injective
      simpa [φ] using h0
    rw [subgroupSubgroupEquiv_5.2 f hf rEqZero, map_zero]
  obtain ⟨a, hPolyEqZero_2, -, hValIff⟩ := hRootAux_3 L d G (monicEqD _).1 (monicEqD _).2 hsym
  have hconst : ∏ j, (X - C (PowerSeries.coeff 0 (a j))) = ∏ i, (X - C (σ i x₀)) := by
    have h := congrArg (Polynomial.map (PowerSeries.constantCoeff (R := L))) hPolyEqZero_2
    have h1 : ∀ l, PowerSeries.constantCoeff (PowerSeries.map (algebraMap ℚ L) (γ l)) = algebraMap ℚ L (t l) :=
      fun l => by rw [← (subgroupSubgroupEquiv_5.1 l).1, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
    rw [hG, polynomialMapSumGt_2] at h
    simp only [h1] at h
    rw [← hGLeSize, polynomialMapSumGt_2, h]
    simp [Polynomial.map_prod]
  have hroots : Multiset.map (fun j => PowerSeries.coeff 0 (a j)) Finset.univ.val =
      Multiset.map (fun i => σ i x₀) Finset.univ.val := by
    rw [← rootsEqMultiset, hconst, rootsEqMultiset]
  obtain ⟨e, he⟩ := existsCardCardSubtype _ _ hroots.symm
  refine ⟨fun i => a (e i), ?_, fun i => ⟨he i, ?_⟩⟩
  · rw [hPolyEqZero_2]
    exact (Equiv.prod_comp e fun j => X - C (a j)).symm
  set y := σ i x₀ with hy
  set m := rootMultiplicity x₀ ((arithmeticOne_3 t).map (algebraMap ℚ F)) with hm
  have hLogLeL : m = Multiset.count y (Multiset.map (fun i => σ i x₀) Finset.univ.val) := by
    rw [← rootsEqMultiset, ← hGLeSize, count_roots, hm,
      eq_rootMultiplicity_map (σ i : F →+* L).injective x₀, Polynomial.map_map]
    congr 2
    exact (σ i).comp_algebraMap
  have hm1 : 1 ≤ m := by
    rw [hLogLeL]
    exact Multiset.one_le_count_iff_mem.2 (Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  have hdvd : (X - C (a (e i))) ^ m ∣ G := by
    rw [hPolyEqZero_2, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j => PowerSeries.coeff 0 (a j) = y)]
    refine Dvd.dvd.mul_right (dvd_of_eq ?_) _
    have h : ∀ j ∈ Finset.univ.filter (fun j => PowerSeries.coeff 0 (a j) = y),
        X - C (a j) = X - C (a (e i)) := fun j hj => by
      rw [hValIff j (e i) ((Finset.mem_filter.1 hj).2.trans (he i).symm)]
    rw [Finset.prod_congr rfl h, Finset.prod_const, univEqMultiset (fun j => PowerSeries.coeff 0 (a j)) y,
      hroots, ← hLogLeL]
  have oneLeExpExp : eval (a (e i)) (hasseDeriv (m - 1) G) = 0 := by
    have hG0Aux : G ≠ 0 := (monicEqD _).1.ne_zero
    have hlt : m - 1 < rootMultiplicity (a (e i)) G := by
      have := (le_rootMultiplicity_iff hG0Aux).2 hdvd
      omega
    have h1 := isRoot_iterate_derivative_of_lt_rootMultiplicity hlt
    rw [← factorial_smul_hasseDeriv, IsRoot.def, LinearMap.smul_apply, eval_smul, nsmul_eq_mul] at h1
    have hNeA : ((m - 1).factorial : PowerSeries L) ≠ 0 := fun h => by
      have h2 := congrArg (PowerSeries.coeff 0) h
      simp [Nat.factorial_ne_zero] at h2
    exact (mul_eq_zero.1 h1).resolve_left hNeA
  have hGEqMvPoly : G.map (powerSeriesDualNumber L) =
      ((arithmeticOne_3 t).map (algebraMap ℚ L)).map (TrivSqZeroExt.inlHom L L) +
        C DualNumber.eps * (U.map (algebraMap ℚ L)).map (TrivSqZeroExt.inlHom L L) := by
    have h1 : ∀ l, powerSeriesDualNumber L (PowerSeries.map (algebraMap ℚ L) (γ l)) =
        TrivSqZeroExt.inl (algebraMap ℚ L (t l)) + DualNumber.eps * TrivSqZeroExt.inl (algebraMap ℚ L (u l)) :=
      fun l => by rw [trivSqZeroExtEq, PowerSeries.coeff_map, PowerSeries.coeff_map, (subgroupSubgroupEquiv_5.1 l).1, (subgroupSubgroupEquiv_5.1 l).2,
        trivSqZeroExtEqDualNumber]
    rw [hG, polynomialMapSumGt_2, polynomialMapSumGt_2, polynomialMapSumGt_2, hU]
    simp only [h1, arithmeticOne_3, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, C_add, C_mul,
      Finset.mul_sum]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [TrivSqZeroExt.inlHom_apply]
    ring
  have hfo := congrArg (fun z => (powerSeriesDualNumber L z).snd) oneLeExpExp
  simp only [map_zero, TrivSqZeroExt.snd_zero] at hfo
  rw [← eval_map_apply, ← hasseDeriv_map, hGEqMvPoly, trivSqZeroExtEq, he i, map_add, ← smul_eq_C_mul, map_smul,
    smul_eq_C_mul, hasseDeriv_map (TrivSqZeroExt.inlHom L L), hasseDeriv_map (TrivSqZeroExt.inlHom L L), evalEqDerivative_4,
    hasseDeriv_map, hasseDeriv_map, derivative_map,
    eval_map_algebraMap, eval_map_algebraMap] at hfo
  have hσ : ∀ P : ℚ[X], aeval (σ i x₀) P = σ i (aeval x₀ P) := fun P => aeval_algHom_apply (σ i) x₀ P
  rw [hσ, hσ] at hfo
  have hF0 : (arithmeticOne_3 t).map (algebraMap ℚ F) ≠ 0 := ((monicEqD t).1.map _).ne_zero
  have hD : aeval x₀ (derivative (hasseDeriv (m - 1) (arithmeticOne_3 t))) ≠ 0 := by
    intro h0
    rw [← eval_map_algebraMap, ← derivative_map, ← hasseDeriv_map] at h0
    have hcomp := LinearMap.congr_fun (hasseDeriv_comp (R := F) 1 (m - 1)) ((arithmeticOne_3 t).map (algebraMap ℚ F))
    rw [LinearMap.comp_apply, hasseDeriv_one', show 1 + (m - 1) = m by omega, Nat.choose_one_right,
      LinearMap.smul_apply] at hcomp
    rw [hcomp, eval_smul, smul_eq_zero] at h0
    have h3 := eval_iterate_derivative_rootMultiplicity (p := (arithmeticOne_3 t).map (algebraMap ℚ F)) (t := x₀)
    rw [← hm, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul] at h3
    have h4 := eval_divByMonic_pow_rootMultiplicity_ne_zero x₀ hF0
    rw [← hm] at h4
    rcases h0 with h0 | h0
    · omega
    · rw [h0, smul_zero] at h3
      exact h4 (by simpa [Nat.factorial_ne_zero] using h3.symm)
  show PowerSeries.coeff 1 (a (e i)) =
    σ i (-aeval x₀ (hasseDeriv (m - 1) U) / aeval x₀ (derivative (hasseDeriv (m - 1) (arithmeticOne_3 t))))
  rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero (σ i)).2 hD)]
  linear_combination hfo
end Arithmetic.One
end
end

end
