import Conjectures.Goldbach.AlreadFieldsFixed.WittUnitsAndDerivatives
import Conjectures.Goldbach.AlreadFieldsFixed.SquareZeroLifts
import Conjectures.Goldbach.AlreadFieldsFixed.EliminationCoefficients
import Conjectures.Goldbach.AlreadFieldsFixed.AdjugateAndSpectrum

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 从局部化与商环构造点，研究正特征下维特多项式的张成空间。 -/

/- P.M31493 -/
/- 控制消元所需的次数和系数的增长。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond
open AbcStatement MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)
namespace LiftCond_12
/-- 由Function.extend构造extendSingle。 -/
def extendSingle {ι R : Type} {r : ℕ} [DecidableEq ι] [AddCommMonoid R] (e : Fin r → ι) (l₀ : ι)
    (v : Fin r → R) (d : R) :
    ι → R :=
  Function.extend e v 0 + (Pi.single l₀ d : ι → R)
/-- 分情形证明extendSingle恒等式。 -/
theorem extendSingleEq {ι R S : Type} {r : ℕ} [DecidableEq ι] [CommRing R] [CommRing S] (φ : R →+* S)
    (e : Fin r → ι) (l₀ : ι) (v : Fin r → R) (d : R) (l : ι) :
    φ (extendSingle e l₀ v d l) = extendSingle e l₀ (φ ∘ v) (φ d) l := by
  unfold extendSingle
  rw [Pi.add_apply, Pi.add_apply, map_add, Function.apply_extend φ]
  congr 1
  · congr 1
    funext x
    simp
  · by_cases h : l = l₀
    · subst h
      simp
    · simp [h]
/-- 改写后证明和式恒等式。 -/
theorem extendSingleEqSum {ι K : Type} [Fintype ι] [DecidableEq ι] [CommRing K] {r : ℕ}
    {e : Fin r → ι}
    (he : Function.Injective e) (l₀ : ι) (v : Fin r → K) (d : K) (w : ι → K) :
    ∑ l, w l * extendSingle e l₀ v d l = ∑ k, w (e k) * v k + w l₀ * d := by
  unfold extendSingle
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · symm
    refine Fintype.sum_of_injective e he _ _ (fun l hl => ?_) (fun k => ?_)
    · simp [Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩)]
    · rw [he.extend_apply]
  · simp [Pi.single_apply]
/-- 整理多项式得和式为零。 -/
theorem extendSingleEqZero {μ ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    (M : μ → ι → K) {r : ℕ}
    {f : Fin r → μ} {e : Fin r → ι} (he : Function.Injective e) (l₀ : ι)
    (hspanA : ∀ m, M m ∈ Submodule.span K (Set.range (M ∘ f))) (m : μ) :
    ∑ l, M m l * extendSingle e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l = 0 := by
  set N : Matrix (Fin r) (Fin r) K := Matrix.of fun i j => M (f i) (e j)
  set a := extendSingle e l₀ (fun k => (N.updateCol k fun i => M (f i) l₀).det) (-N.det)
  let φ : (ι → K) →ₗ[K] K :=
    { toFun := fun w => ∑ l, w l * a l
      map_add' := fun w w' => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [mul_assoc, Finset.mul_sum] }
  have mulLeAdd : ∀ i, φ (M (f i)) = 0 := fun i => by
    change ∑ l, M (f i) l * a l = 0
    rw [extendSingleEqSum he]
    have hvAux : ∀ k, (N.updateCol k fun i => M (f i) l₀).det = N.cramer (fun i => M (f i) l₀) k :=
      fun k => (Matrix.cramer_apply _ _ k).symm
    have h : ∑ k, M (f i) (e k) * (N.cramer fun i => M (f i) l₀) k = N.det * M (f i) l₀ := by
      have h' := congrFun (Matrix.mulVec_cramer N fun i => M (f i) l₀) i
      simpa [Matrix.mulVec, dotProduct, N] using h'
    simp only [hvAux]
    rw [h]
    ring
  have hle : Submodule.span K (Set.range (M ∘ f)) ≤ LinearMap.ker φ :=
    Submodule.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ mulLeAdd i
  exact hle (hspanA m)
/-- 用反证法证明Function.Injective。 -/
theorem injectiveAux_16 {μ ι K : Type} [Field K] (M : μ → ι → K) {r : ℕ} {f : Fin r → μ}
    {e : Fin r → ι} (h : (Matrix.of fun i j => M (f i) (e j)).det ≠ 0) : Function.Injective e := by
  intro k k' hkkImpl
  by_contra hNeA
  exact h (Matrix.det_zero_of_column_eq hNeA fun i => by simp [hkkImpl])
/-- 用反证法证明所需的l₀存在。 -/
theorem rangeNotMem {μ ι K : Type} [Fintype ι] [Field K] (M : μ → ι → K) {r : ℕ}
    {f : Fin r → μ}
    {e : Fin r → ι} (h : (Matrix.of fun i j => M (f i) (e j)).det ≠ 0)
    (aevalElim_16 : ∃ a : ι → K, a ≠ 0 ∧ ∀ m, ∑ l, M m l * a l = 0) : ∃ l₀, l₀ ∉ Set.range e := by
  obtain ⟨a, ha, hm⟩ := aevalElim_16
  by_contra hallAux
  push Not at hallAux
  have he := injectiveAux_16 M h
  have hmul : (Matrix.of fun i j => M (f i) (e j)).mulVec (a ∘ e) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply, Pi.zero_apply]
    rw [Fintype.sum_of_injective e he _ (fun l => M (f i) l * a l) (fun l hl => absurd (hallAux l) hl)
      (fun k => rfl)]
    exact hm (f i)
  have hz := Matrix.eq_zero_of_mulVec_eq_zero h hmul
  exact ha (funext fun l => by
    obtain ⟨k, rfl⟩ := hallAux l
    exact congrFun hz k)
end LiftCond_12
end Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond
end
end
section
noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond
open AbcStatement MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)
namespace LiftCond_6
/-- 由sumAlgEquiv构造mvPolyAux_202。 -/
def mvPolyAux_202 {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial π ℤ) :=
  sumAlgEquiv ℤ ι π (rename Sum.swap Q)
/-- 用归纳法证明subst恒等式。 -/
theorem aevalEq_76 {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ) :
    subst p Q = map (aeval p).toRingHom (mvPolyAux_202 Q) := by
  unfold subst mvPolyAux_202
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k hP =>
    simp only [map_mul, hP]
    congr 1
    rcases k with k | i <;> simp
/-- 改写后证明系数恒等式。 -/
theorem coeffEqAeval_2 {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ)
    (m : ι →₀ ℕ) :
    (subst p Q).coeff m = aeval p ((mvPolyAux_202 Q).coeff m) := by
  rw [aevalEq_76, coeff_map]
  rfl
/-- 用反证法证明系数为零。 -/
theorem mvPolyEqZero_11 {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) (m : ι →₀ ℕ) (i : ι)
    (hm : Q.totalDegree < m i) : (mvPolyAux_202 Q).coeff m = 0 := by
  ext γ
  have key : (rename Sum.swap Q).coeff (Finsupp.sumElim m γ) = 0 := by
    by_contra h
    have h1 : (Finsupp.sumElim m γ).degree ≤ (rename Sum.swap Q).totalDegree :=
        le_totalDegree (mem_support_iff.2 h)
    have h2 := totalDegree_rename_le Sum.swap Q
    have h3 := Finsupp.le_degree (Sum.inl i) (Finsupp.sumElim m γ)
    simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h3
    omega
  simpa [mvPolyAux_202, MvPolyBddDegreeCond.sumAlgEquivEqCoeff] using key
/-- 由hQ推出BddDegA。 -/
theorem boundedDegreeMvPoly_12 {π ι : Type} {g : ℕ} {Q : MvPolynomial (π ⊕ ι) ℤ}
    (hQ : BddDegA g Q)
    (m : ι →₀ ℕ) : BddDegA g ((mvPolyAux_202 Q).coeff m) :=
  MvPolyBddDegreeCond.boundedDegreeSumAlgEquiv (MvPolyBddDegreeCond.boundedDegreeRename hQ _) m
/-- 改写后证明和式恒等式。 -/
theorem sumEq_39 {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] (T : Finset ι)
    (f : ι → F) (hf : ∀ l ∈ T, f l = 0) : ∑ l, f l = ∑ j : {i // i ∉ T}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f]
  simp [hf]
/-- 逐点定义stageMultiplicity。 -/
def stageMultiplicity {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} (β : κ → Fin (D + 1)) : κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (β j : ℕ)
/-- 逐点验证Function.Injective。 -/
theorem injectiveAux_65 {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} :
    Function.Injective (stageMultiplicity : (κ → Fin (D + 1)) → κ →₀ ℕ) := fun β β' h =>
  funext fun j => Fin.ext (by simpa [stageMultiplicity] using DFunLike.congr_fun h j)
/-- 以求和定义mvPolyAux_203。 -/
def mvPolyAux_203 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) :
    MvPolynomial κ F :=
  ∑ β, monomial (stageMultiplicity β) (a β)
/-- 改写后证明系数恒等式。 -/
theorem mvPolyEq_121 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F)
    (β : κ → Fin (D + 1)) : (mvPolyAux_203 a).coeff (stageMultiplicity β) = a β := by
  classical
  rw [mvPolyAux_203, coeff_sum, Finset.sum_eq_single β]
  · simp
  · intro β' _ hβ'
    rw [coeff_monomial]
    exact ite_eq_right_iff.2 fun h => absurd (injectiveAux_65 h) hβ'
  · simp
/-- 化简后证明求值恒等式。 -/
theorem aevalEqSum_2 {κ F A : Type} [Fintype κ] [DecidableEq κ] [CommRing F] [CommRing A]
    [Algebra F A] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) (v : κ → A) :
    aeval v (mvPolyAux_203 a) = ∑ β, a β • ∏ j, v j ^ (β j : ℕ) := by
  simp [mvPolyAux_203, aeval_monomial, Finsupp.prod_fintype, stageMultiplicity, Algebra.smul_def]
/-- 改写后证明mvPolyAux_203非零。 -/
theorem mvPolyNeZero_9 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    {a : (κ → Fin (D + 1)) → F}
    (ha : a ≠ 0) : mvPolyAux_203 a ≠ 0 := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 ha
  intro h
  have hc := mvPolyEq_121 a β
  rw [h] at hc
  exact hβ (by simpa using hc.symm)
/-- 定义fieldEqRange的取值规则。 -/
def fieldEqRange {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr o => X (.inr (o.elim l Subtype.val))
/-- 分情形证明所需的a存在。 -/
theorem actEqY {ι E F : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [Field F]
    (ε : E → MvPolynomial ι F)
    (n : ℕ) (hε : ∀ β (m : ι →₀ ℕ) i, n < m i → (ε β).coeff m = 0)
    (hcard : card (ι → Fin (n + 1)) < card E) :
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
end LiftCond_6
end Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond
end
end
section
noncomputable section
namespace Arithmetic.Variants.TupleHeightInequality.RenameSubfieldTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives
/-- 逐点定义mvPolyAux_159。 -/
def mvPolyAux_159 {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) :
    MvPolynomial ι R :=
  Matrix.det fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)
/-- 要求求值非零。 -/
def MvPolyAevalCond_20 : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F]
    [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F), AevalPderivCond T ρ x → aeval x (mvPolyAux_159 T ρ) ≠ 0
/-- 要求所需的q存在。 -/
def IsDomainMvPolyCond_2 : Prop := ∀ (ι A : Type) [Fintype ι] [DecidableEq ι] [CommRing A] [IsDomain A]
    (T : Finset ι)
  (ρ : ι → MvPolynomial ι A) (P : Ideal (MvPolynomial ι A)), P.IsPrime → (∀ i ∉ T, ρ i ∈ P) →
      mvPolyAux_159 T ρ ∉ P →
    ∃ q : Ideal (MvPolynomial ι A), q.IsPrime ∧ q ≤ P ∧ (∀ i ∉ T, ρ i ∈ q) ∧
      ∀ f : MvPolynomial T A, rename Subtype.val f ∈ q → f = 0
/-- 要求所需的K'存在。 -/
def CharZeroPointCond_2 : Prop := ∀ (K F ι : Type) [Field K] [CharZero K] [Field F] [CharZero F] [Fintype ι]
    (z : PtA K F)
  (T : Finset ι) (x : ι → F) (q : Ideal (MvPolynomial ι z.A)), q.IsPrime →
  Subfield.closure (z.A : Set K) = ⊤ → q ≤ RingHom.ker (eval₂Hom z.φ x) →
  (∀ f : MvPolynomial T z.A, rename Subtype.val f ∈ q → f = 0) →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : PtA K' F), SubmonoidEtaleCoordinatesIsOpenData z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧
      (∀ r ∈ q, eval₂ ((algebraMap K K').comp z.A.subtype) x' r = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤
/-- 要求CharZeroPointCond。 -/
def ArithVariantsCond_16 : Prop := MvPolyAevalCond_20 → IsDomainMvPolyCond_2 → CharZeroPointCond_2 →
    TopologicalSpaceENNRealCond.CharZeroPointCond
end Arithmetic.Variants.TupleHeightInequality.RenameSubfieldTheory
end
end
section
noncomputable section
namespace Arithmetic.Variants.TupleHeightInequality.RenameSubfieldTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm
/-- 逐点验证MvPolyAevalCond_20。 -/
theorem matrixAeval_3 : MvPolyAevalCond_20 := by
  intro ι R F _ _ _ _ _ T ρ x hx hdetAux
  classical
  set M : Matrix {l // l ∉ T} {l // l ∉ T} F := fun i j => aeval x (pderiv (j : ι) (ρ i))
  have hM : M.det = 0 :=
    (AlgHom.map_det (aeval x) (Matrix.of fun i j : {l // l ∉ T} =>
        pderiv (j : ι) (ρ i))).symm.trans hdetAux
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM
  set v : ι → F := fun l => if h : l ∈ T then 0 else w ⟨l, h⟩
  have hvAux : v = 0 := by
    refine hx.2 v (fun l hl => by simp [v, hl]) (fun i hi => ?_)
    have mulLeAdd := congrFun hw ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M] at mulLeAdd
    rw [← mulLeAdd]
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    simp [v, mul_comm]
    exact Finset.sum_congr rfl fun l _ => by simp [l.2]
  apply hw0
  funext j
  have hj := congrFun hvAux j
  simpa [v, j.2] using hj
end Arithmetic.Variants.TupleHeightInequality.RenameSubfieldTheory
end
end
section
noncomputable section
namespace Arithmetic.Variants.TupleHeightInequality.RenameSubfieldTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives
namespace ArithVariantsCond_16
/-- 用归纳法证明求值恒等式。 -/
theorem evalEqAeval_8 {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A)
    (y : ι → S)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    eval₂ ψ y (aeval (Sum.elim (fun k => C (c k)) X) f) = aeval (Sum.elim (ψ ∘ c) y) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact map_intCast (eval₂Hom ψ y) a
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]
/-- 用归纳法证明求值恒等式。 -/
theorem aevalEq_166 {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    map ψ (aeval (Sum.elim (fun k => C (c k)) X) f) =
        aeval (Sum.elim (fun k => C (ψ (c k))) X) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]
/-- 逐点验证mvPolyAux_159恒等式。 -/
theorem unfoldRingHomGt {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]
    (ψ : R →+* S)
    (T : Finset ι) (ρ : ι → MvPolynomial ι R) :
    mvPolyAux_159 T (fun i => map ψ (ρ i)) = map ψ (mvPolyAux_159 T ρ) := by
  unfold mvPolyAux_159
  refine Eq.trans ?_ (RingHom.map_det (map ψ) _).symm
  congr 1
  funext i j
  exact pderiv_map
end ArithVariantsCond_16
open ArithVariantsCond_16 in
/-- 逐点验证ArithVariantsCond_16。 -/
theorem hdownHlift : ArithVariantsCond_16 := by
  intro hdetAux hdownImpl hlift K F π ι _ _ _ _ _ z p T ρ x hp hclos het
  classical
  let c : π → z.A := fun k => ⟨p k, hp k⟩
  let mvPolyAeval_75 : ι → MvPolynomial ι z.A := fun i => aeval (Sum.elim (fun k => C (c k)) X) (ρ i)
  have hvalAux : (fun k => C (z.φ (c k))) = fun k => (C ((z.val ∘ p) k) : MvPolynomial ι F) := by
    funext k
    simp [c, PtA.val, hp k]
  have hmapAux : (fun i => map z.φ (mvPolyAeval_75 i)) = fun i => TopologicalSpaceENNRealCond.subst (z.val ∘ p) (ρ i) := by
    funext i
    simp only [mvPolyAeval_75, aevalEq_166, hvalAux, TopologicalSpaceENNRealCond.subst]
  have hComapAlgebraMap : ∀ f : MvPolynomial ι z.A, aeval x (map z.φ f) = eval₂ z.φ x f := by
    intro f
    simp [aeval_def, eval₂_map]
  have heval : ∀ i, eval₂ z.φ x (mvPolyAeval_75 i) = aeval x (TopologicalSpaceENNRealCond.subst (z.val ∘ p) (ρ i)) := by
    intro i
    rw [← congrFun hmapAux i, hComapAlgebraMap]
  set P := RingHom.ker (eval₂Hom z.φ x) with hP
  have hPprime : P.IsPrime := RingHom.ker_isPrime _
  have hmem : ∀ i ∉ T, mvPolyAeval_75 i ∈ P := by
    intro i hi
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, heval i]
    exact het.1 i hi
  have hjacImpl : mvPolyAux_159 T mvPolyAeval_75 ∉ P := by
    intro h
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, ← hComapAlgebraMap, ← unfoldRingHomGt, hmapAux] at h
    exact hdetAux ι F F T _ x het h
  obtain ⟨q, hq, hqPImpl, hNormEq_4, hLogLePow_13⟩ := hdownImpl ι z.A T mvPolyAeval_75 P hPprime hmem hjacImpl
  obtain ⟨K', _, _, x', z', hloc, hA, hx, hzeroA, hind, hadj⟩ := hlift K F ι z T x q hq hclos hqPImpl hLogLePow_13
  refine ⟨K', inferInstance, inferInstance, x', z', hloc, hA, hx, fun i hi => ?_, hind, hadj⟩
  have h := hzeroA (mvPolyAeval_75 i) (hNormEq_4 i hi)
  rwa [evalEqAeval_8] at h
end Arithmetic.Variants.TupleHeightInequality.RenameSubfieldTheory
end
end
end

/- P.M60393 -/
/- 控制消元所需的次数和系数的增长。 -/
section
section
noncomputable section
namespace Arithmetic.Variants.TupleHeightInequality.RenameSubfieldTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveLogDerivatives
namespace CharZeroPointCond_2
/-- 改写后证明IsLocalization.lift恒等式。 -/
theorem isLocalizationEq {R L E : Type*} [CommRing R] [CommRing L] [Field E] {M : Submonoid R}
    [Algebra R L]
    [IsLocalization M L] {f : R →+* E} (hf : ∀ s : M, IsUnit (f s)) (a : R) (s : M) :
    IsLocalization.lift hf (IsLocalization.mk' L a s) = f a / f s := by
  rw [IsLocalization.lift_mk', div_eq_mul_inv]
  congr 1
  simp [Units.val_inv_eq_inv_val, IsUnit.coe_liftRight]
variable {K F ι : Type} [Field K] [Field F] (z : PtA K F) (x : ι → F)
  (q : Ideal (MvPolynomial ι z.A))
/-- 把商环上的剩余类送入其全分式环。 -/
private def quotientFractionMap {R : Type} [CommRing R] (I : Ideal R) :
    R →+* FractionRing (R ⧸ I) :=
  (algebraMap (R ⧸ I) (FractionRing (R ⧸ I))).comp (Ideal.Quotient.mk I)
/-- 由algebraMap构造mvPolyFractionRing_3。 -/
def mvPolyFractionRing_3 : MvPolynomial ι z.A →+* FractionRing (MvPolynomial ι z.A ⧸ q) :=
  quotientFractionMap q
/-- 化简后证明mvPolyFractionRing_3恒等式。 -/
theorem iffIdealQuotient (r : MvPolynomial ι z.A) : mvPolyFractionRing_3 z q r = 0 ↔ r ∈ q := by
  rw [mvPolyFractionRing_3, quotientFractionMap, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial ι z.A ⧸ q) (FractionRing (MvPolynomial ι z.A ⧸ q))),
    Ideal.Quotient.eq_zero_iff_mem]
/-- 改写后证明IsFractionRing。 -/
theorem isFractionRingField (hK : Subfield.closure (z.A : Set K) = ⊤) : IsFractionRing z.A K := by
  refine IsFractionRing.of_field z.A K fun k => ?_
  have hk : k ∈ Subfield.closure (z.A : Set K) := hK ▸ Subfield.mem_top k
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.mp hk
  rw [Subring.closure_eq] at ha hb
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
variable {z q} in
/-- 改写后证明Function.Injective。 -/
theorem injectiveAux_75 {T : Finset ι}
    (hT : ∀ f : MvPolynomial T z.A, rename Subtype.val f ∈ q → f = 0) :
    Function.Injective ((mvPolyFractionRing_3 z q).comp C) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h := hT (C a) (by rw [rename_C]; exact (iffIdealQuotient z q _).mp ha)
  exact C_eq_zero.mp h
variable [q.IsPrime]
section Field
variable [IsFractionRing z.A K] (hC : Function.Injective ((mvPolyFractionRing_3 z q).comp C))
/-- 取toOverFunctionField为IsFractionRing.lift hC。 -/
def toOverFunctionField : K →+* FractionRing (MvPolynomial ι z.A ⧸ q) := IsFractionRing.lift hC
/-- 由lift_algebraMap推出toOverFunctionField恒等式。 -/
theorem isFractionRingLiftAlgebraMapEq (a : z.A) : toOverFunctionField z q hC a = mvPolyFractionRing_3 z q (C a) :=
  IsFractionRing.lift_algebraMap hC a
/-- 改写后证明eval₂恒等式。 -/
theorem evalEq_131 (r : MvPolynomial ι z.A) :
    eval₂ ((toOverFunctionField z q hC).comp z.A.subtype) (fun i => mvPolyFractionRing_3 z q (X i)) r = mvPolyFractionRing_3 z q r := by
  rw [← coe_eval₂Hom]
  exact RingHom.congr_fun (ringHom_ext (fun a => by simp [isFractionRingLiftAlgebraMapEq]) fun i => by simp) r
end Field
section Range
variable {R E : Type} [CommRing R] [Field E] (f : R →+* E) (g : R →+* F)
    (h : RingHom.ker f ≤ RingHom.ker g)
/-- 核的包含使第二个映射在第一个映射的像上良定义。 -/
private def rangePoint : PtA E F where
  A := f.range
  φ := (Ideal.Quotient.lift (RingHom.ker f) g fun _ he => RingHom.mem_ker.mp (h he)).comp
    (RingHom.quotientKerEquivRange f).symm.toRingHom
include h in
/-- 在像中代入代表元，消去商映射。 -/
private theorem rangePoint_val (l : R) : (rangePoint f g h).val (f l) = g l := by
  have hm : f l ∈ (rangePoint f g h).A := ⟨l, rfl⟩
  simp only [PtA.val, hm, ↓reduceDIte]
  have he : (RingHom.quotientKerEquivRange f).symm ⟨f l, hm⟩ = Ideal.Quotient.mk _ l := by
    rw [RingEquiv.symm_apply_eq]
    rfl
  change Ideal.Quotient.lift (RingHom.ker f) g
      (fun _ he => RingHom.mem_ker.mp (h he))
    ((RingHom.quotientKerEquivRange f).symm ⟨f l, hm⟩) = _
  rw [he]
  exact Ideal.Quotient.lift_mk _ _ _
end Range
/-- 在第二个映射的核处局部化。非零剩余类的分母和分子都在核外，
故交换二者得到同一子环内的逆元。 -/
private theorem liftToLocalPoint {R E : Type} [CommRing R] [Field E]
    (f : R →+* E) (g : R →+* F) (h : ∀ a, f a = 0 → g a = 0) :
    ∃ v : PtA E F, SubmonoidEtaleCoordinatesIsOpenData v ∧
      ∀ a, f a ∈ v.A ∧ v.val (f a) = g a := by
  let J := RingHom.ker g
  letI : J.IsPrime := RingHom.ker_isPrime g
  let L := Localization.AtPrime J
  have hg : ∀ s : J.primeCompl, IsUnit (g s) := fun s =>
    isUnit_iff_ne_zero.mpr fun hs => s.2 (RingHom.mem_ker.mpr hs)
  have hf : ∀ s : J.primeCompl, IsUnit (f s) := fun s =>
    isUnit_iff_ne_zero.mpr fun hs => (hg s).ne_zero (h s hs)
  let u : L →+* E := IsLocalization.lift hf
  let v : L →+* F := IsLocalization.lift hg
  have hu (a : R) (s : J.primeCompl) : u (IsLocalization.mk' L a s) = f a / f s :=
    isLocalizationEq hf a s
  have hv (a : R) (s : J.primeCompl) : v (IsLocalization.mk' L a s) = g a / g s :=
    isLocalizationEq hg a s
  have hker : RingHom.ker u ≤ RingHom.ker v := by
    intro l hl
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective J.primeCompl l
    dsimp only at hl ⊢
    rw [RingHom.mem_ker, hu, div_eq_zero_iff] at hl
    have ha := h a (hl.resolve_right (hf s).ne_zero)
    rw [RingHom.mem_ker, hv, ha, zero_div]
  refine ⟨rangePoint u v hker, ?_, ?_⟩
  · rintro _ ⟨l, rfl⟩ hn
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective J.primeCompl l
    dsimp only at hn ⊢
    rw [rangePoint_val, hv, div_ne_zero_iff] at hn
    have ha : a ∈ J.primeCompl := fun he => hn.1 (RingHom.mem_ker.mp he)
    refine ⟨IsLocalization.mk' L (s : R) ⟨a, ha⟩, ?_⟩
    rw [hu, hu, inv_div]
  · intro a
    have e : u (algebraMap R L a) = f a := IsLocalization.lift_eq _ _
    rw [← e]
    exact ⟨⟨_, rfl⟩, (rangePoint_val u v hker _).trans (IsLocalization.lift_eq _ _)⟩
end CharZeroPointCond_2
open CharZeroPointCond_2 in
set_option maxHeartbeats 900000 in
/-- 用归纳法证明CharZeroPointCond_2。 -/
theorem injectiveFractionRing : CharZeroPointCond_2 := by
  intro K F ι _ _ _ _ _ z T x q hq hK hqPImpl hT
  have := hq
  have := isFractionRingField z hK
  have hC := injectiveAux_75 hT
  let _ : Algebra K (FractionRing (MvPolynomial ι z.A ⧸ q)) := (toOverFunctionField z q hC).toAlgebra
  have htRank : ∀ r, eval₂ ((algebraMap K (FractionRing (MvPolynomial ι z.A ⧸ q))).comp z.A.subtype)
      (fun i => mvPolyFractionRing_3 z q (X i)) r = mvPolyFractionRing_3 z q r := evalEq_131 z q hC
  obtain ⟨v, hloc, hv⟩ := liftToLocalPoint (R := MvPolynomial ι z.A)
    (E := FractionRing (MvPolynomial ι z.A ⧸ q)) (mvPolyFractionRing_3 z q) (eval₂Hom z.φ x)
    (fun r h => RingHom.mem_ker.mp (hqPImpl ((iffIdealQuotient z q r).mp h)))
  refine ⟨FractionRing (MvPolynomial ι z.A ⧸ q), inferInstance, (toOverFunctionField z q hC).toAlgebra,
    fun i => mvPolyFractionRing_3 z q (X i), v, hloc, fun f hf => ?_, fun i => ?_,
    fun r hr => by rw [htRank, iffIdealQuotient]; exact hr, ?_, ?_⟩
  · have e : algebraMap K _ f = mvPolyFractionRing_3 z q (C ⟨f, hf⟩) :=
      isFractionRingLiftAlgebraMapEq z q hC ⟨f, hf⟩
    rw [e]
    simpa [PtA.val, hf] using hv (C ⟨f, hf⟩)
  · simpa using hv (X i)
  · have towerA : IsScalarTower z.A K (FractionRing (MvPolynomial ι z.A ⧸ q)) :=
      IsScalarTower.of_algebraMap_eq fun a => by
        rw [RingHom.algebraMap_toAlgebra, show algebraMap z.A K a = a from rfl, isFractionRingLiftAlgebraMapEq,
          IsScalarTower.algebraMap_apply z.A (MvPolynomial ι z.A ⧸ q)]
        rfl
    have halg : algebraMap z.A (FractionRing (MvPolynomial ι z.A ⧸ q)) =
        (algebraMap K (FractionRing (MvPolynomial ι z.A ⧸ q))).comp z.A.subtype :=
      IsScalarTower.algebraMap_eq z.A K _
    have : Algebra.IsAlgebraic z.A K :=
      (IsFractionRing.comap_isAlgebraic_iff (A := z.A) (K := K) (C := K)).mpr inferInstance
    refine AlgebraicIndependent.extendScalars (R := z.A) K ?_
    rw [algebraicIndependent_iff]
    intro p hp
    refine hT p ((iffIdealQuotient z q _).mp ?_)
    rw [← hp, ← htRank, show (fun t : T => mvPolyFractionRing_3 z q (X (t : ι))) =
        (fun i => mvPolyFractionRing_3 z q (X i)) ∘ Subtype.val
      from rfl, ← aeval_rename, aeval_def, halg]
  · have hmem : ∀ r, mvPolyFractionRing_3 z q r ∈ IntermediateField.adjoin K
        (Set.range fun i => mvPolyFractionRing_3 z q (X i)) := by
      intro r
      rw [← htRank]
      induction r using MvPolynomial.induction_on with
      | C a => simp
      | add p p' h h' => rw [eval₂_add]; exact add_mem h h'
      | mul_X p i h =>
        rw [eval₂_mul, eval₂_X]
        exact mul_mem h (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    rw [eq_top_iff]
    intro y _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι z.A ⧸ q) y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact div_mem (hmem a) (hmem b)
end Arithmetic.Variants.TupleHeightInequality.RenameSubfieldTheory
end
end
end

/- P.M26178 -/
/- 控制消元所需的次数和系数的增长。 -/
section
section
noncomputable section
namespace Arithmetic.Variants.TupleHeightInequality.RenameSubfieldTheory
open MvPolynomial
namespace IsDomainMvPolyCond_2
variable {ι A : Type} [DecidableEq ι] [CommRing A] (T : Finset ι)
/-- 由Equiv.sumCompl构造equivSumCompl。 -/
def equivSumCompl : ι ≃ {l // l ∉ T} ⊕ T :=
  (Equiv.sumCompl (· ∈ T)).symm.trans (Equiv.sumComm _ _)
/-- 化简后证明equivSumCompl恒等式。 -/
lemma inlEq_40 (j : {l // l ∉ T}) : equivSumCompl T j.1 = Sum.inl j := by
  simp [equivSumCompl, Equiv.sumCompl_symm_apply_of_neg, j.2]
/-- 化简后证明equivSumCompl恒等式。 -/
lemma inrEq_24 (t : T) : equivSumCompl T t.1 = Sum.inr t := by
  simp [equivSumCompl, Equiv.sumCompl_symm_apply_of_pos, t.2]
/-- 由renameEquiv构造split。 -/
def split : MvPolynomial ι A ≃ₐ[A] MvPolynomial {l // l ∉ T} (MvPolynomial T A) :=
  (renameEquiv A (equivSumCompl T)).trans (sumAlgEquiv A _ _)
/-- 用外延性验证rename恒等式。 -/
lemma renameEq_10 (f : MvPolynomial T A) : split T (rename Subtype.val f) = C f := by
  have h : ((split T).toAlgHom.comp (rename Subtype.val) : MvPolynomial T A →ₐ[A] _) =
      IsScalarTower.toAlgHom A (MvPolynomial T A) _ := by
    ext t
    simp [split, inrEq_24, sumAlgEquiv_X_inr]
  simpa using congr($h f)
/-- 改写后证明pderiv恒等式。 -/
lemma pderivEq_10 (j : {l // l ∉ T}) (p : MvPolynomial ι A) :
    pderiv j (split T p) = split T (pderiv (j : ι) p) := by
  simp only [split, AlgEquiv.trans_apply, renameEquiv_apply, pderiv_sumAlgEquiv]
  rw [← inlEq_40, pderiv_rename (equivSumCompl T).injective]
variable [Fintype ι] (ρ : ι → MvPolynomial ι A)
/-- 取equations为split T (ρ i)。 -/
def equations (i : {l // l ∉ T}) : MvPolynomial {l // l ∉ T} (MvPolynomial T A) :=
  split T (ρ i)
/-- 由比值定义mvPolyIdeal_4。 -/
abbrev mvPolyIdeal_4 := MvPolynomial {l // l ∉ T} (MvPolynomial T A) ⧸ Ideal.span
    (Set.range (equations T ρ))
/-- 由naive构造mvPolyIntegralClosure。 -/
def mvPolyIntegralClosure : Algebra.PreSubmersivePresentation (MvPolynomial T A) (mvPolyIdeal_4 T ρ)
    {l // l ∉ T} {l // l ∉ T} :=
  .naive id Function.injective_id
/-- 用外延性验证jacobian恒等式。 -/
lemma jacobianEqIdeal :
    (mvPolyIntegralClosure T ρ).jacobian = Ideal.Quotient.mk _ (split T (mvPolyAux_159 T ρ)) := by
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  have hM : (mvPolyIntegralClosure T ρ).jacobiMatrix =
      (Matrix.map (fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)) (split T)).transpose := by
    ext i j : 1
    change _ = split T (pderiv (i : ι) (ρ j))
    simp [mvPolyIntegralClosure, equations, pderivEq_10]
  have h := RingHom.map_det (split T).toRingHom fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)
  rw [hM, Matrix.det_transpose, mvPolyAux_159]
  exact congrArg (Ideal.Quotient.mk _) h.symm
/-- 由Localization.Away构造localizationAwayAux。 -/
abbrev localizationAwayAux := Localization.Away (mvPolyIntegralClosure T ρ).jacobian
/-- 给出Module.Flat的实例。 -/
instance flat : Module.Flat (MvPolynomial T A) (localizationAwayAux T ρ) := by
  have hunit : IsUnit ((Algebra.PreSubmersivePresentation.localizationAway (localizationAwayAux T ρ)
      (mvPolyIntegralClosure T ρ).jacobian).comp (mvPolyIntegralClosure T ρ)).jacobian := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
    have h := IsLocalization.Away.algebraMap_isUnit (S := localizationAwayAux T ρ) (mvPolyIntegralClosure T ρ).jacobian
    exact h.mul h
  have : Algebra.IsStandardSmooth (MvPolynomial T A) (localizationAwayAux T ρ) :=
    ⟨_, _, inferInstance, inferInstance, ⟨⟨_, hunit⟩⟩⟩
  exact Algebra.Smooth.flat _ _
/-- 局部化后应用平坦映射的下降定理，再将素理想收缩回原环。 -/
private theorem primeUnderLocalization (B : Type) {R : Type} (L : Type)
    [CommRing B] [IsDomain B] [CommRing R] [CommRing L]
    [Algebra B R] [Algebra B L] [Algebra R L] [IsScalarTower B R L]
    [Module.Flat B L] (M : Submonoid R) [IsLocalization M L]
    (P : Ideal R) (hP : P.IsPrime) (hd : Disjoint (M : Set R) (P : Set R)) :
    ∃ Q : Ideal R, Q ≤ P ∧ Q.IsPrime ∧ ∀ b : B, algebraMap B R b ∈ Q → b = 0 := by
  let PB := P.map (algebraMap R L)
  have hPB : PB.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M L P hP hd
  have hPB' : PB.under R = P := IsLocalization.under_map_of_isPrime_disjoint M L hP hd
  have : Algebra.HasGoingDown B L := Algebra.HasGoingDown.of_flat
  obtain ⟨Q, hle, hQ, hQ0⟩ : ∃ Q ≤ PB, Q.IsPrime ∧ Q.under B = ⊥ := by
    by_cases h : PB.under B = ⊥
    · exact ⟨PB, le_rfl, hPB, h⟩
    · obtain ⟨Q, hle, hQ, hOver⟩ := Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt
        (p := (⊥ : Ideal B)) PB (bot_lt_iff_ne_bot.2 h)
      exact ⟨Q, hle, hQ, hOver.over.symm⟩
  refine ⟨Q.under R, ?_, Ideal.comap_isPrime _ _, ?_⟩
  · rw [← hPB']
    exact Ideal.comap_mono hle
  · intro b hb
    have h : b ∈ Q.under B := by
      rw [Ideal.under, Ideal.mem_comap, IsScalarTower.algebraMap_apply B R L]
      exact hb
    rwa [hQ0, Ideal.mem_bot] at h
end IsDomainMvPolyCond_2
open IsDomainMvPolyCond_2 in
set_option maxHeartbeats 900000 in
/-- 分情形证明IsDomainMvPolyCond_2。 -/
theorem idealSpan_8 : IsDomainMvPolyCond_2 := by
  intro ι A _ _ _ _ T ρ P hP hρ hJA
  let J := Ideal.span (Set.range (equations T ρ))
  let P' : Ideal (MvPolynomial {l // l ∉ T} (MvPolynomial T A)) := P.comap (split T).symm
  have hP' : P'.IsPrime := Ideal.comap_isPrime _ _
  have hJP : J ≤ P' := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simpa [P', equations] using hρ i i.2
  have hkerAux : RingHom.ker (Ideal.Quotient.mk J) ≤ P' := by rw [Ideal.mk_ker]; exact hJP
  let P'' := P'.map (Ideal.Quotient.mk J)
  have hP'' : P''.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hkerAux
  have hcomap : P''.comap (Ideal.Quotient.mk J) = P' := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.2 hkerAux]
  have hr : (mvPolyIntegralClosure T ρ).jacobian ∉ P'' := by
    rw [jacobianEqIdeal]
    intro h
    have h' : split T (mvPolyAux_159 T ρ) ∈ P' := by rw [← hcomap]; exact h
    exact hJA (by simpa [P'] using h')
  have hdisj : Disjoint (Submonoid.powers (mvPolyIntegralClosure T ρ).jacobian : Set (mvPolyIdeal_4 T ρ))
      P'' := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ h
    exact hr (hP''.mem_of_pow_mem n h)
  obtain ⟨Q, hle, hQ, hQ0⟩ := primeUnderLocalization (MvPolynomial T A)
    (R := mvPolyIdeal_4 T ρ) (localizationAwayAux T ρ)
    (Submonoid.powers (mvPolyIntegralClosure T ρ).jacobian) P'' hP'' hdisj
  let φ := (Ideal.Quotient.mk J).comp (split T).toRingHom
  refine ⟨Q.comap φ, Ideal.comap_isPrime _ _, fun x hx => ?_, fun i hi => ?_, fun f hf => ?_⟩
  · have h1 : Ideal.Quotient.mk J (split T x) ∈ P'' := hle hx
    have h2 : split T x ∈ P' := by rw [← hcomap]; exact h1
    simpa [P'] using h2
  · have h0 : Ideal.Quotient.mk J (split T (ρ i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩)
    change Ideal.Quotient.mk J (split T (ρ i)) ∈ Q
    rw [h0]
    exact Q.zero_mem
  · apply hQ0 f
    change Ideal.Quotient.mk J (split T (rename Subtype.val f)) ∈ Q at hf
    rw [renameEq_10] at hf
    exact hf
end Arithmetic.Variants.TupleHeightInequality.RenameSubfieldTheory
end
end
end

/- P.M97749 -/
/- 控制消元所需的次数和系数的增长。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond
open Arithmetic.Variants.TupleHeightInequality.RenameSubfieldTheory
/-- 由hdownHlift推出CharZeroPointCond。 -/
theorem hdownHliftIdealSpan : CharZeroPointCond :=
  hdownHlift matrixAeval_3 idealSpan_8 injectiveFractionRing
end Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond
end
end
end

/- P.M10519 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
open Fintype (card)
open Arithmetic.V.SubIffFam.PrimeCharPCond_7
section Section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 以乘积定义inrSuccPos。 -/
def inrSuccPos {ι : Type} {r' r : ℕ} {K : Type} [Field K] (c : K) (a : ℕ) (b : Fin r → ℕ)
    (R₀ : psIdl K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1) :
    psIdl K fun _ : LeadCarrier ι r' r => m + 1 :=
  C c * X ⟨(.inr none, 0), Nat.succ_pos m⟩ ^ a *
    (∏ j, X ⟨(.inr (some j), 0), Nat.succ_pos m⟩ ^ b j) *
    rename (fun v => ⟨(.inl v.1.1, v.1.2), v.2⟩) R₀
/-- 清分母后证明属于smDep。 -/
private lemma depMembership_13 {ι : Type} {K : Type} [Field K] (v : inrE fun _ : ι => m + 1)
    (hvAux : v.1.2 = 0) (a : ℕ) :
    (X v : psIdl K fun _ : ι => m + 1) ^ a ∈ smDep p _ K 1 ((a : ℝ) / (p : ℝ) ^ m) := by
  rw [depIffSupp]
  intro s hs
  rw [X_pow_eq_monomial] at hs
  have hs' := support_monomial_subset hs
  rw [Finset.mem_singleton] at hs'
  subst hs'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  change (Finsupp.weight fun w : inrE (fun _ : ι => m + 1) => (1 : ι → ℝ) w.1.1 * natBd p w)
    (Finsupp.single v a) ≤ _
  erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp only [natBd, hvAux, Pi.one_apply, one_mul, zero_add, pow_one, nsmul_eq_mul]
  exact le_of_eq (by field_simp; ring)
/-- 用归纳法证明属于smDep。 -/
private lemma prodMemSubmodDep_9 {ι κ : Type} {K : Type} [Field K] (v : κ → inrE fun _ : ι => m + 1)
    (hvAux : ∀ j, (v j).1.2 = 0) (b : κ → ℕ) (s : Finset κ) :
    (∏ j ∈ s, (X (v j) : psIdl K fun _ : ι => m + 1) ^ b j) ∈
      smDep p _ K 1 (((∑ j ∈ s, b j : ℕ) : ℝ) / (p : ℝ) ^ m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [depIffSupp]
    intro a ha
    simp only [Finset.prod_empty] at ha
    rw [show (1 : psIdl K fun _ : ι => m + 1) = monomial 0 1 from rfl] at ha
    have := support_monomial_subset ha
    rw [Finset.mem_singleton] at this
    subst this
    simp [idlEqP]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have := mulDep (depMembership_13 (p := p) (K := K) (v j) (hvAux j) (b j)) ih
    have key : ((b j + ∑ i ∈ s, b i : ℕ) : ℝ) / (p : ℝ) ^ m =
        (b j : ℝ) / (p : ℝ) ^ m + ((∑ i ∈ s, b i : ℕ) : ℝ) / (p : ℝ) ^ m := by
      push_cast
      ring
    rw [key]
    exact this
/-- 整理多项式得属于smDep。 -/
private lemma renameMemSubmodDep_3 {ι ζ : Type} {K : Type} [Field K] (g : ι → ζ) (hg : Function.Injective g)
    {γ : ℝ} {R : psIdl K fun _ : ι => m + 1} (hR : R ∈ smDep p _ K 1 γ) :
    (rename (fun v : inrE (fun _ : ι => m + 1) => (⟨(g v.1.1, v.1.2), v.2⟩ :
      inrE fun _ : ζ => m + 1)) R : psIdl K fun _ : ζ => m + 1) ∈ smDep p (fun _ : ζ => m + 1) K 1 γ := by
  classical
  have hR' := depIffSupp.1 hR
  refine depIffSupp.2 ?_
  have hinj : Function.Injective (fun v : inrE (fun _ : ι => m + 1) => (⟨(g v.1.1, v.1.2), v.2⟩ :
      inrE fun _ : ζ => m + 1)) := by
    rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨b, j⟩, hb⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    rw [hg h1]
  intro a ha
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ((support_rename_of_injective hinj).le ha)
  refine le_of_eq_of_le ?_ (hR' a' ha')
  simp only [idlEqP]
  erw [Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  rfl
/-- 整理多项式得属于smDep。 -/
private lemma submodDepCApply {ι : Type} {r' r : ℕ} {K : Type} [Field K] (c : K) (a : ℕ)
    (b : Fin r → ℕ) (R₀ : psIdl K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1)
    {γ : ℝ} (hR : R₀ ∈ smDep p _ K 1 γ) :
    inrSuccPos (m := m) c a b R₀ ∈ smDep p _ K 1 (γ + ((a + ∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m) := by
  have hC : (C c : psIdl K fun _ : LeadCarrier ι r' r => m + 1) ∈ smDep p _ K 1 0 := by
    rw [depIffSupp]
    intro s hs
    rw [C_apply] at hs
    have := support_monomial_subset hs
    rw [Finset.mem_singleton] at this
    subst this
    simp [idlEqP]
  have h1 := mulDep (mulDep (mulDep hC (depMembership_13 (p := p) (K := K)
    (⟨(.inr none, 0), Nat.succ_pos m⟩ : inrE fun _ : LeadCarrier ι r' r => m + 1) rfl a))
    (prodMemSubmodDep_9 (p := p) (K := K) (fun j => (⟨(.inr (some j), 0), Nat.succ_pos m⟩ :
      inrE fun _ : LeadCarrier ι r' r => m + 1)) (fun _ => rfl) b Finset.univ))
    (renameMemSubmodDep_3 (p := p) (K := K) Sum.inl Sum.inl_injective hR)
  have key : γ + ((a + ∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m =
      0 + (a : ℝ) / (p : ℝ) ^ m + ((∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m + γ := by
    push_cast
    ring
  rw [key]
  exact h1
omit [Fact p.Prime] in
/-- 改写后证明ev恒等式。 -/
private lemma algebraMapInr {ι : Type} {r' r : ℕ} {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (c : K) (a : ℕ) (b : Fin r → ℕ)
    (R₀ : psIdl K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1)
    (z : Pt p (LeadCarrier ι r' r) S) :
    ev K _ z (inrSuccPos (m := m) c a b R₀) = algebraMap K S c * (z (.inr none)).coeff 0 ^ a *
      (∏ j, (z (.inr (some j))).coeff 0 ^ b j) * ev K _ (fun v => z (.inl v)) R₀ := by
  unfold inrSuccPos
  rw [map_mul, map_mul, map_mul, map_pow, map_prod]
  congr 1
  · congr 1
    · congr 1
      · exact (ev K _ z).commutes c
      · congr 1
        exact APF.PPM.WCP.depEqCoeff z _
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow]
      congr 1
      exact APF.PPM.WCP.depEqCoeff z _
  · exact aeval_rename _ _ _
/-- 改写后证明属于smDep。 -/
private lemma depBound_11 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ}
    {R : psIdl K dep} (h : R ∈ smDep p dep K ω γ) (hγ : γ ≤ γ') : R ∈ smDep p dep K ω γ' := by
  rw [depIffSupp] at h ⊢
  exact fun a ha => (h a ha).trans hγ
/-- 由hNeA推出artinLSeriesFilter恒等式。 -/
private lemma algebraMapEq_37 {F : Type} [Field F] {artinLSeriesFilter b U E binaryPolySubIff_2 n1 n2A toNNRealSubm X colEqMemValSubring BinaryPolynomial MumfordTateBounds ConstAlgebraMapMemCond submodAux_31 : F}
    (hR : U * (submodAux_31 * artinLSeriesFilter) = X * ConstAlgebraMapMemCond) (hMp : submodAux_31 * MumfordTateBounds = E * n2A) (hMulEqOne_5 : E * binaryPolySubIff_2 = 1)
    (h12 : n1 * n2A = toNNRealSubm) (hP : colEqMemValSubring * BinaryPolynomial = MumfordTateBounds) (hβ : b * toNNRealSubm * U = X * BinaryPolynomial)
    (hNeA : U * E * n2A * BinaryPolynomial ≠ 0) : artinLSeriesFilter = b * (binaryPolySubIff_2 * n1 * colEqMemValSubring * ConstAlgebraMapMemCond) := by
  apply mul_left_cancel₀ hNeA
  linear_combination (-(U * BinaryPolynomial * artinLSeriesFilter)) * hMp + (BinaryPolynomial * MumfordTateBounds) * hR -
    (U * n2A * n1 * colEqMemValSubring * BinaryPolynomial * b * ConstAlgebraMapMemCond) * hMulEqOne_5 - (U * b * ConstAlgebraMapMemCond * colEqMemValSubring * BinaryPolynomial) * h12 -
    (U * b * ConstAlgebraMapMemCond * toNNRealSubm) * hP - (MumfordTateBounds * ConstAlgebraMapMemCond) * hβ
end Section
/-- 整理多项式得和式恒等式。 -/
private lemma sumEq_192 {ι F : Type} [Fintype ι] [Field F] (X E P : F) (f g : ι → F) :
    ∑ i, X * f i * (E * g i / P) = X * E / P * ∑ i, f i * g i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
/-- 用反证法证明ArithCond_52。 -/
theorem hspanCharP : ArithCond_52 := by
  intro hInv hNO hTypeAux_8 hIntegrableGtMul p _ m K Ω σ κ _ _ _ _ _ _ _ r' r D W l' ρ Q x A ν hQ hρ hjacImpl hx hslAux hν
    hspanA θ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨hAevalGtElim, hSection_2, hQV, hLogLePow_11⟩ := hQ
  have hpos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  obtain ⟨w, hw, hP⟩ := shiftNeZero x Q hAevalGtElim
  have hT := elimCoeffNeZero hInv Q x A ν w hx hw hslAux hspanA hP
  set T := degNeEval p m (elimCoeff_2 x ν) (zRange p m w (shift p m x Q)) with hTdef
  obtain ⟨I, hI, hIsMaximalEqIdeal_2⟩ := T.support.exists_max_image
    (fun I => toLex (fun i => domDeg p I (finSumFinEquiv.symm i)))
    (Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hT))
  have hbound : ∀ (U : Finset (Fin r' ⊕ Fin r)) (V : Finset (σ ⊕ Fin r)),
      (∀ l k, k ∈ U → elimCoeff_2 x ν l k ≠ 0 → l ∈ V) →
      ∑ k ∈ U, domDeg p I k ≤ ∑ _l ∈ V, (D + 1) * p ^ m := by
    intro U V hUV
    obtain ⟨b, hb, hle⟩ := supportLeSum _ _ U V hUV I hI
    have hb' : b ∈ (shift p m x Q).support := by
      rw [MvPolynomial.mem_support_iff] at hb ⊢
      unfold zRange at hb
      rw [coeff_weightedHomogeneousComponent] at hb
      split_ifs at hb with h
      · exact hb
      · exact absurd rfl hb
    obtain ⟨c, hc, hcle⟩ := supportBound_5 x Q b hb'
    exact hle.trans (Finset.sum_le_sum fun l _ => (hcle l).trans (hSection_2 c hc l))
  have hper : ∀ k : Fin r, domDeg p I (.inr k) ≤ (D + 1) * p ^ m := by
    intro k
    have := hbound {.inr k} {.inr k} (by
      intro l k' hk' hNeA
      simp only [Finset.mem_singleton] at hk' ⊢
      subst hk'
      by_contra hl
      exact hNeA (by simp [elimCoeff_2, hl]))
    simpa using this
  have coeff52 : ∑ i, domDeg p I i ≤ θ * p ^ m := by
    have := hbound Finset.univ Finset.univ (by simp)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    calc _ ≤ _ := this
      _ = θ * p ^ m := by simp only [θ]; ring
  have htan : ∀ i a, ∑ l, (mvPolyWittVector p K x (pderiv l (ρ i))).coeff 0 *
      ((x l).coeff 0 * (ν (l, a)).coeff 0) = 0 := by
    intro i a
    rw [← hν i a]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [WittVector.mul_coeff_zero]
    ring
  have hAddEq_64 := hNO p m (l' + (r - 1) * (D + 1)) K Ω σ (Fin r) (Fin r') ρ Q x
    (fun l a => (x l).coeff 0 * (ν (l, a)).coeff 0) (fun k => (x (.inr k)).coeff 0) w hQV
    (fun i j _ => by rw [hρ i]) hjacImpl htan hw I hI
  have hlowAux : ∀ j : Fin r, l' * p ^ m ≤ domDeg p I (.inr j) := by
    intro j
    have hsplit := Finset.add_sum_erase Finset.univ (fun k => domDeg p I (.inr k))
      (Finset.mem_univ j)
    have hrestA : ∑ k ∈ Finset.univ.erase j, domDeg p I (.inr k) ≤ (r - 1) * ((D + 1) * p ^ m) := by
      calc _ ≤ ∑ _k ∈ Finset.univ.erase j, (D + 1) * p ^ m := Finset.sum_le_sum fun k _ => hper k
        _ = _ := by simp [Finset.card_erase_of_mem]
    have h1 : (l' + (r - 1) * (D + 1)) * p ^ m = l' * p ^ m + (r - 1) * ((D + 1) * p ^ m) := by
      ring
    omega
  have hByEq_12 : idlEqP p 1 I ≤ θ := by
    rw [PrimeCharPCond_7.depE, div_le_iff₀ hpos]
    exact_mod_cast coeff52
  refine ⟨elimCoeffDen (p := p) (m := m) K σ r' r w Q I, cardShift D w Q hSection_2 I, ?_, ?_⟩
  · rw [elimAux_42]
    exact MvPolynomial.mem_support_iff.1 hI
  intro e ε N e₀ sectionAux he₀
  obtain ⟨R₀, hR₀, hPowEqPowMul_5⟩ := hIntegrableGtMul p m K (σ ⊕ Fin r) (Fin r' ⊕ Fin r) Q D
    (5 * W + D + 3 * ∑ l, (e l).natAbs) θ e ε N I (hLogLePow_11 e ε N sectionAux) hByEq_12
  refine ⟨inrSuccPos (m := m) ((e₀ : K)⁻¹ ^ (∑ i, domDeg p I i)) (θ * p ^ m - ∑ a, domDeg p I (.inl a))
    (fun j => domDeg p I (.inr j) - l' * p ^ m) R₀, ?_, ?_⟩
  · refine depBound_11 (submodDepCApply _ _ _ R₀ hR₀) ?_
    have hab : θ * p ^ m - ∑ a, domDeg p I (.inl a) + ∑ j, (domDeg p I (.inr j) - l' * p ^ m) ≤
        2 * θ * p ^ m := by
      have h1 : ∑ j, (domDeg p I (.inr j) - l' * p ^ m) ≤ ∑ j, domDeg p I (.inr j) :=
        Finset.sum_le_sum fun j _ => Nat.sub_le _ _
      have h2 : ∑ j : Fin r, domDeg p I (.inr j) ≤ ∑ i, domDeg p I i := by
        rw [Fintype.sum_sum_type]
        exact Nat.le_add_left _ _
      have h3 := Nat.sub_le (θ * p ^ m) (∑ a, domDeg p I (.inl a))
      have h4 : 2 * θ * p ^ m = θ * p ^ m + θ * p ^ m := by ring
      omega
    have hdivAux : (((θ * p ^ m - ∑ a, domDeg p I (.inl a) +
        ∑ j, (domDeg p I (.inr j) - l' * p ^ m) : ℕ) : ℝ)) / (p : ℝ) ^ m ≤ 2 * θ := by
      rw [div_le_iff₀ hpos]
      exact_mod_cast (hab.trans_eq (by ring))
    push_cast at hdivAux ⊢
    linarith
  intro Ω' _ _ _ _ u' t u β y π x' hu hπ ht hxu hy gam_3 hβ
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap K Ω').injective p
  have hx' : ∀ l, (x' l).coeff 0 ≠ 0 := fun l => by
    simp only [x', Pt.map, WittVector.map_coeff]
    exact (map_ne_zero _).2 (hx l)
  have hsh : shift p m x' Q = (shift p m x Q).map (algebraMap Ω Ω') := by
    have h := shiftEqAlgebraMap (m := m) (IsScalarTower.toAlgHom K Ω Ω') x Q
    rw [IsScalarTower.coe_toAlgHom] at h
    exact h.symm
  have hw' : HermiteH p m w (shift p m x' Q) := hsh ▸ subE7 _ hw
  have hwI := finsuppEqW (p := p) (m := m) (elimCoeff_2 x ν) w _ I hI
  have hR := hPowEqPowMul_5 Ω' x' u' t u y w hx' hu ht hxu hy hw' hwI
  have hE : ((e₀ : Ω')) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff Ω' p]
    exact he₀
  obtain ⟨hA1, hA2⟩ := gam_3
  choose indepCond hAddEqEq using hA1
  choose bjImpl sectionAux_2 cjA sectionAux_4 hValDistinct_6 sectionAux_3 using hA2
  set E : Ω' := (e₀ : Ω') with hBall2
  set π₀ : Option (Fin r) → Ω' := fun o => (π o).coeff 0 with hπ₀
  let M : Fin r' ⊕ Fin r → Fin r' ⊕ Fin r → Ω' := fun b a =>
    Sum.elim (fun b' => Sum.elim (fun a' => if b' = a' then E * π₀ none else 0)
        (fun j => E * sectionAux_2 j b' / π₀ (some j)) a)
      (fun i => Sum.elim (fun _ => 0) (fun j => E * cjA j i / π₀ (some j)) a) b
  let matA20 : κ → Fin r' ⊕ Fin r → Ω' := fun k a =>
    Sum.elim (fun a' => E * indepCond a' k) (fun j => E * bjImpl j k / π₀ (some j)) a
  have hcol : (fun l a => (x' l).coeff 0 * ((y (some l, a)).coeff 0 +
      e l * (y (none, a)).coeff 0 / u.coeff 0)) = fun l a =>
      (∑ b, algebraMap Ω Ω' (elimCoeff_2 x ν l b) * M b a) +
        ∑ k, algebraMap Ω Ω' ((x l).coeff 0 * A l k) * matA20 k a := by
    funext l a
    have hCoeffEqAlgebraMap_2 : (x' l).coeff 0 = algebraMap Ω Ω' ((x l).coeff 0) := by
      simp [x', Pt.map, WittVector.map_coeff]
    rcases a with a | j
    · have h := hAddEqEq a l
      simp only at h
      have hY : (y (some l, .inl a)).coeff 0 + ↑(e l) * (y (none, .inl a)).coeff 0 / u.coeff 0 =
          E * (π₀ none * algebraMap Ω Ω' ((ν (l, a)).coeff 0) +
            ∑ k, algebraMap Ω Ω' (A l k) * indepCond a k) := by
        rw [← h]
        field_simp
      rw [hCoeffEqAlgebraMap_2, hY]
      simp only [Fintype.sum_sum_type, elimCoeff_2, M, matA20, Sum.elim_inl, Sum.elim_inr, mul_zero,
        Finset.sum_const_zero, add_zero, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        map_mul]
      simp only [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ => by ring
    · have h := sectionAux_3 j l
      simp only at h
      have hSection : π₀ (some j) ≠ 0 := hπ (some j)
      have hY : (y (some l, .inr j)).coeff 0 + ↑(e l) * (y (none, .inr j)).coeff 0 / u.coeff 0 =
          E * (∑ k, algebraMap Ω Ω' (A l k) * bjImpl j k +
            ∑ a, algebraMap Ω Ω' ((ν (l, a)).coeff 0) * sectionAux_2 j a +
            Sum.elim (fun _ => 0) (cjA j) l) / π₀ (some j) := by
        rw [← h]
        field_simp
      rw [hCoeffEqAlgebraMap_2, hY]
      rcases l with s | i0
      · simp [Fintype.sum_sum_type, elimCoeff_2, M, matA20]
        simp only [sumEq_192]
        ring
      · simp [Fintype.sum_sum_type, elimCoeff_2, M, matA20]
        simp only [apply_ite (algebraMap Ω Ω'), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, sumEq_192]
        ring
  have hlinAux : degNeEval p m (fun l a => (x' l).coeff 0 * ((y (some l, a)).coeff 0 +
      e l * (y (none, a)).coeff 0 / u.coeff 0)) (zRange p m w (shift p m x' Q)) =
      degNeEval p m M (T.map (algebraMap Ω Ω')) := by
    rw [hcol, hsh, ← coeffMapCoeffWeightedHomogEq,
      hInv p m K Ω (σ ⊕ Fin r) κ (Fin r' ⊕ Fin r) Q x (fun l k => (x l).coeff 0 * A l k) w hw hslAux
        Ω' _ matA20, hTdef, mvPolyEq_28, sumEq_25]
  have hM : ∀ i j, finSumFinEquiv j < finSumFinEquiv i → M i j = 0 := by
    rintro (i | i) (j | j) h <;>
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def,
        Fin.val_castAdd, Fin.val_natAdd] at h
    · have hij : i ≠ j := fun hij => by subst hij; exact lt_irrefl _ h
      simp [M, hij]
    · exact absurd h (by have := i.isLt; omega)
    · simp [M]
    · simp [M, hValDistinct_6 j i (by rw [Fin.lt_def]; omega)]
  have htriAux := coeffEq_30 hTypeAux_8 (T.map (algebraMap Ω Ω')) I M
    (fun I' h => hIsMaximalEqIdeal_2 I' (MvPolynomial.support_map_subset _ _ h)) hM
  rw [hlinAux, htriAux, MvPolynomial.coeff_map] at hR
  have filter54 := congrArg (fun z : WittVector p Ω' => z.coeff 0 ^ p ^ m) hβ
  simp only [← WittVector.constantCoeff_apply, map_mul, map_pow, map_prod] at filter54
  rw [elimAux_42, algebraMapInr]
  simp only [WittVector.constantCoeff_apply, mul_pow, ← pow_mul] at filter54
  have hValueNeZero : ∀ o, π₀ o ≠ 0 := hπ
  have zMod_271 : ∑ a, domDeg p I (.inl a) ≤ θ * p ^ m := by
    refine le_trans ?_ coeff52
    rw [Fintype.sum_sum_type]
    exact Nat.le_add_right _ _
  have hMp : (∏ i, M i i ^ domDeg p I i) * ∏ j, π₀ (some j) ^ domDeg p I (.inr j) =
      E ^ (∑ i, domDeg p I i) * π₀ none ^ (∑ a, domDeg p I (.inl a)) := by
    rw [Fintype.prod_sum_type, Fintype.sum_sum_type, mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : ∀ a : Fin r', M (.inl a) (.inl a) = E * π₀ none := fun a => by simp [M]
    have h2 : ∀ j : Fin r, M (.inr j) (.inr j) ^ domDeg p I (.inr j) * π₀ (some j) ^ domDeg p I (.inr j) =
        E ^ domDeg p I (.inr j) := fun j => by
      rw [← mul_pow]
      congr 1
      simp only [M, Sum.elim_inr, sectionAux_4, mul_one]
      field_simp [hValueNeZero (some j)]
    simp only [h1, h2, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  refine algebraMapEq_37 hR hMp (E := E ^ (∑ i, domDeg p I i)) ?_ (n1 := π₀ none ^ (θ * p ^ m -
    ∑ a, domDeg p I (.inl a))) (h12 := by rw [← pow_add, Nat.sub_add_cancel zMod_271]) ?_ filter54 ?_
  · rw [map_pow, map_inv₀, map_intCast, ← mul_pow, mul_inv_cancel₀ hE, one_pow]
  · rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    change (π (some j)).coeff 0 ^ (domDeg p I (.inr j) - l' * p ^ m) *
      (π (some j)).coeff 0 ^ (l' * p ^ m) =
      (π (some j)).coeff 0 ^ domDeg p I (.inr j)
    rw [← pow_add, Nat.sub_add_cancel (hlowAux j)]
  · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hE))
      (pow_ne_zero _ (hValueNeZero none))) (pow_ne_zero _ ?_)
    exact Finset.prod_ne_zero_iff.2 fun j _ => hValueNeZero (some j)
end Arithmetic.V.SubIffFam
end
end
end

/- P.M10684 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
open Arithmetic.V.SubIffFam.AevalEqBindAlgHomCTheory
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
omit [Fact p.Prime] in
/-- 由定义得属于idealAux_11。 -/
private theorem iffIff_4 {κ S : Type} [CommRing S] {t : ℕ} {P : psIdl S fun _ : κ => m + 1} :
    P ∈ idealAux_11 p m κ S t ↔ HermiteH p m t P :=
  Iff.rfl
omit [Fact p.Prime] in
/-- 用归纳法证明polynomialAux_21恒等式。 -/
private theorem renameAux_3 {μ ν Ω : Type} [Field Ω] (q : psIdl Ω fun _ : μ => m + 1) :
    polynomialAux_21 p m μ ν Ω (rename (elimInr_23 (m := m) (ν := ν)) q) =
      Polynomial.C (rename (elimInr_23 (m := m) (ν := ν)) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [polynomialAux_21]
  | add q r hq hr => simp only [map_add, hq, hr]
  | mul_X q v hq =>
    rw [map_mul, map_mul, hq, rename_X, map_mul]
    congr 1
    rw [polynomialAux_21, aeval_X]
    simp [elimInr_23]
/-- 用外延性验证和式恒等式。 -/
private theorem wittVectorEq_66 {μ ν Ω : Type} [Field Ω] (k : ν) :
    WittVector.map (polynomialAux_21 p m μ ν Ω).toRingHom
        (APF.PPM.WCP.aevalId p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) =
      WittVector.teichmuller p Polynomial.X *
        WittVector.map Polynomial.C
          (APF.PPM.WCP.aevalId p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) := by
  ext n
  rw [WVD.wittEqCoeff, WittVector.map_coeff, WittVector.map_coeff]
  simp only [APF.PPM.WCP.aevalId, WittVector.coeff_mk]
  split_ifs with h
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, polynomialAux_21]
    erw [aeval_X]
    rfl
  · simp
/-- 用外延性验证WittVector.map恒等式。 -/
private theorem wittVector_74 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) :
    (WittVector.map (p := p) g).comp (WittVector.map f) = WittVector.map (g.comp f) := by
  ext w n
  simp [WittVector.map_coeff]
/-- 改写后证明WittVector.map恒等式。 -/
private theorem mapWittVectorOverBase {K ι A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] (φ : A →+* B) (hφ : φ.comp (algebraMap K A) = algebraMap K B) (z : Pt p ι A)
    (f : MvPolynomial ι (WittVector p K)) :
    WittVector.map φ (mvPolyWittVector p K z f) = mvPolyWittVector p K (fun l => WittVector.map φ (z l)) f := by
  simp only [mvPolyWittVector, coe_eval₂Hom]
  rw [eval₂_comp_left, wittVector_74, hφ]
  rfl
omit [Fact p.Prime] in
/-- 整理多项式得polynomialAux_21恒等式。 -/
private theorem monomialEqPoly {μ ν Ω : Type} [Field Ω] (b : ProjH fun _ : μ ⊕ ν => m + 1)
    (c : Ω) :
    polynomialAux_21 p m μ ν Ω (monomial b c) = Polynomial.monomial (sumElimAux p m b) (monomial b c) := by
  classical
  rw [polynomialAux_21, aeval_monomial, monomial_eq, sumElimAux, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod]
  simp only [map_pow, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring
omit [Fact p.Prime] in
/-- 用归纳法证明系数恒等式。 -/
private theorem coeffEq_104 {μ ν Ω : Type} [Field Ω] (P : psIdl Ω fun _ : μ ⊕ ν => m + 1)
    (k : ℕ)
    (a : ProjH fun _ : μ ⊕ ν => m + 1) :
    ((polynomialAux_21 p m μ ν Ω P).coeff k).coeff a = if sumElimAux p m a = k then P.coeff a else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [monomialEqPoly, Polynomial.coeff_monomial, coeff_monomial]
    by_cases hab : b = a
    · subst hab
      by_cases hk : sumElimAux p m b = k <;> simp [hk]
    · by_cases hk : sumElimAux p m b = k <;> simp [hk, hab, Ne.symm hab]
  | add P P' hP hP' =>
    simp only [map_add, Polynomial.coeff_add] at hP hP' ⊢
    split_ifs with hk <;> simp_all
/-- 逐点验证属于idealAux_9。 -/
private theorem wittVectorGt_6 {K μ ν ι Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype ν]
    (f : MvPolynomial ι (WittVector p K)) (x₀ : Pt p ι (psIdl Ω fun _ : μ => m + 1)) (c' : ι → ν → Ω)
    (t j : ℕ) (hj : j ≤ m) (hx₀ : ∀ r ≤ m, HermiteH p m t ((mvPolyWittVector p K x₀ f).coeff r)) :
    (mvPolyWittVector p K (fun l => WittVector.map (rename (elimInr_23 (m := m) (ν := ν))).toRingHom (x₀ l) +
      ∑ k : ν, WittVector.teichmuller p (C (c' l k)) *
        aevalId p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) f).coeff j ∈
      idealAux_9 p m μ ν Ω t (p ^ j) := by
  classical
  set R := psIdl Ω fun _ : μ ⊕ ν => m + 1
  set suppAlg : (psIdl Ω fun _ : μ => m + 1) →ₐ[Ω] R := rename (elimInr_23 (m := m) (ν := ν))
  set x₁ : Pt p ι R := fun l => WittVector.map suppAlg.toRingHom (x₀ l) with hx₁
  set y : Pt p ι R := fun l => ∑ k : ν, WittVector.teichmuller p (C (c' l k)) *
    aevalId p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k) with hy
  have hToRingHomEq : (polynomialAux_21 p m μ ν Ω).toRingHom.comp (algebraMap K R) =
      algebraMap K (Polynomial R) := by
    refine RingHom.ext fun a => ?_
    change polynomialAux_21 p m μ ν Ω (algebraMap K R a) = _
    rw [IsScalarTower.algebraMap_apply K Ω R, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  have hCK : (Polynomial.C : R →+* Polynomial R).comp (algebraMap K R) =
      algebraMap K (Polynomial R) := by
    ext a
    simp [Polynomial.algebraMap_apply]
  have hRK : suppAlg.toRingHom.comp (algebraMap K (psIdl Ω fun _ : μ => m + 1)) = algebraMap K R := by
    ext a
    simp [suppAlg, IsScalarTower.algebraMap_apply K Ω R]
  have hptAux : (fun l => WittVector.map (polynomialAux_21 p m μ ν Ω).toRingHom (x₁ l + y l)) =
      (fun l => WittVector.map Polynomial.C (x₁ l)) +
        fun l => WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (y l) := by
    funext l
    rw [map_add, Pi.add_apply]
    congr 1
    · refine WittVector.ext fun n => ?_
      simp only [x₁, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact renameAux_3 _
    · simp only [y, map_sum, map_mul, WittVector.map_teichmuller, wittVectorEq_66,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : (polynomialAux_21 p m μ ν Ω).toRingHom (C (c' l k)) = Polynomial.C (C (c' l k)) := by
        simp [polynomialAux_21, Polynomial.algebraMap_apply]
      rw [hc, mul_left_comm]
  set A : WittVector p (Polynomial R) :=
    eval₂ (WittVector.map (algebraMap K (Polynomial R)))
      (fun l => WittVector.map Polynomial.C (x₁ l)) f
  set B : WittVector p (Polynomial R) :=
    WittVector.map (polynomialAux_21 p m μ ν Ω).toRingHom (mvPolyWittVector p K (x₁ + y) f)
  have hB : B = eval₂ (WittVector.map (algebraMap K (Polynomial R)))
      ((fun l => WittVector.map Polynomial.C (x₁ l)) +
        fun l => WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (y l)) f := by
    simp only [B]
    rw [mapWittVectorOverBase _ hToRingHomEq, ← hptAux]
    rfl
  have hdiff : B - A ∈ Ideal.span {WittVector.teichmuller p (Polynomial.X : Polynomial R)} := by
    rw [hB]
    exact evalMemI _ _ _ _
      (fun l => Ideal.mem_span_singleton'.2 ⟨_, mul_comm _ _⟩) f
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 hdiff
  have hA : A = WittVector.map Polynomial.C
      (WittVector.map suppAlg.toRingHom (mvPolyWittVector p K x₀ f)) := by
    rw [mapWittVectorOverBase _ hRK, mapWittVectorOverBase _ hCK]
    rfl
  set I := Ideal.map (Polynomial.C : R →+* Polynomial R) (idealAux_11 p m (μ ⊕ ν) Ω t)
  have hALeAdd : ∀ r ≤ j, (WittVector.map (Ideal.Quotient.mk I) A).coeff r = (0 : Polynomial R ⧸ I) := by
    intro r hr
    rw [hA, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ (iffIff_4.2 (renameElimInr_2 (hx₀ r (hr.trans hj))))
  have hQExpansionEq : Ideal.Quotient.mk I (B.coeff j) =
      Ideal.Quotient.mk I (Polynomial.X ^ p ^ j * g.coeff j) := by
    have hBA : B = A + WittVector.teichmuller p Polynomial.X * g := by
      rw [mul_comm, hg]; ring
    rw [← WittVector.map_coeff (R := Polynomial R) (S := Polynomial R ⧸ I) (Ideal.Quotient.mk I) B j, hBA, map_add, coeffEq_28 _ _ _ hALeAdd,
      WittVector.map_coeff, WVD.wittEqCoeff]
  have hmem : B.coeff j - Polynomial.X ^ p ^ j * g.coeff j ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hQExpansionEq, sub_self]
  have castAux_95 : B.coeff j = polynomialAux_21 p m μ ν Ω ((mvPolyWittVector p K (x₁ + y) f).coeff j) := by
    simp only [B, WittVector.map_coeff]
    rfl
  rw [idealIffSupport]
  intro a ha
  rcases le_or_gt (p ^ j) (sumElimAux p m a) with hle | hlt
  · exact Or.inl hle
  right
  have hc := coeffEq_104 (p := p) ((mvPolyWittVector p K (x₁ + y) f).coeff j) (sumElimAux p m a) a
  simp only [ite_true] at hc
  have hk : (polynomialAux_21 p m μ ν Ω ((mvPolyWittVector p K (x₁ + y) f).coeff j)).coeff (sumElimAux p m a) =
      (B.coeff j - Polynomial.X ^ p ^ j * g.coeff j).coeff (sumElimAux p m a) := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', castAux_95]
    simp [not_le.2 hlt]
  have hab : HermiteH p m t ((B.coeff j - Polynomial.X ^ p ^ j * g.coeff j).coeff (sumElimAux p m a)) :=
    iffIff_4.1 (Ideal.mem_map_C_iff.1 hmem _)
  refine hab a ?_
  rw [mem_support_iff, ← hk, hc]
  exact mem_support_iff.1 ha
/-- 改写后证明系数恒等式。 -/
private theorem aevalEqCoeff_3 {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : Pt p ι Ω) (P : MvPolynomial ι (WittVector p K)) :
    aeval (fun l => (x l).coeff 0)
        ((P.map (WittVector.map (algebraMap K Ω))).map WittVector.constantCoeff) =
      (mvPolyWittVector p K x P).coeff 0 := by
  rw [aeval_def, eval₂_map, eval₂_map, ← WittVector.constantCoeff_apply, mvPolyWittVector, coe_eval₂Hom,
    eval₂_comp_left, Algebra.algebraMap_self, RingHom.id_comp]
  rfl
/-- 逐点验证AevalPderivCond。 -/
private theorem univGt_4 {K Ω σ ν : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype σ]
    [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) Ω) (h0 : ∀ i, (mvPolyWittVector p K x (ρ i)).coeff 0 = 0)
    (hJA : (mvPolyWittVector p K x (matrixDependent ρ)).coeff 0 ≠ 0) :
    AevalPderivCond (Finset.univ.map Function.Embedding.inl)
      (fun i => (mvPolyWittVector_10 (Ω := Ω) ρ i).map WittVector.constantCoeff) fun l => (x l).coeff 0 := by
  refine ⟨fun i hi => ?_, fun v hvAux hsum => ?_⟩
  · cases i with
    | inl s => exact absurd (by simp) hi
    | inr i => simpa [mvPolyWittVector_10, aevalEqCoeff_3] using h0 i
  · let φ : MvPolynomial (σ ⊕ ν) (WittVector p K) →+* Ω :=
      WittVector.constantCoeff.comp (mvPolyWittVector p K x)
    let N : Matrix ν ν Ω := Matrix.of fun i j => φ (pderiv (.inr j) (ρ i))
    have hdetAux : N.det ≠ 0 := by
      have h1 : φ (matrixDependent ρ) = N.det := by
        rw [matrixDependent, RingHom.map_det]
        rfl
      rw [← h1]
      simpa [φ, WittVector.constantCoeff_apply] using hJA
    have hN : N.mulVec (fun j => v (.inr j)) = 0 := by
      funext i
      have h := hsum (.inr i) (by simp)
      simp only [mvPolyWittVector_10, Sum.elim_inr, pderiv_map, Fintype.sum_sum_type,
        aevalEqCoeff_3] at h
      have hl : ∀ s, v (.inl s) = 0 := fun s => hvAux _ (by simp)
      simp only [hl, zero_mul, Finset.sum_const_zero, zero_add] at h
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, N, φ, RingHom.coe_comp,
        Function.comp_apply, WittVector.constantCoeff_apply, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hz := Matrix.eq_zero_of_mulVec_eq_zero hdetAux hN
    funext l
    cases l with
    | inl s => exact hvAux _ (by simp)
    | inr j => exact congrFun hz j
/-- 由整数约束推出depAux_2至少为一。 -/
private theorem oneLeDep {μ ν : Type} (v : inrE fun _ : μ ⊕ ν => m + 1) :
    1 ≤ depAux_2 p m v.1.2 := by
  have h2 : v.1.2 < m + 1 := v.2
  have hp := (Fact.out : p.Prime).pos
  unfold depAux_2
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_pos hp _).ne' (by omega))
/-- 逐步推得和式至少为一。 -/
private theorem oneLeFinsupp_3 {μ ν : Type} {b : ProjH fun _ : μ ⊕ ν => m + 1}
    (hb : b ≠ 0) :
    1 ≤ Finsupp.weight (fun v : inrE fun _ : μ ⊕ ν => m + 1 => depAux_2 p m v.1.2) b := by
  obtain ⟨v, hvAux⟩ := Finsupp.ne_iff.mp hb
  have hv0Aux : b v ≠ 0 := by simpa using hvAux
  have hv' : v ∈ b.support := Finsupp.mem_support_iff.mpr hv0Aux
  rw [Finsupp.weight_apply, Finsupp.sum]
  calc 1 ≤ b v • depAux_2 p m v.1.2 := by
        simp only [smul_eq_mul]
        exact Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero hv0Aux (Nat.pos_iff_ne_zero.mp (oneLeDep v)))
    _ ≤ ∑ x ∈ b.support, b x • depAux_2 p m x.1.2 :=
        Finset.single_le_sum (f := fun x => b x • depAux_2 p m x.1.2)
          (fun _ _ => Nat.zero_le _) hv'
/-- 用反证法证明sumElimAux的上界。 -/
private theorem dBound_4 {μ ν Ω : Type} [Field Ω] {w d E : ℕ}
    (F u : psIdl Ω fun _ : μ ⊕ ν => m + 1) (hF : HermiteH p m w F) (hu : constantCoeff u ≠ 0)
    (h : u ^ E * F ∈ idealAux_9 p m μ ν Ω (w + 1) d) :
    ∀ a ∈ (zRange p m w F).support, d ≤ sumElimAux p m a := by
  classical
  intro a ha
  set wt : ProjH (fun _ : μ ⊕ ν => m + 1) →+ ℕ :=
    Finsupp.weight (fun v : inrE fun _ : μ ⊕ ν => m + 1 => depAux_2 p m v.1.2) with hwt
  have hmem : ∀ b ∈ (u ^ E * F).support, d ≤ sumElimAux p m b ∨ w + 1 ≤ finsuppWeight_4 p m b := h
  have hpa := mem_support_iff.mp ha
  rw [zRange, coeff_weightedHomogeneousComponent] at hpa
  have hwa :
      (Finsupp.weight fun v : inrE fun _ : μ ⊕ ν => m + 1 => depAux_2 p m v.1.2) a = w := by
    by_contra hc
    exact hpa (ite_eq_right hc)
  rw [ite_eq_left hwa] at hpa
  have hcoeff : (u ^ E * F).coeff a = constantCoeff u ^ E * F.coeff a := by
    rw [coeff_mul, Finset.sum_eq_single (0, a)]
    · change (u ^ E).coeff 0 * F.coeff a = _
      rw [← map_pow]
      rfl
    · rintro ⟨b, c⟩ hbc hNeA
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hbc
      simp only at hbc
      by_cases hc : F.coeff c = 0
      · simp [hc]
      · exfalso
        have hb : b ≠ 0 := by
          rintro rfl
          rw [zero_add] at hbc
          exact hNeA (by rw [hbc])
        have h1 : 1 ≤ wt b := oneLeFinsupp_3 (p := p) hb
        have h2 : w ≤ wt c := hF c (mem_support_iff.mpr hc)
        have h3 : wt a = wt b + wt c := by rw [← hbc, map_add]
        have h4 : wt a = w := hwa
        omega
    · intro h0
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add a)) h0
  have hNeA : (u ^ E * F).coeff a ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (pow_ne_zero _ hu) hpa
  rcases hmem a (mem_support_iff.mpr hNeA) with h1 | h1
  · exact h1
  · exfalso
    have h4 : finsuppWeight_4 p m a = w := hwa
    omega
/-- 改写后证明求值恒等式。 -/
private theorem evalEq_129 {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω] (x : Pt p ι Ω)
    (P : MvPolynomial ι (WittVector p K)) :
    eval x (P.map (WittVector.map (algebraMap K Ω))) = mvPolyWittVector p K x P := by
  rw [MvPolynomial.eval_map]
  rfl
/-- 改写后证明eval₂恒等式。 -/
private theorem evalEq_148 {K Ω ι κ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (y : Pt p ι (psIdl Ω fun _ : κ => m + 1)) (P : MvPolynomial ι (WittVector p K)) :
    eval₂ (WittVector.map C) y (P.map (WittVector.map (algebraMap K Ω))) = mvPolyWittVector p K y P := by
  rw [MvPolynomial.eval₂_map, wittVector_74]
  change _ = eval₂ (WittVector.map (algebraMap K _)) y P
  rw [IsScalarTower.algebraMap_eq K Ω (psIdl Ω fun _ : κ => m + 1), MvPolynomial.algebraMap_eq]
/-- 逐点验证ArithCond_59。 -/
theorem hlengthCharP : ArithCond_59 := by
  intro hlength hENNRealBound hWittVecGt p _ m θ K Ω σ ν μ _ _ _ _ _ _ _ _ _ _ ρ Q x v c w hV hEqAux reflAux_10 hSubmodCompletionWitt hAb I hI
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have h0 : ∀ i, (mvPolyWittVector p K x (ρ i)).coeff 0 = 0 := fun i =>
    (hEqAux i 0 (Nat.succ_pos m)).trans (WittVector.zero_coeff _ _ _)
  obtain ⟨x₀, hUnivEmbedding, finsuppSingle_53⟩ := hWittVecGt p m (w + 1) Ω (σ ⊕ ν) μ (Finset.univ.map Function.Embedding.inl)
    (mvPolyWittVector_10 (Ω := Ω) ρ) x v (by
      rintro (s | i) hi
      · exact absurd (by simp) hi
      · simp only [mvPolyWittVector_10, Sum.elim_inr, evalEq_129]
        exact hEqAux i)
    (univGt_4 ρ x h0 reflAux_10) (by
      rintro (s | i) hi k
      · exact absurd (by simp) hi
      · simp only [mvPolyWittVector_10, Sum.elim_inr, MvPolynomial.pderiv_map, evalEq_129]
        exact hSubmodCompletionWitt i k)
  have hIsUnitEq_2 : ∀ i, ∀ r ≤ m, HermiteH p m (w + 1) ((mvPolyWittVector p K x₀ (ρ i)).coeff r) := by
    intro i r hr
    have := finsuppSingle_53 (.inr i) (by simp) r hr
    simp only [mvPolyWittVector_10, Sum.elim_inr, evalEq_148] at this
    exact this
  let J₁ : σ ⊕ ν → μ ⊕ ν → Ω := fun l => Sum.elim 0 fun k => if l = .inr k then c k else 0
  have hHlengthEq := (hlength p m Ω (σ ⊕ ν) (μ ⊕ ν) 0 J₁).1
  have hlinAux := ofFiniteElim hlength x (fun l => Sum.elim (v l) (0 : ν → Ω)) J₁ _ _
    (wittVectorGt_2 (ν := ν) x v x₀ hUnivEmbedding) hHlengthEq
  let x'' : Pt p (σ ⊕ ν) (psIdl Ω fun _ : μ ⊕ ν => m + 1) := fun l =>
    WittVector.map (rename (elimInr_23 (m := m) (ν := ν))).toRingHom (x₀ l) +
      ∑ k : ν, WittVector.teichmuller p (C (if l = .inr k then c k else 0)) *
        aevalId p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)
  have hx'' : ((fun l => WittVector.map (rename (elimInr_23 (m := m) (ν := ν))).toRingHom (x₀ l)) +
      fun l => WittVector.map C ((0 : Pt p (σ ⊕ ν) Ω) l) +
        ∑ k, WittVector.teichmuller p (C (J₁ l k)) *
        aevalId p (fun _ : μ ⊕ ν => m + 1) Ω k) = x'' := by
    funext l
    simp [x'', J₁, Fintype.sum_sum_type]
  have hJA : ((fun l => Sum.elim (v l) (0 : ν → Ω)) + J₁) =
      fun l => Sum.elim (v l) fun k => if l = .inr k then c k else 0 := by
    funext l k
    rcases k with a | k <;> simp [J₁]
  rw [hx'', hJA] at hlinAux
  obtain ⟨hXAux_24, nonnegativeLeMax⟩ := hENNRealBound p m K Ω (σ ⊕ ν) (μ ⊕ ν) Q x _ x'' w hAb hlinAux
  rw [← nonnegativeLeMax] at hI
  obtain ⟨E, hE⟩ := hV
  have hEImpl := Ideal.mem_map_of_mem (ev K (fun _ : σ ⊕ ν => m + 1) x'') hE
  rw [Ideal.map_span] at hEImpl
  have hsub : Ideal.span (⇑(ev K (fun _ : σ ⊕ ν => m + 1) x'') ''
      (⇑(ev K (fun _ : ν => m + 1)
          fun i => mvPolyWittVector p K (aevalId p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
        {P | P ∈ smDep3 p (fun _ : ν => m + 1) K 1 θ})) ≤ idealAux_9 p m μ ν Ω (w + 1) (θ * p ^ m) := by
    rw [Ideal.span_le]
    rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    have hcomp : ev K (fun _ : σ ⊕ ν => m + 1) x''
        (ev K (fun _ : ν => m + 1)
          (fun i => mvPolyWittVector p K (aevalId p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) P) =
        aeval (fun u : inrE fun _ : ν => m + 1 => (mvPolyWittVector p K x'' (ρ u.1.1)).coeff u.1.2) P := by
      have htRank : ev K (fun _ : ν => m + 1)
          (fun i => mvPolyWittVector p K (aevalId p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) P = aeval (fun u :
            inrE fun _ : ν => m + 1 =>
              (mvPolyWittVector p K (aevalId p (fun _ : σ ⊕ ν => m + 1) K) (ρ u.1.1)).coeff u.1.2) P := rfl
      rw [htRank, MvPolynomial.comp_aeval_apply]
      refine congrArg (fun g => aeval g P) (funext fun u => ?_)
      exact aevalEqEqCoeff x'' (ρ u.1.1) (Nat.lt_succ_iff.mp u.2)
    rw [hcomp]
    exact aevalMemIdeal _ (fun u => wittVectorGt_6 (ρ u.1.1) x₀ _ (w + 1) u.1.2
      (Nat.lt_succ_iff.mp u.2) (hIsUnitEq_2 u.1.1)) hP
  have hmem := hsub hEImpl
  rw [map_mul, map_pow, aevalEqEqCoeff x'' (matrixDependent ρ) (Nat.zero_le m)] at hmem
  have hu : constantCoeff ((mvPolyWittVector p K x'' (matrixDependent ρ)).coeff 0) ≠ 0 := by
    rw [constantCoeffEqCoeff_2 x _ x'' hlinAux]
    exact reflAux_10
  have := dBound_4 _ _ hXAux_24 hu hmem I hI
  rwa [sumElimEqInr] at this
end Arithmetic.V.SubIffFam
end
end
end

/- P.M32813 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.ArithSubmodMatrixCond_3
open Arithmetic.submoduleMatrix.RationalPointAux (mvPolyWittVector)
open Arithmetic.V.SubIffFam.AdjugateFilterNeTheory
section MvPowerSeriesCond
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {s : ℕ}
/-- 改写后证明Matrix.of恒等式。 -/
private theorem matrixGtPderiv (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) :
    (Matrix.of fun i j => pderiv j (f i)).det.map (WittVector.constantCoeff (p := p) (R := K)) =
      (valuationLtOne_15 p f).det := by
  rw [RingHom.map_det]
  rfl
/-- 由Fact.out推出analyticAtMatrix为正。 -/
private theorem valuePos_77 {m : ℕ} (v : Fin s × Fin m) : 0 < analyticAtMatrix p v := by
  unfold analyticAtMatrix
  have := (Fact.out : p.Prime).pos
  positivity
/-- 由Finset.sup_mono推出赋值的上界。 -/
private theorem totalDegreeLeG {g : ℕ} (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (i l : Fin s) : (valuationLtOne_15 p f i l).totalDegree ≤ g :=
  (Finset.sup_mono (support_map_subset _ _)).trans ((pderivEqZero l (f i)).trans (hf i))
open Classical in
/-- 按条件分段定义pre。 -/
private def pre {R F : Type} [CommRing R] [CommRing F] [Algebra R F] (r : F) : R :=
  if h : ∃ a : R, algebraMap R F a = r then h.choose else 0
/-- 由pre推出algebraMap恒等式。 -/
private theorem algebraMapEqR {R F : Type} [CommRing R] [CommRing F] [Algebra R F] {r : F}
    (h : ∃ a : R, algebraMap R F a = r) : algebraMap R F (pre r) = r := by
  unfold pre
  split_ifs
  exact h.choose_spec
/-- 改写后证明pre恒等式。 -/
private theorem preEq_2 {R F : Type} [CommRing R] [CommRing F] [Algebra R F]
    (hinj : Function.Injective (algebraMap R F)) : pre (0 : F) = (0 : R) :=
  hinj (by rw [algebraMapEqR ⟨0, map_zero _⟩, map_zero])
end MvPowerSeriesCond
section Bounds
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
/-- 由多项式不等式推出属于mvPolyAux_29。 -/
private theorem fractionRingMvPoly_4 {t g : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (m : ℕ) (hΔ : (valuationLtOne_15 p f).det ≠ 0) (k : ℕ) (hk : k < m)
    (i : Fin (t + 1)) :
    arithmeticAux_85 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (mvPolyAux_29 (submodAux_137 (FractionRing (MvPolynomial (Fin (t + 1)) K))) (analyticAtMatrix p) 1).F
        ((((1 : ℕ) : ℤ) * (k + 1) - ((0 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1)) ∧
      arithmeticAux_85 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (mvPolyAux_29 (carrierAlgebraMap (L := FractionRing (MvPolynomial (Fin (t + 1)) K)) (valuationLtOne_15 p f).det)
          (analyticAtMatrix p) 0).F ((((2 : ℕ) : ℤ) * (k + 1) - ((1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1)) ∧
      arithmeticAux_85 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (mvPolyAux_29 (dep4 (L := FractionRing (MvPolynomial (Fin (t + 1)) K)) (valuationLtOne_15 p f).det hΔ)
          (analyticAtMatrix p) 0).F
        ((((2 * (t + 1) * g : ℕ) : ℤ) * (k + 1) - (((t + 1) * g : ℕ) : ℤ)) *
          (p : ℤ) ^ (k + 1)) := by
  classical
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (valuationLtOne_15 p f).det with hPeriodPairEq_2
  set d : F := algebraMap R F Δ with hd
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  have hd0Aux : d ≠ 0 := fun h => hΔ (hinj (by rw [← hd, h, map_zero]))
  have : CharP (mvPolyWittVector_2 F (t + 1) m) p :=
    charP_of_injective_algebraMap (algebraMap K (mvPolyWittVector_2 F (t + 1) m)).injective p
  set S := mvPolyWittVector_2 F (t + 1) m with hS
  have hcSImpl : ∀ r : K, algebraMap K S r = C (algebraMap K F r) := fun r => by
    rw [MvPolynomial.algebraMap_apply]
  have hLtAux_10 : ∀ {x : ℤ} (r : F), 0 ≤ x → r ∈ (submodAux_137 F).F x := fun r hx h => absurd h (by omega)
  have hadj : ∀ i l, ((valuationLtOne_15 p f).adjugate i l).totalDegree ≤ t * g := fun i l => by
    simpa using adjugateLeMul (valuationLtOne_15 p f) (totalDegreeLeG f hf) i l
  have hinv : ∀ k i l, algebraMapDet p f k i l * d ^ p ^ (k + 1) =
      algebraMap R F ((valuationLtOne_15 p f).adjugate i l ^ p ^ (k + 1)) := fun k i l => by
    rw [algebraMapDet, map_pow, ← mul_pow]
    congr 1
    change (d⁻¹ * _) * d = _
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hd0Aux, one_mul]
  have hYX : ∀ k (l : Fin (t + 1)) (hk : k < m), mvPolyAux_74 (F := F) m k l = X (l, ⟨k, hk⟩) :=
    fun k l hk => by simp only [mvPolyAux_74, hk, dite_true]
  have hCastPos : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have hToNatEqAlgebraMap : ∀ {x : ℤ} (r : F) (a : R), 0 ≤ x → r * d ^ x.toNat = algebraMap R F a →
      r ∈ (carrierAlgebraMap (L := F) Δ).F x := fun r a hx h => ⟨fun h' => absurd h' (by omega), a, h⟩
  have hPowEqAlgebraMap_2 : ∀ {x : ℤ} (r : F) (e : ℕ) (a : R), r * d ^ e = algebraMap R F a →
      (a.totalDegree : ℤ) ≤ x + e * Δ.totalDegree → r ∈ (dep4 (L := F) Δ hΔ).F x :=
    fun r e a h h' => ⟨e, a, h, Or.inl h'⟩
  have hMulDistinct_2 : ∀ r : K, algebraMap K F r = algebraMap R F (algebraMap K R r) := fun r =>
    IsScalarTower.algebraMap_apply K R F r
  have hNatBd : ∀ k : ℕ, ((1 : ℕ) : ℤ) * (p : ℤ) ^ (k + 1) = ((p ^ (k + 1) : ℕ) : ℤ) := fun k => by
    push_cast; ring
  refine ⟨powMembership_6 (F := F) p f g hf m _ (monotoneMvPoly_2 (monotoneSubmod F) _ _)
    (fun r => by rw [hcSImpl]; exact mvPolyMembership_4 _ _ (hLtAux_10 _ le_rfl)) 0 1 0 0
    (fun l => mvPolyMembership_4 _ _ (hLtAux_10 _ le_rfl))
    (fun k i l => mvPolyMembership_4 _ _ (hLtAux_10 _ (by simp)))
    (fun k l hk => by
      rw [hYX k l hk]
      convert mvPolyMembership_3 (submodAux_137 F) (analyticAtMatrix p) 1 (l, ⟨k, hk⟩) using 2
      simp [analyticAtMatrix])
    (by omega) (by omega) k hk i, ?_, ?_⟩
  · refine powMembership_6 (F := F) p f g hf m _ (monotoneMvPoly_2 (monotoneAux_17 Δ) _ _)
      (fun r => by
        rw [hcSImpl]
        exact mvPolyMembership_4 _ _ (hToNatEqAlgebraMap _ (algebraMap K R r) le_rfl (by simp [hMulDistinct_2])))
      0 2 1 1
      (fun l => mvPolyMembership_4 _ _ (hToNatEqAlgebraMap _ (X l) le_rfl (by simp; rfl)))
      (fun k i l => mvPolyMembership_4 _ _ (by
        rw [hNatBd]
        exact hToNatEqAlgebraMap _ _ (by positivity) (by rw [Int.toNat_natCast]; exact hinv k i l)))
      (fun k l hk => by
        rw [hYX k l hk]
        refine monotoneMvPoly_2 (monotoneAux_17 Δ) _ _ ?_
          (mvPolyMembership_3 (carrierAlgebraMap (L := F) Δ) (analyticAtMatrix p) 0 _)
        have := hCastPos k
        push_cast
        nlinarith)
      (by omega) (by omega) k hk i
  · refine powMembership_6 (F := F) p f g hf m _ (monotoneMvPoly_2 (monotoneDep Δ hΔ) _ _)
      (fun r => by
        rw [hcSImpl]
        exact mvPolyMembership_4 _ _ (hPowEqAlgebraMap_2 _ 0 (algebraMap K R r) (by simp [hMulDistinct_2])
          (by
            change ((C r : MvPolynomial (Fin (t + 1)) K).totalDegree : ℤ) ≤ _
            simp)))
      1 (2 * (t + 1) * g) ((t + 1) * g) (t * g)
      (fun l => mvPolyMembership_4 _ _ (hPowEqAlgebraMap_2 _ 0 (X l) (by simp; rfl) (by simp [totalDegree_X])))
      (fun k i l => mvPolyMembership_4 _ _ (hPowEqAlgebraMap_2 _ _ _ (hinv k i l) (by
        have h1 := totalDegree_pow ((valuationLtOne_15 p f).adjugate i l) (p ^ (k + 1))
        have h2 := hadj i l
        have h3 : ((((valuationLtOne_15 p f).adjugate i l ^ p ^ (k + 1)).totalDegree : ℕ) : ℤ) ≤
            ((p ^ (k + 1) * (t * g) : ℕ) : ℤ) := by
          exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
        push_cast at h3 ⊢
        nlinarith [hCastPos k])))
      (fun k l hk => by
        rw [hYX k l hk]
        refine monotoneMvPoly_2 (monotoneDep Δ hΔ) _ _ ?_
          (mvPolyMembership_3 (dep4 (L := F) Δ hΔ) (analyticAtMatrix p) 0 _)
        have := hCastPos k
        push_cast
        rw [zero_mul]
        refine mul_nonneg ?_ this.le
        nlinarith [mul_nonneg (mul_nonneg (Int.natCast_nonneg t) (Int.natCast_nonneg g))
          (Int.natCast_nonneg k), mul_nonneg (Int.natCast_nonneg g) (Int.natCast_nonneg k),
          Int.natCast_nonneg g])
      (Nat.le_of_eq (by ring)) (Nat.le_of_eq (by ring)) k hk i
end Bounds
section hexistsAux
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
/-- 逐点验证赋值恒等式。 -/
private theorem fractionRingMvPoly_5 {t : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K)) (m : ℕ)
    (hΔ : (valuationLtOne_15 p f).det ≠ 0)
    (η : Fin (t + 1) × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin (t + 1)) K) (t + 1) m)
    (hη : ∀ v, map (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K))) (η v) =
      C (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K)) (valuationLtOne_15 p f).det ^ (2 * analyticAtMatrix p v)) *
        arithmeticAux_85 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m v.2 v.1)
    (A : Type) [CommRing A] [Algebra K A] (x : Pt p (Fin (t + 1)) A) (v : Fin (t + 1) × Fin m) :
    aeval (fun l => (x l).coeff 0) (valuationLtOne_15 p f).det ^ (2 * analyticAtMatrix p v) * (x v.1).coeff (v.2 + 1) =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (mvPolyWittVector p K x (f v'.1)).coeff (v'.2 + 1)) (η v) := by
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (valuationLtOne_15 p f).det with hPeriodPairEq_2
  obtain ⟨hι, hgen⟩ := letIAux_6 p f hΔ m v.2 v.2.2 v.1
  set U := MvPolynomial (Fin (t + 1) × ℕ) K with hU
  let ρ : R →+* U := (rename fun l : Fin (t + 1) => (l, 0)).toRingHom
  let unitGt : Fin (t + 1) × Fin m → U := fun v' =>
    (mvPolyWittVector p K (specCommRingCat p (t + 1)) (f v'.1)).coeff (v'.2 + 1)
  have hcomp : (algebraMap U (FractionRing U)).comp ρ =
      (IsFractionRing.lift hι).comp (algebraMap R F) :=
    RingHom.ext fun r => by
      rw [RingHom.comp_apply, RingHom.comp_apply, IsFractionRing.lift_algebraMap]
      rfl
  have hRenameEq_4 : rename (fun l : Fin (t + 1) => (l, 0)) Δ ^ (2 * analyticAtMatrix p v) * X (v.1, (v.2 : ℕ) + 1) =
      eval₂ ρ unitGt (η v) := by
    apply IsFractionRing.injective U (FractionRing U)
    rw [eval₂_comp_left, hcomp, ← eval₂_map, hη, eval₂_mul, eval₂_C]
    erw [hgen]
    rw [map_mul, map_pow, map_pow, IsFractionRing.lift_algebraMap]
    rfl
  let ψ : U →ₐ[K] A := aeval fun prodEqZero : Fin (t + 1) × ℕ => (x prodEqZero.1).coeff prodEqZero.2
  have hMvPolyEq_11 : ∀ l n, ψ (X (l, n)) = (x l).coeff n := fun l n => aeval_X (R := K) _ _
  have hContinuousAtEqContinuousAtConst : (ψ : U →+* A).comp ρ = (aeval fun l => (x l).coeff 0).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ψ (rename _ (C r)) = aeval _ (C r)
      rw [rename_C]
      change aeval (R := K) (fun prodEqZero : Fin (t + 1) × ℕ => (x prodEqZero.1).coeff prodEqZero.2) (C r) = _
      rw [aeval_C, aeval_C]
    · intro l
      change ψ (rename _ (X l)) = aeval _ (X l)
      rw [rename_X, hMvPolyEq_11, aeval_X]
  have hMatrixEq_18 : ∀ v', ψ (unitGt v') = (mvPolyWittVector p K x (f v'.1)).coeff (v'.2 + 1) := by
    intro v'
    have hmapAux := wittVectorEqSubfield p ψ (specCommRingCat p (t + 1)) (f v'.1)
    have hx : (fun l => WittVector.map (ψ : U →+* A) (specCommRingCat p (t + 1) l)) = x := by
      funext l
      refine WittVector.ext fun n => ?_
      rw [WittVector.map_coeff]
      exact hMvPolyEq_11 l n
    rw [hx] at hmapAux
    rw [← hmapAux, WittVector.map_coeff]
    rfl
  have e1 : ψ (rename (fun l : Fin (t + 1) => (l, 0)) Δ) = aeval (fun l => (x l).coeff 0) Δ := by
    rw [show ψ = aeval (fun prodEqZero : Fin (t + 1) × ℕ => (x prodEqZero.1).coeff prodEqZero.2) from rfl, aeval_rename]
    rfl
  rw [← e1, ← hMvPolyEq_11, ← map_pow, ← map_mul, hRenameEq_4, ← AlgHom.coe_toRingHom, eval₂_comp_left, hContinuousAtEqContinuousAtConst]
  congr 1
  funext v'
  exact hMatrixEq_18 v'
end hexistsAux
/-- 用反证法证明PrimeCharPCond_29。 -/
theorem eqZeroOrPos_3 : PrimeCharPCond_29 := by
  intro p _ K _ _ s m g f hf
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨fun _ => 0, fun v => v.1.elim0, fun A _ _ x v => v.1.elim0⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hHexists : ∀ (A : Type) [CommRing A] [Algebra K A] (x : Pt p (Fin (t + 1)) A),
      (mvPolyWittVector p K x (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 =
        aeval (fun l => (x l).coeff 0) (valuationLtOne_15 p f).det := by
    intro A _ _ x
    rw [coeffEqAeval_3, matrixGtPderiv]
  by_cases hΔ : (valuationLtOne_15 p f).det = 0
  · refine ⟨fun _ => 0, fun v => ⟨fun a ha => by simp at ha, fun b => by simp⟩,
      fun A _ _ x v => ?_⟩
    rw [hHexists, hΔ, map_zero, zero_pow (by have := valuePos_77 (p := p) v; omega), zero_mul, eval₂_zero]
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  set Δ := (valuationLtOne_15 p f).det with hPeriodPairEq_2
  set d : F := algebraMap R F Δ with hd
  have hCastPos : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have hδ : (Δ.totalDegree : ℤ) ≤ (t + 1) * g := by
    have := detLeCard_2 (valuationLtOne_15 p f) (fun _ => g) (totalDegreeLeG f hf)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    exact_mod_cast this
  have hWdef : ∀ v : Fin (t + 1) × Fin m,
      ((analyticAtMatrix p v : ℕ) : ℤ) = (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := fun v => by
    simp [analyticAtMatrix]
  let ξ : Fin (t + 1) × Fin m → mvPolyWittVector_2 F (t + 1) m := fun v => arithmeticAux_85 (F := F) p f m v.2 v.1
  let finIdx : Fin (t + 1) × Fin m → mvPolyWittVector_2 F (t + 1) m := fun v => C (d ^ (2 * analyticAtMatrix p v)) * ξ v
  have key : ∀ (c : F) (z : ℤ) (N : ℕ), z ≤ N → (∃ a : R, c * d ^ z.toNat = algebraMap R F a) →
      ∃ a : R, algebraMap R F a = d ^ N * c := by
    rintro c z N hz ⟨a, ha⟩
    have integerAux_16 : z.toNat ≤ N := by omega
    refine ⟨a * Δ ^ (N - z.toNat), ?_⟩
    rw [map_mul, map_pow, ← ha, ← hd, ← Nat.add_sub_cancel' integerAux_16, pow_add, Nat.add_sub_cancel' integerAux_16]
    ring
  have hexists : ∀ v b, ∃ a : R, algebraMap R F a = (finIdx v).coeff b := by
    intro v b
    obtain ⟨-, h⟩ := (fractionRingMvPoly_4 f hf m hΔ v.2 v.2.2 v.1).2.1 b
    have := key _ _ (2 * analyticAtMatrix p v) ?_ h
    · change ∃ a, _ = (C (d ^ (2 * analyticAtMatrix p v)) * ξ v).coeff b
      rw [coeff_C_mul]
      exact this
    · have := hCastPos v.2
      have hw := hWdef v
      push_cast
      nlinarith
  let η : Fin (t + 1) × Fin m → mvPolyWittVector_2 R (t + 1) m := fun v =>
    ∑ b ∈ (finIdx v).support, monomial b (pre ((finIdx v).coeff b))
  have hPowerSeriesEq_3 : ∀ v b, (η v).coeff b = pre ((finIdx v).coeff b) := by
    intro v b
    simp only [η, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hb
    · rfl
    · rw [notMem_support_iff.1 hb, preEq_2 hinj]
  have hAlgebraMapEq_72 : ∀ v, map (algebraMap R F) (η v) = finIdx v := fun v => by
    ext b
    rw [coeff_map, hPowerSeriesEq_3, algebraMapEqR (hexists v b)]
  refine ⟨η, fun v => ⟨?_, fun b => ?_⟩, fun A _ _ x v => ?_⟩
  · intro a ha
    rw [mem_support_iff, hPowerSeriesEq_3] at ha
    have hc : (ξ v).coeff a ≠ 0 := fun h0 => ha (by
      change pre (R := R) ((C (d ^ (2 * analyticAtMatrix p v)) * ξ v).coeff a) = 0
      rw [coeff_C_mul, h0, mul_zero, preEq_2 hinj])
    by_contra hlt
    rw [not_le] at hlt
    refine hc ((fractionRingMvPoly_4 f hf m hΔ v.2 v.2.2 v.1).1 a ?_)
    have h1 := (Nat.cast_lt (α := ℤ)).2 hlt
    rw [hWdef] at h1
    push_cast at h1 ⊢
    linarith
  · rw [hPowerSeriesEq_3]
    have hr := (fractionRingMvPoly_4 f hf m hΔ v.2 v.2.2 v.1).2.2 b
    have ha : (ξ v).coeff b * d ^ (2 * analyticAtMatrix p v) = algebraMap R F (pre ((finIdx v).coeff b)) := by
      rw [algebraMapEqR (hexists v b)]
      change _ = (C (d ^ (2 * analyticAtMatrix p v)) * ξ v).coeff b
      rw [coeff_C_mul, mul_comm]
    rcases totalDegreeEqZero_3 Δ hΔ hr ha with h | h
    · have h4 : ((pre (R := R) ((finIdx v).coeff b)).totalDegree : ℤ) ≤
          ((4 * (t + 1) * g * analyticAtMatrix p v : ℕ) : ℤ) := by
        have hw := hWdef v
        have hq := hCastPos v.2
        have hLe_2 := mul_le_mul_of_nonneg_left hδ
          (by positivity : (0 : ℤ) ≤ 2 * (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        push_cast at h ⊢
        rw [hw] at h ⊢
        nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℤ) ≤ (t : ℤ) + 1)
          (Int.natCast_nonneg g)) hq.le]
      have h5 : 4 * (t + 1) * g * analyticAtMatrix p v ≤ 4 * (t + 1 + 1) * (g + 1) * analyticAtMatrix p v := by
        gcongr <;> omega
      exact (Nat.cast_le.1 h4).trans h5
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
  · rw [hHexists]
    exact fractionRingMvPoly_5 f m hΔ η hAlgebraMapEq_72 A x v
end Arithmetic.V.SubIffFam
end
end
end

/- P.M86576 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.RelativeForm
open Polynomial Arithmetic.One Arithmetic.Variants.PrAxioms.SymbolBound
namespace ArithRelativeFormCond_14
section Values
variable {L : Type} [Field L] (w : AbsoluteValue L ℝ) {q : ℕ}
/-- 改写后证明至多为一。 -/
theorem oneBound_23 [CharZero L] (hC : AbsValPrimeCond) (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) < 1) {r : ℚ} (hr : ¬ q ∣ r.den) : w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀, hC L w q r.den hq hw hwq hr, div_one]
  exact hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)
/-- 由整数约束推出m.factorial为一。 -/
theorem factorialEqOne (hC : AbsValPrimeCond) (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) < 1)
    {m : ℕ} (hm : m < q) : w (m.factorial : L) = 1 :=
  hC L w q _ hq hw hwq fun h => absurd (hq.dvd_factorial.mp h) (by omega)
/-- 清分母后证明所需的e存在。 -/
theorem denEqPow [CharZero L] (hC : AbsValPrimeCond) (hw : IsNonarchimedean w)
    (hq : q.Prime)
    (hwq : w (q : L) < 1) {N : ℝ} (hN : 1 < N) {ρ : L} (hρ : w ρ ≤ 1) {a₀ y₀ a₁ y₁ : L} {singleIdentity f : ℚ}
    (hSingleEqDivisibility : ¬ q ∣ singleIdentity.den) (hf : ¬ q ∣ f.den) (hyx : w y₀ ≤ w (a₀ + y₀)) (ha : w a₀ = N ^ (-(singleIdentity : ℝ)))
    (hy : w y₀ = N ^ (-(f : ℝ))) (hjaImpl : w (a₁ / a₀ - ρ * singleIdentity) < 1) (hjy : w (y₁ / y₀ - ρ * f) < 1) :
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (a₀ + y₀) = N ^ (-(e : ℝ)) ∧
        w ((a₁ + y₁) / (a₀ + y₀) - ρ * e) < 1 := by
  have inlInr : (0 : ℝ) < N := one_pos.trans hN
  have ha0 : a₀ ≠ 0 := fun h => by
    rw [h, map_zero] at ha; exact (Real.rpow_pos_of_pos inlInr _).ne' ha.symm
  have hy0 : y₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hy; exact (Real.rpow_pos_of_pos inlInr _).ne' hy.symm
  have hx0 : a₀ + y₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hyx; exact (w.pos hy0).not_ge hyx
  have hax : w a₀ ≤ w (a₀ + y₀) := by
    have h := hw (a₀ + y₀) (-y₀)
    rw [add_neg_cancel_right, w.map_neg] at h
    exact h.trans (max_le le_rfl hyx)
  have key : ∀ e : L, (a₁ + y₁) / (a₀ + y₀) - ρ * e =
      a₀ / (a₀ + y₀) * (a₁ / a₀ - ρ * singleIdentity) + y₀ / (a₀ + y₀) * (y₁ / y₀ - ρ * f) +
        ρ * (a₀ / (a₀ + y₀) * (singleIdentity - e) + y₀ / (a₀ + y₀) * (f - e)) := by
    intro e
    field_simp
    ring
  have hu : w (a₀ / (a₀ + y₀)) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ hax (w.nonneg _)
  have hvAux : w (y₀ / (a₀ + y₀)) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ hyx (w.nonneg _)
  have hdiff : ∀ r s : ℚ, ¬ q ∣ r.den → ¬ q ∣ s.den → w ((r : L) - s) ≤ 1 := fun r s hr hs => by
    rw [sub_eq_add_neg]
    exact (hw _ _).trans (max_le (oneBound_23 w hC hw hq hwq hr)
      (by rw [w.map_neg]; exact oneBound_23 w hC hw hq hwq hs))
  have three : ∀ s t u : L, w s < 1 → w t < 1 → w u < 1 → w (s + t + u) < 1 := fun s t u hs ht hu =>
    (hw _ _).trans_lt (max_lt ((hw _ _).trans_lt (max_lt hs ht)) hu)
  rcases hax.lt_or_eq with hlt | heq
  · have hyeq : w y₀ = w (a₀ + y₀) := le_antisymm hyx (by
      rcases le_max_iff.mp (hw a₀ y₀) with h | h
      exacts [absurd h hlt.not_ge, h])
    have hu' : w (a₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hlt
    refine ⟨f, hf, by rw [← hyeq]; exact hy, ?_⟩
    rw [key, sub_self, mul_zero, add_zero]
    refine three _ _ _ (ArithVariantsCond_4.valuationLtOne_22 w hu hjaImpl) (ArithVariantsCond_4.valuationLtOne_22 w hvAux hjy)
      (ArithVariantsCond_4.valuationLtOne_22 w hρ ?_)
    rw [mul_comm]
    exact ArithVariantsCond_4.valuationLtOne_22 w (hdiff singleIdentity f hSingleEqDivisibility hf) hu'
  · refine ⟨singleIdentity, hSingleEqDivisibility, by rw [← heq]; exact ha, ?_⟩
    rw [key, sub_self, mul_zero, zero_add]
    refine three _ _ _ (ArithVariantsCond_4.valuationLtOne_22 w hu hjaImpl) (ArithVariantsCond_4.valuationLtOne_22 w hvAux hjy)
      (ArithVariantsCond_4.valuationLtOne_22 w hρ ?_)
    rcases hyx.lt_or_eq with hylt | hyeq
    · have hv' : w (y₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hylt
      rw [mul_comm]
      exact ArithVariantsCond_4.valuationLtOne_22 w (hdiff f singleIdentity hf hSingleEqDivisibility) hv'
    · have hfe : N ^ (-(f : ℝ)) = N ^ (-(singleIdentity : ℝ)) := by rw [← hy, ← ha, hyeq, heq]
      have h := congrArg (Real.logb N) hfe
      rw [Real.logb_rpow inlInr hN.ne', Real.logb_rpow inlInr hN.ne', neg_inj] at h
      have h' : f = singleIdentity := by exact_mod_cast h
      rw [h', sub_self, mul_zero, map_zero]
      exact one_pos
end Values
end ArithRelativeFormCond_14
open ArithRelativeFormCond_14 ArithVariantsCond_4 in
/-- 分情形证明该结论。 -/
theorem inlInrOnePos : ArithRelativeFormCond_14 := by
  intro hC hB hU hT hNCImpl hP h2 hJA L _ _ _ w q n N ρ hq hnq hw hwq hN hρ ih g hg hd hsbAux hscAux x hx hx0
  have inlInr : (0 : ℝ) < N := one_pos.trans hN
  have htLeRk : ∀ s ∈ rangeCoeff_2 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 := fun s hs => (hsbAux s hs).1
  obtain ⟨a, ha, hy, hyx, hyb, hcz, hcvImpl⟩ := hP L w n g x hg hd htLeRk hx
  have charZeroSubEqZero := monicEqN hg hd
  have hA : a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 a) = N ^ (-(e : ℝ)) ∧
      w (powerSeriesCoeff a - ρ * e) < 1 := fun ha0 =>
    ih _ charZeroSubEqZero.1 charZeroSubEqZero.2 (fun s hs => hsbAux s (sMemAdd_2 hs))
      (fun s hs => hscAux s (sMemAdd_2 hs)) a (ha.resolve_left ha0) ha0
  have hE0 : ∀ k ≤ n + 1, (hasseDeriv k g).eval a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = N ^ (-(e : ℝ)) ∧
      w (powerSeriesCoeff ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k hk hc0
    rcases hk.lt_or_eq with hk | rfl
    · by_cases ha0 : a = 0
      · rw [ha0, hasseDerivEqCoeff] at hc0 ⊢
        obtain ⟨e, he1, he2Impl⟩ := hscAux _ (coeffMemAdd_4 g (by omega)) hc0
        refine ⟨e, by simpa using hq.ne_one, ?_, by simpa using he2Impl⟩
        rw [he1, ← Real.rpow_intCast]
        push_cast
        rfl
      · have hmcImpl := monicEqN_2 n k g
        exact ih _ hmcImpl.1 hmcImpl.2 (fun s hs => hsbAux s (sMemAdd (by omega) hs))
          (fun s hs => hscAux s (sMemAdd (by omega) hs)) _
              (hcvImpl ha0 k (by omega)) hc0
    · refine ⟨0, by simpa using hq.ne_one, ?_, ?_⟩ <;> simp [hasseDerivEqOne hg hd, powerSeriesCoeff]
  rcases hy with hy0 | hy1
  · rw [sub_eq_zero.mp hy0] at hx0 ⊢
    exact hA hx0
  set y := x - a with hydef
  have hXEqHydef : x = a + y := by rw [hydef]; ring
  obtain ⟨hsum, mat954⟩ := hT L g a y (by rw [← hXEqHydef]; exact hx) hy1 hcz
  rw [hd] at hsum mat954
  have htRank : ∀ (p : (PowerSeries L)[X]) (b : PowerSeries L),
      (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 b) =
          PowerSeries.coeff 0 (p.eval b) := by
    intro p b
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, eval_map,
      eval₂_at_apply]
  have hy₀ : PowerSeries.coeff 0 y = PowerSeries.coeff 0 x - PowerSeries.coeff 0 a := map_sub _ _ _
  obtain ⟨hG1Aux, differentiableAt33, hgx, hfarAux, hCoeffMemSubring⟩ := hNCImpl L w (g.map PowerSeries.constantCoeff)
      (PowerSeries.coeff 0 x)
    (PowerSeries.coeff 0 a) (by rw [htRank, hx, map_zero]) (fun h => hy1 (by rw [hy₀, h, sub_self]))
    (fun b hb => by rw [← hy₀]; exact hyb b hb)
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X) with hG
  have hRenameEq : G.natDegree ≤ n + 1 := by
    refine natDegree_comp_le.trans ?_
    have h1 : (g.map PowerSeries.constantCoeff).natDegree ≤ n + 1 := natDegree_map_le.trans hd.le
    have h2 : (C (PowerSeries.coeff 0 a) + C
        (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X).natDegree ≤ 1 := by
      compute_degree
    simpa using Nat.mul_le_mul h1 h2
  have hCoeffEqPowerSeries : ∀ k, G.coeff k = PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k := by
    intro k
    rw [hCoeffMemSubring k, hasseDeriv_map, htRank, hy₀]
  have hG' : (derivative G).eval 1 = ∑ i ∈ Finset.range (n + 1 + 1),
      (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i) := by
    rw [derivativeEqRange hRenameEq]
    simp_rw [hCoeffEqPowerSeries]
  have hSumMemRange_3 : ∑ i ∈ Finset.range (n + 1 + 1),
      (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0
          y ^ i) ≠ 0 := by
    rw [← hG', differentiableAt33]
    exact mul_ne_zero (fun h => hy1 (by rw [hy₀, h])) hgx
  have hPowerSeriesBound : ∀ k ≤ n + 1, w (PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) ≤
      w (∑ i ∈ Finset.range (n + 1 + 1),
        (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i)) := by
    intro k _
    have h := (hB L w G (n + 1) k hRenameEq hG1Aux hfarAux).2 hw
    rwa [factorialEqOne w hC hw hq hwq hnq, inv_one, one_mul, hCoeffEqPowerSeries, hG'] at h
  have hE : ∀ k, ∃ e : ℚ, k ≤ n + 1 → PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0 →
      ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = N ^ (-(e : ℝ)) ∧
      w (powerSeriesCoeff ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k
    by_cases h : k ≤ n + 1 ∧ PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0
    · obtain ⟨e, he⟩ := hE0 k h.1 (fun h0 => h.2 (by rw [h0, map_zero]))
      exact ⟨e, fun _ _ => he⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose e he using hE
  have htop : PowerSeries.coeff 0 ((hasseDeriv (n + 1) g).eval a) = 1 := by
    simp [hasseDerivEqOne hg hd]
  obtain ⟨f, hf1, hf2⟩ := h2 L w q (n + 1) N
      (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) e
    (PowerSeries.coeff 0 y) hq hnq hw hN hy1 (by rw [htop]; exact one_ne_zero) hsum
    (fun k hk hk0Aux => ⟨(he k hk hk0Aux).1, (he k hk hk0Aux).2.1⟩)
  have hPowerSeriesDistinct_5 : ∀ k ≤ n + 1, PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k ≠ 0 →
      ¬ q ∣ (e k).den ∧ w (PowerSeries.coeff 0
          ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) =
        N ^ (-((e k + k * f : ℚ) : ℝ)) ∧
            w (powerSeriesCoeff ((hasseDeriv k g).eval a) - ρ * (e k : L)) < 1 := by
    intro k hk hz0Aux
    obtain ⟨h1, h2, h3⟩ := he k hk (left_ne_zero_of_mul hz0Aux)
    refine ⟨h1, ?_, h3⟩
    rw [map_mul, map_pow, h2, hf2, ← Real.rpow_natCast, ← Real.rpow_mul inlInr.le, ← Real.rpow_add inlInr]
    congr 1
    push_cast
    ring
  have hjy := hJA L w q (n + 1) N ρ (powerSeriesCoeff y)
    (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)
    (fun k => powerSeriesCoeff ((hasseDeriv k g).eval a)) e f hq hw hwq hN hρ hf1 hsum hSumMemRange_3 hPowerSeriesBound hPowerSeriesDistinct_5 mat954
  by_cases ha0 : a = 0
  · rw [hXEqHydef, ha0, zero_add]
    exact ⟨f, hf1, hf2, hjy⟩
  obtain ⟨singleIdentity, hSingleEq_17, hAddEqBy_11, hSingleEq_19⟩ := hA ha0
  have hyx' : w (PowerSeries.coeff 0 y) ≤ w (PowerSeries.coeff 0 a + PowerSeries.coeff 0 y) := by
    rw [← map_add, ← hXEqHydef]; exact hyx
  obtain ⟨ex, h1, h2, h3⟩ := denEqPow w hC hw hq hwq hN hρ (a₁ := PowerSeries.coeff 1 a)
    (y₁ := PowerSeries.coeff 1 y) hSingleEq_17 hf1 hyx' hAddEqBy_11 hf2 hSingleEq_19 hjy
  refine ⟨ex, h1, by rw [hXEqHydef, map_add]; exact h2, ?_⟩
  rw [powerSeriesCoeff, hXEqHydef, map_add, map_add]
  exact h3
end Arithmetic.RelativeForm
end
end
end

/- P.M73390 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.SymbolBound
open Polynomial Arithmetic.One
namespace ArithVariantsCond_5
variable {L : Type} [Field L]
/-- 由整数约束推出系数为零。 -/
theorem coeffEqZero_6 {P : (PowerSeries L)[X]} {n : ℕ} (hP : P.Monic)
    (hd : P.natDegree = n + 1)
    (h : ∀ k ≤ n, PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0) (k : ℕ) :
    PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0 := by
  rcases Nat.lt_trichotomy k (n + 1) with hk | rfl | hk
  · exact h k (by omega)
  · intro h0
    have h1 : P.coeff (n + 1) = 1 := by rw [← hd]; exact hP
    rw [h1, PowerSeries.coeff_zero_one] at h0
    exact absurd h0 one_ne_zero
  · intro _
    exact coeff_eq_zero_of_natDegree_lt (by omega)
/-- 用外延性验证derivative恒等式。 -/
theorem laurentSeriesEqHahnSeries (n : ℕ) (g : (PowerSeries L)[X]) [CharZero L] :
    derivative g = C ((n : PowerSeries L) + 1) * derivativeAux n g := by
  ext k
  rw [coeff_C_mul, derivativeAux, Polynomial.coeff_smul, Algebra.smul_def, ← mul_assoc]
  have : ((n : PowerSeries L) + 1) * algebraMap ℚ (PowerSeries L) ((n + 1 : ℚ)⁻¹) = 1 := by
    rw [← map_natCast (algebraMap ℚ (PowerSeries L)), ← map_one (algebraMap ℚ (PowerSeries L)),
        ← map_add, ← map_mul]
    congr 1
    have : (n + 1 : ℚ) ≠ 0 := by positivity
    field_simp
  rw [this, one_mul]
variable [CharZero L]
/-- 改写后证明derivativeAux等条件同时成立。 -/
theorem monicEqN {g : (PowerSeries L)[X]} {n : ℕ} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (derivativeAux n g).Monic ∧ (derivativeAux n g).natDegree = n := by
  have hn : ((n : PowerSeries L) + 1) ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    rw [map_add, map_natCast, map_one, map_zero] at this
    exact Nat.cast_add_one_ne_zero n this
  have hc : ∀ k, g.coeff (k + 1) * ((k : PowerSeries L) + 1) =
      ((n : PowerSeries L) + 1) * (derivativeAux n g).coeff k := by
    intro k; rw [← coeff_derivative, laurentSeriesEqHahnSeries n g, coeff_C_mul]
  have hle : (derivativeAux n g).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have h0 : g.coeff (k + 1) = 0 := coeff_eq_zero_of_natDegree_lt
        (by rw [hd]; exact_mod_cast Nat.succ_lt_succ hk)
    have := hc k
    rw [h0, zero_mul] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hn
  have h1 : (derivativeAux n g).coeff n = 1 := by
    have := hc n
    rw [← hd, hg.coeff_natDegree, one_mul] at this
    exact (mul_eq_left₀ hn).mp this.symm
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hle h1,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [h1]; exact one_ne_zero)⟩
/-- 由整数约束推出属于rangeCoeff_2。 -/
theorem coeffMemAdd_7 {g : (PowerSeries L)[X]} {n k : ℕ} (hk : k ≤ n) :
    g.coeff k ∈ rangeCoeff_2 (n + 1) g := by
  simp only [rangeCoeff_2, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl ⟨k, by omega, rfl⟩)
/-- 化简后证明属于rangeCoeff_2。 -/
theorem sMemAdd_4 {g : (PowerSeries L)[X]} {n : ℕ} {s : PowerSeries L}
    (hs : s ∈ rangeCoeff_2 n (derivativeAux n g)) : s ∈ rangeCoeff_2 (n + 1) g := by
  simp only [rangeCoeff_2, List.mem_append]
  exact Or.inl (Or.inr hs)
/-- 由整数约束推出属于rangeCoeff_2。 -/
theorem sMemAdd_3 {g : (PowerSeries L)[X]} {n k : ℕ} (hk : k ≤ n)
    {s : PowerSeries L}
    (hs : s ∈ rangeCoeff_2 n (aevalDerivative n k g)) : s ∈ rangeCoeff_2 (n + 1) g := by
  simp only [rangeCoeff_2, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, by omega, hs⟩
end ArithVariantsCond_5
open ArithVariantsCond_5 in
/-- 分情形证明ArithVariantsCond_5。 -/
theorem hasseDerivEval : ArithVariantsCond_5 := by
  intro hS hC hU L _ _ _ w n g x hg hd hsym hx
  classical
  obtain ⟨hpmAux, hpd⟩ := monicEqN hg hd
  obtain ⟨b, hpb, -, -⟩ := hS L n (derivativeAux n g) hpmAux hpd
    (fun s hs => hsym s (sMemAdd_4 hs))
  have hcvImpl : ∀ k, aevalDerivative n k g = ∏ i, (X - C ((hasseDeriv k g).eval (b i))) := by
    intro k
    rw [aevalDerivative, hpb]
    exact hC _ n b _
  have hPowerSeriesEq_10 : ∀ k ≤ n, ∀ i, PowerSeries.coeff 0 ((hasseDeriv k g).eval (b i)) = 0 →
      (hasseDeriv k g).eval (b i) = 0 := by
    intro k hk i
    obtain ⟨e, he, he0, -⟩ := hS L n (aevalDerivative n k g) (Matrix.charpoly_monic _)
      (by rw [aevalDerivative, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
      (fun s hs => hsym s (sMemAdd_3 hk hs))
    have oneLeExpExp : (aevalDerivative n k g).eval ((hasseDeriv k g).eval (b i)) = 0 := by
      rw [hcvImpl k, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [he, eval_prod, Finset.prod_eq_zero_iff] at oneLeExpExp
    obtain ⟨j, -, hj⟩ := oneLeExpExp
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
    rw [hj]
    exact he0 j
  obtain ⟨a, haS, hminAux⟩ := Finset.exists_min_image (insert 0 (Finset.univ.image b))
    (fun a => w (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a)) ⟨0, Finset.mem_insert_self _ _⟩
  have ha : a = 0 ∨ ∃ j, b j = a := by simpa using haS
  have hmonAux : (taylor a g).Monic := by
    rw [Monic, leadingCoeff_taylor]
    exact hg
  have hzu : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 →
      (hasseDeriv k g).eval a = 0 := by
    intro k
    rw [← taylor_coeff]
    refine coeffEqZero_6 hmonAux (by rw [natDegree_taylor, hd]) (fun k hk => ?_) k
    rcases ha with rfl | ⟨j, rfl⟩
    · rw [taylor_zero]
      exact hsym _ (coeffMemAdd_7 hk)
    · rw [taylor_coeff]
      exact hPowerSeriesEq_10 k hk j
  refine ⟨a, ?_, ?_, ?_, ?_, hzu, ?_⟩
  · rcases ha with rfl | ⟨j, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ?_
      rw [hpb, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  · by_cases hxa : x - a = 0
    · exact Or.inl hxa
    · refine Or.inr (hU L (taylor a g) (x - a) hmonAux
          (fun k => by rw [taylor_coeff]; exact hzu k) ?_ hxa)
      rw [taylor_eval, sub_add_cancel, hx]
  · rw [map_sub]
    simpa using hminAux 0 (Finset.mem_insert_self _ _)
  · intro c hc
    have hderAux : derivative (g.map PowerSeries.constantCoeff) =
        C ((n : L) + 1) * ∏ i, (X - C (PowerSeries.constantCoeff (b i))) := by
      rw [derivative_map, laurentSeriesEqHahnSeries n g, hpb, Polynomial.map_mul, map_C, Polynomial.map_prod]
      simp
    rw [hderAux, eval_mul, eval_C, eval_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at hc
    rcases hc with hc | ⟨i, -, hi⟩
    · exact absurd hc (Nat.cast_add_one_ne_zero n)
    · rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
      rw [map_sub, hi, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact hminAux (b i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · intro ha0 k hk
    rcases ha with rfl | ⟨j, rfl⟩
    · exact absurd rfl ha0
    · rw [hcvImpl k, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
end Arithmetic.Variants.PrAxioms.SymbolBound
end
end
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.SymbolBound
namespace CharZeroAbsValCond_4
variable {L : Type} [Field L] [CharZero L] (w : AbsoluteValue L ℝ)
/-- 由w.pos推出m.factorial为正。 -/
theorem factorialPos_2 (m : ℕ) : 0 < w (m.factorial : L) :=
  w.pos (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
omit [CharZero L] in
/-- 改写后证明d.factorial的上界。 -/
theorem factorialBound_22 (h : ∀ n : ℕ, w (n : L) ≤ 1) {m d : ℕ} (hmdImpl : m ≤ d) :
    w (d.factorial : L) ≤ w (m.factorial : L) := by
  obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hmdImpl
  rw [hk, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (w.nonneg _) (h k)
/-- 由整数约束推出该量至少为一。 -/
theorem oneBound_122 (h : ¬ ∀ n : ℕ, w (n : L) ≤ 1) {n : ℕ} (hn : 0 < n) : 1 ≤ w (n : L) := by
  rcases Nat.lt_or_ge 1 n with hn1 | hn1
  · have hq : ¬ ∀ k : ℕ, (w.comp (Rat.castHom L).injective) (k : ℚ) ≤ 1 := by
      simpa using h
    simpa using (Rat.AbsoluteValue.one_lt_of_not_bounded hq hn1).le
  · obtain rfl : n = 1 := by omega
    simp
/-- 用归纳法证明m.factorial至少为一。 -/
theorem oneLeFactorial_4 (h : ¬ ∀ n : ℕ, w (n : L) ≤ 1) (m : ℕ) :
    1 ≤ w (m.factorial : L) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, map_mul]
    exact one_le_mul_of_one_le_of_one_le (oneBound_122 w h k.succ_pos) ih
end CharZeroAbsValCond_4
open CharZeroAbsValCond_4 in
/-- 分情形证明CharZeroAbsValCond_4。 -/
theorem maxLeMaxLeRfl : CharZeroAbsValCond_4 := by
  intro L _ _ w m d hmdImpl
  by_cases h : ∀ n : ℕ, w (n : L) ≤ 1
  · exact max_le_max le_rfl
      (inv_anti₀ (factorialPos_2 w d) (factorialBound_22 w h hmdImpl))
  · rw [max_eq_left (inv_le_one_of_one_le₀ (oneLeFactorial_4 w h m)),
      max_eq_left (inv_le_one_of_one_le₀ (oneLeFactorial_4 w h d))]
end Arithmetic.Variants.PrAxioms.SymbolBound
end
end
section
noncomputable section
namespace Arithmetic.Variants.PrAxioms.SymbolBound
namespace AbsValEvalCond
open Polynomial
variable {L : Type} [Field L]
/-- 整理多项式得乘积恒等式。 -/
theorem addEqTaylor (g : L[X]) (a t : L) :
    g.comp (C a + C t * X) = (taylor a g).comp (C t * X) := by
  rw [taylor_apply, comp_assoc]
  congr 1
  simp only [add_comp, X_comp, C_comp]
  ring
/-- 改写后证明系数恒等式。 -/
theorem coeffEqHasseDeriv_2 (g : L[X]) (a t : L) (k : ℕ) :
    (g.comp (C a + C t * X)).coeff k = (hasseDeriv k g).eval a * t ^ k := by
  rw [addEqTaylor, comp_C_mul_X_coeff, taylor_coeff]
/-- 化简后证明求值恒等式。 -/
theorem derivativeEq_7 (g : L[X]) (a t b : L) :
    (derivative (g.comp (C a + C t * X))).eval b = t * (derivative g).eval (a + t * b) := by
  simp [derivative_comp, eval_comp]
/-- 化简后证明求值恒等式。 -/
theorem evalEq_136 (g : L[X]) (x a : L) :
    (g.comp (C a + C (x - a) * X)).eval 1 = g.eval x := by
  simp [eval_comp]
end AbsValEvalCond
open Polynomial AbsValEvalCond in
/-- 整理多项式得AbsValEvalCond。 -/
theorem subNeZeroPos : AbsValEvalCond := by
  intro L _ w g x a hx hax valuationAlgebraMap_5
  have ht : x - a ≠ 0 := sub_ne_zero.mpr hax.symm
  have hwt : 0 < w (x - a) := w.pos ht
  refine ⟨by rw [evalEq_136, hx], ?_, ?_, ?_, coeffEqHasseDeriv_2 g a (x - a)⟩
  · rw [derivativeEq_7]
    congr 2
    ring
  · intro h
    have := valuationAlgebraMap_5 x h
    rw [sub_self, map_zero] at this
    exact absurd this (not_le.mpr hwt)
  · intro b hb
    rw [derivativeEq_7] at hb
    have hcrit : (derivative g).eval (a + (x - a) * b) = 0 := (mul_eq_zero.mp hb).resolve_left ht
    have h := valuationAlgebraMap_5 _ hcrit
    have hx' : x - (a + (x - a) * b) = (x - a) * (1 - b) := by ring
    rw [hx', map_mul, w.map_sub 1 b] at h
    exact (le_mul_iff_one_le_right hwt).mp (by simpa using h)
end Arithmetic.Variants.PrAxioms.SymbolBound
end
end
end
