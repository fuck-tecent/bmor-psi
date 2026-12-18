import Conjectures.Goldbach.AlreadFieldsGeneral.DenominatorBounds
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives3
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives4
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives5
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives6
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectSums
import Conjectures.Goldbach.AlreadFieldsGeneral.LiftsAndGenerators
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry3
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry4

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M31493 -/
/- 为消元与特化选取一致的次数界。 -/
section
section
noncomputable section
namespace Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond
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
  intro k k' hkkCore
  by_contra hNeA
  exact h (Matrix.det_zero_of_column_eq hNeA fun i => by simp [hkkCore])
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
end Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond
end
end
section
noncomputable section
namespace Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond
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
  simpa [mvPolyAux_202, PolyBounds.sumAlgEquivEqCoeff] using key
/-- 由hQ推出BddDegA。 -/
theorem boundedDegreeMvPoly_12 {π ι : Type} {g : ℕ} {Q : MvPolynomial (π ⊕ ι) ℤ}
    (hQ : BddDegA g Q)
    (m : ι →₀ ℕ) : BddDegA g ((mvPolyAux_202 Q).coeff m) :=
  PolyBounds.boundedDegreeSumAlgEquiv (PolyBounds.boundedDegreeRename hQ _) m
/-- 改写后证明和式恒等式。 -/
theorem sumEq_39 {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] (T : Finset ι)
    (f : ι → F) (hf : ∀ l ∈ T, f l = 0) : ∑ l, f l = ∑ j : {i // i ∉ T}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f]
  simp [hf]
/-- 逐点定义kindAux。 -/
def kindAux {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} (β : κ → Fin (D + 1)) : κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (β j : ℕ)
/-- 逐点验证Function.Injective。 -/
theorem injectiveAux_65 {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} :
    Function.Injective (kindAux : (κ → Fin (D + 1)) → κ →₀ ℕ) := fun β β' h =>
  funext fun j => Fin.ext (by simpa [kindAux] using DFunLike.congr_fun h j)
/-- 以求和定义mvPolyAux_203。 -/
def mvPolyAux_203 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) :
    MvPolynomial κ F :=
  ∑ β, monomial (kindAux β) (a β)
/-- 改写后证明系数恒等式。 -/
theorem mvPolyEq_121 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F)
    (β : κ → Fin (D + 1)) : (mvPolyAux_203 a).coeff (kindAux β) = a β := by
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
  simp [mvPolyAux_203, aeval_monomial, Finsupp.prod_fintype, kindAux, Algebra.smul_def]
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
  set M : Matrix (ι → Fin (n + 1)) E F := Matrix.of fun m β => (ε β).coeff (kindAux m)
  have hkerAux : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fintype_fun_eq_card] using hcard)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerAux
  refine ⟨a, ha0, ?_⟩
  ext m
  rw [coeff_sum]
  refine (?_ : _ = (0 : F)).trans (by simp)
  by_cases hm : ∀ i, m i ≤ n
  · have hme : m = kindAux fun i => (⟨m i, Nat.lt_succ_of_le (hm i)⟩ : Fin (n + 1)) := by
      ext i; simp [kindAux]
    have := congrFun (LinearMap.mem_ker.1 ha) fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
    rw [hme]
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using this
  · simp only [not_forall, not_le] at hm
    obtain ⟨i, hi⟩ := hm
    exact Finset.sum_eq_zero fun β _ => by rw [coeff_smul, hε β m i hi, smul_zero]
end LiftCond_6
end Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.ComputableNumberFieldCond.RenameSubfield
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.CardLeIndep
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
    (z : Specialization K F)
  (T : Finset ι) (x : ι → F) (q : Ideal (MvPolynomial ι z.A)), q.IsPrime →
  Subfield.closure (z.A : Set K) = ⊤ → q ≤ RingHom.ker (eval₂Hom z.φ x) →
  (∀ f : MvPolynomial T z.A, rename Subtype.val f ∈ q → f = 0) →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : Specialization K' F), SubmonoidEtaleCoordinatesIsOpenData z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧
      (∀ r ∈ q, eval₂ ((algebraMap K K').comp z.A.subtype) x' r = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤
/-- 要求CharZeroPointCond。 -/
def ArithVariantsCond_16 : Prop := MvPolyAevalCond_20 → IsDomainMvPolyCond_2 → CharZeroPointCond_2 →
    TopologicalSpaceENNRealCond.CharZeroPointCond
end Arithmetic.VariantsCore.ComputableNumberFieldCond.RenameSubfield
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.ComputableNumberFieldCond.RenameSubfield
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
end Arithmetic.VariantsCore.ComputableNumberFieldCond.RenameSubfield
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.ComputableNumberFieldCond.RenameSubfield
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.CardLeIndep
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
  intro hdetAux hdownCore hlift K F π ι _ _ _ _ _ z p T ρ x hp hclos het
  classical
  let c : π → z.A := fun k => ⟨p k, hp k⟩
  let mvPolyAeval_75 : ι → MvPolynomial ι z.A := fun i => aeval (Sum.elim (fun k => C (c k)) X) (ρ i)
  have hvalAux : (fun k => C (z.φ (c k))) = fun k => (C ((z.val ∘ p) k) : MvPolynomial ι F) := by
    funext k
    simp [c, Specialization.val, hp k]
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
  have hjacCore : mvPolyAux_159 T mvPolyAeval_75 ∉ P := by
    intro h
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, ← hComapAlgebraMap, ← unfoldRingHomGt, hmapAux] at h
    exact hdetAux ι F F T _ x het h
  obtain ⟨q, hq, hqPCore, hNormEq_4, hLogLePow_13⟩ := hdownCore ι z.A T mvPolyAeval_75 P hPprime hmem hjacCore
  obtain ⟨K', _, _, x', z', hloc, hA, hx, hzeroA, hind, hadj⟩ := hlift K F ι z T x q hq hclos hqPCore hLogLePow_13
  refine ⟨K', inferInstance, inferInstance, x', z', hloc, hA, hx, fun i hi => ?_, hind, hadj⟩
  have h := hzeroA (mvPolyAeval_75 i) (hNormEq_4 i hi)
  rwa [evalEqAeval_8] at h
end Arithmetic.VariantsCore.ComputableNumberFieldCond.RenameSubfield
end
end
end

/- P.M60393 -/
section
section
noncomputable section
namespace Arithmetic.VariantsCore.ComputableNumberFieldCond.RenameSubfield
open MvPolynomial Arithmetic.V Arithmetic.V.CardLeIndep
namespace CharZeroPointCond_2
/-- 改写后证明IsLocalization.lift恒等式。 -/
theorem isLocalizationEq {R L E : Type*} [CommRing R] [CommRing L] [Field E] {M : Submonoid R}
    [Algebra R L]
    [IsLocalization M L] {f : R →+* E} (hf : ∀ s : M, IsUnit (f s)) (a : R) (s : M) :
    IsLocalization.lift hf (IsLocalization.mk' L a s) = f a / f s := by
  rw [IsLocalization.lift_mk', div_eq_mul_inv]
  congr 1
  simp [Units.val_inv_eq_inv_val, IsUnit.coe_liftRight]
variable {K F ι : Type} [Field K] [Field F] (z : Specialization K F) (x : ι → F)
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
private def rangePoint : Specialization E F where
  A := f.range
  φ := (Ideal.Quotient.lift (RingHom.ker f) g fun _ he => RingHom.mem_ker.mp (h he)).comp
    (RingHom.quotientKerEquivRange f).symm.toRingHom
include h in
/-- 在像中代入代表元，消去商映射。 -/
private theorem rangePoint_val (l : R) : (rangePoint f g h).val (f l) = g l := by
  have hm : f l ∈ (rangePoint f g h).A := ⟨l, rfl⟩
  simp only [Specialization.val, hm, ↓reduceDIte]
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
    ∃ v : Specialization E F, SubmonoidEtaleCoordinatesIsOpenData v ∧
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
  intro K F ι _ _ _ _ _ z T x q hq hK hqPCore hT
  have := hq
  have := isFractionRingField z hK
  have hC := injectiveAux_75 hT
  let _ : Algebra K (FractionRing (MvPolynomial ι z.A ⧸ q)) := (toOverFunctionField z q hC).toAlgebra
  have htRank : ∀ r, eval₂ ((algebraMap K (FractionRing (MvPolynomial ι z.A ⧸ q))).comp z.A.subtype)
      (fun i => mvPolyFractionRing_3 z q (X i)) r = mvPolyFractionRing_3 z q r := evalEq_131 z q hC
  obtain ⟨v, hloc, hv⟩ := liftToLocalPoint (R := MvPolynomial ι z.A)
    (E := FractionRing (MvPolynomial ι z.A ⧸ q)) (mvPolyFractionRing_3 z q) (eval₂Hom z.φ x)
    (fun r h => RingHom.mem_ker.mp (hqPCore ((iffIdealQuotient z q r).mp h)))
  refine ⟨FractionRing (MvPolynomial ι z.A ⧸ q), inferInstance, (toOverFunctionField z q hC).toAlgebra,
    fun i => mvPolyFractionRing_3 z q (X i), v, hloc, fun f hf => ?_, fun i => ?_,
    fun r hr => by rw [htRank, iffIdealQuotient]; exact hr, ?_, ?_⟩
  · have e : algebraMap K _ f = mvPolyFractionRing_3 z q (C ⟨f, hf⟩) :=
      isFractionRingLiftAlgebraMapEq z q hC ⟨f, hf⟩
    rw [e]
    simpa [Specialization.val, hf] using hv (C ⟨f, hf⟩)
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
end Arithmetic.VariantsCore.ComputableNumberFieldCond.RenameSubfield
end
end
end

/- P.M26178 -/
/- 为消元与特化选取一致的次数界。 -/
section
section
noncomputable section
namespace Arithmetic.VariantsCore.ComputableNumberFieldCond.RenameSubfield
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
end Arithmetic.VariantsCore.ComputableNumberFieldCond.RenameSubfield
end
end
end

/- P.M97749 -/
/- 为消元与特化选取一致的次数界。 -/
section
section
noncomputable section
namespace Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond
open Arithmetic.VariantsCore.ComputableNumberFieldCond.RenameSubfield
/-- 由hdownHlift推出CharZeroPointCond。 -/
theorem hdownHliftIdealSpan : CharZeroPointCond :=
  hdownHlift matrixAeval_3 idealSpan_8 injectiveFractionRing
end Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond
end
end
end

/- P.M57204 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
open APF NumberField Module Arithmetic.V Arithmetic.submoduleMatrix.RationalPointAux modularCard
/-- 逐点定义该量。 -/
private def mixedEmbeddingMixedSpace {F : Type} [Field F] [NumberField F] (g : InfinitePlace F → ℝ) :
    mixedEmbedding.mixedSpace F :=
  (fun w => g w.1, fun w => (g w.1 : ℂ))
/-- 改写后证明normAtPlace恒等式。 -/
private lemma mixedEmbeddingEq_2 {F : Type} [Field F] [NumberField F] (g : InfinitePlace F → ℝ)
    (w : InfinitePlace F) : mixedEmbedding.normAtPlace w (mixedEmbeddingMixedSpace g) = |g w| := by
  rcases w.isReal_or_isComplex with hw | hw
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hw]
    simp [mixedEmbeddingMixedSpace, Real.norm_eq_abs]
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex hw]
    simp [mixedEmbeddingMixedSpace]
/-- 由线性关系推出所需的u存在。 -/
private lemma genEqEval (hI : NumberFieldFractionalIdealCond_2) {F : Type} [Field F] [NumberField F]
    (g : InfinitePlace F → ℝ) :
    ∃ u : 𝓞 F, ∀ w : InfinitePlace F,
      w (u : F) ≤ |g w| + finrankExp F ∧ |g w| - finrankExp F ≤ w (u : F) := by
  obtain ⟨u, hu, aevalAux_80⟩ := hI F 1 (fun _ => 1) one_ne_zero (fun _ => one_pos) (by simp)
      (mixedEmbeddingMixedSpace g)
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hu
  refine ⟨a, fun w => ?_⟩
  have h := aevalAux_80 w
  rw [mul_one] at h
  have hE : mixedEmbedding.normAtPlace w (mixedEmbedding F (algebraMap (𝓞 F) F a)) = w (a : F) :=
    mixedEmbedding.normAtPlace_apply w _
  have hP := mixedEmbeddingEq_2 g w
  have h1 := mixedEmbedding.normAtPlace_add_le w (mixedEmbeddingMixedSpace g)
    (-(mixedEmbeddingMixedSpace g - mixedEmbedding F (algebraMap (𝓞 F) F a)))
  have h2 := mixedEmbedding.normAtPlace_add_le w (mixedEmbedding F (algebraMap (𝓞 F) F a))
    (mixedEmbeddingMixedSpace g - mixedEmbedding F (algebraMap (𝓞 F) F a))
  rw [mixedEmbedding.normAtPlace_neg, ← sub_eq_add_neg, sub_sub_cancel] at h1
  rw [add_sub_cancel] at h2
  change _ = w (algebraMap (𝓞 F) F a) at hE
  constructor <;> linarith
/-- 改写后证明共轭绝对值的上界。 -/
private lemma houseLeR_2 {F : Type} [Field F] [NumberField F] {x : F} {B : ℝ}
    (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun τ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _
/-- 由多项式不等式推出对数的上界。 -/
private lemma logLeMul_13 {F : Type} [Field F] [NumberField F] (n : ℕ) :
    Real.log (1 + (n + 1) * finrankExp F) ≤ (n + 2) * cfAux_2 F := by
  have hL : 0 ≤ logRootDiscriminant F := by
    unfold logRootDiscriminant
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hLdNonneg : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hμ : 2 ≤ finrankExp F := by
    unfold finrankExp
    have := Real.one_le_exp hL
    nlinarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmono : Real.log (1 + (n + 1) * finrankExp F) ≤ Real.log (finrankExp F * (n + 3 / 2)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hsplit : Real.log (finrankExp F * (n + 3 / 2))
      = Real.log 2 + 2 * Real.log (finrank ℚ F) + logRootDiscriminant F + Real.log (n + 3 / 2) := by
    unfold finrankExp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
    push_cast
    ring
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h3 : Real.log (n + 3 / 2) ≤ n + 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n + 3 / 2)
    linarith
  unfold cfAux_2
  have hprodA : 0 ≤ Real.log (finrank ℚ F) * logRootDiscriminant F := mul_nonneg hLdNonneg hL
  nlinarith
/-- 分情形证明该结论。 -/
theorem isEmptyIsEmptyElim : ArithAllDegreesFormCond_70 := by
  classical
  intro hI F _ _ φ _ x
  by_cases hφ : IsEmpty φ
  · exact ⟨0, fun f => isEmptyElim f, fun _ f => isEmptyElim f⟩
  rw [not_isEmpty_iff] at hφ
  set μ := finrankExp F
  set n : ℕ := Fintype.card φ
  have hμ : 0 ≤ μ := by unfold μ finrankExp; positivity
  have hn1 : 1 ≤ n := Fintype.card_pos
  set T : ℝ := 1 + n * μ
  have hT : 0 ≤ T := by positivity
  have hmax : ∀ w : InfinitePlace F, ∃ c, ∀ f, w (x f) ≤ w (x c) := fun w => by
    obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun f => w (x f)) Finset.univ_nonempty
    exact ⟨c, fun f => hc f (Finset.mem_univ f)⟩
  choose c hc using hmax
  have valuationAlgebraMap_5 : ∀ f : φ, ∃ u : 𝓞 F, ∀ w : InfinitePlace F,
      w (u : F) ≤ |if c w = f then T else 0| + μ ∧ |if c w = f then T else 0| - μ ≤ w (u : F) :=
    fun f => genEqEval hI (fun w => if c w = f then T else 0)
  choose y hy using valuationAlgebraMap_5
  refine ⟨y, fun f => ?_, fun w f => ?_⟩
  · have hle : ∀ w : InfinitePlace F, w (y f : F) ≤ 1 + (n + 1) * μ := fun w => by
      have := (hy f w).1
      split_ifs at this <;> simp [abs_of_nonneg hT] at this <;> nlinarith
    exact (Real.log_le_log (lt_max_of_lt_left one_pos)
      (max_le (by nlinarith) (houseLeR_2 hle))).trans (logLeMul_13 n)
  · set M := w (x (c w))
    have hM : 0 ≤ M := AbsoluteValue.nonneg _ _
    have hbig : T - μ ≤ w (y (c w) : F) := by
      have := (hy (c w) w).2
      simpa [abs_of_nonneg hT] using this
    have finsuppSingle_53 : ∀ f' ∈ Finset.univ.erase (c w), w ((y f' : F) * x f') ≤ μ * M := fun f' hf' => by
      have hNeA : c w ≠ f' := fun h => (Finset.ne_of_mem_erase hf') h.symm
      have := (hy f' w).1
      simp only [hNeA, ↓reduceIte, abs_zero, zero_add] at this
      rw [map_mul]
      exact mul_le_mul this (hc w f') (AbsoluteValue.nonneg _ _) hμ
    have hsum : w (∑ f' ∈ Finset.univ.erase (c w), (y f' : F) * x f') ≤
        ((n : ℝ) - 1) * (μ * M) := by
      refine (AbsoluteValue.sum_le _ _ _).trans ((Finset.sum_le_sum finsuppSingle_53).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ,
        Nat.cast_sub hn1, Nat.cast_one]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (c w))]
    have htriAux := AbsoluteValue.add_le w.1
        ((y (c w) : F) * x (c w) + ∑ f' ∈ Finset.univ.erase (c w), (y f' : F) * x f')
      (-∑ f' ∈ Finset.univ.erase (c w), (y f' : F) * x f')
    rw [add_neg_cancel_right, AbsoluteValue.map_neg, map_mul] at htriAux
    change w (y (c w) : F) * M ≤ w _ + w _ at htriAux
    have := hc w f
    nlinarith
end Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
end
end

/- P.M78471 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace PrimeNeZeroCond_4
open ResGeo IioEqUniv SuppIsDns
variable {p m : ℕ}
/-- 用外延性验证交恒等式。 -/
theorem subgroupZModEqLow (l : ℕ) : (hyp (1 : stabPow p m) l ⊓ APF.PPM.low p m (l + 1) : sr5 p m) = APF.PPM.low p m l := by
  ext v
  simp only [Submodule.mem_inf, SupportedFrange.sgModIff2, APF.PPM.low, Finsupp.mem_supported',
      Set.mem_Iio, not_lt]
  constructor
  · rintro ⟨h₁, h₂⟩ x hx
    rcases hx.eq_or_lt with rfl | hx
    · exact h₁
    · exact h₂ x hx
  · intro h
    exact ⟨h l le_rfl, fun x hx => h x (Nat.le_of_succ_le hx)⟩
/-- 由整数约束推出属于hyp。 -/
theorem smSr2 {l k : ℕ} (hk : l + 1 ≤ k) : (bVec k : VecPow p m) ∈ hyp (1 : stabPow p m) l := by
  rw [SupportedFrange.sgModIff2]
  simp [Finsupp.single_apply]
  omega
end PrimeNeZeroCond_4
open ResGeo IioEqUniv SuppIsDns PrimeNeZeroCond_4 in
/-- 改写后证明PrimeNeZeroCond_4。 -/
theorem lamSubmSubfield : PrimeNeZeroCond_4 := by
  intro p _ _ W _ D S U lam m ι l _ _ ok
  set E := isHomE ι (bVec l : VecPow p m)
  set I₀ := coordIndices (p ^ (m + 1)) ι l
  set B := boxSum (Finset.range l) fun k => S.co (gam U) lam (m + 1) (isHomE ι (bVec k : VecPow p m))
  have hConeLamEq := coneLam S ok.pf (smSF (ι := ι) (m := m) l) lam
  have hSmEqSmul : DependsOn E ({elimBind p m ι l} : Finset MAI) :=
      dependsSF (Finset.mem_singleton_self _)
  have addBound_13 := matSpan2 (fun k => coneLam S ok.pf (smSF (ι := ι) (m := m) k) lam) l
  have hValRingEqRangeStep := smMatSz (ι := ι) S ok.pf (le_refl (APF.PPM.low p m l))
  have union : coordIndices (p ^ (m + 1)) ι (l + 1) = {elimBind p m ι l} ∪ I₀ := by
    rw [rangeImE, Finset.union_comm]
    simp [imInj]
    rfl
  have disjointSpan : Disjoint ({elimBind p m ι l} : Finset MAI) I₀ := by
    simpa [imInj] using (disjointIm (ι := ι) (p ^ (m + 1)) l).symm
  have hUnionEqCoeSubset : I₀ ⊆ coordIndices (p ^ (m + 1)) ι (l + 1) := union ▸ Finset.subset_union_right
  have hInfLeRightEq := (hValRingEqRangeStep.renamingZ (dependsSz _)).mono hUnionEqCoeSubset
  have hAddBoundEq_2 := (addBound_13.2.renamingZ (dependsSz _)).mono hUnionEqCoeSubset
  have hLtSuccSelfEq := (smMatSz2 (Nat.lt_succ_self l) hConeLamEq.2).renamingZ (dependsSz _)
  have hSubmMatrixEq_8 := (smMat3 (W := W) ⟨_, dependsSz I₀⟩).renamingZ (dependsSz I₀) |>.mono hUnionEqCoeSubset
  have swap := (dist2 (indepSF (ι := ι) (m := m) l) matH3 hConeLamEq.1
      (by rw [xIdL]; exact hConeLamEq.1)
    ((smMatCl _).1.zero) hConeLamEq.2 hValRingEqRangeStep addBound_13.2).2.2
  rw [xIdL, xIdL] at swap
  have range : (Finset.range (l + 1)).erase l = Finset.range l := by
    rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
  have eq : S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) l) =
      (APF.RMA.box (S.co (gam U) lam (m + 1) E) (lam • negFil W {elimBind p m ι l})) := by
    rw [S.lamEqVec2 ok (d := l + 1) fun k hk => smSr2 hk, subgroupZModEqLow, PrSys.spanRange6,
      S.spanEqLam ok (Nat.lt_succ_self l), range,
      elimStepEq hInfLeRightEq ((clA _).1.box _ hLtSuccSelfEq _ hAddBoundEq_2), swap, wittEqLam S ok.pf ok.le l,
      ← elimStepEq hLtSuccSelfEq ((clA _).1.smul lam _ hSubmMatrixEq_8), ← boxE, unionE disjointSpan, ← union]
  refine ⟨eq, ?_⟩
  rw [eq]
  exact (clA _).1.box _ (hConeLamEq.2.renamingZ hSmEqSmul) _
      ((clA _).1.smul lam _ (UnionSdiff.leTopMat _))
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {D : DigMod W}
/-- 汇集Ω、X等数据。 -/
structure LamSubfieldGamLamData (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) where
  Ω : FMS.{0} (PFC p)
  X : SFModules m Ω (wtInner p (gam U) (gam U))
  φ : Ω.toSMS.Hom W.M.toSMS
  hφ : FMS.SubAppH φ
  val : ∀ N, ModulesH N → isHomA hφ (X.ζ N) = S.wittLow (gam U) lam (Function.Embedding.refl ℕ) N
  Λ : LineRealZMODCondIntRuleData X
/-- 逐点定义matA57。 -/
def matA57 (A : Type) [Fintype A] : A ↪ ℕ :=
  (Fintype.equivFin A).toEmbedding.trans
      ⟨fun k => k.val + 1, fun _ _ h => Fin.ext (Nat.succ_injective h)⟩
/-- 以求和定义finsuppSingle_7。 -/
def finsuppSingle_7 {A : Type} [Fintype A] (r : A → WittField p) : IsUnitRealZMODCondCarrier p :=
  ∑ k, Finsupp.single (matA57 A k) (r k)
open Classical in
/-- 按条件分段定义act4。 -/
def act4 {A : Type} [Fintype A] (m : ℕ) (Z : A → MSS → ZMod (p ^ (m + 1))) : APF.Ultralimits.sgEquiv :=
  if h : ∃ g : APF.Ultralimits.sgEquiv, ∀ k, moveVar g (isHomE (Function.Embedding.refl ℕ) (bVec (matA57 A k) : VecPow p m)) =
      Z k then h.choose else 1
/-- 逐点定义actSpan。 -/
def actSpan {S : PrSys D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : LamSubfieldGamLamData S U lam m) :
    SubmZModCarrier W (m + 1) :=
  fun {_ _} _ _ Z w a => act4 m Z • ResGeo.boxSum Finset.univ fun α =>
      ResGeo.boxSum Finset.univ fun j : Fin (m + 1) =>
    a (α, j) • isHomA R.hφ (R.Λ.line (finsuppSingle_7 (w α)) ((j : ℕ) + 1))
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 要求PrimeNeZeroCond_3。 -/
def LamCond_7 : Prop := (PrimeSubfieldCond_6 fun X => Nonempty (LineRealZMODCondIntRuleData X)) →
  PrimeNeZeroCond_3 fun S U lam m => Nonempty (LamSubfieldGamLamData S U lam m)
/-- 要求moveVar恒等式。 -/
def PrimeNeZeroCond_11 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (m : ℕ) {A : Type} [Fintype A]
    [DecidableEq A]
  (Z : A → MSS → ZMod (p ^ (m + 1))), LocU (fun ω α => Z α ω) →
    ∀ k, moveVar (act4 m Z) (isHomE (Function.Embedding.refl ℕ) (bVec (matA57 A k) : VecPow p m)) = Z k
/-- 要求h'恒等式。 -/
def LamSubgroupEquivCond : Prop := PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m =>
  ∀ (R : LamSubfieldGamLamData S U lam m) (h h' : sgEquiv) (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) (j : ℕ), v 0 = 0 →
      v.IsUnitRealZMODCondCond → j ≤ m + 1 →
    g.1 (bVec 0) = bVec 0 → valStrictBd g (hyp 1 0) = hyp 1 0 →
    (∀ l, v l ≠ 0 → moveVar h' (isHomE (Function.Embedding.refl ℕ) (bVec l : VecPow p m)) =
      moveVar h (isHomE (Function.Embedding.refl ℕ) (g.1 (bVec l)))) →
    h' • isHomA R.hφ (R.Λ.line v j) = h • isHomA R.hφ (R.Λ.line (sumMvPoly g v) j)
/-- 要求LamSubgroupEquivCond。 -/
def ArithAllDegreesFormCond_34 : Prop := LamSubfieldCond → LamSubgroupEquivCond
/-- 要求所需的g存在。 -/
def PrimeSubmCond_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) {A A' : Type} [Fintype A] [DecidableEq A]
    [Fintype A']
  [DecidableEq A'] (Z : A' → MSS → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ), LocU (fun ω α => Z α ω) →
    LocU (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) →
    ∃ g : stabPow p m, g.1 (bVec 0) = bVec 0 ∧ valStrictBd g (hyp 1 0) = hyp 1 0 ∧
      ∀ k, g.1 (bVec (matA57 A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (bVec (matA57 A' β) : VecPow p m)
/-- 要求幂恒等式。 -/
def SubmZModCond_16 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U _ m =>
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ (m + 1))) a (α γ : σ) (i : ℕ)
    (χ : ZMod (p ^ (m + 1))), α ≠ γ → LocU (fun ω α => E α ω) →
    (∀ k, subMemL (fun j => a (α, j)) (k + i) ≤ subMemL (fun j => a (γ, j)) k) →
    S.gramEqDet (gam U) (m + 1) (Function.update E α fun ω =>
        E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) a =
      S.gramEqDet (gam U) (m + 1) E a
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 要求actSpan恒等式。 -/
def LamSubmCond_10 : Prop := PrimeNeZeroCond_11 → PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m => ∀ R :
    LamSubfieldGamLamData S U lam m,
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ (m + 1))) a,
      LocU (fun ω α => E α ω) →
    actSpan R E 1 a = S.gramEqDet (gam U) (m + 1) E a
/-- 要求actSpan恒等式。 -/
def LamSubmCond_7 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ (m + 1)))
    (w w' : Matrix σ A (WittField p)) a, LocU (fun ω α => Z α ω) → OrthonormalCond w →
    (∀ α l, (p : WittField p) ^ (m + 1) ∣ w α l - w' α l) → actSpan R Z w a = actSpan R Z w' a
/-- 要求actSpan恒等式。 -/
def LamSubmCond_3 : Prop := PrimeNeZeroCond_11 → LamSubgroupEquivCond → PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m => ∀ R :
    LamSubfieldGamLamData S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ (m + 1)))
      (w : Matrix σ A (WittField p)) a
    (g : sgEquiv), LocU (fun ω α => Z α ω) → OrthonormalCond w → g • actSpan R Z w a =
        actSpan R (fun α => moveVar g (Z α)) w a
/-- 要求和式恒等式。 -/
def LamSubmCond_8 : Prop := PrimeNeZeroCond_11 → LamSubgroupEquivCond → PrimeSubmCond_3 →
    PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m =>
  ∀ R : LamSubfieldGamLamData S U lam m, ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A']
      [DecidableEq A'] [Fintype σ]
    (Z : A' → MSS → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ) (w : Matrix σ A (WittField p)) a,
        LocU (fun ω α => Z α ω) →
    LocU (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) → OrthonormalCond w →
    actSpan R (fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) w a =
      actSpan R Z (w * L.map (Int.cast : ℤ → WittField p)) a
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {D : DigMod W}
/-- 由MatMod.map构造factorialMatrixMatrix。 -/
def factorialMatrixMatrix {S : PrSys D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : LamSubfieldGamLamData S U lam m) (h : APF.Ultralimits.sgEquiv)
    (g : stabPow p m) (a : ℕ) :
    MatMod W.M :=
  MatMod.map (R.hφ.comp (W.rank_act h)) (MatMod.map (R.X.act.coneStep g) (R.X.nlA a))
/-- 要求matA57。 -/
def LamSubmCond_6 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ (m + 1))) (h : APF.Ultralimits.sgEquiv) (g : stabPow p m)
      (l : A),
    LocU (fun ω α => Z α ω) → g.1 (bVec 0) = bVec 0 → valStrictBd g (hyp 1 0) = hyp 1 0 →
    (∀ k, moveVar h (isHomE (Function.Embedding.refl ℕ) (g.1 (bVec (matA57 A k)))) = Z k) →
    ∀ a, (factorialMatrixMatrix R h g (matA57 A l)).DifferentiableIcc (S.gramEqDet (gam U) (m + 1) Z a)
/-- 要求AtTopCond_2。 -/
def LamSubmCond_4 : Prop := PrimeNeZeroCond_11 → LamSubgroupEquivCond → PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m => ∀ R :
    LamSubfieldGamLamData S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ (m + 1))) (h : APF.Ultralimits.sgEquiv) (g : stabPow p m)
      (l : A),
    LocU (fun ω α => Z α ω) → g.1 (bVec 0) = bVec 0 → valStrictBd g (hyp 1 0) = hyp 1 0 →
    (∀ k, moveVar h (isHomE (Function.Embedding.refl ℕ) (g.1 (bVec (matA57 A k)))) = Z k) →
    ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (WittField p)) a (t : (PFC p)ˣ), OrthonormalCond w →
      AtTopCond_2 p (fun D => sgSub ((factorialMatrixMatrix R h g (matA57 A l)).tor p D (adjoinRoot D t)) • actSpan
          R Z w a)
        (actSpan R Z (matrixAux_90 l t w) a)
/-- 要求所需的V存在。 -/
def LamSubmCond_5 : Prop := PrimeNeZeroCond_11 → LamSubgroupEquivCond → LamSubmCond_6 → LamSubmCond_4 → PrimeNeZeroCond_4 → PrimeNeZeroCond_7 →
  PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (Z Z' : A → MSS → ZMod (p ^ (m + 1))),
    LocU (fun ω α => Z α ω) → LocU (fun ω α => Z' α ω) → ∃ V : B → MSS → ZMod (p ^ (m + 1)),
      LocU (fun ω α => Sum.elim Z V α ω) ∧ LocU (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, MatrixSubfieldCond (S.gramEqDet (gam U) (m + 1)) (actSpan R) (Sum.elim Z V) (.inr b) N ∧
        MatrixSubfieldCond (S.gramEqDet (gam U) (m + 1)) (actSpan R) (Sum.elim Z' V) (.inr b) N
/-- 要求所需的N存在。 -/
def LamZModCond : Prop := PrimeNeZeroCond_11 → LamSubgroupEquivCond → LamSubmCond_6 → LamSubmCond_4 → PrimeNeZeroCond_4 →
    PrimeNeZeroCond_7 →
  PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A)
      (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, MatrixSubfieldCond (S.gramEqDet (gam U) (m + 1)) (actSpan R)
        (Function.update (fun k => isHomE ι (bVec (i k) : VecPow p m)) l
            (isHomE ι (∑ k, c k • bVec (i k) : VecPow p m))) l N ∧
      N.up = S.wittLow (gam U) lam ι (eval2 (∑ k, c k • bVec (i k) : VecPow p m)) ∧
      N.degEv = S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) (i l))
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 由定义得LamCond_4。 -/
theorem linesLam (data : LamCond_7) (dataAux_12 : PrimeNeZeroCond_11) (move : ArithAllDegreesFormCond_34)
    (base : LamSubmCond_10)
    (congr : LamSubmCond_7) (zMod_5 : LamSubmCond_3) (names : PrimeSubmCond_3) (pull : LamSubmCond_8) (comapBdL : LamSubmCond_6)
    (dataAux_13 : LamSubmCond_4) (indepFunGt : LamSubmCond_5) (mvPDvdEval : SubmZModCond_16) (second : LamZModCond)
    (dataAux_14 : PrimeNeZeroCond_4)
    (maxE : PrimeNeZeroCond_7) : LamCond_4 := by
  intro _ suppAlg lines p _ _ W _ D S U lam m hU hI ok
  have hCardEqBy_5 : LamSubgroupEquivCond := move suppAlg
  obtain ⟨R⟩ := data lines p W D S U lam m hU hI ok
  refine ⟨actSpan R, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro σ _ _ E a hE
    exact base dataAux_12 p W D S U lam m hU hI ok R E a hE
  · intro A A' σ _ _ _ _ _ Z L w a hZImpl hLogDerivIdealSheafIterateLePow hw
    exact pull dataAux_12 hCardEqBy_5 names p W D S U lam m hU hI ok R Z L w a hZImpl hLogDerivIdealSheafIterateLePow hw
  · intro A σ _ _ _ Z w a g hZImpl hw
    exact zMod_5 dataAux_12 hCardEqBy_5 p W D S U lam m hU hI ok R Z w a g hZImpl hw
  · intro A σ _ _ _ Z w w' a hZImpl hw hc
    exact congr p W D S U lam m hU hI ok R Z w w' a hZImpl hw hc
  · intro A _ _ Z l hZImpl
    have e0 : (1 : stabPow p m).1 (bVec 0) = bVec 0 := rfl
    have e1 : valStrictBd (1 : stabPow p m) (hyp 1 0) = hyp 1 0 := Submodule.map_id _
    have spec : ∀ k, moveVar (act4 m Z) (isHomE (Function.Embedding.refl ℕ)
        ((1 : stabPow p m).1 (bVec (matA57 A k)))) = Z k :=
      dataAux_12 p m Z hZImpl
    exact ⟨_, comapBdL p W D S U lam m hU hI ok R Z _ 1 l hZImpl e0 e1 spec,
      dataAux_13 dataAux_12 hCardEqBy_5 p W D S U lam m hU hI ok R Z _ 1 l hZImpl e0 e1 spec⟩
  · intro A B _ _ _ _ Z Z' hZImpl hZ'
    exact indepFunGt dataAux_12 hCardEqBy_5 comapBdL dataAux_13 dataAux_14 maxE p W D S U lam m hU hI ok R Z Z' hZImpl hZ'
  · intro σ _ _ E a α γ i χ ne hE hl
    exact mvPDvdEval p W D S U lam m hU hI ok E a α γ i χ ne hE hl
  · intro ι A _ _ i l c hc
    exact second dataAux_12 hCardEqBy_5 comapBdL dataAux_13 dataAux_14 maxE p W D S U lam m hU hI ok R ι i l c hc
end Arithmetic.AllDegreesForm.FibreTransport
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm APF APF.PPM
/-- 由整数约束推出LamCond_7。 -/
theorem lamGamEq : LamCond_7 := by
  intro hL p _ _ W _ D S U lam m hU hI ok
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.gam4 hU hI ok m (Function.Embedding.refl ℕ)
  have hp : p ≠ 2 := by have := S.seven_le; omega
  obtain ⟨Λ⟩ := hL p m Ω _ X hp
  exact ⟨{ Ω := Ω, X := X, φ := φ, hφ := hφ, val := hX, Λ := Λ }⟩
end Arithmetic.AllDegreesForm.FibreTransport
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace ArithAllDegreesFormCond_34
/-- 由定义得乘积恒等式。 -/
theorem loc4 {Γ : Type} (a b : sgEquiv) (Z : MSS → Γ) : moveVar (a * b) Z = moveVar a (moveVar b Z) := by
  rfl
/-- 改写后证明moveVar恒等式。 -/
theorem eIdL {Γ : Type} (a : sgEquiv) (Z : MSS → Γ) : moveVar a⁻¹ (moveVar a Z) = Z := by
  rw [← loc4, inv_mul_cancel]
  rfl
end ArithAllDegreesFormCond_34
open ArithAllDegreesFormCond_34 in
/-- 改写后证明该结论。 -/
theorem lamKey : ArithAllDegreesFormCond_34 := by
  intro indepAux_39 p _ _ W _ D S U lam m hU hUI hok R h h' g v j hv0Aux hvu hj hg0 hgh hAevalEq_4
  have key := indepAux_39 hyPos p W D S U lam m hU hUI hok
      (Function.Embedding.refl ℕ) R.Ω _ R.X R.φ R.hφ R.Λ (h⁻¹ * h') g v j
    R.val hv0Aux hvu hj hg0 hgh (fun l hl => by rw [loc4, hAevalEq_4 l hl, eIdL])
  rw [← key, smul_smul, mul_inv_cancel_left]
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 改写后证明finsuppSingle_7恒等式。 -/
private theorem finsuppSingleEqMvPoly_2 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ]
    (α : σ) :
    finsuppSingle_7 ((1 : Matrix σ σ (WittField p)) α) = mvPolyAux_30 (bVec (matA57 σ α) : VecPow p m) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  unfold finsuppSingle_7 mvPolyAux_30
  rw [Finset.sum_eq_single α (fun k _ hk => by simp [Matrix.one_apply_ne' hk]) (by simp)]
  simp only [Matrix.one_apply_eq, bVec, Finsupp.mapRange_single, ZMod.val_one, Nat.cast_one]
/-- 化简后证明bVec为零。 -/
private theorem submSubfieldEqZero_4 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    (bVec (matA57 σ α) : VecPow p m) 0 = 0 := by
  simp [matA57]
/-- 化简后证明SgRk。 -/
private theorem submSubfieldMatrix {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    SgRk (bVec (matA57 σ α) : VecPow p m) :=
  isUnitOneLike (l := matA57 σ α) (by simp)
/-- 改写后证明S.wittLow恒等式。 -/
private theorem gam5 {p : ℕ} [Fact p.Prime] {W : ResGG p} {D : DigMod W} [W.IsDense]
    (S : PrSys D)
    {U : Set ℝ} {lam : ℝ≥0} (ok : SrLam p (gam U) lam) {m : ℕ} (g : APF.Ultralimits.sgEquiv) {a : VecPow p m}
    (ha : SgRk a) {i : ℕ}
    (hi : i ≤ m + 1) :
    g • S.wittLow (gam U) lam (Function.Embedding.refl ℕ) (isHomMap a i) =
      S.G (gam U) (m + 1) i (moveVar g (isHomE (Function.Embedding.refl ℕ) a)) := by
  rw [S.lamEqVec (smSingleton a i), S.wittEqAdd ok.pf ha hi, (S.eqvReflMat ok.pf hi).eqv g _ (lowDepends ha)]
/-- 改写后证明LamSubmCond_10。 -/
theorem lamUnfold : LamSubmCond_10 := by
  intro hC p _ _ W _ D S U lam m _ _ ok R σ _ _ E a hE
  unfold actSpan PrSys.gramEqDet
  rw [ResGeo.span2]
  refine ResGeo.spanE fun α _ => ?_
  rw [ResGeo.span2]
  refine ResGeo.spanE fun j _ => ?_
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  rw [smul_comm, finsuppSingleEqMvPoly_2 m, R.Λ.int _ _ (submSubfieldEqZero_4 m α) (submSubfieldMatrix m α) hj,
    R.val _ (.inl (smSingleton _ _)), gam5 S ok _ (submSubfieldMatrix m α) hj, hC p m E hE α]
end Arithmetic.AllDegreesForm.FibreTransport
end
end
end

/- P.M12490 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (VecPow stabPow bVec)
/-- 逐点验证PrimeNeZeroCond_11。 -/
theorem namesEmbedding : PrimeNeZeroCond_11 := by
  intro p _ _ m A _ _ Z hZImpl
  have names : ResGeo.LocU fun ω k =>
      isHomE (Function.Embedding.refl ℕ) (bVec (matA57 A k) : VecPow p m) ω :=
    ResGeo.RenamingSubset.coordGtLocGt (Function.Embedding.refl ℕ) (1 : stabPow p m) (matA57 A)
  obtain ⟨g, hg⟩ := ResGeo.conj' names.1 hZImpl.1
      (ResGeo.ExpDep.bothA names hZImpl)
  have ex : ∃ g : APF.Ultralimits.sgEquiv, ∀ k, moveVar g (isHomE (Function.Embedding.refl ℕ)
      (bVec (matA57 A k) : VecPow p m)) = Z k :=
    ⟨g, fun k => funext fun ω => congrFun (congrFun hg ω) k⟩
  intro k
  unfold act4
  simp only [ex, ↓reduceDIte]
  exact ex.choose_spec k
end Arithmetic.AllDegreesForm.FibreTransport
end
section
open scoped BigOperators
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF.ResGeo (stabGL LocU MSS stabPow bVec VecPow)
namespace PrimeSubmCond_3
variable {R : Type} [CommRing R] {A : Type} [Fintype A]
/-- 以求和定义isoLin。 -/
def isoLin (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  LinearMap.id + ∑ k, (f k).smulRight (a k)
/-- 化简后证明isoLin恒等式。 -/
theorem isoLinEqSum (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) :
    isoLin a f x = x + ∑ k, f k x • a k := by
  simp [isoLin]
/-- 化简后证明isoLin恒等式。 -/
theorem isoLinEq {a b : A → (ℕ →₀ R)} {f : A → Module.Dual R (ℕ →₀ R)}
    (h : ∀ j k, f j (b k) = 0)
    (x : ℕ →₀ R) : isoLin a f (isoLin b f x) = isoLin (a + b) f x := by
  simp only [isoLinEqSum, map_add, map_sum, map_smul, h, zero_smul, Finset.sum_const_zero,
      (add_zero), Pi.add_apply,
    smul_add, Finset.sum_add_distrib]
  abel
/-- 化简后证明isoLin恒等式。 -/
theorem isoLinEqX (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) : isoLin 0 f x = x := by
  simp [isoLinEqSum]
/-- 逐点定义mvPDvdEval。 -/
def mvPDvdEval (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0) :
    (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) :=
  LinearEquiv.ofLinearMap (isoLin a f) (isoLin (-a) f)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, isoLinEq (fun j k => by simp [h]), add_neg_cancel,
          isoLinEqX]; rfl)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, isoLinEq h, neg_add_cancel, isoLinEqX]; rfl)
/-- 逐点定义subgroupAux_66。 -/
def subgroupAux_66 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) : stabGL R :=
  ⟨mvPDvdEval a f h, hf.mono fun n hn => by simp [mvPDvdEval, isoLinEqSum, hn]⟩
/-- 由isoLinEqSum推出subgroupAux_66恒等式。 -/
theorem subgroupEqSum (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (x : ℕ →₀ R) :
    (subgroupAux_66 a f h hf).1 x = x + ∑ k, f k x • a k :=
  isoLinEqSum a f x
/-- 改写后证明subgroupAux_66恒等式。 -/
theorem subgroupEq_4 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (ha : ∀ k, a k 0 = 0) (x : ℕ →₀ R) :
    (subgroupAux_66 a f h hf).1 x 0 = x 0 := by
  rw [subgroupEqSum]
  simp [ha]
/-- 改写后证明所需的g存在。 -/
theorem finsuppE [DecidableEq A] (v : A → (ℕ →₀ R)) (ψ : A → Module.Dual R (ℕ →₀ R)) (c : A → ℕ)
    (hc : Function.Injective c) (hc0 : ∀ k, c k ≠ 0) (hv0Aux : ∀ k, v k 0 = 0)
    (finsuppSingle_54 : ∀ j, ψ j (Finsupp.single 0 1) = 0) (hvc : ∀ j k, v j (c k) = 0)
    (finsuppSingle_55 : ∀ j k, ψ j (Finsupp.single (c k) 1) = 0) (hd : ∀ j k, ψ j (v k) = if j = k then 1 else 0)
    (hfin : ∀ᶠ n in atTop, ∀ k, ψ k (Finsupp.single n 1) = 0) :
    ∃ g : stabGL R, (∀ x, g.1 x 0 = x 0) ∧ g.1 (Finsupp.single 0 1) = Finsupp.single 0 1 ∧
      ∀ k, g.1 (Finsupp.single (c k) 1) = v k := by
  let f : A → Module.Dual R (ℕ →₀ R) := fun k => Finsupp.lapply (c k)
  have h1 : ∀ j k, f j (v k) = 0 := fun j k => by simp [f, hvc]
  have hf1 : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0 :=
    eventually_all.2 fun k => (eventually_ne_atTop (c k)).mono fun n hn => by
      simp [f, Ne.symm hn]
  have h2 : ∀ j k, ψ j ((fun k => -Finsupp.single (c k) (1 : R)) k) = 0 := fun j k => by simp [finsuppSingle_55]
  let E₁ := subgroupAux_66 v f h1 hf1
  let E₂ := subgroupAux_66 (fun k => -Finsupp.single (c k) (1 : R)) ψ h2 hfin
  have hmul : ∀ x, (E₂ * E₁).1 x = E₂.1 (E₁.1 x) := fun x => rfl
  refine ⟨E₂ * E₁, fun x => ?_, ?_, fun k => ?_⟩
  · rw [hmul, subgroupEq_4 _ _ _ _ (fun k => by simp [hc0 k]),
      subgroupEq_4 _ _ _ _ hv0Aux]
  · rw [hmul, subgroupEqSum, subgroupEqSum]
    simp [f, finsuppSingle_54, hc0]
  · rw [hmul, subgroupEqSum, subgroupEqSum]
    simp [f, Finsupp.single_apply, hc.eq_iff, finsuppSingle_55, hd]
/-- 用反证法证明所需的ω存在。 -/
theorem cEq_10 {Γ : Type} [Fintype Γ] {E : MSS → Γ} (h : LocU E) (c : Γ) : ∃ ω,
    E ω = c := by
  by_contra hNeA
  push Not at hNeA
  have hs : {ω | E ω = c} = ∅ := Set.eq_empty_of_forall_notMem fun ω => hNeA ω
  have hpos : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨c⟩)
  have h2 := h.2 c
  simp only [APF.ResGeo.eventProb, hs, MeasureTheory.measureReal_empty] at h2
  exact one_div_ne_zero hpos.ne' h2.symm
/-- 由整数约束推出基数为正。 -/
theorem matrixPos_7 (A : Type) [Fintype A] (k : A) : 0 < matA57 A k ∧ matA57 A k ≤
    Fintype.card A := by
  have := (Fintype.equivFin A k).isLt
  change 0 < (Fintype.equivFin A k : ℕ) + 1 ∧ (Fintype.equivFin A k : ℕ) + 1 ≤ Fintype.card A
  omega
/-- 用反证法证明属于APF.PPM.hyp。 -/
theorem subgroupZModIff_3 {p m : ℕ} (x : VecPow p m) : x ∈ APF.PPM.hyp (1 : stabPow p m) 0 ↔ x 0 = 0 := by
  have : APF.PPM.hyp (1 : stabPow p m) 0 = Finsupp.supported _ _ ({0}ᶜ : Set ℕ) := by
    rw [Finsupp.supported_eq_span_single]
    rfl
  rw [this, Finsupp.mem_supported]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_compl_iff,
      Set.mem_singleton_iff]
  exact ⟨fun h => by_contra fun h0 => h 0 h0 rfl, fun h0 l hl hAlgNeZero => hl (hAlgNeZero ▸ h0)⟩
end PrimeSubmCond_3
/-- 分情形证明PrimeSubmCond_3。 -/
theorem zModCEq : PrimeSubmCond_3 := by
  intro p _ m A A' _ _ _ _ Z L _ hLogDerivIdealSheafIterateLePow
  classical
  have hy : ∀ j : A, ∃ y : A' → ZMod (p ^ (m + 1)),
      ∀ k, ∑ β, (L k β : ZMod (p ^ (m + 1))) * y β = if k = j then 1 else 0 := fun j => by
    obtain ⟨ω, hω⟩ := PrimeSubmCond_3.cEq_10 hLogDerivIdealSheafIterateLePow (fun k => if k = j then 1 else 0)
    exact ⟨fun β => Z β ω, fun k => congrFun hω k⟩
  choose y hy using hy
  let c : A → ℕ := fun k => matA57 A k + (Fintype.card A + Fintype.card A')
  have hc : Function.Injective c := fun a b h => (matA57 A).injective (by simpa [c] using h)
  have hA := PrimeSubmCond_3.matrixPos_7 A
  have hA' := PrimeSubmCond_3.matrixPos_7 A'
  have hCNotMemAdjoin : ∀ j k, matA57 A j ≠ c k := fun j k => by
    obtain ⟨-, h⟩ := hA j; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  have hMatrixNeHA : ∀ β k, matA57 A' β ≠ c k := fun β k => by
    obtain ⟨-, h⟩ := hA' β; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  obtain ⟨S, hS0, hSe, hS⟩ := PrimeSubmCond_3.finsuppE (R := ZMod (p ^ (m + 1)))
    (fun k => Finsupp.single (matA57 A k) 1) (fun j => Finsupp.lapply (matA57 A j)) c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => by simp [(hA k).1.ne'])
    (fun j => by simp [(hA j).1.ne]) (fun j k => by simp [hCNotMemAdjoin j k])
        (fun j k => by simp [Ne.symm (hCNotMemAdjoin j k)])
    (fun j k => by simp [Finsupp.single_apply, (matA57 A).injective.eq_iff, eq_comm])
    ((eventually_gt_atTop (Fintype.card A)).mono fun n hn k => by
      obtain ⟨-, h⟩ := hA k; simp [Finsupp.single_apply]; omega)
  let v : A → (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun k => ∑ β, (L k β : ZMod (p ^ (m + 1))) • Finsupp.single (matA57 A' β) 1
  let ψ : A → Module.Dual (ZMod (p ^ (m + 1))) (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun j => ∑ β, y j β • Finsupp.lapply (matA57 A' β)
  have hvAux : ∀ k l, (∀ β, matA57 A' β ≠ l) → v k l = 0 := fun k l hl => by
    simp [v, hl]
  have hψ : ∀ j x, ψ j x = ∑ β, y j β * x (matA57 A' β) := fun j x => by simp [ψ]
  have submZMod_125 : ∀ k β, v k (matA57 A' β) = L k β := fun k β => by
    simp [v, Finsupp.single_apply, (matA57 A').injective.eq_iff]
  have hMatrixNeHA_2 : ∀ β, matA57 A' β ≠ 0 := fun β => (hA' β).1.ne'
  obtain ⟨T, hT0Aux, hTe, hT⟩ := PrimeSubmCond_3.finsuppE v ψ c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => hvAux k 0 hMatrixNeHA_2)
    (fun j => by simp [hψ, hMatrixNeHA_2])
    (fun j k => hvAux j _ fun β => hMatrixNeHA β k)
    (fun j k => by simp [hψ, fun β => Ne.symm (hMatrixNeHA β k)])
    (fun j k => by
      rw [hψ]
      simp only [submZMod_125, mul_comm (y j _)]
      rw [hy j k]
      by_cases h : j = k
      · subst h; simp
      · simp [h, Ne.symm h])
    ((eventually_gt_atTop (Fintype.card A')).mono fun n hn k => by
      have : ∀ β, n ≠ matA57 A' β := fun β => by obtain ⟨-, h⟩ := hA' β; omega
      simp [hψ, this])
  have isInt185 : ∀ k, S.1.symm (Finsupp.single (matA57 A k) 1) = Finsupp.single (c k) 1 := fun k =>
    (LinearEquiv.symm_apply_eq _).2 (hS k).symm
  have hInvNonnegEq : ∀ x, S.1.symm x 0 = x 0 := fun x => by
    conv_rhs => rw [← LinearEquiv.apply_symm_apply S.1 x]
    exact (hS0 _).symm
  have hg : ∀ x, (T * S⁻¹).1 x = T.1 (S.1.symm x) := fun x => rfl
  have hg0 : ∀ x, (T * S⁻¹).1 x 0 = x 0 := fun x => by rw [hg, hT0Aux, hInvNonnegEq]
  refine ⟨T * S⁻¹, ?_, ?_, fun k => ?_⟩
  · refine (hg _).trans ?_
    rw [(LinearEquiv.symm_apply_eq _).2 hSe.symm, hTe]
  · ext x
    simp only [APF.PPM.valStrictBd, Submodule.mem_map, PrimeSubmCond_3.subgroupZModIff_3]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hg0 z).trans hz
    · intro hx
      refine ⟨(T * S⁻¹).1.symm x, ?_, LinearEquiv.apply_symm_apply (T * S⁻¹).1 x⟩
      rw [← hg0, LinearEquiv.apply_symm_apply]
      exact hx
  · refine (hg _).trans ?_
    rw [isInt185, hT]
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM APF.ResGeo
namespace SubmZModCond_16
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {D : DigMod W} (S : PrSys D)
  {γ : ℝ → ℝ≥0} {n : ℕ}
/-- 由h₁推出APF.RMA.box恒等式。 -/
theorem shiftElimEq {E E' : MSS → ZMod (p ^ n)} (hE : LocU (pairV E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.rangeEqTop n E) x) (hx' : Cone (S.rangeEqTop n E) x') (hy : Cone (S.rangeEqTop n E') y)
    (hy' : Cone (S.rangeEqTop n E') y') : (APF.RMA.box (((APF.RMA.box (x) (x')))) (((APF.RMA.box (y) (y'))))) = (APF.RMA.box (((APF.RMA.box (x) (y)))) (((APF.RMA.box (x') (y'))))) := by
  obtain ⟨h₁, h₂, ind⟩ := indepIff.1 hE
  have sub := (S.coneMat h₁).2
  have sub' := (S.coneMat h₂).2
  exact (dist2 ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm
/-- 改写后证明IsDnsHj.LeShift。 -/
theorem addBd27 (hγ : WinWt p γ) {κ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : IsDnsHj.LeShift κ (S.evNIdl γ n a) (S.evNIdl γ n b))
    (s' : IsDnsHj.LeShift κ (S.evNIdl γ n a') (S.evNIdl γ n b')) :
    IsDnsHj.LeShift κ (S.evNIdl γ n (a + a')) (S.evNIdl γ n (b + b')) := fun E E' hE => by
  have hEImpl := IsDnsHj.addGt4 hE κ
  obtain ⟨h₁, h₂, -⟩ := indepIff.1 hE
  have h₃ := (indepIff.1 hEImpl).1
  have m := fun {E : MSS → ZMod (p ^ n)} (hE : LocU E) => S.cone12 hγ hE
  rw [S.add119 hγ h₃, S.add119 hγ h₁, S.add119 hγ h₂,
      shiftElimEq S hEImpl (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    shiftElimEq S hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]
/-- 由整数约束推出IsDnsHj.LeShift。 -/
theorem submZMod_87 (hγ : WinWt p γ) (i : ℕ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0}
    (hab : ∀ k, subMemL a (k + i) ≤ subMemL b k) :
    IsDnsHj.LeShift ((p : ZMod (p ^ n)) ^ i * χ) (S.evNIdl γ n a) (S.evNIdl γ n b) := by
  have single : ∀ (j : Fin n) t E, LocU E →
      S.evNIdl γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E =
          t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.add106 hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine IsDnsHj.szInd (ι := Unit) i
    (P := fun A B => IsDnsHj.LeShift ((p : ZMod (p ^ n)) ^ i * χ) (S.evNIdl γ n fun k => A ((), k))
      (S.evNIdl γ n fun k => B ((), k)))
    (fun A B A' B' s s' => addBd27 S hγ s s') (fun B E E' _ => ?_) (fun _ j t hj => ?_)
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ k => hab k
  · exact congrArg (fun x => APF.RMA.box x _) ((S.valEqZero95 γ _).trans (S.valEqZero95 γ _).symm)
  · have gen := (S.smZMod25 hγ j.2 (Nat.zero_le n) (by omega : (j : ℕ) + 1 ≤ 0 + i) χ).smul t
    refine gen.congr (single j t) fun E hE => ?_
    rw [S.valEqZero21 hγ hE]
    exact (S.valEqZero95 γ E).trans (RMA.valEqZero10 t).symm
  · exact ((S.smZMod25 hγ j.2 j'.2 (by omega) χ).smul t).congr (single j t) (single j' t)
/-- 由flat推出S.gramEqDet恒等式。 -/
theorem span52 (hγ : WinWt p γ) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MSS → ZMod (p ^ n)}
    (hE : LocU fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.gramEqDet γ n E a = (APF.RMA.box (((APF.RMA.box (S.evNIdl γ n (fun j => a (α, j)) (E α)) (S.evNIdl γ n (fun j => a (β, j))
        (E β))))) (boxSum ((Finset.univ.erase α).erase β) fun δ => S.evNIdl γ n (fun j => a (δ, j)) (E δ))) :=
  let ⟨_, flat, mem, _⟩ := S.matEqZero5 hE
  flat.span6 (u := fun δ => S.evNIdl γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.cone12 hγ ((iffIndep.1 hE).1 δ) _)
end SubmZModCond_16
/-- 改写后证明SubmZModCond_16。 -/
theorem lamMeasurableSet : SubmZModCond_16 := by
  intro p _ _ W _ D S U lam m hU hI _ σ _ _ E a α γ i χ e hE hl
  have hγ := filterGam (p := p) hU.measurableSet hI
  have valuationEqOne_6 : LocU fun ω δ => Function.update E α
      (fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) δ ω := by
    simpa using IsDnsHj.updateGt2 hE e 1 ((p : ZMod (p ^ (m + 1))) ^ i * χ)
  rw [SubmZModCond_16.span52 S hγ valuationEqOne_6 e, SubmZModCond_16.span52 S hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, SubmZModCond_16.submZMod_87 S hγ i χ hl _ _ (IsDnsHj.coordGt2 hE e)]
  refine congrArg _ (spanE fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
namespace LamSubmCond_7
variable {p : ℕ} [Fact p.Prime]
/-- 改写后证明finsuppSingle_7恒等式。 -/
theorem sumEq_66 {A : Type} [Fintype A] (r : A → WittField p) (l : ℕ) :
    finsuppSingle_7 r l = ∑ k, if matA57 A k = l then r k else 0 := by
  unfold finsuppSingle_7
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.single_apply]
/-- 改写后证明finsuppSingle_7为零。 -/
theorem valueEqZero_184 {A : Type} [Fintype A] (r : A → WittField p) : finsuppSingle_7 r 0 = 0 := by
  rw [sumEq_66]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : matA57 A k ≠ 0 := by simp [matA57]
  simp [this]
/-- 改写后证明finsuppSingle_7恒等式。 -/
theorem finsuppFinsetSumApplyEq {A : Type} [Fintype A] (r : A → WittField p) (k : A) : finsuppSingle_7 r (matA57 A k) =
    r k := by
  rw [sumEq_66, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [(matA57 A).injective.ne hb]
  · simp
/-- 改写后证明finsuppSingle_7。 -/
theorem realZMODCond_7 {A : Type} [Fintype A] (n : ℕ) (r r' : A → WittField p)
    (h : ∀ k, (p : WittField p) ^ n ∣ r k - r' k) : (finsuppSingle_7 r).RealZMODCond n (finsuppSingle_7 r') := by
  intro l
  rw [sumEq_66, sumEq_66, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  split_ifs
  · exact h k
  · simp
/-- 改写后证明finsuppSingle_7。 -/
theorem coeffNeZero_3 {A σ : Type} [Fintype A] {w : Matrix σ A (WittField p)} (hw : OrthonormalCond w)
    (α : σ) :
    (finsuppSingle_7 (w α)).IsUnitRealZMODCondCond := by
  have hNeA : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hNeA
  exact ⟨matA57 A l, by rw [finsuppFinsetSumApplyEq]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩
end LamSubmCond_7
open LamSubmCond_7 in
/-- 由整数约束推出LamSubmCond_7。 -/
theorem lamLine : LamSubmCond_7 := by
  intro p _ _ _ _ _ S U lam m _ _ _ R A σ _ _ _ Z w w' a _ hw hc
  have hLogBd36 : ∀ α (j : Fin (m + 1)), R.Λ.line (finsuppSingle_7 (w α)) ((j : ℕ) + 1) =
      R.Λ.line (finsuppSingle_7 (w' α)) ((j : ℕ) + 1) := fun α j =>
    R.Λ.congr _ _ _ (valueEqZero_184 _) (valueEqZero_184 _) (coeffNeZero_3 hw α) (by omega)
      (realZMODCond_7 _ _ _ (hc α))
  unfold actSpan
  simp only [hLogBd36]
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace LamSubmCond_3
variable {p : ℕ} [Fact p.Prime]
/-- 由定义得乘积恒等式。 -/
theorem loc4 {Γ : Type} (a b : sgEquiv) (Z : MSS → Γ) : moveVar (a * b) Z = moveVar a (moveVar b Z) :=
  rfl
/-- 用外延性验证sumMvPoly恒等式。 -/
theorem vEq_24 {m : ℕ} (v : IsUnitRealZMODCondCarrier p) : sumMvPoly (1 : stabPow p m) v = v := by
  have one : (((1 : ZMod (p ^ (m + 1))).val : ℕ) : WittField p) = 1 := by
    have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
    rw [ZMod.val_one, Nat.cast_one]
  unfold sumMvPoly
  conv_rhs => rw [← Finsupp.sum_single v]
  refine Finsupp.sum_congr fun l _ => ?_
  ext k
  simp [mvPolyAux_30, bVec, Finsupp.single_apply, -ZMod.natCast_val, one]
/-- 化简后证明finsuppSingle_7为零。 -/
theorem valueEqZero_184 {A : Type} [Fintype A] (r : A → WittField p) : finsuppSingle_7 r 0 = 0 := by
  simp [finsuppSingle_7, Finsupp.finsetSum_apply, matA57]
/-- 改写后证明finsuppSingle_7恒等式。 -/
theorem finsuppFinsetSumApplyEq {A : Type} [Fintype A] (r : A → WittField p) (k : A) : finsuppSingle_7 r (matA57 A k) =
    r k := by
  simp only [finsuppSingle_7, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right ((matA57 A).injective.ne hb)) (by simp),
      ite_eq_left rfl]
/-- 用反证法证明所需的k存在。 -/
theorem lEq_9 {A : Type} [Fintype A] (r : A → WittField p) (l : ℕ)
    (h : finsuppSingle_7 r l ≠ 0) :
    ∃ k, matA57 A k = l := by
  by_contra hl
  push Not at hl
  apply h
  simp [finsuppSingle_7, Finsupp.finsetSum_apply, hl]
/-- 用反证法证明finsuppSingle_7。 -/
theorem coeffNeZero_3 {A σ : Type} [Fintype A] {w : Matrix σ A (WittField p)} (hw : OrthonormalCond w)
    (α : σ) :
    (finsuppSingle_7 (w α)).IsUnitRealZMODCondCond := by
  have hNeA : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ : ∃ l, (w α l).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hNeA (funext h)
  exact ⟨matA57 A l, by rw [finsuppFinsetSumApplyEq]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩
end LamSubmCond_3
open LamSubmCond_3 in
/-- 逐点验证LamSubmCond_3。 -/
theorem lamHZ_2 : LamSubmCond_3 := by
  intro hC hM p _ _ W _ D S U lam m hU hUI hok R A σ _ _ _ Z w a g hZImpl hw
  have hZ' : LocU (fun ω α => moveVar g (fun ω α => Z α ω) ω α) := hZImpl.locA g
  have line : ∀ α (j : Fin (m + 1)), (g * act4 m Z) • isHomA R.hφ
      (R.Λ.line (finsuppSingle_7 (w α)) ((j : ℕ) + 1)) =
      act4 m (fun α => moveVar g (Z α)) • isHomA R.hφ (R.Λ.line (finsuppSingle_7 (w α)) ((j : ℕ) + 1)) := by
    intro α j
    have key := hM p W D S U lam m hU hUI hok R (act4 m fun α => moveVar g (Z α)) (g * act4 m Z) 1
        (finsuppSingle_7 (w α))
      ((j : ℕ) + 1) (valueEqZero_184 _) (coeffNeZero_3 hw α) (by omega) rfl (nId2 _) (by
        intro l hl
        obtain ⟨k, rfl⟩ := lEq_9 _ l hl
        rw [loc4, hC p m Z hZImpl k]
        exact (hC p m (fun α => moveVar g (Z α)) hZ' k).symm)
    rwa [vEq_24] at key
  unfold actSpan
  rw [smul_smul, ResGeo.span2, ResGeo.span2]
  congr 1
  funext α
  rw [ResGeo.span2, ResGeo.span2]
  congr 1
  funext j
  rw [smul_comm (g * act4 m Z), smul_comm (act4 m _), line α j]
end Arithmetic.AllDegreesForm.FibreTransport
end
end
end

/- P.M34024 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace LamSubmCond_6
/-- 用归纳法证明N.DifferentiableIcc。 -/
theorem spanAux_4 {K : Type} [Field K] {M : FMS.{0} K} (N : MatMod M) {σ : Type} (s : Finset σ)
    (u : σ → M.F)
    (hu : ∀ α ∈ s, N.DifferentiableIcc (u α)) : N.DifferentiableIcc (ResGeo.boxSum s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.DifferentiableIcc (u α)) → N.DifferentiableIcc ((l.map u).foldr APF.RMA.box 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.topA.smulStep N.topA.constSmul 0
    | cons a l ih =>
      intro hl
      exact N.topA.stepA (hl a (List.mem_cons_self ..))
          (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)
/-- 由定义得ConstStmt。 -/
theorem finsuppSingle_23 {p m : ℕ} (a c : ℕ) (i : ℕ) :
    ConstStmt (Finsupp.single a 1) (isHomMap (bVec c : VecPow p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_)
      (le_iSup (fun d => isHomMap (bVec c : VecPow p m) i ⊓ sr44 p m _ d)
    ((Finsupp.single a 1 : ℕ →₀ ℤ) c))) (iSup_le fun _ => inf_le_left)
  refine Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ ?_))
  exact Finsupp.single_mem_supported _ _ rfl
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} {Dg : DigMod W} [W.IsDense] (S : PrSys Dg) {U : Set ℝ}
  {lam : ℝ≥0}
  (ok : SrLam p (gam U) lam)
include ok
/-- 改写后证明S.wittLow恒等式。 -/
private theorem gam5 {m : ℕ} (ι : ℕ ↪ ℕ) (g : ResGeo.MixRen) {a : VecPow p m}
    (ha : SgRk a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.wittLow (gam U) lam ι (isHomMap a i) =
        S.G (gam U) (m + 1) i (moveVar g (isHomE ι a)) := by
  rw [S.lamEqVec (smSingleton a i), S.wittEqAdd ok.pf ha hi, (S.eqvReflMat ok.pf hi).eqv g _ (lowDepends ha)]
end LamSubmCond_6
open LamSubmCond_6 in
/-- 改写后证明LamSubmCond_6。 -/
theorem lamSpan : LamSubmCond_6 := by
  intro p _ _ W _ D S U lam m _ _ ok R A _ _ Z h g l _ _ _ hAevalEq_4 a
  refine spanAux_4 _ _ _ fun k _ => spanAux_4 _ _ _ fun j _ =>
      (factorialMatrixMatrix R h g (matA57 A l)).topA.smulStep ?_ _
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  have e : S.G (gam U) (m + 1) ((j : ℕ) + 1) (Z k) = FMS.mapF _ ((R.hφ.comp (W.rank_act h)) Unit)
      (R.X.act.lmIff g (R.X.ζ (isHomMap (bVec (matA57 A k)) ((j : ℕ) + 1)))) := by
    rw [← hAevalEq_4 k, ← LamSubmCond_6.gam5 S ok _ h (rk4 g _) hj, ← R.val _ (.inl (smSingleton _ _)),
      R.X.zMod_5 g _ (.inl (smSingleton _ _)), spanSingletonEq]
    rfl
  rw [e]
  refine (ResGeo.cone4 _ _).2 ((ResGeo.cone4 _ _).2 ?_)
  exact R.X.powBd24 (.inl (smSingleton _ _)) (finsuppSingle_23 _ _ _)
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace LamSubmCond_5
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} {D : DigMod W}
/-- 逐点验证up恒等式。 -/
theorem gamEq_24 {S : PrSys D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : LamSubfieldGamLamData S U lam m) (h : APF.Ultralimits.sgEquiv)
    (a : ℕ) :
    (factorialMatrixMatrix R h 1 a).up = h • S.wittLow (gam U) lam (Function.Embedding.refl ℕ)
        (eval2 (bVec a : VecPow p m)) := by
  have one : isHomA (R.X.act.coneStep 1) (R.X.nlA a).up = (R.X.nlA a).up :=
      L2F.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inl (Submodule.fg_span_singleton _)), ← SFModules.aevalId2L, ← one]
  exact L2F.ext (funext fun _ => rfl)
/-- 逐点验证degEv恒等式。 -/
theorem gamEq_20 {S : PrSys D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : LamSubfieldGamLamData S U lam m) (h : APF.Ultralimits.sgEquiv)
    (a : ℕ) :
    (factorialMatrixMatrix R h 1 a).degEv = h • S.wittLow (gam U) lam (Function.Embedding.refl ℕ)
        (hyp (1 : stabPow p m) a) := by
  have one : isHomA (R.X.act.coneStep 1) (R.X.nlA a).degEv = (R.X.nlA a).degEv :=
      L2F.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inr (filterNeTop 1 a)), ← SFModules.smBdEq, ← one]
  exact L2F.ext (funext fun _ => rfl)
/-- 逐点验证RenamingDisjoint。 -/
theorem elimBindLam [W.IsDense] (S : PrSys D) {γ : ℝ → ℝ≥0} (hγ : WinWt p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ)
    (m a : ℕ) :
    ResGeo.RenamingDisjoint {elimBind p m ι a} (S.wittLow γ lam ι (eval2 (bVec a : VecPow p m))) := by
  rw [S.lamEqVec (Submodule.fg_span_singleton _)]
  refine (S.matCondEqBot hγ (Submodule.fg_span_singleton _)).2.1.renamingZ fun ω ω' e =>
      funext fun v => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 v.2
  show isHomE ι v.1 ω = isHomE ι v.1 ω'
  rw [← hc, isHomE, ResGeo.mulEqMvP]
  exact congrArg (c * ·) (dependsSF (Finset.mem_singleton_self _) e)
/-- 改写后证明RenamingDisjoint。 -/
theorem subringInvSmulSmul {X : Type} [MulAction ResGeo.MixRen X] {y : X} {n : MAI}
    (hy : ResGeo.RenamingDisjoint {n} y)
    (σ : Equiv.Perm MAI) (g : ResGeo.MixRen)
    (hg : ∀ I : Finset MAI, SampPart.move g.1 (coordPart I) = coordPart (I.image σ) ∧
      SampPart.move g.1 (outsidePartL I) = outsidePartL (I.image σ)) :
    ResGeo.RenamingDisjoint {σ n} (g • y) := by
  have hB : (ResGeo.InrD.mk g {n}).sr3 (g • y) := by
    show ResGeo.RenamingDisjoint {n} (g⁻¹ • g • y)
    rwa [inv_smul_smul]
  have := (ResGeo.InrD.srIff2 (B := ⟨g, {n}⟩) (B' := ResGeo.InrD.cardLeMul {σ n}) ?_ ?_
      (g • y)).1 hB
  · simpa [ResGeo.InrD.sr3, ResGeo.InrD.cardLeMul] using this
  · show SampPart.move g.1 (coordPart {n}) = SampPart.move (1 : ResGeo.MixRen).1 (coordPart {σ n})
    rw [(hg _).1, Finset.image_singleton]
    rfl
  · show SampPart.move g.1 (outsidePartL {n}) = SampPart.move (1 : ResGeo.MixRen).1 (outsidePartL {σ n})
    rw [(hg _).2, Finset.image_singleton]
    rfl
end LamSubmCond_5
open LamSubmCond_5 in
/-- 逐点验证LamSubmCond_5。 -/
theorem zModIdeal : LamSubmCond_5 := by
  intro cs zMod_10 idealAux_2 tm hz _ p _ _ W _ D S U lam m hU hUI ok R A B _ _ _ _ Z Z' hZImpl hZ'
  let ι := Function.Embedding.refl ℕ
  let E : ℕ → ResGeo.MSS → ZMod (p ^ (m + 1)) := fun l => isHomE ι (bVec l : VecPow p m)
  obtain ⟨I, hI⟩ := (act4 m Z).2
  obtain ⟨I', hI'⟩ := (act4 m Z').2
  set M := (I ∪ I').sup (fun n : MAI => n.2) + Fintype.card A + 1 with hM
  let F : B → ℕ := fun b => M + Fintype.equivFin B b
  have signE : ∀ b, ResGeo.coordIdx (p ^ (m + 1)) (F b) ∉ I ∪ I' := fun b hb => by
    have := Finset.le_sup (f := fun n : MAI => n.2) hb
    simp only [ResGeo.coordIdx, F] at this
    omega
  let t : A ⊕ B → ℕ := Sum.elim (matA57 A) F
  have fEqZero_4 : Function.Injective t := by
    have low : ∀ x, matA57 A x ≤ Fintype.card A := fun x => (Fintype.equivFin A x).isLt
    rintro (x | x) (y | y) e
    · exact congrArg Sum.inl ((matA57 A).injective e)
    · have := low x
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · have := low y
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · simp only [t, Sum.elim_inr, F] at e
      exact congrArg Sum.inr ((Fintype.equivFin B).injective (Fin.ext (by omega)))
  set c := matA57 (A ⊕ B)
  let τ : ℕ → ℕ := fun l => if h : ∃ k, c k = l then t h.choose else l
  have hτ : ∀ k, τ (c k) = t k := fun k => by
    have ex : ∃ k', c k' = c k := ⟨k, rfl⟩
    simp only [τ, ex, ↓reduceDIte]
    exact congrArg t (c.injective ex.choose_spec)
  let f : MAI → MAI := fun n => (n.1, τ n.2)
  let I₀ : Finset MAI := Finset.univ.image fun k => ResGeo.coordIdx (p ^ (m + 1)) (c k)
  have inj : Set.InjOn f I₀ := by
    intro n₁ h₁ n₂ h₂ e
    obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.1 h₂
    have : t k₁ = t k₂ := by
      rw [← hτ, ← hτ]
      exact congrArg Prod.snd e
    rw [fEqZero_4 this]
  obtain ⟨σ, S₀, keep, hSetoidEqMove, fix⟩ := RenamingMemIm.nId7 I₀ f inj fun _ _ => rfl
  have hσ : ∀ k, σ (ResGeo.coordIdx (p ^ (m + 1)) (c k)) = ResGeo.coordIdx (p ^ (m + 1)) (t k) :=
      fun k => by
    rw [hSetoidEqMove _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    show (_, τ (c k)) = _
    rw [hτ]
    rfl
  obtain ⟨g₀, hg₀, act, atTopAlgebraMap⟩ := renamingEqBd σ
    (fun n => by show (σ n).1 + 2 = n.1 + 2; rw [keep]) S₀ fix
  let π : ResGeo.MixRen := ⟨g₀, S₀, hg₀⟩
  have hπ : ∀ k, ResGeo.moveVar π (E (c k)) = E (t k) := fun k => by
    funext ω
    show isHomE ι (bVec (c k)) (g₀.symm ω) = isHomE ι (bVec (t k)) ω
    simp only [isHomE, bVec, ResGeo.finsuppEqCoord]
    show (((g₀.symm ω (ResGeo.coordIdx (p ^ (m + 1)) (c k))) : ℕ) : ZMod (p ^ (m + 1))) =
        ((ω (ResGeo.coordIdx (p ^ (m + 1)) (t k)) : ℕ) : ZMod (p ^ (m + 1)))
    have := act (g₀.symm ω) (ResGeo.coordIdx (p ^ (m + 1)) (c k))
    rw [Equiv.apply_symm_apply, hσ] at this
    rw [this]
  let V : B → ResGeo.MSS → ZMod (p ^ (m + 1)) := fun b => E (F b)
  have hJSubsetUnion : ∀ {J : Finset MAI} {g : ResGeo.MixRen}, Renaming g.1 J → J ⊆ I ∪ I' →
      ∀ b, ResGeo.moveVar g (V b) = V b := fun hJA sub b =>
    ResGeo.Renaming.zId2 hJA (Finset.disjoint_singleton_right.2 fun h => signE b (sub h))
      (dependsSF (Finset.mem_singleton_self _))
  have carry : ∀ (Y : A → ResGeo.MSS → ZMod (p ^ (m + 1))), ResGeo.LocU (fun ω α => Y α ω) →
      (∀ b, ResGeo.moveVar (act4 m Y) (V b) = V b) →
      ∀ k, ResGeo.moveVar (act4 m Y * π) (E (c k)) = Sum.elim Y V k := by
    intro Y hY hc k
    show ResGeo.moveVar (act4 m Y) (ResGeo.moveVar π (E (c k))) = _
    rw [hπ]
    cases k with
    | inl x => exact cs p m Y hY x
    | inr b => exact hc b
  have valE2 : ∀ (Y : A → ResGeo.MSS → ZMod (p ^ (m + 1))), ResGeo.LocU (fun ω α => Y α ω) →
      (∀ b, ResGeo.moveVar (act4 m Y) (V b) = V b) →
          ResGeo.LocU (fun ω α => Sum.elim Y V α ω) := by
    intro Y hY hc
    have := (ResGeo.RenamingSubset.coordGtLocGt ι (1 : stabPow p m) c).locA (act4 m Y * π)
    convert this using 1
    funext ω α
    exact (congrFun (carry Y hY hc α) ω).symm
  have level : ∀ (Y : A → ResGeo.MSS → ZMod (p ^ (m + 1)))
      (hY : ResGeo.LocU (fun ω α => Y α ω))
      (hc : ∀ b, ResGeo.moveVar (act4 m Y) (V b) = V b) (b : B),
      MatrixSubfieldCond (S.gramEqDet (gam U) (m + 1)) (actSpan R) (Sum.elim Y V) (.inr b)
        (factorialMatrixMatrix R (act4 m Y * π) 1 (c (.inr b))) := fun Y hY hc b =>
    ⟨idealAux_2 p W D S U lam m hU hUI ok R (Sum.elim Y V) (act4 m Y * π) 1 (.inr b) (valE2 Y hY hc) rfl
             (nId2 _)
             (carry Y hY hc),
      tm cs zMod_10 p W D S U lam m hU hUI ok R (Sum.elim Y V) (act4 m Y * π) 1 (.inr b)
          (valE2 Y hY hc) rfl (nId2 _)
        (carry Y hY hc)⟩
  have hV := hJSubsetUnion hI Finset.subset_union_left
  have hV' := hJSubsetUnion hI' Finset.subset_union_right
  refine ⟨V, valE2 Z hZImpl hV, valE2 Z' hZ' hV', fun b => ⟨_, level Z hZImpl hV b, ?_⟩⟩
  convert level Z' hZ' hV' b using 1
  have move : ∀ {J : Finset MAI} {g : ResGeo.MixRen}, Renaming g.1 J → J ⊆ I ∪ I' → ∀ {y : W.M.F},
      ResGeo.RenamingDisjoint {ResGeo.coordIdx (p ^ (m + 1)) (c (.inr b))} y → (g * π) • y = π • y := by
    intro J g hJA sub y hy
    rw [mul_smul]
    refine subringInvSmulSmul hy σ π atTopAlgebraMap g J hJA
        (Finset.disjoint_singleton_left.2 fun h => signE b (sub ?_))
    rw [hσ] at h
    exact h
  have up := elimBindLam S ok.pf lam ι m (c (.inr b))
  have degEv := (hz p W D S U lam m ι (c (.inr b)) hU hUI ok).2
  refine MatMod.ext ?_ ?_
  · rw [gamEq_24, gamEq_24, move hI Finset.subset_union_left up,
        move hI' Finset.subset_union_right up]
  · rw [gamEq_20, gamEq_20, move hI Finset.subset_union_left degEv,
        move hI' Finset.subset_union_right degEv]
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace LamZModCond
variable {p m : ℕ}
/-- 逐点验证和式恒等式。 -/
theorem sumEq_231 (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1)))
    (u : A → VecPow p m) :
    isHomE ι (∑ k, c k • u k) = fun ω => ∑ k, c k * isHomE ι (u k) ω := by
  funext ω
  let L : VecPow p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
    { toFun := fun a => isHomE ι a ω
      map_add' := fun a b => congrFun (ResGeo.fmEqSym ι a b) ω
      map_smul' := fun r a => congrFun (ResGeo.mulEqMvP ι r a) ω }
  change L (∑ k, c k • u k) = ∑ k, c k * L (u k)
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
/-- 化简后证明matA57非零。 -/
theorem matrixNeZero_5 {A : Type} [Fintype A] (k : A) : matA57 A k ≠ 0 := by
  simp [matA57]
/-- 改写后证明和式恒等式。 -/
theorem sumEq_190 {A : Type} [Fintype A] (j : A ↪ ℕ) (c : A → ZMod (p ^ (m + 1))) (k : A) :
    (∑ k', c k' • bVec (j k') : VecPow p m) (j k) = c k := by
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, bVec, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right fun e => hb (j.injective e))
    (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left rfl]
/-- 化简后证明和式为零。 -/
theorem sumEqZero_3 {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) :
    (∑ k, c k • bVec (matA57 A k) : VecPow p m) 0 = 0 := by
  simp [Finsupp.finsetSum_apply, fun k => (matrixNeZero_5 k).symm]
/-- 改写后证明sm42恒等式。 -/
theorem submEqSubmSubfield {a b : ℕ} (u : VecPow p m) (h : b ≠ a) : (sm42 a u).1 (bVec b) = bVec b := by
  rw [smEqErase]
  simp [h]
/-- 改写后证明sm42恒等式。 -/
theorem uEq_15 {a : ℕ} {u : VecPow p m} (h : u a = 1) : (sm42 a u).1 (bVec a) = u := by
  rw [smEqErase]
  conv_rhs => rw [← Finsupp.single_add_erase a u, h]
  simp
/-- 用外延性验证valStrictBd恒等式。 -/
theorem submMemMapEq_2 (a : ℕ) (u : VecPow p m) : valStrictBd (sm42 a u) (hyp 1 a) = hyp 1 a := by
  ext w
  simp only [valStrictBd, Submodule.mem_map, sgModIff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((sm42 a u).1 x) a = 0
    rw [smEqErase]
    simp [hx]
  · intro hw
    exact ⟨w, hw, by change (sm42 a u).1 w = w; rw [smEqErase, hw, zero_smul, add_zero]⟩
/-- 用外延性验证valStrictBd恒等式。 -/
theorem submMemMapEq {a : ℕ} {u : VecPow p m} (ha : a ≠ 0) (hu : u 0 = 0) :
    valStrictBd (sm42 a u) (hyp 1 0) = hyp 1 0 := by
  ext w
  simp only [valStrictBd, Submodule.mem_map, sgModIff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((sm42 a u).1 x) 0 = 0
    rw [smEqErase]
    simp [hx, hu, Finsupp.erase_ne (Ne.symm ha)]
  · intro hw
    refine ⟨(sm42 a (-u)).1 w, ?_, ?_⟩
    · rw [smEqErase]
      simp [hw, hu, Finsupp.erase_ne (Ne.symm ha)]
    · change (sm42 a u).1 ((sm42 a (-u)).1 w) = w
      rw [smEqErase, smEqErase]
      simp
variable [Fact p.Prime] {W : ResGG p} [W.IsDense] {D : DigMod W}
/-- 改写后证明S.wittLow恒等式。 -/
theorem lamEqAdd (S : PrSys D) {γ : ℝ → ℝ≥0} (hγ : WinWt p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {u : VecPow p m}
    (hu : SgRk u) :
    S.wittLow γ lam ι (eval2 u) = S.G γ (m + 1) (m + 1) (isHomE ι u) := by
  rw [show eval2 u = isHomMap u (m + 1) from (addEqSpan u).symm, S.lamEqVec (smSingleton _ _), S.wittEqAdd hγ hu le_rfl]
end LamZModCond
open LamZModCond in
/-- 分情形证明LamZModCond。 -/
theorem moveComapBound : LamZModCond := by
  intro namesEmbedding move comapBdL dataAux_13 hz _ p _ _ W _ D S U lam m hU hI ok R ι A _ _ i l c hc
  set v : VecPow p m := ∑ k, c k • bVec (i k) with hValuationPoly
  set v' : VecPow p m := ∑ k, c k • bVec (matA57 A k) with submSubfieldMatrix_2
  have hvAux : v (i l) = 1 := by rw [hValuationPoly, sumEq_190, hc]
  have hv' : v' (matA57 A l) = 1 := by rw [submSubfieldMatrix_2, sumEq_190, hc]
  have extend_apply : ∀ k, Function.extend (matA57 A) (fun k => ι (i k)) id (matA57 A k) =
      ι (i k) :=
    fun k => (matA57 A).injective.extend_apply _ _ k
  have inj : Set.InjOn (fun n : MAI => (n.1, Function.extend (matA57 A) (fun k => ι (i k)) id n.2))
      ↑(Finset.univ.image fun k => ResGeo.coordIdx (p ^ (m + 1)) (matA57 A k)) := by
    intro n hn n' hn' e
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hn hn'
    obtain ⟨k, rfl⟩ := hn
    obtain ⟨k', rfl⟩ := hn'
    have e2 := congrArg Prod.snd e
    simp only [ResGeo.coordIdx, extend_apply] at e2
    rw [i.injective (ι.injective e2)]
  obtain ⟨σ, T, hσ1, hyyAux, cardAux_130⟩ := RenamingMemIm.nId7 _ _ inj fun _ _ => rfl
  have hMatrixEqPow : ∀ k, σ (ResGeo.coordIdx (p ^ (m + 1)) (matA57 A k)) =
      ResGeo.coordIdx (p ^ (m + 1)) (ι (i k)) := fun k => by
    rw [hyyAux _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    exact Prod.ext rfl (extend_apply k)
  obtain ⟨h₀, hAevalEq_4, happ, homMove⟩ := renamingEqBd σ
    (fun n => show (σ n).1 + 2 = n.1 + 2 by rw [hσ1]) T cardAux_130
  let h : ResGeo.MixRen := ⟨h₀, ⟨T, hAevalEq_4⟩⟩
  have hvar : ∀ k, ResGeo.moveVar h (isHomE (Function.Embedding.refl ℕ) (bVec (matA57 A k) : VecPow p m)) =
      isHomE ι (bVec (i k)) := by
    intro k
    funext ω
    simp only [isHomE, bVec, ResGeo.finsuppEqCoord, ResGeo.moveVar, Function.comp_apply, ResGeo.coordVar,
      Function.Embedding.refl_apply]
    rw [← hMatrixEqPow k, ← happ (h₀.symm ω)]
    simp
  have hform : ResGeo.moveVar h (isHomE (Function.Embedding.refl ℕ) v') = isHomE ι v := by
    rw [submSubfieldMatrix_2, hValuationPoly, sumEq_231, sumEq_231]
    funext ω
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hvar k]
    rfl
  set g : stabPow p m := sm42 (matA57 A l) v'
  have hg0 : g.1 (bVec 0) = bVec 0 := submEqSubmSubfield v' (matrixNeZero_5 l).symm
  have hg1 : valStrictBd g (hyp 1 0) = hyp 1 0 :=
      submMemMapEq (matrixNeZero_5 l) (by rw [submSubfieldMatrix_2]; exact sumEqZero_3 c)
  have hZImpl : ∀ k, ResGeo.moveVar h (isHomE (Function.Embedding.refl ℕ) (g.1 (bVec (matA57 A k)))) =
      Function.update (fun k => isHomE ι (bVec (i k) : VecPow p m)) l (isHomE ι v) k := by
    intro k
    by_cases hk : k = l
    · subst hk
      rw [uEq_15 hv', Function.update_self, hform]
    · rw [submEqSubmSubfield v' ((matA57 A).injective.ne hk), Function.update_of_ne hk, hvar k]
  have hZu : ResGeo.LocU (fun ω α => Function.update (fun k => isHomE ι (bVec (i k) : VecPow p m)) l
      (isHomE ι v) α ω) := by
    have := (ResGeo.RenamingSubset.coordGtLocGt (Function.Embedding.refl ℕ) g (matA57 A)).locA h
    convert this using 1
    funext ω α
    rw [← hZImpl α]
    rfl
  refine ⟨factorialMatrixMatrix R h g (matA57 A l), ⟨comapBdL p W D S U lam m hU hI ok R _ h g l hZu hg0 hg1 hZImpl,
    dataAux_13 namesEmbedding move p W D S U lam m hU hI ok R _ h g l hZu hg0 hg1 hZImpl⟩, ?_, ?_⟩
  · change h • isHomA R.hφ (R.X.a g • (R.X.nlA (matA57 A l)).up) = _
    rw [SFModules.aevalId2L, R.X.zModSubfldEq g (.inl (Submodule.fg_span_singleton _)), eval2, span21,
        Set.image_singleton,
      uEq_15 hv', R.val _ (.inl (Submodule.fg_span_singleton _)),
          lamEqAdd S ok.pf lam _ (isUnitOneLike hv'),
      lamEqAdd S ok.pf lam _ (isUnitOneLike hvAux),
          (S.eqvReflMat ok.pf le_rfl).eqv h _ (lowDepends (isUnitOneLike hv')), hform]
  · change h • isHomA R.hφ (R.X.a g • (R.X.nlA (matA57 A l)).degEv) = _
    have hneg : h • ResGeo.negFil W {elimBind p m (Function.Embedding.refl ℕ) (matA57 A l)} =
        ResGeo.negFil W {elimBind p m ι (i l)} := by
      have e := ResGeo.InrD.subBackEq (W := W)
          (B := ⟨h, {elimBind p m (Function.Embedding.refl ℕ) (matA57 A l)}⟩)
        (B' := ResGeo.InrD.cardLeMul {elimBind p m ι (i l)}) (by
          show SampPart.move h₀ (outsidePartL _) = SampPart.move (1 : Equiv.Perm MSS) (outsidePartL _)
          rw [(homMove _).2, Finset.image_singleton, SampPart.tag3]
          exact congrArg (fun n => outsidePartL ({n} : Finset MAI)) (hMatrixEqPow l))
      simpa [ResGeo.InrD.exAlgClos, ResGeo.InrD.cardLeMul] using e
    rw [SFModules.smBdEq, R.X.zModSubfldEq g (.inr (filterNeTop 1 _)), submMemMapEq_2,
        R.val _ (.inr (filterNeTop 1 _)),
      (hz p W D S U lam m (Function.Embedding.refl ℕ) (matA57 A l) hU hI ok).1,
      (hz p W D S U lam m ι (i l) hU hI ok).1, ResGeo.isoWithEq, smul_comm h lam,
      (S.lam15 ok.pf lam (m + 1)).eqv h _ (lowDepends smSF7), hvar l, hneg]
end Arithmetic.AllDegreesForm.FibreTransport
end
end
end

/- P.M11907 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace LamSubmCond_4
section Lattice
variable {L : Type} [CRL L]
/-- 由lipschitzOneEq推出两项恒等式。 -/
theorem lineEqAux (e : sg17 L) (t : ℝ≥0) (x : L2F L) : e • (t • x) = t • (e • x) :=
  L2F.lipschitzOneEq _ _ _ t x
/-- 由L2F.valEqZero47推出L2F为零。 -/
theorem valueEqZero_396 (e : sg17 L) : e • (0 : L2F L) = 0 :=
  L2F.valEqZero47 _ _ _
/-- 用归纳法证明ResGeo.boxSum恒等式。 -/
theorem spanEq_96 (e : sg17 L) {σ : Type} (s : Finset σ) (x : σ → L2F L) :
    e • ResGeo.boxSum s x = ResGeo.boxSum s fun α => e • x α := by
  simp only [ResGeo.boxSum]
  induction s.toList with
  | nil => exact valueEqZero_396 e
  | cons b l ih => simp only [List.map_cons, List.foldr_cons]; rw [sg17.boxE, ih]
/-- 清分母后证明IsAsymptotic。 -/
theorem eqOrNeNNReal {x y : L2F L} {c : ℝ} (h : SuccH x y c) (t : ℝ≥0) :
    SuccH (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [L2F.arLeftMat, L2F.arLeftMat, L2F.evalIffEqConst, L2F.evalIffEqConst, NNReal.coe_zero, zero_mul]
    exact SuccH.reflA _ le_rfl
  · have key : ∀ a : ℝ, (a - t * c) / t = a / t - c := fun a => by
      have : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht
      field_simp
    refine ⟨fun a => ?_, fun a => ?_⟩
    · rw [L2F.stepBd ht, L2F.stepBd ht, key]
      exact h.1 _
    · rw [L2F.stepBd ht, L2F.stepBd ht, key]
      exact h.2 _
/-- 用归纳法证明SuccH。 -/
theorem spanUniv16 {σ : Type} (s : Finset σ) {x y : σ → L2F L} {c : ℝ}
    (h : ∀ α, SuccH (x α) (y α) c) :
    SuccH (ResGeo.boxSum s x) (ResGeo.boxSum s y) (s.card * c) := by
  have lists : ∀ l : List σ, SuccH ((l.map x).foldr APF.RMA.box 0) ((l.map y).foldr APF.RMA.box 0)
      (l.length * c) := by
    intro l
    induction l with
    | nil => simpa using SuccH.reflA (0 : L2F L) le_rfl
    | cons b l ih =>
      simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.cast_succ]
      exact ((h b).box ih).mono (le_of_eq (by ring))
  simpa [ResGeo.boxSum, Finset.length_toList] using lists s.toList
end Lattice
section NameKind
variable {p : ℕ} [Fact p.Prime] {A : Type} [Fintype A]
/-- 改写后证明finsuppSingle_7恒等式。 -/
theorem sumEq_66 (r : A → WittField p) (n : ℕ) : finsuppSingle_7 r n = ∑ k, if matA57 A k =
    n then r k else 0 := by
  unfold finsuppSingle_7
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
/-- 改写后证明finsuppSingle_7恒等式。 -/
theorem finsuppFinsetSumApplyEq (r : A → WittField p) (k : A) : finsuppSingle_7 r (matA57 A k) = r k := by
  rw [sumEq_66, Finset.sum_eq_single k (fun k' _ hk' => by simp [(matA57 A).injective.ne hk'])
    (fun hk => absurd (Finset.mem_univ k) hk)]
  simp
/-- 改写后证明finsuppSingle_7为零。 -/
theorem valueEqZero_178 (r : A → WittField p) {n : ℕ} (hn : ∀ k, matA57 A k ≠ n) : finsuppSingle_7 r n = 0 := by
  rw [sumEq_66]
  simp [hn]
/-- 化简后证明matA57非零。 -/
theorem matrixNeZero_5 (k : A) : matA57 A k ≠ 0 := by
  simp [matA57]
/-- 分情形证明finsuppSingle_7恒等式。 -/
theorem updateEq_13 [DecidableEq A] {σ : Type} (l : A) (t : (PFC p)ˣ)
    (w : Matrix σ A (WittField p)) (α : σ) :
    finsuppSingle_7 (matrixAux_90 l t w α) = (finsuppSingle_7 (w α)).update (matA57 A l)
      (WittVector.teichmuller p (t : PFC p) * finsuppSingle_7 (w α) (matA57 A l)) := by
  ext n
  rw [Finsupp.update_apply]
  by_cases hn : ∃ k, matA57 A k = n
  · obtain ⟨k, rfl⟩ := hn
    simp only [finsuppFinsetSumApplyEq, (matA57 A).injective.eq_iff]
    by_cases hk : k = l
    · subst hk
      simp [matrixAux_90]
    · simp [matrixAux_90, hk]
  · push Not at hn
    rw [valueEqZero_178 _ hn, valueEqZero_178 _ hn, ite_eq_right_iff.2 fun e => absurd e.symm (hn l)]
/-- 改写后证明finsuppSingle_7。 -/
theorem coeffLinearIndependent {σ : Type} {w : Matrix σ A (WittField p)} (hw : OrthonormalCond w) (α : σ) :
    (finsuppSingle_7 (w α)).IsUnitRealZMODCondCond := by
  have ne : (fun l => (w α l).coeff 0) ≠ 0 := LinearIndependent.ne_zero α hw
  obtain ⟨l, hl⟩ := Function.ne_iff.1 ne
  exact ⟨matA57 A l, by rw [finsuppFinsetSumApplyEq]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩
omit [Fintype A] in
/-- 分情形证明OrthonormalCond。 -/
theorem subfieldToFun [NeZero p] {σ : Type} [DecidableEq A] (l : A) (t : (PFC p)ˣ)
    {w : Matrix σ A (WittField p)}
    (hw : OrthonormalCond w) : OrthonormalCond (matrixAux_90 l t w) := by
  let f : (A → PFC p) →ₗ[PFC p] (A → PFC p) :=
    { toFun := fun v k => if k = l then (t : PFC p) * v k else v k
      map_add' := fun v v' => funext fun k => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun v v' e => funext fun k => by
    have algMap6 := congrFun e k
    by_cases hk : k = l
    · subst hk
      simpa [f] using algMap6
    · simpa [f, hk] using algMap6
  have mvPIffEval : (fun α k => (matrixAux_90 l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, matrixAux_90, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, matrixAux_90, hk]
  unfold OrthonormalCond
  rw [mvPIffEval]
  exact hw.map' f ker
end NameKind
end LamSubmCond_4
open LamSubmCond_4 in
/-- 分情形证明LamSubmCond_4。 -/
theorem moveLam : LamSubmCond_4 := by
  intro dataAux_12 move p _ _ W _ D S U lam m hU hI ok R A _ _ Z h g l hZImpl hg0 hgh hCenterEqTop σ _ w a t hw
  set H := act4 m Z with hP3
  have hH := dataAux_12 p m Z hZImpl
  let B : Matrix σ A (WittField p) → R.Ω.F := fun u => ResGeo.boxSum Finset.univ fun α =>
    ResGeo.boxSum Finset.univ fun j : Fin (m + 1) =>
        a (α, j) • R.Λ.line (finsuppSingle_7 (u α)) ((j : ℕ) + 1)
  have hj : ∀ j : Fin (m + 1), (j : ℕ) + 1 ≤ m + 1 := fun j => by omega
  have hv0Aux : ∀ r : A → WittField p, finsuppSingle_7 r 0 = 0 := fun r => valueEqZero_178 r fun k => matrixNeZero_5 k
  have term : ∀ u : Matrix σ A (WittField p), OrthonormalCond u → ∀ α (j : Fin (m + 1)),
      H • isHomA R.hφ (R.Λ.line (finsuppSingle_7 (u α)) ((j : ℕ) + 1)) =
        h • isHomA R.hφ (R.X.a g • R.Λ.line (finsuppSingle_7 (u α)) ((j : ℕ) + 1)) := by
    intro u hu α j
    rw [R.Λ.hSubmSubfieldEq g _ _ (hv0Aux _) (coeffLinearIndependent hu α) (hj j) hg0 hgh]
    refine move p W D S U lam m hU hI ok R h H g _ _ (hv0Aux _) (coeffLinearIndependent hu α)
        (hj j) hg0 hgh ?_
    intro n hn
    by_cases hk : ∃ k, matA57 A k = n
    · obtain ⟨k, rfl⟩ := hk
      rw [hH k, hCenterEqTop k]
    · push Not at hk
      exact absurd (valueEqZero_178 _ hk) hn
  have expand : ∀ u : Matrix σ A (WittField p), OrthonormalCond u →
      actSpan R Z u a = isHomA (R.hφ.comp (W.rank_act h)) (R.X.a g • B u) := by
    intro u hu
    show H • _ = h • isHomA R.hφ (R.X.a g • B u)
    simp only [B, spanEq_96, lineEqAux]
    show isHomA (W.rank_act H) _ = isHomA (W.rank_act h) (isHomA R.hφ _)
    simp only [ResGeo.span16, FMS.cone2]
    refine congrArg _ (funext fun α => congrArg _ (funext fun j => congrArg _ ?_))
    exact term u hu α j
  have pull : ∀ (TrdegOverCondition : ℕ) (s : (PFC p)ˣ) (Y : R.Ω.F),
      sgSub ((factorialMatrixMatrix R h g (matA57 A l)).tor p TrdegOverCondition s) • isHomA (R.hφ.comp (W.rank_act h))
          (R.X.a g • Y) =
        isHomA (R.hφ.comp (W.rank_act h)) (R.X.a g •
            (sgSub ((R.X.nlA (matA57 A l)).tor p TrdegOverCondition s) • Y)) := by
    intro TrdegOverCondition s Y
    have maxE : factorialMatrixMatrix R h g (matA57 A l) =
        MatMod.map (R.hφ.comp (W.rank_act h)) (R.X.sf8 g (R.X.nlA (matA57 A l))) := rfl
    rw [maxE, ← MatMod.unitsEqTor _ (R.hφ.comp (W.rank_act h)), ← isHomEqSgSub, smul_smul, ← R.X.torEqSF,
        mul_smul]
  have line : ∀ i : σ × Fin (m + 1), AtTopCond_2 p
      (fun TrdegOverCondition => sgSub ((R.X.nlA (matA57 A l)).tor p TrdegOverCondition (adjoinRoot TrdegOverCondition t)) •
        R.Λ.line (finsuppSingle_7 (w i.1)) ((i.2 : ℕ) + 1))
      (R.Λ.line (finsuppSingle_7 (matrixAux_90 l t w i.1)) ((i.2 : ℕ) + 1)) := by
    intro i
    rw [updateEq_13]
    exact R.Λ.hJLeAdd _ t _ _ (matrixNeZero_5 l) (hv0Aux _) (coeffLinearIndependent hw i.1) (hj i.2)
  choose c hc using line
  set C : ℝ := ∑ i, |c i| with hC
  set mat19 : ℝ := ∑ i, (a i : ℝ) with isCoprimeAlgebraMap_2
  have hC0Aux : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hci : ∀ i, c i ≤ C := fun i =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i))
  have hai : ∀ i, (a i : ℝ) ≤ mat19 := fun i =>
    Finset.single_le_sum (f := fun i => (a i : ℝ)) (fun i _ => (a i).2) (Finset.mem_univ i)
  refine ⟨(Finset.univ : Finset σ).card *
      ((Finset.univ : Finset (Fin (m + 1))).card * (mat19 * C)), ?_⟩
  filter_upwards [eventually_all.2 hc] with TrdegOverCondition hD
  have hpD : (0 : ℝ) < (p : ℝ) ^ TrdegOverCondition := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have hCD : 0 ≤ C / (p : ℝ) ^ TrdegOverCondition := div_nonneg hC0Aux hpD.le
  rw [expand w hw, expand _ (subfieldToFun l t hw), pull]
  refine (isHomIff _).2 (SuccH.smul _ ?_)
  simp only [B, spanEq_96, lineEqAux]
  have inner : ∀ α, SuccH
      (ResGeo.boxSum Finset.univ fun j : Fin (m + 1) => a (α, j) •
        (sgSub ((R.X.nlA (matA57 A l)).tor p TrdegOverCondition (adjoinRoot TrdegOverCondition t)) • R.Λ.line (finsuppSingle_7 (w α))
            ((j : ℕ) + 1)))
      (ResGeo.boxSum Finset.univ fun j : Fin (m + 1) => a (α, j) •
        R.Λ.line (finsuppSingle_7 (matrixAux_90 l t w α)) ((j : ℕ) + 1))
      ((Finset.univ : Finset (Fin (m + 1))).card * (mat19 * (C / (p : ℝ) ^ TrdegOverCondition))) := by
    intro α
    refine spanUniv16 _ fun j => ?_
    refine (eqOrNeNNReal ((hD (α, j)).mono (div_le_div_of_nonneg_right (hci _) hpD.le)) _).mono ?_
    exact mul_le_mul_of_nonneg_right (hai _) hCD
  refine (spanUniv16 _ inner).mono (le_of_eq ?_)
  ring
end Arithmetic.AllDegreesForm.FibreTransport
end
end

/- P.M78430 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 由v.mapRange构造existsPresheafStalk。 -/
private def existsPresheafStalk (v : IsUnitRealZMODCondCarrier p) : ℕ →₀ PFC p := v.mapRange WittVector.constantCoeff (map_zero _)
/-- 由ZMod.castHom构造mvPolyValuation。 -/
private def mvPolyValuation (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* PFC p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (PFC p)
/-- 逐点定义subfieldAux_79。 -/
private def subfieldAux_79 (g : stabPow p m) : (ℕ →₀ PFC p) →ₗ[PFC p] (ℕ →₀ PFC p) :=
  Finsupp.linearCombination (PFC p) fun l => (g.1 (bVec l)).mapRange (mvPolyValuation p m) (map_zero _)
/-- 改写后证明mvPolyValuation恒等式。 -/
private theorem subfieldEq_9 (x : ZMod (p ^ (m + 1))) : mvPolyValuation p m x = (x.val : PFC p) := by
  rw [mvPolyValuation, ZMod.castHom_apply, ZMod.cast_eq_val]
/-- 用归纳法证明subfieldAux_79恒等式。 -/
private theorem subfieldEqMapRange (g : stabPow p m) (a : VecPow p m) :
    subfieldAux_79 g (a.mapRange (mvPolyValuation p m) (map_zero _)) =
        (g.1 a).mapRange (mvPolyValuation p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [Finsupp.mapRange_add (map_add _), map_add, hx, hy, map_add,
        Finsupp.mapRange_add (map_add _)]
  | single l c =>
    rw [Finsupp.mapRange_single, subfieldAux_79, Finsupp.linearCombination_single]
    have : (Finsupp.single l c : VecPow p m) = c • bVec l := by simp
    rw [this, map_smul]
    ext k
    simp [map_mul]
/-- 用外延性验证subfieldAux_79恒等式。 -/
private theorem subfieldEqX (g : stabPow p m) (x : ℕ →₀ PFC p) :
    subfieldAux_79 g⁻¹ (subfieldAux_79 g x) = x := by
  have : (subfieldAux_79 g⁻¹).comp (subfieldAux_79 g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l c => ?_
    have e : subfieldAux_79 g (Finsupp.single l c) =
        c • (g.1 (bVec l)).mapRange (mvPolyValuation p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, LinearMap.id_apply, e, map_smul, subfieldEqMapRange]
    have : (g⁻¹).1 (g.1 (bVec l)) = bVec l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    rw [this]
    ext k
    simp [Finsupp.single_apply]
  exact congrArg (fun f : (ℕ →₀ PFC p) →ₗ[PFC p] (ℕ →₀ PFC p) => f x) this
/-- 用外延性验证existsPresheafStalk恒等式。 -/
private theorem reduceEq_2 (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) : existsPresheafStalk (sumMvPoly g v) =
    subfieldAux_79 g (existsPresheafStalk v) := by
  unfold existsPresheafStalk
  rw [subfieldAux_79, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by intros; simp),
    sumMvPoly]
  ext k
  simp only [Finsupp.mapRange_apply, Finsupp.sum_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun l _ => ?_
  rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mvPolyAux_30,
      Finsupp.mapRange_apply,
    Finsupp.mapRange_apply, map_mul, map_natCast, subfieldEq_9]
/-- 化简后证明existsPresheafStalk的等价刻画。 -/
private theorem iffWittVectorConstantCoeff (v : IsUnitRealZMODCondCarrier p) : v.IsUnitRealZMODCondCond ↔ existsPresheafStalk v ≠ 0 := by
  constructor
  · rintro ⟨l, hl⟩ h
    have := (hl.map (WittVector.constantCoeff : WittField p →+* PFC p)).ne_zero
    exact this (by simpa [existsPresheafStalk] using DFunLike.congr_fun h l)
  · intro h
    obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 h
    exact ⟨l, WittVector.isUnit_of_coeff_zero_ne_zero _ (by simpa [existsPresheafStalk] using hl)⟩
/-- 改写后证明sumMvPoly。 -/
private theorem dFunLikeCongrFun (g : stabPow p m) {v : IsUnitRealZMODCondCarrier p} (hvAux : v.IsUnitRealZMODCondCond) :
    (sumMvPoly g v).IsUnitRealZMODCondCond := by
  rw [iffWittVectorConstantCoeff] at hvAux ⊢
  intro h
  rw [reduceEq_2] at h
  exact hvAux (by rw [← subfieldEqX g (existsPresheafStalk v), h, map_zero])
/-- 由succ_ne_zero推出matA57非零。 -/
private theorem matrixNeZero_5 {A : Type} [Fintype A] (k : A) : matA57 A k ≠ 0 := Nat.succ_ne_zero _
/-- 化简后证明finsuppSingle_7恒等式。 -/
private theorem finsuppFinsetSumApplyEq {A : Type} [Fintype A] (r : A → WittField p) (k : A) :
    finsuppSingle_7 r (matA57 A k) = r k := by
  classical
  simp [finsuppSingle_7, Finsupp.finsetSum_apply, Finsupp.single_apply, (matA57 A).injective.eq_iff]
/-- 化简后证明finsuppSingle_7为零。 -/
private theorem valueEqZero_178 {A : Type} [Fintype A] (r : A → WittField p) {l : ℕ}
    (hl : ∀ k, matA57 A k ≠ l) :
    finsuppSingle_7 r l = 0 := by
  classical
  simp [finsuppSingle_7, Finsupp.finsetSum_apply, hl]
/-- 改写后证明finsuppSingle_7。 -/
private theorem coeffNeZero_3 {A σ : Type} [Fintype A] {w : Matrix σ A (WittField p)}
    (hw : OrthonormalCond w) (α : σ) :
    (finsuppSingle_7 (w α)).IsUnitRealZMODCondCond := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (hw.ne_zero α)
  exact ⟨matA57 A k, by rw [finsuppFinsetSumApplyEq]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hk⟩
/-- 整理多项式得WittField。 -/
private theorem powDvdZMod_2 (n : ℤ) :
    (p : WittField p) ^ (m + 1) ∣ (((n : ZMod (p ^ (m + 1))).val : ℕ) : WittField p) - (n : WittField p) := by
  have e : (((n : ZMod (p ^ (m + 1))).val : ℕ) : WittField p) =
      (((n : ZMod (p ^ (m + 1))).val : ℤ) : WittField p) := by
    norm_cast
  refine ⟨-((n / ((p ^ (m + 1) : ℕ) : ℤ) : ℤ) : WittField p), ?_⟩
  rw [e, ZMod.val_intCast, Int.emod_def]
  push_cast
  ring
omit [Fact p.Prime] in
/-- 化简后证明和式恒等式。 -/
private theorem submSubfieldEq_7 {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) (β : A) :
    (∑ γ, c γ • (bVec (matA57 A γ) : VecPow p m)) (matA57 A β) = c β := by
  classical
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, (matA57 A).injective.eq_iff]
omit [Fact p.Prime] in
/-- 化简后证明和式为零。 -/
private theorem submSubfieldEqZero_3 {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) {l : ℕ}
    (hl : ∀ β, matA57 A β ≠ l) :
    (∑ γ, c γ • (bVec (matA57 A γ) : VecPow p m)) l = 0 := by
  classical
  simp [Finsupp.finsetSum_apply, hl]
/-- 改写后证明sumMvPoly恒等式。 -/
private theorem finsuppSingleEqMvPoly (g : stabPow p m) {A : Type} [Fintype A] (r : A → WittField p) :
    sumMvPoly g (finsuppSingle_7 r) = ∑ k, r k • mvPolyAux_30 (g.1 (bVec (matA57 A k))) := by
  rw [sumMvPoly, finsuppSingle_7, ← Finsupp.sum_finsetSum_index (h := fun l x => x • mvPolyAux_30 (g.1 (bVec l)))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  exact Finset.sum_congr rfl fun k _ => Finsupp.sum_single_index (zero_smul _ _)
section PhaseMapZeroEvenPhaseData
variable {A A' σ : Type} [Fintype A] [Fintype A'] (g : stabPow p m) (L : Matrix A A' ℤ)
  (hg : ∀ k, g.1 (bVec (matA57 A k)) = ∑ β,
      (L k β : ZMod (p ^ (m + 1))) • (bVec (matA57 A' β) : VecPow p m))
include hg
/-- 改写后证明sumMvPoly为零。 -/
private theorem finsuppSingleEqZero (r : A → WittField p) {l : ℕ} (hl : ∀ β, matA57 A' β ≠ l) :
    sumMvPoly g (finsuppSingle_7 r) l = 0 := by
  rw [finsuppSingleEqMvPoly, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finsupp.smul_apply, mvPolyAux_30, Finsupp.mapRange_apply, hg, submSubfieldEqZero_3 _ hl]
  simp
/-- 分情形证明sumMvPoly。 -/
private theorem finsuppSingleRealZMODCond (w : Matrix σ A (WittField p)) (α : σ) :
    (sumMvPoly g (finsuppSingle_7 (w α))).RealZMODCond (m + 1) (finsuppSingle_7 ((w * L.map (Int.cast : ℤ → WittField p)) α)) := by
  intro l
  by_cases hl : ∃ β, matA57 A' β = l
  · obtain ⟨β, rfl⟩ := hl
    rw [finsuppFinsetSumApplyEq, Matrix.mul_apply, finsuppSingleEqMvPoly, Finsupp.finsetSum_apply,
        ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, mvPolyAux_30, Finsupp.mapRange_apply, hg, submSubfieldEq_7,
        Matrix.map_apply, ← mul_sub]
    exact Dvd.dvd.mul_left (powDvdZMod_2 _) _
  · simp only [not_exists] at hl
    rw [finsuppSingleEqZero g L hg _ hl, valueEqZero_178 _ hl, sub_zero]
    exact dvd_zero _
end PhaseMapZeroEvenPhaseData
/-- 用反证法证明LamSubmCond_8。 -/
theorem specMove : LamSubmCond_8 := by
  intro spec move names p _ _ W _ D S U lam m hU hI ok R A A' σ _ _ _ _ _ Z L w a hZImpl hLogDerivIdealSheafIterateLePow hw
  obtain ⟨g, g0A, submAux_71, hg⟩ := names p m Z L hZImpl hLogDerivIdealSheafIterateLePow
  have image : ∀ k, moveVar (act4 m Z) (isHomE (Function.Embedding.refl ℕ) (g.1 (bVec (matA57 A k)))) =
      fun ω => ∑ β, (L k β : ZMod (p ^ (m + 1))) * Z β ω := by
    intro k
    rw [hg k, isHomE, ResGeo.SuppIsDns.fromBlocks3]
    funext ω
    simp only [moveVar, Function.comp_apply, ResGeo.degNeEval]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← spec p m Z hZImpl β]
    rfl
  unfold actSpan
  rw [ResGeo.span2, ResGeo.span2]
  refine congrArg _ (funext fun α => ?_)
  rw [ResGeo.span2, ResGeo.span2]
  refine congrArg _ (funext fun j => ?_)
  rw [smul_comm _ (a (α, j)), smul_comm _ (a (α, j))]
  congr 1
  have hv0Aux : finsuppSingle_7 (w α) 0 = 0 := valueEqZero_178 _ matrixNeZero_5
  have hvU := coeffNeZero_3 hw α
  have hj : (j : ℕ) + 1 ≤ m + 1 := by omega
  have compat : ∀ l, finsuppSingle_7 (w α) l ≠ 0 →
      moveVar (act4 m fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω)
              (isHomE (Function.Embedding.refl ℕ) (bVec l : VecPow p m)) =
        moveVar (act4 m Z) (isHomE (Function.Embedding.refl ℕ) (g.1 (bVec l))) := by
    intro l hl
    obtain ⟨k, rfl⟩ : ∃ k, matA57 A k = l := by
      by_contra hn
      exact hl (valueEqZero_178 _ fun k hk => hn ⟨k, hk⟩)
    rw [spec p m _ hLogDerivIdealSheafIterateLePow k, image k]
  rw [move p W D S U lam m hU hI ok R (act4 m Z) _ g (finsuppSingle_7 (w α)) _ hv0Aux hvU hj g0A submAux_71 compat,
    R.Λ.congr _ _ _ (finsuppSingleEqZero g L hg _ matrixNeZero_5) (valueEqZero_178 _ matrixNeZero_5)
      (dFunLikeCongrFun g hvU) hj (finsuppSingleRealZMODCond g L hg w α)]
end Arithmetic.AllDegreesForm.FibreTransport
end
end
