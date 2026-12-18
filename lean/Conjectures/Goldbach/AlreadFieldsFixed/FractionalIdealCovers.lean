import Conjectures.Goldbach.AlreadFieldsFixed.HomogeneousProducts
import Conjectures.Goldbach.AlreadFieldsFixed.WittTaylorExpansion
import Conjectures.Goldbach.AlreadFieldsFixed.DegreeOneTransfer
import Conjectures.Goldbach.AlreadFieldsFixed.SaturatedWittSubgroups

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 从分式理想得到覆盖条件，并对所需的维数作估计。 -/

/- P.M35784 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps
open MvPolynomial NumberField Module Height Arithmetic.V modularCard
open AbcStatement (ht)
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Arithmetic.V.FinitePlaceCoreTheory (FrameTopSideSideData PrimeWittVectorCond_4)
open Arithmetic.V.CharZeroH (Frames evalIff AevalElimCond_2 CharZeroAlgIndependent_2 Dominates)
/-- 取对数定义logFinrank。 -/
def logFinrank (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  (1 + Real.log (finrank ℚ F)) ^ B + logRootDiscr F
/-- 要求所需的u存在。 -/
def NumFieldFinitePlaceCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ)
    (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ varLocalHeight u ≤
      3 * (∑ᶠ w, n w) / finrank ℚ F + 2 * cfAux_2 F ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A
/-- 要求所需的u存在。 -/
def NumFieldInfinitePlaceCond_13 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : InfinitePlace F → ℝ),
    (∀ w, 0 ≤ n w) →
  ∃ u : F, ht u ≤ (∑ w : InfinitePlace F, w.mult * n w) / finrank ℚ F + 4 * cfAux_2 F ∧
    ∀ w : InfinitePlace F, n w + 1 ≤ -Real.log (w u) ∧ -Real.log (w u) ≤ n w + 3
/-- 要求所需的S存在。 -/
def MatFld : Prop := ∀ (X : FieldCharZeroCharZeroContractionData), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, matrixDet_2 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ,
        ∃ e : ℕ,
      ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ,
          ∀ (F : Type) [Field F] [NumberField F] (z : PtA X.K F) (J : ℝ),
        (∀ g ∈ G, g ∈ z.A) → logFinrank B' F ≤ ρ * J → (∀ y ∈ S, ht (z.val y) ≤ ρ * J) →
        (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
        δ * finrank ℚ F * J ≤ infinitePlaceMult (fun β => z.val (matrixDet_2 X.D (ξ β)))
            (fun β i => z.val (ξ β i)) a b →
        MvPolyAevalCond_2 e (c * J) fun i => z.val (X.T i)
section Descent
variable {P : AbcStatement.Pair} (𝒰 : Frames P)
end Descent
/-- 要求秩恒等式。 -/
def NumFieldLogFinrankCond : Prop := ∀ (F : Type) [Field F] [NumberField F], logFinrank 1 F = cfAux_2 F ∧
  ∀ B : ℕ, 1 ≤ logFinrank B F ∧ sizeMvPoly B F = B * logFinrank B F ∧ ∀ B', B ≤ B' → logFinrank B F ≤
      logFinrank B' F
/-- 要求该结论。 -/
def SideCond : Prop := NumFieldFractionalIdealCond_2 → NumFieldFinitePlaceCond_2
/-- 要求该结论。 -/
def TaylorExpansionCond_2 : Prop := NumFieldFractionalIdealCond → NumFieldInfinitePlaceCond_13
end Arithmetic.AllDegreesForm.UniformVojtaSteps
end
noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.submoduleMatrix.RationalPointAux modularCard
open AbcStatement (ht)
open Arithmetic.V.DegreeOneTransfer (specialize SubmodDenCond MvPDen MvPolyIsHomogCond_5)
/-- 汇集logA、small等数据。 -/
structure NumFieldDenMvPolyMonData {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k B : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F)
    (τ : α ⊕ β → ℝ) (M : 𝓞 F) :
    Prop where
  logA : logFinrank B F ≤ ρ * J
  small : ∀ g, varLocalHeight (c g) ≤ ρ * J
  size : ∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ k
  denNeZero : derivationAux_2 c (z ∘ .inl) den ≠ 0
  rel : ∀ l, derivationAux_2 c (z ∘ .inl) den * z (.inr l) = derivationAux_2 c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ logNorm M ≤ k * J
/-- 要求所需的ρ存在。 -/
def BirationalData : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
    (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E : ℕ), 0 < n → ∀ r > (0 : ℝ),
      ∃ ρ > (0 : ℝ), ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumFieldDenMvPolyMonData den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * logNorm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittVectorSubfieldCarrier p), k < p → IsUnit (s M) →
      aevalEqInl p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      SubmodDenCond p _ n (specialize (s ∘ c) den)
          (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    MvPolyIsHomogCond_5 κ (r * J) fun i => z (.inl (e i))
/-- 要求所需的a存在。 -/
def NumFieldCond_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : 𝓞 F) (X : ℝ), g ≠ 0 →
    2 * cfAux_2 F ≤ X →
  ∃ a : 𝓞 F, varLocalHeight a ≤ X + 1 ∧ X - 1 ≤ logNorm (1 + a * g)
/-- 要求所需的δ存在。 -/
def NumFieldTraceCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ δ : 𝓞 F, δ ≠ 0 ∧ varLocalHeight δ ≤
    3 * cfAux_2 F ∧
  ∀ x : F, (∀ y : 𝓞 F, ∃ m : ℤ, Algebra.trace ℚ F (x * y) = m) → ∃ x' : 𝓞 F, (x' : F) = δ * x
/-- 由Fin构造ArithCarrier_2。 -/
abbrev ArithCarrier_2 (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 3 ⊕ μ ⊕ μ × μ × Bool
/-- 定义mvPolyAux_28的取值规则。 -/
def mvPolyAux_28 {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α)
    (E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Unit ⊕ μ × μ → MvPolynomial (ArithCarrier_2 α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl _) => X (.inr (.inl 1)) - (1 + X (.inr (.inl 0)) * rename (.inl ∘ .inl) den ^ E)
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 2)) * X (.inr (.inr (.inr (b, i, false)))))
/-- 定义inrInl_5的取值规则。 -/
def inrInl_5 {α β μ : Type} (u : α) : ℕ → ArithCarrier_2 α β μ
  | 0 => .inr (.inl 1)
  | 1 => .inl (.inl u)
  | _ => .inr (.inl 2)
/-- 定义该量的取值规则。 -/
def arithmeticAllDegreesForm_11 (a G : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a
  | _ => G
/-- 要求所需的n存在。 -/
def NumFieldInfinitePlaceCond_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ζ : Type) [Fintype ζ] (z : ζ → F)
    (ν : ℝ),
  ∑ i, ht (z i) + 2 * cfAux_2 F ≤ ν → ∃ (n : Bool → 𝓞 F) (w : Bool → ζ → 𝓞 F),
    (∀ s, n s ≠ 0 ∧ varLocalHeight (n s) ≤ ν ∧ ∀ i, (w s i : F) = n s * z i ∧ varLocalHeight (w s i) ≤ ν) ∧
    (∀ v : InfinitePlace F, (∀ i, v (z i) ≤ 1) → ν - 2 ≤ Real.log (v (n true : F))) ∧
    ∀ S : Finset (FinitePlace F), (∀ v ∈ S, ∀ i, v (z i) ≤ 1) →
      ∑ v ∈ S, -Real.log (v (n false : F)) ≤ finrank ℚ F * (2 * cfAux_2 F)
/-- 要求所需的y存在。 -/
def NumFieldCardCond_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (φ : Type) [Fintype φ] (x : φ → F),
  ∃ y : φ → 𝓞 F, (∀ f, varLocalHeight (y f) ≤ (Fintype.card φ + 2) * cfAux_2 F) ∧
    ∀ (v : InfinitePlace F) f, v (x f) ≤ v (∑ f', y f' * x f')
/-- 要求所需的g存在。 -/
def NumFieldUnivCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (φ : Type) [Fintype φ] (x : φ → F),
  ∃ (g : φ → 𝓞 F) (U M μ : 𝓞 F), U ≠ 0 ∧ M ≠ 0 ∧ varLocalHeight M ≤ 4 * cfAux_2 F ∧
    (∀ a ∈ U :: μ :: (Finset.univ.toList.map g), varLocalHeight a ≤ ∑ f,
        ht (x f) + (Fintype.card φ + 5) * cfAux_2 F) ∧
    (M : F) = U * (∑ f, g f * x f + μ) ∧ ∀ (w : FinitePlace F) f, w (U * x f) ≤ 1
/-- 要求所需的N存在。 -/
def NumRk10 : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), cfAux_2 F ≤ J →
        (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ varLocalHeight (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ varLocalHeight (w f s i) ≤ ν) ∧
      (∀ f, varLocalHeight (y f) ≤ ν' ∧ varLocalHeight (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ varLocalHeight U ≤
          N * J ∧ M ≠ 0 ∧
      varLocalHeight M ≤ N * cfAux_2 F ∧ varLocalHeight μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + infinitePlaceMult_2 β a b / finrank ℚ F ≤ logNorm U + N * cfAux_2 F
/-- 要求NumFieldCond_5。 -/
def ProCondBirationalDataCond : Prop := NumFieldFractionalIdealCond_2 → NumFieldCond_5
/-- 要求NumFieldTraceCond_2。 -/
def ProCond_4 : Prop := NumFieldFractionalIdealCond → NumFieldTraceCond_2
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_61 : Prop := NumFieldFractionalIdealCond → NumFieldInfinitePlaceCond_5
/-- 要求NumFieldCardCond_10。 -/
def ArithAllDegreesFormCond_70 : Prop := NumFieldFractionalIdealCond_2 → NumFieldCardCond_10
/-- 要求NumFieldUnivCond。 -/
def ArithAllDegreesFormCond_76 : Prop := NumFieldFractionalIdealCond_2 → NumFieldFractionalIdealCond → NumFieldUnivCond
end Arithmetic.AllDegreesForm.UniformVojtaSteps
end
end

/- P.M96875 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps
open NumberField Module modularCard
namespace ProCondBirationalDataCond
/-- 改写后证明logRootDiscr非负。 -/
theorem valueNonneg_11 (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscr F := by
  unfold logRootDiscr
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
/-- 由多项式不等式推出对数的上界。 -/
theorem logLeMul_8 (F : Type) [Field F] [NumberField F] :
    Real.log (3 * finrankExp F) ≤ 2 * cfAux_2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL := valueNonneg_11 F
  have hl : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h6Aux : Real.log 6 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]; nlinarith [Real.exp_one_gt_d9]
  have e : 3 * finrankExp F = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F) := by
    unfold finrankExp; ring
  rw [e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  unfold cfAux_2
  push_cast
  nlinarith [mul_nonneg hl hL]
/-- 由线性关系推出和式的上界。 -/
theorem addLeNorm {z : ℂ} {c r : ℝ} (hc : 0 ≤ c) (h : ‖(c : ℂ) - z‖ ≤ r) :
    1 + c - r ≤ ‖1 + z‖ ∧ ‖z‖ ≤ c + r := by
  constructor
  · have h1 : c - z.re ≤ ‖(c : ℂ) - z‖ := by
      have := Complex.re_le_norm ((c : ℂ) - z)
      simpa using this
    have h2 : (1 + z).re ≤ ‖1 + z‖ := Complex.re_le_norm _
    simp at h2
    linarith
  · calc ‖z‖ = ‖(c : ℂ) - ((c : ℂ) - z)‖ := by ring_nf
      _ ≤ ‖(c : ℂ)‖ + ‖(c : ℂ) - z‖ := norm_sub_le _ _
      _ ≤ c + r := by rw [Complex.norm_real, Real.norm_of_nonneg hc]; linarith
/-- 分情形证明差恒等式。 -/
theorem mixedEmbeddingEqEmbedding {F : Type} [Field F] [NumberField F] (c : InfinitePlace F → ℝ) (b : F)
    (w : InfinitePlace F) :
    mixedEmbedding.normAtPlace w
        (((fun v => c v.1, fun v => (c v.1 : ℂ)) :
            mixedEmbedding.mixedSpace F) - mixedEmbedding F b) =
      ‖(c w : ℂ) - w.embedding b‖ := by
  by_cases hw : w.IsReal
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hw]
    simp only [Prod.fst_sub, Pi.sub_apply, mixedEmbedding.mixedEmbedding_apply_isReal]
    rw [← InfinitePlace.embedding_of_isReal_apply hw, ← Complex.ofReal_sub, Complex.norm_real]
  · rw [InfinitePlace.not_isReal_iff_isComplex] at hw
    rw [mixedEmbedding.normAtPlace_apply_of_isComplex hw]
    simp only [Prod.snd_sub, Pi.sub_apply, mixedEmbedding.mixedEmbedding_apply_isComplex]
/-- 改写后证明所需的a存在。 -/
theorem genEqEval {F : Type} [Field F] [NumberField F] (hcov : NumFieldFractionalIdealCond_2) {g : 𝓞 F}
    (hg : g ≠ 0) (t : ℝ) :
    ∃ a : 𝓞 F, ∀ w : InfinitePlace F,
      ‖((t * w (g : F) : ℝ) : ℂ) - w.embedding ((a * g : 𝓞 F) : F)‖ ≤
          finrankExp F * w (g : F) := by
  have hg' : (g : F) ≠ 0 := by exact_mod_cast hg
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (g : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hg'
  have hN : ∀ w : InfinitePlace F, 0 < w (g : F) := fun w => w.pos_iff.mpr hg'
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F,
      w (g : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨u, hu, aevalAux_80⟩ := hcov F I (fun w => w (g : F)) hI0 hN hnorm
    (fun v => t * v.1 (g : F), fun v => ((t * v.1 (g : F) : ℝ) : ℂ))
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp hu
  refine ⟨a, fun w => ?_⟩
  have h := aevalAux_80 w
  rw [mixedEmbeddingEqEmbedding (fun v => t * v (g : F))] at h
  simpa [Algebra.smul_def] using h
end ProCondBirationalDataCond
open ProCondBirationalDataCond in
/-- 由多项式不等式推出该结论。 -/
theorem hgFinrankExp : ProCondBirationalDataCond := by
  intro hcov F _ _ g X hg hX
  have hg' : (g : F) ≠ 0 := by exact_mod_cast hg
  have hμ : 0 < finrankExp F := by
    unfold finrankExp
    have : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    positivity
  have hfe : 0 ≤ cfAux_2 F := by
    unfold cfAux_2
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have := Real.log_nonneg hd
    have := valueNonneg_11 F
    positivity
  have h3μ : 3 * finrankExp F ≤ Real.exp X := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 * finrankExp F)]
    exact Real.exp_le_exp.mpr ((logLeMul_8 F).trans hX)
  have hE := Real.exp_pos X
  obtain ⟨a, ha⟩ := genEqEval hcov hg (Real.exp X)
  have hN : ∀ w : InfinitePlace F, 0 < w (g : F) := fun w => w.pos_iff.mpr hg'
  have hb : ∀ w : InfinitePlace F, Real.exp X / 2 * w (g : F) ≤ w ((1 + a * g : 𝓞 F) : F) ∧
      w (a : F) ≤ Real.exp (X + 1) := by
    intro w
    have hw := hN w
    obtain ⟨h1, h2⟩ := addLeNorm (by positivity) (ha w)
    have e1 : ((1 + a * g : 𝓞 F) : F) = 1 + ((a * g : 𝓞 F) : F) := by push_cast; ring
    have hm : ‖w.embedding ((a * g : 𝓞 F) : F)‖ = w (a : F) * w (g : F) := by
      rw [InfinitePlace.norm_embedding_eq]; push_cast; rw [map_mul]
    constructor
    · rw [← InfinitePlace.norm_embedding_eq w ((1 + a * g : 𝓞 F) : F), e1, map_add, map_one]
      nlinarith
    · rw [hm] at h2
      have h4 : w (a : F) ≤ Real.exp X + finrankExp F := by
        rw [← mul_le_mul_iff_of_pos_right hw]; linarith
      rw [Real.exp_add]
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨a, ?_, ?_⟩
  ·
    have hX1 : 0 ≤ X + 1 := by linarith
    show Real.log (max 1 (house ((a : 𝓞 F) : F))) ≤ X + 1
    rw [← Real.log_exp (X + 1)]
    refine Real.log_le_log (by positivity) (max_le (Real.one_le_exp hX1) ?_)
    show ‖canonicalEmbedding F (a : F)‖ ≤ _
    rw [canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply]
    exact (hb _).2
  ·
    have key : ∀ x : 𝓞 F, ∏ w : InfinitePlace F,
        w (x : F) ^ w.mult = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
      intro x
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
      push_cast; rfl
    have hK : 0 < Real.exp X / 2 := by positivity
    have hprodA : (Real.exp X / 2) ^ finrank ℚ F * |((Algebra.norm ℤ g : ℤ) : ℝ)| ≤
        |((Algebra.norm ℤ (1 + a * g) : ℤ) : ℝ)| := by
      rw [← key, ← key, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
          ← Finset.prod_mul_distrib]
      simp_rw [← mul_pow]
      gcongr with w
      exact (hb w).1
    have hg1 : (1 : ℝ) ≤ |((Algebra.norm ℤ g : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hg)
    have hpowA : 0 < (Real.exp X / 2) ^ finrank ℚ F := by positivity
    have hle : (Real.exp X / 2) ^ finrank ℚ F ≤ max 1 |((Algebra.norm ℤ (1 + a * g) : ℤ) : ℝ)| :=
      le_max_of_le_right (by nlinarith)
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have diffExp := Real.log_le_log hpowA hle
    rw [Real.log_pow, Real.log_div hE.ne' two_ne_zero, Real.log_exp] at diffExp
    show X - 1 ≤ Real.log (max 1 |((Algebra.norm ℤ (1 + a * g) : ℤ) : ℝ)|) / finrank ℚ F
    rw [le_div_iff₀ hd]
    have h2 : (X - 1) * finrank ℚ F ≤ finrank ℚ F * (X - Real.log 2) := by
      nlinarith [Real.log_two_lt_d9]
    linarith
end Arithmetic.AllDegreesForm.UniformVojtaSteps
end
noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps
open NumberField Height Module
open AbcStatement (ht)
open scoped nonZeroDivisors
namespace TaylorExpansionCond_2
/-- 分情形证明乘积至多为一。 -/
theorem prodLeOne_2 {α : Type*} {f : α → ℝ} (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) : ∏ᶠ a,
    f a ≤ 1 := by
  by_cases hf : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod f hf]
    exact Finset.prod_le_one₀ (fun _ _ => h0 _) fun _ _ => h1 _
  · rw [finprod_of_infinite_mulSupport hf]
/-- 改写后证明至多为一。 -/
theorem oneBound_9 {F : Type} [Field F] [NumberField F] (v : FinitePlace F) (x : 𝓞 F) :
    v (x : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal v) x
/-- 由线性关系推出商的上界。 -/
theorem logBound_115 {F : Type} [Field F] [NumberField F] (a : 𝓞 F) {m : ℕ} (hm : 0 < m)
    (ha : ∀ w : InfinitePlace F, w (a : F) ≤ m) : ht ((a : F) / m) ≤ Real.log m := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hm0 : (m : F) ≠ 0 := by exact_mod_cast hm.ne'
  have hx : ![(a : F), (m : F)] ≠ 0 := fun h => hm0 (by simpa using congrFun h 1)
  have hSumNonnegEq : ∀ w : InfinitePlace F, 0 ≤ ⨆ i, w (![(a : F), (m : F)] i) := fun w =>
    Real.iSup_nonneg fun _ => apply_nonneg _ _
  have hinf : ∀ w : InfinitePlace F, (⨆ i, w (![(a : F), (m : F)] i)) ≤ m := fun w =>
    ciSup_le fun i => by fin_cases i <;> simp [ha w, InfinitePlace.map_natCast]
  have hToAffineEqSubset : ∀ v : FinitePlace F, 0 ≤ ⨆ i, v (![(a : F), (m : F)] i) := fun v =>
    Real.iSup_nonneg fun _ => apply_nonneg _ _
  have hfin : ∀ v : FinitePlace F, (⨆ i, v (![(a : F), (m : F)] i)) ≤ 1 := fun v =>
    ciSup_le fun i => by
      fin_cases i
      · exact oneBound_9 v a
      · simpa using oneBound_9 v (m : 𝓞 F)
  have hH : mulHeight ![(a : F), (m : F)] ≤ (m : ℝ) ^ finrank ℚ F := by
    rw [NumberField.mulHeight_eq hx, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    calc _ ≤ (∏ w : InfinitePlace F, (m : ℝ) ^ w.mult) * 1 :=
          mul_le_mul (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (hSumNonnegEq w) _)
            fun w _ => pow_le_pow_left₀ (hSumNonnegEq w) (hinf w) _) (prodLeOne_2 hToAffineEqSubset hfin)
            (finprod_nonneg hToAffineEqSubset) (Finset.prod_nonneg fun _ _ => by positivity)
      _ = _ := mul_one _
  have diffExp : logHeight₁ ((a : F) / m) ≤ finrank ℚ F * Real.log m := by
    rw [logHeight₁_div_eq_logHeight, logHeight_eq_log_mulHeight, ← Real.log_pow]
    exact Real.log_le_log (mulHeight_pos _) hH
  unfold AbcStatement.ht
  rw [div_le_iff₀ hd]
  linarith
end TaylorExpansionCond_2
open TaylorExpansionCond_2 in
/-- 清分母后证明该结论。 -/
theorem finrankInfinitePlace : TaylorExpansionCond_2 := by
  intro hB F _ _ n hn
  set d : ℝ := (finrank ℚ F : ℝ) with hSubEqD
  set M : ℝ := (∑ w : InfinitePlace F, w.mult * n w) / d with infinitePlaceMult_12
  set μ : ℝ := finrankExp F with finrankExp_4
  have hd1Aux : 1 ≤ d := by
    have : 1 ≤ finrank ℚ F := Module.finrank_pos
    rw [hSubEqD]
    exact_mod_cast this
  have hd0Aux : 0 < d := by linarith
  have hLogEqBy : 0 ≤ Real.log d := Real.log_nonneg hd1Aux
  have hD : 0 ≤ logRootDiscr F := by
    unfold logRootDiscr
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      have : (discr F : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero F
      have h := Int.one_le_abs (discr_ne_zero F)
      exact_mod_cast h
    exact div_nonneg (Real.log_nonneg h1) (by positivity)
  have hLogEq_173 : Real.log μ = Real.log 2 + 2 * Real.log d + logRootDiscr F := by
    rw [finrankExp_4, finrankExp, Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (by norm_num)
      (by positivity), Real.log_pow, Real.log_exp]
    push_cast
    ring
  have hμ0 : 0 < μ := by rw [finrankExp_4, finrankExp]; positivity
  have hμ1 : 1 ≤ μ := by
    have : 0 ≤ Real.log μ := by rw [hLogEq_173]; have :=
                                  Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
    rwa [Real.log_nonneg_iff hμ0] at this
  have hsum : (∑ w : InfinitePlace F, (w.mult : ℝ)) = d := by
    rw [hSubEqD]; exact_mod_cast InfinitePlace.sum_mult_eq
  have hM0Aux : 0 ≤ M := div_nonneg (Finset.sum_nonneg fun w _ =>
      mul_nonneg (Nat.cast_nonneg _) (hn w)) hd0Aux.le
  have hnorm : ((FractionalIdeal.absNorm (1 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (M - n w) ^ w.mult := by
    rw [FractionalIdeal.absNorm_one]
    have h : ∏ w : InfinitePlace F, Real.exp (M - n w) ^ w.mult = 1 := by
      simp_rw [← Real.exp_nat_mul, ← Real.exp_sum]
      rw [Real.exp_eq_one_iff]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, infinitePlaceMult_12]
      field_simp
      ring
    rw [h]; simp
  obtain ⟨u₁, hu₁, hu⟩ := hB F 1 (fun w => Real.exp (M - n w)) one_ne_zero
      (fun _ => Real.exp_pos _) hnorm
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hu₁
  set m : ℕ := ⌈3 * μ * Real.exp (M + 1)⌉₊
  have hExpEqLeCeil_4 : 3 * μ * Real.exp (M + 1) ≤ m := Nat.le_ceil _
  have hm_lt : (m : ℝ) < 3 * μ * Real.exp (M + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hExpEqLeCeil_4
  have hm_pos : 0 < m := by exact_mod_cast hm0
  have hSingleEqFinsupp : 1 ≤ μ * Real.exp (M + 1) := by
    have : 1 ≤ Real.exp (M + 1) := Real.one_le_exp (by linarith)
    nlinarith
  have hLogEqBy_152 : Real.log 3 + Real.log μ + (M + 1) ≤ Real.log m := by
    have h := Real.log_le_log (by positivity) hExpEqLeCeil_4
    rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) hμ0.ne',
        Real.log_exp] at h
  have hLogEqBy_176 : Real.log m ≤ Real.log 4 + Real.log μ + (M + 1) := by
    have h4 : (m : ℝ) ≤ 4 * μ * Real.exp (M + 1) := by nlinarith
    have h := Real.log_le_log hm0 h4
    rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) hμ0.ne',
        Real.log_exp] at h
  have hLogEqBy_4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hLog3 := Real.log_two_lt_d9
  refine ⟨(algebraMap (𝓞 F) F a) / m, ?_, fun w => ?_⟩
  ·
    have ha : ∀ w : InfinitePlace F, w (algebraMap (𝓞 F) F a) ≤ m := by
      intro w
      refine (hu w).2.trans (le_trans ?_ hExpEqLeCeil_4)
      have : Real.exp (M - n w) ≤ Real.exp (M + 1) := Real.exp_le_exp.2 (by linarith [hn w])
      change 3 * μ * Real.exp (M - n w) ≤ _
      gcongr
    have hRkE := logBound_115 a hm_pos ha
    have hE : 1 + Real.log d + logRootDiscr F ≤ cfAux_2 F := by
      unfold cfAux_2
      nlinarith [mul_nonneg hLogEqBy hD]
    exact hRkE.trans (by linarith)
  ·
    have hAlgebraMapEq_131 : 0 < w (algebraMap (𝓞 F) F a) :=
      lt_of_lt_of_le (by change 0 < μ * Real.exp (M - n w); positivity) (hu w).1
    have hLogEqBy_170 : Real.log μ + (M - n w) ≤ Real.log (w (algebraMap (𝓞 F) F a)) := by
      have h := Real.log_le_log (by change 0 < μ * Real.exp (M - n w); positivity) (hu w).1
      change Real.log (μ * Real.exp (M - n w)) ≤ _ at h
      rwa [Real.log_mul hμ0.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    have hLogEqBy_133 : Real.log (w (algebraMap (𝓞 F) F a)) ≤ Real.log 3 + Real.log μ + (M - n w) := by
      have h := Real.log_le_log hAlgebraMapEq_131 (hu w).2
      change _ ≤ Real.log (3 * μ * Real.exp (M - n w)) at h
      rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) hμ0.ne',
        Real.log_exp] at h
    rw [map_div₀, InfinitePlace.map_natCast, Real.log_div hAlgebraMapEq_131.ne' hm0.ne']
    constructor <;> linarith
end Arithmetic.AllDegreesForm.UniformVojtaSteps
end
noncomputable section
namespace Arithmetic.Variants.BelowCond
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.submoduleMatrix.RationalPointAux modularCard
  Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open AbcStatement (ht)
open Arithmetic.V.DegreeOneTransfer (SubmodDenCond)
/-- 要求所需的t存在。 -/
def CardNumFieldCond_3 : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ],
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
      (∀ i, varLocalHeight (y i) ≤ Y) →
    L + Y + 20 * (Fintype.card μ + 1) * cfAux_2 F ≤ Real.log w →
    (∀ c : μ → 𝓞 F, (∀ i, varLocalHeight (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠
        0 ∧ ∀ b i,
      varLocalHeight (t b * y i + (w : 𝓞 F) * v b i) ≤
               Real.log w - L + 20 * (Fintype.card μ + 1) * cfAux_2 F ∧
      varLocalHeight (t b) ≤ 2 * Real.log w ∧ varLocalHeight (v b i) ≤ 2 * Real.log w
/-- 用幂运算定义cardMax。 -/
def cardMax (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ) : ℕ :=
  ⌈100 * (A + 2) * ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) ^ 2 * (max C 0 + 1)⌉₊
/-- 要求所需的n存在。 -/
def CardNumFieldCond : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ),
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), cfAux_2 F ≤ J →
        (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ varLocalHeight (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ varLocalHeight (w f s i) ≤ ν) ∧
      (∀ f, varLocalHeight (y f) ≤ ν' ∧ varLocalHeight (g f) ≤ cardMax ζ φ A C * J) ∧ ν ≤ cardMax ζ φ A C * J ∧
      ν' ≤ cardMax ζ φ A C * J ∧ U ≠ 0 ∧ varLocalHeight U ≤ cardMax ζ φ A C * J ∧ M ≠ 0 ∧
      varLocalHeight M ≤ cardMax ζ φ A C * cfAux_2 F ∧ varLocalHeight μ ≤ cardMax ζ φ A C * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + infinitePlaceMult_2 β a b / finrank ℚ F ≤ logNorm U + cardMax ζ φ A C * cfAux_2 F
/-- 要求CardNumFieldCond_3。 -/
def EffectiveFormLiftCond_5 : Prop := NumFieldTraceCond_2 → NumFieldInfinitePlaceCond → CardNumFieldCond_3
/-- 要求CardNumFieldCond。 -/
def EffectiveFormLiftCond_2 : Prop := NumFieldInfinitePlaceCond_5 → NumFieldCardCond_10 → NumFieldUnivCond → CardNumFieldCond
end Arithmetic.Variants.BelowCond
end
noncomputable section
namespace Arithmetic.Variants.BelowCond
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.submoduleMatrix.RationalPointAux modularCard
  Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.V.DegreeOneTransfer (SubmodDenCond)
/-- 要求系数为零。 -/
def PrimeDenCond_6 : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∀ G k' : ℕ,
  16 * (a + a' + κ + E + k + N + G + 4) ^ 3 ≤ k' →
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (WittVectorSubfieldCarrier p)) (num : β → MvPolynomial α (WittVectorSubfieldCarrier p)) (e : σ → α) (u : α)
    (mon : μ → σ →₀ ℕ)
    (τ : ArithCarrier_2 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N →
        Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
        SubmodDenCond p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k : ℕ) * t ≤ γ 0 → γ' ≤ γ 1 →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k : ℕ) * t + (a' + G) * s ≤ γ 2 → ∀ x :
        ArithCarrier_2 α β μ → WittVectorSubfieldCarrier p,
      SubmodSubfieldSubfieldCond p n 3 k' x (mvPolyAux_28 den num e E mon) (inrInl_5 u) (arithmeticAllDegreesForm_11 a G) τ γ →
      (eval (fun l => x (.inl (.inl l))) den *
          (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0
/-- 要求PrimeDenCond_6。 -/
def ArithVariantsCond_17 : Prop := BallEtaleSizedIteratesData → PrimeDenCond_6
end Arithmetic.Variants.BelowCond
end
end

/- P.M82247 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.Variants.BelowCond
namespace EffectiveFormLiftCond_5
open NumberField Module Arithmetic.AllDegreesForm Arithmetic.modularCard
open scoped ComplexConjugate InnerProductSpace
variable {F : Type} [Field F] [NumberField F] {μ : Type} [Fintype μ]
/-- 逐点定义algebraMapEq_9。 -/
def algebraMapEq_9 : (μ → 𝓞 F) →+ EuclideanSpace ℂ (μ × (F →+* ℂ)) where
  toFun x := WithLp.toLp 2 fun p => p.2 (x p.1 : F)
  map_zero' := by ext p; simp
  map_add' x y := by ext p; simp
omit [Fintype μ] in
/-- 由定义得algebraMapEq_9恒等式。 -/
theorem aevalEq_204 (x : μ → 𝓞 F) (p : μ × (F →+* ℂ)) : (algebraMapEq_9 x).ofLp p = p.2 (x p.1 : F) := rfl
/-- 逐点定义euclideanSpace_4。 -/
def euclideanSpace_4 (m : μ → F) : EuclideanSpace ℂ (μ × (F →+* ℂ)) :=
  WithLp.toLp 2 fun p => conj (p.2 (m p.1))
/-- 改写后证明Algebra.trace恒等式。 -/
theorem sumEqTrace (z : F) : ∑ σ : F →+* ℂ, σ z = ((Algebra.trace ℚ F z : ℚ) : ℂ) := by
  have h := trace_eq_sum_embeddings (K := ℚ) (L := F) ℂ (x := z)
  rw [← eq_ratCast (algebraMap ℚ ℂ), h]
  exact ((RingHom.equivRatAlgHom F ℂ).sum_comp (fun τ => τ z)).symm ▸ rfl
/-- 化简后证明algebraMapEq_9恒等式。 -/
theorem conjEq_11 (a x : μ → 𝓞 F) :
    ⟪algebraMapEq_9 a, algebraMapEq_9 x⟫_ℂ = ∑ p : μ × (F →+* ℂ), conj (p.2 (a p.1 : F)) * p.2 (x p.1 : F) := by
  simp [PiLp.inner_apply, aevalEq_204, mul_comm]
/-- 改写后证明conj恒等式。 -/
theorem conjEq_10 (a x : μ → 𝓞 F) : conj ⟪algebraMapEq_9 a, algebraMapEq_9 x⟫_ℂ = ⟪algebraMapEq_9 a, algebraMapEq_9 x⟫_ℂ := by
  rw [conjEq_11, map_sum]
  let e : μ × (F →+* ℂ) ≃ μ × (F →+* ℂ) :=
    Equiv.prodCongr (Equiv.refl μ) (Function.Involutive.toPerm ComplexEmbedding.conjugate fun σ =>
        star_star σ)
  refine Fintype.sum_equiv e _ _ fun p => ?_
  show conj (conj (p.2 (a p.1 : F)) * p.2 (x p.1 : F)) =
    conj ((ComplexEmbedding.conjugate p.2) (a p.1 : F)) * (ComplexEmbedding.conjugate p.2)
        (x p.1 : F)
  rw [ComplexEmbedding.conjugate_coe_eq, ComplexEmbedding.conjugate_coe_eq, map_mul,
      Complex.conj_conj]
/-- 改写后证明euclideanSpace_4恒等式。 -/
theorem euclideanSpaceEqTrace (m : μ → F) (x : μ → 𝓞 F) :
    ⟪euclideanSpace_4 m, algebraMapEq_9 x⟫_ℂ = ∑ b, ((Algebra.trace ℚ F (m b * x b) : ℚ) : ℂ) := by
  simp only [PiLp.inner_apply, euclideanSpace_4, aevalEq_204, RCLike.inner_apply, Complex.conj_conj,
      Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← sumEqTrace]
  simp [mul_comm]
variable [DecidableEq μ]
/-- 改写后证明conj。 -/
theorem singleEqConj (v : EuclideanSpace ℂ (μ × (F →+* ℂ))) (b : μ) (a : 𝓞 F) :
    ⟪v, algebraMapEq_9 (Pi.single b a)⟫_ℂ = ∑ τ : F →+* ℂ, conj (v.ofLp (b, τ)) * τ (a : F) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
  · simp [aevalEq_204, mul_comm]
  · intro b' _ hb
    simp [aevalEq_204, hb]
  · simp
/-- 用外延性验证两项为零。 -/
theorem vEqZero_20 (v : EuclideanSpace ℂ (μ × (F →+* ℂ)))
    (h : ∀ x : μ → 𝓞 F, ⟪v, algebraMapEq_9 x⟫_ℂ = 0) : v = 0 := by
  classical
  ext ⟨b, σ⟩
  let g : ((F →+* ℂ) → ℂ) →ₗ[ℂ] ℂ := ∑ τ, conj (v.ofLp (b, τ)) • LinearMap.proj τ
  have hg : g = 0 := (canonicalEmbedding.latticeBasis F).ext fun i => by
    have := h (Pi.single b (RingOfIntegers.basis F i))
    rw [singleEqConj] at this
    simpa [g, integralBasis_apply] using this
  have := congrArg (fun f => f (Pi.single σ 1)) hg
  simpa [g, Pi.single_apply] using this
/-- 组合各分量定义iffLinIndepSubm。 -/
def iffLinIndepSubm (y : μ → 𝓞 F) (w : ℕ) : Submodule ℤ (μ → 𝓞 F) :=
  { carrier := {x | ∃ (t : 𝓞 F) (v : μ → 𝓞 F), x = t • y + (w : 𝓞 F) • v}
  , add_mem' := by
      rintro _ _ ⟨t, v, rfl⟩ ⟨t', v', rfl⟩
      exact ⟨t + t', v + v', by rw [add_smul, smul_add]; abel⟩
    zero_mem' := ⟨0, 0, by simp⟩
    smul_mem' := by
      rintro c _ ⟨t, v, rfl⟩
      exact ⟨c • t, c • v, by rw [smul_add, smul_assoc, smul_comm c (w : 𝓞 F) v]⟩ }
/-- 逐点定义basisFree。 -/
def basisFree : Basis ((_ : μ) × Free.ChooseBasisIndex ℤ (𝓞 F)) ℤ (μ → 𝓞 F) :=
  Pi.basis fun _ => RingOfIntegers.basis F
/-- 逐点验证LinearIndependent。 -/
theorem linearIndependentGtBasisFree : LinearIndependent ℝ fun j =>
    algebraMapEq_9 (basisFree (F := F) (μ := μ) j) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg ⟨b, i⟩
  have hb : ∑ i, ((g ⟨b, i⟩ : ℝ) : ℂ) • canonicalEmbedding.latticeBasis F i = 0 := by
    funext σ
    have := congrArg (fun z : EuclideanSpace ℂ (μ × (F →+* ℂ)) => z.ofLp (b, σ)) hg
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, aevalEq_204,
        basisFree,
      Pi.basis_apply, Fintype.sum_sigma, PiLp.zero_apply] at this
    rw [Finset.sum_eq_single b] at this
    · simpa [integralBasis_apply, Complex.real_smul] using this
    · intro b' _ hb'
      simp [Ne.symm hb']
    · simp
  have := (Fintype.linearIndependent_iff.mp
      (canonicalEmbedding.latticeBasis F).linearIndependent) _ hb i
  exact_mod_cast this
/-- 整理多项式得LinearIndependent。 -/
theorem linearIndependentGt_6 {ι : Type} [Fintype ι] [DecidableEq ι]
    (β : Basis ι ℤ (μ → 𝓞 F)) :
    LinearIndependent ℝ fun i => algebraMapEq_9 (β i) := by
  classical
  set s := basisFree (F := F) (μ := μ)
  have hP : ∀ i, algebraMapEq_9 (β i) = ∑ j, ((s.repr (β i) j : ℤ) : ℝ) • algebraMapEq_9 (s j) := by
    intro i
    conv_lhs => rw [← s.sum_repr (β i)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, Int.cast_smul_eq_zsmul]
  rw [Fintype.linearIndependent_iff]
  intro g hg i₀
  simp_rw [hP, Finset.smul_sum, smul_smul] at hg
  rw [Finset.sum_comm] at hg
  simp_rw [← Finset.sum_smul] at hg
  have h0 := Fintype.linearIndependent_iff.mp linearIndependentGtBasisFree _ hg
  have hQP : ∀ i, ∑ j, ((β.repr (s j) i₀ : ℤ) : ℝ) * (s.repr (β i) j : ℝ) = if i₀ =
      i then 1 else 0 := by
    intro i
    have := congrFun (congrFun (Basis.toMatrix_mul_toMatrix_flip β s) i₀) i
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [Basis.toMatrix_apply] at this
    exact_mod_cast this
  calc g i₀ = ∑ i, g i * (if i₀ = i then 1 else 0) := by simp
    _ = ∑ i, g i * ∑ j, ((β.repr (s j) i₀ : ℤ) : ℝ) * (s.repr (β i) j : ℝ) := by simp_rw [hQP]
    _ = ∑ j, ((β.repr (s j) i₀ : ℤ) : ℝ) * ∑ i, g i * (s.repr (β i) j : ℝ) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [h0]
/-- 逐点验证所需的k存在。 -/
theorem cardBound_166 (y : μ → 𝓞 F) (w : ℕ) : ∃ (k : ℕ) (bN : Basis (Fin k) ℤ (iffLinIndepSubm y w)),
    LinearIndependent ℝ (fun i => algebraMapEq_9 (bN i : μ → 𝓞 F)) ∧ k ≤ Fintype.card μ * finrank ℚ F := by
  classical
  obtain ⟨k, snf⟩ := Submodule.smithNormalForm (basisFree (F := F) (μ := μ)) (iffLinIndepSubm y w)
  refine ⟨k, snf.bN, ?_, ?_⟩
  · have ha : ∀ i, snf.a i ≠ 0 := fun i h => snf.bN.ne_zero i (by
      rw [← Submodule.coe_eq_zero, snf.snf i, h, zero_smul])
    have hM := (linearIndependentGt_6 snf.bM).comp snf.f snf.f.injective
    have := hM.units_smul fun i => Units.mk0 ((snf.a i : ℝ)) (by exact_mod_cast ha i)
    convert this using 1
    funext i
    rw [snf.snf i, map_zsmul]
    show _ = (Units.mk0 ((snf.a i : ℝ)) _ : ℝˣ) • algebraMapEq_9 (snf.bM (snf.f i))
    rw [Units.smul_def, Units.val_mk0, Int.cast_smul_eq_zsmul]
  · have h := Fintype.card_le_of_embedding snf.f
    simp only [Fintype.card_fin, Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
        smul_eq_mul] at h
    rwa [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank] at h
omit [Fintype μ] [DecidableEq μ] in
/-- 改写后证明Submodule.span恒等式。 -/
theorem toIntLinearMapEq (y : μ → 𝓞 F) (w : ℕ) {k : ℕ} (bN : Basis (Fin k) ℤ (iffLinIndepSubm y w)) :
    Submodule.span ℤ (Set.range fun i => algebraMapEq_9 (bN i : μ → 𝓞 F)) =
        (iffLinIndepSubm y w).map algebraMapEq_9.toIntLinearMap := by
  have : (Set.range fun i => algebraMapEq_9 (bN i : μ → 𝓞 F)) =
      algebraMapEq_9.toIntLinearMap '' ((iffLinIndepSubm y w).subtype '' Set.range bN) := by
    rw [← Set.range_comp, ← Set.range_comp]; rfl
  rw [this, Submodule.span_image, Submodule.span_image, bN.span_eq, Submodule.map_top,
      Submodule.range_subtype]
/-- 改写后证明范数的上界。 -/
theorem normLeExp_18 (x : 𝓞 F) (σ : F →+* ℂ) : ‖σ (x : F)‖ ≤ Real.exp (varLocalHeight x) := by
  rw [varLocalHeight, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact (norm_embedding_le_house _ σ).trans (le_max_right _ _)
/-- 改写后证明varLocalHeight的上界。 -/
theorem logBound_74 (x : 𝓞 F) {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ σ : F →+* ℂ, ‖σ (x : F)‖ ≤ Real.exp T) : varLocalHeight x ≤ T := by
  have hh : house (x : F) ≤ Real.exp T := (canonicalEmbedding.norm_le_iff _ _).mpr h
  rw [varLocalHeight, ← Real.log_exp T]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le (Real.one_le_exp hT) hh)
omit [DecidableEq μ] in
/-- 改写后证明re恒等式。 -/
theorem piLpInnerApplyEq (u v : EuclideanSpace ℂ (μ × (F →+* ℂ))) : ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => ClosedSubmodule.inner_real_eq_re_inner _ _
omit [DecidableEq μ] in
/-- 用归纳法证明conj恒等式。 -/
theorem conjSubmod {z : EuclideanSpace ℂ (μ × (F →+* ℂ))}
    (hz : z ∈ Submodule.span ℝ (Set.range (algebraMapEq_9 (F := F) (μ := μ)))) (x : μ → 𝓞 F) :
    conj ⟪z, algebraMapEq_9 x⟫_ℂ = ⟪z, algebraMapEq_9 x⟫_ℂ := by
  induction hz using Submodule.span_induction with
  | mem _ h => obtain ⟨a, rfl⟩ := h; exact conjEq_10 a x
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [inner_add_left, map_add, h1, h2]
  | smul r _ _ h => rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r, inner_smul_left, map_mul, h]; simp
/-- 用外延性验证所需的m存在。 -/
theorem euclideanSpaceTrace (y : μ → 𝓞 F) {w : ℕ} (hw : 0 < w) (z : EuclideanSpace ℂ (μ × (F →+* ℂ)))
    (hz : z ∈ Submodule.span ℝ (Set.range (algebraMapEq_9 (F := F) (μ := μ))))
    (hSpanGtWithLp : ∀ x ∈ iffLinIndepSubm y w, ∃ q : ℤ, ⟪z, algebraMapEq_9 x⟫_ℝ = q) :
    ∃ m : μ → F, z = euclideanSpace_4 m ∧ (∀ b (a : 𝓞 F), ∃ q : ℤ,
        Algebra.trace ℚ F ((w : F) * m b * a) = q) ∧
      ∀ t : 𝓞 F, ∃ q : ℤ, Algebra.trace ℚ F ((∑ b, m b * y b) * t) = q := by
  classical
  set ringOfIntegersBasis_4 := RingOfIntegers.basis F
  set D := (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) (integralBasis F)
  have hmem : ∀ b i, (w : 𝓞 F) • (Pi.single b (ringOfIntegersBasis_4 i) : μ → 𝓞 F) ∈ iffLinIndepSubm y w :=
    fun b i => ⟨0, Pi.single b (ringOfIntegersBasis_4 i), by simp⟩
  choose q hq using fun b i => hSpanGtWithLp _ (hmem b i)
  set m : μ → F := fun b => ∑ i, ((q b i : ℚ) / w) • D i
  have hbasis : ∀ b i, ((Algebra.trace ℚ F (m b * ringOfIntegersBasis_4 i) : ℚ) : ℝ) = ⟪z,
      algebraMapEq_9 (Pi.single b (ringOfIntegersBasis_4 i))⟫_ℝ := by
    intro b i
    have h1 := hq b i
    rw [Nat.cast_smul_eq_nsmul (𝓞 F), map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
        real_inner_smul_right] at h1
    have h2 : Algebra.trace ℚ F (m b * ringOfIntegersBasis_4 i) = (q b i : ℚ) / w := by
      have hB : ((ringOfIntegersBasis_4 i : 𝓞 F) : F) = integralBasis F i := by rw [integralBasis_apply]
      rw [hB, Finset.sum_mul, map_sum]
      simp only [smul_mul_assoc, map_smul, ← Algebra.traceForm_apply, D,
          LinearMap.BilinForm.apply_dualBasis_left,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [h2]
    have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
    push_cast
    rw [← h1]
    field_simp
  let L1 : (μ → 𝓞 F) →+ ℝ := AddMonoidHom.mk' (fun x => ⟪z, algebraMapEq_9 x⟫_ℝ) fun a c => by
    rw [map_add, inner_add_right]
  let L2 : (μ → 𝓞 F) →+ ℝ := AddMonoidHom.mk'
      (fun x => ∑ b, ((Algebra.trace ℚ F (m b * x b) : ℚ) : ℝ))
    fun a c => by simp [mul_add, Finset.sum_add_distrib]
  have hL : L1.toIntLinearMap = L2.toIntLinearMap := basisFree.ext fun j => by
    obtain ⟨b, i⟩ := j
    simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.mk'_apply, L1, L2, basisFree,
        Pi.basis_apply]
    rw [← hbasis b i, Finset.sum_eq_single b]
    · simp [ringOfIntegersBasis_4]
    · intro b' _ hb'
      simp [hb']
    · simp
  have hallAux : ∀ x : μ → 𝓞 F, ⟪z, algebraMapEq_9 x⟫_ℝ = ∑ b, ((Algebra.trace ℚ F (m b * x b) : ℚ) : ℝ) :=
    fun x => LinearMap.congr_fun hL x
  refine ⟨m, ?_, ?_, ?_⟩
  · refine sub_eq_zero.mp (vEqZero_20 _ fun x => ?_)
    rw [inner_sub_left, euclideanSpaceEqTrace]
    apply Complex.ext
    · rw [Complex.sub_re, ← piLpInnerApplyEq, hallAux x, Complex.re_sum]
      simp
    · rw [Complex.sub_im, (Complex.conj_eq_iff_im.mp (conjSubmod hz x)), Complex.im_sum]
      simp
  · intro b a
    obtain ⟨q', hq'⟩ := hSpanGtWithLp _ (⟨0, Pi.single b a, by simp⟩ :
        (w : 𝓞 F) • Pi.single b a ∈ iffLinIndepSubm y w)
    refine ⟨q', ?_⟩
    rw [hallAux, Finset.sum_eq_single b (fun b' _ hb' => by simp [hb']) (by simp)] at hq'
    have e : (w : F) * m b * a = m b * (((w : 𝓞 F) • Pi.single b a : μ → 𝓞 F) b : 𝓞 F) := by
      simp; ring
    rw [e]
    exact_mod_cast hq'
  · intro t
    obtain ⟨q', hq'⟩ := hSpanGtWithLp _ (⟨t, 0, by simp⟩ : t • y ∈ iffLinIndepSubm y w)
    refine ⟨q', ?_⟩
    rw [hallAux] at hq'
    have : ((Algebra.trace ℚ F ((∑ b, m b * y b) * t) : ℚ) : ℝ) = ((q' : ℚ) : ℝ) := by
      rw [Rat.cast_intCast, ← hq', Finset.sum_mul, map_sum]
      push_cast
      exact Finset.sum_congr rfl fun b _ => by
        rw [show ((t • y) b : F) = (t : F) * y b by simp]; ring_nf
    exact_mod_cast this
/-- 用反证法证明指数至少为一。 -/
theorem oneLeNorm_2 (δ : 𝓞 F) (hValueNonneg : δ ≠ 0) (hδ : varLocalHeight δ ≤ 3 * cfAux_2 F)
    (traceAux_6 : ∀ x : F, (∀ y : 𝓞 F, ∃ m : ℤ, Algebra.trace ℚ F (x * y) = m) → ∃ x' : 𝓞 F,
        (x' : F) = δ * x)
    (y : μ → 𝓞 F) {w : ℕ} (hw : 0 < w) {L Y : ℝ} (hL : 0 ≤ L) (hY : ∀ i, varLocalHeight (y i) ≤ Y)
    (hwk : (Fintype.card μ : ℝ) * Real.exp (L + Y) < w)
    (hrel : ∀ c : μ → 𝓞 F, (∀ i, varLocalHeight (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0)
    (z : EuclideanSpace ℂ (μ × (F →+* ℂ)))
    (hz : z ∈ Submodule.span ℝ (Set.range (algebraMapEq_9 (F := F) (μ := μ))))
    (hSpanGtWithLp : ∀ x ∈ iffLinIndepSubm y w, ∃ q : ℤ, ⟪z, algebraMapEq_9 x⟫_ℝ = q) (hz0Aux : z ≠ 0) :
    1 ≤ w * Real.exp (3 * cfAux_2 F - L) * ‖z‖ := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨m, rfl, hM, hN⟩ := euclideanSpaceTrace y hw z hz hSpanGtWithLp
  set r := ‖euclideanSpace_4 m‖
  have hm : ∀ b (σ : F →+* ℂ), ‖σ (m b)‖ ≤ r := fun b σ =>
    calc ‖σ (m b)‖ = ‖(euclideanSpace_4 m).ofLp (b, σ)‖ := by simp [euclideanSpace_4]
      _ ≤ r := PiLp.norm_apply_le _ _
  set e := Real.exp (3 * cfAux_2 F)
  have hNormEqExpLeExp : ∀ σ : F →+* ℂ, ‖σ (δ : F)‖ ≤ e :=
      fun σ => (normLeExp_18 δ σ).trans (Real.exp_le_exp.mpr hδ)
  have hPosIffNeZero : (0 : ℝ) < w := by exact_mod_cast hw
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hr : 0 ≤ r := norm_nonneg _
  have hExpEqBy_6 : w * e * r < Real.exp L := by
    have h1 : Real.exp (3 * cfAux_2 F - L) = e / Real.exp L := Real.exp_sub _ _
    rw [h1] at hlt
    have h2 : (w : ℝ) * e * r = w * (e / Real.exp L) * r * Real.exp L := by field_simp
    rw [h2]
    nlinarith [Real.exp_pos L]
  choose c hc using fun b => traceAux_6 _ (hM b)
  obtain ⟨n, hn⟩ := traceAux_6 _ hN
  have hCardEq_20 : ∀ σ : F →+* ℂ, ‖σ (n : F)‖ ≤ e * (Fintype.card μ * (r * Real.exp Y)) := fun σ => by
    rw [hn, map_mul, norm_mul, map_sum]
    refine mul_le_mul (hNormEqExpLeExp σ) ((norm_sum_le _ _).trans ?_) (norm_nonneg _) he
    calc ∑ b, ‖σ (m b * y b)‖ ≤ ∑ _b : μ, r * Real.exp Y := Finset.sum_le_sum fun b _ => by
          rw [map_mul, norm_mul]
          exact mul_le_mul (hm b σ) ((normLeExp_18 (y b) σ).trans (Real.exp_le_exp.mpr (hY b)))
              (norm_nonneg _) hr
      _ = Fintype.card μ * (r * Real.exp Y) := by simp [Finset.sum_const, Finset.card_univ]
  have finsuppSingle_53 : e * (Fintype.card μ * (r * Real.exp Y)) < 1 := by
    have hk : (0 : ℝ) ≤ Fintype.card μ := Nat.cast_nonneg _
    have h3 : w * (e * (Fintype.card μ * (r * Real.exp Y))) ≤
        Fintype.card μ * Real.exp (L + Y) := by
      rw [Real.exp_add]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hExpEqBy_6.le (Real.exp_pos Y).le) hk
      nlinarith
    by_contra h4
    rw [not_lt] at h4
    nlinarith
  have hn0Aux : n = 0 := by
    by_contra h
    have h1 := one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe n)
      (fun h' => h ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mp h'))
    have h2 : house (n : F) ≤ e * (Fintype.card μ * (r * Real.exp Y)) :=
      (canonicalEmbedding.norm_le_iff _ _).mpr hCardEq_20
    linarith
  have hc0 : c = 0 := by
    refine hrel c (fun b => logBound_74 (c b) hL fun σ => ?_) ?_
    · rw [hc, map_mul, map_mul, norm_mul, norm_mul, map_natCast, Complex.norm_natCast]
      calc ‖σ (δ : F)‖ * (w * ‖σ (m b)‖) ≤ e * (w * r) :=
            mul_le_mul (hNormEqExpLeExp σ) (mul_le_mul_of_nonneg_left (hm b σ) hPosIffNeZero.le) (by positivity) he
        _ ≤ Real.exp L := by nlinarith
    · have : ((∑ b, c b * y b : 𝓞 F) : F) = 0 := by
        push_cast
        simp_rw [hc]
        calc ∑ b, (δ : F) * (w * m b) * y b = w * ((δ : F) * ∑ b, m b * y b) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun b _ => by ring
          _ = 0 := by rw [← hn, hn0Aux]; simp
      exact_mod_cast this
  have hm0 : m = 0 := funext fun b => by
    have h := hc b
    rw [hc0] at h
    have hLe_2 : (δ : F) ≠ 0 := by exact_mod_cast hValueNonneg
    have hw' : (w : F) ≠ 0 := by exact_mod_cast hw.ne'
    have h2 : (δ : F) * ((w : F) * m b) = 0 := by rw [← h]; simp
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hLe_2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 hw'
    exact h4
  apply hz0Aux
  rw [hm0]
  ext p
  simp [euclideanSpace_4]
/-- 分情形证明所需的x存在。 -/
theorem existsIsUnitEval [Nonempty μ] (y : μ → 𝓞 F) {w : ℕ} (hw : 0 < w) {ρ : ℝ} (hρ : 0 < ρ)
    (hSpanGtWithLp : ∀ z ∈ Submodule.span ℝ (Set.range (algebraMapEq_9 (F := F) (μ := μ))), z ≠ 0 →
      (∀ x ∈ iffLinIndepSubm y w, ∃ q : ℤ, ⟪z, algebraMapEq_9 x⟫_ℝ = q) → 1 ≤ ρ * ‖z‖) :
    ∃ x : μ → μ → 𝓞 F, (∀ b, x b ∈ iffLinIndepSubm y w) ∧ (Matrix.of x).det ≠ 0 ∧ ∀ b i (σ : F →+* ℂ),
      ‖σ (x b i : F)‖ ≤ (2 * Fintype.card μ + 1) *
          ((Fintype.card μ * finrank ℚ F : ℕ) ^ 2 * ρ) := by
  classical
  set n := Fintype.card μ * finrank ℚ F
  have hk : 1 ≤ Fintype.card μ := Fintype.card_pos
  have hn : 1 ≤ n := Nat.mul_le_mul hk Module.finrank_pos
  obtain ⟨k, bN, hind, hknAux⟩ := cardBound_166 y w
  set bv : Fin k → EuclideanSpace ℂ (μ × (F →+* ℂ)) := fun i => algebraMapEq_9 (bN i : μ → 𝓞 F)
  have hspanA := toIntLinearMapEq y w bN
  have hSubmodEq_31 : ∀ x ∈ iffLinIndepSubm y w, algebraMapEq_9 x ∈ Submodule.span ℤ (Set.range bv) := fun x hx => by
    rw [hspanA]; exact ⟨x, hx, rfl⟩
  have hcov := spanLeMul bv hind ρ fun z hz hz0Aux distMvPoly =>
    hSpanGtWithLp z (Submodule.span_mono (Set.range_subset_iff.mpr fun i =>
        Set.mem_range_self (bN i : μ → 𝓞 F)) hz) hz0Aux
      fun x hx => distMvPoly _ (hSubmodEq_31 x hx)
  set R : ℝ := (n : ℝ) ^ 2 * ρ
  have hR : 0 < R := by positivity
  have hValueEqZero_15 : (k : ℝ) * √k * ρ / 2 ≤ R := by
    have h2 : (k : ℝ) ≤ n := by exact_mod_cast hknAux
    have h1 : √(k : ℝ) ≤ n := by
      rw [show (n : ℝ) = √((n : ℝ) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
    have : (k : ℝ) * √k ≤ n * n := mul_le_mul h2 h1 (Real.sqrt_nonneg _) (by positivity)
    simp only [R]; nlinarith
  set T : ℝ := 2 * Fintype.card μ * R
  have hX : ∀ b : μ, T • algebraMapEq_9 (Pi.single b (1 : 𝓞 F)) ∈ Submodule.span ℝ (Set.range bv) :=
      fun b => by
    have h1 : algebraMapEq_9 ((w : 𝓞 F) • Pi.single b (1 : 𝓞 F)) ∈ Submodule.span ℝ (Set.range bv) :=
      Submodule.span_le_restrictScalars ℤ ℝ _ (hSubmodEq_31 _ ⟨0, Pi.single b 1, by simp⟩)
    have h2 : algebraMapEq_9 ((w : 𝓞 F) • Pi.single b (1 : 𝓞 F)) =
        (w : ℝ) • algebraMapEq_9 (Pi.single b (1 : 𝓞 F)) := by
      rw [Nat.cast_smul_eq_nsmul (𝓞 F), map_nsmul, Nat.cast_smul_eq_nsmul ℝ]
    have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
    have := Submodule.smul_mem _ (T / w) h1
    rwa [h2, smul_smul, div_mul_cancel₀ _ hw'] at this
  choose u hu hdist using fun b => hcov _ (hX b)
  have hu' : ∀ b, ∃ x ∈ iffLinIndepSubm y w, algebraMapEq_9 x = u b := fun b => by
    have := hu b; rw [hspanA] at this; exact this
  choose x hx hxu using hu'
  have hcoord : ∀ b i (σ : F →+* ℂ), ‖σ (x b i : F) - (if i = b then (T : ℂ) else 0)‖ ≤ R := by
    intro b i σ
    have h1 := PiLp.norm_apply_le (T • algebraMapEq_9 (Pi.single b (1 : 𝓞 F)) - u b) (i, σ)
    have hd := hdist b
    rw [← hxu b] at h1 hd
    rw [norm_sub_rev]
    refine le_trans (le_of_eq ?_) (h1.trans (hd.trans hValueEqZero_15))
    congr 1
    by_cases h : i = b
    · subst h; simp [aevalEq_204, Complex.real_smul]
    · simp [aevalEq_204, h]
  refine ⟨x, hx, ?_, fun b i σ => ?_⟩
  · intro hdetAux
    obtain ⟨σ⟩ := (inferInstance : Nonempty (F →+* ℂ))
    set ψ : 𝓞 F →+* ℂ := σ.comp (algebraMap (𝓞 F) F)
    have h0 : ((Matrix.of x).map ψ).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdetAux, map_zero]
    refine det_ne_zero_of_sum_row_lt_diag (fun b => ?_) h0
    have hdiag : T - R ≤ ‖((Matrix.of x).map ψ) b b‖ := by
      have h1 := hcoord b b σ
      simp only [ite_true] at h1
      have h2 := norm_sub_norm_le (T : ℂ) (σ (x b b : F))
      rw [norm_sub_rev] at h2
      have hT : ‖(T : ℂ)‖ = T := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      simp only [Matrix.map_apply, Matrix.of_apply, ψ, RingHom.coe_comp, Function.comp_apply]
      linarith
    have hoff : ∑ j ∈ Finset.univ.erase b, ‖((Matrix.of x).map ψ) b j‖ ≤
        ((Finset.univ.erase b).card : ℝ) * R := by
      calc _ ≤ ∑ _j ∈ Finset.univ.erase b, R := Finset.sum_le_sum fun j hj => by
            have h1 := hcoord b j σ
            simp only [Finset.ne_of_mem_erase hj, ite_false, sub_zero] at h1
            simpa [ψ] using h1
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.erase b).card : ℝ) + 1 = Fintype.card μ := by
      exact_mod_cast Finset.card_erase_add_one (Finset.mem_univ b)
    have : ((Finset.univ.erase b).card : ℝ) * R < T - R := by simp only [T]; nlinarith
    linarith
  · have h1 := hcoord b i σ
    have h2 := norm_sub_norm_le (σ (x b i : F)) (if i = b then (T : ℂ) else 0)
    have h3 : ‖(if i = b then (T : ℂ) else 0)‖ ≤ T := by
      split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      · simp; positivity
    have : (2 * Fintype.card μ + 1 : ℝ) * R = T + R := by simp only [T]; ring
    rw [this]
    linarith
/-- 由多项式不等式推出对数非负。 -/
theorem logNonneg_50 : 0 ≤ Real.log (finrank ℚ F) ∧ 0 ≤ logRootDiscr F ∧
    1 + Real.log (finrank ℚ F) ≤ cfAux_2 F := by
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have hr : 0 ≤ logRootDiscr F := by
    unfold logRootDiscr
    refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  refine ⟨ha, hr, ?_⟩
  unfold cfAux_2
  nlinarith
/-- 由多项式不等式推出维数的上界。 -/
theorem finrankExpLeExp_2 : finrankExp F ≤ Real.exp (3 * cfAux_2 F) := by
  obtain ⟨ha, hr, _⟩ := logNonneg_50 (F := F)
  have hd : (finrank ℚ F : ℝ) = Real.exp (Real.log (finrank ℚ F)) :=
    (Real.exp_log (by exact_mod_cast Module.finrank_pos)).symm
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc finrankExp F = 2 * Real.exp (2 * Real.log (finrank ℚ F) + logRootDiscr F) := by
        rw [finrankExp, Real.exp_add, show 2 * Real.log (finrank ℚ F) = Real.log (finrank ℚ F) +
          Real.log (finrank ℚ F) by ring, Real.exp_add, ← hd]; ring
    _ ≤ Real.exp 1 * Real.exp (2 * Real.log (finrank ℚ F) + logRootDiscr F) := by gcongr
    _ ≤ Real.exp (3 * cfAux_2 F) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        unfold cfAux_2
        nlinarith
/-- 由多项式不等式推出指数的上界。 -/
theorem finrankLeExp_4 (k : ℕ) :
    (2 * k + 1) * ((k * finrank ℚ F : ℕ) : ℝ) ^ 2 * Real.exp (3 * cfAux_2 F) ≤
      Real.exp (20 * (k + 1) * cfAux_2 F) := by
  obtain ⟨ha, hr, he⟩ := logNonneg_50 (F := F)
  have h1 : (2 * k + 1 : ℝ) ≤ Real.exp (2 * k) := by linarith [Real.add_one_le_exp (2 * (k : ℝ))]
  have h2 : (k : ℝ) ≤ Real.exp k := by linarith [Real.add_one_le_exp (k : ℝ)]
  have h3 : (finrank ℚ F : ℝ) ≤ Real.exp (cfAux_2 F) := by
    rw [← Real.exp_log (show (0 : ℝ) < finrank ℚ F by exact_mod_cast Module.finrank_pos)]
    exact Real.exp_le_exp.mpr (by linarith)
  have h4 : ((k * finrank ℚ F : ℕ) : ℝ) ^ 2 ≤ Real.exp (2 * k + 2 * cfAux_2 F) := by
    rw [show 2 * (k : ℝ) + 2 * cfAux_2 F =
        (k + cfAux_2 F) + (k + cfAux_2 F) by ring, Real.exp_add,
      Real.exp_add, sq]
    push_cast
    have := mul_le_mul h2 h3 (Nat.cast_nonneg _) (Real.exp_pos _).le
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
        (Nat.cast_nonneg (finrank ℚ F) : (0 : ℝ) ≤ _)]
  calc (2 * k + 1) * ((k * finrank ℚ F : ℕ) : ℝ) ^ 2 * Real.exp (3 * cfAux_2 F)
      ≤ Real.exp (2 * k) * Real.exp (2 * k + 2 * cfAux_2 F) * Real.exp
          (3 * cfAux_2 F) := by gcongr
    _ = Real.exp (4 * k + 5 * cfAux_2 F) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (20 * (k + 1) * cfAux_2 F) := Real.exp_le_exp.mpr (by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith)
end EffectiveFormLiftCond_5
open EffectiveFormLiftCond_5 NumberField Module Arithmetic.AllDegreesForm Arithmetic.modularCard in
/-- 用外延性验证该结论。 -/
theorem isEmptyOrNonemptyIsEmptyElim : EffectiveFormLiftCond_5 := by
  intro hsdImpl hsr μ _ _ F _ _ y w L Y hL hY hw hrel
  classical
  rcases isEmpty_or_nonempty μ with hμ | hμ
  · exact ⟨0, 0, by simp, fun b => isEmptyElim b⟩
  obtain ⟨δ, hValueNonneg, hδ, traceAux_6⟩ := hsdImpl F
  obtain ⟨-, -, hfe⟩ := logNonneg_50 (F := F)
  have hLeTransEq_62 : 1 ≤ cfAux_2 F := le_trans (by linarith [(logNonneg_50 (F := F)).1]) hfe
  set k := Fintype.card μ
  set K : ℝ := 20 * (k + 1) * cfAux_2 F
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hK : 20 ≤ K := by simp only [K]; nlinarith
  have hY0Aux : 0 ≤ Y := (Real.log_nonneg (le_max_left _ _)).trans (hY (Classical.arbitrary μ))
  have hPosIffNeZero : 0 < w := Nat.pos_of_ne_zero fun h => by simp [h] at hw; nlinarith
  have hLogLeR : (0 : ℝ) < w := by exact_mod_cast hPosIffNeZero
  have hExpEqExpLog_2 : Real.exp (L + Y + K) ≤ w := by
    rw [← Real.exp_log hLogLeR]; exact Real.exp_le_exp.mpr hw
  have hExpEqExpLeExp_2 : Real.exp K ≤ w := (Real.exp_le_exp.mpr (by linarith)).trans hExpEqExpLog_2
  have complexAux_8 : (k : ℝ) * Real.exp (L + Y) < w := by
    have : (k : ℝ) < Real.exp K := by
      linarith [Real.add_one_le_exp (k : ℝ),
          Real.exp_le_exp.mpr (show (k : ℝ) ≤ K by simp only [K]; nlinarith)]
    calc (k : ℝ) * Real.exp (L + Y) < Real.exp K * Real.exp (L + Y) :=
          mul_lt_mul_of_pos_right this (Real.exp_pos _)
      _ = Real.exp (L + Y + K) := by rw [← Real.exp_add]; ring_nf
      _ ≤ w := hExpEqExpLog_2
  set ρ := (w : ℝ) * Real.exp (3 * cfAux_2 F - L)
  have hρ : 0 < ρ := by positivity
  obtain ⟨x, hx, hdetAux, aevalAux_84⟩ := existsIsUnitEval y hPosIffNeZero hρ fun z hz hz0Aux distMvPoly =>
    oneLeNorm_2 δ hValueNonneg hδ traceAux_6 y hPosIffNeZero hL hY complexAux_8 hrel z hz distMvPoly hz0Aux
  set B := (2 * (k : ℝ) + 1) * (((k * finrank ℚ F : ℕ) : ℝ) ^ 2 * ρ)
  have hB : B ≤ w * Real.exp (K - L) := by
    have h := finrankLeExp_4 (F := F) k
    have : B = w * Real.exp (- L) * ((2 * k + 1) * ((k * finrank ℚ F : ℕ) : ℝ) ^ 2 *
        Real.exp (3 * cfAux_2 F)) := by
      simp only [B, ρ, sub_eq_add_neg, Real.exp_add]; ring
    rw [this, sub_eq_add_neg, Real.exp_add]
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ w * Real.exp (-L))
    linarith
  have hcR := finrankExpLeExp_2 (F := F)
  have hFinrankExpEqUnfold : 0 ≤ finrankExp F := by unfold finrankExp; positivity
  have hExpEqExpLeExp_4 : Real.exp (3 * cfAux_2 F) ≤ Real.exp K :=
      Real.exp_le_exp.mpr (by simp only [K]; nlinarith)
  choose t v hxv using hx
  choose c hc using fun b => hsr F (t b) (w : 𝓞 F) (by exact_mod_cast hPosIffNeZero.ne')
  have mulLeAdd : ∀ b i, (t b - c b * w) * y i + (w : 𝓞 F) * (v b i + c b * y i) = x b i := by
    intro b i; rw [hxv b]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hww : Real.exp (2 * Real.log w) = w * w := by rw [two_mul, Real.exp_add, Real.exp_log hLogLeR]
  have ht : ∀ b (σ : F →+* ℂ), ‖σ ((t b - c b * w : 𝓞 F) : F)‖ ≤ finrankExp F * w := fun b σ => by
    have h := hc b (InfinitePlace.mk σ)
    rw [InfinitePlace.apply, InfinitePlace.apply] at h
    simpa using h
  refine ⟨fun b => t b - c b * w, fun b i => v b i + c b * y i, ?_, fun b i => ⟨?_, ?_, ?_⟩⟩
  · have hM : (Matrix.of fun b i => (t b - c b * (w : 𝓞 F)) * y i + (w : 𝓞 F) *
        (v b i + c b * y i)) =
        Matrix.of x := Matrix.ext fun b i => mulLeAdd b i
    exact hM ▸ hdetAux
  · rw [mulLeAdd]
    refine logBound_74 _ (by linarith) fun σ => (aevalAux_84 b i σ).trans ?_
    rw [show Real.log w - L + K = Real.log w + (K - L) by ring, Real.exp_add, Real.exp_log hLogLeR]
    exact hB
  · refine logBound_74 _ (by linarith) fun σ => (ht b σ).trans ?_
    rw [hww]
    exact mul_le_mul_of_nonneg_right (hcR.trans (hExpEqExpLeExp_4.trans hExpEqExpLeExp_2)) hLogLeR.le
  · refine logBound_74 _ (by linarith) fun σ => ?_
    rw [hww]
    have hvAux : (w : F) * ((v b i + c b * y i : 𝓞 F) : F) =
        (x b i : F) - ((t b - c b * w : 𝓞 F) : F) * y i := by
      rw [← mulLeAdd b i]; push_cast; ring
    have h1 : (w : ℝ) * ‖σ ((v b i + c b * y i : 𝓞 F) : F)‖ ≤ B + finrankExp F * w * Real.exp Y :=
      calc (w : ℝ) * ‖σ ((v b i + c b * y i : 𝓞 F) : F)‖ =
            ‖σ ((w : F) * ((v b i + c b * y i : 𝓞 F) : F))‖ := by
            rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
        _ = ‖σ (x b i : F) - σ ((t b - c b * w : 𝓞 F) : F) * σ (y i : F)‖ := by
          rw [hvAux, map_sub, map_mul]
        _ ≤ ‖σ (x b i : F)‖ + ‖σ ((t b - c b * w : 𝓞 F) : F)‖ * ‖σ (y i : F)‖ := by
            rw [← norm_mul]; exact norm_sub_le _ _
        _ ≤ B + finrankExp F * w * Real.exp Y :=
            (add_le_add) (aevalAux_84 b i σ) (mul_le_mul (ht b σ)
              ((normLeExp_18 (y i) σ).trans (Real.exp_le_exp.mpr (hY i))) (norm_nonneg _)
                  (mul_nonneg hFinrankExpEqUnfold hLogLeR.le))
    have hKL : Real.exp (K - L) ≤ w := (Real.exp_le_exp.mpr (by linarith)).trans hExpEqExpLeExp_2
    have hcY : finrankExp F * Real.exp Y ≤ w := by
      calc finrankExp F * Real.exp Y ≤ Real.exp K * Real.exp (L + Y) :=
            mul_le_mul (hcR.trans hExpEqExpLeExp_4) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
                (Real.exp_pos _).le
        _ = Real.exp (L + Y + K) := by rw [← Real.exp_add]; ring_nf
        _ ≤ w := hExpEqExpLog_2
    have h2 : (w : ℝ) * ‖σ ((v b i + c b * y i : 𝓞 F) : F)‖ ≤ w * (2 * w) := by nlinarith
    have h3 := le_of_mul_le_mul_left h2 hLogLeR
    have hw2Aux : (2 : ℝ) ≤ w := by linarith [Real.add_one_le_exp K]
    nlinarith
end Arithmetic.Variants.BelowCond
end
end

/- P.M21112 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps
open NumberField Module Arithmetic.AllDegreesForm
open AbcStatement (ht)
open Arithmetic.modularCard (varLocalHeight)
open scoped nonZeroDivisors
namespace ArithAllDegreesFormCond_76
variable {F : Type} [Field F] [NumberField F]
/-- 由线性关系推出varLocalHeight的上界。 -/
theorem logBound_46 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : ∀ v : InfinitePlace F, v (x : F) ≤ B) :
    varLocalHeight x ≤ Real.log B := by
  unfold varLocalHeight
  refine Real.log_le_log (by positivity) (max_le hB ?_)
  rw [house, pi_norm_le_iff_of_nonneg (by linarith)]
  intro φ
  rw [canonicalEmbedding.apply_at]
  simpa [InfinitePlace.apply] using h (InfinitePlace.mk φ)
/-- 改写后证明至多为一。 -/
theorem oneBound_9 (w : FinitePlace F) (t : 𝓞 F) : w (t : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) t
/-- 逐点定义elimAux_89。 -/
def elimAux_89 {φ : Type} (x : φ → F) : Option φ → F := fun i => i.elim 1 x
/-- 整理多项式得所需的n存在。 -/
theorem aevalEq_49 {φ : Type} [Fintype φ] (x : φ → F) :
    ∃ (n : ℕ) (y : Option φ → 𝓞 F), n ≠ 0 ∧ ∀ i, (y i : F) = n * elimAux_89 x i := by
  classical
  choose m hm _ hmi using fun f => exists_nat_le_mulHeight₁ (x f)
  have hnatImpl : ∀ k : ℕ, IsIntegral ℤ (k : F) := fun k => by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := F) (x := (k : ℤ)))
  have hint : ∀ i, IsIntegral ℤ (((∏ f, m f : ℕ) : F) * elimAux_89 x i) := by
    intro i
    rcases i with _ | f
    · simpa [elimAux_89] using hnatImpl (∏ f, m f)
    · have hsplit : ((∏ f, m f : ℕ) : F) * elimAux_89 x (some f) =
          ((∏ g ∈ Finset.univ.erase f, m g : ℕ) : F) * (m f * x f) := by
        rw [← Finset.mul_prod_erase Finset.univ m (Finset.mem_univ f)]
        simp only [elimAux_89, Option.elim, Nat.cast_mul]
        ring
      rw [hsplit]
      exact (hnatImpl _).mul (hmi f)
  exact ⟨∏ f, m f, fun i => ⟨_, hint i⟩,
    Finset.prod_ne_zero_iff.mpr fun f _ => hm f, fun i => rfl⟩
/-- 逐点验证Height.mulHeight的上界。 -/
theorem heightBound_17 {φ : Type} [Fintype φ] (x : φ → F) :
    Height.mulHeight (elimAux_89 x) ≤ ∏ f, Height.mulHeight₁ (x f) := by
  classical
  have hx : ∀ f, (![x f, 1] : Fin 2 → F) ≠ 0 := fun f h => by simpa using congrFun h 1
  rw [Finset.prod_congr rfl fun f _ => Height.mulHeight₁_eq_mulHeight (x f),
      ← Height.mulHeight_fun_prod_eq hx]
  let selA : Option φ → φ → Fin 2 := fun i => i.elim (fun _ => 1) fun f g => if g = f then 0 else 1
  have : elimAux_89 x = (fun I : φ → Fin 2 => ∏ a, (![x a, 1] : Fin 2 → F) (I a)) ∘ selA := by
    funext i
    rcases i with _ | f
    · simp [elimAux_89, selA]
    · simp only [elimAux_89, Option.elim, Function.comp, selA]
      rw [Finset.prod_eq_single f (fun g _ hg => by simp [hg]) (by simp)]
      simp
  rw [this]
  exact Height.mulHeight_comp_le _ _
/-- 逐点验证所需的K存在。 -/
theorem fractionalIdealEq_7 {φ : Type} [Fintype φ] (x : φ → F) : ∃ K : FractionalIdeal (𝓞 F)⁰ F,
    K ≠ 0 ∧ 1 ∈ K ∧
    (∀ f, x f ∈ K) ∧ (∀ k ∈ K, ∃ a : Option φ → 𝓞 F, k = a none + ∑ f, (a (some f) : F) * x f) ∧
    1 ≤ ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) ∧
    ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) * ∏ v : InfinitePlace F,
        (⨆ i, v (elimAux_89 x i)) ^ v.mult =
      Height.mulHeight (elimAux_89 x) := by
  classical
  obtain ⟨n, y, hn, hy⟩ := aevalEq_49 x
  have hAddBound_16 : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hyneImpl : (fun i => (y i : F)) ≠ 0 :=
      fun h => hAddBound_16 (by simpa [hy, elimAux_89] using congrFun h none)
  have hy_ne : y ≠ 0 := fun h => hyneImpl (by funext i; simp [h])
  set S := Ideal.span (Set.range y) with hSdef
  have hy0 : y none = (n : 𝓞 F) := RingOfIntegers.ext (by rw [hy]; simp [elimAux_89])
  have hnS : (n : 𝓞 F) ∈ S := hy0 ▸ Ideal.subset_span ⟨none, rfl⟩
  have hS : S ≠ ⊥ := fun h => hAddBound_16 (by
    have h0 : (n : 𝓞 F) = 0 := by simpa [h] using hnS
    simpa using congrArg (fun t : 𝓞 F => (t : F)) h0)
  set K : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton _ ((n : F)⁻¹) *
      (S : FractionalIdeal (𝓞 F)⁰ F)
    with hLog4
  have hmem : ∀ k, k ∈ K ↔ ∃ t ∈ S, k = (n : F)⁻¹ * algebraMap (𝓞 F) F t := by
    intro k
    rw [hLog4, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨y', hy', rfl⟩
      obtain ⟨t, ht, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy'
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, (FractionalIdeal.mem_coeIdeal _).mpr ⟨t, ht, rfl⟩, rfl⟩
  have hSPos : 0 < Ideal.absNorm S := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have hSLeMul : Ideal.absNorm S ≤ n ^ finrank ℚ F := by
    rw [← RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]
    refine Nat.le_of_dvd ?_ (Ideal.absNorm_dvd_absNorm_of_le
        (Ideal.span_le.mpr (by simpa using hnS)))
    rw [Ideal.absNorm_span_natCast]
    positivity
  have hK : FractionalIdeal.absNorm K = ((n : ℚ)⁻¹) ^ finrank ℚ F * Ideal.absNorm S := by
    have h1 : ((n : F)⁻¹) = algebraMap ℚ F ((n : ℚ)⁻¹) := by simp
    rw [hLog4, map_mul, FractionalIdeal.absNorm_span_singleton (𝓞 F),
        FractionalIdeal.coeIdeal_absNorm, h1,
      Algebra.norm_algebraMap, abs_of_nonneg (by positivity)]
  have hFractionalIdealEqFinrank : ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) =
      (n : ℝ) ^ finrank ℚ F / Ideal.absNorm S := by
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [map_inv₀, hK]
    push_cast
    rw [mul_inv, inv_pow, inv_inv, div_eq_mul_inv]
  refine ⟨K, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLog4]
    exact mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (inv_ne_zero hAddBound_16))
      (FractionalIdeal.coeIdeal_ne_zero.mpr hS)
  · exact (hmem 1).mpr ⟨_, hnS, by simp [hAddBound_16]⟩
  · intro f
    refine (hmem _).mpr ⟨y (some f), Ideal.subset_span ⟨some f, rfl⟩, ?_⟩
    rw [← RingOfIntegers.coe_eq_algebraMap, hy]
    simp [elimAux_89, hAddBound_16]
  · intro k hk
    obtain ⟨t, ht, rfl⟩ := (hmem k).mp hk
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp ht
    refine ⟨c, ?_⟩
    rw [map_sum]
    simp only [map_mul]
    simp only [← RingOfIntegers.coe_eq_algebraMap, hy, Fintype.sum_option, elimAux_89, Option.elim]
    field_simp
    rw [mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  · rw [hFractionalIdealEqFinrank, le_div_iff₀ (by exact_mod_cast hSPos), one_mul]
    exact_mod_cast hSLeMul
  · have hfin := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy_ne
    have hfunAux : (n : F) • elimAux_89 x = fun i => ((y i : 𝓞 F) : F) := funext fun i => by simp [hy]
    rw [← Height.mulHeight_smul_eq_mulHeight (elimAux_89 x) hAddBound_16, hfunAux, NumberField.mulHeight_eq hyneImpl]
    have hsup : ∀ v : InfinitePlace F, (⨆ i, v (y i : F)) = n * ⨆ i, v (elimAux_89 x i) := by
      intro v
      simp_rw [hy, map_mul]
      rw [Real.mul_iSup_of_nonneg (by positivity)]
      simp
    simp_rw [hsup, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, hFractionalIdealEqFinrank]
    have hSR : (0 : ℝ) < Ideal.absNorm S := by exact_mod_cast hSPos
    have hfin' : ∏ᶠ v : FinitePlace F, ⨆ i, v (y i : F) = (Ideal.absNorm S : ℝ)⁻¹ := by
      exact eq_inv_of_mul_eq_one_right hfin
    rw [hfin']
    field_simp
/-- 整理多项式得对数恒等式。 -/
theorem logEq_110 : Real.log (finrankExp F) =
    Real.log 2 + 2 * Real.log (finrank ℚ F) + logRootDiscr F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  rw [finrankExp, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  ring
/-- 由div_nonneg推出logRootDiscr非负。 -/
theorem valueNonneg_11 : 0 ≤ logRootDiscr F := by
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)
/-- 验证对数的上界。 -/
theorem logBound_431 : 1 + Real.log (finrank ℚ F) + logRootDiscr F ≤ cfAux_2 F := le_rfl
/-- 改写后证明维数为正。 -/
theorem valuePos_38 : 0 < finrankExp F := by
  have : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  rw [finrankExp]
  positivity
/-- 由多项式不等式推出指数的上界。 -/
theorem expStrictBound_10 : (9 : ℝ) < Real.exp 3 ∧ (36 : ℝ) < Real.exp 4 := by
  have he := Real.exp_one_gt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h3, h4]
  constructor <;> nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) he.le 3,
    pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) he.le 4]
/-- 由线性关系推出对数的上界。 -/
theorem logLeMul_16 : Real.log (9 * finrankExp F ^ 2) ≤ 4 * cfAux_2 F := by
  have hc := valuePos_38 (F := F)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, logEq_110]
  have pointsAux_13 : Real.log 9 + 2 * Real.log 2 < 4 := by
    rw [show Real.log 9 + 2 * Real.log 2 = Real.log 36 by
      rw [show (36 : ℝ) = 9 * 2 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
                                         Real.log_pow]; push_cast; ring]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr expStrictBound_10.2
  have := logBound_431 (F := F)
  push_cast
  linarith [valueNonneg_11 (F := F)]
/-- 由多项式不等式推出对数的上界。 -/
theorem logLeAdd_18 (k : ℕ) : Real.log ((9 + k) * finrankExp F) ≤ (k + 5) * cfAux_2 F := by
  have hc := valuePos_38 (F := F)
  rw [Real.log_mul (by positivity) hc.ne', logEq_110]
  have hk : Real.log (9 + k) ≤ Real.log 9 + k := by
    calc Real.log (9 + k) ≤ Real.log (9 * (1 + k)) :=
          Real.log_le_log (by positivity) (by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
      _ = Real.log 9 + Real.log (1 + k) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ Real.log 9 + k := by linarith [Real.log_le_sub_one_of_pos
                                 (by positivity : (0 : ℝ) < 1 + k)]
  have h9Aux : Real.log 9 < 3 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr expStrictBound_10.1
  have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hE := logBound_431 (F := F)
  have hE1 : 1 ≤ cfAux_2 F := by
    linarith [Real.log_natCast_nonneg (finrank ℚ F), valueNonneg_11 (F := F)]
  have : (k : ℝ) + 3 ≤ (k + 3) * cfAux_2 F := by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  linarith [valueNonneg_11 (F := F)]
/-- 化简后证明差的上界。 -/
theorem subLeMax (v : InfinitePlace F) (a b : F) : v (a - b) ≤ v a + v b := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _
/-- 化简后证明和式的上界。 -/
theorem sumBound_80 {φ : Type} [Fintype φ] (v : InfinitePlace F) (z : φ → F) : v (∑ f, z f) ≤ ∑ f,
    v (z f) := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sum]
  exact norm_sum_le _ _
/-- 由多项式不等式推出维数至少为一。 -/
theorem oneBound_102 : 1 ≤ finrankExp F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have he : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp valueNonneg_11
  rw [finrankExp]
  nlinarith [one_le_pow₀ (n := 2) hd]
/-- 改写后证明乘积恒等式。 -/
theorem heightEqExp {φ : Type} [Fintype φ] (x : φ → F) :
    ∏ f, Height.mulHeight₁ (x f) = Real.exp (finrank ℚ F * ∑ f, ht (x f)) := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [AbcStatement.ht, mul_div_cancel₀ _ hd, Height.logHeight₁_eq_log_mulHeight₁,
      Real.exp_log (Height.mulHeight₁_pos _)]
/-- 由div_nonneg推出ht非负。 -/
theorem valNonneg2 (x : F) : 0 ≤ ht x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
end ArithAllDegreesFormCond_76
open ArithAllDegreesFormCond_76 in
/-- 清分母后证明该结论。 -/
theorem hcoverFractionalIdeal : ArithAllDegreesFormCond_76 := by
  intro hcover hbal_2 F _ _ φ _ x
  classical
  obtain ⟨K, hK0, h1K, hxK, hrep, hN1, wittVector_115⟩ := fractionalIdealEq_7 x
  set FderivCond : ℝ := ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) with fderivCondFractionalIdeal
  set H := ∑ f, ht (x f) with hP3
  set c := finrankExp F with hCEqAdd
  set m : InfinitePlace F → ℝ := fun v => ⨆ i, v (elimAux_89 x i) with hMEqAdd
  have hc : 0 < c := valuePos_38
  have hd : 0 < finrank ℚ F := finrank_pos
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun f _ => valNonneg2 (x f)
  have hm1 : ∀ v, 1 ≤ m v := fun v => Finite.le_ciSup_of_le none (by simp [elimAux_89])
  have hmxImpl : ∀ v f, v (x f) ≤ m v := fun v f => Finite.le_ciSup_of_le (some f) le_rfl
  have hP1 : 1 ≤ ∏ v : InfinitePlace F, m v ^ v.mult := by
    exact Finset.one_le_prod₀ fun v _ => one_le_pow₀ (hm1 v)
  have hInfinitePlaceEqBy_2 : FderivCond * ∏ v : InfinitePlace F, m v ^ v.mult ≤ Real.exp (finrank ℚ F * H) := by
    rw [wittVector_115, ← heightEqExp]
    exact heightBound_17 x
  have hIdealDistinct_3 : 0 ≤ FderivCond := by linarith
  have hIdealEqPosOfNeZero_2 : FderivCond ≤ Real.exp (finrank ℚ F * H) := le_trans (le_mul_of_one_le_right hIdealDistinct_3 hP1) hInfinitePlaceEqBy_2
  set s : ℝ := FderivCond ^ ((finrank ℚ F : ℝ)⁻¹) with hsdef
  have hs1 : 1 ≤ s := Real.one_le_rpow hN1 (by positivity)
  have realAux_43 : s ≤ Real.exp H := by
    calc s ≤ Real.exp (finrank ℚ F * H) ^ ((finrank ℚ F : ℝ)⁻¹) :=
          Real.rpow_le_rpow hIdealDistinct_3 hIdealEqPosOfNeZero_2 (by positivity)
      _ = Real.exp H := by
        rw [← Real.exp_mul]
        congr 1
        field_simp
  have hInfinitePlaceEq_13 : ∏ _v : InfinitePlace F, s ^ _v.mult = FderivCond := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, hsdef,
        Real.rpow_inv_natCast_pow hIdealDistinct_3 hd.ne']
  have hI0 : K⁻¹ ≠ 0 := inv_ne_zero hK0
  have hI : ∀ z ∈ K⁻¹, ∀ k ∈ K, ∃ t : 𝓞 F, (t : F) = z * k := fun z hz k hk => by
    obtain ⟨t, ht⟩ := (FractionalIdeal.mem_one_iff _).mp
        ((FractionalIdeal.mem_inv_iff hK0).mp hz k hk)
    exact ⟨t, ht⟩
  obtain ⟨u, hIntegerEq_2, hu⟩ := hbal_2 F K⁻¹ (fun _ => s) hI0 (fun _ => by positivity) hInfinitePlaceEq_13.symm.le
  obtain ⟨U, hU⟩ := hI u hIntegerEq_2 1 h1K
  rw [mul_one] at hU
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hU0Aux : U ≠ 0 := by
    rintro rfl
    have := (hu v₀).1
    simp only [← hU, map_zero] at this
    nlinarith
  have independentAux_3 : (U : F) ≠ 0 := by exact_mod_cast hU0Aux
  have hJ0Aux : FractionalIdeal.spanSingleton (𝓞 F)⁰ (U : F) * K ≠ 0 :=
    mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr independentAux_3) hK0
  have hKn : FractionalIdeal.absNorm K ≠ 0 := by rwa [Ne, FractionalIdeal.absNorm_eq_zero_iff]
  have hIdealEq_28 : ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (U : F) * K) :
      ℚ) : ℝ) ≤
      ∏ v : InfinitePlace F, (3 * c) ^ v.mult := by
    have hFractionalIdealEq : FderivCond = (((FractionalIdeal.absNorm K : ℚ) : ℝ))⁻¹ := by
      rw [fderivCondFractionalIdeal, map_inv₀]; push_cast; rfl
    have hCoeffNormEqMulPos : (0 : ℝ) < ((FractionalIdeal.absNorm K : ℚ) : ℝ) := by
      have := FractionalIdeal.absNorm_nonneg K
      exact_mod_cast lt_of_le_of_ne this (Ne.symm hKn)
    rw [map_mul, FractionalIdeal.absNorm_span_singleton (𝓞 F), Rat.cast_mul,
        ← InfinitePlace.prod_eq_abs_norm]
    calc (∏ v : InfinitePlace F, v (U : F) ^ v.mult) * ((FractionalIdeal.absNorm K : ℚ) : ℝ)
        ≤ (∏ v : InfinitePlace F, (3 * c * s) ^ v.mult) *
            ((FractionalIdeal.absNorm K : ℚ) : ℝ) := by
          gcongr with v
          rw [hU]
          exact (hu v).2
      _ = ∏ v : InfinitePlace F, (3 * c) ^ v.mult := by
          simp_rw [mul_pow (3 * c) s]
          rw [Finset.prod_mul_distrib, hInfinitePlaceEq_13, hFractionalIdealEq, mul_assoc, inv_mul_cancel₀ hCoeffNormEqMulPos.ne', mul_one]
  obtain ⟨Mf, hMJ, hM⟩ := hbal_2 F _ (fun _ => 3 * c) hJ0Aux (fun _ => by positivity) hIdealEq_28
  obtain ⟨k, hKBound, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hMJ
  obtain ⟨M, hMk⟩ := hI u hIntegerEq_2 k hKBound
  rw [← hU] at hMk
  obtain ⟨a, rfl⟩ := hrep k hKBound
  set N : InfinitePlace F → ℝ := fun v => Real.exp H / m v with hXEq_2
  have hNpos : ∀ v, 0 < N v := fun v => div_pos (Real.exp_pos _) (by linarith [hm1 v])
  have hInfinitePlaceEqBy : FderivCond ≤ ∏ v : InfinitePlace F, N v ^ v.mult := by
    have hP0 : 0 < ∏ v : InfinitePlace F, m v ^ v.mult := by linarith
    simp_rw [hXEq_2, div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
        ← Real.exp_nat_mul,
      le_div_iff₀ hP0]
    exact hInfinitePlaceEqBy_2
  choose isUnitMemMaximalIdeal hcoverHNpos huf using fun f => hcover F K⁻¹ N hI0 hNpos hInfinitePlaceEqBy
      (mixedEmbedding F (a (some f) : F))
  choose t₀ ht₀ using fun f => hI (isUnitMemMaximalIdeal f) (hcoverHNpos f) 1 h1K
  choose t ht using fun f => hI (isUnitMemMaximalIdeal f) (hcoverHNpos f) (x f) (hxK f)
  set g : φ → 𝓞 F := fun f => a (some f) - t₀ f with hgdef
  set μ : 𝓞 F := a none + ∑ f, t f with fractionalIdeal_5
  have hg : ∀ (v : InfinitePlace F) f, v (g f : F) ≤ c * N v := by
    intro v f
    have := huf f v
    rw [← map_sub, mixedEmbedding.normAtPlace_apply] at this
    simpa [hgdef, ht₀] using this
  have hgx : ∀ (v : InfinitePlace F) f, v ((g f : F) * x f) ≤ c * Real.exp H := by
    intro v f
    rw [map_mul]
    calc v (g f : F) * v (x f) ≤ c * N v * m v :=
          mul_le_mul (hg v f) (hmxImpl v f) (by positivity) (mul_pos hc (hNpos v)).le
      _ = c * Real.exp H := by
          rw [hXEq_2]
          field_simp [(by linarith [hm1 v] : m v ≠ 0)]
  have heq : (M : F) = U * (∑ f, (g f : F) * x f + μ) := by
    rw [hMk, fractionalIdeal_5, hgdef]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib, ht₀, ht, mul_one]
    ring
  have hu' : ∀ v : InfinitePlace F, c * s ≤ v (U : F) ∧ v (U : F) ≤ 3 * c * s := fun v => hU ▸ hu v
  have hM' : ∀ v : InfinitePlace F, c * (3 * c) ≤ v (M : F) ∧ v (M : F) ≤ 3 * c * (3 * c) :=
      fun v => hMk ▸ hM v
  have hc1 : 1 ≤ c := oneBound_102
  have heH : 1 ≤ Real.exp H := Real.one_le_exp hH0
  set B : ℝ := (9 + Fintype.card φ) * c * Real.exp H with hBdefA
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ 9 + Fintype.card φ := by linarith [(Fintype.card φ).cast_nonneg (α := ℝ)]
    rw [hBdefA]
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hLogBound_43 : Real.log B ≤ H + (Fintype.card φ + 5) * cfAux_2 F := by
    rw [hBdefA, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    linarith [logLeAdd_18 (F := F) (Fintype.card φ)]
  have hCBd2 : c * Real.exp H ≤ B := by
    rw [hBdefA, mul_assoc]
    exact le_mul_of_one_le_left (by positivity)
        (by linarith [(Fintype.card φ).cast_nonneg (α := ℝ)])
  have hPolyEq_2 : ∀ v : InfinitePlace F, v (U : F) ≤ B := fun v => by
    rw [hBdefA]
    calc v (U : F) ≤ 3 * c * s := (hu' v).2
      _ ≤ 3 * c * Real.exp H := by gcongr
      _ ≤ _ := by gcongr; linarith [(Fintype.card φ).cast_nonneg (α := ℝ)]
  have hgB : ∀ (v : InfinitePlace F) f, v (g f : F) ≤ B := fun v f => by
    refine (hg v f).trans (le_trans ?_ hCBd2)
    rw [hXEq_2]
    exact mul_le_mul_of_nonneg_left (div_le_self (Real.exp_pos _).le (hm1 v)) hc.le
  have hμB : ∀ v : InfinitePlace F, v (μ : F) ≤ B := fun v => by
    have hμ : (μ : F) = M / U - ∑ f, (g f : F) * x f := by
      rw [heq]
      field_simp
      ring
    have hvU : 0 < v (U : F) := by nlinarith [(hu' v).1]
    calc v (μ : F) ≤ v ((M : F) / U) + v (∑ f, (g f : F) * x f) := by
          rw [hμ]; exact subLeMax _ _ _
      _ ≤ 9 * c + Fintype.card φ * (c * Real.exp H) := by
        gcongr
        · rw [map_div₀, div_le_iff₀ hvU]
          nlinarith [(hu' v).1, (hM' v).2]
        · calc v (∑ f, (g f : F) * x f) ≤ ∑ f, v ((g f : F) * x f) := sumBound_80 _ _
            _ ≤ ∑ _f : φ, c * Real.exp H := Finset.sum_le_sum fun f _ => hgx v f
            _ = _ := by simp
      _ ≤ B := by
        rw [hBdefA]
        nlinarith [(Fintype.card φ).cast_nonneg (α := ℝ)]
  refine ⟨g, U, M, μ, hU0Aux, ?_, ?_, ?_, heq, ?_⟩
  · rintro rfl
    have := (hM' v₀).1
    simp only [map_zero] at this
    nlinarith
  · refine (logBound_46 (B := 9 * c ^ 2) (by nlinarith) fun v => ?_).trans logLeMul_16
    nlinarith [(hM' v).2]
  · intro z hz
    simp only [List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hz
    refine le_trans (logBound_46 hB1 fun v => ?_) hLogBound_43
    rcases hz with rfl | rfl | ⟨f, rfl⟩
    · exact hPolyEq_2 v
    · exact hμB v
    · exact hgB v f
  · intro w f
    obtain ⟨r, hr⟩ := hI u hIntegerEq_2 (x f) (hxK f)
    rw [hU, ← hr]
    exact oneBound_9 w r
end Arithmetic.AllDegreesForm.UniformVojtaSteps
end
end

/- P.M57204 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps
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
private lemma genEqEval (hI : NumFieldFractionalIdealCond_2) {F : Type} [Field F] [NumberField F]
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
  have hL : 0 ≤ logRootDiscr F := by
    unfold logRootDiscr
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
      = Real.log 2 + 2 * Real.log (finrank ℚ F) + logRootDiscr F + Real.log (n + 3 / 2) := by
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
  have hprodA : 0 ≤ Real.log (finrank ℚ F) * logRootDiscr F := mul_nonneg hLdNonneg hL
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
end Arithmetic.AllDegreesForm.UniformVojtaSteps
end
end

/- P.M00247 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps
open NumberField Module modularCard
open scoped nonZeroDivisors
namespace ProCond_4
variable (F : Type) [Field F] [NumberField F]
/-- 由differentIdeal构造fractionalIdeal_2。 -/
abbrev fractionalIdeal_2 : FractionalIdeal (𝓞 F)⁰ F :=
  (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)
/-- 改写后证明fractionalIdeal_2非零。 -/
lemma fractionalIdealNeZero : fractionalIdeal_2 F ≠ 0 := by
  rw [fractionalIdeal_2, ne_eq, FractionalIdeal.coeIdeal_eq_zero]
  exact differentIdeal_ne_bot
/-- 改写后证明绝对范数恒等式。 -/
lemma fractionalIdealEqDiscr_2 : ((FractionalIdeal.absNorm (fractionalIdeal_2 F) : ℚ) : ℝ) = |(discr F :
    ℝ)| := by
  rw [fractionalIdeal_2, FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F)]
  simp [Nat.cast_natAbs]
/-- 改写后证明logRootDiscr非负。 -/
lemma valueNonneg_11 : 0 ≤ logRootDiscr F := by
  unfold logRootDiscr
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  have h := discr_ne_zero F
  have : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
  exact this
/-- 改写后证明指数恒等式。 -/
lemma expEqDiscr : Real.exp (logRootDiscr F) ^ finrank ℚ F = |(discr F : ℝ)| := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have hD : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  rw [← Real.exp_nat_mul, logRootDiscr, mul_div_cancel₀ _ hd.ne', Real.exp_log hD]
/-- 改写后证明指数恒等式。 -/
lemma infinitePlaceEqDiscr : ∏ w : InfinitePlace F, Real.exp (logRootDiscr F) ^ w.mult = |(discr F : ℝ)| := by
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, expEqDiscr]
/-- 改写后证明属于FractionalIdeal.dual。 -/
lemma xMemFractionalIdeal {x : F} (hx : ∀ y : 𝓞 F, ∃ m : ℤ, Algebra.trace ℚ F (x * y) = m) :
    x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro a ha
  obtain ⟨y, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
  obtain ⟨m, hm⟩ := hx y
  exact ⟨m, by rw [Algebra.traceForm_apply, hm]; simp⟩
/-- 由mul_mem_mul推出属于FractionalIdeal。 -/
lemma mulMemFractionalIdeal {u x : F} (hu : u ∈ fractionalIdeal_2 F)
    (hx : x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    u * x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have h := FractionalIdeal.mul_mem_mul hu hx
  rwa [fractionalIdeal_2, coeIdeal_differentIdeal ℤ ℚ F (𝓞 F),
    inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)] at h
/-- 改写后证明共轭绝对值的上界。 -/
lemma houseLeR {x : F} {r : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ r) : house x ≤ r := by
  rw [house, canonicalEmbedding.norm_le_iff]
  intro φ
  exact h (InfinitePlace.mk φ)
/-- 由多项式不等式推出对数的上界。 -/
lemma logEq_6 {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) :
    Real.log 6 + 2 * L + 2 * R ≤ 3 * (1 + L + R) := by
  have h6Aux : Real.log 6 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.add_one_le_exp 1
    calc (6 : ℝ) ≤ (1 + 1) ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [mul_nonneg hL hR]
end ProCond_4
open ProCond_4 in
/-- 由多项式不等式推出ProCond_4。 -/
theorem infinitePlaceExp_2 : ProCond_4 := by
  intro hB F _ _
  set N : InfinitePlace F → ℝ := fun _ => Real.exp (logRootDiscr F)
  obtain ⟨u, hu, hw⟩ := hB F (fractionalIdeal_2 F) N (fractionalIdealNeZero F) (fun _ => Real.exp_pos _)
    (by rw [fractionalIdealEqDiscr_2, infinitePlaceEqDiscr])
  obtain ⟨δ, -, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hu
  have hd : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr finrank_pos
  have hR := valueNonneg_11 F
  have hμ : 0 < finrankExp F * Real.exp (logRootDiscr F) := by
    unfold finrankExp; positivity
  refine ⟨δ, ?_, ?_, fun x hx => ?_⟩
  · rintro rfl
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have := (hw w).1
    simp only [N, map_zero] at this
    linarith
  · have hh : house ((δ : 𝓞 F) : F) ≤ 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * logRootDiscr F) := by
      apply houseLeR F fun w => (hw w).2.trans (le_of_eq ?_)
      simp only [N, finrankExp]
      rw [show 2 * logRootDiscr F = logRootDiscr F + logRootDiscr F by ring, Real.exp_add]
      ring
    have h1 : (1 : ℝ) ≤ 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * logRootDiscr F) := by
      have := Real.one_le_exp (by linarith : 0 ≤ 2 * logRootDiscr F)
      nlinarith
    calc varLocalHeight δ ≤ Real.log (6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * logRootDiscr F)) :=
          Real.log_le_log (by positivity) (max_le h1 hh)
      _ = Real.log 6 + 2 * Real.log (finrank ℚ F) + 2 * logRootDiscr F := by
          rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_exp]
          push_cast; ring
      _ ≤ 3 * cfAux_2 F := logEq_6 (Real.log_nonneg hd) hR
  · exact (FractionalIdeal.mem_one_iff _).mp (mulMemFractionalIdeal F hu (xMemFractionalIdeal F hx))
end Arithmetic.AllDegreesForm.UniformVojtaSteps
end
end

/- P.M92991 -/
/- 通过整系数模型和范数界控制分母。 -/
section
section
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
namespace MemMulMemMulInductionOnTheory
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
/-- 由depIffSupp.2推出属于smDep。 -/
theorem qMemDep {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : MatCoeffCarrier K n ι} (h : A ∈ smDep p _ K ω x)
    (hxy : x ≤ y) :
    A ∈ smDep p _ K ω y := depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans hxy
/-- 用归纳法证明属于smDep。 -/
theorem prodMemDep {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → MatCoeffCarrier K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ smDep p _ K ω (d i)) : ∏ i ∈ s, A i ∈ smDep p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using powDep (Submodule.zero_mem (smDep p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mulDep (h a (Finset.mem_insert_self _ _))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
/-- 由prodMemDep推出属于smDep。 -/
theorem prodMemSubmodDep {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → MatCoeffCarrier K n ι)
    (h : ∀ j, A j ∈ smDep p _ K ω γ) : ∏ j, A j ∈ smDep p _ K ω (a * γ) := by
  have := prodMemDep Finset.univ A (fun _ => γ) fun j _ => h j
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
/-- 用归纳法证明属于smDep。 -/
theorem mulMemDep_2 {ι : Type} {M : Submodule K (MatCoeffCarrier K n ι)} {c c' : ℝ} {x y : MatCoeffCarrier K n ι}
    (hx : x ∈ M * smDep p _ K 1 c) (hy : y ∈ smDep p _ K 1 c') : x * y ∈ M * smDep p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (mulDep hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz
/-- 由mul_le_mul'推出乘积的上界。 -/
theorem submodBound_11 {ι κ : Type} (r : Pt p κ (MatCoeffCarrier K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k)
    (hc : c ≤ c') :
    sm15 p K n b r * smDep p _ K 1 c ≤ sm15 p K n k r * smDep p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h =>
      qMemDep h (by exact_mod_cast hb)))
    fun _ h => qMemDep h hc
/-- 取isOfFinOrderEqValEq为⟨(l, j), h⟩。 -/
def isOfFinOrderEqValEq {ι : Type} (l : ι) (j : ℕ) (h : j < n) : inrE fun _ : ι => n := ⟨(l, j), h⟩
/-- 逐点定义grpOverInr。 -/
def grpOverInr (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : MatCoeffCarrier K n ι :=
  (aevalId p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)
/-- 由iterateFrobenius构造wittVector_63。 -/
def wittVector_63 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff
/-- 由定义得wittVector_63恒等式。 -/
theorem wittVectorEqCoeff_22 {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    wittVector_63 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl
/-- 清分母后证明属于smDep。 -/
theorem submodDepMembership_3 {ι : Type} (hn : 0 < n) (l : ι) : grpOverInr p K n l ∈ smDep p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (aevalId p (fun _ : ι => n) K l).coeff 0 = (X (isOfFinOrderEqValEq l 0 hn) : MatCoeffCarrier K n ι) := dif_pos hn
  rw [grpOverInr, hu, X_pow_eq_monomial]
  refine depIffSupp.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), idlEqP, Finsupp.weight_apply,
      Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [natBd, isOfFinOrderEqValEq, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp
omit [Fact p.Prime] in
/-- 分情形证明系数恒等式。 -/
theorem aevalEqEq_53 {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((aevalId p (fun _ : α => n) K a).coeff j) =
      (aevalId p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (aevalId p (fun _ : α => n) K a).coeff j = X (isOfFinOrderEqValEq a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (aevalId p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (aevalId p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]
/-- 改写后证明EvalCond。 -/
theorem evalCondDen_2 {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)}
    {a : ℕ} (P R : Fin a → MatCoeffCarrier K n (α ⊕ β)) (g : MatCoeffCarrier K n (α ⊕ β))
    (h : ∀ j, EvalCond p K n den num (P j - g * R j)) :
    EvalCond p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    have := h j S x h0 hrel
    rwa [map_sub, map_mul, sub_eq_zero] at this
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj,
      Finset.prod_mul_distrib, Fin.prod_const,
    sub_self]
/-- 改写后证明EvalCond。 -/
theorem evalCondDen_3 {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)}
    {Y Z : MatCoeffCarrier K n (α ⊕ β)} (a : ℕ) (h : EvalCond p K n den num (Y - Z)) :
    EvalCond p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]
/-- 改写后证明aevalEqInl_2恒等式。 -/
theorem pullInl {α β : Type} (u : α) :
    aevalEqInl_2 p K n (β := β) u = pull p K n Sum.inl (grpOverInr p K n u) := by
  rw [grpOverInr, map_pow, aevalEqEq_53]
  rfl
/-- 逐点验证aevalEqInl恒等式。 -/
theorem denPull {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    aevalEqInl p K n (β := β) den =
      pull p K n Sum.inl ((mvPolyWittVector p K (aevalId p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1)) := by
  rw [map_pow, aevalEqInl]
  congr 1
  have hmapAux : (WittVector.map (pull p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (mvPolyWittVector p K (aevalId p (fun _ : α => n) K)) = mvPolyWittVector p K fun a =>
          aevalId p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [mvPolyWittVector, comp_eval₂Hom, mvPolyWittVector]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff]
      exact aevalEqEq_53 a j
  rw [← hmapAux, RingHom.comp_apply, WittVector.map_coeff]
  rfl
variable [CharP K p]
/-- 改写后证明属于smDep。 -/
theorem denSubmodDep {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)} {N : ℕ}
    (hden : den.totalDegree ≤ N) : aevalEqInl p K n (β := β) den ∈ smDep p
    (fun _ : α ⊕ β => n) K 1 N := by
  have key : aevalEqInl p K n (β := β) den =
      ((wittVector_63 p n (MatCoeffCarrier K n (α ⊕ β))).comp
          (mvPolyWittVector p K fun a => aevalId p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, mvPolyWittVector, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((wittVector_63 p n (MatCoeffCarrier K n (α ⊕ β))).comp
      (WittVector.map (algebraMap K (MatCoeffCarrier K n (α ⊕ β))))) (den.coeff m) =
      algebraMap K (MatCoeffCarrier K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, wittVectorEqCoeff_22, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (qMemDep (prodMemDep _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => powDep (submodDepMembership_3 (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this
end MemMulMemMulInductionOnTheory
end Arithmetic.V.DegreeOneTransfer
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.submoduleMatrix.IntegerPointTransfer
section grpPrimes2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}
/-- 取elimInr_16为⟨(l, 0), Nat.succ_pos m⟩。 -/
def elimInr_16 (m : ℕ) (l : ι) : inrE fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩
/-- 化简后证明系数恒等式。 -/
theorem aevalEqEqSuccPos (m : ℕ) (l : ι) :
    (aevalId p (fun _ : ι => m + 1) K l).coeff 0 = X (elimInr_16 m l) := by
  simp only [aevalId, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  rfl
/-- 改写后证明和式恒等式。 -/
theorem grpOverEqSuccPos (m : ℕ) (l : ι) :
    grpOver p (fun _ : ι => m + 1) K (X l) = X (elimInr_16 m l) ^ p ^ m := by
  rw [grpOver, aeval_X, aevalEqEqSuccPos, Nat.add_sub_cancel]
/-- 清分母后证明幂恒等式。 -/
theorem depAux_48 (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * natBd p (elimInr_16 m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [natBd, elimInr_16, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp
/-- 改写后证明属于sm15。 -/
theorem coeffMemAdd (m : ℕ) {κ : Type} (r : Pt p κ (psIdl K fun _ : ι => m + 1))
    (k : ℕ) (i : κ)
    (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ sm15 p K (m + 1) k r := by
  have hd : idlEqP p (1 : κ → ℝ)
      (Finsupp.single (elimInr_16 m i) (p ^ m)) = 1 := by
    rw [idlEqP, Finsupp.weight_single, nsmul_eq_mul]
    exact depAux_48 m 1 i
  have hs : ∀ a ∈ (X (elimInr_16 m i) ^ p ^ m :
      psIdl K fun _ : κ => m + 1).support, a = Finsupp.single (elimInr_16 m i) (p ^ m) := by
    intro a ha
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (elimInr_16 m i) ^ p ^ m,
      Submodule.mem_inf.2 ⟨depIffSupp3.2 fun a ha => ?_, depIffSupp.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (elimInr_16 m i) ^ p ^ m) = (r i).coeff 0 ^ p ^ m
    rw [map_pow, ev, aeval_X]
    try rfl
set_option maxHeartbeats 1200000 in
/-- 逐步推得属于smDep。 -/
theorem grpOverMemSubmodDep_2 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ)
    (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    grpOver p (fun _ : ι => m + 1) K F ∈ smDep p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine depIffSupp.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := FinsuppWt.bMonomial
    (φ := grpOver p (fun _ : ι => m + 1) K) (Q := F) (b := b)
    (f := fun l => elimInr_16 m l) (e := fun _ => p ^ m)
    (fun l => grpOverEqSuccPos m l) hb
  have hw : idlEqP p τ (FinsuppWt.up (fun l => elimInr_16 m l)
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    FinsuppWt.finsupp9 (f := elimInr_16 m) (e := fun _ => p ^ m) (w := τ)
      (w' := fun v : inrE (fun _ : ι => m + 1) => τ v.1.1 * natBd p v)
      (fun l => depAux_48 m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars_iff_mem_support l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht
end grpPrimes2
section frobenius
variable {p : ℕ} [Fact p.Prime]
/-- 由iterateFrobenius构造wittVector_25。 -/
def wittVector_25 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff
/-- 由定义得wittVector_25恒等式。 -/
theorem wittVectorEqCoeff_3 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    wittVector_25 R m w = w.coeff 0 ^ p ^ m := rfl
variable {K : Type} [Field K] [CharP K p]
/-- 化简后证明和式恒等式。 -/
theorem wittVectorEqGrpOver {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    wittVector_25 (psIdl K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => aevalId p (fun _ : ι => m + 1) K (y l)) P) =
      grpOver p (fun _ : ι => m + 1) K (rename y (map (wittVector_25 K m) P)) := by
  have h : (wittVector_25 (psIdl K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => aevalId p (fun _ : ι => m + 1) K (y l)) =
      (grpOver p (fun _ : ι => m + 1) K).toRingHom.comp
          ((rename y).toRingHom.comp (map (wittVector_25 K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, wittVectorEqCoeff_3,
          WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, grpOver, aeval_C,
            MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', wittVectorEqCoeff_3, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, grpOver, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P
/-- 改写后证明和式恒等式。 -/
theorem denGrpOver {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    aevalEqInl p K (m + 1) (β := β) den = grpOver p _ K (rename Sum.inl (map (wittVector_25 K m) den)) := by
  rw [← wittVectorEqGrpOver m Sum.inl den, wittVectorEqCoeff_3, aevalEqInl, mvPolyWittVector, MvPolynomial.algebraMap_eq,
      Nat.add_sub_cancel,
    coe_eval₂Hom]
/-- 改写后证明aevalEqInl_2恒等式。 -/
theorem grpOverInl {α β : Type} (n : ℕ) (a : α) : aevalEqInl_2 p K n (β := β) a =
    grpOver p _ K (X (.inl a)) := by
  rw [aevalEqInl_2, grpOver, aeval_X]
/-- 改写后证明属于sm15。 -/
theorem grpOverMemEval {ι κ γ : Type} (m k : ℕ) (hk : 1 ≤ k)
    (Rel : κ → MvPolynomial γ (WittVector p K))
    (y : κ → γ → ι) (q : κ) :
    grpOver p (fun _ : ι => m + 1) K (rename (y q) (map (wittVector_25 K m) (Rel q))) ∈
      sm15 p K (m + 1) k
        (fun q => eval₂ (WittVector.map C) (fun l => aevalId p (fun _ : ι => m + 1) K (y q l))
            (Rel q)) := by
  rw [← wittVectorEqGrpOver, wittVectorEqCoeff_3]
  exact coeffMemAdd m _ k q hk
/-- 由totalDegree推出map的上界。 -/
theorem mvPolyLeTotalDegree {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)
/-- 改写后证明属于smDep。 -/
theorem depMembership_4 {ι : Type} (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    grpOver p (fun _ : ι => m + 1) K (X l) ∈ smDep p _ K τ (τ l) := by
  have h := grpOverMemSubmodDep_2 (p := p) (K := K) m (X l) τ (τ l) hl (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rwa [totalDegree_X, Nat.cast_one, mul_one] at h
end frobenius
section pull
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 改写后证明pull恒等式。 -/
theorem pullEq_23 {σ ι : Type} (n : ℕ) (e : σ → ι) (c : K) : pull p K n e (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (pull p K n e).commutes c
/-- 分情形证明WittVector.map恒等式。 -/
theorem wittVectorEqAevalEq_3 {σ ι : Type} (n : ℕ) (e : σ → ι) (l : σ) :
    WittVector.map (pull p K n e).toRingHom (aevalId p (fun _ : σ => n) K l) =
        aevalId p (fun _ : ι => n) K (e l) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · have hX : (aevalId p (fun _ : σ => n) K l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [aevalId, WittVector.coeff_mk, h, ↓reduceDIte]
    rw [hX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, pull]
    exact depEqCoeff _ _
  · simp only [aevalId, WittVector.coeff_mk, h, ↓reduceDIte, map_zero]
/-- 逐点验证WittVector.map恒等式。 -/
theorem wittVectorEqEval {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ)
    (P : MvPolynomial γ (WittVector p K)) :
    WittVector.map (pull p K n e).toRingHom
        (eval₂ (WittVector.map C) (fun l => aevalId p (fun _ : σ => n) K (y l)) P) =
      eval₂ (WittVector.map C) (fun l => aevalId p (fun _ : ι => n) K (e (y l))) P := by
  rw [eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun w => ?_
    ext j
    simp only [RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, pullEq_23]
  · funext l
    exact wittVectorEqAevalEq_3 n e (y l)
end pull
section sm82
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
/-- 由线性关系推出属于smDep。 -/
theorem powMemDep_3 {M : Submodule K (psIdl K dep)} {x y : psIdl K dep} {c : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ smDep p dep K 1 c)
    (hy : y ∈ smDep p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) :
        x ^ E - y ^ E ∈ M * smDep p dep K 1 (2 * E * c) := by
  rw [← (Commute.all x y).geom_sum₂_mul E, mul_comm (∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i))]
  refine Submodule.mul_mem_mul hxy (Submodule.sum_mem _ fun i hi => ?_)
  have hi' : i ≤ E := (Finset.mem_range.1 hi).le
  refine depBound_5 ?_ (mulDep (powDep hx i) (powDep hy (E - 1 - i)))
  have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
  have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
  linarith
end sm82
end Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory
end
end
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer
open NumberField Module Arithmetic.modularCard Arithmetic.F AbcStatement
/-- 改写后证明ht的上界。 -/
theorem oneNeZeroHspanLe {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ht (x : F) ≤ varLocalHeight x := by
  have h := finrankCastPos_2 F x 1 one_ne_zero
  have hspanA : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  have hN : logNorm (1 : 𝓞 F) = 0 := by simp [logNorm]
  rw [hspanA, Ideal.absNorm_top, hN] at h
  have h1 : ((1 : 𝓞 F) : F) = 1 := rfl
  rw [h1, div_one] at h
  simp only [Nat.cast_one, Real.log_one, add_zero, zero_add] at h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * varLocalHeight x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold varLocalHeight
    exact Real.log_le_log (by positivity) (max_le_max le_rfl (houseBound_14 w _))
  rw [← Finset.sum_mul, infinitePlaceEqFinrank_4] at hle
  have : (finrank ℚ F : ℝ) * ht (x : F) ≤ finrank ℚ F * varLocalHeight x := h ▸ hle
  exact le_of_mul_le_mul_left this hd
/-- 改写后证明intHt恒等式。 -/
theorem normEqNormFinrank {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (hx : x ≠ 0) :
    intHt (Algebra.norm ℤ x) = logNorm x := by
  unfold intHt logNorm
  rw [max_eq_right (NormEqProdEmbeddingsHxyTheory.absNormBound x hx)]
/-- 分情形证明NumFieldMaxCond。 -/
theorem finrankFinrankPos : NumFieldMaxCond := by
  intro F _ _
  refine ⟨oneLeLogDiscr_2, fun x y => ?_⟩
  obtain ⟨hmul, haddAux, hneg, hnn, hdivAux, hnorm, -, hint⟩ := finrankBoundFinrankNonneg F x y
  refine ⟨hmul, haddAux, hneg, hnn, hdivAux, oneNeZeroHspanLe x, ?_, ?_, ?_, fun n => (hint n).1⟩
  · by_cases hx : x = 0
    · subst hx
      have : (0 : ℝ) ≤ finrank ℚ F * varLocalHeight (0 : 𝓞 F) := mul_nonneg (by positivity) hnn
      simpa [intHt] using this
    · rw [normEqNormFinrank x hx]
      exact (hnorm hx).2
  · intro hx
    rw [normEqNormFinrank x hx, infinitePlaceEqNormFinrank x hx]
  · intro L hL
    refine ⟨fun h w => ?_, lBound_8 hL⟩
    have h1 : w (x : F) ≤ Real.exp (varLocalHeight x) := by
      unfold varLocalHeight
      rw [Real.exp_log (by positivity)]
      exact (houseBound_14 w _).trans (le_max_right _ _)
    exact h1.trans (Real.exp_le_exp.2 h)
end Arithmetic.V.DegreeOneTransfer
end
end

/- P.M04010 -/
/- 通过整系数模型和范数界控制分母。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.MatFld
open MvPolynomial Arithmetic.V.DegreeOneTransfer Arithmetic.V.DegreeOneTransfer.SubstitutionMonTheory
open CardAbs.PolyMvPolyCond_5 (boundedDegree_6 boundedDegree_3 boundedDegree)
open HeightBounds.MvPolyIsHomogCond_11 (boundedDegreeRename boundedDegree_5)
namespace FiniteOfDegreeEqTotalDegreeTheory
/-- 由比值定义DegreeCarrier。 -/
abbrev DegreeCarrier (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}
/-- 给出Finite的实例。 -/
instance {σ : Type} [Finite σ] (κ : ℕ) : Finite (DegreeCarrier σ κ) :=
    (Finsupp.finite_of_degree_eq κ).to_subtype
/-- 给出Fintype的实例。 -/
noncomputable instance {σ : Type} [Finite σ] (κ : ℕ) : Fintype (DegreeCarrier σ κ) :=
    Fintype.ofFinite _
/-- 用外延性验证基数的上界。 -/
theorem cardBound_61 (σ : Type) [Fintype σ] (κ : ℕ) :
    Fintype.card (DegreeCarrier σ κ) ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  have h := Fintype.card_le_of_injective
    (fun b : DegreeCarrier σ κ => fun s : σ =>
      (⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩ : Fin (κ + 1)))
    (fun b b' h => Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s)))
  simpa [Fintype.card_fun, Fintype.card_fin] using h
/-- 化简后证明BddDegA。 -/
theorem boundedDegreeDegree {τ : Type} (s : τ →₀ ℕ) : BddDegA s.degree (monomial s (1 : ℤ)) := by
  classical
  refine ⟨(totalDegree_monomial s one_ne_zero).trans_le (le_of_eq rfl), ?_⟩
  simpa [support_monomial] using Nat.one_le_two_pow
/-- 改写后证明BddDegA。 -/
theorem boundedDegreeMvPoly {τ : Type} (i : τ) : BddDegA 1 (X i : MvPolynomial τ ℤ) := by
  have h := boundedDegreeDegree (Finsupp.single i 1)
  rw [Finsupp.degree_single] at h
  exact h
/-- 改写后证明BddDegA。 -/
theorem boundedDegree_21 {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : BddDegA g P)
    (hQ : BddDegA g Q) :
    BddDegA (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact boundedDegree_6 hP (boundedDegree_5 hQ)
/-- 由整数约束推出BddDegA。 -/
theorem boundedDegreeDen {γ α β σ μ : Type} (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) (a E g : ℕ) (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (hden : BddDegA g den)
    (hnum : ∀ l, BddDegA g (num l)) (ha : a ≤ g) (hE : E ≤ g) (hmonAux : ∀ i, (mon i).degree ≤ g)
    (q : β ⊕ Bool ⊕ μ × μ) : BddDegA (2 * g + 4) (mvPolyAux_71 den num e u a E mon q) := by
  rcases q with l | b | ⟨b, i⟩
  · simp only [mvPolyAux_71]
    exact boundedDegree (by omega) (boundedDegree_21 (boundedDegree_3 (boundedDegreeRename _ hden) (boundedDegreeMvPoly _))
      (boundedDegree (by omega) (boundedDegreeRename _ (hnum l))))
  · cases b
    · simp only [mvPolyAux_71]
      exact boundedDegree (by omega) (boundedDegree_21 (boundedDegree (by omega : 1 ≤ 1 + g) (boundedDegreeMvPoly _))
        (boundedDegree_3 (boundedDegreeMvPoly _) (boundedDegreeRename _ hden)))
    · simp only [mvPolyAux_71]
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      have hm := boundedDegreeDegree ((Finsupp.single
          (Sum.inr (Sum.inl (Sum.inl u)) : γ ⊕ ArithCarrier_2 α β μ) a) +
        Finsupp.single (Sum.inr (Sum.inr (Sum.inl 1))) E)
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hm
      exact boundedDegree (by omega) (boundedDegree_21
          (boundedDegree (by omega : 1 ≤ 2 * g + 3) (boundedDegreeMvPoly _))
        (boundedDegree (by omega : a + E ≤ 2 * g + 3) hm))
  · simp only [mvPolyAux_71]
    have h1 := boundedDegree_3 (boundedDegreeMvPoly (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) :
        γ ⊕ ArithCarrier_2 α β μ))
      (boundedDegreeRename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (boundedDegreeDegree (mon i)))
    have h2 := boundedDegree_3 (boundedDegreeMvPoly (Sum.inr (Sum.inr (Sum.inl 3)) : γ ⊕ ArithCarrier_2 α β μ))
      (boundedDegreeMvPoly (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ ArithCarrier_2 α β μ))
    have h3 := boundedDegree_6 (boundedDegree (by have := hmonAux i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (boundedDegree (by omega : 1 + 1 ≤ g + 1) h2)
    exact boundedDegree (by omega) (boundedDegree_21
        (boundedDegree (by omega : 1 ≤ g + 1 + 1) (boundedDegreeMvPoly _)) h3)
section CoeffH
variable {G : ℕ → ℕ} {b i j x y : ℕ}
end CoeffH
end FiniteOfDegreeEqTotalDegreeTheory
end Arithmetic.V.EffectiveForm.MatFld
end
end
end
