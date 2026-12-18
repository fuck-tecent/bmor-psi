import Conjectures.Goldbach.AlreadFieldsFixed.WittUnitsAndDerivatives
import Conjectures.Goldbach.AlreadFieldsFixed.FractionalIdealCovers
import Conjectures.Goldbach.AlreadFieldsFixed.SquareZeroLifts
import Conjectures.Goldbach.AlreadFieldsFixed.EliminationCoefficients
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldVanishing2

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 在数域上估计范数与分母，利用环同态的求值公式传递约束。 -/

/- P.M18404 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalities
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.submoduleMatrix.RationalPointAux modularCard
open AbcStatement (ht)
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Arithmetic.V.DegreeOneTransfer (specialize SubmodDenCond MvPDen MvPolyIsHomogCond_5)
open Arithmetic.V.FinitePlaceCoreTheory (FrameTopSideSideData PrimeWittVectorCond_4)
open Arithmetic.V.EffectiveForm (BddDegA CardBddDegreeCond NumFieldQuotOfSizeCond)
open Fintype (card)
/-- 要求MvPolyAevalCond_2。 -/
def NumFieldInfinitePlaceCond_3 {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
    (e B : ℕ) (δ C r ρ : ℝ) :
    Prop := ∀ (F : Type) [Field F] [NumberField F]
    (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    logFinrank B F ≤ ρ * J → AevalCond_2 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
    ht ϑ ≤ C * J → derivationAux_2 c t 𝒜.D ≠ 0 → evalDerivation c t ϑ 𝒜.W = 0 → (∀ f, evalDerivation c t ϑ (𝒜.β f) ≠ 0) →
    (∀ (w : FinitePlace F) i, w (evalDerivation c t ϑ (𝒜.z (b w) i) / derivationAux_2 c t 𝒜.D) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (evalDerivation c t ϑ (𝒜.z (a v) i) / derivationAux_2 c t 𝒜.D) ≤ 1) →
    δ * finrank ℚ F * J ≤ infinitePlaceMult_2 (fun f => evalDerivation c t ϑ (𝒜.β f) / derivationAux_2 c t 𝒜.D) a b →
    MvPolyAevalCond_2 e (r * J) fun l => t (.inl l)
variable (G : ℕ → ℕ)
/-- 要求所需的ρ存在。 -/
def DenMvPolyCond_5 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
    (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E g : ℕ) (r : ℝ), 0 < n →
  n + k + a + a' + κ + E + card γ + card α + card β + card σ ≤ g → BddDegA g den →
      (∀ l, BddDegA g (num l)) →
  1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumFieldDenMvPolyMonData den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * logNorm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittVectorSubfieldCarrier p), k < p → IsUnit (s M) →
      aevalEqInl p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      SubmodDenCond p _ n (specialize (s ∘ c) den)
          (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    MvPolyIsHomogCond_5 κ (r * J) fun i => z (.inl (e i))
/-- 要求所需的ρ存在。 -/
def DenMvPolyCond_6 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + κ + card γ + card α + card β + card σ ≤ g → BddDegA g den →
      (∀ l, BddDegA g (num l)) →
  1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ)
      (c : γ → 𝓞 F) z τ M,
    NumFieldDenMvPolyMonData den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1 / k) * J ≤ logNorm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittVectorSubfieldCarrier p), k < p → IsUnit (s M) →
      MvPDen p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    MvPolyIsHomogCond_5 κ (r * J) fun i => z (.inl (e i))
/-- 要求所需的C存在。 -/
def CardNumFieldCond_3 : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ, C ≤ G (card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
      (∀ i, varLocalHeight (y i) ≤ Y) →
    L + Y + C * cfAux_2 F ≤ Real.log w →
        (∀ c : μ → 𝓞 F, (∀ i, varLocalHeight (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠
        0 ∧ ∀ b i,
      varLocalHeight (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L + C * cfAux_2 F ∧
      varLocalHeight (t b) ≤ 2 * Real.log w ∧ varLocalHeight (v b i) ≤ 2 * Real.log w
/-- 要求所需的c₀存在。 -/
def PrimeDenCond : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∃ c₀ ≤
    G (N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ, ∀ k' ≥ G (N + n + k + a + a' + κ + E + Γ),
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (WittVectorSubfieldCarrier p)) (num : β → MvPolynomial α (WittVectorSubfieldCarrier p)) (e : σ → α) (u : α)
    (mon : μ → σ →₀ ℕ)
    (τ : ArithCarrier_2 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N →
        Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
        SubmodDenCond p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + Γ) * s ≤ γ 2 → ∀ x : ArithCarrier_2 α β μ → WittVectorSubfieldCarrier p,
      SubmodSubfieldSubfieldCond p n 3 k' x (mvPolyAux_28 den num e E mon) (inrInl_5 u) (arithmeticAllDegreesForm_11 a Γ) τ γ →
      (eval (fun l => x (.inl (.inl l))) den *
          (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0
/-- 要求所需的N存在。 -/
def CardNumFieldCond : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A g₀ : ℕ) (C : ℝ),
    card ζ + card φ + A ≤ g₀ → C ≤ g₀ →
  ∃ N ≤ G g₀,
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
/-- 要求该结论。 -/
def IdealMvPolyCond_9 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (e B : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.CharZeroMvPolyCond_2 I → UniformlyEncardCond.MvPolyAevalCond_6 E τ →
      UniformlyEncardCond.ElimInrH 𝒜 M τ ℬ →
    NumFieldInfinitePlaceCond_3 ℬ I e B δ C r ρ → NumFieldInfinitePlaceCond_3 𝒜 I e B δ C r ρ
/-- 要求DenMvPolyCond_6。 -/
def EffectiveFormLiftCond_3 : Prop := NumFieldLogFinrankCond → ∀ G G', EffectiveForm.Lift G G' → EffectiveForm.MatFld.PrimeCharPCond_23 G →
  EffectiveForm.MatFld.MvPolyBddDegreeCond_2 G → DenMvPolyCond_5 G → DenMvPolyCond_6 G'
end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalities
end
end

/- P.M63391 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalities.NormAlgebraMapMulSuccTheory
open MvPolynomial NumberField Module Arithmetic.V
open Arithmetic.V.DegreeOneTransfer (specialize)
open Arithmetic.V.EffectiveForm (BddDegA)
open Arithmetic.V.EffectiveForm.MatFld.FiniteOfDegreeEqTotalDegreeTheory (boundedDegreeMvPoly boundedDegree_21 boundedDegreeDegree)
open Arithmetic.V.EffectiveForm.CardAbs.PolyMvPolyCond_5 (boundedDegree_6 boundedDegree_3 boundedDegree)
open Arithmetic.V.EffectiveForm.HeightBounds.MvPolyIsHomogCond_11 (boundedDegreeRename)
open Arithmetic.V.DegreeOneTransfer.SubstitutionMonTheory (renameEq renameEq_5)
variable {γ α β σ μ : Type}
/-- 定义mvPolyAux_71的取值规则。 -/
def mvPolyAux_71 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Unit ⊕ μ × μ → MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl _) => X (.inr (.inr (.inl 1))) -
      (1 + X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den ^ E)
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e)
          (monomial (mon i) 1) +
        X (.inr (.inr (.inl 2))) * X (.inr (.inr (.inr (.inr (b, i, false))))))
/-- 改写后证明specialize恒等式。 -/
theorem mvPolyEq_36 {R : Type} [CommRing R] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R)
    (q : β ⊕ Unit ⊕ μ × μ) :
    specialize c (mvPolyAux_71 den num e E mon q) =
      mvPolyAux_28 (specialize c den) (fun l => specialize c (num l)) e E mon q := by
  have hX : ∀ v : ArithCarrier_2 α β μ, specialize c
      (X (Sum.inr v) : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ) = X v :=
    fun v => by simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ, specialize c (P - Q) =
      specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have haddAux : ∀ P Q : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ, specialize c (P + Q) =
      specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ, specialize c (P * Q) =
      specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have hpowA : ∀ (P : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ) (m : ℕ), specialize c (P ^ m) =
      specialize c P ^ m :=
    fun P m => map_pow _ P m
  have honeA : specialize c (1 : MvPolynomial (γ ⊕ ArithCarrier_2 α β μ) ℤ) = 1 := map_one _
  rcases q with l | _ | ⟨b, i⟩
  · simp only [mvPolyAux_71, mvPolyAux_28, hsub, hmul, hX, renameEq]
  · simp only [mvPolyAux_71, mvPolyAux_28, hsub, haddAux, hmul, hpowA, honeA, hX, renameEq]
  · simp only [mvPolyAux_71, mvPolyAux_28, hsub, haddAux, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ ArithCarrier_2 α β μ) =
        Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      renameEq_5]
    simp
/-- 化简后证明BddDegA。 -/
theorem boundedDegreeMvPoly_2 {τ : Type} : BddDegA 0 (1 : MvPolynomial τ ℤ) := by
  have h := boundedDegreeDegree (τ := τ) 0
  simpa using h
/-- 用归纳法证明BddDegA。 -/
theorem boundedDegree_4 {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ} (hP : BddDegA g P) (m : ℕ) :
    BddDegA (g * m) (P ^ m) := by
  induction m with
  | zero => simpa using (boundedDegreeMvPoly_2 (τ := τ))
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact boundedDegree_3 ih hP
/-- 由多项式不等式推出BddDegA。 -/
theorem boundedDegreeDen (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α)
    (E : ℕ) (mon : μ → σ →₀ ℕ) {g : ℕ} (hg : 1 ≤ g) (hden : BddDegA g den)
    (hnum : ∀ l, BddDegA g (num l))
    (hE : E ≤ g) (hmonAux : ∀ i, (mon i).degree ≤ g) (q : β ⊕ Unit ⊕ μ × μ) :
    BddDegA (g * g + g + 4) (mvPolyAux_71 den num e E mon q) := by
  have natural39 : g * E ≤ g * g := Nat.mul_le_mul_left g hE
  rcases q with l | _ | ⟨b, i⟩
  · simp only [mvPolyAux_71]
    exact boundedDegree (by omega) (boundedDegree_21 (boundedDegree_3 (boundedDegreeRename _ hden) (boundedDegreeMvPoly _))
      (boundedDegree (by omega) (boundedDegreeRename _ (hnum l))))
  · simp only [mvPolyAux_71]
    have h1 := boundedDegree_3 (boundedDegreeMvPoly (Sum.inr (Sum.inr (Sum.inl 0)) : γ ⊕ ArithCarrier_2 α β μ))
      (boundedDegree_4 (boundedDegreeRename (Sum.map id (Sum.inl ∘ Sum.inl)) hden) E)
    have h2 := boundedDegree_6 (boundedDegree (Nat.zero_le (1 + g * E)) boundedDegreeMvPoly_2) h1
    exact boundedDegree (by omega) (boundedDegree_21
        (boundedDegree (by omega : 1 ≤ 1 + g * E + 1) (boundedDegreeMvPoly _)) h2)
  · simp only [mvPolyAux_71]
    have h1 := boundedDegree_3 (boundedDegreeMvPoly (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) :
        γ ⊕ ArithCarrier_2 α β μ))
      (boundedDegreeRename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (boundedDegreeDegree (mon i)))
    have h2 := boundedDegree_3 (boundedDegreeMvPoly (Sum.inr (Sum.inr (Sum.inl 2)) : γ ⊕ ArithCarrier_2 α β μ))
      (boundedDegreeMvPoly (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ ArithCarrier_2 α β μ))
    have h3 := boundedDegree_6 (boundedDegree (by have := hmonAux i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (boundedDegree (by omega : 1 + 1 ≤ g + 1) h2)
    exact boundedDegree (by nlinarith) (boundedDegree_21
        (boundedDegree (by omega : 1 ≤ g + 1 + 1) (boundedDegreeMvPoly _)) h3)
/-- 用归纳法证明map恒等式。 -/
theorem mvPolyInductionOnEq {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (P : MvPolynomial (γ ⊕ α) ℤ) : map f (specialize c P) = specialize (f ∘ c) P := by
  unfold specialize
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => cases i <;> simp [hP]
/-- 清分母后证明logNorm恒等式。 -/
theorem logEq_28 {F : Type} [Field F] [NumberField F] (w : ℕ) (hw : 1 ≤ w) :
    logNorm (w : 𝓞 F) = Real.log w := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ finrank ℚ F := by
    rw [show (w : 𝓞 F) = algebraMap ℤ (𝓞 F)
        (w : ℤ) by simp, Algebra.norm_algebraMap, RingOfIntegers.rank]
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  unfold logNorm Arithmetic.intHt
  rw [hnorm]
  push_cast
  rw [abs_of_nonneg (by positivity), max_eq_right (one_le_pow₀ hw1), Real.log_pow]
  field_simp
/-- 由hx.map推出系数非零。 -/
theorem coeffNeZero_2 {p : ℕ} [Fact p.Prime] {x : WittVectorSubfieldCarrier p} (hx : IsUnit x) :
    x.coeff 0 ≠ 0 := by
  have h := hx.map WittVector.constantCoeff
  exact h.ne_zero
end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalities.NormAlgebraMapMulSuccTheory
end
noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalities.RelsMulNonnegIffOfPosRightTheory
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.submoduleMatrix.RationalPointAux modularCard
open Arithmetic.V.DegreeOneTransfer (specialize SubmodDenCond MvPolyIsHomogCond_5 finrankFinrankPos)
open Arithmetic.V.EffectiveForm (BddDegA ValH)
open Arithmetic.V.EffectiveForm.MatFld (MvPolyBddDegreeCond_2)
open Arithmetic.V.EffectiveForm.MatFld.FiniteOfDegreeEqTotalDegreeTheory (DegreeCarrier)
open Arithmetic.Variants.UniformVojtaSteps.BirationalData (monMonom mvPolyInductionOn denKey)
open Arithmetic.Variants.UniformVojtaSteps.BirationalData.DegreeApplyMonTheory (valueEqZero_122 bGtEq powLeMul evalLeDegree
  detLeCard_3)
open Fintype (card)
open Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond.IdealBirationalCond (mulEqAdd_7 finrankFinrankPosLe)
open Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalities.NormAlgebraMapMulSuccTheory (mvPolyAux_71 mvPolyEq_36 boundedDegreeDen
  mvPolyInductionOnEq logEq_28 coeffNeZero_2)
/-- 要求系数为零。 -/
def PrimeDenCond_4 (G : ℕ → ℕ) (N n k a a' κ E c₀ : ℕ) : Prop :=
  ∀ Γ : ℕ, ∀ k' ≥ G (N + n + k + a + a' + κ + E + Γ),
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (WittVectorSubfieldCarrier p)) (num : β → MvPolynomial α (WittVectorSubfieldCarrier p)) (e : σ → α) (u : α)
    (mon : μ → σ →₀ ℕ)
    (τ : ArithCarrier_2 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N →
        Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
        SubmodDenCond p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + Γ) * s ≤ γ 2 → ∀ x : ArithCarrier_2 α β μ → WittVectorSubfieldCarrier p,
      SubmodSubfieldSubfieldCond p n 3 k' x (mvPolyAux_28 den num e E mon) (inrInl_5 u) (arithmeticAllDegreesForm_11 a Γ) τ γ →
      (eval (fun l => x (.inl (.inl l))) den *
          (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0
/-- 要求所需的p存在。 -/
def NumFieldMvPolyCond_16 (G : ℕ → ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F))
      (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), logFinrank (G (card ι + card κ + n + s + k)) F ≤ ρ * J →
    (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, varLocalHeight ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (z (u j)) / J)) → M ≠ 0 →
        logNorm M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittVectorSubfieldCarrier p), IsUnit (σ M) ∧ k < p ∧
      SubmodSubfieldSubfieldCond p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ
/-- 清分母后证明乘积的上界。 -/
theorem addLeMul_8 {c a' Γ s L J r₀ ε W g ι : ℝ} (hJA : 0 < J) (hs : s = (L - r₀ * J + ε) / J)
    (hε : ε ≤ r₀ * J / 2) (hsWImpl : s ≤ W) (ha' : 0 ≤ a') (hValueNonneg_44 : 0 ≤ Γ)
    (hΓ : Γ = 2 * g * (c + a' * (W + 1) + 1))
    (hr₀ : r₀ * g = 1) (hι : ι ≤ 1) : c + (a' + Γ) * s + ι ≤ Γ * (L / J) := by
  have e1 : L / J = s + (r₀ * J - ε) / J := by rw [hs]; field_simp; ring
  have e2 : r₀ / 2 ≤ (r₀ * J - ε) / J := by rw [le_div_iff₀ hJA]; linarith
  have e3A : Γ * (r₀ / 2) = c + a' * (W + 1) + 1 := by
    rw [hΓ]; linear_combination (c + a' * (W + 1) + 1) * hr₀
  have e4 : a' * s ≤ a' * (W + 1) := mul_le_mul_of_nonneg_left (by linarith) ha'
  have e5 := mul_le_mul_of_nonneg_left e2 hValueNonneg_44
  have e6 : (a' + Γ) * s = a' * s + Γ * s := by ring
  rw [e1, mul_add]
  linarith
set_option maxHeartbeats 1600000 in
/-- 用反证法证明MvPolyIsHomogCond_5。 -/
theorem numberFieldDen (bGt : NumFieldLogFinrankCond) (cancel : NumFieldCond_5) {G : ℕ → ℕ} (hG : ValH G)
    (bound : MvPolyBddDegreeCond_2 G) (short : CardNumFieldCond_3 G)
    {γ α β σ : Type} [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E g c₀ W Γ k' B : ℕ)
    (r₀ ρ ρ' : ℝ)
    [DecidableEq (DegreeCarrier σ κ)] (hn : 0 < n) (hg : 1 ≤ g) (hden : BddDegA g den)
    (hnum : ∀ l, BddDegA g (num l)) (hE : E ≤ g) (hκ : κ ≤ g) (hc₀ : PrimeDenCond_4 G g n k a a' κ E c₀)
    (hW : W = κ * k + G (card (DegreeCarrier σ κ)) + 2)
    (hΓ : Γ = 2 * g * (c₀ * k + a' * (W + 1) + 1))
    (hk' : G (g + n + k + a + a' + κ + E + Γ) + (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W +
      G (card (DegreeCarrier σ κ)) + k + G g * (k + 1) +
      card (DegreeCarrier σ κ) * (W + G (card (DegreeCarrier σ κ))) +
          (card (DegreeCarrier σ κ)).factorial +
      (g * g + g + 4)) ≤ k')
    (hLamBd4 : NumFieldMvPolyCond_16 G (ArithCarrier_2 α β (DegreeCarrier σ κ))
        (β ⊕ Unit ⊕ DegreeCarrier σ κ × DegreeCarrier σ κ)
      n 3 k' ρ')
    (hB1 : 1 ≤ B) (containsSpecialLinearLog : G (card (ArithCarrier_2 α β (DegreeCarrier σ κ)) +
      card (β ⊕ Unit ⊕ DegreeCarrier σ κ × DegreeCarrier σ κ) + n + 3 + k') ≤ B)
    (hρ : 0 < ρ) (algMap148 : ρ ≤ 1) (cardAux_139 : ρ * (2 * g * (G (card (DegreeCarrier σ κ)) + 1)) ≤ 1)
    (relsAux : ρ * G (g * g + g + 4) ≤ ρ') (hLe_82 : ρ ≤ ρ') (hr₀ : r₀ * g = 1) :
    ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
      NumFieldDenMvPolyMonData den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * logNorm (z (.inl u)) →
      (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittVectorSubfieldCarrier p), k < p → IsUnit (s M) →
        aevalEqInl p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
        SubmodDenCond p _ n (specialize (s ∘ c) den)
            (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
      MvPolyIsHomogCond_5 κ (r₀ * J) fun i => z (.inl (e i)) := by
  intro F _ _ J γ' c z τ M hP hγ' hbig hkill
  by_contra hno
  set μ := DegreeCarrier σ κ with hμ
  set cs := G (card μ) with hcs
  set m := card μ with hm
  have hl := finrankFinrankPos F
  obtain ⟨hfE, hSLImpl⟩ := bGt F
  have hRels_3 : 1 ≤ cfAux_2 F := hfE ▸ (hSLImpl 1).1
  have hMulEqLog : cfAux_2 F ≤ ρ * J := by rw [← hfE]; exact ((hSLImpl 1).2.2 B hB1).trans hP.logA
  have hJ0Aux : 0 < J := pos_of_mul_pos_right (by linarith) hρ.le
  have hMulEqMulLeOfLeOneLeft_2 : ρ * J ≤ J := mul_le_of_le_one_left hJ0Aux.le algMap148
  have hMulEq_23 : 1 ≤ ρ * J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hRels_2 : cfAux_2 F ≤ J := by linarith
  have hEqDivIffEq : r₀ = 1 / g := (eq_div_iff (by positivity)).2 hr₀
  have hRels_6 : 0 < r₀ := by rw [hEqDivIffEq]; positivity
  have hTanhEqTanhLtOne : r₀ ≤ 1 := by rw [hEqDivIffEq, div_le_one (by positivity)]; exact_mod_cast hg
  have hUnfoldEq_3 : ∀ x : 𝓞 F, 0 ≤ varLocalHeight x := fun x => (hl.2 x 0).2.2.2.1
  have hz : ∀ l, varLocalHeight (z l) ≤ k * J := fun l =>
    (hP.size l).1.trans (mul_le_mul_of_nonneg_right (hP.size l).2 hJ0Aux.le)
  have inl57 : ∀ l, 0 ≤ τ l := fun l => (mul_nonneg_iff_of_pos_right hJ0Aux).1
      ((hUnfoldEq_3 _).trans (hP.size l).1)
  have hBaseMembership := hG.addBound_4 (g + n + k + a + a' + κ + E + Γ)
  have hkk' : k ≤ k' := by omega
  have hRels : a ≤ k' := by omega
  have hRels_5 : Γ ≤ k' := by omega
  have hAddEq_57 : g * g + g + 4 ≤ k' := by omega
  have hK1 : ((c₀ * k + 4 + E * (G g * (k + 1)) : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast (show _ ≤ k' by omega)
  have hK2 : ((2 * W + cs : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show _ ≤ k' by omega)
  have extAux_14 : ((k + G g * (k + 1) + m * (W + cs) + m.factorial : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast (show _ ≤ k' by omega)
  push_cast at hK1 hK2 extAux_14
  have hPowBound_102 : (1 : ℝ) ≤ k' := by exact_mod_cast (show 1 ≤ k' by omega)
  have hinv : 1 / (k' : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hPowBound_102
  have extAux_6 : (W : ℝ) = κ * k + cs + 2 := by rw [hW]; push_cast; ring
  have hAddEq_29 : (Γ : ℝ) = 2 * g * (c₀ * k + a' * (W + 1) + 1) := by rw [hΓ]; push_cast; ring
  set y : μ → 𝓞 F := fun i => (i.1).prod fun j m => z (.inl (e j)) ^ m with hydef
  have hy : ∀ i, varLocalHeight (y i) ≤ κ * k * J := fun i => by
    have h := evalLeDegree finrankFinrankPos i.1 (fun j => z (.inl (e j))) (B := k * J) fun j => hz _
    rw [i.2, ← mul_assoc] at h
    exact h
  have hrel : ∀ cc : μ → 𝓞 F, (∀ i, varLocalHeight (cc i) ≤ r₀ * J) → ∑ i, cc i * y i = 0 → cc = 0 := by
    intro cc hcc hsum
    by_contra hNeA
    exact hno (monMonom σ μ κ Subtype.val Subtype.val_injective (fun b => b.2) F
        (fun j => z (.inl (e j)))
      (r₀ * J) cc (by positivity) hcc hNeA hsum)
  obtain ⟨C, hCLeSetoidSmul, hC⟩ := short μ
  have hcs0 : (0 : ℝ) ≤ cs := Nat.cast_nonneg _
  have hAevalEqScaleRootsAevalEqZero : 0 ≤ cfAux_2 F := by linarith
  have hMulEqMulLeMulOfNonnegRight_7 : C * cfAux_2 F ≤ cs * cfAux_2 F := mul_le_mul_of_nonneg_right hCLeSetoidSmul hAevalEqScaleRootsAevalEqZero
  have hMulEqBy_26 : (cs : ℝ) * ρ ≤ r₀ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left cardAux_139 hRels_6.le
    have h2 : r₀ * (ρ * (2 * g * ((cs : ℝ) + 1))) = 2 * ((cs : ℝ) * ρ) + 2 * ρ := by
      linear_combination (2 * ρ * (cs + 1)) * hr₀
    linarith only [h1, h2, hρ]
  have hMulEqBy_29 : (cs : ℝ) * cfAux_2 F ≤ r₀ * J / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hMulEqLog hcs0
    have h2 := mul_le_mul_of_nonneg_right hMulEqBy_26 hJ0Aux.le
    have h3 : (cs : ℝ) * (ρ * J) = cs * ρ * J := by ring
    have h4 : r₀ / 2 * J = r₀ * J / 2 := by ring
    linarith only [h1, h2, h3, h4]
  have hMulEq_54 : 0 ≤ r₀ * J := by positivity
  set hBoxGtQ : ℝ := r₀ * J + κ * k * J + cs * cfAux_2 F with hInrMvPoly
  have hByEq_44 : 0 ≤ hBoxGtQ := by
    have : (0 : ℝ) ≤ κ * k * J := by positivity
    have : 0 ≤ (cs : ℝ) * cfAux_2 F := mul_nonneg hcs0 hAevalEqScaleRootsAevalEqZero
    linarith
  set w : ℕ := ⌈Real.exp hBoxGtQ⌉₊ with starAux_8
  have hWithZeroEq : 1 ≤ Real.exp hBoxGtQ := Real.one_le_exp hByEq_44
  have hExpEqLeCeil_2 : Real.exp hBoxGtQ ≤ w := Nat.le_ceil _
  have hw1 : 1 ≤ w := by exact_mod_cast hWithZeroEq.trans hExpEqLeCeil_2
  have hPosIffNeZero : (0 : ℝ) < w := by exact_mod_cast hw1
  have hLogEqLogExp_2 : hBoxGtQ ≤ Real.log w := (Real.log_exp hBoxGtQ).symm.le.trans
      (Real.log_le_log (Real.exp_pos _) hExpEqLeCeil_2)
  have hLogEqBy_45 : Real.log w ≤ hBoxGtQ + 1 := by
    have hExpEqCeilLtAddOne : (w : ℝ) < Real.exp hBoxGtQ + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h2 : (w : ℝ) ≤ Real.exp (hBoxGtQ + 1) := by
      rw [Real.exp_add]
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos hBoxGtQ).le
      linarith
    exact (Real.log_le_log hPosIffNeZero h2).trans (Real.log_exp _).le
  have hcsJ : (cs : ℝ) * cfAux_2 F ≤ cs * J := mul_le_mul_of_nonneg_left hRels_2 hcs0
  have hMulEqMulLeOfLeOneLeft_3 : r₀ * J ≤ J := mul_le_of_le_one_left hJ0Aux.le hTanhEqTanhLtOne
  have hLogEqLeTrans_2 : Real.log w ≤ W * J := by
    have h : (W : ℝ) * J = κ * k * J + cs * J + 2 * J := by rw [extAux_6]; ring
    linarith only [hLogEqBy_45, hInrMvPoly, hMulEqMulLeOfLeOneLeft_3, hcsJ, hJ1, h]
  have hInrEqLog_3 : varLocalHeight (w : 𝓞 F) = Real.log w := by
    have h := bGtEq (F := F) finrankFinrankPos w
    rw [h]
    unfold Arithmetic.intHt
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hw1)]
  obtain ⟨t, v, hdetAux, hb⟩ := hC F y w (r₀ * J) (κ * k * J) hMulEq_54 hy (by linarith) hrel
  set mm : μ → μ → 𝓞 F := fun b i => t b * y i + (w : 𝓞 F) * v b i with relsAux_2
  have hmm : ∀ b i, varLocalHeight (mm b i) ≤ Real.log w - r₀ * J + cs * cfAux_2 F := fun b i => by
    linarith [(hb b i).1]
  have hAddEq_22 : ∀ b i, varLocalHeight (mm b i) ≤ (W + cs) * J := fun b i => by
    have h : ((W : ℝ) + cs) * J = W * J + cs * J := by ring
    linarith only [hmm b i, hLogEqLeTrans_2, hcsJ, hMulEq_54, h]
  have htWImpl : ∀ b, varLocalHeight (t b) ≤ 2 * W * J := fun b => by linarith [(hb b b).2.1]
  have hvW : ∀ b i, varLocalHeight (v b i) ≤ 2 * W * J := fun b i => by linarith [(hb b i).2.2]
  set D := derivationAux_2 c (z ∘ Sum.inl) den with den12
  have hMulEq_62 : (0 : ℝ) ≤ k * J := by positivity
  have hJLeLog : J ≤ (k + 1) * J := by linarith only [hMulEq_62, show ((k : ℝ) + 1) * J = k * J + J by ring]
  have hKLeJ : (1 : ℝ) ≤ (k + 1) * J := hJ1.trans hJLeLog
  have hDle : varLocalHeight D ≤ G g * ((k + 1) * J) :=
    ((bound γ α den g hden).2 F c ((k + 1) * J) hKLeJ
        (fun j => (hP.small j).trans (hMulEqMulLeOfLeOneLeft_2.trans hJLeLog))).2
      (z ∘ Sum.inl) fun l => (hz (.inl l)).trans
          (by linarith only [hJ0Aux, show ((k : ℝ) + 1) * J = k * J + J by ring])
  have hMulEq_58 : (0 : ℝ) ≤ c₀ * k * J := by positivity
  have hXe : ((c₀ : ℝ) * k + 2) * J = c₀ * k * J + 2 * J := by ring
  have hE0 : 2 * cfAux_2 F ≤ (c₀ * k + 2) * J := by linarith only [hRels_2, hMulEq_58, hXe]
  obtain ⟨a0, ha0, hU⟩ := cancel F (D ^ E) ((c₀ * k + 2) * J) (pow_ne_zero E hP.denNeZero) hE0
  set U := 1 + a0 * D ^ E with hUdef
  have hUle : varLocalHeight U ≤ (c₀ * k + 4 + E * (G g * (k + 1))) * J := by
    have h1 := (hl.2 1 (a0 * D ^ E)).2.1
    rw [valueEqZero_122 finrankFinrankPos, max_eq_right (hUnfoldEq_3 _)] at h1
    have h2 := (hl.2 a0 (D ^ E)).1
    have h3 := (powLeMul finrankFinrankPos D E).trans (mul_le_mul_of_nonneg_left hDle (Nat.cast_nonneg E))
    have h4 : ((c₀ : ℝ) * k + 4 + E * (G g * (k + 1))) * J =
        c₀ * k * J + 2 * J + E * (G g * ((k + 1) * J)) + 2 * J := by ring
    linarith only [h1, h2, h3, h4, ha0, hJ1, hXe]
  have hNormFinrankEqBy : (c₀ * k + 1) * J ≤ logNorm U := by
    have h : ((c₀ : ℝ) * k + 1) * J = c₀ * k * J + J := by ring
    linarith only [hU, hXe, h, hJ1]
  set x : ArithCarrier_2 α β μ → 𝓞 F := Sum.elim z (Sum.elim ![a0, U, (w : 𝓞 F)]
    (Sum.elim t fun q => if q.2.2 then mm q.1 q.2.1 else v q.1 q.2.1)) with hxdef
  have realAux_94 : (W : ℝ) * J ≤ 2 * W * J := by
    have : (0 : ℝ) ≤ W * J := by positivity
    linarith
  have hMulLeMulOfNonnegRightEq_11 := mul_le_mul_of_nonneg_right hK2 hJ0Aux.le
  have hLamEq_2 : ∀ l, varLocalHeight (x (.inr l)) ≤ k' * J := by
    have hMulLeMulOfNonnegRightEq_14 := mul_le_mul_of_nonneg_right hK1 hJ0Aux.le
    have hAddEq_15 : (2 * (W : ℝ) + cs) * J = 2 * W * J + cs * J := by ring
    have hMulEq_47 : (0 : ℝ) ≤ cs * J := by positivity
    rintro (i | b | ⟨b, i, _ | _⟩)
    · fin_cases i
      · show varLocalHeight a0 ≤ k' * J
        have h : ((c₀ : ℝ) * k + 4 + E * (G g * (k + 1))) * J =
            c₀ * k * J + 2 * J + (2 * J + E * (G g * (k + 1)) * J) := by ring
        have : (0 : ℝ) ≤ E * (G g * (k + 1)) * J := by positivity
        linarith only [ha0, hXe, h, hMulLeMulOfNonnegRightEq_14, hJ1, this]
      · exact hUle.trans hMulLeMulOfNonnegRightEq_14
      · show varLocalHeight (w : 𝓞 F) ≤ k' * J
        rw [hInrEqLog_3]
        linarith only [hLogEqLeTrans_2, realAux_94, hMulLeMulOfNonnegRightEq_11, hAddEq_15, hMulEq_47]
    · show varLocalHeight (t b) ≤ k' * J
      linarith only [htWImpl b, hMulLeMulOfNonnegRightEq_11, hAddEq_15, hMulEq_47]
    · show varLocalHeight (v b i) ≤ k' * J
      linarith only [hvW b i, hMulLeMulOfNonnegRightEq_11, hAddEq_15, hMulEq_47]
    · show varLocalHeight (mm b i) ≤ k' * J
      have h : ((W : ℝ) + cs) * J = W * J + cs * J := by ring
      linarith only [hAddEq_22 b i, hMulLeMulOfNonnegRightEq_11, hAddEq_15, h, realAux_94]
  set realAux_74 : ArithCarrier_2 α β μ → ℝ := Sum.elim τ fun l => varLocalHeight (x (.inr l)) / J with arithmeticCarrierElim
  have hHsizeEq : ∀ l, varLocalHeight (x l) ≤ realAux_74 l * J ∧ realAux_74 l ≤ k' := by
    rintro (l | l)
    · exact ⟨(hP.size l).1, (hP.size l).2.trans (by exact_mod_cast hkk')⟩
    · exact ⟨(div_mul_cancel₀ _ hJ0Aux.ne').symm.le, (div_le_iff₀ hJ0Aux).2 (hLamEq_2 l)⟩
  set rels : β ⊕ Unit ⊕ μ × μ → MvPolynomial (ArithCarrier_2 α β μ) (𝓞 F) :=
    fun q => specialize c (mvPolyAux_71 den num e E (Subtype.val : μ → σ →₀ ℕ) q) with mvPolyDen_2
  have htRank : ∀ f, eval (z ∘ Sum.inl) (specialize c f) = derivationAux_2 c (z ∘ Sum.inl) f := fun f =>
    mvPolyInductionOn γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) f
  have hRelsEq : ∀ q, (rels q).totalDegree ≤ k' ∧ (∀ a, varLocalHeight ((rels q).coeff a) ≤ ρ' * J) ∧
      eval x (rels q) = 0 := by
    intro q
    have hbq := bound γ (ArithCarrier_2 α β μ) (mvPolyAux_71 den num e E Subtype.val q) (g * g + g + 4)
      (boundedDegreeDen den num e E Subtype.val hg hden hnum hE (fun i => i.2.trans_le hκ) q)
    refine ⟨(hbq.1 _ c).trans hAddEq_57, fun a => ((hbq.2 F c (ρ * J) hMulEq_23 hP.small).1 a).trans ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right relsAux hJ0Aux.le
      have h2 : ((G (g * g + g + 4) : ℕ) : ℝ) * (ρ * J) = ρ * G (g * g + g + 4) * J := by ring
      linarith only [h1, h2]
    · show eval x (specialize c (mvPolyAux_71 den num e E Subtype.val q)) = 0
      rw [mvPolyEq_36]
      rcases q with l | _ | ⟨b, i⟩
      · show eval x (rename (Sum.inl ∘ Sum.inl) (specialize c den) * X (Sum.inl (Sum.inr l)) -
          rename (Sum.inl ∘ Sum.inl) (specialize c (num l))) = 0
        rw [map_sub, map_mul, eval_rename, eval_rename, eval_X]
        show eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) - eval (z ∘ Sum.inl)
            (specialize c (num l)) = 0
        rw [htRank, htRank, hP.rel l, sub_self]
      · show eval x (X (Sum.inr (Sum.inl 1)) - (1 + X (Sum.inr (Sum.inl 0)) *
          rename (Sum.inl ∘ Sum.inl) (specialize c den) ^ E)) = 0
        rw [map_sub, map_add, map_one, map_mul, map_pow, eval_X, eval_X, eval_rename]
        show U - (1 + a0 * eval (z ∘ Sum.inl) (specialize c den) ^ E) = 0
        rw [htRank]
        exact sub_self _
      · show eval x (X (Sum.inr (Sum.inr (Sum.inr (b, i, true)))) - (X
            (Sum.inr (Sum.inr (Sum.inl b))) *
          rename (Sum.inl ∘ Sum.inl ∘ e) (monomial (Subtype.val i) 1) + X (Sum.inr (Sum.inl 2)) *
            X (Sum.inr (Sum.inr (Sum.inr (b, i, false)))))) = 0
        rw [map_sub, map_add, map_mul, map_mul, eval_X, eval_X, eval_X, eval_X, eval_rename,
            eval_monomial, one_mul]
        exact sub_self (mm b i)
  set smA : ℝ := (Real.log w - r₀ * J + cs * cfAux_2 F) / J with logAux_183
  have hsm0 : 0 ≤ smA := by
    have h1 : (0 : ℝ) ≤ κ * k * J := by positivity
    have h2 : 0 ≤ (cs : ℝ) * cfAux_2 F := mul_nonneg hcs0 hAevalEqScaleRootsAevalEqZero
    exact div_nonneg (by linarith only [hLogEqLogExp_2, hInrMvPoly, h1, h2]) hJ0Aux.le
  have hsmW : smA ≤ W := by
    rw [logAux_183, div_le_iff₀ hJ0Aux]
    linarith only [hLogEqLeTrans_2, hMulEqBy_29, hMulEq_54]
  set hZeroGe_2 : ℕ → ℝ := fun j => match j with
    | 0 => c₀ * k
    | 1 => γ'
    | _ => c₀ * k + (a' + Γ) * smA with relsAux_3
  have hRels_4 : ∀ j < 3, arithmeticAllDegreesForm_11 a Γ j ≤ k' ∧ 0 ≤ hZeroGe_2 j ∧
      hZeroGe_2 j + 1 / k' ≤ arithmeticAllDegreesForm_11 a Γ j * (logNorm (x (inrInl_5 u j)) / J) := by
    intro j hj
    interval_cases j
    · refine ⟨show 1 ≤ k' by omega, show (0 : ℝ) ≤ c₀ * k by positivity, ?_⟩
      show (c₀ * k : ℝ) + 1 / k' ≤ ((1 : ℕ) : ℝ) * (logNorm U / J)
      rw [Nat.cast_one, one_mul, le_div_iff₀ hJ0Aux]
      have := mul_le_mul_of_nonneg_right (add_le_add_left hinv ((c₀ : ℝ) * k)) hJ0Aux.le
      linarith only [this, hNormFinrankEqBy]
    · refine ⟨hRels, hγ', ?_⟩
      show γ' + 1 / k' ≤ (a : ℝ) * (logNorm (z (.inl u)) / J)
      rw [← mul_div_assoc, le_div_iff₀ hJ0Aux]
      have := mul_le_mul_of_nonneg_right (add_le_add_left hinv γ') hJ0Aux.le
      linarith only [this, hbig]
    · refine ⟨hRels_5, show (0 : ℝ) ≤ c₀ * k + (a' + Γ) * smA by positivity, ?_⟩
      show (c₀ * k : ℝ) + (a' + Γ) * smA + 1 / k' ≤ (Γ : ℝ) * (logNorm (w : 𝓞 F) / J)
      rw [logEq_28 w hw1]
      exact addLeMul_8 hJ0Aux logAux_183 hMulEqBy_29 hsmW (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAddEq_29 hr₀ hinv
  have hM0Aux : M * D * (Matrix.of mm).det ≠ 0 := mul_ne_zero (mul_ne_zero hP.modulus.1 hP.denNeZero) hdetAux
  have hMle : logNorm (M * D * (Matrix.of mm).det) ≤ k' * J := by
    rw [mulEqAdd_7 (mul_ne_zero hP.modulus.1 hP.denNeZero) hdetAux, mulEqAdd_7 hP.modulus.1 hP.denNeZero]
    have h1 := hP.modulus.2
    have h2 := (finrankFinrankPosLe D).trans hDle
    have h3 := (finrankFinrankPosLe _).trans (detLeCard_3 finrankFinrankPos (Matrix.of mm) (B := (W + cs) * J)
        (by positivity)
      fun b j => hAddEq_22 b j)
    have h4 : (m.factorial : ℝ) ≤ m.factorial * J := le_mul_of_one_le_right (by positivity) hJ1
    have h5 := mul_le_mul_of_nonneg_right extAux_14 hJ0Aux.le
    have h6Aux : ((k : ℝ) + G g * (k + 1) + m * (W + cs) + m.factorial) * J =
        k * J + G g * ((k + 1) * J) + m * ((W + cs) * J) + m.factorial * J := by ring
    linarith only [h1, h2, h3, h4, h5, h6Aux]
  have hPowLeJ_5 : logFinrank (G (card (ArithCarrier_2 α β μ) + card (β ⊕ Unit ⊕ μ × μ) + n + 3 + k')) F ≤
      ρ' * J :=
    ((hSLImpl _).2.2 B containsSpecialLinearLog).trans (hP.logA.trans (mul_le_mul_of_nonneg_right hLe_82 hJ0Aux.le))
  obtain ⟨p, hp, σ', hunit, hkp, hDerivationLam⟩ := hLamBd4 F J x rels (inrInl_5 u) (arithmeticAllDegreesForm_11 a Γ) realAux_74 hZeroGe_2
    (M * D * (Matrix.of mm).det) hPowLeJ_5 hHsizeEq hRelsEq hRels_4 hM0Aux hMle
  have hDd : IsUnit (σ' (D * (Matrix.of mm).det)) :=
      isUnit_of_dvd_unit (map_dvd σ' ⟨M, by ring⟩) hunit
  have hValEqOne : IsUnit (σ' D) := isUnit_of_dvd_unit (map_dvd σ' (dvd_mul_right D _)) hDd
  have boundedDegree_139 : IsUnit (σ' M) := isUnit_of_dvd_unit
      (map_dvd σ' ⟨D * (Matrix.of mm).det, by ring⟩) hunit
  have hEvalEq_6 : eval (σ' ∘ (z ∘ Sum.inl)) (specialize (σ' ∘ c) den) = σ' D :=
    mvPolyInductionOn γ α _ _ σ' c (z ∘ Sum.inl) den
  have hDenEq_7 := denKey p _ n α β (specialize (σ' ∘ c) den) (σ' ∘ (z ∘ Sum.inl)) hn
    (by rw [hEvalEq_6]; exact coeffNeZero_2 hValEqOne)
  have hK := hkill p σ' (lt_of_le_of_lt hkk' hkp) boundedDegree_139 hDenEq_7
  have hMvPolyEq_34 : (fun q => MvPolynomial.map σ' (rels q)) =
      mvPolyAux_28 (specialize (σ' ∘ c) den)
          (fun l => specialize (σ' ∘ c) (num l)) e E Subtype.val :=
    funext fun q => by
      show MvPolynomial.map σ' (specialize c (mvPolyAux_71 den num e E Subtype.val q)) = _
      rw [mvPolyInductionOnEq, mvPolyEq_36]
  rw [hMvPolyEq_34] at hDerivationLam
  have hByEq_57 : ∀ l, 0 ≤ realAux_74 l := by
    rintro (l | l)
    · exact inl57 l
    · exact div_nonneg (hUnfoldEq_3 _) hJ0Aux.le
  have hInrEq_2 : ∀ b i, realAux_74 (.inr (.inr (.inr (b, i, true)))) ≤ smA := fun b i =>
    div_le_div_of_nonneg_right (hmm b i) hJ0Aux.le
  have hzeroA := hc₀ Γ k' (by omega) p α β σ μ (specialize (σ' ∘ c) den)
      (fun l => specialize (σ' ∘ c) (num l))
    e u Subtype.val realAux_74 γ' k smA hZeroGe_2 ((bound γ α den g hden).1 _ _) Subtype.val_injective
    (fun b hb => ⟨⟨b, hb⟩, rfl⟩) hByEq_57 (fun l => (hP.size l).2) hInrEq_2 hK le_rfl le_rfl le_rfl
        (fun l => σ' (x l)) hDerivationLam
  have hMatrixEq_31 : (Matrix.of fun b j => σ' (x (.inr (.inr (.inr (b, j, true)))))).det =
      σ' (Matrix.of mm).det := by
    rw [RingHom.map_det]
    rfl
  have hAevalEq_41 : eval (fun l => σ' (x (.inl (.inl l)))) (specialize (σ' ∘ c) den) = σ' D := hEvalEq_6
  rw [hAevalEq_41, hMatrixEq_31, ← map_mul] at hzeroA
  exact coeffNeZero_2 hDd hzeroA
end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalities.RelsMulNonnegIffOfPosRightTheory
end
end

/- P.M56355 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm.BirationalData
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.submoduleMatrix.RationalPointAux modularCard
open Arithmetic.V.DegreeOneTransfer (specialize SubmodDenCond MvPolyIsHomogCond_5 finrankFinrankPos)
open Arithmetic.V.EffectiveForm (BddDegA ValH)
open Arithmetic.V.EffectiveForm.MatFld (MvPolyBddDegreeCond_2)
open Arithmetic.V.EffectiveForm.MatFld.FiniteOfDegreeEqTotalDegreeTheory (DegreeCarrier)
open Arithmetic.Variants.UniformVojtaSteps.BirationalData (monMonom mvPolyInductionOn denKey)
open Arithmetic.Variants.UniformVojtaSteps.BirationalData.DegreeApplyMonTheory (valueEqZero_122 bGtEq powLeMul evalLeDegree
  detLeCard_3)
open Fintype (card)
open Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond.IdealBirationalCond (mulEqAdd_7 finrankFinrankPosLe)
open Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalities.NormAlgebraMapMulSuccTheory (mvPolyAux_71 mvPolyEq_36 boundedDegreeDen
  mvPolyInductionOnEq logEq_28 coeffNeZero_2)
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalities
  Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalities.RelsMulNonnegIffOfPosRightTheory
set_option maxHeartbeats 1600000 in
/-- 用反证法证明MvPolyIsHomogCond_5。 -/
theorem numberFieldDen (bGt : NumFieldLogFinrankCond) (cancel : NumFieldCond_5) {G : ℕ → ℕ}
    (hG : ∀ b, b ≤ G b) {B₀ : ℕ}
    (bound : MvPolyBddDegreeCond_2 G) (short : CardNumFieldCond_3 G)
    {γ α β σ : Type} [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E g c₀ W Γ k' B : ℕ)
    (r₀ ρ ρ' : ℝ)
    [DecidableEq (DegreeCarrier σ κ)] (hn : 0 < n) (hg : 1 ≤ g) (hden : BddDegA g den)
    (hnum : ∀ l, BddDegA g (num l)) (hE : E ≤ g) (hκ : κ ≤ g) (hc₀ : PrimeDenCond_4 G g n k a a' κ E c₀)
    (hW : W = κ * k + G (card (DegreeCarrier σ κ)) + 2)
    (hΓ : Γ = 2 * g * (c₀ * k + a' * (W + 1) + 1))
    (hk' : G (g + n + k + a + a' + κ + E + Γ) + (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W +
      G (card (DegreeCarrier σ κ)) + k + G g * (k + 1) +
      card (DegreeCarrier σ κ) * (W + G (card (DegreeCarrier σ κ))) +
          (card (DegreeCarrier σ κ)).factorial +
      (g * g + g + 4)) ≤ k')
    (hLamBd4 : NumFieldMvPolyCond_16 (fun _ => B₀) (ArithCarrier_2 α β (DegreeCarrier σ κ))
        (β ⊕ Unit ⊕ DegreeCarrier σ κ × DegreeCarrier σ κ)
      n 3 k' ρ')
    (hB1 : 1 ≤ B) (containsSpecialLinearLog : B₀ ≤ B)
    (hρ : 0 < ρ) (algMap148 : ρ ≤ 1) (cardAux_139 : ρ * (2 * g * (G (card (DegreeCarrier σ κ)) + 1)) ≤ 1)
    (relsAux : ρ * G (g * g + g + 4) ≤ ρ') (hLe_82 : ρ ≤ ρ') (hr₀ : r₀ * g = 1) :
    ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
      NumFieldDenMvPolyMonData den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * logNorm (z (.inl u)) →
      (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittVectorSubfieldCarrier p), k < p → IsUnit (s M) →
        aevalEqInl p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
        SubmodDenCond p _ n (specialize (s ∘ c) den)
            (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
      MvPolyIsHomogCond_5 κ (r₀ * J) fun i => z (.inl (e i)) := by
  intro F _ _ J γ' c z τ M hP hγ' hbig hkill
  by_contra hno
  set μ := DegreeCarrier σ κ with hμ
  set cs := G (card μ) with hcs
  set m := card μ with hm
  have hl := finrankFinrankPos F
  obtain ⟨hfE, hSLImpl⟩ := bGt F
  have hRels_3 : 1 ≤ cfAux_2 F := hfE ▸ (hSLImpl 1).1
  have hMulEqLog : cfAux_2 F ≤ ρ * J := by rw [← hfE]; exact ((hSLImpl 1).2.2 B hB1).trans hP.logA
  have hJ0Aux : 0 < J := pos_of_mul_pos_right (by linarith) hρ.le
  have hMulEqMulLeOfLeOneLeft_2 : ρ * J ≤ J := mul_le_of_le_one_left hJ0Aux.le algMap148
  have hMulEq_23 : 1 ≤ ρ * J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hRels_2 : cfAux_2 F ≤ J := by linarith
  have hEqDivIffEq : r₀ = 1 / g := (eq_div_iff (by positivity)).2 hr₀
  have hRels_6 : 0 < r₀ := by rw [hEqDivIffEq]; positivity
  have hTanhEqTanhLtOne : r₀ ≤ 1 := by rw [hEqDivIffEq, div_le_one (by positivity)]; exact_mod_cast hg
  have hUnfoldEq_3 : ∀ x : 𝓞 F, 0 ≤ varLocalHeight x := fun x => (hl.2 x 0).2.2.2.1
  have hz : ∀ l, varLocalHeight (z l) ≤ k * J := fun l =>
    (hP.size l).1.trans (mul_le_mul_of_nonneg_right (hP.size l).2 hJ0Aux.le)
  have inl57 : ∀ l, 0 ≤ τ l := fun l => (mul_nonneg_iff_of_pos_right hJ0Aux).1
      ((hUnfoldEq_3 _).trans (hP.size l).1)
  have hBaseMembership := hG (g + n + k + a + a' + κ + E + Γ)
  have hkk' : k ≤ k' := by omega
  have hRels : a ≤ k' := by omega
  have hRels_5 : Γ ≤ k' := by omega
  have hAddEq_57 : g * g + g + 4 ≤ k' := by omega
  have hK1 : ((c₀ * k + 4 + E * (G g * (k + 1)) : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast (show _ ≤ k' by omega)
  have hK2 : ((2 * W + cs : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show _ ≤ k' by omega)
  have extAux_14 : ((k + G g * (k + 1) + m * (W + cs) + m.factorial : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast (show _ ≤ k' by omega)
  push_cast at hK1 hK2 extAux_14
  have hPowBound_102 : (1 : ℝ) ≤ k' := by exact_mod_cast (show 1 ≤ k' by omega)
  have hinv : 1 / (k' : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hPowBound_102
  have extAux_6 : (W : ℝ) = κ * k + cs + 2 := by rw [hW]; push_cast; ring
  have hAddEq_29 : (Γ : ℝ) = 2 * g * (c₀ * k + a' * (W + 1) + 1) := by rw [hΓ]; push_cast; ring
  set y : μ → 𝓞 F := fun i => (i.1).prod fun j m => z (.inl (e j)) ^ m with hydef
  have hy : ∀ i, varLocalHeight (y i) ≤ κ * k * J := fun i => by
    have h := evalLeDegree finrankFinrankPos i.1 (fun j => z (.inl (e j))) (B := k * J) fun j => hz _
    rw [i.2, ← mul_assoc] at h
    exact h
  have hrel : ∀ cc : μ → 𝓞 F, (∀ i, varLocalHeight (cc i) ≤ r₀ * J) → ∑ i, cc i * y i = 0 → cc = 0 := by
    intro cc hcc hsum
    by_contra hNeA
    exact hno (monMonom σ μ κ Subtype.val Subtype.val_injective (fun b => b.2) F
        (fun j => z (.inl (e j)))
      (r₀ * J) cc (by positivity) hcc hNeA hsum)
  obtain ⟨C, hCLeSetoidSmul, hC⟩ := short μ
  have hcs0 : (0 : ℝ) ≤ cs := Nat.cast_nonneg _
  have hAevalEqScaleRootsAevalEqZero : 0 ≤ cfAux_2 F := by linarith
  have hMulEqMulLeMulOfNonnegRight_7 : C * cfAux_2 F ≤ cs * cfAux_2 F := mul_le_mul_of_nonneg_right hCLeSetoidSmul hAevalEqScaleRootsAevalEqZero
  have hMulEqBy_26 : (cs : ℝ) * ρ ≤ r₀ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left cardAux_139 hRels_6.le
    have h2 : r₀ * (ρ * (2 * g * ((cs : ℝ) + 1))) = 2 * ((cs : ℝ) * ρ) + 2 * ρ := by
      linear_combination (2 * ρ * (cs + 1)) * hr₀
    linarith only [h1, h2, hρ]
  have hMulEqBy_29 : (cs : ℝ) * cfAux_2 F ≤ r₀ * J / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hMulEqLog hcs0
    have h2 := mul_le_mul_of_nonneg_right hMulEqBy_26 hJ0Aux.le
    have h3 : (cs : ℝ) * (ρ * J) = cs * ρ * J := by ring
    have h4 : r₀ / 2 * J = r₀ * J / 2 := by ring
    linarith only [h1, h2, h3, h4]
  have hMulEq_54 : 0 ≤ r₀ * J := by positivity
  set hBoxGtQ : ℝ := r₀ * J + κ * k * J + cs * cfAux_2 F with hInrMvPoly
  have hByEq_44 : 0 ≤ hBoxGtQ := by
    have : (0 : ℝ) ≤ κ * k * J := by positivity
    have : 0 ≤ (cs : ℝ) * cfAux_2 F := mul_nonneg hcs0 hAevalEqScaleRootsAevalEqZero
    linarith
  set w : ℕ := ⌈Real.exp hBoxGtQ⌉₊ with starAux_8
  have hWithZeroEq : 1 ≤ Real.exp hBoxGtQ := Real.one_le_exp hByEq_44
  have hExpEqLeCeil_2 : Real.exp hBoxGtQ ≤ w := Nat.le_ceil _
  have hw1 : 1 ≤ w := by exact_mod_cast hWithZeroEq.trans hExpEqLeCeil_2
  have hPosIffNeZero : (0 : ℝ) < w := by exact_mod_cast hw1
  have hLogEqLogExp_2 : hBoxGtQ ≤ Real.log w := (Real.log_exp hBoxGtQ).symm.le.trans
      (Real.log_le_log (Real.exp_pos _) hExpEqLeCeil_2)
  have hLogEqBy_45 : Real.log w ≤ hBoxGtQ + 1 := by
    have hExpEqCeilLtAddOne : (w : ℝ) < Real.exp hBoxGtQ + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h2 : (w : ℝ) ≤ Real.exp (hBoxGtQ + 1) := by
      rw [Real.exp_add]
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos hBoxGtQ).le
      linarith
    exact (Real.log_le_log hPosIffNeZero h2).trans (Real.log_exp _).le
  have hcsJ : (cs : ℝ) * cfAux_2 F ≤ cs * J := mul_le_mul_of_nonneg_left hRels_2 hcs0
  have hMulEqMulLeOfLeOneLeft_3 : r₀ * J ≤ J := mul_le_of_le_one_left hJ0Aux.le hTanhEqTanhLtOne
  have hLogEqLeTrans_2 : Real.log w ≤ W * J := by
    have h : (W : ℝ) * J = κ * k * J + cs * J + 2 * J := by rw [extAux_6]; ring
    linarith only [hLogEqBy_45, hInrMvPoly, hMulEqMulLeOfLeOneLeft_3, hcsJ, hJ1, h]
  have hInrEqLog_3 : varLocalHeight (w : 𝓞 F) = Real.log w := by
    have h := bGtEq (F := F) finrankFinrankPos w
    rw [h]
    unfold Arithmetic.intHt
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hw1)]
  obtain ⟨t, v, hdetAux, hb⟩ := hC F y w (r₀ * J) (κ * k * J) hMulEq_54 hy (by linarith) hrel
  set mm : μ → μ → 𝓞 F := fun b i => t b * y i + (w : 𝓞 F) * v b i with relsAux_2
  have hmm : ∀ b i, varLocalHeight (mm b i) ≤ Real.log w - r₀ * J + cs * cfAux_2 F := fun b i => by
    linarith [(hb b i).1]
  have hAddEq_22 : ∀ b i, varLocalHeight (mm b i) ≤ (W + cs) * J := fun b i => by
    have h : ((W : ℝ) + cs) * J = W * J + cs * J := by ring
    linarith only [hmm b i, hLogEqLeTrans_2, hcsJ, hMulEq_54, h]
  have htWImpl : ∀ b, varLocalHeight (t b) ≤ 2 * W * J := fun b => by linarith [(hb b b).2.1]
  have hvW : ∀ b i, varLocalHeight (v b i) ≤ 2 * W * J := fun b i => by linarith [(hb b i).2.2]
  set D := derivationAux_2 c (z ∘ Sum.inl) den with den12
  have hMulEq_62 : (0 : ℝ) ≤ k * J := by positivity
  have hJLeLog : J ≤ (k + 1) * J := by linarith only [hMulEq_62, show ((k : ℝ) + 1) * J = k * J + J by ring]
  have hKLeJ : (1 : ℝ) ≤ (k + 1) * J := hJ1.trans hJLeLog
  have hDle : varLocalHeight D ≤ G g * ((k + 1) * J) :=
    ((bound γ α den g hden).2 F c ((k + 1) * J) hKLeJ
        (fun j => (hP.small j).trans (hMulEqMulLeOfLeOneLeft_2.trans hJLeLog))).2
      (z ∘ Sum.inl) fun l => (hz (.inl l)).trans
          (by linarith only [hJ0Aux, show ((k : ℝ) + 1) * J = k * J + J by ring])
  have hMulEq_58 : (0 : ℝ) ≤ c₀ * k * J := by positivity
  have hXe : ((c₀ : ℝ) * k + 2) * J = c₀ * k * J + 2 * J := by ring
  have hE0 : 2 * cfAux_2 F ≤ (c₀ * k + 2) * J := by linarith only [hRels_2, hMulEq_58, hXe]
  obtain ⟨a0, ha0, hU⟩ := cancel F (D ^ E) ((c₀ * k + 2) * J) (pow_ne_zero E hP.denNeZero) hE0
  set U := 1 + a0 * D ^ E with hUdef
  have hUle : varLocalHeight U ≤ (c₀ * k + 4 + E * (G g * (k + 1))) * J := by
    have h1 := (hl.2 1 (a0 * D ^ E)).2.1
    rw [valueEqZero_122 finrankFinrankPos, max_eq_right (hUnfoldEq_3 _)] at h1
    have h2 := (hl.2 a0 (D ^ E)).1
    have h3 := (powLeMul finrankFinrankPos D E).trans (mul_le_mul_of_nonneg_left hDle (Nat.cast_nonneg E))
    have h4 : ((c₀ : ℝ) * k + 4 + E * (G g * (k + 1))) * J =
        c₀ * k * J + 2 * J + E * (G g * ((k + 1) * J)) + 2 * J := by ring
    linarith only [h1, h2, h3, h4, ha0, hJ1, hXe]
  have hNormFinrankEqBy : (c₀ * k + 1) * J ≤ logNorm U := by
    have h : ((c₀ : ℝ) * k + 1) * J = c₀ * k * J + J := by ring
    linarith only [hU, hXe, h, hJ1]
  set x : ArithCarrier_2 α β μ → 𝓞 F := Sum.elim z (Sum.elim ![a0, U, (w : 𝓞 F)]
    (Sum.elim t fun q => if q.2.2 then mm q.1 q.2.1 else v q.1 q.2.1)) with hxdef
  have realAux_94 : (W : ℝ) * J ≤ 2 * W * J := by
    have : (0 : ℝ) ≤ W * J := by positivity
    linarith
  have hMulLeMulOfNonnegRightEq_11 := mul_le_mul_of_nonneg_right hK2 hJ0Aux.le
  have hLamEq_2 : ∀ l, varLocalHeight (x (.inr l)) ≤ k' * J := by
    have hMulLeMulOfNonnegRightEq_14 := mul_le_mul_of_nonneg_right hK1 hJ0Aux.le
    have hAddEq_15 : (2 * (W : ℝ) + cs) * J = 2 * W * J + cs * J := by ring
    have hMulEq_47 : (0 : ℝ) ≤ cs * J := by positivity
    rintro (i | b | ⟨b, i, _ | _⟩)
    · fin_cases i
      · show varLocalHeight a0 ≤ k' * J
        have h : ((c₀ : ℝ) * k + 4 + E * (G g * (k + 1))) * J =
            c₀ * k * J + 2 * J + (2 * J + E * (G g * (k + 1)) * J) := by ring
        have : (0 : ℝ) ≤ E * (G g * (k + 1)) * J := by positivity
        linarith only [ha0, hXe, h, hMulLeMulOfNonnegRightEq_14, hJ1, this]
      · exact hUle.trans hMulLeMulOfNonnegRightEq_14
      · show varLocalHeight (w : 𝓞 F) ≤ k' * J
        rw [hInrEqLog_3]
        linarith only [hLogEqLeTrans_2, realAux_94, hMulLeMulOfNonnegRightEq_11, hAddEq_15, hMulEq_47]
    · show varLocalHeight (t b) ≤ k' * J
      linarith only [htWImpl b, hMulLeMulOfNonnegRightEq_11, hAddEq_15, hMulEq_47]
    · show varLocalHeight (v b i) ≤ k' * J
      linarith only [hvW b i, hMulLeMulOfNonnegRightEq_11, hAddEq_15, hMulEq_47]
    · show varLocalHeight (mm b i) ≤ k' * J
      have h : ((W : ℝ) + cs) * J = W * J + cs * J := by ring
      linarith only [hAddEq_22 b i, hMulLeMulOfNonnegRightEq_11, hAddEq_15, h, realAux_94]
  set realAux_74 : ArithCarrier_2 α β μ → ℝ := Sum.elim τ fun l => varLocalHeight (x (.inr l)) / J with arithmeticCarrierElim
  have hHsizeEq : ∀ l, varLocalHeight (x l) ≤ realAux_74 l * J ∧ realAux_74 l ≤ k' := by
    rintro (l | l)
    · exact ⟨(hP.size l).1, (hP.size l).2.trans (by exact_mod_cast hkk')⟩
    · exact ⟨(div_mul_cancel₀ _ hJ0Aux.ne').symm.le, (div_le_iff₀ hJ0Aux).2 (hLamEq_2 l)⟩
  set rels : β ⊕ Unit ⊕ μ × μ → MvPolynomial (ArithCarrier_2 α β μ) (𝓞 F) :=
    fun q => specialize c (mvPolyAux_71 den num e E (Subtype.val : μ → σ →₀ ℕ) q) with mvPolyDen_2
  have htRank : ∀ f, eval (z ∘ Sum.inl) (specialize c f) = derivationAux_2 c (z ∘ Sum.inl) f := fun f =>
    mvPolyInductionOn γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) f
  have hRelsEq : ∀ q, (rels q).totalDegree ≤ k' ∧ (∀ a, varLocalHeight ((rels q).coeff a) ≤ ρ' * J) ∧
      eval x (rels q) = 0 := by
    intro q
    have hbq := bound γ (ArithCarrier_2 α β μ) (mvPolyAux_71 den num e E Subtype.val q) (g * g + g + 4)
      (boundedDegreeDen den num e E Subtype.val hg hden hnum hE (fun i => i.2.trans_le hκ) q)
    refine ⟨(hbq.1 _ c).trans hAddEq_57, fun a => ((hbq.2 F c (ρ * J) hMulEq_23 hP.small).1 a).trans ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right relsAux hJ0Aux.le
      have h2 : ((G (g * g + g + 4) : ℕ) : ℝ) * (ρ * J) = ρ * G (g * g + g + 4) * J := by ring
      linarith only [h1, h2]
    · show eval x (specialize c (mvPolyAux_71 den num e E Subtype.val q)) = 0
      rw [mvPolyEq_36]
      rcases q with l | _ | ⟨b, i⟩
      · show eval x (rename (Sum.inl ∘ Sum.inl) (specialize c den) * X (Sum.inl (Sum.inr l)) -
          rename (Sum.inl ∘ Sum.inl) (specialize c (num l))) = 0
        rw [map_sub, map_mul, eval_rename, eval_rename, eval_X]
        show eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) - eval (z ∘ Sum.inl)
            (specialize c (num l)) = 0
        rw [htRank, htRank, hP.rel l, sub_self]
      · show eval x (X (Sum.inr (Sum.inl 1)) - (1 + X (Sum.inr (Sum.inl 0)) *
          rename (Sum.inl ∘ Sum.inl) (specialize c den) ^ E)) = 0
        rw [map_sub, map_add, map_one, map_mul, map_pow, eval_X, eval_X, eval_rename]
        show U - (1 + a0 * eval (z ∘ Sum.inl) (specialize c den) ^ E) = 0
        rw [htRank]
        exact sub_self _
      · show eval x (X (Sum.inr (Sum.inr (Sum.inr (b, i, true)))) - (X
            (Sum.inr (Sum.inr (Sum.inl b))) *
          rename (Sum.inl ∘ Sum.inl ∘ e) (monomial (Subtype.val i) 1) + X (Sum.inr (Sum.inl 2)) *
            X (Sum.inr (Sum.inr (Sum.inr (b, i, false)))))) = 0
        rw [map_sub, map_add, map_mul, map_mul, eval_X, eval_X, eval_X, eval_X, eval_rename,
            eval_monomial, one_mul]
        exact sub_self (mm b i)
  set smA : ℝ := (Real.log w - r₀ * J + cs * cfAux_2 F) / J with logAux_183
  have hsm0 : 0 ≤ smA := by
    have h1 : (0 : ℝ) ≤ κ * k * J := by positivity
    have h2 : 0 ≤ (cs : ℝ) * cfAux_2 F := mul_nonneg hcs0 hAevalEqScaleRootsAevalEqZero
    exact div_nonneg (by linarith only [hLogEqLogExp_2, hInrMvPoly, h1, h2]) hJ0Aux.le
  have hsmW : smA ≤ W := by
    rw [logAux_183, div_le_iff₀ hJ0Aux]
    linarith only [hLogEqLeTrans_2, hMulEqBy_29, hMulEq_54]
  set hZeroGe_2 : ℕ → ℝ := fun j => match j with
    | 0 => c₀ * k
    | 1 => γ'
    | _ => c₀ * k + (a' + Γ) * smA with relsAux_3
  have hRels_4 : ∀ j < 3, arithmeticAllDegreesForm_11 a Γ j ≤ k' ∧ 0 ≤ hZeroGe_2 j ∧
      hZeroGe_2 j + 1 / k' ≤ arithmeticAllDegreesForm_11 a Γ j * (logNorm (x (inrInl_5 u j)) / J) := by
    intro j hj
    interval_cases j
    · refine ⟨show 1 ≤ k' by omega, show (0 : ℝ) ≤ c₀ * k by positivity, ?_⟩
      show (c₀ * k : ℝ) + 1 / k' ≤ ((1 : ℕ) : ℝ) * (logNorm U / J)
      rw [Nat.cast_one, one_mul, le_div_iff₀ hJ0Aux]
      have := mul_le_mul_of_nonneg_right (add_le_add_left hinv ((c₀ : ℝ) * k)) hJ0Aux.le
      linarith only [this, hNormFinrankEqBy]
    · refine ⟨hRels, hγ', ?_⟩
      show γ' + 1 / k' ≤ (a : ℝ) * (logNorm (z (.inl u)) / J)
      rw [← mul_div_assoc, le_div_iff₀ hJ0Aux]
      have := mul_le_mul_of_nonneg_right (add_le_add_left hinv γ') hJ0Aux.le
      linarith only [this, hbig]
    · refine ⟨hRels_5, show (0 : ℝ) ≤ c₀ * k + (a' + Γ) * smA by positivity, ?_⟩
      show (c₀ * k : ℝ) + (a' + Γ) * smA + 1 / k' ≤ (Γ : ℝ) * (logNorm (w : 𝓞 F) / J)
      rw [logEq_28 w hw1]
      exact addLeMul_8 hJ0Aux logAux_183 hMulEqBy_29 hsmW (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAddEq_29 hr₀ hinv
  have hM0Aux : M * D * (Matrix.of mm).det ≠ 0 := mul_ne_zero (mul_ne_zero hP.modulus.1 hP.denNeZero) hdetAux
  have hMle : logNorm (M * D * (Matrix.of mm).det) ≤ k' * J := by
    rw [mulEqAdd_7 (mul_ne_zero hP.modulus.1 hP.denNeZero) hdetAux, mulEqAdd_7 hP.modulus.1 hP.denNeZero]
    have h1 := hP.modulus.2
    have h2 := (finrankFinrankPosLe D).trans hDle
    have h3 := (finrankFinrankPosLe _).trans (detLeCard_3 finrankFinrankPos (Matrix.of mm) (B := (W + cs) * J)
        (by positivity)
      fun b j => hAddEq_22 b j)
    have h4 : (m.factorial : ℝ) ≤ m.factorial * J := le_mul_of_one_le_right (by positivity) hJ1
    have h5 := mul_le_mul_of_nonneg_right extAux_14 hJ0Aux.le
    have h6Aux : ((k : ℝ) + G g * (k + 1) + m * (W + cs) + m.factorial) * J =
        k * J + G g * ((k + 1) * J) + m * ((W + cs) * J) + m.factorial * J := by ring
    linarith only [h1, h2, h3, h4, h5, h6Aux]
  have hPowLeJ_5 : logFinrank B₀ F ≤ ρ' * J :=
    ((hSLImpl _).2.2 B containsSpecialLinearLog).trans (hP.logA.trans (mul_le_mul_of_nonneg_right hLe_82 hJ0Aux.le))
  obtain ⟨p, hp, σ', hunit, hkp, hDerivationLam⟩ := hLamBd4 F J x rels (inrInl_5 u) (arithmeticAllDegreesForm_11 a Γ) realAux_74 hZeroGe_2
    (M * D * (Matrix.of mm).det) hPowLeJ_5 hHsizeEq hRelsEq hRels_4 hM0Aux hMle
  have hDd : IsUnit (σ' (D * (Matrix.of mm).det)) :=
      isUnit_of_dvd_unit (map_dvd σ' ⟨M, by ring⟩) hunit
  have hValEqOne : IsUnit (σ' D) := isUnit_of_dvd_unit (map_dvd σ' (dvd_mul_right D _)) hDd
  have boundedDegree_139 : IsUnit (σ' M) := isUnit_of_dvd_unit
      (map_dvd σ' ⟨D * (Matrix.of mm).det, by ring⟩) hunit
  have hEvalEq_6 : eval (σ' ∘ (z ∘ Sum.inl)) (specialize (σ' ∘ c) den) = σ' D :=
    mvPolyInductionOn γ α _ _ σ' c (z ∘ Sum.inl) den
  have hDenEq_7 := denKey p _ n α β (specialize (σ' ∘ c) den) (σ' ∘ (z ∘ Sum.inl)) hn
    (by rw [hEvalEq_6]; exact coeffNeZero_2 hValEqOne)
  have hK := hkill p σ' (lt_of_le_of_lt hkk' hkp) boundedDegree_139 hDenEq_7
  have hMvPolyEq_34 : (fun q => MvPolynomial.map σ' (rels q)) =
      mvPolyAux_28 (specialize (σ' ∘ c) den)
          (fun l => specialize (σ' ∘ c) (num l)) e E Subtype.val :=
    funext fun q => by
      show MvPolynomial.map σ' (specialize c (mvPolyAux_71 den num e E Subtype.val q)) = _
      rw [mvPolyInductionOnEq, mvPolyEq_36]
  rw [hMvPolyEq_34] at hDerivationLam
  have hByEq_57 : ∀ l, 0 ≤ realAux_74 l := by
    rintro (l | l)
    · exact inl57 l
    · exact div_nonneg (hUnfoldEq_3 _) hJ0Aux.le
  have hInrEq_2 : ∀ b i, realAux_74 (.inr (.inr (.inr (b, i, true)))) ≤ smA := fun b i =>
    div_le_div_of_nonneg_right (hmm b i) hJ0Aux.le
  have hzeroA := hc₀ Γ k' (by omega) p α β σ μ (specialize (σ' ∘ c) den)
      (fun l => specialize (σ' ∘ c) (num l))
    e u Subtype.val realAux_74 γ' k smA hZeroGe_2 ((bound γ α den g hden).1 _ _) Subtype.val_injective
    (fun b hb => ⟨⟨b, hb⟩, rfl⟩) hByEq_57 (fun l => (hP.size l).2) hInrEq_2 hK le_rfl le_rfl le_rfl
        (fun l => σ' (x l)) hDerivationLam
  have hMatrixEq_31 : (Matrix.of fun b j => σ' (x (.inr (.inr (.inr (b, j, true)))))).det =
      σ' (Matrix.of mm).det := by
    rw [RingHom.map_det]
    rfl
  have hAevalEq_41 : eval (fun l => σ' (x (.inl (.inl l)))) (specialize (σ' ∘ c) den) = σ' D := hEvalEq_6
  rw [hAevalEq_41, hMatrixEq_31, ← map_mul] at hzeroA
  exact coeffNeZero_2 hDd hzeroA
end Arithmetic.RelativeForm.BirationalData
end
end

/- P.M23930 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalities
open Arithmetic.V Arithmetic.AllDegreesForm NumberField
namespace ValCondBaseBoundCond
/-- 由h1推出Q₁。 -/
theorem mulLeMulOfNonnegRightCastLe_2 {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ]
    {n s k Q Q₁ : ℕ}
    {J : ℝ} (h : ArithAllDegreesFormCond_6 F ι κ n s k Q J) (hQ : Q ≤ Q₁) : ArithAllDegreesFormCond_6 F ι κ n s k Q₁ J := by
  intro z ρ u g τ γ M h1 h2 h3 h4 h5
  refine h z ρ u g τ γ M h1 (fun i => ⟨⟨(h2 i).1.1, fun a => ?_⟩, (h2 i).2⟩) h3 h4 h5
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (modularCard.valueNonneg_7 _)).trans ((h2 i).1.2 a)
end ValCondBaseBoundCond
end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalities
end
end

/- P.M79999 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.Variants.BelowCond
open Arithmetic.AllDegreesForm.UniformVojtaSteps
namespace ExplicitInequalitiesCond_2
/-- 由整数约束推出乘积的上界。 -/
theorem logLePow_2 (N k a a' κ E g : ℕ) (h : N + k + a + a' + κ + E ≤ g) :
    (E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k ≤ 16 * (g + 4) ^ 4 := by
  have h1 : (E + 1) * (N + 1) * (κ + 1) * (a' + 1) ≤ (g + 4) * (g + 4) * (g + 4) * (g + 4) := by
    gcongr <;> omega
  have h2 : g + 4 ≤ (g + 4) ^ 4 := Nat.le_self_pow (by norm_num) _
  have h3 : (g + 4) * (g + 4) * (g + 4) * (g + 4) = (g + 4) ^ 4 := by ring
  omega
/-- 由整数约束推出幂的上界。 -/
theorem degLeDeg (N k a a' κ E Γ g : ℕ) (h : N + k + a + a' + κ + E + Γ ≤ g) :
    16 * (a + a' + κ + E + k + N + Γ + 4) ^ 3 ≤ 16 * (g + 4) ^ 4 := by
  have h1 : (a + a' + κ + E + k + N + Γ + 4) ^ 3 ≤ (g + 4) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : (g + 4) ^ 3 ≤ (g + 4) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega
end ExplicitInequalitiesCond_2
end Arithmetic.Variants.BelowCond
end
noncomputable section
namespace Arithmetic.Variants.BelowCond
open Arithmetic.AllDegreesForm.UniformVojtaSteps
namespace ExplicitInequalitiesCond
/-- 由线性关系推出cardMax的上界。 -/
theorem powBoundAux_159 (ζ φ : Type) [Fintype ζ] [Fintype φ] (A g : ℕ) (C : ℝ)
    (hcard : Fintype.card ζ + Fintype.card φ + A ≤ g) (hC : C ≤ g) :
    cardMax ζ φ A C ≤ 100 * (g + 2) ^ 4 := by
  unfold cardMax
  rw [Nat.ceil_le]
  have hs : ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) ≤ (g : ℝ) + 2 := by
    have : Fintype.card ζ + Fintype.card φ + 2 ≤ g + 2 := by omega
    exact_mod_cast this
  have hA : (A : ℝ) + 2 ≤ (g : ℝ) + 2 := by
    have : A ≤ g := by omega
    exact_mod_cast Nat.add_le_add_right this 2
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hm : max C 0 + 1 ≤ (g : ℝ) + 2 := by
    have : max C 0 ≤ g := max_le hC hg
    linarith
  have hs₀ : (0 : ℝ) ≤ ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm₀ : (0 : ℝ) ≤ max C 0 + 1 := by have := le_max_right C 0; linarith
  calc 100 * ((A : ℝ) + 2) * ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) ^ 2 * (max C 0 + 1)
      ≤ 100 * ((g : ℝ) + 2) * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) := by gcongr
    _ = ((100 * (g + 2) ^ 4 : ℕ) : ℝ) := by push_cast; ring
end ExplicitInequalitiesCond
end Arithmetic.Variants.BelowCond
end
end

/- P.M27158 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
section
noncomputable section
namespace Arithmetic.RelativeForm
/-- 逐步推得AbsValPrimeCond。 -/
theorem applyIntCastLeOneMapNeg : AbsValPrimeCond := by
  intro L _ w q m hq hw hwq hm
  have hint : ∀ k : ℤ, w (k : L) ≤ 1 := fun k =>
    hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)
  refine le_antisymm (hw.apply_natCast_le_one (by simp) (by simp)) (le_of_not_gt fun hlt => ?_)
  have hcop : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr hm).symm
  have hb := Nat.gcd_eq_gcd_ab m q
  rw [Nat.Coprime.gcd_eq_one hcop] at hb
  have h1 : (1 : L) = (m : L) * (m.gcdA q : L) + (q : L) * (m.gcdB q : L) := by
    have h := congrArg (Int.cast : ℤ → L) hb
    push_cast at h
    exact h
  have hmax := hw ((m : L) * (m.gcdA q : L)) ((q : L) * (m.gcdB q : L))
  rw [← h1, map_one, map_mul, map_mul] at hmax
  have ha : w (m : L) * w (m.gcdA q : L) < 1 :=
    calc _ ≤ w (m : L) * 1 := mul_le_mul_of_nonneg_left (hint _) (w.nonneg _)
      _ < 1 := by rw [mul_one]; exact hlt
  have hb' : w (q : L) * w (m.gcdB q : L) < 1 :=
    calc _ ≤ w (q : L) * 1 := mul_le_mul_of_nonneg_left (hint _) (w.nonneg _)
      _ < 1 := by rw [mul_one]; exact hwq
  exact absurd hmax (not_le.mpr (max_lt ha hb'))
end Arithmetic.RelativeForm
end
end
section
noncomputable section
namespace Arithmetic.RelativeForm
open Finset
/-- 用归纳法证明和式的上界。 -/
private theorem sumLtM {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hna : IsNonarchimedean w)
    (s : Finset ℕ) (t : ℕ → L) {M : ℝ} (hM : 0 < M) (h : ∀ k ∈ s, w (t k) < M) :
    w (∑ k ∈ s, t k) < M := by
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (hna _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))
/-- 用反证法证明所需的a存在。 -/
private theorem existsRangeExistsMaxImage {L : Type} [Field L] {w : AbsoluteValue L ℝ}
    (hna : IsNonarchimedean w) (n : ℕ)
    (t : ℕ → L) (hn : t n ≠ 0) (hsum : ∑ k ∈ range (n + 1), t k = 0) :
    ∃ a b : ℕ, a < b ∧ b ≤ n ∧ t a ≠ 0 ∧ t b ≠ 0 ∧ w (t a) = w (t b) := by
  obtain ⟨m, hm, hmax⟩ := (range (n + 1)).exists_max_image (fun k => w (t k)) ⟨n, by simp⟩
  have hnm : w (t n) ≤ w (t m) := hmax n (by simp)
  have hMPos : 0 < w (t m) := lt_of_lt_of_le (w.pos hn) hnm
  have hm0 : t m ≠ 0 := fun h => by simp [h] at hMPos
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have key : ∃ k ∈ (range (n + 1)).erase m, w (t k) = w (t m) := by
    by_contra H
    push Not at H
    have hlt : w (∑ k ∈ (range (n + 1)).erase m, t k) < w (t m) :=
      sumLtM hna _ t hMPos fun k hk => lt_of_le_of_ne (hmax k (mem_of_mem_erase hk)) (H k hk)
    have hrestA : ∑ k ∈ (range (n + 1)).erase m, t k = -t m := by
      rw [← Finset.add_sum_erase _ _ hm] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
    rw [hrestA, map_neg_eq_map] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨k, hk, injRingHom⟩ := key
  have hKNeIdeal : k ≠ m := ne_of_mem_erase hk
  have hknAux : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_of_mem_erase hk))
  have hk0Aux : t k ≠ 0 := fun h => by simp [h] at injRingHom; linarith
  rcases lt_or_gt_of_ne hKNeIdeal with h | h
  · exact ⟨k, m, h, hmn, hk0Aux, hm0, injRingHom⟩
  · exact ⟨m, k, h, hknAux, hm0, hk0Aux, injRingHom.symm⟩
/-- 改写后证明den。 -/
private theorem denDivisibility_6 {q : ℕ} (hq : q.Prime) (u v : ℚ) (n : ℕ) (hu : ¬ q ∣ u.den)
    (hvAux : ¬ q ∣ v.den)
    (hn : ¬ q ∣ n + 1) : ¬ q ∣ ((u - v) / ((n + 1 : ℕ) : ℚ)).den := by
  have hf : (u - v) / ((n + 1 : ℕ) : ℚ) =
      Rat.divInt (u - v).num (((u - v).den * (n + 1) : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [← div_div, Rat.num_div_den]
  have h1 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ (u - v).den * (n + 1) := by
    rw [hf]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  have h2 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ u.den * v.den * (n + 1) :=
    h1.trans (Nat.mul_dvd_mul_right (Rat.sub_den_dvd u v) _)
  intro hd
  rcases (Nat.Prime.dvd_mul hq).mp (hd.trans h2) with h | h
  · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact hu h
    · exact hvAux h
  · exact hn h
/-- 清分母后证明AbsValPrimeCond_3。 -/
theorem inlInrLtTrans : AbsValPrimeCond_3 := by
  intro L _ w q m N c e y hq hmqAux hna hN hy hcmImpl hsum hvalAux
  have inlInr : (0 : ℝ) < N := lt_trans one_pos hN
  obtain ⟨a, b, hab, hbmImpl, ha0, hb0Aux, heq⟩ :=
    existsRangeExistsMaxImage hna m (fun k => c k * y ^ k) (mul_ne_zero hcmImpl (pow_ne_zero _ hy)) hsum
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hca : c a ≠ 0 := left_ne_zero_of_mul ha0
  have hcb : c (a + n + 1) ≠ 0 := left_ne_zero_of_mul hb0Aux
  obtain ⟨hda, hwa⟩ := hvalAux a (by omega) hca
  obtain ⟨hdb, hwb⟩ := hvalAux (a + n + 1) hbmImpl hcb
  have hn : ¬ q ∣ n + 1 := fun h => by
    have := Nat.le_of_dvd (Nat.succ_pos n) h
    omega
  refine ⟨(e a - e (a + n + 1)) / ((n + 1 : ℕ) : ℚ), denDivisibility_6 hq _ _ n hda hdb hn, ?_⟩
  have hwy : 0 < w y := w.pos hy
  simp only [map_mul, map_pow, hwa, hwb] at heq
  have hpowA : w y ^ (n + 1) = N ^ ((e (a + n + 1) : ℝ) - e a) := by
    have hya : 0 < w y ^ a := pow_pos hwy a
    have h1 : N ^ (-(e a : ℝ)) = N ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1) := by
      have : N ^ (-(e a : ℝ)) * w y ^ a =
          (N ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1)) * w y ^ a := by
        rw [heq]; ring
      exact mul_right_cancel₀ hya.ne' this
    have h2 : N ^ ((e (a + n + 1) : ℝ) - e a) = N ^ (-(e a : ℝ)) / N ^ (-(e (a + n + 1) : ℝ)) := by
      rw [← Real.rpow_sub inlInr]; ring_nf
    rw [h2, h1, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos inlInr _).ne']
  rw [← pow_left_inj₀ hwy.le (Real.rpow_pos_of_pos inlInr _).le (Nat.succ_ne_zero n), hpowA,
    ← Real.rpow_natCast, ← Real.rpow_mul inlInr.le]
  congr 1
  push_cast
  field_simp
  ring
end Arithmetic.RelativeForm
end
end
section
noncomputable section
namespace Arithmetic.RelativeForm
/-- 化简后证明至多为一。 -/
private lemma algebraMapLeOne_3 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    (n : ℤ) :
    w (n : L) ≤ 1 :=
  hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)
/-- 用反证法证明该量至少为一。 -/
private lemma oneBound_77 {L : Type} [Field L] {w : AbsoluteValue L ℝ} {q n : ℕ} (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) < 1) (hn : ¬ q ∣ n) : 1 ≤ w (n : L) := by
  have hcop : Nat.Coprime n q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hn).symm
  have hrootsAux_8 := Nat.gcd_eq_gcd_ab n q
  rw [hcop.gcd_eq_one] at hrootsAux_8
  have hL : (1 : L) = (n : L) * (Nat.gcdA n q : L) + (q : L) * (Nat.gcdB n q : L) := by
    have h := congrArg (Int.cast : ℤ → L) hrootsAux_8
    push_cast at h
    exact h
  by_contra hle
  have hlt := not_le.mp hle
  have h1 : w ((n : L) * (Nat.gcdA n q : L)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (algebraMapLeOne_3 hw _)) hlt
  have h2 : w ((q : L) * (Nat.gcdB n q : L)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (algebraMapLeOne_3 hw _)) hwq
  have := hw ((n : L) * (Nat.gcdA n q : L)) ((q : L) * (Nat.gcdB n q : L))
  rw [← hL, map_one] at this
  exact absurd (lt_of_le_of_lt this (max_lt h1 h2)) (lt_irrefl 1)
/-- 由线性关系推出至多为一。 -/
private lemma oneBound_23 {L : Type} [Field L] [CharZero L] {w : AbsoluteValue L ℝ} {q : ℕ}
    (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) < 1) {r : ℚ} (hr : ¬ q ∣ r.den) : w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀]
  have hden := oneBound_77 (L := L) hq hw hwq hr
  rw [div_le_one (by linarith)]
  exact (algebraMapLeOne_3 hw r.num).trans hden
/-- 由hq.dvd_mul.mp推出den。 -/
private lemma denDivisibility_4 {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den)
    (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a + b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.add_den_dvd a b))).elim ha hb
/-- 由hq.dvd_mul.mp推出den。 -/
private lemma denDivisibility_5 {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den)
    (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a * b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.mul_den_dvd a b))).elim ha hb
/-- 化简后证明den。 -/
private lemma denDivisibility_3 {q : ℕ} (hq : q.Prime) {e f : ℚ} (k : ℕ) (he : ¬ q ∣ e.den)
    (hf : ¬ q ∣ f.den) : ¬ q ∣ (e + k * f).den := by
  refine denDivisibility_4 hq he (denDivisibility_5 hq ?_ hf)
  simpa using hq.one_lt.ne'
/-- 由hb推出和式的上界。 -/
private lemma sumEqRange_2 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    {s : Finset ℕ}
    (hs : s.Nonempty) (t : ℕ → L) {C : ℝ} (ht : ∀ i ∈ s, w (t i) < C) : w (∑ i ∈ s, t i) < C := by
  obtain ⟨b, hb, hle⟩ := hw.finset_image_add_of_nonempty t hs
  exact lt_of_le_of_lt hle (ht b hb)
/-- 用反证法证明CharZeroAbsValCond_5。 -/
theorem rangeHGdef_2 : CharZeroAbsValCond_5 := by
  intro L _ _ w q m N ρ j z padicAlgCl_2 e f hq hw hwq hN hρ hf hz0Aux hG hPowerSeriesBound hzkImpl heq
  set G := ∑ i ∈ Finset.range (m + 1), (i : L) * z i with hGdef
  have hNeA : (Finset.range (m + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.range (m + 1)) (fun k => w (z k)) hNeA
  have hGcdB : z k₀ ≠ 0 := by
    intro h0
    apply hG
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : w (z i) ≤ 0 := by simpa [h0] using hmax i hi
    have hzi : z i = 0 := by
      by_contra hzi
      exact absurd (w.pos hzi) (not_lt.mpr hle)
    rw [hzi, mul_zero]
  have hMemRangeSuccIffEq : k₀ ≤ m := Finset.mem_range_succ_iff.mp hk₀
  obtain ⟨he₀, hv₀, -⟩ := hzkImpl k₀ hMemRangeSuccIffEq hGcdB
  have hMatrixEq_2 : 0 < w G := w.pos hG
  set μ : ℚ := e k₀ + k₀ * f with hμ
  set t : ℕ → L := fun i => z i * (padicAlgCl_2 i - ρ * e i) + ρ *
      (z i * (((e i + i * f : ℚ) : L) - (μ : L))) with ht
  have hsum : ∑ i ∈ Finset.range (m + 1), t i
      = ∑ i ∈ Finset.range (m + 1), z i * padicAlgCl_2 i + ρ * f * G - ρ * μ * ∑ i ∈ Finset.range (m + 1),
          z i := by
    rw [hGdef, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ht]
    push_cast
    ring
  rw [hz0Aux, mul_zero, sub_zero] at hsum
  have hkeyAux : G * (j - ρ * f) = -∑ i ∈ Finset.range (m + 1), t i := by
    rw [hsum]
    linear_combination heq
  have hlt : w (G * (j - ρ * f)) < w G := by
    rw [hkeyAux, w.map_neg]
    refine sumEqRange_2 hw ⟨0, by simp⟩ t fun i hi => ?_
    have himAux : i ≤ m := Finset.mem_range_succ_iff.mp hi
    by_cases hzi : z i = 0
    · simpa [ht, hzi] using hMatrixEq_2
    obtain ⟨heiImpl, hviImpl, hAlgOfSizeEq_3⟩ := hzkImpl i himAux hzi
    have hzpos : 0 < w (z i) := w.pos hzi
    have h1 : w (z i * (padicAlgCl_2 i - ρ * e i)) < w G := by
      rw [map_mul]
      exact lt_of_lt_of_le (mul_lt_of_lt_one_right hzpos hAlgOfSizeEq_3) (hPowerSeriesBound i himAux)
    have h2 : w (ρ * (z i * (((e i + i * f : ℚ) : L) - (μ : L)))) < w G := by
      by_cases hvAux : e i + i * f = μ
      · simpa [hvAux] using hMatrixEq_2
      have hExpEqBy_6 : w (z i) < w (z k₀) := by
        refine lt_of_le_of_ne (hmax i hi) fun hweqImpl => hvAux ?_
        rw [hviImpl, hv₀] at hweqImpl
        have hr := le_antisymm ((Real.rpow_le_rpow_left_iff hN).mp hweqImpl.le)
          ((Real.rpow_le_rpow_left_iff hN).mp hweqImpl.ge)
        exact_mod_cast neg_injective hr
      have hdiff : w (((e i + i * f : ℚ) : L) - (μ : L)) ≤ 1 := by
        rw [← Rat.cast_sub]
        refine oneBound_23 hq hw hwq ?_
        rw [sub_eq_add_neg]
        refine denDivisibility_4 hq (denDivisibility_3 hq i heiImpl hf) ?_
        rw [Rat.neg_den]
        exact denDivisibility_3 hq k₀ he₀ hf
      rw [map_mul, map_mul]
      calc w ρ * (w (z i) * w (((e i + i * f : ℚ) : L) - (μ : L))) ≤ 1 * (w (z i) * 1) := by
            gcongr
        _ < w (z k₀) := by rw [one_mul, mul_one]; exact hExpEqBy_6
        _ ≤ w G := hPowerSeriesBound k₀ hMemRangeSuccIffEq
    exact lt_of_le_of_lt (hw _ _) (max_lt h1 h2)
  rw [map_mul] at hlt
  exact (mul_lt_iff_lt_one_right hMatrixEq_2).mp hlt
end Arithmetic.RelativeForm
end
end
end

/- P.M70581 -/
/- 通过整系数模型和范数界控制分母。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.MatFld
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement Arithmetic.submoduleMatrix.RationalPointAux
  Arithmetic.V.DegreeOneTransfer
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Fintype (card)
namespace LiftCond_15
/-- 由hQ推出smDep的上界。 -/
theorem submodDepBound {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type} {k k' : ℕ}
    (h : k ≤ k') :
    smDep p (fun _ : ν => n) K 1 (k : ℝ) ≤ smDep p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  depIffSupp.2 fun b hb => (depIffSupp.1 hQ b hb).trans (Nat.cast_le.2 h)
/-- 由map_mono推出sm15的上界。 -/
theorem unfoldSubmodLe {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type} {k k' : ℕ}
    (r : Pt p κ (psIdl K fun _ : ι => n)) (h : k ≤ k') : sm15 p K n k r ≤ sm15 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (submodDepBound h))
/-- 由h1推出SubmodDenCond。 -/
theorem denNum_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {e : σ → α} {u : α}
    {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ} (h : SubmodDenCond p K n den num e u τ γ a a' κ E k)
    (hk : k ≤ k') :
    SubmodDenCond p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, hH0, hLogHeightEqLogHeightNonneg, hH⟩ := h
  refine ⟨𝒳, h1.trans (submodDepBound hk), h2, fun Q hQ => ?_, H, hH0, hLogHeightEqLogHeightNonneg,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (unfoldSubmodLe _ hk) _) (submodDepBound hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, submodDepBound hk hB, SetLike.le_def.1
      (mul_le_mul' (unfoldSubmodLe _ hk) (submodDepBound hk)) hB'⟩
/-- 由h.1.trans推出BddDegA。 -/
theorem boundedDegree {g g' : ℕ} {ν : Type} {P : MvPolynomial ν ℤ} (h : BddDegA g P) (hg : g ≤ g') :
    BddDegA g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩
end LiftCond_15
end Arithmetic.V.EffectiveForm.MatFld
end
end
noncomputable section
namespace Arithmetic.V.EffectiveForm.MatFld
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement Arithmetic.submoduleMatrix.RationalPointAux
  Arithmetic.V.DegreeOneTransfer Height
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Fintype (card)
namespace EffectiveFormLiftCond
/-- 用幂运算定义hcoverAux。 -/
def hcoverAux (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  (g + 1) * (1 + G g * (g + 1) ^ 2 + g * (g + 1)) + G g * (g + 1) ^ 2
/-- 由h.1.trans推出BddDegA。 -/
theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : BddDegA g P) (hg : g ≤ g') :
    BddDegA g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
/-- 由boundedDegree推出BddDegreeCond_2。 -/
theorem boundedDegree_12 {γ ι ζ φ : Type} {𝒜 : UniformlyEncardCond γ ι ζ φ} {g g' : ℕ} (h : BddDegreeCond_2 g 𝒜)
    (hg : g ≤ g') :
    BddDegreeCond_2 g' 𝒜 :=
  ⟨boundedDegree h.1 hg, ⟨h.2.1.1.trans hg, fun k => boundedDegree (h.2.1.2 k) hg⟩,
    fun f i => ⟨(h.2.2.1 f i).1.trans hg, fun k => boundedDegree ((h.2.2.1 f i).2 k) hg⟩,
    fun f => ⟨(h.2.2.2 f).1.trans hg, fun k => boundedDegree ((h.2.2.2 f).2 k) hg⟩⟩
section Height
variable {F : Type} [Field F] [NumberField F]
/-- 用归纳法证明幂的上界。 -/
theorem powLeMul_16 (x : F) (i : ℕ) : ht (x ^ i) ≤ i * ht x := by
  induction i with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, MvPowerSeriesCond.singleEq_7, le_refl]
  | succ i ih =>
    rw [pow_succ]
    have := MvPowerSeriesCond.mulLeAdd_2 (x ^ i) x
    push_cast
    linarith
/-- 用归纳法证明和式的上界。 -/
theorem rangeBound_57 (y : ℕ → F) (m : ℕ) :
    ht (∑ i ∈ Finset.range m, y i) ≤ ∑ i ∈ Finset.range m, (Real.log 2 + ht (y i)) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, MvPowerSeriesCond.valueEqZero_19, le_refl]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := MvPowerSeriesCond.addLeLog_2 (∑ i ∈ Finset.range m, y i) (y m)
    linarith
/-- 由线性关系推出ht的上界。 -/
theorem derivationLeCard {G : ℕ → ℕ} (hQ : NumFieldQuotOfSizeCond G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : BddDegA g P) (c : γ → F) (t : ι → F) {L : ℝ}
    (hc : ∀ i, ht (c i) ≤ L)
    (ht' : ∀ l, ht (t l) ≤ L) : ht (derivationAux_2 c t P) ≤ G g * (1 + (card γ + card ι) * L) := by
  have hq : QuotOfSize g (Sum.elim c t) (derivationAux_2 c t P) := by
    refine ⟨P, 1, hP, ⟨by simp, ?_⟩, by simp, ?_⟩
    · rw [support_one, Finset.sum_singleton]
      simpa using Nat.one_le_two_pow
    · rw [map_one, one_mul]
      rfl
  have h := hQ g F (γ ⊕ ι) (Sum.elim c t) _ hq
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  have h1 : ∑ i, ht (c i) ≤ card γ * L := by
    calc ∑ i, ht (c i) ≤ ∑ _i : γ, L := Finset.sum_le_sum fun i _ => hc i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ∑ l, ht (t l) ≤ card ι * L := by
    calc ∑ l, ht (t l) ≤ ∑ _l : ι, L := Finset.sum_le_sum fun l _ => ht' l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hG0Aux : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  calc ht (derivationAux_2 c t P) ≤ G g * (1 + (∑ i, ht (c i) + ∑ l, ht (t l))) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hG0Aux
/-- 由多项式不等式推出ht的上界。 -/
theorem cardBound_98 {G : ℕ → ℕ} (hQ : NumFieldQuotOfSizeCond G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : NatDegreeBddDegreeCond g P) (c : γ → F) (t : ι → F)
    (ϑ : F) {L : ℝ}
    (hL : 0 ≤ L) (hc : ∀ i, ht (c i) ≤ L) (ht' : ∀ l, ht (t l) ≤ L) (hValuePos_4 : ht ϑ ≤ L) :
    ht (evalDerivation c t ϑ P) ≤ (g + 1) * (1 + G g * (1 + (card γ + card ι) * L) + g * L) := by
  have diffExp : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hG0Aux : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  set B : ℝ := 1 + G g * (1 + (card γ + card ι) * L) + g * L with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  unfold evalDerivation
  rw [Polynomial.eval₂_eq_sum_range]
  have htermA : ∀ i ∈ Finset.range (P.natDegree + 1),
      Real.log 2 + ht (derivationAux_2 c t (P.coeff i) * ϑ ^ i) ≤ B := by
    intro i hi
    have hi' : (i : ℝ) ≤ g := by
      have := Finset.mem_range.mp hi
      exact_mod_cast (show i ≤ g by have := hP.1; omega)
    have h1 := MvPowerSeriesCond.mulLeAdd_2 (derivationAux_2 c t (P.coeff i)) (ϑ ^ i)
    have h2 := powLeMul_16 ϑ i
    have h3 := derivationLeCard hQ (hP.2 i) c t hc ht'
    have h4 : (i : ℝ) * ht ϑ ≤ g * L := by
      have h0 : (0 : ℝ) ≤ ht ϑ := by
        unfold AbcStatement.ht
        exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    rw [hB]
    linarith
  have hdegAux : ((P.natDegree + 1 : ℕ) : ℝ) ≤ g + 1 := by exact_mod_cast Nat.add_le_add_right hP.1 1
  calc ht (∑ i ∈ Finset.range (P.natDegree + 1), derivationAux_2 c t (P.coeff i) * ϑ ^ i)
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), (Real.log 2 + ht (derivationAux_2 c t (P.coeff i) * ϑ ^ i)) :=
        rangeBound_57 _ _
    _ ≤ ∑ _i ∈ Finset.range (P.natDegree + 1), B := Finset.sum_le_sum htermA
    _ = ((P.natDegree + 1 : ℕ) : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (g + 1) * B := mul_le_mul_of_nonneg_right hdegAux hB0
/-- 由多项式不等式推出商的上界。 -/
theorem evalDerivationLeMul {G : ℕ → ℕ} (hQ : NumFieldQuotOfSizeCond G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} {D : MvPolynomial (γ ⊕ ι) ℤ} (hP : NatDegreeBddDegreeCond g P)
    (hD : BddDegA g D)
    (hm : card γ + card ι ≤ g) {J : ℝ} (hJA : 1 ≤ J) (c : γ → F) (t : ι → F) (ϑ : F)
    (hc : ∀ i, ht (c i) ≤ (g + 1) * J) (ht' : ∀ l, ht (t l) ≤ (g + 1) * J)
    (hValuePos_4 : ht ϑ ≤ (g + 1) * J) :
    ht (evalDerivation c t ϑ P / derivationAux_2 c t D) ≤ hcoverAux G g * J := by
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hG0Aux : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ (g + 1) * J := by positivity
  have hm' : (card γ + card ι : ℝ) ≤ g := by exact_mod_cast hm
  have h1 := cardBound_98 hQ hP c t ϑ hL hc ht' hValuePos_4
  have h2 := derivationLeCard hQ hD c t hc ht'
  have h3 := MvPowerSeriesCond.logBound_11 (evalDerivation c t ϑ P) (derivationAux_2 c t D)
  have h4 : 1 + (card γ + card ι : ℝ) * ((g + 1) * J) ≤ (g + 1) ^ 2 * J := by
    have : (card γ + card ι : ℝ) * ((g + 1) * J) ≤ g * ((g + 1) * J) :=
        mul_le_mul_of_nonneg_right hm' hL
    nlinarith
  have h5 : (G g : ℝ) * (1 + (card γ + card ι) * ((g + 1) * J)) ≤ G g * (g + 1) ^ 2 * J := by
    have := mul_le_mul_of_nonneg_left h4 hG0Aux
    linarith
  have h6Aux : (1 : ℝ) + G g * (1 + (card γ + card ι) * ((g + 1) * J)) + g * ((g + 1) * J) ≤
      (1 + G g * (g + 1) ^ 2 + g * (g + 1)) * J := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left h6Aux (by positivity : (0 : ℝ) ≤ g + 1)
  unfold hcoverAux
  push_cast
  nlinarith
end Height
end EffectiveFormLiftCond
end Arithmetic.V.EffectiveForm.MatFld
end
end

/- P.M20621 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalities
open APF Arithmetic.V Arithmetic.V.UniformlyEncardCond Polynomial NumberField
/-- 分情形证明IdealMvPolyCond_9。 -/
theorem etaleLamElim : IdealMvPolyCond_9 := by
  intro γ σ ν ζ φ 𝒜 I M E τ ℬ e B δ C r ρ hE etaleLam hτ hℬ hB F _ _ J c t ϑ a b hD hc hcJ htJ hValuePos_4 hDne hW
      hβ hzf hzi hδ
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have hEvalDerivationEqZero : (𝒜.W.map (derivationAux_2 c t)).eval ϑ = 0 := by
    rw [eval_map]
    exact hW
  have hW' : (derivative (𝒜.W.map (derivationAux_2 c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact etaleLam F c t ϑ hc hDne hW
  have hN : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h | h
    · have h1 := (Polynomial.Monic.natDegree_eq_zero 𝒜.monic).1 h
      rw [evalDerivation, h1, eval₂_one] at hW
      exact absurd hW one_ne_zero
    · exact h
  have hτ1 := mvPolyEqOne_2 hN hE hτ F
  have hBD : derivationAux_2 c t' ℬ.D ≠ 0 := by
    have h := hℬ.ne_zero F c t'
    dsimp only at h
    rw [ht't] at h
    refine h hDne hEvalDerivationEqZero hW' (fun f => ?_) (by rw [hτ1]; exact one_ne_zero)
    rw [eval_map]
    exact hβ f
  have hvAux := hℬ.values F c t' (isUnit_iff_ne_zero.2 hBD)
  dsimp only at hvAux
  rw [ht't] at hvAux
  simp only [show t' (.inr none) = ϑ from rfl] at hvAux
  obtain ⟨u, hu, -, hvAux⟩ := hvAux
  have hη : (𝒜.W.map (derivationAux_2 c t)).eval ϑ * u = 0 := by rw [hEvalDerivationEqZero, zero_mul]
  have hAD : derivationAux_2 c t 𝒜.D ≠ 0 := hDne
  have hDerivativeEq_6 : ∀ f, evalDerivation c t' 0 (ℬ.β f) / derivationAux_2 c t' ℬ.D =
      evalDerivation c t ϑ (𝒜.β f) / derivationAux_2 c t 𝒜.D := by
    intro f
    obtain ⟨-, hWittVectorEqEval, -⟩ := hvAux f
    have h := hWittVectorEqEval (evalDerivation c t' 0 (ℬ.β f) / derivationAux_2 c t' ℬ.D) (mul_div_cancel₀ _ hBD)
    rw [eq_div_iff hAD, mul_comm, h, eval_map]
    rfl
  have key : ∀ f (Z : Base 𝒜.W.natDegree M ζ → F),
      (∀ w, derivationAux_2 c t' ℬ.D * Z w = evalDerivation c t' 0 (ℬ.z f w)) →
      ∀ w, Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = evalDerivation c t ϑ (𝒜.z f i) / derivationAux_2 c t 𝒜.D := by
    intro f Z hZImpl
    obtain ⟨hLatticeEqBy, -, hCons⟩ := hvAux f
    obtain ⟨h1, h2, h3, h4⟩ := hCons Z hZImpl
    simp only [hη, neg_zero] at h1 h2 h3
    have hDerivationNeNeZero : ((𝒜.β f).map (derivationAux_2 c t)).eval ϑ ≠ 0 := hLatticeEqBy.ne_zero
    have hinl : ∀ j : Fin 𝒜.W.natDegree, Z (.inl j) = if (j : ℕ) + 1 =
        𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hj := j.isLt
      rw [h1 j]
      split_ifs with h
      · have e1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have e0 : 𝒜.W.natDegree - (j : ℕ) - 1 = 0 := by omega
        rw [e0, e1, hasseDeriv_one, pow_zero, pow_one, mul_one]
        linear_combination -hu
      · rw [zero_pow (by omega), mul_zero, zero_mul]
    intro w
    rcases w with j | ⟨_ | i, j⟩ | ⟨⟩
    · rw [hinl]
      split_ifs
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
    · have h := h3 j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        exact Or.inr (Or.inl (mul_left_cancel₀ hDerivationNeNeZero (h.trans (mul_one _).symm)))
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hDerivationNeNeZero)
    · have h := h2 i j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        refine Or.inr (Or.inr (Or.inr ⟨i, ?_⟩))
        rw [eq_div_iff hAD, mul_comm, h, eval_map]
        rfl
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hAD)
    · rw [show (fun j => Z (.inl j)) = _ from funext hinl, hτ1, one_mul] at h4
      exact Or.inr (Or.inl h4)
  have hZImpl : ∀ f w, derivationAux_2 c t' ℬ.D * (evalDerivation c t' 0 (ℬ.z f w) / derivationAux_2 c t' ℬ.D) =
      evalDerivation c t' 0 (ℬ.z f w) :=
    fun f w => by field_simp
  have hRkE : AbcStatement.ht (0 : F) ≤ C * J := by
    have h0 : AbcStatement.ht (0 : F) = 0 := by simp [AbcStatement.ht, Height.logHeight₁_zero]
    have hn : 0 ≤ AbcStatement.ht ϑ := div_nonneg (Height.zero_le_logHeight₁ ϑ) (Nat.cast_nonneg _)
    rw [h0]
    exact hn.trans hValuePos_4
  refine hB F J c t' 0 a b hD hc hcJ ?_ hRkE hBD ?_ ?_ ?_ ?_ ?_
  · rintro (l | _ | l)
    exacts [htJ _, hValuePos_4, htJ _]
  · rw [evalDerivation, hℬ.trivial, eval₂_X]
  · intro f h0
    have h := hDerivativeEq_6 f
    rw [h0, zero_div] at h
    exact div_ne_zero (hβ f) hAD h.symm
  · intro w i
    exact oneBound_9 w (hzf w) (key (b w) _ (hZImpl (b w)) i)
  · intro v i
    exact oneBound_56 v (hzi v) (key (a v) _ (hZImpl (a v)) i)
  · rw [show (fun f => evalDerivation c t' 0 (ℬ.β f) / derivationAux_2 c t' ℬ.D) = _ from funext hDerivativeEq_6]
    exact hδ
end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalities
end
noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalities
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.submoduleMatrix.RationalPointAux modularCard
open Arithmetic.V.DegreeOneTransfer (specialize SubmodDenCond MvPDen MvPolyIsHomogCond_5)
open Arithmetic.V.EffectiveForm (BddDegA)
open Arithmetic.V.EffectiveForm.MatFld.LiftCond_15 (denNum_2 boundedDegree)
open Fintype (card)
namespace EffectiveFormLiftCond_3
/-- 由hL推出den。 -/
theorem denNum_9 (hL : NumFieldLogFinrankCond) {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' B B' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F}
    {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : 𝓞 F} (h : NumFieldDenMvPolyMonData den num k B ρ J c z τ M)
    (hk : k ≤ k')
    (hB : B' ≤ B) (hJA : 0 ≤ J) : NumFieldDenMvPolyMonData den num k' B' ρ J c z τ M where
  logA := ((hL F).2 B').2.2 B hB |>.trans h.logA
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  denNeZero := h.denNeZero
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hJA)⟩
end EffectiveFormLiftCond_3
end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalities
end
noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalities
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.submoduleMatrix.RationalPointAux modularCard
  Arithmetic.V.DegreeOneTransfer
open AbcStatement (ht)
open Arithmetic.V.EffectiveForm (BddDegA NumFieldQuotOfSizeCond)
open Fintype (card)
namespace EffectiveFormLiftCond
/-- 改写后证明AevalCond_2。 -/
theorem mulGt_16 {γ F R : Type} [Fintype γ] [Field F] [NumberField F] [CommRing R]
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : AevalCond_2 I c) (m : 𝓞 F) (y : γ → 𝓞 F)
    (hy : ∀ g, algebraMap (𝓞 F) F (y g) = algebraMap (𝓞 F) F m * c g) (s : 𝓞 F →+* R) (u : R)
    (hu : s m * u = 1) : AevalCond_2 I fun g => u * s (y g) := by
  intro P hP
  have h0 : aeval c P = 0 := hc P hP
  set D := P.totalDegree
  have hF := MvPowerSeriesCond.evalEqSupport (Int.castRingHom F) P D le_rfl (algebraMap (𝓞 F) F m) c
  rw [← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom, h0, mul_zero] at hF
  set X : 𝓞 F := ∑ a ∈ P.support, Int.castRingHom (𝓞 F) (P.coeff a) * m ^ (D - a.degree) * ∏ i,
      y i ^ a i
    with hX
  have hClBallMem : X = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [hX, map_zero, hF, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, hy]
  have hR := MvPowerSeriesCond.evalEqSupport (Int.castRingHom R) P D le_rfl (s m) fun g => u * s (y g)
  have hSumSupp : ∑ a ∈ P.support, Int.castRingHom R (P.coeff a) * s m ^ (D - a.degree) * ∏ i,
      (s m * (u * s (y i))) ^ a i
      = s X := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, ← mul_assoc, hu, one_mul]
  rw [hSumSupp, hClBallMem, map_zero, ← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom] at hR
  have hunit : IsUnit (s m ^ D) := (isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D
  exact hunit.mul_right_eq_zero.mp hR
/-- 由线性关系推出logNorm的上界。 -/
theorem finrankFinrankPosLe {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : logNorm x ≤ varLocalHeight x := by
  have h := ((Arithmetic.V.DegreeOneTransfer.finrankFinrankPos F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm
  rw [div_le_iff₀ hd]
  linarith
end EffectiveFormLiftCond
end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalities
end
end

/- P.M94206 -/
/- 通过整系数模型和范数界控制分母。 -/
section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps
open NumberField Module
/-- 改写后证明logRootDiscr非负。 -/
private theorem valueNonneg_11 (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscr F := by
  unfold logRootDiscr
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)
/-- 由线性关系推出对数至少为一。 -/
private theorem oneLeLog_9 (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  linarith
/-- 由线性关系推出该结论。 -/
theorem valueNonnegUnfold : NumFieldLogFinrankCond := by
  intro F _ _
  have hd := oneLeLog_9 F
  have hD : 1 ≤ 1 + logRootDiscr F := by linarith [valueNonneg_11 F]
  refine ⟨by simp [logFinrank, cfAux_2], fun B => ⟨?_, ?_, fun B' hB => ?_⟩⟩
  · unfold logFinrank
    linarith [one_le_pow₀ (n := B) hd]
  · unfold sizeMvPoly logFinrank
    ring
  · unfold logFinrank
    exact add_le_add (pow_le_pow_right₀ hd hB) le_rfl
end Arithmetic.AllDegreesForm.UniformVojtaSteps
noncomputable section
namespace Arithmetic.Variants.BelowCond
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.submoduleMatrix.IntegerPointTransfer Arithmetic.AllDegreesForm
  Arithmetic.AllDegreesForm.UniformVojtaSteps Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory
open Arithmetic.V.DegreeOneTransfer (SubmodDenCond)
namespace ArithVariantsCond_17
section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
/-- 由多项式不等式推出属于smDep。 -/
theorem qMemDep_13 {ω : ι → ℝ} {t c : ℝ} (ht : ∀ l, ω l ≤ t) (ht0Aux : 0 ≤ t) {Q : psIdl K dep}
    (hQ : Q ∈ smDep p dep K 1 c) : Q ∈ smDep p dep K ω (t * c) := by
  rw [depIffSupp] at hQ ⊢
  intro a ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hQ a ha) ht0Aux)
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, one_mul,
      nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have hRangeNotMem : 0 ≤ natBd p v := by unfold natBd; positivity
  have := mul_le_mul_of_nonneg_right (ht v.1.1) hRangeNotMem
  have ha0 : (0 : ℝ) ≤ a v := Nat.cast_nonneg _
  nlinarith
end degrees
section values
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
omit [CharP K p] in
/-- 改写后证明和式恒等式。 -/
theorem grpOverEqAeval (m : ℕ) {ι : Type} (x : Pt p ι K) (P : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) x (grpOver p (fun _ : ι => m + 1) K P) =
        eval (fun l => (x l).coeff 0 ^ p ^ m) P := by
  have h : (ev K (fun _ : ι => m + 1) x).comp (grpOver p (fun _ : ι => m + 1) K) =
      aeval fun l => (x l).coeff 0 ^ p ^ m := by
    refine MvPolynomial.algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, grpOverEqSuccPos, map_pow, aeval_X]
    exact congrArg (· ^ p ^ m) (depEqCoeff _ _)
  rw [← coe_aeval_eq_eval, ← h]
  rfl
/-- 改写后证明系数恒等式。 -/
theorem evalEq_54 (m : ℕ) {γ : Type} (z : γ → WittVector p K)
    (P : MvPolynomial γ (WittVector p K)) :
    (eval z P).coeff 0 ^ p ^ m = eval (fun l => (z l).coeff 0 ^ p ^ m) (map (wittVector_25 K m) P) := by
  have h : eval z P = eval₂ (RingHom.id _) z P := rfl
  rw [← wittVectorEqCoeff_3, h, eval₂_comp_left, eval_map]
  rfl
/-- 用反证法证明和式恒等式。 -/
theorem hEqCoeff {σ μ : Type} [Fintype μ] {h : MvPolynomial σ K} {κ : ℕ}
    (mon : μ → σ →₀ ℕ)
    (hmonAux : Function.Injective mon) (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon)
    (hh : h.IsHomogeneous κ) : h = ∑ j, h.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  refine MvPolynomial.ext _ _ fun s => ?_
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ Set.range mon
  · obtain ⟨j₀, rfl⟩ := hs
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right fun h' => hj (hmonAux h'))
      (fun h' => absurd (Finset.mem_univ j₀) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hs ⟨j, h'⟩]
    by_contra h0
    exact hs (hsurj s (by rw [Finsupp.degree_eq_weight_one]; exact hh h0))
end values
section relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β σ μ : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
  (e : σ → α) (E : ℕ)
  (mon : μ → σ →₀ ℕ)
/-- 由grpOverMemEval推出属于sm15。 -/
theorem grpOverMemEval_2 (m k : ℕ) (hk : 1 ≤ k) (q : β ⊕ Unit ⊕ μ × μ) :
    grpOver p (fun _ : ArithCarrier_2 α β μ => m + 1) K (map (wittVector_25 K m) (mvPolyAux_28 den num e E mon q)) ∈
      sm15 p K (m + 1) k (fun i => eval₂ (WittVector.map C)
          (aevalId p (fun _ : ArithCarrier_2 α β μ => m + 1) K)
        (mvPolyAux_28 den num e E mon i)) := by
  have h := grpOverMemEval (p := p) (K := K) m k hk (mvPolyAux_28 den num e E mon) (fun _ => id) q
  rwa [rename_id] at h
omit [CharP K p] in
/-- 化简后证明WittVector.map恒等式。 -/
theorem toRingHomEqEval (n : ℕ) (l : β) :
    WittVector.map (pull p K n (Sum.inl : α ⊕ β → ArithCarrier_2 α β μ)).toRingHom (rel p K n den num l) =
      eval₂ (WittVector.map C) (aevalId p (fun _ : ArithCarrier_2 α β μ => n) K)
          (mvPolyAux_28 den num e E mon (.inl l)) := by
  simp only [rel, mvPolyWittVector, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub, map_mul,
      wittVectorEqEval,
    wittVectorEqAevalEq_3, mvPolyAux_28, eval₂_sub, eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def]
end relations
end ArithVariantsCond_17
open ArithVariantsCond_17 in
set_option maxHeartbeats 1000000 in
/-- 用反证法证明ArithVariantsCond_17。 -/
theorem hkDen : ArithVariantsCond_17 := by
  intro hGGIndepHspanHsize N n k a a' κ E hn G k' hk' p _ α β σ μ _ _ _ _ den num e u mon τ γ' t s γ hden hmonAux
      hsurj inl57 hValEqLeMaxRight hsmImpl
    hkill hValueNonneg_24 hSubMemIdeal_2 vecVec x hx
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨-, -, -, overAux_24, -⟩ := hGGIndepHspanHsize p (ResGeo.PFC p) (m + 1)
  set S := a + a' + κ + E + k + N + G + 4 with hS
  have ext4 : S * S ≤ k' := by
    have h1 : S * S ≤ S ^ 3 := by nlinarith
    omega
  have primesAux_23 : E * N ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have hAddEqMulLeMul : (a' + G) * (κ + 2) ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have hkS : k + 1 ≤ S := by omega
  have hS1 : 4 ≤ S := by omega
  have hnatImpl : k + E * N + 2 * ((a' + G) * (κ + 2)) ≤ k' := by nlinarith
  have hk1Aux : 1 ≤ k' := by nlinarith
  have hkkImpl : k ≤ k' := by nlinarith
  have hak : a + k + 1 ≤ k' := by nlinarith
  set c₀ := (E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k with hc₀
  have hAddEq_106 : a + k ≤ c₀ := by omega
  have hMulEqBy_62 : E * N ≤ c₀ := by
    have h1 : E * N ≤ (E + 1) * (N + 1) * (κ + 1) * (a' + 1) := by
      calc E * N ≤ (E + 1) * (N + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ (E + 1) * (N + 1) * ((κ + 1) * (a' + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
        _ = _ := by ring
    omega
  have ht0Aux : 0 ≤ t := (inl57 (.inl (.inl u))).trans (hValEqLeMaxRight (.inl u))
  have hHkEq : ((k + E * N + 2 * ((a' + G) * (κ + 2)) : ℕ) : ℝ) ≤ k' := by exact_mod_cast hnatImpl
  push_cast at hHkEq
  have hAddEq_100 : (a : ℝ) + k + 1 ≤ k' := by exact_mod_cast hak
  have hMon_3 : (k : ℝ) ≤ k' := by exact_mod_cast hkkImpl
  have hAddEq_180 : ((a : ℝ) + k) ≤ c₀ := by exact_mod_cast hAddEq_106
  have hMulEq_142 : ((E : ℝ) * N) ≤ c₀ := by exact_mod_cast hMulEqBy_62
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hValueNonneg_22 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hG0Aux : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hSubtypeDistinct : (0 : ℝ) ≤ a' := Nat.cast_nonneg a'
  unfold SubmodDenCond at hkill
  obtain ⟨𝒳, formHkill, depAux_149, hloc, h, listHeightLog, hhom, htop⟩ := hkill
  set r : Pt p (β ⊕ Unit ⊕ μ × μ) (psIdl (ResGeo.PFC p) fun _ : ArithCarrier_2 α β μ => m + 1) := fun i =>
    eval₂ (WittVector.map C) (aevalId p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p))
      (mvPolyAux_28 den num e E mon i) with hr
  set U : ℕ → Unit → psIdl (ResGeo.PFC p) (fun _ : ArithCarrier_2 α β μ => m + 1) := fun j _ =>
    grpOver p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p)
            (X (inrInl_5 (β := β) (μ := μ) u j)) ^
      arithmeticAllDegreesForm_11 a G j with hU
  set subringAux_13 := sm15 p (ResGeo.PFC p) (m + 1) k' r with hLogBound
  set Z := fun j => null p (ResGeo.PFC p) (m + 1) k' r τ γ U j with hZImpl
  have hx' : ∀ Q ∈ Z 3, ev (ResGeo.PFC p) (fun _ : ArithCarrier_2 α β μ => m + 1) x Q = 0 := hx
  set mvPolyBound_3 := fun l : ArithCarrier_2 α β μ => grpOver p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p)
      (X l) with hPowEqLtTwoPowSelf
  set IsIntegralIsIntegralAlgebraMap := grpOver p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p)
    (rename (Sum.inl ∘ Sum.inl) (map (wittVector_25 (ResGeo.PFC p) m) den)) with hDb
  set CoeffWeightedHomogComponent := grpOver p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p)
    (rename (fun s => (Sum.inl (Sum.inl (e s)) : ArithCarrier_2 α β μ)) h) with boundedDegree_138
  set P := pull p (ResGeo.PFC p) (m + 1) (Sum.inl : α ⊕ β → ArithCarrier_2 α β μ) with hP
  have hMvPolyEq_40 := overAux_24 (Sum.inl : α ⊕ β → ArithCarrier_2 α β μ) Sum.inl_injective
  have hR1 : mvPolyBound_3 (.inr (.inl 1)) - (1 + mvPolyBound_3 (.inr (.inl 0)) * IsIntegralIsIntegralAlgebraMap ^ E) ∈ subringAux_13 := by
    have h1 := grpOverMemEval_2 den num e E mon m k' hk1Aux (.inr (.inl ()))
    simp only [mvPolyAux_28, map_sub, map_add, map_one, map_mul, map_pow, map_X, map_rename] at h1
    exact h1
  have hR3 : ∀ b j, mvPolyBound_3 (.inr (.inr (.inr (b, j, true)))) - (mvPolyBound_3 (.inr (.inr (.inl b))) *
      grpOver p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p)
        (rename (fun s => (Sum.inl (Sum.inl (e s)) : ArithCarrier_2 α β μ))
            (monomial (mon j) (1 : ResGeo.PFC p))) +
      mvPolyBound_3 (.inr (.inl 2)) * mvPolyBound_3 (.inr (.inr (.inr (b, j, false))))) ∈ subringAux_13 := by
    intro b j
    have h1 := grpOverMemEval_2 den num e E mon m k' hk1Aux (.inr (.inr (b, j)))
    simp only [mvPolyAux_28, map_sub, map_add, map_mul, map_X, map_rename, map_monomial, map_one,
      Function.comp_def] at h1
    exact h1
  have hPMemSubmodDep : ∀ (ω : ArithCarrier_2 α β μ → ℝ) c A,
      A ∈ smDep p (fun _ : α ⊕ β => m + 1) (ResGeo.PFC p) (ω ∘ Sum.inl) c →
      P A ∈ smDep p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p) ω c :=
          fun ω c A hA => hMvPolyEq_40.1 ω c A hA
  have hP1 : ∀ c A, A ∈ smDep p (fun _ : α ⊕ β => m + 1) (ResGeo.PFC p) 1 c →
      P A ∈ smDep p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p) 1 c :=
          fun c A hA => hMvPolyEq_40.1 1 c A hA
  have hMvPolySubfield : ∀ f : MvPolynomial (α ⊕ β) (ResGeo.PFC p),
      P (grpOver p _ (ResGeo.PFC p) f) = grpOver p _ (ResGeo.PFC p) (rename Sum.inl f) := hMvPolyEq_40.2.2.2.1
  have hSubfieldEq_7 : (sm15 p (ResGeo.PFC p) (m + 1) k (rel p (ResGeo.PFC p) (m + 1) den num)).map
      P.toLinearMap ≤ subringAux_13 :=
    (Submodule.map_mono (unfoldSubmodLe hkkImpl _)).trans
        (hMvPolyEq_40.2.2.2.2 (Sum.inl : β → β ⊕ Unit ⊕ μ × μ) _ r k'
      Sum.inl_injective fun l j _ => by rw [toRingHomEqEval den num e E mon (m + 1) l])
  have hMvPolyEq_4 : ∀ (M : Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : α ⊕ β => m + 1))
      (c : ℝ) A,
      A ∈ M * smDep p (fun _ : α ⊕ β => m + 1) (ResGeo.PFC p) 1 c →
        P A ∈ M.map P.toLinearMap * smDep p (fun _ : ArithCarrier_2 α β μ => m + 1)
            (ResGeo.PFC p) 1 c := by
    intro M c A hA
    have h1 := Submodule.mem_map_of_mem (f := P.toLinearMap) hA
    rw [Submodule.map_mul] at h1
    exact mul_le_mul' le_rfl ((Submodule.map_le_iff_le_comap (f := P.toLinearMap)
      (q := smDep p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p) 1 c)).2 fun B hB =>
          hP1 c B hB) h1
  have hDenEq_6 : P (aevalEqInl p (ResGeo.PFC p) (m + 1) (β := β) den) = IsIntegralIsIntegralAlgebraMap := by
    rw [denGrpOver, hMvPolySubfield, rename_rename]
  have hAsIdealIff : P (aevalEqInl_2 p (ResGeo.PFC p) (m + 1) (β := β) u) = mvPolyBound_3 (.inl (.inl u)) := by
    rw [grpOverInl, hMvPolySubfield, rename_X]
  have houseAux_7 : P (grpOver p _ (ResGeo.PFC p) (rename (fun s => Sum.inl (e s)) h)) = CoeffWeightedHomogComponent := by
    rw [hMvPolySubfield, rename_rename]
    rfl
  have hX1 : ∀ l, mvPolyBound_3 l ∈ smDep p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p) 1 1 := fun l => by
    simpa using depMembership_4 (p := p) (K := ResGeo.PFC p) m (1 : ArithCarrier_2 α β μ → ℝ) l
        (by norm_num)
  have hArithCarrier : ∀ l, mvPolyBound_3 l ∈ smDep p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p) τ (τ l) :=
    fun l => depMembership_4 m τ l (inl57 l)
  have hSubfieldEq_4 : (rename (Sum.inl ∘ Sum.inl : α → ArithCarrier_2 α β μ)
      (map (wittVector_25 (ResGeo.PFC p) m) den)).totalDegree ≤ N :=
    (totalDegree_rename_le _ _).trans ((mvPolyLeTotalDegree _ den).trans hden)
  have hSubmodDepEq_5 : IsIntegralIsIntegralAlgebraMap ∈ smDep p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p) 1 N := by
    refine depBound_5 ?_ (grpOverMemSubmodDep_2 m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast hSubfieldEq_4
  have hSubmodDepEq_4 : IsIntegralIsIntegralAlgebraMap ∈ smDep p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p) τ (t * N) := by
    refine depBound_5 ?_ (grpOverMemSubmodDep_2 m _ τ t ht0Aux fun l hl => ?_)
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hSubfieldEq_4) ht0Aux
    · classical
      obtain ⟨l₀, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hl)
      exact hValEqLeMaxRight _
  have hSubmodDepEq_6 : CoeffWeightedHomogComponent ∈ smDep p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p) 1 κ := by
    refine depBound_5 ?_ (grpOverMemSubmodDep_2 m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast (totalDegree_rename_le _ _).trans hhom.totalDegree_le
  have hSubfieldEqBy_4 : aevalEqInl_2 p (ResGeo.PFC p) (m + 1) (β := β) u ∈ smDep p (fun _ : α ⊕ β => m + 1)
      (ResGeo.PFC p) 1 1 := by
    rw [grpOverInl]
    simpa using depMembership_4 (p := p) (K := ResGeo.PFC p) m (1 : α ⊕ β → ℝ) (.inl u)
        (by norm_num)
  have hU0Aux : ∀ f, U 0 f = mvPolyBound_3 (.inr (.inl 1)) := fun _ => pow_one _
  have extAux : ∀ f, U 1 f = mvPolyBound_3 (.inl (.inl u)) ^ a := fun _ => rfl
  have hU2Impl : ∀ f, U 2 f = mvPolyBound_3 (.inr (.inl 2)) ^ G := fun _ => rfl
  have hXMemBound : ∀ Q ∈ 𝒳, P Q ∈ Z 2 := by
    intro Q hQ
    obtain ⟨B, hB, hMon_4⟩ := hloc Q hQ
    have hHahnSeriesEq : Q - aevalEqInl_2 p (ResGeo.PFC p) (m + 1) (β := β) u ^ a * B ∈
        smDep p (fun _ : α ⊕ β => m + 1) (ResGeo.PFC p) 1 (a + k) :=
      sub_mem (depBound_5 (by linarith) (formHkill hQ))
        (depBound_5 (le_of_eq (by ring)) (mulDep (powDep hSubfieldEqBy_4 a) hB))
    have hPY : P (Q - aevalEqInl_2 p (ResGeo.PFC p) (m + 1) (β := β) u ^ a * B) =
        P Q - mvPolyBound_3 (.inl (.inl u)) ^ a * P B := by
      rw [map_sub, map_mul, map_pow, hAsIdealIff]
    have hMulMemDep : IsIntegralIsIntegralAlgebraMap ^ E * P (Q - aevalEqInl_2 p (ResGeo.PFC p) (m + 1) (β := β) u ^ a * B) ∈
        subringAux_13 * smDep p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p) 1 k := by
      have h1 := hMvPolyEq_4 _ k _ hMon_4
      rw [map_mul, map_pow, hDenEq_6] at h1
      exact mul_le_mul' hSubfieldEq_7 le_rfl h1
    have algMap154 : P (Q - aevalEqInl_2 p (ResGeo.PFC p) (m + 1) (β := β) u ^ a * B) ∈ Z 1 := by
      refine xMemArith (j := 0) (depBound_5 (by linarith) (hP1 _ _ hHahnSeriesEq)) ?_ fun f => ?_
      · have h1 := hPMemSubmodDep τ _ _ (qMemDep_13 (ω := τ ∘ Sum.inl) (fun l => hValEqLeMaxRight l) ht0Aux hHahnSeriesEq)
        refine depBound_5 ?_ h1
        nlinarith
      · rw [hU0Aux f]
        exact xMemMul le_sup_left le_rfl
            (yMemSubmod_3 (N := subringAux_13) le_rfl (k := 0)
          (xMemDep_2 le_rfl hR1) (hX1 _) (hP1 _ _ hHahnSeriesEq) hMulMemDep (by linarith) (by linarith)
              (by linarith))
    refine xMemArith (j := 1) (depBound_5 hMon_3 (hP1 _ _ (formHkill hQ)))
      (depBound_5 hSubMemIdeal_2 (hPMemSubmodDep τ _ _ (depAux_149 hQ))) fun f => ?_
    rw [extAux f, show P Q = mvPolyBound_3 (.inl (.inl u)) ^ a * P B + P
        (Q - aevalEqInl_2 p (ResGeo.PFC p) (m + 1) (β := β) u ^ a * B)
      by rw [hPY]; ring]
    refine add_mem ?_ (xMemDep_2 (by linarith) (Submodule.mem_sup_right algMap154))
    exact xMemMul (le_sup_left.trans le_sup_left) (depBound_5 hMon_3)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (hP1 _ _ hB))
  have hV : 𝒳.map P.toLinearMap ≤ Z 2 := Submodule.map_le_iff_le_comap.2 fun Q hQ => hXMemBound Q hQ
  have htop' : IsIntegralIsIntegralAlgebraMap ^ E * CoeffWeightedHomogComponent ^ a' ∈ (Z 2 ⊔ subringAux_13) * smDep p (fun _ : ArithCarrier_2 α β μ => m + 1)
      (ResGeo.PFC p) 1 k := by
    have h1 := hMvPolyEq_4 _ k _ htop
    rw [map_mul, map_pow, map_pow, hDenEq_6, houseAux_7, Submodule.map_sup] at h1
    exact mul_le_mul' (sup_le_sup hV hSubfieldEq_7) le_rfl h1
  set α' := fun j : μ => h.coeff (mon j) with hα'
  have hGrpOverEq_7 : CoeffWeightedHomogComponent = ∑ j, α' j • grpOver p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p)
      (rename (fun s => (Sum.inl (Sum.inl (e s)) : ArithCarrier_2 α β μ))
          (monomial (mon j) (1 : ResGeo.PFC p))) := by
    have h1 := congrArg (fun F => grpOver p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p)
      (rename (fun s => (Sum.inl (Sum.inl (e s)) : ArithCarrier_2 α β μ)) F))
          (hEqCoeff mon hmonAux hsurj hhom)
    simp only [map_sum, map_smul] at h1
    exact h1
  have hInrMembership : ∀ (b : μ) (flag : Bool), ∑ j, α' j • mvPolyBound_3 (.inr (.inr (.inr (b, j, flag)))) ∈
      smDep p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p) 1 1 :=
    fun b flag => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hX1 _)
  have hCardBd13 : (1 : ℝ) ≤ κ + 2 := by linarith
  have hlast : ∀ b : μ, IsIntegralIsIntegralAlgebraMap ^ E * (∑ j, α' j • mvPolyBound_3 (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) ∈
      Z 3 := by
    intro b
    have hrel : ∑ j, α' j • mvPolyBound_3 (.inr (.inr (.inr (b, j, true)))) - (mvPolyBound_3 (.inr (.inr (.inl b))) * CoeffWeightedHomogComponent +
        mvPolyBound_3 (.inr (.inl 2)) * ∑ j, α' j • mvPolyBound_3 (.inr (.inr (.inr (b, j, false))))) ∈ subringAux_13 := by
      rw [hGrpOverEq_7, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_sub]
      exact Submodule.smul_mem _ _ (hR3 b j)
    have hx2 : mvPolyBound_3 (.inr (.inr (.inl b))) * CoeffWeightedHomogComponent ∈ smDep p (fun _ : ArithCarrier_2 α β μ => m + 1)
        (ResGeo.PFC p) 1 (κ + 2) :=
      depBound_5 (by linarith) (mulDep (hX1 _) hSubmodDepEq_6)
    have hz2 : mvPolyBound_3 (.inr (.inl 2)) * ∑ j, α' j • mvPolyBound_3 (.inr (.inr (.inr (b, j, false)))) ∈
        smDep p (fun _ : ArithCarrier_2 α β μ => m + 1) (ResGeo.PFC p) 1 (κ + 2) :=
      depBound_5 (by linarith) (mulDep (hX1 _) (hInrMembership b false))
    have hdiff := powMemDep_3 (M := subringAux_13) (by linarith)
        (depBound_5 (by linarith) (hInrMembership b true))
      (add_mem hx2 hz2) hrel (a' + G)
    refine xMemArith (j := 2) ?_ ?_ fun f => ?_
    · refine depBound_5 ?_ (mulDep (powDep hSubmodDepEq_5 E) (powDep (hInrMembership b true) (a' + G)))
      push_cast
      nlinarith
    · refine depBound_5 ?_ (mulDep (powDep hSubmodDepEq_4 E) (powDep (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (depBound_5 (hsmImpl b j) (hArithCarrier _))) (a' + G)))
      push_cast
      nlinarith
    rw [hU2Impl f, show IsIntegralIsIntegralAlgebraMap ^ E * (∑ j, α' j • mvPolyBound_3 (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) =
      ((∑ j, α' j • mvPolyBound_3 (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) - (mvPolyBound_3
          (.inr (.inr (.inl b))) * CoeffWeightedHomogComponent +
        mvPolyBound_3 (.inr (.inl 2)) * ∑ j, α' j • mvPolyBound_3
                 (.inr (.inr (.inr (b, j, false))))) ^ (a' + G)) * IsIntegralIsIntegralAlgebraMap ^ E +
      IsIntegralIsIntegralAlgebraMap ^ E * (mvPolyBound_3 (.inr (.inr (.inl b))) * CoeffWeightedHomogComponent +
        mvPolyBound_3 (.inr (.inl 2)) * ∑ j, α' j • mvPolyBound_3 (.inr (.inr (.inr (b, j, false))))) ^ (a' + G) by ring]
    refine add_mem (xMemDep (le_sup_right.trans le_sup_left) ?_
        (mulMemDep_2 hdiff (powDep hSubmodDepEq_5 E)))
      ?_
    · push_cast
      nlinarith
    rw [add_pow, Finset.mul_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hinAux : i ≤ a' + G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show ∀ y z : psIdl (ResGeo.PFC p) (fun _ : ArithCarrier_2 α β μ => m + 1),
        IsIntegralIsIntegralAlgebraMap ^ E * (y ^ i * z ^ (a' + G - i) *
      ((a' + G).choose i : psIdl (ResGeo.PFC p) (fun _ : ArithCarrier_2 α β μ => m + 1))) =
        (a' + G).choose i • (IsIntegralIsIntegralAlgebraMap ^ E * (y ^ i * z ^ (a' + G - i))) from fun y z => by
          rw [nsmul_eq_mul]; ring]
    refine nsmul_mem ?_ _
    by_cases hi' : a' ≤ i
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi'
      rw [show ∀ y z : psIdl (ResGeo.PFC p) (fun _ : ArithCarrier_2 α β μ => m + 1),
          IsIntegralIsIntegralAlgebraMap ^ E * ((y * CoeffWeightedHomogComponent) ^ (a' + j) * z ^ (a' + G - (a' + j))) =
        (IsIntegralIsIntegralAlgebraMap ^ E * CoeffWeightedHomogComponent ^ a') * (y ^ (a' + j) * CoeffWeightedHomogComponent ^ j * z ^ (a' + G - (a' + j))) from fun y
                 z => by ring]
      refine xMemDep (sup_le le_sup_right (le_sup_right.trans le_sup_left)) ?_
        (mulMemDep_2 htop' (mulDep (mulDep (powDep (hX1 _) _) (powDep hSubmodDepEq_6 j))
            (powDep hz2 _)))
      have hc : ((a' + G - (a' + j) : ℕ) : ℝ) = G - j := by
        rw [Nat.cast_sub hinAux]
        push_cast
        ring
      rw [hc]
      push_cast
      have hMemFilterEq_4 : (j : ℝ) ≤ G := by exact_mod_cast (show j ≤ G by omega)
      nlinarith
    · push Not at hi'
      obtain ⟨q, hq⟩ : ∃ q, a' + G - i = G + q := ⟨a' + G - i - G, by omega⟩
      rw [hq, show ∀ y z : psIdl (ResGeo.PFC p) (fun _ : ArithCarrier_2 α β μ => m + 1),
        IsIntegralIsIntegralAlgebraMap ^ E * (y ^ i * (mvPolyBound_3 (.inr (.inl 2)) * z) ^ (G + q)) =
          mvPolyBound_3 (.inr (.inl 2)) ^ G * (IsIntegralIsIntegralAlgebraMap ^ E * y ^ i * z ^ G * (mvPolyBound_3 (.inr (.inl 2)) * z) ^ q) from
                   fun y z => by ring]
      refine xMemMul (le_sup_left.trans le_sup_left) (depBound_5 ?_)
        (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _)
          (mulDep (mulDep (mulDep (powDep hSubmodDepEq_5 E) (powDep hx2 i)) (powDep (hInrMembership b false) G))
              (powDep hz2 q)))
      have hPowEqLeMulOfPosRight : (i : ℝ) + G + q = a' + G := by exact_mod_cast (show i + G + q = a' + G by omega)
      nlinarith
  have hPowerSeriesEq_6 : ∀ l, ev (ResGeo.PFC p) (fun _ : ArithCarrier_2 α β μ => m + 1) x (mvPolyBound_3 l) =
      (x l).coeff 0 ^ p ^ m :=
    fun l => by rw [hPowEqLtTwoPowSelf, grpOverEqAeval, eval_X]
  have hp0 : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  by_contra hcon
  rw [WittVector.mul_coeff_zero] at hcon
  have hden0Impl : (eval (fun l => x (.inl (.inl l))) den).coeff 0 ≠ 0 := left_ne_zero_of_mul hcon
  have hdet0 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0).det ≠ 0 := by
    have hdetAux : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0).det =
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det.coeff 0 :=
      (RingHom.map_det (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p))
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true)))))).symm
    rw [hdetAux]
    exact right_ne_zero_of_mul hcon
  have hα0 : α' ≠ 0 := by
    intro h0
    apply listHeightLog
    rw [hEqCoeff mon hmonAux hsurj hhom]
    exact Finset.sum_eq_zero fun j _ => by
      rw [show h.coeff (mon j) = 0 from congrFun h0 j, zero_smul]
  have mulLeAdd : ∃ b, ∑ j, α' j * (x (.inr (.inr (.inr (b, j, true))))).coeff 0 ^ p ^ m ≠ 0 := by
    by_contra hallAux
    push Not at hallAux
    have hMatrixEq_13 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff
        0 ^ p ^ m).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨α', hα0, funext fun b => ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← hallAux b]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have isIntegralAux_184 := RingHom.map_det (iterateFrobenius (ResGeo.PFC p) p m)
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0)
    have h1 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff
        0).det ^ p ^ m = 0 := by
      rw [← iterateFrobenius_def, isIntegralAux_184]
      exact hMatrixEq_13
    exact hdet0 ((pow_eq_zero_iff hp0).1 h1)
  obtain ⟨b, hb⟩ := mulLeAdd
  have htRank := hx' _ (hlast b)
  rw [map_mul, map_pow, map_pow] at htRank
  refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_) htRank
  · rw [hDb, grpOverEqAeval, eval_rename]
    have h2 := pow_ne_zero (p ^ m) hden0Impl
    rw [evalEq_54] at h2
    exact h2
  · rw [map_sum]
    simp only [map_smul, smul_eq_mul, hPowerSeriesEq_6]
    exact hb
end Arithmetic.Variants.BelowCond
end
end
