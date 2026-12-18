import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesAbcConstants2
import Conjectures.Goldbach.AlreadFieldsGeneral.DenominatorBounds
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives3
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives4
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives5
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives6
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectBasics
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectSums
import Conjectures.Goldbach.AlreadFieldsGeneral.LiftsAndGenerators
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry3
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry4
import Conjectures.Goldbach.AlreadFieldsGeneral.PrimeResidueTransfer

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

/- P.M04010 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.MatFld
open MvPolynomial Arithmetic.V.AlgOfSizeQuotOfSizeCond Arithmetic.V.AlgOfSizeQuotOfSizeCond.SubstitutionMon
open CardAbs.PolyMvPolyCond_5 (boundedDegree_6 boundedDegree_3 boundedDegree)
open EffectiveCaseTorsionCond.MvPolyHomogCond_11 (boundedDegreeRename boundedDegree_5)
namespace FiniteOfDegreeEqTotalDegree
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
end FiniteOfDegreeEqTotalDegree
end Arithmetic.V.EffectiveForm.MatFld
end
end
end

/- P.M63391 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond.ExplicitInequalitiesCore.NormAlgebraMapMulSucc
open MvPolynomial NumberField Module Arithmetic.V
open Arithmetic.V.AlgOfSizeQuotOfSizeCond (specialize)
open Arithmetic.V.EffectiveForm (BddDegA)
open Arithmetic.V.EffectiveForm.MatFld.FiniteOfDegreeEqTotalDegree (boundedDegreeMvPoly boundedDegree_21 boundedDegreeDegree)
open Arithmetic.V.EffectiveForm.CardAbs.PolyMvPolyCond_5 (boundedDegree_6 boundedDegree_3 boundedDegree)
open Arithmetic.V.EffectiveForm.EffectiveCaseTorsionCond.MvPolyHomogCond_11 (boundedDegreeRename)
open Arithmetic.V.AlgOfSizeQuotOfSizeCond.SubstitutionMon (renameEq renameEq_5)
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
/-- 清分母后证明秩恒等式。 -/
theorem logEq_28 {F : Type} [Field F] [NumberField F] (w : ℕ) (hw : 1 ≤ w) :
    normFinrank (w : 𝓞 F) = Real.log w := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ finrank ℚ F := by
    rw [show (w : 𝓞 F) = algebraMap ℤ (𝓞 F)
        (w : ℤ) by simp, Algebra.norm_algebraMap, RingOfIntegers.rank]
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  unfold normFinrank Arithmetic.intHt
  rw [hnorm]
  push_cast
  rw [abs_of_nonneg (by positivity), max_eq_right (one_le_pow₀ hw1), Real.log_pow]
  field_simp
/-- 由hx.map推出系数非零。 -/
theorem coeffNeZero_2 {p : ℕ} [Fact p.Prime] {x : WittField p} (hx : IsUnit x) :
    x.coeff 0 ≠ 0 := by
  have h := hx.map WittVector.constantCoeff
  exact h.ne_zero
end Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond.ExplicitInequalitiesCore.NormAlgebraMapMulSucc
end
noncomputable section
namespace Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond.ExplicitInequalitiesCore.RelsMulNonnegIffOfPosRight
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.submoduleMatrix.RationalPointAux modularCard
open Arithmetic.V.AlgOfSizeQuotOfSizeCond (specialize SubmDenCond MvPolyHomogCond_5 finrankFinrankPos)
open Arithmetic.V.EffectiveForm (BddDegA ValH)
open Arithmetic.V.EffectiveForm.MatFld (MvPolyBoundedDegreeCond_2)
open Arithmetic.V.EffectiveForm.MatFld.FiniteOfDegreeEqTotalDegree (DegreeCarrier)
open Arithmetic.VariantsCore.IsCMCondIsAlgebraicCond.BirationalData (monMonomial mvPolyInductionOn denKey)
open Arithmetic.VariantsCore.IsCMCondIsAlgebraicCond.BirationalData.DegreeApplyMon (valueEqZero_122 bGtEq powLeMul evalLeDegree
  detLeCard_3)
open Fintype (card)
open Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond.IdealBirationalCond (mulEqAdd_7 finrankFinrankPosLe)
open Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond.ExplicitInequalitiesCore.NormAlgebraMapMulSucc (mvPolyAux_71 mvPolyEq_36 boundedDegreeDen
  mvPolyInductionOnEq logEq_28 coeffNeZero_2)
/-- 要求系数为零。 -/
def PrimeDenCond_4 (G : ℕ → ℕ) (N n k a a' κ E c₀ : ℕ) : Prop :=
  ∀ Γ : ℕ, ∀ k' ≥ G (N + n + k + a + a' + κ + E + Γ),
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (WittField p)) (num : β → MvPolynomial α (WittField p)) (e : σ → α) (u : α)
    (mon : μ → σ →₀ ℕ)
    (τ : ArithCarrier_2 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N →
        Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
        SubmDenCond p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + Γ) * s ≤ γ 2 → ∀ x : ArithCarrier_2 α β μ → WittField p,
      SubmSubfieldSubfieldCond p n 3 k' x (mvPolyAux_28 den num e E mon) (inrInl_5 u) (arithAllDegreesForm_11 a Γ) τ γ →
      (eval (fun l => x (.inl (.inl l))) den *
          (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0
/-- 要求所需的p存在。 -/
def NumberFieldMvPolyCond_16 (G : ℕ → ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F))
      (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), logFinrank (G (card ι + card κ + n + s + k)) F ≤ ρ * J →
    (∀ l, localHeight (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, localHeight ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (normFinrank (z (u j)) / J)) → M ≠ 0 →
        normFinrank M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittField p), IsUnit (σ M) ∧ k < p ∧
      SubmSubfieldSubfieldCond p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ
/-- 清分母后证明乘积的上界。 -/
theorem addLeMul_8 {c a' Γ s L J r₀ ε W g ι : ℝ} (hJA : 0 < J) (hs : s = (L - r₀ * J + ε) / J)
    (hε : ε ≤ r₀ * J / 2) (hsWCore : s ≤ W) (ha' : 0 ≤ a') (hValueNonneg_44 : 0 ≤ Γ)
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
/-- 用反证法证明MvPolyHomogCond_5。 -/
theorem numberFieldDen (bGt : NumberFieldLogFinrankCond) (cancel : NumberFieldCond_5) {G : ℕ → ℕ} (hG : ValH G)
    (bound : MvPolyBoundedDegreeCond_2 G) (short : CardNumberFieldCond_3 G)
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
    (hLamBd4 : NumberFieldMvPolyCond_16 G (ArithCarrier_2 α β (DegreeCarrier σ κ))
        (β ⊕ Unit ⊕ DegreeCarrier σ κ × DegreeCarrier σ κ)
      n 3 k' ρ')
    (hB1 : 1 ≤ B) (containsSpecialLinearLog : G (card (ArithCarrier_2 α β (DegreeCarrier σ κ)) +
      card (β ⊕ Unit ⊕ DegreeCarrier σ κ × DegreeCarrier σ κ) + n + 3 + k') ≤ B)
    (hρ : 0 < ρ) (algMap148 : ρ ≤ 1) (cardAux_139 : ρ * (2 * g * (G (card (DegreeCarrier σ κ)) + 1)) ≤ 1)
    (relsAux : ρ * G (g * g + g + 4) ≤ ρ') (hLe_82 : ρ ≤ ρ') (hr₀ : r₀ * g = 1) :
    ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
      NumberFieldDenMvPolyMonData den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * normFinrank (z (.inl u)) →
      (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittField p), k < p → IsUnit (s M) →
        aevalEqInl p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
        SubmDenCond p _ n (specialize (s ∘ c) den)
            (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
      MvPolyHomogCond_5 κ (r₀ * J) fun i => z (.inl (e i)) := by
  intro F _ _ J γ' c z τ M hP hγ' hbig hkill
  by_contra hno
  set μ := DegreeCarrier σ κ with hμ
  set cs := G (card μ) with hcs
  set m := card μ with hm
  have hl := finrankFinrankPos F
  obtain ⟨hfE, hSLCore⟩ := bGt F
  have hRels_3 : 1 ≤ cfAux_2 F := hfE ▸ (hSLCore 1).1
  have hMulEqLog : cfAux_2 F ≤ ρ * J := by rw [← hfE]; exact ((hSLCore 1).2.2 B hB1).trans hP.logA
  have hJ0Aux : 0 < J := pos_of_mul_pos_right (by linarith) hρ.le
  have hMulEqMulLeOfLeOneLeft_2 : ρ * J ≤ J := mul_le_of_le_one_left hJ0Aux.le algMap148
  have hMulEq_23 : 1 ≤ ρ * J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hRels_2 : cfAux_2 F ≤ J := by linarith
  have hEqDivIffEq : r₀ = 1 / g := (eq_div_iff (by positivity)).2 hr₀
  have hRels_6 : 0 < r₀ := by rw [hEqDivIffEq]; positivity
  have hTanhEqTanhLtOne : r₀ ≤ 1 := by rw [hEqDivIffEq, div_le_one (by positivity)]; exact_mod_cast hg
  have hUnfoldEq_3 : ∀ x : 𝓞 F, 0 ≤ localHeight x := fun x => (hl.2 x 0).2.2.2.1
  have hz : ∀ l, localHeight (z l) ≤ k * J := fun l =>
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
  have hy : ∀ i, localHeight (y i) ≤ κ * k * J := fun i => by
    have h := evalLeDegree finrankFinrankPos i.1 (fun j => z (.inl (e j))) (B := k * J) fun j => hz _
    rw [i.2, ← mul_assoc] at h
    exact h
  have hrel : ∀ cc : μ → 𝓞 F, (∀ i, localHeight (cc i) ≤ r₀ * J) → ∑ i, cc i * y i = 0 → cc = 0 := by
    intro cc hcc hsum
    by_contra hNeA
    exact hno (monMonomial σ μ κ Subtype.val Subtype.val_injective (fun b => b.2) F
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
  have hInrEqLog_3 : localHeight (w : 𝓞 F) = Real.log w := by
    have h := bGtEq (F := F) finrankFinrankPos w
    rw [h]
    unfold Arithmetic.intHt
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hw1)]
  obtain ⟨t, v, hdetAux, hb⟩ := hC F y w (r₀ * J) (κ * k * J) hMulEq_54 hy (by linarith) hrel
  set mm : μ → μ → 𝓞 F := fun b i => t b * y i + (w : 𝓞 F) * v b i with relsAux_2
  have hmm : ∀ b i, localHeight (mm b i) ≤ Real.log w - r₀ * J + cs * cfAux_2 F := fun b i => by
    linarith [(hb b i).1]
  have hAddEq_22 : ∀ b i, localHeight (mm b i) ≤ (W + cs) * J := fun b i => by
    have h : ((W : ℝ) + cs) * J = W * J + cs * J := by ring
    linarith only [hmm b i, hLogEqLeTrans_2, hcsJ, hMulEq_54, h]
  have htWCore : ∀ b, localHeight (t b) ≤ 2 * W * J := fun b => by linarith [(hb b b).2.1]
  have hvW : ∀ b i, localHeight (v b i) ≤ 2 * W * J := fun b i => by linarith [(hb b i).2.2]
  set D := evalAt c (z ∘ Sum.inl) den with denAux_12
  have hMulEq_62 : (0 : ℝ) ≤ k * J := by positivity
  have hJLeLog : J ≤ (k + 1) * J := by linarith only [hMulEq_62, show ((k : ℝ) + 1) * J = k * J + J by ring]
  have hKLeJ : (1 : ℝ) ≤ (k + 1) * J := hJ1.trans hJLeLog
  have hDle : localHeight D ≤ G g * ((k + 1) * J) :=
    ((bound γ α den g hden).2 F c ((k + 1) * J) hKLeJ
        (fun j => (hP.small j).trans (hMulEqMulLeOfLeOneLeft_2.trans hJLeLog))).2
      (z ∘ Sum.inl) fun l => (hz (.inl l)).trans
          (by linarith only [hJ0Aux, show ((k : ℝ) + 1) * J = k * J + J by ring])
  have hMulEq_58 : (0 : ℝ) ≤ c₀ * k * J := by positivity
  have hXe : ((c₀ : ℝ) * k + 2) * J = c₀ * k * J + 2 * J := by ring
  have hE0 : 2 * cfAux_2 F ≤ (c₀ * k + 2) * J := by linarith only [hRels_2, hMulEq_58, hXe]
  obtain ⟨a0, ha0, hU⟩ := cancel F (D ^ E) ((c₀ * k + 2) * J) (pow_ne_zero E hP.denNeZero) hE0
  set U := 1 + a0 * D ^ E with hUdef
  have hUle : localHeight U ≤ (c₀ * k + 4 + E * (G g * (k + 1))) * J := by
    have h1 := (hl.2 1 (a0 * D ^ E)).2.1
    rw [valueEqZero_122 finrankFinrankPos, max_eq_right (hUnfoldEq_3 _)] at h1
    have h2 := (hl.2 a0 (D ^ E)).1
    have h3 := (powLeMul finrankFinrankPos D E).trans (mul_le_mul_of_nonneg_left hDle (Nat.cast_nonneg E))
    have h4 : ((c₀ : ℝ) * k + 4 + E * (G g * (k + 1))) * J =
        c₀ * k * J + 2 * J + E * (G g * ((k + 1) * J)) + 2 * J := by ring
    linarith only [h1, h2, h3, h4, ha0, hJ1, hXe]
  have hNormFinrankEqBy : (c₀ * k + 1) * J ≤ normFinrank U := by
    have h : ((c₀ : ℝ) * k + 1) * J = c₀ * k * J + J := by ring
    linarith only [hU, hXe, h, hJ1]
  set x : ArithCarrier_2 α β μ → 𝓞 F := Sum.elim z (Sum.elim ![a0, U, (w : 𝓞 F)]
    (Sum.elim t fun q => if q.2.2 then mm q.1 q.2.1 else v q.1 q.2.1)) with hxdef
  have realAux_94 : (W : ℝ) * J ≤ 2 * W * J := by
    have : (0 : ℝ) ≤ W * J := by positivity
    linarith
  have hMulLeMulOfNonnegRightEq_11 := mul_le_mul_of_nonneg_right hK2 hJ0Aux.le
  have hLamEq_2 : ∀ l, localHeight (x (.inr l)) ≤ k' * J := by
    have hMulLeMulOfNonnegRightEq_14 := mul_le_mul_of_nonneg_right hK1 hJ0Aux.le
    have hAddEq_15 : (2 * (W : ℝ) + cs) * J = 2 * W * J + cs * J := by ring
    have hMulEq_47 : (0 : ℝ) ≤ cs * J := by positivity
    rintro (i | b | ⟨b, i, _ | _⟩)
    · fin_cases i
      · show localHeight a0 ≤ k' * J
        have h : ((c₀ : ℝ) * k + 4 + E * (G g * (k + 1))) * J =
            c₀ * k * J + 2 * J + (2 * J + E * (G g * (k + 1)) * J) := by ring
        have : (0 : ℝ) ≤ E * (G g * (k + 1)) * J := by positivity
        linarith only [ha0, hXe, h, hMulLeMulOfNonnegRightEq_14, hJ1, this]
      · exact hUle.trans hMulLeMulOfNonnegRightEq_14
      · show localHeight (w : 𝓞 F) ≤ k' * J
        rw [hInrEqLog_3]
        linarith only [hLogEqLeTrans_2, realAux_94, hMulLeMulOfNonnegRightEq_11, hAddEq_15, hMulEq_47]
    · show localHeight (t b) ≤ k' * J
      linarith only [htWCore b, hMulLeMulOfNonnegRightEq_11, hAddEq_15, hMulEq_47]
    · show localHeight (v b i) ≤ k' * J
      linarith only [hvW b i, hMulLeMulOfNonnegRightEq_11, hAddEq_15, hMulEq_47]
    · show localHeight (mm b i) ≤ k' * J
      have h : ((W : ℝ) + cs) * J = W * J + cs * J := by ring
      linarith only [hAddEq_22 b i, hMulLeMulOfNonnegRightEq_11, hAddEq_15, h, realAux_94]
  set realAux_74 : ArithCarrier_2 α β μ → ℝ := Sum.elim τ fun l => localHeight (x (.inr l)) / J with arithCarrierElim
  have hHsizeEq : ∀ l, localHeight (x l) ≤ realAux_74 l * J ∧ realAux_74 l ≤ k' := by
    rintro (l | l)
    · exact ⟨(hP.size l).1, (hP.size l).2.trans (by exact_mod_cast hkk')⟩
    · exact ⟨(div_mul_cancel₀ _ hJ0Aux.ne').symm.le, (div_le_iff₀ hJ0Aux).2 (hLamEq_2 l)⟩
  set rels : β ⊕ Unit ⊕ μ × μ → MvPolynomial (ArithCarrier_2 α β μ) (𝓞 F) :=
    fun q => specialize c (mvPolyAux_71 den num e E (Subtype.val : μ → σ →₀ ℕ) q) with mvPolyDen_2
  have htRank : ∀ f, eval (z ∘ Sum.inl) (specialize c f) = evalAt c (z ∘ Sum.inl) f := fun f =>
    mvPolyInductionOn γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) f
  have hRelsEq : ∀ q, (rels q).totalDegree ≤ k' ∧ (∀ a, localHeight ((rels q).coeff a) ≤ ρ' * J) ∧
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
  have hRels_4 : ∀ j < 3, arithAllDegreesForm_11 a Γ j ≤ k' ∧ 0 ≤ hZeroGe_2 j ∧
      hZeroGe_2 j + 1 / k' ≤ arithAllDegreesForm_11 a Γ j * (normFinrank (x (inrInl_5 u j)) / J) := by
    intro j hj
    interval_cases j
    · refine ⟨show 1 ≤ k' by omega, show (0 : ℝ) ≤ c₀ * k by positivity, ?_⟩
      show (c₀ * k : ℝ) + 1 / k' ≤ ((1 : ℕ) : ℝ) * (normFinrank U / J)
      rw [Nat.cast_one, one_mul, le_div_iff₀ hJ0Aux]
      have := mul_le_mul_of_nonneg_right (add_le_add_left hinv ((c₀ : ℝ) * k)) hJ0Aux.le
      linarith only [this, hNormFinrankEqBy]
    · refine ⟨hRels, hγ', ?_⟩
      show γ' + 1 / k' ≤ (a : ℝ) * (normFinrank (z (.inl u)) / J)
      rw [← mul_div_assoc, le_div_iff₀ hJ0Aux]
      have := mul_le_mul_of_nonneg_right (add_le_add_left hinv γ') hJ0Aux.le
      linarith only [this, hbig]
    · refine ⟨hRels_5, show (0 : ℝ) ≤ c₀ * k + (a' + Γ) * smA by positivity, ?_⟩
      show (c₀ * k : ℝ) + (a' + Γ) * smA + 1 / k' ≤ (Γ : ℝ) * (normFinrank (w : 𝓞 F) / J)
      rw [logEq_28 w hw1]
      exact addLeMul_8 hJ0Aux logAux_183 hMulEqBy_29 hsmW (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAddEq_29 hr₀ hinv
  have hM0Aux : M * D * (Matrix.of mm).det ≠ 0 := mul_ne_zero (mul_ne_zero hP.modulus.1 hP.denNeZero) hdetAux
  have hMle : normFinrank (M * D * (Matrix.of mm).det) ≤ k' * J := by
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
    ((hSLCore _).2.2 B containsSpecialLinearLog).trans (hP.logA.trans (mul_le_mul_of_nonneg_right hLe_82 hJ0Aux.le))
  obtain ⟨p, hp, σ', hunit, hkp, hDerivationLam⟩ := hLamBd4 F J x rels (inrInl_5 u) (arithAllDegreesForm_11 a Γ) realAux_74 hZeroGe_2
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
end Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond.ExplicitInequalitiesCore.RelsMulNonnegIffOfPosRight
end
end

/- P.M56355 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm.BirationalData
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.submoduleMatrix.RationalPointAux modularCard
open Arithmetic.V.AlgOfSizeQuotOfSizeCond (specialize SubmDenCond MvPolyHomogCond_5 finrankFinrankPos)
open Arithmetic.V.EffectiveForm (BddDegA ValH)
open Arithmetic.V.EffectiveForm.MatFld (MvPolyBoundedDegreeCond_2)
open Arithmetic.V.EffectiveForm.MatFld.FiniteOfDegreeEqTotalDegree (DegreeCarrier)
open Arithmetic.VariantsCore.IsCMCondIsAlgebraicCond.BirationalData (monMonomial mvPolyInductionOn denKey)
open Arithmetic.VariantsCore.IsCMCondIsAlgebraicCond.BirationalData.DegreeApplyMon (valueEqZero_122 bGtEq powLeMul evalLeDegree
  detLeCard_3)
open Fintype (card)
open Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond.IdealBirationalCond (mulEqAdd_7 finrankFinrankPosLe)
open Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond.ExplicitInequalitiesCore.NormAlgebraMapMulSucc (mvPolyAux_71 mvPolyEq_36 boundedDegreeDen
  mvPolyInductionOnEq logEq_28 coeffNeZero_2)
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond.ExplicitInequalitiesCore
  Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond.ExplicitInequalitiesCore.RelsMulNonnegIffOfPosRight
set_option maxHeartbeats 1600000 in
/-- 用反证法证明MvPolyHomogCond_5。 -/
theorem numberFieldDen (bGt : NumberFieldLogFinrankCond) (cancel : NumberFieldCond_5) {G : ℕ → ℕ}
    (hG : ∀ b, b ≤ G b) {B₀ : ℕ}
    (bound : MvPolyBoundedDegreeCond_2 G) (short : CardNumberFieldCond_3 G)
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
    (hLamBd4 : NumberFieldMvPolyCond_16 (fun _ => B₀) (ArithCarrier_2 α β (DegreeCarrier σ κ))
        (β ⊕ Unit ⊕ DegreeCarrier σ κ × DegreeCarrier σ κ)
      n 3 k' ρ')
    (hB1 : 1 ≤ B) (containsSpecialLinearLog : B₀ ≤ B)
    (hρ : 0 < ρ) (algMap148 : ρ ≤ 1) (cardAux_139 : ρ * (2 * g * (G (card (DegreeCarrier σ κ)) + 1)) ≤ 1)
    (relsAux : ρ * G (g * g + g + 4) ≤ ρ') (hLe_82 : ρ ≤ ρ') (hr₀ : r₀ * g = 1) :
    ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
      NumberFieldDenMvPolyMonData den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * normFinrank (z (.inl u)) →
      (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittField p), k < p → IsUnit (s M) →
        aevalEqInl p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
        SubmDenCond p _ n (specialize (s ∘ c) den)
            (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
      MvPolyHomogCond_5 κ (r₀ * J) fun i => z (.inl (e i)) := by
  intro F _ _ J γ' c z τ M hP hγ' hbig hkill
  by_contra hno
  set μ := DegreeCarrier σ κ with hμ
  set cs := G (card μ) with hcs
  set m := card μ with hm
  have hl := finrankFinrankPos F
  obtain ⟨hfE, hSLCore⟩ := bGt F
  have hRels_3 : 1 ≤ cfAux_2 F := hfE ▸ (hSLCore 1).1
  have hMulEqLog : cfAux_2 F ≤ ρ * J := by rw [← hfE]; exact ((hSLCore 1).2.2 B hB1).trans hP.logA
  have hJ0Aux : 0 < J := pos_of_mul_pos_right (by linarith) hρ.le
  have hMulEqMulLeOfLeOneLeft_2 : ρ * J ≤ J := mul_le_of_le_one_left hJ0Aux.le algMap148
  have hMulEq_23 : 1 ≤ ρ * J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hRels_2 : cfAux_2 F ≤ J := by linarith
  have hEqDivIffEq : r₀ = 1 / g := (eq_div_iff (by positivity)).2 hr₀
  have hRels_6 : 0 < r₀ := by rw [hEqDivIffEq]; positivity
  have hTanhEqTanhLtOne : r₀ ≤ 1 := by rw [hEqDivIffEq, div_le_one (by positivity)]; exact_mod_cast hg
  have hUnfoldEq_3 : ∀ x : 𝓞 F, 0 ≤ localHeight x := fun x => (hl.2 x 0).2.2.2.1
  have hz : ∀ l, localHeight (z l) ≤ k * J := fun l =>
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
  have hy : ∀ i, localHeight (y i) ≤ κ * k * J := fun i => by
    have h := evalLeDegree finrankFinrankPos i.1 (fun j => z (.inl (e j))) (B := k * J) fun j => hz _
    rw [i.2, ← mul_assoc] at h
    exact h
  have hrel : ∀ cc : μ → 𝓞 F, (∀ i, localHeight (cc i) ≤ r₀ * J) → ∑ i, cc i * y i = 0 → cc = 0 := by
    intro cc hcc hsum
    by_contra hNeA
    exact hno (monMonomial σ μ κ Subtype.val Subtype.val_injective (fun b => b.2) F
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
  have hInrEqLog_3 : localHeight (w : 𝓞 F) = Real.log w := by
    have h := bGtEq (F := F) finrankFinrankPos w
    rw [h]
    unfold Arithmetic.intHt
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hw1)]
  obtain ⟨t, v, hdetAux, hb⟩ := hC F y w (r₀ * J) (κ * k * J) hMulEq_54 hy (by linarith) hrel
  set mm : μ → μ → 𝓞 F := fun b i => t b * y i + (w : 𝓞 F) * v b i with relsAux_2
  have hmm : ∀ b i, localHeight (mm b i) ≤ Real.log w - r₀ * J + cs * cfAux_2 F := fun b i => by
    linarith [(hb b i).1]
  have hAddEq_22 : ∀ b i, localHeight (mm b i) ≤ (W + cs) * J := fun b i => by
    have h : ((W : ℝ) + cs) * J = W * J + cs * J := by ring
    linarith only [hmm b i, hLogEqLeTrans_2, hcsJ, hMulEq_54, h]
  have htWCore : ∀ b, localHeight (t b) ≤ 2 * W * J := fun b => by linarith [(hb b b).2.1]
  have hvW : ∀ b i, localHeight (v b i) ≤ 2 * W * J := fun b i => by linarith [(hb b i).2.2]
  set D := evalAt c (z ∘ Sum.inl) den with denAux_12
  have hMulEq_62 : (0 : ℝ) ≤ k * J := by positivity
  have hJLeLog : J ≤ (k + 1) * J := by linarith only [hMulEq_62, show ((k : ℝ) + 1) * J = k * J + J by ring]
  have hKLeJ : (1 : ℝ) ≤ (k + 1) * J := hJ1.trans hJLeLog
  have hDle : localHeight D ≤ G g * ((k + 1) * J) :=
    ((bound γ α den g hden).2 F c ((k + 1) * J) hKLeJ
        (fun j => (hP.small j).trans (hMulEqMulLeOfLeOneLeft_2.trans hJLeLog))).2
      (z ∘ Sum.inl) fun l => (hz (.inl l)).trans
          (by linarith only [hJ0Aux, show ((k : ℝ) + 1) * J = k * J + J by ring])
  have hMulEq_58 : (0 : ℝ) ≤ c₀ * k * J := by positivity
  have hXe : ((c₀ : ℝ) * k + 2) * J = c₀ * k * J + 2 * J := by ring
  have hE0 : 2 * cfAux_2 F ≤ (c₀ * k + 2) * J := by linarith only [hRels_2, hMulEq_58, hXe]
  obtain ⟨a0, ha0, hU⟩ := cancel F (D ^ E) ((c₀ * k + 2) * J) (pow_ne_zero E hP.denNeZero) hE0
  set U := 1 + a0 * D ^ E with hUdef
  have hUle : localHeight U ≤ (c₀ * k + 4 + E * (G g * (k + 1))) * J := by
    have h1 := (hl.2 1 (a0 * D ^ E)).2.1
    rw [valueEqZero_122 finrankFinrankPos, max_eq_right (hUnfoldEq_3 _)] at h1
    have h2 := (hl.2 a0 (D ^ E)).1
    have h3 := (powLeMul finrankFinrankPos D E).trans (mul_le_mul_of_nonneg_left hDle (Nat.cast_nonneg E))
    have h4 : ((c₀ : ℝ) * k + 4 + E * (G g * (k + 1))) * J =
        c₀ * k * J + 2 * J + E * (G g * ((k + 1) * J)) + 2 * J := by ring
    linarith only [h1, h2, h3, h4, ha0, hJ1, hXe]
  have hNormFinrankEqBy : (c₀ * k + 1) * J ≤ normFinrank U := by
    have h : ((c₀ : ℝ) * k + 1) * J = c₀ * k * J + J := by ring
    linarith only [hU, hXe, h, hJ1]
  set x : ArithCarrier_2 α β μ → 𝓞 F := Sum.elim z (Sum.elim ![a0, U, (w : 𝓞 F)]
    (Sum.elim t fun q => if q.2.2 then mm q.1 q.2.1 else v q.1 q.2.1)) with hxdef
  have realAux_94 : (W : ℝ) * J ≤ 2 * W * J := by
    have : (0 : ℝ) ≤ W * J := by positivity
    linarith
  have hMulLeMulOfNonnegRightEq_11 := mul_le_mul_of_nonneg_right hK2 hJ0Aux.le
  have hLamEq_2 : ∀ l, localHeight (x (.inr l)) ≤ k' * J := by
    have hMulLeMulOfNonnegRightEq_14 := mul_le_mul_of_nonneg_right hK1 hJ0Aux.le
    have hAddEq_15 : (2 * (W : ℝ) + cs) * J = 2 * W * J + cs * J := by ring
    have hMulEq_47 : (0 : ℝ) ≤ cs * J := by positivity
    rintro (i | b | ⟨b, i, _ | _⟩)
    · fin_cases i
      · show localHeight a0 ≤ k' * J
        have h : ((c₀ : ℝ) * k + 4 + E * (G g * (k + 1))) * J =
            c₀ * k * J + 2 * J + (2 * J + E * (G g * (k + 1)) * J) := by ring
        have : (0 : ℝ) ≤ E * (G g * (k + 1)) * J := by positivity
        linarith only [ha0, hXe, h, hMulLeMulOfNonnegRightEq_14, hJ1, this]
      · exact hUle.trans hMulLeMulOfNonnegRightEq_14
      · show localHeight (w : 𝓞 F) ≤ k' * J
        rw [hInrEqLog_3]
        linarith only [hLogEqLeTrans_2, realAux_94, hMulLeMulOfNonnegRightEq_11, hAddEq_15, hMulEq_47]
    · show localHeight (t b) ≤ k' * J
      linarith only [htWCore b, hMulLeMulOfNonnegRightEq_11, hAddEq_15, hMulEq_47]
    · show localHeight (v b i) ≤ k' * J
      linarith only [hvW b i, hMulLeMulOfNonnegRightEq_11, hAddEq_15, hMulEq_47]
    · show localHeight (mm b i) ≤ k' * J
      have h : ((W : ℝ) + cs) * J = W * J + cs * J := by ring
      linarith only [hAddEq_22 b i, hMulLeMulOfNonnegRightEq_11, hAddEq_15, h, realAux_94]
  set realAux_74 : ArithCarrier_2 α β μ → ℝ := Sum.elim τ fun l => localHeight (x (.inr l)) / J with arithCarrierElim
  have hHsizeEq : ∀ l, localHeight (x l) ≤ realAux_74 l * J ∧ realAux_74 l ≤ k' := by
    rintro (l | l)
    · exact ⟨(hP.size l).1, (hP.size l).2.trans (by exact_mod_cast hkk')⟩
    · exact ⟨(div_mul_cancel₀ _ hJ0Aux.ne').symm.le, (div_le_iff₀ hJ0Aux).2 (hLamEq_2 l)⟩
  set rels : β ⊕ Unit ⊕ μ × μ → MvPolynomial (ArithCarrier_2 α β μ) (𝓞 F) :=
    fun q => specialize c (mvPolyAux_71 den num e E (Subtype.val : μ → σ →₀ ℕ) q) with mvPolyDen_2
  have htRank : ∀ f, eval (z ∘ Sum.inl) (specialize c f) = evalAt c (z ∘ Sum.inl) f := fun f =>
    mvPolyInductionOn γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) f
  have hRelsEq : ∀ q, (rels q).totalDegree ≤ k' ∧ (∀ a, localHeight ((rels q).coeff a) ≤ ρ' * J) ∧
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
  have hRels_4 : ∀ j < 3, arithAllDegreesForm_11 a Γ j ≤ k' ∧ 0 ≤ hZeroGe_2 j ∧
      hZeroGe_2 j + 1 / k' ≤ arithAllDegreesForm_11 a Γ j * (normFinrank (x (inrInl_5 u j)) / J) := by
    intro j hj
    interval_cases j
    · refine ⟨show 1 ≤ k' by omega, show (0 : ℝ) ≤ c₀ * k by positivity, ?_⟩
      show (c₀ * k : ℝ) + 1 / k' ≤ ((1 : ℕ) : ℝ) * (normFinrank U / J)
      rw [Nat.cast_one, one_mul, le_div_iff₀ hJ0Aux]
      have := mul_le_mul_of_nonneg_right (add_le_add_left hinv ((c₀ : ℝ) * k)) hJ0Aux.le
      linarith only [this, hNormFinrankEqBy]
    · refine ⟨hRels, hγ', ?_⟩
      show γ' + 1 / k' ≤ (a : ℝ) * (normFinrank (z (.inl u)) / J)
      rw [← mul_div_assoc, le_div_iff₀ hJ0Aux]
      have := mul_le_mul_of_nonneg_right (add_le_add_left hinv γ') hJ0Aux.le
      linarith only [this, hbig]
    · refine ⟨hRels_5, show (0 : ℝ) ≤ c₀ * k + (a' + Γ) * smA by positivity, ?_⟩
      show (c₀ * k : ℝ) + (a' + Γ) * smA + 1 / k' ≤ (Γ : ℝ) * (normFinrank (w : 𝓞 F) / J)
      rw [logEq_28 w hw1]
      exact addLeMul_8 hJ0Aux logAux_183 hMulEqBy_29 hsmW (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAddEq_29 hr₀ hinv
  have hM0Aux : M * D * (Matrix.of mm).det ≠ 0 := mul_ne_zero (mul_ne_zero hP.modulus.1 hP.denNeZero) hdetAux
  have hMle : normFinrank (M * D * (Matrix.of mm).det) ≤ k' * J := by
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
    ((hSLCore _).2.2 B containsSpecialLinearLog).trans (hP.logA.trans (mul_le_mul_of_nonneg_right hLe_82 hJ0Aux.le))
  obtain ⟨p, hp, σ', hunit, hkp, hDerivationLam⟩ := hLamBd4 F J x rels (inrInl_5 u) (arithAllDegreesForm_11 a Γ) realAux_74 hZeroGe_2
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

/- P.M23048 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam.WittVectorCond
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.TaylorExpansionCore
open Arithmetic.submoduleMatrix.Core (BinGauss)
open APF.ResGeo (PFC)
section CharZeroIntermediateFieldCond
variable {γ ι S S' : Type} [CommRing S] [CommRing S']
/-- 化简后证明φ.comp恒等式。 -/
theorem derivationEq_2 (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (evalAt c x) = evalAt (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evalAt]
  · intro i; cases i <;> simp [evalAt]
/-- 改写后证明evalAt恒等式。 -/
theorem wittVectorEqDerivation (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (evalAt c x f) = evalAt (φ ∘ c) (φ ∘ x) f := by
  rw [← derivationEq_2]; rfl
/-- 化简后证明evalOver恒等式。 -/
theorem elimEq (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (evalOver c x Θ a) = evalOver (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [evalOver, Polynomial.hom_eval₂, derivationEq_2]
/-- 改写后证明AevalCond_2。 -/
theorem mvPolyAeval_2 {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : AevalCond_2 I c) : AevalCond_2 I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]
/-- 改写后证明IsPointAux。 -/
theorem isPoint {Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (φ : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : IsPointAux 𝓜 c T Θ v) :
    IsPointAux 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← wittVectorEqDerivation]; exact h1.map φ, by rw [← elimEq, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← wittVectorEqDerivation, ← elimEq, ← map_mul, h3 f]
/-- 用归纳法证明属于f.totalDegree。 -/
theorem evalMemTotalDegree {R σ : Type} [CommRing R] (V : ℕ → Set R)
    (hmono : ∀ a b, a ≤ b → V a ⊆ V b) (hint : ∀ m : ℤ, (m : R) ∈ V 0)
    (haddAux : ∀ c x y, x ∈ V c → y ∈ V c → x + y ∈ V c)
    (hmul : ∀ c c' x y, x ∈ V c → y ∈ V c' → x * y ∈ V (c + c'))
    (z : σ → R) (hz : ∀ i, z i ∈ V 1) (f : MvPolynomial σ ℤ) :
    eval₂ (Int.castRingHom R) z f ∈ V f.totalDegree := by
  classical
  have honeA : (1 : R) ∈ V 0 := by simpa using hint 1
  have hpowA : ∀ (x : R) (e : ℕ), x ∈ V 1 → x ^ e ∈ V e := by
    intro x e hx
    induction e with
    | zero => simpa using honeA
    | succ e ih => rw [pow_succ]; exact hmul _ _ _ _ ih hx
  have hprodA : ∀ (d : σ →₀ ℕ) (t : Finset σ), ∏ i ∈ t, z i ^ d i ∈ V (∑ i ∈ t, d i) := by
    intro d t
    induction t using Finset.induction_on with
    | empty => simpa using honeA
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact hmul _ _ _ _ (hpowA _ _ (hz i)) ih
  rw [eval₂_eq]
  have hsum : ∀ t : Finset (σ →₀ ℕ), t ⊆ f.support →
      ∑ d ∈ t, (Int.castRingHom R) (f.coeff d) * ∏ i ∈ d.support, z i ^ d i ∈ V f.totalDegree := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simpa using hmono 0 _ (Nat.zero_le _) (by simpa using hint 0)
    | insert d t hd ih =>
      intro ht
      rw [Finset.sum_insert hd]
      refine haddAux _ _ _ ?_ (ih ((Finset.subset_insert _ _).trans ht))
      have h1 := hmul _ _ _ _ (hint (f.coeff d)) (hprodA d d.support)
      refine hmono _ _ ?_ (by simpa using h1)
      exact le_totalDegree (ht (Finset.mem_insert_self d t))
  exact hsum _ subset_rfl
end CharZeroIntermediateFieldCond
section IdxMat
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]
omit [CharP K p] in
/-- 借助单调性证明OfEquivEquivCond。 -/
theorem gcongrAux {y : η → WittVector p S} {c c' : ℕ} {w : WittVector p S}
    (h : UniformlyEncardCond.OfEquivEquivCond p K n y c w) (hc : c ≤ c') : UniformlyEncardCond.OfEquivEquivCond p K n y c' w := by
  intro j hj
  refine UniformlyEncardCond.monotoneAux_3 p K n y ?_ (h j hj)
  have : (c : ℝ) ≤ c' := by exact_mod_cast hc
  gcongr
/-- 化简后证明OfEquivEquivCond。 -/
theorem derivationAux_19 (y : η → WittVector p S) {γ ι : Type} (c : γ → WittVector p S)
    (x : ι → WittVector p S) (hc : ∀ i, UniformlyEncardCond.OfEquivEquivCond p K n y 1 (c i))
    (hx : ∀ i, UniformlyEncardCond.OfEquivEquivCond p K n y 1 (x i)) (f : MvPolynomial (γ ⊕ ι) ℤ) {d : ℕ}
    (hf : f.totalDegree ≤ d) : UniformlyEncardCond.OfEquivEquivCond p K n y d (evalAt c x f) := by
  obtain ⟨-, -, -, -, hint, hWittVector_18, hHmono_16, -⟩ := UniformlyEncardCond.monotoneWittVector p K n η S y
  have h := evalMemTotalDegree (fun e : ℕ => {w | UniformlyEncardCond.OfEquivEquivCond p K n y e w})
    (fun a b hab w hw => gcongrAux hw hab) (fun m => by simpa using hint m)
    (fun e a b ha hb => (hWittVector_18 e a b ha hb).1) (fun e e' a b ha hb => hHmono_16 e e' a b ha hb)
    (Sum.elim c x) (fun i => by cases i <;> simp [hc, hx]) f
  exact gcongrAux h hf
/-- 用归纳法证明OfEquivEquivCond。 -/
theorem sumMembership_25 (y : η → WittVector p S) {ι : Type} (t : Finset ι)
    (f : ι → WittVector p S) {c : ℕ}
    (h : ∀ i ∈ t, UniformlyEncardCond.OfEquivEquivCond p K n y c (f i)) : UniformlyEncardCond.OfEquivEquivCond p K n y c (∑ i ∈ t, f i) := by
  classical
  obtain ⟨-, -, -, -, hint, hWittVector_18, -⟩ := UniformlyEncardCond.monotoneWittVector p K n η S y
  induction t using Finset.induction_on with
  | empty => simpa using gcongrAux (c' := c) (by simpa using hint 0) (Nat.zero_le c)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (hWittVector_18 c _ _ (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).1
/-- 用归纳法证明OfEquivEquivCond。 -/
theorem castOnePowZero (y : η → WittVector p S) {γ ι : Type} (c : γ → WittVector p S)
    (x : ι → WittVector p S) (hc : ∀ i, UniformlyEncardCond.OfEquivEquivCond p K n y 1 (c i))
    (hx : ∀ i, UniformlyEncardCond.OfEquivEquivCond p K n y 1 (x i)) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) {g : ℕ}
    (ha : PolyDegreeBound g a) {Θ : WittVector p S} {e : ℕ} (hΘ : UniformlyEncardCond.OfEquivEquivCond p K n y e Θ) :
    UniformlyEncardCond.OfEquivEquivCond p K n y ((g + g * e : ℕ) : ℝ) (evalOver c x Θ a) := by
  obtain ⟨-, -, -, -, hint, -, hHmono_16, -⟩ := UniformlyEncardCond.monotoneWittVector p K n η S y
  have hpowA : ∀ k : ℕ, UniformlyEncardCond.OfEquivEquivCond p K n y ((e * k : ℕ) : ℝ) (Θ ^ k) := by
    intro k
    induction k with
    | zero =>
      have h := hint 1
      rw [Int.cast_one] at h
      rw [pow_zero, Nat.mul_zero, Nat.cast_zero]
      exact h
    | succ k ih =>
      have h := hHmono_16 _ _ _ _ ih hΘ
      rw [← Nat.mul_succ, ← pow_succ] at h
      exact h
  have h2 : evalOver c x Θ a = ∑ k ∈ Finset.range (a.natDegree + 1),
      evalAt c x (a.coeff k) * Θ ^ k :=
    Polynomial.eval₂_eq_sum_range _ _
  rw [h2]
  refine sumMembership_25 y _ _ fun k hk => ?_
  have hk' : k ≤ g := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans ha.1
  have h3 := hHmono_16 _ _ _ _ (derivationAux_19 y c x hc hx _ (ha.2 k).1) (hpowA k)
  refine gcongrAux h3 ?_
  exact Nat.add_le_add_left (by rw [Nat.mul_comm g e]; exact Nat.mul_le_mul_left e hk') g
omit [CharP K p] in
/-- 改写后证明OfEquivEquivCond。 -/
theorem wittVectorTeichmuller_2 {y : η → WittVector p S} {c : ℕ} {w : WittVector p S}
    (h : UniformlyEncardCond.OfEquivEquivCond p K n y c w) : UniformlyEncardCond.OfEquivEquivCond p K n y c
        (WittVector.teichmuller p (w.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hpos]; exact Submodule.zero_mem _
omit [CharP K p] in
/-- 改写后证明OfEquivEquivCond。 -/
theorem wittVectorAlgebraMap (y : η → WittVector p S) (w : WittVector p K) (c : ℕ) :
    UniformlyEncardCond.OfEquivEquivCond p K n y c (WittVector.map (algebraMap K S) w) := by
  intro j hj
  rw [WittVector.map_coeff]
  refine UniformlyEncardCond.monotoneAux_3 p K n y ?_ (UniformlyEncardCond.algebraMapMemSubm_2 p K n y _)
  positivity
end IdxMat
section Reduction
variable {p : ℕ} {K : Type} [Field K] {n s : ℕ} {S : Type} [CommRing S] [Algebra K S]
/-- 以求和定义isReducedAux。 -/
def isReducedAux (K : Type) [Field K] (n : ℕ) {S : Type} [CommRing S] [Algebra K S] (T : Pt p (Fin s) S)
    (θ : S) (N : ℕ) (r : ℝ) : Set S :=
  {z | ∃ A : Fin N → psIdl K (fun _ : Fin s => n), (∀ j, A j ∈ smDep p _ K 1 r) ∧
    z = ∑ j, ev K _ T (A j) * θ ^ (j : ℕ)}
variable {T : Pt p (Fin s) S} {θ : S} {N : ℕ}
/-- 改写后证明属于smDep。 -/
theorem depMembership_5 [Fact p.Prime] {ι : Type} {dep : ι → ℕ} (k : K) {r : ℝ} (hr : 0 ≤ r) :
    (C k : psIdl K dep) ∈ smDep p dep K 1 r := by
  classical
  refine depIffSupp.2 fun d hd => ?_
  rw [mem_support_iff, coeff_C] at hd
  split_ifs at hd with h
  · subst h
    simpa [idlEqP] using hr
  · exact absurd rfl hd
/-- 由定义得属于isReducedAux。 -/
theorem mulLeMulOfNonnegRightAbsNonneg [Fact p.Prime] {r r' : ℝ} (h : r ≤ r') {z : S} (hz : z ∈ isReducedAux K n T θ N r) :
    z ∈ isReducedAux K n T θ N r' := by
  obtain ⟨A, hA, rfl⟩ := hz
  exact ⟨A, fun j => depIffSupp.2 fun d hd => (depIffSupp.1 (hA j) d hd).trans h, rfl⟩
/-- 化简后证明属于isReducedAux。 -/
theorem isReducedMembership (r : ℝ) : (0 : S) ∈ isReducedAux K n T θ N r :=
  ⟨0, fun _ => Submodule.zero_mem _, by simp⟩
/-- 化简后证明属于isReducedAux。 -/
theorem addMemIsReduced {r : ℝ} {z z' : S} (hz : z ∈ isReducedAux K n T θ N r)
    (hz' : z' ∈ isReducedAux K n T θ N r) :
    z + z' ∈ isReducedAux K n T θ N r := by
  obtain ⟨A, hA, rfl⟩ := hz
  obtain ⟨A', hA', rfl⟩ := hz'
  refine ⟨A + A', fun j => Submodule.add_mem _ (hA j) (hA' j), ?_⟩
  simp [add_mul, Finset.sum_add_distrib]
/-- 化简后证明属于isReducedAux。 -/
theorem isReducedMembership_2 {r : ℝ} (k : K) {z : S} (hz : z ∈ isReducedAux K n T θ N r) :
    k • z ∈ isReducedAux K n T θ N r := by
  obtain ⟨A, hA, rfl⟩ := hz
  refine ⟨k • A, fun j => Submodule.smul_mem _ k (hA j), ?_⟩
  simp [Finset.smul_sum]
/-- 用归纳法证明属于isReducedAux。 -/
theorem sumMemIsReduced {r : ℝ} {ι : Type} (t : Finset ι) (f : ι → S)
    (h : ∀ i ∈ t, f i ∈ isReducedAux K n T θ N r) :
    ∑ i ∈ t, f i ∈ isReducedAux K n T θ N r := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isReducedMembership r
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact addMemIsReduced (h i (Finset.mem_insert_self i t))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
/-- 化简后证明属于isReducedAux。 -/
theorem mulMemIsReduced [Fact p.Prime] {r d : ℝ} {Q : psIdl K (fun _ : Fin s => n)}
    (hQ : Q ∈ smDep p _ K 1 d) {z : S}
    (hz : z ∈ isReducedAux K n T θ N r) :
    ev K _ T Q * z ∈ isReducedAux K n T θ N (d + r) := by
  obtain ⟨A, hA, rfl⟩ := hz
  refine ⟨fun j => Q * A j, fun j => mulDep hQ (hA j), ?_⟩
  simp [Finset.mul_sum, mul_assoc]
/-- 分情形证明属于isReducedAux。 -/
theorem powMemIsReduced_2 [Fact p.Prime] {j : ℕ} (hj : j < N) :
    θ ^ j ∈ isReducedAux K n T θ N 0 := by
  classical
  refine ⟨fun i => if i = ⟨j, hj⟩ then 1 else 0, fun i => ?_, ?_⟩
  · by_cases hi : i = ⟨j, hj⟩
    · simpa [hi] using depMembership_5 (p := p) (dep := fun _ : Fin s => n) (1 : K) le_rfl
    · simp only [hi, ↓reduceIte]; exact Submodule.zero_mem _
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun i _ hi => by simp [hi]) (by simp)]
    simp
/-- 用归纳法证明属于isReducedAux。 -/
theorem powMemIsReduced [Fact p.Prime] {w : ℝ} (hw : 0 ≤ w) (ω : Fin N → psIdl K (fun _ : Fin s => n))
    (hω : ∀ k, ω k ∈ smDep p _ K 1 w) (hθ : θ ^ N = -∑ k : Fin N, ev K _ T (ω k) * θ ^ (k : ℕ))
    (e : ℕ) :
    θ ^ e ∈ isReducedAux K n T θ N (e * w) := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    by_cases he : e < N
    · exact mulLeMulOfNonnegRightAbsNonneg (by positivity) (powMemIsReduced_2 he)
    obtain ⟨m, rfl⟩ : ∃ m, e = N + m := ⟨e - N, by omega⟩
    rw [pow_add, hθ, neg_mul, Finset.sum_mul]
    have hneg : ∀ z : S, z ∈ isReducedAux K n T θ N ((N + m : ℕ) * w) →
        -z ∈ isReducedAux K n T θ N ((N + m : ℕ) * w) := fun z hz => by
      simpa using isReducedMembership_2 (-1 : K) hz
    refine hneg _ (sumMemIsReduced _ _ fun k _ => ?_)
    rw [mul_assoc, ← pow_add]
    have h1 := mulMemIsReduced (hω k) (ih (k + m) (by omega))
    refine mulLeMulOfNonnegRightAbsNonneg ?_ h1
    have hk : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
    push_cast
    nlinarith
/-- 由多项式不等式推出属于isReducedAux。 -/
theorem zMemIsReduced [Fact p.Prime] {g : ℕ} (ω : Fin N → psIdl K (fun _ : Fin s => n))
    (hω : ∀ k, ω k ∈ smDep p _ K 1 (g * ((p : ℝ) / p ^ n)))
    (hθ : θ ^ N = -∑ k : Fin N, ev K _ T (ω k) * θ ^ (k : ℕ)) {r : ℝ} {z : S}
    (hz : z ∈ UniformlyEncardCond.submAux_17 p K n (fun o : Option (Fin s) =>
        o.elim (WittVector.teichmuller p θ) T) r) :
    z ∈ isReducedAux K n T θ N ((g + 1) * r) := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hz
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum]
  refine sumMemIsReduced _ _ fun a ha => ?_
  have hdegAux : idlEqP p 1 a ≤ r := (depIffSupp.1 hQ) a ha
  rw [show monomial a (Q.coeff a) = Q.coeff a • monomial a
      (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul]
  refine isReducedMembership_2 _ ?_
  rcases UniformlyEncardCond.elimEq_13 p K n T θ a with h | ⟨m, b, h, hd⟩
  · rw [h]; exact isReducedMembership _
  have hb : 0 ≤ idlEqP p 1 b := degNonneg (fun _ => zero_le_one) b
  have hmqCore : 0 ≤ (m : ℝ) * ((p : ℝ) / p ^ n) := mul_nonneg (Nat.cast_nonneg m) hq
  have hmonAux : monomial b (1 : K) ∈ smDep p (fun _ : Fin s => n) K 1 (idlEqP p 1 b) :=
      depIffSupp.2 fun a' ha' => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  rw [h, mul_comm (θ ^ m)]
  have h1 := mulMemIsReduced hmonAux (powMemIsReduced (mul_nonneg (Nat.cast_nonneg g) hq) ω hω hθ m)
  refine mulLeMulOfNonnegRightAbsNonneg ?_ h1
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have e1 : (m : ℝ) * (g * ((p : ℝ) / p ^ n)) = g * (m * ((p : ℝ) / p ^ n)) := by ring
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left (show (m : ℝ) * ((p : ℝ) / p ^ n) ≤ r by linarith) hg]
end Reduction
end Arithmetic.V.SubIffFam.WittVectorCond
end
end
end

/- P.M51173 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam.WittVectorCond
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.TaylorExpansionCore
open Arithmetic.submoduleMatrix.Core (BinGauss)
open APF.ResGeo (PFC)
section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
/-- 用归纳法证明幂恒等式。 -/
theorem wittVectorEq_11 (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm
/-- 用归纳法证明系数恒等式。 -/
theorem wittVectorEqCoeff_6 [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]
/-- 用归纳法证明两项为零。 -/
theorem eEqZero [CharP R p] {e u : WittVector p R} (he : e * u = 0)
    (hu : IsUnit (u.coeff 0)) : e = 0 := by
  have key : ∀ j, ∀ i < j, e.coeff i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih i hi
      · have h1 : (e * u).coeff i = e.coeff i * u.coeff 0 ^ p ^ i := by
          rw [WittVector.eq_iterate_verschiebung ih, wittVectorEq_11]
          have h2 :=
            WittVector.iterate_verschiebung_coeff (e.shift i * WittVector.frobenius^[i] u) i 0
          rw [zero_add] at h2
          rw [h2, WittVector.mul_coeff_zero, wittVectorEqCoeff_6, WittVector.shift_coeff,
            (add_zero), ← WittVector.eq_iterate_verschiebung ih]
        rw [he, WittVector.zero_coeff] at h1
        exact ((hu.pow _).mul_left_eq_zero).mp h1.symm
  ext i
  rw [WittVector.zero_coeff]
  exact key (i + 1) i (Nat.lt_succ_self i)
/-- 改写后证明两项恒等式。 -/
theorem bEqA [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
    (ha : g.eval a = 0) (hb : g.eval b = 0) (h0 : a.coeff 0 = b.coeff 0)
    (hu : IsUnit (((Polynomial.derivative g).eval a).coeff 0)) : b = a := by
  obtain ⟨r, hr⟩ := Polynomial.binomExpansion g a (b - a)
  rw [add_sub_cancel, hb, ha] at hr
  have hz : (b - a).coeff 0 = 0 := by
    have := map_sub (WittVector.constantCoeff (p := p) (R := R)) b a
    simp only [WittVector.constantCoeff_apply] at this
    rw [this, h0, sub_self]
  have hm : (b - a) * ((Polynomial.derivative g).eval a + r * (b - a)) = 0 := by
    linear_combination -hr
  refine sub_eq_zero.mp (eEqZero hm ?_)
  rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hz, mul_zero, add_zero]
  exact hu
/-- 由定义得IsUnit。 -/
theorem isUnitAux_8 [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩
end Witt
section Universal
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B)
  (c : γ → WittVector p (PFC p))
/-- 由MvPolynomial构造MvPolySubfieldCarrier。 -/
abbrev MvPolySubfieldCarrier (p s : ℕ) [Fact p.Prime] : Type := MvPolynomial (Fin s × ℕ) (PFC p)
/-- 逐点定义coeffAux_3。 -/
def coeffAux_3 : γ → MvPolySubfieldCarrier p s := fun g => C ((c g).coeff 0)
/-- 逐点定义arithAux_56。 -/
def arithAux_56 (p s : ℕ) [Fact p.Prime] : Fin s → MvPolySubfieldCarrier p s := fun i => X (i, 0)
/-- 由evalAt构造mvPolySubfield_2。 -/
def mvPolySubfield_2 : MvPolySubfieldCarrier p s := evalAt (coeffAux_3 (s := s) c) (arithAux_56 p s) 𝓜.dl
/-- 由Localization.Away构造该量。 -/
abbrev LocalizationAwayCarrier_2 : Type := Localization.Away (mvPolySubfield_2 𝓜 c)
/-- 由W.map构造polynomialLocalization。 -/
def polynomialLocalization : Polynomial (LocalizationAwayCarrier_2 𝓜 c) :=
  𝓜.W.map ((algebraMap (MvPolySubfieldCarrier p s) (LocalizationAwayCarrier_2 𝓜 c)).comp (evalAt (coeffAux_3 c) (arithAux_56 p s)))
/-- 由AdjoinRoot构造AdjoinRootCarrier。 -/
abbrev AdjoinRootCarrier : Type := AdjoinRoot (polynomialLocalization 𝓜 c)
/-- 由AdjoinRoot.of构造adjoinRootAlgebraMap。 -/
def adjoinRootAlgebraMap : MvPolySubfieldCarrier p s →+* AdjoinRootCarrier 𝓜 c :=
  (AdjoinRoot.of (polynomialLocalization 𝓜 c)).comp (algebraMap (MvPolySubfieldCarrier p s) (LocalizationAwayCarrier_2 𝓜 c))
/-- 逐点定义wittVector_31。 -/
def wittVector_31 : γ → WittVector p (AdjoinRootCarrier 𝓜 c) :=
  fun g => WittVector.map (algebraMap (PFC p) (AdjoinRootCarrier 𝓜 c)) (c g)
/-- 逐点定义wittVector_32。 -/
def wittVector_32 : Fin s → WittVector p (AdjoinRootCarrier 𝓜 c) :=
  fun i => WittVector.mk p fun j => adjoinRootAlgebraMap 𝓜 c (X (i, j))
/-- 由定义得adjoinRootAlgebraMap恒等式。 -/
theorem algebraMapEq_60 (k : PFC p) : adjoinRootAlgebraMap 𝓜 c (C k) = algebraMap (PFC p) (AdjoinRootCarrier 𝓜 c) k := rfl
/-- 改写后证明eval₂恒等式。 -/
theorem evalEqEvalDerivation {S : Type} [CommRing S] (μ : LocalizationAwayCarrier_2 𝓜 c →+* S) (x : S) :
    (polynomialLocalization 𝓜 c).eval₂ μ x =
      evalOver ((μ.comp (algebraMap (MvPolySubfieldCarrier p s) (LocalizationAwayCarrier_2 𝓜 c))) ∘ coeffAux_3 c)
        ((μ.comp (algebraMap (MvPolySubfieldCarrier p s) (LocalizationAwayCarrier_2 𝓜 c))) ∘ arithAux_56 p s) x 𝓜.W := by
  unfold polynomialLocalization evalOver
  rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, derivationEq_2]
/-- 改写后证明系数为零。 -/
theorem evalDerivationEqZero :
    evalOver (adjoinRootAlgebraMap 𝓜 c ∘ coeffAux_3 c) (adjoinRootAlgebraMap 𝓜 c ∘ arithAux_56 p s)
      (AdjoinRoot.root (polynomialLocalization 𝓜 c)) 𝓜.W = 0 := by
  have := evalEqEvalDerivation 𝓜 c (AdjoinRoot.of (polynomialLocalization 𝓜 c))
    (AdjoinRoot.root (polynomialLocalization 𝓜 c))
  rw [AdjoinRoot.eval₂_root] at this
  exact this.symm
/-- 由map推出IsUnit。 -/
theorem isUnitAux_12 : IsUnit (adjoinRootAlgebraMap 𝓜 c (mvPolySubfield_2 𝓜 c)) :=
  (IsLocalization.Away.algebraMap_isUnit (mvPolySubfield_2 𝓜 c)).map (AdjoinRoot.of _)
/-- 由mvPolyAeval_2推出AevalCond_2。 -/
theorem aevalCondCoeff {I : Ideal (MvPolynomial γ ℤ)} (hc : AevalCond_2 I c) :
    AevalCond_2 I (adjoinRootAlgebraMap 𝓜 c ∘ coeffAux_3 c) :=
  mvPolyAeval_2 ((adjoinRootAlgebraMap 𝓜 c).comp (C.comp WittVector.constantCoeff)) hc
/-- 改写后证明IsUnit。 -/
theorem isUnitEvalDerivation {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalCondIsUnitCond 𝓜 I)
    (hc : AevalCond_2 I c) :
    IsUnit (evalOver (adjoinRootAlgebraMap 𝓜 c ∘ coeffAux_3 c) (adjoinRootAlgebraMap 𝓜 c ∘ arithAux_56 p s)
      (AdjoinRoot.root (polynomialLocalization 𝓜 c)) (Polynomial.derivative 𝓜.W)) := by
  have hd : IsUnit (evalAt (adjoinRootAlgebraMap 𝓜 c ∘ coeffAux_3 c) (adjoinRootAlgebraMap 𝓜 c ∘ arithAux_56 p s) 𝓜.dl) := by
    rw [← wittVectorEqDerivation]; exact isUnitAux_12 𝓜 c
  exact (hM _ _ _ _ (fun f => ↑hd.unit⁻¹ * evalOver (adjoinRootAlgebraMap 𝓜 c ∘ coeffAux_3 c)
    (adjoinRootAlgebraMap 𝓜 c ∘ arithAux_56 p s) (AdjoinRoot.root _) (𝓜.el f)) (aevalCondCoeff 𝓜 c hc) hd
    (evalDerivationEqZero 𝓜 c) (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1
/-- 由f.injective推出CharP。 -/
theorem charPAux {A : Type} [CommRing A] [Nontrivial A] (f : PFC p →+* A) :
    CharP A p :=
  charP_of_injective_ringHom f.injective p
/-- 逐点验证constantCoeff恒等式。 -/
theorem wittVectorEqCoeff_10 :
    WittVector.constantCoeff ∘ wittVector_31 𝓜 c = adjoinRootAlgebraMap 𝓜 c ∘ coeffAux_3 c := by
  funext g; simp [wittVector_31, coeffAux_3, WittVector.map_coeff, algebraMapEq_60]
/-- 逐点验证constantCoeff恒等式。 -/
theorem wittVectorEq_21 :
    WittVector.constantCoeff ∘ wittVector_32 𝓜 c = adjoinRootAlgebraMap 𝓜 c ∘ arithAux_56 p s := by
  funext i; simp [wittVector_32, arithAux_56]
/-- 由整数约束推出所需的Θ存在。 -/
theorem wittVectorEqAdjoinRoot {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalCondIsUnitCond 𝓜 I)
    (hc : AevalCond_2 I c) [Nontrivial (AdjoinRootCarrier 𝓜 c)] :
    ∃ (Θ : WittVector p (AdjoinRootCarrier 𝓜 c)) (v : Φ → WittVector p (AdjoinRootCarrier 𝓜 c)),
      Θ.coeff 0 = AdjoinRoot.root (polynomialLocalization 𝓜 c) ∧
      IsPointAux 𝓜 (wittVector_31 𝓜 c) (wittVector_32 𝓜 c) Θ v := by
  have : CharP (AdjoinRootCarrier 𝓜 c) p := charPAux ((adjoinRootAlgebraMap 𝓜 c).comp C)
  have oneLeExpExp : ∀ (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (θ : WittVector p (AdjoinRootCarrier 𝓜 c)),
      (evalOver (wittVector_31 𝓜 c) (wittVector_32 𝓜 c) θ a).coeff 0 =
        evalOver (adjoinRootAlgebraMap 𝓜 c ∘ coeffAux_3 c) (adjoinRootAlgebraMap 𝓜 c ∘ arithAux_56 p s) (θ.coeff 0) a := by
    intro a θ
    have := elimEq WittVector.constantCoeff (wittVector_31 𝓜 c) (wittVector_32 𝓜 c) θ a
    rw [wittVectorEqCoeff_10, wittVectorEq_21] at this
    exact this
  have hat : ∀ f : MvPolynomial (γ ⊕ Fin s) ℤ,
      (evalAt (wittVector_31 𝓜 c) (wittVector_32 𝓜 c) f).coeff 0 =
        evalAt (adjoinRootAlgebraMap 𝓜 c ∘ coeffAux_3 c) (adjoinRootAlgebraMap 𝓜 c ∘ arithAux_56 p s) f := by
    intro f
    have := wittVectorEqDerivation WittVector.constantCoeff (wittVector_31 𝓜 c) (wittVector_32 𝓜 c) f
    rw [wittVectorEqCoeff_10, wittVectorEq_21] at this
    exact this
  obtain ⟨Θ, hΘ, hFrameEq_4⟩ := TaylorExpansionCore.PolyMonicCond_2.natDegreeAux p (AdjoinRootCarrier 𝓜 c) 1
    (𝓜.W.map (evalAt (wittVector_31 𝓜 c) (wittVector_32 𝓜 c)))
    (WittVector.teichmuller p (AdjoinRoot.root (polynomialLocalization 𝓜 c))) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      have h := oneLeExpExp 𝓜.W (WittVector.teichmuller p (AdjoinRoot.root (polynomialLocalization 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero, evalDerivationEqZero] at h
      exact h)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h := oneLeExpExp (Polynomial.derivative 𝓜.W)
        (WittVector.teichmuller p (AdjoinRoot.root (polynomialLocalization 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero] at h
      exact (congrArg IsUnit h).mpr (isUnitEvalDerivation 𝓜 c hM hc))
  have hdl : IsUnit (evalAt (wittVector_31 𝓜 c) (wittVector_32 𝓜 c) 𝓜.dl) := by
    apply isUnitAux_8
    rw [hat, ← wittVectorEqDerivation]
    exact isUnitAux_12 𝓜 c
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * evalOver (wittVector_31 𝓜 c) (wittVector_32 𝓜 c) Θ (𝓜.el f),
    (hFrameEq_4 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
/-- 逐点验证所需的φ存在。 -/
theorem hwEqZero {S : Type} [CommRing S] [Algebra (PFC p) S]
    {T : Fin s → WittVector p S}
    {Θ : WittVector p S} {v : Φ → WittVector p S}
    (hptAux : IsPointAux 𝓜 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T Θ v) :
    ∃ φ : AdjoinRootCarrier 𝓜 c →+* S,
      (∀ q, φ (adjoinRootAlgebraMap 𝓜 c q) = eval₂ (algebraMap (PFC p) S) (fun ijA => (T ijA.1).coeff ijA.2) q) ∧
        φ (AdjoinRoot.root (polynomialLocalization 𝓜 c)) = Θ.coeff 0 := by
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (PFC p) S) (c g)
  let β₀ : MvPolySubfieldCarrier p s →+* S := eval₂Hom (algebraMap (PFC p) S) fun ijA => (T ijA.1).coeff ijA.2
  have integerAux_18 : β₀ ∘ coeffAux_3 c = WittVector.constantCoeff ∘ cS := by
    funext g; simp [β₀, coeffAux_3, cS, WittVector.map_coeff]
  have hCStrictBound : β₀ ∘ arithAux_56 p s = WittVector.constantCoeff ∘ T := by
    funext i; simp [β₀, arithAux_56]
  have hSqrtBound_3 : IsUnit (β₀ (mvPolySubfield_2 𝓜 c)) := by
    rw [mvPolySubfield_2, wittVectorEqDerivation, integerAux_18, hCStrictBound, ← wittVectorEqDerivation]
    exact hptAux.1.map _
  let μ : LocalizationAwayCarrier_2 𝓜 c →+* S := IsLocalization.Away.lift (mvPolySubfield_2 𝓜 c) hSqrtBound_3
  have hμ : μ.comp (algebraMap (MvPolySubfieldCarrier p s) (LocalizationAwayCarrier_2 𝓜 c)) = β₀ :=
    IsLocalization.Away.lift_comp _ hSqrtBound_3
  have oneLeExpExp : (polynomialLocalization 𝓜 c).eval₂ μ (Θ.coeff 0) = 0 := by
    rw [evalEqEvalDerivation, hμ, integerAux_18, hCStrictBound]
    have := elimEq WittVector.constantCoeff cS T Θ 𝓜.W
    rw [hptAux.2.1, map_zero] at this
    exact this.symm
  refine ⟨AdjoinRoot.lift μ (Θ.coeff 0) oneLeExpExp, fun q => ?_, AdjoinRoot.lift_root oneLeExpExp⟩
  simp only [adjoinRootAlgebraMap, RingHom.comp_apply, AdjoinRoot.lift_of]
  exact RingHom.congr_fun hμ q
end Universal
/-- 用外延性验证ev恒等式。 -/
theorem aevalEq_11 {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra (PFC p) S] [CommRing S']
    [Algebra (PFC p) S'] {dep : ι → ℕ} (φ : S →+* S')
    (hf : ∀ k, φ (algebraMap (PFC p) S k) = algebraMap (PFC p) S' k) (z : Pt p ι S)
    (Q : psIdl (PFC p) dep) :
    ev (PFC p) dep (fun l => WittVector.map φ (z l)) Q = φ (ev (PFC p) dep z Q) := by
  simp only [ev, MvPolynomial.aeval_def, WittVector.map_coeff]
  rw [MvPolynomial.hom_eval₂]
  congr 1
  ext k
  exact (hf k).symm
end Arithmetic.V.SubIffFam.WittVectorCond
end
end
end

/- P.M51369 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.TaylorExpansionCore
  Arithmetic.V.SubIffFam.WittVectorCond
open Arithmetic.submoduleMatrix.Core (BinGauss)
open APF.ResGeo (PFC)
/-- 改写后证明属于smDep。 -/
private theorem derivationMemSubmDep {p : ℕ} [Fact p.Prime] {γ : Type} {s n : ℕ} (hn : 0 < n)
    (c₀ : γ → PFC p)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    evalAt (fun g => (C (c₀ g) : psIdl (PFC p) fun _ : Fin s => n)) (fun l => X ⟨(l, 0), hn⟩) f ∈
      smDep p _ (PFC p) 1 (f.totalDegree * ((p : ℝ) / p ^ n)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  refine evalMemTotalDegree
    (fun e : ℕ => {Q | Q ∈ smDep p (fun _ : Fin s => n) (PFC p) 1 (e * ((p : ℝ) / p ^ n))})
    (fun a b hab Q hQ => depIffSupp.2 fun d hd => (depIffSupp.1 hQ d hd).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hq)) (fun m => ?_)
    (fun e Q Q' hQ hQ' =>
      Submodule.add_mem (smDep p (fun _ : Fin s => n) (PFC p) 1 (e * ((p : ℝ) / p ^ n))) hQ hQ')
    (fun e e' Q Q' hQ hQ' => ?_) _ (fun i => ?_) f
  · change (m : psIdl (PFC p) fun _ : Fin s => n) ∈ smDep p _ (PFC p) 1 (((0 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rw [Nat.cast_zero, zero_mul, ← map_intCast (C : PFC p →+* psIdl (PFC p) fun _ : Fin s => n) m]
    exact depMembership_5 _ le_rfl
  · have h := mulDep hQ hQ'
    change Q * Q' ∈ smDep p _ (PFC p) 1 (((e + e' : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rwa [Nat.cast_add, add_mul]
  · cases i with
    | inl g => exact depMembership_5 _ (by positivity)
    | inr l =>
      change (X ⟨(l, 0), hn⟩ : psIdl (PFC p) fun _ : Fin s => n) ∈ smDep p _ (PFC p) 1
          (((1 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
      have h := UniformlyEncardCond.depMembership_6 p (PFC p) n (η := Fin s) ⟨(l, 0), hn⟩
      simpa [natBd] using h
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_120 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : (b + 1) ^ 5 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithAux
  calc (b + 1) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by norm_num : 5 ≤ 10 ^ 2).trans
          (Nat.pow_le_pow_left (by omega) 2))
/-- 用归纳法证明幂的上界。 -/
private theorem bLePow {G : ℕ → ℕ} (hG : ∀ b, b ≤ G b) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG _)
/-- 由整数约束推出乘积的上界。 -/
private theorem addBound_234 {a : ℕ} {G G' : ℕ → ℕ} (hS : MatIsSymmCases a G G') (g c₁ c₂ : ℕ)
    (h₁ : c₁ ≤ G (g + (2 * g + 1))) (h₂ : c₂ ≤ G (1 + g)) :
    (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G' g := by
  have hf := powBoundAux_120 hS.1
  have hmono := hS.1.1
  have hidAux : ∀ b, b ≤ G b := by
    intro b
    have dep131 : (b + 1) ^ 1 ≤ (b + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos b) (by norm_num)
    have := hf b
    rw [pow_one] at dep131
    omega
  set X := G (g + (2 * g + 1)) with hX
  have hSmSF2 : g ≤ X := le_trans (by omega) (hidAux (g + (2 * g + 1)))
  have hZModEqLinearCombination : c₂ ≤ X := h₂.trans (hmono (by omega))
  have aevalEqEvalEval : (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ (X + 1) ^ 5 := by
    have e : (X + 1) ^ 3 = (X + (X + X * X)) * X + (X * X + 3 * X + 1) := by ring
    calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g))
        ≤ (X + 1) * ((X + 1) * ((X + (X + X * X)) * X)) := by gcongr
      _ ≤ (X + 1) * ((X + 1) * (X + 1) ^ 3) := by rw [e]; gcongr; exact Nat.le_add_right _ _
      _ = (X + 1) ^ 5 := by ring
  have h3 : g + (2 * g + 1) ≤ G g := by
    have memComplSingletonIff_5 : (g + 1) ^ 2 ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num)
    have : g + (2 * g + 1) ≤ (g + 1) ^ 2 := by
      have e : (g + 1) ^ 2 = g * g + 2 * g + 1 := by ring
      have := Nat.le_mul_self g
      omega
    exact this.trans (memComplSingletonIff_5.trans (hf g))
  calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G X := aevalEqEvalEval.trans (hf X)
    _ ≤ G (G (G g)) := hmono (hmono h3)
    _ = G^[3] g := rfl
    _ ≤ G^[6] (G^[3] g) := bLePow hidAux 6 _
    _ = G^[9] g := (Function.iterate_add_apply G 6 3 g).symm
    _ ≤ G' g := hS.2 g
/-- 分情形证明WittVectorCond。 -/
theorem cardUnit : WittVectorCond := by
  intro a G G' hS hR γ Φ _ _ s 𝓜 I n g hV hn hna
  obtain ⟨hM, hAnalyticAtLeMax, hB⟩ := hV
  have hg1 : 1 ≤ g := by
    have := hB.1
    simp only [Fintype.card_unit] at this
    omega
  have hHTy_2 := hB.2.1
  have hBMemW := hB.2.2.1
  have hHTy := hB.2.2.2.1
  obtain ⟨c₁, hc₁, hR₁⟩ := hR g (2 * g + 1) n hna
  obtain ⟨c₂, hc₂, hR₂⟩ := hR 1 g n hna
  have hbound := addBound_234 hS g c₁ c₂ hc₁ hc₂
  refine ⟨(c₂ + (g + g * c₁)) * g, le_trans ?_ hbound, fun p _ c hc P hP => ?_⟩
  · exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)))
  classical
  obtain ⟨a₀, subringAux_504, b₀, e₀, hAnalyticAtUniv⟩ := hAnalyticAtLeMax
  by_cases hU : Nontrivial (AdjoinRootCarrier 𝓜 c)
  swap
  · refine ⟨0, fun _ => Submodule.zero_mem _, fun S _ _ T Θ v hptAux => ?_⟩
    rcases subsingleton_or_nontrivial S with hS' | hS'
    · exact Subsingleton.elim _ _
    obtain ⟨φ, -, -⟩ := hwEqZero 𝓜 c hptAux
    exact absurd φ.domain_nontrivial hU
  obtain ⟨wittVector_122, elimInr_9, hFrameEq_4, hElimInr⟩ := wittVectorEqAdjoinRoot 𝓜 c hM hc
  set hEvalEq_19 := wittVector_32 𝓜 c with hTU
  set cUA := wittVector_31 𝓜 c with hcU
  set realAux_3 := AdjoinRoot.root (polynomialLocalization 𝓜 c) with hθ₀
  set D := evalAt cUA hEvalEq_19 𝓜.dl with denAux_12
  have hD : IsUnit D := hElimInr.1
  have hD0 : IsUnit (D.coeff 0) := by
    simpa [WittVector.constantCoeff_apply] using hD.map
        (WittVector.constantCoeff (p := p) (R := AdjoinRootCarrier 𝓜 c))
  set u : AdjoinRootCarrier 𝓜 c := ↑hD0.unit⁻¹ with hudef
  have hCoeffEqMulValInv : D.coeff 0 * u = 1 := hD0.mul_val_inv
  set x : Option (Fin s) → WittVector p (AdjoinRootCarrier 𝓜 c) :=
      fun o => o.elim (WittVector.teichmuller p realAux_3) hEvalEq_19 with hx
  set y : Option (Option (Fin s)) → WittVector p (AdjoinRootCarrier 𝓜 c) :=
      fun o => o.elim (WittVector.teichmuller p u) x with hy
  obtain ⟨-, -, -, -, hint, hWittVector_18, hHmono_16, hsub⟩ := UniformlyEncardCond.monotoneWittVector p (PFC p) n _ (AdjoinRootCarrier 𝓜 c) y
  have hTy' : ∀ l, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y 1 (hEvalEq_19 l) := fun l =>
    UniformlyEncardCond.oneMulDepMembership p (PFC p) n y (some (some l))
  have hSubfieldEq_18 : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y 1 (WittVector.teichmuller p realAux_3) :=
    UniformlyEncardCond.oneMulDepMembership p (PFC p) n y (some none)
  have hSubfieldEq_14 : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y 1 (WittVector.teichmuller p u) :=
    UniformlyEncardCond.oneMulDepMembership p (PFC p) n y none
  have hAevalEqAlgebraMap_6 : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p realAux_3) := by
    rw [Nat.cast_one]; exact hSubfieldEq_18
  have huy : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p u) := by
    rw [Nat.cast_one]; exact hSubfieldEq_14
  have hcyAux : ∀ i, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y 1 (cUA i) := fun i => by
    have h := wittVectorAlgebraMap (n := n) y (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have hEvalGtInl : ∀ l, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n x 1 (hEvalEq_19 l) := fun l =>
    UniformlyEncardCond.oneMulDepMembership p (PFC p) n x (some l)
  have hcx : ∀ i, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n x 1 (cUA i) := fun i => by
    have h := wittVectorAlgebraMap (n := n) x (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have hSubfieldEq_6 : ∀ m : ℤ, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y g (m : WittVector p (AdjoinRootCarrier 𝓜 c)) := fun m =>
    gcongrAux (c := 0) (by simpa using hint m) (Nat.zero_le g)
  set addCasesSym := 𝓜.W.map (evalAt cUA hEvalEq_19) with maximalIdealValuation_2
  have hNatDegreeEq : addCasesSym.natDegree ≤ g := Polynomial.natDegree_map_le.trans hBMemW.1
  have hSubfieldEq_16 : ∀ k, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y ((2 * g + 1 : ℕ) : ℝ) (addCasesSym.coeff k) := fun k => by
    rw [maximalIdealValuation_2, Polynomial.coeff_map]
    exact gcongrAux (derivationAux_19 y cUA hEvalEq_19 hcyAux hTy' _ (hBMemW.2 k).1) (by omega)
  have hEvalEqPoly_2 : addCasesSym.eval wittVector_122 = 0 := by rw [maximalIdealValuation_2, Polynomial.eval_map]; exact hElimInr.2.1
  have hsatAux : AevalCond_2 I cUA := mvPolyAeval_2 (WittVector.map (algebraMap (PFC p) (AdjoinRootCarrier 𝓜 c))) hc
  obtain ⟨-, -, hMatrixMembership⟩ := hAnalyticAtUniv (WittVector p (AdjoinRootCarrier 𝓜 c)) cUA hEvalEq_19 wittVector_122 elimInr_9 hsatAux hElimInr.1 hElimInr.2.1 hElimInr.2.2
  have hElimInrEq : (elimInr_9 e₀).coeff 0 * ((Polynomial.derivative addCasesSym).eval wittVector_122).coeff 0 = 1 := by
    rw [maximalIdealValuation_2, Polynomial.derivative_map, Polynomial.eval_map, ← WittVector.mul_coeff_zero]
    change (elimInr_9 e₀ * evalOver cUA hEvalEq_19 wittVector_122 (Polynomial.derivative 𝓜.W)).coeff 0 = 1
    rw [hMatrixMembership, WittVector.one_coeff_zero]
  have hlev : ∀ a' : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ),
      (evalOver cUA hEvalEq_19 wittVector_122 a').coeff 0 = (evalOver cUA hEvalEq_19
          (WittVector.teichmuller p realAux_3) a').coeff 0 := by
    intro a'
    have e1 := elimEq WittVector.constantCoeff cUA hEvalEq_19 wittVector_122 a'
    have e2 := elimEq WittVector.constantCoeff cUA hEvalEq_19 (WittVector.teichmuller p realAux_3) a'
    simp only [WittVector.constantCoeff_apply] at e1 e2
    rw [e1, e2, hFrameEq_4, WittVector.teichmuller_coeff_zero]
  have hElimInrEq_2 : (elimInr_9 e₀).coeff 0 =
      u * (evalOver cUA hEvalEq_19 (WittVector.teichmuller p realAux_3) (𝓜.el e₀)).coeff 0 := by
    rw [← hlev, ← hElimInr.2.2 e₀, WittVector.mul_coeff_zero, ← mul_assoc, mul_comm u, hCoeffEqMulValInv, one_mul]
  have hWittVectorEq_3 : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y ((2 * g + 1 : ℕ) : ℝ)
      (WittVector.teichmuller p ((elimInr_9 e₀).coeff 0)) := by
    rw [hElimInrEq_2, map_mul]
    have hz := wittVectorTeichmuller_2 (castOnePowZero y cUA hEvalEq_19 hcyAux hTy' (𝓜.el e₀) (hHTy e₀) hAevalEqAlgebraMap_6)
    exact gcongrAux (hHmono_16 _ _ _ _ huy hz) (by omega)
  have hSubfieldEq_9 : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y c₁ wittVector_122 :=
    hR₁ p (PFC p) _ (AdjoinRootCarrier 𝓜 c) y addCasesSym wittVector_122 ((elimInr_9 e₀).coeff 0) hNatDegreeEq hSubfieldEq_16 hEvalEqPoly_2 hElimInrEq
      (by rw [hFrameEq_4]; exact gcongrAux hAevalEqAlgebraMap_6 (by omega)) hWittVectorEq_3
  set hMvPolySpecialises : WittVector p (AdjoinRootCarrier 𝓜 c) := ↑hD.unit⁻¹ with hHahnSeriesEq_2
  have hDD : D * hMvPolySpecialises = 1 := hD.mul_val_inv
  have hCoeffEq_29 : hMvPolySpecialises.coeff 0 = u := by
    apply hD0.mul_left_cancel
    rw [hCoeffEqMulValInv, ← WittVector.mul_coeff_zero, hDD, WittVector.one_coeff_zero]
  set q : Polynomial (WittVector p (AdjoinRootCarrier 𝓜 c)) := Polynomial.C D * Polynomial.X - 1 with hq
  have hPolyIntegral : q.natDegree ≤ 1 := by rw [hq]; compute_degree
  have hCoeffEqMvPoly : ∀ k, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y g (q.coeff k) := by
    intro k
    have hDy : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y g D := derivationAux_19 y cUA hEvalEq_19 hcyAux hTy' _ hHTy_2.1
    rw [hq, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one, sub_eq_add_neg]
    have hA' : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y g (if k = 1 then D else 0) := by
      split_ifs
      · exact hDy
      · simpa using hSubfieldEq_6 0
    have hB' : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y g (if k = 0 then 1 else 0) := by
      split_ifs
      · simpa using hSubfieldEq_6 1
      · simpa using hSubfieldEq_6 0
    exact (hWittVector_18 g _ _ hA' (hWittVector_18 g _ _ hB' hB').2).1
  have hEvalEqMvPoly : q.eval hMvPolySpecialises = 0 := by simp [hq, hDD]
  have hPolyEq_21 : u * ((Polynomial.derivative q).eval hMvPolySpecialises).coeff 0 = 1 := by
    simp [hq, mul_comm u, hCoeffEqMulValInv]
  have hSubfieldEq_15 : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y c₂ hMvPolySpecialises :=
    hR₂ p (PFC p) _ (AdjoinRootCarrier 𝓜 c) y q hMvPolySpecialises u hPolyIntegral hCoeffEqMvPoly hEvalEqMvPoly hPolyEq_21
      (by rw [hCoeffEq_29]; exact gcongrAux huy hg1) (gcongrAux huy hg1)
  have hvy : ∀ f, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y (c₂ + (g + g * c₁) : ℕ) (elimInr_9 f) := by
    intro f
    have e : elimInr_9 f = hMvPolySpecialises * evalOver cUA hEvalEq_19 wittVector_122 (𝓜.el f) := by
      rw [← hElimInr.2.2 f, ← mul_assoc, mul_comm hMvPolySpecialises, hDD, one_mul]
    rw [e]
    exact hHmono_16 _ _ _ _ hSubfieldEq_15 (castOnePowZero y cUA hEvalEq_19 hcyAux hTy' (𝓜.el f) (hHTy f) hSubfieldEq_9)
  have hAlgebraicNumbersDivisibility : ev (PFC p) _ elimInr_9 P ∈ UniformlyEncardCond.submAux_17 p (PFC p) n y (((c₂ + (g + g * c₁)) * g : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact hsub Φ elimInr_9 _ g hvy ⟨P, hP, rfl⟩
  have hDx : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n x g (WittVector.teichmuller p (D.coeff 0)) :=
    wittVectorTeichmuller_2 (derivationAux_19 x cUA hEvalEq_19 hcx hEvalGtInl _ hHTy_2.1)
  have hclAux := UniformlyEncardCond.submMemMap p (PFC p) n (Option (Fin s)) (AdjoinRootCarrier 𝓜 c) x (D.coeff 0) u g
    ((c₂ + (g + g * c₁)) * g) hn hCoeffEqMulValInv hDx _ hAlgebraicNumbersDivisibility
  set ω : Fin 𝓜.W.natDegree → psIdl (PFC p) (fun _ : Fin s => n) := fun k =>
    evalAt (fun g => (C ((c g).coeff 0) : psIdl (PFC p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : psIdl (PFC p) fun _ : Fin s => n)) (𝓜.W.coeff k) with hω
  have hSubmDepEqBy_8 : ∀ k, ω k ∈ smDep p _ (PFC p) 1 (g * ((p : ℝ) / p ^ n)) := by
    intro k
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hq' : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
    refine depIffSupp.2 fun d hd => (depIffSupp.1 (derivationMemSubmDep hn _ _) d hd).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hBMemW.2 k).1) hq'
  have hSubfieldGtCoeff : ∀ k : ℕ, ev (PFC p) _ hEvalEq_19 (evalAt
      (fun g => (C ((c g).coeff 0) : psIdl (PFC p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : psIdl (PFC p) fun _ : Fin s => n)) (𝓜.W.coeff k)) =
        evalAt (adjoinRootAlgebraMap 𝓜 c ∘ coeffAux_3 c) (adjoinRootAlgebraMap 𝓜 c ∘ arithAux_56 p s) (𝓜.W.coeff k) := by
    intro k
    rw [← AlgHom.coe_toRingHom, wittVectorEqDerivation]
    have e1 : ((ev (PFC p) (fun _ : Fin s => n) hEvalEq_19 : psIdl (PFC p) (fun _ : Fin s => n) →+* AdjoinRootCarrier 𝓜 c) ∘
        fun g => (C ((c g).coeff 0) : psIdl (PFC p) fun _ : Fin s => n)) = adjoinRootAlgebraMap 𝓜 c ∘ coeffAux_3 c := by
      funext i; simp [coeffAux_3, algebraMapEq_60]
    have e2 : ((ev (PFC p) (fun _ : Fin s => n) hEvalEq_19 : psIdl (PFC p) (fun _ : Fin s => n) →+* AdjoinRootCarrier 𝓜 c) ∘
        fun l => (X ⟨(l, 0), hn⟩ : psIdl (PFC p) fun _ : Fin s => n)) = adjoinRootAlgebraMap 𝓜 c ∘ arithAux_56 p s := by
      funext l
      simp [ev, hEvalEq_19, wittVector_32, arithAux_56]
      exact MvPolynomial.aeval_X _ _
    rw [e1, e2]
  have hθ : realAux_3 ^ 𝓜.W.natDegree = -∑ k : Fin 𝓜.W.natDegree, ev (PFC p) _ hEvalEq_19 (ω k) * realAux_3 ^ (k : ℕ) := by
    have h0 := evalDerivationEqZero 𝓜 c
    rw [evalOver, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, 𝓜.monic.1.coeff_natDegree,
      map_one, one_mul] at h0
    simp only [hω, hSubfieldGtCoeff]
    rw [← Finset.sum_range (fun k => evalAt (adjoinRootAlgebraMap 𝓜 c ∘ coeffAux_3 c) (adjoinRootAlgebraMap 𝓜 c ∘ arithAux_56 p s)
      (𝓜.W.coeff k) * realAux_3 ^ k)]
    linear_combination h0
  obtain ⟨A, hA, hMvP6⟩ := zMemIsReduced ω hSubmDepEqBy_8 hθ hclAux
  refine ⟨A, fun j => depIffSupp.2 fun d hd => (depIffSupp.1 (hA j) d hd).trans ?_,
      fun S _ _ T Θ v hptAux => ?_⟩
  · have h := hbound
    have h' : ((g : ℝ) + 1) * (((g + 1) * ((c₂ + (g + g * c₁)) * g) : ℕ) : ℝ) ≤ (G' g : ℝ) := by
      exact_mod_cast h
    exact h'
  rcases subsingleton_or_nontrivial S with hS' | hS'
  · exact Subsingleton.elim _ _
  have : CharP S p := charPAux (algebraMap (PFC p) S)
  obtain ⟨φ, hφ, hAevalEq_50⟩ := hwEqZero 𝓜 c hptAux
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (PFC p) S) (c g) with hcSCore
  have hf : ∀ k, φ (algebraMap (PFC p) (AdjoinRootCarrier 𝓜 c) k) = algebraMap (PFC p) S k := fun k => by
    rw [← algebraMapEq_60, hφ, eval₂_C]
  have hP' : WittVector.map φ ∘ cUA = cS := by
    funext g; ext j; simp [cUA, wittVector_31, cS, WittVector.map_coeff, hf]
  have hC : WittVector.map φ ∘ hEvalEq_19 = T := by
    funext i; ext j; simp [hEvalEq_19, wittVector_32, WittVector.map_coeff, hφ]
  have hS2 := isPoint 𝓜 (WittVector.map φ) hElimInr
  rw [hP', hC] at hS2
  have hΘ : WittVector.map φ wittVector_122 = Θ := by
    refine bEqA (𝓜.W.map (evalAt cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact hptAux.2.1
    · rw [Polynomial.eval_map]; exact hS2.2.1
    · rw [WittVector.map_coeff, hFrameEq_4, hAevalEq_50]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have hLeTransEq_17 : AevalCond_2 I cS := mvPolyAeval_2 (WittVector.map (algebraMap (PFC p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v hLeTransEq_17 hptAux.1 hptAux.2.1 hptAux.2.2).1).map
        WittVector.constantCoeff
  have hvAux : (fun f => WittVector.map φ (elimInr_9 f)) = v := by
    funext f
    apply hptAux.1.mul_left_cancel
    rw [hptAux.2.2 f]
    have := hS2.2.2 f
    rw [hΘ] at this
    exact this
  have hD' : φ (D.coeff 0) = (evalAt cS T 𝓜.dl).coeff 0 := by
    rw [← WittVector.map_coeff, denAux_12, wittVectorEqDerivation, hP', hC]
  have key := congrArg φ hMvP6
  simp only [map_mul, map_pow, map_sum] at key
  rw [hD', hAevalEq_50, ← aevalEq_11 φ hf elimInr_9 P, hvAux] at key
  simp only [← aevalEq_11 φ hf hEvalEq_19, show (fun l => WittVector.map φ (hEvalEq_19 l)) = T from hC] at key
  exact key
end Arithmetic.V.SubIffFam
end
end
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.TaylorExpansionCore Arithmetic.V.SubIffFam.IsUnitIffExistsInvProdToList
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
open APF.ResGeo (PFC)
section IsUnitIffExistsInvProdToList
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ Unit)
  (c : γ → WittVector p (PFC p)) (n : ℕ) (hn : 0 < n)
/-- 由irreduciblePoly推出Fact。 -/
private theorem irreduciblePoly_2 (i : Fin (polynomialMvPoly_26 (polynomialMvPoly_12 𝓜 c)).length) :
    Fact (Irreducible (polynomialAux_17 (PFC p) s n (polynomialMvPoly_12 𝓜 c) hn i)) :=
  ⟨irreduciblePoly (PFC p) s n (monicAux_6 𝓜 c) hn i⟩
/-- 由AdjoinRoot构造AdjoinRootPolyCarrier。 -/
private abbrev AdjoinRootPolyCarrier (i : Fin (polynomialMvPoly_26 (polynomialMvPoly_12 𝓜 c)).length) : Type :=
  AdjoinRoot (polynomialAux_17 (PFC p) s n (polynomialMvPoly_12 𝓜 c) hn i)
/-- 由Algebra.ofId构造subfieldAux_82。 -/
private def subfieldAux_82 (i : Fin (polynomialMvPoly_26 (polynomialMvPoly_12 𝓜 c)).length) :
    ArithCarrier_8 (PFC p) s n →ₐ[PFC p] AdjoinRootPolyCarrier 𝓜 c n hn i :=
  ((Algebra.ofId (FractionRingCarrier (PFC p) s n) (AdjoinRootPolyCarrier 𝓜 c n hn i)).restrictScalars (PFC p)).comp
    (IsScalarTower.toAlgHom (PFC p) (ArithCarrier_8 (PFC p) s n) (FractionRingCarrier (PFC p) s n))
/-- 按条件分段定义wittVectorSubfield_7。 -/
private def wittVectorSubfield_7 (i : Fin (polynomialMvPoly_26 (polynomialMvPoly_12 𝓜 c)).length) :
    Pt p (Fin s) (AdjoinRootPolyCarrier 𝓜 c n hn i) :=
  fun l => WittVector.mk p fun j => if h : j < n then subfieldAux_82 𝓜 c n hn i (X ⟨(l, j), h⟩) else 0
/-- 化简后证明ev恒等式。 -/
private theorem subfieldEq_15 (i : Fin (polynomialMvPoly_26 (polynomialMvPoly_12 𝓜 c)).length) :
    ev (PFC p) (fun _ : Fin s => n) (wittVectorSubfield_7 𝓜 c n hn i) = subfieldAux_82 𝓜 c n hn i :=
  MvPolynomial.algHom_ext fun w => by
    simp [ev, wittVectorSubfield_7, w.2]
    rfl
/-- 由hn推出Function.Injective。 -/
private theorem injectiveSubfield_2 (i : Fin (polynomialMvPoly_26 (polynomialMvPoly_12 𝓜 c)).length) :
    Function.Injective (subfieldAux_82 𝓜 c n hn i) := by
  have := irreduciblePoly_2 𝓜 c n hn i
  intro x y h
  apply IsFractionRing.injective (ArithCarrier_8 (PFC p) s n) (FractionRingCarrier (PFC p) s n)
  exact (algebraMap (FractionRingCarrier (PFC p) s n) (AdjoinRootPolyCarrier 𝓜 c n hn i)).injective h
/-- 化简后证明levelMapCore恒等式。 -/
private theorem levelMapEqSubfield (i : Fin (polynomialMvPoly_26 (polynomialMvPoly_12 𝓜 c)).length) :
    levelMapCore (wittVectorSubfield_7 𝓜 c n hn i) = (subfieldAux_82 𝓜 c n hn i).comp (depthAux_2 (PFC p) s n hn) :=
  MvPolynomial.algHom_ext fun l => by
    simp [levelMapCore, wittVectorSubfield_7, hn, depthAux_2] <;> rfl
/-- 用外延性验证求值为零。 -/
private theorem levelMapEqZero (i : Fin (polynomialMvPoly_26 (polynomialMvPoly_12 𝓜 c)).length) :
    ((polynomialMvPoly_32 (polynomialMvPoly_12 𝓜 c) i).map
      (levelMapCore (wittVectorSubfield_7 𝓜 c n hn i) :
        MvPolynomial (Fin s) (PFC p) →+* AdjoinRootPolyCarrier 𝓜 c n hn i)).eval
        (AdjoinRoot.root _) = 0 := by
  have e : (levelMapCore (wittVectorSubfield_7 𝓜 c n hn i) :
      MvPolynomial (Fin s) (PFC p) →+* AdjoinRootPolyCarrier 𝓜 c n hn i) =
      (AdjoinRoot.of _).comp (mvPolyAux_219 (PFC p) s n hn) := by
    rw [levelMapEqSubfield]
    exact RingHom.ext fun x => rfl
  rw [e, ← Polynomial.map_map, Polynomial.eval_map]
  exact AdjoinRoot.eval₂_root _
end IsUnitIffExistsInvProdToList
/-- 若常数项消失则有矛盾，否则在各不可约因子对应的扩域内构造维特向量的提升。 -/
theorem algebraicClosureIdealMap : ModelIsAdmissibleCond := by
  intro γ Φ _ _ s 𝓜 I n g hV hn p _ c hc
  obtain ⟨hM, hC, hB⟩ := hV
  obtain ⟨a, a', _, _, hCe⟩ := hC
  by_cases hd : mvPolySubfield_2 𝓜 c = 0
  · refine ⟨0, fun _ => PFC p, fun _ => inferInstance, fun _ => inferInstance, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun Ω' _ _ T' carrierA v' h _ => ?_⟩
    exfalso
    have h0 : (evalAt (wittVector_42 c Ω') T' 𝓜.dl).coeff 0 = 0 := by
      rw [derivationEqEval]
      change levelMapCore T' (mvPolySubfield_2 𝓜 c) = 0
      rw [hd, map_zero]
    have h1 := h.1.map WittVector.constantCoeff
    rw [WittVector.constantCoeff_apply] at h1
    exact not_isUnit_zero (h0 ▸ h1)
  set q := polynomialMvPoly_12 𝓜 c with circleMapAux_6
  have hq : q.Monic := monicAux_6 𝓜 c
  have inst : ∀ i, Fact (Irreducible (polynomialAux_17 (PFC p) s n q hn i)) := irreduciblePoly_2 𝓜 c n hn
  have hex : ∀ i, ∃ (Θ : WittVector p (AdjoinRootPolyCarrier 𝓜 c n hn i))
      (v : Pt p Φ (AdjoinRootPolyCarrier 𝓜 c n hn i)), Θ.coeff 0 = AdjoinRoot.root _ ∧
        IsPointWittVectorCond 𝓜 p c (wittVectorSubfield_7 𝓜 c n hn i) Θ v := fun i =>
    coeffEq_26 𝓜 hM hc _ _
      (by
        rw [levelMapEqSubfield, AlgHom.comp_apply]
        intro h0
        have h1 : depthAux_2 (PFC p) s n hn (mvPolySubfield_2 𝓜 c) = 0 :=
          injectiveSubfield_2 𝓜 c n hn i (by rw [h0, map_zero])
        exact hd (injectiveDepth (PFC p) s n hn (by rw [h1, map_zero])))
      (by
        rw [show (polynomialMvPoly_12 𝓜 c).map (levelMapCore (wittVectorSubfield_7 𝓜 c n hn i) :
            MvPolynomial (Fin s) (PFC p) →+* AdjoinRootPolyCarrier 𝓜 c n hn i) =
              (polynomialMvPoly_32 q i * polynomialMvPoly_7 q i).map (levelMapCore (wittVectorSubfield_7 𝓜 c n hn i) :
                MvPolynomial (Fin s) (PFC p) →+* AdjoinRootPolyCarrier 𝓜 c n hn i) by rw [mulEqQ hq i],
          Polynomial.map_mul, Polynomial.eval_mul, levelMapEqZero, zero_mul])
  choose Θ v hFrameEq_4 hptAux using hex
  let G : Option (Fin s) → MvPolynomial Φ (PFC p) :=
    fun o => o.elim (X a - X a') fun l => X (𝓜.fr 𝓜.root l)
  have hG : ∀ o, (G o).totalDegree ≤ 1 := by
    intro o
    cases o with
    | none => exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
    | some l => simp [G, totalDegree_X]
  have hAevalCondEq_2 : ∀ i, AevalCond_2 I (wittVector_42 c (AdjoinRootPolyCarrier 𝓜 c n hn i)) := fun i =>
    mvPolyAeval_2 (WittVector.map (algebraMap (PFC p) (AdjoinRootPolyCarrier 𝓜 c n hn i))) hc
  have hvalAux : ∀ i j, aeval (fun f => (v j f).coeff 0)
      (bind₁ G ((optionEquivLeft (PFC p) (Fin s)).symm (polynomialMvPoly_7 q i))) =
        ((polynomialMvPoly_7 q i).map (levelMapCore (wittVectorSubfield_7 𝓜 c n hn j) :
          MvPolynomial (Fin s) (PFC p) →+* _)).eval ((Θ j).coeff 0) := by
    intro i j
    obtain ⟨-, -, hfr, -, -⟩ := hM _ _ _ _ _ (hAevalCondEq_2 j) (hptAux j).1 (hptAux j).2.1 (hptAux j).2.2
    have arithSubmMatrix_87 := (hCe _ _ _ _ _ (hAevalCondEq_2 j) (hptAux j).1 (hptAux j).2.1 (hptAux j).2.2).1
    rw [aeval_bind₁]
    have hy : (fun o => aeval (fun f => (v j f).coeff 0) (G o)) =
        fun o => o.elim ((Θ j).coeff 0) fun l => (wittVectorSubfield_7 𝓜 c n hn j l).coeff 0 := by
      funext o
      cases o with
      | none =>
        have := congrArg WittVector.constantCoeff arithSubmMatrix_87
        rw [map_sub] at this
        simpa [G] using this
      | some l => simp [G, hfr l]
    rw [hy, aevalEq_87]
    rfl
  refine ⟨(polynomialMvPoly_26 q).length, AdjoinRootPolyCarrier 𝓜 c n hn, fun i => inferInstance,
    fun i => inferInstance, wittVectorSubfield_7 𝓜 c n hn, Θ, v,
    fun i => bind₁ G ((optionEquivLeft (PFC p) (Fin s)).symm (polynomialMvPoly_7 q i)),
    fun i => ⟨hptAux i, ?_, ?_, fun j => ?_⟩, ?_⟩
  · rw [subfieldEq_15]; exact injectiveSubfield_2 𝓜 c n hn i
  · refine (polynomialLeNatDegree G hG _).trans ?_
    have hsym := optionEquivLeftLeAdd q g (Polynomial.natDegree_map_le.trans hB.2.2.1.1)
      (fun k => by
        rw [circleMapAux_6, polynomialMvPoly_12, Polynomial.coeff_map]
        exact (mvPolyLeTotalDegree_2 _ _).trans (hB.2.2.1.2 k).1)
    have hne1 : (optionEquivLeft (PFC p) (Fin s)).symm (polynomialMvPoly_32 q i) ≠ 0 := fun h =>
      (monicAux_5 hq i).ne_zero
        ((optionEquivLeft (PFC p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    have hne2 : (optionEquivLeft (PFC p) (Fin s)).symm (polynomialMvPoly_7 q i) ≠ 0 := fun h =>
      (Polynomial.monic_prod_of_monic _ _ fun k _ => monicAux_5 hq k).ne_zero
        ((optionEquivLeft (PFC p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    rw [← mulEqQ hq i, map_mul, totalDegree_mul_of_isDomain hne1 hne2] at hsym
    omega
  · rw [hvalAux]
    by_cases hij : i = j
    · subst hij
      simp only [iff_true]
      intro h0
      have hu := ((hM _ _ _ _ _ (hAevalCondEq_2 i) (hptAux i).1 (hptAux i).2.1 (hptAux i).2.2).1).map
        WittVector.constantCoeff
      rw [WittVector.constantCoeff_apply, wittVectorEqLevelMap, ← Polynomial.derivative_map,
        ← Polynomial.derivative_map] at hu
      change IsUnit (Polynomial.eval _ (Polynomial.derivative (q.map _))) at hu
      rw [← mulEqQ hq i, Polynomial.map_mul, Polynomial.derivative_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, h0, hFrameEq_4 i, levelMapEqZero] at hu
      simp at hu
    · simp only [hij, iff_false, not_not]
      rw [polynomialMvPoly_7, Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) ?_
      rw [hFrameEq_4 j]
      exact levelMapEqZero 𝓜 c n hn j
  · intro Ω' _ _ T' carrierA v' h hinj
    have hAevalCondEq : AevalCond_2 I (wittVector_42 c Ω') :=
      mvPolyAeval_2 (WittVector.map (algebraMap (PFC p) Ω')) hc
    obtain ⟨matrixCarrier_5, v'', h'', hVH, hv''⟩ := pderivEqAeval 𝓜 hM hc hn h
    let μ : FractionRingCarrier (PFC p) s n →ₐ[PFC p] Ω' := IsFractionRing.liftAlgHom hinj
    have hμ : ∀ x, μ (algebraMap (ArithCarrier_8 (PFC p) s n) (FractionRingCarrier (PFC p) s n) x) =
        ev (PFC p) (fun _ : Fin s => n) T' x := fun x => by
      simp [μ]
    have hβ : (ev (PFC p) (fun _ : Fin s => n) T').comp (depthAux_2 (PFC p) s n hn) = levelMapCore T' :=
      MvPolynomial.algHom_ext fun l => by
        rw [AlgHom.comp_apply, depthAux_2, rename_X, levelMapCore, aeval_X, ev]
        exact aeval_X _ _
    have hPolyGtAlgebraMap : (q.map (levelMapCore T' : MvPolynomial (Fin s) (PFC p) →+* Ω')).eval (carrierA.coeff 0) =
        0 := by
      have := congrArg (fun x : WittVector p Ω' => x.coeff 0) h.2.1
      simp only [WittVector.zero_coeff] at this
      rw [← this]
      exact (wittVectorEqLevelMap c T' carrierA 𝓜.W).symm
    rw [← prodEqQ hq, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at hPolyGtAlgebraMap
    obtain ⟨i, -, hi⟩ := hPolyGtAlgebraMap
    have hcomp : (μ : FractionRingCarrier (PFC p) s n →+* Ω').comp (mvPolyAux_219 (PFC p) s n hn) =
        (levelMapCore T' : MvPolynomial (Fin s) (PFC p) →+* Ω') := by
      rw [← hβ]
      exact RingHom.ext fun x => hμ _
    have oneLeExpExp : Polynomial.eval₂ (μ : FractionRingCarrier (PFC p) s n →+* Ω') (carrierA.coeff 0)
        (polynomialAux_17 (PFC p) s n q hn i) = 0 := by
      rw [polynomialAux_17, Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
      exact hi
    let χ := AdjoinRoot.liftAlgHom (polynomialAux_17 (PFC p) s n q hn i) μ (carrierA.coeff 0) oneLeExpExp
    have hSubfieldEq_17 : ∀ x, χ (subfieldAux_82 𝓜 c n hn i x) = ev (PFC p) (fun _ : Fin s => n) T' x := fun x => by
      rw [← hμ]
      exact AdjoinRoot.lift_of oneLeExpExp
    have hAdjoinRootEqCoeff : χ (AdjoinRoot.root _) = carrierA.coeff 0 := AdjoinRoot.lift_root oneLeExpExp
    refine ⟨i, χ, fun f j hj => ?_⟩
    have hP : WittVector.map (χ : AdjoinRootPolyCarrier 𝓜 c n hn i →+* Ω') ∘
        wittVector_42 c (AdjoinRootPolyCarrier 𝓜 c n hn i) = wittVector_42 c Ω' := by
      funext g'
      ext k
      simp [WittVector.map_coeff]
    have hT : WittVector.map (χ : AdjoinRootPolyCarrier 𝓜 c n hn i →+* Ω') ∘ wittVectorSubfield_7 𝓜 c n hn i =
        wittVectorCoeff_2 n T' := by
      funext l
      ext k
      simp only [Function.comp_apply, WittVector.map_coeff, wittVectorSubfield_7, wittVectorCoeff_2]
      by_cases hk : k < n
      · simp only [hk, dite_true, ite_true, WittVector.coeff_mk]
        rw [RingHom.coe_coe, hSubfieldEq_17, ev]
        exact aeval_X _ _
      · simp [hk]
    have hpushCore := isPoint 𝓜 (WittVector.map (χ : AdjoinRootPolyCarrier 𝓜 c n hn i →+* Ω')) (hptAux i)
    rw [hP, hT] at hpushCore
    have : CharP Ω' p := charP_of_injective_ringHom (algebraMap (PFC p) Ω').injective p
    have hWittVectorEq_11 : WittVector.map (χ : AdjoinRootPolyCarrier 𝓜 c n hn i →+* Ω') (Θ i) = matrixCarrier_5 := by
      refine bEqA (𝓜.W.map (evalAt (wittVector_42 c Ω') (wittVectorCoeff_2 n T'))) ?_ ?_ ?_ ?_
      · rw [Polynomial.eval_map]; exact h''.2.1
      · rw [Polynomial.eval_map]; exact hpushCore.2.1
      · rw [WittVector.map_coeff, hFrameEq_4 i, hVH]
        exact hAdjoinRootEqCoeff.symm
      · rw [Polynomial.derivative_map, Polynomial.eval_map]
        exact ((hM _ _ _ _ _ hAevalCondEq h''.1 h''.2.1 h''.2.2).1).map WittVector.constantCoeff
    have hveq : WittVector.map (χ : AdjoinRootPolyCarrier 𝓜 c n hn i →+* Ω') (v i f) = v'' f := by
      apply h''.1.mul_left_cancel
      rw [h''.2.2 f, ← hWittVectorEq_11]
      exact hpushCore.2.2 f
    rw [← hv'' f j hj, ← hveq, WittVector.map_coeff]
    rfl
end Arithmetic.V.SubIffFam
end
end
end

/- P.M98521 -/
/- 比较深度参数和对数尺度，给出例外素数个数的上界。 -/
section
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExpThry
open APF APF.ResGeo APF.PPM
open Arithmetic.Reg (srA sumEv srMem erA val5 iffIffSr xLeSr)
open Arithmetic.E.DnsEstimates (Coeff2)
namespace ArithCond_72
/-- 由线性关系推出对数的上界。 -/
theorem depthLeMin {J t : ℝ} {n k : ℕ} (hJA : 1 ≤ J) (hk : k ≤ n)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) :
    5 * (2 * Real.log J + 4) ^ k ≤ √t :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [Real.log_nonneg hJA]) hk)
      (by norm_num)).trans h
/-- 由多项式不等式推出大小关系。 -/
theorem tBd3 {t : ℝ} (ht : 1 ≤ t) : √t ≤ t := by
  have h1 : 1 ≤ √t := Real.one_le_sqrt.2 ht
  nlinarith [Real.mul_self_sqrt (show 0 ≤ t by linarith)]
/-- 由线性关系推出乘积的上界。 -/
theorem numNonneg {t X : ℝ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) : (5 * X - 4) * ar22 t ≤ t⁻¹ ^ 5 := by
  have hs : 0 < √t := Real.sqrt_pos.2 (by linarith)
  have e : (5 * X - 4) * ar22 t = (5 * X - 4) / √t * t⁻¹ ^ 5 := by unfold ar22; ring
  rw [e]
  exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith) hs.le)
/-- 由线性关系推出幂的上界。 -/
theorem exceptionalLeHt {t X l : ℝ} {b : ℕ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) (hl : 0 ≤ l) (hl' : l ≤ t ^ b)
    (hb : 1 ≤ b) : (2 * X - 1) * l ^ 256 ≤ t ^ (b * 530) := by
  have h1 : 2 * X - 1 ≤ t := by linarith [tBd3 ht]
  calc (2 * X - 1) * l ^ 256 ≤ t * (t ^ b) ^ 256 :=
        mul_le_mul h1 (pow_le_pow_left₀ hl hl' 256) (by positivity) (by linarith)
    _ = t ^ (b * 256 + 1) := by rw [← pow_mul, pow_succ]; ring
    _ ≤ t ^ (b * 530) := pow_le_pow_right₀ ht (by omega)
end ArithCond_72
open ArithCond_72 in
/-- 由多项式不等式推出Reg.resLog。 -/
theorem resPrimes (sizes : SrAr9) {A : AGG} (d : ArakDeg A) (h : d.NumMap 2000)
    (n : ℕ) (J t : ℝ)
    {Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), ExpSr (p := p) (A.res p) n η Λ → Prop}
    (matNeZero : ∀ (p : Nat.Primes) (η : ℝ) (Λ : Finset ℝ), 0 < η → η < 1 / 4 →
        (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ (p : ℕ)) →
      (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l') → 7 ≤ (p : ℕ) →
      ∃ 𝒥 : ExpSr (p := p) (A.res p) n η Λ, (𝒥.SmMod2 ∧ Q p n η Λ 𝒥) ∧ ∀ l : Λ, ∃ S :
          DenseD (p := p) (A.res p) n l η,
        DnsEstimates.Coeff2 S ∧ ∀ (j : Fin n) E, LocU E →
          𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
              S.evalEqZero2 (S.T.G (j + 1) E))
    (hn : 0 < n) (hT : 10 ^ 6 * ((ExpBd 2000 n : ℝ) + 1) ^ 3 ≤ t) (hJA : t ^ (max5 n * 530) ≤ J)
    (hDepPos_3 : 5 * (2 * Real.log J + 4) ^ n ≤ √t) :
        Reg.resLog d Q n 10 2 (max5 n) (max5 n * 530) J t := by
  have hb : 1 ≤ max5 n ∧ (12 * 6 + 12) * (n + 1) + 9 ≤ max5 n - 1 ∧
      ExpBd.max18 2000 n + 4 ≤ max5 n - 1 ∧ 10 * ((n + 4) * 10 + 21) ≤ max5 n * 530 := by
    unfold max5; omega
  have m₁ : n ≤ ExpBd 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂ : 2000 ≤ ExpBd 2000 n := le_max_right _ _
  have m₃ : 10 ≤ ExpBd 2000 n := le_trans (le_max_right n 10) (le_max_left _ _)
  let K : srA.{0} := ⟨ExpBd 2000 n, max5 n - 1, 530, t, hb.2.2.1, le_rfl⟩
  have : Reg.Bd (n : ℝ) := ⟨Nat.cast_le.2 m₁⟩
  have : Reg.Bd ((10 : ℕ) : ℝ) := ⟨Nat.cast_le.2 m₃⟩
  have : Reg.Bd (2000 : ℝ) := ⟨by exact_mod_cast m₂⟩
  have all := iffIffSr.1 ((Arithmetic.Reg.mulLePow2 n (C₀ := 10) (by omega)).and
      (Arithmetic.Reg.lamBd2.and
    (Arithmetic.Reg.lamBd 2 1 (xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)))))
  have idealLeOne : (7 : ℝ) ≤ t := (xLeSr (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have hPowLeJ_7 : (7 : ℝ) ≤ J :=
    idealLeOne.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans hJA)
  have diffExp : Real.log J ≤ t := by
    have := depthLeMin (k := 1) (by linarith) hn hDepPos_3
    linarith [tBd3 (show 1 ≤ t by linarith), Real.log_nonneg (show 1 ≤ J by linarith)]
  have ok : ∀ l : ℝ, t ^ max5 n / 2 ≤ l → l ≤ t ^ max5 n → srA.SrLam ⟨J, l⟩ :=
      fun l hl hl' => by
    have hpowA : t ^ (max5 n - 1) ≤ l :=
      calc t ^ (max5 n - 1) = t ^ (max5 n - 1) * 2 / 2 := by ring
        _ ≤ t ^ (max5 n - 1) * t / 2 := by gcongr; linarith
        _ = t ^ max5 n / 2 := by rw [← pow_succ, Nat.sub_add_cancel hb.1]
        _ ≤ l := hl
    refine ⟨hT, hpowA, ?_, diffExp⟩
    calc l ^ 530 ≤ (t ^ max5 n) ^ 530 :=
          pow_le_pow_left₀ (le_trans (by positivity) hpowA) hl' 530
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  have e_t : ∀ s : Sc, sumEv s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have existsCongr : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    matNeZero p _ Λ hη existsCongr (fun l hl => by
      obtain ⟨-, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (hPowLeJ_7.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' htLeRk => ?_⟩
  have hok := ok l (hΛ l l.2).1 (hΛ l l.2).2
  obtain ⟨⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.logSubIff ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * 10 + 21) : ℕ) : ℝ) ≤ (max5 n * 530 : ℕ) := by
      exact_mod_cast hb.2.2.2
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  have hj : (j : ℕ) + 1 ≤ n := j.2
  have hdj := depthLeMin (k := (j : ℕ) + 1) (by linarith) hj hDepPos_3
  have adm : DnsEstimates.NatAbsMin n 6 (⟨J, l⟩ : Sc) := ⟨hn, by norm_num, hb.2.1, hok⟩
  obtain ⟨y, hy, hl⟩ := sizes (_K := K) (d := d) (C := 2000) (s := ⟨J, l⟩)
      (fun p => S p.1 p.2.1 p.2.2 l) h adm
    (fun p => hL p.1 p.2.1 p.2.2 l) hDepPos_3 ((j : ℕ) + 1) hj z hz₀ hz' L htLeRk
  have hErrBd := numNonneg (show 1 ≤ t by linarith) hdj
  obtain ⟨suppLeLog, hUnivGtGood, hgood⟩ := hl.mono (ratMono_2 := erA ⟨J, l⟩ 5) (e' := erA ⟨J, l⟩ 5) hErrBd hErrBd
  refine ⟨y, suppLeLog, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, hUnivGtGood, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 := exceptionalLeHt (b := max5 n) (show 1 ≤ t by linarith) hdj
        (by linarith [k₁.trans k₂])
      (hΛ l l.2).2 hb.1
    simp only [Arithmetic.Reg.val5, Arithmetic.Reg.srMem, e_t]
    push_cast at h1 ⊢
    linarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hDependsOnEq : DependsOn (fun ω => E ω ≠ sm2 _ L ω) (I : Set MAI) := fun ω ω' hω => by
      simp only [sm2, dependsIffInr.2 hI hω, dependsIffInr.2 hI' hω]
    have := hgood ⟨p, h₁, h₂⟩ hp E ⟨hE, (smUnivEq hDependsOnEq).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Arithmetic.Reg.erA, e_t]; linarith)
end Arithmetic.E.WidthExpThry
end
end
namespace Arithmetic.E.WidthExpThry
open Arithmetic.E.DnsEstimates
end Arithmetic.E.WidthExpThry
end
