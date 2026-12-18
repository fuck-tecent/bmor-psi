import Mathlib
import Conjectures.Goldbach.AlreadSlopeTwo.VanishingOrders4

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

/-! 对超越基构造并延拓对偶导子。通过超滤子极限构造局部标架。通过子式控制切向量的高度。 -/

/- P.M78463 -/
section
namespace IsWeightedHomogLogHeightTheory
open NumberField Height MvPolynomial Module
/-- 规定所列各项总次数条件。 -/ def MatDer {ι B : Type} [DecidableEq B] (β : ι → B) (n : ℕ) (G : MvPolynomial ι ℤ) : Prop :=
  (∃ k : B → ℕ, G.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) ∧ G.totalDegree ≤ n ∧
    ∀ α, (G.coeff α).natAbs ≤ n
/-- 用对数高度定义 logHeightAux。 -/ noncomputable def logHeightAux {ι B F : Type} [Field F] [NumberField F] (β : ι → B) (x : ι → F) (b : B) : ℝ :=
  logHeight fun l : {l // β l = b} => x l
/-- 规定所列情形至少成立一种。 -/ def MvPolyCardCond_3 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (σ ν B : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype B] [DecidableEq B]
    (β : σ ⊕ ν → B) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ n → (∀ i, MatDer β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) → (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ MatDer (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det) ≤
          ∑ s, logHeightAux β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, logHeightAux β x b +
            C n (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)
/-- 要求存在 e 等，使所列约束同时成立。 -/ def valAuxL : Prop := ∃ e C, MvPolyCardCond_3 e C
/-- 要求存在 e 等，使所列约束同时成立。 -/ def ComputableCond : Prop := ∃ e C, Computable e ∧ Computable₂ C ∧ MvPolyCardCond_3 e C
end IsWeightedHomogLogHeightTheory
end

/- P.M67750 -/
section
namespace IsWeightedHomogLogHeightTheory
open NumberField Height MvPolynomial Module
/-- 规定所列情形至少成立一种。 -/ def MvPolyCardCond_16 (d : ℕ) (e C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (σ ν B : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype B] [DecidableEq B]
    (β : σ ⊕ ν → B) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ n → (∀ i, MatDer β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F),
      (∀ i, aeval x (ρ i) = 0) → (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) → (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ MatDer (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det) ≤
          ∑ s, logHeightAux β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, logHeightAux β x b +
            (Real.log |(discr F : ℝ)| + C n)
/-- 要求存在 e 等，使所列约束同时成立。 -/ def PderivCond : Prop := ∀ d, ∃ e C, MvPolyCardCond_16 d e C
end IsWeightedHomogLogHeightTheory
end

/- P.M77983 -/
section
namespace Arithmetic.V.DerivationCharZeroTheory
section Defs
variable {K : Type} [Field K] [CharZero K]
/-- 规定 d x ∈ κ。 -/ def ArithCond_47 (κ : IntermediateField ℚ K) (d : Derivation ℚ K K) : Prop := ∀ x ∈ κ, d x ∈ κ
/-- 规定 d x = 0。 -/ def ArithCond_24 (κ : IntermediateField ℚ K) (d : Derivation ℚ K K) : Prop := ∀ x ∈ κ, d x = 0
/-- 用行列式定义 matrixDet。 -/ noncomputable def matrixDet {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K) (u : ι → K) : K :=
  (Matrix.of fun i j => d j (u i) / u i).det
/-- 规定所列各项条件。 -/ def DetEqCond (κ : IntermediateField ℚ K) {ι : Type} [DecidableEq ι] (D : ι → Derivation ℚ K K) (T : ι → K) : Prop :=
  (∀ i, ArithCond_24 κ (D i)) ∧ ∀ i j, D i (T j) = if i = j then 1 else 0
end Defs
/-- 要求存在 D 使 DetEqCond κ D T。 -/ def CharZeroIntermediateFieldCond_5 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (ι : Type) [DecidableEq ι]
  (T : ι → K), IsTranscendenceBasis κ T → ∃ D : ι → Derivation ℚ K K, DetEqCond κ D T
/-- 规定 d = 0。 -/ def CharZeroIntermediateFieldCond_3 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (L : Type) [Field L] [CharZero L]
  [Algebra K L] (ι : Type) (T : ι → K), IsTranscendenceBasis κ T → ∀ d : Derivation ℚ K L, (∀ x ∈ κ, d x = 0) →
  (∀ i, d (T i) = 0) → d = 0
/-- 规定 v (d x / x) ≤ 1。 -/ def CharZeroValCond_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (v : Valuation K (WithZero (Multiplicative ℤ)))
  (R B : Subalgebra ℚ K), R ≤ B → (∀ b ∈ B, v b ≤ 1) → (∀ b ∈ B, IsIntegral R b) →
  (∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) → ∀ d : Derivation ℚ K K, (∀ r ∈ R, v (d r) ≤ 1) →
  (∃ N, ∀ b ∈ B, v (d b) ≤ N) → ∀ q : K, q ≠ 0 → v q < 1 → d q = 0 → ∀ x : K, v (d x / x) ≤ 1
/-- 要求存在 s 等，使所列约束同时成立。 -/ def FamIndep : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ A : Subalgebra κ K, A.FG → ∀ ρ : K, ¬ IsIntegral A ρ →
  ∃ (s : ℕ) (T : Fin s → K), IsTranscendenceBasis κ T ∧ (∀ a ∈ A, IsIntegral (Algebra.adjoin κ (Set.range T)) a) ∧
    ¬ IsIntegral (Algebra.adjoin κ (Set.range T)) ρ
/-- 要求存在 q 等，使所列约束同时成立。 -/ def CharZeroIntermediateFieldCond_12 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ (s : ℕ) (T : Fin s → K), IsTranscendenceBasis κ T → ∀ ρ : K,
  ¬ IsIntegral (Algebra.adjoin κ (Set.range T)) ρ →
  ∃ (q : MvPolynomial (Fin s) κ) (v : Valuation K (WithZero (Multiplicative ℤ))) (R B : Subalgebra ℚ K) (e : Finset K),
    Prime q ∧ 1 < v ρ ∧ v (MvPolynomial.aeval T q) < 1 ∧
    (∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin s) κ, ¬ q ∣ b ∧ x * MvPolynomial.aeval T b = MvPolynomial.aeval T a) ∧
    (∀ x, x ∈ B ↔ IsIntegral R x) ∧ (∀ x, x ∈ B ↔ x ∈ Submodule.span R (e : Set K)) ∧ (∀ b ∈ B, v b ≤ 1) ∧
    ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a
/-- 要求存在满足所列约束的 O。 -/ def CharZeroIntermediateFieldCond_14 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ A : Subalgebra κ K, A.FG → ∀ ρ : K, ¬ IsIntegral A ρ →
  ∃ O : ValuationSubring K, (∀ a ∈ A, a ∈ O) ∧ ρ ∉ O ∧
    ∀ δ, ArithCond_47 κ δ → ∃ E, ArithCond_24 κ E ∧ ∀ x : K, (δ - E) x / x ∈ O
/-- 规定整性。 -/ def CharZeroIntermediateFieldCond_22 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ (c s : ℕ) (δ : Fin c → Derivation ℚ K K) (D : Fin s → Derivation ℚ K K),
  (∀ a, ArithCond_47 κ (δ a)) → (∀ E, ArithCond_24 κ E → E ∈ Submodule.span K (Set.range D)) →
  ∀ (ξ : Fin c ⊕ Fin s → K) (B₀ : Fin s → Fin c ⊕ Fin s), matrixDet D (ξ ∘ B₀) ≠ 0 →
  IsIntegral (Algebra.adjoin κ (Set.range fun B : Fin s → Fin c ⊕ Fin s =>
      matrixDet D (ξ ∘ B) / matrixDet D (ξ ∘ B₀)))
    (matrixDet (Sum.elim δ D) ξ / matrixDet D (ξ ∘ B₀))
/-- 要求存在 B₀ 使 matrixDet D (ξ ∘ B₀) ≠ 0。 -/ def CharZeroDerivationCond_11 : Prop := ∀ (K : Type) [Field K] [CharZero K] (c s : ℕ) (δ : Fin c → Derivation ℚ K K)
  (D : Fin s → Derivation ℚ K K) (ξ : Fin c ⊕ Fin s → K), matrixDet (Sum.elim δ D) ξ ≠ 0 →
  ∃ B₀ : Fin s → Fin c ⊕ Fin s, matrixDet D (ξ ∘ B₀) ≠ 0
/-- 要求存在 c 等，使所列约束同时成立。 -/ def CharZeroIntermediateFieldCond_11 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (K₀ : Type) [Field K₀]
  [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG → κ.FG → ∀ (ι : K₀ →+* K) (n s : ℕ)
  (evalEqPoly : Module.Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T : Fin s → K₀) (D : Fin s → Derivation ℚ K K),
  IsTranscendenceBasis κ (ι ∘ T) → DetEqCond κ D (ι ∘ T) →
  ∃ (c : ℕ) (e : Fin c ⊕ Fin s ≃ Fin n) (δ : Fin c → Derivation ℚ K K) (ψ : K), ψ ≠ 0 ∧ (∀ a, ArithCond_47 κ (δ a)) ∧
    ∀ u : Fin n → K₀, matrixDet (Sum.elim δ D) (ι ∘ u ∘ e) = ψ * ι (matrixDet evalEqPoly u)
/-- 要求存在 S 等，使所列约束同时成立。 -/ def CharZeroIntermediateFieldCond_9 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (ι : Type) (y : ι → K) (ρ : K),
  IsIntegral (Algebra.adjoin κ (Set.range y)) ρ →
  ∃ (S : Finset K) (N : ℕ), (∀ c ∈ S, c ∈ κ) ∧ ∀ A : Subring K, (∀ c ∈ S, c ∈ A) → ∀ (hy : ∀ i, y i ∈ A) (hρ : ρ ∈ A)
    (F : Type) [Field F] (φ : A →+* F) (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m →
    (∀ c : A, (c : K) ∈ S → w (φ c) ≤ m) → (∀ i, w (φ ⟨y i, hy i⟩) ≤ 1) →
    w (φ ⟨ρ, hρ⟩) ≤ N * m ∧ (IsNonarchimedean w → w (φ ⟨ρ, hρ⟩) ≤ m)
/-- 要求存在 ψ 等，使所列约束同时成立。 -/ def CharZeroIntermediateFieldCond_47 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (K₀ : Type) [Field K₀]
  [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG → κ.FG → (⊤ : IntermediateField κ K).FG → ∀ (ι : K₀ →+* K) (n s : ℕ)
  (evalEqPoly : Module.Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T : Fin s → K₀) (D : Fin s → Derivation ℚ K K),
  IsTranscendenceBasis κ (ι ∘ T) → DetEqCond κ D (ι ∘ T) → ∀ (β : Type) [Finite β] (u : β → Fin n → K₀),
  ∃ (ψ : K) (S G : Finset K) (N : ℕ), ψ ≠ 0 ∧ (∀ c ∈ S, c ∈ κ) ∧ S ⊆ G ∧
    ∀ A : Subring K, (∀ g ∈ G, g ∈ A) → ∀ (F : Type) [Field F] (φ : A →+* F) (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m →
      (∀ c : A, (c : K) ∈ S → w (φ c) ≤ m) → ∀ a, matrixDet evalEqPoly (u a) ≠ 0 → ∃ (B : Fin s → Fin n) (x y : A),
        (x : K) = ψ * ι (matrixDet evalEqPoly (u a)) ∧ (y : K) = matrixDet D (ι ∘ u a ∘ B) ∧ φ y ≠ 0 ∧
        w (φ x) ≤ N * m * w (φ y) ∧ (IsNonarchimedean w → w (φ x) ≤ m * w (φ y))
/-- 规定条件 CharZeroIntermediateFieldCond_14。 -/ def ArithCond_526 : Prop := CharZeroIntermediateFieldCond_5 → CharZeroValCond_2 → FamIndep → CharZeroIntermediateFieldCond_12 → CharZeroIntermediateFieldCond_14
/-- 规定条件 CharZeroIntermediateFieldCond_22。 -/ def ArithCond_474 : Prop := CharZeroIntermediateFieldCond_14 → CharZeroIntermediateFieldCond_22
/-- 规定条件 CharZeroIntermediateFieldCond_11。 -/ def ArithCond_515 : Prop := CharZeroIntermediateFieldCond_5 → CharZeroIntermediateFieldCond_3 → CharZeroIntermediateFieldCond_11
/-- 规定条件 CharZeroIntermediateFieldCond_47。 -/ def ArithCond_518 : Prop := CharZeroIntermediateFieldCond_3 → CharZeroIntermediateFieldCond_22 → CharZeroDerivationCond_11 → CharZeroIntermediateFieldCond_11 → CharZeroIntermediateFieldCond_9 → CharZeroIntermediateFieldCond_47
/-- 由 frames 推出 CharZeroIntermediateFieldCond_47。 -/ theorem framesPlace (dual : CharZeroIntermediateFieldCond_5) (ext : CharZeroIntermediateFieldCond_3) (loc : CharZeroValCond_2) (norm : FamIndep)
    (pole : CharZeroIntermediateFieldCond_12) (minor : CharZeroDerivationCond_11) (root : CharZeroIntermediateFieldCond_9) (place : ArithCond_526) (arithmeticCond_172 : ArithCond_474)
    (contraction : ArithCond_515) (frames : ArithCond_518) : CharZeroIntermediateFieldCond_47 :=
  frames ext (arithmeticCond_172 (place dual loc norm pole)) minor (contraction dual ext) root
end Arithmetic.V.DerivationCharZeroTheory
end

/- P.M37839 -/
section
namespace Arithmetic.V.DerivationCharZeroTheory
open MvPolynomial IsLocalRing
section Fractions
variable {K : Type} [Field K] [CharZero K] {κ : IntermediateField ℚ K} {s : ℕ} (T : Fin s → K) {q : MvPolynomial (Fin s) κ}
/-- 用结构映射定义 subalgebraAux_263。 -/ def subalgebraAux_263 (hq : Prime q) : Subalgebra ℚ K :=
  { carrier := {x | ∃ a b : MvPolynomial (Fin s) κ, ¬ q ∣ b ∧ aeval T b ≠ 0 ∧ x * aeval T b = aeval T a}
    mul_mem' := by
      rintro x y ⟨a, b, hb, hb0Aux, hx⟩ ⟨c, d, hd, hd0Aux, hy⟩
      refine ⟨a * c, b * d, fun h => (hq.dvd_or_dvd h).elim hb hd, by rw [map_mul]; exact mul_ne_zero hb0Aux hd0Aux, ?_⟩
      simp only [map_mul]
      rw [← hx, ← hy]
      ring
  , add_mem' := by
      rintro x y ⟨a, b, hb, hb0Aux, hx⟩ ⟨c, d, hd, hd0Aux, hy⟩
      refine ⟨a * d + b * c, b * d, fun h => (hq.dvd_or_dvd h).elim hb hd, by rw [map_mul]; exact mul_ne_zero hb0Aux hd0Aux, ?_⟩
      simp only [map_mul, map_add]
      rw [← hx, ← hy]
      ring
    algebraMap_mem' r := ⟨C (algebraMap ℚ κ r), 1, hq.not_dvd_one, by simp, by
      rw [map_one, mul_one, aeval_C, IsScalarTower.algebraMap_apply ℚ κ K]⟩ }
/-- 证明两组条件等价。 -/ theorem subalgebraIffMvPoly (hq : Prime q) {x : K} :
    x ∈ subalgebraAux_263 T hq ↔ ∃ a b : MvPolynomial (Fin s) κ, ¬ q ∣ b ∧ aeval T b ≠ 0 ∧ x * aeval T b = aeval T a :=
  Iff.rfl
/-- 用多项式取值定义 derivationAux_2。 -/ noncomputable def derivationAux_2 (hq : Prime q) : MvPolynomial (Fin s) κ →+* subalgebraAux_263 T hq :=
  (aeval T : MvPolynomial (Fin s) κ →ₐ[κ] K).toRingHom.codRestrict (subalgebraAux_263 T hq) fun p =>
    ⟨p, 1, hq.not_dvd_one, by simp, by simp⟩
/-- 将 toAlgebra 作为可推断的实例。 -/ noncomputable instance (hq : Prime q) : Algebra (MvPolynomial (Fin s) κ) (subalgebraAux_263 T hq) := (derivationAux_2 T hq).toAlgebra
/-- 证明所列各项判别式条件。 -/ theorem iNeAlgebraMap (hT : Function.Injective (aeval T : MvPolynomial (Fin s) κ →ₐ[κ] K)) (hq : Prime q) :
    IsDiscreteValuationRing (subalgebraAux_263 T hq) ∧ ∀ I : Ideal (subalgebraAux_263 T hq), I.IsPrime → I ≠ ⊥ →
      algebraMap (MvPolynomial (Fin s) κ) (subalgebraAux_263 T hq) q ∈ I := by
  have : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq
  have : IsLocalization.AtPrime (subalgebraAux_263 T hq) (Ideal.span {q}) := by
    refine ⟨fun b => ?_, fun z => ?_, fun {x y} h => ?_⟩
    · have hb : ¬ q ∣ (b : MvPolynomial (Fin s) κ) := fun h => b.2 (Ideal.mem_span_singleton.2 h)
      have hb0Aux : aeval T (b : MvPolynomial (Fin s) κ) ≠ 0 := fun h =>
        hb (by rw [hT (h.trans (map_zero _).symm)]; exact dvd_zero q)
      exact isUnit_iff_exists_inv.2 ⟨⟨(aeval T (b : MvPolynomial (Fin s) κ))⁻¹, 1, b, hb, hb0Aux, by
        rw [map_one, inv_mul_cancel₀ hb0Aux]⟩, Subtype.ext (mul_inv_cancel₀ hb0Aux)⟩
    · obtain ⟨a, b, hb, -, h⟩ := (subalgebraIffMvPoly T hq).1 z.2
      exact ⟨(a, ⟨b, fun hm => hb (Ideal.mem_span_singleton.1 hm)⟩), Subtype.ext h⟩
    · exact ⟨1, by rw [hT (congrArg Subtype.val h)]⟩
  have : IsLocalRing (subalgebraAux_263 T hq) := IsLocalization.AtPrime.isLocalRing (subalgebraAux_263 T hq) (Ideal.span {q})
  have : IsNoetherianRing (subalgebraAux_263 T hq) :=
    IsLocalization.isNoetherianRing (Ideal.span {q}).primeCompl _ inferInstance
  have hmax : maximalIdeal (subalgebraAux_263 T hq) = Ideal.span {algebraMap (MvPolynomial (Fin s) κ) (subalgebraAux_263 T hq) q} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {q}) (subalgebraAux_263 T hq), Ideal.map_span,
      Set.image_singleton]
  have hnfImpl : ¬ IsField (subalgebraAux_263 T hq) := fun h => by
    have h0 := isField_iff_maximalIdeal_eq.1 h
    rw [hmax, Ideal.span_singleton_eq_bot] at h0
    exact hq.ne_zero (hT ((congrArg Subtype.val h0).trans (map_zero (aeval T)).symm))
  have : IsDiscreteValuationRing (subalgebraAux_263 T hq) :=
    ((IsDiscreteValuationRing.TFAE (subalgebraAux_263 T hq) hnfImpl).out 1 5).2
      (⟨⟨_, hmax⟩⟩ : (maximalIdeal (subalgebraAux_263 T hq)).IsPrincipal)
  refine ⟨inferInstance, fun I hI hI0 => ?_⟩
  rw [IsLocalRing.eq_maximalIdeal (hI.isMaximal hI0), hmax]
  exact Ideal.mem_span_singleton_self _
/-- 证明 aeval T p 属于右端集合。 -/ theorem mvPolyMemIntermediateField (p : MvPolynomial (Fin s) κ) : aeval T p ∈ IntermediateField.adjoin κ (Set.range T) :=
  IntermediateField.algebra_adjoin_le_adjoin κ _
    (by rw [Algebra.adjoin_range_eq_range_aeval]; exact AlgHom.mem_range_self _ p)
/-- 证明 x 属于右端集合。 -/ theorem xMemIntermediateField (hq : Prime q) {x : K} (hx : x ∈ subalgebraAux_263 T hq) :
    x ∈ IntermediateField.adjoin κ (Set.range T) := by
  obtain ⟨a, b, -, hb0Aux, h⟩ := (subalgebraIffMvPoly T hq).1 hx
  rw [eq_div_of_mul_eq hb0Aux h]
  exact div_mem (mvPolyMemIntermediateField T a) (mvPolyMemIntermediateField T b)
/-- 给出 Algebra 的实例。 -/ noncomputable instance (hq : Prime q) : Algebra (subalgebraAux_263 T hq) (IntermediateField.adjoin κ (Set.range T)) :=
  RingHom.toAlgebra
    { toFun := fun x => ⟨x, xMemIntermediateField T hq x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
/-- 给出 IsScalarTower 的实例。 -/ instance (hq : Prime q) : IsScalarTower (subalgebraAux_263 T hq) (IntermediateField.adjoin κ (Set.range T)) K :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
/-- 证明条件 IsFractionRing。 -/ theorem isFractionRingSubalgebra (hq : Prime q) :
    IsFractionRing (subalgebraAux_263 T hq) (IntermediateField.adjoin κ (Set.range T)) := by
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} h => ⟨1, by
    have hxy : (x : K) = y := congrArg ((↑) : IntermediateField.adjoin κ (Set.range T) → K) h
    rw [Subtype.ext hxy]⟩⟩
  · refine IsUnit.mk0 _ fun h => nonZeroDivisors.coe_ne_zero y ?_
    have hy : ((y : subalgebraAux_263 T hq) : K) = 0 := congrArg ((↑) : IntermediateField.adjoin κ (Set.range T) → K) h
    exact Subtype.ext hy
  · obtain ⟨r, hr, t, ht, hz⟩ := IntermediateField.mem_adjoin_iff_div.1 z.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range _).1 hr
    obtain ⟨b, rfl⟩ := (AlgHom.mem_range _).1 ht
    by_cases hb0Aux : aeval T b = 0
    · refine ⟨(0, 1), Subtype.ext ?_⟩
      simp [hz, hb0Aux]
    · refine ⟨(derivationAux_2 T hq a, ⟨derivationAux_2 T hq b, mem_nonZeroDivisors_of_ne_zero fun h => hb0Aux (congrArg Subtype.val h)⟩),
        Subtype.ext ?_⟩
      show (z : K) * aeval T b = aeval T a
      rw [hz, div_mul_cancel₀ _ hb0Aux]
/-- 证明条件 FiniteDimensional。 -/ theorem finiteDimensionalIntermediateField_14 (hK : (⊤ : IntermediateField κ K).FG) (hT : IsTranscendenceBasis κ T) :
    FiniteDimensional (IntermediateField.adjoin κ (Set.range T)) K := by
  obtain ⟨S, hS⟩ := hK
  have := hT.isAlgebraic_field
  have htop : IntermediateField.adjoin (IntermediateField.adjoin κ (Set.range T)) (S : Set K) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x ∈ IntermediateField.adjoin κ (S : Set K) := hS ▸ IntermediateField.mem_top
    exact (IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin _ (S : Set K)) :
      IntermediateField.adjoin κ (S : Set K) ≤
        (IntermediateField.adjoin (IntermediateField.adjoin κ (Set.range T)) (S : Set K)).restrictScalars κ) hx
  have hfd : FiniteDimensional (IntermediateField.adjoin κ (Set.range T))
      (IntermediateField.adjoin (IntermediateField.adjoin κ (Set.range T)) (S : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv.finiteDimensional
/-- 选取 p 等，使所列约束同时成立。 -/ theorem cNotMemSubalgebra (hT : Function.Injective (aeval T : MvPolynomial (Fin s) κ →ₐ[κ] K)) {c : K}
    (hc : c ∈ IntermediateField.adjoin κ (Set.range T)) (hCNotMemAdjoin : c ∉ Algebra.adjoin κ (Set.range T)) :
    ∃ (p : MvPolynomial (Fin s) κ) (hp : Prime p), c ∉ subalgebraAux_263 T hp := by
  let D : Set (MvPolynomial (Fin s) κ) := {b | b ≠ 0 ∧ ∃ a : MvPolynomial (Fin s) κ, c * aeval T b = aeval T a}
  have hD : D.Nonempty := by
    obtain ⟨r, hr, t, ht, hz⟩ := IntermediateField.mem_adjoin_iff_div.1 hc
    rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range _).1 hr
    obtain ⟨b, rfl⟩ := (AlgHom.mem_range _).1 ht
    have hb0Aux : aeval T b ≠ 0 := fun h => hCNotMemAdjoin (by rw [hz, h, div_zero]; exact zero_mem _)
    exact ⟨b, fun h => hb0Aux (by rw [h, map_zero]), a, by rw [hz, div_mul_cancel₀ _ hb0Aux]⟩
  obtain ⟨b, ⟨hb0Aux, a, hab⟩, hminAux⟩ := wellFounded_dvdNotUnit.has_min D hD
  have hbu : ¬ IsUnit b := by
    rintro ⟨u, rfl⟩
    apply hCNotMemAdjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    refine (AlgHom.mem_range _).2 ⟨a * ↑u⁻¹, ?_⟩
    rw [map_mul, ← hab, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  obtain ⟨p, hpi, hpb⟩ := WfDvdMonoid.exists_irreducible_factor hbu hb0Aux
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.1 hpi
  refine ⟨p, hp, fun hcp => ?_⟩
  obtain ⟨a', b', hb', -, hab'⟩ := (subalgebraIffMvPoly T hp).1 hcp
  have key : a * b' = a' * b := hT (by rw [map_mul, map_mul, ← hab, ← hab']; ring)
  obtain ⟨a₁, rfl⟩ : p ∣ a :=
    (hp.dvd_or_dvd (by rw [key]; exact dvd_mul_of_dvd_right hpb a')).resolve_right hb'
  obtain ⟨b₁, rfl⟩ := hpb
  have hp0 : aeval T p ≠ 0 := fun h => hp.ne_zero (hT (h.trans (map_zero _).symm))
  rw [map_mul, map_mul] at hab
  refine hminAux b₁ ⟨right_ne_zero_of_mul hb0Aux, a₁, mul_left_cancel₀ hp0 ?_⟩
    ⟨right_ne_zero_of_mul hb0Aux, p, hpi.not_isUnit, mul_comm _ _⟩
  rw [← hab]
  ring
/-- 选取满足所列约束的 n。 -/ theorem minpolyNotMemAdjoin {ρ : K} (hρ : ¬ IsIntegral (Algebra.adjoin κ (Set.range T)) ρ)
    (isIntegralIntermediateField_3 : IsIntegral (IntermediateField.adjoin κ (Set.range T)) ρ) :
    ∃ n, ((minpoly (IntermediateField.adjoin κ (Set.range T)) ρ).coeff n : K) ∉ Algebra.adjoin κ (Set.range T) := by
  by_contra! h
  apply hρ
  have hlift : (minpoly (IntermediateField.adjoin κ (Set.range T)) ρ).map
      (algebraMap (IntermediateField.adjoin κ (Set.range T)) K) ∈
        Polynomial.lifts (algebraMap (Algebra.adjoin κ (Set.range T)) K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, h n⟩, rfl⟩
  obtain ⟨f, hf, -, hfm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift ((minpoly.monic isIntegralIntermediateField_3).map _)
  refine ⟨f, hfm, ?_⟩
  rw [← Polynomial.eval_map, hf, Polynomial.eval_map_algebraMap, minpoly.aeval]
/-- 排除指定的参数条件。 -/ theorem notIsIntegralSubalgebra (hq : Prime q) [IsIntegrallyClosed (subalgebraAux_263 T hq)] {ρ : K} {n : ℕ}
    (hc : ((minpoly (IntermediateField.adjoin κ (Set.range T)) ρ).coeff n : K) ∉ subalgebraAux_263 T hq) :
    ¬ IsIntegral (subalgebraAux_263 T hq) ρ := by
  intro h
  have := isFractionRingSubalgebra T hq
  apply hc
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' (IntermediateField.adjoin κ (Set.range T)) h,
    Polynomial.coeff_map]
  exact ((minpoly (subalgebraAux_263 T hq) ρ).coeff n).2
end Fractions
section ArithCardCondCarrier
open IsDedekindDomain
/-- 证明条件 CharZeroIntermediateFieldCond_12。 -/ theorem injectiveAeval : CharZeroIntermediateFieldCond_12 := by
  classical
  intro K _ _ κ hK s T hT ρ hρ
  have hinj : Function.Injective (aeval T : MvPolynomial (Fin s) κ →ₐ[κ] K) := hT.1
  have : FiniteDimensional (IntermediateField.adjoin κ (Set.range T)) K := finiteDimensionalIntermediateField_14 T hK hT
  have : Algebra.IsAlgebraic (IntermediateField.adjoin κ (Set.range T)) K := hT.isAlgebraic_field
  have : Algebra.IsSeparable (IntermediateField.adjoin κ (Set.range T)) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨n, hn⟩ := minpolyNotMemAdjoin T hρ (Algebra.IsIntegral.isIntegral ρ)
  obtain ⟨q, hq, hcqImpl⟩ :=
    cNotMemSubalgebra T hinj ((minpoly (IntermediateField.adjoin κ (Set.range T)) ρ).coeff n).2 hn
  obtain ⟨isDiscreteValRingComap_4, hprime⟩ := iNeAlgebraMap T hinj hq
  have := isDiscreteValRingComap_4
  have := isFractionRingSubalgebra T hq
  have hRStrictBound : ¬ IsIntegral (subalgebraAux_263 T hq) ρ := notIsIntegralSubalgebra T hq hcqImpl
  have : IsDedekindDomain (integralClosure (subalgebraAux_263 T hq) K) :=
    integralClosure.isDedekindDomain (subalgebraAux_263 T hq) (IntermediateField.adjoin κ (Set.range T)) K
  have : IsFractionRing (integralClosure (subalgebraAux_263 T hq) K) K :=
    integralClosure.isFractionRing_of_finite_extension (IntermediateField.adjoin κ (Set.range T)) K
  have : Module.Finite (subalgebraAux_263 T hq) (integralClosure (subalgebraAux_263 T hq) K) :=
    IsIntegralClosure.finite (subalgebraAux_263 T hq) (IntermediateField.adjoin κ (Set.range T)) K
      (integralClosure (subalgebraAux_263 T hq) K)
  obtain ⟨v, hvAux⟩ : ∃ v : HeightOneSpectrum (integralClosure (subalgebraAux_263 T hq) K), 1 < v.valuation K ρ := by
    by_contra! h
    obtain ⟨b, hb⟩ := RingHom.mem_range.1 (HeightOneSpectrum.mem_integers_of_valuation_le_one K ρ h)
    exact hRStrictBound (by rw [← hb]; exact b.2)
  have hqv : v.valuation K (aeval T q) < 1 := by
    have hmem : algebraMap (subalgebraAux_263 T hq) (integralClosure (subalgebraAux_263 T hq) K)
        (algebraMap (MvPolynomial (Fin s) κ) (subalgebraAux_263 T hq) q) ∈ v.asIdeal := by
      rw [← Ideal.mem_comap]
      exact hprime _ (by have := v.isPrime; infer_instance) fun h => v.ne_bot (Ideal.eq_bot_of_under_eq_bot h)
    have hval := (v.valuation_lt_one_iff_mem (K := K)
      (algebraMap (subalgebraAux_263 T hq) (integralClosure (subalgebraAux_263 T hq) K)
        (algebraMap (MvPolynomial (Fin s) κ) (subalgebraAux_263 T hq) q))).2 hmem
    exact hval
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := subalgebraAux_263 T hq) (M := integralClosure (subalgebraAux_263 T hq) K)
  refine ⟨q, v.valuation K, subalgebraAux_263 T hq, (integralClosure (subalgebraAux_263 T hq) K).restrictScalars ℚ,
    Finset.univ.image fun i => (g i : K), hq, hvAux, hqv, fun x => ?_, fun x => ?_, fun x => ?_,
    fun b hb => v.valuation_le_one ⟨b, hb⟩, fun x hx => ?_⟩
  · rw [subalgebraIffMvPoly]
    constructor
    · rintro ⟨a, b, hb, -, h⟩
      exact ⟨a, b, hb, h⟩
    · rintro ⟨a, b, hb, h⟩
      exact ⟨a, b, hb, fun h0 => hb (by rw [hinj (h0.trans (map_zero _).symm)]; exact dvd_zero q), h⟩
  · rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Subalgebra.mem_restrictScalars]
    constructor
    · intro hx
      have h1 : (⟨x, hx⟩ : integralClosure (subalgebraAux_263 T hq) K) ∈ Submodule.span (subalgebraAux_263 T hq) (Set.range g) := by
        rw [hg]
        exact Submodule.mem_top
      have h2 := Submodule.mem_map_of_mem (f := (integralClosure (subalgebraAux_263 T hq) K).val.toLinearMap) h1
      rwa [Submodule.map_span, ← Set.range_comp] at h2
    · intro hx
      exact (Submodule.span_le (p := Subalgebra.toSubmodule (integralClosure (subalgebraAux_263 T hq) K))).2
        (by rintro _ ⟨i, rfl⟩; exact (g i).2) hx
  · obtain ⟨a, d, h⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer v x hx.le
    refine ⟨_, a.2, _, (d : integralClosure (subalgebraAux_263 T hq) K).2, ?_, h⟩
    exact le_antisymm (v.valuation_le_one _) (not_lt.1 fun hlt => d.2 ((v.valuation_lt_one_iff_mem _).1 hlt))
end ArithCardCondCarrier
end Arithmetic.V.DerivationCharZeroTheory
end

/- P.M09180 -/
section
namespace Arithmetic.V.DerivationCharZeroTheory
namespace ArithAbelianHeightsCond_15
section Field
variable {A : Type} [Field A] [CharZero A]
/-- 给出 AlgebraicIndependent ℚ y 的充要条件。 -/ theorem algebraicIndependentIff_4 {β : Type} (y : β → A) :
    AlgebraicIndependent (⊥ : IntermediateField ℚ A) y ↔ AlgebraicIndependent ℚ y :=
  ⟨fun h => h.restrictScalars (K := (⊥ : IntermediateField ℚ A)) (algebraMap ℚ _).injective,
    fun h => h.extendScalars _⟩
/-- 给出 IsTranscendenceBasis ℚ y 的充要条件。 -/ theorem isTranscendenceBasisIff {β : Type} (y : β → A) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ A) y ↔ IsTranscendenceBasis ℚ y := by
  unfold IsTranscendenceBasis
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(algebraicIndependentIff_4 y).1 h1, fun s hs hsub =>
      h2 s ((algebraicIndependentIff_4 (fun x : s => (x : A))).2 hs) hsub⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(algebraicIndependentIff_4 y).2 h1, fun s hs hsub =>
      h2 s ((algebraicIndependentIff_4 (fun x : s => (x : A))).1 hs) hsub⟩
/-- 用导子定义 derivationAux_2。 -/ def derivationAux_2 (x : A) : Derivation ℚ A A →ₗ[A] A where
  toFun D := D x
  map_add' _ _ := Derivation.add_apply x
  map_smul' _ _ := rfl
/-- 给出 (∑ i ∈ S, g i • D i) x 的等价表达式。 -/ theorem sumEq_9 {β : Type} (S : Finset β) (g : β → A) (D : β → Derivation ℚ A A) (x : A) :
    (∑ i ∈ S, g i • D i) x = ∑ i ∈ S, g i * D i x := by
  change derivationAux_2 x _ = _
  rw [map_sum]
  simp [derivationAux_2]
end Field
/-- 证明 E (ι x) = ∑ l, E (ι (t l)) * ι (d l x)。 -/ theorem sumEq_206 (ext : CharZeroIntermediateFieldCond_3) {K₀ K : Type} [Field K₀] [CharZero K₀] [Field K] [CharZero K]
    (ι : K₀ →+* K) {β : Type} [Fintype β] [DecidableEq β] (t : β → K₀)
    (ht : IsTranscendenceBasis (⊥ : IntermediateField ℚ K₀) t) (d : β → Derivation ℚ K₀ K₀)
    (hd : DetEqCond ⊥ d t) (E : Derivation ℚ K K) (x : K₀) :
    E (ι x) = ∑ l, E (ι (t l)) * ι (d l x) := by
  letI : Algebra K₀ K := ι.toAlgebra
  let f : K₀ →ₗ[ℚ] K := E.toLinearMap.comp ι.toRatAlgHom.toLinearMap -
    ∑ l, E (ι (t l)) • ι.toRatAlgHom.toLinearMap.comp (d l).toLinearMap
  have hf : ∀ y, f y = E (ι y) - ∑ l, E (ι (t l)) * ι (d l y) := fun y => by simp [f]
  let F : Derivation ℚ K₀ K := Derivation.mk' f fun a b => by
    rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra, hf, hf, hf, map_mul, Derivation.leibniz]
    have hs : ∑ l, E (ι (t l)) * ι (d l (a * b)) =
        ι a * ∑ l, E (ι (t l)) * ι (d l b) + ι b * ∑ l, E (ι (t l)) * ι (d l a) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      ring
    rw [hs, smul_eq_mul, smul_eq_mul]
    ring
  have hF0 : ∀ y, F y = f y := fun y => rfl
  have hF : F = 0 := ext K₀ ⊥ K β t ht F (fun y hy => ?_) (fun i => ?_)
  · have h0 := congrArg (fun G : Derivation ℚ K₀ K => G x) hF
    simp only [hF0, hf, Derivation.zero_apply, sub_eq_zero] at h0
    exact h0
  · obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hy
    exact F.map_algebraMap q
  · rw [hF0, hf]
    simp [hd.2, apply_ite, Finset.sum_ite_eq']
/-- 选取 c 等，使所列约束同时成立。 -/ theorem addEqFinrank {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {s : ℕ} {α : Type} (W : Fin s ⊕ α → V) (hW : LinearIndependent K (W ∘ Sum.inl))
    (hspanA : Submodule.span K (Set.range W) = ⊤) :
    ∃ (c : ℕ) (σ : Fin c → α), c + s = Module.finrank K V ∧
      LinearIndependent K (Sum.elim (W ∘ Sum.inr ∘ σ) (W ∘ Sum.inl)) := by
  classical
  have h0 : LinearIndepOn K W (Set.range Sum.inl) := by
    have h := hW.comp (Equiv.ofInjective (Sum.inl : Fin s → Fin s ⊕ α) Sum.inl_injective).symm
      (Equiv.injective _)
    show LinearIndependent K (fun x : Set.range (Sum.inl : Fin s → Fin s ⊕ α) => W x)
    convert h using 1
    funext x
    simp only [Function.comp_apply, Equiv.apply_ofInjective_symm]
  obtain ⟨b, -, hsbAux, hExistsLinearIndepOnExtensionSubset, hb⟩ := exists_linearIndepOn_extension h0 (Set.subset_univ _)
  have hb' : LinearIndependent K (fun x : b => W x) := hb
  let inrAux_44 := {a : α // Sum.inr a ∈ b}
  haveI : Finite b := hb'.finite
  haveI : Finite inrAux_44 := Finite.of_injective (fun a : inrAux_44 => (⟨Sum.inr a.1, a.2⟩ : b))
    (fun x y h => Subtype.ext (Sum.inr_injective (congrArg Subtype.val h)))
  letI : Fintype inrAux_44 := Fintype.ofFinite inrAux_44
  let hValueNonneg_29 : Fin (Fintype.card inrAux_44) ≃ inrAux_44 := (Fintype.equivFin inrAux_44).symm
  let g : Fin (Fintype.card inrAux_44) ⊕ Fin s → b :=
    Sum.elim (fun i => ⟨Sum.inr (hValueNonneg_29 i).1, (hValueNonneg_29 i).2⟩) (fun j => ⟨Sum.inl j, hsbAux ⟨j, rfl⟩⟩)
  have hg : Function.Injective g := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (hValueNonneg_29.injective (Subtype.ext (Sum.inr_injective (congrArg Subtype.val h))))
    · exact absurd (congrArg Subtype.val h) Sum.inr_ne_inl
    · exact absurd (congrArg Subtype.val h) Sum.inl_ne_inr
    · exact congrArg Sum.inr (Sum.inl_injective (congrArg Subtype.val h))
  have hfam : Sum.elim (W ∘ Sum.inr ∘ fun i => (hValueNonneg_29 i).1) (W ∘ Sum.inl) = (fun x : b => W x) ∘ g := by
    funext k
    cases k <;> rfl
  have hind : LinearIndependent K (Sum.elim (W ∘ Sum.inr ∘ fun i => (hValueNonneg_29 i).1) (W ∘ Sum.inl)) := by
    rw [hfam]
    exact hb'.comp g hg
  refine ⟨Fintype.card inrAux_44, fun i => (hValueNonneg_29 i).1, le_antisymm ?_ ?_, hind⟩
  · simpa using hind.fintype_card_le_finrank
  · have htop : Submodule.span K (Set.range (Sum.elim (W ∘ Sum.inr ∘ fun i => (hValueNonneg_29 i).1) (W ∘ Sum.inl))) = ⊤ := by
      rw [eq_top_iff, ← hspanA, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      refine Submodule.span_mono ?_ (hExistsLinearIndepOnExtensionSubset ⟨x, Set.mem_univ _, rfl⟩)
      rintro _ ⟨y, hy, rfl⟩
      rcases y with j | a
      · exact ⟨Sum.inr j, rfl⟩
      · refine ⟨Sum.inl (hValueNonneg_29.symm ⟨a, hy⟩), ?_⟩
        simp
    have h := finrank_range_le_card (R := K)
      (b := Sum.elim (W ∘ Sum.inr ∘ fun i => (hValueNonneg_29 i).1) (W ∘ Sum.inl))
    rw [Set.finrank, htop, finrank_top] at h
    simpa using h
/-- 给出 matrixDet E (ι ∘ u ∘ e) 的等价表达式。 -/ theorem matrixEq_404 {K₀ K : Type} [Field K₀] [CharZero K₀] [Field K] [CharZero K] (ι : K₀ →+* K)
    {n : ℕ} {carrierAux_36 : Type} [Fintype carrierAux_36] [DecidableEq carrierAux_36] (e : carrierAux_36 ≃ Fin n)
    (evalEqPoly : Fin n → Derivation ℚ K₀ K₀) (E : carrierAux_36 → Derivation ℚ K K) (M : carrierAux_36 → Fin n → K)
    (hM : ∀ k x, E k (ι x) = ∑ j, M k j * ι (evalEqPoly j x)) (u : Fin n → K₀) :
    matrixDet E (ι ∘ u ∘ e) = (Matrix.of fun i k => M k (e i)).det * ι (matrixDet evalEqPoly u) := by
  have hmat : (Matrix.of fun i k => E k ((ι ∘ u ∘ e) i) / (ι ∘ u ∘ e) i) =
      ((Matrix.of fun i j => evalEqPoly j (u i) / u i).map ι).submatrix e e * Matrix.of fun i k => M k (e i) := by
    ext i k
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply, Function.comp_apply,
      hM, map_div₀]
    rw [Finset.sum_div]
    exact (Fintype.sum_equiv e _ _ fun x => by ring).symm
  unfold matrixDet
  rw [hmat, Matrix.det_mul, Matrix.det_submatrix_equiv_self, RingHom.map_det, RingHom.mapMatrix_apply, mul_comm]
/-- 证明左端非零。 -/ theorem matrixNeZero_23 {K₀ K : Type} [Field K₀] [CharZero K₀] [Field K] [CharZero K]
    (ι : K₀ →+* K) {n : ℕ} {carrierAux_36 β : Type} [Fintype carrierAux_36] [DecidableEq carrierAux_36] [Fintype β] (e : carrierAux_36 ≃ Fin n)
    (evalEqPoly : Fin n → Derivation ℚ K₀ K₀) (E : carrierAux_36 → Derivation ℚ K K) (M : carrierAux_36 → Fin n → K)
    (hM : ∀ k x, E k (ι x) = ∑ j, M k j * ι (evalEqPoly j x)) (t : β → K₀)
    (hV : LinearIndependent K fun k l => E k (ι (t l))) :
    (Matrix.of fun i k => M k (e i)).det ≠ 0 := by
  have hcol : LinearIndependent K (Matrix.of fun i k => M k (e i)).col := by
    refine LinearIndependent.of_comp (Matrix.of fun l i => ι (evalEqPoly (e i) (t l))).mulVecLin ?_
    convert hV using 1
    funext k l
    simp only [Function.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.col_apply,
      Matrix.of_apply, hM]
    exact Fintype.sum_equiv e _ _ fun i => mul_comm _ _
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hcol)).ne_zero
end ArithAbelianHeightsCond_15
open ArithAbelianHeightsCond_15 in
/-- 证明条件 ArithCond_515。 -/ theorem dualExistsIsTranscendenceBasis : ArithCond_515 := by
  intro dual ext K _ _ κ K₀ _ _ _ hκ ι n s evalEqPoly T D hT hD
  obtain ⟨t0, ht0Aux⟩ := exists_isTranscendenceBasis (⊥ : IntermediateField ℚ K₀) K₀
  classical
  obtain ⟨d, hd⟩ := dual K₀ ⊥ t0 Subtype.val ht0Aux
  have hLinearIndependentGtAeval : LinearIndependent K₀ d := by
    refine linearIndependent_iff'.2 fun S g hg i hi => ?_
    have h := congrArg (fun D0Aux : Derivation ℚ K₀ K₀ => D0Aux (i : K₀)) hg
    simpa [sumEq_9, hd.2, hi] using h
  haveI : Module.Finite K₀ (Derivation ℚ K₀ K₀) := Module.Finite.of_basis evalEqPoly
  haveI : Finite t0 := hLinearIndependentGtAeval.finite
  letI : Fintype t0 := Fintype.ofFinite t0
  have hcard : Fintype.card t0 = n := by
    refine le_antisymm ?_ ?_
    · simpa [Module.finrank_eq_card_basis evalEqPoly] using hLinearIndependentGtAeval.fintype_card_le_finrank
    · have hspImpl : Submodule.span K₀ (Set.range d) = ⊤ := by
        refine Submodule.eq_top_iff'.2 fun D0Aux => ?_
        have hD0 : D0Aux = ∑ l : t0, D0Aux (l : K₀) • d l := Derivation.ext fun x => by
          rw [sumEq_9]
          simpa using sumEq_206 ext (RingHom.id K₀) Subtype.val ht0Aux d hd D0Aux x
        rw [hD0]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      have h := finrank_range_le_card (R := K₀) (b := d)
      rwa [Set.finrank, hspImpl, finrank_top, Module.finrank_eq_card_basis evalEqPoly, Fintype.card_fin] at h
  haveI : Algebra.EssFiniteType ℚ κ := IntermediateField.essFiniteType_iff.2 hκ
  obtain ⟨sτ, hDivMulCancelEq⟩ := IntermediateField.exists_finset_maximalFor_isTranscendenceBasis_separableClosure ℚ κ
  have hτ : IsTranscendenceBasis ℚ (Subtype.val : ↥(sτ : Set κ) → κ) := by
    have h := hDivMulCancelEq.1
    beta_reduce at h
    exact h
  have hτ' := (isTranscendenceBasisIff _).2 hτ
  obtain ⟨hSumEq_6, hAlgebraMapEqBy_4⟩ := dual κ ⊥ (sτ : Set κ) Subtype.val hτ'
  let B : Fin s ⊕ (sτ : Set κ) → K := Sum.elim (ι ∘ T) (algebraMap κ K ∘ Subtype.val)
  have hB : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) B :=
    (isTranscendenceBasisIff _).2 (hτ.sumElim_comp hT)
  obtain ⟨D2, hD2Aux⟩ := dual K ⊥ (Fin s ⊕ (sτ : Set κ)) B hB
  have hbalanced : ∀ j i, D j (ι (T i)) = if j = i then 1 else 0 := hD.2
  have hAlgebraMapEq_35 : ∀ j, ∀ x ∈ κ, D j x = 0 := hD.1
  have hInlEqDerivation : ∀ j, D2 (Sum.inl j) = D j := fun j => Derivation.ext fun x => by
    have h := sumEq_206 ext (RingHom.id K) B hB D2 hD2Aux (D j) x
    rw [Fintype.sum_sum_type] at h
    simpa [B, hbalanced, hAlgebraMapEq_35] using h.symm
  have hpres : ∀ b, ArithCond_47 κ (D2 (Sum.inr b)) := fun b x hx => by
    have h := sumEq_206 ext (algebraMap κ K) Subtype.val hτ' hSumEq_6 hAlgebraMapEqBy_4 (D2 (Sum.inr b)) ⟨x, hx⟩
    have hb : ∀ b' : (sτ : Set κ), D2 (Sum.inr b) (algebraMap κ K (b' : κ)) = if b = b' then 1 else 0 :=
      fun b' => by simpa [B] using hD2Aux.2 (Sum.inr b) (Sum.inr b')
    simp only [hb, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    have hx' : algebraMap κ K ⟨x, hx⟩ = x := rfl
    rw [hx'] at h
    rw [h]
    exact (hSumEq_6 b ⟨x, hx⟩).2
  have hti : AlgebraicIndependent ℚ (fun l : t0 => ι l) :=
    ((isTranscendenceBasisIff _).1 ht0Aux).1.map' (f := ι.toRatAlgHom) ι.injective
  obtain ⟨B', hHB_2, hB'⟩ :=
    exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range fun l : t0 => ι l) hti.to_subtype_range
  obtain ⟨IsHomogCond, detFinThree_13⟩ := dual K ⊥ B' Subtype.val ((isTranscendenceBasisIff _).2 hB')
  let AnalyticKronecker : t0 → Derivation ℚ K K := fun l => IsHomogCond ⟨ι l, hHB_2 ⟨l, rfl⟩⟩
  have hNormLeMul : ∀ l m : t0, AnalyticKronecker l (ι m) = if l = m then 1 else 0 := fun l m => by
    have h := detFinThree_13.2 ⟨ι l, hHB_2 ⟨l, rfl⟩⟩ ⟨ι m, hHB_2 ⟨m, rfl⟩⟩
    by_cases hlm : l = m
    · subst hlm
      simp only [if_pos rfl]
      simpa using h
    · rw [if_neg hlm]
      rw [if_neg fun h' => hlm (Subtype.ext (ι.injective (congrArg Subtype.val h')))] at h
      exact h
  let V : Derivation ℚ K K → t0 → K := fun E l => E (ι l)
  let W : Fin s ⊕ (sτ : Set κ) → t0 → K := fun g => V (D2 g)
  have hexpAux : ∀ E : Derivation ℚ K K, V E = ∑ g, E (B g) • W g := fun E => funext fun m => by
    have h := sumEq_206 ext (RingHom.id K) B hB D2 hD2Aux E (ι m)
    simpa [V, W, Finset.sum_apply] using h
  have hspanA : Submodule.span K (Set.range W) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    have hvAux : v = ∑ l, v l • V (AnalyticKronecker l) := by
      funext m
      simp [V, hNormLeMul, Finset.sum_apply]
    rw [hvAux]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [hexpAux]
    exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  have hWl : LinearIndependent K (W ∘ Sum.inl) := by
    refine linearIndependent_iff'.2 fun S a ha i hi => ?_
    have h1 : ∀ l : t0, ∑ j ∈ S, a j * D j (ι l) = 0 := fun l => by
      have := congrFun ha l
      simpa [W, V, hInlEqDerivation, Finset.sum_apply] using this
    have h2 : ∑ j ∈ S, a j * D j (ι (T i)) = 0 := by
      have hc : ∀ j, D j (ι (T i)) = ∑ l : t0, D j (ι l) * ι (d l (T i)) := fun j =>
        sumEq_206 ext ι Subtype.val ht0Aux d hd (D j) (T i)
      simp_rw [hc, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, h1]
    simpa [hbalanced, hi] using h2
  obtain ⟨c, σ, hcs, hli⟩ := addEqFinrank W hWl hspanA
  rw [Module.finrank_fintype_fun_eq_card, hcard] at hcs
  let δ : Fin c → Derivation ℚ K K := fun a => D2 (Sum.inr (σ a))
  let e : Fin c ⊕ Fin s ≃ Fin n := finSumFinEquiv.trans (finCongr hcs)
  let M : Fin c ⊕ Fin s → Fin n → K := fun k j => ∑ l : t0, Sum.elim δ D k (ι l) * ι (evalEqPoly.repr (d l) j)
  have hdx : ∀ l x, d l x = ∑ j, evalEqPoly.repr (d l) j * evalEqPoly j x := fun l x => by
    conv_lhs => rw [← evalEqPoly.sum_repr (d l)]
    exact sumEq_9 _ _ _ x
  have hM : ∀ k x, Sum.elim δ D k (ι x) = ∑ j, M k j * ι (evalEqPoly j x) := fun k x => by
    rw [sumEq_206 ext ι Subtype.val ht0Aux d hd (Sum.elim δ D k) x]
    simp only [M, hdx, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hV : LinearIndependent K fun k (l : t0) => Sum.elim δ D k (ι l) := by
    convert hli using 1
    funext k
    rcases k with a | j
    · rfl
    · simp [W, V, hInlEqDerivation]
  exact ⟨c, e, δ, _, matrixNeZero_23 ι e evalEqPoly _ M hM Subtype.val hV, fun a => hpres _,
    fun u => matrixEq_404 ι e evalEqPoly _ M hM u⟩
end Arithmetic.V.DerivationCharZeroTheory
end

/- P.M36050 -/
section
namespace Arithmetic.V.DerivationCharZeroTheory
section Local
variable {K : Type} [Field K] [CharZero K]
/-- 证明 d (y * z) / (y * z) = d y / y + d z / z。 -/ theorem mulEqAdd_38 (d : Derivation ℚ K K) {y z : K} (hy : y ≠ 0) (hz : z ≠ 0) :
    d (y * z) / (y * z) = d y / y + d z / z := by
  rw [div_add_div _ _ hy hz, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring
/-- 归纳得 d (y ^ n) / y ^ n = n * (d y / y)。 -/ theorem powEqMul_62 (d : Derivation ℚ K K) {y : K} (hy : y ≠ 0) (n : ℕ) :
    d (y ^ n) / y ^ n = n * (d y / y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mulEqAdd_38 d (pow_ne_zero n hy) hy, ih]
    push_cast
    ring
/-- 证明 d y⁻¹ / y⁻¹ = -(d y / y)。 -/ theorem invNeZeroMulInvCancelEq (d : Derivation ℚ K K) {y : K} (hy : y ≠ 0) :
    d y⁻¹ / y⁻¹ = -(d y / y) := by
  have h := mulEqAdd_38 d hy (inv_ne_zero hy)
  rw [mul_inv_cancel₀ hy, Derivation.map_one_eq_zero, zero_div] at h
  linear_combination -h
/-- 证明 d (y ^ n) / y ^ n = n * (d y / y)。 -/ theorem powEqMul_23 (d : Derivation ℚ K K) {y : K} (hy : y ≠ 0) (n : ℤ) :
    d (y ^ n) / y ^ n = n * (d y / y) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    exact powEqMul_62 d hy k
  | negSucc k =>
    rw [zpow_negSucc, invNeZeroMulInvCancelEq d (pow_ne_zero _ hy), powEqMul_62 d hy, Int.cast_negSucc]
    push_cast
    ring
/-- 证明 v (r : K) = 1。 -/ theorem oneEq_95 (v : Valuation K (WithZero (Multiplicative ℤ))) (B : Subalgebra ℚ K)
    (hB : ∀ b ∈ B, v b ≤ 1) (r : ℚ) (hr : r ≠ 0) : v (r : K) = 1 := by
  have h1 : v (r : K) ≤ 1 := hB _ (by simpa using B.algebraMap_mem r)
  have h2 : v ((r : K)⁻¹) ≤ 1 := by
    simpa using hB _ (B.algebraMap_mem r⁻¹)
  apply le_antisymm h1
  calc (1 : WithZero (Multiplicative ℤ)) = v ((r : K) * (r : K)⁻¹) := by
        rw [mul_inv_cancel₀ (by exact_mod_cast hr), map_one]
    _ = v (r : K) * v ((r : K)⁻¹) := map_mul v _ _
    _ ≤ v (r : K) * 1 := mul_le_mul_right h2 _
    _ = v (r : K) := mul_one _
/-- 选取满足所列约束的 a。 -/ theorem maxEq_169 (v : Valuation K (WithZero (Multiplicative ℤ))) (B : Subalgebra ℚ K)
    (hB : ∀ b ∈ B, v b ≤ 1) (hunit : ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) (d : Derivation ℚ K K)
    {q : K} (hq0Aux : q ≠ 0) (hq : v q < 1) (hDLtQ : d q = 0) {x : K} (hx : x ≠ 0) :
    ∃ a ∈ B, ∃ b ∈ B, v a = 1 ∧ v b = 1 ∧ v (d x / x) ≤ max (v (d a)) (v (d b)) := by
  obtain ⟨α, hα⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr hx)
  obtain ⟨β, hβ⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr hq0Aux)
  have hLtLtLeft : Multiplicative.toAdd β < 0 := by
    have h : (β : WithZero (Multiplicative ℤ)) < ((1 : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
      rw [WithZero.coe_one, hβ]
      exact hq
    exact WithZero.coe_lt_coe.mp h
  have hw : v (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) = 1 := by
    rw [map_mul, map_zpow₀, map_zpow₀, ← hα, ← hβ, ← WithZero.coe_zpow, ← WithZero.coe_zpow, ← WithZero.coe_mul,
      ← WithZero.coe_one, WithZero.coe_inj]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_zpow, toAdd_one, smul_eq_mul]
    ring
  obtain ⟨a, ha, b, hb, hvb, hab⟩ := hunit _ hw
  have hb0Aux : b ≠ 0 := (Valuation.ne_zero_iff v).mp (by rw [hvb]; exact one_ne_zero)
  have hva : v a = 1 := by rw [← hab, map_mul, hw, hvb, one_mul]
  have ha0 : a ≠ 0 := (Valuation.ne_zero_iff v).mp (by rw [hva]; exact one_ne_zero)
  have hxe : x ^ (-Multiplicative.toAdd β) ≠ 0 := zpow_ne_zero _ hx
  have hqe : q ^ Multiplicative.toAdd α ≠ 0 := zpow_ne_zero _ hq0Aux
  have hkeyAux : d (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) /
      (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) = ((-Multiplicative.toAdd β : ℤ) : K) * (d x / x) := by
    rw [mulEqAdd_38 d hxe hqe, powEqMul_23 d hx, powEqMul_23 d hq0Aux, hDLtQ]
    simp
  have hquot : x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α = a * b⁻¹ := by
    rw [← hab, mul_assoc, mul_inv_cancel₀ hb0Aux, mul_one]
  have hE : v ((-Multiplicative.toAdd β : ℤ) : K) = 1 := by
    have h := oneEq_95 v B hB ((-Multiplicative.toAdd β : ℤ) : ℚ) (by exact_mod_cast (by omega))
    rwa [Rat.cast_intCast] at h
  refine ⟨a, ha, b, hb, hva, hvb, ?_⟩
  calc v (d x / x) = v (((-Multiplicative.toAdd β : ℤ) : K) * (d x / x)) := by rw [map_mul, hE, one_mul]
    _ = v (d a / a - d b / b) := by
        rw [← hkeyAux, hquot, mulEqAdd_38 d ha0 (inv_ne_zero hb0Aux), invNeZeroMulInvCancelEq      d hb0Aux]
        ring_nf
    _ ≤ max (v (d a / a)) (v (d b / b)) := Valuation.map_sub v _ _
    _ = max (v (d a)) (v (d b)) := by rw [map_div₀, map_div₀, hva, hvb, div_one, div_one]
/-- 归纳得 Polynomial.aeval u f ∈ B。 -/ theorem polynomialMemL (R B : Subalgebra ℚ K) (hAlgebraMapMemO : R ≤ B) {u : K} (hu : u ∈ B) (f : Polynomial R) :
    Polynomial.aeval u f ∈ B := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
  | monomial n c => rw [Polynomial.aeval_monomial]; exact B.mul_mem (hAlgebraMapMemO c.2) (B.pow_mem hu n)
/-- 以 1 作为左端的上界。 -/ theorem polynomialLeOne (v : Valuation K (WithZero (Multiplicative ℤ))) (R : Subalgebra ℚ K)
    (d : Derivation ℚ K K) (hR : ∀ r ∈ R, v (d r) ≤ 1) {u : K} (hu : v u ≤ 1) (f : Polynomial R) :
    v (d (Polynomial.aeval u f) - Polynomial.aeval u (Polynomial.derivative f) * d u) ≤ 1 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : d (Polynomial.aeval u (p + q)) - Polynomial.aeval u (Polynomial.derivative (p + q)) * d u =
        (d (Polynomial.aeval u p) - Polynomial.aeval u (Polynomial.derivative p) * d u) +
        (d (Polynomial.aeval u q) - Polynomial.aeval u (Polynomial.derivative q) * d u) := by
      simp only [map_add]
      ring
    rw [e]
    exact (Valuation.map_add v _ _).trans (max_le hp hq)
  | monomial n c =>
    have hc : algebraMap R K c = (c : K) := rfl
    rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul (algebraMap R K), map_natCast (algebraMap R K), hc]
    have e : d ((c : K) * u ^ n) - (c : K) * (n : K) * u ^ (n - 1) * d u = u ^ n * d (c : K) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
    rw [e, map_mul, map_pow]
    exact (mul_le_mul' (pow_le_one' hu n) (hR _ c.2)).trans_eq (one_mul 1)
/-- 选取 u' 使 v u' = 1。 -/ theorem existsPolyNatDegree_4 (v : Valuation K (WithZero (Multiplicative ℤ))) (R B : Subalgebra ℚ K)
    (hAlgebraMapMemO : R ≤ B) (hB : ∀ b ∈ B, v b ≤ 1) (hint : ∀ b ∈ B, IsIntegral R b)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) (d : Derivation ℚ K K)
    (hR : ∀ r ∈ R, v (d r) ≤ 1) {q : K} (hq0Aux : q ≠ 0) (hq : v q < 1) (hDLtQ : d q = 0)
    {u : K} (hu : u ∈ B) (hvu : v u = 1) (hdu : 1 < v (d u)) :
    ∃ u' ∈ B, v u' = 1 ∧ v (d u) < v (d u') := by
  classical
  have hex : ∃ n, ∃ f : Polynomial R, f.natDegree ≤ n ∧ v (f.coeff n : K) = 1 ∧ v (Polynomial.aeval u f) < 1 := by
    obtain ⟨p, hpmAux, hp⟩ := hint u hu
    refine ⟨p.natDegree, p, le_rfl, ?_, ?_⟩
    · rw [Polynomial.coeff_natDegree, hpmAux.leadingCoeff]
      simp
    · rw [Polynomial.aeval_def, hp, map_zero]
      exact zero_lt_one
  have hspec := Nat.find_spec hex
  have hminAux : ∀ m < Nat.find hex, ¬ ∃ f : Polynomial R, f.natDegree ≤ m ∧ v (f.coeff m : K) = 1 ∧
      v (Polynomial.aeval u f) < 1 := fun m hm => Nat.find_min hex hm
  generalize Nat.find hex = n at hspec hminAux
  obtain ⟨f, hfnImpl, hfc, hfu⟩ := hspec
  cases n with
  | zero =>
    exfalso
    rw [Polynomial.eq_C_of_natDegree_le_zero hfnImpl, Polynomial.aeval_C] at hfu
    exact (ne_of_lt hfu) hfc
  | succ k =>
    have hdegAux : (Polynomial.derivative f).natDegree ≤ k :=
      (Polynomial.natDegree_derivative_le f).trans (by omega)
    have hlead : v ((Polynomial.derivative f).coeff k : K) = 1 := by
      rw [Polynomial.coeff_derivative]
      have e : ((f.coeff (k + 1) * ((k : R) + 1) : R) : K) = (f.coeff (k + 1) : K) * (((k + 1 : ℕ) : ℚ) : K) := by
        push_cast
        ring
      rw [e, map_mul, hfc, oneEq_95 v B hB _ (by positivity), one_mul]
    have hPolyEq_13 : v (Polynomial.aeval u (Polynomial.derivative f)) = 1 :=
      le_antisymm (hB _ (polynomialMemL R B hAlgebraMapMemO hu _))
        (not_lt.mp fun h => hminAux k (Nat.lt_succ_self k) ⟨_, hdegAux, hlead, h⟩)
    have hsub := polynomialLeOne v R d hR (le_of_eq hvu) f
    have hprodA : v (Polynomial.aeval u (Polynomial.derivative f) * d u) = v (d u) := by
      rw [map_mul, hPolyEq_13, one_mul]
    have hlt : v (d (Polynomial.aeval u f) - Polynomial.aeval u (Polynomial.derivative f) * d u) <
        v (Polynomial.aeval u (Polynomial.derivative f) * d u) := hsub.trans_lt (by rw [hprodA]; exact hdu)
    have hDistStrictBound : v (d (Polynomial.aeval u f)) = v (d u) := by
      calc v (d (Polynomial.aeval u f))
          = v ((d (Polynomial.aeval u f) - Polynomial.aeval u (Polynomial.derivative f) * d u) +
              Polynomial.aeval u (Polynomial.derivative f) * d u) := by rw [sub_add_cancel]
        _ = max (v (d (Polynomial.aeval u f) - Polynomial.aeval u (Polynomial.derivative f) * d u))
              (v (Polynomial.aeval u (Polynomial.derivative f) * d u)) :=
            Valuation.map_add_of_distinct_val v (ne_of_lt hlt)
        _ = v (d u) := by rw [max_eq_right (le_of_lt hlt), hprodA]
    have hZeroLtOneDistinct_2 : v (d u) ≠ 0 := (zero_lt_one.trans hdu).ne'
    have hz0Aux : Polynomial.aeval u f ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero] at hDistStrictBound
      exact hZeroLtOneDistinct_2 hDistStrictBound.symm
    have hPolyEqLtOfLeOfNe : 0 < v (Polynomial.aeval u f) := lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff v).mpr hz0Aux))
    have hgt : v (d u) < v (d (Polynomial.aeval u f) / Polynomial.aeval u f) := by
      rw [map_div₀, hDistStrictBound, lt_div_iff₀ hPolyEqLtOfLeOfNe]
      exact mul_lt_of_lt_one_right (zero_lt_one.trans hdu) hfu
    obtain ⟨a, ha, b, hb, hva, hvb, hle⟩ :=
      maxEq_169 v B hB hunit d hq0Aux hq hDLtQ hz0Aux
    rcases le_max_iff.mp hle with h | h
    · exact ⟨a, ha, hva, hgt.trans_le h⟩
    · exact ⟨b, hb, hvb, hgt.trans_le h⟩
/-- 以 y 作为左端的上界。 -/ theorem multiplicativeLeY {j : ℤ} {y : WithZero (Multiplicative ℤ)}
    (h : ((Multiplicative.ofAdd j : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) < y) :
    ((Multiplicative.ofAdd (j + 1) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ≤ y := by
  obtain ⟨γ, rfl⟩ := WithZero.ne_zero_iff_exists.mp ((WithZero.zero_lt_coe _).trans h).ne'
  have h' : j < Multiplicative.toAdd γ := WithZero.coe_lt_coe.mp h
  have h'' : j + 1 ≤ Multiplicative.toAdd γ := by omega
  exact WithZero.coe_le_coe.mpr h''
end Local
/-- 证明条件 CharZeroValCond_2。 -/ theorem hunitNotLt : CharZeroValCond_2 := by
  intro K _ _ v R B hAlgebraMapMemO hB hint hunit d hR hN q hq0Aux hq hDLtQ x
  refine not_lt.mp fun hcon => ?_
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hcon
  obtain ⟨a, ha, b, hb, hva, hvb, hle⟩ := maxEq_169 v B hB hunit d hq0Aux hq hDLtQ hx
  obtain ⟨u0, hu0, hValueDistinct, hZeroLtOneDistinct_2⟩ : ∃ u ∈ B, v u = 1 ∧ 1 < v (d u) := by
    rcases lt_max_iff.mp (hcon.trans_le hle) with h | h
    · exact ⟨a, ha, hva, h⟩
    · exact ⟨b, hb, hvb, h⟩
  have hValueNonneg_35 : ∀ n : ℕ, ∃ u ∈ B, v u = 1 ∧
      ((Multiplicative.ofAdd ((n : ℤ) + 1) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ≤ v (d u) := by
    intro n
    induction n with
    | zero =>
      refine ⟨u0, hu0, hValueDistinct, ?_⟩
      have h := multiplicativeLeY (j := 0) (y := v (d u0)) (by rwa [ofAdd_zero, WithZero.coe_one])
      rwa [Nat.cast_zero]
    | succ n ih =>
      obtain ⟨u, hu, hvu, hle⟩ := ih
      have h1 : (1 : WithZero (Multiplicative ℤ)) < v (d u) := by
        refine lt_of_lt_of_le ?_ hle
        rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt]
        omega
      obtain ⟨u', hu', hValEq_18, hlt⟩ := existsPolyNatDegree_4 v R B hAlgebraMapMemO hB hint hunit d hR hq0Aux hq hDLtQ hu hvu h1
      refine ⟨u', hu', hValEq_18, ?_⟩
      rw [Nat.cast_succ]
      exact multiplicativeLeY (hle.trans_lt hlt)
  obtain ⟨N, hN⟩ := hN
  have inlInr : N ≠ 0 := by
    intro h0
    obtain ⟨u, hu, -, hle⟩ := hValueNonneg_35 0
    have h := hle.trans (hN u hu)
    rw [h0] at h
    exact absurd h (not_le.mpr (WithZero.zero_lt_coe _))
  obtain ⟨γ, rfl⟩ := WithZero.ne_zero_iff_exists.mp inlInr
  obtain ⟨u, hu, -, hle⟩ := hValueNonneg_35 (Multiplicative.toAdd γ).toNat
  have h : (((Multiplicative.toAdd γ).toNat : ℕ) : ℤ) + 1 ≤ Multiplicative.toAdd γ :=
    WithZero.coe_le_coe.mp (hle.trans (hN u hu))
  have h2 := Int.self_le_toNat (Multiplicative.toAdd γ)
  omega
end Arithmetic.V.DerivationCharZeroTheory
end

/- P.M70224 -/
section
namespace Arithmetic.V.DerivationCharZeroTheory
open MvPolynomial
/-- 选取 i 使 ¬ q ∣ pderiv i q。 -/ theorem pderivDivisibility_4 {σ k : Type} [Field k] [CharZero k] {q : MvPolynomial σ k} (hq : Prime q) :
    ∃ i, ¬ q ∣ pderiv i q := by
  classical
  have hq0Aux : q ≠ 0 := hq.ne_zero
  obtain ⟨i, hi⟩ : ∃ i, 0 < degreeOf i q := by
    by_contra h
    push Not at h
    have hc : q = C (q.coeff 0) := by
      ext m
      rw [coeff_C]
      split_ifs with hm
      · subst hm; rfl
      · by_contra hc
        apply hm
        ext j
        have h1 := monomial_le_degreeOf j (mem_support_iff.mpr hc)
        have h2 := h j
        show (0 : ℕ) = m j
        omega
    have h0 : q.coeff 0 ≠ 0 := fun h0 => hq0Aux (by rw [hc, h0, map_zero])
    apply hq.not_isUnit
    rw [hc]
    exact (Ne.isUnit h0).map C
  obtain ⟨m, hm, hmi⟩ : ∃ m ∈ q.support, degreeOf i q ≤ m i := by
    by_contra h
    push Not at h
    exact lt_irrefl _ ((degreeOf_lt_iff hi).mpr h)
  have hmqAux : q.coeff m ≠ 0 := mem_support_iff.mp hm
  have hm' : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
    ext j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · omega
  have hd0Aux : pderiv i q ≠ 0 := by
    intro h
    have h1 : (pderiv i q).coeff (m - Finsupp.single i 1) = 0 := by rw [h]; simp
    rw [coeff_pderiv, hm'] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hmqAux h2
    · exact Nat.cast_add_one_ne_zero _ h2
  have hlt : degreeOf i (pderiv i q) < degreeOf i q := by
    rw [degreeOf_lt_iff hi]
    intro m' hHmEq
    have h1 : (pderiv i q).coeff m' ≠ 0 := mem_support_iff.mp hHmEq
    rw [coeff_pderiv] at h1
    have h3 := monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul h1))
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h3
    omega
  refine ⟨i, fun ⟨r, hr⟩ => ?_⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact hd0Aux hr
  have h1 := degreeOf_mul_eq (n := i) hq0Aux hr0
  rw [← hr] at h1
  omega
/-- 证明整性。 -/ theorem isIntegralAux_5 {K κ : Type} [Field K] [CharZero K] [Field κ] [Algebra κ K] {S₁ : Subalgebra κ K}
    {S₂ : Subalgebra ℚ K} (h : ∀ x ∈ S₁, x ∈ S₂) {y : K} (hy : IsIntegral S₁ y) : IsIntegral S₂ y := by
  obtain ⟨p, hp, hpy⟩ := hy
  let f : S₁ →+* S₂ :=
    { toFun := fun x => ⟨x, h x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨p.map f, hp.map f, ?_⟩
  have hf : (algebraMap S₂ K).comp f = algebraMap S₁ K := RingHom.ext fun _ => rfl
  rw [Polynomial.eval₂_map, hf]
  exact hpy
/-- 给出 (∑ j ∈ S, c j • D j) x 的等价表达式。 -/ theorem sumEq_122 {K ι : Type} [Field K] [CharZero K] (S : Finset ι) (c : ι → K)
    (D : ι → Derivation ℚ K K) (x : K) : (∑ j ∈ S, c j • D j) x = ∑ j ∈ S, c j * D j x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]
/-- 证明条件 ArithCond_526。 -/ theorem dualLoc : ArithCond_526 := by
  intro dual loc norm pole K _ _ κ hfg A hA ρ hρ
  obtain ⟨s, T, hT, hMulNonneg_2, realAux_71⟩ := norm K κ hfg A hA ρ hρ
  obtain ⟨q, v, R, B, e, hq, shiftAux_7, polynomialAeval_26, hR, hB, hBe, integralClosureAdjoin, hunit⟩ := pole K κ hfg s T hT ρ realAux_71
  obtain ⟨D, hValueEqZero_19, hbalanced⟩ := dual K κ (Fin s) T hT
  have hinj : ∀ p : MvPolynomial (Fin s) κ, aeval T p = 0 → p = 0 := fun p h =>
    hT.1 (h.trans (map_zero _).symm)
  have hNeA : ∀ b : MvPolynomial (Fin s) κ, ¬ q ∣ b → aeval T b ≠ 0 := fun b hb h =>
    hb (by rw [hinj b h]; exact dvd_zero q)
  have hAevalEq_49 : ∀ p : MvPolynomial (Fin s) κ, aeval T p ∈ R := fun p =>
    (hR _).mpr ⟨p, 1, fun h => hq.not_isUnit (isUnit_of_dvd_one h), by rw [map_one, mul_one]⟩
  have numberFieldHouse_3 : ∀ b : MvPolynomial (Fin s) κ, ¬ q ∣ b → (aeval T b)⁻¹ ∈ R := fun b hb =>
    (hR _).mpr ⟨1, b, hb, by rw [map_one, inv_mul_cancel₀ (hNeA b hb)]⟩
  have hAlgebraMapMemO : R ≤ B := fun r hr => (hB r).mpr (isIntegral_algebraMap (R := R) (A := K) (x := ⟨r, hr⟩))
  have aevalPderiv_4 : ∀ r ∈ R, v r ≤ 1 := fun r hr => integralClosureAdjoin r (hAlgebraMapMemO hr)
  have hAevalEq_23 : ∀ i (p : MvPolynomial (Fin s) κ), D i (aeval T p) = aeval T (pderiv i p) := by
    intro i p
    induction p using MvPolynomial.induction_on
    next a =>
      rw [aeval_C, pderiv_C, map_zero]
      exact hValueEqZero_19 i _ a.2
    next p p' hp hp' =>
      rw [map_add, map_add, map_add, map_add, hp, hp']
    next p j hp =>
      simp only [map_mul, map_add, aeval_X, Derivation.leibniz, smul_eq_mul, hp, hbalanced, pderiv_X]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
  refine ⟨v.valuationSubring, fun a ha => (v.mem_valuationSubring_iff a).mpr ?_, ?_, ?_⟩
  · have hsub : ∀ x ∈ Algebra.adjoin κ (Set.range T), x ∈ R := by
      intro x hx
      rw [Algebra.adjoin_range_eq_range_aeval] at hx
      obtain ⟨p, rfl⟩ := hx
      exact hAevalEq_49 p
    exact integralClosureAdjoin a ((hB a).mpr (isIntegralAux_5 hsub (hMulNonneg_2 a ha)))
  · rw [v.mem_valuationSubring_iff]
    exact not_le.mpr shiftAux_7
  intro δ hδ
  obtain ⟨E₀, dist12⟩ : ∃ E₀ : Derivation ℚ K K, E₀ = ∑ j, δ (T j) • D j := ⟨_, rfl⟩
  have hSumEq_49 : ∀ x, E₀ x = ∑ j, δ (T j) * D j x := fun x => by
    rw [dist12, sumEq_122]
  have hDegreeOfLtIff : ∀ x ∈ κ, E₀ x = 0 := fun x hx => by
    have hz : ∀ j, D j x = 0 := fun j => hValueEqZero_19 j x hx
    simp [hSumEq_49, hz]
  have hSubEq_34 : ∀ k, (δ - E₀) (T k) = 0 := fun k => by
    rw [Derivation.sub_apply, hSumEq_49]
    simp [hbalanced]
  have hMvPolyEqAeval_4 : ∀ p : MvPolynomial (Fin s) κ, ∃ p' : MvPolynomial (Fin s) κ, (δ - E₀) (aeval T p) = aeval T p' := by
    intro p
    induction p using MvPolynomial.induction_on
    next a =>
      refine ⟨C ⟨δ a, hδ _ a.2⟩, ?_⟩
      rw [aeval_C, aeval_C, Derivation.sub_apply, hDegreeOfLtIff (algebraMap κ K a) a.2, sub_zero]
      rfl
    next p p' hp hp' =>
      obtain ⟨r, hr⟩ := hp
      obtain ⟨r', hr'⟩ := hp'
      exact ⟨r + r', by rw [map_add, map_add, map_add, hr, hr']⟩
    next p j hp =>
      obtain ⟨r, hr⟩ := hp
      refine ⟨X j * r, ?_⟩
      rw [map_mul, aeval_X, Derivation.leibniz, hSubEq_34 j, hr, smul_zero, zero_add, smul_eq_mul, map_mul, aeval_X]
  obtain ⟨i, hi⟩ := pderivDivisibility_4 hq
  obtain ⟨aMembership, haq⟩ := hMvPolyEqAeval_4 q
  have hu : aeval T (pderiv i q) ≠ 0 := hNeA _ hi
  obtain ⟨E, hE⟩ : ∃ E : Derivation ℚ K K, E = E₀ + (aeval T aMembership / aeval T (pderiv i q)) • D i := ⟨_, rfl⟩
  have hd : ∀ x, (δ - E) x = (δ - E₀) x - aeval T aMembership / aeval T (pderiv i q) * D i x := fun x => by
    rw [hE, Derivation.sub_apply, Derivation.sub_apply, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
    ring
  have hAddGt_2 : ArithCond_24 κ E := fun x hx => by
    rw [hE, Derivation.add_apply, Derivation.smul_apply, hDegreeOfLtIff x hx, hValueEqZero_19 i x hx, smul_zero, add_zero]
  have hDifferentiableAtEqDifferentiable_2 : ∀ p : MvPolynomial (Fin s) κ, (δ - E) (aeval T p) ∈ R := fun p => by
    obtain ⟨r, hr⟩ := hMvPolyEqAeval_4 p
    rw [hd, hr, hAevalEq_23, div_eq_mul_inv]
    exact R.sub_mem (hAevalEq_49 r) (R.mul_mem (R.mul_mem (hAevalEq_49 aMembership) (numberFieldHouse_3 _ hi)) (hAevalEq_49 _))
  have hdR : ∀ r ∈ R, (δ - E) r ∈ R := fun r hr => by
    obtain ⟨a, b, hb, hab⟩ := (hR r).mp hr
    have h1 := congrArg (fun x => (δ - E) x) hab
    simp only [Derivation.leibniz, smul_eq_mul] at h1
    have h2 : (δ - E) r = ((δ - E) (aeval T a) - r * (δ - E) (aeval T b)) * (aeval T b)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (hNeA b hb)]
      linear_combination h1
    rw [h2]
    exact R.mul_mem (R.sub_mem (hDifferentiableAtEqDifferentiable_2 a) (R.mul_mem hr (hDifferentiableAtEqDifferentiable_2 b))) (numberFieldHouse_3 b hb)
  have hdB : ∃ N, ∀ b ∈ B, v ((δ - E) b) ≤ N := by
    refine ⟨max 1 (e.sup fun x => v ((δ - E) x)), fun b hb => ?_⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ((hBe b).mp hb)
    · intro x hx
      exact le_max_of_le_right (Finset.le_sup (f := fun x => v ((δ - E) x)) (Finset.mem_coe.mp hx))
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact v.map_add_le hx hy
    · intro r x hx ih
      rw [Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine v.map_add_le ?_ ?_
      · rw [map_mul]
        calc v (algebraMap R K r) * v ((δ - E) x) ≤ 1 * max 1 (e.sup fun x => v ((δ - E) x)) :=
              mul_le_mul' (aevalPderiv_4 _ r.2) ih
          _ = _ := one_mul _
      · rw [map_mul]
        calc v x * v ((δ - E) (algebraMap R K r)) ≤ 1 * 1 :=
              mul_le_mul' (integralClosureAdjoin x ((hBe x).mpr hx)) (aevalPderiv_4 _ (hdR _ r.2))
          _ = 1 := one_mul _
          _ ≤ _ := le_max_left _ _
  have hDLtQ : (δ - E) (aeval T q) = 0 := by
    rw [hd, haq, hAevalEq_23, div_mul_cancel₀ _ hu, sub_self]
  have hfin := loc K v R B hAlgebraMapMemO integralClosureAdjoin (fun b hb => (hB b).mp hb) hunit (δ - E) (fun r hr => aevalPderiv_4 _ (hdR r hr)) hdB
    (aeval T q) (fun h => hq.ne_zero (hinj q h)) polynomialAeval_26 hDLtQ
  exact ⟨E, hAddGt_2, fun x => (v.mem_valuationSubring_iff _).mpr (hfin x)⟩
end Arithmetic.V.DerivationCharZeroTheory
end

/- P.M46418 -/
section
namespace Arithmetic.V.DerivationCharZeroTheory
open Finset
variable {F : Type} [Field F]
/-- 反证得 w x ≤ max 1 (∑ k ∈ range n, w (b k))。 -/ theorem maxBound_25 (w : AbsoluteValue F ℝ) (n : ℕ) (b : ℕ → F) (x : F)
    (h : x ^ n + ∑ k ∈ range n, b k * x ^ k = 0) : w x ≤ max 1 (∑ k ∈ range n, w (b k)) := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have h1 : 1 < w x := lt_of_le_of_lt (le_max_left _ _) hlt
  have h2 : ∑ k ∈ range n, w (b k) < w x := lt_of_le_of_lt (le_max_right _ _) hlt
  obtain _ | n := n
  · simp at h
  have hx : x ^ (n + 1) = -∑ k ∈ range (n + 1), b k * x ^ k := eq_neg_of_add_eq_zero_left h
  have key : w x ^ (n + 1) ≤ (∑ k ∈ range (n + 1), w (b k)) * w x ^ n := by
    calc w x ^ (n + 1) = w (x ^ (n + 1)) := (w.map_pow x _).symm
      _ = w (∑ k ∈ range (n + 1), b k * x ^ k) := by rw [hx, AbsoluteValue.map_neg]
      _ ≤ ∑ k ∈ range (n + 1), w (b k * x ^ k) := w.sum_le _ _
      _ ≤ ∑ k ∈ range (n + 1), w (b k) * w x ^ n := by
          refine sum_le_sum fun k hk => ?_
          rw [w.map_mul, w.map_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.mp (mem_range.mp hk)))
            (w.nonneg _)
      _ = (∑ k ∈ range (n + 1), w (b k)) * w x ^ n := by rw [sum_mul]
  have hpos : 0 < w x ^ n := pow_pos (by linarith) n
  have keyA : w x ^ n * w x ≤ w x ^ n * ∑ k ∈ range (n + 1), w (b k) := by
    calc w x ^ n * w x = w x ^ (n + 1) := (pow_succ _ _).symm
      _ ≤ (∑ k ∈ range (n + 1), w (b k)) * w x ^ n := key
      _ = w x ^ n * ∑ k ∈ range (n + 1), w (b k) := mul_comm _ _
  linarith [le_of_mul_le_mul_left keyA hpos]
/-- 证明 w (∑ a ∈ s, f a) ≤ M。 -/ theorem abvLeM {w : AbsoluteValue F ℝ} (hw : IsNonarchimedean w) {α : Type} (s : Finset α)
    (f : α → F) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ a ∈ s, w (f a) ≤ M) : w (∑ a ∈ s, f a) ≤ M :=
  Finset.sum_induction f (fun z => w z ≤ M) (fun a b ha hb => (hw a b).trans (max_le ha hb))
    (by rw [w.map_zero]; exact hM) hf
/-- 反证得 w x ≤ M。 -/ theorem maxLeRange_5 (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) (n : ℕ) (b : ℕ → F)
    (x : F) {M : ℝ} (hM : 1 ≤ M) (hb : ∀ k ∈ range n, w (b k) ≤ M)
    (h : x ^ n + ∑ k ∈ range n, b k * x ^ k = 0) : w x ≤ M := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have h1 : 1 < w x := lt_of_le_of_lt hM hlt
  obtain _ | n := n
  · simp at h
  have hx : x ^ (n + 1) = -∑ k ∈ range (n + 1), b k * x ^ k := eq_neg_of_add_eq_zero_left h
  have key : w x ^ (n + 1) ≤ M * w x ^ n := by
    rw [← w.map_pow, hx, AbsoluteValue.map_neg]
    refine abvLeM hw _ _ (mul_nonneg (by linarith) (pow_nonneg (w.nonneg _) _))
      fun k hk => ?_
    rw [w.map_mul, w.map_pow]
    exact mul_le_mul (hb k hk) (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.mp (mem_range.mp hk)))
      (pow_nonneg (w.nonneg _) _) (by linarith)
  have hpos : 0 < w x ^ n := pow_pos (by linarith) n
  have keyA : w x ^ n * w x ≤ w x ^ n * M := by
    calc w x ^ n * w x = w x ^ (n + 1) := (pow_succ _ _).symm
      _ ≤ M * w x ^ n := key
      _ = w x ^ n * M := mul_comm _ _
  linarith [le_of_mul_le_mul_left keyA hpos]
/-- 证明条件 CharZeroIntermediateFieldCond_9。 -/ theorem natDegreeMvPoly : CharZeroIntermediateFieldCond_9 := by
  classical
  intro K _ _ κ ι y ρ hIsIntegralEqBy_20
  obtain ⟨p, hmonAux, hp⟩ := hIsIntegralEqBy_20
  set n := p.natDegree with hn
  have hMvPoly_2 : ∀ k, ∃ P : MvPolynomial ι κ,
      (k < n → MvPolynomial.aeval y P = (p.coeff k : K)) ∧ (n ≤ k → P = 0) := by
    intro k
    by_cases hk : k < n
    · obtain ⟨P, hP⟩ : (p.coeff k : K) ∈ (MvPolynomial.aeval (R := κ) y).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]
        exact (p.coeff k).2
      exact ⟨P, fun _ => hP, fun h => absurd hk (not_lt.mpr h)⟩
    · exact ⟨0, fun h => absurd h hk, fun _ => rfl⟩
  choose P hP hP0 using hMvPoly_2
  obtain ⟨S, hAbsVal_5, hSubtypeEqBy⟩ : ∃ S : Finset K, (∀ c ∈ S, c ∈ κ) ∧
      ∀ k, ∀ d ∈ (P k).support, ((P k).coeff d : K) ∈ S := by
    refine ⟨(range n).biUnion fun k => (P k).support.image fun d => ((P k).coeff d : K), ?_, ?_⟩
    · intro c hc
      simp only [mem_biUnion, mem_image] at hc
      obtain ⟨k, -, d, -, rfl⟩ := hc
      exact ((P k).coeff d).2
    · intro k d hd
      by_cases hk : k < n
      · exact mem_biUnion.mpr ⟨k, mem_range.mpr hk, mem_image_of_mem _ hd⟩
      · rw [hP0 k (not_lt.mp hk)] at hd
        simp at hd
  have hRangeEq_7 : ρ ^ n + ∑ k ∈ range n, (p.coeff k : K) * ρ ^ k = 0 := by
    have h := hp
    rw [Polynomial.eval₂_eq_sum_range, sum_range_succ, ← hn, hmonAux.coeff_natDegree, map_one, one_mul,
      (add_comm)] at h
    exact h
  refine ⟨S, ∑ k ∈ range n, (P k).support.card + 1, hAbsVal_5, ?_⟩
  intro A hSA hy hMem_27 F _ φ w m hm hwS hwy
  have hCNotMemAdjoin : ∀ k d, ((P k).coeff d : K) ∈ A := by
    intro k d
    by_cases hd : d ∈ (P k).support
    · exact hSA _ (hSubtypeEqBy k d hd)
    · rw [MvPolynomial.mem_support_iff, not_not] at hd
      rw [hd, ZeroMemClass.coe_zero]
      exact A.zero_mem
  have hprodA : ∀ d : ι →₀ ℕ, w (∏ i ∈ d.support, φ ((⟨y i, hy i⟩ : A) ^ d i)) ≤ 1 := fun d =>
    Finset.prod_induction _ (fun z => w z ≤ 1)
      (fun a b ha hb => by
        rw [w.map_mul]
        exact (mul_le_mul ha hb (w.nonneg _) zero_le_one).trans (mul_one 1).le)
      (by rw [w.map_one]) (fun i _ => by
        rw [map_pow, w.map_pow]
        exact pow_le_one₀ (w.nonneg _) (hwy i))
  have htermA : ∀ k, ∀ d ∈ (P k).support,
      w (φ ((⟨_, hCNotMemAdjoin k d⟩ : A) * ∏ i ∈ d.support, (⟨y i, hy i⟩ : A) ^ d i)) ≤ m := by
    intro k d hd
    rw [map_mul, w.map_mul, map_prod]
    exact (mul_le_mul (hwS _ (hSubtypeEqBy k d hd)) (hprodA d) (w.nonneg _) (by linarith)).trans (mul_one m).le
  obtain ⟨monotoneIterateOfIdLeAckLe, haAAux, hMem_21, hApplyNatLeSelf⟩ : ∃ monotoneIterateOfIdLeAckLe : ℕ → A, (∀ k < n, (monotoneIterateOfIdLeAckLe k : K) = p.coeff k) ∧
      (∀ k, w (φ (monotoneIterateOfIdLeAckLe k)) ≤ (P k).support.card * m) ∧ (IsNonarchimedean w → ∀ k, w (φ (monotoneIterateOfIdLeAckLe k)) ≤ m) := by
    refine ⟨fun k => ∑ d ∈ (P k).support, (⟨_, hCNotMemAdjoin k d⟩ : A) * ∏ i ∈ d.support, (⟨y i, hy i⟩ : A) ^ d i,
      ?_, ?_, ?_⟩
    · intro k hk
      rw [← hP k hk, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
      push_cast
      rfl
    · intro k
      dsimp only
      rw [map_sum]
      refine (w.sum_le _ _).trans ((sum_le_sum fun d hd => htermA k d hd).trans_eq ?_)
      rw [sum_const, nsmul_eq_mul]
    · intro hw k
      dsimp only
      rw [map_sum]
      exact abvLeM hw _ _ (by linarith) (htermA k)
  have hAevalEq_57 : (⟨ρ, hMem_27⟩ : A) ^ n + ∑ k ∈ range n, monotoneIterateOfIdLeAckLe k * (⟨ρ, hMem_27⟩ : A) ^ k = 0 := by
    apply Subtype.val_injective
    push_cast
    rw [← hRangeEq_7]
    congr 1
    exact sum_congr rfl fun k hk => by rw [haAAux k (mem_range.mp hk)]
  have hAevalEq_32 : φ ⟨ρ, hMem_27⟩ ^ n + ∑ k ∈ range n, φ (monotoneIterateOfIdLeAckLe k) * φ ⟨ρ, hMem_27⟩ ^ k = 0 := by
    simpa only [map_add, map_pow, map_sum, map_mul, map_zero] using congrArg φ hAevalEq_57
  have hsum : ∑ k ∈ range n, w (φ (monotoneIterateOfIdLeAckLe k)) ≤ (∑ k ∈ range n, ((P k).support.card : ℝ)) * m := by
    rw [sum_mul]
    exact sum_le_sum fun k _ => hMem_21 k
  have hcard : 0 ≤ ∑ k ∈ range n, ((P k).support.card : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨(maxBound_25 w n (fun k => φ (monotoneIterateOfIdLeAckLe k)) _ hAevalEq_32).trans (max_le ?_ ?_),
    fun hw => maxLeRange_5 w hw n (fun k => φ (monotoneIterateOfIdLeAckLe k)) _ hm (fun k _ => hApplyNatLeSelf hw k) hAevalEq_32⟩
  · push_cast
    nlinarith
  · push_cast
    nlinarith
end Arithmetic.V.DerivationCharZeroTheory
end

/- P.M66667 -/
section
namespace Arithmetic.V.DerivationCharZeroTheory
/-- 证明 E ∈ Submodule.span K (Set.range D)。 -/ theorem eMemSubmod_2 (ext : CharZeroIntermediateFieldCond_3) {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    {s : ℕ} (T : Fin s → K) (D : Fin s → Derivation ℚ K K) (hT : IsTranscendenceBasis κ T) (hD : DetEqCond κ D T)
    (E : Derivation ℚ K K) (hE : ArithCond_24 κ E) : E ∈ Submodule.span K (Set.range D) := by
  have hsum : E = ∑ j, E (T j) • D j := by
    refine sub_eq_zero.mp (ext K κ K (Fin s) T hT _ ?_ ?_)
    · intro x hx
      simp [hE x hx, fun i => hD.1 i x hx]
    · intro i
      simp [hD.2]
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
/-- 选取 S 等，使所列约束同时成立。 -/ theorem existsSubringAbsVal (root : CharZeroIntermediateFieldCond_9) {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    {ι : Type} (y : ι → K) (ρ : K) (P : Prop) (h : P → IsIntegral (Algebra.adjoin κ (Set.range y)) ρ) :
    ∃ (S : Finset K) (N : ℕ), (∀ c ∈ S, c ∈ κ) ∧ ∀ A : Subring K, (∀ c ∈ S, c ∈ A) → ∀ (hy : ∀ i, y i ∈ A)
      (hρ : ρ ∈ A) (F : Type) [Field F] (φ : A →+* F) (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m →
      (∀ c : A, (c : K) ∈ S → w (φ c) ≤ m) → (∀ i, w (φ ⟨y i, hy i⟩) ≤ 1) → P →
      w (φ ⟨ρ, hρ⟩) ≤ N * m ∧ (IsNonarchimedean w → w (φ ⟨ρ, hρ⟩) ≤ m) := by
  by_cases hP : P
  · obtain ⟨S, N, hS, hb⟩ := root K κ ι y ρ (h hP)
    refine ⟨S, N, hS, ?_⟩
    intro A hA hy hρ F _ φ w m hm hc hw _
    exact hb A hA hy hρ F φ w m hm hc hw
  · refine ⟨∅, 0, by simp, ?_⟩
    intro A _ _ _ F _ φ w m _ _ _ hp
    exact absurd hp hP
/-- 证明条件 ArithCond_518。 -/ theorem minorContraction : ArithCond_518 := by
  intro ext arithmeticCond_172 minor contraction root K _ _ κ K₀ _ _ hK₀ hκ hK ι n s evalEqPoly T D hT hD β _ u
  classical
  have := Fintype.ofFinite β
  obtain ⟨c, e, δ, ψ, hψ, hδ, hcon⟩ := contraction K κ K₀ hK₀ hκ ι n s evalEqPoly T D hT hD
  have hspanA : ∀ E, ArithCond_24 κ E → E ∈ Submodule.span K (Set.range D) :=
    fun E hE => eMemSubmod_2 ext κ (ι ∘ T) D hT hD E hE
  obtain ⟨ξ, hξ⟩ : ∃ ξ : β → Fin c ⊕ Fin s → K, ∀ a, ξ a = ι ∘ u a ∘ e := ⟨_, fun _ => rfl⟩
  have hcon' : ∀ a, matrixDet (Sum.elim δ D) (ξ a) = ψ * ι (matrixDet evalEqPoly (u a)) := fun a => by
    rw [hξ]; exact hcon (u a)
  choose Sf Nf hAbsVal_5 hSb using fun p : β × (Fin s → Fin c ⊕ Fin s) =>
    existsSubringAbsVal root κ (fun B => matrixDet D (ξ p.1 ∘ B) / matrixDet D (ξ p.1 ∘ p.2))
      (matrixDet (Sum.elim δ D) (ξ p.1) / matrixDet D (ξ p.1 ∘ p.2)) (matrixDet D (ξ p.1 ∘ p.2) ≠ 0)
      (arithmeticCond_172 K κ hK c s δ D hδ hspanA (ξ p.1) p.2)
  refine ⟨ψ, Finset.univ.biUnion Sf,
    Finset.univ.biUnion Sf ∪ (Finset.univ.image fun a => ψ * ι (matrixDet evalEqPoly (u a))) ∪
      (Finset.univ.image fun p : β × (Fin s → Fin c ⊕ Fin s) => matrixDet D (ξ p.1 ∘ p.2)) ∪
      (Finset.univ.image fun p : β × (Fin s → Fin c ⊕ Fin s) => (matrixDet D (ξ p.1 ∘ p.2))⁻¹),
    Finset.univ.sup Nf, hψ, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
    exact hAbsVal_5 p x hp
  · intro x hx
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  intro A hG F _ φ w m hm hS a ha
  have hSA : ∀ p, ∀ x ∈ Sf p, x ∈ A := fun p x hx => hG x (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hx⟩))))
  have hS' : ∀ p, ∀ x : A, (x : K) ∈ Sf p → w (φ x) ≤ m :=
    fun p x hx => hS x (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hx⟩)
  have hx : ψ * ι (matrixDet evalEqPoly (u a)) ∈ A := hG _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))))
  have hy : ∀ B, matrixDet D (ξ a ∘ B) ∈ A := fun B => hG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, B), Finset.mem_univ _, rfl⟩)))
  have hyi : ∀ B, (matrixDet D (ξ a ∘ B))⁻¹ ∈ A := fun B => hG _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, B), Finset.mem_univ _, rfl⟩))
  have hNeA : matrixDet (Sum.elim δ D) (ξ a) ≠ 0 := by
    rw [hcon']; exact mul_ne_zero hψ ((map_ne_zero ι).mpr ha)
  obtain ⟨B₁, hB₁⟩ := minor K c s δ D (ξ a) hNeA
  obtain ⟨B₀, hB₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun B => matrixDet D (ξ a ∘ B) ≠ 0)
    (fun B => w (φ ⟨_, hy B⟩)) ⟨B₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB₁⟩⟩
  replace hB₀ := (Finset.mem_filter.mp hB₀).2
  have hunit : (⟨_, hy B₀⟩ : A) * ⟨_, hyi B₀⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hB₀)
  have hContDiffAtEq_3 : φ ⟨_, hy B₀⟩ ≠ 0 := by
    intro h0
    have h1 := congrArg φ hunit
    rw [map_mul, h0, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have hwy : 0 < w (φ ⟨_, hy B₀⟩) := w.pos hContDiffAtEq_3
  have hr : ∀ B, matrixDet D (ξ a ∘ B) / matrixDet D (ξ a ∘ B₀) ∈ A := fun B => by
    rw [div_eq_mul_inv]; exact A.mul_mem (hy B) (hyi B₀)
  have hρ : matrixDet (Sum.elim δ D) (ξ a) / matrixDet D (ξ a ∘ B₀) ∈ A := by
    rw [div_eq_mul_inv, hcon']; exact A.mul_mem hx (hyi B₀)
  have hw : ∀ B, w (φ ⟨_, hr B⟩) ≤ 1 := by
    intro B
    by_cases hB : matrixDet D (ξ a ∘ B) = 0
    · have h0 : (⟨_, hr B⟩ : A) = 0 := Subtype.ext (by simp [hB])
      rw [h0, map_zero, map_zero]
      exact zero_le_one
    · have hmul : (⟨_, hr B⟩ : A) * ⟨_, hy B₀⟩ = ⟨_, hy B⟩ := Subtype.ext (div_mul_cancel₀ _ hB₀)
      have h1 : w (φ ⟨_, hy B⟩) ≤ w (φ ⟨_, hy B₀⟩) := hmax B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)
      rw [← hmul, map_mul, map_mul] at h1
      exact (mul_le_iff_le_one_left hwy).mp h1
  obtain ⟨hb, hb'⟩ := hSb (a, B₀) A (hSA (a, B₀)) hr hρ F φ w m hm (hS' (a, B₀)) hw hB₀
  have hxy : (⟨_, hx⟩ : A) = ⟨_, hρ⟩ * ⟨_, hy B₀⟩ := Subtype.ext (by
    show _ = matrixDet (Sum.elim δ D) (ξ a) / matrixDet D (ξ a ∘ B₀) * matrixDet D (ξ a ∘ B₀)
    rw [div_mul_cancel₀ _ hB₀, hcon'])
  have hN : ((Nf (a, B₀) : ℕ) : ℝ) ≤ (Finset.univ.sup Nf : ℕ) := Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ _))
  refine ⟨e ∘ B₀, ⟨_, hx⟩, ⟨_, hy B₀⟩, rfl, ?_, hContDiffAtEq_3, ?_, ?_⟩
  · show matrixDet D (ξ a ∘ B₀) = _
    rw [hξ]; rfl
  · rw [hxy, map_mul, map_mul]
    exact mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_right hN (by linarith))) (w.nonneg _)
  · intro hna
    rw [hxy, map_mul, map_mul]
    exact mul_le_mul_of_nonneg_right (hb' hna) (w.nonneg _)
end Arithmetic.V.DerivationCharZeroTheory
end

/- P.M19191 -/
section
namespace Arithmetic.V.DerivationCharZeroTheory
variable {K : Type} [Field K] [CharZero K]
/-- 用矩阵定义 matrixAux_224。 -/ noncomputable def matrixAux_224 {ι μ : Type} (d : μ → Derivation ℚ K K) (u : ι → K) : Matrix ι μ K :=
  Matrix.of fun i j => d j (u i) / u i
/-- 给出 matrixAux_224 的计算公式。 -/ theorem matrixEq_1091 {ι μ m : Type} [DecidableEq m] (d : μ → Derivation ℚ K K) (u : ι → K) (B : m → ι)
    (k : m) (i : ι) :
    matrixAux_224 d (u ∘ Function.update B k i) = (matrixAux_224 d (u ∘ B)).updateRow k (matrixAux_224 d u i) := by
  ext k' j
  by_cases h : k' = k
  · subst h
    simp [matrixAux_224]
  · simp [matrixAux_224, h]
/-- 化简左端为 r j。 -/ theorem updateRowEq_6 {s : ℕ} (M : Matrix (Fin s) (Fin s) K) (hM : M.det ≠ 0) (r : Fin s → K)
    (j : Fin s) : ∑ k, (M.updateRow k r).det / M.det * M k j = r j := by
  have h := congrFun (Matrix.mulVec_cramer M.transpose r) j
  have h2 : ∀ k, (M.transpose.updateCol k r).det = (M.updateRow k r).det := fun k => by
    rw [Matrix.updateCol_transpose, Matrix.det_transpose]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.cramer_apply, h2, Pi.smul_apply, smul_eq_mul,
    Matrix.det_transpose] at h
  calc ∑ k, (M.updateRow k r).det / M.det * M k j = (∑ k, M k j * (M.updateRow k r).det) / M.det := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = r j := by rw [h]; field_simp
/-- 证明 (∑ j, C j • D j) y = ∑ j, C j * D j y。 -/ theorem sum_smul_derivation_apply {μ : Type} [Fintype μ] (C : μ → K) (D : μ → Derivation ℚ K K) (y : K) :
    (∑ j, C j • D j) y = ∑ j, C j * D j y := by
  classical
  refine Finset.induction_on (Finset.univ : Finset μ) (by simp) ?_
  intro j t hj ih
  rw [Finset.sum_insert hj, Finset.sum_insert hj, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]
/-- 给出 M.det 的等价表达式。 -/ theorem detEqMatrix_19 {c s : ℕ} (M : Matrix (Fin c ⊕ Fin s) (Fin c ⊕ Fin s) K)
    (N : Matrix (Fin c ⊕ Fin s) (Fin c) K) (L L' : Matrix (Fin c ⊕ Fin s) (Fin s) K) (L₀ : Matrix (Fin s) (Fin s) K)
    (C : Matrix (Fin c) (Fin s) K) (hL : L = L' * L₀) (hM : ∀ i a, M i (Sum.inl a) = N i a + ∑ j, C a j * L i j)
    (hM' : ∀ i j, M i (Sum.inr j) = L i j) :
    M.det = (Matrix.of fun i => Sum.elim (N i) (L' i)).det * L₀.det := by
  have key : M = (Matrix.of fun i => Sum.elim (N i) (L' i)) * Matrix.fromBlocks 1 0 (L₀ * C.transpose) L₀ := by
    ext i j
    cases j with
    | inl a =>
      rw [hM, hL]
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.one_apply, Matrix.transpose_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum,
        Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    | inr j =>
      rw [hM', hL]
      simp [Matrix.mul_apply, Fintype.sum_sum_type]
  rw [key, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
/-- 证明 X.det ∈ O。 -/ theorem detMemO {n : Type} [Fintype n] [DecidableEq n] (O : ValuationSubring K) (X : Matrix n n K)
    (h : ∀ i j, X i j ∈ O) : X.det ∈ O := by
  have hX : X = (Matrix.of fun i j => (⟨X i j, h i j⟩ : O)).map O.subtype := by
    ext i j
    rfl
  rw [hX, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact SetLike.coe_mem _
/-- 证明条件 ArithCond_474。 -/ theorem placeMatrix : ArithCond_474 := by
  intro place K _ _ κ hfg c s δ D hδ hD ξ B₀ h₀
  change (matrixAux_224 D (ξ ∘ B₀)).det ≠ 0 at h₀
  by_contra hρ
  have hAdjoinRange : (Algebra.adjoin κ (Set.range fun B : Fin s → Fin c ⊕ Fin s =>
      matrixDet D (ξ ∘ B) / matrixDet D (ξ ∘ B₀))).FG := by
    classical
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]
    exact Subalgebra.fg_adjoin_finset _
  obtain ⟨O, hAO, hAbsurdEq, hO⟩ := place K κ hfg _ hAdjoinRange _ hρ
  choose E updateRowAux_4 hAlgebraMapMemO_2 using fun a => hO (δ a) (hδ a)
  choose C hC using fun a => (Submodule.mem_span_range_iff_exists_fun K).1 (hD (E a) (updateRowAux_4 a))
  have hdetAux := detEqMatrix_19 (matrixAux_224 (Sum.elim δ D) ξ) (Matrix.of fun i a => (δ a - E a) (ξ i) / ξ i) (matrixAux_224 D ξ)
    (Matrix.of fun i k => ((matrixAux_224 D (ξ ∘ B₀)).updateRow k (matrixAux_224 D ξ i)).det / (matrixAux_224 D (ξ ∘ B₀)).det)
    (matrixAux_224 D (ξ ∘ B₀)) (Matrix.of C)
    (by
      ext i j
      rw [Matrix.mul_apply]
      exact (updateRowEq_6 _ h₀ (matrixAux_224 D ξ i) j).symm)
    (by
      intro i a
      simp only [matrixAux_224, Matrix.of_apply, Sum.elim_inl]
      rw [← hC a, Derivation.sub_apply, sum_smul_derivation_apply, sub_div, Finset.sum_div]
      simp only [mul_div_assoc]
      ring)
    (fun i j => rfl)
  have hmem : (Matrix.of fun i => Sum.elim (fun a => (δ a - E a) (ξ i) / ξ i)
      (fun k => ((matrixAux_224 D (ξ ∘ B₀)).updateRow k (matrixAux_224 D ξ i)).det / (matrixAux_224 D (ξ ∘ B₀)).det)).det ∈ O := by
    refine detMemO O _ fun i j => ?_
    cases j with
    | inl a => exact hAlgebraMapMemO_2 a (ξ i)
    | inr k =>
      refine hAO _ (Algebra.subset_adjoin ⟨Function.update B₀ k i, ?_⟩)
      change (matrixAux_224 D (ξ ∘ Function.update B₀ k i)).det / (matrixAux_224 D (ξ ∘ B₀)).det = _
      rw [matrixEq_1091]
      rfl
  apply hAbsurdEq
  change (matrixAux_224 (Sum.elim δ D) ξ).det / (matrixAux_224 D (ξ ∘ B₀)).det ∈ O
  rw [hdetAux, mul_div_cancel_right₀ _ h₀]
  exact hmem
end Arithmetic.V.DerivationCharZeroTheory
end

/- P.M90050 -/
section
namespace Arithmetic.V.DerivationCharZeroTheory
namespace FamIndep
variable {K : Type} [Field K]
/-- 证明整性。 -/ theorem isIntegralAux_12 {P Q : Subring K} (h : P ≤ Q) {x : K} (hx : IsIntegral P x) : IsIntegral Q x := by
  simpa using hx.map_of_comp_eq (Subring.inclusion h) (RingHom.id K) (by ext; rfl)
/-- 选取 O 使 P ≤ O.toSubring。 -/ theorem algebraMapNotMemB {P : Subring K} {x : K} (hx : ¬ IsIntegral P x) :
    ∃ O : ValuationSubring K, P ≤ O.toSubring ∧ x ∉ O := by
  have h1 : x ∉ (integralClosure (Subring.closure (P : Set K)) K).toSubring := by
    intro h
    apply hx
    have h2 : IsIntegral (Subring.closure (P : Set K)) x := h
    exact isIntegralAux_12 (Subring.closure_eq P).le h2
  rw [← iInf_valuationSubring_superset, Subring.mem_iInf] at h1
  simp only [not_forall] at h1
  obtain ⟨V, hV⟩ := h1
  exact ⟨V, fun y hy => V.2 hy, hV⟩
/-- 证明 x ∈ O。 -/ theorem xMemO_2 {O : ValuationSubring K} {P : Subring K} (hP : P ≤ O.toSubring) {x : K}
    (hx : IsIntegral P x) : x ∈ O := by
  have h1 : x ∈ (integralClosure (Subring.closure (O : Set K)) K).toSubring := by
    have h2 : IsIntegral (Subring.closure (O : Set K)) x :=
      isIntegralAux_12 (fun y hy => Subring.subset_closure (hP hy)) hx
    exact h2
  rw [← iInf_valuationSubring_superset, Subring.mem_iInf] at h1
  exact h1 ⟨O, subset_rfl⟩
end FamIndep
open FamIndep in
/-- 证明条件 FamIndep。 -/ theorem finIffFg : FamIndep := by
  intro K _ _ κ hK A hA ρ hρ
  classical
  obtain ⟨O, hAO, hAbsurdEq⟩ := algebraMapNotMemB (P := A.toSubring) (x := ρ) (fun h => hρ h)
  obtain ⟨t, ht⟩ := hK
  obtain ⟨u, hu⟩ := hA
  have hAlgebraMapEqAlgebraMapMem : ∀ c : κ, algebraMap κ K c ∈ O := fun c => hAO (A.algebraMap_mem c)
  let g : K → K := fun y => if y ∈ O then y else y⁻¹
  have hValBound_2 : ∀ y, g y ∈ O := by
    intro y
    by_cases hy : y ∈ O
    · simp [g, hy]
    · simp only [g, hy, ↓reduceIte]
      exact (O.mem_or_inv_mem y).resolve_left hy
  let A' : Subalgebra κ K := Algebra.adjoin κ ((u : Set K) ∪ g '' (t : Set K))
  have hABound_3 : A ≤ A' := by
    rw [← hu]
    exact Algebra.adjoin_mono Set.subset_union_left
  have hByEq_541 : ∀ y ∈ A', y ∈ O := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | ⟨z, -, rfl⟩
      · have hyA : y ∈ A := by
          rw [← hu]
          exact Algebra.subset_adjoin hy
        exact hAO hyA
      · exact hValBound_2 z
    | algebraMap c => exact hAlgebraMapEqAlgebraMapMem c
    | add y z _ _ hy hz => exact O.add_mem _ _ hy hz
    | mul y z _ _ hy hz => exact O.mul_mem _ _ hy hz
  have hfg : A'.FG := ⟨u ∪ t.image g, by simp [A', Finset.coe_union, Finset.coe_image]⟩
  have : Algebra.FiniteType κ A' := (Subalgebra.fg_iff_finiteType A').mp hfg
  obtain ⟨s, φ, hInjectiveEqHahnSeries, hPullEq_2⟩ := exists_integral_inj_algHom_of_fg κ A'
  let T : Fin s → K := fun i => (φ (MvPolynomial.X i) : K)
  let S : Subalgebra κ K := Algebra.adjoin κ (Set.range T)
  have hAdjoinLeEq : S ≤ A' := Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact (φ (MvPolynomial.X i)).2)
  have hComapAlgebraMap : (MvPolynomial.aeval T : MvPolynomial (Fin s) κ →ₐ[κ] K) = A'.val.comp φ :=
    MvPolynomial.algHom_ext fun i => by simp [T]
  have hind : AlgebraicIndependent κ T := by
    rw [algebraicIndependent_iff_injective_aeval, hComapAlgebraMap]
    exact Subtype.val_injective.comp hInjectiveEqHahnSeries
  let ψ : MvPolynomial (Fin s) κ →ₐ[κ] S := MvPolynomial.aeval fun i => ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hψ : S.val.comp ψ = A'.val.comp φ := MvPolynomial.algHom_ext fun i => by simp [ψ, T]
  have hψ' : (algebraMap S K).comp (ψ : MvPolynomial (Fin s) κ →+* S) =
      (A'.val : A' →+* K).comp (φ : MvPolynomial (Fin s) κ →+* A') := congrArg AlgHom.toRingHom hψ
  have hint : ∀ y ∈ A', IsIntegral S y := by
    intro y hy
    obtain ⟨p, hpmAux, hp⟩ := hPullEq_2 ⟨y, hy⟩
    refine ⟨p.map (ψ : MvPolynomial (Fin s) κ →+* S), hpmAux.map _, ?_⟩
    rw [Polynomial.eval₂_map, hψ']
    have h := Polynomial.hom_eval₂ p (φ : MvPolynomial (Fin s) κ →+* A') (A'.val : A' →+* K) ⟨y, hy⟩
    rw [show Polynomial.eval₂ (φ : MvPolynomial (Fin s) κ →+* A') ⟨y, hy⟩ p = 0 from hp, map_zero] at h
    exact h.symm
  have hgen : ∀ z ∈ (t : Set K), IsAlgebraic S z := by
    intro z hz
    have h1 : IsAlgebraic S (g z) := (hint _ (Algebra.subset_adjoin (Or.inr ⟨z, hz, rfl⟩))).isAlgebraic
    by_cases hzO : z ∈ O
    · simpa [g, hzO] using h1
    · simp only [g, hzO, ↓reduceIte] at h1
      exact IsAlgebraic.inv_iff.mp h1
  have halg : ∀ z : K, IsAlgebraic S z := by
    intro z
    have hz : z ∈ IntermediateField.adjoin κ (t : Set K) := by
      rw [ht]
      exact IntermediateField.mem_top
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx => exact hgen x hx
    | algebraMap c => exact isAlgebraic_algebraMap (R := S) (⟨algebraMap κ K c, S.algebraMap_mem c⟩ : S)
    | add x y _ _ hx hy => exact hx.add hy
    | inv x _ hx => exact IsAlgebraic.inv_iff.mpr hx
    | mul x y _ _ hx hy => exact hx.mul hy
  refine ⟨s, T, ?_, fun a ha => hint a (hABound_3 ha), ?_⟩
  · rw [hind.isTranscendenceBasis_iff_isAlgebraic]
    exact ⟨halg⟩
  · intro h
    exact hAbsurdEq (xMemO_2 (P := S.toSubring) (fun y hy => hByEq_541 y (hAdjoinLeEq hy)) h)
end Arithmetic.V.DerivationCharZeroTheory
end

/- P.M67892 -/
section
namespace Arithmetic.V.DerivationCharZeroTheory
open Matrix
/-- 选取 r 使 (N.submatrix r id).det ≠ 0。 -/ theorem submatrixNeZero_8 {K : Type} [Field K] {m : Type} [Fintype m] {n : ℕ}
    (N : Matrix m (Fin n) K) (hN : LinearIndependent K Nᵀ) :
    ∃ r : Fin n → m, (N.submatrix r id).det ≠ 0 := by
  classical
  have hrank : N.rank = n := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (finrank_span_eq_card (show LinearIndependent K N.col from hN)).trans (Fintype.card_fin n)
  have hspanA : Submodule.span K (Set.range N) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 : Module.finrank K (Submodule.span K (Set.range N.row)) = n := N.rank_eq_finrank_span_row.symm.trans hrank
    rw [Module.finrank_fin_fun]
    exact h1
  obtain ⟨κ, a, ha, hspan', hli⟩ := exists_linearIndependent' (K := K) N
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let b : Module.Basis κ K (Fin n → K) := Module.Basis.mk hli (hspan'.trans hspanA).ge
  have hcard : Fintype.card κ = n := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e : Fin n ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hrows : LinearIndependent K fun i => (N.submatrix (a ∘ e) id) i := hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero
/-- 证明条件 CharZeroDerivationCond_11。 -/ theorem matrixElim_2 : CharZeroDerivationCond_11 := by
  intro K _ _ c s δ D ξ h
  let M : Matrix (Fin c ⊕ Fin s) (Fin c ⊕ Fin s) K := Matrix.of fun i j => Sum.elim δ D j (ξ i) / ξ i
  have hdetAux : M.det ≠ 0 := h
  have hcols : LinearIndependent K fun j => Mᵀ j :=
    Matrix.linearIndependent_cols_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdetAux))
  obtain ⟨r, hr⟩ := submatrixNeZero_8 (M.submatrix id Sum.inr)
    (hcols.comp Sum.inr Sum.inr_injective)
  exact ⟨r, hr⟩
end Arithmetic.V.DerivationCharZeroTheory
end

/- P.M74125 -/
section
namespace Arithmetic.V.DerivationCharZeroTheory
open MvPolynomial
/-- 证明条件 CharZeroIntermediateFieldCond_5。 -/ theorem mvPolyAeval : CharZeroIntermediateFieldCond_5 := by
  intro K _ _ κ ι _ T hT
  let _ : Algebra (MvPolynomial ι κ) K := (aeval T : MvPolynomial ι κ →ₐ[κ] K).toRingHom.toAlgebra
  have hmapAux : ∀ p, algebraMap (MvPolynomial ι κ) K p = aeval T p := fun _ => rfl
  have _ : IsScalarTower κ (MvPolynomial ι κ) K := IsScalarTower.of_algebraMap_eq fun r => by
    rw [hmapAux, MvPolynomial.algebraMap_eq, aeval_C]
  have _ : FaithfulSMul (MvPolynomial ι κ) K := (faithfulSMul_iff_algebraMap_injective _ _).2 hT.1
  have halg : ∀ x : K, IsAlgebraic (MvPolynomial ι κ) x := by
    intro x
    have hS := hT.isAlgebraic
    rw [Algebra.adjoin_range_eq_range_aeval] at hS
    obtain ⟨p, hp0, hpx⟩ := hS.isAlgebraic x
    have hsurj : Function.Surjective (aeval T : MvPolynomial ι κ →ₐ[κ] K).rangeRestrict :=
      AlgHom.rangeRestrict_surjective _
    obtain ⟨q, hq⟩ := (Polynomial.mem_lifts p).1
      ((Polynomial.lifts_iff_coeff_lifts p).2 fun n => hsurj (p.coeff n))
    refine ⟨q, fun h => hp0 (by rw [← hq, h, Polynomial.map_zero]), ?_⟩
    have hcomp : (algebraMap (aeval T : MvPolynomial ι κ →ₐ[κ] K).range K).comp
        ((aeval T : MvPolynomial ι κ →ₐ[κ] K).rangeRestrict : MvPolynomial ι κ →+* _) =
        algebraMap (MvPolynomial ι κ) K := rfl
    rw [Polynomial.aeval_def, ← hcomp, ← Polynomial.eval₂_map]
    erw [hq]
    rw [← Polynomial.aeval_def, hpx]
  have _ : Algebra.IsAlgebraic (MvPolynomial ι κ) K := ⟨halg⟩
  let _ : Algebra (FractionRing (MvPolynomial ι κ)) K := FractionRing.liftAlgebra (MvPolynomial ι κ) K
  have _ : IsScalarTower (MvPolynomial ι κ) (FractionRing (MvPolynomial ι κ)) K :=
    FractionRing.isScalarTower_liftAlgebra (MvPolynomial ι κ) K
  have _ : CharZero (FractionRing (MvPolynomial ι κ)) := (algebraMap (FractionRing (MvPolynomial ι κ)) K).charZero
  have _ : Algebra.IsAlgebraic (FractionRing (MvPolynomial ι κ)) K :=
    Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective (MvPolynomial ι κ) (FractionRing (MvPolynomial ι κ)))
  have _ : Algebra.FormallyEtale (MvPolynomial ι κ) (FractionRing (MvPolynomial ι κ)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (MvPolynomial ι κ))
  have _ : Algebra.FormallyEtale (FractionRing (MvPolynomial ι κ)) K := Algebra.FormallyEtale.of_isSeparable _ _
  have _ : Algebra.FormallyEtale (MvPolynomial ι κ) K :=
    Algebra.FormallyEtale.comp (MvPolynomial ι κ) (FractionRing (MvPolynomial ι κ)) K
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale κ (MvPolynomial ι κ) K
  let b := hb.basis (KaehlerDifferential.mvPolynomialBasis κ ι)
  have hbT : ∀ j, b j = KaehlerDifferential.D κ K (T j) := fun j => by
    rw [IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D, hmapAux, aeval_X]
  refine ⟨fun i => Derivation.restrictScalars ℚ ((b.coord i).compDer (KaehlerDifferential.D κ K)),
    fun i x hx => ?_, fun i j => ?_⟩
  · change (b.coord i).compDer (KaehlerDifferential.D κ K) (algebraMap κ K ⟨x, hx⟩) = 0
    exact Derivation.map_algebraMap _ _
  · change b.coord i (KaehlerDifferential.D κ K (T j)) = _
    rw [← hbT, b.coord_apply, b.repr_self, Finsupp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
end Arithmetic.V.DerivationCharZeroTheory
end

/- P.M51805 -/
section
namespace Arithmetic.V.DerivationCharZeroTheory
variable {K : Type} [Field K] [CharZero K] {κ : IntermediateField ℚ K} {L : Type} [Field L] [CharZero L] [Algebra K L]
/-- 用结构映射定义 intermediateFieldAux_90。 -/ noncomputable def intermediateFieldAux_90 (d : Derivation ℚ K L) (hκ : ∀ x ∈ κ, d x = 0) : IntermediateField κ K :=
  { carrier := {y | d y = 0}
    mul_mem' {a b} ha hb := by
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  , add_mem' {a b} ha hb := by
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      rw [map_add, ha, hb, add_zero]
    algebraMap_mem' c := hκ c c.2
    inv_mem' a ha := by
      simp only [Set.mem_ofPred_eq] at ha ⊢
      rw [Derivation.leibniz_inv, ha, smul_zero] }
/-- 给出 d (Polynomial.aeval x p) 的等价表达式。 -/ theorem polynomialEq_202 (d : Derivation ℚ K L) (C : IntermediateField κ K) (hC : ∀ c ∈ C, d c = 0)
    (x : K) (p : Polynomial C) :
    d (Polynomial.aeval x p) = Polynomial.aeval x (Polynomial.derivative p) • d x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq, add_smul]
  | monomial n a =>
    have ha : d (algebraMap C K a) = 0 := hC _ a.2
    rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, ha, smul_zero, add_zero, map_mul, map_natCast, mul_smul, mul_smul,
      Nat.cast_smul_eq_nsmul K]
/-- 证明条件 CharZeroIntermediateFieldCond_3。 -/ theorem intermediateFieldAdjoin : CharZeroIntermediateFieldCond_3 := by
  intro K _ _ κ L _ _ _ ι T hT d hκ argumentAux
  let C := intermediateFieldAux_90 d hκ
  have hC : ∀ c ∈ C, d c = 0 := fun _ hc => hc
  have hle : Algebra.adjoin κ (Set.range T) ≤ C.toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact argumentAux i
  refine Derivation.ext fun x => ?_
  rw [Derivation.zero_apply]
  have halg : IsAlgebraic (Algebra.adjoin κ (Set.range T)) x := hT.isAlgebraic.isAlgebraic x
  have hIsAlgEq_13 : IsAlgebraic C x := IsAlgebraic.tower_top_of_subalgebra_le hle halg
  have : CharZero C := (algebraMap C K).charZero
  have hsep : (minpoly C x).Separable := (minpoly.irreducible hIsAlgEq_13.isIntegral).separable
  have h0 := polynomialEq_202 d C hC x (minpoly C x)
  rw [minpoly.aeval, map_zero] at h0
  exact (smul_eq_zero.mp h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval C x))
end Arithmetic.V.DerivationCharZeroTheory
end

end
