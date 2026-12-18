import Conjectures.Goldbach.AlreadSumProduct.SumProductEstimates10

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

/-! 在维特坐标下展开方程并提升可分根。将维特向量的运算写成多项式。 -/

/- P.M93063 -/
section
noncomputable section
namespace Arithmetic.LeadInlCarrier
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement V
open APF.ResGeo (PFC)
/-- 要求存在 m 等，使所列约束同时成立。 -/ def PrimeWittVectorCond_30 {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (PFC p), AevalCond_2 I c →
    ∃ (m : ℕ) (Q A : Fin m → psIdl (PFC p) fun _ : σ => n) (R : Fin m → φ → psIdl (PFC p) fun _ : ζ => n)
      (h : MvPolynomial σ (PFC p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ grpOver p _ _ h = ∑ i, A i * Q i ∧
      ∀ i f, R i f ∈ smDep p _ _ 1 k ∧ 𝒜.FpDual p n c f (Q i) (R i f)
/-- 要求存在满足所列约束的 ρ。 -/ def NumFieldFinrankCond_231 {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (d e B : ℕ) (δ C : ℝ)
    (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop := ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → good F →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 ≤ ρ * J → Real.log |(discr F : ℝ)| ≤ C * J → AevalCond_2 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → derivationAux_2 c t 𝒜.D ≠ 0 → evalDerivation c t ϑ 𝒜.W = 0 → (∀ f, evalDerivation c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (evalDerivation c t ϑ (𝒜.z (b w) i) / derivationAux_2 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (evalDerivation c t ϑ (𝒜.z (a v) i) / derivationAux_2 c t 𝒜.D) ≤ 1) →
      δ * J + B * Real.log |(discr F : ℝ)| ≤ infinitePlaceMult_2 (fun f => evalDerivation c t ϑ (𝒜.β f) / derivationAux_2 c t 𝒜.D) a b →
      MvPolyAevalCond_2 e (r * J) fun l => t (.inl l)
/-- 规定 NumFieldFinrankCond_231 的适用条件。 -/ def IdealMvPolyCond_53 (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d : ℕ), 0 < n → 0 < k → 𝒜.CharZeroMvPolyCond_2 I → PrimeWittVectorCond_30 𝒜 I n k e p₀ →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, NumFieldFinrankCond_231 𝒜 I d e (n ^ 3 * k) δ C good
/-- 要求存在 m 等，使所列约束同时成立。 -/ def ValEvalCond (F : Type) [Field F] [NumberField F] : Prop :=
  ∃ (m j : ℕ) (ζ : F), m.Prime ∧ IsPrimitiveRoot ζ m ∧ finrank ℚ F = j * (m - 1) ∧ j ^ 2 < m
/-- 规定 IdealMvPolyCond_53 的适用条件。 -/ def SuperellipticCondAux : Prop := Superelliptic.NumFieldAevalCond_3 → IdealMvPolyCond_53 ValEvalCond → IdealMvPolyCond_53 fun _ _ _ => True
/-- 汇集 θ、ε 等数据。 -/ structure EtaleCoord (E F : Type) [Field E] [Field F] [Algebra E F] (d : ℕ) {φ ζ : Type} (z : φ → ζ → F) where
  θ : F
  ε : φ → F
  g : Fin d → E
  a : φ × Option ζ → Fin d → E
  root : θ ^ d + ∑ j, g j • θ ^ (j : ℕ) = 0
  generates : IntermediateField.adjoin E {θ} = ⊤
  coordinates : ∀ f o, o.elim 1 (z f) * ε f = ∑ j, a (f, o) j • θ ^ (j : ℕ)
namespace EtaleCoord
variable {E F : Type} [Field E] [Field F] [Algebra E F] {d : ℕ} {φ ζ : Type} [Fintype φ] {z : φ → ζ → F}
  (κ : EtaleCoord E F d z)
/-- 取值为 ∑ f, κ.ε f ^ N / β f。 -/ def expBd (β : φ → F) (N : ℕ) : F := ∑ f, κ.ε f ^ N / β f
/-- 用有限和定义 mvPolyNorm。 -/ def mvPolyNorm : F := d * κ.θ ^ (d - 1) + ∑ j, κ.g j • ((j : ℕ) * κ.θ ^ ((j : ℕ) - 1))
/-- 用代数范数定义 mvP4。 -/ def mvP4 (β : φ → F) (N M : ℕ) : E := (Algebra.norm E (κ.expBd β N) * Algebra.norm E κ.mvPolyNorm ^ M)⁻¹
/-- 由 elim 构造 tower。 -/ def tower : Fin d ⊕ (φ × Option ζ) × Fin d → E := Sum.elim κ.g fun q => κ.a q.1 q.2
end EtaleCoord
/-- 要求存在满足条件的自然数 c。 -/ def PrimeCharPCond_193 : Prop := ∀ n d : ℕ, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g a : Fin d → η) (θ : WittVector p S),
    θ ^ d + ∑ j, x (g j) * θ ^ (j : ℕ) = 0 →
    let u := ((d : WittVector p S) * θ ^ (d - 1) + ∑ j, x (g j) * ((j : ℕ) * θ ^ ((j : ℕ) - 1))).coeff 0
    IsUnit u → ∀ j < n, u ^ (n * j * p ^ j) * (∑ i, x (a i) * θ ^ (i : ℕ)).coeff j ∈
      UniformlyEncardCond.submodAux_17 p K n (fun o : Option η => o.elim (WittVector.teichmuller p (θ.coeff 0)) x) (c * (p : ℝ) ^ (j + 1) / p ^ n)
/-- 要求存在满足条件的自然数 k'。 -/ def PrimeSubfieldCond_40 : Prop := ∀ n d k : ℕ, 0 < n → ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], d < p → ∀ (η : Type) [Fintype η]
  (R : psIdl (PFC p) fun _ : η => n), R ∈ smDep p _ _ 1 k → ∃ R' : psIdl (PFC p) fun _ : Fin d ⊕ η × Fin d => n,
    R' ∈ smDep p _ _ 1 k' ∧ ∀ (Ω : Type) [Field Ω] [Algebra (PFC p) Ω] (θ : Fin d → WittVector p Ω)
      (a : η × Fin d → WittVector p Ω),
      let g := ∏ s, (Polynomial.X - Polynomial.C (θ s))
      ∏ s, mvPolyIteratedPreimage ((Polynomial.derivative g).eval (θ s) ^ (n ^ 2 * k)) R (fun l => ∑ j, a (l, j) * θ s ^ (j : ℕ)) =
        ev (PFC p) _ (Sum.elim (fun j : Fin d => g.coeff j) a) R'
/-- 规定条件 PrimeSubfieldCond_40。 -/ def EtaleCoordinatesCond_20 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → UniformlyEncardCond.PrimeCharPCond_74 → PrimeCharPCond_193 → PrimeSubfieldCond_40
/-- 要求存在满足条件的有限集 G。 -/ def FiniteDimensionalIntermediateField : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (θ : L) (H : Finset L),
  IntermediateField.adjoin K {θ} = ⊤ → ∃ G : Finset K, ∀ A : Subring K, (∀ y ∈ G, y ∈ A) →
    ∃ (g : Polynomial A) (A' : Subring L) (hθ : θ ∈ A') (hA : ∀ y : A, algebraMap K L y ∈ A'),
      g.map A.subtype = minpoly K θ ∧ (∀ y ∈ H, y ∈ A') ∧ ∀ (S : Type) [CommRing S] (χ : A →+* S) (θ' : S),
        g.eval₂ χ θ' = 0 → ∃ χ' : A' →+* S, χ' ⟨θ, hθ⟩ = θ' ∧ ∀ y : A, χ' ⟨_, hA y⟩ = χ y
/-- 要求存在 S 等，使所列约束同时成立。 -/ def FiniteDimensionalPolyCond : Prop := ∀ (X : FieldCharZeroCharZeroContractionData) (L μ : Type) [Field L] [Algebra X.K L] [FiniteDimensional X.K L]
  [Fintype μ] (y : μ → L),
  (∀ h : μ → L, (∀ i, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (h i) = 0) → ∑ i, h i * y i = 0 → h = 0) →
    ∃ (S : Finset X.K) (H : Finset L), (∀ s ∈ S, s ∈ X.κ) ∧ ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω]
      (z : PtA L Ω), (∀ g ∈ H, g ∈ z.A) → (∀ s ∈ S, z.val (algebraMap _ L s) ∈ Set.range (algebraMap k Ω)) →
      AlgebraicIndependent k (fun i => z.val (algebraMap _ L (X.T i))) → LinearIndependent k fun i => z.val (y i)
/-- 要求存在满足所列约束的 k'。 -/ def PrimeCharPCond_75 : Prop := ∀ (γ σ ν ζ φ ψ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  [Fintype ψ] (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d : ℕ) (X : FieldCharZeroCharZeroContractionData) (L : Type)
  [Field L] [Algebra X.K L] (c : γ → X.K) (t : σ ⊕ ν → L) (ϑ : L), 0 < n → 0 < d → 𝒜.CharZeroMvPolyCond_2 I →
    PrimeWittVectorCond_30 𝒜 I n k e p₀ →
    finrank X.K L = d → (∀ g, c g ∈ X.κ) → AevalCond_2 I c →
    let c' := fun g => algebraMap X.K L (c g)
    let β := fun f => evalDerivation c' t ϑ (𝒜.β f) / derivationAux_2 c' t 𝒜.D
    evalDerivation c' t ϑ 𝒜.W = 0 → derivationAux_2 c' t 𝒜.D ≠ 0 → (∀ f, β f ≠ 0) →
    (∀ H : MvPolynomial σ L, H.totalDegree ≤ e →
      (∀ α, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (H.coeff α) = 0) →
      eval (fun l => t (.inl l)) H = 0 → H = 0) →
    ∀ κ : ψ → EtaleCoord X.K L d fun f i => evalDerivation c' t ϑ (𝒜.z f i) / derivationAux_2 c' t 𝒜.D, (∀ j, (κ j).expBd β (n * k) ≠ 0) →
      ∃ k', PrimeWittVectorCond_13 X (fun j => (κ j).mvP4 β (n * k) (n ^ 3 * k)) (fun j => (κ j).tower) n k'
/-- 规定条件 PrimeCharPCond_75。 -/ def TaylorExpansionCond_8 : Prop :=
  WittTaylorExpansion.PrimeCharPCond_8 → UniformlyEncardCond.PrimeCharPCond_36 → PrimeSubfieldCond_40 → FiniteDimensionalIntermediateField → FiniteDimensionalPolyCond → PrimeCharPCond_75
/-- 要求存在满足条件的实数 C。 -/ def NumFieldFinrankCond_45 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  (∀ (x : 𝓞 F) (m : ℕ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
    ht (y : F) ≤ Real.log m + C * (1 + Real.log |(discr F : ℝ)|)) ∧
  ∀ (x : (F →+* ℂ) → ℂ) (L : ℝ), 0 ≤ L → (∀ τ, x (ComplexEmbedding.conjugate τ) = star (x τ) ∧ ‖x τ‖ ≤ 1) →
    ∃ y : F, (∀ τ : F →+* ℂ, ‖τ y - x τ‖ ≤ Real.exp (-L)) ∧ ht y ≤ L + C * (1 + Real.log |(discr F : ℝ)|)
/-- 要求存在满足所列约束的 θ。 -/ def NumFieldIdealCond_18 : Prop := ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  (𝔭 : Ideal (𝓞 E)), 𝔭.IsMaximal → finrank E F ^ 2 < Ideal.absNorm 𝔭 →
    ∃ θ : 𝓞 F, (Algebra.adjoin (𝓞 E) {θ}).toSubmodule ⊔ 𝔭 • ⊤ = ⊤
/-- 要求存在满足条件的实数 C'。 -/ def MatrixLinearIndependentCondition : Prop := ∀ (φ ζ : Type) [Fintype φ] [Fintype ζ] (d₀ N M : ℕ) (C : ℝ), 0 < N → ∃ C' : ℝ,
  ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), finrank ℚ F = d₀ →
    (∀ 𝔭 : Ideal (𝓞 E), 𝔭.IsMaximal → finrank E F ^ 2 < Ideal.absNorm 𝔭) → 1 ≤ J → Real.log |(discr F : ℝ)| ≤ C * J →
    (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (w : InfinitePlace F) i, w (z (a w) i) ≤ 1) →
    ∃ (κ : Fin 3 → EtaleCoord E F (finrank E F) z) (b' : FinitePlace E → Fin 3),
      (∀ j, (κ j).expBd β N ≠ 0 ∧ ht (κ j).θ ≤ C' * J ∧ ∀ f, ht ((κ j).ε f) ≤ C' * J) ∧
      (∀ (v : FinitePlace E) i, v ((κ (b' v)).tower i) ≤ 1) ∧ (∀ (v : InfinitePlace E) i, v ((κ 0).tower i) ≤ 1) ∧
      infinitePlaceMult_2 β a b - M * Real.log |(discr F : ℝ)| - C' ≤ infinitePlaceMult_2 (fun j => (κ j).mvP4 β N M) (fun _ => 0) b'
/-- 规定条件 MatrixLinearIndependentCondition。 -/ def GermCond : Prop := NumFieldFinrankCond_45 → NumFieldIdealCond_18 → MatrixLinearIndependentCondition
/-- 要求存在满足条件的实数 C。 -/ def NumFieldLogHeightCond_14 : Prop := ∀ d₀ : ℕ, ∃ C : ℝ, ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F], finrank ℚ F = d₀ →
    (∀ (θ : F) (a : Fin (finrank E F) → E), IntermediateField.adjoin E {θ} = ⊤ →
      ∀ j, ht (a j) ≤ C * (1 + ht θ + ht (∑ i, a i • θ ^ (i : ℕ)))) ∧
    ∀ (s : Set E) (L : ℝ), 0 ≤ L → IntermediateField.adjoin ℚ s = ⊤ → (∀ y ∈ s, ht y ≤ L) →
      Real.log |(discr E : ℝ)| ≤ C * (1 + L)
/-- 要求存在满足所列约束的 ρ。 -/ def NumFieldCond_46 : Prop := ∀ (γ τ : Type) [Fintype γ] [Fintype τ]
  (SrCan : ℝ → ∀ (E : Type) [Field E] [NumberField E], ℝ → (γ → E) → (τ → E) → Prop),
  (∀ ρ ρ', ρ ≤ ρ' → ∀ (E : Type) [Field E] [NumberField E] J c y, SrCan ρ E J c y → SrCan ρ' E J c y) →
  (∀ (γ' : Type) [Fintype γ'] (X : FieldCharZeroCharZeroContractionData) (c : γ ⊕ γ' → X.K) (y : τ → X.K) (T₀ : Fin X.s → τ),
    X.κ = IntermediateField.adjoin ℚ (Set.range c) → X.T = y ∘ T₀ →
    IntermediateField.adjoin ℚ (Set.range (Sum.elim c y)) = ⊤ → ∃ (G : Finset X.K) (e : ℕ), ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (E : Type) [Field E] [NumberField E] (J : ℝ) (z : PtA X.K E), (∀ g ∈ G, g ∈ z.A) →
        (∀ j, ht (z.val (c j)) ≤ ρ * J) → SrCan ρ E J (fun j => z.val (c (.inl j))) (fun l => z.val (y l)) →
        MvPolyAevalCond_2 e (η * J) fun i => z.val (X.T i)) →
  ∃ ρ > (0 : ℝ), ∀ (E : Type) [Field E] [NumberField E] (J : ℝ) (c : γ → E) (y : τ → E), 0 ≤ J →
    (∀ j, ht (c j) ≤ ρ * J) → ¬ SrCan ρ E J c y
/-- 规定条件 NumFieldCond_46。 -/ def DualCondCond_17 : Prop :=
  DualCond_2 → CharZeroH.CharZeroIntermediateFieldCond_20 → CharZeroH.CharZeroIsAlgCond_4 → CharZeroH.AlgIndependentIsAlg → NumFieldCond_46
/-- 规定条件 IdealMvPolyCond_53 ValEvalCond。 -/ def EtaleCoordinatesCond_18 : Prop := NumFieldFinrankCond_183 → PrimeCharPCond_75 → FiniteDimensionalIntermediateField → MatrixLinearIndependentCondition → NumFieldLogHeightCond_14 → NumFieldCond_46 →
  CharZeroH.CharZeroIntermediateFieldCond_13 → IdealMvPolyCond_53 ValEvalCond
end Arithmetic.LeadInlCarrier
end
end

/- P.M07110 -/
section
noncomputable section
namespace Arithmetic.LeadInlCarrier
open NumberField Module
open Classical in
/-- 规定所列各项结构映射条件。 -/ def NumFieldInfinitePlaceCond_39 : Prop := ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F],
  (∀ (v : InfinitePlace E) (x : F), v (Algebra.norm E x) ^ v.mult =
    ∏ w ∈ Finset.univ.filter fun w : InfinitePlace F => w.comap (algebraMap E F) = v, w x ^ w.mult) ∧
  ∃ below : FinitePlace F → FinitePlace E,
    (∀ w, (below w).maximalIdeal.asIdeal = w.maximalIdeal.asIdeal.comap (algebraMap (𝓞 E) (𝓞 F))) ∧
    ∀ v, ∃ S : Finset (FinitePlace F), (∀ w, w ∈ S ↔ below w = v) ∧ ∀ x : F, v (Algebra.norm E x) = ∏ w ∈ S, w x
/-- 要求存在满足条件的有限集 G。 -/ def FiniteDimensionalIntermediateField_2 : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (θ : L) (H : Finset L),
  IntermediateField.adjoin K {θ} = ⊤ → ∃ G : Finset K, ∀ (A : Subring K) (A' : Subring L) (hθ : θ ∈ A')
    (hA : ∀ y : A, algebraMap K L y ∈ A'), (∀ y ∈ G, y ∈ A) → ∀ w ∈ H, ∃ (hw : w ∈ A') (q : Polynomial A),
      q.map A.subtype = (Algebra.lmul K L w).charpoly ∧ ∀ (S : Type) [CommRing S] [IsDomain S] (χ : A →+* S)
        (χ' : Fin (finrank K L) → A' →+* S), (∀ s y, χ' s ⟨_, hA y⟩ = χ y) → (Function.Injective fun s => χ' s ⟨θ, hθ⟩) →
        q.map χ = ∏ s, (Polynomial.X - Polynomial.C (χ' s ⟨w, hw⟩))
/-- 规定所列各项绝对范数条件。 -/ def NumFieldIdealCond_25 : Prop := ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F],
  (Ideal.absNorm (differentIdeal (𝓞 E) (𝓞 F)) : ℤ) ≤ |discr F| ∧ ∀ (𝔭 : Ideal (𝓞 E)) (θ : 𝓞 F), 𝔭.IsMaximal →
    (Algebra.adjoin (𝓞 E) {θ}).toSubmodule ⊔ 𝔭 • ⊤ = ⊤ → ∃ c ∉ 𝔭,
      (∀ x : 𝓞 F, c • x ∈ Algebra.adjoin (𝓞 E) {θ}) ∧ ∀ δ ∈ differentIdeal (𝓞 E) (𝓞 F),
        Polynomial.aeval θ (Polynomial.derivative (minpoly (𝓞 E) θ)) ∣ c • δ
end Arithmetic.LeadInlCarrier
end
end

/- P.M68421 -/
section
noncomputable section
namespace Arithmetic.V.WittTaylorExpansion.EvalAddOfSqEqZeroIdealsTheory
open APF APF.PPM.WCP MvPolynomial Arithmetic.V Arithmetic.V.FinitePlaceCoreTheory
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier BallEtaleSizedIteratesData)
section zifyAux
variable {p : ℕ} [Fact p.Prime]
/-- 用多项式取值定义 wittVector_33。 -/ def wittVector_33 {S : Type} [CommRing S] (Φ : WVD.MulSubgroups S) (m : ℕ) : WVD.MulSubgroups (WittVector p S) where
  F γ := { carrier := {a | WVD.AnalyticAtH Φ γ m a}
           zero_mem' := WVD.AnalyticAtH.aevalIff
         , add_mem' := fun ha hb => WVD.AnalyticAtH.add ha hb
           neg_mem' := fun ha => WVD.AnalyticAtH.exAlgClos ha }
  one := WVD.AnalyticAtH.ackMem
  mul := fun ha hb => WVD.AnalyticAtH.mul ha hb
/-- 证明单调性。 -/ theorem monotoneWittVector_2 {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} (hΦ : Monotone Φ.F) (m : ℕ) :
    Monotone (wittVector_33 (p := p) Φ m).F := fun _ _ h _ ha => WVD.AnalyticAtH.mono hΦ ha h
end zifyAux
/-- 用系数定义 mvPolyAux_29。 -/ def mvPolyAux_29 {σ A : Type} [CommRing A] (𝔉 : WVD.MulSubgroups A) (w : σ → ℕ) (k : ℤ) : WVD.MulSubgroups (MvPolynomial σ A) where
  F x := { carrier := {P | ∀ a, P.coeff a ∈ 𝔉.F (x + k * Finsupp.weight w a)}
           zero_mem' := fun a => by simp
         , add_mem' := fun hP hQ a => by simpa using add_mem (hP a) (hQ a)
           neg_mem' := fun hP a => by rw [coeff_neg]; exact neg_mem (hP a) }
  one := by
    intro a
    classical
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using 𝔉.one
    · exact zero_mem _
  mul := by
    intro x y P Q hP hQ a
    classical
    rw [coeff_mul]
    refine sum_mem fun b hb => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have := 𝔉.mul (hP b.1) (hQ b.2)
    convert this using 2
    rw [← hb, map_add]; push_cast; ring
/-- 证明 (mvPolyAux_29 𝔉 w k).F 单调。 -/ theorem monotoneMvPoly_2 {σ A : Type} [CommRing A] {𝔉 : WVD.MulSubgroups A} (monotoneAux_94 : Monotone 𝔉.F) (w : σ → ℕ) (k : ℤ) :
    Monotone (mvPolyAux_29 𝔉 w k).F := fun _ _ h _ hP a => monotoneAux_94 (by linarith) (hP a)
/-- 用总次数定义 supportSup_3。 -/ def supportSup_3 {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  a.support.sup fun k => (a.coeff k).totalDegree + k
section Eval
variable {γ ι B : Type} [CommRing B]
/-- 证明左端属于 𝔉.F Q.totalDegree。 -/ theorem derivationMemTotalDegree (𝔉 : WVD.MulSubgroups B) (monotoneAux_94 : Monotone 𝔉.F) {c : γ → B} {x : ι → B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationAux_2 c x Q ∈ 𝔉.F Q.totalDegree := by
  rw [derivationAux_2, coe_eval₂Hom, eval₂_eq]
  refine sum_mem fun a ha => ?_
  have hvAux : ∀ v, Sum.elim c x v ∈ 𝔉.F 1 := fun v => by cases v <;> simp [hc, hx]
  have h1 : (∏ i ∈ a.support, Sum.elim c x i ^ a i) ∈ 𝔉.F (∑ i ∈ a.support, (a i : ℤ)) :=
    WVD.MulSubgroups.inlMemInr 𝔉 fun i _ => by simpa using WVD.MulSubgroups.pow 𝔉 (hvAux i) (a i)
  have h2 := 𝔉.mul (WVD.MulSubgroups.natAbsMvP 𝔉 (Q.coeff a)) h1
  refine monotoneAux_94 ?_ (by simpa using h2)
  have := le_totalDegree ha
  rw [Finsupp.sum] at this
  exact_mod_cast this
/-- 证明左端属于 𝔉.F (supportSup_3 a)。 -/ theorem evalDerivationMemSupportSup (𝔉 : WVD.MulSubgroups B) (monotoneAux_94 : Monotone 𝔉.F) {c : γ → B} {x : ι → B} {Θ : B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (hΘ : Θ ∈ 𝔉.F 1) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalDerivation c x Θ a ∈ 𝔉.F (supportSup_3 a) := by
  rw [evalDerivation, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine sum_mem fun k hk => ?_
  have h := 𝔉.mul (derivationMemTotalDegree 𝔉 monotoneAux_94 hc hx (a.coeff k)) (by simpa using WVD.MulSubgroups.pow 𝔉 hΘ k)
  refine monotoneAux_94 ?_ h
  have : (a.coeff k).totalDegree + k ≤ supportSup_3 a :=
    Finset.le_sup (f := fun k => (a.coeff k).totalDegree + k) hk
  exact_mod_cast this
variable {B' : Type} [CommRing B']
/-- 给出 g (derivationAux_2 c x Q) 的等价表达式。 -/ theorem wittVectorEqDerivation (g : B →+* B') (c : γ → B) (x : ι → B) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    g (derivationAux_2 c x Q) = derivationAux_2 (g ∘ c) (g ∘ x) Q := by
  show (g.comp (eval₂Hom (Int.castRingHom B) (Sum.elim c x))) Q = _
  rw [comp_eval₂Hom, RingHom.ext_int (g.comp (Int.castRingHom B)) (Int.castRingHom B')]
  have : (fun i => g (Sum.elim c x i)) = Sum.elim (g ∘ c) (g ∘ x) := funext fun i => by cases i <;> rfl
  rw [this]; rfl
/-- 给出 g (evalDerivation c x Θ a) 的等价表达式。 -/ theorem elimEq (g : B →+* B') (c : γ → B) (x : ι → B) (Θ : B) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    g (evalDerivation c x Θ a) = evalDerivation (g ∘ c) (g ∘ x) (g Θ) a := by
  rw [evalDerivation, Polynomial.hom_eval₂, evalDerivation]
  congr 1
  exact RingHom.ext fun Q => wittVectorEqDerivation g c x Q
/-- 证明左端属于 I。 -/ theorem evalDerivationMemI (I : Ideal B) (c : γ → B) {x x' : ι → B} {Θ carrierA : B} (hx : ∀ i, x i - x' i ∈ I)
    (hΘ : Θ - carrierA ∈ I) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : evalDerivation c x Θ a - evalDerivation c x' carrierA a ∈ I := by
  have h1 : (Ideal.Quotient.mk I) ∘ x = (Ideal.Quotient.mk I) ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, elimEq, elimEq, h1, Ideal.Quotient.eq.2 hΘ]
end Eval
section Weights
variable {p : ℕ} [Fact p.Prime]
/-- 取值为 p ^ v.1.2。 -/ def depAux_2 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : inrE dep) : ℕ := p ^ v.1.2
/-- 给出 ∑ k, domDeg p J k 的等价表达式。 -/ theorem sumEqFinsupp {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (J : ProjH fun _ : κ => n) :
    ∑ k, domDeg p J k = Finsupp.weight (depAux_2 p) J := by
  induction J using Finsupp.induction_linear with
  | zero => simp [domDeg]
  | add a b ha hb => simp only [domDeg, map_add, Finset.sum_add_distrib] at ha hb ⊢; rw [ha, hb]
  | single v k => simp [domDeg, depAux_2, Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 给出 idlEqP p 1 J * (p : ℝ) ^ n 的等价表达式。 -/ theorem powEqFinsupp {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (J : ProjH fun _ : ι => n) :
    idlEqP p 1 J * (p : ℝ) ^ n = (Finsupp.weight (depAux_2 p) J : ℝ) * p := by
  have h := finsuppEqPow (p := p) (dep := fun _ : ι => n) (n := n) (fun _ => le_rfl) Finset.univ J
  have h1 : valLtOne2 (Finset.univ : Finset ι) = 1 := funext fun l => by simp [valLtOne2]
  have h2 : dep3 p n (Finset.univ : Finset ι) = (depAux_2 p : inrE (fun _ : ι => n) → ℕ) :=
    funext fun v => by simp [dep3, depAux_2]
  rw [h1, h2] at h
  linarith
end Weights
section Ideals
/-- 用支撑定义 idealMvPoly_36。 -/ def idealMvPoly_36 (ν κ A : Type) [CommRing A] [Fintype ν] : Ideal (MvPolynomial (ν ⊕ κ) A) :=
  { carrier := {P | ∀ a ∈ P.support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)}
    zero_mem' := by simp
  , add_mem' := fun {P Q} hP hQ a ha => by
      classical
      rcases Finset.mem_union.mp (support_add ha) with h | h
      exacts [hP a h, hQ a h]
    smul_mem' := fun c {P} hP a ha => by
      classical
      rw [smul_eq_mul] at ha
      obtain ⟨d, -, e, he, rfl⟩ := Finset.mem_add.mp (support_mul c P ha)
      rcases hP e he with ⟨k, hk⟩ | h
      · exact .inl ⟨k, by simp only [Finsupp.add_apply]; omega⟩
      · exact .inr (h.trans (Finset.sum_le_sum fun l _ => by simp)) }
variable {ν κ A : Type} [CommRing A] [Fintype ν]
/-- 证明左端属于 idealMvPoly_36 ν κ A。 -/ theorem inrMembership_5 (k : κ) : (X (.inr k) : MvPolynomial (ν ⊕ κ) A) ∈ idealMvPoly_36 ν κ A := by
  intro a ha
  classical
  rw [mem_support_iff, coeff_X'] at ha
  split_ifs at ha with h
  · subst h; exact .inl ⟨k, by simp⟩
  · exact absurd rfl ha
/-- 证明左端属于 idealMvPoly_36 ν κ A。 -/ theorem inlMembership_5 (u : ν) : (X (.inl u) : MvPolynomial (ν ⊕ κ) A) ^ 2 ∈ idealMvPoly_36 ν κ A := by
  intro a ha
  classical
  rw [X_pow_eq_monomial, mem_support_iff, coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    refine .inr ?_
    calc 2 = (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl u) := by simp
      _ ≤ ∑ l, (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l) :=
        Finset.single_le_sum (f := fun l => (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  · exact absurd rfl ha
/-- 证明左端属于 I。 -/ theorem derivationMemI {γ ι B : Type} [CommRing B] (I : Ideal B) (c : γ → B) {x x' : ι → B}
    (hx : ∀ i, x i - x' i ∈ I) (Q : MvPolynomial (γ ⊕ ι) ℤ) : derivationAux_2 c x Q - derivationAux_2 c x' Q ∈ I := by
  have h1 : (Ideal.Quotient.mk I) ∘ x = (Ideal.Quotient.mk I) ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, wittVectorEqDerivation, wittVectorEqDerivation, h1]
/-- 证明左端属于 idealMvPoly_36 ν κ A。 -/ theorem evalDerivationMembership {γ : Type} (u : ν) (c : γ → MvPolynomial (ν ⊕ κ) A) {ι : Type}
    (x : ι → MvPolynomial (ν ⊕ κ) A) (Θ : MvPolynomial (ν ⊕ κ) A) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalDerivation c x (Θ + X (.inl u)) a - evalDerivation c x Θ a - evalDerivation c x Θ (Polynomial.derivative a) * X (.inl u) ∈
      idealMvPoly_36 ν κ A := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hy : (Ideal.Quotient.mk (idealMvPoly_36 ν κ A) (X (.inl u))) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact inlMembership_5 u
  rw [map_sub, map_sub, map_mul, elimEq, elimEq, elimEq, map_add]
  simp only [evalDerivation, ← Polynomial.eval_map]
  rw [Polynomial.eval_add_of_sq_eq_zero _ _ _ hy, Polynomial.derivative_map]
  ring
/-- 用理想定义 idealAux_14。 -/ def idealAux_14 {R : Type} [CommRing R] (𝔉 : WVD.MulSubgroups R) (htop : ∀ a, a ∈ 𝔉.F 0) (x : ℤ) : Ideal R :=
  { carrier := 𝔉.F x
    zero_mem' := zero_mem _
  , add_mem' := add_mem
    smul_mem' := fun c a ha => by simpa using 𝔉.mul (htop c) ha }
end Ideals
section erwAux_2
variable {σ A : Type} [CommRing A] {𝔉 : WVD.MulSubgroups A}
/-- 证明两组条件等价。 -/ theorem mvPolyIffCoeff (w : σ → ℕ) (k x : ℤ) (P : MvPolynomial σ A) :
    P ∈ (mvPolyAux_29 𝔉 w k).F x ↔ ∀ a, P.coeff a ∈ 𝔉.F (x + k * Finsupp.weight w a) := Iff.rfl
/-- 证明左端属于 (mvPolyAux_29 𝔉 w k).F x。 -/ theorem mvPolyMembership_4 (w : σ → ℕ) (k : ℤ) {z : A} {x : ℤ} (hz : z ∈ 𝔉.F x) :
    (C z : MvPolynomial σ A) ∈ (mvPolyAux_29 𝔉 w k).F x := by
  rw [mvPolyIffCoeff]
  intro a
  classical
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hz
  · exact zero_mem _
/-- 证明左端属于 (mvPolyAux_29 𝔉 w k).F 0。 -/ theorem mvPolyMembership_3 (monotoneAux_94 : Monotone 𝔉.F) (w : σ → ℕ) {k : ℤ} (hk : 0 ≤ k) (v : σ) :
    (X v : MvPolynomial σ A) ∈ (mvPolyAux_29 𝔉 w k).F 0 := by
  rw [mvPolyIffCoeff]
  intro a
  classical
  rw [coeff_X']
  split_ifs with h
  · exact monotoneAux_94 (by rw [zero_add]; exact mul_nonneg hk (Nat.cast_nonneg _)) 𝔉.one
  · exact zero_mem _
end erwAux_2
section EvalMvPolyCond
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B)
/-- 用总次数定义 maxSupportSup。 -/ def maxSupportSup : ℕ :=
  max (1 + max (supportSup_3 𝓜.W) (supportSup_3 (Polynomial.derivative 𝓜.W))) (2 + 𝓜.dl.totalDegree)
/-- 用支撑定义 univSup_7。 -/ def univSup_7 [Fintype Φ] : ℕ :=
  Finset.univ.sup (fun f => supportSup_3 (𝓜.el f)) + 2 + 2 * maxSupportSup 𝓜
variable {S : Type} [CommRing S]
/-- 用导数定义 mvPolyAux_144。 -/ def mvPolyAux_144 (c : γ → S) (T : Fin s → S) (Θ matrixAux_91 : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C matrixAux_91 * (evalDerivation (C ∘ c) (fun i => C (T i) + X (.inr i)) (C Θ + X (.inl ())) 𝓜.W -
    evalDerivation (C ∘ c) (C ∘ T) (C Θ) 𝓜.W - evalDerivation (C ∘ c) (C ∘ T) (C Θ) (Polynomial.derivative 𝓜.W) * X (.inl ()))
/-- 用导子定义 mvPolyAux_152。 -/ def mvPolyAux_152 (c : γ → S) (T : Fin s → S) (vb : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C vb * (derivationAux_2 (C ∘ c) (fun i => C (T i) + X (.inr i)) 𝓜.dl - derivationAux_2 (C ∘ c) (C ∘ T) 𝓜.dl) * (C vb + X (.inl ()))
/-- 用导子定义 stabRenaming。 -/ def stabRenaming (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S) (η η' : S) (f : Φ) : S :=
  v (𝓜.inv f) * (evalDerivation c (fun i => T i + ε i) (Θ + η) (𝓜.el f) * (vb + η') - evalDerivation c T Θ (𝓜.el f) * vb)
/-- 证明左端属于 idealMvPoly_36 Unit (Fin s) S。 -/ theorem mvPolyMembership_10 (c : γ → S) (T : Fin s → S) (Θ matrixAux_91 : S) :
    mvPolyAux_144 𝓜 c T Θ matrixAux_91 ∈ idealMvPoly_36 Unit (Fin s) S := by
  have h1 := evalDerivationMemI (idealMvPoly_36 Unit (Fin s) S) (C ∘ c) (x := fun i => C (T i) + X (.inr i))
    (x' := C ∘ T) (Θ := C Θ + X (.inl ())) (carrierA := C Θ + X (.inl ()))
    (fun i => by simpa using inrMembership_5 (ν := Unit) (A := S) i) (by simp) 𝓜.W
  have h2 := evalDerivationMembership (κ := Fin s) () (C ∘ c) (C ∘ T) (C Θ) 𝓜.W
  have := Ideal.mul_mem_left _ (-C matrixAux_91) (add_mem h1 h2)
  rw [mvPolyAux_144]
  convert this using 2
  ring
/-- 证明左端属于 idealMvPoly_36 Unit (Fin s) S。 -/ theorem mvPolyMembership_8 (c : γ → S) (T : Fin s → S) (vb : S) :
    mvPolyAux_152 𝓜 c T vb ∈ idealMvPoly_36 Unit (Fin s) S := by
  have h := derivationMemI (idealMvPoly_36 Unit (Fin s) S) (C ∘ c) (x := fun i => C (T i) + X (.inr i)) (x' := C ∘ T)
    (fun i => by simpa using inrMembership_5 (ν := Unit) (A := S) i) 𝓜.dl
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h)
section EtaleCoordinatesGenusCond
variable (𝔉 : WVD.MulSubgroups S) (monotoneAux_94 : Monotone 𝔉.F) {c : γ → S} {T : Fin s → S}
  (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1)
include monotoneAux_94 hc hT
/-- 证明 mvPolyAux_144 𝓜 c T Θ matrixAux_91 属于右端集合。 -/ theorem mvPolyMembership_11 {Θ matrixAux_91 : S} (hΘ : Θ ∈ 𝔉.F 1) (hMatrixMembership : matrixAux_91 ∈ 𝔉.F 1) :
    mvPolyAux_144 𝓜 c T Θ matrixAux_91 ∈ (mvPolyAux_29 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0).F (maxSupportSup 𝓜) := by
  set 𝔊 := mvPolyAux_29 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0
  have hm : Monotone 𝔊.F := monotoneMvPoly_2 monotoneAux_94 _ _
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
    fun v => hm zero_le_one (mvPolyMembership_3 monotoneAux_94 _ le_rfl v)
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 := fun h => mvPolyMembership_4 _ _ h
  have hc' : ∀ g, (C ∘ c) g ∈ 𝔊.F 1 := fun g => hC (hc g)
  have h1 := evalDerivationMemSupportSup 𝔊 hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i))) (add_mem (hC hΘ) (hX (.inl ()))) 𝓜.W
  have h2 := evalDerivationMemSupportSup 𝔊 hm hc' (fun i => hC (hT i)) (hC hΘ) 𝓜.W
  have h3 := 𝔊.mul (evalDerivationMemSupportSup 𝔊 hm hc' (fun i => hC (hT i)) (hC hΘ) (Polynomial.derivative 𝓜.W))
    (mvPolyMembership_3 monotoneAux_94 _ le_rfl (.inl ()))
  have h4 := sub_mem (sub_mem (hm (le_max_left (supportSup_3 𝓜.W : ℤ) (supportSup_3 (Polynomial.derivative 𝓜.W))) h1)
    (hm (le_max_left (supportSup_3 𝓜.W : ℤ) (supportSup_3 (Polynomial.derivative 𝓜.W))) h2))
    (hm (by simp) h3)
  have h5 := 𝔊.mul (neg_mem (hC hMatrixMembership)) h4
  rw [mvPolyAux_144]
  refine hm ?_ h5
  simp only [maxSupportSup]; push_cast; omega
/-- 证明 mvPolyAux_152 𝓜 c T vb 属于右端集合。 -/ theorem mvPolyMembership_9 {vb : S} (hvb : vb ∈ 𝔉.F 1) :
    mvPolyAux_152 𝓜 c T vb ∈ (mvPolyAux_29 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0).F (maxSupportSup 𝓜) := by
  set 𝔊 := mvPolyAux_29 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0
  have hm : Monotone 𝔊.F := monotoneMvPoly_2 monotoneAux_94 _ _
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
    fun v => hm zero_le_one (mvPolyMembership_3 monotoneAux_94 _ le_rfl v)
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 := fun h => mvPolyMembership_4 _ _ h
  have hc' : ∀ g, (C ∘ c) g ∈ 𝔊.F 1 := fun g => hC (hc g)
  have h1 := derivationMemTotalDegree 𝔊 hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i))) 𝓜.dl
  have h2 := derivationMemTotalDegree 𝔊 hm hc' (fun i => hC (hT i)) 𝓜.dl
  have h5 := 𝔊.mul (𝔊.mul (neg_mem (hC hvb)) (sub_mem h1 h2)) (add_mem (hC hvb) (hX (.inl ())))
  rw [mvPolyAux_152]
  refine hm ?_ h5
  simp only [maxSupportSup]; push_cast; omega
/-- 证明给定的归属条件。 -/ theorem matrixZModMemSupportSup {Θ vb : S} {v : Φ → S} {ε : Fin s → S} {η η' : S} (hΘ : Θ ∈ 𝔉.F 1) (hvb : vb ∈ 𝔉.F 1)
    (hvAux : ∀ f, v f ∈ 𝔉.F 1) (hε : ∀ i, ε i ∈ 𝔉.F 0) (hη : η ∈ 𝔉.F 0) (existsCongr : η' ∈ 𝔉.F 0) (f : Φ) :
    stabRenaming 𝓜 c T Θ vb v ε η η' f ∈ 𝔉.F (1 + (supportSup_3 (𝓜.el f) + 1)) := by
  have h1 := evalDerivationMemSupportSup 𝔉 monotoneAux_94 hc (fun i => add_mem (hT i) (monotoneAux_94 zero_le_one (hε i)))
    (add_mem hΘ (monotoneAux_94 zero_le_one hη)) (𝓜.el f)
  have h2 := 𝔉.mul h1 (add_mem hvb (monotoneAux_94 zero_le_one existsCongr))
  have h3 := 𝔉.mul (evalDerivationMemSupportSup 𝔉 monotoneAux_94 hc hT hΘ (𝓜.el f)) hvb
  exact 𝔉.mul (hvAux _) (sub_mem h2 h3)
end EtaleCoordinatesGenusCond
/-- 证明左端属于 I。 -/ theorem matrixZModMemI (I : Ideal S) (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) {ε : Fin s → S} {η η' : S}
    (hε : ∀ i, ε i ∈ I) (hη : η ∈ I) (existsCongr : η' ∈ I) (f : Φ) : stabRenaming 𝓜 c T Θ vb v ε η η' f ∈ I := by
  have hX := evalDerivationMemI I c (x := fun i => T i + ε i) (x' := T) (Θ := Θ + η) (carrierA := Θ)
    (fun i => by simpa using hε i) (by simpa using hη) (𝓜.el f)
  have : stabRenaming 𝓜 c T Θ vb v ε η η' f = v (𝓜.inv f) * ((evalDerivation c (fun i => T i + ε i) (Θ + η) (𝓜.el f) -
      evalDerivation c T Θ (𝓜.el f)) * (vb + η') + evalDerivation c T Θ (𝓜.el f) * η') := by rw [stabRenaming]; ring
  rw [this]
  exact I.mul_mem_left _ (add_mem (I.mul_mem_right _ hX) (I.mul_mem_left _ existsCongr))
variable {S' : Type} [CommRing S']
/-- 给出 g 的计算公式。 -/ theorem matrixZModEq_7 (g : S →+* S') (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S) (η η' : S)
    (f : Φ) : g (stabRenaming 𝓜 c T Θ vb v ε η η' f) =
      stabRenaming 𝓜 (g ∘ c) (g ∘ T) (g Θ) (g vb) (g ∘ v) (g ∘ ε) (g η) (g η') f := by
  simp only [stabRenaming, map_mul, map_sub, map_add, elimEq, Function.comp_def]
/-- 给出 eval₂Hom 的计算公式。 -/ theorem evalEqMatrix_2 (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S) (Θ matrixAux_91 : S) :
    eval₂Hom g y (mvPolyAux_144 𝓜 c T Θ matrixAux_91) = -g matrixAux_91 * (evalDerivation (g ∘ c) (fun i => g (T i) + y (.inr i))
      (g Θ + y (.inl ())) 𝓜.W - evalDerivation (g ∘ c) (g ∘ T) (g Θ) 𝓜.W -
      evalDerivation (g ∘ c) (g ∘ T) (g Θ) (Polynomial.derivative 𝓜.W) * y (.inl ())) := by
  simp only [mvPolyAux_144, map_mul, map_neg, map_sub, map_add, elimEq, Function.comp_def, eval₂Hom_C,
    eval₂Hom_X']
/-- 给出 eval₂Hom 的计算公式。 -/ theorem evalEqDerivation_2 (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S) (vb : S) :
    eval₂Hom g y (mvPolyAux_152 𝓜 c T vb) = -g vb * (derivationAux_2 (g ∘ c) (fun i => g (T i) + y (.inr i)) 𝓜.dl -
      derivationAux_2 (g ∘ c) (g ∘ T) 𝓜.dl) * (g vb + y (.inl ())) := by
  simp only [mvPolyAux_152, map_mul, map_neg, map_sub, map_add, wittVectorEqDerivation, Function.comp_def, eval₂Hom_C,
    eval₂Hom_X']
end EvalMvPolyCond
section Point
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B)
/-- 证明两组条件等价。 -/ theorem addIffWittVector {A : Type} [CommRing A] (m : ℕ) (a b : WittVector p A) :
    rowAux (m + 1) a b ↔ WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b := by
  rw [WVD.wittIffCoeff]
  exact ⟨fun h j hj => h j (Nat.lt_succ_of_le hj), fun h j hj => h j (Nat.le_of_lt_succ hj)⟩
/-- 选取满足所列约束的 carrierA。 -/ theorem existsWittVectorIsPoint (lift : PolyMonicCond_2) {A : Type} [CommRing A] [CharP A p] (m : ℕ) {c : γ → WittVector p A}
    {T ε : Fin s → WittVector p A} {Θ η η' : WittVector p A} {v : Φ → WittVector p A} (b e : Φ)
    (hP : IsPointAux 𝓜 c T Θ v) (hinv : ∀ f, v f * v (𝓜.inv f) = 1) (hb : v b * derivationAux_2 c T 𝓜.dl = 1)
    (he : v e * evalDerivation c T Θ (Polynomial.derivative 𝓜.W) = 1)
    (isNilpotentAux_21 : ∀ i, IsNilpotent ((ε i).coeff 0)) (isNilpotentCoeff_2 : IsNilpotent (η.coeff 0))
    (hη : WittVector.truncate (m + 1) η = WittVector.truncate (m + 1) (-v e * (evalDerivation c (fun i => T i + ε i)
      (Θ + η) 𝓜.W - evalDerivation c T Θ 𝓜.W - evalDerivation c T Θ (Polynomial.derivative 𝓜.W) * η)))
    (existsCongr : WittVector.truncate (m + 1) η' = WittVector.truncate (m + 1)
      (-v b * (derivationAux_2 c (fun i => T i + ε i) 𝓜.dl - derivationAux_2 c T 𝓜.dl) * (v b + η'))) :
    ∃ (carrierA : WittVector p A) (v' : Φ → WittVector p A), IsPointAux 𝓜 c (T + ε) carrierA v' ∧
      ∀ f, rowAux (m + 1) (v' f) (v f * (1 + stabRenaming 𝓜 c T Θ (v b) v ε η η' f)) := by
  set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
  set x : Fin s → WittVector p A := fun i => T i + ε i with hx
  have cc : ∀ w : WittVector p A, WittVector.constantCoeff w = w.coeff 0 := fun _ => rfl
  have h0 : ∀ i, WittVector.constantCoeff (x i) - WittVector.constantCoeff (T i) ∈ nilradical A := fun i => by
    rw [hx, map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 (isNilpotentAux_21 i)
  have hFrame4 : WittVector.constantCoeff (Θ + η) - WittVector.constantCoeff Θ ∈ nilradical A := by
    rw [map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 isNilpotentCoeff_2
  have hValueNeZero_26 : IsUnit (WittVector.constantCoeff (derivationAux_2 c x 𝓜.dl)) := by
    have h := derivationMemI (nilradical A) (WittVector.constantCoeff ∘ c) (x := WittVector.constantCoeff ∘ x)
      (x' := WittVector.constantCoeff ∘ T) h0 𝓜.dl
    rw [← wittVectorEqDerivation, ← wittVectorEqDerivation] at h
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hP.1.map WittVector.constantCoeff) (Commute.all _ _)
    rwa [add_sub_cancel] at this
  have hD : rowAux (m + 1) ((Polynomial.C (derivationAux_2 c x 𝓜.dl) * Polynomial.X - 1).eval (v b + η')) 0 := by
    rw [addIffWittVector]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, map_sub, map_mul, map_one, map_zero, map_add]
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hb'
    simp only [map_mul, map_neg, map_sub, map_add] at existsCongr
    linear_combination (tr (derivationAux_2 c T 𝓜.dl)) * existsCongr +
      (1 - (tr (derivationAux_2 c x 𝓜.dl) - tr (derivationAux_2 c T 𝓜.dl)) * (tr (v b) + tr η')) * hb'
  have hValEqOne : IsUnit (((Polynomial.derivative (Polynomial.C (derivationAux_2 c x 𝓜.dl) * Polynomial.X - 1)).eval
      (v b + η')).coeff 0) := by
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
      Polynomial.derivative_X, mul_one, zero_add, Polynomial.derivative_one, sub_zero, Polynomial.eval_C]
    exact hValueNeZero_26
  obtain ⟨d, hd, hFinrankEq_4⟩ := lift p A (m + 1) _ _ (Nat.succ_pos m) hD hValEqOne
  have hd1Aux : derivationAux_2 c x 𝓜.dl * d = 1 := by
    simpa [sub_eq_zero] using hd
  have hW : rowAux (m + 1) ((𝓜.W.map (derivationAux_2 c x)).eval (Θ + η)) 0 := by
    rw [addIffWittVector, Polynomial.eval_map, map_zero]
    change tr (evalDerivation c x (Θ + η) 𝓜.W) = 0
    have hPolyGtMap := congrArg tr hP.2.1
    have heAux := congrArg tr he
    simp only [map_mul, map_one, map_zero] at hPolyGtMap heAux
    simp only [map_mul, map_neg, map_sub] at hη
    linear_combination (tr (evalDerivation c T Θ (Polynomial.derivative 𝓜.W))) * hη -
      (tr (evalDerivation c x (Θ + η) 𝓜.W)) * heAux +
      (tr (v e) * tr (evalDerivation c T Θ (Polynomial.derivative 𝓜.W))) * hPolyGtMap +
      (tr (evalDerivation c T Θ (Polynomial.derivative 𝓜.W)) * tr η) * heAux
  have hIsUnitEqBy : IsUnit (((Polynomial.derivative (𝓜.W.map (derivationAux_2 c x))).eval (Θ + η)).coeff 0) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    change IsUnit (WittVector.constantCoeff (evalDerivation c x (Θ + η) (Polynomial.derivative 𝓜.W)))
    have h := evalDerivationMemI (nilradical A) (WittVector.constantCoeff ∘ c) (x := WittVector.constantCoeff ∘ x)
      (x' := WittVector.constantCoeff ∘ T) h0 hFrame4 (Polynomial.derivative 𝓜.W)
    rw [← elimEq, ← elimEq] at h
    have hu : IsUnit (evalDerivation c T Θ (Polynomial.derivative 𝓜.W)) := IsUnit.of_mul_eq_one_right (v e) he
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hu.map WittVector.constantCoeff) (Commute.all _ _)
    rwa [add_sub_cancel] at this
  obtain ⟨carrierA, hCarrierBd, hCarrierLift⟩ := lift p A (m + 1) _ _ (Nat.succ_pos m) hW hIsUnitEqBy
  rw [Polynomial.eval_map] at hCarrierBd
  refine ⟨carrierA, fun f => d * evalDerivation c x carrierA (𝓜.el f), ⟨IsUnit.of_mul_eq_one d hd1Aux, hCarrierBd, fun f => ?_⟩, fun f => ?_⟩
  · change derivationAux_2 c x 𝓜.dl * (d * evalDerivation c x carrierA (𝓜.el f)) = evalDerivation c x carrierA (𝓜.el f)
    rw [← mul_assoc, hd1Aux, one_mul]
  · rw [addIffWittVector] at hFinrankEq_4 hCarrierLift ⊢
    have hOneEq_13 : tr (evalDerivation c x carrierA (𝓜.el f)) = tr (evalDerivation c x (Θ + η) (𝓜.el f)) := by
      rw [elimEq, elimEq, hCarrierLift]
    have hinv' := congrArg tr (hinv f)
    have hPf := congrArg tr (hP.2.2 f)
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hinv' hPf hb'
    rw [map_mul, hFinrankEq_4, hOneEq_13]
    simp only [stabRenaming, ← hx, map_mul, map_add, map_sub, map_one]
    linear_combination (-(tr (evalDerivation c x (Θ + η) (𝓜.el f)) * (tr (v b) + tr η')) +
      tr (evalDerivation c T Θ (𝓜.el f)) * tr (v b)) * hinv' + (-tr (v b)) * hPf + tr (v f) * hb'
end Point
section Weight
variable {p : ℕ} [Fact p.Prime]
/-- 由 mvP14 构造 depAux_28。 -/ def depAux_28 (p : ℕ) (S : Type) [CommRing S] (κ : Type) (n : ℕ) : WVD.MulSubgroups (psIdl S fun _ : κ => n) :=
  WVD.mvP14 S fun v => -(depAux_2 p v : ℤ)
/-- 证明 P ∈ (depAux_28 p S κ n).F 0。 -/ theorem pMemDep_2 {S κ : Type} [CommRing S] {n : ℕ} (P : psIdl S fun _ : κ => n) : P ∈ (depAux_28 p S κ n).F 0 := by
  have := (WVD.mvPolyIff_3 (R := S) (w := depAux_2 p) (s := 0) (P := P)).2 fun a _ => Nat.zero_le _
  simpa [depAux_28] using this
/-- 证明 P 属于右端集合。 -/ theorem pMemDep_3 {S κ : Type} [CommRing S] [Fintype κ] [DecidableEq κ] {m j : ℕ}
    {P : psIdl S fun _ : κ => m + 1} (h : P ∈ smDep3 p (fun _ : κ => m + 1) S 1 ((p : ℝ) ^ j / p ^ m)) :
    P ∈ (depAux_28 p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have hw : WVD.SuppFinsupp (depAux_2 p) (p ^ j) P := fun a ha => by
    have h1 : (p : ℝ) ^ j / p ^ m ≤ idlEqP p 1 a := ((mem_restrictSupport_iff _).1 h) (Finset.mem_coe.2 ha)
    have h2 := powEqFinsupp (p := p) a
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have key : (p : ℝ) ^ j / p ^ m * p ^ (m + 1) = p ^ j * p := by field_simp; ring
    have h3 : (p : ℝ) ^ j * p ≤ (Finsupp.weight (depAux_2 p) a : ℝ) * p := by
      rw [← key, ← h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    exact_mod_cast le_of_mul_le_mul_right h3 hp
  have := (WVD.mvPolyIff_3 (R := S) (w := depAux_2 p) (s := p ^ j)).2 hw
  simpa [depAux_28] using this
/-- 证明给定的归属条件。 -/ theorem aevalEqMemDep_2 {S κ : Type} [CommRing S] {m j : ℕ} (i : κ) (hj : j ≤ m) :
    (aevalId p (fun _ : κ => m + 1) S i).coeff j ∈ (depAux_28 p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have h : (aevalId p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [aevalId, hj]
  rw [h]
  have := WVD.mvPMem2 (R := S) (fun v : inrE (fun _ : κ => m + 1) => -(depAux_2 p v : ℤ)) ⟨(i, j), Nat.lt_succ_of_le hj⟩
  simpa [depAux_2, depAux_28] using this
/-- 化简左端为 WittVector.truncate (m + 1) (ε i)。 -/ theorem wittVectorEq_10 {S A κ : Type} [CommRing S] [CommRing A] {m : ℕ} (g : S →+* A)
    (ε : κ → WittVector p A) (i : κ) :
    WittVector.truncate (m + 1) (WittVector.map (eval₂Hom g fun x : inrE (fun _ : κ => m + 1) => (ε x.1.1).coeff x.1.2)
      (aevalId p (fun _ : κ => m + 1) S i)) = WittVector.truncate (m + 1) (ε i) := by
  refine WVD.wittIffCoeff.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  have h : (aevalId p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by simp [aevalId, hj]
  rw [h]
  exact eval₂Hom_X' _ _ _
/-- 证明条件 IsNilpotent ((ε x.1.1).coeff x.1.2)。 -/ theorem isNilpotentCoeff {A κ K : Type} [CommRing A] [Field K] [Algebra K A] [Fintype κ] [DecidableEq κ]
    {m t : ℕ} (ε : Pt p κ A) (hε : ∀ J : ProjH fun _ : κ => m + 1, (t : ℝ) ≤ idlEqP p 1 J → ev K _ ε (monomial J 1) = 0)
    (x : inrE (fun _ : κ => m + 1)) : IsNilpotent ((ε x.1.1).coeff x.1.2) := by
  refine ⟨t * p ^ (m + 1), ?_⟩
  have hdegAux : (t : ℝ) ≤ idlEqP p 1 (Finsupp.single x (t * p ^ (m + 1))) := by
    have h2 := powEqFinsupp (p := p) (Finsupp.single x (t * p ^ (m + 1)))
    have hw : Finsupp.weight (depAux_2 p) (Finsupp.single x (t * p ^ (m + 1))) = t * p ^ (m + 1) * p ^ x.1.2 := by
      rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [depAux_2, smul_eq_mul]
    rw [hw] at h2
    push_cast at h2
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have hpn : (0 : ℝ) < (p : ℝ) ^ (m + 1) := by positivity
    have hdeq : idlEqP p 1 (Finsupp.single x (t * p ^ (m + 1))) = t * ((p : ℝ) ^ x.1.2 * p) := by
      apply mul_right_cancel₀ hpn.ne'
      rw [h2]; ring
    rw [hdeq]
    exact le_mul_of_one_le_right (Nat.cast_nonneg t) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1) hp1)
  have h0 := hε _ hdegAux
  simp only [ev, aeval_monomial, map_one, one_mul] at h0
  rwa [Finsupp.prod_single_index (by simp)] at h0
end Weight
end Arithmetic.V.WittTaylorExpansion.EvalAddOfSqEqZeroIdealsTheory
end
end

/- P.M35972 -/
section
noncomputable section
namespace Arithmetic.V.WittTaylorExpansion
open APF.PPM.WCP MvPolynomial
section natCastNonneg_2
variable {σ S : Type} [CommRing S]
/-- 用系数定义 mvPolyAux_29。 -/ def mvPolyAux_29 (Φ : WVD.MulSubgroups S) (w : (σ →₀ ℕ) →+ ℤ) : WVD.MulSubgroups (MvPolynomial σ S) where
  F x :=
    { carrier := {P | ∀ J, P.coeff J ∈ Φ.F (x + w J)}
    , add_mem' := fun {a b} ha hb J => add_mem (ha J) (hb J)
      zero_mem' := fun J => zero_mem _
      neg_mem' := fun {a} ha J => by rw [coeff_neg]; exact neg_mem (ha J) }
  one J := by
    classical
    show (1 : MvPolynomial σ S).coeff J ∈ Φ.F (0 + w J)
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using Φ.one
    · exact zero_mem _
  mul {x y a b} ha hb J := by
    classical
    show (a * b).coeff J ∈ Φ.F (x + y + w J)
    rw [coeff_mul]
    refine sum_mem fun e he => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at he
    have hxy : x + y + w J = x + w e.1 + (y + w e.2) := by rw [← he, map_add]; ring
    rw [hxy]
    exact Φ.mul (ha e.1) (hb e.2)
/-- 证明两组条件等价。 -/ theorem mvPolyIffCoeff {Φ : WVD.MulSubgroups S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} {P : MvPolynomial σ S} :
    P ∈ (mvPolyAux_29 Φ w).F x ↔ ∀ J, P.coeff J ∈ Φ.F (x + w J) := Iff.rfl
/-- 证明 (mvPolyAux_29 Φ w).F 单调。 -/ theorem monotoneMvPoly_2 {Φ : WVD.MulSubgroups S} (hΦ : Monotone Φ.F) (w : (σ →₀ ℕ) →+ ℤ) :
    Monotone (mvPolyAux_29 Φ w).F := fun x y h P hP J =>
  hΦ (by linarith) ((mvPolyIffCoeff.1 hP) J)
variable (S) in
/-- 由 F 构造 submodAux_137。 -/ def submodAux_137 : WVD.MulSubgroups S where
  F x := if 0 ≤ x then ⊤ else ⊥
  one := by simp
  mul {x y a b} ha hb := by
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · simp [add_nonneg hx hy]
      · simp only [hy, ite_false, AddSubgroup.mem_bot] at hb
        rw [hb, mul_zero]; exact zero_mem _
    · simp only [hx, ite_false, AddSubgroup.mem_bot] at ha
      rw [ha, zero_mul]; exact zero_mem _
/-- 证明两组条件等价。 -/ theorem submodIff_22 {x : ℤ} {a : S} : a ∈ (submodAux_137 S).F x ↔ 0 ≤ x ∨ a = 0 := by
  show a ∈ (if 0 ≤ x then ⊤ else ⊥ : AddSubgroup S) ↔ _
  split_ifs with h <;> simp [h]
/-- 证明 (submodAux_137 S).F 单调。 -/ theorem monotoneSubmod : Monotone (submodAux_137 S).F := fun x y h a ha => by
  rw [submodIff_22] at ha ⊢
  rcases ha with ha | ha
  · exact Or.inl (ha.trans h)
  · exact Or.inr ha
end natCastNonneg_2
section sm82
variable {p : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R] {F : WVD.MulSubgroups R} {m : ℕ}
/-- 归纳得维特分量所需的滤过条件。 -/ theorem finsuppGtPow (z : σ → WittVector p R) (γ : σ → ℤ) (hz : ∀ v, WVD.AnalyticAtH F (γ v) m (z v))
    (d : σ →₀ ℕ) : WVD.AnalyticAtH F (Finsupp.weight γ d) m (d.prod fun v e => z v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (WVD.AnalyticAtH.ackMem : WVD.AnalyticAtH F 0 m (1 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _), map_add, Finsupp.weight_single,
      nsmul_eq_mul]
    exact ((hz v).pow k).mul ih
/-- 证明维特分量所需的滤过条件。 -/ theorem powZeroSubSelf_2 {z z' : WittVector p R} {γ δ : ℤ} (hz : WVD.AnalyticAtH F γ m z)
    (hz' : WVD.AnalyticAtH F γ m z') (hd : WVD.AnalyticAtH F (δ + γ) m (z - z')) (k : ℕ) :
    WVD.AnalyticAtH F (δ + k * γ) m (z ^ k - z' ^ k) := by
  rcases k with _ | k
  · simp only [pow_zero, sub_self]; exact WVD.AnalyticAtH.aevalIff
  rw [← geom_sum₂_mul]
  refine ((WVD.AnalyticAtH.mprA (γ := k * γ) fun i hi => ?_).mul hd).ofeqA (by push_cast; ring)
  have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ((hz.pow i).mul (hz'.pow (k + 1 - 1 - i))).ofeqA ?_
  rw [Nat.add_sub_cancel, Nat.cast_sub hi]; ring
/-- 归纳得维特分量所需的滤过条件。 -/ theorem finsuppGtPow_2 (z z' : σ → WittVector p R) (γ : σ → ℤ) (δ : ℤ)
    (hz : ∀ v, WVD.AnalyticAtH F (γ v) m (z v)) (hz' : ∀ v, WVD.AnalyticAtH F (γ v) m (z' v))
    (hd : ∀ v, WVD.AnalyticAtH F (δ + γ v) m (z v - z' v)) (d : σ →₀ ℕ) :
    WVD.AnalyticAtH F (δ + Finsupp.weight γ d) m ((d.prod fun v e => z v ^ e) - d.prod fun v e => z' v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simp only [Finsupp.prod_zero_index, sub_self]; exact WVD.AnalyticAtH.aevalIff
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _),
      Finsupp.prod_single_index (h := fun v e => z' v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul,
      show ∀ a a' c c' : WittVector p R, a * c - a' * c' = a * (c - c') + (a - a') * c' from
        fun _ _ _ _ => by ring]
    exact ((((hz v).pow k).mul ih).ofeqA (by ring)).add
      (((powZeroSubSelf_2 (hz v) (hz' v) (hd v) k).mul (finsuppGtPow z' γ hz' b)).ofeqA (by ring))
end sm82
section weights
variable {κ : Type} {dep : κ → ℕ}
/-- 用单项式权重定义 depAux_2。 -/ def depAux_2 (p : ℕ) (dep : κ → ℕ) : ProjH dep →+ ℤ := Finsupp.weight fun v : inrE dep => (p : ℤ) ^ v.1.2
/-- 给出 depAux_2 p dep J 的等价表达式。 -/ theorem depEqSum_3 (p : ℕ) [Fintype κ] [DecidableEq κ] (J : ProjH dep) :
    depAux_2 p dep J = ∑ l, (domDeg p J l : ℤ) := by
  induction J using Finsupp.induction_linear with
  | zero => simp [domDeg]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [domDeg, map_add, Nat.cast_add]
  | single v k =>
    rw [depAux_2, Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [domDeg, Finsupp.weight_single]
    · intro l _ hl
      simp [domDeg, Finsupp.weight_single, Ne.symm hl]
    · simp
/-- 给出 idlEqP p 1 J 的等价表达式。 -/ theorem depEq_78 {p : ℕ} [Fact p.Prime] [Fintype κ] [DecidableEq κ] {m : ℕ}
    (J : ProjH fun _ : κ => m + 1) : idlEqP p 1 J = (depAux_2 p _ J : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [depE, depEqSum_3]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.one_apply, one_mul]
  rw [pow_succ, mul_div_mul_right _ _ hp]
/-- 给出单项式权重的等价表达式。 -/ theorem finsuppEqInl_2 {ν : Type} [Fintype ν] [Fintype κ] (a b : ℤ) (d : ν ⊕ κ →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ : ν => a) fun _ : κ => b) d =
      a * ∑ l, (d (.inl l) : ℤ) + b * ∑ k, (d (.inr k) : ℤ) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul, mul_comm]
end weights
section points
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
/-- 证明维特分量所需的滤过条件。 -/ theorem mvPolyWittVector_9 {σ : Type} (Φ : WVD.MulSubgroups S) (w : (σ →₀ ℕ) →+ ℤ) {γ : ℤ} {m : ℕ} {a : WittVector p S}
    (ha : WVD.AnalyticAtH Φ γ m a) :
    WVD.AnalyticAtH (mvPolyAux_29 Φ w) γ m (WittVector.map (C : S →+* MvPolynomial σ S) a) := by
  classical
  intro j hj
  rw [WittVector.map_coeff, mvPolyIffCoeff]
  intro J
  rw [coeff_C]
  split_ifs with hJA
  · subst hJA; simpa using ha j hj
  · exact zero_mem _
omit [Fact p.Prime] in
/-- 证明维特分量所需的滤过条件。 -/ theorem submodAux_315 {m : ℕ} (a : WittVector p S) : WVD.AnalyticAtH (submodAux_137 S) 0 m a := fun j _ => by
  rw [submodIff_22]; left; simp
omit [Fact p.Prime] in
/-- 证明左端属于 (mvPolyAux_29 Φ w).F x。 -/ theorem mvPolyMembership_3 {σ : Type} {Φ : WVD.MulSubgroups S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} (v : σ)
    (h1 : x + w (Finsupp.single v 1) = 0) : (X v : MvPolynomial σ S) ∈ (mvPolyAux_29 Φ w).F x := by
  classical
  rw [mvPolyIffCoeff]
  intro J
  rw [coeff_X]
  split_ifs with hJA
  · subst hJA; rw [h1]; exact Φ.one
  · exact zero_mem _
omit [Fact p.Prime] in
/-- 证明 (X v : psIdl S dep) 属于右端集合。 -/ theorem depMemMvPoly {κ : Type} {dep : κ → ℕ} (Φ : WVD.MulSubgroups S) (k : ℤ) (v : inrE dep) :
    (X v : psIdl S dep) ∈ (mvPolyAux_29 Φ (k • depAux_2 p dep)).F (-k * (p : ℤ) ^ v.1.2) :=
  mvPolyMembership_3 v (by simp [depAux_2, Finsupp.weight_single])
omit [Fact p.Prime] in
/-- 证明维特分量所需的滤过条件。 -/ theorem depAevalEq {κ : Type} {dep : κ → ℕ} (Φ : WVD.MulSubgroups S) (k : ℤ) (m : ℕ) (l : κ) :
    WVD.AnalyticAtH (mvPolyAux_29 Φ (k • depAux_2 p dep)) (-k) m (aevalId p dep S l) := by
  intro j _
  show (if h : j < dep l then (X (⟨(l, j), h⟩ : inrE dep) : MvPolynomial (inrE dep) S) else 0) ∈
    (mvPolyAux_29 Φ (k • depAux_2 p dep)).F (-k * (p : ℤ) ^ j)
  split_ifs with h
  · exact depMemMvPoly Φ k ⟨(l, j), h⟩
  · exact zero_mem _
end points
section natCastNonneg_3
variable {ν κ : Type} [Fintype ν] [Fintype κ]
/-- 证明所列各项有限和条件。 -/ theorem inlBound_8 {d : ν ⊕ κ →₀ ℕ} (h : (∃ k, d (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, d (.inl l)) :
    2 ≤ ∑ l, (d (.inl l) : ℤ) + 2 * ∑ k, (d (.inr k) : ℤ) ∧
      1 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
  have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  rcases h with ⟨k, hk⟩ | h
  · have h1 : (1 : ℤ) ≤ d (.inr k) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have h2 : (d (.inr k) : ℤ) ≤ ∑ k, (d (.inr k) : ℤ) :=
      Finset.single_le_sum (f := fun k => (d (.inr k) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ k)
    constructor <;> linarith
  · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    constructor <;> linarith
/-- 以 2 作为有限和的下界。 -/ theorem inlBound_7 {d : ν ⊕ κ →₀ ℕ} (h : (∃ k, d (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, d (.inl l))
    (hl : ∃ l, d (.inl l) ≠ 0) : 2 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
  have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  obtain ⟨l, hl⟩ := hl
  have h1 : (1 : ℤ) ≤ d (.inl l) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl
  have h2 : (d (.inl l) : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) :=
    Finset.single_le_sum (f := fun l => (d (.inl l) : ℤ)) (fun _ _ => Int.natCast_nonneg _) (Finset.mem_univ l)
  rcases h with ⟨k, hk⟩ | h
  · have h3 : (1 : ℤ) ≤ d (.inr k) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have h4 : (d (.inr k) : ℤ) ≤ ∑ k, (d (.inr k) : ℤ) :=
      Finset.single_le_sum (f := fun k => (d (.inr k) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ k)
    linarith
  · have h3 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    linarith
end natCastNonneg_3
section iteration
variable {p : ℕ} [Fact p.Prime] {S ν κ : Type} [CommRing S]
/-- 用代入值定义 wittVector_81。 -/ def wittVector_81 (m : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S))
    (η : Pt p ν (psIdl S fun _ : κ => m + 1)) (i : ν) : WittVector p (psIdl S fun _ : κ => m + 1) :=
  eval₂ (WittVector.map C) (Sum.elim η (aevalId p _ S)) (N i)
/-- 证明条件 AnalyticAtH。 -/ theorem mvPolyGtWittVector_3 [Fintype ν] [Fintype κ] {Φ : WVD.MulSubgroups S} (hΦ : Monotone Φ.F) {m c : ℕ}
    {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)} (hN : ∀ i a, WVD.AnalyticAtH Φ c m ((N i).coeff a))
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η : Pt p ν (psIdl S fun _ : κ => m + 1)}
    (hΨ : ∀ i, WVD.AnalyticAtH (mvPolyAux_29 Φ ((2 * c : ℤ) • depAux_2 p fun _ : κ => m + 1)) (-c) m (η i))
    (hΓ : ∀ i, WVD.AnalyticAtH (mvPolyAux_29 (submodAux_137 S) (depAux_2 p fun _ : κ => m + 1)) (-1) m (η i)) (i : ν) :
    WVD.AnalyticAtH (mvPolyAux_29 Φ ((2 * c : ℤ) • depAux_2 p fun _ : κ => m + 1)) (-c) m (wittVector_81 m N η i) ∧
      WVD.AnalyticAtH (mvPolyAux_29 (submodAux_137 S) (depAux_2 p fun _ : κ => m + 1)) (-1) m (wittVector_81 m N η i) := by
  rw [wittVector_81, eval₂_eq]
  constructor
  · have hz : ∀ v, WVD.AnalyticAtH (mvPolyAux_29 Φ ((2 * c : ℤ) • depAux_2 p fun _ : κ => m + 1))
        (Sum.elim (fun _ : ν => -(c : ℤ)) (fun _ : κ => -(2 * c : ℤ)) v) m (Sum.elim η (aevalId p _ S) v) := by
      rintro (l | l)
      · exact hΨ l
      · exact depAevalEq Φ (2 * c) m l
    refine WVD.AnalyticAtH.mprA fun d hd => ?_
    refine ((mvPolyWittVector_9 Φ _ (hN i d)).mul (finsuppGtPow _ _ hz d)).mono (monotoneMvPoly_2 hΦ _) ?_
    rw [finsuppEqInl_2]
    have h2 := (inlBound_8 (hsupp i d hd)).1
    nlinarith [mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg c)]
  · have hz : ∀ v, WVD.AnalyticAtH (mvPolyAux_29 (submodAux_137 S) (depAux_2 p fun _ : κ => m + 1))
        (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim η (aevalId p _ S) v) := by
      rintro (l | l)
      · exact hΓ l
      · simpa using depAevalEq (submodAux_137 S) 1 m l
    refine WVD.AnalyticAtH.mprA fun d hd => ?_
    refine ((mvPolyWittVector_9 (submodAux_137 S) _ (submodAux_315 (m := m) ((N i).coeff d))).mul
      (finsuppGtPow _ _ hz d)).mono (monotoneMvPoly_2 monotoneSubmod _) ?_
    rw [finsuppEqInl_2]
    have h1 := (inlBound_8 (hsupp i d hd)).2
    linarith
/-- 证明维特分量所需的滤过条件。 -/ theorem mvPolyGtWittVector_2 [Fintype ν] [Fintype κ] {m : ℕ} {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)}
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η η' : Pt p ν (psIdl S fun _ : κ => m + 1)} {r : ℕ}
    (hη : ∀ i, WVD.AnalyticAtH (mvPolyAux_29 (submodAux_137 S) (depAux_2 p fun _ : κ => m + 1)) (-1) m (η i))
    (existsCongr : ∀ i, WVD.AnalyticAtH (mvPolyAux_29 (submodAux_137 S) (depAux_2 p fun _ : κ => m + 1)) (-1) m (η' i))
    (hd : ∀ i, WVD.AnalyticAtH (mvPolyAux_29 (submodAux_137 S) (depAux_2 p fun _ : κ => m + 1)) (-(r : ℤ) - 1) m
      (η i - η' i)) (i : ν) :
    WVD.AnalyticAtH (mvPolyAux_29 (submodAux_137 S) (depAux_2 p fun _ : κ => m + 1)) (-(r : ℤ) - 2) m
      (wittVector_81 m N η i - wittVector_81 m N η' i) := by
  rw [wittVector_81, wittVector_81, eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine WVD.AnalyticAtH.mprA fun d hd' => ?_
  rw [← mul_sub]
  by_cases hA : ∀ l, d (.inl l) = 0
  · have he : (∏ v ∈ d.support, Sum.elim η (aevalId p _ S) v ^ d v) =
        ∏ v ∈ d.support, Sum.elim η' (aevalId p _ S) v ^ d v := by
      refine Finset.prod_congr rfl fun v hvAux => ?_
      rcases v with l | l
      · exact absurd (hA l) (Finsupp.mem_support_iff.mp hvAux)
      · rfl
    rw [he, sub_self, mul_zero]
    exact WVD.AnalyticAtH.aevalIff
  · push Not at hA
    have hz : ∀ ζ : Pt p ν (psIdl S fun _ : κ => m + 1),
        (∀ i, WVD.AnalyticAtH (mvPolyAux_29 (submodAux_137 S) (depAux_2 p fun _ : κ => m + 1)) (-1) m (ζ i)) →
        ∀ v, WVD.AnalyticAtH (mvPolyAux_29 (submodAux_137 S) (depAux_2 p fun _ : κ => m + 1))
          (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim ζ (aevalId p _ S) v) := by
      intro ζ hζ v
      rcases v with l | l
      · exact hζ l
      · simpa using depAevalEq (submodAux_137 S) 1 m l
    have hRangeNotMem : ∀ v, WVD.AnalyticAtH (mvPolyAux_29 (submodAux_137 S) (depAux_2 p fun _ : κ => m + 1))
        (-(r : ℤ) + Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
        (Sum.elim η (aevalId p _ S) v - Sum.elim η' (aevalId p _ S) v) := by
      rintro (l | l)
      · exact (hd l).ofeqA (by simp only [Sum.elim_inl]; ring)
      · simp only [Sum.elim_inr, sub_self]
        exact WVD.AnalyticAtH.aevalIff
    refine ((mvPolyWittVector_9 (submodAux_137 S) _ (submodAux_315 (m := m) ((N i).coeff d))).mul
      (finsuppGtPow_2 _ _ _ _ (hz η hη) (hz η' existsCongr) hRangeNotMem d)).mono (monotoneMvPoly_2 monotoneSubmod _) ?_
    rw [finsuppEqInl_2]
    have h2 := inlBound_7 (hsupp i d hd') hA
    linarith
end iteration
/-- 证明条件 PrimeMvPolyCond。 -/ theorem hsuppWittVector : PrimeMvPolyCond := by
  intro p _ S ν κ _ _ _ _ Φ m c t N hΦ hN hsupp
  have e : ∀ n, (wittVector_81 m N)^[n + 1] 0 = wittVector_81 m N ((wittVector_81 m N)^[n] 0) :=
    fun n => Function.iterate_succ_apply' _ _ _
  have good : ∀ r i,
      WVD.AnalyticAtH (mvPolyAux_29 Φ ((2 * c : ℤ) • depAux_2 p fun _ : κ => m + 1)) (-c) m
        ((wittVector_81 m N)^[r] 0 i) ∧
      WVD.AnalyticAtH (mvPolyAux_29 (submodAux_137 S) (depAux_2 p fun _ : κ => m + 1)) (-1) m
        ((wittVector_81 m N)^[r] 0 i) := by
    intro r
    induction r with
    | zero => intro i; exact ⟨WVD.AnalyticAtH.aevalIff, WVD.AnalyticAtH.aevalIff⟩
    | succ r ih =>
      intro i
      rw [e r]
      exact mvPolyGtWittVector_3 hΦ hN hsupp (fun i => (ih i).1) (fun i => (ih i).2) i
  have diff : ∀ r : ℕ, ∀ i, WVD.AnalyticAtH (mvPolyAux_29 (submodAux_137 S) (depAux_2 p fun _ : κ => m + 1)) (-(r : ℤ) - 1) m
      ((wittVector_81 m N)^[r + 1] 0 i - (wittVector_81 m N)^[r] 0 i) := by
    intro r
    induction r with
    | zero => intro i; simpa using (good 1 i).2
    | succ r ih =>
      intro i
      have h := mvPolyGtWittVector_2 hsupp (fun i => (good (r + 1) i).2) (fun i => (good r i).2) ih i
      rw [← e (r + 1), ← e r] at h
      exact h.ofeqA (by push_cast; ring)
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  refine ⟨(wittVector_81 m N)^[t * p ^ m] 0, fun i j hj => ⟨?_, ?_, ?_⟩⟩
  · have h := mvPolyIffCoeff.1 ((good (t * p ^ m) i).2 j hj)
    rw [smDep3, mem_restrictSupport_iff]
    intro J hJA
    rcases submodIff_22.1 (h J) with h0 | h0
    · show (p : ℝ) ^ j / (p : ℝ) ^ m ≤ idlEqP p 1 J
      rw [depEq_78, div_le_div_iff_of_pos_right hpmAux]
      have h1 : (p : ℤ) ^ j ≤ depAux_2 p (fun _ : κ => m + 1) J := by linarith
      exact_mod_cast h1
    · exact absurd h0 (mem_support_iff.mp hJA)
  · intro J
    refine hΦ ?_ (mvPolyIffCoeff.1 ((good (t * p ^ m) i).1 j hj) J)
    rw [AddMonoidHom.smul_apply, smul_eq_mul, depEqSum_3]
    have h0 : (0 : ℤ) ≤ c * p ^ j := by positivity
    linarith
  · have e' : eval₂ (WittVector.map C) (Sum.elim ((wittVector_81 m N)^[t * p ^ m] 0)
        (aevalId p (fun _ : κ => m + 1) S)) (N i) = (wittVector_81 m N)^[t * p ^ m + 1] 0 i := by
      rw [e]; rfl
    rw [e', ← neg_sub]
    have h := mvPolyIffCoeff.1 ((diff (t * p ^ m) i).exAlgClos j hj)
    rw [smDep3, mem_restrictSupport_iff]
    intro J hJA
    rcases submodIff_22.1 (h J) with h0 | h0
    · show (t : ℝ) ≤ idlEqP p 1 J
      rw [depEq_78, le_div_iff₀ hpmAux]
      have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ hp1
      have h2 : ((t * p ^ m : ℕ) : ℤ) + 1 ≤ (((t * p ^ m : ℕ) : ℤ) + 1) * (p : ℤ) ^ j :=
        le_mul_of_one_le_right (by positivity) h1
      have h3 : ((t * p ^ m : ℕ) : ℤ) ≤ depAux_2 p (fun _ : κ => m + 1) J := by nlinarith
      push_cast at h3
      exact_mod_cast h3
    · exact absurd h0 (mem_support_iff.mp hJA)
end Arithmetic.V.WittTaylorExpansion
end
end

/- P.M85256 -/
section
noncomputable section
namespace Arithmetic.V.WittTaylorExpansion
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier BallEtaleSizedIteratesData AvoidsCenters)
/-- 证明条件 ArithTaylorExpansionCond。 -/ theorem aevalEq_54 : ArithTaylorExpansionCond := by
  intro hGGIndepHspanHsize p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', hdegAux, -, htRank⟩ := (hGGIndepHspanHsize p K n).2.2.2.2 k R hn hR
  refine ⟨R', hdegAux, ?_⟩
  let u : Pt p (Option ζ) (MatCoeffCarrier K n (Option ζ)) := aevalId p (fun _ : Option ζ => n) K
  let Y : Pt p ζ (MatCoeffCarrier K n (Option ζ)) := fun w => u (some w)
  let x' : Pt p (Option ζ) (MatCoeffCarrier K n (Option ζ)) := fun o => o.elim 1 Y * u none
  have hxn : x' none = u none := one_mul _
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : inrE fun _ : Option ζ => n) := by
    simp [u, aevalId, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ x' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ Y R := by
    letI : Algebra K (FractionRing (MatCoeffCarrier K n (Option ζ))) :=
      ((algebraMap (MatCoeffCarrier K n (Option ζ)) (FractionRing (MatCoeffCarrier K n (Option ζ)))).comp
        (algebraMap K (MatCoeffCarrier K n (Option ζ)))).toAlgebra
    let φ : MatCoeffCarrier K n (Option ζ) →ₐ[K] FractionRing (MatCoeffCarrier K n (Option ζ)) :=
      { algebraMap (MatCoeffCarrier K n (Option ζ)) (FractionRing (MatCoeffCarrier K n (Option ζ))) with commutes' := fun _ => rfl }
    have hφ : Function.Injective φ := fun a b h =>
      IsFractionRing.injective (MatCoeffCarrier K n (Option ζ)) (FractionRing (MatCoeffCarrier K n (Option ζ))) h
    have e0 :
        (Pt.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) x' none).coeff 0 =
          φ ((u none).coeff 0) := by
      show (WittVector.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) (x' none)).coeff 0 = _
      rw [WittVector.map_coeff, hxn]
      rfl
    have h0 : (Pt.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) x' none).coeff 0 ≠ 0 := by
      rw [e0, hu0]
      exact fun h => X_ne_zero _ (hφ (h.trans (map_zero φ).symm))
    have hx : ∀ w, Pt.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) x' (some w) =
        Pt.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) x' none *
          Pt.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) Y w := by
      intro w
      show WittVector.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) (Y w * u none) =
        WittVector.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) (x' none) *
          WittVector.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) (Y w)
      rw [hxn, map_mul, mul_comm]
    apply hφ
    rw [sfE, htRank _ _ _ h0 hx, e0, map_mul, map_pow, map_pow, sfE]
  intro S _ _ x y
  let z : Pt p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu : ∀ o, WittVector.truncate n (WittVector.map (ψ : MatCoeffCarrier K n (Option ζ) →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    fun o => by exact wittVecE2 (K := K) (S := S) (dep := fun _ : Option ζ => n) z o
  have h1 := congrArg ψ key
  rw [sfE, map_mul, map_pow, map_pow, sfE] at h1
  have e1 : ev K _ (Pt.map (ψ : MatCoeffCarrier K n (Option ζ) →+* S) x') R' =
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' := by
    refine congrArg (fun f : MatCoeffCarrier K n (Option ζ) →ₐ[K] S => f R') (evalId5L fun o => ?_)
    cases o with
    | none =>
      show WittVector.truncate n (WittVector.map (ψ : MatCoeffCarrier K n (Option ζ) →+* S) (x' none)) =
        WittVector.truncate n (1 * x)
      rw [hxn, one_mul]
      exact hu none
    | some w =>
      show WittVector.truncate n (WittVector.map (ψ : MatCoeffCarrier K n (Option ζ) →+* S) (u (some w) * u none)) =
        WittVector.truncate n (y w * x)
      rw [map_mul, map_mul, map_mul, hu (some w), hu none]
      rfl
  have e2 : ev K _ (Pt.map (ψ : MatCoeffCarrier K n (Option ζ) →+* S) Y) R = ev K _ y R :=
    congrArg (fun f : MatCoeffCarrier K n ζ →ₐ[K] S => f R) (evalId5L fun w => hu (some w))
  have e3A : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact depEqCoeff z _
  rw [e1, e2, e3A] at h1
  exact h1
end Arithmetic.V.WittTaylorExpansion
end
end

/- P.M66201 -/
section
noncomputable section
namespace Arithmetic.V.WittTaylorExpansion
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.FinitePlaceCoreTheory
open Arithmetic.submoduleMatrix.Core (BinGauss)
namespace FiltrationWeightTheory
section Tower
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (κ : FrameTopSideSideData Φ B s)
/-- 给出 κ.tower 𝓜 (v * w) u 的等价表达式。 -/ theorem mulLePow_14 {R : Type} [CommRing R] (v w : Φ → R) (u : Bool → Rˣ) :
    κ.tower 𝓜 (v * w) u = κ.tower 𝓜 v u * κ.tower 𝓜 w 1 := by
  funext i
  rcases i with (_ | g) | (_ | i) | i <;> simp [FrameTopSideSideData.tower] <;> ring
/-- 给出 κ.mvP4 𝓜 l D (v * w) u 的等价表达式。 -/ theorem mvPolyEq_83 {R : Type} [CommRing R] (l D : ℕ) (v w : Φ → R) (u : Bool → Rˣ) :
    κ.mvP4 𝓜 l D (v * w) u = κ.mvP4 𝓜 l D v u * κ.mvP4 𝓜 l D w 1 := by
  simp [FrameTopSideSideData.mvP4]
  ring
/-- 给出 κ.mvP4 𝓜 l (D + D') v u 的等价表达式。 -/ theorem mvP49 {R : Type} [CommRing R] (l D D' : ℕ) (v : Φ → R) (u : Bool → Rˣ) :
    κ.mvP4 𝓜 l (D + D') v u = κ.mvP4 𝓜 l D v u * v κ.top ^ D' := by
  simp only [FrameTopSideSideData.mvP4, pow_add]
  ring
/-- 化简左端为 f (κ.tower 𝓜 v u i)。 -/ theorem towerEq_3 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (v : Φ → R) (u : Bool → Rˣ)
    (i : TowerConstsAux Φ s) : κ.tower 𝓜 (fun g => f (v g)) (fun b => Units.map f (u b)) i = f (κ.tower 𝓜 v u i) := by
  rcases i with (_ | g) | (_ | i) | i <;> simp [FrameTopSideSideData.tower, ← map_zpow]
/-- 化简左端为 f (κ.mvP4 𝓜 l D v u)。 -/ theorem mvPolyEq_69 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (l D : ℕ) (v : Φ → R) (u : Bool → Rˣ) :
    κ.mvP4 𝓜 l D (fun g => f (v g)) (fun b => Units.map f (u b)) = f (κ.mvP4 𝓜 l D v u) := by
  simp [FrameTopSideSideData.mvP4, ← map_inv, ← map_pow]
/-- 证明两侧 truncate 的值相同。 -/ theorem wittVectorEq_31 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ) {v v' : Φ → WittVector p R}
    (u : Bool → (WittVector p R)ˣ) (h : ∀ g, WittVector.truncate n (v g) = WittVector.truncate n (v' g))
    (i : TowerConstsAux Φ s) : WittVector.truncate n (κ.tower 𝓜 v u i) = WittVector.truncate n (κ.tower 𝓜 v' u i) := by
  rcases i with (_ | g) | (_ | i) | i <;> simp [FrameTopSideSideData.tower, h]
/-- 给出 (κ.mvP4 𝓜 l D v u).coeff 0 的等价表达式。 -/ theorem mvPolyEqFrame {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (l D : ℕ) (v : Φ → WittVector p R)
    (u : Bool → (WittVector p R)ˣ) : (κ.mvP4 𝓜 l D v u).coeff 0 = (v (𝓜.primrecGtUnpair2 κ.frame)).coeff 0 ^ l *
      (v κ.top).coeff 0 ^ D * ((((u κ.side)⁻¹ ^ κ.N : (WittVector p R)ˣ) : WittVector p R)).coeff 0 := by
  simp only [FrameTopSideSideData.mvP4, ← WittVector.constantCoeff_apply, map_mul, map_pow]
end Tower
section Weight
variable (p : ℕ)
/-- 用单项式权重定义 depAux_2。 -/ def depAux_2 {ι : Type} {dep : ι → ℕ} (a : ProjH dep) : ℤ :=
  Finsupp.weight (fun v : inrE dep => (p : ℤ) ^ v.1.2) a
/-- 给出 depAux_2 p (a + b) 的等价表达式。 -/ theorem depEq_37 {ι : Type} {dep : ι → ℕ} (a b : ProjH dep) :
    depAux_2 p (a + b) = depAux_2 p a + depAux_2 p b := map_add _ _ _
/-- 证明 depAux_2 p (0 : ProjH dep) = 0。 -/ theorem depEqZero_6 {ι : Type} {dep : ι → ℕ} : depAux_2 p (0 : ProjH dep) = 0 := map_zero _
variable [Fact p.Prime]
/-- 给出 idlEqP p 1 a * (p : ℝ) ^ n 的等价表达式。 -/ theorem powEqFinsupp {ι : Type} (n : ℕ) (a : ProjH fun _ : ι => n) :
    idlEqP p 1 a * (p : ℝ) ^ n = p * (depAux_2 p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, depAux_2, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul, Finset.mul_sum,
    nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply, one_mul, natBd]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring
/-- 证明两组条件等价。 -/ theorem finsuppIff {ι : Type} {n : ℕ} (hn : 0 < n) (a : ProjH fun _ : ι => n) (k : ℝ) :
    idlEqP p 1 a ≤ k ↔ (depAux_2 p a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e := powEqFinsupp p n a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at e
  have e' : (depAux_2 p a : ℝ) = idlEqP p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← e]; ring)
  rw [Nat.add_sub_cancel, e']
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le, fun h => le_of_mul_le_mul_right h (pow_pos hp m)⟩
/-- 证明 (C c : psIdl K dep) ∈ smDep p dep K 1 0。 -/ theorem depMemSubmodDep_3 {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) : (C c : psIdl K dep) ∈ smDep p dep K 1 0 := by
  classical
  rw [depIffSupp]
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]; exact (map_zero _).le
  · exact absurd rfl ha
end Weight
section Filtration
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {Φ ι κ : Type} (n : ℕ) (N : ℝ)
/-- 用系数定义 addSubgroupAux_28。 -/ def addSubgroupAux_28 (x : ℤ) : AddSubgroup (psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) :=
  { carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ smDep p _ K 1 (N * idlEqP p 1 J) ∧
      (x < depAux_2 p a → (G.coeff J).coeff a = 0)}
    zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩
  , add_mem' := fun {G H} hG hH J a => by
      refine ⟨?_, fun h => ?_⟩
      · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add]; exact add_mem (hG J a).1 (hH J a).1
      · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, (hG J a).2 h, (hH J a).2 h, add_zero]
    neg_mem' := fun {G} hG J a => by
      refine ⟨?_, fun h => ?_⟩
      · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
      · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero] }
variable {p n N}
/-- 证明左端属于 addSubgroupAux_28 p n N x。 -/ theorem addSubgroupMembership_9 {h : psIdl K fun _ : Φ => n} (hh : h ∈ smDep p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ addSubgroupAux_28 p n N x := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hJA
  · rw [coeff_C]
    split_ifs with ha
    · subst hJA ha
      refine ⟨by simpa [idlEqP] using hh, fun h => ?_⟩
      rw [depEqZero_6] at h
      exact absurd hx (not_le.2 h)
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩
/-- 证明左端属于 addSubgroupAux_28 p n N 0。 -/ theorem mvPolyMemAddSubgroup {P : psIdl (psIdl K fun _ : Φ => n) fun _ : κ => n} (hP : ∀ J, P.coeff J ∈ smDep p _ K 1 (N * idlEqP p 1 J)) :
    (MvPolynomial.map C P : psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ addSubgroupAux_28 p n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [depEqZero_6]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩
/-- 证明给定的归属条件。 -/ theorem addSubgroupMembership_5 (v : inrE fun _ : ι => n) :
    (C (X v) : psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ addSubgroupAux_28 p n N ((p : ℤ) ^ v.1.2) := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hJA
  · subst hJA
    rw [coeff_X]
    split_ifs with ha
    · exact ⟨by simpa [idlEqP] using depMemSubmodDep_3 p (1 : K),
        fun h => absurd h (by subst ha; simp [depAux_2, Finsupp.weight_single])⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩
variable (p n N) in
/-- 用系数定义 addSubgroupLeRfl。 -/ def addSubgroupLeRfl : WVD.MulSubgroups (psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  F := addSubgroupAux_28 p n N
  one := by simpa using addSubgroupMembership_9 (ι := ι) (κ := κ) (N := N) (depMemSubmodDep_3 p (1 : K)) le_rfl
  mul := by
    classical
    intro x y G H hG hH J a
    rw [coeff_mul, coeff_sum]
    refine ⟨sum_mem fun q hq => ?_, fun h => Finset.sum_eq_zero fun q hq => ?_⟩
    · rw [coeff_mul]
      refine sum_mem fun r _ => ?_
      have hJA := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have := mulDep (hG q.1 r.1).1 (hH q.2 r.2).1
      rwa [← mul_add, ← mLeAdd, hJA] at this
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, depEq_37] at h
      rcases lt_or_ge x (depAux_2 p r.1) with h1 | h1
      · rw [(hG q.1 r.1).2 h1, zero_mul]
      · rw [(hH q.2 r.2).2 (by linarith), mul_zero]
/-- 证明单调性。 -/ theorem monotoneAux_15 : Monotone (addSubgroupLeRfl (K := K) (Φ := Φ) (ι := ι) (κ := κ) p n N).F :=
  fun _ _ hxy _ hG J a => ⟨(hG J a).1, fun h => (hG J a).2 (lt_of_le_of_lt hxy h)⟩
/-- 证明左端属于 (addSubgroupLeRfl p n N).F 0。 -/ theorem algebraMapMembership_8 (c : K) :
    algebraMap K (psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈ (addSubgroupLeRfl p n N).F 0 := by
  have : algebraMap K (psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c = C (C (C c)) := rfl
  rw [this]
  exact addSubgroupMembership_9 (depMemSubmodDep_3 p c) le_rfl
/-- 归纳得 a ^ r ∈ Ψ.F 0。 -/ theorem powMembership_3 {S : Type} [CommRing S] (Ψ : WVD.MulSubgroups S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) : a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration
section Universal
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B)
  (κ : FrameTopSideSideData Φ B s) (n : ℕ)
/-- 用维特向量定义 towerConstants。 -/ def towerConstants (ρ : Pt p Φ (psIdl (psIdl K fun _ : Φ => n) fun _ : Fin s => n)) :
    Pt p Φ (psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : TowerConstsAux Φ s => n) fun _ : Fin s => n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)
/-- 用多项式取值定义 towerConstants_6。 -/ def towerConstants_6 : Pt p (TowerConstsAux Φ s) (psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : TowerConstsAux Φ s => n) fun _ : Fin s => n) :=
  Pt.map C (aevalId p (fun _ : TowerConstsAux Φ s => n) (psIdl K fun _ : Φ => n))
/-- 用系数定义 towerConstants_4。 -/ def towerConstants_4 (l E : ℕ) (ρ : Pt p Φ (psIdl (psIdl K fun _ : Φ => n) fun _ : Fin s => n)) (R : psIdl K fun _ : TowerConstsAux Φ s => n) :
    psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : TowerConstsAux Φ s => n) fun _ : Fin s => n :=
  (κ.mvP4 𝓜 l E (towerConstants p n ρ) 1).coeff 0 ^ p ^ (n - 1) * ev K _ (towerConstants_6 p n * κ.tower 𝓜 (towerConstants p n ρ) 1) R
variable {p} in
/-- 证明维特分量所需的滤过条件。 -/ theorem towerAux_11 {S : Type} [CommRing S] {Ψ : WVD.MulSubgroups S} {m : ℕ} {w : Φ → WittVector p S}
    (hw : ∀ f, WVD.AnalyticAtH Ψ 0 m (w f)) (i : TowerConstsAux Φ s) : WVD.AnalyticAtH Ψ 0 m (κ.tower 𝓜 w 1 i) := by
  rcases i with (_ | g) | (_ | i) | i
  · simpa [FrameTopSideSideData.tower] using hw (𝓜.inv κ.top)
  · simpa [FrameTopSideSideData.tower] using (hw g).mul (hw (𝓜.inv κ.top))
  · simpa [FrameTopSideSideData.tower] using (WVD.AnalyticAtH.ackMem : WVD.AnalyticAtH Ψ 0 m (1 : WittVector p S))
  · simpa [FrameTopSideSideData.tower] using hw (𝓜.fr κ.frame i)
  · simpa [FrameTopSideSideData.tower] using hw (𝓜.inv (𝓜.fr κ.frame i))
variable {p κ n} in
/-- 证明 towerConstants_4 p 𝓜 κ n l E ρ R 属于右端集合。 -/ theorem towerConstantsMemPow (hn : 0 < n) (N : ℝ) (ρ : Pt p Φ (psIdl (psIdl K fun _ : Φ => n) fun _ : Fin s => n))
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ smDep p _ K 1 (N * idlEqP p 1 J)) (l E k : ℕ)
    (R : psIdl K fun _ : TowerConstsAux Φ s => n) (hR : R ∈ smDep p _ K 1 k) :
    towerConstants_4 p 𝓜 κ n l E ρ R ∈ (addSubgroupLeRfl p n N).F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := addSubgroupLeRfl (K := K) (Φ := Φ) (ι := TowerConstsAux Φ s) (κ := Fin s) p n N
  have hw : ∀ f, WVD.AnalyticAtH Ψ 0 (n - 1) (towerConstants p n ρ f) := fun f =>
    WVD.AnalyticAtH.ackMem.add fun j hj => by
      rw [WittVector.map_coeff, zero_mul]
      exact mvPolyMemAddSubgroup (hρ f j (by omega))
  have hZImpl : ∀ i, WVD.AnalyticAtH Ψ 1 (n - 1) (towerConstants_6 p n i) := fun i j hj => by
    rw [towerConstants_6, Pt.map, WittVector.map_coeff, DepVec.aevalIdL (by omega : j < n), one_mul]
    exact addSubgroupMembership_5 _
  have hg : WVD.AnalyticAtH Ψ 0 (n - 1) (κ.mvP4 𝓜 l E (towerConstants p n ρ) 1) := by
    simp only [FrameTopSideSideData.mvP4, Pi.one_apply, inv_one, one_pow, Units.val_one, mul_one]
    exact (((hw _).pow l).mul ((hw _).pow E)).ofeqA (by ring)
  have hEq34 : (κ.mvP4 𝓜 l E (towerConstants p n ρ) 1).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    powMembership_3 Ψ (by simpa using hg 0 (Nat.zero_le _)) _
  have hz : ∀ i, WVD.AnalyticAtH Ψ 1 (n - 1) (towerConstants_6 p n i * κ.tower 𝓜 (towerConstants p n ρ) 1 i) := fun i =>
    ((hZImpl i).mul (towerAux_11 𝓜 κ hw i)).ofeqA (by ring)
  have htRank : ev K _ (towerConstants_6 p n * κ.tower 𝓜 (towerConstants p n ρ) 1) R ∈ Ψ.F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
    refine WVD.MulSubgroups.mvPLeSupp Ψ monotoneAux_15 algebraMapMembership_8 (fun v => (p : ℤ) ^ v.1.2) _ _ R (fun v _ => ?_)
      fun a ha => ?_
    · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
      rw [one_mul] at this
      exact this
    · have := (finsuppIff p hn a k).1 (depIffSupp.1 hR a ha)
      change depAux_2 p a ≤ _
      exact_mod_cast this
  unfold towerConstants_4
  simpa only [zero_add] using Ψ.mul hEq34 htRank
end Universal
section Clear
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {γ Φ B : Type} [Fintype Φ] {s : ℕ}
  (𝓜 : BinGauss γ s Φ B) (κ : FrameTopSideSideData Φ B s)
/-- 用代入值定义 towerConstants_9。 -/ def towerConstants_9 (n : ℕ) : psIdl K (fun _ : Option Φ => n) →ₐ[K] psIdl K fun _ : TowerConstsAux Φ s => n :=
  ev K _ fun o => aevalId p (fun _ : TowerConstsAux Φ s => n) K (Sum.inl o)
variable {p} in
/-- 给出 ev K _ z (towerConstants_9 p n X) 的等价表达式。 -/ theorem towerConstantsEqInl {n : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : Pt p (TowerConstsAux Φ s) S)
    (X : psIdl K fun _ : Option Φ => n) : ev K _ z (towerConstants_9 p n X) = ev K _ (fun o => z (Sum.inl o)) X := by
  have h : (ev K _ z).comp (towerConstants_9 (s := s) p n) = ev K _ (fun o => z (Sum.inl o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, towerConstants_9, depEqCoeff]
    rw [DepVec.aevalIdL (dep := fun _ : TowerConstsAux Φ s => n) (l := Sum.inl v.1.1) v.2, depEqCoeff]
    rfl
  exact DFunLike.congr_fun h X
variable {p} in
/-- 证明左端属于 smDep p _ K 1 c。 -/ theorem towerConstants_12 {n : ℕ} (hn : 0 < n) {X : psIdl K fun _ : Option Φ => n} {c : ℝ} (hX : X ∈ smDep p _ K 1 c) :
    towerConstants_9 (s := s) p n X ∈ smDep p _ K 1 c := by
  have h : aeval (fun v : inrE (fun _ : Option Φ => n) =>
      (aevalId p (fun _ : TowerConstsAux Φ s => n) K (Sum.inl v.1.1)).coeff v.1.2) X ∈
      (WVD.mvP14 K fun v : inrE (fun _ : TowerConstsAux Φ s => n) => (p : ℤ) ^ v.1.2).F ⌊c * (p : ℝ) ^ (n - 1)⌋ := by
    refine WVD.MulSubgroups.mvPLeSupp _ (WVD.monotoneMvP _) (fun a => by rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ a)
      (fun v : inrE (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_) fun a ha => ?_
    · rw [DepVec.aevalIdL v.2]
      exact WVD.mvPMem2 _ _
    · exact Int.le_floor.2 (by exact_mod_cast (finsuppIff p hn a c).1 (depIffSupp.1 hX a ha))
  have e : towerConstants_9 (s := s) p n X = aeval (fun v : inrE (fun _ : Option Φ => n) =>
      (aevalId p (fun _ : TowerConstsAux Φ s => n) K (Sum.inl v.1.1)).coeff v.1.2) X := rfl
  rw [e, depIffSupp]
  intro b hb
  rw [finsuppIff p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)
variable {p 𝓜 κ} in
/-- 选取满足所列约束的 R'。 -/ theorem wittVectorEqTop (clear : PrimeCharPCond_8) {n : ℕ} (hn : 0 < n) (c k : ℕ)
    (H : psIdl (psIdl K fun _ : Φ => n) fun _ : TowerConstsAux Φ s => n)
    (hH : ∀ a, H.coeff a ∈ smDep p _ K 1 c ∧ ((k : ℤ) * (p : ℤ) ^ (n - 1) < depAux_2 p a → H.coeff a = 0)) :
    ∃ R' : psIdl K (fun _ : TowerConstsAux Φ s => n), R' ∈ smDep p _ K 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ),
        ev K _ (κ.tower 𝓜 v u) R' = ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          aevalTower (ev K _ v) (fun x => (κ.tower 𝓜 v u x.1.1).coeff x.1.2) H := by
  classical
  have hc := fun (h : psIdl K fun _ : Φ => n) (hh : h ∈ smDep p _ K 1 c) => clear p K Φ n c h hn hh
  choose unpairPair hDegLeMul hSubalgebraEnd using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * towerConstants_9 p n (unpairPair (H.coeff a) (hH a).1), sum_mem fun a ha => ?_, ?_⟩
  · have hk : idlEqP p 1 a ≤ k := by
      rw [finsuppIff p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : psIdl K fun _ : TowerConstsAux Φ s => n) ∈ smDep p _ K 1 k := by
      rw [depIffSupp]
      intro b hb
      rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      rw [hb]
      exact hk
    have h2 := towerConstants_12 (s := s) hn (c := ((n * c : ℕ) : ℝ))
      (depIffSupp.2 fun b hb => le_of_eq (depIffSupp2.1 (hDegLeMul (H.coeff a) (hH a).1) b hb))
    simpa using mulDep h1 h2
  · intro S _ _ v u
    have hm : ∀ (a : ProjH fun _ : TowerConstsAux Φ s => n) (r : psIdl K fun _ : Φ => n),
        aevalTower (ev K _ v) (fun x => (κ.tower 𝓜 v u x.1.1).coeff x.1.2) (monomial a r) =
          ev K _ v r * ev K _ (κ.tower 𝓜 v u) (monomial a 1) := fun a r => by
      change eval₂ (ev K (fun _ : Φ => n) v).toRingHom (fun x : inrE (fun _ : TowerConstsAux Φ s => n) =>
        (κ.tower 𝓜 v u x.1.1).coeff x.1.2) (monomial a r) = _
      simp only [eval₂_monomial, ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [map_sum]
    conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun o : Option Φ => κ.tower 𝓜 v u (Sum.inl o)) = fun o => o.elim 1 v * v (𝓜.inv κ.top) := rfl
    rw [map_mul, towerConstantsEqInl, e, hSubalgebraEnd _ _ S (v (𝓜.inv κ.top)) v, hm]
    ring
end Clear
end FiltrationWeightTheory
end Arithmetic.V.WittTaylorExpansion
end
end

/- P.M05372 -/
section
noncomputable section
namespace Arithmetic.V.WittTaylorExpansion
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.FinitePlaceCoreTheory
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
namespace ModelIdealCond_3
open FiltrationWeightTheory
section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B)
/-- 证明条件 IsPointAux。 -/ theorem isPointGt {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S} {T : Fin s → S} {Θ : S}
    {v : Φ → S} (h : IsPointAux 𝓜 c T Θ v) :
    IsPointAux 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, derivationAux_2 (fun g => f (c g)) (fun i => f (T i)) P = f (derivationAux_2 c T P) := fun P => by
    rw [derivationAux_2, derivationAux_2, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, evalDerivation (fun g => f (c g)) (fun i => f (T i)) (f Θ) a = f (evalDerivation c T Θ a) := fun a => by
    rw [evalDerivation, evalDerivation, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero], fun g => by rw [e1, e2, ← map_mul, h3]⟩
/-- 证明条件 AevalCond_2。 -/ theorem wittVectorGt {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → R} (h : AevalCond_2 I c) : AevalCond_2 I fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _
end Main
section Trunc
variable (p : ℕ) [Fact p.Prime]
/-- 给出 ev K dep (aevalId p dep S) Q 的等价表达式。 -/ theorem depEqMvPoly {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ} (Q : psIdl K dep) :
    ev K dep (aevalId p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (aevalId p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, DepVec.aevalIdEqZero (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q
/-- 化简左端为 C (ev K dep z Q)。 -/ theorem depEq_5 {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ} (z : Pt p ι S)
    (Q : psIdl K dep) : ev K dep (Pt.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (sfE (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm
variable (S : Type) [CommRing S] (s n t : ℕ)
/-- 用张成空间定义 idealAux_13。 -/ def idealAux_13 : Ideal (psIdl S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ idlEqP p 1 J})
/-- 用理想定义 IdealCarrier。 -/ abbrev IdealCarrier : Type := psIdl S (fun _ : Fin s => n) ⧸ idealAux_13 p S s n t
/-- 用多项式取值定义 idealCarrier。 -/ def idealCarrier : Pt p (Fin s) (IdealCarrier p S s n t) := Pt.map (Ideal.Quotient.mk _) (aevalId p _ S)
/-- 取值为 WittVector.map (algebraMap S _)。 -/ def wittVectorIdealCarrier : WittVector p S →+* WittVector p (IdealCarrier p S s n t) := WittVector.map (algebraMap S _)
variable {p S s n t}
/-- 给出 ev K _ (idealCarrier p S s n t) Q 的等价表达式。 -/ theorem idealCarrierEqIdeal {K : Type} [CommRing K] [Algebra K S] (Q : psIdl K fun _ : Fin s => n) :
    ev K _ (idealCarrier p S s n t) Q = Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← depEqMvPoly p]
  exact (sfE (Ideal.Quotient.mkₐ K (idealAux_13 p S s n t)) (aevalId p _ S) Q).symm
/-- 给出 mk 的计算公式。 -/ theorem idealEqAlgebraMap (x : S) : Ideal.Quotient.mk (idealAux_13 p S s n t) (C x) = algebraMap S (IdealCarrier p S s n t) x := rfl
/-- 证明 P.coeff J = P'.coeff J。 -/ theorem coeffEq_18 {P P' : psIdl S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (idealAux_13 p S s n t) P = Ideal.Quotient.mk _ P') {J : ProjH fun _ : Fin s => n}
    (hJA : idlEqP p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, idealAux_13, mem_ideal_span_monomial_image] at h
  by_contra hNeA
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 hNeA)
  have : idlEqP p 1 J' ≤ idlEqP p 1 J := by
    rw [← add_tsub_cancel_of_le hle, mLeAdd]
    exact le_add_of_nonneg_right (degNonneg (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ idlEqP p 1 J' := hJ'
  linarith
end Trunc
section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {n t : ℕ}
variable {K : Type} [CommRing K] [Algebra K S] (κ : FrameTopSideSideData Φ B s)
variable (n) in
/-- 用系数定义 towerConstants_3。 -/ def towerConstants_3 (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ) :
    psIdl (psIdl K fun _ : Φ => n) (fun _ : TowerConstsAux Φ s => n) →ₐ[K] S :=
  aevalTower (ev K _ v) fun x => (κ.tower 𝓜 v u x.1.1).coeff x.1.2
variable (t) in
/-- 用理想定义 idealSpan_6。 -/ def idealSpan_6 (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ) :
    (psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : TowerConstsAux Φ s => n) fun _ : Fin s => n) →ₐ[K] IdealCarrier p S s n t :=
  (Ideal.Quotient.mkₐ K _).comp (mapAlgHom (towerConstants_3 𝓜 n κ v u))
/-- 给出 idealSpan_6 的计算公式。 -/ theorem idealSpanEqEval (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ) (P : psIdl (psIdl K fun _ : Φ => n) fun _ : Fin s => n) :
    idealSpan_6 𝓜 t κ v u (MvPolynomial.map C P) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (IdealCarrier p S s n t)) (v f)).toRingHom
        (fun x : inrE (fun _ : Fin s => n) => (idealCarrier p S s n t x.1.1).coeff x.1.2) P := by
  have h : (idealSpan_6 (K := K) (n := n) 𝓜 t κ v u).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (IdealCarrier p S s n t)) (v f)).toRingHom
        (fun x : inrE (fun _ : Fin s => n) => (idealCarrier p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [idealSpan_6, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, towerConstants_3, aevalTower_C,
        Ideal.Quotient.mkₐ_eq_mk, idealEqAlgebraMap]
      exact (sfE (IsScalarTower.toAlgHom K S (IdealCarrier p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [idealSpan_6, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk, idealCarrier, Pt.map,
        WittVector.map_coeff, DepVec.aevalIdEqZero]
  exact DFunLike.congr_fun h P
/-- 用维特向量定义 wittVectorEval_2。 -/ def wittVectorEval_2 {A : Type} [CommRing A] [Algebra K A] (ρ : Pt p Φ (psIdl (psIdl K fun _ : Φ => n) fun _ : Fin s => n))
    (w : Pt p Φ A) (ε : Pt p (Fin s) A) : Pt p Φ A := fun f =>
  1 + WittVector.map (eval₂Hom (ev K _ w).toRingHom fun x : inrE (fun _ : Fin s => n) => (ε x.1.1).coeff x.1.2) (ρ f)
/-- 给出维特向量映射的等价表达式。 -/ theorem wittVectorIdealSpan (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ)
    (ρ : Pt p Φ (psIdl (psIdl K fun _ : Φ => n) fun _ : Fin s => n)) (f : Φ) :
    WittVector.map (idealSpan_6 (K := K) (n := n) 𝓜 t κ v u).toRingHom (towerConstants p n ρ f) =
      wittVectorEval_2 ρ (fun g => wittVectorIdealCarrier p S s n t (v g)) (idealCarrier p S s n t) f := by
  rw [towerConstants, map_add, map_one, wittVectorEval_2]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact idealSpanEqEval 𝓜 κ v u _
/-- 证明两侧 truncate 的值相同。 -/ theorem wittVectorTruncate (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ) (i : TowerConstsAux Φ s) :
    WittVector.truncate n (WittVector.map (idealSpan_6 (K := K) (n := n) 𝓜 t κ v u).toRingHom
      (towerConstants_6 p n i)) = WittVector.truncate n (wittVectorIdealCarrier p S s n t (κ.tower 𝓜 v u i)) := by
  refine DepVec.wittIffCoeff.2 fun j hj => ?_
  rw [WittVector.map_coeff, wittVectorIdealCarrier, WittVector.map_coeff, towerConstants_6, Pt.map, WittVector.map_coeff,
    DepVec.aevalIdL (dep := fun _ : TowerConstsAux Φ s => n) hj, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, idealSpan_6, AlgHom.comp_apply,
    mapAlgHom_apply, map_C, RingHom.coe_coe, towerConstants_3, aevalTower_X, Ideal.Quotient.mkₐ_eq_mk, idealEqAlgebraMap]
  rfl
end Main
end ModelIdealCond_3
open ModelIdealCond_3 FiltrationWeightTheory in
/-- 证明条件 ArithTaylorExpansionCond_2。 -/ theorem clearElimPos : ArithTaylorExpansionCond_2 := by
  intro wittVector_9 clear γ Φ B _ s 𝓜 I elimPos hcomp n t hn
  obtain ⟨N, hN⟩ := wittVector_9 γ Φ B s 𝓜 I elimPos hcomp
  refine ⟨n * N * t, fun p _ c hc κ l E k Q R hR hF J hJA => ?_⟩
  obtain ⟨ρ, hρ, hdefAux⟩ := hN p (ResGeo.PFC p) n (t + 1) c hn hc
  have hG := towerConstantsMemPow 𝓜 (κ := κ) hn (N : ℝ) ρ (fun f j hj J => (hρ f j hj).2 J) l E k R hR
  have hH : ∀ a, ((towerConstants_4 p 𝓜 κ n l E ρ R).coeff J).coeff a ∈ smDep p _ (ResGeo.PFC p) 1 ((N * t : ℕ) : ℝ) ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < FiltrationWeightTheory.depAux_2 p a → ((towerConstants_4 p 𝓜 κ n l E ρ R).coeff J).coeff a = 0) :=
    fun a => ⟨depIffSupp.2 fun b hb => ((depIffSupp.1 (hG J a).1) b hb).trans (by
      push_cast
      exact mul_le_mul_of_nonneg_left hJA (Nat.cast_nonneg N)), (hG J a).2⟩
  obtain ⟨R', hUnivEq_3, hClear_2⟩ := wittVectorEqTop (𝓜 := 𝓜) (κ := κ) clear hn (N * t) k _ hH
  refine ⟨R', by rwa [← Nat.mul_assoc] at hUnivEq_3, ?_⟩
  intro S _ _ T Θ v u c' h1 h2 h3
  have hc' : ∀ g, wittVectorIdealCarrier p S s n t (c' g) =
      WittVector.map (algebraMap (ResGeo.PFC p) (IdealCarrier p S s n t)) (c g) := fun g => by
    ext j
    simp only [wittVectorIdealCarrier, c', WittVector.map_coeff]
    exact (IsScalarTower.algebraMap_apply (ResGeo.PFC p) S (IdealCarrier p S s n t) _).symm
  have hptAux := isPointGt 𝓜 (wittVectorIdealCarrier p S s n t) (c := c') ⟨h1, h2, h3⟩
  simp only [hc'] at hptAux
  have hValEqValUnit : ∀ J' : ProjH fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ idlEqP p 1 J' →
      ev (ResGeo.PFC p) _ (idealCarrier p S s n t) (monomial J' 1) = 0 := fun J' hJ' => by
    rw [idealCarrierEqIdeal, map_monomial, map_one]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
  obtain ⟨carrierA, v', hpt', hv'⟩ := hdefAux (IdealCarrier p S s n t) (fun i => wittVectorIdealCarrier p S s n t (T i))
    (idealCarrier p S s n t) (wittVectorIdealCarrier p S s n t Θ) (fun f => wittVectorIdealCarrier p S s n t (v f)) hptAux hValEqValUnit
  have hform := hF (IdealCarrier p S s n t) ((fun i => wittVectorIdealCarrier p S s n t (T i)) + idealCarrier p S s n t) carrierA v'
    (fun b => Units.map (wittVectorIdealCarrier p S s n t) (u b)) hpt'.1 hpt'.2.1 hpt'.2.2
  have hv'' : ∀ f, rowAux n (v' f) (((fun f => wittVectorIdealCarrier p S s n t (v f)) *
      wittVectorEval_2 ρ (fun f => wittVectorIdealCarrier p S s n t (v f)) (idealCarrier p S s n t)) f) := hv'
  have hg0 : (κ.mvP4 𝓜 l E v' (fun b => Units.map (wittVectorIdealCarrier p S s n t) (u b))).coeff 0 =
      algebraMap S _ ((κ.mvP4 𝓜 l E v u).coeff 0) *
        (κ.mvP4 𝓜 l E (wittVectorEval_2 ρ (fun f => wittVectorIdealCarrier p S s n t (v f)) (idealCarrier p S s n t)) 1).coeff 0 := by
    have e : (κ.mvP4 𝓜 l E v' (fun b => Units.map (wittVectorIdealCarrier p S s n t) (u b))).coeff 0 =
        (κ.mvP4 𝓜 l E ((fun f => wittVectorIdealCarrier p S s n t (v f)) *
          wittVectorEval_2 ρ (fun f => wittVectorIdealCarrier p S s n t (v f)) (idealCarrier p S s n t))
            (fun b => Units.map (wittVectorIdealCarrier p S s n t) (u b))).coeff 0 := by
      rw [mvPolyEqFrame, mvPolyEqFrame, hv'' _ 0 hn, hv'' _ 0 hn]
    rw [e, mvPolyEq_83, mvPolyEq_69, WittVector.mul_coeff_zero, wittVectorIdealCarrier, WittVector.map_coeff]
  have htow : ev (ResGeo.PFC p) _ (κ.tower 𝓜 v' (fun b => Units.map (wittVectorIdealCarrier p S s n t) (u b))) R =
      ev (ResGeo.PFC p) _ (fun i => wittVectorIdealCarrier p S s n t (κ.tower 𝓜 v u i) *
        κ.tower 𝓜 (wittVectorEval_2 ρ (fun f => wittVectorIdealCarrier p S s n t (v f)) (idealCarrier p S s n t)) 1 i) R := by
    have h := evalId5L (K := ResGeo.PFC p) (dep := fun _ : TowerConstsAux Φ s => n)
      (fun i => wittVectorEq_31 𝓜 κ n (fun b => Units.map (wittVectorIdealCarrier p S s n t) (u b))
        (fun g => DepVec.wittIffCoeff.2 (hv'' g)) i)
    rw [h, mulLePow_14, show κ.tower 𝓜 (fun f => wittVectorIdealCarrier p S s n t (v f)) (fun b => Units.map (wittVectorIdealCarrier p S s n t) (u b))
      = fun i => wittVectorIdealCarrier p S s n t (κ.tower 𝓜 v u i) from funext (towerEq_3 𝓜 κ _ v u)]
    rfl
  have hIdealSpanEq_2 : idealSpan_6 𝓜 t κ v u (towerConstants_4 p 𝓜 κ n l E ρ R) =
      (κ.mvP4 𝓜 l E (wittVectorEval_2 ρ (fun f => wittVectorIdealCarrier p S s n t (v f)) (idealCarrier p S s n t)) 1).coeff 0 ^
          p ^ (n - 1) * ev (ResGeo.PFC p) _ (fun i => wittVectorIdealCarrier p S s n t (κ.tower 𝓜 v u i) *
        κ.tower 𝓜 (wittVectorEval_2 ρ (fun f => wittVectorIdealCarrier p S s n t (v f)) (idealCarrier p S s n t)) 1 i) R := by
    have hw : (fun f => WittVector.map (idealSpan_6 (K := ResGeo.PFC p) (n := n) 𝓜 t κ v u).toRingHom (towerConstants p n ρ f)) =
        wittVectorEval_2 ρ (fun f => wittVectorIdealCarrier p S s n t (v f)) (idealCarrier p S s n t) :=
      funext fun f => wittVectorIdealSpan 𝓜 κ v u ρ f
    have hUnitsGt : (fun b => Units.map (WittVector.map (p := p) (idealSpan_6 (K := ResGeo.PFC p) (n := n) 𝓜 t κ v u).toRingHom :
        WittVector p (psIdl (psIdl (psIdl (ResGeo.PFC p) fun _ : Φ => n) fun _ : TowerConstsAux Φ s => n) fun _ : Fin s => n) →*
          WittVector p (IdealCarrier p S s n t))
        ((1 : Bool → (WittVector p (psIdl (psIdl (psIdl (ResGeo.PFC p) fun _ : Φ => n) fun _ : TowerConstsAux Φ s => n)
          fun _ : Fin s => n))ˣ) b)) = 1 := funext fun b => by simp
    have e1 : idealSpan_6 𝓜 t κ v u ((κ.mvP4 𝓜 l E (towerConstants p n ρ) 1).coeff 0) =
        (WittVector.map (idealSpan_6 (K := ResGeo.PFC p) (n := n) 𝓜 t κ v u).toRingHom (κ.mvP4 𝓜 l E (towerConstants p n ρ) 1)).coeff 0 :=
      (WittVector.map_coeff _ _ _).symm
    rw [towerConstants_4, map_mul, map_pow, e1, ← mvPolyEq_69, hw, hUnitsGt, sfE]
    congr 1
    refine DFunLike.congr_fun (evalId5L (K := ResGeo.PFC p) (dep := fun _ : TowerConstsAux Φ s => n) fun i => ?_) R
    simp only [Pt.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [wittVectorTruncate, ← towerEq_3 𝓜 κ (WittVector.map (p := p)
      (idealSpan_6 (K := ResGeo.PFC p) (n := n) 𝓜 t κ v u).toRingHom) (towerConstants p n ρ) 1 i, hw, hUnitsGt]
  have hL : ev (ResGeo.PFC p) _ ((fun i => wittVectorIdealCarrier p S s n t (T i)) + idealCarrier p S s n t) Q =
      Ideal.Quotient.mk _ (ev (ResGeo.PFC p) _ (Pt.map C T + aevalId p _ S) Q) := by
    have e : (fun i => wittVectorIdealCarrier p S s n t (T i)) + idealCarrier p S s n t =
        Pt.map (Ideal.Quotient.mkₐ (ResGeo.PFC p) (idealAux_13 p S s n t) :
          (psIdl S fun _ : Fin s => n) →+* IdealCarrier p S s n t)
          (Pt.map C T + aevalId p _ S) := by
      rw [Pt.add41]
      congr 1
    rw [e, ← sfE, Ideal.Quotient.mkₐ_eq_mk]
  have fieldRangeAux_3 : (ev (ResGeo.PFC p) _ (Pt.map C T + aevalId p _ S) Q).coeff J = ev (ResGeo.PFC p) _ T (D p _ J Q) := by
    classical
    rw [eval10 (Pt.map C T) (aevalId p _ S) Q (s := insert J (isRelBind p _ (ResGeo.PFC p) Q).support)
      (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
    · rw [depEqMvPoly, map_monomial, map_one, depEq_5, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
    · intro I _ hI
      rw [depEqMvPoly, map_monomial, map_one, depEq_5, coeff_C_mul, coeff_monomial, if_neg hI, mul_zero]
    · intro h
      exact absurd (Finset.mem_insert_self _ _) h
  have hmkImpl : Ideal.Quotient.mk (idealAux_13 p S s n t) (ev (ResGeo.PFC p) _ (Pt.map C T + aevalId p _ S) Q) =
      Ideal.Quotient.mk _ (C ((κ.mvP4 𝓜 l E v u).coeff 0 ^ p ^ (n - 1)) *
        MvPolynomial.map (towerConstants_3 (K := ResGeo.PFC p) 𝓜 n κ v u :
          (psIdl (psIdl (ResGeo.PFC p) fun _ : Φ => n) fun _ : TowerConstsAux Φ s => n) →+* S) (towerConstants_4 p 𝓜 κ n l E ρ R)) := by
    rw [← hL, hform, hg0, htow, map_mul, idealEqAlgebraMap, map_pow, mul_pow, mul_assoc]
    congr 1
    rw [← hIdealSpanEq_2]
    rfl
  have hcoeff : ev (ResGeo.PFC p) _ T (D p _ J Q) = (κ.mvP4 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) *
      aevalTower (ev (ResGeo.PFC p) _ v) (fun x => (κ.tower 𝓜 v u x.1.1).coeff x.1.2)
        ((towerConstants_4 p 𝓜 κ n l E ρ R).coeff J) := by
    have := coeffEq_18 hmkImpl hJA
    rw [fieldRangeAux_3, coeff_C_mul, coeff_map] at this
    exact this
  have hh := (elimPos (WittVector p S) c' T Θ v (wittVectorGt _ hc) h1 h2 h3).2.1 κ.top
  have hinv : (v κ.top).coeff 0 * (v (𝓜.inv κ.top)).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
  have hpowA : (v κ.top ^ (n * N * t)).coeff 0 = (v κ.top).coeff 0 ^ (n * N * t) := by
    simp only [← WittVector.constantCoeff_apply, map_pow]
  have hab : ((v κ.top).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
      ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
    rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow, hinv, one_pow]
  rw [hcoeff, hClear_2 S v u, mvP49, WittVector.mul_coeff_zero, hpowA]
  linear_combination (-((κ.mvP4 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) * aevalTower (ev (ResGeo.PFC p) _ v)
    (fun x => (κ.tower 𝓜 v u x.1.1).coeff x.1.2) ((towerConstants_4 p 𝓜 κ n l E ρ R).coeff J))) * hab
end Arithmetic.V.WittTaylorExpansion
end
end

end
