import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesAbc
import Conjectures.Goldbach.AlreadFieldsGeneral.BinaryFormAbc3Part2
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives
import Conjectures.Goldbach.AlreadFieldsGeneral.NullSpaceVanishing
import Conjectures.Goldbach.AlreadFieldsGeneral.UltralimitSequences3
import Conjectures.Goldbach.AlreadFieldsGeneral.WittAuxiliaryPolynomials7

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

/- P.M46906 -/
/- 比较迭代函数以控制增长速度。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP NumberField Module AbcStatement Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.V.AlgOfSizeQuotOfSizeCond Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld
open Arithmetic.V.UniformlyEncardCond
open Arithmetic.modularCard (localHeight logDiscr)
open APF.ResGeo (PFC)
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)
section Rational
open MvPolynomial
/-- 用幂运算定义mvPolyIteratedPreimage。 -/
def mvPolyIteratedPreimage {p : ℕ} [Fact p.Prime] {n : ℕ} {ζ S : Type} [CommRing S] [Algebra (PFC p) S] (β : WittVector p S)
    (R : psIdl (PFC p) fun _ : ζ => n) (z : Pt p ζ S) : S := β.coeff 0 ^ p ^ (n - 1) * ev (PFC p) _ z R
/-- 要求所需的m存在。 -/
def SubfieldMvPolyCond {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n k e : ℕ)
    (c : γ → WittVector p (PFC p)) : Prop :=
  ∃ (m : ℕ) (A : Fin m → psIdl (PFC p) fun _ : σ => n) (R : Fin m → φ → psIdl (PFC p) fun _ : ζ => n)
    (h : MvPolynomial σ (PFC p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ (∀ i, A i ∈ smDep p _ _ 1 k ∧ ∀ f, R i f ∈ smDep p _ _ 1 k) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PFC p) S] (x : Pt p (σ ⊕ ν) S) (Θ : WittVector p S)
      (β : φ → WittVector p S) (Z : φ → Pt p ζ S), let c' := fun g => WittVector.map (algebraMap (PFC p) S) (c g)
      (evalAt c' x 𝒜.D).coeff 0 ≠ 0 → evalOver c' x Θ 𝒜.W = 0 →
      (∀ f i, evalAt c' x 𝒜.D * Z f i = evalOver c' x Θ (𝒜.z f i)) →
      (∀ f, evalAt c' x 𝒜.D * β f = evalOver c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = mvPolyIteratedPreimage (β f) (R i f) (Z f)) ∧
        ev (PFC p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ h) =
          ∑ i, ev (PFC p) _ (fun l => x (.inl l)) (A i) * q i
/-- 要求所需的ρ存在。 -/
def IdealMvPolyCond_23 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g Q : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → n + card σ + d ≤ a →
    𝒜.CharZeroMvPolyCond_2 I → (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, AevalCond_2 I c → SubfieldMvPolyCond 𝒜 p n k e c) →
    k + e + card γ + card ν + card ζ + card φ ≤ g → BoundedDegreeCond_2 g 𝒜 → 1 ≤ g * δ → C ≤ g → 1 ≤ (Q + 1) * r →
      ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧ NumberFieldInfinitePlaceCond_3 𝒜 I d e δ C r ρ
/-- 要求该结论。 -/
def CardCond_18 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s y k : ℕ),
  d + card ι + card κ + n + s ≤ y → y ≤ k → 0 < n → NumberFieldFinrankCond_11 d ι κ n s k ((k + 2) ^ G y) ((k + 2) ^ G y)
/-- 要求所需的ρ存在。 -/
def CardNumberFieldCond_2 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ (k + 2) ^ G (d + card ι + card κ + n + s) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    logDiscr F ≤ ρ * J → (∀ l, localHeight (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, localHeight ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (intHt (Algebra.norm ℤ (z (u j))) / J)) → M ≠ 0 → intHt M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p))) ∧
      ∀ Q ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ResGeo.PFC p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, grpOver p _ _ (X (u j, i))) ^ g j) s,
        ev (ResGeo.PFC p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0
/-- 要求所需的ρ存在。 -/
def DenMvPolyCond : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d b a' κ E g Q : ℕ)
  (r : ℝ), card σ + d ≤ a → 0 < n → n + k + d + b + a' + κ + E + card γ + card α + card β + card σ ≤ g → BddDegA g den →
  (∀ l, BddDegA g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldDenMvPolyCofData den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ b * intHt (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ResGeo.PFC p),
      aevalEqInl p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      SubmDenCond p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' b a' κ E k) →
    MvPolyHomogCond_5 κ (r * J) fun i => z (.inl (e i))
/-- 要求所需的ρ存在。 -/
def DenMvPolyCond_2 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d κ g Q : ℕ) (r : ℝ),
  card σ + d ≤ a → 0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g → BddDegA g den →
  (∀ l, BddDegA g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldDenMvPolyCofData den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤ intHt (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ResGeo.PFC p),
      MvPDen p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    MvPolyHomogCond_5 κ (r * J) fun i => z (.inl (e i))
/-- 要求MvPDen。 -/
def DenCofCond_2 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [Nonempty φ]
  (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 → XEqGetCond 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → BoundedDegreeCond_2 g 𝒜 → BddDegA g den → BddDegA g cof →
  (∀ l, BddDegA g (num l)) → ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (ResGeo.PFC p))
    (c : γ → WittVector p (ResGeo.PFC p)), (∀ g, c' (some g) = c' none * c g) → SubfieldMvPolyCond 𝒜 p n k e c →
    ∀ (τ : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (LeadInlCarrier.polynomialMvPoly_5 f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g, MvPDen p _ n (specialize c' den) (fun l => specialize c' (num l)) LeadInlCarrier.isOfFinOrderEqValuationEq (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''
/-- 要求所需的e存在。 -/
def PrimeCharPCond_28 : Prop := ∀ s n k : ℕ, s + n ≤ a → 0 < n → ∃ e ≤ G k, ∀ (p : ℕ) [Fact p.Prime], e < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : MatCoeffCarrier K n (Fin s)), Q ≠ 0 → Q ∈ smDep p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → ProjH fun _ : Fin s => n) (A : Fin m → MatCoeffCarrier K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ grpOver p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, idlEqP p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ smDep p _ K 1 e
end Rational
section Covers
open Polynomial
/-- 要求所需的c'存在。 -/
def PrimeCharPCond_68 : Prop := ∀ N c n : ℕ, n ≤ a → ∃ c' ≤ G (N + c), ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p]
  (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
  (u : S), g.natDegree ≤ N → (∀ k, OfEquivEquivCond p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 → OfEquivEquivCond p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    OfEquivEquivCond p K n x c (WittVector.teichmuller p u) → OfEquivEquivCond p K n x c' θ
/-- 要求所需的E存在。 -/
def PrimeCharPCond_147 : Prop := ∀ N M n k : ℕ, n ≤ a → 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + k) ∧ 0 < E ∧
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (b : ζ → Fin (M + 1) → η) (R : psIdl K fun _ : ζ => n),
    (∀ i, (expBd ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (b w j) * ε i ^ (M - j)) → R ∈ smDep p _ K 1 k →
    ∑ i, (expBd ε i ^ E).coeff 0 ^ p ^ (n - 1) * ev K _ (Z i) R ∈ submAux_17 p K n x k'
/-- 要求所需的E存在。 -/
def IdealMvPolyCond_31 : Prop := ∀ N M n k : ℕ, n ≤ a → 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + k) ∧ 0 < E ∧ k ≤ k' ∧
  ∀ (γ σ ν ζ φ : Type) [Fintype φ] [Nonempty φ] (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ,
    𝒜.W.natDegree = N → (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.CharZeroMvPolyCond_2 I → MvPolyAevalCond_6 E τ →
    ElimInrH 𝒜 M τ ℬ → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PFC p)) (e : ℕ), AevalCond_2 I c →
      SubfieldMvPolyCond 𝒜 p n k e c → SubfieldMvPolyCond ℬ p n k' e c
end Covers
/-- 要求G'。 -/
def IntermediateFieldSubmMatrixData (P : (ℕ → ℕ) → Prop) : Prop := ∀ a G G', MatIsSymmCases a G G' → P G'
/-- 汇集height、residue等数据。 -/
structure HeightResidueShortCoversData : Prop where
  height : IntermediateFieldSubmMatrixData NumberFieldQuotOfSizeCond
  formallySmoothIsLocalRing : IntermediateFieldSubmMatrixData MvPolyBoundedDegreeCond_2
  residue : IntermediateFieldSubmMatrixData NumberFieldFinrankCond_36
  short : IntermediateFieldSubmMatrixData CardNumberFieldCond_4
  algebra : IntermediateFieldSubmMatrixData PrimeDenCond
  numBoundAux : IntermediateFieldSubmMatrixData PrimeCharPCond_23
  merge : IntermediateFieldSubmMatrixData CardNumberFieldCond
  matrixCard : IntermediateFieldSubmMatrixData NatDegreeCardCond
  weights : IntermediateFieldSubmMatrixData MvPolyBoundedDegreeCond_5
  base : IntermediateFieldSubmMatrixData MvPolyNatDegreeCond
  wittVector_9 : IntermediateFieldSubmMatrixData ModelIdealCond
  input : IntermediateFieldSubmMatrixData DenCofCond_2
/-- 要求G'。 -/
def ExplicitInequalitiesEffectiveForm_2 : Prop := ∀ a G G', MatIsSymmCases a G G' → CardCond_18 G → CardNumberFieldCond_2 G'
/-- 要求DenMvPolyCond。 -/
def ExplicitInequalitiesEffectiveForm_3 : Prop := ∀ a G G', MatIsSymmCases a G G' → (∀ b Q, G (b + Q) ≤ (Q + 2) ^ G b) → CardNumberFieldCond_2 G →
  PrimeDenCond G → CardNumberFieldCond_4 G → MvPolyBoundedDegreeCond_2 G → DenMvPolyCond a G'
/-- 要求DenMvPolyCond_2。 -/
def EffectiveFormExplicitInequalities : Prop := ∀ a G G', MatIsSymmCases a G G' → PrimeCharPCond_23 G → MvPolyBoundedDegreeCond_2 G → DenMvPolyCond a G →
  DenMvPolyCond_2 a G'
/-- 要求IdealMvPolyCond_23。 -/
def ExplicitInequalitiesEffectiveForm : Prop := ∀ a G G', MatIsSymmCases a G G' → DenMvPolyCond_2 a G → CardNumberFieldCond G → NatDegreeCardCond G →
  DenCofCond_2 G → MvPolyBoundedDegreeCond_2 G → NumberFieldQuotOfSizeCond G → IdealMvPolyCond_23 a G' (· = 1)
/-- 要求PrimeCharPCond_68。 -/
def ArithCond_26 : Prop := ∀ a G G', MatIsSymmCases a G G' → PrimeCharPCond_68 a G'
/-- 要求PrimeCharPCond_147。 -/
def ArithCond_31 : Prop := ∀ a G G', MatIsSymmCases a G G' → PrimeCharPCond_68 a G → PrimeCharPCond_147 a G'
/-- 要求IdealMvPolyCond_31。 -/
def ArithCond_29 : Prop := ∀ a G G', MatIsSymmCases a G G' → PrimeCharPCond_147 a G → IdealMvPolyCond_31 a G'
/-- 要求IdealMvPolyCond_23。 -/
def ExplicitInequalitiesEffectiveForm_4 : Prop := IdealMvPolyCond_9 → ∀ a G G', MatIsSymmCases a G G' → MvPolyBoundedDegreeCond_5 G → MvPolyNatDegreeCond G →
  IdealMvPolyCond_31 a G → IdealMvPolyCond_23 a G (· = 1) → IdealMvPolyCond_23 a G' fun _ => True
/-- 要求幂的上界。 -/
def ArithCond_16 : Prop := ∀ a i b Q, (arithAux a)^[i + 1] (b + Q) ≤ (Q + 2) ^ (arithAux a)^[i + 1] b
end Arithmetic.V.SubIffFam
end
end
end

/- P.M87570 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement Arithmetic.V.EffectiveForm
  Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.TaylorExpansionCore
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open APF.ResGeo (PFC)
open Fintype (card)
/-- 汇集β、z等数据。 -/
structure WittVectorData (Φ η ψ ζ : Type) where
  β : ψ → Φ × (η → ℤ)
  z : ψ → ζ → Option (Φ × (η → ℤ))
/-- 以乘积定义wittVector_13。 -/
def wittVector_13 {Φ η S : Type} [Fintype η] [CommRing S] (v : Φ → S) (u : η → Sˣ)
    (μ : Φ × (η → ℤ)) : S :=
  v μ.1 * (∏ j, u j ^ μ.2 j : Sˣ)
namespace WittVectorData
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : WittVectorData Φ η ψ ζ)
/-- 取mvP4为wittVector_13 v u (𝒞.β f)。 -/
def mvP4 {S : Type} [CommRing S] (v : Φ → S) (u : η → Sˣ) (f : ψ) : S := wittVector_13 v u (𝒞.β f)
/-- 由elim构造evalE2。 -/
def evalE2 {S : Type} [CommRing S] (v : Φ → S) (u : η → Sˣ) (f : ψ) (i : ζ) : S :=
  (𝒞.z f i).elim 0 (wittVector_13 v u)
/-- 要求和式的上界。 -/
def CardAbs [Fintype ψ] [Fintype ζ] (g : ℕ) : Prop := card η + card ψ + card ζ ≤ g ∧
  ∀ f j, ((𝒞.β f).2 j).natAbs ≤ g ∧ ∀ i μ, 𝒞.z f i = some μ → (μ.2 j).natAbs ≤ g
/-- 用幂运算定义mvPolyAux_81。 -/
def mvPolyAux_81 {S : Type} [CommRing S] (b D : ℕ) (v : Φ → S) (u : η → Sˣ) (f : ψ × Φ) : S :=
  𝒞.mvP4 v u f.1 ^ b * v f.2 ^ D
/-- 逐点定义elimEvalEq。 -/
def elimEvalEq {S : Type} [CommRing S] (inv : Φ → Φ) (v : Φ → S) (u : η → Sˣ) (f : ψ × Φ) :
    ζ ⊕ Option Φ → S :=
  Sum.elim (𝒞.evalE2 v u f.1) fun o => o.elim 1 v * v (inv f.2)
end WittVectorData
section AtPrime
variable {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} (𝓜 : BinGauss γ s Φ Unit) (𝒞 : WittVectorData Φ η ψ ζ) (p : ℕ)
  [Fact p.Prime]
  (n : ℕ) (c : γ → WittVector p (PFC p))
/-- 要求IsPointAux。 -/
def IsPointWittVectorCond {S : Type} [CommRing S] [Algebra (PFC p) S] (T : Pt p (Fin s) S) (Θ : WittVector p S)
    (v : Pt p Φ S) :
    Prop := IsPointAux 𝓜 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T Θ v
/-- 要求所需的Q存在。 -/
def InjectiveAlgeCond (k : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra (PFC p) Ω] T Θ (v : Pt p Φ Ω),
  IsPointWittVectorCond 𝓜 p c T Θ v → Function.Injective (ev (PFC p) (fun _ : Fin s => n) T) →
    ∃ Q ∈ smDep p (fun _ : Φ => n) (PFC p) 1 k, ev (PFC p) _ v Q ≠ 0 ∧ ∀ f,
        ∃ R ∈ smDep p (fun _ : ζ => n) (PFC p) 1 k,
      ∀ (Ω' : Type) [Field Ω'] [Algebra (PFC p) Ω'] [Algebra Ω Ω'] [IsScalarTower (PFC p) Ω Ω']
        (u : η → (WittVector p Ω')ˣ), algebraMap Ω Ω' (ev (PFC p) _ v Q) =
          mvPolyIteratedPreimage (𝒞.mvP4 (Pt.map (algebraMap Ω Ω') v) u f) R
              (𝒞.evalE2 (Pt.map (algebraMap Ω Ω') v) u f)
/-- 要求所需的R存在。 -/
def WittVectorMvPolyCond (b D k : ℕ) (P : MatCoeffCarrier (PFC p) n Φ) : Prop :=
  ∀ f, ∃ R ∈ smDep p (fun _ : ζ ⊕ Option Φ => n) (PFC p) 1 k,
      ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] T Θ
    (v : Pt p Φ S) (u : η → (WittVector p S)ˣ), IsPointWittVectorCond 𝓜 p c T Θ v →
      ev (PFC p) _ v P = mvPolyIteratedPreimage (𝒞.mvPolyAux_81 b D v u f) R (𝒞.elimEvalEq 𝓜.inv v u f)
/-- 要求ev非零。 -/
def InjectiveCond_3 (P : MatCoeffCarrier (PFC p) n Φ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra (PFC p) Ω] T Θ (v : Pt p Φ Ω),
  IsPointWittVectorCond 𝓜 p c T Θ v → Function.Injective (ev (PFC p) (fun _ : Fin s => n) T) →
      ev (PFC p) _ v P ≠ 0
/-- 要求所需的m存在。 -/
def MvPolyTotalDegreeCond_25 (b D e : ℕ) : Prop :=
  ∃ (m : ℕ) (A : Fin m → MatCoeffCarrier (PFC p) n (Fin s)) (P : Fin m → MatCoeffCarrier (PFC p) n Φ)
      (h : MvPolynomial (Fin s) (PFC p)),
    h ≠ 0 ∧ h.totalDegree ≤ e ∧ (∀ i, A i ∈ smDep p _ _ 1 e ∧ WittVectorMvPolyCond 𝓜 𝒞 p n c b D e (P i)) ∧
    ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] T Θ (v : Pt p Φ S), IsPointWittVectorCond 𝓜 p c T Θ v →
      ev (PFC p) _ T (grpOver p (fun _ : Fin s => n) _ h) = ∑ i,
          ev (PFC p) _ T (A i) * ev (PFC p) _ v (P i)
end AtPrime
/-- 要求AevalCondIsUnitCond等条件同时成立。 -/
def IsAdmissible (g : ℕ) {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} (𝓜 : BinGauss γ s Φ Unit)
    (I : Ideal (MvPolynomial γ ℤ)) :
    Prop := AevalCondIsUnitCond 𝓜 I ∧ AevalCondIsUnitCond_2 𝓜 I ∧ CardBoundedDegreeCond g 𝓜
variable (a : ℕ) (G : ℕ → ℕ)
/-- 要求所需的E存在。 -/
def ModelIsAdmissibleCond_4 : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : BinGauss γ s Φ Unit) I
    (n g : ℕ),
  IsAdmissible g 𝓜 I → 0 < n → n ≤ a → ∃ E ≤ G g, ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PFC p)),
      AevalCond_2 I c →
    ∀ P ∈ smDep p (fun _ : Φ => n) (PFC p) 1 g, ∃ A : Fin 𝓜.W.natDegree → MatCoeffCarrier (PFC p) n (Fin s),
      (∀ j, A j ∈ smDep p _ _ 1 (G g)) ∧ ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] T Θ
          (v : Pt p Φ S),
        IsPointWittVectorCond 𝓜 p c T Θ v →
        (evalAt (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T 𝓜.dl).coeff
            0 ^ (E * p ^ (n - 1)) *
          ev (PFC p) _ v P = ∑ j, ev (PFC p) _ T (A j) * Θ.coeff 0 ^ (j : ℕ)
/-- 要求ev为零。 -/
def ModelPrimeCond_2 : Prop := ∀ (γ Φ η : Type) [Fintype η] (s : ℕ) (𝓜 : BinGauss γ s Φ Unit) I,
    AevalCondIsUnitCond 𝓜 I →
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PFC p)) (P : MatCoeffCarrier (PFC p) n (Φ ⊕ η ⊕ η)),
      AevalCond_2 I c → 0 < n →
    (∀ (Ω : Type) [Field Ω] [Algebra (PFC p) Ω] T Θ (v : Pt p Φ Ω) (u : η → (WittVector p Ω)ˣ),
        IsPointWittVectorCond 𝓜 p c T Θ v →
      Function.Injective (ev (PFC p) (fun _ : Fin s => n) T) →
      ev (PFC p) _ (Sum.elim v (Sum.elim (fun j => u j) fun j => ((u j)⁻¹ : (WittVector p Ω)ˣ)))
          P = 0) →
    ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] T Θ (v : Pt p Φ S) (u : η → (WittVector p S)ˣ),
        IsPointWittVectorCond 𝓜 p c T Θ v →
      ev (PFC p) _ (Sum.elim v (Sum.elim (fun j => u j) fun j =>
          ((u j)⁻¹ : (WittVector p S)ˣ))) P = 0
/-- 要求所需的m存在。 -/
def ModelIsAdmissibleCond : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : BinGauss γ s Φ Unit) I
    (n g : ℕ),
  IsAdmissible g 𝓜 I → 0 < n → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PFC p)), AevalCond_2 I c →
    ∃ (m : ℕ) (Ω : Fin m → Type) (_ : ∀ i, Field (Ω i)) (_ : ∀ i, Algebra (PFC p) (Ω i))
        (T : ∀ i, Pt p (Fin s) (Ω i))
      (Θ : ∀ i, WittVector p (Ω i)) (v : ∀ i, Pt p Φ (Ω i)) (Γ : Fin m → MvPolynomial Φ (PFC p)),
      (∀ i, IsPointWittVectorCond 𝓜 p c (T i) (Θ i) (v i) ∧
          Function.Injective (ev (PFC p) (fun _ : Fin s => n) (T i)) ∧
        (Γ i).totalDegree ≤ 2 * g ∧ ∀ j, aeval (fun f => (v j f).coeff 0) (Γ i) ≠ 0 ↔ i = j) ∧
      ∀ (Ω' : Type) [Field Ω'] [Algebra (PFC p) Ω'] T' carrierA (v' : Pt p Φ Ω'),
          IsPointWittVectorCond 𝓜 p c T' carrierA v' →
        Function.Injective (ev (PFC p) (fun _ : Fin s => n) T') →
        ∃ (i : Fin m) (χ : Ω i →ₐ[PFC p] Ω'), ∀ f, ∀ j < n, χ ((v i f).coeff j) = (v' f).coeff j
/-- 要求所需的P存在。 -/
def ModelIsAdmissibleCond_6 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] (s : ℕ)
    (𝓜 : BinGauss γ s Φ Unit) I
  (𝒞 : WittVectorData Φ η ψ ζ) (n g k b : ℕ), IsAdmissible g 𝓜 I → 0 < n →
      ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PFC p)),
    AevalCond_2 I c → InjectiveAlgeCond 𝓜 𝒞 p n c k →
        ∃ P ∈ smDep p (fun _ : Φ => n) (PFC p) 1 (b * k + 2 * g : ℕ),
      InjectiveCond_3 𝓜 p n c P ∧ WittVectorMvPolyCond 𝓜 𝒞 p n c b (2 * g) (b * k + 2 * g) P
/-- 要求所需的N存在。 -/
def ModelIsAdmissibleCond_7 : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : BinGauss γ s Φ Unit) I
    (n g : ℕ),
  IsAdmissible g 𝓜 I → 0 < n → n ≤ a → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PFC p)),
      AevalCond_2 I c →
    ∀ P ∈ smDep p (fun _ : Φ => n) (PFC p) 1 g, InjectiveCond_3 𝓜 p n c P →
      ∃ N ∈ smDep p (fun _ : Fin s => n) (PFC p) 1 (G g),
          ∃ P' ∈ smDep p (fun _ : Φ => n) (PFC p) 1 (G g), N ≠ 0 ∧
        ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] T Θ (v : Pt p Φ S), IsPointWittVectorCond 𝓜 p c T Θ v →
          ev (PFC p) _ T N = ev (PFC p) _ v P * ev (PFC p) _ v P'
/-- 要求所需的D'存在。 -/
def ModelIsAdmissibleCond_5 : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : BinGauss γ s Φ Unit) I
    (n t g : ℕ),
  IsAdmissible g 𝓜 I → 0 < n → ∃ D' ≤ G (g + n + t),
      ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PFC p)), AevalCond_2 I c →
    ∃ Δ : (ProjH fun _ : Fin s => n) → MatCoeffCarrier (PFC p) n Φ → MatCoeffCarrier (PFC p) n Φ, ∀ J, idlEqP p 1 J ≤ t →
      (∀ (k : ℕ) P, P ∈ smDep p _ _ 1 k → Δ J P ∈ smDep p _ _ 1 (k + D' : ℕ)) ∧
      (∀ (η ψ ζ : Type) [Fintype η] [Fintype ζ] (𝒞 : WittVectorData Φ η ψ ζ) (b E k : ℕ) P,
          WittVectorMvPolyCond 𝓜 𝒞 p n c b E k P →
        WittVectorMvPolyCond 𝓜 𝒞 p n c b (E + D') (k + D') (Δ J P)) ∧
      ∀ (N : MatCoeffCarrier (PFC p) n (Fin s)) P P',
          (∀ (S : Type) [CommRing S] [Algebra (PFC p) S] T Θ (v : Pt p Φ S),
          IsPointWittVectorCond 𝓜 p c T Θ v → ev (PFC p) _ T N = ev (PFC p) _ v P * ev (PFC p) _ v P') →
        ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] T Θ (v : Pt p Φ S), IsPointWittVectorCond 𝓜 p c T Θ v →
          ev (PFC p) _ T (D p _ J N) =
            ∑ q ∈ Finset.HasAntidiagonal.antidiagonal J,
                ev (PFC p) _ v (Δ q.1 P) * ev (PFC p) _ v (Δ q.2 P')
/-- 要求所需的D存在。 -/
def ModelIsAdmissibleCond_3 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η]
    [Fintype ζ] (s : ℕ)
  (𝓜 : BinGauss γ s Φ Unit) I (𝒞 : WittVectorData Φ η ψ ζ) (n g : ℕ), IsAdmissible g 𝓜 I → 0 < n → n + s ≤ a → ∃ D ≤
      G g, ∀ b : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], G (g + b) < p → ∀ c : γ → WittVector p (PFC p), AevalCond_2 I c →
      InjectiveAlgeCond 𝓜 𝒞 p n c g → MvPolyTotalDegreeCond_25 𝓜 𝒞 p n c b D (G (g + b))
/-- 要求存在性。 -/
def ModelPrimeCond : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ]
    [Fintype ζ] (s : ℕ)
  (𝓜 : BinGauss γ s Φ Unit) (𝒞 : WittVectorData Φ η ψ ζ) (b D g : ℕ), CardBoundedDegreeCond g 𝓜 → 𝒞.CardAbs g →
      b + D ≤ g →
  ∃ 𝒜 : UniformlyEncardCond γ (Fin s ⊕ η) (ζ ⊕ Option Φ) (ψ × Φ), BoundedDegreeCond_2 (G g) 𝒜 ∧
      (∀ I, AevalCondIsUnitCond 𝓜 I → 𝒜.CharZeroMvPolyCond_2 I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n e : ℕ) (c : γ → WittVector p (PFC p)), MvPolyTotalDegreeCond_25 𝓜 𝒞 p n c b D e →
      SubfieldMvPolyCond 𝒜 p n e e c) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : η → Fˣ),
        IsPointAux 𝓜 c t ϑ v →
      let x : Fin s ⊕ η → F := Sum.elim t fun j => u j
      evalAt c x 𝒜.D ≠ 0 ∧ evalOver c x ϑ 𝒜.W = 0 ∧
        (∀ f i, evalOver c x ϑ (𝒜.z f i) / evalAt c x 𝒜.D = 𝒞.elimEvalEq 𝓜.inv v u f i) ∧
        ∀ f, evalOver c x ϑ (𝒜.β f) / evalAt c x 𝒜.D = 𝒞.mvPolyAux_81 b D v u f
/-- 要求MvPolyAevalCond_2。 -/
def ModelIsAdmissibleCond_2 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ]
    [Fintype ζ] (s : ℕ)
  (𝓜 : BinGauss γ s Φ Unit) I (𝒞 : WittVectorData Φ η ψ ζ) (n g Q : ℕ), IsAdmissible g 𝓜 I → 𝒞.CardAbs g →
      0 < s → 0 < n →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, AevalCond_2 I c → InjectiveAlgeCond 𝓜 𝒞 p n c g) →
  ∀ (F : Type) [Field F] [NumberField F], n + s + finrank ℚ F ≤ a →
      ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (v : Φ → F) (u : η → Fˣ) (f₀ : InfinitePlace F → ψ) (f₁ : FinitePlace F → ψ),
    (Q + 2) ^ G g * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, (Q + 2) ^ G g * ht (c j) ≤ J) →
        AevalCond_2 I c →
    IsPointAux 𝓜 c t ϑ v → (∀ f, ht (v f) ≤ g * J) → (∀ j, ht (u j : F) ≤ g * J) →
    (∀ (w : InfinitePlace F) i, w (𝒞.evalE2 v u (f₀ w) i) ≤ 1) →
    (∀ (w : FinitePlace F) i, w (𝒞.evalE2 v u (f₁ w) i) ≤ 1) →
    J ≤ g * infinitePlaceMult_2 (𝒞.mvP4 v u) f₀ f₁ → MvPolyAevalCond_2 (G g) (J / (Q + 1)) t
/-- 要求G'。 -/
def WittVectorCond : Prop := ∀ a G G', MatIsSymmCases a G G' → PrimeCharPCond_68 a G → ModelIsAdmissibleCond_4 a G'
/-- 要求该结论。 -/
def WittVectorCond_5 : Prop := ModelIsAdmissibleCond → ModelPrimeCond_2 → ModelIsAdmissibleCond_6
/-- 要求G'。 -/
def WittVectorCond_3 : Prop := ∀ a G G', MatIsSymmCases a G G' → ModelIsAdmissibleCond_4 a G → ModelIsAdmissibleCond_7 a G'
/-- 要求G'。 -/
def WittVectorCond_4 : Prop := PrimeCharPCond_8 → ∀ a G G', MatIsSymmCases a G G' → ModelIdealCond G →
    ModelIsAdmissibleCond_5 G'
/-- 要求G'。 -/
def WittVectorCond_6 : Prop := ModelIsAdmissibleCond_6 → ∀ a G G', MatIsSymmCases a G G' → ModelIsAdmissibleCond_4 a G →
    ModelIsAdmissibleCond_7 a G →
  ModelIsAdmissibleCond_5 G → PrimeCharPCond_28 a G → ModelIsAdmissibleCond_3 a G'
/-- 要求G'。 -/
def WittVectorCond_2 : Prop := FinitePlaceCore.NumberFieldInfinitePlaceCond_4 → ∀ a G G', MatIsSymmCases a G G' → ModelIsAdmissibleCond_3 a G →
    ModelPrimeCond G →
  (IdealMvPolyCond_23 a G fun _ => True) → ModelIsAdmissibleCond_2 a G'
end Arithmetic.V.SubIffFam
end
end
end

/- P.M54382 -/
/- 比较迭代函数以控制增长速度。 -/
section
namespace Arithmetic.V.SubIffFam
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld
/-- 要求CardCond_18。 -/
def CardCondArithCond : Prop := RationalAbc.UnifBudget IntegerPrimeVanishingCriterion (AbcPoly.towerSz AbcPoly.ar7) → BlockSizeCardCond blockSizeCore →
  IntermediateFieldSubmMatrixData CardCond_18
/-- 要求PrimeCharPCond_28。 -/
def TaylorExpansionCond : Prop := TaylorExpansionCore.PrimeCharPCond_8 → WittVan.MvPIsHom → ∀ a G G', MatIsSymmCases a G G' → PrimeCharPCond_28 a G'
/-- 取degreeError为(arithAux a)^[9 ^ i]。 -/
def degreeError (a i : ℕ) : ℕ → ℕ := (arithAux a)^[9 ^ i]
variable {a i j : ℕ}
/-- 由bGt推出MatIsSymmCases。 -/
theorem stepEqTop_2 (bGt : MonotoneCondCond) {G : ℕ → ℕ} (h : ∀ b, degreeError a (i + 1) b ≤ G b) : MatIsSymmCases a (degreeError a i) G :=
  ((bGt a).2.2 _ (bGt a).1).2.2.2 i G h
/-- 由stepEqTop_2推出MatIsSymmCases。 -/
theorem bGtPowLePowRight (bGt : MonotoneCondCond) (h : i < j := by norm_num) : MatIsSymmCases a (degreeError a i) (degreeError a j) :=
  stepEqTop_2 bGt fun b => ((bGt a).2.2 _ (bGt a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl
/-- 汇集bGt、rankLePow等数据。 -/
structure MaxFieldWideLeafData : Prop where
  bGt : MonotoneCondCond
  rankLePow : ArithCond_16
  cardMembership : HeightResidueShortCoversData
  maxAux_9 : CardCondArithCond
  wide : ExplicitInequalitiesEffectiveForm_2
  filter2 : ExplicitInequalitiesEffectiveForm_3
  trueGt : EffectiveFormExplicitInequalities
  mvPolyDistinct : ExplicitInequalitiesEffectiveForm
  root : ArithCond_26
  trace : ArithCond_31
  descendsCore : ArithCond_29
  cover : ExplicitInequalitiesEffectiveForm_4
  arithEffectiveForm_2 : TaylorExpansionCond
  valueEq : WittVectorCond
  vanishing : ModelPrimeCond_2
  components : ModelIsAdmissibleCond
  one : WittVectorCond_5
  norm : WittVectorCond_3
  taylor : WittVectorCond_4
  family : WittVectorCond_6
  leafAux_4 : IntermediateFieldSubmMatrixData ModelPrimeCond
  formula : WittVectorCond_2
/-- 由up推出ChainValid。 -/
theorem bGtLtSuccSelf (s : MaxFieldWideLeafData)
    (maxAux_9 : RationalAbc.UnifBudget IntegerPrimeVanishingCriterion (AbcPoly.towerSz AbcPoly.ar7)) (pass : BlockSizeCardCond blockSizeCore)
    (clear : TaylorExpansionCore.PrimeCharPCond_8) (elim : WittVan.MvPIsHom) (lifts : IdealMvPolyCond_9) (sizes : FinitePlaceCore.NumberFieldInfinitePlaceCond_4) (a : ℕ) :
    ChainValid (degreeError a 7) (ModelIsAdmissibleCond_2 a) := by
  have up : ∀ i j, i < j → MatIsSymmCases a (degreeError a i) (degreeError a j) := fun _ _ h => bGtPowLePowRight s.bGt h
  have leaf : ∀ {P}, IntermediateFieldSubmMatrixData P → ∀ j, P (degreeError a (j + 1)) := fun h j => h a _ _ (up 0 _ j.succ_pos)
  have matEqPlace : ∀ b Q, degreeError a 2 (b + Q) ≤ (Q + 2) ^ degreeError a 2 b := fun b Q => by
    have := s.rankLePow a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have wi := s.wide a _ _ (up 1 2 (by norm_num)) (leaf (s.maxAux_9 maxAux_9 pass) 0)
  have st := s.filter2 a _ _ (up 2 3 (by norm_num)) matEqPlace wi (leaf s.cardMembership.algebra 1) (leaf s.cardMembership.short 1)
    (leaf s.cardMembership.formallySmoothIsLocalRing 1)
  have mesAux2 := s.trueGt a _ _ (up 3 4 (by norm_num)) (leaf s.cardMembership.numBoundAux 2) (leaf s.cardMembership.formallySmoothIsLocalRing 2) st
  have aevalMemSubmodule := s.mvPolyDistinct a _ _ (up 4 5 (by norm_num)) mesAux2 (leaf s.cardMembership.merge 3) (leaf s.cardMembership.matrixCard 3)
    (leaf s.cardMembership.input 3) (leaf s.cardMembership.formallySmoothIsLocalRing 3) (leaf s.cardMembership.height 3)
  have toPAct := s.root a _ _ (up 0 1 (by norm_num))
  have de := s.descendsCore a _ _ (up 2 5 (by norm_num)) (s.trace a _ _ (up 1 2 (by norm_num)) toPAct)
  have pr := s.cover lifts a _ _ (up 5 6 (by norm_num)) (leaf s.cardMembership.weights 4) (leaf s.cardMembership.base 4) de aevalMemSubmodule
  have fa := s.family (s.one s.components s.vanishing) a _ _ (up 3 6 (by norm_num))
    (s.valueEq a _ _ (up 1 3 (by norm_num)) toPAct)
    (s.norm a _ _ (up 2 3 (by norm_num)) (s.valueEq a _ _ (up 1 2 (by norm_num)) toPAct))
    (s.taylor clear a _ _ (up 1 3 (by norm_num)) (leaf s.cardMembership.wittVector_9 0))
    (s.arithEffectiveForm_2 clear elim a _ _ (up 0 3 (by norm_num)))
  exact fun _ h => s.formula sizes a _ _ (stepEqTop_2 s.bGt h) fa (leaf s.leafAux_4 5) pr
/-- 由gateAux推出PrimeCharPCond_9等条件同时成立。 -/
theorem wittVectorLinear (initial : PrimeShiftCond) (linear : PrimeCharPCond_4) (polyAux_3 : FromBlocksDetCond)
    (wittVector_9 : ArithCond_51) (gateAux : ArithCond_28) (evalEq_25 : ValuationCondFilterCond) (order : ArithCond_59)
    (chartA : ArithCond_61) (tensor : ArithCond_52) : PrimeCharPCond_9 ∧ PrimeCharPCond_7 :=
  ⟨gateAux (wittVector_9 linear),
    tensor (evalEq_25 linear initial) (order linear initial (wittVector_9 linear)) polyAux_3 (chartA linear initial)⟩
end Arithmetic.V.SubIffFam
end

/- P.M90901 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam.IsUnitIffExistsInvProdToList
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.TaylorExpansionCore Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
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
end CharZeroIntermediateFieldCond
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
/-- 由hj推出rowAux。 -/
theorem truncatedWittVectorCoeff {n : ℕ} {a b : WittVector p R}
    (h : WittVector.truncate n a = WittVector.truncate n b) : rowAux n a b := by
  intro j hj
  have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this
/-- 用外延性验证WittVector.truncate恒等式。 -/
theorem wittVectorEq_29 {n : ℕ} {a b : WittVector p R} (h : rowAux n a b) :
    WittVector.truncate n a = WittVector.truncate n b :=
  TruncatedWittVector.ext fun i => by
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i i.2]
end Witt
section Factors
variable {k : Type} [Field k] {s : ℕ}
/-- 由factors构造polynomialMvPoly_26。 -/
def polynomialMvPoly_26 (q : Polynomial (MvPolynomial (Fin s) k)) :
    List (Polynomial (MvPolynomial (Fin s) k)) :=
  (UniqueFactorizationMonoid.factors q).toList
/-- 由polynomialMvPoly_26构造polynomialMvPoly_32。 -/
def polynomialMvPoly_32 (q : Polynomial (MvPolynomial (Fin s) k)) (i : Fin (polynomialMvPoly_26 q).length) :
    Polynomial (MvPolynomial (Fin s) k) :=
  (polynomialMvPoly_26 q).get i * Polynomial.C (Ring.inverse ((polynomialMvPoly_26 q).get i).leadingCoeff)
/-- 以乘积定义polynomialMvPoly_7。 -/
def polynomialMvPoly_7 (q : Polynomial (MvPolynomial (Fin s) k)) (i : Fin (polynomialMvPoly_26 q).length) :
    Polynomial (MvPolynomial (Fin s) k) :=
  ∏ j ∈ Finset.univ.erase i, polynomialMvPoly_32 q j
variable {q : Polynomial (MvPolynomial (Fin s) k)}
/-- 由mp推出polynomialMvPoly_26。 -/
theorem getDvdQ (i : Fin (polynomialMvPoly_26 q).length) : (polynomialMvPoly_26 q).get i ∣ q :=
  UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toList.mp (List.get_mem _ _))
/-- 由mp推出Irreducible。 -/
theorem irreducibleGet (i : Fin (polynomialMvPoly_26 q).length) :
    Irreducible ((polynomialMvPoly_26 q).get i) :=
  UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_toList.mp (List.get_mem _ _))
/-- 改写后证明IsUnit。 -/
theorem isUnitGet (hq : q.Monic) (i : Fin (polynomialMvPoly_26 q).length) :
    IsUnit ((polynomialMvPoly_26 q).get i).leadingCoeff := by
  obtain ⟨r, hr⟩ := getDvdQ i
  have h := congrArg Polynomial.leadingCoeff hr
  rw [Polynomial.leadingCoeff_mul, hq.leadingCoeff] at h
  exact isUnit_iff_exists_inv.mpr ⟨_, h.symm⟩
/-- 由mpr推出IsUnit。 -/
theorem isUnitPoly (hq : q.Monic) (i : Fin (polynomialMvPoly_26 q).length) :
    IsUnit (Polynomial.C (Ring.inverse ((polynomialMvPoly_26 q).get i).leadingCoeff)) :=
  Polynomial.isUnit_C.mpr (Ring.inverse_unit (isUnitGet hq i).unit ▸
    (isUnitGet hq i).unit⁻¹.isUnit)
/-- 改写后证明polynomialMvPoly_32。 -/
theorem monicAux_5 (hq : q.Monic) (i : Fin (polynomialMvPoly_26 q).length) :
    (polynomialMvPoly_32 q i).Monic := by
  have hu := isUnitGet hq i
  unfold polynomialMvPoly_32 Polynomial.Monic
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Ring.mul_inverse_cancel _ hu]
/-- 由get推出Irreducible。 -/
theorem irreducibleAux_5 (hq : q.Monic) (i : Fin (polynomialMvPoly_26 q).length) :
    Irreducible (polynomialMvPoly_32 q i) :=
  (associated_mul_unit_right ((polynomialMvPoly_26 q).get i) _ (isUnitPoly hq i)).irreducible_iff.mp
    (irreducibleGet i)
/-- 改写后证明乘积恒等式。 -/
theorem prodEqQ (hq : q.Monic) : ∏ i, polynomialMvPoly_32 q i = q := by
  refine Polynomial.eq_of_monic_of_associated
    (Polynomial.monic_prod_of_monic _ _ fun i _ => monicAux_5 hq i) hq ?_
  have h1 : Associated (∏ i, polynomialMvPoly_32 q i) (∏ i, (polynomialMvPoly_26 q).get i) :=
    Associated.prod _ _ _ fun i _ => associated_mul_unit_left _ _ (isUnitPoly hq i)
  have h2 : ∏ i, (polynomialMvPoly_26 q).get i = (UniqueFactorizationMonoid.factors q).prod := by
    rw [← List.prod_ofFn, List.ofFn_get, polynomialMvPoly_26, Multiset.prod_toList]
  rw [h2] at h1
  exact h1.trans (UniqueFactorizationMonoid.factors_prod hq.ne_zero)
/-- 改写后证明乘积恒等式。 -/
theorem mulEqQ (hq : q.Monic) (i : Fin (polynomialMvPoly_26 q).length) :
    polynomialMvPoly_32 q i * polynomialMvPoly_7 q i = q := by
  rw [polynomialMvPoly_7, Finset.mul_prod_erase _ _ (Finset.mem_univ i), prodEqQ hq]
end Factors
section Degrees
variable {k : Type} [Field k]
/-- 逐步推得求值的上界。 -/
theorem polynomialLeNatDegree {R σ τ : Type} [CommRing R] [Algebra R k]
    (g : σ → MvPolynomial τ k) (hg : ∀ i, (g i).totalDegree ≤ 1) (f : MvPolynomial σ R) :
    (aeval g f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ d.support, (g i ^ d i).totalDegree ≤ ∑ i ∈ d.support, d i :=
        Finset.sum_le_sum fun i _ =>
          (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hg i))
    _ ≤ f.totalDegree := le_totalDegree hd
/-- 改写后证明evalAt的上界。 -/
theorem mvPolyLeTotalDegree_2 {γ σ : Type} (e : γ → k) (f : MvPolynomial (γ ⊕ σ) ℤ) :
    (evalAt (fun g => C (e g)) (X : σ → MvPolynomial σ k) f).totalDegree ≤ f.totalDegree := by
  have h : evalAt (fun g => C (e g)) (X : σ → MvPolynomial σ k) f =
      aeval (Sum.elim (fun g => C (e g)) X) f := by
    simp only [evalAt, aeval_def, coe_eval₂Hom]
    exact congrArg (fun φ => eval₂ φ _ f) (algebraMap_int_eq _).symm
  rw [h]
  exact polynomialLeNatDegree _ (fun i => by cases i <;> simp [totalDegree_C, totalDegree_X]) f
/-- 由整数约束推出optionEquivLeft的上界。 -/
theorem optionEquivLeftLeAdd {s : ℕ} (q : Polynomial (MvPolynomial (Fin s) k)) (g : ℕ)
    (h1 : q.natDegree ≤ g) (h2 : ∀ i, (q.coeff i).totalDegree ≤ g) :
    ((optionEquivLeft k (Fin s)).symm q).totalDegree ≤ 2 * g := by
  rw [optionEquivLeft_symm_apply]
  conv_lhs => rw [q.as_sum_support]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aevalTower_C,
    Polynomial.aevalTower_X]
  refine (totalDegree_mul _ _).trans ?_
  have h3 := totalDegree_rename_le (R := k) Option.some (q.coeff i)
  have h4 := totalDegree_pow (X none : MvPolynomial (Option (Fin s)) k) i
  rw [totalDegree_X, mul_one] at h4
  have h5 : i ≤ g := (Polynomial.le_natDegree_of_mem_supp i hi).trans h1
  have := h2 i
  omega
/-- 用归纳法证明求值恒等式。 -/
theorem aevalEq_87 {R σ : Type} [CommRing R] [Algebra k R] (y : Option σ → R)
    (P : Polynomial (MvPolynomial σ k)) :
    aeval y ((optionEquivLeft k σ).symm P) =
      (P.map (aeval (y ∘ some) : MvPolynomial σ k →ₐ[k] R).toRingHom).eval (y none) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ, Polynomial.map_add, Polynomial.eval_add]
  | monomial i x =>
    rw [optionEquivLeft_symm_apply, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.aevalTower_C, Polynomial.aevalTower_X, map_mul, map_pow, aeval_rename,
      aeval_X, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    rfl
end Degrees
/-- 改写后证明Irreducible。 -/
theorem irreducibleAux_2 {A B : Type} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] (ι : A →+* B) (ρ : B →+* A) (hρ : ρ.comp ι = RingHom.id A) {f : Polynomial A}
    (hm : f.Monic) (hf : Irreducible f) : Irreducible (f.map ι) := by
  have hm' : (f.map ι).Monic := hm.map ι
  have hback : ∀ q : Polynomial A, (q.map ι).map ρ = q := fun q => by
    rw [Polynomial.map_map, hρ, Polynomial.map_id]
  have key : ∀ x : Polynomial B, IsUnit x.leadingCoeff → IsUnit (x.map ρ) → IsUnit x := by
    intro x hx hxu
    have hNeA : ρ x.leadingCoeff ≠ 0 := (hx.map ρ).ne_zero
    have hd : (x.map ρ).natDegree = x.natDegree :=
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero ρ hNeA
    have h0 : x.natDegree = 0 := hd ▸ Polynomial.natDegree_eq_zero_of_isUnit hxu
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    rw [Polynomial.leadingCoeff, h0] at hx
    exact Polynomial.isUnit_C.mpr hx
  refine ⟨fun hu => hf.not_isUnit ?_, fun a b hab => ?_⟩
  · have := hu.map (Polynomial.mapRingHom ρ)
    rwa [Polynomial.coe_mapRingHom, hback] at this
  · have hab' : f = a.map ρ * b.map ρ := by rw [← Polynomial.map_mul, ← hab, hback]
    have hlead : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hm'.leadingCoeff]
    rcases hf.isUnit_or_isUnit hab' with h | h
    · exact Or.inl (key a (isUnit_iff_exists_inv.mpr ⟨_, hlead⟩) h)
    · exact Or.inr (key b (isUnit_iff_exists_inv'.mpr ⟨_, hlead⟩) h)
section ExpSr
variable (k : Type) [Field k] (s n : ℕ)
/-- 逐点定义ArithCarrier_8。 -/
abbrev ArithCarrier_8 : Type := psIdl k fun _ : Fin s => n
/-- 由FractionRing构造FractionRingCarrier。 -/
abbrev FractionRingCarrier : Type := FractionRing (ArithCarrier_8 k s n)
/-- 取elimInr_2为⟨(l, 0), hn⟩。 -/
def elimInr_2 (hn : 0 < n) (l : Fin s) : inrE fun _ : Fin s => n := ⟨(l, 0), hn⟩
/-- 取depthAux_2为rename (elimInr_2 s n hn)。 -/
def depthAux_2 (hn : 0 < n) : MvPolynomial (Fin s) k →ₐ[k] ArithCarrier_8 k s n :=
  rename (elimInr_2 s n hn)
/-- 按条件分段定义mvPolyAux_445。 -/
def mvPolyAux_445 : ArithCarrier_8 k s n →ₐ[k] MvPolynomial (Fin s) k :=
  aeval fun v : inrE (fun _ : Fin s => n) => if v.1.2 = 0 then X v.1.1 else 0
/-- 用外延性验证mvPolyAux_445恒等式。 -/
theorem mvPolyEqRingHom (hn : 0 < n) :
    (mvPolyAux_445 k s n).toRingHom.comp (depthAux_2 k s n hn).toRingHom =
      RingHom.id _ := by
  have h : (mvPolyAux_445 k s n).comp (depthAux_2 k s n hn) = AlgHom.id k _ :=
    MvPolynomial.algHom_ext fun l => by
      rw [AlgHom.comp_apply, depthAux_2, rename_X, mvPolyAux_445, aeval_X]
      simp [elimInr_2]
  exact RingHom.ext fun x => AlgHom.congr_fun h x
/-- 化简后证明Function.Injective。 -/
theorem injectiveDepth (hn : 0 < n) : Function.Injective (depthAux_2 k s n hn) :=
  rename_injective _ fun l l' h => by
    simpa [elimInr_2] using congrArg (fun v : inrE (fun _ : Fin s => n) => v.1.1) h
/-- 由algebraMap构造mvPolyAux_219。 -/
def mvPolyAux_219 (hn : 0 < n) : MvPolynomial (Fin s) k →+* FractionRingCarrier k s n :=
  (algebraMap (ArithCarrier_8 k s n) (FractionRingCarrier k s n)).comp (depthAux_2 k s n hn).toRingHom
/-- 由polynomialMvPoly_32构造polynomialAux_17。 -/
def polynomialAux_17 (q : Polynomial (MvPolynomial (Fin s) k)) (hn : 0 < n)
    (i : Fin (polynomialMvPoly_26 q).length) : Polynomial (FractionRingCarrier k s n) :=
  (polynomialMvPoly_32 q i).map (mvPolyAux_219 k s n hn)
/-- 改写后证明Irreducible。 -/
theorem irreduciblePoly {q : Polynomial (MvPolynomial (Fin s) k)} (hq : q.Monic)
    (hn : 0 < n) (i : Fin (polynomialMvPoly_26 q).length) : Irreducible (polynomialAux_17 k s n q hn i) := by
  rw [polynomialAux_17, mvPolyAux_219, ← Polynomial.map_map]
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map
    ((monicAux_5 hq i).map _)).mp
    (irreducibleAux_2 _ _ (mvPolyEqRingHom k s n hn) (monicAux_5 hq i)
      (irreducibleAux_5 hq i))
end ExpSr
section PrimeCharPCond_18
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ Unit)
  (c : γ → WittVector p (PFC p))
/-- 逐点定义mvPolySubfield_3。 -/
def mvPolySubfield_3 : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) (PFC p) :=
  evalAt (fun g => C ((c g).coeff 0)) X
/-- 由mvPolySubfield_3构造mvPolySubfield_2。 -/
def mvPolySubfield_2 : MvPolynomial (Fin s) (PFC p) := mvPolySubfield_3 (s := s) c 𝓜.dl
/-- 由W.map构造polynomialMvPoly_12。 -/
def polynomialMvPoly_12 : Polynomial (MvPolynomial (Fin s) (PFC p)) := 𝓜.W.map (mvPolySubfield_3 c)
/-- 由monic.1.map推出polynomialMvPoly_12。 -/
theorem monicAux_6 : (polynomialMvPoly_12 𝓜 c).Monic := 𝓜.monic.1.map _
/-- 逐点验证系数恒等式。 -/
theorem mvPEqMap3 {S : Type} [CommRing S] [Algebra (PFC p) S]
    (ψ : MvPolynomial (Fin s) (PFC p) →ₐ[PFC p] S) :
    (ψ : MvPolynomial (Fin s) (PFC p) →+* S) ∘ (fun g => C ((c g).coeff 0)) =
      fun g => algebraMap (PFC p) S ((c g).coeff 0) := by
  funext g
  simp only [Function.comp_apply, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
/-- 改写后证明系数恒等式。 -/
theorem derivationEq_44 {S : Type} [CommRing S] [Algebra (PFC p) S]
    (ψ : MvPolynomial (Fin s) (PFC p) →ₐ[PFC p] S) (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    evalAt (fun g => algebraMap (PFC p) S ((c g).coeff 0)) (fun l => ψ (X l)) f =
      ψ (mvPolySubfield_3 c f) := by
  have h := wittVectorEqDerivation (ψ : MvPolynomial (Fin s) (PFC p) →+* S) (fun g => C ((c g).coeff 0)) X f
  rw [mvPEqMap3] at h
  rw [mvPolySubfield_3]
  exact h.symm
/-- 改写后证明系数恒等式。 -/
theorem algebraMapEqMvPoly_2 {S : Type} [CommRing S] [Algebra (PFC p) S]
    (ψ : MvPolynomial (Fin s) (PFC p) →ₐ[PFC p] S) (θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalOver (fun g => algebraMap (PFC p) S ((c g).coeff 0)) (fun l => ψ (X l)) θ a =
      ((a.map (mvPolySubfield_3 c)).map (ψ : MvPolynomial (Fin s) (PFC p) →+* S)).eval θ := by
  rw [Polynomial.map_map, Polynomial.eval_map, evalOver, mvPolySubfield_3, derivationEq_2, mvPEqMap3]
  rfl
/-- 逐点定义wittVector_42。 -/
abbrev wittVector_42 (S : Type) [CommRing S] [Algebra (PFC p) S] : γ → WittVector p S :=
  fun g => WittVector.map (algebraMap (PFC p) S) (c g)
/-- 逐点验证constantCoeff恒等式。 -/
theorem wittVectorEqAlgebraMap (S : Type) [CommRing S] [Algebra (PFC p) S] :
    WittVector.constantCoeff ∘ wittVector_42 c S = fun g => algebraMap (PFC p) S ((c g).coeff 0) := by
  funext g; simp [WittVector.map_coeff]
/-- 逐点定义levelMapCore。 -/
def levelMapCore {S : Type} [CommRing S] [Algebra (PFC p) S] (T : Pt p (Fin s) S) :
    MvPolynomial (Fin s) (PFC p) →ₐ[PFC p] S :=
  aeval fun l => (T l).coeff 0
/-- 逐点验证系数恒等式。 -/
theorem derivationEqEval {S : Type} [CommRing S] [Algebra (PFC p) S] (T : Pt p (Fin s) S)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (evalAt (wittVector_42 c S) T f).coeff 0 = levelMapCore T (mvPolySubfield_3 c f) := by
  have h := wittVectorEqDerivation WittVector.constantCoeff (wittVector_42 c S) T f
  rw [wittVectorEqAlgebraMap] at h
  have hx : (⇑WittVector.constantCoeff ∘ T) = fun l => levelMapCore T (X l) := by
    funext l; simp [levelMapCore]
  rw [← WittVector.constantCoeff_apply, h, hx, derivationEq_44]
/-- 逐点验证系数恒等式。 -/
theorem wittVectorEqLevelMap {S : Type} [CommRing S] [Algebra (PFC p) S]
    (T : Pt p (Fin s) S) (θ : WittVector p S) (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    (evalOver (wittVector_42 c S) T θ a).coeff 0 =
      ((a.map (mvPolySubfield_3 c)).map (levelMapCore T : MvPolynomial (Fin s) (PFC p) →+* S)).eval
        (θ.coeff 0) := by
  have h := elimEq WittVector.constantCoeff (wittVector_42 c S) T θ a
  rw [wittVectorEqAlgebraMap] at h
  have hx : (⇑WittVector.constantCoeff ∘ T) = fun l => levelMapCore T (X l) := by
    funext l; simp [levelMapCore]
  rw [← WittVector.constantCoeff_apply, h, hx, algebraMapEqMvPoly_2, WittVector.constantCoeff_apply]
variable {c}
/-- 由整数约束推出所需的Θ存在。 -/
theorem coeffEq_26 {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalCondIsUnitCond 𝓜 I)
    (hc : AevalCond_2 I c) {F : Type} [Field F] [Algebra (PFC p) F] (T : Pt p (Fin s) F) (r : F)
    (hd : levelMapCore T (mvPolySubfield_2 𝓜 c) ≠ 0)
    (hr : ((polynomialMvPoly_12 𝓜 c).map (levelMapCore T : MvPolynomial (Fin s) (PFC p) →+* F)).eval r = 0) :
    ∃ (Θ : WittVector p F) (v : Pt p Φ F), Θ.coeff 0 = r ∧ IsPointWittVectorCond 𝓜 p c T Θ v := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap (PFC p) F).injective p
  have hsatAux : AevalCond_2 I (fun g => algebraMap (PFC p) F ((c g).coeff 0)) :=
    mvPolyAeval_2 ((algebraMap (PFC p) F).comp WittVector.constantCoeff) hc
  have hValueNeZero_26 : IsUnit (evalAt (fun g => algebraMap (PFC p) F ((c g).coeff 0))
      (fun l => levelMapCore T (X l)) 𝓜.dl) := by
    rw [derivationEq_44]; exact hd.isUnit
  have hPolyGtAlgebraMap : evalOver (fun g => algebraMap (PFC p) F ((c g).coeff 0)) (fun l => levelMapCore T (X l)) r
      𝓜.W = 0 := by
    rw [algebraMapEqMvPoly_2]; exact hr
  have hderAux := (hM F _ _ r (fun f => ↑hValueNeZero_26.unit⁻¹ * evalOver (fun g => algebraMap (PFC p) F
    ((c g).coeff 0)) (fun l => levelMapCore T (X l)) r (𝓜.el f)) hsatAux hValueNeZero_26 hPolyGtAlgebraMap
    (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1
  rw [algebraMapEqMvPoly_2] at hderAux
  obtain ⟨Θ, hΘ, hFrameEq_4⟩ := PolyMonicCond_2.natDegreeAux p F 1 (𝓜.W.map (evalAt (wittVector_42 c F) T))
    (WittVector.teichmuller p r) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      change (evalOver (wittVector_42 c F) T _ 𝓜.W).coeff 0 = 0
      rw [wittVectorEqLevelMap, WittVector.teichmuller_coeff_zero]
      exact hr)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      change IsUnit ((evalOver (wittVector_42 c F) T _ (Polynomial.derivative 𝓜.W)).coeff 0)
      rw [wittVectorEqLevelMap, WittVector.teichmuller_coeff_zero]
      exact hderAux)
  have hdl : IsUnit (evalAt (wittVector_42 c F) T 𝓜.dl) :=
    isUnitAux_8 (by rw [derivationEqEval]; exact hd.isUnit)
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * evalOver (wittVector_42 c F) T Θ (𝓜.el f),
    (hFrameEq_4 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
/-- 按条件分段定义wittVectorCoeff_2。 -/
def wittVectorCoeff_2 {F : Type} [CommRing F] (n : ℕ) (T : Pt p (Fin s) F) : Pt p (Fin s) F :=
  fun l => WittVector.mk p fun j => if j < n then (T l).coeff j else 0
/-- 逐点验证所需的carrierA存在。 -/
theorem pderivEqAeval {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalCondIsUnitCond 𝓜 I)
    (hc : AevalCond_2 I c) {n : ℕ} (hn : 0 < n) {F : Type} [Field F] [Algebra (PFC p) F]
    {T : Pt p (Fin s) F} {Θ : WittVector p F} {v : Pt p Φ F} (h : IsPointWittVectorCond 𝓜 p c T Θ v) :
    ∃ (carrierA : WittVector p F) (v' : Pt p Φ F), IsPointWittVectorCond 𝓜 p c (wittVectorCoeff_2 n T) carrierA v' ∧
      carrierA.coeff 0 = Θ.coeff 0 ∧ ∀ f, rowAux n (v' f) (v f) := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap (PFC p) F).injective p
  obtain ⟨hdl, hW, hOneEq_13⟩ := h
  let tr : WittVector p F →+* TruncatedWittVector p n F := WittVector.truncate n
  have hT : tr ∘ wittVectorCoeff_2 n T = tr ∘ T := funext fun l =>
    wittVectorEq_29 fun j hj => by simp [wittVectorCoeff_2, hj]
  have hsatAux : AevalCond_2 I (wittVector_42 c F) :=
    mvPolyAeval_2 (WittVector.map (algebraMap (PFC p) F)) hc
  have oneLeExpExp : ∀ θ a, tr (evalOver (wittVector_42 c F) (wittVectorCoeff_2 n T) θ a) =
      tr (evalOver (wittVector_42 c F) T θ a) := fun θ a => by
    rw [elimEq, elimEq, hT]
  have hat : ∀ f, tr (evalAt (wittVector_42 c F) (wittVectorCoeff_2 n T) f) =
      tr (evalAt (wittVector_42 c F) T f) := fun f => by
    rw [wittVectorEqDerivation, wittVectorEqDerivation, hT]
  have h0 : ∀ {a b : WittVector p F}, tr a = tr b → a.coeff 0 = b.coeff 0 := fun h =>
    truncatedWittVectorCoeff h 0 hn
  have hderAux := (hM _ (wittVector_42 c F) T Θ v hsatAux hdl hW hOneEq_13).1
  obtain ⟨carrierA, hCarrierBound, hSubmonoidEqMapZero⟩ := PolyMonicCond_2.natDegreeAux p F n
    (𝓜.W.map (evalAt (wittVector_42 c F) (wittVectorCoeff_2 n T))) Θ hn
    (by
      rw [Polynomial.eval_map]
      apply truncatedWittVectorCoeff
      change tr (evalOver (wittVector_42 c F) (wittVectorCoeff_2 n T) Θ 𝓜.W) = tr 0
      rw [oneLeExpExp, hW])
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      change IsUnit
        ((evalOver (wittVector_42 c F) (wittVectorCoeff_2 n T) Θ (Polynomial.derivative 𝓜.W)).coeff 0)
      rw [h0 (oneLeExpExp Θ _)]
      exact hderAux.map WittVector.constantCoeff)
  have hDualEq : IsUnit (evalAt (wittVector_42 c F) (wittVectorCoeff_2 n T) 𝓜.dl) :=
    isUnitAux_8 (by rw [h0 (hat _)]; exact hdl.map WittVector.constantCoeff)
  have hCarrierEq : tr carrierA = tr Θ := wittVectorEq_29 hSubmonoidEqMapZero
  refine ⟨carrierA, fun f => ↑hDualEq.unit⁻¹ * evalOver (wittVector_42 c F) (wittVectorCoeff_2 n T) carrierA (𝓜.el f),
    ⟨hDualEq, by rw [Polynomial.eval_map] at hCarrierBound; exact hCarrierBound,
      fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩, hSubmonoidEqMapZero 0 hn, fun f => ?_⟩
  apply truncatedWittVectorCoeff
  apply (hdl.map tr).mul_left_cancel
  have e1 : evalAt (wittVector_42 c F) (wittVectorCoeff_2 n T) 𝓜.dl * (↑hDualEq.unit⁻¹ *
      evalOver (wittVector_42 c F) (wittVectorCoeff_2 n T) carrierA (𝓜.el f)) =
        evalOver (wittVector_42 c F) (wittVectorCoeff_2 n T) carrierA (𝓜.el f) := by
    rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
  have e2 : tr (evalOver (wittVector_42 c F) (wittVectorCoeff_2 n T) carrierA (𝓜.el f)) =
      tr (evalOver (wittVector_42 c F) T Θ (𝓜.el f)) := by
    rw [elimEq, elimEq, hT, hCarrierEq]
  calc tr (evalAt (wittVector_42 c F) T 𝓜.dl) * tr (↑hDualEq.unit⁻¹ *
        evalOver (wittVector_42 c F) (wittVectorCoeff_2 n T) carrierA (𝓜.el f)) =
        tr (evalAt (wittVector_42 c F) (wittVectorCoeff_2 n T) 𝓜.dl * (↑hDualEq.unit⁻¹ *
          evalOver (wittVector_42 c F) (wittVectorCoeff_2 n T) carrierA (𝓜.el f))) := by rw [← hat, ← map_mul]
    _ = tr (evalOver (wittVector_42 c F) T Θ (𝓜.el f)) := (congrArg tr e1).trans e2
    _ = tr (evalAt (wittVector_42 c F) T 𝓜.dl) * tr (v f) := by rw [← map_mul, hOneEq_13 f]
end PrimeCharPCond_18
end Arithmetic.V.SubIffFam.IsUnitIffExistsInvProdToList
end
end
end

/- P.M57092 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam.WittVectorCond_3
open APF APF.PPM.WCP MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.TaylorExpansionCore
open Arithmetic.submoduleMatrix.Core (BinGauss)
open APF.ResGeo (PFC)
section Degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
/-- 由depIffSupp.2推出属于smDep。 -/
theorem qMemDep_3 {x y : ℝ} (h : x ≤ y) {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K 1 x) :
    Q ∈ smDep p dep K 1 y :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 改写后证明属于smDep。 -/
theorem depMembership_5 (r : K) : (C r : psIdl K dep) ∈ smDep p dep K 1 0 :=
  depIffSupp.2 fun a ha => by
    rw [C_apply] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
    simp [idlEqP]
/-- 化简后证明属于smDep。 -/
theorem depMembership_2 : (1 : psIdl K dep) ∈ smDep p dep K 1 0 := by
  simpa using depMembership_5 (p := p) (dep := dep) (1 : K)
/-- 改写后证明属于smDep。 -/
theorem depMembership_6 (v : inrE dep) : (X v : psIdl K dep) ∈ smDep p dep K 1 (natBd p v) :=
  depIffSupp.2 fun a ha => by
    have e : (X v : psIdl K dep) = monomial (Finsupp.single v 1) 1 := rfl
    rw [e] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
    simp [idlEqP, Finsupp.weight_apply]
/-- 用归纳法证明属于smDep。 -/
theorem prodMemDep_3 {κ : Type} (s : Finset κ) (x : κ → psIdl K dep) (e : κ → ℕ) (w : κ → ℝ)
    (h : ∀ i ∈ s, x i ∈ smDep p dep K 1 (w i)) :
    ∏ i ∈ s, x i ^ e i ∈ smDep p dep K 1 (∑ i ∈ s, (e i : ℝ) * w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_2 (p := p) (dep := dep) (K := K)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulDep (powDep (h i (Finset.mem_insert_self i s)) (e i))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
/-- 改写后证明属于smDep。 -/
theorem aevalMemDep {ι' : Type} {natural37 : ι' → ℕ} (x : inrE dep → psIdl K natural37)
    (hx : ∀ v, x v ∈ smDep p natural37 K 1 (natBd p v)) {β : ℝ} {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K 1 β) :
    aeval x Q ∈ smDep p natural37 K 1 β := by
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h1 := mulDep (depMembership_5 (p := p) (dep := natural37) (Q.coeff a))
    (prodMemDep_3 a.support x (fun v => a v) (fun v => natBd p v) fun v _ => hx v)
  refine qMemDep_3 ?_ h1
  have h2 := depIffSupp.1 hQ a ha
  simpa [idlEqP, Finsupp.weight_apply, Finsupp.sum] using h2
/-- 改写后证明属于smDep。 -/
theorem evalMemDep {σ : Type} (P : MvPolynomial σ ℤ) (x : σ → psIdl K dep) {w : ℝ} (hw : 0 ≤ w)
    (hx : ∀ i, x i ∈ smDep p dep K 1 w) : eval₂ (Int.castRingHom _) x P ∈ smDep p dep K 1
        (P.totalDegree * w) := by
  classical
  rw [eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : (Int.castRingHom (psIdl K dep) (P.coeff a)) = C ((P.coeff a : ℤ) : K) := by simp
  rw [hc]
  have h1 := mulDep (depMembership_5 (p := p) (dep := dep) ((P.coeff a : ℤ) : K))
    (prodMemDep_3 a.support x (fun i => a i) (fun _ => w) fun i _ => hx i)
  refine qMemDep_3 ?_ h1
  rw [zero_add, ← Finset.sum_mul]
  have h2 := le_totalDegree ha
  have h3 : (∑ i ∈ a.support, (a i : ℝ)) ≤ P.totalDegree := by
    exact_mod_cast (show (∑ i ∈ a.support, a i) ≤ P.totalDegree from h2)
  exact mul_le_mul_of_nonneg_right h3 hw
/-- 改写后证明属于smDep。 -/
theorem coeffMemDep_6 {c c' : ℝ} {f g : Polynomial (psIdl K dep)}
    (hf : ∀ k, f.coeff k ∈ smDep p dep K 1 c) (hg : ∀ k, g.coeff k ∈ smDep p dep K 1 c') :
    ∀ k, (f * g).coeff k ∈ smDep p dep K 1 (c + c') := fun k => by
  rw [Polynomial.coeff_mul]
  exact Submodule.sum_mem _ fun x _ => mulDep (hf _) (hg _)
/-- 用归纳法证明属于smDep。 -/
theorem coeffMemDep_4 {κ : Type} (s : Finset κ) (f : κ → Polynomial (psIdl K dep)) {c : ℝ}
    (hf : ∀ i ∈ s, ∀ k, (f i).coeff k ∈ smDep p dep K 1 c) :
    ∀ k, (∏ i ∈ s, f i).coeff k ∈ smDep p dep K 1 (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty, Polynomial.coeff_one, Finset.card_empty, Nat.cast_zero, zero_mul]
    split_ifs
    · exact depMembership_2
    · exact Submodule.zero_mem _
  | insert i s hi ih =>
    intro k
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine qMemDep_3 (le_of_eq (by push_cast; ring)) (coeffMemDep_6 (hf i
        (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) k)
/-- 改写后证明属于smDep。 -/
theorem detMemDep {m : ℕ} (A : Matrix (Fin m) (Fin m) (Polynomial (psIdl K dep))) {c : ℝ}
    (hA : ∀ i j k, (A i j).coeff k ∈ smDep p dep K 1 c) : ∀ k, A.det.coeff k ∈ smDep p dep K 1 (m * c)
        := fun k => by
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine Submodule.sum_mem _ fun σ _ => ?_
  have h := coeffMemDep_4 Finset.univ (fun i => A (σ i) i) (fun i _ => hA _ _) k
  rw [Finset.card_univ, Fintype.card_fin] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rwa [hs, one_smul]
  · rw [hs, Units.neg_smul, one_smul, Polynomial.coeff_neg]
    exact Submodule.neg_mem _ h
/-- 改写后证明属于smDep。 -/
theorem charpolyMemDep {m : ℕ} (M : Matrix (Fin m) (Fin m) (psIdl K dep)) {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ i j, M i j ∈ smDep p dep K 1 c) : ∀ k, M.charpoly.coeff k ∈ smDep p dep K 1 (m * c) :=
  detMemDep M.charmatrix fun i j k => by
    rw [Matrix.charmatrix_apply, Polynomial.coeff_sub, Matrix.diagonal_apply, Polynomial.coeff_C]
    refine Submodule.sub_mem _ ?_ ?_
    · split_ifs
      · rw [Polynomial.coeff_X]
        split_ifs
        · exact qMemDep_3 hc depMembership_2
        · exact Submodule.zero_mem _
      · rw [Polynomial.coeff_zero]
        exact Submodule.zero_mem _
    · split_ifs
      · exact hM i j
      · exact Submodule.zero_mem _
end Degrees
/-- 取elimInr_2为⟨(i, 0), hn⟩。 -/
def elimInr_2 {ι : Type} {n : ℕ} (hn : 0 < n) (i : ι) : inrE fun _ : ι => n := ⟨(i, 0), hn⟩
/-- 取elimInr_26为⟨(f u.1.1, u.1.2), u.2⟩。 -/
def elimInr_26 {ι ι' : Type} {n : ℕ} (f : ι → ι') (u : inrE fun _ : ι => n) : inrE fun _ : ι' => n :=
  ⟨(f u.1.1, u.1.2), u.2⟩
/-- 化简后证明natBd恒等式。 -/
theorem elimInrEqPow {p : ℕ} {ι : Type} {n : ℕ} (hn : 0 < n) (i : ι) :
    natBd p (elimInr_2 hn i) = (p : ℝ) / (p : ℝ) ^ n := by
  simp [natBd, elimInr_2]
/-- 化简后证明natBd恒等式。 -/
theorem elimInrEq_2 {p : ℕ} {ι ι' : Type} {n : ℕ} (f : ι → ι') (u : inrE fun _ : ι => n) :
    natBd p (elimInr_26 f u) = natBd p u := by
  simp [natBd, elimInr_26]
/-- 用归纳法证明求值恒等式。 -/
theorem polynomialEqEval_6 {S : Type} [CommRing S] {d : ℕ} (m : Matrix (Fin d) (Fin d) S) (w : Fin d → S)
    (x : S)
    (h : m.mulVec w = x • w) (f : Polynomial S) : (Polynomial.aeval m f).mulVec w = f.eval x • w :=
        by
  induction f using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      Polynomial.eval_C]
  | add f g hf hg => rw [map_add, Matrix.add_mulVec, hf, hg, Polynomial.eval_add, add_smul]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← Matrix.mulVec_mulVec, h,
        Matrix.mulVec_smul, ih,
      smul_smul]
    congr 1
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    ring
section Points
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B)
/-- 逐点验证系数恒等式。 -/
theorem derivationEqEval {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S] (c : γ → WittVector p S)
    (x : ι → WittVector p S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (evalAt c x P).coeff 0 =
      eval₂ (Int.castRingHom S) (Sum.elim (fun g => (c g).coeff 0) fun i => (x i).coeff 0) P := by
  have h : (WittVector.constantCoeff (p := p) (R := S)).comp (evalAt c x) =
      eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g).coeff 0) fun i => (x i).coeff 0) := by
    rw [evalAt, MvPolynomial.comp_eval₂Hom]
    congr 1
    · exact RingHom.ext_int _ _
    · funext y
      cases y <;> rfl
  exact DFunLike.congr_fun h P
/-- 逐点验证evalAt恒等式。 -/
theorem derivationEq_38 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → S) (x : ι
    → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : evalAt (fun g => f (c g)) (fun i => f (x i)) P = f (evalAt c x
        P) := by
  rw [evalAt, evalAt, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext y
    cases y <;> rfl
/-- 用外延性验证evalOver恒等式。 -/
theorem polynomialHomEvalGt_2 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → S) (x :
    ι → S)
    (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalOver (fun g => f (c g)) (fun i => f (x i)) (f Θ) a = f (evalOver c x Θ a) := by
  rw [evalOver, evalOver, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (derivationEq_38 f c x)
/-- 改写后证明AevalCond_2。 -/
theorem mapZeroAevalDefGt {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → R} (h : AevalCond_2 I c) : AevalCond_2 I fun g => f (c g)
        := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _
/-- 改写后证明IsPointAux。 -/
theorem isPointGt_2 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : IsPointAux 𝓜 c T Θ v) :
    IsPointAux 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [derivationEq_38]; exact h1.map f, by rw [polynomialHomEvalGt_2, h2, map_zero],
    fun g => by rw [derivationEq_38, polynomialHomEvalGt_2, ← map_mul, h3]⟩
variable (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (c : γ → WittVector p (PFC p))
/-- 逐点定义depthAux_2。 -/
def depthAux_2 : MvPolynomial (γ ⊕ Fin s) ℤ →+* psIdl (PFC p) fun _ : Fin s => n :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0)) fun i => X (elimInr_2 hn
      i))
variable {p n hn c}
/-- 逐点验证ev恒等式。 -/
theorem subfieldEqDerivation {S : Type} [CommRing S] [Algebra (PFC p) S] (T : Pt p (Fin s) S)
    (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    ev (PFC p) (fun _ : Fin s => n) T (depthAux_2 p n hn c P) =
      (evalAt (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T P).coeff 0 := by
  rw [derivationEqEval]
  have h : (ev (PFC p) (fun _ : Fin s => n) T).toRingHom.comp (depthAux_2 p n hn c) =
      eval₂Hom (Int.castRingHom S) (Sum.elim
        (fun g => (WittVector.map (algebraMap (PFC p) S) (c g)).coeff 0) fun i => (T i).coeff 0) :=
            by
    rw [depthAux_2, MvPolynomial.comp_eval₂Hom]
    congr 1
    · exact RingHom.ext_int _ _
    · funext y
      cases y with
      | inl g =>
        simp only [Sum.elim_inl, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      | inr i =>
        simp only [Sum.elim_inr, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact depEqCoeff T _
  exact DFunLike.congr_fun h P
/-- 用外延性验证系数恒等式。 -/
theorem depthEqWittVector {S : Type} [CommRing S] [Algebra (PFC p) S] (T : Pt p (Fin s) S)
    (Θ : WittVector p S) :
    ((𝓜.W.map (depthAux_2 p n hn c)).map (ev (PFC p) (fun _ : Fin s => n) T).toRingHom).eval
        (Θ.coeff 0) =
      (evalOver (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T Θ 𝓜.W).coeff 0 := by
  have h : (ev (PFC p) (fun _ : Fin s => n) T).toRingHom.comp (depthAux_2 p n hn c) =
      (WittVector.constantCoeff (p := p)).comp
        (evalAt (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T) :=
    RingHom.ext fun P => by
      rw [RingHom.comp_apply, RingHom.comp_apply, WittVector.constantCoeff_apply]
      exact subfieldEqDerivation T P
  rw [Polynomial.map_map, h, Polynomial.eval_map, evalOver, ← WittVector.constantCoeff_apply,
    ← Polynomial.hom_eval₂, WittVector.constantCoeff_apply]
end Points
section Universal
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n)
  (c : γ → WittVector p (PFC p))
/-- 由W.map构造polynomialLocalization。 -/
def polynomialLocalization : Polynomial (Localization.Away (depthAux_2 p n hn c 𝓜.dl)) :=
  (𝓜.W.map (depthAux_2 p n hn c)).map (algebraMap _ _)
/-- 由monic.1.map推出hn。 -/
theorem monicAux_4 : (polynomialLocalization 𝓜 hn c).Monic :=
  (𝓜.monic.1.map _).map _
/-- 用外延性验证存在性。 -/
theorem isPointEqAdjoinRoot {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalCondIsUnitCond 𝓜 I) (hc : AevalCond_2
    I c) :
    ∃ (ComapEqSubmCond_2 : Pt p (Fin s) (AdjoinRoot (polynomialLocalization 𝓜 hn c)))
      (wittVectorAdjoinRoot : WittVector p (AdjoinRoot (polynomialLocalization 𝓜 hn c))) (valuationIff_5 : Pt p Φ (AdjoinRoot
               (polynomialLocalization 𝓜 hn c))),
      IsPointAux 𝓜 (fun g => WittVector.map (algebraMap (PFC p) _) (c g)) ComapEqSubmCond_2 wittVectorAdjoinRoot valuationIff_5 ∧
      (∀ P, ev (PFC p) (fun _ : Fin s => n) ComapEqSubmCond_2 P =
        algebraMap _ _ (algebraMap _ (Localization.Away (depthAux_2 p n hn c 𝓜.dl)) P)) ∧
      wittVectorAdjoinRoot.coeff 0 = AdjoinRoot.root _ := by
  classical
  rcases subsingleton_or_nontrivial (AdjoinRoot (polynomialLocalization 𝓜 hn c)) with hA | hA
  · have : Subsingleton (WittVector p (AdjoinRoot (polynomialLocalization 𝓜 hn c))) :=
      ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
    exact ⟨0, 0, 0, ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _
        _⟩,
      fun _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  set A := AdjoinRoot (polynomialLocalization 𝓜 hn c)
  set δ := depthAux_2 p n hn c 𝓜.dl
  have : CharP A p := charP_of_injective_algebraMap (algebraMap (PFC p) A).injective p
  let ι : (psIdl (PFC p) fun _ : Fin s => n) →+* A := (algebraMap (Localization.Away δ) A).comp
      (algebraMap _ _)
  let ComapEqSubmCond_2 : Pt p (Fin s) A := fun i => WittVector.mk p fun j => if h : j < n then ι (X ⟨(i, j), h⟩)
      else 0
  have hTuCore : ∀ P, ev (PFC p) (fun _ : Fin s => n) ComapEqSubmCond_2 P =
      algebraMap _ A (algebraMap (psIdl (PFC p) fun _ : Fin s => n) (Localization.Away δ) P) := by
    have h : ev (PFC p) (fun _ : Fin s => n) ComapEqSubmCond_2 = (IsScalarTower.toAlgHom (PFC p) (Localization.Away
        δ) A).comp
        (IsScalarTower.toAlgHom (PFC p) (psIdl (PFC p) fun _ : Fin s => n) (Localization.Away δ)) := by
      refine MvPolynomial.algHom_ext fun x => ?_
      rw [depEqCoeff]
      simp [ComapEqSubmCond_2, ι, x.2]
      rfl
    exact fun P => DFunLike.congr_fun h P
  let cc : WittVector p A →+* A := WittVector.constantCoeff
  let c' : γ → WittVector p A := fun g => WittVector.map (algebraMap (PFC p) A) (c g)
  have hc' : AevalCond_2 I c' := mapZeroAevalDefGt (WittVector.map (algebraMap (PFC p) A)) hc
  have hc0 : AevalCond_2 I fun g => cc (c' g) := mapZeroAevalDefGt cc hc'
  set D := evalAt c' ComapEqSubmCond_2 𝓜.dl with hD
  have hValEqOne : IsUnit (cc D) := by
    have h := subfieldEqDerivation (hn := hn) (c := c) ComapEqSubmCond_2 𝓜.dl
    rw [hTuCore] at h
    rw [show cc D = D.coeff 0 from rfl, ← h]
    exact (IsLocalization.Away.algebraMap_isUnit δ).map _
  let θ : WittVector p A := WittVector.teichmuller p (AdjoinRoot.root _)
  have hValuePos_26 : θ.coeff 0 = AdjoinRoot.root _ := WittVector.teichmuller_coeff_zero p _
  have hAlgebraMapMvPoly : cc (evalOver c' ComapEqSubmCond_2 θ 𝓜.W) = 0 := by
    have h := depthEqWittVector 𝓜 (hn := hn) (c := c) ComapEqSubmCond_2 θ
    have htRank : (ev (PFC p) (fun _ : Fin s => n) ComapEqSubmCond_2).toRingHom =
        (algebraMap (Localization.Away δ) A).comp (algebraMap _ _) := RingHom.ext hTuCore
    rw [htRank, ← Polynomial.map_map, hValuePos_26] at h
    rw [show cc (evalOver c' ComapEqSubmCond_2 θ 𝓜.W) = (evalOver c' ComapEqSubmCond_2 θ 𝓜.W).coeff 0 from rfl, ← h,
        Polynomial.eval_map,
      AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.eval₂_root (polynomialLocalization 𝓜 hn c)
  have hW' : IsUnit (cc (evalOver c' ComapEqSubmCond_2 θ (Polynomial.derivative 𝓜.W))) := by
    obtain ⟨u, hu⟩ := hValEqOne
    have hptAux := hM A (fun g => cc (c' g)) (fun i => cc (ComapEqSubmCond_2 i)) (cc θ)
      (fun f => evalOver (fun g => cc (c' g)) (fun i => cc (ComapEqSubmCond_2 i)) (cc θ) (𝓜.el f) * ↑u⁻¹) hc0
      (by rw [derivationEq_38, ← hu]; exact u.isUnit) (by rw [polynomialHomEvalGt_2, hAlgebraMapMvPoly])
      (fun f => by rw [derivationEq_38, ← hu, mul_comm, mul_assoc, Units.inv_mul, mul_one])
    rw [← polynomialHomEvalGt_2]
    exact hptAux.1
  let g : Polynomial (WittVector p A) := 𝓜.W.map (evalAt c' ComapEqSubmCond_2)
  obtain ⟨wittVectorAdjoinRoot, hMulLeU, hNatDegreeOnePos⟩ := PolyMonicCond_2.natDegreeAux p A 1 g θ one_pos
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      exact hAlgebraMapMvPoly)
    (by rw [Polynomial.derivative_map, Polynomial.eval_map]; exact hW')
  have hIsUnitEq : IsUnit (D.coeff 0) := hValEqOne
  obtain ⟨u, hu⟩ := hValEqOne
  have key : cc (D * WittVector.teichmuller p (↑u⁻¹ : A) - 1) = 0 := by
    rw [map_sub, map_mul, map_one]
    change cc D * (WittVector.teichmuller p (↑u⁻¹ : A)).coeff 0 - 1 = 0
    rw [WittVector.teichmuller_coeff_zero, ← hu, Units.mul_inv, sub_self]
  obtain ⟨y, hy, -⟩ := PolyMonicCond_2.natDegreeAux p A 1 (Polynomial.C D * Polynomial.X - 1)
    (WittVector.teichmuller p (↑u⁻¹ : A)) one_pos
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, WittVector.zero_coeff]
      exact key)
    (by simpa [Polynomial.derivative_mul] using hIsUnitEq)
  have hDy : D * y = 1 := by
    simpa [sub_eq_zero] using hy
  refine ⟨ComapEqSubmCond_2, wittVectorAdjoinRoot, fun f => y * evalOver c' ComapEqSubmCond_2 wittVectorAdjoinRoot (𝓜.el f),
    ⟨⟨⟨D, y, hDy, by rw [mul_comm]; exact hDy⟩, rfl⟩,
      (by rw [evalOver, ← Polynomial.eval_map]; exact hMulLeU),
      fun f => by rw [← mul_assoc, hDy, one_mul]⟩, hTuCore, ?_⟩
  rw [hNatDegreeOnePos 0 one_pos, hValuePos_26]
/-- 改写后证明Algebra.norm非零。 -/
theorem normNeZero (hδ : depthAux_2 p n hn c 𝓜.dl ≠ 0)
    (ComapEqSubmCond_2 : Pt p (Fin s) (AdjoinRoot (polynomialLocalization 𝓜 hn c)))
    (hTuCore : ∀ P, ev (PFC p) (fun _ : Fin s => n) ComapEqSubmCond_2 P =
      algebraMap _ _ (algebraMap _ (Localization.Away (depthAux_2 p n hn c 𝓜.dl)) P))
    (y : AdjoinRoot (polynomialLocalization 𝓜 hn c))
    (hy : ∀ (Ω : Type) [Field Ω] [Algebra (PFC p) Ω] (ψ : AdjoinRoot (polynomialLocalization 𝓜 hn c) →ₐ[PFC p]
        Ω),
      Function.Injective (ev (PFC p) (fun _ : Fin s => n) fun i => WittVector.map (ψ : _ →+* Ω) (ComapEqSubmCond_2
          i)) →
        ψ y ≠ 0) :
    Algebra.norm (Localization.Away (depthAux_2 p n hn c 𝓜.dl)) y ≠ 0 := by
  classical
  have : IsDomain (Localization.Away (depthAux_2 p n hn c 𝓜.dl)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)
  have pb := AdjoinRoot.powerBasis' (monicAux_4 𝓜 hn c)
  have : Module.Free (Localization.Away (depthAux_2 p n hn c 𝓜.dl)) (AdjoinRoot (polynomialLocalization 𝓜 hn
      c)) := Module.Free.of_basis pb.basis
  have : Module.Finite (Localization.Away (depthAux_2 p n hn c 𝓜.dl)) (AdjoinRoot (polynomialLocalization 𝓜
      hn c)) := Module.Finite.of_basis pb.basis
  let L := Localization (nonZeroDivisors (Localization.Away (depthAux_2 p n hn c 𝓜.dl)))
  let sr5 := Localization (Algebra.algebraMapSubmonoid (AdjoinRoot (polynomialLocalization 𝓜 hn c))
      (nonZeroDivisors (Localization.Away (depthAux_2 p n hn c 𝓜.dl))))
  intro hN
  have hL := Algebra.norm_localization (Localization.Away (depthAux_2 p n hn c 𝓜.dl))
      (nonZeroDivisors (Localization.Away (depthAux_2 p n hn c 𝓜.dl)))
    (Rₘ := L) (Sₘ := sr5) y
  rw [hN, map_zero] at hL
  have hnuCore : ¬ IsUnit (algebraMap (AdjoinRoot (polynomialLocalization 𝓜 hn c)) sr5 y) := fun hu => by
    have := hu.map (Algebra.norm L)
    rw [hL] at this
    exact not_isUnit_zero this
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {algebraMap (AdjoinRoot (polynomialLocalization 𝓜 hn c)) sr5 y})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  let := Ideal.Quotient.field m
  let Ω := AlgebraicClosure (sr5 ⧸ m)
  let ψ : AdjoinRoot (polynomialLocalization 𝓜 hn c) →+* Ω := (algebraMap (sr5 ⧸ m) Ω).comp
      ((Ideal.Quotient.mk m).comp (algebraMap (AdjoinRoot (polynomialLocalization 𝓜 hn c)) sr5))
  have hIdealEq_3 : ψ y = 0 := by
    change algebraMap (sr5 ⧸ m) Ω (Ideal.Quotient.mk m (algebraMap (AdjoinRoot (polynomialLocalization 𝓜 hn
        c)) sr5 y)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.mem_span_singleton_self _)), map_zero]
  let : Algebra (PFC p) Ω := (ψ.comp (algebraMap (PFC p) (AdjoinRoot (polynomialLocalization 𝓜 hn
      c)))).toAlgebra
  let commutesRingHom : AdjoinRoot (polynomialLocalization 𝓜 hn c) →ₐ[PFC p] Ω := { ψ with commutes' := fun r => rfl }
  have htRank : ∀ P, ev (PFC p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (ComapEqSubmCond_2 i)) P =
      ψ (algebraMap _ (AdjoinRoot (polynomialLocalization 𝓜 hn c)) (algebraMap _ (Localization.Away
          (depthAux_2 p n hn c 𝓜.dl)) P)) := fun P => by
    rw [← hTuCore]
    exact (sfE commutesRingHom ComapEqSubmCond_2 P).symm
  have hinj : Function.Injective (ev (PFC p) (fun _ : Fin s => n) fun i => WittVector.map ψ (ComapEqSubmCond_2 i))
      := by
    have h1 : Function.Injective (algebraMap (psIdl (PFC p) fun _ : Fin s => n) (Localization.Away
        (depthAux_2 p n hn c 𝓜.dl))) :=
      IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)
    have h2 : Function.Injective (algebraMap (Localization.Away (depthAux_2 p n hn c 𝓜.dl)) L) :=
      IsLocalization.injective _ le_rfl
    have h3 : Function.Injective ((algebraMap (sr5 ⧸ m) Ω).comp
        ((Ideal.Quotient.mk m).comp (algebraMap L sr5))) := RingHom.injective _
    have h4 : ∀ r, ψ (algebraMap _ (AdjoinRoot (polynomialLocalization 𝓜 hn c)) r) = ((algebraMap (sr5 ⧸ m)
        Ω).comp
        ((Ideal.Quotient.mk m).comp (algebraMap L sr5))) (algebraMap _ L r) := fun r => by
      simp only [ψ, RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply (Localization.Away (depthAux_2 p n hn c 𝓜.dl))
          (AdjoinRoot (polynomialLocalization 𝓜 hn c)) sr5,
        ← IsScalarTower.algebraMap_apply (Localization.Away (depthAux_2 p n hn c 𝓜.dl)) L sr5]
    intro P P' logHt11
    rw [htRank, htRank, h4, h4] at logHt11
    exact h1 (h2 (h3 logHt11))
  exact hy Ω commutesRingHom hinj hIdealEq_3
end Universal
end Arithmetic.V.SubIffFam.WittVectorCond_3
end
end
end

/- P.M77613 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open APF.ResGeo (PFC)
section CharZeroIntermediateFieldCond
variable {γ ι S S' : Type} [CommRing S] [CommRing S']
/-- 化简后证明φ.comp恒等式。 -/
private theorem derivationEq_2 (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (evalAt c x) = evalAt (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evalAt]
  · intro i; cases i <;> simp [evalAt]
/-- 改写后证明evalAt恒等式。 -/
private theorem wittVectorEqDerivation (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (evalAt c x f) = evalAt (φ ∘ c) (φ ∘ x) f := by
  rw [← derivationEq_2]; rfl
/-- 化简后证明evalOver恒等式。 -/
private theorem elimEq (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (evalOver c x Θ a) = evalOver (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [evalOver, Polynomial.hom_eval₂, derivationEq_2]
/-- 改写后证明AevalCond_2。 -/
private theorem mvPolyAeval_2 {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : AevalCond_2 I c) : AevalCond_2 I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]
/-- 改写后证明IsPointAux。 -/
private theorem isPoint {Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (φ : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : TaylorExpansionCore.IsPointAux 𝓜 c T Θ v) :
    TaylorExpansionCore.IsPointAux 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← wittVectorEqDerivation]; exact h1.map φ, by rw [← elimEq, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← wittVectorEqDerivation, ← elimEq, ← map_mul, h3 f]
end CharZeroIntermediateFieldCond
section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
/-- 用归纳法证明幂恒等式。 -/
private theorem wittVectorEq_11 (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm
/-- 用归纳法证明系数恒等式。 -/
private theorem wittVectorEqCoeff_6 [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]
/-- 用归纳法证明两项为零。 -/
private theorem eEqZero [CharP R p] {e u : WittVector p R} (he : e * u = 0)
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
private theorem bEqA [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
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
private theorem isUnitAux_8 [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩
/-- 由f.injective推出CharP。 -/
private theorem charPAux {A : Type} [CommRing A] [Nontrivial A] (f : PFC p →+* A) :
    CharP A p :=
  charP_of_injective_ringHom f.injective p
end Witt
section ModelValRingFieldAdjoinData
variable {C : Type} [CommRing C] (g : Polynomial C)
/-- 由AdjoinRoot.lift构造adjoinRootAlgebraMap_2。 -/
private def adjoinRootAlgebraMap_2 : AdjoinRoot g →+* AdjoinRoot (g.map (algebraMap C (FractionRing C))) :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp (algebraMap C (FractionRing C))) (AdjoinRoot.root _) (by
    rw [← Polynomial.eval₂_map, AdjoinRoot.eval₂_root])
/-- 由lift_of推出AdjoinRoot.of恒等式。 -/
private theorem adjoinRootEq_2 (a : C) :
    adjoinRootAlgebraMap_2 g (AdjoinRoot.of g a) = AdjoinRoot.of _ (algebraMap C (FractionRing C) a) :=
  AdjoinRoot.lift_of _
/-- 改写后证明Function.Injective。 -/
private theorem injectiveAux_89 (hg : g.Monic) : Function.Injective (adjoinRootAlgebraMap_2 g) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective z
  have e : adjoinRootAlgebraMap_2 g (AdjoinRoot.mk g a) =
      AdjoinRoot.mk _ (a.map (algebraMap C (FractionRing C))) := by
    rw [adjoinRootAlgebraMap_2, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.aeval_eq,
      Polynomial.aeval_def, AdjoinRoot.algebraMap_eq]
  rw [e, AdjoinRoot.mk_eq_zero] at hz
  have hm : ((Polynomial.modByMonic a g)).map (algebraMap C (FractionRing C)) = 0 := by
    rw [Polynomial.map_modByMonic (algebraMap C (FractionRing C)) hg]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hg.map _)).mpr hz
  have hm' : (Polynomial.modByMonic a g) = 0 :=
    Polynomial.map_injective _ (IsFractionRing.injective C (FractionRing C))
      (by rw [hm, Polynomial.map_zero])
  exact AdjoinRoot.mk_eq_zero.mpr ((Polynomial.modByMonic_eq_zero_iff_dvd hg).mp hm')
/-- 改写后证明IsReduced。 -/
private theorem isReducedAdjoinRoot {K : Type} [Field K] {h : Polynomial K} (hs : h.Separable) :
    IsReduced (AdjoinRoot h) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := hx
  obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← map_pow, AdjoinRoot.mk_eq_zero] at hm
  rw [AdjoinRoot.mk_eq_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [pow_zero] at hm
    exact hm.trans (one_dvd b)
  · exact (hs.squarefree.dvd_pow_iff_dvd hm0.ne').mp hm
end ModelValRingFieldAdjoinData
section Universal
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} (η : Type) [Fintype η] {s : ℕ}
  (𝓜 : BinGauss γ s Φ B) (c : γ → WittVector p (PFC p))
/-- 由MvPolynomial构造MvPolySubfieldCarrier。 -/
private abbrev MvPolySubfieldCarrier (p s : ℕ) [Fact p.Prime] (η : Type) : Type :=
  MvPolynomial ((Fin s ⊕ η) × ℕ) (PFC p)
/-- 逐点定义coeffAux_3。 -/
private def coeffAux_3 : γ → MvPolySubfieldCarrier p s η := fun g => C ((c g).coeff 0)
/-- 逐点定义arithAux_56。 -/
private def arithAux_56 (p s : ℕ) [Fact p.Prime] : Fin s → MvPolySubfieldCarrier p s η :=
  fun i => X (Sum.inl i, 0)
/-- 以乘积定义mvPolySubfield_2。 -/
private def mvPolySubfield_2 : MvPolySubfieldCarrier p s η :=
  evalAt (coeffAux_3 η (s := s) c) (arithAux_56 η p s) 𝓜.dl * ∏ j : η, X (Sum.inr j, 0)
/-- 由Localization.Away构造该量。 -/
private abbrev LocalizationAwayCarrier_2 : Type := Localization.Away (mvPolySubfield_2 η 𝓜 c)
/-- 由W.map构造polynomialLocalization。 -/
private def polynomialLocalization : Polynomial (LocalizationAwayCarrier_2 η 𝓜 c) :=
  𝓜.W.map ((algebraMap (MvPolySubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c)).comp
    (evalAt (coeffAux_3 η c) (arithAux_56 η p s)))
/-- 由AdjoinRoot构造AdjoinRootCarrier。 -/
private abbrev AdjoinRootCarrier : Type := AdjoinRoot (polynomialLocalization η 𝓜 c)
/-- 由AdjoinRoot.of构造adjoinRootAlgebraMap。 -/
private def adjoinRootAlgebraMap : MvPolySubfieldCarrier p s η →+* AdjoinRootCarrier η 𝓜 c :=
  (AdjoinRoot.of (polynomialLocalization η 𝓜 c)).comp (algebraMap (MvPolySubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c))
/-- 逐点定义wittVector_31。 -/
private def wittVector_31 : γ → WittVector p (AdjoinRootCarrier η 𝓜 c) :=
  fun g => WittVector.map ((adjoinRootAlgebraMap η 𝓜 c).comp C) (c g)
/-- 逐点定义wittVector_32。 -/
private def wittVector_32 : Fin s → WittVector p (AdjoinRootCarrier η 𝓜 c) :=
  fun i => WittVector.mk p fun j => adjoinRootAlgebraMap η 𝓜 c (X (Sum.inl i, j))
/-- 改写后证明eval₂恒等式。 -/
private theorem evalEqEvalDerivation {S : Type} [CommRing S] (μ : LocalizationAwayCarrier_2 η 𝓜 c →+* S) (x : S) :
    (polynomialLocalization η 𝓜 c).eval₂ μ x =
      evalOver ((μ.comp (algebraMap (MvPolySubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c))) ∘ coeffAux_3 η c)
        ((μ.comp (algebraMap (MvPolySubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c))) ∘ arithAux_56 η p s) x 𝓜.W := by
  unfold polynomialLocalization evalOver
  rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, derivationEq_2]
/-- 改写后证明系数为零。 -/
private theorem evalDerivationEqZero :
    evalOver (adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η c) (adjoinRootAlgebraMap η 𝓜 c ∘ arithAux_56 η p s)
      (AdjoinRoot.root (polynomialLocalization η 𝓜 c)) 𝓜.W = 0 := by
  have := evalEqEvalDerivation η 𝓜 c (AdjoinRoot.of (polynomialLocalization η 𝓜 c))
    (AdjoinRoot.root (polynomialLocalization η 𝓜 c))
  rw [AdjoinRoot.eval₂_root] at this
  exact this.symm
/-- 由map推出IsUnit。 -/
private theorem isUnitAux_12 : IsUnit (adjoinRootAlgebraMap η 𝓜 c (mvPolySubfield_2 η 𝓜 c)) :=
  (IsLocalization.Away.algebraMap_isUnit (mvPolySubfield_2 η 𝓜 c)).map (AdjoinRoot.of _)
/-- 改写后证明IsUnit。 -/
private theorem isUnitDerivation :
    IsUnit (adjoinRootAlgebraMap η 𝓜 c (evalAt (coeffAux_3 η (s := s) c) (arithAux_56 η p s) 𝓜.dl)) := by
  have h : IsUnit (adjoinRootAlgebraMap η 𝓜 c (evalAt (coeffAux_3 η (s := s) c) (arithAux_56 η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0))) := isUnitAux_12 η 𝓜 c
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h
/-- 改写后证明IsUnit。 -/
private theorem isUnitInr (j : η) : IsUnit (adjoinRootAlgebraMap η 𝓜 c (X (Sum.inr j, 0))) := by
  have h : IsUnit (adjoinRootAlgebraMap η 𝓜 c (evalAt (coeffAux_3 η (s := s) c) (arithAux_56 η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0))) := isUnitAux_12 η 𝓜 c
  rw [map_mul, map_prod] at h
  exact IsUnit.prod_univ_iff.mp (isUnit_of_mul_isUnit_right h) j
/-- 由mvPolyAeval_2推出AevalCond_2。 -/
private theorem aevalCondCoeff {I : Ideal (MvPolynomial γ ℤ)} (hc : AevalCond_2 I c) :
    AevalCond_2 I (adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η (s := s) c) :=
  mvPolyAeval_2 ((adjoinRootAlgebraMap η 𝓜 c).comp (C.comp WittVector.constantCoeff)) hc
/-- 改写后证明IsUnit。 -/
private theorem isUnitEvalDerivation {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalCondIsUnitCond 𝓜 I)
    (hc : AevalCond_2 I c) :
    IsUnit (evalOver (adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η c) (adjoinRootAlgebraMap η 𝓜 c ∘ arithAux_56 η p s)
      (AdjoinRoot.root (polynomialLocalization η 𝓜 c)) (Polynomial.derivative 𝓜.W)) := by
  have hd :
      IsUnit (evalAt (adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η c) (adjoinRootAlgebraMap η 𝓜 c ∘ arithAux_56 η p s) 𝓜.dl) := by
    rw [← wittVectorEqDerivation]; exact isUnitDerivation η 𝓜 c
  exact (hM _ _ _ _ (fun f => ↑hd.unit⁻¹ * evalOver (adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η c)
    (adjoinRootAlgebraMap η 𝓜 c ∘ arithAux_56 η p s) (AdjoinRoot.root _) (𝓜.el f)) (aevalCondCoeff η 𝓜 c hc) hd
    (evalDerivationEqZero η 𝓜 c) (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1
/-- 改写后证明Separable。 -/
private theorem separableAux_5 {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalCondIsUnitCond 𝓜 I)
    (hc : AevalCond_2 I c) : (polynomialLocalization η 𝓜 c).Separable := by
  have h := isUnitEvalDerivation η 𝓜 c hM hc
  have e : evalOver (adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η c) (adjoinRootAlgebraMap η 𝓜 c ∘ arithAux_56 η p s)
      (AdjoinRoot.root (polynomialLocalization η 𝓜 c)) (Polynomial.derivative 𝓜.W) =
        AdjoinRoot.mk _ (Polynomial.derivative (polynomialLocalization η 𝓜 c)) := by
    have hd : Polynomial.derivative (polynomialLocalization η 𝓜 c) = (Polynomial.derivative 𝓜.W).map
        ((algebraMap (MvPolySubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c)).comp
          (evalAt (coeffAux_3 η c) (arithAux_56 η p s))) :=
      Polynomial.derivative_map _ _
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, AdjoinRoot.algebraMap_eq, hd,
      Polynomial.eval₂_map, ← RingHom.comp_assoc, derivationEq_2]
    rfl
  rw [e] at h
  obtain ⟨u, hu⟩ := h
  obtain ⟨b, hb⟩ := AdjoinRoot.mk_surjective (↑u⁻¹ : AdjoinRoot (polynomialLocalization η 𝓜 c))
  have h1 : AdjoinRoot.mk (polynomialLocalization η 𝓜 c) (Polynomial.derivative (polynomialLocalization η 𝓜 c) * b) =
      AdjoinRoot.mk _ 1 := by
    rw [map_mul, hb, ← hu, Units.mul_inv, map_one]
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_mk.mp h1
  exact ⟨-q, b, by linear_combination hq⟩
/-- 逐点验证constantCoeff恒等式。 -/
private theorem wittVectorEqCoeff_10 :
    WittVector.constantCoeff ∘ wittVector_31 η 𝓜 c = adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η c := by
  funext g; simp [wittVector_31, coeffAux_3, WittVector.map_coeff]
/-- 逐点验证constantCoeff恒等式。 -/
private theorem wittVectorEq_21 :
    WittVector.constantCoeff ∘ wittVector_32 η 𝓜 c = adjoinRootAlgebraMap η 𝓜 c ∘ arithAux_56 η p s := by
  funext i; simp [wittVector_32, arithAux_56]
/-- 由整数约束推出所需的Θ存在。 -/
private theorem wittVectorEqAdjoinRoot {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalCondIsUnitCond 𝓜 I)
    (hc : AevalCond_2 I c) [Nontrivial (AdjoinRootCarrier η 𝓜 c)] :
    ∃ (Θ : WittVector p (AdjoinRootCarrier η 𝓜 c)) (v : Φ → WittVector p (AdjoinRootCarrier η 𝓜 c)),
      Θ.coeff 0 = AdjoinRoot.root (polynomialLocalization η 𝓜 c) ∧
      TaylorExpansionCore.IsPointAux 𝓜 (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) Θ v := by
  have : CharP (AdjoinRootCarrier η 𝓜 c) p := charPAux ((adjoinRootAlgebraMap η 𝓜 c).comp C)
  have oneLeExpExp : ∀ (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (θ : WittVector p (AdjoinRootCarrier η 𝓜 c)),
      (evalOver (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) θ a).coeff 0 =
        evalOver (adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η c) (adjoinRootAlgebraMap η 𝓜 c ∘ arithAux_56 η p s) (θ.coeff 0) a := by
    intro a θ
    have := elimEq WittVector.constantCoeff (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) θ a
    rw [wittVectorEqCoeff_10, wittVectorEq_21] at this
    exact this
  have hat : ∀ f : MvPolynomial (γ ⊕ Fin s) ℤ,
      (evalAt (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) f).coeff 0 =
        evalAt (adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η c) (adjoinRootAlgebraMap η 𝓜 c ∘ arithAux_56 η p s) f := by
    intro f
    have := wittVectorEqDerivation WittVector.constantCoeff (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) f
    rw [wittVectorEqCoeff_10, wittVectorEq_21] at this
    exact this
  obtain ⟨Θ, hΘ, hFrameEq_4⟩ := TaylorExpansionCore.PolyMonicCond_2.natDegreeAux p (AdjoinRootCarrier η 𝓜 c) 1
    (𝓜.W.map (evalAt (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c)))
    (WittVector.teichmuller p (AdjoinRoot.root (polynomialLocalization η 𝓜 c))) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      have h := oneLeExpExp 𝓜.W (WittVector.teichmuller p (AdjoinRoot.root (polynomialLocalization η 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero, evalDerivationEqZero] at h
      exact h)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h := oneLeExpExp (Polynomial.derivative 𝓜.W)
        (WittVector.teichmuller p (AdjoinRoot.root (polynomialLocalization η 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero] at h
      exact (congrArg IsUnit h).mpr (isUnitEvalDerivation η 𝓜 c hM hc))
  have hdl : IsUnit (evalAt (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) 𝓜.dl) := by
    apply isUnitAux_8
    rw [hat, ← wittVectorEqDerivation]
    exact isUnitDerivation η 𝓜 c
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * evalOver (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) Θ (𝓜.el f),
    (hFrameEq_4 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
/-- 改写后证明所需的u存在。 -/
private theorem wittVectorEqInr [Nontrivial (AdjoinRootCarrier η 𝓜 c)] :
    ∃ u : η → (WittVector p (AdjoinRootCarrier η 𝓜 c))ˣ,
      ∀ j k, (u j : WittVector p (AdjoinRootCarrier η 𝓜 c)).coeff k = adjoinRootAlgebraMap η 𝓜 c (X (Sum.inr j, k)) := by
  have : CharP (AdjoinRootCarrier η 𝓜 c) p := charPAux ((adjoinRootAlgebraMap η 𝓜 c).comp C)
  refine ⟨fun j => (isUnitAux_8
    (x := WittVector.mk p fun k => adjoinRootAlgebraMap η 𝓜 c (X (Sum.inr j, k)))
    (by rw [WittVector.coeff_mk]; exact isUnitInr η 𝓜 c j)).unit, fun j k => ?_⟩
  rw [IsUnit.unit_spec, WittVector.coeff_mk]
end Universal
section Point
variable {p : ℕ} [Fact p.Prime] {Φ η : Type}
/-- 改写后证明ev恒等式。 -/
private theorem depEqEval {ι S S' : Type} [CommRing S] [CommRing S'] [Algebra (PFC p) S'] {dep : ι → ℕ}
    (f : PFC p →+* S) (φ : S →+* S') (hf : algebraMap (PFC p) S' = φ.comp f) (z : Pt p ι S)
    (Q : psIdl (PFC p) dep) :
    ev (PFC p) dep (fun l => WittVector.map φ (z l)) Q =
      φ (eval₂ f (fun w => (z w.1.1).coeff w.1.2) Q) := by
  rw [MvPolynomial.eval₂_comp_left, ← hf]
  simp [ev, MvPolynomial.aeval_def, WittVector.map_coeff, Function.comp_def]
/-- 逐点验证WittVector.map恒等式。 -/
private theorem wittVectorEqElim {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A')
    (v : Pt p Φ A) (u : η → (WittVector p A)ˣ) :
    (fun l => WittVector.map φ (Sum.elim v (Sum.elim (fun j => (u j : WittVector p A))
      fun j => ((u j)⁻¹ : (WittVector p A)ˣ)) l)) =
    Sum.elim (fun f => WittVector.map φ (v f))
      (Sum.elim (fun j => (Units.map (WittVector.map φ).toMonoidHom (u j) : WittVector p A'))
        fun j => ((Units.map (WittVector.map φ).toMonoidHom (u j))⁻¹ : (WittVector p A')ˣ)) := by
  funext l
  rcases l with f | j | j <;> simp
end Point
section FilterCond
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} (η : Type) [Fintype η] {s : ℕ}
  (𝓜 : BinGauss γ s Φ Unit) (c : γ → WittVector p (PFC p))
/-- 用反证法证明所需的F存在。 -/
private theorem injectiveNeZero_4 {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalCondIsUnitCond 𝓜 I)
    (hc : AevalCond_2 I c) {z : AdjoinRootCarrier η 𝓜 c} (hz : z ≠ 0) :
    ∃ (F : Type) (_ : Field F) (ψ : AdjoinRootCarrier η 𝓜 c →+* F),
      Function.Injective (ψ.comp (adjoinRootAlgebraMap η 𝓜 c)) ∧ ψ z ≠ 0 := by
  have hd : mvPolySubfield_2 η 𝓜 c ≠ 0 := by
    intro h
    have hsub : Subsingleton (LocalizationAwayCarrier_2 η 𝓜 c) :=
      IsLocalization.subsingleton (M := Submonoid.powers (mvPolySubfield_2 η 𝓜 c)) ⟨1, by simp [h]⟩
    apply hz
    have h10Aux : (1 : AdjoinRootCarrier η 𝓜 c) = 0 := by
      rw [← map_one (AdjoinRoot.of (polynomialLocalization η 𝓜 c)),
        ← map_zero (AdjoinRoot.of (polynomialLocalization η 𝓜 c)), Subsingleton.elim (1 : LocalizationAwayCarrier_2 η 𝓜 c) 0]
    rw [← mul_one z, h10Aux, mul_zero]
  have : IsDomain (LocalizationAwayCarrier_2 η 𝓜 c) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  have hρ := injectiveAux_89 (polynomialLocalization η 𝓜 c) (𝓜.monic.1.map _)
  have hred := isReducedAdjoinRoot
    (h := (polynomialLocalization η 𝓜 c).map (algebraMap _ (FractionRing (LocalizationAwayCarrier_2 η 𝓜 c))))
    (separableAux_5 η 𝓜 c hM hc).map
  have hz' : adjoinRootAlgebraMap_2 (polynomialLocalization η 𝓜 c) z ≠ 0 := fun h =>
    hz (hρ (h.trans (map_zero _).symm))
  obtain ⟨Q, hQ, hzQ⟩ : ∃ Q : Ideal (AdjoinRoot ((polynomialLocalization η 𝓜 c).map
      (algebraMap _ (FractionRing (LocalizationAwayCarrier_2 η 𝓜 c))))), Q.IsPrime ∧
        adjoinRootAlgebraMap_2 (polynomialLocalization η 𝓜 c) z ∉ Q := by
    by_contra h
    push Not at h
    have hn : adjoinRootAlgebraMap_2 (polynomialLocalization η 𝓜 c) z ∈ nilradical _ := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      exact fun Q hQ => h Q hQ
    exact hz' (hred.eq_zero _ (mem_nilradical.mp hn))
  let L := AdjoinRoot ((polynomialLocalization η 𝓜 c).map (algebraMap _ (FractionRing (LocalizationAwayCarrier_2 η 𝓜 c))))
  let κ : L →+* FractionRing (L ⧸ Q) :=
    (algebraMap (L ⧸ Q) (FractionRing (L ⧸ Q))).comp (Ideal.Quotient.mk Q)
  refine ⟨FractionRing (L ⧸ Q), inferInstance, κ.comp (adjoinRootAlgebraMap_2 (polynomialLocalization η 𝓜 c)), ?_, ?_⟩
  · have e : ∀ a, (κ.comp (adjoinRootAlgebraMap_2 (polynomialLocalization η 𝓜 c))).comp (adjoinRootAlgebraMap η 𝓜 c) a =
        (κ.comp (AdjoinRoot.of _)) (algebraMap (LocalizationAwayCarrier_2 η 𝓜 c) (FractionRing (LocalizationAwayCarrier_2 η 𝓜 c))
          (algebraMap (MvPolySubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c) a)) := fun a => by
      simp only [adjoinRootAlgebraMap, RingHom.comp_apply]
      exact congrArg κ (adjoinRootEq_2 _ _)
    intro a b h
    rw [e, e] at h
    exact IsLocalization.injective (M := Submonoid.powers (mvPolySubfield_2 η 𝓜 c)) (LocalizationAwayCarrier_2 η 𝓜 c)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
      (IsFractionRing.injective (LocalizationAwayCarrier_2 η 𝓜 c) (FractionRing (LocalizationAwayCarrier_2 η 𝓜 c))
        ((κ.comp (AdjoinRoot.of _)).injective h))
  · intro h
    apply hzQ
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact IsFractionRing.injective (L ⧸ Q) (FractionRing (L ⧸ Q)) (h.trans (map_zero _).symm)
/-- 逐点验证系数为零。 -/
private theorem evalEqZero_68 {n : ℕ} (P : MatCoeffCarrier (PFC p) n (Φ ⊕ η ⊕ η))
    (hgen : ∀ (Ω : Type) [Field Ω] [Algebra (PFC p) Ω] T Θ (v : Pt p Φ Ω)
      (u : η → (WittVector p Ω)ˣ), IsPointWittVectorCond 𝓜 p c T Θ v →
      Function.Injective (ev (PFC p) (fun _ : Fin s => n) T) →
      ev (PFC p) _ (Sum.elim v (Sum.elim (fun j => u j)
        fun j => ((u j)⁻¹ : (WittVector p Ω)ˣ))) P = 0)
    {wittVector_122 : WittVector p (AdjoinRootCarrier η 𝓜 c)} {elimInr_9 : Φ → WittVector p (AdjoinRootCarrier η 𝓜 c)}
    (hU : TaylorExpansionCore.IsPointAux 𝓜 (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) wittVector_122 elimInr_9)
    (spanUniv_9 : η → (WittVector p (AdjoinRootCarrier η 𝓜 c))ˣ) {F : Type} [Field F] (ψ : AdjoinRootCarrier η 𝓜 c →+* F)
    (hψ : Function.Injective (ψ.comp (adjoinRootAlgebraMap η 𝓜 c))) :
    ψ (eval₂ ((adjoinRootAlgebraMap η 𝓜 c).comp C) (fun w => (Sum.elim elimInr_9 (Sum.elim
      (fun j => (spanUniv_9 j : WittVector p _)) fun j => ((spanUniv_9 j)⁻¹ : (WittVector p (AdjoinRootCarrier η 𝓜 c))ˣ))
        w.1.1).coeff w.1.2) P) = 0 := by
  let _ : Algebra (PFC p) F := (ψ.comp ((adjoinRootAlgebraMap η 𝓜 c).comp C)).toAlgebra
  let emb : inrE (fun _ : Fin s => n) → (Fin s ⊕ η) × ℕ := fun w => (Sum.inl w.1.1, w.1.2)
  have hembAux : Function.Injective emb := by
    intro a b h
    simp only [emb, Prod.mk.injEq, Sum.inl.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  have htRank : ∀ Q' : MatCoeffCarrier (PFC p) n (Fin s),
      ev (PFC p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (wittVector_32 η 𝓜 c i)) Q' =
        ψ (adjoinRootAlgebraMap η 𝓜 c (rename emb Q')) := by
    intro Q'
    rw [depEqEval ((adjoinRootAlgebraMap η 𝓜 c).comp C) ψ rfl]
    congr 1
    calc eval₂ ((adjoinRootAlgebraMap η 𝓜 c).comp C) (fun w => (wittVector_32 η 𝓜 c w.1.1).coeff w.1.2) Q'
        = eval₂ ((adjoinRootAlgebraMap η 𝓜 c).comp C) ((adjoinRootAlgebraMap η 𝓜 c ∘ X) ∘ emb) Q' := rfl
      _ = eval₂ ((adjoinRootAlgebraMap η 𝓜 c).comp C) (adjoinRootAlgebraMap η 𝓜 c ∘ X) (rename emb Q') :=
        (eval₂_rename _ _ _ _).symm
      _ = adjoinRootAlgebraMap η 𝓜 c (eval₂ C X (rename emb Q')) := (eval₂_comp_left _ _ _ _).symm
      _ = adjoinRootAlgebraMap η 𝓜 c (rename emb Q') := by rw [eval₂_eta]
  have hinj : Function.Injective
      (ev (PFC p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (wittVector_32 η 𝓜 c i))) := by
    intro a b h
    rw [htRank, htRank] at h
    exact rename_injective emb hembAux (hψ h)
  have hptAux := isPoint 𝓜 (WittVector.map ψ) hU
  have e1 : WittVector.map ψ ∘ wittVector_31 η 𝓜 c =
      fun g => WittVector.map (algebraMap (PFC p) F) (c g) := by
    funext g; ext j; simp [wittVector_31, WittVector.map_coeff, RingHom.algebraMap_toAlgebra]
  rw [e1] at hptAux
  have h0 := hgen F (fun i => WittVector.map ψ (wittVector_32 η 𝓜 c i)) (WittVector.map ψ wittVector_122)
    (fun f => WittVector.map ψ (elimInr_9 f))
    (fun j => Units.map (WittVector.map ψ).toMonoidHom (spanUniv_9 j)) hptAux hinj
  rw [← wittVectorEqElim, depEqEval ((adjoinRootAlgebraMap η 𝓜 c).comp C) ψ rfl] at h0
  exact h0
end FilterCond
/-- 用反证法证明ModelPrimeCond_2。 -/
theorem subsingletonOrNontrivial : ModelPrimeCond_2 := by
  intro γ Φ η _ s 𝓜 I hM p _ n c P hc _ hgen S _ _ T Θ v u hptAux
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  have : CharP S p := charPAux (algebraMap (PFC p) S)
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (PFC p) S) (c g)
  have hpt' : TaylorExpansionCore.IsPointAux 𝓜 cS T Θ v := hptAux
  let β₀ : MvPolySubfieldCarrier p s η →+* S := eval₂Hom (algebraMap (PFC p) S) fun ijA =>
    (Sum.elim T (fun j => (u j : WittVector p S)) ijA.1).coeff ijA.2
  have integerAux_18 : β₀ ∘ coeffAux_3 η (s := s) c = WittVector.constantCoeff ∘ cS := by
    funext g; simp [β₀, coeffAux_3, cS, WittVector.map_coeff]
  have hCStrictBound : β₀ ∘ arithAux_56 η p s = WittVector.constantCoeff ∘ T := by
    funext i; simp [β₀, arithAux_56]
  have hSqrtBound_3 : IsUnit (β₀ (mvPolySubfield_2 η 𝓜 c)) := by
    change IsUnit (β₀ (evalAt (coeffAux_3 η (s := s) c) (arithAux_56 η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0)))
    rw [map_mul, wittVectorEqDerivation, integerAux_18, hCStrictBound, ← wittVectorEqDerivation, map_prod]
    refine (hpt'.1.map _).mul (IsUnit.prod_univ_iff.mpr fun j => ?_)
    have := (u j).isUnit.map (WittVector.constantCoeff (p := p) (R := S))
    simpa [β₀] using this
  let μ : LocalizationAwayCarrier_2 η 𝓜 c →+* S := IsLocalization.Away.lift (mvPolySubfield_2 η 𝓜 c) hSqrtBound_3
  have hμ : μ.comp (algebraMap (MvPolySubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c)) = β₀ :=
    IsLocalization.Away.lift_comp _ hSqrtBound_3
  have oneLeExpExp : (polynomialLocalization η 𝓜 c).eval₂ μ (Θ.coeff 0) = 0 := by
    rw [evalEqEvalDerivation, hμ, integerAux_18, hCStrictBound]
    have := elimEq WittVector.constantCoeff cS T Θ 𝓜.W
    rw [hpt'.2.1, map_zero] at this
    exact this.symm
  let φ : AdjoinRootCarrier η 𝓜 c →+* S := AdjoinRoot.lift μ (Θ.coeff 0) oneLeExpExp
  have hφ : ∀ a, φ (adjoinRootAlgebraMap η 𝓜 c a) = β₀ a := fun a => by
    simp only [φ, adjoinRootAlgebraMap, RingHom.comp_apply, AdjoinRoot.lift_of]
    exact RingHom.congr_fun hμ a
  have : Nontrivial (AdjoinRootCarrier η 𝓜 c) := φ.domain_nontrivial
  obtain ⟨wittVector_122, elimInr_9, hFrameEq_4, hU⟩ := wittVectorEqAdjoinRoot η 𝓜 c hM hc
  obtain ⟨spanUniv_9, hUBound_3⟩ := wittVectorEqInr η 𝓜 c
  have hP : WittVector.map φ ∘ wittVector_31 η 𝓜 c = cS := by
    funext g; ext j; simp [wittVector_31, cS, WittVector.map_coeff, hφ, β₀]
  have hC : WittVector.map φ ∘ wittVector_32 η 𝓜 c = T := by
    funext i; ext j; simp [wittVector_32, WittVector.map_coeff, hφ, β₀]
  have hS' := isPoint 𝓜 (WittVector.map φ) hU
  rw [hP, hC] at hS'
  have hΘ : WittVector.map φ wittVector_122 = Θ := by
    refine bEqA (𝓜.W.map (evalAt cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact hpt'.2.1
    · rw [Polynomial.eval_map]; exact hS'.2.1
    · simp only [WittVector.map_coeff, hFrameEq_4, φ, AdjoinRoot.lift_root]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have hcSCore : AevalCond_2 I cS := mvPolyAeval_2 (WittVector.map (algebraMap (PFC p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v hcSCore hpt'.1 hpt'.2.1 hpt'.2.2).1).map
        WittVector.constantCoeff
  have hvAux : (fun f => WittVector.map φ (elimInr_9 f)) = v := by
    funext f
    apply hpt'.1.mul_left_cancel
    rw [hpt'.2.2 f]
    have := hS'.2.2 f
    rw [hΘ] at this
    exact this
  have hu : ∀ j, Units.map (WittVector.map φ).toMonoidHom (spanUniv_9 j) = u j := fun j => by
    ext k
    simp [WittVector.map_coeff, hUBound_3, hφ, β₀]
  have hf : algebraMap (PFC p) S = φ.comp ((adjoinRootAlgebraMap η 𝓜 c).comp C) := by
    ext k; simp [hφ, β₀]
  have e : (Sum.elim v (Sum.elim (fun j => (u j : WittVector p S))
      fun j => ((u j)⁻¹ : (WittVector p S)ˣ)) : Pt p (Φ ⊕ η ⊕ η) S) =
      fun l => WittVector.map φ (Sum.elim elimInr_9 (Sum.elim (fun j => (spanUniv_9 j : WittVector p _))
        fun j => ((spanUniv_9 j)⁻¹ : (WittVector p (AdjoinRootCarrier η 𝓜 c))ˣ)) l) := by
    rw [wittVectorEqElim, hvAux]
    simp only [hu]
  rw [e, depEqEval ((adjoinRootAlgebraMap η 𝓜 c).comp C) φ hf _ P]
  refine (congrArg φ ?_).trans (map_zero φ)
  by_contra hz
  obtain ⟨F, _, ψ, hψ, hDivNeZeroDistinct_2⟩ := injectiveNeZero_4 η 𝓜 c hM hc hz
  exact hDivNeZeroDistinct_2 (evalEqZero_68 η 𝓜 c P hgen hU spanUniv_9 ψ hψ)
end Arithmetic.V.SubIffFam
end
end
end

/- P.M92161 -/
/- 估计本原元与范数形式所需的参数。 -/
section
noncomputable section
namespace Arithmetic.VariantsCore.MemSingletonMulMulHeightFunProdEq
open NumberField Module Height
open scoped nonZeroDivisors
namespace NumberFieldAbcStatementCond
variable {F : Type} [Field F] [NumberField F]
/-- 逐点定义elimAux_116。 -/
def elimAux_116 {ι : Type} (s : Finset ι) (x : ι → F) : Option s → F :=
  fun o => o.elim 1 fun i => x i
/-- 逐点验证mulHeight的上界。 -/
theorem mulHeightBoundAux_4 {ι : Type} (s : Finset ι) (x : ι → F) :
    mulHeight (elimAux_116 s x) ≤ ∏ i ∈ s, mulHeight₁ (x i) := by
  classical
  let T : (s → Fin 2) → F := fun f => ∏ i : s, ![x i, 1] (f i)
  let g : Option s → (s → Fin 2) := fun o => o.elim (fun _ => 1) fun i j => if j = i then 0 else 1
  have hT : mulHeight T = ∏ i : s, mulHeight ![x i, 1] := by
    refine mulHeight_fun_prod_eq (x := fun i : s => ![x i, 1]) fun i h => ?_
    simpa using congrFun h 1
  have hg : elimAux_116 s x = T ∘ g := by
    funext o
    rcases o with _ | i
    · simp [elimAux_116, T, g]
    · simp only [elimAux_116, Option.elim_some, Function.comp_apply, T, g]
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
  rw [hg, ← Finset.prod_coe_sort s]
  calc mulHeight (T ∘ g) ≤ mulHeight T := mulHeight_comp_le g T
    _ = ∏ i : s, mulHeight₁ (x i) := by rw [hT]; simp [mulHeight₁_eq_mulHeight]
/-- 用归纳法证明所需的n存在。 -/
theorem isIntegralPos {ι : Type} (s : Finset ι) (x : ι → F) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ i ∈ s, IsIntegral ℤ ((n : F) * x i) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a s ha ih =>
    obtain ⟨n, hn, h⟩ := ih
    obtain ⟨m, hm, -, charZeroSubEqZero⟩ := NumberField.exists_nat_le_mulHeight₁ (x a)
    have hnatCore : ∀ k : ℕ, IsIntegral ℤ (k : F) := fun k => by
      simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ F k))
    refine ⟨m * n, mul_ne_zero hm hn, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have e : ((m * n : ℕ) : F) * x i = (n : F) * ((m : F) * x i) := by push_cast; ring
      rw [e]
      exact (hnatCore n).mul charZeroSubEqZero
    · have e : ((m * n : ℕ) : F) * x i = (m : F) * ((n : F) * x i) := by push_cast; ring
      rw [e]
      exact (hnatCore m).mul (h i hi)
/-- 由house推出共轭绝对值的上界。 -/
theorem houseLeB {a : F} {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w a ≤ B) :
    house a ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this
/-- 由线性关系推出localHeight的上界。 -/
theorem logBound_74 {a : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : ∀ w : InfinitePlace F, w (a : F) ≤ B) :
    modularCard.localHeight a ≤ Real.log B :=
  Real.log_le_log (by positivity) (max_le hB (houseLeB (by linarith) h))
/-- 由div_nonneg推出logRootDiscriminant非负。 -/
theorem valueNonneg_11 : 0 ≤ AllDegreesForm.logRootDiscriminant F := by
  unfold AllDegreesForm.logRootDiscriminant
  refine div_nonneg (Real.log_nonneg ?_) (by positivity)
  have := Int.one_le_abs (NumberField.discr_ne_zero F)
  exact_mod_cast this
/-- 由多项式不等式推出维数至少为一。 -/
theorem oneBound_102 : 1 ≤ AllDegreesForm.finrankExp F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (AllDegreesForm.logRootDiscriminant F) := Real.one_le_exp valueNonneg_11
  unfold AllDegreesForm.finrankExp
  nlinarith [mul_le_mul hd hd zero_le_one (by linarith)]
/-- 由多项式不等式推出对数的上界。 -/
theorem logLeMul_8 : Real.log (3 * AllDegreesForm.finrankExp F) ≤
    2 * AllDegreesForm.cfAux_2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ AllDegreesForm.logRootDiscriminant F := valueNonneg_11
  have hl : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h6Aux : Real.log 6 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have e : Real.log (3 * AllDegreesForm.finrankExp F) =
      Real.log 6 + 2 * Real.log (finrank ℚ F) + AllDegreesForm.logRootDiscriminant F := by
    unfold AllDegreesForm.finrankExp
    rw [show 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (AllDegreesForm.logRootDiscriminant F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (AllDegreesForm.logRootDiscriminant F) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
    push_cast; ring
  rw [e]
  unfold AllDegreesForm.cfAux_2
  nlinarith [mul_nonneg hl hL]
/-- 逐点验证乘积恒等式。 -/
theorem finrankEqMulHeight {ι : Type} (s : Finset ι) (x : ι → F) {n : ℕ} (hn : n ≠ 0)
    (y : Option s → 𝓞 F)
    (hy : ∀ o, (y o : F) = n * elimAux_116 s x o) :
    (n : ℝ) ^ finrank ℚ F * ∏ w : InfinitePlace F, (⨆ o, w (elimAux_116 s x o)) ^ w.mult =
      mulHeight (elimAux_116 s x) * (Ideal.span (Set.range y)).absNorm := by
  have hn' : (n : F) ≠ 0 := by exact_mod_cast hn
  have hy0 : y ≠ 0 := fun h => by
    have := hy none
    rw [h] at this
    simp [elimAux_116] at this
    exact hn' this.symm
  have key := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy0
  have hyz : (fun o => (y o : F)) = (n : F) • elimAux_116 s x := by funext o; simp [hy]
  have hNeA : (fun o => (y o : F)) ≠ 0 := fun h => hy0 (by funext o; simpa using congrFun h o)
  have hm := NumberField.mulHeight_eq hNeA
  rw [hyz, mulHeight_smul_eq_mulHeight _ hn'] at hm
  have hw : ∀ w : InfinitePlace F, (⨆ o, w (y o : F)) = n * ⨆ o, w (elimAux_116 s x o) := by
    intro w
    simp_rw [hy, map_mul, InfinitePlace.map_natCast]
    exact (Real.mul_iSup_of_nonneg (Nat.cast_nonneg n) _).symm
  rw [hm, mul_assoc, mul_comm (∏ᶠ v : FinitePlace F, _), key, mul_one]
  simp_rw [hw, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq]
/-- 改写后证明绝对范数恒等式。 -/
theorem fractionalIdealEqFinrank (n : ℕ) (A : Ideal (𝓞 F)) :
    ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F)⁻¹) *
      (A : FractionalIdeal (𝓞 F)⁰ F))⁻¹ : ℚ) : ℝ) = (n : ℝ) ^ finrank ℚ F / A.absNorm := by
  rw [map_inv₀, map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm,
    show ((n : F)⁻¹) = algebraMap ℚ F ((n : ℚ)⁻¹) by simp, Algebra.norm_algebraMap,
    abs_of_nonneg (by positivity)]
  push_cast
  rw [mul_inv, inv_pow, inv_inv, div_eq_mul_inv]
end NumberFieldAbcStatementCond
open NumberFieldAbcStatementCond in
/-- 清分母后证明AllDegreesFormCond。 -/
theorem hnElim : AllDegreesFormCond := by
  intro hE F _ _ ι s x
  classical
  obtain ⟨n, hn, hint⟩ := isIntegralPos s x
  have hn' : (n : F) ≠ 0 := by exact_mod_cast hn
  set z := elimAux_116 s x
  have hzint : ∀ o, IsIntegral ℤ ((n : F) * z o) := by
    rintro (_ | i)
    · simpa [z, elimAux_116] using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ F n))
    · exact hint i i.2
  let y : Option s → 𝓞 F := fun o => ⟨(n : F) * z o, hzint o⟩
  have hy : ∀ o, (y o : F) = n * z o := fun o => rfl
  set A := Ideal.span (Set.range y)
  have hA0Core : A ≠ ⊥ := by
    intro h
    have hmem : y none ∈ A := Ideal.subset_span ⟨none, rfl⟩
    rw [h, Ideal.mem_bot] at hmem
    have := hy none
    rw [hmem] at this
    simp [z, elimAux_116] at this
    exact hn' this.symm
  set J : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton _ ((n : F)⁻¹) *
      (A : FractionalIdeal (𝓞 F)⁰ F) with hJA
  have hJ0Aux : J ≠ 0 := by
    rw [hJA]
    refine mul_ne_zero (by rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]; exact
                             inv_ne_zero hn') ?_
    exact (FractionalIdeal.coeIdeal_ne_zero).2 hA0Core
  have hzJ : ∀ o, z o ∈ J := fun o => by
    refine FractionalIdeal.mem_singleton_mul.2
        ⟨(y o : F), (FractionalIdeal.mem_coeIdeal _).2 ⟨y o, Ideal.subset_span ⟨o, rfl⟩, rfl⟩, ?_⟩
    rw [hy, ← mul_assoc, inv_mul_cancel₀ hn', one_mul]
  set M : InfinitePlace F → ℝ := fun w => ⨆ o, w (z o) with hM
  have hMle : ∀ w o, w (z o) ≤ M w := fun w o =>
      le_ciSup (f := fun o => w (z o)) (Set.finite_range _).bddAbove o
  have hM1 : ∀ w, 1 ≤ M w := fun w => by simpa [z, elimAux_116] using hMle w none
  set H := ∑ i ∈ s, AbcStatement.ht (x i) with hH
  set N : InfinitePlace F → ℝ := fun w => Real.exp H / M w with hN
  have hNpos : ∀ w, 0 < N w := fun w => div_pos (Real.exp_pos H) (by linarith [hM1 w])
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  have hexpAux : Real.exp H ^ finrank ℚ F = ∏ i ∈ s, mulHeight₁ (x i) := by
    rw [← Real.exp_nat_mul, hH, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [AbcStatement.ht, mul_div_cancel₀ _ (by positivity), logHeight₁, Real.exp_log (mulHeight₁_pos _)]
  have hnorm : ((FractionalIdeal.absNorm J⁻¹ : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    rw [hJA, fractionalIdealEqFinrank]
    have hP : 0 < ∏ w : InfinitePlace F, M w ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (by linarith [hM1 w]) _
    have hNoetherian : (0 : ℝ) < A.absNorm := by
      exact_mod_cast Nat.pos_of_ne_zero fun h => hA0Core (Ideal.absNorm_eq_zero_iff.1 h)
    have hprodA : ∏ w, N w ^ w.mult = Real.exp H ^ finrank ℚ F / ∏ w : InfinitePlace F,
        M w ^ w.mult := by
      simp_rw [hN, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
          InfinitePlace.sum_mult_eq]
    rw [hprodA, div_le_div_iff₀ hNoetherian hP, finrankEqMulHeight s x hn y hy, hexpAux]
    exact mul_le_mul_of_nonneg_right (mulHeightBoundAux_4 s x) hNoetherian.le
  obtain ⟨u, hu, hbdAux⟩ := hE F J⁻¹ N (inv_ne_zero hJ0Aux) hNpos hnorm
  have hIntegrableEq_2 : ∀ o, ∃ b : 𝓞 F, (b : F) = u * z o := fun o => by
    obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff _).1
        (((FractionalIdeal.mem_inv_iff hJ0Aux).1 hu) (z o) (hzJ o))
    exact ⟨b, hb⟩
  choose b hb using hIntegrableEq_2
  have hμ : 1 ≤ AllDegreesForm.finrankExp F := oneBound_102
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ =>
      div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hwu : ∀ w : InfinitePlace F, w u * M w ≤ 3 * AllDegreesForm.finrankExp F * Real.exp H :=
      fun w => by
    have hM0Aux : 0 < M w := by linarith [hM1 w]
    calc w u * M w ≤ 3 * AllDegreesForm.finrankExp F * N w * M w :=
          mul_le_mul_of_nonneg_right (hbdAux w).2 hM0Aux.le
      _ = 3 * AllDegreesForm.finrankExp F * Real.exp H := by rw [hN]; field_simp
  have hB1 : 1 ≤ 3 * AllDegreesForm.finrankExp F * Real.exp H := by
    nlinarith [Real.one_le_exp hH]
  have diffExp : Real.log (3 * AllDegreesForm.finrankExp F * Real.exp H) ≤
      H + 2 * AllDegreesForm.cfAux_2 F := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
    linarith [logLeMul_8 (F := F)]
  have hb0Aux : (b none : F) = u := by rw [hb]; simp [z, elimAux_116]
  refine ⟨b none, fun i => if h : i ∈ s then b (some ⟨i, h⟩) else 0, ?_, ?_, ?_⟩
  · intro h0
    have hu0 : u = 0 := by rw [← hb0Aux, h0]; simp
    let w : InfinitePlace F := Classical.arbitrary _
    have := (hbdAux w).1
    rw [hu0, map_zero] at this
    exact absurd this (not_le.2 (mul_pos (by linarith) (hNpos w)))
  · refine (logBound_74 hB1 fun w => ?_).trans diffExp
    rw [hb0Aux]
    exact (le_mul_of_one_le_right (by positivity) (hM1 w)).trans (hwu w)
  · intro i hi
    simp only [hi, dite_true]
    have hxi : (b (some ⟨i, hi⟩) : F) = u * x i := by rw [hb]; simp [z, elimAux_116]
    refine ⟨by rw [hxi, hb0Aux], (logBound_74 hB1 fun w => ?_).trans diffExp⟩
    rw [hxi, map_mul]
    have := hMle w (some ⟨i, hi⟩)
    simp only [z, elimAux_116, Option.elim_some] at this
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans (hwu w)
end Arithmetic.VariantsCore.MemSingletonMulMulHeightFunProdEq
end
end
