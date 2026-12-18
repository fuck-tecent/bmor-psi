import Conjectures.Goldbach.AlreadSumProduct.BlowupSubstitution
import Conjectures.Goldbach.AlreadSumProduct.CharacteristicPElimination2
import Conjectures.Goldbach.AlreadSumProduct.CharacteristicPElimination4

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

/-! 控制局部坐标代换产生的次数变化。 -/

/- P.M56476 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
open Fintype (card)
section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
/-- 取值为 p ^ j * (m + 1 - j)。 -/ def depAux_2 (j : ℕ) : ℕ := p ^ j * (m + 1 - j)
/-- 限制 w 的上界。 -/ def HermiteH {ι S : Type} [CommRing S] (w : ℕ) (P : psIdl S fun _ : ι => m + 1) : Prop :=
  ∀ a ∈ P.support, w ≤ Finsupp.weight (fun v => depAux_2 p m v.1.2) a
/-- 用和定义 zRange。 -/ def zRange {ι S : Type} [CommRing S] (w : ℕ) (P : psIdl S fun _ : ι => m + 1) : psIdl S fun _ : ι => m + 1 :=
  weightedHomogeneousComponent (fun v => depAux_2 p m v.1.2) w P
/-- 用代入值定义 degNeEval。 -/ def degNeEval {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) :
    (psIdl S fun _ : ι => m + 1) →ₐ[S] psIdl S fun _ : κ => m + 1 :=
  aeval fun v => ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩
/-- 用代入值定义 shift。 -/ def shift {ι K S : Type} [Field K] [CommRing S] [Algebra K S] (x : Pt p ι S) (Q : MatCoeffCarrier K (m + 1) ι) :
    psIdl S fun _ : ι => m + 1 := ev K _ (Pt.map (C : S →+* psIdl S fun _ : ι => m + 1) x + aevalId p _ S) Q
/-- 规定 HermiteH 的适用条件。 -/ def EffectiveCurveHeights {ι κ S : Type} [Fintype κ] [CommRing S] (x : Pt p ι S) (J : ι → κ → S)
    (x' : Pt p ι (psIdl S fun _ : κ => m + 1)) : Prop := ∀ v : inrE fun _ : ι => m + 1, HermiteH p m (depAux_2 p m v.1.2 + 1)
  ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2 - degNeEval p m J (X v))
/-- 要求存在 x' 使 EffectiveCurveHeights p m x J x'。 -/ def HermiteCondCond (K : Type) [Field K] {ι κ S : Type} [Fintype κ] [CommRing S] [Algebra K S] (x : Pt p ι S) (J : ι → κ → S) :
    Prop := ∀ t, ∃ x', EffectiveCurveHeights p m x J x' ∧ ∀ f : MatCoeffCarrier K (m + 1) ι, ev K _ x f = 0 → HermiteH p m t (ev K _ x' f)
/-- 用行列式定义 matrixDependent。 -/ def matrixDependent {σ ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R] (ρ : ν → MvPolynomial (σ ⊕ ν) R) :
    MvPolynomial (σ ⊕ ν) R :=
  (Matrix.of fun i j => pderiv (.inr j) (ρ i)).det
/-- 要求存在满足条件的自然数 E。 -/ def AevalEqMatrixDependent (K : Type) [Field K] {σ ν : Type} [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ : ℕ) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ ν)) : Prop :=
  ∃ E : ℕ, (mvPolyWittVector p K (aevalId p (fun _ : σ ⊕ ν => m + 1) K) (matrixDependent ρ)).coeff 0 ^ E * Q ∈ Ideal.span
    (ev K (fun _ : ν => m + 1) (fun i => mvPolyWittVector p K (aevalId p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
      {P | P ∈ smDep3 p (fun _ : ν => m + 1) K 1 θ})
/-- 要求存在满足所列约束的 R。 -/ def SubmodDepWittVectorCond (K : Type) [Field K] {ι : Type} [Fintype ι] (Q : MatCoeffCarrier K (m + 1) ι) (D k : ℕ) (e : ι → ℤ) (ε N : ℕ) : Prop :=
  ∃ R ∈ smDep p (fun _ : Option ι ⊕ ι => m + 1) K 1 k, ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : Pt p ι A)
    (u : WittVector p A) (t : ι → A), (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
    (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) → (∀ l, rowAux (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
    u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l)) R
/-- 规定所列情形至少成立一种。 -/ def IntMetricSpaceMulActionDepClass {ι : Type} [Fintype ι] (D W : ℕ) (e : ι → ℤ) (ε N : ℕ) : Prop :=
  (e = 0 ∧ ε = 0 ∧ N = 0) ∨ ((∃ l, ¬ (p : ℤ) ∣ e l) ∧ ε = 0 ∧ N = D + 2 * ∑ l, (e l).natAbs) ∨
    (ε = 1 ∧ N = W + ∑ l, (e l).natAbs)
/-- 规定 Q ≠ 0 等条件。 -/ def SupportNatAbsCond (K : Type) [Field K] {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (D W θ : ℕ) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ ν)) : Prop :=
  Q ≠ 0 ∧ (∀ a ∈ Q.support, ∀ l, domDeg p a l ≤ (D + 1) * p ^ m) ∧ AevalEqMatrixDependent p m K ρ θ Q ∧
    ∀ e ε N, IntMetricSpaceMulActionDepClass p D W e ε N → SubmodDepWittVectorCond p m K Q D (5 * W + D + 3 * ∑ l, (e l).natAbs) e ε N
end Defs
/-- 规定给定的维特向量界。 -/ def PrimeENNRealCond : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 →
  x ^ p ^ 2 ^ l = 2⁻¹ → ∀ (i : Fin s) (y : ℕ),
    2 ^ 2 ^ y * eNNReal_3 p (m := 2 ^ l) x (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      16 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)
/-- 要求存在满足条件的自然数 w₀。 -/ def ComputableAddSubgroupCond : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l y H : ℕ), 0 < s → 2 * 2 ^ l ≤ p → 64 * s * H ≤ 2 ^ 2 ^ y →
  ∃ w₀ : ℕ, (∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s), {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧
      (l + 10 * s + 10 + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b}.ncard) +
    H * {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧
      ∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l}.ncard <
    {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧
      ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 10 * s + 10) * p ^ 2 ^ l}.ncard
/-- 要求存在满足所列约束的 η。 -/ def PrimeCharPCond_29 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (s m g : ℕ)
  (f : Fin s → MvPolynomial (Fin s) (WittVector p K)), (∀ i, (f i).totalDegree ≤ g) →
  ∃ η : Fin s × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin s) K) s m, (∀ v, PolyH (analyticAtMatrix p) (analyticAtMatrix p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (s + 1) * (g + 1) * analyticAtMatrix p v) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (x : Pt p (Fin s) A) (v : Fin s × Fin m),
      (mvPolyWittVector p K x (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 ^ (2 * analyticAtMatrix p v) * (x v.1).coeff (v.2 + 1) =
        eval₂ (aeval fun l => (x l).coeff 0).toRingHom (fun v' => (mvPolyWittVector p K x (f v'.1)).coeff (v'.2 + 1)) (η v)
/-- 要求存在满足所列约束的 Q。 -/ def PrimeCharPCond_24 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y : ℕ), 0 < card ν →
  card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p → (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
    ∃ Q, SupportNatAbsCond p (2 ^ l) K ρ (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10)) (card ν * (l - y - 4)) Q
/-- 规定 HermiteH p m w (ev K _ x' Q) 等条件。 -/ def PrimeShiftCond : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι κ : Type) [Field K] [CommRing S] [Algebra K S]
  [Fintype κ] (Q : MatCoeffCarrier K (m + 1) ι) (x : Pt p ι S) (J : ι → κ → S) (x' : Pt p ι (psIdl S fun _ : κ => m + 1)) (w : ℕ),
  HermiteH p m w (shift p m x Q) → EffectiveCurveHeights p m x J x' →
    HermiteH p m w (ev K _ x' Q) ∧ zRange p m w (ev K _ x' Q) = degNeEval p m J (zRange p m w (shift p m x Q))
/-- 逐一检验参数所需的条件。 -/ def PrimeCharPCond_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (S ι κ : Type) [CommRing S] [CharP S p] [Fintype ι] [Fintype κ]
  (x : Pt p ι S) (J : ι → κ → S), (EffectiveCurveHeights p m x J fun l => WittVector.map C (x l) +
      ∑ k, WittVector.teichmuller p (C (J l k)) * aevalId p (fun _ : κ => m + 1) S k) ∧
    ∀ x', EffectiveCurveHeights p m x J x' → ∀ (μ : Type) (f : μ → MvPolynomial ι (WittVector p S)),
      EffectiveCurveHeights p m (fun i => eval x (f i)) (fun i k => ∑ l, (eval x (pderiv l (f i))).coeff 0 * J l k)
        fun i => eval₂ (WittVector.map C) x' (f i)
/-- 要求存在 x' 使 EffectiveCurveHeights p m x J x'。 -/ def PrimeCharPCond_58 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t : ℕ) (Ω ι κ : Type) [Field Ω] [CharP Ω p] [Fintype ι]
  [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : Pt p ι Ω) (J : ι → κ → Ω),
  (∀ i ∉ T, rowAux (m + 1) (eval x (ρ i)) 0) →
  AevalPderivCond T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  (∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    ∃ x', EffectiveCurveHeights p m x J x' ∧ ∀ i ∉ T, ∀ j ≤ m, HermiteH p m t ((eval₂ (WittVector.map C) x' (ρ i)).coeff j)
/-- 规定条件 HermiteCondCond p m K x J。 -/ def PrimeCharPCond_9 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ : Type) [Field K] [CharP K p] [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K)) (x : Pt p ι Ω)
  (J : ι → κ → Ω), (∀ i ∉ T, rowAux (m + 1) (mvPolyWittVector p K x (ρ i)) 0) →
  AevalPderivCond T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  (∀ i ∉ T, ∀ k, ∑ l, (mvPolyWittVector p K x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    HermiteCondCond p m K x J
/-- 规定两侧 degNeEval 的值相同。 -/ def PrimeCharPCond_13 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ μ : Type) [Field K] [CharP K p] [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] [Fintype μ] (Q : MatCoeffCarrier K (m + 1) ι) (x : Pt p ι Ω) (J : ι → κ → Ω) (w : ℕ),
  HermiteH p m w (shift p m x Q) → HermiteCondCond p m K x J → ∀ (Ω' : Type) [Field Ω'] [Algebra Ω Ω'] (ν : ι → μ → Ω')
    (b : κ → μ → Ω'), degNeEval p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a)
      ((zRange p m w (shift p m x Q)).map (algebraMap Ω Ω')) = degNeEval p m ν ((zRange p m w (shift p m x Q)).map (algebraMap Ω Ω'))
/-- 规定 θ * p ^ m ≤ ∑ k, domDeg p I (.inr k)。 -/ def PrimeCharPCond_61 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m θ : ℕ) (K Ω σ ν μ : Type) [Field K] [CharP K p] [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ ν)) (x : Pt p (σ ⊕ ν) Ω)
  (v : σ ⊕ ν → μ → Ω) (c : ν → Ω) (w : ℕ), AevalEqMatrixDependent p m K ρ θ Q → (∀ i, rowAux (m + 1) (mvPolyWittVector p K x (ρ i)) 0) →
  (mvPolyWittVector p K x (matrixDependent ρ)).coeff 0 ≠ 0 →
  (∀ i a, ∑ l, (mvPolyWittVector p K x (pderiv l (ρ i))).coeff 0 * v l a = 0) → HermiteH p m w (shift p m x Q) →
    ∀ I ∈ (degNeEval p m (fun l => Sum.elim (v l) fun k => if l = .inr k then c k else 0) (zRange p m w (shift p m x Q))).support,
      θ * p ^ m ≤ ∑ k, domDeg p I (.inr k)
/-- 给出 (degNeEval p m a P).coeff I 的等价表达式。 -/ def FromBlocksDetCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m n : ℕ) (S : Type) [CommRing S] (P : psIdl S fun _ : Fin n => m + 1)
  (I : ProjH fun _ : Fin n => m + 1) (a : Fin n → Fin n → S), (∀ I' ∈ P.support, toLex (domDeg p I') ≤ toLex (domDeg p I)) →
  (∀ i j, j < i → a i j = 0) → (degNeEval p m a P).coeff I = (∏ i, a i i ^ domDeg p I i) * P.coeff I
/-- 要求存在满足所列约束的 R。 -/ def PrimeCharPCond_12 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι μ : Type) [Field K] [CharP K p] [Fintype ι]
  [Fintype μ] (Q : MatCoeffCarrier K (m + 1) ι) (D k θ : ℕ) (e : ι → ℤ) (ε N : ℕ) (I : ProjH fun _ : μ => m + 1),
  SubmodDepWittVectorCond p m K Q D k e ε N → idlEqP p 1 I ≤ θ → ∃ R ∈ smDep p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ),
    ∀ (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : Pt p ι Ω) (u : WittVector p Ω) (y : Option ι × μ → WittVector p Ω)
      (w : ℕ), (∀ l, (x l).coeff 0 ≠ 0) → u.coeff 0 ≠ 0 → (∀ l, t l * u' l = u ^ ε) →
      (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
      HermiteH p m w (shift p m x Q) → Finsupp.weight (fun v => depAux_2 p m v.1.2) I = w →
      u.coeff 0 ^ (N * p ^ m) * (degNeEval p m (fun l a => (x l).coeff 0 *
          ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0)) (zRange p m w (shift p m x Q))).coeff I =
        (∏ l, (x l).coeff 0) ^ (D * p ^ m) * ev K _ (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) R
/-- 由 Option 构造 LeadCarrier。 -/ abbrev LeadCarrier (ι : Type) (r' r : ℕ) : Type := ((Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r)) ⊕ Option (Fin r)
/-- 规定所列各项有限和条件。 -/ def IsAdaptedBasis {σ κ Ω : Type} [DecidableEq σ] [Fintype κ] [Field Ω] {r' r : ℕ} (A : σ ⊕ Fin r → κ → Ω)
    (ν : σ ⊕ Fin r → Fin r' → Ω) (y : σ ⊕ Fin r → Fin r' ⊕ Fin r → Ω) (π : Option (Fin r) → Ω) : Prop :=
  (∀ a, ∃ b : κ → Ω, ∀ l, y l (.inl a) = π none * ν l a + ∑ k, A l k * b k) ∧
    ∀ j, ∃ (b : κ → Ω) (b' : Fin r' → Ω) (c : Fin r → Ω), c j = 1 ∧ (∀ i, j < i → c i = 0) ∧
      ∀ l, π (some j) * y l (.inr j) = ∑ k, A l k * b k + ∑ a, ν l a * b' a + Sum.elim (fun _ => 0) c l
/-- 规定所列各项维特向量条件。 -/ def PrimeCharPCond_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω σ κ : Type) [Field K] [CharP K p] [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype κ] (r' r D W l' : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) (WittVector p K)) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ Fin r))
  (x : Pt p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ → Ω)
  (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω), SupportNatAbsCond p m K ρ D W (l' + (r - 1) * (D + 1)) Q →
  (∀ i, mvPolyWittVector p K x (ρ i) = 0) → (mvPolyWittVector p K x (matrixDependent ρ)).coeff 0 ≠ 0 → (∀ l, (x l).coeff 0 ≠ 0) →
  (HermiteCondCond p m K x fun l k => (x l).coeff 0 * A l k) →
  (∀ i a, ∑ l, (mvPolyWittVector p K x (pderiv l (ρ i)) * x l * ν (l, a)).coeff 0 = 0) →
  (∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω), ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a, (ν (.inl s, a)).coeff 0 * b' a) →
  let θ := card (σ ⊕ Fin r) * (D + 1)
  ∃ Q' ∈ smDep p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K 1 (3 * θ : ℕ), ev K _ (Sum.elim x ν) Q' ≠ 0 ∧
    ∀ (e : σ ⊕ Fin r → ℤ) (ε N : ℕ) (e₀ : ℤ), IntMetricSpaceMulActionDepClass p D W e ε N → ¬ (p : ℤ) ∣ e₀ →
      ∃ R ∈ smDep p (fun _ : LeadCarrier (σ ⊕ Fin r) r' r => m + 1) K 1 (5 * W + D + 3 * ∑ l, (e l).natAbs + 3 * θ : ℕ),
        ∀ (Ω' : Type) [Field Ω'] [Algebra K Ω'] [Algebra Ω Ω'] [IsScalarTower K Ω Ω'] (u' t : Pt p (σ ⊕ Fin r) Ω')
          (u β : WittVector p Ω') (y : Option (σ ⊕ Fin r) × (Fin r' ⊕ Fin r) → WittVector p Ω')
          (π : Option (Fin r) → WittVector p Ω'), let x' := Pt.map (algebraMap Ω Ω') x
          u.coeff 0 ≠ 0 → (∀ o, (π o).coeff 0 ≠ 0) → (∀ l, t l * u' l = u ^ ε) →
          (∀ l, x' l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
          IsAdaptedBasis (fun l k => algebraMap Ω Ω' (A l k)) (fun l a => algebraMap Ω Ω' ((ν (l, a)).coeff 0))
            (fun l a => ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0) / e₀)
            (fun o => (π o).coeff 0) →
          β * π none ^ θ * u ^ N = (∏ l, x' l) ^ D * (∏ j, π (some j)) ^ l' →
          algebraMap Ω Ω' (ev K _ (Sum.elim x ν) Q') = β.coeff 0 ^ p ^ m *
            ev K _ (Sum.elim (Sum.elim (Sum.elim (fun o : Option (σ ⊕ Fin r) => o.elim u u') t) y) π) R
/-- 规定条件 ComputableAddSubgroupCond。 -/ def PrimeCharPCond_69 : Prop := (∀ (p : ℕ) [Fact p.Prime], ENNRealENNRealCond p) → PrimeENNRealCond → ComputableAddSubgroupCond
/-- 规定条件 PrimeCharPCond_24。 -/ def PrimeCharPCond_40 : Prop := (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], SubmodCoeffCond p K ∧
  SubmodCoeffCond_3 p K ∧ SubmodCoeffCond_2 p K ∧ SubmodCoeffCond_4 p K) → ComputableAddSubgroupCond → PrimeCharPCond_29 → PrimeCharPCond_24
/-- 规定条件 PrimeCharPCond_58。 -/ def ArithCond_51 : Prop := PrimeCharPCond_4 → PrimeCharPCond_58
/-- 规定条件 PrimeCharPCond_9。 -/ def ArithCond_28 : Prop := PrimeCharPCond_58 → PrimeCharPCond_9
/-- 规定条件 PrimeCharPCond_13。 -/ def ValCondFilterCond : Prop := PrimeCharPCond_4 → PrimeShiftCond → PrimeCharPCond_13
/-- 规定条件 PrimeCharPCond_61。 -/ def ArithCond_59 : Prop := PrimeCharPCond_4 → PrimeShiftCond → PrimeCharPCond_58 → PrimeCharPCond_61
/-- 规定条件 PrimeCharPCond_12。 -/ def ArithCond_61 : Prop := PrimeCharPCond_4 → PrimeShiftCond → PrimeCharPCond_12
/-- 规定条件 PrimeCharPCond_7。 -/ def ArithCond_52 : Prop := PrimeCharPCond_13 → PrimeCharPCond_61 → FromBlocksDetCondition → PrimeCharPCond_12 → PrimeCharPCond_7
end Arithmetic.V.SubIffFam
end
end

/- P.M57473 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
open Arithmetic.submoduleMatrix.Core (rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
section HermiteH
variable {p : ℕ} {m : ℕ} {κ S : Type} [CommRing S]
/-- 证明条件 HermiteH p m (a + b) (P * P')。 -/ private lemma HermiteH.mul {a b : ℕ} {P P' : psIdl S fun _ : κ => m + 1} (hP : HermiteH p m a P)
    (hP' : HermiteH p m b P') : HermiteH p m (a + b) (P * P') := by
  classical
  intro c hc
  obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul P P' hc)
  rw [map_add]
  exact Nat.add_le_add (hP c₁ h₁) (hP' c₂ h₂)
/-- 归纳得条件 HermiteH p m (n * a) (P ^ n)。 -/ private lemma HermiteH.pow {a : ℕ} {P : psIdl S fun _ : κ => m + 1} (hP : HermiteH p m a P) (n : ℕ) :
    HermiteH p m (n * a) (P ^ n) := by
  induction n with
  | zero => intro c hc; simp
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hP
end HermiteH
namespace PrimeCharPCond_12
section Weights
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {κ S : Type} [CommRing S]
/-- 用单项式权重定义 finsuppWeight_2。 -/ def finsuppWeight_2 (p : ℕ) (m : ℕ) {κ : Type} (a : ProjH fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v : inrE fun _ : κ => m + 1 => depAux_2 p m v.1.2) a
/-- 用张成空间定义 idealAux_9。 -/ def idealAux_9 (p : ℕ) (m : ℕ) (κ S : Type) [CommRing S] (w : ℕ) :
    Ideal (psIdl S fun _ : κ => m + 1) :=
  Ideal.span ((fun a => monomial a (1 : S)) '' {a | w < finsuppWeight_2 p m a})
/-- 证明 depAux_2 p m v.1.2 为正。 -/ lemma valuePos_35 (v : inrE fun _ : κ => m + 1) : 0 < depAux_2 p m v.1.2 := by
  have hvAux := v.2
  unfold depAux_2
  exact Nat.mul_pos (pow_pos (Nat.Prime.pos Fact.out) _) (by simp at hvAux; omega)
/-- 证明 finsuppWeight_2 p m a 为正。 -/ lemma finsuppWeightPos {a : ProjH fun _ : κ => m + 1} (ha : a ≠ 0) : 0 < finsuppWeight_2 p m a := by
  obtain ⟨v, hvAux⟩ := Finsupp.ne_iff.mp ha
  unfold finsuppWeight_2
  rw [Finsupp.weight_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun v => a v • depAux_2 p m v.1.2)
    (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hvAux))
  exact Nat.mul_pos (Nat.pos_of_ne_zero hvAux) (valuePos_35 v)
omit [Fact p.Prime] in
/-- 证明两组条件等价。 -/ lemma idealIffSupport_2 {w : ℕ} {P : psIdl S fun _ : κ => m + 1} :
    P ∈ idealAux_9 p m κ S w ↔ ∀ a ∈ P.support, w < finsuppWeight_2 p m a := by
  unfold idealAux_9
  rw [mem_ideal_span_monomial_image]
  refine ⟨fun h a ha => ?_, fun h a ha => ⟨a, h a ha, le_rfl⟩⟩
  obtain ⟨b, hb, hba⟩ := h a ha
  refine lt_of_lt_of_le hb ?_
  unfold finsuppWeight_2
  rw [← tsub_add_cancel_of_le hba, map_add]
  exact Nat.le_add_left _ _
omit [Fact p.Prime] in
/-- 反证得 P.coeff I = 0。 -/ lemma coeffEqZero_19 {w : ℕ} {P : psIdl S fun _ : κ => m + 1}
    (hP : P ∈ idealAux_9 p m κ S w) {I : ProjH fun _ : κ => m + 1} (hI : finsuppWeight_2 p m I ≤ w) :
    P.coeff I = 0 := by
  by_contra h
  exact absurd (idealIffSupport_2.mp hP I (mem_support_iff.mpr h)) (not_lt.mpr hI)
/-- 证明条件 HermiteH p m 1 P。 -/ lemma mvPolyMemSupportIff {P : psIdl S fun _ : κ => m + 1} (hP : constantCoeff P = 0) :
    HermiteH p m 1 P := by
  intro a ha
  have : a ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp ha) (by rw [← constantCoeff_eq]; exact hP)
  exact finsuppWeightPos this
/-- 证明 P ^ (w + 1) ∈ idealAux_9 p m κ S w。 -/ lemma powMemIdeal_2 {P : psIdl S fun _ : κ => m + 1} (hP : constantCoeff P = 0) (w : ℕ) :
    P ^ (w + 1) ∈ idealAux_9 p m κ S w := by
  rw [idealIffSupport_2]
  intro a ha
  have := (mvPolyMemSupportIff (p := p) (m := m) hP).pow (w + 1) a ha
  unfold finsuppWeight_2
  omega
/-- 给出 (c * F).coeff I 的等价表达式。 -/ lemma coeffEqConstantCoeff_6 {w : ℕ} {F : psIdl S fun _ : κ => m + 1} (hF : HermiteH p m w F)
    (c : psIdl S fun _ : κ => m + 1) {I : ProjH fun _ : κ => m + 1} (hI : finsuppWeight_2 p m I = w) :
    (c * F).coeff I = constantCoeff c * F.coeff I := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0, I)]
  · simp [constantCoeff_eq]
  · rintro ⟨α, β⟩ hab hNeA
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hα : α ≠ 0 := by
      rintro rfl
      exact hNeA (by simp at hab; simp [hab])
    have hβ : F.coeff β = 0 := by
      by_contra h
      have h1 := hF β (mem_support_iff.mpr h)
      have h2 := finsuppWeightPos (p := p) (m := m) hα
      have h3 : finsuppWeight_2 p m I = finsuppWeight_2 p m α + finsuppWeight_2 p m β := by
        rw [← hab]; unfold finsuppWeight_2; rw [map_add]
      unfold finsuppWeight_2 at h1 h2 h3 hI
      omega
    rw [hβ, mul_zero]
  · intro h; exact absurd (by simp) h
end Weights
section Cancel
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {κ Ω : Type} [Field Ω]
/-- 证明可逆性。 -/ lemma isUnitIdeal {w : ℕ} {b : psIdl Ω fun _ : κ => m + 1}
    (hb : constantCoeff b ≠ 0) : IsUnit (Ideal.Quotient.mk (idealAux_9 p m κ Ω w) b) := by
  have hu : IsUnit (Ideal.Quotient.mk (idealAux_9 p m κ Ω w) (C (constantCoeff b))) :=
    (isUnit_iff_ne_zero.mpr hb).map ((Ideal.Quotient.mk _).comp C)
  have hn : IsNilpotent (Ideal.Quotient.mk (idealAux_9 p m κ Ω w) (b - C (constantCoeff b))) :=
    ⟨w + 1, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact powMemIdeal_2 (by simp) w⟩
  have := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  rwa [← map_add, add_sub_cancel] at this
/-- 给出 constantCoeff a * F.coeff I 的等价表达式。 -/ lemma constantCoeffEq_4 {w : ℕ} {F G a b : psIdl Ω fun _ : κ => m + 1} (hF : HermiteH p m w F)
    (h : Ideal.Quotient.mk (idealAux_9 p m κ Ω w) (a * F) =
      Ideal.Quotient.mk (idealAux_9 p m κ Ω w) (b * G))
    (hb : constantCoeff b ≠ 0) {I : ProjH fun _ : κ => m + 1} (hI : finsuppWeight_2 p m I = w) :
    constantCoeff a * F.coeff I = constantCoeff b * G.coeff I := by
  set mk := Ideal.Quotient.mk (idealAux_9 p m κ Ω w)
  obtain ⟨b', hb'⟩ : ∃ b', mk (b * b') = 1 := by
    obtain ⟨v, hvAux⟩ := (isUnitIdeal (p := p) (w := w) hb).exists_right_inv
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective v
    exact ⟨b', by rw [map_mul, hvAux]⟩
  have hG : mk G = mk ((b' * a) * F) := by
    calc mk G = mk (b * b') * mk G := by rw [hb', one_mul]
    _ = mk b' * mk (b * G) := by simp only [map_mul]; ring
    _ = mk b' * mk (a * F) := by rw [h]
    _ = mk ((b' * a) * F) := by simp only [map_mul]; ring
  have hcoeff : G.coeff I = ((b' * a) * F).coeff I := by
    have h1 := coeffEqZero_19 (Ideal.Quotient.eq.mp hG) (le_of_eq hI)
    rwa [coeff_sub, sub_eq_zero] at h1
  have hconst : constantCoeff b * constantCoeff b' = 1 := by
    have h1 : constantCoeff (b * b' - 1) = 0 := by
      rw [constantCoeff_eq]
      exact coeffEqZero_19 (Ideal.Quotient.eq.mp (hb'.trans (map_one mk).symm))
        (by simp [finsuppWeight_2])
    rw [map_sub, map_mul, map_one, sub_eq_zero] at h1
    exact h1
  rw [hcoeff, coeffEqConstantCoeff_6 hF _ hI, map_mul]
  linear_combination (-(constantCoeff a * F.coeff I)) * hconst
end Cancel
section Witt
variable {p : ℕ} [Fact p.Prime]
/-- 证明两组条件等价。 -/ lemma wittVectorIff {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    rowAux n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    ext j
    simp only [WittVector.coeff_truncate]
    exact h j j.2
  · intro h j hj
    have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, hj⟩ z) h
    simpa only [WittVector.coeff_truncate] using this
omit [Fact p.Prime] in
/-- 化简左端为 ev K _ x' Q。 -/ lemma evalId5L {K ι S : Type} [CommRing K] [CommRing S] [Algebra K S] {m : ℕ}
    {x x' : Pt p ι S} (h : ∀ l, rowAux (m + 1) (x l) (x' l)) (Q : psIdl K fun _ : ι => m + 1) :
    ev K (fun _ : ι => m + 1) x Q = ev K _ x' Q := by
  unfold ev
  exact congrArg (fun g => aeval g Q) (funext fun v => h v.1.1 v.1.2 v.2)
/-- 给出 f (ev K dep x Q) 的等价表达式。 -/ lemma aevalEq_11 {K ι S S' : Type} [CommRing K] [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] {dep : ι → ℕ} (f : S →ₐ[K] S') (x : Pt p ι S) (Q : psIdl K dep) :
    f (ev K dep x Q) = ev K dep (Pt.map f.toRingHom x) Q := by
  unfold ev Pt.map
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 1
/-- 用维特向量映射定义 wittVector_9。 -/ def wittVector_9 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (a : WittVector p S) (c : μ → S) :
    WittVector p (psIdl S fun _ : μ => m + 1) :=
  WittVector.map C a + ∑ k, WittVector.teichmuller p (C (c k)) * aevalId p (fun _ : μ => m + 1) S k
/-- 用有限和定义 elimInrSuccPos。 -/ def elimInrSuccPos (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : μ → S) :
    psIdl S fun _ : μ => m + 1 :=
  ∑ k, C (c k) * X (σ := inrE fun _ : μ => m + 1) ⟨(k, 0), Nat.succ_pos m⟩
/-- 证明 constantCoeff (elimInrSuccPos m c) = 0。 -/ lemma constantCoeffEqZero_2 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : μ → S) :
    constantCoeff (elimInrSuccPos m c) = 0 := by
  unfold elimInrSuccPos
  rw [map_sum]
  exact Finset.sum_eq_zero fun k _ => by erw [map_mul, constantCoeff_X, mul_zero]
/-- 用有限和定义 mvPolyAux_174。 -/ def mvPolyAux_174 (m w : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (t : S) (c : μ → S) :
    psIdl S fun _ : μ => m + 1 :=
  C t * ∑ i ∈ Finset.range (w + 1), (-elimInrSuccPos m c) ^ i
/-- 化简左端为 elimInrSuccPos m (f ∘ c)。 -/ lemma mvPolyEq_149 (m : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (c : μ → S) : MvPolynomial.map f (elimInrSuccPos m c) = elimInrSuccPos m (f ∘ c) := by
  simp only [elimInrSuccPos, map_sum, map_mul, map_C, Function.comp_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg _ (map_X f _)
/-- 化简左端为 mvPolyAux_174 m w (f t) (f ∘ c)。 -/ lemma mvPolyEq_146 (m w : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (t : S) (c : μ → S) :
    MvPolynomial.map f (mvPolyAux_174 m w t c) = mvPolyAux_174 m w (f t) (f ∘ c) := by
  unfold mvPolyAux_174
  simp only [map_mul, map_C, map_sum, map_pow, map_neg, mvPolyEq_149]
variable (p) in
/-- 用维特向量定义 elimWittVector。 -/ def elimWittVector (m w : ℕ) {ι μ S : Type} [Fintype μ] [CommRing S] (u : WittVector p S)
    (u' : ι → WittVector p S) (t : ι → S) (y : Option ι → μ → S) :
    Pt p (Option ι ⊕ ι) (psIdl S fun _ : μ => m + 1) :=
  Sum.elim (fun o => o.elim (wittVector_9 m u (y none))
      fun l => wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y (some l) a)
    fun l => WittVector.teichmuller p (mvPolyAux_174 m w (t l) (y (some l)))
/-- 化简左端为 aevalId p dep S' k。 -/ lemma wittEqEval2 {μ S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (dep : μ → ℕ)
    (k : μ) :
    WittVector.map (MvPolynomial.map f) (aevalId p dep S k) = aevalId p dep S' k := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs with h
  · exact map_X f _
  · exact map_zero _
/-- 给出维特向量映射的等价表达式。 -/ lemma wittVectorEq_77 (m : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (a : WittVector p S) (c : μ → S) :
    WittVector.map (MvPolynomial.map f) (wittVector_9 m a c) = wittVector_9 m (WittVector.map f a) (f ∘ c) := by
  unfold wittVector_9
  simp only [map_add, map_sum, map_mul, WittVector.map_teichmuller, map_C, wittEqEval2, Function.comp]
  congr 1
  ext j
  simp [WittVector.map_coeff]
/-- 给出 map 的计算公式。 -/ lemma mvPolyEqWittVector (m w : ℕ) {ι μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S)
    (y : Option ι → μ → S) :
    Pt.map (MvPolynomial.map f) (elimWittVector p m w u u' t y) =
      elimWittVector p m w (WittVector.map f u) (fun l => WittVector.map f (u' l)) (f ∘ t)
        (fun o a => f (y o a)) := by
  funext z
  rcases z with (_ | l) | l
  · simp [Pt.map, elimWittVector, wittVectorEq_77]; rfl
  · simp [Pt.map, elimWittVector, wittVectorEq_77, WittVector.map_coeff, Function.comp_def]
  · change WittVector.map _ (WittVector.teichmuller p _) = WittVector.teichmuller p _
    rw [WittVector.map_teichmuller, mvPolyEq_146]
    rfl
/-- 证明条件 rowAux。 -/ lemma wittVector_73 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] {a a' : WittVector p S}
    (h : rowAux (m + 1) a a') (c : μ → S) : rowAux (m + 1) (wittVector_9 m a c) (wittVector_9 m a' c) := by
  have hC : rowAux (m + 1) (WittVector.map (C : S →+* psIdl S fun _ : μ => m + 1) a)
      (WittVector.map C a') :=
    fun j hj => by simp [WittVector.map_coeff, h j hj]
  rw [wittVectorIff] at hC ⊢
  unfold wittVector_9
  rw [map_add, map_add, hC]
/-- 证明两侧 ev 的值相同。 -/ lemma evalEqWittVectorEq {K : Type} [CommRing K] (m w : ℕ) {ι μ S : Type} [Fintype μ]
    [CommRing S] [Algebra K S] {u v : WittVector p S} {u' v' : ι → WittVector p S}
    (hu : rowAux (m + 1) u v)
    (hu' : ∀ l, rowAux (m + 1) (u' l) (v' l)) (h0 : ∀ l, (u' l).coeff 0 = (v' l).coeff 0) (t : ι → S)
    (y : Option ι → μ → S) (R : psIdl K fun _ : Option ι ⊕ ι => m + 1) :
    ev K _ (elimWittVector p m w u u' t y) R = ev K _ (elimWittVector p m w v v' t y) R := by
  apply evalId5L
  rintro ((_ | l) | l)
  · exact wittVector_73 m hu _
  · simp only [elimWittVector, Sum.elim_inl, Option.elim, h0]
    exact wittVector_73 m (hu' l) _
  · exact fun _ _ => rfl
/-- 给出 (wittVector_9 m a c).coeff 0 的等价表达式。 -/ lemma wittVectorEqCoeff_5 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (a : WittVector p S)
    (c : μ → S) : (wittVector_9 m a c).coeff 0 = C (a.coeff 0) + elimInrSuccPos m c := by
  have h := congrArg (fun z => WittVector.constantCoeff z) (rfl : wittVector_9 m a c = wittVector_9 m a c)
  simp only [wittVector_9, ← WittVector.constantCoeff_apply, map_add, map_sum, map_mul] at h ⊢
  simp [WittVector.constantCoeff_apply, WittVector.map_coeff, aevalId, elimInrSuccPos]
end Witt
end PrimeCharPCond_12
end Arithmetic.V.SubIffFam
end
end

/- P.M61130 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
open Arithmetic.submoduleMatrix.Core (rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
namespace PrimeCharPCond_12
/-- 化简左端为 C c * elimInrSuccPos m d。 -/ lemma mulEq_163 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : S) (d : μ → S) :
    elimInrSuccPos m (fun a => c * d a) = C c * elimInrSuccPos m d := by
  simp only [elimInrSuccPos, map_mul, Finset.mul_sum, mul_assoc]
/-- 用有限和定义 mvPolyWittVector_6。 -/ def mvPolyWittVector_6 {p : ℕ} [Fact p.Prime] {ι : Type} {Ω : Type} [CommRing Ω] (u v : WittVector p Ω) (M :
    ℕ) (e : ℤ)
    (l : ι) : MvPolynomial (Option ι) (WittVector p Ω) :=
  X none ^ e.toNat * X (some l) *
    (C v * ∑ i ∈ Finset.range (M + 1), (-(C v * (X none - C u))) ^ i) ^ (-e).toNat
/-- 给出 (eval sm41 P).coeff 0 的等价表达式。 -/ lemma powerSeriesEq {p : ℕ} [Fact p.Prime] {σ Ω : Type} [CommRing Ω]
    (sm41 : σ → WittVector p Ω) (P : MvPolynomial σ (WittVector p Ω)) :
    (eval sm41 P).coeff 0 = eval (fun o => (sm41 o).coeff 0) (MvPolynomial.map WittVector.constantCoeff
        P) := by
  rw [eval_map, ← WittVector.constantCoeff_apply, MvPolynomial.eval, coe_eval₂Hom, hom_eval₂]
  rfl
/-- 化简左端为 1。 -/ lemma evalEqOne_2 {σ Ω : Type} [CommRing Ω] (u₀ v₀ : Ω) (M : ℕ) (o : σ) (b : σ → Ω)
    (hb : b o = u₀) :
    eval b (∑ i ∈ Finset.range (M + 1), (-(C v₀ * (X o - C u₀))) ^ i) = 1 := by
  simp only [map_sum, map_pow, map_neg, map_mul, map_sub, eval_C, eval_X, hb, sub_self, mul_zero,
    neg_zero]
  rw [Finset.sum_eq_single 0 (fun i _ hi => zero_pow hi) (by simp)]
  simp
/-- 化简左端为 -v₀。 -/ lemma evalEq_153 {σ Ω : Type} [CommRing Ω] (u₀ v₀ : Ω) (M : ℕ)
    (hM : 1 ≤ M) (o : σ) (b : σ → Ω) (hb : b o = u₀) :
    eval b (pderiv o (∑ i ∈ Finset.range (M + 1), (-(C v₀ * (X o - C u₀))) ^ i)) = -v₀ := by
  classical
  simp only [map_sum, Derivation.leibniz_pow, map_neg, Derivation.leibniz, pderiv_C, map_sub,
      pderiv_X,
    Pi.single_eq_same, add_zero, sub_zero, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast,
    eval_C, eval_X, hb, sub_self, mul_zero, neg_zero, map_pow, mul_one]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro i _ hi
    rcases Nat.lt_or_gt_of_ne hi with h | h
    · interval_cases i; simp
    · rw [zero_pow (by omega)]; simp
  · intro h; simp at h; omega
/-- 化简左端为 0。 -/ lemma pderivEqZero_11 {σ Ω : Type} [CommRing Ω] (u₀ v₀ : Ω) (M : ℕ) (o o' : σ)
    (h : o' ≠ o) :
    pderiv o' (∑ i ∈ Finset.range (M + 1), (-(C v₀ * (X o - C u₀))) ^ i) = 0 := by
  classical
  simp [map_sum, h.symm]
/-- 证明所列各项高度条件。 -/ lemma coeffEq_88 (hL : PrimeCharPCond_4) {p : ℕ} [Fact p.Prime] {m : ℕ} {ι μ Ω : Type} [Finite ι]
    [Fintype μ] [Field Ω] [CharP Ω p] (e : ι → ℤ) (x u' : Pt p ι Ω) (u v : WittVector p Ω)
    (y : Option ι → μ → Ω) (M : ℕ) (huv : u * v = 1)
    (hM : 1 ≤ M) (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) :
    EffectiveCurveHeights p m x (fun l a => (x l).coeff 0 * (y (some l) a + e l * y none a / u.coeff 0))
      (fun l => eval₂ (WittVector.map C) (fun o : Option ι => o.elim (wittVector_9 m u (y none))
        fun l => wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y (some l) a) (mvPolyWittVector_6 u v M (e l) l))
            ∧
    ∀ l, constantCoeff ((eval₂ (WittVector.map C) (fun o : Option ι => o.elim (wittVector_9 m u (y none))
        fun l => wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y (some l) a) (mvPolyWittVector_6 u v M (e l)
            l)).coeff 0) =
      (x l).coeff 0 := by
  have := Fintype.ofFinite ι
  classical
  set sm41 : Option ι → WittVector p Ω := fun o => o.elim u u' with hxb
  set Jb : Option ι → μ → Ω := fun o a => o.elim (y none a) fun l => (u' l).coeff 0 * y (some l) a
      with hJb
  set wittVectorElim : Option ι → WittVector p (psIdl Ω fun _ : μ => m + 1) := fun o => o.elim (wittVector_9 m u (y
      none))
    fun l => wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y (some l) a with hSpanEqSpanMono
  obtain ⟨h1, h2⟩ := hL p m Ω (Option ι) μ sm41 Jb
  have h1Impl : EffectiveCurveHeights p m sm41 Jb wittVectorElim := by
    convert h1 using 1
    funext o
    rcases o with _ | l <;> rfl
  have hL2 := h2 wittVectorElim h1Impl ι fun l => mvPolyWittVector_6 u v M (e l) l
  have hu0 : u.coeff 0 * v.coeff 0 = 1 := by
    have := congrArg (fun z => WittVector.constantCoeff z) huv
    simpa only [map_mul, map_one, WittVector.constantCoeff_apply] using this
  have hxe : ∀ l, eval sm41 (mvPolyWittVector_6 u v M (e l) l) = x l := by
    intro l
    have h3 : eval sm41 (mvPolyWittVector_6 u v M (e l) l) = u ^ (e l).toNat * u' l * v ^ (-e l).toNat := by
      simp only [mvPolyWittVector_6, map_mul, map_pow, eval_X, eval_C]
      rw [evalEqOne_2 u v M none sm41 rfl, mul_one]
      rfl
    rw [h3]
    calc u ^ (e l).toNat * u' l * v ^ (-e l).toNat
        = (x l * u ^ (-e l).toNat) * v ^ (-e l).toNat := by rw [hxu l]
      _ = x l * (u * v) ^ (-e l).toNat := by ring
      _ = x l := by rw [huv, one_pow, mul_one]
  set b0A : Option ι → Ω := fun o => (sm41 o).coeff 0 with hb0Aux
  set sf4 : ι → MvPolynomial (Option ι) Ω := fun l =>
    X none ^ (e l).toNat * X (some l) * (C (v.coeff 0) * ∑ i ∈ Finset.range (M + 1),
      (-(C (v.coeff 0) * (X none - C (u.coeff 0)))) ^ i) ^ (-e l).toNat with hF0
  have hFinrankBoundEqMvPoly : ∀ l, MvPolynomial.map WittVector.constantCoeff (mvPolyWittVector_6 u v M (e l) l) = sf4 l := by
    intro l
    simp [mvPolyWittVector_6, hF0, map_sum, WittVector.constantCoeff_apply]
  have hx0 : ∀ l, (x l).coeff 0 = u.coeff 0 ^ (e l).toNat * (u' l).coeff 0 * v.coeff 0 ^ (-e
      l).toNat := by
    intro l
    rw [← hxe l, powerSeriesEq, hFinrankBoundEqMvPoly, hF0]
    simp only [map_mul, map_pow, eval_X, eval_C]
    rw [evalEqOne_2 (u.coeff 0) (v.coeff 0) M none (fun o => (sm41 o).coeff 0) rfl, mul_one]
    rfl
  refine ⟨?_, fun l => ?_⟩
  · have hJA : (fun i k => ∑ o, (eval sm41 (pderiv o (mvPolyWittVector_6 u v M (e i) i))).coeff 0 * Jb o k) =
        fun l a => (x l).coeff 0 * (y (some l) a + e l * y none a / u.coeff 0) := by
      funext l a
      simp only [powerSeriesEq, ← pderiv_map, hFinrankBoundEqMvPoly]
      rw [Fintype.sum_option, Finset.sum_eq_single l]
      · have hs := evalEqOne_2 (u.coeff 0) (v.coeff 0) M none (fun o => (sm41 o).coeff 0) rfl
        have hd := evalEq_153 (u.coeff 0) (v.coeff 0) M hM none (fun o => (sm41 o).coeff
            0) rfl
        have hz := pderivEqZero_11 (u.coeff 0) (v.coeff 0) M none (some l) (by simp)
        simp only [hF0, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, pderiv_C, hz,
            map_add, map_mul,
          map_pow, smul_eq_mul, nsmul_eq_mul, eval_X, eval_C, map_natCast, hs, hd, smul_zero,
              mul_zero,
          (add_zero), zero_add, mul_one]
        simp only [Pi.single_apply, ite_true, reduceCtorEq, ite_false, mul_zero, add_zero, zero_add,
          mul_one, hJb, hxb, Option.elim, hx0, map_one, map_zero]
        have hu : u.coeff 0 ≠ 0 := left_ne_zero_of_mul_eq_one hu0
        have hvAux : v.coeff 0 = (u.coeff 0)⁻¹ := eq_inv_of_mul_eq_one_right hu0
        rw [hvAux]
        rcases le_or_gt 0 (e l) with he | he
        · have h1 : (-e l).toNat = 0 := by omega
          obtain ⟨n, hn⟩ : ∃ n : ℕ, e l = n := ⟨(e l).toNat, (Int.toNat_of_nonneg he).symm⟩
          rw [h1, hn, Int.toNat_natCast]
          rcases n with _ | n
          · simp
          · simp only [pow_zero, Nat.cast_zero, zero_mul, mul_one, Nat.add_sub_cancel,
              Int.cast_natCast]
            field_simp
            ring
        · have h1 : (e l).toNat = 0 := by omega
          obtain ⟨n, hn⟩ : ∃ n : ℕ, e l = -n := ⟨(-e l).toNat, by omega⟩
          rw [h1, hn, neg_neg, Int.toNat_natCast]
          rcases n with _ | n
          · simp at hn; omega
          · simp only [pow_zero, Nat.cast_zero, zero_mul, one_mul, Nat.add_sub_cancel,
              Int.cast_neg, Int.cast_natCast]
            have hinv := mul_inv_cancel₀ hu
            field_simp
            push_cast
            linear_combination ((u' l).coeff 0 * ((n : Ω) + 1) * (u.coeff 0)⁻¹ ^ n * y none a) *
                hinv
      · intro l' _ hl'
        have hz := pderivEqZero_11 (u.coeff 0) (v.coeff 0) M none (some l') (by simp)
        simp [hF0, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, hz, hl'.symm]
      · simp
    have hxf : (fun i => eval sm41 (mvPolyWittVector_6 u v M (e i) i)) = x := funext hxe
    rw [hxf, hJA] at hL2
    exact hL2
  · have : ∀ P : MvPolynomial (Option ι) (WittVector p Ω), MvPolynomial.constantCoeff
      (WittVector.constantCoeff
        (eval₂ (WittVector.map C) wittVectorElim P)) = eval b0A (MvPolynomial.map WittVector.constantCoeff P)
            := by
      intro P
      rw [eval_map]
      change (MvPolynomial.constantCoeff.comp WittVector.constantCoeff) (eval₂ _ wittVectorElim P) = _
      rw [hom_eval₂]
      have hb : ∀ o, MvPolynomial.constantCoeff (WittVector.constantCoeff (wittVectorElim o)) = b0A o := by
        intro o
        rcases o with _ | l
        · simp [hSpanEqSpanMono, WittVector.constantCoeff_apply, wittVectorEqCoeff_5, constantCoeffEqZero_2,
            hb0Aux, hxb]
        · simp [hSpanEqSpanMono, WittVector.constantCoeff_apply, wittVectorEqCoeff_5, constantCoeffEqZero_2,
            hb0Aux, hxb]
      congr 1
      · ext c
        simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
      · funext o; exact hb o
    rw [← hxe l, powerSeriesEq, hFinrankBoundEqMvPoly, ← WittVector.constantCoeff_apply, this, hFinrankBoundEqMvPoly]
/-- 用系数定义 mvPolyAux_97。 -/ def mvPolyAux_97 (p : ℕ) (m : ℕ) (μ Ω : Type) [CommRing Ω] :
    WVD.MulSubgroups (psIdl Ω fun _ : μ => m + 1) where
  F γ :=
    { carrier := {P | ∀ a ∈ P.support, γ ≤ (finsuppWeight_2 p m a : ℤ)}
      zero_mem' := by simp
    , add_mem' := by
        classical
        intro P P' hP hP' a ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        · exact hP a h
        · exact hP' a h
      neg_mem' := by
        intro P hP a ha
        rw [support_neg] at ha
        exact hP a ha }
  one := by
    classical
    intro a ha
    have : a = 0 := by
      by_contra h'
      apply mem_support_iff.mp ha
      rw [coeff_one, ite_eq_right (Ne.symm h')]
    subst this
    simp [finsuppWeight_2]
  mul := by
    classical
    intro x y P P' hP hP' a ha
    obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul P P' ha)
    have h3 : finsuppWeight_2 p m (c₁ + c₂) = finsuppWeight_2 p m c₁ + finsuppWeight_2 p m c₂ := by
      unfold finsuppWeight_2; rw [map_add]
    rw [h3]
    push_cast
    exact add_le_add (hP c₁ h₁) (hP' c₂ h₂)
/-- 证明 C r ∈ (mvPolyAux_97 p m μ Ω).F 0。 -/ lemma mvPolyMembership_26 {p : ℕ} {m : ℕ} {μ Ω : Type} [CommRing Ω] (r : Ω) :
    C r ∈ (mvPolyAux_97 p m μ Ω).F 0 := by
  classical
  intro a ha
  have : a = 0 := by
    by_contra h'
    apply mem_support_iff.mp ha
    rw [coeff_C, ite_eq_right (Ne.symm h')]
  subst this
  simp [finsuppWeight_2]
/-- 证明 (z ^ n).coeff j ∈ idealAux_9 p m μ Ω w。 -/ lemma coeffMemIdeal_3 {p : ℕ} [Fact p.Prime] {m : ℕ} {μ Ω : Type} [CommRing Ω] (w n : ℕ)
    (hn : w < n) {z : WittVector p (psIdl Ω fun _ : μ => m + 1)} (hz : WVD.AnalyticAtH (mvPolyAux_97 p m μ Ω) 1 m
        z) :
    ∀ j < m + 1, (z ^ n).coeff j ∈ idealAux_9 p m μ Ω w := by
  intro j hj
  have h := hz.pow n j (Nat.lt_succ_iff.mp hj)
  rw [idealIffSupport_2]
  intro a ha
  have h1 := h a ha
  have h2 : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ (by exact_mod_cast (Nat.Prime.pos Fact.out))
  have h3 : (n : ℤ) * 1 * (p : ℤ) ^ j ≥ (n : ℤ) := by nlinarith
  have : (n : ℤ) ≤ (finsuppWeight_2 p m a : ℤ) := le_trans h3 h1
  omega
/-- 证明维特分量所需的滤过条件。 -/ lemma mvPolyWittVector_12 {p : ℕ} [Fact p.Prime] {m : ℕ} {μ Ω : Type} [Fintype μ] [CommRing Ω]
    (a : WittVector p Ω) (c : μ → Ω) :
    WVD.AnalyticAtH (mvPolyAux_97 p m μ Ω) 1 m (wittVector_9 m a c - WittVector.map C a) := by
  classical
  rw [wittVector_9, add_sub_cancel_left]
  have hC : ∀ r : Ω, C r ∈ (mvPolyAux_97 p m μ Ω).F 0 := mvPolyMembership_26
  have huni : ∀ k : μ, WVD.AnalyticAtH (mvPolyAux_97 p m μ Ω) 1 m (aevalId p (fun _ : μ => m + 1) Ω k) := by
    intro k j hj a ha
    simp only [aevalId, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)] at ha
    have ha2Aux : a ∈ ({Finsupp.single _ 1} : Finset _) := support_monomial_subset ha
    rw [Finset.mem_singleton] at ha2Aux
    subst ha2Aux
    unfold finsuppWeight_2 depAux_2
    erw [Finsupp.weight_single]
    simp only [one_mul, smul_eq_mul]
    push_cast
    have : (1 : ℤ) ≤ ((m + 1 - j : ℕ) : ℤ) := by omega
    nlinarith [pow_pos (show (0 : ℤ) < p by exact_mod_cast (Nat.Prime.pos Fact.out)) j]
  refine Finset.sum_induction _ (WVD.AnalyticAtH (mvPolyAux_97 p m μ Ω) 1 m) (fun _ _ h h' => h.add h') ?_ ?_
  · intro j _ a ha; simp at ha
  · intro k _
    have := (WVD.AnalyticAtH.lamVec (m := m) (p := p) (hC (c k))).mul (huni k)
    simpa using this
/-- 证明维特分量所需的滤过条件。 -/ lemma wittVectorGt_3 {p : ℕ} [Fact p.Prime] {m : ℕ} {μ Ω : Type} [CommRing Ω] (v : WittVector p Ω) :
    WVD.AnalyticAtH (mvPolyAux_97 p m μ Ω) 0 m (WittVector.map (C : Ω →+* psIdl Ω fun _ : μ => m + 1) v) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact mvPolyMembership_26 _
/-- 证明条件 rowAux。 -/ lemma wittVectorGtCoeff {p : ℕ} [Fact p.Prime] {m : ℕ} {ι μ Ω : Type} [Fintype μ] [Field Ω]
    (e : ι → ℤ) (u' : Pt p ι Ω) (u v : WittVector p Ω) (y : Option ι → μ → Ω) (w : ℕ) (huv : u * v
        = 1)
    (l : ι) :
    rowAux (m + 1) (WittVector.map (Ideal.Quotient.mk (idealAux_9 p m μ Ω w))
            (eval₂ (WittVector.map C) (fun o : Option ι => o.elim (wittVector_9 m u (y none))
              fun l => wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y (some l) a) (mvPolyWittVector_6 u v (w + 1)
                  (e l) l) *
              wittVector_9 m u (y none) ^ (-e l).toNat))
      (WittVector.map (Ideal.Quotient.mk (idealAux_9 p m μ Ω w))
        (wittVector_9 m u (y none) ^ (e l).toNat * wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y (some l)
            a)) := by
  set U := wittVector_9 m u (y none) with hU
  set U' := wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y (some l) a with hU'
  set z := WittVector.map (C : Ω →+* psIdl Ω fun _ : μ => m + 1) v * (U - WittVector.map C u) with hz
  set mk := Ideal.Quotient.mk (idealAux_9 p m μ Ω w)
  set φ := (WittVector.truncate (p := p) (m + 1)).comp (WittVector.map mk) with hφ
  have hzI : WVD.AnalyticAtH (mvPolyAux_97 p m μ Ω) 1 m z := by
    have := (wittVectorGt_3 (m := m) (μ := μ) v).mul (mvPolyWittVector_12 (m := m) u (y none))
    simpa using this
  have hz0Aux : φ ((-z) ^ (w + 2)) = 0 := by
    have h1 : rowAux (m + 1) (WittVector.map mk (z ^ (w + 2))) 0 := by
      intro j hj
      rw [WittVector.map_coeff, WittVector.zero_coeff, Ideal.Quotient.eq_zero_iff_mem]
      exact coeffMemIdeal_3 w (w + 2) (by omega) hzI j hj
    rw [wittVectorIff, map_zero] at h1
    rw [neg_pow, map_mul, hφ, RingHom.comp_apply, RingHom.comp_apply, h1, mul_zero]
  have hgU : (WittVector.map C v * ∑ i ∈ Finset.range (w + 1 + 1), (-z) ^ i) * U = 1 - (-z) ^ (w +
      2) := by
    have h1 : WittVector.map (C : Ω →+* psIdl Ω fun _ : μ => m + 1) v * U = 1 + z := by
      rw [hz, mul_sub, ← map_mul, mul_comm v u, huv, map_one]; ring
    have := mul_neg_geom_sum (-z) (w + 2)
    rw [sub_neg_eq_add] at this
    rw [← this, ← h1]; ring
  have hE : eval₂ (WittVector.map C) (fun o : Option ι => o.elim U fun l => wittVector_9 m (u' l)
      fun a => (u' l).coeff 0 * y (some l) a) (mvPolyWittVector_6 u v (w + 1) (e l) l) =
      U ^ (e l).toNat * U' * (WittVector.map C v * ∑ i ∈ Finset.range (w + 1 + 1), (-z) ^ i) ^ (-e
          l).toNat := by
    simp [mvPolyWittVector_6, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_sum, eval₂_neg, eval₂_sub, hz,
        hU']
  rw [wittVectorIff]
  change φ _ = φ _
  rw [hE, mul_assoc, ← mul_pow, hgU, map_mul, map_pow, map_sub, map_one, hz0Aux, sub_zero, one_pow,
      mul_one]
/-- 选取满足所列约束的 x'。 -/ lemma coeffEq_38 (hL : PrimeCharPCond_4) {p : ℕ} [Fact p.Prime] {m : ℕ} {ι μ Ω : Type} [Finite ι]
    [Fintype μ] [Field Ω] [CharP Ω p] (e : ι → ℤ) (x u' : Pt p ι Ω) (u : WittVector p Ω)
    (y : Option ι → μ → Ω) (w : ℕ) (hu : u.coeff 0 ≠ 0)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) :
    ∃ x' : Pt p ι (psIdl Ω fun _ : μ => m + 1),
      EffectiveCurveHeights p m x (fun l a => (x l).coeff 0 * (y (some l) a + e l * y none a / u.coeff 0)) x' ∧
      (∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0) ∧
      ∀ l, rowAux (m + 1)
        (WittVector.map (Ideal.Quotient.mk (idealAux_9 p m μ Ω w)) (x' l * wittVector_9 m u (y none) ^ (-e
            l).toNat))
        (WittVector.map (Ideal.Quotient.mk (idealAux_9 p m μ Ω w))
          (wittVector_9 m u (y none) ^ (e l).toNat * wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y (some l)
              a)) := by
  have := Fintype.ofFinite ι
  obtain ⟨v, huv⟩ := (WittVector.isUnit_of_coeff_zero_ne_zero u hu).exists_right_inv
  obtain ⟨hlinAux, h0⟩ := coeffEq_88 (m := m) hL e x u' u v y (w + 1) huv (Nat.succ_le_succ
      (Nat.zero_le w)) hxu
  exact ⟨_, hlinAux, h0, fun l => wittVectorGtCoeff e u' u v y w huv l⟩
end PrimeCharPCond_12
end Arithmetic.V.SubIffFam
end
end

/- P.M07722 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
open Arithmetic.submoduleMatrix.Core (rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open Arithmetic.V.SubIffFam.PrimeCharPCond_12
/-- 给出系数的等价表达式。 -/ private lemma coeffEq_81 (hL : PrimeCharPCond_4) (hI : PrimeShiftCond) {p : ℕ} [Fact p.Prime] {m : ℕ}
    {K ι μ : Type} [Field K] [CharP K p] [Fintype ι] [Fintype μ] (Q : MatCoeffCarrier K (m + 1) ι) (D : ℕ)
    (e : ι → ℤ) (ε N : ℕ) (R : psIdl K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : Pt p ι A) (u : WittVector p A) (t : ι →
        A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) → (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^
          ε) →
      (∀ l, rowAux (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
            R)
    (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : Pt p ι Ω) (u : WittVector p Ω)
    (y : Option ι → μ → Ω) (I : ProjH fun _ : μ => m + 1)
    (hx : ∀ l, (x l).coeff 0 ≠ 0) (hu : u.coeff 0 ≠ 0) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hy : ε ≠ 0 → ∀ a, y none a = 0)
    (hA : HermiteH p m (finsuppWeight_2 p m I) (shift p m x Q)) :
    u.coeff 0 ^ (N * p ^ m) * (degNeEval p m (fun l a => (x l).coeff 0 *
        (y (some l) a + e l * y none a / u.coeff 0)) (zRange p m (finsuppWeight_2 p m I) (shift p m x
            Q))).coeff I =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        (ev K _ (elimWittVector p m (finsuppWeight_2 p m I) u u' (fun l => (t l).coeff 0) y) R).coeff I := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set w := finsuppWeight_2 p m I with hw
  obtain ⟨x', hlinAux, hx0, hrel⟩ := coeffEq_38 (m := m) hL e x u' u y w hu hxu
  obtain ⟨hAb, nonnegativeLeMax⟩ := hI p m K Ω ι μ Q x _ x' w hA hlinAux
  set mk := Ideal.Quotient.mk (idealAux_9 p m μ Ω w) with hmkImpl
  set U := wittVector_9 m u (y none) with hU
  set U' : Pt p ι (psIdl Ω fun _ : μ => m + 1) := fun l => wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y
      (some l) a
    with hU'
  set T : ι → psIdl Ω fun _ : μ => m + 1 := fun l => mvPolyAux_174 m w ((t l).coeff 0) (y (some l)) with hT
  have hU0Aux : U.coeff 0 = C (u.coeff 0) + elimInrSuccPos m (y none) := wittVectorEqCoeff_5 m u _
  have hcU : constantCoeff (U.coeff 0) = u.coeff 0 := by
    rw [hU0Aux, map_add, constantCoeffEqZero_2, constantCoeff_C, add_zero]
  have hIdealEqRingHom : (Ideal.Quotient.mkₐ K (idealAux_9 p m μ Ω w)).toRingHom = mk := RingHom.ext fun _ =>
      rfl
  have key := hR ((psIdl Ω fun _ : μ => m + 1) ⧸ idealAux_9 p m μ Ω w) (Pt.map mk x') (Pt.map mk U')
    (WittVector.map mk U) (fun l => mk (T l))
    (fun l => by
      rw [Pt.map, WittVector.map_coeff]
      exact isUnitIdeal (by rw [hx0]; exact hx l))
    (by
      rw [WittVector.map_coeff]
      exact isUnitIdeal (by rw [hcU]; exact hu))
    (fun l => by
      have h0 : (t l).coeff 0 * (u' l).coeff 0 = u.coeff 0 ^ ε := by
        have := congrArg (fun z => WittVector.constantCoeff z) (ht l)
        simp only [map_mul, map_pow, WittVector.constantCoeff_apply] at this
        exact this
      have hCoeff13 : (U' l).coeff 0 = C ((u' l).coeff 0) * (1 + elimInrSuccPos m (y (some l))) := by
        rw [hU', wittVectorEqCoeff_5, mulEq_163]; ring
      rw [Pt.map, WittVector.map_coeff, WittVector.map_coeff, ← map_mul, ← map_pow, hCoeff13, hT]
      simp only [mvPolyAux_174]
      have hg : C ((t l).coeff 0) * (∑ i ∈ Finset.range (w + 1), (-elimInrSuccPos m (y (some l))) ^ i) *
          (C ((u' l).coeff 0) * (1 + elimInrSuccPos m (y (some l)))) =
          C (u.coeff 0 ^ ε) - C (u.coeff 0 ^ ε) * (-elimInrSuccPos m (y (some l))) ^ (w + 1) := by
        rw [← h0, map_mul]
        have := mul_neg_geom_sum (-elimInrSuccPos m (y (some l))) (w + 1)
        rw [sub_neg_eq_add] at this
        linear_combination (C ((t l).coeff 0) * C ((u' l).coeff 0)) * this
      rw [hg, map_sub, map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr
        (powMemIdeal_2 (by rw [map_neg, constantCoeffEqZero_2, neg_zero]) w), mul_zero,
            sub_zero]
      rcases eq_or_ne ε 0 with h | h
      · simp [h]
      · rw [hU0Aux, show y none = fun _ => 0 from funext (hy h)]
        simp [elimInrSuccPos, map_pow])
    (fun l => by
      have := hrel l
      simpa only [map_mul, map_pow, Pt.map] using this)
  have hL' : mk (U.coeff 0 ^ (N * p ^ m) * ev K _ x' Q) =
      mk ((∏ l, (x' l).coeff 0) ^ (D * p ^ m) * ev K _ (elimWittVector p m w u u' (fun l => (t l).coeff
          0) y) R) := by
    have e1 : ev K _ (Pt.map mk x') Q = mk (ev K _ x' Q) := by
      rw [← hIdealEqRingHom, ← aevalEq_11]; rfl
    have e2 : ev K _ (Sum.elim (fun o : Option ι => o.elim (WittVector.map mk U) (Pt.map mk U'))
        fun l => WittVector.teichmuller p (mk (T l))) R =
        mk (ev K _ (elimWittVector p m w u u' (fun l => (t l).coeff 0) y) R) := by
      refine Eq.trans (congrArg (fun z => ev K (fun _ : Option ι ⊕ ι => m + 1) z R) (funext fun z
          => ?_))
        (aevalEq_11 (Ideal.Quotient.mkₐ K (idealAux_9 p m μ Ω w)) _ R).symm
      rw [hIdealEqRingHom]
      rcases z with (_ | l) | l
      · rfl
      · rfl
      · change WittVector.teichmuller p _ = WittVector.map _ (WittVector.teichmuller p _)
        rw [WittVector.map_teichmuller]
    rw [e1, e2] at key
    simpa only [map_mul, map_pow, map_prod, Pt.map, WittVector.map_coeff] using key
  have hb : constantCoeff ((∏ l, (x' l).coeff 0) ^ (D * p ^ m)) ≠ 0 := by
    rw [map_pow, map_prod]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun l _ => by rw [hx0]; exact hx l)
  have hc := constantCoeffEq_4 hAb hL' hb rfl
  rw [map_pow, hcU, map_pow, map_prod] at hc
  simp only [hx0] at hc
  rw [← hc, ← nonnegativeLeMax]
  simp only [zRange, coeff_weightedHomogeneousComponent]
  split_ifs with h
  · rfl
  · exact (h rfl).elim
/-- 用单项式权重定义 finsuppWeight_3。 -/ private def finsuppWeight_3 (p : ℕ) {ζ : Type} {dep : ζ → ℕ} (a : ProjH dep) : ℕ :=
  Finsupp.weight (fun v : inrE dep => p ^ v.1.2) a
/-- 用支撑定义 depAux_53。 -/ private def depAux_53 (p : ℕ) {ζ : Type} (dep : ζ → ℕ) (K : Type) [CommRing K] (γ : ℤ) : Set (psIdl K dep)
    :=
  {x | ∀ a ∈ x.support, (finsuppWeight_3 p a : ℤ) ≤ γ}
/-- 证明 x * y ∈ depAux_53 p dep K (γ + δ)。 -/ private lemma mulMemDep_11 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x y : psIdl K dep} (hx : x ∈ depAux_53 p dep K γ) (hy : y ∈ depAux_53 p dep K δ) :
    x * y ∈ depAux_53 p dep K (γ + δ) := by
  classical
  intro a ha
  obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul x y ha)
  have e₁ := hx a₁ h₁
  have e₂ := hy a₂ h₂
  unfold finsuppWeight_3 at e₁ e₂ ⊢
  rw [map_add, Nat.cast_add]
  omega
/-- 证明 x ∈ depAux_53 p dep K δ。 -/ private lemma depBound_6 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x : psIdl K dep} (hx : x ∈ depAux_53 p dep K γ) (h : γ ≤ δ) : x ∈ depAux_53 p dep K δ :=
  fun a ha => (hx a ha).trans h
/-- 证明 X v ∈ depAux_53 p dep K (p ^ v.1.2 : ℕ)。 -/ private lemma depMembership_20 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (v : inrE dep) :
    X v ∈ depAux_53 p dep K (p ^ v.1.2 : ℕ) := by
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [finsuppWeight_3, Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 用系数定义 dep4。 -/ private def dep4 (p m : ℕ) (ζ μ K : Type) [Field K] :
    WVD.MulSubgroups (psIdl (psIdl K fun _ : ζ => m + 1) fun _ : μ => m + 1) where
  F γ :=
    { carrier := {P | ∀ b, P.coeff b ∈ depAux_53 p (fun _ : ζ => m + 1) K (γ + finsuppWeight_3 p b)}
    , add_mem' := fun {P Q} hP hQ b a ha => by
        classical
        rw [show (P + Q).coeff b = P.coeff b + Q.coeff b by simp] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        · exact hP b a h
        · exact hQ b a h
      zero_mem' := fun b a ha => by simp at ha
      neg_mem' := fun {P} hP b a ha => by
        rw [coeff_neg, support_neg] at ha
        exact hP b a ha }
  one := fun b a ha => by
    classical
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [support_one, Finset.mem_singleton] at ha
      subst ha
      simp [finsuppWeight_3]
    · simp at ha
  mul := fun {x y P Q} hP hQ b a ha => by
    classical
    rw [coeff_mul] at ha
    obtain ⟨⟨b₁, b₂⟩, hb, ha'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
    have h := mulMemDep_11 (hP b₁) (hQ b₂) a ha'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have : finsuppWeight_3 p b = finsuppWeight_3 p b₁ + finsuppWeight_3 p b₂ := by rw [← hb]; unfold finsuppWeight_3; rw [map_add]
    rw [this, Nat.cast_add]
    linarith
/-- 证明 (dep4 p m ζ μ K).F 单调。 -/ private lemma monotoneDep (p m : ℕ) (ζ μ K : Type) [Field K] : Monotone (dep4 p m ζ μ K).F :=
  fun _ _ h _ hP b => depBound_6 (hP b) (by linarith)
/-- 证明左端属于 (dep4 p m ζ μ K).F γ。 -/ private lemma addMemDep_2 {p m : ℕ} {ζ μ K : Type} [Field K] {γ : ℤ} {c : psIdl K fun _ : ζ => m + 1}
    (hc : c ∈ depAux_53 p _ K γ) : (C c : psIdl _ fun _ : μ => m + 1) ∈ (dep4 p m ζ μ K).F γ := by
  classical
  intro b a ha
  rw [coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simpa [finsuppWeight_3] using hc a ha
  · simp at ha
/-- 证明给定的归属条件。 -/ private lemma addMemDep {p m : ℕ} {ζ μ K : Type} [Field K] (v : inrE fun _ : μ => m + 1) :
    (X v : psIdl (psIdl K fun _ : ζ => m + 1) fun _ : μ => m + 1) ∈
      (dep4 p m ζ μ K).F (-(p ^ v.1.2 : ℕ) : ℤ) := by
  classical
  intro b a ha
  rw [coeff_X] at ha
  split_ifs at ha with h
  · subst h
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simp [finsuppWeight_3, Finsupp.weight_apply, Finsupp.sum_single_index]
  · simp at ha
/-- 归纳得维特分量所需的滤过条件。 -/ private lemma sumMembership_30 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {γ : ℤ} {m : ℕ}
    {α : Type} (s : Finset α) (f : α → WittVector p S) (h : ∀ i ∈ s, WVD.AnalyticAtH Φ γ m (f i)) :
    WVD.AnalyticAtH Φ γ m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j _; simp [(Φ.F _).zero_mem]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun i hi' => h i (Finset.mem_insert_of_mem
        hi'))
/-- 证明维特分量所需的滤过条件。 -/ private lemma univGt {p : ℕ} {m : ℕ} {ζ μ K : Type} [Field K] (k : μ) :
    WVD.AnalyticAtH (dep4 p m ζ μ K) (-1) m (aevalId p (fun _ : μ => m + 1) (psIdl K fun _ : ζ => m + 1) k) := by
  intro j hj
  simp only [aevalId, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  have := addMemDep (p := p) (ζ := ζ) (K := K) (⟨(k, j), Nat.lt_succ_of_le hj⟩ : inrE fun _ : μ
      => m + 1)
  simpa using this
/-- 证明维特分量所需的滤过条件。 -/ private lemma depWittVector_3 {p : ℕ} [Fact p.Prime] {m : ℕ} {ζ μ K : Type} [Field K] [Fintype μ]
    (a : WittVector p (psIdl K fun _ : ζ => m + 1)) (c : μ → psIdl K fun _ : ζ => m + 1)
    (ha : ∀ j ≤ m, a.coeff j ∈ depAux_53 p _ K (p ^ j : ℕ)) (hc : ∀ k, c k ∈ depAux_53 p _ K 2) :
    WVD.AnalyticAtH (dep4 p m ζ μ K) 1 m (wittVector_9 m a c) := by
  unfold wittVector_9
  refine WVD.AnalyticAtH.add ?_ (sumMembership_30 _ _ fun k _ => ?_)
  · intro j hj
    rw [WittVector.map_coeff]
    have := addMemDep_2 (μ := μ) (ha j hj)
    simpa using this
  · have h := (WVD.AnalyticAtH.lamVec (m := m) (p := p) (addMemDep_2 (μ := μ) (hc k))).mul (univGt (p :=
      p) (ζ := ζ) (K := K) k)
    norm_num at h
    exact h
/-- 归纳得 x ^ n ∈ Φ.F 0。 -/ private lemma powMembership_4 {S : Type} [CommRing S] (Φ : WVD.MulSubgroups S) {x : S} (hx : x ∈ Φ.F 0) (n : ℕ) :
    x ^ n ∈ Φ.F 0 := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ]; simpa using Φ.mul ih hx
/-- 证明左端属于 (dep4 p m ζ μ K).F 1。 -/ private lemma depMembership_26 {p m w : ℕ} {ζ μ K : Type} [Field K] [Fintype μ]
    {t : psIdl K fun _ : ζ => m + 1} {c : μ → psIdl K fun _ : ζ => m + 1} (ht : t ∈ depAux_53 p _ K 1)
    (hc : ∀ k, c k ∈ depAux_53 p _ K 1) : mvPolyAux_174 m w t c ∈ (dep4 p m ζ μ K).F 1 := by
  unfold mvPolyAux_174
  have hL : elimInrSuccPos m c ∈ (dep4 p m ζ μ K).F 0 := by
    unfold elimInrSuccPos
    refine AddSubgroup.sum_mem _ fun k _ => ?_
    have := (dep4 p m ζ μ K).mul (addMemDep_2 (μ := μ) (hc k))
      (addMemDep (p := p) (ζ := ζ) (K := K) (⟨(k, 0), Nat.succ_pos m⟩ : inrE fun _ : μ => m + 1))
    simpa using this
  have hs : ∑ i ∈ Finset.range (w + 1), (-elimInrSuccPos m c) ^ i ∈ (dep4 p m ζ μ K).F 0 :=
    AddSubgroup.sum_mem _ fun i _ => powMembership_4 _ (AddSubgroup.neg_mem _ hL) i
  simpa using (dep4 p m ζ μ K).mul (addMemDep_2 (μ := μ) ht) hs
/-- 证明给定的归属条件。 -/ private lemma aevalEqMemDep {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) (j : ℕ) (hj : j ≤ m) :
    (aevalId p (fun _ : ζ => m + 1) K v).coeff j ∈ depAux_53 p (fun _ : ζ => m + 1) K (p ^ j : ℕ) := by
  have h := depMembership_20 (p := p) (K := K) (dep := fun _ : ζ => m + 1) ⟨(v, j), Nat.lt_succ_of_le hj⟩
  simp only [aevalId, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  exact h
/-- 证明给定的归属条件。 -/ private lemma aevalEqMemPow {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) :
    (aevalId p (fun _ : ζ => m + 1) K v).coeff 0 ∈ depAux_53 p (fun _ : ζ => m + 1) K 1 := by
  simpa using aevalEqMemDep (p := p) (K := K) v 0 (Nat.zero_le m)
/-- 给出 idlEqP p 1 a * (p : ℝ) ^ m 的等价表达式。 -/ private lemma powEqFinsupp {p m : ℕ} [Fact p.Prime] {ζ : Type} (a : ProjH fun _ : ζ => m + 1) :
    idlEqP p 1 a * (p : ℝ) ^ m = finsuppWeight_3 p a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, finsuppWeight_3, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [natBd, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring
/-- 化简左端为 (finsuppWeight_3 p a : ℤ)。 -/ private lemma finsuppEqFinsuppWeight {p : ℕ} {ζ : Type} {dep : ζ → ℕ} (a : ProjH dep) :
    Finsupp.weight (fun v : inrE dep => ((p ^ v.1.2 : ℕ) : ℤ)) a = (finsuppWeight_3 p a : ℤ) := by
  simp only [finsuppWeight_3, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_mul]
/-- 证明关于 univAux_13 的条件。 -/ private lemma univAux_13 {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι μ : Type} [Field K]
    [Fintype μ] (k θ : ℕ) (R : psIdl K fun _ : Option ι ⊕ ι => m + 1)
    (hR : R ∈ smDep p (fun _ : Option ι ⊕ ι => m + 1) K 1 k) (I : ProjH fun _ : μ => m + 1)
    (hI : idlEqP p 1 I ≤ θ) :
    let univ := aevalId p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K
    (ev K _ (elimWittVector p m (finsuppWeight_2 p m I) (univ (.inl (.inl none))) (fun l => univ (.inl (.inl
        (some l))))
      (fun l => (univ (.inl (.inr l))).coeff 0) (fun o a => (univ (.inr (o, a))).coeff 0)) R).coeff
          I ∈
      smDep p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ) := by
  intro univ
  have hΦ := monotoneDep p m ((Option ι ⊕ ι) ⊕ Option ι × μ) μ K
  set Φ := dep4 p m ((Option ι ⊕ ι) ⊕ Option ι × μ) μ K with depAux_147
  have hargs : ∀ z, WVD.AnalyticAtH Φ 1 m (elimWittVector p m (finsuppWeight_2 p m I) (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)
      (fun o a => (univ (.inr (o, a))).coeff 0) z) := by
    rintro ((_ | l) | l)
    · exact depWittVector_3 _ _ (fun j hj => aevalEqMemDep _ j hj)
        (fun k => depBound_6 (aevalEqMemPow _) (by norm_num))
    · have hc : ∀ b, (univ (.inl (.inl (some l)))).coeff 0 * (univ (.inr (some l, b))).coeff 0 ∈
          depAux_53 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 2 := fun b => by
        have h := mulMemDep_11
          (aevalEqMemPow (p := p) (K := K) (m := m) (ζ := (Option ι ⊕ ι) ⊕ Option ι × μ)
            (.inl (.inl (some l))))
          (aevalEqMemPow (p := p) (K := K) (m := m) (ζ := (Option ι ⊕ ι) ⊕ Option ι × μ)
            (.inr (some l, b)))
        norm_num at h
        exact h
      exact depWittVector_3 _ _ (fun j hj => aevalEqMemDep _ j hj) hc
    · exact WVD.AnalyticAtH.lamVec (depMembership_26 (aevalEqMemPow _) fun k => aevalEqMemPow _)
  have hG : ev K _ (elimWittVector p m (finsuppWeight_2 p m I) (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)
      (fun o a => (univ (.inr (o, a))).coeff 0)) R ∈ Φ.F ((k * p ^ m : ℕ) : ℤ) := by
    refine WVD.MulSubgroups.mvPLeSupp Φ hΦ ?_ (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) _ _ R ?_ ?_
    · intro c
      classical
      rw [MvPolynomial.algebraMap_apply]
      refine addMemDep_2 (γ := 0) ?_
      intro a ha
      rw [MvPolynomial.algebraMap_apply, mem_support_iff, coeff_C] at ha
      split_ifs at ha with h
      · subst h; simp [finsuppWeight_3]
      · exact absurd rfl ha
    · intro v _
      have := hargs v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      simpa using this
    · intro a ha
      rw [finsuppEqFinsuppWeight]
      have h1 := hR ha
      simp only [Set.mem_ofPred_eq] at h1
      have h2 := powEqFinsupp (p := p) a
      have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := by
        have := (Fact.out : p.Prime).pos; positivity
      have : (finsuppWeight_3 p a : ℝ) ≤ k * (p : ℝ) ^ m := by
        rw [← h2]; exact mul_le_mul_of_nonneg_right h1 hpmAux.le
      exact_mod_cast this
  rw [smDep, mem_restrictSupport_iff]
  intro a ha
  have h1 := hG I a ha
  have h2 := powEqFinsupp (p := p) a
  have h3 := powEqFinsupp (p := p) I
  have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  change idlEqP p 1 a ≤ ((k + θ : ℕ) : ℝ)
  have h1Impl : (finsuppWeight_3 p a : ℝ) ≤ k * (p : ℝ) ^ m + finsuppWeight_3 p I := by exact_mod_cast h1
  have h4 : idlEqP p 1 I * (p : ℝ) ^ m ≤ θ * (p : ℝ) ^ m := mul_le_mul_of_nonneg_right hI hpmAux.le
  have : idlEqP p 1 a * (p : ℝ) ^ m ≤ ((k + θ : ℕ) : ℝ) * (p : ℝ) ^ m := by
    push_cast; nlinarith
  exact le_of_mul_le_mul_right this hpmAux
/-- 证明条件 ArithCond_61。 -/ theorem univCoeffEq : ArithCond_61 := by
  intro hL hI p _ m K ι μ _ _ _ _ Q D k θ e ε N I hT hθ
  obtain ⟨R, aevalCoeff_5, hR⟩ := hT
  refine ⟨_, univAux_13 k θ R aevalCoeff_5 I hθ, ?_⟩
  intro Ω _ _ x u' t u y w hx hu ht hxu hy hA hw
  have hww : w = finsuppWeight_2 p m I := hw.symm
  subst hww
  rw [coeffEq_81 hL hI Q D e ε N R hR Ω x u' t u (fun o a => (y (o, a)).coeff 0) I hx hu ht hxu
    (fun h a => by simp [hy h a]) hA]
  congr 1
  set φ := ev K (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1)
    (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) with hφ
  have hφc : ∀ P : psIdl (psIdl K fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) fun _ : μ => m + 1,
      φ (P.coeff I) = (MvPolynomial.mapAlgHom φ P).coeff I := fun P => by
    rw [MvPolynomial.mapAlgHom_apply, coeff_map]; rfl
  have hmapAux : (MvPolynomial.mapAlgHom (σ := inrE fun _ : μ => m + 1) φ).toRingHom =
      MvPolynomial.map (φ : _ →+* Ω) := RingHom.ext fun P => by simp
  rw [hφc, aevalEq_11 (MvPolynomial.mapAlgHom φ), hmapAux, mvPolyEqWittVector]
  have hX : ∀ v : (Option ι ⊕ ι) ⊕ Option ι × μ, ∀ j (hj : j < m + 1),
      φ (X (σ := inrE fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) ⟨(v, j), hj⟩) =
        (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v).coeff j := by
    intro v j hj
    rw [hφ]
    unfold ev
    erw [aeval_X]
  have hE : ∀ v, rowAux (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v)
      (WittVector.map (φ : _ →+* Ω) (aevalId p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K v))
          := by
    intro v j hj
    rw [WittVector.map_coeff]
    simp only [aevalId, WittVector.coeff_mk, dite_eq_left hj]
    exact (hX v j hj).symm
  have h0 : ∀ v, (WittVector.map (φ : _ →+* Ω)
      (aevalId p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K v)).coeff 0 =
        (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v).coeff 0 :=
    fun v => ((hE v) 0 (Nat.succ_pos m)).symm
  have hc := evalEqWittVectorEq (K := K) m (finsuppWeight_2 p m I) (hE (.inl (.inl none)))
    (fun l => hE (.inl (.inl (some l)))) (fun l => (h0 (.inl (.inl (some l)))).symm)
    (fun l => (t l).coeff 0) (fun o a => (y (o, a)).coeff 0) R
  refine Eq.trans (congrArg (fun P => P.coeff I) hc) ?_
  have ht0Aux : (fun l => (t l).coeff 0) = (φ : _ →+* Ω) ∘ fun l =>
      (aevalId p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K (.inl (.inr l))).coeff 0 :=
    funext fun l => (h0 (.inl (.inr l))).symm.trans (by rw [WittVector.map_coeff]; rfl)
  have hy0 : (fun o a => (y (o, a)).coeff 0) = fun o a => (φ : _ →+* Ω)
      ((aevalId p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K (.inr (o, a))).coeff 0) :=
    funext fun o => funext fun a => (h0 (.inr (o, a))).symm.trans (by rw [WittVector.map_coeff])
  rw [ht0Aux, hy0]
end Arithmetic.V.SubIffFam
end
end

/- P.M64198 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam.AevalEqBindAlgHomCTheory
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 用单项式权重定义 finsuppWeight_4。 -/ def finsuppWeight_4 (p m : ℕ) {κ : Type} (a : ProjH fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v : inrE fun _ : κ => m + 1 => depAux_2 p m v.1.2) a
/-- 用单项式权重定义 sumElimAux。 -/ def sumElimAux (p m : ℕ) {μ ν : Type} (a : ProjH fun _ : μ ⊕ ν => m + 1) : ℕ :=
  Finsupp.weight
    (fun v : inrE fun _ : μ ⊕ ν => m + 1 => Sum.elim (fun _ => 0) (fun _ => p ^ v.1.2) v.1.1) a
/-- 用支撑定义 idealAux_9。 -/ def idealAux_9 (p m : ℕ) (μ ν Ω : Type) [Field Ω] (t d : ℕ) :
    Ideal (psIdl Ω fun _ : μ ⊕ ν => m + 1) :=
  { carrier := {P | ∀ a ∈ P.support, d ≤ sumElimAux p m a ∨ t ≤ finsuppWeight_4 p m a}
    zero_mem' := by simp
  , add_mem' := by
      classical
      intro P Q hP hQ a ha
      rcases Finset.mem_union.1 (support_add ha) with h | h
      · exact hP a h
      · exact hQ a h
    smul_mem' := by
      classical
      intro c P hP a ha
      rw [smul_eq_mul] at ha
      obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
      rcases hP a' ha' with h | h
      · left
        exact h.trans (by unfold sumElimAux; rw [map_add]; exact Nat.le_add_left _ _)
      · right
        exact h.trans (by unfold finsuppWeight_4; rw [map_add]; exact Nat.le_add_left _ _) }
/-- 用支撑定义 idealAux_11。 -/ def idealAux_11 (p m : ℕ) (κ S : Type) [CommRing S] (t : ℕ) : Ideal (psIdl S fun _ : κ => m + 1) :=
  { carrier := {P | HermiteH p m t P}
    zero_mem' := by simp [HermiteH]
  , add_mem' := by
      classical
      intro P Q hP hQ a ha
      rcases Finset.mem_union.1 (support_add ha) with h | h
      · exact hP a h
      · exact hQ a h
    smul_mem' := by
      classical
      intro c P hP a ha
      rw [smul_eq_mul] at ha
      obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
      exact (hP a' ha').trans (by rw [map_add]; exact Nat.le_add_left _ _) }
/-- 取值为 ⟨(.inl v.1.1, v.1.2), v.2⟩。 -/ def elimInr_23 {μ ν : Type} (v : inrE fun _ : μ => m + 1) : inrE fun _ : μ ⊕ ν => m + 1 :=
  ⟨(.inl v.1.1, v.1.2), v.2⟩
/-- 用代入值定义 polynomialAux_21。 -/ def polynomialAux_21 (p m : ℕ) (μ ν Ω : Type) [Field Ω] :
    (psIdl Ω fun _ : μ ⊕ ν => m + 1) →ₐ[Ω] Polynomial (psIdl Ω fun _ : μ ⊕ ν => m + 1) :=
  aeval fun v =>
    Polynomial.X ^ Sum.elim (fun _ => 0) (fun _ => p ^ v.1.2) v.1.1 * Polynomial.C (X v)
/-- 用维特向量定义 mvPolyWittVector_10。 -/ def mvPolyWittVector_10 {K Ω σ ν : Type} [Field K] [Field Ω] [Algebra K Ω]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p Ω) :=
  Sum.elim 0 fun i => (ρ i).map (WittVector.map (algebraMap K Ω))
omit [Fact p.Prime] in
/-- 证明两组条件等价。 -/ theorem idealIffSupport {μ ν Ω : Type} [Field Ω] {t d : ℕ}
    {P : psIdl Ω fun _ : μ ⊕ ν => m + 1} :
    P ∈ idealAux_9 p m μ ν Ω t d ↔ ∀ a ∈ P.support, d ≤ sumElimAux p m a ∨ t ≤ finsuppWeight_4 p m a :=
  Iff.rfl
omit [Fact p.Prime] in
/-- 证明左端属于 idealAux_9 p m μ ν Ω t (d + e)。 -/ theorem mulMemIdeal_2 {μ ν Ω : Type} [Field Ω] {t d e : ℕ} {P P' : psIdl Ω fun _ : μ ⊕ ν => m + 1}
    (hP : P ∈ idealAux_9 p m μ ν Ω t d) (hP' : P' ∈ idealAux_9 p m μ ν Ω t e) :
    P * P' ∈ idealAux_9 p m μ ν Ω t (d + e) := by
  classical
  rw [idealIffSupport] at hP hP' ⊢
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P P' ha)
  have hr : sumElimAux p m (b + c) = sumElimAux p m b + sumElimAux p m c := by
    simp only [sumElimAux, map_add]
  have hl : finsuppWeight_4 p m (b + c) = finsuppWeight_4 p m b + finsuppWeight_4 p m c := by
    simp only [finsuppWeight_4, map_add]
  rcases hP b hb with h1 | h1 <;> rcases hP' c hc with h2 | h2 <;>
    first | (left; omega) | (right; omega)
omit [Fact p.Prime] in
/-- 证明 P ∈ idealAux_9 p m μ ν Ω t 0。 -/ theorem pMemIdeal_3 {μ ν Ω : Type} [Field Ω] {t : ℕ} (P : psIdl Ω fun _ : μ ⊕ ν => m + 1) :
    P ∈ idealAux_9 p m μ ν Ω t 0 :=
  idealIffSupport.mpr fun _ _ => Or.inl (Nat.zero_le _)
omit [Fact p.Prime] in
/-- 估计 idealAux_9 p m μ ν Ω t d 的上界。 -/ theorem idealBound_17 {μ ν Ω : Type} [Field Ω] {t d d' : ℕ} (h : d' ≤ d) :
    idealAux_9 p m μ ν Ω t d ≤ idealAux_9 p m μ ν Ω t d' := by
  intro P hP
  rw [idealIffSupport] at hP ⊢
  intro a ha
  rcases hP a ha with h1 | h1
  · exact Or.inl (h.trans h1)
  · exact Or.inr h1
omit [Fact p.Prime] in
/-- 给出 sumElimAux p m a 的等价表达式。 -/ theorem sumElimEqInr {μ ν : Type} [Fintype ν] [DecidableEq μ] [DecidableEq ν]
    (a : ProjH fun _ : μ ⊕ ν => m + 1) : sumElimAux p m a = ∑ k, domDeg p a (.inr k) := by
  simp only [sumElimAux, domDeg, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rcases v with ⟨⟨l | k, j⟩, hj⟩
  · simp
  · simp
omit [Fact p.Prime] in
/-- 归纳得 P ^ e ∈ idealAux_9 p m μ ν Ω t (e * d)。 -/ theorem powMemIdeal_2 {μ ν Ω : Type} [Field Ω] {t d : ℕ} {P : psIdl Ω fun _ : μ ⊕ ν => m + 1}
    (h : P ∈ idealAux_9 p m μ ν Ω t d) (e : ℕ) : P ^ e ∈ idealAux_9 p m μ ν Ω t (e * d) := by
  induction e with
  | zero => simpa using pMemIdeal_3 (p := p) (t := t) (1 : psIdl Ω fun _ : μ ⊕ ν => m + 1)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact mulMemIdeal_2 ih h
omit [Fact p.Prime] in
/-- 证明给定的归属条件。 -/ theorem prodMemIdeal {μ ν ν' Ω : Type} [Field Ω] {t : ℕ}
    (g : (inrE fun _ : ν' => m + 1) → psIdl Ω fun _ : μ ⊕ ν => m + 1)
    (hg : ∀ u, g u ∈ idealAux_9 p m μ ν Ω t (p ^ u.1.2)) (a : ProjH fun _ : ν' => m + 1) :
    a.prod (fun u e => g u ^ e) ∈ idealAux_9 p m μ ν Ω t (a.sum fun u e => e * p ^ u.1.2) := by
  classical
  unfold Finsupp.prod Finsupp.sum
  induction a.support using Finset.induction_on with
  | empty => simpa using pMemIdeal_3 (p := p) (t := t) (1 : psIdl Ω fun _ : μ ⊕ ν => m + 1)
  | insert u s hu ih =>
    rw [Finset.prod_insert hu, Finset.sum_insert hu]
    exact mulMemIdeal_2 (powMemIdeal_2 (hg u) _) ih
/-- 证明左端属于 idealAux_9 p m μ ν Ω t (θ * p ^ m)。 -/ theorem aevalMemIdeal {K μ ν ν' Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {t θ : ℕ}
    (g : (inrE fun _ : ν' => m + 1) → psIdl Ω fun _ : μ ⊕ ν => m + 1)
    (hg : ∀ u, g u ∈ idealAux_9 p m μ ν Ω t (p ^ u.1.2))
    {P : psIdl K fun _ : ν' => m + 1} (hP : P ∈ smDep3 p (fun _ : ν' => m + 1) K 1 θ) :
    aeval g P ∈ idealAux_9 p m μ ν Ω t (θ * p ^ m) := by
  classical
  unfold smDep3 at hP
  rw [mem_restrictSupport_iff] at hP
  rw [P.as_sum, map_sum]
  refine Ideal.sum_mem _ fun a ha => ?_
  rw [aeval_monomial]
  refine Ideal.mul_mem_left _ _ (idealBound_17 ?_ (prodMemIdeal g hg a))
  have hdegAux : (θ : ℝ) ≤ idlEqP p (1 : ν' → ℝ) a := hP (Finset.mem_coe.2 ha)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key : idlEqP p (1 : ν' → ℝ) a * (p : ℝ) ^ m = ((a.sum fun u e => e * p ^ u.1.2 : ℕ) : ℝ) := by
    simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum, Nat.cast_mul,
      Nat.cast_pow, natBd, Pi.one_apply, one_mul, nsmul_eq_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    field_simp
    ring
  have h2 : (θ : ℝ) * (p : ℝ) ^ m ≤ ((a.sum fun u e => e * p ^ u.1.2 : ℕ) : ℝ) := by
    rw [← key]; exact mul_le_mul_of_nonneg_right hdegAux (by positivity)
  exact_mod_cast h2
/-- 归纳得 eval₂ c (a + h) f - eval₂ c a f ∈ I。 -/ theorem evalMemI {A B ι : Type} [CommRing A] [CommRing B] (c : A →+* B) (a h : ι → B)
    (I : Ideal B) (hh : ∀ l, h l ∈ I) (f : MvPolynomial ι A) :
    eval₂ c (a + h) f - eval₂ c a f ∈ I := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg =>
    have : eval₂ c (a + h) (f + g) - eval₂ c a (f + g) =
        (eval₂ c (a + h) f - eval₂ c a f) + (eval₂ c (a + h) g - eval₂ c a g) := by
      simp only [eval₂_add]; ring
    rw [this]
    exact I.add_mem hf hg
  | mul_X f n hf =>
    have : eval₂ c (a + h) (f * X n) - eval₂ c a (f * X n) =
        (eval₂ c (a + h) f - eval₂ c a f) * a n + eval₂ c (a + h) f * h n := by
      simp only [eval₂_mul, eval₂_X, Pi.add_apply]; ring
    rw [this]
    exact I.add_mem (I.mul_mem_right _ hf) (I.mul_mem_left _ (hh n))
/-- 证明 (a + b).coeff j = b.coeff j。 -/ theorem coeffEq_28 {S : Type} [CommRing S] (a b : WittVector p S) (j : ℕ)
    (h : ∀ r ≤ j, a.coeff r = 0) : (a + b).coeff j = b.coeff j := by
  have ha : WittVector.truncate (j + 1) a = 0 := by
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero]
    exact h i (Nat.lt_succ_iff.mp i.2)
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)))
    (map_add (WittVector.truncate (p := p) (R := S) (j + 1)) a b)
  rw [ha, zero_add, WittVector.coeff_truncate, WittVector.coeff_truncate] at this
  exact this
/-- 给出 (eval₂ c x f).coeff j 的等价表达式。 -/ theorem evalEq_79 {A S ι : Type} [CommRing A] [CommRing S] (c : A →+* WittVector p S)
    (x y : Pt p ι S) (f : MvPolynomial ι A) (j : ℕ)
    (h : ∀ l, ∀ r ≤ j, (x l).coeff r = (y l).coeff r) :
    (eval₂ c x f).coeff j = (eval₂ c y f).coeff j := by
  have hxy : (⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ x) =
      ⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ y := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, WittVector.coeff_truncate]
    exact h l i (Nat.lt_succ_iff.mp i.2)
  have key : WittVector.truncate (j + 1) (eval₂ c x f) =
      WittVector.truncate (j + 1) (eval₂ c y f) := by
    rw [eval₂_comp_left, eval₂_comp_left, hxy]
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this
/-- 化简左端为 (mvPolyWittVector p K x f).coeff j。 -/ theorem aevalEqEqCoeff {K ι S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : Pt p ι S) (f : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j ≤ m) :
    ev K (fun _ : ι => m + 1) x ((mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) f).coeff j) =
      (mvPolyWittVector p K x f).coeff j := by
  set φ := APF.PPM.WCP.ev (p := p) K (fun _ : ι => m + 1) x with hφ
  have hmapAux : (WittVector.map (p := p) φ.toRingHom).comp
      (WittVector.map (algebraMap K (psIdl K fun _ : ι => m + 1))) =
        WittVector.map (p := p) (algebraMap K S) := by
    refine RingHom.ext fun a => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have h1 :
      φ ((mvPolyWittVector p K (APF.PPM.WCP.aevalId p (fun _ : ι => m + 1) K) f).coeff j) =
      (WittVector.map (p := p) φ.toRingHom
        (mvPolyWittVector p K (APF.PPM.WCP.aevalId p (fun _ : ι => m + 1) K) f)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  simp only [Arithmetic.submoduleMatrix.RationalPointAux.mvPolyWittVector, coe_eval₂Hom]
  rw [eval₂_comp_left, hmapAux]
  refine evalEq_79 _ _ _ f j fun l r hr => ?_
  simp only [Function.comp_apply, WittVector.map_coeff, APF.PPM.WCP.aevalId,
    WittVector.coeff_mk]
  split
  · rw [hφ, APF.PPM.WCP.ev]
    exact MvPolynomial.aeval_X _ _
  · omega
omit [Fact p.Prime] in
/-- 证明单射性。 -/ theorem injectiveElimInr_4 {μ ν : Type} : Function.Injective (elimInr_23 (m := m) (μ := μ) (ν := ν)) := by
  intro a b h
  have h' := congrArg Subtype.val h
  simp only [elimInr_23, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)
omit [Fact p.Prime] in
/-- 证明条件 HermiteH。 -/ theorem renameElimInr_2 {μ ν S : Type} [CommRing S] {t : ℕ} {P : psIdl S fun _ : μ => m + 1}
    (h : HermiteH p m t P) : HermiteH p m t (rename (elimInr_23 (m := m) (ν := ν)) P) := by
  classical
  intro a ha
  rw [support_rename_of_injective injectiveElimInr_4, Finset.mem_image] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  have := h b hb
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
  simpa [Finsupp.weight_apply, elimInr_23] using this
/-- 证明条件 EffectiveCurveHeights。 -/ theorem wittVectorGt_2 {ι μ ν S : Type} [CommRing S] [Fintype μ] [Fintype ν] (x : Pt p ι S)
    (J : ι → μ → S) (x₀ : Pt p ι (psIdl S fun _ : μ => m + 1)) (h : EffectiveCurveHeights p m x J x₀) :
    EffectiveCurveHeights p m x (fun l => Sum.elim (J l) (0 : ν → S))
      fun l => WittVector.map (rename (elimInr_23 (m := m) (ν := ν))).toRingHom (x₀ l) := by
  intro v
  have hvAux := renameElimInr_2 (ν := ν) (h v)
  have hC : WittVector.map (C : S →+* psIdl S fun _ : μ ⊕ ν => m + 1) (x v.1.1) =
      WittVector.map (rename (elimInr_23 (m := m) (ν := ν))).toRingHom
        (WittVector.map C (x v.1.1)) := by
    ext n; simp [WittVector.map_coeff]
  rw [hC, ← map_sub, WittVector.map_coeff]
  convert hvAux using 1
  rw [map_sub]
  congr 1
  simp only [degNeEval, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, C_0,
    zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), zero_mul, Finset.sum_const_zero,
    (add_zero), aeval_eq_bind₁, bind₁_X_right, map_sum, map_mul, map_pow, algHom_C, algebraMap_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact (rename_X (R := S) (elimInr_23 (m := m) (ν := ν))
    (⟨(k, v.1.2), v.2⟩ : inrE fun _ : μ => m + 1)).symm
omit [Fact p.Prime] in
/-- 给出 degNeEval p m J (X v) 的等价表达式。 -/ theorem sumEq_35 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (v : inrE fun _ : ι => m + 1) :
    degNeEval p m J (X v) = ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ := by
  unfold degNeEval
  exact aeval_X _ _
/-- 证明条件 EffectiveCurveHeights。 -/ theorem ofFiniteElim (hlength : PrimeCharPCond_4) {ι κ S : Type} [CommRing S] [CharP S p] [Finite ι]
    [Fintype κ] (x : Pt p ι S) (J₀ J₁ : ι → κ → S) (x₁ y : Pt p ι (psIdl S fun _ : κ => m + 1))
    (h₁ : EffectiveCurveHeights p m x J₀ x₁) (h₂ : EffectiveCurveHeights p m 0 J₁ y) : EffectiveCurveHeights p m x (J₀ + J₁) (x₁ + y) := by
  classical
  have := Fintype.ofFinite ι
  have hz : EffectiveCurveHeights p m (Sum.elim x 0) (Sum.elim J₀ J₁) (Sum.elim x₁ y) := by
    rintro ⟨⟨l | l, j⟩, hj⟩
    · have := h₁ ⟨(l, j), hj⟩
      erw [sumEq_35] at this ⊢
      simpa using this
    · have := h₂ ⟨(l, j), hj⟩
      erw [sumEq_35] at this ⊢
      simpa using this
  have h := (hlength p m S (ι ⊕ ι) κ (Sum.elim x 0) (Sum.elim J₀ J₁)).2 _ hz ι
    (fun l => X (.inl l) + X (.inr l))
  have e1 : (fun i => eval (Sum.elim x 0)
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S))) = x := by
    funext i; simp
  have e2 : (fun i k => ∑ l, (eval (Sum.elim x 0) (pderiv l
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S)))).coeff 0 *
        Sum.elim J₀ J₁ l k) = J₀ + J₁ := by
    funext i k
    have hc : ∀ a : ι,
        (if i = a then (1 : WittVector p S) else 0).coeff 0 = if i = a then 1 else 0 :=
      fun a => by split_ifs <;> simp
    simp [pderiv_X, Pi.single_apply, Fintype.sum_sum_type, hc]
  have e3A : (fun i => eval₂ (WittVector.map C) (Sum.elim x₁ y)
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S))) = x₁ + y := by
    funext i; simp
  rw [e1, e2, e3A] at h
  exact h
/-- 化简左端为 (mvPolyWittVector p K x f).coeff 0。 -/ theorem constantCoeffEqCoeff_2 {K ι κ Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype κ]
    (x : Pt p ι Ω) (J : ι → κ → Ω) (x' : Pt p ι (psIdl Ω fun _ : κ => m + 1)) (h : EffectiveCurveHeights p m x J x')
    (f : MvPolynomial ι (WittVector p K)) :
    constantCoeff ((mvPolyWittVector p K x' f).coeff 0) = (mvPolyWittVector p K x f).coeff 0 := by
  have h0 : ∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0 := by
    intro l
    have hA := h ⟨(l, 0), Nat.succ_pos m⟩
    have hc : constantCoeff ((x' l - WittVector.map C (x l)).coeff 0 -
        degNeEval p m J (X ⟨(l, 0), Nat.succ_pos m⟩)) = 0 := by
      by_contra hNeA
      have := hA 0 (by rw [mem_support_iff, ← constantCoeff_eq]; exact hNeA)
      simp at this
    have hs : ∀ a b : WittVector p (psIdl Ω fun _ : κ => m + 1),
        (a - b).coeff 0 = a.coeff 0 - b.coeff 0 := fun a b => by
      simpa [WittVector.constantCoeff_apply] using map_sub WittVector.constantCoeff a b
    erw [sumEq_35] at hc
    rw [hs] at hc
    simp only [WittVector.map_coeff, pow_zero, pow_one, map_sub, constantCoeff_C, map_sum,
      map_mul] at hc
    rw [Finset.sum_eq_zero (fun k _ => by erw [constantCoeff_X]; exact mul_zero _)] at hc
    rw [sub_zero] at hc
    exact sub_eq_zero.mp hc
  have hmapAux : (WittVector.map (p := p) (constantCoeff : (psIdl Ω fun _ : κ => m + 1) →+* Ω)).comp
      (WittVector.map (algebraMap K (psIdl Ω fun _ : κ => m + 1))) =
        WittVector.map (p := p) (algebraMap K Ω) := by
    ext a n
    simp [WittVector.map_coeff]
  calc constantCoeff ((mvPolyWittVector p K x' f).coeff 0)
      = (WittVector.map (p := p) (constantCoeff : (psIdl Ω fun _ : κ => m + 1) →+* Ω)
          (mvPolyWittVector p K x' f)).coeff 0 := by
        rw [WittVector.map_coeff]
    _ = (eval₂ (WittVector.map (algebraMap K Ω))
          (fun l => WittVector.map constantCoeff (x' l)) f).coeff 0 := by
        simp only [mvPolyWittVector, coe_eval₂Hom]
        rw [eval₂_comp_left, hmapAux]
        rfl
    _ = (mvPolyWittVector p K x f).coeff 0 := by
        simp only [mvPolyWittVector, coe_eval₂Hom]
        refine evalEq_79 _ _ _ _ 0 fun l r hr => ?_
        obtain rfl := Nat.le_zero.mp hr
        rw [WittVector.map_coeff, h0]
end Arithmetic.V.SubIffFam.AevalEqBindAlgHomCTheory
end
end

/- P.M66387 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
section Defs
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]
/-- 用维特向量定义 expAux_29。 -/ def expAux_29 (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι) (j : ℕ) : MatCoeffCarrier K (m + 1) ι :=
  (mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) (ρ i)).coeff j
/-- 取值为 (x v.1.1).coeff v.1.2。 -/ def coeffAux_4 (x : Pt p ι Ω) (v : inrE fun _ : ι => m + 1) : Ω := (x v.1.1).coeff v.1.2
/-- 用代入值定义 mvPolyElimInr_3。 -/ def mvPolyElimInr_3 (T : Finset ι) (x : Pt p ι Ω) :
    MatCoeffCarrier K (m + 1) ι →ₐ[K] MvPolynomial (inrE fun _ : ι => m + 1) Ω :=
  aeval fun v => if v.1.1 ∈ T then C (coeffAux_4 (m := m) x v) else X v
end Defs
/-- 给出代入值的等价表达式。 -/ def PrimeCharPCond_39 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K]
  [CharP K p] [Field Ω] [Algebra K Ω] (ρ : ι → MvPolynomial ι (WittVector p K)) (x : Pt p ι Ω)
  (i l : ι) (j : ℕ) (hj : j < m + 1),
  ev K (fun _ : ι => m + 1) x (pderiv ⟨(l, j), hj⟩ (expAux_29 (m := m) ρ i j)) =
    aeval (fun l => (x l).coeff 0) (pderiv l ((ρ i).map WittVector.constantCoeff)) ^ p ^ j
/-- 要求存在满足所列不等条件的 s'。 -/ def PrimeInjectiveCond_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K] [Field Ω]
  [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : Pt p ι Ω),
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  ∀ (G : Set (MatCoeffCarrier K (m + 1) ι)) (f : MatCoeffCarrier K (m + 1) ι) (s : MvPolynomial (inrE fun _ : ι => m + 1) Ω),
    eval (coeffAux_4 x) s ≠ 0 →
    s * mvPolyElimInr_3 T x f ∈ Ideal.span (mvPolyElimInr_3 T x '' G) →
    ∃ s' : MatCoeffCarrier K (m + 1) ι, ev K (fun _ : ι => m + 1) x s' ≠ 0 ∧ s' * f ∈ Ideal.span G
/-- 规定条件 ArithCond_28。 -/ def ArithCondCond_9 : Prop := PrimeCharPCond_39 → PrimeInjectiveCond_2 → ArithCond_28
end Arithmetic.V.SubIffFam
end
end

/- P.M56804 -/
section
noncomputable section
open scoped ENNReal
namespace Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.ENNRealENNRealCond_2
/-- 证明给定的维特向量界。 -/ private theorem eNNReal_11 (p : ℕ) {s m l y t : ℕ} {x : ℝ≥0∞} (hx1 : x ≤ 1)
    (hx : x ^ p ^ m = 2⁻¹) (uniformPoints_2 : y + 4 ≤ l) (i : Fin s) :
    2 ^ t * eNNReal_3 p (m := m) x
        (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ m < l * p ^ m) ≤
      2 ^ (t * (l - y - 3)) *
        ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (fun v => analyticAtMatrix p v + t * mvPolynomialWittVector_3 p i v) b := by
  obtain ⟨k, rfl⟩ : ∃ k, l = y + 4 + k := ⟨l - (y + 4), by omega⟩
  unfold eNNReal_3
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun b => ?_
  split_ifs with h
  · have hw : Finsupp.weight (fun v => analyticAtMatrix p v + t * mvPolynomialWittVector_3 p i v) b =
        Finsupp.weight (analyticAtMatrix p) b + t * Finsupp.weight (mvPolynomialWittVector_3 p i) b := by
      simp only [finsuppEqInl, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun v _ => by ring
    have hd : Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ k * p ^ m := by
      have : Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ m < (y + 4) * p ^ m + k * p ^ m := by
        rw [← add_mul]; exact h
      omega
    have hexpAux : y + 4 + k - y - 3 = k + 1 := by omega
    have hlowAux : (1 : ℝ≥0∞) ≤ 2 ^ (t * k) * x ^ (t * Finsupp.weight (mvPolynomialWittVector_3 p i) b) := by
      calc (1 : ℝ≥0∞) = 2 ^ (t * k) * x ^ (t * (k * p ^ m)) := by
            rw [show t * (k * p ^ m) = p ^ m * (t * k) by ring, pow_mul x, hx, ← mul_pow,
              ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
        _ ≤ 2 ^ (t * k) * x ^ (t * Finsupp.weight (mvPolynomialWittVector_3 p i) b) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one zero_le hx1 (Nat.mul_le_mul_left t hd)) zero_le
    rw [hw, pow_add, hexpAux, mul_add, mul_one, pow_add]
    calc (2 : ℝ≥0∞) ^ t * x ^ Finsupp.weight (analyticAtMatrix p) b
        = 2 ^ t * x ^ Finsupp.weight (analyticAtMatrix p) b * 1 := by rw [mul_one]
      _ ≤ 2 ^ t * x ^ Finsupp.weight (analyticAtMatrix p) b *
            (2 ^ (t * k) * x ^ (t * Finsupp.weight (mvPolynomialWittVector_3 p i) b)) := by gcongr
      _ = 2 ^ (t * k) * 2 ^ t *
            (x ^ Finsupp.weight (analyticAtMatrix p) b * x ^ (t * Finsupp.weight (mvPolynomialWittVector_3 p i) b)) := by ring
  · simp
/-- 化简左端为 (n + t).factorial。 -/ private theorem factorialEq_5 (t n : ℕ) :
    t.factorial * ∏ j ∈ Finset.range n, (j + 1 + t) = (n + t).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, show n + 1 + t = n + t + 1 by ring,
      Nat.factorial_succ (n + t)]
    ring
/-- 证明给定的维特向量界。 -/ private theorem factorialBound_19 (p : ℕ) [Fact p.Prime] {s n t : ℕ} (hnp : n + t ≤ p)
    {x : ℝ≥0∞}
    (hx1 : x < 1) (hx : x ^ p ^ (n + 1) = 2⁻¹) (i : Fin s) :
    ((n + t).factorial : ℝ≥0∞) *
        ∑' b : Fin s × Fin (n + 1) →₀ ℕ, x ^ Finsupp.weight (fun v => analyticAtMatrix p v + t * mvPolynomialWittVector_3 p i v) b ≤
      4 * (t.factorial : ℝ≥0∞) * n.factorial *
        ∑' b : Fin s × Fin (n + 1) →₀ ℕ, x ^ Finsupp.weight (analyticAtMatrix p) b := by
  rw [finsuppEqProd, finsuppEqProd]
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hf : ∀ v : Fin s × Fin (n + 1),
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then
        (((v.2 : ℕ) + 1 + t : ℕ) : ℝ≥0∞) * x ^ (((v.2 : ℕ) + 1 + t) * p ^ ((v.2 : ℕ) + 1)) else 1) *
        (1 - x ^ (analyticAtMatrix p v + t * mvPolynomialWittVector_3 p i v))⁻¹ ≤
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then (((v.2 : ℕ) + 1 : ℕ) : ℝ≥0∞) else 1) *
        (1 - x ^ analyticAtMatrix p v)⁻¹ := by
    intro v
    by_cases h : v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1
    · have hD : mvPolynomialWittVector_3 p i v = p ^ ((v.2 : ℕ) + 1) := ite_eq_left h.1
      have hW : analyticAtMatrix p v = ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1) := rfl
      have hq : 0 < p ^ ((v.2 : ℕ) + 1) := pow_pos (by omega) _
      have hg := WVD.powBoundAux_117 hx1 (α := ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1))
        (β := ((v.2 : ℕ) + 1 + t) * p ^ ((v.2 : ℕ) + 1)) (Nat.mul_pos (Nat.succ_pos _) hq)
        (Nat.mul_pos (by omega) hq)
      rw [ite_eq_left h, ite_eq_left h, hD, hW,
        show ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1) + t * p ^ ((v.2 : ℕ) + 1) =
          ((v.2 : ℕ) + 1 + t) * p ^ ((v.2 : ℕ) + 1) by ring]
      push_cast at hg ⊢
      have hp0 : (p : ℝ≥0∞) ^ ((v.2 : ℕ) + 1) ≠ 0 :=
        pow_ne_zero _ (by exact_mod_cast (by omega : p ≠ 0))
      have hptAux : (p : ℝ≥0∞) ^ ((v.2 : ℕ) + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
      rw [← ENNReal.mul_le_mul_iff_right hp0 hptAux]
      convert hg using 1 <;> ring
    · rw [ite_eq_right h, ite_eq_right h, one_mul, one_mul]
      exact ENNReal.inv_le_inv.2
        (tsub_le_tsub_left (pow_le_pow_of_le_one zero_le hx1.le (Nat.le_add_right _ _)) 1)
  set E := ∑ j ∈ Finset.range n, (j + 1 + t) * p ^ (j + 1) with hBall2
  have hA : ∏ v : Fin s × Fin (n + 1), (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then
        (((v.2 : ℕ) + 1 + t : ℕ) : ℝ≥0∞) * x ^ (((v.2 : ℕ) + 1 + t) * p ^ ((v.2 : ℕ) + 1)) else 1) =
      ((∏ j ∈ Finset.range n, (j + 1 + t) : ℕ) : ℝ≥0∞) * x ^ E := by
    rw [prodEqRange i (fun j => ((j + 1 + t : ℕ) : ℝ≥0∞) * x ^ ((j + 1 + t) * p ^ (j + 1)))]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Nat.cast_prod]
  have hC : ∏ v : Fin s × Fin (n + 1),
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then (((v.2 : ℕ) + 1 : ℕ) : ℝ≥0∞) else 1) =
      (n.factorial : ℝ≥0∞) := by
    rw [prodEqRange i (fun j => ((j + 1 : ℕ) : ℝ≥0∞))]
    rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have hprodA := Finset.prod_le_prod (fun v (_ : v ∈ Finset.univ) => hf v)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hA, hC] at hprodA
  have hE : E ≤ 2 * p ^ (n + 1) := by
    calc E ≤ ∑ j ∈ Finset.range n, (n + t) * p ^ (j + 1) :=
          Finset.sum_le_sum fun j hj => Nat.mul_le_mul_right _ (by simp at hj; omega)
      _ = (n + t) * ∑ j ∈ Finset.range n, p ^ (j + 1) := by rw [Finset.mul_sum]
      _ ≤ (n + t) * (2 * p ^ n) := Nat.mul_le_mul_left _ (rangeLePow_3 hp n)
      _ ≤ p * (2 * p ^ n) := Nat.mul_le_mul_right _ hnp
      _ = 2 * p ^ (n + 1) := by ring
  have hXE : (4⁻¹ : ℝ≥0∞) ≤ x ^ E := by
    calc (4⁻¹ : ℝ≥0∞) = x ^ (2 * p ^ (n + 1)) := by
          rw [mul_comm, pow_mul, hx, ← ENNReal.inv_pow]; norm_num
      _ ≤ x ^ E := pow_le_pow_of_le_one zero_le hx1.le hE
  set G := ∏ v : Fin s × Fin (n + 1), (1 - x ^ (analyticAtMatrix p v + t * mvPolynomialWittVector_3 p i v))⁻¹
  set P := ((∏ j ∈ Finset.range n, (j + 1 + t) : ℕ) : ℝ≥0∞)
  have hfac : ((n + t).factorial : ℝ≥0∞) = t.factorial * P := by
    rw [← factorialEq_5 t n, Nat.cast_mul]
  calc ((n + t).factorial : ℝ≥0∞) * G = t.factorial * (4 * (4⁻¹ * (P * G))) := by
        rw [hfac, ← mul_assoc 4, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul,
          mul_assoc]
    _ ≤ t.factorial * (4 * (x ^ E * (P * G))) := by gcongr
    _ = 4 * t.factorial * (P * x ^ E * G) := by ring
    _ ≤ 4 * t.factorial * (n.factorial * ∏ v : Fin s × Fin (n + 1), (1 - x ^ analyticAtMatrix p v)⁻¹) := by
        gcongr
    _ = _ := by ring
/-- 以 4 * (n + 2 ^ y).factorial 作为左端的上界。 -/ private theorem factorialBound_20 {n l y : ℕ} (hn : n + 1 = 2 ^ l) (uniformPoints_2 : y + 4 ≤ l) :
    2 ^ (2 ^ y * (l - y - 3)) * (2 ^ y).factorial * n.factorial ≤ 4 * (n + 2 ^ y).factorial := by
  have h1 : (2 ^ y).factorial ≤ 2 ^ (2 ^ y * y) := by
    calc (2 ^ y).factorial ≤ (2 ^ y) ^ 2 ^ y := Nat.factorial_le_pow _
      _ = 2 ^ (2 ^ y * y) := by rw [← pow_mul, mul_comm]
  have h2 : n.factorial * 2 ^ (2 ^ y * l) ≤ (n + 2 ^ y).factorial := by
    calc n.factorial * 2 ^ (2 ^ y * l) = n.factorial * (n + 1) ^ 2 ^ y := by
          rw [hn, ← pow_mul, mul_comm l]
      _ ≤ _ := Nat.factorial_mul_pow_le_factorial
  have h3 : 2 ^ (2 ^ y * (l - y - 3)) * 2 ^ (2 ^ y * y) ≤ 2 ^ (2 ^ y * l) := by
    rw [← pow_add, ← mul_add]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
  calc 2 ^ (2 ^ y * (l - y - 3)) * (2 ^ y).factorial * n.factorial
      ≤ 2 ^ (2 ^ y * (l - y - 3)) * 2 ^ (2 ^ y * y) * n.factorial := by gcongr
    _ ≤ 2 ^ (2 ^ y * l) * n.factorial := by gcongr
    _ = n.factorial * 2 ^ (2 ^ y * l) := mul_comm _ _
    _ ≤ (n + 2 ^ y).factorial := h2
    _ ≤ 4 * (n + 2 ^ y).factorial := by omega
/-- 证明条件 PrimeENNRealCond。 -/ theorem unfoldLtOrGe : PrimeENNRealCond := by
  unfold PrimeENNRealCond
  intro p _ s l x hp _ hx1 hx i y
  rcases Nat.lt_or_ge l (y + 4) with uniformPoints_2 | uniformPoints_2
  · have h0 : eNNReal_3 p (m := 2 ^ l) x
        (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) = 0 := by
      unfold eNNReal_3
      refine ENNReal.tsum_eq_zero.2 fun b => ite_eq_right fun h => ?_
      have : l * p ^ 2 ^ l ≤ (y + 4) * p ^ 2 ^ l := Nat.mul_le_mul_right _ uniformPoints_2.le
      omega
    rw [h0, mul_zero]
    exact zero_le
  have hZImpl : eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) =
      ∑' b : Fin s × Fin (2 ^ l) →₀ ℕ, x ^ Finsupp.weight (analyticAtMatrix p) b := by
    simp [eNNReal_3]
  rw [hZImpl]
  have h1 := eNNReal_11 p (t := 2 ^ y) hx1.le hx uniformPoints_2 i
  refine h1.trans ?_
  have hMinEq_3 : 2 ^ y ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ l = n + 1 :=
    ⟨2 ^ l - 1, (Nat.succ_pred_eq_of_pos (Nat.two_pow_pos l)).symm⟩
  rw [hn] at hx hp hMinEq_3 ⊢
  have h2 := factorialBound_19 p (t := 2 ^ y) (by omega) hx1 hx i
  have h3 := factorialBound_20 hn.symm uniformPoints_2
  have h3Aux : (2 : ℝ≥0∞) ^ (2 ^ y * (l - y - 3)) * (2 ^ y).factorial * n.factorial ≤
      4 * ((n + 2 ^ y).factorial : ℝ≥0∞) := by exact_mod_cast h3
  have hF0 : ((n + 2 ^ y).factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hFtImpl : ((n + 2 ^ y).factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← ENNReal.mul_le_mul_iff_right hF0 hFtImpl]
  set G := ∑' b : Fin s × Fin (n + 1) →₀ ℕ,
    x ^ Finsupp.weight (fun v => analyticAtMatrix p v + 2 ^ y * mvPolynomialWittVector_3 p i v) b
  set Z := ∑' b : Fin s × Fin (n + 1) →₀ ℕ, x ^ Finsupp.weight (analyticAtMatrix p) b
  calc ((n + 2 ^ y).factorial : ℝ≥0∞) * (2 ^ (2 ^ y * (l - y - 3)) * G)
      = 2 ^ (2 ^ y * (l - y - 3)) * (((n + 2 ^ y).factorial : ℝ≥0∞) * G) := by ring
    _ ≤ 2 ^ (2 ^ y * (l - y - 3)) * (4 * (2 ^ y).factorial * n.factorial * Z) := by gcongr
    _ = 4 * Z * (2 ^ (2 ^ y * (l - y - 3)) * (2 ^ y).factorial * n.factorial) := by ring
    _ ≤ 4 * Z * (4 * ((n + 2 ^ y).factorial : ℝ≥0∞)) := by gcongr
    _ = ((n + 2 ^ y).factorial : ℝ≥0∞) * (16 * Z) := by ring
end Arithmetic.V.SubIffFam
end
end

end
