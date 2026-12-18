import Conjectures.Goldbach.AlreadFieldsFixed.WittCoordinateFiltrations

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 消去附加变量，追踪平移造成的总次数变化和有限支集。 -/

/- P.M25788 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
open Fintype (card)
section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
/-- 用幂运算定义depAux_2。 -/
def depAux_2 (j : ℕ) : ℕ := p ^ j * (m + 1 - j)
/-- 要求Finsupp.weight的上界。 -/
def HermiteH {ι S : Type} [CommRing S] (w : ℕ) (P : psIdl S fun _ : ι => m + 1) : Prop :=
  ∀ a ∈ P.support, w ≤ Finsupp.weight (fun v => depAux_2 p m v.1.2) a
/-- 逐点定义zRange。 -/
def zRange {ι S : Type} [CommRing S] (w : ℕ) (P : psIdl S fun _ : ι => m + 1) : psIdl S fun _ : ι => m + 1 :=
  weightedHomogeneousComponent (fun v => depAux_2 p m v.1.2) w P
/-- 以求和定义degNeEval。 -/
def degNeEval {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) :
    (psIdl S fun _ : ι => m + 1) →ₐ[S] psIdl S fun _ : κ => m + 1 :=
  aeval fun v => ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩
/-- 逐点定义shift。 -/
def shift {ι K S : Type} [Field K] [CommRing S] [Algebra K S] (x : Pt p ι S) (Q : MatCoeffCarrier K (m + 1) ι) :
    psIdl S fun _ : ι => m + 1 := ev K _ (Pt.map (C : S →+* psIdl S fun _ : ι => m + 1) x + aevalId p _ S) Q
/-- 要求HermiteH。 -/
def EffectiveCurveHeights {ι κ S : Type} [Fintype κ] [CommRing S] (x : Pt p ι S) (J : ι → κ → S)
    (x' : Pt p ι (psIdl S fun _ : κ => m + 1)) : Prop :=
        ∀ v : inrE fun _ : ι => m + 1, HermiteH p m (depAux_2 p m v.1.2 + 1)
  ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2 - degNeEval p m J (X v))
/-- 要求所需的x'存在。 -/
def HermiteCondCond (K : Type) [Field K] {ι κ S : Type} [Fintype κ] [CommRing S] [Algebra K S] (x : Pt p ι S)
    (J : ι → κ → S) :
    Prop := ∀ t, ∃ x', EffectiveCurveHeights p m x J x' ∧ ∀ f : MatCoeffCarrier K (m + 1) ι, ev K _ x f = 0 →
        HermiteH p m t (ev K _ x' f)
/-- 逐点定义matrixDependent。 -/
def matrixDependent {σ ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R]
    (ρ : ν → MvPolynomial (σ ⊕ ν) R) :
    MvPolynomial (σ ⊕ ν) R :=
  (Matrix.of fun i j => pderiv (.inr j) (ρ i)).det
/-- 要求所需的E存在。 -/
def AevalEqMatrixDependent (K : Type) [Field K] {σ ν : Type} [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ : ℕ) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ ν)) : Prop :=
  ∃ E : ℕ, (mvPolyWittVector p K (aevalId p (fun _ : σ ⊕ ν => m + 1) K) (matrixDependent ρ)).coeff 0 ^ E * Q ∈
      Ideal.span
    (ev K (fun _ : ν => m + 1) (fun i => mvPolyWittVector p K (aevalId p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
      {P | P ∈ smDep3 p (fun _ : ν => m + 1) K 1 θ})
/-- 要求所需的R存在。 -/
def SubmodDepWittVectorCond (K : Type) [Field K] {ι : Type} [Fintype ι] (Q : MatCoeffCarrier K (m + 1) ι) (D k : ℕ)
    (e : ι → ℤ) (ε N : ℕ) : Prop :=
  ∃ R ∈ smDep p (fun _ : Option ι ⊕ ι => m + 1) K 1 k,
      ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : Pt p ι A)
    (u : WittVector p A) (t : ι → A), (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
    (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
        (∀ l, rowAux (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
    u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l)) R
/-- 要求两项条件等条件至少一项成立。 -/
def IntMetricSpaceMulActionDepClass {ι : Type} [Fintype ι] (D W : ℕ) (e : ι → ℤ) (ε N : ℕ) : Prop :=
  (e = 0 ∧ ε = 0 ∧ N = 0) ∨ ((∃ l, ¬ (p : ℤ) ∣ e l) ∧ ε = 0 ∧ N = D + 2 * ∑ l, (e l).natAbs) ∨
    (ε = 1 ∧ N = W + ∑ l, (e l).natAbs)
/-- 要求和式不等。 -/
def SupportNatAbsCond (K : Type) [Field K] {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (D W θ : ℕ)
    (Q : MatCoeffCarrier K (m + 1) (σ ⊕ ν)) : Prop :=
  Q ≠ 0 ∧ (∀ a ∈ Q.support, ∀ l, domDeg p a l ≤ (D + 1) * p ^ m) ∧ AevalEqMatrixDependent p m K ρ θ Q ∧
    ∀ e ε N, IntMetricSpaceMulActionDepClass p D W e ε N → SubmodDepWittVectorCond p m K Q D (5 * W + D + 3 * ∑ l, (e l).natAbs) e ε N
end Defs
/-- 要求幂的上界。 -/
def PrimeENNRealCond : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p →
    0 < x → x < 1 →
  x ^ p ^ 2 ^ l = 2⁻¹ → ∀ (i : Fin s) (y : ℕ),
    2 ^ 2 ^ y * eNNReal_3 p (m := 2 ^ l) x
        (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      16 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)
/-- 要求所需的w₀存在。 -/
def ComputableAddSubgroupCond : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l y H : ℕ), 0 < s → 2 * 2 ^ l ≤ p →
    64 * s * H ≤ 2 ^ 2 ^ y →
  ∃ w₀ : ℕ, (∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s),
      {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧
      (l + 10 * s + 10 + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b}.ncard) +
    H * {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧
      ∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l}.ncard <
    {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧
      ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 10 * s + 10) * p ^ 2 ^ l}.ncard
/-- 要求所需的η存在。 -/
def PrimeCharPCond_29 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (s m g : ℕ)
  (f : Fin s → MvPolynomial (Fin s) (WittVector p K)), (∀ i, (f i).totalDegree ≤ g) →
  ∃ η : Fin s × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin s) K) s m, (∀ v, PolyH (analyticAtMatrix p) (analyticAtMatrix p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (s + 1) * (g + 1) * analyticAtMatrix p v) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (x : Pt p (Fin s) A) (v : Fin s × Fin m),
      (mvPolyWittVector p K x (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 ^ (2 * analyticAtMatrix p v) *
          (x v.1).coeff (v.2 + 1) =
        eval₂ (aeval fun l => (x l).coeff 0).toRingHom
            (fun v' => (mvPolyWittVector p K x (f v'.1)).coeff (v'.2 + 1)) (η v)
/-- 要求所需的Q存在。 -/
def PrimeCharPCond_24 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y : ℕ),
      0 < card ν →
  card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
      (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
    ∃ Q, SupportNatAbsCond p (2 ^ l) K ρ (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10))
        (card ν * (l - y - 4)) Q
/-- 要求HermiteH等条件同时成立。 -/
def PrimeShiftCond : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι κ : Type) [Field K] [CommRing S]
    [Algebra K S]
  [Fintype κ] (Q : MatCoeffCarrier K (m + 1) ι) (x : Pt p ι S) (J : ι → κ → S)
      (x' : Pt p ι (psIdl S fun _ : κ => m + 1)) (w : ℕ),
  HermiteH p m w (shift p m x Q) → EffectiveCurveHeights p m x J x' →
    HermiteH p m w (ev K _ x' Q) ∧ zRange p m w (ev K _ x' Q) = degNeEval p m J (zRange p m w (shift p m x Q))
/-- 要求WittVector.map等条件同时成立。 -/
def PrimeCharPCond_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (S ι κ : Type) [CommRing S] [CharP S p]
    [Fintype ι] [Fintype κ]
  (x : Pt p ι S) (J : ι → κ → S), (EffectiveCurveHeights p m x J fun l => WittVector.map C (x l) +
      ∑ k, WittVector.teichmuller p (C (J l k)) * aevalId p (fun _ : κ => m + 1) S k) ∧
    ∀ x', EffectiveCurveHeights p m x J x' → ∀ (μ : Type) (f : μ → MvPolynomial ι (WittVector p S)),
      EffectiveCurveHeights p m (fun i => eval x (f i)) (fun i k => ∑ l, (eval x (pderiv l (f i))).coeff 0 * J l k)
        fun i => eval₂ (WittVector.map C) x' (f i)
/-- 要求所需的x'存在。 -/
def PrimeCharPCond_58 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t : ℕ) (Ω ι κ : Type) [Field Ω]
    [CharP Ω p] [Fintype ι]
  [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : Pt p ι Ω)
      (J : ι → κ → Ω),
  (∀ i ∉ T, rowAux (m + 1) (eval x (ρ i)) 0) →
  AevalPderivCond T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  (∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    ∃ x', EffectiveCurveHeights p m x J x' ∧ ∀ i ∉ T, ∀ j ≤ m,
        HermiteH p m t ((eval₂ (WittVector.map C) x' (ρ i)).coeff j)
/-- 要求HermiteCondCond。 -/
def PrimeCharPCond_9 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K))
      (x : Pt p ι Ω)
  (J : ι → κ → Ω), (∀ i ∉ T, rowAux (m + 1) (mvPolyWittVector p K x (ρ i)) 0) →
  AevalPderivCond T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  (∀ i ∉ T, ∀ k, ∑ l, (mvPolyWittVector p K x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    HermiteCondCond p m K x J
/-- 要求和式恒等式。 -/
def PrimeCharPCond_13 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ μ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] [Fintype μ] (Q : MatCoeffCarrier K (m + 1) ι) (x : Pt p ι Ω)
      (J : ι → κ → Ω) (w : ℕ),
  HermiteH p m w (shift p m x Q) → HermiteCondCond p m K x J →
      ∀ (Ω' : Type) [Field Ω'] [Algebra Ω Ω'] (ν : ι → μ → Ω')
    (b : κ → μ → Ω'), degNeEval p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a)
      ((zRange p m w (shift p m x Q)).map (algebraMap Ω Ω')) =
          degNeEval p m ν ((zRange p m w (shift p m x Q)).map (algebraMap Ω Ω'))
/-- 要求幂的上界。 -/
def PrimeCharPCond_61 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m θ : ℕ) (K Ω σ ν μ : Type) [Field K]
    [CharP K p] [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ ν)) (x : Pt p (σ ⊕ ν) Ω)
  (v : σ ⊕ ν → μ → Ω) (c : ν → Ω) (w : ℕ), AevalEqMatrixDependent p m K ρ θ Q →
      (∀ i, rowAux (m + 1) (mvPolyWittVector p K x (ρ i)) 0) →
  (mvPolyWittVector p K x (matrixDependent ρ)).coeff 0 ≠ 0 →
  (∀ i a, ∑ l, (mvPolyWittVector p K x (pderiv l (ρ i))).coeff 0 * v l a = 0) →
      HermiteH p m w (shift p m x Q) →
    ∀ I ∈ (degNeEval p m (fun l => Sum.elim (v l) fun k => if l = .inr k then c k else 0)
        (zRange p m w (shift p m x Q))).support,
      θ * p ^ m ≤ ∑ k, domDeg p I (.inr k)
/-- 要求系数恒等式。 -/
def FromBlocksDetCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m n : ℕ) (S : Type) [CommRing S]
    (P : psIdl S fun _ : Fin n => m + 1)
  (I : ProjH fun _ : Fin n => m + 1) (a : Fin n → Fin n → S),
      (∀ I' ∈ P.support, toLex (domDeg p I') ≤ toLex (domDeg p I)) →
  (∀ i j, j < i → a i j = 0) → (degNeEval p m a P).coeff I = (∏ i, a i i ^ domDeg p I i) * P.coeff I
/-- 要求所需的R存在。 -/
def PrimeCharPCond_12 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι μ : Type) [Field K] [CharP K p]
    [Fintype ι]
  [Fintype μ] (Q : MatCoeffCarrier K (m + 1) ι) (D k θ : ℕ) (e : ι → ℤ) (ε N : ℕ) (I : ProjH fun _ : μ => m + 1),
  SubmodDepWittVectorCond p m K Q D k e ε N → idlEqP p 1 I ≤ θ →
      ∃ R ∈ smDep p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ),
    ∀ (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : Pt p ι Ω) (u : WittVector p Ω)
        (y : Option ι × μ → WittVector p Ω)
      (w : ℕ), (∀ l, (x l).coeff 0 ≠ 0) → u.coeff 0 ≠ 0 → (∀ l, t l * u' l = u ^ ε) →
      (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
      HermiteH p m w (shift p m x Q) → Finsupp.weight (fun v => depAux_2 p m v.1.2) I = w →
      u.coeff 0 ^ (N * p ^ m) * (degNeEval p m (fun l a => (x l).coeff 0 *
          ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0))
              (zRange p m w (shift p m x Q))).coeff I =
        (∏ l, (x l).coeff 0) ^ (D * p ^ m) * ev K _
            (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) R
/-- 由Option构造LeadCarrier。 -/
abbrev LeadCarrier (ι : Type) (r' r : ℕ) : Type :=
  ((Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r)) ⊕ Option (Fin r)
/-- 要求inl等条件同时成立。 -/
def IsAdaptedBasis {σ κ Ω : Type} [DecidableEq σ] [Fintype κ] [Field Ω] {r' r : ℕ} (A : σ ⊕ Fin r → κ → Ω)
    (ν : σ ⊕ Fin r → Fin r' → Ω) (y : σ ⊕ Fin r → Fin r' ⊕ Fin r → Ω)
    (π : Option (Fin r) → Ω) : Prop :=
  (∀ a, ∃ b : κ → Ω, ∀ l, y l (.inl a) = π none * ν l a + ∑ k, A l k * b k) ∧
    ∀ j, ∃ (b : κ → Ω) (b' : Fin r' → Ω) (c : Fin r → Ω), c j = 1 ∧ (∀ i, j < i → c i = 0) ∧
      ∀ l, π (some j) * y l (.inr j) = ∑ k, A l k * b k + ∑ a,
          ν l a * b' a + Sum.elim (fun _ => 0) c l
/-- 要求所需的Q'存在。 -/
def PrimeCharPCond_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω σ κ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype κ] (r' r D W l' : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) (WittVector p K)) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ Fin r))
  (x : Pt p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ → Ω)
  (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω), SupportNatAbsCond p m K ρ D W (l' + (r - 1) * (D + 1)) Q →
  (∀ i, mvPolyWittVector p K x (ρ i) = 0) → (mvPolyWittVector p K x (matrixDependent ρ)).coeff 0 ≠ 0 →
      (∀ l, (x l).coeff 0 ≠ 0) →
  (HermiteCondCond p m K x fun l k => (x l).coeff 0 * A l k) →
  (∀ i a, ∑ l, (mvPolyWittVector p K x (pderiv l (ρ i)) * x l * ν (l, a)).coeff 0 = 0) →
  (∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω), ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a,
      (ν (.inl s, a)).coeff 0 * b' a) →
  let θ := card (σ ⊕ Fin r) * (D + 1)
  ∃ Q' ∈ smDep p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K 1 (3 * θ : ℕ),
      ev K _ (Sum.elim x ν) Q' ≠ 0 ∧
    ∀ (e : σ ⊕ Fin r → ℤ) (ε N : ℕ) (e₀ : ℤ), IntMetricSpaceMulActionDepClass p D W e ε N → ¬ (p : ℤ) ∣ e₀ →
      ∃ R ∈ smDep p (fun _ : LeadCarrier (σ ⊕ Fin r) r' r => m + 1) K 1
          (5 * W + D + 3 * ∑ l, (e l).natAbs + 3 * θ : ℕ),
        ∀ (Ω' : Type) [Field Ω'] [Algebra K Ω'] [Algebra Ω Ω'] [IsScalarTower K Ω Ω']
            (u' t : Pt p (σ ⊕ Fin r) Ω')
          (u β : WittVector p Ω') (y : Option (σ ⊕ Fin r) × (Fin r' ⊕ Fin r) → WittVector p Ω')
          (π : Option (Fin r) → WittVector p Ω'), let x' := Pt.map (algebraMap Ω Ω') x
          u.coeff 0 ≠ 0 → (∀ o, (π o).coeff 0 ≠ 0) → (∀ l, t l * u' l = u ^ ε) →
          (∀ l, x' l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
          IsAdaptedBasis (fun l k => algebraMap Ω Ω' (A l k))
              (fun l a => algebraMap Ω Ω' ((ν (l, a)).coeff 0))
            (fun l a => ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0) / e₀)
            (fun o => (π o).coeff 0) →
          β * π none ^ θ * u ^ N = (∏ l, x' l) ^ D * (∏ j, π (some j)) ^ l' →
          algebraMap Ω Ω' (ev K _ (Sum.elim x ν) Q') = β.coeff 0 ^ p ^ m *
            ev K _ (Sum.elim (Sum.elim (Sum.elim
                (fun o : Option (σ ⊕ Fin r) => o.elim u u') t) y) π) R
/-- 要求该结论。 -/
def PrimeCharPCond_69 : Prop := (∀ (p : ℕ) [Fact p.Prime], ENNRealENNRealCond p) → PrimeENNRealCond → ComputableAddSubgroupCond
/-- 要求PrimeCharPCond_24。 -/
def PrimeCharPCond_40 : Prop := (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    SubmodCoeffCond p K ∧
  SubmodCoeffCond_3 p K ∧ SubmodCoeffCond_2 p K ∧ SubmodCoeffCond_4 p K) → ComputableAddSubgroupCond → PrimeCharPCond_29 →
      PrimeCharPCond_24
/-- 要求PrimeCharPCond_58。 -/
def ArithCond_51 : Prop := PrimeCharPCond_4 → PrimeCharPCond_58
/-- 要求PrimeCharPCond_9。 -/
def ArithCond_28 : Prop := PrimeCharPCond_58 → PrimeCharPCond_9
/-- 要求PrimeCharPCond_13。 -/
def ValCondFilterCond : Prop := PrimeCharPCond_4 → PrimeShiftCond → PrimeCharPCond_13
/-- 要求PrimeCharPCond_61。 -/
def ArithCond_59 : Prop := PrimeCharPCond_4 → PrimeShiftCond → PrimeCharPCond_58 → PrimeCharPCond_61
/-- 要求PrimeCharPCond_12。 -/
def ArithCond_61 : Prop := PrimeCharPCond_4 → PrimeShiftCond → PrimeCharPCond_12
/-- 要求PrimeCharPCond_7。 -/
def ArithCond_52 : Prop := PrimeCharPCond_13 → PrimeCharPCond_61 → FromBlocksDetCondition → PrimeCharPCond_12 →
    PrimeCharPCond_7
end Arithmetic.V.SubIffFam
end
end
end

/- P.M23031 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Fintype (card)
/-- 取elimInr_2为⟨(i, 0), Nat.succ_pos m⟩。 -/
def elimInr_2 {ι : Type} (m : ℕ) (i : ι) : inrE fun _ : ι => m + 1 := ⟨(i, 0), Nat.succ_pos m⟩
/-- 组合各分量定义elimInr_6。 -/
def elimInr_6 {ι : Type} (m : ℕ) (v : ι × Fin m) : inrE fun _ : ι => m + 1 :=
  ⟨(v.1, (v.2 : ℕ) + 1), by simp⟩
/-- 以求和定义supportRename。 -/
def supportRename (p : ℕ) (K : Type) [Field K] {ι : Type} {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) : MatCoeffCarrier K (m + 1) ι :=
  ∑ b ∈ q.support, rename (fun i => elimInr_2 m (e.symm i)) (q.coeff b) *
    (∏ i, X (elimInr_2 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b)) *
    ∏ v ∈ b.support, X (elimInr_6 m (e.symm v.1, v.2)) ^ b v
/-- 用幂运算定义submodMvPoly_2。 -/
def submodMvPoly_2 (p : ℕ) (K : Type) [Field K] (n m : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  restrictSupport K {a | ∀ i, a i ≤ p ^ m}
/-- 逐点定义mvPolyWittVector_7。 -/
def mvPolyWittVector_7 {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (i : Fin n) :
        MvPolynomial (Fin n) (WittVector p K) :=
  Sum.elim (fun _ => X i) (fun k => rename e (ρ k)) (e.symm i)
/-- 逐点定义mvPolyAux_85。 -/
def mvPolyAux_85 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (WittVector p K)) : MvPolynomial (Fin n) K :=
  ((Matrix.of fun i j => pderiv j (f i)).det).map (WittVector.constantCoeff (p := p) (R := K))
/-- 以求和定义mvPolyAux_86。 -/
def mvPolyAux_86 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) :
    mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m :=
  ∑ b ∈ q.support, C (q.coeff b * (∏ i, X i ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (analyticAtMatrix p) b)) * ∏ v ∈ b.support, η v ^ b v
/-- 要求幂的上界。 -/
def ArithCond_80 : Prop := ∀ g δ l y n : ℕ, n ≤ g → (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  64 * n * (7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤ 2 ^ 2 ^ y
/-- 要求所需的q存在。 -/
def PrimeCharPCond_63 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (g δ l y : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν))), SubmodCoeffCond p K → ComputableAddSubgroupCond →
  ∀ η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
    mvPolyWittVector_2 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ v, PolyH (analyticAtMatrix p) (analyticAtMatrix p v) (η v) ∧ ∀ b, ((η v).coeff b).totalDegree ≤
    4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1) * analyticAtMatrix p v) →
  0 < card ν → card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
  (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  let n := card (σ ⊕ ν); let m := 2 ^ l; let D := l + 10 * g + 10; let W := g * 2 ^ l * D
  ∃ q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m, q ≠ 0 ∧ (∀ b, q.coeff b ∈ submodMvPoly_2 p K n m) ∧
    (∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 10 * n + 10) * p ^ m) ∧
    PolyH (analyticAtMatrix p) (W * p ^ m) q ∧
    (∀ (e' : Fin n → ℤ) i₀, PolyH (mvPolynomialWittVector_3 p i₀) ((l + 10 * n + 10 + ∑ i, (e' i).natAbs) * p ^ m)
      (aevalInlEq p _ m e' i₀ q)) ∧
    ∀ b, (∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ m < l * p ^ m) →
      (mvPolyAux_86 p K D (W * p ^ m) (mvPolyAux_85 (p := p) (mvPolyWittVector_7 e ρ)) η
          q).coeff b = 0
/-- 要求domDeg的上界。 -/
def PrimeMvPolyCond_15 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type)
    [DecidableEq ι]
  (n : ℕ) (e : ι ≃ Fin n) (m D : ℕ) (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m),
  (∀ b, q.coeff b ∈ submodMvPoly_2 p K n m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ D * p ^ m) →
    ∀ a ∈ (supportRename p K e m D q).support, ∀ l, domDeg p a l ≤ (D + 1) * p ^ m
/-- 要求supportRename非零。 -/
def PrimeMvPolyCond_12 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ)
  (e : ι ≃ Fin n) (m D : ℕ) (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ D * p ^ m) → q ≠ 0 → supportRename p K e m D q ≠ 0
/-- 要求card。 -/
def PrimeCharPCond_66 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (l y D w : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν)))
  (η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
      mvPolyWittVector_2 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l)),
  (∀ (A : Type) [CommRing A] [Algebra K A] (x : Pt p (Fin (card (σ ⊕ ν))) A)
      (v : Fin (card (σ ⊕ ν)) × Fin (2 ^ l)),
    (mvPolyWittVector p K x (Matrix.of fun i j => pderiv j (mvPolyWittVector_7 e ρ i)).det).coeff
        0 ^ (2 * analyticAtMatrix p v) *
      (x v.1).coeff (v.2 + 1) = eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (mvPolyWittVector p K x (mvPolyWittVector_7 e ρ v'.1)).coeff (v'.2 + 1)) (η v)) →
  ∀ q : mvPolyWittVector_2 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ D * p ^ (2 ^ l)) → PolyH (analyticAtMatrix p) w q →
  (∀ b, (∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
    (mvPolyAux_86 p K D w (mvPolyAux_85 (p := p) (mvPolyWittVector_7 e ρ)) η q).coeff b = 0) →
  AevalEqMatrixDependent p (2 ^ l) K ρ (card ν * (l - y - 4)) (supportRename p K e (2 ^ l) D q)
/-- 要求SubmodCoeffCond_3等条件同时成立。 -/
def PrimeCharPCond_70 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
  SubmodCoeffCond_3 p K ∧ SubmodCoeffCond_2 p K ∧ SubmodCoeffCond_4 p K →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin (card ι)) (l g m D W : ℕ)
    (q : mvPolyWittVector_2 (MvPolynomial (Fin (card ι)) K) (card ι) m),
  card ι ≤ g → l + 10 * card ι + 10 ≤ D → card ι ≤ W →
      (∀ b, q.coeff b ∈ submodMvPoly_2 p K (card ι) m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ D * p ^ m) → PolyH (analyticAtMatrix p) (W * p ^ m) q →
  (∀ (e' : Fin (card ι) → ℤ) i₀, PolyH (mvPolynomialWittVector_3 p i₀) ((l + 10 * card ι + 10 + ∑ i, (e' i).natAbs) * p ^ m)
      (aevalInlEq p _ m e' i₀ q)) →
  ∀ e' ε N, IntMetricSpaceMulActionDepClass p D W e' ε N →
    SubmodDepWittVectorCond p m K (supportRename p K e m D q) D (5 * W + D + 3 * ∑ l, (e' l).natAbs) e' ε N
/-- 要求PrimeCharPCond_40。 -/
def ArithCond_102 : Prop := PrimeCharPCond_63 → PrimeMvPolyCond_15 → PrimeMvPolyCond_12 →
  PrimeCharPCond_66 → PrimeCharPCond_70 → PrimeCharPCond_40
end Arithmetic.V.SubIffFam
end
end
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
section Defs
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]
/-- 逐点定义expAux_29。 -/
def expAux_29 (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι) (j : ℕ) : MatCoeffCarrier K (m + 1) ι :=
  (mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) (ρ i)).coeff j
/-- 取coeffAux_4为(x v.1.1).coeff v.1.2。 -/
def coeffAux_4 (x : Pt p ι Ω) (v : inrE fun _ : ι => m + 1) : Ω := (x v.1.1).coeff v.1.2
/-- 按条件分段定义mvPolyElimInr_3。 -/
def mvPolyElimInr_3 (T : Finset ι) (x : Pt p ι Ω) :
    MatCoeffCarrier K (m + 1) ι →ₐ[K] MvPolynomial (inrE fun _ : ι => m + 1) Ω :=
  aeval fun v => if v.1.1 ∈ T then C (coeffAux_4 (m := m) x v) else X v
end Defs
/-- 要求和式恒等式。 -/
def PrimeCharPCond_39 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K]
  [CharP K p] [Field Ω] [Algebra K Ω] (ρ : ι → MvPolynomial ι (WittVector p K)) (x : Pt p ι Ω)
  (i l : ι) (j : ℕ) (hj : j < m + 1),
  ev K (fun _ : ι => m + 1) x (pderiv ⟨(l, j), hj⟩ (expAux_29 (m := m) ρ i j)) =
    aeval (fun l => (x l).coeff 0) (pderiv l ((ρ i).map WittVector.constantCoeff)) ^ p ^ j
/-- 要求所需的s'存在。 -/
def PrimeInjectiveCond_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K] [Field Ω]
  [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : Pt p ι Ω),
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  ∀ (G : Set (MatCoeffCarrier K (m + 1) ι)) (f : MatCoeffCarrier K (m + 1) ι) (s : MvPolynomial (inrE fun _ : ι => m + 1) Ω),
    eval (coeffAux_4 x) s ≠ 0 →
    s * mvPolyElimInr_3 T x f ∈ Ideal.span (mvPolyElimInr_3 T x '' G) →
    ∃ s' : MatCoeffCarrier K (m + 1) ι, ev K (fun _ : ι => m + 1) x s' ≠ 0 ∧ s' * f ∈ Ideal.span G
/-- 要求ArithCond_28。 -/
def ArithCondCond_9 : Prop := PrimeCharPCond_39 → PrimeInjectiveCond_2 → ArithCond_28
end Arithmetic.V.SubIffFam
end
end
end

/- P.M18600 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam.PrimeCharPCond_9
open MvPolynomial APF.PPM.WCP Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
section Weight
variable {p : ℕ} {m : ℕ} {ι S : Type} [CommRing S]
/-- 由Nat.zero_le推出HermiteH。 -/
theorem zeroLe_3 (P : psIdl S fun _ : ι => m + 1) : HermiteH p m 0 P :=
  fun _ _ => Nat.zero_le _
/-- 由ha推出HermiteH。 -/
theorem HermiteH.mono {w w' : ℕ} {P : psIdl S fun _ : ι => m + 1} (h : w ≤ w')
    (hP : HermiteH p m w' P) : HermiteH p m w P :=
  fun a ha => h.trans (hP a ha)
/-- 由ha推出HermiteH。 -/
theorem HermiteH.add {w : ℕ} {P Q : psIdl S fun _ : ι => m + 1} (hP : HermiteH p m w P)
    (hQ : HermiteH p m w Q) : HermiteH p m w (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (MvPolynomial.support_add ha) with h | h
  exacts [hP a h, hQ a h]
/-- 改写后证明HermiteH。 -/
theorem HermiteH.mul {w w' : ℕ} {P Q : psIdl S fun _ : ι => m + 1} (hP : HermiteH p m w P)
    (hQ : HermiteH p m w' Q) : HermiteH p m (w + w') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul P Q ha)
  rw [map_add]
  exact add_le_add (hP b hb) (hQ c hc)
/-- 化简后证明HermiteH。 -/
theorem HermiteH.exAlgClos {w : ℕ} {P : psIdl S fun _ : ι => m + 1} (hP : HermiteH p m w P) :
    HermiteH p m w (-P) := by
  intro a ha
  exact hP a (by simpa using ha)
/-- 逐点定义idealAux_11。 -/
def idealAux_11 (w : ℕ) : Ideal (psIdl S fun _ : ι => m + 1) :=
  { carrier := {P | HermiteH p m w P}
  , add_mem' := HermiteH.add
    zero_mem' := fun a ha => by simp at ha
    smul_mem' c P hP := by
      simpa using HermiteH.mul (zeroLe_3 (p := p) c) hP }
/-- 由整数约束推出和式至少为一。 -/
theorem oneLeFinsupp_2 [Fact p.Prime] {a : inrE (fun _ : ι => m + 1) →₀ ℕ} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) => depAux_2 p m v.1.2) a := by
  obtain ⟨v, hvAux⟩ := Finsupp.ne_iff.1 ha
  have hw : 1 ≤ depAux_2 p m v.1.2 := by
    have : v.1.2 < m + 1 := v.2
    unfold depAux_2
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
      (by omega))
  have := Finsupp.le_weight (fun v : inrE (fun _ : ι => m + 1) => depAux_2 p m v.1.2)
    (s := v) (by omega) a
  have hv' : a v ≠ 0 := by simpa using hvAux
  omega
/-- 化简后证明HermiteH。 -/
theorem mvPolyMemSupportIff [Fact p.Prime] {P : psIdl S fun _ : ι => m + 1}
    (h : constantCoeff P = 0) : HermiteH p m 1 P := by
  intro a ha
  refine oneLeFinsupp_2 (p := p) fun h0 => ?_
  subst h0
  exact (MvPolynomial.mem_support_iff.1 ha) (by simpa [constantCoeff_eq] using h)
/-- 用反证法证明constantCoeff为零。 -/
theorem constantCoeffEqZero {w : ℕ} (hw : 0 < w) {P : psIdl S fun _ : ι => m + 1}
    (hP : HermiteH p m w P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra h
  have := hP 0 (MvPolynomial.mem_support_iff.2 h)
  simp at this
  omega
end Weight
section Unit
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {ι Ω : Type} [Field Ω]
/-- 用归纳法证明HermiteH。 -/
theorem HermiteH.aAux {t : ℕ} {s q : psIdl Ω fun _ : ι => m + 1} (hs : constantCoeff s ≠ 0)
    (h : HermiteH p m t (s * q)) : HermiteH p m t q := by
  set c := constantCoeff s
  set n := s - C c
  have hn : HermiteH p m 1 n := mvPolyMemSupportIff (by simp [n, c])
  have hq : q = C c⁻¹ * (s * q) - C c⁻¹ * (n * q) := by
    simp only [n]
    rw [← mul_sub, sub_mul, sub_sub_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hs, C_1, one_mul]
  suffices ∀ k ≤ t, HermiteH p m k q from this t le_rfl
  intro k
  induction k with
  | zero => exact fun _ => zeroLe_3 q
  | succ k ih =>
    intro hk
    have h1 : HermiteH p m (k + 1) (C c⁻¹ * (s * q)) := by
      simpa using HermiteH.mul (zeroLe_3 (p := p) (C c⁻¹)) (HermiteH.mono hk h)
    have h2 : HermiteH p m (k + 1) (C c⁻¹ * (n * q)) := by
      have := HermiteH.mul (zeroLe_3 (p := p) (C c⁻¹)) (HermiteH.mul hn (ih (by omega)))
      simpa [add_comm] using this
    rw [hq, sub_eq_add_neg]
    exact HermiteH.add h1 (HermiteH.exAlgClos h2)
end Unit
section Local
variable {Ω V : Type} [Field Ω]
/-- 用归纳法证明属于Ideal.span。 -/
theorem evalMemIdeal_2 (a : V → Ω) (q : MvPolynomial V Ω) :
    q - C (eval a q) ∈ Ideal.span (Set.range fun w => X w - C (a w)) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add q r hq hr =>
    rw [map_add, C_add, add_sub_add_comm]
    exact Ideal.add_mem _ hq hr
  | mul_X q v hq =>
    have e : q * X v - C (eval a (q * X v)) =
        (q - C (eval a q)) * X v + C (eval a q) * (X v - C (a v)) := by
      simp only [map_mul, eval_X]
      ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hq)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩))
/-- 逐点验证所需的s存在。 -/
theorem mulMemIdeal [Fintype V] [DecidableEq V] (E : V → MvPolynomial V Ω)
    (a : V → Ω) (hE : ∀ v, eval a (E v) = 0)
    (hdetAux : (Matrix.of fun v w => eval a (pderiv w (E v))).det ≠ 0) :
    ∃ s, eval a s ≠ 0 ∧ ∀ q, eval a q = 0 → s * q ∈ Ideal.span (Set.range E) := by
  set D : V → MvPolynomial V Ω := fun w => X w - C (a w)
  have hD : ∀ q, eval a q = 0 → q ∈ Ideal.span (Set.range D) := fun q hq => by
    simpa [hq] using evalMemIdeal_2 a q
  choose G hG using fun v => (Ideal.mem_span_range_iff_exists_fun).1 (hD (E v) (hE v))
  have hPolyEqZero_2 : ∀ v u, eval a (pderiv u (E v)) = eval a (G v u) := by
    intro v u
    rw [← hG v, map_sum, map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, D, map_sub, pderiv_X, pderiv_C,
      sub_zero, eval_X, eval_C, sub_self]
    rw [Finset.sum_eq_single u]
    · simp
    · intro w _ hw
      simp [hw.symm]
    · simp
  refine ⟨(Matrix.of G).det, ?_, fun q hq => ?_⟩
  · rw [RingHom.map_det]
    convert hdetAux using 2
    ext v w
    simp [hPolyEqZero_2]
  · have hDE : ∀ w, (Matrix.of G).det * D w ∈ Ideal.span (Set.range E) := by
      intro w
      have e : (Matrix.of G).det * D w =
          ∑ v, (Matrix.of G).adjugate w v * E v := by
        have h1 : (Matrix.of G).adjugate.mulVec ((Matrix.of G).mulVec D) =
            (Matrix.of G).det • D := by
          rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
        have h2 := congrFun h1 w
        have h3 : (Matrix.of G).mulVec D = E := by
          funext v
          simp [Matrix.mulVec, dotProduct, hG v]
        rw [h3] at h2
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
        exact h2.symm
      rw [e]
      exact Ideal.sum_mem _ fun v _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (hD q hq)
    rw [← hc, Finset.mul_sum]
    refine Ideal.sum_mem _ fun w _ => ?_
    rw [mul_left_comm]
    exact Ideal.mul_mem_left _ _ (hDE w)
end Local
section Eval
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι : Type} [Field K]
/-- 逐点验证系数恒等式。 -/
theorem aevalEqEqCoeff {S : Type} [CommRing S] [Algebra K S] (x : Pt p ι S)
    (F : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < m + 1) :
    ev K (fun _ : ι => m + 1) x ((mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) F).coeff j) =
      (mvPolyWittVector p K x F).coeff j := by
  set mvPMonomial := (ev K (fun _ : ι => m + 1) x).toRingHom
  have h1 : ev K (fun _ : ι => m + 1) x ((mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) F).coeff j) =
      (WittVector.map mvPMonomial (mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) F)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  have hf : ((WittVector.truncate (p := p) (m + 1)).comp (WittVector.map mvPMonomial)).comp
      (WittVector.map (algebraMap K (psIdl K fun _ : ι => m + 1))) =
      (WittVector.truncate (p := p) (m + 1)).comp (WittVector.map (algebraMap K S)) := by
    refine RingHom.ext fun w => TruncatedWittVector.ext fun i => ?_
    simp only [RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff]
    exact (ev K (fun _ : ι => m + 1) x).commutes _
  have hg : (WittVector.truncate (p := p) (m + 1)).comp (WittVector.map mvPMonomial) ∘
      aevalId p (fun _ : ι => m + 1) K = (WittVector.truncate (p := p) (m + 1)) ∘ x := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, RingHom.comp_apply, WittVector.coeff_truncate,
      WittVector.map_coeff, aevalId, WittVector.coeff_mk, dite_eq_left i.2]
    exact aeval_X _ _
  have key : WittVector.truncate (p := p) (m + 1) (WittVector.map mvPMonomial
      (mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) F)) =
      WittVector.truncate (m + 1) (mvPolyWittVector p K x F) := by
    simp only [mvPolyWittVector, coe_eval₂Hom]
    rw [← RingHom.comp_apply, MvPolynomial.eval₂_comp_left, hf, hg, MvPolynomial.eval₂_comp_left]
  have := congrArg (fun w => w.coeff (⟨j, hj⟩ : Fin (m + 1))) key
  simpa only [WittVector.coeff_truncate] using this
/-- 用外延性验证系数恒等式。 -/
theorem constantCoeffEqCoeff_4 {Ω κ : Type} [CommRing Ω] [Fintype κ] {x : Pt p ι Ω}
    {J : ι → κ → Ω} {x' : Pt p ι (psIdl Ω fun _ : κ => m + 1)} (h : EffectiveCurveHeights p m x J x') (l : ι) {j : ℕ}
    (hj : j < m + 1) : constantCoeff ((x' l).coeff j) = (x l).coeff j := by
  set d := x' l - WittVector.map C (x l)
  have hd : ∀ j < m + 1, constantCoeff (d.coeff j) = 0 := by
    intro j hj
    have h0 := constantCoeffEqZero (Nat.succ_pos _) (h ⟨(l, j), hj⟩)
    rw [map_sub, sub_eq_zero] at h0
    rw [h0, degNeEval]
    erw [aeval_X]
    simp only [map_sum, map_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    erw [constantCoeff_X]
    exact mul_zero _
  have hx : WittVector.map constantCoeff (x' l) =
      x l + WittVector.map (constantCoeff : (psIdl Ω fun _ : κ => m + 1) →+* Ω) d := by
    have e : x' l = WittVector.map C (x l) + d := by simp [d]
    rw [e, map_add]
    congr 1
    ext n
    simp [WittVector.map_coeff]
  have ht : WittVector.truncate (m + 1) (WittVector.map constantCoeff (x' l)) =
      WittVector.truncate (m + 1) (x l) := by
    have h0 : WittVector.truncate (m + 1)
        (WittVector.map (constantCoeff : (psIdl Ω fun _ : κ => m + 1) →+* Ω) d) = 0 := by
      refine TruncatedWittVector.ext fun i => ?_
      rw [WittVector.coeff_truncate, WittVector.map_coeff, hd i i.2]
      simp
    rw [hx, map_add, h0, add_zero]
  have := congrArg (fun w => w.coeff (⟨j, hj⟩ : Fin (m + 1))) ht
  simpa only [WittVector.coeff_truncate, WittVector.map_coeff] using this
/-- 用归纳法证明和式恒等式。 -/
theorem constantCoeffEqAdd_2 {Ω κ : Type} [CommRing Ω] [Algebra K Ω] [Fintype κ]
    {x : Pt p ι Ω} {J : ι → κ → Ω} {x' : Pt p ι (psIdl Ω fun _ : κ => m + 1)} (h : EffectiveCurveHeights p m x J x')
    (f : MatCoeffCarrier K (m + 1) ι) :
    constantCoeff (ev K (fun _ : ι => m + 1) x' f) = ev K (fun _ : ι => m + 1) x f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [ev, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a v ha =>
    simp only [map_mul, ha]
    congr 1
    simp only [ev, aeval_X]
    exact constantCoeffEqCoeff_4 h v.1.1 v.2
end Eval
end Arithmetic.V.SubIffFam.PrimeCharPCond_9
end
end
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
/-- 用归纳法证明和式恒等式。 -/
private theorem evalEq_132 {R S σ : Type} [CommRing R] [CommRing S]
    [DecidableEq σ] (f : R →+* S) (x : σ → S) (l : σ) {d : S} (hd : d * d = 0)
    (F : MvPolynomial σ R) :
    eval₂ f (fun v => x v + if v = l then d else 0) F =
      eval₂ f x F + d * eval₂ f x (pderiv l F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [eval₂_add, map_add, ha, hb]; ring
  | mul_X a v ha =>
    simp only [eval₂_mul, eval₂_X, ha, Derivation.leibniz, smul_eq_mul, eval₂_add, pderiv_X]
    by_cases h : v = l
    · subst h
      simp only [ite_true, Pi.single_eq_same, eval₂_one, mul_one]
      linear_combination (eval₂ f x (pderiv v a)) * hd
    · simp only [h, ite_false, Pi.single_apply, eval₂_zero, mul_zero, add_zero]
      ring
/-- 用归纳法证明幂恒等式。 -/
private theorem wittVectorEq_16 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (c e : WittVector p R) (j : ℕ) :
    WittVector.verschiebung^[j] (c + e) =
      WittVector.verschiebung^[j] c + WittVector.verschiebung^[j] e := by
  induction j with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]
/-- 分情形证明verschiebung等条件同时成立。 -/
private theorem wittVectorEqCoeff_4 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (z w : WittVector p R) (j : ℕ) :
    (∀ k < j, (z + WittVector.verschiebung^[j] w).coeff k = z.coeff k) ∧
      (z + WittVector.verschiebung^[j] w).coeff j = z.coeff j + w.coeff 0 := by
  classical
  set a : WittVector p R := WittVector.mk p fun k => if k < j then z.coeff k else 0
  set b : WittVector p R := WittVector.mk p fun k => z.coeff (k + j)
  have hdis : ∀ c : WittVector p R, ∀ n,
      a.coeff n = 0 ∨ (WittVector.verschiebung^[j] c).coeff n = 0 := by
    intro c n
    by_cases hn : n < j
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero c hn)
    · left; simp [a, hn]
  have hcoeff : ∀ c : WittVector p R, ∀ n, (a + WittVector.verschiebung^[j] c).coeff n =
      a.coeff n + (WittVector.verschiebung^[j] c).coeff n :=
    fun c n => WittVector.coeff_add_of_disjoint n _ _ (hdis c)
  have hz : z = a + WittVector.verschiebung^[j] b := by
    ext n
    rw [hcoeff]
    by_cases hn : n < j
    · simp [a, hn, WittVector.iterate_verschiebung_coeff_eq_zero b hn]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + j := ⟨n - j, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff]
      simp [a, b, hn]
  have hsum : z + WittVector.verschiebung^[j] w = a + WittVector.verschiebung^[j] (b + w) := by
    rw [wittVectorEq_16, ← add_assoc, ← hz]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hsum, hcoeff, WittVector.iterate_verschiebung_coeff_eq_zero _ hk]
    conv_rhs => rw [hz, hcoeff, WittVector.iterate_verschiebung_coeff_eq_zero _ hk]
  · rw [hsum, hcoeff]
    have h0 := WittVector.iterate_verschiebung_coeff (b + w) j 0
    rw [zero_add] at h0
    rw [h0, WittVector.add_coeff_zero]
    simp [a, b]
/-- 改写后证明系数恒等式。 -/
private theorem coeffEqAeval_3 {p : ℕ} [Fact p.Prime] {K Ω ι : Type} [Field K] [Field Ω]
    [Algebra K Ω] (x : Pt p ι Ω) (G : MvPolynomial ι (WittVector p K)) :
    (mvPolyWittVector p K x G).coeff 0 =
      aeval (fun l => (x l).coeff 0) (G.map WittVector.constantCoeff) := by
  have h1 : (mvPolyWittVector p K x G).coeff 0 = WittVector.constantCoeff (mvPolyWittVector p K x G) := rfl
  rw [h1, mvPolyWittVector, coe_eval₂Hom, eval₂_comp_left, aeval_def, eval₂_map]
  congr 1
/-- 分情形证明PrimeCharPCond_39。 -/
theorem charPCharPOfInjectiveAlgebraMap : PrimeCharPCond_39 := by
  intro p _ m K Ω ι _ _ _ _ ρ x i l j hj
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP (DualNumber Ω) p :=
    charP_of_injective_ringHom (f := TrivSqZeroExt.inlHom Ω Ω) TrivSqZeroExt.inl_injective p
  set dualNumber_37 : Ω →ₐ[K] DualNumber Ω := TrivSqZeroExt.inlAlgHom K Ω Ω with hAlgebraMapNeRoot
  set F := ρ i with hF
  set v0 : inrE (fun _ : ι => m + 1) := ⟨(l, j), hj⟩ with hv0Aux
  set P := expAux_29 (m := m) ρ i j with hP
  set b : inrE (fun _ : ι => m + 1) → Ω := fun v => (x v.1.1).coeff v.1.2 with hb
  set x' : Pt p ι (DualNumber Ω) := fun l' => WittVector.map (dualNumber_37 : Ω →+* DualNumber Ω) (x l')
  set d : WittVector p (DualNumber Ω) :=
    WittVector.verschiebung^[j] (WittVector.teichmuller p DualNumber.eps) with hd
  set y : Pt p ι (DualNumber Ω) := fun l' => x' l' + if l' = l then d else 0 with hy
  set y2 : Pt p ι (DualNumber Ω) := fun l' => WittVector.mk p fun k =>
    dualNumber_37 ((x l').coeff k) + if l' = l ∧ k = j then DualNumber.eps else 0 with hy2
  have hι : ∀ Q : psIdl K (fun _ : ι => m + 1), aeval (fun v => dualNumber_37 (b v)) Q = dualNumber_37 (aeval b Q) := by
    intro Q
    rw [← AlgHom.comp_apply, comp_aeval]
  have h1 : ev K (fun _ : ι => m + 1) y2 P =
      dualNumber_37 (ev K (fun _ : ι => m + 1) x P) +
        DualNumber.eps * dualNumber_37 (ev K (fun _ : ι => m + 1) x (pderiv v0 P)) := by
    have hptAux : (fun v : inrE (fun _ : ι => m + 1) => (y2 v.1.1).coeff v.1.2) =
        fun v => dualNumber_37 (b v) + if v = v0 then DualNumber.eps else 0 := by
      funext v
      have hiff : v = v0 ↔ (v.1.1 = l ∧ v.1.2 = j) := by
        constructor
        · rintro rfl
          simp [hv0Aux]
        · rintro ⟨e1, e2⟩
          exact Subtype.ext (Prod.ext e1 e2)
      simp only [hy2, WittVector.coeff_mk, hb]
      by_cases h : v.1.1 = l ∧ v.1.2 = j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 h))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
          ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.1 h))]
    have e1 : ev K (fun _ : ι => m + 1) y2 P =
        eval₂ (algebraMap K (DualNumber Ω)) (fun v => dualNumber_37 (b v) + if v = v0 then DualNumber.eps
          else 0) P := by
      rw [← hptAux]; rfl
    rw [e1, evalEq_132 _ _ _ DualNumber.eps_mul_eps, ← aeval_def, ← aeval_def,
      hι, hι]
    rfl
  have h2 : ev K (fun _ : ι => m + 1) y2 P = (mvPolyWittVector p K y2 F).coeff j :=
    PrimeCharPCond_9.aevalEqEqCoeff y2 F hj
  have ht : ∀ l', WittVector.truncate (j + 1) (y2 l') = WittVector.truncate (j + 1) (y l') := by
    intro l'
    refine TruncatedWittVector.ext fun k => ?_
    simp only [WittVector.coeff_truncate, hy2, hy, WittVector.coeff_mk]
    by_cases hl : l' = l
    · subst hl
      have hc := wittVectorEqCoeff_4 (x' l') (WittVector.teichmuller p DualNumber.eps) j
      simp only [ite_true, true_and]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 k.2) with hk | hk
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.ne_of_lt hk)), add_zero, hc.1 _ hk]
        simp [x', WittVector.map_coeff]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hk), hk, hc.2, WittVector.teichmuller_coeff_zero]
        simp [x', WittVector.map_coeff]
    · simp [hl, x', WittVector.map_coeff]
  have h3 : (mvPolyWittVector p K y2 F).coeff j = (mvPolyWittVector p K y F).coeff j := by
    have key : WittVector.truncate (j + 1) (mvPolyWittVector p K y2 F) =
        WittVector.truncate (j + 1) (mvPolyWittVector p K y F) := by
      simp only [mvPolyWittVector, coe_eval₂Hom]
      rw [eval₂_comp_left, eval₂_comp_left]
      congr 1
      funext l'
      exact ht l'
    have := congrArg (fun w => w.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
    simpa only [WittVector.coeff_truncate] using this
  have hdd : d * d = 0 := by
    rw [hd, WittVector.iterate_verschiebung_mul, ← iterate_map_mul, ← map_mul,
      DualNumber.eps_mul_eps, WittVector.teichmuller_zero, iterate_map_zero, iterate_map_zero]
  have h4 : mvPolyWittVector p K y F = mvPolyWittVector p K x' F + d * mvPolyWittVector p K x' (pderiv l F) := by
    simp only [mvPolyWittVector, coe_eval₂Hom]
    exact evalEq_132 _ x' l hdd F
  have h5 : ∀ G, mvPolyWittVector p K x' G =
      WittVector.map (dualNumber_37 : Ω →+* DualNumber Ω) (mvPolyWittVector p K x G) := by
    intro G
    simp only [mvPolyWittVector, coe_eval₂Hom]
    rw [eval₂_comp_left]
    congr 1
  set submodAux_24 := mvPolyWittVector p K x F
  set unifIffSr := mvPolyWittVector p K x (pderiv l F)
  have h6Aux : (mvPolyWittVector p K y F).coeff j =
      dualNumber_37 (submodAux_24.coeff j) + DualNumber.eps * dualNumber_37 (unifIffSr.coeff 0 ^ p ^ j) := by
    rw [h4, h5, h5, hd, WittVector.iterate_verschiebung_mul_left,
      (wittVectorEqCoeff_4 _ _ j).2, WittVector.mul_coeff_zero,
      WittVector.teichmuller_coeff_zero, WittVector.iterate_frobenius_coeff,
      WittVector.map_coeff, WittVector.map_coeff, map_pow]
    rfl
  have h7 := congrArg TrivSqZeroExt.snd (h1.symm.trans (h2.trans (h3.trans h6Aux)))
  simp only [hAlgebraMapNeRoot, TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, DualNumber.fst_eps,
    DualNumber.snd_eps] at h7
  simp only [smul_eq_mul, mul_zero, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul,
    zero_add, MulOpposite.op_pow, MulOpposite.unop_pow] at h7
  rw [pderiv_map, ← coeffEqAeval_3]
  exact h7
end Arithmetic.V.SubIffFam
end
end
end

/- P.M09182 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
open Arithmetic.submoduleMatrix.Core (rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
section HermiteH
variable {p : ℕ} {m : ℕ} {κ S : Type} [CommRing S]
/-- 改写后证明HermiteH。 -/
private lemma HermiteH.mul {a b : ℕ} {P P' : psIdl S fun _ : κ => m + 1} (hP : HermiteH p m a P)
    (hP' : HermiteH p m b P') : HermiteH p m (a + b) (P * P') := by
  classical
  intro c hc
  obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul P P' hc)
  rw [map_add]
  exact Nat.add_le_add (hP c₁ h₁) (hP' c₂ h₂)
/-- 用归纳法证明HermiteH。 -/
private lemma HermiteH.pow {a : ℕ} {P : psIdl S fun _ : κ => m + 1} (hP : HermiteH p m a P) (n : ℕ) :
    HermiteH p m (n * a) (P ^ n) := by
  induction n with
  | zero => intro c hc; simp
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hP
end HermiteH
namespace PrimeCharPCond_12
section Weights
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {κ S : Type} [CommRing S]
/-- 逐点定义finsuppWeight_2。 -/
def finsuppWeight_2 (p : ℕ) (m : ℕ) {κ : Type} (a : ProjH fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v : inrE fun _ : κ => m + 1 => depAux_2 p m v.1.2) a
/-- 逐点定义idealAux_9。 -/
def idealAux_9 (p : ℕ) (m : ℕ) (κ S : Type) [CommRing S] (w : ℕ) :
    Ideal (psIdl S fun _ : κ => m + 1) :=
  Ideal.span ((fun a => monomial a (1 : S)) '' {a | w < finsuppWeight_2 p m a})
/-- 由整数约束推出depAux_2为正。 -/
lemma valuePos_35 (v : inrE fun _ : κ => m + 1) : 0 < depAux_2 p m v.1.2 := by
  have hvAux := v.2
  unfold depAux_2
  exact Nat.mul_pos (pow_pos (Nat.Prime.pos Fact.out) _) (by simp at hvAux; omega)
/-- 改写后证明finsuppWeight_2为正。 -/
lemma finsuppWeightPos {a : ProjH fun _ : κ => m + 1} (ha : a ≠ 0) : 0 < finsuppWeight_2 p m a := by
  obtain ⟨v, hvAux⟩ := Finsupp.ne_iff.mp ha
  unfold finsuppWeight_2
  rw [Finsupp.weight_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun v => a v • depAux_2 p m v.1.2)
    (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hvAux))
  exact Nat.mul_pos (Nat.pos_of_ne_zero hvAux) (valuePos_35 v)
omit [Fact p.Prime] in
/-- 改写后证明属于idealAux_9。 -/
lemma idealIffSupport_2 {w : ℕ} {P : psIdl S fun _ : κ => m + 1} :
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
/-- 用反证法证明系数为零。 -/
lemma coeffEqZero_19 {w : ℕ} {P : psIdl S fun _ : κ => m + 1}
    (hP : P ∈ idealAux_9 p m κ S w) {I : ProjH fun _ : κ => m + 1} (hI : finsuppWeight_2 p m I ≤ w) :
    P.coeff I = 0 := by
  by_contra h
  exact absurd (idealIffSupport_2.mp hP I (mem_support_iff.mpr h)) (not_lt.mpr hI)
/-- 改写后证明HermiteH。 -/
lemma mvPolyMemSupportIff {P : psIdl S fun _ : κ => m + 1} (hP : constantCoeff P = 0) :
    HermiteH p m 1 P := by
  intro a ha
  have : a ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp ha) (by rw [← constantCoeff_eq]; exact hP)
  exact finsuppWeightPos this
/-- 由整数约束推出属于idealAux_9。 -/
lemma powMemIdeal_2 {P : psIdl S fun _ : κ => m + 1} (hP : constantCoeff P = 0) (w : ℕ) :
    P ^ (w + 1) ∈ idealAux_9 p m κ S w := by
  rw [idealIffSupport_2]
  intro a ha
  have := (mvPolyMemSupportIff (p := p) (m := m) hP).pow (w + 1) a ha
  unfold finsuppWeight_2
  omega
/-- 用反证法证明系数恒等式。 -/
lemma coeffEqConstantCoeff_6 {w : ℕ} {F : psIdl S fun _ : κ => m + 1} (hF : HermiteH p m w F)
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
/-- 改写后证明IsUnit。 -/
lemma isUnitIdeal {w : ℕ} {b : psIdl Ω fun _ : κ => m + 1}
    (hb : constantCoeff b ≠ 0) : IsUnit (Ideal.Quotient.mk (idealAux_9 p m κ Ω w) b) := by
  have hu : IsUnit (Ideal.Quotient.mk (idealAux_9 p m κ Ω w) (C (constantCoeff b))) :=
    (isUnit_iff_ne_zero.mpr hb).map ((Ideal.Quotient.mk _).comp C)
  have hn : IsNilpotent (Ideal.Quotient.mk (idealAux_9 p m κ Ω w) (b - C (constantCoeff b))) :=
    ⟨w + 1, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact powMemIdeal_2 (by simp) w⟩
  have := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  rwa [← map_add, add_sub_cancel] at this
/-- 整理多项式得系数恒等式。 -/
lemma constantCoeffEq_4 {w : ℕ} {F G a b : psIdl Ω fun _ : κ => m + 1} (hF : HermiteH p m w F)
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
/-- 用外延性验证rowAux的等价刻画。 -/
lemma wittVectorIff {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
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
/-- 逐点验证和式恒等式。 -/
lemma evalId5L {K ι S : Type} [CommRing K] [CommRing S] [Algebra K S] {m : ℕ}
    {x x' : Pt p ι S} (h : ∀ l, rowAux (m + 1) (x l) (x' l)) (Q : psIdl K fun _ : ι => m + 1) :
    ev K (fun _ : ι => m + 1) x Q = ev K _ x' Q := by
  unfold ev
  exact congrArg (fun g => aeval g Q) (funext fun v => h v.1.1 v.1.2 v.2)
/-- 改写后证明ev恒等式。 -/
lemma aevalEq_11 {K ι S S' : Type} [CommRing K] [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] {dep : ι → ℕ} (f : S →ₐ[K] S') (x : Pt p ι S) (Q : psIdl K dep) :
    f (ev K dep x Q) = ev K dep (Pt.map f.toRingHom x) Q := by
  unfold ev Pt.map
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 1
/-- 以求和定义wittVector_9。 -/
def wittVector_9 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (a : WittVector p S) (c : μ → S) :
    WittVector p (psIdl S fun _ : μ => m + 1) :=
  WittVector.map C a + ∑ k, WittVector.teichmuller p (C (c k)) * aevalId p (fun _ : μ => m + 1) S k
/-- 以求和定义elimInrSuccPos。 -/
def elimInrSuccPos (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : μ → S) :
    psIdl S fun _ : μ => m + 1 :=
  ∑ k, C (c k) * X (σ := inrE fun _ : μ => m + 1) ⟨(k, 0), Nat.succ_pos m⟩
/-- 改写后证明constantCoeff为零。 -/
lemma constantCoeffEqZero_2 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : μ → S) :
    constantCoeff (elimInrSuccPos m c) = 0 := by
  unfold elimInrSuccPos
  rw [map_sum]
  exact Finset.sum_eq_zero fun k _ => by erw [map_mul, constantCoeff_X, mul_zero]
/-- 以求和定义mvPolyAux_174。 -/
def mvPolyAux_174 (m w : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (t : S) (c : μ → S) :
    psIdl S fun _ : μ => m + 1 :=
  C t * ∑ i ∈ Finset.range (w + 1), (-elimInrSuccPos m c) ^ i
/-- 化简后证明MvPolynomial.map恒等式。 -/
lemma mvPolyEq_149 (m : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (c : μ → S) : MvPolynomial.map f (elimInrSuccPos m c) = elimInrSuccPos m (f ∘ c) := by
  simp only [elimInrSuccPos, map_sum, map_mul, map_C, Function.comp_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg _ (map_X f _)
/-- 化简后证明MvPolynomial.map恒等式。 -/
lemma mvPolyEq_146 (m w : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (t : S) (c : μ → S) :
    MvPolynomial.map f (mvPolyAux_174 m w t c) = mvPolyAux_174 m w (f t) (f ∘ c) := by
  unfold mvPolyAux_174
  simp only [map_mul, map_C, map_sum, map_pow, map_neg, mvPolyEq_149]
variable (p) in
/-- 逐点定义elimWittVector。 -/
def elimWittVector (m w : ℕ) {ι μ S : Type} [Fintype μ] [CommRing S] (u : WittVector p S)
    (u' : ι → WittVector p S) (t : ι → S) (y : Option ι → μ → S) :
    Pt p (Option ι ⊕ ι) (psIdl S fun _ : μ => m + 1) :=
  Sum.elim (fun o => o.elim (wittVector_9 m u (y none))
      fun l => wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y (some l) a)
    fun l => WittVector.teichmuller p (mvPolyAux_174 m w (t l) (y (some l)))
/-- 用外延性验证WittVector.map恒等式。 -/
lemma wittEqEval2 {μ S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (dep : μ → ℕ)
    (k : μ) :
    WittVector.map (MvPolynomial.map f) (aevalId p dep S k) = aevalId p dep S' k := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs with h
  · exact map_X f _
  · exact map_zero _
/-- 用外延性验证WittVector.map恒等式。 -/
lemma wittVectorEq_77 (m : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (a : WittVector p S) (c : μ → S) :
    WittVector.map (MvPolynomial.map f) (wittVector_9 m a c) = wittVector_9 m (WittVector.map f a) (f ∘ c) := by
  unfold wittVector_9
  simp only [map_add, map_sum, map_mul, WittVector.map_teichmuller, map_C, wittEqEval2, Function.comp]
  congr 1
  ext j
  simp [WittVector.map_coeff]
/-- 逐点验证Pt.map恒等式。 -/
lemma mvPolyEqWittVector (m w : ℕ) {ι μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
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
/-- 改写后证明rowAux。 -/
lemma wittVector_73 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] {a a' : WittVector p S}
    (h : rowAux (m + 1) a a') (c : μ → S) : rowAux (m + 1) (wittVector_9 m a c) (wittVector_9 m a' c) := by
  have hC : rowAux (m + 1) (WittVector.map (C : S →+* psIdl S fun _ : μ => m + 1) a)
      (WittVector.map C a') :=
    fun j hj => by simp [WittVector.map_coeff, h j hj]
  rw [wittVectorIff] at hC ⊢
  unfold wittVector_9
  rw [map_add, map_add, hC]
/-- 化简后证明ev恒等式。 -/
lemma evalEqWittVectorEq {K : Type} [CommRing K] (m w : ℕ) {ι μ S : Type} [Fintype μ]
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
/-- 化简后证明系数恒等式。 -/
lemma wittVectorEqCoeff_5 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (a : WittVector p S)
    (c : μ → S) : (wittVector_9 m a c).coeff 0 = C (a.coeff 0) + elimInrSuccPos m c := by
  have h := congrArg (fun z => WittVector.constantCoeff z) (rfl : wittVector_9 m a c = wittVector_9 m a c)
  simp only [wittVector_9, ← WittVector.constantCoeff_apply, map_add, map_sum, map_mul] at h ⊢
  simp [WittVector.constantCoeff_apply, WittVector.map_coeff, aevalId, elimInrSuccPos]
end Witt
end PrimeCharPCond_12
end Arithmetic.V.SubIffFam
end
end
end

/- P.M35886 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.MvPowerSeriesCond
open Fintype (card)
section Degrees
variable {σ τ K : Type} [Field K]
/-- 改写后证明系数的上界。 -/
private lemma coeffLeAdd {P Q : MvPolynomial τ (MvPolynomial σ K)} {a b : ℕ}
    (hP : ∀ c, (P.coeff c).totalDegree ≤ a) (hQ : ∀ c, (Q.coeff c).totalDegree ≤ b) (c : τ →₀ ℕ) :
    ((P * Q).coeff c).totalDegree ≤ a + b := by
  classical
  rw [coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hP _) (hQ _))
/-- 用归纳法证明系数的上界。 -/
private lemma coeffLeMul {P : MvPolynomial τ (MvPolynomial σ K)} {a : ℕ}
    (hP : ∀ c, (P.coeff c).totalDegree ≤ a) (k : ℕ) (c : τ →₀ ℕ) :
    ((P ^ k).coeff c).totalDegree ≤ k * a := by
  classical
  induction k generalizing c with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact coeffLeAdd ih hP c
/-- 用归纳法证明乘积的上界。 -/
private lemma coeffLeSum {ι : Type} (t : Finset ι)
    (P : ι → MvPolynomial τ (MvPolynomial σ K)) (a : ι → ℕ)
    (hP : ∀ i ∈ t, ∀ c, ((P i).coeff c).totalDegree ≤ a i) (c : τ →₀ ℕ) :
    ((∏ i ∈ t, P i).coeff c).totalDegree ≤ ∑ i ∈ t, a i := by
  classical
  induction t using Finset.induction_on generalizing c with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact coeffLeAdd (hP j (Finset.mem_insert_self j t))
      (ih fun i hi => hP i (Finset.mem_insert_of_mem hi)) c
end Degrees
/-- 改写后证明pderiv的上界。 -/
private lemma pderivEqZero {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (P : MvPolynomial (Fin n) R) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [pderiv_monomial]
  have h1 : ((s - Finsupp.single i 1).sum fun _ => id) ≤ s.sum fun _ e => e := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.sum_le_sum fun k _ => by simp
  exact (totalDegree_monomial_le _ _).trans (h1.trans (le_totalDegree hs))
/-- 由totalDegree推出map的上界。 -/
private lemma totalDegreeBound_6 {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial ι R) : (map f P).totalDegree ≤ P.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f P)
/-- 改写后证明M.det.totalDegree的上界。 -/
private lemma detLeCard_2 {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (d : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ n * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  have hprodA : (∏ i, M (π i) i).totalDegree ≤ n * d :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => hM (π i) i).trans (by simp))
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, totalDegree_neg]
/-- 用归纳法证明PolyH。 -/
private lemma succPowSucc_3 {ι R : Type} [CommRing R] {w : ι → ℕ} {N : ℕ} {P : MvPolynomial ι R}
    (h : PolyH w N P) (k : ℕ) : PolyH w (k * N) (P ^ k) := by
  induction k with
  | zero => simpa using PolyH.C (w := w) 0 (1 : R)
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h
section Spaces
variable (K : Type) [Field K]
/-- 逐点定义submodMvPoly_7。 -/
private def submodMvPoly_7 (n d : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  Submodule.span K (Set.range fun k : Fin n → Fin (d + 1) =>
    monomial (Finsupp.equivFunOnFinite.symm fun i => (k i : ℕ)) (1 : K))
/-- 化简后证明维数的上界。 -/
private lemma finrankLeCard_2 (n d : ℕ) : Module.finrank K (submodMvPoly_7 K n d) ≤ (d + 1) ^ n :=
  (finrank_range_le_card (R := K) _).trans (by simp)
/-- 由span_of_finite推出Module.Finite。 -/
private lemma finiteDimensionalSpanOfFinite (n d : ℕ) : Module.Finite K (submodMvPoly_7 K n d) :=
  FiniteDimensional.span_of_finite K (Set.finite_range _)
/-- 用外延性验证属于submodMvPoly_7。 -/
private lemma pMembership_2 {n d : ℕ} {P : MvPolynomial (Fin n) K}
    (h : ∀ c ∈ P.support, ∀ i, c i ≤ d) :
    P ∈ submodMvPoly_7 K n d := by
  classical
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun c hc => ?_
  have hmonAux : monomial c (P.coeff c) = P.coeff c • monomial c (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hmonAux]
  refine Submodule.smul_mem _ _
    (Submodule.subset_span ⟨fun i => ⟨c i, Nat.lt_succ_of_le (h c hc i)⟩, ?_⟩)
  ext i
  simp
/-- 改写后证明大小关系。 -/
private lemma dBound_2 {n d : ℕ} {P : MvPolynomial (Fin n) K} (h : P.totalDegree ≤ d) :
    ∀ c ∈ P.support, ∀ i, c i ≤ d := by
  intro c hc i
  refine le_trans ?_ ((le_totalDegree hc).trans h)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.single_le_sum (f := fun j => c j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
/-- 逐点定义mvPolyAux_296。 -/
private def mvPolyAux_296 {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ) :
    (T × (Fin n → Fin (d + 1)) → K) →ₗ[K] mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m :=
  Fintype.linearCombination K fun x =>
    monomial x.1.1 (monomial (Finsupp.equivFunOnFinite.symm fun i => (x.2 i : ℕ)) (1 : K))
variable {K}
/-- 化简后证明系数恒等式。 -/
private lemma addEqMonom {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    (u : T × (Fin n → Fin (d + 1)) → K) (b : Fin n × Fin m →₀ ℕ) :
    (mvPolyAux_296 K T d u).coeff b = ∑ x : T × (Fin n → Fin (d + 1)), if x.1.1 = b then
      u x • monomial (Finsupp.equivFunOnFinite.symm fun i => (x.2 i : ℕ)) (1 : K) else 0 := by
  classical
  simp only [mvPolyAux_296, Fintype.linearCombination_apply, coeff_sum, coeff_smul, coeff_monomial]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp
/-- 改写后证明属于restrictSupport。 -/
private lemma mvPolyMemRestrictSupport {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    (u : T × (Fin n → Fin (d + 1)) → K) (b : Fin n × Fin m →₀ ℕ) :
    (mvPolyAux_296 K T d u).coeff b ∈ restrictSupport K {a | ∀ i, a i ≤ d} := by
  classical
  rw [addEqMonom]
  refine Submodule.sum_mem _ fun x _ => ?_
  split_ifs
  · refine Submodule.smul_mem _ _ ((mem_restrictSupport_iff K).2 fun c hc => ?_)
    have hc' := Finset.mem_singleton.1 (support_monomial_subset hc)
    subst hc'
    intro i
    simpa using Nat.lt_succ_iff.1 (x.2 i).isLt
  · exact zero_mem _
/-- 用反证法证明属于给定集合。 -/
private lemma bMemT {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    (u : T × (Fin n → Fin (d + 1)) → K) {b : Fin n × Fin m →₀ ℕ}
    (hb : b ∈ (mvPolyAux_296 K T d u).support) : b ∈ T := by
  classical
  by_contra hT
  refine (mem_support_iff.1 hb) ?_
  rw [addEqMonom]
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs with h
  · exact absurd (h ▸ x.1.2) hT
  · rfl
/-- 逐点验证mvPolyAux_296非零。 -/
private lemma mvPolyNeZero_11 {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    {u : T × (Fin n → Fin (d + 1)) → K} (hu : u ≠ 0) : mvPolyAux_296 K T d u ≠ 0 := by
  classical
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hu
  intro h
  have h1 := congrArg (fun q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m =>
    (q.coeff x₀.1.1).coeff (Finsupp.equivFunOnFinite.symm fun i => (x₀.2 i : ℕ))) h
  simp only [addEqMonom, hahnEqPS, coeff_sum] at h1
  rw [Finset.sum_eq_single x₀] at h1
  · simp only [↓reduceIte, coeff_smul, coeff_monomial, smul_eq_mul, mul_one] at h1
    exact hx₀ h1
  · intro x _ hx
    split_ifs with hb
    · rw [coeff_smul, coeff_monomial]
      split_ifs with hk
      · exfalso
        apply hx
        have h2 : ∀ i, (x.2 i : ℕ) = x₀.2 i := fun i => by
          simpa using congrArg (fun f : Fin n →₀ ℕ => f i) hk
        exact Prod.ext (Subtype.ext hb) (funext fun i => Fin.ext (h2 i))
      · simp
    · simp
  · simp
end Spaces
/-- 整理多项式得Finsupp.weight的上界。 -/
private lemma finsuppBound_5 {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    Finsupp.weight (analyticAtMatrix p) b ≤ m * ∑ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b := by
  simp only [finsuppEqInl, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  have hsum : ∑ i : Fin n, m * (b v * mvPolynomialWittVector_3 p i v) = m * (b v * p ^ ((v.2 : ℕ) + 1)) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    simp [mvPolynomialWittVector_3]
  rw [hsum, analyticAtMatrix]
  have hvAux : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  calc b v * (((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1))
        = ((v.2 : ℕ) + 1) * (b v * p ^ ((v.2 : ℕ) + 1)) := by ring
    _ ≤ m * (b v * p ^ ((v.2 : ℕ) + 1)) := Nat.mul_le_mul_right _ hvAux
/-- 改写后证明Finsupp.weight恒等式。 -/
private lemma finsuppEqSupport {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    Finsupp.weight (analyticAtMatrix p) b = ∑ v ∈ b.support, b v * analyticAtMatrix p v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]
/-- 以乘积定义mvPolyAux_179。 -/
private def mvPolyAux_179 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (b : Fin n × Fin m →₀ ℕ) :
    mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m :=
  C ((∏ i, X i ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (analyticAtMatrix p) b)) * ∏ v ∈ b.support, η v ^ b v
/-- 改写后证明mvPolyAux_86恒等式。 -/
private lemma coeffEq_25 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ)
    (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (T : Finset (Fin n × Fin m →₀ ℕ))
    (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (hq : ∀ b ∈ q.support, b ∈ T) :
    mvPolyAux_86 p K D w Δ η q = ∑ b ∈ T, q.coeff b • mvPolyAux_179 p K D w Δ η b := by
  unfold mvPolyAux_86
  rw [Finset.sum_subset (fun b hb => hq b hb) (fun b _ hb => by rw [notMem_support_iff.1 hb]; simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [mvPolyAux_179, smul_eq_C_mul, map_mul, mul_assoc]
/-- 由多项式不等式推出乘积的上界。 -/
private lemma addStrictBound_4 {n g m D A P : ℕ} (hn : 0 < n) (hg : n ≤ g) (hm : 0 < m) (hD : 0 < D) :
    n * P + (n * (D * P) + 2 * (g * m * D * P) * (n * A) +
      4 * (n + 1) * (A + 1) * (g * m * D * P)) <
      7 * (g + 1) * (A + 1) * (g * m * D) * (P + 1) := by
  have hW1Impl : n ≤ g * m * D := by
    calc n = n * 1 * 1 := by ring
      _ ≤ g * m * D := Nat.mul_le_mul (Nat.mul_le_mul hg hm) hD
  have hW2Impl : n * D ≤ g * m * D := Nat.mul_le_mul_right _ (by nlinarith)
  have hB : n * A ≤ (g + 1) * (A + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hB2 : 2 ≤ (g + 1) * (A + 1) := by nlinarith
  have e1 : n * P ≤ g * m * D * P := Nat.mul_le_mul_right _ hW1Impl
  have e2 : n * (D * P) ≤ g * m * D * P := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hW2Impl
  have e3A : 2 * (g * m * D * P) * (n * A) ≤ 2 * (g * m * D * P) * ((g + 1) * (A + 1)) :=
    Nat.mul_le_mul_left _ hB
  have e4 : 4 * (n + 1) * (A + 1) * (g * m * D * P) ≤ 4 * (g + 1) * (A + 1) * (g * m * D * P) := by
    gcongr
  have e5 : 2 * (g * m * D * P) ≤ (g + 1) * (A + 1) * (g * m * D * P) := Nat.mul_le_mul_right _ hB2
  have e6 : 0 < (g + 1) * (A + 1) * (g * m * D) :=
    Nat.mul_pos (by positivity) (Nat.mul_pos (Nat.mul_pos (by omega) hm) hD)
  nlinarith
/-- 由多项式不等式推出ArithCond_80。 -/
private lemma ltTwoPowSelfMulLeMulRight : ArithCond_80 := by
  intro g δ l y n hn hy
  have h2 : ∀ k : ℕ, k + 1 ≤ 2 ^ k := fun k => Nat.lt_two_pow_self
  have a3 : l + 10 * g + 10 ≤ 2 ^ l * 2 ^ (4 * g + 4) := by
    have b2A : 10 * g + 10 ≤ 2 ^ (4 * g + 4) := by
      calc 10 * g + 10 ≤ (4 * g + 1) * 2 ^ 4 := by omega
        _ ≤ 2 ^ (4 * g) * 2 ^ 4 := Nat.mul_le_mul_right _ (h2 _)
        _ = 2 ^ (4 * g + 4) := (pow_add _ _ _).symm
    calc l + 10 * g + 10 ≤ (l + 1) * (10 * g + 10) := by nlinarith
      _ ≤ 2 ^ l * 2 ^ (4 * g + 4) := Nat.mul_le_mul (h2 l) b2A
  have hF : 7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) ≤
      2 ^ (2 * l + δ + 6 * g + 8) := by
    have a1 : g + 1 ≤ 2 ^ g := h2 g
    have a2 : 2 ^ δ + 1 ≤ 2 ^ (δ + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := δ)
      omega
    calc 7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) ≤
        2 ^ 3 * 2 ^ g * 2 ^ (δ + 1) * (2 ^ g * 2 ^ l * (2 ^ l * 2 ^ (4 * g + 4))) := by
          gcongr
          · norm_num
          · omega
      _ = 2 ^ (2 * l + δ + 6 * g + 8) := by ring
  have hn2 : n ≤ 2 ^ n := (Nat.le_succ n).trans (h2 n)
  have hexpAux : 6 + n + (2 * l + δ + 6 * g + 8) * n ≤ 2 ^ y := by
    have := Nat.mul_le_mul_left (2 * l + δ + 6 * g + 8) hn
    nlinarith
  calc 64 * n * (7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤
      2 ^ 6 * 2 ^ n * (2 ^ (2 * l + δ + 6 * g + 8)) ^ n := by
        gcongr
        norm_num
    _ = 2 ^ (6 + n + (2 * l + δ + 6 * g + 8) * n) := by rw [← pow_mul]; ring
    _ ≤ 2 ^ 2 ^ y := Nat.pow_le_pow_right (by norm_num) hexpAux
/-- 整理多项式得系数的上界。 -/
private lemma coeffLePow (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w d A B : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m)
    (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (hq : ∀ b, (q.coeff b).totalDegree ≤ d)
    (hΔ : Δ.totalDegree ≤ A) (hη : ∀ v c, ((η v).coeff c).totalDegree ≤ B * analyticAtMatrix p v)
    (hwt : ∀ b ∈ q.support, Finsupp.weight (analyticAtMatrix p) b ≤ w) (c : Fin n × Fin m →₀ ℕ) :
    ((mvPolyAux_86 p K D w Δ η q).coeff c).totalDegree ≤
      d + (n * (D * p ^ m) + 2 * w * A + B * w) := by
  classical
  rw [coeffEq_25 p K D w Δ η q.support q (fun b hb => hb), coeff_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [coeff_smul, smul_eq_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (hq b) ?_)
  rw [mvPolyAux_179, coeff_C_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (totalDegree_finsetProd _ _).trans ?_
      exact (Finset.sum_le_sum (g := fun _ => D * p ^ m) fun i _ =>
        (totalDegree_X_pow _ _).le.trans (Nat.sub_le _ _)).trans (by simp)
    · exact (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.sub_le _ _) hΔ)
  · refine (coeffLeSum _ _ (fun v => b v * (B * analyticAtMatrix p v))
      (fun v _ c' => coeffLeMul (hη v) _ c') c).trans ?_
    calc ∑ v ∈ b.support, b v * (B * analyticAtMatrix p v) = B * Finsupp.weight (analyticAtMatrix p) b := by
          rw [finsuppEqSupport, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ B * w := Nat.mul_le_mul_left _ (hwt b hb)
/-- 改写后证明PolyH。 -/
private lemma unfoldMono (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w N : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m)
    (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (hη : ∀ v, PolyH (analyticAtMatrix p) (analyticAtMatrix p v) (η v))
    (hwt : ∀ b ∈ q.support, Finsupp.weight (analyticAtMatrix p) b ≤ N) :
    PolyH (analyticAtMatrix p) N (mvPolyAux_86 p K D w Δ η q) := by
  unfold mvPolyAux_86
  refine PolyH.mprA fun b hb => ?_
  refine ((PolyH.C 0 _).mul (PolyH.inlMemInr fun v _ => succPowSucc_3 (hη v) (b v))).mono ?_
  rw [zero_add, ← finsuppEqSupport]
  exact hwt b hb
/-- 用反证法证明所需的q存在。 -/
private lemma polynomialCondLtMvPoly (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (hCS : SubmodCoeffCond p K)
    (hTsubC : ComputableAddSubgroupCond) (n l y g A : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin (2 ^ l) → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n (2 ^ l))
    (hη : ∀ v, PolyH (analyticAtMatrix p) (analyticAtMatrix p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (n + 1) * (A + 1) * analyticAtMatrix p v)
    (hΔ : Δ.totalDegree ≤ n * A) (hn : 0 < n) (hg : n ≤ g) (hp : 2 * 2 ^ l ≤ p)
    (hAddLeFoldl : 64 * n * (7 * (g + 1) * (A + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤ 2 ^ 2 ^ y) :
    ∃ q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n (2 ^ l), q ≠ 0 ∧
      (∀ b, q.coeff b ∈ submodMvPoly_2 p K n (2 ^ l)) ∧
      (∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 10 * n + 10) * p ^ 2 ^ l) ∧
      PolyH (analyticAtMatrix p) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) q ∧
      (∀ (e' : Fin n → ℤ) i₀, PolyH (mvPolynomialWittVector_3 p i₀) ((l + 10 * n + 10 + ∑ i, (e' i).natAbs) * p ^ 2 ^ l)
        (aevalInlEq p _ (2 ^ l) e' i₀ q)) ∧
      ∀ b, (∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
        (mvPolyAux_86 p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) Δ η
          q).coeff b = 0 := by
  classical
  obtain ⟨w₀, hw⟩ := hTsubC p n l y _ hn hp hAddLeFoldl
  set P := p ^ 2 ^ l with hP
  set D := l + 10 * g + 10 with hD
  set W := g * 2 ^ l * D with hW
  set c := l + 10 * n + 10 with hc
  set T := 7 * (g + 1) * (A + 1) * W * (P + 1) with hT
  have hP0 : 0 < P := pow_pos (Fact.out : p.Prime).pos _
  have hm0 : 0 < 2 ^ l := by positivity
  have hPolyGtMap : 0 < W := Nat.mul_pos (Nat.mul_pos (by omega) hm0) (by omega)
  have hT0Aux : 0 < T := Nat.mul_pos (Nat.mul_pos (by positivity) hPolyGtMap) (by omega)
  let G : Finset (Fin n × Fin (2 ^ l) →₀ ℕ) := (finsuppBd2 (p := p) n (2 ^ l) w₀).toFinset
  have hG : ∀ b, b ∈ G ↔ Finsupp.weight (analyticAtMatrix p) b ≤ w₀ := fun b => Set.Finite.mem_toFinset _
  have hNcardEqBy : ∀ (Q : (Fin n × Fin (2 ^ l) →₀ ℕ) → Prop) [DecidablePred Q],
      (∀ b, Q b → Finsupp.weight (analyticAtMatrix p) b ≤ w₀) → {b | Q b}.ncard = (G.filter Q).card := by
    intro Q _ hQ
    rw [← Set.ncard_coe_finset]
    congr 1
    ext b
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, hG]
    exact ⟨fun h => ⟨hQ b h, h⟩, fun h => h.2⟩
  let Typ := G.filter fun b => Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧ ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ c * P
  let box : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(w₀ : ℤ)) w₀
  let S2Impl : (Fin n → ℤ) × Fin n → Finset (Fin n × Fin (2 ^ l) →₀ ℕ) := fun condInr => G.filter fun b =>
    Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧ (c + ∑ i, (condInr.1 i).natAbs) * P < Finsupp.weight (mvPolynomialWittVector_3 p condInr.2) b
  let countAux := (box ×ˢ (Finset.univ : Finset (Fin n))).sigma S2Impl
  let matrixFromBlocks := G.filter fun b => Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧
    ∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * P < l * P
  have prodMulDistribHprod : ∀ (e : Fin n → ℤ) (i₀ : Fin n) (b : Fin n × Fin (2 ^ l) →₀ ℕ),
      Finsupp.weight (analyticAtMatrix p) b ≤ w₀ →
      (c + ∑ i, (e i).natAbs) * P < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b → e ∈ box := by
    intro e i₀ b hb hlt
    have h1 : Finsupp.weight (mvPolynomialWittVector_3 p i₀) b ≤ w₀ := (finsuppBound_3 (unfoldLeMulOfPosLeftLe i₀) b).trans hb
    have h2 : ∑ i, (e i).natAbs ≤ (c + ∑ i, (e i).natAbs) * P :=
      (Nat.le_mul_of_pos_right _ hP0).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h3 : (e i).natAbs ≤ w₀ :=
      (Finset.single_le_sum (fun j _ => Nat.zero_le ((e j).natAbs)) (Finset.mem_univ i)).trans
        (by omega)
    rcases Int.natAbs_eq (e i) with h4 | h4 <;> constructor <;> omega
  have hfin2 : (∑ᶠ (e : Fin n → ℤ) (i₀ : Fin n),
      {b : Fin n × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧
        (c + ∑ i, (e i).natAbs) * P < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b}.ncard) = countAux.card := by
    rw [Finset.card_sigma]
    simp_rw [finsum_eq_sum_of_fintype]
    rw [finsum_eq_sum_of_support_subset _ (s := box) ?_, Finset.sum_product]
    · exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i₀ _ => hNcardEqBy _ fun b h => h.1
    · intro e he
      obtain ⟨i₀, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Function.mem_support.1 he)
      obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero hi
      exact Finset.mem_coe.2 (prodMulDistribHprod e i₀ b hb.1 hb.2)
  have hFinsuppBound : {b : Fin n × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧
      ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ c * P}.ncard = Typ.card := hNcardEqBy _ fun b h => h.1
  have powEq_9 : {b : Fin n × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧
      ∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * P < l * P}.ncard = matrixFromBlocks.card :=
    hNcardEqBy _ fun b h => h.1
  rw [hfin2, hFinsuppBound, powEq_9] at hw
  let matrixAux_958 := mvPolyAux_296 K Typ P
  have hQs : ∀ u b, b ∈ (matrixAux_958 u).support → b ∈ Typ :=
    fun u b hb => bMemT Typ P u hb
  have hQc : ∀ u b, (matrixAux_958 u).coeff b ∈ submodMvPoly_2 p K n (2 ^ l) :=
    fun u b => mvPolyMemRestrictSupport Typ P u b
  have hDegreeEqWithBot : ∀ u b, ((matrixAux_958 u).coeff b).totalDegree ≤ n * P := by
    intro u b
    have hmem := (mem_restrictSupport_iff K).1 (hQc u b)
    unfold totalDegree
    refine Finset.sup_le fun a ha => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact (Finset.sum_le_sum (g := fun _ => P) fun i _ => hmem ha i).trans (by simp)
  have hFinsuppEqBy : ∀ b ∈ Typ, Finsupp.weight (analyticAtMatrix p) b ≤ W * P := by
    intro b hb
    have h := (Finset.mem_filter.1 hb).2.2
    calc Finsupp.weight (analyticAtMatrix p) b ≤ 2 ^ l * ∑ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b := finsuppBound_5 b
      _ ≤ 2 ^ l * ∑ _i : Fin n, c * P := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ => h i)
      _ = n * 2 ^ l * c * P := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
      _ ≤ g * 2 ^ l * D * P := Nat.mul_le_mul_right _
          (Nat.mul_le_mul (Nat.mul_le_mul_right _ hg) (by simp only [hc, hD]; omega))
  have hSupportEq_4 : ∀ u, ∀ b ∈ (matrixAux_958 u).support, Finsupp.weight (analyticAtMatrix p) b ≤ w₀ :=
    fun u b hb => (hG b).1 (Finset.mem_filter.1 (hQs u b hb)).1
  let Z := mvPolyAux_179 p K D (W * P) Δ η
  let ProjVarsCond3 : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n (2 ^ l) →ₗ[K] mvPolyWittVector_2 (MvPolynomial (Fin n) K) n (2 ^ l) :=
    ∑ a ∈ Typ, ((lcoeff (MvPolynomial (Fin n) K) a).smulRight (Z a)).restrictScalars K
  have hgateAux : ∀ q, ProjVarsCond3 q = ∑ a ∈ Typ, q.coeff a • Z a := fun q => by
    simp [ProjVarsCond3]
  let ι := {x // x ∈ countAux} ⊕ {x // x ∈ matrixFromBlocks}
  let f : ι → (Typ × (Fin n → Fin (P + 1)) → K) →ₗ[K] MvPolynomial (Fin n) K := Sum.elim
    (fun x => ((lcoeff (MvPolynomial (Fin n) K) x.1.2).comp
      (aevalInlEq p (MvPolynomial (Fin n) K) (2 ^ l) x.1.1.1 x.1.1.2).toLinearMap).restrictScalars K ∘ₗ
        matrixAux_958)
    (fun x => (lcoeff (MvPolynomial (Fin n) K) x.1).restrictScalars K ∘ₗ ProjVarsCond3 ∘ₗ matrixAux_958)
  let submodMvPoly_20 : ι → Submodule K (MvPolynomial (Fin n) K) :=
    Sum.elim (fun _ => submodMvPoly_7 K n P) (fun _ => submodMvPoly_7 K n (T - 1))
  have hf1 : ∀ x u, f (Sum.inl x) u = (aevalInlEq p _ (2 ^ l) x.1.1.1 x.1.1.2 (matrixAux_958 u)).coeff x.1.2 :=
    fun _ _ => rfl
  have hf2 : ∀ x u, f (Sum.inr x) u = (mvPolyAux_86 p K D (W * P) Δ η (matrixAux_958 u)).coeff x.1 := by
    intro x u
    change (ProjVarsCond3 (matrixAux_958 u)).coeff x.1 = _
    rw [hgateAux, coeffEq_25 p K D (W * P) Δ η Typ (matrixAux_958 u) (hQs u)]
  have hXMemBound : ∀ k u, f k u ∈ submodMvPoly_20 k := by
    rintro (x | x) u
    · rw [hf1]
      refine pMembership_2 K fun c' hc' i => ?_
      have h := (hCS n (2 ^ l) (MvPolynomial (Fin n) K) x.1.1.1 x.1.1.2 (matrixAux_958 u)).2.1
        (submodMvPoly_2 p K n (2 ^ l)) (hQc u) x.1.2
      exact (mem_restrictSupport_iff K).1 h hc' i
    · rw [hf2]
      refine pMembership_2 K (dBound_2 K ?_)
      have h := coeffLePow p K D (W * P) (n * P) (n * A)
        (4 * (n + 1) * (A + 1)) Δ η
        (matrixAux_958 u) (hDegreeEqWithBot u) hΔ (fun v c' => (hη v).2 c') (fun b hb => hFinsuppEqBy b (hQs u b hb)) x.1
      have h2 := addStrictBound_4 (A := A) (P := P) hn hg hm0 (show 0 < D by omega)
      exact Nat.le_sub_one_of_lt (lt_of_le_of_lt h h2)
  have hFiniteDimensionalEq : ∀ k, Module.Finite K (submodMvPoly_20 k) := by
    rintro (x | x) <;> exact finiteDimensionalSpanOfFinite K n _
  have hcard : Module.finrank K (Typ × (Fin n → Fin (P + 1)) → K) = Typ.card * (P + 1) ^ n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have cofNorm : T - 1 + 1 = T := Nat.sub_add_cancel hT0Aux
  have hcountA : ∑ k, Module.finrank K (submodMvPoly_20 k) <
      Module.finrank K (Typ × (Fin n → Fin (P + 1)) → K) := by
    rw [hcard, Fintype.sum_sum_type]
    calc _ ≤ countAux.card * (P + 1) ^ n + matrixFromBlocks.card * (T - 1 + 1) ^ n := by
          refine Nat.add_le_add ?_ ?_
          · refine (Finset.sum_le_sum (g := fun _ => (P + 1) ^ n) fun x _ =>
              finrankLeCard_2 K n P).trans ?_
            simp
          · refine (Finset.sum_le_sum (g := fun _ => (T - 1 + 1) ^ n) fun x _ =>
              finrankLeCard_2 K n (T - 1)).trans ?_
            simp
      _ = (countAux.card + (7 * (g + 1) * (A + 1) * W) ^ n * matrixFromBlocks.card) * (P + 1) ^ n := by
          rw [cofNorm, hT, mul_pow]
          ring
      _ < Typ.card * (P + 1) ^ n := Nat.mul_lt_mul_of_pos_right hw (by positivity)
  obtain ⟨u, hu0, hu⟩ := finrankBoundUniv K _ _ ι (fun _ => 0) f submodMvPoly_20 hFiniteDimensionalEq (fun k u _ => hXMemBound k u)
    hcountA
  refine ⟨matrixAux_958 u, mvPolyNeZero_11 Typ P hu0, hQc u,
    fun b hb i => (Finset.mem_filter.1 (hQs u b hb)).2.2 i, fun b hb => hFinsuppEqBy b (hQs u b hb),
    fun e i₀ b hb => ?_, fun b finsuppSingle_53 => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have hwb : Finsupp.weight (analyticAtMatrix p) b ≤ w₀ := (hCS n (2 ^ l) _ e i₀ (matrixAux_958 u)).1 w₀ (hSupportEq_4 u) b hb
    have hmem : (⟨(e, i₀), b⟩ : (_ : (Fin n → ℤ) × Fin n) × (Fin n × Fin (2 ^ l) →₀ ℕ)) ∈ countAux :=
      Finset.mem_sigma.2 ⟨Finset.mem_product.2 ⟨prodMulDistribHprod e i₀ b hwb hlt, Finset.mem_univ _⟩,
        Finset.mem_filter.2 ⟨(hG b).2 hwb, hwb, hlt⟩⟩
    have h0 := hu (Sum.inl ⟨_, hmem⟩)
    rw [hf1] at h0
    exact (mem_support_iff.1 hb) h0
  · by_cases hwb : Finsupp.weight (analyticAtMatrix p) b ≤ w₀
    · have hmem : b ∈ matrixFromBlocks := Finset.mem_filter.2 ⟨(hG b).2 hwb, hwb, finsuppSingle_53⟩
      have h0 := hu (Sum.inr ⟨b, hmem⟩)
      rwa [hf2] at h0
    · by_contra h0
      exact hwb (unfoldMono p K D (W * P) w₀ Δ η (matrixAux_958 u) (fun v => (hη v).1) (hSupportEq_4 u) b
        (mem_support_iff.2 h0))
/-- 由整数约束推出PrimeCharPCond_63。 -/
theorem hTsubCTotalDegree : PrimeCharPCond_63 := by
  intro p _ K σ ν _ _ _ _ _ _ ρ g δ l y e hCS hTsubC η hη hν hg hρ hp hy
  have hf : ∀ i, (mvPolyWittVector_7 e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold mvPolyWittVector_7
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  have hΔ : (mvPolyAux_85 (p := p) (mvPolyWittVector_7 e ρ)).totalDegree ≤ card (σ ⊕ ν) * 2 ^ δ := by
    unfold mvPolyAux_85
    refine (totalDegreeBound_6 _ _).trans (detLeCard_2 _ _ fun i j => ?_)
    exact (pderivEqZero _ _).trans (hf i)
  have hn : 0 < card (σ ⊕ ν) := by
    rw [Fintype.card_sum]
    omega
  exact polynomialCondLtMvPoly p K hCS hTsubC (card (σ ⊕ ν)) l y g (2 ^ δ) _ η hη hΔ hn hg hp
    (ltTwoPowSelfMulLeMulRight g δ l y _ hg hy)
end Arithmetic.V.SubIffFam
end
end
end

/- P.M25069 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
noncomputable section
open scoped ENNReal
namespace Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.ENNRealENNRealCond_2
/-- 由整数约束推出Finsupp.weight。 -/
private theorem eNNReal_11 (p : ℕ) {s m l y t : ℕ} {x : ℝ≥0∞} (hx1 : x ≤ 1)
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
/-- 用归纳法证明属于Finset.range。 -/
private theorem factorialEq_5 (t n : ℕ) :
    t.factorial * ∏ j ∈ Finset.range n, (j + 1 + t) = (n + t).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, show n + 1 + t = n + t + 1 by ring,
      Nat.factorial_succ (n + t)]
    ring
/-- 分情形证明Finsupp.weight。 -/
private theorem factorialBound_19 (p : ℕ) [Fact p.Prime] {s n t : ℕ} (hnp : n + t ≤ p)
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
/-- 由整数约束推出幂的上界。 -/
private theorem factorialBound_20 {n l y : ℕ} (hn : n + 1 = 2 ^ l) (uniformPoints_2 : y + 4 ≤ l) :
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
/-- 由整数约束推出PrimeENNRealCond。 -/
theorem unfoldLtOrGe : PrimeENNRealCond := by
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
section
noncomputable section
open scoped ENNReal
namespace Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.TsumMulRightTsumMulLeftTheory
variable (p : ℕ) [Fact p.Prime]
omit [Fact p.Prime] in
open Classical in
/-- 分情形证明eNNReal_3的上界。 -/
private theorem eNNRealBound_8 {s m : ℕ} (x : ℝ≥0∞) (A B : (Fin s × Fin m →₀ ℕ) → Prop)
    (C : Fin s → (Fin s × Fin m →₀ ℕ) → Prop) (h : ∀ b, A b → B b ∨ ∃ i, C i b) :
    eNNReal_3 p x A ≤ eNNReal_3 p x B + ∑ i, eNNReal_3 p x (C i) := by
  unfold eNNReal_3
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun b => ?_
  by_cases hA : A b
  · rcases h b hA with hB | ⟨i, hC⟩
    · simp only [hA, hB, ite_true]
      exact le_self_add
    · refine le_trans ?_ le_add_self
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun i => if C i b then x ^ Finsupp.weight (analyticAtMatrix p) b else 0)
        (fun _ _ => zero_le) (Finset.mem_univ i))
      simp [hA, hC]
  · simp [hA]
/-- 由整数约束推出和式的上界。 -/
private theorem natAbsLePow_5 (s k : ℕ) :
    ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((2 * k + ∑ i, (e i).natAbs) / 2) ≤ 8 ^ s * 2⁻¹ ^ k := by
  calc _ ≤ ∑' e : Fin s → ℤ, 2⁻¹ ^ k * ∏ i, (2⁻¹ : ℝ≥0∞) ^ ((e i).natAbs / 2) := by
        refine ENNReal.tsum_le_tsum fun e => ?_
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
        refine powBoundAux_244 (by norm_num) ?_
        have h : (∑ i, (e i).natAbs / 2) * 2 ≤ ∑ i, (e i).natAbs := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _
        omega
    _ = 2⁻¹ ^ k * (∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) ^ s := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact sumEq_33 (fun n : ℤ => (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) s
    _ ≤ 2⁻¹ ^ k * 8 ^ s := by gcongr; exact natAbsBound_3
    _ = _ := mul_comm _ _
/-- 整理多项式得和式的上界。 -/
private theorem finsuppWeight_15 {s l : ℕ} {x Z : ℝ≥0∞}
    (hupAux : ∀ (i : Fin s) (y : ℕ), 2 ^ (y / 2) *
      eNNReal_3 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤ 4 * Z)
    (k : ℕ) :
    ∑' w, x ^ w * ((∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s),
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧
          (l + 2 * k + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b}.ncard : ℕ) :
        ℝ≥0∞) ≤
      ((s * 4 * 8 ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ k * (Z * (1 - x)⁻¹) := by
  have hq : ∀ (e : Fin s → ℤ) (i₀ : Fin s), eNNReal_3 p (m := 2 ^ l) x
      (fun b => (l + 2 * k + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) ≤
        4 * Z * 2⁻¹ ^ ((2 * k + ∑ i, (e i).natAbs) / 2) := by
    intro e i₀
    have h := aLePow_4 (hupAux i₀ (2 * k + ∑ i, (e i).natAbs))
    rwa [← add_assoc] at h
  calc _ ≤ ∑' w, x ^ w * ∑' e : Fin s → ℤ, ∑ i₀ : Fin s,
          countA {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧
              (l + 2 * k + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b} := by
        refine ENNReal.tsum_le_tsum fun w => mulBoundAux_56 ?_ _
        refine (sumBound_23 _).trans (ENNReal.tsum_le_tsum fun e => ?_)
        rw [finsum_eq_sum_of_fintype, Nat.cast_sum]
        exact Finset.sum_le_sum fun i₀ _ => ncardLeCount _
    _ = ∑' e : Fin s → ℤ, ∑ i₀ : Fin s, eNNReal_3 p (m := 2 ^ l) x
          (fun b => (l + 2 * k + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) *
            (1 - x)⁻¹ := by
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun e => ?_
        simp only [Finset.mul_sum]
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        exact Finset.sum_congr rfl fun i₀ _ => countEqENNReal p x _
    _ ≤ ∑' e : Fin s → ℤ, ∑ htailAux_5 : Fin s,
          4 * Z * 2⁻¹ ^ ((2 * k + ∑ i, (e i).natAbs) / 2) * (1 - x)⁻¹ :=
        ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i₀ _ =>
          mulBoundAux_68 (hq e i₀) _
    _ = (s * 4 * (Z * (1 - x)⁻¹)) *
          ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((2 * k + ∑ i, (e i).natAbs) / 2) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun e => ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (s * 4 * (Z * (1 - x)⁻¹)) * (8 ^ s * 2⁻¹ ^ k) :=
        mulBoundAux_56 (natAbsLePow_5 s k) _
    _ = _ := by push_cast; ring
/-- 借助单调性证明和式的上界。 -/
private theorem finsuppWeight_13 {s l y H : ℕ} {x Z : ℝ≥0∞}
    (hlowAux : ∀ i : Fin s, 2 ^ 2 ^ y * eNNReal_3 p (m := 2 ^ l) x
      (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤ 16 * Z) :
    ∑' w, x ^ w * ((H * {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧
        ∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l}.ncard : ℕ) : ℝ≥0∞) ≤
      ((H * s * 16 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 2 ^ y * (Z * (1 - x)⁻¹) := by
  calc _ ≤ ∑' w, (H : ℝ≥0∞) * (x ^ w * countA {b : Fin s × Fin (2 ^ l) →₀ ℕ |
          Finsupp.weight (analyticAtMatrix p) b ≤ w ∧
            ∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l}) := by
        refine ENNReal.tsum_le_tsum fun w => ?_
        rw [Nat.cast_mul, mul_left_comm]
        gcongr
        exact ncardLeCount _
    _ = H * (eNNReal_3 p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
          ∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) * (1 - x)⁻¹) := by
        rw [ENNReal.tsum_mul_left, countEqENNReal]
    _ ≤ H * ((0 + ∑ _i : Fin s, 16 * Z * 2⁻¹ ^ 2 ^ y) * (1 - x)⁻¹) := by
        gcongr
        refine (eNNRealBound_8 p x
          (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
            ∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l)
          (fun _ => False)
          (fun i b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l)
          fun b hb => Or.inr hb).trans ?_
        refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun i _ => aLePow_4 (hlowAux i))
        simp [eNNReal_3]
    _ = _ := by
        simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
/-- 分情形证明乘积的上界。 -/
private theorem eNNRealFinsupp {s l : ℕ} {x Z : ℝ≥0∞}
    (hZImpl : eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) = Z) (hMem_26 : Z ≠ ⊤)
    (hupAux : ∀ (i : Fin s) (y : ℕ), 2 ^ (y / 2) *
      eNNReal_3 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤ 4 * Z)
    (k : ℕ) (hk : s * 4 * 2 ≤ 2 ^ k) :
    2⁻¹ * (Z * (1 - x)⁻¹) ≤ ∑' w, x ^ w * (({b : Fin s × Fin (2 ^ l) →₀ ℕ |
      Finsupp.weight (analyticAtMatrix p) b ≤ w ∧
        ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l}.ncard : ℕ) :
        ℝ≥0∞) := by
  have hJA : 2⁻¹ * Z ≤ eNNReal_3 p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
      ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l) := by
    have h1 := eNNRealBound_8 p x (fun _ => True)
      (fun b : Fin s × Fin (2 ^ l) →₀ ℕ => ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l)
      (fun i b => (l + 2 * k) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) fun b _ => by
        by_cases h : ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l
        · exact Or.inl h
        · simp only [not_forall, not_le] at h
          exact Or.inr h
    rw [hZImpl] at h1
    have h2 : ∑ i : Fin s, eNNReal_3 p (m := 2 ^ l) x
        (fun b => (l + 2 * k) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤ 2⁻¹ * Z := by
      calc _ ≤ ∑ _i : Fin s, 4 * Z * 2⁻¹ ^ k := Finset.sum_le_sum fun i _ => by
              have h := aLePow_4 (hupAux i (2 * k))
              rwa [Nat.mul_div_cancel_left k two_pos] at h
        _ = ((s * 4 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ k * Z := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
        _ ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 * Z :=
            mulBoundAux_68
              (powBoundAux_124 (by rw [pow_one, one_mul]; exact hk)) _
        _ = 2⁻¹ * Z := by rw [Nat.cast_one, one_mul, pow_one]
    have h4 : 2⁻¹ * Z + 2⁻¹ * Z ≤ eNNReal_3 p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
        ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l) + 2⁻¹ * Z := by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
      exact h1.trans (add_le_add le_rfl h2)
    exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (by norm_num) hMem_26) h4
  calc 2⁻¹ * (Z * (1 - x)⁻¹) = 2⁻¹ * Z * (1 - x)⁻¹ := (mul_assoc _ _ _).symm
    _ ≤ eNNReal_3 p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
          ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l) * (1 - x)⁻¹ :=
        mulBoundAux_68 hJA _
    _ = ∑' w, x ^ w * countA {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧
          ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l} :=
        (countEqENNReal p x _).symm
    _ = _ := by
        refine tsum_congr fun w => ?_
        refine congrArg (fun z : ℝ≥0∞ => x ^ w * z) (ncardEqCount ?_).symm
        exact (finsuppBd2 p w).subset fun b hb => hb.1
/-- 整理多项式得和式的上界。 -/
private theorem sumLeAdd_4 {x β γ : ℝ≥0∞} {B C : ℕ → ℕ} (hB : ∑' w, x ^ w * (B w : ℝ≥0∞) ≤ β)
    (hC : ∑' w, x ^ w * (C w : ℝ≥0∞) ≤ γ) : ∑' w, x ^ w * ((B w + C w : ℕ) : ℝ≥0∞) ≤ β + γ := by
  calc _ = ∑' w, x ^ w * (B w : ℝ≥0∞) + ∑' w, x ^ w * (C w : ℝ≥0∞) := by
        rw [← ENNReal.tsum_add]
        refine tsum_congr fun w => ?_
        push_cast
        ring
    _ ≤ β + γ := add_le_add hB hC
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_392 (s : ℕ) : s * 4 * 8 ^ s * 2 ^ 3 ≤ 1 * 2 ^ (5 * s + 5) := by
  have hs : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
  calc s * 4 * 8 ^ s * 2 ^ 3 ≤ 2 ^ s * 4 * 8 ^ s * 2 ^ 3 := by gcongr
    _ = 2 ^ (4 * s + 5) := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
        ring
    _ ≤ 1 * 2 ^ (5 * s + 5) := by
        rw [one_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
/-- 用反证法证明PrimeCharPCond_69。 -/
theorem hZtopHtail : PrimeCharPCond_69 := by
  intro hM hD p _ s l y H hs hl hH
  obtain ⟨x, hx0, hx1, hxTAux, hZ0, hZtop, htail⟩ := hM p s l hl
  have hupAux := fun (i : Fin s) (y : ℕ) => (htail i y).1
  have hlowAux := fun i : Fin s => hD p s l x hl hx0 hx1 hxTAux i y
  rw [show l + 10 * s + 10 = l + 2 * (5 * s + 5) by ring]
  have hToRealEqENNReal_3 : eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ 0 :=
    mul_ne_zero hZ0 (ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top))
  have hENNRealNeTop : eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top hZtop (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx1).ne')
  refine existsPushNegENNReal (x := x)
    (Q := eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹)
    (a := ((3 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3) (b := 2⁻¹) _ _ hToRealEqENNReal_3 hENNRealNeTop ?_ ?_ ?_
  · refine (sumLeAdd_4 (finsuppWeight_15 p hupAux (5 * s + 5)) (finsuppWeight_13 p (H := H) hlowAux)).trans ?_
    have c1 : ((s * 4 * 8 ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (5 * s + 5) ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 :=
      powBoundAux_124 (powBoundAux_392 s)
    have c2 : ((H * s * 16 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 2 ^ y ≤ ((2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 := by
      refine powBoundAux_124 ?_
      calc H * s * 16 * 2 ^ 3 = 2 * (64 * s * H) := by ring
        _ ≤ 2 * 2 ^ 2 ^ y := Nat.mul_le_mul_left 2 hH
    generalize eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ = Z' at *
    calc _ ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 * Z' + ((2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 * Z' :=
          (add_le_add) (mulBoundAux_68 c1 _) (mulBoundAux_68 c2 _)
      _ = _ := by push_cast; ring
  · refine eNNRealFinsupp p rfl hZtop hupAux (5 * s + 5) ?_
    have hs2Aux : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
    calc s * 4 * 2 ≤ 2 ^ s * 2 ^ 3 := by omega
      _ = 2 ^ (s + 3) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (5 * s + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · by_contra h
    rw [not_lt] at h
    have h1 : ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 ≤ ((3 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 := by
      rw [Nat.cast_one, one_mul, pow_one]
      exact h
    have h' := powBoundAux_104 h1
    omega
end Arithmetic.V.SubIffFam
end
end
section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2
open scoped Pointwise
/-- 由整数约束推出PrimeMvPolyCond_15。 -/
theorem elimInrFinsupp : PrimeMvPolyCond_15 := by
  classical
  intro p _ K _ ι _ n e m D q hc ht a ha l
  let w : (inrE fun _ : ι => m + 1) → ℕ := fun v => if v.1.1 = l then p ^ v.1.2 else 0
  change Finsupp.weight w a ≤ (D + 1) * p ^ m
  unfold supportRename at ha
  obtain ⟨b, hb, ha⟩ := Finset.mem_biUnion.mp (support_sum ha)
  obtain ⟨hPowEq_21, h12, a3, h3, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha)
  obtain ⟨a1, h1, a2, h2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h12)
  have hM1 := IsWeightedHomogeneous.prod (R := K) (w := w) Finset.univ
    (fun i => X (elimInr_2 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b))
    (fun i => (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b) • w (elimInr_2 m (e.symm i)))
    (fun i _ => (isWeightedHomogeneous_X K w _).pow _)
  have hM2 := IsWeightedHomogeneous.prod (R := K) (w := w) b.support
    (fun v => X (elimInr_6 m (e.symm v.1, v.2)) ^ b v)
    (fun v => b v • w (elimInr_6 m (e.symm v.1, v.2)))
    (fun v _ => (isWeightedHomogeneous_X K w _).pow _)
  have hw2Aux := hM1 (mem_support_iff.mp h2)
  have hPowEq_11 := hM2 (mem_support_iff.mp h3)
  have hs2Aux : (∑ i, (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b) • w (elimInr_2 m (e.symm i))) =
      D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p (e l)) b := by
    have : ∀ i, (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b) • w (elimInr_2 m (e.symm i)) =
        if i = e l then D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b else 0 := by
      intro i
      simp only [w, elimInr_2, pow_zero, smul_eq_mul, Equiv.symm_apply_eq]
      split_ifs <;> simp
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hEquivEq : (∑ v ∈ b.support, b v • w (elimInr_6 m (e.symm v.1, v.2))) =
      Finsupp.weight (mvPolynomialWittVector_3 p (e l)) b := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [w, elimInr_6, mvPolynomialWittVector_3, Equiv.symm_apply_eq]
  obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.mp
    ((support_rename_of_injective (p := q.coeff b) (f := fun i => elimInr_2 m (e.symm i)) (by
      intro i j hij
      simpa [elimInr_2] using congrArg (fun v : inrE fun _ : ι => m + 1 => v.1.1) hij)) ▸ h1)
  have hw1 :
      Finsupp.weight w (Finsupp.mapDomain (fun i => elimInr_2 m (e.symm i)) a0) ≤ p ^ m := by
    rw [Finsupp.weight_apply,
      Finsupp.sum_mapDomain_index (by simp) (by intros; exact add_mul _ _ _)]
    have hle : a0 ∈ {a : Fin n →₀ ℕ | ∀ i, a i ≤ p ^ m} := by
      have h := hc b
      unfold submodMvPoly_2 restrictSupport at h
      exact (show ((q.coeff b).support : Set (Fin n →₀ ℕ)) ⊆ _ from h) ha0
    replace hle := hle (e l)
    calc a0.sum (fun i c => c • w (elimInr_2 m (e.symm i)))
        = a0.sum (fun i c => if i = e l then c else 0) := by
          refine Finsupp.sum_congr fun i _ => ?_
          simp only [w, elimInr_2, pow_zero, smul_eq_mul, Equiv.symm_apply_eq]
          split_ifs <;> simp
      _ ≤ a0 (e l) := by
          rw [Finsupp.sum, Finset.sum_ite_eq']
          split_ifs <;> simp
      _ ≤ p ^ m := hle
  have hbl := ht b hb (e l)
  rw [map_add, map_add, hw2Aux, hPowEq_11, hs2Aux, hEquivEq]
  rw [add_mul, one_mul]
  omega
end Arithmetic.V.SubIffFam
end
end
